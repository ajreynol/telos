#!/usr/bin/env python3
"""Check the cvc5 pin (`cvc5.toml`) against Logos and against what telos
recorded from cvc5.

    scripts/check/cvc5-pin.py [--cvc5-src DIR] [--offline] [--strict]

These must hold, or the check fails:

- telos's two Logos pins (`lakefile.toml`, `verification/lakefile.toml`) are
  one commit;
- the pinned cvc5 commit pins the Logos commit `cvc5.toml` names
  (`LOGOS_VERSION` in its `contrib/get-logos-checker`), and so does the
  reference build's commit, which descends from it;
- telos's Logos pin is that Logos commit, or a descendant of it with the same
  CPC signature (`install/defs/Cpc.cached.eo`), checked in the Logos package
  Lake fetched (`.lake/packages/Cpc`, after `lake build` or `lake update`);
- the options table (`Telos/Frontend/Cvc5OptionsGen.lean`) is from the pinned
  commit.

cvc5's files are read from `--cvc5-src`, a cvc5 checkout that has the pinned
commits fetched, or else from GitHub. `--offline` skips what needs cvc5's files.

It also lists what was recorded from another cvc5 commit, so that it should be
recorded again: the test bed's list and record (`test/testbed/`). Those are
warnings, or failures with `--strict`.
"""

import argparse
import subprocess
import sys
import time
import urllib.request
from pathlib import Path

sys.dont_write_bytecode = True
sys.path.insert(0, str(Path(__file__).resolve().parents[1]))
import cvc5pin  # noqa: E402

ROOT = cvc5pin.ROOT
LOGOS_PACKAGE = ROOT / ".lake" / "packages" / "Cpc"
SIGNATURE = "install/defs/Cpc.cached.eo"
OPTIONS = ROOT / "Telos" / "Frontend" / "Cvc5OptionsGen.lean"


def git(repo, *args):
    return subprocess.run(["git", "-C", str(repo), *args], capture_output=True, text=True)


def cvc5_file(src, repository, rev, path):
    """`path` of cvc5 at `rev`: from the checkout `src`, or from GitHub."""
    if src:
        return cvc5pin.git_show(src, rev, path)
    owner_repo = repository.removeprefix("https://github.com/").removesuffix(".git")
    url = f"https://raw.githubusercontent.com/{owner_repo}/{rev}/{path}"
    for wait in (2, 8, None):  # (a request can fail for a moment)
        try:
            with urllib.request.urlopen(url, timeout=30) as r:
                return r.read().decode()
        except OSError:
            if wait is None:
                return None
            time.sleep(wait)


def main():
    ap = argparse.ArgumentParser(description=__doc__.split("\n\n")[0])
    ap.add_argument("--cvc5-src", help="a cvc5 checkout (default: read cvc5's files from GitHub)")
    ap.add_argument("--offline", action="store_true", help="skip the checks that need cvc5's files")
    ap.add_argument("--strict", action="store_true", help="fail on stale recordings too")
    a = ap.parse_args()

    pin = cvc5pin.load()
    errors, stale = [], []
    print(f"cvc5 {pin.commit[:12]}, reference {pin.reference.commit[:12]} "
          f"({pin.reference.branch}), which pins Logos {pin.logos[:12]}")

    # telos's Logos pins
    pins = cvc5pin.logos_pins()
    revs = set(pins.values())
    if len(revs) != 1 or None in revs:
        errors.append(f"the Logos pins differ: {pins}")
    telos_logos = sorted(r for r in revs if r)[0] if revs - {None} else None

    # cvc5's Logos pin, at the pinned commit and at the reference build's
    if not a.offline:
        for what, repository, rev in (("cvc5", "https://github.com/cvc5/cvc5", pin.commit),
                                      ("the reference build", pin.reference.repository,
                                       pin.reference.commit)):
            text = cvc5_file(a.cvc5_src, repository, rev, "contrib/get-logos-checker")
            if text is None:
                errors.append(f"cannot read contrib/get-logos-checker of {what} at {rev[:12]}"
                              + (f" in {a.cvc5_src} (fetch it)" if a.cvc5_src else " from GitHub"))
                continue
            v = cvc5pin.logos_version(text)
            if v != pin.logos:
                errors.append(f"{what} at {rev[:12]} pins Logos {v}, not {pin.logos} (cvc5.toml)")
        if a.cvc5_src:
            r = git(a.cvc5_src, "merge-base", "--is-ancestor", pin.commit, pin.reference.commit)
            if r.returncode != 0:
                errors.append(f"the reference build {pin.reference.commit[:12]} does not descend "
                              f"from cvc5 {pin.commit[:12]} in {a.cvc5_src}")

    # telos's Logos pin against cvc5's
    if telos_logos and not (LOGOS_PACKAGE / ".git").exists():
        print(f"note: {LOGOS_PACKAGE.relative_to(ROOT)} is missing (run lake update): "
              "the Logos signature is not checked")
    elif telos_logos:
        if git(LOGOS_PACKAGE, "cat-file", "-e", f"{telos_logos}^{{commit}}").returncode != 0:
            git(LOGOS_PACKAGE, "fetch", "-q", "origin")
        if git(LOGOS_PACKAGE, "merge-base", "--is-ancestor", pin.logos, telos_logos).returncode != 0:
            errors.append(f"telos's Logos pin {telos_logos[:12]} is not {pin.logos[:12]}, the Logos "
                          "commit cvc5 pins, nor a descendant of it")
        elif git(LOGOS_PACKAGE, "diff", "--quiet", pin.logos, telos_logos, "--", SIGNATURE).returncode != 0:
            errors.append(f"telos's Logos pin {telos_logos[:12]} has another CPC signature than "
                          f"{pin.logos[:12]}, the Logos commit cvc5 pins ({SIGNATURE})")

    # the options table
    text = OPTIONS.read_text()
    if f'def cvc5Rev : String := "{pin.short}"' not in text:
        errors.append(f"{OPTIONS.relative_to(ROOT)} is not from cvc5 {pin.short}: "
                      "run scripts/gen/options.py")

    # the test bed
    for name in ("list.tsv", "results.tsv"):
        path = ROOT / "test" / "testbed" / name
        head = [l for l in path.read_text().splitlines()[:8] if l.startswith("# cvc5 inputs ")]
        if not head or head[0].split()[-1] != pin.commit:
            got = head[0].split()[-1][:12] if head else "none"
            stale.append(f"test/testbed/{name} has the regressions of cvc5 {got}, not {pin.commit[:12]}")

    for e in errors:
        print(f"error: {e}")
    for s in stale:
        print(f"{'error' if a.strict else 'stale'}: {s}")
    if errors or (a.strict and stale):
        sys.exit(1)
    print("the cvc5 pin is consistent" + (f" ({len(stale)} stale recordings)" if stale else ""))


if __name__ == "__main__":
    main()
