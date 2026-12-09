"""The cvc5 pin (`cvc5.toml`), for the scripts that run cvc5 or read its sources.

    import cvc5pin
    pin = cvc5pin.load()            # pin.commit, pin.logos, pin.reference.commit, ...
    cvc5pin.warn_unless_pinned(cvc5) # say on stderr when a cvc5 binary is not the pinned build

Scripts outside `scripts/` add this directory to `sys.path` first.
"""

import re
import subprocess
import sys
import tomllib
from dataclasses import dataclass
from pathlib import Path

ROOT = Path(__file__).resolve().parents[1]
PIN_FILE = ROOT / "cvc5.toml"


@dataclass(frozen=True)
class Reference:
    repository: str
    branch: str
    commit: str


@dataclass(frozen=True)
class Pin:
    commit: str
    logos: str
    reference: Reference

    @property
    def short(self):
        """The commit, abbreviated as cvc5 prints it in `--version`."""
        return self.commit[:10]


def load():
    d = tomllib.loads(PIN_FILE.read_text())
    return Pin(commit=d["commit"], logos=d["logos"], reference=Reference(**d["reference"]))


def logos_pins():
    """Telos's Logos pins: `rev` of `Cpc` in lakefile.toml and of
    `LogosVerification` in verification/lakefile.toml."""
    out = {}
    for path, name in ((ROOT / "lakefile.toml", "Cpc"),
                       (ROOT / "verification" / "lakefile.toml", "LogosVerification")):
        for r in tomllib.loads(path.read_text()).get("require", []):
            if r.get("name") == name:
                out[str(path.relative_to(ROOT))] = r.get("rev")
    return out


def binary_commit(cvc5):
    """The git commit a cvc5 binary was built from, abbreviated as
    `cvc5 --version` prints it (`[git HASH on branch B]`), or None."""
    try:
        out = subprocess.run([cvc5, "--version"], capture_output=True, text=True).stdout
    except (FileNotFoundError, PermissionError):
        return None
    m = re.search(r"\[git ([0-9a-f]+)", out)
    return m.group(1) if m else None


def is_pinned_build(cvc5, need_reference=False):
    """Whether `cvc5` was built from the reference commit (or, unless
    `need_reference`, from the pinned main commit)."""
    pin = load()
    c = binary_commit(cvc5)
    if c is None:
        return False
    ok = [pin.reference.commit] + ([] if need_reference else [pin.commit])
    return any(full.startswith(c) for full in ok)


def warn_unless_pinned(cvc5, need_reference=False):
    """Print a warning on stderr when `cvc5` is not the pinned build. With
    `need_reference`, only the reference build (which has the theory-events
    output tags) counts."""
    if is_pinned_build(cvc5, need_reference):
        return
    pin = load()
    c = binary_commit(cvc5) or "unknown"
    want = (f"the reference build {pin.reference.commit[:10]} ({pin.reference.repository}, "
            f"branch {pin.reference.branch})")
    if not need_reference:
        want += f" or cvc5 main {pin.short}"
    print(f"warning: {cvc5} is built from {c}, not {want} (cvc5.toml)", file=sys.stderr)


def git_show(repo, rev, path):
    """A file of a cvc5 checkout at `rev`, or None."""
    r = subprocess.run(["git", "-C", str(repo), "show", f"{rev}:{path}"],
                       capture_output=True, text=True)
    return r.stdout if r.returncode == 0 else None


def logos_version(get_logos_checker):
    """`LOGOS_VERSION` in the text of cvc5's `contrib/get-logos-checker`."""
    m = re.search(r'^LOGOS_VERSION="([0-9a-f]{40})"', get_logos_checker, re.M)
    return m.group(1) if m else None
