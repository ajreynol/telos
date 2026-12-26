import Telos.Core.Sexp

/-!
# What telos reads a text as

`readSexps` (`Telos/Core/Sexp.lean`) walks over the positions of a string with loops.
`readSexps_eq` says what it reads, for every text: `readChars`, a recursive function on
the characters, which can be compared with the grammar of SMT-LIB. This is the first
step of reading a script; the next ones are not proven yet (`TRUSTED.md`, "Reading the
script").
-/

namespace Telos.Lex

open String

/-- What is after the line of a comment, which ends at a line feed or a carriage return. -/
def afterLine : List Char → List Char
  | [] => []
  | c :: cs => if c == '\n' || c == '\r' then cs else afterLine cs

/-- What is up to the closing quote `q`, with it, and what is after it: `""` is no
closing quote. -/
def quoted (q : Char) : List Char → Option (List Char × List Char)
  | [] => none
  | c :: cs =>
    if c != q then (quoted q cs).map fun (t, r) => (c :: t, r)
    else match cs with
      | [] => some ([c], [])
      | d :: cs' =>
        if q == '"' && d == '"' then (quoted q cs').map fun (t, r) => (c :: d :: t, r)
        else some ([c], d :: cs')

theorem afterLine_le (cs : List Char) : (afterLine cs).length ≤ cs.length := by
  induction cs with
  | nil => simp [afterLine]
  | cons c cs ih => simp only [afterLine]; split <;> simp <;> omega

theorem quoted_append (q : Char) (cs : List Char) :
    ∀ {t r}, quoted q cs = some (t, r) → cs = t ++ r := by
  induction cs using quoted.induct q with
  | case1 => simp [quoted]
  | case2 c cs hc ih =>
    intro t r h
    unfold quoted at h; rw [ite_eq_left hc] at h
    obtain ⟨⟨t', r'⟩, h', heq⟩ := Option.map_eq_some_iff.1 h
    cases heq; simp [← ih h']
  | case3 c hc =>
    intro t r h
    unfold quoted at h; rw [ite_eq_right hc] at h; simp at h
    simp [← h.1, h.2]
  | case4 c hc d cs' hd ih =>
    intro t r h
    unfold quoted at h; rw [ite_eq_right hc] at h; simp only [hd, ite_true] at h
    obtain ⟨⟨t', r'⟩, h', heq⟩ := Option.map_eq_some_iff.1 h
    cases heq; simp [← ih h']
  | case5 c hc d cs' hd =>
    intro t r h
    unfold quoted at h; rw [ite_eq_right hc] at h; simp [hd] at h
    simp [← h.1, ← h.2]

/-- `readSexps` on the characters: what `cs` reads as, after the S-expressions `items`,
the last first, within the open parentheses `parents`, each with the S-expressions
before it. -/
def readChars (parents : List (List Sexp)) (items : List Sexp) : List Char → Option (List Sexp)
  | [] => if parents.isEmpty then some items.reverse else none
  | c :: cs =>
    if c.isWhitespace then readChars parents items cs
    else if c = ';' then readChars parents items (afterLine cs)
    else if c = '(' then readChars (items :: parents) [] cs
    else if c = ')' then match parents with
      | [] => none
      | before :: rest => readChars rest (.expr items.reverse :: before) cs
    else if c == '"' || c == '|' then match _h : quoted c cs with
      | none => none
      | some (t, r) => readChars parents (.atom (String.ofList (c :: t)) :: items) r
    else readChars parents (.atom (String.ofList (c :: cs.takeWhile (!endsSymbol ·))) :: items)
      (cs.dropWhile (!endsSymbol ·))
termination_by cs => cs.length
decreasing_by
  all_goals simp_wf
  · have := afterLine_le cs; omega
  · have := congrArg List.length (quoted_append c cs _h); simp at this; omega
  · have := (List.dropWhile_sublist (!endsSymbol ·) (l := cs)).length_le; omega

/-! ## Positions in a string -/

/-- `p` is after the characters `a` of `s` and before `b`. -/
def At {s : String} (p : s.Pos) (a b : List Char) : Prop := p.Splits (ofList a) (ofList b)

theorem at_start (s : String) : At s.startPos [] s.toList := by
  simp [At]

theorem At.get_nil {s : String} {p : s.Pos} {a} (h : At p a []) : p.get? = none :=
  Pos.get?_eq_none (h.eq_endPos_iff.2 (by simp))

theorem At.get_cons {s : String} {p : s.Pos} {a c b} (h : At p a (c :: b)) : p.get? = some c := by
  have h' : p.Splits (ofList a) (singleton c ++ ofList b) := by
    simpa [At, String.ofList_cons] using h
  have hp := h'.ne_endPos_of_singleton
  rw [Pos.get?_eq_some_get hp]
  have := (h'.eq (Pos.splits_next_right p hp)).2
  simp at this
  exact congrArg some this.1.symm

theorem At.next {s : String} {p : s.Pos} {a c b} (h : At p a (c :: b)) : At p.next! (a ++ [c]) b := by
  have h' : p.Splits (ofList a) (singleton c ++ ofList b) := by
    simpa [At, String.ofList_cons] using h
  have hn : p.next! = p.next h'.ne_endPos_of_singleton := by
    have hp := h'.ne_endPos_of_singleton
    have hp' : p.toSlice ≠ s.toSlice.endPos := by
      intro e; exact hp (by simpa using congrArg Pos.ofToSlice e)
    unfold Pos.next! Slice.Pos.next!
    rw [dite_eq_right hp']; rfl
  rw [At, hn]
  have := h'.next
  rwa [String.singleton_eq_ofList, ← String.ofList_append] at this

theorem At.extract {s : String} {p q : s.Pos} {a u b} (hp : At p a (u ++ b)) (hq : At q (a ++ u) b) :
    s.extract p q = ofList u := by
  have hs := hq.eq_append
  have ho := hp.offset_eq_rawEndPos
  have ho' := hq.offset_eq_rawEndPos
  apply String.toByteArray_inj.1
  rw [String.toByteArray_extract, ho, ho', hs]
  have size (l : List Char) : (ofList l).utf8ByteSize = l.utf8Encode.size := by
    rw [← String.size_toByteArray, String.toByteArray_ofList]
  simp only [String.ofList_append, String.toByteArray_append, String.toByteArray_ofList, String.byteIdx_rawEndPos,
    String.utf8ByteSize_append, size]
  rw [show a.utf8Encode.size + u.utf8Encode.size = (a.utf8Encode ++ u.utf8Encode).size by simp,
    ByteArray.extract_append_size_left, ByteArray.extract_append_eq_right rfl (by simp)]

/-! ## The loops -/

theorem forIn_loop {ε β : Type} (f : Unit → β → Except ε (ForInStep β)) (b : β) :
    forIn Lean.Loop.mk b f = match f () b with
      | .error e => .error e
      | .ok (.done b) => .ok b
      | .ok (.yield b) => forIn Lean.Loop.mk b f := by
  change Lean.Loop.forIn _ _ _ = _
  rw [Lean.Loop.forIn_eq_of_monadTail]
  cases h : f () b with
  | error e => rfl
  | ok x => cases x <;> rfl

theorem line_loop {s : String} {f : Unit → s.Pos → Except String (ForInStep s.Pos)}
    (h0 : ∀ p, p.get? = none → f () p = .ok (.done p))
    (h1 : ∀ p d, p.get? = some d → f () p = if d == '\n' || d == '\r' then .ok (.done p.next!) else .ok (.yield p.next!)) :
    ∀ (cs : List Char) (p : s.Pos) (a : List Char), At p a cs →
      ∃ q a', forIn Lean.Loop.mk p f = .ok q ∧ At q a' (afterLine cs)
  | [], p, a, h => ⟨p, a, by rw [forIn_loop, h0 p h.get_nil], h⟩
  | c :: cs, p, a, h => by
    rw [forIn_loop, h1 p c h.get_cons, afterLine]
    by_cases hc : (c == '\n' || c == '\r') = true
    · exact ⟨p.next!, _, by simp [hc], by simpa [hc] using h.next⟩
    · simpa [hc] using line_loop h0 h1 cs _ _ h.next

theorem bare_loop {s : String} {e : Char → Bool} {f : Unit → s.Pos → Except String (ForInStep s.Pos)}
    (h0 : ∀ p, p.get? = none → f () p = .ok (.done p))
    (h1 : ∀ p d, p.get? = some d → f () p = if e d then .ok (.done p) else .ok (.yield p.next!)) :
    ∀ (cs : List Char) (p : s.Pos) (a : List Char), At p a cs →
      ∃ q, forIn Lean.Loop.mk p f = .ok q ∧ At q (a ++ cs.takeWhile (!e ·)) (cs.dropWhile (!e ·))
  | [], p, a, h => ⟨p, by rw [forIn_loop, h0 p h.get_nil], by simpa using h⟩
  | c :: cs, p, a, h => by
    rw [forIn_loop, h1 p c h.get_cons]
    by_cases hc : e c = true
    · exact ⟨p, by simp [hc], by simpa [hc] using h⟩
    · have ⟨q, hq, hq'⟩ := bare_loop h0 h1 cs _ _ h.next
      exact ⟨q, by simpa [hc] using hq, by simpa [hc] using hq'⟩

theorem quoted_loop {s : String} {q : Char} {f : Unit → s.Pos → Except String (ForInStep s.Pos)}
    (h0 : ∀ p, p.get? = none → ∃ e, f () p = .error e)
    (h1 : ∀ p d, p.get? = some d → f () p = if d == q then
        if q == '"' && p.next!.get? == some '"' then .ok (.yield p.next!.next!) else .ok (.done p.next!)
      else .ok (.yield p.next!)) :
    ∀ (cs : List Char) (p : s.Pos) (a : List Char), At p a cs → match quoted q cs with
      | none => ∃ e, forIn Lean.Loop.mk p f = .error e
      | some (t, r) => ∃ p', forIn Lean.Loop.mk p f = .ok p' ∧ At p' (a ++ t) r := by
  intro cs
  induction cs using quoted.induct q with
  | case1 => intro p a h; obtain ⟨e, he⟩ := h0 p h.get_nil; exact ⟨e, by rw [forIn_loop, he]⟩
  | case2 c cs hc ih =>
    intro p a h
    have := ih _ _ h.next
    rw [forIn_loop, h1 p c h.get_cons]; unfold quoted
    simp only [bne_iff_ne, ne_eq] at hc
    simp only [bne_iff_ne, ne_eq, hc, not_false_eq_true, ite_true, beq_iff_eq, ite_false]
    cases hq : quoted q cs with
    | none => simpa [hq] using this
    | some x => simpa [hq] using this
  | case3 c hc =>
    intro p a h
    rw [forIn_loop, h1 p c h.get_cons]; unfold quoted
    have hn := h.next.get_nil
    simp only [bne_iff_ne, ne_eq, Decidable.not_not] at hc
    simp [hc, hn]
    exact hc ▸ h.next
  | case4 c hc d cs' hd ih =>
    intro p a h
    have := ih _ _ h.next.next
    rw [forIn_loop, h1 p c h.get_cons]; unfold quoted
    have hn := h.next.get_cons
    simp only [bne_iff_ne, ne_eq, Decidable.not_not] at hc
    simp only [Bool.and_eq_true, beq_iff_eq] at hd
    obtain ⟨rfl, rfl⟩ := hd
    subst hc
    cases hq : quoted '"' cs' with
    | none => simpa [hq, hn] using this
    | some x => simpa [hq, hn] using this
  | case5 c hc d cs' hd =>
    intro p a h
    rw [forIn_loop, h1 p c h.get_cons]; unfold quoted
    have hn := h.next.get_cons
    simp only [bne_iff_ne, ne_eq, Decidable.not_not] at hc
    subst hc
    have hd' : ¬ (c = '"' ∧ d = '"') := by simpa using hd
    simp [hn, hd']
    exact h.next

/-- **What `readSexps` reads, on characters.** -/
theorem readSexps_eq (s : String) : (readSexps s).toOption = readChars [] [] s.toList := by
  unfold readSexps
  simp only [bind, pure, Except.bind, Except.pure, throw, throwThe, MonadExceptOf.throw]
  generalize hf : (fun (_ : Unit) (st : List (List Sexp) × List Sexp × s.Pos) => _) = f
  suffices key : ∀ n (cs : List Char), cs.length ≤ n → ∀ ps is p a, At p a cs →
      (match forIn Lean.Loop.mk (ps, is, p) f with
        | .error _ => none
        | .ok v => if v.1.isEmpty then some v.2.1.reverse else none) = readChars ps is cs by
    have := key _ _ (Nat.le_refl _) [] [] _ _ (at_start s)
    rw [← this]
    cases forIn Lean.Loop.mk (([] : List (List Sexp)), ([] : List Sexp), s.startPos) f with
    | error e => rfl
    | ok v => cases hv : v.1.isEmpty <;> simp [hv, Except.toOption]
  intro n
  induction n with
  | zero =>
    intro cs hn ps is p a h
    obtain rfl : cs = [] := List.eq_nil_of_length_eq_zero (by omega)
    rw [forIn_loop, readChars, ← hf]
    simp [h.get_nil]
  | succ n ih =>
    intro cs hn ps is p a h
    match cs, hn, h with
    | [], _, h =>
      rw [forIn_loop, readChars, ← hf]
      simp [h.get_nil]
    | c :: cs, hn, h =>
      simp only [List.length_cons] at hn
      have hnx := h.next
      rw [forIn_loop, readChars.eq_def]
      by_cases hw : c.isWhitespace = true
      · have : f () (ps, is, p) = .ok (.yield (ps, is, p.next!)) := by rw [← hf]; simp [h.get_cons, hw]
        rw [this]; simpa [hw] using ih cs (by omega) ps is _ _ hnx
      by_cases h1 : c = ';'
      · subst h1
        have ⟨q, a', hq, hq'⟩ := line_loop (s := s) (f := fun _ r => match r.get? with
            | some d => if (d == '\n' || d == '\r') = true then .ok (.done r.next!) else .ok (.yield r.next!)
            | _ => .ok (.done r)) (by intro p h; simp [h]) (by intro p d h; simp [h]) cs _ _ hnx
        have : f () (ps, is, p) = .ok (.yield (ps, is, q)) := by
          rw [← hf]; simp only [h.get_cons, hw]; erw [hq]; rfl
        have hle := afterLine_le cs
        rw [this]; simpa using ih _ (by omega) ps is _ _ hq'
      by_cases h2 : c = '('
      · subst h2
        have : f () (ps, is, p) = .ok (.yield (is :: ps, [], p.next!)) := by rw [← hf]; simp [h.get_cons]
        rw [this]; simpa using ih cs (by omega) _ _ _ _ hnx
      by_cases h3 : c = ')'
      · subst h3
        cases ps with
        | nil =>
          have : ∃ e, f () ([], is, p) = .error e := by rw [← hf]; simp [h.get_cons]
          obtain ⟨e, he⟩ := this
          rw [he]; simp
        | cons b ps =>
          have : f () (b :: ps, is, p) = .ok (.yield (ps, .expr is.reverse :: b, p.next!)) := by
            rw [← hf]; simp [h.get_cons]
          rw [this]; simpa using ih cs (by omega) _ _ _ _ hnx
      by_cases h4 : (c == '"' || c == '|') = true
      · have hl := quoted_loop (s := s) (q := c) (f := fun _ r => match r.get? with
            | some d => if (d == c) = true then
                if (c == '"' && r.next!.get? == some '"') = true then .ok (.yield r.next!.next!)
                else .ok (.done r.next!)
              else .ok (.yield r.next!)
            | _ => .error (toString "offset " ++ toString r.offset.byteIdx ++ toString ": unexpected end of input"))
            (by intro p h; exact ⟨_, by simp only [h]; rfl⟩) (by intro p d h; simp [h]) cs _ _ hnx
        cases hq : quoted c cs with
        | none =>
          rw [hq] at hl
          obtain ⟨e, he⟩ := hl
          have : f () (ps, is, p) = .error e := by
            rw [← hf]; simp only [h.get_cons, hw, h4, ite_true]; erw [he]; simp
          rw [this]; simp only [hw, h1, h2, h3, h4, ite_true, ite_false, Bool.false_eq_true]
          split
          · rfl
          · next h' => rw [hq] at h'; cases h'
        | some x =>
          obtain ⟨t, r⟩ := x
          rw [hq] at hl
          obtain ⟨p', hp, hp'⟩ := hl
          have hcs := quoted_append c cs hq
          have hlen := congrArg List.length hcs
          simp only [List.length_append] at hlen
          have hx : s.extract p p' = ofList (c :: t) :=
            At.extract (a := a) (b := r) (by rw [hcs] at h; simpa using h) (by simpa using hp')
          have : f () (ps, is, p) = .ok (.yield (ps, .atom (ofList (c :: t)) :: is, p')) := by
            rw [← hf]; simp only [h.get_cons, hw, h4, ite_true]; erw [hp]; simp [hx]
          rw [this]
          refine (ih r (by omega) ps (.atom (ofList (c :: t)) :: is) _ _ hp').trans ?_
          simp only [hw, h1, h2, h3, h4, ite_true, ite_false, Bool.false_eq_true]
          split
          · next h' => rw [hq] at h'; cases h'
          · next h' => rw [hq] at h'; cases h'; rfl
      · have ⟨q, hq, hq'⟩ := bare_loop (s := s) (e := endsSymbol) (f := fun _ r => match r.get? with
            | some d => if endsSymbol d = true then .ok (.done r) else .ok (.yield r.next!)
            | _ => .ok (.done r)) (by intro p h; simp [h]) (by intro p d h; simp [h]) cs _ _ hnx
        have hlen := (List.dropWhile_sublist (!endsSymbol ·) (l := cs)).length_le
        have hx : s.extract p q = ofList (c :: cs.takeWhile (!endsSymbol ·)) :=
          At.extract (a := a) (b := cs.dropWhile (!endsSymbol ·)) (by simpa using h) (by simpa using hq')
        have : f () (ps, is, p) = .ok (.yield (ps, .atom (ofList (c :: cs.takeWhile (!endsSymbol ·))) :: is, q)) := by
          rw [← hf]; simp only [h.get_cons, hw, h4]; erw [hq]; simp [hx]
        rw [this]
        simpa [hw, h1, h2, h3, h4] using ih _ (by omega) ps _ _ _ hq'

end Telos.Lex
