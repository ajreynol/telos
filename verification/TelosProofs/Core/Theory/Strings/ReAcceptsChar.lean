import Telos.Core.Theory.Strings.ReComposite

/-!
# One character against a regular expression

`acceptsChar c r` is the nullability of the derivative of `r` by `c`
(`acceptsChar?_eq`), which the inclusion search asks for without building the
derivative.
-/

namespace Telos.ReComposite

/-- The operator on nullability. -/
private def comb : Binary → Bool → Bool → Bool
  | .union, a, b => a || b
  | _, a, b => a && b

private theorem nullable_binary (op : Binary) (a b : Regex) :
    nullable (.binary op a b) = comb op (nullable a) (nullable b) := by
  cases op <;> rfl

private theorem comb_nil (op : Binary) (a : Bool) : comb op a (nullable op.nil) = a := by
  cases op <;> cases a <;> rfl

private theorem comb_assoc (op : Binary) (a b c : Bool) : comb op (comb op a b) c = comb op a (comb op b c) := by
  cases op <;> cases a <;> cases b <;> cases c <;> rfl

private theorem comb_comm (op : Binary) (a b : Bool) : comb op a b = comb op b a := by
  cases op <;> cases a <;> cases b <;> rfl

private theorem comb_self (op : Binary) (a : Bool) : comb op a a = a := by
  cases op <;> cases a <;> rfl

/-- The nullability of a list before `t`. -/
private def folded (op : Binary) (xs : List Regex) (t : Bool) : Bool :=
  xs.foldr (fun x acc => comb op (nullable x) acc) t

private theorem nullable_foldr (op : Binary) (xs : List Regex) (b : Regex) :
    nullable (xs.foldr (.binary op) b) = folded op xs (nullable b) := by
  induction xs with
  | nil => rfl
  | cons x xs ih => rw [List.foldr_cons, nullable_binary, ih]; rfl

private theorem folded_comb (op : Binary) (xs : List Regex) (t u : Bool) :
    folded op xs (comb op t u) = comb op (folded op xs t) u := by
  induction xs with
  | nil => rfl
  | cons x xs ih => simp only [folded, List.foldr_cons] at ih ⊢; rw [ih, comb_assoc]

private theorem components_nullable {op : Binary} : {r : Regex} → {xs : List Regex} →
    components? op r = some xs → nullable r = folded op xs (nullable op.nil)
  | .binary k a b, xs, h => by
    unfold components? at h
    split at h
    · rename_i hk
      obtain rfl := beq_iff_eq.mp hk
      cases hb : components? k b with
      | none => simp [hb] at h
      | some ys =>
        obtain rfl : a :: ys = xs := by simpa [hb] using h
        rw [nullable_binary, components_nullable hb]; rfl
    · cases h
  | .empty, xs, h | .all, xs, h | .allchar, xs, h | .word _, xs, h | .range .., xs, h | .star _, xs, h
  | .complement _, xs, h => by
    unfold components? at h
    split at h
    · rename_i hn
      obtain rfl : [] = xs := by simpa using h
      rw [beq_iff_eq.mp hn]; rfl
    · cases h

private theorem folded_mem {op : Binary} {xs : List Regex} {x : Regex} (hx : x ∈ xs) (t : Bool) :
    comb op (nullable x) (folded op xs t) = folded op xs t := by
  induction xs with
  | nil => cases hx
  | cons y ys ih =>
    simp only [folded, List.foldr_cons] at ih ⊢
    rcases List.mem_cons.mp hx with rfl | hx
    · rw [← comb_assoc, comb_self]
    · rw [← comb_assoc, comb_comm op (nullable x), comb_assoc, ih hx]

/-- What `minus` removes is in the other list. -/
private theorem folded_minus (op : Binary) : (xs ys zs : List Regex) → (∀ y ∈ ys, y ∈ zs) → (t : Bool) →
    folded op (minus xs ys) (folded op zs t) = folded op xs (folded op zs t)
  | [], _, _, _, _ => rfl
  | x :: xs, ys, zs, h, t => by
    unfold minus
    split
    · rename_i hc
      have hx : x ∈ zs := h x (by simpa using hc)
      rw [folded_minus op xs (ys.erase x) zs (fun y hy => h y (List.mem_of_mem_erase hy)) t]
      have e : folded op xs (folded op zs t) = folded op xs (comb op (folded op zs t) (nullable x)) := by
        rw [comb_comm, folded_mem hx]
      show _ = comb op (nullable x) (folded op xs (folded op zs t))
      rw [comb_comm, ← folded_comb, ← e]
    · exact congrArg (comb op (nullable x)) (folded_minus op xs ys zs h t)

private theorem insert_nullable {op : Binary} {elem list r : Regex} (h : insert? op elem list = some r) :
    nullable r = comb op (nullable elem) (nullable list) := by
  unfold insert? at h
  cases hs : components? op list with
  | none => simp [hs] at h
  | some xs =>
    have hr : (if xs.contains elem then list else .binary op elem list) = r := by simpa [hs] using h
    rw [← hr]
    split
    · rename_i hc
      rw [components_nullable hs, folded_mem (by simpa using hc)]
    · rw [nullable_binary]

private theorem mergeAC_nullable {op : Binary} (ho : op ≠ .concat) {a b r : Regex} (h : mergeAC? op a b = some r) :
    nullable r = comb op (nullable a) (nullable b) := by
  unfold mergeAC? at h
  split at h
  · rename_i ha
    obtain rfl := beq_iff_eq.mp ha
    cases op <;> first | contradiction | (cases h; simp [comb, nullable])
  split at h
  · rename_i _ he
    obtain rfl := beq_iff_eq.mp he
    cases h; rw [comb_self]
  split at h
  · split at h
    · cases hx : components? op a with
      | none => simp [hx] at h
      | some xs =>
        cases hy : components? op b with
        | none => simp [hx, hy] at h
        | some ys =>
          have hr : (minus xs ys).foldr (.binary op) b = r := by simpa [hx, hy] using h
          rw [← hr, nullable_foldr, components_nullable hy, folded_minus op xs ys ys (fun _ h => h),
            ← components_nullable hy, components_nullable hx, ← folded_comb]
          congr 1
          rw [comb_comm, comb_nil]
    · rw [insert_nullable h, comb_comm]
  split at h
  · exact insert_nullable h
  · cases h
    simp only [chain, List.foldr_cons, List.foldr_nil, nullable_binary, comb_nil]

private theorem mergeConcat_nullable {a b r : Regex} (h : mergeConcat? a b = some r) :
    nullable r = (nullable a && nullable b) := by
  unfold mergeConcat? at h
  split at h
  · split at h
    · unfold append? at h
      cases hx : components? .concat a with
      | none => simp [hx] at h
      | some xs =>
        cases hy : components? .concat b with
        | none => simp [hx, hy] at h
        | some ys =>
          have hr : xs.foldr (.binary .concat) b = r := by simpa [hx, hy] using h
          rw [← hr, nullable_foldr, components_nullable hx]
          show _ = comb .concat _ _
          rw [← folded_comb]
          congr 1
    · split at h
      · rename_i _ ha
        obtain rfl := beq_iff_eq.mp ha
        cases h; rfl
      · cases h; rfl
  · split at h
    · rename_i _ ha
      obtain rfl := beq_iff_eq.mp ha
      cases h; rfl
    split at h
    · rename_i _ _ ha
      obtain rfl := beq_iff_eq.mp ha
      cases h; rfl
    split at h
    · rename_i _ _ _ hb
      obtain rfl := beq_iff_eq.mp hb
      cases h; simp [nullable]
    · cases h
      simp [chain, nullable, Binary.nil]

/-- The derivative is nullable if the regex accepts the character. -/
theorem nullable_derive (c : Nat) {r d : Regex} (h : derive? c r = some d) : nullable d = acceptsChar c r := by
  induction r generalizing d with
  | empty => cases h; rfl
  | all => cases h; rfl
  | allchar => cases h; rfl
  | word w =>
    cases w with
    | nil => cases h; rfl
    | cons x xs =>
      simp only [derive?, Option.some.injEq] at h
      subst h
      unfold acceptsChar
      split <;> simp_all [nullable]
  | range lo hi =>
    simp only [derive?, Option.some.injEq] at h
    subst h
    unfold acceptsChar
    split <;> simp_all [nullable]
  | star a ih =>
    cases hd : derive? c a with
    | none => simp [derive?, hd] at h
    | some v =>
      have hm : mergeConcat? v (.star a) = some d := by simpa [derive?, hd] using h
      rw [mergeConcat_nullable hm, ih hd]
      simp [nullable, acceptsChar]
  | complement a ih =>
    cases hd : derive? c a with
    | none => simp [derive?, hd] at h
    | some v =>
      have he : Regex.complement v = d := by simpa [derive?, hd] using h
      rw [← he, nullable, ih hd]; rfl
  | binary k a b iha ihb =>
    cases hd : derive? c a with
    | none => cases k <;> simp [derive?, hd] at h
    | some v =>
      cases k with
      | concat =>
        simp only [derive?, hd, Option.bind_eq_bind, Option.bind_some] at h
        cases hm : mergeConcat? v b with
        | none => simp [hm] at h
        | some l =>
          have hl : nullable l = (acceptsChar c a && nullable b) := by rw [mergeConcat_nullable hm, iha hd]
          cases hn : nullable a with
          | false =>
            obtain rfl : l = d := by simpa [hm, hn] using h
            simp [acceptsChar, hl, hn]
          | true =>
            cases hr : derive? c b with
            | none => simp [hm, hn, hr] at h
            | some t =>
              have hu : mergeAC? .union t l = some d := by simpa [hm, hn, hr] using h
              rw [mergeAC_nullable (by simp) hu, ihb hr, hl]
              simp [comb, acceptsChar, hn, Bool.or_comm]
      | union | inter =>
        cases hr : derive? c b with
        | none => simp [derive?, hd, hr] at h
        | some t =>
          first
            | (have hu : mergeAC? .union v t = some d := by simpa [derive?, hd, hr] using h
               rw [mergeAC_nullable (by simp) hu, iha hd, ihb hr]; rfl)
            | (have hu : mergeAC? .inter v t = some d := by simpa [derive?, hd, hr] using h
               rw [mergeAC_nullable (by simp) hu, iha hd, ihb hr]; rfl)

/-! A proper regex has a derivative, which is proper. -/

private theorem nil_proper (op : Binary) : proper op.nil = true := by cases op <;> rfl

private theorem proper_binary {op : Binary} {a b : Regex} (ha : proper a = true) (hb : proper b = true)
    (h : hasHead op b = true ∨ b = op.nil) : proper (.binary op a b) = true := by
  simp only [proper, ha, hb, Bool.true_and, Bool.or_eq_true, beq_iff_eq]; exact h

private theorem proper_foldr {op : Binary} {xs : List Regex} {b : Regex} (hx : ∀ x ∈ xs, proper x = true)
    (hb : proper b = true) (h : hasHead op b = true ∨ b = op.nil) :
    proper (xs.foldr (.binary op) b) = true ∧
      (hasHead op (xs.foldr (.binary op) b) = true ∨ xs.foldr (.binary op) b = op.nil) := by
  induction xs with
  | nil => exact ⟨hb, h⟩
  | cons x xs ih =>
    have ⟨h₁, h₂⟩ := ih fun y hy => hx y (List.mem_cons_of_mem _ hy)
    exact ⟨proper_binary (hx x List.mem_cons_self) h₁ h₂, .inl (by simp [hasHead])⟩

private theorem proper_components {op : Binary} : {r : Regex} → proper r = true →
    (hasHead op r = true ∨ r = op.nil) → ∃ xs, components? op r = some xs ∧ ∀ x ∈ xs, proper x = true
  | .binary k a b, hp, h => by
    have hk : k = op := by
      rcases h with h | h
      · exact beq_iff_eq.mp h
      · cases op <;> cases h
    subst hk
    simp only [proper, Bool.and_eq_true, Bool.or_eq_true, beq_iff_eq] at hp
    obtain ⟨xs, hxs, hx⟩ := proper_components (op := k) hp.1.2 hp.2
    refine ⟨a :: xs, by simp [components?, hxs], fun x hm => ?_⟩
    rcases List.mem_cons.mp hm with rfl | hm
    · exact hp.1.1
    · exact hx x hm
  | .empty, _, h | .all, _, h | .allchar, _, h | .word _, _, h | .range .., _, h | .star _, _, h
  | .complement _, _, h => by
    have hn := h.resolve_left (by simp [hasHead])
    exact ⟨[], by unfold components?; rw [ite_eq_left (beq_iff_eq.mpr hn)], fun x hx => by cases hx⟩

private theorem minus_mem : {xs ys : List Regex} → {x : Regex} → x ∈ minus xs ys → x ∈ xs
  | [], _, _, h => by simp [minus] at h
  | a :: as, ys, x, h => by
    unfold minus at h
    split at h
    · exact List.mem_cons_of_mem _ (minus_mem h)
    · rcases List.mem_cons.mp h with rfl | h
      · exact List.mem_cons_self
      · exact List.mem_cons_of_mem _ (minus_mem h)

private theorem proper_insert {op : Binary} {elem list : Regex} (he : proper elem = true) (hl : proper list = true)
    (h : hasHead op list = true) : ∃ r, insert? op elem list = some r ∧ proper r = true := by
  obtain ⟨xs, hxs, -⟩ := proper_components hl (.inl h)
  refine ⟨if xs.contains elem then list else .binary op elem list, by simp [insert?, hxs], ?_⟩
  split
  · exact hl
  · exact proper_binary he hl (.inl h)

private theorem proper_pair {op : Binary} {a b : Regex} (ha : proper a = true) (hb : proper b = true) :
    proper (chain op [a, b]) = true :=
  proper_binary ha (proper_binary hb (nil_proper op) (.inr rfl)) (.inl (by simp [hasHead]))

private theorem proper_mergeAC (op : Binary) {a b : Regex} (ha : proper a = true) (hb : proper b = true) :
    ∃ r, mergeAC? op a b = some r ∧ proper r = true := by
  unfold mergeAC?
  split
  · refine ⟨_, rfl, ?_⟩
    split
    · exact hb
    · rfl
  split
  · exact ⟨a, rfl, ha⟩
  split
  · rename_i hha
    split
    · rename_i hhb
      obtain ⟨xs, hxs, hx⟩ := proper_components ha (.inl hha)
      obtain ⟨ys, hys, -⟩ := proper_components hb (.inl hhb)
      exact ⟨(minus xs ys).foldr (.binary op) b, by simp [hxs, hys],
        (proper_foldr (fun x h => hx x (minus_mem h)) hb (.inl hhb)).1⟩
    · exact proper_insert hb ha hha
  split
  · rename_i hhb
    exact proper_insert ha hb hhb
  · exact ⟨_, rfl, proper_pair ha hb⟩

private theorem proper_mergeConcat {a b : Regex} (ha : proper a = true) (hb : proper b = true) :
    ∃ r, mergeConcat? a b = some r ∧ proper r = true := by
  unfold mergeConcat?
  split
  · rename_i hhb
    split
    · rename_i hha
      obtain ⟨xs, hxs, hx⟩ := proper_components ha (.inl hha)
      obtain ⟨ys, hys, -⟩ := proper_components hb (.inl hhb)
      exact ⟨xs.foldr (.binary .concat) b, by simp [append?, hxs, hys], (proper_foldr hx hb (.inl hhb)).1⟩
    · split
      · exact ⟨_, rfl, rfl⟩
      · exact ⟨_, rfl, proper_binary ha hb (.inl hhb)⟩
  · split
    · exact ⟨_, rfl, rfl⟩
    split
    · exact ⟨_, rfl, hb⟩
    split
    · exact ⟨_, rfl, ha⟩
    · exact ⟨_, rfl, proper_pair ha hb⟩

private theorem proper_derive (c : Nat) {r : Regex} (h : proper r = true) :
    ∃ d, derive? c r = some d ∧ proper d = true := by
  induction r with
  | empty | all | allchar => exact ⟨_, rfl, rfl⟩
  | word w =>
    cases w with
    | nil => exact ⟨_, rfl, rfl⟩
    | cons x xs => refine ⟨_, rfl, ?_⟩; split <;> rfl
  | range lo hi => refine ⟨_, rfl, ?_⟩; split <;> rfl
  | star a ih =>
    obtain ⟨d, hd, hp⟩ := ih h
    obtain ⟨m, hm, hq⟩ := proper_mergeConcat (b := .star a) hp h
    exact ⟨m, by simp [derive?, hd, hm], hq⟩
  | complement a ih =>
    obtain ⟨d, hd, hp⟩ := ih h
    exact ⟨.complement d, by simp [derive?, hd], hp⟩
  | binary k a b iha ihb =>
    simp only [proper, Bool.and_eq_true] at h
    obtain ⟨d, hd, hp⟩ := iha h.1.1
    obtain ⟨e, he, hq⟩ := ihb h.1.2
    cases k with
    | concat =>
      obtain ⟨m, hm, hr⟩ := proper_mergeConcat hp h.1.2
      cases hn : nullable a with
      | false => exact ⟨m, by simp [derive?, hd, hm, hn], hr⟩
      | true =>
        obtain ⟨u, hu, hs⟩ := proper_mergeAC .union hq hr
        exact ⟨u, by simp [derive?, hd, hm, hn, he, hu], hs⟩
    | union =>
      obtain ⟨u, hu, hs⟩ := proper_mergeAC .union hp hq
      exact ⟨u, by simp [derive?, hd, he, hu], hs⟩
    | inter =>
      obtain ⟨u, hu, hs⟩ := proper_mergeAC .inter hp hq
      exact ⟨u, by simp [derive?, hd, he, hu], hs⟩

/-- `acceptsChar?` is what the derivative tells. -/
theorem acceptsChar?_eq (c : Nat) (r : Regex) : acceptsChar? c r = (derive? c r).map nullable := by
  unfold acceptsChar?
  split
  · rename_i h
    obtain ⟨d, hd, -⟩ := proper_derive c h
    rw [hd, Option.map_some, nullable_derive c hd]
  · rfl

end Telos.ReComposite
