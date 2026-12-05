module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Manuel Bodirsky, Marcin Kozik, Florent
   Madelaine, Barnaby Martin, Michal Wrona, "Model-checking positive equality free logic on a
   fixed structure (direttissima)", arXiv:2408.13840, https://arxiv.org/abs/2408.13840. Original
   paper copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2408_13840.Defs

/-!
# Semantic Quantifier Pushdown and Atomic Prefix Signature Table (`lem:easy`)

Provides the semantic quantifier-pushdown evaluator (`canonicalEval`), finite atomic-prefix
signature invariance (`atomSigOf`, `models_applyPrefix_rel_eq_of_sig_eq`), and the finite
lookup table `atomTruthTable` used by `LogSpaceMachine.lean` and `LogSpace.lean` to prove
Lemma `lem:easy` (`main.tex:287-293`).
-/

public section

namespace Papers.arxiv_2408_13840

open FirstOrder FirstOrder.Language Cslib.Logic

section SemanticPushdown

/-- Maximum relation arity in a finite vocabulary `v`. -/
@[expose] def logMaxArity {L : Language.{0, 0}} (v : Vocabulary L) : ℕ :=
  (List.finRange v.count).foldl (fun acc idx => max acc (v.symbol idx).1) 0

/-- Every relation symbol arity in `v` is at most `logMaxArity v`. -/
theorem arity_le_logMaxArity {L : Language.{0, 0}} (v : Vocabulary L) (idx : Fin v.count) :
    (v.symbol idx).1 ≤ logMaxArity v := by
  have haux : ∀ (l : List (Fin v.count)) (acc : ℕ),
      (idx ∈ l ∨ (v.symbol idx).1 ≤ acc) →
      (v.symbol idx).1 ≤ l.foldl (fun a j => max a (v.symbol j).1) acc := by
    intro l
    induction l with
    | nil =>
      intro acc h; rcases h with h | h
      · simp at h
      · exact h
    | cons j l ih =>
      intro acc h; apply ih
      rcases h with h | h
      · rw [List.mem_cons] at h
        rcases h with rfl | h
        · exact Or.inr (le_max_right _ _)
        · exact Or.inl h
      · exact Or.inr (h.trans (le_max_left _ _))
  exact haux _ 0 (Or.inl (List.mem_finRange idx))

/-- Three-way order comparison returning `0` for `<`, `1` for `=`, and `2` for `>`. -/
@[expose] def cmp3 (a b : ℕ) : Fin 3 :=
  if a < b then 0 else if a = b then 1 else 2

/-- Strictly monotone maps preserve `cmp3`. -/
theorem cmp3_strictMono {f : ℕ → ℕ} (hf : ∀ a b, a < b → f a < f b) (a b : ℕ) :
    cmp3 (f a) (f b) = cmp3 a b := by
  rcases lt_trichotomy a b with hlt | rfl | hgt
  · have hlt' := hf a b hlt
    simp [cmp3, hlt, hlt']
  · simp [cmp3]
  · have hgt' := hf b a hgt
    have h1 : ¬ a < b := Nat.not_lt_of_gt hgt
    have h2 : a ≠ b := Nat.ne_of_gt hgt
    have h1' : ¬ f a < f b := Nat.not_lt_of_gt hgt'
    have h2' : f a ≠ f b := Nat.ne_of_gt hgt'
    simp [cmp3, h1, h2, h1', h2']

/-- `cmp3 a b = 0` whenever `a < b`. -/
theorem cmp3_of_lt {a b : ℕ} (h : a < b) : cmp3 a b = 0 := by
  simp [cmp3, h]

/-- `cmp3 a a = 1`. -/
@[simp] theorem cmp3_self (a : ℕ) : cmp3 a a = 1 := by
  simp [cmp3]

/-- `cmp3 a b = 2` whenever `b < a`. -/
theorem cmp3_of_gt {a b : ℕ} (h : b < a) : cmp3 a b = 2 := by
  have h1 : ¬ a < b := Nat.not_lt_of_gt h
  have h2 : a ≠ b := Nat.ne_of_gt h
  simp [cmp3, h1, h2]

/-- Index of the innermost (rightmost) binding of `x` in quantifier prefix `qs`. -/
@[expose] def lastBindPos : List (QKind × ℕ) → ℕ → ℕ
  | [], _ => 0
  | (_, _) :: rest, x =>
    if rest.any (fun p => decide (p.2 = x)) then lastBindPos rest x + 1 else 0

/-- Quantifier kind (`true` for `∃`, `false` for `∀`) of the innermost binding of `x` in `qs`. -/
@[expose] def lastBindKind : List (QKind × ℕ) → ℕ → Bool
  | [], _ => false
  | (qk, _) :: rest, x =>
    if rest.any (fun p => decide (p.2 = x)) then lastBindKind rest x else decide (qk = .ex)

/-- Properties of `lastBindPos` and `lastBindKind` when `x` occurs in `qs`. -/
theorem lastBind_spec :
    ∀ (qs : List (QKind × ℕ)) (x : ℕ),
      qs.any (fun p => decide (p.2 = x)) = true →
      ∃ hlt : lastBindPos qs x < qs.length,
        (qs[lastBindPos qs x]'hlt).2 = x ∧
        lastBindKind qs x = decide ((qs[lastBindPos qs x]'hlt).1 = .ex) ∧
        ∀ (j : ℕ) (hj : j < qs.length), lastBindPos qs x < j → (qs[j]'hj).2 ≠ x
  | [], _, h => by simp at h
  | (qk, y) :: rest, x, h => by
    by_cases hr : rest.any (fun p => decide (p.2 = x)) = true
    · obtain ⟨hlt, hvar, hkind, hmax⟩ := lastBind_spec rest x hr
      refine ⟨by simp [lastBindPos, hr]; omega, ?_, ?_, ?_⟩
      · simpa [lastBindPos, hr] using hvar
      · simpa [lastBindPos, lastBindKind, hr] using hkind
      · intro j hj hgt
        cases j with
        | zero => simp [lastBindPos, hr] at hgt
        | succ j' =>
          simp only [lastBindPos, hr, ↓reduceIte] at hgt
          exact hmax j' (Nat.lt_of_succ_lt_succ hj) (Nat.lt_of_succ_lt_succ hgt)
    · have hrf : rest.any (fun p => decide (p.2 = x)) = false := Bool.eq_false_iff.mpr hr
      have hy : y = x := by
        simp only [List.any_cons, hrf, Bool.or_false, decide_eq_true_eq] at h
        exact h
      refine ⟨by simp [lastBindPos, hrf], ?_, ?_, ?_⟩
      · simp [lastBindPos, hrf, hy]
      · simp [lastBindPos, lastBindKind, hrf]
      · intro j hj hgt
        cases j with
        | zero => simp [lastBindPos, hrf] at hgt
        | succ j' =>
          intro hxj
          have hmem : (rest[j']'(Nat.lt_of_succ_lt_succ hj)) ∈ rest := List.getElem_mem _
          have : rest.any (fun p => decide (p.2 = x)) = true :=
            List.any_eq_true.mpr ⟨_, hmem, decide_eq_true hxj⟩
          exact hr this

/-- Characterization of `lastBindPos` as the unique rightmost index binding `x`. -/
theorem lastBindPos_eq_of_rightmost {qs : List (QKind × ℕ)} {x p : ℕ}
    (hp : p < qs.length) (hvar : (qs[p]'hp).2 = x)
    (hmax : ∀ (j : ℕ) (hj : j < qs.length), p < j → (qs[j]'hj).2 ≠ x) :
    lastBindPos qs x = p := by
  have hmem : qs.any (fun q => decide (q.2 = x)) = true :=
    List.any_eq_true.mpr ⟨qs[p]'hp, List.getElem_mem hp, decide_eq_true hvar⟩
  obtain ⟨hlt, hvar', _, hmax'⟩ := lastBind_spec qs x hmem
  rcases lt_trichotomy (lastBindPos qs x) p with h1 | h2 | h3
  · exact absurd hvar (hmax' p hp h1)
  · exact h2
  · exact absurd hvar' (hmax _ hlt h3)

/-- Finite atomic-prefix signature: relation index, innermost quantifier kind per argument, and
pairwise `cmp3` ordering of innermost binder positions. -/
abbrev AtomSig {L : Language.{0, 0}} (v : Vocabulary L) : Type :=
  Fin v.count × (Fin (logMaxArity v) → Bool) ×
    (Fin (logMaxArity v) → Fin (logMaxArity v) → Fin 3)

/-- Compute the `AtomSig v` of an atom `(idx, args)` under quantifier prefix `qs`. -/
@[expose] def atomSigOf {L : Language.{0, 0}} (v : Vocabulary L)
    (qs : List (QKind × ℕ)) (idx : Fin v.count)
    (args : Fin (v.symbol idx).1 → ℕ) : AtomSig v :=
  (idx,
   fun i => if h : i.1 < (v.symbol idx).1 then lastBindKind qs (args ⟨i.1, h⟩) else false,
   fun i j =>
     if hi : i.1 < (v.symbol idx).1 then
       if hj : j.1 < (v.symbol idx).1 then
         cmp3 (lastBindPos qs (args ⟨i.1, hi⟩)) (lastBindPos qs (args ⟨j.1, hj⟩))
       else 1
     else 1)

/-- Extensionality intro lemma for equality with `atomSigOf`. -/
theorem eq_atomSigOf {L : Language.{0, 0}} (v : Vocabulary L)
    {qs : List (QKind × ℕ)} {idx : Fin v.count}
    {args : Fin (v.symbol idx).1 → ℕ}
    {bk : Fin (logMaxArity v) → Bool}
    {ord : Fin (logMaxArity v) → Fin (logMaxArity v) → Fin 3}
    (hbk : ∀ i : Fin (logMaxArity v),
      bk i = if h : i.1 < (v.symbol idx).1 then lastBindKind qs (args ⟨i.1, h⟩) else false)
    (hord : ∀ i j : Fin (logMaxArity v),
      ord i j =
        if hi : i.1 < (v.symbol idx).1 then
          if hj : j.1 < (v.symbol idx).1 then
            cmp3 (lastBindPos qs (args ⟨i.1, hi⟩)) (lastBindPos qs (args ⟨j.1, hj⟩))
          else 1
        else 1) :
    (idx, bk, ord) = atomSigOf v qs idx args :=
  Prod.ext rfl (Prod.ext (funext hbk) (funext fun i => funext fun j => hord i j))

/-- Canonical semantic pushdown evaluator for closed prefixes `applyPrefix qs φ`. -/
@[expose] noncomputable def canonicalEval {L : Language.{0, 0}} (B : Type*) [L.Structure B] :
    List (QKind × ℕ) → PEFFormula L → Bool
  | qs, .rel r args =>
    let _ := Classical.propDecidable
    decide ((applyPrefix qs (.rel r args)).Models B)
  | qs, .and φ ψ => canonicalEval B qs φ && canonicalEval B qs ψ
  | qs, .or φ ψ => canonicalEval B qs φ || canonicalEval B qs ψ
  | qs, .all x φ => canonicalEval B (qs ++ [(.all, x)]) φ
  | qs, .ex x φ => canonicalEval B (qs ++ [(.ex, x)]) φ

/-- `canonicalEval` on a relation atom holds iff `applyPrefix qs (.rel r args)` models `B`. -/
theorem canonicalEval_rel_eq_true_iff {L : Language.{0, 0}} (B : Type*) [L.Structure B]
    (qs : List (QKind × ℕ)) {n : ℕ} (r : L.Relations n) (args : Fin n → ℕ) :
    canonicalEval B qs (.rel r args) = true ↔ (applyPrefix qs (.rel r args)).Models B := by
  classical simp [canonicalEval]

/-- `canonicalEval` distributes over conjunction. -/
@[simp] theorem canonicalEval_and {L : Language.{0, 0}} (B : Type*) [L.Structure B]
    (qs : List (QKind × ℕ)) (φ ψ : PEFFormula L) :
    canonicalEval B qs (φ.and ψ) = (canonicalEval B qs φ && canonicalEval B qs ψ) := rfl

/-- `canonicalEval` distributes over disjunction. -/
@[simp] theorem canonicalEval_or {L : Language.{0, 0}} (B : Type*) [L.Structure B]
    (qs : List (QKind × ℕ)) (φ ψ : PEFFormula L) :
    canonicalEval B qs (φ.or ψ) = (canonicalEval B qs φ || canonicalEval B qs ψ) := rfl

/-- `canonicalEval` pushes a universal quantifier into the prefix. -/
@[simp] theorem canonicalEval_all {L : Language.{0, 0}} (B : Type*) [L.Structure B]
    (qs : List (QKind × ℕ)) (x : ℕ) (φ : PEFFormula L) :
    canonicalEval B qs (φ.all x) = canonicalEval B (qs ++ [(.all, x)]) φ := rfl

/-- `canonicalEval` pushes an existential quantifier into the prefix. -/
@[simp] theorem canonicalEval_ex {L : Language.{0, 0}} (B : Type*) [L.Structure B]
    (qs : List (QKind × ℕ)) (x : ℕ) (φ : PEFFormula L) :
    canonicalEval B qs (φ.ex x) = canonicalEval B (qs ++ [(.ex, x)]) φ := rfl

/-- When neither `∧` nor `∨` breaks on `B`, `applyPrefix qs φ` is equivalent to `canonicalEval`. -/
theorem models_applyPrefix_iff_canonicalEval {L : Language.{0, 0}} {B : Type*} [L.Structure B]
    (hAnd : ¬ BreaksAnd L B) (hOr : ¬ BreaksOr L B) :
    ∀ (φ : PEFFormula L) (qs : List (QKind × ℕ)),
      (applyPrefix qs φ).Closed →
      ((applyPrefix qs φ).Models B ↔ canonicalEval B qs φ = true)
  | .rel r args, qs, _ => by
    classical simp [canonicalEval]
  | .and φ ψ, qs, hcl => by
    have hfv : (applyPrefix qs (φ.and ψ)).freeVars =
        (applyPrefix qs φ).freeVars ∪ (applyPrefix qs ψ).freeVars := by
      clear hcl
      induction qs with
      | nil => simp
      | cons q qs ih =>
        rcases q with ⟨qk, y⟩
        cases qk
        · simp only [applyPrefix_cons_all, PEFFormula.freeVars_all, ih,
            Finset.erase_union_distrib]
        · simp only [applyPrefix_cons_ex, PEFFormula.freeVars_ex, ih,
            Finset.erase_union_distrib]
    have hcl1 : (applyPrefix qs φ).Closed := by
      rw [PEFFormula.closed_iff] at hcl ⊢; rw [hfv, Finset.union_eq_empty] at hcl; exact hcl.1
    have hcl2 : (applyPrefix qs ψ).Closed := by
      rw [PEFFormula.closed_iff] at hcl ⊢; rw [hfv, Finset.union_eq_empty] at hcl; exact hcl.2
    rw [models_applyPrefix_and_iff hAnd hcl,
      models_applyPrefix_iff_canonicalEval hAnd hOr φ qs hcl1,
      models_applyPrefix_iff_canonicalEval hAnd hOr ψ qs hcl2]
    simp
  | .or φ ψ, qs, hcl => by
    have hfv : (applyPrefix qs (φ.or ψ)).freeVars =
        (applyPrefix qs φ).freeVars ∪ (applyPrefix qs ψ).freeVars := by
      clear hcl
      induction qs with
      | nil => simp
      | cons q qs ih =>
        rcases q with ⟨qk, y⟩
        cases qk
        · simp only [applyPrefix_cons_all, PEFFormula.freeVars_all, ih,
            Finset.erase_union_distrib]
        · simp only [applyPrefix_cons_ex, PEFFormula.freeVars_ex, ih,
            Finset.erase_union_distrib]
    have hcl1 : (applyPrefix qs φ).Closed := by
      rw [PEFFormula.closed_iff] at hcl ⊢; rw [hfv, Finset.union_eq_empty] at hcl; exact hcl.1
    have hcl2 : (applyPrefix qs ψ).Closed := by
      rw [PEFFormula.closed_iff] at hcl ⊢; rw [hfv, Finset.union_eq_empty] at hcl; exact hcl.2
    rw [models_applyPrefix_or_iff hOr hcl,
      models_applyPrefix_iff_canonicalEval hAnd hOr φ qs hcl1,
      models_applyPrefix_iff_canonicalEval hAnd hOr ψ qs hcl2]
    simp
  | .all x φ, qs, hcl => by
    have heq : applyPrefix (qs ++ [(.all, x)]) φ = applyPrefix qs (.all x φ) := by
      rw [applyPrefix_append]; rfl
    rw [← heq] at hcl ⊢
    exact models_applyPrefix_iff_canonicalEval hAnd hOr φ (qs ++ [(.all, x)]) hcl
  | .ex x φ, qs, hcl => by
    have heq : applyPrefix (qs ++ [(.ex, x)]) φ = applyPrefix qs (.ex x φ) := by
      rw [applyPrefix_append]; rfl
    rw [← heq] at hcl ⊢
    exact models_applyPrefix_iff_canonicalEval hAnd hOr φ (qs ++ [(.ex, x)]) hcl

/-- Keep only the rightmost binding of each variable in `S`. -/
private def activePrefix (S : Finset ℕ) : List (QKind × ℕ) → List (QKind × ℕ)
  | [] => []
  | (qk, x) :: rest =>
    if x ∈ S ∧ rest.any (fun p => decide (p.2 = x)) = false then
      (qk, x) :: activePrefix S rest
    else
      activePrefix S rest

private theorem mem_freeVars_applyPrefix {L : Language.{0, 0}} :
    ∀ (qs : List (QKind × ℕ)) (φ : PEFFormula L) (x : ℕ),
      x ∈ (applyPrefix qs φ).freeVars ↔
        x ∈ φ.freeVars ∧ qs.any (fun p => decide (p.2 = x)) = false
  | [], φ, x => by simp
  | (qk, y) :: rest, φ, x => by
    cases qk
    · simp only [applyPrefix_cons_all, PEFFormula.freeVars_all, Finset.mem_erase,
        mem_freeVars_applyPrefix rest φ x, List.any_cons, Bool.or_eq_false_iff,
        decide_eq_false_iff_not]
      exact ⟨fun ⟨hne, hf, hr⟩ => ⟨hf, fun h => hne h.symm, hr⟩,
        fun ⟨hf, hne, hr⟩ => ⟨fun h => hne h.symm, hf, hr⟩⟩
    · simp only [applyPrefix_cons_ex, PEFFormula.freeVars_ex, Finset.mem_erase,
        mem_freeVars_applyPrefix rest φ x, List.any_cons, Bool.or_eq_false_iff,
        decide_eq_false_iff_not]
      exact ⟨fun ⟨hne, hf, hr⟩ => ⟨hf, fun h => hne h.symm, hr⟩,
        fun ⟨hf, hne, hr⟩ => ⟨fun h => hne h.symm, hf, hr⟩⟩

private theorem realize_activePrefix {L : Language.{0, 0}} {B : Type*} [Nonempty B] [L.Structure B]
    (S : Finset ℕ) {φ : PEFFormula L} (hS : φ.freeVars ⊆ S) :
    ∀ (qs : List (QKind × ℕ)) (ρ : ℕ → B),
      (applyPrefix qs φ).Realize B ρ ↔ (applyPrefix (activePrefix S qs) φ).Realize B ρ
  | [], _ => Iff.rfl
  | (qk, x) :: rest, ρ => by
    by_cases hact : x ∈ S ∧ rest.any (fun p => decide (p.2 = x)) = false
    · simp only [activePrefix, hact, and_self, ↓reduceIte]
      cases qk
      · simp only [applyPrefix_cons_all, PEFFormula.realize_all]
        exact forall_congr' fun a => realize_activePrefix S hS rest (Function.update ρ x a)
      · simp only [applyPrefix_cons_ex, PEFFormula.realize_ex]
        exact exists_congr fun a => realize_activePrefix S hS rest (Function.update ρ x a)
    · simp only [activePrefix, hact, ↓reduceIte]
      have hnotfree : x ∉ (applyPrefix rest φ).freeVars := by
        rw [mem_freeVars_applyPrefix]
        rintro ⟨hf, hr⟩
        exact hact ⟨hS hf, hr⟩
      have hdummy : ∀ a : B,
          (applyPrefix rest φ).Realize B (Function.update ρ x a) ↔
          (applyPrefix rest φ).Realize B ρ := fun a =>
        (applyPrefix rest φ).realize_congr fun z hz =>
          Function.update_of_ne (fun heq => hnotfree (by rwa [← heq])) a ρ
      cases qk
      · simp only [applyPrefix_cons_all, PEFFormula.realize_all]
        refine ⟨fun h => (realize_activePrefix S hS rest ρ).mp
            ((hdummy (Classical.arbitrary B)).mp (h (Classical.arbitrary B))),
          fun h a => (hdummy a).mpr ((realize_activePrefix S hS rest ρ).mpr h)⟩
      · simp only [applyPrefix_cons_ex, PEFFormula.realize_ex]
        refine ⟨fun ⟨a, ha⟩ => (realize_activePrefix S hS rest ρ).mp ((hdummy a).mp ha),
          fun h => ⟨Classical.arbitrary B, (hdummy _).mpr
            ((realize_activePrefix S hS rest ρ).mpr h)⟩⟩

private theorem activePrefix_eq_map_filter (S : Finset ℕ) :
    ∀ (qs : List (QKind × ℕ)),
      activePrefix S qs =
        ((List.range qs.length).filter fun p =>
          if hp : p < qs.length then
            decide ((qs[p]'hp).2 ∈ S) &&
              !(qs.drop (p + 1)).any (fun q => decide (q.2 = (qs[p]'hp).2))
          else false).map fun p => qs.getD p (.all, 0)
  | [] => rfl
  | (qk, x) :: rest => by
    have ih := activePrefix_eq_map_filter S rest
    have hsplit :
        ((List.range (((qk, x) :: rest).length)).filter fun p =>
          if hp : p < ((qk, x) :: rest).length then
            decide ((((qk, x) :: rest)[p]'hp).2 ∈ S) &&
              !(((qk, x) :: rest).drop (p + 1)).any
                (fun q => decide (q.2 = (((qk, x) :: rest)[p]'hp).2))
          else false) =
        (if decide (x ∈ S) && !rest.any (fun q => decide (q.2 = x)) then [0] else []) ++
        ((List.range rest.length).filter fun p =>
          if hp : p < rest.length then
            decide ((rest[p]'hp).2 ∈ S) &&
              !(rest.drop (p + 1)).any (fun q => decide (q.2 = (rest[p]'hp).2))
          else false).map Nat.succ := by
      have hlen : ((qk, x) :: rest).length = rest.length + 1 := rfl
      have hrange :
          List.range ((qk, x) :: rest).length = 0 :: (List.range rest.length).map Nat.succ := by
        rw [hlen, List.range_succ_eq_map]
      rw [hrange]
      rw [List.filter_cons]
      have h0 :
          (if hp : 0 < ((qk, x) :: rest).length then
            decide ((((qk, x) :: rest)[0]'hp).2 ∈ S) &&
              !(((qk, x) :: rest).drop (0 + 1)).any
                (fun q => decide (q.2 = (((qk, x) :: rest)[0]'hp).2))
          else false) =
          (decide (x ∈ S) && !rest.any (fun q => decide (q.2 = x))) := by
        simp
      rw [h0, List.filter_map]
      have htailF :
          ((List.range rest.length).filter
            ((fun p =>
              if hp : p < ((qk, x) :: rest).length then
                decide ((((qk, x) :: rest)[p]'hp).2 ∈ S) &&
                  !(((qk, x) :: rest).drop (p + 1)).any
                    (fun q => decide (q.2 = (((qk, x) :: rest)[p]'hp).2))
              else false) ∘ Nat.succ)) =
          ((List.range rest.length).filter fun p =>
            if hp : p < rest.length then
              decide ((rest[p]'hp).2 ∈ S) &&
                !(rest.drop (p + 1)).any (fun q => decide (q.2 = (rest[p]'hp).2))
            else false) := by
        apply List.filter_congr
        intro p hp
        rw [List.mem_range] at hp
        simp [hp]
      rw [htailF]
      cases decide (x ∈ S) && !rest.any (fun q => decide (q.2 = x)) <;> simp
    rw [hsplit, List.map_append, List.map_map]
    have hmap' :
        (((List.range rest.length).filter fun p =>
          if hp : p < rest.length then
            decide ((rest[p]'hp).2 ∈ S) &&
              !(rest.drop (p + 1)).any (fun q => decide (q.2 = (rest[p]'hp).2))
          else false).map ((fun p => ((qk, x) :: rest).getD p (.all, 0)) ∘ Nat.succ)) =
        activePrefix S rest := by
      rw [ih]
      apply List.map_congr_left
      intro p _; rfl
    rw [hmap']
    by_cases hact : x ∈ S ∧ rest.any (fun p => decide (p.2 = x)) = false
    · have hcond : (decide (x ∈ S) && !rest.any (fun p => decide (p.2 = x))) = true := by
        simp [hact.1, hact.2]
      rw [hcond]
      simp only [activePrefix, hact, and_self, ↓reduceIte, List.map_cons, List.map_nil,
        List.getD_cons_zero, List.singleton_append]
    · have hcond : (decide (x ∈ S) && !rest.any (fun p => decide (p.2 = x))) = false := by
        cases h1 : decide (x ∈ S) <;> cases h2 : rest.any (fun p => decide (p.2 = x))
        · rfl
        · rfl
        · exfalso; exact hact ⟨of_decide_eq_true h1, h2⟩
        · rfl
      rw [hcond]
      simp only [activePrefix, hact, ↓reduceIte, Bool.false_eq_true, List.map_nil,
        List.nil_append]

/-- Two atomic sentences with the same `AtomSig` have the same truth value in `B`. -/
theorem models_applyPrefix_rel_eq_of_sig_eq {L : Language.{0, 0}} (v : Vocabulary L)
    {B : Type*} [Nonempty B] [L.Structure B] {idx : Fin v.count}
    {qs₁ qs₂ : List (QKind × ℕ)} {args₁ args₂ : Fin (v.symbol idx).1 → ℕ}
    (hb₁ : ∀ i, qs₁.any (fun p => decide (p.2 = args₁ i)) = true)
    (hb₂ : ∀ i, qs₂.any (fun p => decide (p.2 = args₂ i)) = true)
    (hsig : atomSigOf v qs₁ idx args₁ = atomSigOf v qs₂ idx args₂) :
    (applyPrefix qs₁ (.rel (v.symbol idx).2 args₁)).Models B ↔
      (applyPrefix qs₂ (.rel (v.symbol idx).2 args₂)).Models B := by
  let S₁ : Finset ℕ := Finset.univ.image args₁
  let S₂ : Finset ℕ := Finset.univ.image args₂
  have hS₁ : (PEFFormula.rel (v.symbol idx).2 args₁).freeVars ⊆ S₁ := by
    intro z hz
    simp only [S₁, PEFFormula.freeVars_rel, Finset.mem_image, Finset.mem_univ, true_and] at hz ⊢
    exact hz
  have hS₂ : (PEFFormula.rel (v.symbol idx).2 args₂).freeVars ⊆ S₂ := by
    intro z hz
    simp only [S₂, PEFFormula.freeVars_rel, Finset.mem_image, Finset.mem_univ, true_and] at hz ⊢
    exact hz
  have hkindEq : ∀ i : Fin (v.symbol idx).1,
      lastBindKind qs₁ (args₁ i) = lastBindKind qs₂ (args₂ i) := fun i => by
    have hle := arity_le_logMaxArity v idx
    have hi : i.1 < logMaxArity v := lt_of_lt_of_le i.2 hle
    have h := congrFun (congrArg (fun t => t.2.1) hsig) ⟨i.1, hi⟩
    simpa [atomSigOf, i.2] using h
  have hcmpEq : ∀ i j : Fin (v.symbol idx).1,
      cmp3 (lastBindPos qs₁ (args₁ i)) (lastBindPos qs₁ (args₁ j)) =
        cmp3 (lastBindPos qs₂ (args₂ i)) (lastBindPos qs₂ (args₂ j)) := fun i j => by
    have hle := arity_le_logMaxArity v idx
    have hi : i.1 < logMaxArity v := lt_of_lt_of_le i.2 hle
    have hj : j.1 < logMaxArity v := lt_of_lt_of_le j.2 hle
    have h := congrFun (congrFun (congrArg (fun t => t.2.2) hsig) ⟨i.1, hi⟩) ⟨j.1, hj⟩
    simpa [atomSigOf, i.2, j.2] using h
  have hltIff : ∀ i j : Fin (v.symbol idx).1,
      lastBindPos qs₁ (args₁ i) < lastBindPos qs₁ (args₁ j) ↔
        lastBindPos qs₂ (args₂ i) < lastBindPos qs₂ (args₂ j) := fun i j => by
    have h := hcmpEq i j
    unfold cmp3 at h
    split_ifs at h <;> (try exact absurd h (by decide)) <;> omega
  have heqIff : ∀ i j : Fin (v.symbol idx).1,
      lastBindPos qs₁ (args₁ i) = lastBindPos qs₁ (args₁ j) ↔
        lastBindPos qs₂ (args₂ i) = lastBindPos qs₂ (args₂ j) := fun i j => by
    have h := hcmpEq i j
    unfold cmp3 at h
    split_ifs at h <;> (try exact absurd h (by decide)) <;> omega
  -- Identify active position lists as the sorted images of `lastBindPos`
  let idxL₁ := (List.range qs₁.length).filter fun p =>
    if hp : p < qs₁.length then
      decide ((qs₁[p]'hp).2 ∈ S₁) &&
        !(qs₁.drop (p + 1)).any (fun q => decide (q.2 = (qs₁[p]'hp).2))
    else false
  let idxL₂ := (List.range qs₂.length).filter fun p =>
    if hp : p < qs₂.length then
      decide ((qs₂[p]'hp).2 ∈ S₂) &&
        !(qs₂.drop (p + 1)).any (fun q => decide (q.2 = (qs₂[p]'hp).2))
    else false
  have hmem₁ : ∀ p, p ∈ idxL₁ ↔ ∃ i : Fin (v.symbol idx).1, lastBindPos qs₁ (args₁ i) = p := by
    intro p
    simp only [idxL₁, List.mem_filter, List.mem_range]
    constructor
    · rintro ⟨hp, hcond⟩
      simp only [hp, ↓reduceDIte, Bool.and_eq_true, decide_eq_true_eq, Bool.not_eq_true'] at hcond
      obtain ⟨i, _, hi⟩ := Finset.mem_image.mp hcond.1
      refine ⟨i, lastBindPos_eq_of_rightmost hp (by rw [hi]) fun j hj hgt => ?_⟩
      intro hxj
      have hdrop : qs₁[j]'hj ∈ qs₁.drop (p + 1) := by
        have : j - (p + 1) < (qs₁.drop (p + 1)).length := by simp; omega
        have hget : (qs₁.drop (p + 1))[j - (p + 1)]'this = qs₁[j]'hj := by
          rw [List.getElem_drop]; congr 1; omega
        rw [← hget]; exact List.getElem_mem this
      have : (qs₁.drop (p + 1)).any (fun q => decide (q.2 = (qs₁[p]'hp).2)) = true :=
        List.any_eq_true.mpr ⟨_, hdrop, decide_eq_true (hxj.trans hi)⟩
      rw [hcond.2] at this; exact Bool.noConfusion this
    · rintro ⟨i, rfl⟩
      obtain ⟨hlt, hvar, _, hmax⟩ := lastBind_spec qs₁ (args₁ i) (hb₁ i)
      refine ⟨hlt, ?_⟩
      simp only [hlt, ↓reduceDIte, Bool.and_eq_true, decide_eq_true_eq, Bool.not_eq_true']
      refine ⟨Finset.mem_image.mpr ⟨i, Finset.mem_univ _, hvar.symm⟩, ?_⟩
      rw [Bool.eq_false_iff]; intro hany
      obtain ⟨q, hq, hqe⟩ := List.any_eq_true.mp hany
      rw [decide_eq_true_eq] at hqe
      obtain ⟨j, hj, rfl⟩ := List.getElem_of_mem hq
      rw [List.getElem_drop] at hqe
      exact hmax (lastBindPos qs₁ (args₁ i) + 1 + j) (by simp at hj; omega) (by omega)
        (hqe.trans hvar)
  have hmem₂ : ∀ p, p ∈ idxL₂ ↔ ∃ i : Fin (v.symbol idx).1, lastBindPos qs₂ (args₂ i) = p := by
    intro p
    simp only [idxL₂, List.mem_filter, List.mem_range]
    constructor
    · rintro ⟨hp, hcond⟩
      simp only [hp, ↓reduceDIte, Bool.and_eq_true, decide_eq_true_eq, Bool.not_eq_true'] at hcond
      obtain ⟨i, _, hi⟩ := Finset.mem_image.mp hcond.1
      refine ⟨i, lastBindPos_eq_of_rightmost hp (by rw [hi]) fun j hj hgt => ?_⟩
      intro hxj
      have hdrop : qs₂[j]'hj ∈ qs₂.drop (p + 1) := by
        have : j - (p + 1) < (qs₂.drop (p + 1)).length := by simp; omega
        have hget : (qs₂.drop (p + 1))[j - (p + 1)]'this = qs₂[j]'hj := by
          rw [List.getElem_drop]; congr 1; omega
        rw [← hget]; exact List.getElem_mem this
      have : (qs₂.drop (p + 1)).any (fun q => decide (q.2 = (qs₂[p]'hp).2)) = true :=
        List.any_eq_true.mpr ⟨_, hdrop, decide_eq_true (hxj.trans hi)⟩
      rw [hcond.2] at this; exact Bool.noConfusion this
    · rintro ⟨i, rfl⟩
      obtain ⟨hlt, hvar, _, hmax⟩ := lastBind_spec qs₂ (args₂ i) (hb₂ i)
      refine ⟨hlt, ?_⟩
      simp only [hlt, ↓reduceDIte, Bool.and_eq_true, decide_eq_true_eq, Bool.not_eq_true']
      refine ⟨Finset.mem_image.mpr ⟨i, Finset.mem_univ _, hvar.symm⟩, ?_⟩
      rw [Bool.eq_false_iff]; intro hany
      obtain ⟨q, hq, hqe⟩ := List.any_eq_true.mp hany
      rw [decide_eq_true_eq] at hqe
      obtain ⟨j, hj, rfl⟩ := List.getElem_of_mem hq
      rw [List.getElem_drop] at hqe
      exact hmax (lastBindPos qs₂ (args₂ i) + 1 + j) (by simp at hj; omega) (by omega)
        (hqe.trans hvar)
  have hsort₁ : idxL₁.Pairwise (· < ·) :=
    (List.pairwise_lt_range).filter _
  have hsort₂ : idxL₂.Pairwise (· < ·) :=
    (List.pairwise_lt_range).filter _
  -- Build a strictly monotone bijection `idxL₁ → idxL₂` by rank-matching
  have hlenEq : idxL₁.length = idxL₂.length ∧
      ∀ (t : ℕ) (ht₁ : t < idxL₁.length) (ht₂ : t < idxL₂.length),
        ∃ i : Fin (v.symbol idx).1,
          lastBindPos qs₁ (args₁ i) = idxL₁[t]'ht₁ ∧
          lastBindPos qs₂ (args₂ i) = idxL₂[t]'ht₂ := by
    have haux : ∀ (l₁ l₂ : List ℕ),
        l₁.Pairwise (· < ·) → l₂.Pairwise (· < ·) →
        (∀ p, p ∈ l₁ ↔ ∃ i : Fin (v.symbol idx).1, lastBindPos qs₁ (args₁ i) = p) →
        (∀ p, p ∈ l₂ ↔ ∃ i : Fin (v.symbol idx).1, lastBindPos qs₂ (args₂ i) = p) →
        l₁.length = l₂.length ∧
        ∀ (t : ℕ) (ht₁ : t < l₁.length) (ht₂ : t < l₂.length),
          ∃ i : Fin (v.symbol idx).1,
            lastBindPos qs₁ (args₁ i) = l₁[t]'ht₁ ∧
            lastBindPos qs₂ (args₂ i) = l₂[t]'ht₂ := by
      -- Prove via strong induction on the rank of elements
      intro l₁ l₂ hs₁ hs₂ hm₁ hm₂
      have hrank : ∀ (p₁ : ℕ) (i : Fin (v.symbol idx).1),
          lastBindPos qs₁ (args₁ i) = p₁ →
          (l₁.filter (· < p₁)).length = (l₂.filter (· < lastBindPos qs₂ (args₂ i))).length := by
        intro p₁ i hi
        have hnd₁ : (l₁.filter (· < p₁)).Nodup :=
          (hs₁.imp Nat.ne_of_lt).filter _
        have hnd₂ : (l₂.filter (· < lastBindPos qs₂ (args₂ i))).Nodup :=
          (hs₂.imp Nat.ne_of_lt).filter _
        rw [← List.toFinset_card_of_nodup hnd₁, ← List.toFinset_card_of_nodup hnd₂]
        let A := (l₁.filter (· < p₁)).toFinset
        let C := (l₂.filter (· < lastBindPos qs₂ (args₂ i))).toFinset
        have hbij : Finset.card A = Finset.card C := by
          refine Finset.card_bij
            (fun p hp =>
              let j := Classical.choose ((hm₁ p).mp (List.mem_filter.mp
                (List.mem_toFinset.mp hp)).1)
              lastBindPos qs₂ (args₂ j))
            (fun p hp => ?_) (fun p₁' hp₁' p₂' hp₂' heq => ?_) (fun q hq => ?_)
          · have hp' := List.mem_filter.mp (List.mem_toFinset.mp hp)
            have hj := Classical.choose_spec ((hm₁ p).mp hp'.1)
            rw [List.mem_toFinset, List.mem_filter]
            refine ⟨(hm₂ _).mpr ⟨_, rfl⟩, decide_eq_true ?_⟩
            rw [← hltIff]
            rw [hj, hi]; exact of_decide_eq_true hp'.2
          · have h1 := Classical.choose_spec
              ((hm₁ p₁').mp (List.mem_filter.mp (List.mem_toFinset.mp hp₁')).1)
            have h2 := Classical.choose_spec
              ((hm₁ p₂').mp (List.mem_filter.mp (List.mem_toFinset.mp hp₂')).1)
            rw [← h1, ← h2]
            exact (heqIff _ _).mpr heq
          · have hq' := List.mem_filter.mp (List.mem_toFinset.mp hq)
            obtain ⟨j, hj⟩ := (hm₂ q).mp hq'.1
            refine ⟨lastBindPos qs₁ (args₁ j), ?_, ?_⟩
            · rw [List.mem_toFinset, List.mem_filter]
              refine ⟨(hm₁ _).mpr ⟨j, rfl⟩, decide_eq_true ?_⟩
              rw [← hi, hltIff, hj]; exact of_decide_eq_true hq'.2
            · have hch := Classical.choose_spec ((hm₁ (lastBindPos qs₁ (args₁ j))).mp
                ((hm₁ _).mpr ⟨j, rfl⟩))
              exact ((heqIff _ j).mp hch).trans hj
        exact hbij
      have hidx_eq : ∀ (l : List ℕ) (hs : l.Pairwise (· < ·)) (t : ℕ) (ht : t < l.length),
          (l.filter (· < l[t]'ht)).length = t := by
        intro l hs t ht
        have hpart : l.filter (· < l[t]'ht) = l.take t := by
          let bound := l[t]'ht
          change l.filter (· < bound) = l.take t
          conv_lhs => rw [← List.take_append_drop t l]
          rw [List.filter_append]
          have h1 : (l.take t).filter (· < bound) = l.take t := by
            rw [List.filter_eq_self]
            intro x hx
            obtain ⟨j, hj, rfl⟩ := List.getElem_of_mem hx
            rw [List.length_take] at hj
            rw [List.getElem_take]
            exact decide_eq_true (List.pairwise_iff_getElem.mp hs j t (by omega) ht (by omega))
          have h2 : (l.drop t).filter (· < bound) = [] := by
            rw [List.filter_eq_nil_iff]
            intro x hx
            obtain ⟨j, hj, rfl⟩ := List.getElem_of_mem hx
            rw [List.getElem_drop]
            simp only [bound, decide_eq_true_eq, not_lt]
            cases j with
            | zero => simp
            | succ j' =>
              exact le_of_lt (List.pairwise_iff_getElem.mp hs t (t + (j' + 1)) ht
                (by simp at hj; omega) (by omega))
          rw [h1, h2, List.append_nil]
        rw [hpart, List.length_take, Nat.min_eq_left (le_of_lt ht)]
      have hcard : l₁.length = l₂.length := by
        have hnd₁ := hs₁.imp Nat.ne_of_lt
        have hnd₂ := hs₂.imp Nat.ne_of_lt
        rw [← List.toFinset_card_of_nodup hnd₁, ← List.toFinset_card_of_nodup hnd₂]
        refine Finset.card_bij
          (fun p hp =>
            let j := Classical.choose ((hm₁ p).mp (List.mem_toFinset.mp hp))
            lastBindPos qs₂ (args₂ j))
          (fun p hp => List.mem_toFinset.mpr ((hm₂ _).mpr ⟨_, rfl⟩))
          (fun p₁' hp₁' p₂' hp₂' heq => by
            have h1 := Classical.choose_spec ((hm₁ p₁').mp (List.mem_toFinset.mp hp₁'))
            have h2 := Classical.choose_spec ((hm₁ p₂').mp (List.mem_toFinset.mp hp₂'))
            rw [← h1, ← h2]; exact (heqIff _ _).mpr heq)
          (fun q hq => by
            obtain ⟨j, hj⟩ := (hm₂ q).mp (List.mem_toFinset.mp hq)
            refine ⟨lastBindPos qs₁ (args₁ j), List.mem_toFinset.mpr ((hm₁ _).mpr ⟨j, rfl⟩), ?_⟩
            have hch := Classical.choose_spec ((hm₁ (lastBindPos qs₁ (args₁ j))).mp
              ((hm₁ _).mpr ⟨j, rfl⟩))
            exact ((heqIff _ j).mp hch).trans hj)
      refine ⟨hcard, fun t ht₁ ht₂ => ?_⟩
      obtain ⟨i, hi⟩ := (hm₁ (l₁[t]'ht₁)).mp (List.getElem_mem ht₁)
      refine ⟨i, hi, ?_⟩
      obtain ⟨t₂, ht₂', heq₂⟩ := List.getElem_of_mem ((hm₂ _).mpr ⟨i, rfl⟩)
      have hr1 := hidx_eq l₁ hs₁ t ht₁
      have hr2 := hidx_eq l₂ hs₂ t₂ ht₂'
      have hreq := hrank (l₁[t]'ht₁) i hi
      rw [hr1, ← heq₂, hr2] at hreq
      subst hreq
      exact heq₂.symm
    exact haux idxL₁ idxL₂ hsort₁ hsort₂ hmem₁ hmem₂
  -- Now compare `activePrefix S₁ qs₁` and `activePrefix S₂ qs₂` via synchronized assignments
  have hact₁ := activePrefix_eq_map_filter S₁ qs₁
  have hact₂ := activePrefix_eq_map_filter S₂ qs₂
  let ap₁ := activePrefix S₁ qs₁
  let ap₂ := activePrefix S₂ qs₂
  have hap₁_len : ap₁.length = idxL₁.length := by simp [ap₁, hact₁, idxL₁]
  have hap₂_len : ap₂.length = idxL₂.length := by simp [ap₂, hact₂, idxL₂]
  have hap_get : ∀ (t : ℕ) (ht₁ : t < idxL₁.length) (ht₂ : t < idxL₂.length),
      (ap₁[t]'(by omega)).1 = (ap₂[t]'(by omega)).1 ∧
      ∀ i : Fin (v.symbol idx).1,
        (args₁ i = (ap₁[t]'(by omega)).2 ↔ args₂ i = (ap₂[t]'(by omega)).2) := by
    intro t ht₁ ht₂
    obtain ⟨i₀, hi₁, hi₂⟩ := hlenEq.2 t ht₁ ht₂
    obtain ⟨hp₁, hvar₁, hkind₁, _⟩ := lastBind_spec qs₁ (args₁ i₀) (hb₁ i₀)
    obtain ⟨hp₂, hvar₂, hkind₂, _⟩ := lastBind_spec qs₂ (args₂ i₀) (hb₂ i₀)
    have hg₁ : ap₁[t]'(by omega) = qs₁[lastBindPos qs₁ (args₁ i₀)]'hp₁ := by
      simp only [ap₁, hact₁, List.getElem_map]
      change qs₁.getD (idxL₁[t]'ht₁) (.all, 0) = _
      rw [← hi₁, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hp₁, Option.getD_some]
    have hg₂ : ap₂[t]'(by omega) = qs₂[lastBindPos qs₂ (args₂ i₀)]'hp₂ := by
      simp only [ap₂, hact₂, List.getElem_map]
      change qs₂.getD (idxL₂[t]'ht₂) (.all, 0) = _
      rw [← hi₂, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hp₂, Option.getD_some]
    rw [hg₁, hg₂]
    refine ⟨?_, fun i => ?_⟩
    · have hk := hkindEq i₀
      rw [hkind₁, hkind₂] at hk
      cases hq1 : (qs₁[lastBindPos qs₁ (args₁ i₀)]'hp₁).1 <;>
        cases hq2 : (qs₂[lastBindPos qs₂ (args₂ i₀)]'hp₂).1 <;> simp_all
    · rw [hvar₁, hvar₂]
      constructor
      · intro heq
        have hpos : lastBindPos qs₁ (args₁ i) = lastBindPos qs₁ (args₁ i₀) := by rw [heq]
        have hpos2 := (heqIff i i₀).mp hpos
        obtain ⟨hp₂', hvar₂', _, _⟩ := lastBind_spec qs₂ (args₂ i) (hb₂ i)
        rw [← hvar₂', ← hvar₂]; simp [hpos2]
      · intro heq
        have hpos : lastBindPos qs₂ (args₂ i) = lastBindPos qs₂ (args₂ i₀) := by rw [heq]
        have hpos1 := (heqIff i i₀).mpr hpos
        obtain ⟨hp₁', hvar₁', _, _⟩ := lastBind_spec qs₁ (args₁ i) (hb₁ i)
        rw [← hvar₁', ← hvar₁]; simp [hpos1]
  have hsync : ∀ (rem t : ℕ), t + rem = idxL₁.length →
      ∀ (ρ₁ ρ₂ : ℕ → B),
        (∀ i : Fin (v.symbol idx).1,
          (∃ u < t, ∃ hu : u < idxL₁.length, args₁ i = (ap₁[u]'(by omega)).2) →
          ρ₁ (args₁ i) = ρ₂ (args₂ i)) →
        ((applyPrefix (ap₁.drop t) (.rel (v.symbol idx).2 args₁)).Realize B ρ₁ ↔
         (applyPrefix (ap₂.drop t) (.rel (v.symbol idx).2 args₂)).Realize B ρ₂) := by
    intro rem
    induction rem with
    | zero =>
      intro t ht ρ₁ ρ₂ hagree
      have ht₁ : t = ap₁.length := by omega
      have ht₂ : t = ap₂.length := by omega
      have hdrop₁ : ap₁.drop t = [] := by rw [ht₁, List.drop_length]
      have hdrop₂ : ap₂.drop t = [] := by rw [ht₂, List.drop_length]
      rw [hdrop₁, hdrop₂]
      simp only [applyPrefix_nil, PEFFormula.realize_rel]
      have hfun : (fun i => ρ₁ (args₁ i)) = (fun i => ρ₂ (args₂ i)) := by
        funext i
        obtain ⟨u, hu, hu_eq⟩ := List.getElem_of_mem ((hmem₁ _).mpr ⟨i, rfl⟩)
        apply hagree i ⟨u, by omega, hu, ?_⟩
        obtain ⟨hp₁, hvar₁, _, _⟩ := lastBind_spec qs₁ (args₁ i) (hb₁ i)
        simp only [ap₁, hact₁, List.getElem_map]
        change args₁ i = (qs₁.getD (idxL₁[u]'hu) (.all, 0)).2
        rw [hu_eq, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hp₁, Option.getD_some,
          hvar₁]
      rw [hfun]
    | succ rem ih =>
      intro t ht ρ₁ ρ₂ hagree
      have ht₁ : t < idxL₁.length := by omega
      have ht₂ : t < idxL₂.length := by omega
      have hd₁ : ap₁.drop t = (ap₁[t]'(by omega)) :: ap₁.drop (t + 1) :=
        List.drop_eq_getElem_cons (by omega)
      have hd₂ : ap₂.drop t = (ap₂[t]'(by omega)) :: ap₂.drop (t + 1) :=
        List.drop_eq_getElem_cons (by omega)
      rw [hd₁, hd₂]
      obtain ⟨hqk, hvars⟩ := hap_get t ht₁ ht₂
      have hstep : ∀ a : B,
          (applyPrefix (ap₁.drop (t + 1)) (.rel (v.symbol idx).2 args₁)).Realize B
            (Function.update ρ₁ (ap₁[t]'(by omega)).2 a) ↔
          (applyPrefix (ap₂.drop (t + 1)) (.rel (v.symbol idx).2 args₂)).Realize B
            (Function.update ρ₂ (ap₂[t]'(by omega)).2 a) := fun a => by
        apply ih (t + 1) (by omega)
        rintro i ⟨u, hu_lt, hu, harg⟩
        by_cases hcur : args₁ i = (ap₁[t]'(by omega)).2
        · have hcur2 := (hvars i).mp hcur
          rw [hcur, hcur2, Function.update_self, Function.update_self]
        · have hcur2 : args₂ i ≠ (ap₂[t]'(by omega)).2 := fun h => hcur ((hvars i).mpr h)
          rw [Function.update_of_ne hcur, Function.update_of_ne hcur2]
          have hune : u ≠ t := fun heq => hcur (by subst heq; exact harg)
          exact hagree i ⟨u, by omega, hu, harg⟩
      rcases hq1 : ap₁[t]'(by omega) with ⟨qk₁, x₁⟩
      rcases hq2 : ap₂[t]'(by omega) with ⟨qk₂, x₂⟩
      rw [hq1, hq2] at hqk hstep
      dsimp only at hqk hstep
      cases qk₁ <;> cases qk₂
      · simp only [applyPrefix_cons_all, PEFFormula.realize_all]
        exact forall_congr' hstep
      · exact absurd hqk (by decide)
      · exact absurd hqk (by decide)
      · simp only [applyPrefix_cons_ex, PEFFormula.realize_ex]
        exact exists_congr hstep
  let ρ₀ : ℕ → B := fun _ => Classical.arbitrary B
  have hcl₁ : (applyPrefix qs₁ (.rel (v.symbol idx).2 args₁)).Closed := by
    rw [PEFFormula.closed_iff, Finset.eq_empty_iff_forall_notMem]
    intro z hz
    rw [mem_freeVars_applyPrefix] at hz
    simp only [PEFFormula.freeVars_rel, Finset.mem_image, Finset.mem_univ, true_and] at hz
    obtain ⟨⟨i, rfl⟩, hf⟩ := hz
    rw [hb₁ i] at hf; exact Bool.noConfusion hf
  have hcl₂ : (applyPrefix qs₂ (.rel (v.symbol idx).2 args₂)).Closed := by
    rw [PEFFormula.closed_iff, Finset.eq_empty_iff_forall_notMem]
    intro z hz
    rw [mem_freeVars_applyPrefix] at hz
    simp only [PEFFormula.freeVars_rel, Finset.mem_image, Finset.mem_univ, true_and] at hz
    obtain ⟨⟨i, rfl⟩, hf⟩ := hz
    rw [hb₂ i] at hf; exact Bool.noConfusion hf
  rw [PEFFormula.models_iff_realize_of_closed hcl₁ ρ₀,
    PEFFormula.models_iff_realize_of_closed hcl₂ ρ₀,
    realize_activePrefix S₁ hS₁ qs₁ ρ₀, realize_activePrefix S₂ hS₂ qs₂ ρ₀]
  have h0 := hsync idxL₁.length 0 (Nat.zero_add _) ρ₀ ρ₀
    (fun _ ⟨_, hu, _⟩ => absurd hu (Nat.not_lt_zero _))
  simpa only [List.drop_zero] using h0

/-- Fixed finite lookup table deciding quantified atomic sentences on `B` from their `AtomSig`. -/
@[expose] noncomputable def atomTruthTable {L : Language.{0, 0}} (v : Vocabulary L)
    (B : Type*) [L.Structure B] (sig : AtomSig v) : Bool :=
  @decide (∃ (qs : List (QKind × ℕ)) (args : Fin (v.symbol sig.1).1 → ℕ),
    (∀ i, qs.any (fun p => decide (p.2 = args i)) = true) ∧
    atomSigOf v qs sig.1 args = sig ∧
    (applyPrefix qs (.rel (v.symbol sig.1).2 args)).Models B)
    (Classical.propDecidable _)

/-- `atomTruthTable` agrees with `Models B` on every closed atomic sentence. -/
theorem atomTruthTable_eq_true_iff {L : Language.{0, 0}} (v : Vocabulary L)
    {B : Type*} [Nonempty B] [L.Structure B] {idx : Fin v.count}
    {qs : List (QKind × ℕ)} {args : Fin (v.symbol idx).1 → ℕ}
    (hb : ∀ i, qs.any (fun p => decide (p.2 = args i)) = true) :
    atomTruthTable v B (atomSigOf v qs idx args) = true ↔
      (applyPrefix qs (.rel (v.symbol idx).2 args)).Models B := by
  unfold atomTruthTable
  rw [@decide_eq_true_eq _ (Classical.propDecidable _)]
  constructor
  · rintro ⟨qs', args', hb', hsig', hmod'⟩
    exact (models_applyPrefix_rel_eq_of_sig_eq v hb' hb hsig').mp hmod'
  · intro hmod
    exact ⟨qs, args, hb, rfl, hmod⟩

end SemanticPushdown

end Papers.arxiv_2408_13840
