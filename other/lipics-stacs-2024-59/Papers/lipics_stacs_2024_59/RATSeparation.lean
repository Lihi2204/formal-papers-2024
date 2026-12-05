module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Emre Yolcu, "Lower Bounds for Set-Blocked
   Clauses Proofs", lipics-stacs-2024-59, DOI: https://doi.org/10.4230/LIPIcs.STACS.2024.59.
   Original paper copyright (c) the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements
   and proofs translated and formalized in Lean 4; no endorsement by the original authors is
   implied. See README.md.
-/

public import Papers.lipics_stacs_2024_59.BitPigeonholeER
public import Mathlib.Data.Nat.Log
import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Separation of `RAT⁻` from `SBC⁻` Using Guarded Extension Variables (Section 4.1)

Formalizes Section 4.1 of Emre Yolcu, "Lower Bounds for Set-Blocked Clauses Proofs" (STACS 2024),
together with the shared canonical normalized-ER and `SBC⁻`-restriction machinery reused in
Section 4.2 (`GERSeparation`).

## Main definitions

* `minERSteps`, `minERAdded`, `minERExtVars`: canonical minimum-size normalized ER proof of `Γ`.
* `extTriplesList`: ordered list of `3 * steps.length` extension clauses for `steps`.
* `guardG`: the transformation `𝒢(Γ)` (Equation 1, Section 4.1).
* `sepFamilyRAT`: polynomial-size CNF family separating `RAT⁻` exponentially from `SBC⁻`.

## Main results

* `sbcMinus_of_restrict_dom_avoid`: shared restriction engine for `SBC⁻` lower bounds.
* `sizeRATMinus_guardG_le_sizeER` (Lemma 19): `sizeRATMinus (guardG Γ) ≤ sizeER Γ`.
* `sizeSBCMinus_le_guardG` (Lemma 23): `sizeSBCMinus Γ ≤ sizeSBCMinus (guardG Γ)`.
* `theorem24_ratMinus_sbcMinus_bphp` (Theorem 24) & `theorem2_ratMinus_exp_sep_sbcMinus`
  (Theorem 2): exponential separation of `RAT⁻` from `SBC⁻`.
-/

public section

namespace Papers.lipics_stacs_2024_59

open Cslib.Logic.PL

variable {V : Type*}

/-! ### Canonical minimum normalized ER proof and general helpers -/

/-- Canonical minimum-size normalized ER proof `(steps, added)` for an unsatisfiable formula `Γ`
(empty for satisfiable or non-formula inputs). -/
@[expose] noncomputable def minERPair [DecidableEq V] (Γ : ClauseSet V) :
    List (V × Literal V × Literal V) × List (Finset (Literal V)) := by
  classical
  exact if h : IsFormula Γ ∧ ¬ Satisfiable Γ then
    let ex := exists_minNormalizedERProof h.1 h.2
    (ex.choose, ex.choose_spec.choose)
  else
    ([], [])

/-- Canonical minimum normalized extension step list for `Γ`. -/
@[expose] noncomputable def minERSteps [DecidableEq V] (Γ : ClauseSet V) :
    List (V × Literal V × Literal V) :=
  (minERPair Γ).1

/-- Canonical minimum normalized resolution suffix for `Γ`. -/
@[expose] noncomputable def minERAdded [DecidableEq V] (Γ : ClauseSet V) :
    List (Finset (Literal V)) :=
  (minERPair Γ).2

/-- Set of extension variables `X = {x₁, …, x_{t(Γ)}}` of the canonical minimum ER proof of `Γ`. -/
@[expose] noncomputable def minERExtVars [DecidableEq V] (Γ : ClauseSet V) : Finset V :=
  (extVars (minERSteps Γ)).toFinset

theorem minER_spec [DecidableEq V] {Γ : ClauseSet V} (hΓ : IsFormula Γ)
    (hunsat : ¬ Satisfiable Γ) :
    IsNormalizedERProof Γ (minERSteps Γ) (minERAdded Γ) ∧
    (erProofSize (extFormula (minERSteps Γ)) (minERAdded Γ) : ℕ∞) = sizeER Γ := by
  have h : IsFormula Γ ∧ ¬ Satisfiable Γ := ⟨hΓ, hunsat⟩
  simp only [minERSteps, minERAdded, minERPair, h]
  exact (exists_minNormalizedERProof h.1 h.2).choose_spec.choose_spec

theorem minERExtVars_disjoint [DecidableEq V] {Γ : ClauseSet V} (hΓ : IsFormula Γ)
    (hunsat : ¬ Satisfiable Γ) {x : V} (hx : x ∈ minERExtVars Γ) :
    x ∉ formulaVars Γ := by
  have hseq := (minER_spec hΓ hunsat).1.1.1
  exact (isExtSeq_vars_nodup hseq).2 x (List.mem_toFinset.1 hx)

theorem minERSteps_length_le_sizeER [DecidableEq V] {Γ : ClauseSet V} (hΓ : IsFormula Γ)
    (hunsat : ¬ Satisfiable Γ) :
    ((3 * (minERSteps Γ).length : ℕ) : ℕ∞) ≤ sizeER Γ := by
  obtain ⟨hnorm, hsz⟩ := minER_spec hΓ hunsat
  rw [← hsz, erProofSize_eq, card_extFormula_of_normalized hnorm.1]
  exact_mod_cast Nat.le_add_right _ _

/-- Every unsatisfiable formula has an `SBC⁻` proof of size at most `2^(|var(Γ)| + 1)`. -/
theorem sizeSBCMinus_le_two_pow [DecidableEq V] {Γ : ClauseSet V} (hunsat : ¬ Satisfiable Γ) :
    sizeSBCMinus Γ ≤ ((2 ^ ((formulaVars Γ).card + 1) : ℕ) : ℕ∞) := by
  obtain ⟨added, hp, hlen⟩ := exists_resProof_noNewVars_of_unsat hunsat
  have hsbc : IsSBCMinusProof Γ added :=
    isClauseProof_mono_step (fun _ _ h => ⟨Or.inl h.1, h.2⟩) hp
  exact (sizeSBCMinus_le_of_proof hsbc).trans (Nat.cast_le.2 hlen)

theorem sizeSBCMinus_ne_top [DecidableEq V] {Γ : ClauseSet V} (hunsat : ¬ Satisfiable Γ) :
    sizeSBCMinus Γ ≠ ⊤ :=
  ne_top_of_le_ne_top (ENat.natCast_ne_top _) (sizeSBCMinus_le_two_pow hunsat)

theorem nonempty_of_unsat {Γ : ClauseSet V} (hunsat : ¬ Satisfiable Γ) : Γ.Nonempty := by
  by_contra hemp
  rw [Finset.not_nonempty_iff_eq_empty] at hemp
  subst hemp
  exact hunsat ⟨fun _ => false, fun C hC => (Finset.notMem_empty C hC).elim⟩

/-- Ordered list of `3` extension clauses for a single step `(x, p, q)`. -/
@[expose] def extTripleClauses [DecidableEq V] (s : V × Literal V × Literal V) :
    List (Finset (Literal V)) :=
  [{(s.1, false), s.2.1}, {(s.1, false), s.2.2}, {(s.1, true), s.2.1.negate, s.2.2.negate}]

/-- Ordered list of all extension clauses for a sequence of extension steps. -/
@[expose] def extTriplesList [DecidableEq V] (steps : List (V × Literal V × Literal V)) :
    List (Finset (Literal V)) :=
  steps.flatMap extTripleClauses

theorem extTripleClauses_eq [DecidableEq V] (s : V × Literal V × Literal V) :
    extTripleClauses s =
      [{(s.1, false), s.2.1}, {(s.1, false), s.2.2}, {(s.1, true), s.2.1.negate, s.2.2.negate}] :=
  rfl

theorem extTriplesList_nil [DecidableEq V] :
    extTriplesList ([] : List (V × Literal V × Literal V)) = [] := rfl

theorem extTriplesList_cons [DecidableEq V] (s : V × Literal V × Literal V)
    (rest : List (V × Literal V × Literal V)) :
    extTriplesList (s :: rest) = extTripleClauses s ++ extTriplesList rest := rfl

theorem extTriplesList_props [DecidableEq V] {Γ : ClauseSet V}
    {steps : List (V × Literal V × Literal V)} (hnorm : IsNormalizedExtSeq Γ steps) :
    (extTriplesList steps).length = 3 * steps.length ∧
    (extTriplesList steps).toFinset = extFormula steps ∧
    (∀ C ∈ extTriplesList steps, litSetVars C ⊆ formulaVars Γ ∪ (extVars steps).toFinset) := by
  have hlen : (extTriplesList steps).length = 3 * steps.length := by
    clear hnorm
    induction steps with
    | nil => simp [extTriplesList]
    | cons s rest ih =>
      simp only [extTriplesList, List.flatMap_cons, extTripleClauses, List.length_append,
        List.length_cons, List.length_nil] at ih ⊢
      omega
  have hfin : (extTriplesList steps).toFinset = extFormula steps := by
    clear hnorm hlen
    induction steps with
    | nil => simp [extTriplesList, extFormula_nil]
    | cons s rest ih =>
      rcases s with ⟨x, p, q⟩
      ext C
      simp only [extTriplesList, List.flatMap_cons, extTripleClauses, List.toFinset_append,
        List.toFinset_cons, List.toFinset_nil, extFormula_cons, mem_extTriple, Finset.mem_union,
        Finset.mem_insert, Finset.notMem_empty, or_false] at ih ⊢
      rw [ih]
  have hvars : ∀ C ∈ extTriplesList steps,
      litSetVars C ⊆ formulaVars Γ ∪ (extVars steps).toFinset := by
    intro C hC
    rw [extTriplesList, List.mem_flatMap] at hC
    rcases hC with ⟨⟨x, p, q⟩, hmem, hCm⟩
    obtain ⟨i, hi, heq⟩ := List.getElem_of_mem hmem
    have hpv : p.1 ∈ formulaVars Γ ∪ ((extVars steps).take i).toFinset := by
      simpa [heq] using (hnorm.2.2 i hi).1
    have hqv : q.1 ∈ formulaVars Γ ∪ ((extVars steps).take i).toFinset := by
      simpa [heq] using (hnorm.2.2 i hi).2
    have htake_sub : ((extVars steps).take i).toFinset ⊆ (extVars steps).toFinset := fun v hv =>
      List.mem_toFinset.2 (List.mem_of_mem_take (List.mem_toFinset.1 hv))
    have hxv : x ∈ formulaVars Γ ∪ (extVars steps).toFinset :=
      Finset.mem_union_right _ (List.mem_toFinset.2
        (List.mem_map.2 ⟨(x, p, q), hmem, rfl⟩))
    have hpv' : p.1 ∈ formulaVars Γ ∪ (extVars steps).toFinset :=
      Finset.union_subset_union_right htake_sub hpv
    have hqv' : q.1 ∈ formulaVars Γ ∪ (extVars steps).toFinset :=
      Finset.union_subset_union_right htake_sub hqv
    intro v hv
    rcases mem_litSetVars.1 hv with ⟨b, hb⟩
    simp only [extTripleClauses, List.mem_cons, List.not_mem_nil, or_false] at hCm
    rcases hCm with rfl | rfl | rfl
    · simp only [Finset.mem_insert, Finset.mem_singleton] at hb
      rcases hb with h1 | h2
      · have hvx : v = x := congrArg Prod.fst h1; exact hvx ▸ hxv
      · have hvp : v = p.1 := congrArg Prod.fst h2; exact hvp ▸ hpv'
    · simp only [Finset.mem_insert, Finset.mem_singleton] at hb
      rcases hb with h1 | h2
      · have hvx : v = x := congrArg Prod.fst h1; exact hvx ▸ hxv
      · have hvq : v = q.1 := congrArg Prod.fst h2; exact hvq ▸ hqv'
    · simp only [Finset.mem_insert, Finset.mem_singleton] at hb
      rcases hb with h1 | h2 | h3
      · have hvx : v = x := congrArg Prod.fst h1; exact hvx ▸ hxv
      · have hvf : v = p.1 := by simpa [Std.Sat.Literal.negate] using congrArg Prod.fst h2
        exact hvf ▸ hpv'
      · have hvf : v = q.1 := by simpa [Std.Sat.Literal.negate] using congrArg Prod.fst h3
        exact hvf ▸ hqv'
  exact ⟨hlen, hfin, hvars⟩

theorem isClause_ext1 [DecidableEq V] {x : V} {p : Literal V} (hxp : x ≠ p.1) :
    IsClause ({(x, false), p} : Finset (Literal V)) := by
  rintro ⟨l, hl, hnl⟩
  simp only [Finset.mem_insert, Finset.mem_singleton] at hl hnl
  rcases hl with rfl | rfl <;> rcases hnl with h | h
  · simp [Std.Sat.Literal.negate] at h
  · exact hxp (by simpa [Std.Sat.Literal.negate] using congrArg Prod.fst h)
  · exact hxp (by simpa [Std.Sat.Literal.negate] using (congrArg Prod.fst h).symm)
  · exact isClause_singleton l ⟨l, Finset.mem_singleton_self _, Finset.mem_singleton.2 h⟩

theorem isClause_ext3 [DecidableEq V] {x : V} {p q : Literal V}
    (hxp : x ≠ p.1) (hxq : x ≠ q.1) (hpq : p ≠ q.negate) :
    IsClause ({(x, true), p.negate, q.negate} : Finset (Literal V)) := by
  have hmem := isFormula_extTriple hxp hxq hpq
  exact hmem {(x, true), p.negate, q.negate}
    (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (Finset.mem_singleton_self _)))

theorem isSBCSeq_append_singleton [DecidableEq V] {Γ : ClauseSet V}
    {S : List (Finset (Literal V))} {D : Finset (Literal V)}
    (hS : IsSBCSeq Γ S) (hD : IsSBC (addClauses Γ S) D)
    (hDv : litSetVars D ⊆ formulaVars Γ) :
    IsSBCSeq Γ (S ++ [D]) := by
  induction S generalizing Γ with
  | nil => exact ⟨hD, hDv, trivial⟩
  | cons C rest ih =>
    have hvars : formulaVars Γ ⊆ formulaVars (insert C Γ) :=
      formulaVars_mono (Finset.subset_insert C Γ)
    exact ⟨hS.1, hS.2.1, ih hS.2.2 hD (hDv.trans hvars)⟩

theorem isSBCSeq_vars_subset [DecidableEq V] {Φ : ClauseSet V}
    {S : List (Finset (Literal V))} (hS : IsSBCSeq Φ S) :
    ∀ C ∈ S, litSetVars C ⊆ formulaVars Φ := by
  induction S generalizing Φ with
  | nil => intro _ h; simp at h
  | cons C rest ih =>
    intro D hD
    rcases List.mem_cons.1 hD with rfl | hD
    · exact hS.2.1
    · have hsub := ih hS.2.2 D hD
      rw [formulaVars_insert, Finset.union_eq_right.2 hS.2.1] at hsub
      exact hsub

theorem isFormula_addClauses_sbcSeq [DecidableEq V] {Φ : ClauseSet V} (hΦ : IsFormula Φ)
    {S : List (Finset (Literal V))} (hS : IsSBCSeq Φ S) :
    IsFormula (addClauses Φ S) := by
  induction S generalizing Φ with
  | nil => exact hΦ
  | cons C rest ih =>
    have hCc : IsClause C := by rcases hS.1 with ⟨_, hc, _⟩; exact hc
    exact ih (fun D hD => (Finset.mem_insert.1 hD).elim (fun e => e ▸ hCc) (hΦ D)) hS.2.2

theorem isSBCSeq_take [DecidableEq V] {Φ : ClauseSet V}
    {S : List (Finset (Literal V))} (hS : IsSBCSeq Φ S) (k : ℕ) :
    IsSBCSeq Φ (S.take k) := by
  induction S generalizing Φ k with
  | nil => simp [isSBCSeq_nil]
  | cons C rest ih =>
    cases k with
    | zero => simp [isSBCSeq_nil]
    | succ j => exact ⟨hS.1, hS.2.1, ih hS.2.2 j⟩

theorem isSBCSeq_getElem [DecidableEq V] {Φ : ClauseSet V}
    {S : List (Finset (Literal V))} (hS : IsSBCSeq Φ S) (j : ℕ) (hj : j < S.length) :
    IsSBC (addClauses Φ (S.take j)) (S[j]'hj) := by
  induction S generalizing Φ j with
  | nil => simp at hj
  | cons C rest ih =>
    cases j with
    | zero => simpa [addClauses_nil] using hS.1
    | succ k => exact ih hS.2.2 k (by simpa using hj)

/-! ### Shared restriction engine for `SBC⁻` lower bounds (Lemmas 23 & 26) -/

/-- If `α` restricts `Φ` onto `Γ` (assigning all variables in `var(Φ) \ var(Γ)`), and every
unsatisfied clause `C` in an `SBC` sequence `sbcSeq` from `Φ` is set-blocked for some literal set
`L` disjoint from `dom(α)`, then restricting `(sbcSeq, resSeq)` under `α` yields an `SBC⁻` proof
of `Γ` with at most `sbcSeq.length + resSeq.length` added clauses. -/
theorem sbcMinus_of_restrict_dom_avoid [DecidableEq V] {Γ Φ : ClauseSet V}
    {α : PartialAssign V}
    (hαΦ : α.restrictFormula Φ = Γ)
    (hα_only : ∀ v ∈ formulaVars Φ, α v = none → v ∈ formulaVars Γ)
    {sbcSeq resSeq : List (Finset (Literal V))}
    (hsbc : IsSBCSeq Φ sbcSeq)
    (hres : IsResProof (Φ ∪ sbcSeq.toFinset) resSeq)
    (hresvars : ∀ C ∈ resSeq, litSetVars C ⊆ formulaVars Φ)
    (havoid : ∀ i (hi : i < sbcSeq.length), ¬ α.satClause (sbcSeq[i]'hi) →
      ∃ L, IsSBCFor (addClauses Φ (sbcSeq.take i)) L (sbcSeq[i]'hi) ∧
        ∀ l ∈ L, α l.1 = none) :
    ∃ added' : List (Finset (Literal V)),
      IsSBCMinusProof Γ added' ∧
      added'.length ≤ sbcSeq.length + resSeq.length := by
  let restrictSeq : List (Finset (Literal V)) → List (Finset (Literal V)) :=
    fun S => (S.filter fun C => decide (¬ α.satClause C)).map α.restrictClause
  have hrestrictSeq_toFinset : ∀ S : List (Finset (Literal V)),
      (restrictSeq S).toFinset = α.restrictFormula S.toFinset := by
    intro S
    ext D
    simp only [restrictSeq, List.mem_toFinset, List.mem_map, List.mem_filter,
      decide_eq_true_eq, PartialAssign.mem_restrictFormula]
    constructor
    · rintro ⟨C, ⟨hC, hns⟩, rfl⟩; exact ⟨C, hC, hns, rfl⟩
    · rintro ⟨C, hC, hns, rfl⟩; exact ⟨C, ⟨hC, hns⟩, rfl⟩
  have hrestrictSeq_len : ∀ S : List (Finset (Literal V)), (restrictSeq S).length ≤ S.length := by
    intro S
    simp only [restrictSeq, List.length_map]
    exact List.length_filter_le _ _
  have hvars_of_restrict : ∀ {C : Finset (Literal V)}, litSetVars C ⊆ formulaVars Φ →
      ¬ α.satClause C → litSetVars (α.restrictClause C) ⊆ formulaVars Γ := by
    intro C hCv hns v hv
    rcases mem_litSetVars.1 hv with ⟨b, hb⟩
    rw [PartialAssign.mem_restrictClause] at hb
    have hvΦ : v ∈ formulaVars Φ := hCv (mem_litSetVars.2 ⟨b, hb.1⟩)
    have hnone : α v = none := by
      cases hαv : α v with
      | none => rfl
      | some c =>
        by_cases hcb : c = b
        · exfalso; exact hns ⟨(v, b), hb.1, by simp [PartialAssign.satLit_iff, hαv, hcb]⟩
        · exfalso
          have hne : c = !b := by cases c <;> cases b <;> simp_all
          exact hb.2 (by simp [PartialAssign.falsifiesLit_iff, hαv, hne])
    exact hα_only v hvΦ hnone
  have hstep_sbc : ∀ (k : ℕ) (hk : k ≤ sbcSeq.length),
      IsSBCSeq Γ (restrictSeq (sbcSeq.take k)) := by
    intro k
    induction k with
    | zero => intro _; simp [restrictSeq, isSBCSeq_nil]
    | succ i ih =>
      intro hi
      have hilt : i < sbcSeq.length := Nat.lt_of_succ_le hi
      have hprev := ih (Nat.le_of_succ_le hi)
      rw [List.take_succ_eq_append_getElem hilt]
      let C := sbcSeq[i]'hilt
      by_cases hsat : α.satClause C
      · have hfilt : restrictSeq (sbcSeq.take i ++ [C]) = restrictSeq (sbcSeq.take i) := by
          simp [restrictSeq, List.filter_append, hsat]
        rw [hfilt]
        exact hprev
      · have hfilt : restrictSeq (sbcSeq.take i ++ [C]) =
            restrictSeq (sbcSeq.take i) ++ [α.restrictClause C] := by
          simp [restrictSeq, List.filter_append, hsat]
        rw [hfilt]
        have hCv : litSetVars C ⊆ formulaVars Φ :=
          isSBCSeq_vars_subset hsbc C (List.getElem_mem hilt)
        refine isSBCSeq_append_singleton hprev ?_ (hvars_of_restrict hCv hsat)
        obtain ⟨L, hL, hLnone⟩ := havoid i hilt hsat
        refine ⟨L, PartialAssign.isClause_restrictClause hL.1, hL.2.1, ?_, ?_⟩
        · intro l hl
          rw [PartialAssign.mem_restrictClause]
          exact ⟨hL.2.2.1 hl, by simp [PartialAssign.falsifiesLit_iff, hLnone l hl]⟩
        · intro D' hD' hDnL hDL
          have hadd_eq : addClauses Γ (restrictSeq (sbcSeq.take i)) =
              α.restrictFormula (addClauses Φ (sbcSeq.take i)) := by
            rw [addClauses_eq_union, addClauses_eq_union, hrestrictSeq_toFinset,
              PartialAssign.restrictFormula_union, hαΦ]
          rw [hadd_eq, PartialAssign.mem_restrictFormula] at hD'
          rcases hD' with ⟨D, hD, hDns, rfl⟩
          have hDnL' : ¬ Disjoint D (negateLitSet L) := by
            rw [Finset.not_disjoint_iff] at hDnL ⊢
            rcases hDnL with ⟨l, hlD', hlnL⟩
            exact ⟨l, PartialAssign.restrictClause_subset α D hlD', hlnL⟩
          have hDL' : Disjoint D L := by
            rw [Finset.disjoint_left] at hDL ⊢
            intro l hlD hlL
            exact hDL (PartialAssign.mem_restrictClause.2
              ⟨hlD, by simp [PartialAssign.falsifiesLit_iff, hLnone l hlL]⟩) hlL
          rcases hL.2.2.2 D hD hDnL' hDL' with ⟨q, hq, hnq⟩
          have hq_nf : ¬ α.falsifiesLit q := by
            intro hfq
            have hsat_nq : α.satLit q.negate := (PartialAssign.satLit_negate_iff α q).2 hfq
            rcases Finset.mem_union.1 hnq with h1 | h2
            · exact hsat ⟨q.negate, (Finset.mem_sdiff.1 h1).1, hsat_nq⟩
            · exact hDns ⟨q.negate, (Finset.mem_sdiff.1 h2).1, hsat_nq⟩
          have hnq_nf : ¬ α.falsifiesLit q.negate := by
            intro hfnq
            have hsat_q : α.satLit q := (PartialAssign.falsifiesLit_negate_iff α q).1 hfnq
            rcases Finset.mem_union.1 hq with h1 | h2
            · exact hsat ⟨q, (Finset.mem_sdiff.1 h1).1, hsat_q⟩
            · exact hDns ⟨q, (Finset.mem_sdiff.1 h2).1, hsat_q⟩
          refine ⟨q, ?_, ?_⟩
          · rcases Finset.mem_union.1 hq with h1 | h2
            · exact Finset.mem_union_left _ (Finset.mem_sdiff.2
                ⟨PartialAssign.mem_restrictClause.2 ⟨(Finset.mem_sdiff.1 h1).1, hq_nf⟩,
                  (Finset.mem_sdiff.1 h1).2⟩)
            · exact Finset.mem_union_right _ (Finset.mem_sdiff.2
                ⟨PartialAssign.mem_restrictClause.2 ⟨(Finset.mem_sdiff.1 h2).1, hq_nf⟩,
                  (Finset.mem_sdiff.1 h2).2⟩)
          · rcases Finset.mem_union.1 hnq with h1 | h2
            · exact Finset.mem_union_left _ (Finset.mem_sdiff.2
                ⟨PartialAssign.mem_restrictClause.2 ⟨(Finset.mem_sdiff.1 h1).1, hnq_nf⟩,
                  (Finset.mem_sdiff.1 h1).2⟩)
            · exact Finset.mem_union_right _ (Finset.mem_sdiff.2
                ⟨PartialAssign.mem_restrictClause.2 ⟨(Finset.mem_sdiff.1 h2).1, hnq_nf⟩,
                  (Finset.mem_sdiff.1 h2).2⟩)
  have hsbc' : IsSBCSeq Γ (restrictSeq sbcSeq) := by
    simpa [List.take_length] using hstep_sbc sbcSeq.length le_rfl
  obtain ⟨resSeq', hres', hres'_len, hres'_mem⟩ := isResProof_restrict α hres
  have hres'_eq : α.restrictFormula (Φ ∪ sbcSeq.toFinset) = Γ ∪ (restrictSeq sbcSeq).toFinset := by
    rw [PartialAssign.restrictFormula_union, hαΦ, hrestrictSeq_toFinset]
  rw [hres'_eq] at hres'
  have hres'_vars : ∀ D ∈ resSeq', litSetVars D ⊆ formulaVars Γ := by
    intro D hD
    rcases hres'_mem D hD with ⟨C, hC, hns, rfl⟩
    exact hvars_of_restrict (hresvars C hC) hns
  refine ⟨restrictSeq sbcSeq ++ resSeq', sbcMinus_of_sbcSeq_resProof hsbc' hres' hres'_vars, ?_⟩
  rw [List.length_append]
  have h1 := hrestrictSeq_len sbcSeq
  omega

theorem two_pow_k_bounds {n : ℕ} (hn : 1 ≤ n) :
    let k := max 1 (Nat.clog 2 n)
    1 ≤ k ∧ k ≤ n ∧ n ≤ 2 ^ k ∧ 2 ^ k ≤ 2 * n := by
  intro k
  have hk1 : 1 ≤ k := le_max_left _ _
  have hclog_le : ∀ m : ℕ, Nat.clog 2 m ≤ m := by
    intro m
    induction m using Nat.strong_induction_on with
    | ind m ih =>
      by_cases hm : m ≤ 1
      · interval_cases m <;> simp
      · have h1 : Nat.clog 2 m = Nat.clog 2 ((m + 1) / 2) + 1 :=
          Nat.clog_of_one_lt (by omega) (by omega)
        rw [h1]
        have := ih ((m + 1) / 2) (by omega)
        omega
  have hkn : k ≤ n := max_le hn (hclog_le n)
  have hn_le : n ≤ 2 ^ k := by
    calc n ≤ 2 ^ Nat.clog 2 n := Nat.le_pow_clog (by omega) n
      _ ≤ 2 ^ k := Nat.pow_le_pow_right (by omega) (le_max_right _ _)
  have h2k_le : 2 ^ k ≤ 2 * n := by
    by_cases h1 : n = 1
    · subst h1; simp [k]
    · have hcpos : 1 ≤ Nat.clog 2 n := by
        have hgt : 0 < Nat.clog 2 n := Nat.clog_pos (by omega) (by omega)
        omega
      have hk_eq : k = Nat.clog 2 n := max_eq_right hcpos
      rw [hk_eq]
      have hpred : 2 ^ (Nat.clog 2 n - 1) < n := by
        have hlt : Nat.clog 2 n - 1 < Nat.clog 2 n := by omega
        exact (Nat.lt_clog_iff_pow_lt (by omega)).1 hlt
      have hpow : 2 ^ Nat.clog 2 n = 2 * 2 ^ (Nat.clog 2 n - 1) := by
        calc 2 ^ Nat.clog 2 n = 2 ^ ((Nat.clog 2 n - 1) + 1) := by congr 1; omega
          _ = 2 * 2 ^ (Nat.clog 2 n - 1) := by rw [pow_succ, mul_comm]
      omega
  exact ⟨hk1, hkn, hn_le, h2k_le⟩

/-! ### Section 4.1: Separation of `RAT⁻` from `SBC⁻` -/

/-- Equation (1): `𝒢(Γ) := Γ ∪ ⋃_{x ∈ X} [(x ∨ Γ) ∪ (x̄ ∨ Γ)]` where `X = minERExtVars Γ`. -/
@[expose] noncomputable def guardG [DecidableEq V] (Γ : ClauseSet V) : ClauseSet V :=
  Γ ∪ (minERExtVars Γ).biUnion fun x =>
    clauseDisjFormula {(x, true)} Γ ∪ clauseDisjFormula {(x, false)} Γ

theorem subset_guardG [DecidableEq V] (Γ : ClauseSet V) : Γ ⊆ guardG Γ :=
  Finset.subset_union_left

theorem isFormula_guardG [DecidableEq V] {Γ : ClauseSet V} (hΓ : IsFormula Γ) :
    IsFormula (guardG Γ) := by
  intro C hC
  rcases Finset.mem_union.1 hC with hCΓ | hCg
  · exact hΓ C hCΓ
  · rcases Finset.mem_biUnion.1 hCg with ⟨_, _, hx⟩
    rcases Finset.mem_union.1 hx with h1 | h2
    · exact isFormula_clauseDisjFormula _ _ C h1
    · exact isFormula_clauseDisjFormula _ _ C h2

theorem satisfiable_guardG_iff [DecidableEq V] (Γ : ClauseSet V) :
    Satisfiable (guardG Γ) ↔ Satisfiable Γ := by
  constructor
  · exact satisfiable_mono (subset_guardG Γ)
  · rintro ⟨σ, hσ⟩
    refine ⟨σ, fun C hC => ?_⟩
    rcases Finset.mem_union.1 hC with hCΓ | hCg
    · exact hσ C hCΓ
    · rcases Finset.mem_biUnion.1 hCg with ⟨_, _, hx⟩
      rcases Finset.mem_union.1 hx with h1 | h2 <;>
      · rcases mem_clauseDisjFormula.1 (by assumption) with ⟨D, hD, _, rfl⟩
        rcases hσ D hD with ⟨l, hl, hval⟩
        exact ⟨l, Finset.mem_union_right _ hl, hval⟩

theorem guardG_clause_mem [DecidableEq V] {Γ : ClauseSet V} (hΓ : IsFormula Γ)
    (hunsat : ¬ Satisfiable Γ) {x : V} (hx : x ∈ minERExtVars Γ) (b : Bool)
    {C : Finset (Literal V)} (hC : C ∈ Γ) :
    insert (x, b) C ∈ guardG Γ := by
  have hxnot : x ∉ formulaVars Γ := minERExtVars_disjoint hΓ hunsat hx
  have hcl : IsClause ({(x, b)} ∪ C) := by
    intro htaut
    rcases (isTautological_union_of_isClause (isClause_singleton (x, b)) (hΓ C hC)).1 htaut with
      ⟨l, hl, hnl⟩
    rw [Finset.mem_singleton] at hl
    subst hl
    exact hxnot (mem_formulaVars.2 ⟨C, hC, !b, hnl⟩)
  have heq : insert (x, b) C = {(x, b)} ∪ C := by ext l; simp
  rw [heq]
  refine Finset.mem_union_right _ (Finset.mem_biUnion.2 ⟨x, hx, ?_⟩)
  cases b
  · exact Finset.mem_union_right _ (mem_clauseDisjFormula.2 ⟨C, hC, hcl, rfl⟩)
  · exact Finset.mem_union_left _ (mem_clauseDisjFormula.2 ⟨C, hC, hcl, rfl⟩)

theorem formulaVars_guardG [DecidableEq V] {Γ : ClauseSet V} (hΓ : IsFormula Γ)
    (hunsat : ¬ Satisfiable Γ) :
    formulaVars (guardG Γ) = formulaVars Γ ∪ minERExtVars Γ := by
  ext v
  simp only [Finset.mem_union]
  constructor
  · intro hv
    rcases mem_formulaVars.1 hv with ⟨C, hC, b, hb⟩
    rcases Finset.mem_union.1 hC with hCΓ | hCg
    · exact Or.inl (mem_formulaVars.2 ⟨C, hCΓ, b, hb⟩)
    · rcases Finset.mem_biUnion.1 hCg with ⟨x, hx, hCx⟩
      rcases Finset.mem_union.1 hCx with h1 | h2 <;>
      · rcases mem_clauseDisjFormula.1 (by assumption) with ⟨D, hD, _, rfl⟩
        rcases Finset.mem_union.1 hb with hl1 | hl2
        · rw [Finset.mem_singleton] at hl1
          have hvx : v = x := congrArg Prod.fst hl1
          exact Or.inr (hvx ▸ hx)
        · exact Or.inl (mem_formulaVars.2 ⟨D, hD, b, hl2⟩)
  · rintro (hvΓ | hvX)
    · exact formulaVars_mono (subset_guardG Γ) hvΓ
    · obtain ⟨C₀, hC₀⟩ := nonempty_of_unsat hunsat
      exact mem_formulaVars.2 ⟨insert (v, true) C₀,
        guardG_clause_mem hΓ hunsat hvX true hC₀, true, Finset.mem_insert_self _ _⟩

theorem card_guardG_le [DecidableEq V] (Γ : ClauseSet V) :
    (guardG Γ).card ≤ (1 + 2 * (minERSteps Γ).length) * Γ.card := by
  have hdisj_card : ∀ l : Literal V, (clauseDisjFormula {l} Γ).card ≤ Γ.card := fun l =>
    Finset.card_image_le.trans (Finset.card_filter_le _ _)
  have hbi : ((minERExtVars Γ).biUnion fun x =>
      clauseDisjFormula {(x, true)} Γ ∪ clauseDisjFormula {(x, false)} Γ).card ≤
      (minERExtVars Γ).card * (2 * Γ.card) := by
    refine Finset.card_biUnion_le.trans ?_
    calc ∑ x ∈ minERExtVars Γ, (clauseDisjFormula {(x, true)} Γ ∪
            clauseDisjFormula {(x, false)} Γ).card
        ≤ ∑ _x ∈ minERExtVars Γ, (2 * Γ.card) := by
          refine Finset.sum_le_sum fun x _ => (Finset.card_union_le _ _).trans ?_
          have h1 := hdisj_card (x, true)
          have h2 := hdisj_card (x, false)
          omega
      _ = (minERExtVars Γ).card * (2 * Γ.card) := by simp
  have hX : (minERExtVars Γ).card ≤ (minERSteps Γ).length := by
    calc (minERExtVars Γ).card ≤ (extVars (minERSteps Γ)).length := List.toFinset_card_le _
      _ = (minERSteps Γ).length := List.length_map _
  have h1 : (guardG Γ).card ≤ Γ.card + (minERExtVars Γ).card * (2 * Γ.card) :=
    (Finset.card_union_le _ _).trans (Nat.add_le_add_left hbi _)
  have h2 : (minERExtVars Γ).card * (2 * Γ.card) ≤ (minERSteps Γ).length * (2 * Γ.card) :=
    Nat.mul_le_mul_right _ hX
  nlinarith

/-- Helper for Lemma 19: simulating extension triples by `RAT⁻` steps over `guardG Γ`. -/
private theorem guardG_rat_ext_steps [DecidableEq V] {Γ : ClauseSet V} (hΓ : IsFormula Γ)
    (hunsat : ¬ Satisfiable Γ) :
    let extList := extTriplesList (minERSteps Γ)
    ∀ i (hi : i < extList.length),
      NoNewVars (guardG Γ) IsRATStep (addClauses (guardG Γ) (extList.take i)) (extList[i]'hi) := by
  obtain ⟨hnorm, _⟩ := minER_spec hΓ hunsat
  set steps := minERSteps Γ
  have hfvG : formulaVars (guardG Γ) = formulaVars Γ ∪ (extVars steps).toFinset :=
    formulaVars_guardG hΓ hunsat
  have hvars_ext := (extTriplesList_props hnorm.1).2.2
  have hrec : ∀ (pref suf : List (V × Literal V × Literal V)),
      steps = pref ++ suf →
      ∀ (i : ℕ) (hi : i < (extTriplesList suf).length),
        NoNewVars (guardG Γ) IsRATStep
          (addClauses (guardG Γ ∪ extFormula pref) ((extTriplesList suf).take i))
          ((extTriplesList suf)[i]'hi) := by
    intro pref suf hsplit
    induction suf generalizing pref with
    | nil => intro i hi; simp [extTriplesList] at hi
    | cons s rest ih =>
      rcases s with ⟨x, p, q⟩
      have hseq_all : IsExtSeq Γ (pref ++ (x, p, q) :: rest) := hsplit ▸ hnorm.1.1
      have hnotΓ := (isExtSeq_vars_nodup hseq_all).2
      have hx_not_Γ : x ∉ formulaVars Γ := hnotΓ x (by simp [extVars_append, extVars_cons])
      have hseq_tail : IsExtSeq (Γ ∪ extFormula pref) ((x, p, q) :: rest) := by
        have hstep_sub : ∀ (Δ : ClauseSet V) (a b : List (V × Literal V × Literal V)),
            IsExtSeq Δ (a ++ b) → IsExtSeq (Δ ∪ extFormula a) b := by
          intro Δ a b
          induction a generalizing Δ with
          | nil => simp [extFormula_nil]
          | cons t r iha =>
            rcases t with ⟨y, a1, a2⟩
            intro h
            have := iha (Δ ∪ extTriple y a1 a2) h.2.2.2.2
            simpa [extFormula_cons, Finset.union_assoc] using this
        exact hstep_sub Γ pref ((x, p, q) :: rest) hseq_all
      rcases hseq_tail with ⟨hx_not_pre, hxp, hxq, hpq, _⟩
      let c1 : Finset (Literal V) := {(x, false), p}
      let c2 : Finset (Literal V) := {(x, false), q}
      let c3 : Finset (Literal V) := {(x, true), p.negate, q.negate}
      have hc1_v : litSetVars c1 ⊆ formulaVars (guardG Γ) := by
        rw [hfvG]
        refine hvars_ext c1 (List.mem_flatMap.2 ⟨(x, p, q), ?_, by simp [extTripleClauses, c1]⟩)
        rw [hsplit]; simp
      have hc2_v : litSetVars c2 ⊆ formulaVars (guardG Γ) := by
        rw [hfvG]
        refine hvars_ext c2 (List.mem_flatMap.2 ⟨(x, p, q), ?_, by simp [extTripleClauses, c2]⟩)
        rw [hsplit]; simp
      have hc3_v : litSetVars c3 ⊆ formulaVars (guardG Γ) := by
        rw [hfvG]
        refine hvars_ext c3 (List.mem_flatMap.2 ⟨(x, p, q), ?_, by simp [extTripleClauses, c3]⟩)
        rw [hsplit]; simp
      let Φ₀ := guardG Γ ∪ extFormula pref
      have hD_of_x : ∀ {b : Bool} {D : Finset (Literal V)}, D ∈ Φ₀ → (x, b) ∈ D →
          ∃ G ∈ Γ, G ⊆ D.erase (x, b) := by
        intro b D hD hxb
        rcases Finset.mem_union.1 hD with hDG | hDext
        · rcases Finset.mem_union.1 hDG with hDΓ | hDg
          · exact absurd (mem_formulaVars.2 ⟨D, hDΓ, b, hxb⟩) hx_not_Γ
          · rcases Finset.mem_biUnion.1 hDg with ⟨_, _, hDy⟩
            rcases Finset.mem_union.1 hDy with h1 | h2 <;>
            · rcases mem_clauseDisjFormula.1 (by assumption) with ⟨G, hG, _, rfl⟩
              refine ⟨G, hG, fun l hl => Finset.mem_erase.2 ⟨?_, Finset.mem_union_right _ hl⟩⟩
              intro hle
              exact hx_not_Γ (mem_formulaVars.2 ⟨G, hG, b, hle ▸ hl⟩)
        · exact absurd (mem_formulaVars.2 ⟨D, Finset.mem_union_right _ hDext, b, hxb⟩) hx_not_pre
      have hrat1 : IsRAT Φ₀ c1 := by
        refine ⟨(x, false), isClause_ext1 hxp, Finset.mem_insert_self _ _, ?_⟩
        intro D hD hxt
        rcases hD_of_x hD hxt with ⟨G, hG, hGD⟩
        exact unitPropDerives_of_mem_subset (Finset.mem_union_left _ (subset_guardG Γ hG))
          (hΓ G hG) (hGD.trans Finset.subset_union_right)
      have hrat2 : IsRAT (insert c1 Φ₀) c2 := by
        refine ⟨(x, false), isClause_ext1 hxq, Finset.mem_insert_self _ _, ?_⟩
        intro D hD hxt
        rcases Finset.mem_insert.1 hD with rfl | hD₀
        · simp only [c1, Finset.mem_insert, Finset.mem_singleton] at hxt
          rcases hxt with h1 | h2
          · simp [Std.Sat.Literal.negate] at h1
          · exact absurd (congrArg Prod.fst h2) hxp
        · rcases hD_of_x hD₀ hxt with ⟨G, hG, hGD⟩
          exact unitPropDerives_of_mem_subset
            (Finset.mem_insert_of_mem (Finset.mem_union_left _ (subset_guardG Γ hG)))
            (hΓ G hG) (hGD.trans Finset.subset_union_right)
      have hrat3 : IsRAT (insert c2 (insert c1 Φ₀)) c3 := by
        refine ⟨(x, true), isClause_ext3 hxp hxq hpq, Finset.mem_insert_self _ _, ?_⟩
        intro D hD hxf
        rcases Finset.mem_insert.1 hD with rfl | hD1
        · apply unitPropDerives_of_isTautological
          refine ⟨q, Finset.mem_union_right _ (Finset.mem_erase.2
              ⟨fun heq => hxq (congrArg Prod.fst heq).symm,
                Finset.mem_insert_of_mem (Finset.mem_singleton_self _)⟩),
            Finset.mem_union_left _ (Finset.mem_erase.2
              ⟨fun heq => hxq
                (by simpa [Std.Sat.Literal.negate] using (congrArg Prod.fst heq).symm),
                Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (Finset.mem_singleton_self _))⟩)⟩
        · rcases Finset.mem_insert.1 hD1 with rfl | hD₀
          · apply unitPropDerives_of_isTautological
            refine ⟨p, Finset.mem_union_right _ (Finset.mem_erase.2
                ⟨fun heq => hxp (congrArg Prod.fst heq).symm,
                  Finset.mem_insert_of_mem (Finset.mem_singleton_self _)⟩),
              Finset.mem_union_left _ (Finset.mem_erase.2
                ⟨fun heq => hxp
                  (by simpa [Std.Sat.Literal.negate] using (congrArg Prod.fst heq).symm),
                  Finset.mem_insert_of_mem (Finset.mem_insert_self _ _)⟩)⟩
          · rcases hD_of_x hD₀ hxf with ⟨G, hG, hGD⟩
            exact unitPropDerives_of_mem_subset
              (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem
                (Finset.mem_union_left _ (subset_guardG Γ hG))))
              (hΓ G hG) (hGD.trans Finset.subset_union_right)
      intro i hi
      match i with
      | 0 =>
        simpa [extTriplesList, extTripleClauses, addClauses_nil, addClauses_cons, Φ₀,
          c1] using ⟨Or.inr hrat1, hc1_v⟩
      | 1 =>
        simpa [extTriplesList, extTripleClauses, addClauses_nil, addClauses_cons, Φ₀, c1, c2] using
          ⟨Or.inr hrat2, hc2_v⟩
      | 2 =>
        simpa [extTriplesList, extTripleClauses, addClauses_nil, addClauses_cons, Φ₀, c1, c2,
          c3] using
          ⟨Or.inr hrat3, hc3_v⟩
      | j + 3 =>
        have hj : j < (extTriplesList rest).length := by
          simp only [extTriplesList, List.flatMap_cons, extTripleClauses, List.cons_append,
            List.nil_append, List.length_cons] at hi ⊢
          omega
        have hstep_ih := ih (pref ++ [(x, p, q)]) (by simpa [List.append_assoc] using hsplit) j hj
        have hadd_eq : addClauses Φ₀ ((extTriplesList ((x, p, q) :: rest)).take (j + 3)) =
            addClauses (guardG Γ ∪ extFormula (pref ++ [(x, p, q)]))
              ((extTriplesList rest).take j) := by
          simp only [extTriplesList, List.flatMap_cons, extTripleClauses, List.cons_append,
            List.nil_append, List.take_succ_cons, addClauses_cons, Φ₀]
          congr 1
          rw [extFormula_append]
          ext C
          simp only [extFormula_cons, mem_extTriple, Finset.mem_union, Finset.mem_insert]
          tauto
        have hget : (extTriplesList ((x, p, q) :: rest))[j + 3]'hi =
            (extTriplesList rest)[j]'hj := by
          simp [extTriplesList, List.flatMap_cons, extTripleClauses]
        rw [hadd_eq, hget]
        exact hstep_ih
  have h0 := hrec [] steps rfl
  simpa only [extFormula_nil, Finset.union_empty] using h0

/-- Lemma 19: For every formula `Γ`, `sizeRATMinus (guardG Γ) ≤ sizeER Γ`. -/
theorem sizeRATMinus_guardG_le_sizeER [DecidableEq V] {Γ : ClauseSet V} (hΓ : IsFormula Γ) :
    sizeRATMinus (guardG Γ) ≤ sizeER Γ := by
  by_cases hsat : Satisfiable Γ
  · rw [sizeER_eq_top_of_sat hsat]; exact le_top
  · obtain ⟨hnorm, hsz⟩ := minER_spec hΓ hsat
    set steps := minERSteps Γ
    set added := minERAdded Γ
    let extList := extTriplesList steps
    obtain ⟨hlen_ext, hfin_ext, _⟩ := extTriplesList_props hnorm.1
    have hfvG : formulaVars (guardG Γ) = formulaVars Γ ∪ (extVars steps).toFinset :=
      formulaVars_guardG hΓ hsat
    have hpf : IsRATMinusProof (guardG Γ) (extList ++ added) := by
      refine isClauseProof_append (guardG_rat_ext_steps hΓ hsat) ?_
      rw [addClauses_eq_union, hfin_ext]
      have hres_mono : IsResProof (guardG Γ ∪ extFormula steps) added :=
        isResProof_mono (Finset.union_subset_union_left (subset_guardG Γ)) hnorm.2.1
      have hvars_added : ∀ C ∈ added, litSetVars C ⊆ formulaVars (guardG Γ) := by
        intro C hC; rw [hfvG]; exact hnorm.2.2 C hC
      suffices h : ∀ (Φ : ClauseSet V) (rs : List (Finset (Literal V))),
          (∀ C ∈ rs, litSetVars C ⊆ formulaVars (guardG Γ)) → IsResProof Φ rs →
          IsClauseProof (NoNewVars (guardG Γ) IsRATStep) Φ rs from
        h (guardG Γ ∪ extFormula steps) added hvars_added hres_mono
      intro Φ rs
      induction rs generalizing Φ with
      | nil => intro _ hr; exact hr
      | cons C rest ih =>
        intro hv hr
        exact ⟨⟨Or.inl hr.1, hv C List.mem_cons_self⟩,
          ih (insert C Φ) (fun D hD => hv D (List.mem_cons_of_mem C hD)) hr.2⟩
    have hsize_eq : proofSize (extList ++ added) = erProofSize (extFormula steps) added := by
      simp only [proofSize_eq, erProofSize_eq, List.length_append, extList, hlen_ext,
        card_extFormula_of_normalized hnorm.1]
      omega
    rw [← hsz, ← hsize_eq]
    exact sizeRATMinus_le_of_proof hpf

/-- Lemma 23: For every formula `Γ`, `sizeSBCMinus Γ ≤ sizeSBCMinus (guardG Γ)`. -/
theorem sizeSBCMinus_le_guardG [DecidableEq V] {Γ : ClauseSet V} (hΓ : IsFormula Γ) :
    sizeSBCMinus Γ ≤ sizeSBCMinus (guardG Γ) := by
  classical
  by_cases hsat : Satisfiable Γ
  · rw [sizeSBCMinus_eq_top_of_sat (isFormula_guardG hΓ) ((satisfiable_guardG_iff Γ).2 hsat)]
    exact le_top
  · refine le_minProofSize_of_forall fun added hp => ?_
    obtain ⟨sbcSeq, resSeq, hsbc, hres, hlen, hresvars⟩ := sbcMinus_reorder hp
    let α : PartialAssign V := fun v => if v ∈ minERExtVars Γ then some true else none
    have hα_none_Γ : ∀ v ∈ formulaVars Γ, α v = none := by
      intro v hv
      have hnot : v ∉ minERExtVars Γ := fun hx => minERExtVars_disjoint hΓ hsat hx hv
      simp [α, hnot]
    have hα_only : ∀ v ∈ formulaVars (guardG Γ), α v = none → v ∈ formulaVars Γ := by
      intro v hv hnone
      rw [formulaVars_guardG hΓ hsat] at hv
      rcases Finset.mem_union.1 hv with h1 | h2
      · exact h1
      · simp [α, h2] at hnone
    have hα_guardG : α.restrictFormula (guardG Γ) = Γ := by
      ext D
      simp only [PartialAssign.mem_restrictFormula]
      constructor
      · rintro ⟨C, hC, hns, rfl⟩
        rcases Finset.mem_union.1 hC with hCΓ | hCg
        · rwa [PartialAssign.restrictClause_eq_self_of_disjoint
            (fun l hl => hα_none_Γ l.1 (mem_formulaVars.2 ⟨C, hCΓ, l.2, hl⟩))]
        · rcases Finset.mem_biUnion.1 hCg with ⟨x, hx, hCx⟩
          rcases Finset.mem_union.1 hCx with hpos | hneg
          · rcases mem_clauseDisjFormula.1 hpos with ⟨G, _, _, rfl⟩
            exfalso
            exact hns ⟨(x, true), Finset.mem_union_left _ (Finset.mem_singleton_self _),
              by simp [PartialAssign.satLit_iff, α, hx]⟩
          · rcases mem_clauseDisjFormula.1 hneg with ⟨G, hG, _, rfl⟩
            have heq : α.restrictClause ({(x, false)} ∪ G) = G := by
              ext l
              simp only [PartialAssign.mem_restrictClause, Finset.mem_union, Finset.mem_singleton]
              constructor
              · rintro ⟨rfl | hlG, hnf⟩
                · exact absurd (by simp [PartialAssign.falsifiesLit_iff, α, hx]) hnf
                · exact hlG
              · intro hlG
                refine ⟨Or.inr hlG, ?_⟩
                simp [PartialAssign.falsifiesLit_iff,
                  hα_none_Γ l.1 (mem_formulaVars.2 ⟨G, hG, l.2, hlG⟩)]
            rwa [heq]
      · intro hD
        refine ⟨D, subset_guardG Γ hD,
          PartialAssign.not_satClause_of_disjoint
            (fun l hl => hα_none_Γ l.1 (mem_formulaVars.2 ⟨D, hD, l.2, hl⟩)),
          (PartialAssign.restrictClause_eq_self_of_disjoint
            (fun l hl => hα_none_Γ l.1 (mem_formulaVars.2 ⟨D, hD, l.2, hl⟩))).symm⟩
    have havoid : ∀ i (hi : i < sbcSeq.length), ¬ α.satClause (sbcSeq[i]'hi) →
        ∃ L, IsSBCFor (addClauses (guardG Γ) (sbcSeq.take i)) L (sbcSeq[i]'hi) ∧
          ∀ l ∈ L, α l.1 = none := by
      intro i hi hns
      rcases isSBCSeq_getElem hsbc i hi with ⟨L, hL⟩
      refine ⟨L, hL, ?_⟩
      intro ⟨v, b⟩ hlL
      by_contra hne
      have hvX : v ∈ minERExtVars Γ := by
        by_contra hnot
        exact hne (by simp [α, hnot])
      cases b
      · have hΦf : IsFormula (addClauses (guardG Γ) (sbcSeq.take i)) :=
          isFormula_addClauses_sbcSeq (isFormula_guardG hΓ) (isSBCSeq_take hsbc i)
        have hΓ_sub_proj : Γ ⊆ proj (v, true) (addClauses (guardG Γ) (sbcSeq.take i)) := by
          intro G hG
          have hmem : insert (v, true) G ∈ addClauses (guardG Γ) (sbcSeq.take i) :=
            mem_addClauses.2 (Or.inl (guardG_clause_mem hΓ hsat hvX true hG))
          have hnot_in : (v, true) ∉ G := fun hm =>
            minERExtVars_disjoint hΓ hsat hvX (mem_formulaVars.2 ⟨G, hG, true, hm⟩)
          exact mem_proj.2 ⟨insert (v, true) G, hmem, Finset.mem_insert_self _ _,
            (Finset.erase_insert hnot_in).symm⟩
        have hproj_unsat : ¬ Satisfiable
            (proj (Std.Sat.Literal.negate (v, false)) (addClauses (guardG Γ) (sbcSeq.take i))) :=
          fun hps => hsat (satisfiable_mono hΓ_sub_proj hps)
        exact not_mem_of_unsat_proj_of_isSBCFor hΦf hL hproj_unsat hlL
      · exact hns ⟨(v, true), hL.2.2.1 hlL, by simp [PartialAssign.satLit_iff, α, hvX]⟩
    obtain ⟨added', hp', hlen'⟩ :=
      sbcMinus_of_restrict_dom_avoid hα_guardG hα_only hsbc hres hresvars havoid
    have hle : proofSize added' ≤ proofSize added := by
      simp only [proofSize_eq]; omega
    exact (sizeSBCMinus_le_of_proof hp').trans (Nat.cast_le.2 hle)

/-- Theorem 24: `𝒢(BPHP_{2^k})` admits polynomial-size `RAT⁻` proofs and requires exponential-size
`SBC⁻` proofs. -/
theorem theorem24_ratMinus_sbcMinus_bphp {k : ℕ} (hk : 1 ≤ k) :
    IsFormula (guardG (BPHPNat k)) ∧
    ¬ Satisfiable (guardG (BPHPNat k)) ∧
    (guardG (BPHPNat k)).card ≤
      (1 + 2 * (256 * (2 ^ k + 2) ^ 4 * (k + 1))) * ((2 ^ k + 1) ^ 2 * 2 ^ k) ∧
    sizeRATMinus (guardG (BPHPNat k)) ≤ ((256 * (2 ^ k + 2) ^ 4 * (k + 1) : ℕ) : ℕ∞) ∧
    ((2 ^ (2 ^ k / 64) : ℕ) : ℕ∞) ≤ sizeSBCMinus (guardG (BPHPNat k)) := by
  have hF := isFormula_BPHPNat hk
  have hU := not_satisfiable_BPHPNat hk
  have hER := bphpNat_er_upper_bound hk
  have hsteps : (minERSteps (BPHPNat k)).length ≤ 256 * (2 ^ k + 2) ^ 4 * (k + 1) := by
    have h1 := (minERSteps_length_le_sizeER hF hU).trans hER
    have h2 : 3 * (minERSteps (BPHPNat k)).length ≤ 256 * (2 ^ k + 2) ^ 4 * (k + 1) :=
      Nat.cast_le.1 h1
    omega
  refine ⟨isFormula_guardG hF, fun hs => hU ((satisfiable_guardG_iff _).1 hs), ?_,
    (sizeRATMinus_guardG_le_sizeER hF).trans hER,
    (bphpNat_sbcMinus_lower_bound hk).trans (sizeSBCMinus_le_guardG hF)⟩
  calc (guardG (BPHPNat k)).card
      ≤ (1 + 2 * (minERSteps (BPHPNat k)).length) * (BPHPNat k).card := card_guardG_le _
    _ ≤ (1 + 2 * (256 * (2 ^ k + 2) ^ 4 * (k + 1))) * ((2 ^ k + 1) ^ 2 * 2 ^ k) :=
        Nat.mul_le_mul (by omega) (card_BPHPNat_le k)

/-- Explicit polynomial-size family separating `RAT⁻` from `SBC⁻` (Theorem 2). -/
@[expose] noncomputable def sepFamilyRAT (n : ℕ) : ClauseSet ℕ :=
  guardG (BPHPNat (max 1 (Nat.clog 2 n)))

/-- Theorem 2: `RAT⁻` is exponentially separated from `SBC⁻`. -/
theorem theorem2_ratMinus_exp_sep_sbcMinus {n : ℕ} (hn : 1 ≤ n) :
    IsFormula (sepFamilyRAT n) ∧
    ¬ Satisfiable (sepFamilyRAT n) ∧
    (sepFamilyRAT n).card ≤
      (1 + 2 * (256 * (2 * n + 2) ^ 4 * (n + 1))) * ((2 * n + 1) ^ 2 * (2 * n)) ∧
    sizeRATMinus (sepFamilyRAT n) ≤ ((256 * (2 * n + 2) ^ 4 * (n + 1) : ℕ) : ℕ∞) ∧
    ((2 ^ (n / 64) : ℕ) : ℕ∞) ≤ sizeSBCMinus (sepFamilyRAT n) := by
  obtain ⟨hk1, hkn, hn_le, h2k_le⟩ := two_pow_k_bounds hn
  set k := max 1 (Nat.clog 2 n)
  obtain ⟨hF, hU, hcard, hRAT, hSBC⟩ := theorem24_ratMinus_sbcMinus_bphp hk1
  have hpoly : 256 * (2 ^ k + 2) ^ 4 * (k + 1) ≤ 256 * (2 * n + 2) ^ 4 * (n + 1) := by
    have h1 : (2 ^ k + 2) ^ 4 ≤ (2 * n + 2) ^ 4 := Nat.pow_le_pow_left (by omega) 4
    exact Nat.mul_le_mul (Nat.mul_le_mul_left 256 h1) (by omega)
  have hcls : (2 ^ k + 1) ^ 2 * 2 ^ k ≤ (2 * n + 1) ^ 2 * (2 * n) :=
    Nat.mul_le_mul (Nat.pow_le_pow_left (by omega) 2) h2k_le
  have hexp : 2 ^ (n / 64) ≤ 2 ^ (2 ^ k / 64) :=
    Nat.pow_le_pow_right (by omega) (Nat.div_le_div_right hn_le)
  refine ⟨hF, hU, ?_, hRAT.trans (Nat.cast_le.2 hpoly), (Nat.cast_le.2 hexp).trans hSBC⟩
  exact hcard.trans (Nat.mul_le_mul (by omega) hcls)

end Papers.lipics_stacs_2024_59

end
