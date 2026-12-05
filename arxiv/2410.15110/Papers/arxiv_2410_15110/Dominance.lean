module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Gioni Mexi, Felipe Serrano, Timo Berthold,
   Ambros Gleixner, Jakob Nordström, "Cut-based Conflict Analysis in Mixed Integer
   Programming", arXiv:2410.15110 (v2), https://arxiv.org/abs/2410.15110. Original paper copyright
   (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2410_15110.BinaryReduction
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Dominance Relationships Between Pure-Binary Reason Reductions

This module formalizes Section 5 (`chapters/dominance.tex`) of `arXiv:2410.15110v2`:

- Partition of `activeUpperVars ρ r` into fractional-coefficient variables `fracActiveUpperVars`
  (`P_W`) and integral-coefficient variables `intActiveUpperVars` (`P_Z`).
- Weakened MIR reduction `reasonwMIR` (`\label{eq:wMIR}`) and Chvátal–Gomory reduction `reasonCG`,
  with explicit coefficient/right-hand-side formulas, binary validity, and tight propagation
  (`reasonwMIR_formula_and_tightProp`).
- Proposition 3 (`\label{prop:complementation-domination2}`): `reasoncMIR` dominates `reasonwMIR`
  over `[0, 1]^n` (`dominates_reasoncMIR_reasonwMIR`).
- Dominance over the Chvátal–Gomory reduction (`dominates_reasonwMIR_and_reasoncMIR_reasonCG`,
  `dominates_reasonwMIR_reasonCG`, `dominates_reasoncMIR_reasonCG`), strictness on `Fin 3 → ℝ`
  (`exists_strict_dominance_cMIR_wMIR_CG_fin_three`), and incomparability of coefficient
  tightening (`reduceCTFull` / `reduceCTList`) against both `reasoncMIR` and `reasonCG`
  (`incomparable_reduceCT_reasoncMIR_and_reasonCG`, following Gocht–Nordström–Yehudayoff).

## Main declarations

- `Papers.«arxiv-2410.15110».fracActiveUpperVars`,
  `Papers.«arxiv-2410.15110».intActiveUpperVars`,
  `Papers.«arxiv-2410.15110».disjoint_intActiveUpperVars_fracActiveUpperVars`.
- `Papers.«arxiv-2410.15110».reasonwMIR`, `Papers.«arxiv-2410.15110».reasonCG`,
  `Papers.«arxiv-2410.15110».reasonwMIR_formula_and_tightProp`.
- `Papers.«arxiv-2410.15110».dominates_reasoncMIR_reasonwMIR`,
  `Papers.«arxiv-2410.15110».dominates_reasonwMIR_reasonCG`,
  `Papers.«arxiv-2410.15110».dominates_reasoncMIR_reasonCG`.
- `Papers.«arxiv-2410.15110».exists_strict_dominance_cMIR_wMIR_CG_fin_three`,
  `Papers.«arxiv-2410.15110».incomparable_reduceCT_reasoncMIR_and_reasonCG`.

## Source correspondence

Compiled source in `chapters/dominance.tex` (`arXiv:2410.15110v2`):

- `\label{eq:wMIR}` (lines 19–33): `fracActiveUpperVars`, `intActiveUpperVars`, `reasonwMIR`,
  `reasonCG`.
- `\label{prop:complementation-domination2}` (lines 34–107): `reasonwMIR_formula_and_tightProp`,
  `dominates_reasoncMIR_reasonwMIR`, `dominates_reasonwMIR_and_reasoncMIR_reasonCG`,
  `dominates_reasonwMIR_reasonCG`, `dominates_reasoncMIR_reasonCG`,
  `exists_strict_dominance_cMIR_wMIR_CG_fin_three`.
- Incomparability of CG/cMIR and coefficient tightening (lines 108–113):
  `incomparable_reduceCT_reasoncMIR_and_reasonCG`.

## Formalization notes

None in this module.
-/

public section

namespace Papers.arxiv_2410_15110

open scoped Matrix
open BoxProjection Optimization

private lemma isExtendedBox_zero_one_dom {n : Type*} :
    IsExtendedBox (fun _ : n ↦ (0 : EReal)) (fun _ ↦ (1 : EReal)) :=
  isExtendedBox_iff.mpr fun _ ↦ ⟨by norm_num, EReal.coe_ne_top 0, EReal.coe_ne_bot 1⟩

private lemma binaryVec_mem_boundBox_zero_one_dom {n : Type*} {x : n → ℝ} (hx : IsBinaryVec x) :
    x ∈ boundBox (fun _ ↦ (0 : EReal)) (fun _ ↦ (1 : EReal)) :=
  mem_boundBox_iff.mpr fun j ↦ let h := (isUnitIntervalVec_iff.mp hx.isUnitIntervalVec) j
    ⟨EReal.coe_le_coe_iff.mpr h.1, EReal.coe_le_coe_iff.mpr h.2⟩

private lemma binaryVec_mem_mixedIntPoints_univ_dom {n : Type*} {x : n → ℝ} (hx : IsBinaryVec x) :
    x ∈ mixedIntPoints (Set.univ : Set n) := by
  rw [mem_mixedIntPoints_iff]; intro j _
  rcases (isBinary_iff (x j)).mp (isBinaryVec_iff.mp hx j) with h | h <;>
    [exact ⟨0, by simp [h]⟩; exact ⟨1, by simp [h]⟩]

private lemma termMaxAct_zero_one_of_nonneg_dom {a : ℝ} (ha : 0 ≤ a) :
    (termMaxAct a (0 : EReal) (1 : EReal)).toReal = a := by
  rcases eq_or_lt_of_le ha with rfl | hpos
  · simp
  · rw [termMaxAct_of_pos hpos (by norm_num : (0 : EReal) ≤ 1), mul_one, EReal.toReal_coe]

private lemma weakenSet_zero_one_rhs_and_satisfies_dom {n : Type*} [Fintype n] (S : Finset n)
    {C : LinearConstraint n} (ha : ∀ s ∈ S, 0 ≤ C.a s) :
    (weakenSet S (fun _ ↦ (0 : EReal)) (fun _ ↦ (1 : EReal)) C).rhs = C.rhs - ∑ s ∈ S, C.a s ∧
      ∀ {x : n → ℝ}, IsBinaryVec x → C.Satisfies x →
        (weakenSet S (fun _ ↦ (0 : EReal)) (fun _ ↦ (1 : EReal)) C).Satisfies x := by
  refine ⟨by rw [weakenSet_rhs]; congr 1
             exact Finset.sum_congr rfl fun s hs ↦ termMaxAct_zero_one_of_nonneg_dom (ha s hs),
    fun {x} hx hsat ↦ (dominates_iff.mp (dominates_weakenSet S isExtendedBox_zero_one_dom C
      fun s hs ↦ by
        rcases eq_or_lt_of_le (ha s hs) with h0 | hpos
        · simp [← h0]
        · rw [termMaxAct_of_pos hpos (by norm_num : (0 : EReal) ≤ 1)]; exact EReal.coe_lt_top _))
      x (binaryVec_mem_boundBox_zero_one_dom hx) hsat⟩

private lemma dotProduct_split_activeUpperVars_dom {n : Type*} [Fintype n] [DecidableEq n]
    (a x : n → ℝ) (ρ : NodeState n) (r : n) :
    a ⬝ᵥ x = a r * x r + (∑ j ∈ activeUpperVars ρ r, a j * x j) +
      ∑ j ∈ Finset.univ.erase r \ activeUpperVars ρ r, a j * x j := by
  rw [dotProduct, ← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ r),
    ← Finset.sum_sdiff fun j hj ↦ Finset.mem_erase.mpr
      ⟨(mem_activeUpperVars_iff.mp hj).1, Finset.mem_univ j⟩]
  ring

private lemma not_exists_int_of_mem_Ioo_dom {x : ℝ} (h0 : 0 < x) (h1 : x < 1) :
    ¬ ∃ z : ℤ, (z : ℝ) = x := by
  rintro ⟨z, rfl⟩; have hz0 : 0 < z := by exact_mod_cast h0
  have hz1 : z < 1 := by exact_mod_cast h1
  omega

/-- Subset `P_W = {j ∈ activeUpperVars ρ r | C.a j ∉ ℤ}` of active-upper-bound variables with
fractional coefficients. -/
noncomputable def fracActiveUpperVars {n : Type*} [Fintype n] (C : LinearConstraint n)
    (ρ : NodeState n) (r : n) : Finset n :=
  @Finset.filter n (fun j ↦ ¬ ∃ z : ℤ, (z : ℝ) = C.a j) (Classical.decPred _)
    (activeUpperVars ρ r)

lemma fracActiveUpperVars_def {n : Type*} [Fintype n] (C : LinearConstraint n)
    (ρ : NodeState n) (r : n) :
    fracActiveUpperVars C ρ r = @Finset.filter n (fun j ↦ ¬ ∃ z : ℤ, (z : ℝ) = C.a j)
      (Classical.decPred _) (activeUpperVars ρ r) := by rfl

/-- Subset `P_Z = {j ∈ activeUpperVars ρ r | C.a j ∈ ℤ}` of active-upper-bound variables with
integral coefficients. -/
noncomputable def intActiveUpperVars {n : Type*} [Fintype n] (C : LinearConstraint n)
    (ρ : NodeState n) (r : n) : Finset n :=
  @Finset.filter n (fun j ↦ ∃ z : ℤ, (z : ℝ) = C.a j) (Classical.decPred _)
    (activeUpperVars ρ r)

lemma intActiveUpperVars_def {n : Type*} [Fintype n] (C : LinearConstraint n)
    (ρ : NodeState n) (r : n) :
    intActiveUpperVars C ρ r = @Finset.filter n (fun j ↦ ∃ z : ℤ, (z : ℝ) = C.a j)
      (Classical.decPred _) (activeUpperVars ρ r) := by rfl

@[simp] lemma mem_fracActiveUpperVars_iff {n : Type*} [Fintype n] {C : LinearConstraint n}
    {ρ : NodeState n} {r j : n} :
    j ∈ fracActiveUpperVars C ρ r ↔ j ∈ activeUpperVars ρ r ∧ ¬ ∃ z : ℤ, (z : ℝ) = C.a j := by
  simp [fracActiveUpperVars]

@[simp] lemma mem_intActiveUpperVars_iff {n : Type*} [Fintype n] {C : LinearConstraint n}
    {ρ : NodeState n} {r j : n} :
    j ∈ intActiveUpperVars C ρ r ↔ j ∈ activeUpperVars ρ r ∧ ∃ z : ℤ, (z : ℝ) = C.a j := by
  simp [intActiveUpperVars]

/-- `intActiveUpperVars C ρ r` and `fracActiveUpperVars C ρ r` are disjoint. -/
theorem disjoint_intActiveUpperVars_fracActiveUpperVars {n : Type*} [Fintype n]
    (C : LinearConstraint n) (ρ : NodeState n) (r : n) :
    Disjoint (intActiveUpperVars C ρ r) (fracActiveUpperVars C ρ r) :=
  Finset.disjoint_left.mpr fun _ hi hf ↦
    (mem_fracActiveUpperVars_iff.mp hf).2 (mem_intActiveUpperVars_iff.mp hi).2

private lemma sum_activeUpperVars_split {n : Type*} [Fintype n] (C : LinearConstraint n)
    (ρ : NodeState n) (r : n) (f : n → ℝ) :
    ∑ j ∈ activeUpperVars ρ r, f j =
      (∑ j ∈ intActiveUpperVars C ρ r, f j) + ∑ j ∈ fracActiveUpperVars C ρ r, f j := by
  classical
  rw [← show intActiveUpperVars C ρ r ∪ fracActiveUpperVars C ρ r = activeUpperVars ρ r from
      Finset.ext fun j ↦ by simp only [Finset.mem_union, mem_intActiveUpperVars_iff,
        mem_fracActiveUpperVars_iff]; tauto,
    Finset.sum_union (disjoint_intActiveUpperVars_fracActiveUpperVars C ρ r)]

private lemma exists_int_sum_intActiveUpperVars {n : Type*} [Fintype n] (C : LinearConstraint n)
    (ρ : NodeState n) (r : n) : ∃ Z : ℤ, (Z : ℝ) = ∑ j ∈ intActiveUpperVars C ρ r, C.a j := by
  classical
  let PZ := intActiveUpperVars C ρ r
  refine ⟨∑ j ∈ PZ.attach, (mem_intActiveUpperVars_iff.mp j.2).2.choose, ?_⟩
  rw [Int.cast_sum, ← Finset.sum_attach PZ (fun j ↦ C.a j)]
  exact Finset.sum_congr rfl fun j _ ↦ (mem_intActiveUpperVars_iff.mp j.2).2.choose_spec

/-- Weakened MIR reduced reason constraint obtained by weakening `fracActiveUpperVars C ρ r` over
`[0, 1]^n` and applying `mirCut Set.univ`. -/
noncomputable def reasonwMIR {n : Type*} [Fintype n] (C : LinearConstraint n)
    (ρ : NodeState n) (r : n) : LinearConstraint n :=
  mirCut Set.univ
    (weakenSet (fracActiveUpperVars C ρ r) (fun _ ↦ (0 : EReal)) (fun _ ↦ (1 : EReal)) C)

lemma reasonwMIR_def {n : Type*} [Fintype n] (C : LinearConstraint n)
    (ρ : NodeState n) (r : n) :
    reasonwMIR C ρ r = mirCut Set.univ (weakenSet (fracActiveUpperVars C ρ r)
      (fun _ ↦ (0 : EReal)) (fun _ ↦ (1 : EReal)) C) := by rfl

/-- Chvátal–Gomory reduced reason constraint obtained by weakening `fracActiveUpperVars C ρ r` over
`[0, 1]^n` and applying `cgCut Finset.univ`. -/
noncomputable def reasonCG {n : Type*} [Fintype n] (C : LinearConstraint n)
    (ρ : NodeState n) (r : n) : LinearConstraint n :=
  cgCut Finset.univ
    (weakenSet (fracActiveUpperVars C ρ r) (fun _ ↦ (0 : EReal)) (fun _ ↦ (1 : EReal)) C)

lemma reasonCG_def {n : Type*} [Fintype n] (C : LinearConstraint n)
    (ρ : NodeState n) (r : n) :
    reasonCG C ρ r = cgCut Finset.univ (weakenSet (fracActiveUpperVars C ρ r)
      (fun _ ↦ (0 : EReal)) (fun _ ↦ (1 : EReal)) C) := by rfl

/-- Explicit coefficient and right-hand-side formulas, binary validity, and tight propagation for
`reasonwMIR C ρPre r` under `ReasonForm C ρPre ρPost r`. -/
theorem reasonwMIR_formula_and_tightProp {n : Type*} [Fintype n] {C : LinearConstraint n}
    {ρPre ρPost : NodeState n} {r : n} (h : ReasonForm C ρPre ρPost r) :
    let P := activeUpperVars ρPre r
    let PW := fracActiveUpperVars C ρPre r
    let PZ := intActiveUpperVars C ρPre r
    let bT := C.rhs - ∑ j ∈ P, C.a j
    let bW := C.rhs - ∑ j ∈ PW, C.a j
    (reasonwMIR C ρPre r).a r = 1 ∧ (∀ j ∈ PZ, (reasonwMIR C ρPre r).a j = C.a j) ∧
      (∀ j ∈ PW, (reasonwMIR C ρPre r).a j = 0) ∧
      (∀ j, j ≠ r → j ∉ P →
        (reasonwMIR C ρPre r).a j = mirCoeff bW (C.a j) ∧
          mirCoeff bW (C.a j) = mirCoeff bT (C.a j)) ∧
      (reasonwMIR C ρPre r).rhs = (⌈bW⌉ : ℝ) ∧ (⌈bW⌉ : ℝ) = 1 + ∑ j ∈ PZ, C.a j ∧
      (∀ x, IsBinaryVec x → C.Satisfies x → (reasonwMIR C ρPre r).Satisfies x) ∧
      propBound (reasonwMIR C ρPre r) ρPre r = 1 ∧
      PropagatesTightlyStep Set.univ (reasonwMIR C ρPre r) ρPre ρPost r := by
  let P := activeUpperVars ρPre r; let PW := fracActiveUpperVars C ρPre r
  let PZ := intActiveUpperVars C ρPre r; let bT := C.rhs - ∑ j ∈ P, C.a j
  let bW := C.rhs - ∑ j ∈ PW, C.a j
  rcases weakenSet_zero_one_rhs_and_satisfies_dom PW (fun s _ ↦ h.a_nonneg s) with
    ⟨hCw_rhs, hCw_sat⟩
  rcases exists_int_sum_intActiveUpperVars C ρPre r with ⟨Z, hZ⟩
  have hbW_eq : bW = bT + (Z : ℝ) := by linarith [sum_activeUpperVars_split C ρPre r C.a, hZ]
  have hbT_pb : bT = propBound C ρPre r := ((resMaxAct_eq_sum_activeUpperVars h).2).symm
  have hfract_bW : 0 < Int.fract (C.rhs - ∑ s ∈ PW, C.a s) := by
    change 0 < Int.fract bW
    rw [hbW_eq, Int.fract_add_intCast, hbT_pb]; exact (fract_and_post_of_reasonForm h).2.1
  have hceil_bW : (⌈bW⌉ : ℝ) = 1 + ∑ j ∈ PZ, C.a j := by
    rw [hbW_eq, Int.ceil_add_intCast, Int.cast_add, hbT_pb,
      (fract_and_post_of_reasonForm h).2.2.1, ← hZ]; norm_num
  have har : (reasonwMIR C ρPre r).a r = 1 := by
    rw [reasonwMIR_def, mirCut_a, mirMixedCoeff_of_mem (Set.mem_univ r),
      weakenSet_a_of_notMem _ _ C fun hm ↦
        notMem_activeUpperVars_self ρPre r (mem_fracActiveUpperVars_iff.mp hm).1,
      (reasonForm_iff.mp h).2.2.2.1, mirCoeff_one]
  have haPZ : ∀ j ∈ PZ, (reasonwMIR C ρPre r).a j = C.a j := fun j hj ↦ by
    rcases (mem_intActiveUpperVars_iff.mp hj).2 with ⟨z, hz⟩
    rw [reasonwMIR_def, mirCut_a, mirMixedCoeff_of_mem (Set.mem_univ j), weakenSet_a_of_notMem _ _ C
      (Finset.disjoint_left.mp (disjoint_intActiveUpperVars_fracActiveUpperVars C ρPre r) hj),
      ← hz, mirCoeff_intCast]
  have haPW : ∀ j ∈ PW, (reasonwMIR C ρPre r).a j = 0 := fun j hj ↦ by
    rw [reasonwMIR_def, mirCut_a, mirMixedCoeff_of_mem (Set.mem_univ j),
      weakenSet_a_of_mem _ _ C hj, mirCoeff_zero]
  have haOut : ∀ j, j ≠ r → j ∉ P →
      (reasonwMIR C ρPre r).a j = mirCoeff bW (C.a j) ∧
        mirCoeff bW (C.a j) = mirCoeff bT (C.a j) := fun j _ hjP ↦
    ⟨by rw [reasonwMIR_def, mirCut_a, mirMixedCoeff_of_mem (Set.mem_univ j), hCw_rhs,
          weakenSet_a_of_notMem _ _ C fun hm ↦ hjP (mem_fracActiveUpperVars_iff.mp hm).1],
      by rw [hbW_eq, mirCoeff_add_intCast_left]⟩
  have hrhs : (reasonwMIR C ρPre r).rhs = (⌈bW⌉ : ℝ) := by rw [reasonwMIR_def, mirCut_rhs, hCw_rhs]
  have hvalid : ∀ x, IsBinaryVec x → C.Satisfies x → (reasonwMIR C ρPre r).Satisfies x :=
    fun x hx hsat ↦ mirCut_satisfies (hCw_rhs ▸ hfract_bW)
      (fun j ↦ (isUnitIntervalVec_iff.mp hx.isUnitIntervalVec j).1)
      (binaryVec_mem_mixedIntPoints_univ_dom hx) (hCw_sat hx hsat)
  have hres : resMaxAct (reasonwMIR C ρPre r) ρPre r = ((∑ j ∈ PZ, C.a j : ℝ) : EReal) := by
    rw [resMaxAct_eq_of_support_in_activeUpperVars h PZ
      (fun j hj ↦ (mem_intActiveUpperVars_iff.mp hj).1)
      (fun j hj ↦ by rw [haPZ j hj]; exact h.a_nonneg j)
      (fun j hjP hnotPZ ↦ haPW j (mem_fracActiveUpperVars_iff.mpr
        ⟨hjP, fun hint ↦ hnotPZ (mem_intActiveUpperVars_iff.mpr ⟨hjP, hint⟩)⟩))]
    exact congrArg Real.toEReal (Finset.sum_congr rfl fun j hj ↦ haPZ j hj)
  have hpb1 : propBound (reasonwMIR C ρPre r) ρPre r = 1 := by
    rw [propBound_def, har, hrhs, hceil_bW, hres, EReal.toReal_coe, div_one]; ring
  exact ⟨har, haPZ, haPW, haOut, hrhs, hceil_bW, hvalid, hpb1,
    (tightProp_and_resolve_infeasible_of_propBound_eq_one h (by rw [har]; norm_num) hpb1).2.1⟩

/-- Under `ReasonForm C ρPre ρPost r`, the complemented MIR reduction `reasoncMIR C ρPre r`
dominates the weakened MIR reduction `reasonwMIR C ρPre r` over `[0, 1]^n`
(`\label{prop:complementation-domination2}`). -/
theorem dominates_reasoncMIR_reasonwMIR {n : Type*} [Fintype n] {C : LinearConstraint n}
    {ρPre ρPost : NodeState n} {r : n} (h : ReasonForm C ρPre ρPost r) :
    Dominates (fun _ ↦ (0 : EReal)) (fun _ ↦ (1 : EReal))
      (reasoncMIR C ρPre r) (reasonwMIR C ρPre r) := by
  classical
  rw [dominates_iff]; intro x hx hsat
  rcases reasonwMIR_formula_and_tightProp h with ⟨hw_ar, hw_PZ, hw_PW, hw_out, hw_rhs, hw_ceil, _⟩
  let P := activeUpperVars ρPre r; let PW := fracActiveUpperVars C ρPre r
  let PZ := intActiveUpperVars C ρPre r; let bT := C.rhs - ∑ j ∈ P, C.a j
  have hc_PZ : ∀ j ∈ PZ, mirCoeff bT (-C.a j) = -C.a j := fun j hj ↦ by
    rcases (mem_intActiveUpperVars_iff.mp hj).2 with ⟨z, hz⟩
    rw [← hz, ← Int.cast_neg, mirCoeff_intCast]
  have hc_rhs : (reasoncMIR C ρPre r).rhs =
      (reasonwMIR C ρPre r).rhs - ∑ j ∈ PW, mirCoeff bT (-C.a j) := by
    rw [reasoncMIR_rhs, hw_rhs, hw_ceil, sum_activeUpperVars_split C ρPre r]
    have hsumPZ : ∑ j ∈ PZ, mirCoeff bT (-C.a j) = -∑ j ∈ PZ, C.a j := by
      rw [← Finset.sum_neg_distrib]; exact Finset.sum_congr rfl fun j hj ↦ hc_PZ j hj
    linarith
  have hdot_diff : (reasoncMIR C ρPre r).a ⬝ᵥ x =
      (reasonwMIR C ρPre r).a ⬝ᵥ x - ∑ j ∈ PW, mirCoeff bT (-C.a j) * x j := by
    rw [dotProduct_split_activeUpperVars_dom (reasoncMIR C ρPre r).a x ρPre r,
      dotProduct_split_activeUpperVars_dom (reasonwMIR C ρPre r).a x ρPre r,
      reasoncMIR_a_self, hw_ar, sum_activeUpperVars_split C ρPre r,
      sum_activeUpperVars_split C ρPre r]
    have hout : ∑ j ∈ Finset.univ.erase r \ P, (reasoncMIR C ρPre r).a j * x j =
        ∑ j ∈ Finset.univ.erase r \ P, (reasonwMIR C ρPre r).a j * x j :=
      Finset.sum_congr rfl fun j hj ↦ by
        rcases Finset.mem_sdiff.mp hj with ⟨her, hnotP⟩
        rcases hw_out j (Finset.ne_of_mem_erase her) hnotP with ⟨hw1, hw2⟩
        rw [reasoncMIR_a_of_notMem C ρPre (Finset.ne_of_mem_erase her) hnotP, hw1, hw2]
    have hPZ : ∑ j ∈ PZ, (reasoncMIR C ρPre r).a j * x j =
        ∑ j ∈ PZ, (reasonwMIR C ρPre r).a j * x j := Finset.sum_congr rfl fun j hj ↦ by
      rw [reasoncMIR_a_of_mem C ρPre (mem_intActiveUpperVars_iff.mp hj).1,
        hc_PZ j hj, neg_neg, hw_PZ j hj]
    have hPWc : ∑ j ∈ PW, (reasoncMIR C ρPre r).a j * x j =
        -∑ j ∈ PW, mirCoeff bT (-C.a j) * x j := by
      rw [← Finset.sum_neg_distrib]; exact Finset.sum_congr rfl fun j hj ↦ by
        rw [reasoncMIR_a_of_mem C ρPre (mem_fracActiveUpperVars_iff.mp hj).1, neg_mul]
    have hPWw : ∑ j ∈ PW, (reasonwMIR C ρPre r).a j * x j = 0 :=
      Finset.sum_eq_zero fun j hj ↦ by rw [hw_PW j hj, zero_mul]
    linarith
  have hslack : ∑ j ∈ PW, mirCoeff bT (-C.a j) * (1 - x j) ≤ 0 := Finset.sum_nonpos fun j _ ↦
    mul_nonpos_of_nonpos_of_nonneg (mirCoeff_neg_nonpos bT (h.a_nonneg j))
      (sub_nonneg.mpr (EReal.coe_le_coe_iff.mp ((mem_boundBox_iff.mp hx) j).2))
  have hcomb : ∑ j ∈ PW, mirCoeff bT (-C.a j) - ∑ j ∈ PW, mirCoeff bT (-C.a j) * x j =
      ∑ j ∈ PW, mirCoeff bT (-C.a j) * (1 - x j) := by
    rw [← Finset.sum_sub_distrib]; exact Finset.sum_congr rfl fun _ _ ↦ by ring
  rw [LinearConstraint.satisfies_iff] at hsat ⊢; linarith [hc_rhs, hdot_diff, hslack, hcomb]

/-- Under `ReasonForm C ρPre ρPost r`, `reasonCG C ρPre r` is valid on all binary solutions of `C`
and propagates `r` tightly (`propBound = 1`), and both `reasonwMIR C ρPre r` and
`reasoncMIR C ρPre r` dominate `reasonCG C ρPre r` over `[0, 1]^n`. -/
theorem dominates_reasonwMIR_and_reasoncMIR_reasonCG {n : Type*} [Fintype n]
    {C : LinearConstraint n} {ρPre ρPost : NodeState n} {r : n} (h : ReasonForm C ρPre ρPost r) :
    (∀ x, IsBinaryVec x → C.Satisfies x → (reasonCG C ρPre r).Satisfies x) ∧
      propBound (reasonCG C ρPre r) ρPre r = 1 ∧
      PropagatesTightlyStep Set.univ (reasonCG C ρPre r) ρPre ρPost r ∧
      Dominates (fun _ ↦ (0 : EReal)) (fun _ ↦ (1 : EReal))
        (reasonwMIR C ρPre r) (reasonCG C ρPre r) ∧
      Dominates (fun _ ↦ (0 : EReal)) (fun _ ↦ (1 : EReal))
        (reasoncMIR C ρPre r) (reasonCG C ρPre r) := by
  let PW := fracActiveUpperVars C ρPre r; let PZ := intActiveUpperVars C ρPre r
  let Cw := weakenSet PW (fun _ ↦ (0 : EReal)) (fun _ ↦ (1 : EReal)) C
  have hdom_w_cg : Dominates (fun _ ↦ (0 : EReal)) (fun _ ↦ (1 : EReal))
      (reasonwMIR C ρPre r) (reasonCG C ρPre r) := by
    rw [dominates_iff]; intro x hx hsat; rw [LinearConstraint.satisfies_iff] at hsat ⊢
    rw [reasonwMIR_def, mirCut_rhs] at hsat; rw [reasonCG_def, cgCut_rhs]
    refine le_trans hsat (Finset.sum_le_sum fun j _ ↦ ?_)
    rw [mirCut_a, mirMixedCoeff_of_mem (Set.mem_univ j), cgCut_a_of_mem _ (Finset.mem_univ j)]
    exact mul_le_mul_of_nonneg_right (mirCoeff_le_ceil Cw.rhs (Cw.a j))
      (EReal.coe_le_coe_iff.mp ((mem_boundBox_iff.mp hx) j).1)
  rcases reasonwMIR_formula_and_tightProp h with ⟨_, _, _, _, hw_rhs, hw_ceil, hw_valid, _, _⟩
  have hcg_ar : (reasonCG C ρPre r).a r = 1 := by
    rw [reasonCG_def, cgCut_a_of_mem _ (Finset.mem_univ r), weakenSet_a_of_notMem _ _ C
      (fun hm ↦ notMem_activeUpperVars_self ρPre r (mem_fracActiveUpperVars_iff.mp hm).1),
      (reasonForm_iff.mp h).2.2.2.1]; norm_num
  have haPZ : ∀ j ∈ PZ, (reasonCG C ρPre r).a j = C.a j := fun j hj ↦ by
    rcases (mem_intActiveUpperVars_iff.mp hj).2 with ⟨z, hz⟩
    rw [reasonCG_def, cgCut_a_of_mem _ (Finset.mem_univ j), weakenSet_a_of_notMem _ _ C
      (Finset.disjoint_left.mp (disjoint_intActiveUpperVars_fracActiveUpperVars C ρPre r) hj),
      ← hz, Int.ceil_intCast]
  have hres_cg : resMaxAct (reasonCG C ρPre r) ρPre r = ((∑ j ∈ PZ, C.a j : ℝ) : EReal) := by
    rw [resMaxAct_eq_of_support_in_activeUpperVars h PZ
      (fun j hj ↦ (mem_intActiveUpperVars_iff.mp hj).1)
      (fun j hj ↦ by rw [haPZ j hj]; exact h.a_nonneg j)
      (fun j hjP hnotPZ ↦ by
        rw [reasonCG_def, cgCut_a_of_mem _ (Finset.mem_univ j), weakenSet_a_of_mem _ _ C
          (mem_fracActiveUpperVars_iff.mpr ⟨hjP,
            fun hint ↦ hnotPZ (mem_intActiveUpperVars_iff.mpr ⟨hjP, hint⟩)⟩)]; norm_num)]
    exact congrArg Real.toEReal (Finset.sum_congr rfl fun j hj ↦ haPZ j hj)
  have hpb_cg : propBound (reasonCG C ρPre r) ρPre r = 1 := by
    rw [propBound_def, hcg_ar, hres_cg, EReal.toReal_coe, reasonCG_def, cgCut_rhs,
      ← mirCut_rhs (Set.univ : Set n), ← reasonwMIR_def, hw_rhs, hw_ceil, div_one]; ring
  exact ⟨fun x hx hs ↦ (dominates_iff.mp hdom_w_cg) x (binaryVec_mem_boundBox_zero_one_dom hx)
    (hw_valid x hx hs), hpb_cg,
    (tightProp_and_resolve_infeasible_of_propBound_eq_one h (by rw [hcg_ar]; norm_num) hpb_cg).2.1,
    hdom_w_cg, dominates_trans (dominates_reasoncMIR_reasonwMIR h) hdom_w_cg⟩

/-- Under `ReasonForm C ρPre ρPost r`, `reasonwMIR C ρPre r` dominates `reasonCG C ρPre r` over
`[0, 1]^n`. -/
theorem dominates_reasonwMIR_reasonCG {n : Type*} [Fintype n] {C : LinearConstraint n}
    {ρPre ρPost : NodeState n} {r : n} (h : ReasonForm C ρPre ρPost r) :
    Dominates (fun _ ↦ (0 : EReal)) (fun _ ↦ (1 : EReal))
      (reasonwMIR C ρPre r) (reasonCG C ρPre r) :=
  (dominates_reasonwMIR_and_reasoncMIR_reasonCG h).2.2.2.1

/-- Under `ReasonForm C ρPre ρPost r`, `reasoncMIR C ρPre r` dominates `reasonCG C ρPre r` over
`[0, 1]^n`. -/
theorem dominates_reasoncMIR_reasonCG {n : Type*} [Fintype n] {C : LinearConstraint n}
    {ρPre ρPost : NodeState n} {r : n} (h : ReasonForm C ρPre ρPost r) :
    Dominates (fun _ ↦ (0 : EReal)) (fun _ ↦ (1 : EReal))
      (reasoncMIR C ρPre r) (reasonCG C ρPre r) :=
  (dominates_reasonwMIR_and_reasoncMIR_reasonCG h).2.2.2.2

/-- Strictness and non-vacuity witness on `Fin 3 → ℝ`: `C : x₀ + (3/4)x₁ + (1/4)x₂ ≥ 5/4` with
`ρPre` having bounds `x₀, x₁ ∈ [0, 1]` and `x₂ ∈ [0, 0]` satisfies `ReasonForm C ρPre ρPost 0` and
exhibits strict dominance both between `reasoncMIR` and `reasonwMIR` and between `reasonwMIR` and
`reasonCG`. -/
theorem exists_strict_dominance_cMIR_wMIR_CG_fin_three :
    ∃ (C : LinearConstraint (Fin 3)) (ρPre ρPost : NodeState (Fin 3)),
      ReasonForm C ρPre ρPost 0 ∧
      ¬ Dominates (fun _ ↦ (0 : EReal)) (fun _ ↦ (1 : EReal))
          (reasonwMIR C ρPre 0) (reasoncMIR C ρPre 0) ∧
      ¬ Dominates (fun _ ↦ (0 : EReal)) (fun _ ↦ (1 : EReal))
          (reasonCG C ρPre 0) (reasonwMIR C ρPre 0) := by
  let C : LinearConstraint (Fin 3) := { a := ![1, 3 / 4, 1 / 4], rhs := 5 / 4 }
  let ρPre : NodeState (Fin 3) := { ℓ := ![0, 0, 0], u := ![1, 1, 0] }
  let ρPost : NodeState (Fin 3) := { ℓ := ![1, 0, 0], u := ![1, 1, 0] }
  have hP_eq : activeUpperVars ρPre 0 = {1} := by ext j; fin_cases j <;> simp [ρPre]
  have hres : resMaxAct C ρPre 0 = ((3 / 4 : ℝ) : EReal) := by
    rw [resMaxAct_eq_sum_erase, show (Finset.univ.erase (0 : Fin 3)) = {1, 2} by decide,
      Finset.sum_pair (by decide : (1 : Fin 3) ≠ 2),
      termMaxAct_of_pos (by norm_num [C] : 0 < C.a 1) (by norm_num [ρPre]),
      show termMaxAct (C.a 2) (ρPre.ℓ 2) (ρPre.u 2) = 0 by simp [C, ρPre, termMaxAct_def]]
    simp [C, ρPre]
  have hpb : propBound C ρPre 0 = 1 / 2 := by
    rw [propBound_def, hres, EReal.toReal_coe]; norm_num [C]
  have hcl : ⌈(1 / 2 : ℝ)⌉ = 1 := Int.ceil_eq_iff.mpr ⟨by norm_num, by norm_num⟩
  have hfl : ⌊(1 / 2 : ℝ)⌋ = 0 := Int.floor_eq_iff.mpr ⟨by norm_num, by norm_num⟩
  have hfr : Int.fract (1 / 2 : ℝ) = 1 / 2 := by rw [Int.fract, hfl]; norm_num
  have hdl : (deducedLower Set.univ C ρPre 0 : EReal) = 1 := by
    rw [deducedLower_of_mem C ρPre (Set.mem_univ 0), hpb, hcl]; norm_num
  have hrf : ReasonForm C ρPre ρPost 0 := by
    rw [reasonForm_iff, propagatesStep_iff]
    refine ⟨fun j ↦ by fin_cases j <;> simp [ρPre], rfl, rfl, rfl,
      fun j hj ↦ by fin_cases j <;> [exact absurd rfl hj; norm_num [C]; norm_num [C]],
      ⟨isExtendedBox_iff.mpr fun j ↦ by
          fin_cases j <;> exact ⟨by norm_num [ρPre], EReal.coe_ne_top _, EReal.coe_ne_bot _⟩,
        isExtendedBox_iff.mpr fun j ↦ by
          fin_cases j <;> exact ⟨by norm_num [ρPost], EReal.coe_ne_top _, EReal.coe_ne_bot _⟩,
        ?_, hres ▸ EReal.coe_lt_top _, fun j hj ↦ by fin_cases j <;> simp [ρPre, ρPost] at hj ⊢,
        Or.inl ⟨by norm_num [C], by rw [hdl]; norm_num [ρPre], by rw [hdl]; norm_num [ρPost],
          rfl⟩⟩, ?_⟩
    · rw [isFeasible_iff, maxAct_eq_term_add_resMaxAct C ρPre 0, hres,
        termMaxAct_of_pos (by norm_num [C] : 0 < C.a 0) (by norm_num [ρPre])]
      simp only [C, ρPre, Matrix.cons_val_zero, mul_one, ← EReal.coe_add, EReal.coe_le_coe_iff]
      norm_num
    · rw [isTightProp_iff, hpb]; exact fun h ↦ h.elim (fun hm ↦ hm (Set.mem_univ 0))
        (not_exists_int_of_mem_Ioo_dom (x := 1 / 2) (by norm_num) (by norm_num))
  have h34 : ¬ ∃ z : ℤ, (z : ℝ) = 3 / 4 :=
    not_exists_int_of_mem_Ioo_dom (x := 3 / 4) (by norm_num) (by norm_num)
  have hPW : fracActiveUpperVars C ρPre 0 = {1} := by
    ext j; rw [mem_fracActiveUpperVars_iff, hP_eq]; fin_cases j <;> simp [C, h34]
  have hPZ : intActiveUpperVars C ρPre 0 = ∅ := by
    ext j; rw [mem_intActiveUpperVars_iff, hP_eq]; fin_cases j <;> simp [C, h34]
  have hmir_neg : mirCoeff (1 / 2) (-3 / 4) = -1 / 2 := by
    have hf : ⌊(-3 / 4 : ℝ)⌋ = -1 := Int.floor_eq_iff.mpr ⟨by norm_num, by norm_num⟩
    rw [mirCoeff_def, Int.fract, hf, hfr]; norm_num
  rcases reasonwMIR_formula_and_tightProp hrf with ⟨hw0, _, hwPW, hwOut, hwRhs, hwCeil, _⟩
  refine ⟨C, ρPre, ρPost, hrf, fun hdom ↦ ?_, fun hdom ↦ ?_⟩
  · have hx₁_c := (dominates_iff.mp hdom) ![1, 0, 0]
      (mem_boundBox_iff.mpr fun j ↦ by fin_cases j <;> norm_num)
      (by rw [LinearConstraint.satisfies_iff, hwRhs, hwCeil, hPZ, Finset.sum_empty, add_zero,
            dotProduct, Fin.sum_univ_three, hw0]; norm_num)
    rw [LinearConstraint.satisfies_iff, reasoncMIR_rhs, hP_eq, dotProduct, Fin.sum_univ_three,
      reasoncMIR_a_self] at hx₁_c
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.tail_cons,
      Matrix.head_cons, mul_zero, add_zero, mul_one, Finset.sum_singleton] at hx₁_c
    rw [show C.rhs - C.a 1 = 1 / 2 by norm_num [C], show -C.a 1 = -3 / 4 by norm_num [C],
      hmir_neg] at hx₁_c; linarith
  · have hx₂_cg : (reasonCG C ρPre 0).Satisfies ![1 / 2, 1, 1 / 2] := by
      rw [LinearConstraint.satisfies_iff, reasonCG_def, cgCut_rhs, weakenSet_rhs, hPW,
        Finset.sum_singleton, termMaxAct_zero_one_of_nonneg_dom (by norm_num [C]), dotProduct,
        Fin.sum_univ_three]
      simp only [cgCut_a_of_mem _ (Finset.mem_univ _)]
      rw [weakenSet_a_of_notMem _ _ C (by decide),
        weakenSet_a_of_mem _ _ C (Finset.mem_singleton_self 1),
        weakenSet_a_of_notMem _ _ C (by decide), show ⌈C.a 0⌉ = 1 by norm_num [C],
        show ⌈C.a 2⌉ = 1 from Int.ceil_eq_iff.mpr ⟨by norm_num [C], by norm_num [C]⟩,
        show C.rhs - C.a 1 = 1 / 2 by norm_num [C], hcl]; norm_num
    have hx₂_w := (dominates_iff.mp hdom) ![1 / 2, 1, 1 / 2] (mem_boundBox_iff.mpr fun j ↦ by
      fin_cases j <;> exact ⟨EReal.coe_le_coe_iff.mpr (by norm_num),
        EReal.coe_le_coe_iff.mpr (by norm_num)⟩) hx₂_cg
    have ha2_w : (reasonwMIR C ρPre 0).a 2 = 1 / 2 := by
      rcases hwOut 2 (by decide) (by simp [hP_eq]) with ⟨h1, h2⟩
      have hf : ⌊(1 / 4 : ℝ)⌋ = 0 := Int.floor_eq_iff.mpr ⟨by norm_num, by norm_num⟩
      rw [h1, h2, show C.rhs - ∑ j ∈ activeUpperVars ρPre 0, C.a j = 1 / 2 by
        rw [hP_eq, Finset.sum_singleton]; norm_num [C],
        show C.a 2 = 1 / 4 by norm_num [C], mirCoeff_def, Int.fract, hf, hfr]; norm_num
    rw [LinearConstraint.satisfies_iff, hwRhs, hwCeil, hPZ, Finset.sum_empty, add_zero, dotProduct,
      Fin.sum_univ_three, hw0, hwPW 1 (by simp [hPW]), ha2_w] at hx₂_w
    norm_num at hx₂_w

/-- Incomparability of coefficient-tightening reduction (`reduceCTFull` / `reduceCTList`) with
both `reasoncMIR` and `reasonCG` (`dominance.tex:108-113`, Gocht–Nordström–Yehudayoff):
- Witness 1 (`C₁ : x₀ + (5/4) x₁ ≥ 1/2` on `[0, 1] × [0, 0]`): neither `reasoncMIR` nor `reasonCG`
  dominates `reduceCTFull` over `[0, 1]²` (witnessed by `(0, 3/4)`).
- Witness 2 (`C₂ : x₀ + x₁ + (1/3) x₂ ≥ 3/2` on `[0, 1] × [0, 1] × [0, 0]`): `reduceCTFull`
  (equal to `reduceCTList C₂ [1]`) dominates neither `reasoncMIR` nor `reasonCG` over `[0, 1]³`
  (witnessed by `(1/2, 0, 1)`). -/
theorem incomparable_reduceCT_reasoncMIR_and_reasonCG :
    (∃ (C₁ : LinearConstraint (Fin 2)) (ρPre₁ ρPost₁ : NodeState (Fin 2)),
      ReasonForm C₁ ρPre₁ ρPost₁ 0 ∧
      ¬ Dominates (fun _ ↦ (0 : EReal)) (fun _ ↦ (1 : EReal))
          (reasoncMIR C₁ ρPre₁ 0) (reduceCTFull C₁ ρPre₁ 0) ∧
      ¬ Dominates (fun _ ↦ (0 : EReal)) (fun _ ↦ (1 : EReal))
          (reasonCG C₁ ρPre₁ 0) (reduceCTFull C₁ ρPre₁ 0)) ∧
    (∃ (C₂ : LinearConstraint (Fin 3)) (ρPre₂ ρPost₂ : NodeState (Fin 3)),
      ReasonForm C₂ ρPre₂ ρPost₂ 0 ∧
      reduceCTList C₂ [1] = reduceCTFull C₂ ρPre₂ 0 ∧
      ¬ Dominates (fun _ ↦ (0 : EReal)) (fun _ ↦ (1 : EReal))
          (reduceCTFull C₂ ρPre₂ 0) (reasoncMIR C₂ ρPre₂ 0) ∧
      ¬ Dominates (fun _ ↦ (0 : EReal)) (fun _ ↦ (1 : EReal))
          (reduceCTFull C₂ ρPre₂ 0) (reasonCG C₂ ρPre₂ 0)) := by
  have h12_cl : ⌈(1 / 2 : ℝ)⌉ = 1 := Int.ceil_eq_iff.mpr ⟨by norm_num, by norm_num⟩
  have h12_fl : ⌊(1 / 2 : ℝ)⌋ = 0 := Int.floor_eq_iff.mpr ⟨by norm_num, by norm_num⟩
  have h12_fr : Int.fract (1 / 2 : ℝ) = 1 / 2 := by rw [Int.fract, h12_fl]; norm_num
  refine ⟨?_, ?_⟩
  · let C₁ : LinearConstraint (Fin 2) := { a := ![1, 5 / 4], rhs := 1 / 2 }
    let ρPre₁ : NodeState (Fin 2) := { ℓ := ![0, 0], u := ![1, 0] }
    let ρPost₁ : NodeState (Fin 2) := { ℓ := ![1, 0], u := ![1, 0] }
    have hP₁ : activeUpperVars ρPre₁ 0 = ∅ := by ext j; fin_cases j <;> simp [ρPre₁]
    have hres₁ : resMaxAct C₁ ρPre₁ 0 = 0 := by
      rw [resMaxAct_eq_sum_erase, show (Finset.univ.erase (0 : Fin 2)) = {1} by decide,
        Finset.sum_singleton]; simp [C₁, ρPre₁, termMaxAct_def]
    have hpb₁ : propBound C₁ ρPre₁ 0 = 1 / 2 := by
      rw [propBound_def, hres₁, EReal.toReal_zero]; simp [C₁]
    have hdl₁ : (deducedLower Set.univ C₁ ρPre₁ 0 : EReal) = 1 := by
      rw [deducedLower_of_mem C₁ ρPre₁ (Set.mem_univ 0), hpb₁, h12_cl]; norm_num
    have hrf₁ : ReasonForm C₁ ρPre₁ ρPost₁ 0 := by
      rw [reasonForm_iff, propagatesStep_iff]
      refine ⟨fun j ↦ by fin_cases j <;> simp [ρPre₁], rfl, rfl, rfl,
        fun j hj ↦ by fin_cases j <;> [exact absurd rfl hj; norm_num [C₁]],
        ⟨isExtendedBox_iff.mpr fun j ↦ by
            fin_cases j <;> exact ⟨by norm_num [ρPre₁], EReal.coe_ne_top _, EReal.coe_ne_bot _⟩,
          isExtendedBox_iff.mpr fun j ↦ by
            fin_cases j <;> exact ⟨by norm_num [ρPost₁], EReal.coe_ne_top _, EReal.coe_ne_bot _⟩,
          ?_, hres₁ ▸ EReal.coe_lt_top 0,
          fun j hj ↦ by fin_cases j <;> simp [ρPre₁, ρPost₁] at hj ⊢,
          Or.inl ⟨by norm_num [C₁], by rw [hdl₁]; norm_num [ρPre₁], by rw [hdl₁]; norm_num [ρPost₁],
            rfl⟩⟩, ?_⟩
      · rw [isFeasible_iff, maxAct_eq_term_add_resMaxAct C₁ ρPre₁ 0, hres₁,
          termMaxAct_of_pos (by norm_num [C₁] : 0 < C₁.a 0) (by norm_num [ρPre₁])]
        simp only [C₁, ρPre₁, Matrix.cons_val_zero, mul_one, add_zero, EReal.coe_le_coe_iff]
        norm_num
      · rw [isTightProp_iff, hpb₁]; exact fun h ↦ h.elim (fun hm ↦ hm (Set.mem_univ 0))
          (not_exists_int_of_mem_Ioo_dom (x := 1 / 2) (by norm_num) (by norm_num))
    have hmir54 : mirCoeff (1 / 2) (5 / 4) = 3 / 2 := by
      have hf : ⌊(5 / 4 : ℝ)⌋ = 1 := Int.floor_eq_iff.mpr ⟨by norm_num, by norm_num⟩
      rw [mirCoeff_def, Int.fract, hf, h12_fr]; norm_num
    have hx_box : (![0, 3 / 4] : Fin 2 → ℝ) ∈
        boundBox (fun _ ↦ (0 : EReal)) (fun _ ↦ (1 : EReal)) := by
      rw [mem_boundBox_iff]; intro j; fin_cases j <;>
        exact ⟨EReal.coe_le_coe_iff.mpr (by norm_num), EReal.coe_le_coe_iff.mpr (by norm_num)⟩
    have hw_empty₁ :
        weakenSet ∅ (fun _ ↦ (0 : EReal)) (fun _ ↦ (1 : EReal)) C₁ = C₁ := by
      ext j <;> simp
    have hx_not_ct : ¬ (reduceCTFull C₁ ρPre₁ 0).Satisfies ![0, 3 / 4] := by
      rw [reduceCTFull_def, hP₁, hw_empty₁, LinearConstraint.satisfies_iff, coefTightBin_rhs,
        dotProduct, Fin.sum_univ_two, coefTightBin_a, coefTightBin_a]
      simp only [C₁, Matrix.cons_val_zero, Matrix.cons_val_one]
      norm_num
    have hx_mir : (reasoncMIR C₁ ρPre₁ 0).Satisfies ![0, 3 / 4] := by
      rw [LinearConstraint.satisfies_iff, reasoncMIR_rhs, hP₁, Finset.sum_empty, sub_zero,
        dotProduct, Fin.sum_univ_two, reasoncMIR_a_self,
        reasoncMIR_a_of_notMem C₁ ρPre₁ (by decide) (by simp [hP₁])]
      simp only [Matrix.cons_val_zero, Matrix.cons_val_one, mul_zero, zero_add, hP₁,
        Finset.sum_empty, sub_zero]
      rw [show C₁.rhs = 1 / 2 by rfl, show C₁.a 1 = 5 / 4 by rfl, hmir54]
      norm_num
    have hx_cg : (reasonCG C₁ ρPre₁ 0).Satisfies ![0, 3 / 4] := by
      have hPW : fracActiveUpperVars C₁ ρPre₁ 0 = ∅ := by simp [fracActiveUpperVars, hP₁]
      rw [LinearConstraint.satisfies_iff, reasonCG_def, hPW, hw_empty₁, cgCut_rhs,
        dotProduct, Fin.sum_univ_two, cgCut_a_of_mem _ (Finset.mem_univ _),
        cgCut_a_of_mem _ (Finset.mem_univ _)]
      have hc0 : ⌈C₁.a 0⌉ = 1 := by norm_num [C₁]
      have hc1 : ⌈C₁.a 1⌉ = 2 := Int.ceil_eq_iff.mpr ⟨by norm_num [C₁], by norm_num [C₁]⟩
      rw [hc0, hc1, show C₁.rhs = 1 / 2 by rfl, h12_cl]
      norm_num
    exact ⟨C₁, ρPre₁, ρPost₁, hrf₁, fun hdom ↦ hx_not_ct ((dominates_iff.mp hdom) _ hx_box hx_mir),
      fun hdom ↦ hx_not_ct ((dominates_iff.mp hdom) _ hx_box hx_cg)⟩
  · let C₂ : LinearConstraint (Fin 3) := { a := ![1, 1, 1 / 3], rhs := 3 / 2 }
    let ρPre₂ : NodeState (Fin 3) := { ℓ := ![0, 0, 0], u := ![1, 1, 0] }
    let ρPost₂ : NodeState (Fin 3) := { ℓ := ![1, 0, 0], u := ![1, 1, 0] }
    have hP₂ : activeUpperVars ρPre₂ 0 = {1} := by ext j; fin_cases j <;> simp [ρPre₂]
    have hres₂ : resMaxAct C₂ ρPre₂ 0 = ((1 : ℝ) : EReal) := by
      rw [resMaxAct_eq_sum_erase, show (Finset.univ.erase (0 : Fin 3)) = {1, 2} by decide,
        Finset.sum_pair (by decide : (1 : Fin 3) ≠ 2),
        termMaxAct_of_pos (by norm_num [C₂] : 0 < C₂.a 1) (by norm_num [ρPre₂]),
        show termMaxAct (C₂.a 2) (ρPre₂.ℓ 2) (ρPre₂.u 2) = 0 by simp [C₂, ρPre₂, termMaxAct_def]]
      simp [C₂, ρPre₂]
    have hpb₂ : propBound C₂ ρPre₂ 0 = 1 / 2 := by
      rw [propBound_def, hres₂, EReal.toReal_coe]; norm_num [C₂]
    have hdl₂ : (deducedLower Set.univ C₂ ρPre₂ 0 : EReal) = 1 := by
      rw [deducedLower_of_mem C₂ ρPre₂ (Set.mem_univ 0), hpb₂, h12_cl]; norm_num
    have hrf₂ : ReasonForm C₂ ρPre₂ ρPost₂ 0 := by
      rw [reasonForm_iff, propagatesStep_iff]
      refine ⟨fun j ↦ by fin_cases j <;> simp [ρPre₂], rfl, rfl, rfl,
        fun j hj ↦ by fin_cases j <;> [exact absurd rfl hj; norm_num [C₂]; norm_num [C₂]],
        ⟨isExtendedBox_iff.mpr fun j ↦ by
            fin_cases j <;> exact ⟨by norm_num [ρPre₂], EReal.coe_ne_top _, EReal.coe_ne_bot _⟩,
          isExtendedBox_iff.mpr fun j ↦ by
            fin_cases j <;> exact ⟨by norm_num [ρPost₂], EReal.coe_ne_top _, EReal.coe_ne_bot _⟩,
          ?_, hres₂ ▸ EReal.coe_lt_top 1,
          fun j hj ↦ by fin_cases j <;> simp [ρPre₂, ρPost₂] at hj ⊢,
          Or.inl ⟨by norm_num [C₂], by rw [hdl₂]; norm_num [ρPre₂], by rw [hdl₂]; norm_num [ρPost₂],
            rfl⟩⟩, ?_⟩
      · rw [isFeasible_iff, maxAct_eq_term_add_resMaxAct C₂ ρPre₂ 0, hres₂,
          termMaxAct_of_pos (by norm_num [C₂] : 0 < C₂.a 0) (by norm_num [ρPre₂])]
        simp only [C₂, ρPre₂, Matrix.cons_val_zero, mul_one, ← EReal.coe_add, EReal.coe_le_coe_iff]
        norm_num
      · rw [isTightProp_iff, hpb₂]; exact fun h ↦ h.elim (fun hm ↦ hm (Set.mem_univ 0))
          (not_exists_int_of_mem_Ioo_dom (x := 1 / 2) (by norm_num) (by norm_num))
    have hlist_eq : reduceCTList C₂ [1] = reduceCTFull C₂ ρPre₂ 0 := by
      rw [reduceCTList_cons, reduceCTList_nil, reduceCTStep_def, reduceCTFull_def, hP₂]
      congr 1; ext j
      · by_cases hj : j = 1 <;> simp [hj]
      · simp
    have hx_box : (![1 / 2, 0, 1] : Fin 3 → ℝ) ∈
        boundBox (fun _ ↦ (0 : EReal)) (fun _ ↦ (1 : EReal)) := by
      rw [mem_boundBox_iff]; intro j; fin_cases j <;>
        exact ⟨EReal.coe_le_coe_iff.mpr (by norm_num), EReal.coe_le_coe_iff.mpr (by norm_num)⟩
    have hx_ct : (reduceCTFull C₂ ρPre₂ 0).Satisfies ![1 / 2, 0, 1] := by
      have hw_rhs :
          (weakenSet {1} (fun _ ↦ (0 : EReal)) (fun _ ↦ (1 : EReal)) C₂).rhs = 1 / 2 := by
        rw [weakenSet_rhs, Finset.sum_singleton,
          termMaxAct_zero_one_of_nonneg_dom (by norm_num [C₂])]
        norm_num [C₂]
      rw [reduceCTFull_def, hP₂, LinearConstraint.satisfies_iff, coefTightBin_rhs, hw_rhs,
        dotProduct, Fin.sum_univ_three]
      simp only [coefTightBin_a, hw_rhs]
      rw [weakenSet_a_of_notMem _ _ C₂ (by decide),
        weakenSet_a_of_mem _ _ C₂ (Finset.mem_singleton_self 1),
        weakenSet_a_of_notMem _ _ C₂ (by decide)]
      norm_num [C₂]
    have hx_not_mir : ¬ (reasoncMIR C₂ ρPre₂ 0).Satisfies ![1 / 2, 0, 1] := by
      have hmir_n1 : mirCoeff (1 / 2 : ℝ) (-1) = -1 := by
        rw [← Int.cast_one, ← Int.cast_neg, mirCoeff_intCast]
      have hmir_13 : mirCoeff (1 / 2 : ℝ) (1 / 3) = 2 / 3 := by
        have hf : ⌊(1 / 3 : ℝ)⌋ = 0 := Int.floor_eq_iff.mpr ⟨by norm_num, by norm_num⟩
        rw [mirCoeff_def, Int.fract, hf, h12_fr]; norm_num
      rw [LinearConstraint.satisfies_iff, reasoncMIR_rhs, hP₂, Finset.sum_singleton, dotProduct,
        Fin.sum_univ_three, reasoncMIR_a_self, reasoncMIR_a_of_mem C₂ ρPre₂ (by simp [hP₂]),
        reasoncMIR_a_of_notMem C₂ ρPre₂ (by decide) (by simp [hP₂])]
      simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.tail_cons,
        Matrix.head_cons, mul_zero, add_zero, mul_one, hP₂, Finset.sum_singleton]
      rw [show C₂.rhs - C₂.a 1 = 1 / 2 by norm_num [C₂], show -C₂.a 1 = -1 by norm_num [C₂],
        show C₂.a 2 = 1 / 3 by norm_num [C₂], hmir_n1, hmir_13]
      norm_num
    have hx_not_cg : ¬ (reasonCG C₂ ρPre₂ 0).Satisfies ![1 / 2, 0, 1] := by
      have hPW : fracActiveUpperVars C₂ ρPre₂ 0 = ∅ := by
        ext j; rw [mem_fracActiveUpperVars_iff, hP₂]; fin_cases j <;> simp [C₂]
      have hw_empty₂ :
          weakenSet ∅ (fun _ ↦ (0 : EReal)) (fun _ ↦ (1 : EReal)) C₂ = C₂ := by
        ext j <;> simp
      have h32_cl : ⌈(3 / 2 : ℝ)⌉ = 2 := Int.ceil_eq_iff.mpr ⟨by norm_num, by norm_num⟩
      have h13_cl : ⌈(1 / 3 : ℝ)⌉ = 1 := Int.ceil_eq_iff.mpr ⟨by norm_num, by norm_num⟩
      rw [LinearConstraint.satisfies_iff, reasonCG_def, hPW, hw_empty₂, cgCut_rhs,
        dotProduct, Fin.sum_univ_three, cgCut_a_of_mem _ (Finset.mem_univ _),
        cgCut_a_of_mem _ (Finset.mem_univ _), cgCut_a_of_mem _ (Finset.mem_univ _)]
      simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.tail_cons,
        Matrix.head_cons, mul_zero, add_zero, mul_one]
      rw [show C₂.rhs = 3 / 2 by rfl, h32_cl, show C₂.a 0 = 1 by rfl,
        show ⌈(1 : ℝ)⌉ = 1 by norm_num, show C₂.a 2 = 1 / 3 by rfl, h13_cl]
      norm_num
    exact ⟨C₂, ρPre₂, ρPost₂, hrf₂, hlist_eq,
      fun hdom ↦ hx_not_mir ((dominates_iff.mp hdom) _ hx_box hx_ct),
      fun hdom ↦ hx_not_cg ((dominates_iff.mp hdom) _ hx_box hx_ct)⟩

end Papers.arxiv_2410_15110
