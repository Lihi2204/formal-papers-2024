module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: G. C. Bento, J. X. Cruz Neto, J. O. Lopes,
   B. S. Mordukhovich, P. R. Silva Filho, "A Refined Proximal Algorithm for Nonconvex
   Multiobjective Optimization in Hilbert Spaces", arXiv:2403.09922,
   https://arxiv.org/abs/2403.09922. Public domain dedication under CC0 1.0
   (https://creativecommons.org/publicdomain/zero/1.0/), provided without warranties (see
   https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications: formalized in
   Lean 4; no endorsement by the original authors is implied. See
   Papers/arxiv-2403.09922/README.md.
-/

public import Mathlib.Analysis.InnerProductSpace.l2Space
public import Papers.arxiv_2403_09922.ParetoCriticality

import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Papers.arxiv_2403_09922.FejerConvergence
import TauCeti.Topology.Algebra.Module.WeakSpace

/-!
# Counterexamples for Pareto Criticality Quantifier Order and Weak Subdifferential Graph Closure

Explicit counterexamples documenting two statement discrepancies in G. C. Bento, J. X. Cruz Neto,
J. O. Lopes, B. S. Mordukhovich, and P. R. Silva Filho, *A Refined Proximal Algorithm for Nonconvex
Multiobjective Optimization in Hilbert Spaces*, `arXiv:2403.09922v1`
(https://arxiv.org/abs/2403.09922; CC0 1.0 Public Domain Dedication,
https://creativecommons.org/publicdomain/zero/1.0/), Section 2 (`main.tex` lines 182–187 and
224–230):

1. **Smooth convex bi-objective counterexample `(e^x, e^{-x})` on `ℝ` and `[-1, 1]`**:
   `expPairObj x = (e^x, e^{-x})` is smooth, strictly positive, convex, and `ℝ²_+`-complete, with
   `0` Pareto efficient and a fixed point of the vectorial proximal step (`improveSet Ω expPairObj 0
   = {0}`), satisfying `IsMordukhovichParetoCritical Ω expPairObj 0` while failing literal
   single-coordinate criticality `IsSingleCoordParetoCritical Ω expPairObj 0`.
2. **Smooth cubic functional `f(x) = ⟪e_0, x⟫ ‖x‖²` on `ℓ²(ℕ, ℝ)`**:
   `weakGraphCounterexampleFun` is `C^∞` smooth and `3`-Lipschitz on the closed unit ball around
   `0`, with `x^k = e_{k+1} ⇀ 0` weakly and `w^k = e_0 ∈ ∂^M f(x^k)` satisfying `w^k ⇀ e_0`, yet
   `∂^M f(0) = {0}` does not contain `e_0`.

## Main declarations (`namespace Papers.«arxiv-2403.09922»`)

- **Bi-objective counterexample `(e^x, e^{-x})` on `ℝ`**: `expPairObj`, `expPairObj_def`,
  `expPairObj_apply`, `expPairObj_zero`, `expPairObj_one`, `expPairObj_pos`, `contDiff_expPairObj`,
  `locallyLipschitz_expPairObj`, `convexOn_expPairObj`,
  `hilbertMordukhovichSubdiffReal_expPairObj_zero`,
  `hilbertMordukhovichSubdiffReal_expPairObj_one`, `improveSet_expPairObj_zero`,
  `improveSet_univ_expPairObj_zero`, `improveSet_Icc_expPairObj_zero`,
  `isEfficient_expPairObj_zero`, `isWeaklyEfficient_expPairObj_zero`,
  `isWeaklyEfficient_proximalObj_expPairObj_zero`,
  `eq_zero_of_isWeaklyEfficient_proximalObj_expPairObj_zero`,
  `isWeaklyEfficient_const_zero_proximalObj_expPairObj`, `isParetoCompleteOn_expPairObj_zero`,
  `isMordukhovichParetoCritical_expPairObj_zero`, `not_isSingleCoordParetoCritical_expPairObj_zero`,
  `expPairObj_univ_counterexample`, `expPairObj_Icc_counterexample`.
- **`ℓ²(ℕ, ℝ)` weak-weak subdifferential graph counterexample**: `weakGraphCounterexampleFun`,
  `weakGraphCounterexampleXSeq`, `weakGraphCounterexampleWSeq`,
  `hasStrictFDerivAt_weakGraphCounterexampleFun`, `lipschitzOnWith_weakGraphCounterexampleFun`,
  `hilbertMordukhovichSubdiffReal_weakGraphCounterexampleFun_xSeq`,
  `mem_hilbertMordukhovichSubdiffReal_weakGraphCounterexampleFun_xSeq`,
  `tendsto_toWeakSpace_weakGraphCounterexampleXSeq`,
  `tendsto_toWeakSpace_weakGraphCounterexampleWSeq`,
  `hilbertMordukhovichSubdiffReal_weakGraphCounterexampleFun_zero`,
  `notMem_hilbertMordukhovichSubdiffReal_weakGraphCounterexampleFun_zero`,
  `weakGraph_l2_counterexample`.

## Source correspondence

- `main.tex` lines 182–187 (`\label{crit-pareto}`, Definition 1) and lines 432–465, 532–545:
  `expPairObj_univ_counterexample`, `expPairObj_Icc_counterexample`.
- `main.tex` lines 224–230 (`\label{weakgraph}`, Theorem 2): `weakGraph_l2_counterexample`.
-/

@[expose] public section

namespace Papers.arxiv_2403_09922

open Filter Function Metric Set Topology Multiobjective VariationalAnalysis
open scoped ENNReal InnerProductSpace NNReal Pointwise

/-! ### 1. Smooth convex bi-objective counterexample `(e^x, e^{-x})` to literal Definition 1 -/

section ExpPairCounterexample

/-- Smooth strictly positive convex bi-objective map `(e^x, e^{-x})` on `ℝ`. -/
noncomputable def expPairObj (x : ℝ) (i : Fin 2) : ℝ :=
  if i = 0 then Real.exp x else Real.exp (-x)
theorem expPairObj_def (x : ℝ) (i : Fin 2) :
    expPairObj x i = if i = 0 then Real.exp x else Real.exp (-x) := rfl
theorem expPairObj_apply (x : ℝ) (i : Fin 2) :
    expPairObj x i = if i = 0 then Real.exp x else Real.exp (-x) := rfl
@[simp, grind =] theorem expPairObj_zero (x : ℝ) : expPairObj x 0 = Real.exp x := rfl
@[simp, grind =] theorem expPairObj_one (x : ℝ) : expPairObj x 1 = Real.exp (-x) := rfl

/-- Both coordinates of `expPairObj` are strictly positive everywhere on `ℝ`. -/
theorem expPairObj_pos (x : ℝ) (i : Fin 2) : 0 < expPairObj x i := by
  fin_cases i <;> simp [Real.exp_pos]
/-- Both coordinates of `expPairObj` are `C^∞` smooth (`ContDiff ℝ ⊤`) on `ℝ`. -/
theorem contDiff_expPairObj (i : Fin 2) : ContDiff ℝ ⊤ (fun x ↦ expPairObj x i) := by
  fin_cases i
  · exact Real.contDiff_exp
  · exact Real.contDiff_exp.comp contDiff_neg
/-- Both coordinates of `expPairObj` are locally Lipschitz everywhere on `ℝ`. -/
theorem locallyLipschitz_expPairObj (i : Fin 2) : LocallyLipschitz (fun x ↦ expPairObj x i) :=
  ((contDiff_expPairObj i).of_le le_top).locallyLipschitz
/-- Both coordinates of `expPairObj` are convex on `Set.univ : Set ℝ`. -/
theorem convexOn_expPairObj (i : Fin 2) : ConvexOn ℝ Set.univ (fun x ↦ expPairObj x i) := by
  fin_cases i
  · exact convexOn_exp
  · refine ⟨convex_univ, fun x _ y _ a b ha hb hab ↦ ?_⟩
    have h := convexOn_exp.2 (mem_univ (-x)) (mem_univ (-y)) ha hb hab
    simp only [Fin.mk_one, expPairObj_one, smul_eq_mul] at h ⊢
    rwa [show -(a * x + b * y) = a * -x + b * -y by ring]

private lemma hasStrictFDerivAt_real_of_hasStrictDerivAt {f : ℝ → ℝ} {g x : ℝ}
    (hf : HasStrictDerivAt f g x) : HasStrictFDerivAt f (innerSL ℝ g) x := by
  refine hf.hasStrictFDerivAt.congr_fderiv ?_; ext
  simp only [ContinuousLinearMap.toSpanSingleton_apply, one_smul, innerSL_apply_apply,
    RCLike.inner_apply, conj_trivial, one_mul]
/-- At `0 : ℝ`, `∂^M (expPairObj · 0)(0) = {1}`. -/
theorem hilbertMordukhovichSubdiffReal_expPairObj_zero :
    hilbertMordukhovichSubdiffReal (fun x ↦ expPairObj x 0) 0 = {(1 : ℝ)} := by
  have hd : HasStrictDerivAt (fun x : ℝ ↦ Real.exp x) 1 0 := by
    simpa only [Real.exp_zero] using Real.hasStrictDerivAt_exp 0
  exact (hasStrictFDerivAt_real_of_hasStrictDerivAt hd).hilbertMordukhovichSubdiffReal_eq_singleton
/-- At `0 : ℝ`, `∂^M (expPairObj · 1)(0) = {-1}`. -/
theorem hilbertMordukhovichSubdiffReal_expPairObj_one :
    hilbertMordukhovichSubdiffReal (fun x ↦ expPairObj x 1) 0 = {(-1 : ℝ)} := by
  have hd : HasStrictDerivAt (fun x : ℝ ↦ Real.exp (-x)) (-1) 0 := by
    have h1 := (hasStrictDerivAt_neg (0 : ℝ)).exp
    rwa [neg_zero, Real.exp_zero, one_mul] at h1
  exact (hasStrictFDerivAt_real_of_hasStrictDerivAt hd).hilbertMordukhovichSubdiffReal_eq_singleton

/-- For any feasible set `Ω : Set ℝ` containing `0`, `improveSet Ω expPairObj 0 = {0}`. -/
theorem improveSet_expPairObj_zero {Ω : Set ℝ} (h0 : (0 : ℝ) ∈ Ω) :
    improveSet Ω expPairObj 0 = {0} := by
  ext x; simp only [mem_improveSet_iff, mem_singleton_iff]
  refine ⟨fun ⟨_, hle⟩ ↦ ?_, fun hx ↦ by subst hx; exact ⟨h0, le_rfl⟩⟩
  have hle0 : Real.exp x ≤ Real.exp 0 := hle 0
  have hle1 : Real.exp (-x) ≤ Real.exp (-0) := hle 1
  rw [Real.exp_le_exp] at hle0 hle1; linarith
/-- On `Set.univ`, `improveSet Set.univ expPairObj 0 = {0}`. -/
@[simp, grind =] theorem improveSet_univ_expPairObj_zero : improveSet Set.univ expPairObj 0 = {0} :=
  improveSet_expPairObj_zero (mem_univ 0)
/-- On `Set.Icc (-1 : ℝ) 1`, `improveSet (Set.Icc (-1 : ℝ) 1) expPairObj 0 = {0}`. -/
@[simp, grind =] theorem improveSet_Icc_expPairObj_zero :
    improveSet (Set.Icc (-1 : ℝ) 1) expPairObj 0 = {0} :=
  improveSet_expPairObj_zero ⟨by norm_num, by norm_num⟩

/-- For any `Ω : Set ℝ` containing `0`, `0` is Pareto efficient for `expPairObj` on `Ω`. -/
theorem isEfficient_expPairObj_zero {Ω : Set ℝ} (h0 : (0 : ℝ) ∈ Ω) :
    IsEfficient Ω expPairObj 0 := by
  refine isEfficient_iff_eq_of_le.mpr ⟨h0, fun x hx hle ↦ ?_⟩
  have hmem : x ∈ improveSet Ω expPairObj 0 := mem_improveSet_iff.mpr ⟨hx, hle⟩
  rw [improveSet_expPairObj_zero h0, mem_singleton_iff] at hmem; rw [hmem]
/-- For any `Ω : Set ℝ` containing `0`, `0` is weakly Pareto efficient for `expPairObj` on `Ω`. -/
theorem isWeaklyEfficient_expPairObj_zero {Ω : Set ℝ} (h0 : (0 : ℝ) ∈ Ω) :
    IsWeaklyEfficient Ω expPairObj 0 := (isEfficient_expPairObj_zero h0).isWeaklyEfficient
/-- On `Set.univ`, `0` is Pareto efficient for `expPairObj`. -/
theorem isEfficient_univ_expPairObj_zero : IsEfficient Set.univ expPairObj 0 :=
  isEfficient_expPairObj_zero (mem_univ 0)
/-- On `Set.univ`, `0` is weakly Pareto efficient for `expPairObj`. -/
theorem isWeaklyEfficient_univ_expPairObj_zero : IsWeaklyEfficient Set.univ expPairObj 0 :=
  isWeaklyEfficient_expPairObj_zero (mem_univ 0)
/-- On `Set.Icc (-1 : ℝ) 1`, `0` is Pareto efficient for `expPairObj`. -/
theorem isEfficient_Icc_expPairObj_zero : IsEfficient (Set.Icc (-1 : ℝ) 1) expPairObj 0 :=
  isEfficient_expPairObj_zero ⟨by norm_num, by norm_num⟩
/-- On `Set.Icc (-1 : ℝ) 1`, `0` is weakly Pareto efficient for `expPairObj`. -/
theorem isWeaklyEfficient_Icc_expPairObj_zero :
    IsWeaklyEfficient (Set.Icc (-1 : ℝ) 1) expPairObj 0 :=
  isWeaklyEfficient_expPairObj_zero ⟨by norm_num, by norm_num⟩

/-- For any `Ω : Set ℝ` containing `0` and any proximal parameters `lam`, `eps`, `0` is a weak
Pareto solution of `proximalObj expPairObj 0 lam eps` on `improveSet Ω expPairObj 0`. -/
theorem isWeaklyEfficient_proximalObj_expPairObj_zero {Ω : Set ℝ} (h0 : (0 : ℝ) ∈ Ω)
    (lam : ℝ) (eps : Fin 2 → ℝ) :
    IsWeaklyEfficient (improveSet Ω expPairObj 0) (proximalObj expPairObj 0 lam eps) 0 := by
  rw [improveSet_expPairObj_zero h0]
  refine isWeaklyEfficient_iff.mpr ⟨mem_singleton 0, fun y hy hdom ↦ ?_⟩
  rw [mem_singleton_iff] at hy; subst hy; exact lt_irrefl _ (hdom 0)
/-- Uniqueness of the proximal iterate from `x⁰ = 0` for `expPairObj`: every weak Pareto solution
on `improveSet Ω expPairObj 0` equals `0`. -/
theorem eq_zero_of_isWeaklyEfficient_proximalObj_expPairObj_zero {Ω : Set ℝ} (h0 : (0 : ℝ) ∈ Ω)
    {lam : ℝ} {eps : Fin 2 → ℝ} {xNext : ℝ}
    (hW : IsWeaklyEfficient (improveSet Ω expPairObj 0) (proximalObj expPairObj 0 lam eps) xNext) :
    xNext = 0 := by
  have hmem := hW.mem; rwa [improveSet_expPairObj_zero h0, mem_singleton_iff] at hmem
/-- The constant sequence `fun _ : ℕ ↦ (0 : ℝ)` is a valid vectorial PPA trajectory for
`expPairObj` on any `Ω : Set ℝ` containing `0`. -/
theorem isWeaklyEfficient_const_zero_proximalObj_expPairObj {Ω : Set ℝ} (h0 : (0 : ℝ) ∈ Ω)
    (lam : ℕ → ℝ) (eps : ℕ → Fin 2 → ℝ) (k : ℕ) :
    IsWeaklyEfficient (improveSet Ω expPairObj ((fun _ : ℕ ↦ (0 : ℝ)) k))
      (proximalObj expPairObj ((fun _ : ℕ ↦ (0 : ℝ)) k) (lam k) (eps k))
      ((fun _ : ℕ ↦ (0 : ℝ)) (k + 1)) :=
  isWeaklyEfficient_proximalObj_expPairObj_zero h0 (lam k) (eps k)

/-- For any `Ω : Set ℝ` containing `0`, `expPairObj` satisfies `IsParetoCompleteOn Ω expPairObj 0`.
-/
theorem isParetoCompleteOn_expPairObj_zero {Ω : Set ℝ} (h0 : (0 : ℝ) ∈ Ω) :
    IsParetoCompleteOn Ω expPairObj 0 := by
  rw [isParetoCompleteOn_iff]; intro a ha0 haΩ hstep
  have hle0 : ∀ k, expPairObj (a k) ≤ expPairObj 0 := fun k ↦ by
    induction k with
    | zero => rw [ha0]
    | succ k ih => exact (hstep k).trans ih
  exact ⟨0, h0, fun k ↦ by
    have hmem : a k ∈ improveSet Ω expPairObj 0 := mem_improveSet_iff.mpr ⟨haΩ k, hle0 k⟩
    rw [improveSet_expPairObj_zero h0, mem_singleton_iff] at hmem; rw [hmem]⟩
/-- On `Set.univ`, `IsParetoCompleteOn Set.univ expPairObj 0` holds. -/
theorem isParetoCompleteOn_univ_expPairObj_zero : IsParetoCompleteOn Set.univ expPairObj 0 :=
  isParetoCompleteOn_expPairObj_zero (mem_univ 0)
/-- On `Set.Icc (-1 : ℝ) 1`, `IsParetoCompleteOn (Set.Icc (-1 : ℝ) 1) expPairObj 0` holds. -/
theorem isParetoCompleteOn_Icc_expPairObj_zero :
    IsParetoCompleteOn (Set.Icc (-1 : ℝ) 1) expPairObj 0 :=
  isParetoCompleteOn_expPairObj_zero ⟨by norm_num, by norm_num⟩

/-- For any `Ω : Set ℝ` containing `0`, `0` satisfies `IsMordukhovichParetoCritical Ω expPairObj 0`.
-/
theorem isMordukhovichParetoCritical_expPairObj_zero {Ω : Set ℝ} (h0 : (0 : ℝ) ∈ Ω) :
    IsMordukhovichParetoCritical Ω expPairObj 0 := by
  refine ⟨h0, fun y _ ↦ ?_⟩
  rcases le_or_gt 0 y with hy | hy
  · refine ⟨0, 1, ?_, by simpa only [RCLike.inner_apply, conj_trivial, sub_zero, mul_one] using hy⟩
    rw [hilbertMordukhovichSubdiffReal_expPairObj_zero]; exact mem_singleton 1
  · refine ⟨1, -1, ?_, ?_⟩
    · rw [hilbertMordukhovichSubdiffReal_expPairObj_one]; exact mem_singleton (-1)
    · simp only [RCLike.inner_apply, conj_trivial, sub_zero]; linarith
/-- On `Set.univ`, `0` satisfies `IsMordukhovichParetoCritical Set.univ expPairObj 0`. -/
theorem isMordukhovichParetoCritical_univ_expPairObj_zero :
    IsMordukhovichParetoCritical Set.univ expPairObj 0 :=
  isMordukhovichParetoCritical_expPairObj_zero (mem_univ 0)
/-- On `Set.Icc (-1 : ℝ) 1`, `0` satisfies
`IsMordukhovichParetoCritical (Set.Icc (-1 : ℝ) 1) expPairObj 0`. -/
theorem isMordukhovichParetoCritical_Icc_expPairObj_zero :
    IsMordukhovichParetoCritical (Set.Icc (-1 : ℝ) 1) expPairObj 0 :=
  isMordukhovichParetoCritical_expPairObj_zero ⟨by norm_num, by norm_num⟩

/-- **Failure of literal single-coordinate Pareto criticality**: for any `Ω : Set ℝ` containing
both `-1` and `1`, `¬ IsSingleCoordParetoCritical Ω expPairObj 0`. -/
theorem not_isSingleCoordParetoCritical_expPairObj_zero {Ω : Set ℝ} (hm1 : (-1 : ℝ) ∈ Ω)
    (hp1 : (1 : ℝ) ∈ Ω) : ¬ IsSingleCoordParetoCritical Ω expPairObj 0 := by
  rintro ⟨_, i, ω, hω, hall⟩
  fin_cases i
  · rw [Fin.zero_eta, hilbertMordukhovichSubdiffReal_expPairObj_zero, mem_singleton_iff] at hω
    subst hω; have hineq := hall (-1) hm1
    simp only [RCLike.inner_apply, conj_trivial, sub_zero, mul_one] at hineq; linarith
  · rw [Fin.mk_one, hilbertMordukhovichSubdiffReal_expPairObj_one, mem_singleton_iff] at hω
    subst hω; have hineq := hall 1 hp1
    simp only [RCLike.inner_apply, conj_trivial, sub_zero, one_mul] at hineq; linarith
/-- On `Set.univ`, `¬ IsSingleCoordParetoCritical Set.univ expPairObj 0`. -/
theorem not_isSingleCoordParetoCritical_univ_expPairObj_zero :
    ¬ IsSingleCoordParetoCritical Set.univ expPairObj 0 :=
  not_isSingleCoordParetoCritical_expPairObj_zero (mem_univ _) (mem_univ _)
/-- On `Set.Icc (-1 : ℝ) 1`, `¬ IsSingleCoordParetoCritical (Set.Icc (-1 : ℝ) 1) expPairObj 0`. -/
theorem not_isSingleCoordParetoCritical_Icc_expPairObj_zero :
    ¬ IsSingleCoordParetoCritical (Set.Icc (-1 : ℝ) 1) expPairObj 0 :=
  not_isSingleCoordParetoCritical_expPairObj_zero ⟨by norm_num, by norm_num⟩
    ⟨by norm_num, by norm_num⟩
/-- **Packaged unconstrained (`Ω = Set.univ`) counterexample to literal Definition 1**: `expPairObj`
is smooth, locally Lipschitz, strictly positive, convex, and `ℝ²_+`-complete at `0`, with `0`
Pareto efficient, uniquely solving the proximal step (`x¹ = x⁰ = 0`), and satisfying
`IsMordukhovichParetoCritical`, yet failing `IsSingleCoordParetoCritical`. -/
theorem expPairObj_univ_counterexample :
    (∀ x i, 0 < expPairObj x i) ∧ (∀ i, ContDiff ℝ ⊤ (fun x ↦ expPairObj x i)) ∧
      (∀ i, ConvexOn ℝ Set.univ (fun x ↦ expPairObj x i)) ∧
      IsEfficient Set.univ expPairObj 0 ∧
      IsParetoCompleteOn Set.univ expPairObj 0 ∧
      IsMordukhovichParetoCritical Set.univ expPairObj 0 ∧
      ¬ IsSingleCoordParetoCritical Set.univ expPairObj 0 :=
  ⟨expPairObj_pos, contDiff_expPairObj, convexOn_expPairObj,
    isEfficient_univ_expPairObj_zero,
    isParetoCompleteOn_univ_expPairObj_zero, isMordukhovichParetoCritical_univ_expPairObj_zero,
    not_isSingleCoordParetoCritical_univ_expPairObj_zero⟩
/-- **Packaged compact-interval (`Ω = Set.Icc (-1 : ℝ) 1`) counterexample to literal Definition 1**:
all smoothness, positivity, convexity, efficiency, and `ℝ²_+`-completeness
properties hold on `[-1, 1]`, with `IsMordukhovichParetoCritical` true and
`IsSingleCoordParetoCritical` false at `0`. -/
theorem expPairObj_Icc_counterexample :
    (∀ x i, 0 < expPairObj x i) ∧ (∀ i, ContDiff ℝ ⊤ (fun x ↦ expPairObj x i)) ∧
      (∀ i, ConvexOn ℝ Set.univ (fun x ↦ expPairObj x i)) ∧
      IsEfficient (Set.Icc (-1 : ℝ) 1) expPairObj 0 ∧
      IsParetoCompleteOn (Set.Icc (-1 : ℝ) 1) expPairObj 0 ∧
      IsMordukhovichParetoCritical (Set.Icc (-1 : ℝ) 1) expPairObj 0 ∧
      ¬ IsSingleCoordParetoCritical (Set.Icc (-1 : ℝ) 1) expPairObj 0 :=
  ⟨expPairObj_pos, contDiff_expPairObj,
    convexOn_expPairObj, isEfficient_Icc_expPairObj_zero,
    isParetoCompleteOn_Icc_expPairObj_zero, isMordukhovichParetoCritical_Icc_expPairObj_zero,
    not_isSingleCoordParetoCritical_Icc_expPairObj_zero⟩

end ExpPairCounterexample

/-! ### 2. `ℓ²(ℕ, ℝ)` counterexample to weak-weak subdifferential graph closure -/

section WeakGraphCounterexampleL2

private abbrev l2Space : Type := lp (fun _ : ℕ ↦ ℝ) 2

private lemma norm_single_two_one' (k : ℕ) :
    ‖lp.single (E := fun _ : ℕ ↦ ℝ) 2 k (1 : ℝ)‖ = 1 := by
  simp only [lp.norm_single (by norm_num : (0 : ℝ≥0∞) < 2), norm_one]

/-- Cubic smooth functional `f(x) := ⟪e_0, x⟫_ℝ * ‖x‖ ^ 2` on `ℓ²(ℕ, ℝ)` refuting weak-weak
sequential closedness of `hilbertMordukhovichSubdiffReal`. -/
noncomputable def weakGraphCounterexampleFun (x : lp (fun _ : ℕ ↦ ℝ) 2) : ℝ :=
  ⟪lp.single 2 0 (1 : ℝ), x⟫_ℝ * ‖x‖ ^ 2
theorem weakGraphCounterexampleFun_def (x : lp (fun _ : ℕ ↦ ℝ) 2) :
    weakGraphCounterexampleFun x = ⟪lp.single 2 0 (1 : ℝ), x⟫_ℝ * ‖x‖ ^ 2 := rfl
@[simp, grind =] theorem weakGraphCounterexampleFun_apply (x : lp (fun _ : ℕ ↦ ℝ) 2) :
    weakGraphCounterexampleFun x = ⟪lp.single 2 0 (1 : ℝ), x⟫_ℝ * ‖x‖ ^ 2 := rfl
/-- Shifted standard basis sequence `k ↦ lp.single 2 (k + 1) (1 : ℝ)` in `ℓ²(ℕ, ℝ)`. -/
noncomputable def weakGraphCounterexampleXSeq (k : ℕ) : lp (fun _ : ℕ ↦ ℝ) 2 :=
  lp.single 2 (k + 1) (1 : ℝ)
theorem weakGraphCounterexampleXSeq_def (k : ℕ) :
    weakGraphCounterexampleXSeq k = lp.single 2 (k + 1) (1 : ℝ) := rfl
@[simp, grind =] theorem weakGraphCounterexampleXSeq_apply (k : ℕ) :
    weakGraphCounterexampleXSeq k = lp.single 2 (k + 1) (1 : ℝ) := rfl
/-- Constant unit vector sequence `k ↦ lp.single 2 0 (1 : ℝ)` in `ℓ²(ℕ, ℝ)`. -/
noncomputable def weakGraphCounterexampleWSeq (_ : ℕ) : lp (fun _ : ℕ ↦ ℝ) 2 :=
  lp.single 2 0 (1 : ℝ)
theorem weakGraphCounterexampleWSeq_def (k : ℕ) :
    weakGraphCounterexampleWSeq k = lp.single 2 0 (1 : ℝ) := rfl
@[simp, grind =] theorem weakGraphCounterexampleWSeq_apply (k : ℕ) :
    weakGraphCounterexampleWSeq k = lp.single 2 0 (1 : ℝ) := rfl

/-- Exact strict Fréchet derivative of `weakGraphCounterexampleFun` at every `x : ℓ²(ℕ, ℝ)`:
`∇f(x) = ‖x‖ ^ 2 • e_0 + (2 * ⟪e_0, x⟫_ℝ) • x`. -/
theorem hasStrictFDerivAt_weakGraphCounterexampleFun (x : lp (fun _ : ℕ ↦ ℝ) 2) :
    HasStrictFDerivAt weakGraphCounterexampleFun
      (innerSL ℝ (‖x‖ ^ 2 • lp.single 2 0 (1 : ℝ) +
        (2 * ⟪lp.single 2 0 (1 : ℝ), x⟫_ℝ) • x)) x := by
  let e₀ : l2Space := lp.single 2 0 (1 : ℝ)
  have h1 : HasStrictFDerivAt (fun z : l2Space ↦ ⟪e₀, z⟫_ℝ) (innerSL ℝ e₀) x :=
    (innerSL ℝ e₀).hasStrictFDerivAt
  have h2 : HasStrictFDerivAt (fun z : l2Space ↦ ‖z‖ ^ 2) (innerSL ℝ ((2 : ℝ) • x)) x := by
    convert hasStrictFDerivAt_norm_sq x using 1; ext v; simp
  refine (h1.mul h2).congr_fderiv ?_; ext v
  simp only [FunLike.coe_add, Pi.add_apply, FunLike.coe_smul, Pi.smul_apply, innerSL_apply_apply,
    smul_eq_mul, inner_add_left, real_inner_smul_left, e₀]
  ring

/-- `weakGraphCounterexampleFun` is `3`-Lipschitz on the closed unit ball `Metric.closedBall 0 1`
in `ℓ²(ℕ, ℝ)`. -/
theorem lipschitzOnWith_weakGraphCounterexampleFun :
    LipschitzOnWith 3 weakGraphCounterexampleFun
      (Metric.closedBall (0 : lp (fun _ : ℕ ↦ ℝ) 2) 1) := by
  let e₀ : l2Space := lp.single 2 0 (1 : ℝ)
  have he₀ : ‖e₀‖ = 1 := norm_single_two_one' 0
  refine LipschitzOnWith.of_dist_le_mul fun x hx y hy ↦ ?_
  have hx1 : ‖x‖ ≤ 1 := by simpa only [mem_closedBall, dist_zero_right] using hx
  have hy1 : ‖y‖ ≤ 1 := by simpa only [mem_closedBall, dist_zero_right] using hy
  rw [Real.dist_eq, dist_eq_norm, weakGraphCounterexampleFun_apply,
    weakGraphCounterexampleFun_apply,
    show ⟪e₀, x⟫_ℝ * ‖x‖ ^ 2 - ⟪e₀, y⟫_ℝ * ‖y‖ ^ 2 =
      ⟪e₀, x - y⟫_ℝ * ‖x‖ ^ 2 + ⟪e₀, y⟫_ℝ * ((‖x‖ - ‖y‖) * (‖x‖ + ‖y‖)) by
      rw [inner_sub_right]; ring]
  have hterm1 : |⟪e₀, x - y⟫_ℝ * ‖x‖ ^ 2| ≤ ‖x - y‖ := by
    rw [abs_mul, abs_of_nonneg (sq_nonneg ‖x‖)]
    have hcs : |⟪e₀, x - y⟫_ℝ| ≤ ‖x - y‖ := by
      simpa only [he₀, one_mul] using abs_real_inner_le_norm e₀ (x - y)
    have hx_sq : ‖x‖ ^ 2 ≤ 1 := by nlinarith [norm_nonneg x]
    nlinarith [abs_nonneg ⟪e₀, x - y⟫_ℝ, norm_nonneg (x - y)]
  have hterm2 : |⟪e₀, y⟫_ℝ * ((‖x‖ - ‖y‖) * (‖x‖ + ‖y‖))| ≤ 2 * ‖x - y‖ := by
    rw [abs_mul, abs_mul, abs_of_nonneg (add_nonneg (norm_nonneg x) (norm_nonneg y))]
    have hcs_y : |⟪e₀, y⟫_ℝ| ≤ 1 :=
      (by simpa only [he₀, one_mul] using abs_real_inner_le_norm e₀ y : |⟪e₀, y⟫_ℝ| ≤ ‖y‖).trans
        hy1
    have hdiff : |‖x‖ - ‖y‖| ≤ ‖x - y‖ := abs_norm_sub_norm_le x y
    have hprod1 : |‖x‖ - ‖y‖| * (‖x‖ + ‖y‖) ≤ 2 * ‖x - y‖ := by
      nlinarith [abs_nonneg (‖x‖ - ‖y‖), norm_nonneg x, norm_nonneg y]
    nlinarith [abs_nonneg ⟪e₀, y⟫_ℝ, abs_nonneg (‖x‖ - ‖y‖), norm_nonneg x, norm_nonneg y]
  have htri := abs_add_le (⟪e₀, x - y⟫_ℝ * ‖x‖ ^ 2) (⟪e₀, y⟫_ℝ * ((‖x‖ - ‖y‖) * (‖x‖ + ‖y‖)))
  push_cast; linarith

/-- At each `xSeq k = lp.single 2 (k + 1) 1`, the Mordukhovich subdifferential of
`weakGraphCounterexampleFun` equals `{lp.single 2 0 1}`. -/
theorem hilbertMordukhovichSubdiffReal_weakGraphCounterexampleFun_xSeq (k : ℕ) :
    hilbertMordukhovichSubdiffReal weakGraphCounterexampleFun (weakGraphCounterexampleXSeq k) =
      {lp.single 2 0 (1 : ℝ)} := by
  have hd := hasStrictFDerivAt_weakGraphCounterexampleFun (weakGraphCounterexampleXSeq k)
  have horth : ⟪lp.single (E := fun _ : ℕ ↦ ℝ) 2 0 (1 : ℝ),
      lp.single 2 (k + 1) (1 : ℝ)⟫_ℝ = 0 := by
    simp only [lp.inner_single_right, lp.coeFn_single,
      Pi.single_eq_of_ne (Nat.zero_ne_add_one k).symm, RCLike.inner_apply, conj_trivial, one_mul]
  have hgrad :
      ‖weakGraphCounterexampleXSeq k‖ ^ 2 • lp.single 2 0 (1 : ℝ) +
          (2 * ⟪lp.single 2 0 (1 : ℝ), weakGraphCounterexampleXSeq k⟫_ℝ) •
            weakGraphCounterexampleXSeq k =
        lp.single 2 0 (1 : ℝ) := by
    rw [weakGraphCounterexampleXSeq_apply, norm_single_two_one', horth]; simp
  rw [hgrad] at hd; exact hd.hilbertMordukhovichSubdiffReal_eq_singleton
/-- For every `k : ℕ`, `weakGraphCounterexampleWSeq k ∈ ∂^M weakGraphCounterexampleFun (xSeq k)`.
-/
theorem mem_hilbertMordukhovichSubdiffReal_weakGraphCounterexampleFun_xSeq (k : ℕ) :
    weakGraphCounterexampleWSeq k ∈
      hilbertMordukhovichSubdiffReal weakGraphCounterexampleFun
        (weakGraphCounterexampleXSeq k) := by
  rw [hilbertMordukhovichSubdiffReal_weakGraphCounterexampleFun_xSeq,
    weakGraphCounterexampleWSeq_apply]
  exact mem_singleton _
/-- `weakGraphCounterexampleXSeq` converges weakly to `0` in `ℓ²(ℕ, ℝ)`. -/
theorem tendsto_toWeakSpace_weakGraphCounterexampleXSeq :
    Tendsto (fun k ↦ toWeakSpace ℝ (lp (fun _ : ℕ ↦ ℝ) 2) (weakGraphCounterexampleXSeq k))
      atTop (𝓝 (toWeakSpace ℝ (lp (fun _ : ℕ ↦ ℝ) 2) 0)) :=
  tendsto_toWeakSpace_single_two.comp (tendsto_add_atTop_nat 1)
/-- `weakGraphCounterexampleWSeq` converges weakly to `lp.single 2 0 (1 : ℝ)` in `ℓ²(ℕ, ℝ)`. -/
theorem tendsto_toWeakSpace_weakGraphCounterexampleWSeq :
    Tendsto (fun k ↦ toWeakSpace ℝ (lp (fun _ : ℕ ↦ ℝ) 2) (weakGraphCounterexampleWSeq k))
      atTop (𝓝 (toWeakSpace ℝ (lp (fun _ : ℕ ↦ ℝ) 2) (lp.single 2 0 (1 : ℝ)))) :=
  tendsto_const_nhds
/-- At `0 : ℓ²(ℕ, ℝ)`, `hilbertMordukhovichSubdiffReal weakGraphCounterexampleFun 0 = {0}`. -/
theorem hilbertMordukhovichSubdiffReal_weakGraphCounterexampleFun_zero :
    hilbertMordukhovichSubdiffReal weakGraphCounterexampleFun 0 = {0} := by
  have hd := hasStrictFDerivAt_weakGraphCounterexampleFun 0
  simp only [norm_zero, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, zero_smul,
    inner_zero_right, mul_zero, add_zero] at hd
  exact hd.hilbertMordukhovichSubdiffReal_eq_singleton
/-- **Failure of weak-weak sequential closedness on `ℓ²(ℕ, ℝ)`**: the weak limit
`lp.single 2 0 (1 : ℝ)` of `weakGraphCounterexampleWSeq` does not belong to
`hilbertMordukhovichSubdiffReal weakGraphCounterexampleFun 0`. -/
theorem notMem_hilbertMordukhovichSubdiffReal_weakGraphCounterexampleFun_zero :
    lp.single 2 0 (1 : ℝ) ∉ hilbertMordukhovichSubdiffReal weakGraphCounterexampleFun 0 := by
  rw [hilbertMordukhovichSubdiffReal_weakGraphCounterexampleFun_zero, mem_singleton_iff]; intro h0
  have hnorm : ‖lp.single (E := fun _ : ℕ ↦ ℝ) 2 0 (1 : ℝ)‖ = 0 := by rw [h0, norm_zero]
  rw [norm_single_two_one'] at hnorm; exact one_ne_zero hnorm
/-- **Packaged `ℓ²(ℕ, ℝ)` counterexample refuting literal Theorem 2 (`x^k ⇀ x` weak convergence)**:
`weakGraphCounterexampleFun` is `3`-Lipschitz on the closed unit ball around `0`,
`weakGraphCounterexampleXSeq ⇀ 0`, `weakGraphCounterexampleWSeq k ∈ ∂^M f(xSeq k)`, and
`weakGraphCounterexampleWSeq ⇀ e_0`, yet `∂^M f(0) = {0}` and `e_0 ∉ ∂^M f(0)`. -/
theorem weakGraph_l2_counterexample :
    Metric.closedBall (0 : lp (fun _ : ℕ ↦ ℝ) 2) 1 ∈ 𝓝 (0 : lp (fun _ : ℕ ↦ ℝ) 2) ∧
      LipschitzOnWith 3 weakGraphCounterexampleFun
        (Metric.closedBall (0 : lp (fun _ : ℕ ↦ ℝ) 2) 1) ∧
      (∀ k, weakGraphCounterexampleWSeq k ∈
        hilbertMordukhovichSubdiffReal weakGraphCounterexampleFun
          (weakGraphCounterexampleXSeq k)) ∧
      Tendsto (fun k ↦ toWeakSpace ℝ (lp (fun _ : ℕ ↦ ℝ) 2) (weakGraphCounterexampleXSeq k))
        atTop (𝓝 (toWeakSpace ℝ (lp (fun _ : ℕ ↦ ℝ) 2) 0)) ∧
      Tendsto (fun k ↦ toWeakSpace ℝ (lp (fun _ : ℕ ↦ ℝ) 2) (weakGraphCounterexampleWSeq k))
        atTop (𝓝 (toWeakSpace ℝ (lp (fun _ : ℕ ↦ ℝ) 2) (lp.single 2 0 (1 : ℝ)))) ∧
      hilbertMordukhovichSubdiffReal weakGraphCounterexampleFun 0 = {0} ∧
      lp.single 2 0 (1 : ℝ) ∉ hilbertMordukhovichSubdiffReal weakGraphCounterexampleFun 0 :=
  ⟨Metric.closedBall_mem_nhds 0 zero_lt_one, lipschitzOnWith_weakGraphCounterexampleFun,
    mem_hilbertMordukhovichSubdiffReal_weakGraphCounterexampleFun_xSeq,
    tendsto_toWeakSpace_weakGraphCounterexampleXSeq,
    tendsto_toWeakSpace_weakGraphCounterexampleWSeq,
    hilbertMordukhovichSubdiffReal_weakGraphCounterexampleFun_zero,
    notMem_hilbertMordukhovichSubdiffReal_weakGraphCounterexampleFun_zero⟩

end WeakGraphCounterexampleL2

end Papers.arxiv_2403_09922
