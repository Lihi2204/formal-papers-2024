module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Nguyen Ngoc Hai, Le Dung Muu, Nguyen Van
   Quy, "A bilevel optimization based algorithm for solving a class of price equilibrium models",
   arXiv:2412.18114, https://arxiv.org/abs/2412.18114. Public domain dedication under CC0 1.0
   (https://creativecommons.org/publicdomain/zero/1.0/), provided without warranties (see
   https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications: formalized in
   Lean 4; no endorsement by the original authors is implied. See
   Papers/arxiv_2412_18114/README.md.
-/

public import Papers.arxiv_2412_18114.EquilibriumModel

import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Slope
import Mathlib.Analysis.Calculus.FDeriv.Comp
import Mathlib.Analysis.SpecialFunctions.Sqrt

/-!
# Bilevel Regularization Algorithm and Convergence Analysis

This module formalizes Section 4 of Nguyen Ngoc Hai, Le Dung Muu, and Nguyen Van Quy,
*A bilevel optimization based algorithm for solving a class of price equilibrium models*
(`arXiv:2412.18114`):

1. **Bilevel optimization problem `(BOP)`**: minimizing a strongly convex continuously
   differentiable objective `f` over `Fix(T)`, closedness and convexity of `Fix(T)` for any
   nonexpansive operator `T`, unique solvability (`existsUnique_isBOPSol`), and the first-order
   variational inequality optimality condition (`isBOPSol_inner_grad_nonneg`).
2. **Hybrid projected-gradient / Mann–Krasnosel'skii iteration**: step-size conditions
   `IsValidStepSequences lam alpha` and iterative sequence `bilevelIterates`.
3. **Main convergence theorem (`Theorem 4.1`)**:
   - **(i) Finite termination (`theorem_4_1_termination`)**: if `p k = q k = p (k + 1)`, then `p k`
     minimizes `f` over `P`, lies in `Fix(T)`, and is the unique solution of `(BOP)`.
   - **(ii) Infinite-sequence convergence (`theorem_4_1_convergence`)**:
     - Step 1 (`step1_iterates_bounded`): uniform norm boundedness of `{p k}`, `{∇f(p k)}`,
       `{q k}`, and `{T(p k)}`;
     - Step 2 (`step2_norm_sub_apply_tendsto_zero`, `step2_subseq_limit_mem_fixedPoints`):
       asymptotic regularity `‖p k - T(p k)‖ → 0` and membership of all cluster points in
       `Fix(T)`;
     - Step 3 (`theorem_4_1_convergence`): strong convergence `p k → p*` to the unique solution
       `p*` of `(BOP)`.
4. **Closed-form projections and termination characterization (`Remark 4.1`)**:
   `remark_4_1_termination_iff`, `remark_4_1_proj_nonnegOrthant`, and `remark_4_1_proj_box`.

## Main declarations

- `Papers.arxiv_2412_18114.IsBOPSol`,
  `Papers.arxiv_2412_18114.isClosed_fixedPoints_of_nonexpansive`,
  `Papers.arxiv_2412_18114.convex_fixedPoints_of_nonexpansive`,
  `Papers.arxiv_2412_18114.existsUnique_isBOPSol`,
  `Papers.arxiv_2412_18114.isBOPSol_inner_grad_nonneg`.
- `Papers.arxiv_2412_18114.IsValidStepSequences`,
  `Papers.arxiv_2412_18114.bilevelQuery`,
  `Papers.arxiv_2412_18114.bilevelIterates`,
  `Papers.arxiv_2412_18114.bilevelIterates_mem`.
- `Papers.arxiv_2412_18114.theorem_4_1_termination`,
  `Papers.arxiv_2412_18114.step1_iterates_bounded`,
  `Papers.arxiv_2412_18114.step2_norm_sub_apply_tendsto_zero`,
  `Papers.arxiv_2412_18114.step2_subseq_limit_mem_fixedPoints`,
  `Papers.arxiv_2412_18114.theorem_4_1_convergence`.
- `Papers.arxiv_2412_18114.remark_4_1_termination_iff`,
  `Papers.arxiv_2412_18114.remark_4_1_proj_nonnegOrthant`,
  `Papers.arxiv_2412_18114.remark_4_1_proj_box`.

## Source correspondence

- `main.tex` (Section 4, lines 221–397):
  - `(BOP)` (lines 222–223): `IsBOPSol`, `isClosed_fixedPoints_of_nonexpansive`,
    `convex_fixedPoints_of_nonexpansive`, `existsUnique_isBOPSol`, `isBOPSol_inner_grad_nonneg`.
  - Algorithm (lines 232–251): `IsValidStepSequences`, `bilevelQuery`, `bilevelIterates`.
  - Theorem 4.1 (lines 252–375): `theorem_4_1_termination`, `step1_iterates_bounded`,
    `step2_norm_sub_apply_tendsto_zero`, `step2_subseq_limit_mem_fixedPoints`,
    `theorem_4_1_convergence`.
  - `\label{rm51}` (Remark 4.1, lines 376–397): `remark_4_1_termination_iff`,
    `remark_4_1_proj_nonnegOrthant`, `remark_4_1_proj_box`.

## Formalization Notes

None.
-/

@[expose] public section

open Filter Set Topology
open scoped InnerProductSpace NNReal BigOperators

namespace Papers.arxiv_2412_18114

section BilevelProblem

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- Solution predicate for the bilevel optimization problem `(BOP)`:
`p* ∈ Fix(T)` and `f(p*) ≤ f(p)` for all `p ∈ Fix(T)` (`main.tex:222`). -/
def IsBOPSol (T : E → E) (f : E → ℝ) (pStar : E) : Prop :=
  pStar ∈ Function.fixedPoints T ∧ ∀ p ∈ Function.fixedPoints T, f pStar ≤ f p

omit [NormedAddCommGroup E] [InnerProductSpace ℝ E] in
/-- Definitional unfolding of `IsBOPSol`. -/
lemma isBOPSol_def (T : E → E) (f : E → ℝ) (pStar : E) :
    IsBOPSol T f pStar =
      (pStar ∈ Function.fixedPoints T ∧ ∀ p ∈ Function.fixedPoints T, f pStar ≤ f p) :=
  rfl

omit [NormedAddCommGroup E] [InnerProductSpace ℝ E] in
/-- Logical equivalence unfolding `IsBOPSol`. -/
@[simp]
lemma isBOPSol_iff {T : E → E} {f : E → ℝ} {pStar : E} :
    IsBOPSol T f pStar ↔
      pStar ∈ Function.fixedPoints T ∧ ∀ p ∈ Function.fixedPoints T, f pStar ≤ f p :=
  Iff.rfl

omit [InnerProductSpace ℝ E] in
/-- The fixed-point set of any nonexpansive map `T : E → E` is closed. -/
theorem isClosed_fixedPoints_of_nonexpansive {T : E → E} (hT : LipschitzWith 1 T) :
    IsClosed (Function.fixedPoints T) :=
  isClosed_eq hT.continuous continuous_id

private lemma affine_norm_sq_identity (w x y : E) {a b : ℝ} (hab : a + b = 1) :
    a * ‖w - x‖ ^ 2 + b * ‖w - y‖ ^ 2 =
      ‖w - (a • x + b • y)‖ ^ 2 + a * b * ‖x - y‖ ^ 2 := by
  have h1 : w - x = (w - (a • x + b • y)) + b • (y - x) := by
    have hax : x = (a + b) • x := by rw [hab, one_smul]
    calc w - x = w - (a • x + b • x) := by rw [← add_smul, ← hax]
      _ = (w - (a • x + b • y)) + b • (y - x) := by rw [smul_sub]; abel
  have h2 : w - y = (w - (a • x + b • y)) - a • (y - x) := by
    have hay : y = (a + b) • y := by rw [hab, one_smul]
    calc w - y = w - (a • y + b • y) := by rw [← add_smul, ← hay]
      _ = (w - (a • x + b • y)) - a • (y - x) := by rw [smul_sub]; abel
  set u : E := w - (a • x + b • y)
  set v : E := y - x
  have hn1 : ‖w - x‖ ^ 2 = ‖u‖ ^ 2 + 2 * b * inner ℝ u v + b ^ 2 * ‖v‖ ^ 2 := by
    rw [h1, norm_add_sq_real, real_inner_smul_right, norm_smul, Real.norm_eq_abs, mul_pow, sq_abs]
    ring
  have hn2 : ‖w - y‖ ^ 2 = ‖u‖ ^ 2 - 2 * a * inner ℝ u v + a ^ 2 * ‖v‖ ^ 2 := by
    rw [h2, norm_sub_sq_real, real_inner_smul_right, norm_smul, Real.norm_eq_abs, mul_pow, sq_abs]
    ring
  have hxy : ‖x - y‖ ^ 2 = ‖v‖ ^ 2 := by
    dsimp [v]; rw [norm_sub_rev]
  rw [hn1, hn2, hxy]
  have hab2 : a * b ^ 2 + b * a ^ 2 = a * b := by
    calc a * b ^ 2 + b * a ^ 2 = a * b * (a + b) := by ring
      _ = a * b := by rw [hab, mul_one]
  calc a * (‖u‖ ^ 2 + 2 * b * inner ℝ u v + b ^ 2 * ‖v‖ ^ 2) +
        b * (‖u‖ ^ 2 - 2 * a * inner ℝ u v + a ^ 2 * ‖v‖ ^ 2)
      = (a + b) * ‖u‖ ^ 2 + (a * b ^ 2 + b * a ^ 2) * ‖v‖ ^ 2 := by ring
    _ = ‖u‖ ^ 2 + a * b * ‖v‖ ^ 2 := by rw [hab, one_mul, hab2]

/-- The fixed-point set of any nonexpansive map `T : E → E` on a real inner product space is
convex (`main.tex:223`). -/
theorem convex_fixedPoints_of_nonexpansive {T : E → E} (hT : LipschitzWith 1 T) :
    Convex ℝ (Function.fixedPoints T) := by
  intro x hx y hy a b ha hb hab
  rw [Function.mem_fixedPoints_iff] at hx hy ⊢
  set z : E := a • x + b • y
  have hTz_x : ‖T z - x‖ ^ 2 ≤ ‖z - x‖ ^ 2 := by
    have h := hT.dist_le_mul z x
    simp only [NNReal.coe_one, one_mul, dist_eq_norm, hx] at h
    nlinarith [norm_nonneg (T z - x)]
  have hTz_y : ‖T z - y‖ ^ 2 ≤ ‖z - y‖ ^ 2 := by
    have h := hT.dist_le_mul z y
    simp only [NNReal.coe_one, one_mul, dist_eq_norm, hy] at h
    nlinarith [norm_nonneg (T z - y)]
  have hid1 := affine_norm_sq_identity (T z) x y hab
  have hid2 := affine_norm_sq_identity z x y hab
  rw [sub_self, norm_zero, zero_pow two_ne_zero, zero_add] at hid2
  have hsq : ‖T z - z‖ ^ 2 ≤ 0 := by
    nlinarith [mul_le_mul_of_nonneg_left hTz_x ha, mul_le_mul_of_nonneg_left hTz_y hb]
  exact sub_eq_zero.mp (norm_le_zero_iff.mp (by nlinarith [norm_nonneg (T z - z)]))

/-- Existence and uniqueness of the solution to `(BOP)` on a finite-dimensional real inner product
space whenever `Fix(T)` is nonempty, `T` is nonexpansive, and `f` is `β`-strongly convex (`β > 0`)
and continuous (`main.tex:223`). -/
theorem existsUnique_isBOPSol [FiniteDimensional ℝ E] {T : E → E}
    (hne : (Function.fixedPoints T).Nonempty) (hT : LipschitzWith 1 T)
    {f : E → ℝ} {β : ℝ} (hβ : 0 < β) (hf_sc : StrongConvexOn Set.univ β f)
    (hf_cont : Continuous f) :
    ∃! pStar : E, IsBOPSol T f pStar := by
  have hsc : StrongConvexOn (Function.fixedPoints T) β f :=
    ⟨convex_fixedPoints_of_nonexpansive hT,
      fun x _ y _ a b ha hb hab ↦ hf_sc.2 (Set.mem_univ x) (Set.mem_univ y) ha hb hab⟩
  exact existsUnique_argmin_of_strongConvexOn hne (isClosed_fixedPoints_of_nonexpansive hT)
    (convex_fixedPoints_of_nonexpansive hT) hβ hsc hf_cont.continuousOn

private lemma tendsto_slope_ray_of_hasGradientAt [CompleteSpace E]
    {f : E → ℝ} {x gx : E} (hg : HasGradientAt f gx x) (y : E) :
    Tendsto (slope (fun t : ℝ ↦ f (x + t • (y - x))) 0)
      (𝓝[>] (0 : ℝ)) (𝓝 (inner ℝ gx (y - x))) := by
  have hfd := hasGradientAt_iff_hasFDerivAt.mp hg
  have hpath : HasDerivAt (fun t : ℝ ↦ x + t • (y - x)) (y - x) 0 := by
    simpa using ((hasDerivAt_id (0 : ℝ)).smul_const (y - x)).const_add x
  have hfd0 : HasFDerivAt f (InnerProductSpace.toDual ℝ E gx) (x + (0 : ℝ) • (y - x)) := by
    simpa using hfd
  have hd := (hfd0.comp 0 hpath.hasFDerivAt).hasDerivAt
  simp only [Function.comp_def, ContinuousLinearMap.coe_comp,
    ContinuousLinearMap.toSpanSingleton_apply, one_smul,
    InnerProductSpace.toDual_apply_apply] at hd
  exact (hasDerivAt_iff_tendsto_slope.mp hd).mono_left
    (nhdsWithin_mono _ fun t ht ↦ ne_of_gt (Set.mem_Ioi.mp ht))

private lemma inner_grad_nonneg_of_convex_argmin [CompleteSpace E] {C : Set E}
    {f : E → ℝ} {gx x : E} (hC : Convex ℝ C) (hx : x ∈ C)
    (hg : HasGradientAt f gx x) (hmin : ∀ z ∈ C, f x ≤ f z) {y : E} (hy : y ∈ C) :
    0 ≤ inner ℝ gx (y - x) := by
  have hnonneg : ∀ᶠ t : ℝ in 𝓝[>] (0 : ℝ),
      0 ≤ slope (fun s : ℝ ↦ f (x + s • (y - x))) 0 t := by
    filter_upwards [self_mem_nhdsWithin, nhdsWithin_le_nhds (Iio_mem_nhds zero_lt_one)]
      with t ht0 ht1
    have htpos : 0 < t := Set.mem_Ioi.mp ht0
    have htlt1 : t < 1 := Set.mem_Iio.mp ht1
    have hcomb : (1 - t) • x + t • y = x + t • (y - x) := by
      rw [sub_smul, one_smul, smul_sub]; abel
    have hmem : x + t • (y - x) ∈ C := by
      rw [← hcomb]; exact hC hx hy (sub_nonneg.mpr htlt1.le) htpos.le (sub_add_cancel 1 t)
    rw [slope_def_field, sub_zero, zero_smul, add_zero]
    exact div_nonneg (sub_nonneg.mpr (hmin _ hmem)) htpos.le
  exact ge_of_tendsto (tendsto_slope_ray_of_hasGradientAt hg y) hnonneg

private lemma convexOn_tangent_at_le [CompleteSpace E] {C : Set E}
    {f : E → ℝ} {gx : E} (hf : ConvexOn ℝ C f) {x : E} (hx : x ∈ C)
    (hg : HasGradientAt f gx x) {y : E} (hy : y ∈ C) :
    f x + inner ℝ gx (y - x) ≤ f y := by
  have hle : ∀ᶠ t : ℝ in 𝓝[>] (0 : ℝ),
      slope (fun s : ℝ ↦ f (x + s • (y - x))) 0 t ≤ f y - f x := by
    filter_upwards [self_mem_nhdsWithin, nhdsWithin_le_nhds (Iio_mem_nhds zero_lt_one)]
      with t ht0 ht1
    have htpos : 0 < t := Set.mem_Ioi.mp ht0
    have htlt1 : t < 1 := Set.mem_Iio.mp ht1
    have hcomb : (1 - t) • x + t • y = x + t • (y - x) := by
      rw [sub_smul, one_smul, smul_sub]; abel
    have hc := hf.2 hx hy (sub_nonneg.mpr htlt1.le) htpos.le (sub_add_cancel 1 t)
    rw [hcomb, smul_eq_mul, smul_eq_mul] at hc
    rw [slope_def_field, sub_zero, zero_smul, add_zero, div_le_iff₀ htpos]
    linarith
  have hlim_le := le_of_tendsto (tendsto_slope_ray_of_hasGradientAt hg y) hle
  linarith

/-- First-order variational inequality optimality condition for `(BOP)` (`main.tex:367`): if `p*`
solves `(BOP)`, `Fix(T)` is convex, `f` is convex on `Set.univ`, and `HasGradientAt f g* p*`,
then `0 ≤ ⟪g*, p - p*⟫_ℝ` for every `p ∈ Fix(T)`. -/
theorem isBOPSol_inner_grad_nonneg [CompleteSpace E] {T : E → E} {f : E → ℝ} {pStar gStar : E}
    (hbop : IsBOPSol T f pStar) (hFix_conv : Convex ℝ (Function.fixedPoints T))
    (hg : HasGradientAt f gStar pStar) {p : E} (hp : p ∈ Function.fixedPoints T) :
    0 ≤ inner ℝ gStar (p - pStar) :=
  inner_grad_nonneg_of_convex_argmin hFix_conv hbop.1 hg hbop.2 hp

end BilevelProblem

section AlgorithmAndTheorem41

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]

/-- Step-size initialization assumptions for the bilevel regularization algorithm
(`main.tex:234–240`): `0 < λ k < 1`, `λ k → 0`, `0 < α k`, `α k → 0`, `∑ λ k * α k = +∞`,
`∑ |λ (k + 1) - λ k| < +∞`, and `∑ |α (k + 1) - α k| < +∞`. -/
structure IsValidStepSequences (lam alpha : ℕ → ℝ) : Prop where
  lam_pos : ∀ k, 0 < lam k
  lam_lt_one : ∀ k, lam k < 1
  lam_tendsto : Tendsto lam atTop (𝓝 0)
  alpha_pos : ∀ k, 0 < alpha k
  alpha_tendsto : Tendsto alpha atTop (𝓝 0)
  not_summable_mul : ¬ Summable (fun k ↦ lam k * alpha k)
  summable_lam_diff : Summable (fun k ↦ |lam (k + 1) - lam k|)
  summable_alpha_diff : Summable (fun k ↦ |alpha (k + 1) - alpha k|)

/-- Auxiliary projected gradient step `q^k = P_P(p^k - α_k ∇f(p^k))` (`main.tex:244–245`). -/
noncomputable def bilevelQuery (P : Set E) (hPne : P.Nonempty) (hPcomp : IsComplete P)
    (hPconv : Convex ℝ P) (gradF : E → E) (alpha : ℝ) (pk : E) : E :=
  GameTheory.hilbertProjection P hPne hPcomp hPconv (pk - alpha • gradF pk)

/-- Iterative sequence `{p^k}` generated by the bilevel regularization algorithm
(`main.tex:241–249`): `p^0 = p0` and `p^{k+1} = λ_k q^k + (1 - λ_k) T(p^k)`. -/
noncomputable def bilevelIterates (P : Set E) (hPne : P.Nonempty) (hPcomp : IsComplete P)
    (hPconv : Convex ℝ P) (T gradF : E → E) (lam alpha : ℕ → ℝ) (p0 : E) : ℕ → E
  | 0 => p0
  | k + 1 =>
    let pk := bilevelIterates P hPne hPcomp hPconv T gradF lam alpha p0 k
    lam k • bilevelQuery P hPne hPcomp hPconv gradF (alpha k) pk + (1 - lam k) • T pk

omit [FiniteDimensional ℝ E] in
/-- Unfolding of `bilevelIterates` at step `k + 1`. -/
lemma bilevelIterates_succ (P : Set E) (hPne : P.Nonempty) (hPcomp : IsComplete P)
    (hPconv : Convex ℝ P) (T gradF : E → E) (lam alpha : ℕ → ℝ) (p0 : E) (k : ℕ) :
    bilevelIterates P hPne hPcomp hPconv T gradF lam alpha p0 (k + 1) =
      lam k • bilevelQuery P hPne hPcomp hPconv gradF (alpha k)
        (bilevelIterates P hPne hPcomp hPconv T gradF lam alpha p0 k) +
      (1 - lam k) • T (bilevelIterates P hPne hPcomp hPconv T gradF lam alpha p0 k) :=
  rfl

omit [FiniteDimensional ℝ E] in
/-- Every iterate `p^k` remains in `P` whenever `p^0 ∈ P`, `T` maps `P` into `P`, and
`0 ≤ λ_k ≤ 1`. -/
theorem bilevelIterates_mem (P : Set E) (hPne : P.Nonempty) (hPcomp : IsComplete P)
    (hPconv : Convex ℝ P) {T gradF : E → E} {lam alpha : ℕ → ℝ} {p0 : E}
    (hp0 : p0 ∈ P) (hT_maps : Set.MapsTo T P P)
    (hlam0 : ∀ k, 0 ≤ lam k) (hlam1 : ∀ k, lam k ≤ 1) (k : ℕ) :
    bilevelIterates P hPne hPcomp hPconv T gradF lam alpha p0 k ∈ P := by
  induction k with
  | zero => exact hp0
  | succ k ih =>
    rw [bilevelIterates_succ]
    exact hPconv (GameTheory.hilbertProjection_mem P hPne hPcomp hPconv _) (hT_maps ih)
      (hlam0 k) (sub_nonneg.mpr (hlam1 k)) (add_sub_cancel _ _)

/-- **Theorem 4.1 (i)** (`main.tex:252, 258–260`): if the algorithm terminates at iteration `k`
(`p^k = q^k = p^{k+1}`) with `0 < α_k`, `λ_k ≠ 1`, `p^k ∈ P`, `Fix(T) ⊆ P`, and `f` convex on `P`
with gradient `gradF (p^k)` at `p^k`, then `p^k` minimizes `f` over `P`, lies in `Fix(T)`, and
solves `(BOP)`. -/
theorem theorem_4_1_termination (P : Set E) (hPne : P.Nonempty) (hPcomp : IsComplete P)
    (hPconv : Convex ℝ P) {T gradF : E → E} {f : E → ℝ} {lam alpha : ℕ → ℝ} {p0 : E} {k : ℕ}
    (hpkP : bilevelIterates P hPne hPcomp hPconv T gradF lam alpha p0 k ∈ P)
    (hterm_q : bilevelIterates P hPne hPcomp hPconv T gradF lam alpha p0 k =
      bilevelQuery P hPne hPcomp hPconv gradF (alpha k)
        (bilevelIterates P hPne hPcomp hPconv T gradF lam alpha p0 k))
    (hterm_next : bilevelIterates P hPne hPcomp hPconv T gradF lam alpha p0 k =
      bilevelIterates P hPne hPcomp hPconv T gradF lam alpha p0 (k + 1))
    (halpha : 0 < alpha k) (hlam : lam k ≠ 1)
    (hf_conv : ConvexOn ℝ P f)
    (hgrad : HasGradientAt f (gradF (bilevelIterates P hPne hPcomp hPconv T gradF lam alpha p0 k))
      (bilevelIterates P hPne hPcomp hPconv T gradF lam alpha p0 k))
    (hFix_sub : Function.fixedPoints T ⊆ P) :
    (∀ y ∈ P, f (bilevelIterates P hPne hPcomp hPconv T gradF lam alpha p0 k) ≤ f y) ∧
    bilevelIterates P hPne hPcomp hPconv T gradF lam alpha p0 k ∈ Function.fixedPoints T ∧
    IsBOPSol T f (bilevelIterates P hPne hPcomp hPconv T gradF lam alpha p0 k) := by
  set pk := bilevelIterates P hPne hPcomp hPconv T gradF lam alpha p0 k
  have hminP : ∀ y ∈ P, f pk ≤ f y := by
    intro y hy
    have hinner := (GameTheory.eq_hilbertProjection_iff hPne hPcomp hPconv).mp hterm_q
    have hle0 := hinner.2 y hy
    rw [sub_sub_cancel_left, inner_neg_left, real_inner_smul_left, neg_nonpos] at hle0
    have hgrad_nn : 0 ≤ inner ℝ (gradF pk) (y - pk) :=
      (mul_nonneg_iff_of_pos_left halpha).mp hle0
    have htan := convexOn_tangent_at_le hf_conv hpkP hgrad hy
    linarith
  have hfix : pk ∈ Function.fixedPoints T := by
    rw [Function.mem_fixedPoints_iff]
    have hstep := hterm_next
    rw [bilevelIterates_succ] at hstep
    change pk = lam k • bilevelQuery P hPne hPcomp hPconv gradF (alpha k) pk +
      (1 - lam k) • T pk at hstep
    rw [← hterm_q] at hstep
    have h1ml : 1 - lam k ≠ 0 := sub_ne_zero.mpr hlam.symm
    have hdiff : (1 - lam k) • (pk - T pk) = 0 := by
      rw [smul_sub, sub_smul, one_smul]
      have hsub : pk - lam k • pk = (1 - lam k) • T pk := (eq_sub_of_add_eq' hstep.symm).symm
      exact sub_eq_zero.mpr hsub
    exact (sub_eq_zero.mp ((smul_eq_zero.mp hdiff).resolve_left h1ml)).symm
  exact ⟨hminP, hfix, hfix, fun y hy ↦ hminP y (hFix_sub hy)⟩

/-- Contraction parameter `γ(β, L, α) = 1 - √(1 - 2βα + L²α²)` (`main.tex:284`). -/
noncomputable def gammaParam (β L a : ℝ) : ℝ :=
  1 - Real.sqrt (1 - 2 * β * a + L ^ 2 * a ^ 2)

private lemma gammaParam_bounds {β L a : ℝ} (hβ : 0 < β) (hL : 0 < L)
    (ha0 : 0 < a) (ha1 : a ≤ 1 / (2 * β)) (ha2 : a ≤ β / (2 * L ^ 2)) :
    0 < 1 - 2 * β * a + L ^ 2 * a ^ 2 ∧
    1 - 2 * β * a + L ^ 2 * a ^ 2 < 1 ∧
    (3 / 4) * β * a ≤ gammaParam β L a ∧
    gammaParam β L a < 1 ∧
    (1 - gammaParam β L a) ^ 2 = 1 - 2 * β * a + L ^ 2 * a ^ 2 := by
  have h1 : 2 * β * a ≤ 1 := by
    rw [le_div_iff₀ (by positivity)] at ha1
    linarith
  have h2 : L ^ 2 * a ≤ β / 2 := by
    rw [le_div_iff₀ (by positivity)] at ha2
    linarith
  have h3 : L ^ 2 * a ^ 2 ≤ (β / 2) * a := by
    nlinarith
  have hrad_pos : 0 < 1 - 2 * β * a + L ^ 2 * a ^ 2 := by
    have : 0 < L ^ 2 * a ^ 2 := by positivity
    linarith
  have hrad_lt1 : 1 - 2 * β * a + L ^ 2 * a ^ 2 < 1 := by
    have : 0 < β * a := mul_pos hβ ha0
    linarith
  have hsqrt_pos : 0 < Real.sqrt (1 - 2 * β * a + L ^ 2 * a ^ 2) :=
    Real.sqrt_pos.mpr hrad_pos
  have hsqrt_le : Real.sqrt (1 - 2 * β * a + L ^ 2 * a ^ 2) ≤ 1 - (3 / 4) * β * a := by
    apply Real.sqrt_le_iff.mpr
    refine ⟨by nlinarith, ?_⟩
    have hsq : (1 - (3 / 4) * β * a) ^ 2 =
        1 - (3 / 2) * β * a + (9 / 16) * (β * a) ^ 2 := by ring
    nlinarith [sq_nonneg (β * a)]
  have hg_ge : (3 / 4) * β * a ≤ gammaParam β L a := by
    dsimp [gammaParam]; linarith
  have hg_lt1 : gammaParam β L a < 1 := by
    dsimp [gammaParam]; linarith
  have hsq_eq : (1 - gammaParam β L a) ^ 2 = 1 - 2 * β * a + L ^ 2 * a ^ 2 := by
    have heq : 1 - gammaParam β L a = Real.sqrt (1 - 2 * β * a + L ^ 2 * a ^ 2) := by
      dsimp [gammaParam]; ring
    rw [heq, Real.sq_sqrt hrad_pos.le]
  exact ⟨hrad_pos, hrad_lt1, hg_ge, hg_lt1, hsq_eq⟩

private lemma tendsto_div_gammaParam {β L : ℝ} (hβ : 0 < β) (hL : 0 < L)
    {alpha : ℕ → ℝ} (ha_pos : ∀ k, 0 < alpha k) (ha_lim : Tendsto alpha atTop (𝓝 0)) :
    Tendsto (fun k ↦ alpha k / gammaParam β L (alpha k)) atTop (𝓝 (1 / β)) := by
  have hev : ∀ᶠ k in atTop,
      alpha k / gammaParam β L (alpha k) =
        (1 + Real.sqrt (1 - 2 * β * alpha k + L ^ 2 * alpha k ^ 2)) /
          (2 * β - L ^ 2 * alpha k) := by
    have hlt1 : ∀ᶠ k in atTop, alpha k < 1 / (2 * β) :=
      (tendsto_order.mp ha_lim).2 (1 / (2 * β)) (by positivity)
    have hlt2 : ∀ᶠ k in atTop, alpha k < β / (2 * L ^ 2) :=
      (tendsto_order.mp ha_lim).2 (β / (2 * L ^ 2)) (by positivity)
    filter_upwards [hlt1, hlt2] with k hk1 hk2
    have hb := gammaParam_bounds hβ hL (ha_pos k) hk1.le hk2.le
    set r := 1 - 2 * β * alpha k + L ^ 2 * alpha k ^ 2
    have hγ_pos : 0 < gammaParam β L (alpha k) :=
      lt_of_lt_of_le (mul_pos (mul_pos (by norm_num) hβ) (ha_pos k)) hb.2.2.1
    have hden_pos : 0 < 2 * β - L ^ 2 * alpha k := by
      rw [lt_div_iff₀ (by positivity)] at hk2
      linarith
    have hconj : gammaParam β L (alpha k) * (1 + Real.sqrt r) =
        alpha k * (2 * β - L ^ 2 * alpha k) := by
      dsimp [gammaParam]
      have hsq : Real.sqrt r ^ 2 = r := Real.sq_sqrt hb.1.le
      calc (1 - Real.sqrt r) * (1 + Real.sqrt r) = 1 - Real.sqrt r ^ 2 := by ring
        _ = 1 - r := by rw [hsq]
        _ = alpha k * (2 * β - L ^ 2 * alpha k) := by dsimp [r]; ring
    rw [div_eq_div_iff hγ_pos.ne' hden_pos.ne']
    linarith
  have hrad_lim : Tendsto (fun k ↦ 1 - 2 * β * alpha k + L ^ 2 * alpha k ^ 2) atTop (𝓝 1) := by
    have hcont : Continuous (fun x : ℝ ↦ 1 - 2 * β * x + L ^ 2 * x ^ 2) := by fun_prop
    have h1 := (hcont.continuousAt.tendsto).comp ha_lim
    simpa [Function.comp_def] using h1
  have hnum_lim : Tendsto (fun k ↦ 1 + Real.sqrt (1 - 2 * β * alpha k + L ^ 2 * alpha k ^ 2))
      atTop (𝓝 2) := by
    have h1 : Tendsto (fun k ↦ Real.sqrt (1 - 2 * β * alpha k + L ^ 2 * alpha k ^ 2))
        atTop (𝓝 (Real.sqrt 1)) :=
      (Real.continuous_sqrt.continuousAt.tendsto).comp hrad_lim
    rw [Real.sqrt_one] at h1
    have h2 : Tendsto (fun k ↦ (1 : ℝ) + Real.sqrt (1 - 2 * β * alpha k + L ^ 2 * alpha k ^ 2))
        atTop (𝓝 ((1 : ℝ) + 1)) := tendsto_const_nhds.add h1
    norm_num at h2
    exact h2
  have hden_lim : Tendsto (fun k ↦ 2 * β - L ^ 2 * alpha k) atTop (𝓝 (2 * β)) := by
    have hcont : Continuous (fun x : ℝ ↦ 2 * β - L ^ 2 * x) := by fun_prop
    have h1 := (hcont.continuousAt.tendsto).comp ha_lim
    simpa [Function.comp_def] using h1
  have hquot : Tendsto (fun k ↦ (1 + Real.sqrt (1 - 2 * β * alpha k + L ^ 2 * alpha k ^ 2)) /
      (2 * β - L ^ 2 * alpha k)) atTop (𝓝 (2 / (2 * β))) :=
    hnum_lim.div hden_lim (by positivity)
  have h2b : (2 : ℝ) / (2 * β) = 1 / β := by field_simp
  rw [h2b] at hquot
  exact hquot.congr' (hev.mono fun _ h ↦ h.symm)

private lemma exists_k0_gammaParam_bounds {β L : ℝ} (hβ : 0 < β) (hL : 0 < L)
    {alpha : ℕ → ℝ} (ha_pos : ∀ k, 0 < alpha k) (ha_lim : Tendsto alpha atTop (𝓝 0)) :
    ∃ k₀ : ℕ, ∀ k ≥ k₀,
      0 < 1 - 2 * β * alpha k + L ^ 2 * alpha k ^ 2 ∧
      1 - 2 * β * alpha k + L ^ 2 * alpha k ^ 2 < 1 ∧
      (3 / 4) * β * alpha k ≤ gammaParam β L (alpha k) ∧
      gammaParam β L (alpha k) < 1 ∧
      (1 - gammaParam β L (alpha k)) ^ 2 = 1 - 2 * β * alpha k + L ^ 2 * alpha k ^ 2 := by
  have hlt1 : ∀ᶠ k in atTop, alpha k < 1 / (2 * β) :=
    (tendsto_order.mp ha_lim).2 (1 / (2 * β)) (by positivity)
  have hlt2 : ∀ᶠ k in atTop, alpha k < β / (2 * L ^ 2) :=
    (tendsto_order.mp ha_lim).2 (β / (2 * L ^ 2)) (by positivity)
  rw [Filter.eventually_atTop] at hlt1 hlt2
  obtain ⟨K₁, hK₁⟩ := hlt1
  obtain ⟨K₂, hK₂⟩ := hlt2
  exact ⟨max K₁ K₂, fun k hk ↦ gammaParam_bounds hβ hL (ha_pos k)
    (hK₁ k ((le_max_left K₁ K₂).trans hk)).le
    (hK₂ k ((le_max_right K₁ K₂).trans hk)).le⟩

private lemma not_summable_lam_mul_gammaParam {β L : ℝ} (hβ : 0 < β)
    {lam alpha : ℕ → ℝ} (hsteps : IsValidStepSequences lam alpha) {k₀ : ℕ}
    (hγ_ge : ∀ m : ℕ, (3 / 4) * β * alpha (m + k₀) ≤ gammaParam β L (alpha (m + k₀))) :
    ¬ Summable (fun m ↦ lam (m + k₀) * gammaParam β L (alpha (m + k₀))) := by
  intro hsum
  have hcomp : Summable (fun m ↦ ((3 / 4) * β) * (lam (m + k₀) * alpha (m + k₀))) := by
    refine Summable.of_nonneg_of_le (fun m ↦ mul_nonneg (mul_nonneg (by norm_num) hβ.le)
      (mul_nonneg (hsteps.lam_pos (m + k₀)).le (hsteps.alpha_pos (m + k₀)).le))
      (fun m ↦ ?_) hsum
    have hln := (hsteps.lam_pos (m + k₀)).le
    calc ((3 / 4) * β) * (lam (m + k₀) * alpha (m + k₀))
        = lam (m + k₀) * ((3 / 4) * β * alpha (m + k₀)) := by ring
      _ ≤ lam (m + k₀) * gammaParam β L (alpha (m + k₀)) :=
          mul_le_mul_of_nonneg_left (hγ_ge m) hln
  have hmul_sum := hcomp.mul_left (((3 / 4) * β)⁻¹)
  have heq : (fun m ↦ ((3 / 4) * β)⁻¹ * (((3 / 4) * β) * (lam (m + k₀) * alpha (m + k₀)))) =
      fun m ↦ lam (m + k₀) * alpha (m + k₀) := by
    ext m; field_simp
  rw [heq] at hmul_sum
  exact hsteps.not_summable_mul ((summable_nat_add_iff k₀).mp hmul_sum)

/-- **Step 1 of Theorem 4.1 (ii)** (`main.tex:264–310`): the sequence of iterates `{p^k}`
generated by the bilevel regularization algorithm is uniformly norm-bounded. -/
theorem step1_iterates_bounded (P : Set E) (hPne : P.Nonempty) (hPcomp : IsComplete P)
    (hPconv : Convex ℝ P) {T gradF : E → E} {f : E → ℝ} {β L : ℝ} {lam alpha : ℕ → ℝ} {p0 : E}
    (hβ : 0 < β) (hL : 0 < L)
    (hT_lip : LipschitzWith 1 T)
    (hf_sc : StrongConvexOn Set.univ β f)
    (hgrad : ∀ x : E, HasGradientAt f (gradF x) x)
    (hgrad_lip : ∀ x y : E, ‖gradF x - gradF y‖ ≤ L * ‖x - y‖)
    (hsteps : IsValidStepSequences lam alpha)
    {pStar : E} (hbop : IsBOPSol T f pStar) (hpStarP : pStar ∈ P) :
    ∃ R : ℝ, 0 < R ∧
      ∀ k : ℕ, ‖bilevelIterates P hPne hPcomp hPconv T gradF lam alpha p0 k‖ ≤ R := by
  set p := bilevelIterates P hPne hPcomp hPconv T gradF lam alpha p0
  set q := fun k ↦ bilevelQuery P hPne hPcomp hPconv gradF (alpha k) (p k)
  set gStar := gradF pStar
  obtain ⟨k₀, hk₀⟩ := exists_k0_gammaParam_bounds hβ hL hsteps.alpha_pos hsteps.alpha_tendsto
  have hb_ge : ∀ k ≥ k₀,
      (3 / 4) * β * alpha k ≤ gammaParam β L (alpha k) ∧
      gammaParam β L (alpha k) < 1 ∧
      (1 - gammaParam β L (alpha k)) ^ 2 = 1 - 2 * β * alpha k + L ^ 2 * alpha k ^ 2 :=
    fun k hk ↦ ⟨(hk₀ k hk).2.2.1, (hk₀ k hk).2.2.2.1, (hk₀ k hk).2.2.2.2⟩
  set B₀ : ℝ := max ‖p k₀ - pStar‖ (2 * ‖gStar‖ / β)
  have hB₀_nn : 0 ≤ B₀ := le_max_of_le_left (norm_nonneg _)
  have hind : ∀ k ≥ k₀, ‖p k - pStar‖ ≤ B₀ := by
    intro k hk
    induction k, hk using Nat.le_induction with
    | base => exact le_max_left _ _
    | succ m hm ih =>
      obtain ⟨hγ_low, hγ_lt1, hγ_sq⟩ := hb_ge m hm
      set γm := gammaParam β L (alpha m)
      have hγm_pos : 0 < γm :=
        lt_of_lt_of_le (mul_pos (mul_pos (by norm_num) hβ) (hsteps.alpha_pos m)) hγ_low
      have h1mγ_nn : 0 ≤ 1 - γm := sub_nonneg.mpr hγ_lt1.le
      have hlm0 : 0 ≤ lam m := (hsteps.lam_pos m).le
      have hlm1 : lam m ≤ 1 := (hsteps.lam_lt_one m).le
      have hstep_eq : p (m + 1) - pStar =
          lam m • (q m - pStar) + (1 - lam m) • (T (p m) - T pStar) := by
        have hpStar_fix : T pStar = pStar := hbop.1
        have hsucc : p (m + 1) = lam m • q m + (1 - lam m) • T (p m) := rfl
        rw [hsucc, hpStar_fix]
        have h1 : pStar = (lam m + (1 - lam m)) • pStar := by simp
        calc lam m • q m + (1 - lam m) • T (p m) - pStar
            = lam m • q m + (1 - lam m) • T (p m) - (lam m • pStar + (1 - lam m) • pStar) := by
                rw [← add_smul, ← h1]
          _ = lam m • (q m - pStar) + (1 - lam m) • (T (p m) - pStar) := by
                rw [smul_sub, smul_sub]; abel
      have hq_dist : ‖q m - pStar‖ ≤ ‖p m - alpha m • gradF (p m) - pStar‖ := by
        have hpStar_proj : GameTheory.hilbertProjection P hPne hPcomp hPconv pStar = pStar :=
          GameTheory.hilbertProjection_eq_self hPne hPcomp hPconv hpStarP
        have hlip :=
          (GameTheory.lipschitzWith_one_hilbertProjection P hPne hPcomp hPconv).dist_le_mul
            (p m - alpha m • gradF (p m)) pStar
        change ‖GameTheory.hilbertProjection P hPne hPcomp hPconv (p m - alpha m • gradF (p m)) -
          pStar‖ ≤ _
        simpa only [NNReal.coe_one, one_mul, dist_eq_norm, hpStar_proj] using hlip
      have hT_dist : ‖T (p m) - T pStar‖ ≤ ‖p m - pStar‖ := by
        have hlip := hT_lip.dist_le_mul (p m) pStar
        simpa only [NNReal.coe_one, one_mul, dist_eq_norm] using hlip
      have hgrad_step : ‖p m - pStar - alpha m • (gradF (p m) - gStar)‖ ≤
          (1 - γm) * ‖p m - pStar‖ := by
        apply nonneg_le_nonneg_of_sq_le_sq (mul_nonneg h1mγ_nn (norm_nonneg _))
        simp only [← sq]
        have hlem := norm_sub_smul_grad_sq_le hf_sc (fun x _ ↦ hgrad x)
          (fun x _ y _ ↦ hgrad_lip x y) (hsteps.alpha_pos m).le
          (Set.mem_univ (p m)) (Set.mem_univ pStar)
        have hsub : (p m - alpha m • gradF (p m)) - (pStar - alpha m • gStar) =
            p m - pStar - alpha m • (gradF (p m) - gStar) := by
          rw [smul_sub]; abel
        rw [hsub] at hlem
        calc ‖p m - pStar - alpha m • (gradF (p m) - gStar)‖ ^ 2
            ≤ (1 - 2 * β * alpha m + L ^ 2 * alpha m ^ 2) * ‖p m - pStar‖ ^ 2 := hlem
          _ = (1 - γm) ^ 2 * ‖p m - pStar‖ ^ 2 := by rw [← hγ_sq]
          _ = ((1 - γm) * ‖p m - pStar‖) ^ 2 := by ring
      have hq_bound : ‖q m - pStar‖ ≤ (1 - γm) * ‖p m - pStar‖ + alpha m * ‖gStar‖ := by
        have hsplit : p m - alpha m • gradF (p m) - pStar =
            (p m - pStar - alpha m • (gradF (p m) - gStar)) - alpha m • gStar := by
          rw [smul_sub]; abel
        calc ‖q m - pStar‖ ≤ ‖p m - alpha m • gradF (p m) - pStar‖ := hq_dist
          _ ≤ ‖p m - pStar - alpha m • (gradF (p m) - gStar)‖ + ‖alpha m • gStar‖ := by
              rw [hsplit]; exact _root_.norm_sub_le _ _
          _ ≤ (1 - γm) * ‖p m - pStar‖ + alpha m * ‖gStar‖ := by
              rw [norm_smul, Real.norm_of_nonneg (hsteps.alpha_pos m).le]
              linarith
      have hratio : alpha m * ‖gStar‖ ≤ γm * (2 * ‖gStar‖ / β) := by
        have h1 : alpha m ≤ (4 / (3 * β)) * γm := by
          rw [div_mul_eq_mul_div, le_div_iff₀ (by positivity)]
          linarith
        have h2 : (4 / (3 * β)) * γm ≤ γm * (2 / β) := by
          have : (4 : ℝ) / (3 * β) ≤ 2 / β := by
            rw [div_le_div_iff₀ (by positivity) hβ]
            linarith
          nlinarith
        calc alpha m * ‖gStar‖ ≤ (γm * (2 / β)) * ‖gStar‖ :=
              mul_le_mul_of_nonneg_right (h1.trans h2) (norm_nonneg _)
          _ = γm * (2 * ‖gStar‖ / β) := by ring
      have hconv_step : ‖p (m + 1) - pStar‖ ≤
          (1 - lam m * γm) * ‖p m - pStar‖ + (lam m * γm) * (2 * ‖gStar‖ / β) := by
        calc ‖p (m + 1) - pStar‖
            = ‖lam m • (q m - pStar) + (1 - lam m) • (T (p m) - T pStar)‖ := by rw [hstep_eq]
          _ ≤ ‖lam m • (q m - pStar)‖ + ‖(1 - lam m) • (T (p m) - T pStar)‖ := norm_add_le _ _
          _ = lam m * ‖q m - pStar‖ + (1 - lam m) * ‖T (p m) - T pStar‖ := by
              rw [norm_smul, norm_smul, Real.norm_of_nonneg hlm0,
                Real.norm_of_nonneg (sub_nonneg.mpr hlm1)]
          _ ≤ lam m * ((1 - γm) * ‖p m - pStar‖ + alpha m * ‖gStar‖) +
                (1 - lam m) * ‖p m - pStar‖ := by
              nlinarith
          _ = (1 - lam m * γm) * ‖p m - pStar‖ + lam m * (alpha m * ‖gStar‖) := by ring
          _ ≤ (1 - lam m * γm) * ‖p m - pStar‖ + lam m * (γm * (2 * ‖gStar‖ / β)) := by
              nlinarith
          _ = (1 - lam m * γm) * ‖p m - pStar‖ + (lam m * γm) * (2 * ‖gStar‖ / β) := by ring
      have h1mlγ : 0 ≤ 1 - lam m * γm := by nlinarith
      have h_b1 : (1 - lam m * γm) * ‖p m - pStar‖ ≤ (1 - lam m * γm) * B₀ :=
        mul_le_mul_of_nonneg_left ih h1mlγ
      have h_b2 : (lam m * γm) * (2 * ‖gStar‖ / β) ≤ (lam m * γm) * B₀ :=
        mul_le_mul_of_nonneg_left (le_max_right _ _) (mul_nonneg hlm0 hγm_pos.le)
      calc ‖p (m + 1) - pStar‖
          ≤ (1 - lam m * γm) * B₀ + (lam m * γm) * B₀ := by linarith
        _ = B₀ := by ring
  let S_init : Finset ℝ := (Finset.range (k₀ + 1)).image (fun k ↦ ‖p k - pStar‖)
  have hS_ne : S_init.Nonempty := ⟨‖p 0 - pStar‖, Finset.mem_image.mpr ⟨0, by simp, rfl⟩⟩
  set M_diff := max B₀ (S_init.max' hS_ne)
  refine ⟨M_diff + ‖pStar‖ + 1, by
    have : 0 ≤ M_diff := le_max_of_le_left hB₀_nn
    linarith [norm_nonneg pStar], fun k ↦ ?_⟩
  have hk_diff : ‖p k - pStar‖ ≤ M_diff := by
    by_cases hk : k ≤ k₀
    · exact le_max_of_le_right
        (Finset.le_max' S_init _ (Finset.mem_image.mpr ⟨k, Finset.mem_range.mpr (by omega), rfl⟩))
    · push Not at hk
      exact (hind k hk.le).trans (le_max_left _ _)
  have htri : ‖p k‖ ≤ ‖p k - pStar‖ + ‖pStar‖ := by
    simpa using norm_add_le (p k - pStar) pStar
  linarith

/-- **Step 2 of Theorem 4.1 (ii)** (`main.tex:311–337`): asymptotic regularity
`‖p^k - T(p^k)‖ → 0` and membership of all cluster points of `{p^k}` in `Fix(T)`. -/
theorem step2_norm_sub_apply_tendsto_zero (P : Set E) (hPne : P.Nonempty) (hPcomp : IsComplete P)
    (hPconv : Convex ℝ P) {T gradF : E → E} {f : E → ℝ} {β L : ℝ} {lam alpha : ℕ → ℝ} {p0 : E}
    (hβ : 0 < β) (hL : 0 < L)
    (hT_lip : LipschitzWith 1 T)
    (hf_sc : StrongConvexOn Set.univ β f)
    (hgrad : ∀ x : E, HasGradientAt f (gradF x) x)
    (hgrad_lip : ∀ x y : E, ‖gradF x - gradF y‖ ≤ L * ‖x - y‖)
    (hsteps : IsValidStepSequences lam alpha)
    {pStar : E} (hbop : IsBOPSol T f pStar) (hpStarP : pStar ∈ P) :
    Tendsto (fun k ↦ ‖bilevelIterates P hPne hPcomp hPconv T gradF lam alpha p0 k -
      T (bilevelIterates P hPne hPcomp hPconv T gradF lam alpha p0 k)‖) atTop (𝓝 0) := by
  obtain ⟨R, hRpos, hR⟩ := step1_iterates_bounded P hPne hPcomp hPconv hβ hL hT_lip hf_sc
    hgrad hgrad_lip hsteps hbop hpStarP
  set p := bilevelIterates P hPne hPcomp hPconv T gradF lam alpha p0
  set q := fun k ↦ bilevelQuery P hPne hPcomp hPconv gradF (alpha k) (p k)
  obtain ⟨A_max, hA_nn, hA_le⟩ : ∃ A_max : ℝ, 0 ≤ A_max ∧ ∀ k, alpha k ≤ A_max := by
    have hlt1 : ∀ᶠ k in atTop, alpha k < 1 :=
      (tendsto_order.mp hsteps.alpha_tendsto).2 1 zero_lt_one
    rw [Filter.eventually_atTop] at hlt1
    obtain ⟨N₁, hN₁⟩ := hlt1
    let S := (Finset.range (N₁ + 1)).image alpha
    have hSne : S.Nonempty := ⟨alpha 0, Finset.mem_image.mpr ⟨0, by simp, rfl⟩⟩
    refine ⟨max 1 (S.max' hSne), zero_le_one.trans (le_max_left _ _), fun k ↦ ?_⟩
    by_cases hk : k ≤ N₁
    · exact le_max_of_le_right
        (Finset.le_max' S _ (Finset.mem_image.mpr ⟨k, Finset.mem_range.mpr (by omega), rfl⟩))
    · push Not at hk
      exact (hN₁ k hk.le).le.trans (le_max_left _ _)
  have hg_bdd : ∀ k, ‖gradF (p k)‖ ≤ L * (R + ‖pStar‖) + ‖gradF pStar‖ := by
    intro k
    have h1 := hgrad_lip (p k) pStar
    have h2 : ‖p k - pStar‖ ≤ R + ‖pStar‖ := (norm_sub_le (p k) pStar).trans (by linarith [hR k])
    have h3 : ‖gradF (p k)‖ ≤ ‖gradF (p k) - gradF pStar‖ + ‖gradF pStar‖ := by
      simpa using norm_add_le (gradF (p k) - gradF pStar) (gradF pStar)
    nlinarith
  set G_max := L * (R + ‖pStar‖) + ‖gradF pStar‖
  have hG_nn : 0 ≤ G_max := by positivity
  have hT_bdd : ∀ k, ‖T (p k)‖ ≤ R + 2 * ‖pStar‖ := by
    intro k
    have h1 : ‖T (p k) - pStar‖ ≤ ‖p k - pStar‖ := by
      have hlip : ‖T (p k) - T pStar‖ ≤ ‖p k - pStar‖ := by
        simpa only [NNReal.coe_one, one_mul, dist_eq_norm] using hT_lip.dist_le_mul (p k) pStar
      rwa [hbop.1] at hlip
    have h2 : ‖p k - pStar‖ ≤ R + ‖pStar‖ := (norm_sub_le (p k) pStar).trans (by linarith [hR k])
    have h3 : ‖T (p k)‖ ≤ ‖T (p k) - pStar‖ + ‖pStar‖ := by
      simpa using norm_add_le (T (p k) - pStar) pStar
    linarith
  have hq_bdd : ∀ k, ‖q k‖ ≤ R + A_max * G_max + 2 * ‖pStar‖ := by
    intro k
    have hpStar_proj : GameTheory.hilbertProjection P hPne hPcomp hPconv pStar = pStar :=
      GameTheory.hilbertProjection_eq_self hPne hPcomp hPconv hpStarP
    have h1 : ‖q k - pStar‖ ≤ ‖p k - alpha k • gradF (p k) - pStar‖ := by
      have hlip := (GameTheory.lipschitzWith_one_hilbertProjection P hPne hPcomp hPconv).dist_le_mul
        (p k - alpha k • gradF (p k)) pStar
      change ‖GameTheory.hilbertProjection P hPne hPcomp hPconv (p k - alpha k • gradF (p k)) -
        pStar‖ ≤ _
      simpa only [NNReal.coe_one, one_mul, dist_eq_norm, hpStar_proj] using hlip
    have h2 : ‖p k - alpha k • gradF (p k) - pStar‖ ≤ R + A_max * G_max + ‖pStar‖ := by
      have hsp : p k - alpha k • gradF (p k) - pStar = p k - pStar - alpha k • gradF (p k) := by
        abel
      rw [hsp]
      have htri := norm_sub_le (p k - pStar) (alpha k • gradF (p k))
      rw [norm_smul, Real.norm_of_nonneg (hsteps.alpha_pos k).le] at htri
      have hpk : ‖p k - pStar‖ ≤ R + ‖pStar‖ :=
        (norm_sub_le (p k) pStar).trans (by linarith [hR k])
      have h_ag1 := mul_le_mul_of_nonneg_left (hg_bdd k) (hsteps.alpha_pos k).le
      have h_ag2 := mul_le_mul_of_nonneg_right (hA_le k) hG_nn
      linarith
    have h3 : ‖q k‖ ≤ ‖q k - pStar‖ + ‖pStar‖ := by
      simpa using norm_add_le (q k - pStar) pStar
    linarith
  set K := (R + A_max * G_max + 2 * ‖pStar‖) + (R + 2 * ‖pStar‖) + G_max
  have hK_nn : 0 ≤ K := by positivity
  have hp_Tp : Tendsto (fun k ↦ ‖p (k + 1) - T (p k)‖) atTop (𝓝 0) := by
    have hbound : ∀ k, 0 ≤ ‖p (k + 1) - T (p k)‖ ∧ ‖p (k + 1) - T (p k)‖ ≤ lam k * K := by
      intro k
      refine ⟨norm_nonneg _, ?_⟩
      have hdiff : p (k + 1) - T (p k) = lam k • (q k - T (p k)) := by
        have hsucc : p (k + 1) = lam k • q k + (1 - lam k) • T (p k) := rfl
        rw [hsucc, sub_smul, one_smul, smul_sub]; abel
      rw [hdiff, norm_smul, Real.norm_of_nonneg (hsteps.lam_pos k).le]
      have hqt : ‖q k - T (p k)‖ ≤ K := by
        have := norm_sub_le (q k) (T (p k))
        linarith [hq_bdd k, hT_bdd k]
      exact mul_le_mul_of_nonneg_left hqt (hsteps.lam_pos k).le
    have hlim_rhs : Tendsto (fun k ↦ lam k * K) atTop (𝓝 0) := by
      simpa using hsteps.lam_tendsto.mul_const K
    exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hlim_rhs
      (fun k ↦ (hbound k).1) (fun k ↦ (hbound k).2)
  obtain ⟨k₁, hk₁⟩ := exists_k0_gammaParam_bounds hβ hL hsteps.alpha_pos hsteps.alpha_tendsto
  set k₀ := k₁ + 1
  have hrec_shift : ∀ m : ℕ,
      ‖p (m + k₀ + 1) - p (m + k₀)‖ ≤
        (1 - lam (m + k₀) * gammaParam β L (alpha (m + k₀))) *
          ‖p (m + k₀) - p (m + k₀ - 1)‖ +
        (lam (m + k₀) * gammaParam β L (alpha (m + k₀))) * 0 +
        K * (|lam (m + k₀) - lam (m + k₀ - 1)| + |alpha (m + k₀) - alpha (m + k₀ - 1)|) := by
    intro m
    set n := m + k₀
    have hn_pos : 1 ≤ n := by omega
    have hb := hk₁ n (by omega)
    set γn := gammaParam β L (alpha n)
    have hγn_pos : 0 < γn :=
      lt_of_lt_of_le (mul_pos (mul_pos (by norm_num) hβ) (hsteps.alpha_pos n)) hb.2.2.1
    have h1mγ_nn : 0 ≤ 1 - γn := sub_nonneg.mpr hb.2.2.2.1.le
    have hln0 : 0 ≤ lam n := (hsteps.lam_pos n).le
    have hln1 : lam n ≤ 1 := (hsteps.lam_lt_one n).le
    have hp_prev : p n = lam (n - 1) • q (n - 1) + (1 - lam (n - 1)) • T (p (n - 1)) := by
      obtain ⟨r, hr⟩ : ∃ r, n = r + 1 := ⟨n - 1, by omega⟩
      rw [hr]
      rfl
    have hsplit : p (n + 1) - p n =
        lam n • (q n - q (n - 1)) + (1 - lam n) • (T (p n) - T (p (n - 1))) +
          (lam n - lam (n - 1)) • (q (n - 1) - T (p (n - 1))) := by
      have hsucc : p (n + 1) = lam n • q n + (1 - lam n) • T (p n) := rfl
      have hsub1 : p (n + 1) - p n =
          (lam n • q n + (1 - lam n) • T (p n)) -
            (lam (n - 1) • q (n - 1) + (1 - lam (n - 1)) • T (p (n - 1))) :=
        congrArg₂ (· - ·) hsucc hp_prev
      rw [hsub1]
      module
    have hq_lip : ‖q n - q (n - 1)‖ ≤
        ‖(p n - alpha n • gradF (p n)) - (p (n - 1) - alpha (n - 1) • gradF (p (n - 1)))‖ := by
      have hlip := (GameTheory.lipschitzWith_one_hilbertProjection P hPne hPcomp hPconv).dist_le_mul
        (p n - alpha n • gradF (p n)) (p (n - 1) - alpha (n - 1) • gradF (p (n - 1)))
      change ‖GameTheory.hilbertProjection P hPne hPcomp hPconv (p n - alpha n • gradF (p n)) -
        GameTheory.hilbertProjection P hPne hPcomp hPconv
          (p (n - 1) - alpha (n - 1) • gradF (p (n - 1)))‖ ≤ _
      simpa only [NNReal.coe_one, one_mul, dist_eq_norm] using hlip
    have hgrad_n : ‖(p n - alpha n • gradF (p n)) - (p (n - 1) - alpha n • gradF (p (n - 1)))‖ ≤
        (1 - γn) * ‖p n - p (n - 1)‖ := by
      apply nonneg_le_nonneg_of_sq_le_sq (mul_nonneg h1mγ_nn (norm_nonneg _))
      simp only [← sq]
      have hlem := norm_sub_smul_grad_sq_le hf_sc (fun x _ ↦ hgrad x)
        (fun x _ y _ ↦ hgrad_lip x y) (hsteps.alpha_pos n).le
        (Set.mem_univ (p n)) (Set.mem_univ (p (n - 1)))
      calc ‖(p n - alpha n • gradF (p n)) - (p (n - 1) - alpha n • gradF (p (n - 1)))‖ ^ 2
          ≤ (1 - 2 * β * alpha n + L ^ 2 * alpha n ^ 2) * ‖p n - p (n - 1)‖ ^ 2 := hlem
        _ = (1 - γn) ^ 2 * ‖p n - p (n - 1)‖ ^ 2 := by rw [← hb.2.2.2.2]
        _ = ((1 - γn) * ‖p n - p (n - 1)‖) ^ 2 := by ring
    have hq_bound : ‖q n - q (n - 1)‖ ≤
        (1 - γn) * ‖p n - p (n - 1)‖ + |alpha n - alpha (n - 1)| * G_max := by
      have hsp : (p n - alpha n • gradF (p n)) - (p (n - 1) - alpha (n - 1) • gradF (p (n - 1))) =
          ((p n - alpha n • gradF (p n)) - (p (n - 1) - alpha n • gradF (p (n - 1)))) -
            (alpha n - alpha (n - 1)) • gradF (p (n - 1)) := by
        rw [sub_smul]; abel
      calc ‖q n - q (n - 1)‖
          ≤ ‖(p n - alpha n • gradF (p n)) -
              (p (n - 1) - alpha (n - 1) • gradF (p (n - 1)))‖ := hq_lip
        _ ≤ ‖(p n - alpha n • gradF (p n)) - (p (n - 1) - alpha n • gradF (p (n - 1)))‖ +
              ‖(alpha n - alpha (n - 1)) • gradF (p (n - 1))‖ := by
            rw [hsp]; exact _root_.norm_sub_le _ _
        _ ≤ (1 - γn) * ‖p n - p (n - 1)‖ + |alpha n - alpha (n - 1)| * G_max := by
            rw [norm_smul, Real.norm_eq_abs]
            nlinarith [hg_bdd (n - 1), abs_nonneg (alpha n - alpha (n - 1))]
    have hT_n : ‖T (p n) - T (p (n - 1))‖ ≤ ‖p n - p (n - 1)‖ := by
      simpa only [NNReal.coe_one, one_mul, dist_eq_norm] using hT_lip.dist_le_mul (p n) (p (n - 1))
    have hqt_prev : ‖q (n - 1) - T (p (n - 1))‖ ≤ K := by
      have := norm_sub_le (q (n - 1)) (T (p (n - 1)))
      linarith [hq_bdd (n - 1), hT_bdd (n - 1)]
    have htri1 : ‖p (n + 1) - p n‖ ≤
        lam n * ‖q n - q (n - 1)‖ + (1 - lam n) * ‖T (p n) - T (p (n - 1))‖ +
          |lam n - lam (n - 1)| * ‖q (n - 1) - T (p (n - 1))‖ := by
      rw [hsplit]
      have h1 := norm_add_le
        (lam n • (q n - q (n - 1)) + (1 - lam n) • (T (p n) - T (p (n - 1))))
        ((lam n - lam (n - 1)) • (q (n - 1) - T (p (n - 1))))
      have h2 := norm_add_le (lam n • (q n - q (n - 1)))
        ((1 - lam n) • (T (p n) - T (p (n - 1))))
      rw [norm_smul, Real.norm_eq_abs] at h1
      rw [norm_smul, Real.norm_of_nonneg hln0, norm_smul,
        Real.norm_of_nonneg (sub_nonneg.mpr hln1)] at h2
      linarith
    have hG_le_K : G_max ≤ K := by
      dsimp [K]; linarith [hRpos, mul_nonneg hA_nn hG_nn, norm_nonneg pStar]
    have h1mln : 0 ≤ 1 - lam n := sub_nonneg.mpr hln1
    have h_a := mul_le_mul_of_nonneg_left hq_bound hln0
    have h_b := mul_le_mul_of_nonneg_left hT_n h1mln
    have h_c := mul_le_mul_of_nonneg_left hqt_prev (abs_nonneg (lam n - lam (n - 1)))
    have h_d := mul_le_mul_of_nonneg_left hG_le_K
      (mul_nonneg hln0 (abs_nonneg (alpha n - alpha (n - 1))))
    have h_e := mul_le_mul_of_nonneg_right hln1
      (mul_nonneg (abs_nonneg (alpha n - alpha (n - 1))) hK_nn)
    linarith
  have hnot_sum : ¬ Summable (fun m ↦ lam (m + k₀) * gammaParam β L (alpha (m + k₀))) :=
    not_summable_lam_mul_gammaParam hβ hsteps (fun m ↦ (hk₁ (m + k₀) (by omega)).2.2.1)
  have hsig_sum : Summable (fun m ↦ |K * (|lam (m + k₀) - lam (m + k₀ - 1)| +
      |alpha (m + k₀) - alpha (m + k₀ - 1)|)|) := by
    have h1 : Summable (fun m ↦ |lam (m + k₀) - lam (m + k₀ - 1)|) := by
      have hs := (summable_nat_add_iff (k₀ - 1)).mpr hsteps.summable_lam_diff
      refine hs.congr fun m ↦ ?_
      have hidx1 : m + (k₀ - 1) + 1 = m + k₀ := by omega
      have hidx2 : m + (k₀ - 1) = m + k₀ - 1 := by omega
      rw [hidx1, hidx2]
    have h2 : Summable (fun m ↦ |alpha (m + k₀) - alpha (m + k₀ - 1)|) := by
      have hs := (summable_nat_add_iff (k₀ - 1)).mpr hsteps.summable_alpha_diff
      refine hs.congr fun m ↦ ?_
      have hidx1 : m + (k₀ - 1) + 1 = m + k₀ := by omega
      have hidx2 : m + (k₀ - 1) = m + k₀ - 1 := by omega
      rw [hidx1, hidx2]
    have h3 := (h1.add h2).mul_left K
    refine h3.congr fun m ↦ ?_
    rw [abs_of_nonneg (mul_nonneg hK_nn (add_nonneg (abs_nonneg _) (abs_nonneg _)))]
  have hp_diff_shift : Tendsto (fun m ↦ ‖p (m + k₀) - p (m + k₀ - 1)‖) atTop (𝓝 0) := by
    refine xu_sequence_tendsto_zero (fun _ ↦ norm_nonneg _) (fun m ↦ ?_)
      (fun m ↦ mul_pos (hsteps.lam_pos (m + k₀)) (by
        have hb := hk₁ (m + k₀) (by omega)
        exact lt_of_lt_of_le (mul_pos (mul_pos (by norm_num) hβ)
          (hsteps.alpha_pos (m + k₀))) hb.2.2.1))
      (fun m ↦ by
        have hb := hk₁ (m + k₀) (by omega)
        nlinarith [hsteps.lam_pos (m + k₀), hsteps.lam_lt_one (m + k₀), hb.2.2.1])
      hnot_sum ⟨(0 : ℝ), Filter.eventually_atTop.mpr ⟨0, fun _ _ ↦ le_refl (0 : ℝ)⟩⟩
      (by simp) hsig_sum
    have hidx : m + 1 + k₀ - 1 = m + k₀ := by omega
    have hidx2 : m + 1 + k₀ = m + k₀ + 1 := by omega
    rw [hidx, hidx2]
    exact hrec_shift m
  have hp_diff : Tendsto (fun k ↦ ‖p (k + 1) - p k‖) atTop (𝓝 0) := by
    rw [← tendsto_add_atTop_iff_nat k₀]
    refine ((tendsto_add_atTop_iff_nat 1).mpr hp_diff_shift).congr fun m ↦ ?_
    have hidx1 : m + 1 + k₀ - 1 = m + k₀ := by omega
    have hidx2 : m + 1 + k₀ = m + k₀ + 1 := by omega
    rw [hidx1, hidx2]
  have hbound_final : ∀ k, 0 ≤ ‖p k - T (p k)‖ ∧
      ‖p k - T (p k)‖ ≤ ‖p (k + 1) - p k‖ + ‖p (k + 1) - T (p k)‖ := by
    intro k
    refine ⟨norm_nonneg _, ?_⟩
    have hsp : p k - T (p k) = (p (k + 1) - T (p k)) - (p (k + 1) - p k) := by abel
    rw [hsp]
    exact (_root_.norm_sub_le (p (k + 1) - T (p k)) (p (k + 1) - p k)).trans (by linarith)
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds
    (by simpa using hp_diff.add hp_Tp)
    (fun k ↦ (hbound_final k).1) (fun k ↦ (hbound_final k).2)

/-- Every cluster point of the iterate sequence `{p^k}` lies in `Fix(T)` (`main.tex:337`). -/
theorem step2_subseq_limit_mem_fixedPoints (P : Set E) (hPne : P.Nonempty) (hPcomp : IsComplete P)
    (hPconv : Convex ℝ P) {T gradF : E → E} {f : E → ℝ} {β L : ℝ} {lam alpha : ℕ → ℝ} {p0 : E}
    (hβ : 0 < β) (hL : 0 < L)
    (hT_lip : LipschitzWith 1 T)
    (hf_sc : StrongConvexOn Set.univ β f)
    (hgrad : ∀ x : E, HasGradientAt f (gradF x) x)
    (hgrad_lip : ∀ x y : E, ‖gradF x - gradF y‖ ≤ L * ‖x - y‖)
    (hsteps : IsValidStepSequences lam alpha)
    {pStar : E} (hbop : IsBOPSol T f pStar) (hpStarP : pStar ∈ P)
    {φ : ℕ → ℕ} (hφ : StrictMono φ) {pbar : E}
    (hpbar : Tendsto (fun j ↦ bilevelIterates P hPne hPcomp hPconv T gradF lam alpha p0 (φ j))
      atTop (𝓝 pbar)) :
    pbar ∈ Function.fixedPoints T := by
  have hnorm_lim := (step2_norm_sub_apply_tendsto_zero P hPne hPcomp hPconv (p0 := p0)
    hβ hL hT_lip hf_sc hgrad hgrad_lip hsteps hbop hpStarP).comp hφ.tendsto_atTop
  have hvec_lim : Tendsto
      (fun j ↦ bilevelIterates P hPne hPcomp hPconv T gradF lam alpha p0 (φ j) -
        T (bilevelIterates P hPne hPcomp hPconv T gradF lam alpha p0 (φ j))) atTop (𝓝 0) :=
    tendsto_zero_iff_norm_tendsto_zero.mpr hnorm_lim
  have hdemi := demiclosed_sub_of_nonexpansive isClosed_univ
    (fun x _ y _ ↦ by
      simpa only [NNReal.coe_one, one_mul, dist_eq_norm] using hT_lip.dist_le_mul x y)
    (fun _ ↦ Set.mem_univ _) hpbar hvec_lim
  rw [Function.mem_fixedPoints_iff]
  exact (sub_eq_zero.mp hdemi.2).symm

/-- **Step 3 and Theorem 4.1 (ii)** (`main.tex:254, 339–375`): the sequence `{p^k}` generated by the
bilevel regularization algorithm converges strongly to the unique solution `p*` of `(BOP)`. -/
theorem theorem_4_1_convergence (P : Set E) (hPne : P.Nonempty) (hPcomp : IsComplete P)
    (hPconv : Convex ℝ P) {T gradF : E → E} {f : E → ℝ} {β L : ℝ} {lam alpha : ℕ → ℝ} {p0 : E}
    (hβ : 0 < β) (hL : 0 < L)
    (hT_lip : LipschitzWith 1 T)
    (hf_sc : StrongConvexOn Set.univ β f)
    (hgrad : ∀ x : E, HasGradientAt f (gradF x) x)
    (hgrad_lip : ∀ x y : E, ‖gradF x - gradF y‖ ≤ L * ‖x - y‖)
    (hsteps : IsValidStepSequences lam alpha)
    {pStar : E} (hbop : IsBOPSol T f pStar) (hpStarP : pStar ∈ P) :
    Tendsto (bilevelIterates P hPne hPcomp hPconv T gradF lam alpha p0) atTop (𝓝 pStar) := by
  obtain ⟨R, hRpos, hR⟩ := step1_iterates_bounded P hPne hPcomp hPconv hβ hL hT_lip hf_sc
    hgrad hgrad_lip hsteps hbop hpStarP
  set p := bilevelIterates P hPne hPcomp hPconv T gradF lam alpha p0
  set q := fun k ↦ bilevelQuery P hPne hPcomp hPconv gradF (alpha k) (p k)
  set gStar := gradF pStar
  obtain ⟨k₀, hk₀⟩ := exists_k0_gammaParam_bounds hβ hL hsteps.alpha_pos hsteps.alpha_tendsto
  set δ : ℕ → ℝ := fun k ↦
    (2 * alpha k / gammaParam β L (alpha k)) *
      inner ℝ (-gStar) (p k - pStar - alpha k • gradF (p k))
  have hratio_lim : Tendsto (fun k ↦ alpha k / gammaParam β L (alpha k)) atTop (𝓝 (1 / β)) :=
    tendsto_div_gammaParam hβ hL hsteps.alpha_pos hsteps.alpha_tendsto
  obtain ⟨A_max, hA_nn, hA_le⟩ : ∃ A_max : ℝ, 0 ≤ A_max ∧ ∀ k, alpha k ≤ A_max := by
    have hlt := (tendsto_order.mp hsteps.alpha_tendsto).2 1 zero_lt_one
    rw [Filter.eventually_atTop] at hlt
    obtain ⟨N₁, hN₁⟩ := hlt
    let S := (Finset.range (N₁ + 1)).image alpha
    have hSne : S.Nonempty := ⟨alpha 0, Finset.mem_image.mpr ⟨0, by simp, rfl⟩⟩
    refine ⟨max 1 (S.max' hSne), zero_le_one.trans (le_max_left _ _), fun k ↦ ?_⟩
    by_cases hk : k ≤ N₁
    · exact le_max_of_le_right
        (Finset.le_max' S _ (Finset.mem_image.mpr ⟨k, Finset.mem_range.mpr (by omega), rfl⟩))
    · push Not at hk
      exact (hN₁ k hk.le).le.trans (le_max_left _ _)
  have hg_bdd : ∀ k, ‖gradF (p k)‖ ≤ L * (R + ‖pStar‖) + ‖gradF pStar‖ := by
    intro k
    have h1 := hgrad_lip (p k) pStar
    have h2 : ‖p k - pStar‖ ≤ R + ‖pStar‖ := (norm_sub_le (p k) pStar).trans (by linarith [hR k])
    have h3 : ‖gradF (p k)‖ ≤ ‖gradF (p k) - gradF pStar‖ + ‖gradF pStar‖ := by
      simpa using norm_add_le (gradF (p k) - gradF pStar) (gradF pStar)
    nlinarith
  set G_max := L * (R + ‖pStar‖) + ‖gradF pStar‖
  have hG_nn : 0 ≤ G_max := by positivity
  have hδ_bdd_abs : ∃ D_max : ℝ, ∀ k ≥ k₀, |δ k| ≤ D_max := by
    refine ⟨(4 / β) * ‖gStar‖ * (R + ‖pStar‖ + A_max * G_max), fun k hk ↦ ?_⟩
    have hb := hk₀ k hk
    have hγk_pos : 0 < gammaParam β L (alpha k) :=
      lt_of_lt_of_le (mul_pos (mul_pos (by norm_num) hβ) (hsteps.alpha_pos k)) hb.2.2.1
    have hrat : 2 * alpha k / gammaParam β L (alpha k) ≤ 4 / β := by
      rw [div_le_div_iff₀ hγk_pos hβ]
      linarith [hb.2.2.1]
    have hcs : |inner ℝ (-gStar) (p k - pStar - alpha k • gradF (p k))| ≤
        ‖gStar‖ * (R + ‖pStar‖ + A_max * G_max) := by
      have h1 := abs_real_inner_le_norm (-gStar) (p k - pStar - alpha k • gradF (p k))
      rw [norm_neg] at h1
      have h2 : ‖p k - pStar - alpha k • gradF (p k)‖ ≤ R + ‖pStar‖ + A_max * G_max := by
        have htri := norm_sub_le (p k - pStar) (alpha k • gradF (p k))
        rw [norm_smul, Real.norm_of_nonneg (hsteps.alpha_pos k).le] at htri
        have hpk : ‖p k - pStar‖ ≤ R + ‖pStar‖ :=
          (norm_sub_le (p k) pStar).trans (by linarith [hR k])
        have h_ag1 := mul_le_mul_of_nonneg_left (hg_bdd k) (hsteps.alpha_pos k).le
        have h_ag2 := mul_le_mul_of_nonneg_right (hA_le k) hG_nn
        linarith
      exact h1.trans (mul_le_mul_of_nonneg_left h2 (norm_nonneg _))
    dsimp [δ]
    rw [abs_mul, abs_of_pos (div_pos (mul_pos zero_lt_two (hsteps.alpha_pos k)) hγk_pos)]
    have hstep1 := mul_le_mul_of_nonneg_left hcs
      (div_nonneg (mul_nonneg zero_le_two (hsteps.alpha_pos k).le) hγk_pos.le)
    have hstep2 := mul_le_mul_of_nonneg_right hrat
      (mul_nonneg (norm_nonneg gStar) (by positivity : 0 ≤ R + ‖pStar‖ + A_max * G_max))
    calc (2 * alpha k / gammaParam β L (alpha k)) *
          |inner ℝ (-gStar) (p k - pStar - alpha k • gradF (p k))|
        ≤ (2 * alpha k / gammaParam β L (alpha k)) *
            (‖gStar‖ * (R + ‖pStar‖ + A_max * G_max)) := hstep1
      _ ≤ (4 / β) * (‖gStar‖ * (R + ‖pStar‖ + A_max * G_max)) := hstep2
      _ = (4 / β) * ‖gStar‖ * (R + ‖pStar‖ + A_max * G_max) := by ring
  obtain ⟨D_max, hD_max⟩ := hδ_bdd_abs
  have hrec_sq : ∀ m : ℕ,
      ‖p (m + k₀ + 1) - pStar‖ ^ 2 ≤
        (1 - lam (m + k₀) * gammaParam β L (alpha (m + k₀))) * ‖p (m + k₀) - pStar‖ ^ 2 +
        (lam (m + k₀) * gammaParam β L (alpha (m + k₀))) * δ (m + k₀) + 0 := by
    intro m
    set n := m + k₀
    have hb := hk₀ n (by omega)
    set γn := gammaParam β L (alpha n)
    have hγn_pos : 0 < γn :=
      lt_of_lt_of_le (mul_pos (mul_pos (by norm_num) hβ) (hsteps.alpha_pos n)) hb.2.2.1
    have h1mγ_nn : 0 ≤ 1 - γn := sub_nonneg.mpr hb.2.2.2.1.le
    have hln0 : 0 ≤ lam n := (hsteps.lam_pos n).le
    have hln1 : lam n ≤ 1 := (hsteps.lam_lt_one n).le
    have hstep_eq : p (n + 1) - pStar =
        lam n • (q n - pStar) + (1 - lam n) • (T (p n) - T pStar) := by
      have hpStar_fix : T pStar = pStar := hbop.1
      have hsucc : p (n + 1) = lam n • q n + (1 - lam n) • T (p n) := rfl
      rw [hsucc, hpStar_fix]
      have h1 : pStar = (lam n + (1 - lam n)) • pStar := by simp
      calc lam n • q n + (1 - lam n) • T (p n) - pStar
          = lam n • q n + (1 - lam n) • T (p n) - (lam n • pStar + (1 - lam n) • pStar) := by
              rw [← add_smul, ← h1]
        _ = lam n • (q n - pStar) + (1 - lam n) • (T (p n) - pStar) := by
              rw [smul_sub, smul_sub]; abel
    have hconv_sq : ‖p (n + 1) - pStar‖ ^ 2 ≤
        lam n * ‖q n - pStar‖ ^ 2 + (1 - lam n) * ‖T (p n) - T pStar‖ ^ 2 := by
      have hid := affine_norm_sq_identity (0 : E) (q n - pStar) (T (p n) - T pStar)
        (add_sub_cancel (lam n) 1)
      simp only [zero_sub, norm_neg] at hid
      rw [hstep_eq]
      have hnn : 0 ≤ lam n * (1 - lam n) * ‖(q n - pStar) - (T (p n) - T pStar)‖ ^ 2 :=
        mul_nonneg (mul_nonneg hln0 (sub_nonneg.mpr hln1)) (sq_nonneg _)
      linarith
    have hq_sq : ‖q n - pStar‖ ^ 2 ≤ ‖p n - alpha n • gradF (p n) - pStar‖ ^ 2 := by
      have hpStar_proj : GameTheory.hilbertProjection P hPne hPcomp hPconv pStar = pStar :=
        GameTheory.hilbertProjection_eq_self hPne hPcomp hPconv hpStarP
      have hlip := (GameTheory.lipschitzWith_one_hilbertProjection P hPne hPcomp hPconv).dist_le_mul
        (p n - alpha n • gradF (p n)) pStar
      simp only [NNReal.coe_one, one_mul, dist_eq_norm, hpStar_proj] at hlip
      exact sq_le_sq.mpr (by
        rw [abs_of_nonneg (norm_nonneg _), abs_of_nonneg (norm_nonneg _)]
        exact hlip)
    have hT_sq : ‖T (p n) - T pStar‖ ^ 2 ≤ ‖p n - pStar‖ ^ 2 := by
      have hlip := hT_lip.dist_le_mul (p n) pStar
      simp only [NNReal.coe_one, one_mul, dist_eq_norm] at hlip
      nlinarith [norm_nonneg (T (p n) - T pStar)]
    set u := p n - pStar - alpha n • (gradF (p n) - gStar)
    have hsplit_u : p n - alpha n • gradF (p n) - pStar = u + (-alpha n) • gStar := by
      dsimp [u]; rw [smul_sub, neg_smul]; abel
    have hnorm_u : ‖p n - alpha n • gradF (p n) - pStar‖ ^ 2 ≤
        ‖u‖ ^ 2 + 2 * alpha n * inner ℝ (-gStar) (p n - pStar - alpha n • gradF (p n)) := by
      rw [hsplit_u, norm_add_sq_real, real_inner_smul_right, norm_smul, Real.norm_eq_abs,
        mul_pow, sq_abs]
      have hinner_id : inner ℝ u gStar =
          -inner ℝ (-gStar) (p n - pStar - alpha n • gradF (p n)) +
            alpha n * inner ℝ gStar gStar := by
        have hu_eq : u = (p n - pStar - alpha n • gradF (p n)) + alpha n • gStar := by
          dsimp [u]; rw [smul_sub]; abel
        rw [hu_eq, inner_add_left, real_inner_smul_left, real_inner_comm gStar, inner_neg_left]
        ring
      rw [hinner_id, real_inner_self_eq_norm_sq]
      nlinarith [sq_nonneg (alpha n * ‖gStar‖)]
    have hu_sq : ‖u‖ ^ 2 ≤ (1 - γn) * ‖p n - pStar‖ ^ 2 := by
      have hlem := norm_sub_smul_grad_sq_le hf_sc (fun x _ ↦ hgrad x)
        (fun x _ y _ ↦ hgrad_lip x y) (hsteps.alpha_pos n).le
        (Set.mem_univ (p n)) (Set.mem_univ pStar)
      have hsub : (p n - alpha n • gradF (p n)) - (pStar - alpha n • gStar) = u := by
        dsimp [u]; rw [smul_sub]; abel
      rw [hsub] at hlem
      have hsq1 : (1 - γn) ^ 2 ≤ 1 - γn := by nlinarith [hγn_pos.le]
      calc ‖u‖ ^ 2 ≤ (1 - 2 * β * alpha n + L ^ 2 * alpha n ^ 2) * ‖p n - pStar‖ ^ 2 := hlem
        _ = (1 - γn) ^ 2 * ‖p n - pStar‖ ^ 2 := by rw [← hb.2.2.2.2]
        _ ≤ (1 - γn) * ‖p n - pStar‖ ^ 2 :=
            mul_le_mul_of_nonneg_right hsq1 (sq_nonneg _)
    have hmul_δ : lam n * (2 * alpha n * inner ℝ (-gStar) (p n - pStar - alpha n • gradF (p n))) =
        (lam n * γn) * δ n := by
      dsimp [δ]
      have hγn_eq : γn = gammaParam β L (alpha n) := rfl
      rw [← hγn_eq]
      field_simp [hγn_pos.ne']
    nlinarith
  have hnot_sum : ¬ Summable (fun m ↦ lam (m + k₀) * gammaParam β L (alpha (m + k₀))) :=
    not_summable_lam_mul_gammaParam hβ hsteps (fun m ↦ (hk₀ (m + k₀) (by omega)).2.2.1)
  have hδ_bdd_up : IsBoundedUnder (· ≤ ·) atTop (fun m ↦ δ (m + k₀)) :=
    ⟨D_max, Filter.eventually_atTop.mpr ⟨0, fun m _ ↦ (abs_le.mp (hD_max (m + k₀) (by omega))).2⟩⟩
  have hδ_bdd_dn : IsBoundedUnder (· ≥ ·) atTop (fun m ↦ δ (m + k₀)) :=
    ⟨-D_max, Filter.eventually_atTop.mpr ⟨0, fun m _ ↦ (abs_le.mp (hD_max (m + k₀) (by omega))).1⟩⟩
  have hδ_limsup : Filter.limsup (fun m ↦ δ (m + k₀)) atTop ≤ 0 := by
    by_contra hgt
    push Not at hgt
    set L₀ := Filter.limsup (fun m ↦ δ (m + k₀)) atTop
    have hfreq : ∀ j N : ℕ, ∃ m ≥ N, |δ (m + k₀) - L₀| < 1 / ((j : ℝ) + 1) := by
      intro j N
      have hpos : (0 : ℝ) < 1 / ((j : ℝ) + 1) := Nat.one_div_pos_of_nat
      have hev_up : ∀ᶠ m in atTop, δ (m + k₀) < L₀ + 1 / ((j : ℝ) + 1) :=
        eventually_lt_of_limsup_lt (by linarith) hδ_bdd_up
      have hfr_dn : ∃ᶠ m in atTop, L₀ - 1 / ((j : ℝ) + 1) < δ (m + k₀) :=
        frequently_lt_of_lt_limsup hδ_bdd_dn.isCoboundedUnder_le (by linarith)
      have hfr_both := hfr_dn.and_eventually (hev_up.and (Filter.eventually_ge_atTop N))
      rw [Filter.frequently_atTop] at hfr_both
      obtain ⟨m, hmN, hdn, hup, hmN'⟩ := hfr_both N
      exact ⟨m, hmN', abs_lt.mpr ⟨by linarith, by linarith⟩⟩
    let ψ : ℕ → ℕ := Nat.rec (Classical.choose (hfreq 0 0))
      (fun j prev ↦ Classical.choose (hfreq (j + 1) (prev + 1)))
    have hψ_mono : StrictMono ψ := strictMono_nat_of_lt_succ fun j ↦ by
      have hspec := (Classical.choose_spec (hfreq (j + 1) (ψ j + 1))).1
      change ψ j + 1 ≤ ψ (j + 1) at hspec
      omega
    have hψ_lim : Tendsto (fun j ↦ δ (ψ j + k₀)) atTop (𝓝 L₀) := by
      rw [Metric.tendsto_atTop]
      intro ε hε
      obtain ⟨J, hJ⟩ := exists_nat_gt (1 / ε)
      refine ⟨J, fun j hj ↦ ?_⟩
      have hspec := (Classical.choose_spec (hfreq j (if j = 0 then 0 else ψ (j - 1) + 1))).2
      have hψ_eq : ψ j = Classical.choose (hfreq j (if j = 0 then 0 else ψ (j - 1) + 1)) := by
        cases j <;> rfl
      rw [← hψ_eq] at hspec
      rw [Real.dist_eq]
      have hj_pos : (0 : ℝ) < (j : ℝ) + 1 := by positivity
      have h1 : 1 / ((j : ℝ) + 1) < ε := by
        rw [div_lt_iff₀ hj_pos]
        rw [div_lt_iff₀ hε] at hJ
        have hj_cast : (J : ℝ) ≤ (j : ℝ) := Nat.cast_le.mpr hj
        nlinarith
      exact hspec.trans h1
    have hball : ∀ j, p (ψ j + k₀) ∈ Metric.closedBall (0 : E) R := fun j ↦ by
      rw [Metric.mem_closedBall, dist_zero_right]
      exact hR (ψ j + k₀)
    obtain ⟨pbar, _, θ, hθ_mono, hpbar_lim⟩ :=
      (isCompact_closedBall (0 : E) R).tendsto_subseq hball
    let φ : ℕ → ℕ := fun r ↦ ψ (θ r) + k₀
    have hφ_mono : StrictMono φ := fun a b hab ↦ by
      dsimp [φ]; exact Nat.add_lt_add_right (hψ_mono (hθ_mono hab)) k₀
    have hpbar_fix : pbar ∈ Function.fixedPoints T :=
      step2_subseq_limit_mem_fixedPoints P hPne hPcomp hPconv hβ hL hT_lip hf_sc
        hgrad hgrad_lip hsteps hbop hpStarP hφ_mono hpbar_lim
    have hδ_φ_lim :
        Tendsto (fun r ↦ δ (φ r)) atTop (𝓝 ((2 / β) * inner ℝ (-gStar) (pbar - pStar))) := by
      have hrat_φ := hratio_lim.comp hφ_mono.tendsto_atTop
      have hal_φ := hsteps.alpha_tendsto.comp hφ_mono.tendsto_atTop
      have hpert_norm : Tendsto (fun r ↦ ‖alpha (φ r) • gradF (p (φ r))‖) atTop (𝓝 0) := by
        have hb0 : ∀ r, 0 ≤ ‖alpha (φ r) • gradF (p (φ r))‖ ∧
            ‖alpha (φ r) • gradF (p (φ r))‖ ≤ alpha (φ r) * G_max := fun r ↦ by
          refine ⟨norm_nonneg _, ?_⟩
          rw [norm_smul, Real.norm_of_nonneg (hsteps.alpha_pos (φ r)).le]
          exact mul_le_mul_of_nonneg_left (hg_bdd (φ r)) (hsteps.alpha_pos (φ r)).le
        exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds
          (by simpa using hal_φ.mul_const G_max) (fun r ↦ (hb0 r).1) (fun r ↦ (hb0 r).2)
      have hpert_vec : Tendsto (fun r ↦ alpha (φ r) • gradF (p (φ r))) atTop (𝓝 0) :=
        tendsto_zero_iff_norm_tendsto_zero.mpr hpert_norm
      have hvec_lim : Tendsto (fun r ↦ p (φ r) - pStar - alpha (φ r) • gradF (p (φ r)))
          atTop (𝓝 (pbar - pStar)) := by
        simpa using (hpbar_lim.sub tendsto_const_nhds).sub hpert_vec
      have hinner_lim :
          Tendsto (fun r ↦ inner ℝ (-gStar) (p (φ r) - pStar - alpha (φ r) • gradF (p (φ r))))
            atTop (𝓝 (inner ℝ (-gStar) (pbar - pStar))) :=
        Filter.Tendsto.inner tendsto_const_nhds hvec_lim
      have hcoef_lim : Tendsto (fun r ↦ 2 * alpha (φ r) / gammaParam β L (alpha (φ r)))
          atTop (𝓝 (2 / β)) := by
        have h2 := tendsto_const_nhds.mul hrat_φ (a := (2 : ℝ))
        have heq : (2 : ℝ) * (1 / β) = 2 / β := by ring
        rw [heq] at h2
        refine h2.congr fun r ↦ ?_
        simp only [Function.comp_def]
        ring
      exact hcoef_lim.mul hinner_lim
    have hL₀_eq : L₀ = (2 / β) * inner ℝ (-gStar) (pbar - pStar) :=
      tendsto_nhds_unique (hψ_lim.comp hθ_mono.tendsto_atTop) hδ_φ_lim
    have hopt := isBOPSol_inner_grad_nonneg hbop (convex_fixedPoints_of_nonexpansive hT_lip)
      (hgrad pStar) hpbar_fix
    rw [inner_neg_left] at hL₀_eq
    have hnonpos : (2 / β) * -inner ℝ gStar (pbar - pStar) ≤ 0 := by
      have : 0 ≤ (2 / β) * inner ℝ gStar (pbar - pStar) := mul_nonneg (by positivity) hopt
      linarith
    linarith
  have hsq_shift : Tendsto (fun m ↦ ‖p (m + k₀) - pStar‖ ^ 2) atTop (𝓝 0) := by
    refine xu_sequence_tendsto_zero (fun _ ↦ sq_nonneg _) (fun m ↦ ?_)
      (fun m ↦ mul_pos (hsteps.lam_pos (m + k₀)) (by
        have hb := hk₀ (m + k₀) (by omega)
        exact lt_of_lt_of_le (mul_pos (mul_pos (by norm_num) hβ)
          (hsteps.alpha_pos (m + k₀))) hb.2.2.1))
      (fun m ↦ by
        have hb := hk₀ (m + k₀) (by omega)
        nlinarith [hsteps.lam_pos (m + k₀), hsteps.lam_lt_one (m + k₀), hb.2.2.1])
      hnot_sum hδ_bdd_up hδ_limsup
      (by simp : Summable (fun _ : ℕ ↦ |(0 : ℝ)|))
    have hidx : m + 1 + k₀ = m + k₀ + 1 := by omega
    rw [hidx]
    exact hrec_sq m
  have hnorm_shift : Tendsto (fun m ↦ ‖p (m + k₀) - pStar‖) atTop (𝓝 0) := by
    rw [Metric.tendsto_atTop] at hsq_shift ⊢
    intro ε hε
    obtain ⟨N, hN⟩ := hsq_shift (ε ^ 2) (sq_pos_of_pos hε)
    refine ⟨N, fun m hm ↦ ?_⟩
    have h1 := hN m hm
    rw [Real.dist_eq, sub_zero, abs_of_nonneg (sq_nonneg _)] at h1
    rw [Real.dist_eq, sub_zero, abs_of_nonneg (norm_nonneg _)]
    nlinarith [norm_nonneg (p (m + k₀) - pStar)]
  rw [← tendsto_add_atTop_iff_nat k₀]
  exact tendsto_iff_norm_sub_tendsto_zero.mpr hnorm_shift

end AlgorithmAndTheorem41

section Remark41

/-- **Remark 4.1 (i)** (`\label{rm51}`, `main.tex:377`): finite termination at iteration `k`
(`p^k = q^k = p^{k+1}`) holds if and only if `p^k` both minimizes `f` over `P` and belongs to
`Fix(T)`. -/
theorem remark_4_1_termination_iff {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] (P : Set E) (hPne : P.Nonempty) (hPcomp : IsComplete P)
    (hPconv : Convex ℝ P) {T gradF : E → E} {f : E → ℝ} {lam alpha : ℕ → ℝ} {p0 : E} {k : ℕ}
    (hpkP : bilevelIterates P hPne hPcomp hPconv T gradF lam alpha p0 k ∈ P)
    (halpha : 0 < alpha k) (hlam : lam k ≠ 1)
    (hf_conv : ConvexOn ℝ P f)
    (hgrad : HasGradientAt f (gradF (bilevelIterates P hPne hPcomp hPconv T gradF lam alpha p0 k))
      (bilevelIterates P hPne hPcomp hPconv T gradF lam alpha p0 k)) :
    (bilevelIterates P hPne hPcomp hPconv T gradF lam alpha p0 k =
      bilevelQuery P hPne hPcomp hPconv gradF (alpha k)
        (bilevelIterates P hPne hPcomp hPconv T gradF lam alpha p0 k) ∧
     bilevelIterates P hPne hPcomp hPconv T gradF lam alpha p0 k =
      bilevelIterates P hPne hPcomp hPconv T gradF lam alpha p0 (k + 1)) ↔
    ((∀ y ∈ P, f (bilevelIterates P hPne hPcomp hPconv T gradF lam alpha p0 k) ≤ f y) ∧
     bilevelIterates P hPne hPcomp hPconv T gradF lam alpha p0 k ∈ Function.fixedPoints T) := by
  set pk := bilevelIterates P hPne hPcomp hPconv T gradF lam alpha p0 k
  refine ⟨fun ⟨htq, htn⟩ ↦ ?_, fun ⟨hminP, hfix⟩ ↦ ?_⟩
  · refine ⟨fun y hy ↦ ?_, ?_⟩
    · have hinner := (GameTheory.eq_hilbertProjection_iff hPne hPcomp hPconv).mp htq
      have hle0 := hinner.2 y hy
      rw [sub_sub_cancel_left, inner_neg_left, real_inner_smul_left, neg_nonpos] at hle0
      have hgrad_nn : 0 ≤ inner ℝ (gradF pk) (y - pk) :=
        (mul_nonneg_iff_of_pos_left halpha).mp hle0
      have htan := convexOn_tangent_at_le hf_conv hpkP hgrad hy
      linarith
    · rw [Function.mem_fixedPoints_iff]
      have hstep := htn
      rw [bilevelIterates_succ] at hstep
      change pk = lam k • bilevelQuery P hPne hPcomp hPconv gradF (alpha k) pk +
        (1 - lam k) • T pk at hstep
      rw [← htq] at hstep
      have h1ml : 1 - lam k ≠ 0 := sub_ne_zero.mpr hlam.symm
      have hdiff : (1 - lam k) • (pk - T pk) = 0 := by
        rw [smul_sub, sub_smul, one_smul]
        exact sub_eq_zero.mpr (eq_sub_of_add_eq' hstep.symm).symm
      exact (sub_eq_zero.mp ((smul_eq_zero.mp hdiff).resolve_left h1ml)).symm
  · have hq_eq : pk = bilevelQuery P hPne hPcomp hPconv gradF (alpha k) pk := by
      apply (GameTheory.eq_hilbertProjection_iff hPne hPcomp hPconv).mpr
      refine ⟨hpkP, fun y hy ↦ ?_⟩
      rw [sub_sub_cancel_left, inner_neg_left, real_inner_smul_left, neg_nonpos]
      exact mul_nonneg halpha.le
        (inner_grad_nonneg_of_convex_argmin hPconv hpkP hgrad hminP hy)
    refine ⟨hq_eq, ?_⟩
    have hsucc : bilevelIterates P hPne hPcomp hPconv T gradF lam alpha p0 (k + 1) =
        lam k • bilevelQuery P hPne hPcomp hPconv gradF (alpha k) pk + (1 - lam k) • T pk := rfl
    rw [hsucc]
    change pk = _
    rw [← hq_eq, Function.mem_fixedPoints_iff.mp hfix, ← add_smul, add_sub_cancel, one_smul]

/-- **Remark 4.1 (ii)** (`\label{rm51}`, `main.tex:379–385`): closed-form coordinatewise metric
projection onto the nonnegative orthant `P = ℝⁿ₊`. -/
theorem remark_4_1_proj_nonnegOrthant {n : ℕ} (z : EuclideanSpace ℝ (Fin n)) (j : Fin n) :
    (GameTheory.hilbertProjection (nonnegOrthant n) (nonnegOrthant_nonempty n)
      (isClosed_nonnegOrthant n).isComplete (convex_nonnegOrthant n) z) j = max (z j) 0 := by
  let pProj : EuclideanSpace ℝ (Fin n) := WithLp.toLp 2 (fun i ↦ max (z i) 0)
  have heq : pProj = GameTheory.hilbertProjection (nonnegOrthant n) (nonnegOrthant_nonempty n)
      (isClosed_nonnegOrthant n).isComplete (convex_nonnegOrthant n) z := by
    apply (GameTheory.eq_hilbertProjection_iff (nonnegOrthant_nonempty n)
      (isClosed_nonnegOrthant n).isComplete (convex_nonnegOrthant n)).mpr
    refine ⟨fun i ↦ le_max_right (z i) 0, fun y hy ↦ ?_⟩
    rw [PiLp.inner_apply]
    refine Finset.sum_nonpos fun i _ ↦ ?_
    simp only [PiLp.sub_apply, pProj, RCLike.inner_apply, conj_trivial]
    rcases le_total 0 (z i) with hzi | hzi
    · rw [max_eq_left hzi, sub_self, mul_zero]
    · rw [max_eq_right hzi, sub_zero, sub_zero]
      exact mul_nonpos_of_nonneg_of_nonpos (hy i) hzi
  rw [← heq]

/-- **Remark 4.1 (iii)** (`\label{rm51}`, `main.tex:386–394`): closed-form coordinatewise metric
projection onto a rectangle `P = [a, b]`. -/
theorem remark_4_1_proj_box {n : ℕ} {a b : EuclideanSpace ℝ (Fin n)} (hab : ∀ i, a i ≤ b i)
    (z : EuclideanSpace ℝ (Fin n)) (j : Fin n) :
    (GameTheory.hilbertProjection (boxSet a b) (boxSet_nonempty hab)
      (isClosed_boxSet a b).isComplete (convex_boxSet a b) z) j =
      max (a j) (min (z j) (b j)) := by
  let pProj : EuclideanSpace ℝ (Fin n) := WithLp.toLp 2 (fun i ↦ max (a i) (min (z i) (b i)))
  have heq : pProj = GameTheory.hilbertProjection (boxSet a b) (boxSet_nonempty hab)
      (isClosed_boxSet a b).isComplete (convex_boxSet a b) z := by
    apply (GameTheory.eq_hilbertProjection_iff (boxSet_nonempty hab)
      (isClosed_boxSet a b).isComplete (convex_boxSet a b)).mpr
    refine ⟨fun i ↦ ⟨le_max_left _ _, max_le (hab i) (min_le_right _ _)⟩, fun y hy ↦ ?_⟩
    rw [PiLp.inner_apply]
    refine Finset.sum_nonpos fun i _ ↦ ?_
    simp only [PiLp.sub_apply, pProj, RCLike.inner_apply, conj_trivial]
    rcases lt_trichotomy (z i) (a i) with hlt | heq_a | hgt_a
    · have hmin : min (z i) (b i) = z i := min_eq_left (hlt.le.trans (hab i))
      rw [hmin, max_eq_left hlt.le]
      exact mul_nonpos_of_nonneg_of_nonpos (sub_nonneg.mpr (hy i).1) (sub_nonpos.mpr hlt.le)
    · rw [heq_a]
      have hmin : min (a i) (b i) = a i := min_eq_left (hab i)
      rw [hmin, max_self, sub_self, mul_zero]
    · rcases le_total (z i) (b i) with hle_b | hgt_b
      · rw [min_eq_left hle_b, max_eq_right hgt_a.le, sub_self, mul_zero]
      · rw [min_eq_right hgt_b, max_eq_right (hab i)]
        exact mul_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr (hy i).2) (sub_nonneg.mpr hgt_b)
  rw [← heq]

end Remark41

end Papers.arxiv_2412_18114
