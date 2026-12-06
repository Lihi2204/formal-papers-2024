module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Sarah Chehade, Andrea Delgado, Shuzhou
   Wang, Zhenhua Wang, "Error estimates and higher order Trotter product formulas in
   Jordan-Banach algebras", arXiv:2412.20604, https://arxiv.org/abs/2412.20604, DOI:
   https://doi.org/10.1016/j.laa.2025.10.032. Original paper copyright (c) 2026 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2412_20604.Defs
public import PaperLib.Analysis.JordanBanach.ExponentialCalculus

import Mathlib.Analysis.Analytic.Constructions
import Mathlib.Analysis.Normed.Algebra.Exponential
import Mathlib.Analysis.SpecialFunctions.Exponential

/-!
# Entire Power Series, Normalized Majorizations, and Analyticity of Trotter Approximants

One-dimensional formal power series infrastructure, normalized exponential coefficient
majorizations (valid without assuming `‖(1 : A)‖ ≤ 1`), unconditional multiplication-operator norm
bounds, and global analyticity for all Jordan–Trotter product approximants of
Chehade, Delgado, S. Wang, and Z. Wang (`arXiv:2412.20604`):

1. **Entire 1D power series (`oneDimSeries`, `HasEntireCoeffSeries`)**: bridges coefficient
   sequences `a : ℕ → E` to `HasFPowerSeriesOnBall f (oneDimSeries 𝕜 a) 0 ⊤` and `AnalyticAt`,
   closed under addition, subtraction, scalar multiplication, argument scaling, nonassociative
   Cauchy products, `CommJordan.jordanTriple`, and `CommJordan.quadOp`.
2. **Normalized exponential majorization (`IsNormalizedExpMajorized`)**: tracks `a 0 = 1`,
   `1 ≤ M`, `0 ≤ r`, and `‖a n‖ ≤ M * (r ^ n / n !)` for `n ≥ 1`, yielding Taylor remainder bounds
   `‖f t - ∑ k ∈ range N, t ^ k • a k‖ ≤ M * ((‖t‖ * r) ^ N / N !) * exp(‖t‖ * r)` (`N ≥ 1`) and
   `‖f t - 1‖ ≤ M * (exp(‖t‖ * r) - 1)` without requiring `‖(1 : A)‖ ≤ 1`.
3. **Trotter coefficient series, majorizations, and `mulLeftCLM` bounds**: establishes entire
   expansions and majorizations for `trotterTarget`, `trotterJ2`, `trotterQS2Prefix`, `trotterQS2`,
   `trotterS2`, `trotterJ2Pair`, `trotterS2Pair`, and `trotterS2Tilde`, plus unconditional operator
   norm bounds `norm_mulLeftCLM_trotterTarget_le` and `norm_mulLeftCLM_trotterJ2_le`.
4. **Global analyticity**: proves `AnalyticAt` everywhere on `𝕜` for all base approximants and
   recursively constructed `nonsymmTrotter` and `symmTrotter` families.

## Main declarations

* `Papers.arxiv_2412_20604.oneDimSeries`, `Papers.arxiv_2412_20604.HasEntireCoeffSeries`,
  `Papers.arxiv_2412_20604.IsNormalizedExpMajorized`
* `Papers.arxiv_2412_20604.trotterTargetCoeff`, `Papers.arxiv_2412_20604.trotterJ2Coeff`,
  `Papers.arxiv_2412_20604.trotterQS2PrefixCoeff`, `Papers.arxiv_2412_20604.trotterQS2Coeff`,
  `Papers.arxiv_2412_20604.trotterS2Coeff`, `Papers.arxiv_2412_20604.trotterJ2PairCoeff`,
  `Papers.arxiv_2412_20604.trotterS2PairCoeff`, `Papers.arxiv_2412_20604.trotterS2TildeCoeff`
* `Papers.arxiv_2412_20604.norm_mulLeftCLM_trotterTarget_le`,
  `Papers.arxiv_2412_20604.norm_mulLeftCLM_trotterJ2_le`
* `Papers.arxiv_2412_20604.analyticAt_trotterTarget`,
  `Papers.arxiv_2412_20604.analyticAt_trotterJ2`,
  `Papers.arxiv_2412_20604.analyticAt_trotterS2`,
  `Papers.arxiv_2412_20604.analyticAt_trotterQS2`,
  `Papers.arxiv_2412_20604.analyticAt_nonsymmTrotter`,
  `Papers.arxiv_2412_20604.analyticAt_symmTrotter`

## Source correspondence

* `main_20251030.tex` (`arXiv:2412.20604`):
  - `\label{ineq:E-T2:error}`, `\label{eqt:notion:W1}` —
    `hasEntireCoeffSeries_trotterTarget`, `hasEntireCoeffSeries_trotterJ2`,
    `isNormalizedExpMajorized_trotterQS2Prefix`, `isNormalizedExpMajorized_trotterS2`
  - `\label{inqt:T3o}`, `\label{inqt:tT3s}` —
    `isNormalizedExpMajorized_trotterJ2Pair`, `isNormalizedExpMajorized_trotterS2Pair`,
    `isNormalizedExpMajorized_trotterS2Tilde`
  - `\label{eqt:taylor:qn-1}`, `\label{eqt:taylor:smqn-1}` — `analyticAt_nonsymmTrotter`,
    `analyticAt_symmTrotter`

## Formalization Notes

None in this module.
-/

public section

noncomputable section

open Finset Filter Topology PaperLib PaperLib.JordanBanach PaperLib.CommJordan
open JordanBanach CommJordan ContinuousMultilinearMap
open scoped Nat NNReal ENNReal

namespace Papers.arxiv_2412_20604

/-! ### 1. One-Dimensional Entire Power Series -/

/-- One-dimensional formal multilinear series `t ↦ ∑' n, t ^ n • a n` determined by `a : ℕ → E`. -/
def oneDimSeries (𝕜 : Type*) {E : Type*} [NontriviallyNormedField 𝕜]
    [NormedAddCommGroup E] [NormedSpace 𝕜 E] (a : ℕ → E) : FormalMultilinearSeries 𝕜 𝕜 E :=
  fun n ↦ ContinuousMultilinearMap.mkPiRing 𝕜 (Fin n) (a n)

theorem oneDimSeries_apply (𝕜 : Type*) {E : Type*} [NontriviallyNormedField 𝕜]
    [NormedAddCommGroup E] [NormedSpace 𝕜 E] (a : ℕ → E) (n : ℕ) (t : 𝕜) :
    oneDimSeries 𝕜 a n (fun _ ↦ t) = t ^ n • a n := by
  simp [oneDimSeries]

@[simp]
theorem oneDimSeries_coeff (𝕜 : Type*) {E : Type*} [NontriviallyNormedField 𝕜]
    [NormedAddCommGroup E] [NormedSpace 𝕜 E] (a : ℕ → E) (n : ℕ) :
    (oneDimSeries 𝕜 a).coeff n = a n := by
  simp [FormalMultilinearSeries.coeff, oneDimSeries]

theorem oneDimSeries_norm (𝕜 : Type*) {E : Type*} [NontriviallyNormedField 𝕜]
    [NormedAddCommGroup E] [NormedSpace 𝕜 E] (a : ℕ → E) (n : ℕ) :
    ‖oneDimSeries 𝕜 a n‖ = ‖a n‖ :=
  norm_mkPiRing (a n)

@[simp]
theorem oneDimSeries_partialSum (𝕜 : Type*) {E : Type*} [NontriviallyNormedField 𝕜]
    [NormedAddCommGroup E] [NormedSpace 𝕜 E] (a : ℕ → E) (N : ℕ) (t : 𝕜) :
    (oneDimSeries 𝕜 a).partialSum N t = ∑ n ∈ range N, t ^ n • a n := by
  simp [FormalMultilinearSeries.partialSum]

/-- Predicate asserting that `f : 𝕜 → E` admits an everywhere absolutely convergent 1D power series
expansion with coefficients `a : ℕ → E`. -/
def HasEntireCoeffSeries (𝕜 : Type*) {E : Type*} [NontriviallyNormedField 𝕜]
    [NormedAddCommGroup E] [NormedSpace 𝕜 E] (f : 𝕜 → E) (a : ℕ → E) : Prop :=
  ∀ t : 𝕜, Summable (fun n ↦ ‖t ^ n • a n‖) ∧ HasSum (fun n ↦ t ^ n • a n) (f t)

namespace HasEntireCoeffSeries

variable {𝕜 E : Type*} [NontriviallyNormedField 𝕜] [NormedAddCommGroup E] [NormedSpace 𝕜 E]
  {f g : 𝕜 → E} {a b : ℕ → E}

/-- Radius of convergence of `oneDimSeries 𝕜 a` is `⊤` whenever `HasEntireCoeffSeries 𝕜 f a`. -/
theorem radius_eq_top (hf : HasEntireCoeffSeries 𝕜 f a) : (oneDimSeries 𝕜 a).radius = ⊤ := by
  by_contra hlt
  obtain ⟨t, ht⟩ := NormedField.exists_lt_norm 𝕜 ((oneDimSeries 𝕜 a).radius.toNNReal : ℝ)
  have hrad : ((‖t‖₊ : ℝ≥0) : ℝ≥0∞) ≤ (oneDimSeries 𝕜 a).radius := by
    refine (oneDimSeries 𝕜 a).le_radius_of_summable_norm ((hf t).1.congr fun n ↦ ?_)
    rw [oneDimSeries_norm, norm_smul, norm_pow, mul_comm, coe_nnNorm]
  have hr_lt : (oneDimSeries 𝕜 a).radius < ‖t‖₊ := by
    calc
      (oneDimSeries 𝕜 a).radius = ((oneDimSeries 𝕜 a).radius.toNNReal : ℝ≥0∞) :=
        (ENNReal.coe_toNNReal hlt).symm
      _ < (‖t‖₊ : ℝ≥0∞) := ENNReal.coe_lt_coe.mpr (by exact_mod_cast ht)
  exact not_le_of_gt hr_lt hrad

/-- Global `HasFPowerSeriesOnBall` on radius `⊤` around `0`. -/
theorem hasFPowerSeriesOnBall (hf : HasEntireCoeffSeries 𝕜 f a) :
    HasFPowerSeriesOnBall f (oneDimSeries 𝕜 a) 0 ⊤ where
  r_le := hf.radius_eq_top.symm.le
  r_pos := WithTop.top_pos
  hasSum {t} _ := by simpa only [zero_add, oneDimSeries_apply] using (hf t).2

/-- Local power series expansion at `0`. -/
theorem hasFPowerSeriesAt (hf : HasEntireCoeffSeries 𝕜 f a) :
    HasFPowerSeriesAt f (oneDimSeries 𝕜 a) 0 :=
  ⟨⊤, hf.hasFPowerSeriesOnBall⟩

/-- Analyticity everywhere on `𝕜` in a complete space. -/
theorem analyticAt [CompleteSpace E] (hf : HasEntireCoeffSeries 𝕜 f a) (t : 𝕜) :
    AnalyticAt 𝕜 f t :=
  hf.hasFPowerSeriesOnBall.analyticAt_of_mem (Metric.mem_eball.mpr (edist_lt_top t 0))

/-- Addition closure for `HasEntireCoeffSeries`. -/
theorem add (hf : HasEntireCoeffSeries 𝕜 f a) (hg : HasEntireCoeffSeries 𝕜 g b) :
    HasEntireCoeffSeries 𝕜 (fun t ↦ f t + g t) (fun n ↦ a n + b n) := fun t ↦ by
  refine ⟨((hf t).1.add (hg t).1).of_nonneg_of_le (fun _ ↦ norm_nonneg _) (fun n ↦ ?_), ?_⟩
  · rw [smul_add]; exact norm_add_le _ _
  · simpa only [smul_add] using (hf t).2.add (hg t).2

/-- Negation closure for `HasEntireCoeffSeries`. -/
theorem neg (hf : HasEntireCoeffSeries 𝕜 f a) :
    HasEntireCoeffSeries 𝕜 (fun t ↦ -f t) (fun n ↦ -a n) := fun t ↦
  ⟨(hf t).1.congr (fun _ ↦ by simp), by simpa only [smul_neg] using (hf t).2.neg⟩

/-- Subtraction closure for `HasEntireCoeffSeries`. -/
theorem sub (hf : HasEntireCoeffSeries 𝕜 f a) (hg : HasEntireCoeffSeries 𝕜 g b) :
    HasEntireCoeffSeries 𝕜 (fun t ↦ f t - g t) (fun n ↦ a n - b n) := by
  simpa only [sub_eq_add_neg] using hf.add hg.neg

/-- Scalar multiple closure for `HasEntireCoeffSeries`. -/
theorem const_smul (hf : HasEntireCoeffSeries 𝕜 f a) (c : 𝕜) :
    HasEntireCoeffSeries 𝕜 (fun t ↦ c • f t) (fun n ↦ c • a n) := fun t ↦ by
  refine ⟨((hf t).1.mul_left ‖c‖).of_nonneg_of_le (fun _ ↦ norm_nonneg _) (fun _ ↦ ?_), ?_⟩
  · rw [smul_comm, norm_smul]
  · simpa only [smul_comm c (t ^ _)] using (hf t).2.const_smul c

end HasEntireCoeffSeries

section JordanSeriesOps

variable {𝕜 A : Type*} [RCLike 𝕜] [JordanBanachAlgebra 𝕜 A]

private lemma unitalMulPow_smul_eq (t : 𝕜) (x : A) (n : ℕ) :
    unitalMulPow (t • x) n = t ^ n • unitalMulPow x n := by
  induction n with
  | zero => simp
  | succ n ih =>
    have hstep : ∀ y : A, unitalMulPow y (n + 1) = y * unitalMulPow y n := fun y ↦ by
      rw [add_comm, JordanBanach.unitalMulPow_add, unitalMulPow_one]
    rw [hstep, hstep, ih, smul_mul_smul_comm, pow_succ']

/-- Entire coefficient series expansion `t ↦ JordanBanach.exp 𝕜 (t • x)`. -/
theorem hasEntireCoeffSeries_exp_smul (x : A) :
    HasEntireCoeffSeries 𝕜 (fun t : 𝕜 ↦ JordanBanach.exp 𝕜 (t • x))
      (JordanBanach.expTerm 𝕜 x) := fun t ↦ by
  have hpow : ∀ n : ℕ, t ^ n • JordanBanach.expTerm 𝕜 x n =
      JordanBanach.expTerm 𝕜 (t • x) n := fun n ↦ by
    rw [JordanBanach.expTerm_def, JordanBanach.expTerm_def, unitalMulPow_smul_eq, smul_smul,
      smul_smul, mul_comm (t ^ n)]
  simp_rw [hpow]
  exact ⟨JordanBanach.summable_norm_expTerm 𝕜 (t • x), JordanBanach.hasSum_exp 𝕜 (t • x)⟩

/-- Cauchy product coefficient sequence `∑ k ∈ range (n + 1), a k * b (n - k)`. -/
@[expose] def cauchyMulCoeff {J : Type*} [Mul J] [AddCommMonoid J] (a b : ℕ → J) (n : ℕ) : J :=
  ∑ k ∈ range (n + 1), a k * b (n - k)

theorem cauchyMulCoeff_def {J : Type*} [Mul J] [AddCommMonoid J] (a b : ℕ → J) (n : ℕ) :
    cauchyMulCoeff a b n = ∑ k ∈ range (n + 1), a k * b (n - k) := rfl

/-- Jordan triple Cauchy coefficient sequence. -/
@[expose] def jordanTripleCoeff {J : Type*} [NonUnitalNonAssocRing J] (a b c : ℕ → J) (n : ℕ) : J :=
  cauchyMulCoeff (cauchyMulCoeff a b) c n + cauchyMulCoeff (cauchyMulCoeff b c) a n -
    cauchyMulCoeff (cauchyMulCoeff a c) b n

theorem jordanTripleCoeff_def {J : Type*} [NonUnitalNonAssocRing J] (a b c : ℕ → J) (n : ℕ) :
    jordanTripleCoeff a b c n =
      cauchyMulCoeff (cauchyMulCoeff a b) c n + cauchyMulCoeff (cauchyMulCoeff b c) a n -
        cauchyMulCoeff (cauchyMulCoeff a c) b n := rfl

/-- Quadratic-operator Cauchy coefficient sequence. -/
@[expose] def quadOpCoeff (𝕜 : Type*) {J : Type*} [CommRing 𝕜] [NonUnitalNonAssocRing J]
    [Module 𝕜 J] (a c : ℕ → J) (n : ℕ) : J :=
  (2 : 𝕜) • cauchyMulCoeff a (cauchyMulCoeff a c) n - cauchyMulCoeff (cauchyMulCoeff a a) c n

theorem quadOpCoeff_def (𝕜 : Type*) {J : Type*} [CommRing 𝕜] [NonUnitalNonAssocRing J]
    [Module 𝕜 J] (a c : ℕ → J) (n : ℕ) :
    quadOpCoeff 𝕜 a c n =
      (2 : 𝕜) • cauchyMulCoeff a (cauchyMulCoeff a c) n -
        cauchyMulCoeff (cauchyMulCoeff a a) c n := rfl

theorem quadOpCoeff_eq_jordanTripleCoeff (𝕜 : Type*) {J : Type*} [CommRing 𝕜]
    [NonUnitalNonAssocCommRing J] [Module 𝕜 J] (a c : ℕ → J) (n : ℕ) :
    quadOpCoeff 𝕜 a c n = jordanTripleCoeff a c a n := by
  have hcomm : ∀ (u v : ℕ → J) (m : ℕ),
      cauchyMulCoeff u v m = cauchyMulCoeff v u m := fun u v m ↦ by
    rw [cauchyMulCoeff_def, cauchyMulCoeff_def, ← Finset.sum_flip]
    refine Finset.sum_congr rfl fun k hk ↦ ?_
    rw [Nat.sub_sub_self (Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)), mul_comm]
  have h1 : cauchyMulCoeff (cauchyMulCoeff a c) a n = cauchyMulCoeff a (cauchyMulCoeff a c) n :=
    hcomm _ _ n
  have h2 : cauchyMulCoeff (cauchyMulCoeff c a) a n = cauchyMulCoeff a (cauchyMulCoeff a c) n := by
    rw [show cauchyMulCoeff c a = cauchyMulCoeff a c from funext (hcomm c a), h1]
  rw [quadOpCoeff_def, jordanTripleCoeff_def, h1, h2, two_smul]

/-- Bilinear nonassociative product closure of `HasEntireCoeffSeries`. -/
theorem HasEntireCoeffSeries.mul {f g : 𝕜 → A} {a b : ℕ → A}
    (hf : HasEntireCoeffSeries 𝕜 f a) (hg : HasEntireCoeffSeries 𝕜 g b) :
    HasEntireCoeffSeries 𝕜 (fun t ↦ f t * g t) (cauchyMulCoeff a b) := fun t ↦ by
  let ft : ℕ → A := fun n ↦ t ^ n • a n
  let gt : ℕ → A := fun n ↦ t ^ n • b n
  have hca : (∑' n, ft n) * (∑' n, gt n) = ∑' p, JordanBanach.cauchyMul ft gt p :=
    JordanBanach.tsum_mul_tsum_eq_tsum_cauchyMul (𝕜 := 𝕜) (hf t).1 (hg t).1
  rw [(hf t).2.tsum_eq, (hg t).2.tsum_eq] at hca
  have hterm : ∀ n : ℕ, t ^ n • cauchyMulCoeff a b n = JordanBanach.cauchyMul ft gt n := fun n ↦ by
    rw [JordanBanach.cauchyMul_eq_sum_range, cauchyMulCoeff_def, Finset.smul_sum]
    refine Finset.sum_congr rfl fun k hk ↦ ?_
    have hk_le : k ≤ n := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
    dsimp only [ft, gt]
    rw [smul_mul_smul_comm, ← pow_add, Nat.add_sub_of_le hk_le]
  have hsumm : Summable fun n ↦ ‖t ^ n • cauchyMulCoeff a b n‖ :=
    (JordanBanach.summable_norm_cauchyMul (𝕜 := 𝕜) (hf t).1 (hg t).1).congr fun n ↦ by rw [hterm]
  have hhas : HasSum (fun n ↦ t ^ n • cauchyMulCoeff a b n) (f t * g t) := by
    rw [hca]
    have hs0 : HasSum (JordanBanach.cauchyMul ft gt) (∑' p, JordanBanach.cauchyMul ft gt p) :=
      (JordanBanach.summable_norm_cauchyMul (𝕜 := 𝕜) (hf t).1 (hg t).1).of_norm.hasSum
    exact hs0.congr_fun fun n ↦ hterm n
  exact ⟨hsumm, hhas⟩

/-- Jordan triple product closure of `HasEntireCoeffSeries`. -/
theorem HasEntireCoeffSeries.jordanTriple {f g h : 𝕜 → A} {a b c : ℕ → A}
    (hf : HasEntireCoeffSeries 𝕜 f a) (hg : HasEntireCoeffSeries 𝕜 g b)
    (hh : HasEntireCoeffSeries 𝕜 h c) :
    HasEntireCoeffSeries 𝕜 (fun t ↦ CommJordan.jordanTriple (f t) (g t) (h t))
      (jordanTripleCoeff a b c) := by
  have hj : jordanTripleCoeff a b c =
      fun n ↦ cauchyMulCoeff (cauchyMulCoeff a b) c n +
        cauchyMulCoeff (cauchyMulCoeff b c) a n -
        cauchyMulCoeff (cauchyMulCoeff a c) b n := funext (jordanTripleCoeff_def a b c)
  have hfct : (fun t ↦ CommJordan.jordanTriple (f t) (g t) (h t)) =
      fun t ↦ f t * g t * h t + g t * h t * f t - f t * h t * g t :=
    funext fun t ↦ CommJordan.jordanTriple_apply (f t) (g t) (h t)
  rw [hj, hfct]
  exact (((hf.mul hg).mul hh).add ((hg.mul hh).mul hf)).sub ((hf.mul hh).mul hg)

/-- Quadratic operator closure of `HasEntireCoeffSeries`. -/
theorem HasEntireCoeffSeries.quadOp {f h : 𝕜 → A} {a c : ℕ → A}
    (hf : HasEntireCoeffSeries 𝕜 f a) (hh : HasEntireCoeffSeries 𝕜 h c) :
    HasEntireCoeffSeries 𝕜 (fun t ↦ CommJordan.quadOp 𝕜 (f t) (h t))
      (quadOpCoeff 𝕜 a c) := by
  have hq : quadOpCoeff 𝕜 a c =
      fun n ↦ (2 : 𝕜) • cauchyMulCoeff a (cauchyMulCoeff a c) n -
        cauchyMulCoeff (cauchyMulCoeff a a) c n := funext (quadOpCoeff_def 𝕜 a c)
  have hfct : (fun t ↦ CommJordan.quadOp 𝕜 (f t) (h t)) =
      fun t ↦ (2 : 𝕜) • (f t * (f t * h t)) - f t * f t * h t :=
    funext fun t ↦ CommJordan.quadOp_apply 𝕜 (f t) (h t)
  rw [hq, hfct]
  exact ((hf.mul (hf.mul hh)).const_smul (2 : 𝕜)).sub ((hf.mul hf).mul hh)

end JordanSeriesOps

/-! ### 2. Normalized Exponential Majorization Without Unit-Norm Assumptions -/

/-- Coefficient majorization predicate `a 0 = 1`, `1 ≤ M`, `0 ≤ r`, and
`‖a n‖ ≤ M * (r ^ n / n !)` for all `n ≥ 1` (valid even when `‖(1 : E)‖ > 1`). -/
def IsNormalizedExpMajorized {E : Type*} [One E] [Norm E] (a : ℕ → E) (M r : ℝ) : Prop :=
  a 0 = 1 ∧ 1 ≤ M ∧ 0 ≤ r ∧ ∀ n : ℕ, 1 ≤ n → ‖a n‖ ≤ M * (r ^ n / n !)

namespace IsNormalizedExpMajorized

/-- Exponential terms `JordanBanach.expTerm 𝕜 x` satisfy `IsNormalizedExpMajorized` with `M = 1`
and `r = ‖x‖`. -/
theorem exp (𝕜 : Type*) {A : Type*} [RCLike 𝕜] [JordanBanachAlgebra 𝕜 A] (x : A) :
    IsNormalizedExpMajorized (JordanBanach.expTerm 𝕜 x) 1 ‖x‖ := by
  refine ⟨by simp, le_rfl, norm_nonneg x, fun n hn ↦ ?_⟩
  rw [one_mul]
  exact JordanBanach.norm_expTerm_le_of_pos 𝕜 x hn

/-- Cauchy product closure of `IsNormalizedExpMajorized` with multiplicative constant `M₁ * M₂`
and additive radius `r₁ + r₂`, without requiring `‖(1 : A)‖ ≤ 1`. -/
theorem mul (𝕜 : Type*) {A : Type*} [RCLike 𝕜] [JordanBanachAlgebra 𝕜 A]
    {a b : ℕ → A} {M₁ M₂ r₁ r₂ : ℝ}
    (ha : IsNormalizedExpMajorized a M₁ r₁) (hb : IsNormalizedExpMajorized b M₂ r₂) :
    IsNormalizedExpMajorized (cauchyMulCoeff a b) (M₁ * M₂) (r₁ + r₂) := by
  rcases ha with ⟨ha0, hM1, hr1, hba⟩
  rcases hb with ⟨hb0, hM2, hr2, hbb⟩
  refine ⟨by simp [cauchyMulCoeff_def, ha0, hb0], one_le_mul_of_one_le_of_one_le hM1 hM2,
    add_nonneg hr1 hr2, fun n hn ↦ ?_⟩
  have hterm : ∀ k ∈ range (n + 1),
      ‖a k * b (n - k)‖ ≤
        (M₁ * M₂) * ((n ! : ℝ)⁻¹ * ((n.choose k : ℝ) * r₁ ^ k * r₂ ^ (n - k))) := fun k hk ↦ by
    have hk_le : k ≤ n := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
    have hcoeff : (r₁ ^ k / (k ! : ℝ)) * (r₂ ^ (n - k) / ((n - k)! : ℝ)) =
        (n ! : ℝ)⁻¹ * ((n.choose k : ℝ) * r₁ ^ k * r₂ ^ (n - k)) := by
      have hch0 : (n.choose k : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.choose_pos hk_le).ne'
      have hn0 : (n ! : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero n)
      have hk0 : (k ! : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero k)
      have hnk0 : ((n - k)! : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero (n - k))
      have hfac : (n.choose k : ℝ) * (k ! : ℝ) * ((n - k)! : ℝ) = (n ! : ℝ) := by
        exact_mod_cast Nat.choose_mul_factorial_mul_factorial hk_le
      rw [← hfac]
      field_simp [hch0, hn0, hk0, hnk0]
    rcases eq_or_lt_of_le (Nat.zero_le k) with rfl | hk_pos
    · rw [ha0, one_mul, Nat.sub_zero, pow_zero, Nat.choose_zero_right, Nat.cast_one, one_mul,
        one_mul, ← div_eq_inv_mul]
      calc
        ‖b n‖ ≤ M₂ * (r₂ ^ n / n !) := hbb n hn
        _ = 1 * (M₂ * (r₂ ^ n / n !)) := (one_mul _).symm
        _ ≤ M₁ * (M₂ * (r₂ ^ n / n !)) := mul_le_mul_of_nonneg_right hM1 (by positivity)
        _ = M₁ * M₂ * (r₂ ^ n / n !) := by ring
    · rcases eq_or_lt_of_le hk_le with rfl | hk_lt
      · rw [Nat.sub_self, hb0, mul_one, pow_zero, Nat.choose_self, Nat.cast_one, mul_one,
          one_mul, ← div_eq_inv_mul]
        calc
          ‖a k‖ ≤ M₁ * (r₁ ^ k / k !) := hba k hk_pos
          _ = M₁ * 1 * (r₁ ^ k / k !) := by ring
          _ ≤ M₁ * M₂ * (r₁ ^ k / k !) := by gcongr
      · have hnk_pos : 1 ≤ n - k := Nat.sub_pos_of_lt hk_lt
        calc
          ‖a k * b (n - k)‖ ≤ ‖a k‖ * ‖b (n - k)‖ := JordanBanach.norm_mul_le' (a k) (b (n - k))
          _ ≤ (M₁ * (r₁ ^ k / k !)) * (M₂ * (r₂ ^ (n - k) / (n - k)!)) :=
            mul_le_mul (hba k hk_pos) (hbb (n - k) hnk_pos) (norm_nonneg _) (by positivity)
          _ = (M₁ * M₂) * ((r₁ ^ k / k !) * (r₂ ^ (n - k) / (n - k)!)) := by ring
          _ = (M₁ * M₂) * ((n ! : ℝ)⁻¹ * ((n.choose k : ℝ) * r₁ ^ k * r₂ ^ (n - k))) := by
            rw [hcoeff]
  calc
    ‖cauchyMulCoeff a b n‖ ≤ ∑ k ∈ range (n + 1), ‖a k * b (n - k)‖ := norm_sum_le _ _
    _ ≤ ∑ k ∈ range (n + 1),
          (M₁ * M₂) * ((n ! : ℝ)⁻¹ * ((n.choose k : ℝ) * r₁ ^ k * r₂ ^ (n - k))) :=
      sum_le_sum hterm
    _ = (M₁ * M₂) * ((n ! : ℝ)⁻¹ * ∑ k ∈ range (n + 1), r₁ ^ k * r₂ ^ (n - k) * n.choose k) := by
      rw [← mul_sum, ← mul_sum]
      congr 2
      exact sum_congr rfl fun _ _ ↦ by ring
    _ = (M₁ * M₂) * ((r₁ + r₂) ^ n / n !) := by rw [← add_pow r₁ r₂ n, inv_mul_eq_div]

/-- Jordan triple closure of `IsNormalizedExpMajorized` with constant `3 * M₁ * M₂ * M₃` and
radius `r₁ + r₂ + r₃`. -/
theorem jordanTriple (𝕜 : Type*) {A : Type*} [RCLike 𝕜] [JordanBanachAlgebra 𝕜 A]
    {a b c : ℕ → A} {M₁ M₂ M₃ r₁ r₂ r₃ : ℝ}
    (ha : IsNormalizedExpMajorized a M₁ r₁) (hb : IsNormalizedExpMajorized b M₂ r₂)
    (hc : IsNormalizedExpMajorized c M₃ r₃) :
    IsNormalizedExpMajorized (jordanTripleCoeff a b c)
      (3 * M₁ * M₂ * M₃) (r₁ + r₂ + r₃) := by
  have ht1 := (ha.mul 𝕜 hb).mul 𝕜 hc
  have ht2 := (hb.mul 𝕜 hc).mul 𝕜 ha
  have ht3 := (ha.mul 𝕜 hc).mul 𝕜 hb
  rcases ht1 with ⟨ht1_0, ht1_M, _, ht1_b⟩
  rcases ht2 with ⟨ht2_0, _, _, ht2_b⟩
  rcases ht3 with ⟨ht3_0, _, _, ht3_b⟩
  refine ⟨by rw [jordanTripleCoeff_def, ht1_0, ht2_0, ht3_0]; abel, by linarith,
    add_nonneg (add_nonneg ha.2.2.1 hb.2.2.1) hc.2.2.1, fun n hn ↦ ?_⟩
  have hb1 := ht1_b n hn
  have hb2 := ht2_b n hn
  have hb3 := ht3_b n hn
  rw [show M₂ * M₃ * M₁ = M₁ * M₂ * M₃ by ring, show r₂ + r₃ + r₁ = r₁ + r₂ + r₃ by ring] at hb2
  rw [show M₁ * M₃ * M₂ = M₁ * M₂ * M₃ by ring, show r₁ + r₃ + r₂ = r₁ + r₂ + r₃ by ring] at hb3
  rw [jordanTripleCoeff_def]
  calc
    ‖cauchyMulCoeff (cauchyMulCoeff a b) c n + cauchyMulCoeff (cauchyMulCoeff b c) a n -
        cauchyMulCoeff (cauchyMulCoeff a c) b n‖
        ≤ (‖cauchyMulCoeff (cauchyMulCoeff a b) c n‖ +
            ‖cauchyMulCoeff (cauchyMulCoeff b c) a n‖) +
          ‖cauchyMulCoeff (cauchyMulCoeff a c) b n‖ :=
      (norm_sub_le _ _).trans (add_le_add (norm_add_le _ _) le_rfl)
    _ ≤ (M₁ * M₂ * M₃ * ((r₁ + r₂ + r₃) ^ n / n !) +
          M₁ * M₂ * M₃ * ((r₁ + r₂ + r₃) ^ n / n !)) +
        M₁ * M₂ * M₃ * ((r₁ + r₂ + r₃) ^ n / n !) := add_le_add (add_le_add hb1 hb2) hb3
    _ = 3 * M₁ * M₂ * M₃ * ((r₁ + r₂ + r₃) ^ n / n !) := by ring

/-- Quadratic-operator closure of `IsNormalizedExpMajorized` with constant `3 * M₁ * M₁ * M₂`
and radius `r₁ + r₁ + r₂`. -/
theorem quadOp (𝕜 : Type*) {A : Type*} [RCLike 𝕜] [JordanBanachAlgebra 𝕜 A]
    {a c : ℕ → A} {M₁ M₂ r₁ r₂ : ℝ}
    (ha : IsNormalizedExpMajorized a M₁ r₁) (hc : IsNormalizedExpMajorized c M₂ r₂) :
    IsNormalizedExpMajorized (quadOpCoeff 𝕜 a c) (3 * M₁ * M₁ * M₂) (r₁ + r₁ + r₂) := by
  have hq : quadOpCoeff 𝕜 a c = jordanTripleCoeff a c a :=
    funext (quadOpCoeff_eq_jordanTripleCoeff 𝕜 a c)
  rw [hq, show 3 * M₁ * M₁ * M₂ = 3 * M₁ * M₂ * M₁ by ring,
    show r₁ + r₁ + r₂ = r₁ + r₂ + r₁ by ring]
  exact ha.jordanTriple 𝕜 hc ha

/-- Taylor remainder estimate for any `IsNormalizedExpMajorized` entire function (`1 ≤ N`). -/
theorem norm_sub_sum_le {𝕜 E : Type*} [NontriviallyNormedField 𝕜] [NormedAddCommGroup E]
    [NormedSpace 𝕜 E] [One E] {f : 𝕜 → E} {a : ℕ → E} (hf : HasEntireCoeffSeries 𝕜 f a)
    {M r : ℝ} (ha : IsNormalizedExpMajorized a M r) {N : ℕ} (hN : 1 ≤ N) (t : 𝕜) :
    ‖f t - ∑ k ∈ range N, t ^ k • a k‖ ≤
      M * ((‖t‖ * r) ^ N / N !) * Real.exp (‖t‖ * r) := by
  have hM : 0 ≤ M := zero_le_one.trans ha.2.1
  have hr : 0 ≤ r := ha.2.2.1
  have htail : HasSum (fun k : ℕ ↦ t ^ (k + N) • a (k + N)) (f t - ∑ k ∈ range N, t ^ k • a k) :=
    (hasSum_nat_add_iff' N).mpr (hf t).2
  have hexp : HasSum (fun k : ℕ ↦ M * ((‖t‖ * r) ^ N / N !) * ((‖t‖ * r) ^ k / k !))
      (M * ((‖t‖ * r) ^ N / N !) * Real.exp (‖t‖ * r)) := by
    have he : HasSum (fun k : ℕ ↦ (‖t‖ * r) ^ k / (k ! : ℝ)) (Real.exp (‖t‖ * r)) := by
      have hs := (Real.summable_pow_div_factorial (‖t‖ * r)).hasSum
      have hts : (∑' k : ℕ, (‖t‖ * r) ^ k / (k ! : ℝ)) = Real.exp (‖t‖ * r) := by
        simpa only [Finset.range_zero, Finset.sum_empty, sub_zero, zero_add] using
          (Real.exp_sub_sum_range_eq_tsum (‖t‖ * r) 0).symm
      rwa [hts] at hs
    exact he.mul_left _
  refine htail.norm_le_of_bounded hexp fun k ↦ ?_
  have hfac : (N ! : ℝ) * (k ! : ℝ) ≤ ((k + N)! : ℝ) := by
    exact_mod_cast (by
      rw [Nat.add_comm k N]
      calc
        N ! * k ! = 1 * (N ! * k !) := (one_mul _).symm
        _ ≤ (N + k).choose k * (N ! * k !) :=
          Nat.mul_le_mul_right _ (Nat.choose_pos (Nat.le_add_left k N))
        _ = (N + k)! := by
          rw [← Nat.mul_assoc]
          exact Nat.add_choose_mul_factorial_mul_factorial N k)
  have hkn : ‖t ^ (k + N) • a (k + N)‖ ≤ M * ((‖t‖ * r) ^ (k + N) / (k + N)!) := by
    rw [norm_smul, norm_pow]
    calc
      ‖t‖ ^ (k + N) * ‖a (k + N)‖ ≤ ‖t‖ ^ (k + N) * (M * (r ^ (k + N) / (k + N)!)) :=
        mul_le_mul_of_nonneg_left (ha.2.2.2 (k + N) (hN.trans (Nat.le_add_left N k)))
          (by positivity)
      _ = M * ((‖t‖ * r) ^ (k + N) / (k + N)!) := by rw [mul_pow]; ring
  refine hkn.trans ?_
  rw [pow_add, mul_comm ((‖t‖ * r) ^ k)]
  have hnum : 0 ≤ M * ((‖t‖ * r) ^ N * (‖t‖ * r) ^ k) := by positivity
  calc
    M * ((‖t‖ * r) ^ N * (‖t‖ * r) ^ k / ((k + N)! : ℝ))
        = M * ((‖t‖ * r) ^ N * (‖t‖ * r) ^ k) * (((k + N)! : ℝ))⁻¹ := by ring
    _ ≤ M * ((‖t‖ * r) ^ N * (‖t‖ * r) ^ k) * ((N ! : ℝ) * (k ! : ℝ))⁻¹ :=
      mul_le_mul_of_nonneg_left (inv_anti₀ (by positivity) hfac) hnum
    _ = M * ((‖t‖ * r) ^ N / N !) * ((‖t‖ * r) ^ k / k !) := by ring

/-- First-order deviation bound `‖f t - 1‖ ≤ M * (Real.exp (‖t‖ * r) - 1)` valid without assuming
`‖(1 : E)‖ ≤ 1`. -/
theorem norm_sub_one_le {𝕜 E : Type*} [NontriviallyNormedField 𝕜] [NormedAddCommGroup E]
    [NormedSpace 𝕜 E] [One E] {f : 𝕜 → E} {a : ℕ → E} (hf : HasEntireCoeffSeries 𝕜 f a)
    {M r : ℝ} (ha : IsNormalizedExpMajorized a M r) (t : 𝕜) :
    ‖f t - 1‖ ≤ M * (Real.exp (‖t‖ * r) - 1) := by
  have hshift := (hasSum_nat_add_iff' 1).mpr (hf t).2
  simp only [range_one, sum_singleton, pow_zero, one_smul, ha.1] at hshift
  have hexp : HasSum (fun n : ℕ ↦ M * ((‖t‖ * r) ^ (n + 1) / ((n + 1)! : ℝ)))
      (M * (Real.exp (‖t‖ * r) - 1)) := by
    have he : HasSum (fun n : ℕ ↦ (‖t‖ * r) ^ n / (n ! : ℝ)) (Real.exp (‖t‖ * r)) := by
      have hs := (Real.summable_pow_div_factorial (‖t‖ * r)).hasSum
      have hts : (∑' n : ℕ, (‖t‖ * r) ^ n / (n ! : ℝ)) = Real.exp (‖t‖ * r) := by
        simpa only [Finset.range_zero, Finset.sum_empty, sub_zero, zero_add] using
          (Real.exp_sub_sum_range_eq_tsum (‖t‖ * r) 0).symm
      rwa [hts] at hs
    have hs := (hasSum_nat_add_iff' 1).mpr he
    simp only [range_one, sum_singleton, pow_zero, Nat.factorial_zero, Nat.cast_one,
      div_one] at hs
    exact hs.mul_left M
  refine hshift.norm_le_of_bounded hexp fun k ↦ ?_
  rw [norm_smul, norm_pow]
  calc
    ‖t‖ ^ (k + 1) * ‖a (k + 1)‖ ≤ ‖t‖ ^ (k + 1) * (M * (r ^ (k + 1) / ((k + 1)! : ℝ))) :=
      mul_le_mul_of_nonneg_left (ha.2.2.2 (k + 1) (Nat.succ_pos k)) (by positivity)
    _ = M * ((‖t‖ * r) ^ (k + 1) / ((k + 1)! : ℝ)) := by rw [mul_pow]; ring

end IsNormalizedExpMajorized

/-! ### 3. Trotter Coefficient Sequences, Majorizations, and Operator Norm Bounds -/

section TrotterSeries

variable (𝕜 : Type*) {A : Type*} [RCLike 𝕜] [JordanBanachAlgebra 𝕜 A]

private lemma expTerm_zero_arg :
    JordanBanach.expTerm 𝕜 (0 : A) = fun n ↦ if n = 0 then 1 else 0 := by
  ext n; cases n with
  | zero => simp
  | succ k =>
    have hr : rightMulPow (0 : A) k = 0 := by
      induction k with | zero => simp | succ m _ => rw [rightMulPow_succ, zero_mul]
    simp [JordanBanach.expTerm_def, unitalMulPow_succ, hr]

private lemma hasEntireCoeffSeries_const_one :
    HasEntireCoeffSeries 𝕜 (fun _ : 𝕜 ↦ (1 : A)) (fun n : ℕ ↦ if n = 0 then 1 else 0) := by
  have hf : (fun _ : 𝕜 ↦ (1 : A)) = fun t ↦ JordanBanach.exp 𝕜 (t • (0 : A)) := by ext t; simp
  rw [hf, ← expTerm_zero_arg 𝕜]
  exact hasEntireCoeffSeries_exp_smul (0 : A)

private lemma isNormalizedExpMajorized_const_one :
    IsNormalizedExpMajorized (fun n : ℕ ↦ if n = 0 then (1 : A) else 0) 1 0 := by
  have h := IsNormalizedExpMajorized.exp 𝕜 (0 : A)
  rw [expTerm_zero_arg 𝕜, norm_zero] at h
  exact h

/-- Coefficient sequence of `trotterTarget 𝕜 a z`. -/
@[expose] def trotterTargetCoeff {m : ℕ} (a : Fin m → A) : ℕ → A :=
  JordanBanach.expTerm 𝕜 (∑ k, a k)

theorem trotterTargetCoeff_def {m : ℕ} (a : Fin m → A) :
    trotterTargetCoeff 𝕜 a = JordanBanach.expTerm 𝕜 (∑ k, a k) := rfl

/-- Coefficient sequence of `trotterJ2 𝕜 a z`. -/
@[expose] def trotterJ2Coeff : {m : ℕ} → (Fin m → A) → ℕ → A
  | 0, _ => fun n ↦ if n = 0 then 1 else 0
  | 1, a => JordanBanach.expTerm 𝕜 (a 0)
  | k + 2, a => cauchyMulCoeff (JordanBanach.expTerm 𝕜 (a (Fin.last (k + 1))))
      (trotterJ2Coeff (fun i : Fin (k + 1) ↦ a i.castSucc))

theorem trotterJ2Coeff_def : ∀ {m : ℕ} (a : Fin m → A), trotterJ2Coeff 𝕜 a = match m with
    | 0 => fun n ↦ if n = 0 then 1 else 0
    | 1 => JordanBanach.expTerm 𝕜 (a 0)
    | k + 2 => cauchyMulCoeff (JordanBanach.expTerm 𝕜 (a (Fin.last (k + 1))))
        (trotterJ2Coeff 𝕜 (fun i : Fin (k + 1) ↦ a i.castSucc))
  | 0, _ => rfl | 1, _ => rfl | _ + 2, _ => rfl

/-- Coefficient sequence of `trotterQS2Prefix 𝕜 a z j hj`. -/
@[expose] def trotterQS2PrefixCoeff {p : ℕ} (a : Fin (2 * p + 1) → A) : (j : ℕ) → j ≤ p → ℕ → A
  | 0, _ => JordanBanach.expTerm 𝕜 (a ⟨0, by omega⟩)
  | j + 1, hj => jordanTripleCoeff (JordanBanach.expTerm 𝕜 (a ⟨2 * j + 1, by omega⟩))
      (trotterQS2PrefixCoeff a j (Nat.le_of_succ_le hj))
      (JordanBanach.expTerm 𝕜 (a ⟨2 * j + 2, by omega⟩))

theorem trotterQS2PrefixCoeff_def {p : ℕ} (a : Fin (2 * p + 1) → A) :
    ∀ (j : ℕ) (hj : j ≤ p), trotterQS2PrefixCoeff 𝕜 a j hj = match j with
      | 0 => JordanBanach.expTerm 𝕜 (a ⟨0, by omega⟩)
      | k + 1 => jordanTripleCoeff (JordanBanach.expTerm 𝕜 (a ⟨2 * k + 1, by omega⟩))
          (trotterQS2PrefixCoeff 𝕜 a k (Nat.le_of_succ_le hj))
          (JordanBanach.expTerm 𝕜 (a ⟨2 * k + 2, by omega⟩))
  | 0, _ => rfl | _ + 1, _ => rfl

/-- Coefficient sequence of `trotterQS2 𝕜 a z`. -/
@[expose] def trotterQS2Coeff {p : ℕ} (a : Fin (2 * p + 1) → A) : ℕ → A :=
  trotterQS2PrefixCoeff 𝕜 a p le_rfl

theorem trotterQS2Coeff_def {p : ℕ} (a : Fin (2 * p + 1) → A) :
    trotterQS2Coeff 𝕜 a = trotterQS2PrefixCoeff 𝕜 a p le_rfl := rfl

/-- Coefficient sequence of `trotterS2 𝕜 a z`. -/
@[expose] def trotterS2Coeff : {m : ℕ} → (Fin m → A) → ℕ → A
  | 0, _ => fun n ↦ if n = 0 then 1 else 0
  | 1, a => JordanBanach.expTerm 𝕜 (a 0)
  | k + 2, a =>
    quadOpCoeff 𝕜 (JordanBanach.expTerm 𝕜 ((2⁻¹ : 𝕜) • a (Fin.last (k + 1))))
      (trotterS2Coeff (fun i : Fin (k + 1) ↦ a i.castSucc))

theorem trotterS2Coeff_def : ∀ {m : ℕ} (a : Fin m → A), trotterS2Coeff 𝕜 a = match m with
    | 0 => fun n ↦ if n = 0 then 1 else 0
    | 1 => JordanBanach.expTerm 𝕜 (a 0)
    | k + 2 => quadOpCoeff 𝕜 (JordanBanach.expTerm 𝕜 ((2⁻¹ : 𝕜) • a (Fin.last (k + 1))))
        (trotterS2Coeff 𝕜 (fun i : Fin (k + 1) ↦ a i.castSucc))
  | 0, _ => rfl | 1, _ => rfl | _ + 2, _ => rfl

/-- Coefficient sequence of `trotterJ2Pair 𝕜 a b z`. -/
@[expose] def trotterJ2PairCoeff (a b : A) : ℕ → A :=
  cauchyMulCoeff (JordanBanach.expTerm 𝕜 a) (JordanBanach.expTerm 𝕜 b)

/-- Coefficient sequence of `trotterS2Pair 𝕜 a b z`. -/
@[expose] def trotterS2PairCoeff (a b : A) : ℕ → A :=
  quadOpCoeff 𝕜 (JordanBanach.expTerm 𝕜 ((2⁻¹ : 𝕜) • a)) (JordanBanach.expTerm 𝕜 b)

/-- Coefficient sequence of `trotterS2Tilde 𝕜 a b z`. -/
@[expose] def trotterS2TildeCoeff (a b : A) : ℕ → A :=
  trotterS2PairCoeff 𝕜 b a

theorem hasEntireCoeffSeries_trotterTarget {m : ℕ} (a : Fin m → A) :
    HasEntireCoeffSeries 𝕜 (trotterTarget 𝕜 a) (trotterTargetCoeff 𝕜 a) :=
  hasEntireCoeffSeries_exp_smul (∑ k, a k)

theorem hasEntireCoeffSeries_trotterJ2 {m : ℕ} (a : Fin m → A) :
    HasEntireCoeffSeries 𝕜 (trotterJ2 𝕜 a) (trotterJ2Coeff 𝕜 a) := by
  induction m with
  | zero => exact hasEntireCoeffSeries_const_one 𝕜
  | succ k ih => cases k with
    | zero => exact hasEntireCoeffSeries_exp_smul (a 0)
    | succ n =>
      rw [show trotterJ2 𝕜 a = fun z ↦ JordanBanach.exp 𝕜 (z • a (Fin.last (n + 1))) *
        trotterJ2 𝕜 (fun i : Fin (n + 1) ↦ a i.castSucc) z from funext (trotterJ2_add_two 𝕜 a),
        trotterJ2Coeff_def]
      exact (hasEntireCoeffSeries_exp_smul (a (Fin.last (n + 1)))).mul (ih fun i ↦ a i.castSucc)

theorem hasEntireCoeffSeries_trotterQS2Prefix {p : ℕ} (a : Fin (2 * p + 1) → A) (j : ℕ)
    (hj : j ≤ p) :
    HasEntireCoeffSeries 𝕜 (fun z ↦ trotterQS2Prefix 𝕜 a z j hj)
      (trotterQS2PrefixCoeff 𝕜 a j hj) := by
  induction j with
  | zero => exact hasEntireCoeffSeries_exp_smul (a ⟨0, by omega⟩)
  | succ k ih =>
    rw [show (fun z ↦ trotterQS2Prefix 𝕜 a z (k + 1) hj) = fun z ↦
      CommJordan.jordanTriple (JordanBanach.exp 𝕜 (z • a ⟨2 * k + 1, by omega⟩))
        (trotterQS2Prefix 𝕜 a z k (Nat.le_of_succ_le hj))
        (JordanBanach.exp 𝕜 (z • a ⟨2 * k + 2, by omega⟩)) from rfl, trotterQS2PrefixCoeff_def]
    exact (hasEntireCoeffSeries_exp_smul (a ⟨2 * k + 1, by omega⟩)).jordanTriple
      (ih (Nat.le_of_succ_le hj)) (hasEntireCoeffSeries_exp_smul (a ⟨2 * k + 2, by omega⟩))

theorem hasEntireCoeffSeries_trotterQS2 {p : ℕ} (a : Fin (2 * p + 1) → A) :
    HasEntireCoeffSeries 𝕜 (trotterQS2 𝕜 a) (trotterQS2Coeff 𝕜 a) :=
  hasEntireCoeffSeries_trotterQS2Prefix 𝕜 a p le_rfl

theorem hasEntireCoeffSeries_trotterS2 {m : ℕ} (a : Fin m → A) :
    HasEntireCoeffSeries 𝕜 (trotterS2 𝕜 a) (trotterS2Coeff 𝕜 a) := by
  induction m with
  | zero =>
    rw [show trotterS2 𝕜 a = fun _ ↦ 1 from funext (trotterS2_zero 𝕜 a)]
    exact hasEntireCoeffSeries_const_one 𝕜
  | succ k ih => cases k with
    | zero => exact hasEntireCoeffSeries_exp_smul (a 0)
    | succ n =>
      have hf : trotterS2 𝕜 a = fun z ↦
          CommJordan.quadOp 𝕜 (JordanBanach.exp 𝕜 (z • ((2⁻¹ : 𝕜) • a (Fin.last (n + 1)))))
            (trotterS2 𝕜 (fun i : Fin (n + 1) ↦ a i.castSucc) z) := by
        ext z; rw [trotterS2_add_two, smul_smul, div_eq_mul_inv]
      rw [hf, trotterS2Coeff_def]
      exact (hasEntireCoeffSeries_exp_smul ((2⁻¹ : 𝕜) • a (Fin.last (n + 1)))).quadOp
        (ih fun i ↦ a i.castSucc)

theorem hasEntireCoeffSeries_trotterJ2Pair (a b : A) :
    HasEntireCoeffSeries 𝕜 (trotterJ2Pair 𝕜 a b) (trotterJ2PairCoeff 𝕜 a b) :=
  (hasEntireCoeffSeries_exp_smul a).mul (hasEntireCoeffSeries_exp_smul b)

theorem hasEntireCoeffSeries_trotterS2Pair (a b : A) :
    HasEntireCoeffSeries 𝕜 (trotterS2Pair 𝕜 a b) (trotterS2PairCoeff 𝕜 a b) := by
  have hf : trotterS2Pair 𝕜 a b = fun z ↦
      CommJordan.quadOp 𝕜 (JordanBanach.exp 𝕜 (z • ((2⁻¹ : 𝕜) • a))) (JordanBanach.exp 𝕜 (z • b)) :=
    funext fun z ↦ by rw [trotterS2Pair_def, smul_smul, div_eq_mul_inv]
  rw [hf]
  exact (hasEntireCoeffSeries_exp_smul ((2⁻¹ : 𝕜) • a)).quadOp (hasEntireCoeffSeries_exp_smul b)

theorem hasEntireCoeffSeries_trotterS2Tilde (a b : A) :
    HasEntireCoeffSeries 𝕜 (trotterS2Tilde 𝕜 a b) (trotterS2TildeCoeff 𝕜 a b) :=
  hasEntireCoeffSeries_trotterS2Pair 𝕜 b a

private lemma sum_fin_two_mul_add_one {E : Type*} [AddCommMonoid E] {p j : ℕ}
    (f : Fin (2 * p + 1) → E) (hj : j + 1 ≤ p) :
    ∑ i : Fin (2 * (j + 1) + 1), f ⟨i.1, by omega⟩ =
      f ⟨2 * j + 1, by omega⟩ + (∑ i : Fin (2 * j + 1), f ⟨i.1, by omega⟩) +
        f ⟨2 * j + 2, by omega⟩ := by
  change ∑ i : Fin (2 * j + 2 + 1), f ⟨i.1, by omega⟩ = _
  rw [Fin.sum_univ_castSucc]; simp only [Fin.val_castSucc, Fin.val_last]
  change (∑ i : Fin (2 * j + 1 + 1), f ⟨i.1, by omega⟩) + f ⟨2 * j + 2, by omega⟩ = _
  rw [Fin.sum_univ_castSucc]; simp only [Fin.val_castSucc, Fin.val_last]; abel

theorem isNormalizedExpMajorized_trotterTarget {m : ℕ} (a : Fin m → A) :
    IsNormalizedExpMajorized (trotterTargetCoeff 𝕜 a) 1 ‖∑ k, a k‖ :=
  IsNormalizedExpMajorized.exp 𝕜 (∑ k, a k)

theorem isNormalizedExpMajorized_trotterJ2 {m : ℕ} (a : Fin m → A) :
    IsNormalizedExpMajorized (trotterJ2Coeff 𝕜 a) 1 (∑ k, ‖a k‖) := by
  induction m with
  | zero =>
    rw [trotterJ2Coeff_def, Finset.univ_eq_empty, Finset.sum_empty]
    exact isNormalizedExpMajorized_const_one 𝕜
  | succ k ih => cases k with
    | zero => rw [trotterJ2Coeff_def, Fin.sum_univ_one]; exact IsNormalizedExpMajorized.exp 𝕜 (a 0)
    | succ n =>
      have hr : ‖a (Fin.last (n + 1))‖ + ∑ i : Fin (n + 1), ‖a i.castSucc‖ =
          ∑ k : Fin (n + 2), ‖a k‖ := by
        rw [Fin.sum_univ_castSucc (fun k : Fin (n + 2) ↦ ‖a k‖), add_comm]
      rw [trotterJ2Coeff_def, ← one_mul (1 : ℝ), ← hr]
      exact (IsNormalizedExpMajorized.exp 𝕜 (a (Fin.last (n + 1)))).mul 𝕜 (ih fun i ↦ a i.castSucc)

theorem isNormalizedExpMajorized_trotterQS2Prefix {p : ℕ} (a : Fin (2 * p + 1) → A)
    (j : ℕ) (hj : j ≤ p) :
    IsNormalizedExpMajorized (trotterQS2PrefixCoeff 𝕜 a j hj) ((3 : ℝ) ^ j)
      (∑ k : Fin (2 * j + 1), ‖a ⟨k.1, by omega⟩‖) := by
  induction j with
  | zero =>
    rw [trotterQS2PrefixCoeff_def, pow_zero, Fin.sum_univ_one]
    exact IsNormalizedExpMajorized.exp 𝕜 (a ⟨0, by omega⟩)
  | succ k ih =>
    have hM : 3 * 1 * (3 : ℝ) ^ k * 1 = (3 : ℝ) ^ (k + 1) := by ring
    have hr := (sum_fin_two_mul_add_one (fun i ↦ ‖a i‖) hj).symm
    rw [trotterQS2PrefixCoeff_def, ← hM, ← hr]
    exact (IsNormalizedExpMajorized.exp 𝕜 (a ⟨2 * k + 1, by omega⟩)).jordanTriple 𝕜
      (ih (Nat.le_of_succ_le hj)) (IsNormalizedExpMajorized.exp 𝕜 (a ⟨2 * k + 2, by omega⟩))

theorem isNormalizedExpMajorized_trotterQS2 {p : ℕ} (a : Fin (2 * p + 1) → A) :
    IsNormalizedExpMajorized (trotterQS2Coeff 𝕜 a) ((3 : ℝ) ^ p) (∑ k, ‖a k‖) :=
  isNormalizedExpMajorized_trotterQS2Prefix 𝕜 a p le_rfl

theorem isNormalizedExpMajorized_trotterS2 {m : ℕ} (a : Fin m → A) :
    IsNormalizedExpMajorized (trotterS2Coeff 𝕜 a) ((3 : ℝ) ^ (m - 1)) (∑ k, ‖a k‖) := by
  induction m with
  | zero =>
    rw [trotterS2Coeff_def, Nat.zero_sub, pow_zero, Finset.univ_eq_empty, Finset.sum_empty]
    exact isNormalizedExpMajorized_const_one 𝕜
  | succ k ih => cases k with
    | zero =>
      rw [trotterS2Coeff_def, Nat.sub_self, pow_zero, Fin.sum_univ_one]
      exact IsNormalizedExpMajorized.exp 𝕜 (a 0)
    | succ n =>
      have hM : 3 * 1 * 1 * (3 : ℝ) ^ (n + 1 - 1) = (3 : ℝ) ^ (n + 2 - 1) := by
        rw [show n + 2 - 1 = n + 1 by omega, show n + 1 - 1 = n by omega, pow_succ]; ring
      have hnrm : ‖(2⁻¹ : 𝕜) • a (Fin.last (n + 1))‖ = 2⁻¹ * ‖a (Fin.last (n + 1))‖ := by
        rw [norm_smul, norm_inv, RCLike.norm_ofNat]
      have hr : ‖(2⁻¹ : 𝕜) • a (Fin.last (n + 1))‖ + ‖(2⁻¹ : 𝕜) • a (Fin.last (n + 1))‖ +
          ∑ i : Fin (n + 1), ‖a i.castSucc‖ = ∑ k : Fin (n + 2), ‖a k‖ := by
        rw [hnrm, Fin.sum_univ_castSucc (fun k : Fin (n + 2) ↦ ‖a k‖)]; ring
      rw [trotterS2Coeff_def, ← hM, ← hr]
      exact (IsNormalizedExpMajorized.exp 𝕜 ((2⁻¹ : 𝕜) • a (Fin.last (n + 1)))).quadOp 𝕜
        (ih fun i ↦ a i.castSucc)

theorem isNormalizedExpMajorized_trotterJ2Pair (a b : A) :
    IsNormalizedExpMajorized (trotterJ2PairCoeff 𝕜 a b) 1 (‖a‖ + ‖b‖) := by
  rw [← one_mul (1 : ℝ)]
  exact (IsNormalizedExpMajorized.exp 𝕜 a).mul 𝕜 (IsNormalizedExpMajorized.exp 𝕜 b)

theorem isNormalizedExpMajorized_trotterS2Pair (a b : A) :
    IsNormalizedExpMajorized (trotterS2PairCoeff 𝕜 a b) 3 (‖a‖ + ‖b‖) := by
  have hnrm : ‖(2⁻¹ : 𝕜) • a‖ = 2⁻¹ * ‖a‖ := by rw [norm_smul, norm_inv, RCLike.norm_ofNat]
  have hr : ‖(2⁻¹ : 𝕜) • a‖ + ‖(2⁻¹ : 𝕜) • a‖ + ‖b‖ = ‖a‖ + ‖b‖ := by rw [hnrm]; ring
  rw [show (3 : ℝ) = 3 * 1 * 1 * 1 by ring, ← hr]
  exact (IsNormalizedExpMajorized.exp 𝕜 ((2⁻¹ : 𝕜) • a)).quadOp 𝕜 (IsNormalizedExpMajorized.exp 𝕜 b)

theorem isNormalizedExpMajorized_trotterS2Tilde (a b : A) :
    IsNormalizedExpMajorized (trotterS2TildeCoeff 𝕜 a b) 3 (‖a‖ + ‖b‖) := by
  rw [add_comm ‖a‖ ‖b‖]
  exact isNormalizedExpMajorized_trotterS2Pair 𝕜 b a

private lemma norm_mulLeftCLM_le_one_add_norm_sub_one (x : A) :
    ‖JordanBanach.mulLeftCLM 𝕜 x‖ ≤ 1 + ‖x - 1‖ := by
  refine ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun y ↦ ?_
  have hx : x * y = y + (x - 1) * y := by rw [sub_mul, one_mul, add_sub_cancel]
  calc
    ‖JordanBanach.mulLeftCLM 𝕜 x y‖ = ‖y + (x - 1) * y‖ := by rw [mulLeftCLM_apply, hx]
    _ ≤ ‖y‖ + ‖(x - 1) * y‖ := norm_add_le _ _
    _ ≤ ‖y‖ + ‖x - 1‖ * ‖y‖ := add_le_add le_rfl (JordanBanach.norm_mul_le' _ _)
    _ = (1 + ‖x - 1‖) * ‖y‖ := by ring

/-- Unconditional operator norm bound `‖mulLeftCLM 𝕜 (exp 𝕜 x)‖ ≤ Real.exp ‖x‖` valid without
requiring `‖(1 : A)‖ ≤ 1`. -/
theorem norm_mulLeftCLM_exp_le (x : A) :
    ‖JordanBanach.mulLeftCLM 𝕜 (JordanBanach.exp 𝕜 x)‖ ≤ Real.exp ‖x‖ := by
  linarith [norm_mulLeftCLM_le_one_add_norm_sub_one 𝕜 (JordanBanach.exp 𝕜 x),
    JordanBanach.norm_exp_sub_one_le 𝕜 x]

/-- Unconditional operator norm bound `‖mulLeftCLM 𝕜 (trotterTarget 𝕜 a z)‖ ≤ exp(‖z‖ * ∑ ‖a k‖)`
valid without requiring `‖(1 : A)‖ ≤ 1`. -/
theorem norm_mulLeftCLM_trotterTarget_le {m : ℕ} (a : Fin m → A) (z : 𝕜) :
    ‖JordanBanach.mulLeftCLM 𝕜 (trotterTarget 𝕜 a z)‖ ≤ Real.exp (‖z‖ * ∑ k, ‖a k‖) := by
  refine (norm_mulLeftCLM_exp_le 𝕜 (z • ∑ k, a k)).trans (Real.exp_le_exp.mpr ?_)
  rw [norm_smul]
  exact mul_le_mul_of_nonneg_left (norm_sum_le _ _) (norm_nonneg z)

/-- Unconditional operator norm bound `‖mulLeftCLM 𝕜 (trotterJ2 𝕜 a z)‖ ≤ exp(‖z‖ * ∑ ‖a k‖)`
valid without requiring `‖(1 : A)‖ ≤ 1`. -/
theorem norm_mulLeftCLM_trotterJ2_le {m : ℕ} (a : Fin m → A) (z : 𝕜) :
    ‖JordanBanach.mulLeftCLM 𝕜 (trotterJ2 𝕜 a z)‖ ≤ Real.exp (‖z‖ * ∑ k, ‖a k‖) := by
  have h1 := norm_mulLeftCLM_le_one_add_norm_sub_one 𝕜 (trotterJ2 𝕜 a z)
  have h2 := (isNormalizedExpMajorized_trotterJ2 𝕜 a).norm_sub_one_le
    (hasEntireCoeffSeries_trotterJ2 𝕜 a) z
  rw [one_mul] at h2
  linarith

end TrotterSeries

/-! ### 4. Global Analyticity of Trotter Approximants -/

section Analyticity

variable (𝕜 : Type*) {A : Type*} [RCLike 𝕜] [JordanBanachAlgebra 𝕜 A]

theorem analyticAt_mul_jordan {f g : 𝕜 → A} {t : 𝕜}
    (hf : AnalyticAt 𝕜 f t) (hg : AnalyticAt 𝕜 g t) :
    AnalyticAt 𝕜 (fun s ↦ f s * g s) t :=
  (JordanBanach.mulCLM 𝕜 (A := A)).analyticAt_bilinear (f t, g t) |>.comp₂ hf hg

theorem analyticAt_quadOp {f g : 𝕜 → A} {t : 𝕜}
    (hf : AnalyticAt 𝕜 f t) (hg : AnalyticAt 𝕜 g t) :
    AnalyticAt 𝕜 (fun s ↦ CommJordan.quadOp 𝕜 (f s) (g s)) t := by
  simp_rw [CommJordan.quadOp_apply]
  exact ((analyticAt_mul_jordan 𝕜 hf (analyticAt_mul_jordan 𝕜 hf hg)).const_smul).sub
    (analyticAt_mul_jordan 𝕜 (analyticAt_mul_jordan 𝕜 hf hf) hg)

theorem analyticAt_nonsymmTrotterStep {r : ℕ} (c : Fin r → 𝕜) {Q : 𝕜 → A} {t : 𝕜}
    (hQ : ∀ j : Fin r, AnalyticAt 𝕜 Q (c j * t)) :
    AnalyticAt 𝕜 (nonsymmTrotterStep 𝕜 c Q) t := by
  have hfold : ∀ {m : ℕ} (F : Fin m → 𝕜 → A), (∀ j, AnalyticAt 𝕜 (F j) t) →
      AnalyticAt 𝕜 (fun s ↦ leftMulFold (fun j ↦ F j s)) t := by
    intro m
    induction m with
    | zero => intro _ _; simp_rw [leftMulFold_zero]; exact analyticAt_const
    | succ k ih => cases k with
      | zero => intro F hF; simp_rw [leftMulFold_one]; exact hF 0
      | succ n =>
        intro F hF; simp_rw [leftMulFold_add_two]
        exact analyticAt_mul_jordan 𝕜 (ih _ fun i ↦ hF i.castSucc) (hF (Fin.last (n + 1)))
  exact hfold (fun j s ↦ Q (c j * s)) fun j ↦ (hQ j).comp (analyticAt_const.mul analyticAt_id)

theorem analyticAt_symmTrotterStep {l : ℕ} (d : Fin l → 𝕜) {Q : 𝕜 → A} {t : 𝕜}
    (hQ : ∀ j : Fin l, AnalyticAt 𝕜 Q (d j * t)) :
    AnalyticAt 𝕜 (symmTrotterStep 𝕜 d Q) t := by
  have hfold : ∀ {m : ℕ} (F : Fin m → 𝕜 → A), (∀ j, AnalyticAt 𝕜 (F j) t) →
      AnalyticAt 𝕜 (fun s ↦ quadChainFold 𝕜 (fun j ↦ F j s)) t := by
    intro m
    induction m with
    | zero => intro _ _; simp_rw [quadChainFold_zero]; exact analyticAt_const
    | succ k ih => cases k with
      | zero => intro F hF; simp_rw [quadChainFold_one]; exact hF 0
      | succ n =>
        intro F hF; simp_rw [quadChainFold_add_two]
        exact analyticAt_quadOp 𝕜 (hF (Fin.last (n + 1))) (ih _ fun i ↦ hF i.castSucc)
  exact hfold (fun j s ↦ Q (d j * s)) fun j ↦ (hQ j).comp (analyticAt_const.mul analyticAt_id)

theorem analyticAt_nonsymmTrotter {Q₂ : 𝕜 → A} (hQ₂ : ∀ s : 𝕜, AnalyticAt 𝕜 Q₂ s)
    (r : ℕ → ℕ) (c : ∀ k, Fin (r k) → 𝕜) (n : ℕ) (t : 𝕜) :
    AnalyticAt 𝕜 (nonsymmTrotter Q₂ r c n) t := by
  induction n using Nat.strong_induction_on generalizing t with
  | ind n ih =>
    rcases le_or_gt n 2 with hn | hn
    · rw [nonsymmTrotter_of_le_two Q₂ r c hn]; exact hQ₂ t
    · obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le' hn
      rw [nonsymmTrotter_add_three]
      exact analyticAt_nonsymmTrotterStep 𝕜 (c (k + 3)) fun j ↦ ih (k + 2) (by omega) _

theorem analyticAt_symmTrotter {Q₂ : 𝕜 → A} (hQ₂ : ∀ s : 𝕜, AnalyticAt 𝕜 Q₂ s)
    (l : ℕ → ℕ) (d : ∀ k, Fin (l k) → 𝕜) (n : ℕ) (t : 𝕜) :
    AnalyticAt 𝕜 (symmTrotter 𝕜 Q₂ l d n) t := by
  induction n using Nat.strong_induction_on generalizing t with
  | ind n ih =>
    rcases le_or_gt n 2 with hn | hn
    · rw [symmTrotter_of_le_two 𝕜 Q₂ l d hn]; exact hQ₂ t
    · obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le' hn
      rw [symmTrotter_add_three]
      exact analyticAt_symmTrotterStep 𝕜 (d (k + 3)) fun j ↦ ih (k + 2) (by omega) _

theorem analyticAt_trotterTarget {m : ℕ} (a : Fin m → A) (t : 𝕜) :
    AnalyticAt 𝕜 (trotterTarget 𝕜 a) t :=
  (hasEntireCoeffSeries_trotterTarget 𝕜 a).analyticAt t

theorem analyticAt_trotterJ2 {m : ℕ} (a : Fin m → A) (t : 𝕜) :
    AnalyticAt 𝕜 (trotterJ2 𝕜 a) t :=
  (hasEntireCoeffSeries_trotterJ2 𝕜 a).analyticAt t

theorem analyticAt_trotterS2 {m : ℕ} (a : Fin m → A) (t : 𝕜) :
    AnalyticAt 𝕜 (trotterS2 𝕜 a) t :=
  (hasEntireCoeffSeries_trotterS2 𝕜 a).analyticAt t

theorem analyticAt_trotterQS2 {p : ℕ} (a : Fin (2 * p + 1) → A) (t : 𝕜) :
    AnalyticAt 𝕜 (trotterQS2 𝕜 a) t :=
  (hasEntireCoeffSeries_trotterQS2 𝕜 a).analyticAt t

end Analyticity

/-! ### 5. Series Accessors, Local 1D Power Series, and Coefficient Uniqueness -/

section LocalSeries

/-- Characterization of `HasEntireCoeffSeries`. -/
theorem hasEntireCoeffSeries_iff (𝕜 : Type*) {E : Type*} [NontriviallyNormedField 𝕜]
    [NormedAddCommGroup E] [NormedSpace 𝕜 E] (f : 𝕜 → E) (a : ℕ → E) :
    HasEntireCoeffSeries 𝕜 f a ↔
      ∀ t : 𝕜, Summable (fun n ↦ ‖t ^ n • a n‖) ∧ HasSum (fun n ↦ t ^ n • a n) (f t) :=
  Iff.rfl

/-- Characterization of `IsNormalizedExpMajorized`. -/
theorem isNormalizedExpMajorized_iff {E : Type*} [One E] [Norm E] (a : ℕ → E) (M r : ℝ) :
    IsNormalizedExpMajorized a M r ↔
      a 0 = 1 ∧ 1 ≤ M ∧ 0 ≤ r ∧ ∀ n : ℕ, 1 ≤ n → ‖a n‖ ≤ M * (r ^ n / n !) :=
  Iff.rfl

theorem HasEntireCoeffSeries.summable_norm {𝕜 E : Type*} [NontriviallyNormedField 𝕜]
    [NormedAddCommGroup E] [NormedSpace 𝕜 E] {f : 𝕜 → E} {a : ℕ → E}
    (hf : HasEntireCoeffSeries 𝕜 f a) (t : 𝕜) : Summable (fun n ↦ ‖t ^ n • a n‖) :=
  (hf t).1

theorem HasEntireCoeffSeries.hasSum {𝕜 E : Type*} [NontriviallyNormedField 𝕜]
    [NormedAddCommGroup E] [NormedSpace 𝕜 E] {f : 𝕜 → E} {a : ℕ → E}
    (hf : HasEntireCoeffSeries 𝕜 f a) (t : 𝕜) : HasSum (fun n ↦ t ^ n • a n) (f t) :=
  (hf t).2

theorem HasEntireCoeffSeries.isBigO_sub_sum {𝕜 E : Type*} [NontriviallyNormedField 𝕜]
    [NormedAddCommGroup E] [NormedSpace 𝕜 E] {f : 𝕜 → E} {a : ℕ → E}
    (hf : HasEntireCoeffSeries 𝕜 f a) (N : ℕ) :
    (fun t : 𝕜 ↦ f t - ∑ k ∈ range N, t ^ k • a k) =O[𝓝 0] fun t : 𝕜 ↦ t ^ N := by
  have h := hf.hasFPowerSeriesAt.isBigO_sub_partialSum_pow N
  simp only [zero_add, oneDimSeries_partialSum] at h
  exact h.trans (Asymptotics.isBigO_iff.mpr ⟨1, Eventually.of_forall fun t ↦ by
    rw [Real.norm_of_nonneg (pow_nonneg (norm_nonneg _) _), one_mul, norm_pow]⟩)

theorem IsNormalizedExpMajorized.coeff_zero {E : Type*} [One E] [Norm E] {a : ℕ → E} {M r : ℝ}
    (ha : IsNormalizedExpMajorized a M r) : a 0 = 1 :=
  ha.1

theorem IsNormalizedExpMajorized.one_le {E : Type*} [One E] [Norm E] {a : ℕ → E} {M r : ℝ}
    (ha : IsNormalizedExpMajorized a M r) : 1 ≤ M :=
  ha.2.1

theorem IsNormalizedExpMajorized.r_nonneg {E : Type*} [One E] [Norm E] {a : ℕ → E} {M r : ℝ}
    (ha : IsNormalizedExpMajorized a M r) : 0 ≤ r :=
  ha.2.2.1

theorem IsNormalizedExpMajorized.norm_le {E : Type*} [One E] [Norm E] {a : ℕ → E} {M r : ℝ}
    (ha : IsNormalizedExpMajorized a M r) {n : ℕ} (hn : 1 ≤ n) :
    ‖a n‖ ≤ M * (r ^ n / n !) :=
  ha.2.2.2 n hn

/-- Every function `f : 𝕜 → E` analytic at `0` admits a 1D `oneDimSeries` power series at `0`. -/
theorem analyticAt_exists_oneDimSeries {𝕜 E : Type*} [NontriviallyNormedField 𝕜]
    [NormedAddCommGroup E] [NormedSpace 𝕜 E] {f : 𝕜 → E} (hf : AnalyticAt 𝕜 f 0) :
    ∃ a : ℕ → E, HasFPowerSeriesAt f (oneDimSeries 𝕜 a) 0 := by
  rcases hf with ⟨p, r, hp⟩
  refine ⟨p.coeff, ?_⟩
  have heq : oneDimSeries 𝕜 p.coeff = p := by
    ext n
    rw [← mkPiRing_apply_one_eq_self (p n)]
    rfl
  rw [heq]
  exact hp.hasFPowerSeriesAt

/-- Big-O remainder bound for `HasFPowerSeriesAt f (oneDimSeries 𝕜 a) 0`. -/
theorem hasFPowerSeriesAt_oneDimSeries_isBigO_sub_sum {𝕜 E : Type*} [NontriviallyNormedField 𝕜]
    [NormedAddCommGroup E] [NormedSpace 𝕜 E] {f : 𝕜 → E} {a : ℕ → E}
    (hf : HasFPowerSeriesAt f (oneDimSeries 𝕜 a) 0) (N : ℕ) :
    (fun t : 𝕜 ↦ f t - ∑ k ∈ range N, t ^ k • a k) =O[𝓝 0] fun t : 𝕜 ↦ t ^ N := by
  have h := hf.isBigO_sub_partialSum_pow N
  simp only [zero_add, oneDimSeries_partialSum] at h
  exact h.trans (Asymptotics.isBigO_iff.mpr ⟨1, Eventually.of_forall fun t ↦ by
    rw [Real.norm_of_nonneg (pow_nonneg (norm_nonneg _) _), one_mul, norm_pow]⟩)

/-- Uniqueness of 1D power series coefficients from `O(t^N)` vanishing along `ℝ → 𝕜`. -/
theorem hasFPowerSeriesAt_oneDimSeries_eq_zero_of_isBigO_real {𝕜 E : Type*} [RCLike 𝕜]
    [NormedAddCommGroup E] [NormedSpace 𝕜 E] {f : 𝕜 → E} {a : ℕ → E}
    (hf : HasFPowerSeriesAt f (oneDimSeries 𝕜 a) 0) {N : ℕ}
    (hO : (fun t : ℝ ↦ f (t : 𝕜)) =O[𝓝 (0 : ℝ)] fun t : ℝ ↦ t ^ N) :
    ∀ k < N, a k = 0 := by
  intro k hk
  induction k using Nat.strong_induction_on with
  | ind k ih =>
    have hsub : (fun z : 𝕜 ↦ f z - z ^ k • a k) =O[𝓝 0] fun z : 𝕜 ↦ ‖z‖ ^ (k + 1) := by
      have hps : (oneDimSeries 𝕜 a).partialSum (k + 1) = fun z : 𝕜 ↦ z ^ k • a k := by
        ext z
        rw [oneDimSeries_partialSum]
        refine Finset.sum_eq_single k (fun j hj hjk ↦ ?_) fun hmem ↦ ?_
        · have hjlt : j < k := lt_of_le_of_ne (Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)) hjk
          rw [ih j hjlt (hjlt.trans hk), smul_zero]
        · exact absurd (Finset.mem_range.mpr (Nat.lt_succ_self k)) hmem
      simpa only [zero_add, hps] using hf.isBigO_sub_partialSum_pow (k + 1)
    have hsubR : (fun t : ℝ ↦ f (t : 𝕜) - (t : 𝕜) ^ k • a k) =O[𝓝 (0 : ℝ)]
        fun t : ℝ ↦ |t| ^ (k + 1) := by
      simpa only [Function.comp_def, RCLike.norm_ofReal, Real.norm_eq_abs] using
        hsub.comp_tendsto (RCLike.continuous_ofReal.continuousAt.tendsto.mono_right (by simp))
    have hON : (fun t : ℝ ↦ f (t : 𝕜)) =O[𝓝 (0 : ℝ)] fun t : ℝ ↦ |t| ^ (k + 1) := by
      have hpow : (fun t : ℝ ↦ t ^ N) =O[𝓝 (0 : ℝ)] fun t : ℝ ↦ |t| ^ (k + 1) := by
        refine Asymptotics.isBigO_iff.mpr ⟨1, ?_⟩
        filter_upwards [Metric.ball_mem_nhds (0 : ℝ) zero_lt_one] with t ht
        have ht1 : |t| ≤ 1 := by
          simpa only [dist_zero_right, Real.norm_eq_abs] using (Metric.mem_ball.mp ht).le
        rw [Real.norm_eq_abs, abs_pow, Real.norm_eq_abs,
          abs_of_nonneg (pow_nonneg (abs_nonneg t) _), one_mul]
        exact pow_le_pow_of_le_one (abs_nonneg t) ht1 hk
      exact hO.trans hpow
    have hterm : (fun t : ℝ ↦ (t : 𝕜) ^ k • a k) =O[𝓝 (0 : ℝ)] fun t : ℝ ↦ |t| ^ (k + 1) := by
      have hd := hON.sub hsubR
      simpa only [sub_sub_cancel] using hd
    by_contra hne
    have ha_pos : 0 < ‖a k‖ := norm_pos_iff.mpr hne
    obtain ⟨C, hC_pos, hC⟩ := hterm.exists_pos
    obtain ⟨δ, hδ_pos, hδ⟩ := Metric.eventually_nhds_iff.mp hC.bound
    let t : ℝ := min (δ / 2) (‖a k‖ / (2 * C))
    have ht_pos : 0 < t := lt_min (half_pos hδ_pos) (div_pos ha_pos (by positivity))
    have ht_ball : dist t 0 < δ := by
      rw [dist_zero_right, Real.norm_eq_abs, abs_of_pos ht_pos]
      exact (min_le_left _ _).trans_lt (half_lt_self hδ_pos)
    have hle := hδ ht_ball
    simp only [Real.norm_eq_abs, abs_of_pos ht_pos, norm_smul, norm_pow, RCLike.norm_ofReal] at hle
    have hle' : t ^ k * ‖a k‖ ≤ t ^ k * (C * t) := by
      calc
        t ^ k * ‖a k‖ ≤ C * t ^ (k + 1) := hle
        _ = t ^ k * (C * t) := by rw [pow_succ]; ring
    have hca : ‖a k‖ ≤ C * t := le_of_mul_le_mul_left hle' (pow_pos ht_pos k)
    have hlt : C * t < ‖a k‖ := by
      calc
        C * t ≤ C * (‖a k‖ / (2 * C)) := mul_le_mul_of_nonneg_left (min_le_right _ _) hC_pos.le
        _ = ‖a k‖ / 2 := by field_simp [hC_pos.ne']
        _ < ‖a k‖ := half_lt_self ha_pos
    exact not_le_of_gt hlt hca

/-- Uniqueness of 1D power series coefficients from `f t - ∑ k ∈ range N, t ^ k • b k = O(t^N)`
along `ℝ → 𝕜`. -/
theorem hasFPowerSeriesAt_oneDimSeries_eq_of_isBigO_real {𝕜 E : Type*} [RCLike 𝕜]
    [NormedAddCommGroup E] [NormedSpace 𝕜 E] {f : 𝕜 → E} {a b : ℕ → E}
    (hf : HasFPowerSeriesAt f (oneDimSeries 𝕜 a) 0) {N : ℕ}
    (hO : (fun t : ℝ ↦ f (t : 𝕜) - ∑ k ∈ range N, (t : 𝕜) ^ k • b k) =O[𝓝 (0 : ℝ)]
      fun t : ℝ ↦ t ^ N) :
    ∀ k < N, a k = b k := by
  let g : 𝕜 → E := fun z ↦ ∑ k ∈ range N, z ^ k • b k
  let b' : ℕ → E := fun k ↦ if k < N then b k else 0
  have hg : HasFPowerSeriesAt g (oneDimSeries 𝕜 b') 0 := by
    rw [hasFPowerSeriesAt_iff]
    refine Eventually.of_forall fun z ↦ ?_
    rw [zero_add]
    have hsum : ∑ k ∈ range N, z ^ k • (oneDimSeries 𝕜 b').coeff k = g z := by
      refine Finset.sum_congr rfl fun k hk ↦ ?_
      have hkN : k < N := Finset.mem_range.mp hk
      rw [oneDimSeries_coeff]
      simp only [b', hkN, ↓reduceIte]
    rw [← hsum]
    refine hasSum_sum_of_ne_finset_zero fun k hk ↦ ?_
    have hkN : ¬ k < N := by simpa only [Finset.mem_range] using hk
    rw [oneDimSeries_coeff]
    simp only [b', hkN, ↓reduceIte, smul_zero]
  have hsub := hf.sub hg
  have hser : oneDimSeries 𝕜 a - oneDimSeries 𝕜 b' = oneDimSeries 𝕜 (fun k ↦ a k - b' k) := by
    ext k
    simp [oneDimSeries]
  rw [hser] at hsub
  intro k hk
  have hzero := hasFPowerSeriesAt_oneDimSeries_eq_zero_of_isBigO_real hsub hO k hk
  simpa only [b', hk, ↓reduceIte, sub_eq_zero] using hzero

/-- Argument scaling `t ↦ f (c * t)` on `HasFPowerSeriesAt f (oneDimSeries 𝕜 a) 0`. -/
theorem hasFPowerSeriesAt_oneDimSeries_comp_mul {𝕜 E : Type*} [NontriviallyNormedField 𝕜]
    [NormedAddCommGroup E] [NormedSpace 𝕜 E] {f : 𝕜 → E} {a : ℕ → E}
    (hf : HasFPowerSeriesAt f (oneDimSeries 𝕜 a) 0) (c : 𝕜) :
    HasFPowerSeriesAt (fun t ↦ f (c * t)) (oneDimSeries 𝕜 (fun n ↦ c ^ n • a n)) 0 := by
  rw [hasFPowerSeriesAt_iff] at hf ⊢
  have htend : Tendsto (fun t : 𝕜 ↦ c * t) (𝓝 0) (𝓝 0) := by
    simpa only [mul_zero] using (continuous_const_mul c).continuousAt (x := (0 : 𝕜)) |>.tendsto
  filter_upwards [htend.eventually hf] with t ht
  simpa only [zero_add, oneDimSeries_coeff, mul_pow, smul_smul, mul_comm (t ^ _) (c ^ _)] using ht

/-- Bilinear nonassociative product on `HasFPowerSeriesAt f (oneDimSeries 𝕜 a) 0`. -/
theorem hasFPowerSeriesAt_oneDimSeries_mul {𝕜 A : Type*} [RCLike 𝕜] [JordanBanachAlgebra 𝕜 A]
    {f g : 𝕜 → A} {a b : ℕ → A}
    (hf : HasFPowerSeriesAt f (oneDimSeries 𝕜 a) 0)
    (hg : HasFPowerSeriesAt g (oneDimSeries 𝕜 b) 0) :
    HasFPowerSeriesAt (fun t ↦ f t * g t) (oneDimSeries 𝕜 (cauchyMulCoeff a b)) 0 := by
  rcases hf with ⟨r₁, hr₁⟩
  rcases hg with ⟨r₂, hr₂⟩
  rw [hasFPowerSeriesAt_iff]
  have hmem₁ : Metric.eball (0 : 𝕜) r₁ ∈ 𝓝 0 := Metric.eball_mem_nhds 0 hr₁.r_pos
  have hmem₂ : Metric.eball (0 : 𝕜) r₂ ∈ 𝓝 0 := Metric.eball_mem_nhds 0 hr₂.r_pos
  filter_upwards [hmem₁, hmem₂] with t ht₁ ht₂
  have hs₁ : Summable (fun n ↦ ‖t ^ n • a n‖) := by
    have hr := (oneDimSeries 𝕜 a).summable_norm_apply
      (Metric.eball_subset_eball hr₁.r_le ht₁)
    simpa only [oneDimSeries_apply] using hr
  have hs₂ : Summable (fun n ↦ ‖t ^ n • b n‖) := by
    have hr := (oneDimSeries 𝕜 b).summable_norm_apply
      (Metric.eball_subset_eball hr₂.r_le ht₂)
    simpa only [oneDimSeries_apply] using hr
  have hfa : HasSum (fun n ↦ t ^ n • a n) (f t) := by
    simpa only [zero_add, oneDimSeries_apply] using hr₁.hasSum ht₁
  have hgb : HasSum (fun n ↦ t ^ n • b n) (g t) := by
    simpa only [zero_add, oneDimSeries_apply] using hr₂.hasSum ht₂
  have hca : f t * g t = ∑' p, JordanBanach.cauchyMul (fun n ↦ t ^ n • a n)
      (fun n ↦ t ^ n • b n) p := by
    rw [← hfa.tsum_eq, ← hgb.tsum_eq]
    exact JordanBanach.tsum_mul_tsum_eq_tsum_cauchyMul (𝕜 := 𝕜) hs₁ hs₂
  have hterm : ∀ n : ℕ, t ^ n • cauchyMulCoeff a b n =
      JordanBanach.cauchyMul (fun n ↦ t ^ n • a n) (fun n ↦ t ^ n • b n) n := fun n ↦ by
    rw [JordanBanach.cauchyMul_eq_sum_range, cauchyMulCoeff_def, Finset.smul_sum]
    refine Finset.sum_congr rfl fun k hk ↦ ?_
    have hk_le : k ≤ n := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
    rw [smul_mul_smul_comm, ← pow_add, Nat.add_sub_of_le hk_le]
  have hs0 : HasSum (JordanBanach.cauchyMul (fun n ↦ t ^ n • a n) (fun n ↦ t ^ n • b n))
      (f t * g t) := by
    rw [hca]
    exact (JordanBanach.summable_norm_cauchyMul (𝕜 := 𝕜) hs₁ hs₂).of_norm.hasSum
  simpa only [zero_add, oneDimSeries_coeff] using hs0.congr_fun fun n ↦ hterm n

/-- Quadratic-operator closure on `HasFPowerSeriesAt f (oneDimSeries 𝕜 a) 0`. -/
theorem hasFPowerSeriesAt_oneDimSeries_quadOp {𝕜 A : Type*} [RCLike 𝕜] [JordanBanachAlgebra 𝕜 A]
    {f g : 𝕜 → A} {a b : ℕ → A}
    (hf : HasFPowerSeriesAt f (oneDimSeries 𝕜 a) 0)
    (hg : HasFPowerSeriesAt g (oneDimSeries 𝕜 b) 0) :
    HasFPowerSeriesAt (fun t ↦ CommJordan.quadOp 𝕜 (f t) (g t))
      (oneDimSeries 𝕜 (quadOpCoeff 𝕜 a b)) 0 := by
  have hfct : (fun t ↦ CommJordan.quadOp 𝕜 (f t) (g t)) =
      fun t ↦ (2 : 𝕜) • (f t * (f t * g t)) - f t * f t * g t :=
    funext fun t ↦ CommJordan.quadOp_apply 𝕜 (f t) (g t)
  have hq : oneDimSeries 𝕜 (quadOpCoeff 𝕜 a b) =
      (2 : 𝕜) • oneDimSeries 𝕜 (cauchyMulCoeff a (cauchyMulCoeff a b)) -
        oneDimSeries 𝕜 (cauchyMulCoeff (cauchyMulCoeff a a) b) := by
    ext n
    simp [oneDimSeries, quadOpCoeff_def]
  rw [hfct, hq]
  exact ((hasFPowerSeriesAt_oneDimSeries_mul hf
    (hasFPowerSeriesAt_oneDimSeries_mul hf hg)).const_smul (c := (2 : 𝕜))).sub
    (hasFPowerSeriesAt_oneDimSeries_mul (hasFPowerSeriesAt_oneDimSeries_mul hf hf) hg)

end LocalSeries

end Papers.arxiv_2412_20604

end
