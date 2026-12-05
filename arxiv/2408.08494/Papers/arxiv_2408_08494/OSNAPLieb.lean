module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Yi Li, Honghao Lin, David P. Woodruff,
   "Optimal Sketching for Residual Error Estimation for Matrix and Vector Norms",
   arXiv:2408.08494, https://arxiv.org/abs/2408.08494. Original paper copyright (c) 2024 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2408_08494.Preliminaries
public import Mathlib.Analysis.Matrix.PosDef
public import Mathlib.Analysis.Matrix.Order
public import Mathlib.Analysis.Normed.Algebra.MatrixExponential
import Mathlib.Analysis.SpecialFunctions.ContinuousFunctionalCalculus.ExpLog.Order
import TauCeti.Analysis.Matrix.Entropy
import TauCeti.Analysis.Matrix.StrongSubadditivity
import TauCeti.Analysis.Matrix.Exponential.Log
import TauCeti.Analysis.Matrix.FunctionalCalculus
import TauCeti.Analysis.Normed.Algebra.MatrixExponential
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.GCongr

/-!
# Matrix Exponential Trace Inequalities & Tropp Master Tail Bound (Support for Lemma 3.5(3))

This module derives the self-contained matrix concentration toolkit used in the OSNAP
projection-cost-preserving sketch proof (`OSNAPPCP.lean`, Lemma 3.5(3) of `arXiv:2408.08494`):

1. **Joint convexity of quantum relative entropy** on positive definite complex matrices (from
   TauCeti's data-processing inequality `Matrix.PosDef.relativeEntropy_partialTraceRight_le`).
2. **Gibbs variational principle** and **Lieb's concavity theorem** (`X ↦ re tr exp (H + log X)`
   is concave on positive definite matrices).
3. **Tropp's master tail bound** for finite independent sums of real symmetric random matrices,
   together with intrinsic-dimension `tr(exp(A) - 1)` and symmetric `cosh` spectral bounds.

## Main results

- `Papers.arxiv_2408_08494.lieb_concavity`: Lieb's concavity theorem on complex matrices.
- `Papers.arxiv_2408_08494.tropp_master_finite_real`: Tropp's master tail bound for independent
  real symmetric random matrices on finite probability spaces.
- `Papers.arxiv_2408_08494.cosh_sub_one_le_trace_of_opNorm`: symmetric `cosh` trace-exponential
  lower bound by the spectral operator norm.
- `Papers.arxiv_2408_08494.exp_sub_one_trace_le_of_posSemidef_le`: intrinsic-dimension bound
  `tr(exp(A) - 1) ≤ exp(c) * tr(A)` for `0 ≤ A ≤ c • 1`.
-/

open Matrix MeasureTheory Matrix.OrderedSVD
open scoped BigOperators Matrix Matrix.Norms.L2Operator ComplexOrder MatrixOrder
open scoped RealInnerProductSpace

namespace Papers.arxiv_2408_08494

public section

/-! ### Block-diagonal 2-copy construction and joint convexity of quantum relative entropy -/

private def blockDiag2 {d : ℕ} (A B : Matrix (Fin d) (Fin d) ℂ) :
    Matrix (Fin d × Bool) (Fin d × Bool) ℂ :=
  Matrix.of fun p q ↦ if p.2 = q.2 then (if p.2 then B p.1 q.1 else A p.1 q.1) else 0

private lemma blockDiag2_mul {d : ℕ} (A₁ B₁ A₂ B₂ : Matrix (Fin d) (Fin d) ℂ) :
    blockDiag2 A₁ B₁ * blockDiag2 A₂ B₂ = blockDiag2 (A₁ * A₂) (B₁ * B₂) := by
  ext ⟨i, b₁⟩ ⟨j, b₂⟩
  simp only [blockDiag2, Matrix.mul_apply, Matrix.of_apply, Fintype.sum_prod_type, Fintype.sum_bool]
  cases b₁ <;> cases b₂ <;> simp

private lemma blockDiag2_pow {d : ℕ} (A B : Matrix (Fin d) (Fin d) ℂ) (k : ℕ) :
    (blockDiag2 A B) ^ k = blockDiag2 (A ^ k) (B ^ k) := by
  induction k with
  | zero =>
    ext ⟨i, b₁⟩ ⟨j, b₂⟩
    cases b₁ <;> cases b₂ <;> simp [blockDiag2, Matrix.one_apply]
  | succ k ih =>
    rw [pow_succ, pow_succ, pow_succ, ih, blockDiag2_mul]

private lemma blockDiag2_exp {d : ℕ} (A B : Matrix (Fin d) (Fin d) ℂ) :
    NormedSpace.exp (blockDiag2 A B) = blockDiag2 (NormedSpace.exp A) (NormedSpace.exp B) := by
  ext ⟨i, b₁⟩ ⟨j, b₂⟩
  have h1 := Matrix.exp_series_hasSum_exp_apply (blockDiag2 A B) (i, b₁) (j, b₂)
  by_cases hb : b₁ = b₂
  · subst hb
    cases b₁
    · have h2 := Matrix.exp_series_hasSum_exp_apply A i j
      have heq : (fun k : ℕ ↦ (k.factorial⁻¹ : ℚ) • ((blockDiag2 A B) ^ k) (i, false) (j, false)) =
          (fun k : ℕ ↦ (k.factorial⁻¹ : ℚ) • (A ^ k) i j) := by
        ext k; rw [blockDiag2_pow]; simp [blockDiag2]
      rw [heq] at h1
      simpa [blockDiag2] using h1.unique h2
    · have h2 := Matrix.exp_series_hasSum_exp_apply B i j
      have heq : (fun k : ℕ ↦ (k.factorial⁻¹ : ℚ) • ((blockDiag2 A B) ^ k) (i, true) (j, true)) =
          (fun k : ℕ ↦ (k.factorial⁻¹ : ℚ) • (B ^ k) i j) := by
        ext k; rw [blockDiag2_pow]; simp [blockDiag2]
      rw [heq] at h1
      simpa [blockDiag2] using h1.unique h2
  · have hzero : (fun k : ℕ ↦ (k.factorial⁻¹ : ℚ) • ((blockDiag2 A B) ^ k) (i, b₁) (j, b₂)) =
        fun _ ↦ (0 : ℂ) := by
      ext k; rw [blockDiag2_pow]; simp [blockDiag2, hb]
    rw [hzero] at h1
    simpa [blockDiag2, hb] using h1.unique hasSum_zero

private lemma blockDiag2_isHermitian {d : ℕ} {A B : Matrix (Fin d) (Fin d) ℂ}
    (hA : A.IsHermitian) (hB : B.IsHermitian) : (blockDiag2 A B).IsHermitian := by
  ext ⟨i, b₁⟩ ⟨j, b₂⟩
  simp only [Matrix.conjTranspose_apply, blockDiag2, Matrix.of_apply]
  cases b₁ <;> cases b₂
  · simp only [↓reduceIte, Bool.false_eq_true, RCLike.star_def]
    exact congrFun (congrFun hA i) j
  · simp
  · simp
  · simp only [↓reduceIte, RCLike.star_def]
    exact congrFun (congrFun hB i) j

private lemma blockDiag2_posDef {d : ℕ} {A B : Matrix (Fin d) (Fin d) ℂ}
    (hA : A.PosDef) (hB : B.PosDef) : (blockDiag2 A B).PosDef := by
  refine Matrix.posDef_iff_dotProduct_mulVec.mpr
    ⟨blockDiag2_isHermitian hA.isHermitian hB.isHermitian, fun x hx ↦ ?_⟩
  let x₀ : Fin d → ℂ := fun i ↦ x (i, false)
  let x₁ : Fin d → ℂ := fun i ↦ x (i, true)
  have hq : star x ⬝ᵥ blockDiag2 A B *ᵥ x =
      star x₀ ⬝ᵥ A *ᵥ x₀ + star x₁ ⬝ᵥ B *ᵥ x₁ := by
    simp only [dotProduct, Matrix.mulVec, Fintype.sum_prod_type, Fintype.sum_bool, Pi.star_apply,
      blockDiag2, Matrix.of_apply, x₀, x₁]
    simp [Finset.sum_add_distrib, add_comm]
  rw [hq]
  have hne : x₀ ≠ 0 ∨ x₁ ≠ 0 := by
    by_contra h
    push Not at h
    apply hx
    ext ⟨i, b⟩
    cases b
    · exact congrFun h.1 i
    · exact congrFun h.2 i
  have h0 : 0 ≤ star x₀ ⬝ᵥ A *ᵥ x₀ := hA.posSemidef.dotProduct_mulVec_nonneg x₀
  have h1 : 0 ≤ star x₁ ⬝ᵥ B *ᵥ x₁ := hB.posSemidef.dotProduct_mulVec_nonneg x₁
  rcases hne with hne₀ | hne₁
  · exact add_pos_of_pos_of_nonneg ((Matrix.posDef_iff_dotProduct_mulVec.mp hA).2 hne₀) h1
  · exact add_pos_of_nonneg_of_pos h0 ((Matrix.posDef_iff_dotProduct_mulVec.mp hB).2 hne₁)

private lemma blockDiag2_partialTraceRight {d : ℕ} (A B : Matrix (Fin d) (Fin d) ℂ) :
    (blockDiag2 A B).partialTraceRight = A + B := by
  ext i j
  simp [Matrix.partialTraceRight_apply, blockDiag2, add_comm]

private lemma blockDiag2_trace {d : ℕ} (A B : Matrix (Fin d) (Fin d) ℂ) :
    (blockDiag2 A B).trace = A.trace + B.trace := by
  simp [Matrix.trace, Matrix.diag, Fintype.sum_prod_type, blockDiag2,
    Finset.sum_add_distrib, add_comm]

private lemma blockDiag2_sub {d : ℕ} (A₁ B₁ A₂ B₂ : Matrix (Fin d) (Fin d) ℂ) :
    blockDiag2 A₁ B₁ - blockDiag2 A₂ B₂ = blockDiag2 (A₁ - A₂) (B₁ - B₂) := by
  ext ⟨i, b₁⟩ ⟨j, b₂⟩
  cases b₁ <;> cases b₂ <;> simp [blockDiag2]

private lemma blockDiag2_cfc_log {d : ℕ} {A B : Matrix (Fin d) (Fin d) ℂ}
    (hA : A.PosDef) (hB : B.PosDef) :
    cfc Real.log (blockDiag2 A B) = blockDiag2 (cfc Real.log A) (cfc Real.log B) := by
  have hH : (blockDiag2 (cfc Real.log A) (cfc Real.log B)).IsHermitian :=
    blockDiag2_isHermitian (cfc_predicate Real.log A) (cfc_predicate Real.log B)
  have hexp : NormedSpace.exp (blockDiag2 (cfc Real.log A) (cfc Real.log B)) = blockDiag2 A B := by
    rw [blockDiag2_exp, hA.exp_cfc_log, hB.exp_cfc_log]
  rw [← hexp]
  exact hH.cfc_log_exp

private lemma posDef_smul_real {d : ℕ} {A : Matrix (Fin d) (Fin d) ℂ}
    (hA : A.PosDef) {c : ℝ} (hc : 0 < c) : (c • A).PosDef := by
  have hsc : (c • A : Matrix (Fin d) (Fin d) ℂ) = (c : ℂ) • A := by
    ext i j; simp [Complex.real_smul]
  rw [hsc]
  exact hA.smul (by exact_mod_cast hc)

private lemma convex_posDef_complex {d : ℕ} :
    Convex ℝ { X : Matrix (Fin d) (Fin d) ℂ | X.PosDef } := by
  intro X₁ hX₁ X₂ hX₂ a b ha hb hab
  rcases eq_or_lt_of_le ha with rfl | ha_pos
  · have hb1 : b = 1 := by linarith
    subst hb1; simpa using hX₂
  rcases eq_or_lt_of_le hb with rfl | hb_pos
  · have ha1 : a = 1 := by linarith
    subst ha1; simpa using hX₁
  exact (posDef_smul_real hX₁ ha_pos).add (posDef_smul_real hX₂ hb_pos)

private lemma cfc_log_smul_pos {d : ℕ} {A : Matrix (Fin d) (Fin d) ℂ}
    (hA : A.PosDef) {c : ℝ} (hc : 0 < c) :
    cfc Real.log (c • A) = Real.log c • (1 : Matrix (Fin d) (Fin d) ℂ) + cfc Real.log A := by
  have hspec_pos : ∀ x ∈ spectrum ℝ A, 0 < x :=
    (CStarAlgebra.isStrictlyPositive_iff_isSelfAdjoint_and_spectrum_pos.mp hA.isStrictlyPositive).2
  have hSA : IsSelfAdjoint A := hA.isHermitian.isSelfAdjoint
  have hsc : c • A = cfc (fun x : ℝ ↦ c * x) A := by
    rw [cfc_const_mul c (fun x : ℝ ↦ x) A, cfc_id' ℝ A (ha := hSA)]
  have hcont_log_img : ContinuousOn Real.log ((fun x : ℝ ↦ c * x) '' spectrum ℝ A) := by
    refine Real.continuousOn_log.mono ?_
    rintro y ⟨x, hx, rfl⟩
    exact (mul_pos hc (hspec_pos x hx)).ne'
  have hcont_log : ContinuousOn Real.log (spectrum ℝ A) :=
    Real.continuousOn_log.mono fun x hx ↦ (hspec_pos x hx).ne'
  have hcomp : cfc Real.log (c • A) = cfc (fun x : ℝ ↦ Real.log (c * x)) A := by
    conv_lhs => rw [hsc]
    rw [← cfc_comp Real.log (fun x : ℝ ↦ c * x) A (hg := hcont_log_img)
      (hf := (continuous_const.mul continuous_id).continuousOn) (ha := hSA)]
    rfl
  rw [hcomp]
  have hcongr : cfc (fun x : ℝ ↦ Real.log (c * x)) A =
      cfc (fun x : ℝ ↦ Real.log c + Real.log x) A := by
    refine cfc_congr fun x hx ↦ Real.log_mul hc.ne' (hspec_pos x hx).ne'
  rw [hcongr, cfc_add (f := fun _ : ℝ ↦ Real.log c) (g := Real.log)
      (hf := continuousOn_const) (hg := hcont_log),
    cfc_const (Real.log c) A (ha := hSA)]
  ext i j
  simp [Algebra.algebraMap_eq_smul_one]

/-- **Joint convexity of quantum relative entropy** on positive definite complex matrices, derived
from TauCeti's data-processing inequality `Matrix.PosDef.relativeEntropy_partialTraceRight_le`. -/
theorem relativeEntropy_joint_convex {d : ℕ} {X₁ X₂ Y₁ Y₂ : Matrix (Fin d) (Fin d) ℂ}
    (hX₁ : X₁.PosDef) (hX₂ : X₂.PosDef) (hY₁ : Y₁.PosDef) (hY₂ : Y₂.PosDef)
    {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (hab : a + b = 1) :
    ((a • Y₁ + b • Y₂) *
      (cfc Real.log (a • Y₁ + b • Y₂) - cfc Real.log (a • X₁ + b • X₂))).trace.re ≤
      a * (Y₁ * (cfc Real.log Y₁ - cfc Real.log X₁)).trace.re +
        b * (Y₂ * (cfc Real.log Y₂ - cfc Real.log X₂)).trace.re := by
  -- `relativeEntropy_partialTraceRight_le` on 2×2 block-diagonal positive definite matrices.
  rcases eq_or_lt_of_le ha with rfl | ha_pos
  · have hb1 : b = 1 := by linarith
    subst hb1; simp
  rcases eq_or_lt_of_le hb with rfl | hb_pos
  · have ha1 : a = 1 := by linarith
    subst ha1; simp
  let ρ : Matrix (Fin d × Bool) (Fin d × Bool) ℂ := blockDiag2 (a • Y₁) (b • Y₂)
  let σ : Matrix (Fin d × Bool) (Fin d × Bool) ℂ := blockDiag2 (a • X₁) (b • X₂)
  have hρ : ρ.PosDef :=
    blockDiag2_posDef (posDef_smul_real hY₁ ha_pos) (posDef_smul_real hY₂ hb_pos)
  have hσ : σ.PosDef :=
    blockDiag2_posDef (posDef_smul_real hX₁ ha_pos) (posDef_smul_real hX₂ hb_pos)
  have hdp := hρ.relativeEntropy_partialTraceRight_le hσ
  have hρ_pt : ρ.partialTraceRight = a • Y₁ + b • Y₂ := blockDiag2_partialTraceRight _ _
  have hσ_pt : σ.partialTraceRight = a • X₁ + b • X₂ := blockDiag2_partialTraceRight _ _
  have hσ_pt_pd : σ.partialTraceRight.PosDef := by
    rw [hσ_pt]
    exact (posDef_smul_real hX₁ ha_pos).add (posDef_smul_real hX₂ hb_pos)
  rw [Matrix.relativeEntropy_of_posDef hσ_pt_pd, Matrix.relativeEntropy_of_posDef hσ] at hdp
  have hdp_real : RCLike.re (ρ.partialTraceRight *
      (cfc Real.log ρ.partialTraceRight - cfc Real.log σ.partialTraceRight)).trace ≤
      RCLike.re (ρ * (cfc Real.log ρ - cfc Real.log σ)).trace := EReal.coe_le_coe_iff.mp hdp
  rw [hρ_pt, hσ_pt] at hdp_real
  have hrhs : RCLike.re (ρ * (cfc Real.log ρ - cfc Real.log σ)).trace =
      a * (Y₁ * (cfc Real.log Y₁ - cfc Real.log X₁)).trace.re +
        b * (Y₂ * (cfc Real.log Y₂ - cfc Real.log X₂)).trace.re := by
    have hlog_diff : cfc Real.log ρ - cfc Real.log σ =
        blockDiag2 (cfc Real.log Y₁ - cfc Real.log X₁) (cfc Real.log Y₂ - cfc Real.log X₂) := by
      rw [blockDiag2_cfc_log (posDef_smul_real hY₁ ha_pos) (posDef_smul_real hY₂ hb_pos),
        blockDiag2_cfc_log (posDef_smul_real hX₁ ha_pos) (posDef_smul_real hX₂ hb_pos),
        blockDiag2_sub, cfc_log_smul_pos hY₁ ha_pos, cfc_log_smul_pos hX₁ ha_pos,
        cfc_log_smul_pos hY₂ hb_pos, cfc_log_smul_pos hX₂ hb_pos]
      simp only [add_sub_add_left_eq_sub]
    rw [hlog_diff, blockDiag2_mul, blockDiag2_trace, Matrix.smul_mul, Matrix.smul_mul,
      Matrix.trace_smul, Matrix.trace_smul]
    simp
  simpa [RCLike.re] using hdp_real.trans_eq hrhs

/-! ### Gibbs variational principle, Lieb's concavity theorem, and trace-exponential monotonicity -/

/-- **Gibbs variational principle**: for Hermitian `H` and positive definite `X, Y`,
`re tr(Y H) + re tr(Y) - D(Y ‖ X) ≤ re tr exp(H + log X)`. -/
theorem gibbs_variational_le {d : ℕ} {H X Y : Matrix (Fin d) (Fin d) ℂ}
    (hH : H.IsHermitian) (_hX : X.PosDef) (hY : Y.PosDef) :
    (Y * H).trace.re + Y.trace.re - (Y * (cfc Real.log Y - cfc Real.log X)).trace.re ≤
      (NormedSpace.exp (H + cfc Real.log X)).trace.re := by
  let L : Matrix (Fin d) (Fin d) ℂ := H + cfc Real.log X
  have hL : L.IsHermitian := hH.add (cfc_predicate Real.log X)
  let B : Matrix (Fin d) (Fin d) ℂ := NormedSpace.exp L
  have hB : B.PosDef := hL.posDef_exp
  have hklein := hY.posSemidef.re_trace_sub_trace_le_relativeEntropy hB.posSemidef
  rw [Matrix.relativeEntropy_of_posDef hB] at hklein
  have hkr : (Y.trace - B.trace).re ≤ (Y * (cfc Real.log Y - cfc Real.log B)).trace.re :=
    EReal.coe_le_coe_iff.mp hklein
  have hlogB : cfc Real.log B = H + cfc Real.log X := hL.cfc_log_exp
  rw [hlogB] at hkr
  have hdiff : Y * (cfc Real.log Y - (H + cfc Real.log X)) =
      Y * (cfc Real.log Y - cfc Real.log X) - Y * H := by
    rw [sub_add_eq_sub_sub, Matrix.mul_sub, Matrix.mul_sub, Matrix.mul_sub]
    abel
  rw [hdiff, Matrix.trace_sub, Complex.sub_re, Complex.sub_re] at hkr
  linarith

/-- Equality case of the Gibbs variational principle at `Y = exp (H + log X)`. -/
theorem gibbs_variational_eq {d : ℕ} {H X : Matrix (Fin d) (Fin d) ℂ}
    (hH : H.IsHermitian) (_hX : X.PosDef) :
    let Y := NormedSpace.exp (H + cfc Real.log X)
    (Y * H).trace.re + Y.trace.re - (Y * (cfc Real.log Y - cfc Real.log X)).trace.re =
      Y.trace.re := by
  intro Y
  have hL : (H + cfc Real.log X).IsHermitian := hH.add (cfc_predicate Real.log X)
  have hlogY : cfc Real.log Y = H + cfc Real.log X := hL.cfc_log_exp
  rw [hlogY, add_sub_cancel_right, add_sub_cancel_left]

/-- **Lieb's Concavity Theorem**: for any fixed Hermitian matrix `H : Matrix (Fin d) (Fin d) ℂ`,
the functional `X ↦ re tr exp(H + log X)` is concave on the cone of positive definite matrices. -/
theorem lieb_concavity {d : ℕ} {H : Matrix (Fin d) (Fin d) ℂ} (hH : H.IsHermitian) :
    ConcaveOn ℝ { X : Matrix (Fin d) (Fin d) ℂ | X.PosDef }
      (fun X ↦ (NormedSpace.exp (H + cfc Real.log X)).trace.re) := by
  refine ⟨convex_posDef_complex, ?_⟩
  intro X₁ hX₁ X₂ hX₂ a b ha hb hab
  let Y₁ := NormedSpace.exp (H + cfc Real.log X₁)
  let Y₂ := NormedSpace.exp (H + cfc Real.log X₂)
  have hL₁ : (H + cfc Real.log X₁).IsHermitian := hH.add (cfc_predicate Real.log X₁)
  have hL₂ : (H + cfc Real.log X₂).IsHermitian := hH.add (cfc_predicate Real.log X₂)
  have hY₁ : Y₁.PosDef := hL₁.posDef_exp
  have hY₂ : Y₂.PosDef := hL₂.posDef_exp
  have hXab : (a • X₁ + b • X₂).PosDef := convex_posDef_complex hX₁ hX₂ ha hb hab
  have hYab : (a • Y₁ + b • Y₂).PosDef := convex_posDef_complex hY₁ hY₂ ha hb hab
  have heq₁ := gibbs_variational_eq hH hX₁
  have heq₂ := gibbs_variational_eq hH hX₂
  dsimp only at heq₁ heq₂
  have hjc := relativeEntropy_joint_convex hX₁ hX₂ hY₁ hY₂ ha hb hab
  have hgibbs := gibbs_variational_le hH hXab hYab
  have hlin1 : ((a • Y₁ + b • Y₂) * H).trace.re =
      a * (Y₁ * H).trace.re + b * (Y₂ * H).trace.re := by
    rw [Matrix.add_mul, Matrix.smul_mul, Matrix.smul_mul, Matrix.trace_add,
      Matrix.trace_smul, Matrix.trace_smul]
    simp
  have hlin2 : (a • Y₁ + b • Y₂).trace.re = a * Y₁.trace.re + b * Y₂.trace.re := by
    rw [Matrix.trace_add, Matrix.trace_smul, Matrix.trace_smul]
    simp
  have h1 := congrArg (a * ·) heq₁
  have h2 := congrArg (b * ·) heq₂
  simp only [smul_eq_mul]
  change a * Y₁.trace.re + b * Y₂.trace.re ≤ _
  dsimp only [Y₁, Y₂] at h1 h2 hjc hgibbs hlin1 hlin2 ⊢
  linarith

/-- Monotonicity of `re tr exp` with respect to the Loewner order on Hermitian matrices. -/
theorem trace_exp_mono {d : ℕ} {A B : Matrix (Fin d) (Fin d) ℂ}
    (hA : A.IsHermitian) (hB : B.IsHermitian) (hAB : A ≤ B) :
    (NormedSpace.exp A).trace.re ≤ (NormedSpace.exp B).trace.re := by
  let Y := NormedSpace.exp A
  have hY : Y.PosDef := hA.posDef_exp
  have h1 : (1 : Matrix (Fin d) (Fin d) ℂ).PosDef := Matrix.PosDef.one
  have hlog1 : cfc Real.log (1 : Matrix (Fin d) (Fin d) ℂ) = 0 := by
    have h0 := (Matrix.isHermitian_zero (n := Fin d) (α := ℂ)).cfc_log_exp
    rwa [NormedSpace.exp_zero] at h0
  have hg := gibbs_variational_le hB h1 hY
  rw [hlog1, add_zero, sub_zero] at hg
  have hlogY : cfc Real.log Y = A := hA.cfc_log_exp
  rw [hlogY] at hg
  have htr_nonneg : 0 ≤ (Y * (B - A)).trace.re := by
    have hBA : (0 : Matrix (Fin d) (Fin d) ℂ) ≤ B - A := sub_nonneg.mpr hAB
    have hnn := hA.trace_exp_mul_nonneg hBA
    exact (Complex.nonneg_iff.mp hnn).1
  rw [Matrix.mul_sub, Matrix.trace_sub, Complex.sub_re] at htr_nonneg
  linarith

private lemma cfc_log_mono {d : ℕ} {A B : Matrix (Fin d) (Fin d) ℂ}
    (hA : A.PosDef) (hAB : A ≤ B) : cfc Real.log A ≤ cfc Real.log B :=
  CFC.log_le_log hAB hA.isStrictlyPositive

/-! ### Tropp's Master Tail Bound for finite independent sums -/

/-- Finite-space **Tropp's Master Tail Bound** on Hermitian complex matrices. -/
theorem tropp_master_finite_complex {d : ℕ} :
    ∀ (m : ℕ) (Ω : Fin m → Type*) [∀ j, Fintype (Ω j)]
      (p : ∀ j, Ω j → ℝ) (_hp_nn : ∀ j ω, 0 ≤ p j ω) (_hp_sum : ∀ j, ∑ ω, p j ω = 1)
      (X : ∀ j, Ω j → Matrix (Fin d) (Fin d) ℂ) (_hX : ∀ j ω, (X j ω).IsHermitian)
      (A : Fin m → Matrix (Fin d) (Fin d) ℂ) (_hA : ∀ j, (A j).IsHermitian)
      (_hmgf : ∀ j, ∑ ω, p j ω • NormedSpace.exp (X j ω) ≤ NormedSpace.exp (A j))
      (H : Matrix (Fin d) (Fin d) ℂ) (_hH : H.IsHermitian),
      ∑ ω : ∀ j, Ω j, (∏ j, p j (ω j)) *
          (NormedSpace.exp (H + ∑ j, X j (ω j))).trace.re ≤
        (NormedSpace.exp (H + ∑ j, A j)).trace.re
  | 0, Ω, _, p, _, _, X, _, A, _, _, H, _ => by
    simp
  | m + 1, Ω, _, p, hp_nn, hp_sum, X, hX, A, hA, hmgf, H, hH => by
    let e : (∀ j : Fin (m + 1), Ω j) ≃ Ω 0 × (∀ j : Fin m, Ω j.succ) :=
      { toFun := fun ω ↦ (ω 0, fun j ↦ ω j.succ)
        invFun := fun q ↦ Fin.cases q.1 q.2
        left_inv := fun ω ↦ by ext j; refine Fin.cases rfl (fun _ ↦ rfl) j
        right_inv := fun ⟨_, _⟩ ↦ rfl }
    rw [Fintype.sum_equiv e _ (fun q ↦ (p 0 q.1 * ∏ j : Fin m, p j.succ (q.2 j)) *
      (NormedSpace.exp (H + (X 0 q.1 + ∑ j : Fin m, X j.succ (q.2 j)))).trace.re)
      (fun ω ↦ by simp [e, Fin.prod_univ_succ, Fin.sum_univ_succ])]
    rw [Fintype.sum_prod_type_right]
    have hinner : ∀ ω' : ∀ j : Fin m, Ω j.succ,
        ∑ ω₀ : Ω 0, (p 0 ω₀ * ∏ j : Fin m, p j.succ (ω' j)) *
            (NormedSpace.exp (H + (X 0 ω₀ + ∑ j : Fin m, X j.succ (ω' j)))).trace.re ≤
          (∏ j : Fin m, p j.succ (ω' j)) *
            (NormedSpace.exp ((H + A 0) + ∑ j : Fin m, X j.succ (ω' j))).trace.re := by
      intro ω'
      let H' : Matrix (Fin d) (Fin d) ℂ := H + ∑ j : Fin m, X j.succ (ω' j)
      have hH' : H'.IsHermitian := by
        refine hH.add ?_
        have hsum_h : ∀ (s : Finset (Fin m)), (∑ j ∈ s, X j.succ (ω' j)).IsHermitian := by
          intro s
          classical
          induction s using Finset.induction_on with
          | empty => simp
          | insert a s ha ih => rw [Finset.sum_insert ha]; exact (hX a.succ (ω' a)).add ih
        exact hsum_h Finset.univ
      have hprod_nn : 0 ≤ ∏ j : Fin m, p j.succ (ω' j) :=
        Finset.prod_nonneg fun j _ ↦ hp_nn j.succ (ω' j)
      have hpull : (∑ ω₀ : Ω 0, (p 0 ω₀ * ∏ j : Fin m, p j.succ (ω' j)) *
            (NormedSpace.exp (H + (X 0 ω₀ + ∑ j : Fin m, X j.succ (ω' j)))).trace.re) =
          (∏ j : Fin m, p j.succ (ω' j)) *
            ∑ ω₀ : Ω 0, p 0 ω₀ *
              (NormedSpace.exp (H' + cfc Real.log (NormedSpace.exp (X 0 ω₀)))).trace.re := by
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun ω₀ _ ↦ ?_
        rw [(hX 0 ω₀).cfc_log_exp]
        have heq : H + (X 0 ω₀ + ∑ j : Fin m, X j.succ (ω' j)) = H' + X 0 ω₀ := by
          dsimp [H']; abel
        rw [heq]; ring
      rw [hpull]
      refine mul_le_mul_of_nonneg_left ?_ hprod_nn
      have hlieb := (lieb_concavity hH').le_map_sum (t := Finset.univ)
        (w := p 0) (p := fun ω₀ ↦ NormedSpace.exp (X 0 ω₀))
        (fun ω₀ _ ↦ hp_nn 0 ω₀) (hp_sum 0) (fun ω₀ _ ↦ (hX 0 ω₀).posDef_exp)
      simp only [smul_eq_mul] at hlieb
      have hM_pd : (∑ ω₀ : Ω 0, p 0 ω₀ • NormedSpace.exp (X 0 ω₀)).PosDef :=
        convex_posDef_complex.sum_mem (fun ω₀ _ ↦ hp_nn 0 ω₀) (hp_sum 0)
          (fun ω₀ _ ↦ (hX 0 ω₀).posDef_exp)
      have hlog_le : cfc Real.log (∑ ω₀ : Ω 0, p 0 ω₀ • NormedSpace.exp (X 0 ω₀)) ≤ A 0 := by
        have h1 := cfc_log_mono hM_pd (hmgf 0)
        rwa [(hA 0).cfc_log_exp] at h1
      have htr_le : (NormedSpace.exp
            (H' + cfc Real.log (∑ ω₀ : Ω 0, p 0 ω₀ • NormedSpace.exp (X 0 ω₀)))).trace.re ≤
          (NormedSpace.exp (H' + A 0)).trace.re :=
        trace_exp_mono (hH'.add (cfc_predicate Real.log _)) (hH'.add (hA 0))
          (add_le_add le_rfl hlog_le)
      have hreord : H' + A 0 = (H + A 0) + ∑ j : Fin m, X j.succ (ω' j) := by
        dsimp [H']; abel
      rw [hreord] at htr_le
      exact hlieb.trans htr_le
    calc ∑ ω' : ∀ j : Fin m, Ω j.succ, ∑ ω₀ : Ω 0,
          (p 0 ω₀ * ∏ j : Fin m, p j.succ (ω' j)) *
            (NormedSpace.exp (H + (X 0 ω₀ + ∑ j : Fin m, X j.succ (ω' j)))).trace.re
        ≤ ∑ ω' : ∀ j : Fin m, Ω j.succ, (∏ j : Fin m, p j.succ (ω' j)) *
            (NormedSpace.exp ((H + A 0) + ∑ j : Fin m, X j.succ (ω' j))).trace.re :=
          Finset.sum_le_sum fun ω' _ ↦ hinner ω'
      _ ≤ (NormedSpace.exp ((H + A 0) + ∑ j : Fin m, A j.succ)).trace.re :=
          tropp_master_finite_complex m (fun j ↦ Ω j.succ) (fun j ↦ p j.succ)
            (fun j ↦ hp_nn j.succ) (fun j ↦ hp_sum j.succ)
            (fun j ↦ X j.succ) (fun j ↦ hX j.succ)
            (fun j ↦ A j.succ) (fun j ↦ hA j.succ)
            (fun j ↦ hmgf j.succ) (H + A 0) (hH.add (hA 0))
      _ = (NormedSpace.exp (H + ∑ j : Fin (m + 1), A j)).trace.re := by
          rw [Fin.sum_univ_succ, add_assoc]

/-! ### Real-to-complex transfer and real symmetric matrix exponential inequalities -/

private lemma map_ofReal_mul {d : ℕ} (A B : Matrix (Fin d) (Fin d) ℝ) :
    (A * B).map Complex.ofReal = A.map Complex.ofReal * B.map Complex.ofReal := by
  ext i j; simp [Matrix.mul_apply, Complex.ofReal_sum]

private lemma map_ofReal_pow {d : ℕ} (A : Matrix (Fin d) (Fin d) ℝ) (k : ℕ) :
    (A ^ k).map Complex.ofReal = (A.map Complex.ofReal) ^ k := by
  induction k with
  | zero =>
    ext i j; by_cases h : i = j <;> simp [h]
  | succ k ih =>
    rw [pow_succ, pow_succ, map_ofReal_mul, ih]

private lemma map_ofReal_exp {d : ℕ} (A : Matrix (Fin d) (Fin d) ℝ) :
    (NormedSpace.exp A).map Complex.ofReal = NormedSpace.exp (A.map Complex.ofReal) := by
  ext i j
  have hR := Matrix.exp_series_hasSum_exp_apply A i j
  have hC := Matrix.exp_series_hasSum_exp_apply (A.map Complex.ofReal) i j
  have hmap : HasSum (fun k : ℕ ↦ Complex.ofReal ((k.factorial⁻¹ : ℚ) • (A ^ k) i j))
      (Complex.ofReal (NormedSpace.exp A i j)) :=
    hR.map (Complex.ofRealHom : ℝ →+ ℂ) Complex.continuous_ofReal
  have heq : (fun k : ℕ ↦ Complex.ofReal ((k.factorial⁻¹ : ℚ) • (A ^ k) i j)) =
      (fun k : ℕ ↦ (k.factorial⁻¹ : ℚ) • ((A.map Complex.ofReal) ^ k) i j) := by
    ext k
    rw [← map_ofReal_pow]
    simp [Rat.smul_def]
  rw [heq] at hmap
  simpa [Matrix.map_apply] using hmap.unique hC

private lemma map_ofReal_isHermitian {d : ℕ} {A : Matrix (Fin d) (Fin d) ℝ}
    (hA : A.IsHermitian) : (A.map Complex.ofReal).IsHermitian := by
  ext i j
  simp only [Matrix.conjTranspose_apply, Matrix.map_apply, Complex.star_def, Complex.conj_ofReal]
  exact congrArg Complex.ofReal (congrFun (congrFun hA i) j)

private lemma map_ofReal_posSemidef {d : ℕ} {A : Matrix (Fin d) (Fin d) ℝ}
    (hA : A.PosSemidef) : (A.map Complex.ofReal).PosSemidef := by
  refine Matrix.posSemidef_iff_dotProduct_mulVec.mpr
    ⟨map_ofReal_isHermitian hA.isHermitian, fun x ↦ ?_⟩
  let u : Fin d → ℝ := fun i ↦ (x i).re
  let v : Fin d → ℝ := fun i ↦ (x i).im
  have hre : (star x ⬝ᵥ (A.map Complex.ofReal) *ᵥ x).re =
      u ⬝ᵥ A *ᵥ u + v ⬝ᵥ A *ᵥ v := by
    simp only [dotProduct, Matrix.mulVec, Matrix.map_apply, Pi.star_apply, Complex.star_def,
      Complex.re_sum, Finset.mul_sum, u, v]
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    simp [Complex.mul_re, Complex.conj_re, Complex.conj_im]
  have him : (star x ⬝ᵥ (A.map Complex.ofReal) *ᵥ x).im = 0 := by
    have hH := map_ofReal_isHermitian hA.isHermitian
    have hconj : star (star x ⬝ᵥ (A.map Complex.ofReal) *ᵥ x) =
        star x ⬝ᵥ (A.map Complex.ofReal) *ᵥ x := by
      conv_lhs => rw [star_dotProduct, star_star, Matrix.star_mulVec, hH.eq, ← dotProduct_mulVec]
    have := congrArg Complex.im hconj
    simp only [Complex.star_def, Complex.conj_im] at this
    linarith
  rw [Complex.nonneg_iff]
  refine ⟨?_, him.symm⟩
  rw [hre]
  exact add_nonneg (by simpa using hA.dotProduct_mulVec_nonneg u)
    (by simpa using hA.dotProduct_mulVec_nonneg v)

private lemma map_ofReal_le {d : ℕ} {A B : Matrix (Fin d) (Fin d) ℝ}
    (hAB : (B - A).PosSemidef) : A.map Complex.ofReal ≤ B.map Complex.ofReal := by
  rw [Matrix.le_iff]
  have hsub : B.map Complex.ofReal - A.map Complex.ofReal = (B - A).map Complex.ofReal := by
    ext i j; simp
  rw [hsub]
  exact map_ofReal_posSemidef hAB

private lemma map_ofReal_trace_re {d : ℕ} (A : Matrix (Fin d) (Fin d) ℝ) :
    (A.map Complex.ofReal).trace.re = A.trace := by
  simp [Matrix.trace, Matrix.diag]

/-- **Tropp's Master Tail Bound** on real symmetric random matrices over finite product spaces. -/
theorem tropp_master_finite_real {d : ℕ} (m : ℕ) (Ω : Fin m → Type*) [∀ j, Fintype (Ω j)]
    (p : ∀ j, Ω j → ℝ) (hp_nn : ∀ j ω, 0 ≤ p j ω) (hp_sum : ∀ j, ∑ ω, p j ω = 1)
    (X : ∀ j, Ω j → Matrix (Fin d) (Fin d) ℝ) (hX : ∀ j ω, (X j ω).IsHermitian)
    (A : Fin m → Matrix (Fin d) (Fin d) ℝ) (hA : ∀ j, (A j).IsHermitian)
    (hmgf : ∀ j, (NormedSpace.exp (A j) - ∑ ω, p j ω • NormedSpace.exp (X j ω)).PosSemidef) :
    ∑ ω : ∀ j, Ω j, (∏ j, p j (ω j)) *
        (NormedSpace.exp (∑ j, X j (ω j))).trace ≤
      (NormedSpace.exp (∑ j, A j)).trace := by
  have hC := tropp_master_finite_complex m Ω p hp_nn hp_sum
    (fun j ω ↦ (X j ω).map Complex.ofReal) (fun j ω ↦ map_ofReal_isHermitian (hX j ω))
    (fun j ↦ (A j).map Complex.ofReal) (fun j ↦ map_ofReal_isHermitian (hA j))
    (fun j ↦ by
      have h1 := map_ofReal_le (hmgf j)
      have hsum : (∑ ω, p j ω • NormedSpace.exp (X j ω)).map Complex.ofReal =
          ∑ ω, p j ω • NormedSpace.exp ((X j ω).map Complex.ofReal) := by
        ext r c
        simp only [Matrix.map_apply, Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul,
          Complex.ofReal_sum, Complex.ofReal_mul, ← map_ofReal_exp]
        refine Finset.sum_congr rfl fun ω _ ↦ ?_
        simp [Complex.real_smul]
      rw [hsum, map_ofReal_exp] at h1
      exact h1)
    0 Matrix.isHermitian_zero
  simp only [zero_add] at hC
  have hsum_map : ∀ (f : Fin m → Matrix (Fin d) (Fin d) ℝ),
      (∑ j, (f j).map Complex.ofReal) = (∑ j, f j).map Complex.ofReal := by
    intro f; ext r c; simp [Matrix.sum_apply, Complex.ofReal_sum]
  simpa only [hsum_map, ← map_ofReal_exp, map_ofReal_trace_re] using hC

/-! ### Eigenvalue bounds for `NormedSpace.exp` on real symmetric matrices -/

/-- For a real symmetric matrix `A`, `NormedSpace.exp A = cfc Real.exp A`. -/
theorem isHermitian_exp_eq_cfc {d : ℕ} {A : Matrix (Fin d) (Fin d) ℝ} (hA : A.IsHermitian) :
    NormedSpace.exp A = cfc Real.exp A := by
  have hU := hA.spectral_theorem
  let U : Matrix (Fin d) (Fin d) ℝ := (hA.eigenvectorUnitary : Matrix (Fin d) (Fin d) ℝ)
  have hU_mul : U * Uᵀ = 1 := by
    simpa [U, star_eq_conjTranspose, conjTranspose_eq_transpose_of_trivial] using
      Unitary.coe_mul_star_self hA.eigenvectorUnitary
  have hU_unit : IsUnit U := Unitary.isUnit_coe (U := hA.eigenvectorUnitary)
  have hU_inv : U⁻¹ = Uᵀ := Matrix.inv_eq_right_inv hU_mul
  have hA_eq : A = U * Matrix.diagonal hA.eigenvalues * U⁻¹ := by
    rw [hU_inv]
    simpa [U, Unitary.conjStarAlgAut_apply, star_eq_conjTranspose,
      conjTranspose_eq_transpose_of_trivial, RCLike.ofReal_real_eq_id] using hU
  have hexp_eq : NormedSpace.exp A = U * Matrix.diagonal (Real.exp ∘ hA.eigenvalues) * Uᵀ := by
    conv_lhs => rw [hA_eq]
    rw [Matrix.exp_conj U _ hU_unit, hU_inv]
    have hdiag_exp : NormedSpace.exp (Matrix.diagonal hA.eigenvalues) =
        Matrix.diagonal (Real.exp ∘ hA.eigenvalues) := by
      ext i j
      have h1 := Matrix.exp_series_hasSum_exp_apply (Matrix.diagonal hA.eigenvalues) i j
      by_cases hij : i = j
      · subst hij
        have h2 := NormedSpace.expSeries_div_hasSum_exp (hA.eigenvalues i)
        have heq : (fun k : ℕ ↦ (k.factorial⁻¹ : ℚ) • ((Matrix.diagonal hA.eigenvalues) ^ k) i i) =
            (fun k : ℕ ↦ hA.eigenvalues i ^ k / (k.factorial : ℝ)) := by
          ext k
          rw [Matrix.diagonal_pow, Matrix.diagonal_apply_eq]
          simp [Rat.smul_def, div_eq_inv_mul]
        rw [heq] at h1
        simpa [Matrix.diagonal_apply_eq, Real.exp_eq_exp_ℝ] using h1.unique h2
      · have hzero :
            (fun k : ℕ ↦ (k.factorial⁻¹ : ℚ) • ((Matrix.diagonal hA.eigenvalues) ^ k) i j) =
              fun _ ↦ (0 : ℝ) := by
          ext k
          rw [Matrix.diagonal_pow, Matrix.diagonal_apply_ne _ hij, smul_zero]
        rw [hzero] at h1
        simpa [Matrix.diagonal_apply_ne _ hij] using h1.unique hasSum_zero
    rw [hdiag_exp]
  have hcfc_eq : cfc Real.exp A = U * Matrix.diagonal (Real.exp ∘ hA.eigenvalues) * Uᵀ := by
    rw [hA.cfc_eq]
    simp [U, Unitary.conjStarAlgAut_apply, star_eq_conjTranspose,
      conjTranspose_eq_transpose_of_trivial, RCLike.ofReal_real_eq_id, Matrix.IsHermitian.cfc]
  rw [hexp_eq, hcfc_eq]

/-- Eigenvalue trace formula for `NormedSpace.exp` of a real symmetric matrix. -/
theorem isHermitian_trace_exp {d : ℕ} {A : Matrix (Fin d) (Fin d) ℝ} (hA : A.IsHermitian) :
    (NormedSpace.exp A).trace = ∑ i : Fin d, Real.exp (hA.eigenvalues i) := by
  rw [isHermitian_exp_eq_cfc hA, hA.trace_cfc]
  rfl

/-- Pointwise eigenvalue comparison for `cfc` of a real symmetric matrix. -/
theorem isHermitian_cfc_posSemidef_of_nonneg {d : ℕ} {A : Matrix (Fin d) (Fin d) ℝ}
    (hA : A.IsHermitian) {f : ℝ → ℝ} (hf : ∀ i : Fin d, 0 ≤ f (hA.eigenvalues i)) :
    (cfc f A).PosSemidef := by
  rw [hA.cfc_eq]
  have hdiag : (Matrix.diagonal (f ∘ hA.eigenvalues)).PosSemidef :=
    Matrix.PosSemidef.diagonal hf
  simpa [Matrix.IsHermitian.cfc, Unitary.conjStarAlgAut_apply, star_eq_conjTranspose,
    RCLike.ofReal_real_eq_id] using
    hdiag.mul_mul_conjTranspose_same (hA.eigenvectorUnitary : Matrix (Fin d) (Fin d) ℝ)

/-- For every real symmetric matrix `B`, `1 + B ≤ exp B` in the PSD order. -/
theorem one_add_le_exp_posSemidef {d : ℕ} {B : Matrix (Fin d) (Fin d) ℝ} (hB : B.IsHermitian) :
    (NormedSpace.exp B - (1 + B)).PosSemidef := by
  have heq : NormedSpace.exp B - (1 + B) = cfc (fun x : ℝ ↦ Real.exp x - (1 + x)) B := by
    rw [isHermitian_exp_eq_cfc hB, cfc_sub (f := Real.exp) (g := fun x : ℝ ↦ 1 + x),
      cfc_add (f := fun _ : ℝ ↦ (1 : ℝ)) (g := fun x : ℝ ↦ x), cfc_const (1 : ℝ) B, cfc_id' ℝ B]
    simp
  rw [heq]
  exact isHermitian_cfc_posSemidef_of_nonneg hB fun i ↦ by
    linarith [Real.add_one_le_exp (hB.eigenvalues i)]

private lemma eigenvector_dotProduct_self {d : ℕ} {A : Matrix (Fin d) (Fin d) ℝ}
    (hA : A.IsHermitian) (i : Fin d) :
    (hA.eigenvectorBasis i : Fin d → ℝ) ⬝ᵥ (hA.eigenvectorBasis i : Fin d → ℝ) = 1 := by
  have hsq : ‖hA.eigenvectorBasis i‖ ^ 2 = 1 := by
    rw [hA.eigenvectorBasis.orthonormal.1 i, one_pow]
  rw [EuclideanSpace.norm_sq_eq] at hsq
  simpa [dotProduct, Real.norm_eq_abs, sq_abs, sq] using hsq

/-- For real symmetric PSD `X` with `X ≤ 1`, `exp X ≤ 1 + (e - 1) X` in the PSD order. -/
theorem exp_le_one_add_of_posSemidef_le_one {d : ℕ} {X : Matrix (Fin d) (Fin d) ℝ}
    (hX : X.PosSemidef) (hX1 : (1 - X).PosSemidef) :
    ((1 + (Real.exp 1 - 1) • X) - NormedSpace.exp X).PosSemidef := by
  have hH := hX.isHermitian
  have heq : (1 + (Real.exp 1 - 1) • X) - NormedSpace.exp X =
      cfc (fun x : ℝ ↦ (1 + (Real.exp 1 - 1) * x) - Real.exp x) X := by
    rw [isHermitian_exp_eq_cfc hH,
      cfc_sub (f := fun x : ℝ ↦ 1 + (Real.exp 1 - 1) * x) (g := Real.exp),
      cfc_add (f := fun _ : ℝ ↦ (1 : ℝ)) (g := fun x : ℝ ↦ (Real.exp 1 - 1) * x),
      cfc_const (1 : ℝ) X, cfc_const_mul (Real.exp 1 - 1) (fun x : ℝ ↦ x) X, cfc_id' ℝ X]
    simp
  rw [heq]
  refine isHermitian_cfc_posSemidef_of_nonneg hH fun i ↦ ?_
  have h0 : 0 ≤ hH.eigenvalues i := hX.eigenvalues_nonneg i
  have h1 : hH.eigenvalues i ≤ 1 := by
    let v : Fin d → ℝ := hH.eigenvectorBasis i
    have hv_norm : v ⬝ᵥ v = 1 := eigenvector_dotProduct_self hH i
    have hv_eig : X *ᵥ v = hH.eigenvalues i • v := hH.mulVec_eigenvectorBasis i
    have hnn := hX1.dotProduct_mulVec_nonneg v
    rw [Matrix.sub_mulVec, Matrix.one_mulVec, dotProduct_sub, hv_eig, dotProduct_smul,
      smul_eq_mul, star_trivial, hv_norm, mul_one] at hnn
    linarith
  have hconv := convexOn_exp.2 (Set.mem_univ (0 : ℝ)) (Set.mem_univ (1 : ℝ))
    (show 0 ≤ 1 - hH.eigenvalues i by linarith) h0 (by ring)
  simp only [smul_eq_mul, mul_zero, zero_add, mul_one, Real.exp_zero] at hconv
  linarith

/-- Intrinsic-dimension bound: for real symmetric PSD `A` with `A ≤ c • 1` (`0 ≤ c`),
`tr(exp(A) - 1) ≤ exp(c) * tr(A)`. -/
theorem exp_sub_one_trace_le_of_posSemidef_le {d : ℕ} {A : Matrix (Fin d) (Fin d) ℝ}
    (hA : A.PosSemidef) {c : ℝ}
    (hAc : (c • (1 : Matrix (Fin d) (Fin d) ℝ) - A).PosSemidef) :
    (NormedSpace.exp A - 1).trace ≤ Real.exp c * A.trace := by
  have hH := hA.isHermitian
  rw [Matrix.trace_sub, isHermitian_trace_exp hH, Matrix.trace_one, Fintype.card_fin]
  have htrA : A.trace = ∑ i : Fin d, hH.eigenvalues i := by
    simpa [cfc_id' ℝ A] using hH.trace_cfc id
  have hd_sum : (d : ℝ) = ∑ _i : Fin d, (1 : ℝ) := by simp
  rw [htrA, Finset.mul_sum, hd_sum, ← Finset.sum_sub_distrib]
  refine Finset.sum_le_sum fun i _ ↦ ?_
  have h0 : 0 ≤ hH.eigenvalues i := hA.eigenvalues_nonneg i
  have hle : hH.eigenvalues i ≤ c := by
    let v : Fin d → ℝ := hH.eigenvectorBasis i
    have hv_norm : v ⬝ᵥ v = 1 := eigenvector_dotProduct_self hH i
    have hv_eig : A *ᵥ v = hH.eigenvalues i • v := hH.mulVec_eigenvectorBasis i
    have hnn := hAc.dotProduct_mulVec_nonneg v
    rw [Matrix.sub_mulVec, Matrix.smul_mulVec, Matrix.one_mulVec, dotProduct_sub, dotProduct_smul,
      hv_eig, dotProduct_smul, smul_eq_mul, smul_eq_mul, star_trivial, hv_norm, mul_one,
      mul_one] at hnn
    linarith
  have h1 : Real.exp (hH.eigenvalues i) - 1 ≤ Real.exp (hH.eigenvalues i) * hH.eigenvalues i := by
    have hneg := Real.add_one_le_exp (-hH.eigenvalues i)
    have hmul := mul_le_mul_of_nonneg_left hneg (Real.exp_pos (hH.eigenvalues i)).le
    rw [← Real.exp_add, add_neg_cancel, Real.exp_zero] at hmul
    nlinarith
  exact h1.trans (mul_le_mul_of_nonneg_right (Real.exp_le_exp.mpr hle) h0)

/-- Nonnegativity and spectral-norm lower bound for `tr(exp(λ V) - 1)` when `V` is PSD. -/
theorem exp_sub_one_trace_ge_of_posSemidef_opNorm {d : ℕ} {V : Matrix (Fin d) (Fin d) ℝ}
    (hV : V.PosSemidef) {lam : ℝ} (hlam : 0 ≤ lam) :
    0 ≤ (NormedSpace.exp (lam • V) - 1).trace ∧
      ∀ {t : ℝ}, 0 < t → t ≤ spectralOpNorm V →
        Real.exp (lam * t) - 1 ≤ (NormedSpace.exp (lam • V) - 1).trace := by
  have hH := hV.isHermitian
  have hlamV : (lam • V).IsHermitian := hH.smul (IsSelfAdjoint.all _)
  have htr : (NormedSpace.exp (lam • V) - 1).trace =
      ∑ i : Fin d, (Real.exp (lam * hH.eigenvalues i) - 1) := by
    have heq : NormedSpace.exp (lam • V) = cfc (fun x : ℝ ↦ Real.exp (lam * x)) V := by
      rw [isHermitian_exp_eq_cfc hlamV]
      have hsc : lam • V = cfc (fun x : ℝ ↦ lam * x) V := by
        rw [cfc_const_mul lam (fun x : ℝ ↦ x) V, cfc_id' ℝ V]
      conv_lhs => rw [hsc]
      rw [← cfc_comp Real.exp (fun x : ℝ ↦ lam * x) V]
      rfl
    have hd_sum : (d : ℝ) = ∑ _i : Fin d, (1 : ℝ) := by simp
    rw [Matrix.trace_sub, heq, hH.trace_cfc, Matrix.trace_one, Fintype.card_fin, hd_sum,
      ← Finset.sum_sub_distrib]
    simp
  have hterm_nn : ∀ i : Fin d, 0 ≤ Real.exp (lam * hH.eigenvalues i) - 1 := fun i ↦ by
    have : 0 ≤ lam * hH.eigenvalues i := mul_nonneg hlam (hV.eigenvalues_nonneg i)
    linarith [Real.add_one_le_exp (lam * hH.eigenvalues i)]
  refine ⟨by rw [htr]; exact Finset.sum_nonneg fun i _ ↦ hterm_nn i, ?_⟩
  intro t ht hle
  have hex : ∃ i : Fin d, t ≤ hH.eigenvalues i := by
    by_contra hno
    push Not at hno
    have hop_le : spectralOpNorm V < t := by
      rw [spectralOpNorm_eq_opNorm_toEuclideanLin]
      rcases eq_or_ne d 0 with rfl | hd
      · have h0 : LinearMap.toContinuousLinearMap (Matrix.toEuclideanLin V) = 0 := by
          ext x i; exact Fin.elim0 i
        simpa [h0] using ht
      · have : Nonempty (Fin d) := ⟨⟨0, Nat.pos_of_ne_zero hd⟩⟩
        obtain ⟨i₀, _, hi₀⟩ :=
          Finset.exists_max_image Finset.univ hH.eigenvalues Finset.univ_nonempty
        have hbound : ‖LinearMap.toContinuousLinearMap (Matrix.toEuclideanLin V)‖ ≤
            hH.eigenvalues i₀ := by
          refine ContinuousLinearMap.opNorm_le_bound _ (hV.eigenvalues_nonneg i₀) fun x ↦ ?_
          change ‖Matrix.toEuclideanLin V x‖ ≤ hH.eigenvalues i₀ * ‖x‖
          have hx_sq : ‖x‖ ^ 2 = ∑ i : Fin d, ⟪hH.eigenvectorBasis i, x⟫ ^ 2 := by
            have := hH.eigenvectorBasis.sum_sq_norm_inner_right x
            simpa [Real.norm_eq_abs, sq_abs] using this.symm
          have hVx_sq : ‖Matrix.toEuclideanLin V x‖ ^ 2 =
              ∑ i : Fin d, (hH.eigenvalues i * ⟪hH.eigenvectorBasis i, x⟫) ^ 2 := by
            have h1 := hH.eigenvectorBasis.sum_sq_norm_inner_right (Matrix.toEuclideanLin V x)
            rw [← h1]
            refine Finset.sum_congr rfl fun i _ ↦ ?_
            have hsym : ⟪hH.eigenvectorBasis i, Matrix.toEuclideanLin V x⟫ =
                hH.eigenvalues i * ⟪hH.eigenvectorBasis i, x⟫ := by
              have hadj : ⟪hH.eigenvectorBasis i, Matrix.toEuclideanLin V x⟫ =
                  ⟪Matrix.toEuclideanLin V (hH.eigenvectorBasis i), x⟫ := by
                have := Matrix.toEuclideanLin_conjTranspose_eq_adjoint V
                rw [hH.eq] at this
                rw [← LinearMap.adjoint_inner_left, ← this]
              rw [hadj]
              have heig : Matrix.toEuclideanLin V (hH.eigenvectorBasis i) =
                  hH.eigenvalues i • hH.eigenvectorBasis i := by
                ext j
                have := congrFun (hH.mulVec_eigenvectorBasis i) j
                simpa [Matrix.toEuclideanLin, Matrix.toLpLin_apply] using this
              rw [heig, real_inner_smul_left]
            rw [hsym, Real.norm_eq_abs, sq_abs]
          have hsq : ‖Matrix.toEuclideanLin V x‖ ^ 2 ≤ (hH.eigenvalues i₀ * ‖x‖) ^ 2 := by
            rw [mul_pow, hx_sq, hVx_sq, Finset.mul_sum]
            refine Finset.sum_le_sum fun i _ ↦ ?_
            rw [mul_pow]
            refine mul_le_mul_of_nonneg_right ?_ (sq_nonneg _)
            exact pow_le_pow_left₀ (hV.eigenvalues_nonneg i) (hi₀ i (Finset.mem_univ i)) 2
          nlinarith [norm_nonneg (Matrix.toEuclideanLin V x),
            mul_nonneg (hV.eigenvalues_nonneg i₀) (norm_nonneg x)]
        exact hbound.trans_lt (hno i₀)
    linarith
  obtain ⟨i, hi⟩ := hex
  rw [htr]
  calc Real.exp (lam * t) - 1
      ≤ Real.exp (lam * hH.eigenvalues i) - 1 := by gcongr
    _ ≤ ∑ j : Fin d, (Real.exp (lam * hH.eigenvalues j) - 1) :=
        Finset.single_le_sum (fun j _ ↦ hterm_nn j) (Finset.mem_univ i)

/-- Symmetric `cosh` trace-exponential lower bound: for any real symmetric `M` and `θ ≥ 0`,
`tr((exp(θ M) + exp(-θ M)) / 2 - 1) ≥ 0`, and if `t ≤ spectralOpNorm M` (`t > 0`), then
`(exp(θ t) + exp(-θ t)) / 2 - 1 ≤ tr((exp(θ M) + exp(-θ M)) / 2 - 1)`. -/
theorem cosh_sub_one_le_trace_of_opNorm {d : ℕ} {M : Matrix (Fin d) (Fin d) ℝ}
    (hM : M.IsHermitian) {θ : ℝ} (hθ : 0 ≤ θ) :
    0 ≤ ((1 / 2 : ℝ) • (NormedSpace.exp (θ • M) + NormedSpace.exp (-(θ • M))) - 1).trace ∧
      ∀ {t : ℝ}, 0 < t → t ≤ spectralOpNorm M →
        (Real.exp (θ * t) + Real.exp (-(θ * t))) / 2 - 1 ≤
          ((1 / 2 : ℝ) • (NormedSpace.exp (θ • M) + NormedSpace.exp (-(θ • M))) - 1).trace := by
  have htr : ((1 / 2 : ℝ) • (NormedSpace.exp (θ • M) + NormedSpace.exp (-(θ • M))) - 1).trace =
      ∑ i : Fin d, ((Real.exp (θ * hM.eigenvalues i) + Real.exp (-(θ * hM.eigenvalues i))) / 2 -
        1) := by
    have hpos : NormedSpace.exp (θ • M) = cfc (fun x : ℝ ↦ Real.exp (θ * x)) M := by
      rw [isHermitian_exp_eq_cfc (hM.smul (IsSelfAdjoint.all _))]
      have hsc : θ • M = cfc (fun x : ℝ ↦ θ * x) M := by
        rw [cfc_const_mul θ (fun x : ℝ ↦ x) M, cfc_id' ℝ M]
      conv_lhs => rw [hsc]
      rw [← cfc_comp Real.exp (fun x : ℝ ↦ θ * x) M]; rfl
    have hneg : NormedSpace.exp (-(θ • M)) = cfc (fun x : ℝ ↦ Real.exp (-(θ * x))) M := by
      rw [← neg_smul, isHermitian_exp_eq_cfc (hM.smul (IsSelfAdjoint.all _))]
      have hsc : (-θ) • M = cfc (fun x : ℝ ↦ -(θ * x)) M := by
        have hfun : (fun x : ℝ ↦ -(θ * x)) = fun x : ℝ ↦ (-θ) * x := by ext x; ring
        rw [hfun, cfc_const_mul (-θ) (fun x : ℝ ↦ x) M, cfc_id' ℝ M]
      conv_lhs => rw [hsc]
      rw [← cfc_comp Real.exp (fun x : ℝ ↦ -(θ * x)) M]; rfl
    have hd_sum : (d : ℝ) = ∑ _i : Fin d, (1 : ℝ) := by simp
    rw [Matrix.trace_sub, Matrix.trace_smul, Matrix.trace_add, hpos, hneg, hM.trace_cfc,
      hM.trace_cfc, Matrix.trace_one, Fintype.card_fin, hd_sum, smul_eq_mul,
      ← Finset.sum_add_distrib, Finset.mul_sum, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    simp only [RCLike.ofReal_real_eq_id, id_eq]
    ring
  have hterm_nn : ∀ x : ℝ, 0 ≤ (Real.exp x + Real.exp (-x)) / 2 - 1 := fun x ↦ by
    have h1 := Real.add_one_le_exp x
    have h2 := Real.add_one_le_exp (-x)
    linarith
  refine ⟨by rw [htr]; exact Finset.sum_nonneg fun i _ ↦ hterm_nn _, ?_⟩
  intro t ht hle
  have hex : ∃ i : Fin d, t ≤ |hM.eigenvalues i| := by
    by_contra hno
    push Not at hno
    have hop_le : spectralOpNorm M < t := by
      rw [spectralOpNorm_eq_opNorm_toEuclideanLin]
      rcases eq_or_ne d 0 with rfl | hd
      · have h0 : LinearMap.toContinuousLinearMap (Matrix.toEuclideanLin M) = 0 := by
          ext x i; exact Fin.elim0 i
        simpa [h0] using ht
      · have : Nonempty (Fin d) := ⟨⟨0, Nat.pos_of_ne_zero hd⟩⟩
        obtain ⟨i₀, _, hi₀⟩ :=
          Finset.exists_max_image Finset.univ (fun i ↦ |hM.eigenvalues i|) Finset.univ_nonempty
        have hbound : ‖LinearMap.toContinuousLinearMap (Matrix.toEuclideanLin M)‖ ≤
            |hM.eigenvalues i₀| := by
          refine ContinuousLinearMap.opNorm_le_bound _ (abs_nonneg _) fun x ↦ ?_
          change ‖Matrix.toEuclideanLin M x‖ ≤ |hM.eigenvalues i₀| * ‖x‖
          have hx_sq : ‖x‖ ^ 2 = ∑ i : Fin d, ⟪hM.eigenvectorBasis i, x⟫ ^ 2 := by
            have := hM.eigenvectorBasis.sum_sq_norm_inner_right x
            simpa [Real.norm_eq_abs, sq_abs] using this.symm
          have hMx_sq : ‖Matrix.toEuclideanLin M x‖ ^ 2 =
              ∑ i : Fin d, (hM.eigenvalues i * ⟪hM.eigenvectorBasis i, x⟫) ^ 2 := by
            have h1 := hM.eigenvectorBasis.sum_sq_norm_inner_right (Matrix.toEuclideanLin M x)
            rw [← h1]
            refine Finset.sum_congr rfl fun i _ ↦ ?_
            have hsym : ⟪hM.eigenvectorBasis i, Matrix.toEuclideanLin M x⟫ =
                hM.eigenvalues i * ⟪hM.eigenvectorBasis i, x⟫ := by
              have hadj : ⟪hM.eigenvectorBasis i, Matrix.toEuclideanLin M x⟫ =
                  ⟪Matrix.toEuclideanLin M (hM.eigenvectorBasis i), x⟫ := by
                have := Matrix.toEuclideanLin_conjTranspose_eq_adjoint M
                rw [hM.eq] at this
                rw [← LinearMap.adjoint_inner_left, ← this]
              rw [hadj]
              have heig : Matrix.toEuclideanLin M (hM.eigenvectorBasis i) =
                  hM.eigenvalues i • hM.eigenvectorBasis i := by
                ext j
                have := congrFun (hM.mulVec_eigenvectorBasis i) j
                simpa [Matrix.toEuclideanLin, Matrix.toLpLin_apply] using this
              rw [heig, real_inner_smul_left]
            rw [hsym, Real.norm_eq_abs, sq_abs]
          have hsq : ‖Matrix.toEuclideanLin M x‖ ^ 2 ≤ (|hM.eigenvalues i₀| * ‖x‖) ^ 2 := by
            rw [mul_pow, hx_sq, hMx_sq, Finset.mul_sum]
            refine Finset.sum_le_sum fun i _ ↦ ?_
            rw [mul_pow, ← sq_abs (hM.eigenvalues i)]
            refine mul_le_mul_of_nonneg_right ?_ (sq_nonneg _)
            exact pow_le_pow_left₀ (abs_nonneg _) (hi₀ i (Finset.mem_univ i)) 2
          nlinarith [norm_nonneg (Matrix.toEuclideanLin M x),
            mul_nonneg (abs_nonneg (hM.eigenvalues i₀)) (norm_nonneg x)]
        exact hbound.trans_lt (hno i₀)
    linarith
  obtain ⟨i, hi⟩ := hex
  rw [htr]
  have hmono : (Real.exp (θ * t) + Real.exp (-(θ * t))) / 2 - 1 ≤
      (Real.exp (θ * hM.eigenvalues i) + Real.exp (-(θ * hM.eigenvalues i))) / 2 - 1 := by
    have hcos_even : (Real.exp (θ * hM.eigenvalues i) + Real.exp (-(θ * hM.eigenvalues i))) =
        Real.exp (θ * |hM.eigenvalues i|) + Real.exp (-(θ * |hM.eigenvalues i|)) := by
      rcases le_or_gt 0 (hM.eigenvalues i) with h | h
      · rw [abs_of_nonneg h]
      · rw [abs_of_neg h, mul_neg, neg_neg, add_comm]
    rw [hcos_even]
    have hab : θ * t ≤ θ * |hM.eigenvalues i| := mul_le_mul_of_nonneg_left hi hθ
    have hprod : 0 ≤ (Real.exp (θ * |hM.eigenvalues i|) - Real.exp (θ * t)) *
        (1 - Real.exp (-(θ * t + θ * |hM.eigenvalues i|))) := by
      refine mul_nonneg ?_ ?_
      · linarith [Real.exp_le_exp.mpr hab]
      · have hsum_nn : -(θ * t + θ * |hM.eigenvalues i|) ≤ 0 := by
          have : 0 ≤ θ * t := mul_nonneg hθ ht.le
          linarith
        linarith [Real.exp_le_one_iff.mpr hsum_nn]
    have hident : (Real.exp (θ * |hM.eigenvalues i|) - Real.exp (θ * t)) *
        (1 - Real.exp (-(θ * t + θ * |hM.eigenvalues i|))) =
        (Real.exp (θ * |hM.eigenvalues i|) + Real.exp (-(θ * |hM.eigenvalues i|))) -
          (Real.exp (θ * t) + Real.exp (-(θ * t))) := by
      have h1 : Real.exp (θ * |hM.eigenvalues i|) *
          Real.exp (-(θ * t + θ * |hM.eigenvalues i|)) = Real.exp (-(θ * t)) := by
        rw [← Real.exp_add]; congr 1; ring
      have h2 : Real.exp (θ * t) * Real.exp (-(θ * t + θ * |hM.eigenvalues i|)) =
          Real.exp (-(θ * |hM.eigenvalues i|)) := by
        rw [← Real.exp_add]; congr 1; ring
      linarith
    linarith
  exact hmono.trans (Finset.single_le_sum (fun j _ ↦ hterm_nn (θ * hM.eigenvalues j))
    (Finset.mem_univ i))

end

end Papers.arxiv_2408_08494
