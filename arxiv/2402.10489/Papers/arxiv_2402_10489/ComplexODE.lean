module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ionut Munteanu, "A simple pole-shifting
   gain matrix $K$ which avoids solving Lyapunov equations", arXiv:2402.10489,
   https://arxiv.org/abs/2402.10489. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.CStarAlgebra.Matrix
public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.Normed.Algebra.MatrixExponential
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic

import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Normed.Module.FiniteDimension
import Mathlib.Analysis.SpecialFunctions.Exponential
import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Integral.Prod
import TauCeti.Analysis.Matrix.L2OpNorm

/-!
# Complex Continuous-Time Linear ODE Variation of Constants

This module develops the continuous-time complex-matrix linear ODE variation-of-constants (Duhamel)
theory used in the formalization of Ionut Munteanu, *A simple pole-shifting gain matrix $K$ which
avoids solving Lyapunov equations* (`arXiv:2402.10489`):

1. **Matrix-exponential derivatives and continuity**: `continuous_exp_smulC`,
   `continuous_mulVec_uncurryC`, `hasDerivAt_exp_smul_mulVecC`, and
   `hasDerivAt_exp_smul_mulVecC_right`.
2. **Duhamel variation-of-constants formula and Picard uniqueness**: `linearVariationOfConstantsC`,
   continuity on compact intervals for `IntervalIntegrable` forcing
   (`continuousOn_linearVariationOfConstantsC`), integral-equation verification via Fubini's theorem
   (`integralEq_linearVariationOfConstantsC`), and uniqueness for integral and differential
   solutions (`eq_linearVariationOfConstantsC_of_integralEq`,
   `eq_linearVariationOfConstantsC_of_hasDerivAt`, `eq_exp_smul_mulVecC_of_hasDerivAt_zero`).

## Main declarations

- `Papers.arxiv_2402_10489.linearVariationOfConstantsC`,
  `Papers.arxiv_2402_10489.linearVariationOfConstantsC_def`,
  `Papers.arxiv_2402_10489.linearVariationOfConstantsC_self`,
  `Papers.arxiv_2402_10489.linearVariationOfConstantsC_zero_forcing`.
- `Papers.arxiv_2402_10489.continuous_exp_smulC`,
  `Papers.arxiv_2402_10489.continuous_mulVec_uncurryC`,
  `Papers.arxiv_2402_10489.hasDerivAt_exp_smul_mulVecC`,
  `Papers.arxiv_2402_10489.hasDerivAt_exp_smul_mulVecC_right`.
- `Papers.arxiv_2402_10489.continuousOn_linearVariationOfConstantsC`,
  `Papers.arxiv_2402_10489.integralEq_linearVariationOfConstantsC`,
  `Papers.arxiv_2402_10489.eq_linearVariationOfConstantsC_of_integralEq`,
  `Papers.arxiv_2402_10489.eq_linearVariationOfConstantsC_of_hasDerivAt`,
  `Papers.arxiv_2402_10489.eq_exp_smul_mulVecC_of_hasDerivAt_zero`.

## Source correspondence

Supports the complex linear ODE `main.tex`, Section 1, equation (1) (lines 157–161) and
Section 2 (lines 169–171 and 198–204).
-/

public section

open Filter MeasureTheory Topology
open scoped Matrix

namespace Papers.arxiv_2402_10489

section ComplexVariationOfConstants

variable {n : Type*} [Fintype n] [DecidableEq n]

/-- Continuous-time complex linear ODE variation-of-constants (Duhamel) formula
`x(t) = exp ((t - a) • A) *ᵥ x₀ + ∫ s in a..t, exp ((t - s) • A) *ᵥ f s`. -/
noncomputable def linearVariationOfConstantsC (A : Matrix n n ℂ) (f : ℝ → n → ℂ) (a : ℝ)
    (x₀ : n → ℂ) (t : ℝ) : n → ℂ :=
  NormedSpace.exp (((t - a : ℝ) : ℂ) • A) *ᵥ x₀ +
    ∫ s in a..t, NormedSpace.exp (((t - s : ℝ) : ℂ) • A) *ᵥ f s

/-- Defining integral formula for `linearVariationOfConstantsC`. -/
theorem linearVariationOfConstantsC_def (A : Matrix n n ℂ) (f : ℝ → n → ℂ) (a : ℝ) (x₀ : n → ℂ)
    (t : ℝ) :
    linearVariationOfConstantsC A f a x₀ t =
      NormedSpace.exp (((t - a : ℝ) : ℂ) • A) *ᵥ x₀ +
        ∫ s in a..t, NormedSpace.exp (((t - s : ℝ) : ℂ) • A) *ᵥ f s := by rfl

@[simp, grind =]
theorem linearVariationOfConstantsC_self (A : Matrix n n ℂ) (f : ℝ → n → ℂ) (a : ℝ)
    (x₀ : n → ℂ) :
    linearVariationOfConstantsC A f a x₀ a = x₀ := by
  simp [linearVariationOfConstantsC]

@[simp, grind =]
theorem linearVariationOfConstantsC_zero_forcing (A : Matrix n n ℂ) (a : ℝ) (x₀ : n → ℂ)
    (t : ℝ) :
    linearVariationOfConstantsC A 0 a x₀ t = NormedSpace.exp (((t - a : ℝ) : ℂ) • A) *ᵥ x₀ := by
  simp [linearVariationOfConstantsC]

private lemma exp_smul_add_mulC (A : Matrix n n ℂ) (s t : ℝ) :
    NormedSpace.exp (((s + t : ℝ) : ℂ) • A) =
      NormedSpace.exp ((s : ℂ) • A) * NormedSpace.exp ((t : ℂ) • A) := by
  rw [Complex.ofReal_add, add_smul]
  exact Matrix.exp_add_of_commute ((s : ℂ) • A) ((t : ℂ) • A)
    (((Commute.refl A).smul_left (s : ℂ)).smul_right (t : ℂ))

private lemma exp_smul_sub_mulC (A : Matrix n n ℂ) (s t : ℝ) :
    NormedSpace.exp (((s - t : ℝ) : ℂ) • A) =
      NormedSpace.exp ((s : ℂ) • A) * NormedSpace.exp (((-t : ℝ) : ℂ) • A) := by
  rw [sub_eq_add_neg, exp_smul_add_mulC]

section L2OpHelpers

open scoped Matrix.Norms.L2Operator

@[instance_reducible]
private noncomputable def l2OpNormedAlgebraRat : NormedAlgebra ℚ (Matrix n n ℂ) where
  __ := (inferInstance : Algebra ℚ (Matrix n n ℂ))
  norm_smul_le q M := by
    rw [← Rat.cast_smul_eq_qsmul ℝ q M, RCLike.real_smul_eq_coe_smul (K := ℂ), norm_smul]
    simp [← Real.norm_eq_abs, Rat.norm_cast_real]

private lemma continuous_exp_smul_l2 (A : Matrix n n ℂ) :
    Continuous fun s : ℝ ↦ NormedSpace.exp ((s : ℂ) • A) := by
  let _ : NormedAlgebra ℝ (Matrix n n ℂ) := Matrix.l2OpNormedAlgebraReal
  let _ : NormedAlgebra ℚ (Matrix n n ℂ) := l2OpNormedAlgebraRat
  have hcont : Continuous (fun s : ℝ ↦ NormedSpace.exp (s • A)) :=
    NormedSpace.exp_continuous.comp (continuous_id.smul continuous_const)
  have heq : (fun s : ℝ ↦ NormedSpace.exp ((s : ℂ) • A)) =
      fun s : ℝ ↦ NormedSpace.exp (s • A) := by
    funext s
    rw [Complex.coe_smul]
  rw [heq]
  exact hcont

private noncomputable def mulVecEvalL2CLMC (v : n → ℂ) : Matrix n n ℂ →L[ℝ] (n → ℂ) where
  toFun M := M *ᵥ v
  map_add' M₁ M₂ := Matrix.add_mulVec M₁ M₂ v
  map_smul' c M := by
    rw [RingHom.id_apply, RCLike.real_smul_eq_coe_smul (K := ℂ), Matrix.smul_mulVec]
    rfl
  cont := by
    refine continuous_pi fun i ↦ ?_
    change Continuous fun M : Matrix n n ℂ ↦ ∑ j : n, M i j * v j
    fun_prop

/-- Left-factor derivative of the complex matrix-exponential vector flow:
`d/dt (exp (t A) v) = (A * exp (t A)) v`. -/
theorem hasDerivAt_exp_smul_mulVecC (A : Matrix n n ℂ) (v : n → ℂ) (t : ℝ) :
    HasDerivAt (fun s : ℝ ↦ NormedSpace.exp ((s : ℂ) • A) *ᵥ v)
      ((A * NormedSpace.exp ((t : ℂ) • A)) *ᵥ v) t := by
  let _ : NormedAlgebra ℝ (Matrix n n ℂ) := Matrix.l2OpNormedAlgebraReal
  let _ : NormedAlgebra ℚ (Matrix n n ℂ) := l2OpNormedAlgebraRat
  let Lclm := mulVecEvalL2CLMC v
  have hexp : HasDerivAt (fun s : ℝ ↦ NormedSpace.exp (s • A)) (A * NormedSpace.exp (t • A)) t :=
    hasDerivAt_exp_smul_const' A t
  have hd := Lclm.hasFDerivAt.comp_hasDerivAt t hexp
  change HasDerivAt (fun s ↦ Lclm (NormedSpace.exp (s • A))) _ t at hd
  have heq : (fun s : ℝ ↦ Lclm (NormedSpace.exp (s • A))) =
      fun s : ℝ ↦ NormedSpace.exp ((s : ℂ) • A) *ᵥ v := by
    funext s
    change NormedSpace.exp (s • A) *ᵥ v = NormedSpace.exp ((s : ℂ) • A) *ᵥ v
    rw [Complex.coe_smul]
  rw [heq] at hd
  simpa [Lclm, mulVecEvalL2CLMC, Complex.coe_smul] using hd

/-- Right-factor derivative of the complex matrix-exponential vector flow:
`d/dt (exp (t A) v) = (exp (t A) * A) v`. -/
theorem hasDerivAt_exp_smul_mulVecC_right (A : Matrix n n ℂ) (v : n → ℂ) (t : ℝ) :
    HasDerivAt (fun s : ℝ ↦ NormedSpace.exp ((s : ℂ) • A) *ᵥ v)
      ((NormedSpace.exp ((t : ℂ) • A) * A) *ᵥ v) t := by
  let _ : NormedAlgebra ℝ (Matrix n n ℂ) := Matrix.l2OpNormedAlgebraReal
  let _ : NormedAlgebra ℚ (Matrix n n ℂ) := l2OpNormedAlgebraRat
  let Lclm := mulVecEvalL2CLMC v
  have hexp : HasDerivAt (fun s : ℝ ↦ NormedSpace.exp (s • A)) (NormedSpace.exp (t • A) * A) t :=
    hasDerivAt_exp_smul_const A t
  have hd := Lclm.hasFDerivAt.comp_hasDerivAt t hexp
  change HasDerivAt (fun s ↦ Lclm (NormedSpace.exp (s • A))) _ t at hd
  have heq : (fun s : ℝ ↦ Lclm (NormedSpace.exp (s • A))) =
      fun s : ℝ ↦ NormedSpace.exp ((s : ℂ) • A) *ᵥ v := by
    funext s
    change NormedSpace.exp (s • A) *ᵥ v = NormedSpace.exp ((s : ℂ) • A) *ᵥ v
    rw [Complex.coe_smul]
  rw [heq] at hd
  simpa [Lclm, mulVecEvalL2CLMC, Complex.coe_smul] using hd

end L2OpHelpers

/-- Continuity of `s ↦ NormedSpace.exp ((s : ℂ) • A)` for `s : ℝ`. -/
theorem continuous_exp_smulC (A : Matrix n n ℂ) :
    Continuous fun s : ℝ ↦ NormedSpace.exp ((s : ℂ) • A) :=
  continuous_exp_smul_l2 A

omit [DecidableEq n] in
/-- Joint continuity of `(M, x) ↦ M *ᵥ x` over `ℂ`. -/
theorem continuous_mulVec_uncurryC :
    Continuous fun p : Matrix n n ℂ × (n → ℂ) ↦ p.1 *ᵥ p.2 := by
  refine continuous_pi fun i ↦ ?_
  change Continuous fun p : Matrix n n ℂ × (n → ℂ) ↦ ∑ j : n, p.1 i j * p.2 j
  fun_prop

private noncomputable def evalMulVecCLMC (v : n → ℂ) : Matrix n n ℂ →L[ℝ] (n → ℂ) :=
  let L : Matrix n n ℂ →ₗ[ℝ] (n → ℂ) :=
    { toFun := fun M ↦ M *ᵥ v
      map_add' := fun M₁ M₂ ↦ Matrix.add_mulVec M₁ M₂ v
      map_smul' := fun c M ↦ by
        rw [RingHom.id_apply, RCLike.real_smul_eq_coe_smul (K := ℂ), Matrix.smul_mulVec]
        rfl }
  L.toContinuousLinearMap

private noncomputable def mulVecRealCLMC {p q : Type*} [Fintype q] (M : Matrix p q ℂ) :
    (q → ℂ) →L[ℝ] (p → ℂ) :=
  (M.mulVecLin.restrictScalars ℝ).toContinuousLinearMap

omit [DecidableEq n] in
private lemma intervalIntegrable_continuousOn_mulVecC {M : ℝ → Matrix n n ℂ} {f : ℝ → n → ℂ}
    {a b : ℝ} (hM : ContinuousOn M (Set.uIcc a b)) (hf : IntervalIntegrable f volume a b) :
    IntervalIntegrable (fun s ↦ M s *ᵥ f s) volume a b := by
  classical
  have heq : (fun s ↦ M s *ᵥ f s) =
      ∑ i : n, ∑ j : n, fun s ↦ M s i j • Pi.single i (f s j) := by
    ext s i
    simp [Matrix.mulVec, dotProduct, Pi.single_apply]
  rw [heq]
  refine IntervalIntegrable.sum Finset.univ fun i _ ↦ ?_
  refine IntervalIntegrable.sum Finset.univ fun j _ ↦ ?_
  have hMij : ContinuousOn (fun s ↦ M s i j) (Set.uIcc a b) :=
    ((continuous_apply j).comp (continuous_apply i : Continuous fun N : Matrix n n ℂ ↦ N i))
      |>.comp_continuousOn hM
  let L : (n → ℂ) →L[ℝ] (n → ℂ) :=
    ((LinearMap.single ℂ (fun _ : n ↦ ℂ) i).restrictScalars ℝ).toContinuousLinearMap.comp
      ((ContinuousLinearMap.proj (R := ℂ) j).restrictScalars ℝ)
  have hfij : IntervalIntegrable (fun s ↦ Pi.single (M := fun _ : n ↦ ℂ) i (f s j)) volume a b :=
    ⟨L.integrable_comp hf.1, L.integrable_comp hf.2⟩
  exact hfij.continuousOn_smul hMij

private lemma intervalIntegrable_exp_neg_mulVecC (A : Matrix n n ℂ) {f : ℝ → n → ℂ} {a b : ℝ}
    (hf : IntervalIntegrable f volume a b) :
    IntervalIntegrable (fun s ↦ NormedSpace.exp (((-s : ℝ) : ℂ) • A) *ᵥ f s) volume a b := by
  refine intervalIntegrable_continuousOn_mulVecC ?_ hf
  exact ((continuous_exp_smulC A).comp continuous_neg).continuousOn

private lemma linearVariationOfConstantsC_eq_exp_mulVec_add_integral (A : Matrix n n ℂ)
    {f : ℝ → n → ℂ} {a b t : ℝ} (x₀ : n → ℂ) (hab : a ≤ b) (hf : IntervalIntegrable f volume a b)
    (ht : t ∈ Set.Icc a b) :
    linearVariationOfConstantsC A f a x₀ t =
      NormedSpace.exp ((t : ℂ) • A) *ᵥ
        (NormedSpace.exp (((-a : ℝ) : ℂ) • A) *ᵥ x₀ +
          ∫ s in a..t, NormedSpace.exp (((-s : ℝ) : ℂ) • A) *ᵥ f s) := by
  have hg : IntervalIntegrable (fun s ↦ NormedSpace.exp (((-s : ℝ) : ℂ) • A) *ᵥ f s)
      volume a t :=
    (intervalIntegrable_exp_neg_mulVecC A hf).mono_set
      (Set.uIcc_subset_uIcc Set.left_mem_uIcc (by rwa [Set.uIcc_of_le hab]))
  have hcomm :
      (∫ s in a..t,
        NormedSpace.exp ((t : ℂ) • A) *ᵥ (NormedSpace.exp (((-s : ℝ) : ℂ) • A) *ᵥ f s)) =
      NormedSpace.exp ((t : ℂ) • A) *ᵥ
        (∫ s in a..t, NormedSpace.exp (((-s : ℝ) : ℂ) • A) *ᵥ f s) :=
    (mulVecRealCLMC (NormedSpace.exp ((t : ℂ) • A))).intervalIntegral_comp_comm hg
  rw [linearVariationOfConstantsC_def, Matrix.mulVec_add, Matrix.mulVec_mulVec,
    ← exp_smul_sub_mulC, ← hcomm]
  congr 1
  refine intervalIntegral.integral_congr fun s _ ↦ ?_
  rw [Matrix.mulVec_mulVec, exp_smul_sub_mulC]

/-- Continuity of `linearVariationOfConstantsC` on `[a, b]` whenever `a ≤ b` and `f` is
interval integrable on `a..b`. -/
theorem continuousOn_linearVariationOfConstantsC (A : Matrix n n ℂ) {f : ℝ → n → ℂ} {a b : ℝ}
    (x₀ : n → ℂ) (hab : a ≤ b) (hf : IntervalIntegrable f volume a b) :
    ContinuousOn (linearVariationOfConstantsC A f a x₀) (Set.Icc a b) := by
  set g : ℝ → n → ℂ := fun s ↦ NormedSpace.exp (((-s : ℝ) : ℂ) • A) *ᵥ f s
  have hg : IntervalIntegrable g volume a b := intervalIntegrable_exp_neg_mulVecC A hf
  have hg_on : IntegrableOn g (Set.uIcc a b) volume := by
    rw [Set.uIcc_of_le hab]
    exact ((intervalIntegrable_iff_integrableOn_Ioc_of_le hab).mp hg).congr_set_ae
      Ioc_ae_eq_Icc.symm
  have hprim : ContinuousOn (fun t : ℝ ↦ ∫ s in a..t, g s) (Set.Icc a b) := by
    simpa only [Set.uIcc_of_le hab] using intervalIntegral.continuousOn_primitive_interval hg_on
  have hG : ContinuousOn (fun t : ℝ ↦ NormedSpace.exp (((-a : ℝ) : ℂ) • A) *ᵥ x₀ +
      ∫ s in a..t, g s) (Set.Icc a b) :=
    continuousOn_const.add hprim
  have hprod : ContinuousOn (fun t : ℝ ↦ NormedSpace.exp ((t : ℂ) • A) *ᵥ
      (NormedSpace.exp (((-a : ℝ) : ℂ) • A) *ᵥ x₀ + ∫ s in a..t, g s))
      (Set.Icc a b) :=
    continuous_mulVec_uncurryC.comp_continuousOn ((continuous_exp_smulC A).continuousOn.prodMk hG)
  exact hprod.congr fun t ht ↦
    linearVariationOfConstantsC_eq_exp_mulVec_add_integral A x₀ hab hf ht

private lemma integralEq_forced_partC (A : Matrix n n ℂ) {f : ℝ → n → ℂ} {a t : ℝ}
    (hat : a ≤ t) (hft : IntervalIntegrable f volume a t) :
    ∫ s in a..t, A *ᵥ (∫ u in a..s, NormedSpace.exp (((s - u : ℝ) : ℂ) • A) *ᵥ f u) =
      (∫ u in a..t, NormedSpace.exp (((t - u : ℝ) : ℂ) • A) *ᵥ f u) - ∫ u in a..t, f u := by
  set g : ℝ → n → ℂ := fun u ↦ NormedSpace.exp (((-u : ℝ) : ℂ) • A) *ᵥ f u
  have hgt : IntervalIntegrable g volume a t := intervalIntegrable_exp_neg_mulVecC A hft
  let μ := volume.restrict (Set.Ioc a t)
  let K : ℝ → ℝ → n → ℂ := fun s u ↦
    if u ≤ s then (A * NormedSpace.exp ((s : ℂ) • A)) *ᵥ g u else 0
  have hmeas_set : MeasurableSet {p : ℝ × ℝ | p.2 ≤ p.1} :=
    isClosed_le continuous_snd continuous_fst |>.measurableSet
  have hg_intOn : Integrable g μ :=
    (intervalIntegrable_iff_integrableOn_Ioc_of_le hat).mp hgt
  have hK_int : Integrable (Function.uncurry K) (μ.prod μ) := by
    have hM_cont : Continuous fun s : ℝ ↦ A * NormedSpace.exp ((s : ℂ) • A) :=
      continuous_const.mul (continuous_exp_smulC A)
    let φ : Matrix n n ℂ →ₗ[ℝ] ((n → ℂ) →L[ℝ] (n → ℂ)) :=
      { toFun := mulVecRealCLMC
        map_add' := fun M₁ M₂ ↦ by ext v i; simp [mulVecRealCLMC]
        map_smul' := fun c M ↦ by
          ext v i
          change ((c • M) *ᵥ v) i = c • ((M *ᵥ v) i)
          rw [RCLike.real_smul_eq_coe_smul (K := ℂ), Matrix.smul_mulVec, Pi.smul_apply, smul_eq_mul,
            Complex.real_smul]
          rfl }
    obtain ⟨C, hC⟩ := isCompact_Icc.exists_bound_of_continuousOn
      (f := fun s : ℝ ↦ φ (A * NormedSpace.exp ((s : ℂ) • A)))
      ((φ.continuous_of_finiteDimensional.comp hM_cont).continuousOn)
    have hdom : Integrable (fun p : ℝ × ℝ ↦ max C 0 * ‖g p.2‖) (μ.prod μ) :=
      (integrable_const (max C 0)).mul_prod hg_intOn.norm
    have hK_meas : AEStronglyMeasurable (Function.uncurry K) (μ.prod μ) := by
      have heq : (fun p : ℝ × ℝ ↦ (A * NormedSpace.exp ((p.1 : ℂ) • A)) *ᵥ g p.2) =
          ∑ i : n, ∑ j : n, fun p : ℝ × ℝ ↦
            (A * NormedSpace.exp ((p.1 : ℂ) • A)) i j • Pi.single i (g p.2 j) := by
        ext p i
        simp [Matrix.mulVec, dotProduct, Pi.single_apply]
      have hbase : AEStronglyMeasurable
          (fun p : ℝ × ℝ ↦ (A * NormedSpace.exp ((p.1 : ℂ) • A)) *ᵥ g p.2) (μ.prod μ) := by
        rw [heq]
        refine Finset.aestronglyMeasurable_sum Finset.univ fun i _ ↦ ?_
        refine Finset.aestronglyMeasurable_sum Finset.univ fun j _ ↦ ?_
        have h1 : AEStronglyMeasurable
            (fun p : ℝ × ℝ ↦ (A * NormedSpace.exp ((p.1 : ℂ) • A)) i j) (μ.prod μ) :=
          (((continuous_apply j).comp (continuous_apply i)).comp hM_cont |>.comp
            continuous_fst).aestronglyMeasurable
        let L : (n → ℂ) →L[ℝ] (n → ℂ) :=
          ((LinearMap.single ℂ (fun _ : n ↦ ℂ) i).restrictScalars ℝ).toContinuousLinearMap.comp
            ((ContinuousLinearMap.proj (R := ℂ) j).restrictScalars ℝ)
        have h2 : AEStronglyMeasurable (fun p : ℝ × ℝ ↦ Pi.single (M := fun _ : n ↦ ℂ) i
            (g p.2 j)) (μ.prod μ) :=
          L.continuous.comp_aestronglyMeasurable (hg_intOn.aestronglyMeasurable.comp_snd)
        exact h1.smul h2
      exact hbase.indicator hmeas_set
    refine hdom.mono' hK_meas ?_
    have hfst : ∀ᵐ p ∂(μ.prod μ), p.1 ∈ Set.Ioc a t :=
      Measure.quasiMeasurePreserving_fst.ae (ae_restrict_mem measurableSet_Ioc)
    filter_upwards [hfst] with p hp
    by_cases hle : p.2 ≤ p.1
    · simp only [Function.uncurry, K, hle, ↓reduceIte]
      have hbound := (φ (A * NormedSpace.exp ((p.1 : ℂ) • A))).le_opNorm (g p.2)
      have hC1 : ‖φ (A * NormedSpace.exp ((p.1 : ℂ) • A))‖ ≤ max C 0 :=
        (hC p.1 (Set.Ioc_subset_Icc_self hp)).trans (le_max_left C 0)
      exact hbound.trans (mul_le_mul_of_nonneg_right hC1 (norm_nonneg _))
    · simp only [Function.uncurry, K, hle, ↓reduceIte, norm_zero]
      exact mul_nonneg (le_max_right C 0) (norm_nonneg _)
  have hswap := MeasureTheory.integral_integral_swap hK_int
  have hlhs : (∫ s, (∫ u, K s u ∂μ) ∂μ) =
      ∫ s in a..t, A *ᵥ (∫ u in a..s, NormedSpace.exp (((s - u : ℝ) : ℂ) • A) *ᵥ f u) := by
    rw [intervalIntegral.integral_of_le hat]
    refine setIntegral_congr_fun measurableSet_Ioc fun s hs ↦ ?_
    have hinner : (∫ u, K s u ∂μ) =
        ∫ u in Set.Ioc a s, (A * NormedSpace.exp ((s : ℂ) • A)) *ᵥ g u := by
      have hI : Set.Iic s ∩ Set.Ioc a t = Set.Ioc a s := Set.Iic_inter_Ioc_of_le hs.2
      change ∫ u in Set.Ioc a t, Set.indicator (Set.Iic s)
        (fun u ↦ (A * NormedSpace.exp ((s : ℂ) • A)) *ᵥ g u) u = _
      rw [setIntegral_indicator measurableSet_Iic, Set.inter_comm, hI]
    rw [hinner, ← intervalIntegral.integral_of_le hs.1.le]
    have hgs : IntervalIntegrable g volume a s :=
      hgt.mono_set (Set.uIcc_subset_uIcc Set.left_mem_uIcc
        (by rw [Set.uIcc_of_le hat]; exact Set.Ioc_subset_Icc_self hs))
    have hcomm1 : (∫ u in a..s, (A * NormedSpace.exp ((s : ℂ) • A)) *ᵥ g u) =
        (A * NormedSpace.exp ((s : ℂ) • A)) *ᵥ ∫ u in a..s, g u :=
      (mulVecRealCLMC (A * NormedSpace.exp ((s : ℂ) • A))).intervalIntegral_comp_comm hgs
    have hcomm2 : (∫ u in a..s, NormedSpace.exp ((s : ℂ) • A) *ᵥ g u) =
        NormedSpace.exp ((s : ℂ) • A) *ᵥ ∫ u in a..s, g u :=
      (mulVecRealCLMC (NormedSpace.exp ((s : ℂ) • A))).intervalIntegral_comp_comm hgs
    rw [hcomm1, ← Matrix.mulVec_mulVec, ← hcomm2]
    congr 1
    refine intervalIntegral.integral_congr fun u _ ↦ ?_
    simp only [g, Matrix.mulVec_mulVec, ← exp_smul_sub_mulC]
  have hrhs : (∫ u, (∫ s, K s u ∂μ) ∂μ) =
      (∫ u in a..t, NormedSpace.exp (((t - u : ℝ) : ℂ) • A) *ᵥ f u) - ∫ u in a..t, f u := by
    have hinner : ∀ u ∈ Set.Ioc a t, (∫ s, K s u ∂μ) =
        NormedSpace.exp (((t - u : ℝ) : ℂ) • A) *ᵥ f u - f u := by
      intro u hu
      have hI : Set.Ici u ∩ Set.Ioc a t = Set.Icc u t := by
        ext s
        simp only [Set.mem_inter_iff, Set.mem_Ici, Set.mem_Ioc, Set.mem_Icc]
        exact ⟨fun ⟨h1, _, h3⟩ ↦ ⟨h1, h3⟩, fun ⟨h1, h2⟩ ↦ ⟨h1, hu.1.trans_le h1, h2⟩⟩
      have hstep : (∫ s, K s u ∂μ) =
          ∫ s in Set.Ioc u t, (A * NormedSpace.exp ((s : ℂ) • A)) *ᵥ g u := by
        change ∫ s in Set.Ioc a t, Set.indicator (Set.Ici u)
          (fun s ↦ (A * NormedSpace.exp ((s : ℂ) • A)) *ᵥ g u) s = _
        rw [setIntegral_indicator measurableSet_Ici, Set.inter_comm, hI,
          setIntegral_congr_set Ioc_ae_eq_Icc.symm]
      rw [hstep, ← intervalIntegral.integral_of_le hu.2]
      have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt
        (f := fun s : ℝ ↦ NormedSpace.exp ((s : ℂ) • A) *ᵥ g u)
        (f' := fun s : ℝ ↦ (A * NormedSpace.exp ((s : ℂ) • A)) *ᵥ g u)
        (fun s _ ↦ hasDerivAt_exp_smul_mulVecC A (g u) s)
        (Continuous.intervalIntegrable
          ((evalMulVecCLMC (g u)).continuous.comp
            (continuous_const.mul (continuous_exp_smulC A))) u t)
      rw [hftc]
      simp only [g, Matrix.mulVec_mulVec, ← exp_smul_sub_mulC, sub_self, Complex.ofReal_zero,
        zero_smul, NormedSpace.exp_zero, Matrix.one_mulVec]
    rw [setIntegral_congr_fun measurableSet_Ioc hinner, ← intervalIntegral.integral_of_le hat]
    have h1 : IntervalIntegrable
        (fun u ↦ NormedSpace.exp (((t - u : ℝ) : ℂ) • A) *ᵥ f u) volume a t := by
      refine intervalIntegrable_continuousOn_mulVecC ?_ hft
      exact ((continuous_exp_smulC A).comp (continuous_const.sub continuous_id)).continuousOn
    exact intervalIntegral.integral_sub h1 hft
  rw [← hlhs, hswap, hrhs]

/-- Integral-equation characterization of `linearVariationOfConstantsC`: whenever `a ≤ b` and `f`
is interval integrable on `a..b`, `x(t) = x₀ + ∫ s in a..t, (A *ᵥ x s + f s)` for all
`t ∈ [a, b]`. -/
theorem integralEq_linearVariationOfConstantsC (A : Matrix n n ℂ) {f : ℝ → n → ℂ} {a b : ℝ}
    (x₀ : n → ℂ) (hab : a ≤ b) (hf : IntervalIntegrable f volume a b) :
    ∀ t ∈ Set.Icc a b,
      linearVariationOfConstantsC A f a x₀ t =
        x₀ + ∫ s in a..t, (A *ᵥ linearVariationOfConstantsC A f a x₀ s + f s) := by
  intro t ht
  have hft : IntervalIntegrable f volume a t :=
    hf.mono_set (Set.uIcc_subset_uIcc Set.left_mem_uIcc (by rwa [Set.uIcc_of_le hab]))
  have hxcont : ContinuousOn (linearVariationOfConstantsC A f a x₀) (Set.Icc a t) :=
    (continuousOn_linearVariationOfConstantsC A x₀ hab hf).mono (Set.Icc_subset_Icc_right ht.2)
  have hAx_int : IntervalIntegrable
      (fun s ↦ A *ᵥ linearVariationOfConstantsC A f a x₀ s) volume a t := by
    have hcont : ContinuousOn (fun s ↦ A *ᵥ linearVariationOfConstantsC A f a x₀ s)
        (Set.uIcc a t) := by
      rw [Set.uIcc_of_le ht.1]
      exact (mulVecRealCLMC A).continuous.comp_continuousOn hxcont
    exact hcont.intervalIntegrable
  have hhom : ∫ s in a..t, A *ᵥ (NormedSpace.exp (((s - a : ℝ) : ℂ) • A) *ᵥ x₀) =
      NormedSpace.exp (((t - a : ℝ) : ℂ) • A) *ᵥ x₀ - x₀ := by
    have hderiv : ∀ s ∈ Set.uIcc a t,
        HasDerivAt (fun r : ℝ ↦ NormedSpace.exp (((r - a : ℝ) : ℂ) • A) *ᵥ x₀)
          (A *ᵥ (NormedSpace.exp (((s - a : ℝ) : ℂ) • A) *ᵥ x₀)) s := by
      intro s _
      have hd := (hasDerivAt_exp_smul_mulVecC A x₀ (s - a)).scomp s
        ((hasDerivAt_id s).sub_const a)
      refine hd.congr_deriv ?_
      rw [one_smul, Matrix.mulVec_mulVec]
    have hint : IntervalIntegrable
        (fun s ↦ A *ᵥ (NormedSpace.exp (((s - a : ℝ) : ℂ) • A) *ᵥ x₀)) volume a t := by
      refine Continuous.intervalIntegrable ?_ a t
      exact (mulVecRealCLMC A).continuous.comp
        ((evalMulVecCLMC x₀).continuous.comp
          ((continuous_exp_smulC A).comp (continuous_id.sub continuous_const)))
    have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv hint
    simpa [sub_self, Complex.ofReal_zero, zero_smul, NormedSpace.exp_zero, Matrix.one_mulVec] using
      hftc
  have hforced := integralEq_forced_partC A ht.1 hft
  have hsplit : (∫ s in a..t, (A *ᵥ linearVariationOfConstantsC A f a x₀ s + f s)) =
      (∫ s in a..t, A *ᵥ (NormedSpace.exp (((s - a : ℝ) : ℂ) • A) *ᵥ x₀)) +
        (∫ s in a..t, A *ᵥ (∫ u in a..s, NormedSpace.exp (((s - u : ℝ) : ℂ) • A) *ᵥ f u)) +
        ∫ s in a..t, f s := by
    rw [intervalIntegral.integral_add hAx_int hft]
    congr 1
    have h1 : IntervalIntegrable
        (fun s ↦ A *ᵥ (NormedSpace.exp (((s - a : ℝ) : ℂ) • A) *ᵥ x₀)) volume a t :=
      Continuous.intervalIntegrable
        ((mulVecRealCLMC A).continuous.comp
          ((evalMulVecCLMC x₀).continuous.comp
            ((continuous_exp_smulC A).comp (continuous_id.sub continuous_const)))) a t
    have h2 : IntervalIntegrable
        (fun s ↦ A *ᵥ (∫ u in a..s, NormedSpace.exp (((s - u : ℝ) : ℂ) • A) *ᵥ f u))
        volume a t := by
      have heq : (fun s ↦ A *ᵥ (∫ u in a..s, NormedSpace.exp (((s - u : ℝ) : ℂ) • A) *ᵥ f u)) =
          fun s ↦ A *ᵥ linearVariationOfConstantsC A f a x₀ s -
            A *ᵥ (NormedSpace.exp (((s - a : ℝ) : ℂ) • A) *ᵥ x₀) := by
        ext s i
        simp [linearVariationOfConstantsC_def, Matrix.mulVec_add]
      rw [heq]
      exact hAx_int.sub h1
    rw [← intervalIntegral.integral_add h1 h2]
    refine intervalIntegral.integral_congr fun s _ ↦ ?_
    rw [linearVariationOfConstantsC_def, Matrix.mulVec_add]
  rw [hsplit, hhom, hforced, linearVariationOfConstantsC_def]
  abel

/-- Uniqueness of integral-equation solutions for complex continuous-time linear ODEs. -/
theorem eq_linearVariationOfConstantsC_of_integralEq {A : Matrix n n ℂ} {f : ℝ → n → ℂ}
    {x : ℝ → n → ℂ} {a b : ℝ} (hab : a ≤ b) (hx : ContinuousOn x (Set.Icc a b))
    (hf : IntervalIntegrable f volume a b)
    (hint : ∀ t ∈ Set.Icc a b, x t = x a + ∫ s in a..t, (A *ᵥ x s + f s)) :
    ∀ t ∈ Set.Icc a b, x t = linearVariationOfConstantsC A f a (x a) t := by
  set z : ℝ → n → ℂ := linearVariationOfConstantsC A f a (x a)
  set e : ℝ → n → ℂ := fun t ↦ x t - z t
  have hz_cont : ContinuousOn z (Set.Icc a b) :=
    continuousOn_linearVariationOfConstantsC A (x a) hab hf
  have he_cont : ContinuousOn e (Set.Icc a b) := hx.sub hz_cont
  have hz_int : ∀ t ∈ Set.Icc a b, z t = x a + ∫ s in a..t, (A *ᵥ z s + f s) :=
    integralEq_linearVariationOfConstantsC A (x a) hab hf
  have he_eq : ∀ t ∈ Set.Icc a b, e t = ∫ s in a..t, A *ᵥ e s := by
    intro t ht
    have hft : IntervalIntegrable f volume a t :=
      hf.mono_set (Set.uIcc_subset_uIcc Set.left_mem_uIcc (by rwa [Set.uIcc_of_le hab]))
    have hAx : IntervalIntegrable (fun s ↦ A *ᵥ x s) volume a t := by
      refine ContinuousOn.intervalIntegrable ?_
      rw [Set.uIcc_of_le ht.1]
      exact (mulVecRealCLMC A).continuous.comp_continuousOn
        (hx.mono (Set.Icc_subset_Icc_right ht.2))
    have hAz : IntervalIntegrable (fun s ↦ A *ᵥ z s) volume a t := by
      refine ContinuousOn.intervalIntegrable ?_
      rw [Set.uIcc_of_le ht.1]
      exact (mulVecRealCLMC A).continuous.comp_continuousOn
        (hz_cont.mono (Set.Icc_subset_Icc_right ht.2))
    calc
      e t = (x a + ∫ s in a..t, (A *ᵥ x s + f s)) - (x a + ∫ s in a..t, (A *ᵥ z s + f s)) := by
        rw [← hint t ht, ← hz_int t ht]
      _ = (∫ s in a..t, (A *ᵥ x s + f s)) - ∫ s in a..t, (A *ᵥ z s + f s) :=
        add_sub_add_left_eq_sub _ _ _
      _ = ∫ s in a..t, ((A *ᵥ x s + f s) - (A *ᵥ z s + f s)) :=
        (intervalIntegral.integral_sub (hAx.add hft) (hAz.add hft)).symm
      _ = ∫ s in a..t, A *ᵥ e s := by
        refine intervalIntegral.integral_congr fun s _ ↦ ?_
        simp [e, Matrix.mulVec_sub]
  obtain ⟨M₀, hM₀⟩ := isCompact_Icc.exists_bound_of_continuousOn he_cont
  set M : ℝ := max M₀ 0
  have hM : ∀ t ∈ Set.Icc a b, ‖e t‖ ≤ M := fun t ht ↦ (hM₀ t ht).trans (le_max_left _ _)
  set C : ℝ := ‖mulVecRealCLMC A‖
  have hC_nonneg : 0 ≤ C := norm_nonneg _
  have hiter : ∀ k : ℕ, ∀ t ∈ Set.Icc a b,
      ‖e t‖ ≤ M * (C * (t - a)) ^ k / (Nat.factorial k : ℝ) := by
    intro k
    induction k with
    | zero =>
      intro t ht
      simpa using hM t ht
    | succ k ih =>
      intro t ht
      rw [he_eq t ht]
      have hAe_int : IntervalIntegrable (fun s ↦ ‖A *ᵥ e s‖) volume a t := by
        refine ContinuousOn.intervalIntegrable ?_
        rw [Set.uIcc_of_le ht.1]
        exact ((mulVecRealCLMC A).continuous.comp_continuousOn
          (he_cont.mono (Set.Icc_subset_Icc_right ht.2))).norm
      have hbound_int : IntervalIntegrable
          (fun s ↦ C * (M * (C * (s - a)) ^ k / (Nat.factorial k : ℝ))) volume a t := by
        refine Continuous.intervalIntegrable ?_ a t
        exact continuous_const.mul ((continuous_const.mul
          ((continuous_const.mul (continuous_id.sub continuous_const)).pow k)).div_const _)
      have h1 : ‖∫ s in a..t, A *ᵥ e s‖ ≤ ∫ s in a..t, ‖A *ᵥ e s‖ :=
        intervalIntegral.norm_integral_le_integral_norm ht.1
      have h2 : (∫ s in a..t, ‖A *ᵥ e s‖) ≤
          ∫ s in a..t, C * (M * (C * (s - a)) ^ k / (Nat.factorial k : ℝ)) := by
        refine intervalIntegral.integral_mono_on ht.1 hAe_int hbound_int fun s hs ↦ ?_
        have hs' : s ∈ Set.Icc a b := ⟨hs.1, hs.2.trans ht.2⟩
        calc
          ‖A *ᵥ e s‖ ≤ C * ‖e s‖ := (mulVecRealCLMC A).le_opNorm (e s)
          _ ≤ C * (M * (C * (s - a)) ^ k / (Nat.factorial k : ℝ)) :=
            mul_le_mul_of_nonneg_left (ih s hs') hC_nonneg
      have h3 : (∫ s in a..t, C * (M * (C * (s - a)) ^ k / (Nat.factorial k : ℝ))) =
          M * (C * (t - a)) ^ (k + 1) / (Nat.factorial (k + 1) : ℝ) := by
        have hfactor : ∀ s : ℝ, C * (M * (C * (s - a)) ^ k / (Nat.factorial k : ℝ)) =
            (M * C ^ (k + 1) / (Nat.factorial k : ℝ)) * (s - a) ^ k := fun s ↦ by
          rw [mul_pow, pow_succ]
          ring
        simp_rw [hfactor, intervalIntegral.integral_const_mul]
        have hpow : (∫ s in a..t, (s - a) ^ k) = (t - a) ^ (k + 1) / ((k : ℝ) + 1) := by
          have hd : ∀ s ∈ Set.uIcc a t,
              HasDerivAt (fun r : ℝ ↦ (r - a) ^ (k + 1) / ((k : ℝ) + 1)) ((s - a) ^ k) s := by
            intro s _
            have h1 := HasDerivAt.div_const
              ((hasDerivAt_pow (k + 1) (s - a)).scomp s ((hasDerivAt_id s).sub_const a))
              ((k : ℝ) + 1)
            have hne : ((k : ℝ) + 1) ≠ 0 := by positivity
            refine h1.congr_deriv ?_
            push_cast
            rw [one_smul]
            field_simp [hne]
          have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt hd
            (Continuous.intervalIntegrable ((continuous_id.sub continuous_const).pow k) a t)
          simpa [sub_self, zero_pow (Nat.succ_ne_zero k)] using hftc
        rw [hpow, Nat.factorial_succ]
        push_cast
        rw [mul_pow]
        field_simp
      exact (h1.trans h2).trans_eq h3
  intro t ht
  have htend : Filter.Tendsto
      (fun k : ℕ ↦ M * (C * (t - a)) ^ k / (Nat.factorial k : ℝ)) Filter.atTop (nhds 0) := by
    have h0 : Filter.Tendsto
        (fun k : ℕ ↦ (C * (t - a)) ^ k / (Nat.factorial k : ℝ)) Filter.atTop (nhds 0) :=
      (Real.summable_pow_div_factorial (C * (t - a))).tendsto_atTop_zero
    simpa [mul_div_assoc] using h0.const_mul M
  have hle0 : ‖e t‖ ≤ 0 := ge_of_tendsto' htend fun k ↦ hiter k t ht
  exact sub_eq_zero.mp (norm_le_zero_iff.mp hle0)

/-- Variation-of-constants theorem for differential solutions over `ℂ`. -/
theorem eq_linearVariationOfConstantsC_of_hasDerivAt {A : Matrix n n ℂ} {f : ℝ → n → ℂ}
    {x : ℝ → n → ℂ} {a b : ℝ} (hab : a ≤ b) (hx : ContinuousOn x (Set.Icc a b))
    (hf : IntervalIntegrable f volume a b)
    (hderiv : ∀ t ∈ Set.Ioo a b, HasDerivAt x (A *ᵥ x t + f t) t) :
    ∀ t ∈ Set.Icc a b, x t = linearVariationOfConstantsC A f a (x a) t := by
  refine eq_linearVariationOfConstantsC_of_integralEq hab hx hf fun t ht ↦ ?_
  have hft : IntervalIntegrable f volume a t :=
    hf.mono_set (Set.uIcc_subset_uIcc Set.left_mem_uIcc (by rwa [Set.uIcc_of_le hab]))
  have hAx : IntervalIntegrable (fun s ↦ A *ᵥ x s) volume a t := by
    refine ContinuousOn.intervalIntegrable ?_
    rw [Set.uIcc_of_le ht.1]
    exact (mulVecRealCLMC A).continuous.comp_continuousOn (hx.mono (Set.Icc_subset_Icc_right ht.2))
  have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le ht.1
    (hx.mono (Set.Icc_subset_Icc_right ht.2))
    (fun s hs ↦ hderiv s ⟨hs.1, hs.2.trans_le ht.2⟩) (hAx.add hft)
  rw [hftc, add_sub_cancel]

/-- Homogeneous linear ODE uniqueness over `ℂ`: if `a ≤ b`, `x` is continuous on `[a, b]`, and
`x'(t) = A *ᵥ x t` on `(a, b)`, then `x t = exp (((t - a : ℝ) : ℂ) • A) *ᵥ x a` on `[a, b]`. -/
theorem eq_exp_smul_mulVecC_of_hasDerivAt_zero {A : Matrix n n ℂ} {x : ℝ → n → ℂ} {a b : ℝ}
    (hab : a ≤ b) (hx : ContinuousOn x (Set.Icc a b))
    (hderiv : ∀ t ∈ Set.Ioo a b, HasDerivAt x (A *ᵥ x t) t) :
    ∀ t ∈ Set.Icc a b, x t = NormedSpace.exp (((t - a : ℝ) : ℂ) • A) *ᵥ x a := by
  intro t ht
  have h := eq_linearVariationOfConstantsC_of_hasDerivAt hab hx
    (intervalIntegrable_const (c := (0 : n → ℂ)))
    (fun s hs ↦ by simpa using hderiv s hs) t ht
  rw [show (fun _ : ℝ ↦ (0 : n → ℂ)) = 0 from rfl,
    linearVariationOfConstantsC_zero_forcing] at h
  exact h

end ComplexVariationOfConstants

end Papers.arxiv_2402_10489
