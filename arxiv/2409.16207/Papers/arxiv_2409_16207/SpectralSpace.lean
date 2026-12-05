module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Claudia Kirch, Alexander Meier, Renate
   Meyer, Yifu Tang, "Asymptotic considerations in a Bayesian linear model with
   nonparametrically modelled time series innovations", arXiv:2409.16207 (v1),
   https://arxiv.org/abs/2409.16207. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2409_16207.Defs
public import Mathlib.Analysis.Asymptotics.Defs
public import TauCeti.Analysis.Matrix.Eigenvalues.OperatorNorm

import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Periodic
import Mathlib.Topology.ContinuousMap.Bounded.ArzelaAscoli
import Mathlib.Topology.ContinuousMap.Compact
import TauCeti.Analysis.Calculus.MeanValue

/-!
# Stationary Spectral Space, Design Matrix Scaling, and Truncation Set

This module proves the foundational properties of the even `2π`-periodic spectral extension,
Toeplitz innovation covariances, regression design-matrix scaling and Gram-matrix criterion, and
the `C^1` Lipschitz truncation space `𝒞_{τ₀,τ₁}` for Claudia Kirch, Alexander Meier, Renate
Meyer, and Yifu Tang, *"Asymptotic considerations in a Bayesian linear model with
nonparametrically modelled time series innovations"* (`arXiv:2409.16207v1`), proved under standard
Lean axioms.

## Main declarations

- **Even `2π`-periodic spectral extension and Toeplitz covariance**:
  `foldToSpecDom_neg`, `foldToSpecDom_add_two_pi`, `foldToSpecDom_periodic`,
  `continuous_foldToSpecDom`, `continuous_evenExtendSpec`, `evenExtendSpec_neg`,
  `evenExtendSpec_periodic`, `evenExtendSpec_add_two_pi`, `specAutocov_neg`,
  `specAutocov_eq_integral_neg_pi_pi`, `specAutocov_eq_two_mul_integral_Icc`,
  `trueInnovationCov_apply`, `le_minEigenvalue_trueInnovationCov`,
  `maxEigenvalue_trueInnovationCov_le`, `posDef_trueInnovationCov`.
- **Design matrix scaling and Gram-limit criterion**:
  `isDesignMatrixAssump_iff_eventually_bounds`, `tendsto_minEigenvalue_gram_atTop`,
  `exists_opNorm_design_le_sqrt`, `isLittleO_opNorm_design_exp`,
  `isLittleO_log_opNorm_design_rpow`, `HasDesignGramLimit.isDesignMatrixAssump`.
- **`C^1` Lipschitz norm and truncation set `𝒞_{τ₀,τ₁}`**:
  `IsSpecC1.hasBoundedSpecSlope`, `IsSpecC1.specLipSlope_eq_norm_deriv`,
  `abs_sub_le_specLipSlope_mul`, `norm_le_specLipNorm`, `specLipNorm_sub_le`,
  `abs_specLipNorm_sub_le`, `mem_specTruncSet_iff_sSup_inv`, `measurableSet_isSpecC1`,
  `measurableSet_specTruncSet`, `totallyBounded_specTruncSet`, `not_isClosed_specTruncSet`,
  `not_isCompact_specTruncSet`.

## Source correspondence

- `BvM.tex` (`arXiv:2409.16207v1`):
  - `\label{ass:designMatrix}` (L142–146) & `\label{stand_ass_regr}` (L150–160): design matrix
    eigenvalue sandwich, operator-norm growth bounds, and Gram-matrix convergence criterion.
  - `\label{ass:fModel}` (L163–172): even `2π`-periodic spectral extension and Toeplitz
    autocovariance representation.
  - `\label{eq:truncationSetForBvm}` (L270–275) & L1385: `C^1` Lipschitz norm properties, Borel
    measurability, precompactness (`TotallyBounded`), and non-closedness in `C([0, π], ℝ)`.
-/

public section

noncomputable section

namespace Papers.arxiv_2409_16207

open Asymptotics Filter MeasureTheory Set
open scoped Matrix Matrix.Norms.L2Operator Topology

/-! ### 1. Even `2π`-Periodic Spectral Extension and Toeplitz Innovation Covariance -/

/-- `foldToSpecDom` is `2π`-periodic: shifting by `2π` preserves the folded frequency. -/
theorem foldToSpecDom_add_two_pi (ω : ℝ) :
    foldToSpecDom (ω + 2 * Real.pi) = foldToSpecDom ω := by
  ext; rw [foldToSpecDom_def, foldToSpecDom_def]
  have hp : (2 * Real.pi : ℝ) ≠ 0 := mul_ne_zero two_ne_zero Real.pi_ne_zero
  rw [show (ω + 2 * Real.pi + Real.pi) / (2 * Real.pi) = (ω + Real.pi) / (2 * Real.pi) + 1 by
    field_simp; ring, Int.floor_add_one, Int.cast_add, Int.cast_one]
  congr 1; ring

/-- `Function.Periodic` form of `2π`-periodicity of `foldToSpecDom`. -/
theorem foldToSpecDom_periodic : Function.Periodic foldToSpecDom (2 * Real.pi) :=
  foldToSpecDom_add_two_pi

/-- Shifting by any integer multiple of `2π` leaves `foldToSpecDom` invariant. -/
theorem foldToSpecDom_add_int_mul_two_pi (ω : ℝ) (m : ℤ) :
    foldToSpecDom (ω + (m : ℝ) * (2 * Real.pi)) = foldToSpecDom ω :=
  foldToSpecDom_periodic.int_mul m ω

/-- `foldToSpecDom` is an even map `ℝ → [0, π]`. -/
theorem foldToSpecDom_neg (ω : ℝ) : foldToSpecDom (-ω) = foldToSpecDom ω := by
  ext; rw [foldToSpecDom_def, foldToSpecDom_def]
  set p : ℝ := 2 * Real.pi; have hp : 0 < p := by positivity
  set u : ℝ := (ω + Real.pi) / p; set k : ℤ := ⌊u⌋
  rw [show (-ω + Real.pi) / p = 1 - u by simp only [u, p]; field_simp; ring]
  rcases eq_or_lt_of_le (Int.floor_le u) with heq | hlt
  · have hfl : ⌊(1 : ℝ) - u⌋ = 1 - k := by
      rw [← heq, show (1 : ℝ) - (k : ℝ) = ((1 - k : ℤ) : ℝ) by push_cast; ring, Int.floor_intCast]
    have hω : ω = p * (k : ℝ) - Real.pi := by linarith [(div_eq_iff hp.ne').mp heq.symm]
    rw [hfl, Int.cast_sub, Int.cast_one, hω]; simp only [p]; congr 1; ring
  · have hfl : ⌊(1 : ℝ) - u⌋ = -k := Int.floor_eq_iff.mpr
      ⟨by push_cast; linarith [Int.lt_floor_add_one u], by push_cast; linarith⟩
    rw [hfl, Int.cast_neg, ← abs_neg]; congr 1; ring

private theorem coe_foldToSpecDom_eq_abs_of_mem_Icc {ω : ℝ}
    (hω : ω ∈ Set.Icc (-Real.pi) Real.pi) : (foldToSpecDom ω : ℝ) = |ω| := by
  rcases le_total 0 ω with h0 | h0
  · rw [coe_foldToSpecDom_of_mem ⟨h0, hω.2⟩, abs_of_nonneg h0]
  · rw [← foldToSpecDom_neg, coe_foldToSpecDom_of_mem ⟨by linarith, by linarith [hω.1]⟩,
      abs_of_nonpos h0]

private theorem coe_foldToSpecDom_eq_on_zero_two_pi {ω : ℝ}
    (hω : ω ∈ Set.Icc (0 : ℝ) (2 * Real.pi)) :
    (foldToSpecDom ω : ℝ) = Real.pi - |ω - Real.pi| := by
  rcases le_total ω Real.pi with hle | hge
  · rw [coe_foldToSpecDom_of_mem ⟨hω.1, hle⟩, abs_of_nonpos (by linarith)]; ring
  · have hper : foldToSpecDom ω = foldToSpecDom (ω - 2 * Real.pi) := by
      simpa only [sub_add_cancel] using foldToSpecDom_add_two_pi (ω - 2 * Real.pi)
    rw [hper, coe_foldToSpecDom_eq_abs_of_mem_Icc ⟨by linarith [Real.pi_pos], by linarith [hω.2]⟩,
      abs_of_nonpos (by linarith [hω.2]), abs_of_nonneg (by linarith)]; ring

/-- Continuity of the folding map `foldToSpecDom : ℝ → [0, π]`. -/
@[fun_prop]
theorem continuous_foldToSpecDom : Continuous foldToSpecDom := by
  refine Continuous.subtype_mk (continuous_iff_continuousAt.mpr fun x ↦ ?_)
    fun x ↦ (foldToSpecDom x).2
  set p : ℝ := 2 * Real.pi; set k : ℤ := ⌊(x + Real.pi) / p⌋; have hp : 0 < p := by positivity
  have hr_low : -Real.pi ≤ x - (k : ℝ) * p := by
    linarith [(le_div_iff₀ hp).mp (Int.floor_le ((x + Real.pi) / p))]
  have hr_high : x - (k : ℝ) * p < Real.pi := by
    linarith [(div_lt_iff₀ hp).mp (Int.lt_floor_add_one ((x + Real.pi) / p))]
  have hshift : ∀ (m : ℤ) (y : ℝ), foldToSpecDom y = foldToSpecDom (y - (m : ℝ) * p) :=
    fun m y ↦ by
      simpa [p, sub_add_cancel] using foldToSpecDom_add_int_mul_two_pi (y - (m : ℝ) * p) m
  rcases eq_or_lt_of_le hr_low with hr_eq | hr_gt
  · have hU : ((fun y ↦ y - ((k - 1 : ℤ) : ℝ) * p) ⁻¹' Set.Ioo 0 p) ∈ 𝓝 x :=
      (isOpen_Ioo.preimage (by fun_prop)).mem_nhds <| by
        simp only [Set.mem_preimage, Set.mem_Ioo, Int.cast_sub, Int.cast_one]
        exact ⟨by linarith [Real.pi_pos], by simp only [p] at hr_eq ⊢; linarith [Real.pi_pos]⟩
    exact ((by fun_prop : Continuous fun y : ℝ ↦
      Real.pi - |y - ((k - 1 : ℤ) : ℝ) * p - Real.pi|).continuousAt).congr
        (Filter.eventuallyEq_of_mem hU fun y hy ↦ ((congrArg Subtype.val (hshift (k - 1) y)).trans
          (coe_foldToSpecDom_eq_on_zero_two_pi (Ioo_subset_Icc_self hy))).symm)
  · have hU : ((fun y ↦ y - (k : ℝ) * p) ⁻¹' Set.Ioo (-Real.pi) Real.pi) ∈ 𝓝 x :=
      (isOpen_Ioo.preimage (by fun_prop)).mem_nhds ⟨hr_gt, hr_high⟩
    exact ((by fun_prop : Continuous fun y : ℝ ↦ |y - (k : ℝ) * p|).continuousAt).congr
      (Filter.eventuallyEq_of_mem hU fun y hy ↦ ((congrArg Subtype.val (hshift k y)).trans
        (coe_foldToSpecDom_eq_abs_of_mem_Icc (Ioo_subset_Icc_self hy))).symm)

/-- Continuity of the even `2π`-periodic extension `evenExtendSpec f` of `f : SpecFun`. -/
@[fun_prop]
theorem continuous_evenExtendSpec (f : SpecFun) : Continuous (evenExtendSpec f) := by
  rw [evenExtendSpec_def]; exact f.continuous.comp continuous_foldToSpecDom

/-- Evenness of `evenExtendSpec f`: `evenExtendSpec f (-ω) = evenExtendSpec f ω`. -/
@[grind =]
theorem evenExtendSpec_neg (f : SpecFun) (ω : ℝ) :
    evenExtendSpec f (-ω) = evenExtendSpec f ω := by
  rw [evenExtendSpec_apply, evenExtendSpec_apply, foldToSpecDom_neg]

/-- `2π`-periodicity of `evenExtendSpec f`. -/
theorem evenExtendSpec_periodic (f : SpecFun) :
    Function.Periodic (evenExtendSpec f) (2 * Real.pi) := fun ω ↦ by
  rw [evenExtendSpec_apply, evenExtendSpec_apply, foldToSpecDom_add_two_pi]

/-- Shifting by `2π` preserves `evenExtendSpec f`. -/
theorem evenExtendSpec_add_two_pi (f : SpecFun) (ω : ℝ) :
    evenExtendSpec f (ω + 2 * Real.pi) = evenExtendSpec f ω := evenExtendSpec_periodic f ω

/-- Shifting by any integer multiple of `2π` preserves `evenExtendSpec f`. -/
theorem evenExtendSpec_add_int_mul_two_pi (f : SpecFun) (ω : ℝ) (m : ℤ) :
    evenExtendSpec f (ω + (m : ℝ) * (2 * Real.pi)) = evenExtendSpec f ω :=
  (evenExtendSpec_periodic f).int_mul m ω

/-- Symmetry of the autocovariance sequence: `γ(-h) = γ(h)`. -/
@[grind =]
theorem specAutocov_neg (f : SpecFun) (h : ℤ) : specAutocov f (-h) = specAutocov f h := by
  simp only [specAutocov_apply, Int.cast_neg, neg_mul, Real.cos_neg]

/-- Representation of `specAutocov f h` as a symmetric interval integral over `[-π, π]`. -/
theorem specAutocov_eq_integral_neg_pi_pi (f : SpecFun) (h : ℤ) :
    specAutocov f h = ∫ ω in -Real.pi..Real.pi, evenExtendSpec f ω * Real.cos ((h : ℝ) * ω) := by
  rw [specAutocov_apply]
  have hper : Function.Periodic (fun ω ↦ evenExtendSpec f ω * Real.cos ((h : ℝ) * ω))
      (2 * Real.pi) := fun ω ↦ by
    dsimp only
    rw [evenExtendSpec_add_two_pi, show (h : ℝ) * (ω + 2 * Real.pi) =
      (h : ℝ) * ω + (h : ℝ) * (2 * Real.pi) by ring, Real.cos_add_int_mul_two_pi]
  simpa only [zero_add, show -Real.pi + 2 * Real.pi = Real.pi by ring] using
    hper.intervalIntegral_add_eq 0 (-Real.pi)

/-- Representation of `specAutocov f h` as twice the cosine transform over `[0, π]`. -/
theorem specAutocov_eq_two_mul_integral_Icc (f : SpecFun) (h : ℤ) :
    specAutocov f h =
      2 * ∫ ω in (0 : ℝ)..Real.pi, Set.IccExtend Real.pi_pos.le f ω * Real.cos ((h : ℝ) * ω) := by
  rw [specAutocov_eq_integral_neg_pi_pi]
  set g : ℝ → ℝ := fun ω ↦ evenExtendSpec f ω * Real.cos ((h : ℝ) * ω)
  have hg_cont : Continuous g := (continuous_evenExtendSpec f).mul
    (Real.continuous_cos.comp (continuous_const.mul continuous_id))
  rw [← intervalIntegral.integral_add_adjacent_intervals
    (hg_cont.intervalIntegrable (-Real.pi) 0) (hg_cont.intervalIntegrable 0 Real.pi)]
  have hneg : ∫ ω in -Real.pi..(0 : ℝ), g ω = ∫ ω in (0 : ℝ)..Real.pi, g ω := by
    have hcomp := intervalIntegral.integral_comp_neg (a := (0 : ℝ)) (b := Real.pi) g
    rw [neg_zero] at hcomp
    refine hcomp.symm.trans (intervalIntegral.integral_congr fun ω _ ↦ ?_)
    dsimp only [g]; rw [evenExtendSpec_neg, mul_neg, Real.cos_neg]
  rw [hneg, ← two_mul]
  refine congrArg (2 * ·) (intervalIntegral.integral_congr fun ω hω ↦ ?_)
  rw [Set.uIcc_of_le Real.pi_pos.le] at hω
  have h1 : evenExtendSpec f ω = f ⟨ω, hω⟩ := by
    rw [evenExtendSpec_apply]; congr 1; ext; exact coe_foldToSpecDom_of_mem hω
  simp only [g, h1, Set.IccExtend_of_mem _ f hω]

/-- Entrywise Toeplitz formula `(Σ_n(f₀))_{i,j} = γ₀(i - j)`. -/
@[simp, grind =]
theorem trueInnovationCov_apply (n : ℕ) (f₀ : SpecFun) (i j : Fin n) :
    trueInnovationCov n f₀ i j = specAutocov f₀ ((i : ℤ) - (j : ℤ)) := by
  rw [trueInnovationCov_def, Matrix.realToeplitzSymbol_apply, specAutocov_eq_integral_neg_pi_pi]
  rw [show (fun θ ↦ 2 * Real.pi * evenExtendSpec f₀ θ * Real.cos (((i : ℝ) - (j : ℝ)) * θ)) =
      fun θ ↦ (2 * Real.pi) *
        (evenExtendSpec f₀ θ * Real.cos ((((i : ℤ) - (j : ℤ) : ℤ) : ℝ) * θ))
      by ext θ; push_cast; ring,
    intervalIntegral.integral_const_mul, ← mul_assoc,
    inv_mul_cancel₀ (mul_ne_zero two_ne_zero Real.pi_ne_zero), one_mul]

/-- `trueInnovationCov n f₀` is symmetric. -/
theorem isSymm_trueInnovationCov (n : ℕ) (f₀ : SpecFun) : (trueInnovationCov n f₀).IsSymm := by
  rw [trueInnovationCov_def]; exact Matrix.isSymm_realToeplitzSymbol n _

/-- `trueInnovationCov n f₀` is Hermitian. -/
theorem isHermitian_trueInnovationCov (n : ℕ) (f₀ : SpecFun) :
    (trueInnovationCov n f₀).IsHermitian := by
  rw [trueInnovationCov_def]; exact Matrix.isHermitian_realToeplitzSymbol n _

/-- Lower eigenvalue bound `2π m ≤ λ_min(Σ_n(f₀))` when `m ≤ f₀(ω)` on `[0, π]`. -/
theorem le_minEigenvalue_trueInnovationCov {n : ℕ} [NeZero n] {f₀ : SpecFun} {m : ℝ}
    (hm : ∀ ω : SpecDom, m ≤ f₀ ω) :
    2 * Real.pi * m ≤ (isHermitian_trueInnovationCov n f₀).minEigenvalue := by
  have hH := Matrix.isHermitian_realToeplitzSymbol n (fun ω ↦ 2 * Real.pi * evenExtendSpec f₀ ω)
  rw [(isHermitian_trueInnovationCov n f₀).minEigenvalue_congr (trueInnovationCov_def n f₀) hH]
  refine Matrix.le_minEigenvalue_realToeplitzSymbol
    ((continuous_const.mul (continuous_evenExtendSpec f₀)).intervalIntegrable (-Real.pi) Real.pi)
    fun θ _ ↦ ?_
  change 2 * Real.pi * m ≤ 2 * Real.pi * evenExtendSpec f₀ θ
  rw [evenExtendSpec_apply]
  exact mul_le_mul_of_nonneg_left (hm _) (by positivity)

/-- Upper eigenvalue bound `λ_max(Σ_n(f₀)) ≤ 2π M` when `f₀(ω) ≤ M` on `[0, π]`. -/
theorem maxEigenvalue_trueInnovationCov_le {n : ℕ} [NeZero n] {f₀ : SpecFun} {M : ℝ}
    (hM : ∀ ω : SpecDom, f₀ ω ≤ M) :
    (isHermitian_trueInnovationCov n f₀).maxEigenvalue ≤ 2 * Real.pi * M := by
  have hH := Matrix.isHermitian_realToeplitzSymbol n (fun ω ↦ 2 * Real.pi * evenExtendSpec f₀ ω)
  have hcongr : (isHermitian_trueInnovationCov n f₀).maxEigenvalue = hH.maxEigenvalue := by
    have := (isHermitian_trueInnovationCov n f₀).neg.minEigenvalue_congr
      (congrArg Neg.neg (trueInnovationCov_def n f₀)) hH.neg
    rw [(isHermitian_trueInnovationCov n f₀).minEigenvalue_neg, hH.minEigenvalue_neg] at this
    linarith
  rw [hcongr]
  refine Matrix.maxEigenvalue_realToeplitzSymbol_le
    ((continuous_const.mul (continuous_evenExtendSpec f₀)).intervalIntegrable (-Real.pi) Real.pi)
    fun θ _ ↦ ?_
  change 2 * Real.pi * evenExtendSpec f₀ θ ≤ 2 * Real.pi * M
  rw [evenExtendSpec_apply]
  exact mul_le_mul_of_nonneg_left (hM _) (by positivity)

/-- `trueInnovationCov n f₀` is positive definite for all `n : ℕ` when `f₀ > 0` on `[0, π]`. -/
theorem posDef_trueInnovationCov (n : ℕ) {f₀ : SpecFun} (hf₀ : ∀ ω : SpecDom, 0 < f₀ ω) :
    (trueInnovationCov n f₀).PosDef := by
  rw [trueInnovationCov_def]
  exact Matrix.posDef_realToeplitzSymbol_of_nonneg_of_pos_on_Ioo
    ((continuous_const.mul (continuous_evenExtendSpec f₀)).intervalIntegrable (-Real.pi) Real.pi)
    (fun θ _ ↦ by
      rw [evenExtendSpec_apply]
      exact mul_nonneg (by positivity) (hf₀ _).le)
    ⟨-Real.pi, Real.pi, le_rfl, by linarith [Real.pi_pos], le_rfl, fun θ _ ↦ by
      rw [evenExtendSpec_apply]
      exact mul_pos (by positivity) (hf₀ _)⟩

/-! ### 2. Design Matrix Assumptions and Gram-Matrix Convergence -/

private theorem minEigenvalue_smul_of_nonneg {r : ℕ} [NeZero r]
    {A : Matrix (Fin r) (Fin r) ℝ} (hA : A.IsHermitian) {t : ℝ} (ht : 0 ≤ t)
    (htA : (t • A).IsHermitian) : htA.minEigenvalue = t * hA.minEigenvalue := by
  have hdot : ∀ v : EuclideanSpace ℝ (Fin r), ‖v‖ = 1 → v.ofLp ⬝ᵥ v.ofLp = 1 := fun v hv ↦ by
    have hsq : ‖(WithLp.toLp 2 v.ofLp : EuclideanSpace ℝ (Fin r))‖ ^ 2 = v.ofLp ⬝ᵥ v.ofLp := by
      rw [EuclideanSpace.norm_sq_eq]; simp [dotProduct, Real.norm_eq_abs, sq]
    simpa [hv] using hsq.symm
  refine le_antisymm ?_ ?_
  · obtain ⟨i, hi⟩ := hA.isLeast_range_eigenvalues_minEigenvalue.1
    set v := hA.eigenvectorBasis i
    have hv_dot := hdot v (hA.eigenvectorBasis.norm_eq_one i)
    have hv_eig : A *ᵥ v.ofLp = hA.minEigenvalue • v.ofLp := by
      simpa [hi, RCLike.real_smul_eq_coe_smul] using hA.mulVec_eigenvectorBasis i
    simpa only [Matrix.smul_mulVec, hv_eig, dotProduct_smul, smul_eq_mul, hv_dot, mul_one] using
      htA.minEigenvalue_mul_dotProduct_le v.ofLp
  · obtain ⟨i, hi⟩ := htA.isLeast_range_eigenvalues_minEigenvalue.1
    set v := htA.eigenvectorBasis i
    have hv_dot := hdot v (htA.eigenvectorBasis.norm_eq_one i)
    have hv_eig : (t • A) *ᵥ v.ofLp = htA.minEigenvalue • v.ofLp := by
      simpa [hi, RCLike.real_smul_eq_coe_smul] using htA.mulVec_eigenvectorBasis i
    have hlo := mul_le_mul_of_nonneg_left (hA.minEigenvalue_mul_dotProduct_le v.ofLp) ht
    have h1 : t * (v.ofLp ⬝ᵥ A *ᵥ v.ofLp) = htA.minEigenvalue := by
      rw [← smul_eq_mul, ← dotProduct_smul, ← Matrix.smul_mulVec, hv_eig, dotProduct_smul,
        smul_eq_mul, hv_dot, mul_one]
    rwa [hv_dot, mul_one, h1] at hlo

private theorem maxEigenvalue_smul_of_nonneg {r : ℕ} [NeZero r]
    {A : Matrix (Fin r) (Fin r) ℝ} (hA : A.IsHermitian) {t : ℝ} (ht : 0 ≤ t)
    (htA : (t • A).IsHermitian) : htA.maxEigenvalue = t * hA.maxEigenvalue := by
  have hneg' : (t • (-A)).IsHermitian := by simpa [smul_neg] using htA.neg
  have h := minEigenvalue_smul_of_nonneg hA.neg ht hneg'
  rw [hneg'.minEigenvalue_congr (smul_neg t A) htA.neg, htA.minEigenvalue_neg,
    hA.minEigenvalue_neg] at h
  linarith

/-- Explicit eventual sandwich characterization of `IsDesignMatrixAssump`. -/
theorem isDesignMatrixAssump_iff_eventually_bounds {r : ℕ} [NeZero r]
    {X : (n : ℕ) → Matrix (Fin n) (Fin r) ℝ} :
    IsDesignMatrixAssump X ↔
      ∃ c C : ℝ, 0 < c ∧ c ≤ C ∧ ∀ᶠ n in atTop,
        0 < n ∧ (X n).rank = r ∧ ((X n)ᵀ * X n).PosDef ∧
        c * (n : ℝ) ≤ (isHermitian_gram (X n)).minEigenvalue ∧
        (isHermitian_gram (X n)).maxEigenvalue ≤ C * (n : ℝ) := by
  rw [isDesignMatrixAssump_def]
  set minSeq : ℕ → ℝ := fun n ↦ (n : ℝ)⁻¹ * (isHermitian_gram (X n)).minEigenvalue
  set maxSeq : ℕ → ℝ := fun n ↦ (n : ℝ)⁻¹ * (isHermitian_gram (X n)).maxEigenvalue
  have hmin_nn : ∀ n, 0 ≤ minSeq n := fun n ↦ mul_nonneg (inv_nonneg.mpr (Nat.cast_nonneg n))
    ((isHermitian_gram (X n)).posSemidef_iff_minEigenvalue_nonneg.mp
      (Matrix.posSemidef_transpose_mul_self (X n)))
  have hmin_le : ∀ n, minSeq n ≤ maxSeq n := fun n ↦
    mul_le_mul_of_nonneg_left (isHermitian_gram (X n)).minEigenvalue_le_maxEigenvalue
      (inv_nonneg.mpr (Nat.cast_nonneg n))
  have hmin_bl : IsBoundedUnder (· ≥ ·) atTop minSeq :=
    ⟨0, eventually_map.mpr (Filter.Eventually.of_forall hmin_nn)⟩
  have hmax_bl : IsBoundedUnder (· ≥ ·) atTop maxSeq :=
    ⟨0, eventually_map.mpr (Filter.Eventually.of_forall fun n ↦ (hmin_nn n).trans (hmin_le n))⟩
  constructor
  · rintro ⟨hrank, hbdd_max, _, hliminf_pos, _⟩
    set c : ℝ := Filter.liminf minSeq atTop / 2
    set C : ℝ := max c (Filter.limsup maxSeq atTop + 1)
    have hc_pos : 0 < c := half_pos hliminf_pos
    have hev_min := Filter.eventually_lt_of_lt_liminf (half_lt_self hliminf_pos) hmin_bl
    have hev_max := Filter.eventually_lt_of_limsup_lt ((lt_add_one _).trans_le (le_max_right c _))
      hbdd_max
    refine ⟨c, C, hc_pos, le_max_left _ _, ?_⟩
    filter_upwards [eventually_gt_atTop 0, hrank, hev_min, hev_max] with n hn hnr hlo hhi
    have hnr_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn
    have hmin_ge : c * (n : ℝ) ≤ (isHermitian_gram (X n)).minEigenvalue :=
      by have h := (mul_lt_mul_of_pos_left hlo hnr_pos).le; simp only [minSeq] at h
         rwa [← mul_assoc, mul_inv_cancel₀ hnr_pos.ne', one_mul, mul_comm] at h
    have hmax_le : (isHermitian_gram (X n)).maxEigenvalue ≤ C * (n : ℝ) :=
      by have h := (mul_lt_mul_of_pos_left hhi hnr_pos).le; simp only [maxSeq] at h
         rwa [← mul_assoc, mul_inv_cancel₀ hnr_pos.ne', one_mul, mul_comm] at h
    exact ⟨hn, hnr, (isHermitian_gram (X n)).posDef_iff_minEigenvalue_pos.mpr
      ((mul_pos hc_pos hnr_pos).trans_le hmin_ge), hmin_ge, hmax_le⟩
  · rintro ⟨c, C, hc_pos, _, hev⟩
    have hev_seq : ∀ᶠ n in atTop, c ≤ minSeq n ∧ maxSeq n ≤ C := by
      filter_upwards [hev] with n ⟨hn, _, _, hlo, hhi⟩
      have hnr_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn
      exact ⟨by have h := mul_le_mul_of_nonneg_left hlo (inv_nonneg.mpr hnr_pos.le)
                rwa [mul_comm c, ← mul_assoc, inv_mul_cancel₀ hnr_pos.ne', one_mul] at h,
             by have h := mul_le_mul_of_nonneg_left hhi (inv_nonneg.mpr hnr_pos.le)
                rwa [mul_comm C, ← mul_assoc, inv_mul_cancel₀ hnr_pos.ne', one_mul] at h⟩
    have hbdd_max : IsBoundedUnder (· ≤ ·) atTop maxSeq :=
      ⟨C, eventually_map.mpr (hev_seq.mono fun _ hn ↦ hn.2)⟩
    have hbdd_min : IsBoundedUnder (· ≤ ·) atTop minSeq :=
      ⟨C, eventually_map.mpr (hev_seq.mono fun n hn ↦ (hmin_le n).trans hn.2)⟩
    have hcobdd_min : IsCoboundedUnder (· ≥ ·) atTop minSeq := hbdd_min.isCobounded_ge
    exact ⟨hev.mono fun _ hn ↦ hn.2.1, hbdd_max, hcobdd_min,
      hc_pos.trans_le (Filter.le_liminf_of_le hcobdd_min (hev_seq.mono fun _ hn ↦ hn.1)),
      (Filter.liminf_le_liminf (Filter.Eventually.of_forall hmin_le) hmin_bl
        hbdd_max.isCobounded_ge).trans (Filter.liminf_le_limsup hbdd_max hmax_bl)⟩

/-- Under `IsDesignMatrixAssump X`, `λ_min(X_nᵀ X_n) → ∞` as `n → ∞`. -/
theorem tendsto_minEigenvalue_gram_atTop {r : ℕ} [NeZero r]
    {X : (n : ℕ) → Matrix (Fin n) (Fin r) ℝ} (hX : IsDesignMatrixAssump X) :
    Tendsto (fun n ↦ (isHermitian_gram (X n)).minEigenvalue) atTop atTop := by
  obtain ⟨c, _, hc, _, hev⟩ := isDesignMatrixAssump_iff_eventually_bounds.mp hX
  exact tendsto_atTop_mono' atTop (hev.mono fun _ hn ↦ hn.2.2.2.1)
    (Filter.Tendsto.const_mul_atTop hc tendsto_natCast_atTop_atTop)

/-- Under `IsDesignMatrixAssump X`, `‖X_n‖_{op} ≤ B √n` eventually for a positive constant `B`. -/
theorem exists_opNorm_design_le_sqrt {r : ℕ} [NeZero r]
    {X : (n : ℕ) → Matrix (Fin n) (Fin r) ℝ} (hX : IsDesignMatrixAssump X) :
    ∃ B : ℝ, 0 < B ∧ ∀ᶠ n in atTop, ‖X n‖ ≤ B * Real.sqrt (n : ℝ) := by
  obtain ⟨c, C, hc, hcC, hev⟩ := isDesignMatrixAssump_iff_eventually_bounds.mp hX
  have hC_pos : 0 < C := hc.trans_le hcC
  refine ⟨Real.sqrt C, Real.sqrt_pos.mpr hC_pos, hev.mono fun n hn ↦ ?_⟩
  have hsq : ‖X n‖ ^ 2 = (isHermitian_gram (X n)).maxEigenvalue := by
    simpa only [Matrix.conjTranspose_eq_transpose_of_trivial,
      Matrix.IsHermitian.maxEigenvalue_def] using
      Matrix.l2_opNorm_sq_eq_eigenvalues₀_conjTranspose_mul_self (X n)
  exact le_of_pow_le_pow_left₀ two_ne_zero (by positivity) <| by
    rw [hsq, mul_pow, Real.sq_sqrt hC_pos.le, Real.sq_sqrt (Nat.cast_nonneg n)]; exact hn.2.2.2.2

/-- Under `IsDesignMatrixAssump X`, `‖X_n‖_{op} = o(exp(n^δ))` as `n → ∞` for every `δ > 0`. -/
theorem isLittleO_opNorm_design_exp {r : ℕ} [NeZero r]
    {X : (n : ℕ) → Matrix (Fin n) (Fin r) ℝ} (hX : IsDesignMatrixAssump X)
    {δ : ℝ} (hδ : 0 < δ) :
    (fun n : ℕ ↦ ‖X n‖) =o[atTop] (fun n : ℕ ↦ Real.exp ((n : ℝ) ^ δ)) := by
  obtain ⟨B, _, hev⟩ := exists_opNorm_design_le_sqrt hX
  have hbig : (fun n : ℕ ↦ ‖X n‖) =O[atTop] (fun n : ℕ ↦ ((n : ℝ) ^ δ) ^ ((2 * δ)⁻¹)) :=
    Asymptotics.IsBigO.of_bound B <| by
      filter_upwards [eventually_ge_atTop 1, hev] with n _ hle
      have hrpow : ((n : ℝ) ^ δ) ^ ((2 * δ)⁻¹) = Real.sqrt (n : ℝ) := by
        rw [← Real.rpow_mul (Nat.cast_nonneg n), show δ * (2 * δ)⁻¹ = 1 / 2 by field_simp,
          Real.sqrt_eq_rpow]
      rwa [Real.norm_of_nonneg (norm_nonneg _), Real.norm_of_nonneg (by positivity), hrpow]
  exact hbig.trans_isLittleO <| (isLittleO_rpow_exp_atTop ((2 * δ)⁻¹)).comp_tendsto
    ((tendsto_rpow_atTop hδ).comp tendsto_natCast_atTop_atTop)

/-- Under `IsDesignMatrixAssump X`, `log ‖X_n‖_{op} = o(n^{1 - 2s})` whenever `2s < 1`. -/
theorem isLittleO_log_opNorm_design_rpow {r : ℕ} [NeZero r]
    {X : (n : ℕ) → Matrix (Fin n) (Fin r) ℝ} (hX : IsDesignMatrixAssump X)
    {s : ℝ} (hs : 2 * s < 1) :
    (fun n : ℕ ↦ Real.log ‖X n‖) =o[atTop] (fun n : ℕ ↦ (n : ℝ) ^ (1 - 2 * s)) := by
  obtain ⟨c, C, hc, _, hev⟩ := isDesignMatrixAssump_iff_eventually_bounds.mp hX
  set M : ℝ := max 1 C; have hM_ge1 : 1 ≤ M := le_max_left 1 C
  have hbig : (fun n : ℕ ↦ Real.log ‖X n‖) =O[atTop] (fun n : ℕ ↦ Real.log (n : ℝ)) :=
    Asymptotics.IsBigO.of_bound (Real.log M + 1) <| by
      have hev_lg :=
        ((Filter.Tendsto.const_mul_atTop hc
          tendsto_natCast_atTop_atTop).eventually_ge_atTop 1).and
        (tendsto_natCast_atTop_atTop.eventually_ge_atTop (Real.exp 1))
      filter_upwards [hev, hev_lg] with n hn ⟨hcn, hexp⟩
      have hsq : ‖X n‖ ^ 2 = (isHermitian_gram (X n)).maxEigenvalue := by
        simpa only [Matrix.conjTranspose_eq_transpose_of_trivial,
          Matrix.IsHermitian.maxEigenvalue_def] using
          Matrix.l2_opNorm_sq_eq_eigenvalues₀_conjTranspose_mul_self (X n)
      have hlo : 1 ≤ ‖X n‖ := by
        have : 1 ≤ ‖X n‖ ^ 2 := hcn.trans (hn.2.2.2.1.trans
          ((isHermitian_gram (X n)).minEigenvalue_le_maxEigenvalue.trans_eq hsq.symm))
        nlinarith [norm_nonneg (X n)]
      have hhi : ‖X n‖ ≤ M * (n : ℝ) := le_of_pow_le_pow_left₀ two_ne_zero (by positivity) <| by
        have hn1 : (1 : ℝ) ≤ (n : ℝ) := (Real.one_lt_exp_iff.mpr one_pos).le.trans hexp
        have hCn : C * (n : ℝ) ≤ M * (n : ℝ) :=
          mul_le_mul_of_nonneg_right (le_max_right 1 C) (by positivity)
        have hMn1 : 1 ≤ M * (n : ℝ) := one_le_mul_of_one_le_of_one_le hM_ge1 hn1
        rw [hsq]; nlinarith [hn.2.2.2.2]
      have hlog_n : 1 ≤ Real.log (n : ℝ) := by
        simpa only [Real.log_exp] using Real.log_le_log (Real.exp_pos 1) hexp
      have hlog_le : Real.log ‖X n‖ ≤ Real.log M + Real.log (n : ℝ) :=
        (Real.log_le_log (zero_lt_one.trans_le hlo) hhi).trans_eq
          (Real.log_mul (zero_lt_one.trans_le hM_ge1).ne' (Nat.cast_pos.mpr hn.1).ne')
      rw [Real.norm_of_nonneg (Real.log_nonneg hlo),
        Real.norm_of_nonneg (zero_le_one.trans hlog_n)]
      nlinarith [Real.log_nonneg hM_ge1]
  exact hbig.trans_isLittleO <| (isLittleO_log_rpow_atTop
    (by linarith : 0 < 1 - 2 * s)).comp_tendsto tendsto_natCast_atTop_atTop

/-- The standard regression convergence `(1/n) X_nᵀ X_n → V ∈ 𝒮_r^+` implies
`IsDesignMatrixAssump X`. -/
theorem HasDesignGramLimit.isDesignMatrixAssump {r : ℕ} [NeZero r]
    {X : (n : ℕ) → Matrix (Fin n) (Fin r) ℝ} {V : Matrix (Fin r) (Fin r) ℝ}
    (hV : HasDesignGramLimit X V) : IsDesignMatrixAssump X := by
  obtain ⟨hV_pd, htend⟩ := hasDesignGramLimit_iff.mp hV
  have hlam_pos : 0 < hV_pd.isHermitian.minEigenvalue := hV_pd.minEigenvalue_pos
  have hr_pos : (0 : ℝ) < (r : ℝ) := Nat.cast_pos.mpr (NeZero.pos r)
  set ε : ℝ := hV_pd.isHermitian.minEigenvalue / (2 * (r : ℝ))
  have hε_pos : 0 < ε := div_pos hlam_pos (by positivity)
  have hev_entry : ∀ᶠ n : ℕ in atTop, ∀ i j : Fin r,
      ‖((n : ℝ)⁻¹ • ((X n)ᵀ * X n)) i j - V i j‖ ≤ ε := by
    rw [Filter.eventually_all]; intro i; rw [Filter.eventually_all]; intro j
    exact (Metric.tendsto_nhds.mp (tendsto_pi_nhds.mp (tendsto_pi_nhds.mp htend i) j)
      ε hε_pos).mono fun n hn ↦ by simpa only [dist_eq_norm] using hn.le
  set c : ℝ := hV_pd.isHermitian.minEigenvalue / 2
  set C : ℝ := hV_pd.isHermitian.maxEigenvalue + (r : ℝ) * ε
  refine isDesignMatrixAssump_iff_eventually_bounds.mpr ⟨c, C, half_pos hlam_pos, ?_, ?_⟩
  · have := hV_pd.isHermitian.minEigenvalue_le_maxEigenvalue
    simp only [c, C]; linarith [mul_pos hr_pos hε_pos, hlam_pos]
  · filter_upwards [eventually_gt_atTop 0, hev_entry] with n hn hentry
    have hnr_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn
    set Gn : Matrix (Fin r) (Fin r) ℝ := (n : ℝ)⁻¹ • ((X n)ᵀ * X n)
    have hGn : Gn.IsHermitian := by
      rw [Matrix.IsHermitian, Matrix.conjTranspose_smul, star_trivial,
        (isHermitian_gram (X n)).eq]
    have hmin_diff := hGn.abs_minEigenvalue_sub_le_of_entry_le hV_pd.isHermitian hentry
    have hmax_diff := hGn.abs_maxEigenvalue_sub_le_of_entry_le hV_pd.isHermitian hentry
    rw [Fintype.card_fin] at hmin_diff hmax_diff
    have hrε : (r : ℝ) * ε = hV_pd.isHermitian.minEigenvalue / 2 := by simp only [ε]; field_simp
    have hGn_min : c ≤ hGn.minEigenvalue := by simp only [c]; linarith [(abs_le.mp hmin_diff).1]
    have hGn_max : hGn.maxEigenvalue ≤ C := by simp only [C]; linarith [(abs_le.mp hmax_diff).2]
    have hlo : c * (n : ℝ) ≤ (isHermitian_gram (X n)).minEigenvalue := by
      have h := mul_le_mul_of_nonneg_left (hGn_min.trans_eq
        (minEigenvalue_smul_of_nonneg (isHermitian_gram (X n)) (by positivity) hGn)) hnr_pos.le
      rwa [← mul_assoc, mul_inv_cancel₀ hnr_pos.ne', one_mul, mul_comm] at h
    have hhi : (isHermitian_gram (X n)).maxEigenvalue ≤ C * (n : ℝ) := by
      have h := mul_le_mul_of_nonneg_left ((maxEigenvalue_smul_of_nonneg (isHermitian_gram (X n))
        (by positivity) hGn).symm.trans_le hGn_max) hnr_pos.le
      rwa [← mul_assoc, mul_inv_cancel₀ hnr_pos.ne', one_mul, mul_comm (n : ℝ) C] at h
    have hmin_pos : 0 < (isHermitian_gram (X n)).minEigenvalue :=
      (mul_pos (half_pos hlam_pos) hnr_pos).trans_le hlo
    have hrank : (X n).rank = r := by
      have hpos := (Matrix.posSemidef_transpose_mul_self (X n)).isHermitian
        |>.minEigenvalue_eq_eigenvalues₀_last ▸ hmin_pos
      simpa using Matrix.rank_eq_card_of_eigenvalues₀_last_transpose_mul_self_pos
        (Matrix.posSemidef_transpose_mul_self (X n)) hpos
    exact ⟨hn, hrank,
      (isHermitian_gram (X n)).posDef_iff_minEigenvalue_pos.mpr hmin_pos, hlo, hhi⟩

/-! ### 3. `C^1` Lipschitz Norm, Measurability, and Precompactness of `𝒞_{τ₀,τ₁}` -/

private theorem zeroSpecDom_ne_piSpecDom : zeroSpecDom ≠ piSpecDom := fun h ↦
  Real.pi_ne_zero (by simpa using (congrArg (Subtype.val : SpecDom → ℝ) h).symm)

/-- Nonnegativity of `specLipSlope f` for every `f : SpecFun`. -/
theorem specLipSlope_nonneg (f : SpecFun) : 0 ≤ specLipSlope f := by
  rw [specLipSlope_def]
  set S : Set ℝ := {q : ℝ | ∃ ω₁ ω₂ : SpecDom, ω₁ ≠ ω₂ ∧ q = specDiffQuot f ω₁ ω₂}
  by_cases hbdd : BddAbove S
  · have h0 : 0 ≤ specDiffQuot f zeroSpecDom piSpecDom := by
      rw [specDiffQuot_apply]; positivity
    exact h0.trans (le_csSup hbdd ⟨zeroSpecDom, piSpecDom, zeroSpecDom_ne_piSpecDom, rfl⟩)
  · rw [Real.sSup_of_not_bddAbove hbdd]

/-- Supremum norm is bounded by the Lipschitz norm: `‖f‖ ≤ specLipNorm f`. -/
theorem norm_le_specLipNorm (f : SpecFun) : ‖f‖ ≤ specLipNorm f := by
  rw [specLipNorm_apply]; linarith [specLipSlope_nonneg f]

/-- Pointwise Lipschitz bound criterion for `HasBoundedSpecSlope f` and `specLipSlope f ≤ M`. -/
theorem specLipSlope_le_of_forall_le {f : SpecFun} {M : ℝ}
    (h : ∀ ω₁ ω₂ : SpecDom, |f ω₁ - f ω₂| ≤ M * |(ω₁ : ℝ) - (ω₂ : ℝ)|) :
    HasBoundedSpecSlope f ∧ specLipSlope f ≤ M := by
  have hub : ∀ q ∈ {q : ℝ | ∃ ω₁ ω₂ : SpecDom, ω₁ ≠ ω₂ ∧ q = specDiffQuot f ω₁ ω₂}, q ≤ M := by
    rintro q ⟨ω₁, ω₂, hne, rfl⟩
    rw [specDiffQuot_apply, div_le_iff₀ (abs_sub_pos.mpr (Subtype.val_injective.ne hne))]
    exact h ω₁ ω₂
  refine ⟨hasBoundedSpecSlope_iff.mpr ⟨M, hub⟩, ?_⟩
  rw [specLipSlope_def]
  exact csSup_le ⟨_, zeroSpecDom, piSpecDom, zeroSpecDom_ne_piSpecDom, rfl⟩ hub

/-- Global Lipschitz inequality `|f(ω₁) - f(ω₂)| ≤ specLipSlope f * |ω₁ - ω₂|` under
`HasBoundedSpecSlope f`. -/
theorem abs_sub_le_specLipSlope_mul {f : SpecFun} (hf : HasBoundedSpecSlope f)
    (ω₁ ω₂ : SpecDom) : |f ω₁ - f ω₂| ≤ specLipSlope f * |(ω₁ : ℝ) - (ω₂ : ℝ)| := by
  by_cases hne : ω₁ = ω₂
  · simp [hne]
  · rw [← div_le_iff₀ (abs_sub_pos.mpr (Subtype.val_injective.ne hne)), ← specDiffQuot_apply,
      specLipSlope_def]
    exact le_csSup (hasBoundedSpecSlope_iff.mp hf) ⟨ω₁, ω₂, hne, rfl⟩

/-- Negation invariance of `specLipSlope`. -/
@[simp]
theorem specLipSlope_neg (f : SpecFun) : specLipSlope (-f) = specLipSlope f := by
  rw [specLipSlope_def, specLipSlope_def]; congr 1; ext q
  simp only [Set.mem_ofPred_eq, specDiffQuot_apply, ContinuousMap.neg_apply]
  exact exists_congr fun ω₁ ↦ exists_congr fun ω₂ ↦ and_congr_right fun _ ↦ by
    rw [show -f ω₁ - -f ω₂ = -(f ω₁ - f ω₂) by ring, abs_neg]

/-- Negation invariance of `specLipNorm`. -/
theorem specLipNorm_neg (f : SpecFun) : specLipNorm (-f) = specLipNorm f := by
  rw [specLipNorm_apply, specLipNorm_apply, norm_neg, specLipSlope_neg]

/-- Negation preserves `HasBoundedSpecSlope`. -/
theorem HasBoundedSpecSlope.neg {f : SpecFun} (hf : HasBoundedSpecSlope f) :
    HasBoundedSpecSlope (-f) :=
  (specLipSlope_le_of_forall_le fun ω₁ ω₂ ↦ by
    simpa only [ContinuousMap.neg_apply, show -f ω₁ - -f ω₂ = -(f ω₁ - f ω₂) by ring, abs_neg]
      using abs_sub_le_specLipSlope_mul hf ω₁ ω₂).1

/-- Addition preserves `HasBoundedSpecSlope` and `specLipSlope` is subadditive. -/
theorem HasBoundedSpecSlope.add_and_specLipSlope_le {f g : SpecFun}
    (hf : HasBoundedSpecSlope f) (hg : HasBoundedSpecSlope g) :
    HasBoundedSpecSlope (f + g) ∧ specLipSlope (f + g) ≤ specLipSlope f + specLipSlope g :=
  specLipSlope_le_of_forall_le fun ω₁ ω₂ ↦ by
    calc |(f + g) ω₁ - (f + g) ω₂|
        = |(f ω₁ - f ω₂) + (g ω₁ - g ω₂)| := by simp only [ContinuousMap.add_apply]; ring_nf
      _ ≤ |f ω₁ - f ω₂| + |g ω₁ - g ω₂| := abs_add_le _ _
      _ ≤ specLipSlope f * |(ω₁ : ℝ) - (ω₂ : ℝ)| + specLipSlope g * |(ω₁ : ℝ) - (ω₂ : ℝ)| :=
          add_le_add (abs_sub_le_specLipSlope_mul hf ω₁ ω₂) (abs_sub_le_specLipSlope_mul hg ω₁ ω₂)
      _ = (specLipSlope f + specLipSlope g) * |(ω₁ : ℝ) - (ω₂ : ℝ)| := (add_mul _ _ _).symm

/-- Addition preserves `HasBoundedSpecSlope`. -/
theorem HasBoundedSpecSlope.add {f g : SpecFun} (hf : HasBoundedSpecSlope f)
    (hg : HasBoundedSpecSlope g) : HasBoundedSpecSlope (f + g) :=
  (hf.add_and_specLipSlope_le hg).1

/-- Subtraction preserves `HasBoundedSpecSlope`. -/
theorem HasBoundedSpecSlope.sub {f g : SpecFun} (hf : HasBoundedSpecSlope f)
    (hg : HasBoundedSpecSlope g) : HasBoundedSpecSlope (f - g) := by
  simpa only [sub_eq_add_neg] using hf.add hg.neg

/-- Subadditivity `specLipNorm (f + g) ≤ specLipNorm f + specLipNorm g` under bounded slopes. -/
theorem specLipNorm_add_le {f g : SpecFun} (hf : HasBoundedSpecSlope f)
    (hg : HasBoundedSpecSlope g) : specLipNorm (f + g) ≤ specLipNorm f + specLipNorm g := by
  simp only [specLipNorm_apply]; linarith [norm_add_le f g, (hf.add_and_specLipSlope_le hg).2]

/-- Subadditivity `specLipNorm (f - g) ≤ specLipNorm f + specLipNorm g` under bounded slopes. -/
theorem specLipNorm_sub_le {f g : SpecFun} (hf : HasBoundedSpecSlope f)
    (hg : HasBoundedSpecSlope g) : specLipNorm (f - g) ≤ specLipNorm f + specLipNorm g := by
  simpa only [sub_eq_add_neg, specLipNorm_neg] using specLipNorm_add_le hf hg.neg

/-- Reverse triangle inequality `|specLipNorm f - specLipNorm g| ≤ specLipNorm (f - g)` under
bounded slopes. -/
theorem abs_specLipNorm_sub_le {f g : SpecFun} (hf : HasBoundedSpecSlope f)
    (hg : HasBoundedSpecSlope g) : |specLipNorm f - specLipNorm g| ≤ specLipNorm (f - g) := by
  have h1 : specLipNorm f ≤ specLipNorm (f - g) + specLipNorm g := by
    simpa only [sub_add_cancel] using specLipNorm_add_le (hf.sub hg) hg
  have h2 : specLipNorm g ≤ specLipNorm (f - g) + specLipNorm f := by
    have := specLipNorm_add_le (hg.sub hf) hf
    rwa [sub_add_cancel, show g - f = -(f - g) by abel, specLipNorm_neg] at this
  exact abs_sub_le_iff.mpr ⟨by linarith, by linarith⟩

private theorem tendsto_div_nat_add_two (c : ℝ) :
    Tendsto (fun k : ℕ ↦ c / ((k : ℝ) + 2)) atTop (𝓝 0) := by
  have hadd : Tendsto (fun k : ℕ ↦ (k : ℝ) + (2 : ℝ)) atTop atTop :=
    tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds
  have hinv : Tendsto (fun k : ℕ ↦ ((k : ℝ) + 2)⁻¹) atTop (𝓝 0) :=
    tendsto_inv_atTop_zero.comp hadd
  simpa only [div_eq_mul_inv, mul_zero] using (tendsto_const_nhds (x := c)).mul hinv

private def specDomApproachSeq (ω : SpecDom) (k : ℕ) : SpecDom :=
  ⟨if (ω : ℝ) < Real.pi then (ω : ℝ) + (Real.pi - (ω : ℝ)) / ((k : ℝ) + 2)
    else Real.pi - Real.pi / ((k : ℝ) + 2), by
    have hk : (1 : ℝ) ≤ (k : ℝ) + 2 := by linarith [Nat.cast_nonneg (α := ℝ) k]
    have hk_pos : (0 : ℝ) < (k : ℝ) + 2 := by positivity
    split_ifs with hlt
    · exact ⟨add_nonneg ω.2.1 (div_nonneg (by linarith) hk_pos.le),
        by linarith [div_le_self (by linarith : 0 ≤ Real.pi - (ω : ℝ)) hk]⟩
    · exact ⟨by linarith [div_le_self Real.pi_pos.le hk],
        sub_le_self _ (div_nonneg Real.pi_pos.le hk_pos.le)⟩⟩

private theorem specDomApproachSeq_ne (ω : SpecDom) (k : ℕ) :
    (specDomApproachSeq ω k : ℝ) ≠ (ω : ℝ) := by
  dsimp only [specDomApproachSeq]
  have hk_pos : (0 : ℝ) < (k : ℝ) + 2 := by positivity
  split_ifs with hlt
  · have : 0 < (Real.pi - (ω : ℝ)) / ((k : ℝ) + 2) := div_pos (by linarith) hk_pos; linarith
  · have hω_eq : (ω : ℝ) = Real.pi := le_antisymm ω.2.2 (not_lt.mp hlt)
    have : 0 < Real.pi / ((k : ℝ) + 2) := div_pos Real.pi_pos hk_pos; linarith

private theorem tendsto_specDomApproachSeq (ω : SpecDom) :
    Tendsto (fun k : ℕ ↦ (specDomApproachSeq ω k : ℝ)) atTop
      (𝓝[Set.Icc (0 : ℝ) Real.pi \ {(ω : ℝ)}] (ω : ℝ)) := by
  rw [tendsto_nhdsWithin_iff]
  refine ⟨?_, Filter.Eventually.of_forall fun k ↦
    ⟨(specDomApproachSeq ω k).2, specDomApproachSeq_ne ω k⟩⟩
  dsimp only [specDomApproachSeq]
  split_ifs with hlt
  · simpa only [add_zero] using
      tendsto_const_nhds.add (tendsto_div_nat_add_two (Real.pi - (ω : ℝ)))
  · have hω_eq : (ω : ℝ) = Real.pi := le_antisymm ω.2.2 (not_lt.mp hlt)
    simpa only [hω_eq, sub_zero] using tendsto_const_nhds.sub (tendsto_div_nat_add_two Real.pi)

/-- Every `f ∈ C^1([0, π])` has bounded Lipschitz slope and `specLipSlope f = ‖f'‖`. -/
theorem IsSpecC1.hasBoundedSpecSlope_and_eq_norm_deriv {f f' : SpecFun}
    (hf' : ∀ ω : SpecDom,
      HasDerivWithinAt (Set.IccExtend Real.pi_pos.le f) (f' ω)
        (Set.Icc (0 : ℝ) Real.pi) (ω : ℝ)) :
    HasBoundedSpecSlope f ∧ specLipSlope f = ‖f'‖ := by
  have hmvt : ∀ ω₁ ω₂ : SpecDom, |f ω₁ - f ω₂| ≤ ‖f'‖ * |(ω₁ : ℝ) - (ω₂ : ℝ)| := fun ω₁ ω₂ ↦ by
    simpa only [Set.IccExtend_val, Real.norm_eq_abs] using
      (convex_Icc (0 : ℝ) Real.pi).norm_image_sub_le_of_norm_hasDerivWithin_le
        (f := Set.IccExtend Real.pi_pos.le f) (f' := Set.IccExtend Real.pi_pos.le f') (C := ‖f'‖)
        (fun x hx ↦ by simpa only [Set.IccExtend_of_mem _ _ hx] using hf' ⟨x, hx⟩)
        (fun x hx ↦ by simpa only [Set.IccExtend_of_mem _ _ hx] using f'.norm_coe_le_norm ⟨x, hx⟩)
        ω₂.2 ω₁.2
  obtain ⟨hbdd, hle⟩ := specLipSlope_le_of_forall_le hmvt
  refine ⟨hbdd, le_antisymm hle ?_⟩
  rw [ContinuousMap.norm_le _ (specLipSlope_nonneg f)]
  intro ω
  have hnorm : Tendsto (fun k : ℕ ↦ specDiffQuot f (specDomApproachSeq ω k) ω)
      atTop (𝓝 ‖f' ω‖) := by
    refine ((hasDerivWithinAt_iff_tendsto_slope.mp (hf' ω)).comp
      (tendsto_specDomApproachSeq ω)).norm.congr fun k ↦ ?_
    dsimp only [Function.comp_apply]
    rw [slope_def_field, Real.norm_eq_abs, abs_div, Set.IccExtend_val, Set.IccExtend_val,
      specDiffQuot_apply]
  refine le_of_tendsto' hnorm fun k ↦ ?_
  rw [specLipSlope_def]
  exact le_csSup (hasBoundedSpecSlope_iff.mp hbdd)
    ⟨specDomApproachSeq ω k, ω, fun h ↦ specDomApproachSeq_ne ω k (congrArg Subtype.val h), rfl⟩

/-- Every `f : SpecFun` satisfying `IsSpecC1 f` has bounded difference quotients. -/
theorem IsSpecC1.hasBoundedSpecSlope {f : SpecFun} (hf : IsSpecC1 f) : HasBoundedSpecSlope f := by
  obtain ⟨_, hf'⟩ := isSpecC1_iff.mp hf
  exact (IsSpecC1.hasBoundedSpecSlope_and_eq_norm_deriv hf').1

/-- For `f ∈ C^1([0, π])` with continuous derivative `f'`, `specLipSlope f = ‖f'‖`. -/
theorem IsSpecC1.specLipSlope_eq_norm_deriv {f f' : SpecFun}
    (hf' : ∀ ω : SpecDom,
      HasDerivWithinAt (Set.IccExtend Real.pi_pos.le f) (f' ω)
        (Set.Icc (0 : ℝ) Real.pi) (ω : ℝ)) : specLipSlope f = ‖f'‖ :=
  (IsSpecC1.hasBoundedSpecSlope_and_eq_norm_deriv hf').2

/-- Equivalence between `specTruncSet τ₀ τ₁` and the literal `‖f⁻¹‖_∞ ≤ τ₀⁻¹` formulation for
`0 < τ₀`. -/
theorem mem_specTruncSet_iff_sSup_inv {τ₀ τ₁ : ℝ} (hτ₀ : 0 < τ₀) {f : SpecFun} :
    f ∈ specTruncSet τ₀ τ₁ ↔
      IsSpecC1 f ∧ (∀ ω : SpecDom, 0 < f ω) ∧
        sSup (Set.range fun ω : SpecDom ↦ |(f ω)⁻¹|) ≤ τ₀⁻¹ ∧ specLipNorm f ≤ τ₁ := by
  rw [mem_specTruncSet_iff]
  refine and_congr_right fun _ ↦ ⟨?_, ?_⟩
  · rintro ⟨hlow, hlip⟩
    have hfpos : ∀ ω : SpecDom, 0 < f ω := fun ω ↦ hτ₀.trans_le (hlow ω)
    refine ⟨hfpos, csSup_le (Set.range_nonempty _) ?_, hlip⟩
    rintro _ ⟨ω, rfl⟩; dsimp only; rw [abs_of_pos (inv_pos.mpr (hfpos ω))]
    exact inv_anti₀ hτ₀ (hlow ω)
  · rintro ⟨hfpos, hsup, hlip⟩
    refine ⟨fun ω ↦ ?_, hlip⟩
    have hbdd : BddAbove (Set.range fun u : SpecDom ↦ |(f u)⁻¹|) :=
      (isCompact_range ((f.continuous.inv₀ fun u ↦ (hfpos u).ne').abs)).bddAbove
    have hle : (f ω)⁻¹ ≤ τ₀⁻¹ :=
      (abs_of_pos (inv_pos.mpr (hfpos ω))).symm.trans_le ((le_csSup hbdd ⟨ω, rfl⟩).trans hsup)
    simpa only [inv_inv] using inv_anti₀ (inv_pos.mpr (hfpos ω)) hle

private abbrev RatPairSpecDom : Type :=
  {p : ℚ × ℚ // (p.1 : ℝ) ∈ Set.Icc (0 : ℝ) Real.pi ∧
    (p.2 : ℝ) ∈ Set.Icc (0 : ℝ) Real.pi ∧ p.1 ≠ p.2}

private def ratSpecSlope (p : RatPairSpecDom) (f : SpecFun) : ℝ :=
  (f ⟨p.1.1, p.2.1⟩ - f ⟨p.1.2, p.2.2.1⟩) / ((p.1.1 : ℝ) - (p.1.2 : ℝ))

private def ratPairClose (m : ℕ) (p₁ p₂ : RatPairSpecDom) : Prop :=
  |(p₁.1.1 : ℝ) - (p₁.1.2 : ℝ)| ≤ 1 / ((m : ℝ) + 1) ∧
  |(p₂.1.1 : ℝ) - (p₂.1.2 : ℝ)| ≤ 1 / ((m : ℝ) + 1) ∧
  |(p₁.1.1 : ℝ) - (p₂.1.1 : ℝ)| ≤ 1 / ((m : ℝ) + 1)

private def IsUniformRatDiffCauchy (f : SpecFun) : Prop :=
  ∀ k : ℕ, ∃ m : ℕ, ∀ p₁ p₂ : RatPairSpecDom,
    ratPairClose m p₁ p₂ → |ratSpecSlope p₁ f - ratSpecSlope p₂ f| ≤ 1 / ((k : ℝ) + 1)

private theorem exists_rat_mem_SpecDom_close (ω : SpecDom) {r : ℝ} (hr : 0 < r) :
    ∃ q : ℚ, (q : ℝ) ∈ Set.Icc (0 : ℝ) Real.pi ∧ |(q : ℝ) - (ω : ℝ)| < r := by
  have hlt : max (0 : ℝ) ((ω : ℝ) - r) < min Real.pi ((ω : ℝ) + r) := by
    rw [max_lt_iff, lt_min_iff, lt_min_iff]
    exact ⟨⟨Real.pi_pos, by linarith [ω.2.1]⟩, ⟨by linarith [ω.2.2], by linarith⟩⟩
  obtain ⟨q, hq_lo, hq_hi⟩ := exists_rat_btwn hlt
  exact ⟨q, ⟨(le_max_left _ _).trans hq_lo.le, hq_hi.le.trans (min_le_left _ _)⟩,
    abs_sub_lt_iff.mpr ⟨by linarith [hq_hi.trans_le (min_le_right _ _)],
      by linarith [(le_max_right _ _).trans_lt hq_lo]⟩⟩

private theorem abs_sub_le_three_step (x a b y : ℝ) : |x - y| ≤ |x - a| + |a - b| + |y - b| := by
  linarith [abs_sub_le x a y, abs_sub_le a b y, abs_sub_comm b y]

private theorem realSlope_sub_le_of_ratDiffCauchy {f : SpecFun} {k m : ℕ}
    (hm : ∀ p₁ p₂ : RatPairSpecDom,
      ratPairClose m p₁ p₂ → |ratSpecSlope p₁ f - ratSpecSlope p₂ f| ≤ 1 / ((k : ℝ) + 1))
    {a₁ b₁ a₂ b₂ : SpecDom} (hne₁ : a₁ ≠ b₁) (hne₂ : a₂ ≠ b₂)
    (h1 : |(a₁ : ℝ) - (b₁ : ℝ)| < 1 / ((m : ℝ) + 1))
    (h2 : |(a₂ : ℝ) - (b₂ : ℝ)| < 1 / ((m : ℝ) + 1))
    (h12 : |(a₁ : ℝ) - (a₂ : ℝ)| < 1 / ((m : ℝ) + 1)) :
    |(f a₁ - f b₁) / ((a₁ : ℝ) - (b₁ : ℝ)) -
      (f a₂ - f b₂) / ((a₂ : ℝ) - (b₂ : ℝ))| ≤ 1 / ((k : ℝ) + 1) := by
  set δ : ℝ := 1 / ((m : ℝ) + 1)
  have hgap₁ : 0 < |(a₁ : ℝ) - (b₁ : ℝ)| := abs_sub_pos.mpr (Subtype.val_injective.ne hne₁)
  have hgap₂ : 0 < |(a₂ : ℝ) - (b₂ : ℝ)| := abs_sub_pos.mpr (Subtype.val_injective.ne hne₂)
  set η₀ : ℝ := min (min (|(a₁ : ℝ) - (b₁ : ℝ)| / 3) (|(a₂ : ℝ) - (b₂ : ℝ)| / 3))
    (min ((δ - |(a₁ : ℝ) - (b₁ : ℝ)|) / 3)
      (min ((δ - |(a₂ : ℝ) - (b₂ : ℝ)|) / 3) ((δ - |(a₁ : ℝ) - (a₂ : ℝ)|) / 3)))
  have hη₀ : 0 < η₀ := by
    simp only [η₀, lt_min_iff]; exact ⟨⟨by positivity, by positivity⟩,
      ⟨by linarith, ⟨by linarith, by linarith⟩⟩⟩
  have happrox : ∀ (a b : SpecDom) (r : ℝ), 0 < r → r ≤ |(a : ℝ) - (b : ℝ)| / 3 →
      ∃ p : RatPairSpecDom, |(p.1.1 : ℝ) - (a : ℝ)| < r ∧ |(p.1.2 : ℝ) - (b : ℝ)| < r :=
    fun a b r hr hle ↦ by
      obtain ⟨q, hqm, hq⟩ := exists_rat_mem_SpecDom_close a hr
      obtain ⟨s, hsm, hs⟩ := exists_rat_mem_SpecDom_close b hr
      have hne : q ≠ s := fun heq ↦ by
        have htri : |(a : ℝ) - (b : ℝ)| ≤ |(q : ℝ) - (a : ℝ)| + |(s : ℝ) - (b : ℝ)| := by
          rw [abs_sub_comm (q : ℝ), heq]; exact abs_sub_le _ _ _
        linarith
      exact ⟨⟨(q, s), hqm, hsm, hne⟩, hq, hs⟩
  have hseq : ∀ j : ℕ, ∃ p₁ p₂ : RatPairSpecDom,
      |(p₁.1.1 : ℝ) - (a₁ : ℝ)| < min η₀ (1 / ((j : ℝ) + 1)) ∧
      |(p₁.1.2 : ℝ) - (b₁ : ℝ)| < min η₀ (1 / ((j : ℝ) + 1)) ∧
      |(p₂.1.1 : ℝ) - (a₂ : ℝ)| < min η₀ (1 / ((j : ℝ) + 1)) ∧
      |(p₂.1.2 : ℝ) - (b₂ : ℝ)| < min η₀ (1 / ((j : ℝ) + 1)) := fun j ↦ by
    have hrj : 0 < min η₀ (1 / ((j : ℝ) + 1)) := lt_min hη₀ (by positivity)
    obtain ⟨p₁, hp₁a, hp₁b⟩ := happrox a₁ b₁ _ hrj
      ((min_le_left _ _).trans ((min_le_left _ _).trans (min_le_left _ _)))
    obtain ⟨p₂, hp₂a, hp₂b⟩ := happrox a₂ b₂ _ hrj
      ((min_le_left _ _).trans ((min_le_left _ _).trans (min_le_right _ _)))
    exact ⟨p₁, p₂, hp₁a, hp₁b, hp₂a, hp₂b⟩
  choose P₁ P₂ hP using hseq
  have htend_slope : ∀ {a b : SpecDom} {P : ℕ → RatPairSpecDom}, a ≠ b →
      (∀ j, |(P j).1.1 - (a : ℝ)| < min η₀ (1 / ((j : ℝ) + 1)) ∧
        |(P j).1.2 - (b : ℝ)| < min η₀ (1 / ((j : ℝ) + 1))) →
      Tendsto (fun j ↦ ratSpecSlope (P j) f) atTop (𝓝 ((f a - f b) / ((a : ℝ) - (b : ℝ)))) :=
    fun {a b P} hne hclose ↦ by
      have ht : ∀ {u : SpecDom} {g : ℕ → SpecDom},
          (∀ j, |(g j : ℝ) - (u : ℝ)| < min η₀ (1 / ((j : ℝ) + 1))) → Tendsto g atTop (𝓝 u) :=
        fun {u g} hg ↦ Metric.tendsto_atTop.mpr fun ε hε ↦ by
          obtain ⟨N, hN⟩ := exists_nat_gt (1 / ε)
          refine ⟨N, fun j hj ↦ ?_⟩
          rw [Subtype.dist_eq, Real.dist_eq]
          have hN' : 1 < (N : ℝ) * ε := (div_lt_iff₀ hε).mp hN
          have hNj : (N : ℝ) ≤ (j : ℝ) := Nat.cast_le.mpr hj
          exact ((hg j).trans_le (min_le_right _ _)).trans
            ((div_lt_iff₀ (by positivity)).mpr (by nlinarith))
      have ha := ht (g := fun j ↦ ⟨(P j).1.1, (P j).2.1⟩) fun j ↦ (hclose j).1
      have hb := ht (g := fun j ↦ ⟨(P j).1.2, (P j).2.2.1⟩) fun j ↦ (hclose j).2
      exact ((f.continuous.tendsto _ |>.comp ha).sub (f.continuous.tendsto _ |>.comp hb)).div
        ((continuous_subtype_val.tendsto _ |>.comp ha).sub
          (continuous_subtype_val.tendsto _ |>.comp hb))
        (sub_ne_zero.mpr (Subtype.val_injective.ne hne))
  have ht1 := htend_slope hne₁ fun j ↦ ⟨(hP j).1, (hP j).2.1⟩
  have ht2 := htend_slope hne₂ fun j ↦ ⟨(hP j).2.2.1, (hP j).2.2.2⟩
  refine le_of_tendsto' (ht1.sub ht2).abs fun j ↦ hm (P₁ j) (P₂ j) ⟨?_, ?_, ?_⟩
  · have := (min_le_left η₀ (1 / ((j : ℝ) + 1))).trans
      ((min_le_right _ _).trans (min_le_left _ _))
    linarith [abs_sub_le_three_step ((P₁ j).1.1 : ℝ) (a₁ : ℝ) (b₁ : ℝ) ((P₁ j).1.2 : ℝ),
      (hP j).1, (hP j).2.1]
  · have := (min_le_left η₀ (1 / ((j : ℝ) + 1))).trans
      ((min_le_right _ _).trans ((min_le_right _ _).trans (min_le_left _ _)))
    linarith [abs_sub_le_three_step ((P₂ j).1.1 : ℝ) (a₂ : ℝ) (b₂ : ℝ) ((P₂ j).1.2 : ℝ),
      (hP j).2.2.1, (hP j).2.2.2]
  · have := (min_le_left η₀ (1 / ((j : ℝ) + 1))).trans
      ((min_le_right _ _).trans ((min_le_right _ _).trans (min_le_right _ _)))
    linarith [abs_sub_le_three_step ((P₁ j).1.1 : ℝ) (a₁ : ℝ) (a₂ : ℝ) ((P₂ j).1.1 : ℝ),
      (hP j).1, (hP j).2.2.1]

private theorem isSpecC1_iff_isUniformRatDiffCauchy (f : SpecFun) :
    IsSpecC1 f ↔ IsUniformRatDiffCauchy f := by
  constructor
  · intro hf k
    obtain ⟨f', hf'⟩ := isSpecC1_iff.mp hf
    obtain ⟨δ, hδ_pos, hδ⟩ := Metric.uniformContinuous_iff.mp
      (CompactSpace.uniformContinuous_of_continuous f'.continuous)
      (1 / (2 * ((k : ℝ) + 1))) (by positivity)
    obtain ⟨m, hm⟩ := exists_nat_gt (3 / δ)
    have hm_lt : 3 / ((m : ℝ) + 1) < δ :=
      (div_lt_iff₀ (by positivity)).mpr (by linarith [(div_lt_iff₀ hδ_pos).mp hm])
    refine ⟨m, fun p₁ p₂ ⟨hp₁, hp₂, hp₁₂⟩ ↦ ?_⟩
    set φ : ℝ := f' ⟨p₁.1.1, p₁.2.1⟩
    have happrox : ∀ p : RatPairSpecDom,
        (∀ x ∈ Set.Icc (min (p.1.1 : ℝ) (p.1.2 : ℝ)) (max (p.1.1 : ℝ) (p.1.2 : ℝ)),
          |x - (p₁.1.1 : ℝ)| < δ) → |ratSpecSlope p f - φ| ≤ 1 / (2 * ((k : ℝ) + 1)) :=
      fun p hclose ↦ by
        set s := Set.Icc (min (p.1.1 : ℝ) (p.1.2 : ℝ)) (max (p.1.1 : ℝ) (p.1.2 : ℝ))
        have hs_sub : s ⊆ Set.Icc (0 : ℝ) Real.pi :=
          Set.Icc_subset_Icc (le_min p.2.1.1 p.2.2.1.1) (max_le p.2.1.2 p.2.2.1.2)
        have hmvt := (convex_Icc _ _).norm_image_sub_le_of_norm_hasDerivWithin_le'
          (f := Set.IccExtend Real.pi_pos.le f) (f' := Set.IccExtend Real.pi_pos.le f')
          (φ := φ) (C := 1 / (2 * ((k : ℝ) + 1)))
          (fun x hx ↦ by
            simpa only [Set.IccExtend_of_mem _ _ (hs_sub hx)] using
              (hf' ⟨x, hs_sub hx⟩).mono hs_sub)
          (fun x hx ↦ by
            rw [Set.IccExtend_of_mem _ _ (hs_sub hx), Real.norm_eq_abs, ← Real.dist_eq]
            exact (hδ (a := ⟨x, hs_sub hx⟩) (b := ⟨p₁.1.1, p₁.2.1⟩)
              (by simpa only [Subtype.dist_eq, Real.dist_eq] using hclose x hx)).le)
          ⟨min_le_right _ _, le_max_right _ _⟩ ⟨min_le_left _ _, le_max_left _ _⟩
        rw [Set.IccExtend_of_mem _ _ p.2.1, Set.IccExtend_of_mem _ _ p.2.2.1,
          smul_eq_mul, Real.norm_eq_abs, Real.norm_eq_abs] at hmvt
        have hne_r : (p.1.1 : ℝ) - (p.1.2 : ℝ) ≠ 0 :=
          sub_ne_zero.mpr (Rat.cast_injective.ne p.2.2.2)
        rw [ratSpecSlope, div_sub' hne_r, abs_div]
        exact (div_le_iff₀ (abs_pos.mpr hne_r)).mpr hmvt
    have hIcc : ∀ a b x : ℝ, x ∈ Set.Icc (min a b) (max a b) → |x - a| ≤ |a - b| :=
      fun a b x hx ↦ by
        rcases le_total a b with h | h
        · rw [min_eq_left h, max_eq_right h] at hx
          rw [abs_of_nonneg (sub_nonneg.mpr hx.1), abs_of_nonpos (sub_nonpos.mpr h)]
          linarith [hx.2]
        · rw [min_eq_right h, max_eq_left h] at hx
          rw [abs_of_nonpos (sub_nonpos.mpr hx.2), abs_of_nonneg (sub_nonneg.mpr h)]
          linarith [hx.1]
    have hm1 : 1 / ((m : ℝ) + 1) ≤ 3 / ((m : ℝ) + 1) :=
      div_le_div_of_nonneg_right (by norm_num) (by positivity)
    have h1 := happrox p₁ fun x hx ↦ (hIcc _ _ x hx).trans_lt (by linarith)
    have h2 := happrox p₂ fun x hx ↦ (abs_sub_le x (p₂.1.1 : ℝ) (p₁.1.1 : ℝ)).trans_lt <| by
      rw [abs_sub_comm (p₂.1.1 : ℝ)]
      have : 2 / ((m : ℝ) + 1) ≤ 3 / ((m : ℝ) + 1) :=
        div_le_div_of_nonneg_right (by norm_num) (by positivity)
      have : 1 / ((m : ℝ) + 1) + 1 / ((m : ℝ) + 1) = 2 / ((m : ℝ) + 1) := by ring
      linarith [hIcc _ _ x hx]
    calc |ratSpecSlope p₁ f - ratSpecSlope p₂ f|
        = |(ratSpecSlope p₁ f - φ) - (ratSpecSlope p₂ f - φ)| := by ring_nf
      _ ≤ |ratSpecSlope p₁ f - φ| + |ratSpecSlope p₂ f - φ| := abs_sub _ _
      _ ≤ 1 / (2 * ((k : ℝ) + 1)) + 1 / (2 * ((k : ℝ) + 1)) := add_le_add h1 h2
      _ = 1 / ((k : ℝ) + 1) := by field_simp; ring
  · intro hcauchy
    have hswap : ∀ (u v : SpecDom), (v : ℝ) ≠ (u : ℝ) →
        (f v - f u) / ((v : ℝ) - (u : ℝ)) = (f u - f v) / ((u : ℝ) - (v : ℝ)) :=
      fun u v hne ↦ by have : (v : ℝ) - (u : ℝ) ≠ 0 := sub_ne_zero.mpr hne; field_simp; ring
    have hderiv_ex : ∀ ω : SpecDom, ∃ L : ℝ,
        HasDerivWithinAt (Set.IccExtend Real.pi_pos.le f) L (Set.Icc (0 : ℝ) Real.pi) (ω : ℝ) :=
      fun ω ↦ by
        set l : Filter ℝ := 𝓝[Set.Icc (0 : ℝ) Real.pi \ {(ω : ℝ)}] (ω : ℝ)
        have hl_neBot : l.NeBot := Filter.neBot_of_le (tendsto_specDomApproachSeq ω)
        have hcauchy_map : Cauchy (l.map (slope (Set.IccExtend Real.pi_pos.le f) (ω : ℝ))) := by
          rw [Metric.cauchy_iff]; refine ⟨Filter.map_neBot, fun ε hε ↦ ?_⟩
          obtain ⟨k, hk⟩ := exists_nat_gt (1 / ε)
          have hk_lt : 1 / ((k : ℝ) + 1) < ε :=
            (div_lt_iff₀ (by positivity)).mpr (by linarith [(div_lt_iff₀ hε).mp hk])
          obtain ⟨m, hm⟩ := hcauchy k
          refine ⟨slope (Set.IccExtend Real.pi_pos.le f) (ω : ℝ) ''
            (Metric.ball (ω : ℝ) (1 / ((m : ℝ) + 1)) ∩ (Set.Icc (0 : ℝ) Real.pi \ {(ω : ℝ)})),
            Filter.image_mem_map (Filter.inter_mem
              (nhdsWithin_le_nhds (Metric.ball_mem_nhds _ (by positivity))) self_mem_nhdsWithin),
            ?_⟩
          rintro _ ⟨y₁, ⟨hy₁b, hy₁I, hy₁ne⟩, rfl⟩ _ ⟨y₂, ⟨hy₂b, hy₂I, hy₂ne⟩, rfl⟩
          rw [Real.dist_eq, slope_def_field, slope_def_field, Set.IccExtend_of_mem _ _ hy₁I,
            Set.IccExtend_of_mem _ _ hy₂I, Set.IccExtend_val,
            hswap ω ⟨y₁, hy₁I⟩ hy₁ne, hswap ω ⟨y₂, hy₂I⟩ hy₂ne]
          exact (realSlope_sub_le_of_ratDiffCauchy hm
            (fun (h : ω = ⟨y₁, hy₁I⟩) ↦ hy₁ne (congrArg Subtype.val h).symm)
            (fun (h : ω = ⟨y₂, hy₂I⟩) ↦ hy₂ne (congrArg Subtype.val h).symm)
            (by simpa only [Metric.mem_ball, Real.dist_eq, abs_sub_comm] using hy₁b)
            (by simpa only [Metric.mem_ball, Real.dist_eq, abs_sub_comm] using hy₂b)
            (by simp only [sub_self, abs_zero]; positivity)).trans_lt hk_lt
        obtain ⟨L, hL⟩ := cauchy_map_iff_exists_tendsto.mp hcauchy_map
        exact ⟨L, hasDerivWithinAt_iff_tendsto_slope.mpr hL⟩
    choose L hL using hderiv_ex
    have hL_cont : Continuous L := Metric.continuous_iff.mpr fun ω₁ ε hε ↦ by
      obtain ⟨k, hk⟩ := exists_nat_gt (3 / ε)
      have hk_lt : 1 / ((k : ℝ) + 1) < ε / 3 :=
        (div_lt_iff₀ (by positivity)).mpr (by linarith [(div_lt_iff₀ hε).mp hk])
      obtain ⟨m, hm⟩ := hcauchy k
      refine ⟨1 / ((m : ℝ) + 1), by positivity, fun ω₂ hω₂ ↦ ?_⟩
      have hex_y : ∀ ω : SpecDom, ∃ y : SpecDom, ω ≠ y ∧
          |(ω : ℝ) - (y : ℝ)| < 1 / ((m : ℝ) + 1) ∧
          |(f ω - f y) / ((ω : ℝ) - (y : ℝ)) - L ω| < ε / 3 := fun ω ↦ by
        have hball := Metric.tendsto_nhds.mp (tendsto_nhdsWithin_iff.mp
          (tendsto_specDomApproachSeq ω)).1 (1 / ((m : ℝ) + 1)) (by positivity)
        have hclose := Metric.tendsto_nhds.mp ((hasDerivWithinAt_iff_tendsto_slope.mp (hL ω)).comp
          (tendsto_specDomApproachSeq ω)) (ε / 3) (by positivity)
        obtain ⟨j, hj₁, hj₂⟩ := (hball.and hclose).exists
        set y : SpecDom := specDomApproachSeq ω j
        refine ⟨y, fun h ↦ specDomApproachSeq_ne ω j (congrArg Subtype.val h).symm,
          by simpa only [Real.dist_eq, abs_sub_comm] using hj₁, ?_⟩
        dsimp only [Function.comp_apply] at hj₂
        rw [Real.dist_eq, slope_def_field, Set.IccExtend_val, Set.IccExtend_val,
          hswap ω y (specDomApproachSeq_ne ω j)] at hj₂
        exact hj₂
      obtain ⟨y₁, hne₁, hy₁d, hy₁L⟩ := hex_y ω₁; obtain ⟨y₂, hne₂, hy₂d, hy₂L⟩ := hex_y ω₂
      have hmid := realSlope_sub_le_of_ratDiffCauchy hm hne₁ hne₂ hy₁d hy₂d
        (by simpa only [Subtype.dist_eq, Real.dist_eq, abs_sub_comm] using hω₂)
      rw [Real.dist_eq]
      have htri := abs_sub_le_three_step (L ω₂) ((f ω₂ - f y₂) / ((ω₂ : ℝ) - (y₂ : ℝ)))
        ((f ω₁ - f y₁) / ((ω₁ : ℝ) - (y₁ : ℝ))) (L ω₁)
      rw [abs_sub_comm ((f ω₂ - f y₂) / ((ω₂ : ℝ) - (y₂ : ℝ)))] at htri
      rw [abs_sub_comm _ (L ω₁)] at hy₁L
      rw [abs_sub_comm _ (L ω₂)] at hy₂L
      linarith
    exact isSpecC1_iff.mpr ⟨⟨L, hL_cont⟩, hL⟩

/-- Borel measurability of the `C^1([0, π])` subset `{f : SpecFun | IsSpecC1 f}`. -/
theorem measurableSet_isSpecC1 : MeasurableSet {f : SpecFun | IsSpecC1 f} := by
  have heq : {f : SpecFun | IsSpecC1 f} =
      ⋂ k : ℕ, ⋃ m : ℕ, ⋂ p₁ : RatPairSpecDom, ⋂ p₂ : RatPairSpecDom,
        {f : SpecFun | ratPairClose m p₁ p₂ →
          |ratSpecSlope p₁ f - ratSpecSlope p₂ f| ≤ 1 / ((k : ℝ) + 1)} := by
    ext f
    simp only [Set.mem_ofPred_eq, Set.mem_iInter, Set.mem_iUnion,
      isSpecC1_iff_isUniformRatDiffCauchy, IsUniformRatDiffCauchy]
  rw [heq]
  refine MeasurableSet.iInter fun k ↦ MeasurableSet.iUnion fun m ↦
    MeasurableSet.iInter fun p₁ ↦ MeasurableSet.iInter fun p₂ ↦ ?_
  by_cases hcond : ratPairClose m p₁ p₂
  · have hset : {f : SpecFun | ratPairClose m p₁ p₂ →
        |ratSpecSlope p₁ f - ratSpecSlope p₂ f| ≤ 1 / ((k : ℝ) + 1)} =
        {f : SpecFun | |ratSpecSlope p₁ f - ratSpecSlope p₂ f| ≤ 1 / ((k : ℝ) + 1)} := by
      ext f; exact ⟨fun h ↦ h hcond, fun h _ ↦ h⟩
    have hc : ∀ p : RatPairSpecDom, Continuous (ratSpecSlope p) := fun p ↦
      ((continuous_eval_const _).sub (continuous_eval_const _)).div_const _
    rw [hset]; exact (isClosed_le ((hc p₁).sub (hc p₂)).abs continuous_const).measurableSet
  · have hset : {f : SpecFun | ratPairClose m p₁ p₂ →
        |ratSpecSlope p₁ f - ratSpecSlope p₂ f| ≤ 1 / ((k : ℝ) + 1)} = Set.univ := by
      ext f; exact ⟨fun _ ↦ trivial, fun _ hp ↦ (hcond hp).elim⟩
    rw [hset]; exact MeasurableSet.univ

/-- Borel measurability of the truncation set `specTruncSet τ₀ τ₁` in `SpecFun = C([0, π], ℝ)`. -/
theorem measurableSet_specTruncSet (τ₀ τ₁ : ℝ) : MeasurableSet (specTruncSet τ₀ τ₁) := by
  have heq : specTruncSet τ₀ τ₁ =
      {f : SpecFun | IsSpecC1 f} ∩ (⋂ ω : SpecDom, {f : SpecFun | τ₀ ≤ f ω}) ∩
      ({f : SpecFun | ‖f‖ ≤ τ₁} ∩ ⋂ ω₁ : SpecDom, ⋂ ω₂ : SpecDom,
        {f : SpecFun | |f ω₁ - f ω₂| ≤ (τ₁ - ‖f‖) * |(ω₁ : ℝ) - (ω₂ : ℝ)|}) := by
    ext f
    simp only [mem_specTruncSet_iff, Set.mem_inter_iff, Set.mem_ofPred_eq, Set.mem_iInter]
    refine ⟨fun ⟨hc1, hlow, hlip⟩ ↦ ⟨⟨hc1, hlow⟩, (norm_le_specLipNorm f).trans hlip, fun ω₁ ω₂ ↦
        (abs_sub_le_specLipSlope_mul hc1.hasBoundedSpecSlope ω₁ ω₂).trans
          (mul_le_mul_of_nonneg_right
            (by rw [specLipNorm_apply] at hlip; linarith) (abs_nonneg _))⟩,
      fun ⟨⟨hc1, hlow⟩, _, hpair⟩ ↦ by
        have := (specLipSlope_le_of_forall_le hpair).2; rw [specLipNorm_apply]
        exact ⟨hc1, hlow, by linarith⟩⟩
  rw [heq]
  have hcl_low : IsClosed (⋂ ω : SpecDom, {f : SpecFun | τ₀ ≤ f ω}) :=
    isClosed_iInter fun ω ↦ isClosed_le continuous_const (continuous_eval_const ω)
  have hcl_lip : IsClosed ({f : SpecFun | ‖f‖ ≤ τ₁} ∩ ⋂ ω₁ : SpecDom, ⋂ ω₂ : SpecDom,
      {f : SpecFun | |f ω₁ - f ω₂| ≤ (τ₁ - ‖f‖) * |(ω₁ : ℝ) - (ω₂ : ℝ)|}) :=
    (isClosed_le continuous_norm continuous_const).inter <|
      isClosed_iInter fun ω₁ ↦ isClosed_iInter fun ω₂ ↦
        isClosed_le (((continuous_eval_const ω₁).sub (continuous_eval_const ω₂)).abs)
          ((continuous_const.sub continuous_norm).mul continuous_const)
  exact (measurableSet_isSpecC1.inter hcl_low.measurableSet).inter hcl_lip.measurableSet

/-- Precompactness (`TotallyBounded`) of `specTruncSet τ₀ τ₁` in `(C([0, π], ℝ), ‖·‖_∞)` via
Arzelà–Ascoli. -/
theorem totallyBounded_specTruncSet (τ₀ τ₁ : ℝ) : TotallyBounded (specTruncSet τ₀ τ₁) := by
  rcases lt_or_ge τ₁ 0 with hneg | hτ₁
  · have hemp : specTruncSet τ₀ τ₁ = ∅ := by
      ext f; simp only [mem_specTruncSet_iff, Set.mem_empty_iff_false, iff_false, not_and]
      intro _ _ hlip; linarith [(norm_nonneg f).trans ((norm_le_specLipNorm f).trans hlip)]
    rw [hemp]; exact totallyBounded_empty
  · set e := ContinuousMap.isometryEquivBoundedOfCompact (α := SpecDom) (β := ℝ)
    set A : Set (BoundedContinuousFunction SpecDom ℝ) := e '' specTruncSet τ₀ τ₁
    have hcomp : IsCompact (closure A) :=
      BoundedContinuousFunction.arzela_ascoli (Set.Icc (-τ₁) τ₁) isCompact_Icc A
        (fun g ω ⟨f, hf, hfg⟩ ↦ by
          subst hfg
          exact abs_le.mp <|
            (Real.norm_eq_abs (f ω) ▸ f.norm_coe_le_norm ω).trans
              ((norm_le_specLipNorm f).trans (mem_specTruncSet_iff.mp hf).2.2))
        fun ω₀ ↦ Metric.equicontinuousAt_iff.mpr fun ε hε ↦
          ⟨ε / (τ₁ + 1), div_pos hε (by linarith), fun ω hω ⟨g, f, hf, hfg⟩ ↦ by
            subst hfg; obtain ⟨hc1, _, hlip⟩ := mem_specTruncSet_iff.mp hf
            have hslope : specLipSlope f ≤ τ₁ := by
              rw [specLipNorm_apply] at hlip; linarith [norm_nonneg f]
            change dist (f ω₀) (f ω) < ε; rw [Real.dist_eq]
            calc |f ω₀ - f ω| ≤ specLipSlope f * |(ω₀ : ℝ) - (ω : ℝ)| :=
                  abs_sub_le_specLipSlope_mul hc1.hasBoundedSpecSlope ω₀ ω
              _ ≤ (τ₁ + 1) * dist ω ω₀ := by
                  rw [Subtype.dist_eq, Real.dist_eq, abs_sub_comm]
                  exact mul_le_mul_of_nonneg_right (by linarith) (abs_nonneg _)
              _ < (τ₁ + 1) * (ε / (τ₁ + 1)) := mul_lt_mul_of_pos_left hω (by linarith)
              _ = ε := mul_div_cancel₀ ε (by linarith)⟩
    rw [← Set.preimage_image_eq (specTruncSet τ₀ τ₁) e.injective]
    exact totallyBounded_preimage e.isometry.isUniformInducing
      (hcomp.totallyBounded.subset subset_closure)

/-- For `0 < τ₀` and `τ₀ + 2 < τ₁`, `specTruncSet τ₀ τ₁` is not closed in `(C([0, π], ℝ), ‖·‖_∞)`
because smooth hyperbola-smoothed functions in `specTruncSet τ₀ τ₁` converge uniformly to the
non-`C^1` function `ω ↦ τ₀ + (1/2) |ω - π/2|`. -/
theorem not_isClosed_specTruncSet {τ₀ τ₁ : ℝ} (hτ₀ : 0 < τ₀) (hτ₁ : τ₀ + 2 < τ₁) :
    ¬ IsClosed (specTruncSet τ₀ τ₁) := by
  intro hclosed
  set c : ℝ := Real.pi / 2; have hc_pos : 0 < c := by positivity
  set g : SpecFun := ⟨fun ω : SpecDom ↦ τ₀ + (1 / 2 : ℝ) * |(ω : ℝ) - c|, by fun_prop⟩
  set gSeq : ℕ → SpecFun := fun n ↦
    ⟨fun ω : SpecDom ↦
      τ₀ + (1 / 2 : ℝ) * Real.sqrt (((ω : ℝ) - c) ^ 2 + (1 / ((n : ℝ) + 1)) ^ 2), by fun_prop⟩
  have hsqrt_b : ∀ u δ : ℝ, 0 < δ →
      |u| ≤ Real.sqrt (u ^ 2 + δ ^ 2) ∧ Real.sqrt (u ^ 2 + δ ^ 2) ≤ |u| + δ := fun u δ hδ ↦
    ⟨by
      rw [← Real.sqrt_sq_eq_abs]
      exact Real.sqrt_le_sqrt (le_add_of_nonneg_right (sq_nonneg δ)),
     by rw [← Real.sqrt_sq (by positivity : 0 ≤ |u| + δ)]
        exact Real.sqrt_le_sqrt (by have := sq_abs u; nlinarith [abs_nonneg u])⟩
  have hmem : ∀ n : ℕ, gSeq n ∈ specTruncSet τ₀ τ₁ := fun n ↦ by
    rw [mem_specTruncSet_iff]
    set δ : ℝ := 1 / ((n : ℝ) + 1); have hδ_pos : 0 < δ := by positivity
    have hδ_le1 : δ ≤ 1 :=
      div_le_one_of_le₀ (by linarith [Nat.cast_nonneg (α := ℝ) n]) (by positivity)
    set gDeriv : SpecFun := ⟨fun ω : SpecDom ↦
      (1 / 2 : ℝ) * ((ω : ℝ) - c) / Real.sqrt (((ω : ℝ) - c) ^ 2 + δ ^ 2),
      Continuous.div (by fun_prop) (by fun_prop) fun _ ↦ (Real.sqrt_pos.mpr (by positivity)).ne'⟩
    have hderiv : ∀ ω : SpecDom, HasDerivWithinAt (Set.IccExtend Real.pi_pos.le (gSeq n))
        (gDeriv ω) (Set.Icc (0 : ℝ) Real.pi) (ω : ℝ) := fun ω ↦ by
      have hpoly : HasDerivAt (fun x : ℝ ↦ (x - c) ^ 2 + δ ^ 2) (2 * ((ω : ℝ) - c)) (ω : ℝ) := by
        simpa [mul_one] using (((hasDerivAt_id' (ω : ℝ)).sub_const c).pow 2).add_const (δ ^ 2)
      have hF : HasDerivAt (fun x : ℝ ↦ τ₀ + (1 / 2 : ℝ) * Real.sqrt ((x - c) ^ 2 + δ ^ 2))
          (gDeriv ω) (ω : ℝ) :=
        (((hpoly.sqrt (by positivity)).const_mul (1 / 2 : ℝ)).const_add τ₀).congr_deriv <| by
          dsimp only [gDeriv, ContinuousMap.coe_mk]
          ring
      exact hF.hasDerivWithinAt.congr (fun x hx ↦ Set.IccExtend_of_mem _ _ hx)
        (Set.IccExtend_of_mem _ _ ω.2)
    refine ⟨isSpecC1_iff.mpr ⟨gDeriv, hderiv⟩, fun ω ↦ by
      dsimp only [gSeq, ContinuousMap.coe_mk]
      linarith [Real.sqrt_nonneg (((ω : ℝ) - c) ^ 2 + δ ^ 2)], ?_⟩
    rw [specLipNorm_apply, IsSpecC1.specLipSlope_eq_norm_deriv hderiv]
    have hng : ‖gSeq n‖ ≤ τ₀ + 3 / 2 := (ContinuousMap.norm_le _ (by positivity)).mpr fun ω ↦ by
      dsimp only [gSeq, ContinuousMap.coe_mk]; rw [Real.norm_of_nonneg (by positivity)]
      have habs_c : |(ω : ℝ) - c| ≤ 2 := abs_le.mpr
        ⟨by simp only [c]; linarith [ω.2.1, Real.pi_lt_four],
         by simp only [c]; linarith [ω.2.2, Real.pi_lt_four]⟩
      linarith [(hsqrt_b ((ω : ℝ) - c) δ hδ_pos).2]
    have hnd : ‖gDeriv‖ ≤ 1 / 2 := (ContinuousMap.norm_le _ (by positivity)).mpr fun ω ↦ by
      dsimp only [gDeriv, ContinuousMap.coe_mk]
      rw [Real.norm_eq_abs, abs_div, abs_mul, abs_of_pos (by positivity : (0 : ℝ) < 1 / 2),
        abs_of_pos (Real.sqrt_pos.mpr (by positivity)),
        div_le_iff₀ (Real.sqrt_pos.mpr (by positivity))]
      linarith [(hsqrt_b ((ω : ℝ) - c) δ hδ_pos).1]
    linarith
  have htend : Tendsto gSeq atTop (𝓝 g) := Metric.tendsto_atTop.mpr fun ε hε ↦ by
    obtain ⟨N, hN⟩ := exists_nat_gt (1 / ε); refine ⟨N, fun n hn ↦ ?_⟩
    rw [dist_eq_norm]
    have hN' : 1 < (N : ℝ) * ε := (div_lt_iff₀ hε).mp hN
    have hNn : (N : ℝ) ≤ (n : ℝ) := Nat.cast_le.mpr hn
    refine ((ContinuousMap.norm_le _ (by positivity)).mpr fun ω ↦ ?_).trans_lt
      ((div_lt_iff₀ (by positivity)).mpr (by nlinarith) : 1 / ((n : ℝ) + 1) < ε)
    simp only [ContinuousMap.sub_apply, gSeq, g, ContinuousMap.coe_mk, Real.norm_eq_abs]
    have hb := hsqrt_b ((ω : ℝ) - c) (1 / ((n : ℝ) + 1)) (by positivity)
    exact abs_le.mpr ⟨by linarith [(by positivity : (0 : ℝ) < 1 / ((n : ℝ) + 1))],
      by linarith [(by positivity : (0 : ℝ) < 1 / ((n : ℝ) + 1))]⟩
  obtain ⟨g', hg'⟩ := isSpecC1_iff.mp (mem_specTruncSet_iff.mp
    (hclosed.mem_of_tendsto htend (Filter.Eventually.of_forall hmem))).1
  have hc_lt : c < Real.pi := by dsimp only [c]; linarith [Real.pi_pos]
  set ωc : SpecDom := ⟨c, ⟨hc_pos.le, hc_lt.le⟩⟩
  have hslope_c :=
    hasDerivAt_iff_tendsto_slope.mp ((hg' ωc).hasDerivAt (Icc_mem_nhds hc_pos hc_lt))
  have hside : ∀ sgn : ℝ, sgn = 1 ∨ sgn = -1 → sgn / 2 = g' ωc := fun sgn hsgn ↦ by
    have hseq : Tendsto (fun k : ℕ ↦ c + sgn * (c / ((k : ℝ) + 2))) atTop (𝓝[≠] c) :=
      tendsto_nhdsWithin_iff.mpr
        ⟨by simpa only [mul_zero, add_zero] using
          (tendsto_const_nhds (x := c)).add ((tendsto_const_nhds (x := sgn)).mul
            (tendsto_div_nat_add_two c)),
        Filter.Eventually.of_forall fun k ↦ by
          have ht : 0 < c / ((k : ℝ) + 2) := div_pos hc_pos (by positivity)
          rcases hsgn with rfl | rfl <;>
            [exact ne_of_gt (by linarith); exact ne_of_lt (by linarith)]⟩
    have hlim : Tendsto (fun _ : ℕ ↦ sgn / 2) atTop (𝓝 (g' ωc)) :=
      (hslope_c.comp hseq).congr fun k ↦ by
        dsimp only [Function.comp_apply]
        set t : ℝ := c / ((k : ℝ) + 2); have ht_pos : 0 < t := div_pos hc_pos (by positivity)
        have ht_le : t ≤ c := div_le_self hc_pos.le (by linarith [Nat.cast_nonneg (α := ℝ) k])
        have hmt : c + sgn * t ∈ Set.Icc (0 : ℝ) Real.pi := by
          rcases hsgn with rfl | rfl <;>
            exact ⟨by linarith, by dsimp only [c] at ht_le ⊢; linarith⟩
        rw [slope_def_field, Set.IccExtend_of_mem _ _ hmt, Set.IccExtend_of_mem _ _ ωc.2]
        dsimp only [g, ContinuousMap.coe_mk]
        rw [add_sub_cancel_left, sub_self, abs_zero, abs_mul, abs_of_pos ht_pos]
        rcases hsgn with rfl | rfl <;>
          [simp only [abs_one, one_mul]; simp only [abs_neg, abs_one, one_mul]] <;>
          (field_simp; ring)
    exact tendsto_nhds_unique tendsto_const_nhds hlim
  linarith [hside 1 (Or.inl rfl), hside (-1) (Or.inr rfl)]

/-- For `0 < τ₀` and `τ₀ + 2 < τ₁`, `specTruncSet τ₀ τ₁` is not compact in
`(C([0, π], ℝ), ‖·‖_∞)` because it is not closed. -/
theorem not_isCompact_specTruncSet {τ₀ τ₁ : ℝ} (hτ₀ : 0 < τ₀) (hτ₁ : τ₀ + 2 < τ₁) :
    ¬ IsCompact (specTruncSet τ₀ τ₁) :=
  fun hc ↦ not_isClosed_specTruncSet hτ₀ hτ₁ hc.isClosed

end Papers.arxiv_2409_16207
