module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Thomas A. Courtade, Max Fathi, "Stability
   of the Poincaré–Korn Inequality", arXiv:2405.01441, https://arxiv.org/abs/2405.01441, DOI:
   https://doi.org/10.1007/s00205-025-02127-7. Original paper copyright (c) 2025 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2405_01441.GaussianConvolutionApprox

import Mathlib.Analysis.Calculus.BumpFunction.Convolution
import Mathlib.Analysis.Calculus.ContDiff.Convolution
import Mathlib.Analysis.Convolution
import TauCeti.MeasureTheory.Function.Lp.ApproximateIdentity
import TauCeti.MeasureTheory.Function.Lp.DominatedConvergence
import TauCeti.MeasureTheory.Function.Lp.Norm

/-!
# Admissible Vector-Field Approximation for the Gaussian Poincaré--Korn Inequality

$L^2(\gamma)$ continuity of the projected residual $w - a_w$, extension of the Gaussian
Poincaré--Korn bound from $C^3_c$ to compactly supported differentiable fields by bump-function
mollification, and extension to all admissible vector fields $u \in \mathcal{C}(\gamma)$ via
radial cutoff, supporting Thomas A. Courtade and Max Fathi, *Stability of the Poincaré--Korn
inequality* (`arXiv:2405.01441v1`, `main.tex`), proved under
standard Lean axioms.

## Main declarations

- `Papers.arxiv_2405_01441.tendsto_proj_norm_sq_of_tendsto_eLpNorm_sub`: continuity of
  $\int \|(f - \int f\,d\gamma) - a_{f - \int f\,d\gamma}\|^2\,d\gamma$ under $L^2(\gamma)$
  convergence.
- `Papers.arxiv_2405_01441.poincareKorn_differentiable_hasCompactSupport`: Gaussian
  Poincaré--Korn inequality for compactly supported differentiable fields with $L^2(\gamma)$
  value and symmetrized gradient.
- `Papers.arxiv_2405_01441.poincareKorn_isAdmissiblePKField`: Gaussian Poincaré--Korn inequality
  $\inf_{A \in \mathcal{A}} \int \|u - A x\|^2\,d\gamma \le
  2\int \|\nabla_s u\|_{\mathrm{HS}}^2\,d\gamma$ for every admissible field
  $u \in \mathcal{C}(\gamma)$.

## Source correspondence

- Section 1 (`main.tex` lines 105--110, Proposition 1 Part A): density extension of $C_{PK}(\gamma)
  \le 1$ to all admissible vector fields.

## Formalization Notes

See `Papers/arxiv_2405_01441/PoincareKorn.lean` and `README.md#formalization-notes`.
-/

public section

noncomputable section

namespace Papers.arxiv_2405_01441

open Filter MeasureTheory ProbabilityTheory Set Topology
open scoped ContDiff Convolution ENNReal InnerProductSpace NNReal RealInnerProductSpace

section AdmissibleApprox

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]

/-- Continuity of the squared $L^2(\gamma)$-distance of the centered field to `antisymCLMSubmodule`
under $L^2(\gamma)$ convergence. -/
theorem tendsto_proj_norm_sq_of_tendsto_eLpNorm_sub {g : E → E} {f : ℕ → E → E}
    (hg : MemLp g 2 (stdGaussian E)) (hf : ∀ k, MemLp (f k) 2 (stdGaussian E))
    (htend : Tendsto (fun k ↦ eLpNorm (f k - g) 2 (stdGaussian E)) atTop (𝓝 0)) :
    Tendsto
      (fun k ↦
        let γ := stdGaussian E
        let wk : E → E := fun x ↦ f k x - ∫ y, f k y ∂γ
        ∫ x, ‖wk x - antisymProj γ wk x‖ ^ 2 ∂γ)
      atTop
      (𝓝
        (let γ := stdGaussian E
        let w : E → E := fun x ↦ g x - ∫ y, g y ∂γ
        ∫ x, ‖w x - antisymProj γ w x‖ ^ 2 ∂γ)) := by
  let γ := stdGaussian E
  have hγ2 : MemLp (id : E → E) 2 γ := (isProbIsotropicMeasure_stdGaussian E).memLp_two_id
  have hmean : Tendsto (fun k ↦ ∫ y, f k y ∂γ) atTop (𝓝 (∫ y, g y ∂γ)) := by
    rw [Metric.tendsto_atTop]
    intro ε hε
    obtain ⟨N, hN⟩ := ENNReal.tendsto_atTop_zero.mp htend (ENNReal.ofReal (ε / 2))
      (ENNReal.ofReal_pos.mpr (half_pos hε))
    refine ⟨N, fun k hk ↦ ?_⟩
    have hdiff_lp : MemLp (f k - g) 2 γ := (hf k).sub hg
    have h1 := hdiff_lp.integral_norm_le_mul_eLpNorm (p := 2) one_le_two
    simp only [γ, measure_univ, ENNReal.one_rpow, ENNReal.toReal_one, one_mul] at h1
    have h2 : ‖(∫ y, f k y ∂γ) - ∫ y, g y ∂γ‖ ≤ ∫ y, ‖(f k - g) y‖ ∂γ := by
      rw [← integral_sub ((hf k).integrable one_le_two) (hg.integrable one_le_two)]
      exact norm_integral_le_integral_norm _
    have h3 : eLpNorm (f k - g) 2 γ ≤ ENNReal.ofReal (ε / 2) := hN k hk
    have h4 : (eLpNorm (f k - g) 2 γ).toReal ≤ ε / 2 :=
      (ENNReal.toReal_mono ENNReal.ofReal_ne_top h3).trans
        (ENNReal.toReal_ofReal (half_pos hε).le).le
    rw [dist_eq_norm]
    exact ((h2.trans h1).trans h4).trans_lt (half_lt_self hε)
  let wk : ℕ → E → E := fun k x ↦ f k x - ∫ y, f k y ∂γ
  let w : E → E := fun x ↦ g x - ∫ y, g y ∂γ
  have hwk_lp (k : ℕ) : MemLp (wk k) 2 γ := (hf k).sub (memLp_const _)
  have hw_lp : MemLp w 2 γ := hg.sub (memLp_const _)
  have hwk_tend : Tendsto (fun k ↦ eLpNorm (wk k - w) 2 γ) atTop (𝓝 0) := by
    have hsub (k : ℕ) : wk k - w = (f k - g) - fun _ ↦ (∫ y, f k y ∂γ) - ∫ y, g y ∂γ := by
      ext x; simp [wk, w]; abel
    simp_rw [hsub]
    have hmean_enn :
        Tendsto (fun k ↦ ENNReal.ofReal ‖(∫ y, f k y ∂γ) - ∫ y, g y ∂γ‖) atTop (𝓝 0) := by
      have hsub0 : Tendsto (fun k ↦ ‖(∫ y, f k y ∂γ) - ∫ y, g y ∂γ‖) atTop (𝓝 0) := by
        simpa using (hmean.sub_const (∫ y, g y ∂γ)).norm
      have hc : Tendsto (fun k ↦ ENNReal.ofReal ‖(∫ y, f k y ∂γ) - ∫ y, g y ∂γ‖) atTop
          (𝓝 (ENNReal.ofReal 0)) :=
        (ENNReal.continuous_ofReal.tendsto 0).comp hsub0
      rwa [ENNReal.ofReal_zero] at hc
    have hadd : Tendsto
        (fun k ↦ eLpNorm (f k - g) 2 γ + ENNReal.ofReal ‖(∫ y, f k y ∂γ) - ∫ y, g y ∂γ‖)
        atTop (𝓝 0) := by
      simpa only [add_zero] using htend.add hmean_enn
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hadd
      (Eventually.of_forall fun _ ↦ by positivity)
      (Eventually.of_forall fun k ↦ ?_)
    calc eLpNorm ((f k - g) - fun _ ↦ (∫ y, f k y ∂γ) - ∫ y, g y ∂γ) 2 γ
        ≤ eLpNorm (f k - g) 2 γ +
            eLpNorm (fun _ : E ↦ (∫ y, f k y ∂γ) - ∫ y, g y ∂γ) 2 γ :=
          eLpNorm_sub_le one_le_two
      _ = eLpNorm (f k - g) 2 γ + ENNReal.ofReal ‖(∫ y, f k y ∂γ) - ∫ y, g y ∂γ‖ := by
          rw [eLpNorm_const' _ (by norm_num) (by norm_num), ofReal_norm]
          simp [γ]
  let rk : ℕ → E → E := fun k x ↦ wk k x - antisymProj γ (wk k) x
  let r : E → E := fun x ↦ w x - antisymProj γ w x
  have hrk_lp (k : ℕ) : MemLp (rk k) 2 γ :=
    (hwk_lp k).sub (hγ2.continuousLinearMap_comp (antisymProj γ (wk k)))
  have hr_lp : MemLp r 2 γ :=
    hw_lp.sub (hγ2.continuousLinearMap_comp (antisymProj γ w))
  have hrk_tend : Tendsto (fun k ↦ eLpNorm (rk k - r) 2 γ) atTop (𝓝 0) := by
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hwk_tend
      (Eventually.of_forall fun _ ↦ by positivity) (Eventually.of_forall fun k ↦ ?_)
    have hdiff_eq : rk k - r =
        fun x ↦ (wk k - w) x - antisymProj γ (wk k - w) x := by
      ext x
      dsimp only [rk, r, Pi.sub_apply]
      rw [antisymProj_sub hγ2 (hwk_lp k) hw_lp, sub_apply]
      abel
    have hdiff_lp : MemLp (rk k - r) 2 γ := (hrk_lp k).sub hr_lp
    have hwk_diff_lp : MemLp (wk k - w) 2 γ := (hwk_lp k).sub hw_lp
    have hint_le : ∫ x, ‖(rk k - r) x‖ ^ 2 ∂γ ≤ ∫ x, ‖(wk k - w) x‖ ^ 2 ∂γ := by
      have hbdd : BddBelow
          (Set.range fun A : antisymCLMSubmodule E ↦ ∫ x, ‖(wk k - w) x - A.1 x‖ ^ 2 ∂γ) :=
        ⟨0, Set.forall_mem_range.mpr fun _ ↦ integral_nonneg fun _ ↦ sq_nonneg _⟩
      simp_rw [hdiff_eq]
      rw [integral_norm_sub_antisymProj_sq_eq_iInf hγ2 hwk_diff_lp]
      simpa using ciInf_le hbdd 0
    have hint_rpow_le :
        ∫ x, ‖(rk k - r) x‖ ^ (2 : ℝ≥0∞).toReal ∂γ ≤
          ∫ x, ‖(wk k - w) x‖ ^ (2 : ℝ≥0∞).toReal ∂γ := by
      simpa [ENNReal.toReal_ofNat] using hint_le
    rw [hdiff_lp.eLpNorm_eq_integral_rpow_norm (by norm_num) (by norm_num : (2 : ℝ≥0∞) ≠ ⊤),
      hwk_diff_lp.eLpNorm_eq_integral_rpow_norm (by norm_num) (by norm_num : (2 : ℝ≥0∞) ≠ ⊤)]
    exact ENNReal.ofReal_le_ofReal (Real.rpow_le_rpow
      (integral_nonneg fun _ ↦ by positivity) hint_rpow_le (by positivity))
  exact MeasureTheory.tendsto_integral_norm_sq_of_tendsto_eLpNorm_sub hr_lp hrk_lp hrk_tend

/-- Gaussian Poincaré--Korn inequality for compactly supported differentiable vector fields with
$g \in L^2(\gamma)$ and $\nabla_s g \in L^2(\gamma)$. -/
theorem poincareKorn_differentiable_hasCompactSupport {g : E → E}
    (hg_diff : Differentiable ℝ g) (hg_supp : HasCompactSupport g)
    (hg_lp : MemLp g 2 (stdGaussian E)) (hg_sym : MemLp (symGrad g) 2 (stdGaussian E)) :
    let γ := stdGaussian E
    let w : E → E := fun x ↦ g x - ∫ y, g y ∂γ
    ∫ x, ‖w x - antisymProj γ w x‖ ^ 2 ∂γ ≤ 2 * ∫ x, TauCeti.PDE.eucHsSq (symGrad g x) ∂γ := by
  intro γ w
  obtain ⟨R, hR⟩ := hg_supp.isCompact.isBounded.subset_closedBall (0 : E)
  have hg_out (x : E) (hx : x ∉ Metric.closedBall (0 : E) R) : g x = 0 :=
    image_eq_zero_of_notMem_tsupport fun hts ↦ hx (hR hts)
  have hsym_out (x : E) (hx : x ∉ Metric.closedBall (0 : E) R) : symGrad g x = 0 := by
    have hf0 : fderiv ℝ g x = 0 := by
      refine (hasFDerivAt_zero_of_eventually_const (0 : E) ?_).fderiv
      filter_upwards [hg_supp.isClosed.isOpen_compl.mem_nhds fun hts ↦ hx (hR hts)] with y hy
      exact image_eq_zero_of_notMem_tsupport hy
    simp [symGrad_def, hf0]
  have hg_vol : MemLp g 2 volume := memLp_volume_of_memLp_stdGaussian_of_supported hg_lp hg_out
  have hsym_vol : MemLp (symGrad g) 2 volume :=
    memLp_volume_of_memLp_stdGaussian_of_supported hg_sym hsym_out
  let φ : ℕ → ContDiffBump (0 : E) := fun k ↦
    { rIn := ((k : ℝ) + 1)⁻¹ / 2
      rOut := ((k : ℝ) + 1)⁻¹
      rIn_pos := by positivity
      rIn_lt_rOut := half_lt_self (by positivity) }
  have hφ_rOut : Tendsto (fun k ↦ (φ k).rOut) atTop (𝓝 0) := by
    simpa [one_div] using (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ))
  let f : ℕ → E → E := fun k ↦ (φ k).normed volume ⋆[ContinuousLinearMap.lsmul ℝ ℝ, volume] g
  have hf_cd (k : ℕ) : ContDiff ℝ 3 (f k) :=
    (φ k).hasCompactSupport_normed.contDiff_convolution_left (n := 3)
      (ContinuousLinearMap.lsmul ℝ ℝ) ((φ k).contDiff_normed (n := 3))
      hg_diff.continuous.locallyIntegrable
  have hf_supp (k : ℕ) : HasCompactSupport (f k) :=
    (φ k).hasCompactSupport_normed.convolution (ContinuousLinearMap.lsmul ℝ ℝ) hg_supp
  have hsym_f (k : ℕ) :
      symGrad (f k) =
        (φ k).normed volume ⋆[ContinuousLinearMap.lsmul ℝ ℝ, volume] symGrad g :=
    funext fun x ↦ symGrad_convolution_eq (φ k) hg_diff hg_supp hsym_vol x
  have h2ne : (2 : ℝ≥0∞) ≠ ⊤ := by norm_num
  have hf_lp (k : ℕ) : MemLp (f k) 2 γ := by
    have hvol : MemLp (f k) 2 volume :=
      (Lp.memLp (TauCeti.normedBumpLp h2ne (φ k) volume (hg_vol.toLp g))).ae_eq
        (TauCeti.normedBumpLp_ae_eq_convolution h2ne (φ k) hg_vol)
    exact hvol.mono_measure stdGaussian_le_volume
  have hsym_f_lp (k : ℕ) : MemLp (symGrad (f k)) 2 γ := by
    have hvol : MemLp (symGrad (f k)) 2 volume := by
      rw [hsym_f]
      exact (Lp.memLp (TauCeti.normedBumpLp h2ne (φ k) volume (hsym_vol.toLp (symGrad g)))).ae_eq
        (TauCeti.normedBumpLp_ae_eq_convolution h2ne (φ k) hsym_vol)
    exact hvol.mono_measure stdGaussian_le_volume
  have hf_tend : Tendsto (fun k ↦ eLpNorm (f k - g) 2 γ) atTop (𝓝 0) :=
    tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds
      (TauCeti.tendsto_eLpNorm_normed_convolution_sub h2ne hφ_rOut hg_vol)
      (Eventually.of_forall fun _ ↦ by positivity)
      (Eventually.of_forall fun k ↦ eLpNorm_mono_measure _ stdGaussian_le_volume)
  have hsym_tend : Tendsto (fun k ↦ eLpNorm (symGrad (f k) - symGrad g) 2 γ) atTop (𝓝 0) := by
    simp_rw [hsym_f]
    exact tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds
      (TauCeti.tendsto_eLpNorm_normed_convolution_sub h2ne hφ_rOut hsym_vol)
      (Eventually.of_forall fun _ ↦ by positivity)
      (Eventually.of_forall fun k ↦ eLpNorm_mono_measure _ stdGaussian_le_volume)
  have hlim_lhs := tendsto_proj_norm_sq_of_tendsto_eLpNorm_sub hg_lp hf_lp hf_tend
  have hlim_rhs : Tendsto (fun k ↦ 2 * ∫ x, TauCeti.PDE.eucHsSq (symGrad (f k) x) ∂γ) atTop
      (𝓝 (2 * ∫ x, TauCeti.PDE.eucHsSq (symGrad g x) ∂γ)) :=
    (tendsto_integral_eucHsSq_of_tendsto_eLpNorm_sub hg_sym hsym_f_lp hsym_tend).const_mul 2
  exact le_of_tendsto_of_tendsto' hlim_lhs hlim_rhs fun k ↦
    poincareKorn_contDiff_hasCompactSupport (hf_cd k) (hf_supp k)

/-- **Gaussian Poincaré--Korn inequality on every admissible field** $u \in \mathcal{C}(\gamma)$:
$\inf_{A \in \mathcal{A}} \int \|u - A x\|^2\,d\gamma \le
2\int \|\nabla_s u\|_{\mathrm{HS}}^2\,d\gamma$. -/
theorem poincareKorn_isAdmissiblePKField {u : E → E}
    (hu : IsAdmissiblePKField (stdGaussian E) u) :
    (⨅ A : antisymCLMSubmodule E, ∫ x, ‖u x - A.1 x‖ ^ 2 ∂stdGaussian E) ≤
      2 * ∫ x, TauCeti.PDE.eucHsSq (symGrad u x) ∂stdGaussian E := by
  let γ := stdGaussian E
  have hγ2 : MemLp (id : E → E) 2 γ := (isProbIsotropicMeasure_stdGaussian E).memLp_two_id
  let χ : ContDiffBump (0 : E) :=
    { rIn := 1
      rOut := 2
      rIn_pos := zero_lt_one
      rIn_lt_rOut := one_lt_two }
  have hχ_cd : ContDiff ℝ 1 χ := χ.contDiff
  obtain ⟨Bχ, hBχ⟩ :=
    (χ.hasCompactSupport.fderiv ℝ).exists_bound_of_continuous (hχ_cd.continuous_fderiv one_ne_zero)
  let Bχ' : ℝ := max Bχ 0
  have hBχ'_nn : 0 ≤ Bχ' := le_max_right _ _
  let r : ℕ → ℝ := fun n ↦ ((n : ℝ) + 1)⁻¹
  have hr_pos (n : ℕ) : 0 < r n := by dsimp only [r]; positivity
  have hr_le_one (n : ℕ) : r n ≤ 1 := by
    dsimp only [r]
    exact inv_le_one_of_one_le₀ (by linarith [Nat.cast_nonneg (α := ℝ) n])
  have hr_tend : Tendsto r atTop (𝓝 0) := by
    simpa [r, one_div] using (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ))
  let χn : ℕ → E → ℝ := fun n x ↦ χ (r n • x)
  let un : ℕ → E → E := fun n x ↦ χn n x • u x
  have hχn_cd (n : ℕ) : ContDiff ℝ 1 (χn n) := hχ_cd.comp (contDiff_const.smul contDiff_id)
  have hχn_bd (n : ℕ) (x : E) : ‖χn n x‖ ≤ 1 := by
    rw [Real.norm_of_nonneg (χ.nonneg' _)]
    exact χ.le_one
  have hdχn_bd (n : ℕ) (x : E) : ‖fderiv ℝ (χn n) x‖ ≤ Bχ' * r n := by
    have hd : HasFDerivAt (χn n) (r n • fderiv ℝ χ (r n • x)) x := by
      have h1 : HasFDerivAt (fun y : E ↦ r n • y) (r n • ContinuousLinearMap.id ℝ E) x :=
        (hasFDerivAt_id x).const_smul (r n)
      refine ((hχ_cd.differentiable one_ne_zero (r n • x)).hasFDerivAt.comp x h1).congr_fderiv ?_
      ext v; simp
    rw [hd.fderiv, norm_smul, Real.norm_of_nonneg (hr_pos n).le, mul_comm]
    exact mul_le_mul_of_nonneg_right ((hBχ (r n • x)).trans (le_max_left _ _)) (hr_pos n).le
  have hun_diff (n : ℕ) : Differentiable ℝ (un n) :=
    ((hχn_cd n).differentiable one_ne_zero).smul hu.differentiable
  have hun_supp (n : ℕ) : HasCompactSupport (un n) := by
    refine HasCompactSupport.of_support_subset_isCompact
      (isCompact_closedBall (0 : E) (2 * ((n : ℝ) + 1))) fun x hx ↦ ?_
    rw [Function.mem_support] at hx
    rw [Metric.mem_closedBall, dist_zero_right]
    by_contra hlt
    push Not at hlt
    have hdist : χ.rOut ≤ dist (r n • x) 0 := by
      rw [dist_zero_right, norm_smul, Real.norm_of_nonneg (hr_pos n).le]
      dsimp only [χ, r]
      have : 2 * ((n : ℝ) + 1) * ((n : ℝ) + 1)⁻¹ = 2 := by
        have : (n : ℝ) + 1 ≠ 0 := by positivity
        field_simp
      nlinarith [hr_pos n]
    have h0 : χn n x = 0 := χ.zero_of_le_dist hdist
    exact hx (by simp [un, h0])
  have hun_lp (n : ℕ) : MemLp (un n) 2 γ :=
    hu.memLp.mono ((hun_diff n).continuous.aestronglyMeasurable)
      (ae_of_all _ fun x ↦ by
        rw [norm_smul]
        calc ‖χn n x‖ * ‖u x‖ ≤ 1 * ‖u x‖ := mul_le_mul_of_nonneg_right (hχn_bd n x) (norm_nonneg _)
          _ = ‖u x‖ := one_mul _)
  have hsym_un (n : ℕ) (x : E) :
      symGrad (un n) x =
        χn n x • symGrad u x + TauCeti.PDE.symPartL ((fderiv ℝ (χn n) x).smulRight (u x)) := by
    have hd : HasFDerivAt (un n)
        (χn n x • fderiv ℝ u x + (fderiv ℝ (χn n) x).smulRight (u x)) x := by
      change HasFDerivAt (χn n • u) _ x
      simpa [add_comm] using
        ((hχn_cd n).differentiable one_ne_zero x).hasFDerivAt.smul (hu.differentiable x).hasFDerivAt
    rw [symGrad_def, hd.fderiv, map_add, map_smul, symGrad_def]
  have hsym_un_lp (n : ℕ) : MemLp (symGrad (un n)) 2 γ := by
    have h1 : MemLp (fun x ↦ χn n x • symGrad u x) 2 γ :=
      hu.memLp_symGrad.mono
        ((((hχn_cd n).continuous).aestronglyMeasurable.smul
          hu.memLp_symGrad.aestronglyMeasurable))
        (ae_of_all _ fun x ↦ by
          rw [norm_smul]
          calc ‖χn n x‖ * ‖symGrad u x‖ ≤ 1 * ‖symGrad u x‖ :=
                mul_le_mul_of_nonneg_right (hχn_bd n x) (norm_nonneg _)
            _ = ‖symGrad u x‖ := one_mul _)
    have h2 : MemLp (fun x ↦ TauCeti.PDE.symPartL ((fderiv ℝ (χn n) x).smulRight (u x))) 2 γ :=
      (hu.memLp.const_smul (Bχ' * r n)).mono
        ((TauCeti.PDE.symPartL.continuous.comp
          (isBoundedBilinearMap_smulRight.continuous.comp
            (((hχn_cd n).continuous_fderiv one_ne_zero).prodMk
              hu.differentiable.continuous))).aestronglyMeasurable)
        (ae_of_all _ fun x ↦ by
          calc ‖TauCeti.PDE.symPartL ((fderiv ℝ (χn n) x).smulRight (u x))‖
              ≤ ‖(fderiv ℝ (χn n) x).smulRight (u x)‖ := TauCeti.PDE.norm_symPartL_le _
            _ ≤ ‖fderiv ℝ (χn n) x‖ * ‖u x‖ := (ContinuousLinearMap.norm_smulRight_apply _ _).le
            _ ≤ (Bχ' * r n) * ‖u x‖ :=
                mul_le_mul_of_nonneg_right (hdχn_bd n x) (norm_nonneg _)
            _ = ‖(Bχ' * r n) • u x‖ := by
                rw [norm_smul, Real.norm_of_nonneg (mul_nonneg hBχ'_nn (hr_pos n).le)])
    exact (h1.add h2).ae_eq (ae_of_all _ fun x ↦ by dsimp; rw [hsym_un n x])
  have h2ne : (2 : ℝ≥0∞) ≠ ⊤ := by norm_num
  have hun_tend : Tendsto (fun n ↦ eLpNorm (un n - u) 2 γ) atTop (𝓝 0) := by
    refine TauCeti.tendsto_eLpNorm_sub_of_ae_tendsto h2ne
      (Eventually.of_forall fun n ↦ (hun_lp n).aestronglyMeasurable) hu.memLp (C := 2)
      (Eventually.of_forall fun n ↦ Eventually.of_forall fun x ↦ ?_)
      (Eventually.of_forall fun x ↦ ?_)
    · have h1 : ‖un n x - u x‖ ≤ 2 * ‖u x‖ := by
        calc ‖χn n x • u x - u x‖ ≤ ‖χn n x • u x‖ + ‖u x‖ := norm_sub_le _ _
          _ ≤ 1 * ‖u x‖ + ‖u x‖ := by
              rw [norm_smul]
              exact add_le_add (mul_le_mul_of_nonneg_right (hχn_bd n x) (norm_nonneg (u x))) le_rfl
          _ = 2 * ‖u x‖ := by ring
      calc ‖un n x - u x‖ₑ = ENNReal.ofReal ‖un n x - u x‖ := (ofReal_norm (un n x - u x)).symm
        _ ≤ ENNReal.ofReal (2 * ‖u x‖) := ENNReal.ofReal_le_ofReal h1
        _ = ↑(2 : ℝ≥0) * ‖u x‖ₑ := by
            rw [ENNReal.ofReal_mul zero_le_two, ofReal_norm (u x)]; norm_num
    · have h0 : Tendsto (fun n ↦ r n • x) atTop (𝓝 0) := by
        simpa using hr_tend.smul_const x
      have hev : ∀ᶠ n in atTop, un n x = u x := by
        filter_upwards [Metric.tendsto_nhds.mp h0 1 zero_lt_one] with n hn
        rw [dist_zero_right] at hn
        have h1 : χn n x = 1 := χ.one_of_mem_closedBall (by
          rw [Metric.mem_closedBall, dist_zero_right]; exact hn.le)
        simp [un, h1]
      exact tendsto_const_nhds.congr' (hev.mono fun _ h ↦ h.symm)
  have hsym_tend : Tendsto (fun n ↦ eLpNorm (symGrad (un n) - symGrad u) 2 γ) atTop (𝓝 0) := by
    let bound : E → ℝ := fun x ↦ 2 * ‖symGrad u x‖ + Bχ' * ‖u x‖
    have hbound_lp : MemLp bound 2 γ :=
      (hu.memLp_symGrad.norm.const_mul 2).add (hu.memLp.norm.const_mul Bχ')
    refine TauCeti.tendsto_eLpNorm_sub_of_ae_tendsto h2ne
      (Eventually.of_forall fun n ↦ (hsym_un_lp n).aestronglyMeasurable) hbound_lp (C := 1)
      (Eventually.of_forall fun n ↦ Eventually.of_forall fun x ↦ ?_)
      (Eventually.of_forall fun x ↦ ?_)
    · rw [ENNReal.coe_one, one_mul, eNorm_le_iff_norm_le]
      have hnonneg : 0 ≤ bound x := by dsimp only [bound]; positivity
      rw [Real.norm_of_nonneg hnonneg, hsym_un n x]
      have hrew :
          χn n x • symGrad u x + TauCeti.PDE.symPartL ((fderiv ℝ (χn n) x).smulRight (u x)) -
            symGrad u x =
          (χn n x - 1) • symGrad u x +
            TauCeti.PDE.symPartL ((fderiv ℝ (χn n) x).smulRight (u x)) := by
        rw [sub_smul, one_smul]; abel
      rw [hrew]
      calc ‖(χn n x - 1) • symGrad u x +
            TauCeti.PDE.symPartL ((fderiv ℝ (χn n) x).smulRight (u x))‖
          ≤ ‖(χn n x - 1) • symGrad u x‖ +
              ‖TauCeti.PDE.symPartL ((fderiv ℝ (χn n) x).smulRight (u x))‖ := norm_add_le _ _
        _ ≤ 2 * ‖symGrad u x‖ + (Bχ' * r n) * ‖u x‖ := by
            refine add_le_add ?_ ?_
            · rw [norm_smul]
              have hχ1 : ‖χn n x - 1‖ ≤ 2 :=
                (norm_sub_le _ _).trans (by linarith [hχn_bd n x, norm_one (α := ℝ)])
              exact mul_le_mul_of_nonneg_right hχ1 (norm_nonneg _)
            · exact (TauCeti.PDE.norm_symPartL_le _).trans
                ((ContinuousLinearMap.norm_smulRight_apply _ _).le.trans
                  (mul_le_mul_of_nonneg_right (hdχn_bd n x) (norm_nonneg _)))
        _ ≤ 2 * ‖symGrad u x‖ + Bχ' * ‖u x‖ := by
            have hr1 := hr_le_one n
            have hbr : (Bχ' * r n) * ‖u x‖ ≤ Bχ' * ‖u x‖ := by
              calc (Bχ' * r n) * ‖u x‖ ≤ (Bχ' * 1) * ‖u x‖ := by gcongr
                _ = Bχ' * ‖u x‖ := by ring
            linarith
    · have h0 : Tendsto (fun n ↦ r n • x) atTop (𝓝 0) := by
        simpa using hr_tend.smul_const x
      have hev : ∀ᶠ n in atTop, symGrad (un n) x = symGrad u x := by
        filter_upwards [Metric.tendsto_nhds.mp h0 1 zero_lt_one] with n hn
        rw [dist_zero_right] at hn
        have h1 : χn n x = 1 := χ.one_of_mem_closedBall (by
          rw [Metric.mem_closedBall, dist_zero_right]; exact hn.le)
        have hd0 : fderiv ℝ (χn n) x = 0 := by
          refine (hasFDerivAt_zero_of_eventually_const (1 : ℝ) ?_).fderiv
          have hopen : IsOpen {y : E | ‖r n • y‖ < 1} :=
            isOpen_lt (continuous_const.smul continuous_id).norm continuous_const
          filter_upwards [hopen.mem_nhds hn] with y hy
          exact χ.one_of_mem_closedBall (by
            rw [Metric.mem_closedBall, dist_zero_right]; exact hy.le)
        simp [hsym_un n x, h1, hd0]
      exact tendsto_const_nhds.congr' (hev.mono fun _ h ↦ h.symm)
  have hlim_lhs := tendsto_proj_norm_sq_of_tendsto_eLpNorm_sub hu.memLp hun_lp hun_tend
  have hlim_rhs : Tendsto (fun n ↦ 2 * ∫ x, TauCeti.PDE.eucHsSq (symGrad (un n) x) ∂γ) atTop
      (𝓝 (2 * ∫ x, TauCeti.PDE.eucHsSq (symGrad u x) ∂γ)) :=
    (tendsto_integral_eucHsSq_of_tendsto_eLpNorm_sub
      hu.memLp_symGrad hsym_un_lp hsym_tend).const_mul 2
  have hmain := le_of_tendsto_of_tendsto' hlim_lhs hlim_rhs fun n ↦
    poincareKorn_differentiable_hasCompactSupport (hun_diff n) (hun_supp n) (hun_lp n)
      (hsym_un_lp n)
  dsimp only at hmain
  simp_rw [hu.integral_eq_zero, sub_zero] at hmain
  rw [integral_norm_sub_antisymProj_sq_eq_iInf hγ2 hu.memLp] at hmain
  exact hmain

end AdmissibleApprox

end Papers.arxiv_2405_01441
