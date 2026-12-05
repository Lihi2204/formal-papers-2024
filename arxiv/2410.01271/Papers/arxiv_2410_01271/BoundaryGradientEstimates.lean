module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: M. Mateljević, N. Mutavdžić, B. Purtić,
   "Green function for $T_\alpha$-Laplacian in higher dimensions", arXiv:2410.01271,
   https://arxiv.org/abs/2410.01271. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Analysis.Quasiconformal.LinearDilatation
public import Mathlib.Analysis.SpecialFunctions.Gamma.Basic
public import Mathlib.Analysis.SpecialFunctions.OrdinaryHypergeometric
public import Papers.arxiv_2410_01271.SphericalIntegrals
public import TauCeti.Analysis.PDE.PoissonIntegral.Ball

import PaperLib.Analysis.MvPolynomial.ZonalHarmonicGeneral
import PaperLib.Analysis.SpecialFunctions.Hypergeometric.Gauss
import PaperLib.Analysis.SpecialFunctions.Hypergeometric.Summation
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.InnerProductSpace.Projection.Reflection
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Papers.arxiv_2410_01271.OperatorsAndGreenIdentity
import TauCeti.Analysis.Calculus.Gradient
import TauCeti.Analysis.Calculus.IteratedFDeriv.Prod
import TauCeti.Analysis.Calculus.ParametricIntegral.Basic
import TauCeti.Analysis.InnerProductSpace.Laplacian.Basic

/-!
# Boundary Gradient and Global Lipschitz Estimates for Euclidean and $T_\alpha$-Poisson Mappings

This module formalizes the boundary tangential derivative bound (`S1`), $K$-quasiregular full
derivative bound (`S2`), $T_\alpha$-Poisson radial derivative bounds for locally Lipschitz (`S3`)
and locally $\beta$-Hölder (`S4`) boundary data ($\alpha > 0$), and global Lipschitz continuity
on $\mathbb{B}^n$ from M. Mateljević, N. Mutavdžić, and B. Purtić, *"Green function for
$T_\alpha$-Laplacian in higher dimensions"* (`arXiv:2410.01271v1`), proved unconditionally under
standard Lean axioms.

## Main declarations

* `Papers.arxiv_2410_01271.ballVecPoissonIntegral`: vector-valued Euclidean Poisson integral
  $P[f](x) = \int_{\mathbb{S}^{n-1}} P(x, t)\,f(t)\,dS(t)$.
* `Papers.arxiv_2410_01271.tAlphaNormConst`, `Papers.arxiv_2410_01271.tAlphaPoissonKernel`,
  `Papers.arxiv_2410_01271.tAlphaPoissonIntegral`,
  `Papers.arxiv_2410_01271.tAlphaVecPoissonIntegral`,
  `Papers.arxiv_2410_01271.tAlphaPoissonIntegral_const_one`: $T_\alpha$-Poisson normalization
  constant $c_{\alpha,n}$, kernel, scalar/vector integrals, and hypergeometric formula for
  $P_\alpha[1](x)$.
* `Papers.arxiv_2410_01271.ballVecPoissonIntegral_tangential_fderiv_le_of_pointLip`,
  `Papers.arxiv_2410_01271.ballVecPoissonIntegral_tangential_fderiv_le`,
  `Papers.arxiv_2410_01271.ballVecPoissonIntegral_quasiregular_fderiv_le`,
  `Papers.arxiv_2410_01271.ballVecPoissonIntegral_quasiconformal_fderiv_le`: Euclidean Poisson
  tangential (`S1`) and $K$-quasiregular (`S2`) derivative estimates.
* `Papers.arxiv_2410_01271.tAlphaVecPoissonIntegral_fderiv_le_of_local_holder`,
  `Papers.arxiv_2410_01271.tAlphaVecPoissonIntegral_fderiv_le_of_local_lipschitz`,
  `Papers.arxiv_2410_01271.tAlphaVecPoissonIntegral_lipschitzOnWith_ball`: $T_\alpha$-Poisson
  radial derivative bounds (`S4`, `S3`) and global Lipschitz continuity on $\mathbb{B}^n$.

## Source correspondence

* `main.tex`, lines 836 and 912–976.
-/

public section

noncomputable section

open InnerProductSpace MeasureTheory ProbabilityTheory Metric Set Filter Module
open TauCeti TauCeti.Probability
open scoped ContDiff ENNReal Gradient Laplacian NNReal RealInnerProductSpace Topology

namespace Papers.arxiv_2410_01271

private abbrev Euc (n : ℕ) := EuclideanSpace ℝ (Fin n)

private lemma norm_innerSL_le' {n : ℕ} (v : Euc n) : ‖innerSL ℝ v‖ ≤ ‖v‖ :=
  ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg v) fun w ↦ by
    simpa [Real.norm_eq_abs] using abs_real_inner_le_norm v w

/-! ### Section 1: Vector-valued Euclidean and $T_\alpha$-Poisson integrals -/

/-- Vector-valued Euclidean Poisson integral
$P[f](x) = \int_{\mathbb{S}^{n-1}} P(x, t)\,f(t)\,dS(t)$. -/
def ballVecPoissonIntegral {n m : ℕ}
    (f : sphere (0 : EuclideanSpace ℝ (Fin n)) 1 → EuclideanSpace ℝ (Fin m))
    (x : EuclideanSpace ℝ (Fin n)) : EuclideanSpace ℝ (Fin m) :=
  ∫ t : sphere (0 : EuclideanSpace ℝ (Fin n)) 1,
    TauCeti.ballPoissonKernel n x (t : EuclideanSpace ℝ (Fin n)) • f t
    ∂(volume : Measure (EuclideanSpace ℝ (Fin n))).toSphere

/-- Definitional equation for `ballVecPoissonIntegral`. -/
theorem ballVecPoissonIntegral_def {n m : ℕ}
    (f : sphere (0 : EuclideanSpace ℝ (Fin n)) 1 → EuclideanSpace ℝ (Fin m))
    (x : EuclideanSpace ℝ (Fin n)) :
    ballVecPoissonIntegral f x =
      ∫ t : sphere (0 : EuclideanSpace ℝ (Fin n)) 1,
        TauCeti.ballPoissonKernel n x (t : EuclideanSpace ℝ (Fin n)) • f t
        ∂(volume : Measure (EuclideanSpace ℝ (Fin n))).toSphere := by rfl

/-- The vector-valued Euclidean Poisson integral reproduces constant maps on $\mathbb{B}^n$. -/
theorem ballVecPoissonIntegral_const {n m : ℕ} (hn : n ≠ 0)
    {x : EuclideanSpace ℝ (Fin n)} (hx : ‖x‖ < 1) (c : EuclideanSpace ℝ (Fin m)) :
    ballVecPoissonIntegral (fun _ ↦ c) x = c := by
  rw [ballVecPoissonIntegral_def, integral_smul_const, TauCeti.integral_ballPoissonKernel hn hx,
    one_smul]

/-- Boundary-normalized constant for the $T_\alpha$-Poisson kernel on $\mathbb{B}^n$:
$c_{\alpha,n} = \Gamma((\alpha + n)/2)\,\Gamma((\alpha + 2)/2) /
(\Gamma(\alpha + 1)\,\Gamma(n/2))$. -/
def tAlphaNormConst (n : ℕ) (α : ℝ) : ℝ :=
  Real.Gamma ((α + (n : ℝ)) / 2) * Real.Gamma ((α + 2) / 2) /
    (Real.Gamma (α + 1) * Real.Gamma ((n : ℝ) / 2))

/-- Definitional equation for `tAlphaNormConst`. -/
theorem tAlphaNormConst_def (n : ℕ) (α : ℝ) :
    tAlphaNormConst n α =
      Real.Gamma ((α + (n : ℝ)) / 2) * Real.Gamma ((α + 2) / 2) /
        (Real.Gamma (α + 1) * Real.Gamma ((n : ℝ) / 2)) := by rfl

/-- Positivity of `tAlphaNormConst n α` for $n \ge 1$ and $\alpha > -1$. -/
theorem tAlphaNormConst_pos {n : ℕ} (hn : 1 ≤ n) {α : ℝ} (hα : -1 < α) :
    0 < tAlphaNormConst n α := by
  have hn' : (1 : ℝ) ≤ (n : ℝ) := Nat.one_le_cast.mpr hn
  rw [tAlphaNormConst_def]
  exact div_pos
    (mul_pos (Real.Gamma_pos_of_pos (by linarith)) (Real.Gamma_pos_of_pos (by linarith)))
    (mul_pos (Real.Gamma_pos_of_pos (by linarith)) (Real.Gamma_pos_of_pos (by linarith)))

/-- At $\alpha = 0$, the $T_\alpha$-Poisson normalization constant equals $1$. -/
@[simp] theorem tAlphaNormConst_zero {n : ℕ} (hn : 1 ≤ n) : tAlphaNormConst n 0 = 1 := by
  have hn' : (1 : ℝ) ≤ (n : ℝ) := Nat.one_le_cast.mpr hn
  rw [tAlphaNormConst_def, zero_add, zero_add, zero_add, show (2 : ℝ) / 2 = 1 by norm_num,
    Real.Gamma_one, mul_one, one_mul]
  exact div_self (Real.Gamma_pos_of_pos (by linarith)).ne'

/-- At the hyperbolic parameter $\alpha = n - 2$ ($n \ge 2$), `tAlphaNormConst` equals $1$. -/
theorem tAlphaNormConst_sub_two {n : ℕ} (hn : 2 ≤ n) : tAlphaNormConst n ((n : ℝ) - 2) = 1 := by
  have hn' : (2 : ℝ) ≤ (n : ℝ) := Nat.ofNat_le_cast.mpr hn
  rw [tAlphaNormConst_def, show ((n : ℝ) - 2 + (n : ℝ)) / 2 = (n : ℝ) - 1 by ring,
    show ((n : ℝ) - 2 + 2) / 2 = (n : ℝ) / 2 by ring, show (n : ℝ) - 2 + 1 = (n : ℝ) - 1 by ring]
  exact div_self (mul_pos (Real.Gamma_pos_of_pos (by linarith))
    (Real.Gamma_pos_of_pos (by linarith))).ne'

/-- Normalized $T_\alpha$-Poisson kernel with respect to `uniformSphereMeasure`:
$P_\alpha(x, y) = c_{\alpha, n} (1 - \|x\|^2)^{1 + \alpha} / \|x - y\|^{n + \alpha}$. -/
def tAlphaPoissonKernel (n : ℕ) (α : ℝ) (x y : EuclideanSpace ℝ (Fin n)) : ℝ :=
  tAlphaNormConst n α * ((1 - ‖x‖ ^ 2) ^ (1 + α) / ‖x - y‖ ^ ((n : ℝ) + α))

/-- Definitional equation for `tAlphaPoissonKernel`. -/
theorem tAlphaPoissonKernel_def (n : ℕ) (α : ℝ) (x y : EuclideanSpace ℝ (Fin n)) :
    tAlphaPoissonKernel n α x y =
      tAlphaNormConst n α * ((1 - ‖x‖ ^ 2) ^ (1 + α) / ‖x - y‖ ^ ((n : ℝ) + α)) := by rfl

/-- Scalar $T_\alpha$-Poisson integral
$P_\alpha[f](x) = \int_{\mathbb{S}^{n-1}} P_\alpha(x, t)\,f(t)\,d\sigma(t)$. -/
def tAlphaPoissonIntegral {n : ℕ} (α : ℝ)
    (f : sphere (0 : EuclideanSpace ℝ (Fin n)) 1 → ℝ)
    (x : EuclideanSpace ℝ (Fin n)) : ℝ :=
  ∫ t : sphere (0 : EuclideanSpace ℝ (Fin n)) 1,
    tAlphaPoissonKernel n α x (t : EuclideanSpace ℝ (Fin n)) * f t
    ∂uniformSphereMeasure (EuclideanSpace ℝ (Fin n))

/-- Definitional equation for `tAlphaPoissonIntegral`. -/
theorem tAlphaPoissonIntegral_def {n : ℕ} (α : ℝ)
    (f : sphere (0 : EuclideanSpace ℝ (Fin n)) 1 → ℝ) (x : EuclideanSpace ℝ (Fin n)) :
    tAlphaPoissonIntegral α f x =
      ∫ t : sphere (0 : EuclideanSpace ℝ (Fin n)) 1,
        tAlphaPoissonKernel n α x (t : EuclideanSpace ℝ (Fin n)) * f t
        ∂uniformSphereMeasure (EuclideanSpace ℝ (Fin n)) := by rfl

/-- Vector-valued $T_\alpha$-Poisson integral
$P_\alpha[f](x) = \int_{\mathbb{S}^{n-1}} P_\alpha(x, t)\,f(t)\,d\sigma(t)$. -/
def tAlphaVecPoissonIntegral {n m : ℕ} (α : ℝ)
    (f : sphere (0 : EuclideanSpace ℝ (Fin n)) 1 → EuclideanSpace ℝ (Fin m))
    (x : EuclideanSpace ℝ (Fin n)) : EuclideanSpace ℝ (Fin m) :=
  ∫ t : sphere (0 : EuclideanSpace ℝ (Fin n)) 1,
    tAlphaPoissonKernel n α x (t : EuclideanSpace ℝ (Fin n)) • f t
    ∂uniformSphereMeasure (EuclideanSpace ℝ (Fin n))

/-- Definitional equation for `tAlphaVecPoissonIntegral`. -/
theorem tAlphaVecPoissonIntegral_def {n m : ℕ} (α : ℝ)
    (f : sphere (0 : EuclideanSpace ℝ (Fin n)) 1 → EuclideanSpace ℝ (Fin m))
    (x : EuclideanSpace ℝ (Fin n)) :
    tAlphaVecPoissonIntegral α f x =
      ∫ t : sphere (0 : EuclideanSpace ℝ (Fin n)) 1,
        tAlphaPoissonKernel n α x (t : EuclideanSpace ℝ (Fin n)) • f t
        ∂uniformSphereMeasure (EuclideanSpace ℝ (Fin n)) := by rfl

private lemma roundSphereVolume_eq_nat_mul_volume_ball {m : ℕ} :
    TauCeti.roundSphereVolume m =
      ((m + 1 : ℕ) : ℝ) * volume.real (ball (0 : Euc (m + 1)) 1) := by
  rw [TauCeti.roundSphereVolume_def]
  have h1 := TauCeti.euclideanHausdorffMeasure_sphere_zero_one (E := Euc (m + 1))
  rw [finrank_euclideanSpace_fin, Nat.add_sub_cancel] at h1
  rw [h1, ENNReal.toReal_mul, ENNReal.toReal_natCast, measureReal_def]

/-- At $\alpha = 0$ ($n \ge 1$), `tAlphaVecPoissonIntegral` coincides with
`ballVecPoissonIntegral`. -/
theorem tAlphaVecPoissonIntegral_zero_eq_ballVecPoissonIntegral {n m : ℕ} (hn : 1 ≤ n)
    (f : sphere (0 : EuclideanSpace ℝ (Fin n)) 1 → EuclideanSpace ℝ (Fin m))
    (x : EuclideanSpace ℝ (Fin n)) :
    tAlphaVecPoissonIntegral 0 f x = ballVecPoissonIntegral f x := by
  cases n with
  | zero => omega
  | succ k =>
    have hpos := TauCeti.roundSphereVolume_pos k
    rw [tAlphaVecPoissonIntegral_def, ballVecPoissonIntegral_def]
    have hmeas : uniformSphereMeasure (Euc (k + 1)) =
        (ENNReal.ofReal (TauCeti.roundSphereVolume k))⁻¹ •
          (volume : Measure (Euc (k + 1))).toSphere := by
      rw [MvPolynomial.toSphere_volume_fin_succ_eq_smul_uniformSphereMeasure k, smul_smul,
        ENNReal.inv_mul_cancel (ENNReal.ofReal_pos.mpr hpos).ne' ENNReal.ofReal_ne_top, one_smul]
    rw [hmeas, integral_smul_measure, ENNReal.toReal_inv, ENNReal.toReal_ofReal hpos.le,
      ← integral_smul]
    refine integral_congr_ae (ae_of_all _ fun t ↦ ?_)
    dsimp only
    rw [smul_smul, tAlphaPoissonKernel_def, tAlphaNormConst_zero (Nat.succ_pos k), one_mul,
      add_zero, add_zero, Real.rpow_one, Real.rpow_natCast, TauCeti.ballPoissonKernel_def,
      ← roundSphereVolume_eq_nat_mul_volume_ball]
    congr 1; field_simp [hpos.ne']

/-! ### Section 2: Parametric differentiation for vector-valued kernel integrals -/

private lemma hasFDerivAt_integral_kernel_smul {E P G β : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup P] [NormedSpace ℝ P]
    [NormedAddCommGroup G] [NormedSpace ℝ G]
    [TopologicalSpace β] [CompactSpace β] [SecondCountableTopology β]
    [MeasurableSpace β] [OpensMeasurableSpace β]
    {μ : Measure β} {ι : β → P} {f : β → G} {W : Set (E × P)} {K : E × P → ℝ}
    (hf : Integrable f μ) (hι : Continuous ι) (hW : IsOpen W) (hK : ContDiffOn ℝ 1 K W)
    {x₀ : E} (hx₀ : ∀ y, (x₀, ι y) ∈ W) :
    HasFDerivAt (fun x ↦ ∫ y, K (x, ι y) • f y ∂μ)
      (∫ y, (fderiv ℝ (fun z ↦ K (z, ι y)) x₀).smulRight (f y) ∂μ) x₀ ∧
    Integrable (fun y ↦ (fderiv ℝ (fun z ↦ K (z, ι y)) x₀).smulRight (f y)) μ := by
  set D : E × P → E →L[ℝ] ℝ := fun p ↦ fderiv ℝ (fun z ↦ K (z, p.2)) p.1
  have hD : ContinuousOn D W := by
    let inl : E →L[ℝ] E × P := ContinuousLinearMap.inl ℝ E P
    have hD_eq : ∀ p ∈ W, D p = (fderiv ℝ K p).comp inl := fun p hp ↦ by
      have hKp : DifferentiableAt ℝ K p :=
        (hK.contDiffAt (hW.mem_nhds hp)).differentiableAt one_ne_zero
      have harg : HasFDerivAt (fun z : E ↦ (z, p.2)) inl p.1 :=
        ((hasFDerivAt_id p.1).prodMk (hasFDerivAt_const p.2 p.1)).congr_fderiv
          (by ext <;> simp [inl])
      exact (hKp.hasFDerivAt.comp p.1 harg).fderiv
    exact ((hK.continuousOn_fderiv_of_isOpen hW le_rfl).clm_comp continuousOn_const).congr hD_eq
  have hdiff : ∀ p ∈ W, HasFDerivAt (fun z ↦ K (z, p.2)) (D p) p.1 := fun p hp ↦
    (((hK.contDiffAt (hW.mem_nhds hp)).differentiableAt one_ne_zero).comp p.1
      (differentiableAt_id.prodMk (differentiableAt_const p.2))).hasFDerivAt
  have hmem : ∀ y ∈ Set.range ι, (x₀, y) ∈ W := Set.forall_mem_range.mpr hx₀
  obtain ⟨C, hC⟩ := (isCompact_range hι).exists_eventually_norm_le hW
    (fun y hy ↦ hD.continuousAt (hW.mem_nhds (hmem y hy))) hmem
  simp only [Set.forall_mem_range] at hC
  have hint_K : ∀ {x : E}, (∀ y, (x, ι y) ∈ W) → Integrable (fun y ↦ K (x, ι y) • f y) μ := by
    intro x hx
    have hφ : Continuous (fun y ↦ K (x, ι y)) :=
      hK.continuousOn.comp_continuous (continuous_const.prodMk hι) hx
    obtain ⟨B, hB⟩ := isCompact_univ.exists_bound_of_continuousOn hφ.continuousOn
    refine (hf.norm.mul_const B).mono' (hφ.aestronglyMeasurable.smul hf.aestronglyMeasurable)
      (ae_of_all _ fun y ↦ ?_)
    rw [norm_smul, mul_comm]
    exact mul_le_mul_of_nonneg_left (hB y (mem_univ y)) (norm_nonneg (f y))
  have hint_D : Integrable (fun y ↦ (D (x₀, ι y)).smulRight (f y)) μ := by
    have hφ : Continuous (fun y ↦ D (x₀, ι y)) :=
      hD.comp_continuous (continuous_const.prodMk hι) hx₀
    obtain ⟨B, hB⟩ := isCompact_univ.exists_bound_of_continuousOn hφ.continuousOn
    have hsm : AEStronglyMeasurable (fun y ↦ (D (x₀, ι y)).smulRight (f y)) μ :=
      Continuous.comp_aestronglyMeasurable
        (ContinuousLinearMap.smulRightL ℝ E G).isBoundedBilinearMap.continuous
        (hφ.aestronglyMeasurable.prodMk hf.aestronglyMeasurable)
    refine (hf.norm.mul_const B).mono' hsm (ae_of_all _ fun y ↦ ?_)
    rw [ContinuousLinearMap.norm_smulRight_apply, mul_comm]
    exact mul_le_mul_of_nonneg_left (hB y (mem_univ y)) (norm_nonneg (f y))
  refine ⟨hasFDerivAt_integral_of_dominated_of_fderiv_le
    (F' := fun x y ↦ (D (x, ι y)).smulRight (f y)) (bound := fun y ↦ C * ‖f y‖) hC ?_
    (hint_K hx₀) hint_D.aestronglyMeasurable ?_ (hf.norm.const_mul C) ?_, hint_D⟩
  · filter_upwards [hC] with x hx using (hint_K fun y ↦ (hx y).1).aestronglyMeasurable
  · refine ae_of_all _ fun y x hx ↦ ?_
    rw [ContinuousLinearMap.norm_smulRight_apply]
    exact mul_le_mul_of_nonneg_right (hx y).2 (norm_nonneg _)
  · exact ae_of_all _ fun y x hx ↦ (hdiff (x, ι y) (hx y).1).smul_const (f y)

/-! ### Section 3: Euclidean Poisson tangential and quasiregular bounds (`S1`, `S2`) -/

private lemma fderiv_ballPoissonKernel_tangential {n : ℕ} (hn : 1 ≤ n)
    (x₀ t : sphere (0 : Euc n) 1) {r : ℝ} (hr : r ∈ Ico (0 : ℝ) 1)
    {T : Euc n} (hT_orth : ⟪(x₀ : Euc n), T⟫_ℝ = 0) :
    fderiv ℝ (fun z ↦ TauCeti.ballPoissonKernel n z (t : Euc n)) (r • (x₀ : Euc n)) T =
      -((n : ℝ) * (1 - r ^ 2) /
          (((n : ℝ) * volume.real (ball (0 : Euc n) 1)) *
            ‖r • (x₀ : Euc n) - (t : Euc n)‖ ^ (n + 2))) *
        ⟪(x₀ : Euc n) - (t : Euc n), T⟫_ℝ := by
  set x : Euc n := r • (x₀ : Euc n)
  have hx_norm : ‖x‖ = r := by
    rw [norm_smul, norm_eq_of_mem_sphere x₀, mul_one, Real.norm_of_nonneg hr.1]
  have hxt_pos : 0 < ‖x - (t : Euc n)‖ := norm_pos_iff.mpr (sub_ne_zero.mpr fun heq ↦ by
    have : r = 1 := by rw [← hx_norm, heq, norm_eq_of_mem_sphere t]
    linarith [hr.2])
  set ω₀ := (n : ℝ) * volume.real (ball (0 : Euc n) 1)
  have hfun : (fun z : Euc n ↦ TauCeti.ballPoissonKernel n z (t : Euc n)) =
      fun z : Euc n ↦ ω₀⁻¹ * ((1 - ‖z‖ ^ 2) * (‖z - (t : Euc n)‖ ^ 2) ^ (-(n : ℝ) / 2)) := by
    ext z; rw [TauCeti.ballPoissonKernel_def]
    rcases eq_or_ne z (t : Euc n) with rfl | hne
    · have hn0 : n ≠ 0 := by omega
      have hneg : (-(n : ℝ) / 2) ≠ 0 := by
        have : (0 : ℝ) < n := Nat.cast_pos.mpr hn; linarith
      simp [zero_pow hn0, Real.zero_rpow hneg]
    · have hzp : 0 < ‖z - (t : Euc n)‖ := norm_pos_iff.mpr (sub_ne_zero.mpr hne)
      rw [show ‖z - (t : Euc n)‖ ^ 2 = ‖z - (t : Euc n)‖ ^ (2 : ℝ) by norm_num,
        ← Real.rpow_mul hzp.le, show (2 : ℝ) * (-(n : ℝ) / 2) = -(n : ℝ) by ring,
        Real.rpow_neg hzp.le, Real.rpow_natCast]; ring
  have hd1 : HasFDerivAt (fun z : Euc n ↦ 1 - ‖z‖ ^ 2) ((-2 : ℝ) • innerSL ℝ x) x := by
    refine ((hasFDerivAt_const (1 : ℝ) x).sub
      (hasStrictFDerivAt_norm_sq x).hasFDerivAt).congr_fderiv ?_
    ext v; simp
  have hd2_sq : HasFDerivAt (fun z : Euc n ↦ ‖z - (t : Euc n)‖ ^ 2)
      ((2 : ℝ) • innerSL ℝ (x - (t : Euc n))) x := by
    refine (TauCeti.hasGradientAt_norm_sq_sub (t : Euc n) x).hasFDerivAt.congr_fderiv ?_
    ext v; simp [toDual_apply_apply]
  have hd2 : HasFDerivAt (fun z : Euc n ↦ (‖z - (t : Euc n)‖ ^ 2) ^ (-(n : ℝ) / 2))
      ((-(n : ℝ) * (‖x - (t : Euc n)‖ ^ 2) ^ (-(n : ℝ) / 2 - 1)) •
        innerSL ℝ (x - (t : Euc n))) x := by
    refine ((Real.hasDerivAt_rpow_const (Or.inl (sq_pos_of_pos hxt_pos).ne')).comp_hasFDerivAt
      x hd2_sq).congr_fderiv ?_
    ext v; simp; ring
  have hprod : HasFDerivAt (fun z : Euc n ↦
      ω₀⁻¹ * ((1 - ‖z‖ ^ 2) * (‖z - (t : Euc n)‖ ^ 2) ^ (-(n : ℝ) / 2))) _ x :=
    (hd1.mul hd2).const_mul ω₀⁻¹
  rw [hfun, hprod.fderiv]
  simp only [smul_apply, add_apply, innerSL_apply_apply, smul_eq_mul]
  have hxT : ⟪x, T⟫_ℝ = 0 := by dsimp [x]; rw [real_inner_smul_left, hT_orth, mul_zero]
  have hxtT : ⟪x - (t : Euc n), T⟫_ℝ = ⟪(x₀ : Euc n) - (t : Euc n), T⟫_ℝ := by
    rw [inner_sub_left, inner_sub_left, hxT, hT_orth]
  have hpow : (‖x - (t : Euc n)‖ ^ 2) ^ (-(n : ℝ) / 2 - 1) = (‖x - (t : Euc n)‖ ^ (n + 2))⁻¹ := by
    rw [show ‖x - (t : Euc n)‖ ^ 2 = ‖x - (t : Euc n)‖ ^ (2 : ℝ) by norm_num,
      ← Real.rpow_mul hxt_pos.le,
      show (2 : ℝ) * (-(n : ℝ) / 2 - 1) = -((n + 2 : ℕ) : ℝ) by push_cast; ring,
      Real.rpow_neg hxt_pos.le, Real.rpow_natCast]
  rw [hxT, hx_norm, hxtT, hpow]; ring

/-- **Tangential derivative bound (`S1`, pointwise Lipschitz form)**: for $n \ge 2$, there is
$C = C(n) > 0$ such that for every integrable $f : \mathbb{S}^{n-1} \to \mathbb{R}^m$ with
$\|f(t) - f(x_0)\| \le L_0 \|t - x_0\|$, every $r \in [0, 1)$, and every unit $T \perp x_0$,
$\|D(P[f])(r x_0)\,T\| \le C L_0$. -/
theorem ballVecPoissonIntegral_tangential_fderiv_le_of_pointLip {n m : ℕ} (hn : 2 ≤ n) :
    ∃ C > 0, ∀ (f : sphere (0 : EuclideanSpace ℝ (Fin n)) 1 → EuclideanSpace ℝ (Fin m))
      (x₀ : sphere (0 : EuclideanSpace ℝ (Fin n)) 1) {L₀ : ℝ},
      Integrable f (volume : Measure (EuclideanSpace ℝ (Fin n))).toSphere →
      (∀ t : sphere (0 : EuclideanSpace ℝ (Fin n)) 1,
        ‖f t - f x₀‖ ≤ L₀ * ‖(t : EuclideanSpace ℝ (Fin n)) - (x₀ : EuclideanSpace ℝ (Fin n))‖) →
      ∀ r ∈ Ico (0 : ℝ) 1, ∀ T : EuclideanSpace ℝ (Fin n),
        ‖T‖ = 1 → ⟪(x₀ : EuclideanSpace ℝ (Fin n)), T⟫_ℝ = 0 →
        ‖fderiv ℝ (ballVecPoissonIntegral f) (r • (x₀ : EuclideanSpace ℝ (Fin n))) T‖ ≤
          C * L₀ := by
  obtain ⟨C₀, hC₀, hshift⟩ := shiftedSpherePowerIntegral_radial_le_general (n := n) hn
    (α := 2) (β := 2) (by norm_num) (by norm_num)
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (by omega)
  refine ⟨2 * (n : ℝ) * C₀, by positivity, fun f x₀ L₀ hf_int hf_lip r hr T hT_norm hT_orth ↦ ?_⟩
  cases n with
  | zero => omega
  | succ k =>
    have hω_pos : 0 < TauCeti.roundSphereVolume k := TauCeti.roundSphereVolume_pos k
    have hfin : IsFiniteMeasure (volume : Measure (Euc (k + 1))).toSphere :=
      ⟨by rw [MvPolynomial.toSphere_volume_fin_succ_univ]; exact ENNReal.ofReal_lt_top⟩
    let g : sphere (0 : Euc (k + 1)) 1 → Euc m := fun t ↦ f t - f x₀
    have hg_int : Integrable g (volume : Measure (Euc (k + 1))).toSphere :=
      hf_int.sub (integrable_const (f x₀))
    have hdecomp : ∀ x ∈ ball (0 : Euc (k + 1)) 1,
        ballVecPoissonIntegral f x = ballVecPoissonIntegral g x + f x₀ := fun x hx ↦ by
      have hK_cont := TauCeti.continuous_ballPoissonKernel_on_sphere x
      obtain ⟨B, hB⟩ := isCompact_univ.exists_bound_of_continuousOn hK_cont.continuousOn
      have hint_Kf : Integrable (fun t : sphere (0 : Euc (k + 1)) 1 ↦
          TauCeti.ballPoissonKernel (k + 1) x (t : Euc (k + 1)) • f t)
          (volume : Measure (Euc (k + 1))).toSphere :=
        (hf_int.norm.mul_const B).mono'
          (hK_cont.aestronglyMeasurable.smul hf_int.aestronglyMeasurable)
          (ae_of_all _ fun t ↦ by
            rw [norm_smul, mul_comm]
            exact mul_le_mul_of_nonneg_left (hB t (mem_univ t)) (norm_nonneg (f t)))
      have hint_Kc : Integrable (fun t : sphere (0 : Euc (k + 1)) 1 ↦
          TauCeti.ballPoissonKernel (k + 1) x (t : Euc (k + 1)) • f x₀)
          (volume : Measure (Euc (k + 1))).toSphere :=
        (integrableOn_univ.mp (TauCeti.integrableOn_ballPoissonKernel x univ)).smul_const (f x₀)
      have hint_Kg : Integrable (fun t : sphere (0 : Euc (k + 1)) 1 ↦
          TauCeti.ballPoissonKernel (k + 1) x (t : Euc (k + 1)) • g t)
          (volume : Measure (Euc (k + 1))).toSphere :=
        (hint_Kf.sub hint_Kc).congr (ae_of_all _ fun t ↦ by simp [g, smul_sub])
      rw [ballVecPoissonIntegral_def, ballVecPoissonIntegral_def,
        ← ballVecPoissonIntegral_const (Nat.succ_ne_zero k) (mem_ball_zero_iff.mp hx) (f x₀),
        ballVecPoissonIntegral_def]
      change ∫ t : sphere (0 : Euc (k + 1)) 1,
          TauCeti.ballPoissonKernel (k + 1) x (t : Euc (k + 1)) • f t
          ∂(volume : Measure (Euc (k + 1))).toSphere =
        (∫ t : sphere (0 : Euc (k + 1)) 1,
          TauCeti.ballPoissonKernel (k + 1) x (t : Euc (k + 1)) • g t
          ∂(volume : Measure (Euc (k + 1))).toSphere) +
        ∫ t : sphere (0 : Euc (k + 1)) 1,
          TauCeti.ballPoissonKernel (k + 1) x (t : Euc (k + 1)) • f x₀
          ∂(volume : Measure (Euc (k + 1))).toSphere
      rw [← integral_add hint_Kg hint_Kc]
      exact integral_congr_ae (ae_of_all _ fun t ↦ by simp [g, smul_sub])
    set x : Euc (k + 1) := r • (x₀ : Euc (k + 1))
    have hx_ball : x ∈ ball (0 : Euc (k + 1)) 1 := by
      rw [mem_ball_zero_iff, norm_smul, norm_eq_of_mem_sphere x₀, mul_one,
        Real.norm_of_nonneg hr.1]; exact hr.2
    have hfd_eq :
        fderiv ℝ (ballVecPoissonIntegral f) x = fderiv ℝ (ballVecPoissonIntegral g) x := by
      have hnhd : ballVecPoissonIntegral f =ᶠ[𝓝 x] fun z ↦ ballVecPoissonIntegral g z + f x₀ := by
        filter_upwards [isOpen_ball.mem_nhds hx_ball] with z hz using hdecomp z hz
      rw [hnhd.fderiv_eq, fderiv_add_const]
    have hxW : ∀ t : sphere (0 : Euc (k + 1)) 1, x ≠ (t : Euc (k + 1)) := fun t heq ↦ by
      have := congrArg norm heq
      rw [norm_smul, norm_eq_of_mem_sphere x₀, norm_eq_of_mem_sphere t, mul_one,
        Real.norm_of_nonneg hr.1] at this
      linarith [hr.2]
    obtain ⟨hfd_g, hint_D⟩ := hasFDerivAt_integral_kernel_smul hg_int continuous_subtype_val
      (isOpen_ne_fun continuous_fst continuous_snd)
      TauCeti.contDiffOn_ballPoissonKernel hxW
    have hval : fderiv ℝ (ballVecPoissonIntegral f) x T =
        ∫ t : sphere (0 : Euc (k + 1)) 1,
          (fderiv ℝ (fun z ↦ TauCeti.ballPoissonKernel (k + 1) z (t : Euc (k + 1))) x T) • g t
          ∂(volume : Measure (Euc (k + 1))).toSphere := by
      rw [hfd_eq, show ballVecPoissonIntegral g = fun z ↦
          ∫ t, TauCeti.ballPoissonKernel (k + 1) z (t : Euc (k + 1)) • g t
            ∂(volume : Measure (Euc (k + 1))).toSphere from rfl,
        hfd_g.fderiv, ContinuousLinearMap.integral_apply hint_D]
      exact integral_congr_ae (ae_of_all _ fun t ↦ by
        simp only [ContinuousLinearMap.smulRight_apply]; rfl)
    have h1r : 0 < 1 - r := sub_pos.mpr hr.2
    have hL₀_nn : 0 ≤ L₀ := by
      let t₀ : sphere (0 : Euc (k + 1)) 1 := ⟨-(x₀ : Euc (k + 1)), by
        rw [mem_sphere_zero_iff_norm, norm_neg, norm_eq_of_mem_sphere x₀]⟩
      have hlip0 := hf_lip t₀
      have hdist : 0 < ‖(t₀ : Euc (k + 1)) - (x₀ : Euc (k + 1))‖ := by
        dsimp [t₀]
        rw [show -(x₀ : Euc (k + 1)) - (x₀ : Euc (k + 1)) = (-2 : ℝ) • (x₀ : Euc (k + 1)) by module,
          norm_smul, norm_eq_of_mem_sphere x₀]; norm_num
      nlinarith [norm_nonneg (f t₀ - f x₀)]
    have hpt : ∀ t : sphere (0 : Euc (k + 1)) 1,
        ‖(fderiv ℝ (fun z ↦ TauCeti.ballPoissonKernel (k + 1) z (t : Euc (k + 1))) x T) • g t‖ ≤
          (((k + 1 : ℕ) : ℝ) * (1 - r ^ 2) * L₀ / TauCeti.roundSphereVolume k) *
            (‖(x₀ : Euc (k + 1)) - (t : Euc (k + 1))‖ ^ (2 : ℝ) /
              ‖x - (t : Euc (k + 1))‖ ^ (((k + 1 : ℕ) : ℝ) + 2)) := fun t ↦ by
      rw [norm_smul, Real.norm_eq_abs,
        fderiv_ballPoissonKernel_tangential (Nat.succ_pos k) x₀ t hr hT_orth,
        ← roundSphereVolume_eq_nat_mul_volume_ball]
      have hxt_pos : 0 < ‖x - (t : Euc (k + 1))‖ := norm_pos_iff.mpr (sub_ne_zero.mpr (hxW t))
      have hcoef_nn : 0 ≤ ((k + 1 : ℕ) : ℝ) * (1 - r ^ 2) /
          (TauCeti.roundSphereVolume k * ‖x - (t : Euc (k + 1))‖ ^ (k + 1 + 2)) := by
        have : 0 ≤ 1 - r ^ 2 := by nlinarith [hr.1, hr.2]
        positivity
      have hcs : |⟪(x₀ : Euc (k + 1)) - (t : Euc (k + 1)), T⟫_ℝ| ≤
          ‖(x₀ : Euc (k + 1)) - (t : Euc (k + 1))‖ := by
        simpa [hT_norm] using abs_real_inner_le_norm ((x₀ : Euc (k + 1)) - (t : Euc (k + 1))) T
      have hlip_t : ‖g t‖ ≤ L₀ * ‖(x₀ : Euc (k + 1)) - (t : Euc (k + 1))‖ := by
        simpa only [g, norm_sub_rev] using hf_lip t
      rw [abs_mul, abs_neg, abs_of_nonneg hcoef_nn]
      calc ((k + 1 : ℕ) : ℝ) * (1 - r ^ 2) /
              (TauCeti.roundSphereVolume k * ‖x - (t : Euc (k + 1))‖ ^ (k + 1 + 2)) *
              |⟪(x₀ : Euc (k + 1)) - (t : Euc (k + 1)), T⟫_ℝ| * ‖g t‖
          ≤ ((k + 1 : ℕ) : ℝ) * (1 - r ^ 2) /
              (TauCeti.roundSphereVolume k * ‖x - (t : Euc (k + 1))‖ ^ (k + 1 + 2)) *
              ‖(x₀ : Euc (k + 1)) - (t : Euc (k + 1))‖ *
              (L₀ * ‖(x₀ : Euc (k + 1)) - (t : Euc (k + 1))‖) := by gcongr
        _ = (((k + 1 : ℕ) : ℝ) * (1 - r ^ 2) * L₀ / TauCeti.roundSphereVolume k) *
              (‖(x₀ : Euc (k + 1)) - (t : Euc (k + 1))‖ ^ (2 : ℝ) /
                ‖x - (t : Euc (k + 1))‖ ^ (((k + 1 : ℕ) : ℝ) + 2)) := by
            rw [show ‖(x₀ : Euc (k + 1)) - (t : Euc (k + 1))‖ ^ (2 : ℝ) =
                ‖(x₀ : Euc (k + 1)) - (t : Euc (k + 1))‖ ^ 2 by norm_num,
              show ‖x - (t : Euc (k + 1))‖ ^ (((k + 1 : ℕ) : ℝ) + 2) =
                ‖x - (t : Euc (k + 1))‖ ^ (k + 1 + 2) by
                  rw [← Real.rpow_natCast]; congr 1; push_cast; ring]
            ring
    have hcont_rhs : Continuous (fun t : sphere (0 : Euc (k + 1)) 1 ↦
        ‖(x₀ : Euc (k + 1)) - (t : Euc (k + 1))‖ ^ (2 : ℝ) /
          ‖x - (t : Euc (k + 1))‖ ^ (((k + 1 : ℕ) : ℝ) + 2)) :=
      Continuous.div
        ((continuous_const.sub continuous_subtype_val).norm.rpow_const fun _ ↦ Or.inr (by norm_num))
        ((continuous_const.sub continuous_subtype_val).norm.rpow_const fun t ↦
          Or.inl (norm_pos_iff.mpr (sub_ne_zero.mpr (hxW t))).ne')
        fun t ↦ (Real.rpow_pos_of_pos (norm_pos_iff.mpr (sub_ne_zero.mpr (hxW t))) _).ne'
    have hint_rhs : Integrable (fun t : sphere (0 : Euc (k + 1)) 1 ↦
        ‖(x₀ : Euc (k + 1)) - (t : Euc (k + 1))‖ ^ (2 : ℝ) /
          ‖x - (t : Euc (k + 1))‖ ^ (((k + 1 : ℕ) : ℝ) + 2))
        (volume : Measure (Euc (k + 1))).toSphere :=
      integrableOn_univ.mp (hcont_rhs.continuousOn.integrableOn_compact isCompact_univ)
    have hint_lhs : Integrable (fun t : sphere (0 : Euc (k + 1)) 1 ↦
        ‖(fderiv ℝ (fun z ↦ TauCeti.ballPoissonKernel (k + 1) z (t : Euc (k + 1))) x T) • g t‖)
        (volume : Measure (Euc (k + 1))).toSphere :=
      ((ContinuousLinearMap.apply ℝ (Euc m) T).integrable_comp hint_D).norm.congr
        (ae_of_all _ fun t ↦ by
          simp only [ContinuousLinearMap.apply_apply, ContinuousLinearMap.smulRight_apply]; rfl)
    have hint_to_unif : (TauCeti.roundSphereVolume k)⁻¹ *
        ∫ t : sphere (0 : Euc (k + 1)) 1,
          ‖(x₀ : Euc (k + 1)) - (t : Euc (k + 1))‖ ^ (2 : ℝ) /
            ‖x - (t : Euc (k + 1))‖ ^ (((k + 1 : ℕ) : ℝ) + 2)
          ∂(volume : Measure (Euc (k + 1))).toSphere = shiftedSpherePowerIntegral 2 2 x₀ x := by
      rw [shiftedSpherePowerIntegral_def,
        MvPolynomial.toSphere_volume_fin_succ_eq_smul_uniformSphereMeasure k,
        integral_smul_measure, ENNReal.toReal_ofReal hω_pos.le, smul_eq_mul,
        inv_mul_cancel_left₀ hω_pos.ne']
    have hJ := hshift x₀ r hr
    rw [show (1 : ℝ) + 2 - 2 = 1 by norm_num, Real.rpow_one] at hJ
    have h1r2_nn : 0 ≤ 1 - r ^ 2 := by nlinarith [hr.1, hr.2]
    calc ‖fderiv ℝ (ballVecPoissonIntegral f) x T‖
        ≤ ∫ t, ‖(fderiv ℝ (fun z ↦ TauCeti.ballPoissonKernel (k + 1) z (t : Euc (k + 1))) x T) •
              g t‖ ∂(volume : Measure (Euc (k + 1))).toSphere := by
          rw [hval]; exact norm_integral_le_integral_norm _
      _ ≤ ∫ t, (((k + 1 : ℕ) : ℝ) * (1 - r ^ 2) * L₀ / TauCeti.roundSphereVolume k) *
              (‖(x₀ : Euc (k + 1)) - (t : Euc (k + 1))‖ ^ (2 : ℝ) /
                ‖x - (t : Euc (k + 1))‖ ^ (((k + 1 : ℕ) : ℝ) + 2))
            ∂(volume : Measure (Euc (k + 1))).toSphere :=
          integral_mono hint_lhs (hint_rhs.const_mul _) hpt
      _ = ((k + 1 : ℕ) : ℝ) * (1 - r ^ 2) * L₀ * shiftedSpherePowerIntegral 2 2 x₀ x := by
          rw [integral_const_mul, ← hint_to_unif]; ring
      _ ≤ ((k + 1 : ℕ) : ℝ) * (1 - r ^ 2) * L₀ * (C₀ / (1 - r)) :=
          mul_le_mul_of_nonneg_left hJ (by positivity)
      _ = (1 + r) * (((k + 1 : ℕ) : ℝ) * C₀ * L₀) := by
          rw [show 1 - r ^ 2 = (1 + r) * (1 - r) by ring]; field_simp [h1r.ne']
      _ ≤ 2 * (((k + 1 : ℕ) : ℝ) * C₀ * L₀) :=
          mul_le_mul_of_nonneg_right (by linarith [hr.2]) (by positivity)
      _ = 2 * ((k + 1 : ℕ) : ℝ) * C₀ * L₀ := by ring

private lemma holder_global_of_local_and_bdd {n m : ℕ} {β B L δ : ℝ}
    (hβ : 0 < β) (hB : 0 ≤ B) (hδ : 0 < δ)
    {f : sphere (0 : Euc n) 1 → Euc m} (hf_bdd : ∀ t, ‖f t‖ ≤ B) (x₀ : sphere (0 : Euc n) 1)
    (hf_loc : ∀ t : sphere (0 : Euc n) 1,
      ‖(t : Euc n) - (x₀ : Euc n)‖ < δ → ‖f t - f x₀‖ ≤ L * ‖(t : Euc n) - (x₀ : Euc n)‖ ^ β) :
    ∀ t : sphere (0 : Euc n) 1,
      ‖f t - f x₀‖ ≤ max L (2 * B / δ ^ β) * ‖(t : Euc n) - (x₀ : Euc n)‖ ^ β := by
  intro t
  rcases lt_or_ge ‖(t : Euc n) - (x₀ : Euc n)‖ δ with hlt | hge
  · exact (hf_loc t hlt).trans (mul_le_mul_of_nonneg_right (le_max_left _ _)
      (Real.rpow_nonneg (norm_nonneg _) _))
  · have hδβ : 0 < δ ^ β := Real.rpow_pos_of_pos hδ _
    calc ‖f t - f x₀‖ ≤ ‖f t‖ + ‖f x₀‖ := norm_sub_le _ _
      _ ≤ 2 * B := by linarith [hf_bdd t, hf_bdd x₀]
      _ = (2 * B / δ ^ β) * δ ^ β := by field_simp [hδβ.ne']
      _ ≤ (2 * B / δ ^ β) * ‖(t : Euc n) - (x₀ : Euc n)‖ ^ β :=
          mul_le_mul_of_nonneg_left (Real.rpow_le_rpow hδ.le hge hβ.le) (by positivity)
      _ ≤ max L (2 * B / δ ^ β) * ‖(t : Euc n) - (x₀ : Euc n)‖ ^ β :=
          mul_le_mul_of_nonneg_right (le_max_right _ _) (Real.rpow_nonneg (norm_nonneg _) _)

/-- **Euclidean Poisson tangential derivative bound (`S1`, local Lipschitz + $L^\infty$ form)**:
for $n \ge 2$ and bounds $B, L \ge 0$, $\delta > 0$, there exists $M > 0$ depending only on
$(n, B, L, \delta)$ such that for every $f \in L^\infty(\mathbb{S}^{n-1}, \mathbb{R}^m)$ with
$\|f\|_\infty \le B$ that is locally $L$-Lipschitz on the $\delta$-ball around
$x_0 \in \mathbb{S}^{n-1}$, $\|D(P[f])(r x_0)\,T\| \le M$ for all $r \in [0, 1)$ and unit
tangent vectors $T \perp x_0$. -/
theorem ballVecPoissonIntegral_tangential_fderiv_le {n m : ℕ} (hn : 2 ≤ n)
    {B L δ : ℝ} (hB : 0 ≤ B) (hL : 0 ≤ L) (hδ : 0 < δ) :
    ∃ M > 0, ∀ (f : sphere (0 : EuclideanSpace ℝ (Fin n)) 1 → EuclideanSpace ℝ (Fin m))
      (x₀ : sphere (0 : EuclideanSpace ℝ (Fin n)) 1),
      AEStronglyMeasurable f (volume : Measure (EuclideanSpace ℝ (Fin n))).toSphere →
      (∀ t : sphere (0 : EuclideanSpace ℝ (Fin n)) 1, ‖f t‖ ≤ B) →
      (∀ t : sphere (0 : EuclideanSpace ℝ (Fin n)) 1,
        ‖(t : EuclideanSpace ℝ (Fin n)) - (x₀ : EuclideanSpace ℝ (Fin n))‖ < δ →
          ‖f t - f x₀‖ ≤ L * ‖(t : EuclideanSpace ℝ (Fin n)) - (x₀ : EuclideanSpace ℝ (Fin n))‖) →
      ∀ r ∈ Ico (0 : ℝ) 1, ∀ T : EuclideanSpace ℝ (Fin n),
        ‖T‖ = 1 → ⟪(x₀ : EuclideanSpace ℝ (Fin n)), T⟫_ℝ = 0 →
          ‖fderiv ℝ (ballVecPoissonIntegral f) (r • (x₀ : EuclideanSpace ℝ (Fin n))) T‖ ≤
            M := by
  cases n with
  | zero => omega
  | succ k =>
    have hfin : IsFiniteMeasure (volume : Measure (Euc (k + 1))).toSphere :=
      ⟨by rw [MvPolynomial.toSphere_volume_fin_succ_univ]; exact ENNReal.ofReal_lt_top⟩
    obtain ⟨C, hC, hpt⟩ := ballVecPoissonIntegral_tangential_fderiv_le_of_pointLip (m := m) hn
    let L₀ := max L (2 * B / δ)
    have hL₀_nn : 0 ≤ L₀ := hL.trans (le_max_left _ _)
    refine ⟨C * L₀ + 1, by positivity, fun f x₀ hf_meas hf_bdd hf_lip r hr T hT hTo ↦ ?_⟩
    have hf_int : Integrable f (volume : Measure (Euc (k + 1))).toSphere :=
      Integrable.of_bound hf_meas B (ae_of_all _ hf_bdd)
    have hgl : ∀ t : sphere (0 : Euc (k + 1)) 1,
        ‖f t - f x₀‖ ≤ L₀ * ‖(t : Euc (k + 1)) - (x₀ : Euc (k + 1))‖ := fun t ↦ by
      simpa only [Real.rpow_one] using holder_global_of_local_and_bdd zero_lt_one hB hδ hf_bdd x₀
        (fun s hs ↦ by simpa only [Real.rpow_one] using hf_lip s hs) t
    exact (hpt f x₀ hf_int hgl r hr T hT hTo).trans (by linarith)

private lemma exists_unit_orthogonal {n : ℕ} (hn : 2 ≤ n) (x₀ : sphere (0 : Euc n) 1) :
    ∃ T : Euc n, ‖T‖ = 1 ∧ ⟪(x₀ : Euc n), T⟫_ℝ = 0 := by
  let i : Fin n := ⟨0, by omega⟩
  let j : Fin n := ⟨1, by omega⟩
  have hij : i ≠ j := by simp [i, j, Fin.ext_iff]
  have hsingle_norm : ∀ k : Fin n, ‖EuclideanSpace.single k (1 : ℝ)‖ = 1 := fun k ↦ by
    have hsq : ‖EuclideanSpace.single k (1 : ℝ)‖ ^ 2 = 1 := by rw [EuclideanSpace.norm_sq_eq]; simp
    nlinarith [norm_nonneg (EuclideanSpace.single k (1 : ℝ))]
  have hsingle_inner : ∀ k : Fin n, ⟪(x₀ : Euc n), EuclideanSpace.single k (1 : ℝ)⟫_ℝ =
      (x₀ : Euc n) k := fun k ↦ by rw [EuclideanSpace.inner_single_right]; simp
  by_cases hi : (x₀ : Euc n) i = 0
  · exact ⟨EuclideanSpace.single i 1, hsingle_norm i, by rw [hsingle_inner, hi]⟩
  · let v : Euc n := (x₀ : Euc n) j • EuclideanSpace.single i 1 -
      (x₀ : Euc n) i • EuclideanSpace.single j 1
    have hv_ne : v ≠ 0 := fun h0 ↦ by
      have hj := congrFun (congrArg WithLp.ofLp h0) j
      exact hi (by simpa [v, EuclideanSpace.single, hij.symm] using hj)
    have hv_pos : 0 < ‖v‖ := norm_pos_iff.mpr hv_ne
    refine ⟨‖v‖⁻¹ • v, by rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hv_pos.le),
        inv_mul_cancel₀ hv_pos.ne'], ?_⟩
    rw [real_inner_smul_right, inner_sub_right, real_inner_smul_right, real_inner_smul_right,
      hsingle_inner, hsingle_inner]
    ring

/-- **Quasiregular full derivative bound (`S1` + `S2`)**: for $n \ge 2$ and bounds
$B, L \ge 0$, $\delta > 0$, there exists $M > 0$ depending only on $(n, B, L, \delta)$ such that
under the hypotheses of `S1`, every tangential derivative satisfies $\|D(P[f])(r x_0)\,T\| \le M$,
and for any $K \ge 0$ such that $\|D(P[f])(r x_0)\| \le K\,\mathrm{minNorm}(D(P[f])(r x_0))$
along $[0, x_0)$, $\|D(P[f])(r x_0)\| \le K M$ for every $r \in [0, 1)$. -/
theorem ballVecPoissonIntegral_quasiregular_fderiv_le {n : ℕ} (hn : 2 ≤ n)
    {B L δ : ℝ} (hB : 0 ≤ B) (hL : 0 ≤ L) (hδ : 0 < δ) :
    ∃ M > 0, ∀ (f : sphere (0 : EuclideanSpace ℝ (Fin n)) 1 → EuclideanSpace ℝ (Fin n))
      (x₀ : sphere (0 : EuclideanSpace ℝ (Fin n)) 1),
      AEStronglyMeasurable f (volume : Measure (EuclideanSpace ℝ (Fin n))).toSphere →
      (∀ t : sphere (0 : EuclideanSpace ℝ (Fin n)) 1, ‖f t‖ ≤ B) →
      (∀ t : sphere (0 : EuclideanSpace ℝ (Fin n)) 1,
        ‖(t : EuclideanSpace ℝ (Fin n)) - (x₀ : EuclideanSpace ℝ (Fin n))‖ < δ →
          ‖f t - f x₀‖ ≤ L * ‖(t : EuclideanSpace ℝ (Fin n)) - (x₀ : EuclideanSpace ℝ (Fin n))‖) →
      (∀ r ∈ Ico (0 : ℝ) 1, ∀ T : EuclideanSpace ℝ (Fin n),
        ‖T‖ = 1 → ⟪(x₀ : EuclideanSpace ℝ (Fin n)), T⟫_ℝ = 0 →
          ‖fderiv ℝ (ballVecPoissonIntegral f) (r • (x₀ : EuclideanSpace ℝ (Fin n))) T‖ ≤ M) ∧
      (∀ {K : ℝ}, 0 ≤ K →
        (∀ r ∈ Ico (0 : ℝ) 1,
          ‖fderiv ℝ (ballVecPoissonIntegral f) (r • (x₀ : EuclideanSpace ℝ (Fin n)))‖ ≤
            K * (fderiv ℝ (ballVecPoissonIntegral f)
              (r • (x₀ : EuclideanSpace ℝ (Fin n)))).minNorm) →
        ∀ r ∈ Ico (0 : ℝ) 1,
          ‖fderiv ℝ (ballVecPoissonIntegral f) (r • (x₀ : EuclideanSpace ℝ (Fin n)))‖ ≤
            K * M) := by
  obtain ⟨M, hM, hS1⟩ := ballVecPoissonIntegral_tangential_fderiv_le (m := n) hn hB hL hδ
  refine ⟨M, hM, fun f x₀ hf_meas hf_bdd hf_lip ↦ ?_⟩
  have hS1' := hS1 f x₀ hf_meas hf_bdd hf_lip
  refine ⟨hS1', fun {K} hK hqr r hr ↦ ?_⟩
  obtain ⟨T, hT_norm, hT_orth⟩ := exists_unit_orthogonal hn x₀
  exact (hqr r hr).trans (mul_le_mul_of_nonneg_left
    ((ContinuousLinearMap.minNorm_le_norm_of_mem_sphere _
      (mem_sphere_zero_iff_norm.mpr hT_norm)).trans (hS1' r hr T hT_norm hT_orth)) hK)

/-- **Bounded-linear-dilatation corollary of `S2`** using
`ContinuousLinearEquiv.linearDilatation`: the constant $M > 0$ depends only on
$(n, B, L, \delta)$ and is independent of $f$, $x_0$, and the dilatation bound $K \ge 0$. -/
theorem ballVecPoissonIntegral_quasiconformal_fderiv_le {n : ℕ} (hn : 2 ≤ n)
    {B L δ : ℝ} (hB : 0 ≤ B) (hL : 0 ≤ L) (hδ : 0 < δ) :
    ∃ M > 0, ∀ (f : sphere (0 : EuclideanSpace ℝ (Fin n)) 1 → EuclideanSpace ℝ (Fin n))
      (x₀ : sphere (0 : EuclideanSpace ℝ (Fin n)) 1),
      AEStronglyMeasurable f (volume : Measure (EuclideanSpace ℝ (Fin n))).toSphere →
      (∀ t : sphere (0 : EuclideanSpace ℝ (Fin n)) 1, ‖f t‖ ≤ B) →
      (∀ t : sphere (0 : EuclideanSpace ℝ (Fin n)) 1,
        ‖(t : EuclideanSpace ℝ (Fin n)) - (x₀ : EuclideanSpace ℝ (Fin n))‖ < δ →
          ‖f t - f x₀‖ ≤ L * ‖(t : EuclideanSpace ℝ (Fin n)) - (x₀ : EuclideanSpace ℝ (Fin n))‖) →
      ∀ {K : ℝ}, 0 ≤ K →
        (∀ r ∈ Ico (0 : ℝ) 1,
          ∃ e : EuclideanSpace ℝ (Fin n) ≃L[ℝ] EuclideanSpace ℝ (Fin n),
            (e : EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin n)) =
              fderiv ℝ (ballVecPoissonIntegral f) (r • (x₀ : EuclideanSpace ℝ (Fin n))) ∧
            e.linearDilatation ≤ K) →
        ∀ r ∈ Ico (0 : ℝ) 1,
          ‖fderiv ℝ (ballVecPoissonIntegral f) (r • (x₀ : EuclideanSpace ℝ (Fin n)))‖ ≤
            K * M := by
  have : Nontrivial (Euc n) :=
    Module.nontrivial_of_finrank_pos (by rw [finrank_euclideanSpace_fin]; omega)
  obtain ⟨M, hM, hQR⟩ := ballVecPoissonIntegral_quasiregular_fderiv_le hn hB hL hδ
  refine ⟨M, hM, fun f x₀ hf_meas hf_bdd hf_lip {K} hK hqc ↦ ?_⟩
  have hqr : ∀ r ∈ Ico (0 : ℝ) 1,
      ‖fderiv ℝ (ballVecPoissonIntegral f) (r • (x₀ : Euc n))‖ ≤
        K * (fderiv ℝ (ballVecPoissonIntegral f) (r • (x₀ : Euc n))).minNorm := by
    intro r hr
    obtain ⟨e, he_eq, he_dil⟩ := hqc r hr
    rw [← he_eq]
    have hmin_pos := ContinuousLinearMap.minNorm_coe_continuousLinearEquiv_pos e
    have hsymm_pos : 0 < ‖(e.symm : Euc n →L[ℝ] Euc n)‖ := by
      rw [ContinuousLinearMap.minNorm_coe_continuousLinearEquiv] at hmin_pos
      exact inv_pos.mp hmin_pos
    calc ‖(e : Euc n →L[ℝ] Euc n)‖
        = e.linearDilatation * (e : Euc n →L[ℝ] Euc n).minNorm := by
          rw [e.linearDilatation_def, ContinuousLinearMap.minNorm_coe_continuousLinearEquiv,
            mul_assoc, mul_inv_cancel₀ hsymm_pos.ne', mul_one]
      _ ≤ K * (e : Euc n →L[ℝ] Euc n).minNorm := mul_le_mul_of_nonneg_right he_dil hmin_pos.le
  exact (hQR f x₀ hf_meas hf_bdd hf_lip).2 hK hqr

/-! ### Section 4: $T_\alpha$-harmonicity of $P_\alpha$ and hypergeometric $P_\alpha[1]$ -/

private lemma contDiffOn_rawTAlphaKernel {n : ℕ} (α : ℝ) :
    ContDiffOn ℝ 2
      (fun p : Euc n × Euc n ↦ (1 - ‖p.1‖ ^ 2) ^ (1 + α) / ‖p.1 - p.2‖ ^ ((n : ℝ) + α))
      {p | ‖p.1‖ < 1 ∧ p.1 ≠ p.2} := by
  let W : Set (Euc n × Euc n) := {p | ‖p.1‖ < 1 ∧ p.1 ≠ p.2}
  have hW_open : IsOpen W :=
    (isOpen_lt continuous_fst.norm continuous_const).inter
      (isOpen_ne_fun continuous_fst continuous_snd)
  intro p hp
  have h1 : 0 < 1 - ‖p.1‖ ^ 2 := by nlinarith [hp.1, norm_nonneg p.1]
  have h2 : 0 < ‖p.1 - p.2‖ ^ 2 := sq_pos_of_pos (norm_pos_iff.mpr (sub_ne_zero.mpr hp.2))
  have heq : (fun q : Euc n × Euc n ↦ (1 - ‖q.1‖ ^ 2) ^ (1 + α) / ‖q.1 - q.2‖ ^ ((n : ℝ) + α))
      =ᶠ[𝓝 p] fun q : Euc n × Euc n ↦
        (1 - ‖q.1‖ ^ 2) ^ (1 + α) * (‖q.1 - q.2‖ ^ 2) ^ (-(((n : ℝ) + α) / 2)) := by
    filter_upwards [hW_open.mem_nhds hp] with q hq
    have hqz : 0 < ‖q.1 - q.2‖ := norm_pos_iff.mpr (sub_ne_zero.mpr hq.2)
    rw [show ‖q.1 - q.2‖ ^ 2 = ‖q.1 - q.2‖ ^ (2 : ℝ) by norm_num, ← Real.rpow_mul hqz.le,
      show (2 : ℝ) * (-(((n : ℝ) + α) / 2)) = -((n : ℝ) + α) by ring, Real.rpow_neg hqz.le,
      div_eq_mul_inv]
  have hcd1 : ContDiffAt ℝ 2 (fun q : Euc n × Euc n ↦ (1 - ‖q.1‖ ^ 2) ^ (1 + α)) p :=
    (contDiffAt_const.sub
      ((contDiff_norm_sq ℝ).comp contDiff_fst).contDiffAt).rpow_const_of_ne h1.ne'
  have hcd2 : ContDiffAt ℝ 2
      (fun q : Euc n × Euc n ↦ (‖q.1 - q.2‖ ^ 2) ^ (-(((n : ℝ) + α) / 2))) p :=
    ((contDiff_norm_sq ℝ).comp (contDiff_fst.sub contDiff_snd)).contDiffAt.rpow_const_of_ne h2.ne'
  exact ((hcd1.mul hcd2).congr_of_eventuallyEq heq).contDiffWithinAt

private lemma tAlphaOp_rawKernel_eq_zero {n : ℕ} (α : ℝ)
    {ζ : Euc n} (hζ : ‖ζ‖ = 1) {x : Euc n} (hx : x ∈ ball (0 : Euc n) 1) :
    tAlphaOp α (fun y : Euc n ↦ (1 - ‖y‖ ^ 2) ^ (1 + α) / ‖y - ζ‖ ^ ((n : ℝ) + α)) x = 0 := by
  set q : ℝ := 1 + α
  set p : ℝ := (n : ℝ) + α
  set A : ℝ := 1 - ‖x‖ ^ 2
  set s : ℝ := ‖x - ζ‖ ^ 2
  have hx1 : ‖x‖ < 1 := mem_ball_zero_iff.mp hx
  have hA_pos : 0 < A := by dsimp [A]; nlinarith [norm_nonneg x]
  have hxz_pos : 0 < ‖x - ζ‖ := norm_pos_iff.mpr (sub_ne_zero.mpr fun h ↦ by subst h; linarith [hζ])
  have hs_pos : 0 < s := sq_pos_of_pos hxz_pos
  let F₁ : ℝ → ℝ := fun t ↦ (1 - t) ^ q
  let F₂ : ℝ → ℝ := fun t ↦ t ^ (-p / 2)
  let u : Euc n → ℝ := fun y ↦ F₁ (‖y‖ ^ 2)
  let v : Euc n → ℝ := fun y ↦ F₂ (‖y - ζ‖ ^ 2)
  have hnhd : (fun y : Euc n ↦ (1 - ‖y‖ ^ 2) ^ q / ‖y - ζ‖ ^ p) =ᶠ[𝓝 x] fun y ↦ u y * v y := by
    filter_upwards [isOpen_ball.mem_nhds hx] with y hy
    have hyz : 0 < ‖y - ζ‖ := norm_pos_iff.mpr (sub_ne_zero.mpr fun h ↦ by
      subst h; linarith [mem_ball_zero_iff.mp hy, hζ])
    dsimp only [u, v, F₁, F₂]
    rw [show ‖y - ζ‖ ^ 2 = ‖y - ζ‖ ^ (2 : ℝ) by norm_num, ← Real.rpow_mul hyz.le,
      show (2 : ℝ) * (-p / 2) = -p by ring, Real.rpow_neg hyz.le, div_eq_mul_inv]
  rw [tAlphaOp_congr_nhds α hnhd]
  have hF₁_cd : ContDiffAt ℝ 2 F₁ (‖x‖ ^ 2) :=
    (contDiffAt_const.sub contDiffAt_id).rpow_const_of_ne hA_pos.ne'
  have hF₂_cd : ContDiffAt ℝ 2 F₂ s := contDiffAt_id.rpow_const_of_ne hs_pos.ne'
  have hu_cd : ContDiffAt ℝ 2 u x := hF₁_cd.comp x (contDiff_norm_sq ℝ).contDiffAt
  have hv_cd : ContDiffAt ℝ 2 v x :=
    hF₂_cd.comp x ((contDiff_norm_sq ℝ).comp (contDiff_id.sub contDiff_const)).contDiffAt
  have hF₁_d1 : ∀ t < 1, HasDerivAt F₁ (-q * (1 - t) ^ (q - 1)) t := fun t ht ↦ by
    have h1 : HasDerivAt (fun r : ℝ ↦ 1 - r) (-1) t := (hasDerivAt_id' t).const_sub 1
    refine ((Real.hasDerivAt_rpow_const (Or.inl (sub_pos.mpr ht).ne')).comp t h1).congr_deriv ?_
    ring
  have hdF₁ : deriv F₁ (‖x‖ ^ 2) = -q * A ^ (q - 1) :=
    (hF₁_d1 (‖x‖ ^ 2) (by linarith [hA_pos])).deriv
  have hddF₁ : deriv (deriv F₁) (‖x‖ ^ 2) = q * (q - 1) * A ^ (q - 2) := by
    have hnhd1 : deriv F₁ =ᶠ[𝓝 (‖x‖ ^ 2)] fun t ↦ -q * (1 - t) ^ (q - 1) := by
      filter_upwards [Iio_mem_nhds (by linarith [hA_pos] : ‖x‖ ^ 2 < 1)] with t ht
      exact (hF₁_d1 t ht).deriv
    have h1 : HasDerivAt (fun r : ℝ ↦ 1 - r) (-1) (‖x‖ ^ 2) :=
      (hasDerivAt_id' (‖x‖ ^ 2)).const_sub 1
    have hcomp : HasDerivAt (fun t : ℝ ↦ -q * (1 - t) ^ (q - 1))
        (-q * ((q - 1) * A ^ (q - 1 - 1) * (-1))) (‖x‖ ^ 2) :=
      ((Real.hasDerivAt_rpow_const (Or.inl hA_pos.ne')).comp (‖x‖ ^ 2) h1).const_mul (-q)
    rw [hnhd1.deriv_eq, hcomp.deriv, show q - 1 - 1 = q - 2 by ring]
    ring
  have hF₂_d1 : ∀ t > 0, HasDerivAt F₂ ((-p / 2) * t ^ (-p / 2 - 1)) t := fun t ht ↦
    Real.hasDerivAt_rpow_const (Or.inl ht.ne')
  have hdF₂ : deriv F₂ s = (-p / 2) * s ^ (-p / 2 - 1) := (hF₂_d1 s hs_pos).deriv
  have hddF₂ : deriv (deriv F₂) s = (-p / 2) * (-p / 2 - 1) * s ^ (-p / 2 - 2) := by
    have hnhd2 : deriv F₂ =ᶠ[𝓝 s] fun t ↦ (-p / 2) * t ^ (-p / 2 - 1) := by
      filter_upwards [Ioi_mem_nhds hs_pos] with t ht using (hF₂_d1 t ht).deriv
    rw [hnhd2.deriv_eq,
      ((Real.hasDerivAt_rpow_const (Or.inl hs_pos.ne')).const_mul (-p / 2)).deriv,
      show -p / 2 - 1 - 1 = -p / 2 - 2 by ring]
    ring
  have hgrad_u : gradient u x = (-2 * q * A ^ (q - 1)) • x := by
    rw [gradient_comp_norm_sq (hF₁_cd.differentiableAt (by norm_num)), hdF₁]; congr 1; ring
  have hR_u : radialDeriv u x = -2 * q * ‖x‖ ^ 2 * A ^ (q - 1) := by
    rw [radialDeriv_comp_norm_sq (hF₁_cd.differentiableAt (by norm_num)), hdF₁]; ring
  have hΔ_u :
      Δ u x = 4 * ‖x‖ ^ 2 * (q * (q - 1) * A ^ (q - 2)) - 2 * (n : ℝ) * q * A ^ (q - 1) := by
    rw [laplacian_comp_norm_sq_at hF₁_cd, hdF₁, hddF₁]; ring
  have hgrad_v : gradient v x = (-p * s ^ (-p / 2 - 1)) • (x - ζ) := by
    have hg :=
      (HasDerivAt.comp_hasGradientAt (g := fun y : Euc n ↦ ‖y - ζ‖ ^ 2)
        (hF₂_d1 s hs_pos) (TauCeti.hasGradientAt_norm_sq_sub ζ x)).gradient
    change gradient v x = _
    rw [show v = F₂ ∘ (fun y : Euc n ↦ ‖y - ζ‖ ^ 2) from rfl, hg, smul_smul]; congr 1; ring
  have hR_v : radialDeriv v x = -p * s ^ (-p / 2 - 1) * ⟪x, x - ζ⟫_ℝ := by
    rw [radialDeriv_apply, hgrad_v, real_inner_smul_right]
  have hΔ_sq : Δ (fun y : Euc n ↦ ‖y - ζ‖ ^ 2) x = 2 * (n : ℝ) := by
    have h1 := congrFun (TauCeti.laplacian_comp_add_right (fun y : Euc n ↦ ‖y‖ ^ 2) (-ζ)) x
    simp only [← sub_eq_add_neg] at h1
    rw [h1, TauCeti.laplacian_norm_sq, finrank_euclideanSpace_fin]
  have hΔ_v : Δ v x = p * (p + 2 - (n : ℝ)) * s ^ (-p / 2 - 1) := by
    have h := hF₂_cd.laplacian_comp (q := fun y : Euc n ↦ ‖y - ζ‖ ^ 2)
      ((contDiff_norm_sq ℝ).comp (contDiff_id.sub contDiff_const)).contDiffAt
    change Δ v x = _
    rw [show v = F₂ ∘ (fun y : Euc n ↦ ‖y - ζ‖ ^ 2) from rfl, h, hddF₂, hdF₂,
      TauCeti.gradient_norm_sq_sub, hΔ_sq, norm_smul, Real.norm_of_nonneg two_pos.le, mul_pow]
    have hpow_s : s ^ (-p / 2 - 2) * s = s ^ (-p / 2 - 1) := by
      conv_lhs => enter [2]; rw [← Real.rpow_one s]
      rw [← Real.rpow_add hs_pos]; congr 1; ring
    have hs_eq : ‖x - ζ‖ ^ 2 = s := rfl
    rw [hs_eq]
    calc (-p / 2) * (-p / 2 - 1) * s ^ (-p / 2 - 2) * (2 ^ 2 * s) +
          (-p / 2) * s ^ (-p / 2 - 1) * (2 * (n : ℝ))
        = p * (p + 2) * (s ^ (-p / 2 - 2) * s) - p * (n : ℝ) * s ^ (-p / 2 - 1) := by ring
      _ = p * (p + 2 - (n : ℝ)) * s ^ (-p / 2 - 1) := by rw [hpow_s]; ring
  rw [tAlphaOp_mul α hu_cd hv_cd, tAlphaOp_apply, hΔ_v, hR_v, hΔ_u, hR_u, hgrad_u, hgrad_v,
    real_inner_smul_left, real_inner_smul_right]
  have hAq : A ^ q = A ^ 2 * A ^ (q - 2) := by
    rw [show A ^ 2 = A ^ (2 : ℝ) by norm_num, ← Real.rpow_add hA_pos]; congr 1; ring
  have hAq1 : A ^ (q - 1) = A * A ^ (q - 2) := by
    conv_lhs => rw [show q - 1 = 1 + (q - 2) by ring]
    rw [Real.rpow_add hA_pos, Real.rpow_one]
  have hsp : s ^ (-p / 2) = s * s ^ (-p / 2 - 1) := by
    conv_lhs => rw [show -p / 2 = 1 + (-p / 2 - 1) by ring]
    rw [Real.rpow_add hs_pos, Real.rpow_one]
  have hinner_id : ⟪x, x - ζ⟫_ℝ = (s - A) / 2 := by
    have hns : s = ‖x‖ ^ 2 - 2 * ⟪x, ζ⟫_ℝ + 1 := by dsimp [s]; rw [norm_sub_sq_real, hζ, one_pow]
    rw [inner_sub_right, real_inner_self_eq_norm_sq]; dsimp [A]; linarith
  have hx_sq : ‖x‖ ^ 2 = 1 - A := by dsimp [A]; ring
  have h1x : 1 - ‖x‖ ^ 2 = A := rfl
  dsimp only [u, v, F₁, F₂]
  rw [h1x, hAq, hAq1, hsp, hinner_id, hx_sq]
  dsimp only [q, p]
  ring

private lemma contDiffOn_ordinaryHypergeometric_Ioo (a b : ℝ) {c : ℝ}
    (hc : ∀ k : ℕ, c + k ≠ 0) :
    ContDiffOn ℝ 2 (ordinaryHypergeometric a b c) (Ioo (-1 : ℝ) 1) := by
  have hc1 : ∀ k : ℕ, (c + 1) + k ≠ 0 := fun k ↦ by
    rw [show (c + 1) + (k : ℝ) = c + ((k + 1 : ℕ) : ℝ) by push_cast; ring]
    exact hc (k + 1)
  have hc2 : ∀ k : ℕ, (c + 2) + k ≠ 0 := fun k ↦ by
    rw [show (c + 2) + (k : ℝ) = c + ((k + 2 : ℕ) : ℝ) by push_cast; ring]
    exact hc (k + 2)
  have hdiff0 : DifferentiableOn ℝ (ordinaryHypergeometric a b c) (Ioo (-1 : ℝ) 1) := fun t ht ↦
    (hasDerivAt_ordinaryHypergeometric a b hc
      (by rw [Real.norm_eq_abs]; exact abs_lt.mpr ht)).differentiableAt.differentiableWithinAt
  have hdiff1 : DifferentiableOn ℝ (ordinaryHypergeometric (a + 1) (b + 1) (c + 1))
      (Ioo (-1 : ℝ) 1) := fun t ht ↦
    (hasDerivAt_ordinaryHypergeometric (a + 1) (b + 1) hc1
      (by rw [Real.norm_eq_abs]; exact abs_lt.mpr ht)).differentiableAt.differentiableWithinAt
  have hdiff2 : DifferentiableOn ℝ (ordinaryHypergeometric (a + 2) (b + 2) (c + 2))
      (Ioo (-1 : ℝ) 1) := fun t ht ↦
    (hasDerivAt_ordinaryHypergeometric (a + 2) (b + 2) hc2
      (by rw [Real.norm_eq_abs]; exact abs_lt.mpr ht)).differentiableAt.differentiableWithinAt
  have hcont2 : ContinuousOn (ordinaryHypergeometric (a + 2) (b + 2) (c + 2)) (Ioo (-1 : ℝ) 1) :=
    hdiff2.continuousOn
  rw [show (2 : WithTop ℕ∞) = (1 : ℕ) + 1 by norm_num,
    contDiffOn_succ_iff_deriv_of_isOpen isOpen_Ioo]
  refine ⟨hdiff0, by simp, ?_⟩
  rw [show ((1 : ℕ) : WithTop ℕ∞) = (0 : ℕ) + 1 by norm_num,
    contDiffOn_succ_iff_deriv_of_isOpen isOpen_Ioo]
  have hd1_eq : EqOn (deriv (ordinaryHypergeometric a b c))
      (fun t ↦ a * b / c * ordinaryHypergeometric (a + 1) (b + 1) (c + 1) t) (Ioo (-1 : ℝ) 1) :=
    fun t ht ↦ deriv_ordinaryHypergeometric a b hc (by rw [Real.norm_eq_abs]; exact abs_lt.mpr ht)
  refine ⟨(hdiff1.const_mul _).congr hd1_eq, by simp, ?_⟩
  rw [Nat.cast_zero, contDiffOn_zero]
  have hd2_eq : EqOn (deriv (deriv (ordinaryHypergeometric a b c)))
      (fun t ↦ (a * b / c) * ((a + 1) * (b + 1) / (c + 1) *
        ordinaryHypergeometric (a + 2) (b + 2) (c + 2) t)) (Ioo (-1 : ℝ) 1) := by
    intro t ht
    have hnhd : deriv (ordinaryHypergeometric a b c) =ᶠ[𝓝 t]
        fun w ↦ a * b / c * ordinaryHypergeometric (a + 1) (b + 1) (c + 1) w := by
      filter_upwards [isOpen_Ioo.mem_nhds ht] with w hw using hd1_eq hw
    rw [hnhd.deriv_eq, ((hasDerivAt_ordinaryHypergeometric (a + 1) (b + 1) hc1
      (by rw [Real.norm_eq_abs]; exact abs_lt.mpr ht)).const_mul (a * b / c)).deriv,
      show a + 1 + 1 = a + 2 by ring, show b + 1 + 1 = b + 2 by ring,
      show c + 1 + 1 = c + 2 by ring]
  exact ((hcont2.const_mul _).const_mul _).congr hd2_eq

/-- **Exact hypergeometric formula for $P_\alpha[1]$**: for $n \ge 2$, $\alpha > -1$, and
$x \in \mathbb{B}^n$,
$P_\alpha[1](x) = c_{\alpha, n}\,{}_2F_1(-\alpha/2, (n - 2 - \alpha)/2; n/2; \|x\|^2)$. -/
theorem tAlphaPoissonIntegral_const_one {n : ℕ} (hn : 2 ≤ n) {α : ℝ} (hα : -1 < α)
    {x : EuclideanSpace ℝ (Fin n)} (hx : x ∈ ball (0 : EuclideanSpace ℝ (Fin n)) 1) :
    tAlphaPoissonIntegral α (fun _ ↦ 1) x =
      tAlphaNormConst n α *
        ordinaryHypergeometric (-α / 2) (((n : ℝ) - 2 - α) / 2) ((n : ℝ) / 2) (‖x‖ ^ 2) := by
  cases n with
  | zero => omega
  | succ k =>
    let N : ℕ := k + 1
    have hN2 : 2 ≤ N := hn
    have hN_pos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr (by omega)
    let K : Euc N × Euc N → ℝ := fun p ↦ (1 - ‖p.1‖ ^ 2) ^ (1 + α) / ‖p.1 - p.2‖ ^ ((N : ℝ) + α)
    let v : Euc N → ℝ := fun y ↦
      ∫ t : sphere (0 : Euc N) 1, K (y, (t : Euc N)) ∂uniformSphereMeasure (Euc N)
    have hP1 : tAlphaPoissonIntegral α (fun _ ↦ 1) x = tAlphaNormConst N α * v x := by
      simp only [tAlphaPoissonIntegral_def, tAlphaPoissonKernel_def, mul_one, integral_const_mul,
        v, K]; rfl
    rw [hP1]; congr 1
    let W : Set (Euc N × Euc N) := {p | ‖p.1‖ < 1 ∧ p.1 ≠ p.2}
    have hW_open : IsOpen W :=
      (isOpen_lt continuous_fst.norm continuous_const).inter
        (isOpen_ne_fun continuous_fst continuous_snd)
    have hUW : ∀ y ∈ ball (0 : Euc N) 1, ∀ t : sphere (0 : Euc N) 1, (y, (t : Euc N)) ∈ W :=
      fun y hy t ↦ ⟨mem_ball_zero_iff.mp hy, fun h ↦ by
        have := congrArg norm h; rw [norm_eq_of_mem_sphere t] at this
        linarith [mem_ball_zero_iff.mp hy]⟩
    have hv_harm : IsTAlphaHarmonic α v := by
      simpa only [one_smul] using isTAlphaHarmonic_integral_smul_of_contDiffOn
        (μ := uniformSphereMeasure (Euc N)) (g := fun _ : sphere (0 : Euc N) 1 ↦ (1 : ℝ))
        (ι := Subtype.val) α (integrable_const (1 : ℝ)) continuous_subtype_val hW_open
        (contDiffOn_rawTAlphaKernel α) hUW
        (fun t y hy ↦ tAlphaOp_rawKernel_eq_zero α (norm_eq_of_mem_sphere t) hy)
    have hv_ortho : ∀ (l : Euc N ≃ₗᵢ[ℝ] Euc N) (y : Euc N), v (l y) = v y := by
      intro l y
      let lS : sphere (0 : Euc N) 1 → sphere (0 : Euc N) 1 :=
        Subtype.map l (fun z hz ↦ by simpa using hz)
      have hlS_meas : Measurable lS :=
        (l.continuous.comp continuous_subtype_val).subtype_mk _ |>.measurable
      dsimp only [v]
      conv_lhs => rw [← l.map_uniformSphereMeasure]
      rw [integral_map hlS_meas.aemeasurable]
      · exact integral_congr_ae (ae_of_all _ fun t ↦ by
          dsimp only [K, lS, Subtype.map]; rw [l.norm_map, ← map_sub l, l.norm_map])
      · by_cases hy1 : ‖y‖ = 1
        · have h0 : ∀ t : sphere (0 : Euc N) 1, K (l y, (t : Euc N)) = 0 := fun t ↦ by
            dsimp only [K]
            rw [l.norm_map, hy1, one_pow, sub_self, Real.zero_rpow (by linarith), zero_div]
          simpa only [h0] using continuous_const.aestronglyMeasurable
        · have hne : ∀ t : sphere (0 : Euc N) 1, l y - (t : Euc N) ≠ 0 := fun t h ↦ hy1 (by
            have := congrArg norm (sub_eq_zero.mp h)
            rw [l.norm_map, norm_eq_of_mem_sphere t] at this
            exact this)
          dsimp only [K]
          exact (Continuous.div continuous_const
            ((continuous_const.sub continuous_subtype_val).norm.rpow_const fun t ↦
              Or.inl (norm_pos_iff.mpr (hne t)).ne')
            fun t ↦ (Real.rpow_pos_of_pos (norm_pos_iff.mpr (hne t)) _).ne').aestronglyMeasurable
    have hv_radial : ∀ y z : Euc N, ‖y‖ = ‖z‖ → v y = v z :=
      (Function.isRadial_iff_comp_linearIsometryEquiv v).mpr fun l ↦ funext (hv_ortho l)
    let a : ℝ := -α / 2
    let b : ℝ := ((N : ℝ) - 2 - α) / 2
    let c : ℝ := (N : ℝ) / 2
    let φ : ℝ → ℝ := ordinaryHypergeometric a b c
    have hc_ne : ∀ j : ℕ, c + (j : ℝ) ≠ 0 := fun j ↦ by dsimp [c]; positivity
    have hφ_cd := contDiffOn_ordinaryHypergeometric_Ioo a b hc_ne
    have hφ_harm : IsTAlphaHarmonic α (fun y : Euc N ↦ φ (‖y‖ ^ 2)) := by
      rw [isTAlphaHarmonic_iff]
      refine ⟨hφ_cd.comp (contDiff_norm_sq ℝ).contDiffOn fun y hy ↦
        ⟨by nlinarith [norm_nonneg y], by nlinarith [mem_ball_zero_iff.mp hy, norm_nonneg y]⟩,
        fun y hy ↦ ?_⟩
      have hy2 : ‖y‖ ^ 2 ∈ Ioo (-1 : ℝ) 1 :=
        ⟨by nlinarith [norm_nonneg y], by nlinarith [mem_ball_zero_iff.mp hy, norm_nonneg y]⟩
      rw [tAlphaOp_comp_norm_sq α (hφ_cd.contDiffAt (isOpen_Ioo.mem_nhds hy2))]
      have hode := ordinaryHypergeometric_ode a b hc_ne (z := ‖y‖ ^ 2)
        (by rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]; exact hy2.2)
      rw [show a + b + 1 = (N : ℝ) / 2 - α by dsimp [a, b]; ring,
        show a * b = -(((N : ℝ) - 2 - α) * α / 4) by dsimp [a, b]; ring] at hode
      dsimp only [c] at hode ⊢
      linarith
    have hφ0 : φ 0 = 1 := ordinaryHypergeometric_zero a b c
    have hφ_ne : ∀ t ∈ Ico (0 : ℝ) 1, φ t ≠ 0 := by
      intro t ht
      have ht_abs : |t| < 1 := abs_lt.mpr ⟨by linarith [ht.1], ht.2⟩
      rw [show φ t = (1 - t) ^ (c - a - b) * ordinaryHypergeometric (c - a) (c - b) c t from
        Real.ordinaryHypergeometric_euler_transform a b hc_ne ht_abs]
      have hpoch_nn : ∀ (z : ℝ) (j : ℕ), 0 < z → 0 ≤ (ascPochhammer ℝ j).eval z := fun z j hz ↦ by
        induction j with
        | zero => simp
        | succ m ih => rw [ascPochhammer_succ_eval]; exact mul_nonneg ih (by positivity)
      have hN2_real : (2 : ℝ) ≤ (N : ℝ) := Nat.ofNat_le_cast.mpr hN2
      have hterm_nn : ∀ j : ℕ, 0 ≤ ordinaryHypergeometricCoefficient (c - a) (c - b) c j * t ^ j :=
        fun j ↦ by
          have h1 : 0 ≤ (ascPochhammer ℝ j).eval (c - a) := hpoch_nn _ j (by dsimp [c, a]; linarith)
          have h2 : 0 ≤ (ascPochhammer ℝ j).eval (c - b) := hpoch_nn _ j (by dsimp [c, b]; linarith)
          have h3 : 0 ≤ (ascPochhammer ℝ j).eval c := hpoch_nn _ j (by dsimp [c]; linarith)
          have ht_nn : 0 ≤ t := ht.1
          dsimp only [ordinaryHypergeometricCoefficient]
          positivity
      have hsum := hasSum_ordinaryHypergeometric (c - a) (c - b) c (z := t)
        (by rw [Real.norm_eq_abs]; exact ht_abs)
      have hge1 : 1 ≤ ordinaryHypergeometric (c - a) (c - b) c t := by
        rw [← hsum.tsum_eq]
        simpa [ordinaryHypergeometricCoefficient] using
          hsum.summable.le_tsum 0 (fun j _ ↦ hterm_nn j)
      exact (mul_pos (Real.rpow_pos_of_pos (sub_pos.mpr ht.2) _) (zero_lt_one.trans_le hge1)).ne'
    have hmean := sphericalMean_eq_mul_of_isTAlphaHarmonic_radial hN2 hv_harm hφ_harm
      (fun t ht ↦ (hasDerivAt_ordinaryHypergeometric a b hc_ne
        (by rw [Real.norm_eq_abs, abs_of_pos ht.1]; exact ht.2)).differentiableAt)
      (hφ_cd.continuousOn.mono fun t ht ↦ ⟨by linarith [ht.1], ht.2⟩) hφ0 hφ_ne
      ⟨norm_nonneg x, mem_ball_zero_iff.mp hx⟩
    have hlhs : ∫ ζ : sphere (0 : Euc N) 1, v (‖x‖ • (ζ : Euc N))
        ∂(volume : Measure (Euc N)).toSphere = TauCeti.roundSphereVolume k * v x := by
      have hcongr : ∀ ζ : sphere (0 : Euc N) 1, v (‖x‖ • (ζ : Euc N)) = v x := fun ζ ↦
        hv_radial _ _ (by rw [norm_smul, norm_eq_of_mem_sphere ζ, mul_one,
          Real.norm_of_nonneg (norm_nonneg x)])
      simp_rw [hcongr]
      rw [integral_const, MvPolynomial.toSphere_volume_fin_succ_real_univ, smul_eq_mul]
    have hv0 : v 0 = 1 := by
      dsimp only [v, K]
      simp [norm_eq_of_mem_sphere]
    have hrhs : ∫ _ : sphere (0 : Euc N) 1, v 0 ∂(volume : Measure (Euc N)).toSphere =
        TauCeti.roundSphereVolume k := by
      rw [hv0, integral_const, MvPolynomial.toSphere_volume_fin_succ_real_univ, smul_eq_mul,
        mul_one]
    rw [hlhs, hrhs] at hmean
    exact mul_left_cancel₀ (TauCeti.roundSphereVolume_pos k).ne' (by linarith)

private lemma exists_fderiv_tAlphaPoissonIntegral_const_one_bound {n : ℕ} (hn : 2 ≤ n)
    {α : ℝ} (hα : 0 < α) :
    ∃ C > 0, ∀ x ∈ ball (0 : Euc n) 1,
      ‖fderiv ℝ (tAlphaPoissonIntegral α (fun _ ↦ 1)) x‖ ≤ C ∧
      DifferentiableAt ℝ (tAlphaPoissonIntegral α (fun _ ↦ 1)) x := by
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (by omega)
  let a : ℝ := -α / 2
  let b : ℝ := ((n : ℝ) - 2 - α) / 2
  let c : ℝ := (n : ℝ) / 2
  have hc_ne : ∀ j : ℕ, c + (j : ℝ) ≠ 0 := fun j ↦ by dsimp [c]; positivity
  have hc1_ne : ∀ j : ℕ, (c + 1) + (j : ℝ) ≠ 0 := fun j ↦ by dsimp [c]; positivity
  have hsumm :=
    Real.summable_ordinaryHypergeometricCoefficient (a := a + 1) (b := b + 1) hc1_ne
      (by dsimp [a, b, c]; linarith)
  let S := ∑' j : ℕ, |ordinaryHypergeometricCoefficient (a + 1) (b + 1) (c + 1) j|
  have hS_nn : 0 ≤ S := tsum_nonneg fun _ ↦ abs_nonneg _
  let M := |tAlphaNormConst n α| * (2 * |a * b / c| * S) + 1
  refine ⟨M, by positivity, fun x hx ↦ ?_⟩
  have hx1 : ‖x‖ < 1 := mem_ball_zero_iff.mp hx
  have hx2 : ‖x‖ ^ 2 < 1 := by nlinarith [norm_nonneg x]
  have hnhd : tAlphaPoissonIntegral α (fun _ ↦ 1) =ᶠ[𝓝 x]
      fun y : Euc n ↦ tAlphaNormConst n α * ordinaryHypergeometric a b c (‖y‖ ^ 2) := by
    filter_upwards [isOpen_ball.mem_nhds hx] with y hy using
      tAlphaPoissonIntegral_const_one hn (by linarith) hy
  have hd_hyp := hasDerivAt_ordinaryHypergeometric a b hc_ne (z := ‖x‖ ^ 2)
    (by rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg ‖x‖)]; exact hx2)
  have hd_comp : HasFDerivAt
      (fun y : Euc n ↦ tAlphaNormConst n α * ordinaryHypergeometric a b c (‖y‖ ^ 2))
      ((tAlphaNormConst n α * (2 * (a * b / c *
        ordinaryHypergeometric (a + 1) (b + 1) (c + 1) (‖x‖ ^ 2)))) • innerSL ℝ x) x := by
    refine ((hd_hyp.comp_hasFDerivAt x (hasStrictFDerivAt_norm_sq x).hasFDerivAt).const_mul
      (tAlphaNormConst n α)).congr_fderiv ?_
    ext v; simp; ring
  have hhyp_le : |ordinaryHypergeometric (a + 1) (b + 1) (c + 1) (‖x‖ ^ 2)| ≤ S := by
    have hsum := hasSum_ordinaryHypergeometric (a + 1) (b + 1) (c + 1) (z := ‖x‖ ^ 2)
      (by rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg ‖x‖)]; exact hx2)
    have hle_t : ∀ j : ℕ, ‖ordinaryHypergeometricCoefficient (a + 1) (b + 1) (c + 1) j *
        (‖x‖ ^ 2) ^ j‖ ≤ |ordinaryHypergeometricCoefficient (a + 1) (b + 1) (c + 1) j| := fun j ↦ by
      rw [Real.norm_eq_abs, abs_mul, abs_pow, abs_of_nonneg (sq_nonneg ‖x‖)]
      exact mul_le_of_le_one_right (abs_nonneg _) (pow_le_one₀ (sq_nonneg ‖x‖) hx2.le)
    rw [← Real.norm_eq_abs, ← hsum.tsum_eq]
    have hsn := hsumm.of_nonneg_of_le (fun _ ↦ norm_nonneg _) hle_t
    exact (norm_tsum_le_tsum_norm hsn).trans (hsn.tsum_le_tsum hle_t hsumm)
  refine ⟨?_, (hd_comp.congr_of_eventuallyEq hnhd).differentiableAt⟩
  rw [hnhd.fderiv_eq, hd_comp.fderiv, norm_smul, Real.norm_eq_abs]
  calc |tAlphaNormConst n α * (2 * (a * b / c *
          ordinaryHypergeometric (a + 1) (b + 1) (c + 1) (‖x‖ ^ 2)))| * ‖innerSL ℝ x‖
      ≤ |tAlphaNormConst n α * (2 * (a * b / c *
          ordinaryHypergeometric (a + 1) (b + 1) (c + 1) (‖x‖ ^ 2)))| * ‖x‖ :=
        mul_le_mul_of_nonneg_left (norm_innerSL_le' x) (abs_nonneg _)
    _ = |tAlphaNormConst n α| * (2 * |a * b / c| *
          |ordinaryHypergeometric (a + 1) (b + 1) (c + 1) (‖x‖ ^ 2)|) * ‖x‖ := by
        rw [abs_mul, abs_mul, abs_mul, abs_of_pos (two_pos : (0 : ℝ) < 2)]; ring
    _ ≤ |tAlphaNormConst n α| * (2 * |a * b / c| * S) * 1 := by gcongr
    _ ≤ M := by dsimp [M]; linarith

/-! ### Section 5: $T_\alpha$-Poisson radial derivative bounds (`S3`, `S4`) and global Lipschitz -/

private lemma norm_fderiv_tAlphaPoissonKernel_le {n : ℕ} (hn : 1 ≤ n) {α : ℝ} (hα : 0 < α)
    {x : Euc n} (hx : x ∈ ball (0 : Euc n) 1) (t : sphere (0 : Euc n) 1) :
    ‖fderiv ℝ (fun z ↦ tAlphaPoissonKernel n α z (t : Euc n)) x‖ ≤
      tAlphaNormConst n α *
        (2 * (1 + α) * (1 - ‖x‖ ^ 2) ^ α / ‖x - (t : Euc n)‖ ^ ((n : ℝ) + α) +
          ((n : ℝ) + α) * (1 - ‖x‖ ^ 2) ^ (1 + α) / ‖x - (t : Euc n)‖ ^ ((n : ℝ) + α + 1)) := by
  have hx1 : ‖x‖ < 1 := mem_ball_zero_iff.mp hx
  have hA_pos : 0 < 1 - ‖x‖ ^ 2 := by nlinarith [norm_nonneg x]
  have hxt_pos : 0 < ‖x - (t : Euc n)‖ := norm_pos_iff.mpr (sub_ne_zero.mpr fun h ↦ by
    have := congrArg norm h; rw [norm_eq_of_mem_sphere t] at this; linarith)
  have hc_pos : 0 < tAlphaNormConst n α := tAlphaNormConst_pos hn (by linarith)
  set p : ℝ := (n : ℝ) + α
  have hp_pos : 0 < p := by dsimp [p]; positivity
  have hnhd : (fun z : Euc n ↦ tAlphaPoissonKernel n α z (t : Euc n)) =ᶠ[𝓝 x]
      fun z : Euc n ↦ tAlphaNormConst n α *
        ((1 - ‖z‖ ^ 2) ^ (1 + α) * (‖z - (t : Euc n)‖ ^ 2) ^ (-p / 2)) := by
    filter_upwards [isOpen_ball.mem_nhds hx] with z hz
    have hzt : 0 < ‖z - (t : Euc n)‖ := norm_pos_iff.mpr (sub_ne_zero.mpr fun h ↦ by
      have := congrArg norm h; rw [norm_eq_of_mem_sphere t] at this
      linarith [mem_ball_zero_iff.mp hz])
    rw [tAlphaPoissonKernel_def,
      show ‖z - (t : Euc n)‖ ^ 2 = ‖z - (t : Euc n)‖ ^ (2 : ℝ) by norm_num,
      ← Real.rpow_mul hzt.le, show (2 : ℝ) * (-p / 2) = -p by ring, Real.rpow_neg hzt.le,
      div_eq_mul_inv]
  have hd1 : HasFDerivAt (fun z : Euc n ↦ (1 - ‖z‖ ^ 2) ^ (1 + α))
      ((-2 * (1 + α) * (1 - ‖x‖ ^ 2) ^ α) • innerSL ℝ x) x := by
    have ha : HasFDerivAt (fun z : Euc n ↦ 1 - ‖z‖ ^ 2) ((-2 : ℝ) • innerSL ℝ x) x := by
      refine ((hasFDerivAt_const (1 : ℝ) x).sub
        (hasStrictFDerivAt_norm_sq x).hasFDerivAt).congr_fderiv ?_
      ext v; simp
    refine ((Real.hasDerivAt_rpow_const (Or.inl hA_pos.ne')).comp_hasFDerivAt x ha).congr_fderiv ?_
    ext v; simp [show 1 + α - 1 = α by ring]; ring
  have hd2 : HasFDerivAt (fun z : Euc n ↦ (‖z - (t : Euc n)‖ ^ 2) ^ (-p / 2))
      ((-p * (‖x - (t : Euc n)‖ ^ 2) ^ (-p / 2 - 1)) • innerSL ℝ (x - (t : Euc n))) x := by
    have ha : HasFDerivAt (fun z : Euc n ↦ ‖z - (t : Euc n)‖ ^ 2)
        ((2 : ℝ) • innerSL ℝ (x - (t : Euc n))) x := by
      refine (TauCeti.hasGradientAt_norm_sq_sub (t : Euc n) x).hasFDerivAt.congr_fderiv ?_
      ext v; simp [toDual_apply_apply]
    refine ((Real.hasDerivAt_rpow_const (Or.inl (sq_pos_of_pos hxt_pos).ne')).comp_hasFDerivAt
      x ha).congr_fderiv ?_
    ext v; simp; ring
  have hprod : HasFDerivAt (fun z : Euc n ↦ tAlphaNormConst n α *
      ((1 - ‖z‖ ^ 2) ^ (1 + α) * (‖z - (t : Euc n)‖ ^ 2) ^ (-p / 2))) _ x :=
    (hd1.mul hd2).const_mul (tAlphaNormConst n α)
  rw [hnhd.fderiv_eq, hprod.fderiv, norm_smul, Real.norm_eq_abs, abs_of_pos hc_pos]
  refine mul_le_mul_of_nonneg_left ?_ hc_pos.le
  have hpow1 : (‖x - (t : Euc n)‖ ^ 2) ^ (-p / 2) = (‖x - (t : Euc n)‖ ^ p)⁻¹ := by
    rw [show ‖x - (t : Euc n)‖ ^ 2 = ‖x - (t : Euc n)‖ ^ (2 : ℝ) by norm_num,
      ← Real.rpow_mul hxt_pos.le, show (2 : ℝ) * (-p / 2) = -p by ring, Real.rpow_neg hxt_pos.le]
  have hpow2 : (‖x - (t : Euc n)‖ ^ 2) ^ (-p / 2 - 1) * ‖x - (t : Euc n)‖ =
      (‖x - (t : Euc n)‖ ^ (p + 1))⁻¹ := by
    rw [show ‖x - (t : Euc n)‖ ^ 2 = ‖x - (t : Euc n)‖ ^ (2 : ℝ) by norm_num,
      ← Real.rpow_mul hxt_pos.le, show (2 : ℝ) * (-p / 2 - 1) = -p - 2 by ring]
    conv_lhs => enter [2]; rw [← Real.rpow_one ‖x - (t : Euc n)‖]
    rw [← Real.rpow_add hxt_pos, show -p - 2 + 1 = -(p + 1) by ring, Real.rpow_neg hxt_pos.le]
  rw [add_comm]
  refine (norm_add_le _ _).trans (add_le_add ?_ ?_)
  · rw [smul_smul, norm_smul, Real.norm_eq_abs, hpow1]
    have hnn : 0 ≤ (‖x - (t : Euc n)‖ ^ p)⁻¹ * (2 * (1 + α) * (1 - ‖x‖ ^ 2) ^ α) := by positivity
    rw [show (‖x - (t : Euc n)‖ ^ p)⁻¹ * (-2 * (1 + α) * (1 - ‖x‖ ^ 2) ^ α) =
        -((‖x - (t : Euc n)‖ ^ p)⁻¹ * (2 * (1 + α) * (1 - ‖x‖ ^ 2) ^ α)) by ring,
      abs_neg, abs_of_nonneg hnn]
    calc (‖x - (t : Euc n)‖ ^ p)⁻¹ * (2 * (1 + α) * (1 - ‖x‖ ^ 2) ^ α) * ‖innerSL ℝ x‖
        ≤ (‖x - (t : Euc n)‖ ^ p)⁻¹ * (2 * (1 + α) * (1 - ‖x‖ ^ 2) ^ α) * ‖x‖ :=
          mul_le_mul_of_nonneg_left (norm_innerSL_le' x) hnn
      _ ≤ (‖x - (t : Euc n)‖ ^ p)⁻¹ * (2 * (1 + α) * (1 - ‖x‖ ^ 2) ^ α) * 1 := by gcongr
      _ = 2 * (1 + α) * (1 - ‖x‖ ^ 2) ^ α / ‖x - (t : Euc n)‖ ^ p := by ring
  · rw [smul_smul, norm_smul, Real.norm_eq_abs]
    have hnn : 0 ≤ (1 - ‖x‖ ^ 2) ^ (1 + α) * (p * (‖x - (t : Euc n)‖ ^ 2) ^ (-p / 2 - 1)) := by
      positivity
    rw [show (1 - ‖x‖ ^ 2) ^ (1 + α) * (-p * (‖x - (t : Euc n)‖ ^ 2) ^ (-p / 2 - 1)) =
        -((1 - ‖x‖ ^ 2) ^ (1 + α) * (p * (‖x - (t : Euc n)‖ ^ 2) ^ (-p / 2 - 1))) by ring,
      abs_neg, abs_of_nonneg hnn]
    calc (1 - ‖x‖ ^ 2) ^ (1 + α) * (p * (‖x - (t : Euc n)‖ ^ 2) ^ (-p / 2 - 1)) *
            ‖innerSL ℝ (x - (t : Euc n))‖
        ≤ (1 - ‖x‖ ^ 2) ^ (1 + α) * (p * (‖x - (t : Euc n)‖ ^ 2) ^ (-p / 2 - 1)) *
            ‖x - (t : Euc n)‖ :=
          mul_le_mul_of_nonneg_left (norm_innerSL_le' (x - (t : Euc n))) hnn
      _ = p * (1 - ‖x‖ ^ 2) ^ (1 + α) *
            ((‖x - (t : Euc n)‖ ^ 2) ^ (-p / 2 - 1) * ‖x - (t : Euc n)‖) := by
          ring
      _ = p * (1 - ‖x‖ ^ 2) ^ (1 + α) / ‖x - (t : Euc n)‖ ^ (p + 1) := by
          rw [hpow2, div_eq_mul_inv]

private lemma contDiffOn_tAlphaPoissonKernel {n : ℕ} (α : ℝ) :
    ContDiffOn ℝ 1 (fun p : Euc n × Euc n ↦ tAlphaPoissonKernel n α p.1 p.2)
      {p | ‖p.1‖ < 1 ∧ p.1 ≠ p.2} := by
  have h : (fun p : Euc n × Euc n ↦ tAlphaPoissonKernel n α p.1 p.2) =
      fun p : Euc n × Euc n ↦
        tAlphaNormConst n α * ((1 - ‖p.1‖ ^ 2) ^ (1 + α) / ‖p.1 - p.2‖ ^ ((n : ℝ) + α)) :=
    funext fun p ↦ tAlphaPoissonKernel_def n α p.1 p.2
  rw [h]
  exact (contDiffOn_const.mul (contDiffOn_rawTAlphaKernel α)).of_le (by norm_num)

private lemma hasFDerivAt_tAlphaVecPoissonIntegral {n m : ℕ} (α : ℝ)
    {f : sphere (0 : Euc n) 1 → Euc m}
    (hf : Integrable f (uniformSphereMeasure (Euc n)))
    {x : Euc n} (hx : x ∈ ball (0 : Euc n) 1) :
    HasFDerivAt (tAlphaVecPoissonIntegral α f)
      (∫ t : sphere (0 : Euc n) 1,
        (fderiv ℝ (fun z ↦ tAlphaPoissonKernel n α z (t : Euc n)) x).smulRight (f t)
        ∂uniformSphereMeasure (Euc n)) x ∧
    Integrable (fun t : sphere (0 : Euc n) 1 ↦
        (fderiv ℝ (fun z ↦ tAlphaPoissonKernel n α z (t : Euc n)) x).smulRight (f t))
      (uniformSphereMeasure (Euc n)) := by
  have hW_open : IsOpen {p : Euc n × Euc n | ‖p.1‖ < 1 ∧ p.1 ≠ p.2} :=
    (isOpen_lt continuous_fst.norm continuous_const).inter
      (isOpen_ne_fun continuous_fst continuous_snd)
  have hxW : ∀ t : sphere (0 : Euc n) 1,
      (x, (t : Euc n)) ∈ {p : Euc n × Euc n | ‖p.1‖ < 1 ∧ p.1 ≠ p.2} :=
    fun t ↦ ⟨mem_ball_zero_iff.mp hx, fun h ↦ by
      have := congrArg norm h; rw [norm_eq_of_mem_sphere t] at this
      linarith [mem_ball_zero_iff.mp hx]⟩
  have hfn : tAlphaVecPoissonIntegral α f = fun z ↦
      ∫ t : sphere (0 : Euc n) 1, tAlphaPoissonKernel n α z (t : Euc n) • f t
        ∂uniformSphereMeasure (Euc n) := funext (tAlphaVecPoissonIntegral_def α f)
  rw [hfn]
  exact hasFDerivAt_integral_kernel_smul hf continuous_subtype_val hW_open
    (contDiffOn_tAlphaPoissonKernel α) hxW

private lemma tAlphaVecPoissonIntegral_eq_sub_add_const {n m : ℕ} (α : ℝ)
    {f : sphere (0 : Euc n) 1 → Euc m}
    (hf : Integrable f (uniformSphereMeasure (Euc n)))
    (x₀ : sphere (0 : Euc n) 1) {y : Euc n} (hy : y ∈ ball (0 : Euc n) 1) :
    tAlphaVecPoissonIntegral α f y =
      tAlphaVecPoissonIntegral α (fun t ↦ f t - f x₀) y +
        tAlphaPoissonIntegral α (fun _ ↦ 1) y • f x₀ := by
  have hK_cont : Continuous (fun t : sphere (0 : Euc n) 1 ↦
      tAlphaPoissonKernel n α y (t : Euc n)) := by
    have hfun : (fun t : sphere (0 : Euc n) 1 ↦ tAlphaPoissonKernel n α y (t : Euc n)) =
        fun t : sphere (0 : Euc n) 1 ↦ tAlphaNormConst n α *
          ((1 - ‖y‖ ^ 2) ^ (1 + α) / ‖y - (t : Euc n)‖ ^ ((n : ℝ) + α)) := by
      ext t; exact tAlphaPoissonKernel_def n α y (t : Euc n)
    rw [hfun]
    have hne : ∀ t : sphere (0 : Euc n) 1, y - (t : Euc n) ≠ 0 := fun t h ↦ by
      have := congrArg norm (sub_eq_zero.mp h)
      rw [norm_eq_of_mem_sphere t] at this
      linarith [mem_ball_zero_iff.mp hy]
    exact continuous_const.mul (Continuous.div continuous_const
      ((continuous_const.sub continuous_subtype_val).norm.rpow_const fun t ↦
        Or.inl (norm_pos_iff.mpr (hne t)).ne')
      fun t ↦ (Real.rpow_pos_of_pos (norm_pos_iff.mpr (hne t)) _).ne')
  obtain ⟨M_K, hM_K⟩ := isCompact_univ.exists_bound_of_continuousOn hK_cont.continuousOn
  have hint_Kf : Integrable (fun t : sphere (0 : Euc n) 1 ↦
      tAlphaPoissonKernel n α y (t : Euc n) • f t) (uniformSphereMeasure (Euc n)) :=
    (hf.norm.mul_const M_K).mono'
      (hK_cont.aestronglyMeasurable.smul hf.aestronglyMeasurable)
      (ae_of_all _ fun t ↦ by
        rw [norm_smul, mul_comm]
        exact mul_le_mul_of_nonneg_left (hM_K t (mem_univ t)) (norm_nonneg (f t)))
  have hint_Kc : Integrable (fun t : sphere (0 : Euc n) 1 ↦
      tAlphaPoissonKernel n α y (t : Euc n) • f x₀) (uniformSphereMeasure (Euc n)) :=
    (integrableOn_univ.mp
      (hK_cont.continuousOn.integrableOn_compact isCompact_univ)).smul_const (f x₀)
  have hint_Kg : Integrable (fun t : sphere (0 : Euc n) 1 ↦
      tAlphaPoissonKernel n α y (t : Euc n) • (f t - f x₀)) (uniformSphereMeasure (Euc n)) :=
    (hint_Kf.sub hint_Kc).congr (ae_of_all _ fun t ↦ by simp [smul_sub])
  rw [tAlphaVecPoissonIntegral_def, tAlphaVecPoissonIntegral_def, tAlphaPoissonIntegral_def,
    ← integral_smul_const]
  simp only [mul_one]
  rw [← integral_add hint_Kg hint_Kc]
  exact integral_congr_ae (ae_of_all _ fun t ↦ by simp [smul_sub])

/-- Differentiability of `tAlphaVecPoissonIntegral α f` at every interior point of $\mathbb{B}^n$
for integrable boundary data $f$. -/
theorem tAlphaVecPoissonIntegral_differentiableAt {n m : ℕ} (α : ℝ)
    {f : sphere (0 : EuclideanSpace ℝ (Fin n)) 1 → EuclideanSpace ℝ (Fin m)}
    (hf : Integrable f (uniformSphereMeasure (EuclideanSpace ℝ (Fin n))))
    {x : EuclideanSpace ℝ (Fin n)} (hx : x ∈ ball (0 : EuclideanSpace ℝ (Fin n)) 1) :
    DifferentiableAt ℝ (tAlphaVecPoissonIntegral α f) x :=
  (hasFDerivAt_tAlphaVecPoissonIntegral α hf hx).1.differentiableAt

/-- Uniform pointwise-Hölder derivative bound for `tAlphaVecPoissonIntegral`: for $n \ge 2$,
$\alpha > 0$, and $0 < \beta \le 1$, there exists $C > 0$ depending only on $n, \alpha, \beta$ such
that $\|D(P_\alpha[f])(r x_0)\| \le C (B + L_0) (1 - r)^{\beta - 1}$. -/
theorem tAlphaVecPoissonIntegral_fderiv_le_of_point_holder {n m : ℕ} (hn : 2 ≤ n)
    {α β : ℝ} (hα : 0 < α) (hβ₀ : 0 < β) (hβ₁ : β ≤ 1) :
    ∃ C > 0, ∀ (f : sphere (0 : EuclideanSpace ℝ (Fin n)) 1 → EuclideanSpace ℝ (Fin m))
      (x₀ : sphere (0 : EuclideanSpace ℝ (Fin n)) 1) {B L₀ : ℝ},
      0 ≤ B → 0 ≤ L₀ →
      AEStronglyMeasurable f (uniformSphereMeasure (EuclideanSpace ℝ (Fin n))) →
      (∀ t : sphere (0 : EuclideanSpace ℝ (Fin n)) 1, ‖f t‖ ≤ B) →
      (∀ t : sphere (0 : EuclideanSpace ℝ (Fin n)) 1,
        ‖f t - f x₀‖ ≤
          L₀ * ‖(t : EuclideanSpace ℝ (Fin n)) - (x₀ : EuclideanSpace ℝ (Fin n))‖ ^ β) →
      ∀ r ∈ Ico (0 : ℝ) 1,
        ‖fderiv ℝ (tAlphaVecPoissonIntegral α f) (r • (x₀ : EuclideanSpace ℝ (Fin n)))‖ ≤
          C * (B + L₀) * (1 - r) ^ (β - 1) := by
  obtain ⟨C₁, hC₁, hconst1⟩ := exists_fderiv_tAlphaPoissonIntegral_const_one_bound (n := n) hn hα
  obtain ⟨C₂, hC₂, hJ1⟩ := shiftedSpherePowerIntegral_radial_le hn hα hβ₀ hβ₁
  obtain ⟨C₃, hC₃, hJ2⟩ := shiftedSpherePowerIntegral_radial_le hn (by linarith : 0 < α + 1) hβ₀ hβ₁
  have hc_pos : 0 < tAlphaNormConst n α := tAlphaNormConst_pos (by omega) (by linarith)
  let C_ker := tAlphaNormConst n α *
    (2 * (1 + α) * (2 : ℝ) ^ α * C₂ + ((n : ℝ) + α) * (2 : ℝ) ^ (1 + α) * C₃)
  have hC_ker : 0 < C_ker := by positivity
  refine ⟨max C₁ C_ker, hC₁.trans_le (le_max_left _ _),
    fun f x₀ B L₀ hB hL₀ hf_meas hf_bdd hf_hol r hr ↦ ?_⟩
  let μ := uniformSphereMeasure (Euc n)
  have hf_int : Integrable f μ := Integrable.of_bound hf_meas B (ae_of_all _ hf_bdd)
  let g : sphere (0 : Euc n) 1 → Euc m := fun t ↦ f t - f x₀
  have hg_int : Integrable g μ := hf_int.sub (integrable_const (f x₀))
  set x : Euc n := r • (x₀ : Euc n)
  have hx_ball : x ∈ ball (0 : Euc n) 1 := by
    rw [mem_ball_zero_iff, norm_smul, norm_eq_of_mem_sphere x₀, mul_one,
      Real.norm_of_nonneg hr.1]; exact hr.2
  have hx_norm : ‖x‖ = r := by
    rw [norm_smul, norm_eq_of_mem_sphere x₀, mul_one, Real.norm_of_nonneg hr.1]
  have hx_ne : ∀ t : sphere (0 : Euc n) 1, x ≠ (t : Euc n) := fun t h ↦ by
    have := congrArg norm h; rw [hx_norm, norm_eq_of_mem_sphere t] at this; linarith [hr.2]
  have hnhd : tAlphaVecPoissonIntegral α f =ᶠ[𝓝 x]
      (tAlphaVecPoissonIntegral α g + fun y ↦ tAlphaPoissonIntegral α (fun _ ↦ 1) y • f x₀) := by
    filter_upwards [isOpen_ball.mem_nhds hx_ball] with y hy using
      tAlphaVecPoissonIntegral_eq_sub_add_const α hf_int x₀ hy
  obtain ⟨hfd_g, hint_D⟩ := hasFDerivAt_tAlphaVecPoissonIntegral α hg_int hx_ball
  obtain ⟨hP1_le, hP1_diff⟩ := hconst1 x hx_ball
  have hfd_c : HasFDerivAt (fun y ↦ tAlphaPoissonIntegral α (fun _ ↦ 1) y • f x₀)
      ((fderiv ℝ (tAlphaPoissonIntegral α (fun _ ↦ 1)) x).smulRight (f x₀)) x :=
    hP1_diff.hasFDerivAt.smul_const (f x₀)
  rw [hnhd.fderiv_eq, (hfd_g.add hfd_c).fderiv]
  have h1r_pos : 0 < 1 - r := sub_pos.mpr hr.2
  have h1_le_pow : (1 : ℝ) ≤ (1 - r) ^ (β - 1) := by
    calc (1 : ℝ) = (1 : ℝ) ^ (β - 1) := (Real.one_rpow (β - 1)).symm
      _ ≤ (1 - r) ^ (β - 1) :=
          Real.rpow_le_rpow_of_nonpos h1r_pos (by linarith [hr.1]) (by linarith)
  have hterm_c : ‖(fderiv ℝ (tAlphaPoissonIntegral α (fun _ ↦ 1)) x).smulRight (f x₀)‖ ≤
      C₁ * B * (1 - r) ^ (β - 1) := by
    rw [ContinuousLinearMap.norm_smulRight_apply]
    calc ‖fderiv ℝ (tAlphaPoissonIntegral α (fun _ ↦ 1)) x‖ * ‖f x₀‖
        ≤ C₁ * B := mul_le_mul hP1_le (hf_bdd x₀) (norm_nonneg _) hC₁.le
      _ ≤ C₁ * B * (1 - r) ^ (β - 1) := le_mul_of_one_le_right (mul_nonneg hC₁.le hB) h1_le_pow
  -- Bound the kernel-derivative integral using `norm_fderiv_tAlphaPoissonKernel_le` + `hJ1`, `hJ2`
  have h1r2_le : 1 - r ^ 2 ≤ 2 * (1 - r) := by nlinarith [hr.1, hr.2]
  have hpow_a : (1 - r ^ 2) ^ α ≤ (2 : ℝ) ^ α * (1 - r) ^ α := by
    rw [← Real.mul_rpow two_pos.le h1r_pos.le]
    exact Real.rpow_le_rpow (by nlinarith [hr.1, hr.2]) h1r2_le hα.le
  have hpow_a1 : (1 - r ^ 2) ^ (1 + α) ≤ (2 : ℝ) ^ (1 + α) * (1 - r) ^ (1 + α) := by
    rw [← Real.mul_rpow two_pos.le h1r_pos.le]
    exact Real.rpow_le_rpow (by nlinarith [hr.1, hr.2]) h1r2_le (by linarith)
  let c₁ := tAlphaNormConst n α * (2 * (1 + α) * (2 : ℝ) ^ α * (1 - r) ^ α * L₀)
  let c₂ := tAlphaNormConst n α * (((n : ℝ) + α) * (2 : ℝ) ^ (1 + α) * (1 - r) ^ (1 + α) * L₀)
  have hint_shift : ∀ γ : ℝ, Integrable (fun t : sphere (0 : Euc n) 1 ↦
      ‖(x₀ : Euc n) - (t : Euc n)‖ ^ β / ‖x - (t : Euc n)‖ ^ ((n : ℝ) + γ)) μ := fun γ ↦ by
    have hcont : Continuous (fun t : sphere (0 : Euc n) 1 ↦
        ‖(x₀ : Euc n) - (t : Euc n)‖ ^ β / ‖x - (t : Euc n)‖ ^ ((n : ℝ) + γ)) :=
      Continuous.div
        ((continuous_const.sub continuous_subtype_val).norm.rpow_const fun _ ↦ Or.inr hβ₀.le)
        ((continuous_const.sub continuous_subtype_val).norm.rpow_const fun t ↦
          Or.inl (norm_pos_iff.mpr (sub_ne_zero.mpr (hx_ne t))).ne')
        fun t ↦
          (Real.rpow_pos_of_pos (norm_pos_iff.mpr (sub_ne_zero.mpr (hx_ne t))) _).ne'
    exact integrableOn_univ.mp (hcont.continuousOn.integrableOn_compact isCompact_univ)
  have hpt_ker : ∀ t : sphere (0 : Euc n) 1,
      ‖(fderiv ℝ (fun z ↦ tAlphaPoissonKernel n α z (t : Euc n)) x).smulRight (g t)‖ ≤
        c₁ * (‖(x₀ : Euc n) - (t : Euc n)‖ ^ β / ‖x - (t : Euc n)‖ ^ ((n : ℝ) + α)) +
        c₂ * (‖(x₀ : Euc n) - (t : Euc n)‖ ^ β / ‖x - (t : Euc n)‖ ^ ((n : ℝ) + (α + 1))) := by
    intro t
    rw [ContinuousLinearMap.norm_smulRight_apply]
    have hkd := norm_fderiv_tAlphaPoissonKernel_le (by omega) hα hx_ball t
    rw [hx_norm] at hkd
    have hgt : ‖g t‖ ≤ L₀ * ‖(x₀ : Euc n) - (t : Euc n)‖ ^ β := by
      simpa only [g, norm_sub_rev] using hf_hol t
    have hxt_pos : 0 < ‖x - (t : Euc n)‖ := norm_pos_iff.mpr (sub_ne_zero.mpr (hx_ne t))
    have h1 : 2 * (1 + α) * (1 - r ^ 2) ^ α / ‖x - (t : Euc n)‖ ^ ((n : ℝ) + α) ≤
        2 * (1 + α) * ((2 : ℝ) ^ α * (1 - r) ^ α) / ‖x - (t : Euc n)‖ ^ ((n : ℝ) + α) := by
      gcongr
    have h2 : ((n : ℝ) + α) * (1 - r ^ 2) ^ (1 + α) / ‖x - (t : Euc n)‖ ^ ((n : ℝ) + α + 1) ≤
        ((n : ℝ) + α) * ((2 : ℝ) ^ (1 + α) * (1 - r) ^ (1 + α)) /
          ‖x - (t : Euc n)‖ ^ ((n : ℝ) + (α + 1)) := by
      rw [show (n : ℝ) + (α + 1) = (n : ℝ) + α + 1 by ring]; gcongr
    have hsum_le : ‖fderiv ℝ (fun z ↦ tAlphaPoissonKernel n α z (t : Euc n)) x‖ ≤
        tAlphaNormConst n α *
          (2 * (1 + α) * ((2 : ℝ) ^ α * (1 - r) ^ α) / ‖x - (t : Euc n)‖ ^ ((n : ℝ) + α) +
            ((n : ℝ) + α) * ((2 : ℝ) ^ (1 + α) * (1 - r) ^ (1 + α)) /
              ‖x - (t : Euc n)‖ ^ ((n : ℝ) + (α + 1))) :=
      hkd.trans (mul_le_mul_of_nonneg_left (add_le_add h1 h2) hc_pos.le)
    calc ‖fderiv ℝ (fun z ↦ tAlphaPoissonKernel n α z (t : Euc n)) x‖ * ‖g t‖
        ≤ (tAlphaNormConst n α *
            (2 * (1 + α) * ((2 : ℝ) ^ α * (1 - r) ^ α) / ‖x - (t : Euc n)‖ ^ ((n : ℝ) + α) +
              ((n : ℝ) + α) * ((2 : ℝ) ^ (1 + α) * (1 - r) ^ (1 + α)) /
                ‖x - (t : Euc n)‖ ^ ((n : ℝ) + (α + 1)))) *
          (L₀ * ‖(x₀ : Euc n) - (t : Euc n)‖ ^ β) :=
          mul_le_mul hsum_le hgt (norm_nonneg _) (by positivity)
      _ = c₁ * (‖(x₀ : Euc n) - (t : Euc n)‖ ^ β / ‖x - (t : Euc n)‖ ^ ((n : ℝ) + α)) +
          c₂ * (‖(x₀ : Euc n) - (t : Euc n)‖ ^ β / ‖x - (t : Euc n)‖ ^ ((n : ℝ) + (α + 1))) := by
          dsimp [c₁, c₂]; ring
  have hterm_g : ‖∫ t, (fderiv ℝ (fun z ↦ tAlphaPoissonKernel n α z (t : Euc n)) x).smulRight (g t)
      ∂μ‖ ≤ C_ker * L₀ * (1 - r) ^ (β - 1) := by
    have h1 := (hJ1 x₀ r hr).2
    have h2 := (hJ2 x₀ r hr).2
    calc ‖∫ t, (fderiv ℝ (fun z ↦ tAlphaPoissonKernel n α z (t : Euc n)) x).smulRight (g t) ∂μ‖
        ≤ ∫ t, ‖(fderiv ℝ (fun z ↦ tAlphaPoissonKernel n α z (t : Euc n)) x).smulRight (g t)‖ ∂μ :=
          norm_integral_le_integral_norm _
      _ ≤ ∫ t, (c₁ * (‖(x₀ : Euc n) - (t : Euc n)‖ ^ β / ‖x - (t : Euc n)‖ ^ ((n : ℝ) + α)) +
            c₂ * (‖(x₀ : Euc n) - (t : Euc n)‖ ^ β / ‖x - (t : Euc n)‖ ^ ((n : ℝ) + (α + 1)))) ∂μ :=
          integral_mono hint_D.norm
            (((hint_shift α).const_mul c₁).add ((hint_shift (α + 1)).const_mul c₂)) hpt_ker
      _ = c₁ * shiftedSpherePowerIntegral α β x₀ x +
            c₂ * shiftedSpherePowerIntegral (α + 1) β x₀ x := by
          rw [integral_add ((hint_shift α).const_mul c₁) ((hint_shift (α + 1)).const_mul c₂),
            integral_const_mul, integral_const_mul, shiftedSpherePowerIntegral_def,
            shiftedSpherePowerIntegral_def]
      _ = tAlphaNormConst n α * L₀ *
            (2 * (1 + α) * (2 : ℝ) ^ α * ((1 - r) ^ α * shiftedSpherePowerIntegral α β x₀ x) +
              ((n : ℝ) + α) * (2 : ℝ) ^ (1 + α) *
                ((1 - r) ^ (α + 1) * shiftedSpherePowerIntegral (α + 1) β x₀ x)) := by
          have h1a : (1 - r) ^ (1 + α) = (1 - r) ^ (α + 1) := by congr 1; ring
          dsimp [c₁, c₂]; rw [h1a]; ring
      _ ≤ tAlphaNormConst n α * L₀ *
            (2 * (1 + α) * (2 : ℝ) ^ α * (C₂ * (1 - r) ^ (β - 1)) +
              ((n : ℝ) + α) * (2 : ℝ) ^ (1 + α) * (C₃ * (1 - r) ^ (β - 1))) := by
          gcongr
      _ = C_ker * L₀ * (1 - r) ^ (β - 1) := by dsimp [C_ker]; ring
  calc ‖(∫ t, (fderiv ℝ (fun z ↦ tAlphaPoissonKernel n α z (t : Euc n)) x).smulRight (g t) ∂μ) +
          (fderiv ℝ (tAlphaPoissonIntegral α (fun _ ↦ 1)) x).smulRight (f x₀)‖
      ≤ C_ker * L₀ * (1 - r) ^ (β - 1) + C₁ * B * (1 - r) ^ (β - 1) :=
        (norm_add_le _ _).trans (add_le_add hterm_g hterm_c)
    _ ≤ max C₁ C_ker * (B + L₀) * (1 - r) ^ (β - 1) := by
        have hpow_nn : 0 ≤ (1 - r) ^ (β - 1) := Real.rpow_nonneg h1r_pos.le _
        have h1 : C₁ * B + C_ker * L₀ ≤ max C₁ C_ker * (B + L₀) := by
          nlinarith [le_max_left C₁ C_ker, le_max_right C₁ C_ker, hB, hL₀]
        nlinarith

/-- **$T_\alpha$-Poisson radial derivative bound (`S4`)**: for $n \ge 2$, $\alpha > 0$,
$0 < \beta \le 1$, and $f \in L^\infty(\mathbb{S}^{n-1}, \mathbb{R}^m)$ locally $\beta$-Hölder
at $x_0 \in \mathbb{S}^{n-1}$, there exists $C > 0$ such that
$\|D(P_\alpha[f])(r x_0)\| \le C (1 - r)^{\beta - 1}$ for every $r \in [0, 1)$. -/
theorem tAlphaVecPoissonIntegral_fderiv_le_of_local_holder {n m : ℕ} (hn : 2 ≤ n)
    {α β : ℝ} (hα : 0 < α) (hβ₀ : 0 < β) (hβ₁ : β ≤ 1)
    {f : sphere (0 : EuclideanSpace ℝ (Fin n)) 1 → EuclideanSpace ℝ (Fin m)}
    (hf_meas : AEStronglyMeasurable f (uniformSphereMeasure (EuclideanSpace ℝ (Fin n))))
    {B L δ : ℝ} (hB : 0 ≤ B) (hL : 0 ≤ L) (hδ : 0 < δ)
    (hf_bdd : ∀ t : sphere (0 : EuclideanSpace ℝ (Fin n)) 1, ‖f t‖ ≤ B)
    (x₀ : sphere (0 : EuclideanSpace ℝ (Fin n)) 1)
    (hf_hol : ∀ t : sphere (0 : EuclideanSpace ℝ (Fin n)) 1,
      ‖(t : EuclideanSpace ℝ (Fin n)) - (x₀ : EuclideanSpace ℝ (Fin n))‖ < δ →
        ‖f t - f x₀‖ ≤ L * ‖(t : EuclideanSpace ℝ (Fin n)) - (x₀ : EuclideanSpace ℝ (Fin n))‖ ^ β) :
    ∃ C > 0, ∀ r ∈ Ico (0 : ℝ) 1,
      ‖fderiv ℝ (tAlphaVecPoissonIntegral α f) (r • (x₀ : EuclideanSpace ℝ (Fin n)))‖ ≤
        C * (1 - r) ^ (β - 1) := by
  obtain ⟨C₀, hC₀, hbound⟩ :=
    tAlphaVecPoissonIntegral_fderiv_le_of_point_holder (m := m) hn hα hβ₀ hβ₁
  let L₀ := max L (2 * B / δ ^ β)
  have hL₀ : 0 ≤ L₀ := hL.trans (le_max_left _ _)
  refine ⟨C₀ * (B + L₀) + 1, by positivity, fun r hr ↦ ?_⟩
  have h1 := hbound f x₀ hB hL₀ hf_meas hf_bdd
    (holder_global_of_local_and_bdd hβ₀ hB hδ hf_bdd x₀ hf_hol) r hr
  have hpow_nn : 0 ≤ (1 - r) ^ (β - 1) := Real.rpow_nonneg (sub_nonneg.mpr hr.2.le) _
  nlinarith

/-- **$T_\alpha$-Poisson radial derivative bound for locally Lipschitz data (`S3`)**:
specializing `S4` to $\beta = 1$, $\|D(P_\alpha[f])(r x_0)\| \le C$ uniformly for
$r \in [0, 1)$. -/
theorem tAlphaVecPoissonIntegral_fderiv_le_of_local_lipschitz {n m : ℕ} (hn : 2 ≤ n)
    {α : ℝ} (hα : 0 < α)
    {f : sphere (0 : EuclideanSpace ℝ (Fin n)) 1 → EuclideanSpace ℝ (Fin m)}
    (hf_meas : AEStronglyMeasurable f (uniformSphereMeasure (EuclideanSpace ℝ (Fin n))))
    {B L δ : ℝ} (hB : 0 ≤ B) (hL : 0 ≤ L) (hδ : 0 < δ)
    (hf_bdd : ∀ t : sphere (0 : EuclideanSpace ℝ (Fin n)) 1, ‖f t‖ ≤ B)
    (x₀ : sphere (0 : EuclideanSpace ℝ (Fin n)) 1)
    (hf_lip : ∀ t : sphere (0 : EuclideanSpace ℝ (Fin n)) 1,
      ‖(t : EuclideanSpace ℝ (Fin n)) - (x₀ : EuclideanSpace ℝ (Fin n))‖ < δ →
        ‖f t - f x₀‖ ≤ L * ‖(t : EuclideanSpace ℝ (Fin n)) - (x₀ : EuclideanSpace ℝ (Fin n))‖) :
    ∃ C > 0, ∀ r ∈ Ico (0 : ℝ) 1,
      ‖fderiv ℝ (tAlphaVecPoissonIntegral α f) (r • (x₀ : EuclideanSpace ℝ (Fin n)))‖ ≤ C := by
  obtain ⟨C, hC, hbound⟩ := tAlphaVecPoissonIntegral_fderiv_le_of_local_holder hn hα zero_lt_one
    le_rfl hf_meas hB hL hδ hf_bdd x₀ (fun t ht ↦ by simpa using hf_lip t ht)
  refine ⟨C, hC, fun r hr ↦ ?_⟩
  simpa using hbound r hr

/-- **Global Lipschitz continuity of $T_\alpha$-Poisson mappings on $\mathbb{B}^n$**: for
$n \ge 2$, $\alpha > 0$, and any globally Lipschitz $f : \mathbb{S}^{n-1} \to \mathbb{R}^m$,
$P_\alpha[f]$ is globally Lipschitz on $\mathbb{B}^n$. -/
theorem tAlphaVecPoissonIntegral_lipschitzOnWith_ball {n m : ℕ} (hn : 2 ≤ n)
    {α : ℝ} (hα : 0 < α) {K : ℝ≥0}
    {f : sphere (0 : EuclideanSpace ℝ (Fin n)) 1 → EuclideanSpace ℝ (Fin m)}
    (hf : LipschitzWith K f) :
    ∃ L : ℝ≥0, LipschitzOnWith L (tAlphaVecPoissonIntegral α f)
      (ball (0 : EuclideanSpace ℝ (Fin n)) 1) := by
  cases n with
  | zero => omega
  | succ k =>
    obtain ⟨C₀, hC₀, hbound⟩ := tAlphaVecPoissonIntegral_fderiv_le_of_point_holder (n := k + 1)
      (m := m) hn hα zero_lt_one le_rfl
    obtain ⟨B, hB⟩ := isCompact_univ.exists_bound_of_continuousOn hf.continuous.continuousOn
    let B₀ := max B 0
    have hB₀ : 0 ≤ B₀ := le_max_right _ _
    have hf_bdd : ∀ t : sphere (0 : Euc (k + 1)) 1, ‖f t‖ ≤ B₀ := fun t ↦
      (hB t (mem_univ t)).trans (le_max_left _ _)
    have hf_meas : AEStronglyMeasurable f (uniformSphereMeasure (Euc (k + 1))) :=
      hf.continuous.aestronglyMeasurable
    have hf_int : Integrable f (uniformSphereMeasure (Euc (k + 1))) :=
      Integrable.of_bound hf_meas B₀ (ae_of_all _ hf_bdd)
    let M : ℝ := C₀ * (B₀ + (K : ℝ))
    have hM_nn : 0 ≤ M := by positivity
    refine ⟨⟨M, hM_nn⟩, (convex_ball (0 : Euc (k + 1)) 1).lipschitzOnWith_of_nnNorm_fderiv_le
      (fun x hx ↦ tAlphaVecPoissonIntegral_differentiableAt α hf_int hx) fun x hx ↦ ?_⟩
    change ‖fderiv ℝ (tAlphaVecPoissonIntegral α f) x‖ ≤ M
    have hf_lip : ∀ (x₀ t : sphere (0 : Euc (k + 1)) 1),
        ‖f t - f x₀‖ ≤ (K : ℝ) * ‖(t : Euc (k + 1)) - (x₀ : Euc (k + 1))‖ ^ (1 : ℝ) := fun x₀ t ↦ by
      rw [Real.rpow_one, ← dist_eq_norm, ← dist_eq_norm]
      exact hf.dist_le_mul t x₀
    by_cases hx0 : x = 0
    · subst hx0
      have h := hbound f (unitLast (k + 1)) hB₀ K.coe_nonneg hf_meas hf_bdd
        (hf_lip (unitLast (k + 1))) 0 ⟨le_rfl, zero_lt_one⟩
      simpa [M] using h
    · have hxn : 0 < ‖x‖ := norm_pos_iff.mpr hx0
      let x₀ : sphere (0 : Euc (k + 1)) 1 := ⟨‖x‖⁻¹ • x, by
        rw [mem_sphere_zero_iff_norm, norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hxn.le),
          inv_mul_cancel₀ hxn.ne']⟩
      have hx_eq : ‖x‖ • (x₀ : Euc (k + 1)) = x := by
        dsimp [x₀]; rw [smul_smul, mul_inv_cancel₀ hxn.ne', one_smul]
      have h := hbound f x₀ hB₀ K.coe_nonneg hf_meas hf_bdd (hf_lip x₀) ‖x‖
        ⟨hxn.le, mem_ball_zero_iff.mp hx⟩
      simpa [hx_eq, M] using h

end Papers.arxiv_2410_01271
