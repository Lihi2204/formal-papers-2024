module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Félix del Teso, Julio D. Rossi, "Game
   theoretical asymptotic mean value properties for non-homogeneous p-Laplace problems",
   arXiv:2412.19410, https://arxiv.org/abs/2412.19410, DOI:
   https://doi.org/10.1007/s00526-025-03181-5. Original paper copyright (c) 2025 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/
public import «Papers».arxiv_2412_19410.Defs
public import TauCeti.Geometry.Euclidean.Volume.Sphere
import Mathlib.Analysis.Calculus.TaylorIntegral
import Mathlib.Analysis.InnerProductSpace.Projection.Reflection
import Mathlib.Analysis.InnerProductSpace.Trace
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Analysis.SpecialFunctions.SmoothTransition
import TauCeti.Analysis.Calculus.Taylor.Integral
import TauCeti.Geometry.Euclidean.Volume.Polar
import TauCeti.MeasureTheory.Group.Integral
import TauCeti.MeasureTheory.Integral.Average
import TauCeti.MeasureTheory.Integral.OddSymmetric
/-! # Base Taylor and Tug-of-War Asymptotic Expansions (`arXiv:2412.19410v1`)
Ball symmetry and second moments, gradient modulus expansions (`\eqref{eq:gradasexpsup_littleo}`,
`lem:asexp-gradmod`), normalized $p$-Laplacian tug-of-war expansions (`thm:MaPaRo10`,
`\eqref{eq:plapnasexp_littleo}`, `lem:asexp-plapnorm`) with viscosity characterization, and the
unscaled ball-subscript counterexample. -/
public section
noncomputable section
namespace Papers.arxiv_2412_19410
open Asymptotics Filter InnerProductSpace Laplacian MeasureTheory Metric Module Set TauCeti
  TauCeti.PDE Viscosity
open scoped ContDiff Gradient InnerProductSpace Pointwise Topology
local notation "Euc " d:max => EuclideanSpace ℝ (Fin d)
local notation "bvol(" x ", " r ")" => volume.restrict (ball x r)
local notation "gball(" d ", " p ", " x ", " r ")" => ball x (gammaParam d p * r)
local notation "gvol(" d ", " p ", " x ", " r ")" => bvol(x, gammaParam d p * r)
/-! ### Section 1: Ball Symmetry, Polar Homogeneity, and Exact Second Moments -/
theorem volume_ball_ne_zero {d : ℕ} (x : Euc d) {r : ℝ} (hr : 0 < r) :
    (volume : Measure (Euc d)) (ball x r) ≠ 0 :=
  isOpen_ball.measure_ne_zero volume (nonempty_ball.mpr hr)
private def euc1Equiv : Euc 1 ≃ₗᵢ[ℝ] ℝ where
  toLinearEquiv := (WithLp.linearEquiv 2 ℝ (Fin 1 → ℝ)).trans (LinearEquiv.funUnique (Fin 1) ℝ ℝ)
  norm_map' y := by simp [EuclideanSpace.norm_eq, Real.sqrt_sq_eq_abs]
theorem integrableOn_ball_continuous {d : ℕ} {x : Euc d} {r : ℝ} {f : Euc d → ℝ}
    (hf : Continuous f) : IntegrableOn f (ball x r) :=
  (hf.continuousOn.integrableOn_compact (isCompact_closedBall x r)).mono_set ball_subset_closedBall
theorem abs_setAverage_ball_le {d : ℕ} {x : Euc d} {r B : ℝ} (hr : 0 < r) {f : Euc d → ℝ}
    (hB : ∀ y ∈ ball x r, |f y| ≤ B) : |⨍ y in ball x r, f y| ≤ B := by
  have hv : 0 < volume.real (ball x r) :=
    ENNReal.toReal_pos (volume_ball_ne_zero x hr) measure_ball_lt_top.ne
  rw [← Real.norm_eq_abs, setAverage_eq, norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hv.le)]
  exact (mul_le_mul_of_nonneg_left (norm_setIntegral_le_of_norm_le_const measure_ball_lt_top
    fun y hy ↦ by simpa [Real.norm_eq_abs] using hB y hy) (inv_nonneg.mpr hv.le)).trans_eq
    (by rw [mul_comm B, inv_mul_cancel_left₀ hv.ne'])
theorem sSup_neg_fun {α : Type*} (f : α → ℝ) (s : Set α) :
    sSup ((fun y ↦ -f y) '' s) = -sInf (f '' s) := by
  rw [show (fun y ↦ -f y) '' s = -(f '' s) by ext; simp [Set.mem_neg, neg_eq_iff_eq_neg],
    Real.sSup_neg]
private lemma setAverage_preimage_mp {α β : Type*} [MeasurableSpace α] [MeasurableSpace β]
    {μ : Measure α} {ν : Measure β} (e : α ≃ᵐ β) (he : μ.map e = ν) (s : Set β) (f : β → ℝ) :
    (⨍ z in e ⁻¹' s, f (e z) ∂μ) = ⨍ y in s, f y ∂ν :=
  setAverage_comp_preimage_of_map_eq_smul (by rwa [one_smul]) one_ne_zero ENNReal.one_ne_top f s
theorem setAverage_ball_add_left {d : ℕ} (x : Euc d) (r : ℝ) (f : Euc d → ℝ) :
    ⨍ z in ball (0 : Euc d) r, f (x + z) = ⨍ y in ball x r, f y := by
  rw [← show MeasurableEquiv.addLeft x ⁻¹' ball x r = ball 0 r by ext z; simp [dist_eq_norm]]
  exact setAverage_preimage_mp _ (measurePreserving_add_left volume x).map_eq (ball x r) f
theorem setAverage_ball_zero_smul {d : ℕ} {r : ℝ} (hr : 0 < r) (f : Euc d → ℝ) :
    ⨍ z in ball (0 : Euc d) 1, f (r • z) = ⨍ y in ball (0 : Euc d) r, f y := by
  set e : Euc d ≃ᵐ Euc d := (Homeomorph.smulOfNeZero r hr.ne').toMeasurableEquiv
  have he : (volume : Measure (Euc d)).map e =
      ENNReal.ofReal (|r⁻¹| ^ finrank ℝ (Euc d)) • volume := by
    ext s _; rw [e.map_apply, smul_apply, smul_eq_mul, show e ⁻¹' s = r⁻¹ • s by
      ext z; exact (mem_inv_smul_set_iff₀ hr.ne' s z).symm, Measure.addHaar_smul, abs_pow]
  rw [← show e ⁻¹' ball (0 : Euc d) r = ball (0 : Euc d) 1 by
    ext z; simpa [e, norm_smul, Real.norm_of_nonneg hr.le] using mul_lt_iff_lt_one_right hr]
  exact setAverage_comp_preimage_of_map_eq_smul he (ENNReal.ofReal_pos.mpr
    (pow_pos (abs_pos.mpr (inv_ne_zero hr.ne')) _)).ne' ENNReal.ofReal_ne_top f (ball 0 r)
theorem setAverage_ball_zero_inner_eq_of_norm_eq {d : ℕ} {u v : Euc d} (huv : ‖u‖ = ‖v‖)
    (r : ℝ) (g : ℝ → ℝ) :
    ⨍ z in ball (0 : Euc d) r, g ⟪u, z⟫_ℝ = ⨍ z in ball (0 : Euc d) r, g ⟪v, z⟫_ℝ := by
  set R : Euc d ≃ₗᵢ[ℝ] Euc d := (ℝ ∙ (u - v))ᗮ.reflection
  have h1 := setAverage_preimage_mp R.toMeasurableEquiv R.measurePreserving.map_eq (ball 0 r)
    (fun z ↦ g ⟪v, z⟫_ℝ)
  rw [show R.toMeasurableEquiv ⁻¹' ball (0 : Euc d) r = ball 0 r by ext z; simp] at h1
  rw [← h1]; congr 1; ext z; change g ⟪u, z⟫_ℝ = g ⟪v, R z⟫_ℝ
  rw [← Submodule.reflection_sub huv, R.inner_map_eq_flip, Submodule.reflection_symm,
    Submodule.reflection_reflection]
theorem setAverage_ball_euc1 (r : ℝ) (f : ℝ → ℝ) :
    (⨍ y in ball (0 : Euc 1) r, f (y 0)) = ⨍ t in Ioo (-r) r, f t := by
  rw [← show euc1Equiv.toMeasurableEquiv ⁻¹' Ioo (-r) r = ball (0 : Euc 1) r by
    ext y; simp [euc1Equiv, EuclideanSpace.norm_eq, Real.sqrt_sq_eq_abs, abs_lt]]
  simpa [euc1Equiv] using setAverage_preimage_mp
    euc1Equiv.toMeasurableEquiv euc1Equiv.measurePreserving.map_eq (Ioo (-r) r) f
private lemma sphere_hausdorff_pos {d : ℕ} (hd : 0 < d) :
    0 < (μHE[d - 1] : Measure (Euc d)).real (sphere (0 : Euc d) 1) := by
  obtain ⟨n, rfl⟩ := Nat.exists_eq_add_one.mpr hd
  rw [Nat.add_sub_cancel, measureReal_def,
    euclideanHausdorffMeasure_sphere_eq_ofReal_roundSphereVolume finrank_euclideanSpace_fin,
    ENNReal.toReal_ofReal (roundSphereVolume_pos n).le]
  exact roundSphereVolume_pos n
theorem setAverage_ball_zero_homogeneous {d : ℕ} (hd : 0 < d) {p r : ℝ} (hp : 0 ≤ p)
    (hr : 0 < r) {g : Euc d → ℝ} (hg : Continuous g)
    (hhom : ∀ s > 0, ∀ u : Euc d, g (s • u) = s ^ p * g u) : ⨍ z in ball (0 : Euc d) r, g z =
      ((d : ℝ) / ((d : ℝ) + p)) * r ^ p * (⨍ u in sphere (0 : Euc d) 1, g u ∂μHE[d - 1]) := by
  have : Nonempty (Fin d) := Fin.pos_iff_nonempty.mp hd
  have hint {q : ℝ} (hq : 0 ≤ q) {f : Euc d → ℝ} (hf : Continuous f)
      (hfhom : ∀ s > 0, ∀ u : Euc d, f (s • u) = s ^ q * f u) : ∫ z in ball (0 : Euc d) r, f z =
        (r ^ ((d : ℝ) + q) / ((d : ℝ) + q)) * ∫ u in sphere (0 : Euc d) 1, f u ∂μHE[d - 1] := by
    rw [setIntegral_ball_eq_integral_Ioo_setIntegral_sphere (0 : Euc d) r
      (integrableOn_ball_continuous hf), finrank_euclideanSpace_fin]
    have hsphere : ∀ s ∈ Ioo (0 : ℝ) r, ∫ y in sphere (0 : Euc d) s, f y ∂μHE[d - 1] =
        s ^ ((d : ℝ) + q - 1) * ∫ u in sphere (0 : Euc d) 1, f u ∂μHE[d - 1] := fun s hs ↦ by
      rw [setIntegral_sphere_eq_smul_setIntegral_sphere_zero_one (d - 1) 0 hs.1 f, smul_eq_mul,
        show ∫ u in sphere (0 : Euc d) 1, f (0 + s • u) ∂μHE[d - 1] =
          s ^ q * ∫ u in sphere (0 : Euc d) 1, f u ∂μHE[d - 1] by
          simp_rw [zero_add, hfhom s hs.1]; exact integral_const_mul _ _, ← mul_assoc,
        ← Real.rpow_natCast s (d - 1), ← Real.rpow_add hs.1, Nat.cast_sub hd, Nat.cast_one]
      congr 2; ring
    have hexp : -1 < (d : ℝ) + q - 1 := by linarith [show (1 : ℝ) ≤ (d : ℝ) by exact_mod_cast hd]
    rw [setIntegral_congr_fun measurableSet_Ioo hsphere, integral_mul_const,
      ← integral_Ioc_eq_integral_Ioo, ← intervalIntegral.integral_of_le hr.le,
      integral_rpow (Or.inl hexp), Real.zero_rpow (by linarith), sub_zero, sub_add_cancel]
  have hS := sphere_hausdorff_pos hd; have : 0 < (d : ℝ) := Nat.cast_pos.mpr hd
  have : 0 < r ^ (d : ℝ) := Real.rpow_pos_of_pos hr _; have : 0 < (d : ℝ) + p := by linarith
  rw [setAverage_eq, setAverage_eq, smul_eq_mul, smul_eq_mul, hint hp hg hhom,
    show volume.real (ball (0 : Euc d) r) = (r ^ (d : ℝ) / (d : ℝ)) *
      (μHE[d - 1] : Measure (Euc d)).real (sphere (0 : Euc d) 1) by
      simpa [setIntegral_const, smul_eq_mul] using
        hint le_rfl (f := fun _ ↦ (1 : ℝ)) continuous_const fun s _ _ ↦ by simp,
    Real.rpow_add hr]; field_simp
/-- Odd functions on $B_r(0)$ have vanishing ball average. -/
theorem setAverage_ball_odd_eq_zero {d : ℕ} {r : ℝ} {g : Euc d → ℝ}
    (hodd : ∀ z ∈ ball (0 : Euc d) r, g (-z) = -g z) : ⨍ z in ball (0 : Euc d) r, g z = 0 := by
  rw [setAverage_eq, ← integral_indicator measurableSet_ball, MeasureTheory.integral_eq_zero_of_odd
    fun z ↦ by
      by_cases hz : z ∈ ball (0 : Euc d) r
      · rw [indicator_of_mem (by simpa [mem_ball_zero_iff] using hz),
          indicator_of_mem hz, hodd z hz]
      · rw [indicator_of_notMem fun h ↦ hz (by simpa [mem_ball_zero_iff] using h),
          indicator_of_notMem hz, neg_zero], smul_zero]
/-- Linear inner-product displacements have vanishing average on any Euclidean ball $B_r(x)$. -/
theorem setAverage_ball_inner_sub_eq_zero {d : ℕ} (v x : Euc d) (r : ℝ) :
    ⨍ y in ball x r, ⟪v, y - x⟫_ℝ = 0 := by
  rw [← setAverage_ball_add_left x r]; simp only [add_sub_cancel_left]
  exact setAverage_ball_odd_eq_zero fun z _ ↦ inner_neg_right v z
/-- Exact second radial moment $\fint_{B_r(0)} \|z\|^2\,\mathrm{d}z = \frac{d}{d + 2} r^2$. -/
theorem setAverage_ball_norm_sq {d : ℕ} (hd : 0 < d) {r : ℝ} (hr : 0 < r) :
    ⨍ z in ball (0 : Euc d) r, ‖z‖ ^ 2 = ((d : ℝ) / ((d : ℝ) + 2)) * r ^ 2 := by
  have hp := sphere_hausdorff_pos hd
  rw [setAverage_ball_zero_homogeneous hd (p := 2) zero_le_two hr (g := fun z ↦ ‖z‖ ^ 2)
      (continuous_norm.pow 2) fun s hs u ↦ by
        rw [norm_smul, Real.norm_of_nonneg hs.le, mul_pow, Real.rpow_two],
    setAverage_congr_fun (g := fun _ ↦ (1 : ℝ)) isClosed_sphere.measurableSet
      (.of_forall fun u hu ↦ by rw [mem_sphere_zero_iff_norm.mp hu, one_pow]),
    setAverage_const (fun h0 ↦ by simp [measureReal_def, h0] at hp)
      (fun ht ↦ by simp [measureReal_def, ht] at hp), Real.rpow_two, mul_one]
theorem setAverage_ball_zero_inner_sq {d : ℕ} (hd : 0 < d) {r : ℝ} (hr : 0 < r) (w : Euc d) :
    ⨍ z in ball (0 : Euc d) r, ⟪w, z⟫_ℝ ^ 2 = (r ^ 2 / ((d : ℝ) + 2)) * ‖w‖ ^ 2 := by
  rcases eq_or_ne w 0 with rfl | hw; · simp
  set b := EuclideanSpace.basisFun (Fin d) ℝ; set i₀ : Fin d := ⟨0, hd⟩
  have hn : 0 < ‖w‖ := norm_pos_iff.mpr hw; set u : Euc d := ‖w‖⁻¹ • w
  have hu : ‖u‖ = 1 := by simp [u, norm_smul, hn.ne']
  have hbi₀ : ‖b i₀‖ = 1 := b.orthonormal.1 i₀
  have havg : (d : ℝ) * ⨍ z in ball (0 : Euc d) r, ⟪b i₀, z⟫_ℝ ^ 2 =
      ((d : ℝ) / ((d : ℝ) + 2)) * r ^ 2 := by
    rw [← setAverage_ball_norm_sq hd hr]; simp_rw [← b.sum_sq_inner_right]
    rw [setAverage_fun_finsetSum (f := fun i (z : Euc d) ↦ ⟪b i, z⟫_ℝ ^ 2) fun i _ ↦
      integrableOn_ball_continuous (((innerSL ℝ (b i)).continuous).pow 2)]
    simp [fun i ↦ setAverage_ball_zero_inner_eq_of_norm_eq ((b.orthonormal.1 i).trans hbi₀.symm)
      r (· ^ 2)]
  have hd0 : (d : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hd.ne'
  have hunit : ⨍ z in ball (0 : Euc d) r, ⟪u, z⟫_ℝ ^ 2 = r ^ 2 / ((d : ℝ) + 2) := by
    rw [setAverage_ball_zero_inner_eq_of_norm_eq (hu.trans hbi₀.symm) r (· ^ 2)]
    field_simp at havg ⊢; linarith
  simp_rw [show ∀ z : Euc d, ⟪w, z⟫_ℝ ^ 2 = ‖w‖ ^ 2 * ⟪u, z⟫_ℝ ^ 2 from fun z ↦ by
    simp only [u, real_inner_smul_left]; field_simp [hn.ne']]
  rw [average_const_mul, hunit]; ring
theorem inner_apply_eq_sum_basis {d : ℕ} (H : Euc d →L[ℝ] Euc d) (z : Euc d) :
    ⟪H z, z⟫_ℝ = ∑ i : Fin d, ⟪EuclideanSpace.basisFun (Fin d) ℝ i, z⟫_ℝ *
      ⟪H (EuclideanSpace.basisFun (Fin d) ℝ i), z⟫_ℝ := by
  set b := EuclideanSpace.basisFun (Fin d) ℝ
  calc ⟪H z, z⟫_ℝ = ⟪H (∑ i, b.repr z i • b i), z⟫_ℝ := by rw [b.sum_repr]
    _ = ∑ i, ⟪b i, z⟫_ℝ * ⟪H (b i), z⟫_ℝ := by
        rw [map_sum]; simp only [b.repr_apply_apply, map_smul, sum_inner, real_inner_smul_left]
/-- Average of a quadratic form $\fint_{B_r(x)} \langle H(y - x), y - x \rangle\,\mathrm{d}y =
\frac{r^2}{d + 2}\,\mathrm{tr}(H)$. -/
theorem setAverage_ball_quadForm_eq_trace {d : ℕ} (hd : 0 < d) {r : ℝ} (hr : 0 < r) (x : Euc d)
    (H : Euc d →L[ℝ] Euc d) : ⨍ y in ball x r, ⟪H (y - x), y - x⟫_ℝ =
      (r ^ 2 / ((d : ℝ) + 2)) * LinearMap.trace ℝ (Euc d) (H : Euc d →ₗ[ℝ] Euc d) := by
  have hmul (u v : Euc d) : ⨍ z in ball (0 : Euc d) r, ⟪u, z⟫_ℝ * ⟪v, z⟫_ℝ =
      (r ^ 2 / ((d : ℝ) + 2)) * ⟪u, v⟫_ℝ := by
    have hi (w : Euc d) : IntegrableOn (fun z : Euc d ↦ ⟪w, z⟫_ℝ ^ 2) (ball 0 r) :=
      integrableOn_ball_continuous (((innerSL ℝ w).continuous).pow 2)
    simp_rw [show ∀ z : Euc d, ⟪u, z⟫_ℝ * ⟪v, z⟫_ℝ =
      (1 / 4 : ℝ) * (⟪u + v, z⟫_ℝ ^ 2 - ⟪u - v, z⟫_ℝ ^ 2) from fun z ↦ by
        rw [inner_add_left, inner_sub_left]; ring]
    rw [average_const_mul, setAverage_fun_sub (hi _) (hi _), setAverage_ball_zero_inner_sq hd hr,
      setAverage_ball_zero_inner_sq hd hr, norm_add_sq_real, norm_sub_sq_real]; ring
  rw [← setAverage_ball_add_left x r]; simp only [add_sub_cancel_left]
  set b := EuclideanSpace.basisFun (Fin d) ℝ; simp_rw [inner_apply_eq_sum_basis H]
  rw [setAverage_fun_finsetSum (f := fun i (z : Euc d) ↦ ⟪b i, z⟫_ℝ * ⟪H (b i), z⟫_ℝ) fun i _ ↦
    integrableOn_ball_continuous
      (((innerSL ℝ (b i)).continuous).mul ((innerSL ℝ (H (b i))).continuous))]
  simp_rw [hmul, ← Finset.mul_sum, LinearMap.trace_eq_sum_inner _ b, ContinuousLinearMap.coe_coe]
/-! ### Section 2: Derivative Supremum Norms, Taylor Bounds, and Gradient Modulus Expansions -/
/-- Supremum norm $\|D^k \varphi\|_{L^\infty(B_\rho(x))}$ on $B_\rho(x)$. -/
def supNormFDeriv {d : ℕ} (k : ℕ) (φ : Euc d → ℝ) (x : Euc d) (ρ : ℝ) : ℝ :=
  sSup ((fun y ↦ ‖iteratedFDeriv ℝ k φ y‖) '' ball x ρ)
theorem supNormFDeriv_def {d : ℕ} (k : ℕ) (φ : Euc d → ℝ) (x : Euc d) (ρ : ℝ) :
    supNormFDeriv k φ x ρ = sSup ((fun y ↦ ‖iteratedFDeriv ℝ k φ y‖) '' ball x ρ) := by rfl
@[simp] theorem supNormFDeriv_neg {d : ℕ} (k : ℕ) (φ : Euc d → ℝ) (x : Euc d) (ρ : ℝ) :
    supNormFDeriv k (-φ) x ρ = supNormFDeriv k φ x ρ := by
  simp only [supNormFDeriv_def]; congr 1; ext v; simp [iteratedFDeriv_neg_apply]
theorem bddAbove_supNormFDeriv {d k : ℕ} {φ : Euc d → ℝ} {x : Euc d} {ρ R : ℝ}
    (hρ : 0 < ρ) (hρR : ρ < R) (hφ : ContDiffOn ℝ k φ (ball x R)) :
    BddAbove ((fun y ↦ ‖iteratedFDeriv ℝ k φ y‖) '' ball x ρ) ∧ 0 ≤ supNormFDeriv k φ x ρ ∧
      ∀ y ∈ ball x ρ, ‖iteratedFDeriv ℝ k φ y‖ ≤ supNormFDeriv k φ x ρ := by
  obtain ⟨B, hB⟩ := (isCompact_closedBall x ρ).bddAbove_image
    (((ContinuousOn.continuousOn_iteratedFDeriv hφ isOpen_ball le_rfl).norm).mono
      (closedBall_subset_ball hρR))
  have hbdd : BddAbove ((fun y ↦ ‖iteratedFDeriv ℝ k φ y‖) '' ball x ρ) :=
    ⟨B, fun _ ⟨y, hy, h⟩ ↦ h ▸ hB ⟨y, ball_subset_closedBall hy, rfl⟩⟩
  have hle : ∀ y ∈ ball x ρ, ‖iteratedFDeriv ℝ k φ y‖ ≤ supNormFDeriv k φ x ρ :=
    fun y hy ↦ le_csSup hbdd ⟨y, hy, rfl⟩
  exact ⟨hbdd, (norm_nonneg _).trans (hle x (mem_ball_self hρ)), hle⟩
theorem supNormFDeriv_mono {d k : ℕ} {φ : Euc d → ℝ} {x : Euc d} {ρ₁ ρ₂ R : ℝ}
    (hρ₁ : 0 < ρ₁) (hρ₁₂ : ρ₁ ≤ ρ₂) (hρ₂R : ρ₂ < R) (hφ : ContDiffOn ℝ k φ (ball x R)) :
    supNormFDeriv k φ x ρ₁ ≤ supNormFDeriv k φ x ρ₂ :=
  csSup_le ((nonempty_ball.mpr hρ₁).image _) fun _ ⟨y, hy, h⟩ ↦
    h ▸ (bddAbove_supNormFDeriv (hρ₁.trans_le hρ₁₂) hρ₂R hφ).2.2 y (ball_subset_ball hρ₁₂ hy)
private lemma abs_sub_taylorSum_le {d : ℕ} (n : ℕ) {φ : Euc d → ℝ} {x z : Euc d} {M : ℝ}
    (hφ : ∀ t ∈ Icc (0 : ℝ) 1, ContDiffAt ℝ (n + 1) φ (x + t • z))
    (hM : ∀ t ∈ Icc (0 : ℝ) 1, ‖iteratedFDeriv ℝ (n + 1) φ (x + t • z)‖ ≤ M) :
    |φ (x + z) - ∑ k ∈ Finset.range (n + 1), (k.factorial : ℝ)⁻¹ *
      iteratedFDeriv ℝ k φ x (fun _ ↦ z)| ≤ ((n + 1).factorial : ℝ)⁻¹ * M * ‖z‖ ^ (n + 1) := by
  have hbd : ‖∫ t in (0 : ℝ)..1, (1 - t) ^ n * iteratedFDeriv ℝ (n + 1) φ (x + t • z) (fun _ ↦ z)‖ ≤
      ∫ t in (0 : ℝ)..1, (1 - t) ^ n * (M * ‖z‖ ^ (n + 1)) := by
    refine intervalIntegral.norm_integral_le_of_norm_le zero_le_one (.of_forall fun t ht ↦ ?_)
      ((((continuous_const.sub continuous_id).pow n).mul continuous_const).intervalIntegrable 0 1)
    rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (pow_nonneg (sub_nonneg.mpr ht.2) n),
      ← Real.norm_eq_abs]
    exact mul_le_mul_of_nonneg_left ((ContinuousMultilinearMap.le_opNorm _ _).trans (by
      simpa using mul_le_mul_of_nonneg_right (hM t ⟨ht.1.le, ht.2⟩) (pow_nonneg (norm_nonneg z) _)))
      (pow_nonneg (sub_nonneg.mpr ht.2) n)
  rw [show φ (x + z) - ∑ k ∈ Finset.range (n + 1), (k.factorial : ℝ)⁻¹ *
        iteratedFDeriv ℝ k φ x (fun _ ↦ z) = (n.factorial : ℝ)⁻¹ *
      ∫ t in (0 : ℝ)..1, (1 - t) ^ n * iteratedFDeriv ℝ (n + 1) φ (x + t • z) (fun _ ↦ z) by
      simpa [smul_eq_mul] using
        sub_eq_iff_eq_add'.mpr (map_add_eq_sum_add_integral_iteratedFDeriv hφ),
    abs_mul, abs_of_nonneg (by positivity : 0 ≤ (n.factorial : ℝ)⁻¹), ← Real.norm_eq_abs]
  exact (mul_le_mul_of_nonneg_left hbd (by positivity)).trans_eq (by
    rw [intervalIntegral.integral_mul_const,
      show ∫ t in (0 : ℝ)..1, (1 - t) ^ n = ((n + 1 : ℕ) : ℝ)⁻¹ by
        rw [intervalIntegral.integral_comp_sub_left (fun t : ℝ ↦ t ^ n) 1, sub_zero, sub_self,
          integral_pow]; simp, Nat.factorial_succ, Nat.cast_mul, mul_inv]; ring)
theorem taylor_ball_bound {d : ℕ} (n : ℕ) {φ : Euc d → ℝ} {x : Euc d} {ρ R : ℝ}
    (hρ : 0 < ρ) (hρR : ρ < R) (hφ : ContDiffOn ℝ (n + 1) φ (ball x R)) {z : Euc d}
    (hz : z ∈ ball (0 : Euc d) ρ) :
    |φ (x + z) - ∑ k ∈ Finset.range (n + 1), (k.factorial : ℝ)⁻¹ *
      iteratedFDeriv ℝ k φ x (fun _ ↦ z)| ≤
      ((n + 1).factorial : ℝ)⁻¹ * supNormFDeriv (n + 1) φ x ρ * ‖z‖ ^ (n + 1) := by
  have hseg : ∀ t ∈ Icc (0 : ℝ) 1, x + t • z ∈ ball x ρ := fun t ht ↦ by
    rw [mem_ball_iff_norm, add_sub_cancel_left, norm_smul, Real.norm_of_nonneg ht.1]
    exact (mul_le_of_le_one_left (norm_nonneg z) ht.2).trans_lt (mem_ball_zero_iff.mp hz)
  exact abs_sub_taylorSum_le n (fun t ht ↦ hφ.contDiffAt (isOpen_ball.mem_nhds
    (ball_subset_ball hρR.le (hseg t ht))))
    fun t ht ↦ (bddAbove_supNormFDeriv hρ hρR hφ).2.2 _ (hseg t ht)
theorem contDiffAt_two_taylor_littleO {d : ℕ} {φ : Euc d → ℝ} {x : Euc d}
    (hφ : ContDiffAt ℝ 2 φ x) {ε : ℝ} (hε : 0 < ε) : ∀ᶠ y in 𝓝 x, |φ y - (φ x + ⟪∇ φ x, y - x⟫_ℝ +
      (1 / 2 : ℝ) * ⟪hessianOperator φ x (y - x), y - x⟫_ℝ)| ≤ ε * ‖y - x‖ ^ 2 := by
  have hup := (mem_upperSemijet_iff.mp (mem_upperSemijet_of_touchesFromAboveOn (Ω := univ) hφ
    (touchesFromAboveOn_iff.mpr ⟨mem_univ x, rfl, .of_forall fun _ ↦ le_rfl⟩))).2.2 ε hε
  have hlo := (mem_lowerSemijet_iff.mp (mem_lowerSemijet_of_touchesFromBelowOn (Ω := univ) hφ
    (touchesFromBelowOn_iff.mpr ⟨mem_univ x, rfl, .of_forall fun _ ↦ le_rfl⟩))).2.2 ε hε
  rw [nhdsWithin_univ] at hup hlo
  filter_upwards [hup, hlo] with y hu hl using abs_le.mpr ⟨by linarith, by linarith⟩
private lemma abs_sup_ball_sub_grad_le_of_rem {d : ℕ} {φ : Euc d → ℝ} {x : Euc d} {r rem : ℝ}
    (hr : 0 < r) (hrem : ∀ y ∈ ball x r, |φ y - (φ x + ⟪∇ φ x, y - x⟫_ℝ)| ≤ rem) :
    |sSup (φ '' ball x r) - φ x - r * ‖∇ φ x‖| ≤ rem := by
  set g := ∇ φ x
  have hhi : ∀ y ∈ ball x r, φ y ≤ φ x + r * ‖g‖ + rem := fun y hy ↦ by
    have hin : ⟪g, y - x⟫_ℝ ≤ r * ‖g‖ := (real_inner_le_norm g (y - x)).trans
      ((mul_comm ‖g‖ _).le.trans (mul_le_mul_of_nonneg_right (mem_ball_iff_norm.mp hy).le
        (norm_nonneg g)))
    linarith [(abs_le.mp (hrem y hy)).2]
  have hbdd : BddAbove (φ '' ball x r) := ⟨_, fun _ ⟨y, hy, h⟩ ↦ h ▸ hhi y hy⟩
  refine abs_le.mpr ⟨?_,
    by linarith [csSup_le ((nonempty_ball.mpr hr).image φ) fun _ ⟨y, hy, h⟩ ↦ h ▸ hhi y hy]⟩
  rcases eq_or_ne g 0 with hg0 | hg
  · have hremx := hrem x (mem_ball_self hr)
    simp only [hg0, sub_self, inner_zero_right, add_zero, norm_zero, mul_zero, sub_zero] at hremx ⊢
    linarith [(abs_le.mp hremx).1, le_csSup hbdd (mem_image_of_mem φ (mem_ball_self hr))]
  · have hgn : 0 < ‖g‖ := norm_pos_iff.mpr hg
    have hc : Continuous fun θ : ℝ ↦ -rem - θ * r * ‖g‖ := by fun_prop
    refine le_of_tendsto (by simpa using (hc.tendsto 0).mono_left nhdsWithin_le_nhds)
      (eventually_of_mem (Ioo_mem_nhdsGT one_pos) fun θ hθ ↦ ?_)
    set y : Euc d := x + ((1 - θ) * r) • (‖g‖⁻¹ • g)
    have hy : y ∈ ball x r := by
      rw [mem_ball_iff_norm, add_sub_cancel_left, norm_smul, norm_smul,
        Real.norm_of_nonneg (by nlinarith [hθ.2]), Real.norm_eq_abs, abs_inv, abs_norm,
        inv_mul_cancel₀ hgn.ne', mul_one]; nlinarith [hθ.1]
    have hin : ⟪g, y - x⟫_ℝ = (1 - θ) * r * ‖g‖ := by
      rw [add_sub_cancel_left, real_inner_smul_right, real_inner_smul_right,
        real_inner_self_eq_norm_sq]; field_simp [hgn.ne']
    linarith [(abs_le.mp (hrem y hy)).1, hin, le_csSup hbdd (mem_image_of_mem φ hy)]
/-- Pointwise $C^2$ gradient modulus expansion (`\eqref{eq:gradasexpsup_littleo}`, L918). -/
theorem sup_ball_sub_isLittleO_grad_of_contDiffAt {d : ℕ} {x : Euc d} {φ : Euc d → ℝ}
    (hφ : ContDiffAt ℝ 2 φ x) :
    (fun r : ℝ ↦ sSup (φ '' ball x r) - φ x - r * ‖∇ φ x‖) =o[𝓝[>] 0] id := by
  rw [isLittleO_iff]; intro ε hε
  obtain ⟨δ, hδ, hball⟩ := Metric.eventually_nhds_iff.mp
    ((hasGradientAt_iff_isLittleO.mp (hφ.differentiableAt (by norm_num)).hasGradientAt).bound hε)
  filter_upwards [Ioo_mem_nhdsGT hδ] with r hr
  rw [Real.norm_eq_abs, id_eq, Real.norm_of_nonneg hr.1.le]
  refine abs_sup_ball_sub_grad_le_of_rem hr.1 fun y hy ↦ ?_
  have h1 := hball ((mem_ball.mp hy).trans hr.2)
  rw [Real.norm_eq_abs, show φ y - φ x - ⟪∇ φ x, y - x⟫_ℝ = φ y - (φ x + ⟪∇ φ x, y - x⟫_ℝ) by ring]
    at h1
  exact h1.trans (mul_le_mul_of_nonneg_left (mem_ball_iff_norm.mp hy).le hε.le)
/-- Dual infimum $C^2$ gradient modulus expansion under `ContDiffAt ℝ 2 φ x`. -/
theorem inf_ball_sub_isLittleO_grad_of_contDiffAt {d : ℕ} {x : Euc d} {φ : Euc d → ℝ}
    (hφ : ContDiffAt ℝ 2 φ x) :
    (fun r : ℝ ↦ sInf (φ '' ball x r) - φ x + r * ‖∇ φ x‖) =o[𝓝[>] 0] id :=
  (sup_ball_sub_isLittleO_grad_of_contDiffAt hφ.neg).neg_left.congr_left fun r ↦ by
    rw [sSup_neg_fun, show ∇ (fun x ↦ -φ x) x = -∇ φ x from TauCeti.gradient_neg, norm_neg]; ring
/-- **$C^2$ little-$o$ gradient modulus expansion** (`\eqref{eq:gradasexpsup_littleo}`, L918). -/
theorem sup_ball_sub_isLittleO_grad {d : ℕ} {R : ℝ} (hR : 0 < R) (x : Euc d) {φ : Euc d → ℝ}
    (hφ : ContDiffOn ℝ 2 φ (ball x R)) :
    (fun r : ℝ ↦ sSup (φ '' ball x r) - φ x - r * ‖∇ φ x‖) =o[𝓝[>] 0] id :=
  sup_ball_sub_isLittleO_grad_of_contDiffAt (hφ.contDiffAt (ball_mem_nhds x hR))
/-- **Dual $C^2$ little-$o$ infimum gradient modulus expansion** (L918). -/
theorem inf_ball_sub_isLittleO_grad {d : ℕ} {R : ℝ} (hR : 0 < R) (x : Euc d) {φ : Euc d → ℝ}
    (hφ : ContDiffOn ℝ 2 φ (ball x R)) :
    (fun r : ℝ ↦ sInf (φ '' ball x r) - φ x + r * ‖∇ φ x‖) =o[𝓝[>] 0] id :=
  inf_ball_sub_isLittleO_grad_of_contDiffAt (hφ.contDiffAt (ball_mem_nhds x hR))
/-- Quantitative $C^2$ gradient modulus bound on $B_r(x)$ for $r \in (0, R/2)$. -/
theorem abs_sup_ball_sub_grad_le_of_contDiffOn_two {d : ℕ} {R : ℝ} (hR : 0 < R) (x : Euc d)
    {φ : Euc d → ℝ} (hφ : ContDiffOn ℝ 2 φ (ball x R)) {r : ℝ} (hr : r ∈ Ioo 0 (R / 2)) :
    |sSup (φ '' ball x r) - φ x - r * ‖∇ φ x‖| ≤
      (1 / 2 : ℝ) * supNormFDeriv 2 φ x (R / 2) * r ^ 2 := by
  have hb := bddAbove_supNormFDeriv (half_pos hR) (half_lt_self hR) hφ
  refine abs_sup_ball_sub_grad_le_of_rem hr.1 fun y hy ↦ ?_
  have ht := taylor_ball_bound 1 (half_pos hR) (half_lt_self hR) hφ
    (z := y - x) (mem_ball_zero_iff.mpr ((mem_ball_iff_norm.mp hy).trans hr.2))
  simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, zero_add,
    iteratedFDeriv_zero_apply, iteratedFDeriv_one_apply, Nat.factorial_zero, Nat.factorial_one,
    Nat.cast_one, inv_one, one_mul, add_sub_cancel, ← toDual_gradient, toDual_apply_apply] at ht
  rw [show ((1 + 1 : ℕ).factorial : ℝ)⁻¹ = 1 / 2 by norm_num, show (1 + 1 : ℕ) = 2 from rfl] at ht
  exact ht.trans (mul_le_mul_of_nonneg_left
    (pow_le_pow_left₀ (norm_nonneg _) (mem_ball_iff_norm.mp hy).le 2) (by positivity [hb.2.1]))
/-- Dual quantitative $C^2$ infimum gradient modulus bound on $B_r(x)$ for $r \in (0, R/2)$. -/
theorem abs_inf_ball_sub_grad_le_of_contDiffOn_two {d : ℕ} {R : ℝ} (hR : 0 < R) (x : Euc d)
    {φ : Euc d → ℝ} (hφ : ContDiffOn ℝ 2 φ (ball x R)) {r : ℝ} (hr : r ∈ Ioo 0 (R / 2)) :
    |sInf (φ '' ball x r) - φ x + r * ‖∇ φ x‖| ≤
      (1 / 2 : ℝ) * supNormFDeriv 2 φ x (R / 2) * r ^ 2 := by
  have h := abs_sup_ball_sub_grad_le_of_contDiffOn_two hR x hφ.neg hr
  change |sSup ((fun y ↦ -φ y) '' ball x r) - -φ x - r * ‖∇ (-φ) x‖| ≤
    (1 / 2 : ℝ) * supNormFDeriv 2 (-φ) x (R / 2) * r ^ 2 at h
  rwa [sSup_neg_fun, TauCeti.gradient_neg, norm_neg, supNormFDeriv_neg,
    show -sInf (φ '' ball x r) - -φ x - r * ‖∇ φ x‖ =
      -(sInf (φ '' ball x r) - φ x + r * ‖∇ φ x‖) by ring, abs_neg] at h
/-- **Lemma 3.5** (`\label{lem:asexp-gradmod}`, `main.tex` L1029–1039): quantitative gradient
modulus expansion with explicit universal constant $K = 1 / 2 > 0$. -/
theorem abs_sup_ball_sub_grad_le {d : ℕ} {R : ℝ} (hR : 0 < R) (x : Euc d) {φ : Euc d → ℝ}
    (hφ : ContDiffOn ℝ 3 φ (ball x R)) {r : ℝ} (hr : r ∈ Ioo 0 (R / 2)) :
    |sSup (φ '' ball x r) - φ x - r * ‖∇ φ x‖| ≤
      (1 / 2 : ℝ) * supNormFDeriv 2 φ x (R / 2) * r ^ 2 :=
  abs_sup_ball_sub_grad_le_of_contDiffOn_two hR x (hφ.of_le (by norm_num)) hr
/-- Dual infimum form of **Lemma 3.5** (`\label{lem:asexp-gradmod}`). -/
theorem abs_inf_ball_sub_grad_le {d : ℕ} {R : ℝ} (hR : 0 < R) (x : Euc d) {φ : Euc d → ℝ}
    (hφ : ContDiffOn ℝ 3 φ (ball x R)) {r : ℝ} (hr : r ∈ Ioo 0 (R / 2)) :
    |sInf (φ '' ball x r) - φ x + r * ‖∇ φ x‖| ≤
      (1 / 2 : ℝ) * supNormFDeriv 2 φ x (R / 2) * r ^ 2 :=
  abs_inf_ball_sub_grad_le_of_contDiffOn_two hR x (hφ.of_le (by norm_num)) hr
/-! ### Section 3: Normalized `p`-Laplacian Expansions and MPR Viscosity Equivalence -/
private lemma quad_sup_ball_bounds {d : ℕ} {φ : Euc d → ℝ} {x g : Euc d}
    {H : Euc d →L[ℝ] Euc d} {ρ rem : ℝ} (hρ : 0 < ρ) (hg : g ≠ 0)
    (hρH : ρ * ‖H‖ ≤ (1 / 2 : ℝ) * ‖g‖) (htay : ∀ y ∈ ball x ρ,
      |φ y - (φ x + ⟪g, y - x⟫_ℝ + (1 / 2 : ℝ) * ⟪H (y - x), y - x⟫_ℝ)| ≤ rem) :
    ρ * ‖g‖ + (1 / 2 : ℝ) * ρ ^ 2 * ⟪H (‖g‖⁻¹ • g), ‖g‖⁻¹ • g⟫_ℝ - rem ≤
        sSup (φ '' ball x ρ) - φ x ∧ sSup (φ '' ball x ρ) - φ x ≤ ρ * ‖g‖ +
          (1 / 2 : ℝ) * ρ ^ 2 * ⟪H (‖g‖⁻¹ • g), ‖g‖⁻¹ • g⟫_ℝ +
          (3 / 4 : ℝ) * (‖H‖ ^ 2 / ‖g‖) * ρ ^ 3 + rem := by
  set e : Euc d := ‖g‖⁻¹ • g; have hgn : 0 < ‖g‖ := norm_pos_iff.mpr hg
  have he : ‖e‖ = 1 := by simp [e, norm_smul, hgn.ne']
  have hH_le (u v : Euc d) : ⟪H u, v⟫_ℝ ≤ ‖H‖ * ‖u‖ * ‖v‖ := (real_inner_le_norm _ _).trans
    ((mul_le_mul_of_nonneg_right (H.le_opNorm u) (norm_nonneg v)).trans_eq (by ring))
  have hHe : |⟪H e, e⟫_ℝ| ≤ ‖H‖ :=
    (abs_real_inner_le_norm _ _).trans (by simpa [he] using H.le_opNorm e)
  have hpt : ∀ y ∈ ball x ρ, φ y ≤ φ x + ρ * ‖g‖ + (1 / 2 : ℝ) * ρ ^ 2 * ⟪H e, e⟫_ℝ +
      (3 / 4 : ℝ) * (‖H‖ ^ 2 / ‖g‖) * ρ ^ 3 + rem := fun y hy ↦ by
    set z : Euc d := y - x; have hz : ‖z‖ < ρ := mem_ball_iff_norm.mp hy; set s : ℝ := ⟪e, z⟫_ℝ
    have hgz : ⟪g, z⟫_ℝ = ‖g‖ * s := by simp only [s, e, real_inner_smul_left]; field_simp [hgn.ne']
    have hQ : ⟪g, z⟫_ℝ + (1 / 2 : ℝ) * ⟪H z, z⟫_ℝ ≤ ρ * ‖g‖ + (1 / 2 : ℝ) * ρ ^ 2 * ⟪H e, e⟫_ℝ +
        (3 / 4 : ℝ) * (‖H‖ ^ 2 / ‖g‖) * ρ ^ 3 := by
      rcases le_or_gt s 0 with hs0 | hs0
      · have hHz : ⟪H z, z⟫_ℝ ≤ ‖H‖ * ρ ^ 2 := (hH_le z z).trans (by
          rw [mul_assoc, ← sq]; exact mul_le_mul_of_nonneg_left
            (pow_le_pow_left₀ (norm_nonneg z) hz.le 2) (norm_nonneg H))
        have h0 : 0 ≤ (3 / 4 : ℝ) * (‖H‖ ^ 2 / ‖g‖) * ρ ^ 3 := by positivity
        nlinarith [abs_le.mp hHe, mul_nonpos_of_nonneg_of_nonpos hgn.le hs0,
          mul_nonneg hρ.le (sub_nonneg.mpr hρH)]
      · set δ : ℝ := ρ - s; set u : Euc d := z - ρ • e
        have hu_sq : ‖u‖ ^ 2 ≤ 3 * ρ * δ := by
          have hu2 : ‖u‖ ^ 2 = ‖z‖ ^ 2 - 2 * ρ * s + ρ ^ 2 := by
            dsimp [s]; rw [norm_sub_sq_real, real_inner_smul_right, real_inner_comm z e,
              norm_smul, Real.norm_of_nonneg hρ.le, he, mul_one]; ring
          nlinarith [pow_le_pow_left₀ (norm_nonneg z) hz.le 2, sq_nonneg ‖u‖]
        have hHdiff : ⟪H z, z⟫_ℝ - ρ ^ 2 * ⟪H e, e⟫_ℝ ≤ 2 * ρ * ‖H‖ * ‖u‖ := by
          rw [show ⟪H z, z⟫_ℝ - ρ ^ 2 * ⟪H e, e⟫_ℝ = ⟪H z, u⟫_ℝ + ⟪H u, ρ • e⟫_ℝ by
            rw [← show ⟪H (ρ • e), ρ • e⟫_ℝ = ρ ^ 2 * ⟪H e, e⟫_ℝ by
              rw [map_smul, real_inner_smul_left, real_inner_smul_right]; ring]
            dsimp [u]; simp only [map_sub, inner_sub_left, inner_sub_right]; ring]
          have hb1 : ⟪H z, u⟫_ℝ ≤ ρ * ‖H‖ * ‖u‖ := (hH_le z u).trans ((mul_le_mul_of_nonneg_right
            (mul_le_mul_of_nonneg_left hz.le (norm_nonneg H)) (norm_nonneg u)).trans_eq (by ring))
          have hb2 : ⟪H u, ρ • e⟫_ℝ ≤ ρ * ‖H‖ * ‖u‖ := (hH_le u (ρ • e)).trans_eq
            (by rw [norm_smul, Real.norm_of_nonneg hρ.le, he]; ring)
          linarith
        have hyoung : ρ * ‖H‖ * ‖u‖ - ‖g‖ * δ ≤ (3 / 4 : ℝ) * (‖H‖ ^ 2 / ‖g‖) * ρ ^ 3 := by
          rw [show (3 / 4 : ℝ) * (‖H‖ ^ 2 / ‖g‖) * ρ ^ 3 = (9 * ρ ^ 4 * ‖H‖ ^ 2) / (12 * ‖g‖ * ρ)
              by field_simp [hgn.ne', hρ.ne']; ring, le_div_iff₀ (by positivity)]
          nlinarith [mul_le_mul_of_nonneg_left hu_sq (by positivity : 0 ≤ 4 * ‖g‖ ^ 2),
            sq_nonneg (2 * (‖g‖ * ‖u‖) - 3 * (ρ ^ 2 * ‖H‖))]
        rw [hgz, show s = ρ - δ by dsimp [δ]; ring]; linarith
    linarith [(abs_le.mp (htay y hy)).2]
  have hbdd : BddAbove (φ '' ball x ρ) := ⟨_, fun _ ⟨y, hy, h⟩ ↦ h ▸ hpt y hy⟩
  have hc : Continuous fun θ : ℝ ↦
      (1 - θ) * ρ * ‖g‖ + (1 / 2 : ℝ) * (1 - θ) ^ 2 * ρ ^ 2 * ⟪H e, e⟫_ℝ - rem := by fun_prop
  refine ⟨le_of_tendsto (by simpa using (hc.tendsto 0).mono_left nhdsWithin_le_nhds)
    (eventually_of_mem (Ioo_mem_nhdsGT one_pos) fun θ hθ ↦ ?_),
    by linarith [csSup_le ((nonempty_ball.mpr hρ).image φ) fun _ ⟨y, hy, h⟩ ↦ h ▸ hpt y hy]⟩
  set y : Euc d := x + ((1 - θ) * ρ) • e
  have hy : y ∈ ball x ρ := by rw [mem_ball_iff_norm, add_sub_cancel_left, norm_smul,
    Real.norm_of_nonneg (by nlinarith [hθ.2]), he]; nlinarith [hθ.1]
  have hg_eq : ⟪g, y - x⟫_ℝ = (1 - θ) * ρ * ‖g‖ := by
    rw [add_sub_cancel_left, real_inner_smul_right]; simp only [e, real_inner_smul_right,
      real_inner_self_eq_norm_sq]; field_simp [hgn.ne']
  have hH_eq : ⟪H (y - x), y - x⟫_ℝ = (1 - θ) ^ 2 * ρ ^ 2 * ⟪H e, e⟫_ℝ := by
    rw [add_sub_cancel_left, map_smul, real_inner_smul_left, real_inner_smul_right]; ring
  linarith [le_csSup hbdd (mem_image_of_mem φ hy), (abs_le.mp (htay y hy)).1]
theorem abs_ball_average_sub_laplacian_le {d : ℕ} (hd : 0 < d) {φ : Euc d → ℝ} {x : Euc d}
    {ρ rem : ℝ} (hρ : 0 < ρ) (hmeas : AEStronglyMeasurable φ bvol(x, ρ))
    (htay : ∀ y ∈ ball x ρ, |φ y - (φ x + ⟪∇ φ x, y - x⟫_ℝ +
      (1 / 2 : ℝ) * ⟪hessianOperator φ x (y - x), y - x⟫_ℝ)| ≤ rem) :
    |(⨍ y in ball x ρ, φ y) - φ x - (ρ ^ 2 / (2 * ((d : ℝ) + 2))) *
      LinearMap.trace ℝ (Euc d) (hessianOperator φ x : Euc d →ₗ[ℝ] Euc d)| ≤ rem := by
  set P : Euc d → ℝ := fun y ↦
    φ x + ⟪∇ φ x, y - x⟫_ℝ + (1 / 2 : ℝ) * ⟪hessianOperator φ x (y - x), y - x⟫_ℝ
  have hs : Continuous (fun y : Euc d ↦ y - x) := continuous_id.sub continuous_const
  have hq : Continuous (fun y : Euc d ↦ ⟪hessianOperator φ x (y - x), y - x⟫_ℝ) :=
    ((hessianOperator φ x).continuous.comp hs).inner hs
  have hP_cont : Continuous P :=
    (continuous_const.add ((innerSL ℝ (∇ φ x)).continuous.comp hs)).add (continuous_const.mul hq)
  have htop : (volume : Measure (Euc d)) (ball x ρ) ≠ ⊤ := measure_ball_lt_top.ne
  have hP_int : IntegrableOn P (ball x ρ) := integrableOn_ball_continuous hP_cont
  have hdiff_int : IntegrableOn (fun y ↦ φ y - P y) (ball x ρ) :=
    have : Fact (volume (ball x ρ) < ⊤) := ⟨measure_ball_lt_top⟩
    Integrable.of_bound (hmeas.sub hP_cont.aestronglyMeasurable) rem
      (ae_restrict_of_forall_mem measurableSet_ball fun y hy ↦ by simpa [P] using htay y hy)
  have hP_avg : ⨍ y in ball x ρ, P y = φ x + (ρ ^ 2 / (2 * ((d : ℝ) + 2))) *
      LinearMap.trace ℝ (Euc d) (hessianOperator φ x : Euc d →ₗ[ℝ] Euc d) := by
    have hc2 : IntegrableOn (fun y : Euc d ↦ ⟪∇ φ x, y - x⟫_ℝ) (ball x ρ) :=
      integrableOn_ball_continuous ((innerSL ℝ (∇ φ x)).continuous.comp hs)
    dsimp [P]; rw [setAverage_fun_add (f := fun y ↦ φ x + ⟪∇ φ x, y - x⟫_ℝ)
        ((integrableOn_const htop).add hc2) ((integrableOn_ball_continuous hq).const_mul _),
      setAverage_fun_add (f := fun _ ↦ φ x) (integrableOn_const htop) hc2,
      setAverage_const (volume_ball_ne_zero x hρ) htop, setAverage_ball_inner_sub_eq_zero,
      add_zero, average_const_mul, setAverage_ball_quadForm_eq_trace hd hρ x (hessianOperator φ x)]
    have : (d : ℝ) + 2 ≠ 0 := by positivity
    field_simp
  rw [show (⨍ y in ball x ρ, φ y) - φ x - (ρ ^ 2 / (2 * ((d : ℝ) + 2))) *
      LinearMap.trace ℝ (Euc d) (hessianOperator φ x : Euc d →ₗ[ℝ] Euc d) =
    (⨍ y in ball x ρ, φ y) - ⨍ y in ball x ρ, P y by rw [hP_avg]; ring,
    ← setAverage_fun_sub ((hdiff_int.add hP_int).congr_fun (fun y _ ↦ sub_add_cancel (φ y) (P y))
      measurableSet_ball) hP_int]
  exact abs_setAverage_ball_le hρ htay
private lemma abs_tugOfWarMean_sub_le_of_taylor_bound {d : ℕ} (hd : 0 < d) {p r rem : ℝ}
    (hp : 2 ≤ p) (hr : 0 < r) {φ : Euc d → ℝ} {x : Euc d} (hg : ∇ φ x ≠ 0)
    (hρH : gammaParam d p * r * ‖hessianOperator φ x‖ ≤ (1 / 2 : ℝ) * ‖∇ φ x‖)
    (hmeas : AEStronglyMeasurable φ gvol(d, p, x, r))
    (htay : ∀ y ∈ gball(d, p, x, r), |φ y - (φ x + ⟪∇ φ x, y - x⟫_ℝ +
      (1 / 2 : ℝ) * ⟪hessianOperator φ x (y - x), y - x⟫_ℝ)| ≤ rem) :
    |tugOfWarMean d p r φ x - φ x - r ^ 2 * normalizedPLaplacian p φ x| ≤
      (3 / 8 : ℝ) * (‖hessianOperator φ x‖ ^ 2 / ‖∇ φ x‖) * (gammaParam d p * r) ^ 3 + rem := by
  set ρ : ℝ := gammaParam d p * r; have hρ : 0 < ρ := mul_pos (gammaParam_pos d hp) hr
  set g := ∇ φ x; set H := hessianOperator φ x; set e : Euc d := ‖g‖⁻¹ • g
  have hpos := quad_sup_ball_bounds (φ := φ) (x := x) (g := g) (H := H) hρ hg hρH htay
  have hneg := quad_sup_ball_bounds (φ := fun y ↦ -φ y) (x := x) (g := -g) (H := -H) hρ
    (neg_ne_zero.mpr hg) (by simpa using hρH) fun y hy ↦ by
      rw [← abs_neg]; convert htay y hy using 2; simp only [inner_neg_left, neg_apply]; ring
  rw [sSup_neg_fun, norm_neg, norm_neg, show ‖g‖⁻¹ • (-g) = -e by simp [e]] at hneg
  simp only [neg_apply, map_neg, inner_neg_right, neg_neg] at hneg
  have hhalf : |(1 / 2 : ℝ) * sSup (φ '' ball x ρ) + (1 / 2 : ℝ) * sInf (φ '' ball x ρ) - φ x -
      (1 / 2 : ℝ) * ρ ^ 2 * ⟪H e, e⟫_ℝ| ≤ (3 / 8 : ℝ) * (‖H‖ ^ 2 / ‖g‖) * ρ ^ 3 + rem :=
    abs_le.mpr ⟨by linarith [hpos.1, hneg.2], by linarith [hpos.2, hneg.1]⟩
  have hquad_id : betaParam d p * ((1 / 2 : ℝ) * ρ ^ 2 * ⟪H e, e⟫_ℝ) + (1 - betaParam d p) *
      ((ρ ^ 2 / (2 * ((d : ℝ) + 2))) * LinearMap.trace ℝ (Euc d) (H : Euc d →ₗ[ℝ] Euc d)) =
      r ^ 2 * normalizedPLaplacian p φ x := by
    have : p + (d : ℝ) ≠ 0 := by linarith [d.cast_nonneg (α := ℝ)]
    have : (d : ℝ) + 2 ≠ 0 := by positivity
    rw [show ρ ^ 2 = 2 * (p + (d : ℝ)) * r ^ 2 by rw [mul_pow, gammaParam_sq d hp],
      one_sub_betaParam d hp, betaParam_def, normalizedPLaplacian_def]
    dsimp [H, e, g]; field_simp; ring
  have hb0 := betaParam_nonneg d hp; have hb1 := (one_sub_betaParam_pos d hp).le
  rw [show tugOfWarMean d p r φ x - φ x - r ^ 2 * normalizedPLaplacian p φ x =
      betaParam d p * ((1 / 2 : ℝ) * sSup (φ '' ball x ρ) + (1 / 2 : ℝ) * sInf (φ '' ball x ρ) -
        φ x - (1 / 2 : ℝ) * ρ ^ 2 * ⟪H e, e⟫_ℝ) + (1 - betaParam d p) *
        ((⨍ y in ball x ρ, φ y) - φ x - (ρ ^ 2 / (2 * ((d : ℝ) + 2))) *
          LinearMap.trace ℝ (Euc d) (H : Euc d →ₗ[ℝ] Euc d)) by
      rw [tugOfWarMean_def, ← hquad_id]; dsimp [ρ]; ring]
  refine (abs_add_le _ _).trans ?_; rw [abs_mul, abs_mul, abs_of_nonneg hb0, abs_of_nonneg hb1]
  exact (add_le_add (mul_le_mul_of_nonneg_left hhalf hb0)
    (mul_le_mul_of_nonneg_left (abs_ball_average_sub_laplacian_le hd hρ hmeas htay) hb1)).trans
    (by nlinarith [(betaParam_lt_one d hp).le,
      show 0 ≤ (3 / 8 : ℝ) * (‖H‖ ^ 2 / ‖g‖) * ρ ^ 3 by positivity])
/-- Pointwise $C^2$ tug-of-war expansion under `ContDiffAt ℝ 2 φ x`. -/
theorem tugOfWarMean_sub_isLittleO_of_contDiffAt {d : ℕ} (hd : 0 < d) {p : ℝ} (hp : 2 ≤ p)
    {x : Euc d} {φ : Euc d → ℝ} (hφ : ContDiffAt ℝ 2 φ x) (hg : ∇ φ x ≠ 0) :
    (fun r : ℝ ↦ tugOfWarMean d p r φ x - φ x - r ^ 2 * normalizedPLaplacian p φ x)
      =o[𝓝[>] 0] (fun r ↦ r ^ 2) := by
  rw [isLittleO_iff]; intro ε hε; set γ := gammaParam d p; have hγ : 0 < γ := gammaParam_pos d hp
  have hgn : 0 < ‖∇ φ x‖ := norm_pos_iff.mpr hg
  set η : ℝ := ε / (2 * γ ^ 2); have hη : 0 < η := by positivity
  obtain ⟨δ₀, hδ₀, hball⟩ := Metric.eventually_nhds_iff.mp
    ((hφ.eventually (by simp)).and (contDiffAt_two_taylor_littleO hφ hη))
  set C₃ : ℝ := (3 / 8 : ℝ) * (‖hessianOperator φ x‖ ^ 2 / ‖∇ φ x‖) * γ ^ 3
  set r_max : ℝ := min (δ₀ / (2 * γ))
    (min (‖∇ φ x‖ / (2 * γ * (‖hessianOperator φ x‖ + 1))) (ε / (2 * (C₃ + 1))))
  filter_upwards [Ioo_mem_nhdsGT (by positivity : 0 < r_max)] with r hr
  have hr_δ : γ * r < δ₀ := by
    have := mul_lt_mul_of_pos_left (hr.2.trans_le (min_le_left _ _)) (by positivity : 0 < 2 * γ)
    rw [mul_div_cancel₀ _ (by positivity)] at this; linarith [mul_pos hγ hr.1]
  have hρH : γ * r * ‖hessianOperator φ x‖ ≤ (1 / 2 : ℝ) * ‖∇ φ x‖ := by
    have := (le_div_iff₀ (by positivity : 0 < 2 * γ * (‖hessianOperator φ x‖ + 1))).mp
      (hr.2.le.trans ((min_le_right _ _).trans (min_le_left _ _)))
    nlinarith [mul_pos hγ hr.1]
  have hr_C : C₃ * r ≤ ε / 2 := by
    have := (le_div_iff₀ (by positivity : 0 < 2 * (C₃ + 1))).mp
      (hr.2.le.trans ((min_le_right _ _).trans (min_le_right _ _)))
    nlinarith [hr.1, show 0 ≤ C₃ by positivity]
  have hcont : ContinuousOn φ (ball x (γ * r)) := fun y hy ↦
    (hball ((mem_ball.mp hy).trans hr_δ)).1.continuousAt.continuousWithinAt
  have h := abs_tugOfWarMean_sub_le_of_taylor_bound hd hp hr.1 hg hρH
    (hcont.aestronglyMeasurable measurableSet_ball) fun y hy ↦
      ((hball ((mem_ball.mp hy).trans hr_δ)).2).trans (mul_le_mul_of_nonneg_left
        (pow_le_pow_left₀ (norm_nonneg _) (mem_ball_iff_norm.mp hy).le 2) hη.le)
  rw [Real.norm_eq_abs, Real.norm_of_nonneg (sq_nonneg r)]
  rw [show (3 / 8 : ℝ) * (‖hessianOperator φ x‖ ^ 2 / ‖∇ φ x‖) * (γ * r) ^ 3 + η * (γ * r) ^ 2 =
      C₃ * r * r ^ 2 + (ε / 2) * r ^ 2 by
      rw [show η * (γ * r) ^ 2 = (ε / 2) * r ^ 2 by dsimp [η]; field_simp [hγ.ne']]
      dsimp [C₃]; ring] at h
  exact h.trans (by nlinarith [sq_nonneg r])
/-- **Theorem 1.1 part 1 & `\eqref{eq:plapnasexp_littleo}`** (`\label{thm:MaPaRo10}`,
`main.tex` L276–284, L914): $C^2$ tug-of-war asymptotic expansion for $\Delta_p^{\mathrm{N}}$. -/
theorem tugOfWarMean_sub_isLittleO {d : ℕ} (hd : 0 < d) {p R : ℝ} (hp : 2 ≤ p) (hR : 0 < R)
    (x : Euc d) {φ : Euc d → ℝ} (hφ : ContDiffOn ℝ 2 φ (ball x R)) (hg : ∇ φ x ≠ 0) :
    (fun r : ℝ ↦ tugOfWarMean d p r φ x - φ x - r ^ 2 * normalizedPLaplacian p φ x)
      =o[𝓝[>] 0] (fun r ↦ r ^ 2) :=
  tugOfWarMean_sub_isLittleO_of_contDiffAt hd hp (hφ.contDiffAt (ball_mem_nhds x hR)) hg
/-- Universal error constant $K(d, p) = \gamma_{d, p}^3 > 0$ in Lemma 3.4
(`\label{lem:asexp-plapnorm}`, `main.tex` L1026). -/
def tugOfWarErrorConst (d : ℕ) (p : ℝ) : ℝ := gammaParam d p ^ 3
theorem tugOfWarErrorConst_def (d : ℕ) (p : ℝ) :
    tugOfWarErrorConst d p = gammaParam d p ^ 3 := by rfl
theorem tugOfWarErrorConst_pos (d : ℕ) {p : ℝ} (hp : 2 ≤ p) : 0 < tugOfWarErrorConst d p :=
  pow_pos (gammaParam_pos d hp) 3
/-- Explicit admissible radius threshold $\overline{R}$ in Lemma 3.4 (`\label{lem:asexp-plapnorm}`),
depending only on $d$, $p$, $R$, $\|\nabla\varphi(x)\|$, and $\|D^2\varphi(x)\|$. -/
def tugOfWarRadius (d : ℕ) (p R : ℝ) (φ : Euc d → ℝ) (x : Euc d) : ℝ :=
  min (R / (2 * gammaParam d p)) (‖∇ φ x‖ / (2 * gammaParam d p * (‖hessianOperator φ x‖ + 1)))
theorem tugOfWarRadius_def (d : ℕ) (p R : ℝ) (φ : Euc d → ℝ) (x : Euc d) :
    tugOfWarRadius d p R φ x = min (R / (2 * gammaParam d p))
      (‖∇ φ x‖ / (2 * gammaParam d p * (‖hessianOperator φ x‖ + 1))) := by rfl
theorem tugOfWarRadius_pos {d : ℕ} {p R : ℝ} (hp : 2 ≤ p) (hR : 0 < R) {φ : Euc d → ℝ}
    {x : Euc d} (hg : ∇ φ x ≠ 0) : 0 < tugOfWarRadius d p R φ x := by
  have hγ := gammaParam_pos d hp; have hgn := norm_pos_iff.mpr hg
  rw [tugOfWarRadius_def]; exact lt_min (by positivity) (by positivity)
/-- **Quantitative $C^3$ normalized $p$-Laplacian estimate with explicit radius threshold**
(`\label{lem:asexp-plapnorm}`, `main.tex` L1016–1027). -/
theorem abs_tugOfWarMean_sub_le_of_le {d : ℕ} (hd : 0 < d) {p R : ℝ} (hp : 2 ≤ p) (hR : 0 < R)
    (x : Euc d) {φ : Euc d → ℝ} (hφ : ContDiffOn ℝ 3 φ (ball x R)) (hg : ∇ φ x ≠ 0) {r : ℝ}
    (hr : r ∈ Ioo 0 (tugOfWarRadius d p R φ x)) :
    |tugOfWarMean d p r φ x - φ x - r ^ 2 * normalizedPLaplacian p φ x| ≤ tugOfWarErrorConst d p *
      (supNormFDeriv 3 φ x (gammaParam d p * tugOfWarRadius d p R φ x) +
        ‖hessianOperator φ x‖ ^ 2 / ‖∇ φ x‖) * r ^ 3 := by
  set γ := gammaParam d p; set R_bar := tugOfWarRadius d p R φ x
  have hγ : 0 < γ := gammaParam_pos d hp; have hRb : 0 < R_bar := tugOfWarRadius_pos hp hR hg
  have hγRb_lt_R : γ * R_bar < R := by
    have hm := mul_le_mul_of_nonneg_left (min_le_left _ _ : R_bar ≤ R / (2 * γ)) hγ.le
    rw [show γ * (R / (2 * γ)) = R / 2 by field_simp [hγ.ne']] at hm
    exact hm.trans_lt (half_lt_self hR)
  have hγr_lt_R : γ * r < R := (mul_lt_mul_of_pos_left hr.2 hγ).trans hγRb_lt_R
  have hρH : γ * r * ‖hessianOperator φ x‖ ≤ (1 / 2 : ℝ) * ‖∇ φ x‖ := by
    have := (le_div_iff₀ (by positivity : 0 < 2 * γ * (‖hessianOperator φ x‖ + 1))).mp
      (hr.2.le.trans (min_le_right _ _))
    nlinarith [mul_pos hγ hr.1]
  have hb3 := bddAbove_supNormFDeriv (mul_pos hγ hr.1) hγr_lt_R hφ
  have hg3 : 0 ≤ (γ * r) ^ 3 := pow_nonneg (mul_nonneg hγ.le hr.1.le) 3
  have h := abs_tugOfWarMean_sub_le_of_taylor_bound hd hp hr.1 hg hρH
    ((hφ.continuousOn.mono (ball_subset_ball hγr_lt_R.le)).aestronglyMeasurable measurableSet_ball)
    fun y hy ↦ by
      have ht := taylor_ball_bound 2 (mul_pos hγ hr.1) hγr_lt_R hφ
        (z := y - x) (mem_ball_zero_iff.mpr (mem_ball_iff_norm.mp hy))
      simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, zero_add,
        iteratedFDeriv_zero_apply, iteratedFDeriv_one_apply, iteratedFDeriv_two_apply,
        Nat.factorial_zero, Nat.factorial_one, Nat.cast_one, inv_one, one_mul, add_sub_cancel,
        ← toDual_gradient, toDual_apply_apply, ← inner_hessianOperator_left] at ht
      rw [show ((2 : ℕ).factorial : ℝ)⁻¹ = 1 / 2 by norm_num,
        show ((2 + 1 : ℕ).factorial : ℝ)⁻¹ = 1 / 6 by norm_num, show (2 + 1 : ℕ) = 3 from rfl] at ht
      exact ht.trans (mul_le_mul_of_nonneg_left
        (pow_le_pow_left₀ (norm_nonneg _) (mem_ball_iff_norm.mp hy).le 3) (by positivity [hb3.2.1]))
  have hmono := supNormFDeriv_mono (mul_pos hγ hr.1) (mul_le_mul_of_nonneg_left hr.2.le hγ.le)
    hγRb_lt_R hφ
  refine h.trans ?_; rw [tugOfWarErrorConst_def]; dsimp [γ]
  have : 0 ≤ ‖hessianOperator φ x‖ ^ 2 / ‖∇ φ x‖ := by positivity
  rw [mul_pow] at hg3 ⊢; nlinarith [mul_le_mul_of_nonneg_right hmono hg3]
/-- **Lemma 3.4** (`\label{lem:asexp-plapnorm}`, `main.tex` L1016–1027): existential quantitative
$C^3$ normalized $p$-Laplacian expansion on $B_{\gamma \overline{R}}(x) \subseteq B_{R/2}(x)$. -/
theorem exists_abs_tugOfWarMean_sub_le {d : ℕ} (hd : 0 < d) {p R : ℝ} (hp : 2 ≤ p) (hR : 0 < R)
    (x : Euc d) {φ : Euc d → ℝ} (hφ : ContDiffOn ℝ 3 φ (ball x R)) (hg : ∇ φ x ≠ 0) :
    ∃ R_bar > 0, gammaParam d p * R_bar ≤ R / 2 ∧ ∀ r ∈ Ioo 0 R_bar,
      |tugOfWarMean d p r φ x - φ x - r ^ 2 * normalizedPLaplacian p φ x| ≤
        tugOfWarErrorConst d p * (supNormFDeriv 3 φ x (gammaParam d p * R_bar) +
          ‖hessianOperator φ x‖ ^ 2 / ‖∇ φ x‖) * r ^ 3 := by
  have hγ := gammaParam_pos d hp
  refine ⟨tugOfWarRadius d p R φ x, tugOfWarRadius_pos hp hR hg, ?_,
    fun r hr ↦ abs_tugOfWarMean_sub_le_of_le hd hp hR x hφ hg hr⟩
  have hm := mul_le_mul_of_nonneg_left (min_le_left _ _ : tugOfWarRadius d p R φ x ≤ R / (2 * _))
    hγ.le
  rwa [show gammaParam d p * (R / (2 * gammaParam d p)) = R / 2 by field_simp [hγ.ne']] at hm
/-- **Counterexample to unscaled $B_{\overline{R}}(x)$ norm subscript in Lemma 3.4** (`main.tex`
L1024): on $d = 1$, $p = 2$, $\varphi(y) = y_0 + \mathrm{expNegInvGlue}(y_0)$ refutes replacing
$B_{\gamma\overline{R}}(0)$ by $B_{\overline{R}}(0)$ for every constant $K > 0$. -/
theorem counterexample_tugOfWarMean_unscaled_ball (K : ℝ) (hK : 0 < K) :
    let φ : Euc 1 → ℝ := fun y ↦ y 0 + expNegInvGlue (y 0)
    ContDiff ℝ ∞ φ ∧ ∇ φ 0 ≠ 0 ∧ ∃ R > 0, ContDiffOn ℝ 3 φ (ball 0 R) ∧
      ∀ R_bar ∈ Ioo 0 R, ∃ r ∈ Ioo 0 R_bar,
        K * (supNormFDeriv 3 φ 0 R_bar + ‖hessianOperator φ 0‖ ^ 2 / ‖∇ φ 0‖) * r ^ 3 <
          |tugOfWarMean 1 2 r φ 0 - φ 0 - r ^ 2 * normalizedPLaplacian 2 φ 0| := by
  intro φ; set π₀ : Euc 1 →L[ℝ] ℝ := EuclideanSpace.proj 0
  set g₀ : ℝ → ℝ := fun t ↦ t + expNegInvGlue t
  have hcd : ContDiff ℝ ∞ φ := (contDiff_id.add expNegInvGlue.contDiff).comp (π₀.contDiff (n := ∞))
  set P₁ : Polynomial ℝ := Polynomial.X ^ 2 * (1 - Polynomial.derivative 1)
  set P₂ : Polynomial ℝ := Polynomial.X ^ 2 * (P₁ - Polynomial.derivative P₁)
  set P₃ : Polynomial ℝ := Polynomial.X ^ 2 * (P₂ - Polynomial.derivative P₂)
  have hd1_g₀ : ∀ t, HasDerivAt g₀ (1 + P₁.eval t⁻¹ * expNegInvGlue t) t := fun t ↦
    (hasDerivAt_id' t).add
      (by simpa [P₁] using expNegInvGlue.hasDerivAt_polynomial_eval_inv_mul 1 t)
  have hd3_g₀ : iteratedDeriv 3 g₀ = fun t ↦ P₃.eval t⁻¹ * expNegInvGlue t := by
    rw [iteratedDeriv_succ, iteratedDeriv_succ, iteratedDeriv_one,
      show deriv (deriv g₀) = fun t ↦ P₂.eval t⁻¹ * expNegInvGlue t from funext fun t ↦ by
        rw [show deriv g₀ = _ from funext fun s ↦ (hd1_g₀ s).deriv, deriv_const_add]
        exact (expNegInvGlue.hasDerivAt_polynomial_eval_inv_mul P₁ t).deriv]
    exact funext fun t ↦ (expNegInvGlue.hasDerivAt_polynomial_eval_inv_mul P₂ t).deriv
  have hlin : ∀ y, fderiv ℝ φ y = (1 + P₁.eval (π₀ y)⁻¹ * expNegInvGlue (π₀ y)) • π₀ :=
    fun y ↦ ((hd1_g₀ (π₀ y)).comp_hasFDerivAt y π₀.hasFDerivAt).fderiv
  have hhess0 : hessianOperator φ 0 = 0 := by
    have hd0 : HasDerivAt (fun t ↦ 1 + P₁.eval t⁻¹ * expNegInvGlue t) 0 (π₀ 0) := by
      simpa [π₀, expNegInvGlue.zero] using
        (expNegInvGlue.hasDerivAt_polynomial_eval_inv_mul P₁ 0).const_add (1 : ℝ)
    have hsum : HasFDerivAt (fun y : Euc 1 ↦ 1 + P₁.eval (π₀ y)⁻¹ * expNegInvGlue (π₀ y))
        (0 : Euc 1 →L[ℝ] ℝ) 0 := by
      simpa [Function.comp_def] using hd0.comp_hasFDerivAt 0 π₀.hasFDerivAt
    have hfd2 : HasFDerivAt (fderiv ℝ φ) (0 : Euc 1 →L[ℝ] (Euc 1 →L[ℝ] ℝ)) 0 :=
      ((hsum.smul_const π₀).congr_fderiv (by simp)).congr_of_eventuallyEq (.of_forall hlin)
    exact ContinuousLinearMap.ext fun v ↦ ext_inner_right ℝ fun w ↦ by
      rw [inner_hessianOperator_left, hfd2.fderiv]; simp
  set Q : Polynomial ℝ := P₃.comp (Polynomial.C 3 * Polynomial.X)
  have hQ0 : Tendsto (fun t : ℝ ↦ K * |Q.eval (3 * t)⁻¹ * expNegInvGlue (3 * t)|) (𝓝 0) (𝓝 0) :=
    (((expNegInvGlue.tendsto_polynomial_inv_mul_zero Q).comp
      (by simpa using (continuous_const_mul (3 : ℝ)).tendsto 0)).abs.const_mul K).trans_eq (by simp)
  obtain ⟨δ₀, hδ₀, hδ_lt⟩ := Metric.eventually_nhds_iff.mp
    (hQ0.eventually (Iio_mem_nhds (by positivity : (0 : ℝ) < 1 / 32)))
  refine ⟨hcd, fun h0 ↦ by
    have := toDual_apply_apply (𝕜 := ℝ) (x := ∇ φ 0) (y := EuclideanSpace.single 0 1)
    rw [toDual_gradient, hlin 0, h0] at this; simp [π₀, expNegInvGlue.zero] at this,
    min 1 δ₀, lt_min one_pos hδ₀, (hcd.of_le (by decide : (3 : ℕ∞ω) ≤ (∞ : ℕ∞ω))).contDiffOn,
    fun R_bar hRb ↦ ?_⟩
  set r : ℝ := (2 / 3 : ℝ) * R_bar
  have hr_mem : r ∈ Ioo 0 R_bar := ⟨mul_pos (by norm_num) hRb.1, by dsimp [r]; linarith [hRb.1]⟩
  have hsup : supNormFDeriv 3 φ 0 R_bar ≤ ((1 / 32 : ℝ) * Real.exp (-(2 / (3 * R_bar)))) / K := by
    refine csSup_le ((nonempty_ball.mpr hRb.1).image _) fun _ ⟨y, hy, h⟩ ↦ h ▸ ?_
    dsimp only; rw [le_div_iff₀ hK, mul_comm _ K, show ‖iteratedFDeriv ℝ 3 φ y‖ =
        |P₃.eval (y 0)⁻¹ * expNegInvGlue (y 0)| by
      change ‖iteratedFDeriv ℝ 3 (g₀ ∘ euc1Equiv) y‖ = _
      rw [euc1Equiv.norm_iteratedFDeriv_comp_right g₀ y 3,
        norm_iteratedFDeriv_eq_norm_iteratedDeriv, Real.norm_eq_abs, hd3_g₀]; rfl]
    rcases le_or_gt (y 0) 0 with hy0 | hy0
    · rw [expNegInvGlue.zero_of_nonpos hy0, mul_zero, abs_zero, mul_zero]; positivity
    · have hy_lt : y 0 < R_bar := (le_abs_self _).trans_lt (by
        simpa [mem_ball_zero_iff, EuclideanSpace.norm_eq, Real.sqrt_sq_eq_abs] using hy)
      have hyδ : dist (y 0) 0 < δ₀ := by
        simpa [Real.dist_eq, abs_of_pos hy0] using hy_lt.trans (hRb.2.trans_le (min_le_right _ _))
      rw [show P₃.eval (y 0)⁻¹ = Q.eval (3 * y 0)⁻¹ by simp [Q]; congr 1; field_simp [hy0.ne'],
        show expNegInvGlue (y 0) = expNegInvGlue (3 * y 0) * Real.exp (-(2 / (3 * y 0))) by
          rw [expNegInvGlue, expNegInvGlue, ite_eq_right (not_le.mpr hy0),
            ite_eq_right (not_le.mpr (by positivity : 0 < 3 * y 0)), ← Real.exp_add]
          congr 1; field_simp [hy0.ne']; ring,
        ← mul_assoc, abs_mul, abs_of_pos (Real.exp_pos _), ← mul_assoc K]
      exact mul_le_mul (hδ_lt hyδ).le (Real.exp_le_exp.mpr (neg_le_neg (div_le_div_of_nonneg_left
        (by positivity) (by positivity) (by linarith)))) (Real.exp_pos _).le (by positivity)
  have hRHS : K * (supNormFDeriv 3 φ 0 R_bar + ‖hessianOperator φ 0‖ ^ 2 / ‖∇ φ 0‖) * r ^ 3 ≤
      (1 / 32 : ℝ) * Real.exp (-(2 / (3 * R_bar))) := by
    rw [hhess0, norm_zero, zero_pow two_ne_zero, zero_div, add_zero]
    have hKsup : K * supNormFDeriv 3 φ 0 R_bar ≤ (1 / 32 : ℝ) * Real.exp (-(2 / (3 * R_bar))) :=
      (mul_le_mul_of_nonneg_left hsup hK.le).trans_eq (by field_simp [hK.ne'])
    exact (mul_le_of_le_one_right (mul_nonneg hK.le (Real.sSup_nonneg
      (by rintro _ ⟨_, _, rfl⟩; exact norm_nonneg _)))
      (pow_le_one₀ hr_mem.1.le (hr_mem.2.le.trans (hRb.2.le.trans (min_le_left _ _))))).trans hKsup
  refine ⟨r, hr_mem, hRHS.trans_lt ?_⟩
  rw [tugOfWarMean_def, show betaParam 1 2 = 0 by simp [betaParam_def], zero_mul, sub_zero, one_mul,
    zero_add, show φ 0 = 0 by simp [φ], sub_zero, show normalizedPLaplacian 2 φ 0 = 0 by
      simp [normalizedPLaplacian_def, hhess0], mul_zero, sub_zero]
  set ρ : ℝ := gammaParam 1 2 * r
  have h16 : (8 / 5 : ℝ) * R_bar < ρ := by
    have hrt : (8 / 5 : ℝ) < 2 * Real.sqrt 6 / 3 := lt_of_pow_lt_pow_left₀ 2 (by positivity)
      (by rw [div_pow, div_pow, mul_pow, Real.sq_sqrt (by norm_num)]; norm_num)
    dsimp [ρ, r]; rw [show gammaParam 1 2 = Real.sqrt 6 by rw [gammaParam_def]; norm_num]
    nlinarith [hRb.1, hrt]
  have hρ_pos : 0 < ρ := by linarith [hRb.1, h16]
  have hint_exp : IntegrableOn expNegInvGlue (Ioo (-ρ) ρ) :=
    ((expNegInvGlue.contDiff (n := (0 : ℕ))).continuous.continuousOn.integrableOn_compact
      isCompact_Icc).mono_set Ioo_subset_Icc_self
  have hsub : Ioo ((3 / 2 : ℝ) * R_bar) ρ ⊆ Ioo (-ρ) ρ :=
    fun t ht ↦ ⟨by linarith [hRb.1, h16, ht.1], ht.2⟩
  have hint_lo : ((ρ - (3 / 2 : ℝ) * R_bar) / (2 * ρ)) * Real.exp (-(2 / (3 * R_bar))) ≤
      ⨍ t in Ioo (-ρ) ρ, expNegInvGlue t := by
    have h1 := (setIntegral_mono_on (integrableOn_const (μ := volume) measure_Ioo_lt_top.ne)
      (hint_exp.mono_set hsub) measurableSet_Ioo fun t ht ↦ expNegInvGlue.monotone ht.1.le).trans
      (setIntegral_mono_set hint_exp (.of_forall expNegInvGlue.nonneg) hsub.eventuallySubset)
    rw [setIntegral_const, Real.volume_real_Ioo, max_eq_left (by linarith [hRb.1, h16]),
      smul_eq_mul, expNegInvGlue, ite_eq_right (by linarith [hRb.1]),
      show -(((3 / 2 : ℝ) * R_bar)⁻¹) = -(2 / (3 * R_bar)) by field_simp [hRb.1.ne']] at h1
    rw [setAverage_eq, Real.volume_real_Ioo, show ρ - -ρ = 2 * ρ by ring,
      max_eq_left (by linarith [hρ_pos]), smul_eq_mul]
    exact (mul_le_mul_of_nonneg_left h1 (by positivity : 0 ≤ (2 * ρ)⁻¹)).trans_eq' (by ring)
  rw [show (⨍ y in ball (0 : Euc 1) ρ, φ y) = ⨍ t in Ioo (-ρ) ρ, expNegInvGlue t by
      rw [setAverage_ball_euc1 ρ g₀]; change (⨍ t in Ioo (-ρ) ρ, id t + expNegInvGlue t) = _
      rw [setAverage_fun_add ((continuous_id.continuousOn.integrableOn_compact
          isCompact_Icc).mono_set Ioo_subset_Icc_self) hint_exp,
        show (⨍ t in Ioo (-ρ) ρ, id t) = 0 by rw [setAverage_eq, ← integral_Ioc_eq_integral_Ioo,
          ← intervalIntegral.integral_of_le (by linarith : -ρ ≤ ρ),
          intervalIntegral.integral_eq_zero_of_odd (fun _ ↦ by simp), smul_zero], zero_add],
    abs_of_pos (lt_of_lt_of_le (mul_pos (div_pos (by linarith [hRb.1, h16]) (by positivity))
      (Real.exp_pos _)) hint_lo)]
  exact (mul_lt_mul_of_pos_right ((lt_div_iff₀ (by positivity)).mpr (by linarith))
    (Real.exp_pos _)).trans_le hint_lo
/-- Viscosity subsolution of $u(x) = \mathcal{M}_r[u](x) + o(r^2)$ (`\label{thm:MaPaRo10}`). -/
def IsTugOfWarViscositySubsolOn (d : ℕ) (p : ℝ) (Ω : Set (Euc d)) (u : Euc d → ℝ) : Prop :=
  ∀ x₀ ∈ Ω, ∀ φ : Euc d → ℝ, ContDiffAt ℝ 2 φ x₀ → TouchesFromAboveOn Ω u φ x₀ →
    ∇ φ x₀ ≠ 0 → ∃ e : ℝ → ℝ, e =o[𝓝[>] 0] (fun r ↦ r ^ 2) ∧
      ∀ᶠ r in 𝓝[>] 0, u x₀ ≤ tugOfWarMean d p r φ x₀ + e r
/-- Viscosity supersolution of $u(x) = \mathcal{M}_r[u](x) + o(r^2)$ (`\label{thm:MaPaRo10}`). -/
def IsTugOfWarViscositySupersolOn (d : ℕ) (p : ℝ) (Ω : Set (Euc d)) (u : Euc d → ℝ) : Prop :=
  ∀ x₀ ∈ Ω, ∀ φ : Euc d → ℝ, ContDiffAt ℝ 2 φ x₀ → TouchesFromBelowOn Ω u φ x₀ →
    ∇ φ x₀ ≠ 0 → ∃ e : ℝ → ℝ, e =o[𝓝[>] 0] (fun r ↦ r ^ 2) ∧
      ∀ᶠ r in 𝓝[>] 0, tugOfWarMean d p r φ x₀ + e r ≤ u x₀
/-- Viscosity solution of $u(x) = \mathcal{M}_r[u](x) + o(r^2)$ (`\label{thm:MaPaRo10}`). -/
def IsTugOfWarViscositySolOn (d : ℕ) (p : ℝ) (Ω : Set (Euc d)) (u : Euc d → ℝ) : Prop :=
  IsTugOfWarViscositySubsolOn d p Ω u ∧ IsTugOfWarViscositySupersolOn d p Ω u
theorem nonneg_iff_exists_isLittleO_pow {g : ℝ → ℝ} {L : ℝ} (k : ℕ)
    (hg : (fun r ↦ g r - r ^ k * L) =o[𝓝[>] 0] (fun r ↦ r ^ k)) :
    0 ≤ L ↔ ∃ e : ℝ → ℝ, e =o[𝓝[>] 0] (fun r ↦ r ^ k) ∧ ∀ᶠ r in 𝓝[>] 0, 0 ≤ g r + e r := by
  refine ⟨fun hL ↦ ⟨fun r ↦ -(g r - r ^ k * L), hg.neg_left,
    eventually_mem_nhdsWithin.mono fun r (hr : 0 < r) ↦ by
      linarith [mul_nonneg (pow_nonneg hr.le k) hL]⟩, fun ⟨e, he, hge⟩ ↦ ?_⟩
  by_contra hlt; push Not at hlt; set δ : ℝ := -L / 3; have hδ : 0 < δ := by dsimp [δ]; linarith
  obtain ⟨r, hr0, h1, h2, h3⟩ := (eventually_mem_nhdsWithin.and
    ((hg.bound hδ).and ((he.bound hδ).and hge))).exists
  have hrk : 0 < r ^ k := pow_pos hr0 k
  rw [Real.norm_eq_abs, Real.norm_of_nonneg hrk.le] at h1 h2; dsimp [δ] at h1 h2
  nlinarith [abs_le.mp h1, abs_le.mp h2]
/-- Subsolution half of **Theorem 1.1 part 2** (`\label{thm:MaPaRo10}`, `main.tex` L286). -/
theorem isPLaplaceSubsolOn_zero_iff_tugOfWar {d : ℕ} (hd : 0 < d) {p : ℝ} (hp : 2 ≤ p)
    {Ω : Set (Euc d)} {u : Euc d → ℝ} :
    IsPLaplaceSubsolOn p Ω (fun _ ↦ 0) u ↔ IsTugOfWarViscositySubsolOn d p Ω u := by
  rw [isPLaplaceSubsolOn_iff]; unfold IsTugOfWarViscositySubsolOn
  refine forall₂_congr fun x₀ _ ↦ forall_congr' fun φ ↦ imp_congr_right fun hφ ↦
    imp_congr_right fun ht ↦ ?_
  have huφ : u x₀ = φ x₀ := (touchesFromAboveOn_iff.mp ht).2.1
  simp only [forall_true_left]; refine imp_congr_right fun hg ↦ ?_
  rw [classicalPLaplacian_eq_norm_rpow_mul_normalizedPLaplacian p φ hg,
    mul_nonneg_iff_of_pos_left (Real.rpow_pos_of_pos (norm_pos_iff.mpr hg) _),
    nonneg_iff_exists_isLittleO_pow 2 (tugOfWarMean_sub_isLittleO_of_contDiffAt hd hp hφ hg)]
  exact exists_congr fun e ↦ and_congr_right fun _ ↦
    eventually_congr (.of_forall fun _ ↦ by rw [huφ]; constructor <;> intro h <;> linarith)
/-- Supersolution half of **Theorem 1.1 part 2** (`\label{thm:MaPaRo10}`, `main.tex` L286). -/
theorem isPLaplaceSupersolOn_zero_iff_tugOfWar {d : ℕ} (hd : 0 < d) {p : ℝ} (hp : 2 ≤ p)
    {Ω : Set (Euc d)} {u : Euc d → ℝ} :
    IsPLaplaceSupersolOn p Ω (fun _ ↦ 0) u ↔ IsTugOfWarViscositySupersolOn d p Ω u := by
  rw [isPLaplaceSupersolOn_iff_subsol_neg, show -(fun _ : Euc d ↦ (0 : ℝ)) = fun _ ↦ 0 by ext; simp,
    isPLaplaceSubsolOn_zero_iff_tugOfWar hd hp]
  unfold IsTugOfWarViscositySubsolOn IsTugOfWarViscositySupersolOn
  constructor <;> intro h x₀ hx₀ φ hφ ht hg
  · obtain ⟨e, he, hge⟩ := h x₀ hx₀ (-φ) hφ.neg (touchesFromBelowOn_iff_neg.mp ht)
      (by simpa [TauCeti.gradient_neg] using hg)
    exact ⟨-e, he.neg_left, hge.mono fun r hr ↦ by
      rw [tugOfWarMean_neg] at hr; simp only [Pi.neg_apply] at hr ⊢; linarith⟩
  · obtain ⟨e, he, hge⟩ := h x₀ hx₀ (-φ) hφ.neg (by rwa [touchesFromBelowOn_iff_neg, neg_neg])
      (by simpa [TauCeti.gradient_neg] using hg)
    exact ⟨-e, he.neg_left, hge.mono fun r hr ↦ by
      rw [tugOfWarMean_neg] at hr; simp only [Pi.neg_apply] at hr ⊢; linarith⟩
/-- **Theorem 1.1 part 2** (`\label{thm:MaPaRo10}`, `main.tex` L286–287): Manfredi–Parviainen–Rossi
viscosity equivalence between $\Delta_p u = 0$ and $u(x) = \mathcal{M}_r[u](x) + o(r^2)$. -/
theorem tugOfWar_viscosity_iff {d : ℕ} (hd : 0 < d) {p : ℝ} (hp : 2 ≤ p) {Ω : Set (Euc d)}
    {u : Euc d → ℝ} : IsPLaplaceSolOn p Ω (fun _ ↦ 0) u ↔ IsTugOfWarViscositySolOn d p Ω u := by
  rw [isPLaplaceSolOn_iff, IsTugOfWarViscositySolOn]
  exact and_congr (isPLaplaceSubsolOn_zero_iff_tugOfWar hd hp)
    (isPLaplaceSupersolOn_zero_iff_tugOfWar hd hp)
end Papers.arxiv_2412_19410
