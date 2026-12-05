module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Emil Dare, Markus Kiderlen, Christoph
   Thäle, "A Blaschke–Petkantschin formula for linear and affine subspaces with application to
   intersection probabilities", arXiv:2404.14253, https://arxiv.org/abs/2404.14253, DOI:
   https://doi.org/10.1016/j.na.2024.113672. Original paper copyright (c) 2025 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2404_14253.Defs
public import Papers.arxiv_2404_14253.RotationalReduction
public import Papers.arxiv_2404_14253.MainFormula
public import Papers.arxiv_2404_14253.MainFormulaBochner
public import Papers.arxiv_2404_14253.ClosedFormsAndAsymptotics
public import Mathlib.Probability.Distributions.Beta

import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.MeasureTheory.Function.JacobianOneDim
import Mathlib.MeasureTheory.Integral.Lebesgue.DominatedConvergence
import Mathlib.MeasureTheory.Measure.HasOuterApproxClosed
import TauCeti.Analysis.SpecialFunctions.Pow.Integral

/-!
# Section 6: Intersection Probabilities for Subspaces Tangent to the Unit Sphere

Section 6 (`\label{sec:Application2}`, `EmilMarkusChristoph.tex:707–882`) of Dare–Kiderlen–Thäle
(`arXiv:2404.14253`):
- Lemma 6.1 (`\label{cor:Sphere}`): `lemma_sphere_slice`.
- Theorem 6.2 (`\label{thm:Application2}`): `tangentSphereInterDensity_isProbabilityDensity`,
  `tangentSphereInterDist_map_eq_withDensity`, `tangentSphereInterDist_invSq_map_eq_beta`,
  `ae_transverse_tangentSphereProbMeasure`,
  `tangentSphereInterDist_map_fixedSubspace_eq_withDensity`.
- Corollary 6.3: `integrable_rpow_tangentSphereInterDist_iff`,
  `tangentSphereInterDist_expectation_top_of_gamma_zero`,
  `tangentSphereInterDist_expectation_of_pos`,
  `tangentSphereInterDist_expectation_div_sqrt_tendsto`, and
  `tangentSphereInter_nonvacuity_witness`.
-/

public section
noncomputable section
namespace Papers.arxiv_2404_14253

open MeasureTheory EuclideanSpace ProbabilityTheory Filter Set
open ENNReal (ofReal ofReal_mul ofReal_pos ofReal_ne_top ofReal_lt_top ofReal_le_ofReal
  ofReal_natCast ofReal_inv_of_pos ofReal_eq_ofReal_iff ofReal_zero)
open Real (rpow_neg rpow_natCast rpow_mul rpow_add rpow_nonneg rpow_pos_of_pos rpow_le_rpow
  rpow_le_rpow_of_nonpos rpow_le_rpow_of_exponent_ge rpow_one rpow_neg_one one_rpow div_rpow
  mul_rpow volume_Ioc)
open AffineGrassmannian (continuous_infDist_zero measurable_interLinear isOpen_transverseLinear
  continuousOn_interLinear continuous_mkOfPoint continuous_directionGrassmannian
  continuous_orthBasepoint infDist_zero_eq_norm_orthBasepoint orthBasepoint_mkOfPoint
  directionGrassmannian_mkOfPoint mkOfPoint_directionGrassmannian_orthBasepoint infDist_zero_rotAct
  ae_transverse_prod_probMeasure lintegral_tangentSphereProbMeasure)
open scoped ENNReal NNReal InnerProductSpace Topology MeasureTheory
open scoped EuclideanSpace.AffineGrassmannian

private abbrev dist0 {n k : ℕ} (E : AffineGrassmannian n k) : ℝ :=
  Metric.infDist (0 : EuclideanSpace ℝ (Fin n)) (E : Set _)
private abbrev kerS (n q γ : ℕ) (h r : ℝ) : ℝ :=
  r ^ (-((γ + 2 : ℕ) : ℝ)) * (1 - h ^ 2 / r ^ 2) ^ (((n - q : ℕ) : ℝ) / 2 - 1)
private abbrev νG (n q : ℕ) (h : q ≤ n) := Grassmannian.probMeasure n q h
private abbrev σT (n k : ℕ) (h : k < n) := AffineGrassmannian.tangentSphereProbMeasure n k h
private abbrev mkP {n k : ℕ} (M : Grassmannian n k) (v : EuclideanSpace ℝ (Fin n)) :=
  AffineGrassmannian.mkOfPoint M v
private abbrev interL {n q γ : ℕ} (h : γ ≤ n) (E : AffineGrassmannian n (n - q + γ))
    (L : Grassmannian n q) := AffineGrassmannian.interLinear h E L
private abbrev gP (n q γ : ℕ) := Grassmannian n q × Grassmannian n (n - q + γ)
private abbrev grP (n q γ : ℕ) := Grassmannian n q × AffineGrassmannian n (n - q + γ)
private abbrev prodM (n q γ : ℕ) (hqn : q < n) (hγq : γ < q) :=
  (νG n q hqn.le).prod (σT n (n - q + γ) (by omega))
private abbrev distP {n q γ : ℕ} (h : γ ≤ n) (p : grP n q γ) : ℝ := dist0 (interL h p.2 p.1)
private abbrev bPdf (n q γ : ℕ) := betaPDF (((γ : ℝ) + 1) / 2) (((n - q : ℕ) : ℝ) / 2)
private abbrev bVal (n q γ : ℕ) := beta (((γ : ℝ) + 1) / 2) (((n - q : ℕ) : ℝ) / 2)
private abbrev sliceInt {n q γ : ℕ} (hqn : q < n) (hγq : γ < q)
    (f : AffineGrassmannian n γ → ℝ≥0∞) (h : ℝ) : ℝ≥0∞ :=
  ∫⁻ L : Grassmannian n q, ∫⁻ M : Grassmannian n (n - q + γ), ∫⁻ u in
    Metric.sphere (0 : M.toSubmoduleᗮ) 1, f (interL (by omega : γ ≤ n) (mkP M (h • u.1)) L)
    ∂μHE[q - γ - 1] ∂νG n (n - q + γ) (by omega) ∂νG n q hqn.le

private lemma measurable_interDist0 {n q γ : ℕ} (hqn : q < n) (hγq : γ < q) :
    Measurable (distP (n := n) (q := q) (γ := γ) (by omega : γ ≤ n)) :=
  (continuous_infDist_zero n γ).measurable.comp ((measurable_interLinear (p := n - q + γ)
    (q := q) (by omega) (by omega)).comp measurable_swap)

/-! ### 1. Lemma 6.1 (`\label{cor:Sphere}`): Spherical Slicing Identity -/
section SphereSlice

private lemma infDist_mkOfPoint_smul_sphere {n k : ℕ} (M : Grassmannian n k) {h : ℝ}
    (hh : 0 ≤ h) {u : M.toSubmoduleᗮ} (hu : u ∈ Metric.sphere (0 : M.toSubmoduleᗮ) 1) :
    dist0 (mkP M (h • u).1) = h := by
  rw [Metric.mem_sphere, dist_zero_right] at hu; dsimp only [dist0, mkP]
  rw [infDist_zero_eq_norm_orthBasepoint, orthBasepoint_mkOfPoint, Submodule.coe_smul,
    Submodule.starProjection_eq_self_iff.mpr (M.toSubmoduleᗮ.smul_mem h u.2), norm_smul,
    Real.norm_of_nonneg hh, show ‖u.1‖ = 1 from hu, mul_one]

private lemma measurable_sphere_slice_family {n q γ : ℕ} (hqn : q < n) (hγq : γ < q)
    {f : AffineGrassmannian n γ → ℝ≥0∞} (hf : Measurable f) :
    Measurable fun a : ℝ × gP n q γ ↦ ∫⁻ u in Metric.sphere (0 : a.2.2.toSubmoduleᗮ) 1,
      f (interL (by omega : γ ≤ n) (mkP a.2.2 (a.1 • u.1)) a.2.1) ∂μHE[q - γ - 1] := by
  have hp : n - q + γ ≤ n := by omega
  let F : (ℝ × gP n q γ) × EuclideanSpace ℝ (Fin n) → ℝ≥0∞ :=
    fun a ↦ f (interL (by omega : γ ≤ n) (mkP a.1.2.2 (a.1.1 • a.2)) a.1.2.1)
  have hF : Measurable F := hf.comp ((measurable_interLinear (p := n - q + γ) (q := q)
    (by omega) (by omega)).comp (((continuous_mkOfPoint n (n - q + γ)).comp
      ((continuous_snd.comp (continuous_snd.comp continuous_fst)).prodMk
        ((continuous_fst.comp continuous_fst).smul continuous_snd))).measurable.prodMk
      (measurable_fst.comp (measurable_snd.comp measurable_fst))))
  have hm := measurable_lintegral_sphere_family (by omega : 0 < n - (n - q + γ))
    ((Grassmannian.orthComplEquiv hp).continuous.measurable.comp
      (measurable_snd.comp measurable_snd)) hF
  have heq : (fun a : ℝ × gP n q γ ↦ ∫⁻ u in Metric.sphere (0 : (Grassmannian.orthComplEquiv
        hp a.2.2).toSubmodule) 1, F (a, u.1) ∂μHE[n - (n - q + γ) - 1]) = fun a : ℝ × gP n q γ ↦
      ∫⁻ u in Metric.sphere (0 : a.2.2.toSubmoduleᗮ) 1, F (a, u.1) ∂μHE[q - γ - 1] := by
    ext a; rw [show q - γ - 1 = n - (n - q + γ) - 1 by omega]
    exact (fun (S₁ S₂ : Submodule ℝ (EuclideanSpace ℝ (Fin n))) (h : S₁ = S₂) ↦
      by subst h; rfl) _ _ (Grassmannian.toSubmodule_orthComplEquiv hp a.2.2)
  exact heq ▸ hm

private lemma measurable_sphere_slice_rhs {n q γ : ℕ} {g_I : ℝ → ℝ≥0∞} (hg_I : Measurable g_I) :
    Measurable fun h : ℝ ↦ ofReal (bpConst n q γ * sphereArea (n - γ) * h ^ (γ + 1)) *
      ∫⁻ r in Ioi h, ofReal (kerS n q γ h r) * g_I r := by
  let K : ℝ × ℝ → ℝ≥0∞ :=
    fun p ↦ if p.1 < p.2 then ofReal (kerS n q γ p.1 p.2) * g_I p.2 else 0
  have hK_m : Measurable K := Measurable.ite
    (isOpen_lt continuous_fst continuous_snd).measurableSet
    ((((measurable_snd.pow_const _).mul ((measurable_const.sub ((measurable_fst.pow_const 2).div
      (measurable_snd.pow_const 2))).pow_const _)).ennreal_ofReal).mul
      (hg_I.comp measurable_snd)) measurable_const
  have h_eq : (fun h : ℝ ↦ ∫⁻ r in Ioi h, ofReal (kerS n q γ h r) * g_I r) =
      fun h ↦ ∫⁻ r : ℝ, K (h, r) := funext fun h ↦ by
    rw [← lintegral_indicator measurableSet_Ioi]; refine lintegral_congr fun r ↦ ?_; dsimp [K]
    split_ifs with hhr <;> [rw [indicator_of_mem hhr]; rw [indicator_of_notMem hhr]]
  exact ((measurable_const.mul (measurable_id.pow_const _)).ennreal_ofReal).mul
    (h_eq ▸ hK_m.lintegral_prod_right')

private lemma sphere_slice_lhs_Ioc {n q γ : ℕ} (hqn : q < n) (hγq : γ < q)
    {f : AffineGrassmannian n γ → ℝ≥0∞} (hf : Measurable f) (H : ℝ) :
    (∫⁻ h in Ioc (0 : ℝ) H, ofReal (h ^ (q - γ - 1)) * sliceInt hqn hγq f h) =
    ∫⁻ L : Grassmannian n q, ∫⁻ E : AffineGrassmannian n (n - q + γ),
      f (interL (by omega : γ ≤ n) E L) * (Iic H).indicator (1 : ℝ → ℝ≥0∞) (dist0 E)
      ∂AffineGrassmannian.measure n (n - q + γ) (by omega) ∂νG n q hqn.le := by
  have ⟨hγn, hp⟩ : γ ≤ n ∧ n - q + γ ≤ n := by omega
  let Φ : ℝ × gP n q γ → ℝ≥0∞ := fun a ↦ ∫⁻ u in Metric.sphere (0 : a.2.2.toSubmoduleᗮ) 1,
    f (interL hγn (mkP a.2.2 (a.1 • u.1)) a.2.1) ∂μHE[q - γ - 1]
  have hΦ_m := measurable_sphere_slice_family hqn hγq hf
  have hm_prod : Measurable (Function.uncurry fun (h : ℝ) (p : gP n q γ) ↦ ofReal
      (h ^ (q - γ - 1)) * Φ (h, p)) := ((measurable_fst.pow_const _).ennreal_ofReal).mul hΦ_m
  have hm_Ioc : Measurable fun p : gP n q γ ↦
      ∫⁻ h in Ioc (0 : ℝ) H, ofReal (h ^ (q - γ - 1)) * Φ (h, p) := hm_prod.lintegral_prod_left'
  have hm_E (L : Grassmannian n q) : Measurable fun E : AffineGrassmannian n (n - q + γ) ↦
      f (interL hγn E L) * (Iic H).indicator (1 : ℝ → ℝ≥0∞) (dist0 E) :=
    (hf.comp ((measurable_interLinear (p := n - q + γ) (q := q) hγn (by omega)).comp
      (measurable_id.prodMk measurable_const))).mul ((measurable_const.indicator
      measurableSet_Iic).comp (continuous_infDist_zero n (n - q + γ)).measurable)
  calc _ = ∫⁻ h in Ioc (0 : ℝ) H, ∫⁻ p, ofReal (h ^ (q - γ - 1)) * Φ (h, p)
          ∂((νG n q hqn.le).prod (νG n (n - q + γ) hp)) :=
        setLIntegral_congr_fun measurableSet_Ioc fun h _ ↦ by
          have h_m : Measurable fun p ↦ Φ (h, p) :=
            hΦ_m.comp (measurable_const.prodMk measurable_id)
          dsimp only [sliceInt]
          rw [← lintegral_prod _ h_m.aemeasurable, ← lintegral_const_mul _ h_m]
    _ = ∫⁻ L, ∫⁻ M, ∫⁻ x : M.toSubmoduleᗮ, f (interL hγn (mkP M x.1) L) * (Iic H).indicator
          (1 : ℝ → ℝ≥0∞) (dist0 (mkP M x.1)) ∂volume ∂νG n (n - q + γ) hp ∂νG n q hqn.le := by
        rw [lintegral_lintegral_swap hm_prod.aemeasurable, lintegral_prod _ hm_Ioc.aemeasurable]
        refine lintegral_congr fun L ↦ lintegral_congr fun M ↦ ?_
        let g_LM : M.toSubmoduleᗮ → ℝ≥0∞ := fun x ↦
          f (interL hγn (mkP M x.1) L) * (Iic H).indicator 1 (dist0 (mkP M x.1))
        have hg_LM : Measurable g_LM := (hm_E L).comp ((continuous_mkOfPoint n (n - q + γ)).comp
          (continuous_const.prodMk continuous_subtype_val)).measurable
        change _ = ∫⁻ x : M.toSubmoduleᗮ, g_LM x ∂volume
        rw [lintegral_polar_submodule (by rw [finrank_orth_eq, M.finrank_eq]; omega)
          (by omega : 0 < q - γ) hg_LM, ← lintegral_indicator measurableSet_Ioc,
          ← lintegral_indicator measurableSet_Ioi]
        refine lintegral_congr fun h ↦ ?_; by_cases hh : 0 < h
        · rw [indicator_of_mem (s := Ioi 0) hh]; by_cases hhH : h ≤ H
          · rw [indicator_of_mem (s := Ioc 0 H) ⟨hh, hhH⟩]; congr 1
            exact setLIntegral_congr_fun Metric.isClosed_sphere.measurableSet fun u hu ↦ by
              dsimp only [g_LM]; rw [infDist_mkOfPoint_smul_sphere M hh.le hu,
                indicator_of_mem hhH, Pi.one_apply, mul_one, Submodule.coe_smul]
          · rw [indicator_of_notMem (s := Ioc 0 H) (fun c ↦ hhH c.2), eq_comm, mul_eq_zero]
            right; exact setLIntegral_eq_zero Metric.isClosed_sphere.measurableSet fun u hu ↦ by
              dsimp only [g_LM]; rw [infDist_mkOfPoint_smul_sphere M hh.le hu,
                indicator_of_notMem hhH, mul_zero]; rfl
        · rw [indicator_of_notMem (s := Ioi 0) hh,
            indicator_of_notMem (s := Ioc 0 H) (fun c ↦ hh c.1)]
    _ = _ := (lintegral_congr fun L ↦ AffineGrassmannian.lintegral_measure hp (hm_E L)).symm

private lemma jhWeightENNReal_ballIndicator_cov {n q γ : ℕ} (hγq : γ < q) {H r : ℝ} (hr : 0 < r) :
    ofReal (r ^ (q - γ - 1)) * jhWeightENNReal n q ((Iic H).indicator 1) r =
      ∫⁻ h in Ioc (0 : ℝ) H, if h < r then ofReal (h ^ (q - γ - 1)) *
        ofReal (h ^ (γ + 1) * kerS n q γ h r) else 0 := by
  let T := Ioo (0 : ℝ) 1 ∩ Iic (H / r); have hT_m : MeasurableSet T := by measurability
  have hind_T : (∫⁻ z in Ioo (0 : ℝ) 1, (Iic H).indicator (1 : ℝ → ℝ≥0∞) (r * z) *
        ofReal (z ^ q * (1 - z ^ 2) ^ (((n - q : ℕ) : ℝ) / 2 - 1))) =
      ∫⁻ z in T, ofReal (z ^ q * (1 - z ^ 2) ^ (((n - q : ℕ) : ℝ) / 2 - 1)) := by
    rw [← lintegral_indicator measurableSet_Ioo, ← lintegral_indicator hT_m]
    refine lintegral_congr fun z ↦ ?_
    simp only [indicator, T, mem_inter_iff, mem_Iic, le_div_iff₀' hr]; split_ifs <;> simp_all
  have himg : (fun z : ℝ ↦ r * z) '' T = Ioc (0 : ℝ) H ∩ Iio r := by
    ext h; simp only [mem_image, T, mem_inter_iff, mem_Ioo, mem_Iic, mem_Ioc, mem_Iio]
    exact ⟨fun ⟨z, ⟨⟨hz0, hz1⟩, hzHr⟩, h⟩ ↦ h ▸ ⟨⟨mul_pos hr hz0, (le_div_iff₀' hr).mp hzHr⟩,
      (mul_lt_iff_lt_one_right hr).mpr hz1⟩, fun ⟨⟨hh0, hhH⟩, hhr⟩ ↦ ⟨h / r,
        ⟨⟨div_pos hh0 hr, (div_lt_one hr).mpr hhr⟩, div_le_div_of_nonneg_right hhH hr.le⟩,
        mul_div_cancel₀ h hr.ne'⟩⟩
  let g_h : ℝ → ℝ≥0∞ :=
    fun h ↦ ofReal (r⁻¹ * (h / r) ^ q * (1 - (h / r) ^ 2) ^ (((n - q : ℕ) : ℝ) / 2 - 1))
  have hcov := lintegral_image_eq_lintegral_abs_deriv_mul hT_m (fun z _ ↦ by
    simpa using ((hasDerivAt_id z).const_mul r).hasDerivWithinAt)
    (fun _ _ _ _ hxy ↦ mul_left_cancel₀ hr.ne' hxy) g_h
  change ∫⁻ x in (fun z : ℝ ↦ r * z) '' T, g_h x = _ at hcov; rw [himg] at hcov
  have hT_eq : (∫⁻ z in T, ofReal (z ^ q * (1 - z ^ 2) ^ (((n - q : ℕ) : ℝ) / 2 - 1))) =
      ∫⁻ h in Ioc (0 : ℝ) H ∩ Iio r, g_h h := by
    rw [hcov]; refine setLIntegral_congr_fun hT_m fun z _ ↦ ?_; dsimp [g_h]
    rw [abs_of_pos hr, mul_div_cancel_left₀ z hr.ne', ← ofReal_mul hr.le]
    congr 1; field_simp [hr.ne']
  rw [jhWeightENNReal_apply, hind_T, hT_eq, ← lintegral_const_mul' _ _ ofReal_ne_top,
    ← lintegral_indicator (measurableSet_Ioc.inter measurableSet_Iio),
    ← lintegral_indicator measurableSet_Ioc]
  refine lintegral_congr fun h ↦ ?_; simp only [indicator, mem_inter_iff, mem_Iio]
  split_ifs with h1 h2 <;> (try first | rfl | tauto)
  rw [← ofReal_mul (pow_nonneg hr.le _), ← ofReal_mul (pow_nonneg h2.1.le _)]
  congr 1; dsimp only [kerS]
  rw [show 1 - (h / r) ^ 2 = 1 - h ^ 2 / r ^ 2 by ring, rpow_neg hr.le, rpow_natCast, div_pow,
    show h ^ q = h ^ (q - γ - 1) * h ^ (γ + 1) by rw [← pow_add]; congr 1; omega,
    show r ^ q = r ^ (q - γ - 1) * r ^ (γ + 1) by rw [← pow_add]; congr 1; omega,
    show r ^ (γ + 2) = r ^ (γ + 1) * r by ring]; field_simp [hr.ne']

private lemma sphere_slice_rhs_Ioc {n q γ : ℕ} (hqn : q < n) (hγq : γ < q)
    {g_I : ℝ → ℝ≥0∞} (hg_I : Measurable g_I) {H : ℝ} :
    (∫⁻ h in Ioc (0 : ℝ) H, ofReal (h ^ (q - γ - 1)) * (ofReal (bpConst n q γ *
        sphereArea (n - γ) * h ^ (γ + 1)) * ∫⁻ r in Ioi h, ofReal (kerS n q γ h r) * g_I r)) =
    ofReal (bpConst n q γ * sphereArea (n - γ)) * ∫⁻ r in Ioi (0 : ℝ),
      g_I r * ofReal (r ^ (q - γ - 1)) * jhWeightENNReal n q ((Iic H).indicator 1) r := by
  let K₀ : ℝ × ℝ → ℝ≥0∞ := fun p ↦ if p.1 < p.2 then
    ofReal (p.1 ^ (q - γ - 1)) * ofReal (p.1 ^ (γ + 1) * kerS n q γ p.1 p.2) else 0
  have hK₀_m : Measurable K₀ := Measurable.ite
    (isOpen_lt continuous_fst continuous_snd).measurableSet (((measurable_fst.pow_const
      _).ennreal_ofReal).mul (((measurable_fst.pow_const _).mul ((measurable_snd.pow_const _).mul
        ((measurable_const.sub ((measurable_fst.pow_const 2).div (measurable_snd.pow_const
          2))).pow_const _))).ennreal_ofReal)) measurable_const
  let K : ℝ × ℝ → ℝ≥0∞ := fun p ↦ K₀ p * g_I p.2
  have hK_m : Measurable K := hK₀_m.mul (hg_I.comp measurable_snd)
  calc _ = ofReal (bpConst n q γ * sphereArea (n - γ)) *
        ∫⁻ h in Ioc (0 : ℝ) H, ∫⁻ r in Ioi (0 : ℝ), K (h, r) := by
        rw [← lintegral_const_mul _ hK_m.lintegral_prod_right']
        refine setLIntegral_congr_fun measurableSet_Ioc fun h hh ↦ ?_
        rw [show ofReal (h ^ (q - γ - 1)) * (ofReal (bpConst n q γ * sphereArea (n - γ) *
              h ^ (γ + 1)) * ∫⁻ r in Ioi h, _) = ofReal (bpConst n q γ * sphereArea (n - γ)) *
            (ofReal (h ^ (q - γ - 1) * h ^ (γ + 1)) * ∫⁻ r in Ioi h, ofReal (kerS n q γ h r) *
              g_I r) by
          rw [ofReal_mul (mul_nonneg (bpConst_pos hqn hγq).le (sphereArea_nonneg _)),
            ofReal_mul (pow_nonneg hh.1.le _)]; ring]
        congr 1; rw [← lintegral_const_mul' _ _ ofReal_ne_top,
          ← lintegral_indicator measurableSet_Ioi, ← lintegral_indicator measurableSet_Ioi]
        refine lintegral_congr fun r ↦ ?_; dsimp only [K, K₀]; by_cases hhr : h < r
        · rw [indicator_of_mem hhr, indicator_of_mem (hh.1.trans hhr), ite_eq_left_iff.mpr
            (fun c ↦ absurd hhr c), ofReal_mul (pow_nonneg hh.1.le _),
            ofReal_mul (pow_nonneg hh.1.le _)]; ring
        · simp [indicator, hhr]
    _ = _ := by
        rw [lintegral_lintegral_swap (μ := volume.restrict (Ioc 0 H))
          (ν := volume.restrict (Ioi 0)) hK_m.aemeasurable]
        congr 1; refine (setLIntegral_congr_fun measurableSet_Ioi fun r hr ↦ ?_).symm
        rw [mul_assoc, jhWeightENNReal_ballIndicator_cov hγq hr, mul_comm (g_I r)]
        exact (lintegral_mul_const (g_I r)
          (hK₀_m.comp (measurable_id.prodMk measurable_const))).symm

private lemma lintegral_rpow_mul_jhBallWeight_lt_top {n q γ : ℕ} (hqn : q < n) (hγq : γ < q)
    {H : ℝ} (hH : 0 < H) :
    ∫⁻ r in Ioi (0 : ℝ), ofReal (r ^ (q - γ - 1) * jhBallWeight n q H r) < ⊤ := by
  let a := ((q + 1 : ℕ) : ℝ) / 2; let b := ((n - q : ℕ) : ℝ) / 2
  have hb_pos : 0 < b := div_pos (Nat.cast_pos.mpr (Nat.sub_pos_of_lt hqn)) two_pos
  have hjb_le (r : ℝ) : jhBallWeight n q H r ≤
      sphereArea (n + 1) / (sphereArea (q + 1) * sphereArea (n - q)) := by
    rw [jhBallWeight_apply]; split_ifs; · exact le_rfl
    · have hle := incompleteBeta_le_beta (x := (H / r) ^ 2) (a := a) (b := b)
        (by positivity) hb_pos
      rw [beta_half_natCast (Nat.succ_pos q) (Nat.sub_pos_of_lt hqn), Nat.succ_eq_add_one,
        show (q + 1) + (n - q) = n + 1 by omega, mul_div_assoc] at hle; linarith
  have h_part1 : ∫⁻ r in Ioc (0 : ℝ) (2 * H),
      ofReal (r ^ (q - γ - 1) * jhBallWeight n q H r) < ⊤ := by
    refine lt_of_le_of_lt (setLIntegral_mono' measurableSet_Ioc fun r hr ↦ ofReal_le_ofReal
      (mul_le_mul (pow_le_pow_left₀ hr.1.le hr.2 _) (hjb_le r) (jhBallWeight_nonneg hqn H r)
        (pow_nonneg (by positivity) _))) ?_
    rw [setLIntegral_const, volume_Ioc, sub_zero]
    exact ENNReal.mul_lt_top ofReal_lt_top ofReal_lt_top
  let C₁ := (1 / 2 : ℝ) * max 1 ((1 / 2 : ℝ) ^ (b - 1)) * (H ^ (q + 1) / a)
  have h_part2 : ∫⁻ r in Ioi (2 * H), ofReal (r ^ (q - γ - 1) * jhBallWeight n q H r) < ⊤ := by
    have hle : ∀ r ∈ Ioi (2 * H), ofReal (r ^ (q - γ - 1) * jhBallWeight n q H r) ≤
        ofReal C₁ * ofReal (r ^ (-((γ + 2 : ℕ) : ℝ))) := fun r hr ↦ by
      have hr2H : 2 * H < r := mem_Ioi.mp hr; have hr_pos : 0 < r := by linarith
      have hx : (H / r) ^ 2 ∈ Icc (0 : ℝ) (1 / 2) := ⟨sq_nonneg _, by
        have hdiv : H / r ≤ 1 / 2 := (div_le_div_iff₀ hr_pos two_pos).mpr (by linarith)
        nlinarith [div_nonneg hH.le hr_pos.le]⟩
      have hbeta := (incompleteBeta_le_max_one_half_rpow_mul (by positivity : 0 < a) hb_pos hx).2
      rw [show ((H / r) ^ 2) ^ a = H ^ (q + 1) / r ^ (q + 1) by
        rw [← rpow_natCast (H / r) 2, ← rpow_mul (div_nonneg hH.le hr_pos.le),
          show ((2 : ℕ) : ℝ) * a = ((q + 1 : ℕ) : ℝ) by dsimp [a]; push_cast; ring,
          div_rpow hH.le hr_pos.le, rpow_natCast, rpow_natCast]] at hbeta
      rw [← ofReal_mul (by positivity : 0 ≤ C₁)]
      refine ofReal_le_ofReal ((mul_le_mul_of_nonneg_left (by
        rw [jhBallWeight_apply, ite_eq_right_iff.mpr (fun h ↦ by linarith)]
        exact (mul_le_mul_of_nonneg_left hbeta (by norm_num)).trans_eq (by dsimp [C₁]; ring) :
          jhBallWeight n q H r ≤ C₁ / r ^ (q + 1)) (pow_nonneg hr_pos.le _)).trans_eq (by
        rw [rpow_neg hr_pos.le, rpow_natCast, show q + 1 = (q - γ - 1) + (γ + 2) by omega,
          pow_add]; field_simp [hr_pos.ne']))
    refine (setLIntegral_mono' measurableSet_Ioi hle).trans_lt ?_
    rw [lintegral_const_mul' _ _ ofReal_ne_top, TauCeti.lintegral_ofReal_rpow_Ioi_of_lt
      (by push_cast; linarith) (by positivity)]
    exact ENNReal.mul_lt_top ofReal_lt_top ofReal_lt_top
  rw [← Ioc_union_Ioi_eq_Ioi (by positivity : (0 : ℝ) ≤ 2 * H)]
  exact (lintegral_union_le _ _ _).trans_lt (ENNReal.add_lt_top.mpr ⟨h_part1, h_part2⟩)

private lemma ae_Ioi_zero_eq_of_setLIntegral_Ioc_eq {φ₁ φ₂ : ℝ → ℝ≥0∞}
    (hφ₁ : Measurable φ₁) (hφ₂ : Measurable φ₂)
    (heq : ∀ H : ℝ, 0 < H → (∫⁻ h in Ioc (0 : ℝ) H, φ₁ h) = (∫⁻ h in Ioc (0 : ℝ) H, φ₂ h)
      ∧ (∫⁻ h in Ioc (0 : ℝ) H, φ₂ h) < ⊤) : φ₁ =ᵐ[volume.restrict (Ioi (0 : ℝ))] φ₂ := by
  let μ := (volume : Measure ℝ).restrict (Ioi (0 : ℝ))
  let ν₁ := μ.withDensity φ₁; let ν₂ := μ.withDensity φ₂
  have hIoc0 (c : ℝ) (hc : 0 ≤ c) : ν₁ (Ioc 0 c) = ν₂ (Ioc 0 c) ∧ ν₂ (Ioc 0 c) < ⊤ := by
    rcases hc.eq_or_lt with rfl | hc0; · simp
    · dsimp only [ν₁, ν₂, μ]; rw [withDensity_apply _ measurableSet_Ioc,
        withDensity_apply _ measurableSet_Ioc, Measure.restrict_restrict measurableSet_Ioc,
        inter_eq_left.mpr Ioc_subset_Ioi_self]; exact heq c hc0
  have h_all (a b : ℝ) (hab : a < b) : ν₁ (Ioc a b) = ν₂ (Ioc a b) ∧ ν₁ (Ioc a b) ≠ ⊤ := by
    have hinter : Ioc a b ∩ Ioi (0 : ℝ) = Ioc (max a 0) (max b 0) := by
      ext x; simp only [mem_inter_iff, mem_Ioc, mem_Ioi, max_lt_iff, le_max_iff]
      exact ⟨fun ⟨⟨h1, h2⟩, h3⟩ ↦ ⟨⟨h1, h3⟩, Or.inl h2⟩,
        fun ⟨⟨h1, h2⟩, h⟩ ↦ h.elim (fun h3 ↦ ⟨⟨h1, h3⟩, h2⟩) (fun _ ↦ by linarith)⟩
    have hdiff : Ioc 0 (max b 0) \ Ioc 0 (max a 0) = Ioc (max a 0) (max b 0) := by
      ext x; simp only [Set.mem_sdiff, mem_Ioc, not_and, not_le]
      exact ⟨fun ⟨⟨h1, h2⟩, h3⟩ ↦ ⟨h3 h1, h2⟩,
        fun ⟨h1, h2⟩ ↦ ⟨⟨(le_max_right a 0).trans_lt h1, h2⟩, fun _ ↦ h1⟩⟩
    have h_rew (φ : ℝ → ℝ≥0∞) :
        μ.withDensity φ (Ioc a b) = μ.withDensity φ (Ioc (max a 0) (max b 0)) := by
      dsimp only [μ]; rw [withDensity_apply _ measurableSet_Ioc,
        withDensity_apply _ measurableSet_Ioc, Measure.restrict_restrict measurableSet_Ioc,
        Measure.restrict_restrict measurableSet_Ioc, hinter,
        inter_eq_left.mpr (fun _ hx ↦ (le_max_right a 0).trans_lt (mem_Ioc.mp hx).1)]
    obtain ⟨ha1, ha2⟩ := hIoc0 (max a 0) (le_max_right a 0)
    obtain ⟨hb1, hb2⟩ := hIoc0 (max b 0) (le_max_right b 0)
    have hle : max a 0 ≤ max b 0 := max_le (hab.le.trans (le_max_left b 0)) (le_max_right b 0)
    dsimp only [ν₁, ν₂]; rw [h_rew φ₁, h_rew φ₂, ← hdiff,
      measure_sdiff (Ioc_subset_Ioc_right hle) nullMeasurableSet_Ioc (ha1 ▸ ha2).ne,
      measure_sdiff (Ioc_subset_Ioc_right hle) nullMeasurableSet_Ioc ha2.ne, ha1, hb1]
    exact ⟨rfl, (tsub_le_self.trans_lt (hb1 ▸ hb2)).ne⟩
  exact (withDensity_eq_iff_of_sigmaFinite hφ₁.aemeasurable hφ₂.aemeasurable).mp
    (Measure.ext_of_Ioc' ν₁ ν₂ (fun _ _ h ↦ (h_all _ _ h).2) fun _ _ h ↦ (h_all _ _ h).1)

private lemma sphere_slice_Ioc_eq_general {n q γ : ℕ} (hn : 2 ≤ n) (hq1 : 1 ≤ q) (hqn : q < n)
    (hγq : γ < q) {f : AffineGrassmannian n γ → ℝ≥0∞} {g_I : ℝ → ℝ≥0∞}
    (hf : Measurable f) (hg_I_m : Measurable g_I)
    (hg_I_eq : ∀ E : AffineGrassmannian n γ, f E = g_I (dist0 E)) (H : ℝ) :
    (∫⁻ h in Ioc (0 : ℝ) H, ofReal (h ^ (q - γ - 1)) * sliceInt hqn hγq f h) =
    ofReal (bpConst n q γ * sphereArea (n - γ)) * ∫⁻ r in Ioi (0 : ℝ),
      g_I r * ofReal (r ^ (q - γ - 1)) * jhWeightENNReal n q ((Iic H).indicator 1) r := by
  have hH_I : Measurable ((Iic H).indicator (1 : ℝ → ℝ≥0∞)) :=
    measurable_const.indicator measurableSet_Iic
  let g₁ : ℝ → ℝ≥0∞ := fun r ↦
    g_I r * ofReal (r ^ (-((n - q : ℕ) : ℝ))) * jhWeightENNReal n q ((Iic H).indicator 1) r
  have hg₁ : Measurable g₁ := (hg_I_m.mul ((measurable_id'.pow_const _).ennreal_ofReal)).mul
    (measurable_jhWeightENNReal n q hH_I)
  rw [sphere_slice_lhs_Ioc hqn hγq hf H, theorem_general_lintegral hn hq1 hqn hγq hH_I
    (fun _ ↦ rfl) hf, lintegral_congr (fun E ↦ by rw [hg_I_eq E]),
    AffineGrassmannian.lintegral_infDist_zero_measure (by omega : γ < n) hg₁, ← mul_assoc,
    ← ofReal_mul (bpConst_pos hqn hγq).le]
  congr 1; refine setLIntegral_congr_fun measurableSet_Ioi fun r hr ↦ ?_; have hr_pos : 0 < r := hr
  have hpow_r : ofReal (r ^ (-((n - q : ℕ) : ℝ))) * ofReal (r ^ (n - γ - 1)) =
      ofReal (r ^ (q - γ - 1)) := by
    rw [← ofReal_mul (rpow_nonneg hr_pos.le _), rpow_neg hr_pos.le, rpow_natCast,
      show n - γ - 1 = (n - q) + (q - γ - 1) by omega, pow_add]
    congr 1; field_simp [hr_pos.ne']
  dsimp only [g₁]; rw [mul_right_comm _ (ofReal (r ^ (-((n - q : ℕ) : ℝ)))),
    mul_assoc _ _ (ofReal (r ^ (n - γ - 1))), hpow_r, mul_right_comm]

/-- **Lemma 6.1 (`\label{cor:Sphere}`, `EmilMarkusChristoph.tex:722–739`)**:
Radial slicing identity for spherical sections of bounded rotation-invariant functions on
$A(n, \gamma)$ for Lebesgue almost every radius $h > 0$. -/
theorem lemma_sphere_slice {n q γ : ℕ} (hn : 2 ≤ n) (hq1 : 1 ≤ q) (hqn : q < n) (hγq : γ < q)
    {f : AffineGrassmannian n γ → ℝ≥0∞} {f_I : ℝ → ℝ≥0∞} (hf : Measurable f)
    (hf_eq : ∀ E : AffineGrassmannian n γ,
      f E = f_I (Metric.infDist (0 : EuclideanSpace ℝ (Fin n)) (E : Set _)))
    {C : ℝ≥0∞} (hC : C < ⊤) (hbound : ∀ r : ℝ, f_I r ≤ C) :
    ∀ᵐ h : ℝ ∂(volume.restrict (Set.Ioi (0 : ℝ))),
      (∫⁻ L : Grassmannian n q, ∫⁻ M : Grassmannian n (n - q + γ),
        ∫⁻ u in Metric.sphere (0 : M.toSubmoduleᗮ) 1,
          f (AffineGrassmannian.interLinear (by omega : γ ≤ n)
            (AffineGrassmannian.mkOfPoint M (h • u.1)) L) ∂μHE[q - γ - 1]
        ∂Grassmannian.probMeasure n (n - q + γ) (by omega) ∂Grassmannian.probMeasure n q hqn.le) =
      ENNReal.ofReal (bpConst n q γ * sphereArea (n - γ) * h ^ (γ + 1)) *
        ∫⁻ r in Set.Ioi h, ENNReal.ofReal (r ^ (-((γ + 2 : ℕ) : ℝ)) *
          (1 - h ^ 2 / r ^ 2) ^ (((n - q : ℕ) : ℝ) / 2 - 1)) * f_I r := by
  have hγn : γ ≤ n := by omega
  obtain ⟨g_I, hg_I_m, hg_I_eq⟩ := exists_measurable_radialProfile hn (by omega : γ < n) hf
    ((isRotationInvariant_iff f).mpr fun g E ↦ by rw [hf_eq, hf_eq, infDist_zero_rotAct])
  let M₀ := Grassmannian.stdCoord n γ hγn
  have hpos_std : 0 < Module.finrank ℝ M₀.toSubmoduleᗮ := by
    rw [finrank_orth_eq, M₀.finrank_eq]; omega
  let u₀ := stdOrthonormalBasis ℝ M₀.toSubmoduleᗮ ⟨0, hpos_std⟩
  have hu₀ : u₀ ∈ Metric.sphere (0 : M₀.toSubmoduleᗮ) 1 := by
    rw [Metric.mem_sphere, dist_zero_right]
    exact (stdOrthonormalBasis ℝ M₀.toSubmoduleᗮ).orthonormal.1 _
  have hf_g_eq (r : ℝ) (hr : 0 ≤ r) : f_I r = g_I r := by
    let E₀ := mkP M₀ (r • u₀.1)
    have hdist : dist0 E₀ = r := infDist_mkOfPoint_smul_sphere _ hr hu₀
    dsimp only [dist0] at hdist; have hfg := (hf_eq E₀).symm.trans (hg_I_eq E₀); rwa [hdist] at hfg
  let LHS := sliceInt hqn hγq f
  let RHS_g : ℝ → ℝ≥0∞ := fun h ↦ ofReal (bpConst n q γ * sphereArea (n - γ) * h ^ (γ + 1)) *
    ∫⁻ r in Ioi h, ofReal (kerS n q γ h r) * g_I r
  have heq_Ioc (H : ℝ) (hH : 0 < H) : (∫⁻ h in Ioc (0 : ℝ) H, ofReal (h ^ (q - γ - 1)) * LHS h) =
      (∫⁻ h in Ioc (0 : ℝ) H, ofReal (h ^ (q - γ - 1)) * RHS_g h) ∧
      (∫⁻ h in Ioc (0 : ℝ) H, ofReal (h ^ (q - γ - 1)) * RHS_g h) < ⊤ := by
    have h1 := sphere_slice_Ioc_eq_general hn hq1 hqn hγq hf hg_I_m hg_I_eq H
    have h2 := sphere_slice_rhs_Ioc hqn hγq hg_I_m (H := H)
    let g₂ : ℝ → ℝ≥0∞ := fun r ↦ ofReal (r ^ (q - γ - 1) * jhBallWeight n q H r)
    refine ⟨h1.trans h2.symm, ?_⟩; rw [h2]; refine ENNReal.mul_lt_top ofReal_lt_top ?_
    calc _ ≤ ∫⁻ r in Ioi (0 : ℝ), C * g₂ r := setLIntegral_mono' measurableSet_Ioi fun r hr ↦ by
            rw [jhWeightENNReal_ballIndicator hqn hH (mem_Ioi.mp hr).le, mul_assoc,
              ← ofReal_mul (pow_nonneg (mem_Ioi.mp hr).le _)]
            exact mul_le_mul' (hf_g_eq r (mem_Ioi.mp hr).le ▸ hbound r) le_rfl
      _ = C * ∫⁻ r in Ioi (0 : ℝ), g₂ r := lintegral_const_mul' C g₂ hC.ne
      _ < ⊤ := ENNReal.mul_lt_top hC (lintegral_rpow_mul_jhBallWeight_lt_top hqn hγq hH)
  have hm_lhs : Measurable LHS := ((measurable_sphere_slice_family hqn hγq hf).comp
    ((measurable_fst.comp measurable_fst).prodMk ((measurable_snd.comp measurable_fst).prodMk
      measurable_snd))).lintegral_prod_right'.lintegral_prod_right'
  have hae := ae_Ioi_zero_eq_of_setLIntegral_Ioc_eq
    (((measurable_id.pow_const _).ennreal_ofReal).mul hm_lhs)
    (((measurable_id.pow_const _).ennreal_ofReal).mul
      (measurable_sphere_slice_rhs hg_I_m)) heq_Ioc
  filter_upwards [hae, ae_restrict_mem measurableSet_Ioi] with h h_eq hh
  refine ((ENNReal.mul_right_inj (ofReal_pos.mpr (pow_pos (mem_Ioi.mp hh) _)).ne'
    ofReal_ne_top).mp h_eq).trans ?_
  dsimp only [RHS_g]; congr 1
  exact setLIntegral_congr_fun measurableSet_Ioi fun r hr ↦ by
    rw [hf_g_eq r ((mem_Ioi.mp hh).trans hr).le]

end SphereSlice

/-! ### 2. Theorem 6.2 (`\label{thm:Application2}`): Tangent-Sphere Intersection Distribution -/
section TangentSphereDistribution

private abbrev ρT (n q γ : ℕ) := tangentSphereInterDensity n q γ

private lemma lintegral_tangentSphereDensity_mul (n q γ : ℕ) (g : ℝ → ℝ≥0∞) :
    (∫⁻ r : ℝ, ofReal (ρT n q γ r) * g r) = ∫⁻ r in Ioi (1 : ℝ), ofReal (ρT n q γ r) * g r := by
  rw [← lintegral_add_compl _ measurableSet_Ioi, setLIntegral_eq_zero measurableSet_Ioi.compl
    (fun r hr ↦ by dsimp only [ρT]; rw [tangentSphereInterDensity_apply, ite_eq_right_iff.mpr
      (fun (h : 1 < r) ↦ absurd h hr), ofReal_zero, zero_mul]; rfl), add_zero]

private lemma tangentSphereInterDensity_change_of_var {n q γ : ℕ} (hqn : q < n) (hγq : γ < q)
    (g : ℝ → ℝ≥0∞) : (∫⁻ r in Ioi (1 : ℝ), g (r ^ (-2 : ℝ)) * ofReal (ρT n q γ r)) =
      ∫⁻ x in Ioo (0 : ℝ) 1, g x * bPdf n q γ x := by
  let Φ : ℝ → ℝ := fun r ↦ r ^ (-2 : ℝ)
  have hΦ_eq {r : ℝ} (hr : 0 < r) : Φ r = (r ^ 2)⁻¹ := by
    dsimp [Φ]; rw [show (-2 : ℝ) = -((2 : ℕ) : ℝ) by norm_num, rpow_neg hr.le]; norm_cast
  have hΦ_img : Φ '' Ioi (1 : ℝ) = Ioo (0 : ℝ) 1 := by
    ext x; simp only [mem_image, mem_Ioi, mem_Ioo]
    refine ⟨fun ⟨r, hr, h⟩ ↦ h ▸ ?_, fun ⟨hx0, hx1⟩ ↦ ⟨(Real.sqrt x)⁻¹, (one_lt_inv₀
      (Real.sqrt_pos.mpr hx0)).mpr ((Real.sqrt_lt_sqrt hx0.le hx1).trans_eq Real.sqrt_one), ?_⟩⟩
    · have hr0 := zero_lt_one.trans hr; rw [hΦ_eq hr0]
      exact ⟨inv_pos.mpr (sq_pos_of_pos hr0), inv_lt_one_of_one_lt₀ (by nlinarith)⟩
    · rw [hΦ_eq (inv_pos.mpr (Real.sqrt_pos.mpr hx0)), inv_pow, inv_inv, Real.sq_sqrt hx0.le]
  have hΦ_inj : InjOn Φ (Ioi 1) := fun r₁ hr₁ r₂ hr₂ h ↦ by
    have h1 := zero_lt_one.trans (mem_Ioi.mp hr₁); have h2 := zero_lt_one.trans hr₂
    rw [hΦ_eq h1, hΦ_eq h2, inv_inj] at h; exact (sq_eq_sq₀ h1.le h2.le).mp h
  have hΦ_deriv : ∀ r ∈ Ioi (1 : ℝ), HasDerivWithinAt Φ (-2 * r ^ (-3 : ℝ)) (Ioi 1) r :=
    fun r hr ↦ (show (-2 : ℝ) * r ^ ((-2 : ℝ) - 1) = -2 * r ^ (-3 : ℝ) by norm_num) ▸
      (Real.hasDerivAt_rpow_const (Or.inl
        (zero_lt_one.trans (mem_Ioi.mp hr)).ne')).hasDerivWithinAt
  have hcov := lintegral_image_eq_lintegral_abs_deriv_mul measurableSet_Ioi hΦ_deriv hΦ_inj
    (fun x ↦ g x * bPdf n q γ x)
  rw [hΦ_img] at hcov; dsimp only [Φ] at hcov; rw [hcov]
  refine setLIntegral_congr_fun measurableSet_Ioi fun r hr ↦ ?_
  have hr1 : 1 < r := mem_Ioi.mp hr; have hr0 : 0 < r := zero_lt_one.trans hr1
  rw [← mul_assoc, mul_comm (ofReal |-2 * r ^ (-3 : ℝ)|) (g (r ^ (-2 : ℝ))), mul_assoc]
  congr 1; change ofReal (ρT n q γ r) = ofReal |-2 * r ^ (-3 : ℝ)| * bPdf n q γ (Φ r)
  have hposΦ : 0 < Φ r := by rw [hΦ_eq hr0]; positivity
  have hlt1Φ : Φ r < 1 := by rw [hΦ_eq hr0]; exact inv_lt_one_of_one_lt₀ (by nlinarith)
  have hinvB : 1 / bVal n q γ = fixedSubspaceConst n q γ / 2 := by
    dsimp only [bVal]; rw [show ((γ : ℝ) + 1) / 2 = ((γ + 1 : ℕ) : ℝ) / 2 by push_cast; ring,
      beta_half_natCast (Nat.succ_pos γ) (Nat.sub_pos_of_lt hqn),
      show (γ + 1) + (n - q) = n - (q - γ) + 1 by omega, fixedSubspaceConst_def]
    field_simp [sphereArea_ne_zero (Nat.succ_pos γ), sphereArea_ne_zero (Nat.sub_pos_of_lt hqn),
      sphereArea_ne_zero (Nat.succ_pos (n - (q - γ)))]
  have hadd : r ^ (-3 : ℝ) * r ^ (1 - (γ : ℝ)) = r ^ (-((γ + 2 : ℕ) : ℝ)) := by
    rw [← rpow_add hr0]; congr 1; push_cast; ring
  have hpow_r : 2 * r ^ (-3 : ℝ) * (1 / bVal n q γ * (Φ r) ^ (((γ : ℝ) + 1) / 2 - 1)) =
      fixedSubspaceConst n q γ * r ^ (-((γ + 2 : ℕ) : ℝ)) := by
    dsimp [Φ]; rw [← rpow_mul hr0.le, show (-2 : ℝ) * (((γ : ℝ) + 1) / 2 - 1) = 1 - γ by ring,
      hinvB, ← hadd]; ring
  dsimp only [bPdf, ρT]; dsimp only [bVal] at hpow_r
  rw [abs_mul, abs_neg, abs_two, abs_of_pos (rpow_pos_of_pos hr0 _), betaPDF_of_pos_lt_one hposΦ
    hlt1Φ, ← ofReal_mul (by positivity), tangentSphereInterDensity_apply, ite_eq_left_iff.mpr
    (fun c ↦ absurd hr1 c), show 1 - Φ r = 1 - 1 / r ^ 2 by rw [hΦ_eq hr0, one_div]]
  congr 1; rw [← hpow_r]; ring

/-- **Theorem 6.2 (`\label{thm:Application2}`, `EmilMarkusChristoph.tex:812–816`)**:
For $0 \le \gamma < q < n$, `tangentSphereInterDensity n q γ` integrates to $1$ on $\mathbb{R}$. -/
theorem tangentSphereInterDensity_isProbabilityDensity {n q γ : ℕ}
    (hqn : q < n) (hγq : γ < q) :
    ∫⁻ r : ℝ, ENNReal.ofReal (tangentSphereInterDensity n q γ r) = 1 := by
  rw [show (∫⁻ r : ℝ, ofReal (ρT n q γ r)) = ∫⁻ r in Ioi (1 : ℝ), (1 : ℝ≥0∞) * ofReal (ρT n q γ r)
      by simpa only [mul_one, one_mul] using lintegral_tangentSphereDensity_mul n q γ (fun _ ↦ 1),
    tangentSphereInterDensity_change_of_var hqn hγq (fun _ ↦ 1),
    show (∫⁻ x in Ioo (0 : ℝ) 1, (1 : ℝ≥0∞) * bPdf n q γ x) = ∫⁻ x : ℝ, bPdf n q γ x by
      rw [lintegral_betaPDF]; exact setLIntegral_congr_fun measurableSet_Ioo fun x hx ↦ by
        dsimp only [bPdf]; rw [one_mul, betaPDF_of_pos_lt_one hx.1 hx.2]]
  exact lintegral_betaPDF_eq_one (by positivity)
    (div_pos (Nat.cast_pos.mpr (Nat.sub_pos_of_lt hqn)) two_pos)

private lemma lintegral_tangentSphere_density_scaling {n q γ : ℕ} (hqn : q < n) (hγq : γ < q)
    {h : ℝ} (hh : 0 < h) (f_I : ℝ → ℝ≥0∞) :
    ofReal (bpConst n q γ * sphereArea (n - γ) * h ^ (γ + 1)) *
        (∫⁻ r in Ioi h, ofReal (kerS n q γ h r) * f_I r) =
      ofReal (sphereArea (q - γ)) * ∫⁻ t in Ioi (1 : ℝ), ofReal (ρT n q γ t) * f_I (h * t) := by
  have himg : (fun t : ℝ ↦ h * t) '' Ioi (1 : ℝ) = Ioi h := by
    ext r; simp only [mem_image, mem_Ioi]; exact ⟨fun ⟨t, ht, heq⟩ ↦ heq ▸ by nlinarith,
      fun hr ↦ ⟨r / h, (one_lt_div hh).mpr hr, mul_div_cancel₀ r hh.ne'⟩⟩
  have hcov := lintegral_image_eq_lintegral_abs_deriv_mul (measurableSet_Ioi (a := (1 : ℝ)))
    (fun t _ ↦ by simpa using ((hasDerivAt_id t).const_mul h).hasDerivWithinAt)
    (fun _ _ _ _ hxy ↦ mul_left_cancel₀ hh.ne' hxy) (fun r ↦ ofReal (kerS n q γ h r) * f_I r)
  change ∫⁻ x in (fun t : ℝ ↦ h * t) '' Ioi 1, _ = _ at hcov; rw [himg] at hcov
  rw [hcov, ← lintegral_const_mul' _ _ ofReal_ne_top, ← lintegral_const_mul' _ _ ofReal_ne_top]
  refine setLIntegral_congr_fun measurableSet_Ioi fun t ht ↦ ?_
  have ht1 : 1 < t := mem_Ioi.mp ht; have ht0 : 0 < t := zero_lt_one.trans ht1
  have h_const : bpConst n q γ * sphereArea (n - γ) = sphereArea (q - γ) *
      fixedSubspaceConst n q γ := by
    rw [bpConst_def, fixedSubspaceConst_def]
    field_simp [sphereArea_ne_zero (by omega : 0 < n - γ), sphereArea_ne_zero (by omega :
      0 < q - γ), sphereArea_ne_zero (Nat.succ_pos (n - (q - γ)))]
  have hrpow : h ^ (γ + 1) * (h * (h * t) ^ (-((γ + 2 : ℕ) : ℝ))) =
      t ^ (-((γ + 2 : ℕ) : ℝ)) := by
    rw [mul_rpow hh.le ht0.le, rpow_neg hh.le, rpow_natCast,
      show h ^ (γ + 2) = h ^ (γ + 1) * h by ring]; field_simp [hh.ne']
  rw [abs_of_pos hh, ← mul_assoc, ← mul_assoc, ← mul_assoc,
    ← ofReal_mul (mul_nonneg (mul_nonneg (bpConst_pos hqn hγq).le (sphereArea_nonneg _))
      (pow_nonneg hh.le _)),
    ← ofReal_mul (mul_nonneg (mul_nonneg (mul_nonneg (bpConst_pos hqn hγq).le
      (sphereArea_nonneg _)) (pow_nonneg hh.le _)) hh.le),
    ← ofReal_mul (sphereArea_nonneg _)]
  congr 2; dsimp only [kerS, ρT]
  rw [tangentSphereInterDensity_apply, ite_eq_left_iff.mpr (fun c ↦ absurd ht1 c),
    show 1 - h ^ 2 / (h * t) ^ 2 = 1 - 1 / t ^ 2 by field_simp [hh.ne', ht0.ne'],
    show bpConst n q γ * sphereArea (n - γ) * h ^ (γ + 1) * h *
      ((h * t) ^ (-((γ + 2 : ℕ) : ℝ)) * (1 - 1 / t ^ 2) ^ (((n - q : ℕ) : ℝ) / 2 - 1)) =
      sphereArea (q - γ) * (fixedSubspaceConst n q γ *
        (h ^ (γ + 1) * (h * (h * t) ^ (-((γ + 2 : ℕ) : ℝ)))) *
        (1 - 1 / t ^ 2) ^ (((n - q : ℕ) : ℝ) / 2 - 1)) by rw [h_const]; ring, hrpow]

private lemma exists_tendsto_one_of_ae_Ioi {P : ℝ → Prop}
    (hP : ∀ᵐ h : ℝ ∂(volume.restrict (Ioi (0 : ℝ))), P h) :
    ∃ h : ℕ → ℝ, (∀ k, 0 < h k) ∧ (∀ k, P (h k)) ∧ Tendsto h atTop (𝓝 1) := by
  have hk1 (k : ℕ) : 1 / ((k : ℝ) + 2) < 1 :=
    (div_lt_one (by positivity)).mpr (by linarith [show (0 : ℝ) ≤ k from Nat.cast_nonneg k])
  have hex (k : ℕ) : ∃ x ∈ Ioo (1 - 1 / ((k : ℝ) + 2)) (1 + 1 / ((k : ℝ) + 2)), P x := by
    let I := Ioo (1 - 1 / ((k : ℝ) + 2)) (1 + 1 / ((k : ℝ) + 2))
    have hI_pos : (volume.restrict (Ioi (0 : ℝ))) I ≠ 0 := by
      rw [Measure.restrict_apply measurableSet_Ioo, inter_eq_left.mpr (fun x hx ↦ mem_Ioi.mpr
        (by linarith [hk1 k, (mem_Ioo.mp hx).1])), Real.volume_Ioo]
      exact (ofReal_pos.mpr (by linarith [show (0 : ℝ) < 1 / ((k : ℝ) + 2) by positivity])).ne'
    by_contra hnone; exact hI_pos (measure_mono_null (show I ⊆ {x | ¬ P x} from
      fun x hx hPx ↦ hnone ⟨x, hx, hPx⟩) (ae_iff.mp hP))
  choose h hhI hhP using hex
  have hdiv : Tendsto (fun k : ℕ ↦ 1 / ((k : ℝ) + 2)) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds)
  exact ⟨h, fun k ↦ by linarith [hk1 k, (hhI k).1], hhP, tendsto_of_tendsto_of_tendsto_of_le_of_le
    (by simpa using (tendsto_const_nhds (x := (1 : ℝ))).sub hdiv)
    (by simpa using (tendsto_const_nhds (x := (1 : ℝ))).add hdiv)
    (fun k ↦ (hhI k).1.le) (fun k ↦ (hhI k).2.le)⟩

private lemma continuous_scale_orthBasepoint (n k : ℕ) :
    Continuous (fun p : ℝ × AffineGrassmannian n k ↦
      mkP p.2.directionGrassmannian (p.1 • p.2.orthBasepoint)) :=
  (continuous_mkOfPoint n k).comp (((continuous_directionGrassmannian n k).comp
    continuous_snd).prodMk (continuous_fst.smul ((continuous_orthBasepoint n k).comp
    continuous_snd)))

private lemma measurable_inter_scale {n q γ : ℕ} (hqn : q < n) (hγq : γ < q)
    {f : AffineGrassmannian n γ → ℝ≥0∞} (hf : Measurable f) (t : ℝ) :
    Measurable fun p : grP n q γ ↦
      f (interL (by omega : γ ≤ n) (mkP p.2.directionGrassmannian (t • p.2.orthBasepoint)) p.1) :=
  hf.comp ((measurable_interLinear (p := n - q + γ) (q := q) (by omega) (by omega)).comp
    ((((continuous_scale_orthBasepoint n (n - q + γ)).comp
      (continuous_const.prodMk continuous_snd)).measurable).prodMk measurable_fst))

private lemma lintegral_tangentSphere_scaleFlat {n q γ : ℕ} (hqn : q < n) (hγq : γ < q)
    {f : AffineGrassmannian n γ → ℝ≥0∞} (hf : Measurable f) (t : ℝ) :
    sliceInt hqn hγq f t = ofReal (sphereArea (q - γ)) * ∫⁻ p : grP n q γ,
      f (interL (by omega : γ ≤ n) (mkP p.2.directionGrassmannian (t • p.2.orthBasepoint)) p.1)
      ∂prodM n q γ hqn hγq := by
  have ⟨hγn, hpn⟩ : γ ≤ n ∧ n - q + γ < n := by omega
  have hm_t := measurable_inter_scale hqn hγq hf t
  have h_in (L : Grassmannian n q) : (∫⁻ M : Grassmannian n (n - q + γ), ∫⁻ u in Metric.sphere
        (0 : M.toSubmoduleᗮ) 1, f (interL hγn (mkP M (t • u.1)) L) ∂μHE[q - γ - 1]
        ∂νG n (n - q + γ) (by omega)) = ofReal (sphereArea (q - γ)) * ∫⁻ E : AffineGrassmannian
        n (n - q + γ), f (interL hγn (mkP E.directionGrassmannian (t • E.orthBasepoint)) L)
        ∂σT n (n - q + γ) hpn := by
    have hm_L_in : Measurable fun E : AffineGrassmannian n (n - q + γ) ↦
        f (interL hγn (mkP E.directionGrassmannian (t • E.orthBasepoint)) L) :=
      hm_t.comp ((measurable_const (a := L)).prodMk measurable_id)
    have htan := (show n - (n - q + γ) = q - γ by omega) ▸
      lintegral_tangentSphereProbMeasure hpn hm_L_in
    have hpos_ω : 0 < sphereArea (q - γ) := sphereArea_pos (by omega)
    rw [lintegral_congr fun M ↦ setLIntegral_congr_fun Metric.isClosed_sphere.measurableSet
      fun v _ ↦ congrArg (fun E ↦ f (interL hγn E L)) (show mkP M (t • v.1) = mkP (mkP M
        v.1).directionGrassmannian (t • (mkP M v.1).orthBasepoint) by
          dsimp only [mkP]; rw [directionGrassmannian_mkOfPoint, orthBasepoint_mkOfPoint,
            Submodule.starProjection_eq_self_iff.mpr v.2])]
    rw [htan, ← mul_assoc, ofReal_inv_of_pos hpos_ω,
      ENNReal.mul_inv_cancel (ofReal_pos.mpr hpos_ω).ne' ofReal_ne_top, one_mul]
  dsimp only [sliceInt]; simp_rw [h_in]
  rw [lintegral_const_mul' _ _ ofReal_ne_top, ← lintegral_prod _ hm_t.aemeasurable]

private lemma ae_transverse_prod_tangentSphere {n q γ : ℕ} (hqn : q < n) (hγq : γ < q) :
    ∀ᵐ p : grP n q γ ∂prodM n q γ hqn hγq,
      p.2.toAffineSubspace.direction ⊔ p.1.toSubmodule = ⊤ := by
  have hm := (isOpen_transverseLinear n (n - q + γ) q (by omega)).measurableSet
  have hae := ae_transverse_prod_probMeasure (by omega : n - q + γ ≤ n) hqn.le (by omega)
    (σT n (n - q + γ) (by omega))
  rw [ae_iff] at hae ⊢; change prodM n q γ hqn hγq
    {p | p.2.toAffineSubspace.direction ⊔ p.1.toSubmodule = ⊤}ᶜ = 0
  rw [show {p : grP n q γ | p.2.toAffineSubspace.direction ⊔ p.1.toSubmodule = ⊤}ᶜ = Prod.swap ⁻¹'
      {x : AffineGrassmannian n (n - q + γ) × Grassmannian n q |
        x.1.toAffineSubspace.direction ⊔ x.2.toSubmodule = ⊤}ᶜ from rfl,
    ← Measure.map_apply measurable_swap hm.compl, Measure.prod_swap]; exact hae

private lemma tendsto_dist0_interLinear_scale {n q γ : ℕ} (hqn : q < n) (hγq : γ < q)
    {p : grP n q γ} (hp_tr : p.2.toAffineSubspace.direction ⊔ p.1.toSubmodule = ⊤)
    {h : ℕ → ℝ} (hh_lim : Tendsto h atTop (𝓝 1)) :
    Tendsto (fun k ↦ dist0 (interL (by omega : γ ≤ n)
      (mkP p.2.directionGrassmannian (h k • p.2.orthBasepoint)) p.1))
      atTop (𝓝 (distP (by omega : γ ≤ n) p)) := by
  have hγn : γ ≤ n := by omega
  have hcont_at : ContinuousAt (Function.uncurry
      (AffineGrassmannian.interLinear (p := n - q + γ) (q := q) hγn)) (p.2, p.1) :=
    (continuousOn_interLinear hγn (by omega)).continuousAt
      ((isOpen_transverseLinear n (n - q + γ) q (by omega)).mem_nhds hp_tr)
  have hc_pair : Continuous (fun t : ℝ ↦
      (mkP p.2.directionGrassmannian (t • p.2.orthBasepoint), p.1)) :=
    ((continuous_scale_orthBasepoint n (n - q + γ)).comp
      (continuous_id.prodMk continuous_const)).prodMk continuous_const
  have hpair : Tendsto (fun t : ℝ ↦
      (mkP p.2.directionGrassmannian (t • p.2.orthBasepoint), p.1)) (𝓝 1) (𝓝 (p.2, p.1)) := by
    simpa only [mkP, one_smul, mkOfPoint_directionGrassmannian_orthBasepoint]
      using hc_pair.continuousAt (x := 1) |>.tendsto
  exact ((continuous_infDist_zero n γ).continuousAt.tendsto.comp
    (hcont_at.tendsto.comp hpair)).comp hh_lim

private lemma tendsto_lintegral_tangentSphere_scale {n q γ : ℕ} (hqn : q < n) (hγq : γ < q)
    (φ : BoundedContinuousFunction ℝ ℝ≥0) {C : ℝ≥0} (hbound : ∀ r : ℝ, (φ r : ℝ≥0∞) ≤ C)
    {h : ℕ → ℝ} (hh_lim : Tendsto h atTop (𝓝 1)) :
    Tendsto (fun k ↦ ∫⁻ p, (φ (dist0 (interL (by omega : γ ≤ n)
        (mkP p.2.directionGrassmannian (h k • p.2.orthBasepoint)) p.1)) : ℝ≥0∞)
        ∂prodM n q γ hqn hγq)
      atTop (𝓝 (∫⁻ p, (φ (distP (by omega : γ ≤ n) p) : ℝ≥0∞) ∂prodM n q γ hqn hγq)) := by
  have hf_c : Continuous (fun r : ℝ ↦ (φ r : ℝ≥0∞)) := ENNReal.continuous_coe.comp φ.continuous
  refine tendsto_lintegral_of_dominated_convergence (fun _ ↦ (C : ℝ≥0∞)) (fun k ↦
      measurable_inter_scale hqn hγq (hf_c.comp (continuous_infDist_zero n γ)).measurable (h k))
    (fun _ ↦ Eventually.of_forall fun _ ↦ hbound _) (by simp) ?_
  filter_upwards [ae_transverse_prod_tangentSphere hqn hγq] with p hp_tr
  exact hf_c.continuousAt.tendsto.comp (tendsto_dist0_interLinear_scale hqn hγq hp_tr hh_lim)

private lemma tendsto_lintegral_tangentSphere_density {n q γ : ℕ} (hqn : q < n) (hγq : γ < q)
    (φ : BoundedContinuousFunction ℝ ℝ≥0) {C : ℝ≥0} (hbound : ∀ r : ℝ, (φ r : ℝ≥0∞) ≤ C)
    {h : ℕ → ℝ} (hh_lim : Tendsto h atTop (𝓝 1)) :
    Tendsto (fun k ↦ ∫⁻ r in Ioi (1 : ℝ), ofReal (ρT n q γ r) * (φ (h k * r) : ℝ≥0∞))
      atTop (𝓝 (∫⁻ r in Ioi (1 : ℝ), ofReal (ρT n q γ r) * (φ r : ℝ≥0∞))) := by
  have hf_c : Continuous (fun r : ℝ ↦ (φ r : ℝ≥0∞)) := ENNReal.continuous_coe.comp φ.continuous
  have hfin : (∫⁻ t in Ioi (1 : ℝ), ofReal (ρT n q γ t) * C) ≠ ⊤ := by
    rw [lintegral_mul_const _ (measurable_tangentSphereInterDensity n q γ).ennreal_ofReal]
    exact ((mul_le_mul' ((setLIntegral_le_lintegral _ _).trans_eq
      (tangentSphereInterDensity_isProbabilityDensity hqn hγq)) le_rfl).trans_lt (by simp)).ne
  refine tendsto_lintegral_of_dominated_convergence (fun t ↦ ofReal (ρT n q γ t) * C) (fun k ↦
      ((measurable_tangentSphereInterDensity n q γ).ennreal_ofReal).mul
        (hf_c.measurable.comp (measurable_const.mul measurable_id)))
    (fun _ ↦ Eventually.of_forall fun _ ↦ mul_le_mul' le_rfl (hbound _)) hfin
    (Eventually.of_forall fun t ↦ ENNReal.Tendsto.const_mul (hf_c.continuousAt.tendsto.comp
      (by simpa only [one_mul] using hh_lim.mul (tendsto_const_nhds (x := t))))
      (Or.inr ofReal_ne_top))

/-- **Theorem 6.2 (`\label{thm:Application2}`, `EmilMarkusChristoph.tex:804–817`) — Distance Law**:
Under $\nu_q \otimes \sigma_{n - q + \gamma}$, the distance $d(0, E \cap L)$ has probability
density `tangentSphereInterDensity n q γ`. -/
theorem tangentSphereInterDist_map_eq_withDensity {n q γ : ℕ} (hqn : q < n) (hγq : γ < q) :
    ((Grassmannian.probMeasure n q hqn.le).prod
        (AffineGrassmannian.tangentSphereProbMeasure n (n - q + γ) (by omega))).map
      (fun p ↦ Metric.infDist (0 : EuclideanSpace ℝ (Fin n))
        ((AffineGrassmannian.interLinear (by omega : γ ≤ n) p.2 p.1 :
          AffineGrassmannian n γ) : Set _)) =
      volume.withDensity (fun r ↦ ENNReal.ofReal (tangentSphereInterDensity n q γ r)) := by
  have hd_m := measurable_interDist0 hqn hγq
  have _ : IsProbabilityMeasure ((prodM n q γ hqn hγq).map (distP (by omega : γ ≤ n))) :=
    (Measure.isProbabilityMeasure_map_iff hd_m.aemeasurable).mpr inferInstance
  refine ext_of_forall_lintegral_eq_of_IsFiniteMeasure
    (ν := volume.withDensity (fun r ↦ ofReal (ρT n q γ r))) ?_
  intro φ; obtain ⟨C₀, hC₀⟩ := φ.map_bounded'; let C := Real.toNNReal (C₀ + (φ 0 : ℝ))
  have hbound (r : ℝ) : (φ r : ℝ≥0∞) ≤ C := ENNReal.coe_le_coe.mpr (NNReal.coe_le_coe.mp (by
    have hd := (abs_le.mp (by simpa [NNReal.dist_eq] using hC₀ r 0)).2
    have hC0_nn : 0 ≤ C₀ := by simpa using hC₀ 0 0
    rw [Real.coe_toNNReal _ (by linarith [hC0_nn, NNReal.coe_nonneg (φ 0)])]; linarith))
  let f_I : ℝ → ℝ≥0∞ := fun r ↦ (φ r : ℝ≥0∞)
  let f : AffineGrassmannian n γ → ℝ≥0∞ := fun E ↦ f_I (dist0 E)
  have hf_c : Continuous f_I := ENNReal.continuous_coe.comp φ.continuous
  have hf_m : Measurable f := hf_c.measurable.comp (continuous_infDist_zero n γ).measurable
  obtain ⟨h, hh_pos, hh_eq, hh_lim⟩ := exists_tendsto_one_of_ae_Ioi (lemma_sphere_slice (by omega)
    (by omega) hqn hγq hf_m (fun _ ↦ rfl) (ENNReal.coe_lt_top (r := C)) hbound)
  have h_seq (k : ℕ) : (∫⁻ p, f (interL (by omega : γ ≤ n)
        (mkP p.2.directionGrassmannian (h k • p.2.orthBasepoint)) p.1) ∂prodM n q γ hqn hγq) =
      ∫⁻ r in Ioi (1 : ℝ), ofReal (ρT n q γ r) * f_I (h k * r) :=
    (ENNReal.mul_right_inj (ofReal_pos.mpr (sphereArea_pos (by omega : 0 < q - γ))).ne'
      ofReal_ne_top).mp (by rw [← lintegral_tangentSphere_scaleFlat hqn hγq hf_m (h k),
        ← lintegral_tangentSphere_density_scaling hqn hγq (hh_pos k) f_I]; exact hh_eq k)
  have heq_fI := tendsto_nhds_unique (tendsto_lintegral_tangentSphere_density hqn hγq φ hbound
    hh_lim) ((tendsto_lintegral_tangentSphere_scale hqn hγq φ hbound hh_lim).congr h_seq)
  rw [lintegral_map hf_c.measurable hd_m, lintegral_withDensity_eq_lintegral_mul volume
    ((measurable_tangentSphereInterDensity n q γ).ennreal_ofReal) hf_c.measurable]
  exact heq_fI.symm.trans (lintegral_tangentSphereDensity_mul n q γ f_I).symm

/-- **Theorem 6.2 (`\label{thm:Application2}`, `EmilMarkusChristoph.tex:804–817`) — Beta Law**:
Under $\nu_q \otimes \sigma_{n - q + \gamma}$, $d(0, E \cap L)^{-2}$ follows
$\mathrm{Beta}((\gamma + 1)/2, (n - q)/2)$. -/
theorem tangentSphereInterDist_invSq_map_eq_beta {n q γ : ℕ} (hqn : q < n) (hγq : γ < q) :
    ((Grassmannian.probMeasure n q hqn.le).prod
        (AffineGrassmannian.tangentSphereProbMeasure n (n - q + γ) (by omega))).map
      (fun p ↦ (Metric.infDist (0 : EuclideanSpace ℝ (Fin n))
        ((AffineGrassmannian.interLinear (by omega : γ ≤ n) p.2 p.1 :
          AffineGrassmannian n γ) : Set _)) ^ (-2 : ℝ)) =
      ProbabilityTheory.betaMeasure (((γ : ℝ) + 1) / 2) (((n - q : ℕ) : ℝ) / 2) := by
  let d := distP (n := n) (q := q) (γ := γ) (by omega : γ ≤ n)
  have hd_m := measurable_interDist0 hqn hγq
  have hinv_m : Measurable fun r : ℝ ↦ r ^ (-2 : ℝ) := measurable_id.pow_const _
  rw [show (fun p ↦ d p ^ (-2 : ℝ)) = (fun r : ℝ ↦ r ^ (-2 : ℝ)) ∘ d from rfl,
    ← Measure.map_map hinv_m hd_m, tangentSphereInterDist_map_eq_withDensity hqn hγq]
  ext s hs
  rw [Measure.map_apply hinv_m hs, withDensity_apply _ (hinv_m hs), ← lintegral_indicator
    (hinv_m hs), show (fun r : ℝ ↦ ((fun r : ℝ ↦ r ^ (-2 : ℝ)) ⁻¹' s).indicator
        (fun r ↦ ofReal (ρT n q γ r)) r) = fun r ↦
        ofReal (ρT n q γ r) * s.indicator 1 (r ^ (-2 : ℝ)) from funext fun r ↦ by
      by_cases h : r ^ (-2 : ℝ) ∈ s
      · have h' : r ∈ (fun r : ℝ ↦ r ^ (-2 : ℝ)) ⁻¹' s := h
        rw [indicator_of_mem h', indicator_of_mem h, Pi.one_apply, mul_one]
      · have h' : r ∉ (fun r : ℝ ↦ r ^ (-2 : ℝ)) ⁻¹' s := h
        rw [indicator_of_notMem h', indicator_of_notMem h, mul_zero],
    lintegral_tangentSphereDensity_mul]
  simp_rw [mul_comm (ofReal (ρT n q γ _))]
  rw [tangentSphereInterDensity_change_of_var hqn hγq (s.indicator 1), betaMeasure,
    withDensity_apply _ hs, ← lintegral_indicator hs]
  have hbeta_Ioo : (∫⁻ x : ℝ, s.indicator (bPdf n q γ) x) =
      ∫⁻ x in Ioo (0 : ℝ) 1, s.indicator 1 x * bPdf n q γ x := by
    rw [show (fun x : ℝ ↦ s.indicator (bPdf n q γ) x) = fun x ↦ s.indicator 1 x * bPdf n q γ x
        from funext fun x ↦ by by_cases h : x ∈ s <;> [rw [indicator_of_mem h, indicator_of_mem h,
          Pi.one_apply, one_mul]; rw [indicator_of_notMem h, indicator_of_notMem h, zero_mul]],
      ← lintegral_add_compl _ measurableSet_Ioo, setLIntegral_eq_zero measurableSet_Ioo.compl
        (fun x hx ↦ by
          dsimp only [bPdf]; rcases not_and_or.mp (mem_Ioo.not.mp hx) with h | h
          · rw [betaPDF_eq_zero_of_nonpos (not_lt.mp h), mul_zero]; rfl
          · rw [betaPDF_eq_zero_of_one_le (not_lt.mp h), mul_zero]; rfl), add_zero]
  exact hbeta_Ioo.symm

private lemma indicator_preimage_one {α β : Type*} (f : α → β) (s : Set β) :
    (f ⁻¹' s).indicator (fun _ ↦ (1 : ℝ≥0∞)) = fun x ↦ s.indicator (fun _ ↦ (1 : ℝ≥0∞)) (f x) :=
  funext fun x ↦ by by_cases hx : f x ∈ s <;> simp [Set.indicator, hx]

private lemma measurable_interDist0_right {n q γ : ℕ} (hqn : q < n) (hγq : γ < q)
    (L₀ : Grassmannian n q) :
    Measurable fun E : AffineGrassmannian n (n - q + γ) ↦
      dist0 (interL (by omega : γ ≤ n) E L₀) :=
  (continuous_infDist_zero n γ).measurable.comp
    ((measurable_interLinear (p := n - q + γ) (q := q) (by omega) (by omega)).comp
      (measurable_id.prodMk measurable_const))

/-- Almost surely under `tangentSphereProbMeasure n (n - q + γ)`, a random tangent affine
subspace $E$ is transverse to any fixed linear subspace $L_0 \in G(n, q)$. -/
theorem ae_transverse_tangentSphereProbMeasure {n q γ : ℕ} (hqn : q < n) (hγq : γ < q)
    (L₀ : Grassmannian n q) :
    ∀ᵐ E : AffineGrassmannian n (n - q + γ)
      ∂(AffineGrassmannian.tangentSphereProbMeasure n (n - q + γ) (by omega)),
      E.toAffineSubspace.direction ⊔ L₀.toSubmodule = ⊤ := by
  have hpn : n - q + γ ≤ n := by omega
  have hpk : n - q + γ < n := by omega
  let μDir : Measure (Grassmannian n (n - q + γ)) :=
    (σT n (n - q + γ) hpk).map AffineGrassmannian.directionGrassmannian
  have hm_dir : Measurable (AffineGrassmannian.directionGrassmannian :
      AffineGrassmannian n (n - q + γ) → Grassmannian n (n - q + γ)) :=
    AffineGrassmannian.measurable_directionGrassmannian n (n - q + γ)
  have : IsProbabilityMeasure μDir :=
    (Measure.isProbabilityMeasure_map_iff hm_dir.aemeasurable).mpr inferInstance
  have hinv : ∀ Q : Matrix.orthogonalGroup (Fin n) ℝ,
      μDir.map (Grassmannian.orthAct Q) = μDir := fun Q ↦ by
    have hmQ : Measurable (Grassmannian.orthAct Q :
        Grassmannian n (n - q + γ) → Grassmannian n (n - q + γ)) :=
      ((Grassmannian.continuous_orthAct n (n - q + γ)).comp
        (continuous_const.prodMk continuous_id)).measurable
    have hcomm : Grassmannian.orthAct Q ∘ AffineGrassmannian.directionGrassmannian =
        (AffineGrassmannian.directionGrassmannian :
          AffineGrassmannian n (n - q + γ) → Grassmannian n (n - q + γ)) ∘
        AffineGrassmannian.orthAct Q := funext fun E ↦
      (AffineGrassmannian.directionGrassmannian_orthAct Q E).symm
    dsimp only [μDir]
    rw [Measure.map_map hmQ hm_dir, hcomm, ← Measure.map_map hm_dir
      (AffineGrassmannian.measurePreserving_orthAct_tangentSphereProbMeasure hpk Q).measurable,
      (AffineGrassmannian.measurePreserving_orthAct_tangentSphereProbMeasure hpk Q).map_eq]
  have hae_G : ∀ᵐ M : Grassmannian n (n - q + γ) ∂μDir, L₀.toSubmodule ⊔ M.toSubmodule = ⊤ := by
    rw [Grassmannian.eq_probMeasure_of_orthInvariant hpn μDir hinv]
    exact Grassmannian.ae_transverse_probMeasure hqn.le hpn (by omega : n ≤ q + (n - q + γ)) L₀
  have hm_set : MeasurableSet
      {M : Grassmannian n (n - q + γ) | ¬ (L₀.toSubmodule ⊔ M.toSubmodule = ⊤)} :=
    ((Grassmannian.isOpen_transverse n q (n - q + γ) (by omega)).preimage
      (continuous_const.prodMk continuous_id)).measurableSet.compl
  have hpre : {E : AffineGrassmannian n (n - q + γ) |
        ¬ (E.toAffineSubspace.direction ⊔ L₀.toSubmodule = ⊤)} =
      AffineGrassmannian.directionGrassmannian ⁻¹'
        {M : Grassmannian n (n - q + γ) | ¬ (L₀.toSubmodule ⊔ M.toSubmodule = ⊤)} := by
    ext E; simp only [Set.mem_ofPred_eq, Set.mem_preimage,
      AffineGrassmannian.toSubmodule_directionGrassmannian, sup_comm]
  rw [ae_iff, hpre, ← Measure.map_apply hm_dir hm_set]; exact ae_iff.mp hae_G

/-- **Fixed-Subspace Remark (`EmilMarkusChristoph.tex:602`, Section 6)**: for any deterministic
linear subspace $L_0 \in G(n, q)$, the law of $d(o, E \cap L_0)$ under
$E \sim \sigma_{n-q+\gamma}$ coincides with the random-$L$ law
`volume.withDensity (fun r ↦ ENNReal.ofReal (tangentSphereInterDensity n q γ r))`. -/
theorem tangentSphereInterDist_map_fixedSubspace_eq_withDensity {n q γ : ℕ}
    (hn : 2 ≤ n) (_hq1 : 1 ≤ q) (hqn : q < n) (hγq : γ < q) (L₀ : Grassmannian n q) :
    (AffineGrassmannian.tangentSphereProbMeasure n (n - q + γ) (by omega)).map
      (fun E : AffineGrassmannian n (n - q + γ) ↦
        Metric.infDist (0 : EuclideanSpace ℝ (Fin n))
          (AffineGrassmannian.interLinear (by omega : γ ≤ n) E L₀ : Set _)) =
      volume.withDensity (fun r : ℝ ↦ ENNReal.ofReal (tangentSphereInterDensity n q γ r)) := by
  have hγn : γ ≤ n := by omega
  have hpk : n - q + γ < n := by omega
  have hsum : (n - q + γ) + q = n + γ := by omega
  let μTan := AffineGrassmannian.tangentSphereProbMeasure n (n - q + γ) hpk
  rw [← tangentSphereInterDist_map_eq_withDensity hqn hγq]; ext s hs
  let dL : Grassmannian n q → AffineGrassmannian n (n - q + γ) → ℝ := fun L E ↦
    dist0 (interL hγn E L)
  have hm_L : ∀ L : Grassmannian n q, Measurable (dL L) :=
    measurable_interDist0_right hqn hγq
  let dPair : grP n q γ → ℝ := fun p ↦ dL p.1 p.2
  have hm_pair : Measurable dPair := measurable_interDist0 hqn hγq
  let Φ : Grassmannian n q → ℝ≥0∞ := fun L ↦ μTan.map (dL L) s
  have hΦ_const : ∀ L : Grassmannian n q, Φ L = Φ L₀ := fun L ↦ by
    obtain ⟨g₀, rfl⟩ := Grassmannian.exists_rotAct_eq hn L₀ L; dsimp only [Φ]
    rw [Measure.map_apply (hm_L _) hs, Measure.map_apply (hm_L L₀) hs,
      ← lintegral_indicator_one ((hm_L _) hs), ← lintegral_indicator_one ((hm_L L₀) hs)]
    change (∫⁻ E, (dL (Grassmannian.rotAct g₀ L₀) ⁻¹' s).indicator (fun _ ↦ (1 : ℝ≥0∞)) E
      ∂μTan) = ∫⁻ E, (dL L₀ ⁻¹' s).indicator (fun _ ↦ (1 : ℝ≥0∞)) E ∂μTan
    rw [indicator_preimage_one (dL (Grassmannian.rotAct g₀ L₀)) s,
      indicator_preimage_one (dL L₀) s]
    have hmp := AffineGrassmannian.measurePreserving_rotAct_tangentSphereProbMeasure hpk g₀
    conv_lhs =>
      rw [show μTan = AffineGrassmannian.tangentSphereProbMeasure n (n - q + γ) hpk from rfl,
        ← hmp.map_eq, lintegral_map (f := fun E ↦ s.indicator (fun _ ↦ (1 : ℝ≥0∞))
          (dL (Grassmannian.rotAct g₀ L₀) E))
          ((measurable_const.indicator hs).comp (hm_L _)) hmp.measurable]
    refine lintegral_congr_ae ?_
    filter_upwards [ae_transverse_tangentSphereProbMeasure hqn hγq L₀] with E hE
    dsimp only [dL, dist0, interL]
    rw [← AffineGrassmannian.rotAct_interLinear_of_sup_eq_top hγn hsum g₀ hE,
      infDist_zero_rotAct]
  change Φ L₀ = ((Grassmannian.probMeasure n q hqn.le).prod μTan).map dPair s
  rw [Measure.map_apply hm_pair hs, Measure.prod_apply (hm_pair hs)]
  simp_rw [show ∀ L : Grassmannian n q, μTan (Prod.mk L ⁻¹' (dPair ⁻¹' s)) = Φ L from
    fun L ↦ by dsimp only [Φ, dPair]; rw [Measure.map_apply (hm_L L) hs]; rfl, hΦ_const]
  rw [lintegral_const, IsProbabilityMeasure.measure_univ, mul_one]

end TangentSphereDistribution

/-! ### 3. Corollary 6.3 (`EmilMarkusChristoph.tex:867–881`): Moments and Asymptotics -/
section TangentSphereMoments

private lemma lintegral_inv_Ioo_half_eq_top :
    ∫⁻ x in Ioo (0 : ℝ) (1 / 2), ofReal x⁻¹ = ⊤ := by
  by_contra hlt; obtain ⟨N, hN⟩ := ENNReal.exists_nat_gt hlt
  let M : ℕ := N + 1; let a : ℝ := (1 / 2 : ℝ) * Real.exp (-(M : ℝ))
  have ha_pos : 0 < a := by positivity
  have ha_lt : a < 1 / 2 := mul_lt_of_lt_one_right (by norm_num)
    (Real.exp_lt_one_iff.mpr (neg_lt_zero.mpr (Nat.cast_pos.mpr (Nat.succ_pos N))))
  have h_eval : (∫⁻ x in Ioc a (1 / 2), ofReal x⁻¹) = ofReal (M : ℝ) := by
    rw [← ofReal_integral_eq_lintegral_ofReal ((continuousOn_inv₀.mono fun x (hx : x ∈ Icc a
          (1 / 2)) ↦ (ha_pos.trans_le hx.1).ne').integrableOn_Icc.mono_set Ioc_subset_Icc_self)
        ((ae_restrict_mem measurableSet_Ioc).mono fun x hx ↦
          inv_nonneg.mpr (ha_pos.trans hx.1).le), ← intervalIntegral.integral_of_le ha_lt.le,
      integral_inv_of_pos ha_pos (by norm_num), show (1 / 2 : ℝ) / a = Real.exp (M : ℝ) by
        dsimp [a]; rw [div_mul_eq_div_div, div_self (by norm_num), one_div, Real.exp_neg, inv_inv],
      Real.log_exp]
  have hle : (M : ℝ≥0∞) ≤ ∫⁻ x in Ioo (0 : ℝ) (1 / 2), ofReal x⁻¹ := by
    rw [← ofReal_natCast M, ← h_eval, Measure.restrict_congr_set
      (Ioo_ae_eq_Ioc (a := a) (b := (1 / 2 : ℝ))).symm]
    exact lintegral_mono_set (Ioo_subset_Ioo_left ha_pos.le)
  exact absurd (Nat.cast_lt.mp (hle.trans_lt hN)) (by omega)

private lemma lintegral_rpow_tangentSphereInterDist_eq {n q γ : ℕ} (hqn : q < n) (hγq : γ < q)
    (α : ℝ) : (∫⁻ p, ofReal (distP (by omega : γ ≤ n) p ^ α) ∂prodM n q γ hqn hγq) =
    ofReal (1 / bVal n q γ) * ∫⁻ x in Ioo (0 : ℝ) 1, ofReal
      (x ^ ((((γ : ℝ) + 1 - α) / 2) - 1) * (1 - x) ^ (((n - q : ℕ) : ℝ) / 2 - 1)) := by
  have hpow_m : Measurable fun r : ℝ ↦ ofReal (r ^ α) := by fun_prop
  rw [← lintegral_map hpow_m (measurable_interDist0 hqn hγq),
    tangentSphereInterDist_map_eq_withDensity hqn hγq, lintegral_withDensity_eq_lintegral_mul
      volume ((measurable_tangentSphereInterDensity n q γ).ennreal_ofReal) hpow_m]
  simp only [Pi.mul_apply]
  rw [lintegral_tangentSphereDensity_mul n q γ (fun r ↦ ofReal (r ^ α)),
    show (∫⁻ r in Ioi (1 : ℝ), ofReal (ρT n q γ r) * ofReal (r ^ α)) =
        ∫⁻ r in Ioi (1 : ℝ), ofReal ((r ^ (-2 : ℝ)) ^ (-α / 2)) * ofReal (ρT n q γ r) from
      setLIntegral_congr_fun measurableSet_Ioi fun r hr ↦ by rw [mul_comm, ← rpow_mul
        (by linarith [mem_Ioi.mp hr] : 0 ≤ r), show (-2 : ℝ) * (-α / 2) = α by ring],
    tangentSphereInterDensity_change_of_var hqn hγq (fun x ↦ ofReal (x ^ (-α / 2))),
    ← lintegral_const_mul' _ _ ofReal_ne_top]
  refine setLIntegral_congr_fun measurableSet_Ioo fun x hx ↦ ?_
  dsimp only [bPdf, bVal]
  rw [betaPDF_of_pos_lt_one hx.1 hx.2, ← ofReal_mul (rpow_nonneg hx.1.le _),
    ← ofReal_mul (one_div_nonneg.mpr (beta_pos (by positivity)
      (div_pos (Nat.cast_pos.mpr (Nat.sub_pos_of_lt hqn)) two_pos)).le)]
  have hrp : x ^ (-α / 2) * x ^ ((((γ : ℝ) + 1) / 2) - 1) = x ^ ((((γ : ℝ) + 1 - α) / 2) - 1) :=
    by rw [← rpow_add hx.1]; congr 1; ring
  congr 1; rw [← hrp]; ring

/-- **Corollary 6.3 (`EmilMarkusChristoph.tex:868`)**:
For $0 \le \gamma < q < n$ and $\alpha \in \mathbb{R}$,
$\mathbb{E}[d(0, E \cap L)^\alpha] < \infty \iff \alpha < \gamma + 1$. -/
theorem integrable_rpow_tangentSphereInterDist_iff {n q γ : ℕ} (hqn : q < n) (hγq : γ < q)
    (α : ℝ) :
    Integrable (fun p : Grassmannian n q × AffineGrassmannian n (n - q + γ) ↦
      (Metric.infDist (0 : EuclideanSpace ℝ (Fin n))
        ((AffineGrassmannian.interLinear (by omega : γ ≤ n) p.2 p.1 :
          AffineGrassmannian n γ) : Set _)) ^ α)
      ((Grassmannian.probMeasure n q hqn.le).prod
        (AffineGrassmannian.tangentSphereProbMeasure n (n - q + γ) (by omega))) ↔
      α < (γ : ℝ) + 1 := by
  let d := distP (n := n) (q := q) (γ := γ) (by omega : γ ≤ n)
  have h_enorm : (fun p ↦ (‖d p ^ α‖ₑ : ℝ≥0∞)) = fun p ↦ ofReal (d p ^ α) := funext fun p ↦ by
    rw [Real.eNorm_eq_ofReal_abs, abs_of_nonneg (rpow_nonneg Metric.infDist_nonneg _)]
  have h_int_iff : Integrable (fun p ↦ d p ^ α) (prodM n q γ hqn hγq) ↔
      (∫⁻ p, ofReal (d p ^ α) ∂prodM n q γ hqn hγq) < ⊤ :=
    ⟨fun h ↦ h_enorm ▸ h.2, fun h ↦ ⟨((measurable_interDist0 hqn hγq).pow_const
      α).aestronglyMeasurable, by simpa only [HasFiniteIntegral, h_enorm] using h⟩⟩
  rw [h_int_iff, lintegral_rpow_tangentSphereInterDist_eq hqn hγq α]
  have hb : 0 < ((n - q : ℕ) : ℝ) / 2 :=
    div_pos (Nat.cast_pos.mpr (Nat.sub_pos_of_lt hqn)) two_pos
  constructor
  · intro hlt; by_contra hge; rw [not_lt] at hge
    let m₀ : ℝ := min 1 ((1 / 2 : ℝ) ^ ((((n - q : ℕ) : ℝ) / 2) - 1))
    have hm₀_pos : 0 < m₀ := lt_min one_pos (rpow_pos_of_pos (by norm_num) _)
    have h_low : (∫⁻ x in Ioo (0 : ℝ) (1 / 2), ofReal x⁻¹) * ofReal m₀ ≤ ∫⁻ x in Ioo (0 : ℝ) 1,
        ofReal (x ^ ((((γ : ℝ) + 1 - α) / 2) - 1) *
          (1 - x) ^ (((n - q : ℕ) : ℝ) / 2 - 1)) := by
      rw [← lintegral_mul_const' _ _ ofReal_ne_top]
      refine le_trans (setLIntegral_mono' measurableSet_Ioo fun x hx ↦ ?_)
        (lintegral_mono_set (Ioo_subset_Ioo_right (by norm_num : (1 / 2 : ℝ) ≤ 1)))
      have hpow_ge : x⁻¹ ≤ x ^ ((((γ : ℝ) + 1 - α) / 2) - 1) := (rpow_neg_one x).symm ▸
        rpow_le_rpow_of_exponent_ge hx.1 (by linarith [hx.2]) (by linarith)
      have h1m_ge : m₀ ≤ (1 - x) ^ (((n - q : ℕ) : ℝ) / 2 - 1) := by
        rcases le_or_gt 1 (((n - q : ℕ) : ℝ) / 2) with hb1 | hb1
        · exact (min_le_right _ _).trans (rpow_le_rpow (by norm_num)
            (by linarith [hx.2]) (sub_nonneg.mpr hb1))
        · exact (min_le_left _ _).trans ((one_rpow _).symm.trans_le
            (rpow_le_rpow_of_nonpos (by linarith [hx.2]) (by linarith [hx.1]) (by linarith)))
      rw [← ofReal_mul (inv_nonneg.mpr hx.1.le)]
      exact ofReal_le_ofReal (mul_le_mul hpow_ge h1m_ge hm₀_pos.le (rpow_nonneg hx.1.le _))
    rw [lintegral_inv_Ioo_half_eq_top, ENNReal.top_mul (ofReal_pos.mpr hm₀_pos).ne',
      top_le_iff] at h_low
    rw [h_low, ENNReal.mul_top (ofReal_pos.mpr (one_div_pos.mpr
      (beta_pos (by positivity) hb))).ne'] at hlt
    exact (lt_irrefl ⊤) hlt
  · intro hα; rw [setLIntegral_Ioo_rpow_mul_one_sub_rpow (by linarith) hb ⟨zero_le_one, le_rfl⟩]
    exact ENNReal.mul_lt_top ofReal_lt_top ofReal_lt_top

/-- **Corollary 6.3 (`EmilMarkusChristoph.tex:869`)**:
When $\gamma = 0$, the expected distance $\mathbb{E}[d(0, E \cap L)]$ is infinite. -/
theorem tangentSphereInterDist_expectation_top_of_gamma_zero {n q : ℕ} (hq1 : 1 ≤ q)
    (hqn : q < n) :
    ∫⁻ p : Grassmannian n q × AffineGrassmannian n (n - q),
      ENNReal.ofReal (Metric.infDist (0 : EuclideanSpace ℝ (Fin n))
        ((AffineGrassmannian.interLinear (by omega : 0 ≤ n) p.2 p.1 :
          AffineGrassmannian n 0) : Set _))
      ∂((Grassmannian.probMeasure n q hqn.le).prod
        (AffineGrassmannian.tangentSphereProbMeasure n (n - q) (by omega))) = ⊤ := by
  have hnot := (integrable_rpow_tangentSphereInterDist_iff (γ := 0) hqn hq1 1).not.mpr
    (by norm_num)
  have hd_m := measurable_interDist0 hqn hq1
  dsimp only [distP, grP, Nat.add_zero] at hd_m; dsimp only [Nat.add_zero] at hnot
  by_contra hne; refine hnot ⟨(hd_m.pow_const 1).aestronglyMeasurable, ?_⟩
  simpa only [HasFiniteIntegral, distP, dist0, interL, rpow_one, Real.eNorm_eq_ofReal_abs,
    abs_of_nonneg Metric.infDist_nonneg] using lt_top_iff_ne_top.mpr hne

/-- **Corollary 6.3 (`EmilMarkusChristoph.tex:870–875`)**:
When $1 \le \gamma < q < n$, $\mathbb{E}[d(0, E \cap L)]$ equals
$\frac{\omega_{\gamma + 1} \omega_{n - q + \gamma}}
  {\omega_\gamma \omega_{n - (q - \gamma) + 1}}$. -/
theorem tangentSphereInterDist_expectation_of_pos {n q γ : ℕ} (hqn : q < n) (hγq : γ < q)
    (hγ : 1 ≤ γ) :
    ∫ p : Grassmannian n q × AffineGrassmannian n (n - q + γ),
      Metric.infDist (0 : EuclideanSpace ℝ (Fin n))
        ((AffineGrassmannian.interLinear (by omega : γ ≤ n) p.2 p.1 :
          AffineGrassmannian n γ) : Set _)
      ∂((Grassmannian.probMeasure n q hqn.le).prod
        (AffineGrassmannian.tangentSphereProbMeasure n (n - q + γ) (by omega))) =
      (sphereArea (γ + 1) * sphereArea (n - q + γ)) /
        (sphereArea γ * sphereArea (n - (q - γ) + 1)) := by
  have hint : Integrable (distP (n := n) (q := q) (γ := γ) (by omega : γ ≤ n))
      (prodM n q γ hqn hγq) := by
    simpa only [rpow_one] using (integrable_rpow_tangentSphereInterDist_iff hqn hγq 1).mpr
      (by linarith [show (1 : ℝ) ≤ γ from Nat.one_le_cast.mpr hγ])
  have hlin := lintegral_rpow_tangentSphereInterDist_eq hqn hγq 1; simp only [rpow_one] at hlin
  have hc : 0 < ((γ : ℝ) + 1 - 1) / 2 :=
    by linarith [show (1 : ℝ) ≤ γ from Nat.one_le_cast.mpr hγ]
  have hb : 0 < ((n - q : ℕ) : ℝ) / 2 :=
    div_pos (Nat.cast_pos.mpr (Nat.sub_pos_of_lt hqn)) two_pos
  rw [setLIntegral_Ioo_rpow_mul_one_sub_rpow hc hb ⟨zero_le_one, le_rfl⟩,
    incompleteBeta_one hc hb, ← ofReal_mul (one_div_nonneg.mpr (beta_pos (by positivity) hb).le)]
    at hlin
  have hbeta_ratio : 1 / bVal n q γ * beta (((γ : ℝ) + 1 - 1) / 2) (((n - q : ℕ) : ℝ) / 2) =
      (sphereArea (γ + 1) * sphereArea (n - q + γ)) /
        (sphereArea γ * sphereArea (n - (q - γ) + 1)) := by
    dsimp only [bVal]; rw [show ((γ : ℝ) + 1) / 2 = ((γ + 1 : ℕ) : ℝ) / 2 by push_cast; ring,
      show ((γ : ℝ) + 1 - 1) / 2 = ((γ : ℝ) / 2) by ring,
      beta_half_natCast (Nat.succ_pos γ) (Nat.sub_pos_of_lt hqn),
      beta_half_natCast hγ (Nat.sub_pos_of_lt hqn), show γ + (n - q) = n - q + γ by omega,
      show (γ + 1) + (n - q) = n - (q - γ) + 1 by omega]
    field_simp [sphereArea_ne_zero (Nat.succ_pos γ), sphereArea_ne_zero hγ,
      sphereArea_ne_zero (Nat.sub_pos_of_lt hqn), sphereArea_ne_zero (Nat.succ_pos (n - (q - γ)))]
  rw [hbeta_ratio, ← ofReal_integral_eq_lintegral_ofReal hint
    (Eventually.of_forall fun _ ↦ Metric.infDist_nonneg)] at hlin
  exact (ofReal_eq_ofReal_iff (integral_nonneg fun _ ↦ Metric.infDist_nonneg) (div_nonneg
    (mul_nonneg (sphereArea_nonneg _) (sphereArea_nonneg _))
    (mul_nonneg (sphereArea_nonneg _) (sphereArea_nonneg _)))).mp hlin

/-- **Corollary 6.3 (`EmilMarkusChristoph.tex:877–881`)**:
For fixed $1 \le \gamma < q$,
$\lim_{n \to \infty} \frac{\mathbb{E}[d(0, E \cap L)]}{\sqrt{n}} =
\frac{1}{\sqrt{2\pi}} \frac{\omega_{\gamma + 1}}{\omega_\gamma}$. -/
theorem tangentSphereInterDist_expectation_div_sqrt_tendsto {q γ : ℕ} (hγ : 1 ≤ γ)
    (hγq : γ < q) :
    Tendsto (fun n : ℕ ↦ (if hqn : q < n then
          ∫ p : Grassmannian n q × AffineGrassmannian n (n - q + γ),
            Metric.infDist (0 : EuclideanSpace ℝ (Fin n))
              ((AffineGrassmannian.interLinear (by omega : γ ≤ n) p.2 p.1 :
                AffineGrassmannian n γ) : Set _)
            ∂((Grassmannian.probMeasure n q hqn.le).prod
              (AffineGrassmannian.tangentSphereProbMeasure n (n - q + γ) (by omega)))
        else 0) / Real.sqrt n)
      atTop (𝓝 ((1 / Real.sqrt (2 * Real.pi)) * (sphereArea (γ + 1) / sphereArea γ))) := by
  refine (tendsto_tangentSphereExpectation_div_sqrt hγ hγq).congr' ?_
  filter_upwards [eventually_gt_atTop q] with n hqn; simp only [hqn, ↓reduceDIte]
  exact (tangentSphereInterDist_expectation_of_pos hqn hγq hγ).symm ▸ rfl

/-- Intended-domain non-vacuity witness for Section 6: $(n, q, \gamma) = (3, 2, 1)$ satisfies
`2 ≤ n`, `1 ≤ q`, `q < n`, `γ < q`, with a probability product measure and positive density
`tangentSphereInterDensity 3 2 1 2 > 0`. -/
theorem tangentSphereInter_nonvacuity_witness : ∃ (n q γ : ℕ) (_hn : 2 ≤ n) (_hq1 : 1 ≤ q)
    (hqn : q < n) (_hγq : γ < q),
    IsProbabilityMeasure ((Grassmannian.probMeasure n q hqn.le).prod
      (AffineGrassmannian.tangentSphereProbMeasure n (n - q + γ) (by omega))) ∧
      0 < tangentSphereInterDensity n q γ 2 := by
  refine ⟨3, 2, 1, by norm_num, by norm_num, by norm_num, by norm_num, inferInstance, ?_⟩
  rw [tangentSphereInterDensity_apply, ite_eq_left_iff.mpr (by norm_num)]
  exact mul_pos (mul_pos (fixedSubspaceConst_pos (by norm_num))
      (Real.rpow_pos_of_pos (by norm_num) _))
    (Real.rpow_pos_of_pos (by norm_num) _)

end TangentSphereMoments

end Papers.arxiv_2404_14253
end
end
