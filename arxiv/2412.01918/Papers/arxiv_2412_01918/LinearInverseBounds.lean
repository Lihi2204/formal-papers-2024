module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Joseph W. Jerome, "Linear Reduction and
   Homotopy Control for Steady Drift-Diffusion Systems in Narrow Convex Domains",
   arXiv:2412.01918 (v1), https://arxiv.org/abs/2412.01918. Original paper copyright (c) 2024
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.Analysis.ConvexPolyhedronSobolev.FacetRegularity
public import Mathlib.Analysis.Normed.Operator.NormedSpace
public import Papers.arxiv_2412_01918.ZeroParamAndLinearInverse

import PaperLib.Analysis.ConvexPolyhedronSobolev.BoxRegularity
import PaperLib.Analysis.EllipticBoundarySystems.SobolevEmbeddingTools
import Mathlib.MeasureTheory.Function.L1Space.Integrable
import Mathlib.MeasureTheory.Function.LpSeminorm.CompareExp
import TauCeti.Analysis.PDE.DirichletProblem
import TauCeti.Analysis.Sobolev.LipschitzDomain.SobolevEmbedding
import TauCeti.Analysis.Sobolev.W1p.CompactSupport
import TauCeti.Analysis.Sobolev.W1p.MeasurePreserving
import TauCeti.Analysis.Sobolev.W1p.Multiplication
import TauCeti.Analysis.Sobolev.W1p.Zero
import TauCeti.MeasureTheory.Function.Lp.LIntegralRpow

/-!
# Narrow-Domain Interpolation, $H^1_0$ Integration by Parts, and Diagonal Laplacian Bounds

This module supplies the $L^4 \le L^2_{1/4} L^6_{3/4}$ interpolation, product integration-by-parts
estimates, and diagonal Laplacian inverse operator bounds used in `Proposition 3.4` and the
non-vacuity verification of `arXiv:2412.01918v1`, under standard Lean axioms:

* `h10_value_l4_width_le`: $L^4(\Omega)$ bound in terms of $(d / \sqrt{2})^{1/4}$ and the
  $H^1_0(\Omega) \hookrightarrow L^6(\Omega)$ constant on convex domains of width $d$.
* `abs_setIntegral_div_prod_mul_le` and `setIntegral_inner_value_smul_grad_wkp2_grad_w1p0`:
  $H^1_0$ integration by parts for divergence pairings against $W^{2,2}$ gradients.
* `convex_polyhedronBox`, `hasDomainWidth_polyhedronBox`: convexity and domain width of
  orthogonal boxes `TauCeti.polyhedronBox a b`.
* `norm_dirichletLaplacianCLEOfBounded_symm_le`: explicit $\le 3/2$ bound on
  $\|(-\Delta_D)^{-1}\|_{H^{-1} \to H^1_0}$ for width $d \le 1$.
* `norm_convexDirichletLaplacianCLE_symm_polyhedronBox_le`: explicit $\le 2$ bound on
  $\|(-\Delta_D)^{-1}\|_{L^2 \to W^{2,2}}$ on any narrow box of width $d \le 1$.
-/

public section

noncomputable section

open Bornology Filter MeasureTheory Metric Set TauCeti TopologicalSpace
open scoped Distributions ENNReal InnerProductSpace NNReal Real Topology

namespace Papers.arxiv_2412_01918

/-! ### Section 1: $L^4 \le L^2_{1/4} L^6_{3/4}$ Interpolation and $H^1_0$ Integration by Parts -/

section InterpolationAndIBP

private instance instFactOneLeFourLI : Fact (1 ≤ (4 : ℝ≥0∞)) := ⟨by norm_num⟩

private lemma holderTriple_two_two_one_LI : ENNReal.HolderTriple 2 2 1 := ⟨by
  change ((2 : ℝ≥0) : ℝ≥0∞)⁻¹ + ((2 : ℝ≥0) : ℝ≥0∞)⁻¹ = ((1 : ℝ≥0) : ℝ≥0∞)⁻¹
  rw [← ENNReal.coe_inv (by positivity), ← ENNReal.coe_inv (by positivity),
    ← ENNReal.coe_add, ENNReal.coe_inj]
  norm_num⟩

private lemma holderTriple_four_four_two_LI : ENNReal.HolderTriple 4 4 2 := ⟨by
  change ((4 : ℝ≥0) : ℝ≥0∞)⁻¹ + ((4 : ℝ≥0) : ℝ≥0∞)⁻¹ = ((2 : ℝ≥0) : ℝ≥0∞)⁻¹
  rw [← ENNReal.coe_inv (by positivity), ← ENNReal.coe_inv (by positivity),
    ← ENNReal.coe_add, ENNReal.coe_inj]
  norm_num⟩

private lemma integrable_inner_of_memLp_LI {α E : Type*} [MeasurableSpace α] {μ : Measure α}
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] {f g : α → E}
    (hf : MemLp f 2 μ) (hg : MemLp g 2 μ) :
    Integrable (fun x ↦ ⟪f x, g x⟫_ℝ) μ :=
  have : ENNReal.HolderTriple 2 2 1 := holderTriple_two_two_one_LI
  (hf.norm.integrable_mul hg.norm).mono'
    (hf.aestronglyMeasurable.inner hg.aestronglyMeasurable)
    (Filter.Eventually.of_forall fun x ↦ by
      rw [Real.norm_eq_abs]; exact abs_real_inner_le_norm _ _)

private lemma setIntegral_abs_mul_le_l2_LI {α : Type*} [MeasurableSpace α] {μ : Measure α}
    {f g : α → ℝ} (hf : MemLp f 2 μ) (hg : MemLp g 2 μ) :
    ∫ x, |f x| * |g x| ∂μ ≤ (eLpNorm f 2 μ).toReal * (eLpNorm g 2 μ).toReal := by
  have : ENNReal.HolderTriple 2 2 1 := holderTriple_two_two_one_LI
  have hmul := eLpNorm_smul_le_mul_eLpNorm hf.aestronglyMeasurable hg.aestronglyMeasurable
    (hpqr := holderTriple_two_two_one_LI)
  have hint : Integrable (fun x ↦ |f x| * |g x|) μ := hf.norm.integrable_mul hg.norm
  have hof : ENNReal.ofReal (∫ x, |f x| * |g x| ∂μ) = ∫⁻ x, ‖(f • g) x‖ₑ ∂μ := by
    rw [ofReal_integral_eq_lintegral_ofReal hint
      (Filter.Eventually.of_forall fun _ ↦ by positivity)]
    refine lintegral_congr fun x ↦ ?_
    change ENNReal.ofReal (|f x| * |g x|) = ‖f x * g x‖ₑ
    rw [← ofReal_norm, Real.norm_eq_abs, abs_mul]
  have hle_enn : ENNReal.ofReal (∫ x, |f x| * |g x| ∂μ) ≤ eLpNorm f 2 μ * eLpNorm g 2 μ := by
    rw [hof,
      ← eLpNorm_one_eq_lintegral_eNorm (hf.aestronglyMeasurable.smul hg.aestronglyMeasurable)]
    exact hmul
  have hto := ENNReal.toReal_mono (ENNReal.mul_ne_top hf.eLpNorm_ne_top hg.eLpNorm_ne_top) hle_enn
  rwa [ENNReal.toReal_ofReal (integral_nonneg fun _ ↦ by positivity), ENNReal.toReal_mul] at hto

private lemma memLp_value_l6_of_convex {N : ℕ} (hN : N = 2 ∨ N = 3)
    {Omega : Opens (EuclideanSpace ℝ (Fin N))}
    (hbdd : Bornology.IsBounded (Omega : Set (EuclideanSpace ℝ (Fin N))))
    (hconv : Convex ℝ (Omega : Set (EuclideanSpace ℝ (Fin N))))
    (u : TauCeti.W1p volume Omega 2) :
    MemLp (TauCeti.W1p.value u) 6 (volume.restrict (Omega : Set (EuclideanSpace ℝ (Fin N)))) := by
  have : NeZero N := ⟨by omega⟩
  let e := euclideanSplitFirst N
  let Ω' : Opens (WithLp 2 (ℝ × EuclideanSpace ℝ (Fin (N - 1)))) :=
    ⟨e '' (Omega : Set _), e.toHomeomorph.isOpenMap _ Omega.isOpen⟩
  obtain ⟨L, hLip⟩ := exists_isLipschitzDomainWith_of_convex Omega.isOpen hbdd hconv
  have hbdd' : Bornology.IsBounded (Ω' : Set (WithLp 2 (ℝ × EuclideanSpace ℝ (Fin (N - 1))))) :=
    e.lipschitzWith.isBounded_image hbdd
  have hdim : Module.finrank ℝ (WithLp 2 (ℝ × EuclideanSpace ℝ (Fin (N - 1)))) = N := by
    rw [← e.finrank_eq, finrank_euclideanSpace, Fintype.card_fin]
  have hpre : (Ω' : Set _) = e.symm ⁻¹' (Omega : Set _) := by
    ext z
    exact ⟨fun ⟨x, hx, hxz⟩ ↦ by subst hxz; simpa using hx,
      fun hz ↦ ⟨e.symm z, hz, e.apply_symm_apply z⟩⟩
  have hmp : MeasurePreserving e.symm (volume.restrict (Ω' : Set _))
      (volume.restrict (Omega : Set _)) :=
    TauCeti.PDE.measurePreserving_restrict_of_lie e.symm hpre
  let u' : TauCeti.W1p volume Ω' 2 :=
    TauCeti.W1p.compAffineIsometryEquivL e.symm.toAffineIsometryEquiv hpre u
  have heq_norm : eLpNorm (TauCeti.W1p.value u) 6 (volume.restrict (Omega : Set _)) =
      eLpNorm (TauCeti.W1p.value u') 6 (volume.restrict (Ω' : Set _)) := by
    rw [eLpNorm_congr_ae
      (TauCeti.W1p.value_compAffineIsometryEquivL_ae e.symm.toAffineIsometryEquiv hpre u)]
    exact (eLpNorm_comp_measurePreserving (Lp.aestronglyMeasurable _) hmp).symm
  change eLpNorm (TauCeti.W1p.value u) 6 (volume.restrict (Omega : Set _)) < ⊤
  rw [heq_norm]
  rcases hN with rfl | rfl
  · have hgain : (2 : ℝ≥0∞)⁻¹ <
        (6 : ℝ≥0∞)⁻¹ +
          (Module.finrank ℝ (WithLp 2 (ℝ × EuclideanSpace ℝ (Fin (2 - 1)))) : ℝ≥0∞)⁻¹ := by
      rw [hdim]
      change ((2 : ℝ≥0) : ℝ≥0∞)⁻¹ < ((6 : ℝ≥0) : ℝ≥0∞)⁻¹ + ((2 : ℝ≥0) : ℝ≥0∞)⁻¹
      rw [← ENNReal.coe_inv (by positivity), ← ENNReal.coe_inv (by positivity),
        ← ENNReal.coe_add, ENNReal.coe_lt_coe, ← NNReal.coe_lt_coe]
      push_cast; norm_num
    obtain ⟨C₀, hC₀⟩ :=
      TauCeti.W1p.exists_eLpNorm_value_le_of_subcritical_gain_of_isLipschitzDomainWith
        (p := 2) (s := 6) (by simp) hgain hLip hbdd'
    exact lt_of_le_of_lt (hC₀ u') (ENNReal.mul_lt_top ENNReal.coe_lt_top (by simp [eNorm_lt_top]))
  · have hexp : (6 : ℝ≥0∞)⁻¹ +
        (Module.finrank ℝ (WithLp 2 (ℝ × EuclideanSpace ℝ (Fin (3 - 1)))) : ℝ≥0∞)⁻¹ =
        (2 : ℝ≥0∞)⁻¹ := by
      rw [hdim]
      change ((6 : ℝ≥0) : ℝ≥0∞)⁻¹ + ((3 : ℝ≥0) : ℝ≥0∞)⁻¹ = ((2 : ℝ≥0) : ℝ≥0∞)⁻¹
      rw [← ENNReal.coe_inv (by positivity), ← ENNReal.coe_inv (by positivity),
        ← ENNReal.coe_inv (by positivity), ← ENNReal.coe_add, ENNReal.coe_inj,
        ← NNReal.coe_inj]
      push_cast; norm_num
    obtain ⟨C₀, hC₀⟩ := TauCeti.W1p.exists_eLpNorm_value_le_of_isLipschitzDomainWith
      (p := 2) (pstar := 6) (by simp) hexp hLip hbdd' le_rfl
    exact lt_of_le_of_lt (hC₀ u') (ENNReal.mul_lt_top ENNReal.coe_lt_top (by simp [eNorm_lt_top]))

private lemma eLpNorm_four_le_of_two_six {α E : Type*} [MeasurableSpace α] {μ : Measure α}
    [NormedAddCommGroup E] {f : α → E} (hf2 : MemLp f 2 μ) (hf6 : MemLp f 6 μ) :
    (eLpNorm f 4 μ).toReal ≤
      (eLpNorm f 2 μ).toReal ^ ((1 : ℝ) / 4) * (eLpNorm f 6 μ).toReal ^ ((3 : ℝ) / 4) := by
  have : ENNReal.HolderTriple 2 2 1 := holderTriple_two_two_one_LI
  have hmeas : AEStronglyMeasurable f μ := hf2.aestronglyMeasurable
  have hg1_meas : AEStronglyMeasurable (fun x ↦ ‖f x‖) μ := hmeas.norm
  have hg2_meas : AEStronglyMeasurable (fun x ↦ ‖f x‖ ^ 3) μ := hmeas.norm.pow 3
  have hmul := eLpNorm_smul_le_mul_eLpNorm hg1_meas hg2_meas
    (hpqr := holderTriple_two_two_one_LI)
  have h4_eq : eLpNorm f 4 μ ^ (4 : ℝ) = eLpNorm ((fun x ↦ ‖f x‖) • (fun x ↦ ‖f x‖ ^ 3)) 1 μ := by
    have hp4 : (4 : ℝ≥0∞).toReal = 4 := by norm_num
    rw [← eLpNorm_eNorm f hmeas, ← hp4,
      TauCeti.eLpNorm_rpow_eq_lintegral (by norm_num) (by norm_num) hmeas.eNorm,
      eLpNorm_one_eq_lintegral_eNorm (hg1_meas.smul hg2_meas), hp4]
    refine lintegral_congr fun x ↦ ?_
    change ‖f x‖ₑ ^ (4 : ℝ) = ‖‖f x‖ * ‖f x‖ ^ 3‖ₑ
    have hp3 : 0 ≤ ‖f x‖ * ‖f x‖ ^ 3 := mul_nonneg (norm_nonneg _) (pow_nonneg (norm_nonneg _) 3)
    rw [Real.eNorm_eq_ofReal_abs, abs_of_nonneg hp3, ← ofReal_norm,
      ENNReal.ofReal_rpow_of_nonneg (norm_nonneg _) (by norm_num : (0 : ℝ) ≤ 4)]
    congr 1
    rw [show (4 : ℝ) = ((4 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]
    ring
  have h1_eq : eLpNorm (fun x ↦ ‖f x‖) 2 μ = eLpNorm f 2 μ := eLpNorm_norm f hmeas
  have h2_eq : eLpNorm (fun x ↦ ‖f x‖ ^ 3) 2 μ ^ (2 : ℝ) = eLpNorm f 6 μ ^ (6 : ℝ) := by
    have hp2 : (2 : ℝ≥0∞).toReal = 2 := by norm_num
    have hp6 : (6 : ℝ≥0∞).toReal = 6 := by norm_num
    rw [← eLpNorm_eNorm _ hg2_meas, ← hp2,
      TauCeti.eLpNorm_rpow_eq_lintegral (by norm_num) (by norm_num) hg2_meas.eNorm,
      ← eLpNorm_eNorm f hmeas, ← hp6,
      TauCeti.eLpNorm_rpow_eq_lintegral (by norm_num) (by norm_num) hmeas.eNorm, hp2, hp6]
    refine lintegral_congr fun x ↦ ?_
    change ‖‖f x‖ ^ 3‖ₑ ^ (2 : ℝ) = ‖f x‖ₑ ^ (6 : ℝ)
    have hp3 : 0 ≤ ‖f x‖ ^ 3 := pow_nonneg (norm_nonneg _) 3
    rw [Real.eNorm_eq_ofReal_abs, abs_of_nonneg hp3,
      ENNReal.ofReal_rpow_of_nonneg hp3 (by norm_num : (0 : ℝ) ≤ 2), ← ofReal_norm,
      ENNReal.ofReal_rpow_of_nonneg (norm_nonneg _) (by norm_num : (0 : ℝ) ≤ 6)]
    congr 1
    rw [show (2 : ℝ) = ((2 : ℕ) : ℝ) by norm_num, Real.rpow_natCast,
      show (6 : ℝ) = ((6 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]
    ring
  have h4_le_enn : eLpNorm f 4 μ ^ (4 : ℝ) ≤ eLpNorm f 2 μ * eLpNorm f 6 μ ^ (3 : ℝ) := by
    have h2_root : eLpNorm (fun x ↦ ‖f x‖ ^ 3) 2 μ = eLpNorm f 6 μ ^ (3 : ℝ) := by
      have hpow := congrArg (· ^ ((1 : ℝ) / 2)) h2_eq
      change (eLpNorm (fun x ↦ ‖f x‖ ^ 3) 2 μ ^ (2 : ℝ)) ^ ((1 : ℝ) / 2) =
        (eLpNorm f 6 μ ^ (6 : ℝ)) ^ ((1 : ℝ) / 2) at hpow
      rw [← ENNReal.rpow_mul, ← ENNReal.rpow_mul,
        show (2 : ℝ) * (1 / 2) = 1 by norm_num,
        show (6 : ℝ) * (1 / 2) = 3 by norm_num, ENNReal.rpow_one] at hpow
      exact hpow
    rw [h4_eq, ← h1_eq, ← h2_root]
    exact hmul
  have h2_nt : eLpNorm f 2 μ ≠ ⊤ := hf2.eLpNorm_ne_top
  have h6_nt : eLpNorm f 6 μ ≠ ⊤ := hf6.eLpNorm_ne_top
  have h6_pow_nt : eLpNorm f 6 μ ^ (3 : ℝ) ≠ ⊤ := ENNReal.rpow_ne_top_of_nonneg (by norm_num) h6_nt
  have h4_le : (eLpNorm f 4 μ).toReal ^ (4 : ℝ) ≤
      (eLpNorm f 2 μ).toReal * (eLpNorm f 6 μ).toReal ^ (3 : ℝ) := by
    have hto := ENNReal.toReal_mono (ENNReal.mul_ne_top h2_nt h6_pow_nt) h4_le_enn
    rwa [← ENNReal.toReal_rpow, ENNReal.toReal_mul, ← ENNReal.toReal_rpow] at hto
  have hpow := Real.rpow_le_rpow (by positivity) h4_le (by norm_num : (0 : ℝ) ≤ 1 / 4)
  rw [← Real.rpow_mul ENNReal.toReal_nonneg, Real.mul_rpow ENNReal.toReal_nonneg (by positivity),
    ← Real.rpow_mul ENNReal.toReal_nonneg] at hpow
  norm_num at hpow
  exact hpow

/-- Width-dependent $L^4(\Omega)$ interpolation bound on $H^1_0(\Omega)$:
$\|u\|_{L^4} \le (d / \sqrt{2})^{1/4} C_6^{3/4} \|u\|_{H^1_0}$ via Poincaré and
$L^4 \le L^2_{1/4} L^6_{3/4}$. -/
theorem h10_value_l4_width_le {N : ℕ} (hN : N = 2 ∨ N = 3)
    {Omega : Opens (EuclideanSpace ℝ (Fin N))}
    (hbdd : Bornology.IsBounded (Omega : Set (EuclideanSpace ℝ (Fin N))))
    (hconv : Convex ℝ (Omega : Set (EuclideanSpace ℝ (Fin N))))
    {d C₆ : ℝ} (hwidth : HasDomainWidth (Omega : Set (EuclideanSpace ℝ (Fin N))) d)
    (hC6 : 0 < C₆)
    (hL6 : ∀ u : TauCeti.W1p0 volume Omega 2,
      (eLpNorm (TauCeti.W1p.value (u : TauCeti.W1p volume Omega 2)) 6
        (volume.restrict (Omega : Set _))).toReal ≤
        C₆ * ‖TauCeti.W1p.gradient (u : TauCeti.W1p volume Omega 2)‖)
    (u : TauCeti.W1p0 volume Omega 2) :
    (eLpNorm (TauCeti.W1p.value (u : TauCeti.W1p volume Omega 2)) 4
      (volume.restrict (Omega : Set (EuclideanSpace ℝ (Fin N))))).toReal ≤
      (d / Real.sqrt 2) ^ ((1 : ℝ) / 4) * C₆ ^ ((3 : ℝ) / 4) * ‖u‖ := by
  have : NeZero N := ⟨by omega⟩
  let μ := volume.restrict (Omega : Set (EuclideanSpace ℝ (Fin N)))
  have hd_pos : 0 < d := (hasDomainWidth_def _ _).1 hwidth |>.1
  have hcP_nn : 0 ≤ d / Real.sqrt 2 := by positivity
  let u1 : TauCeti.W1p volume Omega 2 := u
  have h2_mem : MemLp (TauCeti.W1p.value u1) 2 μ := Lp.memLp _
  have h6_mem : MemLp (TauCeti.W1p.value u1) 6 μ := memLp_value_l6_of_convex hN hbdd hconv u1
  have hint := eLpNorm_four_le_of_two_six h2_mem h6_mem
  have h2_eq : (eLpNorm (TauCeti.W1p.value u1) 2 μ).toReal = ‖TauCeti.W1p.value u1‖ :=
    (Lp.norm_def _).symm
  have hpoinc : (eLpNorm (TauCeti.W1p.value u1) 2 μ).toReal ≤
      (d / Real.sqrt 2) * ‖TauCeti.W1p.gradient u1‖ := by
    rw [h2_eq]; exact poincare_l2_le_width_div_sqrt_two hwidth u
  have hp1 : (eLpNorm (TauCeti.W1p.value u1) 2 μ).toReal ^ ((1 : ℝ) / 4) ≤
      ((d / Real.sqrt 2) * ‖TauCeti.W1p.gradient u1‖) ^ ((1 : ℝ) / 4) :=
    Real.rpow_le_rpow ENNReal.toReal_nonneg hpoinc (by norm_num)
  have hp2 : (eLpNorm (TauCeti.W1p.value u1) 6 μ).toReal ^ ((3 : ℝ) / 4) ≤
      (C₆ * ‖TauCeti.W1p.gradient u1‖) ^ ((3 : ℝ) / 4) :=
    Real.rpow_le_rpow ENNReal.toReal_nonneg (hL6 u) (by norm_num)
  have hgrad_split :
      ((d / Real.sqrt 2) * ‖TauCeti.W1p.gradient u1‖) ^ ((1 : ℝ) / 4) *
        (C₆ * ‖TauCeti.W1p.gradient u1‖) ^ ((3 : ℝ) / 4) =
      (d / Real.sqrt 2) ^ ((1 : ℝ) / 4) * C₆ ^ ((3 : ℝ) / 4) * ‖TauCeti.W1p.gradient u1‖ := by
    rw [Real.mul_rpow hcP_nn (norm_nonneg _), Real.mul_rpow hC6.le (norm_nonneg _)]
    have hg_pow : ‖TauCeti.W1p.gradient u1‖ ^ ((1 : ℝ) / 4) *
        ‖TauCeti.W1p.gradient u1‖ ^ ((3 : ℝ) / 4) = ‖TauCeti.W1p.gradient u1‖ := by
      by_cases hg0 : ‖TauCeti.W1p.gradient u1‖ = 0
      · rw [hg0, Real.zero_rpow (by norm_num), zero_mul]
      · have hg_pos : 0 < ‖TauCeti.W1p.gradient u1‖ :=
          lt_of_le_of_ne (norm_nonneg _) (Ne.symm hg0)
        rw [← Real.rpow_add hg_pos]
        norm_num
    calc (d / Real.sqrt 2) ^ ((1 : ℝ) / 4) * ‖TauCeti.W1p.gradient u1‖ ^ ((1 : ℝ) / 4) *
          (C₆ ^ ((3 : ℝ) / 4) * ‖TauCeti.W1p.gradient u1‖ ^ ((3 : ℝ) / 4))
        = (d / Real.sqrt 2) ^ ((1 : ℝ) / 4) * C₆ ^ ((3 : ℝ) / 4) *
            (‖TauCeti.W1p.gradient u1‖ ^ ((1 : ℝ) / 4) *
              ‖TauCeti.W1p.gradient u1‖ ^ ((3 : ℝ) / 4)) := by ring
      _ = (d / Real.sqrt 2) ^ ((1 : ℝ) / 4) * C₆ ^ ((3 : ℝ) / 4) * ‖TauCeti.W1p.gradient u1‖ := by
          rw [hg_pow]
  have hnorm_le : ‖TauCeti.W1p.gradient u1‖ ≤ ‖u‖ := TauCeti.W1p.norm_gradient_le u1
  calc (eLpNorm (TauCeti.W1p.value u1) 4 μ).toReal
      ≤ (eLpNorm (TauCeti.W1p.value u1) 2 μ).toReal ^ ((1 : ℝ) / 4) *
          (eLpNorm (TauCeti.W1p.value u1) 6 μ).toReal ^ ((3 : ℝ) / 4) := hint
    _ ≤ ((d / Real.sqrt 2) * ‖TauCeti.W1p.gradient u1‖) ^ ((1 : ℝ) / 4) *
          (C₆ * ‖TauCeti.W1p.gradient u1‖) ^ ((3 : ℝ) / 4) :=
        mul_le_mul hp1 hp2 (by positivity) (by positivity)
    _ = (d / Real.sqrt 2) ^ ((1 : ℝ) / 4) * C₆ ^ ((3 : ℝ) / 4) *
          ‖TauCeti.W1p.gradient u1‖ := hgrad_split
    _ ≤ (d / Real.sqrt 2) ^ ((1 : ℝ) / 4) * C₆ ^ ((3 : ℝ) / 4) * ‖u‖ :=
        mul_le_mul_of_nonneg_left hnorm_le (by positivity)

/-- Integrability and Hölder bound for the divergence product integral
`∫_Ω (⟪∇ n, ∇ ρ'⟫ + Δ ρ' * n) z` with `n, z ∈ W^{1,2}(Ω)` and `ρ' ∈ W^{2,2}(Ω)`. -/
theorem abs_setIntegral_div_prod_mul_le {N : ℕ} (hN : N = 2 ∨ N = 3)
    {Omega : Opens (EuclideanSpace ℝ (Fin N))}
    (hbdd : Bornology.IsBounded (Omega : Set (EuclideanSpace ℝ (Fin N))))
    (hconv : Convex ℝ (Omega : Set (EuclideanSpace ℝ (Fin N))))
    (n : TauCeti.W1p volume Omega 2) (ρ' : TauCeti.Wkp volume Omega 2 2)
    (z : TauCeti.W1p volume Omega 2) :
    IntegrableOn (fun x ↦
      (⟪TauCeti.W1p.gradient n x,
          TauCeti.W1p.gradient (TauCeti.Wkp.firstOrder 1 ρ') x⟫_ℝ +
        wkpLaplacian ρ' x * TauCeti.W1p.value n x) * TauCeti.W1p.value z x)
      (Omega : Set (EuclideanSpace ℝ (Fin N))) volume ∧
    |∫ x in (Omega : Set (EuclideanSpace ℝ (Fin N))),
        (⟪TauCeti.W1p.gradient n x,
            TauCeti.W1p.gradient (TauCeti.Wkp.firstOrder 1 ρ') x⟫_ℝ +
          wkpLaplacian ρ' x * TauCeti.W1p.value n x) * TauCeti.W1p.value z x| ≤
      (‖TauCeti.W1p.gradient n‖ *
          (eLpNorm (TauCeti.W1p.gradient (TauCeti.Wkp.firstOrder 1 ρ')) 4
            (volume.restrict (Omega : Set (EuclideanSpace ℝ (Fin N))))).toReal +
        ‖wkpLaplacian ρ'‖ *
          (eLpNorm (TauCeti.W1p.value n) 4
            (volume.restrict (Omega : Set (EuclideanSpace ℝ (Fin N))))).toReal) *
        (eLpNorm (TauCeti.W1p.value z) 4
          (volume.restrict (Omega : Set (EuclideanSpace ℝ (Fin N))))).toReal := by
  let μ := volume.restrict (Omega : Set (EuclideanSpace ℝ (Fin N)))
  have : ENNReal.HolderTriple 4 4 2 := holderTriple_four_four_two_LI
  have hgn : MemLp (TauCeti.W1p.gradient n) 2 μ := Lp.memLp _
  have hgr : MemLp (TauCeti.W1p.gradient (TauCeti.Wkp.firstOrder 1 ρ')) 4 μ :=
    memLp_grad_wkp2_l4 hN hbdd hconv ρ'
  have hlap : MemLp (wkpLaplacian ρ') 2 μ := Lp.memLp _
  have hvn : MemLp (TauCeti.W1p.value n) 4 μ := memLp_value_l4_of_convex hN hbdd hconv n
  have hvz : MemLp (TauCeti.W1p.value z) 4 μ := memLp_value_l4_of_convex hN hbdd hconv z
  have hp1_l2 : MemLp (fun x ↦
      ‖TauCeti.W1p.gradient (TauCeti.Wkp.firstOrder 1 ρ') x‖ * |TauCeti.W1p.value z x|) 2 μ :=
    hgr.norm.fun_mul hvz.norm
  have hp2_l2 : MemLp (fun x ↦ |TauCeti.W1p.value n x| * |TauCeti.W1p.value z x|) 2 μ :=
    hvn.norm.fun_mul hvz.norm
  have hint1_dom : Integrable (fun x ↦ ‖TauCeti.W1p.gradient n x‖ *
      (‖TauCeti.W1p.gradient (TauCeti.Wkp.firstOrder 1 ρ') x‖ * |TauCeti.W1p.value z x|)) μ := by
    have : ENNReal.HolderTriple 2 2 1 := holderTriple_two_two_one_LI
    exact hgn.norm.integrable_mul hp1_l2
  have hint2_dom : Integrable (fun x ↦ |wkpLaplacian ρ' x| *
      (|TauCeti.W1p.value n x| * |TauCeti.W1p.value z x|)) μ := by
    have : ENNReal.HolderTriple 2 2 1 := holderTriple_two_two_one_LI
    exact hlap.norm.integrable_mul hp2_l2
  have hint1 : Integrable (fun x ↦
      ⟪TauCeti.W1p.gradient n x,
        TauCeti.W1p.gradient (TauCeti.Wkp.firstOrder 1 ρ') x⟫_ℝ * TauCeti.W1p.value z x) μ := by
    refine hint1_dom.mono'
      ((hgn.aestronglyMeasurable.inner hgr.aestronglyMeasurable).mul hvz.aestronglyMeasurable)
      (Filter.Eventually.of_forall fun x ↦ ?_)
    rw [Real.norm_eq_abs, abs_mul]
    calc |⟪TauCeti.W1p.gradient n x,
            TauCeti.W1p.gradient (TauCeti.Wkp.firstOrder 1 ρ') x⟫_ℝ| * |TauCeti.W1p.value z x|
        ≤ (‖TauCeti.W1p.gradient n x‖ *
            ‖TauCeti.W1p.gradient (TauCeti.Wkp.firstOrder 1 ρ') x‖) * |TauCeti.W1p.value z x| :=
          mul_le_mul_of_nonneg_right (abs_real_inner_le_norm _ _) (abs_nonneg _)
      _ = ‖TauCeti.W1p.gradient n x‖ *
            (‖TauCeti.W1p.gradient (TauCeti.Wkp.firstOrder 1 ρ') x‖ *
              |TauCeti.W1p.value z x|) := by ring
  have hint2 : Integrable (fun x ↦
      (wkpLaplacian ρ' x * TauCeti.W1p.value n x) * TauCeti.W1p.value z x) μ := by
    refine hint2_dom.mono'
      ((hlap.aestronglyMeasurable.mul hvn.aestronglyMeasurable).mul hvz.aestronglyMeasurable)
      (Filter.Eventually.of_forall fun x ↦ ?_)
    rw [Real.norm_eq_abs, abs_mul, abs_mul, mul_assoc]
  have hint_all : IntegrableOn (fun x ↦
      (⟪TauCeti.W1p.gradient n x,
          TauCeti.W1p.gradient (TauCeti.Wkp.firstOrder 1 ρ') x⟫_ℝ +
        wkpLaplacian ρ' x * TauCeti.W1p.value n x) * TauCeti.W1p.value z x)
      (Omega : Set _) volume :=
    (hint1.add hint2).congr (Filter.Eventually.of_forall fun x ↦ by
      simp only [Pi.add_apply]; ring)
  refine ⟨hint_all, ?_⟩
  have hb1 : |∫ x in (Omega : Set _),
      ⟪TauCeti.W1p.gradient n x,
        TauCeti.W1p.gradient (TauCeti.Wkp.firstOrder 1 ρ') x⟫_ℝ * TauCeti.W1p.value z x| ≤
      ‖TauCeti.W1p.gradient n‖ *
        (eLpNorm (TauCeti.W1p.gradient (TauCeti.Wkp.firstOrder 1 ρ')) 4 μ).toReal *
        (eLpNorm (TauCeti.W1p.value z) 4 μ).toReal := by
    have hcs := setIntegral_abs_mul_le_l2_LI hgn.norm hp1_l2
    have heq_a : ∫ x in (Omega : Set _),
        abs ‖TauCeti.W1p.gradient n x‖ *
          abs (‖TauCeti.W1p.gradient (TauCeti.Wkp.firstOrder 1 ρ') x‖ * |TauCeti.W1p.value z x|) =
        ∫ x in (Omega : Set _), ‖TauCeti.W1p.gradient n x‖ *
          (‖TauCeti.W1p.gradient (TauCeti.Wkp.firstOrder 1 ρ') x‖ * |TauCeti.W1p.value z x|) := by
      refine integral_congr_ae (Filter.Eventually.of_forall fun x ↦ ?_)
      dsimp only
      rw [abs_of_nonneg (norm_nonneg _), abs_of_nonneg (by positivity)]
    have hmul_enn := eLpNorm_smul_le_mul_eLpNorm hgr.norm.aestronglyMeasurable
      hvz.norm.aestronglyMeasurable (hpqr := holderTriple_four_four_two_LI)
    have hhp1 : (eLpNorm (fun x ↦
        ‖TauCeti.W1p.gradient (TauCeti.Wkp.firstOrder 1 ρ') x‖ *
          |TauCeti.W1p.value z x|) 2 μ).toReal ≤
        (eLpNorm (TauCeti.W1p.gradient (TauCeti.Wkp.firstOrder 1 ρ')) 4 μ).toReal *
          (eLpNorm (TauCeti.W1p.value z) 4 μ).toReal := by
      rw [eLpNorm_norm _ hgr.aestronglyMeasurable,
        eLpNorm_norm _ hvz.aestronglyMeasurable] at hmul_enn
      have hto := ENNReal.toReal_mono
        (ENNReal.mul_ne_top hgr.eLpNorm_ne_top hvz.eLpNorm_ne_top) hmul_enn
      rwa [ENNReal.toReal_mul] at hto
    calc |∫ x in (Omega : Set _),
          ⟪TauCeti.W1p.gradient n x,
            TauCeti.W1p.gradient (TauCeti.Wkp.firstOrder 1 ρ') x⟫_ℝ * TauCeti.W1p.value z x|
        ≤ ∫ x in (Omega : Set _), |⟪TauCeti.W1p.gradient n x,
            TauCeti.W1p.gradient (TauCeti.Wkp.firstOrder 1 ρ') x⟫_ℝ * TauCeti.W1p.value z x| :=
          abs_integral_le_integral_abs
      _ ≤ ∫ x in (Omega : Set _), ‖TauCeti.W1p.gradient n x‖ *
            (‖TauCeti.W1p.gradient (TauCeti.Wkp.firstOrder 1 ρ') x‖ * |TauCeti.W1p.value z x|) :=
          integral_mono hint1.norm hint1_dom fun x ↦ by
            rw [abs_mul]
            exact (mul_le_mul_of_nonneg_right (abs_real_inner_le_norm _ _)
              (abs_nonneg _)).trans_eq (by ring)
      _ ≤ (eLpNorm (fun x ↦ ‖TauCeti.W1p.gradient n x‖) 2 μ).toReal *
            (eLpNorm (fun x ↦ ‖TauCeti.W1p.gradient (TauCeti.Wkp.firstOrder 1 ρ') x‖ *
              |TauCeti.W1p.value z x|) 2 μ).toReal := heq_a ▸ hcs
      _ = ‖TauCeti.W1p.gradient n‖ *
            (eLpNorm (fun x ↦ ‖TauCeti.W1p.gradient (TauCeti.Wkp.firstOrder 1 ρ') x‖ *
              |TauCeti.W1p.value z x|) 2 μ).toReal := by
          rw [eLpNorm_norm _ hgn.aestronglyMeasurable, ← Lp.norm_def]
      _ ≤ ‖TauCeti.W1p.gradient n‖ *
            ((eLpNorm (TauCeti.W1p.gradient (TauCeti.Wkp.firstOrder 1 ρ')) 4 μ).toReal *
              (eLpNorm (TauCeti.W1p.value z) 4 μ).toReal) :=
          mul_le_mul_of_nonneg_left hhp1 (norm_nonneg _)
      _ = ‖TauCeti.W1p.gradient n‖ *
            (eLpNorm (TauCeti.W1p.gradient (TauCeti.Wkp.firstOrder 1 ρ')) 4 μ).toReal *
            (eLpNorm (TauCeti.W1p.value z) 4 μ).toReal := by ring
  have hb2 : |∫ x in (Omega : Set _),
      (wkpLaplacian ρ' x * TauCeti.W1p.value n x) * TauCeti.W1p.value z x| ≤
      ‖wkpLaplacian ρ'‖ * (eLpNorm (TauCeti.W1p.value n) 4 μ).toReal *
        (eLpNorm (TauCeti.W1p.value z) 4 μ).toReal := by
    have hcs := setIntegral_abs_mul_le_l2_LI hlap.norm hp2_l2
    have heq_b : ∫ x in (Omega : Set _),
        |‖wkpLaplacian ρ' x‖| * |(|TauCeti.W1p.value n x| * |TauCeti.W1p.value z x|)| =
        ∫ x in (Omega : Set _), |wkpLaplacian ρ' x| *
          (|TauCeti.W1p.value n x| * |TauCeti.W1p.value z x|) := by
      refine integral_congr_ae (Filter.Eventually.of_forall fun x ↦ ?_)
      dsimp only
      rw [Real.norm_eq_abs, abs_abs]
      congr 1
      exact abs_of_nonneg (mul_nonneg (abs_nonneg _) (abs_nonneg _))
    have hmul_enn := eLpNorm_smul_le_mul_eLpNorm hvn.norm.aestronglyMeasurable
      hvz.norm.aestronglyMeasurable (hpqr := holderTriple_four_four_two_LI)
    have hhp2 :
        (eLpNorm (fun x ↦ |TauCeti.W1p.value n x| * |TauCeti.W1p.value z x|) 2 μ).toReal ≤
        (eLpNorm (TauCeti.W1p.value n) 4 μ).toReal *
          (eLpNorm (TauCeti.W1p.value z) 4 μ).toReal := by
      rw [eLpNorm_norm _ hvn.aestronglyMeasurable,
        eLpNorm_norm _ hvz.aestronglyMeasurable] at hmul_enn
      have hto := ENNReal.toReal_mono
        (ENNReal.mul_ne_top hvn.eLpNorm_ne_top hvz.eLpNorm_ne_top) hmul_enn
      rwa [ENNReal.toReal_mul] at hto
    calc |∫ x in (Omega : Set _),
          (wkpLaplacian ρ' x * TauCeti.W1p.value n x) * TauCeti.W1p.value z x|
        ≤ ∫ x in (Omega : Set _),
            |(wkpLaplacian ρ' x * TauCeti.W1p.value n x) * TauCeti.W1p.value z x| :=
          abs_integral_le_integral_abs
      _ ≤ ∫ x in (Omega : Set _), |wkpLaplacian ρ' x| *
            (|TauCeti.W1p.value n x| * |TauCeti.W1p.value z x|) :=
          integral_mono hint2.norm hint2_dom fun x ↦ by rw [abs_mul, abs_mul, mul_assoc]
      _ ≤ (eLpNorm (fun x ↦ ‖wkpLaplacian ρ' x‖) 2 μ).toReal *
            (eLpNorm (fun x ↦ |TauCeti.W1p.value n x| * |TauCeti.W1p.value z x|) 2 μ).toReal :=
          heq_b ▸ hcs
      _ = ‖wkpLaplacian ρ'‖ *
            (eLpNorm (fun x ↦ |TauCeti.W1p.value n x| * |TauCeti.W1p.value z x|) 2 μ).toReal := by
          rw [eLpNorm_norm _ hlap.aestronglyMeasurable, ← Lp.norm_def]
      _ ≤ ‖wkpLaplacian ρ'‖ *
            ((eLpNorm (TauCeti.W1p.value n) 4 μ).toReal *
              (eLpNorm (TauCeti.W1p.value z) 4 μ).toReal) :=
          mul_le_mul_of_nonneg_left hhp2 (norm_nonneg _)
      _ = ‖wkpLaplacian ρ'‖ * (eLpNorm (TauCeti.W1p.value n) 4 μ).toReal *
            (eLpNorm (TauCeti.W1p.value z) 4 μ).toReal := by ring
  have hsum_int : ∫ x in (Omega : Set _),
      (⟪TauCeti.W1p.gradient n x,
          TauCeti.W1p.gradient (TauCeti.Wkp.firstOrder 1 ρ') x⟫_ℝ +
        wkpLaplacian ρ' x * TauCeti.W1p.value n x) * TauCeti.W1p.value z x =
      (∫ x in (Omega : Set _),
        ⟪TauCeti.W1p.gradient n x,
          TauCeti.W1p.gradient (TauCeti.Wkp.firstOrder 1 ρ') x⟫_ℝ * TauCeti.W1p.value z x) +
      (∫ x in (Omega : Set _),
        (wkpLaplacian ρ' x * TauCeti.W1p.value n x) * TauCeti.W1p.value z x) := by
    rw [← integral_add hint1 hint2]
    refine integral_congr_ae (Filter.Eventually.of_forall fun x ↦ ?_)
    dsimp only; ring
  rw [hsum_int]
  calc |(_ + _)| ≤ |_| + |_| := abs_add_le _ _
    _ ≤ ‖TauCeti.W1p.gradient n‖ *
          (eLpNorm (TauCeti.W1p.gradient (TauCeti.Wkp.firstOrder 1 ρ')) 4 μ).toReal *
          (eLpNorm (TauCeti.W1p.value z) 4 μ).toReal +
        ‖wkpLaplacian ρ'‖ * (eLpNorm (TauCeti.W1p.value n) 4 μ).toReal *
          (eLpNorm (TauCeti.W1p.value z) 4 μ).toReal := add_le_add hb1 hb2
    _ = (‖TauCeti.W1p.gradient n‖ *
            (eLpNorm (TauCeti.W1p.gradient (TauCeti.Wkp.firstOrder 1 ρ')) 4 μ).toReal +
          ‖wkpLaplacian ρ'‖ * (eLpNorm (TauCeti.W1p.value n) 4 μ).toReal) *
          (eLpNorm (TauCeti.W1p.value z) 4 μ).toReal := by ring

/-- Integration by parts for `n ∈ W^{1,2}(Ω)`, `ρ' ∈ W^{2,2}(Ω)`, and `φ ∈ H^1_0(Ω)`:
`∫_Ω ⟪n ∇ ρ', ∇ φ⟫ = - ∫_Ω (⟪∇ n, ∇ ρ'⟫ + Δ ρ' · n) φ`. -/
theorem setIntegral_inner_value_smul_grad_wkp2_grad_w1p0 {N : ℕ} (hN : N = 2 ∨ N = 3)
    {Omega : Opens (EuclideanSpace ℝ (Fin N))}
    (hbdd : Bornology.IsBounded (Omega : Set (EuclideanSpace ℝ (Fin N))))
    (hconv : Convex ℝ (Omega : Set (EuclideanSpace ℝ (Fin N))))
    (n : TauCeti.W1p volume Omega 2) (ρ' : TauCeti.Wkp volume Omega 2 2)
    (φ : TauCeti.W1p0 volume Omega 2) :
    ∫ x in (Omega : Set (EuclideanSpace ℝ (Fin N))),
        ⟪TauCeti.W1p.value n x •
            TauCeti.W1p.gradient (TauCeti.Wkp.firstOrder 1 ρ') x,
          TauCeti.W1p.gradient (φ : TauCeti.W1p volume Omega 2) x⟫_ℝ =
      - ∫ x in (Omega : Set (EuclideanSpace ℝ (Fin N))),
          (⟪TauCeti.W1p.gradient n x,
              TauCeti.W1p.gradient (TauCeti.Wkp.firstOrder 1 ρ') x⟫_ℝ +
            wkpLaplacian ρ' x * TauCeti.W1p.value n x) *
          TauCeti.W1p.value (φ : TauCeti.W1p volume Omega 2) x := by
  let μ := volume.restrict (Omega : Set (EuclideanSpace ℝ (Fin N)))
  have : ENNReal.HolderTriple 4 4 2 := holderTriple_four_four_two_LI
  have hprod : MemLp (fun x ↦
      TauCeti.W1p.value n x • TauCeti.W1p.gradient (TauCeti.Wkp.firstOrder 1 ρ') x) 2 μ :=
    (memLp_value_l4_of_convex hN hbdd hconv n).smul (memLp_grad_wkp2_l4 hN hbdd hconv ρ')
  let fL : Lp (EuclideanSpace ℝ (Fin N)) 2 μ :=
    hprod.toLp (fun x ↦
      TauCeti.W1p.value n x • TauCeti.W1p.gradient (TauCeti.Wkp.firstOrder 1 ρ') x)
  let L : TauCeti.W1p volume Omega 2 →L[ℝ] ℝ :=
    (innerSL ℝ fL).comp (TauCeti.W1p.gradientL (mu := volume) (Omega := Omega) (p := 2))
  let Rfn : TauCeti.W1p volume Omega 2 → ℝ := fun z ↦
    - ∫ x in (Omega : Set (EuclideanSpace ℝ (Fin N))),
        (⟪TauCeti.W1p.gradient n x,
            TauCeti.W1p.gradient (TauCeti.Wkp.firstOrder 1 ρ') x⟫_ℝ +
          wkpLaplacian ρ' x * TauCeti.W1p.value n x) * TauCeti.W1p.value z x
  have hL_eq : ∀ z : TauCeti.W1p volume Omega 2,
      L z = ∫ x in (Omega : Set (EuclideanSpace ℝ (Fin N))),
        ⟪TauCeti.W1p.value n x • TauCeti.W1p.gradient (TauCeti.Wkp.firstOrder 1 ρ') x,
          TauCeti.W1p.gradient z x⟫_ℝ := fun z ↦ by
    simp only [L, ContinuousLinearMap.comp_apply, innerSL_apply_apply]
    rw [TauCeti.W1p.gradientL_apply, L2.inner_def]
    refine integral_congr_ae ?_
    filter_upwards [hprod.coeFn_toLp] with x hx
    rw [hx, real_inner_comm]
  obtain ⟨C₄, hC4_pos, hL4⟩ := exists_h1_l4_bound hN hbdd hconv
  let K : ℝ := ‖TauCeti.W1p.gradient n‖ *
      (eLpNorm (TauCeti.W1p.gradient (TauCeti.Wkp.firstOrder 1 ρ')) 4 μ).toReal +
    ‖wkpLaplacian ρ'‖ * (eLpNorm (TauCeti.W1p.value n) 4 μ).toReal
  have hK_nn : 0 ≤ K := by positivity
  have hR_cont : Continuous Rfn := by
    rw [Metric.continuous_iff]
    intro z₀ ε hε
    have hden_pos : 0 < K * C₄ + 1 := by positivity
    refine ⟨ε / (K * C₄ + 1), div_pos hε hden_pos, fun z hz ↦ ?_⟩
    rw [dist_eq_norm] at hz
    rw [Real.dist_eq]
    have hintz := (abs_setIntegral_div_prod_mul_le hN hbdd hconv n ρ' z).1
    have hintz0 := (abs_setIntegral_div_prod_mul_le hN hbdd hconv n ρ' z₀).1
    obtain ⟨_, hbd⟩ := abs_setIntegral_div_prod_mul_le hN hbdd hconv n ρ' (z - z₀)
    have hval_sub : TauCeti.W1p.value (z - z₀) = TauCeti.W1p.value z - TauCeti.W1p.value z₀ := by
      simp only [← TauCeti.W1p.valueL_apply, map_sub]
    have hae_sub : (fun x ↦ TauCeti.W1p.value z x - TauCeti.W1p.value z₀ x) =ᵐ[μ]
        TauCeti.W1p.value (z - z₀) := by
      rw [hval_sub]; exact (Lp.coeFn_sub (TauCeti.W1p.value z) (TauCeti.W1p.value z₀)).symm
    have hdiff_eq : Rfn z - Rfn z₀ =
        - ∫ x in (Omega : Set (EuclideanSpace ℝ (Fin N))),
          (⟪TauCeti.W1p.gradient n x,
              TauCeti.W1p.gradient (TauCeti.Wkp.firstOrder 1 ρ') x⟫_ℝ +
            wkpLaplacian ρ' x * TauCeti.W1p.value n x) * TauCeti.W1p.value (z - z₀) x := by
      dsimp only [Rfn]
      have hs : (- ∫ x in (Omega : Set _),
            (⟪TauCeti.W1p.gradient n x,
                TauCeti.W1p.gradient (TauCeti.Wkp.firstOrder 1 ρ') x⟫_ℝ +
              wkpLaplacian ρ' x * TauCeti.W1p.value n x) * TauCeti.W1p.value z x) -
          (- ∫ x in (Omega : Set _),
            (⟪TauCeti.W1p.gradient n x,
                TauCeti.W1p.gradient (TauCeti.Wkp.firstOrder 1 ρ') x⟫_ℝ +
              wkpLaplacian ρ' x * TauCeti.W1p.value n x) * TauCeti.W1p.value z₀ x) =
          - ((∫ x in (Omega : Set _),
            (⟪TauCeti.W1p.gradient n x,
                TauCeti.W1p.gradient (TauCeti.Wkp.firstOrder 1 ρ') x⟫_ℝ +
              wkpLaplacian ρ' x * TauCeti.W1p.value n x) * TauCeti.W1p.value z x) -
          (∫ x in (Omega : Set _),
            (⟪TauCeti.W1p.gradient n x,
                TauCeti.W1p.gradient (TauCeti.Wkp.firstOrder 1 ρ') x⟫_ℝ +
              wkpLaplacian ρ' x * TauCeti.W1p.value n x) * TauCeti.W1p.value z₀ x)) := by ring
      rw [hs, ← integral_sub hintz hintz0]
      congr 1
      refine integral_congr_ae ?_
      filter_upwards [hae_sub] with x hx
      rw [← hx]
      ring
    rw [hdiff_eq, abs_neg]
    calc |∫ x in (Omega : Set _),
          (⟪TauCeti.W1p.gradient n x,
              TauCeti.W1p.gradient (TauCeti.Wkp.firstOrder 1 ρ') x⟫_ℝ +
            wkpLaplacian ρ' x * TauCeti.W1p.value n x) * TauCeti.W1p.value (z - z₀) x|
        ≤ K * (eLpNorm (TauCeti.W1p.value (z - z₀)) 4 μ).toReal := hbd
      _ ≤ K * (C₄ * ‖z - z₀‖) := mul_le_mul_of_nonneg_left (hL4 (z - z₀)) hK_nn
      _ = (K * C₄) * ‖z - z₀‖ := by ring
      _ ≤ (K * C₄ + 1) * ‖z - z₀‖ := by nlinarith [norm_nonneg (z - z₀)]
      _ < (K * C₄ + 1) * (ε / (K * C₄ + 1)) := mul_lt_mul_of_pos_left hz hden_pos
      _ = ε := mul_div_cancel₀ _ hden_pos.ne'
  have hclosed : IsClosed {z : TauCeti.W1p volume Omega 2 | L z = Rfn z} :=
    isClosed_eq L.continuous hR_cont
  have htest : ∀ φ₀ : 𝓓(Omega, ℝ),
      L (TauCeti.W1p.ofTestFunctionₗ volume Omega 2 φ₀) =
        Rfn (TauCeti.W1p.ofTestFunctionₗ volume Omega 2 φ₀) := by
    intro φ₀
    have hderiv : ∀ t : ℝ, ‖deriv (id : ℝ → ℝ) t‖₊ ≤ (1 : ℝ≥0) := fun _ ↦ by simp
    let w : TauCeti.W1p volume Omega 2 :=
      TauCeti.W1p.testFunctionSMulComp (by norm_num : (2 : ℝ≥0∞) ≠ ∞) φ₀ contDiff_id hderiv n
    have hw_mem : w ∈ TauCeti.w1p0Submodule volume Omega 2 :=
      TauCeti.W1p.testFunctionSMulComp_mem_w1p0Submodule (by norm_num) φ₀ contDiff_id hderiv n
    have hibp := setIntegral_inner_gradient_wkp2_w1p0 ρ' ⟨w, hw_mem⟩
    have hv_w := TauCeti.W1p.value_testFunctionSMulComp_ae (mu := volume) (Omega := Omega)
      (p := 2) (by norm_num) φ₀ contDiff_id hderiv n
    have hg_w := TauCeti.W1p.gradient_testFunctionSMulComp_ae (mu := volume) (Omega := Omega)
      (p := 2) (by norm_num) φ₀ contDiff_id hderiv n
    have h1_int : Integrable (fun x ↦
        ⟪TauCeti.W1p.gradient (TauCeti.Wkp.firstOrder 1 ρ') x,
          ((φ₀ : _ → ℝ) x * 1) • TauCeti.W1p.gradient n x⟫_ℝ) μ := by
      have hφ_bdd : ∃ M₀ : ℝ, 0 ≤ M₀ ∧ ∀ x, |(φ₀ : EuclideanSpace ℝ (Fin N) → ℝ) x| ≤ M₀ := by
        obtain ⟨M₀, hM₀⟩ := φ₀.hasCompactSupport.isCompact.exists_bound_of_continuousOn
          φ₀.contDiff.continuous.continuousOn
        refine ⟨max M₀ 0, le_max_right _ _, fun x ↦ ?_⟩
        by_cases hx : x ∈ tsupport (φ₀ : _ → ℝ)
        · exact (hM₀ x hx).trans (le_max_left _ _)
        · rw [image_eq_zero_of_notMem_tsupport hx, abs_zero]
          exact le_max_right _ _
      obtain ⟨M₀, _, hM₀⟩ := hφ_bdd
      have hmn : MemLp (fun x ↦ ((φ₀ : _ → ℝ) x * 1) • TauCeti.W1p.gradient n x) 2 μ :=
        ((Lp.memLp (TauCeti.W1p.gradient n)).norm.const_mul M₀).mono'
          (((φ₀.contDiff.continuous.mul continuous_const).aestronglyMeasurable).smul
            (Lp.memLp _).aestronglyMeasurable)
          (Filter.Eventually.of_forall fun x ↦ by
            rw [norm_smul, mul_one, Real.norm_eq_abs]
            exact mul_le_mul_of_nonneg_right (hM₀ x) (norm_nonneg _))
      exact integrable_inner_of_memLp_LI (Lp.memLp _) hmn
    have hgrad_cont : Continuous (gradient (φ₀ : EuclideanSpace ℝ (Fin N) → ℝ)) :=
      (InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin N))).symm.continuous.comp
        (φ₀.contDiff.continuous_fderiv (by simp))
    have h2_int : Integrable (fun x ↦
        ⟪TauCeti.W1p.gradient (TauCeti.Wkp.firstOrder 1 ρ') x,
          TauCeti.W1p.value n x • gradient (φ₀ : EuclideanSpace ℝ (Fin N) → ℝ) x⟫_ℝ) μ := by
      have hg_bdd : ∃ M₁ : ℝ, 0 ≤ M₁ ∧
          ∀ x, ‖gradient (φ₀ : EuclideanSpace ℝ (Fin N) → ℝ) x‖ ≤ M₁ := by
        obtain ⟨M₁, hM₁⟩ := φ₀.hasCompactSupport.isCompact.exists_bound_of_continuousOn
          (φ₀.contDiff.continuous_fderiv (by simp)).continuousOn
        refine ⟨max M₁ 0, le_max_right _ _, fun x ↦ ?_⟩
        by_cases hx : x ∈ tsupport (φ₀ : _ → ℝ)
        · have hnorm : ‖gradient (φ₀ : _ → ℝ) x‖ = ‖fderiv ℝ (φ₀ : _ → ℝ) x‖ := by
            simp [gradient]
          rw [hnorm]
          exact (hM₁ x hx).trans (le_max_left _ _)
        · have hev : (φ₀ : _ → ℝ) =ᶠ[𝓝 x] 0 := notMem_tsupport_iff_eventuallyEq.1 hx
          have hgd : gradient (φ₀ : _ → ℝ) x = 0 := by simp [gradient, hev.fderiv_eq]
          rw [hgd, norm_zero]
          exact le_max_right _ _
      obtain ⟨M₁, _, hM₁⟩ := hg_bdd
      have hmn : MemLp (fun x ↦ TauCeti.W1p.value n x • gradient (φ₀ : _ → ℝ) x) 2 μ :=
        ((Lp.memLp (TauCeti.W1p.value n)).norm.const_mul M₁).mono'
          ((Lp.memLp (TauCeti.W1p.value n)).aestronglyMeasurable.smul
            hgrad_cont.aestronglyMeasurable)
          (Filter.Eventually.of_forall fun x ↦ by
            rw [norm_smul, Real.norm_eq_abs]
            exact (mul_le_mul_of_nonneg_left (hM₁ x) (abs_nonneg _)).trans_eq (mul_comm _ _))
      exact integrable_inner_of_memLp_LI (Lp.memLp _) hmn
    have hL_grad :
        ∫ x in (Omega : Set (EuclideanSpace ℝ (Fin N))),
          ⟪TauCeti.W1p.gradient (TauCeti.Wkp.firstOrder 1 ρ') x,
            TauCeti.W1p.gradient (w : TauCeti.W1p volume Omega 2) x⟫_ℝ =
          (∫ x in (Omega : Set (EuclideanSpace ℝ (Fin N))),
            ⟪TauCeti.W1p.gradient n x,
              TauCeti.W1p.gradient (TauCeti.Wkp.firstOrder 1 ρ') x⟫_ℝ *
              (φ₀ : EuclideanSpace ℝ (Fin N) → ℝ) x) +
          ∫ x in (Omega : Set (EuclideanSpace ℝ (Fin N))),
            ⟪TauCeti.W1p.gradient (TauCeti.Wkp.firstOrder 1 ρ') x,
              TauCeti.W1p.value n x • gradient (φ₀ : EuclideanSpace ℝ (Fin N) → ℝ) x⟫_ℝ := by
      have hg_congr : ∫ x in (Omega : Set (EuclideanSpace ℝ (Fin N))),
          ⟪TauCeti.W1p.gradient (TauCeti.Wkp.firstOrder 1 ρ') x,
            TauCeti.W1p.gradient (w : TauCeti.W1p volume Omega 2) x⟫_ℝ =
          ∫ x in (Omega : Set (EuclideanSpace ℝ (Fin N))),
            (⟪TauCeti.W1p.gradient (TauCeti.Wkp.firstOrder 1 ρ') x,
                ((φ₀ : _ → ℝ) x * 1) • TauCeti.W1p.gradient n x⟫_ℝ +
              ⟪TauCeti.W1p.gradient (TauCeti.Wkp.firstOrder 1 ρ') x,
                TauCeti.W1p.value n x • gradient (φ₀ : _ → ℝ) x⟫_ℝ) := by
        refine integral_congr_ae ?_
        filter_upwards [hg_w] with x hx
        rw [hx, inner_add_right]
        simp only [deriv_id, id_eq]
      rw [hg_congr, integral_add h1_int h2_int]
      congr 1
      refine integral_congr_ae (Filter.Eventually.of_forall fun x ↦ ?_)
      dsimp only
      rw [inner_smul_right, mul_one, real_inner_comm, mul_comm]
    have hL_φ : L (TauCeti.W1p.ofTestFunctionₗ volume Omega 2 φ₀) =
        ∫ x in (Omega : Set (EuclideanSpace ℝ (Fin N))),
          ⟪TauCeti.W1p.gradient (TauCeti.Wkp.firstOrder 1 ρ') x,
            TauCeti.W1p.value n x • gradient (φ₀ : EuclideanSpace ℝ (Fin N) → ℝ) x⟫_ℝ := by
      rw [hL_eq, TauCeti.W1p.gradient_ofTestFunctionₗ]
      refine integral_congr_ae ?_
      filter_upwards [TauCeti.gradientTestFunctionLp_apply_ae (mu := volume) (Omega := Omega) 2 φ₀]
        with x hx
      rw [hx, inner_smul_left, RCLike.conj_to_real, inner_smul_right]
    have hint1 : Integrable (fun x ↦
        ⟪TauCeti.W1p.gradient n x, TauCeti.W1p.gradient (TauCeti.Wkp.firstOrder 1 ρ') x⟫_ℝ *
          (φ₀ : EuclideanSpace ℝ (Fin N) → ℝ) x) μ :=
      h1_int.congr (Filter.Eventually.of_forall fun x ↦ by
        dsimp only
        rw [inner_smul_right, mul_one, real_inner_comm, mul_comm])
    have hint2 : Integrable (fun x ↦
        (wkpLaplacian ρ' x * TauCeti.W1p.value n x) *
          (φ₀ : EuclideanSpace ℝ (Fin N) → ℝ) x) μ :=
      ((Lp.memLp (wkpLaplacian ρ')).integrable_mul (Lp.memLp (TauCeti.W1p.value w))).congr
        (hv_w.mono fun x hx ↦ by
          dsimp only [Pi.mul_apply, w]
          rw [hx, id_eq]; ring)
    have hR_φ : Rfn (TauCeti.W1p.ofTestFunctionₗ volume Omega 2 φ₀) =
        - ((∫ x in (Omega : Set (EuclideanSpace ℝ (Fin N))),
            ⟪TauCeti.W1p.gradient n x, TauCeti.W1p.gradient (TauCeti.Wkp.firstOrder 1 ρ') x⟫_ℝ *
              (φ₀ : EuclideanSpace ℝ (Fin N) → ℝ) x) +
          ∫ x in (Omega : Set (EuclideanSpace ℝ (Fin N))),
            wkpLaplacian ρ' x * TauCeti.W1p.value (w : TauCeti.W1p volume Omega 2) x) := by
      dsimp only [Rfn]
      have hv_eq : ∫ x in (Omega : Set (EuclideanSpace ℝ (Fin N))),
          wkpLaplacian ρ' x * TauCeti.W1p.value (w : TauCeti.W1p volume Omega 2) x =
          ∫ x in (Omega : Set (EuclideanSpace ℝ (Fin N))),
            (wkpLaplacian ρ' x * TauCeti.W1p.value n x) *
              (φ₀ : EuclideanSpace ℝ (Fin N) → ℝ) x := by
        refine integral_congr_ae ?_
        filter_upwards [hv_w] with x hx
        dsimp only [w]
        rw [hx, id_eq]; ring
      rw [hv_eq, ← integral_add hint1 hint2]
      congr 1
      rw [TauCeti.W1p.value_ofTestFunctionₗ]
      refine integral_congr_ae ?_
      filter_upwards [TauCeti.testFunctionLp_apply_ae (mu := volume) (Omega := Omega) 2 φ₀]
        with x hx
      rw [hx]; ring
    rw [hL_grad] at hibp
    rw [hL_φ, hR_φ]
    linarith
  have heq : L (φ : TauCeti.W1p volume Omega 2) = Rfn (φ : TauCeti.W1p volume Omega 2) :=
    TauCeti.w1p0Submodule_subset_of_isClosed hclosed htest φ.2
  exact (hL_eq _).symm.trans heq

end InterpolationAndIBP

/-! ### Section 2: Explicit Diagonal Laplacian Inverse Bounds and Polyhedral Box $H^2$ Norm -/

section DiagonalLaplacianBounds

/-- Any orthogonal box `TauCeti.polyhedronBox a b` is convex in `EuclideanSpace ℝ (Fin N)`. -/
theorem convex_polyhedronBox {N : ℕ} (a b : Fin N → ℝ) :
    Convex ℝ (TauCeti.polyhedronBox a b : Set (EuclideanSpace ℝ (Fin N))) := by
  intro x hx y hy c₁ c₂ hc₁ hc₂ hsum m
  have hx' := TauCeti.mem_polyhedronBox_iff.1 hx m
  have hy' := TauCeti.mem_polyhedronBox_iff.1 hy m
  simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
  constructor
  · by_cases hc₁0 : c₁ = 0
    · have hc₂1 : c₂ = 1 := by linarith
      rw [hc₁0, hc₂1]; linarith [hy'.1]
    · have hc₁_pos : 0 < c₁ := lt_of_le_of_ne hc₁ (Ne.symm hc₁0)
      have h1 : 0 < c₁ * (x.ofLp m - a m) := mul_pos hc₁_pos (sub_pos.2 hx'.1)
      have h2 : 0 ≤ c₂ * (y.ofLp m - a m) := mul_nonneg hc₂ (sub_nonneg.2 hy'.1.le)
      have h3 : a m = (c₁ + c₂) * a m := by rw [hsum, one_mul]
      linarith
  · by_cases hc₁0 : c₁ = 0
    · have hc₂1 : c₂ = 1 := by linarith
      rw [hc₁0, hc₂1]; linarith [hy'.2]
    · have hc₁_pos : 0 < c₁ := lt_of_le_of_ne hc₁ (Ne.symm hc₁0)
      have h1 : 0 < c₁ * (b m - x.ofLp m) := mul_pos hc₁_pos (sub_pos.2 hx'.2)
      have h2 : 0 ≤ c₂ * (b m - y.ofLp m) := mul_nonneg hc₂ (sub_nonneg.2 hy'.2.le)
      have h3 : b m = (c₁ + c₂) * b m := by rw [hsum, one_mul]
      linarith

/-- If `a m < b m` for all `m`, `TauCeti.polyhedronBox a b` has width `b 0 - a 0` in the `0`-th
coordinate direction. -/
theorem hasDomainWidth_polyhedronBox {N : ℕ} [NeZero N] (a b : Fin N → ℝ)
    (hab : ∀ m : Fin N, a m < b m) :
    HasDomainWidth (TauCeti.polyhedronBox a b : Set (EuclideanSpace ℝ (Fin N))) (b 0 - a 0) := by
  rw [hasDomainWidth_def]
  refine ⟨sub_pos.2 (hab 0), EuclideanSpace.single 0 1, a 0, by simp, fun x hx ↦ ?_⟩
  have hx0 := TauCeti.mem_polyhedronBox_iff.1 hx 0
  rw [EuclideanSpace.inner_single_right, one_mul, add_sub_cancel]
  exact ⟨hx0.1.le, hx0.2.le⟩

private lemma scalar_norm_le_three_halves_of_coerc {d v val g a : ℝ}
    (hv_nn : 0 ≤ v) (hval_nn : 0 ≤ val) (hg_nn : 0 ≤ g) (ha_nn : 0 ≤ a)
    (hd : d ≤ 1) (hpoinc : val ≤ (d / Real.sqrt 2) * g)
    (hv_sq : v ^ 2 = val ^ 2 + g ^ 2) (hg_sq : g ^ 2 ≤ a * v) :
    v ≤ (3 / 2 : ℝ) * a := by
  have hd1 : d / Real.sqrt 2 ≤ 1 / Real.sqrt 2 := div_le_div_of_nonneg_right hd (by positivity)
  have hval_sq : val ^ 2 ≤ (1 / 2 : ℝ) * g ^ 2 := by
    have h1 := (sq_le_sq₀ hval_nn (by positivity)).2
      (hpoinc.trans (mul_le_mul_of_nonneg_right hd1 hg_nn))
    rw [mul_pow, div_pow, one_pow, Real.sq_sqrt (by norm_num)] at h1
    exact h1
  have hv_le : v ^ 2 ≤ (3 / 2 : ℝ) * (a * v) := by linarith
  by_cases hv0 : v = 0
  · rw [hv0]; positivity
  · have hv_pos : 0 < v := lt_of_le_of_ne hv_nn (Ne.symm hv0)
    nlinarith

private lemma dirichletLaplacian_coerc_le {N : ℕ} (hN : N = 2 ∨ N = 3)
    {Omega : Opens (EuclideanSpace ℝ (Fin N))}
    (hbdd : Bornology.IsBounded (Omega : Set (EuclideanSpace ℝ (Fin N))))
    {d : ℝ} (hwidth : HasDomainWidth (Omega : Set (EuclideanSpace ℝ (Fin N))) d)
    (hd : d ≤ 1) (v : TauCeti.W1p0 volume Omega 2) :
    ‖v‖ ≤ (3 / 2 : ℝ) * ‖dirichletLaplacianCLEOfBounded hN hbdd v‖ := by
  have : NeZero N := ⟨by omega⟩
  have h1 : ‖TauCeti.W1p.gradient (v : TauCeti.W1p volume Omega 2)‖ ^ 2 =
      dirichletLaplacianCLEOfBounded hN hbdd v v := by
    rw [dirichletLaplacianCLEOfBounded_apply hN hbdd v v,
      ← TauCeti.W1p.integral_norm_gradient_sq_eq_norm_gradient_sq]
    refine integral_congr_ae (Filter.Eventually.of_forall fun x ↦ ?_)
    dsimp only
    exact (real_inner_self_eq_norm_sq _).symm
  have hgrad_sq : ‖TauCeti.W1p.gradient (v : TauCeti.W1p volume Omega 2)‖ ^ 2 ≤
      ‖dirichletLaplacianCLEOfBounded hN hbdd v‖ * ‖v‖ := by
    calc ‖TauCeti.W1p.gradient (v : TauCeti.W1p volume Omega 2)‖ ^ 2
        = dirichletLaplacianCLEOfBounded hN hbdd v v := h1
      _ ≤ |dirichletLaplacianCLEOfBounded hN hbdd v v| := le_abs_self _
      _ = ‖dirichletLaplacianCLEOfBounded hN hbdd v v‖ := (Real.norm_eq_abs _).symm
      _ ≤ ‖dirichletLaplacianCLEOfBounded hN hbdd v‖ * ‖v‖ :=
          (dirichletLaplacianCLEOfBounded hN hbdd v).le_opNorm v
  have hns : ‖v‖ ^ 2 =
      ‖TauCeti.W1p.value (v : TauCeti.W1p volume Omega 2)‖ ^ 2 +
      ‖TauCeti.W1p.gradient (v : TauCeti.W1p volume Omega 2)‖ ^ 2 := by
    change ‖(v : TauCeti.W1p volume Omega 2)‖ ^ 2 = _
    exact TauCeti.W1p.norm_sq_eq_norm_value_sq_add_norm_gradient_sq _
  exact scalar_norm_le_three_halves_of_coerc (norm_nonneg v) (norm_nonneg _) (norm_nonneg _)
    (norm_nonneg _) hd (poincare_l2_le_width_div_sqrt_two hwidth v) hns hgrad_sq

private lemma opNorm_symm_le_of_coerc {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] (L : E ≃L[ℝ] F) {C : ℝ} (hC : 0 ≤ C)
    (hcoerc : ∀ v : E, ‖v‖ ≤ C * ‖L v‖) :
    ‖(L.symm : F →L[ℝ] E)‖ ≤ C := by
  refine ContinuousLinearMap.opNorm_le_bound _ hC fun y ↦ ?_
  rw [ContinuousLinearEquiv.coe_coe]
  have h := hcoerc (L.symm y)
  rwa [L.apply_symm_apply y] at h

/-- On any bounded open domain of width `d ≤ 1` in `ℝ^N` (`N ∈ {2, 3}`), the inverse Dirichlet
Laplacian `dirichletLaplacianCLEOfBounded.symm : H^{-1}(Ω) →L[ℝ] H^1_0(Ω)` satisfies
`‖(-Δ_D)^{-1}‖ ≤ 3 / 2`. -/
theorem norm_dirichletLaplacianCLEOfBounded_symm_le {N : ℕ} (hN : N = 2 ∨ N = 3)
    {Omega : Opens (EuclideanSpace ℝ (Fin N))}
    (hbdd : Bornology.IsBounded (Omega : Set (EuclideanSpace ℝ (Fin N))))
    {d : ℝ} (hwidth : HasDomainWidth (Omega : Set (EuclideanSpace ℝ (Fin N))) d)
    (hd : d ≤ 1) :
    ‖((dirichletLaplacianCLEOfBounded hN hbdd).symm :
        StrongDual ℝ (TauCeti.W1p0 volume Omega 2) →L[ℝ] TauCeti.W1p0 volume Omega 2)‖ ≤
      3 / 2 :=
  opNorm_symm_le_of_coerc (E := TauCeti.W1p0 volume Omega 2)
    (F := StrongDual ℝ (TauCeti.W1p0 volume Omega 2))
    (dirichletLaplacianCLEOfBounded hN (Omega := Omega) hbdd) (by norm_num)
    (fun v ↦ dirichletLaplacian_coerc_le hN (Omega := Omega) hbdd hwidth hd v)

private lemma scalar_wkp2_norm_le_two {d g val hess f W : ℝ}
    (hd_nn : 0 ≤ d) (hd : d ≤ 1) (hg_nn : 0 ≤ g) (hval_nn : 0 ≤ val) (hhess_nn : 0 ≤ hess)
    (hf_nn : 0 ≤ f) (hW_nn : 0 ≤ W) (hgrad : g ^ 2 ≤ f * val)
    (hpoinc : val ≤ (d / Real.sqrt 2) * g) (hhess : hess ≤ f)
    (hnorm : W ^ 2 = (val ^ 2 + g ^ 2) + hess ^ 2) :
    W ≤ 2 * f := by
  have hd1 : d / Real.sqrt 2 ≤ 1 / Real.sqrt 2 := div_le_div_of_nonneg_right hd (by positivity)
  have hsq_g : g ^ 2 ≤ ((d / Real.sqrt 2) * f) * g := by
    calc g ^ 2 ≤ f * val := hgrad
      _ ≤ f * ((d / Real.sqrt 2) * g) := mul_le_mul_of_nonneg_left hpoinc hf_nn
      _ = ((d / Real.sqrt 2) * f) * g := by ring
  have hg_le : g ≤ (d / Real.sqrt 2) * f := by
    by_cases hg0 : g = 0
    · rw [hg0]; positivity
    · have hg_pos : 0 < g := lt_of_le_of_ne hg_nn (Ne.symm hg0)
      nlinarith
  have hg_sq : g ^ 2 ≤ (1 / 2 : ℝ) * f ^ 2 := by
    have h1 := (sq_le_sq₀ hg_nn (by positivity)).2
      (hg_le.trans (mul_le_mul_of_nonneg_right hd1 hf_nn))
    rw [mul_pow, div_pow, one_pow, Real.sq_sqrt (by norm_num)] at h1
    exact h1
  have hval_sq : val ^ 2 ≤ (1 / 4 : ℝ) * f ^ 2 := by
    have h1 := (sq_le_sq₀ hval_nn (by positivity)).2
      (hpoinc.trans (mul_le_mul_of_nonneg_right hd1 hg_nn))
    rw [mul_pow, div_pow, one_pow, Real.sq_sqrt (by norm_num)] at h1
    linarith
  have hhess_sq : hess ^ 2 ≤ f ^ 2 := (sq_le_sq₀ hhess_nn hf_nn).2 hhess
  have hW_sq : W ^ 2 ≤ (2 * f) ^ 2 := by linarith [sq_nonneg f]
  exact (sq_le_sq₀ hW_nn (by positivity)).1 hW_sq

private lemma polyhedronBox_wkp2_norm_le_two {N : ℕ} (hN : N = 2 ∨ N = 3)
    {a b : Fin N → ℝ} (hab : ∀ m : Fin N, a m < b m) {d : ℝ}
    (hwidth : HasDomainWidth (TauCeti.polyhedronBox a b : Set (EuclideanSpace ℝ (Fin N))) d)
    (hd : d ≤ 1)
    (W : TauCeti.PDE.DirichletW2p.ZeroTraceW2p volume (TauCeti.polyhedronBox a b) 2) :
    ‖W‖ ≤ 2 * ‖-wkpLaplacian (W : TauCeti.Wkp volume (TauCeti.polyhedronBox a b) 2 2)‖ := by
  have : NeZero N := ⟨by omega⟩
  have hd_pos : 0 < d := (hasDomainWidth_def _ _).1 hwidth |>.1
  let Q := TauCeti.polyhedronBox a b
  let f : Lp ℝ 2 (volume.restrict (Q : Set (EuclideanSpace ℝ (Fin N)))) :=
    -wkpLaplacian (W : TauCeti.Wkp volume Q 2 2)
  let u : TauCeti.W1p0 volume Q 2 :=
    ⟨TauCeti.Wkp.firstOrder 1 (W : TauCeti.Wkp volume Q 2 2),
      TauCeti.PDE.DirichletW2p.mem_zeroTraceW2pSubmodule.1 W.2⟩
  have hu_sol : TauCeti.PDE.IsWeakSolutionDirichlet
      (fun _ ↦ (1 : Matrix (Fin N) (Fin N) ℝ)) 0 0 f u := by
    rw [TauCeti.PDE.isWeakSolutionDirichlet_one_zero_zero_iff]
    intro v
    have hdot : ∫ x in (Q : Set (EuclideanSpace ℝ (Fin N))),
        TauCeti.W1p.gradient (v : TauCeti.W1p volume Q 2) x ⬝ᵥ
          TauCeti.W1p.gradient (u : TauCeti.W1p volume Q 2) x =
        ∫ x in (Q : Set (EuclideanSpace ℝ (Fin N))),
          ⟪TauCeti.W1p.gradient (u : TauCeti.W1p volume Q 2) x,
            TauCeti.W1p.gradient (v : TauCeti.W1p volume Q 2) x⟫_ℝ := by
      refine integral_congr_ae (Filter.Eventually.of_forall fun x ↦ ?_)
      dsimp only
      rw [EuclideanSpace.inner_eq_star_dotProduct, star_trivial]
    have hibp := setIntegral_inner_gradient_wkp2_w1p0 (W : TauCeti.Wkp volume Q 2 2) v
    have hW_neg : wkpLaplacian (W : TauCeti.Wkp volume Q 2 2) = -f := (neg_neg _).symm
    have hrhs : - ∫ x in (Q : Set (EuclideanSpace ℝ (Fin N))),
        wkpLaplacian (W : TauCeti.Wkp volume Q 2 2) x *
          TauCeti.W1p.value (v : TauCeti.W1p volume Q 2) x =
        ∫ x in (Q : Set (EuclideanSpace ℝ (Fin N))),
          f x * TauCeti.W1p.value (v : TauCeti.W1p volume Q 2) x := by
      rw [hW_neg, ← integral_neg]
      refine integral_congr_ae ?_
      filter_upwards [Lp.coeFn_neg f] with x hx
      rw [hx, Pi.neg_apply]; ring
    exact hdot.trans (hibp.trans hrhs)
  have hgrad_sq_le :
      ‖TauCeti.W1p.gradient (u : TauCeti.W1p volume Q 2)‖ ^ 2 ≤
        ‖f‖ * ‖TauCeti.W1p.value (u : TauCeti.W1p volume Q 2)‖ := by
    have h1 := (TauCeti.PDE.isWeakSolutionDirichlet_one_zero_zero_iff f u).1 hu_sol u
    have hL : ∫ x in (Q : Set (EuclideanSpace ℝ (Fin N))),
        TauCeti.W1p.gradient (u : TauCeti.W1p volume Q 2) x ⬝ᵥ
          TauCeti.W1p.gradient (u : TauCeti.W1p volume Q 2) x =
        ‖TauCeti.W1p.gradient (u : TauCeti.W1p volume Q 2)‖ ^ 2 := by
      rw [← TauCeti.W1p.integral_norm_gradient_sq_eq_norm_gradient_sq]
      refine integral_congr_ae (Filter.Eventually.of_forall fun x ↦ ?_)
      dsimp only
      have hdot : TauCeti.W1p.gradient (u : TauCeti.W1p volume Q 2) x ⬝ᵥ
          TauCeti.W1p.gradient (u : TauCeti.W1p volume Q 2) x =
          ⟪TauCeti.W1p.gradient (u : TauCeti.W1p volume Q 2) x,
            TauCeti.W1p.gradient (u : TauCeti.W1p volume Q 2) x⟫_ℝ := by
        rw [EuclideanSpace.inner_eq_star_dotProduct, star_trivial]
      rw [hdot, real_inner_self_eq_norm_sq]
    have hR : ∫ x in (Q : Set (EuclideanSpace ℝ (Fin N))),
        f x * TauCeti.W1p.value (u : TauCeti.W1p volume Q 2) x =
        ⟪f, TauCeti.W1p.value (u : TauCeti.W1p volume Q 2)⟫_ℝ := by
      rw [L2.inner_def]
      refine integral_congr_ae (Filter.Eventually.of_forall fun x ↦ ?_)
      dsimp only
      rw [RCLike.inner_apply, conj_trivial, mul_comm]
    rw [hL, hR] at h1
    exact h1 ▸ real_inner_le_norm f (TauCeti.W1p.value (u : TauCeti.W1p volume Q 2))
  have hhess := (TauCeti.PDE.neg_trace_iteratedGradient_ae_eq_and_setIntegral_sq_polyhedronBox
    hab hu_sol (W : TauCeti.Wkp volume Q 2 2) (TauCeti.Wkp.firstOrder_one _).symm).2.2
  have hnorm : ‖W‖ ^ 2 =
      (‖TauCeti.W1p.value (u : TauCeti.W1p volume Q 2)‖ ^ 2 +
        ‖TauCeti.W1p.gradient (u : TauCeti.W1p volume Q 2)‖ ^ 2) +
      ‖TauCeti.Wkp.iteratedGradient 1 (W : TauCeti.Wkp volume Q 2 2)‖ ^ 2 := by
    let W₂ : TauCeti.Wkp volume Q 2 2 := W
    have hW_norm := TauCeti.Wkp.norm_sq_eq_norm_lowerOrder_sq_add_norm_iteratedGradient_sq 1 W₂
    have hlo : ‖TauCeti.Wkp.lowerOrder 1 W₂‖ = ‖(u : TauCeti.W1p volume Q 2)‖ := by
      congr 1; exact (TauCeti.Wkp.firstOrder_one W₂).symm
    rw [hlo, TauCeti.W1p.norm_sq_eq_norm_value_sq_add_norm_gradient_sq
      (u : TauCeti.W1p volume Q 2)] at hW_norm
    exact hW_norm
  exact scalar_wkp2_norm_le_two hd_pos.le hd (norm_nonneg _) (norm_nonneg _) (norm_nonneg _)
    (norm_nonneg f) (norm_nonneg W) hgrad_sq_le (poincare_l2_le_width_div_sqrt_two hwidth u)
    hhess hnorm

/-- On any narrow orthogonal box `Q = TauCeti.polyhedronBox a b` of width `d ≤ 1` in `ℝ^N`
(`N ∈ {2, 3}`), the inverse convex Dirichlet Laplacian
`(convexDirichletLaplacianCLE ...).symm : L^2(Q) →L[ℝ] W^{2,2}(Q) ∩ H^1_0(Q)` has operator norm
at most `2`. -/
theorem norm_convexDirichletLaplacianCLE_symm_polyhedronBox_le {N : ℕ} (hN : N = 2 ∨ N = 3)
    {a b : Fin N → ℝ} (hab : ∀ m : Fin N, a m < b m) {d : ℝ}
    (hwidth : HasDomainWidth (TauCeti.polyhedronBox a b : Set (EuclideanSpace ℝ (Fin N))) d)
    (hd : d ≤ 1) :
    ‖((convexDirichletLaplacianCLE hN (TauCeti.nonempty_polyhedronBox hab)
          (TauCeti.isBounded_polyhedronBox a b) (convex_polyhedronBox a b)).symm :
        Lp ℝ 2 (volume.restrict (TauCeti.polyhedronBox a b : Set (EuclideanSpace ℝ (Fin N)))) →L[ℝ]
          TauCeti.PDE.DirichletW2p.ZeroTraceW2p volume (TauCeti.polyhedronBox a b) 2)‖ ≤ 2 := by
  let E₁ := convexDirichletLaplacianCLE hN (TauCeti.nonempty_polyhedronBox hab)
    (TauCeti.isBounded_polyhedronBox a b) (convex_polyhedronBox a b)
  refine ContinuousLinearMap.opNorm_le_bound _ (by norm_num) fun f ↦ ?_
  rw [ContinuousLinearEquiv.coe_coe]
  have h := polyhedronBox_wkp2_norm_le_two hN hab hwidth hd (E₁.symm f)
  have hlap : -wkpLaplacian
      ((E₁.symm f : TauCeti.PDE.DirichletW2p.ZeroTraceW2p volume (TauCeti.polyhedronBox a b) 2) :
        TauCeti.Wkp volume (TauCeti.polyhedronBox a b) 2 2) = f := by
    rw [← convexDirichletLaplacianCLE_apply hN (TauCeti.nonempty_polyhedronBox hab)
      (TauCeti.isBounded_polyhedronBox a b) (convex_polyhedronBox a b) (E₁.symm f)]
    exact E₁.apply_symm_apply f
  rwa [hlap] at h

end DiagonalLaplacianBounds

end Papers.arxiv_2412_01918
