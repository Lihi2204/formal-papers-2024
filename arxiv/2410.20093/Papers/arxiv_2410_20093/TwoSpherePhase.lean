module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Maxim N. Demchenko, "Existence of a
   solution to the scattering problem for the ultrahyperbolic equation", arXiv:2410.20093 (v1),
   https://arxiv.org/abs/2410.20093. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2410_20093.Defs

import PaperLib.MeasureTheory.Integral.SphereSlice
import Mathlib.Analysis.Calculus.ContDiff.Bounds
import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas
import Mathlib.Analysis.Calculus.ParametricIntegral
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.SpecialFunctions.SmoothTransition
import Papers.arxiv_2410_20093.SingleSpherePhase
import TauCeti.MeasureTheory.Constructions.HaarToSphere

/-!
# Product-Sphere Stationary Phase on `S^{d-1} × S^{n-1}`

Four-critical-point stationary-phase expansion on the product of unit spheres `S^{d-1} × S^{n-1}`
(`d ≥ 1`, `n ≥ 1`) with sharp `O((r s) ^ (-(d + n) / 2))` remainder, following Section 3 of Maxim
N. Demchenko, *Existence of a solution to the scattering problem for the ultrahyperbolic
equation*, `arXiv:2410.20093v1`.

## Main declarations

* `Papers.«arxiv-2410.20093».twoSphere_stationaryPhase`: four-critical-point stationary-phase
  expansion on `S^{d-1} × S^{n-1}` (`d ≥ 1`, `n ≥ 1`, `r * s ≥ 1`).

## Source correspondence

Section 3 (`\label{sec-asymp}`, `\label{remainder}`, `\label{sphere-asymp}`) of
`main.tex` (`arXiv:2410.20093v1`): product-sphere stationary phase
established with the sharper smooth-sphere remainder `(r s) ^ (-(d + n) / 2)`, avoiding
logarithmic loss at `ε = 1 / 2`.
-/

public section

open Asymptotics Filter InnerProductSpace MeasureTheory Metric Set Topology
open scoped Nat Real RealInnerProductSpace

local notation3 "∞" => ((⊤ : ℕ∞) : WithTop ℕ∞)
local notation "𝔼[" d "]" => EuclideanSpace ℝ (Fin d)
local notation "𝕊[" d "]" => Metric.sphere (0 : EuclideanSpace ℝ (Fin d)) 1

namespace Papers.arxiv_2410_20093

private lemma continuous_of_sphereHomogExt {d : ℕ} {g : 𝕊[d] → ℂ}
    (hg : ContDiffOn ℝ ∞ (sphereHomogExt g) ({0}ᶜ)) : Continuous g := by
  have hcomp : g = sphereHomogExt g ∘ Subtype.val := funext fun ζ ↦ (sphereHomogExt_coe g ζ).symm
  rw [hcomp]
  exact hg.continuousOn.comp_continuous continuous_subtype_val fun ζ ↦ by
    simp only [mem_compl_iff, mem_singleton_iff]
    exact fun h0 ↦ by have := norm_eq_of_mem_sphere ζ; simp [h0] at this

private lemma iteratedFDeriv_cexp_mul_I_norm :
    let e₁ : ℝ → ℂ := fun t ↦ Complex.exp ((t : ℂ) * Complex.I)
    ContDiff ℝ ∞ e₁ ∧ ∀ (i : ℕ) (t : ℝ), ‖iteratedFDeriv ℝ i e₁ t‖ = 1 := by
  intro e₁
  have he_sm : ContDiff ℝ ∞ e₁ :=
    Complex.contDiff_exp.comp (Complex.ofRealCLM.contDiff.mul contDiff_const)
  have hid : ∀ (i : ℕ) (t : ℝ), iteratedDeriv i e₁ t = Complex.I ^ i * e₁ t := by
    intro i; induction i with
    | zero => intro t; simp
    | succ i ih =>
      intro t; rw [iteratedDeriv_succ, funext ih]
      have hd : HasDerivAt e₁ (Complex.I * e₁ t) t := by
        simpa [e₁, mul_comm Complex.I] using
          (((hasDerivAt_id (t : ℂ)).mul_const Complex.I).comp_ofReal).cexp
      exact (hd.const_mul (Complex.I ^ i)).congr_deriv (by rw [pow_succ]; ring) |>.deriv
  refine ⟨he_sm, fun i t ↦ ?_⟩
  rw [norm_iteratedFDeriv_eq_norm_iteratedDeriv, hid i t, norm_mul, norm_pow, Complex.norm_I,
    one_pow, one_mul]
  exact Complex.norm_exp_ofReal_mul_I t

private lemma spherePhaseMult_smooth_and_bound (n K_n : ℕ) :
    ∃ C_ph : ℝ, 0 ≤ C_ph ∧
      ∀ (ω : 𝕊[n]) (q : ℝ) {h : 𝕊[n] → ℂ}
        (_hh : ContDiffOn ℝ ∞ (sphereHomogExt h) ({0}ᶜ))
        {B : ℝ}
        (_hB : ∀ β : Fin n → ℕ, (∑ j, β j) ≤ K_n → ∀ σ : 𝕊[n], ‖spherePartialDeriv β h σ‖ ≤ B),
        let h_q : 𝕊[n] → ℂ := fun σ ↦
          Complex.exp (((q * ⟪(ω : 𝔼[n]), (σ : 𝔼[n])⟫_ℝ : ℝ) : ℂ) * Complex.I) * h σ
        ContDiffOn ℝ ∞ (sphereHomogExt h_q) ({0}ᶜ) ∧
          ∀ β : Fin n → ℕ, (∑ j, β j) ≤ K_n →
            ∀ σ : 𝕊[n], ‖spherePartialDeriv β h_q σ‖ ≤ C_ph * (1 + |q|) ^ K_n * B := by
  let d_glob : 𝔼[n] → ℝ := fun y ↦
    1 + Real.smoothTransition (4 * ‖y‖ ^ 2 - 1) * (‖y‖ ^ 2 - 1)
  have hd_pos : ∀ y : 𝔼[n], 0 < d_glob y := fun y ↦ by
    by_cases hy : 4 * ‖y‖ ^ 2 - 1 ≤ 0
    · simp [d_glob, Real.smoothTransition.zero_of_nonpos hy]
    · have ht0 := Real.smoothTransition.nonneg (4 * ‖y‖ ^ 2 - 1)
      have ht1 := Real.smoothTransition.le_one (4 * ‖y‖ ^ 2 - 1)
      dsimp only [d_glob]; nlinarith
  have hd_sm : ContDiff ℝ ∞ d_glob :=
    contDiff_const.add ((Real.smoothTransition.contDiff.comp
      ((contDiff_const.mul (contDiff_norm_sq ℝ)).sub contDiff_const)).mul
      ((contDiff_norm_sq ℝ).sub contDiff_const))
  let u_glob : 𝔼[n] → 𝔼[n] := fun y ↦ (d_glob y ^ (-(1 / 2 : ℝ))) • y
  have hu_sm : ContDiff ℝ ∞ u_glob :=
    (contDiff_iff_contDiffAt.mpr fun y ↦
      hd_sm.contDiffAt.rpow_const_of_ne (hd_pos y).ne').smul contDiff_id
  have hu_eq : ∀ y : 𝔼[n], 3 / 4 ≤ ‖y‖ → u_glob y = ‖y‖⁻¹ • y := fun y hy ↦ by
    have h4 : 1 ≤ 4 * ‖y‖ ^ 2 - 1 := by nlinarith
    have hd_eq : d_glob y = ‖y‖ ^ 2 := by
      dsimp only [d_glob]; rw [Real.smoothTransition.one_of_one_le h4]; ring
    have hy_pos : 0 < ‖y‖ := by linarith
    dsimp only [u_glob]
    rw [hd_eq, ← Real.rpow_natCast ‖y‖ 2, ← Real.rpow_mul hy_pos.le,
      show ((2 : ℕ) : ℝ) * -(1 / 2 : ℝ) = -1 by norm_num, Real.rpow_neg_one]
  have hex_U : ∀ i : ℕ, ∃ U : ℝ, 0 ≤ U ∧
      ∀ y ∈ (𝕊[n] : Set 𝔼[n]), ‖iteratedFDeriv ℝ i u_glob y‖ ≤ U := fun i ↦ by
    have hc := (hu_sm.of_le
      (WithTop.coe_le_coe.mpr le_top : (i : WithTop ℕ∞) ≤ ∞)).continuous_iteratedFDeriv le_rfl
    obtain ⟨U, hU⟩ := (isCompact_sphere (0 : 𝔼[n]) 1).exists_bound_of_continuousOn hc.continuousOn
    exact ⟨max U 0, le_max_right _ _, fun y hy ↦ (hU y hy).trans (le_max_left _ _)⟩
  choose U_seq hU_nn hU_bd using hex_U
  let U_base : ℝ := 1 + ∑ i ∈ Finset.range (K_n + 1), U_seq i
  have hU_one : 1 ≤ U_base := le_add_of_nonneg_right (Finset.sum_nonneg fun i _ ↦ hU_nn i)
  have hU_le : ∀ i, 1 ≤ i → i ≤ K_n → ∀ y ∈ (𝕊[n] : Set 𝔼[n]),
      ‖iteratedFDeriv ℝ i u_glob y‖ ≤ U_base ^ i := fun i hi1 hi y hy ↦
    ((hU_bd i y hy).trans ((Finset.single_le_sum (fun k _ ↦ hU_nn k)
      (Finset.mem_range.mpr (Nat.lt_succ_of_le hi))).trans
      (le_add_of_nonneg_left zero_le_one))).trans (le_self_pow₀ hU_one (by omega))
  let C_hom : ℝ := ∑ j ∈ Finset.range (K_n + 1), sphereHomogBoundConst n j 1
  have hC_hom_nn : 0 ≤ C_hom :=
    Finset.sum_nonneg fun j _ ↦ sphereHomogBoundConst_nonneg n j zero_le_one
  let C_e : ℝ := (K_n ! : ℝ) * U_base ^ K_n
  let C_ph : ℝ := (2 : ℝ) ^ K_n * C_e * C_hom
  refine ⟨C_ph, by positivity, fun ω q {h} hh {B} hB ↦ ?_⟩
  intro h_q
  obtain ⟨he1_sm, he1_norm⟩ := iteratedFDeriv_cexp_mul_I_norm
  set e₁ : ℝ → ℂ := fun t ↦ Complex.exp ((t : ℂ) * Complex.I)
  let L_q : 𝔼[n] →L[ℝ] ℝ := q • innerSL ℝ (ω : 𝔼[n])
  have hLq_norm : ‖L_q‖ ≤ 1 + |q| := by
    dsimp only [L_q]
    rw [norm_smul, innerSL_apply_norm, norm_eq_of_mem_sphere ω, mul_one, Real.norm_eq_abs]
    linarith
  let e_glob : 𝔼[n] → ℂ := e₁ ∘ (L_q ∘ u_glob)
  have he_glob_sm : ContDiff ℝ ∞ e_glob := he1_sm.comp (L_q.contDiff.comp hu_sm)
  let e_hom : 𝔼[n] → ℂ := fun y ↦ e₁ (q * ⟪(ω : 𝔼[n]), ‖y‖⁻¹ • y⟫_ℝ)
  have he_hom_sm : ContDiffOn ℝ ∞ e_hom ({0}ᶜ) := by
    have hproj : ContDiffOn ℝ ∞ (fun y : 𝔼[n] ↦ ‖y‖⁻¹ • y) ({0}ᶜ) :=
      isOpen_compl_singleton.contDiffOn_iff.mpr fun y (hy : y ≠ 0) ↦
        ((contDiffAt_norm ℝ hy).inv (norm_ne_zero_iff.mpr hy)).smul contDiffAt_id
    exact he1_sm.comp_contDiffOn (L_q.contDiff.comp_contDiffOn hproj)
  have hext_eq : EqOn (sphereHomogExt h_q) (fun y ↦ e_hom y * sphereHomogExt h y) ({0}ᶜ) := by
    intro y (hy : y ≠ 0)
    dsimp only [e_hom]
    rw [sphereHomogExt_of_ne_zero h_q hy, sphereHomogExt_of_ne_zero h hy]
  have hhq_sm : ContDiffOn ℝ ∞ (sphereHomogExt h_q) ({0}ᶜ) :=
    (he_hom_sm.mul hh).congr fun y hy ↦ hext_eq hy
  refine ⟨hhq_sm, fun β hβ σ ↦ ?_⟩
  have hB0 : 0 ≤ B := (norm_nonneg _).trans (by simpa using hB 0 (by simp) σ)
  have hσ_mem : (σ : 𝔼[n]) ∈ ({0} : Set 𝔼[n])ᶜ := by
    simp only [mem_compl_iff, mem_singleton_iff]
    intro h0; have := norm_eq_of_mem_sphere σ; simp [h0] at this
  rw [spherePartialDeriv_def]
  refine (norm_euclidPartialDeriv_le_iteratedFDeriv isOpen_compl_singleton hhq_sm β hσ_mem).trans ?_
  have hev_ball : sphereHomogExt h_q =ᶠ[𝓝 (σ : 𝔼[n])] fun y ↦ e_glob y * sphereHomogExt h y := by
    have hmem : ball (σ : 𝔼[n]) (1 / 4) ∈ 𝓝 (σ : 𝔼[n]) := ball_mem_nhds _ (by norm_num)
    filter_upwards [hmem] with y hy
    have hy_norm : 3 / 4 ≤ ‖y‖ := by
      have h1 : ‖y - (σ : 𝔼[n])‖ < 1 / 4 := mem_ball_iff_norm.mp hy
      have h2 := norm_sub_norm_le (σ : 𝔼[n]) y
      rw [norm_sub_rev, norm_eq_of_mem_sphere σ] at h2; linarith
    have hy_ne : y ≠ 0 := norm_ne_zero_iff.mp (by linarith)
    rw [hext_eq hy_ne]; dsimp only [e_hom, e_glob, Function.comp_apply, L_q]
    rw [hu_eq y hy_norm]
    simp only [smul_apply, innerSL_apply_apply, smul_eq_mul]
  let m := ∑ j, β j
  rw [(hev_ball.iteratedFDeriv ℝ m).eq_of_nhds]
  have hm_wt : (m : WithTop ℕ∞) ≤ ∞ := WithTop.coe_le_coe.mpr le_top
  have hm_mul : ‖iteratedFDeriv ℝ m (fun y ↦ e_glob y * sphereHomogExt h y) (σ : 𝔼[n])‖ ≤
      ∑ i ∈ Finset.range (m + 1), (m.choose i : ℝ) *
        ‖iteratedFDeriv ℝ i e_glob (σ : 𝔼[n])‖ *
        ‖iteratedFDeriv ℝ (m - i) (sphereHomogExt h) (σ : 𝔼[n])‖ := by
    simp_rw [← iteratedFDerivWithin_of_isOpen _ isOpen_compl_singleton hσ_mem]
    exact norm_iteratedFDerivWithin_mul_le (N := ∞) he_glob_sm.contDiffOn hh
      isOpen_compl_singleton.uniqueDiffOn hσ_mem hm_wt
  refine hm_mul.trans ?_
  have he_bd : ∀ i ≤ m, ‖iteratedFDeriv ℝ i e_glob (σ : 𝔼[n])‖ ≤ C_e * (1 + |q|) ^ K_n := by
    intro i hi
    have hi_le : i ≤ K_n := hi.trans hβ
    have h1q : 1 ≤ 1 + |q| := le_add_of_nonneg_right (abs_nonneg q)
    have hcomp := norm_iteratedFDeriv_comp_le he1_sm (L_q.contDiff.comp hu_sm)
      (WithTop.coe_le_coe.mpr le_top : (i : WithTop ℕ∞) ≤ ∞) (σ : 𝔼[n])
      (C := 1) (D := (1 + |q|) * U_base)
      (fun k _ ↦ (he1_norm k _).le)
      (fun k hk1 hk ↦ by
        refine (L_q.norm_iteratedFDeriv_comp_left
          (hu_sm.contDiffAt.of_le
            (WithTop.coe_le_coe.mpr le_top : (k : WithTop ℕ∞) ≤ ∞)) le_rfl).trans ?_
        calc ‖L_q‖ * ‖iteratedFDeriv ℝ k u_glob (σ : 𝔼[n])‖
            ≤ (1 + |q|) * U_base ^ k :=
              mul_le_mul hLq_norm (hU_le k hk1 (hk.trans hi_le) σ σ.2)
                (norm_nonneg _) (by positivity)
          _ ≤ (1 + |q|) ^ k * U_base ^ k :=
              mul_le_mul_of_nonneg_right (le_self_pow₀ h1q (by omega)) (by positivity)
          _ = ((1 + |q|) * U_base) ^ k := (mul_pow _ _ _).symm)
    rw [mul_one, mul_pow] at hcomp
    calc ‖iteratedFDeriv ℝ i e_glob (σ : 𝔼[n])‖
        ≤ ((i ! : ℝ) * U_base ^ i) * (1 + |q|) ^ i := by linarith [hcomp]
      _ ≤ C_e * (1 + |q|) ^ K_n := mul_le_mul
          (mul_le_mul (by exact_mod_cast Nat.factorial_le hi_le)
            (pow_le_pow_right₀ hU_one hi_le) (by positivity) (by positivity))
          (pow_le_pow_right₀ h1q hi_le) (by positivity) (by positivity)
  have hh_bd : ∀ k ≤ m, ‖iteratedFDeriv ℝ k (sphereHomogExt h) (σ : 𝔼[n])‖ ≤ C_hom * B :=
    fun k hk ↦ (norm_iteratedFDeriv_sphereHomogExt_le hh hB one_pos
      (norm_eq_of_mem_sphere σ).symm.le (hk.trans hβ)).trans
      (mul_le_mul_of_nonneg_right
        (Finset.single_le_sum (fun j _ ↦ sphereHomogBoundConst_nonneg n j zero_le_one)
          (Finset.mem_range.mpr (Nat.lt_succ_of_le (hk.trans hβ)))) hB0)
  let K_rhs : ℝ := (C_e * (1 + |q|) ^ K_n) * (C_hom * B)
  refine (Finset.sum_le_sum (g := fun i ↦ (m.choose i : ℝ) * K_rhs) fun i hi ↦ ?_).trans ?_
  · have hi_le : i ≤ m := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)
    dsimp only [K_rhs]; rw [← mul_assoc]
    exact mul_le_mul (mul_le_mul_of_nonneg_left (he_bd i hi_le) (Nat.cast_nonneg _))
      (hh_bd (m - i) (Nat.sub_le m i)) (norm_nonneg _) (by positivity)
  · rw [← Finset.sum_mul, show (∑ i ∈ Finset.range (m + 1), (m.choose i : ℝ)) = (2 : ℝ) ^ m by
        exact_mod_cast Nat.sum_range_choose m]
    exact (mul_le_mul_of_nonneg_right (pow_le_pow_right₀ one_le_two hβ)
      (by dsimp only [K_rhs]; positivity)).trans_eq (by dsimp only [C_ph, K_rhs]; ring)

private lemma innerIntegral_smooth_and_partialDeriv {d n : ℕ}
    {F : 𝔼[d] × 𝔼[n] → ℂ} (hF : ContDiffOn ℝ ∞ F (({0}ᶜ) ×ˢ ({0}ᶜ)))
    {w : 𝔼[d] → ℂ} (hw : ContDiff ℝ ∞ w) :
    ContDiffOn ℝ ∞
        (fun y : 𝔼[n] ↦ ∫ ζ : 𝕊[d], w ζ * F (ζ, y) ∂(volume : Measure 𝔼[d]).toSphere) ({0}ᶜ) ∧
      ∀ (γ : Fin n → ℕ) (y : 𝔼[n]), y ≠ 0 →
        euclidPartialDeriv γ
            (fun z : 𝔼[n] ↦ ∫ ζ : 𝕊[d], w ζ * F (ζ, z) ∂(volume : Measure 𝔼[d]).toSphere) y =
          ∫ ζ : 𝕊[d], w ζ * prodEuclidPartialDeriv (0, γ) F (ζ, y)
            ∂(volume : Measure 𝔼[d]).toSphere := by
  let μ_d : Measure 𝔼[d] := ((volume : Measure 𝔼[d]).toSphere).map (Subtype.val : 𝕊[d] → 𝔼[d])
  have hemb : MeasurableEmbedding (Subtype.val : 𝕊[d] → 𝔼[d]) :=
    isClosed_sphere.isClosedEmbedding_subtypeVal.measurableEmbedding
  have hrest : μ_d.restrict (sphere (0 : 𝔼[d]) 1) = μ_d :=
    Measure.restrict_eq_self_of_ae_mem
      (ae_iff.mpr (by
        change ((volume : Measure 𝔼[d]).toSphere).map Subtype.val (sphere (0 : 𝔼[d]) 1)ᶜ = 0
        rw [Measure.map_apply hemb.measurable isClosed_sphere.measurableSet.compl]; simp))
  have hint_eq : ∀ {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] (h : 𝔼[d] → E),
      (∫ z in sphere (0 : 𝔼[d]) 1, h z ∂μ_d) =
        ∫ ζ : 𝕊[d], h ζ ∂(volume : Measure 𝔼[d]).toSphere := fun h ↦ by
    rw [hrest, hemb.integral_map]
  have hμ_fin : μ_d (sphere (0 : 𝔼[d]) 1) ≠ ⊤ := by
    rw [Measure.map_apply hemb.measurable isClosed_sphere.measurableSet]; exact measure_ne_top _ _
  have hsub_prod : (({0} : Set 𝔼[n])ᶜ) ×ˢ sphere (0 : 𝔼[d]) 1 ⊆
      (({0} : Set 𝔼[n])ᶜ) ×ˢ (({0} : Set 𝔼[d])ᶜ) :=
    prod_mono_right fun z hz ↦ by
      simp only [mem_compl_iff, mem_singleton_iff]
      intro h0; rw [mem_sphere_zero_iff_norm, h0, norm_zero] at hz; exact zero_ne_one hz
  have hsm_for : ∀ {G : 𝔼[d] × 𝔼[n] → ℂ}, ContDiffOn ℝ ∞ G (({0}ᶜ) ×ˢ ({0}ᶜ)) →
      ContDiffOn ℝ ∞
        (fun y : 𝔼[n] ↦ ∫ ζ : 𝕊[d], w ζ * G (ζ, y) ∂(volume : Measure 𝔼[d]).toSphere)
        ({0}ᶜ) := fun {G} hG ↦ by
    have hunc : ContDiffOn ℝ (⊤ : ℕ∞)
        (Function.uncurry fun (y : 𝔼[n]) (z : 𝔼[d]) ↦ w z * G (z, y))
        ((({0} : Set 𝔼[n])ᶜ) ×ˢ sphere (0 : 𝔼[d]) 1) := by
      refine ((hw.comp contDiff_snd).contDiffOn.mul
        (hG.comp (contDiff_snd.prodMk contDiff_fst).contDiffOn
          fun p hp ↦ ⟨(mem_prod.mp hp).2, (mem_prod.mp hp).1⟩)).mono hsub_prod
    have hparam := ContDiffOn.parametric_integral (μ := μ_d) isOpen_compl_singleton
      (isCompact_sphere (0 : 𝔼[d]) 1) Subset.rfl hunc hμ_fin
    exact hparam.congr fun y _ ↦ (hint_eq fun z ↦ w z * G (z, y)).symm
  have hstep : ∀ {G : 𝔼[d] × 𝔼[n] → ℂ}, ContDiffOn ℝ ∞ G (({0}ᶜ) ×ˢ ({0}ᶜ)) →
      ∀ (j : Fin n) (y : 𝔼[n]), y ≠ 0 →
        lineDeriv ℝ (fun z : 𝔼[n] ↦ ∫ ζ : 𝕊[d], w ζ * G (ζ, z)
          ∂(volume : Measure 𝔼[d]).toSphere) y (EuclideanSpace.single j 1) =
          ∫ ζ : 𝕊[d], w ζ * lineDeriv ℝ G (ζ, y) (0, EuclideanSpace.single j 1)
            ∂(volume : Measure 𝔼[d]).toSphere := by
    intro G hG j y hy
    let f_G : 𝔼[n] → 𝔼[d] → ℂ := fun z x ↦ w x * G (x, z)
    have hunc1 : ContDiffOn ℝ 1 f_G.uncurry
        ((({0} : Set 𝔼[n])ᶜ) ×ˢ sphere (0 : 𝔼[d]) 1) :=
      (((hw.comp contDiff_snd).contDiffOn.mul
        (hG.comp (contDiff_snd.prodMk contDiff_fst).contDiffOn
          fun p hp ↦ ⟨(mem_prod.mp hp).2, (mem_prod.mp hp).1⟩)).mono hsub_prod).of_le
        (WithTop.coe_le_coe.mpr le_top)
    have hfderiv := hasFDerivAt_integral_of_contDiffOn (μ := μ_d)
      (isOpen_compl_singleton.mem_nhds hy) (isCompact_sphere (0 : 𝔼[d]) 1) hμ_fin Subset.rfl hunc1
    have hfderiv' : HasFDerivAt
        (fun x ↦ ∫ ζ : 𝕊[d], f_G x ζ ∂(volume : Measure 𝔼[d]).toSphere)
        (∫ ζ : 𝕊[d], fderiv ℝ (fun x ↦ f_G x ζ) y ∂(volume : Measure 𝔼[d]).toSphere) y := by
      convert hfderiv using 1
      · funext x; exact (hint_eq fun a ↦ f_G x a).symm
      · exact (hint_eq fun a ↦ fderiv ℝ (fun x ↦ f_G x a) y).symm
    rw [hfderiv'.hasLineDerivAt (EuclideanSpace.single j 1) |>.lineDeriv]
    have hf_int : Integrable (fun ζ : 𝕊[d] ↦ fderiv ℝ (fun z ↦ f_G z ζ) y)
        (volume : Measure 𝔼[d]).toSphere := by
      have hc : Continuous (fun ζ : 𝕊[d] ↦ fderiv ℝ (fun z ↦ f_G z ζ) y) := by
        have hcd := (hunc1.fderiv_left isOpen_compl_singleton (n := 0)).continuousOn
        exact hcd.comp_continuous (continuous_const.prodMk continuous_subtype_val)
          fun ζ ↦ ⟨hy, ζ.2⟩
      exact hc.integrable_toSphere
    rw [ContinuousLinearMap.integral_apply hf_int]
    refine integral_congr_ae (.of_forall fun ζ ↦ ?_)
    have hζ_ne : (ζ : 𝔼[d]) ≠ 0 := fun h0 ↦ by
      have := norm_eq_of_mem_sphere ζ; simp [h0] at this
    have hG_diff : DifferentiableAt ℝ G ((ζ : 𝔼[d]), y) :=
      (hG.differentiableOn (by simp)).differentiableAt
        ((isOpen_compl_singleton.prod isOpen_compl_singleton).mem_nhds ⟨hζ_ne, hy⟩)
    have hinr : HasFDerivAt (fun z : 𝔼[n] ↦ ((ζ : 𝔼[d]), z))
        (ContinuousLinearMap.inr ℝ 𝔼[d] 𝔼[n]) y :=
      (hasFDerivAt_const (ζ : 𝔼[d]) y).prodMk (hasFDerivAt_id y)
    have hmul : HasFDerivAt (fun z : 𝔼[n] ↦ w ζ * G (ζ, z))
        ((w ζ) • (fderiv ℝ G ((ζ : 𝔼[d]), y)).comp (ContinuousLinearMap.inr ℝ 𝔼[d] 𝔼[n])) y :=
      (hG_diff.hasFDerivAt.comp y hinr).const_smul (w ζ)
    dsimp only [f_G]
    rw [hmul.fderiv, smul_apply, ContinuousLinearMap.comp_apply,
      ContinuousLinearMap.inr_apply, smul_eq_mul, hG_diff.lineDeriv_eq_fderiv]
  -- Iterate `hstep` over any list of coordinates `l : List (Fin n)`
  have hfold : ∀ (l : List (Fin n)) {G : 𝔼[d] × 𝔼[n] → ℂ},
      ContDiffOn ℝ ∞ G (({0}ᶜ) ×ˢ ({0}ᶜ)) →
      ∀ (m_idx : Fin n → ℕ) (y : 𝔼[n]), y ≠ 0 →
        (l.foldr (fun j H ↦ (fun K z ↦ lineDeriv ℝ K z (EuclideanSpace.single j 1))^[m_idx j] H)
          (fun z : 𝔼[n] ↦ ∫ ζ : 𝕊[d], w ζ * G (ζ, z)
            ∂(volume : Measure 𝔼[d]).toSphere)) y =
          ∫ ζ : 𝕊[d], w ζ *
            (l.foldr (fun j H ↦ (fun K xy ↦ lineDeriv ℝ K xy
              (0, EuclideanSpace.single j 1))^[m_idx j] H) G) (ζ, y)
            ∂(volume : Measure 𝔼[d]).toSphere ∧
        ContDiffOn ℝ ∞
          (l.foldr (fun j H ↦ (fun K xy ↦ lineDeriv ℝ K xy
            (0, EuclideanSpace.single j 1))^[m_idx j] H) G)
          (({0}ᶜ) ×ˢ ({0}ᶜ)) := by
    intro l; induction l with
    | nil => intro G hG _ y _; exact ⟨rfl, hG⟩
    | cons j js ih =>
      intro G hG m_idx y hy
      -- Prove the iterate step for `m_idx j` by induction on `k := m_idx j`
      let G₀ := js.foldr
        (fun j' H ↦ (fun K xy ↦ lineDeriv ℝ K xy (0, EuclideanSpace.single j' 1))^[m_idx j'] H) G
      have hG₀ : ContDiffOn ℝ ∞ G₀ (({0}ᶜ) ×ˢ ({0}ᶜ)) := (ih hG m_idx y hy).2
      have hiter : ∀ (k : ℕ) (z : 𝔼[n]), z ≠ 0 →
          ((fun K z' ↦ lineDeriv ℝ K z' (EuclideanSpace.single j 1))^[k]
            (js.foldr (fun j' H ↦ (fun K z' ↦ lineDeriv ℝ K z'
              (EuclideanSpace.single j' 1))^[m_idx j'] H)
              (fun z' : 𝔼[n] ↦ ∫ ζ : 𝕊[d], w ζ * G (ζ, z')
                ∂(volume : Measure 𝔼[d]).toSphere))) z =
            ∫ ζ : 𝕊[d], w ζ *
              ((fun K xy ↦ lineDeriv ℝ K xy (0, EuclideanSpace.single j 1))^[k] G₀) (ζ, z)
              ∂(volume : Measure 𝔼[d]).toSphere ∧
          ContDiffOn ℝ ∞
            ((fun K xy ↦ lineDeriv ℝ K xy (0, EuclideanSpace.single j 1))^[k] G₀)
            (({0}ᶜ) ×ˢ ({0}ᶜ)) := by
        intro k; induction k with
        | zero => intro z hz; exact ⟨(ih hG m_idx z hz).1, hG₀⟩
        | succ k ihk =>
          intro z hz
          obtain ⟨_, hGk⟩ := ihk z hz
          have heq_on : EqOn
              ((fun K z' ↦ lineDeriv ℝ K z' (EuclideanSpace.single j 1))^[k]
                (js.foldr (fun j' H ↦ (fun K z' ↦ lineDeriv ℝ K z'
                  (EuclideanSpace.single j' 1))^[m_idx j'] H)
                  (fun z' : 𝔼[n] ↦ ∫ ζ : 𝕊[d], w ζ * G (ζ, z')
                    ∂(volume : Measure 𝔼[d]).toSphere)))
              (fun z' : 𝔼[n] ↦ ∫ ζ : 𝕊[d], w ζ *
                ((fun K xy ↦ lineDeriv ℝ K xy (0, EuclideanSpace.single j 1))^[k] G₀) (ζ, z')
                ∂(volume : Measure 𝔼[d]).toSphere)
              ({0}ᶜ) := fun z' hz' ↦ (ihk z' hz').1
          have hev := Filter.eventuallyEq_of_mem (isOpen_compl_singleton.mem_nhds hz) heq_on
          have hGk_next : ContDiffOn ℝ ∞
              (fun xy ↦ lineDeriv ℝ
                ((fun K xy' ↦ lineDeriv ℝ K xy' (0, EuclideanSpace.single j 1))^[k] G₀)
                xy (0, EuclideanSpace.single j 1))
              (({0}ᶜ) ×ˢ ({0}ᶜ)) := by
            let U := (({0} : Set 𝔼[d])ᶜ) ×ˢ (({0} : Set 𝔼[n])ᶜ)
            have hU : IsOpen U := isOpen_compl_singleton.prod isOpen_compl_singleton
            exact ((hGk.fderiv_of_isOpen hU le_rfl).clm_apply contDiffOn_const).congr
              fun xy hxy ↦ ((hGk.differentiableOn (by simp)).differentiableAt
                (hU.mem_nhds hxy)).lineDeriv_eq_fderiv
          rw [Function.iterate_succ_apply', Function.iterate_succ_apply', hev.lineDeriv_eq,
            hstep hGk j z hz]
          exact ⟨rfl, hGk_next⟩
      simpa only [List.foldr_cons, G₀] using hiter (m_idx j) y hy
  refine ⟨hsm_for hF, fun γ y hy ↦ ?_⟩
  rw [euclidPartialDeriv_def, (hfold (List.finRange n) hF γ y hy).1]
  refine integral_congr_ae (.of_forall fun ζ ↦ ?_)
  rw [prodEuclidPartialDeriv_def]
  simp only [Pi.zero_apply]
  have hf0 : ∀ (l : List (Fin d)) (X : 𝔼[d] × 𝔼[n] → ℂ),
      l.foldr (fun i G ↦ (fun H xy ↦ lineDeriv ℝ H xy (EuclideanSpace.single i 1, 0))^[0] G) X =
        X := fun l X ↦ by induction l with | nil => rfl | cons _ _ ih => exact ih
  rw [hf0]

/-- Stationary-phase asymptotic expansion on `S^{d-1} × S^{n-1}` (`d ≥ 1`, `n ≥ 1`) at the four
critical points `(±θ, ±ω)`, achieving sharp `O((r s) ^ (-(d + n) / 2))` remainder for all `r > 0`,
`s > 0` with `1 ≤ r * s`. -/
theorem twoSphere_stationaryPhase (d n : ℕ) (hd : 1 ≤ d) (hn : 1 ≤ n) :
    ∃ (M_ord : ℕ) (C : ℝ), 0 ≤ C ∧
      ∀ (θ : 𝕊[d]) (ω : 𝕊[n]) (p : ℝ) {g : 𝕊[d] → 𝕊[n] → ℂ},
        ContDiffOn ℝ ∞ (twoSphereHomogExt g) (({0}ᶜ) ×ˢ ({0}ᶜ)) →
          ∀ {B : ℝ},
            (∀ α : (Fin d → ℕ) × (Fin n → ℕ), multiIndexOrder α ≤ M_ord →
              ∀ (ζ : 𝕊[d]) (σ : 𝕊[n]), ‖twoSpherePartialDeriv α g ζ σ‖ ≤ B) →
            ∀ {r s : ℝ}, 0 < r → 0 < s → 1 ≤ r * s →
              ‖(∫ ζ : 𝕊[d],
                  (∫ σ : 𝕊[n],
                    Complex.exp (Complex.I * (r : ℂ) * (s : ℂ) *
                      (((⟪(θ : 𝔼[d]), (ζ : 𝔼[d])⟫_ℝ - ⟪(ω : 𝔼[n]), (σ : 𝔼[n])⟫_ℝ : ℝ) : ℂ))) *
                    Complex.exp (-Complex.I * (r : ℂ) * (p : ℂ) *
                      (⟪(ω : 𝔼[n]), (σ : 𝔼[n])⟫_ℝ : ℂ)) * g ζ σ
                    ∂(volume : Measure 𝔼[n]).toSphere)
                  ∂(volume : Measure 𝔼[d]).toSphere) -
                (((2 * Real.pi / (r * s)) ^ (((d + n : ℝ) / 2) - 1) : ℝ) : ℂ) *
                  (Complex.exp (Complex.I * ((Real.pi * ((n : ℝ) - (d : ℝ)) / 4 : ℝ) : ℂ)) *
                      Complex.exp (-Complex.I * (r : ℂ) * (p : ℂ)) * g θ ω +
                    Complex.exp (Complex.I * ((Real.pi * ((d : ℝ) - (n : ℝ)) / 4 : ℝ) : ℂ)) *
                      Complex.exp (Complex.I * (r : ℂ) * (p : ℂ)) * g (-θ) (-ω) +
                    Complex.exp (-Complex.I * (2 * (r : ℂ) * (s : ℂ))) *
                      Complex.exp (Complex.I * ((Real.pi * ((d : ℝ) + (n : ℝ) - 2) / 4 : ℝ) : ℂ)) *
                      Complex.exp (-Complex.I * (r : ℂ) * (p : ℂ)) * g (-θ) ω +
                    Complex.exp (Complex.I * (2 * (r : ℂ) * (s : ℂ))) *
                      Complex.exp (-Complex.I * ((Real.pi * ((d : ℝ) + (n : ℝ) - 2) / 4 : ℝ) : ℂ)) *
                      Complex.exp (Complex.I * (r : ℂ) * (p : ℂ)) * g θ (-ω))‖ ≤
                C * ((1 + |p|) * (1 + r)) ^ M_ord * B * (r * s) ^ (-((d + n : ℝ) / 2)) := by
  obtain ⟨K_d, C_d, hCd_nn, h_sp_d⟩ := singleSphere_stationaryPhase d hd
  obtain ⟨K_n, C_n, hCn_nn, h_sp_n⟩ := singleSphere_stationaryPhase n hn
  obtain ⟨C_ph, hCph_nn, h_ph⟩ := spherePhaseMult_smooth_and_bound n K_n
  let M_ord : ℕ := K_d + K_n
  let c_d_fac : ℝ := (2 * Real.pi) ^ (((d : ℝ) - 1) / 2)
  let c_n_fac : ℝ := (2 * Real.pi) ^ (((n : ℝ) - 1) / 2)
  let C_tot : ℝ := 2 * c_d_fac * C_n * C_ph + (2 * c_n_fac + C_n * C_ph) * C_d
  refine ⟨M_ord, C_tot, by positivity,
    fun θ ω p {g} hg {B} hB {r s} hr hs hrs ↦ ?_⟩
  let lam : ℝ := r * s
  have hlam_pos : 0 < lam := mul_pos hr hs
  have hB0 : 0 ≤ B :=
    (norm_nonneg _).trans (by simpa using hB (0, 0) (by simp [multiIndexOrder_def]) θ ω)
  have hq_le : (1 + |-r * p|) ^ K_n ≤ ((1 + |p|) * (1 + r)) ^ M_ord := by
    have h1 : 1 + |-r * p| ≤ (1 + |p|) * (1 + r) := by
      rw [neg_mul, abs_neg, abs_mul, abs_of_pos hr]; nlinarith [abs_nonneg p]
    exact (pow_le_pow_left₀ (by positivity) h1 K_n).trans
      (pow_le_pow_right₀ (by nlinarith [abs_nonneg p]) (Nat.le_add_left K_n K_d))
  -- Helper: slice derivatives of `F` in `x` vs `y`
  let F : 𝔼[d] × 𝔼[n] → ℂ := twoSphereHomogExt g
  have hf0_d : ∀ (l : List (Fin d)) (X : 𝔼[d] × 𝔼[n] → ℂ),
      l.foldr (fun i G ↦ (fun H xy ↦ lineDeriv ℝ H xy (EuclideanSpace.single i 1, 0))^[0] G) X =
        X := fun l X ↦ by induction l with | nil => rfl | cons _ _ ih => exact ih
  have hf0_n : ∀ (l : List (Fin n)) (X : 𝔼[d] × 𝔼[n] → ℂ),
      l.foldr (fun j G ↦ (fun H xy ↦ lineDeriv ℝ H xy (0, EuclideanSpace.single j 1))^[0] G) X =
        X := fun l X ↦ by induction l with | nil => rfl | cons _ _ ih => exact ih
  -- Helper for `x ↦ G (x, y₀)` partial derivatives vs `prodEuclidPartialDeriv (α, 0)`
  have hslice_x : ∀ {G : 𝔼[d] × 𝔼[n] → ℂ}, ContDiffOn ℝ ∞ G (({0}ᶜ) ×ˢ ({0}ᶜ)) →
      ∀ (y₀ : 𝔼[n]), y₀ ≠ 0 → ∀ (α : Fin d → ℕ) (x : 𝔼[d]), x ≠ 0 →
        euclidPartialDeriv α (fun z : 𝔼[d] ↦ G (z, y₀)) x =
          prodEuclidPartialDeriv (α, 0) G (x, y₀) := by
    intro G hG y₀ hy₀ α x hx
    have hfold : ∀ (l : List (Fin d)) {H₀ : 𝔼[d] × 𝔼[n] → ℂ},
        ContDiffOn ℝ ∞ H₀ (({0}ᶜ) ×ˢ ({0}ᶜ)) → ∀ (z : 𝔼[d]), z ≠ 0 →
          (l.foldr (fun i H ↦ (fun K w ↦ lineDeriv ℝ K w (EuclideanSpace.single i 1))^[α i] H)
            (fun w : 𝔼[d] ↦ H₀ (w, y₀))) z =
            (l.foldr (fun i H ↦ (fun K xy ↦ lineDeriv ℝ K xy
              (EuclideanSpace.single i 1, 0))^[α i] H) H₀) (z, y₀) ∧
          ContDiffOn ℝ ∞
            (l.foldr (fun i H ↦ (fun K xy ↦ lineDeriv ℝ K xy
              (EuclideanSpace.single i 1, 0))^[α i] H) H₀) (({0}ᶜ) ×ˢ ({0}ᶜ)) := by
      intro l; induction l with
      | nil => intro H₀ hH₀ z _; exact ⟨rfl, hH₀⟩
      | cons i is ih =>
        intro H₀ hH₀ z hz
        let H₁ := is.foldr
          (fun i' H ↦ (fun K xy ↦ lineDeriv ℝ K xy (EuclideanSpace.single i' 1, 0))^[α i'] H) H₀
        have hH₁ : ContDiffOn ℝ ∞ H₁ (({0}ᶜ) ×ˢ ({0}ᶜ)) := (ih hH₀ z hz).2
        have hiter : ∀ (k : ℕ) (w : 𝔼[d]), w ≠ 0 →
            ((fun K w' ↦ lineDeriv ℝ K w' (EuclideanSpace.single i 1))^[k]
              (is.foldr (fun i' H ↦ (fun K w' ↦ lineDeriv ℝ K w'
                (EuclideanSpace.single i' 1))^[α i'] H) (fun w' : 𝔼[d] ↦ H₀ (w', y₀)))) w =
              ((fun K xy ↦ lineDeriv ℝ K xy (EuclideanSpace.single i 1, 0))^[k] H₁) (w, y₀) ∧
            ContDiffOn ℝ ∞ ((fun K xy ↦ lineDeriv ℝ K xy (EuclideanSpace.single i 1, 0))^[k] H₁)
              (({0}ᶜ) ×ˢ ({0}ᶜ)) := by
          intro k; induction k with
          | zero => intro w hw; exact ⟨(ih hH₀ w hw).1, hH₁⟩
          | succ k ihk =>
            intro w hw; obtain ⟨_, hHk⟩ := ihk w hw
            have heq : EqOn
                ((fun K w' ↦ lineDeriv ℝ K w' (EuclideanSpace.single i 1))^[k]
                  (is.foldr (fun i' H ↦ (fun K w' ↦ lineDeriv ℝ K w'
                    (EuclideanSpace.single i' 1))^[α i'] H) (fun w' : 𝔼[d] ↦ H₀ (w', y₀))))
                (fun w' : 𝔼[d] ↦
                  ((fun K xy ↦ lineDeriv ℝ K xy (EuclideanSpace.single i 1, 0))^[k] H₁) (w', y₀))
                ({0}ᶜ) := fun w' hw' ↦ (ihk w' hw').1
            have hev := Filter.eventuallyEq_of_mem (isOpen_compl_singleton.mem_nhds hw) heq
            let U := (({0} : Set 𝔼[d])ᶜ) ×ˢ (({0} : Set 𝔼[n])ᶜ)
            have hU : IsOpen U := isOpen_compl_singleton.prod isOpen_compl_singleton
            have hHk_next : ContDiffOn ℝ ∞
                (fun xy ↦ lineDeriv ℝ
                  ((fun K xy' ↦ lineDeriv ℝ K xy' (EuclideanSpace.single i 1, 0))^[k] H₁)
                  xy (EuclideanSpace.single i 1, 0)) U :=
              ((hHk.fderiv_of_isOpen hU le_rfl).clm_apply contDiffOn_const).congr
                fun xy hxy ↦ ((hHk.differentiableOn (by simp)).differentiableAt
                  (hU.mem_nhds hxy)).lineDeriv_eq_fderiv
            have hdiff_at := (hHk.differentiableOn (by simp)).differentiableAt
              (hU.mem_nhds (show (w, y₀) ∈ U from ⟨hw, hy₀⟩))
            have hinl : HasFDerivAt (fun w' : 𝔼[d] ↦ (w', y₀))
                (ContinuousLinearMap.inl ℝ 𝔼[d] 𝔼[n]) w :=
              (hasFDerivAt_id w).prodMk (hasFDerivAt_const y₀ w)
            rw [Function.iterate_succ_apply', Function.iterate_succ_apply', hev.lineDeriv_eq,
              show (fun w' : 𝔼[d] ↦
                  ((fun K xy ↦ lineDeriv ℝ K xy (EuclideanSpace.single i 1, 0))^[k] H₁) (w', y₀)) =
                ((fun K xy ↦ lineDeriv ℝ K xy (EuclideanSpace.single i 1, 0))^[k] H₁) ∘
                  fun w' : 𝔼[d] ↦ (w', y₀) from rfl,
              (hdiff_at.hasFDerivAt.comp w hinl).hasLineDerivAt
                (EuclideanSpace.single i 1) |>.lineDeriv,
              ContinuousLinearMap.comp_apply, ContinuousLinearMap.inl_apply,
              hdiff_at.lineDeriv_eq_fderiv]
            exact ⟨rfl, hHk_next⟩
        simpa only [List.foldr_cons, H₁] using hiter (α i) z hz
    rw [euclidPartialDeriv_def, prodEuclidPartialDeriv_def]
    simp only [Pi.zero_apply]; rw [hf0_n]
    exact (hfold (List.finRange d) hG x hx).1
  -- Symmetrically for `y ↦ G (x₀, y)` partial derivatives vs `prodEuclidPartialDeriv (0, β)`
  have hslice_y : ∀ (x₀ : 𝔼[d]), x₀ ≠ 0 → ∀ (β : Fin n → ℕ) (y : 𝔼[n]), y ≠ 0 →
      euclidPartialDeriv β (fun z : 𝔼[n] ↦ F (x₀, z)) y =
        prodEuclidPartialDeriv (0, β) F (x₀, y) := by
    intro x₀ hx₀ β y hy
    have hfold : ∀ (l : List (Fin n)) (z : 𝔼[n]), z ≠ 0 →
        (l.foldr (fun j H ↦ (fun K w ↦ lineDeriv ℝ K w (EuclideanSpace.single j 1))^[β j] H)
          (fun w : 𝔼[n] ↦ F (x₀, w))) z =
          (l.foldr (fun j H ↦ (fun K xy ↦ lineDeriv ℝ K xy
            (0, EuclideanSpace.single j 1))^[β j] H) F) (x₀, z) ∧
        ContDiffOn ℝ ∞
          (l.foldr (fun j H ↦ (fun K xy ↦ lineDeriv ℝ K xy
            (0, EuclideanSpace.single j 1))^[β j] H) F) (({0}ᶜ) ×ˢ ({0}ᶜ)) := by
      intro l; induction l with
      | nil => intro z _; exact ⟨rfl, hg⟩
      | cons j js ih =>
        intro z hz
        let H₁ := js.foldr
          (fun j' H ↦ (fun K xy ↦ lineDeriv ℝ K xy (0, EuclideanSpace.single j' 1))^[β j'] H) F
        have hH₁ : ContDiffOn ℝ ∞ H₁ (({0}ᶜ) ×ˢ ({0}ᶜ)) := (ih z hz).2
        have hiter : ∀ (k : ℕ) (w : 𝔼[n]), w ≠ 0 →
            ((fun K w' ↦ lineDeriv ℝ K w' (EuclideanSpace.single j 1))^[k]
              (js.foldr (fun j' H ↦ (fun K w' ↦ lineDeriv ℝ K w'
                (EuclideanSpace.single j' 1))^[β j'] H) (fun w' : 𝔼[n] ↦ F (x₀, w')))) w =
              ((fun K xy ↦ lineDeriv ℝ K xy (0, EuclideanSpace.single j 1))^[k] H₁) (x₀, w) ∧
            ContDiffOn ℝ ∞ ((fun K xy ↦ lineDeriv ℝ K xy (0, EuclideanSpace.single j 1))^[k] H₁)
              (({0}ᶜ) ×ˢ ({0}ᶜ)) := by
          intro k; induction k with
          | zero => intro w hw; exact ⟨(ih w hw).1, hH₁⟩
          | succ k ihk =>
            intro w hw; obtain ⟨_, hHk⟩ := ihk w hw
            have heq : EqOn
                ((fun K w' ↦ lineDeriv ℝ K w' (EuclideanSpace.single j 1))^[k]
                  (js.foldr (fun j' H ↦ (fun K w' ↦ lineDeriv ℝ K w'
                    (EuclideanSpace.single j' 1))^[β j'] H) (fun w' : 𝔼[n] ↦ F (x₀, w'))))
                (fun w' : 𝔼[n] ↦
                  ((fun K xy ↦ lineDeriv ℝ K xy (0, EuclideanSpace.single j 1))^[k] H₁) (x₀, w'))
                ({0}ᶜ) := fun w' hw' ↦ (ihk w' hw').1
            have hev := Filter.eventuallyEq_of_mem (isOpen_compl_singleton.mem_nhds hw) heq
            let U := (({0} : Set 𝔼[d])ᶜ) ×ˢ (({0} : Set 𝔼[n])ᶜ)
            have hU : IsOpen U := isOpen_compl_singleton.prod isOpen_compl_singleton
            have hHk_next : ContDiffOn ℝ ∞
                (fun xy ↦ lineDeriv ℝ
                  ((fun K xy' ↦ lineDeriv ℝ K xy' (0, EuclideanSpace.single j 1))^[k] H₁)
                  xy (0, EuclideanSpace.single j 1)) U :=
              ((hHk.fderiv_of_isOpen hU le_rfl).clm_apply contDiffOn_const).congr
                fun xy hxy ↦ ((hHk.differentiableOn (by simp)).differentiableAt
                  (hU.mem_nhds hxy)).lineDeriv_eq_fderiv
            have hdiff_at := (hHk.differentiableOn (by simp)).differentiableAt
              (hU.mem_nhds (show (x₀, w) ∈ U from ⟨hx₀, hw⟩))
            have hinr : HasFDerivAt (fun w' : 𝔼[n] ↦ (x₀, w'))
                (ContinuousLinearMap.inr ℝ 𝔼[d] 𝔼[n]) w :=
              (hasFDerivAt_const x₀ w).prodMk (hasFDerivAt_id w)
            rw [Function.iterate_succ_apply', Function.iterate_succ_apply', hev.lineDeriv_eq,
              show (fun w' : 𝔼[n] ↦
                  ((fun K xy ↦ lineDeriv ℝ K xy (0, EuclideanSpace.single j 1))^[k] H₁) (x₀, w')) =
                ((fun K xy ↦ lineDeriv ℝ K xy (0, EuclideanSpace.single j 1))^[k] H₁) ∘
                  Prod.mk x₀ from rfl,
              (hdiff_at.hasFDerivAt.comp w hinr).hasLineDerivAt
                (EuclideanSpace.single j 1) |>.lineDeriv,
              ContinuousLinearMap.comp_apply, ContinuousLinearMap.inr_apply,
              hdiff_at.lineDeriv_eq_fderiv]
            exact ⟨rfl, hHk_next⟩
        simpa only [List.foldr_cons, H₁] using hiter (β j) z hz
    rw [euclidPartialDeriv_def, prodEuclidPartialDeriv_def]
    simp only [Pi.zero_apply]; rw [hf0_d]
    exact (hfold (List.finRange n) y hy).1
  -- Step 1: Fubini swap on `𝕊[d] × 𝕊[n]`
  let w_d : 𝔼[d] → ℂ := fun x ↦
    Complex.exp (Complex.I * (lam : ℂ) * (⟪(θ : 𝔼[d]), x⟫_ℝ : ℂ))
  have hwd_sm : ContDiff ℝ ∞ w_d :=
    Complex.contDiff_exp.comp (contDiff_const.mul
      (Complex.ofRealCLM.contDiff.comp (innerSL ℝ (θ : 𝔼[d])).contDiff))
  have hg_joint_cont : Continuous (fun p_s : 𝕊[d] × 𝕊[n] ↦ g p_s.1 p_s.2) := by
    refine (hg.continuousOn.comp_continuous
      (continuous_subtype_val.prodMap continuous_subtype_val) fun p_s ↦ ⟨?_, ?_⟩).congr
      fun p_s ↦ twoSphereHomogExt_coe g p_s.1 p_s.2
    · simp only [mem_compl_iff, mem_singleton_iff]
      intro h0; change (p_s.1 : 𝔼[d]) = 0 at h0
      have := norm_eq_of_mem_sphere p_s.1; rw [h0, norm_zero] at this; exact zero_ne_one this
    · simp only [mem_compl_iff, mem_singleton_iff]
      intro h0; change (p_s.2 : 𝔼[n]) = 0 at h0
      have := norm_eq_of_mem_sphere p_s.2; rw [h0, norm_zero] at this; exact zero_ne_one this
  let K_2sph : 𝕊[d] × 𝕊[n] → ℂ := fun p_s ↦
    Complex.exp (Complex.I * (r : ℂ) * (s : ℂ) *
      (((⟪(θ : 𝔼[d]), (p_s.1 : 𝔼[d])⟫_ℝ - ⟪(ω : 𝔼[n]), (p_s.2 : 𝔼[n])⟫_ℝ : ℝ) : ℂ))) *
    Complex.exp (-Complex.I * (r : ℂ) * (p : ℂ) *
      (⟪(ω : 𝔼[n]), (p_s.2 : 𝔼[n])⟫_ℝ : ℂ)) * g p_s.1 p_s.2
  have hK2_cont : Continuous K_2sph := by dsimp only [K_2sph]; fun_prop
  have hK2_int : Integrable K_2sph
      ((volume : Measure 𝔼[d]).toSphere.prod (volume : Measure 𝔼[n]).toSphere) := by
    obtain ⟨M2', hM2'⟩ := isCompact_univ.exists_bound_of_continuousOn hK2_cont.continuousOn
    exact (integrable_const M2').mono' hK2_cont.aestronglyMeasurable
      (.of_forall fun p_s ↦ hM2' p_s (mem_univ _))
  -- Define `J_d`, `L_d`, `R_d` on `𝕊[n]`
  let c_d : ℂ := (((2 * Real.pi / lam) ^ (((d : ℝ) - 1) / 2) : ℝ) : ℂ)
  let c_n : ℂ := (((2 * Real.pi / lam) ^ (((n : ℝ) - 1) / 2) : ℝ) : ℂ)
  let e_d_p : ℂ := Complex.exp (Complex.I * ((lam - Real.pi * ((d : ℝ) - 1) / 4 : ℝ) : ℂ))
  let e_d_m : ℂ := Complex.exp (-Complex.I * ((lam - Real.pi * ((d : ℝ) - 1) / 4 : ℝ) : ℂ))
  let e_n_p : ℂ := Complex.exp (Complex.I * ((lam - Real.pi * ((n : ℝ) - 1) / 4 : ℝ) : ℂ))
  let e_n_m : ℂ := Complex.exp (-Complex.I * ((lam - Real.pi * ((n : ℝ) - 1) / 4 : ℝ) : ℂ))
  let J_d : 𝕊[n] → ℂ := fun σ ↦
    ∫ ζ : 𝕊[d], w_d ζ * g ζ σ ∂(volume : Measure 𝔼[d]).toSphere
  let L_d : 𝕊[n] → ℂ := fun σ ↦ c_d * (e_d_p * g θ σ + e_d_m * g (-θ) σ)
  let R_d : 𝕊[n] → ℂ := fun σ ↦ J_d σ - L_d σ
  have hswap_2sph :
      (∫ ζ : 𝕊[d], (∫ σ : 𝕊[n], K_2sph (ζ, σ) ∂(volume : Measure 𝔼[n]).toSphere)
          ∂(volume : Measure 𝔼[d]).toSphere) =
        ∫ σ : 𝕊[n],
          Complex.exp (Complex.I * (lam : ℂ) * (⟪((-ω : 𝕊[n]) : 𝔼[n]), (σ : 𝔼[n])⟫_ℝ : ℂ)) *
            (Complex.exp (((-r * p * ⟪(ω : 𝔼[n]), (σ : 𝔼[n])⟫_ℝ : ℝ) : ℂ) * Complex.I) * J_d σ)
          ∂(volume : Measure 𝔼[n]).toSphere := by
    rw [← integral_prod K_2sph hK2_int, integral_prod_symm K_2sph hK2_int]
    refine integral_congr_ae (.of_forall fun σ ↦ ?_)
    dsimp only [J_d, w_d]
    rw [← integral_const_mul, ← integral_const_mul]
    refine integral_congr_ae (.of_forall fun ζ ↦ ?_)
    dsimp only [K_2sph, lam]
    have h1 : Complex.exp (Complex.I * (r : ℂ) * (s : ℂ) *
          (((⟪(θ : 𝔼[d]), (ζ : 𝔼[d])⟫_ℝ - ⟪(ω : 𝔼[n]), (σ : 𝔼[n])⟫_ℝ : ℝ) : ℂ))) =
        Complex.exp (Complex.I * ((r * s : ℝ) : ℂ) *
          (⟪((-ω : 𝕊[n]) : 𝔼[n]), (σ : 𝔼[n])⟫_ℝ : ℂ)) *
          Complex.exp (Complex.I * ((r * s : ℝ) : ℂ) * (⟪(θ : 𝔼[d]), (ζ : 𝔼[d])⟫_ℝ : ℂ)) := by
      change _ = Complex.exp (Complex.I * ((r * s : ℝ) : ℂ) *
          (⟪-(ω : 𝔼[n]), (σ : 𝔼[n])⟫_ℝ : ℂ)) * _
      rw [inner_neg_left, ← Complex.exp_add]; congr 1; push_cast; ring
    have h2 : Complex.exp (-Complex.I * (r : ℂ) * (p : ℂ) * (⟪(ω : 𝔼[n]), (σ : 𝔼[n])⟫_ℝ : ℂ)) =
        Complex.exp (((-r * p * ⟪(ω : 𝔼[n]), (σ : 𝔼[n])⟫_ℝ : ℝ) : ℂ) * Complex.I) := by
      congr 1; push_cast; ring
    rw [h1, h2]; ring
  -- Step 2: Smoothness & partial-derivative bounds of `g (θ₀, ·)` on `𝕊[n]`
  have hg_slice : ∀ θ₀ : 𝕊[d],
      ContDiffOn ℝ ∞ (sphereHomogExt (fun σ : 𝕊[n] ↦ g θ₀ σ)) ({0}ᶜ) ∧
      ∀ β : Fin n → ℕ, (∑ j, β j) ≤ K_n →
        ∀ σ : 𝕊[n], ‖spherePartialDeriv β (fun σ' : 𝕊[n] ↦ g θ₀ σ') σ‖ ≤ B := fun θ₀ ↦ by
    have hθ0_ne : (θ₀ : 𝔼[d]) ≠ 0 := fun h0 ↦ by
      have := norm_eq_of_mem_sphere θ₀; simp [h0] at this
    have hext_eq : EqOn (sphereHomogExt (fun σ : 𝕊[n] ↦ g θ₀ σ))
        (fun y : 𝔼[n] ↦ F (θ₀, y)) ({0}ᶜ) := fun y (hy : y ≠ 0) ↦ by
      rw [sphereHomogExt_of_ne_zero _ hy]
      dsimp only [F]
      have hsm := twoSphereHomogExt_smul g one_pos (inv_pos.mpr (norm_pos_iff.mpr hy))
        (θ₀ : 𝔼[d]) y
      rw [one_smul] at hsm
      exact (twoSphereHomogExt_coe g θ₀ ⟨‖y‖⁻¹ • y, _⟩).symm.trans hsm
    have hsm : ContDiffOn ℝ ∞ (sphereHomogExt (fun σ : 𝕊[n] ↦ g θ₀ σ)) ({0}ᶜ) :=
      (hg.comp ((contDiff_const.prodMk contDiff_id).contDiffOn)
        fun y hy ↦ ⟨hθ0_ne, hy⟩).congr fun y hy ↦ hext_eq hy
    refine ⟨hsm, fun β hβ σ ↦ ?_⟩
    have hσ_ne : (σ : 𝔼[n]) ≠ 0 := fun h0 ↦ by
      have := norm_eq_of_mem_sphere σ; simp [h0] at this
    have hev := Filter.eventuallyEq_of_mem (isOpen_compl_singleton.mem_nhds hσ_ne) hext_eq
    have heq_p : euclidPartialDeriv β (sphereHomogExt (fun σ' : 𝕊[n] ↦ g θ₀ σ')) σ =
        euclidPartialDeriv β (fun y : 𝔼[n] ↦ F (θ₀, y)) σ := by
      rw [euclidPartialDeriv_def, euclidPartialDeriv_def]
      -- Local equality on `{0}ᶜ` preserves iterated `lineDeriv`!
      have hloc : ∀ (l : List (Fin n)) (z : 𝔼[n]), z ≠ 0 →
          (l.foldr (fun j H ↦ (fun K w ↦ lineDeriv ℝ K w (EuclideanSpace.single j 1))^[β j] H)
            (sphereHomogExt (fun σ' : 𝕊[n] ↦ g θ₀ σ'))) z =
          (l.foldr (fun j H ↦ (fun K w ↦ lineDeriv ℝ K w (EuclideanSpace.single j 1))^[β j] H)
            (fun y : 𝔼[n] ↦ F (θ₀, y))) z := by
        intro l; induction l with
        | nil => intro z hz; exact hext_eq hz
        | cons j js ih =>
          intro z hz
          have hit : ∀ (k : ℕ) (w : 𝔼[n]), w ≠ 0 →
              ((fun K w' ↦ lineDeriv ℝ K w' (EuclideanSpace.single j 1))^[k]
                (js.foldr (fun j' H ↦ (fun K w' ↦ lineDeriv ℝ K w'
                  (EuclideanSpace.single j' 1))^[β j'] H)
                  (sphereHomogExt (fun σ' : 𝕊[n] ↦ g θ₀ σ')))) w =
              ((fun K w' ↦ lineDeriv ℝ K w' (EuclideanSpace.single j 1))^[k]
                (js.foldr (fun j' H ↦ (fun K w' ↦ lineDeriv ℝ K w'
                  (EuclideanSpace.single j' 1))^[β j'] H)
                  (fun y : 𝔼[n] ↦ F (θ₀, y)))) w := by
            intro k; induction k with
            | zero => exact ih
            | succ k ihk =>
              intro w hw
              rw [Function.iterate_succ_apply', Function.iterate_succ_apply']
              exact (Filter.eventuallyEq_of_mem
                (isOpen_compl_singleton.mem_nhds hw) fun w' hw' ↦ ihk w' hw').lineDeriv_eq
          simpa only [List.foldr_cons] using hit (β j) z hz
      exact hloc (List.finRange n) σ hσ_ne
    rw [spherePartialDeriv_def, heq_p, hslice_y θ₀ hθ0_ne β σ hσ_ne, ← twoSpherePartialDeriv_def]
    exact hB (0, β) (by simp [multiIndexOrder_def]; omega) θ₀ σ
  -- Step 3: Smoothness & partial-derivative bounds of `R_d` on `𝕊[n]`!
  obtain ⟨hJ_ext_sm, hJ_ext_pd⟩ := innerIntegral_smooth_and_partialDeriv hg hwd_sm
  have hRd_props :
      ContDiffOn ℝ ∞ (sphereHomogExt R_d) ({0}ᶜ) ∧
      ∀ γ : Fin n → ℕ, (∑ j, γ j) ≤ K_n →
        ∀ σ : 𝕊[n], ‖spherePartialDeriv γ R_d σ‖ ≤ C_d * B * lam ^ (-(((d : ℝ) + 1) / 2)) := by
    let R_ext : 𝔼[n] → ℂ := fun y ↦
      (∫ ζ : 𝕊[d], w_d ζ * F (ζ, y) ∂(volume : Measure 𝔼[d]).toSphere) -
        c_d * (e_d_p * sphereHomogExt (fun σ : 𝕊[n] ↦ g θ σ) y +
          e_d_m * sphereHomogExt (fun σ : 𝕊[n] ↦ g (-θ) σ) y)
    have hR_ext_sm : ContDiffOn ℝ ∞ R_ext ({0}ᶜ) :=
      hJ_ext_sm.sub (contDiffOn_const.mul
        ((contDiffOn_const.mul (hg_slice θ).1).add (contDiffOn_const.mul (hg_slice (-θ)).1)))
    have hR_eq : EqOn (sphereHomogExt R_d) R_ext ({0}ᶜ) := fun y (hy : y ≠ 0) ↦ by
      rw [sphereHomogExt_of_ne_zero R_d hy]
      dsimp only [R_d, J_d, L_d, R_ext]
      refine congr_arg₂ (· - ·) ?_ ?_
      · refine integral_congr_ae (.of_forall fun ζ ↦ ?_)
        dsimp only; congr 1
        have hsm := twoSphereHomogExt_smul g one_pos (inv_pos.mpr (norm_pos_iff.mpr hy))
          (ζ : 𝔼[d]) y
        rw [one_smul] at hsm
        exact (twoSphereHomogExt_coe g ζ ⟨‖y‖⁻¹ • y, _⟩).symm.trans hsm
      · rw [sphereHomogExt_of_ne_zero _ hy, sphereHomogExt_of_ne_zero _ hy]
    refine ⟨hR_ext_sm.congr fun y hy ↦ hR_eq hy, fun γ hγ σ ↦ ?_⟩
    have hσ_ne : (σ : 𝔼[n]) ≠ 0 := fun h0 ↦ by
      have := norm_eq_of_mem_sphere σ; simp [h0] at this
    -- Evaluate `euclidPartialDeriv γ R_ext σ` using `g_γ := twoSpherePartialDeriv (0, γ) g`
    let g_γ : 𝕊[d] → ℂ := fun ζ ↦ prodEuclidPartialDeriv (0, γ) F (ζ, σ)
    have hgγ_ext_eq : EqOn (sphereHomogExt g_γ)
        (fun x : 𝔼[d] ↦ prodEuclidPartialDeriv (0, γ) F (x, σ)) ({0}ᶜ) := by
      intro x (hx : x ≠ 0)
      rw [sphereHomogExt_of_ne_zero g_γ hx]; dsimp only [g_γ]
      have ht_pos : 0 < ‖x‖⁻¹ := inv_pos.mpr (norm_pos_iff.mpr hx)
      have hhom_x : ∀ xy : 𝔼[d] × 𝔼[n], F (‖x‖⁻¹ • xy.1, xy.2) = F xy := fun xy ↦ by
        simpa using twoSphereHomogExt_smul g ht_pos one_pos xy.1 xy.2
      have hpd_hom : ∀ (l : List (Fin n)) (xy : 𝔼[d] × 𝔼[n]),
          (l.foldr (fun j H ↦ (fun K pq ↦ lineDeriv ℝ K pq
            (0, EuclideanSpace.single j 1))^[γ j] H) F) (‖x‖⁻¹ • xy.1, xy.2) =
          (l.foldr (fun j H ↦ (fun K pq ↦ lineDeriv ℝ K pq
            (0, EuclideanSpace.single j 1))^[γ j] H) F) xy := by
        intro l; induction l with
        | nil => exact hhom_x
        | cons j js ih =>
          have hit : ∀ (k : ℕ) (xy : 𝔼[d] × 𝔼[n]),
              ((fun K pq ↦ lineDeriv ℝ K pq (0, EuclideanSpace.single j 1))^[k]
                (js.foldr (fun j' H ↦ (fun K pq ↦ lineDeriv ℝ K pq
                  (0, EuclideanSpace.single j' 1))^[γ j'] H) F)) (‖x‖⁻¹ • xy.1, xy.2) =
              ((fun K pq ↦ lineDeriv ℝ K pq (0, EuclideanSpace.single j 1))^[k]
                (js.foldr (fun j' H ↦ (fun K pq ↦ lineDeriv ℝ K pq
                  (0, EuclideanSpace.single j' 1))^[γ j'] H) F)) xy := by
            intro k; induction k with
            | zero => exact ih
            | succ k ihk =>
              intro xy
              have h1 := Function.iterate_succ_apply'
                (fun K pq ↦ lineDeriv ℝ K pq (0, EuclideanSpace.single j 1)) k
                (js.foldr (fun j' H ↦ (fun K pq ↦ lineDeriv ℝ K pq
                  (0, EuclideanSpace.single j' 1))^[γ j'] H) F)
              rw [h1]
              dsimp only [lineDeriv]
              congr 1; funext t
              have hxy1 : (‖x‖⁻¹ • xy.1, xy.2) + t • ((0 : 𝔼[d]), EuclideanSpace.single j 1) =
                  (‖x‖⁻¹ • xy.1, xy.2 + t • EuclideanSpace.single j 1) := by
                ext1 <;> simp [Prod.smul_mk, smul_zero]
              have hxy2 : xy + t • ((0 : 𝔼[d]), EuclideanSpace.single j 1) =
                  (xy.1, xy.2 + t • EuclideanSpace.single j 1) := by
                ext1 <;> simp [Prod.smul_mk, smul_zero]
              rw [hxy1, hxy2]
              exact ihk (xy.1, xy.2 + t • EuclideanSpace.single j 1)
          simpa only [List.foldr_cons] using hit (γ j)
      rw [prodEuclidPartialDeriv_def]; simp only [Pi.zero_apply]; rw [hf0_d]
      exact hpd_hom (List.finRange n) (x, σ)
    have hFγ_sm : ContDiffOn ℝ ∞ (prodEuclidPartialDeriv (0, γ) F) (({0}ᶜ) ×ˢ ({0}ᶜ)) :=
      ContDiffOn.prodEuclidPartialDeriv (isOpen_compl_singleton.prod isOpen_compl_singleton)
        hg (0, γ)
    have hgγ_sm : ContDiffOn ℝ ∞ (sphereHomogExt g_γ) ({0}ᶜ) :=
      (hFγ_sm.comp ((contDiff_id.prodMk contDiff_const).contDiffOn)
        fun x hx ↦ ⟨hx, hσ_ne⟩).congr fun x hx ↦ hgγ_ext_eq hx
    have hgγ_bd : ∀ α : Fin d → ℕ, (∑ i, α i) ≤ K_d →
        ∀ ζ : 𝕊[d], ‖spherePartialDeriv α g_γ ζ‖ ≤ B := fun α hα ζ ↦ by
      have hζ_ne : (ζ : 𝔼[d]) ≠ 0 := fun h0 ↦ by
        have := norm_eq_of_mem_sphere ζ; simp [h0] at this
      have heq_loc : euclidPartialDeriv α (sphereHomogExt g_γ) ζ =
          euclidPartialDeriv α (fun x : 𝔼[d] ↦ prodEuclidPartialDeriv (0, γ) F (x, σ)) ζ := by
        rw [euclidPartialDeriv_def, euclidPartialDeriv_def]
        have hloc : ∀ (l : List (Fin d)) (z : 𝔼[d]), z ≠ 0 →
            (l.foldr (fun i H ↦ (fun K w ↦ lineDeriv ℝ K w (EuclideanSpace.single i 1))^[α i] H)
              (sphereHomogExt g_γ)) z =
            (l.foldr (fun i H ↦ (fun K w ↦ lineDeriv ℝ K w (EuclideanSpace.single i 1))^[α i] H)
              (fun x : 𝔼[d] ↦ prodEuclidPartialDeriv (0, γ) F (x, σ))) z := by
          intro l; induction l with
          | nil => intro z hz; exact hgγ_ext_eq hz
          | cons i is ih =>
            intro z hz
            have hit : ∀ (k : ℕ) (w : 𝔼[d]), w ≠ 0 →
                ((fun K w' ↦ lineDeriv ℝ K w' (EuclideanSpace.single i 1))^[k]
                  (is.foldr (fun i' H ↦ (fun K w' ↦ lineDeriv ℝ K w'
                    (EuclideanSpace.single i' 1))^[α i'] H) (sphereHomogExt g_γ))) w =
                ((fun K w' ↦ lineDeriv ℝ K w' (EuclideanSpace.single i 1))^[k]
                  (is.foldr (fun i' H ↦ (fun K w' ↦ lineDeriv ℝ K w'
                    (EuclideanSpace.single i' 1))^[α i'] H)
                    (fun x : 𝔼[d] ↦ prodEuclidPartialDeriv (0, γ) F (x, σ)))) w := by
              intro k; induction k with
              | zero => exact ih
              | succ k ihk =>
                intro w hw; rw [Function.iterate_succ_apply', Function.iterate_succ_apply']
                exact (Filter.eventuallyEq_of_mem
                  (isOpen_compl_singleton.mem_nhds hw) fun w' hw' ↦ ihk w' hw').lineDeriv_eq
            simpa only [List.foldr_cons] using hit (α i) z hz
        exact hloc (List.finRange d) ζ hζ_ne
      have hcomp_pd : prodEuclidPartialDeriv (α, 0) (prodEuclidPartialDeriv (0, γ) F) =
          prodEuclidPartialDeriv (α, γ) F := by
        rw [prodEuclidPartialDeriv_def, prodEuclidPartialDeriv_def, prodEuclidPartialDeriv_def]
        simp only [Pi.zero_apply]; rw [hf0_n, hf0_d]
      rw [spherePartialDeriv_def, heq_loc, hslice_x hFγ_sm σ hσ_ne α ζ hζ_ne, hcomp_pd,
        ← twoSpherePartialDeriv_def]
      exact hB (α, γ) (by rw [multiIndexOrder_mk]; omega) ζ σ
    -- Relate `spherePartialDeriv γ R_d σ` to the single-sphere remainder of `g_γ`!
    have hlin_pd : ∀ {f₁ f₂ : 𝔼[n] → ℂ},
        ContDiffOn ℝ ∞ f₁ ({0}ᶜ) → ContDiffOn ℝ ∞ f₂ ({0}ᶜ) →
        ∀ (c₁ c₂ : ℂ) (y : 𝔼[n]), y ≠ 0 →
          euclidPartialDeriv γ (fun z ↦ c₁ * f₁ z + c₂ * f₂ z) y =
            c₁ * euclidPartialDeriv γ f₁ y + c₂ * euclidPartialDeriv γ f₂ y := by
      intro f₁ f₂ hf₁ hf₂ c₁ c₂ y hy
      have hfl : ∀ (l : List (Fin n)) {a₁ a₂ : 𝔼[n] → ℂ},
          ContDiffOn ℝ ∞ a₁ ({0}ᶜ) → ContDiffOn ℝ ∞ a₂ ({0}ᶜ) → ∀ (z : 𝔼[n]), z ≠ 0 →
          (l.foldr (fun j H ↦ (fun K w ↦ lineDeriv ℝ K w (EuclideanSpace.single j 1))^[γ j] H)
            (fun w ↦ c₁ * a₁ w + c₂ * a₂ w)) z =
            c₁ * (l.foldr (fun j H ↦ (fun K w ↦ lineDeriv ℝ K w
              (EuclideanSpace.single j 1))^[γ j] H) a₁) z +
            c₂ * (l.foldr (fun j H ↦ (fun K w ↦ lineDeriv ℝ K w
              (EuclideanSpace.single j 1))^[γ j] H) a₂) z ∧
          ContDiffOn ℝ ∞ (l.foldr (fun j H ↦ (fun K w ↦ lineDeriv ℝ K w
            (EuclideanSpace.single j 1))^[γ j] H) a₁) ({0}ᶜ) ∧
          ContDiffOn ℝ ∞ (l.foldr (fun j H ↦ (fun K w ↦ lineDeriv ℝ K w
            (EuclideanSpace.single j 1))^[γ j] H) a₂) ({0}ᶜ) := by
        intro l; induction l with
        | nil => intro a₁ a₂ ha₁ ha₂ z _; exact ⟨rfl, ha₁, ha₂⟩
        | cons j js ih =>
          intro a₁ a₂ ha₁ ha₂ z hz
          obtain ⟨_, hb₁, hb₂⟩ := ih ha₁ ha₂ z hz
          let B₁ := js.foldr (fun j' H ↦ (fun K w ↦ lineDeriv ℝ K w
            (EuclideanSpace.single j' 1))^[γ j'] H) a₁
          let B₂ := js.foldr (fun j' H ↦ (fun K w ↦ lineDeriv ℝ K w
            (EuclideanSpace.single j' 1))^[γ j'] H) a₂
          have hit : ∀ (k : ℕ) (w : 𝔼[n]), w ≠ 0 →
              ((fun K w' ↦ lineDeriv ℝ K w' (EuclideanSpace.single j 1))^[k]
                (js.foldr (fun j' H ↦ (fun K w' ↦ lineDeriv ℝ K w'
                  (EuclideanSpace.single j' 1))^[γ j'] H) (fun w' ↦ c₁ * a₁ w' + c₂ * a₂ w'))) w =
                c₁ * ((fun K w' ↦ lineDeriv ℝ K w' (EuclideanSpace.single j 1))^[k] B₁) w +
                c₂ * ((fun K w' ↦ lineDeriv ℝ K w' (EuclideanSpace.single j 1))^[k] B₂) w ∧
              ContDiffOn ℝ ∞ ((fun K w' ↦ lineDeriv ℝ K w' (EuclideanSpace.single j 1))^[k] B₁)
                ({0}ᶜ) ∧
              ContDiffOn ℝ ∞ ((fun K w' ↦ lineDeriv ℝ K w' (EuclideanSpace.single j 1))^[k] B₂)
                ({0}ᶜ) := by
            intro k; induction k with
            | zero => intro w hw; exact ⟨(ih ha₁ ha₂ w hw).1, hb₁, hb₂⟩
            | succ k ihk =>
              intro w hw; obtain ⟨_, hc1, hc2⟩ := ihk w hw
              have hev := Filter.eventuallyEq_of_mem (isOpen_compl_singleton.mem_nhds hw)
                fun w' hw' ↦ (ihk w' hw').1
              have hd1 := (hc1.differentiableOn (by simp)).differentiableAt
                (isOpen_compl_singleton.mem_nhds hw)
              have hd2 := (hc2.differentiableOn (by simp)).differentiableAt
                (isOpen_compl_singleton.mem_nhds hw)
              have hc1' : ContDiffOn ℝ ∞ (fun x' ↦ lineDeriv ℝ
                  ((fun K w' ↦ lineDeriv ℝ K w' (EuclideanSpace.single j 1))^[k] B₁)
                  x' (EuclideanSpace.single j 1)) ({0}ᶜ) :=
                ((hc1.fderiv_of_isOpen isOpen_compl_singleton le_rfl).clm_apply
                  contDiffOn_const).congr fun x' hx' ↦ ((hc1.differentiableOn
                  (by simp)).differentiableAt
                  (isOpen_compl_singleton.mem_nhds hx')).lineDeriv_eq_fderiv
              have hc2' : ContDiffOn ℝ ∞ (fun x' ↦ lineDeriv ℝ
                  ((fun K w' ↦ lineDeriv ℝ K w' (EuclideanSpace.single j 1))^[k] B₂)
                  x' (EuclideanSpace.single j 1)) ({0}ᶜ) :=
                ((hc2.fderiv_of_isOpen isOpen_compl_singleton le_rfl).clm_apply
                  contDiffOn_const).congr fun x' hx' ↦ ((hc2.differentiableOn
                  (by simp)).differentiableAt
                  (isOpen_compl_singleton.mem_nhds hx')).lineDeriv_eq_fderiv
              have hld_lin : lineDeriv ℝ
                  (fun w' ↦ c₁ * ((fun K z' ↦ lineDeriv ℝ K z' (EuclideanSpace.single j 1))^[k]
                      B₁) w' +
                    c₂ * ((fun K z' ↦ lineDeriv ℝ K z' (EuclideanSpace.single j 1))^[k] B₂) w')
                  w (EuclideanSpace.single j 1) =
                  c₁ * lineDeriv ℝ
                    ((fun K z' ↦ lineDeriv ℝ K z' (EuclideanSpace.single j 1))^[k] B₁) w
                    (EuclideanSpace.single j 1) +
                  c₂ * lineDeriv ℝ
                    ((fun K z' ↦ lineDeriv ℝ K z' (EuclideanSpace.single j 1))^[k] B₂) w
                    (EuclideanSpace.single j 1) := by
                have h1 := ((hd1.hasFDerivAt.hasLineDerivAt (EuclideanSpace.single j 1)).const_mul
                  c₁).add ((hd2.hasFDerivAt.hasLineDerivAt (EuclideanSpace.single j 1)).const_mul
                  c₂)
                rw [hd1.lineDeriv_eq_fderiv, hd2.lineDeriv_eq_fderiv]
                exact h1.deriv
              rw [Function.iterate_succ_apply', Function.iterate_succ_apply',
                Function.iterate_succ_apply', hev.lineDeriv_eq, hld_lin]
              exact ⟨rfl, hc1', hc2'⟩
          simpa only [List.foldr_cons, B₁, B₂] using hit (γ j) z hz
      rw [euclidPartialDeriv_def, euclidPartialDeriv_def, euclidPartialDeriv_def]
      exact (hfl (List.finRange n) hf₁ hf₂ y hy).1
    have hRd_pd_eq : spherePartialDeriv γ R_d σ =
        (∫ ζ : 𝕊[d], w_d ζ * g_γ ζ ∂(volume : Measure 𝔼[d]).toSphere) -
          c_d * (e_d_p * g_γ θ + e_d_m * g_γ (-θ)) := by
      have heq_r : euclidPartialDeriv γ (sphereHomogExt R_d) σ = euclidPartialDeriv γ R_ext σ := by
        rw [euclidPartialDeriv_def, euclidPartialDeriv_def]
        have hloc : ∀ (l : List (Fin n)) (z : 𝔼[n]), z ≠ 0 →
            (l.foldr (fun j H ↦ (fun K w ↦ lineDeriv ℝ K w (EuclideanSpace.single j 1))^[γ j] H)
              (sphereHomogExt R_d)) z =
            (l.foldr (fun j H ↦ (fun K w ↦ lineDeriv ℝ K w (EuclideanSpace.single j 1))^[γ j] H)
              R_ext) z := by
          intro l; induction l with
          | nil => intro z hz; exact hR_eq hz
          | cons j js ih =>
            intro z hz
            have hit : ∀ (k : ℕ) (w : 𝔼[n]), w ≠ 0 →
                ((fun K w' ↦ lineDeriv ℝ K w' (EuclideanSpace.single j 1))^[k]
                  (js.foldr (fun j' H ↦ (fun K w' ↦ lineDeriv ℝ K w'
                    (EuclideanSpace.single j' 1))^[γ j'] H) (sphereHomogExt R_d))) w =
                ((fun K w' ↦ lineDeriv ℝ K w' (EuclideanSpace.single j 1))^[k]
                  (js.foldr (fun j' H ↦ (fun K w' ↦ lineDeriv ℝ K w'
                    (EuclideanSpace.single j' 1))^[γ j'] H) R_ext)) w := by
              intro k; induction k with
              | zero => exact ih
              | succ k ihk =>
                intro w hw; rw [Function.iterate_succ_apply', Function.iterate_succ_apply']
                exact (Filter.eventuallyEq_of_mem
                  (isOpen_compl_singleton.mem_nhds hw) fun w' hw' ↦ ihk w' hw').lineDeriv_eq
            simpa only [List.foldr_cons] using hit (γ j) z hz
        exact hloc (List.finRange n) σ hσ_ne
      have hθ_ne : (θ : 𝔼[d]) ≠ 0 := fun h0 ↦ by have := norm_eq_of_mem_sphere θ; simp [h0] at this
      have hmθ_ne : ((-θ : 𝕊[d]) : 𝔼[d]) ≠ 0 := fun h0 ↦ by
        have := norm_eq_of_mem_sphere (-θ); simp [h0] at this
      have hp_θ : spherePartialDeriv γ (fun σ' : 𝕊[n] ↦ g θ σ') σ = g_γ θ := by
        have hloc_θ : euclidPartialDeriv γ (sphereHomogExt (fun σ' : 𝕊[n] ↦ g θ σ')) σ =
            euclidPartialDeriv γ (fun y : 𝔼[n] ↦ F (θ, y)) σ := by
          have hext_θ : EqOn (sphereHomogExt (fun σ' : 𝕊[n] ↦ g θ σ'))
              (fun y : 𝔼[n] ↦ F (θ, y)) ({0}ᶜ) := fun y (hy : y ≠ 0) ↦ by
            rw [sphereHomogExt_of_ne_zero _ hy]; dsimp only [F]
            have hsm := twoSphereHomogExt_smul g one_pos (inv_pos.mpr (norm_pos_iff.mpr hy))
              (θ : 𝔼[d]) y
            rw [one_smul] at hsm; exact (twoSphereHomogExt_coe g θ ⟨‖y‖⁻¹ • y, _⟩).symm.trans hsm
          rw [euclidPartialDeriv_def, euclidPartialDeriv_def]
          have hloc : ∀ (l : List (Fin n)) (z : 𝔼[n]), z ≠ 0 →
              (l.foldr (fun j H ↦ (fun K w ↦ lineDeriv ℝ K w (EuclideanSpace.single j 1))^[γ j] H)
                (sphereHomogExt (fun σ' : 𝕊[n] ↦ g θ σ'))) z =
              (l.foldr (fun j H ↦ (fun K w ↦ lineDeriv ℝ K w (EuclideanSpace.single j 1))^[γ j] H)
                (fun y : 𝔼[n] ↦ F (θ, y))) z := by
            intro l; induction l with
            | nil => intro z hz; exact hext_θ hz
            | cons j js ih =>
              intro z hz
              have hit : ∀ (k : ℕ) (w : 𝔼[n]), w ≠ 0 →
                  ((fun K w' ↦ lineDeriv ℝ K w' (EuclideanSpace.single j 1))^[k]
                    (js.foldr (fun j' H ↦ (fun K w' ↦ lineDeriv ℝ K w'
                      (EuclideanSpace.single j' 1))^[γ j'] H)
                      (sphereHomogExt (fun σ' : 𝕊[n] ↦ g θ σ')))) w =
                  ((fun K w' ↦ lineDeriv ℝ K w' (EuclideanSpace.single j 1))^[k]
                    (js.foldr (fun j' H ↦ (fun K w' ↦ lineDeriv ℝ K w'
                      (EuclideanSpace.single j' 1))^[γ j'] H)
                      (fun y : 𝔼[n] ↦ F (θ, y)))) w := by
                intro k; induction k with
                | zero => exact ih
                | succ k ihk =>
                  intro w hw; rw [Function.iterate_succ_apply', Function.iterate_succ_apply']
                  exact (Filter.eventuallyEq_of_mem
                    (isOpen_compl_singleton.mem_nhds hw) fun w' hw' ↦ ihk w' hw').lineDeriv_eq
              simpa only [List.foldr_cons] using hit (γ j) z hz
          exact hloc (List.finRange n) σ hσ_ne
        rw [spherePartialDeriv_def, hloc_θ, hslice_y θ hθ_ne γ σ hσ_ne]
      have hp_mθ : spherePartialDeriv γ (fun σ' : 𝕊[n] ↦ g (-θ) σ') σ = g_γ (-θ) := by
        have hloc_mθ : euclidPartialDeriv γ (sphereHomogExt (fun σ' : 𝕊[n] ↦ g (-θ) σ')) σ =
            euclidPartialDeriv γ (fun y : 𝔼[n] ↦ F ((-θ : 𝕊[d]), y)) σ := by
          have hext_mθ : EqOn (sphereHomogExt (fun σ' : 𝕊[n] ↦ g (-θ) σ'))
              (fun y : 𝔼[n] ↦ F ((-θ : 𝕊[d]), y)) ({0}ᶜ) := fun y (hy : y ≠ 0) ↦ by
            rw [sphereHomogExt_of_ne_zero _ hy]; dsimp only [F]
            have hsm := twoSphereHomogExt_smul g one_pos (inv_pos.mpr (norm_pos_iff.mpr hy))
              ((-θ : 𝕊[d]) : 𝔼[d]) y
            rw [one_smul] at hsm
            exact (twoSphereHomogExt_coe g (-θ) ⟨‖y‖⁻¹ • y, _⟩).symm.trans hsm
          rw [euclidPartialDeriv_def, euclidPartialDeriv_def]
          have hloc : ∀ (l : List (Fin n)) (z : 𝔼[n]), z ≠ 0 →
              (l.foldr (fun j H ↦ (fun K w ↦ lineDeriv ℝ K w (EuclideanSpace.single j 1))^[γ j] H)
                (sphereHomogExt (fun σ' : 𝕊[n] ↦ g (-θ) σ'))) z =
              (l.foldr (fun j H ↦ (fun K w ↦ lineDeriv ℝ K w (EuclideanSpace.single j 1))^[γ j] H)
                (fun y : 𝔼[n] ↦ F ((-θ : 𝕊[d]), y))) z := by
            intro l; induction l with
            | nil => intro z hz; exact hext_mθ hz
            | cons j js ih =>
              intro z hz
              have hit : ∀ (k : ℕ) (w : 𝔼[n]), w ≠ 0 →
                  ((fun K w' ↦ lineDeriv ℝ K w' (EuclideanSpace.single j 1))^[k]
                    (js.foldr (fun j' H ↦ (fun K w' ↦ lineDeriv ℝ K w'
                      (EuclideanSpace.single j' 1))^[γ j'] H)
                      (sphereHomogExt (fun σ' : 𝕊[n] ↦ g (-θ) σ')))) w =
                  ((fun K w' ↦ lineDeriv ℝ K w' (EuclideanSpace.single j 1))^[k]
                    (js.foldr (fun j' H ↦ (fun K w' ↦ lineDeriv ℝ K w'
                      (EuclideanSpace.single j' 1))^[γ j'] H)
                      (fun y : 𝔼[n] ↦ F ((-θ : 𝕊[d]), y)))) w := by
                intro k; induction k with
                | zero => exact ih
                | succ k ihk =>
                  intro w hw; rw [Function.iterate_succ_apply', Function.iterate_succ_apply']
                  exact (Filter.eventuallyEq_of_mem
                    (isOpen_compl_singleton.mem_nhds hw) fun w' hw' ↦ ihk w' hw').lineDeriv_eq
              simpa only [List.foldr_cons] using hit (γ j) z hz
          exact hloc (List.finRange n) σ hσ_ne
        rw [spherePartialDeriv_def, hloc_mθ, hslice_y ((-θ : 𝕊[d]) : 𝔼[d]) hmθ_ne γ σ hσ_ne]
      rw [spherePartialDeriv_def, heq_r, show R_ext = fun y ↦ (1 : ℂ) *
            (∫ ζ : 𝕊[d], w_d ζ * F (ζ, y) ∂(volume : Measure 𝔼[d]).toSphere) +
            (-c_d) * ((e_d_p * sphereHomogExt (fun σ' : 𝕊[n] ↦ g θ σ') y) +
              (e_d_m * sphereHomogExt (fun σ' : 𝕊[n] ↦ g (-θ) σ') y)) by
          funext y; dsimp only [R_ext]; ring,
        hlin_pd hJ_ext_sm ((contDiffOn_const.mul (hg_slice θ).1).add
          (contDiffOn_const.mul (hg_slice (-θ)).1)) 1 (-c_d) σ hσ_ne,
        show (fun z ↦ e_d_p * sphereHomogExt (fun σ' : 𝕊[n] ↦ g θ σ') z +
            e_d_m * sphereHomogExt (fun σ' : 𝕊[n] ↦ g (-θ) σ') z) = _ from rfl,
        hlin_pd (hg_slice θ).1 (hg_slice (-θ)).1 e_d_p e_d_m σ hσ_ne,
        hJ_ext_pd γ σ hσ_ne, ← spherePartialDeriv_def, ← spherePartialDeriv_def, hp_θ, hp_mθ]
      dsimp only [g_γ]; ring
    rw [hRd_pd_eq]
    exact h_sp_d θ hgγ_sm hgγ_bd hrs
  -- Step 4: Assemble the 3 stationary-phase applications on `𝕊[n]` at direction `-ω`!
  let osc_n : 𝕊[n] → ℂ := fun σ ↦
    Complex.exp (Complex.I * (lam : ℂ) * (⟪((-ω : 𝕊[n]) : 𝔼[n]), (σ : 𝔼[n])⟫_ℝ : ℂ))
  let ph_q : 𝕊[n] → ℂ := fun σ ↦
    Complex.exp (((-r * p * ⟪(ω : 𝔼[n]), (σ : 𝔼[n])⟫_ℝ : ℝ) : ℂ) * Complex.I)
  obtain ⟨hh_p_sm, hh_p_bd⟩ := h_ph ω (-r * p) (hg_slice θ).1 (hg_slice θ).2
  obtain ⟨hh_m_sm, hh_m_bd⟩ := h_ph ω (-r * p) (hg_slice (-θ)).1 (hg_slice (-θ)).2
  obtain ⟨hh_R_sm, hh_R_bd⟩ := h_ph ω (-r * p) hRd_props.1 hRd_props.2
  have hsp_p := h_sp_n (-ω) hh_p_sm hh_p_bd hrs
  have hsp_m := h_sp_n (-ω) hh_m_sm hh_m_bd hrs
  have hsp_R := h_sp_n (-ω) hh_R_sm hh_R_bd hrs
  -- Evaluate `ph_q (-ω)` and `ph_q (-(-ω))` (`-(-ω) = ω`)!
  have hneg_neg_ω : -(-ω) = ω := neg_neg ω
  have hph_pos : ph_q ω = Complex.exp (-Complex.I * (r : ℂ) * (p : ℂ)) := by
    dsimp only [ph_q]
    rw [real_inner_self_eq_norm_sq, norm_eq_of_mem_sphere ω, one_pow, mul_one]
    congr 1; push_cast; ring
  have hph_neg : ph_q (-ω) = Complex.exp (Complex.I * (r : ℂ) * (p : ℂ)) := by
    dsimp only [ph_q]
    change Complex.exp (((-r * p * ⟪(ω : 𝔼[n]), -(ω : 𝔼[n])⟫_ℝ : ℝ) : ℂ) * Complex.I) = _
    rw [inner_neg_right, real_inner_self_eq_norm_sq, norm_eq_of_mem_sphere ω, one_pow]
    congr 1; push_cast; ring
  -- Split `J_d = c_d * e_d_p * g(θ, ·) + c_d * e_d_m * g(-θ, ·) + R_d` inside `∫ σ : 𝕊[n]`
  have hosc_c : Continuous osc_n := by dsimp only [osc_n]; fun_prop
  have hph_c : Continuous ph_q := by dsimp only [ph_q]; fun_prop
  have hgθ_c : Continuous (fun σ : 𝕊[n] ↦ g θ σ) := continuous_of_sphereHomogExt (hg_slice θ).1
  have hgmθ_c : Continuous (fun σ : 𝕊[n] ↦ g (-θ) σ) :=
    continuous_of_sphereHomogExt (hg_slice (-θ)).1
  have hRd_c : Continuous R_d := continuous_of_sphereHomogExt hRd_props.1
  have hint_Ip : Integrable (fun σ : 𝕊[n] ↦ osc_n σ * (ph_q σ * g θ σ))
      (volume : Measure 𝔼[n]).toSphere := (by fun_prop : Continuous _).integrable_toSphere
  have hint_Im : Integrable (fun σ : 𝕊[n] ↦ osc_n σ * (ph_q σ * g (-θ) σ))
      (volume : Measure 𝔼[n]).toSphere := (by fun_prop : Continuous _).integrable_toSphere
  have hint_IR : Integrable (fun σ : 𝕊[n] ↦ osc_n σ * (ph_q σ * R_d σ))
      (volume : Measure 𝔼[n]).toSphere := (by fun_prop : Continuous _).integrable_toSphere
  have hsplit_outer :
      (∫ σ : 𝕊[n], osc_n σ * (ph_q σ * J_d σ) ∂(volume : Measure 𝔼[n]).toSphere) =
        (c_d * e_d_p) * (∫ σ : 𝕊[n], osc_n σ * (ph_q σ * g θ σ)
            ∂(volume : Measure 𝔼[n]).toSphere) +
          (c_d * e_d_m) * (∫ σ : 𝕊[n], osc_n σ * (ph_q σ * g (-θ) σ)
            ∂(volume : Measure 𝔼[n]).toSphere) +
          (∫ σ : 𝕊[n], osc_n σ * (ph_q σ * R_d σ) ∂(volume : Measure 𝔼[n]).toSphere) := by
    have hpt : (fun σ : 𝕊[n] ↦ osc_n σ * (ph_q σ * J_d σ)) =
        fun σ : 𝕊[n] ↦
          ((c_d * e_d_p) * (osc_n σ * (ph_q σ * g θ σ)) +
            (c_d * e_d_m) * (osc_n σ * (ph_q σ * g (-θ) σ))) +
          osc_n σ * (ph_q σ * R_d σ) := by
      funext σ; dsimp only [R_d, L_d]; ring
    rw [hpt,
      integral_add (f := fun σ ↦ (c_d * e_d_p) * (osc_n σ * (ph_q σ * g θ σ)) +
          (c_d * e_d_m) * (osc_n σ * (ph_q σ * g (-θ) σ)))
        (g := fun σ ↦ osc_n σ * (ph_q σ * R_d σ))
        ((hint_Ip.const_mul _).add (hint_Im.const_mul _)) hint_IR,
      integral_add (f := fun σ ↦ (c_d * e_d_p) * (osc_n σ * (ph_q σ * g θ σ)))
        (g := fun σ ↦ (c_d * e_d_m) * (osc_n σ * (ph_q σ * g (-θ) σ)))
        (hint_Ip.const_mul _) (hint_Im.const_mul _),
      integral_const_mul, integral_const_mul]
  rw [hswap_2sph]
  change ‖(∫ σ : 𝕊[n], osc_n σ * (ph_q σ * J_d σ) ∂(volume : Measure 𝔼[n]).toSphere) - _‖ ≤ _
  rw [hsplit_outer]
  -- Match the 4 critical-point phases!
  have hcd_cn : c_d * c_n = (((2 * Real.pi / (r * s)) ^ (((d + n : ℝ) / 2) - 1) : ℝ) : ℂ) := by
    dsimp only [c_d, c_n, lam]
    rw [← Complex.ofReal_mul, ← Real.rpow_add (by positivity : 0 < 2 * Real.pi / (r * s))]
    congr 2; ring
  have he1 : e_d_p * e_n_m =
      Complex.exp (Complex.I * ((Real.pi * ((n : ℝ) - (d : ℝ)) / 4 : ℝ) : ℂ)) := by
    dsimp only [e_d_p, e_n_m]; rw [← Complex.exp_add]; congr 1; push_cast; ring
  have he2 : e_d_m * e_n_p =
      Complex.exp (Complex.I * ((Real.pi * ((d : ℝ) - (n : ℝ)) / 4 : ℝ) : ℂ)) := by
    dsimp only [e_d_m, e_n_p]; rw [← Complex.exp_add]; congr 1; push_cast; ring
  have he3 : e_d_m * e_n_m =
      Complex.exp (-Complex.I * (2 * (r : ℂ) * (s : ℂ))) *
        Complex.exp (Complex.I * ((Real.pi * ((d : ℝ) + (n : ℝ) - 2) / 4 : ℝ) : ℂ)) := by
    dsimp only [e_d_m, e_n_m, lam]; rw [← Complex.exp_add, ← Complex.exp_add]
    congr 1; push_cast; ring
  have he4 : e_d_p * e_n_p =
      Complex.exp (Complex.I * (2 * (r : ℂ) * (s : ℂ))) *
        Complex.exp (-Complex.I * ((Real.pi * ((d : ℝ) + (n : ℝ) - 2) / 4 : ℝ) : ℂ)) := by
    dsimp only [e_d_p, e_n_p, lam]; rw [← Complex.exp_add, ← Complex.exp_add]
    congr 1; push_cast; ring
  let L_n_p := c_n * (e_n_p * (ph_q (-ω) * g θ (-ω)) + e_n_m * (ph_q (-(-ω)) * g θ (-(-ω))))
  let L_n_m := c_n * (e_n_p * (ph_q (-ω) * g (-θ) (-ω)) + e_n_m * (ph_q (-(-ω)) * g (-θ) (-(-ω))))
  let L_n_R := c_n * (e_n_p * (ph_q (-ω) * R_d (-ω)) + e_n_m * (ph_q (-(-ω)) * R_d (-(-ω))))
  have hmain_eq : (c_d * e_d_p) * L_n_p + (c_d * e_d_m) * L_n_m =
      (((2 * Real.pi / (r * s)) ^ (((d + n : ℝ) / 2) - 1) : ℝ) : ℂ) *
        (Complex.exp (Complex.I * ((Real.pi * ((n : ℝ) - (d : ℝ)) / 4 : ℝ) : ℂ)) *
            Complex.exp (-Complex.I * (r : ℂ) * (p : ℂ)) * g θ ω +
          Complex.exp (Complex.I * ((Real.pi * ((d : ℝ) - (n : ℝ)) / 4 : ℝ) : ℂ)) *
            Complex.exp (Complex.I * (r : ℂ) * (p : ℂ)) * g (-θ) (-ω) +
          Complex.exp (-Complex.I * (2 * (r : ℂ) * (s : ℂ))) *
            Complex.exp (Complex.I * ((Real.pi * ((d : ℝ) + (n : ℝ) - 2) / 4 : ℝ) : ℂ)) *
            Complex.exp (-Complex.I * (r : ℂ) * (p : ℂ)) * g (-θ) ω +
          Complex.exp (Complex.I * (2 * (r : ℂ) * (s : ℂ))) *
            Complex.exp (-Complex.I * ((Real.pi * ((d : ℝ) + (n : ℝ) - 2) / 4 : ℝ) : ℂ)) *
            Complex.exp (Complex.I * (r : ℂ) * (p : ℂ)) * g θ (-ω)) := by
    dsimp only [L_n_p, L_n_m]
    rw [hneg_neg_ω, hph_pos, hph_neg]
    linear_combination (norm := ring)
      (e_d_p * e_n_m * Complex.exp (-Complex.I * (r : ℂ) * (p : ℂ)) * g θ ω +
        e_d_m * e_n_p * Complex.exp (Complex.I * (r : ℂ) * (p : ℂ)) * g (-θ) (-ω) +
        e_d_m * e_n_m * Complex.exp (-Complex.I * (r : ℂ) * (p : ℂ)) * g (-θ) ω +
        e_d_p * e_n_p * Complex.exp (Complex.I * (r : ℂ) * (p : ℂ)) * g θ (-ω)) * hcd_cn +
      (((2 * Real.pi / (r * s)) ^ (((d + n : ℝ) / 2) - 1) : ℝ) : ℂ) *
        (Complex.exp (-Complex.I * (r : ℂ) * (p : ℂ)) * g θ ω * he1 +
          Complex.exp (Complex.I * (r : ℂ) * (p : ℂ)) * g (-θ) (-ω) * he2 +
          Complex.exp (-Complex.I * (r : ℂ) * (p : ℂ)) * g (-θ) ω * he3 +
          Complex.exp (Complex.I * (r : ℂ) * (p : ℂ)) * g θ (-ω) * he4)
  -- Norm bounds on `c_d`, `c_n`, `e_*`, `R_d(±ω)`
  have hcd_norm : ‖c_d‖ = c_d_fac * lam ^ (-(((d : ℝ) - 1) / 2)) := by
    dsimp only [c_d, c_d_fac]
    rw [Complex.norm_of_nonneg (by positivity), Real.div_rpow (by positivity) hlam_pos.le,
      Real.rpow_neg hlam_pos.le, div_eq_mul_inv]
  have hcn_norm : ‖c_n‖ = c_n_fac * lam ^ (-(((n : ℝ) - 1) / 2)) := by
    dsimp only [c_n, c_n_fac]
    rw [Complex.norm_of_nonneg (by positivity), Real.div_rpow (by positivity) hlam_pos.le,
      Real.rpow_neg hlam_pos.le, div_eq_mul_inv]
  have hed_p_norm : ‖e_d_p‖ = 1 := by
    dsimp only [e_d_p]; rw [mul_comm]; exact Complex.norm_exp_ofReal_mul_I _
  have hed_m_norm : ‖e_d_m‖ = 1 := by
    dsimp only [e_d_m]
    rw [show -Complex.I * ((lam - Real.pi * ((d : ℝ) - 1) / 4 : ℝ) : ℂ) =
      ((-(lam - Real.pi * ((d : ℝ) - 1) / 4) : ℝ) : ℂ) * Complex.I by push_cast; ring]
    exact Complex.norm_exp_ofReal_mul_I _
  have hen_p_norm : ‖e_n_p‖ = 1 := by
    dsimp only [e_n_p]; rw [mul_comm]; exact Complex.norm_exp_ofReal_mul_I _
  have hen_m_norm : ‖e_n_m‖ = 1 := by
    dsimp only [e_n_m]
    rw [show -Complex.I * ((lam - Real.pi * ((n : ℝ) - 1) / 4 : ℝ) : ℂ) =
      ((-(lam - Real.pi * ((n : ℝ) - 1) / 4) : ℝ) : ℂ) * Complex.I by push_cast; ring]
    exact Complex.norm_exp_ofReal_mul_I _
  have hRd_pt : ∀ σ : 𝕊[n], ‖R_d σ‖ ≤ C_d * B * lam ^ (-(((d : ℝ) + 1) / 2)) := fun σ ↦ by
    simpa using hRd_props.2 0 (by simp) σ
  have hLnR_norm : ‖L_n_R‖ ≤
      (2 * c_n_fac * C_d) * ((1 + |p|) * (1 + r)) ^ M_ord * B * lam ^ (-((d + n : ℝ) / 2)) := by
    dsimp only [L_n_R]
    have hph_norm : ∀ σ : 𝕊[n], ‖ph_q σ‖ = 1 := fun σ ↦ Complex.norm_exp_ofReal_mul_I _
    have ht1 : ‖e_n_p * (ph_q (-ω) * R_d (-ω))‖ ≤ C_d * B * lam ^ (-(((d : ℝ) + 1) / 2)) := by
      rw [norm_mul, norm_mul, hen_p_norm, hph_norm, one_mul, one_mul]; exact hRd_pt (-ω)
    have ht2 : ‖e_n_m * (ph_q (-(-ω)) * R_d (-(-ω)))‖ ≤ C_d * B * lam ^ (-(((d : ℝ) + 1) / 2)) := by
      rw [norm_mul, norm_mul, hen_m_norm, hph_norm, one_mul, one_mul]; exact hRd_pt (-(-ω))
    have hexp_add : lam ^ (-(((n : ℝ) - 1) / 2)) * lam ^ (-(((d : ℝ) + 1) / 2)) =
        lam ^ (-((d + n : ℝ) / 2)) := by
      rw [← Real.rpow_add hlam_pos]; congr 1; ring
    have hpow_one : 1 ≤ ((1 + |p|) * (1 + r)) ^ M_ord :=
      one_le_pow₀ (by nlinarith [abs_nonneg p])
    calc ‖c_n * (e_n_p * (ph_q (-ω) * R_d (-ω)) + e_n_m * (ph_q (-(-ω)) * R_d (-(-ω))))‖
        ≤ (c_n_fac * lam ^ (-(((n : ℝ) - 1) / 2))) *
            (2 * (C_d * B * lam ^ (-(((d : ℝ) + 1) / 2)))) := by
          rw [norm_mul, hcn_norm]
          exact mul_le_mul_of_nonneg_left
            ((norm_add_le _ _).trans ((add_le_add ht1 ht2).trans_eq (by ring))) (by positivity)
      _ = (2 * c_n_fac * C_d) * 1 * B *
            (lam ^ (-(((n : ℝ) - 1) / 2)) * lam ^ (-(((d : ℝ) + 1) / 2))) := by ring
      _ ≤ (2 * c_n_fac * C_d) * ((1 + |p|) * (1 + r)) ^ M_ord * B * lam ^ (-((d + n : ℝ) / 2)) := by
          rw [hexp_add]
          exact mul_le_mul_of_nonneg_right
            (mul_le_mul_of_nonneg_right
              (mul_le_mul_of_nonneg_left hpow_one (by positivity)) hB0) (by positivity)
  have hexp_dn : lam ^ (-(((d : ℝ) - 1) / 2)) * lam ^ (-(((n : ℝ) + 1) / 2)) =
      lam ^ (-((d + n : ℝ) / 2)) := by
    rw [← Real.rpow_add hlam_pos]; congr 1; ring
  have hexp_R : lam ^ (-(((d : ℝ) + 1) / 2)) * lam ^ (-(((n : ℝ) + 1) / 2)) ≤
      lam ^ (-((d + n : ℝ) / 2)) := by
    rw [← Real.rpow_add hlam_pos]
    exact Real.rpow_le_rpow_of_exponent_le hrs (by linarith)
  let Ip := ∫ σ : 𝕊[n], osc_n σ * (ph_q σ * g θ σ) ∂(volume : Measure 𝔼[n]).toSphere
  let Im := ∫ σ : 𝕊[n], osc_n σ * (ph_q σ * g (-θ) σ) ∂(volume : Measure 𝔼[n]).toSphere
  let IR := ∫ σ : 𝕊[n], osc_n σ * (ph_q σ * R_d σ) ∂(volume : Measure 𝔼[n]).toSphere
  have hb_Ip : ‖(c_d * e_d_p) * (Ip - L_n_p)‖ ≤
      (c_d_fac * C_n * C_ph) * ((1 + |p|) * (1 + r)) ^ M_ord * B * lam ^ (-((d + n : ℝ) / 2)) := by
    rw [norm_mul, norm_mul, hcd_norm, hed_p_norm, mul_one]
    calc (c_d_fac * lam ^ (-(((d : ℝ) - 1) / 2))) * ‖Ip - L_n_p‖
        ≤ (c_d_fac * lam ^ (-(((d : ℝ) - 1) / 2))) *
            (C_n * (C_ph * (1 + |-r * p|) ^ K_n * B) * lam ^ (-(((n : ℝ) + 1) / 2))) :=
          mul_le_mul_of_nonneg_left hsp_p (by positivity)
      _ ≤ (c_d_fac * lam ^ (-(((d : ℝ) - 1) / 2))) *
            (C_n * (C_ph * ((1 + |p|) * (1 + r)) ^ M_ord * B) * lam ^ (-(((n : ℝ) + 1) / 2))) := by
          gcongr
      _ = (c_d_fac * C_n * C_ph) * ((1 + |p|) * (1 + r)) ^ M_ord * B *
            (lam ^ (-(((d : ℝ) - 1) / 2)) * lam ^ (-(((n : ℝ) + 1) / 2))) := by ring
      _ = _ := by rw [hexp_dn]
  have hb_Im : ‖(c_d * e_d_m) * (Im - L_n_m)‖ ≤
      (c_d_fac * C_n * C_ph) * ((1 + |p|) * (1 + r)) ^ M_ord * B * lam ^ (-((d + n : ℝ) / 2)) := by
    rw [norm_mul, norm_mul, hcd_norm, hed_m_norm, mul_one]
    calc (c_d_fac * lam ^ (-(((d : ℝ) - 1) / 2))) * ‖Im - L_n_m‖
        ≤ (c_d_fac * lam ^ (-(((d : ℝ) - 1) / 2))) *
            (C_n * (C_ph * (1 + |-r * p|) ^ K_n * B) * lam ^ (-(((n : ℝ) + 1) / 2))) :=
          mul_le_mul_of_nonneg_left hsp_m (by positivity)
      _ ≤ (c_d_fac * lam ^ (-(((d : ℝ) - 1) / 2))) *
            (C_n * (C_ph * ((1 + |p|) * (1 + r)) ^ M_ord * B) * lam ^ (-(((n : ℝ) + 1) / 2))) := by
          gcongr
      _ = (c_d_fac * C_n * C_ph) * ((1 + |p|) * (1 + r)) ^ M_ord * B *
            (lam ^ (-(((d : ℝ) - 1) / 2)) * lam ^ (-(((n : ℝ) + 1) / 2))) := by ring
      _ = _ := by rw [hexp_dn]
  have hb_IR : ‖IR - L_n_R‖ ≤
      (C_n * C_ph * C_d) * ((1 + |p|) * (1 + r)) ^ M_ord * B * lam ^ (-((d + n : ℝ) / 2)) := by
    calc ‖IR - L_n_R‖
        ≤ C_n * (C_ph * (1 + |-r * p|) ^ K_n * (C_d * B * lam ^ (-(((d : ℝ) + 1) / 2)))) *
            lam ^ (-(((n : ℝ) + 1) / 2)) := hsp_R
      _ ≤ C_n * (C_ph * ((1 + |p|) * (1 + r)) ^ M_ord * (C_d * B * lam ^ (-(((d : ℝ) + 1) / 2)))) *
            lam ^ (-(((n : ℝ) + 1) / 2)) := by gcongr
      _ = (C_n * C_ph * C_d) * ((1 + |p|) * (1 + r)) ^ M_ord * B *
            (lam ^ (-(((d : ℝ) + 1) / 2)) * lam ^ (-(((n : ℝ) + 1) / 2))) := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_left hexp_R (by positivity)
  rw [← hmain_eq]
  change ‖((c_d * e_d_p) * Ip + (c_d * e_d_m) * Im + IR) -
    ((c_d * e_d_p) * L_n_p + (c_d * e_d_m) * L_n_m)‖ ≤ _
  rw [show ((c_d * e_d_p) * Ip + (c_d * e_d_m) * Im + IR) -
        ((c_d * e_d_p) * L_n_p + (c_d * e_d_m) * L_n_m) =
      ((c_d * e_d_p) * (Ip - L_n_p) + (c_d * e_d_m) * (Im - L_n_m)) +
        ((IR - L_n_R) + L_n_R) by ring]
  exact ((norm_add_le _ _).trans (add_le_add (norm_add_le _ _) (norm_add_le _ _))).trans
    ((add_le_add (add_le_add hb_Ip hb_Im) (add_le_add hb_IR hLnR_norm)).trans_eq
      (by dsimp only [C_tot, lam]; ring))

end Papers.arxiv_2410_20093
