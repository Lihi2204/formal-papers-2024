module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Mark Broderius, Alastair Fletcher, "An
   analogue of Green's Functions for Quasiregular Maps", arXiv:2408.11256v1,
   https://arxiv.org/abs/2408.11256v1. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2408_11256.BottcherContraction

import Mathlib.Analysis.Calculus.ContDiff.RCLike
import Mathlib.Analysis.Calculus.InverseFunctionTheorem.FDeriv
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.SpecialFunctions.Complex.Arg
import Mathlib.Analysis.SpecificLimits.Normed

/-!
# Böttcher Coordinates for Degree-Two Quasiregular Maps with Constant Complex Dilatation

Formalization of Theorem 2.5 (`\label{thm:bottcher}`, citing Theorem 2.1 of Fletcher–Fryer) of
Broderius and Fletcher, *An analogue of Green's functions for quasiregular maps*
(`arXiv:2408.11256`), under standard Lean axioms.

Building on the weighted $C^1$ contraction fixed point `exists_bottcherDisp` from
`Papers.«arxiv-2408.11256».BottcherContraction`, we define the exterior domain $W_{K,\theta,c}$,
the Böttcher coordinate $\varphi_{K,\theta,c}(z) = z + g_{K,\theta,c}(z)$, and its image
$W'_{K,\theta,c}$, and establish semiconjugacy
$\varphi_{K,\theta,c} \circ H_{K,\theta,c} = H_{K,\theta,0} \circ \varphi_{K,\theta,c}$,
$C^1$ regularity, bi-Lipschitz estimates, open neighborhood of infinity image, quasiconformality,
and Theorem 2.5 (`exists_bottcherConjugacy`).
-/

public section

namespace Papers.arxiv_2408_11256

open Set Filter Topology MeasureTheory

/-! ### 1. Exterior Domain $W_{K,\theta,c}$ and Escape Dynamics -/

/-- Exterior domain $W_{K,\theta,c} = \{z \in \mathbb{C} : R_{K,c} < \|z\|\}$ of the Böttcher
coordinate (`\label{thm:bottcher}`). -/
@[expose] def bottcherDomain (K : ℝ) (c : ℂ) : Set ℂ := {z : ℂ | bottcherRadius K c < ‖z‖}

lemma bottcherDomain_def (K : ℝ) (c : ℂ) :
    bottcherDomain K c = {z : ℂ | bottcherRadius K c < ‖z‖} := rfl

@[simp] lemma mem_bottcherDomain_iff {K : ℝ} {c z : ℂ} :
    z ∈ bottcherDomain K c ↔ bottcherRadius K c < ‖z‖ := Iff.rfl

theorem isOpen_bottcherDomain (K : ℝ) (c : ℂ) : IsOpen (bottcherDomain K c) :=
  isOpen_lt continuous_const continuous_norm

theorem mapsTo_qrQuad_bottcherDomain {K : ℝ} (hK : 1 < K) (θ : ℝ) (c : ℂ) :
    MapsTo (qrQuad K θ c) (bottcherDomain K c) (bottcherDomain K c) := by
  intro z hz; rw [mem_bottcherDomain_iff] at hz ⊢
  have hRpos := bottcherRadius_pos hK c
  have h2 := norm_qrQuad_ge_two_mul_of_ge_half_radius hK θ (c := c) (z := z) (by linarith)
  linarith

theorem bottcherDomain_subset_escapingSet {K : ℝ} (hK : 1 < K) (θ : ℝ) (c : ℂ) :
    bottcherDomain K c ⊆ escapingSet (qrQuad K θ c) := fun _ hz ↦ by
  have hRpos := bottcherRadius_pos hK c
  exact exterior_subset_escapingSet_qrQuad hK θ c
    ((max_le_half_bottcherRadius hK c).trans (by linarith [mem_bottcherDomain_iff.mp hz]))

/-! ### 2. Böttcher Coordinate, Semiconjugacy, Regularity, and Bi-Lipschitz Bounds -/

/-- Böttcher coordinate $\varphi_{K,\theta,c}(z) = z + g_{K,\theta,c}(z)$ on $W_{K,\theta,c}$
(`BF_greens.tex` line 308). -/
noncomputable def bottcherCoord (K θ : ℝ) (c : ℂ) (z : ℂ) : ℂ :=
  if hK : 1 < K then z + Classical.choose (exists_bottcherDisp hK θ c) z else z

@[simp] lemma bottcherCoord_apply {K : ℝ} (hK : 1 < K) (θ : ℝ) (c z : ℂ) :
    bottcherCoord K θ c z = z + Classical.choose (exists_bottcherDisp hK θ c) z := by
  simp [bottcherCoord, hK]

/-- Semiconjugacy
$\varphi_{K,\theta,c}(H_{K,\theta,c}(z)) = H_{K,\theta,0}(\varphi_{K,\theta,c}(z))$
on $W_{K,\theta,c}$ (`\label{thm:bottcher}`). -/
theorem bottcherCoord_semiconj {K : ℝ} (hK : 1 < K) (θ : ℝ) (c : ℂ) {z : ℂ}
    (hz : z ∈ bottcherDomain K c) :
    bottcherCoord K θ c (qrQuad K θ c z) = qrQuad K θ 0 (bottcherCoord K θ c z) := by
  rw [bottcherCoord_apply hK, bottcherCoord_apply hK]
  set g := Classical.choose (exists_bottcherDisp hK θ c)
  have hg_fix : ∀ w : ℂ, bottcherRadius K c / 2 ≤ ‖w‖ →
      g w = stretchMap K⁻¹ θ
        ((c + g (qrQuad K θ c w) - (stretchMap K θ (g w)) ^ 2) / (2 * stretchMap K θ w)) :=
    (Classical.choose_spec (exists_bottcherDisp hK θ c)).1
  have hRpos := bottcherRadius_pos hK c
  have happly : stretchMap K θ (g z) =
      (c + g (qrQuad K θ c z) - (stretchMap K θ (g z)) ^ 2) / (2 * stretchMap K θ z) := by
    conv_lhs => rw [hg_fix z (by linarith [mem_bottcherDomain_iff.mp hz])]
    exact stretchMap_stretchMap_inv (zero_lt_one.trans hK).ne' θ _
  have hden0 : 2 * stretchMap K θ z ≠ 0 := mul_ne_zero two_ne_zero fun h0 ↦ by
    have hle := norm_le_norm_stretchMap hK.le θ z
    rw [mem_bottcherDomain_iff] at hz; rw [h0, norm_zero] at hle; linarith
  have hlin : stretchMap K θ (z + g z) = stretchMap K θ z + stretchMap K θ (g z) := by
    simp only [stretchMap_apply, star_add, mul_add]; ring
  have hrhs : qrQuad K θ 0 (z + g z) = (stretchMap K θ z + stretchMap K θ (g z)) ^ 2 := by
    rw [qrQuad_apply, quadPoly_apply, add_zero, hlin]
  have hlhs' : qrQuad K θ c z + g (qrQuad K θ c z) =
      (stretchMap K θ z ^ 2 + c) + g (qrQuad K θ c z) := by
    rw [qrQuad_apply, quadPoly_apply]
  rw [hrhs, hlhs']
  linear_combination -((eq_div_iff hden0).mp happly)

theorem norm_bottcherCoord_sub_self_le {K : ℝ} (hK : 1 < K) (θ : ℝ) (c : ℂ) :
    ∃ M > 0, ∀ z ∈ bottcherDomain K c, ‖bottcherCoord K θ c z - z‖ ≤ M / ‖z‖ := by
  refine ⟨‖c‖ + 1, by positivity [norm_nonneg c], fun z hz ↦ ?_⟩
  have hRpos := bottcherRadius_pos hK c
  rw [bottcherCoord_apply hK, add_sub_cancel_left]
  exact (le_div_iff₀' (hRpos.trans hz)).mpr
    ((Classical.choose_spec (exists_bottcherDisp hK θ c)).2.1 z
      (by linarith [mem_bottcherDomain_iff.mp hz]))

theorem tendsto_norm_bottcherCoord_cobounded {K : ℝ} (hK : 1 < K) (θ : ℝ) (c : ℂ) :
    Tendsto (fun z ↦ ‖bottcherCoord K θ c z‖) (Bornology.cobounded ℂ) atTop := by
  rw [Filter.tendsto_atTop]; intro B
  obtain ⟨M, hM, hsub⟩ := norm_bottcherCoord_sub_self_le hK θ c
  let R₁ := max (bottcherRadius K c + 1) (max B 0 + M + 1)
  filter_upwards [(Metric.hasBasis_cobounded_compl_closedBall (0 : ℂ)).mem_of_mem trivial (i := R₁)]
    with z hz
  simp only [Metric.mem_closedBall, dist_zero_right, not_le, mem_compl_iff] at hz
  have hzW : z ∈ bottcherDomain K c :=
    lt_of_lt_of_le (by linarith [le_max_left (bottcherRadius K c + 1) (max B 0 + M + 1)]) hz.le
  have hz1 : 1 ≤ ‖z‖ := by
    have hRpos := bottcherRadius_pos hK c
    linarith [le_max_left (bottcherRadius K c + 1) (max B 0 + M + 1)]
  have hdiff : ‖bottcherCoord K θ c z - z‖ ≤ M := (hsub z hzW).trans (div_le_self hM.le hz1)
  have htri := norm_add_le (bottcherCoord K θ c z) (z - bottcherCoord K θ c z)
  rw [add_sub_cancel, norm_sub_rev] at htri
  linarith [le_max_right (bottcherRadius K c + 1) (max B 0 + M + 1), le_max_left B 0]

theorem contDiffOn_bottcherCoord {K : ℝ} (hK : 1 < K) (θ : ℝ) (c : ℂ) :
    ContDiffOn ℝ 1 (bottcherCoord K θ c) (bottcherDomain K c) := by
  have hRpos := bottcherRadius_pos hK c
  exact (contDiffOn_id.add ((Classical.choose_spec (exists_bottcherDisp hK θ c)).2.2.2.mono
    fun z hz ↦ by
      have hz' : bottcherRadius K c < ‖z‖ := hz
      change bottcherRadius K c / 2 < ‖z‖; linarith)).congr
    fun z _ ↦ bottcherCoord_apply hK θ c z

theorem differentiableOn_bottcherCoord {K : ℝ} (hK : 1 < K) (θ : ℝ) (c : ℂ) :
    DifferentiableOn ℝ (bottcherCoord K θ c) (bottcherDomain K c) :=
  (contDiffOn_bottcherCoord hK θ c).differentiableOn one_ne_zero

private lemma norm_fderiv_disp_le_quarter {K : ℝ} (hK : 1 < K) (θ : ℝ) (c : ℂ) {w : ℂ}
    (hw : bottcherRadius K c / 2 < ‖w‖) :
    ‖fderiv ℝ (Classical.choose (exists_bottcherDisp hK θ c)) w‖ ≤ 1 / 4 := by
  have hb5 := (half_bottcherRadius_bounds hK c).2
  set R₀ := bottcherRadius K c / 2; have hR₀ : 4 < R₀ := four_lt_half_bottcherRadius hK c
  calc _ ≤ (K + 1) * (‖c‖ + 1) / ‖w‖ ^ 2 :=
        (Classical.choose_spec (exists_bottcherDisp hK θ c)).2.2.1 w hw
    _ ≤ (K + 1) * (‖c‖ + 1) / R₀ ^ 2 := div_le_div_of_nonneg_left (by positivity [norm_nonneg c])
        (by positivity) (pow_le_pow_left₀ (by linarith [bottcherRadius_pos hK c]) hw.le 2)
    _ ≤ 1 / 4 := (div_le_div_iff₀ (by positivity) zero_lt_four).mpr (by linarith)

theorem biLipschitz_bottcherCoordOn {K : ℝ} (hK : 1 < K) (θ : ℝ) (c : ℂ) :
    ∀ z₁ ∈ bottcherDomain K c, ∀ z₂ ∈ bottcherDomain K c,
      (1 / 2 : ℝ) * ‖z₁ - z₂‖ ≤ ‖bottcherCoord K θ c z₁ - bottcherCoord K θ c z₂‖ ∧
      ‖bottcherCoord K θ c z₁ - bottcherCoord K θ c z₂‖ ≤ (3 / 2 : ℝ) * ‖z₁ - z₂‖ := by
  set g := Classical.choose (exists_bottcherDisp hK θ c)
  have hg_cd := (Classical.choose_spec (exists_bottcherDisp hK θ c)).2.2.2
  have hg_bound := (Classical.choose_spec (exists_bottcherDisp hK θ c)).2.1
  set R₀ := bottcherRadius K c / 2; have hR₀ : 4 < R₀ := four_lt_half_bottcherRadius hK c
  have hdisp : ∀ z₁ ∈ bottcherDomain K c, ∀ z₂ ∈ bottcherDomain K c,
      ‖g z₁ - g z₂‖ ≤ (1 / 2 : ℝ) * ‖z₁ - z₂‖ := by
    intro z₁ hz₁ z₂ hz₂
    by_cases hclose : ‖z₁ - z₂‖ < bottcherRadius K c
    · have hseg : segment ℝ z₁ z₂ ⊆ {w : ℂ | bottcherRadius K c / 2 < ‖w‖} := by
        rintro x ⟨a, b, ha, hb, hab, rfl⟩; change R₀ < ‖a • z₁ + b • z₂‖
        have hsq_id : ‖a • z₁ + b • z₂‖ ^ 2 =
            a * ‖z₁‖ ^ 2 + b * ‖z₂‖ ^ 2 - a * b * ‖z₁ - z₂‖ ^ 2 := by
          simp only [Complex.sq_norm, Complex.normSq_apply, Complex.real_smul, Complex.add_re,
            Complex.add_im, Complex.mul_re, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im,
            Complex.sub_re, Complex.sub_im, zero_mul, sub_zero, add_zero]
          have h1 : a ^ 2 = a - a * b := by linear_combination a * hab
          have h2 : b ^ 2 = b - a * b := by linear_combination b * hab
          linear_combination (z₁.re ^ 2 + z₁.im ^ 2) * h1 + (z₂.re ^ 2 + z₂.im ^ 2) * h2
        have hab_le : a * b ≤ 1 / 4 := by nlinarith [sq_nonneg (a - b)]
        have hz₁' : 2 * R₀ < ‖z₁‖ := by dsimp [R₀]; linarith [mem_bottcherDomain_iff.mp hz₁]
        have hz₂' : 2 * R₀ < ‖z₂‖ := by dsimp [R₀]; linarith [mem_bottcherDomain_iff.mp hz₂]
        have hd' : ‖z₁ - z₂‖ < 2 * R₀ := by dsimp [R₀]; linarith
        have hgt : R₀ ^ 2 < ‖a • z₁ + b • z₂‖ ^ 2 := by
          have hz₁sq : 4 * R₀ ^ 2 < ‖z₁‖ ^ 2 := by nlinarith
          have hz₂sq : 4 * R₀ ^ 2 < ‖z₂‖ ^ 2 := by nlinarith
          have hdsq : ‖z₁ - z₂‖ ^ 2 < 4 * R₀ ^ 2 := by nlinarith [norm_nonneg (z₁ - z₂)]
          rw [hsq_id]; nlinarith [mul_nonneg ha hb]
        nlinarith [norm_nonneg (a • z₁ + b • z₂)]
      exact (convex_segment z₁ z₂).norm_image_sub_le_of_norm_fderiv_le
        (fun x hx ↦ (hg_cd.differentiableOn one_ne_zero x (hseg hx)).differentiableAt
          ((isOpen_lt continuous_const continuous_norm).mem_nhds (hseg hx)))
        (fun x hx ↦ (norm_fderiv_disp_le_quarter hK θ c (hseg hx)).trans (by norm_num))
        (right_mem_segment ℝ z₁ z₂) (left_mem_segment ℝ z₁ z₂)
    · push Not at hclose
      have hg_le : ∀ z ∈ bottcherDomain K c, ‖g z‖ ≤ R₀ / 2 := fun z hz ↦ by
        have h2 : 2 * R₀ ≤ ‖z‖ := by dsimp [R₀]; linarith [mem_bottcherDomain_iff.mp hz]
        have := hg_bound z (show R₀ ≤ ‖z‖ by linarith)
        have hB : ‖c‖ + 1 ≤ R₀ ^ 2 := by
          have h1 : ‖c‖ + 1 ≤ R₀ := (half_bottcherRadius_bounds hK c).1
          nlinarith [show 0 ≤ ‖c‖ + 1 by positivity [norm_nonneg c]]
        nlinarith [norm_nonneg (g z)]
      have hR_le : R₀ ≤ (1 / 2 : ℝ) * ‖z₁ - z₂‖ := by dsimp [R₀]; linarith
      calc ‖g z₁ - g z₂‖ ≤ ‖g z₁‖ + ‖g z₂‖ := norm_sub_le _ _
        _ ≤ R₀ / 2 + R₀ / 2 := add_le_add (hg_le z₁ hz₁) (hg_le z₂ hz₂)
        _ ≤ (1 / 2 : ℝ) * ‖z₁ - z₂‖ := by linarith
  intro z₁ hz₁ z₂ hz₂; rw [bottcherCoord_apply hK, bottcherCoord_apply hK]
  have hd := hdisp z₁ hz₁ z₂ hz₂
  have hrew : (z₁ + g z₁) - (z₂ + g z₂) = (z₁ - z₂) + (g z₁ - g z₂) := by ring
  rw [hrew]
  have htri := norm_add_le ((z₁ - z₂) + (g z₁ - g z₂)) (-(g z₁ - g z₂))
  rw [add_neg_cancel_right, norm_neg] at htri
  exact ⟨by linarith, (norm_add_le _ _).trans (by linarith)⟩

/-! ### 3. Image Neighborhood of Infinity, Quasiconformality, and Theorem 2.5 -/

/-- Image $W'_{K,\theta,c} = \varphi_{K,\theta,c}(W_{K,\theta,c})$ of the Böttcher domain. -/
@[expose] noncomputable def bottcherImage (K θ : ℝ) (c : ℂ) : Set ℂ :=
  bottcherCoord K θ c '' bottcherDomain K c

lemma bottcherImage_def (K θ : ℝ) (c : ℂ) :
    bottcherImage K θ c = bottcherCoord K θ c '' bottcherDomain K c := rfl

@[simp] lemma mem_bottcherImage_iff {K θ : ℝ} {c w : ℂ} :
    w ∈ bottcherImage K θ c ↔ ∃ z ∈ bottcherDomain K c, bottcherCoord K θ c z = w := Iff.rfl

private lemma fderiv_bottcherCoord_eq {K : ℝ} (hK : 1 < K) (θ : ℝ) (c : ℂ) {z : ℂ}
    (hz : z ∈ bottcherDomain K c) :
    fderiv ℝ (bottcherCoord K θ c) z =
      ContinuousLinearMap.id ℝ ℂ +
        fderiv ℝ (Classical.choose (exists_bottcherDisp hK θ c)) z := by
  have hRpos := bottcherRadius_pos hK c
  have hz' : bottcherRadius K c / 2 < ‖z‖ := by linarith [mem_bottcherDomain_iff.mp hz]
  set g := Classical.choose (exists_bottcherDisp hK θ c)
  have hg_fd : HasFDerivAt g (fderiv ℝ g z) z :=
    ((((Classical.choose_spec (exists_bottcherDisp hK θ c)).2.2.2).differentiableOn one_ne_zero z
      hz').differentiableAt ((isOpen_lt continuous_const continuous_norm).mem_nhds hz')).hasFDerivAt
  exact (((hasFDerivAt_id z).add hg_fd).congr_of_eventuallyEq
    (Eventually.of_forall fun w ↦ bottcherCoord_apply hK θ c w)).fderiv

theorem isOpen_bottcherImage {K : ℝ} (hK : 1 < K) (θ : ℝ) (c : ℂ) :
    IsOpen (bottcherImage K θ c) := by
  rw [isOpen_iff_mem_nhds]; rintro _ ⟨z, hz, rfl⟩
  have hRpos := bottcherRadius_pos hK c
  have hstrict := ((contDiffOn_bottcherCoord hK θ c).contDiffAt
    ((isOpen_bottcherDomain K c).mem_nhds hz)).hasStrictFDerivAt_fderiv one_ne_zero
  set g := Classical.choose (exists_bottcherDisp hK θ c)
  have hnorm : ‖-fderiv ℝ g z‖ < 1 := by
    rw [norm_neg]; exact (norm_fderiv_disp_le_quarter hK θ c
      (by linarith [mem_bottcherDomain_iff.mp hz])).trans_lt (by norm_num)
  let u : (ℂ →L[ℝ] ℂ)ˣ := Units.oneSub (-fderiv ℝ g z) hnorm
  have hu_eq : (↑u : ℂ →L[ℝ] ℂ) = fderiv ℝ (bottcherCoord K θ c) z := by
    rw [fderiv_bottcherCoord_eq hK θ c hz, Units.val_oneSub, sub_neg_eq_add]; rfl
  let e : ℂ ≃L[ℝ] ℂ := ContinuousLinearEquiv.equivOfInverse' (↑u : ℂ →L[ℝ] ℂ) (↑u⁻¹ : ℂ →L[ℝ] ℂ)
    (by ext v; exact DFunLike.congr_fun (Units.mul_inv u) v)
    (by ext v; exact DFunLike.congr_fun (Units.inv_mul u) v)
  have hstrict_e : HasStrictFDerivAt (bottcherCoord K θ c) (e : ℂ →L[ℝ] ℂ) z := by
    convert hstrict using 1; exact hu_eq
  let p := hstrict_e.toOpenPartialHomeomorph (bottcherCoord K θ c)
  simpa [p, bottcherImage, HasStrictFDerivAt.toOpenPartialHomeomorph_coe] using
    p.image_mem_nhds (HasStrictFDerivAt.mem_toOpenPartialHomeomorph_source hstrict_e)
      ((isOpen_bottcherDomain K c).mem_nhds hz)

theorem mapsTo_qrQuad_zero_bottcherImage {K : ℝ} (hK : 1 < K) (θ : ℝ) (c : ℂ) :
    MapsTo (qrQuad K θ 0) (bottcherImage K θ c) (bottcherImage K θ c) := by
  rintro _ ⟨z, hz, rfl⟩
  exact ⟨qrQuad K θ c z, mapsTo_qrQuad_bottcherDomain hK θ c hz, bottcherCoord_semiconj hK θ c hz⟩

theorem bottcherImage_subset_escapingSet_zero {K : ℝ} (hK : 1 < K) (θ : ℝ) (c : ℂ) :
    bottcherImage K θ c ⊆ escapingSet (qrQuad K θ 0) := by
  rintro _ ⟨z, hz, rfl⟩; obtain ⟨M, hM, hsub⟩ := norm_bottcherCoord_sub_self_le hK θ c
  have hiter : ∀ n : ℕ, (qrQuad K θ 0)^[n] (bottcherCoord K θ c z) =
      bottcherCoord K θ c ((qrQuad K θ c)^[n] z) := by
    intro n; induction n with
    | zero => simp
    | succ n ih => rw [Function.iterate_succ_apply', ih, Function.iterate_succ_apply',
        ← bottcherCoord_semiconj hK θ c ((mapsTo_qrQuad_bottcherDomain hK θ c).iterate n hz)]
  rw [mem_escapingSet_iff, ← tendsto_norm_atTop_iff_cobounded, Filter.tendsto_atTop]
  have hesc := (tendsto_norm_atTop_iff_cobounded).mpr (bottcherDomain_subset_escapingSet hK θ c hz)
  intro B
  obtain ⟨N, hN⟩ := Filter.eventually_atTop.mp (Filter.tendsto_atTop.mp hesc (max (B + M) 1))
  rw [Filter.eventually_atTop]
  refine ⟨N, fun n hn ↦ ?_⟩; rw [hiter n]
  have hmem := (mapsTo_qrQuad_bottcherDomain hK θ c).iterate n hz
  have hdiff := (hsub _ hmem).trans (div_le_self hM.le ((le_max_right (B + M) 1).trans (hN n hn)))
  have htri := norm_add_le (bottcherCoord K θ c ((qrQuad K θ c)^[n] z))
    ((qrQuad K θ c)^[n] z - bottcherCoord K θ c ((qrQuad K θ c)^[n] z))
  rw [add_sub_cancel, norm_sub_rev] at htri
  linarith [le_max_left (B + M) 1, hN n hn]

private lemma isConnected_exterior_complex {R : ℝ} (hR : 0 < R) :
    IsConnected {w : ℂ | R < ‖w‖} := by
  let U := {w : ℂ | R < ‖w‖}; let base : ℂ := ((R + 1 : ℝ) : ℂ)
  have hbase : base ∈ U := by
    change R < ‖((R + 1 : ℝ) : ℂ)‖
    rw [Complex.norm_real, Real.norm_eq_abs, abs_of_pos (by linarith)]; linarith
  refine IsPathConnected.isConnected ⟨base, hbase, fun w hw ↦ ?_⟩
  let u : ℂ := (((R + 1) / ‖w‖ : ℝ) : ℂ) * w; have hwpos : 0 < ‖w‖ := hR.trans hw
  have hu_norm : ‖u‖ = R + 1 := by
    rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos (by positivity),
      div_mul_cancel₀ _ hwpos.ne']
  let θ₀ := Complex.arg u
  let p₁ : Path base u :=
    { toFun := fun s ↦ ((R + 1 : ℝ) : ℂ) * Complex.exp (Complex.I * (((s : ℝ) * θ₀ : ℝ) : ℂ))
      continuous_toFun := by fun_prop
      source' := by simp [base]
      target' := by
        change ((R + 1 : ℝ) : ℂ) * Complex.exp (Complex.I * (((1 : ℝ) * θ₀ : ℝ) : ℂ)) = u
        simp only [one_mul, θ₀, mul_comm Complex.I, ← hu_norm]
        exact Complex.norm_mul_exp_arg_mul_I u }
  let p₂ : Path w u :=
    { toFun := fun s ↦ ((1 - (s : ℝ) + (s : ℝ) * ((R + 1) / ‖w‖) : ℝ) : ℂ) * w
      continuous_toFun := by fun_prop
      source' := by simp
      target' := by simp [u] }
  refine ⟨p₁.trans p₂.symm, fun s ↦ ?_⟩
  change (p₁.trans p₂.symm) s ∈ U
  rw [Path.trans_apply]
  split_ifs with hs
  · change R < ‖((R + 1 : ℝ) : ℂ) * _‖
    rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos (by linarith),
      mul_comm Complex.I, Complex.norm_exp_ofReal_mul_I, mul_one]; linarith
  · simp only [Path.symm_apply]
    set r : ℝ := 1 - (2 * (s : ℝ) - 1)
    have hr0 : 0 ≤ r := by have := s.2.2; dsimp [r]; linarith
    have hr1 : r ≤ 1 := by dsimp [r]; linarith
    have hpos : 0 < 1 - r + r * ((R + 1) / ‖w‖) := by
      rcases eq_or_lt_of_le hr1 with h1 | hlt
      · rw [h1]; linarith [show 0 < (R + 1) / ‖w‖ by positivity]
      · nlinarith [show 0 < (R + 1) / ‖w‖ by positivity]
    change R < ‖((1 - r + r * ((R + 1) / ‖w‖) : ℝ) : ℂ) * w‖
    rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hpos, add_mul, sub_mul,
      one_mul, mul_assoc, div_mul_cancel₀ _ hwpos.ne']
    have hwR : R < ‖w‖ := hw
    nlinarith

theorem tendsto_cobounded_bottcherImage {K : ℝ} (hK : 1 < K) (θ : ℝ) (c : ℂ) :
    bottcherImage K θ c ∈ Bornology.cobounded ℂ := by
  generalize hR : bottcherRadius K c = R; have hRpos : 0 < R := hR ▸ bottcherRadius_pos hK c
  generalize hR' : 2 * R + 1 = R'; have hR'pos : 0 < R' := by linarith
  set U' : Set ℂ := {w : ℂ | R' < ‖w‖}
  have hU'_conn : IsConnected U' := isConnected_exterior_complex hR'pos
  have hdisp_le_one : ∀ z : ℂ, R / 2 ≤ ‖z‖ → ‖bottcherCoord K θ c z - z‖ ≤ 1 := by
    intro z hz
    have hg := (Classical.choose_spec (exists_bottcherDisp hK θ c)).2.1 z (hR.symm ▸ hz)
    have hzpos : 0 < ‖z‖ := by linarith
    have hB_le : ‖c‖ + 1 ≤ ‖z‖ := by
      have h1 := (half_bottcherRadius_bounds hK c).1; linarith
    rw [bottcherCoord_apply hK, add_sub_cancel_left]
    exact le_of_mul_le_mul_left (hg.trans (hB_le.trans_eq (mul_one _).symm)) hzpos
  have hne : (U' ∩ bottcherImage K θ c).Nonempty := by
    let z₀ : ℂ := ((R' + 3 : ℝ) : ℂ)
    have hnorm_z₀ : ‖z₀‖ = R' + 3 := by
      dsimp [z₀]; rw [Complex.norm_real, Real.norm_eq_abs, abs_of_pos (by linarith)]
    have htri := norm_add_le (bottcherCoord K θ c z₀) (z₀ - bottcherCoord K θ c z₀)
    rw [add_sub_cancel, norm_sub_rev] at htri
    have hd1 := hdisp_le_one z₀ (by linarith)
    exact ⟨bottcherCoord K θ c z₀, show R' < ‖bottcherCoord K θ c z₀‖ by linarith,
      ⟨z₀, show bottcherRadius K c < ‖z₀‖ by rw [hR, hnorm_z₀]; linarith, rfl⟩⟩
  have hclopen : IsClopen {w : U' | w.1 ∈ bottcherImage K θ c} := by
    refine ⟨isSeqClosed_iff_isClosed.mp fun u w hu hw ↦ ?_,
      isOpen_induced (isOpen_bottcherImage hK θ c)⟩
    choose z hzW hzu using hu
    have hwtend : Tendsto (fun n ↦ (u n).1) atTop (𝓝 w.1) :=
      (continuous_subtype_val.tendsto w).comp hw
    obtain ⟨N, hN⟩ := Metric.tendsto_atTop.mp hwtend 1 zero_lt_one
    generalize hM : max (‖w.1‖ + 3)
      ((Finset.range (N + 1)).sup' Finset.nonempty_range_add_one fun n ↦ ‖z n‖) = M
    have hzbdd : ∀ n : ℕ, z n ∈ Metric.closedBall (0 : ℂ) M := fun n ↦ by
      rw [Metric.mem_closedBall, dist_zero_right, ← hM]
      by_cases hn : N ≤ n
      · have hdist : dist (u n).1 w.1 < 1 := hN n hn
        have hwnorm : ‖(u n).1‖ ≤ ‖w.1‖ + 1 := by
          have := norm_sub_norm_le (u n).1 w.1; rw [← dist_eq_norm] at this; linarith
        have hztri := norm_add_le (bottcherCoord K θ c (z n)) (z n - bottcherCoord K θ c (z n))
        rw [add_sub_cancel, norm_sub_rev, hzu n] at hztri
        have hzn_ge : R / 2 ≤ ‖z n‖ := by have : bottcherRadius K c < ‖z n‖ := hzW n; linarith
        have hd1 := hdisp_le_one (z n) hzn_ge
        rw [hzu n] at hd1
        exact (by linarith : ‖z n‖ ≤ ‖w.1‖ + 3).trans (le_max_left _ _)
      · push Not at hn
        exact (Finset.le_sup' (fun k ↦ ‖z k‖)
          (Finset.mem_range.mpr (by omega))).trans (le_max_right _ _)
    obtain ⟨zLim, _, φsub, hφmono, hzsub⟩ := (isCompact_closedBall (0 : ℂ) M).tendsto_subseq hzbdd
    have hzLim_ge : R ≤ ‖zLim‖ :=
      (isClosed_le continuous_const continuous_norm).mem_of_tendsto hzsub
        (Eventually.of_forall fun k ↦ by
          have hzk : bottcherRadius K c < ‖z (φsub k)‖ := hzW (φsub k)
          rw [hR] at hzk; exact hzk.le)
    have hcont_at : ContinuousAt (bottcherCoord K θ c) zLim :=
      ((contDiffOn_id.add (Classical.choose_spec (exists_bottcherDisp hK θ c)).2.2.2).congr
        fun x _ ↦ bottcherCoord_apply hK θ c x).continuousOn.continuousAt
        ((isOpen_lt continuous_const continuous_norm).mem_nhds
          (by linarith [hR, hRpos, hzLim_ge] : bottcherRadius K c / 2 < ‖zLim‖))
    have hlim_eq : bottcherCoord K θ c zLim = w.1 :=
      tendsto_nhds_unique ((hcont_at.tendsto.comp hzsub).congr fun k ↦ hzu (φsub k))
        (hwtend.comp hφmono.tendsto_atTop)
    refine ⟨zLim, ?_, hlim_eq⟩
    by_contra hle; rw [mem_bottcherDomain_iff, not_lt] at hle
    have htri := norm_add_le zLim (bottcherCoord K θ c zLim - zLim)
    rw [add_sub_cancel, hlim_eq] at htri
    have hd1 := hdisp_le_one zLim (by linarith)
    rw [hlim_eq] at hd1
    have hwR' : R' < ‖w.1‖ := w.2
    linarith [hzLim_ge, hle, hR, hRpos, hR']
  have hsubU' : U' ⊆ bottcherImage K θ c := by
    let _ : ConnectedSpace U' := Subtype.connectedSpace hU'_conn
    obtain ⟨w₀, hw₀U, hw₀I⟩ := hne
    have hall := hclopen.eq_univ ⟨⟨w₀, hw₀U⟩, hw₀I⟩
    exact fun w hw ↦ (Set.ext_iff.mp hall ⟨w, hw⟩).mpr trivial
  have heq : (Metric.closedBall (0 : ℂ) R')ᶜ = U' := by
    ext w; simp [U', Metric.mem_closedBall, dist_zero_right]
  exact Filter.mem_of_superset
    ((Metric.hasBasis_cobounded_compl_closedBall (0 : ℂ)).mem_of_mem trivial) (heq ▸ hsubU')

theorem isQuasiconformalHomeomorphOn_bottcherCoord {K : ℝ} (hK : 1 < K) (θ : ℝ) (c : ℂ) :
    ∃ K' : ℝ, 1 ≤ K' ∧ Complex.IsQuasiconformalHomeomorphOn K'
      (bottcherCoord K θ c) (bottcherDomain K c) (bottcherImage K θ c) := by
  refine ⟨3, by norm_num, ?_⟩; rw [Complex.isQuasiconformalHomeomorphOn_iff]
  set φ := bottcherCoord K θ c; set Ω := bottcherDomain K c; set Ω' := bottcherImage K θ c
  have hlip := biLipschitz_bottcherCoordOn hK θ c
  have hinj : InjOn φ Ω := fun z₁ hz₁ z₂ hz₂ heq ↦ by
    have h1 := (hlip z₁ hz₁ z₂ hz₂).1
    change (1 / 2 : ℝ) * ‖z₁ - z₂‖ ≤ ‖φ z₁ - φ z₂‖ at h1
    rw [heq, sub_self, norm_zero] at h1
    exact sub_eq_zero.mp (norm_le_zero_iff.mp (by linarith))
  let e : Ω ≃ₜ Ω' :=
    { toFun := fun z ↦ ⟨φ z.1, ⟨z.1, z.2, rfl⟩⟩
      invFun := fun w ↦ ⟨Classical.choose w.2, (Classical.choose_spec w.2).1⟩
      left_inv := fun z ↦ Subtype.ext (hinj
        (Classical.choose_spec (⟨z.1, z.2, rfl⟩ : φ z.1 ∈ Ω')).1
        z.2 (Classical.choose_spec (⟨z.1, z.2, rfl⟩ : φ z.1 ∈ Ω')).2)
      right_inv := fun w ↦ Subtype.ext (Classical.choose_spec w.2).2
      continuous_toFun := Continuous.subtype_mk
        (continuousOn_iff_continuous_domRestrict.mp
          (contDiffOn_bottcherCoord hK θ c).continuousOn) _
      continuous_invFun := (LipschitzWith.of_dist_le_mul (K := 2) fun w₁ w₂ ↦ by
        have h1 := (hlip _ (Classical.choose_spec w₁.2).1 _ (Classical.choose_spec w₂.2).1).1
        rw [(Classical.choose_spec w₁.2).2, (Classical.choose_spec w₂.2).2] at h1
        change dist (Classical.choose w₁.2) (Classical.choose w₂.2) ≤
          ↑(2 : NNReal) * dist w₁.1 w₂.1
        rw [dist_eq_norm, dist_eq_norm]; norm_num at h1 ⊢; linarith).continuous }
  have hcd := contDiffOn_bottcherCoord hK θ c; have hopen := isOpen_bottcherDomain K c
  have hRpos := bottcherRadius_pos hK c
  have hderiv_bounds : ∀ z ∈ Ω, ‖Complex.planarWirtingerDerivBar φ z‖ ≤ 1 / 4 ∧
      (3 / 4 : ℝ) ≤ ‖Complex.planarWirtingerDeriv φ z‖ := by
    intro z hz; set g := Classical.choose (exists_bottcherDisp hK θ c)
    have hg_norm : ‖fderiv ℝ g z‖ ≤ 1 / 4 :=
      norm_fderiv_disp_le_quarter hK θ c (by linarith [mem_bottcherDomain_iff.mp hz])
    have h1_bound : ‖fderiv ℝ g z 1‖ ≤ 1 / 4 :=
      ((fderiv ℝ g z).le_opNorm 1).trans (by simpa using hg_norm)
    have hI_bound : ‖fderiv ℝ g z Complex.I‖ ≤ 1 / 4 :=
      ((fderiv ℝ g z).le_opNorm Complex.I).trans (by simpa using hg_norm)
    have hfd := fderiv_bottcherCoord_eq hK θ c hz
    have hbar : ‖Complex.planarWirtingerDerivBar φ z‖ ≤ 1 / 4 := by
      rw [Complex.planarWirtingerDerivBar_eq_fderiv, hfd]
      simp only [add_apply, ContinuousLinearMap.id_apply]
      have hrew : (2 : ℂ)⁻¹ *
          ((1 + fderiv ℝ g z 1) + Complex.I * (Complex.I + fderiv ℝ g z Complex.I)) =
          (2 : ℂ)⁻¹ * (fderiv ℝ g z 1 + Complex.I * fderiv ℝ g z Complex.I) := by
        calc _ = (2 : ℂ)⁻¹ *
              ((1 + Complex.I ^ 2) + (fderiv ℝ g z 1 + Complex.I * fderiv ℝ g z Complex.I)) := by
              ring
          _ = _ := by rw [Complex.I_sq]; ring
      rw [hrew, norm_mul, norm_inv, Complex.norm_ofNat]
      have htri : ‖fderiv ℝ g z 1 + Complex.I * fderiv ℝ g z Complex.I‖ ≤ 1 / 2 :=
        (norm_add_le _ _).trans (by rw [norm_mul, Complex.norm_I, one_mul]; linarith)
      linarith
    have hhol : (3 / 4 : ℝ) ≤ ‖Complex.planarWirtingerDeriv φ z‖ := by
      rw [Complex.planarWirtingerDeriv_eq_fderiv, hfd]
      simp only [add_apply, ContinuousLinearMap.id_apply]
      have hrew : (2 : ℂ)⁻¹ *
          ((1 + fderiv ℝ g z 1) - Complex.I * (Complex.I + fderiv ℝ g z Complex.I)) =
          1 + (2 : ℂ)⁻¹ * (fderiv ℝ g z 1 - Complex.I * fderiv ℝ g z Complex.I) := by
        calc _ = (2 : ℂ)⁻¹ *
              ((1 - Complex.I ^ 2) + (fderiv ℝ g z 1 - Complex.I * fderiv ℝ g z Complex.I)) := by
              ring
          _ = _ := by rw [Complex.I_sq]; ring
      rw [hrew]
      have herr : ‖(2 : ℂ)⁻¹ * (fderiv ℝ g z 1 - Complex.I * fderiv ℝ g z Complex.I)‖ ≤ 1 / 4 := by
        rw [norm_mul, norm_inv, Complex.norm_ofNat]
        have htri : ‖fderiv ℝ g z 1 - Complex.I * fderiv ℝ g z Complex.I‖ ≤ 1 / 2 :=
          (norm_sub_le _ _).trans (by rw [norm_mul, Complex.norm_I, one_mul]; linarith)
        linarith
      have htri := norm_add_le
        (1 + (2 : ℂ)⁻¹ * (fderiv ℝ g z 1 - Complex.I * fderiv ℝ g z Complex.I))
        (-((2 : ℂ)⁻¹ * (fderiv ℝ g z 1 - Complex.I * fderiv ℝ g z Complex.I)))
      rw [add_neg_cancel_right, norm_neg, norm_one] at htri; linarith
    exact ⟨hbar, hhol⟩
  refine ⟨by norm_num, ⟨e, fun _ ↦ rfl⟩, Complex.isACLOn_of_contDiffOn hcd,
    (((hcd.continuousOn_fderiv_of_isOpen hopen le_rfl).norm.pow 2).locallyIntegrableOn
      hopen.measurableSet),
    ae_restrict_of_forall_mem hopen.measurableSet fun z hz ↦
      (differentiableOn_bottcherCoord hK θ c z hz).differentiableAt (hopen.mem_nhds hz),
    ae_restrict_of_forall_mem hopen.measurableSet fun z hz ↦ ?_,
    ae_restrict_of_forall_mem hopen.measurableSet fun z hz ↦ ?_⟩
  · obtain ⟨hbar, hhol⟩ := hderiv_bounds z hz; rw [Complex.complexJacobian_apply]
    nlinarith [norm_nonneg (Complex.planarWirtingerDerivBar φ z)]
  · obtain ⟨hbar, hhol⟩ := hderiv_bounds z hz
    rw [Complex.beltramiEccentricity_def]; norm_num; linarith

/-- **Theorem 2.5** (`\label{thm:bottcher}`, citing \cite[Theorem 2.1]{FF12}): For $K > 1$,
$\theta \in \mathbb{R}$, and $c \in \mathbb{C}$, there exist an open neighborhood of infinity
$W = W_{K,\theta,c}$, an open neighborhood of infinity $W'$, a quasiconformal homeomorphism
$\varphi = \varphi_{K,\theta,c} : W \to W'$, and $K' \ge 1$ such that
$H_{K,\theta,c}(W) \subseteq W$ and $\varphi \circ H_{K,\theta,c} = H_{K,\theta,0} \circ \varphi$
holds on $W$. -/
theorem exists_bottcherConjugacy {K : ℝ} (hK : 1 < K) (θ : ℝ) (c : ℂ) :
    ∃ (W W' : Set ℂ) (φ : ℂ → ℂ) (K' : ℝ),
      IsOpen W ∧ W ∈ Bornology.cobounded ℂ ∧
      IsOpen W' ∧ W' ∈ Bornology.cobounded ℂ ∧
      MapsTo (qrQuad K θ c) W W ∧
      1 ≤ K' ∧ Complex.IsQuasiconformalHomeomorphOn K' φ W W' ∧
      ∀ z ∈ W, φ (qrQuad K θ c z) = qrQuad K θ 0 (φ z) := by
  obtain ⟨K', hK1, hqc⟩ := isQuasiconformalHomeomorphOn_bottcherCoord hK θ c
  refine ⟨bottcherDomain K c, bottcherImage K θ c, bottcherCoord K θ c, K',
    isOpen_bottcherDomain K c, ?_, isOpen_bottcherImage hK θ c,
    tendsto_cobounded_bottcherImage hK θ c, mapsTo_qrQuad_bottcherDomain hK θ c,
    hK1, hqc, fun z hz ↦ bottcherCoord_semiconj hK θ c hz⟩
  have heq : (Metric.closedBall (0 : ℂ) (bottcherRadius K c))ᶜ = bottcherDomain K c := by
    ext z; simp [bottcherDomain]
  rw [← heq]; exact (Metric.hasBasis_cobounded_compl_closedBall (0 : ℂ)).mem_of_mem trivial

end Papers.arxiv_2408_11256
