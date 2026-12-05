module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Boyong Long, "Some coefficient estimates on
   complex valued kernel $\alpha$-harmonic mappings", arXiv:2401.10434v1,
   https://arxiv.org/abs/2401.10434v1, DOI: https://doi.org/10.1007/s00605-026-02245-8. Original
   paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2401_10434.RadialBoundary
public import Papers.arxiv_2401_10434.RadialCrosscut

import PaperLib.Topology.Circle.Geodesic
import PaperLib.Topology.JordanCurve.ArcCrossing
import Mathlib.Analysis.SpecialFunctions.Complex.Circle
import TauCeti.Analysis.Complex.Circle
import TauCeti.Topology.Circle.Arc

/-!
# Boundary Angle Lifting for Univalent $\alpha$-Harmonic Self-Maps

This module constructs the monotone (or antitone) boundary angle lift $\theta : \mathbb{R} \to
\mathbb{R}$ for univalent $\alpha$-harmonic self-maps $u(\mathbb{D}) = \mathbb{D}$ used in the
proof of Theorem 1.2 (Section 2 of Boyong Long, *"Some coefficient estimates on complex valued
kernel $\alpha$-harmonic mappings"*, `arXiv:2401.10434`):

- `not_ae_const_of_injOn_image_eq`: the unimodular radial boundary function $f$ of a univalent
  $\alpha$-harmonic map $u$ represented by the $\mathcal{P}_\alpha$-Poisson integral (2.6) cannot
  be almost-everywhere constant.
- `exists_monotone_or_antitone_boundary_lift`: combines the radial boundary limit theorem
  (`exists_boundaryFunc_of_injOn_image_eq`) with crosscut non-separation
  (`not_curveSeparates_boundary_of_not_curveSeparates`) and interval constancy
  (`interval_constancy_of_eq`) to produce a $2\pi$-periodic boundary map $f$ and a function
  $\theta : \mathbb{R} \to \mathbb{R}$ that is either monotone with
  $\theta(x + 2\pi) = \theta(x) + 2\pi$ or antitone with $\theta(x + 2\pi) = \theta(x) - 2\pi$
  and satisfies $e^{i\theta(x)} = f(x)$ almost everywhere.

All declarations are formalized under standard Lean axioms.
-/

public section

noncomputable section

open Filter MeasureTheory Metric Real Set Topology

namespace Papers.arxiv_2401_10434

/-! ### Periodic Extensions and Circle Coordinate Helpers -/

private lemma exists_shift_mem_Ico' {a : ℝ} (x : ℝ) :
    ∃ k : ℤ, x + (k : ℝ) * (2 * Real.pi) ∈ Set.Ico a (a + 2 * Real.pi) := by
  let k : ℤ := -⌊(x - a) / (2 * Real.pi)⌋
  refine ⟨k, ?_⟩
  have h1 : ((⌊(x - a) / (2 * Real.pi)⌋ : ℤ) : ℝ) ≤ (x - a) / (2 * Real.pi) :=
    Int.floor_le _
  have h2 : (x - a) / (2 * Real.pi) < ((⌊(x - a) / (2 * Real.pi)⌋ : ℤ) : ℝ) + 1 :=
    Int.lt_floor_add_one _
  have hlo : ((⌊(x - a) / (2 * Real.pi)⌋ : ℤ) : ℝ) * (2 * Real.pi) ≤ x - a :=
    (le_div_iff₀ Real.two_pi_pos).mp h1
  have hhi : x - a < (((⌊(x - a) / (2 * Real.pi)⌋ : ℤ) : ℝ) + 1) * (2 * Real.pi) :=
    (div_lt_iff₀ Real.two_pi_pos).mp h2
  dsimp only [k]
  push_cast
  exact ⟨by linarith, by linarith⟩

private lemma exists_unitCircleParam_eq {z : ℂ} (hz : ‖z‖ = 1) (a : ℝ) :
    ∃ θ ∈ Set.Ico a (a + 2 * Real.pi), Complex.unitCircleParam θ = z := by
  obtain ⟨k, hk⟩ := exists_shift_mem_Ico' (a := a) (Complex.arg z)
  refine ⟨Complex.arg z + (k : ℝ) * (2 * Real.pi), hk, ?_⟩
  have hexp : Complex.unitCircleParam (Complex.arg z + (k : ℝ) * (2 * Real.pi)) =
      Complex.unitCircleParam (Complex.arg z) := by
    rw [Complex.unitCircleParam_def, Complex.unitCircleParam_def, Complex.ofReal_add, mul_add,
      Complex.exp_add, show Complex.I * (((k : ℝ) * (2 * Real.pi) : ℝ) : ℂ) =
        (k : ℤ) * (2 * Real.pi * Complex.I) by push_cast; ring,
      Complex.exp_int_mul_two_pi_mul_I, mul_one]
  rw [hexp, Complex.unitCircleParam_def, mul_comm Complex.I]
  simpa [hz] using Complex.norm_mul_exp_arg_mul_I z

private lemma unitCircleParam_add_int_mul_two_pi' (x : ℝ) (k : ℤ) :
    Complex.unitCircleParam (x + (k : ℝ) * (2 * Real.pi)) = Complex.unitCircleParam x := by
  rw [Complex.unitCircleParam_def, Complex.unitCircleParam_def, Complex.ofReal_add, mul_add,
    Complex.exp_add, show Complex.I * (((k : ℝ) * (2 * Real.pi) : ℝ) : ℂ) =
      (k : ℤ) * (2 * Real.pi * Complex.I) by push_cast; ring,
    Complex.exp_int_mul_two_pi_mul_I, mul_one]

private lemma periodic_add_int_mul' {α : Type*} {f : ℝ → α} {T : ℝ}
    (hf : Function.Periodic f T) (x : ℝ) (k : ℤ) :
    f (x + (k : ℝ) * T) = f x := by
  rw [← zsmul_eq_mul, hf.zsmul]

private lemma shift_per_int {θ : ℝ → ℝ}
    (hθ : ∀ x : ℝ, θ (x + 2 * Real.pi) = θ x + 2 * Real.pi) (x : ℝ) (m : ℤ) :
    θ (x + (m : ℝ) * (2 * Real.pi)) = θ x + (m : ℝ) * (2 * Real.pi) := by
  have h0 : ∀ (y : ℝ) (n : ℕ),
      θ (y + (n : ℝ) * (2 * Real.pi)) = θ y + (n : ℝ) * (2 * Real.pi) := by
    intro y n
    induction n with
    | zero => simp
    | succ k ih =>
      have hk : y + ((k + 1 : ℕ) : ℝ) * (2 * Real.pi) =
          (y + (k : ℝ) * (2 * Real.pi)) + 2 * Real.pi := by
        push_cast; ring
      rw [hk, hθ, ih]
      push_cast; ring
  cases m with
  | ofNat n => simpa using h0 x n
  | negSucc n =>
    have hcast : (Int.negSucc n : ℝ) = -((n + 1 : ℕ) : ℝ) := by
      rw [Int.cast_negSucc]
    have h1 := h0 (x + (Int.negSucc n : ℝ) * (2 * Real.pi)) (n + 1)
    have harg : x + (Int.negSucc n : ℝ) * (2 * Real.pi) +
        ((n + 1 : ℕ) : ℝ) * (2 * Real.pi) = x := by
      rw [hcast]; ring
    rw [harg, hcast] at h1
    rw [hcast]; linarith

private lemma exists_periodic_monotone_extension {a m : ℝ} {g : ℝ → ℝ}
    (hg_mono : MonotoneOn g (Set.Ico a (a + 2 * Real.pi)))
    (hg_lo : ∀ y ∈ Set.Ico a (a + 2 * Real.pi), m ≤ g y)
    (hg_hi : ∀ y ∈ Set.Ico a (a + 2 * Real.pi), g y ≤ m + 2 * Real.pi) :
    ∃ G : ℝ → ℝ, Monotone G ∧ (∀ x : ℝ, G (x + 2 * Real.pi) = G x + 2 * Real.pi) ∧
      ∀ y ∈ Set.Ico a (a + 2 * Real.pi), G y = g y := by
  let idx : ℝ → ℤ := fun x ↦ ⌊(x - a) / (2 * Real.pi)⌋
  let G : ℝ → ℝ := fun x ↦
    g (x - (idx x : ℝ) * (2 * Real.pi)) + (idx x : ℝ) * (2 * Real.pi)
  have hmem : ∀ x : ℝ, x - (idx x : ℝ) * (2 * Real.pi) ∈ Set.Ico a (a + 2 * Real.pi) := by
    intro x
    have h1 : ((idx x : ℤ) : ℝ) ≤ (x - a) / (2 * Real.pi) := Int.floor_le _
    have h2 : (x - a) / (2 * Real.pi) < ((idx x : ℤ) : ℝ) + 1 := Int.lt_floor_add_one _
    have hlo : (idx x : ℝ) * (2 * Real.pi) ≤ x - a := (le_div_iff₀ Real.two_pi_pos).mp h1
    have hhi : x - a < ((idx x : ℝ) + 1) * (2 * Real.pi) := (div_lt_iff₀ Real.two_pi_pos).mp h2
    exact ⟨by linarith, by linarith⟩
  have hper : ∀ x : ℝ, G (x + 2 * Real.pi) = G x + 2 * Real.pi := by
    intro x
    have hidx : idx (x + 2 * Real.pi) = idx x + 1 := by
      dsimp only [idx]
      rw [show (x + 2 * Real.pi - a) / (2 * Real.pi) = (x - a) / (2 * Real.pi) + (1 : ℤ) by
        push_cast; field_simp [Real.two_pi_pos.ne']; ring, Int.floor_add_intCast]
    dsimp only [G]
    rw [hidx]
    push_cast
    ring_nf
  have hmono : Monotone G := by
    intro x y hxy
    have hdiv : (x - a) / (2 * Real.pi) ≤ (y - a) / (2 * Real.pi) :=
      div_le_div_of_nonneg_right (sub_le_sub_right hxy a) Real.two_pi_pos.le
    have hidx_le : idx x ≤ idx y := Int.floor_mono hdiv
    rcases eq_or_lt_of_le hidx_le with heq | hlt
    · dsimp only [G]
      rw [heq]
      have hle : x - (idx y : ℝ) * (2 * Real.pi) ≤ y - (idx y : ℝ) * (2 * Real.pi) :=
        sub_le_sub_right hxy _
      gcongr
      exact hg_mono (heq ▸ hmem x) (hmem y) hle
    · have h1 : ((idx x : ℝ) + 1) ≤ (idx y : ℝ) := by
        exact_mod_cast (Int.add_one_le_iff.mpr hlt)
      have hG_hi : G x ≤ m + ((idx x : ℝ) + 1) * (2 * Real.pi) := by
        dsimp only [G]
        linarith [hg_hi _ (hmem x)]
      have hG_lo : m + (idx y : ℝ) * (2 * Real.pi) ≤ G y := by
        dsimp only [G]
        linarith [hg_lo _ (hmem y)]
      have hstep : ((idx x : ℝ) + 1) * (2 * Real.pi) ≤ (idx y : ℝ) * (2 * Real.pi) :=
        mul_le_mul_of_nonneg_right h1 Real.two_pi_pos.le
      linarith
  have hIco : ∀ y ∈ Set.Ico a (a + 2 * Real.pi), G y = g y := by
    intro y hy
    have h0 : (0 : ℝ) ≤ (y - a) / (2 * Real.pi) :=
      div_nonneg (sub_nonneg.mpr hy.1) Real.two_pi_pos.le
    have h1 : (y - a) / (2 * Real.pi) < 1 :=
      (div_lt_one Real.two_pi_pos).mpr (by linarith [hy.2])
    have hidx : idx y = 0 := Int.floor_eq_iff.mpr ⟨by simpa using h0, by simpa using h1⟩
    simp [G, hidx]
  exact ⟨G, hmono, hper, hIco⟩

/-! ### Non-Constancy of the Boundary Function and Circle Separation Helpers -/

/-- The radial boundary function $f$ of a univalent $\alpha$-harmonic self-map represented by the
$\mathcal{P}_\alpha$-Poisson integral (2.6) is not almost-everywhere constant. -/
theorem not_ae_const_of_injOn_image_eq {α : ℝ} (hα : -1 < α)
    {u : ℂ → ℂ} {f : ℝ → ℂ}
    (hinj : Set.InjOn u Complex.openUnitDisk)
    (hpoisson : ∀ z ∈ Complex.openUnitDisk, u z = (2 * Real.pi)⁻¹ *
      ∫ φ in (0 : ℝ)..(2 * Real.pi),
        poissonKernelAlpha α (z * Complex.exp (-Complex.I * φ)) * f φ) :
    ∀ w : ℂ, ¬ (f =ᵐ[volume] fun _ ↦ w) := by
  intro w hf_ae
  have hu_eq : ∀ z ∈ Complex.openUnitDisk, u z = w := by
    intro z hz
    have hcongr : ∫ φ in (0 : ℝ)..(2 * Real.pi),
        poissonKernelAlpha α (z * Complex.exp (-Complex.I * φ)) * f φ =
        ∫ φ in (0 : ℝ)..(2 * Real.pi),
          poissonKernelAlpha α (z * Complex.exp (-Complex.I * φ)) * w := by
      rw [intervalIntegral.integral_of_le Real.two_pi_pos.le,
        intervalIntegral.integral_of_le Real.two_pi_pos.le]
      refine setIntegral_congr_ae measurableSet_Ioc ?_
      filter_upwards [hf_ae] with φ hφ _
      rw [hφ]
    rw [hpoisson z hz, hcongr, intervalIntegral.integral_mul_const]
    have hpk := poissonKernelAlpha_integral_eq_one hα hz
    have h1 : (((2 * Real.pi : ℝ) : ℂ)⁻¹ *
        ∫ φ in (0 : ℝ)..(2 * Real.pi),
          poissonKernelAlpha α (z * Complex.exp (-Complex.I * φ))) * w = w := by
      rw [show (((2 * Real.pi : ℝ) : ℂ)⁻¹ *
            ∫ φ in (0 : ℝ)..(2 * Real.pi),
              poissonKernelAlpha α (z * Complex.exp (-Complex.I * φ))) =
          (2 * (Real.pi : ℂ))⁻¹ *
            ∫ φ in (0 : ℝ)..(2 * Real.pi),
              poissonKernelAlpha α (z * Complex.exp (-Complex.I * φ)) by push_cast; ring,
        hpk, one_mul]
    calc (((2 * Real.pi)⁻¹ : ℝ) : ℂ) *
          ((∫ φ in (0 : ℝ)..(2 * Real.pi),
            poissonKernelAlpha α (z * Complex.exp (-Complex.I * φ))) * w)
        = (((2 * Real.pi : ℝ) : ℂ)⁻¹ *
            ∫ φ in (0 : ℝ)..(2 * Real.pi),
              poissonKernelAlpha α (z * Complex.exp (-Complex.I * φ))) * w := by
          push_cast; ring
      _ = w := h1
  have h0 : (0 : ℂ) ∈ Complex.openUnitDisk := by simp [Complex.mem_openUnitDisk_iff]
  have h12 : (1 / 2 : ℂ) ∈ Complex.openUnitDisk := by
    rw [Complex.mem_openUnitDisk_iff]
    norm_num
  have hne : (0 : ℂ) ≠ (1 / 2 : ℂ) := by norm_num
  exact hne (hinj h0 h12 ((hu_eq 0 h0).trans (hu_eq (1 / 2) h12).symm))

private lemma exists_mem_of_ae_mem_of_lt {E : Set ℝ} (hE_ae : ∀ᵐ θ : ℝ, θ ∈ E)
    {a b : ℝ} (hab : a < b) : (E ∩ Set.Ioo a b).Nonempty := by
  by_contra h
  rw [Set.not_nonempty_iff_eq_empty] at h
  have hsub : Set.Ioo a b ⊆ Eᶜ := fun x hx hxE ↦ by
    have : x ∈ E ∩ Set.Ioo a b := ⟨hxE, hx⟩
    rw [h] at this
    exact this
  have hvol0 : volume Eᶜ = 0 := ae_iff.mp hE_ae
  have hle : volume (Set.Ioo a b) ≤ 0 := (measure_mono hsub).trans_eq hvol0
  have hpos : 0 < volume (Set.Ioo a b) := by
    rw [Real.volume_Ioo]
    exact ENNReal.ofReal_pos.mpr (sub_pos.mpr hab)
  exact (not_le_of_gt hpos) hle

private lemma exists_mem_ne_of_ae_mem {E : Set ℝ} {f : ℝ → ℂ}
    (hE_ae : ∀ᵐ θ : ℝ, θ ∈ E) (hnc : ∀ w : ℂ, ¬ (f =ᵐ[volume] fun _ ↦ w))
    (w : ℂ) : ∃ θ ∈ E, f θ ≠ w := by
  by_contra! h
  exact hnc w (hE_ae.mono h)

private def toCircle (z : ℂ) (hz : ‖z‖ = 1) : Circle :=
  Circle.homeomorphSphere.symm ⟨z, mem_sphere_zero_iff_norm.mpr hz⟩

private lemma coe_toCircle (z : ℂ) (hz : ‖z‖ = 1) :
    ((toCircle z hz : Circle) : ℂ) = z :=
  Circle.coe_homeomorphSphere_symm_apply ⟨z, mem_sphere_zero_iff_norm.mpr hz⟩

private lemma toCircle_inj {z₁ z₂ : ℂ} (h₁ : ‖z₁‖ = 1) (h₂ : ‖z₂‖ = 1)
    (h : toCircle z₁ h₁ = toCircle z₂ h₂) : z₁ = z₂ := by
  have := congrArg (fun c : Circle ↦ (c : ℂ)) h
  simpa [coe_toCircle] using this

private lemma toCircle_star (z : ℂ) (hz : ‖z‖ = 1) :
    toCircle (star z) (by simpa using hz) = (toCircle z hz)⁻¹ := by
  rw [← Circle.coe_inj, coe_toCircle, Circle.coe_inv]
  have hz_mem : z ∈ Complex.unitCircleSet := Complex.mem_unitCircleSet_iff.mpr hz
  have h1 : star z = z⁻¹ := Complex.star_eq_inv_of_mem_unitCircleSet hz_mem
  have h2 : ((toCircle z hz : Circle) : ℂ)⁻¹ = z⁻¹ := by rw [coe_toCircle]
  exact h1.trans h2.symm

private lemma curveSeparates_sphere_iff_circleSeparates {z₁ z₂ z₃ z₄ : ℂ}
    (h₁ : ‖z₁‖ = 1) (h₂ : ‖z₂‖ = 1) (h₃ : ‖z₃‖ = 1) (h₄ : ‖z₄‖ = 1) :
    TauCeti.CurveSeparates (sphere (0 : ℂ) 1) z₁ z₂ z₃ z₄ ↔
      Circle.Separates (toCircle z₁ h₁) (toCircle z₂ h₂)
        (toCircle z₃ h₃) (toCircle z₄ h₄) :=
  TauCeti.curveSeparates_iff_circleSeparates Circle.homeomorphSphere.symm
    (mem_sphere_zero_iff_norm.mpr h₁) (mem_sphere_zero_iff_norm.mpr h₂)
    (mem_sphere_zero_iff_norm.mpr h₃) (mem_sphere_zero_iff_norm.mpr h₄)

private lemma circle_separates_of_angleDiff_lt {c₀ u v w : Circle}
    (hu : 0 < Circle.angleDiff c₀ u)
    (huv : Circle.angleDiff c₀ u < Circle.angleDiff c₀ v)
    (hvw : Circle.angleDiff c₀ v < Circle.angleDiff c₀ w) :
    Circle.Separates c₀ v u w :=
  Circle.separates_iff.mpr <|
    Or.inl ⟨Circle.isStrictCyclicTriple_iff_angleDiff_lt.mpr ⟨hu, huv⟩,
      (Circle.isStrictCyclicTriple_iff_angleDiff_lt.mpr ⟨hu.trans huv, hvw⟩).rotate⟩

private lemma eq_of_angleDiff_eq {c₀ u v : Circle}
    (h : Circle.angleDiff c₀ u = Circle.angleDiff c₀ v) : u = v := by
  rw [← Circle.exp_angleDiff_mul (x := c₀) (y := u),
    ← Circle.exp_angleDiff_mul (x := c₀) (y := v), h]

/-! ### Two-Value Step Case -/

private lemma monotone_lift_of_two_values {u : ℂ → ℂ} {f : ℝ → ℂ} {E : Set ℝ}
    (hu_cont : ContinuousOn u Complex.openUnitDisk) (hinj : Set.InjOn u Complex.openUnitDisk)
    (himg : u '' Complex.openUnitDisk = Complex.openUnitDisk)
    (hf_per : Function.Periodic f (2 * Real.pi)) (hf_norm : ∀ θ : ℝ, ‖f θ‖ = 1)
    (hE_ae : ∀ᵐ θ : ℝ, θ ∈ E)
    (hE_per : ∀ (θ : ℝ) (k : ℤ), θ ∈ E → θ + (k : ℝ) * (2 * Real.pi) ∈ E)
    (hE : ∀ θ ∈ E, Tendsto (fun r : ℝ ↦ u ((r : ℂ) * Complex.unitCircleParam θ)) (𝓝[<] 1)
      (𝓝 (f θ)))
    {w₁ w₂ : ℂ} (hw₁₂ : w₁ ≠ w₂) (hval : ∀ θ ∈ E, f θ = w₁ ∨ f θ = w₂)
    (hnc : ∀ w : ℂ, ¬ (f =ᵐ[volume] fun _ ↦ w)) :
    ∃ θ : ℝ → ℝ, Monotone θ ∧ (∀ x : ℝ, θ (x + 2 * Real.pi) = θ x + 2 * Real.pi) ∧
      ∀ᵐ x : ℝ, Complex.unitCircleParam (θ x) = f x := by
  obtain ⟨a, haE, hfa⟩ := exists_mem_ne_of_ae_mem hE_ae hnc w₂
  have hfa' : f a = w₁ := (hval a haE).resolve_right hfa
  obtain ⟨b₀, hb₀E, hfb₀⟩ := exists_mem_ne_of_ae_mem hE_ae hnc w₁
  have hfb₀' : f b₀ = w₂ := (hval b₀ hb₀E).resolve_left hfb₀
  obtain ⟨k, hk⟩ := exists_shift_mem_Ico' (a := a) b₀
  let b := b₀ + (k : ℝ) * (2 * Real.pi)
  have hbE : b ∈ E := hE_per b₀ k hb₀E
  have hfb : f b = w₂ := (periodic_add_int_mul' hf_per b₀ k).trans hfb₀'
  have hab_lt : a < b := lt_of_le_of_ne hk.1 fun h ↦ hw₁₂ (hfa'.symm.trans (h ▸ hfb))
  let S₂ : Set ℝ := { θ ∈ E ∩ Set.Ioo a (a + 2 * Real.pi) | f θ = w₂ }
  have hb_S₂ : b ∈ S₂ := ⟨⟨hbE, ⟨hab_lt, hk.2⟩⟩, hfb⟩
  have hS₂_ne : S₂.Nonempty := ⟨b, hb_S₂⟩
  have hS₂_bddLo : BddBelow S₂ := ⟨a, fun _ hx ↦ hx.1.2.1.le⟩
  have hS₂_bddHi : BddAbove S₂ := ⟨a + 2 * Real.pi, fun _ hx ↦ hx.1.2.2.le⟩
  let s₁ := sInf S₂
  let s₂ := sSup S₂
  have hs₁_ge : a ≤ s₁ := le_csInf hS₂_ne fun _ hx ↦ hx.1.2.1.le
  have hs₂_le : s₂ ≤ a + 2 * Real.pi := csSup_le hS₂_ne fun _ hx ↦ hx.1.2.2.le
  have hf_mid : ∀ φ ∈ Set.Ioo s₁ s₂ ∩ E, f φ = w₂ := by
    intro φ ⟨hφ_ioo, hφE⟩
    rcases hval φ hφE with hfw₁ | hfw₂
    · exfalso
      obtain ⟨x₁, hx₁_S₂, hx₁_lt⟩ := exists_lt_of_csInf_lt hS₂_ne hφ_ioo.1
      obtain ⟨x₂, hx₂_S₂, hlt_x₂⟩ := exists_lt_of_lt_csSup hS₂_ne hφ_ioo.2
      have ha_φ : a < φ := hs₁_ge.trans_lt hφ_ioo.1
      have hφ_a2 : φ < a + 2 * Real.pi := hφ_ioo.2.trans_le hs₂_le
      have hconst := interval_constancy_of_eq hu_cont hinj himg hf_norm hE haE hφE
        ha_φ hφ_a2 (hfa'.trans hfw₁.symm)
      rcases hconst with hL | hR
      · have hx₁_eq : f x₁ = f a := hL x₁ ⟨⟨hx₁_S₂.1.2.1, hx₁_lt⟩, hx₁_S₂.1.1⟩
        exact hw₁₂ (hfa'.symm.trans (hx₁_eq.symm.trans hx₁_S₂.2))
      · have hx₂_eq : f x₂ = f a := hR x₂ ⟨⟨hlt_x₂, hx₂_S₂.1.2.2⟩, hx₂_S₂.1.1⟩
        exact hw₁₂ (hfa'.symm.trans (hx₂_eq.symm.trans hx₂_S₂.2))
    · exact hfw₂
  have hw₁_norm : ‖w₁‖ = 1 := hfa' ▸ hf_norm a
  have hw₂_norm : ‖w₂‖ = 1 := hfb ▸ hf_norm b
  obtain ⟨α₁, _, hα₁⟩ := exists_unitCircleParam_eq hw₁_norm 0
  obtain ⟨α₂, hα₂_Ico, hα₂⟩ := exists_unitCircleParam_eq hw₂_norm α₁
  have hα₁₂ : α₁ < α₂ := lt_of_le_of_ne hα₂_Ico.1 fun h ↦ hw₁₂ (hα₁.symm.trans (h ▸ hα₂))
  let θ₀ : ℝ → ℝ := fun x ↦ if x < s₁ then α₁ else if x ≤ s₂ then α₂ else α₁ + 2 * Real.pi
  have hθ₀_mono : MonotoneOn θ₀ (Set.Ico a (a + 2 * Real.pi)) := by
    intro x _ y _ hxy
    dsimp only [θ₀]
    split_ifs <;> linarith [hα₁₂, hα₂_Ico.2]
  have hθ₀_lo : ∀ y ∈ Set.Ico a (a + 2 * Real.pi), α₁ ≤ θ₀ y := by
    intro y _
    dsimp only [θ₀]
    split_ifs <;> linarith [Real.two_pi_pos]
  have hθ₀_hi : ∀ y ∈ Set.Ico a (a + 2 * Real.pi), θ₀ y ≤ α₁ + 2 * Real.pi := by
    intro y _
    dsimp only [θ₀]
    split_ifs <;> linarith [hα₂_Ico.2]
  obtain ⟨θ, hθ_mono, hθ_per, hθ_Ico⟩ :=
    exists_periodic_monotone_extension hθ₀_mono hθ₀_lo hθ₀_hi
  refine ⟨θ, hθ_mono, hθ_per, ?_⟩
  have hθ_per_int : ∀ (x : ℝ) (m : ℤ),
      θ (x + (m : ℝ) * (2 * Real.pi)) = θ x + (m : ℝ) * (2 * Real.pi) :=
    shift_per_int hθ_per
  let N : Set ℝ := (⋃ m : ℤ, {a + (m : ℝ) * (2 * Real.pi),
      s₁ + (m : ℝ) * (2 * Real.pi), s₂ + (m : ℝ) * (2 * Real.pi)}) ∪ Eᶜ
  have hN_vol : volume N = 0 := by
    refine measure_union_null ?_ (ae_iff.mp hE_ae)
    refine measure_iUnion_null fun m ↦ ?_
    exact (Set.toFinite _).measure_zero volume
  have hN_ae : ∀ᵐ x : ℝ, x ∉ N := ae_iff.mpr (by simpa using hN_vol)
  filter_upwards [hN_ae] with x hxN
  have hxE : x ∈ E := by
    by_contra hnot
    exact hxN (Or.inr hnot)
  obtain ⟨m, hm⟩ := exists_shift_mem_Ico' (a := a) x
  let y := x + (m : ℝ) * (2 * Real.pi)
  have hyE : y ∈ E := hE_per x m hxE
  have hy_ne_a : y ≠ a := fun h ↦ hxN (Or.inl (Set.mem_iUnion.mpr ⟨-m, Or.inl (by
    dsimp only [y] at h; push_cast; linarith)⟩))
  have hy_ne_s₁ : y ≠ s₁ := fun h ↦ hxN (Or.inl (Set.mem_iUnion.mpr ⟨-m, Or.inr (Or.inl (by
    dsimp only [y] at h; push_cast; linarith))⟩))
  have hy_ne_s₂ : y ≠ s₂ := fun h ↦ hxN (Or.inl (Set.mem_iUnion.mpr ⟨-m, Or.inr (Or.inr
    (Set.mem_singleton_iff.mpr (by dsimp only [y] at h; push_cast; linarith)))⟩))
  have hy_ioo : y ∈ Set.Ioo a (a + 2 * Real.pi) :=
    ⟨lt_of_le_of_ne hm.1 hy_ne_a.symm, hm.2⟩
  have h_eq_y : Complex.unitCircleParam (θ y) = f y := by
    rw [hθ_Ico y hm]
    dsimp only [θ₀]
    by_cases h1 : y < s₁
    · rw [ite_eq_left h1, hα₁]
      have hy_not : y ∉ S₂ := fun hmem ↦ (not_le_of_gt h1) (csInf_le hS₂_bddLo hmem)
      rcases hval y hyE with hw1 | hw2
      · exact hw1.symm
      · exact False.elim (hy_not ⟨⟨hyE, hy_ioo⟩, hw2⟩)
    · have hs₁_lt_y : s₁ < y := lt_of_le_of_ne (not_lt.mp h1) hy_ne_s₁.symm
      by_cases h2 : y ≤ s₂
      · have hy_lt_s₂ : y < s₂ := lt_of_le_of_ne h2 hy_ne_s₂
        rw [ite_eq_right h1, ite_eq_left h2, hα₂]
        exact (hf_mid y ⟨⟨hs₁_lt_y, hy_lt_s₂⟩, hyE⟩).symm
      · have hs₂_lt_y : s₂ < y := not_le.mp h2
        rw [ite_eq_right h1, ite_eq_right h2,
          show α₁ + 2 * Real.pi = α₁ + (1 : ℤ) * (2 * Real.pi) by push_cast; ring,
          unitCircleParam_add_int_mul_two_pi', hα₁]
        have hy_not : y ∉ S₂ := fun hmem ↦ (not_le_of_gt hs₂_lt_y) (le_csSup hS₂_bddHi hmem)
        rcases hval y hyE with hw1 | hw2
        · exact hw1.symm
        · exact False.elim (hy_not ⟨⟨hyE, hy_ioo⟩, hw2⟩)
  have hLHS : Complex.unitCircleParam (θ x) = Complex.unitCircleParam (θ y) := by
    dsimp only [y]
    rw [hθ_per_int, unitCircleParam_add_int_mul_two_pi']
  have hRHS : f x = f y := (periodic_add_int_mul' hf_per x m).symm
  exact hLHS.trans (h_eq_y.trans hRHS.symm)

/-! ### General Case with at Least Three Distinct Boundary Values -/

private lemma monotone_lift_of_isStrictCyclicTriple {u : ℂ → ℂ} {f : ℝ → ℂ} {E : Set ℝ}
    (hu_cont : ContinuousOn u Complex.openUnitDisk) (hinj : Set.InjOn u Complex.openUnitDisk)
    (himg : u '' Complex.openUnitDisk = Complex.openUnitDisk)
    (hf_per : Function.Periodic f (2 * Real.pi)) (hf_norm : ∀ θ : ℝ, ‖f θ‖ = 1)
    (hE_ae : ∀ᵐ θ : ℝ, θ ∈ E)
    (hE_per : ∀ (θ : ℝ) (k : ℤ), θ ∈ E → θ + (k : ℝ) * (2 * Real.pi) ∈ E)
    (hE : ∀ θ ∈ E, Tendsto (fun r : ℝ ↦ u ((r : ℂ) * Complex.unitCircleParam θ)) (𝓝[<] 1)
      (𝓝 (f θ)))
    {t₀ t₁ t₂ : ℝ} (ht₀ : t₀ ∈ E) (ht₁ : t₁ ∈ E) (ht₂ : t₂ ∈ E)
    (h01 : t₀ < t₁) (h12 : t₁ < t₂) (h20 : t₂ < t₀ + 2 * Real.pi)
    (hcyc : Circle.IsStrictCyclicTriple (toCircle (f t₀) (hf_norm t₀))
      (toCircle (f t₁) (hf_norm t₁)) (toCircle (f t₂) (hf_norm t₂))) :
    ∃ θ : ℝ → ℝ, Monotone θ ∧ (∀ x : ℝ, θ (x + 2 * Real.pi) = θ x + 2 * Real.pi) ∧
      ∀ᵐ x : ℝ, Complex.unitCircleParam (θ x) = f x := by
  let c₀ := toCircle (f t₀) (hf_norm t₀)
  let c₁ := toCircle (f t₁) (hf_norm t₁)
  let c₂ := toCircle (f t₂) (hf_norm t₂)
  have hf01 : f t₀ ≠ f t₁ := fun h ↦ hcyc.ne_one_two (by simp [toCircle, h])
  have hf12 : f t₁ ≠ f t₂ := fun h ↦ hcyc.ne_two_three (by simp [toCircle, h])
  have hf20 : f t₂ ≠ f t₀ := fun h ↦ hcyc.ne_three_one (by simp [toCircle, h])
  have hg1_pos : 0 < Circle.angleDiff c₀ c₁ :=
    (Circle.isStrictCyclicTriple_iff_angleDiff_lt.mp hcyc).1
  have hg12_lt : Circle.angleDiff c₀ c₁ < Circle.angleDiff c₀ c₂ :=
    (Circle.isStrictCyclicTriple_iff_angleDiff_lt.mp hcyc).2
  have hmem_lt_or_gt : ∀ {x : ℝ}, x ∈ E → x ∈ Set.Ico t₀ (t₀ + 2 * Real.pi) →
      f x = f t₀ → x < t₁ ∨ t₂ < x := by
    intro x hxE hx_ico hfx0
    rcases eq_or_lt_of_le hx_ico.1 with rfl | ht0_lt_x
    · exact Or.inl h01
    · by_contra! hbetween
      have hx_ne_t₁ : x ≠ t₁ := fun h ↦ hf01 (hfx0.symm.trans (h ▸ rfl))
      have hx_ne_t₂ : x ≠ t₂ := fun h ↦ hf20 (h ▸ hfx0)
      have ht₁_lt_x : t₁ < x := lt_of_le_of_ne hbetween.1 hx_ne_t₁.symm
      have hx_lt_t₂ : x < t₂ := lt_of_le_of_ne hbetween.2 hx_ne_t₂
      have hconst := interval_constancy_of_eq hu_cont hinj himg hf_norm hE ht₀ hxE
        ht0_lt_x hx_ico.2 hfx0.symm
      rcases hconst with hL | hR
      · exact hf01 (hL t₁ ⟨⟨h01, ht₁_lt_x⟩, ht₁⟩).symm
      · exact hf20 (hR t₂ ⟨⟨hx_lt_t₂, h20⟩, ht₂⟩)
  let rawAngle : ℝ → ℝ := fun x ↦
    if f x = f t₀ then (if t₂ < x then 2 * Real.pi else 0)
    else Circle.angleDiff c₀ (toCircle (f x) (hf_norm x))
  have hraw_bounds : ∀ x : ℝ, 0 ≤ rawAngle x ∧ rawAngle x ≤ 2 * Real.pi := by
    intro x
    dsimp only [rawAngle]
    split_ifs
    · exact ⟨by positivity, le_rfl⟩
    · exact ⟨le_rfl, Real.two_pi_pos.le⟩
    · exact ⟨Circle.angleDiff_nonneg _ _, (Circle.angleDiff_lt_two_pi _ _).le⟩
  have hsep_rule : ∀ {p q r s : ℝ}, p ∈ E → q ∈ E → r ∈ E → s ∈ E →
      Circle.Separates (toCircle (f p) (hf_norm p)) (toCircle (f q) (hf_norm q))
        (toCircle (f r) (hf_norm r)) (toCircle (f s) (hf_norm s)) →
      TauCeti.CurveSeparates (sphere (0 : ℂ) 1)
        (Complex.unitCircleParam p) (Complex.unitCircleParam q)
        (Complex.unitCircleParam r) (Complex.unitCircleParam s) := by
    intro p q r s hp hq hr hs hSepC
    by_contra hnot
    have hfpq : f p ≠ f q := fun h ↦ hSepC.ne_left (by simp [toCircle, h])
    have hfpr : f p ≠ f r := fun h ↦ hSepC.notMem_pair_left (by simp [toCircle, h])
    have hfps : f p ≠ f s := fun h ↦ hSepC.notMem_pair_right (by simp [toCircle, h])
    have hfqr : f q ≠ f r := fun h ↦ hSepC.notMem_pair_left (by simp [toCircle, h])
    have hfqs : f q ≠ f s := fun h ↦ hSepC.notMem_pair_right (by simp [toCircle, h])
    have hfrs : f r ≠ f s := fun h ↦ hSepC.ne_right (by simp [toCircle, h])
    have hnot_bd := not_curveSeparates_boundary_of_not_curveSeparates hu_cont hinj himg hf_per
      (hE p hp) (hE q hq) (hE r hr) (hE s hs) hfpq hfpr hfps hfqr hfqs hfrs hnot
    exact hnot_bd ((curveSeparates_sphere_iff_circleSeparates (hf_norm p) (hf_norm q)
      (hf_norm r) (hf_norm s)).mpr hSepC)
  have hconst_contra : ∀ {u v mid : ℝ}, u ∈ E → v ∈ E → mid ∈ E →
      u ∈ Set.Ioo t₀ (t₀ + 2 * Real.pi) → v ∈ Set.Ioo t₀ (t₀ + 2 * Real.pi) →
      u < v → mid ∈ Set.Ioo u v → f u = f v → f mid ≠ f u → f t₀ ≠ f u → False := by
    intro u v mid hu hv hmid hu_ioo hv_ioo huv hmid_in heq hne_mid hne_0
    have hvu : v < u + 2 * Real.pi := hv_ioo.2.trans (by linarith [hu_ioo.1])
    rcases interval_constancy_of_eq hu_cont hinj himg hf_norm hE hu hv huv hvu heq with hL | hR
    · exact hne_mid (hL mid ⟨hmid_in, hmid⟩)
    · have ht₀_2pi_E : t₀ + 2 * Real.pi ∈ E := by simpa using hE_per t₀ 1 ht₀
      have ht₀_eq : f (t₀ + 2 * Real.pi) = f u :=
        hR (t₀ + 2 * Real.pi) ⟨⟨hv_ioo.2, by linarith [hu_ioo.1]⟩, ht₀_2pi_E⟩
      rw [hf_per t₀] at ht₀_eq
      exact hne_0 ht₀_eq
  have hraw_mono : MonotoneOn rawAngle (E ∩ Set.Ico t₀ (t₀ + 2 * Real.pi)) := by
    intro x hx y hy hxy
    rcases eq_or_lt_of_le hxy with rfl | hlt
    · exact le_rfl
    have hxE := hx.1
    have hyE := hy.1
    have hxI := hx.2
    have hyI := hy.2
    by_cases hfx0 : f x = f t₀
    · by_cases hfy0 : f y = f t₀
      · dsimp only [rawAngle]
        rw [ite_eq_left hfx0, ite_eq_left hfy0]
        rcases hmem_lt_or_gt hxE hxI hfx0 with hx1 | hx2
        · split_ifs <;> linarith [Real.two_pi_pos]
        · have hy2 : t₂ < y := hx2.trans hlt
          rw [ite_eq_left hx2, ite_eq_left hy2]
      · dsimp only [rawAngle]
        rw [ite_eq_left hfx0, ite_eq_right hfy0]
        rcases hmem_lt_or_gt hxE hxI hfx0 with hx1 | hx2
        · have hnot : ¬ t₂ < x := by linarith
          rw [ite_eq_right hnot]
          exact Circle.angleDiff_nonneg _ _
        · exfalso
          have hx_not_t₀ : t₀ < x := h01.trans (h12.trans hx2)
          rcases interval_constancy_of_eq hu_cont hinj himg hf_norm hE ht₀ hxE
              hx_not_t₀ hxI.2 hfx0.symm with hL | hR
          · exact hf01 (hL t₁ ⟨⟨h01, h12.trans hx2⟩, ht₁⟩).symm
          · exact hfy0 (hR y ⟨⟨hlt, hyI.2⟩, hyE⟩)
    · by_cases hfy0 : f y = f t₀
      · dsimp only [rawAngle]
        rw [ite_eq_right hfx0, ite_eq_left hfy0]
        rcases hmem_lt_or_gt hyE hyI hfy0 with hy1 | hy2
        · exfalso
          have ht0_x : t₀ < x := lt_of_le_of_ne hxI.1 fun h ↦ hfx0 (h ▸ rfl)
          rcases interval_constancy_of_eq hu_cont hinj himg hf_norm hE ht₀ hyE
              (ht0_x.trans hlt) hyI.2 hfy0.symm with hL | hR
          · exact hfx0 (hL x ⟨⟨ht0_x, hlt⟩, hxE⟩)
          · exact hf01 (hR t₁ ⟨⟨hy1, h12.trans h20⟩, ht₁⟩).symm
        · rw [ite_eq_left hy2]
          exact (Circle.angleDiff_lt_two_pi _ _).le
      · have hx_ioo : x ∈ Set.Ioo t₀ (t₀ + 2 * Real.pi) :=
          ⟨lt_of_le_of_ne hxI.1 fun h ↦ hfx0 (h ▸ rfl), hxI.2⟩
        have hy_ioo : y ∈ Set.Ioo t₀ (t₀ + 2 * Real.pi) := ⟨hx_ioo.1.trans hlt, hyI.2⟩
        let ang : ℝ → ℝ := fun u ↦ Circle.angleDiff c₀ (toCircle (f u) (hf_norm u))
        have hang_ne : ∀ {u v : ℝ}, ang u < ang v → u ≠ v :=
          fun h huv ↦ h.ne (by subst huv; rfl)
        have hgx_pos : 0 < ang x := Circle.angleDiff_pos fun h ↦
          hfx0 (toCircle_inj (hf_norm x) (hf_norm t₀) h.symm)
        have hgy_pos : 0 < ang y := Circle.angleDiff_pos fun h ↦
          hfy0 (toCircle_inj (hf_norm y) (hf_norm t₀) h.symm)
        dsimp only [rawAngle]
        rw [ite_eq_right hfx0, ite_eq_right hfy0]
        by_cases hfxy : f x = f y
        · simp [toCircle, hfxy]
        · by_contra! hlt_g
          have hlt_ang : ang y < ang x := hlt_g
          have hsep_order : ∀ {b u v : ℝ}, b ∈ E → u ∈ E → v ∈ E →
              b ∈ Set.Ioo t₀ (t₀ + 2 * Real.pi) → u ∈ Set.Ioo t₀ (t₀ + 2 * Real.pi) →
              v ∈ Set.Ioo t₀ (t₀ + 2 * Real.pi) → 0 < ang u → ang u < ang b → ang b < ang v →
              (u ∈ Set.Ioo t₀ b ∧ v ∈ Set.Ioo b (t₀ + 2 * Real.pi)) ∨
                (v ∈ Set.Ioo t₀ b ∧ u ∈ Set.Ioo b (t₀ + 2 * Real.pi)) := by
            intro b u v hb hu hv hb_ioo hu_ioo hv_ioo hu_pos hub hbv
            have hS := hsep_rule ht₀ hb hu hv
              (circle_separates_of_angleDiff_lt hu_pos hub hbv)
            exact (curveSeparates_sphere_unitCircleParam_iff hb_ioo.1 hb_ioo.2
              hu_ioo hv_ioo (hang_ne hub) (hang_ne hbv).symm).mp hS
          have ht₁_ioo : t₁ ∈ Set.Ioo t₀ (t₀ + 2 * Real.pi) := ⟨h01, h12.trans h20⟩
          have ht₂_ioo : t₂ ∈ Set.Ioo t₀ (t₀ + 2 * Real.pi) := ⟨h01.trans h12, h20⟩
          have hang_t₁ : ang t₁ = Circle.angleDiff c₀ c₁ := rfl
          have hang_t₂ : ang t₂ = Circle.angleDiff c₀ c₂ := rfl
          rw [← hang_t₁] at hg1_pos hg12_lt
          rw [← hang_t₂] at hg12_lt
          rcases lt_trichotomy (ang t₁) (ang y) with hg1_lt_y | hg1_eq_y | hgy_lt_1
          · rcases lt_trichotomy (ang t₂) (ang y) with hg2_lt_y | hg2_eq_y | hgy_lt_2
            · have hS1 := hsep_order ht₂ ht₁ hxE ht₂_ioo ht₁_ioo hx_ioo
                hg1_pos hg12_lt (hg2_lt_y.trans hlt_ang)
              have ht₂_lt_x : t₂ < x := by
                rcases hS1 with ⟨_, hx_in⟩ | ⟨hx_in, ht1_in⟩
                · exact hx_in.1
                · linarith [ht1_in.1, h12]
              have hS2 := hsep_order hyE ht₂ hxE hy_ioo ht₂_ioo hx_ioo
                (hg1_pos.trans hg12_lt) hg2_lt_y hlt_ang
              rcases hS2 with ⟨_, hx_in⟩ | ⟨hx_in, ht2_in⟩
              · linarith [hx_in.1, hlt]
              · linarith [hx_in.2, ht2_in.1, ht₂_lt_x]
            · have hf_t₂y : f t₂ = f y :=
                toCircle_inj (hf_norm t₂) (hf_norm y) (eq_of_angleDiff_eq hg2_eq_y)
              have hS1 := hsep_order ht₂ ht₁ hxE ht₂_ioo ht₁_ioo hx_ioo
                hg1_pos hg12_lt (hg2_eq_y ▸ hlt_ang)
              have ht₂_lt_x : t₂ < x := by
                rcases hS1 with ⟨_, hx_in⟩ | ⟨hx_in, ht1_in⟩
                · exact hx_in.1
                · linarith [ht1_in.1, h12]
              exact hconst_contra ht₂ hyE hxE ht₂_ioo hy_ioo (ht₂_lt_x.trans hlt)
                ⟨ht₂_lt_x, hlt⟩ hf_t₂y (by rw [hf_t₂y]; exact hfxy) hf20.symm
            · have hS1 := hsep_order hyE ht₁ ht₂ hy_ioo ht₁_ioo ht₂_ioo
                hg1_pos hg1_lt_y hgy_lt_2
              have ht₁_lt_y : t₁ < y := by
                rcases hS1 with ⟨ht1_in, _⟩ | ⟨ht2_in, ht1_in⟩
                · exact ht1_in.2
                · linarith [ht2_in.2, ht1_in.1, h12]
              have hS2 := hsep_order hyE ht₁ hxE hy_ioo ht₁_ioo hx_ioo
                hg1_pos hg1_lt_y hlt_ang
              rcases hS2 with ⟨_, hx_in⟩ | ⟨hx_in, ht1_in⟩
              · linarith [hx_in.1, hlt]
              · linarith [hx_in.2, ht1_in.1, ht₁_lt_y]
          · have hf_t₁y : f t₁ = f y :=
              toCircle_inj (hf_norm t₁) (hf_norm y) (eq_of_angleDiff_eq hg1_eq_y)
            rcases lt_trichotomy (ang x) (ang t₂) with hgx_lt_2 | hgx_eq_2 | hg2_lt_x
            · have hS1 := hsep_order hxE ht₁ ht₂ hx_ioo ht₁_ioo ht₂_ioo
                hg1_pos (hg1_eq_y ▸ hlt_ang) hgx_lt_2
              have ht₁_lt_x : t₁ < x := by
                rcases hS1 with ⟨ht1_in, _⟩ | ⟨ht2_in, ht1_in⟩
                · exact ht1_in.2
                · linarith [ht2_in.2, ht1_in.1, h12]
              exact hconst_contra ht₁ hyE hxE ht₁_ioo hy_ioo (ht₁_lt_x.trans hlt)
                ⟨ht₁_lt_x, hlt⟩ hf_t₁y (by rw [hf_t₁y]; exact hfxy) hf01
            · have hf_t₂x : f t₂ = f x :=
                toCircle_inj (hf_norm t₂) (hf_norm x) (eq_of_angleDiff_eq hgx_eq_2.symm)
              rcases lt_or_ge x t₂ with hxt₂ | ht₂x
              · rcases lt_or_gt_of_ne (show x ≠ t₁ from fun h ↦
                    hfxy (h ▸ hf_t₁y)) with hxt₁ | ht₁x
                · exact hconst_contra hxE ht₂ ht₁ hx_ioo ht₂_ioo hxt₂ ⟨hxt₁, h12⟩
                    hf_t₂x.symm (by rw [← hf_t₂x]; exact hf12) (Ne.symm hfx0)
                · exact hconst_contra ht₁ hyE hxE ht₁_ioo hy_ioo (ht₁x.trans hlt)
                    ⟨ht₁x, hlt⟩ hf_t₁y (by rw [hf_t₁y]; exact hfxy) hf01
              · exact hconst_contra ht₁ hyE ht₂ ht₁_ioo hy_ioo (h12.trans (ht₂x.trans_lt hlt))
                  ⟨h12, ht₂x.trans_lt hlt⟩ hf_t₁y hf12.symm hf01
            · have hS1 := hsep_order ht₂ ht₁ hxE ht₂_ioo ht₁_ioo hx_ioo
                hg1_pos hg12_lt hg2_lt_x
              have ht₂_lt_x : t₂ < x := by
                rcases hS1 with ⟨_, hx_in⟩ | ⟨hx_in, ht1_in⟩
                · exact hx_in.1
                · linarith [ht1_in.1, h12]
              exact hconst_contra ht₁ hyE ht₂ ht₁_ioo hy_ioo (h12.trans (ht₂_lt_x.trans hlt))
                ⟨h12, ht₂_lt_x.trans hlt⟩ hf_t₁y hf12.symm hf01
          · have hS0 := hsep_order ht₁ hyE ht₂ ht₁_ioo hy_ioo ht₂_ioo
              hgy_pos hgy_lt_1 hg12_lt
            have hy_lt_t₁ : y < t₁ := by
              rcases hS0 with ⟨hy_in, _⟩ | ⟨ht2_in, hy_in⟩
              · exact hy_in.2
              · linarith [ht2_in.2, hy_in.1, h12]
            rcases lt_trichotomy (ang x) (ang t₁) with hgx_lt_1 | hgx_eq_1 | hg1_lt_x
            · have hS1 := hsep_order hxE hyE ht₁ hx_ioo hy_ioo ht₁_ioo
                hgy_pos hlt_ang hgx_lt_1
              rcases hS1 with ⟨hy_in, _⟩ | ⟨ht1_in, _⟩
              · linarith [hy_in.2, hlt]
              · linarith [ht1_in.2, hlt, hy_lt_t₁]
            · have hf_xt₁ : f x = f t₁ :=
                toCircle_inj (hf_norm x) (hf_norm t₁) (eq_of_angleDiff_eq hgx_eq_1)
              exact hconst_contra hxE ht₁ hyE hx_ioo ht₁_ioo (hlt.trans hy_lt_t₁)
                ⟨hlt, hy_lt_t₁⟩ hf_xt₁ (Ne.symm hfxy) (Ne.symm hfx0)
            · have hS1 := hsep_order ht₁ hyE hxE ht₁_ioo hy_ioo hx_ioo
                hgy_pos hgy_lt_1 hg1_lt_x
              rcases hS1 with ⟨hy_in, hx_in⟩ | ⟨hx_in, hy_in⟩
              · linarith [hx_in.1, hlt, hy_lt_t₁]
              · linarith [hy_in.1, hy_lt_t₁]
  let g₀ : ℝ → ℝ := fun x ↦ sSup (rawAngle '' (E ∩ Set.Icc t₀ x))
  have hg₀_eq : ∀ x ∈ E ∩ Set.Ico t₀ (t₀ + 2 * Real.pi), g₀ x = rawAngle x := by
    intro x hx
    have hne : (rawAngle '' (E ∩ Set.Icc t₀ x)).Nonempty :=
      ⟨rawAngle x, x, ⟨hx.1, ⟨hx.2.1, le_rfl⟩⟩, rfl⟩
    refine le_antisymm ?_ ?_
    · refine csSup_le hne ?_
      rintro _ ⟨z, hz, rfl⟩
      exact hraw_mono ⟨hz.1, ⟨hz.2.1, hz.2.2.trans_lt hx.2.2⟩⟩ hx hz.2.2
    · exact le_csSup ⟨2 * Real.pi, fun _ ⟨z, _, hz⟩ ↦ hz ▸ (hraw_bounds z).2⟩
        ⟨x, ⟨hx.1, ⟨hx.2.1, le_rfl⟩⟩, rfl⟩
  have hg₀_mono : MonotoneOn g₀ (Set.Ico t₀ (t₀ + 2 * Real.pi)) := by
    intro x hx y hy hxy
    have hne : (rawAngle '' (E ∩ Set.Icc t₀ x)).Nonempty :=
      ⟨rawAngle t₀, t₀, ⟨ht₀, ⟨le_rfl, hx.1⟩⟩, rfl⟩
    refine csSup_le_csSup ⟨2 * Real.pi, fun _ ⟨z, _, hz⟩ ↦ hz ▸ (hraw_bounds z).2⟩ hne ?_
    exact Set.image_mono (Set.inter_subset_inter_right _ (Set.Icc_subset_Icc_right hxy))
  have hg₀_lo : ∀ y ∈ Set.Ico t₀ (t₀ + 2 * Real.pi), 0 ≤ g₀ y := by
    intro y hy
    refine le_trans (hraw_bounds t₀).1 (le_csSup
      ⟨2 * Real.pi, fun _ ⟨z, _, hz⟩ ↦ hz ▸ (hraw_bounds z).2⟩
      ⟨t₀, ⟨ht₀, ⟨le_rfl, hy.1⟩⟩, rfl⟩)
  have hg₀_hi : ∀ y ∈ Set.Ico t₀ (t₀ + 2 * Real.pi), g₀ y ≤ 2 * Real.pi := by
    intro y hy
    have hne : (rawAngle '' (E ∩ Set.Icc t₀ y)).Nonempty :=
      ⟨rawAngle t₀, t₀, ⟨ht₀, ⟨le_rfl, hy.1⟩⟩, rfl⟩
    exact csSup_le hne fun _ ⟨z, _, hz⟩ ↦ hz ▸ (hraw_bounds z).2
  obtain ⟨α₀, _, hα₀⟩ := exists_unitCircleParam_eq (hf_norm t₀) 0
  let g₁ : ℝ → ℝ := fun x ↦ α₀ + g₀ x
  obtain ⟨θ, hθ_mono, hθ_per, hθ_Ico⟩ := exists_periodic_monotone_extension (g := g₁)
    (fun x hx y hy hxy ↦ by dsimp only [g₁]; gcongr; exact hg₀_mono hx hy hxy)
    (fun y hy ↦ by dsimp only [g₁]; linarith [hg₀_lo y hy])
    (fun y hy ↦ by dsimp only [g₁]; linarith [hg₀_hi y hy])
  refine ⟨θ, hθ_mono, hθ_per, ?_⟩
  have hθ_per_int : ∀ (x : ℝ) (m : ℤ),
      θ (x + (m : ℝ) * (2 * Real.pi)) = θ x + (m : ℝ) * (2 * Real.pi) :=
    shift_per_int hθ_per
  filter_upwards [hE_ae] with x hxE
  obtain ⟨m, hm⟩ := exists_shift_mem_Ico' (a := t₀) x
  let y := x + (m : ℝ) * (2 * Real.pi)
  have hyE : y ∈ E := hE_per x m hxE
  have hy_eq : Complex.unitCircleParam (θ y) = f y := by
    rw [hθ_Ico y hm]
    dsimp only [g₁]
    rw [hg₀_eq y ⟨hyE, hm⟩]
    dsimp only [rawAngle]
    by_cases hfy0 : f y = f t₀
    · rw [ite_eq_left hfy0, hfy0]
      split_ifs
      · rw [show α₀ + 2 * Real.pi = α₀ + (1 : ℤ) * (2 * Real.pi) by push_cast; ring,
          unitCircleParam_add_int_mul_two_pi', hα₀]
      · simpa using hα₀
    · rw [ite_eq_right hfy0]
      let angY := α₀ + Circle.angleDiff c₀ (toCircle (f y) (hf_norm y))
      have h_exp : Circle.exp angY = toCircle (f y) (hf_norm y) := by
        dsimp only [angY]
        rw [add_comm, Circle.exp_add]
        have hc₀_exp : Circle.exp α₀ = c₀ := by
          rw [← Circle.coe_inj, Circle.coe_exp, mul_comm,
            ← Complex.unitCircleParam_def, hα₀, coe_toCircle]
        rw [hc₀_exp, Circle.exp_angleDiff_mul]
      calc Complex.unitCircleParam angY
          = ((Circle.exp angY : Circle) : ℂ) := by
              rw [Circle.coe_exp, Complex.unitCircleParam_def, mul_comm]
        _ = ((toCircle (f y) (hf_norm y) : Circle) : ℂ) := by rw [h_exp]
        _ = f y := coe_toCircle (f y) (hf_norm y)
  have hLHS : Complex.unitCircleParam (θ x) = Complex.unitCircleParam (θ y) := by
    dsimp only [y]
    rw [hθ_per_int, unitCircleParam_add_int_mul_two_pi']
  have hRHS : f x = f y := (periodic_add_int_mul' hf_per x m).symm
  exact hLHS.trans (hy_eq.trans hRHS.symm)

/-! ### Main Boundary Angle Lifting Theorem -/

/-- Existence of a monotone (or antitone) boundary angle lift $\theta : \mathbb{R} \to \mathbb{R}$
for a univalent $\alpha$-harmonic self-map $u(\mathbb{D}) = \mathbb{D}$, satisfying
$e^{i\theta(x)} = f(x)$ almost everywhere alongside the Fourier coefficient identities (2.7)--(2.8)
and $\theta(x + 2\pi) = \theta(x) \pm 2\pi$. -/
theorem exists_monotone_or_antitone_boundary_lift {α : ℝ} (hα : -1 < α)
    {u : ℂ → ℂ} {c : ℤ → ℂ} (hu : HasAlphaSeries α u c)
    (hinj : Set.InjOn u Complex.openUnitDisk)
    (himg : u '' Complex.openUnitDisk = Complex.openUnitDisk) :
    ∃ (f : ℝ → ℂ) (θ : ℝ → ℝ),
      Function.Periodic f (2 * Real.pi) ∧
      (∀ x : ℝ, ‖f x‖ = 1) ∧
      MemLp f 2 (volume.restrict (Set.Ioc 0 (2 * Real.pi))) ∧
      (∀ k : ℕ, c (k : ℤ) = (2 * Real.pi)⁻¹ *
        ∫ φ in (0 : ℝ)..(2 * Real.pi), Complex.exp (-Complex.I * (k : ℂ) * φ) * f φ) ∧
      (∀ k : ℕ, 1 ≤ k → c (-(k : ℤ)) = (2 * Real.pi)⁻¹ *
        ∫ φ in (0 : ℝ)..(2 * Real.pi),
          (kernelP α k 1 : ℂ)⁻¹ * Complex.exp (Complex.I * (k : ℂ) * φ) * f φ) ∧
      ((Monotone θ ∧ ∀ x : ℝ, θ (x + 2 * Real.pi) = θ x + 2 * Real.pi) ∨
        (Antitone θ ∧ ∀ x : ℝ, θ (x + 2 * Real.pi) = θ x - 2 * Real.pi)) ∧
      (∀ᵐ x : ℝ, Complex.unitCircleParam (θ x) = f x) := by
  obtain ⟨f, hf_per, hf_norm, hf_memLp, hc_pos, hc_neg, _, hpoisson, hrad⟩ :=
    exists_boundaryFunc_of_injOn_image_eq hα hu hinj himg
  have hu_cont : ContinuousOn u Complex.openUnitDisk :=
    (contDiffOn_of_hasAlphaSeries hu).continuousOn
  have hnc := not_ae_const_of_injOn_image_eq hα hinj hpoisson
  let E : Set ℝ :=
    { θ : ℝ | Tendsto (fun r : ℝ ↦ u ((r : ℂ) * Complex.unitCircleParam θ)) (𝓝[<] 1) (𝓝 (f θ)) }
  have hE_ae : ∀ᵐ θ : ℝ, θ ∈ E := hrad
  have hE_per : ∀ (θ : ℝ) (k : ℤ), θ ∈ E → θ + (k : ℝ) * (2 * Real.pi) ∈ E := by
    intro θ k hθ
    change Tendsto (fun r : ℝ ↦ u ((r : ℂ) * Complex.unitCircleParam (θ + (k : ℝ) * (2 * Real.pi))))
      (𝓝[<] 1) (𝓝 (f (θ + (k : ℝ) * (2 * Real.pi))))
    rw [unitCircleParam_add_int_mul_two_pi', periodic_add_int_mul' hf_per]
    exact hθ
  have hE : ∀ θ ∈ E, Tendsto (fun r : ℝ ↦ u ((r : ℂ) * Complex.unitCircleParam θ)) (𝓝[<] 1)
      (𝓝 (f θ)) := fun _ hθ ↦ hθ
  by_cases htwo : ∃ w₁ w₂ : ℂ, w₁ ≠ w₂ ∧ ∀ θ ∈ E, f θ = w₁ ∨ f θ = w₂
  · rcases htwo with ⟨w₁, w₂, hw₁₂, hval⟩
    obtain ⟨θ, hθ_mono, hθ_per, hθ_ae⟩ := monotone_lift_of_two_values hu_cont hinj himg hf_per
      hf_norm hE_ae hE_per hE hw₁₂ hval hnc
    exact ⟨f, θ, hf_per, hf_norm, hf_memLp, hc_pos, hc_neg, Or.inl ⟨hθ_mono, hθ_per⟩, hθ_ae⟩
  · push Not at htwo
    obtain ⟨t₀, ht₀, _⟩ := exists_mem_of_ae_mem_of_lt hE_ae zero_lt_one
    obtain ⟨x₁, hx₁, hfx₁⟩ := exists_mem_ne_of_ae_mem hE_ae hnc (f t₀)
    obtain ⟨x₂, hx₂, hfx₂⟩ := htwo (f t₀) (f x₁) hfx₁.symm
    obtain ⟨k₁, hk₁⟩ := exists_shift_mem_Ico' (a := t₀) x₁
    obtain ⟨k₂, hk₂⟩ := exists_shift_mem_Ico' (a := t₀) x₂
    let y₁ := x₁ + (k₁ : ℝ) * (2 * Real.pi)
    let y₂ := x₂ + (k₂ : ℝ) * (2 * Real.pi)
    have hy₁E : y₁ ∈ E := hE_per x₁ k₁ hx₁
    have hy₂E : y₂ ∈ E := hE_per x₂ k₂ hx₂
    have hfy₁ : f y₁ ≠ f t₀ := by rw [periodic_add_int_mul' hf_per]; exact hfx₁
    have hfy₂0 : f y₂ ≠ f t₀ := by rw [periodic_add_int_mul' hf_per]; exact hfx₂.1
    have hfy₂1 : f y₂ ≠ f y₁ := by
      rw [periodic_add_int_mul' hf_per, periodic_add_int_mul' hf_per]
      exact hfx₂.2
    have h0y₁ : t₀ < y₁ := lt_of_le_of_ne hk₁.1 fun h ↦ hfy₁ (h ▸ rfl)
    have h0y₂ : t₀ < y₂ := lt_of_le_of_ne hk₂.1 fun h ↦ hfy₂0 (h ▸ rfl)
    have hy₁₂_ne : y₁ ≠ y₂ := fun h ↦ hfy₂1 (h ▸ rfl)
    have htriple : ∃ t₁ t₂ : ℝ, t₁ ∈ E ∧ t₂ ∈ E ∧ t₀ < t₁ ∧ t₁ < t₂ ∧ t₂ < t₀ + 2 * Real.pi ∧
        f t₀ ≠ f t₁ ∧ f t₁ ≠ f t₂ ∧ f t₂ ≠ f t₀ := by
      rcases lt_or_gt_of_ne hy₁₂_ne with h | h
      · exact ⟨y₁, y₂, hy₁E, hy₂E, h0y₁, h, hk₂.2, hfy₁.symm, hfy₂1.symm, hfy₂0⟩
      · exact ⟨y₂, y₁, hy₂E, hy₁E, h0y₂, h, hk₁.2, hfy₂0.symm, hfy₂1, hfy₁⟩
    rcases htriple with ⟨t₁, t₂, ht₁, ht₂, h01, h12, h20, hf01, hf12, hf20⟩
    let c₀ := toCircle (f t₀) (hf_norm t₀)
    let c₁ := toCircle (f t₁) (hf_norm t₁)
    let c₂ := toCircle (f t₂) (hf_norm t₂)
    have hc01 : c₀ ≠ c₁ := fun h ↦ hf01 (toCircle_inj (hf_norm t₀) (hf_norm t₁) h)
    have hc12 : c₁ ≠ c₂ := fun h ↦ hf12 (toCircle_inj (hf_norm t₁) (hf_norm t₂) h)
    have hc20 : c₂ ≠ c₀ := fun h ↦ hf20 (toCircle_inj (hf_norm t₂) (hf_norm t₀) h)
    rcases Circle.isStrictCyclicTriple_or_swap_of_ne hc01 hc12 hc20 with hcyc | hcyc_rev
    · obtain ⟨θ, hθ_mono, hθ_per, hθ_ae⟩ := monotone_lift_of_isStrictCyclicTriple
        hu_cont hinj himg hf_per hf_norm hE_ae hE_per hE ht₀ ht₁ ht₂ h01 h12 h20 hcyc
      exact ⟨f, θ, hf_per, hf_norm, hf_memLp, hc_pos, hc_neg, Or.inl ⟨hθ_mono, hθ_per⟩, hθ_ae⟩
    · let u' : ℂ → ℂ := fun z ↦ star (u z)
      let f' : ℝ → ℂ := fun x ↦ star (f x)
      have hu'_cont : ContinuousOn u' Complex.openUnitDisk :=
        continuous_star.comp_continuousOn hu_cont
      have hu'_inj : Set.InjOn u' Complex.openUnitDisk :=
        fun z₁ hz₁ z₂ hz₂ h ↦ hinj hz₁ hz₂ (star_injective h)
      have hu'_img : u' '' Complex.openUnitDisk = Complex.openUnitDisk := by
        ext w
        constructor
        · rintro ⟨z, hz, rfl⟩
          have huz : u z ∈ Complex.openUnitDisk := himg ▸ Set.mem_image_of_mem u hz
          simpa [u', Complex.mem_openUnitDisk_iff] using huz
        · intro hw
          have hstar_w : star w ∈ Complex.openUnitDisk := by
            simpa [Complex.mem_openUnitDisk_iff] using hw
          obtain ⟨z, hz, hzu⟩ := himg ▸ hstar_w
          exact ⟨z, hz, by simp [u', hzu]⟩
      have hf'_per : Function.Periodic f' (2 * Real.pi) := fun x ↦ by
        dsimp only [f']
        rw [hf_per x]
      have hf'_norm : ∀ x : ℝ, ‖f' x‖ = 1 := fun x ↦ by
        simp [f', hf_norm x]
      have hE' : ∀ x ∈ E, Tendsto (fun r : ℝ ↦ u' ((r : ℂ) * Complex.unitCircleParam x))
          (𝓝[<] 1) (𝓝 (f' x)) := fun x hx ↦
        (continuous_star.tendsto (f x)).comp (hE x hx)
      have hcyc' : Circle.IsStrictCyclicTriple (toCircle (f' t₀) (hf'_norm t₀))
          (toCircle (f' t₁) (hf'_norm t₁)) (toCircle (f' t₂) (hf'_norm t₂)) := by
        dsimp only [f']
        rw [toCircle_star _ (hf_norm t₀), toCircle_star _ (hf_norm t₁),
          toCircle_star _ (hf_norm t₂), Circle.isStrictCyclicTriple_inv]
        exact hcyc_rev.rotate
      obtain ⟨θ', hθ'_mono, hθ'_per, hθ'_ae⟩ := monotone_lift_of_isStrictCyclicTriple
        hu'_cont hu'_inj hu'_img hf'_per hf'_norm hE_ae hE_per hE' ht₀ ht₁ ht₂ h01 h12 h20 hcyc'
      let θ : ℝ → ℝ := fun x ↦ -θ' x
      have hθ_anti : Antitone θ := hθ'_mono.neg
      have hθ_per : ∀ x : ℝ, θ (x + 2 * Real.pi) = θ x - 2 * Real.pi := fun x ↦ by
        dsimp only [θ]
        rw [hθ'_per x]
        ring
      have hθ_ae : ∀ᵐ x : ℝ, Complex.unitCircleParam (θ x) = f x := by
        filter_upwards [hθ'_ae] with x hx
        dsimp only [θ]
        rw [← Complex.star_unitCircleParam, hx]
        exact star_star (f x)
      exact ⟨f, θ, hf_per, hf_norm, hf_memLp, hc_pos, hc_neg, Or.inr ⟨hθ_anti, hθ_per⟩, hθ_ae⟩

end Papers.arxiv_2401_10434
