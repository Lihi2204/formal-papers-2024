module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Luis Daniel Abreu, Franz Luef, and Mohammed Ziyat, "Beurling density theorems for sampling and
interpolation on the flat cylinder", arXiv:2412.21094 (v2), https://arxiv.org/abs/2412.21094
(DOI: 10.1016/j.bulsci.2026.103892). Original paper copyright (c) 2024-2025 the authors,
licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
original authors is implied. See README.md. -/

public import Papers.arxiv_2412_21094.WeakLimits

import Mathlib.Analysis.Fourier.AddCircle
import Mathlib.Analysis.Normed.Group.Tannery

/-!
# `F_{\infty,\nu}^\alpha` Fourier Decay, Cesàro Approximation, and Weak-Limit Converse

Formalization of Section 3.1 (`L758`–`L820`, converse of Lemma 2) of `arXiv:2412.21094v2`:
1. Arbitrary-parameter Weyl invariance `isCylinderFockInfSamplingSet_nu_iff`.
2. Fourier-Fock mode decay `norm_fockInfCoeff_le`, quantitative Cesàro finite-mode approximation
   `exists_cesaro_fockMode_approx`, and shifted Gaussian tail estimates.
3. Converse of Lemma 2 (`\label{samp-weak-uniqueness}`, `L758`–`L820`):
   `IsCylinderWeakLimitSet.isCylinderFockInfUniquenessSet_of_isCylinderFockInfSamplingSet`.

## Formalization notes

None in the statements proved in this module.
-/

public noncomputable section

open Complex MeasureTheory Set Filter Topology InnerProductSpace
open scoped ENNReal NNReal Real ComplexConjugate lp

namespace Papers.arxiv_2412_21094

private abbrev rExp := Real.exp
private abbrev cExp := Complex.exp
private abbrev fMode (α ν : ℝ) (j : ℤ) (z : ℂ) : ℂ :=
  cExp (((α / 2 : ℝ) : ℂ) * z ^ 2 + 2 * π * I * ((j : ℂ) + (ν : ℂ)) * z)
private abbrev wgt (α : ℝ) (z : ℂ) : ℝ := rExp (-(α / 2) * ‖z‖ ^ 2)

private lemma one_sub_exp_neg_pos {x : ℝ} (hx : 0 < x) : 0 < 1 - rExp (-x) :=
  sub_pos.mpr (Real.exp_lt_one_iff.mpr (neg_lt_zero.mpr hx))

private lemma norm_ofReal_nn {c : ℝ} (hc : 0 ≤ c) : ‖(c : ℂ)‖ = c := by
  rw [Complex.norm_real, Real.norm_of_nonneg hc]

private lemma exp_wt_sq (α a r : ℝ) : (a * rExp (-(α / 2) * r)) ^ 2 = a ^ 2 * rExp (-α * r) := by
  rw [mul_pow, ← Real.exp_nat_mul, Nat.cast_ofNat]; congr 2; ring

private lemma c_sq_norm_re_im (x y : ℝ) : ‖(x : ℂ) + (y : ℂ) * I‖ ^ 2 = x ^ 2 + y ^ 2 := by
  rw [Complex.sq_norm, normSq_apply]; simp [sq]

/-- Geometric tail bound `∑ q ∈ S, exp (-c * (|q| - B - 1)) ≤ 2 / (1 - exp (-c))` when
`B < |q|` for every `q ∈ S`. -/
theorem sum_int_abs_gt_exp_le {c : ℝ} (hc : 0 < c) (B : ℤ) (S : Finset ℤ)
    (hS : ∀ q ∈ S, B < |q|) :
    ∑ q ∈ S, Real.exp (-c * (((|q| - B - 1 : ℤ) : ℝ))) ≤ 2 / (1 - Real.exp (-c)) := by
  classical
  have hg : Summable (fun n : ℕ ↦ (rExp (-c)) ^ n) :=
    summable_geometric_of_lt_one (Real.exp_pos _).le (Real.exp_lt_one_iff.mpr (neg_lt_zero.mpr hc))
  have hs : ∀ (sgn : ℤ → Prop) [DecidablePred sgn],
      (∀ a b, sgn a → sgn b → |a| = |b| → a = b) →
      ∑ q ∈ S.filter sgn, rExp (-c * (((|q| - B - 1 : ℤ) : ℝ))) ≤ (1 - rExp (-c))⁻¹ := by
    intro sgn _ hsgn
    have hinj : Set.InjOn (fun q ↦ (|q| - B - 1).toNat) (S.filter sgn) := fun a ha b hb h ↦
      hsgn a b (Finset.mem_filter.mp ha).2 (Finset.mem_filter.mp hb).2 <| by
        have := hS a (Finset.mem_filter.mp ha).1; have := hS b (Finset.mem_filter.mp hb).1
        dsimp at h; omega
    have hcongr : ∀ q ∈ S.filter sgn,
        rExp (-c * (((|q| - B - 1 : ℤ) : ℝ))) = (rExp (-c)) ^ (|q| - B - 1).toNat := fun q hq ↦ by
      have := hS q (Finset.mem_filter.mp hq).1
      rw [← Real.exp_nat_mul, mul_comm]; congr 2
      exact_mod_cast (by omega : ((|q| - B - 1 : ℤ) : ℤ) = ((|q| - B - 1).toNat : ℤ))
    rw [Finset.sum_congr rfl hcongr, ← Finset.sum_image hinj]
    exact (hg.sum_le_tsum _ fun _ _ ↦ by positivity).trans_eq (tsum_geometric_of_lt_one
      (Real.exp_pos _).le (Real.exp_lt_one_iff.mpr (neg_lt_zero.mpr hc)))
  have h1 := hs (0 ≤ ·) fun a b ha hb h ↦ by
    rw [abs_of_nonneg ha, abs_of_nonneg hb] at h; exact h
  have h2 := hs (fun q ↦ ¬ 0 ≤ q) fun a b ha hb h ↦ by
    rw [abs_of_neg (not_le.mp ha), abs_of_neg (not_le.mp hb)] at h; omega
  rw [← Finset.sum_filter_add_sum_filter_not S (0 ≤ ·), div_eq_mul_inv]; linarith

/-! ### 1. Parameter Invariance and General Weyl-Shift Covariance -/

private lemma reduceStrip_reduceStrip_add (z w₁ w₂ : ℂ) :
    reduceStrip (reduceStrip (z + w₁) + w₂) = reduceStrip (z + (w₁ + w₂)) := by
  have h1 : reduceStrip (z + w₁) + w₂ = (z + (w₁ + w₂)) + ((-⌊(z + w₁).re⌋ : ℤ) : ℂ) := by
    rw [reduceStrip_def]; push_cast; ring
  rw [h1, reduceStrip_add_int]

/-- Composition law for modulo-`1` strip shifts. -/
theorem reduceStripShift_reduceStripShift (w₁ w₂ : ℂ) (Z : Set ℂ) :
    reduceStripShift w₂ (reduceStripShift w₁ Z) = reduceStripShift (w₁ + w₂) Z := by
  simp only [reduceStripShift_def]; ext ζ; simp only [mem_image]
  exact ⟨fun ⟨_, ⟨z, hz, rfl⟩, h⟩ ↦ ⟨z, hz, (reduceStrip_reduceStrip_add z w₁ w₂).symm.trans h⟩,
    fun ⟨z, hz, h⟩ ↦ ⟨reduceStrip (z + w₁), ⟨z, hz, rfl⟩,
      (reduceStrip_reduceStrip_add z w₁ w₂).trans h⟩⟩

/-- Subtracting a purely imaginary shift `w` maps `Z ⊆ cylinderStrip` injectively in
`cylinderStrip`. -/
theorem reduceStripShift_eq_image_sub {Z : Set ℂ} (hZ : Z ⊆ cylinderStrip)
    {w : ℂ} (hw_re : w.re = 0) :
    reduceStripShift (-w) Z = (fun z : ℂ ↦ z - w) '' Z := by
  ext ζ; simp only [reduceStripShift_def, mem_image]
  have hm : ∀ z ∈ Z, z + -w ∈ cylinderStrip := fun z hz ↦
    mem_cylinderStrip_iff.mpr (by simpa [hw_re] using mem_cylinderStrip_iff.mp (hZ hz))
  refine ⟨fun ⟨z, hz, h⟩ ↦ ⟨z, hz, ?_⟩, fun ⟨z, hz, h⟩ ↦ ⟨z, hz, ?_⟩⟩
  · rwa [reduceStrip_eq_self_of_mem (hm z hz), ← sub_eq_add_neg] at h
  · rw [reduceStrip_eq_self_of_mem (hm z hz), ← sub_eq_add_neg]; exact h

/-- Adding a purely imaginary shift `w` maps `Z ⊆ cylinderStrip` inside `cylinderStrip`. -/
theorem reduceStripShift_eq_image_add {Z : Set ℂ} (hZ : Z ⊆ cylinderStrip)
    {w : ℂ} (hw_re : w.re = 0) : reduceStripShift w Z = (fun z : ℂ ↦ z + w) '' Z := by
  simpa [sub_eq_add_neg] using reduceStripShift_eq_image_sub hZ (by simp [hw_re] : (-w).re = 0)

/-- Invariance of `IsCylinderFockInfSamplingSet α ν Z` across arbitrary quasi-periodicity
parameters `ν₁ ν₂ : ℝ` via vertical translation `((ν₁ - ν₂) * π / α) * I`. -/
theorem isCylinderFockInfSamplingSet_nu_iff {α : ℝ} (hα : 0 < α) (ν₁ ν₂ : ℝ) {Z : Set ℂ}
    (hZ_sub : Z ⊆ cylinderStrip) :
    IsCylinderFockInfSamplingSet α ν₁ Z ↔
      IsCylinderFockInfSamplingSet α ν₂
        (Papers.arxiv_2412_21094.reduceStripShift
          ((((ν₁ - ν₂) * Real.pi / α : ℝ) : ℂ) * Complex.I) Z) := by
  let w₁ : ℂ := (((ν₁ - ν₂) * π / α : ℝ) : ℂ) * I; let w₂ : ℂ := ((ν₂ * π / α : ℝ) : ℂ) * I
  have hw_sum : w₁ + w₂ = ((ν₁ * π / α : ℝ) : ℂ) * I := by dsimp [w₁, w₂]; push_cast; ring
  rw [isCylinderFockInfSamplingSet_nuZero_iff hα hZ_sub,
    isCylinderFockInfSamplingSet_nuZero_iff hα (reduceStripShift_subset_cylinderStrip w₁ Z),
    reduceStripShift_reduceStripShift, hw_sum]

/-- Right cancellation of raw Weyl translations by opposite vectors. -/
theorem cylinderWeylRaw_cancel_right (α : ℝ) (w : ℂ) (G : ℂ → ℂ) (z : ℂ) :
    cylinderWeylRaw α w (cylinderWeylRaw α (-w) G) z = G z := by
  simp only [cylinderWeylRaw_apply, sub_neg_eq_add, sub_add_cancel, map_neg, norm_neg]
  rw [← mul_assoc, ← Complex.exp_add]
  have h0 : (α : ℂ) * z * conj w - ((α / 2 * ‖w‖ ^ 2 : ℝ) : ℂ) +
      ((α : ℂ) * (z - w) * -conj w - ((α / 2 * ‖w‖ ^ 2 : ℝ) : ℂ)) = 0 := by
    push_cast; linear_combination (α : ℂ) * Complex.conj_mul' w
  rw [h0, Complex.exp_zero, one_mul]

private lemma scale_memCylinderFockInf {α ν c : ℝ} (hc : 0 < c) {H : ℂ → ℂ}
    (hH : MemCylinderFockInf α ν H) :
    MemCylinderFockInf α ν (fun z ↦ (c : ℂ) * H z) ∧
      cylinderFockInfNorm α (fun z ↦ (c : ℂ) * H z) = c * cylinderFockInfNorm α H := by
  have hnc := norm_ofReal_nn hc.le; obtain ⟨B, hB⟩ := hH.2.2
  have hmem : MemCylinderFockInf α ν (fun z ↦ (c : ℂ) * H z) :=
    ⟨hH.1.const_mul _, fun z k ↦ by dsimp only; rw [hH.2.1 z k]; ring,
      ⟨c * B, fun _ ⟨z, hz, heq⟩ ↦ heq ▸ by
        dsimp only; rw [norm_mul, hnc, mul_assoc]
        exact mul_le_mul_of_nonneg_left (hB (mem_image_of_mem _ hz)) hc.le⟩⟩
  refine ⟨hmem, le_antisymm ?_ ?_⟩
  · rw [cylinderFockInfNorm_def]
    refine Real.sSup_le ?_ (mul_nonneg hc.le (cylinderFockInfNorm_nonneg α H))
    rintro _ ⟨z, _, rfl⟩; dsimp only; rw [norm_mul, hnc, mul_assoc]
    exact mul_le_mul_of_nonneg_left (hH.norm_mul_exp_le z) hc.le
  · rw [mul_comm c, ← le_div_iff₀ hc, cylinderFockInfNorm_def]
    refine Real.sSup_le ?_ (div_nonneg (cylinderFockInfNorm_nonneg α _) hc.le)
    rintro _ ⟨z, _, rfl⟩; rw [le_div_iff₀ hc, mul_comm _ c]
    have h1 := hmem.norm_mul_exp_le z; rwa [norm_mul, hnc, mul_assoc] at h1

private lemma eq_zero_of_cylinderFockInfNorm_eq_zero {α ν : ℝ} {G : ℂ → ℂ}
    (hG : MemCylinderFockInf α ν G) (h0 : cylinderFockInfNorm α G = 0) : G = 0 := by
  have hstrip : ∀ z ∈ cylinderStrip, G z = 0 := fun z _ ↦ norm_le_zero_iff.mp
    (nonpos_of_mul_nonpos_left (h0 ▸ hG.norm_mul_exp_le z) (Real.exp_pos _))
  ext w; let k : ℤ := ⌊w.re⌋
  have hk_mem : w - (k : ℂ) ∈ cylinderStrip :=
    mem_cylinderStrip_iff.mpr ⟨by simp [k, Int.fract_nonneg], by simp [k, Int.fract_lt_one]⟩
  change G w = 0
  rw [show w = (w - (k : ℂ)) + (k : ℂ) by ring, hG.2.1, hstrip _ hk_mem, mul_zero]

/-- Every unit-norm function in `F_{\infty,\nu}^\alpha` exceeds `1 / 2` in weighted modulus on
`cylinderStrip`. -/
theorem exists_strip_gt_half {α : ℝ} {F : ℂ → ℂ} (h1 : cylinderFockInfNorm α F = 1) :
    ∃ ξ ∈ cylinderStrip, 1 / 2 < ‖F ξ‖ * Real.exp (-(α / 2) * ‖ξ‖ ^ 2) := by
  rw [cylinderFockInfNorm_def] at h1
  obtain ⟨_, ⟨ξ, hξ, rfl⟩, hgt⟩ := exists_lt_of_lt_csSup
    (s := (fun z : ℂ ↦ ‖F z‖ * wgt α z) '' cylinderStrip)
    ⟨_, 0, mem_cylinderStrip_iff.mpr ⟨le_rfl, zero_lt_one⟩, rfl⟩ (by linarith : (1 : ℝ) / 2 < _)
  exact ⟨ξ, hξ, hgt⟩

private lemma cylinderSampleInfNorm_const_mul {α ν c : ℝ} (hc : 0 < c) {Z : Set ℂ}
    (hZ_sub : Z ⊆ cylinderStrip) {H : ℂ → ℂ} (hH : MemCylinderFockInf α ν H) :
    cylinderSampleInfNorm α Z (fun z ↦ (c : ℂ) * H z) = c * cylinderSampleInfNorm α Z H := by
  have hnc := norm_ofReal_nn hc.le
  by_cases hZ_ne : Z.Nonempty
  · obtain ⟨hH', _⟩ := scale_memCylinderFockInf hc hH
    rw [cylinderSampleInfNorm_def, cylinderSampleInfNorm_def]
    refine le_antisymm (csSup_le (hZ_ne.image _) ?_)
      ((le_div_iff₀' hc).mp (csSup_le (hZ_ne.image _) ?_))
    · rintro _ ⟨z, hz, rfl⟩; dsimp only; rw [norm_mul, hnc, mul_assoc]
      exact mul_le_mul_of_nonneg_left (norm_mul_exp_le_cylinderSampleInfNorm hZ_sub hH hz) hc.le
    · rintro _ ⟨z, hz, rfl⟩; rw [le_div_iff₀' hc]
      have h1 := norm_mul_exp_le_cylinderSampleInfNorm hZ_sub hH' hz
      rwa [norm_mul, hnc, mul_assoc] at h1
  · rw [not_nonempty_iff_eq_empty] at hZ_ne; simp [cylinderSampleInfNorm_def, hZ_ne]

/-- Non-sampling sets for `F_{\infty,\nu}^\alpha` admit unit-norm functions with arbitrarily
small sample supremum. -/
theorem exists_unit_memCylinderFockInf_of_not_sampling {α ν : ℝ} {Z : Set ℂ}
    (hZ_sub : Z ⊆ cylinderStrip) (hnot : ¬ IsCylinderFockInfSamplingSet α ν Z) (n : ℕ) :
    ∃ F : ℂ → ℂ, MemCylinderFockInf α ν F ∧ cylinderFockInfNorm α F = 1 ∧
      cylinderSampleInfNorm α Z F < 1 / (n + 1 : ℝ) := by
  rw [isCylinderFockInfSamplingSet_def] at hnot
  obtain ⟨H, hH_mem, hH_lt⟩ : ∃ H : ℂ → ℂ, MemCylinderFockInf α ν H ∧
      ((n + 1 : ℝ)) * cylinderSampleInfNorm α Z H < cylinderFockInfNorm α H := by
    by_contra hall; push Not at hall; exact hnot ⟨hZ_sub, (n + 1 : ℝ), by positivity, hall⟩
  have hH_pos : 0 < cylinderFockInfNorm α H :=
    lt_of_le_of_lt (mul_nonneg (by positivity) (cylinderSampleInfNorm_nonneg α Z H)) hH_lt
  obtain ⟨hF_mem, hF_norm_eq⟩ := scale_memCylinderFockInf (inv_pos.mpr hH_pos) hH_mem
  refine ⟨_, hF_mem, hF_norm_eq.trans (inv_mul_cancel₀ hH_pos.ne'), ?_⟩
  rw [cylinderSampleInfNorm_const_mul (inv_pos.mpr hH_pos) hZ_sub hH_mem]
  exact (lt_div_iff₀' (by positivity : 0 < (n + 1 : ℝ))).mpr
    (by nlinarith [mul_lt_mul_of_pos_left hH_lt (inv_pos.mpr hH_pos), inv_mul_cancel₀ hH_pos.ne'])


/-! ### 2. Fourier Mode Decay, Exponential Tail Bounds, and Converse of Lemma 2 -/

private def fockInfCoeff (α ν : ℝ) (G : ℂ → ℂ) (k : ℤ) : ℂ :=
  ∫ x in (0 : ℝ)..1, G (x : ℂ) * cExp (-(((α / 2 : ℝ) : ℂ) * (x : ℂ) ^ 2 +
    2 * π * I * ((k : ℂ) + (ν : ℂ)) * (x : ℂ)))

private lemma periodic_unweighted_fockInf {α ν : ℝ} {G : ℂ → ℂ}
    (hG : IsCylinderQuasiPeriodic α ν G) (w : ℂ) :
    G (w + 1) * cExp (-(((α / 2 : ℝ) : ℂ) * (w + 1) ^ 2 + 2 * π * I * (ν : ℂ) * (w + 1))) =
      G w * cExp (-(((α / 2 : ℝ) : ℂ) * w ^ 2 + 2 * π * I * (ν : ℂ) * w)) := by
  rw [show w + 1 = w + ((1 : ℤ) : ℂ) by simp, hG w 1, mul_comm (cExp _), mul_assoc,
    ← Complex.exp_add]
  congr 2; simp only [Int.cast_one, ofReal_div, ofReal_ofNat]; ring

private lemma norm_fockInfCoeff_le {α ν : ℝ} (hα : 0 < α) {G : ℂ → ℂ}
    (hG : MemCylinderFockInf α ν G) (k : ℤ) :
    ‖fockInfCoeff α ν G k‖ ≤ cylinderFockInfNorm α G * rExp (-π ^ 2 * ((k : ℝ) + ν) ^ 2 / α) := by
  let g : ℂ → ℂ := fun z ↦ G z * cExp (-(((α / 2 : ℝ) : ℂ) * z ^ 2 + 2 * π * I * (ν : ℂ) * z))
  have hg_diff : Differentiable ℂ g := by have := hG.1; unfold g; fun_prop
  have hg_per : ∀ w : ℂ, g (w + 1) = g w := periodic_unweighted_fockInf hG.2.1
  let y : ℝ := -π * ((k : ℝ) + ν) / α
  let H : ℂ → ℂ := fun w ↦ cExp (-2 * π * I * (k : ℂ) * w) * g w
  have hH_diff : Differentiable ℂ H := by fun_prop
  have hH_per : ∀ w : ℂ, H (w + 1) = H w := fun w ↦ by
    dsimp only [H, cExp]; rw [hg_per w, show -2 * π * I * (k : ℂ) * (w + 1) =
      (-2 * π * I * (k : ℂ) * w) + (-(k : ℤ) : ℤ) * (2 * π * I) by push_cast; ring,
      Complex.exp_add, exp_int_mul_two_pi_mul_I, mul_one]
  have hrect := Complex.integral_boundary_rect_eq_zero_of_differentiableOn H 0 (1 + (y : ℂ) * I)
    hH_diff.differentiableOn
  simp only [zero_re, zero_im, add_re, one_re, mul_re, ofReal_re, I_re, ofReal_im, I_im,
    add_im, one_im, mul_im, mul_zero, sub_zero, add_zero, zero_add, zero_mul, mul_one,
    ofReal_one, ofReal_zero] at hrect
  have hside : (∫ t in (0 : ℝ)..y, H (1 + (t : ℂ) * I)) = ∫ t in (0 : ℝ)..y, H ((t : ℂ) * I) :=
    intervalIntegral.integral_congr fun t _ ↦ by
      rw [show (1 : ℂ) + (t : ℂ) * I = ((t : ℂ) * I) + 1 by ring, hH_per]
  rw [hside, add_sub_cancel_right, sub_eq_zero] at hrect
  have hfac : (fun x : ℝ ↦ H (x + (y : ℂ) * I)) = fun x : ℝ ↦ cExp (2 * π * (k : ℂ) * y) *
      (cExp (-2 * π * I * (k : ℂ) * x) * g (x + y * I)) := funext fun x ↦ by
    dsimp only [H, cExp]; rw [show -2 * π * I * (k : ℂ) * (x + (y : ℂ) * I) =
      (2 * π * (k : ℂ) * y) + (-2 * π * I * (k : ℂ) * x) by
      calc _ = -2 * π * (k : ℂ) * y * (I ^ 2) + (-2 * π * I * (k : ℂ) * x) := by ring
        _ = _ := by rw [I_sq]; ring, Complex.exp_add, mul_assoc]
  have hshift : fockInfCoeff α ν G k = cExp (2 * π * (k : ℂ) * y) *
      ∫ x in (0 : ℝ)..1, cExp (-2 * π * I * (k : ℂ) * x) * g (x + y * I) := by
    rw [← intervalIntegral.integral_const_mul, ← hfac, ← hrect]
    exact intervalIntegral.integral_congr fun x _ ↦ by
      dsimp only [fockInfCoeff, H, g]
      rw [mul_left_comm, ← Complex.exp_add]; congr 2; push_cast; ring
  rw [hshift, norm_mul, show 2 * π * (k : ℂ) * (y : ℂ) = ((2 * π * (k : ℝ) * y : ℝ) : ℂ)
    by push_cast; ring, Complex.norm_exp, ofReal_re]
  have hint_le : ‖∫ x in (0 : ℝ)..1, cExp (-2 * π * I * (k : ℂ) * x) * g (x + y * I)‖ ≤
      cylinderFockInfNorm α G * rExp (α * y ^ 2 + 2 * π * ν * y) := by
    refine (intervalIntegral.norm_integral_le_of_norm_le_const (C :=
        cylinderFockInfNorm α G * rExp (α * y ^ 2 + 2 * π * ν * y)) fun x _ ↦ ?_).trans
      (by norm_num)
    rw [norm_mul, show -2 * π * I * (k : ℂ) * (x : ℂ) =
      ((-2 * π * (k : ℝ) * x : ℝ) : ℂ) * I by push_cast; ring,
      norm_exp_ofReal_mul_I, one_mul]
    dsimp only [g]; rw [norm_mul, Complex.norm_exp]
    have hre : (-(((α / 2 : ℝ) : ℂ) * ((x : ℂ) + (y : ℂ) * I) ^ 2 +
        2 * π * I * (ν : ℂ) * ((x : ℂ) + (y : ℂ) * I))).re =
        -(α / 2) * ‖(x : ℂ) + (y : ℂ) * I‖ ^ 2 + (α * y ^ 2 + 2 * π * ν * y) := by
      rw [c_sq_norm_re_im]; simp [sq, mul_re, mul_im]; ring
    rw [hre, Real.exp_add, ← mul_assoc]
    exact mul_le_mul_of_nonneg_right (hG.norm_mul_exp_le _) (Real.exp_pos _).le
  refine (mul_le_mul_of_nonneg_left hint_le (Real.exp_pos _).le).trans_eq ?_
  rw [mul_left_comm, ← Real.exp_add]; congr 2; dsimp only [y]; field_simp [hα.ne']; ring

/-- Summability of shifted Gaussian weights `exp (-c (k + s)²)` over `k : ℤ`. -/
theorem summable_exp_neg_mul_sq_shift {c : ℝ} (hc : 0 < c) (s : ℝ) :
    Summable (fun k : ℤ ↦ Real.exp (-c * ((k : ℝ) + s) ^ 2)) := by
  have hgeom : Summable (fun n : ℕ ↦ (rExp (-(c / 2))) ^ n) :=
    summable_geometric_of_lt_one (Real.exp_pos _).le (Real.exp_lt_one_iff.mpr (by linarith))
  have hnat : Summable (fun n : ℕ ↦ rExp (-c * ((n : ℝ) + s) ^ 2)) :=
    Summable.of_nonneg_of_le (fun _ ↦ (Real.exp_pos _).le) (fun n ↦ by
      rw [← Real.exp_nat_mul, ← Real.exp_add]; refine Real.exp_le_exp.mpr ?_
      have hn : (n : ℝ) ≤ (n : ℝ) ^ 2 := by
        rcases n with _ | m; · simp
        · have : (1 : ℝ) ≤ (m + 1 : ℕ) := by exact_mod_cast Nat.succ_pos m
          nlinarith
      nlinarith [sq_nonneg ((n : ℝ) + 2 * s)]) (hgeom.mul_left (rExp (c * s ^ 2)))
  have hneg : Summable (fun n : ℕ ↦ rExp (-c * (((-(n + 1 : ℕ) : ℤ) : ℝ) + s) ^ 2)) :=
    Summable.of_nonneg_of_le (fun _ ↦ (Real.exp_pos _).le) (fun n ↦ by
      rw [← Real.exp_nat_mul, ← Real.exp_add]; refine Real.exp_le_exp.mpr ?_; push_cast
      have hn : (n : ℝ) ≤ ((n : ℝ) + 1) ^ 2 := by nlinarith [Nat.cast_nonneg (α := ℝ) n]
      nlinarith [sq_nonneg (-((n : ℝ) + 1) + 2 * s)]) (hgeom.mul_left (rExp (c * s ^ 2)))
  exact summable_int_iff_summable_nat_and_neg.mpr ⟨hnat, by
    simpa only [Int.cast_neg] using (summable_nat_add_iff 1).mp
      (hneg.congr fun n ↦ by push_cast; ring)⟩

/-- Uniform local bound on `‖ζ‖ ≤ R` for Fourier mode terms with Gaussian-decaying
coefficients. -/
theorem fockMode_term_norm_le {α ν C R : ℝ} (hα : 0 < α) (hC : 0 ≤ C)
    {a : ℤ → ℂ} (ha : ∀ k : ℤ, ‖a k‖ ≤ C * Real.exp (-π ^ 2 * ((k : ℝ) + ν) ^ 2 / α))
    (k : ℤ) {ζ : ℂ} (hζR : ‖ζ‖ ≤ R) :
    ‖a k * Complex.exp (2 * π * I * (k : ℂ) * ζ)‖ ≤
      (C * Real.exp ((2 * π * R) ^ 2 / (2 * (π ^ 2 / α)) + (2 * π * R) * |ν|)) *
        Real.exp (-((π ^ 2 / α) / 2) * ((k : ℝ) + ν) ^ 2) := by
  let c : ℝ := π ^ 2 / α; have hc : 0 < c := div_pos (sq_pos_of_pos Real.pi_pos) hα
  let B : ℝ := 2 * π * R; have hB : 0 ≤ B := mul_nonneg (by positivity) ((norm_nonneg ζ).trans hζR)
  rw [norm_mul, Complex.norm_exp]
  have hre : (2 * π * I * (k : ℂ) * ζ).re ≤ B * |(k : ℝ)| := by
    rw [show (2 * π * I * (k : ℂ) * ζ).re = -2 * π * (k : ℝ) * ζ.im by simp [mul_re, mul_im]]
    calc -2 * π * (k : ℝ) * ζ.im ≤ |-2 * π * (k : ℝ) * ζ.im| := le_abs_self _
      _ = (2 * π * |ζ.im|) * |(k : ℝ)| := by
          rw [abs_mul, abs_mul, abs_mul, abs_neg, abs_of_pos two_pos, abs_of_pos Real.pi_pos]; ring
      _ ≤ B * |(k : ℝ)| := mul_le_mul_of_nonneg_right
            (mul_le_mul_of_nonneg_left ((abs_im_le_norm ζ).trans hζR) (by positivity))
            (abs_nonneg _)
  have hsq_comp : -c * ((k : ℝ) + ν) ^ 2 + B * |(k : ℝ)| ≤
      B ^ 2 / (2 * c) + B * |ν| + -(c / 2) * ((k : ℝ) + ν) ^ 2 := by
    have hsq : 0 ≤ c / 2 * (|(k : ℝ) + ν| - B / c) ^ 2 := by positivity
    have hexp : c / 2 * (|(k : ℝ) + ν| - B / c) ^ 2 =
        c / 2 * ((k : ℝ) + ν) ^ 2 - B * |(k : ℝ) + ν| + B ^ 2 / (2 * c) := by
      rw [← sq_abs ((k : ℝ) + ν)]; field_simp [hc.ne']; ring
    have habs : |(k : ℝ)| ≤ |(k : ℝ) + ν| + |ν| := by
      simpa [add_sub_cancel_right] using abs_add_le ((k : ℝ) + ν) (-ν)
    nlinarith
  have hcoeff_bd : ‖a k‖ ≤ C * rExp (-c * ((k : ℝ) + ν) ^ 2) := by
    simpa [c, div_eq_mul_inv, mul_comm, mul_left_comm, mul_assoc] using ha k
  refine (mul_le_mul hcoeff_bd (Real.exp_le_exp.mpr hre) (Real.exp_pos _).le
    (mul_nonneg hC (Real.exp_pos _).le)).trans ?_
  rw [mul_assoc, ← Real.exp_add]
  exact (mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr hsq_comp) hC).trans_eq
    (by rw [Real.exp_add]; ring)

private lemma tsum_fockInfCoeff_eq {α ν : ℝ} (hα : 0 < α) {G : ℂ → ℂ}
    (hG : MemCylinderFockInf α ν G) (z : ℂ) :
    (∑' k : ℤ, fockInfCoeff α ν G k * fMode α ν k z) = G z := by
  let g : ℂ → ℂ := fun w ↦ G w * cExp (-(((α / 2 : ℝ) : ℂ) * w ^ 2 + 2 * π * I * (ν : ℂ) * w))
  have hg_diff : Differentiable ℂ g := by have := hG.1; unfold g; fun_prop
  have hper_x : Function.Periodic (fun x : ℝ ↦ g (x : ℂ)) 1 := fun x ↦ by
    simpa only [ofReal_add, ofReal_one] using periodic_unweighted_fockInf hG.2.1 x
  let g_circle : C(UnitAddCircle, ℂ) := ⟨hper_x.lift,
    continuous_coinduced_dom.mpr (hg_diff.continuous.comp continuous_ofReal)⟩
  have hfc : ∀ k : ℤ, fourierCoeff g_circle k = fockInfCoeff α ν G k := fun k ↦ by
    rw [fourierCoeff_eq_intervalIntegral g_circle k 0, div_one, one_smul, zero_add]
    refine intervalIntegral.integral_congr fun x _ ↦ ?_
    simp only [g_circle, ContinuousMap.coe_mk, Function.Periodic.lift_coe, smul_eq_mul,
      fourier_coe_apply, ofReal_one, div_one, g]
    rw [mul_left_comm, ← Complex.exp_add]; congr 2; push_cast; ring
  have hsum_coeff : Summable (fourierCoeff g_circle) :=
    Summable.of_norm_bounded ((summable_exp_neg_mul_sq_shift
      (div_pos (sq_pos_of_pos Real.pi_pos) hα) ν).mul_left (cylinderFockInfNorm α G)) fun k ↦ by
      rw [hfc k]; exact (norm_fockInfCoeff_le hα hG k).trans_eq (by congr 2; ring)
  have hg_real : ∀ x : ℝ, (∑' k : ℤ, fockInfCoeff α ν G k *
      cExp (2 * π * I * (k : ℂ) * (x : ℂ))) = g (x : ℂ) := fun x ↦ by
    have hs := ((hasSum_fourier_series_of_summable (T := (1 : ℝ)) hsum_coeff).map
      (ContinuousMap.evalCLM ℂ (x : UnitAddCircle))
      (ContinuousMap.evalCLM ℂ (x : UnitAddCircle)).continuous).tsum_eq
    change (∑' k : ℤ, fourierCoeff g_circle k * fourier k (x : UnitAddCircle)) = g (x : ℂ) at hs
    rw [← hs]; exact tsum_congr fun k ↦ by
      rw [hfc k, fourier_coe_apply]; congr 2; simp only [ofReal_one, div_one]
  let S : ℂ → ℂ := fun w ↦ ∑' k : ℤ, fockInfCoeff α ν G k * cExp (2 * π * I * (k : ℂ) * w)
  have hdiff_S : Differentiable ℂ S := fun w ↦ by
    let R : ℝ := ‖w‖ + 1; let c : ℝ := π ^ 2 / α
    let C₀ : ℝ := cylinderFockInfNorm α G * rExp ((2 * π * R) ^ 2 / (2 * c) + (2 * π * R) * |ν|)
    have hu : Summable (fun k : ℤ ↦ C₀ * rExp (-(c / 2) * ((k : ℝ) + ν) ^ 2)) :=
      (summable_exp_neg_mul_sq_shift (half_pos (div_pos (sq_pos_of_pos Real.pi_pos) hα)) ν).mul_left
        C₀
    have hb := differentiableOn_tsum_of_summable_norm hu (fun _ ↦ by fun_prop) Metric.isOpen_ball
      fun k ζ hζ ↦ fockMode_term_norm_le hα (cylinderFockInfNorm_nonneg α G)
        (norm_fockInfCoeff_le hα hG) k (dist_zero_right ζ ▸ Metric.mem_ball.mp hζ).le
    have hw_mem : w ∈ Metric.ball (0 : ℂ) R := by simp [Metric.mem_ball, R]
    exact (hb w hw_mem).differentiableAt (Metric.isOpen_ball.mem_nhds hw_mem)
  have han : AnalyticOnNhd ℂ (fun w ↦ S w - g w) univ :=
    (hdiff_S.sub hg_diff).differentiableOn.analyticOnNhd isOpen_univ
  have hSg_eq : S z = g z := sub_eq_zero.mp (han.eqOn_zero_of_preconnected_of_frequently_eq_zero
    isPreconnected_univ (mem_univ (0 : ℂ)) (by
      rw [frequently_iff]; intro U hU; obtain ⟨r, hr, hball⟩ := Metric.mem_nhdsWithin_iff.mp hU
      refine ⟨((r / 2 : ℝ) : ℂ), hball ⟨?_, ?_⟩, ?_⟩
      · rw [Metric.mem_ball, dist_zero_right, norm_ofReal_nn (half_pos hr).le]
        exact half_lt_self hr
      · simp only [mem_compl_iff, mem_singleton_iff, ofReal_eq_zero]; exact (half_pos hr).ne'
      · dsimp only [S]; rw [hg_real (r / 2), sub_self]) (mem_univ z))
  calc (∑' k : ℤ, fockInfCoeff α ν G k * fMode α ν k z)
      = ∑' k : ℤ, (fockInfCoeff α ν G k * cExp (2 * π * I * (k : ℂ) * z)) *
          cExp (((α / 2 : ℝ) : ℂ) * z ^ 2 + 2 * π * I * (ν : ℂ) * z) :=
        tsum_congr fun k ↦ by simp only [fMode, mul_assoc, ← Complex.exp_add]; congr 2; ring
    _ = S z * cExp (((α / 2 : ℝ) : ℂ) * z ^ 2 + 2 * π * I * (ν : ℂ) * z) := tsum_mul_right
    _ = G z := by
        rw [hSg_eq]; dsimp only [g]
        rw [mul_assoc, ← Complex.exp_add, neg_add_cancel, Complex.exp_zero, mul_one]

private lemma card_int_Ico_le_one {a b : ℝ} (hab : b - a ≤ 1) (S : Finset ℤ)
    (hS : ∀ k ∈ S, a ≤ (k : ℝ) ∧ (k : ℝ) < b) : S.card ≤ 1 := by
  by_cases hne : S.Nonempty
  · refine (Finset.card_le_card (t := {S.min' hne}) fun k hk ↦ ?_).trans (by simp)
    have := hS k hk; have := hS (S.min' hne) (Finset.min'_mem S hne)
    have hle : S.min' hne ≤ k := Finset.min'_le S k hk
    have hltz : k - S.min' hne < 1 := by
      exact_mod_cast (by push_cast; linarith : ((k - S.min' hne : ℤ) : ℝ) < 1)
    simp; omega
  · rw [Finset.not_nonempty_iff_eq_empty.mp hne]; simp

private lemma card_int_Ioo_le_two {a b : ℝ} (hab : b - a ≤ 2) (S : Finset ℤ)
    (hS : ∀ k ∈ S, a < (k : ℝ) ∧ (k : ℝ) < b) : S.card ≤ 2 := by
  classical
  have h1 := card_int_Ico_le_one (a := a) (b := a + 1) (by linarith)
    (S.filter fun k : ℤ ↦ (k : ℝ) < a + 1) fun k hk ↦
      ⟨(hS k (Finset.mem_filter.mp hk).1).1.le, (Finset.mem_filter.mp hk).2⟩
  have h2 := card_int_Ico_le_one (a := a + 1) (b := b) (by linarith)
    (S.filter fun k : ℤ ↦ ¬ (k : ℝ) < a + 1) fun k hk ↦
      ⟨not_lt.mp (Finset.mem_filter.mp hk).2, (hS k (Finset.mem_filter.mp hk).1).2⟩
  have hsum := Finset.card_filter_add_card_filter_not (s := S)
    (p := fun k : ℤ ↦ (k : ℝ) < a + 1)
  omega

private lemma tsum_exp_neg_mul_sq_tail_le_shift {c : ℝ} (hc : 0 < c) (s : ℝ) {M : ℝ}
    (hM : 1 ≤ M) :
    (∑' k : {k : ℤ | M ≤ |(k : ℝ) + s|}, rExp (-c * ((k : ℝ) + s) ^ 2)) ≤
      (2 / (1 - rExp (-c))) * rExp (-c * M) := by
  classical
  refine ((summable_exp_neg_mul_sq_shift hc s).comp_injective
    Subtype.val_injective).tsum_le_of_sum_le fun S ↦ ?_
  let f : {k : ℤ | M ≤ |(k : ℝ) + s|} → ℕ := fun k ↦ ⌊|(k.1 : ℝ) + s| - M⌋₊; let N : ℕ := S.sup f
  rw [← Finset.sum_fiberwise_of_maps_to (g := f) (t := Finset.range (N + 1))
    fun _ hk ↦ Finset.mem_range.mpr (Nat.lt_succ_of_le (Finset.le_sup hk))]
  have hfib : ∀ m ∈ Finset.range (N + 1),
      (∑ k ∈ S.filter (fun k ↦ f k = m), rExp (-c * ((k : ℝ) + s) ^ 2)) ≤
        2 * rExp (-c * M) * (rExp (-c)) ^ m := fun m _ ↦ by
    let Sm := S.filter (fun k ↦ f k = m)
    have hbd_m : ∀ k ∈ Sm, M + (m : ℝ) ≤ |(k.1 : ℝ) + s| ∧ |(k.1 : ℝ) + s| < M + (m : ℝ) + 1 :=
      fun k hk ↦ by
        have hfk : f k = m := (Finset.mem_filter.mp hk).2
        have hfl1 := Nat.floor_le (sub_nonneg.mpr k.2)
        have hfl2 := Nat.lt_floor_add_one (|(k.1 : ℝ) + s| - M)
        change (f k : ℝ) ≤ _ at hfl1; change _ < (f k : ℝ) + 1 at hfl2; rw [hfk] at hfl1 hfl2
        exact ⟨by linarith, by linarith⟩
    have hc1 := card_int_Ico_le_one (a := M + (m : ℝ) - s) (b := M + (m : ℝ) + 1 - s) (by linarith)
      ((Sm.filter fun k ↦ 0 ≤ (k.1 : ℝ) + s).image Subtype.val) fun z hz ↦ by
        obtain ⟨k, hk, rfl⟩ := Finset.mem_image.mp hz
        obtain ⟨hk1, hk2⟩ := Finset.mem_filter.mp hk; have h := hbd_m k hk1
        rw [abs_of_nonneg hk2] at h; exact ⟨by linarith, by linarith⟩
    have hc2 := card_int_Ico_le_one (a := M + (m : ℝ) + s) (b := M + (m : ℝ) + 1 + s) (by linarith)
      ((Sm.filter fun k ↦ ¬ 0 ≤ (k.1 : ℝ) + s).image fun k ↦ -k.1) fun z hz ↦ by
        obtain ⟨k, hk, rfl⟩ := Finset.mem_image.mp hz
        obtain ⟨hk1, hk2⟩ := Finset.mem_filter.mp hk; have h := hbd_m k hk1
        rw [abs_of_neg (not_le.mp hk2)] at h; push_cast at h ⊢; exact ⟨by linarith, by linarith⟩
    rw [Finset.card_image_of_injective _ Subtype.val_injective] at hc1
    rw [Finset.card_image_of_injective _ fun _ _ hab ↦ Subtype.ext (neg_inj.mp hab)] at hc2
    have hsplit :=
      Finset.card_filter_add_card_filter_not (s := Sm) (p := fun k ↦ 0 ≤ (k.1 : ℝ) + s)
    refine (Finset.sum_le_sum (g := fun _ ↦ rExp (-c * M) * (rExp (-c)) ^ m) fun k hk ↦ ?_).trans
      ?_
    · have hm_le : (m : ℝ) ≤ |(k.1 : ℝ) + s| - M := by
        have hfl := Nat.floor_le (sub_nonneg.mpr k.2); change (f k : ℝ) ≤ _ at hfl
        rwa [(Finset.mem_filter.mp hk).2] at hfl
      have habs_sq : |(k.1 : ℝ) + s| ≤ ((k.1 : ℝ) + s) ^ 2 := by
        rw [← sq_abs]; nlinarith [hM.trans k.2]
      rw [← Real.exp_nat_mul, ← Real.exp_add]; exact Real.exp_le_exp.mpr (by nlinarith)
    · rw [Finset.sum_const, nsmul_eq_mul]
      have hcard_r : ((S.filter fun k ↦ f k = m).card : ℝ) ≤ 2 := by
        change (Sm.card : ℝ) ≤ 2; exact_mod_cast (by omega : Sm.card ≤ 2)
      nlinarith [show 0 ≤ rExp (-c * M) * rExp (-c) ^ m by positivity]
  have hgeom : Summable (fun m : ℕ ↦ (rExp (-c)) ^ m) :=
    summable_geometric_of_lt_one (Real.exp_pos _).le (Real.exp_lt_one_iff.mpr (neg_lt_zero.mpr hc))
  refine (Finset.sum_le_sum hfib).trans ?_; rw [← Finset.mul_sum]
  refine (mul_le_mul_of_nonneg_left (hgeom.sum_le_tsum _ fun _ _ ↦ by positivity)
    (by positivity)).trans_eq ?_
  rw [tsum_geometric_of_lt_one (Real.exp_pos _).le
    (Real.exp_lt_one_iff.mpr (neg_lt_zero.mpr hc)), div_eq_mul_inv]; ring

/-- Uniform upper bound on the shifted theta series `∑' k : ℤ, exp (-c (k + s)²)` over
`s : ℝ`. -/
theorem tsum_exp_neg_mul_sq_shift_le {c : ℝ} (hc : 0 < c) (s : ℝ) :
    (∑' k : ℤ, Real.exp (-c * ((k : ℝ) + s) ^ 2)) ≤ 2 + 2 / (1 - Real.exp (-c)) := by
  classical
  have hsum_all := summable_exp_neg_mul_sq_shift hc s; let P : Set ℤ := {k : ℤ | 1 ≤ |(k : ℝ) + s|}
  have hsplit := hsum_all.tsum_subtype_add_tsum_subtype_compl P
  have htail : (∑' k : P, rExp (-c * ((k : ℝ) + s) ^ 2)) ≤ 2 / (1 - rExp (-c)) := by
    have h1 := one_sub_exp_neg_pos hc
    have h2 : rExp (-c * 1) ≤ 1 := Real.exp_le_one_iff.mpr (by linarith)
    exact (tsum_exp_neg_mul_sq_tail_le_shift hc s le_rfl).trans
      (by nlinarith [div_pos zero_lt_two h1])
  have hmid : (∑' k : (Pᶜ : Set ℤ), rExp (-c * ((k : ℝ) + s) ^ 2)) ≤ 2 := by
    refine (hsum_all.subtype (fun k : ℤ ↦ k ∈ Pᶜ)).tsum_le_of_sum_le fun S ↦ ?_
    have hcard := card_int_Ioo_le_two (a := -1 - s) (b := 1 - s) (by linarith)
      (S.image Subtype.val) fun z hz ↦ by
        obtain ⟨⟨k, hk⟩, _, rfl⟩ := Finset.mem_image.mp hz
        simp only [P, mem_compl_iff, mem_ofPred_eq, not_le, abs_lt] at hk
        exact ⟨by linarith, by linarith⟩
    rw [Finset.card_image_of_injective _ Subtype.val_injective] at hcard
    refine (Finset.sum_le_sum fun k _ ↦
      Real.exp_le_one_iff.mpr (by nlinarith [sq_nonneg ((k.1 : ℝ) + s)])).trans ?_
    rw [Finset.sum_const, nsmul_eq_mul, mul_one]; exact_mod_cast hcard
  linarith

/-- Real-part identity combining the quadratic mode exponent with the cylindrical Fock
weight. -/
theorem fockMode_re_add_weight (α ν : ℝ) (j : ℤ) (z : ℂ) :
    (((α / 2 : ℝ) : ℂ) * z ^ 2 + 2 * π * I * ((j : ℂ) + (ν : ℂ)) * z).re +
      -(α / 2) * ‖z‖ ^ 2 = -2 * π * ((j : ℝ) + ν) * z.im - α * z.im ^ 2 := by
  have hz2 : (z ^ 2).re = z.re ^ 2 - z.im ^ 2 := by simp [sq, mul_re]
  have hzn : ‖z‖ ^ 2 = z.re ^ 2 + z.im ^ 2 := by rw [Complex.sq_norm, normSq_apply]; simp [sq]
  simp only [add_re, mul_re, ofReal_re, ofReal_im, I_re, I_im, add_im, mul_im, re_ofNat, im_ofNat,
    intCast_re, intCast_im, hz2, hzn]; ring

private lemma tsum_subtype_exp_neg_mul_sq_le_tail {c L₀ η : ℝ} (hc : 0 < c) (hL₀ : 1 ≤ L₀)
    (htail : (2 / (1 - rExp (-c))) * rExp (-c * L₀) ≤ η) (s : ℝ) {P : Set ℤ}
    (hP : ∀ j ∈ P, L₀ ≤ |(j : ℝ) + s|) :
    (∑' j : P, rExp (-c * ((j.1 : ℝ) + s) ^ 2)) ≤ η :=
  (((summable_exp_neg_mul_sq_shift hc s).subtype _).tsum_le_tsum_of_inj
    (fun j : P ↦ (⟨j.1, hP j.1 j.2⟩ : {j : ℤ | L₀ ≤ |(j : ℝ) + s|}))
    (fun _ _ h ↦ Subtype.ext (Subtype.mk.inj h))
    (fun _ _ ↦ (Real.exp_pos _).le) (fun _ ↦ le_rfl)
    ((summable_exp_neg_mul_sq_shift hc s).subtype _)).trans
    ((tsum_exp_neg_mul_sq_tail_le_shift hc s hL₀).trans htail)

/-- Tail upper bound for a finite interval sum of shifted Gaussian weights. -/
theorem sum_Icc_exp_neg_mul_sq_le {c L₀ η : ℝ} (hc : 0 < c) (hL₀ : 1 ≤ L₀)
    (htail : (2 / (1 - Real.exp (-c))) * Real.exp (-c * L₀) ≤ η) (s : ℝ) (N : ℤ)
    (hsN : ∀ j ∈ Finset.Icc (-N) N, L₀ ≤ |(j : ℝ) + s|) :
    (∑ j ∈ Finset.Icc (-N) N, Real.exp (-c * ((j : ℝ) + s) ^ 2)) ≤ η := by
  rw [← Finset.sum_coe_sort (Finset.Icc (-N) N), ← (hasSum_fintype _).tsum_eq]
  exact tsum_subtype_exp_neg_mul_sq_le_tail hc hL₀ htail s hsN

/-- Every scaled Fourier-Fock mode `c * exp ((α / 2) z² + 2π i (j + ν) z)` belongs to
`F_{\infty,\nu}^\alpha`. -/
theorem memCylinderFockInf_fockMode {α ν : ℝ} (hα : 0 < α) (c : ℂ) (j : ℤ) :
    MemCylinderFockInf α ν (fun z : ℂ ↦ c * Complex.exp (((α / 2 : ℝ) : ℂ) * z ^ 2 +
      2 * π * I * ((j : ℂ) + (ν : ℂ)) * z)) := by
  refine ⟨by fun_prop, fun z k ↦ ?_, ⟨‖c‖ * rExp ((π ^ 2 / α) * ((j : ℝ) + ν) ^ 2), ?_⟩⟩
  · dsimp only [fMode]
    have hid : (((α / 2 : ℝ) : ℂ) * (z + (k : ℂ)) ^ 2 +
          2 * π * I * ((j : ℂ) + (ν : ℂ)) * (z + (k : ℂ))) +
        ((-(j * k : ℤ) : ℤ) : ℂ) * (2 * π * I) =
        (2 * π * I * (k : ℂ) * (ν : ℂ) + ((α / 2 : ℝ) : ℂ) * (k : ℂ) ^ 2 + (α : ℂ) * z * (k : ℂ)) +
        (((α / 2 : ℝ) : ℂ) * z ^ 2 + 2 * π * I * ((j : ℂ) + (ν : ℂ)) * z) := by push_cast; ring
    conv_lhs => rw [mul_comm, ← mul_one (Complex.exp _), ← exp_int_mul_two_pi_mul_I (-(j * k)),
      ← Complex.exp_add, hid, Complex.exp_add]
    push_cast; ring
  · rintro _ ⟨w, _, rfl⟩
    dsimp only [fMode]; rw [norm_mul, Complex.norm_exp, mul_assoc, ← Real.exp_add,
      fockMode_re_add_weight]
    refine mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr ?_) (norm_nonneg _)
    have hsq : 0 ≤ α * (w.im + (π / α) * ((j : ℝ) + ν)) ^ 2 := by positivity
    have hid : α * (w.im + (π / α) * ((j : ℝ) + ν)) ^ 2 =
        α * w.im ^ 2 + 2 * π * ((j : ℝ) + ν) * w.im + (π ^ 2 / α) * ((j : ℝ) + ν) ^ 2 := by
      field_simp [hα.ne', Real.pi_pos.ne']; ring
    linarith

/-- Pointwise Gaussian-weighted estimate for a single Fourier-Fock mode term. -/
theorem fockMode_weighted_le_exp_exact {α ν : ℝ} (hα : 0 < α) {coeff : ℤ → ℂ}
    (hcoeff : ∀ j : ℤ, ‖coeff j‖ ≤ Real.exp (-π ^ 2 * ((j : ℝ) + ν) ^ 2 / α))
    (j : ℤ) (z : ℂ) :
    ‖coeff j * Complex.exp (((α / 2 : ℝ) : ℂ) * z ^ 2 +
        2 * π * I * ((j : ℂ) + (ν : ℂ)) * z)‖ * Real.exp (-(α / 2) * ‖z‖ ^ 2) ≤
      Real.exp (-(π ^ 2 / α) * ((j : ℝ) + (ν + (α / π) * z.im)) ^ 2) := by
  rw [norm_mul, Complex.norm_exp, mul_assoc, ← Real.exp_add, fockMode_re_add_weight]
  refine ((mul_le_mul_of_nonneg_right (hcoeff j) (Real.exp_pos _).le).trans_eq
    (Real.exp_add _ _).symm).trans (Real.exp_le_exp.mpr ?_)
  exact (by field_simp [hα.ne', Real.pi_pos.ne']; ring :
    -π ^ 2 * ((j : ℝ) + ν) ^ 2 / α + (-2 * π * ((j : ℝ) + ν) * z.im - α * z.im ^ 2) =
      -(π ^ 2 / α) * ((j : ℝ) + (ν + (α / π) * z.im)) ^ 2).le

/-- Pointwise summability of a Fourier-Fock mode series with Gaussian-decaying
coefficients. -/
theorem summable_fockMode_of_le {α ν : ℝ} (hα : 0 < α) {coeff : ℤ → ℂ}
    (hcoeff : ∀ j : ℤ, ‖coeff j‖ ≤ Real.exp (-π ^ 2 * ((j : ℝ) + ν) ^ 2 / α)) (z : ℂ) :
    Summable (fun j : ℤ ↦ coeff j * Complex.exp (((α / 2 : ℝ) : ℂ) * z ^ 2 +
      2 * π * I * ((j : ℂ) + (ν : ℂ)) * z)) :=
  Summable.of_norm_bounded ((summable_exp_neg_mul_sq_shift (div_pos (sq_pos_of_pos Real.pi_pos) hα)
    (ν + (α / π) * z.im)).mul_left (rExp ((α / 2) * ‖z‖ ^ 2))) fun j ↦ by
    have h1 := mul_le_mul_of_nonneg_right (fockMode_weighted_le_exp_exact hα hcoeff j z)
      (Real.exp_pos ((α / 2) * ‖z‖ ^ 2)).le
    rw [mul_assoc, ← Real.exp_add, show -(α / 2) * ‖z‖ ^ 2 + (α / 2) * ‖z‖ ^ 2 = 0 by ring,
      Real.exp_zero, mul_one, mul_comm _ (rExp _)] at h1
    exact h1

private lemma cesaro_S_N_unif {α ν : ℝ} (hα : 0 < α) {g : ℂ → ℂ} (hg : MemCylinderFockInf α ν g)
    (hg_norm : cylinderFockInfNorm α g = 1) (N : ℤ) (z : ℂ) :
    ‖∑ j ∈ Finset.Icc (-N) N, fockInfCoeff α ν g j * fMode α ν j z‖ * wgt α z ≤
      4 * (2 + 2 / (1 - rExp (-(π ^ 2 / α)))) := by
  let c : ℝ := π ^ 2 / α; have hc : 0 < c := div_pos (sq_pos_of_pos Real.pi_pos) hα
  have hcoeff_bd : ∀ j : ℤ, ‖fockInfCoeff α ν g j‖ ≤ rExp (-π ^ 2 * ((j : ℝ) + ν) ^ 2 / α) :=
    fun j ↦ by have h1 := norm_fockInfCoeff_le hα hg j; rwa [hg_norm, one_mul] at h1
  have hmode_bd : ∀ j : ℤ, ‖fockInfCoeff α ν g j * fMode α ν j z‖ * wgt α z ≤
      rExp (-c * ((j : ℝ) + (ν + (α / π) * z.im)) ^ 2) :=
    fun j ↦ fockMode_weighted_le_exp_exact hα hcoeff_bd j z
  refine ((mul_le_mul_of_nonneg_right (norm_sum_le _ _) (Real.exp_pos _).le).trans_eq
    (Finset.sum_mul _ _ _)).trans ((Finset.sum_le_sum fun j _ ↦ hmode_bd j).trans ?_)
  have h1 := ((summable_exp_neg_mul_sq_shift hc (ν + (α / π) * z.im)).sum_le_tsum
    (Finset.Icc (-N) N) (fun _ _ ↦ (Real.exp_pos _).le)).trans (tsum_exp_neg_mul_sq_shift_le hc _)
  have h1m := one_sub_exp_neg_pos hc
  have hpos : 0 ≤ 2 + 2 / (1 - Real.exp (-c)) := by positivity
  dsimp only [c, rExp] at hpos ⊢; linarith

private lemma cesaro_S_N_outer {α ν L₀ η : ℝ} (hα : 0 < α) (hL₀ : 1 ≤ L₀)
    (htail : (2 / (1 - rExp (-(π ^ 2 / α)))) * rExp (-(π ^ 2 / α) * L₀) ≤ η)
    {g : ℂ → ℂ} (hg : MemCylinderFockInf α ν g) (hg_norm : cylinderFockInfNorm α g = 1)
    (N : ℤ) (z : ℂ) (hzN : (N : ℝ) + L₀ ≤ |ν + (α / π) * z.im|) :
    ‖∑ j ∈ Finset.Icc (-N) N, fockInfCoeff α ν g j * fMode α ν j z‖ * wgt α z ≤ 4 * η := by
  let c : ℝ := π ^ 2 / α; have hc : 0 < c := div_pos (sq_pos_of_pos Real.pi_pos) hα
  have hcoeff_bd : ∀ j : ℤ, ‖fockInfCoeff α ν g j‖ ≤ rExp (-π ^ 2 * ((j : ℝ) + ν) ^ 2 / α) :=
    fun j ↦ by have h1 := norm_fockInfCoeff_le hα hg j; rwa [hg_norm, one_mul] at h1
  have hmode_bd : ∀ j : ℤ, ‖fockInfCoeff α ν g j * fMode α ν j z‖ * wgt α z ≤
      rExp (-c * ((j : ℝ) + (ν + (α / π) * z.im)) ^ 2) :=
    fun j ↦ fockMode_weighted_le_exp_exact hα hcoeff_bd j z
  have hη_nn : 0 ≤ η := (mul_nonneg (div_nonneg zero_le_two (one_sub_exp_neg_pos hc).le)
    (Real.exp_pos _).le).trans htail
  refine ((mul_le_mul_of_nonneg_right (norm_sum_le _ _) (Real.exp_pos _).le).trans_eq
    (Finset.sum_mul _ _ _)).trans ((Finset.sum_le_sum fun j _ ↦ hmode_bd j).trans ?_)
  refine (sum_Icc_exp_neg_mul_sq_le hc hL₀ htail (ν + (α / π) * z.im) N fun j hj ↦ ?_).trans
    (by linarith)
  obtain ⟨h1, h2⟩ := Finset.mem_Icc.mp hj
  have hj1 : -(N : ℝ) ≤ (j : ℝ) := by exact_mod_cast h1
  have hj2 : (j : ℝ) ≤ (N : ℝ) := by exact_mod_cast h2
  rcases le_or_gt 0 (ν + (α / π) * z.im) with hu0 | hu0
  · rw [abs_of_nonneg hu0] at hzN
    exact (by linarith : L₀ ≤ (j : ℝ) + (ν + (α / π) * z.im)).trans (le_abs_self _)
  · rw [abs_of_neg hu0] at hzN
    exact (by linarith : L₀ ≤ -((j : ℝ) + (ν + (α / π) * z.im))).trans (neg_le_abs _)

private lemma tsum_sub_sum_Icc_weighted_le {c L₀ η s w : ℝ} (hc : 0 < c) (hL₀ : 1 ≤ L₀)
    (hw : 0 ≤ w) (htail : (2 / (1 - rExp (-c))) * rExp (-c * L₀) ≤ η)
    (u : ℤ → ℂ) (g_val : ℂ) (hu_sum : Summable u) (hu_eq : (∑' j : ℤ, u j) = g_val)
    (hu_bd : ∀ j : ℤ, ‖u j‖ * w ≤ rExp (-c * ((j : ℝ) + s) ^ 2))
    (N : ℤ) (hsN : |s| + L₀ ≤ (N : ℝ)) :
    ‖g_val - ∑ j ∈ Finset.Icc (-N) N, u j‖ * w ≤ η := by
  let P : Set ℤ := (Finset.Icc (-N) N : Set ℤ)ᶜ
  have hdiff : g_val - ∑ j ∈ Finset.Icc (-N) N, u j = ∑' j : P, u j.1 := by
    have hsplit := hu_sum.sum_add_tsum_compl (s := Finset.Icc (-N) N)
    rw [hu_eq] at hsplit
    exact (eq_sub_of_add_eq' hsplit).symm
  have hnorm_tsum : ‖g_val - ∑ j ∈ Finset.Icc (-N) N, u j‖ ≤ ∑' j : P, ‖u j.1‖ := by
    rw [hdiff]
    exact norm_tsum_le_tsum_norm (hu_sum.norm.comp_injective Subtype.val_injective)
  have hsum_tail : Summable (fun j : P ↦ rExp (-c * ((j.1 : ℝ) + s) ^ 2)) :=
    (summable_exp_neg_mul_sq_shift hc s).comp_injective Subtype.val_injective
  have hsum_norm : Summable (fun j : P ↦ ‖u j.1‖ * w) :=
    Summable.of_nonneg_of_le (fun _ ↦ mul_nonneg (norm_nonneg _) hw) (fun j ↦ hu_bd j.1) hsum_tail
  have hmul_le : ‖g_val - ∑ j ∈ Finset.Icc (-N) N, u j‖ * w ≤ ∑' j : P, ‖u j.1‖ * w := by
    calc ‖g_val - ∑ j ∈ Finset.Icc (-N) N, u j‖ * w
        ≤ (∑' j : P, ‖u j.1‖) * w := mul_le_mul_of_nonneg_right hnorm_tsum hw
      _ = ∑' j : P, ‖u j.1‖ * w := tsum_mul_right.symm
  have htsum_le : (∑' j : P, ‖u j.1‖ * w) ≤ ∑' j : P, rExp (-c * ((j.1 : ℝ) + s) ^ 2) :=
    hsum_norm.tsum_le_tsum (fun j ↦ hu_bd j.1) hsum_tail
  have htail_le : (∑' j : P, rExp (-c * ((j.1 : ℝ) + s) ^ 2)) ≤ η := by
    refine tsum_subtype_exp_neg_mul_sq_le_tail hc hL₀ htail s (P := P) fun j hj ↦ ?_
    simp only [P, mem_compl_iff, SetLike.mem_coe, Finset.mem_Icc, not_and_or, not_le] at hj
    rcases hj with hlt | hgt
    · have : (j : ℝ) ≤ -(N : ℝ) - 1 := by exact_mod_cast (by omega : j ≤ -N - 1)
      exact (by linarith [le_abs_self s] : L₀ ≤ -((j : ℝ) + s)).trans (neg_le_abs _)
    · have : (N : ℝ) + 1 ≤ (j : ℝ) := by exact_mod_cast (by omega : N + 1 ≤ j)
      exact (by linarith [neg_abs_le s] : L₀ ≤ (j : ℝ) + s).trans (le_abs_self _)
  exact hmul_le.trans (htsum_le.trans htail_le)

private lemma cesaro_S_N_inner {α ν L₀ η : ℝ} (hα : 0 < α) (hL₀ : 1 ≤ L₀)
    (htail : (2 / (1 - rExp (-(π ^ 2 / α)))) * rExp (-(π ^ 2 / α) * L₀) ≤ η)
    {g : ℂ → ℂ} (hg : MemCylinderFockInf α ν g) (hg_norm : cylinderFockInfNorm α g = 1)
    (N : ℤ) (z : ℂ) (huN : |ν + (α / π) * z.im| + L₀ ≤ (N : ℝ)) :
    ‖g z - ∑ j ∈ Finset.Icc (-N) N, fockInfCoeff α ν g j * fMode α ν j z‖ * wgt α z ≤ η := by
  have hcoeff_bd : ∀ j : ℤ, ‖fockInfCoeff α ν g j‖ ≤ rExp (-π ^ 2 * ((j : ℝ) + ν) ^ 2 / α) :=
    fun j ↦ by have h1 := norm_fockInfCoeff_le hα hg j; rwa [hg_norm, one_mul] at h1
  exact tsum_sub_sum_Icc_weighted_le (div_pos (sq_pos_of_pos Real.pi_pos) hα) hL₀
    (Real.exp_pos _).le htail (fun j ↦ fockInfCoeff α ν g j * fMode α ν j z) (g z)
    (summable_fockMode_of_le hα hcoeff_bd z) (tsum_fockInfCoeff_eq hα hg z)
    (fun j ↦ fockMode_weighted_le_exp_exact hα hcoeff_bd j z) N huN

private lemma cesaro_phi_pointwise_le {α η C_unif u L₀_r : ℝ} {K : ℕ}
    {idxSet : Finset ℕ} (hidx_card : idxSet.card = K) (hK_pos : 0 < K)
    (hL₀ : 1 ≤ L₀_r) (hη : 0 < η) (hCK : 2 * C_unif ≤ (K : ℝ) * (4 * η))
    (N_of : ℕ → ℤ) (hN_cast : ∀ m : ℕ, (N_of m : ℝ) = (2 * (m : ℝ) + 1) * L₀_r)
    (g_val : ℂ) (S_val : ℤ → ℂ) (Φ_val : ℂ) (z : ℂ)
    (hΦ_le : ‖Φ_val‖ * wgt α z ≤ (1 / (K : ℝ)) * ∑ m ∈ idxSet, ‖S_val (N_of m)‖ * wgt α z)
    (hS_unif : ∀ m ∈ idxSet, ‖S_val (N_of m)‖ * wgt α z ≤ C_unif)
    (hS_outer : ∀ m ∈ idxSet, (N_of m : ℝ) + L₀_r ≤ |u| → ‖S_val (N_of m)‖ * wgt α z ≤ 4 * η)
    (hS_inner : ∀ m ∈ idxSet, |u| + L₀_r ≤ (N_of m : ℝ) →
      ‖g_val - S_val (N_of m)‖ * wgt α z ≤ η) :
    ‖Φ_val‖ * wgt α z ≤ ‖g_val‖ * wgt α z + 9 * η := by
  obtain ⟨m₀_w, hm₀_w⟩ := Finset.card_pos.mp (hidx_card.symm ▸ hK_pos)
  have hC_nn : 0 ≤ C_unif :=
    (mul_nonneg (norm_nonneg _) (Real.exp_pos _).le).trans (hS_unif m₀_w hm₀_w)
  let bad : Finset ℕ := idxSet.filter fun m ↦ ¬ (|u| + (L₀_r + 1) ≤ (N_of m : ℝ)) ∧
      ¬ ((N_of m : ℝ) + (L₀_r + 1) ≤ |u|)
  have hbad_card : bad.card ≤ 2 := by
    have hcard := card_int_Ioo_le_two
      (a := (|u| - (L₀_r + 1) - L₀_r) / (2 * L₀_r))
      (b := (|u| + (L₀_r + 1) - L₀_r) / (2 * L₀_r))
      (by rw [← sub_div, div_le_iff₀ (by positivity)]; linarith) (bad.image Nat.cast) fun w hw ↦ by
        obtain ⟨m, hm, rfl⟩ := Finset.mem_image.mp hw
        obtain ⟨_, h1, h2⟩ := Finset.mem_filter.mp hm; push Not at h1 h2; rw [hN_cast] at h1 h2
        have h1' : |u| - (L₀_r + 1) - L₀_r < 2 * L₀_r * (m : ℝ) := by linarith
        have h2' : 2 * L₀_r * (m : ℝ) < |u| + (L₀_r + 1) - L₀_r := by linarith
        exact ⟨(div_lt_iff₀' (by positivity)).mpr h1', (lt_div_iff₀' (by positivity)).mpr h2'⟩
    rwa [Finset.card_image_of_injective _ Nat.cast_injective] at hcard
  let g_base : ℝ := ‖g_val‖ * wgt α z
  have hf_le : ∀ m ∈ idxSet,
      ‖S_val (N_of m)‖ * wgt α z - g_base ≤ if m ∈ bad then C_unif else 4 * η := fun m hm ↦ by
    by_cases hmb : m ∈ bad
    · simp only [hmb, ↓reduceIte]; exact sub_le_iff_le_add.mpr
        ((hS_unif m hm).trans (le_add_of_nonneg_right (by positivity)))
    · simp only [hmb, ↓reduceIte]
      have hnot_b : |u| + (L₀_r + 1) ≤ (N_of m : ℝ) ∨ (N_of m : ℝ) + (L₀_r + 1) ≤ |u| := by
        by_contra hnor; rw [not_or] at hnor; exact hmb (Finset.mem_filter.mpr ⟨hm, hnor⟩)
      rcases hnot_b with hin | hout
      · have hsub : ‖S_val (N_of m)‖ * wgt α z - g_base ≤ ‖g_val - S_val (N_of m)‖ * wgt α z := by
          dsimp [g_base]; rw [← sub_mul, norm_sub_rev]
          exact mul_le_mul_of_nonneg_right (norm_sub_norm_le _ _) (Real.exp_pos _).le
        linarith [hS_inner m hm (by linarith)]
      · exact sub_le_iff_le_add.mpr
          ((hS_outer m hm (by linarith)).trans (le_add_of_nonneg_right (by positivity)))
  have hsum : ∑ m ∈ idxSet, (‖S_val (N_of m)‖ * wgt α z - g_base) ≤ (K : ℝ) * (8 * η) := by
    have h1 := Finset.sum_le_sum fun m hm ↦ (hf_le m hm).trans (by
      split_ifs <;> linarith :
        (if m ∈ bad then C_unif else 4 * η) ≤ (if m ∈ bad then C_unif else 0) + 4 * η)
    rw [Finset.sum_add_distrib, ← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul,
      Finset.sum_const, nsmul_eq_mul, hidx_card] at h1
    have hbc : ((idxSet.filter (· ∈ bad)).card : ℝ) ≤ (2 : ℕ) :=
      Nat.cast_le.mpr ((Finset.card_le_card fun _ hx ↦ (Finset.mem_filter.mp hx).2).trans hbad_card)
    have hmul : ((idxSet.filter (· ∈ bad)).card : ℝ) * C_unif ≤ 2 * C_unif := by
      simpa using mul_le_mul_of_nonneg_right hbc hC_nn
    linarith
  have havg : (1 / (K : ℝ)) * ∑ m ∈ idxSet, (‖S_val (N_of m)‖ * wgt α z - g_base) ≤ 8 * η := by
    rw [one_div, inv_mul_le_iff₀ (by positivity)]; exact hsum
  have hsum_eq : (1 / (K : ℝ)) * ∑ m ∈ idxSet, (‖S_val (N_of m)‖ * wgt α z - g_base) =
      ((1 / (K : ℝ)) * ∑ m ∈ idxSet, ‖S_val (N_of m)‖ * wgt α z) - g_base := by
    rw [Finset.sum_sub_distrib, Finset.sum_const, nsmul_eq_mul, hidx_card, mul_sub,
      ← mul_assoc, one_div, inv_mul_cancel₀ (by positivity : (K : ℝ) ≠ 0), one_mul]
  exact sub_le_iff_le_add.mp (by linarith [hΦ_le, hsum_eq, havg])

/-- Quantitative Cesàro finite-mode approximation for unit-norm functions in
`F_{\infty,\nu}^\alpha` with horizontal-band localization. -/
theorem exists_cesaro_fockMode_approx {α ν η : ℝ} (hα : 0 < α) (hη : 0 < η)
    {g : ℂ → ℂ} (hg : MemCylinderFockInf α ν g) (hg_norm : cylinderFockInfNorm α g = 1)
    (ξ₀ : ℂ) :
    let c : ℝ := π ^ 2 / α
    let C_unif : ℝ := 4 * (2 + 2 / (1 - Real.exp (-c)))
    let B_ν : ℝ := |ν| + (α / π) * |ξ₀.im| + 1
    ∃ (L₀ N_max : ℤ) (R_band : ℝ) (a_coeff : ℤ → ℂ) (Φ : ℂ → ℂ),
      1 ≤ (L₀ : ℝ) ∧
      (L₀ : ℝ) ≤ |Real.log (η / (2 / (1 - Real.exp (-(c / 2)))))| / (c / 2) + 2 ∧
      (2 / (1 - Real.exp (-(c / 2)))) * Real.exp (-(c / 2) * (L₀ : ℝ)) ≤ η ∧
      (N_max : ℝ) ≤ 4 * B_ν + (2 * (C_unif + 3) * (1 / η + 1) + 7) * (L₀ : ℝ) ∧
      R_band = (π / α) * ((N_max : ℝ) + (L₀ : ℝ) + B_ν) + 2 ∧
      Φ = (fun z : ℂ ↦ ∑ j ∈ Finset.Icc (-N_max) N_max,
        a_coeff j * Complex.exp (((α / 2 : ℝ) : ℂ) * z ^ 2 +
          2 * π * I * ((j : ℂ) + (ν : ℂ)) * z)) ∧
      0 < R_band ∧ MemCylinderFockInf α ν Φ ∧ cylinderFockInfNorm α Φ ≤ C_unif ∧
      (∀ j : ℤ, ‖a_coeff j‖ ≤ Real.exp (-π ^ 2 * ((j : ℝ) + ν) ^ 2 / α)) ∧
      ‖g ξ₀‖ * Real.exp (-(α / 2) * ‖ξ₀‖ ^ 2) ≤
        ‖Φ ξ₀‖ * Real.exp (-(α / 2) * ‖ξ₀‖ ^ 2) + η ∧
      (∀ z : ℂ, R_band ≤ |z.im| → ‖Φ z‖ * Real.exp (-(α / 2) * ‖z‖ ^ 2) ≤ 4 * η) ∧
      (∀ z : ℂ, ‖Φ z‖ * Real.exp (-(α / 2) * ‖z‖ ^ 2) ≤
        ‖g z‖ * Real.exp (-(α / 2) * ‖z‖ ^ 2) + 9 * η) := by
  classical
  intro c C_unif B_ν
  have hc : 0 < c := div_pos (sq_pos_of_pos Real.pi_pos) hα
  have h1m := one_sub_exp_neg_pos hc; have h1m2 := one_sub_exp_neg_pos (half_pos hc)
  have hC_pos : 0 < C_unif := by dsimp [C_unif]; positivity
  have hB_pos : 0 < B_ν := by dsimp [B_ν]; positivity
  let pre_t : ℝ := 2 / (1 - rExp (-(c / 2))); have hpre : 0 < pre_t := by positivity
  let L₀ : ℤ := (⌈|Real.log (η / pre_t)| / (c / 2) + 1⌉₊ : ℤ)
  have hL₀ : 1 ≤ (L₀ : ℝ) := by
    have := Nat.le_ceil (|Real.log (η / pre_t)| / (c / 2) + 1)
    dsimp [L₀]; push_cast; linarith [show 0 ≤ |Real.log (η / pre_t)| / (c / 2) by positivity]
  have hL₀_hi : (L₀ : ℝ) ≤ |Real.log (η / pre_t)| / (c / 2) + 2 := by
    have := Nat.ceil_lt_add_one (by positivity : 0 ≤ |Real.log (η / pre_t)| / (c / 2) + 1)
    dsimp [L₀]; push_cast; linarith
  have htail_half : pre_t * rExp (-(c / 2) * (L₀ : ℝ)) ≤ η := by
    have h1 : |Real.log (η / pre_t)| / (c / 2) ≤ (L₀ : ℝ) := by
      have hceil := Nat.le_ceil (|Real.log (η / pre_t)| / (c / 2) + 1)
      dsimp [L₀]; push_cast; linarith
    have h2 : |Real.log (η / pre_t)| ≤ (c / 2) * (L₀ : ℝ) := (div_le_iff₀' (half_pos hc)).mp h1
    have hneg : -(c / 2) * (L₀ : ℝ) ≤ Real.log (η / pre_t) := by linarith [(abs_le.mp h2).1]
    exact (mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr hneg) hpre.le).trans_eq
      (by rw [Real.exp_log (div_pos hη hpre), mul_div_cancel₀ _ hpre.ne'])
  have htail : (2 / (1 - rExp (-c))) * rExp (-c * (L₀ : ℝ)) ≤ η := htail_half.trans'
    (mul_le_mul (div_le_div_of_nonneg_left zero_le_two h1m2
      (sub_le_sub_left (Real.exp_le_exp.mpr (by linarith)) 1))
      (Real.exp_le_exp.mpr (by nlinarith)) (Real.exp_pos _).le (by positivity))
  let K : ℕ := Nat.ceil (C_unif / η) + 2; let m₀ : ℕ := Nat.floor (2 * B_ν / (L₀ : ℝ)) + 2
  let idxSet : Finset ℕ := Finset.Icc (m₀ + 1) (m₀ + K)
  let N_of : ℕ → ℤ := fun m ↦ (2 * (m : ℤ) + 1) * L₀; let N_max : ℤ := N_of (m₀ + K)
  let R_band : ℝ := (π / α) * ((N_max : ℝ) + (L₀ : ℝ) + B_ν) + 2
  let a_coeff : ℤ → ℂ := fun j ↦ ((1 / (K : ℝ) : ℝ) : ℂ) *
    ((idxSet.filter fun m ↦ j ∈ Finset.Icc (-N_of m) (N_of m)).card : ℂ) * fockInfCoeff α ν g j
  let Φ : ℂ → ℂ := fun z ↦ ∑ j ∈ Finset.Icc (-N_max) N_max, a_coeff j * fMode α ν j z
  have hK_pos : 0 < K := by dsimp [K]; positivity
  have hidx_card : idxSet.card = K := by dsimp [idxSet]; rw [Nat.card_Icc]; omega
  have hN_cast : ∀ m : ℕ, (N_of m : ℝ) = (2 * (m : ℝ) + 1) * (L₀ : ℝ) := fun m ↦ by
    dsimp [N_of]; push_cast; ring
  have hR_band : 0 < R_band := by
    have : 0 ≤ (N_max : ℝ) := by dsimp [N_max]; rw [hN_cast]; positivity
    dsimp [R_band]; positivity
  have hcoeff_bd : ∀ j : ℤ, ‖fockInfCoeff α ν g j‖ ≤ rExp (-π ^ 2 * ((j : ℝ) + ν) ^ 2 / α) :=
    fun j ↦ by have h1 := norm_fockInfCoeff_le hα hg j; rwa [hg_norm, one_mul] at h1
  let mode : ℤ → ℂ → ℂ := fun j z ↦ fockInfCoeff α ν g j * fMode α ν j z
  let S_N : ℤ → ℂ → ℂ := fun N z ↦ ∑ j ∈ Finset.Icc (-N) N, mode j z
  let u_p : ℝ → ℝ := fun y ↦ ν + (α / π) * y
  have hS_unif : ∀ (N : ℤ) (z : ℂ), ‖S_N N z‖ * wgt α z ≤ C_unif :=
    fun N z ↦ cesaro_S_N_unif hα hg hg_norm N z
  have hS_outer : ∀ (N : ℤ) (z : ℂ), (N : ℝ) + (L₀ : ℝ) ≤ |u_p z.im| →
      ‖S_N N z‖ * wgt α z ≤ 4 * η :=
    fun N z hzN ↦ cesaro_S_N_outer hα hL₀ htail hg hg_norm N z hzN
  have hS_inner : ∀ (N : ℤ) (z : ℂ), |u_p z.im| + (L₀ : ℝ) ≤ (N : ℝ) →
      ‖g z - S_N N z‖ * wgt α z ≤ η :=
    fun N z huN ↦ cesaro_S_N_inner hα hL₀ htail hg hg_norm N z huN
  have hm_le_max : ∀ m ∈ idxSet, N_of m ≤ N_max := fun m hm ↦ by
    have : (m : ℤ) ≤ (m₀ + K : ℕ) := by exact_mod_cast (Finset.mem_Icc.mp hm).2
    have hL₀_nn : (0 : ℤ) ≤ L₀ := by exact_mod_cast (by linarith [hL₀] : (0 : ℝ) ≤ (L₀ : ℝ))
    dsimp [N_max, N_of]; exact mul_le_mul_of_nonneg_right (by omega) hL₀_nn
  have hΦ_eq_avg : ∀ z : ℂ, Φ z = ((1 / (K : ℝ) : ℝ) : ℂ) * ∑ m ∈ idxSet, S_N (N_of m) z :=
    fun z ↦ by
      dsimp [Φ, S_N, mode, a_coeff]
      have hswap : ∀ m ∈ idxSet, (∑ j ∈ Finset.Icc (-N_of m) (N_of m),
          fockInfCoeff α ν g j * fMode α ν j z) =
          ∑ j ∈ Finset.Icc (-N_max) N_max, (if j ∈ Finset.Icc (-N_of m) (N_of m) then 1 else 0) *
            (fockInfCoeff α ν g j * fMode α ν j z) := fun m hm ↦ by
        simp_rw [boole_mul]; rw [← Finset.sum_filter, Finset.filter_mem_eq_inter,
          Finset.inter_eq_right.mpr (Finset.Icc_subset_Icc (neg_le_neg (hm_le_max m hm))
            (hm_le_max m hm))]
      simp_rw [Finset.sum_congr rfl hswap]; rw [Finset.sum_comm, Finset.mul_sum]
      refine Finset.sum_congr rfl fun j _ ↦ ?_; rw [← Finset.sum_mul]; simp only [Finset.sum_boole]
      ring
  have hΦ_le_avg : ∀ z : ℂ,
      ‖Φ z‖ * wgt α z ≤ (1 / (K : ℝ)) * ∑ m ∈ idxSet, ‖S_N (N_of m) z‖ * wgt α z := fun z ↦ by
    rw [hΦ_eq_avg z, norm_mul, norm_ofReal_nn (by positivity), mul_assoc]
    exact mul_le_mul_of_nonneg_left ((mul_le_mul_of_nonneg_right (norm_sum_le idxSet _)
      (Real.exp_pos _).le).trans_eq (Finset.sum_mul _ _ _)) (by positivity : 0 ≤ 1 / (K : ℝ))
  have hΦ_avg_bd : ∀ (z : ℂ) (B : ℝ), (∀ m ∈ idxSet, ‖S_N (N_of m) z‖ * wgt α z ≤ B) →
      ‖Φ z‖ * wgt α z ≤ B := fun z B hB ↦ (hΦ_le_avg z).trans (by
    rw [one_div, inv_mul_le_iff₀ (by positivity)]
    exact (Finset.sum_le_sum hB).trans_eq (by simp [hidx_card]))
  have hΦ_mem : MemCylinderFockInf α ν Φ := by
    have hmode_mem : ∀ j : ℤ, MemCylinderFockInf α ν (mode j) :=
      fun j ↦ memCylinderFockInf_fockMode hα (fockInfCoeff α ν g j) j
    refine ⟨by rw [funext hΦ_eq_avg]; exact (Differentiable.fun_sum fun m _ ↦
      Differentiable.fun_sum fun j _ ↦ (hmode_mem j).1).const_mul _, fun z k ↦ ?_,
      ⟨C_unif, by rintro _ ⟨z, _, rfl⟩; exact hΦ_avg_bd z C_unif fun m _ ↦ hS_unif (N_of m) z⟩⟩
    simp only [hΦ_eq_avg, Finset.mul_sum, S_N]
    refine Finset.sum_congr rfl fun m _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
    rw [(hmode_mem j).2.1 z k]; ring
  have hΦ_norm_le : cylinderFockInfNorm α Φ ≤ C_unif := by
    rw [cylinderFockInfNorm_def]; refine Real.sSup_le ?_ (by positivity)
    rintro _ ⟨w, _, rfl⟩; exact hΦ_avg_bd w C_unif fun m _ ↦ hS_unif (N_of m) w
  have ha_norm : ∀ j : ℤ, ‖a_coeff j‖ ≤ rExp (-π ^ 2 * ((j : ℝ) + ν) ^ 2 / α) := fun j ↦ by
    dsimp [a_coeff]; rw [norm_mul, norm_mul, norm_ofReal_nn (by positivity), Complex.norm_natCast]
    have hcard_le : ((idxSet.filter fun m ↦ j ∈ Finset.Icc (-N_of m) (N_of m)).card : ℝ) ≤ K :=
      by exact_mod_cast (Finset.card_filter_le _ _).trans_eq hidx_card
    exact (mul_le_mul (mul_le_mul_of_nonneg_left hcard_le (by positivity)) (hcoeff_bd j)
      (norm_nonneg _) (by positivity)).trans_eq (by field_simp [show (K : ℝ) ≠ 0 by positivity])
  have hm₀_bd : 2 * B_ν ≤ (m₀ : ℝ) * (L₀ : ℝ) := (div_le_iff₀ (by positivity)).mp
    (by dsimp [m₀]; push_cast; linarith [(Nat.lt_floor_add_one (2 * B_ν / (L₀ : ℝ))).le])
  have hNmax_le : (N_max : ℝ) ≤ 4 * B_ν + (2 * (C_unif + 3) * (1 / η + 1) + 7) * (L₀ : ℝ) := by
    have hK_le : (K : ℝ) ≤ (C_unif + 3) * (1 / η + 1) := by
      have := Nat.ceil_lt_add_one (by positivity : 0 ≤ C_unif / η)
      have : 0 ≤ 1 / η := by positivity
      dsimp [K]; push_cast; nlinarith [show C_unif / η = C_unif * (1 / η) by ring]
    have hm₀_le : (m₀ : ℝ) ≤ 2 * B_ν / (L₀ : ℝ) + 3 := by
      dsimp [m₀]; push_cast; linarith [Nat.floor_le (by positivity : 0 ≤ 2 * B_ν / (L₀ : ℝ))]
    have h1 : (2 * B_ν / (L₀ : ℝ)) * (L₀ : ℝ) = 2 * B_ν := div_mul_cancel₀ _ (by linarith)
    rw [show (N_max : ℝ) = (N_of (m₀ + K) : ℝ) from rfl, hN_cast]; push_cast
    calc (2 * ((m₀ : ℝ) + (K : ℝ)) + 1) * (L₀ : ℝ)
        ≤ (2 * (2 * B_ν / (L₀ : ℝ) + 3 + (C_unif + 3) * (1 / η + 1)) + 1) * (L₀ : ℝ) := by
          nlinarith [hL₀]
      _ = 4 * B_ν + (2 * (C_unif + 3) * (1 / η + 1) + 7) * (L₀ : ℝ) := by linear_combination 2 * h1
  have hξ₀_im : |u_p ξ₀.im| ≤ B_ν := by
    have htri := abs_add_le ν ((α / π) * ξ₀.im)
    rw [abs_mul, abs_of_pos (div_pos hα Real.pi_pos)] at htri; dsimp [u_p, B_ν]; linarith
  have hΦ_ξ₀ : ‖g ξ₀‖ * wgt α ξ₀ ≤ ‖Φ ξ₀‖ * wgt α ξ₀ + η := by
    have hK_ne : (K : ℝ) ≠ 0 := by positivity
    have hdiff_Φ : g ξ₀ - Φ ξ₀ =
        ((1 / (K : ℝ) : ℝ) : ℂ) * ∑ m ∈ idxSet, (g ξ₀ - S_N (N_of m) ξ₀) := by
      rw [hΦ_eq_avg ξ₀, Finset.sum_sub_distrib, Finset.sum_const, hidx_card, nsmul_eq_mul,
        mul_sub, ← mul_assoc, ← ofReal_natCast, ← ofReal_mul, one_div_mul_cancel hK_ne,
        ofReal_one, one_mul]
    have hΦ_diff_bd : ‖g ξ₀ - Φ ξ₀‖ * wgt α ξ₀ ≤ η := by
      rw [hdiff_Φ, norm_mul, norm_ofReal_nn (by positivity), mul_assoc]
      have hsum : ∑ m ∈ idxSet, ‖g ξ₀ - S_N (N_of m) ξ₀‖ * wgt α ξ₀ ≤ (K : ℝ) * η :=
        (Finset.sum_le_sum fun m hm ↦ hS_inner (N_of m) ξ₀ (by
          have hm_ge : (m₀ : ℝ) + 1 ≤ (m : ℝ) := by exact_mod_cast (Finset.mem_Icc.mp hm).1
          rw [hN_cast]; nlinarith [hξ₀_im, hm₀_bd, hL₀, hB_pos])).trans_eq (by
            rw [Finset.sum_const, nsmul_eq_mul, hidx_card])
      have hbd1 := ((mul_le_mul_of_nonneg_right (norm_sum_le idxSet _)
        (Real.exp_pos _).le).trans_eq (Finset.sum_mul _ _ _)).trans hsum
      have hdiv := (div_le_iff₀ (by positivity : (0 : ℝ) < K)).mpr (by linarith :
        ‖∑ m ∈ idxSet, (g ξ₀ - S_N (N_of m) ξ₀)‖ * wgt α ξ₀ ≤ η * (K : ℝ))
      linarith [show (1 / (K : ℝ)) * ‖∑ m ∈ idxSet, (g ξ₀ - S_N (N_of m) ξ₀)‖ * wgt α ξ₀ =
        (‖∑ m ∈ idxSet, (g ξ₀ - S_N (N_of m) ξ₀)‖ * wgt α ξ₀) / (K : ℝ) by ring]
    have hsub := mul_le_mul_of_nonneg_right (norm_sub_norm_le (g ξ₀) (Φ ξ₀))
      (Real.exp_pos (-(α / 2) * ‖ξ₀‖ ^ 2)).le
    rw [sub_mul] at hsub; exact (by linarith : ‖g ξ₀‖ * wgt α ξ₀ ≤ ‖Φ ξ₀‖ * wgt α ξ₀ + η)
  have hΦ_outer : ∀ z : ℂ, R_band ≤ |z.im| → ‖Φ z‖ * wgt α z ≤ 4 * η :=
    fun z hz ↦ hΦ_avg_bd z (4 * η) fun m hm ↦ hS_outer (N_of m) z (by
      have hm_le : (N_of m : ℝ) ≤ (N_max : ℝ) := by exact_mod_cast hm_le_max m hm
      have h2 := mul_le_mul_of_nonneg_left hz (div_nonneg hα.le Real.pi_pos.le)
      dsimp [R_band] at h2
      rw [show (α / π) * ((π / α) * ((N_max : ℝ) + (L₀ : ℝ) + B_ν) + 2) =
        (N_max : ℝ) + (L₀ : ℝ) + B_ν + 2 * (α / π) by field_simp [hα.ne', Real.pi_pos.ne']] at h2
      have hsub := abs_sub_abs_le_abs_sub ((α / π) * z.im) (-ν)
      rw [abs_mul, abs_of_pos (div_pos hα Real.pi_pos), abs_neg, sub_neg_eq_add, add_comm] at hsub
      have hB_ge : |ν| ≤ B_ν := by dsimp [B_ν]; linarith [show 0 ≤ (α / π) * |ξ₀.im| by positivity]
      linarith [div_pos hα Real.pi_pos])
  have hCK : 2 * C_unif ≤ (K : ℝ) * (4 * η) := by
    have hK1 : C_unif / η ≤ (K : ℝ) :=
      (Nat.le_ceil (C_unif / η)).trans (by dsimp [K]; push_cast; linarith)
    nlinarith [(div_le_iff₀ hη).mp hK1]
  refine ⟨L₀, N_max, R_band, a_coeff, Φ, hL₀, hL₀_hi, htail_half, hNmax_le, rfl, rfl,
    hR_band, hΦ_mem, hΦ_norm_le, ha_norm, hΦ_ξ₀, hΦ_outer, fun z ↦ ?_⟩
  exact cesaro_phi_pointwise_le hidx_card hK_pos hL₀ hη hCK N_of hN_cast (g z) (fun N ↦ S_N N z)
    (Φ z) z (hΦ_le_avg z) (fun m _ ↦ hS_unif (N_of m) z) (fun m _ h ↦ hS_outer (N_of m) z h)
    (fun m _ h ↦ hS_inner (N_of m) z h)

/-- Converse of Lemma 2: if `Z` is a sampling set for
`\mathcal{F}_{\infty,\nu}^\alpha(\mathbb{C}/\mathbb{Z})`, then every cylindrical weak limit
`Z₀ \in W(Z)` is a uniqueness set for `\mathcal{F}_{\infty,\nu}^\alpha(\mathbb{C}/\mathbb{Z})`. -/
theorem IsCylinderWeakLimitSet.isCylinderFockInfUniquenessSet_of_isCylinderFockInfSamplingSet
    {α ν : ℝ} (hα : 0 < α) {Z Z₀ : Set ℂ} (hZ : IsCylinderFockInfSamplingSet α ν Z)
    (hlim : IsCylinderWeakLimitSet α Z Z₀) :
    IsCylinderFockInfUniquenessSet α ν Z₀ := by
  obtain ⟨_, M, hM, hSamp⟩ := (isCylinderFockInfSamplingSet_def α ν Z).mp hZ
  obtain ⟨w, φ, _, hw_grid, hlim_seq⟩ := (isCylinderWeakLimitSet_def α Z Z₀).mp hlim
  refine (isCylinderFockInfUniquenessSet_def α ν Z₀).mpr
    ⟨((isCylinderWeakLimit_def _ _).mp hlim_seq).1, fun G hG hG_zero ↦ ?_⟩
  by_contra hG_ne
  have hG_pos : 0 < cylinderFockInfNorm α G := lt_of_le_of_ne (cylinderFockInfNorm_nonneg α G)
    (Ne.symm fun h0 ↦ hG_ne (eq_zero_of_cylinderFockInfNorm_eq_zero hG h0))
  obtain ⟨hg_mem, hg_norm⟩ := scale_memCylinderFockInf (inv_pos.mpr hG_pos) hG
  let g : ℂ → ℂ := fun z ↦ (((cylinderFockInfNorm α G)⁻¹ : ℝ) : ℂ) * G z
  replace hg_mem : MemCylinderFockInf α ν g := hg_mem
  replace hg_norm : cylinderFockInfNorm α g = 1 := hg_norm.trans (inv_mul_cancel₀ hG_pos.ne')
  have hg_zero : ∀ z ∈ Z₀, g z = 0 := fun z hz ↦ by simp [g, hG_zero z hz]
  obtain ⟨ξ, _, hξ_lb⟩ := exists_strip_gt_half hg_norm
  let c : ℝ := π ^ 2 / α; have hc : 0 < c := by positivity
  have h1m := one_sub_exp_neg_pos hc
  let C_unif : ℝ := 4 * (2 + 2 / (1 - rExp (-c)))
  have hC_pos : 0 < C_unif := by dsimp [C_unif]; positivity
  let η : ℝ := min (1 / (40 * M)) (1 / 16); have hη : 0 < η := by positivity
  obtain ⟨_, _, R_band, _, Φ, _, _, _, _, _, _, hR_band, hΦ_mem, hΦ_norm_le, _, hΦ_ξ,
    hΦ_outer, hΦ_all⟩ := exists_cesaro_fockMode_approx hα hη hg_mem hg_norm ξ
  let r₀ : ℝ := min 1 (η / ((rExp (2 * α) + α) * C_unif + 1)); have hr₀ : 0 < r₀ := by positivity
  obtain ⟨N, hN⟩ := ((isCylinderWeakLimit_def _ _).mp hlim_seq).2.2 (R_band + 1)
    (by linarith) r₀ hr₀
  obtain ⟨m_N, hm_N⟩ := hw_grid (φ N)
  have hΨ_bound :
      cylinderFockInfNorm α Φ ≤ M * cylinderSampleInfNorm α (reduceStripShift (w (φ N)) Z) Φ := by
    let F := cylinderWeylRaw α (-w (φ N)) Φ
    have hnu : ν - (α / π) * (-w (φ N)).im = ν + ((m_N : ℤ) : ℝ) := by
      simp only [neg_im, hm_N]; field_simp [hα.ne', Real.pi_pos.ne']; ring
    have hF : MemCylinderFockInf α ν F :=
      (memCylinderFockInf_add_int_nu m_N).mp (hnu ▸ (memCylinderFockInf_cylinderWeylRaw hΦ_mem _).1)
    rw [show Φ = cylinderWeylRaw α (w (φ N)) F from funext fun z ↦
        (cylinderWeylRaw_cancel_right α _ Φ z).symm,
      (memCylinderFockInf_cylinderWeylRaw hF _).2,
      cylinderSampleInfNorm_cylinderWeylRaw_reduceStripShift hF.2.1 _ Z]
    exact hSamp F hF
  have hΦ_lb : 7 / 16 ≤ cylinderFockInfNorm α Φ := by
    have : η ≤ 1 / 16 := min_le_right _ _; linarith [hΦ_mem.norm_mul_exp_le ξ]
  have hΦ_samp : cylinderSampleInfNorm α (reduceStripShift (w (φ N)) Z) Φ ≤ 10 * η := by
    rw [cylinderSampleInfNorm_def]; refine Real.sSup_le ?_ (by positivity)
    rintro _ ⟨ζ, hζ, rfl⟩
    by_cases him : R_band ≤ |ζ.im|
    · exact (hΦ_outer ζ him).trans (by linarith)
    · push Not at him
      obtain ⟨z₀, hz₀, k, hdist⟩ := (hN N le_rfl).1 ζ hζ (by linarith)
      have hosc := hΦ_mem.norm_mul_exp_sub_le hα
        (dist_eq_norm ζ (z₀ + (k : ℂ)) ▸ hdist.le.trans (min_le_left _ _))
      rw [norm_mul_exp_add_int_of_isCylinderQuasiPeriodic hΦ_mem.2.1 z₀ k, ← dist_eq_norm] at hosc
      have hosc_bd : (rExp (2 * α) + α) * cylinderFockInfNorm α Φ * dist ζ (z₀ + (k : ℂ)) ≤ η :=
        (mul_le_mul (mul_le_mul_of_nonneg_left hΦ_norm_le (by positivity))
          hdist.le dist_nonneg (by positivity)).trans (by
          have h1 := (le_div_iff₀ (by positivity : 0 < (rExp (2 * α) + α) * C_unif + 1)).mp
            (min_le_right (1 : ℝ) (η / ((rExp (2 * α) + α) * C_unif + 1)))
          linarith)
      have hz₀_bd := hΦ_all z₀; rw [hg_zero z₀ hz₀, norm_zero, zero_mul, zero_add] at hz₀_bd
      linarith [(abs_sub_le_iff.mp hosc).1]
  have hM_mul := mul_le_mul_of_nonneg_left hΦ_samp hM.le
  have hMη : M * η ≤ 1 / 40 := by
    have h1 : η ≤ (1 / 40) / M := (min_le_left (1 / (40 * M)) (1 / 16)).trans_eq (by ring)
    have := (le_div_iff₀' hM).mp h1; linarith
  linarith


end Papers.arxiv_2412_21094
