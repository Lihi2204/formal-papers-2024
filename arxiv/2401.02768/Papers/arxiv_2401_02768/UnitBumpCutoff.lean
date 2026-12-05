module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Thalia D. Jeffres, Leonardo Solanilla,
   "Gauss Curvature Flow on Surfaces of Revolution -- The Noncompact Case", arXiv:2401.02768v1,
   https://arxiv.org/abs/2401.02768v1. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Analysis.SpecialFunctions.IntervalClamp
public import Papers.arxiv_2401_02768.InitialRegularization
public import Papers.arxiv_2401_02768.UniformSchauder

import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.MeanValue
import TauCeti.Analysis.Calculus.FDeriv.Prod

/-!
# Unit-Scale Spatial Bump Cutoff and Slab Hölder Helpers

Provides the unit-interval spatial cutoff `unitBumpInterval` and shared parabolic-slab Hölder,
Lipschitz, and slice-differentiability lemmas for Sections 3, 5, 6 of Jeffres & Solanilla
(`arXiv:2401.02768`), proved under standard Lean axioms (`propext`, `Classical.choice`,
`Quot.sound`):
1. `unitBumpInterval`: smooth cutoff `flatIntervalCutoff (9 / 8) (x - r₀)` equal to `1` on
   `[r₀ - 5 / 8, r₀ + 5 / 8]` and `0` for `|x - r₀| ≥ 7 / 8`, with `r₀`-independent `C³` bounds
   and uniform `CkHolderSpace 2 α ℝ ℝ` norm bound `unitBumpInterval_ckHolder_exists`.
2. Shared Euclidean-Lipschitz-to-parabolic-`HolderSpace`, product-Hölder, directional slice
   `ContDiffAt`, bilinear scaling (`smul_sub_smul_clm_loc`), and boundary PDE extension helpers
   used in `LocalizedSchauder.lean`.

## Source correspondence

* Sections 3, 5, 6 (`main.tex` L190, L329–336, L465–474): spatial localization cutoffs for
  finite-horizon and `T`-independent `H_{2+α}` Schauder estimates.
-/

public section

namespace Papers.arxiv_2401_02768

noncomputable section

open Filter Function Metric Set Topology
open TauCeti (CkHolderSpace HolderSpace ParabolicSpaceTime)
open scoped ContDiff NNReal

/-! ### 1. Unit-Scale Spatial Bump Cutoff -/

/-- Smooth spatial bump cutoff `flatIntervalCutoff (9 / 8) (x - r₀)` equal to `1` on
`[r₀ - 5 / 8, r₀ + 5 / 8]` and `0` for `|x - r₀| ≥ 7 / 8`. -/
def unitBumpInterval (r₀ x : ℝ) : ℝ :=
  flatIntervalCutoff (9 / 8) (x - r₀)

theorem unitBumpInterval_def (r₀ : ℝ) :
    unitBumpInterval r₀ = fun x ↦ flatIntervalCutoff (9 / 8) (x - r₀) := by
  rfl

@[simp]
theorem unitBumpInterval_apply (r₀ x : ℝ) :
    unitBumpInterval r₀ x = flatIntervalCutoff (9 / 8) (x - r₀) := by
  rfl

/-- `unitBumpInterval r₀` is `C^∞` for every center `r₀ : ℝ`. -/
theorem contDiff_unitBumpInterval (r₀ : ℝ) : ContDiff ℝ ∞ (unitBumpInterval r₀) := by
  rw [unitBumpInterval_def]
  exact (contDiff_flatIntervalCutoff (9 / 8)).comp (contDiff_id.sub contDiff_const)

/-- `unitBumpInterval r₀ x ∈ [0, 1]` everywhere. -/
theorem unitBumpInterval_mem_Icc (r₀ x : ℝ) : unitBumpInterval r₀ x ∈ Set.Icc (0 : ℝ) 1 :=
  flatIntervalCutoff_mem_Icc (9 / 8) (x - r₀)

/-- `unitBumpInterval r₀ x = 1` on `|x - r₀| ≤ 5 / 8`. -/
theorem unitBumpInterval_eq_one {r₀ x : ℝ} (hx : |x - r₀| ≤ 5 / 8) :
    unitBumpInterval r₀ x = 1 :=
  flatIntervalCutoff_eq_one (by linarith : |x - r₀| ≤ 9 / 8 - 1 / 2)

/-- `unitBumpInterval r₀ x = 0` whenever `7 / 8 ≤ |x - r₀|`. -/
theorem unitBumpInterval_eq_zero {r₀ x : ℝ} (hx : 7 / 8 ≤ |x - r₀|) :
    unitBumpInterval r₀ x = 0 :=
  flatIntervalCutoff_eq_zero (by linarith : 9 / 8 - 1 / 4 ≤ |x - r₀|)

private lemma unitBumpInterval_deriv_shift (r₀ x : ℝ) :
    deriv (unitBumpInterval r₀) x = deriv (flatIntervalCutoff (9 / 8)) (x - r₀) ∧
    deriv (deriv (unitBumpInterval r₀)) x = deriv (deriv (flatIntervalCutoff (9 / 8))) (x - r₀) ∧
    deriv (deriv (deriv (unitBumpInterval r₀))) x =
      deriv (deriv (deriv (flatIntervalCutoff (9 / 8)))) (x - r₀) := by
  let φ : ℝ → ℝ := flatIntervalCutoff (9 / 8)
  have hφ : ContDiff ℝ ∞ φ := contDiff_flatIntervalCutoff (9 / 8)
  have hφ1 : ContDiff ℝ ∞ (deriv φ) := (contDiff_infty_iff_deriv.mp hφ).2
  have hφ2 : ContDiff ℝ ∞ (deriv (deriv φ)) := (contDiff_infty_iff_deriv.mp hφ1).2
  have hd1 : ∀ y, deriv (unitBumpInterval r₀) y = deriv φ (y - r₀) := fun y ↦ by
    have h := ((hφ.differentiable (by simp) (y - r₀)).hasDerivAt).comp y
      ((hasDerivAt_id y).sub_const r₀)
    simpa [unitBumpInterval_def, Function.comp_def, φ] using h.deriv
  have hd2 : ∀ y, deriv (deriv (unitBumpInterval r₀)) y = deriv (deriv φ) (y - r₀) := fun y ↦ by
    rw [show deriv (unitBumpInterval r₀) = fun z ↦ deriv φ (z - r₀) from funext hd1]
    have h := ((hφ1.differentiable (by simp) (y - r₀)).hasDerivAt).comp y
      ((hasDerivAt_id y).sub_const r₀)
    simpa [Function.comp_def] using h.deriv
  have hd3 : deriv (deriv (deriv (unitBumpInterval r₀))) x =
      deriv (deriv (deriv φ)) (x - r₀) := by
    rw [show deriv (deriv (unitBumpInterval r₀)) = fun z ↦ deriv (deriv φ) (z - r₀) from
      funext hd2]
    have h := ((hφ2.differentiable (by simp) (x - r₀)).hasDerivAt).comp x
      ((hasDerivAt_id x).sub_const r₀)
    simpa [Function.comp_def] using h.deriv
  exact ⟨hd1 x, hd2 x, hd3⟩

/-- `r₀`-independent `C³` derivative bounds for `unitBumpInterval r₀`. -/
theorem unitBumpInterval_deriv_bounds :
    ∃ C₁ C₂ C₃ : ℝ, 0 ≤ C₁ ∧ 0 ≤ C₂ ∧ 0 ≤ C₃ ∧ ∀ r₀ x,
      |deriv (unitBumpInterval r₀) x| ≤ C₁ ∧
      |deriv (deriv (unitBumpInterval r₀)) x| ≤ C₂ ∧
      |deriv (deriv (deriv (unitBumpInterval r₀))) x| ≤ C₃ := by
  obtain ⟨K₁, K₂, K₃, hK₁, hK₂, hK₃, hbd⟩ := flatIntervalCutoff_deriv_bounds
  refine ⟨K₁, K₂, K₃, hK₁, hK₂, hK₃, fun r₀ x ↦ ?_⟩
  obtain ⟨e1, e2, e3⟩ := unitBumpInterval_deriv_shift r₀ x
  rw [e1, e2, e3]
  exact hbd (9 / 8) (x - r₀)

/-! ### 2. Shared Regularity, Hölder, and Cutoff Calculus Helpers -/

/-- Monotonicity `d ≤ d ^ α` for `0 ≤ d ≤ 1` and `α ≤ 1`. -/
theorem rpow_one_le_of_le_one_loc {d α : ℝ} (hd0 : 0 ≤ d) (hd1 : d ≤ 1)
    (hα1 : α ≤ 1) : d ≤ d ^ α := by
  rcases eq_or_lt_of_le hd0 with rfl | hd_pos
  · exact Real.rpow_nonneg le_rfl α
  · calc d = d ^ (1 : ℝ) := (Real.rpow_one d).symm
      _ ≤ d ^ α := Real.rpow_le_rpow_of_exponent_ge hd_pos hd1 hα1

/-- Global Lipschitz estimate on `ℝ` from a uniform derivative bound. -/
theorem lipschitz_of_abs_deriv_le_loc {g : ℝ → ℝ} {L : ℝ} (hL : 0 ≤ L)
    (hg : Differentiable ℝ g) (hd : ∀ z, |deriv g z| ≤ L) :
    ∀ x y, |g x - g y| ≤ L * |x - y| := by
  let K : ℝ≥0 := ⟨L, hL⟩
  have hK : (K : ℝ) = L := rfl
  have hlip : LipschitzWith K g :=
    lipschitzWith_of_nnNorm_deriv_le hg fun z ↦ by
      rw [← NNReal.coe_le_coe, coe_nnNorm, Real.norm_eq_abs, hK]; exact hd z
  intro x y
  simpa [Real.dist_eq, hK] using hlip.dist_le_mul x y

/-- Global `α`-Hölder bound on `ℝ` from uniform `C⁰` and `C¹` bounds. -/
theorem holderWith_of_deriv_le_abs_le_loc {g : ℝ → ℝ} {L M : ℝ} {α : ℝ≥0}
    (hL : 0 ≤ L) (hM : 0 ≤ M) (hg : Differentiable ℝ g) (hd : ∀ x, |deriv g x| ≤ L)
    (hb : ∀ x, |g x| ≤ M) (hα : α ≤ 1) :
    HolderWith (⟨L, hL⟩ + 2 * ⟨M, hM⟩) α g := by
  let K : ℝ≥0 := ⟨L, hL⟩
  let M' : ℝ≥0 := ⟨M, hM⟩
  have hK_eq : ((K + 2 * M' : ℝ≥0) : ℝ) = L + 2 * M := by push_cast [K, M']; rfl
  have hlip := lipschitz_of_abs_deriv_le_loc hL hg hd
  refine holderOnWith_univ.mp (HolderOnWith.of_dist_le fun x _ y _ ↦ ?_)
  rw [Real.dist_eq, hK_eq]
  rcases le_or_gt (dist x y) 1 with hd1 | hd1
  · have hpow : dist x y ≤ dist x y ^ (α : ℝ) :=
      rpow_one_le_of_le_one_loc dist_nonneg hd1 (by exact_mod_cast hα)
    calc |g x - g y| ≤ L * dist x y := by simpa [Real.dist_eq] using hlip x y
      _ ≤ L * dist x y ^ (α : ℝ) := mul_le_mul_of_nonneg_left hpow hL
      _ ≤ (L + 2 * M) * dist x y ^ (α : ℝ) :=
          mul_le_mul_of_nonneg_right (by linarith) (Real.rpow_nonneg dist_nonneg _)
  · have hpow : 1 ≤ dist x y ^ (α : ℝ) := Real.one_le_rpow hd1.le α.coe_nonneg
    have h2 : |g x - g y| ≤ 2 * M := (abs_sub _ _).trans (by linarith [hb x, hb y])
    calc |g x - g y| ≤ 2 * M := h2
      _ ≤ 2 * M * dist x y ^ (α : ℝ) := by nlinarith
      _ ≤ (L + 2 * M) * dist x y ^ (α : ℝ) :=
          mul_le_mul_of_nonneg_right (by linarith) (Real.rpow_nonneg dist_nonneg _)

/-- `HolderWith` bound for a pointwise product of two bounded `HolderWith` functions. -/
theorem holderWith_mul_of_bounds_loc {X : Type*} [PseudoMetricSpace X]
    {a b : X → ℝ} {Ha Hb Ma Mb : ℝ≥0} {α : ℝ≥0}
    (ha_h : HolderWith Ha α a) (hb_h : HolderWith Hb α b)
    (ha_b : ∀ x, |a x| ≤ Ma) (hb_b : ∀ x, |b x| ≤ Mb) :
    HolderWith (Ma * Hb + Mb * Ha) α (fun x ↦ a x * b x) := by
  refine holderOnWith_univ.mp (HolderOnWith.of_dist_le fun x _ y _ ↦ ?_)
  rw [Real.dist_eq, show a x * b x - a y * b y = a x * (b x - b y) + (a x - a y) * b y by ring]
  have h1 := hb_h.dist_le x y; have h2 := ha_h.dist_le x y
  rw [Real.dist_eq] at h1 h2
  have hax := ha_b x; have hby := hb_b y
  calc |a x * (b x - b y) + (a x - a y) * b y|
      ≤ |a x| * |b x - b y| + |a x - a y| * |b y| :=
        (abs_add_le _ _).trans (by rw [abs_mul, abs_mul])
    _ ≤ (Ma : ℝ) * ((Hb : ℝ) * dist x y ^ (α : ℝ)) +
          ((Ha : ℝ) * dist x y ^ (α : ℝ)) * (Mb : ℝ) := by gcongr
    _ = ↑(Ma * Hb + Mb * Ha) * dist x y ^ (α : ℝ) := by push_cast; ring

/-- Negation preserves `HolderWith`. -/
theorem holderWith_neg_loc {X : Type*} [PseudoMetricSpace X]
    {f : X → ℝ} {H α : ℝ≥0} (hf : HolderWith H α f) :
    HolderWith H α (fun x ↦ -f x) :=
  holderOnWith_univ.mp (HolderOnWith.of_dist_le fun x _ y _ ↦ by
    simpa [Real.dist_eq, abs_neg, neg_sub_neg] using hf.dist_le x y)

/-- Pointwise addition of two `HolderWith` functions. -/
theorem holderWith_add_loc {X : Type*} [PseudoMetricSpace X]
    {a b : X → ℝ} {Ha Hb α : ℝ≥0} (ha : HolderWith Ha α a) (hb : HolderWith Hb α b) :
    HolderWith (Ha + Hb) α (fun x ↦ a x + b x) := by
  refine holderOnWith_univ.mp (HolderOnWith.of_dist_le fun x _ y _ ↦ ?_)
  have h1 := ha.dist_le x y; have h2 := hb.dist_le x y
  rw [Real.dist_eq] at h1 h2 ⊢
  rw [show a x + b x - (a y + b y) = (a x - a y) + (b x - b y) by ring]
  calc |(a x - a y) + (b x - b y)| ≤ |a x - a y| + |b x - b y| := abs_add_le _ _
    _ ≤ (Ha : ℝ) * dist x y ^ (α : ℝ) + (Hb : ℝ) * dist x y ^ (α : ℝ) := add_le_add h1 h2
    _ = ↑(Ha + Hb) * dist x y ^ (α : ℝ) := by push_cast; ring

/-- Construct a `HolderSpace α (slab 0 T) ℝ` element from boundedness and Euclidean Lipschitz
control on the parabolic slab. -/
theorem holderSpace_of_euclLipOnSlab {α : ℝ≥0} {T B L : ℝ} (hα₀ : 0 < α) (hα₁ : α ≤ 1)
    (hB : 0 ≤ B) (hL : 0 ≤ L) (g : ParabolicSpaceTime.slab (E := ℝ) 0 T → ℝ)
    (hgB : ∀ p, |g p| ≤ B)
    (hgL : ∀ p q, |g p - g q| ≤
      L * (|(p : ParabolicSpaceTime ℝ).space - (q : ParabolicSpaceTime ℝ).space| +
        |(p : ParabolicSpaceTime ℝ).time - (q : ParabolicSpaceTime ℝ).time|)) :
    ∃ G : HolderSpace α (ParabolicSpaceTime.slab (E := ℝ) 0 T) ℝ, ∀ p, G p = g p := by
  let K : ℝ≥0 := 2 * ⟨L, hL⟩ + 2 * ⟨B, hB⟩
  have hK_eq : (K : ℝ) = 2 * L + 2 * B := by push_cast [K]; rfl
  have hholder : HolderWith K α g := by
    refine holderOnWith_univ.mp (HolderOnWith.of_dist_le fun p _ q _ ↦ ?_)
    rw [Real.dist_eq, hK_eq]
    rcases le_or_gt (dist p q) 1 with hd1 | hd1
    · have hsp : |(p : ParabolicSpaceTime ℝ).space - (q : ParabolicSpaceTime ℝ).space| ≤
          dist p q := by
        simpa [Real.dist_eq] using
          (ParabolicSpaceTime.dist_space_le (p : ParabolicSpaceTime ℝ) q).trans_eq
            (Subtype.dist_eq p q).symm
      have htm : |(p : ParabolicSpaceTime ℝ).time - (q : ParabolicSpaceTime ℝ).time| ≤
          dist p q := by
        simpa [Subtype.dist_eq] using ParabolicSpaceTime.abs_time_sub_le_dist_of_dist_le_one
          (p : ParabolicSpaceTime ℝ) q (by simpa [Subtype.dist_eq] using hd1)
      have hpow : dist p q ≤ dist p q ^ (α : ℝ) :=
        rpow_one_le_of_le_one_loc dist_nonneg hd1 (by exact_mod_cast hα₁)
      calc |g p - g q|
          ≤ L * (|(p : ParabolicSpaceTime ℝ).space - (q : ParabolicSpaceTime ℝ).space| +
              |(p : ParabolicSpaceTime ℝ).time - (q : ParabolicSpaceTime ℝ).time|) := hgL p q
        _ ≤ L * (dist p q + dist p q) := mul_le_mul_of_nonneg_left (add_le_add hsp htm) hL
        _ = (2 * L) * dist p q := by ring
        _ ≤ (2 * L) * dist p q ^ (α : ℝ) := mul_le_mul_of_nonneg_left hpow (by positivity)
        _ ≤ (2 * L + 2 * B) * dist p q ^ (α : ℝ) :=
            mul_le_mul_of_nonneg_right (by linarith) (Real.rpow_nonneg dist_nonneg _)
    · have hpow : 1 ≤ dist p q ^ (α : ℝ) := Real.one_le_rpow hd1.le α.coe_nonneg
      have h2 : |g p - g q| ≤ 2 * B := (abs_sub _ _).trans (by linarith [hgB p, hgB q])
      calc |g p - g q| ≤ 2 * B := h2
        _ ≤ 2 * B * dist p q ^ (α : ℝ) := by nlinarith
        _ ≤ (2 * L + 2 * B) * dist p q ^ (α : ℝ) :=
            mul_le_mul_of_nonneg_right (by linarith) (Real.rpow_nonneg dist_nonneg _)
  have hcont : Continuous g := hholder.continuous hα₀
  have hbd : ∀ p q, dist (g p) (g q) ≤ 2 * B := fun p q ↦ by
    rw [Real.dist_eq]; exact (abs_sub _ _).trans (by linarith [hgB p, hgB q])
  let bcf := BoundedContinuousFunction.mkOfBound ⟨g, hcont⟩ (2 * B) hbd
  refine ⟨HolderSpace.ofBoundedContinuousFunction bcf
      (by simpa [bcf] using hholder.memHolder),
    fun p ↦ HolderSpace.ofBoundedContinuousFunction_apply bcf _ p⟩

private lemma euclLip_of_contDiffAt_one_prod {a₁ b₁ a₂ b₂ : ℝ}
    {g : ℝ × ℝ → ℝ} (hg : ∀ z ∈ Set.Icc a₁ b₁ ×ˢ Set.Icc a₂ b₂, ContDiffAt ℝ 1 g z) :
    ∃ B L : ℝ, 0 ≤ B ∧ 0 ≤ L ∧
      (∀ z ∈ Set.Icc a₁ b₁ ×ˢ Set.Icc a₂ b₂, |g z| ≤ B) ∧
      (∀ z₁ ∈ Set.Icc a₁ b₁ ×ˢ Set.Icc a₂ b₂, ∀ z₂ ∈ Set.Icc a₁ b₁ ×ˢ Set.Icc a₂ b₂,
        |g z₁ - g z₂| ≤ L * (|z₁.1 - z₂.1| + |z₁.2 - z₂.2|)) := by
  let K : Set (ℝ × ℝ) := Set.Icc a₁ b₁ ×ˢ Set.Icc a₂ b₂
  have hK_cpt : IsCompact K := isCompact_Icc.prod isCompact_Icc
  have hK_conv : Convex ℝ K := (convex_Icc a₁ b₁).prod (convex_Icc a₂ b₂)
  obtain ⟨B₀, hB₀⟩ := hK_cpt.exists_bound_of_continuousOn
    (fun z hz ↦ (hg z hz).continuousAt.continuousWithinAt)
  obtain ⟨L₀, hL₀⟩ := hK_cpt.exists_bound_of_continuousOn
    (fun z hz ↦ ((hg z hz).continuousAt_fderiv (by norm_num)).continuousWithinAt)
  let B : ℝ := max B₀ 0
  let L : ℝ := max L₀ 0
  have hB_nn : 0 ≤ B := le_max_right _ _
  have hL_nn : 0 ≤ L := le_max_right _ _
  have hB_bd : ∀ z ∈ K, |g z| ≤ B := fun z hz ↦ by
    have h := hB₀ z hz; rw [Real.norm_eq_abs] at h; exact h.trans (le_max_left _ _)
  have hL_bd : ∀ z ∈ K, ‖fderiv ℝ g z‖ ≤ L := fun z hz ↦ (hL₀ z hz).trans (le_max_left _ _)
  have hdiff : ∀ z ∈ K, HasFDerivWithinAt g (fderiv ℝ g z) K z := fun z hz ↦
    ((hg z hz).differentiableAt (by norm_num)).hasFDerivAt.hasFDerivWithinAt
  refine ⟨B, L, hB_nn, hL_nn, hB_bd, fun z₁ hz₁ z₂ hz₂ ↦ ?_⟩
  have hnorm : ‖g z₁ - g z₂‖ ≤ L * ‖z₁ - z₂‖ :=
    hK_conv.norm_image_sub_le_of_norm_hasFDerivWithin_le hdiff hL_bd hz₂ hz₁
  have hdist : ‖z₁ - z₂‖ ≤ |z₁.1 - z₂.1| + |z₁.2 - z₂.2| := by
    rw [Prod.norm_def]
    exact max_le (by simp [Real.norm_eq_abs, abs_nonneg])
      (by simp [Real.norm_eq_abs, abs_nonneg])
  rw [Real.norm_eq_abs] at hnorm
  exact hnorm.trans (mul_le_mul_of_nonneg_left hdist hL_nn)

/-- Boundedness and Euclidean Lipschitz estimate on `slab 0 T` for
`φ(x) * g(Real.clampIcc a₁ b₁ x, t)`. -/
theorem slab_mul_clamp_euclLip {a₁ b₁ T Bφ Lφ : ℝ} (ha₁ : a₁ ≤ b₁)
    (hBφ : 0 ≤ Bφ) (hLφ : 0 ≤ Lφ) {φ : ℝ → ℝ} (hφB : ∀ x, |φ x| ≤ Bφ)
    (hφL : ∀ x y, |φ x - φ y| ≤ Lφ * |x - y|) {g : ℝ × ℝ → ℝ}
    (hg : ∀ z ∈ Set.Icc a₁ b₁ ×ˢ Set.Icc 0 T, ContDiffAt ℝ 1 g z) :
    ∃ B L : ℝ, 0 ≤ B ∧ 0 ≤ L ∧
      (∀ p : ParabolicSpaceTime.slab (E := ℝ) 0 T,
        |φ (p : ParabolicSpaceTime ℝ).space *
          g (Real.clampIcc a₁ b₁ (p : ParabolicSpaceTime ℝ).space,
            (p : ParabolicSpaceTime ℝ).time)| ≤ B) ∧
      (∀ p q : ParabolicSpaceTime.slab (E := ℝ) 0 T,
        |φ (p : ParabolicSpaceTime ℝ).space *
            g (Real.clampIcc a₁ b₁ (p : ParabolicSpaceTime ℝ).space,
              (p : ParabolicSpaceTime ℝ).time) -
          φ (q : ParabolicSpaceTime ℝ).space *
            g (Real.clampIcc a₁ b₁ (q : ParabolicSpaceTime ℝ).space,
              (q : ParabolicSpaceTime ℝ).time)| ≤
          L * (|(p : ParabolicSpaceTime ℝ).space - (q : ParabolicSpaceTime ℝ).space| +
            |(p : ParabolicSpaceTime ℝ).time - (q : ParabolicSpaceTime ℝ).time|)) := by
  obtain ⟨Bg, Lg, hBg, hLg, hgB, hgL⟩ := euclLip_of_contDiffAt_one_prod hg
  have hcl_lip : ∀ x y, |Real.clampIcc a₁ b₁ x - Real.clampIcc a₁ b₁ y| ≤ |x - y| :=
    fun x y ↦ by
      simpa only [Real.dist_eq, NNReal.coe_one, one_mul] using
        (Real.lipschitzWith_clampIcc a₁ b₁).dist_le_mul x y
  refine ⟨Bφ * Bg, Bφ * Lg + Bg * Lφ, by positivity, by positivity, fun p ↦ ?_, fun p q ↦ ?_⟩
  · have hm : (Real.clampIcc a₁ b₁ (p : ParabolicSpaceTime ℝ).space,
        (p : ParabolicSpaceTime ℝ).time) ∈ Set.Icc a₁ b₁ ×ˢ Set.Icc 0 T :=
      ⟨Real.clampIcc_mem_Icc ha₁ _, ParabolicSpaceTime.mem_slab.mp p.2⟩
    rw [abs_mul]
    exact mul_le_mul (hφB _) (hgB _ hm) (abs_nonneg _) hBφ
  · let xp := (p : ParabolicSpaceTime ℝ).space; let xq := (q : ParabolicSpaceTime ℝ).space
    let tp := (p : ParabolicSpaceTime ℝ).time; let tq := (q : ParabolicSpaceTime ℝ).time
    have hmp : (Real.clampIcc a₁ b₁ xp, tp) ∈ Set.Icc a₁ b₁ ×ˢ Set.Icc 0 T :=
      ⟨Real.clampIcc_mem_Icc ha₁ _, ParabolicSpaceTime.mem_slab.mp p.2⟩
    have hmq : (Real.clampIcc a₁ b₁ xq, tq) ∈ Set.Icc a₁ b₁ ×ˢ Set.Icc 0 T :=
      ⟨Real.clampIcc_mem_Icc ha₁ _, ParabolicSpaceTime.mem_slab.mp q.2⟩
    have hdg := (hgL _ hmp _ hmq).trans
      (mul_le_mul_of_nonneg_left (add_le_add (hcl_lip xp xq) le_rfl) hLg)
    have hdφ := (hφL xp xq).trans (mul_le_mul_of_nonneg_left
      (le_add_of_nonneg_right (abs_nonneg (tp - tq))) hLφ)
    have hφp := hφB xp
    have hgq := hgB _ hmq
    rw [show φ xp * g (Real.clampIcc a₁ b₁ xp, tp) - φ xq * g (Real.clampIcc a₁ b₁ xq, tq) =
      φ xp * (g (Real.clampIcc a₁ b₁ xp, tp) - g (Real.clampIcc a₁ b₁ xq, tq)) +
        (φ xp - φ xq) * g (Real.clampIcc a₁ b₁ xq, tq) by ring]
    calc |_ + _|
        ≤ |φ xp| * |g (Real.clampIcc a₁ b₁ xp, tp) - g (Real.clampIcc a₁ b₁ xq, tq)| +
          |φ xp - φ xq| * |g (Real.clampIcc a₁ b₁ xq, tq)| :=
        (abs_add_le _ _).trans (by rw [abs_mul, abs_mul])
      _ ≤ Bφ * (Lg * (|xp - xq| + |tp - tq|)) + (Lφ * (|xp - xq| + |tp - tq|)) * Bg := by gcongr
      _ = (Bφ * Lg + Bg * Lφ) * (|xp - xq| + |tp - tq|) := by ring

/-- Pointwise sum preserves boundedness and Euclidean Lipschitz bounds on `slab 0 T`. -/
theorem slab_add_euclLip {T B₁ L₁ B₂ L₂ : ℝ}
    {f₁ f₂ : ParabolicSpaceTime.slab (E := ℝ) 0 T → ℝ}
    (hB₁ : 0 ≤ B₁) (hL₁ : 0 ≤ L₁) (hB₂ : 0 ≤ B₂) (hL₂ : 0 ≤ L₂)
    (hf₁B : ∀ p, |f₁ p| ≤ B₁)
    (hf₁L : ∀ p q, |f₁ p - f₁ q| ≤
      L₁ * (|(p : ParabolicSpaceTime ℝ).space - (q : ParabolicSpaceTime ℝ).space| +
        |(p : ParabolicSpaceTime ℝ).time - (q : ParabolicSpaceTime ℝ).time|))
    (hf₂B : ∀ p, |f₂ p| ≤ B₂)
    (hf₂L : ∀ p q, |f₂ p - f₂ q| ≤
      L₂ * (|(p : ParabolicSpaceTime ℝ).space - (q : ParabolicSpaceTime ℝ).space| +
        |(p : ParabolicSpaceTime ℝ).time - (q : ParabolicSpaceTime ℝ).time|)) :
    0 ≤ B₁ + B₂ ∧ 0 ≤ L₁ + L₂ ∧
      (∀ p, |f₁ p + f₂ p| ≤ B₁ + B₂) ∧
      (∀ p q, |(f₁ p + f₂ p) - (f₁ q + f₂ q)| ≤
        (L₁ + L₂) * (|(p : ParabolicSpaceTime ℝ).space - (q : ParabolicSpaceTime ℝ).space| +
          |(p : ParabolicSpaceTime ℝ).time - (q : ParabolicSpaceTime ℝ).time|)) := by
  refine ⟨by linarith, by linarith,
    fun p ↦ (abs_add_le _ _).trans (add_le_add (hf₁B p) (hf₂B p)), fun p q ↦ ?_⟩
  rw [show (f₁ p + f₂ p) - (f₁ q + f₂ q) = (f₁ p - f₁ q) + (f₂ p - f₂ q) by ring, add_mul]
  exact (abs_add_le _ _).trans (add_le_add (hf₁L p q) (hf₂L p q))

/-- Joint `ContDiffAt ℝ 2` regularity for the spatial slice derivative `u_x`. -/
theorem slice_deriv_x_contDiff_loc {u : ℝ → ℝ → ℝ} {x t : ℝ}
    (hu : ContDiffAt ℝ 3 (Function.uncurry u) (x, t)) :
    ContDiffAt ℝ 2 (fun p : ℝ × ℝ ↦ deriv (fun y ↦ u y p.2) p.1) (x, t) := by
  have hfd : ContDiffAt ℝ 2 (fun p : ℝ × ℝ ↦ fderiv ℝ (Function.uncurry u) p (1, 0)) (x, t) :=
    (hu.fderiv_right (m := 2) (by norm_num)).clm_apply contDiffAt_const
  refine hfd.congr_of_eventuallyEq ?_
  filter_upwards [hu.eventually (by simp)] with p hp
  have hd : DifferentiableAt ℝ (Function.uncurry u) p := hp.differentiableAt (by norm_num)
  exact (TauCeti.hasDerivAt_slice_left (u := Function.uncurry u) (s := p.1) (b := p.2) hd).deriv

/-- Joint `ContDiffAt ℝ 2` regularity for the time slice derivative `u_t`. -/
theorem slice_deriv_t_contDiff_loc {u : ℝ → ℝ → ℝ} {x t : ℝ}
    (hu : ContDiffAt ℝ 3 (Function.uncurry u) (x, t)) :
    ContDiffAt ℝ 2 (fun p : ℝ × ℝ ↦ deriv (u p.1) p.2) (x, t) := by
  have hfd : ContDiffAt ℝ 2 (fun p : ℝ × ℝ ↦ fderiv ℝ (Function.uncurry u) p (0, 1)) (x, t) :=
    (hu.fderiv_right (m := 2) (by norm_num)).clm_apply contDiffAt_const
  refine hfd.congr_of_eventuallyEq ?_
  filter_upwards [hu.eventually (by simp)] with p hp
  have hd : DifferentiableAt ℝ (Function.uncurry u) p := hp.differentiableAt (by norm_num)
  exact (TauCeti.hasDerivAt_slice_right (u := Function.uncurry u)
    (a := p.1) (t := p.2) hd).deriv

/-- Joint `ContDiffAt ℝ 1` regularity for the second spatial slice derivative `u_{xx}`. -/
theorem slice_deriv_xx_contDiff_loc {u : ℝ → ℝ → ℝ} {x t : ℝ}
    (hu : ContDiffAt ℝ 3 (Function.uncurry u) (x, t)) :
    ContDiffAt ℝ 1 (fun p : ℝ × ℝ ↦ deriv (deriv (fun y ↦ u y p.2)) p.1) (x, t) := by
  have hfd2 : ContDiffAt ℝ 1
      (fun p : ℝ × ℝ ↦ fderiv ℝ (fderiv ℝ (Function.uncurry u)) p (1, 0) (1, 0)) (x, t) :=
    (((hu.fderiv_right (m := 2) (by norm_num)).fderiv_right (m := 1)
      (by norm_num)).clm_apply contDiffAt_const).clm_apply contDiffAt_const
  refine hfd2.congr_of_eventuallyEq ?_
  filter_upwards [hu.eventually (by simp)] with p hp
  have hev_x : (fun y : ℝ ↦ deriv (fun z ↦ u z p.2) y) =ᶠ[𝓝 p.1]
      (fun y : ℝ ↦ fderiv ℝ (Function.uncurry u) (y, p.2) (1, 0)) := by
    filter_upwards [(continuousAt_id.prodMk continuousAt_const).eventually
      (hp.eventually (by simp))] with y hy
    exact (TauCeti.hasDerivAt_slice_left (u := Function.uncurry u)
      (hy.differentiableAt (by norm_num))).deriv
  have hd_fderiv : DifferentiableAt ℝ (fderiv ℝ (Function.uncurry u)) p :=
    (hp.fderiv_right (m := 2) (by norm_num)).differentiableAt (by norm_num)
  rw [hev_x.deriv_eq, (TauCeti.hasDerivAt_fderiv_apply_fst hd_fderiv (1, 0)).deriv]

/-- Continuous extension of the Gauss curvature flow PDE from `(0, T)` to `[0, T]`. -/
theorem pde_on_Ioo_Icc_of_Ioo {R₀ r₀ T : ℝ} (hT : 0 < T) (hr₀ : |r₀| + 1 ≤ R₀)
    {u : ℝ → ℝ → ℝ}
    (hu_cd : ∀ z ∈ Set.Icc (-R₀) R₀ ×ˢ Set.Icc 0 T, ContDiffAt ℝ 3 (Function.uncurry u) z)
    (hu_pos : ∀ x ∈ Set.Icc (-R₀) R₀, ∀ t ∈ Set.Icc 0 T, 0 < u x t)
    (hu_pde : ∀ x ∈ Set.Ioo (r₀ - 1) (r₀ + 1), ∀ t ∈ Set.Ioo 0 T,
      -deriv (u x) t + gcfDiffusivity u x t * deriv (deriv (fun y ↦ u y t)) x = 0) :
    ∀ x ∈ Set.Ioo (r₀ - 1) (r₀ + 1), ∀ t ∈ Set.Icc 0 T,
      -deriv (u x) t + gcfDiffusivity u x t * deriv (deriv (fun y ↦ u y t)) x = 0 := by
  intro x hx t ht
  have h1 := abs_le.mp (by linarith [hr₀] : |r₀| ≤ R₀ - 1)
  have hxR : x ∈ Set.Icc (-R₀) R₀ := ⟨by linarith [hx.1, h1.1], by linarith [hx.2, h1.2]⟩
  have hcd := hu_cd (x, t) ⟨hxR, ht⟩
  let G : ℝ × ℝ → ℝ := fun p ↦
    -deriv (u p.1) p.2 + gcfDiffusivity u p.1 p.2 * deriv (deriv (fun y ↦ u y p.2)) p.1
  have hG_cont : ContinuousAt G (x, t) := by
    have ht_c : ContinuousAt (fun p : ℝ × ℝ ↦ deriv (u p.1) p.2) (x, t) :=
      (slice_deriv_t_contDiff_loc hcd).continuousAt
    have hx_c : ContinuousAt (fun p : ℝ × ℝ ↦ deriv (fun y ↦ u y p.2) p.1) (x, t) :=
      (slice_deriv_x_contDiff_loc hcd).continuousAt
    have hxx_c : ContinuousAt (fun p : ℝ × ℝ ↦ deriv (deriv (fun y ↦ u y p.2)) p.1) (x, t) :=
      (slice_deriv_xx_contDiff_loc hcd).continuousAt
    have hden_pos : 0 < u x t * (1 + deriv (fun y ↦ u y t) x ^ 2) ^ (3 / 2 : ℝ) :=
      mul_pos (hu_pos x hxR t ht) (Real.rpow_pos_of_pos (by positivity) _)
    have hden_c : ContinuousAt
        (fun p : ℝ × ℝ ↦ u p.1 p.2 * (1 + deriv (fun y ↦ u y p.2) p.1 ^ 2) ^ (3 / 2 : ℝ))
        (x, t) :=
      hcd.continuousAt.mul
        ((continuousAt_const.add (hx_c.pow 2)).rpow continuousAt_const (Or.inr (by norm_num)))
    have hgcf_c : ContinuousAt (fun p : ℝ × ℝ ↦ gcfDiffusivity u p.1 p.2) (x, t) := by
      simp only [gcfDiffusivity_apply]
      exact continuousAt_const.div hden_c hden_pos.ne'
    exact ht_c.neg.add (hgcf_c.mul hxx_c)
  have hG_t : ContinuousAt (fun s ↦ G (x, s)) t :=
    hG_cont.comp (continuousAt_const.prodMk continuousAt_id)
  have ht_cl : t ∈ closure (Set.Ioo 0 T) := by rw [closure_Ioo hT.ne]; exact ht
  have : (𝓝[Set.Ioo 0 T] t).NeBot := mem_closure_iff_nhdsWithin_neBot.mp ht_cl
  exact tendsto_nhds_unique hG_t.continuousWithinAt.tendsto
    (tendsto_const_nhds.congr'
      (eventually_nhdsWithin_of_forall fun s hs ↦ (hu_pde x hx s hs).symm))

/-- Scalar-difference identity for bilinear continuous linear maps `B : ℝ →L[ℝ] ℝ →L[ℝ] ℝ`. -/
theorem smul_sub_smul_clm_loc {r s : ℝ} {B : ℝ →L[ℝ] ℝ →L[ℝ] ℝ} :
    r • B - s • B = (r - s) • B := by
  apply ContinuousLinearMap.ext; intro v; apply ContinuousLinearMap.ext; intro w; simp; ring

/-- Uniform `CkHolderSpace 2 α ℝ ℝ` embedding and `r₀`-independent norm bound for
`unitBumpInterval r₀`. -/
theorem unitBumpInterval_ckHolder_exists {α : ℝ≥0} (hα : α ≤ 1) :
    ∃ C_χ : ℝ, 0 ≤ C_χ ∧ ∀ r₀ : ℝ,
      ∃ χ_ck : CkHolderSpace 2 α ℝ ℝ,
        (∀ x : ℝ, χ_ck x = unitBumpInterval r₀ x) ∧ ‖χ_ck‖ ≤ C_χ := by
  obtain ⟨C₁, C₂, C₃, hC₁, hC₂, hC₃, hbd⟩ := unitBumpInterval_deriv_bounds
  let C_χ : ℝ := 1 + C₁ + C₂ + (C₃ + 2 * C₂)
  refine ⟨C_χ, by dsimp [C_χ]; positivity, fun r₀ ↦ ?_⟩
  let χ : ℝ → ℝ := unitBumpInterval r₀
  have hχ_cd : ContDiff ℝ ∞ χ := contDiff_unitBumpInterval r₀
  have hχ1_cd : ContDiff ℝ ∞ (deriv χ) := (contDiff_infty_iff_deriv.mp hχ_cd).2
  have hχ2_cd : ContDiff ℝ ∞ (deriv (deriv χ)) := (contDiff_infty_iff_deriv.mp hχ1_cd).2
  have hfd1_eq : fderiv ℝ χ = fun y ↦ deriv χ y • ContinuousLinearMap.id ℝ ℝ := by
    funext y; apply ContinuousLinearMap.ext; intro v; simp [fderiv_eq_smul_deriv]; ring
  let B₂ : ℝ →L[ℝ] ℝ →L[ℝ] ℝ :=
    (ContinuousLinearMap.id ℝ ℝ).smulRight (ContinuousLinearMap.id ℝ ℝ)
  have hB₂_norm : ‖B₂‖ ≤ 1 :=
    ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun v ↦
      ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun w ↦ by
        simp [B₂, Real.norm_eq_abs]
  have hfd2_eq : ∀ y, fderiv ℝ (fderiv ℝ χ) y = deriv (deriv χ) y • B₂ := fun y ↦ by
    apply ContinuousLinearMap.ext; intro v
    apply ContinuousLinearMap.ext; intro w
    have hd : HasDerivAt (fun z ↦ deriv χ z • ContinuousLinearMap.id ℝ ℝ)
        (deriv (deriv χ) y • ContinuousLinearMap.id ℝ ℝ) y :=
      ((hχ1_cd.differentiable (by simp) y).hasDerivAt).smul_const (ContinuousLinearMap.id ℝ ℝ)
    rw [hfd1_eq, hd.hasFDerivAt.fderiv]
    simp [B₂]; ring
  have hbdd : ∀ i ≤ 2, ∃ C, ∀ x, ‖_root_.iteratedFDeriv ℝ i χ x‖ ≤ C := by
    intro i hi
    interval_cases i
    · refine ⟨1, fun x ↦ ?_⟩
      rw [norm_iteratedFDeriv_zero, Real.norm_eq_abs]
      have hm := unitBumpInterval_mem_Icc r₀ x
      exact abs_le.mpr ⟨by linarith [hm.1], hm.2⟩
    · refine ⟨C₁, fun x ↦ ?_⟩
      rw [norm_iteratedFDeriv_one, hfd1_eq, norm_smul, ContinuousLinearMap.norm_id, mul_one,
        Real.norm_eq_abs]
      exact (hbd r₀ x).1
    · refine ⟨C₂, fun x ↦ ?_⟩
      rw [← norm_iteratedFDeriv_fderiv (n := 1), norm_iteratedFDeriv_one, hfd2_eq, norm_smul,
        Real.norm_eq_abs]
      exact (mul_le_mul_of_nonneg_right ((hbd r₀ x).2.1) (norm_nonneg B₂)).trans
        (by nlinarith [hB₂_norm, hC₂])
  let H_χ : ℝ≥0 := ⟨C₃, hC₃⟩ + 2 * ⟨C₂, hC₂⟩
  have hH_χ : (H_χ : ℝ) = C₃ + 2 * C₂ := by push_cast [H_χ]; rfl
  have hhold2 : HolderWith H_χ α (_root_.iteratedFDeriv ℝ 2 χ) := by
    have hd2_hold : HolderWith H_χ α (deriv (deriv χ)) :=
      holderWith_of_deriv_le_abs_le_loc hC₃ hC₂ (hχ2_cd.differentiable (by simp))
        (fun x ↦ (hbd r₀ x).2.2) (fun x ↦ (hbd r₀ x).2.1) hα
    refine holderOnWith_univ.mp (HolderOnWith.of_dist_le fun x _ y _ ↦ ?_)
    have hcurry : ∀ z, _root_.iteratedFDeriv ℝ 2 χ z =
        (TauCeti.continuousMultilinearCurryFin2 ℝ ℝ ℝ).symm (fderiv ℝ (fderiv ℝ χ) z) :=
      fun z ↦ by
        rw [← TauCeti.continuousMultilinearCurryFin2_iteratedFDeriv_two]
        exact (LinearIsometryEquiv.symm_apply_apply _ _).symm
    rw [hcurry x, hcurry y, (TauCeti.continuousMultilinearCurryFin2 ℝ ℝ ℝ).symm.isometry.dist_eq,
      dist_eq_norm, hfd2_eq x, hfd2_eq y, smul_sub_smul_clm_loc, norm_smul, Real.norm_eq_abs]
    have h1 := hd2_hold.dist_le x y
    rw [Real.dist_eq] at h1
    exact (mul_le_mul_of_nonneg_right h1 (norm_nonneg B₂)).trans (by
      nlinarith [hB₂_norm, show 0 ≤ (H_χ : ℝ) * dist x y ^ (α : ℝ) by positivity])
  let χ_ck := CkHolderSpace.ofContDiff χ (hχ_cd.of_le (by simp)) hbdd hhold2.memHolder
  refine ⟨χ_ck, fun x ↦ by simp [χ_ck, χ], ?_⟩
  have h_n0 : ‖χ_ck.iteratedFDeriv 0‖ ≤ 1 := by
    refine (BoundedContinuousFunction.norm_le zero_le_one).mpr fun x ↦ ?_
    rw [← CkHolderSpace.iteratedFDeriv_eq, CkHolderSpace.coe_ofContDiff, Fin.val_zero,
      norm_iteratedFDeriv_zero, Real.norm_eq_abs]
    have hm := unitBumpInterval_mem_Icc r₀ x
    exact abs_le.mpr ⟨by linarith [hm.1], hm.2⟩
  have h_n1 : ‖χ_ck.iteratedFDeriv 1‖ ≤ C₁ := by
    refine (BoundedContinuousFunction.norm_le hC₁).mpr fun x ↦ ?_
    rw [← CkHolderSpace.iteratedFDeriv_eq, CkHolderSpace.coe_ofContDiff, Fin.val_one,
      norm_iteratedFDeriv_one, hfd1_eq, norm_smul, ContinuousLinearMap.norm_id, mul_one,
      Real.norm_eq_abs]
    exact (hbd r₀ x).1
  have h_n2 : ‖χ_ck.iteratedFDeriv 2‖ ≤ C₂ := by
    refine (BoundedContinuousFunction.norm_le hC₂).mpr fun x ↦ ?_
    rw [← CkHolderSpace.iteratedFDeriv_eq, CkHolderSpace.coe_ofContDiff, Fin.val_two,
      ← norm_iteratedFDeriv_fderiv (n := 1), norm_iteratedFDeriv_one, hfd2_eq, norm_smul,
      Real.norm_eq_abs]
    exact (mul_le_mul_of_nonneg_right ((hbd r₀ x).2.1) (norm_nonneg B₂)).trans
      (by nlinarith [hB₂_norm, hC₂])
  have h_nh : (nnHolderNorm α (_root_.iteratedFDeriv ℝ 2 χ_ck) : ℝ) ≤ C₃ + 2 * C₂ := by
    rw [CkHolderSpace.coe_ofContDiff, ← hH_χ]
    exact_mod_cast hhold2.nnholderNorm_le
  rw [CkHolderSpace.norm_eq, Fin.sum_univ_three]
  dsimp only [C_χ]
  linarith

end

end Papers.arxiv_2401_02768
