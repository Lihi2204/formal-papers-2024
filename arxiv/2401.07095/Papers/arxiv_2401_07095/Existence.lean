module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: A. A. Kon'kov, A. E. Shishkov, "On global
   solutions of quasilinear second-order elliptic inequalities", arXiv:2401.07095 (v1),
   https://arxiv.org/abs/2401.07095. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2401_07095.Basic

import PaperLib.Analysis.NonlinearPotentialPDE.PLaplacian.Vector
import PaperLib.Analysis.SemilinearEllipticSplitting.RadialDivergence
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.MeasureTheory.Function.JacobianOneDim
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Integral.Prod

/-!
# Existence of Positive Global `p`-Laplace Supersolutions

Under standard Lean axioms, this module formalizes the radial existence theorem for global
`p`-Laplace supersolutions `-Δ_p u ≥ f(u)` in `ℝ^[N]` with `essInfUniv u = 0` and `u > 0`
everywhere, under the sharp integrability condition near zero for `1 < p < N`.

## Main declarations

* `Papers.«arxiv-2401.07095».radialSupersolProfile`: the explicit radial profile `w_δ(r)` built
  from the strictly positive modified nonlinearity `ζ ↦ max (f ζ) (ζ ^ (1 + N(p - 1)/(N - p)))`.
* `Papers.«arxiv-2401.07095».radialSupersolProfile_def`: definitional equality for
  `radialSupersolProfile`.
* `Papers.«arxiv-2401.07095».theorem_2_2`: existence of a positive global `p`-Laplace
  supersolution with zero global essential infimum whenever `1 < p < N` and
  `ζ ↦ f ζ / ζ ^ (1 + N(p - 1)/(N - p))` is integrable on `(0, ε)`.

## Source correspondence

* `main.tex` (`arXiv:2401.07095v1`) Section 2 (`\label{T2.2}`,
  `\eqref{T2.2.1}`) and Section 3 (proof of Theorem 2.2, `\eqref{PT2.2.1}`–`\eqref{PT2.2.6}`),
  proved under standard Lean axioms using polar integration and Fubini–FTC duality so that no
  continuity assumption on `f` beyond monotonicity on `[0, ε]` is needed.
-/

public section

noncomputable section

open Filter MeasureTheory Metric Set TopologicalSpace
open scoped Distributions Gradient InnerProductSpace Topology

namespace Papers.arxiv_2401_07095

local notation "ℝ^[" N "]" => EuclideanSpace ℝ (Fin N)

/-! ### 1. Strict positivity modification, clamping measurability, and right-limit at zero -/

section Modification

private lemma integrableOn_const_Ioo {a b c : ℝ} :
    IntegrableOn (fun _ : ℝ ↦ c) (Ioo a b) volume :=
  integrableOn_const (hs := by rw [Real.volume_Ioo]; exact ENNReal.ofReal_lt_top.ne)

private noncomputable def modRHS (N : ℕ) (p : ℝ) (f : ℝ → ℝ) (ζ : ℝ) : ℝ :=
  max (f ζ) (ζ ^ (1 + (N : ℝ) * (p - 1) / ((N : ℝ) - p)))

private lemma modRHS_nonneg {N : ℕ} {p : ℝ} {f : ℝ → ℝ}
    (hf_nonneg : ∀ ζ, 0 ≤ ζ → 0 ≤ f ζ) {ζ : ℝ} (hζ : 0 ≤ ζ) :
    0 ≤ modRHS N p f ζ :=
  le_max_of_le_left (hf_nonneg ζ hζ)

private lemma modRHS_pos {N : ℕ} {p : ℝ} (f : ℝ → ℝ) {ζ : ℝ} (hζ : 0 < ζ) :
    0 < modRHS N p f ζ :=
  lt_max_of_lt_right (Real.rpow_pos_of_pos hζ _)

private lemma modRHS_monotoneOn {N : ℕ} {p ε : ℝ} (hp : 1 < p) (hpN : p < (N : ℝ))
    {f : ℝ → ℝ} (hf_mono : MonotoneOn f (Icc 0 ε)) :
    MonotoneOn (modRHS N p f) (Icc 0 ε) := by
  intro x hx y hy hxy
  have hp1 : 0 < p - 1 := sub_pos.mpr hp
  have hNp : 0 < (N : ℝ) - p := sub_pos.mpr hpN
  exact max_le_max (hf_mono hx hy hxy) (Real.rpow_le_rpow hx.1 hxy (by positivity))

private lemma modRHS_integrableOn {N : ℕ} {p ε : ℝ} {f : ℝ → ℝ}
    (hf_int : IntegrableOn (fun ζ ↦ f ζ / ζ ^ (1 + (N : ℝ) * (p - 1) / ((N : ℝ) - p)))
      (Ioo 0 ε) volume) :
    IntegrableOn (fun ζ ↦ modRHS N p f ζ / ζ ^ (1 + (N : ℝ) * (p - 1) / ((N : ℝ) - p)))
      (Ioo 0 ε) volume := by
  set γ : ℝ := 1 + (N : ℝ) * (p - 1) / ((N : ℝ) - p)
  have heq : EqOn (fun ζ ↦ modRHS N p f ζ / ζ ^ γ)
      (fun ζ ↦ max (f ζ / ζ ^ γ) 1) (Ioo 0 ε) := by
    intro ζ hζ
    have hpos : 0 < ζ ^ γ := Real.rpow_pos_of_pos hζ.1 γ
    dsimp only [modRHS]
    by_cases h : f ζ ≤ ζ ^ γ
    · rw [max_eq_right h, div_self hpos.ne', max_eq_right ((div_le_one hpos).mpr h)]
    · push Not at h
      rw [max_eq_left h.le, max_eq_left ((one_le_div hpos).mpr h.le)]
  exact IntegrableOn.congr_fun
    (hf_int.sup (integrableOn_const_Ioo : IntegrableOn (fun _ : ℝ ↦ (1 : ℝ)) (Ioo 0 ε) volume))
    heq.symm measurableSet_Ioo

private lemma tendsto_modRHS_nhdsGT_zero {N : ℕ} {p ε : ℝ} (hp : 1 < p) (hpN : p < (N : ℝ))
    (hε : 0 < ε) {f : ℝ → ℝ} (hf_nonneg : ∀ ζ, 0 ≤ ζ → 0 ≤ f ζ)
    (hf_mono : MonotoneOn f (Icc 0 ε))
    (hf_int : IntegrableOn (fun ζ ↦ f ζ / ζ ^ (1 + (N : ℝ) * (p - 1) / ((N : ℝ) - p)))
      (Ioo 0 ε) volume) :
    Tendsto (modRHS N p f) (𝓝[>] 0) (𝓝 0) := by
  set γ : ℝ := 1 + (N : ℝ) * (p - 1) / ((N : ℝ) - p)
  have hγ_gt : 1 < γ := by
    have hNp : 0 < (N : ℝ) - p := sub_pos.mpr hpN
    have hp1 : 0 < p - 1 := sub_pos.mpr hp
    have hN0 : (0 : ℝ) < N := by linarith
    dsimp only [γ]
    linarith [div_pos (mul_pos hN0 hp1) hNp]
  have hint := modRHS_integrableOn hf_int
  have hmono := modRHS_monotoneOn hp hpN hf_mono
  rw [Metric.tendsto_nhdsWithin_nhds]
  intro η hη
  by_cases hex : ∃ ζ₁ ∈ Ioo 0 ε, modRHS N p f ζ₁ < η
  · obtain ⟨ζ₁, hζ₁, hlt⟩ := hex
    refine ⟨ζ₁, hζ₁.1, fun {ζ} hζ_gt hdist ↦ ?_⟩
    have hζ_pos : 0 < ζ := hζ_gt
    have hζ_lt : ζ < ζ₁ := by
      rwa [Real.dist_eq, sub_zero, abs_of_pos hζ_pos] at hdist
    have hle := hmono ⟨hζ_pos.le, hζ_lt.le.trans hζ₁.2.le⟩ ⟨hζ₁.1.le, hζ₁.2.le⟩ hζ_lt.le
    rw [Real.dist_eq, sub_zero, abs_of_nonneg (modRHS_nonneg hf_nonneg hζ_pos.le)]
    exact hle.trans_lt hlt
  · push Not at hex
    exfalso
    have hrpow_int : IntegrableOn (fun ζ : ℝ ↦ ζ ^ (-γ)) (Ioo 0 ε) volume := by
      refine (hint.const_mul η⁻¹).mono'
        ((continuousOn_id.rpow_const (fun ζ (hζ : ζ ∈ Ioo 0 ε) ↦
          Or.inl hζ.1.ne')).aestronglyMeasurable measurableSet_Ioo) ?_
      filter_upwards [ae_restrict_mem measurableSet_Ioo] with ζ hζ
      have hpos : 0 < ζ ^ γ := Real.rpow_pos_of_pos hζ.1 γ
      have hη_le : η ≤ modRHS N p f ζ := hex ζ hζ
      rw [Real.norm_of_nonneg (Real.rpow_nonneg hζ.1.le _), Real.rpow_neg hζ.1.le, ← one_div]
      calc 1 / ζ ^ γ = η⁻¹ * (η / ζ ^ γ) := by field_simp [hη.ne', hpos.ne']
        _ ≤ η⁻¹ * (modRHS N p f ζ / ζ ^ γ) := by gcongr
    have hlt := (intervalIntegral.integrableOn_Ioo_rpow_iff hε).mp hrpow_int
    linarith

private noncomputable def clampMonotone (g : ℝ → ℝ) (ε : ℝ) (ζ : ℝ) : ℝ :=
  if ζ ≤ 0 then g 0 else if ζ ≤ ε then g ζ else g ε

private lemma monotone_clampMonotone {g : ℝ → ℝ} {ε : ℝ} (hε : 0 ≤ ε)
    (hg : MonotoneOn g (Icc 0 ε)) : Monotone (clampMonotone g ε) := by
  intro x y hxy
  dsimp only [clampMonotone]
  rcases le_or_gt x 0 with hx0 | hx0 <;> rcases le_or_gt y 0 with hy0 | hy0
  · simp [hx0, hy0]
  · simp only [hx0, hy0.not_ge, ↓reduceIte]
    split_ifs with hyε
    · exact hg ⟨le_rfl, hε⟩ ⟨hy0.le, hyε⟩ hy0.le
    · exact hg ⟨le_rfl, hε⟩ ⟨hε, le_rfl⟩ hε
  · exact absurd (hy0.trans_lt hx0) (not_lt.mpr hxy)
  · simp only [hx0.not_ge, hy0.not_ge, ↓reduceIte]
    split_ifs with hxε hyε hyε'
    · exact hg ⟨hx0.le, hxε⟩ ⟨hy0.le, hyε⟩ hxy
    · exact hg ⟨hx0.le, hxε⟩ ⟨hε, le_rfl⟩ hxε
    · exact absurd (hxy.trans hyε') hxε
    · exact le_rfl

private lemma clampMonotone_eqOn_Icc {g : ℝ → ℝ} {ε : ℝ} :
    EqOn (clampMonotone g ε) g (Icc 0 ε) := by
  intro ζ hζ
  dsimp only [clampMonotone]
  rcases eq_or_lt_of_le hζ.1 with rfl | hpos
  · simp
  · simp [hpos.not_ge, hζ.2]

end Modification

/-! ### 2. Radial profile construction and asymptotic estimates -/

section RadialProfile

/-- Radial supersolution profile `w_δ(r)` constructed from the strictly positive modified
nonlinearity `ζ ↦ max (f ζ) (ζ ^ (1 + N * (p - 1) / (N - p)))`. -/
def radialSupersolProfile (N : ℕ) (p ε δ : ℝ) (f : ℝ → ℝ) (r : ℝ) : ℝ :=
  ∫ ζ in Ioi r,
    (ζ ^ (-((N : ℝ) - 1)) *
      ∫ ξ in Ioo 0 ζ, ξ ^ (N - 1) *
        max (f (ε * (1 + ξ / δ) ^ (-(((N : ℝ) - p) / (p - 1)))))
          ((ε * (1 + ξ / δ) ^ (-(((N : ℝ) - p) / (p - 1)))) ^
            (1 + (N : ℝ) * (p - 1) / ((N : ℝ) - p)))) ^ (1 / (p - 1))

/-- Definitional equality for `radialSupersolProfile`. -/
theorem radialSupersolProfile_def (N : ℕ) (p ε δ : ℝ) (f : ℝ → ℝ) (r : ℝ) :
    radialSupersolProfile N p ε δ f r =
      ∫ ζ in Ioi r,
        (ζ ^ (-((N : ℝ) - 1)) *
          ∫ ξ in Ioo 0 ζ, ξ ^ (N - 1) *
            max (f (ε * (1 + ξ / δ) ^ (-(((N : ℝ) - p) / (p - 1)))))
              ((ε * (1 + ξ / δ) ^ (-(((N : ℝ) - p) / (p - 1)))) ^
                (1 + (N : ℝ) * (p - 1) / ((N : ℝ) - p)))) ^ (1 / (p - 1)) := by
  rfl

private noncomputable def radMap (N : ℕ) (p ε δ ξ : ℝ) : ℝ :=
  ε * (1 + ξ / δ) ^ (-(((N : ℝ) - p) / (p - 1)))

private noncomputable def radSrc (N : ℕ) (p ε δ : ℝ) (f : ℝ → ℝ) (ξ : ℝ) : ℝ :=
  modRHS N p f (radMap N p ε δ ξ)

private noncomputable def radMoment (N : ℕ) (p ε δ : ℝ) (f : ℝ → ℝ) (ζ : ℝ) : ℝ :=
  ∫ ξ in Ioo 0 ζ, ξ ^ (N - 1) * radSrc N p ε δ f ξ

private noncomputable def radSlope (N : ℕ) (p ε δ : ℝ) (f : ℝ → ℝ) (ζ : ℝ) : ℝ :=
  (ζ ^ (-((N : ℝ) - 1)) * radMoment N p ε δ f ζ) ^ (1 / (p - 1))

private lemma radialSupersolProfile_eq_integral_radSlope (N : ℕ) (p ε δ : ℝ) (f : ℝ → ℝ)
    (r : ℝ) :
    radialSupersolProfile N p ε δ f r = ∫ ζ in Ioi r, radSlope N p ε δ f ζ := by
  rfl

private lemma rpow_neg_sub_one_eq_inv_pow {N : ℕ} (hN : 1 ≤ N) {r : ℝ} (hr : 0 < r) :
    r ^ (-((N : ℝ) - 1)) = (r ^ (N - 1))⁻¹ := by
  rw [Real.rpow_neg hr.le, ← Nat.cast_pred hN, Real.rpow_natCast]

private lemma radMap_pos {N : ℕ} {p ε δ : ℝ} (hε : 0 < ε) (hδ : 0 < δ)
    {ξ : ℝ} (hξ : 0 ≤ ξ) : 0 < radMap N p ε δ ξ :=
  mul_pos hε (Real.rpow_pos_of_pos (by positivity) _)

private lemma radMap_le_eps {N : ℕ} {p ε δ : ℝ} (hp : 1 < p) (hpN : p < (N : ℝ))
    (hε : 0 < ε) (hδ : 0 < δ) {ξ : ℝ} (hξ : 0 ≤ ξ) :
    radMap N p ε δ ξ ≤ ε := by
  have hα : 0 < ((N : ℝ) - p) / (p - 1) := div_pos (sub_pos.mpr hpN) (sub_pos.mpr hp)
  have hrpow : (1 + ξ / δ) ^ (-(((N : ℝ) - p) / (p - 1))) ≤ 1 := by
    rw [Real.rpow_neg (by positivity)]
    exact inv_le_one_of_one_le₀ (Real.one_le_rpow (le_add_of_nonneg_right (div_nonneg hξ hδ.le))
      hα.le)
  calc radMap N p ε δ ξ = ε * (1 + ξ / δ) ^ (-(((N : ℝ) - p) / (p - 1))) := rfl
    _ ≤ ε * 1 := mul_le_mul_of_nonneg_left hrpow hε.le
    _ = ε := mul_one ε

private lemma radMap_lt_eps {N : ℕ} {p ε δ : ℝ} (hp : 1 < p) (hpN : p < (N : ℝ))
    (hε : 0 < ε) (hδ : 0 < δ) {ξ : ℝ} (hξ : 0 < ξ) :
    radMap N p ε δ ξ < ε := by
  have hα : 0 < ((N : ℝ) - p) / (p - 1) := div_pos (sub_pos.mpr hpN) (sub_pos.mpr hp)
  have hrpow : (1 + ξ / δ) ^ (-(((N : ℝ) - p) / (p - 1))) < 1 := by
    rw [Real.rpow_neg (by positivity)]
    exact inv_lt_one_of_one_lt₀ (Real.one_lt_rpow (lt_add_of_pos_right 1 (div_pos hξ hδ)) hα)
  calc radMap N p ε δ ξ = ε * (1 + ξ / δ) ^ (-(((N : ℝ) - p) / (p - 1))) := rfl
    _ < ε * 1 := mul_lt_mul_of_pos_left hrpow hε
    _ = ε := mul_one ε

private lemma radMap_mem_Ioo {N : ℕ} {p ε δ : ℝ} (hp : 1 < p) (hpN : p < (N : ℝ))
    (hε : 0 < ε) (hδ : 0 < δ) {ξ : ℝ} (hξ : 0 < ξ) :
    radMap N p ε δ ξ ∈ Ioo 0 ε :=
  ⟨radMap_pos hε hδ hξ.le, radMap_lt_eps hp hpN hε hδ hξ⟩

private lemma radMap_mem_Icc {N : ℕ} {p ε δ : ℝ} (hp : 1 < p) (hpN : p < (N : ℝ))
    (hε : 0 < ε) (hδ : 0 < δ) {ξ : ℝ} (hξ : 0 ≤ ξ) :
    radMap N p ε δ ξ ∈ Icc 0 ε :=
  ⟨(radMap_pos hε hδ hξ).le, radMap_le_eps hp hpN hε hδ hξ⟩

private lemma antitoneOn_radMap {N : ℕ} {p ε δ : ℝ} (hp : 1 < p) (hpN : p < (N : ℝ))
    (hε : 0 < ε) (hδ : 0 < δ) :
    AntitoneOn (radMap N p ε δ) (Ici 0) := by
  intro x hx y hy hxy
  have hα : -(((N : ℝ) - p) / (p - 1)) ≤ 0 :=
    neg_nonpos.mpr (div_nonneg (sub_pos.mpr hpN).le (sub_pos.mpr hp).le)
  have hx1 : 0 < 1 + x / δ := by positivity [hx.out]
  exact mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_nonpos hx1 (by gcongr) hα) hε.le

private lemma hasDerivAt_radMap {N : ℕ} {p ε δ : ℝ} (hδ : 0 < δ) {ξ : ℝ} (hξ : 0 ≤ ξ) :
    HasDerivAt (radMap N p ε δ)
      (-(ε * (((N : ℝ) - p) / (p - 1)) / δ) *
        (1 + ξ / δ) ^ (-(((N : ℝ) - p) / (p - 1)) - 1)) ξ := by
  have hbase : HasDerivAt (fun t : ℝ ↦ 1 + t / δ) (1 / δ) ξ := by
    have h1 := ((hasDerivAt_const ξ (1 : ℝ)).add ((hasDerivAt_id ξ).div_const δ))
    exact (h1.congr_of_eventuallyEq (Eventually.of_forall fun _ ↦ rfl)).congr_deriv (zero_add _)
  have hpos : 1 + ξ / δ ≠ 0 := by positivity
  refine ((hbase.rpow_const (Or.inl hpos)).const_mul ε).congr_deriv ?_
  ring

private lemma image_radMap_Ioi {N : ℕ} {p ε δ : ℝ} (hp : 1 < p) (hpN : p < (N : ℝ))
    (hε : 0 < ε) (hδ : 0 < δ) :
    radMap N p ε δ '' Ioi 0 = Ioo 0 ε := by
  ext ζ
  constructor
  · rintro ⟨ξ, hξ, rfl⟩
    exact radMap_mem_Ioo hp hpN hε hδ hξ
  · intro hζ
    have hα : 0 < ((N : ℝ) - p) / (p - 1) := div_pos (sub_pos.mpr hpN) (sub_pos.mpr hp)
    have hpow_gt1 : 1 < (ε / ζ) ^ (1 / (((N : ℝ) - p) / (p - 1))) :=
      Real.one_lt_rpow ((one_lt_div hζ.1).mpr hζ.2) (one_div_pos.mpr hα)
    refine ⟨δ * ((ε / ζ) ^ (1 / (((N : ℝ) - p) / (p - 1))) - 1),
      mul_pos hδ (sub_pos.mpr hpow_gt1), ?_⟩
    dsimp only [radMap]
    rw [mul_div_cancel_left₀ _ hδ.ne', add_sub_cancel, ← Real.rpow_mul (div_pos hε hζ.1).le]
    have hexp : (1 / (((N : ℝ) - p) / (p - 1))) * (-(((N : ℝ) - p) / (p - 1))) = -1 := by
      field_simp [hα.ne']
    rw [hexp, Real.rpow_neg_one, inv_div, mul_div_cancel₀ _ hε.ne']

private lemma measurable_radSrc_clamp {N : ℕ} {p ε δ : ℝ} (hp : 1 < p) (hpN : p < (N : ℝ))
    (hε : 0 < ε) (_hδ : 0 < δ) {f : ℝ → ℝ} (hf_mono : MonotoneOn f (Icc 0 ε)) :
    Measurable (fun ξ : ℝ ↦ clampMonotone (modRHS N p f) ε (radMap N p ε δ ξ)) := by
  have hm := (monotone_clampMonotone hε.le (modRHS_monotoneOn hp hpN hf_mono)).measurable
  have hcont : Continuous (fun ξ : ℝ ↦ 1 + ξ / δ) :=
    continuous_const.add (continuous_id.div_const δ)
  have hmeas_map : Measurable (radMap N p ε δ) :=
    continuous_const.measurable.mul (hcont.measurable.pow_const _)
  exact hm.comp hmeas_map

private lemma radSrc_aestronglyMeasurable_Ioi {N : ℕ} {p ε δ : ℝ} (hp : 1 < p)
    (hpN : p < (N : ℝ)) (hε : 0 < ε) (hδ : 0 < δ) {f : ℝ → ℝ}
    (hf_mono : MonotoneOn f (Icc 0 ε)) :
    AEStronglyMeasurable (radSrc N p ε δ f) (volume.restrict (Ioi 0)) := by
  refine (measurable_radSrc_clamp hp hpN hε hδ hf_mono).aestronglyMeasurable.congr ?_
  filter_upwards [ae_restrict_mem measurableSet_Ioi] with ξ hξ
  exact clampMonotone_eqOn_Icc (radMap_mem_Icc hp hpN hε hδ hξ.out.le)

private lemma radSrc_nonneg {N : ℕ} {p ε δ : ℝ} (hε : 0 < ε) (hδ : 0 < δ)
    {f : ℝ → ℝ} (hf_nonneg : ∀ ζ, 0 ≤ ζ → 0 ≤ f ζ) {ξ : ℝ} (hξ : 0 ≤ ξ) :
    0 ≤ radSrc N p ε δ f ξ :=
  modRHS_nonneg hf_nonneg (radMap_pos hε hδ hξ).le

private lemma radSrc_pos {N : ℕ} {p ε δ : ℝ} (hε : 0 < ε) (hδ : 0 < δ)
    (f : ℝ → ℝ) {ξ : ℝ} (hξ : 0 ≤ ξ) : 0 < radSrc N p ε δ f ξ :=
  modRHS_pos f (radMap_pos hε hδ hξ)

private lemma radSrc_le_eps {N : ℕ} {p ε δ : ℝ} (hp : 1 < p) (hpN : p < (N : ℝ))
    (hε : 0 < ε) (hδ : 0 < δ) {f : ℝ → ℝ} (hf_mono : MonotoneOn f (Icc 0 ε))
    {ξ : ℝ} (hξ : 0 ≤ ξ) :
    radSrc N p ε δ f ξ ≤ modRHS N p f ε :=
  modRHS_monotoneOn hp hpN hf_mono (radMap_mem_Icc hp hpN hε hδ hξ)
    ⟨hε.le, le_rfl⟩ (radMap_le_eps hp hpN hε hδ hξ)

private lemma integrableOn_radSrc_Ioo {N : ℕ} {p ε δ : ℝ} (hp : 1 < p) (hpN : p < (N : ℝ))
    (hε : 0 < ε) (hδ : 0 < δ) {f : ℝ → ℝ} (hf_nonneg : ∀ ζ, 0 ≤ ζ → 0 ≤ f ζ)
    (hf_mono : MonotoneOn f (Icc 0 ε)) {r : ℝ} :
    IntegrableOn (radSrc N p ε δ f) (Ioo 0 r) volume := by
  have hm := (radSrc_aestronglyMeasurable_Ioi hp hpN hε hδ hf_mono).mono_measure
    (Measure.restrict_mono (Ioo_subset_Ioi_self : Ioo 0 r ⊆ Ioi 0) le_rfl)
  refine (integrableOn_const_Ioo (c := modRHS N p f ε)).mono' hm ?_
  filter_upwards [ae_restrict_mem measurableSet_Ioo] with ξ hξ
  rw [Real.norm_of_nonneg (radSrc_nonneg hε hδ hf_nonneg hξ.1.le)]
  exact radSrc_le_eps hp hpN hε hδ hf_mono hξ.1.le

private lemma radSrc_mul_pow_aestronglyMeasurable_Ioi {N : ℕ} {p ε δ : ℝ} (hp : 1 < p)
    (hpN : p < (N : ℝ)) (hε : 0 < ε) (hδ : 0 < δ) {f : ℝ → ℝ}
    (hf_mono : MonotoneOn f (Icc 0 ε)) :
    AEStronglyMeasurable (fun ξ : ℝ ↦ ξ ^ (N - 1) * radSrc N p ε δ f ξ)
      (volume.restrict (Ioi 0)) :=
  (continuous_pow (N - 1)).aestronglyMeasurable.mul
    (radSrc_aestronglyMeasurable_Ioi hp hpN hε hδ hf_mono)

private lemma integrableOn_radSrc_mul_pow_Ioi {N : ℕ} {p ε δ : ℝ} (hp : 1 < p)
    (hpN : p < (N : ℝ)) (hε : 0 < ε) (hδ : 0 < δ) {f : ℝ → ℝ}
    (hf_nonneg : ∀ ζ, 0 ≤ ζ → 0 ≤ f ζ) (hf_mono : MonotoneOn f (Icc 0 ε))
    (hf_int : IntegrableOn (fun ζ ↦ f ζ / ζ ^ (1 + (N : ℝ) * (p - 1) / ((N : ℝ) - p)))
      (Ioo 0 ε) volume) :
    IntegrableOn (fun ξ : ℝ ↦ ξ ^ (N - 1) * radSrc N p ε δ f ξ) (Ioi 0) volume ∧
      ∫ ξ in Ioi 0, ξ ^ (N - 1) * radSrc N p ε δ f ξ ≤
        ((p - 1) / ((N : ℝ) - p)) * ε ^ ((N : ℝ) * (p - 1) / ((N : ℝ) - p)) * δ ^ N *
          ∫ ζ in Ioo 0 ε,
            modRHS N p f ζ / ζ ^ (1 + (N : ℝ) * (p - 1) / ((N : ℝ) - p)) := by
  have hN1 : 1 ≤ N := Nat.one_lt_cast.mp (hp.trans hpN) |>.le
  set γ : ℝ := (N : ℝ) * (p - 1) / ((N : ℝ) - p)
  set α : ℝ := ((N : ℝ) - p) / (p - 1)
  have hp1 : 0 < p - 1 := sub_pos.mpr hp
  have hNp : 0 < (N : ℝ) - p := sub_pos.mpr hpN
  set g : ℝ → ℝ := fun ζ ↦ modRHS N p f ζ / ζ ^ (1 + γ)
  have hg_int : IntegrableOn g (Ioo 0 ε) volume := modRHS_integrableOn hf_int
  set φ' : ℝ → ℝ := fun ξ ↦ -(ε * α / δ) * (1 + ξ / δ) ^ (-α - 1)
  have hanti : AntitoneOn (radMap N p ε δ) (Ioi 0) :=
    (antitoneOn_radMap hp hpN hε hδ).mono Ioi_subset_Ici_self
  have hderiv : ∀ ξ ∈ Ioi (0 : ℝ), HasDerivWithinAt (radMap N p ε δ) (φ' ξ) (Ioi 0) ξ :=
    fun ξ hξ ↦ (hasDerivAt_radMap hδ hξ.out.le).hasDerivWithinAt
  have himg : radMap N p ε δ '' Ioi 0 = Ioo 0 ε := image_radMap_Ioi hp hpN hε hδ
  have hpull_int : IntegrableOn (fun ξ ↦ (-φ' ξ) * g (radMap N p ε δ ξ)) (Ioi 0) volume := by
    have h := (integrableOn_image_iff_integrableOn_deriv_smul_of_antitoneOn
      measurableSet_Ioi hderiv hanti g).mp (himg ▸ hg_int)
    simpa only [smul_eq_mul] using h
  have hpull_eq : ∫ ξ in Ioi 0, (-φ' ξ) * g (radMap N p ε δ ξ) = ∫ ζ in Ioo 0 ε, g ζ := by
    have h := integral_image_eq_integral_deriv_smul_of_antitoneOn
      measurableSet_Ioi hderiv hanti g
    simpa only [himg, smul_eq_mul] using h.symm
  set C : ℝ := ((p - 1) / ((N : ℝ) - p)) * ε ^ γ * δ ^ N
  have hC_nn : 0 ≤ C := by positivity
  have hpt : ∀ ξ ∈ Ioi (0 : ℝ),
      ξ ^ (N - 1) * radSrc N p ε δ f ξ ≤ C * ((-φ' ξ) * g (radMap N p ε δ ξ)) := by
    intro ξ hξ
    have hs_pos : 0 < 1 + ξ / δ := by positivity [hξ.out]
    have hrad_pow : (radMap N p ε δ ξ) ^ (1 + γ) =
        ε ^ (1 + γ) * (1 + ξ / δ) ^ (-α - (N : ℝ)) := by
      dsimp only [radMap]
      rw [Real.mul_rpow hε.le (Real.rpow_nonneg hs_pos.le _), ← Real.rpow_mul hs_pos.le]
      congr 2
      dsimp only [α, γ]
      field_simp [hp1.ne', hNp.ne']
      ring
    have hs_ratio : (1 + ξ / δ) ^ (-α - 1) / (1 + ξ / δ) ^ (-α - (N : ℝ)) =
        (1 + ξ / δ) ^ (N - 1) := by
      rw [← Real.rpow_sub hs_pos]
      have hexp : (-α - 1) - (-α - (N : ℝ)) = ((N - 1 : ℕ) : ℝ) := by
        rw [Nat.cast_pred hN1]; ring
      rw [hexp, Real.rpow_natCast]
    have hε_ratio : ε / ε ^ (1 + γ) = (ε ^ γ)⁻¹ := by
      rw [Real.rpow_add hε, Real.rpow_one]
      field_simp [hε.ne', (Real.rpow_pos_of_pos hε γ).ne']
    have hsimp : (-φ' ξ) * g (radMap N p ε δ ξ) =
        (α / (δ * ε ^ γ)) * (1 + ξ / δ) ^ (N - 1) * radSrc N p ε δ f ξ := by
      dsimp only [φ', g, radSrc]
      rw [hrad_pow]
      have h1 : -(-(ε * α / δ) * (1 + ξ / δ) ^ (-α - 1)) *
          (modRHS N p f (radMap N p ε δ ξ) / (ε ^ (1 + γ) * (1 + ξ / δ) ^ (-α - (N : ℝ)))) =
          ((ε / ε ^ (1 + γ)) * (α / δ) *
            ((1 + ξ / δ) ^ (-α - 1) / (1 + ξ / δ) ^ (-α - (N : ℝ)))) *
            modRHS N p f (radMap N p ε δ ξ) := by ring
      rw [h1, hs_ratio, hε_ratio]
      ring
    have hξ_le : ξ ^ (N - 1) ≤ δ ^ (N - 1) * (1 + ξ / δ) ^ (N - 1) := by
      have h1 : ξ ≤ δ * (1 + ξ / δ) := by
        rw [mul_add, mul_one, mul_div_cancel₀ _ hδ.ne']; linarith
      exact (pow_le_pow_left₀ hξ.out.le h1 (N - 1)).trans_eq (mul_pow _ _ _)
    have hcoeff : C * (α / (δ * ε ^ γ)) = δ ^ (N - 1) := by
      have hδN : δ ^ N = δ ^ (N - 1) * δ := by
        conv_lhs => rw [← Nat.sub_add_cancel hN1, pow_succ]
      dsimp only [C, α]
      rw [hδN]
      field_simp [hp1.ne', hNp.ne', (Real.rpow_pos_of_pos hε γ).ne', hδ.ne']
    have hf_nn : 0 ≤ radSrc N p ε δ f ξ := radSrc_nonneg hε hδ hf_nonneg hξ.out.le
    rw [hsimp]
    calc ξ ^ (N - 1) * radSrc N p ε δ f ξ
        ≤ (δ ^ (N - 1) * (1 + ξ / δ) ^ (N - 1)) * radSrc N p ε δ f ξ :=
          mul_le_mul_of_nonneg_right hξ_le hf_nn
      _ = C * ((α / (δ * ε ^ γ)) * (1 + ξ / δ) ^ (N - 1) * radSrc N p ε δ f ξ) := by
          rw [← mul_assoc, ← mul_assoc, hcoeff]
  have hint_lhs : IntegrableOn (fun ξ : ℝ ↦ ξ ^ (N - 1) * radSrc N p ε δ f ξ) (Ioi 0) volume := by
    refine (hpull_int.const_mul C).mono'
      (radSrc_mul_pow_aestronglyMeasurable_Ioi hp hpN hε hδ hf_mono) ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with ξ hξ
    rw [Real.norm_of_nonneg (mul_nonneg (pow_nonneg hξ.out.le _)
      (radSrc_nonneg hε hδ hf_nonneg hξ.out.le))]
    exact hpt ξ hξ
  refine ⟨hint_lhs, ?_⟩
  calc ∫ ξ in Ioi 0, ξ ^ (N - 1) * radSrc N p ε δ f ξ
      ≤ ∫ ξ in Ioi 0, C * ((-φ' ξ) * g (radMap N p ε δ ξ)) :=
        setIntegral_mono_on hint_lhs (hpull_int.const_mul C) measurableSet_Ioi hpt
    _ = C * ∫ ζ in Ioo 0 ε, g ζ := by rw [integral_const_mul, hpull_eq]

private lemma radMoment_nonneg {N : ℕ} {p ε δ : ℝ} (hε : 0 < ε) (hδ : 0 < δ)
    {f : ℝ → ℝ} (hf_nonneg : ∀ ζ, 0 ≤ ζ → 0 ≤ f ζ) (ζ : ℝ) :
    0 ≤ radMoment N p ε δ f ζ :=
  setIntegral_nonneg measurableSet_Ioo fun _ hξ ↦
    mul_nonneg (pow_nonneg hξ.1.le _) (radSrc_nonneg hε hδ hf_nonneg hξ.1.le)

private lemma radMoment_pos {N : ℕ} {p ε δ : ℝ} (hp : 1 < p) (hpN : p < (N : ℝ))
    (hε : 0 < ε) (hδ : 0 < δ) {f : ℝ → ℝ} (hf_nonneg : ∀ ζ, 0 ≤ ζ → 0 ≤ f ζ)
    (hf_mono : MonotoneOn f (Icc 0 ε))
    (hf_int : IntegrableOn (fun ζ ↦ f ζ / ζ ^ (1 + (N : ℝ) * (p - 1) / ((N : ℝ) - p)))
      (Ioo 0 ε) volume) {ζ : ℝ} (hζ : 0 < ζ) :
    0 < radMoment N p ε δ f ζ := by
  have hint := (integrableOn_radSrc_mul_pow_Ioi hp hpN hε hδ hf_nonneg hf_mono hf_int).1.mono_set
    (Ioo_subset_Ioi_self : Ioo 0 ζ ⊆ Ioi 0)
  have hnn : 0 ≤ᵐ[volume.restrict (Ioo 0 ζ)]
      fun ξ ↦ ξ ^ (N - 1) * radSrc N p ε δ f ξ := by
    filter_upwards [ae_restrict_mem measurableSet_Ioo] with ξ hξ
    exact mul_nonneg (pow_nonneg hξ.1.le _) (radSrc_nonneg hε hδ hf_nonneg hξ.1.le)
  rw [radMoment, setIntegral_pos_iff_support_of_nonneg_ae hnn hint]
  have hsub : Ioo 0 ζ ⊆ Function.support (fun ξ ↦ ξ ^ (N - 1) * radSrc N p ε δ f ξ) ∩ Ioo 0 ζ :=
    fun ξ hξ ↦ ⟨(mul_pos (pow_pos hξ.1 _) (radSrc_pos hε hδ f hξ.1.le)).ne', hξ⟩
  exact lt_of_lt_of_le (by rw [Real.volume_Ioo]; exact ENNReal.ofReal_pos.mpr (sub_pos.mpr hζ))
    (measure_mono hsub)

private lemma radMoment_le_mul_integral_radSrc {N : ℕ} {p ε δ : ℝ} (hp : 1 < p)
    (hpN : p < (N : ℝ)) (hε : 0 < ε) (hδ : 0 < δ) {f : ℝ → ℝ}
    (hf_nonneg : ∀ ζ, 0 ≤ ζ → 0 ≤ f ζ) (hf_mono : MonotoneOn f (Icc 0 ε))
    (hf_int : IntegrableOn (fun ζ ↦ f ζ / ζ ^ (1 + (N : ℝ) * (p - 1) / ((N : ℝ) - p)))
      (Ioo 0 ε) volume) {ζ : ℝ} (_hζ : 0 < ζ) :
    radMoment N p ε δ f ζ ≤ ζ ^ (N - 1) * ∫ ξ in Ioo 0 ζ, radSrc N p ε δ f ξ := by
  have h1 := (integrableOn_radSrc_mul_pow_Ioi hp hpN hε hδ hf_nonneg hf_mono hf_int).1.mono_set
    (Ioo_subset_Ioi_self : Ioo 0 ζ ⊆ Ioi 0)
  have h2 := (integrableOn_radSrc_Ioo (N := N) hp hpN hε hδ hf_nonneg hf_mono
    (r := ζ)).const_mul (ζ ^ (N - 1))
  rw [← integral_const_mul]
  refine setIntegral_mono_on h1 h2 measurableSet_Ioo fun ξ hξ ↦ ?_
  exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀ hξ.1.le hξ.2.le _)
    (radSrc_nonneg hε hδ hf_nonneg hξ.1.le)

private lemma continuous_radMoment {N : ℕ} {p ε δ : ℝ} (hp : 1 < p) (hpN : p < (N : ℝ))
    (hε : 0 < ε) (hδ : 0 < δ) {f : ℝ → ℝ} (hf_nonneg : ∀ ζ, 0 ≤ ζ → 0 ≤ f ζ)
    (hf_mono : MonotoneOn f (Icc 0 ε))
    (hf_int : IntegrableOn (fun ζ ↦ f ζ / ζ ^ (1 + (N : ℝ) * (p - 1) / ((N : ℝ) - p)))
      (Ioo 0 ε) volume) :
    Continuous (radMoment N p ε δ f) := by
  have hint := (integrableOn_radSrc_mul_pow_Ioi hp hpN hε hδ hf_nonneg hf_mono hf_int).1
  set h_ind : ℝ → ℝ := (Ioi (0 : ℝ)).indicator fun ξ ↦ ξ ^ (N - 1) * radSrc N p ε δ f ξ
  have h_glob : Integrable h_ind volume := (integrable_indicator_iff measurableSet_Ioi).mpr hint
  have hcont_prim := h_glob.continuous_primitive 0
  have heq : radMoment N p ε δ f = fun ζ ↦ ∫ ξ in (0 : ℝ)..(max ζ 0), h_ind ξ := by
    ext ζ
    rcases le_or_gt ζ 0 with hζ | hζ
    · rw [max_eq_right hζ, intervalIntegral.integral_same]
      simp [radMoment, Ioo_eq_empty_of_le hζ]
    · rw [max_eq_left hζ.le, intervalIntegral.integral_of_le hζ.le,
        integral_Ioc_eq_integral_Ioo]
      exact setIntegral_congr_fun measurableSet_Ioo fun ξ hξ ↦
        (indicator_of_mem (mem_Ioi.mpr hξ.1)
          (fun ξ ↦ ξ ^ (N - 1) * radSrc N p ε δ f ξ)).symm
  rw [heq]
  exact hcont_prim.comp (continuous_id.max continuous_const)

private lemma radSlope_eq_zero_of_nonpos {N : ℕ} {p ε δ : ℝ} (hp : 1 < p) (f : ℝ → ℝ)
    {ζ : ℝ} (hζ : ζ ≤ 0) : radSlope N p ε δ f ζ = 0 := by
  have hm0 : radMoment N p ε δ f ζ = 0 := by simp [radMoment, Ioo_eq_empty_of_le hζ]
  have hp1 : 1 / (p - 1) ≠ 0 := (one_div_pos.mpr (sub_pos.mpr hp)).ne'
  rw [radSlope, hm0, mul_zero, Real.zero_rpow hp1]

private lemma radSlope_nonneg {N : ℕ} {p ε δ : ℝ} (hp : 1 < p) (hε : 0 < ε) (hδ : 0 < δ)
    {f : ℝ → ℝ} (hf_nonneg : ∀ ζ, 0 ≤ ζ → 0 ≤ f ζ) (ζ : ℝ) :
    0 ≤ radSlope N p ε δ f ζ := by
  rcases le_or_gt ζ 0 with hζ | hζ
  · rw [radSlope_eq_zero_of_nonpos hp f hζ]
  · exact Real.rpow_nonneg (mul_nonneg (Real.rpow_nonneg hζ.le _)
      (radMoment_nonneg hε hδ hf_nonneg ζ)) _

private lemma radSlope_pos {N : ℕ} {p ε δ : ℝ} (hp : 1 < p) (hpN : p < (N : ℝ))
    (hε : 0 < ε) (hδ : 0 < δ) {f : ℝ → ℝ} (hf_nonneg : ∀ ζ, 0 ≤ ζ → 0 ≤ f ζ)
    (hf_mono : MonotoneOn f (Icc 0 ε))
    (hf_int : IntegrableOn (fun ζ ↦ f ζ / ζ ^ (1 + (N : ℝ) * (p - 1) / ((N : ℝ) - p)))
      (Ioo 0 ε) volume) {ζ : ℝ} (hζ : 0 < ζ) :
    0 < radSlope N p ε δ f ζ :=
  Real.rpow_pos_of_pos (mul_pos (Real.rpow_pos_of_pos hζ _)
    (radMoment_pos hp hpN hε hδ hf_nonneg hf_mono hf_int hζ)) _

private lemma radSlope_le_integral_radSrc {N : ℕ} {p ε δ : ℝ} (hp : 1 < p)
    (hpN : p < (N : ℝ)) (hε : 0 < ε) (hδ : 0 < δ) {f : ℝ → ℝ}
    (hf_nonneg : ∀ ζ, 0 ≤ ζ → 0 ≤ f ζ) (hf_mono : MonotoneOn f (Icc 0 ε))
    (hf_int : IntegrableOn (fun ζ ↦ f ζ / ζ ^ (1 + (N : ℝ) * (p - 1) / ((N : ℝ) - p)))
      (Ioo 0 ε) volume) {ζ : ℝ} (hζ : 0 < ζ) :
    radSlope N p ε δ f ζ ≤ (∫ ξ in Ioo 0 ζ, radSrc N p ε δ f ξ) ^ (1 / (p - 1)) := by
  have hN1 : 1 ≤ N := Nat.one_lt_cast.mp (hp.trans hpN) |>.le
  have hp1 : 0 ≤ 1 / (p - 1) := (one_div_pos.mpr (sub_pos.mpr hp)).le
  have hpow_pos : 0 < ζ ^ (N - 1) := pow_pos hζ _
  have hle : ζ ^ (-((N : ℝ) - 1)) * radMoment N p ε δ f ζ ≤
      ∫ ξ in Ioo 0 ζ, radSrc N p ε δ f ξ := by
    rw [rpow_neg_sub_one_eq_inv_pow hN1 hζ]
    calc (ζ ^ (N - 1))⁻¹ * radMoment N p ε δ f ζ
        ≤ (ζ ^ (N - 1))⁻¹ * (ζ ^ (N - 1) * ∫ ξ in Ioo 0 ζ, radSrc N p ε δ f ξ) := by
          gcongr
          exact radMoment_le_mul_integral_radSrc hp hpN hε hδ hf_nonneg hf_mono hf_int hζ
      _ = ∫ ξ in Ioo 0 ζ, radSrc N p ε δ f ξ := by
          rw [← mul_assoc, inv_mul_cancel₀ hpow_pos.ne', one_mul]
  exact Real.rpow_le_rpow
    (mul_nonneg (Real.rpow_nonneg hζ.le _) (radMoment_nonneg hε hδ hf_nonneg ζ)) hle hp1

private lemma radSlope_le_small {N : ℕ} {p ε δ : ℝ} (hp : 1 < p) (hpN : p < (N : ℝ))
    (hε : 0 < ε) (hδ : 0 < δ) {f : ℝ → ℝ} (hf_nonneg : ∀ ζ, 0 ≤ ζ → 0 ≤ f ζ)
    (hf_mono : MonotoneOn f (Icc 0 ε))
    (hf_int : IntegrableOn (fun ζ ↦ f ζ / ζ ^ (1 + (N : ℝ) * (p - 1) / ((N : ℝ) - p)))
      (Ioo 0 ε) volume) {ζ : ℝ} (hζ : 0 < ζ) :
    radSlope N p ε δ f ζ ≤ (ζ * modRHS N p f ε) ^ (1 / (p - 1)) := by
  have hp1 : 0 ≤ 1 / (p - 1) := (one_div_pos.mpr (sub_pos.mpr hp)).le
  have hIoo_le : ∫ ξ in Ioo 0 ζ, radSrc N p ε δ f ξ ≤ ζ * modRHS N p f ε := by
    have h1 := integrableOn_radSrc_Ioo (N := N) hp hpN hε hδ hf_nonneg hf_mono (r := ζ)
    have hmono := setIntegral_mono_on h1 integrableOn_const_Ioo measurableSet_Ioo fun ξ hξ ↦
      radSrc_le_eps hp hpN hε hδ hf_mono hξ.1.le
    simpa [Real.volume_real_Ioo_of_le hζ.le] using hmono
  have hnn : 0 ≤ ∫ ξ in Ioo 0 ζ, radSrc N p ε δ f ξ :=
    setIntegral_nonneg measurableSet_Ioo fun ξ hξ ↦ radSrc_nonneg hε hδ hf_nonneg hξ.1.le
  exact (radSlope_le_integral_radSrc hp hpN hε hδ hf_nonneg hf_mono hf_int hζ).trans
    (Real.rpow_le_rpow hnn hIoo_le hp1)

private lemma radSlope_le_unit {N : ℕ} {p ε δ : ℝ} (hp : 1 < p) (hpN : p < (N : ℝ))
    (hε : 0 < ε) (hδ : 0 < δ) {f : ℝ → ℝ} (hf_nonneg : ∀ ζ, 0 ≤ ζ → 0 ≤ f ζ)
    (hf_mono : MonotoneOn f (Icc 0 ε))
    (hf_int : IntegrableOn (fun ζ ↦ f ζ / ζ ^ (1 + (N : ℝ) * (p - 1) / ((N : ℝ) - p)))
      (Ioo 0 ε) volume) {ζ : ℝ} (hζ : ζ ∈ Ioo 0 1) :
    radSlope N p ε δ f ζ ≤ (∫ ξ in Ioo 0 1, radSrc N p ε δ f ξ) ^ (1 / (p - 1)) := by
  have hp1 : 0 ≤ 1 / (p - 1) := (one_div_pos.mpr (sub_pos.mpr hp)).le
  have h2 := integrableOn_radSrc_Ioo (N := N) hp hpN hε hδ hf_nonneg hf_mono (r := 1)
  have hset := setIntegral_mono_set h2 (by
    filter_upwards [ae_restrict_mem measurableSet_Ioo] with ξ hξ
    exact radSrc_nonneg hε hδ hf_nonneg hξ.1.le)
    (Eventually.of_forall fun ξ (hξ : ξ ∈ Ioo 0 ζ) ↦ ⟨hξ.1, hξ.2.trans hζ.2⟩)
  have hnn : 0 ≤ ∫ ξ in Ioo 0 ζ, radSrc N p ε δ f ξ :=
    setIntegral_nonneg measurableSet_Ioo fun ξ hξ ↦ radSrc_nonneg hε hδ hf_nonneg hξ.1.le
  exact (radSlope_le_integral_radSrc hp hpN hε hδ hf_nonneg hf_mono hf_int hζ.1).trans
    (Real.rpow_le_rpow hnn hset hp1)

private noncomputable def tailConst (N : ℕ) (p ε : ℝ) (f : ℝ → ℝ) : ℝ :=
  (((p - 1) / ((N : ℝ) - p)) * ε ^ ((N : ℝ) * (p - 1) / ((N : ℝ) - p)) *
    ∫ ζ in Ioo 0 ε,
      modRHS N p f ζ / ζ ^ (1 + (N : ℝ) * (p - 1) / ((N : ℝ) - p))) ^ (1 / (p - 1))

private lemma radSlope_le_tail {N : ℕ} {p ε δ : ℝ} (hp : 1 < p) (hpN : p < (N : ℝ))
    (hε : 0 < ε) (hδ : 0 < δ) {f : ℝ → ℝ} (hf_nonneg : ∀ ζ, 0 ≤ ζ → 0 ≤ f ζ)
    (hf_mono : MonotoneOn f (Icc 0 ε))
    (hf_int : IntegrableOn (fun ζ ↦ f ζ / ζ ^ (1 + (N : ℝ) * (p - 1) / ((N : ℝ) - p)))
      (Ioo 0 ε) volume) {ζ : ℝ} (hζ : 0 < ζ) :
    radSlope N p ε δ f ζ ≤
      tailConst N p ε f * δ ^ ((N : ℝ) / (p - 1)) * ζ ^ (-(((N : ℝ) - 1) / (p - 1))) := by
  have hp1 : 0 < p - 1 := sub_pos.mpr hp
  have hNp : 0 < (N : ℝ) - p := sub_pos.mpr hpN
  obtain ⟨hint_tot, htot_le⟩ :=
    integrableOn_radSrc_mul_pow_Ioi hp hpN hε hδ hf_nonneg hf_mono hf_int
  have hmom_le : radMoment N p ε δ f ζ ≤
      ∫ ξ in Ioi 0, ξ ^ (N - 1) * radSrc N p ε δ f ξ := by
    refine setIntegral_mono_set hint_tot (by
      filter_upwards [ae_restrict_mem measurableSet_Ioi] with ξ hξ
      exact mul_nonneg (pow_nonneg hξ.out.le _) (radSrc_nonneg hε hδ hf_nonneg hξ.out.le))
      (Eventually.of_forall fun ξ hξ ↦ hξ.1)
  set γ : ℝ := (N : ℝ) * (p - 1) / ((N : ℝ) - p)
  set I_f : ℝ := ∫ ζ in Ioo 0 ε, modRHS N p f ζ / ζ ^ (1 + γ)
  set A : ℝ := ((p - 1) / ((N : ℝ) - p)) * ε ^ γ * I_f
  have hA_nn : 0 ≤ A := by
    have hI_nn : 0 ≤ I_f := setIntegral_nonneg measurableSet_Ioo fun x hx ↦
      div_nonneg (modRHS_nonneg hf_nonneg hx.1.le) (Real.rpow_nonneg hx.1.le _)
    positivity
  have hmul_le : ζ ^ (-((N : ℝ) - 1)) * radMoment N p ε δ f ζ ≤
      (A * δ ^ N) * ζ ^ (-((N : ℝ) - 1)) := by
    have h1 : radMoment N p ε δ f ζ ≤ A * δ ^ N :=
      (hmom_le.trans htot_le).trans_eq (by dsimp only [A]; ring)
    exact (mul_le_mul_of_nonneg_left h1 (Real.rpow_nonneg hζ.le _)).trans_eq (mul_comm _ _)
  have hrpow := Real.rpow_le_rpow
    (mul_nonneg (Real.rpow_nonneg hζ.le _) (radMoment_nonneg hε hδ hf_nonneg ζ))
    hmul_le (one_div_pos.mpr hp1).le
  refine hrpow.trans_eq ?_
  rw [Real.mul_rpow (mul_nonneg hA_nn (pow_nonneg hδ.le _)) (Real.rpow_nonneg hζ.le _),
    Real.mul_rpow hA_nn (pow_nonneg hδ.le _), ← Real.rpow_natCast δ N, ← Real.rpow_mul hδ.le,
    ← Real.rpow_mul hζ.le]
  have hδ_exp : (N : ℝ) * (1 / (p - 1)) = (N : ℝ) / (p - 1) := by ring
  have hζ_exp : -((N : ℝ) - 1) * (1 / (p - 1)) = -(((N : ℝ) - 1) / (p - 1)) := by ring
  rw [hδ_exp, hζ_exp]
  rfl

private lemma continuous_radSlope {N : ℕ} {p ε δ : ℝ} (hp : 1 < p) (hpN : p < (N : ℝ))
    (hε : 0 < ε) (hδ : 0 < δ) {f : ℝ → ℝ} (hf_nonneg : ∀ ζ, 0 ≤ ζ → 0 ≤ f ζ)
    (hf_mono : MonotoneOn f (Icc 0 ε))
    (hf_int : IntegrableOn (fun ζ ↦ f ζ / ζ ^ (1 + (N : ℝ) * (p - 1) / ((N : ℝ) - p)))
      (Ioo 0 ε) volume) :
    Continuous (radSlope N p ε δ f) := by
  have hp1 : 0 < p - 1 := sub_pos.mpr hp
  have hp1_div : 0 ≤ 1 / (p - 1) := (one_div_pos.mpr hp1).le
  have hmom_cont := continuous_radMoment hp hpN hε hδ hf_nonneg hf_mono hf_int
  rw [continuous_iff_continuousAt]
  intro ζ₀
  rcases lt_trichotomy ζ₀ 0 with hlt | rfl | hgt
  · have hev : radSlope N p ε δ f =ᶠ[𝓝 ζ₀] 0 := by
      filter_upwards [isOpen_Iio.mem_nhds hlt] with ζ hζ
      exact radSlope_eq_zero_of_nonpos hp f hζ.out.le
    exact (continuousAt_const : ContinuousAt (fun _ : ℝ ↦ (0 : ℝ)) ζ₀).congr hev.symm
  · have hleft : Tendsto (radSlope N p ε δ f) (𝓝[≤] 0) (𝓝 0) := by
      have hev : radSlope N p ε δ f =ᶠ[𝓝[≤] 0] 0 := by
        filter_upwards [self_mem_nhdsWithin] with ζ hζ
        exact radSlope_eq_zero_of_nonpos hp f hζ
      exact tendsto_const_nhds.congr' hev.symm
    have hright : Tendsto (radSlope N p ε δ f) (𝓝[>] 0) (𝓝 0) := by
      have hbound : Tendsto (fun ζ : ℝ ↦ (ζ * modRHS N p f ε) ^ (1 / (p - 1))) (𝓝[>] 0) (𝓝 0) := by
        have hcont : ContinuousAt (fun ζ : ℝ ↦ (ζ * modRHS N p f ε) ^ (1 / (p - 1))) 0 :=
          (continuousAt_id.mul continuousAt_const).rpow_const (Or.inr hp1_div)
        have hlim0 : Tendsto (fun ζ : ℝ ↦ (ζ * modRHS N p f ε) ^ (1 / (p - 1))) (𝓝 0) (𝓝 0) := by
          convert hcont.tendsto
          rw [zero_mul, Real.zero_rpow (one_div_pos.mpr hp1).ne']
        exact hlim0.mono_left nhdsWithin_le_nhds
      refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hbound ?_ ?_
      · filter_upwards [self_mem_nhdsWithin] with ζ _
        exact radSlope_nonneg hp hε hδ hf_nonneg ζ
      · filter_upwards [self_mem_nhdsWithin] with ζ hζ
        exact radSlope_le_small hp hpN hε hδ hf_nonneg hf_mono hf_int hζ.out
    have hdom : 𝓝 (0 : ℝ) = 𝓝[≤] 0 ⊔ 𝓝[>] 0 := by
      rw [← nhdsWithin_univ, ← Iic_union_Ioi (a := (0 : ℝ)), nhdsWithin_union]
    rw [ContinuousAt, radSlope_eq_zero_of_nonpos hp f le_rfl]
    exact (tendsto_sup.mpr ⟨hleft, hright⟩).mono_left hdom.le
  · have h1 : ContinuousAt (fun ζ : ℝ ↦ ζ ^ (-((N : ℝ) - 1))) ζ₀ :=
      continuousAt_id.rpow_const (Or.inl hgt.ne')
    exact (h1.mul hmom_cont.continuousAt).rpow_const (Or.inr hp1_div)

private lemma integrableOn_radSlope_Ioi {N : ℕ} {p ε δ : ℝ} (hp : 1 < p) (hpN : p < (N : ℝ))
    (hε : 0 < ε) (hδ : 0 < δ) {f : ℝ → ℝ} (hf_nonneg : ∀ ζ, 0 ≤ ζ → 0 ≤ f ζ)
    (hf_mono : MonotoneOn f (Icc 0 ε))
    (hf_int : IntegrableOn (fun ζ ↦ f ζ / ζ ^ (1 + (N : ℝ) * (p - 1) / ((N : ℝ) - p)))
      (Ioo 0 ε) volume) {r : ℝ} (hr : 0 ≤ r) :
    IntegrableOn (radSlope N p ε δ f) (Ioi r) volume := by
  have hcont := continuous_radSlope hp hpN hε hδ hf_nonneg hf_mono hf_int
  have hβ : -(((N : ℝ) - 1) / (p - 1)) < -1 := by
    rw [neg_lt_neg_iff, one_lt_div (sub_pos.mpr hp)]
    linarith
  have hint_tail : IntegrableOn (radSlope N p ε δ f) (Ioi 1) volume := by
    have hrpow := (integrableOn_Ioi_rpow_of_lt hβ zero_lt_one).const_mul
      (tailConst N p ε f * δ ^ ((N : ℝ) / (p - 1)))
    refine hrpow.mono' (hcont.aestronglyMeasurable.mono_measure Measure.restrict_le_self) ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with ζ hζ
    rw [Real.norm_of_nonneg (radSlope_nonneg hp hε hδ hf_nonneg ζ)]
    exact radSlope_le_tail hp hpN hε hδ hf_nonneg hf_mono hf_int (zero_lt_one.trans hζ)
  have hint_unit : IntegrableOn (radSlope N p ε δ f) (Ioc 0 1) volume :=
    (hcont.continuousOn.integrableOn_compact isCompact_Icc).mono_set Ioc_subset_Icc_self
  have hint_zero : IntegrableOn (radSlope N p ε δ f) (Ioi 0) volume := by
    rw [← Ioc_union_Ioi_eq_Ioi zero_le_one]
    exact hint_unit.union hint_tail
  exact hint_zero.mono_set (Ioi_subset_Ioi hr)

private lemma radialSupersolProfile_pos {N : ℕ} {p ε δ : ℝ} (hp : 1 < p) (hpN : p < (N : ℝ))
    (hε : 0 < ε) (hδ : 0 < δ) {f : ℝ → ℝ} (hf_nonneg : ∀ ζ, 0 ≤ ζ → 0 ≤ f ζ)
    (hf_mono : MonotoneOn f (Icc 0 ε))
    (hf_int : IntegrableOn (fun ζ ↦ f ζ / ζ ^ (1 + (N : ℝ) * (p - 1) / ((N : ℝ) - p)))
      (Ioo 0 ε) volume) {r : ℝ} (hr : 0 ≤ r) :
    0 < radialSupersolProfile N p ε δ f r := by
  rw [radialSupersolProfile_eq_integral_radSlope]
  have hint := integrableOn_radSlope_Ioi hp hpN hε hδ hf_nonneg hf_mono hf_int hr
  have hnn : 0 ≤ᵐ[volume.restrict (Ioi r)] radSlope N p ε δ f := by
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with ζ _
    exact radSlope_nonneg hp hε hδ hf_nonneg ζ
  rw [setIntegral_pos_iff_support_of_nonneg_ae hnn hint]
  have hsub : Ioi r ⊆ Function.support (radSlope N p ε δ f) ∩ Ioi r := fun ζ hζ ↦
    ⟨(radSlope_pos hp hpN hε hδ hf_nonneg hf_mono hf_int (hr.trans_lt hζ)).ne', hζ⟩
  have hsub1 : Ioo r (r + 1) ⊆ Ioi r := fun _ hζ ↦ hζ.1
  exact lt_of_lt_of_le (by rw [Real.volume_Ioo]; exact ENNReal.ofReal_pos.mpr (by linarith))
    (measure_mono (hsub1.trans hsub))

private lemma radialSupersolProfile_tail_bound {N : ℕ} {p ε δ : ℝ} (hp : 1 < p)
    (hpN : p < (N : ℝ)) (hε : 0 < ε) (hδ : 0 < δ) {f : ℝ → ℝ}
    (hf_nonneg : ∀ ζ, 0 ≤ ζ → 0 ≤ f ζ) (hf_mono : MonotoneOn f (Icc 0 ε))
    (hf_int : IntegrableOn (fun ζ ↦ f ζ / ζ ^ (1 + (N : ℝ) * (p - 1) / ((N : ℝ) - p)))
      (Ioo 0 ε) volume) {r : ℝ} (hr : 0 < r) :
    radialSupersolProfile N p ε δ f r ≤
      (tailConst N p ε f * ((p - 1) / ((N : ℝ) - p))) *
        δ ^ ((N : ℝ) / (p - 1)) * r ^ (-(((N : ℝ) - p) / (p - 1))) := by
  rw [radialSupersolProfile_eq_integral_radSlope]
  have hp1 : 0 < p - 1 := sub_pos.mpr hp
  have hNp : 0 < (N : ℝ) - p := sub_pos.mpr hpN
  have hβ : -(((N : ℝ) - 1) / (p - 1)) < -1 := by
    rw [neg_lt_neg_iff, one_lt_div hp1]; linarith
  have h1 := integrableOn_radSlope_Ioi hp hpN hε hδ hf_nonneg hf_mono hf_int hr.le
  have h2 := (integrableOn_Ioi_rpow_of_lt hβ hr).const_mul
    (tailConst N p ε f * δ ^ ((N : ℝ) / (p - 1)))
  have hmono := setIntegral_mono_on h1 h2 measurableSet_Ioi fun ζ hζ ↦
    radSlope_le_tail hp hpN hε hδ hf_nonneg hf_mono hf_int (hr.trans hζ)
  rw [integral_const_mul, integral_Ioi_rpow_of_lt hβ hr] at hmono
  have hexp : -(((N : ℝ) - 1) / (p - 1)) + 1 = -(((N : ℝ) - p) / (p - 1)) := by
    field_simp [hp1.ne']; ring
  have hdiv : -r ^ (-(((N : ℝ) - 1) / (p - 1)) + 1) / (-(((N : ℝ) - 1) / (p - 1)) + 1) =
      ((p - 1) / ((N : ℝ) - p)) * r ^ (-(((N : ℝ) - p) / (p - 1))) := by
    rw [hexp]; field_simp [hp1.ne', hNp.ne']
  rw [hdiv] at hmono
  exact hmono.trans_eq (by ring)

private lemma tendsto_radialSupersolProfile_atTop {N : ℕ} {p ε δ : ℝ} (hp : 1 < p)
    (hpN : p < (N : ℝ)) (hε : 0 < ε) (hδ : 0 < δ) {f : ℝ → ℝ}
    (hf_nonneg : ∀ ζ, 0 ≤ ζ → 0 ≤ f ζ) (hf_mono : MonotoneOn f (Icc 0 ε))
    (hf_int : IntegrableOn (fun ζ ↦ f ζ / ζ ^ (1 + (N : ℝ) * (p - 1) / ((N : ℝ) - p)))
      (Ioo 0 ε) volume) :
    Tendsto (radialSupersolProfile N p ε δ f) atTop (𝓝 0) := by
  have hα : 0 < ((N : ℝ) - p) / (p - 1) := div_pos (sub_pos.mpr hpN) (sub_pos.mpr hp)
  set C : ℝ := (tailConst N p ε f * ((p - 1) / ((N : ℝ) - p))) * δ ^ ((N : ℝ) / (p - 1))
  have hlim : Tendsto (fun r : ℝ ↦ C * r ^ (-(((N : ℝ) - p) / (p - 1)))) atTop (𝓝 0) := by
    simpa only [mul_zero] using (tendsto_rpow_neg_atTop hα).const_mul C
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hlim ?_ ?_
  · filter_upwards [Ioi_mem_atTop (0 : ℝ)] with r hr
    exact (radialSupersolProfile_pos hp hpN hε hδ hf_nonneg hf_mono hf_int hr.out.le).le
  · filter_upwards [Ioi_mem_atTop (0 : ℝ)] with r hr
    exact radialSupersolProfile_tail_bound hp hpN hε hδ hf_nonneg hf_mono hf_int hr.out

private lemma radialSupersolProfile_eq_add {N : ℕ} {p ε δ : ℝ} (hp : 1 < p)
    (hpN : p < (N : ℝ)) (hε : 0 < ε) (hδ : 0 < δ) {f : ℝ → ℝ}
    (hf_nonneg : ∀ ζ, 0 ≤ ζ → 0 ≤ f ζ) (hf_mono : MonotoneOn f (Icc 0 ε))
    (hf_int : IntegrableOn (fun ζ ↦ f ζ / ζ ^ (1 + (N : ℝ) * (p - 1) / ((N : ℝ) - p)))
      (Ioo 0 ε) volume) {a b : ℝ} (ha : 0 ≤ a) (hab : a ≤ b) :
    radialSupersolProfile N p ε δ f a =
      (∫ ζ in a..b, radSlope N p ε δ f ζ) + radialSupersolProfile N p ε δ f b := by
  rw [radialSupersolProfile_eq_integral_radSlope, radialSupersolProfile_eq_integral_radSlope]
  have hint_a := integrableOn_radSlope_Ioi hp hpN hε hδ hf_nonneg hf_mono hf_int ha
  have hdisj : Disjoint (Ioc a b) (Ioi b) := Set.disjoint_left.mpr fun _ hx1 hx2 ↦
    hx2.out.not_ge hx1.2
  rw [← Ioc_union_Ioi_eq_Ioi hab, setIntegral_union hdisj measurableSet_Ioi
    (hint_a.mono_set Ioc_subset_Ioi_self) (hint_a.mono_set (Ioi_subset_Ioi hab)),
    intervalIntegral.integral_of_le hab]

private lemma tendsto_integral_Ioo_radSrc {N : ℕ} {p ε : ℝ} (hp : 1 < p) (hpN : p < (N : ℝ))
    (hε : 0 < ε) {f : ℝ → ℝ} (hf_nonneg : ∀ ζ, 0 ≤ ζ → 0 ≤ f ζ)
    (hf_mono : MonotoneOn f (Icc 0 ε))
    (hf_int : IntegrableOn (fun ζ ↦ f ζ / ζ ^ (1 + (N : ℝ) * (p - 1) / ((N : ℝ) - p)))
      (Ioo 0 ε) volume) :
    Tendsto (fun δ : ℝ ↦ ∫ ξ in Ioo 0 1, radSrc N p ε δ f ξ) (𝓝[>] 0) (𝓝 0) := by
  have hα : 0 < ((N : ℝ) - p) / (p - 1) := div_pos (sub_pos.mpr hpN) (sub_pos.mpr hp)
  have hlim_rhs := tendsto_modRHS_nhdsGT_zero hp hpN hε hf_nonneg hf_mono hf_int
  have heq : ∀ δ : ℝ, (∫ ξ in Ioo 0 1, radSrc N p ε δ f ξ) =
      ∫ ξ in (0 : ℝ)..1, radSrc N p ε δ f ξ := fun δ ↦ by
    rw [intervalIntegral.integral_of_le zero_le_one, integral_Ioc_eq_integral_Ioo]
  simp_rw [heq]
  suffices h : Tendsto (fun δ : ℝ ↦ ∫ ξ in (0 : ℝ)..1, radSrc N p ε δ f ξ)
      (𝓝[>] 0) (𝓝 (∫ _ in (0 : ℝ)..1, (0 : ℝ))) by
    simpa only [intervalIntegral.integral_zero] using h
  apply intervalIntegral.tendsto_integral_filter_of_dominated_convergence
    (bound := fun _ ↦ modRHS N p f ε)
  · filter_upwards [self_mem_nhdsWithin] with δ hδ
    have hsub : uIoc (0 : ℝ) 1 ⊆ Ioi 0 := by rw [uIoc_of_le zero_le_one]; exact Ioc_subset_Ioi_self
    exact (radSrc_aestronglyMeasurable_Ioi hp hpN hε hδ.out hf_mono).mono_measure
      (Measure.restrict_mono hsub le_rfl)
  · filter_upwards [self_mem_nhdsWithin] with δ hδ
    refine Eventually.of_forall fun ξ hξ ↦ ?_
    rw [uIoc_of_le zero_le_one] at hξ
    rw [Real.norm_of_nonneg (radSrc_nonneg hε hδ.out hf_nonneg hξ.1.le)]
    exact radSrc_le_eps hp hpN hε hδ.out hf_mono hξ.1.le
  · exact intervalIntegrable_const
  · refine Eventually.of_forall fun ξ hξ ↦ ?_
    rw [uIoc_of_le zero_le_one] at hξ
    have h_atTop : Tendsto (fun δ : ℝ ↦ 1 + ξ / δ) (𝓝[>] 0) atTop := by
      have hdiv : Tendsto (fun δ : ℝ ↦ ξ / δ) (𝓝[>] 0) atTop := by
        simpa only [div_eq_mul_inv] using tendsto_inv_nhdsGT_zero.const_mul_atTop hξ.1
      exact tendsto_atTop_add_const_left _ 1 hdiv
    have hrpow : Tendsto (fun δ : ℝ ↦ radMap N p ε δ ξ) (𝓝[>] 0) (𝓝[>] 0) := by
      refine tendsto_nhdsWithin_iff.mpr ⟨?_, ?_⟩
      · dsimp only [radMap]
        simpa only [mul_zero, Function.comp_apply] using
          ((tendsto_rpow_neg_atTop hα).comp h_atTop).const_mul ε
      · filter_upwards [self_mem_nhdsWithin] with δ hδ
        exact radMap_pos hε hδ.out hξ.1.le
    exact hlim_rhs.comp hrpow

private lemma tendsto_const_mul_rpow_nhdsGT_zero {C e : ℝ} (he : 0 < e) :
    Tendsto (fun δ : ℝ ↦ C * δ ^ e) (𝓝[>] 0) (𝓝 0) := by
  have h0 : ContinuousAt (fun δ : ℝ ↦ C * δ ^ e) 0 :=
    continuousAt_const.mul (continuousAt_id.rpow_const (Or.inr he.le))
  have hz : C * (0 : ℝ) ^ e = 0 := by rw [Real.zero_rpow he.ne', mul_zero]
  exact (hz ▸ h0.tendsto).mono_left nhdsWithin_le_nhds

private lemma exists_delta_radialSupersolProfile_le {N : ℕ} {p ε : ℝ} (hp : 1 < p)
    (hpN : p < (N : ℝ)) (hε : 0 < ε) {f : ℝ → ℝ} (hf_nonneg : ∀ ζ, 0 ≤ ζ → 0 ≤ f ζ)
    (hf_mono : MonotoneOn f (Icc 0 ε))
    (hf_int : IntegrableOn (fun ζ ↦ f ζ / ζ ^ (1 + (N : ℝ) * (p - 1) / ((N : ℝ) - p)))
      (Ioo 0 ε) volume) :
    ∃ δ > 0, ∀ r ≥ 0,
      radialSupersolProfile N p ε δ f r ≤
        ε * (1 + r / δ) ^ (-(((N : ℝ) - p) / (p - 1))) := by
  have hp1 : 0 < p - 1 := sub_pos.mpr hp
  have hNp : 0 < (N : ℝ) - p := sub_pos.mpr hpN
  set α : ℝ := ((N : ℝ) - p) / (p - 1)
  have hα : 0 < α := div_pos hNp hp1
  set η : ℝ := ε * (2 : ℝ) ^ (-α)
  have hη : 0 < η := mul_pos hε (Real.rpow_pos_of_pos zero_lt_two _)
  have hw1_tend : Tendsto (fun δ : ℝ ↦ radialSupersolProfile N p ε δ f 1) (𝓝[>] 0) (𝓝 0) := by
    have hN_pos : 0 < (N : ℝ) / (p - 1) := div_pos (by linarith) hp1
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds
      (tendsto_const_mul_rpow_nhdsGT_zero (C := tailConst N p ε f * ((p - 1) / ((N : ℝ) - p)))
        hN_pos) ?_ ?_
    · filter_upwards [self_mem_nhdsWithin] with δ hδ
      exact (radialSupersolProfile_pos hp hpN hε hδ.out hf_nonneg hf_mono hf_int zero_le_one).le
    · filter_upwards [self_mem_nhdsWithin] with δ hδ
      simpa only [Real.one_rpow, mul_one] using
        radialSupersolProfile_tail_bound hp hpN hε hδ.out hf_nonneg hf_mono hf_int zero_lt_one
  have hint1_tend : Tendsto (fun δ : ℝ ↦ (∫ ξ in Ioo 0 1, radSrc N p ε δ f ξ) ^ (1 / (p - 1)))
      (𝓝[>] 0) (𝓝 0) := by
    have hpow : ContinuousAt (fun t : ℝ ↦ t ^ (1 / (p - 1))) 0 :=
      continuousAt_id.rpow_const (Or.inr (one_div_pos.mpr hp1).le)
    have hz : (0 : ℝ) ^ (1 / (p - 1)) = 0 := Real.zero_rpow (one_div_pos.mpr hp1).ne'
    exact (hz ▸ hpow.tendsto).comp (tendsto_integral_Ioo_radSrc hp hpN hε hf_nonneg hf_mono hf_int)
  have hsum_tend := hw1_tend.add hint1_tend
  rw [add_zero] at hsum_tend
  have hδ1_ev : ∀ᶠ δ in 𝓝[>] (0 : ℝ),
      radialSupersolProfile N p ε δ f 1 +
        (∫ ξ in Ioo 0 1, radSrc N p ε δ f ξ) ^ (1 / (p - 1)) < η :=
    hsum_tend.eventually (gt_mem_nhds hη)
  have hδ2_ev : ∀ᶠ δ in 𝓝[>] (0 : ℝ),
      (tailConst N p ε f * ((p - 1) / ((N : ℝ) - p))) * δ ^ (p / (p - 1)) < η :=
    (tendsto_const_mul_rpow_nhdsGT_zero (div_pos (zero_lt_one.trans hp) hp1)).eventually
      (gt_mem_nhds hη)
  have hmem : ∀ᶠ δ in 𝓝[>] (0 : ℝ), 0 < δ := self_mem_nhdsWithin
  obtain ⟨δ, hδ, hδ1, hδ2⟩ := (hmem.and (hδ1_ev.and hδ2_ev)).exists
  refine ⟨δ, hδ, fun r hr ↦ ?_⟩
  rcases lt_or_ge r δ with hrδ | hrδ
  · have hsup_le : radialSupersolProfile N p ε δ f r ≤ η := by
      rcases le_or_gt 1 r with h1r | hr1
      · have hle1 : radialSupersolProfile N p ε δ f r ≤ radialSupersolProfile N p ε δ f 1 := by
          rw [radialSupersolProfile_eq_integral_radSlope,
            radialSupersolProfile_eq_integral_radSlope]
          refine setIntegral_mono_set
            (integrableOn_radSlope_Ioi hp hpN hε hδ hf_nonneg hf_mono hf_int zero_le_one) ?_
            (Eventually.of_forall fun ζ hζ ↦ h1r.trans_lt hζ)
          filter_upwards [ae_restrict_mem measurableSet_Ioi] with ζ _
          exact radSlope_nonneg hp hε hδ hf_nonneg ζ
        have hnn : 0 ≤ (∫ ξ in Ioo 0 1, radSrc N p ε δ f ξ) ^ (1 / (p - 1)) :=
          Real.rpow_nonneg (setIntegral_nonneg measurableSet_Ioo fun ξ hξ ↦
            radSrc_nonneg hε hδ hf_nonneg hξ.1.le) _
        linarith
      · rw [radialSupersolProfile_eq_add hp hpN hε hδ hf_nonneg hf_mono hf_int hr hr1.le]
        have hint_le : ∫ ζ in r..1, radSlope N p ε δ f ζ ≤
            (∫ ξ in Ioo 0 1, radSrc N p ε δ f ξ) ^ (1 / (p - 1)) := by
          rw [intervalIntegral.integral_of_le hr1.le, integral_Ioc_eq_integral_Ioo]
          have h1 := (integrableOn_radSlope_Ioi hp hpN hε hδ hf_nonneg hf_mono hf_int hr).mono_set
            (fun _ (hx : _ ∈ Ioo r 1) ↦ hx.1)
          have hmono := setIntegral_mono_on h1 integrableOn_const_Ioo measurableSet_Ioo fun ζ hζ ↦
            radSlope_le_unit hp hpN hε hδ hf_nonneg hf_mono hf_int ⟨hr.trans_lt hζ.1, hζ.2⟩
          rw [setIntegral_const, Real.volume_real_Ioo_of_le hr1.le, smul_eq_mul] at hmono
          have hnn : 0 ≤ (∫ ξ in Ioo 0 1, radSrc N p ε δ f ξ) ^ (1 / (p - 1)) :=
            Real.rpow_nonneg (setIntegral_nonneg measurableSet_Ioo fun ξ hξ ↦
              radSrc_nonneg hε hδ hf_nonneg hξ.1.le) _
          exact hmono.trans (mul_le_of_le_one_left hnn (by linarith))
        linarith
    have h1r : 1 + r / δ ≤ 2 := by linarith [(div_lt_one hδ).mpr hrδ]
    exact hsup_le.trans (mul_le_mul_of_nonneg_left
      (Real.rpow_le_rpow_of_nonpos (by positivity) h1r (neg_nonpos.mpr hα.le)) hε.le)
  · have hr_pos : 0 < r := hδ.trans_le hrδ
    have htail := radialSupersolProfile_tail_bound hp hpN hε hδ hf_nonneg hf_mono hf_int hr_pos
    have hδ_pow : δ ^ ((N : ℝ) / (p - 1)) = δ ^ (p / (p - 1)) * δ ^ α := by
      rw [← Real.rpow_add hδ]; congr 1; dsimp only [α]; field_simp [hp1.ne']; ring
    have hcoeff : (tailConst N p ε f * ((p - 1) / ((N : ℝ) - p))) * δ ^ ((N : ℝ) / (p - 1)) ≤
        η * δ ^ α := by
      rw [hδ_pow, ← mul_assoc]
      exact mul_le_mul_of_nonneg_right hδ2.le (Real.rpow_nonneg hδ.le _)
    have h1r_le : 1 + r / δ ≤ 2 * (r / δ) := by linarith [(one_le_div hδ).mpr hrδ]
    have hpow_ge : (2 : ℝ) ^ (-α) * δ ^ α * r ^ (-α) ≤ (1 + r / δ) ^ (-α) := by
      have h1 := Real.rpow_le_rpow_of_nonpos (by positivity : 0 < 1 + r / δ) h1r_le
        (neg_nonpos.mpr hα.le)
      have h2 : (2 * (r / δ)) ^ (-α) = (2 : ℝ) ^ (-α) * δ ^ α * r ^ (-α) := by
        rw [Real.mul_rpow (by norm_num) (div_nonneg hr_pos.le hδ.le),
          Real.div_rpow hr_pos.le hδ.le, div_eq_mul_inv, ← Real.rpow_neg hδ.le, neg_neg]
        ring
      exact h2 ▸ h1
    calc radialSupersolProfile N p ε δ f r
        ≤ (tailConst N p ε f * ((p - 1) / ((N : ℝ) - p))) * δ ^ ((N : ℝ) / (p - 1)) *
            r ^ (-α) := htail
      _ ≤ (η * δ ^ α) * r ^ (-α) :=
          mul_le_mul_of_nonneg_right hcoeff (Real.rpow_nonneg hr_pos.le _)
      _ = ε * ((2 : ℝ) ^ (-α) * δ ^ α * r ^ (-α)) := by dsimp only [η]; ring
      _ ≤ ε * (1 + r / δ) ^ (-α) := mul_le_mul_of_nonneg_left hpow_ge hε.le

end RadialProfile

/-! ### 3. Global `C^1` regularity, weak supersolution verification, and Theorem 2.2 -/

section SupersolutionVerification

private lemma hasDerivAt_radialSupersolProfile {N : ℕ} {p ε δ : ℝ} (hp : 1 < p)
    (hpN : p < (N : ℝ)) (hε : 0 < ε) (hδ : 0 < δ) {f : ℝ → ℝ}
    (hf_nonneg : ∀ ζ, 0 ≤ ζ → 0 ≤ f ζ) (hf_mono : MonotoneOn f (Icc 0 ε))
    (hf_int : IntegrableOn (fun ζ ↦ f ζ / ζ ^ (1 + (N : ℝ) * (p - 1) / ((N : ℝ) - p)))
      (Ioo 0 ε) volume) {r : ℝ} (hr : 0 < r) :
    HasDerivAt (radialSupersolProfile N p ε δ f) (-radSlope N p ε δ f r) r := by
  have hcont := continuous_radSlope hp hpN hε hδ hf_nonneg hf_mono hf_int
  have hint_prim : HasDerivAt (fun s : ℝ ↦
      radialSupersolProfile N p ε δ f (r / 2) - ∫ ζ in (r / 2)..s, radSlope N p ε δ f ζ)
      (-radSlope N p ε δ f r) r := by
    have h1 := intervalIntegral.integral_hasDerivAt_right (hcont.intervalIntegrable (r / 2) r)
      (hcont.stronglyMeasurableAtFilter _ _) hcont.continuousAt
    simpa only [zero_sub] using h1.const_sub (radialSupersolProfile N p ε δ f (r / 2))
  refine hint_prim.congr_of_eventuallyEq ?_
  filter_upwards [isOpen_Ioi.mem_nhds (by linarith : r / 2 < r)] with s hs
  rw [radialSupersolProfile_eq_add hp hpN hε hδ hf_nonneg hf_mono hf_int (by linarith) hs.out.le]
  ring

private lemma radialSupersolProfile_zero_sub {N : ℕ} {p ε δ : ℝ} (hp : 1 < p)
    (hpN : p < (N : ℝ)) (hε : 0 < ε) (hδ : 0 < δ) {f : ℝ → ℝ}
    (hf_nonneg : ∀ ζ, 0 ≤ ζ → 0 ≤ f ζ) (hf_mono : MonotoneOn f (Icc 0 ε))
    (hf_int : IntegrableOn (fun ζ ↦ f ζ / ζ ^ (1 + (N : ℝ) * (p - 1) / ((N : ℝ) - p)))
      (Ioo 0 ε) volume) {r : ℝ} (hr : 0 ≤ r) :
    radialSupersolProfile N p ε δ f 0 - radialSupersolProfile N p ε δ f r =
      ∫ ζ in (0 : ℝ)..r, radSlope N p ε δ f ζ := by
  rw [radialSupersolProfile_eq_add hp hpN hε hδ hf_nonneg hf_mono hf_int le_rfl hr]
  ring

private lemma hasFDerivAt_norm_euclid {N : ℕ} {x : ℝ^[N]} (hx : x ≠ 0) :
    HasFDerivAt (fun y : ℝ^[N] ↦ ‖y‖) (‖x‖⁻¹ • innerSL ℝ x) x := by
  have hsq : HasFDerivAt (fun y : ℝ^[N] ↦ ‖y‖ ^ 2) (2 • innerSL ℝ x) x :=
    (hasStrictFDerivAt_norm_sq x).hasFDerivAt
  have hcomp := (Real.hasDerivAt_sqrt
    (pow_ne_zero 2 (norm_ne_zero_iff.mpr hx))).comp_hasFDerivAt x hsq
  have heq : (Real.sqrt ∘ fun y : ℝ^[N] ↦ ‖y‖ ^ 2) = fun y : ℝ^[N] ↦ ‖y‖ :=
    funext fun y ↦ Real.sqrt_sq (norm_nonneg y)
  rw [heq] at hcomp
  refine hcomp.congr_fderiv ?_
  ext y
  rw [Real.sqrt_sq (norm_nonneg x)]
  simp only [smul_apply, innerSL_apply_apply, nsmul_eq_mul, smul_eq_mul, Nat.cast_ofNat]
  field_simp [norm_ne_zero_iff.mpr hx]

private noncomputable def radialGrad (N : ℕ) (p ε δ : ℝ) (f : ℝ → ℝ) (x : ℝ^[N]) : ℝ^[N] :=
  if x = 0 then 0 else (-radSlope N p ε δ f ‖x‖ / ‖x‖) • x

private lemma radialGrad_zero (N : ℕ) (p ε δ : ℝ) (f : ℝ → ℝ) :
    radialGrad N p ε δ f 0 = 0 := by simp [radialGrad]

private lemma radialGrad_of_ne {N : ℕ} (p ε δ : ℝ) (f : ℝ → ℝ) {x : ℝ^[N]} (hx : x ≠ 0) :
    radialGrad N p ε δ f x = (-radSlope N p ε δ f ‖x‖ / ‖x‖) • x := by
  simp [radialGrad, hx]

private lemma hasFDerivAt_radialProfile {N : ℕ} {p ε δ : ℝ} (hp : 1 < p) (hpN : p < (N : ℝ))
    (hε : 0 < ε) (hδ : 0 < δ) {f : ℝ → ℝ} (hf_nonneg : ∀ ζ, 0 ≤ ζ → 0 ≤ f ζ)
    (hf_mono : MonotoneOn f (Icc 0 ε))
    (hf_int : IntegrableOn (fun ζ ↦ f ζ / ζ ^ (1 + (N : ℝ) * (p - 1) / ((N : ℝ) - p)))
      (Ioo 0 ε) volume) (x : ℝ^[N]) :
    HasFDerivAt (fun y : ℝ^[N] ↦ radialSupersolProfile N p ε δ f ‖y‖)
      (innerSL ℝ (radialGrad N p ε δ f x)) x := by
  rcases eq_or_ne x 0 with rfl | hx
  · rw [radialGrad_zero, map_zero, hasFDerivAt_iff_tendsto]
    have hp1 : 0 < 1 / (p - 1) := one_div_pos.mpr (sub_pos.mpr hp)
    have hlim : Tendsto (fun y : ℝ^[N] ↦ (‖y‖ * modRHS N p f ε) ^ (1 / (p - 1))) (𝓝 0) (𝓝 0) := by
      have h0 : ContinuousAt (fun y : ℝ^[N] ↦ (‖y‖ * modRHS N p f ε) ^ (1 / (p - 1))) 0 :=
        (continuousAt_id.norm.mul continuousAt_const).rpow_const (Or.inr hp1.le)
      have hz : (‖(0 : ℝ^[N])‖ * modRHS N p f ε) ^ (1 / (p - 1)) = 0 := by
        rw [norm_zero, zero_mul, Real.zero_rpow hp1.ne']
      exact hz ▸ h0.tendsto
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hlim
      (fun y ↦ mul_nonneg (inv_nonneg.mpr (norm_nonneg _)) (norm_nonneg _)) fun y ↦ ?_
    simp only [sub_zero, zero_apply, norm_zero]
    rcases eq_or_ne y 0 with rfl | hy
    · rw [norm_zero, inv_zero, zero_mul, zero_mul, Real.zero_rpow hp1.ne']
    · have hy_pos : 0 < ‖y‖ := norm_pos_iff.mpr hy
      have hsub : radialSupersolProfile N p ε δ f ‖y‖ - radialSupersolProfile N p ε δ f 0 =
          -(∫ ζ in (0 : ℝ)..‖y‖, radSlope N p ε δ f ζ) := by
        linarith [radialSupersolProfile_zero_sub hp hpN hε hδ hf_nonneg hf_mono hf_int
          (norm_nonneg y)]
      have hint_nn : 0 ≤ ∫ ζ in (0 : ℝ)..‖y‖, radSlope N p ε δ f ζ :=
        intervalIntegral.integral_nonneg (norm_nonneg y) fun ζ _ ↦
          radSlope_nonneg hp hε hδ hf_nonneg ζ
      have hint_le : ∫ ζ in (0 : ℝ)..‖y‖, radSlope N p ε δ f ζ ≤
          ‖y‖ * (‖y‖ * modRHS N p f ε) ^ (1 / (p - 1)) := by
        rw [intervalIntegral.integral_of_le (norm_nonneg y), integral_Ioc_eq_integral_Ioo]
        have hcont := continuous_radSlope hp hpN hε hδ hf_nonneg hf_mono hf_int
        have h1 : IntegrableOn (radSlope N p ε δ f) (Ioo 0 ‖y‖) volume :=
          (hcont.continuousOn.integrableOn_compact isCompact_Icc).mono_set Ioo_subset_Icc_self
        have hmono := setIntegral_mono_on h1 integrableOn_const_Ioo measurableSet_Ioo fun ζ hζ ↦ by
          have hε_nn : 0 ≤ modRHS N p f ε := modRHS_nonneg hf_nonneg hε.le
          exact (radSlope_le_small hp hpN hε hδ hf_nonneg hf_mono hf_int hζ.1).trans
            (Real.rpow_le_rpow (mul_nonneg hζ.1.le hε_nn)
              (mul_le_mul_of_nonneg_right hζ.2.le hε_nn) hp1.le)
        simpa [Real.volume_real_Ioo_of_le (norm_nonneg y)] using hmono
      rw [hsub, Real.norm_of_nonpos (neg_nonpos.mpr hint_nn), neg_neg]
      calc ‖y‖⁻¹ * ∫ ζ in (0 : ℝ)..‖y‖, radSlope N p ε δ f ζ
          ≤ ‖y‖⁻¹ * (‖y‖ * (‖y‖ * modRHS N p f ε) ^ (1 / (p - 1))) :=
            mul_le_mul_of_nonneg_left hint_le (inv_nonneg.mpr (norm_nonneg _))
        _ = (‖y‖ * modRHS N p f ε) ^ (1 / (p - 1)) := by
            rw [← mul_assoc, inv_mul_cancel₀ hy_pos.ne', one_mul]
  · have hx_pos : 0 < ‖x‖ := norm_pos_iff.mpr hx
    have hw := hasDerivAt_radialSupersolProfile hp hpN hε hδ hf_nonneg hf_mono hf_int hx_pos
    refine (hw.comp_hasFDerivAt x (hasFDerivAt_norm_euclid hx)).congr_fderiv ?_
    ext v
    rw [radialGrad_of_ne p ε δ f hx]
    simp only [smul_apply, innerSL_apply_apply, real_inner_smul_left, smul_eq_mul]
    ring

private lemma continuous_radialGrad {N : ℕ} {p ε δ : ℝ} (hp : 1 < p) (hpN : p < (N : ℝ))
    (hε : 0 < ε) (hδ : 0 < δ) {f : ℝ → ℝ} (hf_nonneg : ∀ ζ, 0 ≤ ζ → 0 ≤ f ζ)
    (hf_mono : MonotoneOn f (Icc 0 ε))
    (hf_int : IntegrableOn (fun ζ ↦ f ζ / ζ ^ (1 + (N : ℝ) * (p - 1) / ((N : ℝ) - p)))
      (Ioo 0 ε) volume) :
    Continuous (radialGrad N p ε δ f) := by
  have hcont := continuous_radSlope hp hpN hε hδ hf_nonneg hf_mono hf_int
  rw [continuous_iff_continuousAt]
  intro x
  rcases eq_or_ne x 0 with rfl | hx
  · rw [ContinuousAt, radialGrad_zero, tendsto_zero_iff_norm_tendsto_zero]
    have hnorm : ∀ y : ℝ^[N], ‖radialGrad N p ε δ f y‖ = radSlope N p ε δ f ‖y‖ := fun y ↦ by
      rcases eq_or_ne y 0 with rfl | hy
      · simp [radialGrad_zero, radSlope_eq_zero_of_nonpos hp f le_rfl]
      · have hy_pos : 0 < ‖y‖ := norm_pos_iff.mpr hy
        rw [radialGrad_of_ne p ε δ f hy, norm_smul, Real.norm_eq_abs, abs_div, abs_neg,
          abs_of_nonneg (radSlope_nonneg hp hε hδ hf_nonneg ‖y‖),
          abs_of_pos hy_pos, div_mul_cancel₀ _ hy_pos.ne']
    simp_rw [hnorm]
    have h0 : radSlope N p ε δ f ‖(0 : ℝ^[N])‖ = 0 := by
      simpa only [norm_zero] using radSlope_eq_zero_of_nonpos hp f le_rfl
    exact h0 ▸ (hcont.comp continuous_norm).continuousAt
  · have hev : radialGrad N p ε δ f =ᶠ[𝓝 x]
        fun y ↦ (-radSlope N p ε δ f ‖y‖ / ‖y‖) • y := by
      filter_upwards [(isClosed_singleton.isOpen_compl).mem_nhds hx] with y hy
      exact radialGrad_of_ne p ε δ f hy
    have hc : ContinuousAt (fun y : ℝ^[N] ↦ (-radSlope N p ε δ f ‖y‖ / ‖y‖) • y) x :=
      ((hcont.comp continuous_norm).neg.continuousAt.div continuous_norm.continuousAt
        (norm_ne_zero_iff.mpr hx)).smul continuousAt_id
    exact hc.congr hev.symm

private lemma isLocW1pOn_radialProfile {N : ℕ} {p ε δ : ℝ} (hp : 1 < p) (hpN : p < (N : ℝ))
    (hε : 0 < ε) (hδ : 0 < δ) {f : ℝ → ℝ} (hf_nonneg : ∀ ζ, 0 ≤ ζ → 0 ≤ f ζ)
    (hf_mono : MonotoneOn f (Icc 0 ε))
    (hf_int : IntegrableOn (fun ζ ↦ f ζ / ζ ^ (1 + (N : ℝ) * (p - 1) / ((N : ℝ) - p)))
      (Ioo 0 ε) volume) :
    EllipticPDE.IsLocW1pOn p (⊤ : Opens ℝ^[N])
      (fun x : ℝ^[N] ↦ radialSupersolProfile N p ε δ f ‖x‖)
      (radialGrad N p ε δ f) := by
  set u : ℝ^[N] → ℝ := fun x ↦ radialSupersolProfile N p ε δ f ‖x‖
  have hfd := hasFDerivAt_radialProfile hp hpN hε hδ hf_nonneg hf_mono hf_int
  have hgrad_cont := continuous_radialGrad hp hpN hε hδ hf_nonneg hf_mono hf_int
  have hfderiv_eq : fderiv ℝ u = fun x ↦ innerSL ℝ (radialGrad N p ε δ f x) :=
    funext fun x ↦ (hfd x).fderiv
  have hcd : ContDiff ℝ 1 u := contDiff_one_iff_fderiv.mpr
    ⟨fun x ↦ (hfd x).differentiableAt,
      hfderiv_eq ▸ (innerSL ℝ (E := ℝ^[N])).continuous.comp hgrad_cont⟩
  have hloc := EllipticPDE.IsLocW1pOn.of_contDiffOn (N := N) (Ω := (⊤ : Opens ℝ^[N])) hp.le
    hcd.contDiffOn
  have hgrad_eq : ∇ u = radialGrad N p ε δ f := by
    funext x; apply (InnerProductSpace.toDual ℝ ℝ^[N]).injective; ext v; simp [gradient, hfderiv_eq]
  rwa [hgrad_eq] at hloc

private lemma essInfUniv_radialProfile {N : ℕ} {p ε δ : ℝ} (hp : 1 < p) (hpN : p < (N : ℝ))
    (hε : 0 < ε) (hδ : 0 < δ) {f : ℝ → ℝ} (hf_nonneg : ∀ ζ, 0 ≤ ζ → 0 ≤ f ζ)
    (hf_mono : MonotoneOn f (Icc 0 ε))
    (hf_int : IntegrableOn (fun ζ ↦ f ζ / ζ ^ (1 + (N : ℝ) * (p - 1) / ((N : ℝ) - p)))
      (Ioo 0 ε) volume) :
    essInfUniv (fun x : ℝ^[N] ↦ radialSupersolProfile N p ε δ f ‖x‖) = 0 := by
  have hN1 : 1 ≤ N := Nat.one_lt_cast.mp (hp.trans hpN) |>.le
  have : NeZero N := ⟨by omega⟩
  set u : ℝ^[N] → ℝ := fun x ↦ radialSupersolProfile N p ε δ f ‖x‖
  have hu_nn : ∀ᵐ x ∂volume, 0 ≤ u x := Eventually.of_forall fun x ↦
    (radialSupersolProfile_pos hp hpN hε hδ hf_nonneg hf_mono hf_int (norm_nonneg x)).le
  refine le_antisymm ?_ (essInfUniv_nonneg hu_nn)
  by_contra hlt
  push Not at hlt
  have hlim := tendsto_radialSupersolProfile_atTop hp hpN hε hδ hf_nonneg hf_mono hf_int
  obtain ⟨R, hR⟩ := (hlim.eventually (gt_mem_nhds hlt)).exists_forall_of_atTop
  have hae : ∀ᵐ x ∂volume, essInfUniv u ≤ u x := (le_essInfUniv_iff hu_nn).mp le_rfl
  let S : Set ℝ^[N] := (closedBall (0 : ℝ^[N]) (max R 0))ᶜ
  have hS_ne : S.Nonempty := by
    let e₀ : ℝ^[N] := PiLp.single 2 ⟨0, hN1⟩ (1 : ℝ)
    have he₀ : ‖e₀‖ = 1 := by simp [e₀, PiLp.norm_single]
    refine ⟨(max R 0 + 1) • e₀, ?_⟩
    rw [mem_compl_iff, mem_closedBall_zero_iff, norm_smul, he₀, mul_one,
      Real.norm_of_nonneg (by positivity)]
    linarith [le_max_right R 0]
  have hS_pos : 0 < volume S := isClosed_closedBall.isOpen_compl.measure_pos volume hS_ne
  have hS_null : volume S = 0 := by
    refine measure_mono_null (fun x hx ↦ ?_) (ae_iff.mp hae)
    rw [mem_compl_iff, mem_closedBall_zero_iff, not_le] at hx
    exact not_le.mpr (hR ‖x‖ ((le_max_left R 0).trans hx.le))
  exact hS_pos.ne' hS_null

private lemma pLaplaceOp_radialGrad_sphere {N : ℕ} {p ε δ : ℝ} (hp : 1 < p)
    (hpN : p < (N : ℝ)) (hε : 0 < ε) (hδ : 0 < δ) {f : ℝ → ℝ}
    (hf_nonneg : ∀ ζ, 0 ≤ ζ → 0 ≤ f ζ) (hf_mono : MonotoneOn f (Icc 0 ε))
    (hf_int : IntegrableOn (fun ζ ↦ f ζ / ζ ^ (1 + (N : ℝ) * (p - 1) / ((N : ℝ) - p)))
      (Ioo 0 ε) volume) {r : ℝ} (hr : 0 < r) (ω : sphere (0 : ℝ^[N]) 1) :
    pLaplaceOp N p (r • ω.1) (radialGrad N p ε δ f (r • ω.1)) =
      -((r ^ (N - 1))⁻¹ * radMoment N p ε δ f r) • ω.1 := by
  have hN1 : 1 ≤ N := Nat.one_lt_cast.mp (hp.trans hpN) |>.le
  have hx_norm : ‖r • ω.1‖ = r := by
    rw [norm_smul, Real.norm_of_nonneg hr.le, mem_sphere_zero_iff_norm.mp ω.2, mul_one]
  have hx_ne : r • ω.1 ≠ 0 := by rw [← norm_ne_zero_iff, hx_norm]; exact hr.ne'
  have hslope_pos : 0 < radSlope N p ε δ f r :=
    radSlope_pos hp hpN hε hδ hf_nonneg hf_mono hf_int hr
  have hgrad_norm : ‖radialGrad N p ε δ f (r • ω.1)‖ = radSlope N p ε δ f r := by
    rw [radialGrad_of_ne p ε δ f hx_ne, norm_smul, hx_norm, Real.norm_eq_abs, abs_div, abs_neg,
      abs_of_pos hslope_pos, abs_of_pos hr, div_mul_cancel₀ _ hr.ne']
  have hslope_pow : radSlope N p ε δ f r ^ (p - 1) =
      (r ^ (N - 1))⁻¹ * radMoment N p ε δ f r := by
    dsimp only [radSlope]
    rw [← Real.rpow_mul (mul_nonneg (Real.rpow_nonneg hr.le _)
        (radMoment_nonneg hε hδ hf_nonneg r)),
      one_div_mul_cancel (sub_pos.mpr hp).ne', Real.rpow_one, rpow_neg_sub_one_eq_inv_pow hN1 hr]
  rw [pLaplaceOp_apply, hgrad_norm, radialGrad_of_ne p ε δ f hx_ne, hx_norm, smul_smul, smul_smul]
  congr 1
  have hmul_pow : radSlope N p ε δ f r ^ (p - 2) * radSlope N p ε δ f r =
      radSlope N p ε δ f r ^ (p - 1) := by
    rw [← Real.rpow_add_one hslope_pos.ne']; congr 1; ring
  calc radSlope N p ε δ f r ^ (p - 2) * (-radSlope N p ε δ f r / r) * r
      = -(radSlope N p ε δ f r ^ (p - 2) * radSlope N p ε δ f r) * (r / r) := by ring
    _ = -((r ^ (N - 1))⁻¹ * radMoment N p ε δ f r) := by
        rw [hmul_pow, div_self hr.ne', mul_one, hslope_pow]

private lemma polar_pLaplace_eq_radSrc {N : ℕ} {p ε δ : ℝ} (hp : 1 < p) (hpN : p < (N : ℝ))
    (hε : 0 < ε) (hδ : 0 < δ) {f : ℝ → ℝ} (hf_nonneg : ∀ ζ, 0 ≤ ζ → 0 ≤ f ζ)
    (hf_mono : MonotoneOn f (Icc 0 ε))
    (hf_int : IntegrableOn (fun ζ ↦ f ζ / ζ ^ (1 + (N : ℝ) * (p - 1) / ((N : ℝ) - p)))
      (Ioo 0 ε) volume)
    (φ : 𝓓((⊤ : Opens ℝ^[N]), ℝ)) (hφ : ∀ x, 0 ≤ φ x) {R : ℝ} (hR_pos : 0 < R)
    (hφ_out : ∀ x ∉ ball (0 : ℝ^[N]) R, (φ : ℝ^[N] → ℝ) x = 0)
    (hiA_ball : IntegrableOn (fun x ↦
      ⟪pLaplaceOp N p x (radialGrad N p ε δ f x), ∇ (φ : ℝ^[N] → ℝ) x⟫_ℝ)
      (ball (0 : ℝ^[N]) R) volume)
    (hF_int_ball : IntegrableOn (fun x ↦ radSrc N p ε δ f ‖x‖ * φ x)
      (ball (0 : ℝ^[N]) R) volume) :
    ∫ x in ball (0 : ℝ^[N]) R,
        ⟪pLaplaceOp N p x (radialGrad N p ε δ f x), ∇ (φ : ℝ^[N] → ℝ) x⟫_ℝ ∂volume =
      ∫ x in ball (0 : ℝ^[N]) R, radSrc N p ε δ f ‖x‖ * φ x ∂volume := by
  have hN1 : 1 ≤ N := Nat.one_lt_cast.mp (hp.trans hpN) |>.le
  have hgradφ_cont : Continuous (∇ (φ : ℝ^[N] → ℝ)) :=
    (InnerProductSpace.toDual ℝ ℝ^[N]).symm.continuous.comp
      (φ.contDiff.continuous_fderiv (by simp))
  rw [TauCeti.setIntegral_ball_eq_polar hN1 hiA_ball,
    TauCeti.setIntegral_ball_eq_polar hN1 hF_int_ball]
  set σ : Measure (sphere (0 : ℝ^[N]) 1) := (volume : Measure ℝ^[N]).toSphere
  have h_line_deriv : ∀ (r : ℝ) (ω : sphere (0 : ℝ^[N]) 1),
      HasDerivAt (fun s : ℝ ↦ (φ : ℝ^[N] → ℝ) (s • ω.1))
        ⟪∇ (φ : ℝ^[N] → ℝ) (r • ω.1), ω.1⟫_ℝ r := fun r ω ↦ by
    have hfd := (φ.contDiff.differentiable (by simp) (r • ω.1)).hasFDerivAt
    have hline : HasDerivAt (fun s : ℝ ↦ s • ω.1) ω.1 r := by
      simpa using (hasDerivAt_id r).smul_const ω.1
    simpa only [Function.comp_def, inner_gradient_left] using hfd.comp_hasDerivAt r hline
  have hLHS_simpl : (∫ r in Ioo (0 : ℝ) R, r ^ (N - 1) *
        ∫ ω : sphere (0 : ℝ^[N]) 1,
          ⟪pLaplaceOp N p (r • ω.1) (radialGrad N p ε δ f (r • ω.1)),
            ∇ (φ : ℝ^[N] → ℝ) (r • ω.1)⟫_ℝ ∂σ) =
      ∫ r in Ioo (0 : ℝ) R, ∫ ω : sphere (0 : ℝ^[N]) 1,
        radMoment N p ε δ f r * (-deriv (fun s : ℝ ↦ (φ : ℝ^[N] → ℝ) (s • ω.1)) r) ∂σ := by
    refine setIntegral_congr_fun measurableSet_Ioo fun r hr ↦ ?_
    rw [← integral_const_mul]
    refine integral_congr_ae (Eventually.of_forall fun ω ↦ ?_)
    dsimp only
    have hder := (h_line_deriv r ω).deriv
    rw [pLaplaceOp_radialGrad_sphere hp hpN hε hδ hf_nonneg hf_mono hf_int hr.1 ω,
      real_inner_smul_left, real_inner_comm, hder]
    have hpow_ne : r ^ (N - 1) ≠ 0 := (pow_pos hr.1 (N - 1)).ne'
    calc r ^ (N - 1) * (-((r ^ (N - 1))⁻¹ * radMoment N p ε δ f r) *
          ⟪∇ (φ : ℝ^[N] → ℝ) (r • ω.1), ω.1⟫_ℝ)
        = (r ^ (N - 1) * (r ^ (N - 1))⁻¹) *
            (radMoment N p ε δ f r * -⟪∇ (φ : ℝ^[N] → ℝ) (r • ω.1), ω.1⟫_ℝ) := by ring
      _ = radMoment N p ε δ f r * -⟪∇ (φ : ℝ^[N] → ℝ) (r • ω.1), ω.1⟫_ℝ := by
          rw [mul_inv_cancel₀ hpow_ne, one_mul]
  have hmom_cont := continuous_radMoment hp hpN hε hδ hf_nonneg hf_mono hf_int
  have hswap1_int : Integrable (Function.uncurry fun r (ω : sphere (0 : ℝ^[N]) 1) ↦
      radMoment N p ε δ f r * (-deriv (fun s : ℝ ↦ (φ : ℝ^[N] → ℝ) (s • ω.1)) r))
      ((volume.restrict (Ioo (0 : ℝ) R)).prod σ) := by
    have heq_deriv : (Function.uncurry fun r (ω : sphere (0 : ℝ^[N]) 1) ↦
        radMoment N p ε δ f r * (-deriv (fun s : ℝ ↦ (φ : ℝ^[N] → ℝ) (s • ω.1)) r)) =
        fun q : ℝ × sphere (0 : ℝ^[N]) 1 ↦
          radMoment N p ε δ f q.1 * (-⟪∇ (φ : ℝ^[N] → ℝ) (q.1 • q.2.1), q.2.1⟫_ℝ) := by
      ext ⟨r, ω⟩; simp only [Function.uncurry_apply_pair, (h_line_deriv r ω).deriv]
    rw [heq_deriv]
    have hc : Continuous (fun q : ℝ × sphere (0 : ℝ^[N]) 1 ↦
        radMoment N p ε δ f q.1 * (-⟪∇ (φ : ℝ^[N] → ℝ) (q.1 • q.2.1), q.2.1⟫_ℝ)) :=
      (hmom_cont.comp continuous_fst).mul (((hgradφ_cont.comp
          (continuous_fst.smul (continuous_subtype_val.comp continuous_snd))).inner
        (continuous_subtype_val.comp continuous_snd)).neg)
    have hmono := (hc.continuousOn.integrableOn_compact
      ((isCompact_Icc (a := (0 : ℝ)) (b := R)).prod isCompact_univ)
      (μ := volume.prod σ)).mono_set (Set.prod_mono
        (Ioo_subset_Icc_self : Ioo 0 R ⊆ Icc 0 R) (Subset.refl _))
    rwa [IntegrableOn, ← Measure.prod_restrict, Measure.restrict_univ] at hmono
  have hinner_ibp : ∀ ω : sphere (0 : ℝ^[N]) 1,
      (∫ r in Ioo (0 : ℝ) R,
        radMoment N p ε δ f r * (-deriv (fun s : ℝ ↦ (φ : ℝ^[N] → ℝ) (s • ω.1)) r)) =
      ∫ r in Ioo (0 : ℝ) R, r ^ (N - 1) * (radSrc N p ε δ f r * φ (r • ω.1)) := fun ω ↦ by
    have hint_iv : IntervalIntegrable (fun ξ : ℝ ↦ ξ ^ (N - 1) * radSrc N p ε δ f ξ) volume 0 R :=
      (intervalIntegrable_iff_integrableOn_Ioc_of_le hR_pos.le).mpr
        ((integrableOn_radSrc_mul_pow_Ioi hp hpN hε hδ hf_nonneg hf_mono hf_int).1.mono_set
          (Ioc_subset_Ioi_self : Ioc 0 R ⊆ Ioi 0))
    have hψ_deriv : ∀ r ∈ Icc (0 : ℝ) R,
        HasDerivAt (fun s : ℝ ↦ -(φ : ℝ^[N] → ℝ) (s • ω.1))
          (-deriv (fun s : ℝ ↦ (φ : ℝ^[N] → ℝ) (s • ω.1)) r) r := fun r _ ↦ by
      rw [(h_line_deriv r ω).deriv]; exact (h_line_deriv r ω).neg
    have hψ'_cont : ContinuousOn
        (fun r : ℝ ↦ -deriv (fun s : ℝ ↦ (φ : ℝ^[N] → ℝ) (s • ω.1)) r) (Icc 0 R) := by
      have heq : (fun r : ℝ ↦ -deriv (fun s : ℝ ↦ (φ : ℝ^[N] → ℝ) (s • ω.1)) r) =
          fun r ↦ -⟪∇ (φ : ℝ^[N] → ℝ) (r • ω.1), ω.1⟫_ℝ :=
        funext fun r ↦ by rw [(h_line_deriv r ω).deriv]
      rw [heq]
      exact ((hgradφ_cont.comp (continuous_id.smul continuous_const)).inner
        continuous_const).neg.continuousOn
    have hibp := TauCeti.integral_deriv_mul_primitive_eq_sub_of_le hR_pos.le hψ_deriv hψ'_cont
      hint_iv
    have hφR : -(φ : ℝ^[N] → ℝ) (R • ω.1) = 0 := by
      have hnot : R • ω.1 ∉ ball (0 : ℝ^[N]) R := by
        rw [mem_ball_zero_iff, norm_smul, Real.norm_of_nonneg hR_pos.le,
          mem_sphere_zero_iff_norm.mp ω.2, mul_one]
        exact lt_irrefl R
      rw [hφ_out _ hnot, neg_zero]
    rw [hφR, zero_mul, zero_sub] at hibp
    have hlhs : (∫ r in Ioo (0 : ℝ) R,
          radMoment N p ε δ f r * (-deriv (fun s : ℝ ↦ (φ : ℝ^[N] → ℝ) (s • ω.1)) r)) =
        ∫ r in (0 : ℝ)..R, (-deriv (fun s : ℝ ↦ (φ : ℝ^[N] → ℝ) (s • ω.1)) r) *
          ∫ ξ in (0 : ℝ)..r, ξ ^ (N - 1) * radSrc N p ε δ f ξ := by
      rw [intervalIntegral.integral_of_le hR_pos.le, integral_Ioc_eq_integral_Ioo]
      refine setIntegral_congr_fun measurableSet_Ioo fun r hr ↦ ?_
      rw [intervalIntegral.integral_of_le hr.1.le, integral_Ioc_eq_integral_Ioo, mul_comm]; rfl
    have hrhs : -(∫ r in (0 : ℝ)..R,
          (-(φ : ℝ^[N] → ℝ) (r • ω.1)) * (r ^ (N - 1) * radSrc N p ε δ f r)) =
        ∫ r in Ioo (0 : ℝ) R, r ^ (N - 1) * (radSrc N p ε δ f r * φ (r • ω.1)) := by
      rw [← intervalIntegral.integral_neg, intervalIntegral.integral_of_le hR_pos.le,
        integral_Ioc_eq_integral_Ioo]
      exact setIntegral_congr_fun measurableSet_Ioo fun r _ ↦ by ring
    rw [hlhs, hibp, hrhs]
  have hRHS_simpl : (∫ r in Ioo (0 : ℝ) R, r ^ (N - 1) *
        ∫ ω : sphere (0 : ℝ^[N]) 1, radSrc N p ε δ f ‖r • ω.1‖ * φ (r • ω.1) ∂σ) =
      ∫ r in Ioo (0 : ℝ) R, ∫ ω : sphere (0 : ℝ^[N]) 1,
        r ^ (N - 1) * (radSrc N p ε δ f r * φ (r • ω.1)) ∂σ := by
    refine setIntegral_congr_fun measurableSet_Ioo fun r hr ↦ ?_
    rw [← integral_const_mul]
    refine integral_congr_ae (Eventually.of_forall fun ω ↦ ?_)
    dsimp only
    rw [norm_smul, Real.norm_of_nonneg hr.1.le, mem_sphere_zero_iff_norm.mp ω.2, mul_one]
  have hswap2_int : Integrable (Function.uncurry fun r (ω : sphere (0 : ℝ^[N]) 1) ↦
      r ^ (N - 1) * (radSrc N p ε δ f r * φ (r • ω.1)))
      ((volume.restrict (Ioo (0 : ℝ) R)).prod σ) := by
    have : IsFiniteMeasure (volume.restrict (Ioo (0 : ℝ) R)) :=
      ⟨by rw [Measure.restrict_apply_univ, Real.volume_Ioo]; exact ENNReal.ofReal_lt_top⟩
    obtain ⟨Mφ, hMφ⟩ := (isCompact_closedBall (0 : ℝ^[N]) R).exists_bound_of_continuousOn
      φ.contDiff.continuous.continuousOn
    have hprod : (volume.restrict (Ioo (0 : ℝ) R)).prod σ =
        (volume.prod σ).restrict (Ioo (0 : ℝ) R ×ˢ (univ : Set (sphere (0 : ℝ^[N]) 1))) := by
      rw [← Measure.prod_restrict, Measure.restrict_univ]
    have hmeas : AEStronglyMeasurable (Function.uncurry fun r (ω : sphere (0 : ℝ^[N]) 1) ↦
        r ^ (N - 1) * (radSrc N p ε δ f r * φ (r • ω.1)))
        ((volume.restrict (Ioo (0 : ℝ) R)).prod σ) := by
      have hm_clamp : Measurable (fun q : ℝ × sphere (0 : ℝ^[N]) 1 ↦
          q.1 ^ (N - 1) * (clampMonotone (modRHS N p f) ε (radMap N p ε δ q.1) *
            φ (q.1 • q.2.1))) :=
        ((continuous_pow (N - 1)).measurable.comp measurable_fst).mul
          (((measurable_radSrc_clamp hp hpN hε hδ hf_mono).comp measurable_fst).mul
            ((φ.contDiff.continuous.comp
              (continuous_fst.smul (continuous_subtype_val.comp continuous_snd))).measurable))
      refine hm_clamp.aestronglyMeasurable.congr ?_
      rw [hprod]
      filter_upwards [ae_restrict_mem (measurableSet_Ioo.prod MeasurableSet.univ)] with q hq
      dsimp only [Function.uncurry, radSrc]
      rw [clampMonotone_eqOn_Icc (radMap_mem_Icc hp hpN hε hδ hq.1.1.le)]
    refine (integrable_const (R ^ (N - 1) * (modRHS N p f ε * max Mφ 0))).mono' hmeas ?_
    rw [hprod]
    filter_upwards [ae_restrict_mem (measurableSet_Ioo.prod MeasurableSet.univ)] with q hq
    have hmem : q.1 • q.2.1 ∈ closedBall (0 : ℝ^[N]) R := by
      rw [mem_closedBall_zero_iff, norm_smul, Real.norm_of_nonneg hq.1.1.le,
        mem_sphere_zero_iff_norm.mp q.2.2, mul_one]
      exact hq.1.2.le
    have hφ_bd : φ (q.1 • q.2.1) ≤ max Mφ 0 :=
      (le_trans (le_abs_self _) (hMφ _ hmem)).trans (le_max_left _ _)
    have h1 : 0 ≤ q.1 ^ (N - 1) * (radSrc N p ε δ f q.1 * φ (q.1 • q.2.1)) :=
      mul_nonneg (pow_nonneg hq.1.1.le _)
        (mul_nonneg (radSrc_nonneg hε hδ hf_nonneg hq.1.1.le) (hφ _))
    rw [Function.uncurry_apply_pair, Real.norm_of_nonneg h1]
    exact mul_le_mul (pow_le_pow_left₀ hq.1.1.le hq.1.2.le _)
      (mul_le_mul (radSrc_le_eps hp hpN hε hδ hf_mono hq.1.1.le) hφ_bd (hφ _)
        (modRHS_nonneg hf_nonneg hε.le))
      (mul_nonneg (radSrc_nonneg hε hδ hf_nonneg hq.1.1.le) (hφ _))
      (pow_nonneg hR_pos.le _)
  calc (∫ r in Ioo (0 : ℝ) R, r ^ (N - 1) *
        ∫ ω : sphere (0 : ℝ^[N]) 1,
          ⟪pLaplaceOp N p (r • ω.1) (radialGrad N p ε δ f (r • ω.1)),
            ∇ (φ : ℝ^[N] → ℝ) (r • ω.1)⟫_ℝ ∂σ)
      = ∫ r in Ioo (0 : ℝ) R, (∫ ω : sphere (0 : ℝ^[N]) 1,
          radMoment N p ε δ f r * (-deriv (fun s : ℝ ↦ (φ : ℝ^[N] → ℝ) (s • ω.1)) r) ∂σ) :=
        hLHS_simpl
    _ = ∫ ω : sphere (0 : ℝ^[N]) 1, (∫ r in Ioo (0 : ℝ) R,
          radMoment N p ε δ f r * (-deriv (fun s : ℝ ↦ (φ : ℝ^[N] → ℝ) (s • ω.1)) r)) ∂σ :=
        integral_integral_swap hswap1_int
    _ = ∫ ω : sphere (0 : ℝ^[N]) 1, (∫ r in Ioo (0 : ℝ) R,
          r ^ (N - 1) * (radSrc N p ε δ f r * φ (r • ω.1))) ∂σ :=
        integral_congr_ae (Eventually.of_forall fun ω ↦ hinner_ibp ω)
    _ = ∫ r in Ioo (0 : ℝ) R, (∫ ω : sphere (0 : ℝ^[N]) 1,
          r ^ (N - 1) * (radSrc N p ε δ f r * φ (r • ω.1)) ∂σ) :=
        (integral_integral_swap hswap2_int).symm
    _ = ∫ r in Ioo (0 : ℝ) R, r ^ (N - 1) *
          ∫ ω : sphere (0 : ℝ^[N]) 1, radSrc N p ε δ f ‖r • ω.1‖ * φ (r • ω.1) ∂σ :=
        hRHS_simpl.symm

private lemma isGlobalPLaplaceSupersol_radialProfile {N : ℕ} {p ε δ : ℝ} (hp : 1 < p)
    (hpN : p < (N : ℝ)) (hε : 0 < ε) (hδ : 0 < δ) {f : ℝ → ℝ}
    (hf_nonneg : ∀ ζ, 0 ≤ ζ → 0 ≤ f ζ) (hf_mono : MonotoneOn f (Icc 0 ε))
    (hf_int : IntegrableOn (fun ζ ↦ f ζ / ζ ^ (1 + (N : ℝ) * (p - 1) / ((N : ℝ) - p)))
      (Ioo 0 ε) volume)
    (hle_cap : ∀ r ≥ 0,
      radialSupersolProfile N p ε δ f r ≤
        ε * (1 + r / δ) ^ (-(((N : ℝ) - p) / (p - 1)))) :
    IsGlobalPLaplaceSupersol p f
      (fun x : ℝ^[N] ↦ radialSupersolProfile N p ε δ f ‖x‖)
      (radialGrad N p ε δ f) := by
  set u : ℝ^[N] → ℝ := fun x ↦ radialSupersolProfile N p ε δ f ‖x‖
  set grad_u : ℝ^[N] → ℝ^[N] := radialGrad N p ε δ f
  have hu_pos : ∀ x, 0 < u x := fun x ↦
    radialSupersolProfile_pos hp hpN hε hδ hf_nonneg hf_mono hf_int (norm_nonneg x)
  have hu_le_map : ∀ x, u x ≤ radMap N p ε δ ‖x‖ := fun x ↦ hle_cap ‖x‖ (norm_nonneg x)
  have hu_mem_Icc : ∀ x, u x ∈ Icc 0 ε := fun x ↦
    ⟨(hu_pos x).le, (hu_le_map x).trans (radMap_le_eps hp hpN hε hδ (norm_nonneg x))⟩
  have hu_cont : Continuous u := continuous_iff_continuousAt.mpr fun x ↦
    (hasFDerivAt_radialProfile hp hpN hε hδ hf_nonneg hf_mono hf_int x).continuousAt
  have hf_meas : Measurable (fun x : ℝ^[N] ↦ f (u x)) := by
    have heq : (fun x : ℝ^[N] ↦ f (u x)) = fun x ↦ clampMonotone f ε (u x) := funext fun x ↦
      (clampMonotone_eqOn_Icc (hu_mem_Icc x)).symm
    rw [heq]
    exact (monotone_clampMonotone hε.le hf_mono).measurable.comp hu_cont.measurable
  have hloc_f : LocallyIntegrableOn (fun x : ℝ^[N] ↦ f (u x))
      ((⊤ : Opens ℝ^[N]) : Set ℝ^[N]) volume := by
    refine ((locallyIntegrable_const (modRHS N p f ε)).mono hf_meas.aestronglyMeasurable
      (Eventually.of_forall fun x ↦ ?_)).locallyIntegrableOn _
    have hf_nn : 0 ≤ f (u x) := hf_nonneg (u x) (hu_pos x).le
    have hf_le : f (u x) ≤ modRHS N p f ε :=
      (le_max_left _ _).trans <| (modRHS_monotoneOn hp hpN hf_mono (hu_mem_Icc x)
        (radMap_mem_Icc hp hpN hε hδ (norm_nonneg x)) (hu_le_map x)).trans
        (radSrc_le_eps hp hpN hε hδ hf_mono (norm_nonneg x))
    rw [Real.norm_of_nonneg hf_nn, Real.norm_of_nonneg (modRHS_nonneg hf_nonneg hε.le)]
    exact hf_le
  rw [isGlobalPLaplaceSupersol_iff, isGlobalSupersol_iff]
  refine ⟨Eventually.of_forall fun x ↦ (hu_pos x).le,
    EllipticPDE.isCaratheodoryEllipticSupersol_iff.mpr
      ⟨isLocW1pOn_radialProfile hp hpN hε hδ hf_nonneg hf_mono hf_int, hloc_f, fun φ hφ ↦ ?_⟩⟩
  have hpLap_cont : Continuous (fun x : ℝ^[N] ↦ pLaplaceOp N p x (grad_u x)) := by
    have heq : (fun x : ℝ^[N] ↦ pLaplaceOp N p x (grad_u x)) =
        fun x ↦ TauCeti.PDE.pLaplaceVec p (grad_u x) := funext fun x ↦ by
      rw [pLaplaceOp_apply, TauCeti.PDE.pLaplaceVec_def]
    rw [heq]
    exact (TauCeti.PDE.continuous_pLaplaceVec (E := ℝ^[N]) hp).comp
      (continuous_radialGrad hp hpN hε hδ hf_nonneg hf_mono hf_int)
  have hgradφ_cont : Continuous (∇ (φ : ℝ^[N] → ℝ)) :=
    (InnerProductSpace.toDual ℝ ℝ^[N]).symm.continuous.comp
      (φ.contDiff.continuous_fderiv (by simp))
  have hinner_supp : HasCompactSupport (fun x : ℝ^[N] ↦ ⟪pLaplaceOp N p x (grad_u x),
      ∇ (φ : ℝ^[N] → ℝ) x⟫_ℝ) :=
    (φ.hasCompactSupport.fderiv ℝ).mono fun x hx h0 ↦ hx (by simp [gradient, h0])
  have hiA : Integrable (fun x ↦ ⟪pLaplaceOp N p x (grad_u x), ∇ (φ : ℝ^[N] → ℝ) x⟫_ℝ)
      (volume.restrict ((⊤ : Opens ℝ^[N]) : Set ℝ^[N])) := by
    rw [Opens.coe_top, Measure.restrict_univ]
    exact (hpLap_cont.inner hgradφ_cont).integrable_of_hasCompactSupport hinner_supp
  have hif : Integrable (fun x ↦ f (u x) * φ x)
      (volume.restrict ((⊤ : Opens ℝ^[N]) : Set ℝ^[N])) := by
    rw [Opens.coe_top, Measure.restrict_univ]
    have hsmul := φ.integrable_smul (by
      simpa only [Opens.coe_top, locallyIntegrableOn_univ] using hloc_f)
    exact hsmul.congr (Eventually.of_forall fun x ↦ by simp [smul_eq_mul, mul_comm])
  refine ⟨hiA, hif, ?_⟩
  obtain ⟨R₀, hR₀⟩ := φ.hasCompactSupport.isBounded.subset_ball (0 : ℝ^[N])
  set R : ℝ := max R₀ 1
  have hR_pos : 0 < R := lt_of_lt_of_le zero_lt_one (le_max_right R₀ 1)
  have hR_supp : tsupport (φ : ℝ^[N] → ℝ) ⊆ ball (0 : ℝ^[N]) R :=
    hR₀.trans (ball_subset_ball (le_max_left R₀ 1))
  have hφ_out : ∀ x ∉ ball (0 : ℝ^[N]) R, (φ : ℝ^[N] → ℝ) x = 0 := fun x hx ↦
    image_eq_zero_of_notMem_tsupport fun hm ↦ hx (hR_supp hm)
  have hgrad_out : ∀ x ∉ ball (0 : ℝ^[N]) R, ∇ (φ : ℝ^[N] → ℝ) x = 0 := fun x hx ↦ by
    have hnot : x ∉ tsupport (φ : ℝ^[N] → ℝ) := fun hm ↦ hx (hR_supp hm)
    simp [gradient, fderiv_of_notMem_tsupport ℝ hnot]
  have hf_ball : ∫ x in ((⊤ : Opens ℝ^[N]) : Set ℝ^[N]), f (u x) * φ x ∂volume =
      ∫ x in ball (0 : ℝ^[N]) R, f (u x) * φ x ∂volume := by
    rw [Opens.coe_top, setIntegral_univ,
      ← setIntegral_eq_integral_of_forall_compl_eq_zero (s := ball (0 : ℝ^[N]) R)
        fun x hx ↦ by simp [hφ_out x hx]]
  have hA_ball : ∫ x in ((⊤ : Opens ℝ^[N]) : Set ℝ^[N]),
        ⟪pLaplaceOp N p x (grad_u x), ∇ (φ : ℝ^[N] → ℝ) x⟫_ℝ ∂volume =
      ∫ x in ball (0 : ℝ^[N]) R,
        ⟪pLaplaceOp N p x (grad_u x), ∇ (φ : ℝ^[N] → ℝ) x⟫_ℝ ∂volume := by
    rw [Opens.coe_top, setIntegral_univ,
      ← setIntegral_eq_integral_of_forall_compl_eq_zero (s := ball (0 : ℝ^[N]) R)
        fun x hx ↦ by simp [hgrad_out x hx]]
  have hF_meas : Measurable (fun x : ℝ^[N] ↦ radSrc N p ε δ f ‖x‖) := by
    have heq : (fun x : ℝ^[N] ↦ radSrc N p ε δ f ‖x‖) =
        fun x ↦ clampMonotone (modRHS N p f) ε (radMap N p ε δ ‖x‖) := funext fun x ↦
      (clampMonotone_eqOn_Icc (radMap_mem_Icc hp hpN hε hδ (norm_nonneg x))).symm
    exact heq ▸ (measurable_radSrc_clamp hp hpN hε hδ hf_mono).comp continuous_norm.measurable
  have hF_int_ball : IntegrableOn (fun x : ℝ^[N] ↦ radSrc N p ε δ f ‖x‖ * φ x)
      (ball (0 : ℝ^[N]) R) volume := by
    have hconst : IntegrableOn (fun x : ℝ^[N] ↦ modRHS N p f ε * φ x)
        (ball (0 : ℝ^[N]) R) volume :=
      ((φ.contDiff.continuous.const_mul (modRHS N p f ε)).continuousOn.integrableOn_compact
        (isCompact_closedBall 0 R)).mono_set ball_subset_closedBall
    refine hconst.mono' (hF_meas.aestronglyMeasurable.mul
      φ.contDiff.continuous.aestronglyMeasurable) ?_
    filter_upwards [ae_restrict_mem measurableSet_ball] with x _
    rw [Real.norm_of_nonneg (mul_nonneg (radSrc_nonneg hε hδ hf_nonneg (norm_nonneg x)) (hφ x))]
    exact mul_le_mul_of_nonneg_right
      (radSrc_le_eps hp hpN hε hδ hf_mono (norm_nonneg x)) (hφ x)
  rw [Opens.coe_top, Measure.restrict_univ] at hiA hif
  have hA_eq_F := polar_pLaplace_eq_radSrc hp hpN hε hδ hf_nonneg hf_mono hf_int φ hφ hR_pos
    hφ_out hiA.integrableOn hF_int_ball
  rw [hf_ball, hA_ball, hA_eq_F]
  refine setIntegral_mono_on hif.integrableOn hF_int_ball measurableSet_ball fun x _ ↦ ?_
  exact mul_le_mul_of_nonneg_right ((le_max_left _ _).trans
    (modRHS_monotoneOn hp hpN hf_mono (hu_mem_Icc x)
      (radMap_mem_Icc hp hpN hε hδ (norm_nonneg x)) (hu_le_map x))) (hφ x)

/-- Existence of a positive global `p`-Laplace supersolution `-Δ_p u ≥ f(u)` in `ℝ^[N]` with
`essInfUniv u = 0` when `1 < p < N`, `f ≥ 0` on `[0, ∞)`, `f` is monotone on `[0, ε]`, and
`ζ ↦ f ζ / ζ ^ (1 + N * (p - 1) / (N - p))` is integrable on `(0, ε)`. -/
theorem theorem_2_2 {N : ℕ} {p ε : ℝ} (hp : 1 < p) (hpN : p < (N : ℝ)) (hε : 0 < ε)
    {f : ℝ → ℝ} (hf_nonneg : ∀ ζ, 0 ≤ ζ → 0 ≤ f ζ) (hf_mono : MonotoneOn f (Icc 0 ε))
    (hf_int : IntegrableOn (fun ζ ↦ f ζ / ζ ^ (1 + (N : ℝ) * (p - 1) / ((N : ℝ) - p)))
      (Ioo 0 ε) volume) :
    ∃ (u : ℝ^[N] → ℝ) (grad_u : ℝ^[N] → ℝ^[N]),
      IsGlobalPLaplaceSupersol p f u grad_u ∧ essInfUniv u = 0 ∧ ∀ x, 0 < u x := by
  obtain ⟨δ, hδ, hle⟩ :=
    exists_delta_radialSupersolProfile_le hp hpN hε hf_nonneg hf_mono hf_int
  refine ⟨fun x ↦ radialSupersolProfile N p ε δ f ‖x‖, radialGrad N p ε δ f,
    isGlobalPLaplaceSupersol_radialProfile hp hpN hε hδ hf_nonneg hf_mono hf_int hle,
    essInfUniv_radialProfile hp hpN hε hδ hf_nonneg hf_mono hf_int, fun x ↦ ?_⟩
  exact radialSupersolProfile_pos hp hpN hε hδ hf_nonneg hf_mono hf_int (norm_nonneg x)

end SupersolutionVerification

end Papers.arxiv_2401_07095

end
