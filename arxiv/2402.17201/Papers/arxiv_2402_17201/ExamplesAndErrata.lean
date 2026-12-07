module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ahmed S. Alahmed, Guido Cavraro, Andrey
   Bernstein, Lang Tong, "A Decentralized Market Mechanism for Energy Communities under
   Operating Envelopes", arXiv:2402.17201 (v3), https://arxiv.org/abs/2402.17201v3. Original paper
   copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2402_17201.BuyRateComparativeStatics
public import Papers.arxiv_2402_17201.SellRateComparativeStatics

import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow

/-!
# Intended-Domain Quadratic Utility Witnesses and Source Discrepancy Counterexamples

Constructs the paper's canonical quadratic utility model (`\eqref{eq:UtilityForm}` in
`num.tex`), proves non-vacuity and strict positive VoC across all five aggregate-OE regimes on
concrete two-member, two-device energy communities, and exhibits machine-checked counterexamples to
the four source discrepancies documented in `README.md#formalization-notes`.

## Main declarations

- `quadUtility`, `quadMargUtil`: saturating quadratic utility `U(d) = α d - (β/2) d²` on
  `[0, α/β]` with strong concavity (`strongConcaveOn_quadUtility`), differentiability
  (`hasDerivAt_quadUtility`), and closed-form clamped inverse (`clampedInv_quadMargUtil`).
- `sampleQuadraticCommunity`: non-degenerate 2-member, 2-device quadratic community with
  `π⁻ < π⁺`, `∑ z̄_i < z̄_𝒩`, and `z̲_𝒩 < ∑ z̲_i`.
- `sampleQuadraticCommunity_nonvacuity_all_regimes`: joint realizability and strict `0 < VoC_0(r)`
  witnesses in each of the five community operating regimes.
- `erratum1_priceOrder_counterexample`, `erratum2_positiveVoC_boundary_counterexamples`,
  `erratum3_compStatics_counterexamples`, `erratum4_strictBox_counterexample`: machine-checked
  counterexamples for all four errata in `arXiv:2402.17201v3`.

## Source correspondence

- `num.tex` (`\eqref{eq:UtilityForm}`), `MktMech.tex:65-69`, `VoC.tex:10-15`, `VoC.tex:35`,
  `appendixB_v2/CompStatics.tex:4-20`, and `appendixB_v2/WelfareLem_v2.tex:4`.
-/

public section

namespace Papers.arxiv_2402_17201

open Set Filter EnergyCommunity
open scoped Topology

noncomputable section

section QuadraticUtility

/-- Saturating quadratic device utility `U(d) = α d - (β/2) d²` for `d ≤ α/β` and `α²/(2β)`
above. -/
def quadUtility (α β d : ℝ) : ℝ :=
  if d ≤ α / β then α * d - β / 2 * d ^ 2 else α ^ 2 / (2 * β)

/-- Marginal utility `L(d) = max (α - β d) 0` of `quadUtility α β`. -/
def quadMargUtil (α β d : ℝ) : ℝ :=
  if d ≤ α / β then α - β * d else 0

theorem quadUtility_of_le {α β d : ℝ} (hd : d ≤ α / β) :
    quadUtility α β d = α * d - β / 2 * d ^ 2 := by
  unfold quadUtility; exact ite_eq_left_iff.mpr fun hn ↦ absurd hd hn

theorem quadMargUtil_of_le {α β d : ℝ} (hd : d ≤ α / β) :
    quadMargUtil α β d = α - β * d := by
  unfold quadMargUtil; exact ite_eq_left_iff.mpr fun hn ↦ absurd hd hn

private lemma quadUtility_sub_apex {α β x : ℝ} (hβ : β ≠ 0) :
    quadUtility α β x - α ^ 2 / (2 * β) =
      if x ≤ α / β then -(β / 2) * (x - α / β) ^ 2 else 0 := by
  unfold quadUtility
  split_ifs
  · field_simp [hβ]; ring
  · ring

/-- Differentiability of `quadUtility α β` at any `d ≤ α / β` with derivative
`quadMargUtil α β d` when `0 < β`. -/
theorem hasDerivAt_quadUtility {α β d : ℝ} (hβ : 0 < β) (hd : d ≤ α / β) :
    HasDerivAt (quadUtility α β) (quadMargUtil α β d) d := by
  rcases lt_or_eq_of_le hd with hlt | rfl
  · rw [quadMargUtil_of_le hd]
    have hpoly : HasDerivAt (fun x ↦ α * x - β / 2 * x ^ 2) (α - β * d) d := by
      have h1 : HasDerivAt (fun x ↦ α * x) (α * 1) d := (hasDerivAt_id d).const_mul α
      have h2 : HasDerivAt (fun x ↦ β / 2 * x ^ 2) (β / 2 * (2 * d ^ 1)) d :=
        (hasDerivAt_pow 2 d).const_mul (β / 2)
      convert h1.sub h2 using 1; ring
    refine hpoly.congr_of_eventuallyEq ?_
    filter_upwards [Iio_mem_nhds hlt] with x hx
    exact quadUtility_of_le (le_of_lt hx)
  · rw [quadMargUtil_of_le le_rfl, show α - β * (α / β) = 0 by field_simp [hβ.ne']; ring,
      hasDerivAt_iff_tendsto, show quadUtility α β (α / β) = α ^ 2 / (2 * β) by
        rw [quadUtility_of_le le_rfl]; field_simp [hβ.ne']; ring]
    refine squeeze_zero_norm (a := fun x ↦ β / 2 * |x - α / β|) ?_ ?_
    · intro x
      rw [norm_mul, norm_inv, norm_norm, norm_norm, smul_zero, sub_zero, Real.norm_eq_abs,
        Real.norm_eq_abs, quadUtility_sub_apex hβ.ne']
      split_ifs
      · rw [abs_mul, abs_neg, abs_of_pos (half_pos hβ), abs_pow, sq]
        by_cases hx : x - α / β = 0
        · simp [hx]
        · have hpos : 0 < |x - α / β| := abs_pos.mpr hx
          exact le_of_eq <| by
            calc
              |x - α / β|⁻¹ * (β / 2 * (|x - α / β| * |x - α / β|)) =
                  β / 2 * (|x - α / β|⁻¹ * |x - α / β|) * |x - α / β| := by ring
              _ = β / 2 * |x - α / β| := by rw [inv_mul_cancel₀ hpos.ne', mul_one]
      · simp only [abs_zero, mul_zero]; positivity
    · have hlim : Tendsto (fun x : ℝ ↦ β / 2 * |x - α / β|) (𝓝 (α / β))
          (𝓝 (β / 2 * |α / β - α / β|)) :=
        (continuous_const.mul (continuous_id.sub continuous_const).abs).continuousAt
      simpa using hlim

theorem continuousOn_quadMargUtil {α β l u : ℝ} (hu : u ≤ α / β) :
    ContinuousOn (quadMargUtil α β) (Icc l u) := by
  have heq : EqOn (quadMargUtil α β) (fun x ↦ α - β * x) (Icc l u) := fun x hx ↦
    quadMargUtil_of_le (hx.2.trans hu)
  exact (continuous_const.sub (continuous_const.mul continuous_id)).continuousOn.congr heq

/-- Strong concavity of `quadUtility α β` with modulus `β` on any closed interval `[l, u]` below
the saturation threshold `α / β`. -/
theorem strongConcaveOn_quadUtility {α β l u : ℝ} (hu : u ≤ α / β) :
    StrongConcaveOn (Icc l u) β (quadUtility α β) := by
  refine ⟨convex_Icc l u, fun x hx y hy a b ha hb hab ↦ ?_⟩
  have hxy : a * x + b * y ≤ α / β := by
    have hax : a * x ≤ a * (α / β) := mul_le_mul_of_nonneg_left (hx.2.trans hu) ha
    have hby : b * y ≤ b * (α / β) := mul_le_mul_of_nonneg_left (hy.2.trans hu) hb
    linarith [show a * (α / β) + b * (α / β) = (a + b) * (α / β) by ring,
      show (a + b) * (α / β) = α / β by rw [hab, one_mul]]
  dsimp only; simp_rw [smul_eq_mul]
  rw [Real.norm_eq_abs, sq_abs, quadUtility_of_le (hx.2.trans hu),
    quadUtility_of_le (hy.2.trans hu), quadUtility_of_le hxy]
  have hb' : b = 1 - a := by linarith
  subst hb'
  nlinarith [sq_nonneg (x - y), sq_nonneg (a * (x - y))]

theorem monotoneOn_quadUtility {α β l u : ℝ} (hβ : 0 < β) (hu : u ≤ α / β) :
    MonotoneOn (quadUtility α β) (Icc l u) := by
  intro x hx y hy hxy
  rw [quadUtility_of_le (hx.2.trans hu), quadUtility_of_le (hy.2.trans hu)]
  have hx' : x * β ≤ α := (le_div_iff₀ hβ).mp (hx.2.trans hu)
  have hy' : y * β ≤ α := (le_div_iff₀ hβ).mp (hy.2.trans hu)
  have hmid : 0 ≤ α - β / 2 * (x + y) := by linarith
  have hfac : (α * y - β / 2 * y ^ 2) - (α * x - β / 2 * x ^ 2) =
      (y - x) * (α - β / 2 * (x + y)) := by ring
  linarith [mul_nonneg (sub_nonneg.mpr hxy) hmid]

theorem monotoneOn_Ici_quadUtility {α β : ℝ} (hβ : 0 < β) :
    MonotoneOn (quadUtility α β) (Ici 0) := by
  intro x _ y _ hxy
  by_cases hy : y ≤ α / β
  · exact monotoneOn_quadUtility (l := x) (u := α / β) hβ le_rfl
      ⟨le_rfl, hxy.trans hy⟩ ⟨hxy, hy⟩ hxy
  · have hygt : α / β < y := lt_of_not_ge hy
    have hvaly : quadUtility α β y = α ^ 2 / (2 * β) := by
      unfold quadUtility; exact ite_eq_right_iff.mpr fun h ↦ absurd h (not_le.mpr hygt)
    rw [hvaly]
    by_cases hx : x ≤ α / β
    · have hsub := quadUtility_sub_apex hβ.ne' (α := α) (x := x)
      rw [ite_eq_left_iff.mpr fun hn ↦ absurd hx hn] at hsub
      have : 0 ≤ β / 2 * (x - α / β) ^ 2 := by positivity
      linarith
    · have hvalx : quadUtility α β x = α ^ 2 / (2 * β) := by
        unfold quadUtility; exact ite_eq_right_iff.mpr fun h ↦ absurd h hx
      rw [hvalx]

/-- Closed-form clamped inverse marginal utility of `quadMargUtil α β` on `[l, u]`. -/
theorem clampedInv_quadMargUtil {α β l u : ℝ} (hβ : 0 < β) (hlu : l ≤ u) (hu : u ≤ α / β)
    (μ : ℝ) :
    clampedInv (quadMargUtil α β) l u μ = max l (min u ((α - μ) / β)) := by
  set dStar := max l (min u ((α - μ) / β))
  have hdStar_mem : dStar ∈ Icc l u := ⟨le_max_left _ _, max_le hlu (min_le_left _ _)⟩
  refine (eq_clampedInv_of_isMaxOn hlu hβ (strongConcaveOn_quadUtility hu)
    (fun d hd ↦ hasDerivAt_quadUtility hβ (hd.2.trans hu)) (continuousOn_quadMargUtil hu)
    hdStar_mem ?_).symm
  intro d hd
  change quadUtility α β d - μ * d ≤ quadUtility α β dStar - μ * dStar
  rw [quadUtility_of_le (hd.2.trans hu), quadUtility_of_le (hdStar_mem.2.trans hu)]
  have hid : (α * d - β / 2 * d ^ 2 - μ * d) - (α * dStar - β / 2 * dStar ^ 2 - μ * dStar) =
      -(β / 2) * (d - dStar) ^ 2 + (α - μ - β * dStar) * (d - dStar) := by ring
  have hsq : 0 ≤ β / 2 * (d - dStar) ^ 2 := by positivity
  have hlin : (α - μ - β * dStar) * (d - dStar) ≤ 0 := by
    by_cases h1 : (α - μ) / β ≤ l
    · have heq : dStar = l := max_eq_left ((min_le_right _ _).trans h1)
      have hα : α - μ ≤ l * β := (div_le_iff₀ hβ).mp h1
      rw [heq]; exact mul_nonpos_of_nonpos_of_nonneg (by linarith) (sub_nonneg.mpr hd.1)
    · have h1gt : l < (α - μ) / β := lt_of_not_ge h1
      by_cases h2 : u ≤ (α - μ) / β
      · have heq : dStar = u := by dsimp only [dStar]; rw [min_eq_left h2, max_eq_right hlu]
        have hα : u * β ≤ α - μ := (le_div_iff₀ hβ).mp h2
        rw [heq]; exact mul_nonpos_of_nonneg_of_nonpos (by linarith) (sub_nonpos.mpr hd.2)
      · have h2lt : (α - μ) / β < u := lt_of_not_ge h2
        have heq : dStar = (α - μ) / β := by
          dsimp only [dStar]; rw [min_eq_right h2lt.le, max_eq_right h1gt.le]
        have hα : α - μ - β * dStar = 0 := by rw [heq]; field_simp [hβ.ne']; ring
        rw [hα, zero_mul]
  linarith

end QuadraticUtility

section ConcreteCommunities

/-- Helper constructor for a 2-member, 2-device quadratic energy community (`β = 1`, `d̲ = 0`). -/
private def mkQuadCommunity (πPlus πMinus u α : ℝ) (zLo zHi : Fin 2 → ℝ) (aggZLo aggZHi : ℝ)
    (hsell0 : 0 ≤ πMinus) (hsell_le : πMinus ≤ πPlus) (hu0 : 0 ≤ u) (huα : u ≤ α)
    (hzLo : ∀ i, zLo i ≤ 0) (hzHi : ∀ i, 0 ≤ zHi i) (haggLo : aggZLo ≤ 0) (haggHi : 0 ≤ aggZHi)
    (hsumHi : ∑ i, zHi i ≤ aggZHi) (hsumLo : aggZLo ≤ ∑ i, zLo i) :
    EnergyCommunity (Fin 2) (Fin 2) where
  buyRate := πPlus
  sellRate := πMinus
  sell_nonneg := hsell0
  sell_le_buy := hsell_le
  dLo := fun _ _ ↦ 0
  dHi := fun _ _ ↦ u
  dLo_nonneg := fun _ _ ↦ le_rfl
  dLo_le_dHi := fun _ _ ↦ hu0
  zLo := zLo
  zHi := zHi
  zLo_nonpos := hzLo
  zHi_nonneg := hzHi
  aggZLo := aggZLo
  aggZHi := aggZHi
  aggZLo_nonpos := haggLo
  aggZHi_nonneg := haggHi
  sum_zHi_le := hsumHi
  aggZLo_le_sum := hsumLo
  utility := fun _ _ ↦ quadUtility α 1
  margUtil := fun _ _ ↦ quadMargUtil α 1
  modulus := fun _ _ ↦ 1
  modulus_pos := fun _ _ ↦ zero_lt_one
  hasDerivAt_utility := fun _ _ _ hd ↦
    hasDerivAt_quadUtility zero_lt_one (hd.2.trans (by simpa using huα))
  continuousOn_margUtil := fun _ _ ↦ continuousOn_quadMargUtil (by simpa using huα)
  strongConcaveOn_utility := fun _ _ ↦ strongConcaveOn_quadUtility (by simpa using huα)
  monotoneOn_utility := fun _ _ ↦ monotoneOn_Ici_quadUtility zero_lt_one

private lemma mkQuadCommunity_memberDemand {πPlus πMinus u α : ℝ} {zLo zHi : Fin 2 → ℝ}
    {aggZLo aggZHi : ℝ} (hsell0 : 0 ≤ πMinus) (hsell_le : πMinus ≤ πPlus) (hu0 : 0 ≤ u)
    (huα : u ≤ α) (hzLo : ∀ i, zLo i ≤ 0) (hzHi : ∀ i, 0 ≤ zHi i) (haggLo : aggZLo ≤ 0)
    (haggHi : 0 ≤ aggZHi) (hsumHi : ∑ i, zHi i ≤ aggZHi) (hsumLo : aggZLo ≤ ∑ i, zLo i)
    (i : Fin 2) (μ : ℝ) (k : Fin 2) :
    (mkQuadCommunity πPlus πMinus u α zLo zHi aggZLo aggZHi hsell0 hsell_le hu0 huα hzLo hzHi
      haggLo haggHi hsumHi hsumLo).memberDemand i μ k = max 0 (min u (α - μ)) := by
  rw [memberDemand_apply]; dsimp only [mkQuadCommunity]
  rw [clampedInv_quadMargUtil zero_lt_one hu0 (by simpa using huα), div_one]

private lemma mkQuadCommunity_aggDemand {πPlus πMinus u α : ℝ} {zLo zHi : Fin 2 → ℝ}
    {aggZLo aggZHi : ℝ} (hsell0 : 0 ≤ πMinus) (hsell_le : πMinus ≤ πPlus) (hu0 : 0 ≤ u)
    (huα : u ≤ α) (hzLo : ∀ i, zLo i ≤ 0) (hzHi : ∀ i, 0 ≤ zHi i) (haggLo : aggZLo ≤ 0)
    (haggHi : 0 ≤ aggZHi) (hsumHi : ∑ i, zHi i ≤ aggZHi) (hsumLo : aggZLo ≤ ∑ i, zLo i)
    (μ : ℝ) :
    (mkQuadCommunity πPlus πMinus u α zLo zHi aggZLo aggZHi hsell0 hsell_le hu0 huα hzLo hzHi
      haggLo haggHi hsumHi hsumLo).aggDemand μ = 4 * max 0 (min u (α - μ)) := by
  rw [aggDemand_def, Fin.sum_univ_two, totalCons_def, totalCons_def,
    Fin.sum_univ_two, Fin.sum_univ_two]
  simp_rw [mkQuadCommunity_memberDemand]; ring

/-- Non-degenerate 2-member, 2-device quadratic energy community (`α = 6, β = 1`, `d ∈ [0, 5]`,
`π⁻ = 2 < π⁺ = 4`, `z_i ∈ [-4, 4]`, `z_𝒩 ∈ [-9, 9]`). -/
def sampleQuadraticCommunity : EnergyCommunity (Fin 2) (Fin 2) :=
  mkQuadCommunity 4 2 5 6 (fun _ ↦ -4) (fun _ ↦ 4) (-9) 9
    (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (fun _ ↦ by norm_num) (fun _ ↦ by norm_num) (by norm_num) (by norm_num)
    (by rw [Fin.sum_univ_two]; norm_num) (by rw [Fin.sum_univ_two]; norm_num)

@[simp]
theorem sampleQuadraticCommunity_buyRate : sampleQuadraticCommunity.buyRate = 4 := by
  unfold sampleQuadraticCommunity mkQuadCommunity; rfl
@[simp]
theorem sampleQuadraticCommunity_sellRate : sampleQuadraticCommunity.sellRate = 2 := by
  unfold sampleQuadraticCommunity mkQuadCommunity; rfl
@[simp]
theorem sampleQuadraticCommunity_aggZHi : sampleQuadraticCommunity.aggZHi = 9 := by
  unfold sampleQuadraticCommunity mkQuadCommunity; rfl
@[simp]
theorem sampleQuadraticCommunity_aggZLo : sampleQuadraticCommunity.aggZLo = -9 := by
  unfold sampleQuadraticCommunity mkQuadCommunity; rfl
@[simp]
theorem sampleQuadraticCommunity_dLo (i k : Fin 2) : sampleQuadraticCommunity.dLo i k = 0 := by
  unfold sampleQuadraticCommunity mkQuadCommunity; rfl
@[simp]
theorem sampleQuadraticCommunity_dHi (i k : Fin 2) : sampleQuadraticCommunity.dHi i k = 5 := by
  unfold sampleQuadraticCommunity mkQuadCommunity; rfl
@[simp]
theorem sampleQuadraticCommunity_zLo (i : Fin 2) : sampleQuadraticCommunity.zLo i = -4 := by
  unfold sampleQuadraticCommunity mkQuadCommunity; rfl
@[simp]
theorem sampleQuadraticCommunity_zHi (i : Fin 2) : sampleQuadraticCommunity.zHi i = 4 := by
  unfold sampleQuadraticCommunity mkQuadCommunity; rfl

theorem sampleQuadraticCommunity_memberDemand (i : Fin 2) (μ : ℝ) (k : Fin 2) :
    sampleQuadraticCommunity.memberDemand i μ k = max 0 (min 5 (6 - μ)) := by
  unfold sampleQuadraticCommunity; exact mkQuadCommunity_memberDemand ..

theorem sampleQuadraticCommunity_totalCons_memberDemand (i : Fin 2) (μ : ℝ) :
    totalCons (sampleQuadraticCommunity.memberDemand i μ) = 2 * max 0 (min 5 (6 - μ)) := by
  rw [totalCons_def, Fin.sum_univ_two, sampleQuadraticCommunity_memberDemand,
    sampleQuadraticCommunity_memberDemand]
  ring

theorem sampleQuadraticCommunity_aggDemand (μ : ℝ) :
    sampleQuadraticCommunity.aggDemand μ = 4 * max 0 (min 5 (6 - μ)) := by
  unfold sampleQuadraticCommunity; exact mkQuadCommunity_aggDemand ..

theorem sampleQuadraticCommunity_thresholds :
    (∀ i, sampleQuadraticCommunity.delta1 i = 0) ∧
    (∀ i, sampleQuadraticCommunity.delta2 i = 4) ∧
    (∀ i, sampleQuadraticCommunity.delta3 i = 8) ∧
    (∀ i, sampleQuadraticCommunity.delta4 i = 12) ∧
    sampleQuadraticCommunity.sigma1 = -1 ∧
    sampleQuadraticCommunity.sigma2 = 8 ∧
    sampleQuadraticCommunity.sigma3 = 16 ∧
    sampleQuadraticCommunity.sigma4 = 25 := by
  have hd2 : ∀ i, sampleQuadraticCommunity.delta2 i = 4 := fun i ↦ by
    rw [delta2_def, sampleQuadraticCommunity_totalCons_memberDemand,
      sampleQuadraticCommunity_buyRate]; norm_num
  have hd1 : ∀ i, sampleQuadraticCommunity.delta1 i = 0 := fun i ↦ by
    rw [delta1_def, hd2]; unfold sampleQuadraticCommunity mkQuadCommunity; norm_num
  have hd3 : ∀ i, sampleQuadraticCommunity.delta3 i = 8 := fun i ↦ by
    rw [delta3_def, sampleQuadraticCommunity_totalCons_memberDemand,
      sampleQuadraticCommunity_sellRate]; norm_num
  have hd4 : ∀ i, sampleQuadraticCommunity.delta4 i = 12 := fun i ↦ by
    rw [delta4_def, hd3]; unfold sampleQuadraticCommunity mkQuadCommunity; norm_num
  have hs2 : sampleQuadraticCommunity.sigma2 = 8 := by
    rw [sigma2_def, sampleQuadraticCommunity_aggDemand, sampleQuadraticCommunity_buyRate]; norm_num
  have hs1 : sampleQuadraticCommunity.sigma1 = -1 := by
    rw [sigma1_def, hs2, sampleQuadraticCommunity_aggZHi]; norm_num
  have hs3 : sampleQuadraticCommunity.sigma3 = 16 := by
    rw [sigma3_def, sampleQuadraticCommunity_aggDemand, sampleQuadraticCommunity_sellRate]; norm_num
  have hs4 : sampleQuadraticCommunity.sigma4 = 25 := by
    rw [sigma4_def, hs3, sampleQuadraticCommunity_aggZLo]; norm_num
  exact ⟨hd1, hd2, hd3, hd4, hs1, hs2, hs3, hs4⟩

/-- Non-vacuity and strict positive VoC (`0 < memberVoC 0 r`) in all five community operating
regimes (Regime 1 on a high-demand community with `0 < σ_1`, and Regimes 2–5 on
`sampleQuadraticCommunity`). -/
theorem sampleQuadraticCommunity_nonvacuity_all_regimes :
    (∃ (P1 : EnergyCommunity (Fin 2) (Fin 2)) (r : Fin 2 → ℝ),
      P1.CommunityRealizable r ∧ rTotal r < P1.sigma1 ∧ 0 < P1.memberVoC 0 r) ∧
    (∃ r, sampleQuadraticCommunity.CommunityRealizable r ∧
      sampleQuadraticCommunity.sigma1 < rTotal r ∧
      rTotal r < sampleQuadraticCommunity.sigma2 ∧
      0 < sampleQuadraticCommunity.memberVoC 0 r) ∧
    (∃ r, sampleQuadraticCommunity.CommunityRealizable r ∧
      sampleQuadraticCommunity.sigma2 ≤ rTotal r ∧
      rTotal r ≤ sampleQuadraticCommunity.sigma3 ∧
      0 < sampleQuadraticCommunity.memberVoC 0 r) ∧
    (∃ r, sampleQuadraticCommunity.CommunityRealizable r ∧
      sampleQuadraticCommunity.sigma3 < rTotal r ∧
      rTotal r < sampleQuadraticCommunity.sigma4 ∧
      0 < sampleQuadraticCommunity.memberVoC 0 r) ∧
    (∃ r, sampleQuadraticCommunity.CommunityRealizable r ∧
      sampleQuadraticCommunity.sigma4 < rTotal r ∧
      0 < sampleQuadraticCommunity.memberVoC 0 r) := by
  obtain ⟨hd1, hd2, hd3, hd4, hs1, hs2, hs3, hs4⟩ := sampleQuadraticCommunity_thresholds
  have hpi : sampleQuadraticCommunity.sellRate < sampleQuadraticCommunity.buyRate := by
    rw [sampleQuadraticCommunity_sellRate, sampleQuadraticCommunity_buyRate]; norm_num
  have hZHi : ∑ j, sampleQuadraticCommunity.zHi j < sampleQuadraticCommunity.aggZHi := by
    unfold sampleQuadraticCommunity mkQuadCommunity; rw [Fin.sum_univ_two]; norm_num
  have hZLo : sampleQuadraticCommunity.aggZLo < ∑ j, sampleQuadraticCommunity.zLo j := by
    unfold sampleQuadraticCommunity mkQuadCommunity; rw [Fin.sum_univ_two]; norm_num
  have hreal : ∀ r : Fin 2 → ℝ, (∀ i, 0 ≤ r i ∧ r i ≤ 14) →
      sampleQuadraticCommunity.CommunityRealizable r := by
    intro r hr
    rw [sampleQuadraticCommunity.communityRealizable_iff]; intro i
    rw [sampleQuadraticCommunity.memberRealizable_iff, memberDLo_def, memberDHi_def]
    unfold sampleQuadraticCommunity mkQuadCommunity
    obtain ⟨h0, hhi⟩ := hr i
    rw [Fin.sum_univ_two, Fin.sum_univ_two]; dsimp only; norm_num
    exact ⟨h0, by linarith, by linarith⟩
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · let P1 := mkQuadCommunity 4 2 10 12 (fun _ ↦ -4) (fun _ ↦ 1) (-9) 4
      (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (fun _ ↦ by norm_num) (fun _ ↦ by norm_num) (by norm_num) (by norm_num)
      (by rw [Fin.sum_univ_two]; norm_num) (by rw [Fin.sum_univ_two]; norm_num)
    have hs2_1 : P1.sigma2 = 32 := by
      rw [sigma2_def, mkQuadCommunity_aggDemand]; dsimp only [P1, mkQuadCommunity]; norm_num
    have hs1_1 : P1.sigma1 = 28 := by
      rw [sigma1_def, hs2_1]; dsimp only [P1, mkQuadCommunity]; norm_num
    have hreal1 : P1.CommunityRealizable (fun _ ↦ (1 : ℝ)) := by
      rw [P1.communityRealizable_iff]; intro i
      rw [P1.memberRealizable_iff, memberDLo_def, memberDHi_def, Fin.sum_univ_two, Fin.sum_univ_two]
      dsimp only [P1, mkQuadCommunity]; norm_num
    have hZHi1 : ∑ j, P1.zHi j < P1.aggZHi := by
      dsimp only [P1, mkQuadCommunity]; rw [Fin.sum_univ_two]; norm_num
    exact ⟨P1, fun _ ↦ 1, hreal1, by rw [hs1_1, rTotal_def, Fin.sum_univ_two]; norm_num,
      P1.memberVoC_pos_of_lt_sigma1 hZHi1 hreal1
        (by rw [hs1_1, rTotal_def, Fin.sum_univ_two]; norm_num)⟩
  · let r2 : Fin 2 → ℝ := fun i ↦ if i = 0 then 5 else 0
    have hreal2 : sampleQuadraticCommunity.CommunityRealizable r2 :=
      hreal r2 fun i ↦ by fin_cases i <;> dsimp only [r2] <;> norm_num
    have hr2 : rTotal r2 = 5 := by rw [rTotal_def, Fin.sum_univ_two]; dsimp only [r2]; norm_num
    refine ⟨r2, hreal2, by rw [hs1, hr2]; norm_num, by rw [hs2, hr2]; norm_num, ?_⟩
    rw [sampleQuadraticCommunity.memberVoC_pos_iff hpi hZHi hZLo hreal2]
    have hp : sampleQuadraticCommunity.optPrice (rTotal r2) = 4 := by
      rw [hr2, sampleQuadraticCommunity.optPrice_of_mem_Ioo_12
        (by rw [hs1]; norm_num) (by rw [hs2]; norm_num), sampleQuadraticCommunity_buyRate]
    rintro (⟨_, hmem⟩ | ⟨hp', _⟩ | ⟨hp', _⟩)
    · rw [hd2] at hmem; dsimp only [r2] at hmem; norm_num at hmem
    · rw [hp, sampleQuadraticCommunity_sellRate] at hp'; norm_num at hp'
    · rw [hp, sampleQuadraticCommunity_buyRate] at hp'; norm_num at hp'
  · let r3 : Fin 2 → ℝ := fun i ↦ if i = 0 then 5 else 7
    have hreal3 : sampleQuadraticCommunity.CommunityRealizable r3 :=
      hreal r3 fun i ↦ by fin_cases i <;> dsimp only [r3] <;> norm_num
    have hr3 : rTotal r3 = 12 := by rw [rTotal_def, Fin.sum_univ_two]; dsimp only [r3]; norm_num
    refine ⟨r3, hreal3, by rw [hs2, hr3]; norm_num, by rw [hs3, hr3]; norm_num, ?_⟩
    have hchi : sampleQuadraticCommunity.chiZero 12 = 3 := by
      have hsol := sampleQuadraticCommunity.aggDemand_chiZero_eq (rN := 12)
        ⟨by rw [hs2]; norm_num, by rw [hs3]; norm_num⟩
      have hmem := sampleQuadraticCommunity.chiZero_mem_Icc 12
      have hlo : 2 ≤ sampleQuadraticCommunity.chiZero 12 := by
        have := hmem.1; rwa [sampleQuadraticCommunity_sellRate] at this
      have hhi : sampleQuadraticCommunity.chiZero 12 ≤ 4 := by
        have := hmem.2; rwa [sampleQuadraticCommunity_buyRate] at this
      rw [sampleQuadraticCommunity_aggDemand, min_eq_right (by linarith),
        max_eq_right (by linarith)] at hsol
      linarith
    have hp : sampleQuadraticCommunity.optPrice (rTotal r3) = 3 := by
      rw [hr3, sampleQuadraticCommunity.optPrice_of_mem_Icc_23
        (by rw [hs1]; norm_num) (by rw [hs2]; norm_num) (by rw [hs3]; norm_num), hchi]
    rw [sampleQuadraticCommunity.memberVoC_pos_iff hpi hZHi hZLo hreal3]
    rintro (⟨hp', _⟩ | ⟨hp', _⟩ | ⟨_, hcons⟩)
    · rw [hp, sampleQuadraticCommunity_buyRate] at hp'; norm_num at hp'
    · rw [hp, sampleQuadraticCommunity_sellRate] at hp'; norm_num at hp'
    · rw [optMemberCons_def, hp, sampleQuadraticCommunity_totalCons_memberDemand] at hcons
      dsimp only [r3] at hcons; norm_num at hcons
  · let r4 : Fin 2 → ℝ := fun i ↦ if i = 0 then 6 else 14
    have hreal4 : sampleQuadraticCommunity.CommunityRealizable r4 :=
      hreal r4 fun i ↦ by fin_cases i <;> dsimp only [r4] <;> norm_num
    have hr4 : rTotal r4 = 20 := by rw [rTotal_def, Fin.sum_univ_two]; dsimp only [r4]; norm_num
    refine ⟨r4, hreal4, by rw [hs3, hr4]; norm_num, by rw [hs4, hr4]; norm_num, ?_⟩
    have hp : sampleQuadraticCommunity.optPrice (rTotal r4) = 2 := by
      rw [hr4, sampleQuadraticCommunity.optPrice_of_mem_Ioo_34 (rN := 20)
        (by rw [hs3]; norm_num) (by rw [hs4]; norm_num), sampleQuadraticCommunity_sellRate]
    rw [sampleQuadraticCommunity.memberVoC_pos_iff hpi hZHi hZLo hreal4]
    rintro (⟨hp', _⟩ | ⟨_, hmem⟩ | ⟨hp', _⟩)
    · rw [hp, sampleQuadraticCommunity_buyRate] at hp'; norm_num at hp'
    · rw [hd3] at hmem; dsimp only [r4] at hmem; norm_num at hmem
    · rw [hp, sampleQuadraticCommunity_sellRate] at hp'; norm_num at hp'
  · refine ⟨fun _ ↦ 13, hreal _ (fun _ ↦ by norm_num),
      by rw [hs4, rTotal_def, Fin.sum_univ_two]; norm_num, ?_⟩
    exact sampleQuadraticCommunity.memberVoC_pos_of_gt_sigma4 hZLo (hreal _ (fun _ ↦ by norm_num))
      (by rw [hs4, rTotal_def, Fin.sum_univ_two]; norm_num)

end ConcreteCommunities

section ErrataCounterexamples

/-- At the `CommunityRealizable` aggregate generation `r_𝒩 = 12` on `sampleQuadraticCommunity`, the
three unconstrained clearing equations `aggDemand χ⁺ = r_𝒩 + z̄_𝒩`, `aggDemand χ^z = r_𝒩`, and
`aggDemand χ⁻ = r_𝒩 + z̲_𝒩` cannot hold simultaneously with `χ⁺ ≥ π⁺ ≥ χ^z ≥ π⁻ ≥ χ⁻ ≥ 0`. -/
theorem erratum1_priceOrder_counterexample :
    (∃ r : Fin 2 → ℝ, sampleQuadraticCommunity.CommunityRealizable r ∧ rTotal r = 12) ∧
    ¬ ∃ cPlus cZero cMinus : ℝ,
      sampleQuadraticCommunity.aggDemand cPlus = 12 + sampleQuadraticCommunity.aggZHi ∧
      sampleQuadraticCommunity.aggDemand cZero = 12 ∧
      sampleQuadraticCommunity.aggDemand cMinus = 12 + sampleQuadraticCommunity.aggZLo ∧
      cPlus ≥ sampleQuadraticCommunity.buyRate ∧
      sampleQuadraticCommunity.buyRate ≥ cZero ∧
      cZero ≥ sampleQuadraticCommunity.sellRate ∧
      sampleQuadraticCommunity.sellRate ≥ cMinus ∧
      cMinus ≥ 0 := by
  refine ⟨⟨fun _ ↦ 6, ?_, by rw [rTotal_def, Fin.sum_univ_two]; norm_num⟩, ?_⟩
  · rw [sampleQuadraticCommunity.communityRealizable_iff]; intro i
    rw [sampleQuadraticCommunity.memberRealizable_iff, memberDLo_def, memberDHi_def,
      Fin.sum_univ_two, Fin.sum_univ_two]
    simp; norm_num
  · rintro ⟨cPlus, cZero, _cMinus, h1, h2, _h3, hc1, hc2, _hc3, _hc4, _hc5⟩
    have hanti := sampleQuadraticCommunity.aggDemand_antitone (hc2.trans hc1)
    have hz : (0 : ℝ) < sampleQuadraticCommunity.aggZHi := by
      rw [sampleQuadraticCommunity_aggZHi]; norm_num
    linarith

/-- Boundary counterexamples for the zero-value complementarity conditions under `π⁻ < π⁺`,
`∑ z̄_j < z̄_𝒩`, `z̲_𝒩 < ∑ z̲_j`, and `CommunityRealizable r`:
(1) at `r_𝒩 ∈ [σ_1, σ_2]` with `r_0 ≤ Δ_2^0` and `r_0 < Δ_1^0`, `0 < memberVoC 0 r` (showing the
lower bound `Δ_1^i ≤ r_i` is required);
(2) at `r_𝒩 ∈ [σ_3, σ_4]` with `Δ_3^0 ≤ r_0` and `Δ_4^0 < r_0`, `0 < memberVoC 0 r` (showing the
upper bound `r_i ≤ Δ_4^i` is required); and
(3) on a saturated-demand plateau `σ_2 = σ_3`, `r_𝒩 ∈ [σ_1, σ_2]` and `r_1 ∈ [Δ_1^1, Δ_2^1]` can
still yield `0 < memberVoC 1 r` because `π*(r_𝒩) = π⁻ < π⁺`. -/
theorem erratum2_positiveVoC_boundary_counterexamples :
    (∃ (P1 : EnergyCommunity (Fin 2) (Fin 2)) (r : Fin 2 → ℝ),
      P1.sellRate < P1.buyRate ∧ ∑ j, P1.zHi j < P1.aggZHi ∧ P1.aggZLo < ∑ j, P1.zLo j ∧
      P1.CommunityRealizable r ∧ rTotal r ∈ Icc P1.sigma1 P1.sigma2 ∧
      r 0 ≤ P1.delta2 0 ∧ 0 < P1.memberVoC 0 r) ∧
    (sampleQuadraticCommunity.sellRate < sampleQuadraticCommunity.buyRate ∧
      ∑ j, sampleQuadraticCommunity.zHi j < sampleQuadraticCommunity.aggZHi ∧
      sampleQuadraticCommunity.aggZLo < ∑ j, sampleQuadraticCommunity.zLo j ∧
      ∃ r : Fin 2 → ℝ, sampleQuadraticCommunity.CommunityRealizable r ∧
        rTotal r ∈ Icc sampleQuadraticCommunity.sigma3 sampleQuadraticCommunity.sigma4 ∧
        sampleQuadraticCommunity.delta3 0 ≤ r 0 ∧ 0 < sampleQuadraticCommunity.memberVoC 0 r) ∧
    (∃ (Psat : EnergyCommunity (Fin 2) (Fin 2)) (r : Fin 2 → ℝ),
      Psat.sellRate < Psat.buyRate ∧ ∑ j, Psat.zHi j < Psat.aggZHi ∧
      Psat.aggZLo < ∑ j, Psat.zLo j ∧ Psat.CommunityRealizable r ∧
      Psat.sigma2 = Psat.sigma3 ∧ rTotal r ∈ Icc Psat.sigma1 Psat.sigma2 ∧
      r 1 ∈ Icc (Psat.delta1 1) (Psat.delta2 1) ∧ 0 < Psat.memberVoC 1 r) := by
  refine ⟨?_, ?_, ?_⟩
  · let P1 := mkQuadCommunity 4 2 10 12 (fun _ ↦ -14) (fun _ ↦ 1) (-30) 4
      (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (fun _ ↦ by norm_num) (fun _ ↦ by norm_num) (by norm_num) (by norm_num)
      (by rw [Fin.sum_univ_two]; norm_num) (by rw [Fin.sum_univ_two]; norm_num)
    have hs2 : P1.sigma2 = 32 := by
      rw [sigma2_def, mkQuadCommunity_aggDemand]; dsimp only [P1, mkQuadCommunity]; norm_num
    have hs1 : P1.sigma1 = 28 := by
      rw [sigma1_def, hs2]; dsimp only [P1, mkQuadCommunity]; norm_num
    have hd2 : P1.delta2 0 = 16 := by
      rw [delta2_def, totalCons_def, Fin.sum_univ_two, mkQuadCommunity_memberDemand,
        mkQuadCommunity_memberDemand]; dsimp only [P1, mkQuadCommunity]; norm_num
    have hd1_1 : P1.delta1 0 = 15 := by
      rw [delta1_def, hd2]; dsimp only [P1, mkQuadCommunity]; norm_num
    let r : Fin 2 → ℝ := fun _ ↦ 14
    have hr : rTotal r = 28 := by rw [rTotal_def, Fin.sum_univ_two]; norm_num
    have hreal : P1.CommunityRealizable r := by
      rw [P1.communityRealizable_iff]; intro i
      rw [P1.memberRealizable_iff, memberDLo_def, memberDHi_def, Fin.sum_univ_two, Fin.sum_univ_two]
      dsimp only [P1, mkQuadCommunity, r]; norm_num
    have hpi : P1.sellRate < P1.buyRate := by dsimp only [P1, mkQuadCommunity]; norm_num
    have hZHi : ∑ j, P1.zHi j < P1.aggZHi := by
      dsimp only [P1, mkQuadCommunity]; rw [Fin.sum_univ_two]; norm_num
    have hZLo : P1.aggZLo < ∑ j, P1.zLo j := by
      dsimp only [P1, mkQuadCommunity]; rw [Fin.sum_univ_two]; norm_num
    have hp : P1.optPrice (rTotal r) = 4 := by
      rw [P1.optPrice_of_le_sigma1 (by rw [hr, hs1]), show rTotal r = P1.sigma1 by rw [hr, hs1],
        P1.chiPlus_sigma1]; rfl
    refine ⟨P1, r, hpi, hZHi, hZLo, hreal, ⟨by rw [hr, hs1], by rw [hr, hs2]; norm_num⟩,
      by rw [hd2]; dsimp only [r]; norm_num, ?_⟩
    rw [P1.memberVoC_pos_iff hpi hZHi hZLo hreal]
    rintro (⟨_, hmem⟩ | ⟨hp', _⟩ | ⟨hp', _⟩)
    · rw [hd1_1] at hmem; dsimp only [r] at hmem; norm_num at hmem
    · rw [hp] at hp'; dsimp only [P1, mkQuadCommunity] at hp'; norm_num at hp'
    · rw [hp] at hp'; dsimp only [P1, mkQuadCommunity] at hp'; norm_num at hp'
  · obtain ⟨_hd1, _hd2, hd3, hd4, _hs1, _hs2, hs3, hs4⟩ := sampleQuadraticCommunity_thresholds
    have hpi : sampleQuadraticCommunity.sellRate < sampleQuadraticCommunity.buyRate := by
      simp; norm_num
    have hZHi : ∑ j, sampleQuadraticCommunity.zHi j < sampleQuadraticCommunity.aggZHi := by
      rw [Fin.sum_univ_two]; simp; norm_num
    have hZLo : sampleQuadraticCommunity.aggZLo < ∑ j, sampleQuadraticCommunity.zLo j := by
      rw [Fin.sum_univ_two]; simp; norm_num
    let r : Fin 2 → ℝ := fun i ↦ if i = 0 then 13 else 7
    have hr : rTotal r = 20 := by rw [rTotal_def, Fin.sum_univ_two]; dsimp only [r]; norm_num
    have hreal : sampleQuadraticCommunity.CommunityRealizable r := by
      rw [sampleQuadraticCommunity.communityRealizable_iff]; intro i; fin_cases i <;>
      · rw [sampleQuadraticCommunity.memberRealizable_iff, memberDLo_def, memberDHi_def,
          Fin.sum_univ_two, Fin.sum_univ_two]
        dsimp only [r]; simp; norm_num
    have hp : sampleQuadraticCommunity.optPrice (rTotal r) = 2 := by
      rw [hr, sampleQuadraticCommunity.optPrice_of_mem_Ioo_34 (rN := 20)
        (by rw [hs3]; norm_num) (by rw [hs4]; norm_num), sampleQuadraticCommunity_sellRate]
    refine ⟨hpi, hZHi, hZLo, r, hreal, ⟨by rw [hr, hs3]; norm_num, by rw [hr, hs4]; norm_num⟩,
      by rw [hd3]; dsimp only [r]; norm_num, ?_⟩
    rw [sampleQuadraticCommunity.memberVoC_pos_iff hpi hZHi hZLo hreal]
    rintro (⟨hp', _⟩ | ⟨_, hmem⟩ | ⟨hp', _⟩)
    · rw [hp, sampleQuadraticCommunity_buyRate] at hp'; norm_num at hp'
    · rw [hd4] at hmem; dsimp only [r] at hmem; norm_num at hmem
    · rw [hp, sampleQuadraticCommunity_sellRate] at hp'; norm_num at hp'
  · let Psat := mkQuadCommunity 4 2 5 10 (fun _ ↦ -4) (fun _ ↦ 4) (-9) 9
      (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (fun _ ↦ by norm_num) (fun _ ↦ by norm_num) (by norm_num) (by norm_num)
      (by rw [Fin.sum_univ_two]; norm_num) (by rw [Fin.sum_univ_two]; norm_num)
    have hs2 : Psat.sigma2 = 20 := by
      rw [sigma2_def, mkQuadCommunity_aggDemand]; dsimp only [Psat, mkQuadCommunity]; norm_num
    have hs3 : Psat.sigma3 = 20 := by
      rw [sigma3_def, mkQuadCommunity_aggDemand]; dsimp only [Psat, mkQuadCommunity]; norm_num
    have hs1 : Psat.sigma1 = 11 := by
      rw [sigma1_def, hs2]; dsimp only [Psat, mkQuadCommunity]; norm_num
    have hd2 : Psat.delta2 1 = 10 := by
      rw [delta2_def, totalCons_def, Fin.sum_univ_two, mkQuadCommunity_memberDemand,
        mkQuadCommunity_memberDemand]; dsimp only [Psat, mkQuadCommunity]; norm_num
    have hd1 : Psat.delta1 1 = 6 := by
      rw [delta1_def, hd2]; dsimp only [Psat, mkQuadCommunity]; norm_num
    have hd3 : Psat.delta3 1 = 10 := by
      rw [delta3_def, totalCons_def, Fin.sum_univ_two, mkQuadCommunity_memberDemand,
        mkQuadCommunity_memberDemand]; dsimp only [Psat, mkQuadCommunity]; norm_num
    let r : Fin 2 → ℝ := fun i ↦ if i = 0 then 13 else 7
    have hr : rTotal r = 20 := by rw [rTotal_def, Fin.sum_univ_two]; dsimp only [r]; norm_num
    have hreal : Psat.CommunityRealizable r := by
      rw [Psat.communityRealizable_iff]; intro i; fin_cases i <;>
      · rw [Psat.memberRealizable_iff, memberDLo_def, memberDHi_def,
          Fin.sum_univ_two, Fin.sum_univ_two]
        dsimp only [Psat, mkQuadCommunity, r]; norm_num
    have hpi : Psat.sellRate < Psat.buyRate := by dsimp only [Psat, mkQuadCommunity]; norm_num
    have hZHi : ∑ j, Psat.zHi j < Psat.aggZHi := by
      dsimp only [Psat, mkQuadCommunity]; rw [Fin.sum_univ_two]; norm_num
    have hZLo : Psat.aggZLo < ∑ j, Psat.zLo j := by
      dsimp only [Psat, mkQuadCommunity]; rw [Fin.sum_univ_two]; norm_num
    have hp : Psat.optPrice (rTotal r) = 2 := by
      rw [hr, Psat.optPrice_of_mem_Icc_23 (rN := 20) (by rw [hs1]; norm_num) hs2.le hs3.ge,
        ← hs3, Psat.chiZero_sigma3]; rfl
    refine ⟨Psat, r, hpi, hZHi, hZLo, hreal, by rw [hs2, hs3],
      ⟨by rw [hr, hs1]; norm_num, by rw [hr, hs2]⟩,
      ⟨by rw [hd1]; dsimp only [r]; norm_num, by rw [hd2]; dsimp only [r]; norm_num⟩, ?_⟩
    rw [Psat.memberVoC_pos_iff hpi hZHi hZLo hreal]
    rintro (⟨hp', _⟩ | ⟨_, hmem⟩ | ⟨hp', _⟩)
    · rw [hp] at hp'; dsimp only [Psat, mkQuadCommunity] at hp'; norm_num at hp'
    · rw [hd3] at hmem; dsimp only [r] at hmem; norm_num at hmem
    · rw [hp] at hp'; dsimp only [Psat, mkQuadCommunity] at hp'; norm_num at hp'

/-- Comparative-statics counterexamples:
(1) on `r_𝒩 ∈ (σ_3, σ_4)` with `r_0 ≤ Δ_4^0` (specifically `r_0 < Δ_3^0 < Δ_4^0`), increasing `π⁻`
strictly decreases `memberVoC 0 r`;
(2) relaxing the aggregate import operating envelope `z̄_𝒩` can strictly decrease individual
`memberVoC 0 r` when `z_0* < ā_0`; and
(3) relaxing the aggregate export operating envelope `z̲_𝒩` (`z̲_𝒩' ≤ z̲_𝒩`) can strictly decrease
individual `memberVoC 0 r` when `a̲_0 < z_0*`. -/
theorem erratum3_compStatics_counterexamples :
    (∃ (r : Fin 2 → ℝ) (h0 : (0 : ℝ) ≤ 3) (hle : (3 : ℝ) ≤ sampleQuadraticCommunity.buyRate),
      sampleQuadraticCommunity.CommunityRealizable r ∧
      sampleQuadraticCommunity.sigma3 < rTotal r ∧
      rTotal r < sampleQuadraticCommunity.sigma4 ∧
      r 0 ≤ sampleQuadraticCommunity.delta4 0 ∧
      (sampleQuadraticCommunity.withSellRate 3 h0 hle).memberVoC 0 r <
        sampleQuadraticCommunity.memberVoC 0 r) ∧
    (∃ (P2 : EnergyCommunity (Fin 2) (Fin 2)) (r : Fin 2 → ℝ)
      (hsum : ∑ j, P2.zHi j ≤ 23),
      P2.CommunityRealizable r ∧ P2.aggZHi ≤ 23 ∧
      (P2.withAggZHi 23 hsum).memberVoC 0 r < P2.memberVoC 0 r) ∧
    (∃ (P3 : EnergyCommunity (Fin 2) (Fin 2)) (r : Fin 2 → ℝ)
      (hsum : (-23 : ℝ) ≤ ∑ j, P3.zLo j),
      P3.CommunityRealizable r ∧ (-23 : ℝ) ≤ P3.aggZLo ∧
      (P3.withAggZLo (-23) hsum).memberVoC 0 r < P3.memberVoC 0 r) := by
  obtain ⟨hd1, _hd2, hd3, hd4, _hs1, _hs2, hs3, hs4⟩ := sampleQuadraticCommunity_thresholds
  refine ⟨?_, ?_, ?_⟩
  · let r : Fin 2 → ℝ := fun i ↦ if i = 0 then 5 else 14
    have h0 : (0 : ℝ) ≤ 3 := by norm_num
    have hle : (3 : ℝ) ≤ sampleQuadraticCommunity.buyRate := by
      rw [sampleQuadraticCommunity_buyRate]; norm_num
    have hr : rTotal r = 19 := by rw [rTotal_def, Fin.sum_univ_two]; dsimp only [r]; norm_num
    have hreal : sampleQuadraticCommunity.CommunityRealizable r := by
      rw [sampleQuadraticCommunity.communityRealizable_iff]; intro i; fin_cases i <;>
      · rw [sampleQuadraticCommunity.memberRealizable_iff, memberDLo_def, memberDHi_def,
          Fin.sum_univ_two, Fin.sum_univ_two]
        dsimp only [r]; unfold sampleQuadraticCommunity mkQuadCommunity; norm_num
    have hσ3' : (sampleQuadraticCommunity.withSellRate 3 h0 hle).sigma3 = 12 := by
      rw [sampleQuadraticCommunity.withSellRate_sigma3 3 h0 hle, sampleQuadraticCommunity_aggDemand]
      norm_num
    have hσ4' : (sampleQuadraticCommunity.withSellRate 3 h0 hle).sigma4 = 21 := by
      rw [sampleQuadraticCommunity.withSellRate_sigma4 3 h0 hle, sampleQuadraticCommunity_aggDemand,
        sampleQuadraticCommunity_aggZLo]; norm_num
    have hδ3' : (sampleQuadraticCommunity.withSellRate 3 h0 hle).delta3 0 = 6 := by
      rw [sampleQuadraticCommunity.withSellRate_delta3 3 h0 hle,
        sampleQuadraticCommunity_totalCons_memberDemand]; norm_num
    have hbench_eq : (sampleQuadraticCommunity.withSellRate 3 h0 hle).benchOptSurplus 0 5 =
        sampleQuadraticCommunity.benchOptSurplus 0 5 := by
      let P' := sampleQuadraticCommunity.withSellRate 3 h0 hle
      have hbp : sampleQuadraticCommunity.benchPrice 0 5 = 3.5 := by
        rw [sampleQuadraticCommunity.benchPrice_of_mem_Icc_23 (r_i := 5)
          (by rw [hd1]; norm_num) (by rw [_hd2]; norm_num) (by rw [hd3 0]; norm_num)]
        have hsol := sampleQuadraticCommunity.totalCons_memberDemand_benchMuZero
          (i := 0) (r_i := 5) ⟨by rw [_hd2]; norm_num, by rw [hd3 0]; norm_num⟩
        have hmem := sampleQuadraticCommunity.benchMuZero_mem_Icc 0 5
        have hlo : 2 ≤ sampleQuadraticCommunity.benchMuZero 0 5 := by
          have := hmem.1; rwa [sampleQuadraticCommunity_sellRate] at this
        have hhi : sampleQuadraticCommunity.benchMuZero 0 5 ≤ 4 := by
          have := hmem.2; rwa [sampleQuadraticCommunity_buyRate] at this
        rw [sampleQuadraticCommunity_totalCons_memberDemand,
          min_eq_right (by linarith), max_eq_right (by linarith)] at hsol
        linarith
      have hbp' : P'.benchPrice 0 5 = 3.5 := by
        have hd2_0 : P'.delta2 0 = 4 := by rw [sampleQuadraticCommunity.withSellRate_delta2, _hd2]
        rw [P'.benchPrice_of_mem_Icc_23 (r_i := 5)
          (by rw [sampleQuadraticCommunity.withSellRate_delta1, hd1]; norm_num)
          (by rw [hd2_0]; norm_num) (by rw [hδ3']; norm_num)]
        have hsol := P'.totalCons_memberDemand_benchMuZero (i := 0) (r_i := 5)
          ⟨by rw [hd2_0]; norm_num, by rw [hδ3']; norm_num⟩
        have hmem := P'.benchMuZero_mem_Icc 0 5
        have hlo : 3 ≤ P'.benchMuZero 0 5 := by
          have := hmem.1; rwa [sampleQuadraticCommunity.withSellRate_sellRate] at this
        have hhi : P'.benchMuZero 0 5 ≤ 4 := by
          have := hmem.2
          rwa [sampleQuadraticCommunity.withSellRate_buyRate, sampleQuadraticCommunity_buyRate]
            at this
        rw [sampleQuadraticCommunity.withSellRate_memberDemand,
          sampleQuadraticCommunity_totalCons_memberDemand,
          min_eq_right (by linarith), max_eq_right (by linarith)] at hsol
        linarith
      rw [benchOptSurplus_def, benchOptSurplus_def, benchmarkSurplus_def, benchmarkSurplus_def,
        benchOptCons_def, benchOptCons_def, hbp, hbp',
        sampleQuadraticCommunity.withSellRate_memberDemand,
        sampleQuadraticCommunity.withSellRate_memberUtility,
        nemPayment_def, nemPayment_def, netCons_def,
        sampleQuadraticCommunity_totalCons_memberDemand]
      have hz0 : (2 : ℝ) * max 0 (min 5 (6 - 3.5)) - 5 = 0 := by norm_num
      rw [hz0]; ring
    refine ⟨r, h0, hle, hreal, by rw [hr, hs3]; norm_num, by rw [hr, hs4]; norm_num,
      by rw [hd4]; dsimp only [r]; norm_num, ?_⟩
    rw [memberVoC_def, memberVoC_def]
    change _ - (sampleQuadraticCommunity.withSellRate 3 h0 hle).benchOptSurplus 0 5 <
      _ - sampleQuadraticCommunity.benchOptSurplus 0 5
    rw [hbench_eq]
    refine sub_lt_sub_right ?_ _
    let P' := sampleQuadraticCommunity.withSellRate 3 h0 hle
    have hp : sampleQuadraticCommunity.optPrice 19 = 2 := by
      rw [sampleQuadraticCommunity.optPrice_of_mem_Ioo_34 (rN := 19)
        (by rw [hs3]; norm_num) (by rw [hs4]; norm_num), sampleQuadraticCommunity_sellRate]
    have hp' : P'.optPrice 19 = 3 := by
      rw [P'.optPrice_of_mem_Ioo_34 (rN := 19) (by rw [hσ3']; norm_num) (by rw [hσ4']; norm_num),
        sampleQuadraticCommunity.withSellRate_sellRate]
    rw [memberSurplus_def, memberSurplus_def, oesAwarePolicy_payment, oesAwarePolicy_payment,
      optMemberCons_def, optMemberCons_def, hr, hp, hp',
      sampleQuadraticCommunity.nonVolReward_of_mem_Ioo_14 0
        (by rw [_hs1]; norm_num) (by rw [hs4]; norm_num),
      P'.nonVolReward_of_mem_Ioo_14 0
        (by rw [sampleQuadraticCommunity.withSellRate_sigma1, _hs1]; norm_num)
        (by rw [hσ4']; norm_num)]
    change P'.memberUtility 0 (P'.memberDemand 0 3) - (3 * netCons (P'.memberDemand 0 3) 5 - 0) <
      sampleQuadraticCommunity.memberUtility 0 (sampleQuadraticCommunity.memberDemand 0 2) -
        (2 * netCons (sampleQuadraticCommunity.memberDemand 0 2) 5 - 0)
    rw [sampleQuadraticCommunity.withSellRate_memberDemand,
      sampleQuadraticCommunity.withSellRate_memberUtility, netCons_def, netCons_def,
      sampleQuadraticCommunity_totalCons_memberDemand,
      sampleQuadraticCommunity_totalCons_memberDemand,
      memberUtility_def, memberUtility_def, Fin.sum_univ_two, Fin.sum_univ_two,
      sampleQuadraticCommunity_memberDemand, sampleQuadraticCommunity_memberDemand,
      sampleQuadraticCommunity_memberDemand, sampleQuadraticCommunity_memberDemand]
    unfold sampleQuadraticCommunity mkQuadCommunity; dsimp only
    rw [quadUtility_of_le (by norm_num), quadUtility_of_le (by norm_num)]; norm_num
  · let P2 := mkQuadCommunity 4 2 10 12 (fun _ ↦ -10) (fun i ↦ if i = 0 then 16 else 2) (-21) 19
      (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (fun _ ↦ by norm_num) (fun i ↦ by fin_cases i <;> norm_num) (by norm_num) (by norm_num)
      (by rw [Fin.sum_univ_two]; norm_num) (by rw [Fin.sum_univ_two]; norm_num)
    have hs2 : P2.sigma2 = 32 := by
      rw [sigma2_def, mkQuadCommunity_aggDemand]; dsimp only [P2, mkQuadCommunity]; norm_num
    have hs1 : P2.sigma1 = 13 := by
      rw [sigma1_def, hs2]; dsimp only [P2, mkQuadCommunity]; norm_num
    let r : Fin 2 → ℝ := fun i ↦ if i = 0 then 0 else 9
    have hr : rTotal r = 9 := by rw [rTotal_def, Fin.sum_univ_two]; dsimp only [r]; norm_num
    have hreal : P2.CommunityRealizable r := by
      rw [P2.communityRealizable_iff]; intro i; fin_cases i <;>
      · rw [P2.memberRealizable_iff, memberDLo_def, memberDHi_def,
          Fin.sum_univ_two, Fin.sum_univ_two]
        dsimp only [P2, mkQuadCommunity, r]; norm_num
    have hsum : ∑ j, P2.zHi j ≤ 23 := by
      dsimp only [P2, mkQuadCommunity]; rw [Fin.sum_univ_two]; norm_num
    let P2' := P2.withAggZHi 23 hsum
    have hchi : P2.chiPlus 9 = 5 := by
      have hsol := P2.aggDemand_chiPlus_eq (rN := 9) (by rw [hs1]; norm_num)
        (by rw [aggDLo_def]; simp_rw [memberDLo_def, Fin.sum_univ_two]
            dsimp only [P2, mkQuadCommunity]; norm_num)
      have hge : 4 ≤ P2.chiPlus 9 := P2.buyRate_le_chiPlus 9
      have hz : P2.aggZHi = 19 := rfl
      rw [mkQuadCommunity_aggDemand, hz] at hsol
      by_cases h1 : 12 - P2.chiPlus 9 ≤ 10
      · rw [min_eq_right h1] at hsol
        by_cases h2 : 0 ≤ 12 - P2.chiPlus 9
        · rw [max_eq_right h2] at hsol; linarith
        · rw [max_eq_left (by linarith)] at hsol; linarith
      · rw [min_eq_left (by linarith)] at hsol; norm_num at hsol
    have hchi' : P2'.chiPlus 9 = 4 := by
      have hs1' : (9 : ℝ) = P2'.sigma1 := by rw [P2.withAggZHi_sigma1 23 hsum, hs2]; norm_num
      rw [hs1', P2'.chiPlus_sigma1, P2.withAggZHi_buyRate]; rfl
    refine ⟨P2, r, hsum, hreal, by dsimp only [P2, mkQuadCommunity]; norm_num, ?_⟩
    rw [memberVoC_def, memberVoC_def, P2.withAggZHi_benchOptSurplus 23 hsum]
    refine sub_lt_sub_right ?_ _
    have haBar0 : P2.aBar 0 = 16.5 := by
      rw [aBar_def, Fin.sum_univ_two]; dsimp only [P2, mkQuadCommunity]; norm_num
    have haBar0' : P2'.aBar 0 = 18.5 := by
      rw [P2'.aBar_def, P2.withAggZHi_aggZHi 23 hsum, Fin.sum_univ_two,
        P2.withAggZHi_zHi 23 hsum, P2.withAggZHi_zHi 23 hsum]
      dsimp only [P2, mkQuadCommunity]; norm_num
    have hutil : ∀ μ : ℝ, 2 ≤ μ →
        P2.memberUtility 0 (P2.memberDemand 0 μ) = 2 * quadUtility 12 1 (max 0 (12 - μ)) :=
      fun μ hμ ↦ by
        rw [memberUtility_def, Fin.sum_univ_two, mkQuadCommunity_memberDemand,
          mkQuadCommunity_memberDemand, min_eq_right (by linarith)]
        dsimp only [P2, mkQuadCommunity]; ring
    have htot : ∀ μ : ℝ, 2 ≤ μ → totalCons (P2.memberDemand 0 μ) = 2 * max 0 (12 - μ) :=
      fun μ hμ ↦ by
        rw [totalCons_def, Fin.sum_univ_two, mkQuadCommunity_memberDemand,
          mkQuadCommunity_memberDemand, min_eq_right (by linarith)]; ring
    rw [memberSurplus_def, memberSurplus_def, oesAwarePolicy_payment, oesAwarePolicy_payment,
      P2.withAggZHi_memberUtility 23 hsum, optMemberCons_def, optMemberCons_def,
      P2.withAggZHi_memberDemand 23 hsum, hr,
      P2'.optPrice_of_le_sigma1 (by rw [P2.withAggZHi_sigma1 23 hsum, hs2]; norm_num),
      P2.optPrice_of_le_sigma1 (by rw [hs1]; norm_num),
      P2'.nonVolReward_of_le_sigma1 0 (by rw [P2.withAggZHi_sigma1 23 hsum, hs2]; norm_num),
      P2.nonVolReward_of_le_sigma1 0 (by rw [hs1]; norm_num),
      P2.withAggZHi_buyRate, hchi', hchi, haBar0, haBar0', netCons_def, netCons_def,
      hutil 4 (by norm_num), hutil 5 (by norm_num), htot 4 (by norm_num), htot 5 (by norm_num)]
    dsimp only [P2, mkQuadCommunity, r]
    rw [max_eq_right (by norm_num), max_eq_right (by norm_num),
      quadUtility_of_le (by norm_num), quadUtility_of_le (by norm_num)]; norm_num
  · let P3 := mkQuadCommunity 4 2 12 12 (fun i ↦ if i = 0 then -16 else -2) (fun _ ↦ 10) (-19) 21
      (by norm_num) (by norm_num) (by norm_num) le_rfl
      (fun i ↦ by fin_cases i <;> norm_num) (fun _ ↦ by norm_num) (by norm_num) (by norm_num)
      (by rw [Fin.sum_univ_two]; norm_num) (by rw [Fin.sum_univ_two]; norm_num)
    have hs3_3 : P3.sigma3 = 40 := by
      rw [sigma3_def, mkQuadCommunity_aggDemand]; dsimp only [P3, mkQuadCommunity]; norm_num
    have hs4_3 : P3.sigma4 = 59 := by
      rw [sigma4_def, hs3_3]; dsimp only [P3, mkQuadCommunity]; norm_num
    let r : Fin 2 → ℝ := fun i ↦ if i = 0 then 37 else 26
    have hr : rTotal r = 63 := by rw [rTotal_def, Fin.sum_univ_two]; dsimp only [r]; norm_num
    have hreal : P3.CommunityRealizable r := by
      rw [P3.communityRealizable_iff]; intro i; fin_cases i <;>
      · rw [P3.memberRealizable_iff, memberDLo_def, memberDHi_def,
          Fin.sum_univ_two, Fin.sum_univ_two]
        dsimp only [P3, mkQuadCommunity, r]; norm_num
    have hsum : (-23 : ℝ) ≤ ∑ j, P3.zLo j := by
      dsimp only [P3, mkQuadCommunity]; rw [Fin.sum_univ_two]; norm_num
    let P3' := P3.withAggZLo (-23) hsum
    have hchi : P3.chiMinus 63 = 1 := by
      have hsol := P3.aggDemand_chiMinus_eq (rN := 63) (by rw [hs4_3]; norm_num)
        (by rw [aggDHi_def]; simp_rw [memberDHi_def, Fin.sum_univ_two]
            dsimp only [P3, mkQuadCommunity]; norm_num)
      have hmem := P3.chiMinus_mem_Icc 63
      have h0_c : 0 ≤ P3.chiMinus 63 := hmem.1
      have h2_c : P3.chiMinus 63 ≤ 2 := hmem.2
      have hz : P3.aggZLo = -19 := rfl
      rw [mkQuadCommunity_aggDemand, hz, min_eq_right (by linarith),
        max_eq_right (by linarith)] at hsol
      linarith
    have hs4_3' : (63 : ℝ) = P3'.sigma4 := by
      rw [P3.withAggZLo_sigma4 (-23) hsum, hs3_3]; norm_num
    have hchi' : P3'.chiMinus 63 = 2 := by
      rw [hs4_3', P3'.chiMinus_sigma4, P3.withAggZLo_sellRate]; rfl
    refine ⟨P3, r, hsum, hreal, by dsimp only [P3, mkQuadCommunity]; norm_num, ?_⟩
    rw [memberVoC_def, memberVoC_def, P3.withAggZLo_benchOptSurplus (-23) hsum]
    refine sub_lt_sub_right ?_ _
    have haUnder0 : P3.aUnder 0 = -16.5 := by
      rw [aUnder_def, Fin.sum_univ_two]; dsimp only [P3, mkQuadCommunity]; norm_num
    have haUnder0' : P3'.aUnder 0 = -18.5 := by
      rw [P3'.aUnder_def, P3.withAggZLo_aggZLo (-23) hsum, Fin.sum_univ_two,
        P3.withAggZLo_zLo (-23) hsum, P3.withAggZLo_zLo (-23) hsum]
      dsimp only [P3, mkQuadCommunity]; norm_num
    have hutil : ∀ μ : ℝ, 0 ≤ μ → μ ≤ 2 →
        P3.memberUtility 0 (P3.memberDemand 0 μ) = 2 * quadUtility 12 1 (12 - μ) := fun μ _ _ ↦ by
      rw [memberUtility_def, Fin.sum_univ_two, mkQuadCommunity_memberDemand,
        mkQuadCommunity_memberDemand, min_eq_right (by linarith), max_eq_right (by linarith)]
      dsimp only [P3, mkQuadCommunity]; ring
    have htot : ∀ μ : ℝ, 0 ≤ μ → μ ≤ 2 → totalCons (P3.memberDemand 0 μ) = 2 * (12 - μ) :=
      fun μ _ _ ↦ by
        rw [totalCons_def, Fin.sum_univ_two, mkQuadCommunity_memberDemand,
          mkQuadCommunity_memberDemand, min_eq_right (by linarith), max_eq_right (by linarith)]
        ring
    rw [memberSurplus_def, memberSurplus_def, oesAwarePolicy_payment, oesAwarePolicy_payment,
      P3.withAggZLo_memberUtility (-23) hsum, optMemberCons_def, optMemberCons_def,
      P3.withAggZLo_memberDemand (-23) hsum, hr,
      P3'.optPrice_of_ge_sigma4_of_gt (by rw [P3.withAggZLo_sigma3 (-23) hsum, hs3_3]; norm_num)
        hs4_3'.symm.le,
      P3.optPrice_of_ge_sigma4_of_gt (by rw [hs3_3]; norm_num) (by rw [hs4_3]; norm_num),
      P3'.nonVolReward_of_ge_sigma4 0 hs4_3'.symm.le,
      P3.nonVolReward_of_ge_sigma4 0 (by rw [hs4_3]; norm_num),
      P3.withAggZLo_sellRate, hchi', hchi, haUnder0, haUnder0', netCons_def, netCons_def,
      hutil 2 (by norm_num) le_rfl, hutil 1 (by norm_num) (by norm_num),
      htot 2 (by norm_num) le_rfl, htot 1 (by norm_num) (by norm_num)]
    dsimp only [P3, mkQuadCommunity, r]
    rw [quadUtility_of_le (by norm_num), quadUtility_of_le (by norm_num)]; norm_num

/-- Non-degenerate open-box suboptimality counterexample: there exists an energy community with
strictly positive operating envelopes (`0 < zHi i`, `0 < aggZHi`), strictly positive generation
(`0 < r i`), and non-degenerate device boxes (`dLo i k < dHi i k`) such that every aggregate-OE
feasible schedule confined to the open device box `Ioo (dLo i k) (dHi i k)` achieves strictly lower
`centralizedWelfare` than the closed-box maximum `optCentralizedWelfare`. -/
theorem erratum4_strictBox_counterexample :
    ∃ (P0 : EnergyCommunity (Fin 2) (Fin 2)) (r : Fin 2 → ℝ),
      P0.CommunityRealizable r ∧ (∀ i, 0 < P0.zHi i) ∧ 0 < P0.aggZHi ∧ (∀ i, 0 < r i) ∧
      (∀ i k, P0.dLo i k < P0.dHi i k) ∧
      ∀ d, P0.IsAggregateOEFeasible r d →
        (∀ i k, d i k ∈ Ioo (P0.dLo i k) (P0.dHi i k)) →
        P0.centralizedWelfare r d < P0.optCentralizedWelfare r := by
  let P0 := mkQuadCommunity 4 2 1 1 (fun _ ↦ -4) (fun _ ↦ 4) (-9) 9
    (by norm_num) (by norm_num) (by norm_num) le_rfl
    (fun _ ↦ by norm_num) (fun _ ↦ by norm_num) (by norm_num) (by norm_num)
    (by rw [Fin.sum_univ_two]; norm_num) (by rw [Fin.sum_univ_two]; norm_num)
  have hs3 : P0.sigma3 = 0 := by
    rw [sigma3_def, mkQuadCommunity_aggDemand]; dsimp only [P0, mkQuadCommunity]; norm_num
  have hs4 : P0.sigma4 = 9 := by
    rw [sigma4_def, hs3]; dsimp only [P0, mkQuadCommunity]; norm_num
  let r : Fin 2 → ℝ := fun _ ↦ 1
  have hr : rTotal r = 2 := by rw [rTotal_def, Fin.sum_univ_two]; norm_num
  have hreal : P0.CommunityRealizable r := by
    rw [P0.communityRealizable_iff]; intro i
    rw [P0.memberRealizable_iff, memberDLo_def, memberDHi_def, Fin.sum_univ_two, Fin.sum_univ_two]
    dsimp only [P0, mkQuadCommunity, r]; norm_num
  refine ⟨P0, r, hreal, fun _ ↦ by dsimp only [P0, mkQuadCommunity]; norm_num,
    by dsimp only [P0, mkQuadCommunity]; norm_num, fun _ ↦ zero_lt_one,
    fun _ _ ↦ by dsimp only [P0, mkQuadCommunity]; norm_num, fun d hd hopen ↦ ?_⟩
  have hle : P0.centralizedWelfare r d ≤ P0.optCentralizedWelfare r := by
    rw [P0.optCentralizedWelfare_def]
    exact P0.isMaxOn_centralizedWelfare hreal hd
  refine lt_of_le_of_ne hle fun heq ↦ ?_
  have hd_eq : d = fun i ↦ P0.optMemberCons i r :=
    P0.eq_optMemberCons_of_isMaxOn_centralizedWelfare hreal hd fun d' hd' ↦ by
      have hmax : P0.centralizedWelfare r d' ≤
          P0.centralizedWelfare r (fun i ↦ P0.optMemberCons i r) :=
        P0.isMaxOn_centralizedWelfare hreal hd'
      rw [← P0.optCentralizedWelfare_def, ← heq] at hmax
      exact hmax
  have h00 : P0.dLo 0 0 < P0.optMemberCons 0 r 0 := by
    simpa [hd_eq] using (hopen 0 0).1
  have hp : P0.optPrice 2 = 2 := by
    rw [P0.optPrice_of_mem_Ioo_34 (rN := 2) (by rw [hs3]; norm_num) (by rw [hs4]; norm_num)]; rfl
  rw [optMemberCons_def, hr, hp, mkQuadCommunity_memberDemand] at h00
  have hdLo : P0.dLo 0 0 = 0 := rfl
  rw [hdLo] at h00
  norm_num at h00

end ErrataCounterexamples

end

end Papers.arxiv_2402_17201
