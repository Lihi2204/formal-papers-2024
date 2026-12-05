module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Stewart N. Ethier, "Variance reduction in
   Texas hold'em and in video poker", arXiv:2409.03607, https://arxiv.org/abs/2409.03607.
   Original paper copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2409_03607.ExchangeabilityVariance
public import Papers.arxiv_2409_03607.PokerHands
public import Papers.arxiv_2409_03607.VideoPokerGames
public import Papers.arxiv_2409_03607.VideoPokerModel

import Mathlib.Analysis.Real.Sqrt

/-!
# Sections 3.1 and 3.2 Numerical Deductions and Tables: Jacks or Better and Deuces Wild

This module formalizes the exact single-play and $n$-play variance deductions, Tables 6 and 7
(`JoB-data` and `DW-data`), standard-deviation reduction factors (`3.02` and `2.77` at `n = 100`),
and conditional variance identities for Sections 3.1 and 3.2 of Stewart N. Ethier, "Variance
reduction in Texas hold'em and in video poker" (`arXiv:2409.03607`), under standard Lean axioms.

## Main declarations

- `jobMean`, `jobVar`, `jobVDeal`, `jobVDraw`: exact rational moments for full-pay 9/6 Jacks or
  Better under optimal play, satisfying `jobVar = jobVDeal + jobVDraw`.
- `job_vDraw_and_nPlay_formulas`, `job_table5_exact`, `job_table5_decimals`,
  `job_sd_reduction_100`: `V_draw` deduction, `\eqref{ERbar}` and
  `\eqref{VarRbar-1}`--`\eqref{VarRbar-3}` for Jacks or Better, Table 6
  exact rationals and 6-decimal approximations for `n ∈ {1, 3, 5, 10, 25, 50, 100}`, and the
  `3.02` 100-play standard-deviation reduction factor.
- `dwMean`, `dwVar`, `dwVDeal`, `dwVDraw`: exact rational moments for full-pay Deuces Wild under
  the minimum-variance optimal strategy, satisfying `dwVar = dwVDeal + dwVDraw`.
- `dw_vDraw_and_nPlay_formulas`, `dw_table6_exact`, `dw_table6_decimals`, `dw_sd_reduction_100`:
  `V_draw` deduction, `\eqref{ERbar}` and `\eqref{VarRbar-1}`--`\eqref{VarRbar-3}` for Deuces
  Wild, Table 7 exact rationals and 6-decimal approximations for
  `n ∈ {1, 3, 5, 10, 25, 50, 100}`, and the `2.77` 100-play standard-deviation reduction factor.

## Source correspondence

- `\eqref{var-JoB}`, `V_deal`, `V_draw`, Table `\ref{JoB-data}`, and `3.02` SD reduction factor:
  `arXiv:2409.03607`, Section 3.1 (Jacks or Better).
- `\eqref{var-DW}`, `V_deal`, `V_draw`, Table `\ref{DW-data}`, and `2.77` SD reduction factor:
  `arXiv:2409.03607`, Section 3.2 (Deuces Wild).

## Axioms and verification

All declarations in this module are proved under standard Lean axioms (`propext`,
`Classical.choice`, `Quot.sound`) without `sorry`, extra axioms, or `native_decide`.

Source discrepancies: None.
-/

public section

namespace Papers.arxiv_2409_03607

open MeasureTheory ProbabilityTheory Finset
open scoped MeasureTheory ProbabilityTheory

private lemma sqrt_abs_sub_lt_half_micro {x a : ℝ} (lb ub : ℝ)
    (hlb : 0 ≤ lb) (hub : 0 ≤ ub) (h1 : lb ^ 2 ≤ x) (h2 : x ≤ ub ^ 2)
    (h3 : a - 1 / 2000000 < lb) (h4 : ub < a + 1 / 2000000) :
    |Real.sqrt x - a| < 1 / 2000000 := by
  have hlo : lb ≤ Real.sqrt x := (Real.le_sqrt hlb (le_trans (sq_nonneg lb) h1)).mpr h1
  have hhi : Real.sqrt x ≤ ub := Real.sqrt_le_iff.mpr ⟨hub, h2⟩
  rw [abs_lt]
  constructor <;> linarith

private lemma sqrt_ratio_abs_sub_lt_cent {x y a : ℝ} (lbX ubX lbY ubY : ℝ)
    (hx0 : 0 ≤ lbX) (hubX : 0 ≤ ubX) (hy0 : 0 < lbY) (hubY : 0 < ubY)
    (hx1 : lbX ^ 2 ≤ x) (hx2 : x ≤ ubX ^ 2)
    (hy1 : lbY ^ 2 ≤ y) (hy2 : y ≤ ubY ^ 2)
    (hlo : a - 1 / 100 < lbX / ubY) (hhi : ubX / lbY < a + 1 / 100) :
    |Real.sqrt x / Real.sqrt y - a| < 1 / 100 := by
  have hxlo : lbX ≤ Real.sqrt x := (Real.le_sqrt hx0 (le_trans (sq_nonneg lbX) hx1)).mpr hx1
  have hxhi : Real.sqrt x ≤ ubX := Real.sqrt_le_iff.mpr ⟨hubX, hx2⟩
  have hylo : lbY ≤ Real.sqrt y := (Real.le_sqrt hy0.le (le_trans (sq_nonneg lbY) hy1)).mpr hy1
  have hyhi : Real.sqrt y ≤ ubY := Real.sqrt_le_iff.mpr ⟨hubY.le, hy2⟩
  have hrlo : lbX / ubY ≤ Real.sqrt x / Real.sqrt y := by
    gcongr
    exact Real.sqrt_pos.mpr (lt_of_lt_of_le (sq_pos_of_pos hy0) hy1)
  have hrhi : Real.sqrt x / Real.sqrt y ≤ ubX / lbY := by
    gcongr
  rw [abs_lt]
  constructor <;> linarith

section SinglePlayTransfer

private lemma singlePlay_moments_transfer (R₀ : Setoid (Finset Card))
    (payout : Finset Card → ℕ) (strat : Finset Card → Finset Card)
    (hInvM : ∀ h₁ ∈ initialHands, ∀ h₂ ∈ initialHands, R₀.r h₁ h₂ →
      singlePlayCondMean payout strat h₁ = singlePlayCondMean payout strat h₂)
    {n : ℕ} (hn : 1 ≤ n) :
    let μ1 := videoPokerMeasure strat 1
    let R1 := vpReturn payout strat
    let μn := videoPokerMeasure strat n
    let Rn := vpReturn payout strat
    μn[Rn ⟨0, hn⟩] = μ1[R1 0] ∧
      Var[Rn ⟨0, hn⟩; μn] = Var[R1 0; μ1] ∧
      vDeal (classSigma R₀ n) (Rn ⟨0, hn⟩) μn = vDeal (classSigma R₀ 1) (R1 0) μ1 := by
  intro μ1 R1 μn Rn
  have hdrawSum : ∀ (m : ℕ) (f : Finset Card → ℝ),
      (videoPokerMeasure strat m)[fun ω ↦ f ω.1] =
        (2598960 : ℝ)⁻¹ * ∑ h₀ ∈ initialHands, f h₀ := fun m f ↦ by
    rw [videoPokerMeasure_integral_eq_sum]
    have hterm : ∀ h₀ ∈ initialHands,
        (∑ _d ∈ validDraws strat m h₀,
          ((2598960 : ℝ)⁻¹ * ((drawCandidates h₀ (strat h₀)).card : ℝ)⁻¹ ^ m) * f h₀) =
        (2598960 : ℝ)⁻¹ * f h₀ := fun h₀ hh₀ ↦ by
      rw [Finset.sum_const, validDraws_card, nsmul_eq_mul, Nat.cast_pow]
      have hc : ((drawCandidates h₀ (strat h₀)).card : ℝ) ≠ 0 :=
        Nat.cast_ne_zero.mpr (drawCandidates_nonempty hh₀ (strat h₀)).card_pos.ne'
      field_simp
      rw [one_div, ← mul_pow, mul_inv_cancel₀ hc, one_pow, one_mul]
    rw [Finset.sum_congr rfl hterm, ← Finset.mul_sum]
  have hmean : μn[Rn ⟨0, hn⟩] = μ1[R1 0] := by
    rw [← integral_condExp (dealSigma_le n),
      integral_congr_ae (videoPoker_condExp_vpReturn_dealSigma payout strat ⟨0, hn⟩),
      ← integral_condExp (dealSigma_le 1),
      integral_congr_ae (videoPoker_condExp_vpReturn_dealSigma payout strat 0),
      hdrawSum n (singlePlayCondMean payout strat),
      hdrawSum 1 (singlePlayCondMean payout strat)]
  have hvDeal : vDeal (classSigma R₀ n) (Rn ⟨0, hn⟩) μn =
      vDeal (classSigma R₀ 1) (R1 0) μ1 := by
    rw [videoPoker_vDeal_classSigma_eq_dealSigma R₀ payout strat ⟨0, hn⟩ hInvM,
      videoPoker_vDeal_classSigma_eq_dealSigma R₀ payout strat 0 hInvM,
      vDeal_def, vDeal_def,
      variance_congr (videoPoker_condExp_vpReturn_dealSigma payout strat ⟨0, hn⟩),
      variance_congr (videoPoker_condExp_vpReturn_dealSigma payout strat 0),
      variance_eq_integral (videoPokerMeasure_memLp strat n _).aemeasurable,
      variance_eq_integral (videoPokerMeasure_memLp strat 1 _).aemeasurable,
      hdrawSum n (singlePlayCondMean payout strat),
      hdrawSum 1 (singlePlayCondMean payout strat),
      hdrawSum n (fun h₀ ↦ (singlePlayCondMean payout strat h₀ -
        (2598960 : ℝ)⁻¹ * ∑ h₁ ∈ initialHands, singlePlayCondMean payout strat h₁) ^ 2),
      hdrawSum 1 (fun h₀ ↦ (singlePlayCondMean payout strat h₀ -
        (2598960 : ℝ)⁻¹ * ∑ h₁ ∈ initialHands, singlePlayCondMean payout strat h₁) ^ 2)]
  have hsecond : μn[fun ω ↦ (Rn ⟨0, hn⟩ ω) ^ 2] = μ1[fun ω ↦ (R1 0 ω) ^ 2] := by
    have hsumSq : ∀ (m : ℕ) (hm : 1 ≤ m) (i : Fin m),
        (videoPokerMeasure strat m)[fun ω ↦ (vpReturn payout strat i ω) ^ 2] =
          (2598960 : ℝ)⁻¹ * ∑ h₀ ∈ initialHands,
            ((drawCandidates h₀ (strat h₀)).card : ℝ)⁻¹ *
              ∑ d ∈ drawCandidates h₀ (strat h₀), (payout (strat h₀ ∪ d) : ℝ) ^ 2 := by
      intro m hm i
      rw [videoPokerMeasure_integral_eq_sum]
      have hterm : ∀ h₀ ∈ initialHands,
          (∑ d ∈ validDraws strat m h₀,
            ((2598960 : ℝ)⁻¹ * ((drawCandidates h₀ (strat h₀)).card : ℝ)⁻¹ ^ m) *
              (vpReturn payout strat i (h₀, d)) ^ 2) =
          (2598960 : ℝ)⁻¹ * (((drawCandidates h₀ (strat h₀)).card : ℝ)⁻¹ *
            ∑ d ∈ drawCandidates h₀ (strat h₀), (payout (strat h₀ ∪ d) : ℝ) ^ 2) := by
        intro h₀ hh₀
        have hc : ((drawCandidates h₀ (strat h₀)).card : ℝ) ≠ 0 :=
          Nat.cast_ne_zero.mpr (drawCandidates_nonempty hh₀ (strat h₀)).card_pos.ne'
        have hf : ∀ d ∈ validDraws strat m h₀,
            (vpReturn payout strat i (h₀, d)) ^ 2 = (payout (strat h₀ ∪ d i) : ℝ) ^ 2 := by
          intro d _
          rw [vpReturn_apply]
        rw [Finset.sum_congr rfl (fun d hd ↦ by rw [hf d hd]), ← Finset.mul_sum]
        have heval : ∑ d ∈ validDraws strat m h₀, (payout (strat h₀ ∪ d i) : ℝ) ^ 2 =
            ((drawCandidates h₀ (strat h₀)).card : ℝ) ^ (m - 1) *
              ∑ c ∈ drawCandidates h₀ (strat h₀), (payout (strat h₀ ∪ c) : ℝ) ^ 2 := by
          rw [validDraws_def]
          have hfiber := Finset.sum_fiberwise_of_maps_to
            (s := Fintype.piFinset fun _ : Fin m ↦ drawCandidates h₀ (strat h₀))
            (t := drawCandidates h₀ (strat h₀))
            (g := fun d : Fin m → Finset Card ↦ d i)
            (fun d hd ↦ (Fintype.mem_piFinset.mp hd) i)
            (fun d ↦ (payout (strat h₀ ∪ d i) : ℝ) ^ 2)
          rw [← hfiber]
          have hfiber_val : ∀ c ∈ drawCandidates h₀ (strat h₀),
              (∑ d ∈ (Fintype.piFinset fun _ : Fin m ↦ drawCandidates h₀ (strat h₀)).filter
                (fun d ↦ d i = c), (payout (strat h₀ ∪ d i) : ℝ) ^ 2) =
              ((drawCandidates h₀ (strat h₀)).card : ℝ) ^ (m - 1) *
                (payout (strat h₀ ∪ c) : ℝ) ^ 2 := by
            intro c hc
            have hconst : ∀ d ∈ (Fintype.piFinset fun _ : Fin m ↦
                drawCandidates h₀ (strat h₀)).filter (fun d ↦ d i = c),
                (payout (strat h₀ ∪ d i) : ℝ) ^ 2 = (payout (strat h₀ ∪ c) : ℝ) ^ 2 := by
              intro d hd
              rw [(Finset.mem_filter.mp hd).2]
            rw [Finset.sum_congr rfl hconst, Finset.sum_const, nsmul_eq_mul]
            congr 1
            let S := drawCandidates h₀ (strat h₀)
            have hfilt_eq : (Fintype.piFinset fun _ : Fin m ↦ S).filter (fun d ↦ d i = c) =
                Fintype.piFinset (fun j : Fin m ↦ if j = i then ({c} : Finset (Finset Card))
                  else S) := by
              ext d
              simp only [Finset.mem_filter, Fintype.mem_piFinset]
              constructor
              · rintro ⟨hd, rfl⟩ j
                split_ifs with hj
                · subst hj; exact Finset.mem_singleton_self _
                · exact hd j
              · intro hd
                refine ⟨fun j ↦ ?_, ?_⟩
                · have := hd j
                  split_ifs at this with hj
                  · subst hj; rw [Finset.mem_singleton.mp this]; exact hc
                  · exact this
                · have := hd i
                  simpa using this
            rw [hfilt_eq, Fintype.card_piFinset]
            have hprod : (∏ j : Fin m, (if j = i then ({c} : Finset (Finset Card)) else S).card) =
                S.card ^ (m - 1) := by
              rw [← Finset.mul_prod_erase (Finset.univ : Finset (Fin m))
                (fun j ↦ (if j = i then ({c} : Finset (Finset Card)) else S).card)
                (Finset.mem_univ i)]
              have her : ∀ j ∈ Finset.univ.erase i,
                  (if j = i then ({c} : Finset (Finset Card)) else S).card = S.card := by
                intro j hj
                simp [(Finset.mem_erase.mp hj).1]
              rw [Finset.prod_congr rfl her, Finset.prod_const, Finset.card_erase_of_mem
                (Finset.mem_univ i), Finset.card_univ, Fintype.card_fin]
              simp
            rw [hprod, Nat.cast_pow]
          rw [Finset.sum_congr rfl hfiber_val, ← Finset.mul_sum]
        rw [heval, ← mul_assoc]
        calc (2598960 : ℝ)⁻¹ * ((drawCandidates h₀ (strat h₀)).card : ℝ)⁻¹ ^ m *
              ((drawCandidates h₀ (strat h₀)).card : ℝ) ^ (m - 1) *
              ∑ c ∈ drawCandidates h₀ (strat h₀), (payout (strat h₀ ∪ c) : ℝ) ^ 2
            = (2598960 : ℝ)⁻¹ * (((drawCandidates h₀ (strat h₀)).card : ℝ)⁻¹ ^ m *
                ((drawCandidates h₀ (strat h₀)).card : ℝ) ^ (m - 1)) *
              ∑ c ∈ drawCandidates h₀ (strat h₀), (payout (strat h₀ ∪ c) : ℝ) ^ 2 := by ring
          _ = (2598960 : ℝ)⁻¹ * (((drawCandidates h₀ (strat h₀)).card : ℝ)⁻¹) *
              ∑ c ∈ drawCandidates h₀ (strat h₀), (payout (strat h₀ ∪ c) : ℝ) ^ 2 := by
              have hm1 : m = (m - 1) + 1 := (Nat.sub_add_cancel hm).symm
              have hinv : ((drawCandidates h₀ (strat h₀)).card : ℝ)⁻¹ ^ m *
                  ((drawCandidates h₀ (strat h₀)).card : ℝ) ^ (m - 1) =
                  ((drawCandidates h₀ (strat h₀)).card : ℝ)⁻¹ := by
                conv_lhs => rw [hm1, pow_succ]
                calc (((drawCandidates h₀ (strat h₀)).card : ℝ)⁻¹ ^ (m - 1) *
                      ((drawCandidates h₀ (strat h₀)).card : ℝ)⁻¹) *
                      ((drawCandidates h₀ (strat h₀)).card : ℝ) ^ (m - 1)
                    = (((drawCandidates h₀ (strat h₀)).card : ℝ)⁻¹ *
                        ((drawCandidates h₀ (strat h₀)).card : ℝ)) ^ (m - 1) *
                        ((drawCandidates h₀ (strat h₀)).card : ℝ)⁻¹ := by
                      rw [mul_pow]; ring
                  _ = ((drawCandidates h₀ (strat h₀)).card : ℝ)⁻¹ := by
                      rw [inv_mul_cancel₀ hc, one_pow, one_mul]
              rw [hinv]
          _ = (2598960 : ℝ)⁻¹ * (((drawCandidates h₀ (strat h₀)).card : ℝ)⁻¹ *
              ∑ d ∈ drawCandidates h₀ (strat h₀), (payout (strat h₀ ∪ d) : ℝ) ^ 2) := by ring
      rw [Finset.sum_congr rfl hterm, ← Finset.mul_sum]
    rw [hsumSq n hn ⟨0, hn⟩, hsumSq 1 (le_refl 1) 0]
  have hvar : Var[Rn ⟨0, hn⟩; μn] = Var[R1 0; μ1] := by
    rw [variance_eq_sub (videoPokerMeasure_memLp strat n _),
      variance_eq_sub (videoPokerMeasure_memLp strat 1 _)]
    change μn[fun ω ↦ (Rn ⟨0, hn⟩ ω) ^ 2] - (μn[Rn ⟨0, hn⟩]) ^ 2 =
      μ1[fun ω ↦ (R1 0 ω) ^ 2] - (μ1[R1 0]) ^ 2
    rw [hsecond, hmean]
  exact ⟨hmean, hvar, hvDeal⟩

end SinglePlayTransfer

section JacksOrBetterDeductions

/-- Exact single-play mean return for optimal full-pay 9/6 Jacks or Better (Section 3.1). -/
noncomputable def jobMean : ℝ := 1653526326983 / 1661102543100

/-- Exact single-play variance `\eqref{var-JoB}` for optimal full-pay 9/6 Jacks or Better
(Section 3.1). -/
noncomputable def jobVar : ℝ := 53846098447064372932173011 / 2759261658693287357610000

/-- Exact deal-explained variance `V_deal` for optimal full-pay 9/6 Jacks or Better
(Section 3.1). -/
noncomputable def jobVDeal : ℝ := 602864541441854523450139 / 306584628743698595290000

/-- Exact draw-explained variance `V_draw` for optimal full-pay 9/6 Jacks or Better
(Section 3.1). -/
noncomputable def jobVDraw : ℝ := 55891953982463387918 / 3185037467325338625

/-- Defining equation for `jobMean`. -/
lemma jobMean_def : jobMean = 1653526326983 / 1661102543100 := by
  unfold jobMean; rfl

/-- Defining equation for `jobVar`. -/
lemma jobVar_def : jobVar = 53846098447064372932173011 / 2759261658693287357610000 := by
  unfold jobVar; rfl

/-- Defining equation for `jobVDeal`. -/
lemma jobVDeal_def : jobVDeal = 602864541441854523450139 / 306584628743698595290000 := by
  unfold jobVDeal; rfl

/-- Defining equation for `jobVDraw`. -/
lemma jobVDraw_def : jobVDraw = 55891953982463387918 / 3185037467325338625 := by
  unfold jobVDraw; rfl

/-- Exact rational arithmetic identity `jobVar = jobVDeal + jobVDraw`. -/
theorem jobVar_eq_jobVDeal_add_jobVDraw : jobVar = jobVDeal + jobVDraw := by
  rw [jobVar_def, jobVDeal_def, jobVDraw_def]
  norm_num

/-- Deduction of `V_draw = jobVDraw`, `\eqref{ERbar}`, and `\eqref{VarRbar-1}`--`\eqref{VarRbar-3}`
for `n`-play full-pay 9/6 Jacks or Better (Section 3.1) under equivalence-class invariance of the
single-play conditional first and second moments. -/
theorem job_vDraw_and_nPlay_formulas (strat : Finset Card → Finset Card)
    (hMeanInv : ∀ h₁ ∈ initialHands, ∀ h₂ ∈ initialHands, handEquivSetoid.r h₁ h₂ →
      singlePlayCondMean jacksOrBetterPayout strat h₁ =
        singlePlayCondMean jacksOrBetterPayout strat h₂)
    (hM2Inv : ∀ h₁ ∈ initialHands, ∀ h₂ ∈ initialHands, handEquivSetoid.r h₁ h₂ →
      singlePlayCondSecondMoment jacksOrBetterPayout strat h₁ =
        singlePlayCondSecondMoment jacksOrBetterPayout strat h₂)
    (hMean1 : (videoPokerMeasure strat 1)[vpReturn jacksOrBetterPayout strat 0] = jobMean)
    (hVar1 : Var[vpReturn jacksOrBetterPayout strat 0; videoPokerMeasure strat 1] = jobVar)
    (hVDeal1 : vDeal (classSigma handEquivSetoid 1) (vpReturn jacksOrBetterPayout strat 0)
      (videoPokerMeasure strat 1) = jobVDeal)
    {n : ℕ} (hn : 1 ≤ n) :
    let μ := videoPokerMeasure strat n
    let R := vpReturn jacksOrBetterPayout strat
    vDraw (classSigma handEquivSetoid n) (R ⟨0, hn⟩) μ = jobVDraw ∧
      μ[sampleMean R] = jobMean ∧
      Var[sampleMean R; μ] = jobVDeal + (1 / (n : ℝ)) * jobVDraw ∧
      Var[sampleMean R; μ] = jobVar - (1 - 1 / (n : ℝ)) * jobVDraw ∧
      Var[sampleMean R; μ] = (1 / (n : ℝ)) * jobVar + (1 - 1 / (n : ℝ)) * jobVDeal := by
  intro μ R
  have : NeZero n := ⟨by omega⟩
  have hCond := videoPoker_isCondIID_classSigma handEquivSetoid jacksOrBetterPayout strat n
    hMeanInv hM2Inv
  have htr := singlePlay_moments_transfer handEquivSetoid jacksOrBetterPayout strat hMeanInv hn
  have hmean_n : μ[R ⟨0, hn⟩] = jobMean := by
    rw [htr.1, hMean1]
  have hvar_n : Var[R ⟨0, hn⟩; μ] = jobVar := by
    rw [htr.2.1, hVar1]
  have hvDeal_n : vDeal (classSigma handEquivSetoid n) (R ⟨0, hn⟩) μ = jobVDeal := by
    rw [htr.2.2, hVDeal1]
  have htot := variance_eq_vDeal_add_vDraw (classSigma_le handEquivSetoid n)
    (videoPokerMeasure_memLp strat n (R ⟨0, hn⟩))
  have hvDraw_n : vDraw (classSigma handEquivSetoid n) (R ⟨0, hn⟩) μ = jobVDraw := by
    have hsplit : jobVar = jobVDeal + vDraw (classSigma handEquivSetoid n) (R ⟨0, hn⟩) μ := by
      rw [← hvar_n, ← hvDeal_n]; exact htot
    linarith [jobVar_eq_jobVDeal_add_jobVDraw]
  have hER := vp_condIID_integral_sampleMean handEquivSetoid jacksOrBetterPayout strat hn hCond
  have hv1 := vp_condIID_variance_sampleMean_one handEquivSetoid jacksOrBetterPayout strat hn hCond
  have hv2 := vp_condIID_variance_sampleMean_two handEquivSetoid jacksOrBetterPayout strat hn hCond
  have hv3 :=
    vp_condIID_variance_sampleMean_three handEquivSetoid jacksOrBetterPayout strat hn hCond
  refine ⟨hvDraw_n, ?_, ?_, ?_, ?_⟩
  · rw [hER, hmean_n]
  · rw [hv1, hvDeal_n, hvDraw_n]; ring
  · rw [hv2, hvar_n, hvDraw_n]
  · rw [hv3, hvar_n, hvDeal_n]; ring

/-- Closed-form variance `jobVDeal + jobVDraw / n` for `n`-play Jacks or Better. -/
noncomputable def jobNPlayVar (n : ℕ) : ℝ :=
  jobVDeal + (1 / (n : ℝ)) * jobVDraw

lemma jobNPlayVar_def (n : ℕ) : jobNPlayVar n = jobVDeal + (1 / (n : ℝ)) * jobVDraw := by
  unfold jobNPlayVar; rfl

/-- Exact Table 6 rational variances for `n ∈ {1, 3, 5, 10, 25, 50, 100}`. -/
theorem job_table5_exact :
    jobNPlayVar 1 = 53846098447064372932173011 / 2759261658693287357610000 ∧
    jobNPlayVar 3 = 64697660193017754354275513 / 8277784976079862072830000 ∧
    jobNPlayVar 5 = 15109844387794227155275603 / 2759261658693287357610000 ∧
    jobNPlayVar 10 = 10267812630385458933163427 / 2759261658693287357610000 ∧
    jobNPlayVar 25 = 36812967879700989999480607 / 13796308293466436788050000 ∧
    jobNPlayVar 50 = 31970936122292221777368431 / 13796308293466436788050000 ∧
    jobNPlayVar 100 = 29549920243587837666312343 / 13796308293466436788050000 := by
  simp only [jobNPlayVar_def, jobVDeal_def, jobVDraw_def]
  refine ⟨by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩

/-- Table 6 6-decimal approximations (`< 5 × 10⁻⁷`) for mean, variance, and
standard deviation across `n ∈ {1, 3, 5, 10, 25, 50, 100}`. -/
theorem job_table5_decimals :
    |jobMean - 0.995439| < 1 / 2000000 ∧
    (|jobNPlayVar 1 - 19.514676| < 1 / 2000000 ∧
      |Real.sqrt (jobNPlayVar 1) - 4.417542| < 1 / 2000000) ∧
    (|jobNPlayVar 3 - 7.815818| < 1 / 2000000 ∧
      |Real.sqrt (jobNPlayVar 3) - 2.795678| < 1 / 2000000) ∧
    (|jobNPlayVar 5 - 5.476046| < 1 / 2000000 ∧
      |Real.sqrt (jobNPlayVar 5) - 2.340095| < 1 / 2000000) ∧
    (|jobNPlayVar 10 - 3.721217| < 1 / 2000000 ∧
      |Real.sqrt (jobNPlayVar 10) - 1.929046| < 1 / 2000000) ∧
    (|jobNPlayVar 25 - 2.668320| < 1 / 2000000 ∧
      |Real.sqrt (jobNPlayVar 25) - 1.633499| < 1 / 2000000) ∧
    (|jobNPlayVar 50 - 2.317354| < 1 / 2000000 ∧
      |Real.sqrt (jobNPlayVar 50) - 1.522286| < 1 / 2000000) ∧
    (|jobNPlayVar 100 - 2.141872| < 1 / 2000000 ∧
      |Real.sqrt (jobNPlayVar 100) - 1.463513| < 1 / 2000000) := by
  obtain ⟨hv1, hv3, hv5, hv10, hv25, hv50, hv100⟩ := job_table5_exact
  refine ⟨by rw [jobMean_def]; norm_num, ⟨?_, ?_⟩, ⟨?_, ?_⟩, ⟨?_, ?_⟩, ⟨?_, ?_⟩,
      ⟨?_, ?_⟩, ⟨?_, ?_⟩, ⟨?_, ?_⟩⟩
  · rw [hv1]; norm_num
  · rw [hv1]; exact sqrt_abs_sub_lt_half_micro 4.41754189 4.41754190 (by norm_num) (by norm_num)
      (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  · rw [hv3]; norm_num
  · rw [hv3]; exact sqrt_abs_sub_lt_half_micro 2.79567843 2.79567844 (by norm_num) (by norm_num)
      (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  · rw [hv5]; norm_num
  · rw [hv5]; exact sqrt_abs_sub_lt_half_micro 2.34009534 2.34009535 (by norm_num) (by norm_num)
      (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  · rw [hv10]; norm_num
  · rw [hv10]; exact sqrt_abs_sub_lt_half_micro 1.92904573 1.92904574 (by norm_num) (by norm_num)
      (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  · rw [hv25]; norm_num
  · rw [hv25]; exact sqrt_abs_sub_lt_half_micro 1.63349936 1.63349937 (by norm_num) (by norm_num)
      (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  · rw [hv50]; norm_num
  · rw [hv50]; exact sqrt_abs_sub_lt_half_micro 1.52228592 1.52228593 (by norm_num) (by norm_num)
      (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  · rw [hv100]; norm_num
  · rw [hv100]; exact sqrt_abs_sub_lt_half_micro 1.46351342 1.46351343 (by norm_num) (by norm_num)
      (by norm_num) (by norm_num) (by norm_num) (by norm_num)

/-- 100-play Jacks or Better reduces standard deviation relative to single play by a factor of
about `3.02` (Section 3.1). -/
theorem job_sd_reduction_100 :
    |Real.sqrt (jobNPlayVar 1) / Real.sqrt (jobNPlayVar 100) - 3.02| < 1 / 100 := by
  obtain ⟨hv1, _, _, _, _, _, hv100⟩ := job_table5_exact
  rw [hv1, hv100]
  exact sqrt_ratio_abs_sub_lt_cent 4.4175 4.4176 1.4635 1.4636 (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num)

end JacksOrBetterDeductions

section DeucesWildDeductions

/-- Exact single-play mean return for minimum-variance optimal full-pay Deuces Wild
(Section 3.2). -/
noncomputable def dwMean : ℝ := 32187682693 / 31944279675

/-- Exact single-play variance `\eqref{var-DW}` for minimum-variance optimal full-pay Deuces Wild
(Section 3.2). -/
noncomputable def dwVar : ℝ := 342713803167529293506213 / 13265681051410035373125

/-- Exact deal-explained variance `V_deal` for full-pay Deuces Wild (Section 3.2). -/
noncomputable def dwVDeal : ℝ := 27769926596703007394837 / 8843787367606690248750

/-- Exact draw-explained variance `V_draw` for full-pay Deuces Wild (Section 3.2). -/
noncomputable def dwVDraw : ℝ := 144566104812712980751 / 6370074934650677250

/-- Defining equation for `dwMean`. -/
lemma dwMean_def : dwMean = 32187682693 / 31944279675 := by
  unfold dwMean; rfl

/-- Defining equation for `dwVar`. -/
lemma dwVar_def : dwVar = 342713803167529293506213 / 13265681051410035373125 := by
  unfold dwVar; rfl

/-- Defining equation for `dwVDeal`. -/
lemma dwVDeal_def : dwVDeal = 27769926596703007394837 / 8843787367606690248750 := by
  unfold dwVDeal; rfl

/-- Defining equation for `dwVDraw`. -/
lemma dwVDraw_def : dwVDraw = 144566104812712980751 / 6370074934650677250 := by
  unfold dwVDraw; rfl

/-- Exact rational arithmetic identity `dwVar = dwVDeal + dwVDraw`. -/
theorem dwVar_eq_dwVDeal_add_dwVDraw : dwVar = dwVDeal + dwVDraw := by
  rw [dwVar_def, dwVDeal_def, dwVDraw_def]
  norm_num

/-- Deduction of `V_draw = dwVDraw`, `\eqref{ERbar}`, and `\eqref{VarRbar-1}`--`\eqref{VarRbar-3}`
for `n`-play full-pay Deuces Wild (Section 3.2) under equivalence-class invariance of the
single-play conditional first and second moments. -/
theorem dw_vDraw_and_nPlay_formulas (strat : Finset Card → Finset Card)
    (hMeanInv : ∀ h₁ ∈ initialHands, ∀ h₂ ∈ initialHands,
      deucesWildHandEquivSetoid.r h₁ h₂ →
      singlePlayCondMean deucesWildHandPayout strat h₁ =
        singlePlayCondMean deucesWildHandPayout strat h₂)
    (hM2Inv : ∀ h₁ ∈ initialHands, ∀ h₂ ∈ initialHands,
      deucesWildHandEquivSetoid.r h₁ h₂ →
      singlePlayCondSecondMoment deucesWildHandPayout strat h₁ =
        singlePlayCondSecondMoment deucesWildHandPayout strat h₂)
    (hMean1 : (videoPokerMeasure strat 1)[vpReturn deucesWildHandPayout strat 0] = dwMean)
    (hVar1 : Var[vpReturn deucesWildHandPayout strat 0; videoPokerMeasure strat 1] = dwVar)
    (hVDeal1 : vDeal (classSigma deucesWildHandEquivSetoid 1)
      (vpReturn deucesWildHandPayout strat 0) (videoPokerMeasure strat 1) = dwVDeal)
    {n : ℕ} (hn : 1 ≤ n) :
    let μ := videoPokerMeasure strat n
    let R := vpReturn deucesWildHandPayout strat
    vDraw (classSigma deucesWildHandEquivSetoid n) (R ⟨0, hn⟩) μ = dwVDraw ∧
      μ[sampleMean R] = dwMean ∧
      Var[sampleMean R; μ] = dwVDeal + (1 / (n : ℝ)) * dwVDraw ∧
      Var[sampleMean R; μ] = dwVar - (1 - 1 / (n : ℝ)) * dwVDraw ∧
      Var[sampleMean R; μ] = (1 / (n : ℝ)) * dwVar + (1 - 1 / (n : ℝ)) * dwVDeal := by
  intro μ R
  have : NeZero n := ⟨by omega⟩
  have hCond := videoPoker_isCondIID_classSigma deucesWildHandEquivSetoid deucesWildHandPayout
    strat n hMeanInv hM2Inv
  have htr := singlePlay_moments_transfer deucesWildHandEquivSetoid deucesWildHandPayout strat
    hMeanInv hn
  have hmean_n : μ[R ⟨0, hn⟩] = dwMean := by
    rw [htr.1, hMean1]
  have hvar_n : Var[R ⟨0, hn⟩; μ] = dwVar := by
    rw [htr.2.1, hVar1]
  have hvDeal_n : vDeal (classSigma deucesWildHandEquivSetoid n) (R ⟨0, hn⟩) μ = dwVDeal := by
    rw [htr.2.2, hVDeal1]
  have htot := variance_eq_vDeal_add_vDraw (classSigma_le deucesWildHandEquivSetoid n)
    (videoPokerMeasure_memLp strat n (R ⟨0, hn⟩))
  have hvDraw_n : vDraw (classSigma deucesWildHandEquivSetoid n) (R ⟨0, hn⟩) μ = dwVDraw := by
    have hsplit : dwVar = dwVDeal +
        vDraw (classSigma deucesWildHandEquivSetoid n) (R ⟨0, hn⟩) μ := by
      rw [← hvar_n, ← hvDeal_n]; exact htot
    linarith [dwVar_eq_dwVDeal_add_dwVDraw]
  have hER := vp_condIID_integral_sampleMean deucesWildHandEquivSetoid deucesWildHandPayout
    strat hn hCond
  have hv1 := vp_condIID_variance_sampleMean_one deucesWildHandEquivSetoid deucesWildHandPayout
    strat hn hCond
  have hv2 := vp_condIID_variance_sampleMean_two deucesWildHandEquivSetoid deucesWildHandPayout
    strat hn hCond
  have hv3 := vp_condIID_variance_sampleMean_three deucesWildHandEquivSetoid deucesWildHandPayout
    strat hn hCond
  refine ⟨hvDraw_n, ?_, ?_, ?_, ?_⟩
  · rw [hER, hmean_n]
  · rw [hv1, hvDeal_n, hvDraw_n]; ring
  · rw [hv2, hvar_n, hvDraw_n]
  · rw [hv3, hvar_n, hvDeal_n]; ring

/-- Closed-form variance `dwVDeal + dwVDraw / n` for `n`-play Deuces Wild. -/
noncomputable def dwNPlayVar (n : ℕ) : ℝ :=
  dwVDeal + (1 / (n : ℝ)) * dwVDraw

lemma dwNPlayVar_def (n : ℕ) : dwNPlayVar n = dwVDeal + (1 / (n : ℝ)) * dwVDraw := by
  unfold dwNPlayVar; rfl

/-- Exact Table 7 rational variances for `n ∈ {1, 3, 5, 10, 25, 50, 100}`. -/
theorem dw_table6_exact :
    dwNPlayVar 1 = 342713803167529293506213 / 13265681051410035373125 ∧
    dwNPlayVar 3 = 426023582957638315690724 / 39797043154230106119375 ∧
    dwNPlayVar 5 = 101866672549549467575047 / 13265681051410035373125 ∧
    dwNPlayVar 10 = 57408624977841591466921 / 10612544841128028298500 ∧
    dwNPlayVar 25 = 268486232129767511944069 / 66328405257050176865625 ∧
    dwNPlayVar 50 = 953521363210080134810693 / 265313621028200707462500 ∧
    dwNPlayVar 100 = 1786619161111170356655803 / 530627242056401414925000 := by
  simp only [dwNPlayVar_def, dwVDeal_def, dwVDraw_def]
  refine ⟨by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩

/-- Table 7 6-decimal approximations (`< 5 × 10⁻⁷`) for mean, variance, and
standard deviation across `n ∈ {1, 3, 5, 10, 25, 50, 100}`. -/
theorem dw_table6_decimals :
    |dwMean - 1.007620| < 1 / 2000000 ∧
    (|dwNPlayVar 1 - 25.834618| < 1 / 2000000 ∧
      |Real.sqrt (dwNPlayVar 1) - 5.082777| < 1 / 2000000) ∧
    (|dwNPlayVar 3 - 10.704905| < 1 / 2000000 ∧
      |Real.sqrt (dwNPlayVar 3) - 3.271835| < 1 / 2000000) ∧
    (|dwNPlayVar 5 - 7.678963| < 1 / 2000000 ∧
      |Real.sqrt (dwNPlayVar 5) - 2.771094| < 1 / 2000000) ∧
    (|dwNPlayVar 10 - 5.409506| < 1 / 2000000 ∧
      |Real.sqrt (dwNPlayVar 10) - 2.325834| < 1 / 2000000) ∧
    (|dwNPlayVar 25 - 4.047832| < 1 / 2000000 ∧
      |Real.sqrt (dwNPlayVar 25) - 2.011922| < 1 / 2000000) ∧
    (|dwNPlayVar 50 - 3.593940| < 1 / 2000000 ∧
      |Real.sqrt (dwNPlayVar 50) - 1.895769| < 1 / 2000000) ∧
    (|dwNPlayVar 100 - 3.366995| < 1 / 2000000 ∧
      |Real.sqrt (dwNPlayVar 100) - 1.834937| < 1 / 2000000) := by
  obtain ⟨hv1, hv3, hv5, hv10, hv25, hv50, hv100⟩ := dw_table6_exact
  refine ⟨by rw [dwMean_def]; norm_num, ⟨?_, ?_⟩, ⟨?_, ?_⟩, ⟨?_, ?_⟩, ⟨?_, ?_⟩,
      ⟨?_, ?_⟩, ⟨?_, ?_⟩, ⟨?_, ?_⟩⟩
  · rw [hv1]; norm_num
  · rw [hv1]; exact sqrt_abs_sub_lt_half_micro 5.08277660 5.08277661 (by norm_num) (by norm_num)
      (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  · rw [hv3]; norm_num
  · rw [hv3]; exact sqrt_abs_sub_lt_half_micro 3.27183517 3.27183518 (by norm_num) (by norm_num)
      (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  · rw [hv5]; norm_num
  · rw [hv5]; exact sqrt_abs_sub_lt_half_micro 2.77109416 2.77109417 (by norm_num) (by norm_num)
      (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  · rw [hv10]; norm_num
  · rw [hv10]; exact sqrt_abs_sub_lt_half_micro 2.32583447 2.32583448 (by norm_num) (by norm_num)
      (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  · rw [hv25]; norm_num
  · rw [hv25]; exact sqrt_abs_sub_lt_half_micro 2.01192242 2.01192243 (by norm_num) (by norm_num)
      (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  · rw [hv50]; norm_num
  · rw [hv50]; exact sqrt_abs_sub_lt_half_micro 1.89576910 1.89576911 (by norm_num) (by norm_num)
      (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  · rw [hv100]; norm_num
  · rw [hv100]; exact sqrt_abs_sub_lt_half_micro 1.83493727 1.83493728 (by norm_num) (by norm_num)
      (by norm_num) (by norm_num) (by norm_num) (by norm_num)

/-- 100-play Deuces Wild reduces standard deviation relative to single play by a factor of about
`2.77` (Section 3.2). -/
theorem dw_sd_reduction_100 :
    |Real.sqrt (dwNPlayVar 1) / Real.sqrt (dwNPlayVar 100) - 2.77| < 1 / 100 := by
  obtain ⟨hv1, _, _, _, _, _, hv100⟩ := dw_table6_exact
  rw [hv1, hv100]
  exact sqrt_ratio_abs_sub_lt_cent 5.0827 5.0828 1.8349 1.8350 (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num)

end DeucesWildDeductions

section NonVacuity

/-- Deterministic hold strategy choosing the tied 4-to-a-straight hold `{10♠, J♣, Q♦, K♣}` on
`10♠-10♥-J♣-Q♦-K♣`, equivariant choices on the rest of its `HandEquiv` orbit, and `∅` elsewhere.
This breaks hold-level suit equivariance on `sampleTiedJobHand` while still satisfying conditional
moment invariance across every equivalence class. -/
noncomputable def nonEquivJoBOrbitStrat (h₀ : Finset Card) : Finset Card :=
  if h₀ = sampleTiedJobHand then sampleTiedJobHold1
  else
    @dite (Finset Card) (HandEquiv sampleTiedJobHand h₀) (Classical.propDecidable _)
      (fun h ↦ sampleTiedJobHold1.map (permuteSuitEmb h.choose))
      (fun _ ↦ ∅)

private lemma nonEquivJoBOrbitStrat_orbit_rep (h₀ : Finset Card)
    (hh : HandEquiv sampleTiedJobHand h₀) :
    ∃ σ : Equiv.Perm Suit,
      sampleTiedJobHand.map (permuteSuitEmb σ) = h₀ ∧
      nonEquivJoBOrbitStrat h₀ = sampleTiedJobHold1.map (permuteSuitEmb σ) := by
  by_cases heq : h₀ = sampleTiedJobHand
  · refine ⟨1, ?_, ?_⟩
    · rw [heq]; ext ⟨s, r⟩; simp
    · simp only [nonEquivJoBOrbitStrat, heq, ↓reduceIte]
      ext ⟨s, r⟩; simp
  · refine ⟨hh.choose, hh.choose_spec, ?_⟩
    rw [nonEquivJoBOrbitStrat, ite_eq_right heq, dite_eq_left hh]

private lemma map_permuteSuitEmb_comp (τ σ : Equiv.Perm Suit) (A : Finset Card) :
    (A.map (permuteSuitEmb σ)).map (permuteSuitEmb τ) = A.map (permuteSuitEmb (τ * σ)) :=
  Finset.map_map _ _ _

private lemma handEquiv_of_deucesWild_from_noDeuces {h₁ h₂ : Finset Card}
    (hnd₁ : ∀ c ∈ h₁, c.2 ≠ rankTwo) (heq : DeucesWildHandEquiv h₁ h₂) :
    HandEquiv h₁ h₂ := by
  rcases heq with ⟨hr, σ, hfilt⟩
  have hf1 : h₁.filter (fun c ↦ c.2 ≠ rankTwo) = h₁ := by
    rw [Finset.filter_eq_self]; exact fun c hc ↦ hnd₁ c hc
  have hnd₂ : ∀ c ∈ h₂, c.2 ≠ rankTwo := by
    intro c hc hc2
    have hm : rankTwo ∈ h₁.val.map Prod.snd := by
      rw [hr]
      exact Multiset.mem_map.mpr ⟨c, hc, hc2⟩
    rcases Multiset.mem_map.mp hm with ⟨c₀, hc₀, hc₀2⟩
    exact hnd₁ c₀ hc₀ hc₀2
  have hf2 : h₂.filter (fun c ↦ c.2 ≠ rankTwo) = h₂ := by
    rw [Finset.filter_eq_self]; exact fun c hc ↦ hnd₂ c hc
  rw [hf1, hf2] at hfilt
  exact ⟨σ, hfilt⟩

/-- Joint consistency and non-vacuity for the conditional-moment-invariance hypotheses of
`job_vDraw_and_nPlay_formulas` and `dw_vDraw_and_nPlay_formulas`:
1. `nonEquivJoBOrbitStrat` is a legal sub-hold strategy (`strat h₀ ⊆ h₀`), achieves the tied
   `41 / 47` expected return on `sampleTiedJobHand`, and is **not** hold-level suit-equivariant
   (`nonEquivJoBOrbitStrat (hJoB.map (swap ♠ ♥)) ≠ (nonEquivJoBOrbitStrat hJoB).map (swap ♠ ♥)`);
2. yet `nonEquivJoBOrbitStrat` satisfies both `singlePlayCondMean` and `singlePlayCondSecondMoment`
   equivalence-class invariance under both `handEquivSetoid` (`jacksOrBetterPayout`) and
   `deucesWildHandEquivSetoid` (`deucesWildHandPayout`), hence yields `IsCondIID` and both
   sample-mean variance decompositions for every `n ≥ 1`;
3. and the exact rational moment parameters satisfy `0 < jobMean`, `0 < jobVDeal < jobVar`,
   `jobVar = jobVDeal + jobVDraw`, `0 < dwMean`, `0 < dwVDeal < dwVar`,
   `dwVar = dwVDeal + dwVDraw`. -/
theorem videoPokerTables_nonvacuity (n : ℕ) (hn : 1 ≤ n) :
    (∀ h₀ ∈ initialHands, nonEquivJoBOrbitStrat h₀ ⊆ h₀) ∧
    (∃ σ : Equiv.Perm Suit,
      sampleTiedJobHand.map (permuteSuitEmb σ) = sampleTiedJobHand ∧
      nonEquivJoBOrbitStrat (sampleTiedJobHand.map (permuteSuitEmb σ)) ≠
        (nonEquivJoBOrbitStrat sampleTiedJobHand).map (permuteSuitEmb σ)) ∧
    singlePlayCondMean jacksOrBetterPayout nonEquivJoBOrbitStrat sampleTiedJobHand = 41 / 47 ∧
    (∀ h₁ ∈ initialHands, ∀ h₂ ∈ initialHands, handEquivSetoid.r h₁ h₂ →
      singlePlayCondMean jacksOrBetterPayout nonEquivJoBOrbitStrat h₁ =
        singlePlayCondMean jacksOrBetterPayout nonEquivJoBOrbitStrat h₂) ∧
    (∀ h₁ ∈ initialHands, ∀ h₂ ∈ initialHands, handEquivSetoid.r h₁ h₂ →
      singlePlayCondSecondMoment jacksOrBetterPayout nonEquivJoBOrbitStrat h₁ =
        singlePlayCondSecondMoment jacksOrBetterPayout nonEquivJoBOrbitStrat h₂) ∧
    (∀ h₁ ∈ initialHands, ∀ h₂ ∈ initialHands, deucesWildHandEquivSetoid.r h₁ h₂ →
      singlePlayCondMean deucesWildHandPayout nonEquivJoBOrbitStrat h₁ =
        singlePlayCondMean deucesWildHandPayout nonEquivJoBOrbitStrat h₂) ∧
    (∀ h₁ ∈ initialHands, ∀ h₂ ∈ initialHands, deucesWildHandEquivSetoid.r h₁ h₂ →
      singlePlayCondSecondMoment deucesWildHandPayout nonEquivJoBOrbitStrat h₁ =
        singlePlayCondSecondMoment deucesWildHandPayout nonEquivJoBOrbitStrat h₂) ∧
    IsCondIID (classSigma handEquivSetoid n)
      (vpReturn jacksOrBetterPayout nonEquivJoBOrbitStrat)
      (videoPokerMeasure nonEquivJoBOrbitStrat n) ∧
    Var[sampleMean (vpReturn jacksOrBetterPayout nonEquivJoBOrbitStrat);
        videoPokerMeasure nonEquivJoBOrbitStrat n] =
      vDeal (classSigma handEquivSetoid n)
          (vpReturn jacksOrBetterPayout nonEquivJoBOrbitStrat ⟨0, hn⟩)
          (videoPokerMeasure nonEquivJoBOrbitStrat n) +
        vDraw (classSigma handEquivSetoid n)
          (vpReturn jacksOrBetterPayout nonEquivJoBOrbitStrat ⟨0, hn⟩)
          (videoPokerMeasure nonEquivJoBOrbitStrat n) / (n : ℝ) ∧
    IsCondIID (classSigma deucesWildHandEquivSetoid n)
      (vpReturn deucesWildHandPayout nonEquivJoBOrbitStrat)
      (videoPokerMeasure nonEquivJoBOrbitStrat n) ∧
    Var[sampleMean (vpReturn deucesWildHandPayout nonEquivJoBOrbitStrat);
        videoPokerMeasure nonEquivJoBOrbitStrat n] =
      vDeal (classSigma deucesWildHandEquivSetoid n)
          (vpReturn deucesWildHandPayout nonEquivJoBOrbitStrat ⟨0, hn⟩)
          (videoPokerMeasure nonEquivJoBOrbitStrat n) +
        vDraw (classSigma deucesWildHandEquivSetoid n)
          (vpReturn deucesWildHandPayout nonEquivJoBOrbitStrat ⟨0, hn⟩)
          (videoPokerMeasure nonEquivJoBOrbitStrat n) / (n : ℝ) ∧
    (0 < jobMean ∧ 0 < jobVDeal ∧ jobVDeal < jobVar ∧ jobVar = jobVDeal + jobVDraw) ∧
    (0 < dwMean ∧ 0 < dwVDeal ∧ dwVDeal < dwVar ∧ dwVar = dwVDeal + dwVDraw) := by
  have hEx := job_tied_optimal_holds_example
  have hSub : ∀ h₀ ∈ initialHands, nonEquivJoBOrbitStrat h₀ ⊆ h₀ := by
    intro h₀ _
    by_cases he : HandEquiv sampleTiedJobHand h₀
    · obtain ⟨σ, hh, hs⟩ := nonEquivJoBOrbitStrat_orbit_rep h₀ he
      rw [hs, ← hh]
      exact Finset.map_subset_map.mpr (mem_holdChoices.mp hEx.2.1)
    · have hneq : h₀ ≠ sampleTiedJobHand := fun h ↦
        he (h ▸ equivalence_handEquiv.refl sampleTiedJobHand)
      rw [nonEquivJoBOrbitStrat, ite_eq_right hneq, dite_eq_right he]
      exact Finset.empty_subset _
  have hNonEq : ∃ σ : Equiv.Perm Suit,
      sampleTiedJobHand.map (permuteSuitEmb σ) = sampleTiedJobHand ∧
      nonEquivJoBOrbitStrat (sampleTiedJobHand.map (permuteSuitEmb σ)) ≠
        (nonEquivJoBOrbitStrat sampleTiedJobHand).map (permuteSuitEmb σ) := by
    refine ⟨Equiv.swap .spades .hearts, hEx.2.2.2.2.1, ?_⟩
    rw [hEx.2.2.2.2.1]
    have hs1 : nonEquivJoBOrbitStrat sampleTiedJobHand = sampleTiedJobHold1 := by
      simp [nonEquivJoBOrbitStrat]
    rw [hs1, hEx.2.2.2.2.2.1]
    exact hEx.2.2.2.1
  have hMean41 :
      singlePlayCondMean jacksOrBetterPayout nonEquivJoBOrbitStrat sampleTiedJobHand = 41 / 47 := by
    have hs1 : nonEquivJoBOrbitStrat sampleTiedJobHand = sampleTiedJobHold1 := by
      simp [nonEquivJoBOrbitStrat]
    calc singlePlayCondMean jacksOrBetterPayout nonEquivJoBOrbitStrat sampleTiedJobHand
        = singlePlayCondMean jacksOrBetterPayout (fun _ ↦ sampleTiedJobHold1)
            sampleTiedJobHand := by simp [singlePlayCondMean_def, hs1]
      _ = 41 / 47 := hEx.2.2.2.2.2.2.1
  have hCardPermJoB :
      ∀ h₁ ∈ initialHands, ∀ h₂ ∈ initialHands, handEquivSetoid.r h₁ h₂ →
        ∃ π : Equiv.Perm Card,
          h₁.map π.toEmbedding = h₂ ∧
          (nonEquivJoBOrbitStrat h₁).map π.toEmbedding = nonEquivJoBOrbitStrat h₂ ∧
          ∀ d ∈ drawCandidates h₁ (nonEquivJoBOrbitStrat h₁),
            jacksOrBetterPayout (nonEquivJoBOrbitStrat h₂ ∪ d.map π.toEmbedding) =
              jacksOrBetterPayout (nonEquivJoBOrbitStrat h₁ ∪ d) := by
    intro h₁ _ h₂ _ hr
    rw [handEquivSetoid_r] at hr
    rcases hr with ⟨σ, rfl⟩
    by_cases he₁ : HandEquiv sampleTiedJobHand h₁
    · obtain ⟨σ₁, hh₁, hs₁⟩ := nonEquivJoBOrbitStrat_orbit_rep h₁ he₁
      have he₂ : HandEquiv sampleTiedJobHand (h₁.map (permuteSuitEmb σ)) :=
        equivalence_handEquiv.trans he₁ ⟨σ, rfl⟩
      obtain ⟨σ₂, hh₂, hs₂⟩ := nonEquivJoBOrbitStrat_orbit_rep (h₁.map (permuteSuitEmb σ)) he₂
      let τ : Equiv.Perm Suit := σ₂ * σ₁⁻¹
      refine ⟨permuteSuitEquiv τ, ?_, ?_, fun d _ ↦ ?_⟩
      · change h₁.map (permuteSuitEmb τ) = h₁.map (permuteSuitEmb σ)
        rw [← hh₂, ← hh₁, map_permuteSuitEmb_comp]
        simp [τ]
      · rw [hs₁, hs₂]
        change (sampleTiedJobHold1.map (permuteSuitEmb σ₁)).map (permuteSuitEmb τ) =
          sampleTiedJobHold1.map (permuteSuitEmb σ₂)
        rw [map_permuteSuitEmb_comp]
        simp [τ]
      · change jacksOrBetterPayout
            (nonEquivJoBOrbitStrat (h₁.map (permuteSuitEmb σ)) ∪ d.map (permuteSuitEmb τ)) =
          jacksOrBetterPayout (nonEquivJoBOrbitStrat h₁ ∪ d)
        have hs_eq : (nonEquivJoBOrbitStrat h₁).map (permuteSuitEmb τ) =
            nonEquivJoBOrbitStrat (h₁.map (permuteSuitEmb σ)) := by
          rw [hs₁, hs₂, map_permuteSuitEmb_comp]
          simp [τ]
        rw [← hs_eq, ← Finset.map_union (f := permuteSuitEmb τ)]
        exact jacksOrBetterPayout_map_permuteSuit τ (nonEquivJoBOrbitStrat h₁ ∪ d)
    · have he₂ : ¬ HandEquiv sampleTiedJobHand (h₁.map (permuteSuitEmb σ)) := fun h ↦
        he₁ (equivalence_handEquiv.trans h (equivalence_handEquiv.symm ⟨σ, rfl⟩))
      have hn₁ : h₁ ≠ sampleTiedJobHand := fun h ↦
        he₁ (h ▸ equivalence_handEquiv.refl sampleTiedJobHand)
      have hn₂ : h₁.map (permuteSuitEmb σ) ≠ sampleTiedJobHand := fun h ↦
        he₂ (h ▸ equivalence_handEquiv.refl sampleTiedJobHand)
      have hs₁ : nonEquivJoBOrbitStrat h₁ = ∅ := by
        rw [nonEquivJoBOrbitStrat, ite_eq_right hn₁, dite_eq_right he₁]
      have hs₂ : nonEquivJoBOrbitStrat (h₁.map (permuteSuitEmb σ)) = ∅ := by
        rw [nonEquivJoBOrbitStrat, ite_eq_right hn₂, dite_eq_right he₂]
      refine ⟨permuteSuitEquiv σ, rfl, ?_, fun d _ ↦ ?_⟩
      · rw [hs₁, hs₂, Finset.map_empty]
      · simp only [hs₁, hs₂, Finset.empty_union]
        exact jacksOrBetterPayout_map_permuteSuit σ d
  have hJoBInv := equivInvariant_of_cardPerm handEquivSetoid jacksOrBetterPayout
    nonEquivJoBOrbitStrat hCardPermJoB
  have hNoDeuces : ∀ c ∈ sampleTiedJobHand, c.2 ≠ rankTwo := by
    intro c hc
    rw [sampleTiedJobHand_def] at hc
    simp only [Finset.mem_insert, Finset.mem_singleton] at hc
    rcases hc with rfl | rfl | rfl | rfl | rfl <;> decide
  have hCardPermDW :
      ∀ h₁ ∈ initialHands, ∀ h₂ ∈ initialHands, deucesWildHandEquivSetoid.r h₁ h₂ →
        ∃ π : Equiv.Perm Card,
          h₁.map π.toEmbedding = h₂ ∧
          (nonEquivJoBOrbitStrat h₁).map π.toEmbedding = nonEquivJoBOrbitStrat h₂ ∧
          ∀ d ∈ drawCandidates h₁ (nonEquivJoBOrbitStrat h₁),
            deucesWildHandPayout (nonEquivJoBOrbitStrat h₂ ∪ d.map π.toEmbedding) =
              deucesWildHandPayout (nonEquivJoBOrbitStrat h₁ ∪ d) := by
    intro h₁ hh₁ h₂ hh₂ hr
    rw [deucesWildHandEquivSetoid_r] at hr
    by_cases he₁ : HandEquiv sampleTiedJobHand h₁
    · obtain ⟨σ₀, rfl⟩ := he₁
      have hnd₁ : ∀ c ∈ sampleTiedJobHand.map (permuteSuitEmb σ₀), c.2 ≠ rankTwo := by
        intro c hc
        rcases Finset.mem_map.mp hc with ⟨c₀, hc₀, rfl⟩
        exact hNoDeuces c₀ hc₀
      have he12 : HandEquiv (sampleTiedJobHand.map (permuteSuitEmb σ₀)) h₂ :=
        handEquiv_of_deucesWild_from_noDeuces hnd₁ hr
      obtain ⟨π, hh, hs, _⟩ := hCardPermJoB (sampleTiedJobHand.map (permuteSuitEmb σ₀)) hh₁ h₂ hh₂
        (handEquivSetoid_r.mpr he12)
      rcases he12 with ⟨σ₁, rfl⟩
      have he₂ : HandEquiv sampleTiedJobHand
          ((sampleTiedJobHand.map (permuteSuitEmb σ₀)).map (permuteSuitEmb σ₁)) :=
        equivalence_handEquiv.trans ⟨σ₀, rfl⟩ ⟨σ₁, rfl⟩
      obtain ⟨σ₁', hh₁', hs₁'⟩ := nonEquivJoBOrbitStrat_orbit_rep
        (sampleTiedJobHand.map (permuteSuitEmb σ₀)) ⟨σ₀, rfl⟩
      obtain ⟨σ₂', hh₂', hs₂'⟩ := nonEquivJoBOrbitStrat_orbit_rep
        ((sampleTiedJobHand.map (permuteSuitEmb σ₀)).map (permuteSuitEmb σ₁)) he₂
      let τ : Equiv.Perm Suit := σ₂' * σ₁'⁻¹
      refine ⟨permuteSuitEquiv τ, ?_, ?_, fun d _ ↦ ?_⟩
      · change ((sampleTiedJobHand.map (permuteSuitEmb σ₀)).map (permuteSuitEmb τ)) =
          (sampleTiedJobHand.map (permuteSuitEmb σ₀)).map (permuteSuitEmb σ₁)
        rw [← hh₂', ← hh₁', map_permuteSuitEmb_comp]
        simp [τ]
      · rw [hs₁', hs₂']
        change (sampleTiedJobHold1.map (permuteSuitEmb σ₁')).map (permuteSuitEmb τ) =
          sampleTiedJobHold1.map (permuteSuitEmb σ₂')
        rw [map_permuteSuitEmb_comp]
        simp [τ]
      · change deucesWildHandPayout
            (nonEquivJoBOrbitStrat
              ((sampleTiedJobHand.map (permuteSuitEmb σ₀)).map (permuteSuitEmb σ₁)) ∪
                d.map (permuteSuitEmb τ)) =
          deucesWildHandPayout
            (nonEquivJoBOrbitStrat (sampleTiedJobHand.map (permuteSuitEmb σ₀)) ∪ d)
        have hs_eq : (nonEquivJoBOrbitStrat
            (sampleTiedJobHand.map (permuteSuitEmb σ₀))).map (permuteSuitEmb τ) =
            nonEquivJoBOrbitStrat
              ((sampleTiedJobHand.map (permuteSuitEmb σ₀)).map (permuteSuitEmb σ₁)) := by
          rw [hs₁', hs₂', map_permuteSuitEmb_comp]
          simp [τ]
        rw [← hs_eq, ← Finset.map_union (f := permuteSuitEmb τ)]
        exact deucesWildHandPayout_map_permuteSuit τ _
    · have he₂ : ¬ HandEquiv sampleTiedJobHand h₂ := by
        intro ⟨σ₀, h2eq⟩
        have hnd₂ : ∀ c ∈ h₂, c.2 ≠ rankTwo := by
          rw [← h2eq]
          intro c hc
          rcases Finset.mem_map.mp hc with ⟨c₀, hc₀, rfl⟩
          exact hNoDeuces c₀ hc₀
        have he21 : HandEquiv h₂ h₁ :=
          handEquiv_of_deucesWild_from_noDeuces hnd₂ (equivalence_deucesWildHandEquiv.symm hr)
        exact he₁ (equivalence_handEquiv.trans ⟨σ₀, h2eq⟩ he21)
      have hn₁ : h₁ ≠ sampleTiedJobHand := fun h ↦
        he₁ (h ▸ equivalence_handEquiv.refl sampleTiedJobHand)
      have hn₂ : h₂ ≠ sampleTiedJobHand := fun h ↦
        he₂ (h ▸ equivalence_handEquiv.refl sampleTiedJobHand)
      have hs₁ : nonEquivJoBOrbitStrat h₁ = ∅ := by
        rw [nonEquivJoBOrbitStrat, ite_eq_right hn₁, dite_eq_right he₁]
      have hs₂ : nonEquivJoBOrbitStrat h₂ = ∅ := by
        rw [nonEquivJoBOrbitStrat, ite_eq_right hn₂, dite_eq_right he₂]
      rcases hr with ⟨hrRank, σ, hnd⟩
      obtain ⟨π, hrank, hnonDeuce, hh_map, _⟩ :=
        exists_cardPerm_of_deucesWildHandEquiv (Finset.empty_subset h₁) (Finset.empty_subset h₂)
          hrRank rfl σ hnd (by simp)
      refine ⟨π, hh_map, ?_, fun d _ ↦ ?_⟩
      · rw [hs₁, hs₂, Finset.map_empty]
      · simp only [hs₁, hs₂, Finset.empty_union]
        refine (DeucesWildHandEquiv.deucesWildHandPayout_eq ⟨?_, σ, ?_⟩).symm
        · rw [Finset.map_val, Multiset.map_map]
          exact (Multiset.map_congr rfl fun c _ ↦ hrank c).symm
        · ext ⟨su, rk⟩
          simp only [Finset.mem_filter, Finset.mem_map, Equiv.coe_toEmbedding,
            permuteSuitEmb_apply]
          constructor
          · rintro ⟨c₀, ⟨hc₀, hrk₀⟩, hEq⟩
            have hsnd : c₀.2 = rk := congrArg Prod.snd hEq
            exact ⟨⟨c₀, hc₀, (hnonDeuce c₀ hrk₀).trans hEq⟩, hsnd ▸ hrk₀⟩
          · rintro ⟨⟨c₀, hc₀, hEq⟩, hrk⟩
            have hsnd : (π c₀).2 = rk := congrArg Prod.snd hEq
            have hrk₀ : c₀.2 ≠ rankTwo := fun h0 ↦
              hrk (hsnd.symm.trans ((hrank c₀).trans h0))
            exact ⟨c₀, ⟨hc₀, hrk₀⟩, (hnonDeuce c₀ hrk₀).symm.trans hEq⟩
  have hDWInv := equivInvariant_of_cardPerm deucesWildHandEquivSetoid deucesWildHandPayout
    nonEquivJoBOrbitStrat hCardPermDW
  have hCondJ : IsCondIID (classSigma handEquivSetoid n)
      (vpReturn jacksOrBetterPayout nonEquivJoBOrbitStrat)
      (videoPokerMeasure nonEquivJoBOrbitStrat n) :=
    videoPoker_isCondIID_classSigma handEquivSetoid jacksOrBetterPayout nonEquivJoBOrbitStrat n
      hJoBInv.1 hJoBInv.2
  have hVarJ := vp_condIID_variance_sampleMean_one handEquivSetoid jacksOrBetterPayout
    nonEquivJoBOrbitStrat hn hCondJ
  have hCondD : IsCondIID (classSigma deucesWildHandEquivSetoid n)
      (vpReturn deucesWildHandPayout nonEquivJoBOrbitStrat)
      (videoPokerMeasure nonEquivJoBOrbitStrat n) :=
    videoPoker_isCondIID_classSigma deucesWildHandEquivSetoid deucesWildHandPayout
      nonEquivJoBOrbitStrat n hDWInv.1 hDWInv.2
  have hVarD := vp_condIID_variance_sampleMean_one deucesWildHandEquivSetoid deucesWildHandPayout
    nonEquivJoBOrbitStrat hn hCondD
  have hJobPos : 0 < jobMean ∧ 0 < jobVDeal ∧ jobVDeal < jobVar ∧
      jobVar = jobVDeal + jobVDraw := by
    refine ⟨?_, ?_, ?_, jobVar_eq_jobVDeal_add_jobVDraw⟩ <;>
      · simp only [jobMean_def, jobVDeal_def, jobVar_def]; norm_num
  have hDwPos : 0 < dwMean ∧ 0 < dwVDeal ∧ dwVDeal < dwVar ∧
      dwVar = dwVDeal + dwVDraw := by
    refine ⟨?_, ?_, ?_, dwVar_eq_dwVDeal_add_dwVDraw⟩ <;>
      · simp only [dwMean_def, dwVDeal_def, dwVar_def]; norm_num
  exact ⟨hSub, hNonEq, hMean41, hJoBInv.1, hJoBInv.2, hDWInv.1, hDWInv.2, hCondJ, hVarJ,
    hCondD, hVarD, hJobPos, hDwPos⟩

end NonVacuity

end Papers.arxiv_2409_03607
