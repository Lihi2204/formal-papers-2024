module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Kaja Gruntkowska, Alexander Tyurin, Peter
   Richtárik, "Improving the Worst-Case Bidirectional Communication Complexity for Nonconvex
   Distributed Optimization under Function Similarity", arXiv:2402.06412,
   https://arxiv.org/abs/2402.06412. Public domain dedication under CC0 1.0
   (https://creativecommons.org/publicdomain/zero/1.0/), provided without warranties (see
   https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications: formalized in
   Lean 4; no endorsement by the original authors is implied. See
   Papers/arxiv_2402_06412/README.md.
-/

public import Papers.arxiv_2402_06412.M3
public import Mathlib.Analysis.SpecialFunctions.Log.Basic

/-!
# Polyak–Łojasiewicz Convergence and Bidirectional Communication Complexity of `M3`

This module formalizes the Polyak–Łojasiewicz linear convergence theorem and bidirectional
communication complexity corollaries of `M3` (Appendix E Theorem E.7 and Corollaries E.8 and E.9),
together with a joint non-vacuity witness on a non-degenerate multi-worker quadratic instance, on
`EuclideanSpace ℝ (Fin d)` under standard Lean axioms.

## Main declarations

* `Papers.arxiv_2402_06412.thm_m3_pl_of_mul_le`, `Papers.arxiv_2402_06412.thm_m3_pl` —
  geometric contraction of `m3PLLyapunov` and expected suboptimality gap under the
  Polyak–Łojasiewicz condition (Theorem E.7).
* `Papers.arxiv_2402_06412.cor_m3_pl_perm_of_sq_le`,
  `Papers.arxiv_2402_06412.cor_m3_pl_perm` — logarithmic iteration complexity for `ℙ(0)` primal
  compressors (Corollary E.8).
* `Papers.arxiv_2402_06412.cor_m3_totalcomm_perm` — bidirectional communication complexity for
  `PermK` and independent `RandK` under the Polyak–Łojasiewicz condition (Corollary E.9).
* `Papers.arxiv_2402_06412.m3_main_theorems_nonvacuous` — joint non-vacuity witness on a
  non-degenerate 2-worker quadratic instance.

## Source correspondence

* `arXiv:2402.06412` (`neurips_2024.tex`): `\label{thm:m3_pl}`, `\label{cor:m3_totalcomm_perm}`.

## Formalization notes

None.
-/

public section

open MeasureTheory ProbabilityTheory
open scoped InnerProductSpace RealInnerProductSpace Matrix

namespace Papers.arxiv_2402_06412

/-! ### 1. Polyak–Łojasiewicz Convergence of `M3` (Theorem E.7, Corollaries E.8 & E.9) -/

private lemma m3Run_p_bounds {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {n d : ℕ}
    {pP pD : ℝ} {cP cD : ℕ → Ω → Bool} {C Q : ℕ → Fin n → Compressor Ω d}
    (hRand : IsM3Randomness P pP pD cP cD C Q) : (0 < pP ∧ pP ≤ 1) ∧ (0 < pD ∧ pD ≤ 1) := by
  rcases isM3Randomness_iff.mp hRand with ⟨_, _, _, _, _, _, _, _, _, hcoin, _, _⟩
  exact ⟨⟨(hcoin 0).1.pos, (hcoin 0).1.le_one⟩, ⟨(hcoin 0).2.pos, (hcoin 0).2.le_one⟩⟩

private lemma m3_pl_step_quad_nonneg {L A γ : ℝ} (hγ0 : 0 < γ)
    (hγ_mul : 1536 * A * γ ^ 2 + L * γ ≤ 1) : 0 ≤ 1 / (2 * γ) - L / 2 - 768 * γ * A :=
  (div_nonneg (sub_nonneg.mpr hγ_mul) (mul_pos two_pos hγ0).le).trans_eq
    (by field_simp [hγ0.ne']; ring)

private lemma m3_pl_wx_coeff_le {β pP : ℝ} (hβ0 : 0 < β) (hpP0 : 0 < pP) (L : ℝ) :
    2 * L ^ 2 + (8 * L ^ 2 / β) * (4 * pP * (1 + pP / β)) +
        (128 * L ^ 2 * (1 / pP + pP / β ^ 2)) * (1 - pP) ≤
      128 * L ^ 2 * (1 / pP + pP / β ^ 2) * (1 - pP / 2) := by
  rw [← sub_nonneg, show 128 * L ^ 2 * (1 / pP + pP / β ^ 2) * (1 - pP / 2) -
      (2 * L ^ 2 + (8 * L ^ 2 / β) * (4 * pP * (1 + pP / β)) +
        (128 * L ^ 2 * (1 / pP + pP / β ^ 2)) * (1 - pP)) =
      L ^ 2 * (46 + 16 * (1 - pP / β) ^ 2 + 16 * (pP / β) ^ 2) by
    field_simp [hβ0.ne', hpP0.ne']; ring]
  positivity

private lemma m3_pl_dx_coeff_le {β pP u : ℝ} (hβ0 : 0 < β) (hpP0 : 0 < pP) (hu : 0 ≤ u) (L : ℝ) :
    (8 * L ^ 2 / β) * (4 * (1 / β + u)) + (128 * L ^ 2 * (1 / pP + pP / β ^ 2)) * u ≤
      768 * (u / pP + (1 + u * pP) / β ^ 2) * L ^ 2 := by
  rw [← sub_nonneg, show 768 * (u / pP + (1 + u * pP) / β ^ 2) * L ^ 2 -
      ((8 * L ^ 2 / β) * (4 * (1 / β + u)) + (128 * L ^ 2 * (1 / pP + pP / β ^ 2)) * u) =
      L ^ 2 * (736 / β ^ 2 + 624 * (u / pP) + 624 * (u * pP / β ^ 2) +
        16 * (u / pP) * (1 - pP / β) ^ 2) by
    field_simp [hβ0.ne', hpP0.ne']; ring]
  positivity

private lemma m3_pl_lmax_poly_bounds {β pP ω_P : ℝ} (hβ0 : 0 < β) (hβ1 : β ≤ 1) (hpP0 : 0 < pP)
    (hωP : 0 ≤ ω_P) :
    8 * pP * β ^ 2 + 96 * pP * β + 96 * pP ^ 2 ≤ 192 * pP * (β + pP) ∧
      6 * ω_P * β ^ 2 + 6 * β ^ 2 + 96 + 480 * ω_P * β + 384 * ω_P * pP ≤
        768 * (1 + ω_P * pP + ω_P * β) :=
  let h1b : 0 ≤ 1 - β := sub_nonneg.mpr hβ1
  ⟨le_of_sub_nonneg <| by
      rw [show 192 * pP * (β + pP) - (8 * pP * β ^ 2 + 96 * pP * β + 96 * pP ^ 2) =
        8 * pP * β * (1 - β) + 88 * pP * β + 96 * pP ^ 2 by ring]; positivity,
   le_of_sub_nonneg <| by
      rw [show 768 * (1 + ω_P * pP + ω_P * β) - (6 * ω_P * β ^ 2 + 6 * β ^ 2 + 96 +
        480 * ω_P * β + 384 * ω_P * pP) = 666 + 6 * (1 - β) * (1 + β) +
        384 * ω_P * pP + 282 * ω_P * β + 6 * ω_P * β * (1 - β) by ring]; positivity⟩

private lemma m3_pl_lyapunov_combine_ineq {n : ℕ} (hn : (0 : ℝ) < n)
    {L μ γ β pP pD ω_P ω_D θ LA LB Lmax : ℝ} (hβ0 : 0 < β) (hβ1 : β ≤ 1) (hpP0 : 0 < pP)
    (hpD0 : 0 < pD) (hωP : 0 ≤ ω_P) (hωD : 0 ≤ ω_D) (hθ : 0 ≤ θ) (hγ0 : 0 < γ)
    (hγ_mul : 1536 * m3StepVarTerm n β pP pD ω_P ω_D θ LA LB Lmax * γ ^ 2 + L * γ ≤ 1)
    (hγμP : γ * μ ≤ pP / 2) (hγμD : γ * μ ≤ pD / 2) (hγμβ : γ * μ ≤ β / 4)
    {D D1 GX DX G G1 ZW_avg ZW1_avg ZW_sum ZW1_sum WX_avg WX1_avg WX_sum WX1_sum : ℝ}
    (hPL_ineq : 2 * μ * D ≤ GX)
    (hDX : 0 ≤ DX) (hG : 0 ≤ G) (hZW_avg : 0 ≤ ZW_avg) (hZW_sum : 0 ≤ ZW_sum)
    (hWX_avg : 0 ≤ WX_avg) (hWX_sum : 0 ≤ WX_sum)
    (hDelta : D1 ≤ D - (γ / 2) * GX - (1 / (2 * γ) - L / 2) * DX + γ * G +
      2 * γ * LA ^ 2 * (ZW_sum + WX_sum) + 2 * γ * LB ^ 2 * (ZW_avg + WX_avg))
    (hg : G1 ≤ (ω_D * Lmax ^ 2 / n) * (4 * pP * β ^ 2 * WX_sum + 3 * β ^ 2 * ZW_sum +
      3 * (ω_P + 1) * β ^ 2 * DX) + (1 - pD) * G)
    (hz_avg : ZW1_avg ≤ (1 - β / 2) * ZW_avg + 4 * (1 / β + θ) * DX +
      4 * pP * (1 + pP / β) * WX_avg)
    (hz_sum : ZW1_sum ≤ (1 - β / 2) * ZW_sum + 4 * (1 / β + ω_P) * DX +
      4 * pP * (1 + pP / β) * WX_sum)
    (hw_avg : WX1_avg ≤ (1 - pP) * WX_avg + (1 - pP) * θ * DX)
    (hw_sum : WX1_sum ≤ (1 - pP) * WX_sum + (1 - pP) * ω_P * DX) :
    let κ := 2 * γ / pD
    let η := 8 * γ * LB ^ 2 / β
    let ν := 8 * γ * LA ^ 2 / β + 24 * γ * ω_D * β * Lmax ^ 2 / (n * pD)
    let ρ := 128 * γ * LB ^ 2 * (1 / pP + pP / β ^ 2)
    let τ := 128 * γ * LA ^ 2 * (1 / pP + pP / β ^ 2) +
      384 * γ * ω_D * Lmax ^ 2 / (n * pD) * (β + pP)
    D1 + κ * G1 + η * ZW1_avg + ν * ZW1_sum + ρ * WX1_avg + τ * WX1_sum ≤
      (1 - γ * μ) * (D + κ * G + η * ZW_avg + ν * ZW_sum + ρ * WX_avg + τ * WX_sum) := by
  intro κ η ν ρ τ
  let cWXa := ρ * (1 - pP / 2) - (2 * γ * LB ^ 2 + η * (4 * pP * (1 + pP / β)) + ρ * (1 - pP))
  let cWXs := τ * (1 - pP / 2) - (2 * γ * LA ^ 2 + κ * (ω_D * Lmax ^ 2 / n * (4 * pP * β ^ 2)) +
    ν * (4 * pP * (1 + pP / β)) + τ * (1 - pP))
  let cDX := (1 / (2 * γ) - L / 2) - (κ * (ω_D * Lmax ^ 2 / n * (3 * (ω_P + 1) * β ^ 2)) +
    η * (4 * (1 / β + θ)) + ν * (4 * (1 / β + ω_P)) + ρ * ((1 - pP) * θ) + τ * ((1 - pP) * ω_P))
  obtain ⟨hm_wx, hm_dx⟩ := m3_pl_lmax_poly_bounds hβ0 hβ1 hpP0 hωP
  have hM0 : 0 ≤ γ * ω_D * Lmax ^ 2 / (n * pD) := by positivity
  have hcWXa : 0 ≤ cWXa := (mul_nonneg hγ0.le (sub_nonneg.mpr (m3_pl_wx_coeff_le hβ0 hpP0
    LB))).trans_eq (by dsimp only [cWXa, η, ρ]; ring)
  have hcWXs : 0 ≤ cWXs := (add_nonneg (mul_nonneg hγ0.le (sub_nonneg.mpr
    (m3_pl_wx_coeff_le hβ0 hpP0 LA))) (mul_nonneg hM0 (sub_nonneg.mpr hm_wx))).trans_eq
    (by dsimp only [cWXs, κ, ν, τ]; field_simp [hβ0.ne', hn.ne', hpD0.ne']; ring)
  have hcDX : 0 ≤ cDX := (add_nonneg (add_nonneg (add_nonneg (add_nonneg
    (m3_pl_step_quad_nonneg hγ0 hγ_mul) (mul_nonneg hγ0.le (sub_nonneg.mpr
      (m3_pl_dx_coeff_le hβ0 hpP0 hθ LB)))) (mul_nonneg hγ0.le (sub_nonneg.mpr
      (m3_pl_dx_coeff_le hβ0 hpP0 hωP LA)))) (mul_nonneg hM0 (sub_nonneg.mpr hm_dx)))
    (by positivity : 0 ≤ ρ * pP * θ + τ * pP * ω_P)).trans_eq (by
      rw [m3StepVarTerm_apply]; dsimp only [cDX, κ, η, ν, ρ, τ]
      field_simp [hβ0.ne', hn.ne', hpD0.ne', hpP0.ne', hγ0.ne']; ring)
  have hstep1 : D1 + κ * G1 + η * ZW1_avg + ν * ZW1_sum + ρ * WX1_avg + τ * WX1_sum ≤
      D - (γ / 2) * GX + κ * (1 - pD / 2) * G + η * (1 - β / 4) * ZW_avg +
        ν * (1 - β / 4) * ZW_sum + ρ * (1 - pP / 2) * WX_avg + τ * (1 - pP / 2) * WX_sum := by
    refine (add_le_add (add_le_add (add_le_add (add_le_add (add_le_add hDelta
      (mul_le_mul_of_nonneg_left hg (by positivity))) (mul_le_mul_of_nonneg_left hz_avg
      (by positivity))) (mul_le_mul_of_nonneg_left hz_sum (by positivity)))
      (mul_le_mul_of_nonneg_left
      hw_avg (by positivity))) (mul_le_mul_of_nonneg_left hw_sum (by positivity))).trans
      ((sub_le_self _ (add_nonneg (add_nonneg (mul_nonneg hcWXa hWX_avg) (mul_nonneg hcWXs hWX_sum))
        (mul_nonneg hcDX hDX))).trans_eq' ?_)
    dsimp only [cWXa, cWXs, cDX, κ, η, ν, ρ, τ]
    field_simp [hn.ne', hβ0.ne', hpD0.ne', hpP0.ne']; ring
  have hD_le : D - (γ / 2) * GX ≤ (1 - γ * μ) * D := by nlinarith only [hPL_ineq, hγ0]
  have hG_le : κ * (1 - pD / 2) * G ≤ (1 - γ * μ) * (κ * G) := by
    nlinarith only [hγμD, show 0 ≤ κ * G by positivity]
  have hZWa_le : η * (1 - β / 4) * ZW_avg ≤ (1 - γ * μ) * (η * ZW_avg) := by
    nlinarith only [hγμβ, show 0 ≤ η * ZW_avg by positivity]
  have hZWs_le : ν * (1 - β / 4) * ZW_sum ≤ (1 - γ * μ) * (ν * ZW_sum) := by
    nlinarith only [hγμβ, show 0 ≤ ν * ZW_sum by positivity]
  have hWXa_le : ρ * (1 - pP / 2) * WX_avg ≤ (1 - γ * μ) * (ρ * WX_avg) := by
    nlinarith only [hγμP, show 0 ≤ ρ * WX_avg by positivity]
  have hWXs_le : τ * (1 - pP / 2) * WX_sum ≤ (1 - γ * μ) * (τ * WX_sum) := by
    nlinarith only [hγμP, show 0 ≤ τ * WX_sum by positivity]
  linarith only [hstep1, hD_le, hG_le, hZWa_le, hZWs_le, hWXa_le, hWXs_le]

/-- Theorem E.7, product step-size form: geometric contraction of
`m3PLLyapunov` and expected suboptimality gap under `SatisfiesPLMin μ (avgObj f)`. -/
theorem thm_m3_pl_of_mul_le {Ω : Type*} [mΩ : MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {n d : ℕ} (hn : 0 < n) {L μ pP pD ω_P ω_D θ LA LB γ β : ℝ}
    {Li : Fin n → ℝ} {f : Fin n → EuclideanSpace ℝ (Fin d) → ℝ} {cP cD : ℕ → Ω → Bool}
    {C Q : ℕ → Fin n → Compressor Ω d} (hSmooth : IsSmooth L (avgObj f))
    (hPL : SatisfiesPLMin μ (avgObj f)) (hLi : IsLocalSmooth Li f)
    (hF : FunctionalInequality LA LB f) (hRand : IsM3Randomness P pP pD cP cD C Q)
    (hC : ∀ t i, IsUnbiasedCompressor P ω_P (C t i))
    (hCorr : ∀ t, IsCorrelatedCompressorFamily P θ (C t))
    (hQ : ∀ t i, IsUnbiasedCompressor P ω_D (Q t i))
    (hβ₀ : 0 < β) (hβ₁ : β ≤ 1) (hγ₀ : 0 < γ)
    (hγ₁ : 1536 * m3StepVarTerm n β pP pD ω_P ω_D θ LA LB (maxSmooth Li) * γ ^ 2 + L * γ ≤ 1)
    (hγP : γ ≤ pP / (2 * μ)) (hγD : γ ≤ pD / (2 * μ)) (hγβ : γ ≤ β / (4 * μ))
    (st0 : M3State n d) :
    let fStar := sInf (Set.range (avgObj f))
    (∀ t, Integrable (fun s ↦ avgObj f ((m3Run f γ β cP cD C Q st0 t s).x) - fStar) P ∧
      Integrable (fun s ↦ m3PLLyapunov f fStar γ β pP pD ω_D LA LB (maxSmooth Li)
        (m3Run f γ β cP cD C Q st0 t s)) P) ∧
    (∀ t, ∫ s, m3PLLyapunov f fStar γ β pP pD ω_D LA LB (maxSmooth Li)
        (m3Run f γ β cP cD C Q st0 (t + 1) s) ∂P ≤
      (1 - γ * μ) * ∫ s, m3PLLyapunov f fStar γ β pP pD ω_D LA LB (maxSmooth Li)
        (m3Run f γ β cP cD C Q st0 t s) ∂P) ∧
    (∀ T : ℕ,
      ∫ s, m3PLLyapunov f fStar γ β pP pD ω_D LA LB (maxSmooth Li)
        (m3Run f γ β cP cD C Q st0 T s) ∂P ≤
        (1 - γ * μ) ^ T * m3PLLyapunov f fStar γ β pP pD ω_D LA LB (maxSmooth Li) st0 ∧
      ∫ s, (avgObj f ((m3Run f γ β cP cD C Q st0 T s).x) - fStar) ∂P ≤
        (1 - γ * μ) ^ T * m3PLLyapunov f fStar γ β pP pD ω_D LA LB (maxSmooth Li) st0) := by
  intro fStar
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr hn
  obtain ⟨hBound, hPL_tau⟩ := hPL.isPolyakLojasiewicz_sInf
  change IsBoundedBelowBy fStar (avgObj f) at hBound
  change TauCeti.IsPolyakLojasiewicz μ fStar (avgObj f) (gradient (avgObj f)) at hPL_tau
  obtain ⟨⟨hpP0, hpP1⟩, ⟨hpD0, _⟩⟩ := m3Run_p_bounds hRand
  let st := m3Run f γ β cP cD C Q st0
  let Ψ := m3PLLyapunov f fStar γ β pP pD ω_D LA LB (maxSmooth Li)
  have hint_all : ∀ t, Integrable (fun s ↦ avgObj f ((st t s).x) - fStar) P ∧
      Integrable (fun s ↦ Ψ (st t s)) P := fun t ↦
    ⟨(m3Run_integrable_potential_terms hSmooth hBound hLi hRand hC hQ st0 t).2.2.1,
      (m3PLLyapunov_integrable_and_integral_eq hSmooth hBound hLi hRand hC hQ st0 t).1⟩
  have hγμP : γ * μ ≤ pP / 2 := by
    linarith [(le_div_iff₀ (mul_pos zero_lt_two hPL.pos)).mp hγP]
  have hγμD : γ * μ ≤ pD / 2 := by
    linarith [(le_div_iff₀ (mul_pos zero_lt_two hPL.pos)).mp hγD]
  have hγμβ : γ * μ ≤ β / 4 := by
    linarith [(le_div_iff₀ (mul_pos (by norm_num : (0 : ℝ) < 4) hPL.pos)).mp hγβ]
  have h1m_nn : 0 ≤ 1 - γ * μ := by linarith
  have hstep : ∀ t, ∫ s, Ψ (st (t + 1) s) ∂P ≤ (1 - γ * μ) * ∫ s, Ψ (st t s) ∂P := fun t ↦ by
    dsimp only [Ψ, st]
    rw [(m3PLLyapunov_integrable_and_integral_eq hSmooth hBound hLi hRand hC hQ st0 (t + 1)).2,
      (m3PLLyapunov_integrable_and_integral_eq hSmooth hBound hLi hRand hC hQ st0 t).2]
    have hDelta := m3_delta_one_step (β := β) hn hSmooth hBound hLi hF hRand hC hQ hγ₀ st0 t
    rw [Finset.sum_add_distrib, mul_add (n : ℝ)⁻¹] at hDelta
    obtain ⟨hz_i, hz_avg⟩ := lemma_m3_z_t hn hLi hRand hC hQ (hCorr t) hβ₀ hβ₁ st0
    have hz_sum : (n : ℝ)⁻¹ * ∑ i : Fin n, ∫ s, ‖(st (t + 1) s).z i - (st (t + 1) s).w i‖ ^ 2 ∂P ≤
        (1 - β / 2) * ((n : ℝ)⁻¹ * ∑ i : Fin n, ∫ s, ‖(st t s).z i - (st t s).w i‖ ^ 2 ∂P) +
          4 * (1 / β + ω_P) * ∫ s, ‖(st (t + 1) s).x - (st t s).x‖ ^ 2 ∂P +
          4 * pP * (1 + pP / β) *
            ((n : ℝ)⁻¹ * ∑ i : Fin n, ∫ s, ‖(st t s).w i - (st t s).x‖ ^ 2 ∂P) := by
      refine (mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun i _ ↦ hz_i i)
        (inv_nonneg.mpr hn_pos.le)).trans_eq ?_
      dsimp only [st]; simp only [Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_const,
        Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]; field_simp [hn_pos.ne']
    have hPL_int : 2 * μ * ∫ s, (avgObj f ((st t s).x) - fStar) ∂P ≤
        ∫ s, ‖gradient (avgObj f) ((st t s).x)‖ ^ 2 ∂P := by
      have hreg := m3Run_integrable_potential_terms (γ := γ) (β := β) hSmooth hBound hLi hRand hC hQ
        st0 t
      exact (integral_const_mul (2 * μ) _).symm ▸
        integral_mono (hreg.2.2.1.const_mul (2 * μ)) hreg.2.2.2.1
          fun s ↦ hPL_tau.two_mul_sub_le_norm_sq _
    have hsum_nn : ∀ (g : Fin n → Ω → EuclideanSpace ℝ (Fin d)),
        0 ≤ (n : ℝ)⁻¹ * ∑ i : Fin n, ∫ s, ‖g i s‖ ^ 2 ∂P := fun _ ↦
      mul_nonneg (inv_nonneg.mpr hn_pos.le)
        (Finset.sum_nonneg fun _ _ ↦ integral_nonneg fun _ ↦ sq_nonneg _)
    simpa only [mul_assoc, div_eq_mul_inv] using m3_pl_lyapunov_combine_ineq hn_pos hβ₀ hβ₁ hpP0
      hpD0 (hC t ⟨0, hn⟩).nonneg (hQ t ⟨0, hn⟩).nonneg (hCorr t).nonneg hγ₀ hγ₁ hγμP hγμD hγμβ
      hPL_int (integral_nonneg fun _ ↦ sq_nonneg _) (integral_nonneg fun _ ↦ sq_nonneg _)
      (integral_nonneg fun _ ↦ sq_nonneg _)
      (hsum_nn fun i s ↦ (st t s).z i - (st t s).w i)
      (integral_nonneg fun _ ↦ sq_nonneg _)
      (hsum_nn fun i s ↦ (st t s).w i - (st t s).x)
      hDelta (lemma_m3_g_t (γ := γ) (β := β) hLi hRand hC hQ st0 t) hz_avg hz_sum
      (m3_w_step_correlated hn hLi hRand hC hQ (hCorr t) st0)
      (m3_w_step_unbiased hn hLi hRand hC hQ st0 t)
  have hiter : ∀ T : ℕ, ∫ s, Ψ (st T s) ∂P ≤ (1 - γ * μ) ^ T * Ψ st0 := fun T ↦ by
    induction T with
    | zero => simp [st, m3Run_zero]
    | succ k ih => exact (hstep k).trans ((mul_le_mul_of_nonneg_left ih h1m_nn).trans_eq (by ring))
  exact ⟨hint_all, hstep, fun T ↦ ⟨hiter T, (integral_mono (hint_all T).1 (hint_all T).2 fun s ↦
    sub_le_m3PLLyapunov hγ₀.le hβ₀.le hpP0.le hpD0.le (hQ 0 ⟨0, hn⟩).nonneg _).trans (hiter T)⟩⟩

/-- Theorem E.7: Polyak–Łojasiewicz linear convergence of `M3` under
the explicit `\eqref{eq:m3_pl_step}` step-size bound. -/
theorem thm_m3_pl {Ω : Type*} [mΩ : MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {n d : ℕ} (hn : 0 < n) {L μ pP pD ω_P ω_D θ LA LB γ β : ℝ}
    {Li : Fin n → ℝ} {f : Fin n → EuclideanSpace ℝ (Fin d) → ℝ} {cP cD : ℕ → Ω → Bool}
    {C Q : ℕ → Fin n → Compressor Ω d} (hSmooth : IsSmooth L (avgObj f))
    (hPL : SatisfiesPLMin μ (avgObj f)) (hLi : IsLocalSmooth Li f)
    (hF : FunctionalInequality LA LB f) (hRand : IsM3Randomness P pP pD cP cD C Q)
    (hC : ∀ t i, IsUnbiasedCompressor P ω_P (C t i))
    (hCorr : ∀ t, IsCorrelatedCompressorFamily P θ (C t))
    (hQ : ∀ t i, IsUnbiasedCompressor P ω_D (Q t i))
    (hβ₀ : 0 < β) (hβ₁ : β ≤ 1) (hγ₀ : 0 < γ)
    (hγ₁ : γ ≤ min (1 / (L + Real.sqrt (1536 * m3StepVarTerm n β pP pD ω_P ω_D θ LA LB
      (maxSmooth Li)))) (min (pP / (2 * μ)) (min (pD / (2 * μ)) (β / (4 * μ)))))
    (st0 : M3State n d) :
    let fStar := sInf (Set.range (avgObj f))
    (∀ t, Integrable (fun s ↦ avgObj f ((m3Run f γ β cP cD C Q st0 t s).x) - fStar) P ∧
      Integrable (fun s ↦ m3PLLyapunov f fStar γ β pP pD ω_D LA LB (maxSmooth Li)
        (m3Run f γ β cP cD C Q st0 t s)) P) ∧
    (∀ t, ∫ s, m3PLLyapunov f fStar γ β pP pD ω_D LA LB (maxSmooth Li)
        (m3Run f γ β cP cD C Q st0 (t + 1) s) ∂P ≤
      (1 - γ * μ) * ∫ s, m3PLLyapunov f fStar γ β pP pD ω_D LA LB (maxSmooth Li)
        (m3Run f γ β cP cD C Q st0 t s) ∂P) ∧
    (∀ T : ℕ,
      ∫ s, m3PLLyapunov f fStar γ β pP pD ω_D LA LB (maxSmooth Li)
        (m3Run f γ β cP cD C Q st0 T s) ∂P ≤
        (1 - γ * μ) ^ T * m3PLLyapunov f fStar γ β pP pD ω_D LA LB (maxSmooth Li) st0 ∧
      ∫ s, (avgObj f ((m3Run f γ β cP cD C Q st0 T s).x) - fStar) ∂P ≤
        (1 - γ * μ) ^ T * m3PLLyapunov f fStar γ β pP pD ω_D LA LB (maxSmooth Li) st0) := by
  have hγ_step : γ ≤ 1 / (L + Real.sqrt (1536 * m3StepVarTerm n β pP pD ω_P ω_D θ LA LB
      (maxSmooth Li))) := hγ₁.trans (min_le_left _ _)
  have hγP : γ ≤ pP / (2 * μ) := (hγ₁.trans (min_le_right _ _)).trans (min_le_left _ _)
  have hγD : γ ≤ pD / (2 * μ) :=
    ((hγ₁.trans (min_le_right _ _)).trans (min_le_right _ _)).trans (min_le_left _ _)
  have hγβ : γ ≤ β / (4 * μ) :=
    ((hγ₁.trans (min_le_right _ _)).trans (min_le_right _ _)).trans (min_le_right _ _)
  obtain ⟨⟨hpP0, _⟩, ⟨hpD0, _⟩⟩ := m3Run_p_bounds hRand
  have hvar_nn : 0 ≤ 1536 * m3StepVarTerm n β pP pD ω_P ω_D θ LA LB (maxSmooth Li) :=
    mul_nonneg (by norm_num) (m3StepVarTerm_nonneg hβ₀.le hpP0.le hpD0.le
      (hC 0 ⟨0, hn⟩).nonneg (hQ 0 ⟨0, hn⟩).nonneg (hCorr 0).nonneg)
  have hden :
      0 < L + Real.sqrt (1536 * m3StepVarTerm n β pP pD ω_P ω_D θ LA LB (maxSmooth Li)) := by
    by_contra hle
    rw [le_antisymm (not_lt.mp hle) (add_nonneg hSmooth.nonneg (Real.sqrt_nonneg _)),
      div_zero] at hγ_step
    linarith
  exact thm_m3_pl_of_mul_le hn hSmooth hPL hLi hF hRand hC hCorr hQ hβ₀ hβ₁ hγ₀
    (lemma_step_size hvar_nn hSmooth.nonneg (by simpa only [add_comm L _] using hden) hγ₀.le
      (by simpa only [add_comm L _] using hγ_step)) hγP hγD hγβ st0

private lemma one_sub_pow_mul_le_eps {x Ψ0 ε : ℝ} {T : ℕ}
    (hx0 : 0 < x) (hx1 : x ≤ 1) (hΨ0 : 0 ≤ Ψ0) (hε : 0 < ε)
    (hT : Real.log (Ψ0 / ε) / x ≤ (T : ℝ)) : (1 - x) ^ T * Ψ0 ≤ ε := by
  rcases hΨ0.eq_or_lt with rfl | hΨ_pos
  · simpa using hε.le
  · have hpow : (1 - x) ^ T ≤ Real.exp (-x * (T : ℝ)) := by
      simpa [← Real.exp_nat_mul, mul_comm (T : ℝ) (-x)] using pow_le_pow_left₀
        (sub_nonneg.mpr hx1) (by linarith [Real.add_one_le_exp (-x)] : 1 - x ≤ Real.exp (-x)) T
    have h1 := (Real.log_le_iff_le_exp (div_pos hΨ_pos hε)).mp
      (((div_le_iff₀ hx0).mp hT).trans_eq (mul_comm (T : ℝ) x))
    have h3 := mul_le_mul_of_nonneg_left (((div_le_iff₀ hε).mp h1).trans_eq (mul_comm _ ε))
      (Real.exp_pos (-x * (T : ℝ))).le
    exact (mul_le_mul_of_nonneg_right hpow hΨ0).trans
      (h3.trans_eq (by rw [mul_left_comm, ← Real.exp_add]; simp))

private lemma m3_pl_inv_rate_le {n : ℕ} {μ ω_P ω_D B S c : ℝ}
    (hμ : 0 < μ) (hωP : 0 ≤ ω_P) (hωD : 0 ≤ ω_D) (hB : 0 < B) (hc : 4 ≤ c) (hBc : B ≤ c * S) :
    let β := m3Beta n ω_P ω_D
    let pP := 1 / (ω_P + 1)
    let pD := 1 / (ω_D + 1)
    let γ := min B⁻¹ (min (pP / (2 * μ)) (min (pD / (2 * μ)) (β / (4 * μ))))
    let M := max (S / μ) (max (ω_P + 1) (max (ω_D + 1)
      ((ω_D * ω_P * (ω_D + 1) / (n : ℝ)) ^ ((1 : ℝ) / 3))))
    0 < γ ∧ γ * μ ≤ 1 ∧ (γ * μ)⁻¹ ≤ c * M := by
  intro β pP pD γ M
  have hωP1 : 0 < ω_P + 1 := by linarith
  have hωD1 : 0 < ω_D + 1 := by linarith
  have hpP : 0 < pP := one_div_pos.mpr hωP1
  have hpD : 0 < pD := one_div_pos.mpr hωD1
  have hβ0 : 0 < β := m3Beta_pos n ω_P ω_D
  have hγ_pos : 0 < γ :=
    lt_min (inv_pos.mpr hB) (lt_min (div_pos hpP (by positivity))
      (lt_min (div_pos hpD (by positivity)) (div_pos hβ0 (by positivity))))
  have hγμ_le : γ * μ ≤ 1 := by
    have hγP : γ ≤ pP / (2 * μ) := (min_le_right _ _).trans (min_le_left _ _)
    have hmul : 2 * (γ * μ) ≤ pP :=
      ((le_div_iff₀ (mul_pos zero_lt_two hμ)).mp hγP).trans_eq' (by ring)
    have hpP_le1 : pP ≤ 1 := div_le_one_of_le₀ (by linarith) hωP1.le
    linarith only [hmul, hpP_le1]
  have hM_pos : 0 < M := lt_of_lt_of_le hωP1 ((le_max_left _ _).trans (le_max_right _ _))
  have hc_pos : 0 < c := by linarith
  have h1 : (c * M * μ)⁻¹ ≤ B⁻¹ := by
    refine inv_anti₀ hB (hBc.trans ?_)
    have hSM : S ≤ M * μ := (div_le_iff₀ hμ).mp (le_max_left (S / μ) _)
    nlinarith only [hSM, hc_pos]
  have h2 : (c * M * μ)⁻¹ ≤ pP / (2 * μ) := by
    have hM1 : ω_P + 1 ≤ M := (le_max_left _ _).trans (le_max_right _ _)
    rw [← one_div, div_le_div_iff₀ (by positivity) (mul_pos zero_lt_two hμ)]
    have hpm : pP * (ω_P + 1) = 1 := by dsimp only [pP]; field_simp [hωP1.ne']
    calc 1 * (2 * μ) ≤ c * μ := by nlinarith only [hc, hμ]
      _ = c * μ * (pP * (ω_P + 1)) := by rw [hpm, mul_one]
      _ = pP * (c * (ω_P + 1) * μ) := by ring
      _ ≤ pP * (c * M * μ) := mul_le_mul_of_nonneg_left
            (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hM1 hc_pos.le) hμ.le) hpP.le
  have h3 : (c * M * μ)⁻¹ ≤ pD / (2 * μ) := by
    have hM2 : ω_D + 1 ≤ M := ((le_max_left _ _).trans (le_max_right _ _)).trans (le_max_right _ _)
    rw [← one_div, div_le_div_iff₀ (by positivity) (mul_pos zero_lt_two hμ)]
    have hpm : pD * (ω_D + 1) = 1 := by dsimp only [pD]; field_simp [hωD1.ne']
    calc 1 * (2 * μ) ≤ c * μ := by nlinarith only [hc, hμ]
      _ = c * μ * (pD * (ω_D + 1)) := by rw [hpm, mul_one]
      _ = pD * (c * (ω_D + 1) * μ) := by ring
      _ ≤ pD * (c * M * μ) := mul_le_mul_of_nonneg_left
            (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hM2 hc_pos.le) hμ.le) hpD.le
  have h4 : (c * M * μ)⁻¹ ≤ β / (4 * μ) := by
    have hβ_inv_le : β⁻¹ ≤ M := by
      rw [m3Beta_inv_eq]
      exact max_le ((by linarith : (1 : ℝ) ≤ ω_P + 1).trans
          ((le_max_left _ _).trans (le_max_right _ _)))
        (((le_max_right _ _).trans (le_max_right _ _)).trans (le_max_right _ _))
    rw [← one_div, div_le_div_iff₀ (by positivity) (mul_pos (by norm_num : (0 : ℝ) < 4) hμ)]
    have hβm : β * β⁻¹ = 1 := mul_inv_cancel₀ hβ0.ne'
    calc 1 * (4 * μ) ≤ c * μ := by nlinarith only [hc, hμ]
      _ = c * μ * (β * β⁻¹) := by rw [hβm, mul_one]
      _ = β * (c * β⁻¹ * μ) := by ring
      _ ≤ β * (c * M * μ) := mul_le_mul_of_nonneg_left
            (mul_le_mul_of_nonneg_right
              (mul_le_mul_of_nonneg_left hβ_inv_le hc_pos.le) hμ.le) hβ0.le
  have hle_γ : (c * M * μ)⁻¹ ≤ γ := le_min h1 (le_min h2 (le_min h3 h4))
  have hinv_le : (γ * μ)⁻¹ ≤ c * M := by
    have hprod := mul_le_mul_of_nonneg_right hle_γ (by positivity : 0 ≤ c * M * μ)
    rw [inv_mul_cancel₀ (by positivity : c * M * μ ≠ 0)] at hprod
    rw [← one_div, div_le_iff₀ (mul_pos hγ_pos hμ)]
    linarith
  exact ⟨hγ_pos, hγμ_le, hinv_le⟩

private lemma m3_pl_log_ceil_bound {γ μ Ψ0 ε cM : ℝ} {T T0 : ℕ}
    (hγμ0 : 0 < γ * μ) (hγμ1 : γ * μ ≤ 1) (hΨ0 : 0 ≤ Ψ0) (hε : 0 < ε)
    (hinv : (γ * μ)⁻¹ ≤ cM) (hT0 : T0 = ⌈cM * Real.log (Ψ0 / ε)⌉₊) (hT : T0 ≤ T) :
    (1 - γ * μ) ^ T * Ψ0 ≤ ε := by
  refine one_sub_pow_mul_le_eps hγμ0 hγμ1 hΨ0 hε ?_
  rcases le_or_gt (Ψ0 / ε) 1 with hle1 | hgt1
  · have hlog_np : Real.log (Ψ0 / ε) ≤ 0 := by
      rcases eq_or_lt_of_le (div_nonneg hΨ0 hε.le) with h0 | hpos
      · rw [← h0, Real.log_zero]
      · exact Real.log_nonpos hpos.le hle1
    exact (div_nonpos_of_nonpos_of_nonneg hlog_np hγμ0.le).trans (Nat.cast_nonneg T)
  · rw [div_eq_inv_mul]
    exact (mul_le_mul_of_nonneg_right hinv (Real.log_pos hgt1).le).trans
      ((Nat.le_ceil _).trans (by rw [← hT0]; exact Nat.cast_le.mpr hT))

/-- Corollary E.8, literal-pair version on arbitrary `st0` under
`L ≤ maxSmooth Li` and `LA^2 + LB^2 ≤ maxSmooth Li ^ 2`. -/
theorem cor_m3_pl_perm_of_sq_le {Ω : Type*} [mΩ : MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {n d : ℕ} (hn : 0 < n) {L μ ω_P ω_D LA LB ε : ℝ}
    {Li : Fin n → ℝ} {f : Fin n → EuclideanSpace ℝ (Fin d) → ℝ} {cP cD : ℕ → Ω → Bool}
    {C Q : ℕ → Fin n → Compressor Ω d} (hSmooth : IsSmooth L (avgObj f))
    (hPL : SatisfiesPLMin μ (avgObj f)) (hLi : IsLocalSmooth Li f)
    (hF : FunctionalInequality LA LB f) (hL_le : L ≤ maxSmooth Li)
    (hsq : LA ^ 2 + LB ^ 2 ≤ maxSmooth Li ^ 2)
    (hRand : IsM3Randomness P (1 / (ω_P + 1)) (1 / (ω_D + 1)) cP cD C Q)
    (hC : ∀ t i, IsUnbiasedCompressor P ω_P (C t i))
    (hCorr : ∀ t, IsCorrelatedCompressorFamily P 0 (C t))
    (hQ : ∀ t i, IsUnbiasedCompressor P ω_D (Q t i))
    (hden : 0 < L + Real.sqrt (1536 * m3StepVarTerm n (m3Beta n ω_P ω_D) (1 / (ω_P + 1))
      (1 / (ω_D + 1)) ω_P ω_D 0 LA LB (maxSmooth Li)))
    (hε : 0 < ε) (st0 : M3State n d) :
    let fStar := sInf (Set.range (avgObj f))
    let β := m3Beta n ω_P ω_D
    let pP := 1 / (ω_P + 1)
    let pD := 1 / (ω_D + 1)
    let B := L + Real.sqrt (1536 * m3StepVarTerm n β pP pD ω_P ω_D 0 LA LB (maxSmooth Li))
    let γ := min B⁻¹ (min (pP / (2 * μ)) (min (pD / (2 * μ)) (β / (4 * μ))))
    let Ψ0 := m3PLLyapunov f fStar γ β pP pD ω_D LA LB (maxSmooth Li) st0
    let S := (1 + (ω_D * ω_P * (ω_D + 1) / (n : ℝ)) ^ ((1 : ℝ) / 3) +
      Real.sqrt (ω_D * (ω_D + 1) / (n : ℝ))) * maxSmooth Li + Real.sqrt (ω_P * (ω_P + 1)) * LA
    let M := max (S / μ) (max (ω_P + 1) (max (ω_D + 1)
      ((ω_D * ω_P * (ω_D + 1) / (n : ℝ)) ^ ((1 : ℝ) / 3))))
    let T0 := ⌈69 * M * Real.log (Ψ0 / ε)⌉₊
    0 < γ ∧ γ * μ ≤ 1 ∧ ∀ T : ℕ, T0 ≤ T →
      Integrable (fun s ↦ avgObj f ((m3Run f γ β cP cD C Q st0 T s).x) - fStar) P ∧
      ∫ s, (avgObj f ((m3Run f γ β cP cD C Q st0 T s).x) - fStar) ∂P ≤ ε := by
  intro fStar β pP pD B γ Ψ0 S M T0
  have hωP : 0 ≤ ω_P := (hC 0 ⟨0, hn⟩).nonneg
  have hωD : 0 ≤ ω_D := (hQ 0 ⟨0, hn⟩).nonneg
  have hS_eq : S = maxSmooth Li +
      (ω_D * ω_P * (ω_D + 1) / (n : ℝ)) ^ ((1 : ℝ) / 3) * maxSmooth Li +
      Real.sqrt (ω_D * (ω_D + 1) / (n : ℝ)) * maxSmooth Li +
      Real.sqrt (ω_P * (ω_P + 1)) * LA := by dsimp only [S]; ring
  have hS_nn : 0 ≤ S := by
    rw [hS_eq]; have := hLi.maxSmooth_nonneg; have := hF.nonneg_left; positivity
  have hvar := m3StepVarTerm_zero_le hn hωP hωD hF.nonneg_left hLi.maxSmooth_nonneg le_rfl le_rfl
    (by ring_nf; exact le_rfl) (by simpa only [one_mul] using hsq)
  have hmax3 : max (2 * (1 : ℝ) + 1) 1 = 3 := by norm_num
  rw [hmax3, ← hS_eq] at hvar
  have hB_le : B ≤ 69 * S := by
    have hsqrt : Real.sqrt (1536 * m3StepVarTerm n β pP pD ω_P ω_D 0 LA LB (maxSmooth Li)) ≤
        68 * S := by
      have h1 : 1536 * m3StepVarTerm n β pP pD ω_P ω_D 0 LA LB (maxSmooth Li) ≤ (68 * S) ^ 2 := by
        nlinarith [sq_nonneg S]
      exact (Real.sqrt_le_sqrt h1).trans_eq (Real.sqrt_sq (by positivity))
    have hL_S : L ≤ S := hL_le.trans (by
      rw [hS_eq]; have := hLi.maxSmooth_nonneg; have := hF.nonneg_left
      have h1 : 0 ≤ (ω_D * ω_P * (ω_D + 1) / (n : ℝ)) ^ ((1 : ℝ) / 3) * maxSmooth Li := by
        positivity
      have h2 : 0 ≤ Real.sqrt (ω_D * (ω_D + 1) / (n : ℝ)) * maxSmooth Li := by positivity
      have h3 : 0 ≤ Real.sqrt (ω_P * (ω_P + 1)) * LA := by positivity
      linarith)
    dsimp only [B]; linarith
  obtain ⟨hγ_pos, hγμ_le, hinv_le⟩ :=
    m3_pl_inv_rate_le (n := n) hPL.pos hωP hωD hden (by norm_num : (4 : ℝ) ≤ 69) hB_le
  have hpl := thm_m3_pl hn hSmooth hPL hLi hF hRand hC hCorr hQ
    (m3Beta_pos n ω_P ω_D) (m3Beta_le_one n ω_P ω_D) hγ_pos
    (by simp only [one_div]; exact le_rfl) st0
  have hΨ0_nn : 0 ≤ Ψ0 := m3PLLyapunov_nonneg hPL.isPolyakLojasiewicz_sInf.1 hγ_pos.le
    (m3Beta_pos n ω_P ω_D).le (one_div_pos.mpr (by linarith)).le
    (one_div_pos.mpr (by linarith)).le hωD st0
  exact ⟨hγ_pos, hγμ_le, fun T hT ↦ ⟨(hpl.1 T).1, (hpl.2.2 T).2.trans
    (m3_pl_log_ceil_bound (mul_pos hγ_pos hPL.pos) hγμ_le hΨ0_nn hε hinv_le rfl hT)⟩⟩

/-- Corollary E.8, unconditional version at canonical initialization
`m3InitState f x0` with no extra `L ≤ maxSmooth Li` or `LA^2 + LB^2 ≤ maxSmooth Li ^ 2`
hypotheses. -/
theorem cor_m3_pl_perm {Ω : Type*} [mΩ : MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {n d : ℕ} (hn : 0 < n) {μ ω_P ω_D LA LB ε : ℝ}
    {Li : Fin n → ℝ} {f : Fin n → EuclideanSpace ℝ (Fin d) → ℝ} {cP cD : ℕ → Ω → Bool}
    {C Q : ℕ → Fin n → Compressor Ω d} (hPL : SatisfiesPLMin μ (avgObj f))
    (hLi : IsLocalSmooth Li f) (hF : FunctionalInequality LA LB f)
    (hRand : IsM3Randomness P (1 / (ω_P + 1)) (1 / (ω_D + 1)) cP cD C Q)
    (hC : ∀ t i, IsUnbiasedCompressor P ω_P (C t i))
    (hCorr : ∀ t, IsCorrelatedCompressorFamily P 0 (C t))
    (hQ : ∀ t i, IsUnbiasedCompressor P ω_D (Q t i))
    (hLmax_pos : 0 < maxSmooth Li) (hε : 0 < ε) (x0 : EuclideanSpace ℝ (Fin d)) :
    let fStar := sInf (Set.range (avgObj f))
    let β := m3Beta n ω_P ω_D
    let pP := 1 / (ω_P + 1)
    let pD := 1 / (ω_D + 1)
    let LA' := Real.sqrt 2 * min LA (maxSmooth Li)
    let LB' := Real.sqrt 2 * maxSmooth Li
    let B := maxSmooth Li +
      Real.sqrt (1536 * m3StepVarTerm n β pP pD ω_P ω_D 0 LA' LB' (maxSmooth Li))
    let γ := min B⁻¹ (min (pP / (2 * μ)) (min (pD / (2 * μ)) (β / (4 * μ))))
    let Ψ0 := initGap (avgObj f) fStar x0
    let S := (1 + (ω_D * ω_P * (ω_D + 1) / (n : ℝ)) ^ ((1 : ℝ) / 3) +
      Real.sqrt (ω_D * (ω_D + 1) / (n : ℝ))) * maxSmooth Li + Real.sqrt (ω_P * (ω_P + 1)) * LA
    let M := max (S / μ) (max (ω_P + 1) (max (ω_D + 1)
      ((ω_D * ω_P * (ω_D + 1) / (n : ℝ)) ^ ((1 : ℝ) / 3))))
    let T0 := ⌈120 * M * Real.log (Ψ0 / ε)⌉₊
    0 < γ ∧ γ * μ ≤ 1 ∧ ∀ T : ℕ, T0 ≤ T →
      Integrable (fun s ↦ avgObj f ((m3Run f γ β cP cD C Q (m3InitState f x0) T s).x) - fStar) P ∧
      ∫ s, (avgObj f ((m3Run f γ β cP cD C Q (m3InitState f x0) T s).x) - fStar) ∂P ≤ ε := by
  intro fStar β pP pD LA' LB' B γ Ψ0 S M T0
  have hωP : 0 ≤ ω_P := (hC 0 ⟨0, hn⟩).nonneg
  have hωD : 0 ≤ ω_D := (hQ 0 ⟨0, hn⟩).nonneg
  have hden : 0 < B := add_pos_of_pos_of_nonneg hLmax_pos (Real.sqrt_nonneg _)
  have hF' := hF.tighten_with_isLocalSmooth hn hLi
  have hSmooth' := hLi.isSmooth_avgObj_maxSmooth
  have hsq2 : (Real.sqrt 2) ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  have hLA'_le : LA' ^ 2 ≤ 2 * LA ^ 2 := by
    dsimp only [LA']; rw [mul_pow, hsq2]
    exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (le_min hF.nonneg_left hLmax_pos.le)
      (min_le_left _ _) 2) zero_le_two
  have hsq' : LA' ^ 2 + LB' ^ 2 ≤ 4 * maxSmooth Li ^ 2 := by
    dsimp only [LA', LB']; rw [mul_pow, mul_pow, hsq2]
    have hmin_sq := pow_le_pow_left₀ (le_min hF.nonneg_left hLmax_pos.le) (min_le_right _ _) 2
    linarith
  have hS_eq : S = maxSmooth Li +
      (ω_D * ω_P * (ω_D + 1) / (n : ℝ)) ^ ((1 : ℝ) / 3) * maxSmooth Li +
      Real.sqrt (ω_D * (ω_D + 1) / (n : ℝ)) * maxSmooth Li +
      Real.sqrt (ω_P * (ω_P + 1)) * LA := by dsimp only [S]; ring
  have hS_nn : 0 ≤ S := by
    rw [hS_eq]; have := hF.nonneg_left; positivity
  have hvar := m3StepVarTerm_zero_le hn hωP hωD hF.nonneg_left hLmax_pos.le
    (by norm_num : (1 : ℝ) ≤ 4) (by norm_num : (1 : ℝ) ≤ 2) hLA'_le hsq'
  have hmax9 : max (2 * (4 : ℝ) + 1) 2 = 9 := by norm_num
  rw [hmax9, ← hS_eq] at hvar
  have hB_le : B ≤ 120 * S := by
    have hsqrt : Real.sqrt (1536 * m3StepVarTerm n β pP pD ω_P ω_D 0 LA' LB' (maxSmooth Li)) ≤
        118 * S := by
      have h1 : 1536 * m3StepVarTerm n β pP pD ω_P ω_D 0 LA' LB' (maxSmooth Li) ≤
          (118 * S) ^ 2 := by nlinarith [sq_nonneg S]
      exact (Real.sqrt_le_sqrt h1).trans_eq (Real.sqrt_sq (by positivity))
    have hL_S : maxSmooth Li ≤ S := by
      rw [hS_eq]; have := hF.nonneg_left
      have h1 : 0 ≤ (ω_D * ω_P * (ω_D + 1) / (n : ℝ)) ^ ((1 : ℝ) / 3) * maxSmooth Li := by
        positivity
      have h2 : 0 ≤ Real.sqrt (ω_D * (ω_D + 1) / (n : ℝ)) * maxSmooth Li := by positivity
      have h3 : 0 ≤ Real.sqrt (ω_P * (ω_P + 1)) * LA := by positivity
      linarith
    dsimp only [B]; linarith
  obtain ⟨hγ_pos, hγμ_le, hinv_le⟩ :=
    m3_pl_inv_rate_le (n := n) hPL.pos hωP hωD hden (by norm_num : (4 : ℝ) ≤ 120) hB_le
  have hγ_step : γ ≤ min (1 / B) (min (pP / (2 * μ)) (min (pD / (2 * μ)) (β / (4 * μ)))) :=
    le_of_eq (by rw [one_div])
  have hpl := thm_m3_pl hn hSmooth' hPL hLi hF' hRand hC hCorr hQ
    (m3Beta_pos n ω_P ω_D) (m3Beta_le_one n ω_P ω_D) hγ_pos hγ_step (m3InitState f x0)
  have hΨ0_nn : 0 ≤ Ψ0 := hPL.isPolyakLojasiewicz_sInf.1.initGap_nonneg x0
  refine ⟨hγ_pos, hγμ_le, fun T hT ↦ ⟨(hpl.1 T).1, ?_⟩⟩
  have hT_bound := (hpl.2.2 T).2
  rw [m3PLLyapunov_initState hn] at hT_bound
  exact hT_bound.trans
    (m3_pl_log_ceil_bound (mul_pos hγ_pos hPL.pos) hγμ_le hΨ0_nn hε hinv_le rfl hT)

/-- Corollary E.9: concrete `PermK` + independent `RandK`
(`K = q = d / n`, `p_P = p_D = 1 / n`) Polyak–Łojasiewicz convergence and bidirectional total
communication complexity `O((d * Lmax / (n^(1/3) * μ) + d * LA / μ + d) * log (Ψ0 / ε))`,
without extra `L ≤ Lmax` or `LA^2 + LB^2 ≤ Lmax^2` hypotheses. -/
theorem cor_m3_totalcomm_perm {n q d : ℕ} (hn : 0 < n) (hq : 0 < q) (hd : d = q * n)
    {μ LA LB ε : ℝ} {Li : Fin n → ℝ} {f : Fin n → EuclideanSpace ℝ (Fin d) → ℝ}
    (hPL : SatisfiesPLMin μ (avgObj f)) (hLi : IsLocalSmooth Li f)
    (hF : FunctionalInequality LA LB f) (hLmax_pos : 0 < maxSmooth Li) (hε : 0 < ε)
    (x0 : EuclideanSpace ℝ (Fin d)) :
    let fStar := sInf (Set.range (avgObj f))
    let ω := (n : ℝ) - 1
    let p := 1 / (n : ℝ)
    let β := m3Beta n ω ω
    let LA' := Real.sqrt 2 * min LA (maxSmooth Li)
    let LB' := Real.sqrt 2 * maxSmooth Li
    let B := maxSmooth Li +
      Real.sqrt (1536 * m3StepVarTerm n β p p ω ω 0 LA' LB' (maxSmooth Li))
    let γ := min B⁻¹ (min (p / (2 * μ)) (min (p / (2 * μ)) (β / (4 * μ))))
    let Ψ0 := initGap (avgObj f) fStar x0
    let S := (1 + (ω * ω * (ω + 1) / (n : ℝ)) ^ ((1 : ℝ) / 3) +
      Real.sqrt (ω * (ω + 1) / (n : ℝ))) * maxSmooth Li + Real.sqrt (ω * (ω + 1)) * LA
    let M := max (S / μ) (max (ω + 1) (max (ω + 1)
      ((ω * ω * (ω + 1) / (n : ℝ)) ^ ((1 : ℝ) / 3))))
    let T := max 1 ⌈120 * M * Real.log (Ψ0 / ε)⌉₊
    0 < γ ∧ γ * μ ≤ 1 ∧ 1 ≤ T ∧
      ∃ (Ω : Type) (_ : MeasurableSpace Ω) (P : Measure Ω) (_ : IsProbabilityMeasure P)
        (cP cD : ℕ → Ω → Bool) (C Q : ℕ → Fin n → Compressor Ω d),
        IsM3Randomness P p p cP cD C Q ∧
        (∀ t i, IsUnbiasedCompressor P ω (C t i)) ∧
        (∀ t, IsCorrelatedCompressorFamily P 0 (C t)) ∧
        (∀ t i, IsSparseCompressor q (C t i)) ∧
        (∀ t s, HasExactAvg (fun i ↦ C t i s)) ∧
        (∀ t i, IsUnbiasedCompressor P ω (Q t i)) ∧
        (∀ t, AreIndependentCompressors P (Q t)) ∧
        (∀ t i, IsSparseCompressor q (Q t i)) ∧
        Integrable (fun s ↦ avgObj f ((m3Run f γ β cP cD C Q (m3InitState f x0) T s).x) - fStar) P ∧
        ∫ s, (avgObj f ((m3Run f γ β cP cD C Q (m3InitState f x0) T s).x) - fStar) ∂P ≤ ε ∧
        (∀ i : Fin n,
          Integrable
              (fun s ↦ (m3TotalCommCoords f γ β cP cD C Q (m3InitState f x0) T i s : ℝ)) P ∧
            ∫ s, (m3TotalCommCoords f γ β cP cD C Q (m3InitState f x0) T i s : ℝ) ∂P ≤
              commCost (bernoulliSparsifierCoords p d q) T +
                commCost (bernoulliSparsifierCoords p d q) T) ∧
        commCost (bernoulliSparsifierCoords p d q) T +
            commCost (bernoulliSparsifierCoords p d q) T ≤
          1440 * (((d : ℝ) * maxSmooth Li / ((n : ℝ) ^ ((1 : ℝ) / 3) * μ) +
              (d : ℝ) * LA / μ + (d : ℝ)) * max 0 (Real.log (Ψ0 / ε))) +
            4 * (d : ℝ) / (n : ℝ) := by
  intro fStar ω p β LA' LB' B γ Ψ0 S M T
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr hn
  have hn1 : (1 : ℝ) ≤ n := by exact_mod_cast hn
  have hω_nn : 0 ≤ ω := sub_nonneg.mpr hn1
  have hω1 : ω + 1 = (n : ℝ) := by dsimp only [ω]; ring
  have hp_eq : p = 1 / (ω + 1) := by dsimp only [p]; rw [hω1]
  have hp0 : 0 < p := one_div_pos.mpr hn_pos
  have hp1 : p ≤ 1 := div_le_one_of_le₀ hn1 hn_pos.le
  obtain ⟨Ω, mΩ, P, hP, cP, cD, C, Q, hRand, hC, hCorr, hSpC, hAvgC, hQ, hInd, hSpQ⟩ :=
    permK_randK_m3_probSpace_exists hn hq hd hp0 hp1 hp0 hp1
  obtain ⟨hγ_pos, hγμ_le, hconv⟩ :=
    cor_m3_pl_perm hn hPL hLi hF (hp_eq ▸ hRand) hC hCorr hQ hLmax_pos hε x0
  have hγ_eq : min ((maxSmooth Li + Real.sqrt (1536 * m3StepVarTerm n β (1 / (ω + 1))
      (1 / (ω + 1)) ω ω 0 LA' LB' (maxSmooth Li)))⁻¹) (min ((1 / (ω + 1)) / (2 * μ))
      (min ((1 / (ω + 1)) / (2 * μ)) (β / (4 * μ)))) = γ := by simp only [γ, B, ← hp_eq]
  rw [hγ_eq] at hγ_pos hγμ_le hconv
  obtain ⟨hint_T, hbound_T⟩ := hconv T (le_max_right 1 _)
  have hM_nn : 0 ≤ M := (by rw [hω1]; exact hn_pos.le : 0 ≤ ω + 1).trans
    ((le_max_left _ _).trans (le_max_right _ _))
  have hT_le1 : (T : ℝ) ≤ 120 * M * max 0 (Real.log (Ψ0 / ε)) + 1 := by
    have hc : (⌈120 * M * Real.log (Ψ0 / ε)⌉₊ : ℝ) ≤
        120 * M * max 0 (Real.log (Ψ0 / ε)) + 1 := by
      rcases le_or_gt (120 * M * Real.log (Ψ0 / ε)) 0 with h0 | h0
      · rw [Nat.ceil_eq_zero.mpr h0, Nat.cast_zero]; positivity
      · exact (Nat.ceil_lt_add_one h0.le).le.trans (add_le_add (mul_le_mul_of_nonneg_left
          (le_max_right _ _) (by positivity)) le_rfl)
    rw [show (T : ℝ) = max (1 : ℝ) (⌈120 * M * Real.log (Ψ0 / ε)⌉₊ : ℝ) by simp [T]]
    have h120M : 0 ≤ 120 * M := mul_nonneg (by norm_num) hM_nn
    exact max_le (by linarith [mul_nonneg h120M (le_max_left 0 (Real.log (Ψ0 / ε)))]) hc
  have hS_le : S ≤ 3 * ((n : ℝ) ^ ((2 : ℝ) / 3) * maxSmooth Li + (n : ℝ) * LA) := by
    have h := permK_randK_S_bound hn hF.nonneg_left hLmax_pos.le
    dsimp only [S, ω] at h ⊢; linarith
  have ha13_le : (ω * ω * (ω + 1) / (n : ℝ)) ^ ((1 : ℝ) / 3) ≤ (n : ℝ) := by
    rw [hω1, mul_div_cancel_right₀ _ hn_pos.ne']
    have hsq : ω * ω ≤ (n : ℝ) ^ (2 : ℝ) := by
      rw [Real.rpow_two]; dsimp only [ω]; nlinarith
    exact ((Real.rpow_le_rpow (mul_nonneg hω_nn hω_nn) hsq (by norm_num)).trans_eq
      (by rw [← Real.rpow_mul hn_pos.le]; norm_num)).trans
      ((Real.rpow_le_rpow_of_exponent_le hn1 (by norm_num : (2 : ℝ) / 3 ≤ 1)).trans_eq
        (Real.rpow_one _))
  have hM_le :
      M ≤ 3 * ((n : ℝ) ^ ((2 : ℝ) / 3) * maxSmooth Li / μ + (n : ℝ) * LA / μ + (n : ℝ)) := by
    have hμ_pos : 0 < μ := hPL.pos
    have h1 : S / μ ≤ 3 * ((n : ℝ) ^ ((2 : ℝ) / 3) * maxSmooth Li / μ + (n : ℝ) * LA / μ) := by
      have := div_le_div_of_nonneg_right hS_le hμ_pos.le
      linarith [show 3 * ((n : ℝ) ^ ((2 : ℝ) / 3) * maxSmooth Li + (n : ℝ) * LA) / μ =
        3 * ((n : ℝ) ^ ((2 : ℝ) / 3) * maxSmooth Li / μ + (n : ℝ) * LA / μ) by ring]
    have hnn1 : 0 ≤ (n : ℝ) ^ ((2 : ℝ) / 3) * maxSmooth Li / μ := by positivity
    have hnn2 : 0 ≤ (n : ℝ) * LA / μ := by have := hF.nonneg_left; positivity
    have ha13' : (ω * ω * (n : ℝ) / (n : ℝ)) ^ ((1 : ℝ) / 3) ≤ (n : ℝ) := hω1 ▸ ha13_le
    dsimp only [M]; rw [hω1]
    exact max_le (by linarith) (max_le (by linarith) (max_le (by linarith) (by linarith)))
  have hq_le : (q : ℝ) ≤ (d : ℝ) / (n : ℝ) := by
    rw [(by exact_mod_cast hd : (d : ℝ) = (q : ℝ) * (n : ℝ)), mul_div_cancel_right₀ _ hn_pos.ne']
  have hcomm_one := bernoulliSparsifierCoords_le_two_mul_div hn rfl hq_le
  have hpow_mul : (n : ℝ) ^ ((2 : ℝ) / 3) * (n : ℝ) ^ ((1 : ℝ) / 3) = (n : ℝ) := by
    rw [← Real.rpow_add hn_pos]; norm_num
  have hpow_pos : 0 < (n : ℝ) ^ ((1 : ℝ) / 3) := Real.rpow_pos_of_pos hn_pos _
  have hdiv : (d : ℝ) / (n : ℝ) * (n : ℝ) ^ ((2 : ℝ) / 3) = (d : ℝ) / (n : ℝ) ^ ((1 : ℝ) / 3) := by
    rw [div_mul_eq_mul_div, div_eq_div_iff hn_pos.ne' hpow_pos.ne']
    calc (d : ℝ) * (n : ℝ) ^ ((2 : ℝ) / 3) * (n : ℝ) ^ ((1 : ℝ) / 3)
        = (d : ℝ) * ((n : ℝ) ^ ((2 : ℝ) / 3) * (n : ℝ) ^ ((1 : ℝ) / 3)) := by ring
      _ = (d : ℝ) * (n : ℝ) := by rw [hpow_mul]
  have hT_le2 : (T : ℝ) ≤ 360 * (((n : ℝ) ^ ((2 : ℝ) / 3) * maxSmooth Li / μ +
      (n : ℝ) * LA / μ + (n : ℝ)) * max 0 (Real.log (Ψ0 / ε))) + 1 := by
    have hmul := mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left hM_le (by norm_num : (0 : ℝ) ≤ 120))
      (le_max_left 0 (Real.log (Ψ0 / ε)))
    linarith
  have hcomm : commCost (bernoulliSparsifierCoords p d q) T +
      commCost (bernoulliSparsifierCoords p d q) T ≤
      1440 * (((d : ℝ) * maxSmooth Li / ((n : ℝ) ^ ((1 : ℝ) / 3) * μ) +
        (d : ℝ) * LA / μ + (d : ℝ)) * max 0 (Real.log (Ψ0 / ε))) + 4 * (d : ℝ) / (n : ℝ) := by
    rw [commCost_apply]
    have h1 : bernoulliSparsifierCoords p d q * (T : ℝ) +
        bernoulliSparsifierCoords p d q * (T : ℝ) ≤ 4 * (d : ℝ) / (n : ℝ) * (T : ℝ) := by
      have h1' := mul_le_mul_of_nonneg_right hcomm_one (Nat.cast_nonneg T)
      have h2' : 2 * (2 * (d : ℝ) / (n : ℝ) * (T : ℝ)) = 4 * (d : ℝ) / (n : ℝ) * (T : ℝ) := by ring
      dsimp only [p]; linarith
    refine (h1.trans (mul_le_mul_of_nonneg_left hT_le2 (by positivity))).trans_eq ?_
    have hμ_ne : μ ≠ 0 := hPL.pos.ne'
    calc 4 * (d : ℝ) / (n : ℝ) * (360 * (((n : ℝ) ^ ((2 : ℝ) / 3) * maxSmooth Li / μ +
            (n : ℝ) * LA / μ + (n : ℝ)) * max 0 (Real.log (Ψ0 / ε))) + 1)
        = 1440 * ((((d : ℝ) / (n : ℝ) * (n : ℝ) ^ ((2 : ℝ) / 3)) * maxSmooth Li / μ +
            ((d : ℝ) / (n : ℝ) * (n : ℝ)) * LA / μ + (d : ℝ) / (n : ℝ) * (n : ℝ)) *
            max 0 (Real.log (Ψ0 / ε))) + 4 * (d : ℝ) / (n : ℝ) := by ring
      _ = 1440 * (((d : ℝ) * maxSmooth Li / ((n : ℝ) ^ ((1 : ℝ) / 3) * μ) +
            (d : ℝ) * LA / μ + (d : ℝ)) * max 0 (Real.log (Ψ0 / ε))) +
          4 * (d : ℝ) / (n : ℝ) := by
        rw [hdiv, div_mul_cancel₀ _ hn_pos.ne']
        field_simp [hpow_pos.ne', hμ_ne]
  exact ⟨hγ_pos, hγμ_le, le_max_left 1 _, Ω, mΩ, P, hP, cP, cD, C, Q, hRand, hC, hCorr,
    hSpC, hAvgC, hQ, hInd, hSpQ, hint_T, hbound_T,
    fun i ↦ integral_m3TotalCommCoords_le hRand hSpC hSpQ (m3InitState f x0) T i, hcomm⟩

/-! ### 2. Joint Non-Vacuity Witness -/

/-- Joint non-vacuity witness on a non-degenerate 2-worker, 2-dimensional heterogeneous quadratic
instance (`n = 2`, `q = 1`, `d = 2`, `A_0 = I ≠ 3I = A_1`, `L = 2`, `μ = 2`, `LA = √2`,
`LB = 2√2`, `x0 = e_0 ≠ 0`, `ε = 1 / 2`) simultaneously verifying all hypotheses of
`thm_marinap_gen_m`, `cor_m3_total_comm`, and `cor_m3_totalcomm_perm`. -/
theorem m3_main_theorems_nonvacuous :
    ∃ (Li : Fin 2 → ℝ) (f : Fin 2 → EuclideanSpace ℝ (Fin 2) → ℝ)
      (x0 : EuclideanSpace ℝ (Fin 2)) (L fStar μ LA LB ε : ℝ),
      f 0 ≠ f 1 ∧ x0 ≠ 0 ∧ 0 < L ∧ 0 < μ ∧ 0 < LA ∧ 0 < LB ∧ 0 < maxSmooth Li ∧ 0 < ε ∧
      IsSmooth L (avgObj f) ∧ IsBoundedBelowBy fStar (avgObj f) ∧
      SatisfiesPLMin μ (avgObj f) ∧ IsLocalSmooth Li f ∧ FunctionalInequality LA LB f ∧
      L ≤ maxSmooth Li ∧ LB ≤ Real.sqrt 2 * maxSmooth Li ∧
      0 < initGap (avgObj f) fStar x0 := by
  let Li : Fin 2 → ℝ := ![1, 3]
  let A : Fin 2 → Matrix (Fin 2) (Fin 2) ℝ := fun i ↦ Li i • (1 : Matrix (Fin 2) (Fin 2) ℝ)
  let A_avg : Matrix (Fin 2) (Fin 2) ℝ := (2 : ℝ) • (1 : Matrix (Fin 2) (Fin 2) ℝ)
  let f : Fin 2 → EuclideanSpace ℝ (Fin 2) → ℝ := fun i ↦ quadObj (A i) 0 0
  let x0 : EuclideanSpace ℝ (Fin 2) := EuclideanSpace.single 0 (1 : ℝ)
  have hLi_nn : ∀ i : Fin 2, 0 ≤ Li i := fun i ↦ by fin_cases i <;> norm_num [Li]
  have hL_avg : (2 : ℝ) = ((2 : ℕ) : ℝ)⁻¹ * ∑ i : Fin 2, Li i := by
    rw [Fin.sum_univ_two]; norm_num [Li]
  have hA_avg : A_avg = ((2 : ℕ) : ℝ)⁻¹ • ∑ i : Fin 2, A i := by
    rw [Fin.sum_univ_two]; ext r c; fin_cases r <;> fin_cases c <;>
      simp [A_avg, A, Li] <;> norm_num
  have hsymm : ∀ i : Fin 2, (A i).IsSymm := fun i ↦ Matrix.isSymm_one.smul (Li i)
  have hAavg_symm : A_avg.IsSymm := Matrix.isSymm_one.smul (2 : ℝ)
  have hmaxLi : maxSmooth Li = 3 := by
    refine le_antisymm ((maxSmooth_le_iff (by norm_num)).mpr fun i ↦ by
      fin_cases i <;> norm_num [Li]) ?_
    simpa [Li] using le_maxSmooth Li 1
  have hmaxDiff : maxSmooth (fun i : Fin 2 ↦ |Li i - 2|) = 1 := by
    refine le_antisymm ((maxSmooth_le_iff (by norm_num)).mpr fun i ↦ by
      fin_cases i <;> norm_num [Li]) ?_
    have h0 := le_maxSmooth (fun i : Fin 2 ↦ |Li i - 2|) 0
    norm_num [Li] at h0; exact h0
  have havg_eq : avgObj f = quadObj A_avg 0 0 := by
    simpa [Finset.sum_const_zero, smul_zero] using avgObj_quadObj (b := fun _ ↦ 0) (c := fun _ ↦ 0)
      hA_avg (fun _ ↦ rfl)
  have hquad_val : ∀ x : EuclideanSpace ℝ (Fin 2), quadObj A_avg 0 0 x = ‖x‖ ^ 2 := fun x ↦ by
    rw [quadObj_apply]
    have hclm : Matrix.toEuclideanCLM (𝕜 := ℝ) A_avg x = (2 : ℝ) • x := by
      ext j; simp [A_avg, Matrix.toEuclideanCLM]
    rw [hclm, inner_smul_right, real_inner_self_eq_norm_sq, inner_zero_left, add_zero, add_zero]
    ring
  have hquad_grad : ∀ x : EuclideanSpace ℝ (Fin 2), gradient (quadObj A_avg 0 0) x = (2 : ℝ) • x :=
    fun x ↦ by
      rw [gradient_quadObj hAavg_symm 0 0 x, add_zero]
      ext j; simp [A_avg, Matrix.toEuclideanCLM]
  have hSmooth : IsSmooth 2 (avgObj f) := by
    have h := isSmooth_avgObj_quadObj hsymm hA_avg (b := fun _ ↦ 0) (c := fun _ ↦ 0) (fun _ ↦ rfl)
    rw [norm_toEuclideanCLM_smul_one (by norm_num) (2 : ℝ), abs_of_pos (by norm_num)] at h
    exact h
  have hBound : IsBoundedBelowBy 0 (avgObj f) := isBoundedBelowBy_iff.mpr fun x ↦ by
    rw [havg_eq, hquad_val]; positivity
  have hPL : SatisfiesPLMin 2 (avgObj f) := satisfiesPLMin_iff.mpr ⟨by norm_num, fun x ↦ by
    refine ⟨0, fun y _ ↦ ?_, ?_⟩
    · change avgObj f 0 ≤ avgObj f y
      rw [havg_eq, hquad_val, hquad_val, norm_zero, zero_pow two_ne_zero]; positivity
    · rw [havg_eq, hquad_val, hquad_val, hquad_grad, norm_zero, zero_pow two_ne_zero, sub_zero,
        norm_smul, Real.norm_of_nonneg (by norm_num), mul_pow]
      ring_nf; exact le_rfl⟩
  have hLocal : IsLocalSmooth Li f := isLocalSmooth_iff.mpr fun i ↦ by
    have h := isSmooth_quadObj (hsymm i) (0 : EuclideanSpace ℝ (Fin 2)) 0
    rw [show ‖Matrix.toEuclideanCLM (𝕜 := ℝ) (A i)‖ = Li i by
      rw [norm_toEuclideanCLM_smul_one (by norm_num) (Li i), abs_of_nonneg (hLi_nn i)]] at h
    exact h
  have hF : FunctionalInequality (Real.sqrt 2) (Real.sqrt 2 * 2) f := by
    have h := theorem_gen_quad_smul_one (d := 2) (by norm_num) hLi_nn (fun _ ↦ rfl) hL_avg hA_avg
      (b := fun _ ↦ 0) (c := fun _ ↦ 0) (fun _ ↦ rfl)
    rw [hmaxDiff, mul_one] at h; exact h
  have hf_ne : f 0 ≠ f 1 := fun heq ↦ by
    have hval := congrArg (fun g ↦ g x0) heq
    have hx0_norm : ‖x0‖ = 1 := by simp [x0, PiLp.norm_single]
    have h0 : f 0 x0 = (1 / 2 : ℝ) := by
      simp only [f, A, Li, Matrix.cons_val_zero, one_smul, quadObj_apply, inner_zero_left, add_zero]
      have hclm : Matrix.toEuclideanCLM (𝕜 := ℝ) (1 : Matrix (Fin 2) (Fin 2) ℝ) x0 = x0 := by
        ext j; simp [Matrix.toEuclideanCLM]
      rw [hclm, real_inner_self_eq_norm_sq, hx0_norm]; norm_num
    have h1 : f 1 x0 = (3 / 2 : ℝ) := by
      simp only [f, A, Li, Matrix.cons_val_one, Matrix.cons_val_zero, quadObj_apply,
        inner_zero_left, add_zero]
      have hclm : Matrix.toEuclideanCLM (𝕜 := ℝ)
          ((3 : ℝ) • (1 : Matrix (Fin 2) (Fin 2) ℝ)) x0 = (3 : ℝ) • x0 := by
        ext j; simp [Matrix.toEuclideanCLM]
      rw [hclm, inner_smul_right, real_inner_self_eq_norm_sq, hx0_norm]; norm_num
    linarith
  have hx0_ne : x0 ≠ 0 := fun h ↦ by
    have := congrArg (fun v : EuclideanSpace ℝ (Fin 2) ↦ v 0) h
    simp [x0] at this
  have hgap : 0 < initGap (avgObj f) 0 x0 := by
    rw [initGap_apply, havg_eq, hquad_val, sub_zero]
    have : ‖x0‖ = 1 := by simp [x0, PiLp.norm_single]
    rw [this]; norm_num
  exact ⟨Li, f, x0, 2, 0, 2, Real.sqrt 2, Real.sqrt 2 * 2, 1 / 2,
    hf_ne, hx0_ne, by norm_num, by norm_num, Real.sqrt_pos.mpr (by norm_num),
    by positivity, by rw [hmaxLi]; norm_num, by norm_num,
    hSmooth, hBound, hPL, hLocal, hF, by rw [hmaxLi]; norm_num,
    by rw [hmaxLi]; nlinarith [Real.sqrt_pos.mpr (by norm_num : (0 : ℝ) < 2)], hgap⟩

end Papers.arxiv_2402_06412
