module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Zhonghua Li, Shengbo Zhao, "Omega Theorems
   for Logarithmic Derivatives of Zeta and L-functions Near the 1-line", arXiv:2404.17250,
   https://arxiv.org/abs/2404.17250. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2404_17250.ApproxLogDerivDirichlet
public import Papers.arxiv_2404_17250.DirichletPolylogZeroDensity
public import Papers.arxiv_2404_17250.DirichletResonatorMoments
public import Papers.arxiv_2404_17250.ZetaNearOneOmega

import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics

/-!
# Omega Theorems for `-L'/L` Near the `1`-Line

This module completes the formalization of Section 5 of Zhonghua Li and
Shengbo Zhao, *Omega Theorems for Logarithmic Derivatives of Zeta and $L$-Functions Near the
$1$-Line* (`arXiv:2404.17250v1`), proving Theorem 1.3 unconditionally under
standard Lean axioms.

## Main declarations

- **Theorem 1.3**:
  - `exists_neg_re_logDeriv_LFunction_ge_near_one`: for every `A > 0`, there exist `C > 0` and
    `q₀ ≥ 3` such that for every prime `q ≥ q₀`, there exists a nonprincipal Dirichlet character
    `χ` modulo `q` with
    `-Re(L'/L(σ_A(q), χ)) ≥ ((e^A - 1)/A) log_2 q - C * (log_2 q / log_3 q)`.
  - `sup'_neg_re_logDeriv_LFunction_ge_near_one`: maximum form over nonprincipal characters
    `χ ∈ nonprincipalFinset q`.
  - `sup'_norm_logDeriv_LFunction_ge_near_one`: modulus maximum form over
    `χ ∈ nonprincipalFinset q`.

## Source correspondence

- `PNMLB.tex` (`arXiv:2404.17250v1`):
  - Theorem 1.3 (`\label{thm3}`, lines 206–213) and Section 5 (`\label{proofthm3}`, lines
    536–642, equations `\eqref{finalq1}`, `\eqref{meas bad setq}`, `\eqref{Rchi}`,
    `\eqref{finalq2}`, `\eqref{S2S1starS2S1}`, `\eqref{kappa3}`, `\eqref{finalq4}`,
    `\eqref{finalq5}`, `\eqref{finalq6}`).

## Formalization Notes

None in this module (the resonator weight repair from Sections 3 and 5 is inherited from
`Resonator`).
-/

public section

open Complex Real Filter Set Finset
open scoped Topology ArithmeticFunction

namespace Papers.arxiv_2404_17250

/-! ### 1. Zero-Free Rectangle Error Control -/

/-- Elementary `Y ^ 2` bound for `‖truncVonMangoldtTwistSum χ Y σ t‖` when `3 ≤ Y` and `0 ≤ σ`. -/
theorem norm_truncVonMangoldtTwistSum_le_sq {q : ℕ} (χ : DirichletCharacter ℂ q)
    {Y σ : ℝ} (hY : 3 ≤ Y) (hσ : 0 ≤ σ) (t : ℝ) :
    ‖truncVonMangoldtTwistSum χ Y σ t‖ ≤ Y ^ 2 := by
  have hY_pos : 0 < Y := by linarith
  refine (norm_truncVonMangoldtTwistSum_le χ Y σ t).trans ?_
  have hterm : ∀ n ∈ Finset.Icc 1 ⌊Y⌋₊, Λ n / (n : ℝ) ^ σ ≤ Y := fun n hn ↦ by
    have hn1 : 1 ≤ n := (Finset.mem_Icc.mp hn).1
    have hn_le : (n : ℝ) ≤ Y :=
      (Nat.cast_le.mpr (Finset.mem_Icc.mp hn).2).trans (Nat.floor_le hY_pos.le)
    have hΛ_le : Λ n ≤ Y := by
      calc Λ n ≤ Real.log n := ArithmeticFunction.vonMangoldt_le_log
        _ ≤ Real.log Y := Real.log_le_log (Nat.cast_pos.mpr hn1) hn_le
        _ ≤ Y := by linarith [Real.log_le_sub_one_of_pos hY_pos]
    exact (div_le_self ArithmeticFunction.vonMangoldt_nonneg
      (Real.one_le_rpow (Nat.one_le_cast.mpr hn1) hσ)).trans hΛ_le
  calc ∑ n ∈ Finset.Icc 1 ⌊Y⌋₊, Λ n / (n : ℝ) ^ σ
      ≤ ∑ _n ∈ Finset.Icc 1 ⌊Y⌋₊, Y := Finset.sum_le_sum hterm
    _ = (⌊Y⌋₊ : ℝ) * Y := by simp
    _ ≤ Y * Y := mul_le_mul_of_nonneg_right (Nat.floor_le hY_pos.le) hY_pos.le
    _ = Y ^ 2 := (sq Y).symm

/-- Quantitative decay bound for the Perron approximation error in Lemma 2.2 at `t = 0` when
`Y = (log q)^(20 / ε)` and `σ₀ = σ_A(q) - ε`. -/
theorem exists_approx_err_le_of_isZeroFreeRectDirichlet
    {A ε η_err : ℝ} (hA : 0 < A) (hε0 : 0 < ε) (hε1 : ε ≤ 1 / 4) (hη : 0 < η_err) :
    ∃ q₀ : ℕ, 3 ≤ q₀ ∧
      ∀ {q : ℕ} [NeZero q], q₀ ≤ q → q.Prime →
        let Y : ℝ := (Real.log (q : ℝ)) ^ (20 / ε)
        let σ₀ : ℝ := sigmaNearOneDirichlet A q - ε
        1 / 2 ≤ σ₀ ∧ 3 ≤ Y ∧
          ∀ χ : DirichletCharacter ℂ q, χ ≠ 1 → IsZeroFreeRectDirichlet χ σ₀ 0 Y →
            ‖-logDeriv χ.LFunction (sigmaNearOneDirichlet A q : ℂ) -
                truncVonMangoldtTwistSum χ Y (sigmaNearOneDirichlet A q) 0‖ ≤ η_err := by
  obtain ⟨C_app, hC_app, happ⟩ :=
    exists_norm_logDeriv_LFunction_add_truncVonMangoldtTwistSum_le_of_le
  set K : ℝ := C_app * Real.exp 1 * (20 / ε) * (20 / ε + 1)
  have hK_pos : 0 < K := by positivity
  have hlim_pow : Tendsto (fun u : ℝ ↦ K * (Real.log u) ^ (-17 : ℝ)) atTop (𝓝 0) := by
    have h1 : Tendsto (fun x : ℝ ↦ x ^ (-17 : ℝ)) atTop (𝓝 0) :=
      tendsto_rpow_neg_atTop (by norm_num)
    simpa only [Function.comp_def, mul_zero] using (h1.comp Real.tendsto_log_atTop).const_mul K
  have hev1 : ∀ᶠ u : ℝ in atTop, K * (Real.log u) ^ (-17 : ℝ) ≤ η_err :=
    hlim_pow.eventually (ge_mem_nhds hη)
  have hlim_Yq : Tendsto (fun u : ℝ ↦ (Real.log u) ^ (20 / ε) / u) atTop (𝓝 0) := by
    simpa only [Real.rpow_one] using tendsto_log_rpow_div_rpow_atTop (20 / ε) zero_lt_one
  have hev_Yq : ∀ᶠ u : ℝ in atTop, (Real.log u) ^ (20 / ε) / u ≤ 3 :=
    hlim_Yq.eventually (ge_mem_nhds (by norm_num))
  have hev3 : ∀ᶠ u : ℝ in atTop, 4 * A ≤ iterLog2 u :=
    tendsto_iterLog2_atTop.eventually (eventually_ge_atTop (4 * A))
  have hev4 : ∀ᶠ u : ℝ in atTop, max (Real.exp 3) (2 / ε) ≤ Real.log u :=
    Real.tendsto_log_atTop.eventually (eventually_ge_atTop _)
  obtain ⟨U₀, hU₀⟩ := Filter.eventually_atTop.mp
    ((eventually_ge_atTop (Real.exp (Real.exp (Real.exp 1)))).and
      (hev1.and (hev_Yq.and (hev3.and hev4))))
  set q₀ : ℕ := max 3 (Nat.ceil U₀)
  refine ⟨q₀, le_max_left _ _, fun {q} _ hq hq_pr ↦ ?_⟩
  have hq3 : 3 ≤ q := (le_max_left _ _).trans hq
  have hq_ge_U₀ : U₀ ≤ (q : ℝ) :=
    (Nat.le_ceil U₀).trans (by exact_mod_cast (le_max_right _ _).trans hq)
  obtain ⟨hq_eee, hK_bd, hYq_div, hL₂_4A, hlogq_big⟩ := hU₀ (q : ℝ) hq_ge_U₀
  intro Y σ₀
  have hq_pos : (0 : ℝ) < (q : ℝ) := by exact_mod_cast (show 0 < q by omega)
  have hexp3_le : Real.exp 3 ≤ Real.log (q : ℝ) := (le_max_left _ _).trans hlogq_big
  have h2ε_le : 2 / ε ≤ Real.log (q : ℝ) := (le_max_right _ _).trans hlogq_big
  have hlogq_ge3 : 3 ≤ Real.log (q : ℝ) := by
    have : (3 : ℝ) ≤ Real.exp 3 := by linarith [Real.add_one_le_exp (3 : ℝ)]
    linarith
  have hlogq_pos : 0 < Real.log (q : ℝ) := by linarith
  have hexp1_lt_q : Real.exp 1 < (q : ℝ) :=
    lt_of_lt_of_le (Real.exp_lt_exp.mpr (Real.one_lt_exp_iff.mpr (Real.exp_pos 1))) hq_eee
  have hL₂_pos : 0 < iterLog2 (q : ℝ) := iterLog2_pos hexp1_lt_q
  have hσ₀_ge : 1 / 2 ≤ σ₀ := by
    have hAL₂ : A / iterLog2 (q : ℝ) ≤ 1 / 4 := by
      rw [div_le_div_iff₀ hL₂_pos (by norm_num)]; linarith
    dsimp only [σ₀]; rw [sigmaNearOneDirichlet_def]; linarith
  have h20ε_ge1 : 1 ≤ 20 / ε := by
    rw [le_div_iff₀ hε0]; linarith
  have hY_ge4 : 4 ≤ Y := by
    dsimp only [Y]
    have h4_le_logq : (4 : ℝ) ≤ Real.log (q : ℝ) := by
      have h1 : (4 : ℝ) ≤ Real.exp 3 := by linarith [Real.add_one_le_exp (3 : ℝ)]
      linarith
    calc (4 : ℝ) ≤ (Real.log (q : ℝ)) ^ (1 : ℝ) := by rwa [Real.rpow_one]
      _ ≤ (Real.log (q : ℝ)) ^ (20 / ε) := Real.rpow_le_rpow_of_exponent_le (by linarith) h20ε_ge1
  have hY_ge3 : 3 ≤ Y := by linarith
  have hY_pos : 0 < Y := by linarith
  refine ⟨hσ₀_ge, hY_ge3, fun χ hχ hzf ↦ ?_⟩
  have hlogY_eq : Real.log Y = (20 / ε) * iterLog2 (q : ℝ) := by
    dsimp only [Y]; rw [Real.log_rpow hlogq_pos (20 / ε), ← iterLog2_def]
  have hlogY_ge : 2 / ε ≤ Real.log Y := by
    have hL₂_ge1 : 1 ≤ iterLog2 (q : ℝ) := by
      have h1 : Real.exp 1 ≤ iterLog2 (q : ℝ) := by
        rw [iterLog2_def, Real.le_log_iff_exp_le hlogq_pos]
        exact (Real.exp_le_exp.mpr (by linarith [Real.exp_one_lt_d9] : Real.exp 1 ≤ 3)).trans
          hexp3_le
      exact (Real.one_le_exp zero_le_one).trans h1
    have h20_ge : 2 / ε ≤ (20 / ε) * 1 := by
      rw [div_mul_eq_mul_div]; exact div_le_div_of_nonneg_right (by norm_num) hε0.le
    have hmul_le : (20 / ε) * 1 ≤ (20 / ε) * iterLog2 (q : ℝ) :=
      mul_le_mul_of_nonneg_left hL₂_ge1 (by positivity)
    linarith
  have hlogY_pos : 0 < Real.log Y := lt_of_lt_of_le (by positivity) hlogY_ge
  set σ₁ : ℝ := σ₀ + 1 / Real.log Y
  have hσ₀₁ : σ₀ < σ₁ := lt_add_of_pos_right σ₀ (one_div_pos.mpr hlogY_pos)
  have hσ₁_lt : σ₁ < sigmaNearOneDirichlet A q := by
    have h1 : 1 / Real.log Y ≤ ε / 2 := by
      rw [div_le_div_iff₀ hlogY_pos zero_lt_two]
      have hmul := (div_le_iff₀ hε0).mp hlogY_ge
      nlinarith
    dsimp only [σ₁, σ₀]; linarith
  have hY_le_3q : Y ≤ 3 * (q : ℝ) := by
    dsimp only [Y]; exact (div_le_iff₀ hq_pos).mp hYq_div
  have ht0_bd : |(0 : ℝ)| ≤ 3 * (q : ℝ) := by simp
  have hbound := happ χ hq_pr hχ hA hY_ge3 hY_le_3q ht0_bd hσ₀_ge hσ₀₁ hσ₁_lt hzf
  simp only [Complex.ofReal_zero, zero_mul, add_zero] at hbound
  have hlogY_le : Real.log Y ≤ (20 / ε) * Real.log (q : ℝ) := by
    rw [hlogY_eq]; gcongr; rw [iterLog2_def]; linarith [Real.log_le_sub_one_of_pos hlogq_pos]
  have hlog_ratio_le :
      Real.log (Y / (sigmaNearOneDirichlet A q - σ₁)) ≤ (20 / ε + 1) * Real.log (q : ℝ) := by
    have hdiff_ge : ε / 2 ≤ sigmaNearOneDirichlet A q - σ₁ := by
      have h1 : 1 / Real.log Y ≤ ε / 2 := by
        rw [div_le_div_iff₀ hlogY_pos zero_lt_two]
        have hmul := (div_le_iff₀ hε0).mp hlogY_ge
        nlinarith
      dsimp only [σ₁, σ₀]; linarith
    have harg_le : Y / (sigmaNearOneDirichlet A q - σ₁) ≤ (2 / ε) * Y := by
      calc Y / (sigmaNearOneDirichlet A q - σ₁) ≤ Y / (ε / 2) :=
            div_le_div_of_nonneg_left hY_pos.le (by positivity) hdiff_ge
        _ = (2 / ε) * Y := by ring
    have harg_pos : 0 < Y / (sigmaNearOneDirichlet A q - σ₁) := div_pos hY_pos (by linarith)
    calc Real.log (Y / (sigmaNearOneDirichlet A q - σ₁))
        ≤ Real.log ((2 / ε) * Y) := Real.log_le_log harg_pos harg_le
      _ = Real.log (2 / ε) + Real.log Y := Real.log_mul (by positivity) hY_pos.ne'
      _ ≤ Real.log (Real.log (q : ℝ)) + (20 / ε) * Real.log (q : ℝ) :=
          add_le_add (Real.log_le_log (by positivity) h2ε_le) hlogY_le
      _ ≤ 1 * Real.log (q : ℝ) + (20 / ε) * Real.log (q : ℝ) := by
          gcongr; linarith [Real.log_le_sub_one_of_pos hlogq_pos]
      _ = (20 / ε + 1) * Real.log (q : ℝ) := by ring
  have hlog_ratio_nn : 0 ≤ Real.log (Y / (sigmaNearOneDirichlet A q - σ₁)) :=
    Real.log_nonneg (by rw [le_div_iff₀ (by linarith)]; nlinarith [hY_ge4])
  have hYrpow_le : Y ^ (σ₁ - sigmaNearOneDirichlet A q) ≤
      Real.exp 1 * (Real.log (q : ℝ)) ^ (-20 : ℝ) := by
    have hexp_eq : σ₁ - sigmaNearOneDirichlet A q = -ε + 1 / Real.log Y := by
      dsimp only [σ₁, σ₀]; ring
    rw [hexp_eq, Real.rpow_add hY_pos, mul_comm]
    have hY_inv_log : Y ^ (1 / Real.log Y) = Real.exp 1 := by
      rw [Real.rpow_def_of_pos hY_pos, mul_one_div_cancel hlogY_pos.ne']
    have hY_neg_eps : Y ^ (-ε) = (Real.log (q : ℝ)) ^ (-20 : ℝ) := by
      dsimp only [Y]; rw [← Real.rpow_mul hlogq_pos.le]; congr 1; field_simp [hε0.ne']
    rw [hY_inv_log, hY_neg_eps]
  have hdiv_eq : Real.log (q : ℝ) / (σ₁ - σ₀) = Real.log (q : ℝ) * Real.log Y := by
    have hsub : σ₁ - σ₀ = 1 / Real.log Y := by dsimp only [σ₁]; ring
    rw [hsub]; field_simp [hlogY_pos.ne']
  calc ‖-logDeriv χ.LFunction (sigmaNearOneDirichlet A q : ℂ) -
          truncVonMangoldtTwistSum χ Y (sigmaNearOneDirichlet A q) 0‖
      ≤ C_app * (Real.log (q : ℝ) / (σ₁ - σ₀)) * Y ^ (σ₁ - sigmaNearOneDirichlet A q) *
          Real.log (Y / (sigmaNearOneDirichlet A q - σ₁)) := hbound
    _ = C_app * (Real.log (q : ℝ) * Real.log Y) * Y ^ (σ₁ - sigmaNearOneDirichlet A q) *
          Real.log (Y / (sigmaNearOneDirichlet A q - σ₁)) := by rw [hdiv_eq]
    _ ≤ C_app * (Real.log (q : ℝ) * ((20 / ε) * Real.log (q : ℝ))) *
          (Real.exp 1 * (Real.log (q : ℝ)) ^ (-20 : ℝ)) * ((20 / ε + 1) * Real.log (q : ℝ)) := by
        gcongr
    _ = K * ((Real.log (q : ℝ)) ^ (3 : ℕ) * (Real.log (q : ℝ)) ^ (-20 : ℝ)) := by
        dsimp only [K]; ring
    _ = K * (Real.log (q : ℝ)) ^ (-17 : ℝ) := by
        rw [← Real.rpow_natCast, ← Real.rpow_add hlogq_pos]; congr 2; norm_num
    _ ≤ η_err := hK_bd

/-! ### 2. Theorem 1.3: Unconditional Omega Theorem for Dirichlet `L`-Functions -/

/-- **Theorem 1.3 (`\label{thm3}`, existential form)**: for every `A > 0`, there exist `C > 0`
and `q₀ ≥ 3` such that for every prime `q ≥ q₀`, there exists a nonprincipal Dirichlet character
`χ` modulo `q` satisfying
`-Re(L'/L(σ_A(q), χ)) ≥ ((e^A - 1)/A) log_2 q - C * (log_2 q / log_3 q)`. -/
theorem exists_neg_re_logDeriv_LFunction_ge_near_one {A : ℝ} (hA : 0 < A) :
    ∃ C : ℝ, 0 < C ∧ ∃ q₀ : ℕ, 3 ≤ q₀ ∧
      ∀ {q : ℕ} [NeZero q], q₀ ≤ q → q.Prime →
        ∃ χ : DirichletCharacter ℂ q, χ ≠ 1 ∧
          (Real.exp A - 1) / A * iterLog2 (q : ℝ) -
              C * (iterLog2 (q : ℝ) / iterLog3 (q : ℝ)) ≤
            -(logDeriv χ.LFunction (sigmaNearOneDirichlet A q : ℂ)).re := by
  classical
  set ε : ℝ := 1 / 512
  set M : ℝ := 20 / ε
  set κ : ℝ := 1 / 8
  set δ : ℝ := 1 / 8
  obtain ⟨C_p, hC_p, U₁, hU₁, hprime⟩ :=
    exists_abs_sum_prime_nearOneResonatorCoeff_sub_le hA (by norm_num : (0 : ℝ) < κ) le_rfl
  obtain ⟨U₂, hU₂, hres_sq⟩ :=
    exists_tsum_nearOneResonatorCoeff_sq_le
      (by norm_num : (0 : ℝ) < κ) le_rfl (by norm_num : (0 : ℝ) < δ)
  obtain ⟨q_app, hq_app, happ⟩ :=
    exists_approx_err_le_of_isZeroFreeRectDirichlet (A := A) (ε := ε) (η_err := 1)
      hA (by norm_num) (by norm_num) zero_lt_one
  obtain ⟨C_zd, hC_zd, q_zd, hq_zd, hzd⟩ :=
    exists_card_exceptionalCharsMod_polylog_le M (by norm_num)
  set C : ℝ := C_p + 2
  have hC_pos : 0 < C := by positivity
  have hlim_bad1 : Tendsto (fun u : ℝ ↦
      (1 + C_zd * (Real.log u) ^ (M + 10) * u ^ (1 / 2 : ℝ)) * u ^ (3 / 8 : ℝ) / (u - 1))
      atTop (𝓝 0) := by
    have h1 : Tendsto (fun u : ℝ ↦ (Real.log u) ^ (M + 10) / u ^ (1 / 8 : ℝ)) atTop (𝓝 0) :=
      tendsto_log_rpow_div_rpow_atTop (M + 10) (by norm_num)
    have h2 : Tendsto (fun u : ℝ ↦ (u ^ (5 / 8 : ℝ))⁻¹) atTop (𝓝 0) :=
      tendsto_inv_atTop_zero.comp (tendsto_rpow_atTop (by norm_num))
    have h3 : Tendsto (fun u : ℝ ↦ u / (u - 1)) atTop (𝓝 1) := by
      have heq : (fun u : ℝ ↦ u / (u - 1)) =ᶠ[atTop] fun u : ℝ ↦ (1 - u⁻¹)⁻¹ := by
        filter_upwards [eventually_gt_atTop (1 : ℝ)] with u hu
        have hu0 : u ≠ 0 := by linarith
        have hsub : 1 - u⁻¹ = (u - 1) / u := by field_simp [hu0]
        rw [hsub, inv_div]
      rw [tendsto_congr' heq]
      simpa using
        ((tendsto_const_nhds (x := (1 : ℝ))).sub tendsto_inv_atTop_zero).inv₀ (by norm_num)
    have heq : (fun u : ℝ ↦
        (1 + C_zd * (Real.log u) ^ (M + 10) * u ^ (1 / 2 : ℝ)) *
          u ^ (3 / 8 : ℝ) / (u - 1)) =ᶠ[atTop]
        fun u : ℝ ↦ ((u ^ (5 / 8 : ℝ))⁻¹ +
          C_zd * ((Real.log u) ^ (M + 10) / u ^ (1 / 8 : ℝ))) * (u / (u - 1)) := by
      filter_upwards [eventually_gt_atTop (1 : ℝ)] with u hu
      have hu_pos : 0 < u := by linarith
      have hu1 : u - 1 ≠ 0 := by linarith
      have hp1 : u ^ (3 / 8 : ℝ) / u = (u ^ (5 / 8 : ℝ))⁻¹ := by
        conv_lhs => rhs; rw [← Real.rpow_one u]
        rw [← Real.rpow_sub hu_pos, ← Real.rpow_neg hu_pos.le]; congr 1; norm_num
      have hp2 : u ^ (1 / 2 : ℝ) * u ^ (3 / 8 : ℝ) / u = (u ^ (1 / 8 : ℝ))⁻¹ := by
        rw [← Real.rpow_add hu_pos]
        conv_lhs => rhs; rw [← Real.rpow_one u]
        rw [← Real.rpow_sub hu_pos, ← Real.rpow_neg hu_pos.le]; congr 1; norm_num
      calc (1 + C_zd * (Real.log u) ^ (M + 10) * u ^ (1 / 2 : ℝ)) * u ^ (3 / 8 : ℝ) / (u - 1)
          = (u ^ (3 / 8 : ℝ) / u +
              C_zd * (Real.log u) ^ (M + 10) * (u ^ (1 / 2 : ℝ) * u ^ (3 / 8 : ℝ) / u)) *
              (u / (u - 1)) := by field_simp [hu_pos.ne', hu1]
        _ = ((u ^ (5 / 8 : ℝ))⁻¹ +
              C_zd * ((Real.log u) ^ (M + 10) / u ^ (1 / 8 : ℝ))) * (u / (u - 1)) := by
            rw [hp1, hp2]; ring
    rw [tendsto_congr' heq]
    simpa only [zero_add, mul_zero, zero_mul] using
      (h2.add (h1.const_mul C_zd)).mul h3
  have hlim_bad2 : Tendsto (fun u : ℝ ↦
      (Real.log u) ^ (2 * M) *
        ((1 + C_zd * (Real.log u) ^ (M + 10) * u ^ (1 / 2 : ℝ)) * u ^ (3 / 8 : ℝ) / (u - 1)))
      atTop (𝓝 0) := by
    have h1 : Tendsto (fun u : ℝ ↦ (Real.log u) ^ (3 * M + 10) / u ^ (1 / 8 : ℝ)) atTop (𝓝 0) :=
      tendsto_log_rpow_div_rpow_atTop (3 * M + 10) (by norm_num)
    have h2 : Tendsto (fun u : ℝ ↦ (Real.log u) ^ (2 * M) / u ^ (5 / 8 : ℝ)) atTop (𝓝 0) :=
      tendsto_log_rpow_div_rpow_atTop (2 * M) (by norm_num)
    have h3 : Tendsto (fun u : ℝ ↦ u / (u - 1)) atTop (𝓝 1) := by
      have heq : (fun u : ℝ ↦ u / (u - 1)) =ᶠ[atTop] fun u : ℝ ↦ (1 - u⁻¹)⁻¹ := by
        filter_upwards [eventually_gt_atTop (1 : ℝ)] with u hu
        have hu0 : u ≠ 0 := by linarith
        have hsub : 1 - u⁻¹ = (u - 1) / u := by field_simp [hu0]
        rw [hsub, inv_div]
      rw [tendsto_congr' heq]
      simpa using
        ((tendsto_const_nhds (x := (1 : ℝ))).sub tendsto_inv_atTop_zero).inv₀ (by norm_num)
    have heq : (fun u : ℝ ↦ (Real.log u) ^ (2 * M) *
        ((1 + C_zd * (Real.log u) ^ (M + 10) * u ^ (1 / 2 : ℝ)) *
          u ^ (3 / 8 : ℝ) / (u - 1))) =ᶠ[atTop]
        fun u : ℝ ↦ ((Real.log u) ^ (2 * M) / u ^ (5 / 8 : ℝ) +
          C_zd * ((Real.log u) ^ (3 * M + 10) / u ^ (1 / 8 : ℝ))) * (u / (u - 1)) := by
      filter_upwards [eventually_gt_atTop (1 : ℝ)] with u hu
      have hu_pos : 0 < u := by linarith
      have hlog_pos : 0 < Real.log u := Real.log_pos hu
      have hu1 : u - 1 ≠ 0 := by linarith
      have hlog_add : (Real.log u) ^ (2 * M) * (Real.log u) ^ (M + 10) =
          (Real.log u) ^ (3 * M + 10) := by
        rw [← Real.rpow_add hlog_pos]; congr 1; ring
      have hp1 : u ^ (3 / 8 : ℝ) / u = (u ^ (5 / 8 : ℝ))⁻¹ := by
        conv_lhs => rhs; rw [← Real.rpow_one u]
        rw [← Real.rpow_sub hu_pos, ← Real.rpow_neg hu_pos.le]; congr 1; norm_num
      have hp2 : u ^ (1 / 2 : ℝ) * u ^ (3 / 8 : ℝ) / u = (u ^ (1 / 8 : ℝ))⁻¹ := by
        rw [← Real.rpow_add hu_pos]
        conv_lhs => rhs; rw [← Real.rpow_one u]
        rw [← Real.rpow_sub hu_pos, ← Real.rpow_neg hu_pos.le]; congr 1; norm_num
      calc (Real.log u) ^ (2 * M) *
              ((1 + C_zd * (Real.log u) ^ (M + 10) * u ^ (1 / 2 : ℝ)) * u ^ (3 / 8 : ℝ) / (u - 1))
          = ((Real.log u) ^ (2 * M) * (u ^ (3 / 8 : ℝ) / u) +
              C_zd * ((Real.log u) ^ (2 * M) * (Real.log u) ^ (M + 10)) *
                (u ^ (1 / 2 : ℝ) * u ^ (3 / 8 : ℝ) / u)) * (u / (u - 1)) := by
            field_simp [hu_pos.ne', hu1]
        _ = ((Real.log u) ^ (2 * M) / u ^ (5 / 8 : ℝ) +
              C_zd * ((Real.log u) ^ (3 * M + 10) / u ^ (1 / 8 : ℝ))) * (u / (u - 1)) := by
            rw [hlog_add, hp1, hp2]; ring
    rw [tendsto_congr' heq]
    simpa only [zero_add, mul_zero, zero_mul] using
      (h2.add (h1.const_mul C_zd)).mul h3
  have hev_b1 : ∀ᶠ u : ℝ in atTop,
      (1 + C_zd * (Real.log u) ^ (M + 10) * u ^ (1 / 2 : ℝ)) * u ^ (3 / 8 : ℝ) / (u - 1) ≤ 1 / 2 :=
    hlim_bad1.eventually (ge_mem_nhds (by norm_num))
  have hev_b2 : ∀ᶠ u : ℝ in atTop,
      (Real.log u) ^ (2 * M) *
        ((1 + C_zd * (Real.log u) ^ (M + 10) * u ^ (1 / 2 : ℝ)) *
          u ^ (3 / 8 : ℝ) / (u - 1)) ≤ 1 / 2 :=
    hlim_bad2.eventually (ge_mem_nhds (by norm_num))
  have hev_Xq : ∀ᶠ u : ℝ in atTop, κ * Real.log u * iterLog2 u < u := by
    have h1 : Tendsto (fun u : ℝ ↦ (Real.log u) ^ (2 : ℝ) / u) atTop (𝓝 0) := by
      simpa only [Real.rpow_one] using
        tendsto_log_rpow_div_rpow_atTop (2 : ℝ) zero_lt_one
    filter_upwards [eventually_gt_atTop (1 : ℝ),
      h1.eventually (gt_mem_nhds (by norm_num : (0 : ℝ) < 1 / κ))] with u hu hrat
    have hu_pos : 0 < u := by linarith
    have hlog_pos : 0 < Real.log u := Real.log_pos hu
    have hL₂_le : iterLog2 u ≤ Real.log u := by
      rw [iterLog2_def]; linarith [Real.log_le_sub_one_of_pos hlog_pos]
    have h2 : (Real.log u) ^ (2 : ℝ) < (1 / κ) * u := (div_lt_iff₀ hu_pos).mp hrat
    rw [show (2 : ℝ) = (2 : ℕ) by norm_num, Real.rpow_natCast] at h2
    calc κ * Real.log u * iterLog2 u ≤ κ * Real.log u * Real.log u := by
          gcongr
      _ = κ * (Real.log u) ^ 2 := by ring
      _ < κ * ((1 / κ) * u) := mul_lt_mul_of_pos_left h2 (by norm_num)
      _ = u := by field_simp [(by norm_num : κ ≠ 0)]
  have hev_L₂_512A : ∀ᶠ u : ℝ in atTop, 512 * A ≤ iterLog2 u :=
    tendsto_iterLog2_atTop.eventually (eventually_ge_atTop (512 * A))
  have hev_L₃_ratio : ∀ᶠ u : ℝ in atTop,
      (Real.exp A - 1) / A * iterLog2 u - (C_p + 2) * iterLog3 u ≥
        (Real.exp A - 1) / A * iterLog2 u - C * (iterLog2 u / iterLog3 u) ∧
      (C_p + 2) * iterLog3 u ≤ (Real.exp A - 1) / A * iterLog2 u := by
    have hc_pos : 0 < (Real.exp A - 1) / A := by
      have : 0 < Real.exp A - 1 := sub_pos.mpr (Real.one_lt_exp_iff.mpr hA)
      positivity
    filter_upwards [tendsto_iterLog2_atTop.eventually (eventually_ge_atTop (1 : ℝ)),
      tendsto_iterLog3_atTop.eventually (eventually_ge_atTop (1 : ℝ)),
      tendsto_iterLog3_div_iterLog2_div_iterLog3_atTop.eventually (ge_mem_nhds zero_lt_one),
      tendsto_iterLog2_div_iterLog3_atTop.eventually
        (eventually_ge_atTop ((C_p + 2) / ((Real.exp A - 1) / A)))]
      with u hL₂_ge1 hL₃_ge1 hratio hdom
    have hL₂_pos : 0 < iterLog2 u := by linarith
    have hL₃_pos : 0 < iterLog3 u := by linarith
    have hden_pos : 0 < iterLog2 u / iterLog3 u := div_pos hL₂_pos hL₃_pos
    have h1 : iterLog3 u ≤ iterLog2 u / iterLog3 u := (div_le_one hden_pos).mp hratio
    have hC_ge : C_p + 2 ≤ C := by dsimp only [C]; linarith
    have h2 : (C_p + 2) * iterLog3 u ≤ (Real.exp A - 1) / A * iterLog2 u := by
      have hmul := (div_le_iff₀ hc_pos).mp hdom
      have hL₂_eq : iterLog2 u = (iterLog2 u / iterLog3 u) * iterLog3 u := by
        field_simp [hL₃_pos.ne']
      nlinarith
    exact ⟨by nlinarith, h2⟩
  set U_floor : ℝ := max (Real.exp (Real.exp (Real.exp 1))) (max U₁ U₂)
  obtain ⟨U₀, hU₀⟩ := Filter.eventually_atTop.mp
    ((eventually_ge_atTop U_floor).and
      (hev_b1.and (hev_b2.and (hev_Xq.and (hev_L₂_512A.and hev_L₃_ratio)))))
  set q₀ : ℕ := max (max q_app q_zd) (max 3 (Nat.ceil U₀))
  refine ⟨C, hC_pos, q₀, le_trans (le_max_left 3 _) (le_max_right _ _), fun {q} _ hq hq_pr ↦ ?_⟩
  have hq_app_le : q_app ≤ q := (le_max_left _ _).trans ((le_max_left _ _).trans hq)
  have hq_zd_le : q_zd ≤ q := (le_max_right _ _).trans ((le_max_left _ _).trans hq)
  have hq_ge_U₀ : U₀ ≤ (q : ℝ) :=
    (Nat.le_ceil U₀).trans
      (by exact_mod_cast (le_max_right 3 _).trans ((le_max_right _ _).trans hq))
  obtain ⟨hq_fl, hb1, hb2, hXq, hL₂_512A, hL₃_bd, hpos_main⟩ := hU₀ (q : ℝ) hq_ge_U₀
  have hq_eee : Real.exp (Real.exp (Real.exp 1)) ≤ (q : ℝ) := (le_max_left _ _).trans hq_fl
  have hq_U₁ : U₁ ≤ (q : ℝ) := ((le_max_left _ _).trans (le_max_right _ _)).trans hq_fl
  have hq_U₂ : U₂ ≤ (q : ℝ) := ((le_max_right _ _).trans (le_max_right _ _)).trans hq_fl
  have hq_gt1 : (1 : ℝ) < (q : ℝ) := by exact_mod_cast hq_pr.one_lt
  have hq_pos : (0 : ℝ) < (q : ℝ) := by linarith
  have hlogq_pos : 0 < Real.log (q : ℝ) := Real.log_pos hq_gt1
  set L₂ : ℝ := iterLog2 (q : ℝ)
  set L₃ : ℝ := iterLog3 (q : ℝ)
  set σ : ℝ := sigmaNearOneDirichlet A q
  set X : ℝ := κ * Real.log (q : ℝ) * L₂
  set Y : ℝ := (Real.log (q : ℝ)) ^ M
  obtain ⟨hσ₀_ge, hY_ge3, happ_pt⟩ := happ hq_app_le hq_pr
  have hσ_nn : 0 ≤ σ := by
    dsimp only [σ] at *; dsimp only [ε] at hσ₀_ge; linarith
  have hY_pos : 0 < Y := by dsimp only [Y]; positivity
  have hYsq_eq : Y ^ 2 = (Real.log (q : ℝ)) ^ (2 * M) := by
    dsimp only [Y]; rw [← Real.rpow_natCast, ← Real.rpow_mul hlogq_pos.le]; congr 1; ring
  have hX_pos : 0 < X := by
    have hL₂_pos : 0 < L₂ := lt_of_lt_of_le (by positivity) hL₂_512A
    dsimp only [X]; positivity
  have hXY : X ≤ Y := by
    have hlogq_ge1 : 1 ≤ Real.log (q : ℝ) := by
      have h1 : Real.exp 1 ≤ (q : ℝ) :=
        (Real.exp_le_exp.mpr (Real.one_le_exp (by positivity))).trans hq_eee
      have h2 := Real.log_le_log (Real.exp_pos 1) h1
      rwa [Real.log_exp] at h2
    have hL₂_le : L₂ ≤ Real.log (q : ℝ) := by
      dsimp only [L₂]; rw [iterLog2_def]; linarith [Real.log_le_sub_one_of_pos hlogq_pos]
    have hL₂_nn : 0 ≤ L₂ := lt_of_lt_of_le (by positivity) hL₂_512A |>.le
    calc X ≤ 1 * Real.log (q : ℝ) * Real.log (q : ℝ) := by dsimp only [X, κ]; gcongr; norm_num
      _ = (Real.log (q : ℝ)) ^ (2 : ℝ) := by
          rw [show (2 : ℝ) = (2 : ℕ) by norm_num, Real.rpow_natCast]; ring
      _ ≤ Y := Real.rpow_le_rpow_of_exponent_le hlogq_ge1 (by dsimp only [M, ε]; norm_num)
  set η : ℝ := A / L₂ + ε
  have hη_pos : 0 < η := by
    have hL₂_pos : 0 < L₂ := lt_of_lt_of_le (by positivity) hL₂_512A
    dsimp only [η]; positivity
  have hη_le : η ≤ 1 / 8 := by
    have hL₂_pos : 0 < L₂ := lt_of_lt_of_le (by positivity) hL₂_512A
    have h1 : A / L₂ ≤ 1 / 512 := by rw [div_le_div_iff₀ hL₂_pos (by norm_num)]; linarith
    dsimp only [η, ε]; linarith
  have h1_sub_η : 1 - η = σ - ε := by
    dsimp only [η, σ]; rw [sigmaNearOneDirichlet_def]; ring
  set H : ℝ := Y + 2
  set E_bad : Finset (DirichletCharacter ℂ q) := DirichletCharacter.exceptionalCharsMod q (1 - η) H
  set S_good : Finset (DirichletCharacter ℂ q) := (nonprincipalFinset q) \ E_bad
  have hzd_q := hzd (η := η) hq_zd_le hη_pos hη_le
  have h128η_le : 128 * η ≤ 1 / 2 := by
    have hL₂_pos : 0 < L₂ := lt_of_lt_of_le (by positivity) hL₂_512A
    have h1 : A / L₂ ≤ 1 / 512 := by rw [div_le_div_iff₀ hL₂_pos (by norm_num)]; linarith
    dsimp only [η, ε]; linarith
  have hE_card :
      (E_bad.card : ℝ) ≤ C_zd * (Real.log (q : ℝ)) ^ (M + 10) * (q : ℝ) ^ (1 / 2 : ℝ) := by
    calc (E_bad.card : ℝ) ≤ C_zd * (Real.log (q : ℝ)) ^ (M + 10) * (q : ℝ) ^ (128 * η) := hzd_q
      _ ≤ C_zd * (Real.log (q : ℝ)) ^ (M + 10) * (q : ℝ) ^ (1 / 2 : ℝ) := by
          gcongr
          exact hq_gt1.le
  set R_max : ℝ := ∑' n : ℕ, nearOneResonatorCoeff X n
  have hR_max_sq : R_max ^ 2 ≤ (q : ℝ) ^ (3 / 8 : ℝ) := by
    have h1 := hres_sq (q : ℝ) hq_U₂ κ ⟨le_rfl, le_rfl⟩
    have hexp : 2 * κ + δ = 3 / 8 := by dsimp only [κ, δ]; norm_num
    rwa [hexp] at h1
  set S1 : ℝ := dirichletResonatorMoment1 q X
  set S2 : ℝ := dirichletResonatorMoment2 q X Y σ
  set S1g : ℝ := dirichletResonatorSubsetMoment1 S_good X
  set S2g : ℝ := dirichletResonatorSubsetMoment2 S_good X Y σ
  have hcomp_sub : Finset.univ \ S_good ⊆ insert (1 : DirichletCharacter ℂ q) E_bad := by
    intro χ hχ
    rw [Finset.mem_sdiff, Finset.mem_sdiff, mem_nonprincipalFinset] at hχ
    rw [Finset.mem_insert]
    by_cases h1 : χ = 1
    · exact Or.inl h1
    · right
      by_contra hE
      exact hχ.2 ⟨h1, hE⟩
  have hcomp_card : ((Finset.univ \ S_good).card : ℝ) ≤
      1 + C_zd * (Real.log (q : ℝ)) ^ (M + 10) * (q : ℝ) ^ (1 / 2 : ℝ) := by
    have h1 : (Finset.univ \ S_good).card ≤ 1 + E_bad.card :=
      (Finset.card_le_card hcomp_sub).trans
        ((Finset.card_insert_le _ _).trans (by omega))
    have h2 : ((Finset.univ \ S_good).card : ℝ) ≤ 1 + (E_bad.card : ℝ) := by exact_mod_cast h1
    linarith
  have hS1_sub : S1 - S1g = ∑ χ ∈ Finset.univ \ S_good, ‖nearOneResonatorDirichlet X χ‖ ^ 2 := by
    dsimp only [S1, S1g]
    rw [dirichletResonatorMoment1_def, dirichletResonatorSubsetMoment1_def,
      ← Finset.sum_sdiff (Finset.subset_univ S_good)]
    ring
  have hS1_diff : S1 - S1g ≤ (q - 1 : ℝ) / 2 := by
    have hsum_le : ∑ χ ∈ Finset.univ \ S_good, ‖nearOneResonatorDirichlet X χ‖ ^ 2 ≤
        ((Finset.univ \ S_good).card : ℝ) * (q : ℝ) ^ (3 / 8 : ℝ) := by
      calc ∑ χ ∈ Finset.univ \ S_good, ‖nearOneResonatorDirichlet X χ‖ ^ 2
          ≤ ∑ _χ ∈ Finset.univ \ S_good, (q : ℝ) ^ (3 / 8 : ℝ) := by
            refine Finset.sum_le_sum fun χ _ ↦ ?_
            exact (pow_le_pow_left₀ (norm_nonneg _) (norm_nearOneResonatorDirichlet_le X χ) 2).trans
              hR_max_sq
        _ = ((Finset.univ \ S_good).card : ℝ) * (q : ℝ) ^ (3 / 8 : ℝ) := by simp
    have hq1_pos : (0 : ℝ) < (q : ℝ) - 1 := by linarith
    have hb1_mul :
        (1 + C_zd * (Real.log (q : ℝ)) ^ (M + 10) * (q : ℝ) ^ (1 / 2 : ℝ)) *
          (q : ℝ) ^ (3 / 8 : ℝ) ≤ ((q : ℝ) - 1) / 2 :=
      ((div_le_iff₀ hq1_pos).mp hb1).trans_eq (by ring)
    rw [hS1_sub]
    calc ∑ χ ∈ Finset.univ \ S_good, ‖nearOneResonatorDirichlet X χ‖ ^ 2
        ≤ ((Finset.univ \ S_good).card : ℝ) * (q : ℝ) ^ (3 / 8 : ℝ) := hsum_le
      _ ≤ (1 + C_zd * (Real.log (q : ℝ)) ^ (M + 10) * (q : ℝ) ^ (1 / 2 : ℝ)) *
            (q : ℝ) ^ (3 / 8 : ℝ) := by gcongr
      _ ≤ ((q : ℝ) - 1) / 2 := hb1_mul
  have hS1_ge : (q : ℝ) - 1 ≤ S1 := by
    have h1 : (q.totient : ℝ) ≤ S1 := dirichletResonatorMoment1_ge_totient q X
    rw [Nat.totient_prime hq_pr, Nat.cast_sub hq_pr.one_lt.le, Nat.cast_one] at h1
    exact h1
  have hS1g_ge_half : ((q : ℝ) - 1) / 2 ≤ S1g := by linarith
  have hS1g_pos : 0 < S1g := by linarith
  have hS1g_le_S1 : S1g ≤ S1 := dirichletResonatorSubsetMoment1_le_moment1 S_good X
  have hS2_sub : S2 - S2g = ∑ χ ∈ Finset.univ \ S_good,
      (truncVonMangoldtTwistSum χ Y σ 0).re * ‖nearOneResonatorDirichlet X χ‖ ^ 2 := by
    dsimp only [S2, S2g]
    rw [dirichletResonatorMoment2_def, dirichletResonatorSubsetMoment2_def,
      ← Finset.sum_sdiff (Finset.subset_univ S_good)]
    ring
  have hS2_diff : S2 - S2g ≤ ((q : ℝ) - 1) / 2 := by
    have hsum_le : ∑ χ ∈ Finset.univ \ S_good,
        (truncVonMangoldtTwistSum χ Y σ 0).re * ‖nearOneResonatorDirichlet X χ‖ ^ 2 ≤
        ((Finset.univ \ S_good).card : ℝ) * (Y ^ 2 * (q : ℝ) ^ (3 / 8 : ℝ)) := by
      calc ∑ χ ∈ Finset.univ \ S_good,
              (truncVonMangoldtTwistSum χ Y σ 0).re * ‖nearOneResonatorDirichlet X χ‖ ^ 2
          ≤ ∑ _χ ∈ Finset.univ \ S_good, (Y ^ 2 * (q : ℝ) ^ (3 / 8 : ℝ)) := by
            refine Finset.sum_le_sum fun χ _ ↦ ?_
            have hre_bd : (truncVonMangoldtTwistSum χ Y σ 0).re ≤ Y ^ 2 :=
              (Complex.re_le_norm _).trans (norm_truncVonMangoldtTwistSum_le_sq χ hY_ge3 hσ_nn 0)
            have hr_bd : ‖nearOneResonatorDirichlet X χ‖ ^ 2 ≤ (q : ℝ) ^ (3 / 8 : ℝ) :=
              (pow_le_pow_left₀ (norm_nonneg _) (norm_nearOneResonatorDirichlet_le X χ) 2).trans
                hR_max_sq
            exact mul_le_mul hre_bd hr_bd (sq_nonneg _) (sq_nonneg Y)
        _ = ((Finset.univ \ S_good).card : ℝ) * (Y ^ 2 * (q : ℝ) ^ (3 / 8 : ℝ)) := by simp
    have hq1_pos : (0 : ℝ) < (q : ℝ) - 1 := by linarith
    have hb2_mul : (Real.log (q : ℝ)) ^ (2 * M) *
        ((1 + C_zd * (Real.log (q : ℝ)) ^ (M + 10) * (q : ℝ) ^ (1 / 2 : ℝ)) *
          (q : ℝ) ^ (3 / 8 : ℝ)) ≤ ((q : ℝ) - 1) / 2 := by
      have heq : (Real.log (q : ℝ)) ^ (2 * M) *
          ((1 + C_zd * (Real.log (q : ℝ)) ^ (M + 10) * (q : ℝ) ^ (1 / 2 : ℝ)) *
            (q : ℝ) ^ (3 / 8 : ℝ) / ((q : ℝ) - 1)) =
          ((Real.log (q : ℝ)) ^ (2 * M) *
            ((1 + C_zd * (Real.log (q : ℝ)) ^ (M + 10) * (q : ℝ) ^ (1 / 2 : ℝ)) *
              (q : ℝ) ^ (3 / 8 : ℝ))) / ((q : ℝ) - 1) := by ring
      rw [heq] at hb2
      exact ((div_le_iff₀ hq1_pos).mp hb2).trans_eq (by ring)
    rw [hS2_sub]
    calc ∑ χ ∈ Finset.univ \ S_good,
            (truncVonMangoldtTwistSum χ Y σ 0).re * ‖nearOneResonatorDirichlet X χ‖ ^ 2
        ≤ ((Finset.univ \ S_good).card : ℝ) * (Y ^ 2 * (q : ℝ) ^ (3 / 8 : ℝ)) := hsum_le
      _ ≤ (1 + C_zd * (Real.log (q : ℝ)) ^ (M + 10) * (q : ℝ) ^ (1 / 2 : ℝ)) *
            (Y ^ 2 * (q : ℝ) ^ (3 / 8 : ℝ)) := by gcongr
      _ = (Real.log (q : ℝ)) ^ (2 * M) *
            ((1 + C_zd * (Real.log (q : ℝ)) ^ (M + 10) * (q : ℝ) ^ (1 / 2 : ℝ)) *
              (q : ℝ) ^ (3 / 8 : ℝ)) := by rw [hYsq_eq]; ring
      _ ≤ ((q : ℝ) - 1) / 2 := hb2_mul
  have hprime_q := hprime (q : ℝ) hq_U₁ κ ⟨le_rfl, le_rfl⟩
  have hP_ge : (Real.exp A - 1) / A * L₂ - C_p * L₃ ≤
      ∑ p ∈ (Finset.Iic ⌊X⌋₊).filter Nat.Prime,
        (Real.log p / (p : ℝ) ^ σ) * nearOneResonatorCoeff X p := by
    have h1 := (abs_sub_le_iff.mp hprime_q).2
    dsimp only [L₂, L₃, σ, X] at *
    rw [sigmaNearOneDirichlet_def, iterLog2_def, iterLog3_eq_log_iterLog2, iterLog2_def] at *
    linarith
  have hS1_pos : 0 < S1 := by linarith
  have hS2_ge_PS1 : ((Real.exp A - 1) / A * L₂ - C_p * L₃) * S1 ≤ S2 := by
    calc ((Real.exp A - 1) / A * L₂ - C_p * L₃) * S1
        ≤ (∑ p ∈ (Finset.Iic ⌊X⌋₊).filter Nat.Prime,
            (Real.log p / (p : ℝ) ^ σ) * nearOneResonatorCoeff X p) * S1 :=
          mul_le_mul_of_nonneg_right hP_ge hS1_pos.le
      _ ≤ S2 := dirichletResonatorMoment2_ge_prime_sum_mul_moment1 hq_pr hX_pos hXY hXq σ
  have hL₃_ge1 : 1 ≤ L₃ := by
    have hL₂_e : Real.exp 1 ≤ L₂ := by
      have h1 := Real.log_le_log (Real.exp_pos _) hq_eee
      rw [Real.log_exp] at h1
      have h2 := Real.log_le_log (Real.exp_pos _) h1
      rw [Real.log_exp] at h2
      dsimp only [L₂]; rw [iterLog2_def]; exact h2
    have h1 := Real.log_le_log (Real.exp_pos 1) hL₂_e
    rw [Real.log_exp] at h1
    dsimp only [L₃]; rw [iterLog3_eq_log_iterLog2]; exact h1
  have hdiv_ge : (Real.exp A - 1) / A * L₂ - (C_p + 1) * L₃ ≤ S2g / S1g := by
    rw [le_div_iff₀ hS1g_pos]
    have hprod_le : ((Real.exp A - 1) / A * L₂ - (C_p + 1) * L₃) * S1g ≤
        ((Real.exp A - 1) / A * L₂ - (C_p + 1) * L₃) * S1 :=
      mul_le_mul_of_nonneg_left hS1g_le_S1 (by dsimp only [L₂, L₃] at *; linarith [hpos_main])
    calc ((Real.exp A - 1) / A * L₂ - (C_p + 1) * L₃) * S1g
        ≤ ((Real.exp A - 1) / A * L₂ - (C_p + 1) * L₃) * S1 := hprod_le
      _ = ((Real.exp A - 1) / A * L₂ - C_p * L₃) * S1 - L₃ * S1 := by ring
      _ ≤ S2 - 1 * ((q : ℝ) - 1) :=
          sub_le_sub hS2_ge_PS1 (mul_le_mul hL₃_ge1 hS1_ge (by linarith) (by positivity))
      _ ≤ S2g := by linarith
  obtain ⟨χ, hχ_good, hχ_ge⟩ := exists_mem_re_truncVonMangoldtTwistSum_ge_div hS1g_pos
  have hχ_ne : χ ≠ 1 := mem_nonprincipalFinset.mp (Finset.mem_sdiff.mp hχ_good).1
  have hχ_not_E : χ ∉ E_bad := (Finset.mem_sdiff.mp hχ_good).2
  have hbox : PaperLib.DirichletCharacter.HasNoZeroInBox χ (1 - η) H := by
    by_contra hno
    exact hχ_not_E (DirichletCharacter.mem_exceptionalCharsMod.mpr ⟨hχ_ne, hno⟩)
  rw [h1_sub_η] at hbox
  have hzf : IsZeroFreeRectDirichlet χ (σ - ε) 0 Y :=
    isZeroFreeRectDirichlet_of_hasNoZeroInBox hbox (by dsimp only [H]; simp)
  have herr := happ_pt χ hχ_ne hzf
  have hre_diff : |(truncVonMangoldtTwistSum χ Y σ 0).re -
      (-(logDeriv χ.LFunction (σ : ℂ)).re)| ≤ 1 := by
    have h1 : ((truncVonMangoldtTwistSum χ Y σ 0) -
        (-logDeriv χ.LFunction (σ : ℂ))).re =
        (truncVonMangoldtTwistSum χ Y σ 0).re -
          (-(logDeriv χ.LFunction (σ : ℂ)).re) := by
      rw [Complex.sub_re, Complex.neg_re, sub_neg_eq_add]
    rw [← h1]
    exact (Complex.abs_re_le_norm _).trans (by rw [norm_sub_rev]; exact herr)
  refine ⟨χ, hχ_ne, ?_⟩
  have h1 := (abs_sub_le_iff.mp hre_diff).1
  have hL₃_sub : (Real.exp A - 1) / A * L₂ - (C_p + 2) * L₃ + 1 ≤
      (Real.exp A - 1) / A * L₂ - (C_p + 1) * L₃ := by
    have hring : (Real.exp A - 1) / A * L₂ - (C_p + 2) * L₃ + 1 =
        ((Real.exp A - 1) / A * L₂ - (C_p + 1) * L₃) - (L₃ - 1) := by ring
    linarith only [hring, hL₃_ge1]
  calc (Real.exp A - 1) / A * iterLog2 (q : ℝ) - C * (iterLog2 (q : ℝ) / iterLog3 (q : ℝ))
      ≤ (Real.exp A - 1) / A * L₂ - (C_p + 2) * L₃ := hL₃_bd
    _ ≤ ((Real.exp A - 1) / A * L₂ - (C_p + 1) * L₃) - 1 := by linarith only [hL₃_sub]
    _ ≤ S2g / S1g - 1 := by linarith only [hdiv_ge]
    _ ≤ (truncVonMangoldtTwistSum χ Y σ 0).re - 1 := by linarith only [hχ_ge]
    _ ≤ -(logDeriv χ.LFunction (σ : ℂ)).re := by linarith only [h1]

/-- **Theorem 1.3 (`\label{thm3}`, `sup'` real-part form)**: for every `A > 0` and all
sufficiently large primes `q`,
`(nonprincipalFinset q).sup' _ (fun χ ↦ -Re(L'/L(σ_A(q), χ))) ≥
((e^A - 1)/A) log_2 q - C * (log_2 q / log_3 q)`. -/
theorem sup'_neg_re_logDeriv_LFunction_ge_near_one {A : ℝ} (hA : 0 < A) :
    ∃ C : ℝ, 0 < C ∧ ∃ q₀ : ℕ, ∃ hq₀ : 3 ≤ q₀,
      ∀ {q : ℕ} [NeZero q], ∀ hq : q₀ ≤ q, q.Prime →
        (Real.exp A - 1) / A * iterLog2 (q : ℝ) -
            C * (iterLog2 (q : ℝ) / iterLog3 (q : ℝ)) ≤
          (nonprincipalFinset q).sup'
            (nonprincipalFinset_nonempty (by omega))
            (fun χ ↦ -(logDeriv χ.LFunction (sigmaNearOneDirichlet A q : ℂ)).re) := by
  obtain ⟨C, hC, q₀, hq₀, hex⟩ := exists_neg_re_logDeriv_LFunction_ge_near_one hA
  refine ⟨C, hC, q₀, hq₀, fun {q} _ hq hq_pr ↦ ?_⟩
  obtain ⟨χ, hχ, hbound⟩ := hex hq hq_pr
  exact hbound.trans (Finset.le_sup'
    (fun χ : DirichletCharacter ℂ q ↦
      -(logDeriv χ.LFunction (sigmaNearOneDirichlet A q : ℂ)).re)
    (mem_nonprincipalFinset.mpr hχ))

/-- **Theorem 1.3 (`\label{thm3}`, `sup'` modulus form)**: for every `A > 0` and all sufficiently
large primes `q`,
`(nonprincipalFinset q).sup' _ (fun χ ↦ ‖L'/L(σ_A(q), χ)‖) ≥
((e^A - 1)/A) log_2 q - C * (log_2 q / log_3 q)`. -/
theorem sup'_norm_logDeriv_LFunction_ge_near_one {A : ℝ} (hA : 0 < A) :
    ∃ C : ℝ, 0 < C ∧ ∃ q₀ : ℕ, ∃ hq₀ : 3 ≤ q₀,
      ∀ {q : ℕ} [NeZero q], ∀ hq : q₀ ≤ q, q.Prime →
        (Real.exp A - 1) / A * iterLog2 (q : ℝ) -
            C * (iterLog2 (q : ℝ) / iterLog3 (q : ℝ)) ≤
          (nonprincipalFinset q).sup'
            (nonprincipalFinset_nonempty (by omega))
            (fun χ ↦ ‖logDeriv χ.LFunction (sigmaNearOneDirichlet A q : ℂ)‖) := by
  obtain ⟨C, hC, q₀, hq₀, hex⟩ := exists_neg_re_logDeriv_LFunction_ge_near_one hA
  refine ⟨C, hC, q₀, hq₀, fun {q} _ hq hq_pr ↦ ?_⟩
  obtain ⟨χ, hχ, hbound⟩ := hex hq hq_pr
  have hnorm_ge : -(logDeriv χ.LFunction (sigmaNearOneDirichlet A q : ℂ)).re ≤
      ‖logDeriv χ.LFunction (sigmaNearOneDirichlet A q : ℂ)‖ := by
    have h1 : -(logDeriv χ.LFunction (sigmaNearOneDirichlet A q : ℂ)).re =
        (-logDeriv χ.LFunction (sigmaNearOneDirichlet A q : ℂ)).re := by simp
    rw [h1]
    exact (Complex.re_le_norm _).trans_eq (norm_neg _)
  exact (hbound.trans hnorm_ge).trans (Finset.le_sup'
    (fun χ : DirichletCharacter ℂ q ↦
      ‖logDeriv χ.LFunction (sigmaNearOneDirichlet A q : ℂ)‖)
    (mem_nonprincipalFinset.mpr hχ))

end Papers.arxiv_2404_17250

end

