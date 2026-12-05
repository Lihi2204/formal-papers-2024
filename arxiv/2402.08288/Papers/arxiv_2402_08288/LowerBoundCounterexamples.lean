module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Pedro Abdalla, Shahar Mendelson,
   "Covariance estimation with direction dependence accuracy", arXiv:2402.08288,
   https://arxiv.org/abs/2402.08288, DOI: https://doi.org/10.1007/s00440-025-01376-7. Public
   domain dedication under CC0 1.0 (https://creativecommons.org/publicdomain/zero/1.0/),
   provided without warranties (see
   https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications: formalized in
   Lean 4; no endorsement by the original authors is implied. See
   Papers/arxiv-2402.08288/README.md.
-/

public import Papers.arxiv_2402_08288.Defs
public import Papers.arxiv_2402_08288.LowerBoundMinimax

import Papers.arxiv_2402_08288.Spectral

/-!
# Literal-Statement Counterexamples for Section 1 and Section 2 Lower Bounds

Formalizes Case-1 counterexamples for literal statements in Sections 1 and 2 (`main.tex:235-253`,
`283-294`, `330-416`) of Abdalla & Mendelson (`arXiv:2402.08288`), documenting the regime
conditions and excess-error lower-bound requirements for `lem:minimax_lounici_covariance`,
`prop_lowerbound_strongterm`, and `thm:second_main_result`:

* `counterexample_literal_lounici_high_rank`: high-rank regime `r(S) > N` for
  `lem:minimax_lounici_covariance`.
* `counterexample_literal_strongterm_rank_idx`: rank-index hypothesis `⌊κ₀ log(1/δ)⌋ ≤ N` for
  `prop_lowerbound_strongterm`.
* `counterexample_literal_second_main_result_zero_est`: directional excess-error requirement in
  `thm:second_main_result` even when `18 ≤ N`, `r(S) ≤ N`, and `max 1 ⌊κ₀ log(1/δ)⌋ ≤ N` all hold.
* `counterexample_literal_second_main_result_const_err`: constant-excess-error impossibility for
  `thm:second_main_result`.
-/

@[expose] public section

namespace Papers.arxiv_2402_08288

open MeasureTheory Matrix
open scoped RealInnerProductSpace

private lemma quadForm_diagonal_single {d : ℕ} (f : Fin d → ℝ) (i : Fin d) :
    quadForm (Matrix.diagonal f) (EuclideanSpace.single i 1) = f i := by
  rw [quadForm_def, EuclideanSpace.inner_single_left]
  simp only [conj_trivial, one_mul]
  change ∑ j : Fin d, Matrix.diagonal f i j *
    (PiLp.single 2 i (1 : ℝ) : EuclideanSpace ℝ (Fin d)).ofLp j = f i
  rw [Finset.sum_eq_single i]
  · simp
  · intro j _ hji; simp [hji]
  · intro h; exact absurd (Finset.mem_univ i) h

private lemma orderedEigenvalue_one_of_mem {d k : ℕ} (hk1 : 1 ≤ k) (hkd : k ≤ d) :
    orderedEigenvalue (1 : Matrix (Fin d) (Fin d) ℝ) k = 1 := by
  have h1 : (1 : Matrix (Fin d) (Fin d) ℝ).PosSemidef := Matrix.PosSemidef.one
  have hd : 0 < d := by omega
  have hop : orderedEigenvalue (1 : Matrix (Fin d) (Fin d) ℝ) 1 = 1 := by
    rw [orderedEigenvalue_one_eq_opNorm hd h1, opNorm_one_of_pos hd]
  have hle : orderedEigenvalue (1 : Matrix (Fin d) (Fin d) ℝ) k ≤ 1 := by
    calc orderedEigenvalue (1 : Matrix (Fin d) (Fin d) ℝ) k
        ≤ orderedEigenvalue (1 : Matrix (Fin d) (Fin d) ℝ) 1 :=
          orderedEigenvalue_antitone h1 le_rfl hk1
      _ = 1 := hop
  refine le_antisymm hle ?_
  by_contra hlt
  push Not at hlt
  have hsum_lt : (∑ i : Fin d, orderedEigenvalue (1 : Matrix (Fin d) (Fin d) ℝ) (i.1 + 1)) <
      ∑ _ : Fin d, (1 : ℝ) := by
    refine Finset.sum_lt_sum ?_ ?_
    · intro i _
      calc orderedEigenvalue (1 : Matrix (Fin d) (Fin d) ℝ) (i.1 + 1)
          ≤ orderedEigenvalue (1 : Matrix (Fin d) (Fin d) ℝ) 1 :=
            orderedEigenvalue_antitone h1 le_rfl (by omega)
        _ = 1 := hop
    · refine ⟨⟨k - 1, by omega⟩, Finset.mem_univ _, ?_⟩
      have hk_eq : (⟨k - 1, by omega⟩ : Fin d).1 + 1 = k := by dsimp; omega
      rw [hk_eq]
      exact hlt
  rw [sum_orderedEigenvalue_eq_trace h1.isHermitian, Matrix.trace_one, Fintype.card_fin] at hsum_lt
  simp at hsum_lt

private lemma tailEigenSum_one_of_mem {d k : ℕ} (hk1 : 1 ≤ k) (hkd : k ≤ d) :
    tailEigenSum (1 : Matrix (Fin d) (Fin d) ℝ) k = ((d + 1 - k : ℕ) : ℝ) := by
  rw [tailEigenSum_def, ← Finset.sum_filter]
  have hcongr : ∀ i ∈ Finset.univ.filter (fun i : Fin d ↦ k ≤ i.1 + 1),
      orderedEigenvalue (1 : Matrix (Fin d) (Fin d) ℝ) (i.1 + 1) = 1 := by
    intro i _
    exact orderedEigenvalue_one_of_mem (by omega) (by omega)
  rw [Finset.sum_congr rfl hcongr, Finset.sum_const, nsmul_eq_mul, mul_one]
  congr 1
  have hbij : (Finset.univ.filter (fun i : Fin d ↦ k ≤ i.1 + 1)).card =
      (Finset.Icc (k - 1) (d - 1)).card := by
    refine Finset.card_bij (fun i _ ↦ i.1) ?_ ?_ ?_
    · intro i hi
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hi
      simp only [Finset.mem_Icc]
      omega
    · intro i₁ _ i₂ _ h; exact Fin.ext h
    · intro m hm
      simp only [Finset.mem_Icc] at hm
      refine ⟨⟨m, by omega⟩, ?_, rfl⟩
      simp only [Finset.mem_filter, Finset.mem_univ, true_and]
      omega
  rw [hbij, Nat.card_Icc]
  omega

/-- Case-1 counterexample for Theorem `lem:minimax_lounici_covariance` (`main.tex:283-294`) in the
high-rank regime `r(S) > N`: for every `N ≥ 1`, `β > 0`, and `κ₁ > 0`, taking `S = I_d` with
`d > max(N, N / κ₁²)` gives `r(S) = d > N` and `κ₁ ‖S‖_{2→2} √(r(S) / N) > 1`, so the zero
estimator `φ _ _ := 0` incurs error `‖0 - Σ_μ‖_{2→2} ≤ ‖I_d‖_{2→2} = 1` with failure probability
`0 < β` for every `μ ∈ covClassSpec S`. -/
theorem counterexample_literal_lounici_high_rank
    {N : ℕ} (hN : 1 ≤ N) {β κ₁ : ℝ} (hβ : 0 < β) (hκ₁ : 0 < κ₁) :
    ∃ (d : ℕ) (S : Matrix (Fin d) (Fin d) ℝ)
      (φ : (Fin N → EuclideanSpace ℝ (Fin d)) → ℝ → Matrix (Fin d) (Fin d) ℝ),
      0 < d ∧ S.PosDef ∧ IsCovEstimator φ ∧ (N : ℝ) < effectiveRank S ∧
      ∀ (δ : ℝ) (μ : Measure (EuclideanSpace ℝ (Fin d))),
        μ ∈ covClassSpec S →
        (Measure.pi fun _ : Fin N ↦ μ).real
          {x | κ₁ * opNorm S * Real.sqrt (effectiveRank S / (N : ℝ)) ≤
            opNorm (φ x δ - TauCeti.covMatrix μ)} < β := by
  let d : ℕ := max (N + 1) (Nat.floor ((N : ℝ) / κ₁ ^ 2) + 1)
  have hd_pos : 0 < d := by dsimp [d]; omega
  let S : Matrix (Fin d) (Fin d) ℝ := 1
  have hS_pd : S.PosDef := Matrix.PosDef.one
  let φ : (Fin N → EuclideanSpace ℝ (Fin d)) → ℝ → Matrix (Fin d) (Fin d) ℝ := fun _ _ ↦ 0
  have hφ_est : IsCovEstimator φ := fun _ _ _ _ ↦ Matrix.PosSemidef.zero
  have her_S : effectiveRank S = (d : ℝ) := effectiveRank_one hd_pos
  have hop_S : opNorm S = 1 := opNorm_one_of_pos hd_pos
  have hN_lt_er : (N : ℝ) < effectiveRank S := by
    rw [her_S]
    exact_mod_cast (by dsimp [d]; omega : N < d)
  have hN_pos : (0 : ℝ) < (N : ℝ) := by exact_mod_cast hN
  have hdiv_lt : (N : ℝ) / κ₁ ^ 2 < (d : ℝ) := by
    have hfl : (N : ℝ) / κ₁ ^ 2 < (Nat.floor ((N : ℝ) / κ₁ ^ 2) : ℝ) + 1 :=
      Nat.lt_floor_add_one _
    have hle : (Nat.floor ((N : ℝ) / κ₁ ^ 2) : ℝ) + 1 ≤ (d : ℝ) := by
      have hnat : Nat.floor ((N : ℝ) / κ₁ ^ 2) + 1 ≤ d :=
        le_max_right (N + 1) (Nat.floor ((N : ℝ) / κ₁ ^ 2) + 1)
      exact_mod_cast hnat
    linarith
  have hthresh_gt1 : 1 < κ₁ * opNorm S * Real.sqrt (effectiveRank S / (N : ℝ)) := by
    rw [hop_S, her_S, mul_one]
    have h1 : 1 / κ₁ ^ 2 < (d : ℝ) / (N : ℝ) := by
      rw [div_lt_div_iff₀ (sq_pos_of_pos hκ₁) hN_pos, one_mul]
      have h2 : (N : ℝ) < (d : ℝ) * κ₁ ^ 2 := (div_lt_iff₀ (sq_pos_of_pos hκ₁)).mp hdiv_lt
      linarith
    have hsqrt : 1 / κ₁ < Real.sqrt ((d : ℝ) / (N : ℝ)) := by
      have hsq : Real.sqrt (1 / κ₁ ^ 2) = 1 / κ₁ := by
        rw [Real.sqrt_div zero_le_one, Real.sqrt_one, Real.sqrt_sq hκ₁.le]
      rw [← hsq]
      exact Real.sqrt_lt_sqrt (by positivity) h1
    calc (1 : ℝ) = κ₁ * (1 / κ₁) := by field_simp [hκ₁.ne']
      _ < κ₁ * Real.sqrt ((d : ℝ) / (N : ℝ)) := mul_lt_mul_of_pos_left hsqrt hκ₁
  refine ⟨d, S, φ, hd_pos, hS_pd, hφ_est, hN_lt_er, fun δ μ hμ ↦ ?_⟩
  have hemp : {x : Fin N → EuclideanSpace ℝ (Fin d) |
      κ₁ * opNorm S * Real.sqrt (effectiveRank S / (N : ℝ)) ≤
        opNorm (φ x δ - TauCeti.covMatrix μ)} = ∅ := by
    ext x
    simp only [Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false, not_le, φ, zero_sub,
      opNorm_neg]
    have hcov_le : opNorm (TauCeti.covMatrix μ) ≤ 1 := hop_S ▸ hμ.2.2.2.1
    linarith
  rw [hemp, measureReal_empty]
  exact hβ

/-- Case-1 counterexample for Theorem `prop_lowerbound_strongterm` (`main.tex:330-416`) without the
rank-index hypothesis `⌊κ₀ log(1/δ)⌋ ≤ N`: for every `c₁ > 0`, `κ₁ > 0`, `κ₀ > 0`, and `γ > 0`,
choosing `δ = exp(-max(3, 18 / γ², 1 / κ₀))` and `S = I_d` with `d = max(1, ⌊κ₀ log(1/δ)⌋) + 1`
ensures `γ √(log(1/δ)/18) ≥ 1` while `λ₁(S) = λ_{k₀}(S) = 1` and `tailEigenSum S k₀ = 2`, so the
zero estimator `φ _ _ := 0` achieves `0` failure probability with `s > 0` strictly below both
lower-bound branches. -/
theorem counterexample_literal_strongterm_rank_idx
    {c₁ κ₁ κ₀ γ : ℝ} (hc₁ : 0 < c₁) (hκ₁ : 0 < κ₁) (hκ₀ : 0 < κ₀) (hγ : 0 < γ) :
    ∃ (d : ℕ) (S : Matrix (Fin d) (Fin d) ℝ)
      (φ : (Fin 18 → EuclideanSpace ℝ (Fin d)) → ℝ → Matrix (Fin d) (Fin d) ℝ)
      (s δ : ℝ),
      0 < d ∧ S.PosDef ∧ IsCovEstimator φ ∧
      0 < s ∧ 0 < δ ∧ δ < louniciBeta ∧ δ ≤ Real.exp (-1) ∧
      (∀ μ ∈ covClassSpec S,
        (Measure.pi fun _ : Fin 18 ↦ μ).real
          {x | ∃ u ∈ unitSphere d,
            γ * marginalVar μ u * Real.sqrt (Real.log (1 / δ) / 18) + s ≤
            |quadForm (φ x δ - TauCeti.covMatrix μ) u|} ≤ δ) ∧
      s < c₁ * orderedEigenvalue S 1 * Real.sqrt (Real.log (1 / δ) / 18) ∧
      s < (κ₁ / 2) *
        Real.sqrt (orderedEigenvalue S (max 1 (Nat.floor (κ₀ * Real.log (1 / δ))))) *
        Real.sqrt (tailEigenSum S (max 1 (Nat.floor (κ₀ * Real.log (1 / δ)))) / 18) := by
  set L : ℝ := max 3 (max (18 / γ ^ 2) (1 / κ₀))
  have hL_ge3 : 3 ≤ L := le_max_left 3 _
  have hL_ge_γ : 18 / γ ^ 2 ≤ L := (le_max_left _ _).trans (le_max_right 3 _)
  have hL_ge_κ₀ : 1 / κ₀ ≤ L := (le_max_right _ _).trans (le_max_right 3 _)
  set δ : ℝ := Real.exp (-L)
  have hδ0 : 0 < δ := Real.exp_pos (-L)
  have hδ_exp : δ ≤ Real.exp (-1) := Real.exp_le_exp.mpr (by linarith)
  have hδ_beta : δ < louniciBeta := by
    rw [louniciBeta_def]
    have hexp1 : (2 : ℝ) < Real.exp 1 := by
      linarith [Real.add_one_lt_exp (one_ne_zero : (1 : ℝ) ≠ 0)]
    have hexp3 : (8 : ℝ) < Real.exp 3 := by
      have hpow : (2 : ℝ) ^ 3 < (Real.exp 1) ^ 3 := by gcongr
      rw [← Real.exp_nat_mul] at hpow
      norm_num at hpow
      exact hpow
    have hexpL : (8 : ℝ) < Real.exp L := lt_of_lt_of_le hexp3 (Real.exp_le_exp.mpr hL_ge3)
    have hposL : 0 < Real.exp L := Real.exp_pos L
    dsimp only [δ]
    rw [Real.exp_neg, inv_lt_comm₀ hposL (by norm_num : (0 : ℝ) < 1 / 8)]
    linarith
  have hlog_eq : Real.log (1 / δ) = L := by
    simp only [δ, one_div, ← Real.exp_neg, neg_neg, Real.log_exp]
  have hlog_pos : 0 < Real.log (1 / δ) := by linarith
  have hγ_sqrt_ge1 : 1 ≤ γ * Real.sqrt (Real.log (1 / δ) / 18) := by
    have h1 : 1 / γ ^ 2 ≤ Real.log (1 / δ) / 18 := by
      rw [hlog_eq]
      have h2 := div_le_div_of_nonneg_right hL_ge_γ (by norm_num : (0 : ℝ) ≤ 18)
      have h3 : (18 / γ ^ 2) / 18 = 1 / γ ^ 2 := by field_simp
      linarith
    have hsqrt : 1 / γ ≤ Real.sqrt (Real.log (1 / δ) / 18) := by
      have hsq : Real.sqrt (1 / γ ^ 2) = 1 / γ := by
        rw [Real.sqrt_div zero_le_one, Real.sqrt_one, Real.sqrt_sq hγ.le]
      rw [← hsq]
      exact Real.sqrt_le_sqrt h1
    calc (1 : ℝ) = γ * (1 / γ) := by field_simp [hγ.ne']
      _ ≤ γ * Real.sqrt (Real.log (1 / δ) / 18) := mul_le_mul_of_nonneg_left hsqrt hγ.le
  have hκ₀_log_ge1 : 1 ≤ κ₀ * Real.log (1 / δ) := by
    rw [hlog_eq]
    exact (div_le_iff₀' hκ₀).mp hL_ge_κ₀
  have hκ₀_log_ge1' : ((1 : ℕ) : ℝ) ≤ κ₀ * Real.log (1 / δ) := by
    simpa using hκ₀_log_ge1
  set k₀ : ℕ := max 1 (Nat.floor (κ₀ * Real.log (1 / δ)))
  have hk₀_pos : 1 ≤ k₀ := le_max_of_le_right (Nat.le_floor hκ₀_log_ge1')
  set d : ℕ := k₀ + 1
  have hd_pos : 0 < d := by omega
  set S : Matrix (Fin d) (Fin d) ℝ := 1
  have hS_pd : S.PosDef := Matrix.PosDef.one
  let φ : (Fin 18 → EuclideanSpace ℝ (Fin d)) → ℝ → Matrix (Fin d) (Fin d) ℝ := fun _ _ ↦ 0
  have hφ_est : IsCovEstimator φ := fun _ _ _ _ ↦ Matrix.PosSemidef.zero
  set s : ℝ := (1 / 2) * min (c₁ * Real.sqrt (Real.log (1 / δ) / 18)) (κ₁ / 6)
  have hsqrt_pos : 0 < Real.sqrt (Real.log (1 / δ) / 18) := Real.sqrt_pos.mpr (by positivity)
  have hs_pos : 0 < s := by
    dsimp only [s]
    have hmin_pos : 0 < min (c₁ * Real.sqrt (Real.log (1 / δ) / 18)) (κ₁ / 6) :=
      lt_min (by positivity) (by positivity)
    positivity
  refine ⟨d, S, φ, s, δ, hd_pos, hS_pd, hφ_est, hs_pos, hδ0, hδ_beta, hδ_exp, ?_, ?_, ?_⟩
  · intro μ hμ
    have hemp : {x : Fin 18 → EuclideanSpace ℝ (Fin d) | ∃ u ∈ unitSphere d,
        γ * marginalVar μ u * Real.sqrt (Real.log (1 / δ) / 18) + s ≤
          |quadForm (φ x δ - TauCeti.covMatrix μ) u|} = ∅ := by
      ext x
      simp only [Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false, not_exists, not_and,
        not_le, φ, zero_sub]
      intro u _
      have : IsProbabilityMeasure μ := hμ.1
      have hvar_eq : marginalVar μ u = quadForm (TauCeti.covMatrix μ) u :=
        marginalVar_eq_quadForm_covMatrix hμ.2.1 hμ.2.2.1 u
      have hvar_nn : 0 ≤ marginalVar μ u := marginalVar_nonneg μ u
      have hq_neg : quadForm (-TauCeti.covMatrix μ) u = -quadForm (TauCeti.covMatrix μ) u := by
        rw [quadForm_def, quadForm_def, map_neg, LinearMap.neg_apply, inner_neg_right]
      rw [hq_neg, abs_neg, ← hvar_eq, abs_of_nonneg hvar_nn]
      have hmul : marginalVar μ u ≤ γ * marginalVar μ u * Real.sqrt (Real.log (1 / δ) / 18) := by
        calc marginalVar μ u = marginalVar μ u * 1 := (mul_one _).symm
          _ ≤ marginalVar μ u * (γ * Real.sqrt (Real.log (1 / δ) / 18)) :=
              mul_le_mul_of_nonneg_left hγ_sqrt_ge1 hvar_nn
          _ = γ * marginalVar μ u * Real.sqrt (Real.log (1 / δ) / 18) := by ring
      linarith
    rw [hemp, measureReal_empty]
    exact hδ0.le
  · have heig1 : orderedEigenvalue S 1 = 1 := orderedEigenvalue_one_of_mem le_rfl (by omega)
    rw [heig1, mul_one]
    have hs_le : s ≤ (1 / 2) * (c₁ * Real.sqrt (Real.log (1 / δ) / 18)) :=
      mul_le_mul_of_nonneg_left (min_le_left _ _) (by norm_num)
    have hprod_pos : 0 < c₁ * Real.sqrt (Real.log (1 / δ) / 18) := by positivity
    linarith
  · have heig_k₀ : orderedEigenvalue S k₀ = 1 :=
      orderedEigenvalue_one_of_mem hk₀_pos (by omega)
    have htail_k₀ : tailEigenSum S k₀ = 2 := by
      rw [tailEigenSum_one_of_mem hk₀_pos (by omega)]
      have hd_sub : d + 1 - k₀ = 2 := by dsimp [d]; omega
      rw [hd_sub]
      norm_num
    rw [heig_k₀, htail_k₀, Real.sqrt_one, mul_one]
    have hsqrt_2_18 : Real.sqrt (2 / 18) = 1 / 3 := by
      have h9 : (2 / 18 : ℝ) = (1 / 3) ^ 2 := by norm_num
      rw [h9, Real.sqrt_sq (by norm_num)]
    rw [hsqrt_2_18]
    have hs_le : s ≤ (1 / 2) * (κ₁ / 6) :=
      mul_le_mul_of_nonneg_left (min_le_right _ _) (by norm_num)
    linarith

/-- Case-1 counterexample for Theorem `thm:second_main_result` (`main.tex:235-253`):
for every `γ ≥ 0`, `c₁ > 0`, `κ_low > 0`, and `κ₀`, choosing `k₀ := max 1 ⌊κ₀⌋`, `d := k₀ + 2`,
`N := max 18 d`, `δ := exp (-1)`, and `S := diag(1, ..., 1, ε)` (for small `ε > 0`) satisfies
`18 ≤ N`, `r(S) ≤ N`, and `max 1 ⌊κ₀ log(1/δ)⌋ ≤ N`; yet the zero estimator `φ _ _ := 0` and
`S_err(u) := (3 / 2) quadForm S u` satisfy the literal accuracy hypothesis of `main.tex:239` with
failure probability `0 ≤ δ'` for every `μ ∈ covClassLe S` and `δ' ∈ (0, 1)`, while at `u₀ = e_d`
(`S_err(e_d) = (3 / 2) ε`) both conclusion branches of `main.tex:243,250` fail. -/
theorem counterexample_literal_second_main_result_zero_est
    {γ c₁ κ_low κ₀ : ℝ} (hγ : 0 ≤ γ) (hc₁ : 0 < c₁) (hκ_low : 0 < κ_low) :
    ∃ (d N : ℕ) (S : Matrix (Fin d) (Fin d) ℝ)
      (φ : (Fin N → EuclideanSpace ℝ (Fin d)) → ℝ → Matrix (Fin d) (Fin d) ℝ)
      (S_err : EuclideanSpace ℝ (Fin d) → ℝ)
      (δ : ℝ) (u₀ : EuclideanSpace ℝ (Fin d)),
      18 ≤ N ∧ S.PosDef ∧ IsCovEstimator φ ∧ 0 < δ ∧ δ < 1 ∧ u₀ ∈ unitSphere d ∧
      effectiveRank S ≤ (N : ℝ) ∧
      max 1 (Nat.floor (κ₀ * Real.log (1 / δ))) ≤ N ∧
      (∀ μ ∈ covClassLe S, ∀ δ' : ℝ, 0 < δ' → δ' < 1 →
        (Measure.pi fun _ : Fin N ↦ μ).real
          {x | ∃ u ∈ unitSphere d,
            γ * marginalVar μ u *
              Real.sqrt (Real.log (1 / δ') / (N : ℝ)) + S_err u ≤
            |quadForm (φ x δ' - TauCeti.covMatrix μ) u|} ≤ δ') ∧
      S_err u₀ < c₁ * orderedEigenvalue S 1 * Real.sqrt (Real.log (1 / δ) / (N : ℝ)) ∧
      S_err u₀ < κ_low * (quadForm S u₀ * Real.sqrt (Real.log (1 / δ) / (N : ℝ)) +
        max (Real.sqrt (quadForm S u₀))
          (Real.sqrt (orderedEigenvalue S (max 1 (Nat.floor (κ₀ * Real.log (1 / δ)))))) *
        Real.sqrt (tailEigenSum S (max 1 (Nat.floor (κ₀ * Real.log (1 / δ)))) / (N : ℝ))) := by
  let k₀ : ℕ := max 1 (Nat.floor κ₀)
  let d : ℕ := k₀ + 2
  have hd2 : 2 ≤ d := by dsimp [d, k₀]; omega
  let N : ℕ := max 18 d
  have hN18 : 18 ≤ N := le_max_left 18 d
  have hdN : d ≤ N := le_max_right 18 d
  have hN_pos : (0 : ℝ) < (N : ℝ) := by exact_mod_cast (by omega : 0 < N)
  set δ : ℝ := Real.exp (-1)
  have hδ0 : 0 < δ := Real.exp_pos (-1)
  have hδ1 : δ < 1 := Real.exp_lt_one_iff.mpr (by norm_num)
  have hlog_eq : Real.log (1 / δ) = 1 := by
    simp only [δ, one_div, ← Real.exp_neg, neg_neg, Real.log_exp]
  set B₁ : ℝ := c₁ * Real.sqrt (1 / (N : ℝ))
  set B₂ : ℝ := κ_low * Real.sqrt (1 / (N : ℝ))
  have hB₁_pos : 0 < B₁ := by positivity
  have hB₂_pos : 0 < B₂ := by positivity
  set ε : ℝ := min (1 / 2) (min (B₁ / 3) ((B₂ / 3) ^ 2))
  have hε_pos : 0 < ε := by
    simp only [ε, lt_min_iff]
    exact ⟨by norm_num, by positivity, by positivity⟩
  have hε_le_half : ε ≤ 1 / 2 := min_le_left _ _
  have hε_le1 : ε ≤ 1 := by linarith
  have hε_lt_B₁ : (3 / 2) * ε < B₁ := by
    have h1 : ε ≤ B₁ / 3 := (min_le_right _ _).trans (min_le_left _ _)
    linarith
  have hsqrt_ε_lt_B₂ : (3 / 2) * Real.sqrt ε < B₂ := by
    have h1 : ε ≤ (B₂ / 3) ^ 2 := (min_le_right _ _).trans (min_le_right _ _)
    have h2 : Real.sqrt ε ≤ B₂ / 3 := by
      calc Real.sqrt ε ≤ Real.sqrt ((B₂ / 3) ^ 2) := Real.sqrt_le_sqrt h1
        _ = B₂ / 3 := Real.sqrt_sq (by positivity)
    linarith
  let diagEntry : Fin d → ℝ := fun i ↦ if i.1 + 1 < d then 1 else ε
  let S : Matrix (Fin d) (Fin d) ℝ := Matrix.diagonal diagEntry
  have hS_pd : S.PosDef := by
    refine Matrix.PosDef.diagonal fun i ↦ ?_
    dsimp [diagEntry]
    split_ifs <;> linarith
  have hS_psd : S.PosSemidef := hS_pd.posSemidef
  let φ : (Fin N → EuclideanSpace ℝ (Fin d)) → ℝ → Matrix (Fin d) (Fin d) ℝ := fun _ _ ↦ 0
  have hφ_est : IsCovEstimator φ := fun _ _ _ _ ↦ Matrix.PosSemidef.zero
  let S_err : EuclideanSpace ℝ (Fin d) → ℝ := fun u ↦ (3 / 2) * quadForm S u
  let u₀ : EuclideanSpace ℝ (Fin d) := EuclideanSpace.single ⟨d - 1, by omega⟩ 1
  have hu₀_sphere : u₀ ∈ unitSphere d := by
    simp [mem_unitSphere_iff, u₀]
  have hop_S : opNorm S = 1 := by
    refine le_antisymm ?_ ?_
    · refine opNorm_le_of_forall_quadForm hS_psd.isHermitian zero_le_one fun u hu ↦ ?_
      have hu_norm : ∑ i : Fin d, u.ofLp i ^ 2 = 1 := by
        have hn : ‖u‖ ^ 2 = 1 := by rw [mem_unitSphere_iff.mp hu, one_pow]
        rw [EuclideanSpace.norm_sq_eq] at hn
        simpa [Real.norm_eq_abs, sq_abs] using hn
      have hquad_S : quadForm S u = ∑ i : Fin d, diagEntry i * u.ofLp i ^ 2 := by
        rw [quadForm_eq_dotProduct]
        simp only [dotProduct, Matrix.mulVec_diagonal, S]
        refine Finset.sum_congr rfl fun i _ ↦ by ring
      rw [abs_of_nonneg (quadForm_nonneg_of_posSemidef hS_psd u), hquad_S]
      calc ∑ i : Fin d, diagEntry i * u.ofLp i ^ 2
          ≤ ∑ i : Fin d, 1 * u.ofLp i ^ 2 := by
            refine Finset.sum_le_sum fun i _ ↦ ?_
            have hdi : diagEntry i ≤ 1 := by dsimp [diagEntry]; split_ifs <;> linarith
            exact mul_le_mul_of_nonneg_right hdi (sq_nonneg _)
        _ = 1 := by simp [hu_norm]
    · let e₀ : EuclideanSpace ℝ (Fin d) := EuclideanSpace.single ⟨0, by omega⟩ 1
      have he₀ : ‖e₀‖ = 1 := by simp [e₀]
      have hq0 : quadForm S e₀ = 1 := by
        rw [quadForm_diagonal_single]
        dsimp [diagEntry]
        split_ifs with hlt
        · rfl
        · omega
      have hle := abs_inner_toEuclideanLin_le_opNorm S e₀ e₀
      rw [← quadForm_def, hq0, he₀, abs_one, mul_one, mul_one] at hle
      exact hle
  have htr_S : S.trace = (k₀ : ℝ) + 1 + ε := by
    simp only [S, diagEntry, Matrix.trace_diagonal]
    have hsplit : (∑ i : Fin d, if i.1 + 1 < d then (1 : ℝ) else ε) =
        (∑ i ∈ Finset.univ.filter (fun i : Fin d ↦ i.1 + 1 < d), (1 : ℝ)) +
        (∑ i ∈ Finset.univ.filter (fun i : Fin d ↦ ¬ (i.1 + 1 < d)), ε) := by
      rw [← Finset.sum_filter_add_sum_filter_not Finset.univ (fun i : Fin d ↦ i.1 + 1 < d)
        (fun i : Fin d ↦ if i.1 + 1 < d then (1 : ℝ) else ε)]
      congr 1
      · refine Finset.sum_congr rfl fun i hi ↦ ?_
        rw [ite_eq_left_iff]; intro h; exact absurd (Finset.mem_filter.mp hi).2 h
      · refine Finset.sum_congr rfl fun i hi ↦ ?_
        rw [ite_eq_right_iff]; intro h; exact absurd h (Finset.mem_filter.mp hi).2
    have hc1 : (Finset.univ.filter (fun i : Fin d ↦ i.1 + 1 < d)).card = k₀ + 1 := by
      have hbij : (Finset.univ.filter (fun i : Fin d ↦ i.1 + 1 < d)).card =
          (Finset.range (k₀ + 1)).card := by
        refine Finset.card_bij (fun i _ ↦ i.1) ?_ ?_ ?_
        · intro i hi
          simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hi
          simp only [Finset.mem_range]; dsimp [d] at hi; omega
        · intro i₁ _ i₂ _ h; exact Fin.ext h
        · intro m hm
          simp only [Finset.mem_range] at hm
          refine ⟨⟨m, by dsimp [d]; omega⟩, ?_, rfl⟩
          simp only [Finset.mem_filter, Finset.mem_univ, true_and]; dsimp [d]; omega
      rw [hbij, Finset.card_range]
    have hc2 : (Finset.univ.filter (fun i : Fin d ↦ ¬ (i.1 + 1 < d))).card = 1 := by
      have heq : Finset.univ.filter (fun i : Fin d ↦ ¬ (i.1 + 1 < d)) =
          {⟨d - 1, by omega⟩} := by
        ext i
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton,
          Fin.ext_iff]
        omega
      rw [heq, Finset.card_singleton]
    rw [hsplit, Finset.sum_const, hc1, Finset.sum_const, hc2, nsmul_eq_mul, nsmul_eq_mul]
    push_cast
    ring
  have heig1_S : orderedEigenvalue S 1 = 1 := by
    rw [orderedEigenvalue_one_eq_opNorm (by omega : 0 < d) hS_psd, hop_S]
  have hr_eff_S : effectiveRank S ≤ (N : ℝ) := by
    rw [effectiveRank_def, htr_S, heig1_S, div_one]
    have hd_cast : (d : ℝ) = (k₀ : ℝ) + 2 := by dsimp [d]; push_cast; ring
    have hdN_cast : (d : ℝ) ≤ (N : ℝ) := by exact_mod_cast hdN
    linarith
  have hidx_eq : max 1 (Nat.floor (κ₀ * Real.log (1 / δ))) = k₀ := by
    rw [hlog_eq, mul_one]
  have hidx_le_N : max 1 (Nat.floor (κ₀ * Real.log (1 / δ))) ≤ N := by
    rw [hidx_eq]
    dsimp [d] at hdN
    omega
  refine ⟨d, N, S, φ, S_err, δ, u₀, hN18, hS_pd, hφ_est, hδ0, hδ1, hu₀_sphere, hr_eff_S,
    hidx_le_N, ?_, ?_, ?_⟩
  · intro μ hμ δ' hδ'0 _hδ'1
    have hemp : {x : Fin N → EuclideanSpace ℝ (Fin d) | ∃ u ∈ unitSphere d,
        γ * marginalVar μ u * Real.sqrt (Real.log (1 / δ') / (N : ℝ)) +
          S_err u ≤ |quadForm (φ x δ' - TauCeti.covMatrix μ) u|} = ∅ := by
      ext x
      simp only [Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false, not_exists, not_and,
        not_le, φ, zero_sub]
      intro u hu
      have hu_norm : ∑ i : Fin d, u.ofLp i ^ 2 = 1 := by
        have hn : ‖u‖ ^ 2 = 1 := by rw [mem_unitSphere_iff.mp hu, one_pow]
        rw [EuclideanSpace.norm_sq_eq] at hn
        simpa [Real.norm_eq_abs, sq_abs] using hn
      have hquad_S : quadForm S u = ∑ i : Fin d, diagEntry i * u.ofLp i ^ 2 := by
        rw [quadForm_eq_dotProduct]
        simp only [dotProduct, Matrix.mulVec_diagonal, S]
        refine Finset.sum_congr rfl fun i _ ↦ by ring
      have hquad_pos : 0 < quadForm S u := by
        rw [hquad_S]
        calc 0 < ε * 1 := by positivity
          _ = ∑ i : Fin d, ε * u.ofLp i ^ 2 := by rw [← Finset.mul_sum, hu_norm]
          _ ≤ ∑ i : Fin d, diagEntry i * u.ofLp i ^ 2 := by
              refine Finset.sum_le_sum fun i _ ↦ ?_
              have hdi : ε ≤ diagEntry i := by
                dsimp [diagEntry]; split_ifs <;> linarith
              exact mul_le_mul_of_nonneg_right hdi (sq_nonneg _)
      have : IsProbabilityMeasure μ := hμ.1
      have hμ_mem2 : MemLp id 2 μ := hμ.2.1
      have hS_sub : (S - TauCeti.covMatrix μ).PosSemidef := hμ.2.2.2
      have hcov_nn : 0 ≤ quadForm (TauCeti.covMatrix μ) u :=
        quadForm_nonneg_of_posSemidef (TauCeti.posSemidef_covMatrix μ hμ_mem2) u
      have hcov_le : quadForm (TauCeti.covMatrix μ) u ≤ quadForm S u := by
        have h := quadForm_nonneg_of_posSemidef hS_sub u
        rw [quadForm_def, map_sub, LinearMap.sub_apply, inner_sub_right] at h
        rw [quadForm_def, quadForm_def]
        linarith
      have hq_neg : quadForm (-TauCeti.covMatrix μ) u = -quadForm (TauCeti.covMatrix μ) u := by
        rw [quadForm_def, quadForm_def, map_neg, LinearMap.neg_apply, inner_neg_right]
      have hγ_nn : 0 ≤ γ * marginalVar μ u * Real.sqrt (Real.log (1 / δ') / (N : ℝ)) :=
        mul_nonneg (mul_nonneg hγ (marginalVar_nonneg μ u)) (Real.sqrt_nonneg _)
      rw [hq_neg, abs_neg, abs_of_nonneg hcov_nn]
      dsimp [S_err]
      linarith
    rw [hemp, measureReal_empty]
    exact hδ'0.le
  · have hquad_u₀ : quadForm S u₀ = ε := by
      rw [quadForm_diagonal_single]
      dsimp [diagEntry]
      split_ifs with hlt
      · omega
      · rfl
    rw [heig1_S, hlog_eq]
    dsimp [S_err, B₁] at hε_lt_B₁ ⊢
    rw [hquad_u₀]
    linarith
  · have hquad_u₀ : quadForm S u₀ = ε := by
      rw [quadForm_diagonal_single]
      dsimp [diagEntry]
      split_ifs with hlt
      · omega
      · rfl
    have htail_ge1 : 1 ≤ tailEigenSum S k₀ := by
      rw [tailEigenSum_def]
      have hsum_split : (∑ i : Fin d, orderedEigenvalue S (i.1 + 1)) =
          (∑ i : Fin d, if i.1 + 1 < k₀ then orderedEigenvalue S (i.1 + 1) else 0) +
          (∑ i : Fin d, if k₀ ≤ i.1 + 1 then orderedEigenvalue S (i.1 + 1) else 0) := by
        rw [← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun i _ ↦ ?_
        split_ifs with h1 h2
        · omega
        · ring
        · ring
        · omega
      have hhead_le : (∑ i : Fin d, if i.1 + 1 < k₀ then orderedEigenvalue S (i.1 + 1) else 0) ≤
          (k₀ : ℝ) - 1 := by
        calc (∑ i : Fin d, if i.1 + 1 < k₀ then orderedEigenvalue S (i.1 + 1) else 0)
            ≤ ∑ i : Fin d, if i.1 + 1 < k₀ then (1 : ℝ) else 0 := by
              refine Finset.sum_le_sum fun i _ ↦ ?_
              split_ifs with hlt
              · calc orderedEigenvalue S (i.1 + 1) ≤ orderedEigenvalue S 1 :=
                      orderedEigenvalue_antitone hS_psd le_rfl (by omega)
                  _ = opNorm S := orderedEigenvalue_one_eq_opNorm (by omega : 0 < d) hS_psd
                  _ ≤ 1 := hop_S.le
              · exact le_rfl
          _ = ((Finset.univ.filter (fun i : Fin d ↦ i.1 + 1 < k₀)).card : ℝ) := by
              rw [Finset.sum_boole]
          _ = ((k₀ - 1 : ℕ) : ℝ) := by
              congr 1
              have hbij : (Finset.univ.filter (fun i : Fin d ↦ i.1 + 1 < k₀)).card =
                  (Finset.range (k₀ - 1)).card := by
                refine Finset.card_bij (fun i _ ↦ i.1) ?_ ?_ ?_
                · intro i hi
                  simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hi
                  simp only [Finset.mem_range]; omega
                · intro i₁ _ i₂ _ h; exact Fin.ext h
                · intro m hm
                  simp only [Finset.mem_range] at hm
                  refine ⟨⟨m, by dsimp [d]; omega⟩, ?_, rfl⟩
                  simp only [Finset.mem_filter, Finset.mem_univ, true_and]; omega
              rw [hbij, Finset.card_range]
          _ = (k₀ : ℝ) - 1 := by rw [Nat.cast_sub (by omega : 1 ≤ k₀)]; simp
      rw [sum_orderedEigenvalue_eq_trace hS_psd.isHermitian, htr_S] at hsum_split
      linarith
    rw [hidx_eq, hlog_eq, hquad_u₀]
    dsimp [S_err, B₂] at hsqrt_ε_lt_B₂ ⊢
    rw [hquad_u₀]
    have hgt_half : (1 / 2 : ℝ) ≤ orderedEigenvalue S k₀ := by
      have hle_sum : (∑ i : Fin d, if i.1 + 1 ≤ k₀ then orderedEigenvalue S (i.1 + 1)
          else 0) + (∑ i : Fin d, if k₀ < i.1 + 1 then orderedEigenvalue S (i.1 + 1)
          else 0) = S.trace := by
        rw [← Finset.sum_add_distrib, ← sum_orderedEigenvalue_eq_trace hS_psd.isHermitian]
        refine Finset.sum_congr rfl fun i _ ↦ ?_
        by_cases h : i.1 + 1 ≤ k₀
        · have hnot : ¬ (k₀ < i.1 + 1) := by omega
          simp [h, hnot]
        · have hgt : k₀ < i.1 + 1 := by omega
          simp [h, hgt]
      have hlt_le : (∑ i : Fin d, if i.1 + 1 ≤ k₀ then orderedEigenvalue S (i.1 + 1)
          else 0) ≤ (k₀ : ℝ) := by
        calc (∑ i : Fin d, if i.1 + 1 ≤ k₀ then orderedEigenvalue S (i.1 + 1) else 0)
            ≤ ∑ i : Fin d, if i.1 + 1 ≤ k₀ then (1 : ℝ) else 0 := by
              refine Finset.sum_le_sum fun i _ ↦ ?_
              split_ifs with hle
              · calc orderedEigenvalue S (i.1 + 1) ≤ orderedEigenvalue S 1 :=
                      orderedEigenvalue_antitone hS_psd le_rfl (by omega)
                  _ = opNorm S := orderedEigenvalue_one_eq_opNorm (by omega : 0 < d) hS_psd
                  _ ≤ 1 := hop_S.le
              · exact le_rfl
          _ = ((Finset.univ.filter (fun i : Fin d ↦ i.1 + 1 ≤ k₀)).card : ℝ) := by
              rw [Finset.sum_boole]
          _ = (k₀ : ℝ) := by
              congr 1
              have hbij : (Finset.univ.filter (fun i : Fin d ↦ i.1 + 1 ≤ k₀)).card =
                  (Finset.range k₀).card := by
                refine Finset.card_bij (fun i _ ↦ i.1) ?_ ?_ ?_
                · intro i hi
                  simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hi
                  simp only [Finset.mem_range]; omega
                · intro i₁ _ i₂ _ h; exact Fin.ext h
                · intro m hm
                  simp only [Finset.mem_range] at hm
                  refine ⟨⟨m, by dsimp [d]; omega⟩, ?_, rfl⟩
                  simp only [Finset.mem_filter, Finset.mem_univ, true_and]; omega
              rw [hbij, Finset.card_range]
      have htail_le : (∑ i : Fin d, if k₀ < i.1 + 1 then orderedEigenvalue S (i.1 + 1)
          else 0) ≤ 2 * orderedEigenvalue S k₀ := by
        calc (∑ i : Fin d, if k₀ < i.1 + 1 then orderedEigenvalue S (i.1 + 1) else 0)
            ≤ ∑ i : Fin d, if k₀ < i.1 + 1 then orderedEigenvalue S k₀ else 0 := by
              refine Finset.sum_le_sum fun i _ ↦ ?_
              split_ifs with hgt
              · exact orderedEigenvalue_antitone hS_psd (by omega) (by omega)
              · exact le_rfl
          _ = ((Finset.univ.filter (fun i : Fin d ↦ k₀ < i.1 + 1)).card : ℝ) *
                orderedEigenvalue S k₀ := by
              rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul]
          _ = 2 * orderedEigenvalue S k₀ := by
              congr 1
              have hcard : (Finset.univ.filter (fun i : Fin d ↦ k₀ < i.1 + 1)).card = 2 := by
                have heq : Finset.univ.filter (fun i : Fin d ↦ k₀ < i.1 + 1) =
                    {⟨k₀, by dsimp [d]; omega⟩, ⟨k₀ + 1, by dsimp [d]; omega⟩} := by
                  ext i
                  simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert,
                    Finset.mem_singleton, Fin.ext_iff]
                  have hi_lt : i.1 < k₀ + 2 := i.2
                  omega
                rw [heq, Finset.card_pair]
                intro h
                have := congrArg Fin.val h
                dsimp at this
                omega
              rw [hcard]; norm_num
      linarith
    have hmax_ge_half : Real.sqrt (1 / 2) ≤
        max (Real.sqrt ε) (Real.sqrt (orderedEigenvalue S k₀)) :=
      (Real.sqrt_le_sqrt hgt_half).trans (le_max_right _ _)
    have hsqrt_tail : Real.sqrt (1 / (N : ℝ)) ≤ Real.sqrt (tailEigenSum S k₀ / (N : ℝ)) := by
      gcongr
    have hε_le_sqrt_half : (3 / 2 : ℝ) * ε ≤ Real.sqrt (1 / 2) * (3 / 2 * Real.sqrt ε) := by
      have hsq : Real.sqrt ε ≤ Real.sqrt (1 / 2) := Real.sqrt_le_sqrt hε_le_half
      have hprod : ε ≤ Real.sqrt (1 / 2) * Real.sqrt ε := by
        calc ε = Real.sqrt ε * Real.sqrt ε := (Real.mul_self_sqrt hε_pos.le).symm
          _ ≤ Real.sqrt (1 / 2) * Real.sqrt ε := by gcongr
      linarith
    have hprod : Real.sqrt (1 / 2) * Real.sqrt (1 / (N : ℝ)) ≤
        max (Real.sqrt ε) (Real.sqrt (orderedEigenvalue S k₀)) *
          Real.sqrt (tailEigenSum S k₀ / (N : ℝ)) := by gcongr
    have hnn : 0 ≤ ε * Real.sqrt (1 / (N : ℝ)) := by positivity
    have hsqrt_half_pos : 0 < Real.sqrt (1 / 2) := Real.sqrt_pos.mpr (by norm_num)
    have hlt_step : Real.sqrt (1 / 2) * (3 / 2 * Real.sqrt ε) <
        Real.sqrt (1 / 2) * (κ_low * Real.sqrt (1 / (N : ℝ))) :=
      mul_lt_mul_of_pos_left hsqrt_ε_lt_B₂ hsqrt_half_pos
    calc (3 / 2 : ℝ) * ε ≤ Real.sqrt (1 / 2) * (3 / 2 * Real.sqrt ε) := hε_le_sqrt_half
      _ < Real.sqrt (1 / 2) * (κ_low * Real.sqrt (1 / (N : ℝ))) := hlt_step
      _ = κ_low * (Real.sqrt (1 / 2) * Real.sqrt (1 / (N : ℝ))) := by ring
      _ ≤ κ_low * (ε * Real.sqrt (1 / (N : ℝ)) +
            max (Real.sqrt ε) (Real.sqrt (orderedEigenvalue S k₀)) *
              Real.sqrt (tailEigenSum S k₀ / (N : ℝ))) := by
          gcongr
          linarith

/-- Case-1 counterexample showing that replacing the direction-dependent excess error `S_err(u)`
in Theorem `thm:second_main_result` (`main.tex:235-253`) by a fixed constant `2` fails for every
`γ ≥ 0`, `c₁ > 0`, `κ_low > 0`, and `κ₀`: taking `S = I_d` for sufficiently large `d` and the zero
estimator `φ _ _ := 0`, every `μ ∈ covClassLe I_d` satisfies `σ²_μ(u) ≤ 1 < 2` on `S^{d-1}`, so the
failure event is empty while both conclusion lower bounds exceed `2`. -/
theorem counterexample_literal_second_main_result_const_err
    {γ c₁ κ_low κ₀ : ℝ} (hγ : 0 ≤ γ) (hc₁ : 0 < c₁) (hκ_low : 0 < κ_low) :
    ∃ (d : ℕ) (S : Matrix (Fin d) (Fin d) ℝ)
      (φ : (Fin 18 → EuclideanSpace ℝ (Fin d)) → ℝ → Matrix (Fin d) (Fin d) ℝ)
      (δ : ℝ) (u₀ : EuclideanSpace ℝ (Fin d)),
      0 < d ∧ S.PosDef ∧ IsCovEstimator φ ∧ 0 < δ ∧ δ < 1 ∧ u₀ ∈ unitSphere d ∧
      (∀ μ ∈ covClassLe S, ∀ δ' : ℝ, 0 < δ' → δ' < 1 →
        (Measure.pi fun _ : Fin 18 ↦ μ).real
          {x | ∃ u ∈ unitSphere d,
            γ * marginalVar μ u * Real.sqrt (Real.log (1 / δ') / 18) + 2 ≤
            |quadForm (φ x δ' - TauCeti.covMatrix μ) u|} ≤ δ') ∧
      (2 : ℝ) < c₁ * orderedEigenvalue S 1 * Real.sqrt (Real.log (1 / δ) / 18) ∧
      (2 : ℝ) < κ_low * (quadForm S u₀ * Real.sqrt (Real.log (1 / δ) / 18) +
        max (Real.sqrt (quadForm S u₀))
          (Real.sqrt (orderedEigenvalue S (max 1 (Nat.floor (κ₀ * Real.log (1 / δ)))))) *
        Real.sqrt (tailEigenSum S (max 1 (Nat.floor (κ₀ * Real.log (1 / δ)))) / 18)) := by
  set L : ℝ := 18 * (2 / c₁) ^ 2 + 1
  have hL_pos : 0 < L := by positivity
  set δ : ℝ := Real.exp (-L)
  have hδ0 : 0 < δ := Real.exp_pos (-L)
  have hδ1 : δ < 1 := Real.exp_lt_one_iff.mpr (by linarith)
  have hlog_eq : Real.log (1 / δ) = L := by
    simp only [δ, one_div, ← Real.exp_neg, neg_neg, Real.log_exp]
  set k₀ : ℕ := max 1 (Nat.floor (κ₀ * Real.log (1 / δ)))
  have hk₀_pos : 1 ≤ k₀ := le_max_left 1 _
  set m : ℕ := Nat.ceil (18 * (2 / κ_low) ^ 2) + 1
  have hm_pos : 1 ≤ m := by dsimp [m]; omega
  set d : ℕ := k₀ + m
  have hd_pos : 0 < d := by omega
  set S : Matrix (Fin d) (Fin d) ℝ := 1
  have hS_pd : S.PosDef := Matrix.PosDef.one
  let φ : (Fin 18 → EuclideanSpace ℝ (Fin d)) → ℝ → Matrix (Fin d) (Fin d) ℝ := fun _ _ ↦ 0
  have hφ_est : IsCovEstimator φ := fun _ _ _ _ ↦ Matrix.PosSemidef.zero
  set u₀ : EuclideanSpace ℝ (Fin d) := EuclideanSpace.single ⟨0, hd_pos⟩ 1
  have hu₀_sphere : u₀ ∈ unitSphere d := by simp [mem_unitSphere_iff, u₀]
  refine ⟨d, S, φ, δ, u₀, hd_pos, hS_pd, hφ_est, hδ0, hδ1, hu₀_sphere, ?_, ?_, ?_⟩
  · intro μ hμ δ' hδ'0 _hδ'1
    have hemp : {x : Fin 18 → EuclideanSpace ℝ (Fin d) | ∃ u ∈ unitSphere d,
        γ * marginalVar μ u * Real.sqrt (Real.log (1 / δ') / 18) + 2 ≤
          |quadForm (φ x δ' - TauCeti.covMatrix μ) u|} = ∅ := by
      ext x
      simp only [Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false, not_exists, not_and,
        not_le, φ, zero_sub]
      intro u hu
      have : IsProbabilityMeasure μ := hμ.1
      have hvar_eq : marginalVar μ u = quadForm (TauCeti.covMatrix μ) u :=
        marginalVar_eq_quadForm_covMatrix hμ.2.1 hμ.2.2.1 u
      have hvar_nn : 0 ≤ marginalVar μ u := marginalVar_nonneg μ u
      have hvar_le1 : marginalVar μ u ≤ 1 := by
        have hpsd := quadForm_nonneg_of_posSemidef hμ.2.2.2 u
        rw [quadForm_def, map_sub, LinearMap.sub_apply, inner_sub_right] at hpsd
        have hq1 : ⟪u, S.toEuclideanLin u⟫ = 1 := by
          simp only [S, toEuclideanLin_one_apply, real_inner_self_eq_norm_sq,
            mem_unitSphere_iff.mp hu, one_pow]
        rw [hvar_eq, quadForm_def]
        linarith
      have hq_neg : quadForm (-TauCeti.covMatrix μ) u = -quadForm (TauCeti.covMatrix μ) u := by
        rw [quadForm_def, quadForm_def, map_neg, LinearMap.neg_apply, inner_neg_right]
      have hγ_nn : 0 ≤ γ * marginalVar μ u * Real.sqrt (Real.log (1 / δ') / 18) :=
        mul_nonneg (mul_nonneg hγ hvar_nn) (Real.sqrt_nonneg _)
      rw [hq_neg, abs_neg, ← hvar_eq, abs_of_nonneg hvar_nn]
      linarith
    rw [hemp, measureReal_empty]
    exact hδ'0.le
  · have heig1 : orderedEigenvalue S 1 = 1 := orderedEigenvalue_one_of_mem le_rfl (by omega)
    rw [heig1, mul_one, hlog_eq]
    have h1 : (2 / c₁) ^ 2 < L / 18 := by
      dsimp only [L]
      linarith
    have hsqrt : 2 / c₁ < Real.sqrt (L / 18) := by
      rw [← Real.sqrt_sq (by positivity : 0 ≤ 2 / c₁)]
      exact Real.sqrt_lt_sqrt (by positivity) h1
    calc (2 : ℝ) = c₁ * (2 / c₁) := by field_simp [hc₁.ne']
      _ < c₁ * Real.sqrt (L / 18) := mul_lt_mul_of_pos_left hsqrt hc₁
  · have hquad_u₀ : quadForm S u₀ = 1 := by
      simp [S, quadForm_def, mem_unitSphere_iff.mp hu₀_sphere]
    have heig_k₀ : orderedEigenvalue S k₀ = 1 :=
      orderedEigenvalue_one_of_mem hk₀_pos (by omega)
    have htail_k₀ : tailEigenSum S k₀ = ((m + 1 : ℕ) : ℝ) := by
      rw [tailEigenSum_one_of_mem hk₀_pos (by omega)]
      congr 1
      dsimp [d]
      omega
    rw [hquad_u₀, heig_k₀, htail_k₀, Real.sqrt_one, max_self, one_mul, one_mul]
    have htail_gt : 18 * (2 / κ_low) ^ 2 < ((m + 1 : ℕ) : ℝ) := by
      have hceil : 18 * (2 / κ_low) ^ 2 ≤ (Nat.ceil (18 * (2 / κ_low) ^ 2) : ℝ) :=
        Nat.le_ceil _
      have hm_gt : (Nat.ceil (18 * (2 / κ_low) ^ 2) : ℝ) < ((m + 1 : ℕ) : ℝ) := by
        exact_mod_cast (by dsimp [m]; omega : Nat.ceil (18 * (2 / κ_low) ^ 2) < m + 1)
      linarith
    have hsqrt : 2 / κ_low < Real.sqrt (((m + 1 : ℕ) : ℝ) / 18) := by
      have h1 : (2 / κ_low) ^ 2 < ((m + 1 : ℕ) : ℝ) / 18 := by linarith
      rw [← Real.sqrt_sq (by positivity : 0 ≤ 2 / κ_low)]
      exact Real.sqrt_lt_sqrt (by positivity) h1
    have hlog_nn : 0 ≤ Real.sqrt (Real.log (1 / δ) / 18) := Real.sqrt_nonneg _
    calc (2 : ℝ) = κ_low * (2 / κ_low) := by field_simp [hκ_low.ne']
      _ < κ_low * (Real.sqrt (Real.log (1 / δ) / 18) +
            Real.sqrt (((m + 1 : ℕ) : ℝ) / 18)) := by
          refine mul_lt_mul_of_pos_left ?_ hκ_low
          linarith

end Papers.arxiv_2402_08288
