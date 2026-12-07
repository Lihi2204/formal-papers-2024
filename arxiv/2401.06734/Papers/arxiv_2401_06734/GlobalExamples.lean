module

/- Source paper attribution (adapted work):
Adapted (AI-generated Lean 4 formalization) from: Shuvojit Mondal and Nandadulal Bairagi,
"On the stability of fractional order Leslie-Gower type model with non-monotone functional
response of intermediate predator", arXiv:2401.06734 (v2), https://arxiv.org/abs/2401.06734.
Original paper copyright (c) 2024 Shuvojit Mondal and Nandadulal Bairagi, licensed under CC BY 4.0
(https://creativecommons.org/licenses/by/4.0/), provided without warranties (Section 5 of
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements and
proofs translated and formalized in Lean 4; no endorsement by the original authors is implied.
See README.md. -/


public import Papers.arxiv_2401_06734.VolterraLyapunov
public import Papers.arxiv_2401_06734.LocalStability
public import Papers.arxiv_2401_06734.GlobalStability

/-!
# Theorem 5 Counterexamples and Section 4 Example 5 (`arXiv:2401.06734v2`)

Formalizes the concrete counterexample `thm5CounterexampleDimParams` demonstrating that the
printed Theorem 5 inequalities hold strictly while the Volterra–Goh Lyapunov
derivative pairing takes strictly positive values on `posOctant`, the literal Case-2 disproof
`thm5_global_stability_refutation` showing `thm5InstabilityDimParams` satisfies `\label{cond_2}`
strictly while $E^*$ is unstable (hence not Lyapunov stable and not globally asymptotically stable)
for all $m \in (0, 1]$ (including $m = 1$), standing-hypothesis non-vacuity
`thm5_standing_hypotheses_nonvacuous`, and the complete analysis of Section 4, Example 5
(`example5DimParams`).

## Main declarations

- `thm5Counterexample_unique_interiorEq`: existence and uniqueness of $E^*$ for
  `thm5CounterexampleDimParams`.
- `thm5Counterexample_globalStabilityCondPaper_and_pos_deriv`: proof that `\label{cond_2}` holds
  strictly at $E^*$ while `P.volterraLyapunovPairing` is strictly positive at $(x^*, y^* + 1, 2)$.
- `thm5InstabilityDimParams`, `thm5Instability_unique_interiorEq`,
  `thm5_global_stability_refutation`, `thm5_standing_hypotheses_nonvacuous`: literal Case-2
  refutation of Theorem 5 and Remark 1 for all
  $m \in (0, 1]$ on both dimensionless and dimensional systems, plus non-vacuity.
- `example5_unique_interiorEq_and_conds`: Section 4, Example 5 (`example5DimParams`), proving
  unique coexistence ($x^* \in (31/40, 39/50)$, $z^* \in (3, 4)$), strict satisfaction of both
  `\label{cond_2}` and the cubic Routh–Hurwitz conditions, and positive Volterra–Goh pairing at
  $(x^*, y^* + 1/100, z^* + 1/100)$.

## Source correspondence

- Source: `Paper_6_Arxiv_January_24.tex` (`arXiv:2401.06734v2`,
  Section 3 lines 531–596, Section 4 Example 5 lines 661–670).
- In Example 5 (`example5DimParams`), line 670 prints $\alpha = 1/(b^2(c + c/(4b) + r)) = 0.6330$
  using $c$ in place of $\beta$, whereas the paper's Theorem 2 and Theorem 5 define
  $\alpha = 1/(b^2(\beta + \beta/(4b) + r))$ (`Params.α`); both give `GlobalStabilityCondPaper`
  strictly negative, while the exact Volterra–Goh pairing is still locally indefinite near $E^*$.
-/

public section

open PaperLib Set

namespace Papers.arxiv_2401_06734

/-! ### 5. Counterexample to Paper Condition `\label{cond_2}` (`thm5CounterexampleDimParams`) -/

private lemma thm5Counterexample_params_vals :
    let P := thm5CounterexampleDimParams.toParams
    P.a = 10 ∧ P.b = 1 / 50 ∧ P.c = 1 ∧ P.d = 2 ∧ P.p = 1 ∧ P.q = 3081 / 100 ∧
      P.r = 20 ∧ P.s = 1 / 10 ∧ P.β = 10 ∧ P.ystar = 1081 / 100 := by
  intro P
  have hf : thm5CounterexampleDimParams.a₀ = 1 ∧ thm5CounterexampleDimParams.b₀ = 1 / 10 ∧
      thm5CounterexampleDimParams.v₀ = 1 ∧ thm5CounterexampleDimParams.v₁ = 10 ∧
      thm5CounterexampleDimParams.v₂ = 1 ∧ thm5CounterexampleDimParams.v₃ = 3081 / 100 ∧
      thm5CounterexampleDimParams.d₁ = 1000 ∧ thm5CounterexampleDimParams.d₂ = 20 ∧
      thm5CounterexampleDimParams.d₃ = 200 ∧ thm5CounterexampleDimParams.a₁ = 1 / 50 ∧
      thm5CounterexampleDimParams.c₃ = 1 / 10 :=
    ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
  obtain ⟨ha₀, hb₀, hv₀, hv₁, hv₂, hv₃, hd₁, hd₂, hd₃, ha₁, hc₃⟩ := hf
  have ha : P.a = 10 := by rw [DimParams.toParams_a, hb₀, hd₁, ha₀]; norm_num
  have hb : P.b = 1 / 50 := by rw [DimParams.toParams_b, ha₁, ha₀]; norm_num
  have hc : P.c = 1 := by rw [DimParams.toParams_c, hb₀, hv₁, ha₀]; norm_num
  have hd : P.d = 2 := by rw [DimParams.toParams_d, hd₂, hv₀, hb₀, ha₀]; norm_num
  have hp : P.p = 1 := by rw [DimParams.toParams_p, hc₃, ha₀, hb₀, hv₀, hv₂]; norm_num
  have hq : P.q = 3081 / 100 := by rw [DimParams.toParams_q, hv₃, hv₂]; norm_num
  have hr : P.r = 20 := by rw [DimParams.toParams_r, hd₃, hv₀, hb₀, ha₀]; norm_num
  have hs : P.s = 1 / 10 := by rw [DimParams.toParams_s, hb₀, ha₀]; norm_num
  exact ⟨ha, hb, hc, hd, hp, hq, hr, hs,
    by rw [Params.β_def, hc, hs]; norm_num, by rw [Params.ystar_def, hq, hp, hr]; norm_num⟩

private lemma unique_interiorEq_of_cubic_sign {P : Params} (hP : P.IsPositive)
    (ha13 : 1 / 3 ≤ P.a) (hy : 0 < P.ystar) {lo hi : ℝ} (hlo0 : 0 ≤ lo) (hlohi : lo ≤ hi)
    (hhi1 : hi ≤ 1) (hf_lo : P.interiorCubic lo < 0) (hf_hi : 0 < P.interiorCubic hi)
    (hb_all : ∀ x ∈ Ioo lo hi, P.b < P.c * x / (P.a + x ^ 2)) :
    ∃! ustar : Fin 3 → ℝ, P.IsInteriorEq ustar := by
  have hcub_cont : Continuous P.interiorCubic := by
    rw [show P.interiorCubic = fun x ↦ x ^ 3 - x ^ 2 + P.a * x + (P.s * P.ystar - P.a) from
      funext P.interiorCubic_def]
    fun_prop
  obtain ⟨xstar, hx_Icc, hcub_x⟩ :=
    intermediate_value_Icc hlohi hcub_cont.continuousOn ⟨hf_lo.le, hf_hi.le⟩
  have hx_lo : lo < xstar := lt_of_le_of_ne hx_Icc.1 fun h ↦ by linarith [h ▸ hcub_x]
  have hx_hi : xstar < hi := lt_of_le_of_ne hx_Icc.2 fun h ↦ by linarith [h ▸ hcub_x]
  have heq_wit : P.IsInteriorEq ![xstar, P.ystar, P.zstarOf xstar] :=
    (isInteriorEq_iff_coords hP).mpr ⟨hy, rfl,
      by simp only [Matrix.cons_val_zero]; exact ⟨hlo0.trans_lt hx_lo, hx_hi.trans_le hhi1⟩,
      hcub_x, hb_all xstar ⟨hx_lo, hx_hi⟩, rfl⟩
  exact ⟨![xstar, P.ystar, P.zstarOf xstar], heq_wit,
    fun v hv ↦ isInteriorEq_unique_of_one_third_le hP ha13 hv heq_wit⟩

/-- **Existence and uniqueness of the interior equilibrium for `thm5CounterexampleDimParams`**:
`P = thm5CounterexampleDimParams.toParams` ($a = 10 \ge 1 / 3$) admits a unique interior
equilibrium $E^*$ with $x^* \in (8 / 10, 1)$, $y^* = 1081 / 100$. -/
theorem thm5Counterexample_unique_interiorEq :
    let P := thm5CounterexampleDimParams.toParams
    ∃! ustar : Fin 3 → ℝ, P.IsInteriorEq ustar := by
  have hP := thm5CounterexampleDimParams_isPositive.toParams
  have hvals := thm5Counterexample_params_vals
  generalize thm5CounterexampleDimParams.toParams = P at hP hvals ⊢
  obtain ⟨ha, hb, hc, _, _, _, _, hs, _, hy⟩ := hvals
  refine unique_interiorEq_of_cubic_sign hP (by rw [ha]; norm_num) (by rw [hy]; norm_num)
    (by norm_num) (by norm_num : (8 / 10 : ℝ) ≤ 1) le_rfl
    (by rw [Params.interiorCubic_def, ha, hs, hy]; norm_num)
    (by rw [Params.interiorCubic_def, ha, hs, hy]; norm_num) fun x hx ↦ ?_
  rw [ha, hb, hc, lt_div_iff₀ (by positivity)]; nlinarith [hx.1, hx.2]

/-- **Counterexample to Theorem 5 / `\label{cond_2}` (`arXiv:2401.06734v2`, Section 3)**:
for `thm5CounterexampleDimParams.toParams`, all three printed inequalities of `\label{cond_2}`
(`P.GlobalStabilityCondPaper ustar`) hold strictly at $E^*$, yet at $(x^*, y^* + 1, 2)$ the
exact Volterra–Goh Lyapunov derivative pairing is strictly positive. -/
theorem thm5Counterexample_globalStabilityCondPaper_and_pos_deriv :
    let P := thm5CounterexampleDimParams.toParams
    ∀ ustar : Fin 3 → ℝ, P.IsInteriorEq ustar →
      P.GlobalStabilityCondPaper ustar ∧
        ∃ u ∈ posOctant, 0 < P.volterraLyapunovPairing ustar u := by
  intro P ustar hustar
  have hP : P.IsPositive := thm5CounterexampleDimParams_isPositive.toParams
  obtain ⟨ha, hb, hc, hd, hp, hq, hr, hs, hβ, hy⟩ := thm5Counterexample_params_vals
  obtain ⟨_, hu1, hx_Ioo, _, _, hu2⟩ := (isInteriorEq_iff_coords hP).mp hustar
  have hα : P.α = 500 / 31 := by rw [Params.α_def, hb, hβ, hr]; norm_num
  rw [Params.globalStabilityCondPaper_iff]
  have hcond1 : 2 * P.s * ustar 1 / (P.a * (ustar 0 ^ 2 + P.a)) + P.s / (2 * P.a ^ 2) - 1 < 0 := by
    rw [ha, hs, hu1, hy]
    have : 2 * (1 / 10 : ℝ) * (1081 / 100) / (10 * (ustar 0 ^ 2 + 10)) ≤ 1 / 40 := by
      rw [div_le_div_iff₀ (by positivity) (by norm_num)]; nlinarith [sq_nonneg (ustar 0)]
    linarith
  have hcond3 : P.q / (4 * P.b * P.r * P.α * (P.q - P.p * (P.β + P.β / (4 * P.b) + P.r))) -
      (ustar 0 ^ 2 + P.a) / (P.a * P.β * (P.β + P.β / (4 * P.b) + P.d)) < 0 := by
    rw [ha, hb, hd, hp, hq, hr, hβ, hα]
    have : 0 < (ustar 0 ^ 2 + 10) / (10 * 10 * (10 + 10 / (4 * (1 / 50)) + 2)) := by positivity
    linarith [show (3081 / 100 : ℝ) / (4 * (1 / 50) * 20 * (500 / 31) *
      (3081 / 100 - 1 * (10 + 10 / (4 * (1 / 50)) + 20))) < 0 by norm_num]
  have hcond2 : (P.c * ustar 0 - P.b * (ustar 0 ^ 2 + P.a)) / (P.a * P.β * P.d) +
      P.s / (2 * P.a ^ 2) +
      (1 / 2) * (P.q / (4 * P.b * P.r * P.α * (P.q - P.p * (P.β + P.β / (4 * P.b) + P.r))) -
        (ustar 0 ^ 2 + P.a) / (P.a * P.β * (P.β + P.β / (4 * P.b) + P.d))) < 0 := by
    rw [ha, hb, hc, hd, hp, hq, hr, hs, hβ, hα]
    have : 0 < (ustar 0 ^ 2 + 10) / (10 * 10 * (10 + 10 / (4 * (1 / 50)) + 2)) := by positivity
    nlinarith [hx_Ioo.2, sq_nonneg (ustar 0)]
  let v : Fin 3 → ℝ := ![ustar 0, ustar 1 + 1, 2]
  have hv_pos : v ∈ posOctant := by
    dsimp only [v]; simp only [mem_posOctant_iff, Fin.isValue, Matrix.cons_val_zero,
      Matrix.cons_val_one, Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons]
    exact ⟨hustar.1.1, by linarith [hustar.1.2.1], by norm_num⟩
  refine ⟨⟨hcond1, hcond2, hcond3⟩, v, hv_pos, ?_⟩
  rw [hP.volterraLyapunovPairing_eq_of_isInteriorEq hustar hv_pos]
  change 0 < (P.s * ustar 1 * (ustar 0 + ustar 0) /
        ((ustar 0 ^ 2 + P.a) * (ustar 0 ^ 2 + P.a)) - 1) * (ustar 0 - ustar 0) ^ 2 -
      (P.s * ustar 0 * ustar 0 / (P.a * (ustar 0 ^ 2 + P.a))) *
        (ustar 0 - ustar 0) * (ustar 1 + 1 - ustar 1) +
      ((ustar 0 ^ 2 + P.a) * ustar 2 / (P.a * P.β * (ustar 1 + 1 + P.d) * (ustar 1 + P.d))) *
        (ustar 1 + 1 - ustar 1) ^ 2 +
      (P.q * 2 / (ustar 1 + 1 + P.r) -
        (ustar 0 ^ 2 + P.a) / (P.a * P.β * (ustar 1 + 1 + P.d))) *
        (ustar 1 + 1 - ustar 1) * (2 - ustar 2)
  have hz_lt : ustar 2 < 2 := by
    rw [hu2, Params.zstarOf_def, ha, hb, hc, hd, hy]
    have : (1 : ℝ) * ustar 0 / (10 + ustar 0 ^ 2) < 1 / 10 := by
      rw [div_lt_div_iff₀ (by positivity) (by norm_num)]; nlinarith [hx_Ioo.1, hx_Ioo.2]
    nlinarith
  have ht1 : 0 < (ustar 0 ^ 2 + P.a) * ustar 2 /
      (P.a * P.β * (ustar 1 + 1 + P.d) * (ustar 1 + P.d)) := by
    have := hP.a_pos; have := hP.β_pos; have := hP.d_pos
    have := hustar.1.2.1; have := hustar.1.2.2; positivity
  have ht2 : 0 < P.q * 2 / (ustar 1 + 1 + P.r) -
      (ustar 0 ^ 2 + P.a) / (P.a * P.β * (ustar 1 + 1 + P.d)) := by
    rw [ha, hd, hq, hr, hβ, hu1, hy]
    have h1 : 1 / 10 < (3081 / 100 : ℝ) * 2 / (1081 / 100 + 1 + 20) := by norm_num
    have h2 : (ustar 0 ^ 2 + 10) / (10 * 10 * (1081 / 100 + 1 + 2)) < 1 / 10 := by
      rw [div_lt_div_iff₀ (by norm_num) (by norm_num)]; nlinarith [hx_Ioo.1, hx_Ioo.2]
    linarith
  nlinarith only [ht1, ht2, hz_lt]

/-! ### 6. Section 4 Example 5 (`example5DimParams`) -/

private lemma example5_params_vals :
    let P := example5DimParams.toParams
    P.a = 6250 / 2209 ∧ P.b = 21 / 94 ∧ P.c = 5000 / 2209 ∧ P.d = 25000 / 2209 ∧
      P.p = 103823 / 1012500 ∧ P.q = 200 / 81 ∧ P.r = 50000 / 2209 ∧ P.s = 25 / 47 ∧
      P.β = 200 / 47 ∧ P.ystar = 150000 / 103823 := by
  intro P
  have hf : example5DimParams.a₀ = 47 / 100 ∧ example5DimParams.b₀ = 25 / 100 ∧
      example5DimParams.v₀ = 1 ∧ example5DimParams.v₁ = 2 ∧
      example5DimParams.v₂ = 405 / 1000 ∧ example5DimParams.v₃ = 1 ∧
      example5DimParams.d₁ = 10 ∧ example5DimParams.d₂ = 10 ∧
      example5DimParams.d₃ = 20 ∧ example5DimParams.a₁ = 105 / 1000 ∧
      example5DimParams.c₃ = 47 / 1000 :=
    ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
  obtain ⟨ha₀, hb₀, hv₀, hv₁, hv₂, hv₃, hd₁, hd₂, hd₃, ha₁, hc₃⟩ := hf
  have ha : P.a = 6250 / 2209 := by rw [DimParams.toParams_a, hb₀, hd₁, ha₀]; norm_num
  have hb : P.b = 21 / 94 := by rw [DimParams.toParams_b, ha₁, ha₀]; norm_num
  have hc : P.c = 5000 / 2209 := by rw [DimParams.toParams_c, hb₀, hv₁, ha₀]; norm_num
  have hd : P.d = 25000 / 2209 := by rw [DimParams.toParams_d, hd₂, hv₀, hb₀, ha₀]; norm_num
  have hp : P.p = 103823 / 1012500 := by
    rw [DimParams.toParams_p, hc₃, ha₀, hb₀, hv₀, hv₂]; norm_num
  have hq : P.q = 200 / 81 := by rw [DimParams.toParams_q, hv₃, hv₂]; norm_num
  have hr : P.r = 50000 / 2209 := by rw [DimParams.toParams_r, hd₃, hv₀, hb₀, ha₀]; norm_num
  have hs : P.s = 25 / 47 := by rw [DimParams.toParams_s, hb₀, ha₀]; norm_num
  exact ⟨ha, hb, hc, hd, hp, hq, hr, hs,
    by rw [Params.β_def, hc, hs]; norm_num, by rw [Params.ystar_def, hq, hp, hr]; norm_num⟩

private lemma example5_coord_bounds {ustar : Fin 3 → ℝ}
    (hustar : example5DimParams.toParams.IsInteriorEq ustar) :
    (31 / 40 < ustar 0 ∧ ustar 0 < 39 / 50) ∧
      ((31 / 40 : ℝ) ^ 2 < ustar 0 ^ 2 ∧ ustar 0 ^ 2 < (39 / 50 : ℝ) ^ 2) ∧
      (3 < ustar 2 ∧ ustar 2 < 4) ∧ ((9 : ℝ) < ustar 2 ^ 2 ∧ ustar 2 ^ 2 < 16) := by
  have hP := example5DimParams_isPositive.toParams
  have hvals := example5_params_vals
  generalize example5DimParams.toParams = P at hP hvals hustar ⊢
  obtain ⟨ha, hb, hc, hd, _, _, _, hs, _, hy⟩ := hvals
  obtain ⟨_, _, _, hcub_u, _, hu2⟩ := (isInteriorEq_iff_coords hP).mp hustar
  have hcub_lo : P.interiorCubic (31 / 40) < 0 := by
    rw [Params.interiorCubic_def, ha, hs, hy]; norm_num
  have hcub_hi : 0 < P.interiorCubic (39 / 50) := by
    rw [Params.interiorCubic_def, ha, hs, hy]; norm_num
  have hu0_lo : 31 / 40 < ustar 0 := by
    by_contra hle; push Not at hle; rw [Params.interiorCubic_def] at hcub_u hcub_lo
    nlinarith [sq_nonneg (ustar 0), sq_nonneg (ustar 0 - 31 / 40)]
  have hu0_hi : ustar 0 < 39 / 50 := by
    by_contra hge; push Not at hge; rw [Params.interiorCubic_def] at hcub_u hcub_hi
    nlinarith [sq_nonneg (ustar 0), sq_nonneg (39 / 50 - ustar 0)]
  have hz_bds : 3 < ustar 2 ∧ ustar 2 < 4 := by
    rw [hu2, Params.zstarOf_def, ha, hb, hc, hd, hy]
    have h1 : 50 / 100 < (5000 / 2209 : ℝ) * ustar 0 / (6250 / 2209 + ustar 0 ^ 2) := by
      rw [div_lt_div_iff₀ (by norm_num) (by positivity)]; nlinarith [hu0_lo, hu0_hi]
    have h2 : (5000 / 2209 : ℝ) * ustar 0 / (6250 / 2209 + ustar 0 ^ 2) < 52 / 100 := by
      rw [div_lt_div_iff₀ (by positivity) (by norm_num)]; nlinarith [hu0_lo, hu0_hi]
    exact ⟨by linarith, by linarith⟩
  exact ⟨⟨hu0_lo, hu0_hi⟩, ⟨by nlinarith, by nlinarith⟩, hz_bds,
    ⟨by nlinarith [hz_bds.1], by nlinarith [hz_bds.2]⟩⟩

private lemma example5_globalStabilityCondPaper {ustar : Fin 3 → ℝ}
    (hustar : example5DimParams.toParams.IsInteriorEq ustar) :
    example5DimParams.toParams.GlobalStabilityCondPaper ustar := by
  obtain ⟨⟨_, hu0_hi⟩, ⟨hsq_lo, _⟩, _, _⟩ := example5_coord_bounds hustar
  have hP := example5DimParams_isPositive.toParams
  have hvals := example5_params_vals
  generalize example5DimParams.toParams = P at hP hvals hustar ⊢
  obtain ⟨ha, hb, hc, hd, hp, hq, hr, hs, hβ, hy⟩ := hvals
  obtain ⟨_, hu1, _, _, _, _⟩ := (isInteriorEq_iff_coords hP).mp hustar
  have hα : P.α = 1 / ((21 / 94 : ℝ) ^ 2 * (200 / 47 + (200 / 47) / (4 * (21 / 94)) +
      50000 / 2209)) := by rw [Params.α_def, hb, hβ, hr]
  rw [Params.globalStabilityCondPaper_iff]
  have hcond1 : 2 * P.s * ustar 1 / (P.a * (ustar 0 ^ 2 + P.a)) + P.s / (2 * P.a ^ 2) - 1 < 0 := by
    rw [ha, hs, hu1, hy]
    have : 2 * (25 / 47 : ℝ) * (150000 / 103823) /
        ((6250 / 2209) * (ustar 0 ^ 2 + 6250 / 2209)) < 1 / 5 := by
      rw [div_lt_div_iff₀ (by positivity) (by norm_num)]; ring_nf; linarith only [hsq_lo]
    linarith only [this]
  have hterm3 : P.q / (4 * P.b * P.r * P.α * (P.q - P.p * (P.β + P.β / (4 * P.b) + P.r))) -
      (ustar 0 ^ 2 + P.a) / (P.a * P.β * (P.β + P.β / (4 * P.b) + P.d)) < -1 / 5 := by
    rw [ha, hb, hd, hp, hq, hr, hβ, hα]
    have hpos : 0 < (ustar 0 ^ 2 + 6250 / 2209) /
        ((6250 / 2209) * (200 / 47) * (200 / 47 + (200 / 47) / (4 * (21 / 94)) +
          25000 / 2209)) := by positivity
    have hnum : (200 / 81 : ℝ) / (4 * (21 / 94) * (50000 / 2209) *
        (1 / ((21 / 94) ^ 2 * (200 / 47 + (200 / 47) / (4 * (21 / 94)) + 50000 / 2209))) *
        (200 / 81 - (103823 / 1012500) * (200 / 47 + (200 / 47) / (4 * (21 / 94)) +
          50000 / 2209))) < -1 / 5 := by norm_num
    linarith only [hpos, hnum]
  have hcond2 : (P.c * ustar 0 - P.b * (ustar 0 ^ 2 + P.a)) / (P.a * P.β * P.d) +
      P.s / (2 * P.a ^ 2) +
      (1 / 2) * (P.q / (4 * P.b * P.r * P.α * (P.q - P.p * (P.β + P.β / (4 * P.b) + P.r))) -
        (ustar 0 ^ 2 + P.a) / (P.a * P.β * (P.β + P.β / (4 * P.b) + P.d))) < 0 := by
    have h1 : (P.c * ustar 0 - P.b * (ustar 0 ^ 2 + P.a)) / (P.a * P.β * P.d) +
        P.s / (2 * P.a ^ 2) < 1 / 20 := by
      rw [ha, hb, hc, hd, hs, hβ]; ring_nf; linarith only [hu0_hi, hsq_lo]
    linarith only [h1, hterm3]
  exact ⟨hcond1, hcond2, by linarith only [hterm3]⟩

private lemma example5_routhHurwitz_and_pos_deriv {ustar : Fin 3 → ℝ}
    (hustar : example5DimParams.toParams.IsInteriorEq ustar) :
    let P := example5DimParams.toParams
    (0 < P.charA1 ustar ∧ 0 < P.charA2 ustar ∧ 0 < P.charA3 ustar ∧
      0 < P.charA1 ustar * P.charA2 ustar - P.charA3 ustar) ∧
    ∃ u ∈ posOctant, 0 < P.volterraLyapunovPairing ustar u := by
  obtain ⟨⟨hu0_lo, hu0_hi⟩, ⟨hsq_lo, hsq_hi⟩, ⟨hz_lo, hz_hi⟩, ⟨hsq2_lo, hsq2_hi⟩⟩ :=
    example5_coord_bounds hustar
  have hP := example5DimParams_isPositive.toParams
  have hvals := example5_params_vals
  generalize example5DimParams.toParams = P at hP hvals hustar ⊢
  obtain ⟨ha, hb, hc, hd, hp, hq, hr, hs, hβ, hy⟩ := hvals
  obtain ⟨_, hu1, _, _, _, _⟩ := (isInteriorEq_iff_coords hP).mp hustar
  set R0 : ℝ := (1 - ustar 0) * (P.a - ustar 0 ^ 2) / (P.a + ustar 0 ^ 2)
  have hrat_bds : 14 / 100 < R0 ∧ R0 < 16 / 100 := by
    dsimp only [R0]; rw [ha]; constructor <;>
      [rw [div_lt_div_iff₀ (by norm_num) (by positivity)];
       rw [div_lt_div_iff₀ (by positivity) (by norm_num)]] <;>
      nlinarith only [hu0_lo, hu0_hi, hsq_lo, hsq_hi]
  set R1 : ℝ := (150000 / 103823 : ℝ) * ustar 2 / (150000 / 103823 + 25000 / 2209) ^ 2
  have hR1_bds : 0 < R1 ∧ R1 < 1 / 25 := ⟨by dsimp only [R1]; positivity, by
    dsimp only [R1]; rw [div_lt_div_iff₀ (by norm_num) (by norm_num)]
    ring_nf; linarith only [hz_hi]⟩
  have ha1_bds : 65 / 100 < P.charA1 ustar ∧ P.charA1 ustar < 4 / 5 := by
    rw [Params.charA1_def, hd, hu1, hy]
    change 65 / 100 < -1 + 2 * ustar 0 + R0 - R1 ∧ -1 + 2 * ustar 0 + R0 - R1 < 4 / 5
    exact ⟨by linarith only [hu0_lo, hrat_bds.1, hR1_bds.2],
      by linarith only [hu0_hi, hrat_bds.2, hR1_bds.1]⟩
  set R2 : ℝ := (103823 / 1012500 : ℝ) * (150000 / 103823) * ustar 2 ^ 2 /
    ((150000 / 103823 + 25000 / 2209) * (150000 / 103823 + 50000 / 2209))
  have hR2_bds : 4 / 1000 < R2 ∧ R2 < 1 / 100 := by
    dsimp only [R2]; constructor <;>
      rw [div_lt_div_iff₀ (by norm_num) (by norm_num)] <;> ring_nf <;>
      [linarith only [hsq2_lo]; linarith only [hsq2_hi]]
  have ha3_bds : 1 / 1000 < P.charA3 ustar ∧ P.charA3 ustar < 1 / 100 := by
    rw [Params.charA3_def, hd, hp, hr, hu1, hy]
    change 1 / 1000 < -R2 * (1 - 2 * ustar 0 - R0) ∧ -R2 * (1 - 2 * ustar 0 - R0) < 1 / 100
    exact ⟨by nlinarith only [hu0_lo, hrat_bds.1, hR2_bds.1],
      by nlinarith only [hu0_lo, hu0_hi, hrat_bds.1, hrat_bds.2, hR2_bds.1, hR2_bds.2]⟩
  have ha2_gt : 3 / 100 < P.charA2 ustar := by
    have h2 : 1 / 15 < P.c * ustar 0 * (1 - ustar 0) * (P.a - ustar 0 ^ 2) /
        (P.a + ustar 0 ^ 2) ^ 2 := by
      rw [ha, hc, div_lt_div_iff₀ (by norm_num) (by positivity)]
      nlinarith only [hu0_lo, hu0_hi, hsq_lo, hsq_hi]
    have hA2_eq : P.charA2 ustar = R1 * (1 - 2 * ustar 0 - R0) +
        P.c * ustar 0 * (1 - ustar 0) * (P.a - ustar 0 ^ 2) / (P.a + ustar 0 ^ 2) ^ 2 + R2 := by
      rw [Params.charA2_def, hd, hp, hr, hu1, hy]
    have hneg_lo : -3 / 4 < 1 - 2 * ustar 0 - R0 := by linarith only [hu0_hi, hrat_bds.2]
    have hR1_mul : -(3 / 100 : ℝ) < R1 * (1 - 2 * ustar 0 - R0) := by
      nlinarith only [hR1_bds.1, hR1_bds.2, hneg_lo]
    linarith only [hA2_eq, hR1_mul, h2, hR2_bds.1]
  let v : Fin 3 → ℝ := ![ustar 0, ustar 1 + 1 / 100, ustar 2 + 1 / 100]
  have hv_pos : v ∈ posOctant := by
    dsimp only [v]; simp only [mem_posOctant_iff, Fin.isValue, Matrix.cons_val_zero,
      Matrix.cons_val_one, Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons]
    exact ⟨hustar.1.1, by linarith [hustar.1.2.1], by linarith [hustar.1.2.2]⟩
  refine ⟨⟨by linarith only [ha1_bds.1], by linarith only [ha2_gt],
    by linarith only [ha3_bds.1], by nlinarith only [ha1_bds.1, ha2_gt, ha3_bds.2]⟩,
    v, hv_pos, ?_⟩
  rw [hP.volterraLyapunovPairing_eq_of_isInteriorEq hustar hv_pos]
  change 0 < (P.s * ustar 1 * (ustar 0 + ustar 0) /
        ((ustar 0 ^ 2 + P.a) * (ustar 0 ^ 2 + P.a)) - 1) * (ustar 0 - ustar 0) ^ 2 -
      (P.s * ustar 0 * ustar 0 / (P.a * (ustar 0 ^ 2 + P.a))) *
        (ustar 0 - ustar 0) * (ustar 1 + 1 / 100 - ustar 1) +
      ((ustar 0 ^ 2 + P.a) * ustar 2 /
        (P.a * P.β * (ustar 1 + 1 / 100 + P.d) * (ustar 1 + P.d))) *
        (ustar 1 + 1 / 100 - ustar 1) ^ 2 +
      (P.q * (ustar 2 + 1 / 100) / (ustar 1 + 1 / 100 + P.r) -
        (ustar 0 ^ 2 + P.a) / (P.a * P.β * (ustar 1 + 1 / 100 + P.d))) *
        (ustar 1 + 1 / 100 - ustar 1) * (ustar 2 + 1 / 100 - ustar 2)
  have ht1 : 0 < (ustar 0 ^ 2 + P.a) * ustar 2 /
      (P.a * P.β * (ustar 1 + 1 / 100 + P.d) * (ustar 1 + P.d)) := by
    have := hP.a_pos; have := hP.β_pos; have := hP.d_pos
    have := hustar.1.2.1; have := hustar.1.2.2; positivity
  have ht2 : 27 / 100 < P.q * (ustar 2 + 1 / 100) / (ustar 1 + 1 / 100 + P.r) -
      (ustar 0 ^ 2 + P.a) / (P.a * P.β * (ustar 1 + 1 / 100 + P.d)) := by
    rw [ha, hd, hq, hr, hβ, hu1, hy]
    have h1 : 30 / 100 < (200 / 81 : ℝ) * (ustar 2 + 1 / 100) /
        (150000 / 103823 + 1 / 100 + 50000 / 2209) := by
      rw [div_lt_div_iff₀ (by norm_num) (by norm_num)]; ring_nf; linarith only [hz_lo]
    have h2 : (ustar 0 ^ 2 + 6250 / 2209) /
        ((6250 / 2209) * (200 / 47) * (150000 / 103823 + 1 / 100 + 25000 / 2209)) < 3 / 100 := by
      rw [div_lt_div_iff₀ (by norm_num) (by norm_num)]; ring_nf; linarith only [hsq_hi]
    linarith only [h1, h2]
  nlinarith only [ht1, ht2]

/-- **Section 4, Example 5 (`example5DimParams`)**:
`P = example5DimParams.toParams` admits a unique interior equilibrium $E^*$ with
$x^* \in (31 / 40, 39 / 50)$ and $z^* \in (3, 4)$; `\label{cond_2}` and the Routh–Hurwitz
conditions hold strictly at $E^*$, yet the exact Volterra–Goh derivative pairing is strictly
positive at $(x^*, y^* + 1 / 100, z^* + 1 / 100)$. -/
theorem example5_unique_interiorEq_and_conds :
    let P := example5DimParams.toParams
    (∃! ustar : Fin 3 → ℝ, P.IsInteriorEq ustar) ∧
      ∀ ustar : Fin 3 → ℝ, P.IsInteriorEq ustar →
        P.GlobalStabilityCondPaper ustar ∧
          (0 < P.charA1 ustar ∧ 0 < P.charA2 ustar ∧ 0 < P.charA3 ustar ∧
            0 < P.charA1 ustar * P.charA2 ustar - P.charA3 ustar) ∧
          ∃ u ∈ posOctant, 0 < P.volterraLyapunovPairing ustar u := by
  have hP := example5DimParams_isPositive.toParams
  have hvals := example5_params_vals
  generalize hP_eq : example5DimParams.toParams = P at hP hvals ⊢
  obtain ⟨ha, hb, hc, _, _, _, _, hs, _, hy⟩ := hvals
  refine ⟨unique_interiorEq_of_cubic_sign hP (by rw [ha]; norm_num) (by rw [hy]; norm_num)
      (by norm_num) (by norm_num : (31 / 40 : ℝ) ≤ 39 / 50) (by norm_num)
      (by rw [Params.interiorCubic_def, ha, hs, hy]; norm_num)
      (by rw [Params.interiorCubic_def, ha, hs, hy]; norm_num) fun x hx ↦ ?_,
    fun ustar hustar ↦ ?_⟩
  · rw [ha, hb, hc, lt_div_iff₀ (by positivity)]; nlinarith [hx.1, hx.2]
  · rw [← hP_eq] at hustar ⊢
    exact ⟨example5_globalStabilityCondPaper hustar, example5_routhHurwitz_and_pos_deriv hustar⟩

/-! ### 7. Literal Case-2 Disproof of Theorem 5 and Remark 1 -/

/-- Exact rational positive dimensional parameter set with $d_0 = d_1$ and unique rational
interior equilibrium $E^* = (3/4, 625/16, 27563/800)$ satisfying `\label{cond_2}` strictly while
admitting a positive real Jacobian eigenvalue $\lambda > 1 / 2$ (hence unstable for all
$m \in (0, 1]$, including $m = 1$). -/
@[expose] noncomputable def thm5InstabilityDimParams : DimParams where
  a₀ := 1
  b₀ := 1 / 100
  v₀ := 1
  v₁ := 200
  v₂ := 1
  v₃ := 15629 / 400000
  d₀ := 10000
  d₁ := 10000
  d₂ := 100
  d₃ := 1
  a₁ := 1 / 10
  c₃ := 1 / 100000

/-- Positivity of `thm5InstabilityDimParams`. -/
theorem thm5InstabilityDimParams_isPositive : thm5InstabilityDimParams.IsPositive := by
  rw [DimParams.isPositive_iff]; norm_num [thm5InstabilityDimParams]

private lemma thm5Instability_params_vals :
    let P := thm5InstabilityDimParams.toParams
    P.a = 1 ∧ P.b = 1 / 10 ∧ P.c = 2 ∧ P.d = 1 ∧ P.p = 1 / 1000 ∧
      P.q = 15629 / 400000 ∧ P.r = 1 / 100 ∧ P.s = 1 / 100 ∧ P.β = 200 ∧
      P.ystar = 625 / 16 := by
  intro P
  have hf : thm5InstabilityDimParams.a₀ = 1 ∧ thm5InstabilityDimParams.b₀ = 1 / 100 ∧
      thm5InstabilityDimParams.v₀ = 1 ∧ thm5InstabilityDimParams.v₁ = 200 ∧
      thm5InstabilityDimParams.v₂ = 1 ∧ thm5InstabilityDimParams.v₃ = 15629 / 400000 ∧
      thm5InstabilityDimParams.d₁ = 10000 ∧ thm5InstabilityDimParams.d₂ = 100 ∧
      thm5InstabilityDimParams.d₃ = 1 ∧ thm5InstabilityDimParams.a₁ = 1 / 10 ∧
      thm5InstabilityDimParams.c₃ = 1 / 100000 :=
    ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
  obtain ⟨ha₀, hb₀, hv₀, hv₁, hv₂, hv₃, hd₁, hd₂, hd₃, ha₁, hc₃⟩ := hf
  have ha : P.a = 1 := by rw [DimParams.toParams_a, hb₀, hd₁, ha₀]; norm_num
  have hb : P.b = 1 / 10 := by rw [DimParams.toParams_b, ha₁, ha₀]; norm_num
  have hc : P.c = 2 := by rw [DimParams.toParams_c, hb₀, hv₁, ha₀]; norm_num
  have hd : P.d = 1 := by rw [DimParams.toParams_d, hd₂, hv₀, hb₀, ha₀]; norm_num
  have hp : P.p = 1 / 1000 := by rw [DimParams.toParams_p, hc₃, ha₀, hb₀, hv₀, hv₂]; norm_num
  have hq : P.q = 15629 / 400000 := by rw [DimParams.toParams_q, hv₃, hv₂]; norm_num
  have hr : P.r = 1 / 100 := by rw [DimParams.toParams_r, hd₃, hv₀, hb₀, ha₀]; norm_num
  have hs : P.s = 1 / 100 := by rw [DimParams.toParams_s, hb₀, ha₀]; norm_num
  exact ⟨ha, hb, hc, hd, hp, hq, hr, hs,
    by rw [Params.β_def, hc, hs]; norm_num, by rw [Params.ystar_def, hq, hp, hr]; norm_num⟩

/-- **Unique rational interior equilibrium of `thm5InstabilityDimParams`**:
`ustar = ![3 / 4, 625 / 16, 27563 / 800]` is the unique interior coexistence equilibrium. -/
theorem thm5Instability_unique_interiorEq :
    let P := thm5InstabilityDimParams.toParams
    let ustar : Fin 3 → ℝ := ![3 / 4, 625 / 16, 27563 / 800]
    P.IsInteriorEq ustar ∧ ∃! u : Fin 3 → ℝ, P.IsInteriorEq u := by
  dsimp only
  set P := thm5InstabilityDimParams.toParams
  have hP : P.IsPositive := thm5InstabilityDimParams_isPositive.toParams
  obtain ⟨ha, hb, hc, hd, _, _, _, hs, _, hy⟩ := thm5Instability_params_vals
  let ustar : Fin 3 → ℝ := ![3 / 4, 625 / 16, 27563 / 800]
  have hcub : P.interiorCubic (3 / 4) = 0 := by
    rw [Params.interiorCubic_def, ha, hs, hy]; norm_num
  have hz : P.zstarOf (3 / 4) = 27563 / 800 := by
    rw [Params.zstarOf_def, ha, hb, hc, hd, hy]; norm_num
  have hu : P.IsInteriorEq ustar :=
    (isInteriorEq_iff_coords hP).mpr ⟨by rw [hy]; norm_num, by rw [hy]; rfl,
      ⟨by change (0 : ℝ) < 3 / 4; norm_num, by change (3 / 4 : ℝ) < 1; norm_num⟩,
      hcub, by rw [ha, hb, hc]; change (1 / 10 : ℝ) < 2 * (3 / 4) / (1 + (3 / 4) ^ 2); norm_num,
      by change (27563 / 800 : ℝ) = P.zstarOf (3 / 4); exact hz.symm⟩
  exact ⟨hu, ustar, hu, fun v hv ↦
    isInteriorEq_unique_of_one_third_le hP (by rw [ha]; norm_num) hv hu⟩

/-- **Literal Case-2 disproof of Theorem 5 and
Remark 1 (`arXiv:2401.06734v2`)**:
there exist positive dimensional parameters `D` (`D.IsPositive`, `D.d₀ = D.d₁`) with a unique
interior coexistence equilibrium `ustar` satisfying all three printed inequalities
`D.toParams.GlobalStabilityCondPaper ustar` strictly, yet for every
fractional or integer order $m \in (0, 1]$, `ustar` is neither Lyapunov stable nor globally
asymptotically stable on `posOctant` (nor is `D.scaleState ustar` on `D.scaleState '' posOctant`
for the dimensional system). -/
theorem thm5_global_stability_refutation :
    ∃ (D : DimParams) (ustar : Fin 3 → ℝ),
      D.IsPositive ∧ D.d₀ = D.d₁ ∧
      D.toParams.IsInteriorEq ustar ∧ (∃! u : Fin 3 → ℝ, D.toParams.IsInteriorEq u) ∧
      D.toParams.GlobalStabilityCondPaper ustar ∧
      ∀ {m : ℝ}, 0 < m → m ≤ 1 →
        ¬ ODE.IsCaputoLyapunovStableOn m D.toParams.vectorField 0 posOctant ustar ∧
        ¬ ODE.IsCaputoGloballyAsymptoticallyStableOn m D.toParams.vectorField 0 posOctant ustar ∧
        ¬ ODE.IsCaputoLyapunovStableOn m D.vectorField 0
          (D.scaleState '' posOctant) (D.scaleState ustar) ∧
        ¬ ODE.IsCaputoGloballyAsymptoticallyStableOn m D.vectorField 0
          (D.scaleState '' posOctant) (D.scaleState ustar) := by
  let D := thm5InstabilityDimParams
  have hD : D.IsPositive := thm5InstabilityDimParams_isPositive
  have hd : D.d₀ = D.d₁ := rfl
  let P := D.toParams
  have hP : P.IsPositive := hD.toParams
  let ustar : Fin 3 → ℝ := ![3 / 4, 625 / 16, 27563 / 800]
  obtain ⟨hu, hu_uniq⟩ := thm5Instability_unique_interiorEq
  obtain ⟨ha, hb, hc, hdp, hp, hq, hr, hs, hβ, hy⟩ := thm5Instability_params_vals
  have hu0 : ustar 0 = 3 / 4 := rfl
  have hu1 : ustar 1 = 625 / 16 := rfl
  have hu2 : ustar 2 = 27563 / 800 := rfl
  have hcond : P.GlobalStabilityCondPaper ustar := by
    have hα : P.α = 1 / ((1 / 10 : ℝ) ^ 2 * (200 + 200 / (4 * (1 / 10)) + 1 / 100)) := by
      rw [Params.α_def, hb, hβ, hr]
    rw [Params.globalStabilityCondPaper_iff, ha, hb, hc, hdp, hp, hq, hr, hs, hβ, hα, hu0, hu1]
    refine ⟨by norm_num, by norm_num, by norm_num⟩
  have hpos_eig : ∃ lam : ℝ, 0 < lam ∧
      Polynomial.aeval lam (P.jacobian ustar).charpoly = 0 := by
    have hcp := charpoly_jacobian_interiorEq hP hu
    let F : ℝ → ℝ := fun x ↦ x ^ 3 + P.charA1 ustar * x ^ 2 + P.charA2 ustar * x + P.charA3 ustar
    have hF_eq : ∀ x : ℝ, Polynomial.aeval x (P.jacobian ustar).charpoly = F x := fun x ↦ by
      rw [hcp]
      simp only [map_add, map_mul, map_pow, Polynomial.aeval_C, Polynomial.aeval_X]
      rfl
    have hF_half : F (1 / 2) < 0 := by
      dsimp only [F]
      rw [Params.charA1_def, Params.charA2_def, Params.charA3_def,
        ha, hc, hdp, hp, hr, hu0, hu1, hu2]
      norm_num
    have hF_two : 0 < F 2 := by
      dsimp only [F]
      rw [Params.charA1_def, Params.charA2_def, Params.charA3_def,
        ha, hc, hdp, hp, hr, hu0, hu1, hu2]
      norm_num
    have hF_cont : Continuous F := by dsimp only [F]; fun_prop
    obtain ⟨lam, hlam_mem, hlam_zero⟩ := intermediate_value_Ioo
      (by norm_num : (1 / 2 : ℝ) ≤ 2) hF_cont.continuousOn ⟨hF_half, hF_two⟩
    exact ⟨lam, by linarith [hlam_mem.1], by rw [hF_eq, hlam_zero]⟩
  refine ⟨D, ustar, hD, hd, hu, hu_uniq, hcond, fun {m} hm0 hm1 ↦ ?_⟩
  have hnot_lyap : ¬ ODE.IsCaputoLyapunovStableOn m P.vectorField 0 posOctant ustar :=
    ODE.not_isCaputoLyapunovStable_of_hasFDerivAt_pos_eigenvalue hm0 hm1 hu.2
      (hP.hasFDerivAt_vectorField_of_mem_safeDomain (hP.posOctant_subset_safeDomain hu.1))
      hpos_eig
  have hnot_gas :
      ¬ ODE.IsCaputoGloballyAsymptoticallyStableOn m P.vectorField 0 posOctant ustar :=
    fun hgas ↦ hnot_lyap (hgas.isCaputoLyapunovStableOn isOpen_posOctant)
  have hnot_gas_dim :
      ¬ ODE.IsCaputoGloballyAsymptoticallyStableOn m D.vectorField 0
        (D.scaleState '' posOctant) (D.scaleState ustar) :=
    hD.not_isCaputoGloballyAsymptoticallyStableOn_of_not_toParams hd hm0 hm1 hnot_gas
  have hnot_lyap_dim :
      ¬ ODE.IsCaputoLyapunovStableOn m D.vectorField 0
        (D.scaleState '' posOctant) (D.scaleState ustar) :=
    hD.not_isCaputoLyapunovStableOn_of_not_toParams hd hm0 hm1 hnot_lyap
  exact ⟨hnot_lyap, hnot_gas, hnot_lyap_dim, hnot_gas_dim⟩

/-- **Standing-hypothesis non-vacuity for Theorem 5**: the standing dimensional and
dimensionless parameter hypotheses together with `IsInteriorEq` and `GlobalStabilityCondPaper`
are jointly inhabited on `example5DimParams` (as well as `thm5InstabilityDimParams`). -/
theorem thm5_standing_hypotheses_nonvacuous :
    ∃ (D : DimParams) (ustar : Fin 3 → ℝ),
      D.IsPositive ∧ D.d₀ = D.d₁ ∧
      D.toParams.IsInteriorEq ustar ∧ D.toParams.GlobalStabilityCondPaper ustar := by
  obtain ⟨D, ustar, hD, hd, hu, _, hcond, _⟩ := thm5_global_stability_refutation
  exact ⟨D, ustar, hD, hd, hu, hcond⟩

end Papers.arxiv_2401_06734

end
