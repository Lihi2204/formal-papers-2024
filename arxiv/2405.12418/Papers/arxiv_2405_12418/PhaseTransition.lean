module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Moumanti Podder and Anish Sarkar,
   "Learning models on rooted regular trees with majority update policy: convergence and phase
   transition", arXiv:2405.12418 (v1), https://arxiv.org/abs/2405.12418v1. Original paper copyright
   (c) 2024 Moumanti Podder and Anish Sarkar, licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see Section 5 of
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements
   and proofs translated and formalized in Lean 4; no endorsement by the original authors is
   implied. See README.md. -/

public import Papers.arxiv_2405_12418.AsymmetricCubic
public import Papers.arxiv_2405_12418.EqualFixedPoints
public import Papers.arxiv_2405_12418.EqualSlope
public import Papers.arxiv_2405_12418.ProcessConvergence
public import Papers.arxiv_2405_12418.SmallBranching

/-!
# Phase Transitions for Equal and Asymmetric Success Probabilities

Complete synthesis under standard Lean axioms of the equal-probability ($p_B = p_R = p$,
$m \ge 3$) and asymmetric ($m = 3$, $p_B = 1$, $p_R \in [0, 1]$) phase transitions for the
absolute majority social learning model on rooted regular trees $\mathbb{T}_m$
(`arXiv:2405.12418v1`), at both the Bernstein update-polynomial/orbit level and the full
stochastic-process (`IsAbsMajorityProcess`) distributional-convergence level, together with
analytical threshold specializations for $m = 3, 4$, statement-discrepancy counterexamples, and
concrete supercritical phase-transition realizations.

## Main declarations

- Equal-success fixed-point phase transition and orbit limits ($m \ge 3$):
  `fixedPts_majorityPoly_equal_eq_singleton_iff`,
  `existsUnique_lowerFixedPt_majorityPoly_equal`, `equalLowerFixedPt`,
  `equalLowerFixedPt_def`, `equalLowerFixedPt_mem_Ico`, `equalLowerFixedPt_mem_Icc`,
  `one_sub_equalLowerFixedPt_mem_Icc`, `fixedPts_majorityPoly_equal_of_gt_threshold`,
  `majorityPoly_equal_apply_lowerFixedPt`, `equalLowerFixedPt_mem_Ioo`,
  `eq_equalLowerFixedPt_of_fixedPt`, `equalLowerFixedPt_one`,
  `tendsto_orbit_majorityPoly_equal_of_le_threshold`,
  `tendsto_orbit_majorityPoly_equal_of_gt_threshold`,
  `not_exists_three_fixedPts_majorityPoly_two_of_lt_one`, `not_exists_equalThreshold_two`.
- Small branching factors ($m = 3, 4$) threshold and fixed-point characterizations:
  `equalThreshold_three_coe`, `equalThreshold_three_mem_Ioo`,
  `fixedPts_majorityPoly_three_equal_unique_iff`, `fixedPts_majorityPoly_three_equal_three_iff`,
  `fourEqualQuartic_apply_equalThreshold`, `equalThreshold_four_mem_Ioo`,
  `fixedPts_majorityPoly_four_equal_unique_iff`, `fixedPts_majorityPoly_four_equal_three_iff`.
- Stochastic-process (`IsAbsMajorityProcess`) phase-transition theorems and counterexample:
  `IsAbsMajorityProcess.tendsto_equal_of_le_threshold`,
  `IsAbsMajorityProcess.tendsto_equal_of_gt_threshold`,
  `IsAbsMajorityProcess.main_equal`,
  `two_thirds_sub_inv_sqrt_three_mem_Icc`,
  `asymmetricCubicRoot₁_mem_Icc`, `asymmetricCubicRoot₂_mem_Icc`,
  `IsAbsMajorityProcess.tendsto_three_one_of_lt`,
  `IsAbsMajorityProcess.tendsto_three_one_of_eq`,
  `IsAbsMajorityProcess.tendsto_three_one_of_gt`,
  `IsAbsMajorityProcess.main_unequal`,
  `exists_process_three_one_at_alpha2_not_tendsto_one`.
- Concrete supercritical stochastic-process phase-transition realizations:
  `exists_supercritical_equal_process_phase_transition`,
  `exists_supercritical_asymmetric_process_phase_transition`.

## Source correspondence

- `Fourth_draft.tex` (`arXiv:2405.12418v1`):
  - `\label{thm:main_equal}`, `\label{thm:equal_part_2}`
    (lines 164–176, 694–709): `fixedPts_majorityPoly_equal_eq_singleton_iff`,
    `existsUnique_lowerFixedPt_majorityPoly_equal`, `equalLowerFixedPt`,
    `fixedPts_majorityPoly_equal_of_gt_threshold`,
    `tendsto_orbit_majorityPoly_equal_of_gt_threshold`,
    `IsAbsMajorityProcess.tendsto_equal_of_gt_threshold`, `IsAbsMajorityProcess.main_equal`,
    `not_exists_three_fixedPts_majorityPoly_two_of_lt_one`, `not_exists_equalThreshold_two`.
  - `\label{rem:p_{B}=p_{R}_unique_regime_already_proved}` (lines 177–179):
    `tendsto_orbit_majorityPoly_equal_of_le_threshold`,
    `IsAbsMajorityProcess.tendsto_equal_of_le_threshold`.
  - `\label{subsec:small_m}` (lines 181, 719–770): `equalThreshold_three_coe`,
    `equalThreshold_three_mem_Ioo`, `fixedPts_majorityPoly_three_equal_unique_iff`,
    `fixedPts_majorityPoly_three_equal_three_iff`, `fourEqualQuartic_apply_equalThreshold`,
    `equalThreshold_four_mem_Ioo`, `fixedPts_majorityPoly_four_equal_unique_iff`,
    `fixedPts_majorityPoly_four_equal_three_iff`.
  - `\label{thm:unequal}` and `\label{sec:p_{B}=1}` (lines 184–192, 771–809):
    `IsAbsMajorityProcess.tendsto_three_one_of_lt`,
    `IsAbsMajorityProcess.tendsto_three_one_of_eq`,
    `IsAbsMajorityProcess.tendsto_three_one_of_gt`, `IsAbsMajorityProcess.main_unequal`,
    `exists_process_three_one_at_alpha2_not_tendsto_one`.

## Formalization Notes

- `Fourth_draft.tex`, `\label{thm:main_equal}` (`arXiv:2405.12418v1`, lines 165–169):
  Includes $m = 2$ in the scope $m \ge 2$ (whereas the Abstract states $m \ge 3$). At $m = 2$,
  `majorityPoly 2 p p` has unique fixed point $1 / 2$ for every $p < 1$
  (`not_exists_three_fixedPts_majorityPoly_two_of_lt_one`) and fixed-point set $[0, 1]$ at
  $p = 1$, so no threshold $p(2) \in (0, 1)$ exists (`not_exists_equalThreshold_two`). For every
  $m \ge 3$, `IsAbsMajorityProcess.main_equal` establishes the full phase transition.
- `Fourth_draft.tex`, `\label{thm:unequal}` (`arXiv:2405.12418v1`, line 191):
  In the supercritical regime $m = 3$, $p_B = 1$, $p_R \in (\sqrt{3} - 1, 1)$, states that
  $\lim_{n \to \infty} \pi_n = 1$ when $\pi_0 = \alpha_2(p_R)$. Because $\alpha_2(p_R) < 1$ is a
  fixed point of $g_3$, any `IsAbsMajorityProcess` initialized at $\pi_0 = \alpha_2(p_R)$ is
  stationary at $\alpha_2(p_R)$ and fails to converge to $1$ or `iidTreeLaw 3 1`
  (`exists_process_three_one_at_alpha2_not_tendsto_one`); the repaired process-level convergence
  theorem is `IsAbsMajorityProcess.tendsto_three_one_of_gt` (packaged in
  `IsAbsMajorityProcess.main_unequal`).
-/

public section

namespace Papers.arxiv_2405_12418

open Filter MeasureTheory ProbabilityTheory Set
open scoped Topology unitInterval

/-! ### 1. Equal-Success Fixed-Point Phase Transition and Orbit Limits -/

/-- For every branching factor $m \ge 3$ and success probability $p \in [0, 1]$,
`majorityPoly m p p` has unique fixed point $1 / 2$ in $[0, 1]$ if and only if
$p \le \mathrm{equalThreshold}\,m$. -/
theorem fixedPts_majorityPoly_equal_eq_singleton_iff {m : ℕ} (hm : 3 ≤ m) (p : unitInterval) :
    {x ∈ Set.Icc (0 : ℝ) 1 | majorityPoly m p p x = x} = {1 / 2} ↔ p ≤ equalThreshold m :=
  (unique_fixedPt_majorityPoly_equal_iff_deriv_half_le_one_of_three_le hm p).trans
    (deriv_majorityPoly_equal_half_le_one_iff hm p)

/-- Supercritical three-fixed-point existence and uniqueness for $m \ge 3$: whenever
$\mathrm{equalThreshold}\,m < p$, there exists a unique $\alpha \in [0, 1 / 2)$ such that the set
of fixed points of `majorityPoly m p p` in $[0, 1]$ is $\{\alpha, 1 / 2, 1 - \alpha\}$. -/
theorem existsUnique_lowerFixedPt_majorityPoly_equal {m : ℕ} (hm : 3 ≤ m) {p : unitInterval}
    (hp : equalThreshold m < p) :
    ∃! α : ℝ, α ∈ Set.Ico 0 (1 / 2) ∧
      {x ∈ Set.Icc (0 : ℝ) 1 | majorityPoly m p p x = x} = {α, 1 / 2, 1 - α} := by
  rcases fixedPts_majorityPoly_equal_dichotomy hm p with huniq | hex
  · exact absurd ((fixedPts_majorityPoly_equal_eq_singleton_iff hm p).mp huniq) (not_le_of_gt hp)
  · exact hex

/-- Lower supercritical fixed point $\alpha(p, m) \in [0, 1 / 2)$ of `majorityPoly m p p` for
$m \ge 3$ and $\mathrm{equalThreshold}\,m < p$ (defaulting to $1 / 2$ outside the supercritical
regime). -/
noncomputable def equalLowerFixedPt (m : ℕ) (p : unitInterval) : ℝ :=
  if h : 3 ≤ m ∧ equalThreshold m < p then
    (existsUnique_lowerFixedPt_majorityPoly_equal h.1 h.2).choose
  else 1 / 2

/-- Definitional expansion of `equalLowerFixedPt`. -/
theorem equalLowerFixedPt_def (m : ℕ) (p : unitInterval) :
    equalLowerFixedPt m p =
      if h : 3 ≤ m ∧ equalThreshold m < p then
        (existsUnique_lowerFixedPt_majorityPoly_equal h.1 h.2).choose
      else 1 / 2 := by rfl

/-- For $m \ge 3$ and $\mathrm{equalThreshold}\,m < p$, `equalLowerFixedPt m p` lies in
$[0, 1 / 2)$. -/
theorem equalLowerFixedPt_mem_Ico {m : ℕ} (hm : 3 ≤ m) {p : unitInterval}
    (hp : equalThreshold m < p) :
    equalLowerFixedPt m p ∈ Set.Ico 0 (1 / 2) := by
  rw [equalLowerFixedPt_def]
  simp only [hm, hp, and_self, ↓reduceDIte]
  exact (existsUnique_lowerFixedPt_majorityPoly_equal hm hp).choose_spec.1.1

/-- For every $m \in \mathbb{N}$ and $p \in [0, 1]$, `equalLowerFixedPt m p` belongs to
$[0, 1]$. -/
theorem equalLowerFixedPt_mem_Icc (m : ℕ) (p : unitInterval) :
    equalLowerFixedPt m p ∈ Set.Icc 0 1 := by
  by_cases h : 3 ≤ m ∧ equalThreshold m < p
  · have hIco := equalLowerFixedPt_mem_Ico h.1 h.2
    exact ⟨hIco.1, by linarith [hIco.2]⟩
  · rw [equalLowerFixedPt_def]
    simp only [h, ↓reduceDIte]
    norm_num

/-- For every $m \in \mathbb{N}$ and $p \in [0, 1]$, the reflected value
$1 - \mathrm{equalLowerFixedPt}\,m\,p$ belongs to $[0, 1]$. -/
theorem one_sub_equalLowerFixedPt_mem_Icc (m : ℕ) (p : unitInterval) :
    1 - equalLowerFixedPt m p ∈ Set.Icc 0 1 := by
  have h := equalLowerFixedPt_mem_Icc m p
  exact ⟨by linarith [h.2], by linarith [h.1]⟩

/-- For $m \ge 3$ and $\mathrm{equalThreshold}\,m < p$, the fixed-point set of
`majorityPoly m p p` in $[0, 1]$ equals
$\{\mathrm{equalLowerFixedPt}\,m\,p,\,1 / 2,\,1 - \mathrm{equalLowerFixedPt}\,m\,p\}$. -/
theorem fixedPts_majorityPoly_equal_of_gt_threshold {m : ℕ} (hm : 3 ≤ m) {p : unitInterval}
    (hp : equalThreshold m < p) :
    {x ∈ Set.Icc (0 : ℝ) 1 | majorityPoly m p p x = x} =
      {equalLowerFixedPt m p, 1 / 2, 1 - equalLowerFixedPt m p} := by
  rw [equalLowerFixedPt_def]
  simp only [hm, hp, and_self, ↓reduceDIte]
  exact (existsUnique_lowerFixedPt_majorityPoly_equal hm hp).choose_spec.1.2

/-- For $m \ge 3$ and $\mathrm{equalThreshold}\,m < p$, `equalLowerFixedPt m p` is a fixed point
of `majorityPoly m p p`. -/
theorem majorityPoly_equal_apply_lowerFixedPt {m : ℕ} (hm : 3 ≤ m) {p : unitInterval}
    (hp : equalThreshold m < p) :
    majorityPoly m p p (equalLowerFixedPt m p) = equalLowerFixedPt m p := by
  have hmem : equalLowerFixedPt m p ∈
      {x ∈ Set.Icc (0 : ℝ) 1 | majorityPoly m p p x = x} := by
    rw [fixedPts_majorityPoly_equal_of_gt_threshold hm hp]
    exact .inl rfl
  exact hmem.2

/-- For $m \ge 3$ and $\mathrm{equalThreshold}\,m < p < 1$, `equalLowerFixedPt m p` lies strictly
inside the open interval $(0, 1 / 2)$. -/
theorem equalLowerFixedPt_mem_Ioo {m : ℕ} (hm : 3 ≤ m) {p : unitInterval}
    (hp : equalThreshold m < p) (hp1 : p < 1) :
    equalLowerFixedPt m p ∈ Set.Ioo 0 (1 / 2) := by
  have hIco := equalLowerFixedPt_mem_Ico hm hp
  have hIoo := fixedPt_majorityPoly_equal_mem_Ioo hp1 (equalLowerFixedPt_mem_Icc m p)
    (majorityPoly_equal_apply_lowerFixedPt hm hp)
  exact ⟨hIoo.1, hIco.2⟩

/-- Uniqueness of `equalLowerFixedPt m p`: for $m \ge 3$ and $\mathrm{equalThreshold}\,m < p$, any
fixed point $\alpha \in [0, 1 / 2)$ of `majorityPoly m p p` equals `equalLowerFixedPt m p`. -/
theorem eq_equalLowerFixedPt_of_fixedPt {m : ℕ} (hm : 3 ≤ m) {p : unitInterval}
    (hp : equalThreshold m < p) {α : ℝ} (hα : α ∈ Set.Ico 0 (1 / 2))
    (hfix : majorityPoly m p p α = α) :
    α = equalLowerFixedPt m p := by
  have hlow := equalLowerFixedPt_mem_Ico hm hp
  have hmem : α ∈ {x ∈ Set.Icc (0 : ℝ) 1 | majorityPoly m p p x = x} :=
    ⟨⟨hα.1, by linarith [hα.2]⟩, hfix⟩
  rw [fixedPts_majorityPoly_equal_of_gt_threshold hm hp] at hmem
  rcases hmem with hEq | hEq | hEq
  · exact hEq
  · linarith [hα.2]
  · simp only [Set.mem_singleton_iff] at hEq
    linarith [hα.2, hlow.2]

/-- At $p = 1$ and $m \ge 3$, the lower fixed point `equalLowerFixedPt m 1` equals $0$. -/
theorem equalLowerFixedPt_one {m : ℕ} (hm : 3 ≤ m) :
    equalLowerFixedPt m 1 = 0 := by
  symm
  refine eq_equalLowerFixedPt_of_fixedPt hm (equalThreshold_lt_one hm) ⟨le_rfl, by norm_num⟩ ?_
  have hmem : (0 : ℝ) ∈ {x ∈ Set.Icc (0 : ℝ) 1 | majorityPoly m 1 1 x = x} := by
    rw [fixedPts_majorityPoly_equal_one hm]
    exact .inl rfl
  exact hmem.2

/-- Subcritical and critical orbit convergence for $m \ge 3$ and
$p \le \mathrm{equalThreshold}\,m$: every orbit $\gamma_{n+1} = g_m(\gamma_n)$ initialized in
$[0, 1]$ converges to $1 / 2$. -/
theorem tendsto_orbit_majorityPoly_equal_of_le_threshold {m : ℕ} (hm : 3 ≤ m)
    {p : unitInterval} (hp : p ≤ equalThreshold m) {γ : ℕ → ℝ}
    (hγ0 : γ 0 ∈ Set.Icc 0 1) (hγ : ∀ n, γ (n + 1) = majorityPoly m p p (γ n)) :
    Filter.Tendsto γ Filter.atTop (nhds (1 / 2)) :=
  tendsto_orbit_majorityPoly_of_unique_fixedPt m p p
    ((fixedPts_majorityPoly_equal_eq_singleton_iff hm p).mpr hp) hγ0 hγ

/-- Supercritical orbit trichotomy for $m \ge 3$ and $\mathrm{equalThreshold}\,m < p$: every orbit
$\gamma_{n+1} = g_m(\gamma_n)$ converges to `equalLowerFixedPt m p` when
$\gamma_0 \in [0, 1 / 2)$, to $1 / 2$ when $\gamma_0 = 1 / 2$, and to
$1 - \mathrm{equalLowerFixedPt}\,m\,p$ when $\gamma_0 \in (1 / 2, 1]$. -/
theorem tendsto_orbit_majorityPoly_equal_of_gt_threshold {m : ℕ} (hm : 3 ≤ m)
    {p : unitInterval} (hp : equalThreshold m < p) {γ : ℕ → ℝ}
    (hγ : ∀ n, γ (n + 1) = majorityPoly m p p (γ n)) :
    (γ 0 ∈ Set.Ico 0 (1 / 2) →
      Filter.Tendsto γ Filter.atTop (nhds (equalLowerFixedPt m p))) ∧
    (γ 0 = 1 / 2 → Filter.Tendsto γ Filter.atTop (nhds (1 / 2))) ∧
    (γ 0 ∈ Set.Ioc (1 / 2) 1 →
      Filter.Tendsto γ Filter.atTop (nhds (1 - equalLowerFixedPt m p))) := by
  have hp_pos : (0 : unitInterval) < p := (equalThreshold_pos hm).trans hp
  have hlow := equalLowerFixedPt_mem_Ico hm hp
  obtain ⟨hleft, hright, hmid⟩ :=
    tendsto_orbit_of_strictMonoOn_three_fixedPts_of_one_lt_deriv
      (continuous_majorityPoly m p p).continuousOn
      (strictMonoOn_majorityPoly_equal (by omega) hp_pos)
      (majorityPoly_nonneg m p p ⟨le_rfl, zero_le_one⟩)
      (majorityPoly_le_one m p p ⟨zero_le_one, le_rfl⟩)
      (fixedPts_majorityPoly_equal_of_gt_threshold hm hp)
      hlow.2
      (by linarith [hlow.2])
      (differentiable_majorityPoly m p p (1 / 2))
      ((one_lt_deriv_majorityPoly_equal_half_iff hm p).mpr hp)
      hγ
  exact ⟨hleft, hmid, hright⟩

/-- At $m = 2$ and any $p < 1$, `majorityPoly 2 p p` does not admit a three-element fixed-point
set $\{\alpha, 1 / 2, 1 - \alpha\}$ with $\alpha < 1 / 2$. -/
theorem not_exists_three_fixedPts_majorityPoly_two_of_lt_one {p : unitInterval} (hp : p < 1) :
    ¬ ∃ α < (1 / 2 : ℝ),
      {x ∈ Set.Icc (0 : ℝ) 1 | majorityPoly 2 p p x = x} = {α, 1 / 2, 1 - α} := by
  rintro ⟨α, hα, hset⟩
  rw [fixedPts_majorityPoly_two_diag_of_lt_one hp] at hset
  have hmem : α ∈ ({1 / 2} : Set ℝ) := by
    rw [hset]
    exact .inl rfl
  rw [Set.mem_singleton_iff] at hmem
  linarith

/-- Disproof of an equal-success phase-transition threshold on the binary tree $m = 2$: there is
no $p_2 \in (0, 1)$ separating a unique-fixed-point regime $p \le p_2$ from a three-fixed-point
regime $\{\alpha, 1 / 2, 1 - \alpha\}$ for $p > p_2$. -/
theorem not_exists_equalThreshold_two :
    ¬ ∃ p₂ : unitInterval, (0 : unitInterval) < p₂ ∧ p₂ < 1 ∧
      (∀ p : unitInterval, p ≤ p₂ →
        {x ∈ Set.Icc (0 : ℝ) 1 | majorityPoly 2 p p x = x} = {1 / 2}) ∧
      (∀ p : unitInterval, p₂ < p →
        ∃ α < (1 / 2 : ℝ),
          {x ∈ Set.Icc (0 : ℝ) 1 | majorityPoly 2 p p x = x} = {α, 1 / 2, 1 - α}) := by
  rintro ⟨p₂, _, hp₂1, _, hgt⟩
  obtain ⟨α, _, hset⟩ := hgt 1 hp₂1
  rw [fixedPts_majorityPoly_two_one_one] at hset
  have h0 : (0 : ℝ) ∈ ({α, 1 / 2, 1 - α} : Set ℝ) := hset ▸ ⟨le_rfl, zero_le_one⟩
  have hquarter : (1 / 4 : ℝ) ∈ ({α, 1 / 2, 1 - α} : Set ℝ) := hset ▸ by norm_num
  simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at h0 hquarter
  rcases h0 with h0 | h0 | h0 <;> rcases hquarter with hq | hq | hq <;> linarith

/-! ### 2. Small Branching Factors ($m = 3$ and $m = 4$) Threshold Corollaries -/

/-- Exact closed-form identification of the $m = 3$ critical threshold:
`(equalThreshold 3 : ℝ) = equalThresholdThreeVal`
$= \frac{1}{3}(2 + 2^{1/3} - 2^{2/3})$. -/
theorem equalThreshold_three_coe :
    (equalThreshold 3 : ℝ) = equalThresholdThreeVal := by
  have h := deriv_majorityPoly_equal_half_at_threshold (by decide : 3 ≤ 3)
  rw [deriv_majorityPoly_three_equal_half] at h
  exact (three_equal_cubic_eq_zero_iff (equalThreshold 3 : ℝ)).mp (by linarith)

/-- Tight rational enclosure $0.557506 < \mathrm{equalThreshold}\,3 < 0.557507$ for the ternary
equal-success threshold. -/
theorem equalThreshold_three_mem_Ioo :
    (equalThreshold 3 : ℝ) ∈ Set.Ioo (557506 / 1000000 : ℝ) (557507 / 1000000 : ℝ) := by
  rw [equalThreshold_three_coe]
  exact equalThresholdThreeVal_mem_Ioo

/-- At $m = 3$ and $p_B = p_R = p$, `majorityPoly 3 p p` has unique fixed point $1 / 2$ in
$[0, 1]$ if and only if $p \le \mathrm{equalThresholdThreeVal}$. -/
theorem fixedPts_majorityPoly_three_equal_unique_iff (p : unitInterval) :
    {x ∈ Set.Icc (0 : ℝ) 1 | majorityPoly 3 p p x = x} = {1 / 2} ↔
      (p : ℝ) ≤ equalThresholdThreeVal := by
  rw [fixedPts_majorityPoly_equal_eq_singleton_iff (by decide : 3 ≤ 3) p,
    ← Subtype.coe_le_coe, equalThreshold_three_coe]

/-- At $m = 3$ and $p_B = p_R = p$, `majorityPoly 3 p p` has three distinct fixed points
$\{\alpha, 1 / 2, 1 - \alpha\}$ with $\alpha \in [0, 1 / 2)$ in $[0, 1]$ if and only if
$\mathrm{equalThresholdThreeVal} < p$. -/
theorem fixedPts_majorityPoly_three_equal_three_iff (p : unitInterval) :
    (∃ α ∈ Set.Ico (0 : ℝ) (1 / 2),
      {x ∈ Set.Icc (0 : ℝ) 1 | majorityPoly 3 p p x = x} = {α, 1 / 2, 1 - α}) ↔
      equalThresholdThreeVal < (p : ℝ) := by
  rw [← one_lt_deriv_half_iff_three_fixedPts_majorityPoly_equal (by decide : 3 ≤ 3) p,
    one_lt_deriv_majorityPoly_three_equal_half_iff p]

/-- The $m = 4$ threshold `equalThreshold 4` is an exact root of the shifted midpoint-slope
quartic `fourEqualQuartic`. -/
theorem fourEqualQuartic_apply_equalThreshold :
    fourEqualQuartic (equalThreshold 4 : ℝ) = 0 := by
  have h := deriv_majorityPoly_equal_half_at_threshold (by decide : 3 ≤ 4)
  rw [deriv_majorityPoly_four_equal_half] at h
  rw [fourEqualQuartic_apply]
  linarith

/-- Tight rational enclosure $0.428420 < \mathrm{equalThreshold}\,4 < 0.428421$ for the quaternary
equal-success threshold. -/
theorem equalThreshold_four_mem_Ioo :
    (equalThreshold 4 : ℝ) ∈ Set.Ioo (428420 / 1000000 : ℝ) (428421 / 1000000 : ℝ) := by
  obtain ⟨r₁, hr₁Ioo, hr₁0, _⟩ := deriv_majorityPoly_four_equal_threshold
  have hEq : (equalThreshold 4 : ℝ) = r₁ :=
    strictMonoOn_fourEqualQuartic_Iic.injOn (equalThreshold 4).2.2
      (show r₁ ≤ 1 by linarith [hr₁Ioo.2])
      (fourEqualQuartic_apply_equalThreshold.trans hr₁0.symm)
  rwa [hEq]

/-- At $m = 4$ and $p_B = p_R = p$, `majorityPoly 4 p p` has unique fixed point $1 / 2$ in
$[0, 1]$ if and only if $p \le \mathrm{equalThreshold}\,4$. -/
theorem fixedPts_majorityPoly_four_equal_unique_iff (p : unitInterval) :
    {x ∈ Set.Icc (0 : ℝ) 1 | majorityPoly 4 p p x = x} = {1 / 2} ↔
      p ≤ equalThreshold 4 :=
  fixedPts_majorityPoly_equal_eq_singleton_iff (by decide : 3 ≤ 4) p

/-- At $m = 4$ and $p_B = p_R = p$, `majorityPoly 4 p p` has three distinct fixed points
$\{\alpha, 1 / 2, 1 - \alpha\}$ with $\alpha \in [0, 1 / 2)$ in $[0, 1]$ if and only if
$\mathrm{equalThreshold}\,4 < p$. -/
theorem fixedPts_majorityPoly_four_equal_three_iff (p : unitInterval) :
    (∃ α ∈ Set.Ico (0 : ℝ) (1 / 2),
      {x ∈ Set.Icc (0 : ℝ) 1 | majorityPoly 4 p p x = x} = {α, 1 / 2, 1 - α}) ↔
      equalThreshold 4 < p := by
  rw [← one_lt_deriv_half_iff_three_fixedPts_majorityPoly_equal (by decide : 3 ≤ 4) p,
    one_lt_deriv_majorityPoly_equal_half_iff (by decide : 3 ≤ 4) p]

/-! ### 3. Stochastic-Process Phase Transitions (`IsAbsMajorityProcess`) -/

private lemma processProbB_const_of_fixedPt {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {m : ℕ} {pB pR π₀ : unitInterval}
    {C : ℕ → List (Fin m) → Ω → TechState} {X Y : ℕ → List (Fin m) → Ω → ℕ}
    (hproc : IsAbsMajorityProcess P m pB pR π₀ C X Y)
    (hfix : majorityPoly m pB pR (π₀ : ℝ) = (π₀ : ℝ)) :
    ∀ t : ℕ, processProbB P C t = (π₀ : ℝ) := by
  intro t
  induction t with
  | zero => exact hproc.processProbB_zero
  | succ t ih => rw [hproc.processProbB_succ t, ih, hfix]

private lemma stationarity_of_fixedPt {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {m : ℕ} {pB pR π₀ q : unitInterval}
    {C : ℕ → List (Fin m) → Ω → TechState} {X Y : ℕ → List (Fin m) → Ω → ℕ}
    (hproc : IsAbsMajorityProcess P m pB pR π₀ C X Y) (hq : (π₀ : ℝ) = (q : ℝ))
    (hfix : majorityPoly m pB pR (q : ℝ) = (q : ℝ)) :
    (∀ t, processProbB P C t = (q : ℝ) ∧
      processJointLaw P C hproc.measurable_C t = iidTreeLaw m q) ∧
    Tendsto (processProbB P C) atTop (𝓝 (q : ℝ)) ∧
      Tendsto (processJointLaw P C hproc.measurable_C) atTop (𝓝 (iidTreeLaw m q)) := by
  have hconst : ∀ t, processProbB P C t = (q : ℝ) := fun t ↦
    (processProbB_const_of_fixedPt hproc (by rwa [hq]) t).trans hq
  have hlaw_const : ∀ t, processJointLaw P C hproc.measurable_C t = iidTreeLaw m q := fun t ↦ by
    rw [hproc.processJointLaw_eq_iidTreeLaw t]
    congr 1
    exact Subtype.ext (hconst t)
  have hprob_tend : Tendsto (processProbB P C) atTop (𝓝 (q : ℝ)) := by
    rw [funext hconst]
    exact tendsto_const_nhds
  exact ⟨fun t ↦ ⟨hconst t, hlaw_const t⟩, hprob_tend,
    (hproc.tendsto_processJointLaw_iff (iidTreeLaw m q)).mpr ⟨q, hprob_tend, rfl⟩⟩

section EqualProcess

/-- Subcritical and critical process convergence for $m \ge 3$ and
$p \le \mathrm{equalThreshold}\,m$: from every initial parameter $\pi_0 \in [0, 1]$,
`processProbB P C` converges to $1 / 2$ and `processJointLaw` converges weakly to
`iidTreeLaw m ⟨1 / 2, _⟩`. -/
theorem IsAbsMajorityProcess.tendsto_equal_of_le_threshold {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {m : ℕ} {p π₀ : unitInterval}
    {C : ℕ → List (Fin m) → Ω → TechState} {X Y : ℕ → List (Fin m) → Ω → ℕ}
    (hproc : IsAbsMajorityProcess P m p p π₀ C X Y) (hm : 3 ≤ m)
    (hp : p ≤ equalThreshold m) :
    Tendsto (processProbB P C) atTop (𝓝 (1 / 2)) ∧
      Tendsto (processJointLaw P C hproc.measurable_C) atTop
        (𝓝 (iidTreeLaw m ⟨1 / 2, by norm_num⟩)) := by
  obtain ⟨_, hprob, hlaw⟩ :=
    hproc.tendsto_of_unique_fixedPt
      ((fixedPts_majorityPoly_equal_eq_singleton_iff hm p).mpr hp)
  exact ⟨hprob, hlaw⟩

/-- Supercritical process phase transition for $m \ge 3$ and $\mathrm{equalThreshold}\,m < p$:
`processProbB P C` and `processJointLaw` converge to `equalLowerFixedPt m p` and its i.i.d. tree
law when $\pi_0 < 1 / 2$, remain stationary at $1 / 2$ and `iidTreeLaw m ⟨1 / 2, _⟩` across all
epochs when $\pi_0 = 1 / 2$, and converge to $1 - \mathrm{equalLowerFixedPt}\,m\,p$ and its i.i.d.
tree law when $1 / 2 < \pi_0$. -/
theorem IsAbsMajorityProcess.tendsto_equal_of_gt_threshold {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {m : ℕ} {p π₀ : unitInterval}
    {C : ℕ → List (Fin m) → Ω → TechState} {X Y : ℕ → List (Fin m) → Ω → ℕ}
    (hproc : IsAbsMajorityProcess P m p p π₀ C X Y) (hm : 3 ≤ m)
    (hp : equalThreshold m < p) :
    ((π₀ : ℝ) < 1 / 2 →
      Tendsto (processProbB P C) atTop (𝓝 (equalLowerFixedPt m p)) ∧
        Tendsto (processJointLaw P C hproc.measurable_C) atTop
          (𝓝 (iidTreeLaw m ⟨equalLowerFixedPt m p, equalLowerFixedPt_mem_Icc m p⟩))) ∧
    ((π₀ : ℝ) = 1 / 2 →
      (∀ t, processProbB P C t = 1 / 2 ∧
        processJointLaw P C hproc.measurable_C t = iidTreeLaw m ⟨1 / 2, by norm_num⟩) ∧
      Tendsto (processProbB P C) atTop (𝓝 (1 / 2)) ∧
        Tendsto (processJointLaw P C hproc.measurable_C) atTop
          (𝓝 (iidTreeLaw m ⟨1 / 2, by norm_num⟩))) ∧
    (1 / 2 < (π₀ : ℝ) →
      Tendsto (processProbB P C) atTop (𝓝 (1 - equalLowerFixedPt m p)) ∧
        Tendsto (processJointLaw P C hproc.measurable_C) atTop
          (𝓝 (iidTreeLaw m
            ⟨1 - equalLowerFixedPt m p, one_sub_equalLowerFixedPt_mem_Icc m p⟩))) := by
  obtain ⟨horb_lt, _, horb_gt⟩ :=
    tendsto_orbit_majorityPoly_equal_of_gt_threshold hm hp hproc.processProbB_succ
  refine ⟨fun hlt ↦ ?_, fun hEq ↦ ?_, fun hgt ↦ ?_⟩
  · have hprob := horb_lt ⟨by rw [hproc.processProbB_zero]; exact π₀.2.1,
      by rwa [hproc.processProbB_zero]⟩
    let αu : unitInterval := ⟨equalLowerFixedPt m p, equalLowerFixedPt_mem_Icc m p⟩
    exact ⟨hprob, (hproc.tendsto_processJointLaw_iff (iidTreeLaw m αu)).mpr ⟨αu, hprob, rfl⟩⟩
  · exact stationarity_of_fixedPt (q := ⟨1 / 2, by norm_num⟩) hproc hEq (majorityPoly_half m p)
  · have hprob := horb_gt ⟨by rwa [hproc.processProbB_zero],
      by rw [hproc.processProbB_zero]; exact π₀.2.2⟩
    let βu : unitInterval := ⟨1 - equalLowerFixedPt m p, one_sub_equalLowerFixedPt_mem_Icc m p⟩
    exact ⟨hprob, (hproc.tendsto_processJointLaw_iff (iidTreeLaw m βu)).mpr ⟨βu, hprob, rfl⟩⟩

/-- Complete equal-success phase-transition theorem for $m \ge 3$: there exists a unique critical
threshold $p_{\mathrm{crit}} \in (0, 1)$ (equal to `equalThreshold m`) separating global
convergence to the unique fixed point $1 / 2$ for $p \le p_{\mathrm{crit}}$ from the symmetric
three-fixed-point regime $\{\alpha, 1 / 2, 1 - \alpha\}$ ($\alpha < 1 / 2$) and initial-density
phase transition for $p > p_{\mathrm{crit}}$ across all realizations of
`IsAbsMajorityProcess`. -/
theorem IsAbsMajorityProcess.main_equal.{u} {m : ℕ} (hm : 3 ≤ m) :
    ∃! p_crit : unitInterval,
      (p_crit : ℝ) ∈ Set.Ioo 0 1 ∧
      (∀ p : unitInterval, p ≤ p_crit →
        {x ∈ Set.Icc (0 : ℝ) 1 | majorityPoly m p p x = x} = {1 / 2} ∧
        ∀ {Ω : Type u} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
          {π₀ : unitInterval} {C : ℕ → List (Fin m) → Ω → TechState}
          {X Y : ℕ → List (Fin m) → Ω → ℕ}
          (hproc : IsAbsMajorityProcess P m p p π₀ C X Y),
          Tendsto (processProbB P C) atTop (𝓝 (1 / 2)) ∧
            Tendsto (processJointLaw P C hproc.measurable_C) atTop
              (𝓝 (iidTreeLaw m ⟨1 / 2, by norm_num⟩))) ∧
      (∀ p : unitInterval, p_crit < p →
        ∃! α : unitInterval, (α : ℝ) < 1 / 2 ∧
          {x ∈ Set.Icc (0 : ℝ) 1 | majorityPoly m p p x = x} =
            {(α : ℝ), 1 / 2, 1 - (α : ℝ)} ∧
          ∀ {Ω : Type u} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
            {π₀ : unitInterval} {C : ℕ → List (Fin m) → Ω → TechState}
            {X Y : ℕ → List (Fin m) → Ω → ℕ}
            (hproc : IsAbsMajorityProcess P m p p π₀ C X Y),
            ((π₀ : ℝ) < 1 / 2 →
              Tendsto (processProbB P C) atTop (𝓝 (α : ℝ)) ∧
                Tendsto (processJointLaw P C hproc.measurable_C) atTop
                  (𝓝 (iidTreeLaw m α))) ∧
            ((π₀ : ℝ) = 1 / 2 →
              Tendsto (processProbB P C) atTop (𝓝 (1 / 2)) ∧
                Tendsto (processJointLaw P C hproc.measurable_C) atTop
                  (𝓝 (iidTreeLaw m ⟨1 / 2, by norm_num⟩))) ∧
            (1 / 2 < (π₀ : ℝ) →
              Tendsto (processProbB P C) atTop (𝓝 (1 - (α : ℝ))) ∧
                Tendsto (processJointLaw P C hproc.measurable_C) atTop
                  (𝓝 (iidTreeLaw m (unitInterval.symm α))))) := by
  refine ⟨equalThreshold m, ⟨equalThreshold_coe_mem_Ioo hm, ?_, ?_⟩, ?_⟩
  · intro p hp
    exact ⟨(fixedPts_majorityPoly_equal_eq_singleton_iff hm p).mpr hp,
      fun hproc ↦ hproc.tendsto_equal_of_le_threshold hm hp⟩
  · intro p hp
    let α₀ : unitInterval := ⟨equalLowerFixedPt m p, equalLowerFixedPt_mem_Icc m p⟩
    refine ⟨α₀, ⟨(equalLowerFixedPt_mem_Ico hm hp).2,
      fixedPts_majorityPoly_equal_of_gt_threshold hm hp, ?_⟩, ?_⟩
    · intro Ω _ P _ π₀ C X Y hproc
      obtain ⟨hlt, hEq, hgt⟩ := hproc.tendsto_equal_of_gt_threshold hm hp
      exact ⟨hlt, fun h ↦ (hEq h).2, hgt⟩
    · rintro β ⟨hβ_lt, hβ_set, _⟩
      ext
      have hmem : (β : ℝ) ∈ {x ∈ Set.Icc (0 : ℝ) 1 | majorityPoly m p p x = x} := by
        rw [hβ_set]
        exact .inl rfl
      exact eq_equalLowerFixedPt_of_fixedPt hm hp ⟨β.2.1, hβ_lt⟩ hmem.2
  · rintro q ⟨_, hq_le, hq_gt⟩
    rcases lt_trichotomy q (equalThreshold m) with hlt | hEq | hgt
    · obtain ⟨α, ⟨hα_lt, hα_set, _⟩, _⟩ := hq_gt (equalThreshold m) hlt
      have hsing :=
        (fixedPts_majorityPoly_equal_eq_singleton_iff hm (equalThreshold m)).mpr le_rfl
      rw [hsing] at hα_set
      have hmem : (α : ℝ) ∈ ({1 / 2} : Set ℝ) := by
        rw [hα_set]
        exact .inl rfl
      rw [Set.mem_singleton_iff] at hmem
      linarith
    · exact hEq
    · have hsing := (hq_le q le_rfl).1
      rw [fixedPts_majorityPoly_equal_of_gt_threshold hm hgt] at hsing
      have hlow := (equalLowerFixedPt_mem_Ico hm hgt).2
      have hmem : equalLowerFixedPt m q ∈ ({1 / 2} : Set ℝ) := by
        rw [← hsing]
        exact .inl rfl
      rw [Set.mem_singleton_iff] at hmem
      linarith

end EqualProcess

section AsymmetricProcess

/-- The critical asymmetric tangent fixed point $2 / 3 - 1 / \sqrt{3}$ lies in $[0, 1]$. -/
theorem two_thirds_sub_inv_sqrt_three_mem_Icc :
    (2 / 3 - 1 / Real.sqrt 3 : ℝ) ∈ Set.Icc 0 1 := by
  have hs3_pos : 0 < Real.sqrt 3 := Real.sqrt_pos.mpr (by norm_num)
  have hs3_sq : Real.sqrt 3 ^ 2 = 3 := Real.sq_sqrt (by norm_num)
  have hlt : (3 / 2 : ℝ) < Real.sqrt 3 := by nlinarith
  have hinv_pos : 0 < 1 / Real.sqrt 3 := one_div_pos.mpr hs3_pos
  have hinv_lt : 1 / Real.sqrt 3 < 2 / 3 := by
    rw [div_lt_div_iff₀ hs3_pos (by norm_num)]
    linarith
  exact ⟨by linarith, by linarith⟩

/-- For $p_R \ge \sqrt{3} - 1$, the smaller root `asymmetricCubicRoot₁ pR` belongs to $[0, 1]$. -/
theorem asymmetricCubicRoot₁_mem_Icc {pR : unitInterval}
    (hpR : Real.sqrt 3 - 1 ≤ (pR : ℝ)) :
    asymmetricCubicRoot₁ pR ∈ Set.Icc 0 1 :=
  ⟨asymmetricCubicRoot₁_nonneg hpR,
    (asymmetricCubicRoot₁_le_asymmetricCubicRoot₂ hpR).trans (asymmetricCubicRoot₂_lt_one hpR).le⟩

/-- For $p_R \ge \sqrt{3} - 1$, the larger root `asymmetricCubicRoot₂ pR` belongs to $[0, 1]$. -/
theorem asymmetricCubicRoot₂_mem_Icc {pR : unitInterval}
    (hpR : Real.sqrt 3 - 1 ≤ (pR : ℝ)) :
    asymmetricCubicRoot₂ pR ∈ Set.Icc 0 1 :=
  ⟨(asymmetricCubicRoot₂_pos hpR).le, (asymmetricCubicRoot₂_lt_one hpR).le⟩

/-- Subcritical asymmetric process convergence ($m = 3$, $p_B = 1$, $p_R < \sqrt{3} - 1$): for
every initial parameter $\pi_0 \in [0, 1]$, `processProbB P C` converges to $1$ and
`processJointLaw` converges weakly to `iidTreeLaw 3 1`. -/
theorem IsAbsMajorityProcess.tendsto_three_one_of_lt {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {pR π₀ : unitInterval}
    {C : ℕ → List (Fin 3) → Ω → TechState} {X Y : ℕ → List (Fin 3) → Ω → ℕ}
    (hproc : IsAbsMajorityProcess P 3 1 pR π₀ C X Y)
    (hpR : (pR : ℝ) < Real.sqrt 3 - 1) :
    Tendsto (processProbB P C) atTop (𝓝 1) ∧
      Tendsto (processJointLaw P C hproc.measurable_C) atTop (𝓝 (iidTreeLaw 3 1)) := by
  obtain ⟨hmem, hprob, hlaw⟩ :=
    hproc.tendsto_of_unique_fixedPt (fixedPts_majorityPoly_three_one_of_lt hpR)
  have h1 : (⟨1, hmem⟩ : unitInterval) = 1 := Subtype.ext rfl
  rw [h1] at hlaw
  exact ⟨hprob, hlaw⟩

/-- Critical asymmetric process convergence ($m = 3$, $p_B = 1$, $p_R = \sqrt{3} - 1$):
`processProbB P C` and `processJointLaw` converge to $\alpha = 2 / 3 - 1 / \sqrt{3}$ and its
i.i.d. law when $\pi_0 < \alpha$, to $1$ and `iidTreeLaw 3 1` when $\alpha < \pi_0 < 1$, and
remain stationary at $\pi_0$ and `iidTreeLaw 3 π₀` when $\pi_0 \in \{\alpha, 1\}$. -/
theorem IsAbsMajorityProcess.tendsto_three_one_of_eq {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {pR π₀ : unitInterval}
    {C : ℕ → List (Fin 3) → Ω → TechState} {X Y : ℕ → List (Fin 3) → Ω → ℕ}
    (hproc : IsAbsMajorityProcess P 3 1 pR π₀ C X Y)
    (hpR : (pR : ℝ) = Real.sqrt 3 - 1) :
    ((π₀ : ℝ) < 2 / 3 - 1 / Real.sqrt 3 →
      Tendsto (processProbB P C) atTop (𝓝 (2 / 3 - 1 / Real.sqrt 3)) ∧
        Tendsto (processJointLaw P C hproc.measurable_C) atTop
          (𝓝 (iidTreeLaw 3
            ⟨2 / 3 - 1 / Real.sqrt 3, two_thirds_sub_inv_sqrt_three_mem_Icc⟩))) ∧
    (2 / 3 - 1 / Real.sqrt 3 < (π₀ : ℝ) ∧ (π₀ : ℝ) < 1 →
      Tendsto (processProbB P C) atTop (𝓝 1) ∧
        Tendsto (processJointLaw P C hproc.measurable_C) atTop (𝓝 (iidTreeLaw 3 1))) ∧
    ((π₀ : ℝ) ∈ ({2 / 3 - 1 / Real.sqrt 3, 1} : Set ℝ) →
      (∀ t, processProbB P C t = (π₀ : ℝ) ∧
        processJointLaw P C hproc.measurable_C t = iidTreeLaw 3 π₀) ∧
      Tendsto (processProbB P C) atTop (𝓝 (π₀ : ℝ)) ∧
        Tendsto (processJointLaw P C hproc.measurable_C) atTop (𝓝 (iidTreeLaw 3 π₀))) := by
  obtain ⟨horb_lt, horb_mid, _⟩ :=
    tendsto_orbit_majorityPoly_three_one_of_eq hpR hproc.processProbB_succ
  refine ⟨fun hlt ↦ ?_, fun hmid ↦ ?_, fun hmem ↦ ?_⟩
  · have hprob := horb_lt ⟨by rw [hproc.processProbB_zero]; exact π₀.2.1,
      by rwa [hproc.processProbB_zero]⟩
    let αc : unitInterval := ⟨2 / 3 - 1 / Real.sqrt 3, two_thirds_sub_inv_sqrt_three_mem_Icc⟩
    exact ⟨hprob, (hproc.tendsto_processJointLaw_iff (iidTreeLaw 3 αc)).mpr ⟨αc, hprob, rfl⟩⟩
  · have hprob := horb_mid ⟨by rw [hproc.processProbB_zero]; exact hmid.1,
      by rw [hproc.processProbB_zero]; exact hmid.2⟩
    exact ⟨hprob, (hproc.tendsto_processJointLaw_iff (iidTreeLaw 3 1)).mpr ⟨1, hprob, rfl⟩⟩
  · have hfix : (π₀ : ℝ) ∈ {x ∈ Set.Icc (0 : ℝ) 1 | majorityPoly 3 1 pR x = x} := by
      rw [fixedPts_majorityPoly_three_one_of_eq hpR]
      exact hmem
    exact stationarity_of_fixedPt (q := π₀) hproc rfl hfix.2

/-- Supercritical asymmetric process convergence ($m = 3$, $p_B = 1$, $\sqrt{3} - 1 < p_R$):
`processProbB P C` and `processJointLaw` converge to `asymmetricCubicRoot₁ pR` and its i.i.d. law
when $\pi_0 < \alpha_2(p_R)$, to $1$ and `iidTreeLaw 3 1` when $\alpha_2(p_R) < \pi_0$, and remain
stationary at $\alpha_2(p_R)$ and its i.i.d. law when $\pi_0 = \alpha_2(p_R)$. -/
theorem IsAbsMajorityProcess.tendsto_three_one_of_gt {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {pR π₀ : unitInterval}
    {C : ℕ → List (Fin 3) → Ω → TechState} {X Y : ℕ → List (Fin 3) → Ω → ℕ}
    (hproc : IsAbsMajorityProcess P 3 1 pR π₀ C X Y)
    (hpR : Real.sqrt 3 - 1 < (pR : ℝ)) :
    ((π₀ : ℝ) < asymmetricCubicRoot₂ pR →
      Tendsto (processProbB P C) atTop (𝓝 (asymmetricCubicRoot₁ pR)) ∧
        Tendsto (processJointLaw P C hproc.measurable_C) atTop
          (𝓝 (iidTreeLaw 3 ⟨asymmetricCubicRoot₁ pR, asymmetricCubicRoot₁_mem_Icc hpR.le⟩))) ∧
    (asymmetricCubicRoot₂ pR < (π₀ : ℝ) →
      Tendsto (processProbB P C) atTop (𝓝 1) ∧
        Tendsto (processJointLaw P C hproc.measurable_C) atTop (𝓝 (iidTreeLaw 3 1))) ∧
    ((π₀ : ℝ) = asymmetricCubicRoot₂ pR →
      (∀ t, processProbB P C t = asymmetricCubicRoot₂ pR ∧
        processJointLaw P C hproc.measurable_C t =
          iidTreeLaw 3 ⟨asymmetricCubicRoot₂ pR, asymmetricCubicRoot₂_mem_Icc hpR.le⟩) ∧
      Tendsto (processProbB P C) atTop (𝓝 (asymmetricCubicRoot₂ pR)) ∧
        Tendsto (processJointLaw P C hproc.measurable_C) atTop
          (𝓝 (iidTreeLaw 3 ⟨asymmetricCubicRoot₂ pR, asymmetricCubicRoot₂_mem_Icc hpR.le⟩))) := by
  obtain ⟨horb_lt, horb_gt, _⟩ :=
    tendsto_orbit_majorityPoly_three_one_of_gt hpR hproc.processProbB_succ
  refine ⟨fun hlt ↦ ?_, fun hgt ↦ ?_, fun hEq ↦ ?_⟩
  · have hprob := horb_lt ⟨by rw [hproc.processProbB_zero]; exact π₀.2.1,
      by rwa [hproc.processProbB_zero]⟩
    let α₁ : unitInterval := ⟨asymmetricCubicRoot₁ pR, asymmetricCubicRoot₁_mem_Icc hpR.le⟩
    exact ⟨hprob, (hproc.tendsto_processJointLaw_iff (iidTreeLaw 3 α₁)).mpr ⟨α₁, hprob, rfl⟩⟩
  · have hprob := horb_gt ⟨by rwa [hproc.processProbB_zero],
      by rw [hproc.processProbB_zero]; exact π₀.2.2⟩
    exact ⟨hprob, (hproc.tendsto_processJointLaw_iff (iidTreeLaw 3 1)).mpr ⟨1, hprob, rfl⟩⟩
  · have hfix : asymmetricCubicRoot₂ pR ∈
        {x ∈ Set.Icc (0 : ℝ) 1 | majorityPoly 3 1 pR x = x} := by
      rw [fixedPts_majorityPoly_three_one_of_gt hpR]
      exact .inr (.inl rfl)
    exact stationarity_of_fixedPt
      (q := ⟨asymmetricCubicRoot₂ pR, asymmetricCubicRoot₂_mem_Icc hpR.le⟩) hproc hEq hfix.2

/-- Packaged asymmetric cubic phase-transition theorem for
`IsAbsMajorityProcess P 3 1 pR π₀ C X Y` across all $p_R \in [0, 1]$ ($p_R < \sqrt{3} - 1$,
$p_R = \sqrt{3} - 1$, and $\sqrt{3} - 1 < p_R$). -/
theorem IsAbsMajorityProcess.main_unequal {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {pR π₀ : unitInterval}
    {C : ℕ → List (Fin 3) → Ω → TechState} {X Y : ℕ → List (Fin 3) → Ω → ℕ}
    (hproc : IsAbsMajorityProcess P 3 1 pR π₀ C X Y) :
    ((pR : ℝ) < Real.sqrt 3 - 1 →
      {x ∈ Set.Icc (0 : ℝ) 1 | majorityPoly 3 1 pR x = x} = {1} ∧
      Tendsto (processProbB P C) atTop (𝓝 1) ∧
        Tendsto (processJointLaw P C hproc.measurable_C) atTop (𝓝 (iidTreeLaw 3 1))) ∧
    ((pR : ℝ) = Real.sqrt 3 - 1 →
      {x ∈ Set.Icc (0 : ℝ) 1 | majorityPoly 3 1 pR x = x} =
        {2 / 3 - 1 / Real.sqrt 3, 1} ∧
      ((π₀ : ℝ) < 2 / 3 - 1 / Real.sqrt 3 →
        Tendsto (processProbB P C) atTop (𝓝 (2 / 3 - 1 / Real.sqrt 3)) ∧
          Tendsto (processJointLaw P C hproc.measurable_C) atTop
            (𝓝 (iidTreeLaw 3
              ⟨2 / 3 - 1 / Real.sqrt 3, two_thirds_sub_inv_sqrt_three_mem_Icc⟩))) ∧
      (2 / 3 - 1 / Real.sqrt 3 < (π₀ : ℝ) ∧ (π₀ : ℝ) < 1 →
        Tendsto (processProbB P C) atTop (𝓝 1) ∧
          Tendsto (processJointLaw P C hproc.measurable_C) atTop (𝓝 (iidTreeLaw 3 1))) ∧
      ((π₀ : ℝ) ∈ ({2 / 3 - 1 / Real.sqrt 3, 1} : Set ℝ) →
        Tendsto (processProbB P C) atTop (𝓝 (π₀ : ℝ)) ∧
          Tendsto (processJointLaw P C hproc.measurable_C) atTop (𝓝 (iidTreeLaw 3 π₀)))) ∧
    (∀ hpR : Real.sqrt 3 - 1 < (pR : ℝ),
      {x ∈ Set.Icc (0 : ℝ) 1 | majorityPoly 3 1 pR x = x} =
        {asymmetricCubicRoot₁ pR, asymmetricCubicRoot₂ pR, 1} ∧
      asymmetricCubicRoot₁ pR < asymmetricCubicRoot₂ pR ∧
      asymmetricCubicRoot₂ pR < 1 ∧
      ((pR : ℝ) < 1 → 0 < asymmetricCubicRoot₁ pR) ∧
      ((π₀ : ℝ) < asymmetricCubicRoot₂ pR →
        Tendsto (processProbB P C) atTop (𝓝 (asymmetricCubicRoot₁ pR)) ∧
          Tendsto (processJointLaw P C hproc.measurable_C) atTop
            (𝓝 (iidTreeLaw 3 ⟨asymmetricCubicRoot₁ pR, asymmetricCubicRoot₁_mem_Icc hpR.le⟩))) ∧
      (asymmetricCubicRoot₂ pR < (π₀ : ℝ) →
        Tendsto (processProbB P C) atTop (𝓝 1) ∧
          Tendsto (processJointLaw P C hproc.measurable_C) atTop (𝓝 (iidTreeLaw 3 1))) ∧
      ((π₀ : ℝ) = asymmetricCubicRoot₂ pR →
        Tendsto (processProbB P C) atTop (𝓝 (asymmetricCubicRoot₂ pR)) ∧
          Tendsto (processJointLaw P C hproc.measurable_C) atTop
            (𝓝 (iidTreeLaw 3
              ⟨asymmetricCubicRoot₂ pR, asymmetricCubicRoot₂_mem_Icc hpR.le⟩)))) := by
  refine ⟨fun hlt ↦ ⟨fixedPts_majorityPoly_three_one_of_lt hlt,
      hproc.tendsto_three_one_of_lt hlt⟩,
    fun hEq ↦ ?_,
    fun hgt ↦ ?_⟩
  · obtain ⟨hc1, hc2, hc3⟩ := hproc.tendsto_three_one_of_eq hEq
    exact ⟨fixedPts_majorityPoly_three_one_of_eq hEq, hc1, hc2, fun h ↦ (hc3 h).2⟩
  · obtain ⟨hs1, hs2, hs3⟩ := hproc.tendsto_three_one_of_gt hgt
    exact ⟨fixedPts_majorityPoly_three_one_of_gt hgt,
      asymmetricCubicRoot₁_lt_asymmetricCubicRoot₂ hgt,
      asymmetricCubicRoot₂_lt_one hgt.le,
      fun hp1 ↦ asymmetricCubicRoot₁_pos hgt.le hp1,
      hs1, hs2, fun h ↦ (hs3 h).2⟩

/-- Process-level supercritical counterexample at $m = 3$, $p_B = 1$, $p_R = 4 / 5 \in
(\sqrt{3} - 1, 1)$, and $\pi_0 = \alpha_2(p_R)$: there exists a probability space and an
`IsAbsMajorityProcess` realization whose state-`B` probability converges to $\alpha_2(p_R) \in
(0, 1)$, fails to converge to $1$, and whose joint configuration law fails to converge weakly to
`iidTreeLaw 3 1`. -/
theorem exists_process_three_one_at_alpha2_not_tendsto_one :
    ∃ (pR π₀ : unitInterval) (Ω : Type) (_ : MeasurableSpace Ω) (P : Measure Ω)
      (_ : IsProbabilityMeasure P) (C : ℕ → List (Fin 3) → Ω → TechState)
      (X Y : ℕ → List (Fin 3) → Ω → ℕ) (hproc : IsAbsMajorityProcess P 3 1 pR π₀ C X Y),
      (pR : ℝ) ∈ Set.Ioo (Real.sqrt 3 - 1) 1 ∧
      (π₀ : ℝ) = asymmetricCubicRoot₂ pR ∧
      asymmetricCubicRoot₂ pR ∈ Set.Ioo (0 : ℝ) 1 ∧
      Tendsto (processProbB P C) atTop (𝓝 (asymmetricCubicRoot₂ pR)) ∧
      ¬ Tendsto (processProbB P C) atTop (𝓝 1) ∧
      ¬ Tendsto (processJointLaw P C hproc.measurable_C) atTop (𝓝 (iidTreeLaw 3 1)) := by
  let pR : unitInterval := ⟨4 / 5, by norm_num⟩
  have hpR_gt : Real.sqrt 3 - 1 < (pR : ℝ) := by
    change Real.sqrt 3 - 1 < 4 / 5
    have hsq : Real.sqrt 3 ^ 2 = 3 := Real.sq_sqrt (by norm_num)
    have hnonneg : 0 ≤ Real.sqrt 3 := Real.sqrt_nonneg 3
    nlinarith
  have hpR_lt : (pR : ℝ) < 1 := by
    change (4 / 5 : ℝ) < 1
    norm_num
  have hα2_Ioo : asymmetricCubicRoot₂ pR ∈ Set.Ioo (0 : ℝ) 1 :=
    ⟨asymmetricCubicRoot₂_pos hpR_gt.le, asymmetricCubicRoot₂_lt_one hpR_gt.le⟩
  let π₀ : unitInterval := ⟨asymmetricCubicRoot₂ pR, asymmetricCubicRoot₂_mem_Icc hpR_gt.le⟩
  obtain ⟨Ω, mΩ, P, hP, C, X, Y, hproc⟩ := exists_isAbsMajorityProcess 3 1 pR π₀
  let _ : MeasurableSpace Ω := mΩ
  let _ : IsProbabilityMeasure P := hP
  have hprob : Tendsto (processProbB P C) atTop (𝓝 (asymmetricCubicRoot₂ pR)) :=
    ((hproc.tendsto_three_one_of_gt hpR_gt).2.2 rfl).2.1
  have hnot_prob : ¬ Tendsto (processProbB P C) atTop (𝓝 1) := fun h1 ↦
    hα2_Ioo.2.ne (tendsto_nhds_unique hprob h1)
  have hnot_law :
      ¬ Tendsto (processJointLaw P C hproc.measurable_C) atTop (𝓝 (iidTreeLaw 3 1)) := by
    intro hlaw
    obtain ⟨π, hπ_tend, hπ_eq⟩ := (hproc.tendsto_processJointLaw_iff (iidTreeLaw 3 1)).mp hlaw
    have hπ1 : π = 1 := (iidTreeLaw_injective 3 hπ_eq).symm
    subst hπ1
    exact hnot_prob hπ_tend
  exact ⟨pR, π₀, Ω, mΩ, P, hP, C, X, Y, hproc, ⟨hpR_gt, hpR_lt⟩, rfl, hα2_Ioo, hprob,
    hnot_prob, hnot_law⟩

end AsymmetricProcess

/-! ### 4. Concrete Supercritical Phase-Transition Realizations -/

/-- Concrete intended-domain realization of the supercritical equal-success phase transition on
$\mathbb{T}_3$ at $p = 3 / 4 \in (\mathrm{equalThreshold}\,3, 1)$: initial state-`B` densities
$\pi_0 = 1 / 4$ and $\pi'_0 = 3 / 4$ generate genuine `IsAbsMajorityProcess` trajectories whose
joint configuration laws converge weakly to distinct non-degenerate i.i.d. laws `iidTreeLaw 3 α`
and `iidTreeLaw 3 (unitInterval.symm α)` with $0 < \alpha < 1 / 2$. -/
theorem exists_supercritical_equal_process_phase_transition :
    ∃ (p α : unitInterval)
      (Ω₁ : Type) (_ : MeasurableSpace Ω₁) (P₁ : Measure Ω₁) (_ : IsProbabilityMeasure P₁)
      (C₁ : ℕ → List (Fin 3) → Ω₁ → TechState) (X₁ Y₁ : ℕ → List (Fin 3) → Ω₁ → ℕ)
      (hproc₁ : IsAbsMajorityProcess P₁ 3 p p ⟨1 / 4, by norm_num⟩ C₁ X₁ Y₁)
      (Ω₂ : Type) (_ : MeasurableSpace Ω₂) (P₂ : Measure Ω₂) (_ : IsProbabilityMeasure P₂)
      (C₂ : ℕ → List (Fin 3) → Ω₂ → TechState) (X₂ Y₂ : ℕ → List (Fin 3) → Ω₂ → ℕ)
      (hproc₂ : IsAbsMajorityProcess P₂ 3 p p ⟨3 / 4, by norm_num⟩ C₂ X₂ Y₂),
      (rootedRegularTree 3).IsTree ∧
      equalThreshold 3 < p ∧ p < 1 ∧
      0 < (α : ℝ) ∧ (α : ℝ) < 1 / 2 ∧
      Tendsto (processJointLaw P₁ C₁ hproc₁.measurable_C) atTop (𝓝 (iidTreeLaw 3 α)) ∧
      Tendsto (processJointLaw P₂ C₂ hproc₂.measurable_C) atTop
        (𝓝 (iidTreeLaw 3 (unitInterval.symm α))) ∧
      iidTreeLaw 3 α ≠ iidTreeLaw 3 (unitInterval.symm α) := by
  let p : unitInterval := ⟨3 / 4, by norm_num⟩
  have hp_gt : equalThreshold 3 < p := by
    change (equalThreshold 3 : ℝ) < 3 / 4
    linarith [(equalThreshold_three_mem_Ioo).2]
  have hp_lt : p < 1 := by
    change (3 / 4 : ℝ) < 1
    norm_num
  let α : unitInterval := ⟨equalLowerFixedPt 3 p, equalLowerFixedPt_mem_Icc 3 p⟩
  have hα_Ioo := equalLowerFixedPt_mem_Ioo (by decide : 3 ≤ 3) hp_gt hp_lt
  obtain ⟨Ω₁, mΩ₁, P₁, hP₁, C₁, X₁, Y₁, hproc₁⟩ :=
    exists_isAbsMajorityProcess 3 p p ⟨1 / 4, by norm_num⟩
  obtain ⟨Ω₂, mΩ₂, P₂, hP₂, C₂, X₂, Y₂, hproc₂⟩ :=
    exists_isAbsMajorityProcess 3 p p ⟨3 / 4, by norm_num⟩
  let _ : MeasurableSpace Ω₁ := mΩ₁
  let _ : IsProbabilityMeasure P₁ := hP₁
  let _ : MeasurableSpace Ω₂ := mΩ₂
  let _ : IsProbabilityMeasure P₂ := hP₂
  have hlaw₁ : Tendsto (processJointLaw P₁ C₁ hproc₁.measurable_C) atTop (𝓝 (iidTreeLaw 3 α)) :=
    ((hproc₁.tendsto_equal_of_gt_threshold (by decide : 3 ≤ 3) hp_gt).1
      (by norm_num : ((⟨1 / 4, by norm_num⟩ : unitInterval) : ℝ) < 1 / 2)).2
  have hlaw₂ : Tendsto (processJointLaw P₂ C₂ hproc₂.measurable_C) atTop
      (𝓝 (iidTreeLaw 3 (unitInterval.symm α))) :=
    ((hproc₂.tendsto_equal_of_gt_threshold (by decide : 3 ≤ 3) hp_gt).2.2
      (by norm_num : (1 / 2 : ℝ) < ((⟨3 / 4, by norm_num⟩ : unitInterval) : ℝ))).2
  have hne : iidTreeLaw 3 α ≠ iidTreeLaw 3 (unitInterval.symm α) := by
    intro hEq
    have hval : (α : ℝ) = 1 - (α : ℝ) := congrArg Subtype.val (iidTreeLaw_injective 3 hEq)
    linarith [hα_Ioo.2]
  exact ⟨p, α, Ω₁, mΩ₁, P₁, hP₁, C₁, X₁, Y₁, hproc₁, Ω₂, mΩ₂, P₂, hP₂, C₂, X₂, Y₂, hproc₂,
    isTree_rootedRegularTree 3, hp_gt, hp_lt, hα_Ioo.1, hα_Ioo.2, hlaw₁, hlaw₂, hne⟩

/-- Concrete intended-domain realization of the supercritical asymmetric phase transition on
$\mathbb{T}_3$ at $p_B = 1$ and $p_R = 4 / 5 \in (\sqrt{3} - 1, 1)$: initial state-`B` densities
$\pi_0 = 0$ and $\pi'_0 = 1$ generate genuine `IsAbsMajorityProcess` trajectories whose joint
configuration laws converge weakly to distinct i.i.d. laws `iidTreeLaw 3 α₁` and `iidTreeLaw 3 1`
with $0 < \alpha_1 < 1$. -/
theorem exists_supercritical_asymmetric_process_phase_transition :
    ∃ (pR α₁ : unitInterval)
      (Ω₁ : Type) (_ : MeasurableSpace Ω₁) (P₁ : Measure Ω₁) (_ : IsProbabilityMeasure P₁)
      (C₁ : ℕ → List (Fin 3) → Ω₁ → TechState) (X₁ Y₁ : ℕ → List (Fin 3) → Ω₁ → ℕ)
      (hproc₁ : IsAbsMajorityProcess P₁ 3 1 pR 0 C₁ X₁ Y₁)
      (Ω₂ : Type) (_ : MeasurableSpace Ω₂) (P₂ : Measure Ω₂) (_ : IsProbabilityMeasure P₂)
      (C₂ : ℕ → List (Fin 3) → Ω₂ → TechState) (X₂ Y₂ : ℕ → List (Fin 3) → Ω₂ → ℕ)
      (hproc₂ : IsAbsMajorityProcess P₂ 3 1 pR 1 C₂ X₂ Y₂),
      (rootedRegularTree 3).IsTree ∧
      (pR : ℝ) ∈ Set.Ioo (Real.sqrt 3 - 1) 1 ∧
      0 < (α₁ : ℝ) ∧ (α₁ : ℝ) < 1 ∧
      Tendsto (processJointLaw P₁ C₁ hproc₁.measurable_C) atTop (𝓝 (iidTreeLaw 3 α₁)) ∧
      Tendsto (processJointLaw P₂ C₂ hproc₂.measurable_C) atTop (𝓝 (iidTreeLaw 3 1)) ∧
      iidTreeLaw 3 α₁ ≠ iidTreeLaw 3 1 := by
  let pR : unitInterval := ⟨4 / 5, by norm_num⟩
  have hpR_gt : Real.sqrt 3 - 1 < (pR : ℝ) := by
    change Real.sqrt 3 - 1 < 4 / 5
    have hsq : Real.sqrt 3 ^ 2 = 3 := Real.sq_sqrt (by norm_num)
    have hnonneg : 0 ≤ Real.sqrt 3 := Real.sqrt_nonneg 3
    nlinarith
  have hpR_lt : (pR : ℝ) < 1 := by
    change (4 / 5 : ℝ) < 1
    norm_num
  let α₁ : unitInterval := ⟨asymmetricCubicRoot₁ pR, asymmetricCubicRoot₁_mem_Icc hpR_gt.le⟩
  have hα₁_pos : 0 < (α₁ : ℝ) := asymmetricCubicRoot₁_pos hpR_gt.le hpR_lt
  have hα₁_lt : (α₁ : ℝ) < 1 :=
    (asymmetricCubicRoot₁_lt_asymmetricCubicRoot₂ hpR_gt).trans
      (asymmetricCubicRoot₂_lt_one hpR_gt.le)
  obtain ⟨Ω₁, mΩ₁, P₁, hP₁, C₁, X₁, Y₁, hproc₁⟩ := exists_isAbsMajorityProcess 3 1 pR 0
  obtain ⟨Ω₂, mΩ₂, P₂, hP₂, C₂, X₂, Y₂, hproc₂⟩ := exists_isAbsMajorityProcess 3 1 pR 1
  let _ : MeasurableSpace Ω₁ := mΩ₁
  let _ : IsProbabilityMeasure P₁ := hP₁
  let _ : MeasurableSpace Ω₂ := mΩ₂
  let _ : IsProbabilityMeasure P₂ := hP₂
  have hlaw₁ : Tendsto (processJointLaw P₁ C₁ hproc₁.measurable_C) atTop (𝓝 (iidTreeLaw 3 α₁)) :=
    ((hproc₁.tendsto_three_one_of_gt hpR_gt).1
      (by simpa using asymmetricCubicRoot₂_pos hpR_gt.le)).2
  have hlaw₂ : Tendsto (processJointLaw P₂ C₂ hproc₂.measurable_C) atTop (𝓝 (iidTreeLaw 3 1)) :=
    ((hproc₂.tendsto_three_one_of_gt hpR_gt).2.1
      (by simpa using asymmetricCubicRoot₂_lt_one hpR_gt.le)).2
  have hne : iidTreeLaw 3 α₁ ≠ iidTreeLaw 3 1 := by
    intro hEq
    have hval : (α₁ : ℝ) = 1 := congrArg Subtype.val (iidTreeLaw_injective 3 hEq)
    linarith
  exact ⟨pR, α₁, Ω₁, mΩ₁, P₁, hP₁, C₁, X₁, Y₁, hproc₁, Ω₂, mΩ₂, P₂, hP₂, C₂, X₂, Y₂, hproc₂,
    isTree_rootedRegularTree 3, ⟨hpR_gt, hpR_lt⟩, hα₁_pos, hα₁_lt, hlaw₁, hlaw₂, hne⟩

end Papers.arxiv_2405_12418

end
