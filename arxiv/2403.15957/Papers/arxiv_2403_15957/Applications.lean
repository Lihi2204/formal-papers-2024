module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Pradeep Dubey, Siddhartha Sahi, and
   Guanyang Wang, "Putting all eggs in one basket: some insights from a correlation inequality",
   arXiv:2403.15957 (2024-03-23), https://arxiv.org/abs/2403.15957.
   Original paper copyright (c) 2024 Pradeep Dubey, Siddhartha Sahi, and Guanyang Wang, licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see Section 5 of https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md. -/

public import PaperLib.Probability.Percolation.PartialCoupling
public import Mathlib.Analysis.SpecialFunctions.Pow.Real

/-!
# Binary Risk-Concentration Applications (`arXiv:2403.15957` Examples 1–3)

This module formalizes the three binary risk-concentration applications from Sections 1–3, Section 6
proof subsections, and Section 7.1–7.2 remarks of Pradeep Dubey, Siddhartha Sahi, and Guanyang
Wang, *Putting all eggs in one basket: some insights from a correlation inequality*
(`arXiv:2403.15957`, `main.tex`, `SOURCE_LICENSE.txt` dated
`2024-03-23` under `CC BY 4.0`):

1. **Example 1 — Stochastic production with two inputs**: Cobb–Douglas output
   $x^\alpha y^\beta$ ($\alpha, \beta > 0$) under pooling vs. separating contracts
   `cobbDouglasExpectedOutput`, its single-supplier formula `cobbDouglasExpectedOutput_unique`,
   monotonicity `cobbDouglasExpectedOutput_monotone`, grand-coalition optimality
   `cobbDouglasExpectedOutput_le_univ`, and subadditive-cost extension
   `cobbDouglasNetPayoff_monotone`.
2. **Example 2 — Military tactics**: disabling two communication networks $(H_R, \mathcal{C}_R)$
   and $(H_B, \mathcal{C}_B)$ on $H = H_R \cup H_B$, probabilities of disabling both
   (`militaryBothProb`), neither (`militaryNeitherProb`), and exactly one
   (`militaryExactlyOneProb`), monotonicity and anti-monotonicity (`militaryBothProb_monotone`,
   `militaryNeitherProb_monotone`, `militaryExactlyOneProb_antitone`), universal robustness
   without espionage (`militaryBothProb_le_univ_robust`), and weapon-cost saving on
   $H \setminus H_\alpha$.
3. **Example 3 — Corporate merger**: simple voting games $f_A, f_B : \mathcal{P}(H) \to \{0, 1\}$,
   merger approval probability `mergerProb`, monotonicity and grand-coalition optimality
   (`mergerProb_monotone`, `mergerProb_le_univ`), and the weighted voting game realization
   `weightedVotingGame`.
4. **Nontrivial witnesses**: `Fin 2` positive strict-improvement witnesses for all three examples.

## Main declarations

- `Papers.arxiv_2403_15957.cobbDouglasOutput`,
  `Papers.arxiv_2403_15957.cobbDouglasExpectedOutput`,
  `Papers.arxiv_2403_15957.cobbDouglasExpectedOutput_eq_conv`,
  `Papers.arxiv_2403_15957.cobbDouglasExpectedOutput_unique`,
  `Papers.arxiv_2403_15957.cobbDouglasExpectedOutput_monotone`,
  `Papers.arxiv_2403_15957.cobbDouglasExpectedOutput_le_univ`,
  `Papers.arxiv_2403_15957.cobbDouglasNetPayoff_monotone`.
- `Papers.arxiv_2403_15957.militaryBothProb`,
  `Papers.arxiv_2403_15957.militaryNeitherProb`,
  `Papers.arxiv_2403_15957.militaryExactlyOneProb`,
  `Papers.arxiv_2403_15957.militaryBothProb_monotone`,
  `Papers.arxiv_2403_15957.militaryBothProb_le_univ_robust`,
  `Papers.arxiv_2403_15957.militaryNeitherProb_monotone`,
  `Papers.arxiv_2403_15957.militaryExactlyOneProb_antitone`.
- `Papers.arxiv_2403_15957.IsSimpleVotingGame`, `Papers.arxiv_2403_15957.mergerProb`,
  `Papers.arxiv_2403_15957.mergerProb_monotone`, `Papers.arxiv_2403_15957.mergerProb_le_univ`,
  `Papers.arxiv_2403_15957.weightedVotingGame`,
  `Papers.arxiv_2403_15957.isSimpleVotingGame_weightedVotingGame`.
- `Papers.arxiv_2403_15957.exists_nontrivial_cobbDouglas_strict`,
  `Papers.arxiv_2403_15957.exists_nontrivial_military_strict`,
  `Papers.arxiv_2403_15957.exists_nontrivial_weightedMerger_strict`.

## Source correspondence

Anchored to `main.tex` (`arXiv:2403.15957`):

- , , :
  `cobbDouglasOutput`, `cobbDouglasExpectedOutput`, `cobbDouglasExpectedOutput_eq_conv`,
  `cobbDouglasExpectedOutput_unique`, `cobbDouglasExpectedOutput_monotone`,
  `cobbDouglasExpectedOutput_le_univ`.
- , , ,
  , , and unlabelled Remark on espionage
  and weapon costs: `militaryBothProb`, `militaryNeitherProb`, `militaryExactlyOneProb`,
  `militaryBothProb_monotone`, `militaryBothProb_le_univ_robust`,
  `militaryNeitherProb_monotone`, `militaryExactlyOneProb_antitone`,
  `militaryWeaponCost_le_of_targeted`.
- , , and Footnote 2: `IsSimpleVotingGame`,
  `mergerProb`, `mergerProb_monotone`, `mergerProb_le_univ`, `weightedVotingGame`,
  `isSimpleVotingGame_weightedVotingGame`.
- ,  (binary $S$-strategy specialization):
  `binaryStrategyCost`, `binaryStrategyCost_antitone`, `cobbDouglasNetPayoff_monotone`.

## Formalization Notes

None for Examples 1–3 (`Production Claim`, `Military Claim`, `Military Claim 2`, `Merger Claim`).
-/

@[expose] public section

namespace Papers.arxiv_2403_15957

open ProbabilityTheory Finset MeasureTheory unitInterval

/-! ### 1. Example 1: Stochastic production with two inputs -/

section ProductionExample

variable {H : Type*}

/-- Cobb–Douglas two-input output $f(x, y) = x^\alpha y^\beta$ evaluated on delivered supplier
subsets $(S_1, S_2) \subseteq H \times H$. -/
noncomputable def cobbDouglasOutput (x y : H → ℝ) (α β : ℝ) (S₁ S₂ : Finset H) : ℝ :=
  (∑ h ∈ S₁, x h) ^ α * (∑ h ∈ S₂, y h) ^ β

/-- Definitional expansion of `cobbDouglasOutput`. -/
theorem cobbDouglasOutput_def (x y : H → ℝ) (α β : ℝ) (S₁ S₂ : Finset H) :
    cobbDouglasOutput x y α β S₁ S₂ = (∑ h ∈ S₁, x h) ^ α * (∑ h ∈ S₂, y h) ^ β :=
  rfl

/-- Expected Cobb–Douglas output $\Pi_1(S)$ under the $S$-strategy (pooling contracts on $S$ and
separating contracts on $H \setminus S$), integrated directly over `partialCouplingMeasure p S`. -/
noncomputable def cobbDouglasExpectedOutput [Finite H] (p : H → unitInterval) (x y : H → ℝ)
    (α β : ℝ) (S : Finset H) : ℝ :=
  ∫ z, cobbDouglasOutput x y α β z.1 z.2 ∂partialCouplingMeasure p S

/-- Definitional expansion of `cobbDouglasExpectedOutput`. -/
theorem cobbDouglasExpectedOutput_def [Finite H] (p : H → unitInterval) (x y : H → ℝ)
    (α β : ℝ) (S : Finset H) :
    cobbDouglasExpectedOutput p x y α β S =
      ∫ z, cobbDouglasOutput x y α β z.1 z.2 ∂partialCouplingMeasure p S :=
  rfl

/-- Identification $\Pi_1 = F_1 \star_p F_2$ with $F_1(S_1) = (\sum_{h \in S_1} x_h)^\alpha$ and
$F_2(S_2) = (\sum_{h \in S_2} y_h)^\beta$. -/
theorem cobbDouglasExpectedOutput_eq_conv [Finite H] (p : H → unitInterval) (x y : H → ℝ)
    (α β : ℝ) (S : Finset H) :
    cobbDouglasExpectedOutput p x y α β S =
      partialCouplingConv p (fun S₁ ↦ (∑ h ∈ S₁, x h) ^ α) (fun S₂ ↦ (∑ h ∈ S₂, y h) ^ β) S :=
  rfl

private lemma rpow_sum_monotone (x : H → ℝ) {α : ℝ} (hα : 0 < α) (hx : ∀ h, 0 ≤ x h) :
    Monotone (fun S : Finset H ↦ (∑ h ∈ S, x h) ^ α) := by
  intro S T hST
  exact Real.rpow_le_rpow (sum_nonneg fun h _ ↦ hx h)
    (sum_le_sum_of_subset_of_nonneg hST fun h _ _ ↦ hx h) hα.le

/-- Single-supplier calculation (`|H| = 1`): pooling yields $p x_1^\alpha y_1^\beta$ whereas
separating yields $p^2 x_1^\alpha y_1^\beta \le p x_1^\alpha y_1^\beta$. -/
theorem cobbDouglasExpectedOutput_unique [Fintype H] [Unique H] (p : H → unitInterval)
    (x y : H → ℝ) {α β : ℝ} (hα : 0 < α) (hβ : 0 < β) :
    cobbDouglasExpectedOutput p x y α β univ =
      (p default : ℝ) * (x default ^ α * y default ^ β) ∧
    cobbDouglasExpectedOutput p x y α β ∅ =
      (p default : ℝ) ^ 2 * (x default ^ α * y default ^ β) := by
  classical
  have huniv_eq : (univ : Finset (Finset H)) = {∅, univ} := by
    ext S
    simp only [mem_univ, mem_insert, mem_singleton, true_iff]
    by_cases h : default ∈ S
    · right; ext a; rw [Unique.eq_default a]; simp [h]
    · left; ext a; rw [Unique.eq_default a]; simp [h]
  have hne : (∅ : Finset H) ≠ univ := by
    intro h
    have hmem : default ∈ (∅ : Finset H) := h ▸ mem_univ default
    exact notMem_empty default hmem
  have huniv_sing : (univ : Finset H) = {default} := by
    ext a; simp [Unique.eq_default a]
  have hwt_empty : bernoulliSubsetWeight p (univ : Finset H) ∅ = 1 - (p default : ℝ) := by
    rw [bernoulliSubsetWeight_def, inter_empty, prod_empty, sdiff_empty, one_mul,
      huniv_sing, prod_singleton]
  have hwt_univ : bernoulliSubsetWeight p (univ : Finset H) univ = (p default : ℝ) := by
    rw [bernoulliSubsetWeight_def, inter_self, sdiff_self, huniv_sing]
    simp
  have hpair_sum : ∀ φ : Finset H → ℝ, ∑ S : Finset H, φ S = φ ∅ + φ univ := by
    intro φ
    rw [huniv_eq, sum_pair hne]
  have h0_alpha : (0 : ℝ) ^ α = 0 := Real.zero_rpow hα.ne'
  have h0_beta : (0 : ℝ) ^ β = 0 := Real.zero_rpow hβ.ne'
  rw [cobbDouglasExpectedOutput_eq_conv, cobbDouglasExpectedOutput_eq_conv,
    partialCouplingConv_univ, partialCouplingConv_empty, finsetBernoulliExpect_eq_sum,
    finsetBernoulliExpect_eq_sum, finsetBernoulliExpect_eq_sum, hpair_sum, hpair_sum, hpair_sum,
    hwt_empty, hwt_univ]
  simp only [sum_empty, huniv_sing, sum_singleton, h0_alpha, h0_beta, mul_zero, zero_add]
  exact ⟨trivial, by ring⟩

/-- **Proposition (`Production Claim`)**: when supplier endowments $x_h, y_h \ge 0$ and exponents
$\alpha, \beta > 0$, the expected Cobb–Douglas output $\Pi_1(S)$ is monotone nondecreasing in the
pooling set $S \subseteq H$. -/
theorem cobbDouglasExpectedOutput_monotone [Finite H] (p : H → unitInterval) {x y : H → ℝ}
    (hx : ∀ h, 0 ≤ x h) (hy : ∀ h, 0 ≤ y h) {α β : ℝ} (hα : 0 < α) (hβ : 0 < β) :
    Monotone (cobbDouglasExpectedOutput p x y α β) := by
  have heq : cobbDouglasExpectedOutput p x y α β =
      partialCouplingConv p (fun S₁ ↦ (∑ h ∈ S₁, x h) ^ α) (fun S₂ ↦ (∑ h ∈ S₂, y h) ^ β) :=
    funext (cobbDouglasExpectedOutput_eq_conv p x y α β)
  rw [heq]
  exact partialCouplingConv_monotone p (rpow_sum_monotone x hα hx) (rpow_sum_monotone y hβ hy)

/-- **Optimality of pooling (`Production Claim`)**: the grand-coalition pooling strategy
$S = \mathrm{univ}$ maximizes expected Cobb–Douglas output $\Pi_1(S)$ uniformly over all
$(p, x, y, \alpha, \beta)$. -/
theorem cobbDouglasExpectedOutput_le_univ [Fintype H] (p : H → unitInterval) {x y : H → ℝ}
    (hx : ∀ h, 0 ≤ x h) (hy : ∀ h, 0 ≤ y h) {α β : ℝ} (hα : 0 < α) (hβ : 0 < β)
    (S : Finset H) :
    cobbDouglasExpectedOutput p x y α β S ≤ cobbDouglasExpectedOutput p x y α β univ :=
  cobbDouglasExpectedOutput_monotone p hx hy hα hβ (subset_univ S)

end ProductionExample

/-! ### 2. Example 2: Military tactics -/

section MilitaryExample

variable {H : Type*}

/-- Probability $\Pi_2(S)$ under the $S$-strategy that Country II disables *both* networks
$(H_R, \mathcal{C}_R)$ and $(H_B, \mathcal{C}_B)$, evaluated on `partialCouplingMeasure p S`. -/
noncomputable def militaryBothProb [Finite H] [DecidableEq H] (p : H → unitInterval)
    (H_R H_B : Finset H) (C_R C_B : Set (Finset H)) (S : Finset H) : ℝ := by
  classical
  exact (partialCouplingMeasure p S).real
    {z : Finset H × Finset H | z.1 ∩ H_R ∈ C_R ∧ z.2 ∩ H_B ∈ C_B}

/-- Probability $F(S)$ under the $S$-strategy that Country II disables *neither* network. -/
noncomputable def militaryNeitherProb [Finite H] [DecidableEq H] (p : H → unitInterval)
    (H_R H_B : Finset H) (C_R C_B : Set (Finset H)) (S : Finset H) : ℝ := by
  classical
  exact (partialCouplingMeasure p S).real
    {z : Finset H × Finset H | z.1 ∩ H_R ∉ C_R ∧ z.2 ∩ H_B ∉ C_B}

/-- Probability $G(S)$ under the $S$-strategy that Country II disables *exactly one* network. -/
noncomputable def militaryExactlyOneProb [Finite H] [DecidableEq H] (p : H → unitInterval)
    (H_R H_B : Finset H) (C_R C_B : Set (Finset H)) (S : Finset H) : ℝ := by
  classical
  exact (partialCouplingMeasure p S).real
    {z : Finset H × Finset H | Xor (z.1 ∩ H_R ∈ C_R) (z.2 ∩ H_B ∈ C_B)}

private lemma measureReal_set_eq_integral_ind {α : Type*} [Finite α] [MeasurableSpace α]
    [MeasurableSingletonClass α] (μ : Measure α) (E : Set α) [DecidablePred (· ∈ E)] :
    μ.real E = ∫ z, (if z ∈ E then (1 : ℝ) else 0) ∂μ := by
  have heq : (fun z : α ↦ if z ∈ E then (1 : ℝ) else 0) = E.indicator (fun _ ↦ (1 : ℝ)) := by
    ext z; simp [Set.indicator]
  have hE : MeasurableSet E := (Set.toFinite E).measurableSet
  rw [heq, integral_indicator hE]
  simp [Measure.real]

private lemma critical_indicator_monotone {H_α : Finset H} {C_α : Set (Finset H)}
    (hmono : ∀ ⦃S T : Finset H⦄, S ∈ C_α → S ⊆ T → T ⊆ H_α → T ∈ C_α)
    [DecidablePred (· ∈ C_α)] [DecidableEq H] :
    Monotone (fun S : Finset H ↦ if S ∩ H_α ∈ C_α then (1 : ℝ) else 0) := by
  intro S T hST
  by_cases hS : S ∩ H_α ∈ C_α
  · have hT : T ∩ H_α ∈ C_α :=
      hmono hS (inter_subset_inter_right hST) inter_subset_right
    simp [hS, hT]
  · by_cases hT : T ∩ H_α ∈ C_α <;> simp [hS, hT]

/-- Convolution formula $\Pi_2 = f \star_p g$ where $f, g$ are the characteristic indicators of
disabling network $R$ and network $B$. -/
theorem militaryBothProb_eq_conv [Finite H] [DecidableEq H] (p : H → unitInterval)
    (H_R H_B : Finset H) (C_R C_B : Set (Finset H))
    [DecidablePred (· ∈ C_R)] [DecidablePred (· ∈ C_B)] (S : Finset H) :
    militaryBothProb p H_R H_B C_R C_B S =
      partialCouplingConv p (fun T ↦ if T ∩ H_R ∈ C_R then 1 else 0)
        (fun T ↦ if T ∩ H_B ∈ C_B then 1 else 0) S := by
  rw [militaryBothProb, measureReal_set_eq_integral_ind, partialCouplingConv_def]
  refine integral_congr_ae (ae_of_all _ fun z ↦ ?_)
  simp only [Set.mem_ofPred_eq]
  by_cases hR : z.1 ∩ H_R ∈ C_R <;> by_cases hB : z.2 ∩ H_B ∈ C_B <;> simp_all

/-- Convolution formula $F = (1 - f) \star_p (1 - g) = (f - 1) \star_p (g - 1)$ for disabling
neither network. -/
theorem militaryNeitherProb_eq_conv [Finite H] [DecidableEq H] (p : H → unitInterval)
    (H_R H_B : Finset H) (C_R C_B : Set (Finset H))
    [DecidablePred (· ∈ C_R)] [DecidablePred (· ∈ C_B)] (S : Finset H) :
    militaryNeitherProb p H_R H_B C_R C_B S =
      partialCouplingConv p (fun T ↦ (if T ∩ H_R ∈ C_R then 1 else 0) - 1)
        (fun T ↦ (if T ∩ H_B ∈ C_B then 1 else 0) - 1) S := by
  rw [militaryNeitherProb, measureReal_set_eq_integral_ind, ← partialCouplingConv_one_sub,
    partialCouplingConv_def]
  refine integral_congr_ae (ae_of_all _ fun z ↦ ?_)
  simp only [Set.mem_ofPred_eq]
  by_cases hR : z.1 ∩ H_R ∈ C_R <;> by_cases hB : z.2 ∩ H_B ∈ C_B <;> simp_all

/-- Probability partition identity $F(S) + G(S) + \Pi_2(S) = 1$. -/
theorem military_prob_partition [Finite H] [DecidableEq H] (p : H → unitInterval)
    (H_R H_B : Finset H) (C_R C_B : Set (Finset H)) (S : Finset H) :
    militaryNeitherProb p H_R H_B C_R C_B S + militaryExactlyOneProb p H_R H_B C_R C_B S +
      militaryBothProb p H_R H_B C_R C_B S = 1 := by
  classical
  rw [militaryNeitherProb, militaryExactlyOneProb, militaryBothProb,
    measureReal_set_eq_integral_ind, measureReal_set_eq_integral_ind,
    measureReal_set_eq_integral_ind]
  have hi : ∀ (f : Finset H × Finset H → ℝ),
      Integrable f (partialCouplingMeasure p S) := fun _ ↦ Integrable.of_finite
  rw [← integral_add (hi _) (hi _), ← integral_add (hi _) (hi _)]
  have hconst : (fun z : Finset H × Finset H ↦
      (if z ∈ {z | z.1 ∩ H_R ∉ C_R ∧ z.2 ∩ H_B ∉ C_B} then (1 : ℝ) else 0) +
        (if z ∈ {z | Xor (z.1 ∩ H_R ∈ C_R) (z.2 ∩ H_B ∈ C_B)} then (1 : ℝ) else 0) +
        (if z ∈ {z | z.1 ∩ H_R ∈ C_R ∧ z.2 ∩ H_B ∈ C_B} then (1 : ℝ) else 0)) =
      fun _ ↦ (1 : ℝ) := by
    ext z
    simp only [Set.mem_ofPred_eq, Xor]
    by_cases hR : z.1 ∩ H_R ∈ C_R <;> by_cases hB : z.2 ∩ H_B ∈ C_B <;> simp [hR, hB]
  rw [hconst]
  simp

/-- **Proposition (`Military Claim`)**: when the critical collections $\mathcal{C}_R, \mathcal{C}_B$
are increasing within $H_R, H_B$, the probability $\Pi_2(S)$ of disabling both networks is
monotone nondecreasing in $S$. -/
theorem militaryBothProb_monotone [Finite H] [DecidableEq H] (p : H → unitInterval)
    (H_R H_B : Finset H) (C_R C_B : Set (Finset H))
    (hCR : ∀ ⦃S T : Finset H⦄, S ∈ C_R → S ⊆ T → T ⊆ H_R → T ∈ C_R)
    (hCB : ∀ ⦃S T : Finset H⦄, S ∈ C_B → S ⊆ T → T ⊆ H_B → T ∈ C_B) :
    Monotone (militaryBothProb p H_R H_B C_R C_B) := by
  classical
  have heq : militaryBothProb p H_R H_B C_R C_B =
      partialCouplingConv p (fun T ↦ if T ∩ H_R ∈ C_R then 1 else 0)
        (fun T ↦ if T ∩ H_B ∈ C_B then 1 else 0) :=
    funext (militaryBothProb_eq_conv p H_R H_B C_R C_B)
  rw [heq]
  exact partialCouplingConv_monotone p (critical_indicator_monotone hCR)
    (critical_indicator_monotone hCB)

/-- **Remark (No benefit from espionage without weapon costs)**: the joint-firing strategy
$S = \mathrm{univ}$ simultaneously maximizes $\Pi_2(S)$ for *every* pair of increasing network
specifications $(H_R, \mathcal{C}_R)$ and $(H_B, \mathcal{C}_B)$. -/
theorem militaryBothProb_le_univ_robust [Fintype H] [DecidableEq H] (p : H → unitInterval)
    (H_R H_B : Finset H) (C_R C_B : Set (Finset H))
    (hCR : ∀ ⦃S T : Finset H⦄, S ∈ C_R → S ⊆ T → T ⊆ H_R → T ∈ C_R)
    (hCB : ∀ ⦃S T : Finset H⦄, S ∈ C_B → S ⊆ T → T ⊆ H_B → T ∈ C_B) (S : Finset H) :
    militaryBothProb p H_R H_B C_R C_B S ≤ militaryBothProb p H_R H_B C_R C_B univ :=
  militaryBothProb_monotone p H_R H_B C_R C_B hCR hCB (subset_univ S)

/-- **Remark (Weapon-cost saving from knowing $H_R, H_B$)**: firing red weapons only on
$T_R \subseteq H_R$ and blue weapons only on $T_B \subseteq H_B$ lowers nonnegative weapon cost
compared with firing blindly on all of $H$. -/
theorem militaryWeaponCost_le_of_targeted [Fintype H] (H_R H_B : Finset H)
    {c_R c_B : H → ℝ} (hcR : ∀ h, 0 ≤ c_R h) (hcB : ∀ h, 0 ≤ c_B h) :
    (∑ h ∈ H_R, c_R h + ∑ h ∈ H_B, c_B h) ≤ (∑ h : H, c_R h + ∑ h : H, c_B h) :=
  add_le_add (sum_le_univ_sum_of_nonneg hcR) (sum_le_univ_sum_of_nonneg hcB)

/-- **Proposition (`Military Claim 2`, first part)**: the probability $F(S)$ of disabling neither
network is monotone nondecreasing in $S$. -/
theorem militaryNeitherProb_monotone [Finite H] [DecidableEq H] (p : H → unitInterval)
    (H_R H_B : Finset H) (C_R C_B : Set (Finset H))
    (hCR : ∀ ⦃S T : Finset H⦄, S ∈ C_R → S ⊆ T → T ⊆ H_R → T ∈ C_R)
    (hCB : ∀ ⦃S T : Finset H⦄, S ∈ C_B → S ⊆ T → T ⊆ H_B → T ∈ C_B) :
    Monotone (militaryNeitherProb p H_R H_B C_R C_B) := by
  classical
  have heq : militaryNeitherProb p H_R H_B C_R C_B =
      partialCouplingConv p (fun T ↦ (if T ∩ H_R ∈ C_R then 1 else 0) - 1)
        (fun T ↦ (if T ∩ H_B ∈ C_B then 1 else 0) - 1) :=
    funext (militaryNeitherProb_eq_conv p H_R H_B C_R C_B)
  rw [heq]
  exact partialCouplingConv_monotone p
    (fun S T hST ↦ sub_le_sub_right (critical_indicator_monotone hCR hST) 1)
    (fun S T hST ↦ sub_le_sub_right (critical_indicator_monotone hCB hST) 1)

/-- **Proposition (`Military Claim 2`, second part)**: the probability $G(S)$ of disabling exactly
one network is antitone (monotone nonincreasing) in $S$. -/
theorem militaryExactlyOneProb_antitone [Finite H] [DecidableEq H] (p : H → unitInterval)
    (H_R H_B : Finset H) (C_R C_B : Set (Finset H))
    (hCR : ∀ ⦃S T : Finset H⦄, S ∈ C_R → S ⊆ T → T ⊆ H_R → T ∈ C_R)
    (hCB : ∀ ⦃S T : Finset H⦄, S ∈ C_B → S ⊆ T → T ⊆ H_B → T ∈ C_B) :
    Antitone (militaryExactlyOneProb p H_R H_B C_R C_B) := by
  intro S T hST
  have hsumS := military_prob_partition p H_R H_B C_R C_B S
  have hsumT := military_prob_partition p H_R H_B C_R C_B T
  have hF := militaryNeitherProb_monotone p H_R H_B C_R C_B hCR hCB hST
  have hP := militaryBothProb_monotone p H_R H_B C_R C_B hCR hCB hST
  linarith

end MilitaryExample

/-! ### 3. Example 3: Corporate merger -/

section MergerExample

variable {H : Type*}

/-- Simple voting game $f : \mathcal{P}(H) \to \{0, 1\}$: $\{0, 1\}$-valued, monotone increasing in
coalition size, with the empty coalition losing ($f(\emptyset) = 0$) and the grand coalition winning
($f(H) = 1$). -/
structure IsSimpleVotingGame [Fintype H] (f : Finset H → ℝ) : Prop where
  zero_or_one : ∀ S, f S = 0 ∨ f S = 1
  monotone : Monotone f
  empty_eq_zero : f ∅ = 0
  univ_eq_one : f univ = 1

/-- Probability $\Pi_3(S)$ that a corporate merger is approved by winning coalitions in both
companies under the $S$-strategy (joint ballots on $S$, separate ballots on $H \setminus S$). -/
noncomputable def mergerProb [Finite H] (p : H → unitInterval) (f_A f_B : Finset H → ℝ)
    (S : Finset H) : ℝ :=
  (partialCouplingMeasure p S).real {z : Finset H × Finset H | f_A z.1 = 1 ∧ f_B z.2 = 1}

/-- Identification $\Pi_3 = f_A \star_p f_B$ for simple voting games $f_A, f_B$. -/
theorem mergerProb_eq_conv [Fintype H] (p : H → unitInterval) {f_A f_B : Finset H → ℝ}
    (hA : IsSimpleVotingGame f_A) (hB : IsSimpleVotingGame f_B) (S : Finset H) :
    mergerProb p f_A f_B S = partialCouplingConv p f_A f_B S := by
  classical
  rw [mergerProb, measureReal_set_eq_integral_ind, partialCouplingConv_def]
  refine integral_congr_ae (ae_of_all _ fun z ↦ ?_)
  simp only [Set.mem_ofPred_eq]
  (rcases hA.zero_or_one z.1 with hA0 | hA1) <;>
    (rcases hB.zero_or_one z.2 with hB0 | hB1) <;> simp_all

/-- **Proposition (`Merger Claim`)**: for any simple voting games $f_A, f_B$, the merger approval
probability $\Pi_3(S)$ is monotone nondecreasing in the joint-ballot set $S$. -/
theorem mergerProb_monotone [Fintype H] (p : H → unitInterval) {f_A f_B : Finset H → ℝ}
    (hA : IsSimpleVotingGame f_A) (hB : IsSimpleVotingGame f_B) :
    Monotone (mergerProb p f_A f_B) := by
  have heq : mergerProb p f_A f_B = partialCouplingConv p f_A f_B :=
    funext (mergerProb_eq_conv p hA hB)
  rw [heq]
  exact partialCouplingConv_monotone p hA.monotone hB.monotone

/-- **Optimality of joint ballots (`Merger Claim`)**: sending joint ballots to all shareholders
($S = \mathrm{univ}$) maximizes merger probability. -/
theorem mergerProb_le_univ [Fintype H] (p : H → unitInterval) {f_A f_B : Finset H → ℝ}
    (hA : IsSimpleVotingGame f_A) (hB : IsSimpleVotingGame f_B) (S : Finset H) :
    mergerProb p f_A f_B S ≤ mergerProb p f_A f_B univ :=
  mergerProb_monotone p hA hB (subset_univ S)

/-- Weighted voting game $f(S) = 1 \iff \sum_{h \in S} r_h \ge q$ determined by nonnegative share
weights $r_h \ge 0$ and quota $q$. -/
noncomputable def weightedVotingGame (r : H → ℝ) (q : ℝ) (S : Finset H) : ℝ := by
  classical
  exact if q ≤ ∑ h ∈ S, r h then 1 else 0

/-- Every weighted voting game with $r_h \ge 0$ and $0 < q \le \sum_{h \in H} r_h$ is a simple
voting game. -/
theorem isSimpleVotingGame_weightedVotingGame [Fintype H] {r : H → ℝ} (hr : ∀ h, 0 ≤ r h)
    {q : ℝ} (hq0 : 0 < q) (hquniv : q ≤ ∑ h : H, r h) :
    IsSimpleVotingGame (weightedVotingGame r q) where
  zero_or_one S := by
    classical
    by_cases h : q ≤ ∑ x ∈ S, r x <;> simp [weightedVotingGame, h]
  monotone S T hST := by
    classical
    have hle : ∑ x ∈ S, r x ≤ ∑ x ∈ T, r x :=
      sum_le_sum_of_subset_of_nonneg hST fun x _ _ ↦ hr x
    by_cases hS : q ≤ ∑ x ∈ S, r x
    · have hT : q ≤ ∑ x ∈ T, r x := hS.trans hle
      simp [weightedVotingGame, hS, hT]
    · by_cases hT : q ≤ ∑ x ∈ T, r x <;> simp [weightedVotingGame, hS, hT]
  empty_eq_zero := by
    classical
    have hnot : ¬ (q ≤ (0 : ℝ)) := not_le.mpr hq0
    simp [weightedVotingGame, hnot]
  univ_eq_one := by
    classical
    simp [weightedVotingGame, hquniv]

end MergerExample

/-! ### 4. Costs and robust optimality for binary strategies -/

section BinaryCosts

variable {H : Type*}

/-- Total expected action cost under the $S$-strategy when joint action at $h$ has cost
$c_{\mathrm{joint}}(h)$ and separate actions have costs $c_1(h), c_2(h)$. -/
def binaryStrategyCost [Fintype H] [DecidableEq H]
    (cJoint cSep₁ cSep₂ : H → ℝ) (S : Finset H) : ℝ :=
  ∑ h ∈ S, cJoint h + ∑ h ∈ Sᶜ, (cSep₁ h + cSep₂ h)

/-- **Remark (`costs`)**: under economies of scale $c_{\mathrm{joint}}(h) \le c_1(h) + c_2(h)$,
the action cost `binaryStrategyCost` is antitone (nonincreasing) in $S$. -/
theorem binaryStrategyCost_antitone [Fintype H] [DecidableEq H]
    {cJoint cSep₁ cSep₂ : H → ℝ} (hecon : ∀ h, cJoint h ≤ cSep₁ h + cSep₂ h) :
    Antitone (binaryStrategyCost cJoint cSep₁ cSep₂) := by
  intro S T hST
  rw [binaryStrategyCost, binaryStrategyCost]
  have hS : ∑ h ∈ T, cJoint h = ∑ h ∈ S, cJoint h + ∑ h ∈ T \ S, cJoint h := by
    rw [← sum_sdiff hST, add_comm]
  have hSc : ∑ h ∈ Sᶜ, (cSep₁ h + cSep₂ h) =
      ∑ h ∈ T \ S, (cSep₁ h + cSep₂ h) + ∑ h ∈ Tᶜ, (cSep₁ h + cSep₂ h) := by
    have hunion : Sᶜ = (T \ S) ∪ Tᶜ := by
      ext h
      simp only [mem_compl, mem_union, mem_sdiff]
      exact ⟨fun hnS ↦ by by_cases hT : h ∈ T <;> [exact Or.inl ⟨hT, hnS⟩; exact Or.inr hT],
        fun hor ↦ hor.elim (fun ⟨_, hnS⟩ ↦ hnS) (fun hnT hS ↦ hnT (hST hS))⟩
    have hdisj : Disjoint (T \ S) Tᶜ := by
      rw [disjoint_left]
      intro h hTS hTc
      exact (mem_compl.mp hTc) (mem_sdiff.mp hTS).1
    rw [hunion, sum_union hdisj]
  rw [hS, hSc]
  have hdiff : ∑ h ∈ T \ S, cJoint h ≤ ∑ h ∈ T \ S, (cSep₁ h + cSep₂ h) :=
    sum_le_sum fun h _ ↦ hecon h
  linarith

/-- Under economies of scale $c_{\mathrm{joint}}(h) \le c_1(h) + c_2(h)$, net Cobb–Douglas profit
$\Pi_1(S) - \mathrm{cost}(S)$ is monotone nondecreasing in $S$. -/
theorem cobbDouglasNetPayoff_monotone [Fintype H] [DecidableEq H] (p : H → unitInterval)
    {x y cJoint cSep₁ cSep₂ : H → ℝ} (hx : ∀ h, 0 ≤ x h) (hy : ∀ h, 0 ≤ y h)
    {α β : ℝ} (hα : 0 < α) (hβ : 0 < β) (hecon : ∀ h, cJoint h ≤ cSep₁ h + cSep₂ h) :
    Monotone (fun S ↦ cobbDouglasExpectedOutput p x y α β S -
      binaryStrategyCost cJoint cSep₁ cSep₂ S) :=
  fun _ _ hST ↦ sub_le_sub (cobbDouglasExpectedOutput_monotone p hx hy hα hβ hST)
    (binaryStrategyCost_antitone hecon hST)

end BinaryCosts

/-! ### 5. Nontrivial intended-domain witnesses on `Fin 2` -/

section Witnesses

private lemma fin2_bernoulliSubsetWeight_half (S : Finset (Fin 2)) :
    bernoulliSubsetWeight (fun _ : Fin 2 ↦ ⟨1 / 2, by norm_num, by norm_num⟩) univ S = 1 / 4 := by
  rw [bernoulliSubsetWeight_eq_prod, Fin.prod_univ_two]
  by_cases h0 : (0 : Fin 2) ∈ S <;> by_cases h1 : (1 : Fin 2) ∈ S <;> simp [h0, h1] <;> norm_num

private lemma fin2_expect_half (f : Finset (Fin 2) → ℝ) :
    finsetBernoulliExpect (fun _ : Fin 2 ↦ ⟨1 / 2, by norm_num, by norm_num⟩) f =
      (f ∅ + f {0} + f {1} + f {0, 1}) / 4 := by
  have huniv : (Finset.univ : Finset (Finset (Fin 2))) = {∅, {0}, {1}, {0, 1}} := by decide
  rw [finsetBernoulliExpect_eq_sum, huniv]
  simp only [fin2_bernoulliSubsetWeight_half]
  rw [sum_insert (by decide), sum_insert (by decide), sum_pair (by decide)]
  ring

/-- Nontrivial Cobb–Douglas witness on `Fin 2` with `p = 1/2`, unit supplies `x = y = 1`, and
`α = β = 1`: pooling strictly improves expected output (`3/4 > 1/2`). -/
theorem exists_nontrivial_cobbDouglas_strict :
    ∃ (p : Fin 2 → unitInterval) (x y : Fin 2 → ℝ) (α β : ℝ),
      0 < α ∧ 0 < β ∧ (∀ h, 0 ≤ x h) ∧ (∀ h, 0 ≤ y h) ∧
        cobbDouglasExpectedOutput p x y α β ∅ <
          cobbDouglasExpectedOutput p x y α β univ := by
  let half : unitInterval := ⟨1 / 2, by norm_num, by norm_num⟩
  let p : Fin 2 → unitInterval := fun _ ↦ half
  let x : Fin 2 → ℝ := fun _ ↦ 1
  let y : Fin 2 → ℝ := fun _ ↦ 1
  refine ⟨p, x, y, 1, 1, zero_lt_one, zero_lt_one, fun _ ↦ zero_le_one, fun _ ↦ zero_le_one, ?_⟩
  rw [cobbDouglasExpectedOutput_eq_conv, cobbDouglasExpectedOutput_eq_conv,
    partialCouplingConv_empty, partialCouplingConv_univ]
  simp only [p, half, fin2_expect_half, x, y]
  norm_num

/-- Nontrivial military tactics witness on `Fin 2` with `H_R = H_B = univ`, critical sets
`C_R = {univ}` (must destroy both sites), `C_B = {S | 0 ∈ S}` (site `0` suffices): joint firing
strictly improves success probability (`1/4 > 1/8`). -/
theorem exists_nontrivial_military_strict :
    ∃ (p : Fin 2 → unitInterval) (H_R H_B : Finset (Fin 2))
      (C_R C_B : Set (Finset (Fin 2))),
      (∀ ⦃S T : Finset (Fin 2)⦄, S ∈ C_R → S ⊆ T → T ⊆ H_R → T ∈ C_R) ∧
      (∀ ⦃S T : Finset (Fin 2)⦄, S ∈ C_B → S ⊆ T → T ⊆ H_B → T ∈ C_B) ∧
        militaryBothProb p H_R H_B C_R C_B ∅ <
          militaryBothProb p H_R H_B C_R C_B univ := by
  let half : unitInterval := ⟨1 / 2, by norm_num, by norm_num⟩
  let p : Fin 2 → unitInterval := fun _ ↦ half
  let C_R : Set (Finset (Fin 2)) := {univ}
  let C_B : Set (Finset (Fin 2)) := {S | (0 : Fin 2) ∈ S}
  refine ⟨p, univ, univ, C_R, C_B, ?_, ?_, ?_⟩
  · intro S T hS hST _
    rw [Set.mem_singleton_iff] at hS ⊢
    exact subset_univ T |>.antisymm (hS ▸ hST)
  · intro S T hS hST _
    exact hST hS
  · rw [militaryBothProb_eq_conv, militaryBothProb_eq_conv,
      partialCouplingConv_empty, partialCouplingConv_univ]
    simp only [p, half, fin2_expect_half, inter_univ, C_R, C_B, Set.mem_singleton_iff,
      Set.mem_ofPred_eq]
    have h0 : ¬ (∅ : Finset (Fin 2)) = univ := by decide
    have h1 : ¬ ({0} : Finset (Fin 2)) = univ := by decide
    have h2 : ¬ ({1} : Finset (Fin 2)) = univ := by decide
    have h3 : ({0, 1} : Finset (Fin 2)) = univ := by decide
    have hm0 : (0 : Fin 2) ∉ (∅ : Finset (Fin 2)) := by decide
    have hm1 : (0 : Fin 2) ∈ ({0} : Finset (Fin 2)) := by decide
    have hm2 : (0 : Fin 2) ∉ ({1} : Finset (Fin 2)) := by decide
    simp only [h0, h1, h2, h3, hm0, hm1, hm2, ↓reduceIte]
    norm_num

/-- Nontrivial corporate merger witness on `Fin 2` realized via weighted voting games (`r_A = 1`,
`q_A = 2`, `r_B = (2, 1)`, `q_B = 2`): joint ballots strictly improve merger probability
(`1/4 > 1/8`). -/
theorem exists_nontrivial_weightedMerger_strict :
    ∃ (p : Fin 2 → unitInterval) (r_A r_B : Fin 2 → ℝ) (q_A q_B : ℝ),
      0 < q_A ∧ q_A ≤ ∑ h : Fin 2, r_A h ∧ (∀ h, 0 ≤ r_A h) ∧
      0 < q_B ∧ q_B ≤ ∑ h : Fin 2, r_B h ∧ (∀ h, 0 ≤ r_B h) ∧
        mergerProb p (weightedVotingGame r_A q_A) (weightedVotingGame r_B q_B) ∅ <
          mergerProb p (weightedVotingGame r_A q_A) (weightedVotingGame r_B q_B) univ := by
  let half : unitInterval := ⟨1 / 2, by norm_num, by norm_num⟩
  let p : Fin 2 → unitInterval := fun _ ↦ half
  let r_A : Fin 2 → ℝ := fun _ ↦ 1
  let r_B : Fin 2 → ℝ := fun i ↦ if i = 0 then 2 else 1
  have hrA : ∀ h, 0 ≤ r_A h := fun _ ↦ zero_le_one
  have hrB : ∀ h, 0 ≤ r_B h := fun i ↦ by fin_cases i <;> norm_num [r_B]
  have hsumA : (2 : ℝ) ≤ ∑ h : Fin 2, r_A h := by simp [r_A]
  have hsumB : (2 : ℝ) ≤ ∑ h : Fin 2, r_B h := by simp [Fin.sum_univ_two, r_B]
  have hgameA := isSimpleVotingGame_weightedVotingGame hrA (by norm_num : (0 : ℝ) < 2) hsumA
  have hgameB := isSimpleVotingGame_weightedVotingGame hrB (by norm_num : (0 : ℝ) < 2) hsumB
  refine ⟨p, r_A, r_B, 2, 2, by norm_num, hsumA, hrA, by norm_num, hsumB, hrB, ?_⟩
  rw [mergerProb_eq_conv p hgameA hgameB, mergerProb_eq_conv p hgameA hgameB,
    partialCouplingConv_empty, partialCouplingConv_univ]
  simp only [p, half, fin2_expect_half, weightedVotingGame, r_A, r_B]
  norm_num

end Witnesses

end Papers.arxiv_2403_15957
