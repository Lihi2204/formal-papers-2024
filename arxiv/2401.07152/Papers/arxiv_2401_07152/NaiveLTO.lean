module

/- Source paper attribution (adapted work):
Adapted (AI-generated Lean 4 formalization) from: Lihua Lei, Timothy Sudijono,
"Inference for Synthetic Controls via Refined Placebo Tests",
arXiv:2401.07152 (v1), https://arxiv.org/abs/2401.07152.
Original paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
(https://creativecommons.org/licenses/by/4.0/), provided without warranties
(see https://creativecommons.org/licenses/by/4.0/legalcode).
Modifications: mathematical statements and proofs translated and formalized in
Lean 4; no endorsement by the original authors is implied.
See README.md. -/

public import Papers.arxiv_2401_07152.PlaceboSetup
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Fintype.Card
import Mathlib.Tactic

/-!
# Naive and Improved Leave-Two-Out Placebo Inference for Synthetic Controls

This module formalizes the finite-sample Type-I error guarantees for the naive Leave-Two-Out
(LTO) placebo $p$-value, the combinatorial 3-way tournament packing inequality, the boundary
analysis at $\alpha = 1 / (N - 1)$, the power-boosted and decision-monotonic LTO procedures,
and the test-inversion confidence regions for non-sharp null hypotheses from Lihua Lei and
Timothy Sudijono, *Inference for Synthetic Controls via Refined Placebo Tests*
(`arXiv:2401.07152v1`).

## Main declarations

* `SyntheticControl.ltoStrangeUnits`: the set $\mathcal{S}$ of strange units whose naive LTO
  $p$-value is at most $\alpha$.
* `SyntheticControl.lto_strange_wins_ge`: lower bound $(1 - \alpha)(N - 1)(N - 2)$ on the number
  of 3-way tournament matches won by a strange unit.
* `SyntheticControl.lto_key_inequality`: the key combinatorial tournament inequality
  $(1 - \alpha)(N - 1)(N - 2) \le (s - 1)(s - 2) / 3 + (N - s)(N - 2)$ for
  $s = |\mathcal{S}| \ge 1$.
* `SyntheticControl.lto_beta_quadratic_nonneg`: the quadratic inequality satisfied by the strange
  unit fraction $\beta = s / N$.
* `SyntheticControl.one_div_le_ltoErrorBoundFn`, `SyntheticControl.ltoErrorBoundFn_lt_one`,
  `SyntheticControl.ltoErrorBoundFn_strictMonoOn`: analytic bounds and strict monotonicity of the
  Type-I error bound function $f(N, \alpha)$ on $[0, 2/3]$.
* `SyntheticControl.card_ltoStrangeUnits_le_floor`,
  `SyntheticControl.uniformRejectProb_naiveLTOPValue_le`: finite-sample Type-I error bound
  $\mathbb{P}_{H_0}(p_{\mathrm{naive\text{-}LTO}} \le \alpha) \le
  \lfloor N f(N, \alpha) \rfloor / N$ for $\alpha \in [0, 2/3)$.
* `SyntheticControl.uniformRejectProb_naiveLTOPValue_le_one_div_of_lt`: small-sample guarantee
  $\mathbb{P}_{H_0}(p_{\mathrm{naive\text{-}LTO}} \le \alpha) \le 1 / N$ for
  $\alpha < 1 / (N - 1)$.
* `SyntheticControl.counterexampleY4`, `SyntheticControl.counterexampleR4`,
  `SyntheticControl.exists_naiveLTOPValue_boundary_gt_one_div`: concrete 4-unit synthetic control
  counterexample at the boundary $\alpha = 1 / (N - 1) = 1 / 3$ with rejection probability
  $2 / 4 > 1 / 4$.
* `SyntheticControl.uniformRejectProb_naiveLTOPValue_le_floor_add_one`,
  `SyntheticControl.ltoSubboundOffset`,
  `SyntheticControl.uniformRejectProb_naiveLTOPValue_le_of_mem_Ioo`: regime guarantees comparing
  the naive LTO Type-I error bound against the approximate placebo guarantee
  $(\lfloor N\alpha \rfloor + 1) / N$ and $k / N$.
* `SyntheticControl.ltoThresholdShift`, `SyntheticControl.poweredLTOPValue`,
  `SyntheticControl.uniformRejectProb_poweredLTOPValue_le`,
  `SyntheticControl.monotonicPoweredLTOReject`,
  `SyntheticControl.uniformRejectProb_monotonicPoweredLTOReject_le`: threshold shift $c(N, \alpha)$,
  powered LTO statistic $p_{\mathrm{powered\text{-}LTO}}(\alpha)$, decision-monotonic rejection
  rule, and their Type-I error guarantees.
* `SyntheticControl.naiveLTOPValueTheta`, `SyntheticControl.ltoConfidenceRegion`,
  `SyntheticControl.card_ltoConfidenceRegion_ge`: non-sharp null LTO $p$-value, inverted
  confidence region $\mathcal{C}_{1 - \alpha}$, and finite-sample coverage guarantee
  $1 - \lfloor N f(N, \alpha) \rfloor / N$.

## Source correspondence

* Section 2.1, Theorem 2.1 (`cor:TypeIguarantee_alphaless1/n`, lines 226–238) and Appendix B.2
  (lines 999–1028): `SyntheticControl.uniformRejectProb_naiveLTOPValue_le_one_div_of_lt`,
  `SyntheticControl.exists_naiveLTOPValue_boundary_gt_one_div`,
  `SyntheticControl.uniformRejectProb_naiveLTOPValue_le_floor_add_one`,
  `SyntheticControl.ltoSubboundOffset`,
  `SyntheticControl.uniformRejectProb_naiveLTOPValue_le_of_mem_Ioo`.
* Section 2.1, Theorem 2.2 (`thm:TypeIerror`, lines 240–250 & 273–317) and Appendix B.2,
  `\eqref{eq:LTO_key_inequality}` (lines 945–996): `SyntheticControl.ltoStrangeUnits`,
  `SyntheticControl.lto_strange_wins_ge`, `SyntheticControl.lto_key_inequality`,
  `SyntheticControl.lto_beta_quadratic_nonneg`, `SyntheticControl.one_div_le_ltoErrorBoundFn`,
  `SyntheticControl.ltoErrorBoundFn_lt_one`, `SyntheticControl.ltoErrorBoundFn_strictMonoOn`,
  `SyntheticControl.card_ltoStrangeUnits_le_floor`,
  `SyntheticControl.uniformRejectProb_naiveLTOPValue_le`.
* Section 2.2, Theorem 2.3 (`thm:improved_LTO`, `\eqref{eq:improved_LTO_pvalue}`, lines 322–368):
  `SyntheticControl.ltoThresholdShift`, `SyntheticControl.ltoThresholdShift_pos`,
  `SyntheticControl.ltoErrorBoundFn_add_ltoThresholdShift`,
  `SyntheticControl.poweredLTOPValue`, `SyntheticControl.uniformRejectProb_poweredLTOPValue_le`,
  `SyntheticControl.monotonicPoweredLTOReject`,
  `SyntheticControl.uniformRejectProb_monotonicPoweredLTOReject_le`.
* Section 6.2, `\eqref{eq:lto_pvalue_theta}` and lines 669–685:
  `SyntheticControl.naiveLTOPValueTheta`, `SyntheticControl.ltoConfidenceRegion`,
  `SyntheticControl.card_ltoConfidenceRegion_ge`.
-/

@[expose] public section

namespace Papers.arxiv_2401_07152.SyntheticControl

/-! ### Section 2.1 & Appendix B.2: Strange Units and the Key Combinatorial Inequality -/

/-- The set $\mathcal{S}$ of strange units at level $\alpha$, consisting of all units
$k \in \{0, \ldots, N - 1\}$ with $p_{\mathrm{naive\text{-}LTO}}(k) \le \alpha$. -/
noncomputable def ltoStrangeUnits {N : ℕ} (R : Finset (Fin N) → Fin N → ℝ) (α : ℝ) :
    Finset (Fin N) :=
  Finset.univ.filter fun k : Fin N ↦ naiveLTOPValue R k ≤ α

/-- Definitional unfolding of `ltoStrangeUnits`. -/
theorem ltoStrangeUnits_def {N : ℕ} (R : Finset (Fin N) → Fin N → ℝ) (α : ℝ) :
    ltoStrangeUnits R α = Finset.univ.filter fun k : Fin N ↦ naiveLTOPValue R k ≤ α :=
  rfl

@[simp]
theorem mem_ltoStrangeUnits_iff {N : ℕ} (R : Finset (Fin N) → Fin N → ℝ) (α : ℝ) (k : Fin N) :
    k ∈ ltoStrangeUnits R α ↔ naiveLTOPValue R k ≤ α := by
  simp [ltoStrangeUnits_def]

/-- Under uniform treatment assignment, the rejection probability of the naive LTO $p$-value at
level $\alpha$ equals the proportion $|\mathcal{S}| / N$ of strange units. -/
theorem uniformRejectProb_naiveLTOPValue_eq_card_ltoStrangeUnits {N : ℕ}
    (R : Finset (Fin N) → Fin N → ℝ) (α : ℝ) :
    uniformRejectProb (naiveLTOPValue R) α = ((ltoStrangeUnits R α).card : ℝ) / (N : ℝ) := by
  rw [uniformRejectProb_def, ltoStrangeUnits_def]

/-- Every strange unit $k \in \mathcal{S}$ at level $\alpha$ wins at least
$(1 - \alpha)(N - 1)(N - 2)$ ordered 3-way Leave-Two-Out comparisons against distinct control
pairs $(i, j) \in \mathrm{ltoPairs}(k)$. -/
theorem lto_strange_wins_ge {N : ℕ} (hN : 3 ≤ N) (R : Finset (Fin N) → Fin N → ℝ)
    {α : ℝ} {k : Fin N}
    [DecidablePred (fun p : Fin N × Fin N ↦ ltoWins R k p.1 p.2)]
    (hk : k ∈ ltoStrangeUnits R α) :
    (1 - α) * ((N - 1 : ℕ) : ℝ) * ((N - 2 : ℕ) : ℝ) ≤
      (((ltoPairs k).filter fun p ↦ ltoWins R k p.1 p.2).card : ℝ) := by
  have hle : naiveLTOPValue R k ≤ α := (mem_ltoStrangeUnits_iff R α k).mp hk
  rw [naiveLTOPValue_eq_one_sub_wins hN R k] at hle
  have h1 : (0 : ℝ) < ((N - 1 : ℕ) : ℝ) := by exact_mod_cast (by omega : 0 < N - 1)
  have h2 : (0 : ℝ) < ((N - 2 : ℕ) : ℝ) := by exact_mod_cast (by omega : 0 < N - 2)
  have hpos : (0 : ℝ) < ((N - 1 : ℕ) : ℝ) * ((N - 2 : ℕ) : ℝ) := mul_pos h1 h2
  have hdiv :
      1 - α ≤
        (((ltoPairs k).filter fun p ↦ ltoWins R k p.1 p.2).card : ℝ) /
          (((N - 1 : ℕ) : ℝ) * ((N - 2 : ℕ) : ℝ)) := by
    linarith
  have hmul := (le_div_iff₀ hpos).mp hdiv
  linarith

private def Distinct3 {α : Type*} (k i j : α) : Prop :=
  i ≠ k ∧ j ≠ k ∧ i ≠ j

private instance instDecidableDistinct3 {α : Type*} [DecidableEq α] (k i j : α) :
    Decidable (Distinct3 k i j) :=
  inferInstanceAs (Decidable (i ≠ k ∧ j ≠ k ∧ i ≠ j))

private lemma distinct3_comm {α : Type*} (k i j : α) :
    Distinct3 k i j ↔ Distinct3 k j i := by
  simp only [Distinct3, ne_comm]
  tauto

private lemma distinct3_rotate {α : Type*} (k i j : α) :
    Distinct3 k i j ↔ Distinct3 i j k := by
  simp only [Distinct3, ne_comm]
  tauto

private lemma distinct3_swap {α : Type*} (k i j : α) :
    Distinct3 k i j ↔ Distinct3 i k j := by
  simp only [Distinct3, ne_comm]
  tauto

private noncomputable def ltoWinInd {N : ℕ} (R : Finset (Fin N) → Fin N → ℝ)
    (k i j : Fin N) : ℝ := by
  classical
  exact if Distinct3 k i j then (if ltoWins R k i j then 1 else 0) else 0

private lemma ltoWinInd_comm {N : ℕ} (R : Finset (Fin N) → Fin N → ℝ) (k i j : Fin N) :
    ltoWinInd R k i j = ltoWinInd R k j i := by
  classical
  unfold ltoWinInd
  have hcond := distinct3_comm k i j
  have hwin := ltoWins_comm R k i j
  split_ifs <;> tauto

private lemma ltoWinInd_add_cyclic_le {N : ℕ} (R : Finset (Fin N) → Fin N → ℝ)
    (k i j : Fin N) :
    ltoWinInd R k i j + ltoWinInd R i j k + ltoWinInd R j k i ≤
      if Distinct3 k i j then 1 else 0 := by
  classical
  unfold ltoWinInd
  have h12 := distinct3_rotate k i j
  have h13 := (distinct3_rotate k i j).trans (distinct3_rotate i j k)
  by_cases h : Distinct3 k i j
  · have h2 : Distinct3 i j k := h12.mp h
    have h3 : Distinct3 j k i := h13.mp h
    simp only [h, h2, h3, ↓reduceIte]
    exact ltoWins_ind_add_cyclic_le_one R k i j
  · have h2 : ¬ Distinct3 i j k := fun h' ↦ h (h12.mpr h')
    have h3 : ¬ Distinct3 j k i := fun h' ↦ h (h13.mpr h')
    simp only [h, h2, h3, ↓reduceIte]
    norm_num

private lemma ltoWinInd_add_swap_le {N : ℕ} (R : Finset (Fin N) → Fin N → ℝ)
    (k i j : Fin N) :
    ltoWinInd R k i j + ltoWinInd R i k j ≤ if i ≠ k then 1 else 0 := by
  classical
  unfold ltoWinInd
  have hswap := distinct3_swap k i j
  by_cases h : Distinct3 k i j
  · have h2 : Distinct3 i k j := hswap.mp h
    have hik : i ≠ k := h.1
    simp only [h, h2, ne_eq, hik, not_false_eq_true, ↓reduceIte]
    exact ltoWins_ind_add_swap_le_one R k i j
  · have h2 : ¬ Distinct3 i k j := fun h' ↦ h (hswap.mpr h')
    simp only [h, h2, ↓reduceIte]
    split_ifs <;> norm_num

private lemma ltoWinInd_le_ne {N : ℕ} (R : Finset (Fin N) → Fin N → ℝ)
    (k i j : Fin N) :
    ltoWinInd R k i j ≤ if i ≠ j then 1 else 0 := by
  classical
  unfold ltoWinInd
  by_cases h : Distinct3 k i j
  · have hij : i ≠ j := h.2.2
    simp only [h, ne_eq, hij, not_false_eq_true, ↓reduceIte]
    split_ifs <;> norm_num
  · simp only [h, ↓reduceIte]
    split_ifs <;> norm_num

private lemma card_wins_eq_sum_ltoWinInd {N : ℕ} (R : Finset (Fin N) → Fin N → ℝ) (k : Fin N)
    [DecidablePred (fun p : Fin N × Fin N ↦ ltoWins R k p.1 p.2)] :
    (((ltoPairs k).filter fun p ↦ ltoWins R k p.1 p.2).card : ℝ) =
      ∑ i : Fin N, ∑ j : Fin N, ltoWinInd R k i j := by
  classical
  have hpair :
      ltoPairs k =
        (Finset.univ ×ˢ Finset.univ).filter fun p : Fin N × Fin N ↦
          Distinct3 k p.1 p.2 := by
    ext p
    rw [mem_ltoPairs_iff, Finset.mem_filter, Finset.mem_product]
    simp [Distinct3]
  rw [Finset.card_filter, Nat.cast_sum, hpair, Finset.sum_filter, Finset.sum_product]
  refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
  dsimp only
  unfold ltoWinInd
  split_ifs <;> norm_num

private lemma sum_offDiag_indicator_eq {α : Type*} [DecidableEq α] (A : Finset α) :
    (∑ i ∈ A, ∑ j ∈ A, if i ≠ j then (1 : ℝ) else 0) =
      (A.card : ℝ) * ((A.card : ℝ) - 1) := by
  have hsum :
      (∑ i ∈ A, ∑ j ∈ A, if i ≠ j then (1 : ℝ) else 0) = (A.offDiag.card : ℝ) := by
    rw [Finset.offDiag_card]
    have hoff :
        A.offDiag = (A ×ˢ A).filter fun p : α × α ↦ p.1 ≠ p.2 := by
      ext ⟨a, b⟩
      simp [Finset.mem_offDiag, and_assoc]
    have hcard :
        (A.offDiag.card : ℝ) = ∑ p ∈ A ×ˢ A, if p.1 ≠ p.2 then (1 : ℝ) else 0 := by
      rw [hoff, Finset.card_filter, Nat.cast_sum]
      refine Finset.sum_congr rfl fun p _ ↦ ?_
      split_ifs <;> norm_num
    rw [← Finset.offDiag_card, hcard, Finset.sum_product]
  rw [hsum, Finset.offDiag_card, Nat.cast_sub (Nat.le_mul_self A.card), Nat.cast_mul]
  ring

private lemma sum_triple_distinct_indicator_eq {α : Type*} [DecidableEq α] (S : Finset α) :
    (∑ k ∈ S, ∑ i ∈ S, ∑ j ∈ S, if Distinct3 k i j then (1 : ℝ) else 0) =
      (S.card : ℝ) * ((S.card : ℝ) - 1) * ((S.card : ℝ) - 2) := by
  have dinner :
      ∀ k ∈ S,
        (∑ i ∈ S, ∑ j ∈ S, if Distinct3 k i j then (1 : ℝ) else 0) =
          ((S.card : ℝ) - 1) * ((S.card : ℝ) - 2) := by
    intro k hk
    have hfilter :
        (∑ i ∈ S, ∑ j ∈ S, if Distinct3 k i j then (1 : ℝ) else 0) =
          ∑ i ∈ S.erase k, ∑ j ∈ S.erase k, if i ≠ j then (1 : ℝ) else 0 := by
      rw [← Finset.sum_product', ← Finset.sum_product']
      have hsub :
          ((S.erase k) ×ˢ (S.erase k)) ⊆ S ×ˢ S :=
        Finset.product_subset_product (Finset.erase_subset k S) (Finset.erase_subset k S)
      rw [← Finset.sum_subset hsub]
      · refine Finset.sum_congr rfl fun p hp ↦ ?_
        simp only [Finset.mem_product, Finset.mem_erase] at hp
        have h1 : p.1 ≠ k := hp.1.1
        have h2 : p.2 ≠ k := hp.2.1
        by_cases h3 : p.1 ≠ p.2
        · have h123 : Distinct3 k p.1 p.2 := ⟨h1, h2, h3⟩
          simp only [h123, ne_eq, h3, not_false_eq_true, ↓reduceIte]
        · have hnot123 : ¬ Distinct3 k p.1 p.2 := fun h ↦ h3 h.2.2
          simp only [hnot123, h3, ↓reduceIte]
      · intro p hp hnot
        simp only [Finset.mem_product, Finset.mem_erase] at hp hnot
        have hnot123 : ¬ Distinct3 k p.1 p.2 := by
          rintro ⟨h1, h2, _⟩
          exact hnot ⟨⟨h1, hp.1⟩, ⟨h2, hp.2⟩⟩
        simp only [hnot123, ↓reduceIte]
    rw [hfilter, sum_offDiag_indicator_eq (S.erase k)]
    have hcard : ((S.erase k).card : ℝ) = (S.card : ℝ) - 1 := by
      have h1 : 1 ≤ S.card := Finset.card_pos.mpr ⟨k, hk⟩
      rw [Finset.card_erase_of_mem hk, Nat.cast_sub h1, Nat.cast_one]
    rw [hcard]
    ring
  rw [Finset.sum_congr rfl dinner, Finset.sum_const, nsmul_eq_mul]
  ring

/-- The key Leave-Two-Out combinatorial tournament inequality: if there are
$s = |\mathcal{S}| \ge 1$ strange units at level $\alpha$ among $N \ge 3$ units, then
$(1 - \alpha)(N - 1)(N - 2) \le (s - 1)(s - 2) / 3 + (N - s)(N - 2)$. -/
theorem lto_key_inequality {N : ℕ} (hN : 3 ≤ N) (R : Finset (Fin N) → Fin N → ℝ)
    {α : ℝ} {s : ℕ} (hs_eq : s = (ltoStrangeUnits R α).card) (hs_pos : 1 ≤ s) :
    (1 - α) * ((N - 1 : ℕ) : ℝ) * ((N - 2 : ℕ) : ℝ) ≤
      ((s : ℝ) - 1) * ((s : ℝ) - 2) / 3 + ((N : ℝ) - (s : ℝ)) * ((N - 2 : ℕ) : ℝ) := by
  classical
  set S := ltoStrangeUnits R α
  have hs_card : (S.card : ℝ) = (s : ℝ) := by exact_mod_cast hs_eq.symm
  have hSc_card : (Sᶜ.card : ℝ) = (N : ℝ) - (s : ℝ) := by
    have hle : S.card ≤ N := (S.card_le_univ).trans_eq (Fintype.card_fin N)
    rw [Finset.card_compl, Fintype.card_fin, Nat.cast_sub hle, hs_card]
  have hlower :
      (s : ℝ) * ((1 - α) * ((N - 1 : ℕ) : ℝ) * ((N - 2 : ℕ) : ℝ)) ≤
        ∑ k ∈ S, ∑ i : Fin N, ∑ j : Fin N, ltoWinInd R k i j := by
    calc
      (s : ℝ) * ((1 - α) * ((N - 1 : ℕ) : ℝ) * ((N - 2 : ℕ) : ℝ)) =
          ∑ _k ∈ S, (1 - α) * ((N - 1 : ℕ) : ℝ) * ((N - 2 : ℕ) : ℝ) := by
        rw [Finset.sum_const, nsmul_eq_mul, hs_card]
      _ ≤ ∑ k ∈ S, ∑ i : Fin N, ∑ j : Fin N, ltoWinInd R k i j := by
        refine Finset.sum_le_sum fun k hk ↦ ?_
        rw [← card_wins_eq_sum_ltoWinInd R k]
        exact lto_strange_wins_ge hN R hk
  have hdecomp :
      (∑ k ∈ S, ∑ i : Fin N, ∑ j : Fin N, ltoWinInd R k i j) =
        (∑ k ∈ S, ∑ i ∈ S, ∑ j ∈ S, ltoWinInd R k i j) +
          2 * (∑ k ∈ S, ∑ i ∈ S, ∑ j ∈ Sᶜ, ltoWinInd R k i j) +
          (∑ k ∈ S, ∑ i ∈ Sᶜ, ∑ j ∈ Sᶜ, ltoWinInd R k i j) := by
    have hsplit :
        (∑ k ∈ S, ∑ i : Fin N, ∑ j : Fin N, ltoWinInd R k i j) =
          (∑ k ∈ S, ∑ i ∈ S, ∑ j ∈ S, ltoWinInd R k i j) +
            (∑ k ∈ S, ∑ i ∈ S, ∑ j ∈ Sᶜ, ltoWinInd R k i j) +
            (∑ k ∈ S, ∑ i ∈ Sᶜ, ∑ j ∈ S, ltoWinInd R k i j) +
            (∑ k ∈ S, ∑ i ∈ Sᶜ, ∑ j ∈ Sᶜ, ltoWinInd R k i j) := by
      simp_rw [← Finset.sum_add_sum_compl S, Finset.sum_add_distrib]
      ring
    have hsymm :
        (∑ k ∈ S, ∑ i ∈ Sᶜ, ∑ j ∈ S, ltoWinInd R k i j) =
          ∑ k ∈ S, ∑ i ∈ S, ∑ j ∈ Sᶜ, ltoWinInd R k i j := by
      refine Finset.sum_congr rfl fun k _ ↦ ?_
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
      exact ltoWinInd_comm R k j i
    rw [hsplit, hsymm]
    ring
  have hI :
      (∑ k ∈ S, ∑ i ∈ S, ∑ j ∈ S, ltoWinInd R k i j) ≤
        (s : ℝ) * ((s : ℝ) - 1) * ((s : ℝ) - 2) / 3 := by
    have h2 :
        (∑ k ∈ S, ∑ i ∈ S, ∑ j ∈ S, ltoWinInd R i j k) =
          ∑ k ∈ S, ∑ i ∈ S, ∑ j ∈ S, ltoWinInd R k i j := by
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [Finset.sum_comm]
    have h3 :
        (∑ k ∈ S, ∑ i ∈ S, ∑ j ∈ S, ltoWinInd R j k i) =
          ∑ k ∈ S, ∑ i ∈ S, ∑ j ∈ S, ltoWinInd R k i j := by
      rw [← h2, Finset.sum_comm]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      rw [Finset.sum_comm]
    have hsum3 :
        3 * (∑ k ∈ S, ∑ i ∈ S, ∑ j ∈ S, ltoWinInd R k i j) ≤
          ∑ k ∈ S, ∑ i ∈ S, ∑ j ∈ S, if Distinct3 k i j then (1 : ℝ) else 0 := by
      calc
        3 * (∑ k ∈ S, ∑ i ∈ S, ∑ j ∈ S, ltoWinInd R k i j) =
            (∑ k ∈ S, ∑ i ∈ S, ∑ j ∈ S, ltoWinInd R k i j) +
              (∑ k ∈ S, ∑ i ∈ S, ∑ j ∈ S, ltoWinInd R i j k) +
              (∑ k ∈ S, ∑ i ∈ S, ∑ j ∈ S, ltoWinInd R j k i) := by
          rw [h2, h3]
          ring
        _ = ∑ k ∈ S, ∑ i ∈ S, ∑ j ∈ S,
              (ltoWinInd R k i j + ltoWinInd R i j k + ltoWinInd R j k i) := by
          simp_rw [Finset.sum_add_distrib]
        _ ≤ ∑ k ∈ S, ∑ i ∈ S, ∑ j ∈ S, if Distinct3 k i j then (1 : ℝ) else 0 :=
          Finset.sum_le_sum fun k _ ↦ Finset.sum_le_sum fun i _ ↦ Finset.sum_le_sum fun j _ ↦
            ltoWinInd_add_cyclic_le R k i j
    rw [sum_triple_distinct_indicator_eq S, hs_card] at hsum3
    linarith
  have hII :
      2 * (∑ k ∈ S, ∑ i ∈ S, ∑ j ∈ Sᶜ, ltoWinInd R k i j) ≤
        (s : ℝ) * ((s : ℝ) - 1) * ((N : ℝ) - (s : ℝ)) := by
    have hswap :
        (∑ k ∈ S, ∑ i ∈ S, ∑ j ∈ Sᶜ, ltoWinInd R i k j) =
          ∑ k ∈ S, ∑ i ∈ S, ∑ j ∈ Sᶜ, ltoWinInd R k i j :=
      Finset.sum_comm
    have hsum2 :
        2 * (∑ k ∈ S, ∑ i ∈ S, ∑ j ∈ Sᶜ, ltoWinInd R k i j) ≤
          ∑ k ∈ S, ∑ i ∈ S, ∑ j ∈ Sᶜ, if i ≠ k then (1 : ℝ) else 0 := by
      calc
        2 * (∑ k ∈ S, ∑ i ∈ S, ∑ j ∈ Sᶜ, ltoWinInd R k i j) =
            (∑ k ∈ S, ∑ i ∈ S, ∑ j ∈ Sᶜ, ltoWinInd R k i j) +
              (∑ k ∈ S, ∑ i ∈ S, ∑ j ∈ Sᶜ, ltoWinInd R i k j) := by
          rw [hswap]
          ring
        _ = ∑ k ∈ S, ∑ i ∈ S, ∑ j ∈ Sᶜ, (ltoWinInd R k i j + ltoWinInd R i k j) := by
          simp_rw [Finset.sum_add_distrib]
        _ ≤ ∑ k ∈ S, ∑ i ∈ S, ∑ j ∈ Sᶜ, if i ≠ k then (1 : ℝ) else 0 :=
          Finset.sum_le_sum fun k _ ↦ Finset.sum_le_sum fun i _ ↦ Finset.sum_le_sum fun j _ ↦
            ltoWinInd_add_swap_le R k i j
    have heval :
        (∑ k ∈ S, ∑ i ∈ S, ∑ _j ∈ Sᶜ, if i ≠ k then (1 : ℝ) else 0) =
          (s : ℝ) * ((s : ℝ) - 1) * ((N : ℝ) - (s : ℝ)) := by
      have h1 :
          (∑ k ∈ S, ∑ i ∈ S, ∑ _j ∈ Sᶜ, if i ≠ k then (1 : ℝ) else 0) =
            (∑ k ∈ S, ∑ i ∈ S, if k ≠ i then (1 : ℝ) else 0) * (Sᶜ.card : ℝ) := by
        rw [Finset.sum_mul]
        refine Finset.sum_congr rfl fun k _ ↦ ?_
        rw [Finset.sum_mul]
        refine Finset.sum_congr rfl fun i _ ↦ ?_
        rw [Finset.sum_const, nsmul_eq_mul]
        split_ifs <;> first | tauto | ring
      rw [h1, sum_offDiag_indicator_eq S, hs_card, hSc_card]
    linarith
  have hIII :
      (∑ k ∈ S, ∑ i ∈ Sᶜ, ∑ j ∈ Sᶜ, ltoWinInd R k i j) ≤
        (s : ℝ) * ((N : ℝ) - (s : ℝ)) * ((N : ℝ) - (s : ℝ) - 1) := by
    calc
      (∑ k ∈ S, ∑ i ∈ Sᶜ, ∑ j ∈ Sᶜ, ltoWinInd R k i j) ≤
          ∑ _k ∈ S, ∑ i ∈ Sᶜ, ∑ j ∈ Sᶜ, if i ≠ j then (1 : ℝ) else 0 :=
        Finset.sum_le_sum fun k _ ↦ Finset.sum_le_sum fun i _ ↦ Finset.sum_le_sum fun j _ ↦
          ltoWinInd_le_ne R k i j
      _ = (s : ℝ) * ((N : ℝ) - (s : ℝ)) * ((N : ℝ) - (s : ℝ) - 1) := by
        rw [Finset.sum_const, nsmul_eq_mul, sum_offDiag_indicator_eq Sᶜ, hs_card, hSc_card]
        ring
  have hN2 : ((N - 2 : ℕ) : ℝ) = (N : ℝ) - 2 := by
    rw [Nat.cast_sub (by omega : 2 ≤ N), Nat.cast_ofNat]
  have htotal :
      (s : ℝ) * ((1 - α) * ((N - 1 : ℕ) : ℝ) * ((N - 2 : ℕ) : ℝ)) ≤
        (s : ℝ) *
          (((s : ℝ) - 1) * ((s : ℝ) - 2) / 3 + ((N : ℝ) - (s : ℝ)) * ((N - 2 : ℕ) : ℝ)) := by
    have hcomb :
        (s : ℝ) * ((s : ℝ) - 1) * ((s : ℝ) - 2) / 3 +
            (s : ℝ) * ((s : ℝ) - 1) * ((N : ℝ) - (s : ℝ)) +
            (s : ℝ) * ((N : ℝ) - (s : ℝ)) * ((N : ℝ) - (s : ℝ) - 1) =
          (s : ℝ) *
            (((s : ℝ) - 1) * ((s : ℝ) - 2) / 3 + ((N : ℝ) - (s : ℝ)) * ((N - 2 : ℕ) : ℝ)) := by
      rw [hN2]
      ring
    linarith
  have hs_pos' : (0 : ℝ) < (s : ℝ) := by exact_mod_cast (by omega : 0 < s)
  exact le_of_mul_le_mul_left htotal hs_pos'

/-- The quadratic inequality in the normalized strange-unit fraction $\beta = s / N$: if
$s = |\mathcal{S}| \ge 1$ and $N \ge 3$, then
$\beta^2 / 3 - \beta (1 - 1/N) - 4 / (3N^2) + 1/N + \alpha (1 - 1/N)(1 - 2/N) \ge 0$. -/
theorem lto_beta_quadratic_nonneg {N : ℕ} (hN : 3 ≤ N) (R : Finset (Fin N) → Fin N → ℝ)
    {α : ℝ} {s : ℕ} (hs_eq : s = (ltoStrangeUnits R α).card) (hs_pos : 1 ≤ s) :
    ((s : ℝ) / (N : ℝ)) ^ 2 / 3 - ((s : ℝ) / (N : ℝ)) * (1 - 1 / (N : ℝ)) -
      4 / (3 * (N : ℝ) ^ 2) + 1 / (N : ℝ) +
      α * (1 - 1 / (N : ℝ)) * (1 - 2 / (N : ℝ)) ≥ 0 := by
  have hkey := lto_key_inequality hN R hs_eq hs_pos
  have hN1 : ((N - 1 : ℕ) : ℝ) = (N : ℝ) - 1 := by
    rw [Nat.cast_sub (by omega : 1 ≤ N), Nat.cast_one]
  have hN2 : ((N - 2 : ℕ) : ℝ) = (N : ℝ) - 2 := by
    rw [Nat.cast_sub (by omega : 2 ≤ N), Nat.cast_ofNat]
  rw [hN1, hN2] at hkey
  have hNpos : (0 : ℝ) < (N : ℝ) := by exact_mod_cast (by omega : 0 < N)
  have hNne : (N : ℝ) ≠ 0 := hNpos.ne'
  have hid :
      (((s : ℝ) / (N : ℝ)) ^ 2 / 3 - ((s : ℝ) / (N : ℝ)) * (1 - 1 / (N : ℝ)) -
          4 / (3 * (N : ℝ) ^ 2) + 1 / (N : ℝ) +
          α * (1 - 1 / (N : ℝ)) * (1 - 2 / (N : ℝ))) * (N : ℝ) ^ 2 =
        (((s : ℝ) - 1) * ((s : ℝ) - 2) / 3 + ((N : ℝ) - (s : ℝ)) * ((N : ℝ) - 2)) -
          (1 - α) * ((N : ℝ) - 1) * ((N : ℝ) - 2) := by
    field_simp [hNne]
    ring
  have hmul :
      0 ≤ (((s : ℝ) / (N : ℝ)) ^ 2 / 3 - ((s : ℝ) / (N : ℝ)) * (1 - 1 / (N : ℝ)) -
          4 / (3 * (N : ℝ) ^ 2) + 1 / (N : ℝ) +
          α * (1 - 1 / (N : ℝ)) * (1 - 2 / (N : ℝ))) * (N : ℝ) ^ 2 := by
    linarith
  exact nonneg_of_mul_nonneg_left hmul (sq_pos_of_pos hNpos)

/-! ### Section 2.1 & Appendix B.2: Analytic Properties of $f(N, \alpha)$ and Type-I Error Bound -/

private noncomputable def ltoDiscriminant (N : ℕ) (α : ℝ) : ℝ :=
  9 * (1 - 1 / (N : ℝ)) ^ 2 -
    12 * (-4 / (3 * (N : ℝ) ^ 2) + 1 / (N : ℝ) +
      α * (1 - 1 / (N : ℝ)) * (1 - 2 / (N : ℝ)))

private lemma ltoErrorBoundFn_eq_of_ltoDiscriminant (N : ℕ) (α : ℝ) :
    ltoErrorBoundFn N α = (3 - 3 / (N : ℝ) - Real.sqrt (ltoDiscriminant N α)) / 2 := by
  rw [ltoErrorBoundFn_def]
  rfl

private lemma ltoDiscriminant_eq_sub_two_thirds {N : ℕ} (hN : 3 ≤ N) (α : ℝ) :
    ltoDiscriminant N α =
      (1 - 3 / (N : ℝ)) ^ 2 +
        12 * (2 / 3 - α) * (1 - 1 / (N : ℝ)) * (1 - 2 / (N : ℝ)) := by
  have hNne : (N : ℝ) ≠ 0 := by exact_mod_cast (by omega : N ≠ 0)
  unfold ltoDiscriminant
  field_simp [hNne]
  ring

private lemma ltoDiscriminant_eq_at_zero {N : ℕ} (hN : 3 ≤ N) (α : ℝ) :
    ltoDiscriminant N α =
      (3 - 5 / (N : ℝ)) ^ 2 -
        12 * α * (1 - 1 / (N : ℝ)) * (1 - 2 / (N : ℝ)) := by
  have hNne : (N : ℝ) ≠ 0 := by exact_mod_cast (by omega : N ≠ 0)
  unfold ltoDiscriminant
  field_simp [hNne]
  ring

private lemma one_sub_one_div_pos {N : ℕ} (hN : 3 ≤ N) :
    0 < 1 - 1 / (N : ℝ) := by
  have hN3 : (3 : ℝ) ≤ (N : ℝ) := by exact_mod_cast hN
  have hdiv : 1 / (N : ℝ) ≤ 1 / 3 := one_div_le_one_div_of_le (by norm_num) hN3
  linarith

private lemma one_sub_two_div_pos {N : ℕ} (hN : 3 ≤ N) :
    0 < 1 - 2 / (N : ℝ) := by
  have hN3 : (3 : ℝ) ≤ (N : ℝ) := by exact_mod_cast hN
  have hdiv : 2 / (N : ℝ) ≤ 2 / 3 := div_le_div_of_nonneg_left (by norm_num) (by norm_num) hN3
  linarith

private lemma ltoDiscriminant_nonneg {N : ℕ} (hN : 3 ≤ N) {α : ℝ} (hα : α ≤ 2 / 3) :
    0 ≤ ltoDiscriminant N α := by
  rw [ltoDiscriminant_eq_sub_two_thirds hN α]
  have h1 := one_sub_one_div_pos hN
  have h2 := one_sub_two_div_pos hN
  have h3 : 0 ≤ 2 / 3 - α := by linarith
  positivity

private lemma ltoErrorBoundFn_zero {N : ℕ} (hN : 3 ≤ N) :
    ltoErrorBoundFn N 0 = 1 / (N : ℝ) := by
  rw [ltoErrorBoundFn_eq_of_ltoDiscriminant, ltoDiscriminant_eq_at_zero hN 0]
  have hN3 : (3 : ℝ) ≤ (N : ℝ) := by exact_mod_cast hN
  have hpos : 0 ≤ 3 - 5 / (N : ℝ) := by
    have : 5 / (N : ℝ) ≤ 5 / 3 := div_le_div_of_nonneg_left (by norm_num) (by norm_num) hN3
    linarith
  have hsimp :
      (3 - 5 / (N : ℝ)) ^ 2 -
          12 * 0 * (1 - 1 / (N : ℝ)) * (1 - 2 / (N : ℝ)) =
        (3 - 5 / (N : ℝ)) ^ 2 := by
    ring
  rw [hsimp, Real.sqrt_sq hpos]
  ring

private lemma ltoErrorBoundFn_two_thirds {N : ℕ} (hN : 3 ≤ N) :
    ltoErrorBoundFn N (2 / 3) = 1 := by
  rw [ltoErrorBoundFn_eq_of_ltoDiscriminant, ltoDiscriminant_eq_sub_two_thirds hN (2 / 3)]
  have hN3 : (3 : ℝ) ≤ (N : ℝ) := by exact_mod_cast hN
  have hpos : 0 ≤ 1 - 3 / (N : ℝ) := by
    have : 3 / (N : ℝ) ≤ 3 / 3 := div_le_div_of_nonneg_left (by norm_num) (by norm_num) hN3
    linarith
  have hsimp :
      (1 - 3 / (N : ℝ)) ^ 2 +
          12 * (2 / 3 - 2 / 3) * (1 - 1 / (N : ℝ)) * (1 - 2 / (N : ℝ)) =
        (1 - 3 / (N : ℝ)) ^ 2 := by
    ring
  rw [hsimp, Real.sqrt_sq hpos]
  ring

/-- The finite-sample Type-I error bound function `ltoErrorBoundFn N` is strictly increasing on
$(-\infty, 2/3]$. -/
theorem ltoErrorBoundFn_strictMonoOn_Iic {N : ℕ} (hN : 3 ≤ N) :
    StrictMonoOn (ltoErrorBoundFn N) (Set.Iic (2 / 3)) := by
  intro α hα β hβ hlt
  rw [Set.mem_Iic] at hα hβ
  rw [ltoErrorBoundFn_eq_of_ltoDiscriminant, ltoErrorBoundFn_eq_of_ltoDiscriminant]
  have h1 := one_sub_one_div_pos hN
  have h2 := one_sub_two_div_pos hN
  have hdisc_lt : ltoDiscriminant N β < ltoDiscriminant N α := by
    rw [ltoDiscriminant_eq_sub_two_thirds hN α, ltoDiscriminant_eq_sub_two_thirds hN β]
    have hprod : 0 < 12 * (1 - 1 / (N : ℝ)) * (1 - 2 / (N : ℝ)) := by positivity
    nlinarith
  have hsqrt_lt : Real.sqrt (ltoDiscriminant N β) < Real.sqrt (ltoDiscriminant N α) :=
    Real.sqrt_lt_sqrt (ltoDiscriminant_nonneg hN hβ) hdisc_lt
  linarith

/-- The finite-sample Type-I error bound function `ltoErrorBoundFn N` is strictly increasing on
$[0, 2/3]$. -/
theorem ltoErrorBoundFn_strictMonoOn {N : ℕ} (hN : 3 ≤ N) :
    StrictMonoOn (ltoErrorBoundFn N) (Set.Icc 0 (2 / 3)) :=
  (ltoErrorBoundFn_strictMonoOn_Iic hN).mono fun _ hx ↦ hx.2

/-- For $N \ge 3$ and $\alpha \in [0, 2/3)$, the Type-I error bound function satisfies
$1 / N \le f(N, \alpha)$. -/
theorem one_div_le_ltoErrorBoundFn {N : ℕ} (hN : 3 ≤ N) {α : ℝ}
    (hα0 : 0 ≤ α) (hα1 : α < 2 / 3) :
    1 / (N : ℝ) ≤ ltoErrorBoundFn N α := by
  rw [← ltoErrorBoundFn_zero hN]
  exact (ltoErrorBoundFn_strictMonoOn hN).monotoneOn
    ⟨le_rfl, by norm_num⟩ ⟨hα0, hα1.le⟩ hα0

/-- For $N \ge 3$ and $\alpha < 2 / 3$, the Type-I error bound function satisfies
$f(N, \alpha) < 1$. -/
theorem ltoErrorBoundFn_lt_one {N : ℕ} (hN : 3 ≤ N) {α : ℝ} (hα1 : α < 2 / 3) :
    ltoErrorBoundFn N α < 1 := by
  rw [← ltoErrorBoundFn_two_thirds hN]
  exact ltoErrorBoundFn_strictMonoOn_Iic hN hα1.le le_rfl hα1

private lemma quadratic_eq_sub_ltoDiscriminant (N : ℕ) (α β : ℝ) :
    β ^ 2 / 3 - β * (1 - 1 / (N : ℝ)) - 4 / (3 * (N : ℝ) ^ 2) + 1 / (N : ℝ) +
        α * (1 - 1 / (N : ℝ)) * (1 - 2 / (N : ℝ)) =
      ((3 - 3 / (N : ℝ) - 2 * β) ^ 2 - ltoDiscriminant N α) / 12 := by
  unfold ltoDiscriminant
  ring

/-- For $N \ge 3$ and $\alpha \in [0, 2/3)$, the number of strange units at level $\alpha$ is at
most $\lfloor N f(N, \alpha) \rfloor$. -/
theorem card_ltoStrangeUnits_le_floor {N : ℕ} (hN : 3 ≤ N)
    (R : Finset (Fin N) → Fin N → ℝ) {α : ℝ} (hα0 : 0 ≤ α) (hα1 : α < 2 / 3) :
    (ltoStrangeUnits R α).card ≤ ⌊(N : ℝ) * ltoErrorBoundFn N α⌋₊ := by
  set s := (ltoStrangeUnits R α).card
  have hfn_nonneg : 0 ≤ (N : ℝ) * ltoErrorBoundFn N α := by
    have h1 := one_div_le_ltoErrorBoundFn hN hα0 hα1
    have hNpos : (0 : ℝ) ≤ (N : ℝ) := Nat.cast_nonneg N
    exact mul_nonneg hNpos ((div_nonneg zero_le_one hNpos).trans h1)
  rcases Nat.eq_zero_or_pos s with hs0 | hs_pos
  · omega
  · rw [Nat.le_floor_iff hfn_nonneg]
    have hquad := lto_beta_quadratic_nonneg hN R rfl hs_pos
    rw [quadratic_eq_sub_ltoDiscriminant] at hquad
    have hsq : ltoDiscriminant N α ≤ (3 - 3 / (N : ℝ) - 2 * ((s : ℝ) / (N : ℝ))) ^ 2 := by
      linarith
    have hs_le_N : s ≤ N :=
      ((ltoStrangeUnits R α).card_le_univ).trans_eq (Fintype.card_fin N)
    have hNpos : (0 : ℝ) < (N : ℝ) := by exact_mod_cast (by omega : 0 < N)
    have hbeta_le_one : (s : ℝ) / (N : ℝ) ≤ 1 :=
      (div_le_one hNpos).mpr (by exact_mod_cast hs_le_N)
    have hN3 : (3 : ℝ) ≤ (N : ℝ) := by exact_mod_cast hN
    have h3div : 3 / (N : ℝ) ≤ 1 := (div_le_one hNpos).mpr hN3
    have hnonneg : 0 ≤ 3 - 3 / (N : ℝ) - 2 * ((s : ℝ) / (N : ℝ)) := by linarith
    have hsqrt :
        Real.sqrt (ltoDiscriminant N α) ≤ 3 - 3 / (N : ℝ) - 2 * ((s : ℝ) / (N : ℝ)) :=
      Real.sqrt_le_iff.mpr ⟨hnonneg, hsq⟩
    have hbeta_le : (s : ℝ) / (N : ℝ) ≤ ltoErrorBoundFn N α := by
      rw [ltoErrorBoundFn_eq_of_ltoDiscriminant]
      linarith
    have hmul := (div_le_iff₀ hNpos).mp hbeta_le
    linarith

/-- Finite-sample Type-I error bound for the naive Leave-Two-Out placebo test under uniform
treatment assignment: for $N \ge 3$ and $\alpha \in [0, 2/3)$,
$\mathbb{P}_{H_0}(p_{\mathrm{naive\text{-}LTO}} \le \alpha) \le
\lfloor N f(N, \alpha) \rfloor / N$. -/
theorem uniformRejectProb_naiveLTOPValue_le {N : ℕ} (hN : 3 ≤ N)
    (R : Finset (Fin N) → Fin N → ℝ) {α : ℝ} (hα0 : 0 ≤ α) (hα1 : α < 2 / 3) :
    uniformRejectProb (naiveLTOPValue R) α ≤
      (⌊(N : ℝ) * ltoErrorBoundFn N α⌋₊ : ℝ) / (N : ℝ) := by
  rw [uniformRejectProb_naiveLTOPValue_eq_card_ltoStrangeUnits]
  refine div_le_div_of_nonneg_right ?_ (Nat.cast_nonneg N)
  exact_mod_cast card_ltoStrangeUnits_le_floor hN R hα0 hα1

/-! ### Section 2.1 & Appendix B.2: Small-Sample Regime Guarantees and Boundary Counterexample -/

/-- The sub-bound offset function
$h(N, k) = \frac{k}{N - 1}\left(\frac{N}{N - 2}\frac{k - 1}{3} - 1\right)$ governing when the
naive LTO Type-I error bound is at most $k / N$. -/
noncomputable def ltoSubboundOffset (N k : ℕ) : ℝ :=
  ((k : ℝ) / ((N - 1 : ℕ) : ℝ)) *
    (((N : ℝ) / ((N - 2 : ℕ) : ℝ)) * (((k : ℝ) - 1) / 3) - 1)

/-- Definitional unfolding of `ltoSubboundOffset`. -/
theorem ltoSubboundOffset_def (N k : ℕ) :
    ltoSubboundOffset N k =
      ((k : ℝ) / ((N - 1 : ℕ) : ℝ)) *
        (((N : ℝ) / ((N - 2 : ℕ) : ℝ)) * (((k : ℝ) - 1) / 3) - 1) :=
  rfl

private lemma card_ltoStrangeUnits_le_of_mul_lt_sub_ltoSubboundOffset {N k : ℕ}
    (hN : 3 ≤ N) (hk : 1 ≤ k) (R : Finset (Fin N) → Fin N → ℝ) {α : ℝ}
    (hα : (N : ℝ) * α < (k : ℝ) - ltoSubboundOffset N k) :
    (ltoStrangeUnits R α).card ≤ k := by
  set s := (ltoStrangeUnits R α).card
  by_contra hnot
  have hsk : k + 1 ≤ s := by omega
  have hs_pos : 1 ≤ s := by omega
  have hs_le_N : s ≤ N :=
    ((ltoStrangeUnits R α).card_le_univ).trans_eq (Fintype.card_fin N)
  have hkey := lto_key_inequality hN R rfl hs_pos
  have hN1 : ((N - 1 : ℕ) : ℝ) = (N : ℝ) - 1 := by
    rw [Nat.cast_sub (by omega : 1 ≤ N), Nat.cast_one]
  have hN2 : ((N - 2 : ℕ) : ℝ) = (N : ℝ) - 2 := by
    rw [Nat.cast_sub (by omega : 2 ≤ N), Nat.cast_ofNat]
  rw [hN1, hN2] at hkey
  have hsk_real : (k : ℝ) + 1 ≤ (s : ℝ) := by exact_mod_cast hsk
  have hsN_real : (s : ℝ) ≤ (N : ℝ) := by exact_mod_cast hs_le_N
  have hk_real : (1 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk
  have hN_real : (3 : ℝ) ≤ (N : ℝ) := by exact_mod_cast hN
  have hmono :
      ((s : ℝ) - 1) * ((s : ℝ) - 2) / 3 + ((N : ℝ) - (s : ℝ)) * ((N : ℝ) - 2) ≤
        (k : ℝ) * ((k : ℝ) - 1) / 3 + ((N : ℝ) - (k : ℝ) - 1) * ((N : ℝ) - 2) := by
    have hdiff :
        (((s : ℝ) - 1) * ((s : ℝ) - 2) / 3 + ((N : ℝ) - (s : ℝ)) * ((N : ℝ) - 2)) -
            ((k : ℝ) * ((k : ℝ) - 1) / 3 + ((N : ℝ) - (k : ℝ) - 1) * ((N : ℝ) - 2)) =
          ((s : ℝ) - ((k : ℝ) + 1)) * ((s : ℝ) + (k : ℝ) + 4 - 3 * (N : ℝ)) / 3 := by
      ring
    have h1 : 0 ≤ (s : ℝ) - ((k : ℝ) + 1) := by linarith
    have h2 : (s : ℝ) + (k : ℝ) + 4 - 3 * (N : ℝ) ≤ 0 := by linarith
    have hprod : ((s : ℝ) - ((k : ℝ) + 1)) * ((s : ℝ) + (k : ℝ) + 4 - 3 * (N : ℝ)) ≤ 0 :=
      mul_nonpos_of_nonneg_of_nonpos h1 h2
    linarith
  have hle_k :
      (1 - α) * ((N : ℝ) - 1) * ((N : ℝ) - 2) ≤
        (k : ℝ) * ((k : ℝ) - 1) / 3 + ((N : ℝ) - (k : ℝ) - 1) * ((N : ℝ) - 2) :=
    hkey.trans hmono
  have hN1_ne : (N : ℝ) - 1 ≠ 0 := by linarith
  have hN2_ne : (N : ℝ) - 2 ≠ 0 := by linarith
  have hN_ne : (N : ℝ) ≠ 0 := by linarith
  have hid :
      ((k : ℝ) * ((k : ℝ) - 1) / 3 + ((N : ℝ) - (k : ℝ) - 1) * ((N : ℝ) - 2)) -
          (1 - α) * ((N : ℝ) - 1) * ((N : ℝ) - 2) =
        (((N : ℝ) - 1) * ((N : ℝ) - 2) / (N : ℝ)) *
          ((N : ℝ) * α - ((k : ℝ) - ltoSubboundOffset N k)) := by
    rw [ltoSubboundOffset_def, hN1, hN2]
    field_simp [hN1_ne, hN2_ne, hN_ne]
    ring
  have hfac_pos : 0 < ((N : ℝ) - 1) * ((N : ℝ) - 2) / (N : ℝ) := by
    have h1 : 0 < (N : ℝ) - 1 := by linarith
    have h2 : 0 < (N : ℝ) - 2 := by linarith
    have h3 : 0 < (N : ℝ) := by linarith
    positivity
  have hneg :
      (((N : ℝ) - 1) * ((N : ℝ) - 2) / (N : ℝ)) *
        ((N : ℝ) * α - ((k : ℝ) - ltoSubboundOffset N k)) < 0 :=
    mul_neg_of_pos_of_neg hfac_pos (by linarith)
  linarith

/-- Small-sample Type-I error guarantee for the naive Leave-Two-Out placebo test: for $N \ge 3$ and
$\alpha < 1 / (N - 1)$, at most one unit can have $p_{\mathrm{naive\text{-}LTO}} \le \alpha$, so
$\mathbb{P}_{H_0}(p_{\mathrm{naive\text{-}LTO}} \le \alpha) \le 1 / N$. -/
theorem uniformRejectProb_naiveLTOPValue_le_one_div_of_lt {N : ℕ} (hN : 3 ≤ N)
    (R : Finset (Fin N) → Fin N → ℝ) {α : ℝ} (hα : α < 1 / ((N - 1 : ℕ) : ℝ)) :
    uniformRejectProb (naiveLTOPValue R) α ≤ 1 / (N : ℝ) := by
  rw [uniformRejectProb_naiveLTOPValue_eq_card_ltoStrangeUnits]
  refine div_le_div_of_nonneg_right ?_ (Nat.cast_nonneg N)
  have hN1 : ((N - 1 : ℕ) : ℝ) = (N : ℝ) - 1 := by
    rw [Nat.cast_sub (by omega : 1 ≤ N), Nat.cast_one]
  have hN_real : (3 : ℝ) ≤ (N : ℝ) := by exact_mod_cast hN
  have hN1_pos : 0 < ((N - 1 : ℕ) : ℝ) := by linarith
  have hN_pos : 0 < (N : ℝ) := by linarith
  have hoff1 : ((1 : ℕ) : ℝ) - ltoSubboundOffset N 1 = (N : ℝ) / ((N - 1 : ℕ) : ℝ) := by
    rw [ltoSubboundOffset_def, hN1]
    push_cast
    have hN1_ne : (N : ℝ) - 1 ≠ 0 := by linarith
    field_simp [hN1_ne]
    ring
  have hmul : (N : ℝ) * α < ((1 : ℕ) : ℝ) - ltoSubboundOffset N 1 := by
    rw [hoff1, lt_div_iff₀ hN1_pos]
    have hα' : α * ((N - 1 : ℕ) : ℝ) < 1 := (lt_div_iff₀ hN1_pos).mp hα
    nlinarith
  have hcard :=
    card_ltoStrangeUnits_le_of_mul_lt_sub_ltoSubboundOffset hN (by norm_num : 1 ≤ 1) R hmul
  exact_mod_cast hcard

/-- Four-unit post-treatment outcome vector $Y = (0, 5, 2, 3)$ witnessing that at the boundary
$\alpha = 1 / (N - 1) = 1 / 3$ for $N = 4$, two units can simultaneously achieve
$p_{\mathrm{naive\text{-}LTO}} = 1 / 3$. -/
def counterexampleY4 : Fin 4 → ℝ :=
  ![0, 5, 2, 3]

/-- Definitional unfolding of `counterexampleY4`. -/
theorem counterexampleY4_def :
    counterexampleY4 = ![0, 5, 2, 3] :=
  rfl

/-- Leave-out synthetic control squared-error residual table for `counterexampleY4`: when a triple
$S \subseteq \mathrm{Fin}\, 4$ of size $3$ is excluded, the unique remaining donor
$d \in \mathrm{Fin}\, 4 \setminus S$ receives weight $1$ in `donorSimplex (Finset.univ \ S)`,
yielding residual $(Y_k - Y_d)^2$. -/
def counterexampleR4 (S : Finset (Fin 4)) (k : Fin 4) : ℝ :=
  ∑ d ∈ Finset.univ \ S, (counterexampleY4 k - counterexampleY4 d) ^ 2

/-- Definitional unfolding of `counterexampleR4`. -/
theorem counterexampleR4_def (S : Finset (Fin 4)) (k : Fin 4) :
    counterexampleR4 S k =
      ∑ d ∈ Finset.univ \ S, (counterexampleY4 k - counterexampleY4 d) ^ 2 :=
  rfl

private lemma counterexampleR4_eq_sum_four (S : Finset (Fin 4)) (k : Fin 4) :
    counterexampleR4 S k =
      (if (0 : Fin 4) ∈ S then 0 else (counterexampleY4 k - counterexampleY4 0) ^ 2) +
        (if (1 : Fin 4) ∈ S then 0 else (counterexampleY4 k - counterexampleY4 1) ^ 2) +
        (if (2 : Fin 4) ∈ S then 0 else (counterexampleY4 k - counterexampleY4 2) ^ 2) +
        (if (3 : Fin 4) ∈ S then 0 else (counterexampleY4 k - counterexampleY4 3) ^ 2) := by
  rw [counterexampleR4_def, Finset.sdiff_eq_filter, Finset.sum_filter, Fin.sum_univ_four]
  simp only [ite_not]

private lemma filter_not_ltoWins_counterexampleR4_0
    [DecidablePred (fun p : Fin 4 × Fin 4 ↦ ltoWins counterexampleR4 0 p.1 p.2)] :
    ((ltoPairs (0 : Fin 4)).filter fun p ↦ ¬ ltoWins counterexampleR4 0 p.1 p.2) =
      {(1, 3), (3, 1)} := by
  ext ⟨i, j⟩
  fin_cases i <;> fin_cases j <;>
    simp [ltoWins_iff, counterexampleR4_eq_sum_four, counterexampleY4] <;> norm_num

private lemma filter_not_ltoWins_counterexampleR4_1
    [DecidablePred (fun p : Fin 4 × Fin 4 ↦ ltoWins counterexampleR4 1 p.1 p.2)] :
    ((ltoPairs (1 : Fin 4)).filter fun p ↦ ¬ ltoWins counterexampleR4 1 p.1 p.2) =
      {(0, 2), (2, 0)} := by
  ext ⟨i, j⟩
  fin_cases i <;> fin_cases j <;>
    simp [ltoWins_iff, counterexampleR4_eq_sum_four, counterexampleY4] <;> norm_num

private lemma filter_not_ltoWins_counterexampleR4_2
    [DecidablePred (fun p : Fin 4 × Fin 4 ↦ ltoWins counterexampleR4 2 p.1 p.2)] :
    ((ltoPairs (2 : Fin 4)).filter fun p ↦ ¬ ltoWins counterexampleR4 2 p.1 p.2) =
      ltoPairs 2 := by
  ext ⟨i, j⟩
  fin_cases i <;> fin_cases j <;>
    simp [ltoWins_iff, counterexampleR4_eq_sum_four, counterexampleY4] <;> norm_num

private lemma filter_not_ltoWins_counterexampleR4_3
    [DecidablePred (fun p : Fin 4 × Fin 4 ↦ ltoWins counterexampleR4 3 p.1 p.2)] :
    ((ltoPairs (3 : Fin 4)).filter fun p ↦ ¬ ltoWins counterexampleR4 3 p.1 p.2) =
      ltoPairs 3 := by
  ext ⟨i, j⟩
  fin_cases i <;> fin_cases j <;>
    simp [ltoWins_iff, counterexampleR4_eq_sum_four, counterexampleY4] <;> norm_num

private lemma naiveLTOPValue_counterexampleR4_0 :
    naiveLTOPValue counterexampleR4 0 = 1 / 3 := by
  classical
  rw [naiveLTOPValue_def, filter_not_ltoWins_counterexampleR4_0]
  have hcard : ({((1 : Fin 4), (3 : Fin 4)), (3, 1)} : Finset (Fin 4 × Fin 4)).card = 2 := by
    decide
  rw [hcard]
  norm_num

private lemma naiveLTOPValue_counterexampleR4_1 :
    naiveLTOPValue counterexampleR4 1 = 1 / 3 := by
  classical
  rw [naiveLTOPValue_def, filter_not_ltoWins_counterexampleR4_1]
  have hcard : ({((0 : Fin 4), (2 : Fin 4)), (2, 0)} : Finset (Fin 4 × Fin 4)).card = 2 := by
    decide
  rw [hcard]
  norm_num

private lemma naiveLTOPValue_counterexampleR4_2 :
    naiveLTOPValue counterexampleR4 2 = 1 := by
  classical
  rw [naiveLTOPValue_def, filter_not_ltoWins_counterexampleR4_2, card_ltoPairs]
  norm_num

private lemma naiveLTOPValue_counterexampleR4_3 :
    naiveLTOPValue counterexampleR4 3 = 1 := by
  classical
  rw [naiveLTOPValue_def, filter_not_ltoWins_counterexampleR4_3, card_ltoPairs]
  norm_num

/-- At the boundary significance level $\alpha = 1 / (N - 1) = 1 / 3$ for $N = 4$, the genuine
1-donor synthetic control residual table `counterexampleR4` yields
$p_{\mathrm{naive\text{-}LTO}}(0) = p_{\mathrm{naive\text{-}LTO}}(1) = 1 / 3$ and uniform
rejection probability $2 / 4 > 1 / 4$, demonstrating that the $1 / N$ guarantee requires the
strict inequality $\alpha < 1 / (N - 1)$. -/
theorem exists_naiveLTOPValue_boundary_gt_one_div :
    naiveLTOPValue counterexampleR4 0 = 1 / 3 ∧
      naiveLTOPValue counterexampleR4 1 = 1 / 3 ∧
      uniformRejectProb (naiveLTOPValue counterexampleR4) (1 / ((4 - 1 : ℕ) : ℝ)) = 2 / 4 ∧
      (1 : ℝ) / 4 <
        uniformRejectProb (naiveLTOPValue counterexampleR4) (1 / ((4 - 1 : ℕ) : ℝ)) := by
  have h0 := naiveLTOPValue_counterexampleR4_0
  have h1 := naiveLTOPValue_counterexampleR4_1
  have h2 := naiveLTOPValue_counterexampleR4_2
  have h3 := naiveLTOPValue_counterexampleR4_3
  have hurp :
      uniformRejectProb (naiveLTOPValue counterexampleR4) (1 / ((4 - 1 : ℕ) : ℝ)) = 2 / 4 := by
    rw [uniformRejectProb_def]
    have hset :
        (Finset.univ.filter fun I : Fin 4 ↦
            naiveLTOPValue counterexampleR4 I ≤ 1 / ((4 - 1 : ℕ) : ℝ)) =
          ({0, 1} : Finset (Fin 4)) := by
      ext I
      fin_cases I <;> simp [h0, h1, h2, h3] <;> norm_num
    rw [hset]
    have hcard : ({0, 1} : Finset (Fin 4)).card = 2 := by decide
    rw [hcard]
    norm_num
  refine ⟨h0, h1, hurp, ?_⟩
  rw [hurp]
  norm_num

/-- For $N > 6$ and $0 \le N\alpha < 4 (1 - 2 / ((N - 1)(N - 2)))$, the naive Leave-Two-Out
placebo test achieves the same finite-sample Type-I error bound
$(\lfloor N\alpha \rfloor + 1) / N$ as the approximate placebo test. -/
theorem uniformRejectProb_naiveLTOPValue_le_floor_add_one {N : ℕ} (hN : 6 < N)
    (R : Finset (Fin N) → Fin N → ℝ) {α : ℝ} (hα0 : 0 ≤ α)
    (hα : (N : ℝ) * α < 4 * (1 - 2 / (((N - 1 : ℕ) : ℝ) * ((N - 2 : ℕ) : ℝ)))) :
    uniformRejectProb (naiveLTOPValue R) α ≤ ((⌊(N : ℝ) * α⌋₊ : ℝ) + 1) / (N : ℝ) := by
  rw [uniformRejectProb_naiveLTOPValue_eq_card_ltoStrangeUnits]
  refine div_le_div_of_nonneg_right ?_ (Nat.cast_nonneg N)
  set m := ⌊(N : ℝ) * α⌋₊
  have hN3 : 3 ≤ N := by omega
  have hN1 : ((N - 1 : ℕ) : ℝ) = (N : ℝ) - 1 := by
    rw [Nat.cast_sub (by omega : 1 ≤ N), Nat.cast_one]
  have hN2 : ((N - 2 : ℕ) : ℝ) = (N : ℝ) - 2 := by
    rw [Nat.cast_sub (by omega : 2 ≤ N), Nat.cast_ofNat]
  have hN_real : (7 : ℝ) ≤ (N : ℝ) := by exact_mod_cast hN
  have hN1_pos : 0 < (N : ℝ) - 1 := by linarith
  have hN2_pos : 0 < (N : ℝ) - 2 := by linarith
  have hNα_nonneg : 0 ≤ (N : ℝ) * α := mul_nonneg (Nat.cast_nonneg N) hα0
  have hNα_lt4 : (N : ℝ) * α < 4 := by
    rw [hN1, hN2] at hα
    have hdiv_pos : 0 < 2 / (((N : ℝ) - 1) * ((N : ℝ) - 2)) := by positivity
    linarith
  have hm_le : m ≤ 3 := by
    have hm_lt : m < 4 := (Nat.floor_lt hNα_nonneg).mpr (by exact_mod_cast hNα_lt4)
    omega
  have hlt_fl : (N : ℝ) * α < (m : ℝ) + 1 := Nat.lt_floor_add_one ((N : ℝ) * α)
  have hmul : (N : ℝ) * α < ((m + 1 : ℕ) : ℝ) - ltoSubboundOffset N (m + 1) := by
    rcases (by omega : m = 0 ∨ m = 1 ∨ m = 2 ∨ m = 3) with hm | hm | hm | hm
    · rw [hm] at hlt_fl ⊢
      push_cast at hlt_fl ⊢
      rw [ltoSubboundOffset_def, hN1, hN2]
      push_cast
      have hneg :
          (0 + 1 : ℝ) / ((N : ℝ) - 1) *
            ((N : ℝ) / ((N : ℝ) - 2) * ((0 + 1 - 1) / 3) - 1) < 0 := by
        have : (0 + 1 : ℝ) / ((N : ℝ) - 1) *
            ((N : ℝ) / ((N : ℝ) - 2) * ((0 + 1 - 1) / 3) - 1) =
            -(1 / ((N : ℝ) - 1)) := by ring
        rw [this]
        linarith [div_pos zero_lt_one hN1_pos]
      linarith
    · rw [hm] at hlt_fl ⊢
      push_cast at hlt_fl ⊢
      rw [ltoSubboundOffset_def, hN1, hN2]
      push_cast
      have hratio : (N : ℝ) / ((N : ℝ) - 2) * ((1 + 1 - 1) / 3) - 1 < 0 := by
        have hlt_div : (N : ℝ) * ((1 + 1 - 1) / 3) / ((N : ℝ) - 2) < 1 :=
          (div_lt_one hN2_pos).mpr (by linarith)
        linarith [div_mul_eq_mul_div (N : ℝ) ((N : ℝ) - 2) ((1 + 1 - 1 : ℝ) / 3)]
      have hneg :
          ((1 + 1 : ℝ) / ((N : ℝ) - 1)) *
            ((N : ℝ) / ((N : ℝ) - 2) * ((1 + 1 - 1) / 3) - 1) < 0 :=
        mul_neg_of_pos_of_neg (by positivity) hratio
      linarith
    · rw [hm] at hlt_fl ⊢
      push_cast at hlt_fl ⊢
      rw [ltoSubboundOffset_def, hN1, hN2]
      push_cast
      have hratio : (N : ℝ) / ((N : ℝ) - 2) * ((2 + 1 - 1) / 3) - 1 < 0 := by
        have hlt_div : (N : ℝ) * ((2 + 1 - 1) / 3) / ((N : ℝ) - 2) < 1 :=
          (div_lt_one hN2_pos).mpr (by linarith)
        linarith [div_mul_eq_mul_div (N : ℝ) ((N : ℝ) - 2) ((2 + 1 - 1 : ℝ) / 3)]
      have hneg :
          ((2 + 1 : ℝ) / ((N : ℝ) - 1)) *
            ((N : ℝ) / ((N : ℝ) - 2) * ((2 + 1 - 1) / 3) - 1) < 0 :=
        mul_neg_of_pos_of_neg (by positivity) hratio
      linarith
    · rw [hm]
      have hoff4 :
          ((3 + 1 : ℕ) : ℝ) - ltoSubboundOffset N (3 + 1) =
            4 * (1 - 2 / (((N - 1 : ℕ) : ℝ) * ((N - 2 : ℕ) : ℝ))) := by
        rw [ltoSubboundOffset_def, hN1, hN2]
        push_cast
        have hN1_ne : (N : ℝ) - 1 ≠ 0 := hN1_pos.ne'
        have hN2_ne : (N : ℝ) - 2 ≠ 0 := hN2_pos.ne'
        field_simp [hN1_ne, hN2_ne]
        ring
      rw [hoff4]
      exact hα
  have hcard :=
    card_ltoStrangeUnits_le_of_mul_lt_sub_ltoSubboundOffset hN3 (by omega : 1 ≤ m + 1) R hmul
  have hcast : ((ltoStrangeUnits R α).card : ℝ) ≤ ((m + 1 : ℕ) : ℝ) := by exact_mod_cast hcard
  push_cast at hcast
  exact hcast

/-- If $N \ge 3$, $k \ge 1$, $h(N, k) < 1$, $N\alpha \in (k - 1, k - h(N, k))$, and
$\alpha < 2 / 3$, then $\mathbb{P}_{H_0}(p_{\mathrm{naive\text{-}LTO}} \le \alpha) \le k / N$. -/
theorem uniformRejectProb_naiveLTOPValue_le_of_mem_Ioo {N k : ℕ} (hN : 3 ≤ N) (hk : 1 ≤ k)
    (hOff : ltoSubboundOffset N k < 1) (R : Finset (Fin N) → Fin N → ℝ) {α : ℝ}
    (hα_low : (k : ℝ) - 1 < (N : ℝ) * α)
    (hα_high : (N : ℝ) * α < (k : ℝ) - ltoSubboundOffset N k) (hα23 : α < 2 / 3) :
    uniformRejectProb (naiveLTOPValue R) α ≤ (k : ℝ) / (N : ℝ) := by
  have hNpos : (0 : ℝ) < (N : ℝ) := by exact_mod_cast (by omega : 0 < N)
  have hk_real : (1 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk
  have hα0 : 0 ≤ α :=
    nonneg_of_mul_nonneg_right ((sub_nonneg.mpr hk_real).trans hα_low.le) hNpos
  have hfn_pos : 0 < ltoErrorBoundFn N α :=
    (div_pos zero_lt_one hNpos).trans_le (one_div_le_ltoErrorBoundFn hN hα0 hα23)
  have haux_pos : 0 < ltoErrorBoundFn N α * (1 - ltoSubboundOffset N k) :=
    mul_pos hfn_pos (sub_pos.mpr hOff)
  have hN_nonneg : (0 : ℝ) ≤ (N : ℝ) :=
    le_of_lt (pos_of_mul_pos_left (mul_pos hNpos haux_pos) haux_pos.le)
  rw [uniformRejectProb_naiveLTOPValue_eq_card_ltoStrangeUnits]
  refine div_le_div_of_nonneg_right ?_ hN_nonneg
  have hcard := card_ltoStrangeUnits_le_of_mul_lt_sub_ltoSubboundOffset hN hk R hα_high
  exact_mod_cast hcard

/-! ### Section 2.2: Improved / Powered LTO Placebo Test and Decision Monotonicity -/

/-- Closed-form quadratic inverse $f(N, \cdot)^{-1}(y)$ mapping a target bound value
$y \le \frac{3}{2}(1 - 1/N)$ to the unique significance threshold $\beta$ satisfying
$f(N, \beta) = y$. -/
noncomputable def ltoErrorBoundInvFn (N : ℕ) (y : ℝ) : ℝ :=
  (y * (1 - 1 / (N : ℝ)) - y ^ 2 / 3 + 4 / (3 * (N : ℝ) ^ 2) - 1 / (N : ℝ)) /
    ((1 - 1 / (N : ℝ)) * (1 - 2 / (N : ℝ)))

/-- Definitional unfolding of `ltoErrorBoundInvFn`. -/
theorem ltoErrorBoundInvFn_def (N : ℕ) (y : ℝ) :
    ltoErrorBoundInvFn N y =
      (y * (1 - 1 / (N : ℝ)) - y ^ 2 / 3 + 4 / (3 * (N : ℝ) ^ 2) - 1 / (N : ℝ)) /
        ((1 - 1 / (N : ℝ)) * (1 - 2 / (N : ℝ))) :=
  rfl

/-- The threshold shift
$c(N, \alpha) = \min \{c : f(N, \alpha + c) = (\lfloor N f(N, \alpha) \rfloor + 1) / N\}$
used to construct the power-boosted Leave-Two-Out placebo test. -/
noncomputable def ltoThresholdShift (N : ℕ) (α : ℝ) : ℝ :=
  ltoErrorBoundInvFn N (((⌊(N : ℝ) * ltoErrorBoundFn N α⌋₊ : ℝ) + 1) / (N : ℝ)) - α

/-- Definitional unfolding of `ltoThresholdShift`. -/
theorem ltoThresholdShift_def (N : ℕ) (α : ℝ) :
    ltoThresholdShift N α =
      ltoErrorBoundInvFn N (((⌊(N : ℝ) * ltoErrorBoundFn N α⌋₊ : ℝ) + 1) / (N : ℝ)) - α :=
  rfl

private lemma ltoDiscriminant_ltoErrorBoundInvFn {N : ℕ} (hN : 3 ≤ N) (y : ℝ) :
    ltoDiscriminant N (ltoErrorBoundInvFn N y) = (3 - 3 / (N : ℝ) - 2 * y) ^ 2 := by
  have hN3 : (3 : ℝ) ≤ (N : ℝ) := by exact_mod_cast hN
  have hNne : (N : ℝ) ≠ 0 := by linarith
  have h1 : 1 - 1 / (N : ℝ) ≠ 0 := (one_sub_one_div_pos hN).ne'
  have h2 : 1 - 2 / (N : ℝ) ≠ 0 := (one_sub_two_div_pos hN).ne'
  have hprod : (1 - 1 / (N : ℝ)) * (1 - 2 / (N : ℝ)) ≠ 0 := mul_ne_zero h1 h2
  have hmul :
      ltoErrorBoundInvFn N y * (1 - 1 / (N : ℝ)) * (1 - 2 / (N : ℝ)) =
        y * (1 - 1 / (N : ℝ)) - y ^ 2 / 3 + 4 / (3 * (N : ℝ) ^ 2) - 1 / (N : ℝ) := by
    rw [ltoErrorBoundInvFn_def, mul_assoc, div_mul_cancel₀ _ hprod]
  unfold ltoDiscriminant
  rw [hmul]
  field_simp [hNne]
  ring

private lemma ltoErrorBoundFn_ltoErrorBoundInvFn {N : ℕ} (hN : 3 ≤ N) {y : ℝ}
    (hy : y ≤ (3 - 3 / (N : ℝ)) / 2) :
    ltoErrorBoundFn N (ltoErrorBoundInvFn N y) = y := by
  rw [ltoErrorBoundFn_eq_of_ltoDiscriminant, ltoDiscriminant_ltoErrorBoundInvFn hN y,
    Real.sqrt_sq (by linarith)]
  ring

private lemma ltoErrorBoundInvFn_ltoErrorBoundFn {N : ℕ} (hN : 3 ≤ N) {α : ℝ}
    (hα : α ≤ 2 / 3) :
    ltoErrorBoundInvFn N (ltoErrorBoundFn N α) = α := by
  have h1 := (one_sub_one_div_pos hN).ne'
  have h2 := (one_sub_two_div_pos hN).ne'
  have hsq :
      (3 - 3 / (N : ℝ) - 2 * ltoErrorBoundFn N α) ^ 2 = ltoDiscriminant N α := by
    rw [ltoErrorBoundFn_eq_of_ltoDiscriminant]
    have : 3 - 3 / (N : ℝ) - 2 * ((3 - 3 / (N : ℝ) - Real.sqrt (ltoDiscriminant N α)) / 2) =
        Real.sqrt (ltoDiscriminant N α) := by ring
    rw [this, Real.sq_sqrt (ltoDiscriminant_nonneg hN hα)]
  have hquad := quadratic_eq_sub_ltoDiscriminant N α (ltoErrorBoundFn N α)
  rw [hsq, sub_self, zero_div] at hquad
  rw [ltoErrorBoundInvFn_def]
  have hnum :
      ltoErrorBoundFn N α * (1 - 1 / (N : ℝ)) - ltoErrorBoundFn N α ^ 2 / 3 +
          4 / (3 * (N : ℝ) ^ 2) - 1 / (N : ℝ) =
        α * ((1 - 1 / (N : ℝ)) * (1 - 2 / (N : ℝ))) := by
    linarith
  rw [hnum, mul_div_cancel_right₀ α (mul_ne_zero h1 h2)]

private lemma ltoErrorBoundInvFn_strictMonoOn {N : ℕ} (hN : 3 ≤ N) :
    StrictMonoOn (ltoErrorBoundInvFn N) (Set.Iic 1) := by
  intro y₁ hy₁ y₂ hy₂ hlt
  rw [Set.mem_Iic] at hy₁ hy₂
  rw [ltoErrorBoundInvFn_def, ltoErrorBoundInvFn_def]
  have h1 := one_sub_one_div_pos hN
  have h2 := one_sub_two_div_pos hN
  have hdenom : 0 < (1 - 1 / (N : ℝ)) * (1 - 2 / (N : ℝ)) := mul_pos h1 h2
  rw [div_lt_div_iff_of_pos_right hdenom]
  have hdiff :
      (y₂ * (1 - 1 / (N : ℝ)) - y₂ ^ 2 / 3 + 4 / (3 * (N : ℝ) ^ 2) - 1 / (N : ℝ)) -
          (y₁ * (1 - 1 / (N : ℝ)) - y₁ ^ 2 / 3 + 4 / (3 * (N : ℝ) ^ 2) - 1 / (N : ℝ)) =
        (y₂ - y₁) * (1 - 1 / (N : ℝ) - (y₁ + y₂) / 3) := by
    ring
  have hN3 : (3 : ℝ) ≤ (N : ℝ) := by exact_mod_cast hN
  have hdiv : 1 / (N : ℝ) ≤ 1 / 3 := one_div_le_one_div_of_le (by norm_num) hN3
  have hfac : 0 < 1 - 1 / (N : ℝ) - (y₁ + y₂) / 3 := by linarith
  have hpos : 0 < (y₂ - y₁) * (1 - 1 / (N : ℝ) - (y₁ + y₂) / 3) :=
    mul_pos (by linarith) hfac
  linarith

private lemma ltoErrorBoundInvFn_one {N : ℕ} (hN : 3 ≤ N) :
    ltoErrorBoundInvFn N 1 = 2 / 3 := by
  rw [← ltoErrorBoundFn_two_thirds hN, ltoErrorBoundInvFn_ltoErrorBoundFn hN le_rfl]

private lemma floor_mul_ltoErrorBoundFn_add_one_le {N : ℕ} (hN : 3 ≤ N) {α : ℝ}
    (hα1 : α < 2 / 3) :
    ⌊(N : ℝ) * ltoErrorBoundFn N α⌋₊ + 1 ≤ N := by
  have hlt := ltoErrorBoundFn_lt_one hN hα1
  have hNpos : (0 : ℝ) < (N : ℝ) := by exact_mod_cast (by omega : 0 < N)
  have hmul : (N : ℝ) * ltoErrorBoundFn N α < (N : ℝ) := by
    simpa using mul_lt_mul_of_pos_left hlt hNpos
  by_cases hnonneg : 0 ≤ (N : ℝ) * ltoErrorBoundFn N α
  · have hfl : ⌊(N : ℝ) * ltoErrorBoundFn N α⌋₊ < N :=
      (Nat.floor_lt hnonneg).mpr hmul
    omega
  · have hzero : ⌊(N : ℝ) * ltoErrorBoundFn N α⌋₊ = 0 :=
      Nat.floor_of_nonpos (le_of_not_ge hnonneg)
    omega

/-- Whenever $\lfloor N f(N, \alpha) \rfloor + 1 \le N$ and $N \ge 3$, shifting $\alpha$ by
`ltoThresholdShift N α` moves $f(N, \cdot)$ to the next grid value
$(\lfloor N f(N, \alpha) \rfloor + 1) / N$. -/
theorem ltoErrorBoundFn_add_ltoThresholdShift {N : ℕ} (hN : 3 ≤ N) {α : ℝ}
    (hfl : ⌊(N : ℝ) * ltoErrorBoundFn N α⌋₊ + 1 ≤ N) :
    ltoErrorBoundFn N (α + ltoThresholdShift N α) =
      ((⌊(N : ℝ) * ltoErrorBoundFn N α⌋₊ : ℝ) + 1) / (N : ℝ) := by
  have hadd :
      α + ltoThresholdShift N α =
        ltoErrorBoundInvFn N (((⌊(N : ℝ) * ltoErrorBoundFn N α⌋₊ : ℝ) + 1) / (N : ℝ)) := by
    rw [ltoThresholdShift_def]
    ring
  rw [hadd]
  have hNpos : (0 : ℝ) < (N : ℝ) := by exact_mod_cast (by omega : 0 < N)
  have hy_le_one : (((⌊(N : ℝ) * ltoErrorBoundFn N α⌋₊ : ℝ) + 1) / (N : ℝ)) ≤ 1 := by
    rw [div_le_one hNpos]
    exact_mod_cast hfl
  have hN3 : (3 : ℝ) ≤ (N : ℝ) := by exact_mod_cast hN
  have h3div : 3 / (N : ℝ) ≤ 1 := (div_le_one hNpos).mpr hN3
  exact ltoErrorBoundFn_ltoErrorBoundInvFn hN (by linarith)

/-- For $N \ge 3$ and $\alpha \in [0, 2/3)$, the threshold shift $c(N, \alpha)$ is strictly
positive. -/
theorem ltoThresholdShift_pos {N : ℕ} (hN : 3 ≤ N) {α : ℝ}
    (hα0 : 0 ≤ α) (hα1 : α < 2 / 3) :
    0 < ltoThresholdShift N α := by
  rw [ltoThresholdShift_def, sub_pos]
  have hinv := ltoErrorBoundInvFn_ltoErrorBoundFn hN hα1.le
  have hNpos : (0 : ℝ) < (N : ℝ) := by exact_mod_cast (by omega : 0 < N)
  have hfl := floor_mul_ltoErrorBoundFn_add_one_le hN hα1
  have hy_le_one : (((⌊(N : ℝ) * ltoErrorBoundFn N α⌋₊ : ℝ) + 1) / (N : ℝ)) ≤ 1 := by
    rw [div_le_one hNpos]
    exact_mod_cast hfl
  have hy0_lt_y :
      ltoErrorBoundFn N α < ((⌊(N : ℝ) * ltoErrorBoundFn N α⌋₊ : ℝ) + 1) / (N : ℝ) := by
    have h1 := one_div_le_ltoErrorBoundFn hN hα0 hα1
    rw [lt_div_iff₀ hNpos, mul_comm]
    exact Nat.lt_floor_add_one ((N : ℝ) * ltoErrorBoundFn N α)
  have hlt :=
    ltoErrorBoundInvFn_strictMonoOn hN (hy0_lt_y.le.trans hy_le_one) hy_le_one hy0_lt_y
  linarith

private lemma add_ltoThresholdShift_le_two_thirds {N : ℕ} (hN : 3 ≤ N) {α : ℝ}
    (hα1 : α < 2 / 3) :
    α + ltoThresholdShift N α ≤ 2 / 3 := by
  have hadd :
      α + ltoThresholdShift N α =
        ltoErrorBoundInvFn N (((⌊(N : ℝ) * ltoErrorBoundFn N α⌋₊ : ℝ) + 1) / (N : ℝ)) := by
    rw [ltoThresholdShift_def]
    ring
  rw [hadd, ← ltoErrorBoundInvFn_one hN]
  have hNpos : (0 : ℝ) < (N : ℝ) := by exact_mod_cast (by omega : 0 < N)
  have hfl := floor_mul_ltoErrorBoundFn_add_one_le hN hα1
  have hy_le_one : (((⌊(N : ℝ) * ltoErrorBoundFn N α⌋₊ : ℝ) + 1) / (N : ℝ)) ≤ 1 := by
    rw [div_le_one hNpos]
    exact_mod_cast hfl
  exact (ltoErrorBoundInvFn_strictMonoOn hN).monotoneOn hy_le_one le_rfl hy_le_one

private lemma add_ltoThresholdShift_mono {N : ℕ} (hN : 3 ≤ N) {α₁ α₂ : ℝ}
    (hα₁0 : 0 ≤ α₁) (hα₁₂ : α₁ ≤ α₂) (hα₂1 : α₂ < 2 / 3) :
    α₁ + ltoThresholdShift N α₁ ≤ α₂ + ltoThresholdShift N α₂ := by
  have hadd₁ :
      α₁ + ltoThresholdShift N α₁ =
        ltoErrorBoundInvFn N (((⌊(N : ℝ) * ltoErrorBoundFn N α₁⌋₊ : ℝ) + 1) / (N : ℝ)) := by
    rw [ltoThresholdShift_def]
    ring
  have hadd₂ :
      α₂ + ltoThresholdShift N α₂ =
        ltoErrorBoundInvFn N (((⌊(N : ℝ) * ltoErrorBoundFn N α₂⌋₊ : ℝ) + 1) / (N : ℝ)) := by
    rw [ltoThresholdShift_def]
    ring
  rw [hadd₁, hadd₂]
  have hNpos : (0 : ℝ) < (N : ℝ) := by exact_mod_cast (by omega : 0 < N)
  have hfn_le : ltoErrorBoundFn N α₁ ≤ ltoErrorBoundFn N α₂ :=
    (ltoErrorBoundFn_strictMonoOn hN).monotoneOn
      ⟨hα₁0, hα₁₂.trans hα₂1.le⟩ ⟨hα₁0.trans hα₁₂, hα₂1.le⟩ hα₁₂
  have hfl_le : ⌊(N : ℝ) * ltoErrorBoundFn N α₁⌋₊ ≤ ⌊(N : ℝ) * ltoErrorBoundFn N α₂⌋₊ :=
    Nat.floor_mono (mul_le_mul_of_nonneg_left hfn_le hNpos.le)
  have hy_le :
      (((⌊(N : ℝ) * ltoErrorBoundFn N α₁⌋₊ : ℝ) + 1) / (N : ℝ)) ≤
        (((⌊(N : ℝ) * ltoErrorBoundFn N α₂⌋₊ : ℝ) + 1) / (N : ℝ)) := by
    refine div_le_div_of_nonneg_right ?_ hNpos.le
    exact_mod_cast Nat.add_le_add_right hfl_le 1
  have hy₂_le_one : (((⌊(N : ℝ) * ltoErrorBoundFn N α₂⌋₊ : ℝ) + 1) / (N : ℝ)) ≤ 1 := by
    rw [div_le_one hNpos]
    exact_mod_cast floor_mul_ltoErrorBoundFn_add_one_le hN hα₂1
  exact (ltoErrorBoundInvFn_strictMonoOn hN).monotoneOn
    (hy_le.trans hy₂_le_one) hy₂_le_one hy_le

/-- The power-boosted Leave-Two-Out test statistic
$p_{\mathrm{powered\text{-}LTO}}(\alpha) = p_{\mathrm{naive\text{-}LTO}}(I) - c(N, \alpha) + \delta$
at nominal level $\alpha$ with tuning parameter $\delta > 0$. -/
noncomputable def poweredLTOPValue {N : ℕ} (R : Finset (Fin N) → Fin N → ℝ)
    (α δ : ℝ) (I : Fin N) : ℝ :=
  naiveLTOPValue R I - ltoThresholdShift N α + δ

/-- Definitional unfolding of `poweredLTOPValue`. -/
theorem poweredLTOPValue_def {N : ℕ} (R : Finset (Fin N) → Fin N → ℝ)
    (α δ : ℝ) (I : Fin N) :
    poweredLTOPValue R α δ I = naiveLTOPValue R I - ltoThresholdShift N α + δ :=
  rfl

/-- When $\delta < c(N, \alpha)$, the power-boosted LTO statistic is strictly smaller than the
naive LTO $p$-value for every unit $I$. -/
theorem poweredLTOPValue_lt_naiveLTOPValue {N : ℕ} (R : Finset (Fin N) → Fin N → ℝ)
    {α δ : ℝ} (hδ : δ < ltoThresholdShift N α) (I : Fin N) :
    poweredLTOPValue R α δ I < naiveLTOPValue R I := by
  rw [poweredLTOPValue_def]
  linarith

private lemma card_ltoStrangeUnits_add_ltoThresholdShift_sub_le_floor {N : ℕ} (hN : 3 ≤ N)
    (R : Finset (Fin N) → Fin N → ℝ) {α δ : ℝ}
    (hα0 : 0 ≤ α) (hα1 : α < 2 / 3) (hδ : 0 < δ) :
    (ltoStrangeUnits R (α + ltoThresholdShift N α - δ)).card ≤
      ⌊(N : ℝ) * ltoErrorBoundFn N α⌋₊ := by
  set β := α + ltoThresholdShift N α - δ
  by_cases hβ0 : 0 ≤ β
  · have htop_le : α + ltoThresholdShift N α ≤ 2 / 3 :=
      add_ltoThresholdShift_le_two_thirds hN hα1
    have hβ_lt : β < α + ltoThresholdShift N α := by
      dsimp [β]
      linarith
    have hβ_23 : β < 2 / 3 := hβ_lt.trans_le htop_le
    have hcard_β := card_ltoStrangeUnits_le_floor hN R hβ0 hβ_23
    have hfn_lt : ltoErrorBoundFn N β < ltoErrorBoundFn N (α + ltoThresholdShift N α) :=
      ltoErrorBoundFn_strictMonoOn_Iic hN hβ_23.le htop_le hβ_lt
    have hfl := floor_mul_ltoErrorBoundFn_add_one_le hN hα1
    rw [ltoErrorBoundFn_add_ltoThresholdShift hN hfl] at hfn_lt
    have hNpos : (0 : ℝ) < (N : ℝ) := by exact_mod_cast (by omega : 0 < N)
    have hmul_lt :
        (N : ℝ) * ltoErrorBoundFn N β < (⌊(N : ℝ) * ltoErrorBoundFn N α⌋₊ : ℝ) + 1 := by
      have := (lt_div_iff₀ hNpos).mp hfn_lt
      linarith
    have hfn_β_nonneg : 0 ≤ (N : ℝ) * ltoErrorBoundFn N β := by
      have h1 := one_div_le_ltoErrorBoundFn hN hβ0 hβ_23
      exact mul_nonneg hNpos.le ((div_nonneg zero_le_one hNpos.le).trans h1)
    have hfl_lt :
        ⌊(N : ℝ) * ltoErrorBoundFn N β⌋₊ < ⌊(N : ℝ) * ltoErrorBoundFn N α⌋₊ + 1 :=
      (Nat.floor_lt hfn_β_nonneg).mpr (by exact_mod_cast hmul_lt)
    omega
  · have hempty : ltoStrangeUnits R β = ∅ := by
      rw [ltoStrangeUnits_def, Finset.filter_eq_empty_iff]
      intro I _
      have hnonneg := naiveLTOPValue_nonneg R I
      have : α ≥ 0 := hα0
      linarith
    simp [hempty]

/-- Finite-sample Type-I error bound for the improved (power-boosted) Leave-Two-Out placebo test:
for $N \ge 3$, $\alpha \in [0, 2/3)$, and $\delta > 0$,
$\mathbb{P}_{H_0}(p_{\mathrm{powered\text{-}LTO}}(\alpha) \le \alpha) \le
\lfloor N f(N, \alpha) \rfloor / N$. -/
theorem uniformRejectProb_poweredLTOPValue_le {N : ℕ} (hN : 3 ≤ N)
    (R : Finset (Fin N) → Fin N → ℝ) {α δ : ℝ}
    (hα0 : 0 ≤ α) (hα1 : α < 2 / 3) (hδ : 0 < δ) :
    uniformRejectProb (poweredLTOPValue R α δ) α ≤
      (⌊(N : ℝ) * ltoErrorBoundFn N α⌋₊ : ℝ) / (N : ℝ) := by
  rw [uniformRejectProb_def]
  have hfilter :
      (Finset.univ.filter fun I : Fin N ↦ poweredLTOPValue R α δ I ≤ α) =
        ltoStrangeUnits R (α + ltoThresholdShift N α - δ) := by
    ext I
    rw [mem_ltoStrangeUnits_iff, Finset.mem_filter, poweredLTOPValue_def]
    simp only [Finset.mem_univ, true_and]
    constructor <;> intro h <;> linarith
  rw [hfilter]
  refine div_le_div_of_nonneg_right ?_ (Nat.cast_nonneg N)
  exact_mod_cast
    card_ltoStrangeUnits_add_ltoThresholdShift_sub_le_floor hN R hα0 hα1 hδ

/-- Decision-monotonic power-boosted Leave-Two-Out rejection rule
$I_\alpha = \max_{\alpha' \in [0, \alpha]}
\mathbf{1}\{p_{\mathrm{powered\text{-}LTO}}(\alpha') \le \alpha'\}$,
rejecting at level $\alpha$ whenever the power-boosted LTO test rejects at some level
$\alpha' \in [0, \alpha]$. -/
def monotonicPoweredLTOReject {N : ℕ} (R : Finset (Fin N) → Fin N → ℝ)
    (δ α : ℝ) (I : Fin N) : Prop :=
  ∃ α' ∈ Set.Icc 0 α, poweredLTOPValue R α' δ I ≤ α'

/-- Definitional characterization of `monotonicPoweredLTOReject`. -/
theorem monotonicPoweredLTOReject_def {N : ℕ} (R : Finset (Fin N) → Fin N → ℝ)
    (δ α : ℝ) (I : Fin N) :
    monotonicPoweredLTOReject R δ α I ↔
      ∃ α' ∈ Set.Icc 0 α, poweredLTOPValue R α' δ I ≤ α' :=
  Iff.rfl

/-- The decision-monotonic LTO rejection predicate is monotone in the significance threshold
$\alpha$. -/
theorem monotonicPoweredLTOReject_mono {N : ℕ} (R : Finset (Fin N) → Fin N → ℝ)
    (δ : ℝ) {α₁ α₂ : ℝ} (h : α₁ ≤ α₂) (I : Fin N) :
    monotonicPoweredLTOReject R δ α₁ I → monotonicPoweredLTOReject R δ α₂ I := by
  rintro ⟨α', ⟨h0, h1⟩, hp⟩
  exact ⟨α', ⟨h0, h1.trans h⟩, hp⟩

/-- If the power-boosted LTO test rejects at level $\alpha \ge 0$, then the decision-monotonic
LTO test also rejects at level $\alpha$. -/
theorem monotonicPoweredLTOReject_of_poweredLTOPValue_le {N : ℕ}
    (R : Finset (Fin N) → Fin N → ℝ) {δ α : ℝ} {I : Fin N}
    (hα0 : 0 ≤ α) (hp : poweredLTOPValue R α δ I ≤ α) :
    monotonicPoweredLTOReject R δ α I :=
  ⟨α, ⟨hα0, le_rfl⟩, hp⟩

/-- Finite-sample Type-I error bound for the decision-monotonic power-boosted Leave-Two-Out
placebo test: for $N \ge 3$, $\alpha \in [0, 2/3)$, and $\delta > 0$, the uniform rejection
probability of `monotonicPoweredLTOReject R δ α` is at most
$\lfloor N f(N, \alpha) \rfloor / N$. -/
theorem uniformRejectProb_monotonicPoweredLTOReject_le {N : ℕ} (hN : 3 ≤ N)
    (R : Finset (Fin N) → Fin N → ℝ) {α δ : ℝ}
    (hα0 : 0 ≤ α) (hα1 : α < 2 / 3) (hδ : 0 < δ)
    [DecidablePred (monotonicPoweredLTOReject R δ α)] :
    ((Finset.univ.filter fun I : Fin N ↦ monotonicPoweredLTOReject R δ α I).card : ℝ) /
        (N : ℝ) ≤
      (⌊(N : ℝ) * ltoErrorBoundFn N α⌋₊ : ℝ) / (N : ℝ) := by
  have hsub :
      (Finset.univ.filter fun I : Fin N ↦ monotonicPoweredLTOReject R δ α I) ⊆
        Finset.univ.filter fun I : Fin N ↦ poweredLTOPValue R α δ I ≤ α := by
    intro I hI
    rw [Finset.mem_filter] at hI ⊢
    rcases hI.2 with ⟨α', ⟨hα'0, hα'α⟩, hp⟩
    rw [poweredLTOPValue_def] at hp ⊢
    have hshift := add_ltoThresholdShift_mono hN hα'0 hα'α hα1
    exact ⟨Finset.mem_univ I, by linarith⟩
  have hle :
      ((Finset.univ.filter fun I : Fin N ↦ monotonicPoweredLTOReject R δ α I).card : ℝ) /
          (N : ℝ) ≤
        uniformRejectProb (poweredLTOPValue R α δ) α := by
    rw [uniformRejectProb_def]
    refine div_le_div_of_nonneg_right ?_ (Nat.cast_nonneg N)
    exact_mod_cast Finset.card_le_card hsub
  exact hle.trans (uniformRejectProb_poweredLTOPValue_le hN R hα0 hα1 hδ)

/-! ### Section 6.2: Testing Non-Sharp Nulls and Confidence Regions -/

/-- Non-sharp null Leave-Two-Out $p$-value $p_{\mathrm{naive\text{-}LTO}}(\theta)$ testing a
postulated treatment effect trajectory $\theta \in \mathbb{R}^T$ for treated unit $I$ given a
shifted-outcome residual constructor `Rθ`. -/
noncomputable def naiveLTOPValueTheta {N T : ℕ}
    (Rθ : (Fin T → ℝ) → Finset (Fin N) → Fin N → ℝ) (I : Fin N) (θ : Fin T → ℝ) : ℝ :=
  naiveLTOPValue (Rθ θ) I

/-- Definitional unfolding of `naiveLTOPValueTheta`. -/
theorem naiveLTOPValueTheta_def {N T : ℕ}
    (Rθ : (Fin T → ℝ) → Finset (Fin N) → Fin N → ℝ) (I : Fin N) (θ : Fin T → ℝ) :
    naiveLTOPValueTheta Rθ I θ = naiveLTOPValue (Rθ θ) I :=
  rfl

/-- Test-inversion confidence region
$\mathcal{C}_{1 - \alpha} =
\{\theta \in \mathbb{R}^T : p_{\mathrm{naive\text{-}LTO}}(\theta) > \alpha\}$
for the treated unit $I$'s treatment effect trajectory at level $1 - \alpha$. -/
def ltoConfidenceRegion {N T : ℕ}
    (Rθ : (Fin T → ℝ) → Finset (Fin N) → Fin N → ℝ) (I : Fin N) (α : ℝ) :
    Set (Fin T → ℝ) :=
  {θ | α < naiveLTOPValueTheta Rθ I θ}

/-- Definitional unfolding of `ltoConfidenceRegion`. -/
theorem ltoConfidenceRegion_def {N T : ℕ}
    (Rθ : (Fin T → ℝ) → Finset (Fin N) → Fin N → ℝ) (I : Fin N) (α : ℝ) :
    ltoConfidenceRegion Rθ I α = {θ | α < naiveLTOPValueTheta Rθ I θ} :=
  rfl

@[simp]
theorem mem_ltoConfidenceRegion_iff {N T : ℕ}
    (Rθ : (Fin T → ℝ) → Finset (Fin N) → Fin N → ℝ) (I : Fin N) (α : ℝ)
    (θ : Fin T → ℝ) :
    θ ∈ ltoConfidenceRegion Rθ I α ↔ α < naiveLTOPValueTheta Rθ I θ :=
  Iff.rfl

/-- Finite-sample coverage guarantee for the inverted Leave-Two-Out confidence region
$\mathcal{C}_{1 - \alpha}$: if subtracting each unit $I$'s true treatment effect trajectory
$\tau_I$ restores the control-potential-outcome residual table $R_0$, then for $N \ge 3$ and
$\alpha \in [0, 2/3)$, the uniform coverage probability across $I \in \{0, \ldots, N - 1\}$ is
at least $1 - \lfloor N f(N, \alpha) \rfloor / N$. -/
theorem card_ltoConfidenceRegion_ge {N T : ℕ} (hN : 3 ≤ N)
    (Rθ : Fin N → (Fin T → ℝ) → Finset (Fin N) → Fin N → ℝ)
    (R0 : Finset (Fin N) → Fin N → ℝ) (τ : Fin N → Fin T → ℝ)
    (hR0 : ∀ I : Fin N, Rθ I (τ I) = R0)
    {α : ℝ} (hα0 : 0 ≤ α) (hα1 : α < 2 / 3)
    [DecidablePred (fun I : Fin N ↦ τ I ∈ ltoConfidenceRegion (Rθ I) I α)] :
    1 - (⌊(N : ℝ) * ltoErrorBoundFn N α⌋₊ : ℝ) / (N : ℝ) ≤
      ((Finset.univ.filter fun I : Fin N ↦ τ I ∈ ltoConfidenceRegion (Rθ I) I α).card : ℝ) /
        (N : ℝ) := by
  classical
  have hfilter :
      (Finset.univ.filter fun I : Fin N ↦ τ I ∈ ltoConfidenceRegion (Rθ I) I α) =
        Finset.univ.filter fun I : Fin N ↦ ¬ naiveLTOPValue R0 I ≤ α := by
    ext I
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, mem_ltoConfidenceRegion_iff,
      naiveLTOPValueTheta_def, hR0 I, not_le]
  rw [hfilter]
  have hsum :
      ((Finset.univ.filter fun I : Fin N ↦ ¬ naiveLTOPValue R0 I ≤ α).card : ℝ) +
        ((Finset.univ.filter fun I : Fin N ↦ naiveLTOPValue R0 I ≤ α).card : ℝ) = (N : ℝ) := by
    have hnat :
        (Finset.univ.filter fun I : Fin N ↦ ¬ naiveLTOPValue R0 I ≤ α).card +
          (Finset.univ.filter fun I : Fin N ↦ naiveLTOPValue R0 I ≤ α).card = N := by
      rw [add_comm, Finset.card_filter_add_card_filter_not, Finset.card_univ, Fintype.card_fin]
    exact_mod_cast hnat
  have hNne : (N : ℝ) ≠ 0 := by exact_mod_cast (by omega : N ≠ 0)
  have hcompl :
      ((Finset.univ.filter fun I : Fin N ↦ ¬ naiveLTOPValue R0 I ≤ α).card : ℝ) / (N : ℝ) =
        1 - uniformRejectProb (naiveLTOPValue R0) α := by
    rw [uniformRejectProb_def]
    have hsub :
        ((Finset.univ.filter fun I : Fin N ↦ ¬ naiveLTOPValue R0 I ≤ α).card : ℝ) =
          (N : ℝ) - ((Finset.univ.filter fun I : Fin N ↦ naiveLTOPValue R0 I ≤ α).card : ℝ) := by
      linarith
    rw [hsub, sub_div, div_self hNne]
  rw [hcompl]
  have herr := uniformRejectProb_naiveLTOPValue_le hN R0 hα0 hα1
  linarith

end Papers.arxiv_2401_07152.SyntheticControl
end
