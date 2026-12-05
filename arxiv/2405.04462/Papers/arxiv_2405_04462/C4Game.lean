module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Matthias Sowa, Anand Srivastav, "A
   Constructive Winning Maker Strategy in the Maker-Breaker $C_4$-Game", arXiv:2405.04462,
   https://arxiv.org/abs/2405.04462, DOI: https://doi.org/10.37236/13003. Original paper
   copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2405_04462.DangerousEdges

import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-!
# Maker's Winning Strategy for the Maker-Breaker $C_4$-Game

Completes Section 2.2 of Sowa and Srivastav, *A Constructive Winning Maker Strategy in the
Maker-Breaker $C_4$-Game* (`arXiv:2405.04462`), proving Theorem 2.3:
for every $c < 0.16$ and sufficiently large $n$, Maker has a constructive winning strategy in the
$(1, q)$-biased Maker-Breaker $C_4$-game on $K_n$ for every bias $q \le c n^{2/3}$.

## Main results

- `c4_two_turn_finish`: from any state containing an unclaimed active dangerous edge
  `e ∈ activeDangerous n δ q M B \ M`, Maker completes a $C_4$ in at most `2` additional turns.
- `theorem_c4_turns`: explicit turn-bounded winning guarantee for fixed parameters `c, δ, β`.
- `theorem_c4`: for all `c < 0.16`, sufficiently large `n`, and `q ≤ c n^{2/3}`, Maker wins the
  $(1, q)$-biased Maker-Breaker $C_4$-game on $K_n$.
- `thresholdBias_c4_gt`: threshold-bias lower bound corollary.
- `c4_nonvacuity_witness`: explicit joint non-vacuity witness for the standing parameters and
  positive integer biases `q ≥ 1`.

## Source correspondence

- `c4_two_turn_finish`, `theorem_c4_turns`, `theorem_c4`, `thresholdBias_c4_gt`: Theorem 2.3
  `\label{theorem:C4}` and its proof (`C_4-Maker.tex:115-118,265-267`, `arXiv:2405.04462`; note
  that `C_4-Maker.tex:266` contains a minor citation typo referring to `(v)` instead of `(vi)`).
- `c4_nonvacuity_witness`: standing parameter choices `c < 0.16`, `δ > 1`, `c δ < 0.16`,
  `β ∈ (0.6, 1 - √(cδ))` (`C_4-Maker.tex:120`, `arXiv:2405.04462`).
-/

public section

namespace Papers.arxiv_2405_04462

open Combinatorics SimpleGraph

/-! ### 1. Two-Turn Endgame from an Unclaimed Active Dangerous Edge -/

/-- If there exists an unclaimed active dangerous edge `e ∈ activeDangerous n δ q M B \ M`, then
Maker forces a copy of $C_4$ in at most `2` additional turns. -/
theorem c4_two_turn_finish {n q : ℕ} {δ : ℝ} {M B : Finset (Sym2 (Fin n))}
    (hM : M ⊆ completeEdgeFinset n) {e : Sym2 (Fin n)}
    (he : e ∈ activeDangerous n δ q M B \ M) :
    BiasedMakerWins 1 q (completeEdgeFinset n) (c4WinningFamily n) 2 M B := by
  have heAct : e ∈ activeDangerous n δ q M B := (Finset.mem_sdiff.mp he).1
  have heM : e ∉ M := (Finset.mem_sdiff.mp he).2
  obtain ⟨heD, heB, hTh⟩ := mem_activeDangerous.mp heAct
  have heK : e ∈ completeEdgeFinset n := (mem_dangerousEdges.mp heD).1
  have heU : e ∈ completeEdgeFinset n \ (M ∪ B) := by
    simp only [Finset.mem_sdiff, Finset.mem_union, not_or]
    exact ⟨heK, heM, heB⟩
  have hne : (completeEdgeFinset n \ (M ∪ B)).Nonempty := ⟨e, heU⟩
  have hPsub : ({e} : Finset (Sym2 (Fin n))) ⊆ completeEdgeFinset n \ (M ∪ B) :=
    Finset.singleton_subset_iff.mpr heU
  have hPcard : ({e} : Finset (Sym2 (Fin n))).card =
      min 1 (completeEdgeFinset n \ (M ∪ B)).card := by
    have hpos : 1 ≤ (completeEdgeFinset n \ (M ∪ B)).card := Finset.card_pos.mpr hne
    simp [Nat.min_eq_left hpos]
  refine BiasedMakerWins.step {e} hPsub hPcard hne ?_
  by_cases hWin : M ∪ {e} ∈ c4WinningFamily n
  · exact BiasedMakerWinsAfterBreaker.done hWin
  · have hInsertEq : M ∪ {e} = insert e M := by
      ext x; simp
    have hThNotM : ∀ f ∈ threats M e, f ∉ M := by
      intro f hf hfM
      have hC4 : insert e M ∈ c4WinningFamily n :=
        insert_mem_c4WinningFamily_of_threat_mem hM heK heM hf hfM
      exact hWin (hInsertEq.symm ▸ hC4)
    have hThSub : threats M e \ B ⊆ completeEdgeFinset n \ ((M ∪ {e}) ∪ B) := by
      intro f hf
      have hfTh : f ∈ threats M e := (Finset.mem_sdiff.mp hf).1
      have hfB : f ∉ B := (Finset.mem_sdiff.mp hf).2
      have hfK : f ∈ completeEdgeFinset n := (mem_threats.mp hfTh).1
      have hfe : f ≠ e := (mem_threats.mp hfTh).2.1
      have hfM : f ∉ M := hThNotM f hfTh
      simp only [Finset.mem_sdiff, Finset.mem_union, Finset.mem_singleton, not_or]
      exact ⟨hfK, ⟨hfM, hfe⟩, hfB⟩
    have hThNe : (threats M e \ B).Nonempty := Finset.card_pos.mp (by omega)
    have hne' : (completeEdgeFinset n \ ((M ∪ {e}) ∪ B)).Nonempty := hThNe.mono hThSub
    refine BiasedMakerWinsAfterBreaker.step hne' fun Q hQsub hQcard ↦ ?_
    have hQle : Q.card ≤ q := by
      rw [hQcard]; exact Nat.min_le_left _ _
    have hRemNe : ((threats M e \ B) \ Q).Nonempty := by
      by_contra hEmpty
      rw [Finset.not_nonempty_iff_eq_empty, Finset.sdiff_eq_empty_iff_subset] at hEmpty
      have hLe : (threats M e \ B).card ≤ Q.card := Finset.card_le_card hEmpty
      omega
    obtain ⟨f, hf⟩ := hRemNe
    have hfThB : f ∈ threats M e \ B := (Finset.mem_sdiff.mp hf).1
    have hfQ : f ∉ Q := (Finset.mem_sdiff.mp hf).2
    have hfTh : f ∈ threats M e := (Finset.mem_sdiff.mp hfThB).1
    have hfU' : f ∈ completeEdgeFinset n \ ((M ∪ {e}) ∪ (B ∪ Q)) := by
      have hfU1 := hThSub hfThB
      simp only [Finset.mem_sdiff, Finset.mem_union, not_or] at hfU1 ⊢
      exact ⟨hfU1.1, hfU1.2.1, hfU1.2.2, hfQ⟩
    have hne'' : (completeEdgeFinset n \ ((M ∪ {e}) ∪ (B ∪ Q))).Nonempty := ⟨f, hfU'⟩
    have hPsub' : ({f} : Finset (Sym2 (Fin n))) ⊆
        completeEdgeFinset n \ ((M ∪ {e}) ∪ (B ∪ Q)) :=
      Finset.singleton_subset_iff.mpr hfU'
    have hPcard' : ({f} : Finset (Sym2 (Fin n))).card =
        min 1 (completeEdgeFinset n \ ((M ∪ {e}) ∪ (B ∪ Q))).card := by
      have hpos : 1 ≤ (completeEdgeFinset n \ ((M ∪ {e}) ∪ (B ∪ Q))).card :=
        Finset.card_pos.mpr hne''
      rw [Finset.card_singleton, Nat.min_eq_left hpos]
    refine BiasedMakerWins.step {f} hPsub' hPcard' hne'' ?_
    have hWin2 : (M ∪ {e}) ∪ {f} ∈ c4WinningFamily n := by
      have hEq : (M ∪ {e}) ∪ {f} = insert f (insert e M) := by
        ext x; simp [or_left_comm]
      rw [hEq]
      exact insert_threat_mem_c4WinningFamily hM heK heM hfTh
    exact BiasedMakerWinsAfterBreaker.done hWin2

/-! ### 2. Phase-1 Degree-Strategy Driver and Turn-Bounded $C_4$-Game Theorem -/

private lemma c4_degStrategy_aux {n q : ℕ} {δ : ℝ}
    (hBoard : (q + 1) * (n * ⌈δ * (n : ℝ) ^ ((1 : ℝ) / 3)⌉₊ / 2) < n.choose 2)
    (hEnd : ∀ M B : Finset (Sym2 (Fin n)),
      M ⊆ completeEdgeFinset n → B ⊆ completeEdgeFinset n → Disjoint M B →
      (∀ v : Fin n, (edgeSetToGraph M).degree v ≤ ⌈δ * (n : ℝ) ^ ((1 : ℝ) / 3)⌉₊) →
      B.card ≤ q * M.card →
      (∀ e ∈ completeEdgeFinset n \ (M ∪ B),
        ¬ IsDegStrategyMove n (δ * (n : ℝ) ^ ((1 : ℝ) / 3)) M B e) →
      M ∉ c4WinningFamily n → (activeDangerous n δ q M B \ M).Nonempty) :
    ∀ r : ℕ, ∀ M B : Finset (Sym2 (Fin n)),
      M ⊆ completeEdgeFinset n → B ⊆ completeEdgeFinset n → Disjoint M B →
      (∀ v : Fin n, (edgeSetToGraph M).degree v ≤ ⌈δ * (n : ℝ) ^ ((1 : ℝ) / 3)⌉₊) →
      B.card ≤ q * M.card →
      n * ⌈δ * (n : ℝ) ^ ((1 : ℝ) / 3)⌉₊ / 2 - M.card ≤ r →
      BiasedMakerWins 1 q (completeEdgeFinset n) (c4WinningFamily n) (r + 2) M B := by
  set D := ⌈δ * (n : ℝ) ^ ((1 : ℝ) / 3)⌉₊
  set d := δ * (n : ℝ) ^ ((1 : ℝ) / 3)
  intro r
  induction r with
  | zero =>
    intro M B hM hB hDisj hDeg hBcard hRem
    by_cases hWin : M ∈ c4WinningFamily n
    · exact BiasedMakerWins.done hWin
    · have hStop : ∀ e ∈ completeEdgeFinset n \ (M ∪ B), ¬ IsDegStrategyMove n d M B e := by
        intro e _ heMove
        have heU : e ∈ completeEdgeFinset n \ (M ∪ B) := (isDegStrategyMove_iff.mp heMove).1
        have heK : e ∈ completeEdgeFinset n := (Finset.mem_sdiff.mp heU).1
        have heM : e ∉ M := fun h ↦ (Finset.mem_sdiff.mp heU).2 (Finset.mem_union_left _ h)
        have hM' : insert e M ⊆ completeEdgeFinset n := Finset.insert_subset_iff.mpr ⟨heK, hM⟩
        have hDeg' : ∀ v : Fin n, (edgeSetToGraph (insert e M)).degree v ≤ D :=
          degree_insert_le_ceil hM hDeg heMove
        have hCard' : (insert e M).card ≤ n * D / 2 :=
          card_le_mul_div_two_of_forall_degree_le hM' hDeg'
        rw [Finset.card_insert_of_notMem heM] at hCard'
        omega
      obtain ⟨e, he⟩ := hEnd M B hM hB hDisj hDeg hBcard hStop hWin
      exact c4_two_turn_finish hM he
  | succ r ih =>
    intro M B hM hB hDisj hDeg hBcard hRem
    by_cases hWin : M ∈ c4WinningFamily n
    · exact BiasedMakerWins.done hWin
    · by_cases hMove : ∃ e ∈ completeEdgeFinset n \ (M ∪ B), IsDegStrategyMove n d M B e
      · obtain ⟨e, heU, heMove⟩ := hMove
        have heK : e ∈ completeEdgeFinset n := (Finset.mem_sdiff.mp heU).1
        have heM : e ∉ M := fun h ↦ (Finset.mem_sdiff.mp heU).2 (Finset.mem_union_left _ h)
        have heB : e ∉ B := fun h ↦ (Finset.mem_sdiff.mp heU).2 (Finset.mem_union_right _ h)
        have hne : (completeEdgeFinset n \ (M ∪ B)).Nonempty := ⟨e, heU⟩
        have hPsub : ({e} : Finset (Sym2 (Fin n))) ⊆ completeEdgeFinset n \ (M ∪ B) :=
          Finset.singleton_subset_iff.mpr heU
        have hPcard : ({e} : Finset (Sym2 (Fin n))).card =
            min 1 (completeEdgeFinset n \ (M ∪ B)).card := by
          have hpos : 1 ≤ (completeEdgeFinset n \ (M ∪ B)).card := Finset.card_pos.mpr hne
          rw [Finset.card_singleton, Nat.min_eq_left hpos]
        refine BiasedMakerWins.step {e} hPsub hPcard hne ?_
        have hInsertEq : M ∪ {e} = insert e M := by ext x; simp
        have hM' : M ∪ {e} ⊆ completeEdgeFinset n := by
          rw [hInsertEq]; exact Finset.insert_subset_iff.mpr ⟨heK, hM⟩
        have hDeg' : ∀ v : Fin n, (edgeSetToGraph (M ∪ {e})).degree v ≤ D := by
          rw [hInsertEq]; exact degree_insert_le_ceil hM hDeg heMove
        have hCardM' : (M ∪ {e}).card = M.card + 1 := by
          rw [hInsertEq, Finset.card_insert_of_notMem heM]
        have hM'Le : (M ∪ {e}).card ≤ n * D / 2 :=
          card_le_mul_div_two_of_forall_degree_le hM' hDeg'
        have hUsedLt : ((M ∪ {e}) ∪ B).card < (completeEdgeFinset n).card := by
          calc ((M ∪ {e}) ∪ B).card
              ≤ (M ∪ {e}).card + B.card := Finset.card_union_le _ _
            _ ≤ (M.card + 1) + q * M.card := by rw [hCardM']; omega
            _ ≤ (q + 1) * (M.card + 1) := by nlinarith
            _ ≤ (q + 1) * (n * D / 2) := Nat.mul_le_mul_left _ (hCardM' ▸ hM'Le)
            _ < n.choose 2 := hBoard
            _ = (completeEdgeFinset n).card := (card_completeEdgeFinset n).symm
        have hne' : (completeEdgeFinset n \ ((M ∪ {e}) ∪ B)).Nonempty := by
          by_contra hEmpty
          rw [Finset.not_nonempty_iff_eq_empty, Finset.sdiff_eq_empty_iff_subset] at hEmpty
          exact absurd (Finset.card_le_card hEmpty) (not_le_of_gt hUsedLt)
        refine BiasedMakerWinsAfterBreaker.step hne' fun Q hQsub hQcard ↦ ?_
        have hQle : Q.card ≤ q := by rw [hQcard]; exact Nat.min_le_left _ _
        have hB' : B ∪ Q ⊆ completeEdgeFinset n :=
          Finset.union_subset hB (hQsub.trans Finset.sdiff_subset)
        have hDisj' : Disjoint (M ∪ {e}) (B ∪ Q) := by
          rw [Finset.disjoint_left]
          intro x hxM' hxB'
          rcases Finset.mem_union.mp hxB' with hxB | hxQ
          · rcases Finset.mem_union.mp hxM' with hxM | hxE
            · exact Finset.disjoint_left.mp hDisj hxM hxB
            · exact heB (Finset.mem_singleton.mp hxE ▸ hxB)
          · exact (Finset.mem_sdiff.mp (hQsub hxQ)).2 (Finset.mem_union_left _ hxM')
        have hBcard' : (B ∪ Q).card ≤ q * (M ∪ {e}).card := by
          calc (B ∪ Q).card ≤ B.card + Q.card := Finset.card_union_le _ _
            _ ≤ q * M.card + q := Nat.add_le_add hBcard hQle
            _ = q * (M.card + 1) := by ring
            _ = q * (M ∪ {e}).card := by rw [hCardM']
        have hRem' : n * D / 2 - (M ∪ {e}).card ≤ r := by
          rw [hCardM']; omega
        exact ih (M ∪ {e}) (B ∪ Q) hM' hB' hDisj' hDeg' hBcard' hRem'
      · push Not at hMove
        obtain ⟨e, he⟩ := hEnd M B hM hB hDisj hDeg hBcard hMove hWin
        exact (c4_two_turn_finish hM he).mono_k (Nat.le_add_left 2 (r + 1))

private lemma eventually_board_slack {c δ : ℝ} (hc0 : 0 < c) (hδ : 1 < δ)
    (hcδ : c * δ < (16 : ℝ) / 100) :
    ∃ N : ℕ, ∀ n : ℕ, N ≤ n → ∀ q : ℕ, (q : ℝ) ≤ c * (n : ℝ) ^ ((2 : ℝ) / 3) →
      (q + 1) * (n * ⌈δ * (n : ℝ) ^ ((1 : ℝ) / 3)⌉₊ / 2) < n.choose 2 := by
  have h1 : Filter.Tendsto (fun n : ℕ ↦ (n : ℝ) ^ (-(1 : ℝ) / 3)) Filter.atTop (nhds 0) := by
    simpa [Function.comp_def, neg_div] using
      (tendsto_rpow_neg_atTop (by positivity : (0 : ℝ) < (1 : ℝ) / 3)).comp
        tendsto_natCast_atTop_atTop
  have h2 : Filter.Tendsto (fun n : ℕ ↦ (n : ℝ) ^ (-(2 : ℝ) / 3)) Filter.atTop (nhds 0) := by
    simpa [Function.comp_def, neg_div] using
      (tendsto_rpow_neg_atTop (by positivity : (0 : ℝ) < (2 : ℝ) / 3)).comp
        tendsto_natCast_atTop_atTop
  have h3 : Filter.Tendsto (fun n : ℕ ↦ (n : ℝ)⁻¹) Filter.atTop (nhds 0) :=
    tendsto_inv_atTop_zero.comp tendsto_natCast_atTop_atTop
  have hComb : Filter.Tendsto
      (fun n : ℕ ↦ (c * δ / 2) + (c / 2) * (n : ℝ) ^ (-(1 : ℝ) / 3) +
        (δ / 2) * (n : ℝ) ^ (-(2 : ℝ) / 3) + (n : ℝ)⁻¹)
      Filter.atTop (nhds (c * δ / 2)) := by
    have hA := (h1.const_mul (c / 2)).const_add (c * δ / 2)
    have hB := hA.add (h2.const_mul (δ / 2))
    have hC := hB.add h3
    simpa using hC
  have hEv : ∀ᶠ n : ℕ in Filter.atTop,
      (c * δ / 2) + (c / 2) * (n : ℝ) ^ (-(1 : ℝ) / 3) +
        (δ / 2) * (n : ℝ) ^ (-(2 : ℝ) / 3) + (n : ℝ)⁻¹ < (1 : ℝ) / 2 :=
    hComb.eventually (gt_mem_nhds (by linarith))
  obtain ⟨N₀, hN₀⟩ := Filter.eventually_atTop.mp hEv
  refine ⟨max N₀ 2, fun n hn q hq ↦ ?_⟩
  have hnN₀ : N₀ ≤ n := le_trans (le_max_left _ _) hn
  have hn2 : 2 ≤ n := le_trans (le_max_right _ _) hn
  have hnPos : (0 : ℝ) < (n : ℝ) := by positivity
  have hBound := hN₀ n hnN₀
  have hD : (⌈δ * (n : ℝ) ^ ((1 : ℝ) / 3)⌉₊ : ℝ) ≤ δ * (n : ℝ) ^ ((1 : ℝ) / 3) + 1 :=
    (Nat.ceil_lt_add_one (by positivity)).le
  have hDiv : ((n * ⌈δ * (n : ℝ) ^ ((1 : ℝ) / 3)⌉₊ / 2 : ℕ) : ℝ) ≤
      (n : ℝ) * (δ * (n : ℝ) ^ ((1 : ℝ) / 3) + 1) / 2 := by
    have hNat : 2 * (n * ⌈δ * (n : ℝ) ^ ((1 : ℝ) / 3)⌉₊ / 2) ≤
        n * ⌈δ * (n : ℝ) ^ ((1 : ℝ) / 3)⌉₊ := Nat.mul_div_le _ 2
    have hCast : (2 : ℝ) * ((n * ⌈δ * (n : ℝ) ^ ((1 : ℝ) / 3)⌉₊ / 2 : ℕ) : ℝ) ≤
        (n : ℝ) * (⌈δ * (n : ℝ) ^ ((1 : ℝ) / 3)⌉₊ : ℝ) := by exact_mod_cast hNat
    nlinarith
  have hPow1 : (n : ℝ) ^ ((2 : ℝ) / 3) * (n : ℝ) ^ ((1 : ℝ) / 3) = (n : ℝ) := by
    rw [← Real.rpow_add hnPos]; norm_num
  have hPow2 : (n : ℝ) ^ ((2 : ℝ) / 3) = (n : ℝ) * (n : ℝ) ^ (-(1 : ℝ) / 3) := by
    calc (n : ℝ) ^ ((2 : ℝ) / 3)
        = (n : ℝ) ^ ((1 : ℝ) + (-(1 : ℝ) / 3)) := by norm_num
      _ = (n : ℝ) ^ (1 : ℝ) * (n : ℝ) ^ (-(1 : ℝ) / 3) := Real.rpow_add hnPos _ _
      _ = (n : ℝ) * (n : ℝ) ^ (-(1 : ℝ) / 3) := by rw [Real.rpow_one]
  have hPow3 : (n : ℝ) ^ ((1 : ℝ) / 3) = (n : ℝ) * (n : ℝ) ^ (-(2 : ℝ) / 3) := by
    calc (n : ℝ) ^ ((1 : ℝ) / 3)
        = (n : ℝ) ^ ((1 : ℝ) + (-(2 : ℝ) / 3)) := by norm_num
      _ = (n : ℝ) ^ (1 : ℝ) * (n : ℝ) ^ (-(2 : ℝ) / 3) := Real.rpow_add hnPos _ _
      _ = (n : ℝ) * (n : ℝ) ^ (-(2 : ℝ) / 3) := by rw [Real.rpow_one]
  have hLHS : (((q + 1) * (n * ⌈δ * (n : ℝ) ^ ((1 : ℝ) / 3)⌉₊ / 2) : ℕ) : ℝ) ≤
      (c * (n : ℝ) ^ ((2 : ℝ) / 3) + 1) * ((n : ℝ) * (δ * (n : ℝ) ^ ((1 : ℝ) / 3) + 1) / 2) := by
    push_cast
    exact mul_le_mul (by linarith) hDiv (by positivity) (by positivity)
  have hChoose : ((n.choose 2 : ℕ) : ℝ) = (n : ℝ) * ((n : ℝ) - 1) / 2 := by
    rw [Nat.choose_two_right]
    have hEven : 2 ∣ n * (n - 1) := Nat.even_mul_pred_self n |>.two_dvd
    have hCast : ((n * (n - 1) / 2 : ℕ) : ℝ) = ((n * (n - 1) : ℕ) : ℝ) / 2 :=
      Nat.cast_div hEven (by norm_num)
    rw [hCast, Nat.cast_mul, Nat.cast_sub (by omega : 1 ≤ n), Nat.cast_one]
  have hRhs : (c * (n : ℝ) ^ ((2 : ℝ) / 3) + 1) *
      ((n : ℝ) * (δ * (n : ℝ) ^ ((1 : ℝ) / 3) + 1) / 2) < (n : ℝ) * ((n : ℝ) - 1) / 2 := by
    have hExp : (c * (n : ℝ) ^ ((2 : ℝ) / 3) + 1) *
        ((n : ℝ) * (δ * (n : ℝ) ^ ((1 : ℝ) / 3) + 1) / 2) =
        ((c * δ / 2) + (c / 2) * (n : ℝ) ^ (-(1 : ℝ) / 3) +
          (δ / 2) * (n : ℝ) ^ (-(2 : ℝ) / 3) + (1 / 2) * (n : ℝ)⁻¹) * (n : ℝ) ^ 2 := by
      have hInv : (n : ℝ)⁻¹ * (n : ℝ) ^ 2 = (n : ℝ) := by field_simp [hnPos.ne']
      calc (c * (n : ℝ) ^ ((2 : ℝ) / 3) + 1) *
            ((n : ℝ) * (δ * (n : ℝ) ^ ((1 : ℝ) / 3) + 1) / 2)
          = (c * δ / 2) * (n : ℝ) * ((n : ℝ) ^ ((2 : ℝ) / 3) * (n : ℝ) ^ ((1 : ℝ) / 3)) +
            (c / 2) * (n : ℝ) * (n : ℝ) ^ ((2 : ℝ) / 3) +
            (δ / 2) * (n : ℝ) * (n : ℝ) ^ ((1 : ℝ) / 3) + (1 / 2) * (n : ℝ) := by ring
        _ = (c * δ / 2) * (n : ℝ) ^ 2 +
            (c / 2) * (n : ℝ) ^ (-(1 : ℝ) / 3) * (n : ℝ) ^ 2 +
            (δ / 2) * (n : ℝ) ^ (-(2 : ℝ) / 3) * (n : ℝ) ^ 2 +
            (1 / 2) * ((n : ℝ)⁻¹ * (n : ℝ) ^ 2) := by
          rw [hPow1, hPow2, hPow3, hInv]; ring
        _ = ((c * δ / 2) + (c / 2) * (n : ℝ) ^ (-(1 : ℝ) / 3) +
              (δ / 2) * (n : ℝ) ^ (-(2 : ℝ) / 3) + (1 / 2) * (n : ℝ)⁻¹) * (n : ℝ) ^ 2 := by ring
    have hTarget : (n : ℝ) * ((n : ℝ) - 1) / 2 =
        ((1 : ℝ) / 2 - (1 / 2) * (n : ℝ)⁻¹) * (n : ℝ) ^ 2 := by
      field_simp [hnPos.ne']
    rw [hExp, hTarget]
    refine mul_lt_mul_of_pos_right ?_ (sq_pos_of_pos hnPos)
    linarith
  have hLtReal : (((q + 1) * (n * ⌈δ * (n : ℝ) ^ ((1 : ℝ) / 3)⌉₊ / 2) : ℕ) : ℝ) <
      ((n.choose 2 : ℕ) : ℝ) := by
    rw [hChoose]
    exact lt_of_le_of_lt hLHS hRhs
  exact_mod_cast hLtReal

/-- Turn-bounded $C_4$-game win for fixed valid parameters `c, δ, β`: Maker plays the
`δ * n^(1/3)`-degree strategy and then needs at most `2` additional turns to complete a $C_4$. -/
theorem theorem_c4_turns {c δ β : ℝ} (hc0 : 0 < c) (hδ : 1 < δ)
    (hcδ : c * δ < (16 : ℝ) / 100) (hβ0 : (6 : ℝ) / 10 < β)
    (hβ1 : β < 1 - Real.sqrt (c * δ)) :
    ∃ N : ℕ, ∀ n : ℕ, N ≤ n → ∀ q : ℕ, (q : ℝ) ≤ c * (n : ℝ) ^ ((2 : ℝ) / 3) →
      BiasedMakerWins 1 q (completeEdgeFinset n) (c4WinningFamily n)
        (n * ⌈δ * (n : ℝ) ^ ((1 : ℝ) / 3)⌉₊ / 2 + 2) ∅ ∅ := by
  obtain ⟨N₁, hN₁⟩ := lemma_dangerous_edges hc0 hδ hcδ hβ0 hβ1
  obtain ⟨N₂, hN₂⟩ := eventually_board_slack hc0 hδ hcδ
  refine ⟨max N₁ N₂, fun n hn q hq ↦ ?_⟩
  have hBoard := hN₂ n (le_trans (le_max_right _ _) hn) q hq
  have hEnd : ∀ M B : Finset (Sym2 (Fin n)),
      M ⊆ completeEdgeFinset n → B ⊆ completeEdgeFinset n → Disjoint M B →
      (∀ v : Fin n, (edgeSetToGraph M).degree v ≤ ⌈δ * (n : ℝ) ^ ((1 : ℝ) / 3)⌉₊) →
      B.card ≤ q * M.card →
      (∀ e ∈ completeEdgeFinset n \ (M ∪ B),
        ¬ IsDegStrategyMove n (δ * (n : ℝ) ^ ((1 : ℝ) / 3)) M B e) →
      M ∉ c4WinningFamily n → (activeDangerous n δ q M B \ M).Nonempty := by
    intro M B hM hB hDisj hDeg hBcard hStop hFree
    exact (hN₁ n (le_trans (le_max_left _ _) hn) q hq M B hM hB hDisj hDeg hBcard hStop
      hFree).2.2.2.2.2
  have hDeg0 : ∀ v : Fin n, (edgeSetToGraph (∅ : Finset (Sym2 (Fin n)))).degree v ≤
      ⌈δ * (n : ℝ) ^ ((1 : ℝ) / 3)⌉₊ := by
    intro v
    have hZero : (edgeSetToGraph (∅ : Finset (Sym2 (Fin n)))).degree v = 0 := by
      rw [← SimpleGraph.card_neighborFinset_eq_degree, Finset.card_eq_zero]
      ext w; simp
    omega
  exact c4_degStrategy_aux hBoard hEnd (n * ⌈δ * (n : ℝ) ^ ((1 : ℝ) / 3)⌉₊ / 2) ∅ ∅
    (Finset.empty_subset _) (Finset.empty_subset _) (Finset.disjoint_empty_left _) hDeg0 (by simp)
    (by simp)

/-! ### 3. Main Theorem 2.3 and Threshold-Bias Corollary -/

/-- For every $c < 0.16$, sufficiently large $n \in \mathbb{N}$, and every bias $q \in \mathbb{N}$
satisfying $q \le c n^{2/3}$, Maker has a winning strategy in the $(1, q)$-biased Maker-Breaker
$C_4$-game on $K_n$. -/
theorem theorem_c4 {c : ℝ} (hc : c < (16 : ℝ) / 100) :
    ∃ N : ℕ, ∀ n : ℕ, N ≤ n → ∀ q : ℕ, (q : ℝ) ≤ c * (n : ℝ) ^ ((2 : ℝ) / 3) →
      MakerWinsBiased 1 q (completeEdgeFinset n) (c4WinningFamily n) := by
  let c' : ℝ := max c ((8 : ℝ) / 100)
  have hc'0 : 0 < c' := lt_of_lt_of_le (by norm_num) (le_max_right _ _)
  have hc'lt : c' < (16 : ℝ) / 100 := max_lt hc (by norm_num)
  let δ : ℝ := 1 + ((16 : ℝ) / 100 - c') / (2 * c')
  have hδ : 1 < δ := by
    have : 0 < ((16 : ℝ) / 100 - c') / (2 * c') := div_pos (by linarith) (by linarith)
    dsimp [δ]; linarith
  have hcδ : c' * δ < (16 : ℝ) / 100 := by
    have hEq : c' * δ = (c' + (16 : ℝ) / 100) / 2 := by
      dsimp [δ]; field_simp [hc'0.ne']; ring
    linarith
  have hSqrt : Real.sqrt (c' * δ) < (4 : ℝ) / 10 := by
    have hSq : c' * δ < ((4 : ℝ) / 10) ^ 2 := by linarith
    rw [Real.sqrt_lt' (by norm_num)]
    exact hSq
  let β : ℝ := ((6 : ℝ) / 10 + (1 - Real.sqrt (c' * δ))) / 2
  have hβ0 : (6 : ℝ) / 10 < β := by dsimp [β]; linarith
  have hβ1 : β < 1 - Real.sqrt (c' * δ) := by dsimp [β]; linarith
  obtain ⟨N, hN⟩ := theorem_c4_turns hc'0 hδ hcδ hβ0 hβ1
  refine ⟨N, fun n hn q hq ↦ ?_⟩
  have hq' : (q : ℝ) ≤ c' * (n : ℝ) ^ ((2 : ℝ) / 3) :=
    hq.trans (mul_le_mul_of_nonneg_right (le_max_left _ _) (by positivity))
  exact ⟨n * ⌈δ * (n : ℝ) ^ ((1 : ℝ) / 3)⌉₊ / 2 + 2, hN n hn q hq'⟩

/-- Threshold-bias formulation of the Maker-Breaker $C_4$-game win: for every $c < 0.16$ and
sufficiently large $n$, every positive integer bias $1 \le q \le c n^{2/3}$ lies strictly below
the threshold bias of the Maker-Breaker $C_4$-game on $K_n$. -/
theorem thresholdBias_c4_gt {c : ℝ} (hc : c < (16 : ℝ) / 100) :
    ∃ N : ℕ, ∀ n : ℕ, N ≤ n → ∀ q : ℕ, 1 ≤ q → (q : ℝ) ≤ c * (n : ℝ) ^ ((2 : ℝ) / 3) →
      (q : ℕ∞) < thresholdBias (completeEdgeFinset n) (c4WinningFamily n) := by
  obtain ⟨N, hN⟩ := theorem_c4 hc
  refine ⟨N, fun n hn q hq1 hq ↦ ?_⟩
  exact (lt_thresholdBias_iff (isUpperSet_c4WinningFamily n) hq1).mpr (hN n hn q hq)

/-! ### 4. Joint Non-Vacuity Witness -/

/-- Explicit joint non-vacuity witness for the standing parameters of the dangerous-edge and
$C_4$-game theorems: `c = 0.15`, `δ = 1.03`, `β = 0.605` jointly satisfy all standing hypotheses,
and for sufficiently large `n` the positive integer bias `q = ⌊0.15 * n^(2/3)⌋₊ ≥ 1` is won by
Maker. -/
theorem c4_nonvacuity_witness :
    let c : ℝ := (15 : ℝ) / 100
    let δ : ℝ := (103 : ℝ) / 100
    let β : ℝ := (605 : ℝ) / 1000
    0 < c ∧ 1 < δ ∧ c * δ < (16 : ℝ) / 100 ∧ (6 : ℝ) / 10 < β ∧ β < 1 - Real.sqrt (c * δ) ∧
      ∃ N : ℕ, ∀ n : ℕ, N ≤ n →
        1 ≤ ⌊c * (n : ℝ) ^ ((2 : ℝ) / 3)⌋₊ ∧
          MakerWinsBiased 1 ⌊c * (n : ℝ) ^ ((2 : ℝ) / 3)⌋₊
            (completeEdgeFinset n) (c4WinningFamily n) := by
  dsimp only
  have hc0 : (0 : ℝ) < (15 : ℝ) / 100 := by norm_num
  have hδ : (1 : ℝ) < (103 : ℝ) / 100 := by norm_num
  have hcδ : ((15 : ℝ) / 100) * ((103 : ℝ) / 100) < (16 : ℝ) / 100 := by norm_num
  have hβ0 : (6 : ℝ) / 10 < (605 : ℝ) / 1000 := by norm_num
  have hβ1 : (605 : ℝ) / 1000 < 1 - Real.sqrt (((15 : ℝ) / 100) * ((103 : ℝ) / 100)) := by
    have hSq : ((15 : ℝ) / 100) * ((103 : ℝ) / 100) < ((395 : ℝ) / 1000) ^ 2 := by norm_num
    have hRt : Real.sqrt (((15 : ℝ) / 100) * ((103 : ℝ) / 100)) < (395 : ℝ) / 1000 :=
      (Real.sqrt_lt' (by norm_num)).mpr hSq
    linarith
  refine ⟨hc0, hδ, hcδ, hβ0, hβ1, ?_⟩
  obtain ⟨N₀, hN₀⟩ := theorem_c4 (c := (15 : ℝ) / 100) (by norm_num)
  refine ⟨max N₀ 27, fun n hn ↦ ?_⟩
  have hn27 : (27 : ℝ) ≤ (n : ℝ) := by exact_mod_cast le_trans (le_max_right _ _) hn
  have hCube : (9 : ℝ) ≤ (n : ℝ) ^ ((2 : ℝ) / 3) := by
    have h27 : (27 : ℝ) ^ ((2 : ℝ) / 3) = 9 := by
      have : (27 : ℝ) = (3 : ℝ) ^ (3 : ℝ) := by norm_num
      rw [this, ← Real.rpow_mul (by norm_num)]
      norm_num
    calc (9 : ℝ) = (27 : ℝ) ^ ((2 : ℝ) / 3) := h27.symm
      _ ≤ (n : ℝ) ^ ((2 : ℝ) / 3) := Real.rpow_le_rpow (by norm_num) hn27 (by norm_num)
  have hGe1 : ((1 : ℕ) : ℝ) ≤ ((15 : ℝ) / 100) * (n : ℝ) ^ ((2 : ℝ) / 3) := by
    norm_num; linarith
  refine ⟨Nat.le_floor hGe1, hN₀ n (le_trans (le_max_left _ _) hn) _ (Nat.floor_le (by positivity))⟩

end Papers.arxiv_2405_04462
