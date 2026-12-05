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

public import Papers.arxiv_2405_04462.Defs
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Partial Minimum Degree Game Analysis

Formalization of Maker's $d$-degree strategy for the $(\beta, d)$-partial minimum degree game on
$K_n$ from Sowa and Srivastav, *A Constructive Winning Maker Strategy in the Maker-Breaker
$C_4$-Game* (`arXiv:2405.04462`), under standard Lean axioms.

## Main results

- `card_le_subset_mul_div_two`, `card_le_mul_div_two_of_forall_degree_le`,
  `degree_insert_le_ceil`: handshaking and degree-ceiling bounds for the $d$-degree strategy.
- `pmd_stopping_state_win_on`, `pmd_stopping_state_win`: stopping-state counting lemmas showing
  that if no legal $d$-degree move remains on $V_0$ (or on all of $K_n$) and Breaker has claimed
  strictly fewer than the threshold number of edges, then Maker has already won.
- `biasedMakerWins_of_degStrategy_on`: inductive execution of the $d$-degree strategy on a vertex
  subset $V_0$ within `V₀.card * ⌈d⌉₊ / 2` Maker turns.
- `theorem_pmd_game_unrestricted`, `theorem_pmd_game`: Maker's asymptotic winning strategy for
  the $(\beta, \delta n^{1-\alpha})$-partial minimum degree game, both unrestricted on $V(K_n)$
  and sharpened to $\lfloor (\delta / 2) n^{2-\alpha} \rfloor$ turns via a vertex subset of size
  $\lfloor \gamma n \rfloor$.
- `degStrategy_pigeonhole_counterexample`: explicit counterexample on $K_4$ showing that for
  non-integer $d$, the unrestricted $d$-degree strategy can exceed $dn / 2$ moves without winning
  or stopping.

## Source correspondence

- `theorem_pmd_game`, `theorem_pmd_game_unrestricted`, `pmd_stopping_state_win_on`,
  `pmd_stopping_state_win`, `biasedMakerWins_of_degStrategy_on`,
  `degStrategy_pigeonhole_counterexample`: Theorem 2.2 `\label{theorem:pmd-game}`
  (`C_4-Maker.tex:93-110`, `arXiv:2405.04462`).

## Formalization Notes

In the proof of Theorem 2.2 (`C_4-Maker.tex:100-101`), the pigeonhole inequality at line 100
holds literally (more than $(\delta / 2) n^{2-\alpha}$ Maker edges force some vertex to have
degree strictly greater than $\delta n^{1-\alpha}$), but the deduction at line 101 fails when
$d = \delta n^{1-\alpha} \notin \mathbb{Z}$: a vertex can reach integer degree $\lceil d \rceil$
and the unrestricted strategy can exceed $dn / 2$ turns before winning or stopping
(`degStrategy_pigeonhole_counterexample`). The unrestricted strategy still wins within
$\lfloor n \lceil d \rceil / 2 \rfloor$ turns (`theorem_pmd_game_unrestricted`), and restricting
moves to a subset $V_0$ of size $\lfloor \gamma n \rfloor$ recovers the exact
$\lfloor (\delta / 2) n^{2-\alpha} \rfloor$ turn bound (`theorem_pmd_game`).
-/

public section

namespace Papers.arxiv_2405_04462

open SimpleGraph

/-! ### 1. Degree-Bound and Handshaking Helpers -/

/-- If every edge of `M` has both endpoints in `V₀` and every vertex in `V₀` has `M`-degree at
most `D`, then `M.card ≤ V₀.card * D / 2`. -/
theorem card_le_subset_mul_div_two {n D : ℕ} {V₀ : Finset (Fin n)} {M : Finset (Sym2 (Fin n))}
    (hM : M ⊆ completeEdgeFinset n) (hSupp : ∀ e ∈ M, ∀ v ∈ e, v ∈ V₀)
    (hDeg : ∀ v ∈ V₀, (edgeSetToGraph M).degree v ≤ D) :
    M.card ≤ V₀.card * D / 2 := by
  have hZero : ∀ v : Fin n, v ∉ V₀ → (edgeSetToGraph M).degree v = 0 := by
    intro v hv
    rw [← SimpleGraph.card_neighborFinset_eq_degree, Finset.card_eq_zero,
      Finset.eq_empty_iff_forall_notMem]
    intro w hw
    rw [SimpleGraph.mem_neighborFinset, edgeSetToGraph_adj_iff_mem hM] at hw
    exact hv (hSupp s(v, w) hw v (Sym2.mem_mk_left v w))
  have hSum : ∑ v : Fin n, (edgeSetToGraph M).degree v =
      ∑ v ∈ V₀, (edgeSetToGraph M).degree v := by
    symm
    exact Finset.sum_subset (Finset.subset_univ V₀) (fun v _ hv ↦ hZero v hv)
  have hLe : 2 * M.card ≤ V₀.card * D := by
    calc
      2 * M.card = ∑ v : Fin n, (edgeSetToGraph M).degree v :=
        (sum_degrees_edgeSetToGraph hM).symm
      _ = ∑ v ∈ V₀, (edgeSetToGraph M).degree v := hSum
      _ ≤ ∑ _v ∈ V₀, D := Finset.sum_le_sum hDeg
      _ = V₀.card * D := by simp
  omega

/-- If every vertex of `K_n` has `M`-degree at most `D`, then `M.card ≤ n * D / 2`. -/
theorem card_le_mul_div_two_of_forall_degree_le {n D : ℕ} {M : Finset (Sym2 (Fin n))}
    (hM : M ⊆ completeEdgeFinset n) (hDeg : ∀ v : Fin n, (edgeSetToGraph M).degree v ≤ D) :
    M.card ≤ n * D / 2 := by
  have h := card_le_subset_mul_div_two (V₀ := Finset.univ) hM
    (fun _ _ _ _ ↦ Finset.mem_univ _) (fun v _ ↦ hDeg v)
  simpa using h

/-- Playing a legal `d`-degree strategy move preserves the upper bound `⌈d⌉₊` on all vertex
degrees. -/
theorem degree_insert_le_ceil {n : ℕ} {d : ℝ} {M B : Finset (Sym2 (Fin n))} {e : Sym2 (Fin n)}
    (hM : M ⊆ completeEdgeFinset n) (hDeg : ∀ v : Fin n, (edgeSetToGraph M).degree v ≤ ⌈d⌉₊)
    (he : IsDegStrategyMove n d M B e) (v : Fin n) :
    (edgeSetToGraph (insert e M)).degree v ≤ ⌈d⌉₊ := by
  rw [isDegStrategyMove_iff] at he
  rcases he with ⟨heSdiff, heDeg⟩
  rw [Finset.mem_sdiff, Finset.mem_union, not_or] at heSdiff
  rw [degree_edgeSetToGraph_insert hM heSdiff.1 heSdiff.2.1 v]
  by_cases hv : v ∈ e
  · simp only [hv, ↓reduceIte]
    have hlt : ((edgeSetToGraph M).degree v : ℝ) < (⌈d⌉₊ : ℝ) :=
      lt_of_lt_of_le (heDeg v hv) (Nat.le_ceil d)
    have hltNat : (edgeSetToGraph M).degree v < ⌈d⌉₊ := Nat.cast_lt.mp hlt
    omega
  · simp only [hv, ↓reduceIte, Nat.add_zero]
    exact hDeg v

/-! ### 2. Stopping-State Counting Lemmas -/

/-- Stopping-state counting lemma on a vertex subset `V₀`: if no unclaimed edge inside `V₀` is a
legal `d`-degree strategy move and Breaker's edge count is strictly below the threshold
`((|V₀| - β n) / 2) * (|V₀| - β n - 1 - d)`, then Maker has already won the partial minimum degree
game. -/
theorem pmd_stopping_state_win_on {n : ℕ} {β d : ℝ} {V₀ : Finset (Fin n)}
    {M B : Finset (Sym2 (Fin n))} (hM : M ⊆ completeEdgeFinset n)
    (hB : B ⊆ completeEdgeFinset n)
    (hStop : ∀ e ∈ completeEdgeFinset n \ (M ∪ B), (∀ v ∈ e, v ∈ V₀) →
      ¬ IsDegStrategyMove n d M B e)
    (hBbound : (B.card : ℝ) <
      (((V₀.card : ℝ) - β * (n : ℝ)) / 2) * ((V₀.card : ℝ) - β * (n : ℝ) - 1 - d))
    (hV₀ : β * (n : ℝ) ≤ (V₀.card : ℝ)) :
    M ∈ partialMinDegFamily n β d := by
  classical
  by_contra hNotWin
  let X : Finset (Fin n) := V₀.filter (fun v ↦ d ≤ ((edgeSetToGraph M).degree v : ℝ))
  let Y : Finset (Fin n) := V₀ \ X
  have hXlt : (X.card : ℝ) < β * (n : ℝ) := by
    by_contra hXge
    push Not at hXge
    exact hNotWin (mem_partialMinDegFamily.mpr ⟨X, hXge, fun x hx ↦ (Finset.mem_filter.mp hx).2⟩)
  have hXsub : X ⊆ V₀ := Finset.filter_subset _ V₀
  have hYcard : (V₀.card : ℝ) - β * (n : ℝ) ≤ (Y.card : ℝ) := by
    have hYnat : Y.card + X.card = V₀.card := Finset.card_sdiff_add_card_eq_card hXsub
    have hYreal : (Y.card : ℝ) + (X.card : ℝ) = (V₀.card : ℝ) := by exact_mod_cast hYnat
    linarith
  have hFactorPos : 0 < (V₀.card : ℝ) - β * (n : ℝ) - 1 - d := by
    have hBnonneg : (0 : ℝ) ≤ (B.card : ℝ) := Nat.cast_nonneg B.card
    nlinarith
  have hDegB : ∀ y ∈ Y,
      (V₀.card : ℝ) - β * (n : ℝ) - 1 - d ≤ ((edgeSetToGraph B).degree y : ℝ) := by
    intro y hy
    have hyV₀ : y ∈ V₀ := (Finset.mem_sdiff.mp hy).1
    have hyNotX : y ∉ X := (Finset.mem_sdiff.mp hy).2
    have hyDegM : ((edgeSetToGraph M).degree y : ℝ) < d := by
      have hnot : ¬ (y ∈ V₀ ∧ d ≤ ((edgeSetToGraph M).degree y : ℝ)) := by
        simpa [X] using hyNotX
      exact lt_of_not_ge (fun h ↦ hnot ⟨hyV₀, h⟩)
    have hCover : V₀.erase y ⊆
        X ∪ (edgeSetToGraph M).neighborFinset y ∪ (edgeSetToGraph B).neighborFinset y := by
      intro v hv
      have hvy : v ≠ y := (Finset.mem_erase.mp hv).1
      have hvV₀ : v ∈ V₀ := (Finset.mem_erase.mp hv).2
      by_contra hvNot
      simp only [Finset.mem_union, not_or] at hvNot
      rcases hvNot with ⟨⟨hvNotX, hvNotM⟩, hvNotB⟩
      have hvDegM : ((edgeSetToGraph M).degree v : ℝ) < d := by
        have hnot : ¬ (v ∈ V₀ ∧ d ≤ ((edgeSetToGraph M).degree v : ℝ)) := by
          simpa [X] using hvNotX
        exact lt_of_not_ge (fun h ↦ hnot ⟨hvV₀, h⟩)
      have heComp : s(v, y) ∈ completeEdgeFinset n := mk_mem_completeEdgeFinset.mpr hvy
      have heNotM : s(v, y) ∉ M := by
        intro hmem
        apply hvNotM
        rw [SimpleGraph.mem_neighborFinset, edgeSetToGraph_adj_iff_mem hM, Sym2.eq_swap]
        exact hmem
      have heNotB : s(v, y) ∉ B := by
        intro hmem
        apply hvNotB
        rw [SimpleGraph.mem_neighborFinset, edgeSetToGraph_adj_iff_mem hB, Sym2.eq_swap]
        exact hmem
      have heSdiff : s(v, y) ∈ completeEdgeFinset n \ (M ∪ B) := by
        rw [Finset.mem_sdiff, Finset.mem_union]
        exact ⟨heComp, fun h ↦ h.elim heNotM heNotB⟩
      have heV₀ : ∀ u ∈ s(v, y), u ∈ V₀ := by
        intro u hu
        rw [Sym2.mem_iff] at hu
        rcases hu with rfl | rfl
        · exact hvV₀
        · exact hyV₀
      have heMove : IsDegStrategyMove n d M B s(v, y) := by
        rw [isDegStrategyMove_iff]
        refine ⟨heSdiff, fun u hu ↦ ?_⟩
        rw [Sym2.mem_iff] at hu
        rcases hu with rfl | rfl
        · exact hvDegM
        · exact hyDegM
      exact hStop s(v, y) heSdiff heV₀ heMove
    have hCardNat : V₀.card - 1 ≤
        X.card + (edgeSetToGraph M).degree y + (edgeSetToGraph B).degree y := by
      calc
        V₀.card - 1 = (V₀.erase y).card := (Finset.card_erase_of_mem hyV₀).symm
        _ ≤ (X ∪ (edgeSetToGraph M).neighborFinset y ∪
              (edgeSetToGraph B).neighborFinset y).card := Finset.card_le_card hCover
        _ ≤ (X ∪ (edgeSetToGraph M).neighborFinset y).card +
              ((edgeSetToGraph B).neighborFinset y).card := Finset.card_union_le _ _
        _ ≤ X.card + ((edgeSetToGraph M).neighborFinset y).card +
              ((edgeSetToGraph B).neighborFinset y).card := by
            gcongr
            exact Finset.card_union_le _ _
        _ = X.card + (edgeSetToGraph M).degree y + (edgeSetToGraph B).degree y := by
            simp only [SimpleGraph.card_neighborFinset_eq_degree]
    have hPosCard : 1 ≤ V₀.card := Finset.one_le_card.mpr ⟨y, hyV₀⟩
    have hCardReal : (V₀.card : ℝ) - 1 ≤
        (X.card : ℝ) + ((edgeSetToGraph M).degree y : ℝ) +
          ((edgeSetToGraph B).degree y : ℝ) := by
      have hsub : ((V₀.card - 1 : ℕ) : ℝ) = (V₀.card : ℝ) - 1 := by
        simpa using Nat.cast_sub (R := ℝ) hPosCard
      rw [← hsub]
      exact_mod_cast hCardNat
    linarith
  have hSumB : (Y.card : ℝ) * ((V₀.card : ℝ) - β * (n : ℝ) - 1 - d) ≤ 2 * (B.card : ℝ) := by
    calc
      (Y.card : ℝ) * ((V₀.card : ℝ) - β * (n : ℝ) - 1 - d)
          = ∑ _y ∈ Y, ((V₀.card : ℝ) - β * (n : ℝ) - 1 - d) := by
              rw [Finset.sum_const, nsmul_eq_mul]
      _ ≤ ∑ y ∈ Y, ((edgeSetToGraph B).degree y : ℝ) := Finset.sum_le_sum hDegB
      _ ≤ ∑ v : Fin n, ((edgeSetToGraph B).degree v : ℝ) :=
            Finset.sum_le_univ_sum_of_nonneg (fun v ↦ Nat.cast_nonneg _)
      _ = ((∑ v : Fin n, (edgeSetToGraph B).degree v : ℕ) : ℝ) := by push_cast; rfl
      _ = ((2 * B.card : ℕ) : ℝ) := by rw [sum_degrees_edgeSetToGraph hB]
      _ = 2 * (B.card : ℝ) := by push_cast; ring
  have hProd : ((V₀.card : ℝ) - β * (n : ℝ)) * ((V₀.card : ℝ) - β * (n : ℝ) - 1 - d) ≤
      (Y.card : ℝ) * ((V₀.card : ℝ) - β * (n : ℝ) - 1 - d) :=
    mul_le_mul_of_nonneg_right hYcard (le_of_lt hFactorPos)
  linarith

/-- Stopping-state counting lemma on the full vertex set of `K_n`. -/
theorem pmd_stopping_state_win {n : ℕ} {β d : ℝ} {M B : Finset (Sym2 (Fin n))}
    (hβ1 : β < 1) (hM : M ⊆ completeEdgeFinset n) (hB : B ⊆ completeEdgeFinset n)
    (hStop : ∀ e ∈ completeEdgeFinset n \ (M ∪ B), ¬ IsDegStrategyMove n d M B e)
    (hBbound : (B.card : ℝ) <
      ((1 - β) * (n : ℝ) / 2) * ((1 - β) * (n : ℝ) - 1 - d)) :
    M ∈ partialMinDegFamily n β d := by
  have hUnivCard : ((Finset.univ : Finset (Fin n)).card : ℝ) = (n : ℝ) := by simp
  have hV₀ : β * (n : ℝ) ≤ ((Finset.univ : Finset (Fin n)).card : ℝ) := by
    rw [hUnivCard]
    have hn : (0 : ℝ) ≤ (n : ℝ) := Nat.cast_nonneg n
    nlinarith
  have hBbound' : (B.card : ℝ) <
      ((((Finset.univ : Finset (Fin n)).card : ℝ) - β * (n : ℝ)) / 2) *
        (((Finset.univ : Finset (Fin n)).card : ℝ) - β * (n : ℝ) - 1 - d) := by
    rw [hUnivCard]
    convert hBbound using 2 <;> ring
  exact pmd_stopping_state_win_on hM hB (fun e he _ ↦ hStop e he) hBbound' hV₀

/-! ### 3. Inductive Execution of the $d$-Degree Strategy -/

private theorem degree_edgeSetToGraph_empty {n : ℕ} (v : Fin n) :
    (edgeSetToGraph (∅ : Finset (Sym2 (Fin n)))).degree v = 0 := by
  rw [← SimpleGraph.card_neighborFinset_eq_degree, Finset.card_eq_zero,
    Finset.eq_empty_iff_forall_notMem]
  intro w hw
  rw [SimpleGraph.mem_neighborFinset, edgeSetToGraph_adj] at hw
  exact Finset.notMem_empty _ hw.1

private theorem biasedMakerWins_of_degStrategy_on_aux {n q : ℕ} {β d : ℝ} {V₀ : Finset (Fin n)}
    (hV₀ : β * (n : ℝ) ≤ (V₀.card : ℝ))
    (hBbound : ((q * (V₀.card * ⌈d⌉₊ / 2) : ℕ) : ℝ) <
      (((V₀.card : ℝ) - β * (n : ℝ)) / 2) * ((V₀.card : ℝ) - β * (n : ℝ) - 1 - d))
    (hBoard : (q + 1) * (V₀.card * ⌈d⌉₊ / 2) < n.choose 2) :
    ∀ (r : ℕ) (M B : Finset (Sym2 (Fin n))),
      M ⊆ completeEdgeFinset n →
      B ⊆ completeEdgeFinset n →
      Disjoint M B →
      (∀ e ∈ M, ∀ v ∈ e, v ∈ V₀) →
      (∀ v : Fin n, (edgeSetToGraph M).degree v ≤ ⌈d⌉₊) →
      B.card ≤ q * M.card →
      V₀.card * ⌈d⌉₊ / 2 - M.card ≤ r →
      Combinatorics.BiasedMakerWins 1 q (completeEdgeFinset n)
        (partialMinDegFamily n β d) r M B := by
  intro r
  induction r with
  | zero =>
    intro M B hM hB _hDisj hSupp hDeg hBcard hr
    apply Combinatorics.BiasedMakerWins.done
    by_contra hNotWin
    have hMcard : M.card ≤ V₀.card * ⌈d⌉₊ / 2 :=
      card_le_subset_mul_div_two hM hSupp (fun v _ ↦ hDeg v)
    have hBboundM : (B.card : ℝ) <
        (((V₀.card : ℝ) - β * (n : ℝ)) / 2) * ((V₀.card : ℝ) - β * (n : ℝ) - 1 - d) := by
      have hBnat : B.card ≤ q * (V₀.card * ⌈d⌉₊ / 2) :=
        le_trans hBcard (Nat.mul_le_mul_left q hMcard)
      exact lt_of_le_of_lt (Nat.cast_le.mpr hBnat) hBbound
    have hExists : ∃ e ∈ completeEdgeFinset n \ (M ∪ B),
        (∀ v ∈ e, v ∈ V₀) ∧ IsDegStrategyMove n d M B e := by
      by_contra hNo
      push Not at hNo
      exact hNotWin (pmd_stopping_state_win_on hM hB hNo hBboundM hV₀)
    rcases hExists with ⟨e, heSdiff, heV₀, heMove⟩
    have heComp : e ∈ completeEdgeFinset n := (Finset.mem_sdiff.mp heSdiff).1
    have heNotM : e ∉ M := fun h ↦ (Finset.mem_sdiff.mp heSdiff).2 (Finset.mem_union_left B h)
    have hM'sub : insert e M ⊆ completeEdgeFinset n := Finset.insert_subset_iff.mpr ⟨heComp, hM⟩
    have hM'supp : ∀ e' ∈ insert e M, ∀ v ∈ e', v ∈ V₀ := by
      intro e' he' v hv
      rcases Finset.mem_insert.mp he' with rfl | hmem
      · exact heV₀ v hv
      · exact hSupp e' hmem v hv
    have hM'deg : ∀ v : Fin n, (edgeSetToGraph (insert e M)).degree v ≤ ⌈d⌉₊ :=
      degree_insert_le_ceil hM hDeg heMove
    have hM'card : (insert e M).card ≤ V₀.card * ⌈d⌉₊ / 2 :=
      card_le_subset_mul_div_two hM'sub hM'supp (fun v _ ↦ hM'deg v)
    rw [Finset.card_insert_of_notMem heNotM] at hM'card
    omega
  | succ r ih =>
    intro M B hM hB hDisj hSupp hDeg hBcard hr
    by_cases hWin : M ∈ partialMinDegFamily n β d
    · exact Combinatorics.BiasedMakerWins.done hWin
    · have hMcard : M.card ≤ V₀.card * ⌈d⌉₊ / 2 :=
        card_le_subset_mul_div_two hM hSupp (fun v _ ↦ hDeg v)
      have hBboundM : (B.card : ℝ) <
          (((V₀.card : ℝ) - β * (n : ℝ)) / 2) * ((V₀.card : ℝ) - β * (n : ℝ) - 1 - d) := by
        have hBnat : B.card ≤ q * (V₀.card * ⌈d⌉₊ / 2) :=
          le_trans hBcard (Nat.mul_le_mul_left q hMcard)
        exact lt_of_le_of_lt (Nat.cast_le.mpr hBnat) hBbound
      have hExists : ∃ e ∈ completeEdgeFinset n \ (M ∪ B),
          (∀ v ∈ e, v ∈ V₀) ∧ IsDegStrategyMove n d M B e := by
        by_contra hNo
        push Not at hNo
        exact hWin (pmd_stopping_state_win_on hM hB hNo hBboundM hV₀)
      rcases hExists with ⟨e, heSdiff, heV₀, heMove⟩
      have heComp : e ∈ completeEdgeFinset n := (Finset.mem_sdiff.mp heSdiff).1
      have heNotMB : e ∉ M ∪ B := (Finset.mem_sdiff.mp heSdiff).2
      have heNotM : e ∉ M := fun h ↦ heNotMB (Finset.mem_union_left B h)
      have heNotB : e ∉ B := fun h ↦ heNotMB (Finset.mem_union_right M h)
      have hne : (completeEdgeFinset n \ (M ∪ B)).Nonempty := ⟨e, heSdiff⟩
      have hPsub : ({e} : Finset (Sym2 (Fin n))) ⊆ completeEdgeFinset n \ (M ∪ B) :=
        Finset.singleton_subset_iff.mpr heSdiff
      have hPcard : ({e} : Finset (Sym2 (Fin n))).card =
          min 1 (completeEdgeFinset n \ (M ∪ B)).card := by
        have h1 : 1 ≤ (completeEdgeFinset n \ (M ∪ B)).card := Finset.one_le_card.mpr hne
        simp [Nat.min_eq_left h1]
      apply Combinatorics.BiasedMakerWins.step {e} hPsub hPcard hne
      have hUnionEq : M ∪ {e} = insert e M := by
        ext x
        simp
      have hM'sub : M ∪ {e} ⊆ completeEdgeFinset n := by
        rw [hUnionEq]
        exact Finset.insert_subset_iff.mpr ⟨heComp, hM⟩
      have hM'supp : ∀ e' ∈ M ∪ {e}, ∀ v ∈ e', v ∈ V₀ := by
        rw [hUnionEq]
        intro e' he' v hv
        rcases Finset.mem_insert.mp he' with rfl | hmem
        · exact heV₀ v hv
        · exact hSupp e' hmem v hv
      have hM'deg : ∀ v : Fin n, (edgeSetToGraph (M ∪ {e})).degree v ≤ ⌈d⌉₊ := by
        rw [hUnionEq]
        exact degree_insert_le_ceil hM hDeg heMove
      have hM'cardEq : (M ∪ {e}).card = M.card + 1 := by
        rw [hUnionEq, Finset.card_insert_of_notMem heNotM]
      have hM'cardLe : (M ∪ {e}).card ≤ V₀.card * ⌈d⌉₊ / 2 :=
        card_le_subset_mul_div_two hM'sub hM'supp (fun v _ ↦ hM'deg v)
      have hM'DisjB : Disjoint (M ∪ {e}) B := by
        rw [hUnionEq]
        exact Finset.disjoint_insert_left.mpr ⟨heNotB, hDisj⟩
      have hne' : (completeEdgeFinset n \ ((M ∪ {e}) ∪ B)).Nonempty := by
        rw [Finset.sdiff_nonempty]
        intro hSub
        have hCardLe : (completeEdgeFinset n).card ≤ ((M ∪ {e}) ∪ B).card :=
          Finset.card_le_card hSub
        have hUnionCard : ((M ∪ {e}) ∪ B).card ≤ (M ∪ {e}).card + B.card :=
          Finset.card_union_le _ _
        have hBboundNat : B.card ≤ q * (V₀.card * ⌈d⌉₊ / 2) :=
          le_trans hBcard (Nat.mul_le_mul_left q hMcard)
        rw [card_completeEdgeFinset] at hCardLe
        have hTot : (M ∪ {e}).card + B.card ≤ (q + 1) * (V₀.card * ⌈d⌉₊ / 2) := by
          calc
            (M ∪ {e}).card + B.card ≤ V₀.card * ⌈d⌉₊ / 2 + q * (V₀.card * ⌈d⌉₊ / 2) :=
              Nat.add_le_add hM'cardLe hBboundNat
            _ = (q + 1) * (V₀.card * ⌈d⌉₊ / 2) := by ring
        omega
      apply Combinatorics.BiasedMakerWinsAfterBreaker.step hne'
      intro Q hQsub hQcard
      have hBQsub : B ∪ Q ⊆ completeEdgeFinset n :=
        Finset.union_subset hB (hQsub.trans Finset.sdiff_subset)
      have hM'DisjQ : Disjoint (M ∪ {e}) Q := by
        rw [Finset.disjoint_left]
        intro x hxM' hxQ
        exact (Finset.mem_sdiff.mp (hQsub hxQ)).2 (Finset.mem_union_left B hxM')
      have hM'DisjBQ : Disjoint (M ∪ {e}) (B ∪ Q) :=
        Finset.disjoint_union_right.mpr ⟨hM'DisjB, hM'DisjQ⟩
      have hQle : Q.card ≤ q := by
        rw [hQcard]
        exact Nat.min_le_left _ _
      have hBQcard : (B ∪ Q).card ≤ q * (M ∪ {e}).card := by
        calc
          (B ∪ Q).card ≤ B.card + Q.card := Finset.card_union_le B Q
          _ ≤ q * M.card + q := Nat.add_le_add hBcard hQle
          _ = q * (M.card + 1) := by ring
          _ = q * (M ∪ {e}).card := by rw [hM'cardEq]
      have hr' : V₀.card * ⌈d⌉₊ / 2 - (M ∪ {e}).card ≤ r := by
        rw [hM'cardEq]
        omega
      exact ih (M ∪ {e}) (B ∪ Q) hM'sub hBQsub hM'DisjBQ hM'supp hM'deg hBQcard hr'

/-- Maker wins the `(1, q)`-biased partial minimum degree game on `K_n` within
`V₀.card * ⌈d⌉₊ / 2` turns by playing the `d`-degree strategy restricted to a vertex subset `V₀`,
provided the Breaker-edge and board-size inequalities hold. -/
theorem biasedMakerWins_of_degStrategy_on {n q : ℕ} {β d : ℝ} {V₀ : Finset (Fin n)}
    (hV₀ : β * (n : ℝ) ≤ (V₀.card : ℝ))
    (hBbound : ((q * (V₀.card * ⌈d⌉₊ / 2) : ℕ) : ℝ) <
      (((V₀.card : ℝ) - β * (n : ℝ)) / 2) * ((V₀.card : ℝ) - β * (n : ℝ) - 1 - d))
    (hBoard : (q + 1) * (V₀.card * ⌈d⌉₊ / 2) < n.choose 2) :
    Combinatorics.BiasedMakerWins 1 q (completeEdgeFinset n) (partialMinDegFamily n β d)
      (V₀.card * ⌈d⌉₊ / 2) ∅ ∅ := by
  refine biasedMakerWins_of_degStrategy_on_aux hV₀ hBbound hBoard
    (V₀.card * ⌈d⌉₊ / 2) ∅ ∅ (Finset.empty_subset _) (Finset.empty_subset _)
    (Finset.disjoint_empty_left _) (by simp) (fun v ↦ ?_) (by simp) (by simp)
  rw [degree_edgeSetToGraph_empty v]
  exact Nat.zero_le _

/-! ### 4. Asymptotic Winning Strategy for the Partial Minimum Degree Game -/

private theorem eventually_const_mul_rpow_neg_lt {C p ε : ℝ} (hp : 0 < p) (hε : 0 < ε) :
    ∀ᶠ n : ℕ in Filter.atTop, C * (n : ℝ) ^ (-p) < ε := by
  have hTend : Filter.Tendsto (fun n : ℕ ↦ C * (n : ℝ) ^ (-p)) Filter.atTop (nhds 0) := by
    have h1 := (tendsto_rpow_neg_atTop hp).comp tendsto_natCast_atTop_atTop
    simpa using h1.const_mul C
  exact hTend.eventually (gt_mem_nhds hε)

private theorem cast_div_two_le (a : ℕ) : ((a / 2 : ℕ) : ℝ) ≤ (a : ℝ) / 2 := by
  have h : (2 * (a / 2) : ℕ) ≤ a := Nat.mul_div_le a 2
  have hr : (2 : ℝ) * ((a / 2 : ℕ) : ℝ) ≤ (a : ℝ) := by exact_mod_cast h
  linarith

private theorem cast_choose_two {n : ℕ} (hn : 1 ≤ n) :
    (n.choose 2 : ℝ) = (n : ℝ) * ((n : ℝ) - 1) / 2 := by
  have hnat : 2 * n.choose 2 = n * (n - 1) := by
    rw [Nat.choose_two_right, Nat.mul_div_cancel' (Nat.even_mul_pred_self n).two_dvd]
  have hreal : (2 : ℝ) * (n.choose 2 : ℝ) = (n : ℝ) * ((n : ℝ) - 1) := by
    have hsub : ((n - 1 : ℕ) : ℝ) = (n : ℝ) - 1 := by
      simpa using Nat.cast_sub (R := ℝ) hn
    rw [← hsub]
    exact_mod_cast hnat
  linarith

private theorem rpow_alpha_mul_one_sub {x α : ℝ} (hx : 0 < x) :
    x ^ α * x ^ (1 - α) = x := by
  rw [← Real.rpow_add hx]
  norm_num

private theorem rpow_neg_one_sub_mul_sq {x α : ℝ} (hx : 0 < x) :
    x ^ (-(1 - α)) * x ^ 2 = x ^ α * x := by
  have h : x ^ (-(1 - α)) * x ^ (2 : ℝ) = x ^ α * x := by
    rw [← Real.rpow_add hx]
    have hExp : -(1 - α) + 2 = α + 1 := by ring
    rw [hExp, Real.rpow_add hx, Real.rpow_one]
  simpa [Real.rpow_two] using h

private theorem rpow_neg_alpha_mul_sq {x α : ℝ} (hx : 0 < x) :
    x ^ (-α) * x ^ 2 = x * x ^ (1 - α) := by
  have h : x ^ (-α) * x ^ (2 : ℝ) = x * x ^ (1 - α) := by
    rw [← Real.rpow_add hx]
    have hExp : -α + 2 = 1 + (1 - α) := by ring
    rw [hExp, Real.rpow_add hx, Real.rpow_one]
  simpa [Real.rpow_two] using h

private theorem rpow_neg_one_mul_sq {x : ℝ} (hx : 0 < x) :
    x ^ (-(1 : ℝ)) * x ^ 2 = x := by
  have h : x ^ (-(1 : ℝ)) * x ^ (2 : ℝ) = x := by
    rw [← Real.rpow_add hx]
    norm_num
  simpa [Real.rpow_two] using h

private theorem board_bound_eventually {δ α β c' : ℝ} (hδ : 0 < δ) (hα0 : 0 < α) (hα1 : α < 1)
    (hβ0 : 0 < β) (hβ1 : β < 1) (hc'0 : 0 ≤ c') (hc' : c' * δ < (1 - β) ^ 2) :
    ∀ᶠ n : ℕ in Filter.atTop, ∀ q : ℕ, (q : ℝ) ≤ c' * (n : ℝ) ^ α →
      (q + 1) * (n * ⌈δ * (n : ℝ) ^ (1 - α)⌉₊ / 2) < n.choose 2 := by
  have h1β : (1 - β) ^ 2 < 1 := by nlinarith
  have hGap4 : 0 < (1 - c' * δ) / 8 := by linarith
  have hEv1 := eventually_const_mul_rpow_neg_lt (C := c' / 2) (p := 1 - α) (by linarith) hGap4
  have hEv2 := eventually_const_mul_rpow_neg_lt (C := δ / 2) (p := α) hα0 hGap4
  have hEv3 := eventually_const_mul_rpow_neg_lt (C := (1 : ℝ)) (p := 1) zero_lt_one hGap4
  filter_upwards [Filter.eventually_ge_atTop 1, hEv1, hEv2, hEv3] with n hn1 h1 h2 h3 q hq
  have hnPos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast (Nat.succ_le_iff.mp hn1)
  have hdPos : 0 < δ * (n : ℝ) ^ (1 - α) := mul_pos hδ (Real.rpow_pos_of_pos hnPos _)
  have hCeil : (⌈δ * (n : ℝ) ^ (1 - α)⌉₊ : ℝ) ≤ δ * (n : ℝ) ^ (1 - α) + 1 :=
    le_of_lt (Nat.ceil_lt_add_one (le_of_lt hdPos))
  have hHalf : ((n * ⌈δ * (n : ℝ) ^ (1 - α)⌉₊ / 2 : ℕ) : ℝ) ≤
      (n : ℝ) * (δ * (n : ℝ) ^ (1 - α) + 1) / 2 := by
    calc
      ((n * ⌈δ * (n : ℝ) ^ (1 - α)⌉₊ / 2 : ℕ) : ℝ)
          ≤ ((n * ⌈δ * (n : ℝ) ^ (1 - α)⌉₊ : ℕ) : ℝ) / 2 := cast_div_two_le _
      _ = (n : ℝ) * (⌈δ * (n : ℝ) ^ (1 - α)⌉₊ : ℝ) / 2 := by push_cast; ring
      _ ≤ (n : ℝ) * (δ * (n : ℝ) ^ (1 - α) + 1) / 2 := by gcongr
  have hLHS : (((q + 1) * (n * ⌈δ * (n : ℝ) ^ (1 - α)⌉₊ / 2) : ℕ) : ℝ) ≤
      (c' * (n : ℝ) ^ α + 1) * ((n : ℝ) * (δ * (n : ℝ) ^ (1 - α) + 1) / 2) := by
    push_cast
    gcongr
  have hExpLHS : (c' * δ / 2 + (c' / 2) * (n : ℝ) ^ (-(1 - α)) +
        (δ / 2) * (n : ℝ) ^ (-α) + (1 / 2) * (n : ℝ) ^ (-(1 : ℝ))) * (n : ℝ) ^ 2 =
      (c' * (n : ℝ) ^ α + 1) * ((n : ℝ) * (δ * (n : ℝ) ^ (1 - α) + 1) / 2) := by
    calc
      (c' * δ / 2 + (c' / 2) * (n : ℝ) ^ (-(1 - α)) +
          (δ / 2) * (n : ℝ) ^ (-α) + (1 / 2) * (n : ℝ) ^ (-(1 : ℝ))) * (n : ℝ) ^ 2
          = (c' * δ / 2) * (n : ℝ) ^ 2 +
            (c' / 2) * ((n : ℝ) ^ (-(1 - α)) * (n : ℝ) ^ 2) +
            (δ / 2) * ((n : ℝ) ^ (-α) * (n : ℝ) ^ 2) +
            (1 / 2) * ((n : ℝ) ^ (-(1 : ℝ)) * (n : ℝ) ^ 2) := by ring
      _ = (c' * δ / 2) * (n : ℝ) ^ 2 + (c' / 2) * ((n : ℝ) ^ α * (n : ℝ)) +
            (δ / 2) * ((n : ℝ) * (n : ℝ) ^ (1 - α)) + (1 / 2) * (n : ℝ) := by
            rw [rpow_neg_one_sub_mul_sq hnPos, rpow_neg_alpha_mul_sq hnPos,
              rpow_neg_one_mul_sq hnPos]
      _ = (c' * δ / 2) * ((n : ℝ) ^ α * (n : ℝ) ^ (1 - α)) * (n : ℝ) +
            (c' / 2) * ((n : ℝ) ^ α * (n : ℝ)) +
            (δ / 2) * ((n : ℝ) * (n : ℝ) ^ (1 - α)) + (1 / 2) * (n : ℝ) := by
            rw [rpow_alpha_mul_one_sub hnPos]; ring
      _ = _ := by ring
  have hExpRHS : (1 / 2 - (1 / 2) * (n : ℝ) ^ (-(1 : ℝ))) * (n : ℝ) ^ 2 = (n.choose 2 : ℝ) := by
    rw [cast_choose_two hn1]
    calc
      (1 / 2 - (1 / 2) * (n : ℝ) ^ (-(1 : ℝ))) * (n : ℝ) ^ 2
          = (1 / 2) * (n : ℝ) ^ 2 - (1 / 2) * ((n : ℝ) ^ (-(1 : ℝ)) * (n : ℝ) ^ 2) := by ring
      _ = (1 / 2) * (n : ℝ) ^ 2 - (1 / 2) * (n : ℝ) := by rw [rpow_neg_one_mul_sq hnPos]
      _ = (n : ℝ) * ((n : ℝ) - 1) / 2 := by ring
  have hRealLt : (((q + 1) * (n * ⌈δ * (n : ℝ) ^ (1 - α)⌉₊ / 2) : ℕ) : ℝ) <
      (n.choose 2 : ℝ) := by
    have hCoef : c' * δ / 2 + (c' / 2) * (n : ℝ) ^ (-(1 - α)) +
        (δ / 2) * (n : ℝ) ^ (-α) + (1 / 2) * (n : ℝ) ^ (-(1 : ℝ)) <
        1 / 2 - (1 / 2) * (n : ℝ) ^ (-(1 : ℝ)) := by
      have h3' : (n : ℝ) ^ (-(1 : ℝ)) < (1 - c' * δ) / 8 := by simpa using h3
      linarith
    calc
      (((q + 1) * (n * ⌈δ * (n : ℝ) ^ (1 - α)⌉₊ / 2) : ℕ) : ℝ)
          ≤ (c' * (n : ℝ) ^ α + 1) * ((n : ℝ) * (δ * (n : ℝ) ^ (1 - α) + 1) / 2) := hLHS
      _ = _ := hExpLHS.symm
      _ < (1 / 2 - (1 / 2) * (n : ℝ) ^ (-(1 : ℝ))) * (n : ℝ) ^ 2 :=
            mul_lt_mul_of_pos_right hCoef (sq_pos_of_pos hnPos)
      _ = (n.choose 2 : ℝ) := hExpRHS
  exact_mod_cast hRealLt

/-- Unrestricted asymptotic winning theorem for the partial minimum degree game: playing the
`δ n^(1 - α)`-degree strategy on all of `K_n`, Maker wins within `n * ⌈δ n^(1 - α)⌉₊ / 2` turns
for all sufficiently large `n` and all `q ≤ c n^α` with `c < (1 - β)^2 / δ`. -/
theorem theorem_pmd_game_unrestricted {δ α β c : ℝ} (hδ : 0 < δ) (hα0 : 0 < α) (hα1 : α < 1)
    (hβ0 : 0 < β) (hβ1 : β < 1) (hc : c < (1 - β) ^ 2 / δ) :
    ∃ N : ℕ, ∀ n : ℕ, N ≤ n → ∀ q : ℕ, (q : ℝ) ≤ c * (n : ℝ) ^ α →
      Combinatorics.BiasedMakerWins 1 q (completeEdgeFinset n)
        (partialMinDegFamily n β (δ * (n : ℝ) ^ (1 - α)))
        (n * ⌈δ * (n : ℝ) ^ (1 - α)⌉₊ / 2) ∅ ∅ := by
  let c' : ℝ := max c 0
  have hc'0 : 0 ≤ c' := le_max_right c 0
  have hc_le : c ≤ c' := le_max_left c 0
  have hc'δ : c' * δ < (1 - β) ^ 2 := by
    have h0 : 0 < (1 - β) ^ 2 / δ := div_pos (sq_pos_of_pos (by linarith)) hδ
    exact (lt_div_iff₀ hδ).mp (max_lt hc h0)
  have hEvBoard := board_bound_eventually hδ hα0 hα1 hβ0 hβ1 hc'0 hc'δ
  have hGap3 : 0 < ((1 - β) ^ 2 - c' * δ) / 6 := by linarith
  have hEv1 := eventually_const_mul_rpow_neg_lt (C := c' / 2) (p := 1 - α) (by linarith) hGap3
  have hEv2 := eventually_const_mul_rpow_neg_lt (C := (1 - β) / 2) (p := 1) zero_lt_one hGap3
  have hEv3 := eventually_const_mul_rpow_neg_lt (C := (1 - β) * δ / 2) (p := α) hα0 hGap3
  rw [← Filter.eventually_atTop]
  filter_upwards [Filter.eventually_ge_atTop 1, hEvBoard, hEv1, hEv2, hEv3] with
    n hn1 hBoardEv h1 h2 h3 q hq
  have hnPos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast (Nat.succ_le_iff.mp hn1)
  have hq' : (q : ℝ) ≤ c' * (n : ℝ) ^ α :=
    le_trans hq (mul_le_mul_of_nonneg_right hc_le (Real.rpow_nonneg (le_of_lt hnPos) _))
  have hdPos : 0 < δ * (n : ℝ) ^ (1 - α) := mul_pos hδ (Real.rpow_pos_of_pos hnPos _)
  have hBoard : (q + 1) * (n * ⌈δ * (n : ℝ) ^ (1 - α)⌉₊ / 2) < n.choose 2 := hBoardEv q hq'
  have hUnivCard : (Finset.univ : Finset (Fin n)).card = n := by simp
  have hV₀ : β * (n : ℝ) ≤ ((Finset.univ : Finset (Fin n)).card : ℝ) := by
    rw [hUnivCard]
    nlinarith
  have hBbound : ((q * ((Finset.univ : Finset (Fin n)).card *
      ⌈δ * (n : ℝ) ^ (1 - α)⌉₊ / 2) : ℕ) : ℝ) <
      ((((Finset.univ : Finset (Fin n)).card : ℝ) - β * (n : ℝ)) / 2) *
        (((Finset.univ : Finset (Fin n)).card : ℝ) - β * (n : ℝ) - 1 -
          δ * (n : ℝ) ^ (1 - α)) := by
    rw [hUnivCard]
    have hCeil : (⌈δ * (n : ℝ) ^ (1 - α)⌉₊ : ℝ) ≤ δ * (n : ℝ) ^ (1 - α) + 1 :=
      le_of_lt (Nat.ceil_lt_add_one (le_of_lt hdPos))
    have hHalf : ((n * ⌈δ * (n : ℝ) ^ (1 - α)⌉₊ / 2 : ℕ) : ℝ) ≤
        (n : ℝ) * (δ * (n : ℝ) ^ (1 - α) + 1) / 2 := by
      calc
        ((n * ⌈δ * (n : ℝ) ^ (1 - α)⌉₊ / 2 : ℕ) : ℝ)
            ≤ ((n * ⌈δ * (n : ℝ) ^ (1 - α)⌉₊ : ℕ) : ℝ) / 2 := cast_div_two_le _
        _ = (n : ℝ) * (⌈δ * (n : ℝ) ^ (1 - α)⌉₊ : ℝ) / 2 := by push_cast; ring
        _ ≤ (n : ℝ) * (δ * (n : ℝ) ^ (1 - α) + 1) / 2 := by gcongr
    have hLHS : ((q * (n * ⌈δ * (n : ℝ) ^ (1 - α)⌉₊ / 2) : ℕ) : ℝ) ≤
        c' * (n : ℝ) ^ α * ((n : ℝ) * (δ * (n : ℝ) ^ (1 - α) + 1) / 2) := by
      push_cast
      gcongr
    have hExpLHS : (c' * δ / 2 + (c' / 2) * (n : ℝ) ^ (-(1 - α))) * (n : ℝ) ^ 2 =
        c' * (n : ℝ) ^ α * ((n : ℝ) * (δ * (n : ℝ) ^ (1 - α) + 1) / 2) := by
      calc
        (c' * δ / 2 + (c' / 2) * (n : ℝ) ^ (-(1 - α))) * (n : ℝ) ^ 2
            = (c' * δ / 2) * (n : ℝ) ^ 2 +
              (c' / 2) * ((n : ℝ) ^ (-(1 - α)) * (n : ℝ) ^ 2) := by ring
        _ = (c' * δ / 2) * ((n : ℝ) ^ α * (n : ℝ) ^ (1 - α)) * (n : ℝ) +
              (c' / 2) * ((n : ℝ) ^ α * (n : ℝ)) := by
              rw [rpow_neg_one_sub_mul_sq hnPos, rpow_alpha_mul_one_sub hnPos]; ring
        _ = _ := by ring
    have hExpRHS : ((1 - β) ^ 2 / 2 - ((1 - β) / 2) * (n : ℝ) ^ (-(1 : ℝ)) -
          ((1 - β) * δ / 2) * (n : ℝ) ^ (-α)) * (n : ℝ) ^ 2 =
        (((n : ℝ) - β * (n : ℝ)) / 2) *
          ((n : ℝ) - β * (n : ℝ) - 1 - δ * (n : ℝ) ^ (1 - α)) := by
      calc
        ((1 - β) ^ 2 / 2 - ((1 - β) / 2) * (n : ℝ) ^ (-(1 : ℝ)) -
            ((1 - β) * δ / 2) * (n : ℝ) ^ (-α)) * (n : ℝ) ^ 2
            = ((1 - β) ^ 2 / 2) * (n : ℝ) ^ 2 -
              ((1 - β) / 2) * ((n : ℝ) ^ (-(1 : ℝ)) * (n : ℝ) ^ 2) -
              ((1 - β) * δ / 2) * ((n : ℝ) ^ (-α) * (n : ℝ) ^ 2) := by ring
        _ = ((1 - β) ^ 2 / 2) * (n : ℝ) ^ 2 - ((1 - β) / 2) * (n : ℝ) -
              ((1 - β) * δ / 2) * ((n : ℝ) * (n : ℝ) ^ (1 - α)) := by
              rw [rpow_neg_one_mul_sq hnPos, rpow_neg_alpha_mul_sq hnPos]
        _ = _ := by ring
    have hCoef : c' * δ / 2 + (c' / 2) * (n : ℝ) ^ (-(1 - α)) <
        (1 - β) ^ 2 / 2 - ((1 - β) / 2) * (n : ℝ) ^ (-(1 : ℝ)) -
          ((1 - β) * δ / 2) * (n : ℝ) ^ (-α) := by linarith
    calc
      ((q * (n * ⌈δ * (n : ℝ) ^ (1 - α)⌉₊ / 2) : ℕ) : ℝ)
          ≤ c' * (n : ℝ) ^ α * ((n : ℝ) * (δ * (n : ℝ) ^ (1 - α) + 1) / 2) := hLHS
      _ = _ := hExpLHS.symm
      _ < _ := mul_lt_mul_of_pos_right hCoef (sq_pos_of_pos hnPos)
      _ = _ := hExpRHS
  have hWin := biasedMakerWins_of_degStrategy_on (V₀ := Finset.univ) hV₀ hBbound
    (by simpa [hUnivCard] using hBoard)
  simpa [hUnivCard] using hWin

/-- Asymptotic winning theorem for the partial minimum degree game: for `δ > 0`, `α, β ∈ (0, 1)`,
and `c < (1 - β)^2 / δ`, for all sufficiently large `n` and all `q ≤ c n^α`, Maker wins the
`(1, q)`-biased `(β, δ n^(1 - α))`-partial minimum degree game on `K_n` in at most
`⌊(δ / 2) n^(2 - α)⌋₊` turns. -/
theorem theorem_pmd_game {δ α β c : ℝ} (hδ : 0 < δ) (hα0 : 0 < α) (hα1 : α < 1)
    (hβ0 : 0 < β) (hβ1 : β < 1) (hc : c < (1 - β) ^ 2 / δ) :
    ∃ N : ℕ, ∀ n : ℕ, N ≤ n → ∀ q : ℕ, (q : ℝ) ≤ c * (n : ℝ) ^ α →
      Combinatorics.BiasedMakerWins 1 q (completeEdgeFinset n)
        (partialMinDegFamily n β (δ * (n : ℝ) ^ (1 - α)))
        ⌊(δ / 2) * (n : ℝ) ^ (2 - α)⌋₊ ∅ ∅ := by
  let c' : ℝ := max c 0
  have hc'0 : 0 ≤ c' := le_max_right c 0
  have hc_le : c ≤ c' := le_max_left c 0
  have hc'δ0 : 0 ≤ c' * δ := mul_nonneg hc'0 (le_of_lt hδ)
  have hc'δ : c' * δ < (1 - β) ^ 2 := by
    have h0 : 0 < (1 - β) ^ 2 / δ := div_pos (sq_pos_of_pos (by linarith)) hδ
    exact (lt_div_iff₀ hδ).mp (max_lt hc h0)
  have hSqrtLt : Real.sqrt (c' * δ) < 1 - β := by
    rw [Real.sqrt_lt' (by linarith)]
    exact hc'δ
  have hSqrtNonneg : 0 ≤ Real.sqrt (c' * δ) := Real.sqrt_nonneg _
  let γ : ℝ := (1 + (β + Real.sqrt (c' * δ))) / 2
  have hγdef : γ = (1 + (β + Real.sqrt (c' * δ))) / 2 := rfl
  have hγβ : β < γ := by linarith
  have hγ1 : γ < 1 := by linarith
  have hγPos : 0 < γ := by linarith
  have hγGap : c' * δ < (γ - β) ^ 2 := by
    have hlt : Real.sqrt (c' * δ) < γ - β := by linarith
    have hsq := sq_lt_sq' (by linarith) hlt
    rwa [Real.sq_sqrt hc'δ0] at hsq
  have hγδGap : c' * γ * δ < (γ - β) ^ 2 := by
    have : c' * γ * δ ≤ c' * 1 * δ := by nlinarith
    linarith
  have hEvBoard := board_bound_eventually hδ hα0 hα1 hβ0 hβ1 hc'0 hc'δ
  have hGapB3 : 0 < ((γ - β) ^ 2 - c' * γ * δ) / 6 := by linarith
  have hEv1 := eventually_const_mul_rpow_neg_lt (C := c' * γ / 2) (p := 1 - α) (by linarith) hGapB3
  have hEv2 := eventually_const_mul_rpow_neg_lt (C := 3 * (γ - β) / 2) (p := 1) zero_lt_one hGapB3
  have hEv3 := eventually_const_mul_rpow_neg_lt (C := (γ - β) * δ / 2) (p := α) hα0 hGapB3
  have hEv4 := eventually_const_mul_rpow_neg_lt (C := γ / 2) (p := 1 - α) (by linarith)
    (show 0 < (1 - γ) * δ / 2 by positivity)
  have hEv5 := eventually_const_mul_rpow_neg_lt (C := (2 : ℝ)) (p := 1) zero_lt_one
    (show 0 < (γ - β) / 2 by linarith)
  have hEv6 := eventually_const_mul_rpow_neg_lt (C := δ) (p := α) hα0
    (show 0 < (γ - β) / 2 by linarith)
  rw [← Filter.eventually_atTop]
  filter_upwards [Filter.eventually_ge_atTop 1, hEvBoard, hEv1, hEv2, hEv3, hEv4, hEv5, hEv6] with
    n hn1 hBoardEv h1 h2 h3 h4 h5 h6 q hq
  have hnPos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast (Nat.succ_le_iff.mp hn1)
  have hq' : (q : ℝ) ≤ c' * (n : ℝ) ^ α :=
    le_trans hq (mul_le_mul_of_nonneg_right hc_le (Real.rpow_nonneg (le_of_lt hnPos) _))
  have hdPos : 0 < δ * (n : ℝ) ^ (1 - α) := mul_pos hδ (Real.rpow_pos_of_pos hnPos _)
  let m : ℕ := ⌊γ * (n : ℝ)⌋₊
  have hmLeN : m ≤ n := by
    have hγn : γ * (n : ℝ) ≤ (n : ℝ) := by nlinarith
    exact Nat.floor_le_of_le (by exact_mod_cast hγn)
  have hmUpper : (m : ℝ) ≤ γ * (n : ℝ) := Nat.floor_le (by positivity)
  have hmLower : γ * (n : ℝ) - 1 < (m : ℝ) := by
    have h := Nat.lt_floor_add_one (γ * (n : ℝ))
    linarith
  obtain ⟨V₀, _, hV₀card⟩ := Finset.exists_subset_card_eq
    (s := (Finset.univ : Finset (Fin n))) (by simpa using hmLeN)
  have h2le : (2 : ℝ) < ((γ - β) / 2) * (n : ℝ) := by
    have hInv : (n : ℝ) ^ (-(1 : ℝ)) * (n : ℝ) = 1 := by
      rw [← Real.rpow_add_one (ne_of_gt hnPos)]
      norm_num
    calc
      (2 : ℝ) = 2 * (n : ℝ) ^ (-(1 : ℝ)) * (n : ℝ) := by
            rw [mul_assoc, hInv, mul_one]
      _ < ((γ - β) / 2) * (n : ℝ) := mul_lt_mul_of_pos_right h5 hnPos
  have hdle : δ * (n : ℝ) ^ (1 - α) < ((γ - β) / 2) * (n : ℝ) := by
    have hInv : (n : ℝ) ^ (-α) * (n : ℝ) = (n : ℝ) ^ (1 - α) := by
      rw [← Real.rpow_add_one (ne_of_gt hnPos)]
      congr 1; ring
    calc
      δ * (n : ℝ) ^ (1 - α) = δ * (n : ℝ) ^ (-α) * (n : ℝ) := by rw [mul_assoc, hInv]
      _ < ((γ - β) / 2) * (n : ℝ) := mul_lt_mul_of_pos_right h6 hnPos
  have hV₀ : β * (n : ℝ) ≤ (V₀.card : ℝ) := by
    rw [hV₀card]
    linarith
  have hBoard : (q + 1) * (V₀.card * ⌈δ * (n : ℝ) ^ (1 - α)⌉₊ / 2) < n.choose 2 := by
    have hMono : (q + 1) * (V₀.card * ⌈δ * (n : ℝ) ^ (1 - α)⌉₊ / 2) ≤
        (q + 1) * (n * ⌈δ * (n : ℝ) ^ (1 - α)⌉₊ / 2) := by
      rw [hV₀card]
      exact Nat.mul_le_mul_left (q + 1) (Nat.div_le_div_right (Nat.mul_le_mul_right _ hmLeN))
    exact lt_of_le_of_lt hMono (hBoardEv q hq')
  have hCeil : (⌈δ * (n : ℝ) ^ (1 - α)⌉₊ : ℝ) ≤ δ * (n : ℝ) ^ (1 - α) + 1 :=
    le_of_lt (Nat.ceil_lt_add_one (le_of_lt hdPos))
  have hHalfM : ((m * ⌈δ * (n : ℝ) ^ (1 - α)⌉₊ / 2 : ℕ) : ℝ) ≤
      γ * (n : ℝ) * (δ * (n : ℝ) ^ (1 - α) + 1) / 2 := by
    calc
      ((m * ⌈δ * (n : ℝ) ^ (1 - α)⌉₊ / 2 : ℕ) : ℝ)
          ≤ ((m * ⌈δ * (n : ℝ) ^ (1 - α)⌉₊ : ℕ) : ℝ) / 2 := cast_div_two_le _
      _ = (m : ℝ) * (⌈δ * (n : ℝ) ^ (1 - α)⌉₊ : ℝ) / 2 := by push_cast; ring
      _ ≤ (γ * (n : ℝ)) * (δ * (n : ℝ) ^ (1 - α) + 1) / 2 := by gcongr
  have hBbound : ((q * (V₀.card * ⌈δ * (n : ℝ) ^ (1 - α)⌉₊ / 2) : ℕ) : ℝ) <
      (((V₀.card : ℝ) - β * (n : ℝ)) / 2) *
        ((V₀.card : ℝ) - β * (n : ℝ) - 1 - δ * (n : ℝ) ^ (1 - α)) := by
    rw [hV₀card]
    have hLHS : ((q * (m * ⌈δ * (n : ℝ) ^ (1 - α)⌉₊ / 2) : ℕ) : ℝ) ≤
        c' * (n : ℝ) ^ α * (γ * (n : ℝ) * (δ * (n : ℝ) ^ (1 - α) + 1) / 2) := by
      push_cast
      gcongr
    have hRHSge : (((γ - β) * (n : ℝ) - 1) / 2) *
          ((γ - β) * (n : ℝ) - 2 - δ * (n : ℝ) ^ (1 - α)) ≤
        (((m : ℝ) - β * (n : ℝ)) / 2) *
          ((m : ℝ) - β * (n : ℝ) - 1 - δ * (n : ℝ) ^ (1 - α)) := by
      apply mul_le_mul <;> linarith
    have hExpLHS : (c' * γ * δ / 2 + (c' * γ / 2) * (n : ℝ) ^ (-(1 - α))) * (n : ℝ) ^ 2 =
        c' * (n : ℝ) ^ α * (γ * (n : ℝ) * (δ * (n : ℝ) ^ (1 - α) + 1) / 2) := by
      calc
        (c' * γ * δ / 2 + (c' * γ / 2) * (n : ℝ) ^ (-(1 - α))) * (n : ℝ) ^ 2
            = (c' * γ * δ / 2) * (n : ℝ) ^ 2 +
              (c' * γ / 2) * ((n : ℝ) ^ (-(1 - α)) * (n : ℝ) ^ 2) := by ring
        _ = (c' * γ * δ / 2) * ((n : ℝ) ^ α * (n : ℝ) ^ (1 - α)) * (n : ℝ) +
              (c' * γ / 2) * ((n : ℝ) ^ α * (n : ℝ)) := by
              rw [rpow_neg_one_sub_mul_sq hnPos, rpow_alpha_mul_one_sub hnPos]; ring
        _ = _ := by ring
    have hRHSlower : ((γ - β) ^ 2 / 2 - (3 * (γ - β) / 2) * (n : ℝ) ^ (-(1 : ℝ)) -
          ((γ - β) * δ / 2) * (n : ℝ) ^ (-α)) * (n : ℝ) ^ 2 ≤
        (((γ - β) * (n : ℝ) - 1) / 2) *
          ((γ - β) * (n : ℝ) - 2 - δ * (n : ℝ) ^ (1 - α)) := by
      have hRewrite : ((γ - β) ^ 2 / 2 - (3 * (γ - β) / 2) * (n : ℝ) ^ (-(1 : ℝ)) -
            ((γ - β) * δ / 2) * (n : ℝ) ^ (-α)) * (n : ℝ) ^ 2 =
          ((γ - β) ^ 2 / 2) * (n : ℝ) ^ 2 - (3 * (γ - β) / 2) * (n : ℝ) -
            ((γ - β) * δ / 2) * ((n : ℝ) * (n : ℝ) ^ (1 - α)) := by
        calc
          ((γ - β) ^ 2 / 2 - (3 * (γ - β) / 2) * (n : ℝ) ^ (-(1 : ℝ)) -
              ((γ - β) * δ / 2) * (n : ℝ) ^ (-α)) * (n : ℝ) ^ 2
              = ((γ - β) ^ 2 / 2) * (n : ℝ) ^ 2 -
                (3 * (γ - β) / 2) * ((n : ℝ) ^ (-(1 : ℝ)) * (n : ℝ) ^ 2) -
                ((γ - β) * δ / 2) * ((n : ℝ) ^ (-α) * (n : ℝ) ^ 2) := by ring
          _ = _ := by rw [rpow_neg_one_mul_sq hnPos, rpow_neg_alpha_mul_sq hnPos]
      have hId : (((γ - β) * (n : ℝ) - 1) / 2) *
            ((γ - β) * (n : ℝ) - 2 - δ * (n : ℝ) ^ (1 - α)) =
          ((γ - β) ^ 2 / 2) * (n : ℝ) ^ 2 - (3 * (γ - β) / 2) * (n : ℝ) -
            ((γ - β) * δ / 2) * ((n : ℝ) * (n : ℝ) ^ (1 - α)) +
            1 + (δ / 2) * (n : ℝ) ^ (1 - α) := by ring
      have hExtra : 0 ≤ 1 + (δ / 2) * (n : ℝ) ^ (1 - α) := by positivity
      linarith
    have hCoef : c' * γ * δ / 2 + (c' * γ / 2) * (n : ℝ) ^ (-(1 - α)) <
        (γ - β) ^ 2 / 2 - (3 * (γ - β) / 2) * (n : ℝ) ^ (-(1 : ℝ)) -
          ((γ - β) * δ / 2) * (n : ℝ) ^ (-α) := by linarith
    calc
      ((q * (m * ⌈δ * (n : ℝ) ^ (1 - α)⌉₊ / 2) : ℕ) : ℝ)
          ≤ c' * (n : ℝ) ^ α * (γ * (n : ℝ) * (δ * (n : ℝ) ^ (1 - α) + 1) / 2) := hLHS
      _ = _ := hExpLHS.symm
      _ < ((γ - β) ^ 2 / 2 - (3 * (γ - β) / 2) * (n : ℝ) ^ (-(1 : ℝ)) -
            ((γ - β) * δ / 2) * (n : ℝ) ^ (-α)) * (n : ℝ) ^ 2 :=
            mul_lt_mul_of_pos_right hCoef (sq_pos_of_pos hnPos)
      _ ≤ _ := hRHSlower
      _ ≤ _ := hRHSge
  have hBudget : V₀.card * ⌈δ * (n : ℝ) ^ (1 - α)⌉₊ / 2 ≤
      ⌊(δ / 2) * (n : ℝ) ^ (2 - α)⌋₊ := by
    rw [hV₀card, Nat.le_floor_iff (by positivity)]
    have hPow5 : (n : ℝ) * (n : ℝ) ^ (1 - α) = (n : ℝ) ^ (2 - α) := by
      have : (n : ℝ) ^ (1 : ℝ) * (n : ℝ) ^ (1 - α) = (n : ℝ) ^ (2 - α) := by
        rw [← Real.rpow_add hnPos]
        congr 1; ring
      simpa [Real.rpow_one] using this
    have hPow6 : (n : ℝ) ^ (-(1 - α)) * (n : ℝ) ^ (2 - α) = (n : ℝ) := by
      rw [← Real.rpow_add hnPos]
      have hExp : -(1 - α) + (2 - α) = 1 := by ring
      rw [hExp, Real.rpow_one]
    have hExpBud : (γ * δ / 2 + (γ / 2) * (n : ℝ) ^ (-(1 - α))) * (n : ℝ) ^ (2 - α) =
        γ * (n : ℝ) * (δ * (n : ℝ) ^ (1 - α) + 1) / 2 := by
      calc
        (γ * δ / 2 + (γ / 2) * (n : ℝ) ^ (-(1 - α))) * (n : ℝ) ^ (2 - α)
            = (γ * δ / 2) * (n : ℝ) ^ (2 - α) +
              (γ / 2) * ((n : ℝ) ^ (-(1 - α)) * (n : ℝ) ^ (2 - α)) := by ring
        _ = (γ * δ / 2) * ((n : ℝ) * (n : ℝ) ^ (1 - α)) + (γ / 2) * (n : ℝ) := by
              rw [hPow5, hPow6]
        _ = _ := by ring
    have hCoefBud : γ * δ / 2 + (γ / 2) * (n : ℝ) ^ (-(1 - α)) ≤ δ / 2 := by linarith
    calc
      ((m * ⌈δ * (n : ℝ) ^ (1 - α)⌉₊ / 2 : ℕ) : ℝ)
          ≤ γ * (n : ℝ) * (δ * (n : ℝ) ^ (1 - α) + 1) / 2 := hHalfM
      _ = _ := hExpBud.symm
      _ ≤ (δ / 2) * (n : ℝ) ^ (2 - α) :=
            mul_le_mul_of_nonneg_right hCoefBud (le_of_lt (Real.rpow_pos_of_pos hnPos _))
  exact (biasedMakerWins_of_degStrategy_on hV₀ hBbound hBoard).mono_k hBudget

/-! ### 5. Counterexample to the Non-Integer Pigeonhole Step -/

private theorem degree_edgeSetToGraph_eq_card_filter {n : ℕ} {M : Finset (Sym2 (Fin n))}
    (hM : M ⊆ completeEdgeFinset n) (v : Fin n) :
    (edgeSetToGraph M).degree v =
      (Finset.univ.filter (fun w : Fin n ↦ s(v, w) ∈ M)).card := by
  rw [← SimpleGraph.card_neighborFinset_eq_degree]
  congr 1
  ext w
  rw [SimpleGraph.mem_neighborFinset, edgeSetToGraph_adj_iff_mem hM, Finset.mem_filter]
  exact ⟨fun h ↦ ⟨Finset.mem_univ w, h⟩, And.right⟩

private theorem fin4_move_of_filter {M : Finset (Sym2 (Fin 4))} {a b : Fin 4}
    (hM : M ⊆ completeEdgeFinset 4) (hab : a ≠ b) (hnot : s(a, b) ∉ M)
    (ha : (Finset.univ.filter (fun w : Fin 4 ↦ s(a, w) ∈ M)).card ≤ 2)
    (hb : (Finset.univ.filter (fun w : Fin 4 ↦ s(b, w) ∈ M)).card ≤ 2) :
    IsDegStrategyMove 4 ((21 : ℝ) / 10) M ∅ s(a, b) := by
  rw [isDegStrategyMove_iff]
  refine ⟨?_, fun v hv ↦ ?_⟩
  · rw [Finset.mem_sdiff, Finset.union_empty, mk_mem_completeEdgeFinset]
    exact ⟨hab, hnot⟩
  · rw [degree_edgeSetToGraph_eq_card_filter hM v]
    rw [Sym2.mem_iff] at hv
    rcases hv with rfl | rfl
    · have : ((Finset.univ.filter (fun w : Fin 4 ↦ s(v, w) ∈ M)).card : ℝ) ≤ 2 := by
        exact_mod_cast ha
      linarith
    · have : ((Finset.univ.filter (fun w : Fin 4 ↦ s(v, w) ∈ M)).card : ℝ) ≤ 2 := by
        exact_mod_cast hb
      linarith

/-- Explicit counterexample on `K_4` showing that for non-integer `d = 21 / 10`, Maker can make
`5 > d * 4 / 2 = 4.2` legal moves under the `d`-degree strategy while another legal move remains
available and Maker has not yet won the `(3 / 4, 21 / 10)`-partial minimum degree game. -/
theorem degStrategy_pigeonhole_counterexample :
    ∃ (M : Finset (Sym2 (Fin 4))) (e : Sym2 (Fin 4)),
      M ⊆ completeEdgeFinset 4 ∧
      ((21 : ℝ) / 10) * 4 / 2 < (M.card : ℝ) ∧
      IsDegStrategyMove 4 ((21 : ℝ) / 10) M ∅ e ∧
      M ∉ partialMinDegFamily 4 ((3 : ℝ) / 4) ((21 : ℝ) / 10) ∧
      (∃ l : List (Sym2 (Fin 4)), l.toFinset = M ∧ l.Nodup ∧
        ∀ i (hi : i < l.length),
          IsDegStrategyMove 4 ((21 : ℝ) / 10) (l.take i).toFinset ∅ l[i]) := by
  let l : List (Sym2 (Fin 4)) :=
    [s((0 : Fin 4), 1), s(1, 2), s(2, 3), s(3, 0), s(0, 2)]
  let M : Finset (Sym2 (Fin 4)) := l.toFinset
  have hMsub : M ⊆ completeEdgeFinset 4 := by
    intro e he
    rw [mem_completeEdgeFinset]
    revert e he
    decide
  have hMcard : M.card = 5 := by decide
  have hNodup : l.Nodup := by decide
  have hMoveE : IsDegStrategyMove 4 ((21 : ℝ) / 10) M ∅ s((1 : Fin 4), 3) :=
    fin4_move_of_filter hMsub (by decide) (by decide) (by decide) (by decide)
  have hNotWin : M ∉ partialMinDegFamily 4 ((3 : ℝ) / 4) ((21 : ℝ) / 10) := by
    rw [mem_partialMinDegFamily]
    rintro ⟨X, hXcard, hXdeg⟩
    have hXsub : X ⊆ ({0, 2} : Finset (Fin 4)) := by
      intro x hx
      have hdeg := hXdeg x hx
      rw [degree_edgeSetToGraph_eq_card_filter hMsub x] at hdeg
      fin_cases x
      · decide
      · dsimp at hdeg ⊢
        have h1 : (Finset.univ.filter (fun w : Fin 4 ↦ s((1 : Fin 4), w) ∈ M)).card = 2 := by
          decide
        rw [h1] at hdeg
        norm_num at hdeg
      · decide
      · dsimp at hdeg ⊢
        have h3 : (Finset.univ.filter (fun w : Fin 4 ↦ s((3 : Fin 4), w) ∈ M)).card = 2 := by
          decide
        rw [h3] at hdeg
        norm_num at hdeg
    have hXle : X.card ≤ 2 := by
      calc
        X.card ≤ ({0, 2} : Finset (Fin 4)).card := Finset.card_le_card hXsub
        _ = 2 := by decide
    have hXreal : (X.card : ℝ) ≤ 2 := by exact_mod_cast hXle
    linarith
  have hPrefixSub : ∀ i, (l.take i).toFinset ⊆ completeEdgeFinset 4 := by
    intro i e he
    exact hMsub (List.mem_toFinset.mpr (List.mem_of_mem_take (List.mem_toFinset.mp he)))
  refine ⟨M, s((1 : Fin 4), 3), hMsub, ?_, hMoveE, hNotWin, l, rfl, hNodup, ?_⟩
  · rw [hMcard]
    norm_num
  · intro i hi
    have hi5 : i < 5 := hi
    interval_cases i
    · exact fin4_move_of_filter (hPrefixSub 0) (by decide) (by decide) (by decide) (by decide)
    · exact fin4_move_of_filter (hPrefixSub 1) (by decide) (by decide) (by decide) (by decide)
    · exact fin4_move_of_filter (hPrefixSub 2) (by decide) (by decide) (by decide) (by decide)
    · exact fin4_move_of_filter (hPrefixSub 3) (by decide) (by decide) (by decide) (by decide)
    · exact fin4_move_of_filter (hPrefixSub 4) (by decide) (by decide) (by decide) (by decide)

end Papers.arxiv_2405_04462
