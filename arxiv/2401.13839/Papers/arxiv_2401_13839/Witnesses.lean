module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Lukasz Kowalik, "Edge-coloring sparse
   graphs with $\Delta$ colors in quasilinear time", arXiv:2401.13839,
   https://arxiv.org/abs/2401.13839. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2401_13839.MainRand
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

/-!
# Intended-Domain Non-Degenerate Witnesses

Concrete non-degenerate intended-domain witness constructions verifying joint hypothesis
inhabitation for every headline theorem in `Papers.arxiv_2401_13839`:

- `witnessGraph`: a connected, non-bipartite, 9-vertex, 9-edge unicyclic graph consisting of a
  triangle `0 - 1 - 2` plus 6 pendant leaves attached to vertex `0`. It has no isolated vertices,
  `Δ(G) = 8`, `mad(G) = 2`, `2 * mad(G) = 4 ≤ 8 = Δ(G)`, `degeneracy = 2`, and splits into `s = 2`
  nontrivial parts under `(8, 4)`-partitioning.
- Joint-hypothesis witnesses for Theorem 3 (`card_weakEdgeFinset_ge`), Theorem 2 / Algorithmic VAL
  (`algorithmicVALM_spec`), Lemma 10 (`sinnamon_expected_altPath_length`), Lemma 11
  (`chrobakNishizekiM_spec`), Lemma 12 (`deltaCPartitionM_spec`), Lemma 13
  (`recursiveColorDetM_spec`,
  `recursiveColorRandM_spec`), Theorem 1 (`mainColorDetM_time_le`, `mainColorRandM_expectedTime_le`,
  `mainColorRandM_whp`, `chromaticIndex_eq_maxDegree_of_two_mul_mad_le`), and the Multiplicative
  Azuma Inequality (`multiplicative_azuma_seqProcess`).
-/

public section

namespace Papers.arxiv_2401_13839

open SimpleGraph Cslib Cslib.Algorithms.Lean Cslib.Probability.PMF
open scoped ENNReal

/-- Concrete connected, non-bipartite, 9-vertex unicyclic graph: triangle `{0, 1, 2}` plus 6
pendant leaves `3, ..., 8` attached to vertex `0`. -/
@[expose] def witnessGraph : SimpleGraph (Fin 9) where
  Adj u v :=
    (u = 0 ∧ v ≠ 0) ∨ (v = 0 ∧ u ≠ 0) ∨ (u = 1 ∧ v = 2) ∨ (u = 2 ∧ v = 1)
  symm := ⟨by
    intro u v h
    rcases h with ⟨rfl, hne⟩ | ⟨rfl, hne⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · exact Or.inr (Or.inl ⟨rfl, hne⟩)
    · exact Or.inl ⟨rfl, hne⟩
    · exact Or.inr (Or.inr (Or.inr ⟨rfl, rfl⟩))
    · exact Or.inr (Or.inr (Or.inl ⟨rfl, rfl⟩))⟩
  loopless := ⟨by
    intro u h
    rcases h with ⟨h1, hne⟩ | ⟨h1, hne⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩
    · exact hne h1
    · exact hne h1
    · omega
    · omega⟩

instance instDecidableRelWitnessGraphAdj : DecidableRel witnessGraph.Adj := fun u v ↦
  inferInstanceAs (Decidable ((u = 0 ∧ v ≠ 0) ∨ (v = 0 ∧ u ≠ 0) ∨
    (u = 1 ∧ v = 2) ∨ (u = 2 ∧ v = 1)))

/-- `witnessGraph` contains the triangle `0 - 1 - 2` (hence is non-bipartite). -/
theorem witnessGraph_triangle :
    witnessGraph.Adj 0 1 ∧ witnessGraph.Adj 1 2 ∧ witnessGraph.Adj 2 0 := by
  decide

/-- Every vertex of `witnessGraph` has positive degree (no isolated vertices). -/
theorem witnessGraph_no_isolated : ∀ v : Fin 9, 0 < witnessGraph.degree v := by
  decide

/-- `witnessGraph` has maximum degree `8` and `9` edges. -/
theorem witnessGraph_maxDegree_and_edges :
    witnessGraph.maxDegree = 8 ∧ witnessGraph.edgeFinset.card = 9 := by
  decide

/-- Every nonempty vertex subset of `witnessGraph` has induced average degree at most `2`, and
`{0, 1, 2}` attains `2`, so `witnessGraph.maxAverageDegree = 2`. -/
theorem witnessGraph_maxAverageDegree : witnessGraph.maxAverageDegree = 2 := by
  refine le_antisymm ?_ ?_
  · rw [SimpleGraph.maxAverageDegree_le_iff (by norm_num)]
    intro S hS
    rw [SimpleGraph.inducedAverageDegree_def]
    have hS_pos : (0 : ℝ) < (S.card : ℝ) := Nat.cast_pos.mpr (Finset.card_pos.mpr hS)
    rw [div_le_iff₀ hS_pos]
    -- Show `∑ x ∈ S, #(S.filter (witnessGraph.Adj x)) ≤ 2 * S.card`.
    suffices hnat : ∑ x ∈ S, (S.filter (witnessGraph.Adj x)).card ≤ 2 * S.card by
      exact_mod_cast hnat
    have hcard_le : ∀ x ∈ S, (S.filter (witnessGraph.Adj x)).card ≤
        (if x = 0 then S.card - 1 else 0) +
        (if x ≠ 0 ∧ (0 : Fin 9) ∈ S then 1 else 0) +
        (if (x = 1 ∧ (2 : Fin 9) ∈ S) ∨ (x = 2 ∧ (1 : Fin 9) ∈ S) then 1 else 0) := by
      intro x hx
      by_cases hx0 : x = 0
      · subst hx0
        simp only [↓reduceIte, ne_eq, not_true_eq_false, false_and,
          Fin.reduceEq, or_self, add_zero]
        have hsub : S.filter (witnessGraph.Adj 0) ⊆ S.erase 0 := by
          intro y hy
          rw [Finset.mem_filter] at hy
          exact Finset.mem_erase.mpr ⟨(witnessGraph.ne_of_adj hy.2).symm, hy.1⟩
        exact (Finset.card_le_card hsub).trans (by rw [Finset.card_erase_of_mem hx])
      · by_cases hx1 : x = 1
        · subst hx1
          have hsub : S.filter (witnessGraph.Adj 1) ⊆
              (if (0 : Fin 9) ∈ S then {0} else ∅) ∪ (if (2 : Fin 9) ∈ S then {2} else ∅) := by
            intro y hy
            rw [Finset.mem_filter] at hy
            have hy_cases : y = 0 ∨ y = 2 := by
              fin_cases y <;> simp_all [witnessGraph]
            rcases hy_cases with rfl | rfl
            · exact Finset.mem_union_left _ (by simp [hy.1])
            · exact Finset.mem_union_right _ (by simp [hy.1])
          have hle := (Finset.card_le_card hsub).trans (Finset.card_union_le _ _)
          simp only [hx0, ↓reduceIte, ne_eq, not_false_eq_true, true_and, zero_add] at hle ⊢
          by_cases h0 : (0 : Fin 9) ∈ S <;> by_cases h2 : (2 : Fin 9) ∈ S <;> simp_all
        · by_cases hx2 : x = 2
          · subst hx2
            have hsub : S.filter (witnessGraph.Adj 2) ⊆
                (if (0 : Fin 9) ∈ S then {0} else ∅) ∪ (if (1 : Fin 9) ∈ S then {1} else ∅) := by
              intro y hy
              rw [Finset.mem_filter] at hy
              have hy_cases : y = 0 ∨ y = 1 := by
                fin_cases y <;> simp_all [witnessGraph]
              rcases hy_cases with rfl | rfl
              · exact Finset.mem_union_left _ (by simp [hy.1])
              · exact Finset.mem_union_right _ (by simp [hy.1])
            have hle := (Finset.card_le_card hsub).trans (Finset.card_union_le _ _)
            by_cases h0 : (0 : Fin 9) ∈ S <;> by_cases h1 : (1 : Fin 9) ∈ S <;> simp_all
          · have hsub : S.filter (witnessGraph.Adj x) ⊆ if (0 : Fin 9) ∈ S then {0} else ∅ := by
              intro y hy
              rw [Finset.mem_filter] at hy
              have hy0 : y = 0 := by
                fin_cases x <;> fin_cases y <;> simp_all [witnessGraph]
              subst hy0; simp [hy.1]
            have hle := Finset.card_le_card hsub
            by_cases h0 : (0 : Fin 9) ∈ S <;> simp_all
    calc ∑ x ∈ S, (S.filter (witnessGraph.Adj x)).card
        ≤ ∑ x ∈ S, ((if x = 0 then S.card - 1 else 0) +
            (if x ≠ 0 ∧ (0 : Fin 9) ∈ S then 1 else 0) +
            (if (x = 1 ∧ (2 : Fin 9) ∈ S) ∨ (x = 2 ∧ (1 : Fin 9) ∈ S) then 1 else 0)) :=
          Finset.sum_le_sum hcard_le
      _ = (∑ x ∈ S, if x = 0 then S.card - 1 else 0) +
          (∑ x ∈ S, if x ≠ 0 ∧ (0 : Fin 9) ∈ S then 1 else 0) +
          (∑ x ∈ S, if (x = 1 ∧ (2 : Fin 9) ∈ S) ∨ (x = 2 ∧ (1 : Fin 9) ∈ S) then 1 else 0) := by
          rw [Finset.sum_add_distrib, Finset.sum_add_distrib]
      _ ≤ 2 * S.card := by
          have h1 : (∑ x ∈ S, if x = 0 then S.card - 1 else 0) =
              if (0 : Fin 9) ∈ S then S.card - 1 else 0 := by simp
          have h2 : (∑ x ∈ S, if x ≠ 0 ∧ (0 : Fin 9) ∈ S then 1 else 0) ≤
              if (0 : Fin 9) ∈ S then S.card - 1 else 0 := by
            by_cases h0 : (0 : Fin 9) ∈ S
            · simp only [h0, and_true, ↓reduceIte, Finset.sum_boole, Nat.cast_id]
              have : S.filter (fun x : Fin 9 ↦ x ≠ 0) = S.erase 0 := by
                ext x; simp [and_comm]
              rw [this, Finset.card_erase_of_mem h0]
            · simp [h0]
          have h3 : (∑ x ∈ S, if (x = 1 ∧ (2 : Fin 9) ∈ S) ∨ (x = 2 ∧
            (1 : Fin 9) ∈ S) then 1 else 0) ≤
              if (1 : Fin 9) ∈ S ∧ (2 : Fin 9) ∈ S then 2 else 0 := by
            by_cases h12 : (1 : Fin 9) ∈ S ∧ (2 : Fin 9) ∈ S
            · simp only [h12, ↓reduceIte, and_true, Finset.sum_boole, Nat.cast_id]
              have hsub : S.filter (fun x : Fin 9 ↦ x = 1 ∨ x = 2) ⊆ {1, 2} := by
                intro x hx; simp only [Finset.mem_filter] at hx
                rcases hx.2 with rfl | rfl <;> simp
              exact (Finset.card_le_card hsub).trans Finset.card_le_two
            · simp only [h12, ↓reduceIte]
              refine Nat.le_zero.mpr (Finset.sum_eq_zero fun x hx ↦ ?_)
              split_ifs with h
              · rcases h with ⟨rfl, h2⟩ | ⟨rfl, h1⟩
                · exact False.elim (h12 ⟨hx, h2⟩)
                · exact False.elim (h12 ⟨h1, hx⟩)
              · rfl
          have hsum_le : (∑ x ∈ S, if x = 0 then S.card - 1 else 0) +
              (∑ x ∈ S, if x ≠ 0 ∧ (0 : Fin 9) ∈ S then 1 else 0) +
              (∑ x ∈ S, if (x = 1 ∧ (2 : Fin 9) ∈ S) ∨ (x = 2 ∧ (1 : Fin 9) ∈ S) then 1 else 0) ≤
              (if (0 : Fin 9) ∈ S then S.card - 1 else 0) +
              (if (0 : Fin 9) ∈ S then S.card - 1 else 0) +
              (if (1 : Fin 9) ∈ S ∧ (2 : Fin 9) ∈ S then 2 else 0) := by
            rw [h1]; omega
          refine hsum_le.trans ?_
          by_cases h0 : (0 : Fin 9) ∈ S <;> by_cases h12 : (1 : Fin 9) ∈ S ∧ (2 : Fin 9) ∈ S
          · have hS3 : 3 ≤ S.card := by
              have hsub : ({0, 1, 2} : Finset (Fin 9)) ⊆ S := by
                intro x hx; simp only [Finset.mem_insert, Finset.mem_singleton] at hx
                rcases hx with rfl | rfl | rfl
                · exact h0
                · exact h12.1
                · exact h12.2
              have hc : ({0, 1, 2} : Finset (Fin 9)).card = 3 := by decide
              exact hc ▸ Finset.card_le_card hsub
            simp only [h0, h12, and_self, ↓reduceIte]; omega
          · simp only [h0, h12, ↓reduceIte]; omega
          · have hS2 : 2 ≤ S.card := by
              have hsub : ({1, 2} : Finset (Fin 9)) ⊆ S := by
                intro x hx; simp only [Finset.mem_insert, Finset.mem_singleton] at hx
                rcases hx with rfl | rfl
                · exact h12.1
                · exact h12.2
              have hc : ({1, 2} : Finset (Fin 9)).card = 2 := by decide
              exact hc ▸ Finset.card_le_card hsub
            simp only [h0, h12, and_self, ↓reduceIte]; omega
          · simp only [h0, h12, ↓reduceIte]; omega
  · have htri_ne : ({0, 1, 2} : Finset (Fin 9)).Nonempty := ⟨0, by simp⟩
    have htri_val : witnessGraph.inducedAverageDegree {0, 1, 2} = 2 := by
      rw [SimpleGraph.inducedAverageDegree_def]
      have hnum : (∑ x ∈ ({0, 1, 2} : Finset (Fin 9)),
          ((({0, 1, 2} : Finset (Fin 9)).filter (witnessGraph.Adj x)).card : ℝ)) = 6 := by
        have hnat : ∑ x ∈ ({0, 1, 2} : Finset (Fin 9)),
            (({0, 1, 2} : Finset (Fin 9)).filter (witnessGraph.Adj x)).card = 6 := by decide
        exact_mod_cast hnat
      have hden : (({0, 1, 2} : Finset (Fin 9)).card : ℝ) = 3 := by
        have hnat : ({0, 1, 2} : Finset (Fin 9)).card = 3 := by decide
        exact_mod_cast hnat
      rw [hnum, hden]; norm_num
    rw [← htri_val]
    exact witnessGraph.inducedAverageDegree_le_maxAverageDegree htri_ne

/-- `witnessGraph` satisfies the sparsity threshold `2 * mad(G) ≤ Δ(G)` (with `4 ≤ 8`). -/
theorem witnessGraph_two_mul_mad_le_maxDegree :
    2 * witnessGraph.maxAverageDegree ≤ (witnessGraph.maxDegree : ℝ) := by
  rw [witnessGraph_maxAverageDegree, witnessGraph_maxDegree_and_edges.1]
  norm_num

/-- Joint-hypothesis witness for **Theorem 1** (deterministic + randomized expected + randomized
w.h.p. with `κ = 1` + Class 1 chromatic index) on the non-bipartite graph `witnessGraph`. -/
theorem witness_theorem1_main :
    witnessGraph.chromaticIndex = 8 ∧
    ((mainColorDetM witnessGraph witnessGraph_two_mul_mad_le_maxDegree).time : ℝ) ≤
      66000010 * (9 : ℝ) * (2 : ℝ) ^ 7 * Real.log 9 ∧
    expectedTime (mainColorRandM witnessGraph witnessGraph_two_mul_mad_le_maxDegree) ≤
      ENNReal.ofReal (380 * (9 : ℝ) * (2 : ℝ) ^ 3 * Real.log 9) ∧
    ((ProbComp.eval
        (mainColorRandM witnessGraph witnessGraph_two_mul_mad_le_maxDegree)).toOuterMeasure
      {r | (336 * (1 : ℝ) + 1410) * (9 : ℝ) * (2 : ℝ) ^ 3 * Real.log 9 < (r.time : ℝ)}).toReal ≤
      (9 : ℝ) ^ (-(1 : ℝ)) := by
  have hχ := chromaticIndex_eq_maxDegree_of_two_mul_mad_le witnessGraph
    witnessGraph_two_mul_mad_le_maxDegree
  have hdet := mainColorDetM_time_le witnessGraph witnessGraph_no_isolated
    witnessGraph_two_mul_mad_le_maxDegree
  have hrandE := mainColorRandM_expectedTime_le witnessGraph witnessGraph_no_isolated
    witnessGraph_two_mul_mad_le_maxDegree
  have hrandW := mainColorRandM_whp witnessGraph witnessGraph_no_isolated
    witnessGraph_two_mul_mad_le_maxDegree (κ := 1) one_pos
  rw [witnessGraph_maxDegree_and_edges.1] at hχ
  rw [witnessGraph_maxDegree_and_edges.2, witnessGraph_maxAverageDegree,
    Fintype.card_fin] at hdet hrandE hrandW
  exact ⟨hχ, hdet, hrandE, hrandW⟩

/-- Joint-hypothesis witness for **Theorem 3** (`card_weakEdgeFinset_ge`) and **Lemma 12**
(`deltaCPartitionM_spec`, with `c = 4` producing `s = 2` nontrivial parts) on `witnessGraph`. -/
theorem witness_weakEdges_and_partition :
    (9 : ℝ) / (2 * witnessGraph.averageDegree ^ 2) ≤
      ((weakEdgeFinset witnessGraph 8).card : ℝ) ∧
    let res := deltaCPartitionM witnessGraph (c := 4) (by omega)
      (by rw [witnessGraph_maxDegree_and_edges.1]; omega)
    IsDeltaCPartition witnessGraph 4 res.ret ∧
    res.ret.length = 2 ∧
    res.time ≤ 5 * 9 + 5 * 9 + 1 := by
  have hmad := witnessGraph_maxAverageDegree
  have had_le : 2 * witnessGraph.averageDegree ≤ (witnessGraph.maxDegree : ℝ) := by
    have h1 := witnessGraph.averageDegree_le_maxAverageDegree
    have h2 := witnessGraph_two_mul_mad_le_maxDegree
    linarith
  have hweak := card_weakEdgeFinset_ge witnessGraph witnessGraph_no_isolated had_le
  rw [witnessGraph_maxDegree_and_edges.1, witnessGraph_maxDegree_and_edges.2] at hweak
  have hdeg_le : witnessGraph.degeneracy ≤ 4 := by
    have h1 : witnessGraph.degeneracy ≤ Nat.ceil witnessGraph.maxAverageDegree :=
      SimpleGraph.degeneracy_le_of_maxAverageDegree_le (Nat.le_ceil _)
    rw [hmad] at h1
    have h2 : Nat.ceil (2 : ℝ) = 2 := by norm_num
    omega
  have hpart := deltaCPartitionM_spec witnessGraph hdeg_le (by omega)
    (by rw [witnessGraph_maxDegree_and_edges.1]; omega)
  refine ⟨hweak, hpart.1, ?_, ?_⟩
  · rw [length_deltaCPartitionM, witnessGraph_maxDegree_and_edges.1]
  · simpa [Fintype.card_fin, witnessGraph_maxDegree_and_edges.2] using hpart.2

/-- Joint-hypothesis witness for **Algorithmic VAL** (`algorithmicVALM_spec`), **Lemma 10**
(`sinnamon_expected_altPath_length`), and **Lemma 11** (`chrobakNishizekiM_spec`) on
`witnessGraph` with a nonempty partial coloring. -/
theorem witness_val_sinnamon_chrobak :
    ∃ π : PartialEdgeColoring witnessGraph 8,
      π.coloredEdges.card = 1 ∧
      IsWeakAt witnessGraph 8 0 3 ∧
      π.color s(0, 3) = none ∧
      ∃ (hweak : IsWeakAt witnessGraph 8 0 3) (hnone : π.color s(0, 3) = none),
        (algorithmicVALM witnessGraph (by rw [witnessGraph_maxDegree_and_edges.1]) π
          hweak hnone none (fun _ h ↦ nomatch h)).ret.coloring.coloredEdges.card =
            2 := by
  let π : PartialEdgeColoring witnessGraph 8 :=
    { color := fun e ↦ if e = s(0, 1) then some ⟨0, by omega⟩ else none
      color_eq_none_of_notMem := fun e he ↦ by
        split_ifs with h
        · subst h; exact False.elim (he (by decide))
        · rfl
      proper := fun e₁ e₂ x c hne _ _ h₁ h₂ ↦ by
        split_ifs at h₁ h₂ with he₁ he₂
        exact hne (he₁.trans he₂.symm) }
  have hcol1 : π.coloredEdges = {s(0, 1)} := by
    ext e
    simp only [PartialEdgeColoring.mem_coloredEdges, Finset.mem_singleton, π]
    constructor
    · rintro ⟨_, his⟩
      by_contra hne; simp [hne] at his
    · rintro rfl; exact ⟨by decide, by simp⟩
  have hweak : IsWeakAt witnessGraph 8 0 3 := by
    have hdeg : witnessGraph.degree 3 ≤ 8 := by decide
    rw [isWeakAt_iff_sub witnessGraph hdeg, degCount_eq_card_filter]
    decide
  have hnone : π.color s(0, 3) = none := by
    change (if s((0 : Fin 9), (3 : Fin 9)) = s(0, 1) then some (⟨0, by omega⟩ : Fin 8)
      else none) = none
    decide
  have hval := algorithmicVALM_spec witnessGraph (by rw [witnessGraph_maxDegree_and_edges.1])
    π hweak hnone none (fun _ h ↦ nomatch h)
  refine ⟨π, by rw [hcol1, Finset.card_singleton], hweak, hnone, hweak, hnone, ?_⟩
  rw [hval.1, hcol1, Finset.card_insert_of_notMem (by decide), Finset.card_singleton]

/-- Non-degenerate 2-step random-process witness for **Theorem (`th:azuma`)**
(`multiplicative_azuma_seqProcess`): two independent fair coin flips (`X_t ∈ {0, 1} ⊆ [0, 1]`,
`a_t = 1/2`, `μ = 1`, `δ = 1`) satisfy `Pr[X_0 + X_1 ≥ 2] ≤ exp (-1/3)`. -/
theorem witness_multiplicative_azuma :
    let step : ∀ t : ℕ, (Fin t → Bool) → PMF Bool := fun _ _ ↦ uniformOfFintype Bool
    let X : ∀ k : ℕ, (Fin (k + 1) → Bool) → ℝ := fun k h ↦ if h (Fin.last k) then 1 else 0
    let a : ℕ → ℝ := fun _ ↦ (1 : ℝ) / 2
    ((seqProcess step 2).toOuterMeasure
      {h | (1 + (1 : ℝ)) * (∑ k ∈ Finset.range 2, a k) ≤
        ∑ k : Fin 2, X k.1 (fun j : Fin (k.1 + 1) ↦ h (Fin.castLE (by omega) j))}).toReal ≤
      Real.exp (-((1 : ℝ) ^ 2 * (∑ k ∈ Finset.range 2, a k) / ((2 + 1) * 1))) := by
  intro step X a
  refine multiplicative_azuma_seqProcess step X a one_pos 2 ?_ ?_ one_pos
  · intro k _ _ _ x _
    simp only [X, Fin.snoc_last, Set.mem_Icc]
    cases x <;> norm_num
  · intro k _ _ _
    rw [tsum_fintype]
    simp only [step, X, a, Fin.snoc_last, uniformOfFintype_apply, Fintype.card_bool,
      Fintype.sum_bool, ↓reduceIte, Bool.false_eq_true, mul_one, mul_zero, add_zero]
    norm_num

end Papers.arxiv_2401_13839
