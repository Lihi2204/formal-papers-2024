module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: John Haslegrave, "The extremal generalised
   Randić index for a given degree range", arXiv:2402.01346 (v2),
   https://arxiv.org/abs/2402.01346v2. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4 (licensed under Apache-2.0); no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.Combinatorics.TopologicalIndex.Randic
public import Mathlib.Combinatorics.SimpleGraph.Hasse
public import Papers.arxiv_2402_01346.GeneralRandicKernel

/-!
# Threshold-Reversal Counterexamples and Boundary Witnesses (`arxiv-2402.01346`)

Machine-checked counterexamples and boundary equality witnesses on genuine finite simple graphs
for the generalised Randić index classification in `arXiv:2402.01346v2` (Section 2):

1. **Threshold-reversal statement discrepancies**:
   With `c = Δ / δ > 1`, the stated regime bounds exchange `log_c((1 + c) / (2 * c))` and
   `log_c(2 / (1 + c))` relative to `Papers.arxiv_2402_01346.randicLowerThreshold` and
   `Papers.arxiv_2402_01346.randicUpperThreshold`. We prove that for every `0 < δ < Δ`, the stated
   middle interval `[log_c((1 + c) / (2 * c)), log_c(2 / (1 + c))]` is empty
   (`Papers.arxiv_2402_01346.not_literal_theorem3_middle_regime_nonempty`), and that `K_{1, 2}`
   (`completeBipartiteGraph (Fin 1) (Fin 2)`) at `δ = 1`, `Δ = 2`, `α = -1 / 2` strictly refutes
   both the stated lower-regime bound
   (`Papers.arxiv_2402_01346.counterexample_literal_theorem3_part1`,
   `Papers.arxiv_2402_01346.not_literal_theorem3_part1`) and the stated upper-regime bound
   (`Papers.arxiv_2402_01346.counterexample_literal_theorem3_part3`,
   `Papers.arxiv_2402_01346.not_literal_theorem3_part3`).
   We also exhibit the non-convexity of `y ↦ randicInvKernel (-1 / 3) 1 y` on `[1, 27]` inside
   the upper-middle regime (`Papers.arxiv_2402_01346.not_convexOn_randicInvKernel_right`).
2. **Concrete boundary mixed-graph witnesses**:
   Why the boundary exponents `α = randicLowerThreshold δ Δ` and `α = randicUpperThreshold δ Δ` are
   excluded from structural uniqueness (`Δ`-regular, `(δ, Δ)`-biregular, or `δ`-regular):
   - At the lower boundary `α = randicLowerThreshold 1 2 = Real.logb 2 (2 / 3)` (`δ = 1`, `Δ = 2`),
     `pathGraph 4` (`P₄`) has `minDegree = 1`, `maxDegree = 2`, achieves exact equality with both
     the `2`-regular and `(1, 2)`-biregular bounds (`16 / 9`), and is neither `2`-regular nor
     `(1, 2)`-biregular (`Papers.arxiv_2402_01346.lower_boundary_witness_pathGraph_four`).
   - At the upper boundary `α = randicUpperThreshold 1 2 = Real.logb 2 (3 / 4)` (`δ = 1`, `Δ = 2`),
     `(⊤ : SimpleGraph (Fin 2)) ⊕g completeBipartiteGraph (Fin 1) (Fin 2)` (`K₂ ⊔ K₁,₂`) has
     `minDegree = 1`, `maxDegree = 2`, achieves exact equality with both the `1`-regular and
     `(1, 2)`-biregular bounds (`5 / 2`), and is neither `1`-regular nor `(1, 2)`-biregular
     (`Papers.arxiv_2402_01346.upper_boundary_witness_top_two_sum_completeBipartite_one_two`).

## Main declarations

- `Papers.arxiv_2402_01346.not_literal_theorem3_middle_regime_nonempty`
- `Papers.arxiv_2402_01346.counterexample_literal_theorem3_part1`
- `Papers.arxiv_2402_01346.not_literal_theorem3_part1`
- `Papers.arxiv_2402_01346.counterexample_literal_theorem3_part3`
- `Papers.arxiv_2402_01346.not_literal_theorem3_part3`
- `Papers.arxiv_2402_01346.not_convexOn_randicInvKernel_right`
- `Papers.arxiv_2402_01346.lower_boundary_witness_pathGraph_four`
- `Papers.arxiv_2402_01346.upper_boundary_witness_top_two_sum_completeBipartite_one_two`

## Source correspondence

Corresponds to `randic-short-v2.tex` (`arXiv:2402.01346v2`, Section 2, lines 60–85), providing
machine-checked counterexamples for the threshold-reversal and convexity discrepancies and
mixed-graph equality witnesses at both regime boundaries (see `README.md`, `## Formalization
Notes`).
-/

@[expose] public section

namespace Papers.arxiv_2402_01346

open SimpleGraph

/-! ### 1. Threshold-Reversal Counterexamples -/

section ThresholdReversal

private lemma sum_degree_inl {V W : Type*} {G : SimpleGraph V} {H : SimpleGraph W} (v : V)
    [Fintype ((G ⊕g H).neighborSet (.inl v))] [Fintype (G.neighborSet v)] :
    (G ⊕g H).degree (.inl v) = G.degree v := by
  rw [← ncard_neighborSet, neighborSet_sum_inl,
    Set.ncard_image_of_injective _ Sum.inl_injective, ncard_neighborSet]

private lemma sum_degree_inr {V W : Type*} {G : SimpleGraph V} {H : SimpleGraph W} (w : W)
    [Fintype ((G ⊕g H).neighborSet (.inr w))] [Fintype (H.neighborSet w)] :
    (G ⊕g H).degree (.inr w) = H.degree w := by
  rw [← ncard_neighborSet, neighborSet_sum_inr,
    Set.ncard_image_of_injective _ Sum.inr_injective, ncard_neighborSet]

private lemma k12_stats [DecidableRel (completeBipartiteGraph (Fin 1) (Fin 2)).Adj] :
    (completeBipartiteGraph (Fin 1) (Fin 2)).minDegree = 1 ∧
      (completeBipartiteGraph (Fin 1) (Fin 2)).maxDegree = 2 ∧
      Fintype.card (Fin 1 ⊕ Fin 2) = 3 ∧
      (completeBipartiteGraph (Fin 1) (Fin 2)).generalRandicIndex (-1 / 2) = Real.sqrt 2 ∧
      Real.sqrt 2 < (3 / 2 : ℝ) := by
  have hmin : (completeBipartiteGraph (Fin 1) (Fin 2)).minDegree = 1 := by
    rw [minDegree_completeBipartiteGraph (by norm_num) (by norm_num)]
    norm_num
  have hmax : (completeBipartiteGraph (Fin 1) (Fin 2)).maxDegree = 2 := by
    rw [maxDegree_completeBipartiteGraph (by norm_num) (by norm_num)]
    norm_num
  have hcard : Fintype.card (Fin 1 ⊕ Fin 2) = 3 := by simp
  have hrand :
      (completeBipartiteGraph (Fin 1) (Fin 2)).generalRandicIndex (-1 / 2) = Real.sqrt 2 := by
    rw [← randicIndex_def, randicIndex_completeBipartiteGraph_one_two]
  have hsqrt : Real.sqrt 2 < (3 / 2 : ℝ) := by
    rw [Real.sqrt_lt' (by norm_num)]
    norm_num
  exact ⟨hmin, hmax, hcard, hrand, hsqrt⟩

/-- For every `0 < δ < Δ` with `c = Δ / δ`, we have
`Real.logb c (2 / (1 + c)) < Real.logb c ((1 + c) / (2 * c))`, so the literal middle-regime
interval `[log_c((1 + c) / (2 * c)), log_c(2 / (1 + c))]` is empty. -/
theorem not_literal_theorem3_middle_regime_nonempty {δ Δ : ℝ} (hδ : 0 < δ) (hδΔ : δ < Δ) :
    Real.logb (Δ / δ) (2 / (1 + Δ / δ)) < Real.logb (Δ / δ) ((1 + Δ / δ) / (2 * (Δ / δ))) ∧
      ¬ ∃ α : ℝ,
        Real.logb (Δ / δ) ((1 + Δ / δ) / (2 * (Δ / δ))) ≤ α ∧
          α ≤ Real.logb (Δ / δ) (2 / (1 + Δ / δ)) := by
  have hlt :
      Real.logb (Δ / δ) (2 / (1 + Δ / δ)) < Real.logb (Δ / δ) ((1 + Δ / δ) / (2 * (Δ / δ))) := by
    rw [← randicLowerThreshold_def, ← randicUpperThreshold_def]
    exact randicLowerThreshold_lt_randicUpperThreshold hδ hδΔ
  exact ⟨hlt, fun ⟨_, h1, h2⟩ ↦ hlt.not_ge (h1.trans h2)⟩

/-- Concrete counterexample to the literal lower-regime bound (`α ≤ log_c((1 + c) / (2 * c))`):
for `δ = 1`, `Δ = 2`, `α = -1 / 2`, and `G = completeBipartiteGraph (Fin 1) (Fin 2)`, we have
`G.minDegree = 1`, `G.maxDegree = 2`, `|V| = 3`, `-1 / 2 ≤ Real.logb 2 ((1 + 2) / (2 * 2))`, and
`G.generalRandicIndex (-1 / 2) = √2 < 3 / 2 = 2^(1 + 2*(-1/2)) / 2 * 3`. -/
theorem counterexample_literal_theorem3_part1
    [DecidableRel (completeBipartiteGraph (Fin 1) (Fin 2)).Adj] :
    (completeBipartiteGraph (Fin 1) (Fin 2)).minDegree = 1 ∧
      (completeBipartiteGraph (Fin 1) (Fin 2)).maxDegree = 2 ∧
      Fintype.card (Fin 1 ⊕ Fin 2) = 3 ∧
      (completeBipartiteGraph (Fin 1) (Fin 2)).generalRandicIndex (-1 / 2) = Real.sqrt 2 ∧
      (-1 / 2 : ℝ) ≤ Real.logb 2 ((1 + 2) / (2 * 2)) ∧
      (completeBipartiteGraph (Fin 1) (Fin 2)).generalRandicIndex (-1 / 2) <
        ((2 : ℝ) ^ (1 + 2 * (-1 / 2 : ℝ)) / 2) * (Fintype.card (Fin 1 ⊕ Fin 2) : ℝ) := by
  obtain ⟨hmin, hmax, hcard, hrand, hsqrt⟩ := k12_stats
  have hα : (-1 / 2 : ℝ) ≤ Real.logb 2 ((1 + 2) / (2 * 2)) := by
    have hlt := neg_half_lt_randicUpperThreshold (δ := 1) (Δ := 2) (by norm_num) (by norm_num)
    rw [randicUpperThreshold_def] at hlt
    norm_num at hlt ⊢
    exact hlt.le
  have hlt :
      (completeBipartiteGraph (Fin 1) (Fin 2)).generalRandicIndex (-1 / 2) <
        ((2 : ℝ) ^ (1 + 2 * (-1 / 2 : ℝ)) / 2) * (Fintype.card (Fin 1 ⊕ Fin 2) : ℝ) := by
    rw [hrand, hcard]
    have hexp : (1 + 2 * (-1 / 2 : ℝ)) = 0 := by ring
    rw [hexp, Real.rpow_zero]
    norm_num
    exact hsqrt
  exact ⟨hmin, hmax, hcard, hrand, hα, hlt⟩

/-- Universal refutation of the literal lower-regime inequality: `α ≤ log_c((1 + c) / (2 * c))`
does not imply `(Δ : ℝ) ^ (1 + 2 * α) / 2 * |V| ≤ G.generalRandicIndex α` for all finite graphs
with `0 < δ < Δ`, `δ ≤ G.minDegree`, and `G.maxDegree ≤ Δ`. -/
theorem not_literal_theorem3_part1 :
    ¬ ∀ (δ Δ : ℕ), 0 < δ → δ < Δ →
      ∀ (V : Type) [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj],
        δ ≤ G.minDegree → G.maxDegree ≤ Δ →
          ∀ α : ℝ,
            α ≤ Real.logb ((Δ : ℝ) / δ) ((1 + (Δ : ℝ) / δ) / (2 * ((Δ : ℝ) / δ))) →
              ((Δ : ℝ) ^ (1 + 2 * α) / 2) * (Fintype.card V : ℝ) ≤ G.generalRandicIndex α := by
  classical
  intro h
  obtain ⟨hmin, hmax, _, _, hα, hlt⟩ := counterexample_literal_theorem3_part1
  have hspec := h 1 2 (by norm_num) (by norm_num) (Fin 1 ⊕ Fin 2)
    (completeBipartiteGraph (Fin 1) (Fin 2)) (by omega) (by omega) (-1 / 2) (by
      simpa using hα)
  norm_num at hspec hlt
  linarith

/-- Concrete counterexample to the literal upper-regime bound (`log_c(2 / (1 + c)) ≤ α`):
for `δ = 1`, `Δ = 2`, `α = -1 / 2`, and `G = completeBipartiteGraph (Fin 1) (Fin 2)`, we have
`G.minDegree = 1`, `G.maxDegree = 2`, `|V| = 3`, `Real.logb 2 (2 / (1 + 2)) ≤ -1 / 2`, and
`G.generalRandicIndex (-1 / 2) = √2 < 3 / 2 = 1^(1 + 2*(-1/2)) / 2 * 3`. -/
theorem counterexample_literal_theorem3_part3
    [DecidableRel (completeBipartiteGraph (Fin 1) (Fin 2)).Adj] :
    (completeBipartiteGraph (Fin 1) (Fin 2)).minDegree = 1 ∧
      (completeBipartiteGraph (Fin 1) (Fin 2)).maxDegree = 2 ∧
      Fintype.card (Fin 1 ⊕ Fin 2) = 3 ∧
      (completeBipartiteGraph (Fin 1) (Fin 2)).generalRandicIndex (-1 / 2) = Real.sqrt 2 ∧
      Real.logb 2 (2 / (1 + 2)) ≤ (-1 / 2 : ℝ) ∧
      (completeBipartiteGraph (Fin 1) (Fin 2)).generalRandicIndex (-1 / 2) <
        ((1 : ℝ) ^ (1 + 2 * (-1 / 2 : ℝ)) / 2) * (Fintype.card (Fin 1 ⊕ Fin 2) : ℝ) := by
  obtain ⟨hmin, hmax, hcard, hrand, hsqrt⟩ := k12_stats
  have hα : Real.logb 2 (2 / (1 + 2)) ≤ (-1 / 2 : ℝ) := by
    have hlt := randicLowerThreshold_lt_neg_half (δ := 1) (Δ := 2) (by norm_num) (by norm_num)
    rw [randicLowerThreshold_def] at hlt
    norm_num at hlt ⊢
    exact hlt.le
  have hlt :
      (completeBipartiteGraph (Fin 1) (Fin 2)).generalRandicIndex (-1 / 2) <
        ((1 : ℝ) ^ (1 + 2 * (-1 / 2 : ℝ)) / 2) * (Fintype.card (Fin 1 ⊕ Fin 2) : ℝ) := by
    rw [hrand, hcard]
    have hexp : (1 + 2 * (-1 / 2 : ℝ)) = 0 := by ring
    rw [hexp, Real.rpow_zero]
    norm_num
    exact hsqrt
  exact ⟨hmin, hmax, hcard, hrand, hα, hlt⟩

/-- Universal refutation of the literal upper-regime inequality: `log_c(2 / (1 + c)) ≤ α`
does not imply `(δ : ℝ) ^ (1 + 2 * α) / 2 * |V| ≤ G.generalRandicIndex α` for all finite graphs
with `0 < δ < Δ`, `δ ≤ G.minDegree`, and `G.maxDegree ≤ Δ`. -/
theorem not_literal_theorem3_part3 :
    ¬ ∀ (δ Δ : ℕ), 0 < δ → δ < Δ →
      ∀ (V : Type) [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj],
        δ ≤ G.minDegree → G.maxDegree ≤ Δ →
          ∀ α : ℝ,
            Real.logb ((Δ : ℝ) / δ) (2 / (1 + (Δ : ℝ) / δ)) ≤ α →
              ((δ : ℝ) ^ (1 + 2 * α) / 2) * (Fintype.card V : ℝ) ≤ G.generalRandicIndex α := by
  classical
  intro h
  obtain ⟨hmin, hmax, _, _, hα, hlt⟩ := counterexample_literal_theorem3_part3
  have hspec := h 1 2 (by norm_num) (by norm_num) (Fin 1 ⊕ Fin 2)
    (completeBipartiteGraph (Fin 1) (Fin 2)) (by omega) (by omega) (-1 / 2) (by
      simpa using hα)
  norm_num at hspec hlt
  linarith

/-- On `-1 / 2 ≤ α < 0`, the larger-coordinate slice `y ↦ randicInvKernel α x y` need not be
convex on `[x, Δ]`: at `δ = 1`, `Δ = 27`, `x = 1`, and `α = -1 / 3` (which lies strictly in
`[-1 / 2, randicUpperThreshold 1 27]`), `y ↦ randicInvKernel (-1 / 3) 1 y` fails convexity on
`Set.Icc 1 27`. -/
theorem not_convexOn_randicInvKernel_right :
    (-1 / 2 : ℝ) ≤ -1 / 3 ∧ (-1 / 3 : ℝ) < randicUpperThreshold 1 27 ∧
      ¬ ConvexOn ℝ (Set.Icc (1 : ℝ) 27) (fun y ↦ randicInvKernel (-1 / 3) 1 y) := by
  refine ⟨by norm_num, ?_, ?_⟩
  · rw [randicUpperThreshold_def]
    norm_num
    rw [Real.lt_logb_iff_rpow_lt (by norm_num) (by norm_num)]
    have h27 : (27 : ℝ) ^ (-(1 / 3 : ℝ)) = 1 / 3 := by
      rw [show (27 : ℝ) = (3 : ℝ) ^ (3 : ℕ) by norm_num, ← Real.rpow_natCast (3 : ℝ) 3,
        ← Real.rpow_mul (by norm_num)]
      norm_num
    rw [h27]
    norm_num
  · intro hconv
    have hmem8 : (8 : ℝ) ∈ Set.Icc (1 : ℝ) 27 := by norm_num
    have hmem27 : (27 : ℝ) ∈ Set.Icc (1 : ℝ) 27 := by norm_num
    have hineq := hconv.2 hmem8 hmem27
      (by norm_num : (0 : ℝ) ≤ 91 / 152) (by norm_num : (0 : ℝ) ≤ 61 / 152) (by norm_num)
    have hr8 : (8 : ℝ) ^ (1 + (-1 / 3 : ℝ)) = 4 := by
      rw [show (8 : ℝ) = (2 : ℝ) ^ (3 : ℕ) by norm_num, ← Real.rpow_natCast (2 : ℝ) 3,
        ← Real.rpow_mul (by norm_num)]
      norm_num
    have hr27 : (27 : ℝ) ^ (1 + (-1 / 3 : ℝ)) = 9 := by
      rw [show (27 : ℝ) = (3 : ℝ) ^ (3 : ℕ) by norm_num, ← Real.rpow_natCast (3 : ℝ) 3,
        ← Real.rpow_mul (by norm_num)]
      norm_num
    have hr125 : (125 / 8 : ℝ) ^ (1 + (-1 / 3 : ℝ)) = 25 / 4 := by
      rw [show (125 / 8 : ℝ) = (5 / 2 : ℝ) ^ (3 : ℕ) by norm_num,
        ← Real.rpow_natCast (5 / 2 : ℝ) 3, ← Real.rpow_mul (by norm_num)]
      norm_num
    have hcomb : (91 / 152 : ℝ) • (8 : ℝ) + (61 / 152 : ℝ) • (27 : ℝ) = 125 / 8 := by
      simp only [smul_eq_mul]
      norm_num
    rw [hcomb] at hineq
    simp only [randicInvKernel_def, one_mul, smul_eq_mul, hr8, hr27, hr125] at hineq
    norm_num at hineq

end ThresholdReversal

/-! ### 2. Concrete Boundary Mixed-Graph Witnesses -/

section BoundaryWitnesses

private lemma pathGraph_four_degrees :
    (pathGraph 4).degree 0 = 1 ∧ (pathGraph 4).degree 1 = 2 ∧
      (pathGraph 4).degree 2 = 2 ∧ (pathGraph 4).degree 3 = 1 := by
  have h0 : (pathGraph 4).neighborFinset 0 = {1} := by
    ext w
    fin_cases w <;> simp [pathGraph_adj]
  have h1 : (pathGraph 4).neighborFinset 1 = {0, 2} := by
    ext w
    fin_cases w <;> simp [pathGraph_adj]
  have h2 : (pathGraph 4).neighborFinset 2 = {1, 3} := by
    ext w
    fin_cases w <;> simp [pathGraph_adj]
  have h3 : (pathGraph 4).neighborFinset 3 = {2} := by
    ext w
    fin_cases w <;> simp [pathGraph_adj]
  simp only [← card_neighborFinset_eq_degree, h0, h1, h2, h3]
  refine ⟨by decide, by decide, by decide, by decide⟩

private lemma pathGraph_four_edgeFinset :
    (pathGraph 4).edgeFinset = {s(0, 1), s(1, 2), s(2, 3)} := by
  ext e
  induction e using Sym2.ind with | _ u v =>
  fin_cases u <;> fin_cases v <;> simp [pathGraph_adj]

/-- Lower-boundary witness at `δ = 1`, `Δ = 2`, `α = randicLowerThreshold 1 2 = log_2(2 / 3)`:
the 4-vertex path `pathGraph 4` has `minDegree = 1`, `maxDegree = 2`, and achieves exact equality
with both the `2`-regular bound and the `(1, 2)`-biregular bound (`16 / 9`), even though it is
neither `2`-regular nor `(1, 2)`-biregular. -/
theorem lower_boundary_witness_pathGraph_four :
    Real.logb 2 (2 / 3) = randicLowerThreshold 1 2 ∧
      (pathGraph 4).minDegree = 1 ∧
      (pathGraph 4).maxDegree = 2 ∧
      Fintype.card (Fin 4) = 4 ∧
      ¬ (pathGraph 4).IsRegularOfDegree 2 ∧
      ¬ (pathGraph 4).IsBiregularOfDegrees 1 2 ∧
      (pathGraph 4).generalRandicIndex (Real.logb 2 (2 / 3)) =
        ((2 : ℝ) ^ (1 + 2 * Real.logb 2 (2 / 3)) / 2) * 4 ∧
      (pathGraph 4).generalRandicIndex (Real.logb 2 (2 / 3)) =
        ((1 * 2 : ℕ) : ℝ) ^ (1 + Real.logb 2 (2 / 3)) / 3 * 4 := by
  obtain ⟨hd0, hd1, hd2, hd3⟩ := pathGraph_four_degrees
  have hα : Real.logb 2 (2 / 3) = randicLowerThreshold 1 2 := by
    rw [randicLowerThreshold_def]
    norm_num
  have hmin : (pathGraph 4).minDegree = 1 := by
    refine le_antisymm ?_ ?_
    · simpa [hd0] using (pathGraph 4).minDegree_le_degree 0
    · refine le_minDegree_of_forall_le_degree _ _ fun v ↦ ?_
      fin_cases v <;> simp [hd0, hd1, hd2, hd3]
  have hmax : (pathGraph 4).maxDegree = 2 := by
    refine le_antisymm ?_ ?_
    · refine maxDegree_le_of_forall_degree_le _ _ fun v ↦ ?_
      fin_cases v <;> simp [hd0, hd1, hd2, hd3]
    · simpa [hd1] using (pathGraph 4).degree_le_maxDegree 1
  have hcard : Fintype.card (Fin 4) = 4 := by simp
  have hnot_reg : ¬ (pathGraph 4).IsRegularOfDegree 2 := by
    intro h
    have h0 := h 0
    omega
  have hnot_bireg : ¬ (pathGraph 4).IsBiregularOfDegrees 1 2 := by
    intro h
    rw [isBiregularOfDegrees_iff] at h
    have hadj : (pathGraph 4).Adj 1 2 := by simp [pathGraph_adj]
    rcases h.2 hadj with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;> omega
  have hpow2 : (2 : ℝ) ^ Real.logb 2 (2 / 3) = 2 / 3 :=
    Real.rpow_logb (by norm_num) (by norm_num) (by norm_num)
  have hpow4 : (4 : ℝ) ^ Real.logb 2 (2 / 3) = (2 / 3) ^ 2 := by
    rw [show (4 : ℝ) = (2 : ℝ) ^ (2 : ℕ) by norm_num, ← Real.rpow_natCast (2 : ℝ) 2,
      ← Real.rpow_mul (by norm_num), mul_comm, Real.rpow_mul (by norm_num),
      Real.rpow_natCast, hpow2]
  have hval : (pathGraph 4).generalRandicIndex (Real.logb 2 (2 / 3)) = 16 / 9 := by
    rw [generalRandicIndex_eq_sum_edgeFinset, pathGraph_four_edgeFinset]
    rw [Finset.sum_insert (by simp), Finset.sum_insert (by simp), Finset.sum_singleton]
    simp only [Sym2.lift_mk, hd0, hd1, hd2, hd3]
    norm_num
    rw [hpow4]
    norm_num
  have hb1 : ((2 : ℝ) ^ (1 + 2 * Real.logb 2 (2 / 3)) / 2) * 4 = 16 / 9 := by
    rw [Real.rpow_add (by norm_num), Real.rpow_one, mul_comm 2 (Real.logb 2 (2 / 3)),
      Real.rpow_mul (by norm_num), hpow2]
    norm_num
  have hb2 : ((1 * 2 : ℕ) : ℝ) ^ (1 + Real.logb 2 (2 / 3)) / 3 * 4 = 16 / 9 := by
    norm_num
    rw [Real.rpow_add (by norm_num), Real.rpow_one, hpow2]
    norm_num
  exact ⟨hα, hmin, hmax, hcard, hnot_reg, hnot_bireg, hval.trans hb1.symm, hval.trans hb2.symm⟩

/-- Upper-boundary witness at `δ = 1`, `Δ = 2`, `α = randicUpperThreshold 1 2 = log_2(3 / 4)`:
the disjoint union `(⊤ : SimpleGraph (Fin 2)) ⊕g completeBipartiteGraph (Fin 1) (Fin 2)`
(`K₂ ⊔ K₁,₂` on `5` vertices) has `minDegree = 1`, `maxDegree = 2`, and achieves exact equality
with both the `1`-regular bound and the `(1, 2)`-biregular bound (`5 / 2`), even though it is
neither `1`-regular nor `(1, 2)`-biregular. -/
theorem upper_boundary_witness_top_two_sum_completeBipartite_one_two
    [DecidableRel ((⊤ : SimpleGraph (Fin 2)) ⊕g completeBipartiteGraph (Fin 1) (Fin 2)).Adj] :
    Real.logb 2 (3 / 4) = randicUpperThreshold 1 2 ∧
      ((⊤ : SimpleGraph (Fin 2)) ⊕g completeBipartiteGraph (Fin 1) (Fin 2)).minDegree = 1 ∧
      ((⊤ : SimpleGraph (Fin 2)) ⊕g completeBipartiteGraph (Fin 1) (Fin 2)).maxDegree = 2 ∧
      Fintype.card (Fin 2 ⊕ (Fin 1 ⊕ Fin 2)) = 5 ∧
      ¬ ((⊤ : SimpleGraph (Fin 2)) ⊕g completeBipartiteGraph (Fin 1) (Fin 2)).IsRegularOfDegree 1 ∧
      ¬ ((⊤ : SimpleGraph (Fin 2)) ⊕g
          completeBipartiteGraph (Fin 1) (Fin 2)).IsBiregularOfDegrees 1 2 ∧
      ((⊤ : SimpleGraph (Fin 2)) ⊕g completeBipartiteGraph (Fin 1) (Fin 2)).generalRandicIndex
          (Real.logb 2 (3 / 4)) =
        ((1 : ℝ) ^ (1 + 2 * Real.logb 2 (3 / 4)) / 2) * 5 ∧
      ((⊤ : SimpleGraph (Fin 2)) ⊕g completeBipartiteGraph (Fin 1) (Fin 2)).generalRandicIndex
          (Real.logb 2 (3 / 4)) =
        ((1 * 2 : ℕ) : ℝ) ^ (1 + Real.logb 2 (3 / 4)) / 3 * 5 := by
  let H := (⊤ : SimpleGraph (Fin 2)) ⊕g completeBipartiteGraph (Fin 1) (Fin 2)
  have hα : Real.logb 2 (3 / 4) = randicUpperThreshold 1 2 := by
    rw [randicUpperThreshold_def]
    norm_num
  have hdeg_inl : ∀ i : Fin 2, H.degree (.inl i) = 1 := fun i ↦ by
    rw [sum_degree_inl, complete_graph_degree]
    simp
  have hdeg_inr_l : ∀ u : Fin 1, H.degree (.inr (.inl u)) = 2 := fun u ↦ by
    classical
    rw [sum_degree_inr, degree_completeBipartiteGraph_inl]
  have hdeg_inr_r : ∀ v : Fin 2, H.degree (.inr (.inr v)) = 1 := fun v ↦ by
    classical
    rw [sum_degree_inr, degree_completeBipartiteGraph_inr]
  have hmin : H.minDegree = 1 := by
    refine le_antisymm ?_ ?_
    · simpa [hdeg_inl 0] using H.minDegree_le_degree (.inl 0)
    · refine le_minDegree_of_forall_le_degree _ _ fun x ↦ ?_
      rcases x with i | (u | v)
      · rw [hdeg_inl i]
      · rw [hdeg_inr_l u]; norm_num
      · rw [hdeg_inr_r v]
  have hmax : H.maxDegree = 2 := by
    refine le_antisymm ?_ ?_
    · refine maxDegree_le_of_forall_degree_le _ _ fun x ↦ ?_
      rcases x with i | (u | v)
      · rw [hdeg_inl i]; norm_num
      · rw [hdeg_inr_l u]
      · rw [hdeg_inr_r v]; norm_num
    · simpa [hdeg_inr_l 0] using H.degree_le_maxDegree (.inr (.inl 0))
  have hcard : Fintype.card (Fin 2 ⊕ (Fin 1 ⊕ Fin 2)) = 5 := by simp
  have hnot_reg : ¬ H.IsRegularOfDegree 1 := by
    intro h
    have h2 := h (.inr (.inl 0))
    rw [hdeg_inr_l 0] at h2
    omega
  have hnot_bireg : ¬ H.IsBiregularOfDegrees 1 2 := by
    intro h
    rw [isBiregularOfDegrees_iff] at h
    have hadj : H.Adj (.inl 0) (.inl 1) := sum_adj_inl.mpr (by decide)
    rcases h.2 hadj with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;>
      · rw [hdeg_inl 0] at h1
        rw [hdeg_inl 1] at h2
        omega
  have hpow2 : (2 : ℝ) ^ Real.logb 2 (3 / 4) = 3 / 4 :=
    Real.rpow_logb (by norm_num) (by norm_num) (by norm_num)
  have hval : H.generalRandicIndex (Real.logb 2 (3 / 4)) = 5 / 2 := by
    classical
    rw [generalRandicIndex_sum,
      (IsRegularOfDegree.top (V := Fin 2)).generalRandicIndex_eq_card (d := 1) (by decide),
      generalRandicIndex_completeBipartiteGraph_of_pos (by norm_num) (by norm_num)]
    simp only [Fintype.card_fin, Nat.cast_one, Real.one_rpow, Nat.cast_ofNat, one_mul]
    rw [Real.rpow_add (by norm_num), Real.rpow_one, hpow2]
    norm_num
  have hb1 : ((1 : ℝ) ^ (1 + 2 * Real.logb 2 (3 / 4)) / 2) * 5 = 5 / 2 := by
    rw [Real.one_rpow]
    norm_num
  have hb2 : ((1 * 2 : ℕ) : ℝ) ^ (1 + Real.logb 2 (3 / 4)) / 3 * 5 = 5 / 2 := by
    norm_num
    rw [Real.rpow_add (by norm_num), Real.rpow_one, hpow2]
    norm_num
  exact ⟨hα, hmin, hmax, hcard, hnot_reg, hnot_bireg, hval.trans hb1.symm, hval.trans hb2.symm⟩

end BoundaryWitnesses

end Papers.arxiv_2402_01346
