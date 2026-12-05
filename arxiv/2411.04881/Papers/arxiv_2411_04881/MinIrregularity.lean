module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Slobodan Filipovski, Darko Dimitrov, Martin
   Knor, and Riste Škrekovski, "Some results on $\sigma_{t}$-irregularity", arXiv:2411.04881 (v1),
   https://arxiv.org/abs/2411.04881. Original paper copyright (c) 2024 the authors, licensed under
   CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements
   and proofs translated and formalized in Lean 4; no endorsement by the original authors is
   implied. See README.md.
-/

public import Mathlib.Combinatorics.SimpleGraph.CycleGraph
public import Papers.arxiv_2411_04881.PreliminaryLemmas

/-!
# Irregular Graphs with Minimal $\sigma_t$-Irregularity

Section 4 (*Irregular graphs with minimal $\sigma_t$-irregularity*) of *Some results on
$\sigma_t$-irregularity* (`arXiv:2411.04881v1`) by Slobodan Filipovski, Darko Dimitrov, Martin
Knor, and Riste Škrekovski:
1. **Maximum-degree lower bound**: $\sigma_t(G) \ge \frac{k}{n - k}(n\Delta - 2m)^2$ for $k < n$,
   equality iff remaining vertices have degree $\frac{2m - k\Delta}{n - k}$ ($\Delta$ or $\delta$).
2. **Single-maximum-degree bound & $C_4$ repair**: $\sigma_t(G) \ge \frac{(n\Delta - 2m)^2}{n - 1}$
   for $n \ge 2$, counterexample on `cycleGraph 4`, and sharp `G.IsRegular` disjunction.
3. **Tree $\sigma_t$-minimization**: $\sigma_t(T) \ge 2n - 4$ across $\Delta \le 2$,
   $(\Delta, k) = (3, 1)$, $\Delta = 3 \land k \ge 2$, and $\Delta \ge 4$, with equality iff $P_n$.
4. **Edge-transfer decrease & parity bound**: `exists_edge_transfer_sigmaTotalIrregularity_lt` for
   $d(u) \ge d(w) + 2$, yielding $\sigma_t(G) \ge n - 1$ (`Odd`) and $2n - 4$ (`Even`) with
   tightness witnesses `oddMinIrregularGraph n` and `SimpleGraph.pathGraph n` for $n \ge 3$.

## Main declarations (`namespace Papers.arxiv_2411_04881`)
- `card_sub_maxDegreeCard_pos`, `card_sub_filter_maxDegree_pos`,
  `maxDegreeCard_div_mul_sq_sub_le_sigmaTotalIrregularity`,
  `div_mul_sq_sub_le_sigmaTotalIrregularity`, `sigmaTotalIrregularity_eq_div_mul_sq_sub_iff`,
  `sigmaTotalIrregularity_eq_div_mul_sq_sub_iff_or_minDegree`, `Connected.*` & `Nontrivial.*` forms.
- `sq_sub_div_card_sub_one_le_sigmaTotalIrregularity`, `cycleGraph_four_counterexample`,
  `sigmaTotalIrregularity_eq_sq_sub_div_card_sub_one_iff`,
  `two_mul_card_sub_four_le_sigmaTotalIrregularity_of_isTree`,
  `sigmaTotalIrregularity_eq_two_mul_card_sub_four_iff_of_isTree`,
  `pathGraph_one_counterexample`.
- `exists_edge_transfer_sigmaTotalIrregularity_lt`, `sigmaTotalIrregularity_ge_of_not_isRegular`,
  `card_sub_one_le_sigmaTotalIrregularity_of_not_isRegular_of_odd`,
  `two_mul_card_sub_four_le_sigmaTotalIrregularity_of_not_isRegular_of_even`,
  `oddMinIrregularGraph`, `sigmaTotalIrregularity_oddMinIrregularGraph`, `not_isRegular_pathGraph`,
  `exists_connected_not_isRegular_sigmaTotalIrregularity_eq`.

## Source correspondence (`arXiv:2411.04881v1`, Section 4)
- `\label{a1}`: `Connected.div_mul_sq_sub_le_sigmaTotalIrregularity`,
  `Connected.sigmaTotalIrregularity_eq_div_mul_sq_sub_iff`,
  `Connected.sigmaTotalIrregularity_eq_div_mul_sq_sub_iff_or_minDegree`.
- `\label{a2}`: `Connected.sq_sub_div_card_sub_one_le_sigmaTotalIrregularity`,
  `cycleGraph_four_counterexample`,
  `Connected.sigmaTotalIrregularity_eq_sq_sub_div_card_sub_one_iff`.
- `\label{a3}`: `two_mul_card_sub_four_le_sigmaTotalIrregularity_of_isTree`,
  `sigmaTotalIrregularity_eq_two_mul_card_sub_four_iff_of_isTree`,
  `pathGraph_one_counterexample`.
- `\label{a4}`: `exists_edge_transfer_sigmaTotalIrregularity_lt`,
  `sigmaTotalIrregularity_ge_of_not_isRegular`,
  `exists_connected_not_isRegular_sigmaTotalIrregularity_eq`.

## Formalization Notes
- Section 4, Corollary `\label{a2}` (`arXiv:2411.04881v1`, `main.tex:655-668`): omits $k < n$ at
  equality; on connected regular graphs ($n \ge 2$) both sides vanish while $k = n$
  (`cycleGraph_four_counterexample` on $C_4$). Repaired via `G.IsRegular` disjunction in
  `Connected.sigmaTotalIrregularity_eq_sq_sub_div_card_sub_one_iff`.
- Section 4, Corollary `\label{a3}` (`arXiv:2411.04881v1`, `main.tex:673-678`): while
  $\sigma_t(T) \ge 2n - 4$ holds for all $n \ge 1$, equality $\sigma_t(T) = 2n - 4 \iff T \cong P_n$
  fails at $n = 1$ since $\sigma_t(P_1) = 0 \ne -2$ (`pathGraph_one_counterexample`). Repaired
  via `2 ≤ Fintype.card V` / `[Nontrivial V]` in
  `sigmaTotalIrregularity_eq_two_mul_card_sub_four_iff_of_isTree`.
-/

public section
open scoped Finset
namespace Papers.arxiv_2411_04881

/-! ### 1. Lower Bound in Terms of $n$, $m$, and $\Delta$ and Equality Characterization -/

section MaxDegreeLowerBound
variable {V : Type*} [Fintype V] {G : SimpleGraph V} [DecidableRel G.Adj]

/-- When `maxDegreeCard G < Fintype.card V`, `(Fintype.card V : ℝ) - (maxDegreeCard G : ℝ) > 0`. -/
theorem card_sub_maxDegreeCard_pos (hk : maxDegreeCard G < Fintype.card V) :
    0 < (Fintype.card V : ℝ) - (maxDegreeCard G : ℝ) := sub_pos.mpr (Nat.cast_lt.mpr hk)

/-- Explicit-filter positivity guard `(|V| : ℝ) - (#{v | d(v) = Δ} : ℝ) > 0`. -/
theorem card_sub_filter_maxDegree_pos
    (hk : #(Finset.univ.filter fun v : V ↦ G.degree v = G.maxDegree) < Fintype.card V) :
    0 < (Fintype.card V : ℝ) -
      (#(Finset.univ.filter fun v : V ↦ G.degree v = G.maxDegree) : ℝ) := by
  rw [← maxDegreeCard_def] at hk ⊢; exact card_sub_maxDegreeCard_pos hk

private lemma sum_degree_not_maxDegree :
    (∑ v ∈ Finset.univ.filter (fun v : V ↦ G.degree v ≠ G.maxDegree), (G.degree v : ℝ)) =
      2 * (#G.edgeFinset : ℝ) - (maxDegreeCard G : ℝ) * (G.maxDegree : ℝ) := by
  have hsplit := Finset.sum_filter_add_sum_filter_not (s := (Finset.univ : Finset V))
    (p := fun v : V ↦ G.degree v = G.maxDegree) (f := fun v : V ↦ (G.degree v : ℝ))
  rw [Finset.sum_congr rfl (g := fun _ ↦ (G.maxDegree : ℝ))
    (fun v hv ↦ by rw [(Finset.mem_filter.mp hv).2]), Finset.sum_const, ← maxDegreeCard_def,
    nsmul_eq_mul, show (∑ v : V, (G.degree v : ℝ)) = 2 * (#G.edgeFinset : ℝ) by
      exact_mod_cast G.sum_degrees_eq_twice_card_edges] at hsplit; linarith

private lemma card_filter_not_maxDegree :
    (#(Finset.univ.filter fun v : V ↦ G.degree v ≠ G.maxDegree) : ℝ) =
      (Fintype.card V : ℝ) - (maxDegreeCard G : ℝ) := by
  have hsplit := Finset.sum_filter_add_sum_filter_not (s := (Finset.univ : Finset V))
    (p := fun v : V ↦ G.degree v = G.maxDegree) (f := fun _ ↦ (1 : ℝ))
  rw [Finset.sum_const, Finset.sum_const, Finset.sum_const, Finset.card_univ, ← maxDegreeCard_def,
    nsmul_eq_mul, nsmul_eq_mul, nsmul_eq_mul, mul_one, mul_one, mul_one] at hsplit; linarith

private lemma sigmaTotalIrregularity_sub_maxDegreeCard_bound
    (hk : maxDegreeCard G < Fintype.card V) :
    G.sigmaTotalIrregularity -
        ((maxDegreeCard G : ℝ) / ((Fintype.card V : ℝ) - (maxDegreeCard G : ℝ))) *
          ((Fintype.card V : ℝ) * (G.maxDegree : ℝ) - 2 * (#G.edgeFinset : ℝ)) ^ 2 =
      (Fintype.card V : ℝ) * ∑ v ∈ Finset.univ.filter (fun v : V ↦ G.degree v ≠ G.maxDegree),
        ((G.degree v : ℝ) - (2 * (#G.edgeFinset : ℝ) - (maxDegreeCard G : ℝ) * (G.maxDegree : ℝ)) /
          ((Fintype.card V : ℝ) - (maxDegreeCard G : ℝ))) ^ 2 := by
  let B := Finset.univ.filter fun v : V ↦ G.degree v ≠ G.maxDegree
  let μ : ℝ := (2 * (#G.edgeFinset : ℝ) - (maxDegreeCard G : ℝ) * (G.maxDegree : ℝ)) /
    ((Fintype.card V : ℝ) - (maxDegreeCard G : ℝ))
  have hbne := (card_sub_maxDegreeCard_pos hk).ne'
  have hM1 : G.firstZagrebIndex =
      (maxDegreeCard G : ℝ) * (G.maxDegree : ℝ) ^ 2 + ∑ v ∈ B, (G.degree v : ℝ) ^ 2 := by
    have hsplit := Finset.sum_filter_add_sum_filter_not (s := (Finset.univ : Finset V))
      (p := fun v : V ↦ G.degree v = G.maxDegree) (f := fun v : V ↦ (G.degree v : ℝ) ^ 2)
    rw [Finset.sum_congr rfl (g := fun _ ↦ (G.maxDegree : ℝ) ^ 2)
      (fun v hv ↦ by rw [(Finset.mem_filter.mp hv).2]), Finset.sum_const, ← maxDegreeCard_def,
      nsmul_eq_mul] at hsplit
    rw [G.firstZagrebIndex_eq_sum_degree_sq, ← hsplit]
  have hexp : ∑ v ∈ B, ((G.degree v : ℝ) - μ) ^ 2 =
      (∑ v ∈ B, (G.degree v : ℝ) ^ 2) - 2 * μ * (∑ v ∈ B, (G.degree v : ℝ)) + (#B : ℝ) * μ ^ 2 := by
    rw [Finset.sum_congr rfl (fun _ _ ↦ by ring : ∀ v ∈ B, ((G.degree v : ℝ) - μ) ^ 2 =
        ((G.degree v : ℝ) ^ 2 - 2 * μ * (G.degree v : ℝ)) + μ ^ 2),
      Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum, Finset.sum_const,
      nsmul_eq_mul]
  change G.sigmaTotalIrregularity - _ = (Fintype.card V : ℝ) * ∑ v ∈ B, ((G.degree v : ℝ) - μ) ^ 2
  rw [sigmaTotalIrregularity_eq_card_mul_firstZagrebIndex_sub, hM1, hexp,
    show (#B : ℝ) = (Fintype.card V : ℝ) - (maxDegreeCard G : ℝ) from card_filter_not_maxDegree,
    show (∑ v ∈ B, (G.degree v : ℝ)) =
      2 * (#G.edgeFinset : ℝ) - (maxDegreeCard G : ℝ) * (G.maxDegree : ℝ) from
      sum_degree_not_maxDegree]; dsimp only [μ]; field_simp [hbne]; ring

/-- For `k = maxDegreeCard G < |V|`,
$\sigma_t(G) \ge \frac{k}{|V| - k} (|V|\,\Delta - 2|E|)^2$. -/
theorem maxDegreeCard_div_mul_sq_sub_le_sigmaTotalIrregularity
    (hk : maxDegreeCard G < Fintype.card V) :
    ((maxDegreeCard G : ℝ) / ((Fintype.card V : ℝ) - (maxDegreeCard G : ℝ))) *
      ((Fintype.card V : ℝ) * (G.maxDegree : ℝ) - 2 * (#G.edgeFinset : ℝ)) ^ 2 ≤
        G.sigmaTotalIrregularity := by
  have hnn := mul_nonneg (Nat.cast_nonneg (Fintype.card V)) (Finset.sum_nonneg
    (s := Finset.univ.filter fun v : V ↦ G.degree v ≠ G.maxDegree) fun v _ ↦ sq_nonneg
      ((G.degree v : ℝ) - (2 * (#G.edgeFinset : ℝ) - (maxDegreeCard G : ℝ) * (G.maxDegree : ℝ)) /
        ((Fintype.card V : ℝ) - (maxDegreeCard G : ℝ))))
  rw [← sigmaTotalIrregularity_sub_maxDegreeCard_bound hk] at hnn; linarith

/-- Explicit-filter form of `maxDegreeCard_div_mul_sq_sub_le_sigmaTotalIrregularity`. -/
theorem div_mul_sq_sub_le_sigmaTotalIrregularity
    (hk : #(Finset.univ.filter fun v : V ↦ G.degree v = G.maxDegree) < Fintype.card V) :
    ((#(Finset.univ.filter fun v : V ↦ G.degree v = G.maxDegree) : ℝ) /
      ((Fintype.card V : ℝ) - (#(Finset.univ.filter fun v : V ↦ G.degree v = G.maxDegree) : ℝ))) *
        ((Fintype.card V : ℝ) * (G.maxDegree : ℝ) - 2 * (#G.edgeFinset : ℝ)) ^ 2 ≤
      G.sigmaTotalIrregularity := by
  rw [← maxDegreeCard_def] at hk ⊢; exact maxDegreeCard_div_mul_sq_sub_le_sigmaTotalIrregularity hk

/-- Equality holds in `maxDegreeCard_div_mul_sq_sub_le_sigmaTotalIrregularity` iff every vertex not
of maximum degree has degree $\frac{2|E| - k\Delta}{|V| - k}$. -/
theorem sigmaTotalIrregularity_eq_maxDegreeCard_div_mul_sq_sub_iff [Nonempty V]
    (hk : maxDegreeCard G < Fintype.card V) :
    G.sigmaTotalIrregularity =
      ((maxDegreeCard G : ℝ) / ((Fintype.card V : ℝ) - (maxDegreeCard G : ℝ))) *
        ((Fintype.card V : ℝ) * (G.maxDegree : ℝ) - 2 * (#G.edgeFinset : ℝ)) ^ 2 ↔
      ∀ v : V, G.degree v ≠ G.maxDegree → (G.degree v : ℝ) =
        (2 * (#G.edgeFinset : ℝ) - (maxDegreeCard G : ℝ) * (G.maxDegree : ℝ)) /
          ((Fintype.card V : ℝ) - (maxDegreeCard G : ℝ)) := by
  rw [← sub_eq_zero, sigmaTotalIrregularity_sub_maxDegreeCard_bound hk, mul_eq_zero,
    or_iff_right (Nat.cast_pos.mpr Fintype.card_pos).ne',
    Finset.sum_eq_zero_iff_of_nonneg (fun _ _ ↦ sq_nonneg _)]
  simp only [Finset.mem_filter, Finset.mem_univ, true_and, sq_eq_zero_iff, sub_eq_zero]

/-- Explicit-filter form of `sigmaTotalIrregularity_eq_maxDegreeCard_div_mul_sq_sub_iff`. -/
theorem sigmaTotalIrregularity_eq_div_mul_sq_sub_iff [Nonempty V]
    (hk : #(Finset.univ.filter fun v : V ↦ G.degree v = G.maxDegree) < Fintype.card V) :
    G.sigmaTotalIrregularity =
      ((#(Finset.univ.filter fun v : V ↦ G.degree v = G.maxDegree) : ℝ) /
        ((Fintype.card V : ℝ) - (#(Finset.univ.filter fun v : V ↦ G.degree v = G.maxDegree) : ℝ))) *
        ((Fintype.card V : ℝ) * (G.maxDegree : ℝ) - 2 * (#G.edgeFinset : ℝ)) ^ 2 ↔
      ∀ v : V, G.degree v ≠ G.maxDegree → (G.degree v : ℝ) = (2 * (#G.edgeFinset : ℝ) -
        (#(Finset.univ.filter fun u : V ↦ G.degree u = G.maxDegree) : ℝ) * (G.maxDegree : ℝ)) /
          ((Fintype.card V : ℝ) -
            (#(Finset.univ.filter fun u : V ↦ G.degree u = G.maxDegree) : ℝ)) := by
  rw [← maxDegreeCard_def] at hk ⊢
  exact sigmaTotalIrregularity_eq_maxDegreeCard_div_mul_sq_sub_iff hk

/-- Common degree $\frac{2|E| - k\Delta}{|V| - k}$ equals `(G.minDegree : ℝ)` at equality. -/
theorem minDegree_eq_of_sigmaTotalIrregularity_eq_maxDegreeCard_div_mul_sq_sub [Nonempty V]
    (hk : maxDegreeCard G < Fintype.card V)
    (heq : G.sigmaTotalIrregularity =
      ((maxDegreeCard G : ℝ) / ((Fintype.card V : ℝ) - (maxDegreeCard G : ℝ))) *
        ((Fintype.card V : ℝ) * (G.maxDegree : ℝ) - 2 * (#G.edgeFinset : ℝ)) ^ 2) :
    (G.minDegree : ℝ) = (2 * (#G.edgeFinset : ℝ) - (maxDegreeCard G : ℝ) * (G.maxDegree : ℝ)) /
      ((Fintype.card V : ℝ) - (maxDegreeCard G : ℝ)) := by
  have hdeg := (sigmaTotalIrregularity_eq_maxDegreeCard_div_mul_sq_sub_iff hk).mp heq
  obtain ⟨v₀, hv₀⟩ := Finset.card_pos.mp (Nat.cast_pos.mp
    (card_filter_not_maxDegree (G := G) ▸ card_sub_maxDegreeCard_pos hk))
  have hv₀_ne := (Finset.mem_filter.mp hv₀).2
  rw [show G.minDegree = G.degree v₀ from le_antisymm (G.minDegree_le_degree v₀)
    (G.le_minDegree_of_forall_le_degree _ fun u ↦ by
      by_cases hu : G.degree u = G.maxDegree
      · exact hu ▸ G.degree_le_maxDegree v₀
      · exact (Nat.cast_injective (R := ℝ) ((hdeg u hu).trans (hdeg v₀ hv₀_ne).symm)).ge),
    hdeg v₀ hv₀_ne]

/-- Bi-degreed equality characterization (`G.maxDegree` or `G.minDegree`). -/
theorem sigmaTotalIrregularity_eq_maxDegreeCard_div_mul_sq_sub_iff_or_minDegree [Nonempty V]
    (hk : maxDegreeCard G < Fintype.card V) :
    G.sigmaTotalIrregularity =
      ((maxDegreeCard G : ℝ) / ((Fintype.card V : ℝ) - (maxDegreeCard G : ℝ))) *
        ((Fintype.card V : ℝ) * (G.maxDegree : ℝ) - 2 * (#G.edgeFinset : ℝ)) ^ 2 ↔
      ∀ v : V, G.degree v = G.maxDegree ∨ G.degree v = G.minDegree := by
  refine ⟨fun heq v ↦ ?_, fun h ↦ ?_⟩
  · by_cases hv : G.degree v = G.maxDegree
    · exact Or.inl hv
    · refine Or.inr (Nat.cast_injective (R := ℝ) ?_)
      rw [((sigmaTotalIrregularity_eq_maxDegreeCard_div_mul_sq_sub_iff hk).mp heq) v hv,
        minDegree_eq_of_sigmaTotalIrregularity_eq_maxDegreeCard_div_mul_sq_sub hk heq]
  · rw [sigmaTotalIrregularity_eq_maxDegreeCard_div_mul_sq_sub_iff hk]
    have hsum := sum_degree_not_maxDegree (G := G)
    rw [Finset.sum_congr rfl (g := fun _ ↦ (G.minDegree : ℝ))
      (fun u hu ↦ by rw [(h u).resolve_left (Finset.mem_filter.mp hu).2]),
      Finset.sum_const, nsmul_eq_mul, card_filter_not_maxDegree] at hsum
    intro v hv; rw [(h v).resolve_left hv, ← hsum,
      mul_div_cancel_left₀ _ (card_sub_maxDegreeCard_pos hk).ne']

/-- Explicit-filter bi-degreed equality characterization (`G.maxDegree` or `G.minDegree`). -/
theorem sigmaTotalIrregularity_eq_div_mul_sq_sub_iff_or_minDegree [Nonempty V]
    (hk : #(Finset.univ.filter fun v : V ↦ G.degree v = G.maxDegree) < Fintype.card V) :
    G.sigmaTotalIrregularity =
      ((#(Finset.univ.filter fun v : V ↦ G.degree v = G.maxDegree) : ℝ) /
        ((Fintype.card V : ℝ) - (#(Finset.univ.filter fun v : V ↦ G.degree v = G.maxDegree) : ℝ))) *
        ((Fintype.card V : ℝ) * (G.maxDegree : ℝ) - 2 * (#G.edgeFinset : ℝ)) ^ 2 ↔
      ∀ v : V, G.degree v = G.maxDegree ∨ G.degree v = G.minDegree := by
  rw [← maxDegreeCard_def] at hk ⊢
  exact sigmaTotalIrregularity_eq_maxDegreeCard_div_mul_sq_sub_iff_or_minDegree hk

/-- Connected specialization: $\sigma_t(G) \ge \frac{k}{|V| - k} (|V|\,\Delta - 2|E|)^2$. -/
theorem Connected.div_mul_sq_sub_le_sigmaTotalIrregularity (_hG : G.Connected)
    (hk : #(Finset.univ.filter fun v : V ↦ G.degree v = G.maxDegree) < Fintype.card V) :
    ((#(Finset.univ.filter fun v : V ↦ G.degree v = G.maxDegree) : ℝ) /
      ((Fintype.card V : ℝ) - (#(Finset.univ.filter fun v : V ↦ G.degree v = G.maxDegree) : ℝ))) *
        ((Fintype.card V : ℝ) * (G.maxDegree : ℝ) - 2 * (#G.edgeFinset : ℝ)) ^ 2 ≤
      G.sigmaTotalIrregularity :=
  @Papers.arxiv_2411_04881.div_mul_sq_sub_le_sigmaTotalIrregularity V _ G _ hk

/-- `maxDegreeCard` form of `Connected.div_mul_sq_sub_le_sigmaTotalIrregularity`. -/
theorem Connected.maxDegreeCard_div_mul_sq_sub_le_sigmaTotalIrregularity (_hG : G.Connected)
    (hk : maxDegreeCard G < Fintype.card V) :
    ((maxDegreeCard G : ℝ) / ((Fintype.card V : ℝ) - (maxDegreeCard G : ℝ))) *
      ((Fintype.card V : ℝ) * (G.maxDegree : ℝ) - 2 * (#G.edgeFinset : ℝ)) ^ 2 ≤
        G.sigmaTotalIrregularity :=
  @Papers.arxiv_2411_04881.maxDegreeCard_div_mul_sq_sub_le_sigmaTotalIrregularity V _ G _ hk

/-- Connected equality characterization via $\frac{2|E| - k\Delta}{|V| - k}$. -/
theorem Connected.sigmaTotalIrregularity_eq_div_mul_sq_sub_iff (hG : G.Connected)
    (hk : #(Finset.univ.filter fun v : V ↦ G.degree v = G.maxDegree) < Fintype.card V) :
    G.sigmaTotalIrregularity =
      ((#(Finset.univ.filter fun v : V ↦ G.degree v = G.maxDegree) : ℝ) /
        ((Fintype.card V : ℝ) - (#(Finset.univ.filter fun v : V ↦ G.degree v = G.maxDegree) : ℝ))) *
        ((Fintype.card V : ℝ) * (G.maxDegree : ℝ) - 2 * (#G.edgeFinset : ℝ)) ^ 2 ↔
      ∀ v : V, G.degree v ≠ G.maxDegree → (G.degree v : ℝ) = (2 * (#G.edgeFinset : ℝ) -
        (#(Finset.univ.filter fun u : V ↦ G.degree u = G.maxDegree) : ℝ) * (G.maxDegree : ℝ)) /
          ((Fintype.card V : ℝ) -
            (#(Finset.univ.filter fun u : V ↦ G.degree u = G.maxDegree) : ℝ)) :=
  @Papers.arxiv_2411_04881.sigmaTotalIrregularity_eq_div_mul_sq_sub_iff V _ G _ hG.nonempty hk

/-- Connected bi-degreed equality characterization (`G.maxDegree` or `G.minDegree`). -/
theorem Connected.sigmaTotalIrregularity_eq_div_mul_sq_sub_iff_or_minDegree (hG : G.Connected)
    (hk : #(Finset.univ.filter fun v : V ↦ G.degree v = G.maxDegree) < Fintype.card V) :
    G.sigmaTotalIrregularity =
      ((#(Finset.univ.filter fun v : V ↦ G.degree v = G.maxDegree) : ℝ) /
        ((Fintype.card V : ℝ) - (#(Finset.univ.filter fun v : V ↦ G.degree v = G.maxDegree) : ℝ))) *
        ((Fintype.card V : ℝ) * (G.maxDegree : ℝ) - 2 * (#G.edgeFinset : ℝ)) ^ 2 ↔
      ∀ v : V, G.degree v = G.maxDegree ∨ G.degree v = G.minDegree :=
  @Papers.arxiv_2411_04881.sigmaTotalIrregularity_eq_div_mul_sq_sub_iff_or_minDegree V _ G _
    hG.nonempty hk

end MaxDegreeLowerBound

/-! ### 2. Single-Maximum-Degree Bound, $C_4$ Counterexample, and Sharp Repaired Equality -/

section SingleMaxDegreeBound
variable {V : Type*} [Fintype V]

private lemma card_sub_one_pos [Nontrivial V] : 0 < (Fintype.card V : ℝ) - 1 := by
  linarith [show (1 : ℝ) < (Fintype.card V : ℝ) from Nat.one_lt_cast.mpr Fintype.one_lt_card]

private lemma card_mul_maxDegree_sub_two_mul_edges_eq_zero_iff_isRegular [Nonempty V]
    (G : SimpleGraph V) [DecidableRel G.Adj] :
    (Fintype.card V : ℝ) * (G.maxDegree : ℝ) - 2 * (#G.edgeFinset : ℝ) = 0 ↔ G.IsRegular := by
  rw [show (Fintype.card V : ℝ) * (G.maxDegree : ℝ) - 2 * (#G.edgeFinset : ℝ) =
      ∑ v : V, ((G.maxDegree : ℝ) - (G.degree v : ℝ)) by
    rw [show 2 * (#G.edgeFinset : ℝ) = ∑ v : V, (G.degree v : ℝ) by
        exact_mod_cast G.sum_degrees_eq_twice_card_edges.symm,
      Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, nsmul_eq_mul],
    Finset.sum_eq_zero_iff_of_nonneg
      (fun v _ ↦ sub_nonneg.mpr (Nat.cast_le.mpr (G.degree_le_maxDegree v))),
    SimpleGraph.isRegular_iff]
  exact ⟨fun h ↦ ⟨G.maxDegree, fun v ↦
      Nat.cast_injective (R := ℝ) (sub_eq_zero.mp (h v (Finset.mem_univ v))).symm⟩,
    fun ⟨_, hd⟩ v _ ↦ by rw [hd v, hd.maxDegree_eq, sub_self]⟩

private lemma one_div_card_sub_one_le_div_of_le [Nontrivial V] {k : ℕ} (hk1 : 1 ≤ k)
    (hkn : k < Fintype.card V) :
    1 / ((Fintype.card V : ℝ) - 1) ≤ (k : ℝ) / ((Fintype.card V : ℝ) - (k : ℝ)) := by
  have hk1' : (1 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk1
  rw [div_le_div_iff₀ (card_sub_one_pos (V := V)) (sub_pos.mpr (Nat.cast_lt.mpr hkn))]; nlinarith

/-- For every `G` on `|V| ≥ 2`, $\frac{(|V|\,\Delta - 2|E|)^2}{|V| - 1} \le \sigma_t(G)$. -/
theorem sq_sub_div_card_sub_one_le_sigmaTotalIrregularity [Nontrivial V] (G : SimpleGraph V)
    [DecidableRel G.Adj] :
    ((Fintype.card V : ℝ) * (G.maxDegree : ℝ) - 2 * (#G.edgeFinset : ℝ)) ^ 2 /
      ((Fintype.card V : ℝ) - 1) ≤ G.sigmaTotalIrregularity := by
  by_cases hreg : G.IsRegular
  · rw [(card_mul_maxDegree_sub_two_mul_edges_eq_zero_iff_isRegular G).mpr hreg,
      G.sigmaTotalIrregularity_eq_zero_iff_isRegular.mpr hreg, zero_pow two_ne_zero, zero_div]
  · have hk := (maxDegreeCard_lt_card_iff_not_isRegular G).mpr hreg; rw [← one_div_mul_eq_div]
    exact (mul_le_mul_of_nonneg_right (one_div_card_sub_one_le_div_of_le (one_le_maxDegreeCard G)
      hk) (sq_nonneg _)).trans (maxDegreeCard_div_mul_sq_sub_le_sigmaTotalIrregularity hk)

/-- Connected specialization of `sq_sub_div_card_sub_one_le_sigmaTotalIrregularity`. -/
theorem Connected.sq_sub_div_card_sub_one_le_sigmaTotalIrregularity [Nontrivial V]
    {G : SimpleGraph V} [DecidableRel G.Adj] (_hG : G.Connected) :
    ((Fintype.card V : ℝ) * (G.maxDegree : ℝ) - 2 * (#G.edgeFinset : ℝ)) ^ 2 /
      ((Fintype.card V : ℝ) - 1) ≤ G.sigmaTotalIrregularity :=
  Papers.arxiv_2411_04881.sq_sub_div_card_sub_one_le_sigmaTotalIrregularity G

private lemma card_edgeFinset_cycleGraph_four : #(SimpleGraph.cycleGraph 4).edgeFinset = 4 := by
  have hsum := (SimpleGraph.cycleGraph 4).sum_degrees_eq_twice_card_edges
  rw [Finset.sum_congr rfl (g := fun _ ↦ 2)
    (fun v _ ↦ SimpleGraph.cycleGraph_degree_three_le (n := 1) (v := v)),
    Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul] at hsum; omega

/-- The $4$-cycle `SimpleGraph.cycleGraph 4` is $2$-regular and hence has $\sigma_t(C_4) = 0$. -/
theorem sigmaTotalIrregularity_cycleGraph_four :
    (SimpleGraph.cycleGraph 4).sigmaTotalIrregularity = 0 :=
  (SimpleGraph.cycleGraph 4).sigmaTotalIrregularity_eq_zero_iff_isRegular.mpr
    ⟨2, fun v ↦ SimpleGraph.cycleGraph_degree_three_le (n := 1) (v := v)⟩

/-- All `4` vertices of `SimpleGraph.cycleGraph 4` attain the maximum degree `2`. -/
theorem maxDegreeCard_cycleGraph_four : maxDegreeCard (SimpleGraph.cycleGraph 4) = 4 :=
  ((maxDegreeCard_eq_card_iff_isRegular _).mpr
    ⟨2, fun v ↦ SimpleGraph.cycleGraph_degree_three_le (n := 1) (v := v)⟩).trans
      (Fintype.card_fin 4)

/-- Connected boundary counterexample on `SimpleGraph.cycleGraph 4`. -/
theorem cycleGraph_four_counterexample :
    (SimpleGraph.cycleGraph 4).Connected ∧ Fintype.card (Fin 4) = 4 ∧
    2 ≤ Fintype.card (Fin 4) ∧ #(SimpleGraph.cycleGraph 4).edgeFinset = 4 ∧
    (SimpleGraph.cycleGraph 4).sigmaTotalIrregularity =
      ((Fintype.card (Fin 4) : ℝ) * ((SimpleGraph.cycleGraph 4).maxDegree : ℝ) -
        2 * (#(SimpleGraph.cycleGraph 4).edgeFinset : ℝ)) ^ 2 / ((Fintype.card (Fin 4) : ℝ) - 1) ∧
    #(Finset.univ.filter fun v : Fin 4 ↦
      (SimpleGraph.cycleGraph 4).degree v = (SimpleGraph.cycleGraph 4).maxDegree) = 4 ∧
    #(Finset.univ.filter fun v : Fin 4 ↦
      (SimpleGraph.cycleGraph 4).degree v = (SimpleGraph.cycleGraph 4).maxDegree) ≠ 1 := by
  have hreg : (SimpleGraph.cycleGraph 4).IsRegularOfDegree 2 :=
    fun v ↦ SimpleGraph.cycleGraph_degree_three_le (n := 1) (v := v)
  have hk4 : #(Finset.univ.filter fun v : Fin 4 ↦
      (SimpleGraph.cycleGraph 4).degree v = (SimpleGraph.cycleGraph 4).maxDegree) = 4 := by
    rw [← maxDegreeCard_def]; exact maxDegreeCard_cycleGraph_four
  refine ⟨SimpleGraph.connected_cycleGraph_add_one (n := 3), Fintype.card_fin 4, by decide,
    card_edgeFinset_cycleGraph_four, ?_, hk4, by omega⟩
  rw [sigmaTotalIrregularity_cycleGraph_four, Fintype.card_fin, hreg.maxDegree_eq,
    card_edgeFinset_cycleGraph_four]; norm_num

/-- Sharp equality characterization on `|V| ≥ 2` (`maxDegreeCard` form). -/
theorem sigmaTotalIrregularity_eq_sq_sub_div_card_sub_one_iff_maxDegreeCard [Nontrivial V]
    (G : SimpleGraph V) [DecidableRel G.Adj] :
    G.sigmaTotalIrregularity =
      ((Fintype.card V : ℝ) * (G.maxDegree : ℝ) - 2 * (#G.edgeFinset : ℝ)) ^ 2 /
        ((Fintype.card V : ℝ) - 1) ↔
      G.IsRegular ∨ (maxDegreeCard G = 1 ∧ ∀ v : V, G.degree v ≠ G.maxDegree →
        (G.degree v : ℝ) =
          (2 * (#G.edgeFinset : ℝ) - (G.maxDegree : ℝ)) / ((Fintype.card V : ℝ) - 1)) := by
  let D : ℝ := (Fintype.card V : ℝ) * (G.maxDegree : ℝ) - 2 * (#G.edgeFinset : ℝ)
  refine ⟨fun heq ↦ ?_, ?_⟩
  · by_cases hreg : G.IsRegular
    · exact Or.inl hreg
    · right
      have hk := (maxDegreeCard_lt_card_iff_not_isRegular G).mpr hreg
      have hsq_pos : 0 < D ^ 2 := sq_pos_of_ne_zero
        ((card_mul_maxDegree_sub_two_mul_edges_eq_zero_iff_isRegular G).not.mpr hreg)
      have hle1 : D ^ 2 / ((Fintype.card V : ℝ) - 1) ≤
          ((maxDegreeCard G : ℝ) / ((Fintype.card V : ℝ) - (maxDegreeCard G : ℝ))) * D ^ 2 := by
        rw [← one_div_mul_eq_div]
        exact mul_le_mul_of_nonneg_right
          (one_div_card_sub_one_le_div_of_le (one_le_maxDegreeCard G) hk) hsq_pos.le
      have hle2 : ((maxDegreeCard G : ℝ) / ((Fintype.card V : ℝ) - (maxDegreeCard G : ℝ))) *
          D ^ 2 ≤ G.sigmaTotalIrregularity :=
        maxDegreeCard_div_mul_sq_sub_le_sigmaTotalIrregularity hk
      have hmid : G.sigmaTotalIrregularity =
          ((maxDegreeCard G : ℝ) / ((Fintype.card V : ℝ) - (maxDegreeCard G : ℝ))) * D ^ 2 := by
        linarith
      have hcoeff_eq : (maxDegreeCard G : ℝ) / ((Fintype.card V : ℝ) - (maxDegreeCard G : ℝ)) =
          1 / ((Fintype.card V : ℝ) - 1) :=
        mul_right_cancel₀ hsq_pos.ne' (by rw [one_div_mul_eq_div]; linarith)
      have hn1 := card_sub_one_pos (V := V); have hnk := card_sub_maxDegreeCard_pos hk
      have hnpos : (0 : ℝ) < (Fintype.card V : ℝ) := Nat.cast_pos.mpr Fintype.card_pos
      have hk1 : maxDegreeCard G = 1 := by
        exact_mod_cast (by field_simp [hn1.ne', hnk.ne'] at hcoeff_eq; nlinarith :
          (maxDegreeCard G : ℝ) = 1)
      refine ⟨hk1, fun v hv ↦ ?_⟩
      have hv_eq := (sigmaTotalIrregularity_eq_maxDegreeCard_div_mul_sq_sub_iff hk).mp hmid v hv
      rw [hk1, Nat.cast_one, one_mul] at hv_eq; exact hv_eq
  · rintro (hreg | ⟨hk1, hdeg⟩)
    · rw [(card_mul_maxDegree_sub_two_mul_edges_eq_zero_iff_isRegular G).mpr hreg,
        G.sigmaTotalIrregularity_eq_zero_iff_isRegular.mpr hreg, zero_pow two_ne_zero, zero_div]
    · have hk : maxDegreeCard G < Fintype.card V := hk1 ▸ Fintype.one_lt_card
      rw [(sigmaTotalIrregularity_eq_maxDegreeCard_div_mul_sq_sub_iff hk).mpr fun v hv ↦ by
          rw [hk1, Nat.cast_one, one_mul]; exact hdeg v hv,
        hk1, Nat.cast_one, one_div_mul_eq_div]

/-- Sharp equality characterization on `|V| ≥ 2` (explicit-filter form). -/
theorem sigmaTotalIrregularity_eq_sq_sub_div_card_sub_one_iff [Nontrivial V] (G : SimpleGraph V)
    [DecidableRel G.Adj] :
    G.sigmaTotalIrregularity =
      ((Fintype.card V : ℝ) * (G.maxDegree : ℝ) - 2 * (#G.edgeFinset : ℝ)) ^ 2 /
        ((Fintype.card V : ℝ) - 1) ↔
      G.IsRegular ∨ (#(Finset.univ.filter fun v : V ↦ G.degree v = G.maxDegree) = 1 ∧
        ∀ v : V, G.degree v ≠ G.maxDegree → (G.degree v : ℝ) =
          (2 * (#G.edgeFinset : ℝ) - (G.maxDegree : ℝ)) / ((Fintype.card V : ℝ) - 1)) := by
  rw [← maxDegreeCard_def]
  exact sigmaTotalIrregularity_eq_sq_sub_div_card_sub_one_iff_maxDegreeCard G

/-- Sharp repaired equality characterization for connected finite simple graphs on `|V| ≥ 2`. -/
theorem Connected.sigmaTotalIrregularity_eq_sq_sub_div_card_sub_one_iff [Nontrivial V]
    {G : SimpleGraph V} [DecidableRel G.Adj] (_hG : G.Connected) :
    G.sigmaTotalIrregularity =
      ((Fintype.card V : ℝ) * (G.maxDegree : ℝ) - 2 * (#G.edgeFinset : ℝ)) ^ 2 /
        ((Fintype.card V : ℝ) - 1) ↔
      G.IsRegular ∨ (#(Finset.univ.filter fun v : V ↦ G.degree v = G.maxDegree) = 1 ∧
        ∀ v : V, G.degree v ≠ G.maxDegree → (G.degree v : ℝ) =
          (2 * (#G.edgeFinset : ℝ) - (G.maxDegree : ℝ)) / ((Fintype.card V : ℝ) - 1)) :=
  Papers.arxiv_2411_04881.sigmaTotalIrregularity_eq_sq_sub_div_card_sub_one_iff G

/-- Irregular specialization on `|V| ≥ 2`. -/
theorem sigmaTotalIrregularity_eq_sq_sub_div_card_sub_one_iff_of_not_isRegular [Nontrivial V]
    {G : SimpleGraph V} [DecidableRel G.Adj] (hirr : ¬ G.IsRegular) :
    G.sigmaTotalIrregularity =
      ((Fintype.card V : ℝ) * (G.maxDegree : ℝ) - 2 * (#G.edgeFinset : ℝ)) ^ 2 /
        ((Fintype.card V : ℝ) - 1) ↔
      #(Finset.univ.filter fun v : V ↦ G.degree v = G.maxDegree) = 1 ∧
        ∀ v : V, G.degree v ≠ G.maxDegree → (G.degree v : ℝ) =
          (2 * (#G.edgeFinset : ℝ) - (G.maxDegree : ℝ)) / ((Fintype.card V : ℝ) - 1) :=
  (sigmaTotalIrregularity_eq_sq_sub_div_card_sub_one_iff G).trans (or_iff_right hirr)

/-- Connected irregular specialization on `|V| ≥ 2`. -/
theorem Connected.sigmaTotalIrregularity_eq_sq_sub_div_card_sub_one_iff_of_not_isRegular
    [Nontrivial V] {G : SimpleGraph V} [DecidableRel G.Adj] (hG : G.Connected)
    (hirr : ¬ G.IsRegular) :
    G.sigmaTotalIrregularity =
      ((Fintype.card V : ℝ) * (G.maxDegree : ℝ) - 2 * (#G.edgeFinset : ℝ)) ^ 2 /
        ((Fintype.card V : ℝ) - 1) ↔
      #(Finset.univ.filter fun v : V ↦ G.degree v = G.maxDegree) = 1 ∧
        ∀ v : V, G.degree v ≠ G.maxDegree → (G.degree v : ℝ) =
          (2 * (#G.edgeFinset : ℝ) - (G.maxDegree : ℝ)) / ((Fintype.card V : ℝ) - 1) :=
  (Connected.sigmaTotalIrregularity_eq_sq_sub_div_card_sub_one_iff hG).trans (or_iff_right hirr)

end SingleMaxDegreeBound

/-! ### 3. Tree $\sigma_t$-Minimization via Maximum-Degree Case Analysis -/

section TreeMinimizationViaMaxDegree
variable {V : Type*} [Fintype V]

private lemma tree_maxDegree_sub_one_mul_card_le [Nontrivial V] {T : SimpleGraph V}
    [DecidableRel T.Adj] (hT : T.IsTree) :
    (T.maxDegree - 1) * maxDegreeCard T ≤ Fintype.card V - 2 := by
  have hn2 : 2 ≤ Fintype.card V := Fintype.one_lt_card
  have h1 : ∀ u : V, 1 ≤ T.degree u := fun u ↦
    (Nat.succ_le_of_lt hT.connected.preconnected.minDegree_pos_of_nontrivial).trans
      (T.minDegree_le_degree u)
  let A := Finset.univ.filter fun u : V ↦ T.degree u = T.maxDegree
  have hle : ∑ u ∈ A, (T.degree u - 1) ≤ ∑ u : V, (T.degree u - 1) :=
    Finset.sum_le_sum_of_subset (Finset.subset_univ A)
  rw [Finset.sum_congr rfl (g := fun _ ↦ T.maxDegree - 1)
    (fun u hu ↦ by rw [(Finset.mem_filter.mp hu).2]), Finset.sum_const, ← maxDegreeCard_def,
    smul_eq_mul, mul_comm] at hle
  have hadd : ∑ u : V, (T.degree u - 1 + 1) = 2 * #T.edgeFinset :=
    (Finset.sum_congr rfl fun u _ ↦ Nat.sub_add_cancel (h1 u)).trans
      T.sum_degrees_eq_twice_card_edges
  rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, smul_eq_mul, mul_one] at hadd
  have hc := hT.card_edgeFinset; omega

private lemma sigmaTotalIrregularity_eq_four_mul_card_sub_four_of_maxDegree_three [Nontrivial V]
    {T : SimpleGraph V} [DecidableRel T.Adj] (hT : T.IsTree) (hΔ : T.maxDegree = 3)
    (hk1 : maxDegreeCard T = 1) :
    T.sigmaTotalIrregularity = 4 * (Fintype.card V : ℝ) - 4 := by
  have h1 : ∀ u : V, 1 ≤ T.degree u := fun u ↦
    (Nat.succ_le_of_lt hT.connected.preconnected.minDegree_pos_of_nontrivial).trans
      (T.minDegree_le_degree u)
  have hedge : (#T.edgeFinset : ℝ) = (Fintype.card V : ℝ) - 1 := by
    have hc := hT.card_edgeFinset
    rw [show #T.edgeFinset = Fintype.card V - 1 by omega,
      Nat.cast_sub (by have := Fintype.one_lt_card (α := V); omega), Nat.cast_one]
  have hdeg : (∑ u : V, (T.degree u : ℝ)) = 2 * ((Fintype.card V : ℝ) - 1) := by
    rw [show (∑ u : V, (T.degree u : ℝ)) = 2 * (#T.edgeFinset : ℝ) by
      exact_mod_cast T.sum_degrees_eq_twice_card_edges, hedge]
  have hgap : ∑ u : V, ((T.degree u : ℝ) - 1) * ((T.degree u : ℝ) - 2) = 2 := by
    rw [← Finset.sum_filter_add_sum_filter_not (s := (Finset.univ : Finset V))
      (p := fun u : V ↦ T.degree u = T.maxDegree),
      Finset.sum_congr rfl (g := fun _ ↦ (2 : ℝ)) (fun u hu ↦ by
        rw [(Finset.mem_filter.mp hu).2, hΔ]; norm_num),
      Finset.sum_const, ← maxDegreeCard_def, hk1,
      Finset.sum_eq_zero (fun u hu ↦ by
        have := hΔ ▸ T.degree_le_maxDegree u; have := hΔ ▸ (Finset.mem_filter.mp hu).2
        have := h1 u
        rcases (by omega : T.degree u = 1 ∨ T.degree u = 2) with hd | hd <;> rw [hd] <;> norm_num)]
    norm_num
  have hexp : ∑ u : V, ((T.degree u : ℝ) - 1) * ((T.degree u : ℝ) - 2) =
      T.firstZagrebIndex - 3 * (∑ u : V, (T.degree u : ℝ)) + 2 * (Fintype.card V : ℝ) := by
    rw [Finset.sum_congr rfl (fun _ _ ↦ by ring : ∀ u ∈ (Finset.univ : Finset V),
        ((T.degree u : ℝ) - 1) * ((T.degree u : ℝ) - 2) =
          ((T.degree u : ℝ) ^ 2 - 3 * (T.degree u : ℝ)) + 2),
      Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum, Finset.sum_const,
      Finset.card_univ, nsmul_eq_mul, ← T.firstZagrebIndex_eq_sum_degree_sq]; ring
  rw [sigmaTotalIrregularity_eq_card_mul_firstZagrebIndex_sub,
    show T.firstZagrebIndex = 4 * (Fintype.card V : ℝ) - 4 by linarith, hedge]; ring

private lemma tree_strict_gt_or_iso_pathGraph {T : SimpleGraph V} [DecidableRel T.Adj]
    (hT : T.IsTree) :
    2 * (Fintype.card V : ℝ) - 4 < T.sigmaTotalIrregularity ∨
      (2 ≤ Fintype.card V ∧ T.sigmaTotalIrregularity = 2 * (Fintype.card V : ℝ) - 4 ∧
        Nonempty (T ≃g SimpleGraph.pathGraph (Fintype.card V))) := by
  have : Nonempty V := hT.connected.nonempty
  have hn1 : 1 ≤ Fintype.card V := Fintype.card_pos
  rcases eq_or_lt_of_le hn1 with hcard1 | hn2
  · left; have hcard : (Fintype.card V : ℝ) = 1 := by exact_mod_cast hcard1.symm
    linarith [T.sigmaTotalIrregularity_nonneg]
  · have : Nontrivial V := Fintype.one_lt_card_iff_nontrivial.mp hn2
    have hedge : (#T.edgeFinset : ℝ) = (Fintype.card V : ℝ) - 1 := by
      have hc := hT.card_edgeFinset
      rw [show #T.edgeFinset = Fintype.card V - 1 by omega, Nat.cast_sub hn1, Nat.cast_one]
    rcases le_or_gt T.maxDegree 2 with hΔ2 | hΔ3
    · obtain ⟨e⟩ := hT.nonempty_iso_pathGraph_of_degree_le_two
        (fun x ↦ (T.degree_le_maxDegree x).trans hΔ2)
      exact Or.inr ⟨hn2, e.sigmaTotalIrregularity_eq.trans
        (sigmaTotalIrregularity_pathGraph_eq_two_mul_sub_four hn2), ⟨e⟩⟩
    · left; rcases eq_or_lt_of_le (Nat.succ_le_of_lt hΔ3) with hΔ_eq3 | hΔ4
      · have hΔ3' : T.maxDegree = 3 := hΔ_eq3.symm
        have hbound := tree_maxDegree_sub_one_mul_card_le hT; rw [hΔ3'] at hbound
        rcases eq_or_lt_of_le (one_le_maxDegreeCard T) with hk_eq1 | hk2
        · rw [← hk_eq1] at hbound
          rw [sigmaTotalIrregularity_eq_four_mul_card_sub_four_of_maxDegree_three hT hΔ3'
            hk_eq1.symm]
          linarith [show (4 : ℝ) ≤ (Fintype.card V : ℝ) by exact_mod_cast (by omega : 4 ≤ _)]
        · have hn6' : (6 : ℝ) ≤ (Fintype.card V : ℝ) := by exact_mod_cast (by omega : 6 ≤ _)
          have hk_lt : maxDegreeCard T < Fintype.card V := by omega
          have hthm :=
            Connected.maxDegreeCard_div_mul_sq_sub_le_sigmaTotalIrregularity hT.connected hk_lt
          rw [hΔ3', Nat.cast_ofNat, hedge, show (Fintype.card V : ℝ) * 3 -
            2 * ((Fintype.card V : ℝ) - 1) = (Fintype.card V : ℝ) + 2 by ring] at hthm
          have hk2' : (2 : ℝ) ≤ (maxDegreeCard T : ℝ) := by exact_mod_cast hk2
          have hn_sub2 : 0 < (Fintype.card V : ℝ) - 2 := by linarith
          have hcoeff : 2 / ((Fintype.card V : ℝ) - 2) ≤
              (maxDegreeCard T : ℝ) / ((Fintype.card V : ℝ) - (maxDegreeCard T : ℝ)) := by
            rw [div_le_div_iff₀ hn_sub2 (card_sub_maxDegreeCard_pos hk_lt)]; nlinarith
          have hlt2 : 2 * (Fintype.card V : ℝ) - 4 <
              (2 / ((Fintype.card V : ℝ) - 2)) * ((Fintype.card V : ℝ) + 2) ^ 2 := by
            rw [div_mul_eq_mul_div, lt_div_iff₀ hn_sub2]; nlinarith
          exact hlt2.trans_le ((mul_le_mul_of_nonneg_right hcoeff (sq_nonneg _)).trans hthm)
      · have h3le : 3 ≤ Fintype.card V - 2 :=
          (Nat.mul_le_mul (by omega : 3 ≤ T.maxDegree - 1) (one_le_maxDegreeCard T)).trans
            (tree_maxDegree_sub_one_mul_card_le hT)
        have hn5' : (5 : ℝ) ≤ (Fintype.card V : ℝ) := by exact_mod_cast (by omega : 5 ≤ _)
        have hΔ4' : (4 : ℝ) ≤ (T.maxDegree : ℝ) := by exact_mod_cast hΔ4
        have hn_sub1 : 0 < (Fintype.card V : ℝ) - 1 := by linarith
        have hcor := Connected.sq_sub_div_card_sub_one_le_sigmaTotalIrregularity hT.connected
        rw [hedge] at hcor
        have hlt4 : 2 * (Fintype.card V : ℝ) - 4 <
            (2 * (Fintype.card V : ℝ) + 2) ^ 2 / ((Fintype.card V : ℝ) - 1) := by
          rw [lt_div_iff₀ hn_sub1]; nlinarith
        exact hlt4.trans_le ((div_le_div_of_nonneg_right
          (pow_le_pow_left₀ (by linarith) (by nlinarith) 2) hn_sub1.le).trans hcor)

/-- For every tree `T` on `V`, $2\,|V| - 4 \le \sigma_t(T)$, proved via maximum-degree case
analysis. -/
theorem two_mul_card_sub_four_le_sigmaTotalIrregularity_of_isTree {T : SimpleGraph V}
    [DecidableRel T.Adj] (hT : T.IsTree) :
    2 * (Fintype.card V : ℝ) - 4 ≤ T.sigmaTotalIrregularity :=
  (tree_strict_gt_or_iso_pathGraph hT).elim le_of_lt fun h ↦ h.2.1.ge

/-- For every tree `T` on `V`, $\sigma_t(T) = 2\,|V| - 4$ iff `2 ≤ |V|` and `T` is isomorphic to
`SimpleGraph.pathGraph |V|`. -/
theorem sigmaTotalIrregularity_eq_two_mul_card_sub_four_iff_of_isTree {T : SimpleGraph V}
    [DecidableRel T.Adj] (hT : T.IsTree) :
    T.sigmaTotalIrregularity = 2 * (Fintype.card V : ℝ) - 4 ↔
      2 ≤ Fintype.card V ∧ Nonempty (T ≃g SimpleGraph.pathGraph (Fintype.card V)) :=
  ⟨fun heq ↦ (tree_strict_gt_or_iso_pathGraph hT).elim (fun hlt ↦ by linarith)
      fun ⟨hn2, _, hiso⟩ ↦ ⟨hn2, hiso⟩,
    fun ⟨hn2, ⟨e⟩⟩ ↦
      e.sigmaTotalIrregularity_eq.trans (sigmaTotalIrregularity_pathGraph_eq_two_mul_sub_four hn2)⟩

/-- Nontrivial specialization:
$\sigma_t(T) = 2\,|V| - 4 \iff \mathrm{Nonempty}(T \simeq_g P_{|V|})$. -/
theorem Nontrivial.sigmaTotalIrregularity_eq_two_mul_card_sub_four_iff_of_isTree [Nontrivial V]
    {T : SimpleGraph V} [DecidableRel T.Adj] (hT : T.IsTree) :
    T.sigmaTotalIrregularity = 2 * (Fintype.card V : ℝ) - 4 ↔
      Nonempty (T ≃g SimpleGraph.pathGraph (Fintype.card V)) :=
  (Papers.arxiv_2411_04881.sigmaTotalIrregularity_eq_two_mul_card_sub_four_iff_of_isTree
    hT).trans (and_iff_right Fintype.one_lt_card)

/-- Boundary counterexample on `SimpleGraph.pathGraph 1` for the literal $n = 1$ equality
statement of Corollary 18: `SimpleGraph.pathGraph 1` is a tree isomorphic to
`SimpleGraph.pathGraph (Fintype.card (Fin 1))`, yet $\sigma_t(P_1) = 0 \ne 2 \cdot 1 - 4 = -2$. -/
theorem pathGraph_one_counterexample :
    (SimpleGraph.pathGraph 1).IsTree ∧
      Nonempty (SimpleGraph.pathGraph 1 ≃g SimpleGraph.pathGraph (Fintype.card (Fin 1))) ∧
      (SimpleGraph.pathGraph 1).sigmaTotalIrregularity ≠
        2 * (Fintype.card (Fin 1) : ℝ) - 4 := by
  refine ⟨SimpleGraph.isTree_pathGraph.mpr one_ne_zero, ⟨by rw [Fintype.card_fin]⟩, ?_⟩
  rw [SimpleGraph.sigmaTotalIrregularity_pathGraph_of_le_two (by decide), Fintype.card_fin]
  norm_num

end TreeMinimizationViaMaxDegree

/-! ### 4. Edge-Transfer Decrease, Global Parity Lower Bound, and Tightness Witnesses -/

section GlobalIrregularLowerBound

private lemma degree_sup_edge {V : Type*} [Fintype V] [DecidableEq V] {G : SimpleGraph V}
    [DecidableRel G.Adj] {w v z : V} (hwv : w ≠ v) (hnadj : ¬ G.Adj w v) :
    (G ⊔ SimpleGraph.edge w v).degree z =
      if z = w ∨ z = v then G.degree z + 1 else G.degree z := by
  rw [← (G ⊔ SimpleGraph.edge w v).card_neighborFinset_eq_degree, ← G.card_neighborFinset_eq_degree]
  split_ifs with hz
  · let t : V := if z = w then v else w
    have hnot : t ∉ G.neighborFinset z := by
      rw [G.mem_neighborFinset]; rcases hz with rfl | rfl <;> simp [t, hwv.symm, hnadj, G.adj_comm]
    rw [show (G ⊔ SimpleGraph.edge w v).neighborFinset z = insert t (G.neighborFinset z) by
      ext x; simp only [SimpleGraph.mem_neighborFinset, SimpleGraph.sup_adj, SimpleGraph.edge_adj,
        Finset.mem_insert, t]; rcases hz with rfl | rfl <;> grind,
      Finset.card_insert_of_notMem hnot]
  · push Not at hz; congr 1; ext x
    simp only [SimpleGraph.mem_neighborFinset, SimpleGraph.sup_adj, SimpleGraph.edge_adj]; grind

private lemma degree_sdiff_edge {V : Type*} [Fintype V] [DecidableEq V] {G : SimpleGraph V}
    [DecidableRel G.Adj] {u v z : V} (hadj : G.Adj u v) :
    (G \ SimpleGraph.edge u v).degree z =
      if z = u ∨ z = v then G.degree z - 1 else G.degree z := by
  have huv : u ≠ v := G.ne_of_adj hadj
  rw [← (G \ SimpleGraph.edge u v).card_neighborFinset_eq_degree, ← G.card_neighborFinset_eq_degree]
  split_ifs with hz
  · let t : V := if z = u then v else u
    have hmem : t ∈ G.neighborFinset z := by
      rw [G.mem_neighborFinset]; rcases hz with rfl | rfl <;> simp [t, huv.symm, hadj, hadj.symm]
    rw [show (G \ SimpleGraph.edge u v).neighborFinset z = (G.neighborFinset z).erase t by
      ext x; simp only [SimpleGraph.mem_neighborFinset, SimpleGraph.sdiff_adj, SimpleGraph.edge_adj,
        Finset.mem_erase, t]; rcases hz with rfl | rfl <;> grind,
      Finset.card_erase_of_mem hmem]
  · push Not at hz; congr 1; ext x
    simp only [SimpleGraph.mem_neighborFinset, SimpleGraph.sdiff_adj, SimpleGraph.edge_adj]; grind

/-- **Edge-transfer $\sigma_t$-decrease**: if `G.degree w + 2 ≤ G.degree u`, there exists a
neighbor `v` of `u` distinct from and non-adjacent to `w` such that transferring `{u, v}` to
`{w, v}` preserves `#G.edgeFinset`, updates `u` and `w` by `-1` and `+1`, fixes all other degrees,
and strictly decreases `sigmaTotalIrregularity`. -/
theorem exists_edge_transfer_sigmaTotalIrregularity_lt {V : Type*} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} [DecidableRel G.Adj] {u w : V} (hdeg : G.degree w + 2 ≤ G.degree u) :
    ∃ v : V, v ≠ w ∧ G.Adj u v ∧ ¬ G.Adj w v ∧
      #((G ⊔ SimpleGraph.edge w v) \ SimpleGraph.edge u v).edgeFinset = #G.edgeFinset ∧
      ((G ⊔ SimpleGraph.edge w v) \ SimpleGraph.edge u v).degree u = G.degree u - 1 ∧
      ((G ⊔ SimpleGraph.edge w v) \ SimpleGraph.edge u v).degree w = G.degree w + 1 ∧
      (∀ z : V, z ≠ u → z ≠ w →
        ((G ⊔ SimpleGraph.edge w v) \ SimpleGraph.edge u v).degree z = G.degree z) ∧
      ((G ⊔ SimpleGraph.edge w v) \ SimpleGraph.edge u v).sigmaTotalIrregularity <
        G.sigmaTotalIrregularity := by
  have huw : u ≠ w := fun h ↦ by subst h; omega
  obtain ⟨v, hvu_mem, hvw_not⟩ : ∃ v ∈ G.neighborFinset u, v ∉ insert w (G.neighborFinset w) := by
    by_contra! hsub; have hcard := Finset.card_le_card hsub
    rw [Finset.card_insert_of_notMem (G.notMem_neighborFinset_self w),
      G.card_neighborFinset_eq_degree, G.card_neighborFinset_eq_degree] at hcard; omega
  have huv : G.Adj u v := (G.mem_neighborFinset u v).mp hvu_mem
  have huv_ne : u ≠ v := G.ne_of_adj huv
  have hvw_ne : v ≠ w := fun h ↦ hvw_not (Finset.mem_insert.mpr (Or.inl h))
  have hwv_not : ¬ G.Adj w v := fun h ↦
    hvw_not (Finset.mem_insert.mpr (Or.inr ((G.mem_neighborFinset w v).mpr h)))
  let G' : SimpleGraph V := (G ⊔ SimpleGraph.edge w v) \ SimpleGraph.edge u v
  have huv₁ : (G ⊔ SimpleGraph.edge w v).Adj u v := Or.inl huv
  have hdu : G'.degree u = G.degree u - 1 := by
    rw [degree_sdiff_edge huv₁, degree_sup_edge hvw_ne.symm hwv_not]; simp [huw, huv_ne]
  have hdw : G'.degree w = G.degree w + 1 := by
    rw [degree_sdiff_edge huv₁, degree_sup_edge hvw_ne.symm hwv_not]; simp [huw.symm, hvw_ne.symm]
  have hdz : ∀ z : V, z ≠ u → z ≠ w → G'.degree z = G.degree z := fun z hzu hzw ↦ by
    rw [degree_sdiff_edge huv₁, degree_sup_edge hvw_ne.symm hwv_not]
    by_cases hzv : z = v <;> simp [hzu, hzw, hzv]
  have hedge : #G'.edgeFinset = #G.edgeFinset := by
    have hsum' : ∑ z : V, G'.degree z = 2 * #G'.edgeFinset := by
      convert G'.sum_degrees_eq_twice_card_edges
    have h0 : ∑ z : V, ((G'.degree z : ℤ) - (G.degree z : ℤ)) = 0 := by
      rw [← Finset.sum_subset (Finset.subset_univ ({u, w} : Finset V)) fun z _ hz ↦ by
        simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hz
        rw [hdz z hz.1 hz.2, sub_self],
        Finset.sum_pair huw, hdu, hdw, Nat.cast_sub (by omega : 1 ≤ G.degree u)]; push_cast; ring
    have hdiff : ∑ z : V, (G'.degree z : ℤ) = ∑ z : V, (G.degree z : ℤ) := by
      linarith [Finset.sum_sub_distrib (s := Finset.univ)
        (f := fun z : V ↦ (G'.degree z : ℤ)) (g := fun z : V ↦ (G.degree z : ℤ))]
    have h2 : (2 * #G'.edgeFinset : ℤ) = (2 * #G.edgeFinset : ℤ) :=
      (by exact_mod_cast hsum'.symm : (2 * #G'.edgeFinset : ℤ) = _).trans
        (hdiff.trans (by exact_mod_cast G.sum_degrees_eq_twice_card_edges))
    omega
  have hupd : (fun z : V ↦ (G'.degree z : ℝ)) =
      Function.update (Function.update (fun z : V ↦ (G.degree z : ℝ)) u ((G.degree u : ℝ) - 1))
        w ((G.degree w : ℝ) + 1) := by
    ext z; by_cases hzw : z = w
    · subst hzw; simp [hdw]
    · by_cases hzu : z = u
      · subst hzu; simp [Function.update_of_ne hzw, hdu, Nat.cast_sub (by omega : 1 ≤ G.degree z)]
      · simp [hzw, hzu, hdz z hzu hzw]
  have hvar_lt : G'.degreeVariance < G.degreeVariance := by
    rw [degreeVariance_eq_seqVariance, degreeVariance_eq_seqVariance, hupd]
    exact seqVariance_update_sub_one_add_one_lt huw (by exact_mod_cast hdeg)
  refine ⟨v, hvw_ne, huv, hwv_not, hedge, hdu, hdw, hdz, ?_⟩
  rw [sigmaTotalIrregularity_eq_card_sq_mul_degreeVariance,
    sigmaTotalIrregularity_eq_card_sq_mul_degreeVariance]
  exact mul_lt_mul_of_pos_left hvar_lt
    (sq_pos_of_pos (Nat.cast_pos.mpr (@Fintype.card_pos V _ ⟨u⟩)))

private lemma three_le_card_of_not_isRegular {V : Type*} [Fintype V] {G : SimpleGraph V}
    [DecidableRel G.Adj] (hirr : ¬ G.IsRegular) : 3 ≤ Fintype.card V := by
  by_contra! hlt; apply hirr; rcases le_or_gt (Fintype.card V) 1 with h1 | h2
  · have : Subsingleton V := Fintype.card_le_one_iff_subsingleton.mp h1
    exact ⟨0, fun v ↦ G.degree_eq_zero_of_subsingleton v⟩
  · classical
    obtain ⟨u⟩ : Nonempty V := Fintype.card_pos_iff.mp (by omega)
    refine ⟨G.degree u, fun v ↦ ?_⟩; by_cases huv : v = u
    · subst huv; rfl
    · have hsum := G.sum_degrees_eq_twice_card_edges
      rw [← Finset.eq_univ_of_card ({v, u} : Finset V) (by rw [Finset.card_pair huv]; omega),
        Finset.sum_pair huv] at hsum
      have := G.degree_lt_card_verts v; have := G.degree_lt_card_verts u; omega

private def doubleSigmaNat {V : Type*} [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj] : ℕ :=
  ∑ u : V, ∑ v : V, (G.degree u - G.degree v + (G.degree v - G.degree u)) ^ 2

private lemma doubleSigmaNat_lt_of_lt {V : Type*} [Fintype V] {G₁ G₂ : SimpleGraph V}
    [DecidableRel G₁.Adj] [DecidableRel G₂.Adj]
    (h : G₁.sigmaTotalIrregularity < G₂.sigmaTotalIrregularity) :
    doubleSigmaNat G₁ < doubleSigmaNat G₂ := by
  have hcast : ∀ (G : SimpleGraph V) [DecidableRel G.Adj],
      (doubleSigmaNat G : ℝ) = 2 * G.sigmaTotalIrregularity := fun G _ ↦ by
    rw [G.two_mul_sigmaTotalIrregularity_eq_sum_pairs]; dsimp [doubleSigmaNat]; push_cast
    refine Finset.sum_congr rfl fun u _ ↦ Finset.sum_congr rfl fun v _ ↦ ?_
    rcases le_or_gt (G.degree u) (G.degree v) with hle | hlt
    · rw [Nat.sub_eq_zero_of_le hle, Nat.cast_zero, zero_add, Nat.cast_sub hle]; ring
    · rw [Nat.sub_eq_zero_of_le hlt.le, Nat.cast_zero, add_zero, Nat.cast_sub hlt.le]
  exact_mod_cast (by rw [hcast G₁, hcast G₂]; linarith :
    (doubleSigmaNat G₁ : ℝ) < (doubleSigmaNat G₂ : ℝ))

private lemma two_degree_edges_and_sigma {V : Type*} [Fintype V] {G : SimpleGraph V}
    [DecidableRel G.Adj] (S : Finset V) {a : ℕ}
    (hS1 : ∀ v ∈ S, G.degree v = a + 1) (hS0 : ∀ v, v ∉ S → G.degree v = a) :
    2 * #G.edgeFinset = Fintype.card V * a + #S ∧
      G.sigmaTotalIrregularity = (#S : ℝ) * ((Fintype.card V : ℝ) - (#S : ℝ)) := by
  classical
  have hfilt : Finset.univ.filter (fun v : V ↦ v ∈ S) = S := by ext v; simp
  have hsum : 2 * #G.edgeFinset = Fintype.card V * a + #S := by
    have hs := G.sum_degrees_eq_twice_card_edges.symm
    rw [Finset.sum_congr rfl (g := fun v ↦ a + if v ∈ S then 1 else 0) (fun v _ ↦ by
        split_ifs with hv; exacts [hS1 v hv, (hS0 v hv).trans (Nat.add_zero a).symm]),
      Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, smul_eq_mul, Finset.sum_boole,
      hfilt, Nat.cast_id] at hs; exact hs
  have hM1 : G.firstZagrebIndex =
      (Fintype.card V : ℝ) * (a : ℝ) ^ 2 + (2 * (a : ℝ) + 1) * (#S : ℝ) := by
    rw [G.firstZagrebIndex_eq_sum_degree_sq, Finset.sum_congr rfl
      (g := fun v ↦ (a : ℝ) ^ 2 + (2 * (a : ℝ) + 1) * if v ∈ S then (1 : ℝ) else 0) (fun v _ ↦ by
        split_ifs with hv
        · rw [hS1 v hv, Nat.cast_add, Nat.cast_one]; ring
        · rw [hS0 v hv]; ring),
      Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, nsmul_eq_mul, ← Finset.mul_sum,
      Finset.sum_boole, hfilt]
  refine ⟨hsum, ?_⟩; rw [sigmaTotalIrregularity_eq_card_mul_firstZagrebIndex_sub, hM1,
    show 4 * (#G.edgeFinset : ℝ) ^ 2 = (2 * (#G.edgeFinset : ℝ)) ^ 2 by ring,
    show 2 * (#G.edgeFinset : ℝ) = (Fintype.card V : ℝ) * (a : ℝ) + (#S : ℝ) by
      exact_mod_cast hsum]; ring

private lemma sigmaTotalIrregularity_ge_of_maxDegree_le_minDegree_add_one {V : Type*} [Fintype V]
    {G : SimpleGraph V} [DecidableRel G.Adj] (hirr : ¬ G.IsRegular)
    (hgap : G.maxDegree ≤ G.minDegree + 1) :
    (if Odd (Fintype.card V) then (Fintype.card V : ℝ) - 1
      else 2 * (Fintype.card V : ℝ) - 4) ≤ G.sigmaTotalIrregularity := by
  have hn3 : 3 ≤ Fintype.card V := three_le_card_of_not_isRegular hirr
  have : Nonempty V := Fintype.card_pos_iff.mp (by omega)
  have hk := (maxDegreeCard_lt_card_iff_not_isRegular G).mpr hirr
  have hk1 : 1 ≤ maxDegreeCard G := one_le_maxDegreeCard G
  have hlt : G.minDegree < G.maxDegree := by
    by_contra! hle; exact hirr ⟨G.minDegree, fun v ↦
      le_antisymm ((G.degree_le_maxDegree v).trans hle) (G.minDegree_le_degree v)⟩
  obtain ⟨hsum, hsigma⟩ := two_degree_edges_and_sigma (G := G)
    (Finset.univ.filter fun v : V ↦ G.degree v = G.maxDegree)
    (fun v hv ↦ ((Finset.mem_filter.mp hv).2).trans (by omega : G.maxDegree = G.minDegree + 1))
    (fun v hv ↦ by
      have hne : G.degree v ≠ G.maxDegree :=
        fun h ↦ hv (Finset.mem_filter.mpr ⟨Finset.mem_univ v, h⟩)
      have := G.minDegree_le_degree v; have := G.degree_le_maxDegree v; omega)
  rw [← maxDegreeCard_def] at hsum hsigma; rw [hsigma]; split_ifs with hodd
  · have hk_lo : (1 : ℝ) ≤ (maxDegreeCard G : ℝ) := by exact_mod_cast hk1
    have hk_hi : (maxDegreeCard G : ℝ) ≤ (Fintype.card V : ℝ) - 1 := by
      rw [← Nat.cast_one, ← Nat.cast_sub (by omega : 1 ≤ Fintype.card V)]
      exact_mod_cast (by omega : maxDegreeCard G ≤ Fintype.card V - 1)
    nlinarith [mul_nonneg (sub_nonneg.mpr hk_lo) (sub_nonneg.mpr hk_hi)]
  · obtain ⟨m, hm⟩ := Nat.not_odd_iff_even.mp hodd; rw [hm, Nat.add_mul] at hsum
    have hk_lo : (2 : ℝ) ≤ (maxDegreeCard G : ℝ) := by exact_mod_cast (by omega : 2 ≤ _)
    have hk_hi : (maxDegreeCard G : ℝ) ≤ (Fintype.card V : ℝ) - 2 := by
      rw [← Nat.cast_ofNat, ← Nat.cast_sub (by omega : 2 ≤ Fintype.card V)]
      exact_mod_cast (by omega : maxDegreeCard G ≤ Fintype.card V - 2)
    nlinarith [mul_nonneg (sub_nonneg.mpr hk_lo) (sub_nonneg.mpr hk_hi)]

private lemma sigmaTotalIrregularity_eq_two_mul_card_of_three_level {V : Type*} [Fintype V]
    {G : SimpleGraph V} [DecidableRel G.Adj] {u w : V} (huw : u ≠ w) {a : ℕ}
    (ha1 : 1 ≤ a) (hu : G.degree u = a + 1) (hw : G.degree w = a - 1)
    (hz : ∀ z : V, z ≠ u → z ≠ w → G.degree z = a) :
    G.sigmaTotalIrregularity = 2 * (Fintype.card V : ℝ) := by
  classical
  have : Nonempty V := ⟨u⟩
  have hdiff_sum : ∑ v : V, ((G.degree v : ℝ) - (a : ℝ)) = 0 := by
    rw [← Finset.sum_subset (Finset.subset_univ ({u, w} : Finset V)) fun z _ hnot ↦ by
      simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hnot
      rw [hz z hnot.1 hnot.2, sub_self],
      Finset.sum_pair huw, hu, hw, Nat.cast_add, Nat.cast_one, Nat.cast_sub ha1, Nat.cast_one]; ring
  rw [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, nsmul_eq_mul,
    sub_eq_zero] at hdiff_sum
  have havg : G.averageDegree = (a : ℝ) := by
    rw [G.averageDegree_eq_sum_degrees_div, hdiff_sum,
      mul_div_cancel_left₀ _ (Nat.cast_ne_zero.mpr Fintype.card_ne_zero)]
  rw [sigmaTotalIrregularity_eq_card_sq_mul_degreeVariance, sq, mul_assoc,
    card_mul_degreeVariance_eq_sum_sq_sub, havg,
    ← Finset.sum_subset (Finset.subset_univ ({u, w} : Finset V)) fun z _ hnot ↦ by
      simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hnot
      rw [hz z hnot.1 hnot.2, sub_self, zero_pow two_ne_zero],
    Finset.sum_pair huw, hu, hw, Nat.cast_add, Nat.cast_one, Nat.cast_sub ha1, Nat.cast_one]; ring

/-- For every irregular finite simple graph `G` (`¬ G.IsRegular`), $\sigma_t(G) \ge |V| - 1$ when
`|V|` is odd and $\sigma_t(G) \ge 2\,|V| - 4$ when `|V|` is even. -/
theorem sigmaTotalIrregularity_ge_of_not_isRegular {V : Type*} [Fintype V] {G : SimpleGraph V}
    [DecidableRel G.Adj] (hirr : ¬ G.IsRegular) :
    (if Odd (Fintype.card V) then (Fintype.card V : ℝ) - 1
      else 2 * (Fintype.card V : ℝ) - 4) ≤ G.sigmaTotalIrregularity := by
  classical
  suffices hmain : ∀ (K : ℕ) (H : SimpleGraph V) [DecidableRel H.Adj], ¬ H.IsRegular →
      doubleSigmaNat H = K → (if Odd (Fintype.card V) then (Fintype.card V : ℝ) - 1
        else 2 * (Fintype.card V : ℝ) - 4) ≤ H.sigmaTotalIrregularity from
    hmain (doubleSigmaNat G) G hirr rfl
  intro K; induction K using Nat.strong_induction_on with
  | ind K ih =>
    intro H _ hHirr hHK
    have hn3 : 3 ≤ Fintype.card V := three_le_card_of_not_isRegular hHirr
    have : Nonempty V := Fintype.card_pos_iff.mp (by omega)
    rcases lt_or_ge H.maxDegree (H.minDegree + 2) with hgap1 | hgap2
    · exact sigmaTotalIrregularity_ge_of_maxDegree_le_minDegree_add_one hHirr (by omega)
    · obtain ⟨u, hu_max⟩ := H.exists_maximal_degree_vertex
      obtain ⟨w, hw_min⟩ := H.exists_minimal_degree_vertex
      obtain ⟨v, _, _, _, -, hdu, hdw, hdz, hlt⟩ :=
        exists_edge_transfer_sigmaTotalIrregularity_lt (by omega : H.degree w + 2 ≤ H.degree u)
      let H' : SimpleGraph V := (H ⊔ SimpleGraph.edge w v) \ SimpleGraph.edge u v
      change H'.degree u = H.degree u - 1 at hdu; change H'.degree w = H.degree w + 1 at hdw
      change H'.sigmaTotalIrregularity < H.sigmaTotalIrregularity at hlt
      by_cases hH'reg : H'.IsRegular
      · obtain ⟨a, ha⟩ := hH'reg
        have huw : u ≠ w := fun h ↦ by subst h; omega
        have ha1 : 1 ≤ a := by have := ha w; omega
        have hu_deg : H.degree u = a + 1 := by have := ha u; omega
        have hw_deg : H.degree w = a - 1 := by have := ha w; omega
        have hz_deg : ∀ z : V, z ≠ u → z ≠ w → H.degree z = a := fun z hzu hzw ↦
          (hdz z hzu hzw).symm.trans (ha z)
        have hu_lt_card : a + 1 < Fintype.card V := hu_deg ▸ H.degree_lt_card_verts u
        obtain ⟨z, hz_mem, hzw_not⟩ :
            ∃ z ∈ (Finset.univ.erase u).erase w, z ∉ H.neighborFinset w := by
          by_contra! hsub; have hcard := Finset.card_le_card hsub
          rw [Finset.card_erase_of_mem (Finset.mem_erase.mpr ⟨huw.symm, Finset.mem_univ w⟩),
            Finset.card_erase_of_mem (Finset.mem_univ u), Finset.card_univ,
            H.card_neighborFinset_eq_degree, hw_deg] at hcard; omega
        have hzw_ne : z ≠ w := Finset.ne_of_mem_erase hz_mem
        have hzu_ne : z ≠ u := Finset.ne_of_mem_erase (Finset.mem_of_mem_erase hz_mem)
        have hwz_not : ¬ H.Adj w z := (H.mem_neighborFinset w z).not.mp hzw_not
        let H'' : SimpleGraph V := H ⊔ SimpleGraph.edge w z
        have hH''_u : H''.degree u = a + 1 := by
          rw [degree_sup_edge hzw_ne.symm hwz_not]; simp [huw, hzu_ne.symm, hu_deg]
        have hH''_z : H''.degree z = a + 1 := by
          rw [degree_sup_edge hzw_ne.symm hwz_not]; simp [hz_deg z hzu_ne hzw_ne]
        have hH''_w : H''.degree w = a := by
          rw [degree_sup_edge hzw_ne.symm hwz_not]; simp [hw_deg]; omega
        have hH''_other : ∀ y : V, y ∉ ({u, z} : Finset V) → H''.degree y = a := fun y hy ↦ by
          simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hy
          by_cases hyw : y = w
          · exact hyw ▸ hH''_w
          · rw [degree_sup_edge hzw_ne.symm hwz_not]; simp [hyw, hy.2, hz_deg y hy.1 hyw]
        have hH''_irr : ¬ H''.IsRegular := fun ⟨d, hd⟩ ↦ by
          have := (hd u).symm.trans hH''_u; have := (hd w).symm.trans hH''_w; omega
        have hH''_lt : H''.sigmaTotalIrregularity < H.sigmaTotalIrregularity := by
          have hH''_val := (two_degree_edges_and_sigma (G := H'') ({u, z} : Finset V)
            (fun y hy ↦ (Finset.mem_insert.mp hy).elim (· ▸ hH''_u)
              (fun h ↦ Finset.mem_singleton.mp h ▸ hH''_z)) hH''_other).2
          rw [Finset.card_pair hzu_ne.symm, Nat.cast_ofNat] at hH''_val
          rw [hH''_val, sigmaTotalIrregularity_eq_two_mul_card_of_three_level huw ha1 hu_deg
            hw_deg hz_deg]; linarith [show (3 : ℝ) ≤ (Fintype.card V : ℝ) by exact_mod_cast hn3]
        exact (ih _ (hHK ▸ doubleSigmaNat_lt_of_lt hH''_lt) H'' hH''_irr rfl).trans hH''_lt.le
      · exact (ih _ (hHK ▸ doubleSigmaNat_lt_of_lt hlt) H' hH'reg rfl).trans hlt.le

/-- Odd-order specialization: $|V| - 1 \le \sigma_t(G)$. -/
theorem card_sub_one_le_sigmaTotalIrregularity_of_not_isRegular_of_odd {V : Type*} [Fintype V]
    {G : SimpleGraph V} [DecidableRel G.Adj] (hirr : ¬ G.IsRegular) (hodd : Odd (Fintype.card V)) :
    (Fintype.card V : ℝ) - 1 ≤ G.sigmaTotalIrregularity := by
  have h := sigmaTotalIrregularity_ge_of_not_isRegular hirr; split_ifs at h; exact h

/-- Even-order specialization: $2\,|V| - 4 \le \sigma_t(G)$. -/
theorem two_mul_card_sub_four_le_sigmaTotalIrregularity_of_not_isRegular_of_even {V : Type*}
    [Fintype V] {G : SimpleGraph V} [DecidableRel G.Adj] (hirr : ¬ G.IsRegular)
    (heven : Even (Fintype.card V)) :
    2 * (Fintype.card V : ℝ) - 4 ≤ G.sigmaTotalIrregularity := by
  have hnot_odd : ¬ Odd (Fintype.card V) := Nat.not_odd_iff_even.mpr heven
  have h := sigmaTotalIrregularity_ge_of_not_isRegular hirr; split_ifs at h; exact h

/-- Extremal graph on `Fin n` deleting disjoint pairs `{2i, 2i + 1}` on `{0, …, n - 2}`. -/
def oddMinIrregularGraph (n : ℕ) : SimpleGraph (Fin n) where
  Adj u v := u ≠ v ∧ ¬ (u.1 + 1 < n ∧ v.1 + 1 < n ∧ u.1 / 2 = v.1 / 2)
  symm := ⟨fun _ _ ⟨hne, hnot⟩ ↦ ⟨hne.symm, fun ⟨hv, hu, hdiv⟩ ↦ hnot ⟨hu, hv, hdiv.symm⟩⟩⟩
  loopless := ⟨fun _ h ↦ h.1 rfl⟩

/-- Decidable adjacency instance on `oddMinIrregularGraph n`. -/
instance instDecidableRelOddMinIrregularGraphAdj (n : ℕ) :
    DecidableRel (oddMinIrregularGraph n).Adj := fun u v ↦
  inferInstanceAs (Decidable (u ≠ v ∧ ¬ (u.1 + 1 < n ∧ v.1 + 1 < n ∧ u.1 / 2 = v.1 / 2)))

/-- Characterization of `oddMinIrregularGraph n` via `SimpleGraph.fromRel`. -/
theorem oddMinIrregularGraph_def (n : ℕ) : oddMinIrregularGraph n = SimpleGraph.fromRel
    (fun u v : Fin n ↦ ¬ (u.1 + 1 < n ∧ v.1 + 1 < n ∧ u.1 / 2 = v.1 / 2)) := by
  ext u v; simp only [oddMinIrregularGraph, SimpleGraph.fromRel_adj, ne_eq]
  exact ⟨fun ⟨hne, h⟩ ↦ ⟨hne, Or.inl h⟩,
    fun ⟨hne, h⟩ ↦ ⟨hne, h.elim id fun h2 ⟨hu, hv, hd⟩ ↦ h2 ⟨hv, hu, hd.symm⟩⟩⟩

/-- Adjacency characterization in `oddMinIrregularGraph n`. -/
@[simp, grind =] theorem oddMinIrregularGraph_adj {n : ℕ} {u v : Fin n} :
    (oddMinIrregularGraph n).Adj u v ↔
      u ≠ v ∧ ¬ (u.1 + 1 < n ∧ v.1 + 1 < n ∧ u.1 / 2 = v.1 / 2) := by rfl

/-- For `1 ≤ n`, `oddMinIrregularGraph n` is connected via the universal vertex `n - 1`. -/
theorem connected_oddMinIrregularGraph {n : ℕ} (hn : 1 ≤ n) : (oddMinIrregularGraph n).Connected :=
  SimpleGraph.Connected.of_isUniversal (v := ⟨n - 1, by omega⟩)
    fun _ hv ↦ ⟨hv, fun ⟨hl, _, _⟩ ↦ by dsimp at hl; omega⟩

/-- For `1 ≤ n`, vertex `⟨n - 1, _⟩` of `oddMinIrregularGraph n` has degree `n - 1`. -/
theorem degree_oddMinIrregularGraph_last {n : ℕ} (hn : 1 ≤ n) :
    (oddMinIrregularGraph n).degree ⟨n - 1, by omega⟩ = n - 1 := by
  let w : Fin n := ⟨n - 1, by omega⟩; change (oddMinIrregularGraph n).degree w = n - 1
  rw [← (oddMinIrregularGraph n).card_neighborFinset_eq_degree,
    show (oddMinIrregularGraph n).neighborFinset w = Finset.univ.erase w by
      ext v; simp only [SimpleGraph.mem_neighborFinset, oddMinIrregularGraph_adj, Finset.mem_erase,
        Finset.mem_univ, and_true]
      exact ⟨fun h ↦ h.1.symm, fun h ↦ ⟨h.symm, fun h2 ↦ by dsimp [w] at h2; omega⟩⟩,
    Finset.card_erase_of_mem (Finset.mem_univ w), Finset.card_univ, Fintype.card_fin]

/-- For odd `n` and `u.1 < n - 1`, `u` has degree `n - 2` in `oddMinIrregularGraph n`. -/
theorem degree_oddMinIrregularGraph_of_lt {n : ℕ} (hodd : Odd n) {u : Fin n} (hu : u.1 < n - 1) :
    (oddMinIrregularGraph n).degree u = n - 2 := by
  obtain ⟨k, hk⟩ := hodd
  let p : Fin n := ⟨if u.1 % 2 = 0 then u.1 + 1 else u.1 - 1, by split_ifs <;> omega⟩
  have hpu : p ≠ u := fun h ↦ by
    have hv := congrArg Fin.val h; dsimp [p] at hv; split_ifs at hv <;> omega
  rw [← (oddMinIrregularGraph n).card_neighborFinset_eq_degree,
    show (oddMinIrregularGraph n).neighborFinset u = (Finset.univ.erase u).erase p by
      ext v; simp only [SimpleGraph.mem_neighborFinset, oddMinIrregularGraph_adj, Finset.mem_erase,
        Finset.mem_univ, and_true, ne_eq, Fin.ext_iff]; have := v.2; dsimp [p]; split_ifs <;> omega,
    Finset.card_erase_of_mem (Finset.mem_erase.mpr ⟨hpu, Finset.mem_univ p⟩),
    Finset.card_erase_of_mem (Finset.mem_univ u), Finset.card_univ, Fintype.card_fin]; omega

/-- For odd `n ≥ 3`, `oddMinIrregularGraph n` is irregular (`¬ IsRegular`). -/
theorem not_isRegular_oddMinIrregularGraph {n : ℕ} (hn : 3 ≤ n) (hodd : Odd n) :
    ¬ (oddMinIrregularGraph n).IsRegular := by
  rw [SimpleGraph.isRegular_iff]; rintro ⟨d, hd⟩
  have := (hd ⟨n - 1, by omega⟩).symm.trans (degree_oddMinIrregularGraph_last (by omega))
  have := (hd ⟨0, by omega⟩).symm.trans
    (degree_oddMinIrregularGraph_of_lt hodd (u := ⟨0, by omega⟩) (by dsimp; omega)); omega

/-- For odd `n ≥ 3`, `(oddMinIrregularGraph n).sigmaTotalIrregularity = n - 1`. -/
theorem sigmaTotalIrregularity_oddMinIrregularGraph {n : ℕ} (hn : 3 ≤ n) (hodd : Odd n) :
    (oddMinIrregularGraph n).sigmaTotalIrregularity = (n : ℝ) - 1 := by
  let w : Fin n := ⟨n - 1, by omega⟩
  rw [(two_degree_edges_and_sigma (G := oddMinIrregularGraph n) ({w} : Finset (Fin n)) (a := n - 2)
    (fun v hv ↦ by rw [Finset.mem_singleton.mp hv, show w = ⟨n - 1, by omega⟩ from rfl,
      degree_oddMinIrregularGraph_last (by omega)]; omega)
    (fun v hv ↦ degree_oddMinIrregularGraph_of_lt hodd (by
      have : v.1 ≠ n - 1 := fun h ↦ (Finset.notMem_singleton.mp hv) (Fin.ext h)
      have := v.2; omega))).2, Finset.card_singleton, Fintype.card_fin, Nat.cast_one, one_mul]

/-- For `3 ≤ n`, `SimpleGraph.pathGraph n` is irregular (`¬ IsRegular`). -/
theorem not_isRegular_pathGraph {n : ℕ} (hn : 3 ≤ n) : ¬ (SimpleGraph.pathGraph n).IsRegular := by
  rw [← (SimpleGraph.pathGraph n).sigmaTotalIrregularity_eq_zero_iff_isRegular,
    sigmaTotalIrregularity_pathGraph_eq_two_mul_sub_four (by omega)]
  linarith [show (3 : ℝ) ≤ (n : ℝ) by exact_mod_cast hn]

/-- Joint tightness of `sigmaTotalIrregularity_ge_of_not_isRegular` for every `n ≥ 3`. -/
theorem exists_connected_not_isRegular_sigmaTotalIrregularity_eq {n : ℕ} (hn : 3 ≤ n) :
    ∃ (G : SimpleGraph (Fin n)) (_ : DecidableRel G.Adj), G.Connected ∧ ¬ G.IsRegular ∧
      G.sigmaTotalIrregularity = if Odd n then (n : ℝ) - 1 else 2 * (n : ℝ) - 4 := by
  by_cases hodd : Odd n
  · refine ⟨oddMinIrregularGraph n, inferInstance, connected_oddMinIrregularGraph (by omega),
      not_isRegular_oddMinIrregularGraph hn hodd, ?_⟩
    split_ifs; exact sigmaTotalIrregularity_oddMinIrregularGraph hn hodd
  · refine ⟨SimpleGraph.pathGraph n, inferInstance,
      (SimpleGraph.isTree_pathGraph.mpr (by omega)).connected, not_isRegular_pathGraph hn, ?_⟩
    split_ifs; exact sigmaTotalIrregularity_pathGraph_eq_two_mul_sub_four (by omega)

end GlobalIrregularLowerBound
end Papers.arxiv_2411_04881
