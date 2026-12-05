module
/- Source paper attribution (adapted work):
Adapted (AI-generated Lean 4 formalization) from: Xinbu Cheng and Zixiang Xu,
"Bollobás-Erdős-Tuza conjecture for graphs with no induced K_{s,t}",
arXiv:2405.18264 (v1), https://arxiv.org/abs/2405.18264v1. Original paper
copyright (c) 2024 the author(s), licensed under CC BY 4.0
(https://creativecommons.org/licenses/by/4.0/), provided without warranties
(see https://creativecommons.org/licenses/by/4.0/legalcode, Section 5).
Modifications: mathematical statements and proofs translated and formalized
in Lean 4; no endorsement by the original authors is implied.
See README.md. -/

public import PaperLib.Combinatorics.ExtremalGraphTheory.Andrasfai.Brandt
public import PaperLib.Combinatorics.SimpleGraph.IndepHitting
public import PaperLib.Combinatorics.SimpleGraph.InducedMatching
public import Mathlib.Analysis.SpecialFunctions.Log.Base

import Mathlib.Tactic.FinCases

/-!
# Subexponential Maximum Independent Sets, Induced-Matching-Free Graphs, and Brandt's Theorem

Formalizes Section 3.2 of Xinbu Cheng and Zixiang Xu,
*Bollobás–Erdős–Tuza conjecture for graphs with no induced $K_{s,t}$* (`arXiv:2405.18264v1`):
1. **Graphs with $2^{o(n)}$ maximum independent sets**
(`hittingNum_lt_of_maxIndepCount_le_two_rpow`,
   `isLittleO_hittingNum_of_isLittleO_logb_maxIndepCount`,
   `isLittleO_hittingNum_of_isLittleO_log_maxIndepCount`, and `_fin` specializations).
2. **Induced-matching-free graphs (Farber–Hujter–Tuza)**
(`misCount_le_card_pow_of_no_isInducedMatching`,
   `maxIndepCount_le_card_pow_of_no_isInducedMatching`, `hittingNum_le_log_of_no_isInducedMatching`,
   `isBigO_hittingNum_log_of_no_isInducedMatching`,
   `hasSublinearHittingProperty_of_no_isInducedMatching`,
   `hasSublinearHittingProperty_isInducedSubgraphFree_twoK2Graph`).
3. **Brandt's theorem**
(`IsMaximalTriangleFree.exists_subset_neighborSet_of_isInducedSubgraphFree_cycleGraph_six`,
   `misCount_le_card_of_isInducedSubgraphFree_cycleGraph_six`,
   `hittingNum_le_log_of_isInducedSubgraphFree_cycleGraph_six`,
   `hasSublinearHittingProperty_isMaximalTriangleFree_cycleGraph_six`).
4. **Open conjecture connections** (`twoK2Graph_isIndContained_cycleGraph`,
   `hasSublinearHittingProperty_cycleGraph_six_of_not_isMaximalTriangleFree`,
   `InducedEvenCycleBETConjecture.isLittleO_hittingNum`,
   `BollobasErdosTuzaConjecture.isLittleO_hittingNum`).
5. **Non-vacuity and sharpness witnesses** (`cycleGraph_five_brandt_sharpness_witness`,
   `completeBipartiteGraph_fin_self_witness`).

## Source correspondence

- `main.tex` (`arXiv:2405.18264v1`): Sec. 1 (Conjecture 1), Sec. 3.2 (Theorem 3.3,
  Farber–Hujter–Tuza $M_t$-free bound, Conjecture 2, and Brandt's theorem).
-/

@[expose] public section

namespace Papers.arxiv_2405_18264

open SimpleGraph

/-! ### 1. Graphs with $2^{o(n)}$ Maximum Independent Sets -/

section SparseMaxIndep

/-- Uniform quantitative hitting bound for graphs with subexponentially many maximum independent
sets: for any `c, δ > 0`, there exist `η > 0` and `N : ℕ` such that every finite graph `G` on
`n ≥ N` vertices with `α(G) ≥ c n` and `M(G) ≤ 2 ^ (η n)` satisfies `h(G) < δ n`. -/
theorem hittingNum_lt_of_maxIndepCount_le_two_rpow {c δ : ℝ} (hc : 0 < c) (hδ : 0 < δ) :
    ∃ η : ℝ, 0 < η ∧ ∃ N : ℕ,
      ∀ {V : Type*} [Fintype V] (G : SimpleGraph V),
        N ≤ Fintype.card V →
        c * (Fintype.card V : ℝ) ≤ (G.indepNum : ℝ) →
        (G.maxIndepCount : ℝ) ≤ (2 : ℝ) ^ (η * (Fintype.card V : ℝ)) →
        (G.hittingNum : ℝ) < δ * (Fintype.card V : ℝ) := by
  have hlog2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  let η : ℝ := c * δ / (2 * Real.log 2)
  obtain ⟨N₀, hN₀⟩ := exists_nat_gt (2 / δ)
  refine ⟨η, by positivity, max N₀ 1, fun {V} _ G hcard hind hM ↦ ?_⟩
  have hN₀_le : N₀ ≤ Fintype.card V := (le_max_left N₀ 1).trans hcard
  have hcard_pos : 0 < Fintype.card V := (le_max_right N₀ 1).trans hcard
  have : Nonempty V := Fintype.card_pos_iff.mp hcard_pos
  have hn_pos : (0 : ℝ) < (Fintype.card V : ℝ) := Nat.cast_pos.mpr hcard_pos
  have hα_pos : (0 : ℝ) < (G.indepNum : ℝ) := lt_of_lt_of_le (mul_pos hc hn_pos) hind
  have hM_pos : (0 : ℝ) < (G.maxIndepCount : ℝ) := by exact_mod_cast G.maxIndepCount_pos
  have hlogM : Real.log (G.maxIndepCount : ℝ) ≤ η * (Fintype.card V : ℝ) * Real.log 2 := by
    calc Real.log (G.maxIndepCount : ℝ)
        ≤ Real.log ((2 : ℝ) ^ (η * (Fintype.card V : ℝ))) := Real.log_le_log hM_pos hM
      _ = η * (Fintype.card V : ℝ) * Real.log 2 := Real.log_rpow (by norm_num) _
  have hfrac : (Fintype.card V : ℝ) * Real.log (G.maxIndepCount : ℝ) / (G.indepNum : ℝ) ≤
      δ / 2 * (Fintype.card V : ℝ) := by
    rw [div_le_iff₀ hα_pos]
    calc (Fintype.card V : ℝ) * Real.log (G.maxIndepCount : ℝ)
        ≤ (Fintype.card V : ℝ) * (η * (Fintype.card V : ℝ) * Real.log 2) :=
          mul_le_mul_of_nonneg_left hlogM hn_pos.le
      _ = δ / 2 * (Fintype.card V : ℝ) * (c * (Fintype.card V : ℝ)) := by dsimp [η]; field_simp
      _ ≤ δ / 2 * (Fintype.card V : ℝ) * (G.indepNum : ℝ) :=
          mul_le_mul_of_nonneg_left hind (by positivity)
  have h1_lt : (1 : ℝ) < δ / 2 * (Fintype.card V : ℝ) := by
    have hmul := mul_lt_mul_of_pos_left (hN₀.trans_le (Nat.cast_le.mpr hN₀_le)) (half_pos hδ)
    rwa [show δ / 2 * (2 / δ) = 1 by field_simp] at hmul
  have hbase := G.hittingNum_le_card_mul_log_maxIndepCount_div_indepNum_add_one
  linarith

/-- Landau asymptotic hitting bound for sequences of graphs with `2 ^ {o(n)}` maximum independent
sets (base-`2` logarithm form): if `|V n| → ∞`, `|V n| = O(α(G n))`, and
`log₂ M(G n) = o(|V n|)`, then `h(G n) = o(|V n|)`. -/
theorem isLittleO_hittingNum_of_isLittleO_logb_maxIndepCount
    {V : ℕ → Type*} [∀ n, Fintype (V n)] (G : ∀ n, SimpleGraph (V n))
    (htend : Filter.Tendsto (fun n ↦ Fintype.card (V n)) Filter.atTop Filter.atTop)
    (hind : (fun n ↦ (Fintype.card (V n) : ℝ)) =O[Filter.atTop]
      (fun n ↦ ((G n).indepNum : ℝ)))
    (hlog : (fun n ↦ Real.logb 2 (((G n).maxIndepCount : ℝ))) =o[Filter.atTop]
      (fun n ↦ (Fintype.card (V n) : ℝ))) :
    (fun n ↦ ((G n).hittingNum : ℝ)) =o[Filter.atTop] (fun n ↦ (Fintype.card (V n) : ℝ)) := by
  obtain ⟨c, hc, hc_ev⟩ := Asymptotics.isBigO_iff''.mp hind
  rw [Asymptotics.isLittleO_iff]; intro δ hδ
  obtain ⟨η, hη, N, hN⟩ := hittingNum_lt_of_maxIndepCount_le_two_rpow hc hδ
  have hcard_ev : ∀ᶠ n in Filter.atTop, N ≤ Fintype.card (V n) := Filter.tendsto_atTop.mp htend N
  have hlog_ev : ∀ᶠ n in Filter.atTop,
      ‖Real.logb 2 (((G n).maxIndepCount : ℝ))‖ ≤ η * ‖(Fintype.card (V n) : ℝ)‖ :=
    Asymptotics.isLittleO_iff.mp hlog hη
  filter_upwards [hc_ev, hcard_ev, hlog_ev] with n hcn hcardn hlogn
  have hnorm : ∀ m : ℕ, ‖(m : ℝ)‖ = (m : ℝ) := fun m ↦ Real.norm_of_nonneg (Nat.cast_nonneg m)
  simp only [hnorm] at hcn hlogn ⊢
  have hM_pos : (0 : ℝ) < ((G n).maxIndepCount : ℝ) := by exact_mod_cast (G n).maxIndepCount_pos
  have hlogb_nn : 0 ≤ Real.logb 2 (((G n).maxIndepCount : ℝ)) :=
    div_nonneg (Real.log_nonneg (by exact_mod_cast (G n).maxIndepCount_pos))
      (Real.log_nonneg (by norm_num))
  rw [Real.norm_of_nonneg hlogb_nn] at hlogn
  exact (hN (G n) hcardn hcn ((Real.logb_le_iff_le_rpow (by norm_num) hM_pos).mp hlogn)).le

/-- Natural-logarithm variant of `SimpleGraph.isLittleO_hittingNum_of_isLittleO_logb_maxIndepCount`:
if `|V n| → ∞`, `|V n| = O(α(G n))`, and `log M(G n) = o(|V n|)`, then `h(G n) = o(|V n|)`. -/
theorem isLittleO_hittingNum_of_isLittleO_log_maxIndepCount
    {V : ℕ → Type*} [∀ n, Fintype (V n)] (G : ∀ n, SimpleGraph (V n))
    (htend : Filter.Tendsto (fun n ↦ Fintype.card (V n)) Filter.atTop Filter.atTop)
    (hind : (fun n ↦ (Fintype.card (V n) : ℝ)) =O[Filter.atTop]
      (fun n ↦ ((G n).indepNum : ℝ)))
    (hlog : (fun n ↦ Real.log (((G n).maxIndepCount : ℝ))) =o[Filter.atTop]
      (fun n ↦ (Fintype.card (V n) : ℝ))) :
    (fun n ↦ ((G n).hittingNum : ℝ)) =o[Filter.atTop] (fun n ↦ (Fintype.card (V n) : ℝ)) := by
  refine isLittleO_hittingNum_of_isLittleO_logb_maxIndepCount G htend hind ?_
  rw [show (fun n ↦ Real.logb 2 (((G n).maxIndepCount : ℝ))) =
      (fun n ↦ (Real.log 2)⁻¹ * Real.log (((G n).maxIndepCount : ℝ))) by
    funext n; rw [Real.logb, div_eq_inv_mul]]
  exact hlog.const_mul_left (Real.log 2)⁻¹

private lemma tendsto_card_fin :
    Filter.Tendsto (fun n : ℕ ↦ Fintype.card (Fin n)) Filter.atTop Filter.atTop := by
  rw [show (fun n : ℕ ↦ Fintype.card (Fin n)) = id from funext fun n ↦ Fintype.card_fin n]
  exact Filter.tendsto_id

/-- Specialization of `SimpleGraph.isLittleO_hittingNum_of_isLittleO_logb_maxIndepCount` to
`n`-vertex graph sequences `G : ∀ n : ℕ, SimpleGraph (Fin n)`. -/
theorem isLittleO_hittingNum_of_isLittleO_logb_maxIndepCount_fin
    (G : ∀ n : ℕ, SimpleGraph (Fin n))
    (hind : (fun n : ℕ ↦ (n : ℝ)) =O[Filter.atTop] (fun n ↦ ((G n).indepNum : ℝ)))
    (hlog : (fun n : ℕ ↦ Real.logb 2 (((G n).maxIndepCount : ℝ))) =o[Filter.atTop]
      (fun n : ℕ ↦ (n : ℝ))) :
    (fun n : ℕ ↦ ((G n).hittingNum : ℝ)) =o[Filter.atTop] (fun n : ℕ ↦ (n : ℝ)) := by
  simpa only [Fintype.card_fin] using
    isLittleO_hittingNum_of_isLittleO_logb_maxIndepCount G tendsto_card_fin
      (by simpa only [Fintype.card_fin] using hind)
      (by simpa only [Fintype.card_fin] using hlog)

/-- Natural-logarithm `Fin n` specialization of
`SimpleGraph.isLittleO_hittingNum_of_isLittleO_log_maxIndepCount`. -/
theorem isLittleO_hittingNum_of_isLittleO_log_maxIndepCount_fin
    (G : ∀ n : ℕ, SimpleGraph (Fin n))
    (hind : (fun n : ℕ ↦ (n : ℝ)) =O[Filter.atTop] (fun n ↦ ((G n).indepNum : ℝ)))
    (hlog : (fun n : ℕ ↦ Real.log (((G n).maxIndepCount : ℝ))) =o[Filter.atTop]
      (fun n : ℕ ↦ (n : ℝ))) :
    (fun n : ℕ ↦ ((G n).hittingNum : ℝ)) =o[Filter.atTop] (fun n : ℕ ↦ (n : ℝ)) := by
  simpa only [Fintype.card_fin] using
    isLittleO_hittingNum_of_isLittleO_log_maxIndepCount G tendsto_card_fin
      (by simpa only [Fintype.card_fin] using hind)
      (by simpa only [Fintype.card_fin] using hlog)

end SparseMaxIndep

/-! ### 2. Induced-Matching-Free Graphs (Farber–Hujter–Tuza) -/

section InducedMatchingFree

private lemma maximal_isIndepSet_coe_iff {V : Type*} {G : SimpleGraph V} {S : Finset V} :
    Maximal G.IsIndepSet (S : Set V) ↔
      G.IsIndepSet (S : Set V) ∧ ∀ w : V, w ∉ S → ∃ u ∈ S, G.Adj u w := by
  rw [isMaximalIndepSet_iff]
  refine ⟨fun ⟨hS, hmax⟩ ↦ ⟨hS, fun w hw ↦ ?_⟩, fun ⟨hS, hdom⟩ ↦ ⟨hS, fun T hT hST w hwT ↦ ?_⟩⟩
  · by_contra hno; push Not at hno
    have hins : G.IsIndepSet (insert w (S : Set V)) := by
      rintro a (rfl | ha) b (rfl | hb) hab
      · exact (hab rfl).elim
      · exact fun hwb ↦ hno b hb hwb.symm
      · exact hno a ha
      · exact hS ha hb hab
    exact hw (hmax (insert w (S : Set V)) hins (Set.subset_insert w _) (Set.mem_insert w _))
  · by_contra hwS; obtain ⟨u, huS, huw⟩ := hdom w hwS
    exact hT (hST huS) hwT huw.ne huw

private lemma mem_of_heq_preimage {V : Type*} {p₁ p₂ : V → Prop} (hp : p₁ = p₂)
    {T₁ : Finset {x : V // p₁ x}} {T₂ : Finset {x : V // p₂ x}} (hT : HEq T₁ T₂)
    (x : V) (hx₁ : p₁ x) (hx₂ : p₂ x) :
    (⟨x, hx₁⟩ : {x : V // p₁ x}) ∈ T₁ ↔ (⟨x, hx₂⟩ : {x : V // p₂ x}) ∈ T₂ := by
  subst hp; cases eq_of_heq hT; rfl

/-- **Vertex-edge recurrence for maximal independent sets**: for any finite graph `G` and vertex
`v`, partitioning `G.maximalIndepFinsets` according to whether `v ∉ I`, `v ∈ I` with `I \ {v}`
maximal independent in `G - v`, or `v ∈ I` with `I \ {v}` extensible by some neighbor `u ∈ N(v)`
yields
$\mathrm{mis}(G) \le \mathrm{mis}(G - v) + \sum_{u \in N(v)} \mathrm{mis}(G - (N[u] \cup N[v]))$. -/
theorem misCount_le_induce_compl_singleton_add_sum_neighborFinset
    {V : Type*} [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (v : V) :
    G.misCount ≤
      (G.induce ({v}ᶜ : Set V)).misCount +
        ∑ u ∈ G.neighborFinset v,
          (G.induce
            ((G.closedNeighborFinset u ∪ G.closedNeighborFinset v : Finset V)ᶜ :
              Set V)).misCount := by
  classical
  let S₀ : Set V := ({v}ᶜ : Set V)
  let W : V → Set V := fun u ↦
    ((G.closedNeighborFinset u ∪ G.closedNeighborFinset v : Finset V)ᶜ : Set V)
  let keepV : Finset V → Prop := fun I ↦
    v ∉ I ∨ Maximal (G.induce S₀).IsIndepSet
      ((I.preimage (Subtype.val : S₀ → V) Subtype.val_injective.injOn : Finset S₀) : Set S₀)
  let ℱ₀ := G.maximalIndepFinsets.filter keepV
  let ℱ₁ := G.maximalIndepFinsets.filter (fun I ↦ ¬ keepV I)
  have hpart : G.maximalIndepFinsets.card = ℱ₀.card + ℱ₁.card :=
    (Finset.card_filter_add_card_filter_not (s := G.maximalIndepFinsets) (p := keepV)).symm
  have hℱ₀_le : ℱ₀.card ≤ (G.induce S₀).misCount := by
    rw [misCount_def]
    refine Finset.card_le_card_of_injOn
      (fun I ↦ I.preimage (Subtype.val : S₀ → V) Subtype.val_injective.injOn) ?_ ?_
    · intro I hI
      rcases Finset.mem_filter.mp hI with ⟨hImax, hvI | hI'max⟩
      · rcases maximal_isIndepSet_coe_iff.mp ((G.mem_maximalIndepFinsets_iff I).mp hImax) with
          ⟨hIind, hIdom⟩
        rw [Finset.mem_coe, mem_maximalIndepFinsets_iff, maximal_isIndepSet_coe_iff]
        refine ⟨fun a ha b hb hab hadj ↦ hIind (by simpa using ha) (by simpa using hb)
          (Subtype.coe_ne_coe.mpr hab) hadj, fun w hw ↦ ?_⟩
        obtain ⟨x, hxI, hxw⟩ := hIdom w.1 (by simpa using hw)
        have hxv : x ∈ S₀ := fun h ↦ hvI (h ▸ hxI)
        exact ⟨⟨x, hxv⟩, by simpa using hxI, hxw⟩
      · exact Finset.mem_coe.mpr (((G.induce S₀).mem_maximalIndepFinsets_iff _).mpr hI'max)
    · intro I₁ hI₁ I₂ hI₂ hpre
      dsimp only at hpre
      rcases Finset.mem_filter.mp hI₁ with ⟨hI₁max, -⟩
      rcases Finset.mem_filter.mp hI₂ with ⟨hI₂max, -⟩
      have hI₁_coe := maximal_isIndepSet_coe_iff.mp ((G.mem_maximalIndepFinsets_iff I₁).mp hI₁max)
      have hI₂_coe := maximal_isIndepSet_coe_iff.mp ((G.mem_maximalIndepFinsets_iff I₂).mp hI₂max)
      have hv_iff : v ∈ I₁ ↔ v ∈ I₂ := by
        by_contra hneq
        have hcase : (v ∉ I₁ ∧ v ∈ I₂) ∨ (v ∉ I₂ ∧ v ∈ I₁) := by tauto
        rcases hcase with ⟨hv1, hv2⟩ | ⟨hv2, hv1⟩
        · obtain ⟨u, huI₁, huv⟩ := hI₁_coe.2 v hv1
          have huS₀ : u ∈ S₀ := huv.ne
          have hu_pre : (⟨u, huS₀⟩ : S₀) ∈
              I₁.preimage (Subtype.val : S₀ → V) Subtype.val_injective.injOn :=
            Finset.mem_preimage.mpr huI₁
          rw [hpre, Finset.mem_preimage] at hu_pre
          exact hI₂_coe.1 hu_pre hv2 huv.ne huv
        · obtain ⟨u, huI₂, huv⟩ := hI₂_coe.2 v hv2
          have huS₀ : u ∈ S₀ := huv.ne
          have hu_pre : (⟨u, huS₀⟩ : S₀) ∈
              I₂.preimage (Subtype.val : S₀ → V) Subtype.val_injective.injOn :=
            Finset.mem_preimage.mpr huI₂
          rw [← hpre, Finset.mem_preimage] at hu_pre
          exact hI₁_coe.1 hu_pre hv1 huv.ne huv
      ext x
      by_cases hxv : x = v
      · exact hxv ▸ hv_iff
      · have hxS₀ : x ∈ S₀ := hxv
        have hmem := Finset.ext_iff.mp hpre ⟨x, hxS₀⟩
        simpa [Finset.mem_preimage] using hmem
  have hℱ₁_le : ℱ₁.card ≤ ∑ u ∈ G.neighborFinset v, (G.induce (W u)).misCount := by
    let pre : ∀ u : V, Finset V → Finset ↑(W u) := fun u T ↦
      T.preimage Subtype.val Subtype.val_injective.injOn
    have hex : ∀ I ∈ ℱ₁, ∃ u ∈ G.neighborFinset v,
        pre u I ∈ (G.induce (W u)).maximalIndepFinsets ∧ ∀ x ∈ I, x ≠ v → x ∈ W u := by
      intro I hI
      rcases Finset.mem_filter.mp hI with ⟨hImax, hnotkeep⟩
      simp only [keepV, not_or, not_not] at hnotkeep
      rcases hnotkeep with ⟨hvI, hnmax⟩
      rcases maximal_isIndepSet_coe_iff.mp ((G.mem_maximalIndepFinsets_iff I).mp hImax) with
        ⟨hIind, hIdom⟩
      let I' := I.preimage (Subtype.val : S₀ → V) Subtype.val_injective.injOn
      have hI'ind : (G.induce S₀).IsIndepSet (I' : Set S₀) :=
        fun a ha b hb hab hadj ↦ hIind (by simpa [I'] using ha) (by simpa [I'] using hb)
          (Subtype.coe_ne_coe.mpr hab) hadj
      rw [maximal_isIndepSet_coe_iff] at hnmax
      push Not at hnmax
      obtain ⟨u₀, hu₀, hno_adj⟩ := hnmax hI'ind
      let u : V := u₀.1
      have huI : u ∉ I := fun hu ↦ hu₀ (by simpa [I'] using hu)
      have hno_I : ∀ x ∈ I, x ≠ v → ¬ G.Adj x u := fun x hx hxv hadj ↦
        hno_adj ⟨x, hxv⟩ (by simpa [I'] using hx) hadj
      have hadj_uv : G.Adj v u := by
        by_contra hnv
        have hins : G.IsIndepSet ((insert u I : Finset V) : Set V) := by
          intro a ha b hb hab hadj
          simp only [Finset.coe_insert, Set.mem_insert_iff, Finset.mem_coe] at ha hb
          rcases ha with rfl | ha <;> rcases hb with rfl | hb
          · exact hab rfl
          · by_cases hbv : b = v
            · exact hnv (hbv ▸ hadj.symm)
            · exact hno_I b hb hbv hadj.symm
          · by_cases hav : a = v
            · exact hnv (hav ▸ hadj)
            · exact hno_I a ha hav hadj
          · exact hIind ha hb hab hadj
        have hsub_ins := (isMaximalIndepSet_iff.mp
          ((G.mem_maximalIndepFinsets_iff I).mp hImax)).2 _ hins
            (Finset.coe_subset.mpr (Finset.subset_insert u I))
        exact huI (hsub_ins (Finset.mem_coe.mpr (Finset.mem_insert_self u I)))
      have hmem_W : ∀ x ∈ I, x ≠ v → x ∈ W u := fun x hx hxv ↦ by
        simp only [W, Set.mem_compl_iff, Finset.mem_coe, Finset.mem_union,
          mem_closedNeighborFinset, not_or]
        refine ⟨⟨fun h ↦ huI (h ▸ hx), fun h ↦ hno_I x hx hxv h.symm⟩,
          ⟨hxv, fun h ↦ hIind hvI hx (Ne.symm hxv) h⟩⟩
      refine ⟨u, (G.mem_neighborFinset v u).mpr hadj_uv, ?_, hmem_W⟩
      rw [mem_maximalIndepFinsets_iff, maximal_isIndepSet_coe_iff]
      refine ⟨fun a ha b hb hab hadj ↦ hIind (by simpa [pre] using ha) (by simpa [pre] using hb)
        (Subtype.coe_ne_coe.mpr hab) hadj, fun w hw ↦ ?_⟩
      obtain ⟨x, hxI, hxw⟩ := hIdom w.1 (by simpa [pre] using hw)
      have hxv : x ≠ v := fun h ↦ by
        have hwv : w.1 ∈ G.closedNeighborFinset v :=
          (G.mem_closedNeighborFinset v w.1).mpr (Or.inr (h ▸ hxw))
        have hw_not : w.1 ∉ W u := fun hw' ↦ by
          simp only [W, Set.mem_compl_iff, Finset.mem_coe, Finset.mem_union, not_or] at hw'
          exact hw'.2 hwv
        exact hw_not w.2
      exact ⟨⟨x, hmem_W x hxI hxv⟩, by simpa [pre] using hxI, hxw⟩
    have hcard_sigma :
        ∑ u ∈ G.neighborFinset v, (G.induce (W u)).misCount =
          ((G.neighborFinset v).sigma fun u ↦ (G.induce (W u)).maximalIndepFinsets).card := by
      rw [Finset.card_sigma]; rfl
    rw [hcard_sigma]
    let f : Finset V → Σ u : V, Finset ↑(W u) := fun I ↦
      if h : I ∈ ℱ₁ then ⟨(hex I h).choose, pre (hex I h).choose I⟩ else ⟨v, ∅⟩
    refine Finset.card_le_card_of_injOn f (fun I hI ↦ ?_) (fun I₁ hI₁ I₂ hI₂ heq ↦ ?_)
    · rw [Finset.mem_coe] at hI ⊢
      have hf : f I = ⟨(hex I hI).choose, pre (hex I hI).choose I⟩ := by
        dsimp only [f]; rw [dite_eq_left_of_eq_true (eq_true hI)]
      rw [hf, Finset.mem_sigma]
      exact ⟨(hex I hI).choose_spec.1, (hex I hI).choose_spec.2.1⟩
    · rw [Finset.mem_coe] at hI₁ hI₂
      have hv_mem : ∀ I ∈ ℱ₁, v ∈ I := fun I hI ↦ by
        have hk := (Finset.mem_filter.mp hI).2
        simp only [keepV, not_or, not_not] at hk; exact hk.1
      dsimp only [f] at heq
      rw [dite_eq_left_of_eq_true (eq_true hI₁), dite_eq_left_of_eq_true (eq_true hI₂)] at heq
      set u₁ := (hex I₁ hI₁).choose; set u₂ := (hex I₂ hI₂).choose
      have hu_eq : u₁ = u₂ := congrArg Sigma.fst heq
      have hW_eq : (fun x ↦ x ∈ W u₁) = (fun x ↦ x ∈ W u₂) := by rw [hu_eq]
      have hT_heq := (Sigma.ext_iff.mp heq).2
      have hmem1 := (hex I₁ hI₁).choose_spec.2.2
      have hmem2 := (hex I₂ hI₂).choose_spec.2.2
      ext x
      by_cases hxv : x = v
      · simp [hxv, hv_mem I₁ hI₁, hv_mem I₂ hI₂]
      · refine ⟨fun hx₁ ↦ ?_, fun hx₂ ↦ ?_⟩
        · have hxW₁ : x ∈ W u₁ := hmem1 x hx₁ hxv
          simpa [pre] using (mem_of_heq_preimage hW_eq hT_heq x hxW₁ (hu_eq ▸ hxW₁)).mp
            (by simpa [pre] using hx₁)
        · have hxW₂ : x ∈ W u₂ := hmem2 x hx₂ hxv
          simpa [pre] using (mem_of_heq_preimage hW_eq hT_heq x (hu_eq.symm ▸ hxW₂) hxW₂).mpr
            (by simpa [pre] using hx₂)
  dsimp only [S₀, W] at hℱ₀_le hℱ₁_le
  rw [misCount_def, hpart]
  exact Nat.add_le_add hℱ₀_le hℱ₁_le

private lemma no_isInducedMatching_induce {V : Type*} {G : SimpleGraph V} {t : ℕ}
    (hfree : ∀ M : Finset (Sym2 V), M.card = t → ¬ G.IsInducedMatching (M : Set (Sym2 V)))
    (S : Set V) :
    ∀ M : Finset (Sym2 S), M.card = t →
      ¬ (G.induce S).IsInducedMatching (M : Set (Sym2 S)) := by
  intro M hcard hM
  classical
  let emb : Sym2 S ↪ Sym2 V := ⟨Sym2.map Subtype.val, Sym2.map.injective Subtype.val_injective⟩
  have hval : (⇑(Embedding.induce (G := G) S) : S → V) = Subtype.val := rfl
  have hM' : G.IsInducedMatching ((M.map emb : Finset (Sym2 V)) : Set (Sym2 V)) := by
    have h1 := hM.of_embedding (Embedding.induce S)
    rw [hval] at h1
    simpa [emb, Finset.coe_map] using h1
  exact hfree (M.map emb) (by simpa using hcard) hM'

private lemma no_isInducedMatching_succ_induce_compl_union {V : Type*} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} {u v : V} (huv : G.Adj u v) {t : ℕ}
    (hfree : ∀ M : Finset (Sym2 V), M.card = t + 1 →
      ¬ G.IsInducedMatching (M : Set (Sym2 V))) :
    let W : Set V := ((G.closedNeighborFinset u ∪ G.closedNeighborFinset v : Finset V)ᶜ : Set V)
    ∀ M : Finset (Sym2 W), M.card = t → ¬ (G.induce W).IsInducedMatching (M : Set (Sym2 W)) := by
  classical
  intro W M hcard hM
  let emb : Sym2 W ↪ Sym2 V := ⟨Sym2.map Subtype.val, Sym2.map.injective Subtype.val_injective⟩
  let M' : Finset (Sym2 V) := M.map emb
  have hval : (⇑(Embedding.induce (G := G) W) : W → V) = Subtype.val := rfl
  have hM' : G.IsInducedMatching (M' : Set (Sym2 V)) := by
    have h1 := hM.of_embedding (Embedding.induce W)
    rw [hval] at h1
    simpa [M', emb, Finset.coe_map] using h1
  have hnot : s(u, v) ∉ M' := by
    intro hmem
    simp only [M', Finset.mem_map, emb, Function.Embedding.coeFn_mk] at hmem
    obtain ⟨e, -, he⟩ := hmem
    have hvin : v ∈ s(u, v) := Sym2.mem_mk_right u v
    rw [← he, Sym2.mem_map] at hvin
    obtain ⟨w, -, hw⟩ := hvin
    have hw_not : v ∉ W := by simp [W]
    exact hw_not (hw ▸ w.2)
  have hcard_ins : (insert s(u, v) M').card = t + 1 := by
    rw [Finset.card_insert_of_notMem hnot, Finset.card_map, hcard]
  have hM_ins : G.IsInducedMatching ((insert s(u, v) M' : Finset (Sym2 V)) : Set (Sym2 V)) := by
    rw [isInducedMatching_iff]
    refine ⟨fun e he ↦ ?_, fun e₁ he₁ e₂ he₂ hne x hx y hy ↦ ?_⟩
    · simp only [Finset.coe_insert, Set.mem_insert_iff, Finset.mem_coe] at he
      rcases he with rfl | he
      · exact huv
      · exact hM'.subset_edgeSet he
    · have hnotin : ∀ {e' : Sym2 V}, e' ∈ M' → ∀ {z : V}, z ∈ e' →
          (z ≠ u ∧ ¬ G.Adj u z) ∧ (z ≠ v ∧ ¬ G.Adj v z) := by
        intro e' he' z hz
        simp only [M', Finset.mem_map, emb, Function.Embedding.coeFn_mk] at he'
        obtain ⟨e₀, -, rfl⟩ := he'
        rw [Sym2.mem_map] at hz
        obtain ⟨w, -, rfl⟩ := hz
        have hwW : w.1 ∉ G.closedNeighborFinset u ∧ w.1 ∉ G.closedNeighborFinset v := by
          simpa [W] using w.2
        simpa [G.mem_closedNeighborFinset] using hwW
      simp only [Finset.coe_insert, Set.mem_insert_iff, Finset.mem_coe] at he₁ he₂
      rcases he₁ with rfl | he₁ <;> rcases he₂ with rfl | he₂
      · exact (hne rfl).elim
      · obtain ⟨⟨hzu, hazu⟩, ⟨hzv, hazv⟩⟩ := hnotin he₂ hy
        rcases Sym2.mem_iff.mp hx with rfl | rfl
        · exact ⟨hzu.symm, hazu⟩
        · exact ⟨hzv.symm, hazv⟩
      · obtain ⟨⟨hzu, hazu⟩, ⟨hzv, hazv⟩⟩ := hnotin he₁ hx
        rcases Sym2.mem_iff.mp hy with rfl | rfl
        · exact ⟨hzu, fun h ↦ hazu h.symm⟩
        · exact ⟨hzv, fun h ↦ hazv h.symm⟩
      · exact (isInducedMatching_iff.mp hM').2 he₁ he₂ hne hx hy
  exact hfree (insert s(u, v) M') hcard_ins hM_ins

/-- **Farber–Hujter–Tuza bound on maximal independent sets**: if a nonempty finite graph `G`
contains no induced matching of size `t` (`1 ≤ t`), then `G.misCount ≤ |V| ^ (2 * t - 2)`. -/
theorem misCount_le_card_pow_of_no_isInducedMatching
    {V : Type*} [Fintype V] [Nonempty V] (G : SimpleGraph V) {t : ℕ} (ht : 1 ≤ t)
    (hfree : ∀ M : Finset (Sym2 V), M.card = t → ¬ G.IsInducedMatching (M : Set (Sym2 V))) :
    G.misCount ≤ (Fintype.card V) ^ (2 * t - 2) := by
  suffices h : ∀ (t : ℕ), 1 ≤ t → ∀ (n : ℕ) {V' : Type _} [Fintype V'] [Nonempty V']
      (G' : SimpleGraph V'), Fintype.card V' = n →
      (∀ M : Finset (Sym2 V'), M.card = t → ¬ G'.IsInducedMatching (M : Set (Sym2 V'))) →
      G'.misCount ≤ n ^ (2 * t - 2) from
    h t ht (Fintype.card V) G rfl hfree
  intro t ht
  induction t, ht using Nat.le_induction with
  | base =>
    intro n V' _ _ G' _ hfree'
    have hbot : G' = ⊥ := by
      ext u v
      simp only [bot_adj, iff_false]
      intro huv
      exact hfree' {s(u, v)} (Finset.card_singleton _)
        (by simpa [Finset.coe_singleton, isInducedMatching_singleton_iff] using huv)
    rw [hbot, misCount_bot]
    simp
  | @succ t ht ih =>
    intro n
    induction n using Nat.strong_induction_on with
    | ind n ihn =>
      intro V' _ hne G' hcard hfree'
      classical
      have hn_pos : 1 ≤ n := hcard ▸ Fintype.card_pos
      rcases Nat.eq_or_lt_of_le hn_pos with rfl | hn2
      · have : Subsingleton V' := Fintype.card_le_one_iff_subsingleton.mp hcard.le
        rw [G'.misCount_eq_one_of_subsingleton, one_pow]
      · obtain ⟨v⟩ := hne
        have hrec := misCount_le_induce_compl_singleton_add_sum_neighborFinset G' v
        let S₀ : Set V' := ({v}ᶜ : Set V')
        have hcard_S₀ : Fintype.card S₀ = n - 1 := by
          have hcongr : Fintype.card S₀ = (Finset.univ.erase v).card := by
            rw [← Fintype.card_coe]
            exact Fintype.card_congr
              ⟨fun x ↦ ⟨x.1, Finset.mem_erase.mpr ⟨x.2, Finset.mem_univ _⟩⟩,
               fun x ↦ ⟨x.1, (Finset.mem_erase.mp x.2).1⟩, fun _ ↦ rfl, fun _ ↦ rfl⟩
          rw [hcongr, Finset.card_erase_of_mem (Finset.mem_univ v), Finset.card_univ, hcard]
        have hne_S₀ : Nonempty S₀ := Fintype.card_pos_iff.mp (by omega)
        have h1 : (G'.induce S₀).misCount ≤ (n - 1) ^ (2 * (t + 1) - 2) :=
          ihn (n - 1) (by omega) (G'.induce S₀) hcard_S₀ (no_isInducedMatching_induce hfree' S₀)
        have h2_term : ∀ u ∈ G'.neighborFinset v,
            (G'.induce ((G'.closedNeighborFinset u ∪ G'.closedNeighborFinset v : Finset V')ᶜ :
              Set V')).misCount ≤ (n - 1) ^ (2 * t - 2) := by
          intro u hu
          let W : Set V' :=
            ((G'.closedNeighborFinset u ∪ G'.closedNeighborFinset v : Finset V')ᶜ : Set V')
          have hcard_W : Fintype.card W ≤ n - 1 := by
            let g : W → S₀ := fun x ↦ ⟨x.1, fun h ↦ (by simp [W] : v ∉ W) (h ▸ x.2)⟩
            have hinj : Function.Injective g := fun _ _ h ↦
              Subtype.ext (congrArg (fun y : S₀ ↦ y.1) h)
            exact (Fintype.card_le_of_injective g hinj).trans_eq hcard_S₀
          by_cases hWne : Nonempty W
          · have huv : G'.Adj u v := ((G'.mem_neighborFinset v u).mp hu).symm
            exact (ih (Fintype.card W) (G'.induce W) rfl
              (no_isInducedMatching_succ_induce_compl_union huv hfree')).trans
              (Nat.pow_le_pow_left hcard_W _)
          · rw [not_nonempty_iff] at hWne
            rw [(G'.induce W).misCount_of_isEmpty]
            exact Nat.one_le_pow _ _ (by omega)
        have hdeg_le : (G'.neighborFinset v).card ≤ n - 1 := by
          have hsub : G'.neighborFinset v ⊆ Finset.univ.erase v := fun u hu ↦
            Finset.mem_erase.mpr ⟨((G'.mem_neighborFinset v u).mp hu).ne', Finset.mem_univ u⟩
          calc (G'.neighborFinset v).card ≤ (Finset.univ.erase v).card := Finset.card_le_card hsub
            _ = n - 1 := by
                rw [Finset.card_erase_of_mem (Finset.mem_univ v), Finset.card_univ, hcard]
        have hsum_le :
            ∑ u ∈ G'.neighborFinset v,
              (G'.induce ((G'.closedNeighborFinset u ∪ G'.closedNeighborFinset v : Finset V')ᶜ :
                Set V')).misCount ≤ (n - 1) * (n - 1) ^ (2 * t - 2) :=
          (Finset.sum_le_sum h2_term).trans
            (by simpa using Nat.mul_le_mul_right ((n - 1) ^ (2 * t - 2)) hdeg_le)
        let k := 2 * t - 2
        have hk2 : 2 * (t + 1) - 2 = k + 2 := by omega
        have hpow_alg : (n - 1) ^ (k + 2) + (n - 1) * (n - 1) ^ k ≤ n ^ (k + 2) := by
          calc (n - 1) ^ (k + 2) + (n - 1) * (n - 1) ^ k
              = (n - 1 + 1) * (n - 1) ^ (k + 1) := by ring
            _ = n * (n - 1) ^ (k + 1) := by rw [Nat.sub_add_cancel hn_pos]
            _ ≤ n * n ^ (k + 1) := Nat.mul_le_mul_left n (Nat.pow_le_pow_left (by omega) _)
            _ = n ^ (k + 2) := by ring
        calc G'.misCount
            ≤ (G'.induce S₀).misCount +
                ∑ u ∈ G'.neighborFinset v,
                  (G'.induce ((G'.closedNeighborFinset u ∪ G'.closedNeighborFinset v : Finset V')ᶜ :
                    Set V')).misCount := hrec
          _ ≤ (n - 1) ^ (k + 2) + (n - 1) * (n - 1) ^ k :=
              Nat.add_le_add (by rwa [← hk2]) hsum_le
          _ ≤ n ^ (k + 2) := hpow_alg
          _ = n ^ (2 * (t + 1) - 2) := by rw [hk2]

/-- **Farber–Hujter–Tuza bound on maximum independent sets**: if a nonempty finite graph `G`
contains no induced matching of size `t` (`1 ≤ t`), then `G.maxIndepCount ≤ |V| ^ (2 * t - 2)`. -/
theorem maxIndepCount_le_card_pow_of_no_isInducedMatching
    {V : Type*} [Fintype V] [Nonempty V] (G : SimpleGraph V) {t : ℕ} (ht : 1 ≤ t)
    (hfree : ∀ M : Finset (Sym2 V), M.card = t → ¬ G.IsInducedMatching (M : Set (Sym2 V))) :
    G.maxIndepCount ≤ (Fintype.card V) ^ (2 * t - 2) :=
  G.maxIndepCount_le_misCount.trans (misCount_le_card_pow_of_no_isInducedMatching G ht hfree)

private lemma log_maxIndepCount_le_mul_log {V : Type*} [Fintype V] (G : SimpleGraph V) (k : ℕ)
    (hM : G.maxIndepCount ≤ (Fintype.card V) ^ k) :
    Real.log (G.maxIndepCount : ℝ) ≤ (k : ℝ) * Real.log (Fintype.card V : ℝ) := by
  have hM_pos : (0 : ℝ) < (G.maxIndepCount : ℝ) := by exact_mod_cast G.maxIndepCount_pos
  calc Real.log (G.maxIndepCount : ℝ)
      ≤ Real.log ((Fintype.card V : ℝ) ^ k) := Real.log_le_log hM_pos (by exact_mod_cast hM)
    _ = (k : ℝ) * Real.log (Fintype.card V : ℝ) := Real.log_pow (Fintype.card V : ℝ) k

private lemma hittingNum_le_log_of_maxIndepCount_le_card_pow
    {V : Type*} [Fintype V] (G : SimpleGraph V) (hcard : 2 ≤ Fintype.card V)
    (k : ℕ) {c : ℝ} (hc : 0 < c) (hind : c * (Fintype.card V : ℝ) ≤ (G.indepNum : ℝ))
    (hM : G.maxIndepCount ≤ (Fintype.card V) ^ k) :
    (G.hittingNum : ℝ) ≤ ((k : ℝ) / c + 1 / Real.log 2) * Real.log (Fintype.card V : ℝ) := by
  have : Nonempty V := Fintype.card_pos_iff.mp (by omega)
  have hn_pos : (0 : ℝ) < (Fintype.card V : ℝ) := by exact_mod_cast (by omega : 0 < Fintype.card V)
  have hlog2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hlogn : Real.log 2 ≤ Real.log (Fintype.card V : ℝ) :=
    Real.log_le_log (by norm_num) (by exact_mod_cast hcard)
  have hα_pos : (0 : ℝ) < (G.indepNum : ℝ) := lt_of_lt_of_le (mul_pos hc hn_pos) hind
  have hlogM := log_maxIndepCount_le_mul_log G k hM
  have hfrac : (Fintype.card V : ℝ) * Real.log (G.maxIndepCount : ℝ) / (G.indepNum : ℝ) ≤
      ((k : ℝ) / c) * Real.log (Fintype.card V : ℝ) := by
    rw [div_le_iff₀ hα_pos]
    calc (Fintype.card V : ℝ) * Real.log (G.maxIndepCount : ℝ)
        ≤ (Fintype.card V : ℝ) * ((k : ℝ) * Real.log (Fintype.card V : ℝ)) :=
          mul_le_mul_of_nonneg_left hlogM hn_pos.le
      _ = ((k : ℝ) / c) * Real.log (Fintype.card V : ℝ) * (c * (Fintype.card V : ℝ)) := by
          field_simp
      _ ≤ ((k : ℝ) / c) * Real.log (Fintype.card V : ℝ) * (G.indepNum : ℝ) :=
          mul_le_mul_of_nonneg_left hind
            (mul_nonneg (div_nonneg (Nat.cast_nonneg k) hc.le) (hlog2.le.trans hlogn))
  have h1_le : (1 : ℝ) ≤ (1 / Real.log 2) * Real.log (Fintype.card V : ℝ) := by
    rw [one_div_mul_eq_div, one_le_div hlog2]; exact hlogn
  have hbase := G.hittingNum_le_card_mul_log_maxIndepCount_div_indepNum_add_one
  linarith

private lemma hasSublinearHittingProperty_of_maxIndepCount_le_card_pow (k : ℕ)
    (P : ∀ {V : Type}, [Fintype V] → SimpleGraph V → Prop)
    (hbound : ∀ {V : Type} [Fintype V] [Nonempty V] (G : SimpleGraph V),
      P G → G.maxIndepCount ≤ (Fintype.card V) ^ k) :
    HasSublinearHittingProperty P := by
  refine hasSublinearHittingProperty_of_log_maxIndepCount_le fun {c η} _ hη ↦ ?_
  obtain ⟨N₀, hN₀⟩ := exists_nat_ge ((2 * (k : ℝ) / η) ^ 2)
  refine ⟨max N₀ 1, fun {V} _ G hcard hPG _ ↦ ?_⟩
  have hcard1 : 1 ≤ Fintype.card V := (le_max_right N₀ 1).trans hcard
  have : Nonempty V := Fintype.card_pos_iff.mp hcard1
  have hn_pos : (0 : ℝ) < (Fintype.card V : ℝ) := Nat.cast_pos.mpr hcard1
  have hlogM := log_maxIndepCount_le_mul_log G k (hbound G hPG)
  have hlog_sqrt : Real.log (Fintype.card V : ℝ) ≤ 2 * (Fintype.card V : ℝ) ^ (1 / 2 : ℝ) := by
    have h := Real.log_le_rpow_div (Nat.cast_nonneg (Fintype.card V))
      (by norm_num : (0 : ℝ) < 1 / 2)
    linarith
  have hsqrt_sq : (Fintype.card V : ℝ) ^ (1 / 2 : ℝ) * (Fintype.card V : ℝ) ^ (1 / 2 : ℝ) =
      (Fintype.card V : ℝ) := by rw [← Real.rpow_add hn_pos]; norm_num
  have hlin : 2 * (k : ℝ) ≤ η * (Fintype.card V : ℝ) ^ (1 / 2 : ℝ) := by
    have hsq_le : (2 * (k : ℝ) / η) ^ 2 ≤ (Fintype.card V : ℝ) :=
      hN₀.trans (Nat.cast_le.mpr ((le_max_left N₀ 1).trans hcard))
    have hmul : (2 * (k : ℝ)) ^ 2 ≤ (η * (Fintype.card V : ℝ) ^ (1 / 2 : ℝ)) ^ 2 := by
      calc (2 * (k : ℝ)) ^ 2 = η ^ 2 * (2 * (k : ℝ) / η) ^ 2 := by field_simp
        _ ≤ η ^ 2 * (Fintype.card V : ℝ) := mul_le_mul_of_nonneg_left hsq_le (sq_nonneg η)
        _ = (η * (Fintype.card V : ℝ) ^ (1 / 2 : ℝ)) ^ 2 := by
            rw [mul_pow, sq ((Fintype.card V : ℝ) ^ (1 / 2 : ℝ)), hsqrt_sq]
    exact (abs_le_of_sq_le_sq' hmul (mul_nonneg hη.le (Real.rpow_nonneg hn_pos.le _))).2
  calc Real.log (G.maxIndepCount : ℝ)
      ≤ (k : ℝ) * (2 * (Fintype.card V : ℝ) ^ (1 / 2 : ℝ)) :=
        hlogM.trans (mul_le_mul_of_nonneg_left hlog_sqrt (Nat.cast_nonneg k))
    _ = 2 * (k : ℝ) * (Fintype.card V : ℝ) ^ (1 / 2 : ℝ) := by ring
    _ ≤ η * (Fintype.card V : ℝ) ^ (1 / 2 : ℝ) * (Fintype.card V : ℝ) ^ (1 / 2 : ℝ) :=
        mul_le_mul_of_nonneg_right hlin (Real.rpow_nonneg hn_pos.le (1 / 2 : ℝ))
    _ = η * (Fintype.card V : ℝ) := by rw [mul_assoc, hsqrt_sq]

/-- **Logarithmic hitting bound for induced-matching-free graphs**: if `G` has `n ≥ 2` vertices,
`α(G) ≥ c n` (`c > 0`), and no `t`-edge induced matching (`t ≥ 1`), then
`h(G) ≤ ((2 * t - 2 : ℕ) / c + 1 / log 2) * log n`. -/
theorem hittingNum_le_log_of_no_isInducedMatching
    {V : Type*} [Fintype V] (G : SimpleGraph V) (hcard : 2 ≤ Fintype.card V)
    {t : ℕ} (ht : 1 ≤ t) {c : ℝ} (hc : 0 < c)
    (hind : c * (Fintype.card V : ℝ) ≤ (G.indepNum : ℝ))
    (hfree : ∀ M : Finset (Sym2 V), M.card = t → ¬ G.IsInducedMatching (M : Set (Sym2 V))) :
    (G.hittingNum : ℝ) ≤
      (((2 * t - 2 : ℕ) : ℝ) / c + 1 / Real.log 2) * Real.log (Fintype.card V : ℝ) := by
  have : Nonempty V := Fintype.card_pos_iff.mp (by omega)
  exact hittingNum_le_log_of_maxIndepCount_le_card_pow G hcard (2 * t - 2) hc hind
    (maxIndepCount_le_card_pow_of_no_isInducedMatching G ht hfree)

private lemma isBigO_hittingNum_log_of_le
    {V : ℕ → Type*} [∀ n, Fintype (V n)] (G : ∀ n, SimpleGraph (V n))
    (htend : Filter.Tendsto (fun n ↦ Fintype.card (V n)) Filter.atTop Filter.atTop)
    (hind : (fun n ↦ (Fintype.card (V n) : ℝ)) =O[Filter.atTop]
      (fun n ↦ ((G n).indepNum : ℝ)))
    (hbound : ∀ {c : ℝ}, 0 < c → ∃ C : ℝ, ∀ n : ℕ, 2 ≤ Fintype.card (V n) →
      c * (Fintype.card (V n) : ℝ) ≤ ((G n).indepNum : ℝ) →
      ((G n).hittingNum : ℝ) ≤ C * Real.log (Fintype.card (V n) : ℝ)) :
    (fun n ↦ ((G n).hittingNum : ℝ)) =O[Filter.atTop]
      (fun n ↦ Real.log (Fintype.card (V n) : ℝ)) := by
  obtain ⟨c, hc, hc_ev⟩ := Asymptotics.isBigO_iff''.mp hind
  obtain ⟨C, hC⟩ := hbound hc
  refine Asymptotics.isBigO_iff.mpr ⟨C, ?_⟩
  have hcard_ev : ∀ᶠ n in Filter.atTop, 2 ≤ Fintype.card (V n) :=
    Filter.tendsto_atTop.mp htend 2
  filter_upwards [hc_ev, hcard_ev] with n hcn hcardn
  have hnorm : ∀ m : ℕ, ‖(m : ℝ)‖ = (m : ℝ) := fun m ↦ Real.norm_of_nonneg (Nat.cast_nonneg m)
  simp only [hnorm] at hcn ⊢
  rw [Real.norm_of_nonneg (Real.log_nonneg (by exact_mod_cast (by omega : 1 ≤ Fintype.card (V n))))]
  exact hC n hcardn hcn

/-- **Landau $O(\log n)$ hitting bound for sequences of induced-matching-free graphs**: if
`|V n| → ∞`, `|V n| = O(α(G n))`, and each `G n` forbids `t`-edge induced matchings (`1 ≤ t`),
then `h(G n) = O(log |V n|)`. -/
theorem isBigO_hittingNum_log_of_no_isInducedMatching
    {V : ℕ → Type*} [∀ n, Fintype (V n)] (G : ∀ n, SimpleGraph (V n))
    (htend : Filter.Tendsto (fun n ↦ Fintype.card (V n)) Filter.atTop Filter.atTop)
    {t : ℕ} (ht : 1 ≤ t)
    (hfree : ∀ n : ℕ, ∀ M : Finset (Sym2 (V n)), M.card = t →
      ¬ (G n).IsInducedMatching (M : Set (Sym2 (V n))))
    (hind : (fun n ↦ (Fintype.card (V n) : ℝ)) =O[Filter.atTop]
      (fun n ↦ ((G n).indepNum : ℝ))) :
    (fun n ↦ ((G n).hittingNum : ℝ)) =O[Filter.atTop]
      (fun n ↦ Real.log (Fintype.card (V n) : ℝ)) :=
  isBigO_hittingNum_log_of_le G htend hind fun {c} hc ↦
    ⟨((2 * t - 2 : ℕ) : ℝ) / c + 1 / Real.log 2, fun n hcardn hcn ↦
      hittingNum_le_log_of_no_isInducedMatching (G n) hcardn ht hc hcn (hfree n)⟩

/-- Specialization of `SimpleGraph.isBigO_hittingNum_log_of_no_isInducedMatching` to `Fin n`. -/
theorem isBigO_hittingNum_log_of_no_isInducedMatching_fin
    (G : ∀ n : ℕ, SimpleGraph (Fin n)) {t : ℕ} (ht : 1 ≤ t)
    (hfree : ∀ n : ℕ, ∀ M : Finset (Sym2 (Fin n)), M.card = t →
      ¬ (G n).IsInducedMatching (M : Set (Sym2 (Fin n))))
    (hind : (fun n : ℕ ↦ (n : ℝ)) =O[Filter.atTop] (fun n ↦ ((G n).indepNum : ℝ))) :
    (fun n : ℕ ↦ ((G n).hittingNum : ℝ)) =O[Filter.atTop] (fun n : ℕ ↦ Real.log (n : ℝ)) := by
  simpa only [Fintype.card_fin] using
    isBigO_hittingNum_log_of_no_isInducedMatching G tendsto_card_fin ht hfree
      (by simpa only [Fintype.card_fin] using hind)

/-- For every `t ≥ 1`, the class of finite graphs containing no `t`-edge induced matching satisfies
`SimpleGraph.HasSublinearHittingProperty`. -/
theorem hasSublinearHittingProperty_of_no_isInducedMatching {t : ℕ} (ht : 1 ≤ t) :
    HasSublinearHittingProperty
      (fun {V : Type} [Fintype V] (G : SimpleGraph V) ↦
        ∀ M : Finset (Sym2 V), M.card = t → ¬ G.IsInducedMatching (M : Set (Sym2 V))) :=
  hasSublinearHittingProperty_of_maxIndepCount_le_card_pow (2 * t - 2) _
    fun G hfree ↦ maxIndepCount_le_card_pow_of_no_isInducedMatching G ht hfree

/-- The class of finite induced-`2K₂`-free graphs satisfies
`SimpleGraph.HasSublinearHittingProperty`. -/
theorem hasSublinearHittingProperty_isInducedSubgraphFree_twoK2Graph :
    HasSublinearHittingProperty (fun G ↦ G.IsInducedSubgraphFree twoK2Graph) := by
  refine (hasSublinearHittingProperty_of_no_isInducedMatching (t := 2) (by omega)).mono ?_
  intro V _ G hfree M hcard hM
  have hex : ∃ e₁ e₂ : Sym2 V, e₁ ≠ e₂ ∧ G.IsInducedMatching {e₁, e₂} :=
    exists_finset_isInducedMatching_card_two_iff.mp ⟨M, hcard, hM⟩
  exact ((isInducedSubgraphFree_iff G twoK2Graph).mp hfree).false
    (exists_isInducedMatching_card_two_iff_nonempty_twoK2Graph_embedding.mp hex).some

end InducedMatchingFree

/-! ### 3. Brandt's Theorem for Maximal Triangle-Free Induced-$C_6$-Free Graphs -/

section BrandtTheorem

/-- A simple graph `G` is maximal triangle-free if it is triangle-free (`G.CliqueFree 3`) and
every pair of distinct non-adjacent vertices has a common neighbor. -/
def IsMaximalTriangleFree {V : Type*} (G : SimpleGraph V) : Prop :=
  G.CliqueFree 3 ∧ ∀ u v : V, u ≠ v → ¬ G.Adj u v → ∃ w : V, G.Adj u w ∧ G.Adj v w

private lemma isMaximalTriangleFree_iff {V : Type*} {G : SimpleGraph V} :
    IsMaximalTriangleFree G ↔
      G.CliqueFree 3 ∧ ∀ u v : V, u ≠ v → ¬ G.Adj u v → ∃ w : V, G.Adj u w ∧ G.Adj v w :=
  Iff.rfl

private lemma not_adj_of_cliqueFree_three {V : Type*} {G : SimpleGraph V}
    (htf : G.CliqueFree 3) {u v w : V} (huv : G.Adj u v) (huw : G.Adj u w) : ¬ G.Adj v w := by
  classical
  intro hvw
  apply htf {u, v, w}
  refine ⟨?_, ?_⟩
  · intro x hx y hy hxy
    simp only [Finset.coe_insert, Finset.coe_singleton, Set.mem_insert_iff,
      Set.mem_singleton_iff] at hx hy
    rcases hx with rfl | rfl | rfl <;> rcases hy with rfl | rfl | rfl
    all_goals first
      | exact (hxy rfl).elim | exact huv | exact huv.symm
      | exact huw | exact huw.symm | exact hvw | exact hvw.symm
  · rw [Finset.card_insert_of_notMem, Finset.card_insert_of_notMem, Finset.card_singleton]
    · simp [hvw.ne]
    · simp [huv.ne, huw.ne]

private def cycleGraphSixEmbeddingOfVertices {V : Type*} {G : SimpleGraph V}
    {v₀ v₁ v₂ v₃ v₄ v₅ : V}
    (hne02 : v₀ ≠ v₂) (hne03 : v₀ ≠ v₃) (hne04 : v₀ ≠ v₄)
    (hne13 : v₁ ≠ v₃) (hne14 : v₁ ≠ v₄) (hne15 : v₁ ≠ v₅)
    (hne24 : v₂ ≠ v₄) (hne25 : v₂ ≠ v₅) (hne35 : v₃ ≠ v₅)
    (h01 : G.Adj v₀ v₁) (h12 : G.Adj v₁ v₂) (h23 : G.Adj v₂ v₃)
    (h34 : G.Adj v₃ v₄) (h45 : G.Adj v₄ v₅) (h50 : G.Adj v₅ v₀)
    (hn02 : ¬ G.Adj v₀ v₂) (hn03 : ¬ G.Adj v₀ v₃) (hn04 : ¬ G.Adj v₀ v₄)
    (hn13 : ¬ G.Adj v₁ v₃) (hn14 : ¬ G.Adj v₁ v₄) (hn15 : ¬ G.Adj v₁ v₅)
    (hn24 : ¬ G.Adj v₂ v₄) (hn25 : ¬ G.Adj v₂ v₅) (hn35 : ¬ G.Adj v₃ v₅) :
    cycleGraph 6 ↪g G where
  toFun := fun | 0 => v₀ | 1 => v₁ | 2 => v₂ | 3 => v₃ | 4 => v₄ | 5 => v₅
  inj' i j hij := by
    by_contra hne
    fin_cases i <;> fin_cases j <;> dsimp at hij
    all_goals first
      | exact hne rfl
      | exact h01.ne hij | exact h01.ne hij.symm | exact h12.ne hij | exact h12.ne hij.symm
      | exact h23.ne hij | exact h23.ne hij.symm | exact h34.ne hij | exact h34.ne hij.symm
      | exact h45.ne hij | exact h45.ne hij.symm | exact h50.ne hij | exact h50.ne hij.symm
      | exact hne02 hij | exact hne02 hij.symm | exact hne03 hij | exact hne03 hij.symm
      | exact hne04 hij | exact hne04 hij.symm | exact hne13 hij | exact hne13 hij.symm
      | exact hne14 hij | exact hne14 hij.symm | exact hne15 hij | exact hne15 hij.symm
      | exact hne24 hij | exact hne24 hij.symm | exact hne25 hij | exact hne25 hij.symm
      | exact hne35 hij | exact hne35 hij.symm
  map_rel_iff' {i j} := by
    have h10 := h01.symm; have h21 := h12.symm; have h32 := h23.symm
    have h43 := h34.symm; have h54 := h45.symm; have h05 := h50.symm
    have hn20 : ¬ G.Adj v₂ v₀ := fun h ↦ hn02 h.symm
    have hn30 : ¬ G.Adj v₃ v₀ := fun h ↦ hn03 h.symm
    have hn40 : ¬ G.Adj v₄ v₀ := fun h ↦ hn04 h.symm
    have hn31 : ¬ G.Adj v₃ v₁ := fun h ↦ hn13 h.symm
    have hn41 : ¬ G.Adj v₄ v₁ := fun h ↦ hn14 h.symm
    have hn51 : ¬ G.Adj v₅ v₁ := fun h ↦ hn15 h.symm
    have hn42 : ¬ G.Adj v₄ v₂ := fun h ↦ hn24 h.symm
    have hn52 : ¬ G.Adj v₅ v₂ := fun h ↦ hn25 h.symm
    have hn53 : ¬ G.Adj v₅ v₃ := fun h ↦ hn35 h.symm
    fin_cases i <;> fin_cases j <;> dsimp <;>
    first
      | exact iff_of_false (G.loopless.irrefl _) (by decide)
      | exact iff_of_true h01 (by decide) | exact iff_of_true h10 (by decide)
      | exact iff_of_true h12 (by decide) | exact iff_of_true h21 (by decide)
      | exact iff_of_true h23 (by decide) | exact iff_of_true h32 (by decide)
      | exact iff_of_true h34 (by decide) | exact iff_of_true h43 (by decide)
      | exact iff_of_true h45 (by decide) | exact iff_of_true h54 (by decide)
      | exact iff_of_true h50 (by decide) | exact iff_of_true h05 (by decide)
      | exact iff_of_false hn02 (by decide) | exact iff_of_false hn20 (by decide)
      | exact iff_of_false hn03 (by decide) | exact iff_of_false hn30 (by decide)
      | exact iff_of_false hn04 (by decide) | exact iff_of_false hn40 (by decide)
      | exact iff_of_false hn13 (by decide) | exact iff_of_false hn31 (by decide)
      | exact iff_of_false hn14 (by decide) | exact iff_of_false hn41 (by decide)
      | exact iff_of_false hn15 (by decide) | exact iff_of_false hn51 (by decide)
      | exact iff_of_false hn24 (by decide) | exact iff_of_false hn42 (by decide)
      | exact iff_of_false hn25 (by decide) | exact iff_of_false hn52 (by decide)
      | exact iff_of_false hn35 (by decide) | exact iff_of_false hn53 (by decide)

/-- **Brandt's neighborhood containment theorem**: in a nontrivial maximal triangle-free
induced-$C_6$-free graph `G`, every independent vertex finset `I` is contained in the open
neighborhood `G.neighborSet v` of some vertex `v`. -/
theorem IsMaximalTriangleFree.exists_subset_neighborSet_of_isInducedSubgraphFree_cycleGraph_six
    {V : Type*} [Nontrivial V] {G : SimpleGraph V}
    (hmtf : IsMaximalTriangleFree G) (hc6 : G.IsInducedSubgraphFree (cycleGraph 6))
    {I : Finset V} (hI : G.IsIndepSet (I : Set V)) :
    ∃ v : V, (I : Set V) ⊆ G.neighborSet v := by
  classical
  by_contra hno
  let ℱ : Finset (Finset V) :=
    I.powerset.filter fun J ↦ ¬ ∃ v : V, (J : Set V) ⊆ G.neighborSet v
  have hIℱ : I ∈ ℱ := Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr Finset.Subset.rfl, hno⟩
  obtain ⟨J, hJℱ, hJmin⟩ := ℱ.exists_min_image Finset.card ⟨I, hIℱ⟩
  obtain ⟨hJsub, hJno⟩ := Finset.mem_filter.mp hJℱ
  have hJsubI : J ⊆ I := Finset.mem_powerset.mp hJsub
  have hJind : G.IsIndepSet (J : Set V) := hI.mono hJsubI
  have hcard_cases : J.card = 0 ∨ J.card = 1 ∨ J.card = 2 ∨ 2 < J.card := by omega
  rcases hcard_cases with h0 | h1 | h2 | h3
  · obtain ⟨v⟩ := ‹Nontrivial V›.to_nonempty
    exact hJno ⟨v, by simp [Finset.card_eq_zero.mp h0]⟩
  · obtain ⟨u, rfl⟩ := Finset.card_eq_one.mp h1
    obtain ⟨w, hwu⟩ := exists_ne u
    by_cases hadj : G.Adj u w
    · exact hJno ⟨w, by simpa [Set.singleton_subset_iff, mem_neighborSet] using hadj.symm⟩
    · obtain ⟨v, huv, -⟩ := (isMaximalTriangleFree_iff.mp hmtf).2 u w hwu.symm hadj
      exact hJno ⟨v, by simpa [Set.singleton_subset_iff, mem_neighborSet] using huv.symm⟩
  · obtain ⟨u₁, u₂, hne, rfl⟩ := Finset.card_eq_two.mp h2
    have hna : ¬ G.Adj u₁ u₂ := hJind (by simp) (by simp) hne
    obtain ⟨v, hv1, hv2⟩ := (isMaximalTriangleFree_iff.mp hmtf).2 u₁ u₂ hne hna
    refine hJno ⟨v, fun x hx ↦ ?_⟩
    simp only [Finset.coe_insert, Finset.coe_singleton, Set.mem_insert_iff,
      Set.mem_singleton_iff] at hx
    rcases hx with rfl | rfl <;> [exact hv1.symm; exact hv2.symm]
  · obtain ⟨u₁, hu₁, u₂, hu₂, u₃, hu₃, h12, h13, h23⟩ := Finset.two_lt_card.mp h3
    have herase_nb : ∀ u ∈ J, ∃ w : V, ((J.erase u : Finset V) : Set V) ⊆ G.neighborSet w :=
      fun u hu ↦ by
        by_contra hmiss
        have hlt := Finset.card_erase_lt_of_mem hu
        have hle := hJmin (J.erase u) (Finset.mem_filter.mpr
          ⟨Finset.mem_powerset.mpr ((Finset.erase_subset u J).trans hJsubI), hmiss⟩)
        omega
    obtain ⟨w₁, hw₁⟩ := herase_nb u₁ hu₁
    obtain ⟨w₂, hw₂⟩ := herase_nb u₂ hu₂
    obtain ⟨w₃, hw₃⟩ := herase_nb u₃ hu₃
    have hnot_adj_self : ∀ {u w : V},
        ((J.erase u : Finset V) : Set V) ⊆ G.neighborSet w → ¬ G.Adj w u := by
      intro u w hw hadj
      exact hJno ⟨_, fun x hx ↦ by
        by_cases hxu : x = u
        · exact hxu ▸ hadj
        · exact hw (Finset.mem_erase.mpr ⟨hxu, hx⟩)⟩
    have hw₁u₂ : G.Adj w₁ u₂ := hw₁ (Finset.mem_erase.mpr ⟨h12.symm, hu₂⟩)
    have hw₁u₃ : G.Adj w₁ u₃ := hw₁ (Finset.mem_erase.mpr ⟨h13.symm, hu₃⟩)
    have hw₂u₁ : G.Adj w₂ u₁ := hw₂ (Finset.mem_erase.mpr ⟨h12, hu₁⟩)
    have hw₂u₃ : G.Adj w₂ u₃ := hw₂ (Finset.mem_erase.mpr ⟨h23.symm, hu₃⟩)
    have hw₃u₁ : G.Adj w₃ u₁ := hw₃ (Finset.mem_erase.mpr ⟨h13, hu₁⟩)
    have hw₃u₂ : G.Adj w₃ u₂ := hw₃ (Finset.mem_erase.mpr ⟨h23, hu₂⟩)
    have hnw₁u₁ : ¬ G.Adj w₁ u₁ := hnot_adj_self hw₁
    have hnw₂u₂ : ¬ G.Adj w₂ u₂ := hnot_adj_self hw₂
    have hnw₃u₃ : ¬ G.Adj w₃ u₃ := hnot_adj_self hw₃
    have htf : G.CliqueFree 3 := (isMaximalTriangleFree_iff.mp hmtf).1
    have hnw₁w₂ : ¬ G.Adj w₁ w₂ := not_adj_of_cliqueFree_three htf hw₁u₃.symm hw₂u₃.symm
    have hnw₁w₃ : ¬ G.Adj w₁ w₃ := not_adj_of_cliqueFree_three htf hw₁u₂.symm hw₃u₂.symm
    have hnw₂w₃ : ¬ G.Adj w₂ w₃ := not_adj_of_cliqueFree_three htf hw₂u₁.symm hw₃u₁.symm
    have hnu₁u₂ : ¬ G.Adj u₁ u₂ := hJind hu₁ hu₂ h12
    have hnu₁u₃ : ¬ G.Adj u₁ u₃ := hJind hu₁ hu₃ h13
    have hnu₂u₃ : ¬ G.Adj u₂ u₃ := hJind hu₂ hu₃ h23
    have hemb : cycleGraph 6 ↪g G :=
      cycleGraphSixEmbeddingOfVertices
        (v₀ := u₁) (v₁ := w₃) (v₂ := u₂) (v₃ := w₁) (v₄ := u₃) (v₅ := w₂)
        h12 (fun h ↦ hnu₁u₂ (h ▸ hw₁u₂)) h13 (fun h ↦ hnw₁u₁ (h ▸ hw₃u₁))
        (fun h ↦ hnu₁u₃ (h ▸ hw₃u₁.symm)) (fun h ↦ hnw₂u₂ (h ▸ hw₃u₂)) h23
        (fun h ↦ hnu₁u₂ (h ▸ hw₂u₁.symm)) (fun h ↦ hnw₁u₁ (h ▸ hw₂u₁))
        hw₃u₁.symm hw₃u₂ hw₁u₂.symm hw₁u₃ hw₂u₃.symm hw₂u₁
        hnu₁u₂ (fun h ↦ hnw₁u₁ h.symm) hnu₁u₃
        (fun h ↦ hnw₁w₃ h.symm) hnw₃u₃ (fun h ↦ hnw₂w₃ h.symm)
        hnu₂u₃ (fun h ↦ hnw₂u₂ h.symm) hnw₁w₂
    exact ((isInducedSubgraphFree_iff G (cycleGraph 6)).mp hc6).false hemb

/-- **Brandt's maximal-independent-set bound**: every nonempty finite maximal triangle-free
induced-$C_6$-free graph satisfies `G.misCount ≤ Fintype.card V`. -/
theorem IsMaximalTriangleFree.misCount_le_card_of_isInducedSubgraphFree_cycleGraph_six
    {V : Type*} [Fintype V] [Nonempty V] {G : SimpleGraph V}
    (hmtf : IsMaximalTriangleFree G) (hc6 : G.IsInducedSubgraphFree (cycleGraph 6)) :
    G.misCount ≤ Fintype.card V := by
  classical
  rcases subsingleton_or_nontrivial V with hsub | hnt
  · rw [G.misCount_eq_one_of_subsingleton]; exact Fintype.card_pos
  · have hnb_ind : ∀ v : V, G.IsIndepSet (G.neighborSet v) := fun v a ha b hb _ hadj ↦
      not_adj_of_cliqueFree_three (isMaximalTriangleFree_iff.mp hmtf).1 ha hb hadj
    have hex : ∀ I ∈ G.maximalIndepFinsets, ∃ v : V, (I : Set V) = G.neighborSet v := by
      intro I hI
      have hImax : Maximal G.IsIndepSet (I : Set V) := (G.mem_maximalIndepFinsets_iff I).mp hI
      obtain ⟨v, hv⟩ :=
        IsMaximalTriangleFree.exists_subset_neighborSet_of_isInducedSubgraphFree_cycleGraph_six
          hmtf hc6 hImax.1
      exact ⟨v, hImax.eq_of_le (hnb_ind v) hv⟩
    let φ : Finset V → V := fun I ↦
      if h : I ∈ G.maximalIndepFinsets then (hex I h).choose else Classical.arbitrary V
    rw [misCount_def, ← Finset.card_univ]
    refine Finset.card_le_card_of_injOn φ (fun _ _ ↦ Finset.mem_univ _)
      fun I₁ hI₁ I₂ hI₂ heq ↦ ?_
    rw [Finset.mem_coe] at hI₁ hI₂
    dsimp only [φ] at heq
    rw [dite_eq_left_of_eq_true (eq_true hI₁), dite_eq_left_of_eq_true (eq_true hI₂)] at heq
    exact Finset.coe_injective
      ((hex I₁ hI₁).choose_spec.trans (heq ▸ (hex I₂ hI₂).choose_spec.symm))

/-- Every nonempty finite maximal triangle-free induced-$C_6$-free graph satisfies
`G.maxIndepCount ≤ Fintype.card V`. -/
theorem IsMaximalTriangleFree.maxIndepCount_le_card_of_isInducedSubgraphFree_cycleGraph_six
    {V : Type*} [Fintype V] [Nonempty V] {G : SimpleGraph V}
    (hmtf : IsMaximalTriangleFree G) (hc6 : G.IsInducedSubgraphFree (cycleGraph 6)) :
    G.maxIndepCount ≤ Fintype.card V :=
  G.maxIndepCount_le_misCount.trans
    (IsMaximalTriangleFree.misCount_le_card_of_isInducedSubgraphFree_cycleGraph_six hmtf hc6)

/-- **Logarithmic hitting bound for maximal triangle-free induced-$C_6$-free graphs**: if `G` has
`n ≥ 2` vertices, `α(G) ≥ c n` (`c > 0`), and `G` is maximal triangle-free and induced-$C_6$-free,
then `h(G) ≤ (1 / c + 1 / log 2) * log n`. -/
theorem IsMaximalTriangleFree.hittingNum_le_log_of_isInducedSubgraphFree_cycleGraph_six
    {V : Type*} [Fintype V] {G : SimpleGraph V} (hcard : 2 ≤ Fintype.card V)
    (hmtf : IsMaximalTriangleFree G) (hc6 : G.IsInducedSubgraphFree (cycleGraph 6))
    {c : ℝ} (hc : 0 < c) (hind : c * (Fintype.card V : ℝ) ≤ (G.indepNum : ℝ)) :
    (G.hittingNum : ℝ) ≤ (1 / c + 1 / Real.log 2) * Real.log (Fintype.card V : ℝ) := by
  have : Nonempty V := Fintype.card_pos_iff.mp (by omega)
  simpa using hittingNum_le_log_of_maxIndepCount_le_card_pow G hcard 1 hc hind
    (by simpa using
      IsMaximalTriangleFree.maxIndepCount_le_card_of_isInducedSubgraphFree_cycleGraph_six hmtf hc6)

/-- **Landau $O(\log n)$ hitting bound for sequences of maximal triangle-free induced-$C_6$-free
graphs**: if `|V n| → ∞`, `|V n| = O(α(G n))`, and each `G n` is maximal triangle-free and
induced-$C_6$-free, then `h(G n) = O(log |V n|)`. -/
theorem isBigO_hittingNum_log_of_isMaximalTriangleFree_cycleGraph_six
    {V : ℕ → Type*} [∀ n, Fintype (V n)] (G : ∀ n, SimpleGraph (V n))
    (htend : Filter.Tendsto (fun n ↦ Fintype.card (V n)) Filter.atTop Filter.atTop)
    (hmtf : ∀ n : ℕ, IsMaximalTriangleFree (G n))
    (hc6 : ∀ n : ℕ, (G n).IsInducedSubgraphFree (cycleGraph 6))
    (hind : (fun n ↦ (Fintype.card (V n) : ℝ)) =O[Filter.atTop]
      (fun n ↦ ((G n).indepNum : ℝ))) :
    (fun n ↦ ((G n).hittingNum : ℝ)) =O[Filter.atTop]
      (fun n ↦ Real.log (Fintype.card (V n) : ℝ)) :=
  isBigO_hittingNum_log_of_le G htend hind fun {c} hc ↦
    ⟨1 / c + 1 / Real.log 2, fun n hcardn hcn ↦
      IsMaximalTriangleFree.hittingNum_le_log_of_isInducedSubgraphFree_cycleGraph_six
        hcardn (hmtf n) (hc6 n) hc hcn⟩

/-- Specialization of `SimpleGraph.isBigO_hittingNum_log_of_isMaximalTriangleFree_cycleGraph_six`
to `Fin n`. -/
theorem isBigO_hittingNum_log_of_isMaximalTriangleFree_cycleGraph_six_fin
    (G : ∀ n : ℕ, SimpleGraph (Fin n))
    (hmtf : ∀ n : ℕ, IsMaximalTriangleFree (G n))
    (hc6 : ∀ n : ℕ, (G n).IsInducedSubgraphFree (cycleGraph 6))
    (hind : (fun n : ℕ ↦ (n : ℝ)) =O[Filter.atTop] (fun n ↦ ((G n).indepNum : ℝ))) :
    (fun n : ℕ ↦ ((G n).hittingNum : ℝ)) =O[Filter.atTop] (fun n : ℕ ↦ Real.log (n : ℝ)) := by
  simpa only [Fintype.card_fin] using
    isBigO_hittingNum_log_of_isMaximalTriangleFree_cycleGraph_six G tendsto_card_fin hmtf hc6
      (by simpa only [Fintype.card_fin] using hind)

/-- The class of finite maximal triangle-free induced-$C_6$-free graphs satisfies
`SimpleGraph.HasSublinearHittingProperty`. -/
theorem hasSublinearHittingProperty_isMaximalTriangleFree_cycleGraph_six :
    HasSublinearHittingProperty
      (fun G ↦ IsMaximalTriangleFree G ∧ G.IsInducedSubgraphFree (cycleGraph 6)) :=
  hasSublinearHittingProperty_of_maxIndepCount_le_card_pow 1 _ fun G ⟨hmtf, hc6⟩ ↦ by
    simpa using
      IsMaximalTriangleFree.maxIndepCount_le_card_of_isInducedSubgraphFree_cycleGraph_six hmtf hc6

end BrandtTheorem

/-! ### 4. Connections to the Bollobás–Erdős–Tuza and Induced-Even-Cycle Conjectures -/

section ConjectureConnections

/-- Every cycle of length `m ≥ 6` contains `twoK2Graph` (`2K₂`) as an induced subgraph (witnessed
by the two opposite edges `{0, 1}` and `{3, 4}`). -/
theorem twoK2Graph_isIndContained_cycleGraph {m : ℕ} (hm : 6 ≤ m) :
    twoK2Graph ⊴ cycleGraph m := by
  obtain ⟨r, rfl⟩ : ∃ r : ℕ, m = r + 6 := ⟨m - 6, by omega⟩
  have hadj : ∀ x y : Fin (r + 6), (cycleGraph (r + 6)).Adj x y ↔
      x.val + 1 = y.val ∨ y.val + 1 = x.val ∨
        (x.val = 0 ∧ y.val = r + 5) ∨ (y.val = 0 ∧ x.val = r + 5) := by
    intro x y
    rw [cycleGraph_adj']
    have hsub : ∀ a b : Fin (r + 6),
        (a - b).val = 1 ↔ b.val + 1 = a.val ∨ (a.val = 0 ∧ b.val = r + 5) := by
      intro a b
      have := a.isLt; have := b.isLt
      rcases le_or_gt b a with hba | hab
      · rw [Fin.sub_val_of_le hba]; omega
      · rw [Fin.coe_sub_iff_lt.mpr hab]; omega
    rw [hsub x y, hsub y x]
    tauto
  let v₀ : Fin (r + 6) := ⟨0, by omega⟩
  let v₁ : Fin (r + 6) := ⟨1, by omega⟩
  let v₂ : Fin (r + 6) := ⟨3, by omega⟩
  let v₃ : Fin (r + 6) := ⟨4, by omega⟩
  have h01 : (cycleGraph (r + 6)).Adj v₀ v₁ := (hadj v₀ v₁).mpr (Or.inl rfl)
  have h23 : (cycleGraph (r + 6)).Adj v₂ v₃ := (hadj v₂ v₃).mpr (Or.inl rfl)
  have h02 : ¬ (cycleGraph (r + 6)).Adj v₀ v₂ := by rw [hadj]; simp only [v₀, v₂]; omega
  have h03 : ¬ (cycleGraph (r + 6)).Adj v₀ v₃ := by rw [hadj]; simp only [v₀, v₃]; omega
  have h12 : ¬ (cycleGraph (r + 6)).Adj v₁ v₂ := by rw [hadj]; simp only [v₁, v₂]; omega
  have h13 : ¬ (cycleGraph (r + 6)).Adj v₁ v₃ := by rw [hadj]; simp only [v₁, v₃]; omega
  exact ⟨twoK2GraphEmbedding h01 h23 h02 h03 h12 h13⟩

/-- Every induced-`2K₂`-free graph is induced-`C_m`-free for every `m ≥ 6` (and hence
induced-`C_{2k}`-free for every `k ≥ 3`). -/
theorem IsInducedSubgraphFree.cycleGraph_of_twoK2Graph {V : Type*} {G : SimpleGraph V}
    (hG : G.IsInducedSubgraphFree twoK2Graph) {m : ℕ} (hm : 6 ≤ m) :
    G.IsInducedSubgraphFree (cycleGraph m) :=
  hG.mono_right (twoK2Graph_isIndContained_cycleGraph hm)

/-- Reduction of the `k = 3` (`C₆`) case of `SimpleGraph.InducedEvenCycleBETConjecture`: because
Brandt's theorem establishes `SimpleGraph.HasSublinearHittingProperty` unconditionally for maximal
triangle-free induced-`C₆`-free graphs, establishing it for non-maximal-triangle-free
induced-`C₆`-free graphs suffices for all induced-`C₆`-free graphs. -/
theorem hasSublinearHittingProperty_cycleGraph_six_of_not_isMaximalTriangleFree
    (hnonmax : HasSublinearHittingProperty
      (fun G ↦ G.IsInducedSubgraphFree (cycleGraph 6) ∧ ¬ IsMaximalTriangleFree G)) :
    HasSublinearHittingProperty (fun G ↦ G.IsInducedSubgraphFree (cycleGraph 6)) := by
  intro c δ hc hδ
  obtain ⟨N₁, hN₁⟩ := hasSublinearHittingProperty_isMaximalTriangleFree_cycleGraph_six hc hδ
  obtain ⟨N₂, hN₂⟩ := hnonmax hc hδ
  refine ⟨max N₁ N₂, fun {V} _ G hcard hc6 hind ↦ ?_⟩
  by_cases hmtf : IsMaximalTriangleFree G
  · exact hN₁ G ((le_max_left N₁ N₂).trans hcard) ⟨hmtf, hc6⟩ hind
  · exact hN₂ G ((le_max_right N₁ N₂).trans hcard) ⟨hc6, hmtf⟩ hind

private lemma isLittleO_hittingNum_of_eventually_lt
    {V : ℕ → Type*} [∀ n, Fintype (V n)] (G : ∀ n, SimpleGraph (V n))
    (htend : Filter.Tendsto (fun n ↦ Fintype.card (V n)) Filter.atTop Filter.atTop)
    (hind : (fun n ↦ (Fintype.card (V n) : ℝ)) =O[Filter.atTop]
      (fun n ↦ ((G n).indepNum : ℝ)))
    (hev : ∀ {c δ : ℝ}, 0 < c → 0 < δ → ∃ N : ℕ, ∀ n : ℕ,
      N ≤ Fintype.card (V n) → c * (Fintype.card (V n) : ℝ) ≤ ((G n).indepNum : ℝ) →
        ((G n).hittingNum : ℝ) < δ * (Fintype.card (V n) : ℝ)) :
    (fun n ↦ ((G n).hittingNum : ℝ)) =o[Filter.atTop] (fun n ↦ (Fintype.card (V n) : ℝ)) := by
  obtain ⟨c, hc, hc_ev⟩ := Asymptotics.isBigO_iff''.mp hind
  rw [Asymptotics.isLittleO_iff]
  intro δ hδ
  obtain ⟨N, hN⟩ := hev hc hδ
  have hcard_ev : ∀ᶠ n in Filter.atTop, N ≤ Fintype.card (V n) :=
    Filter.tendsto_atTop.mp htend N
  filter_upwards [hc_ev, hcard_ev] with n hcn hcardn
  have hnorm : ∀ m : ℕ, ‖(m : ℝ)‖ = (m : ℝ) := fun m ↦ Real.norm_of_nonneg (Nat.cast_nonneg m)
  simp only [hnorm] at hcn ⊢
  exact (hN n hcardn hcn).le

/-- Sequence-level conditional consequence of `SimpleGraph.InducedEvenCycleBETConjecture` on
arbitrary finite vertex types `V n` with `|V n| → ∞`. -/
theorem InducedEvenCycleBETConjecture.isLittleO_hittingNum
    (hconj : InducedEvenCycleBETConjecture) {k : ℕ} (hk : 3 ≤ k)
    {V : ℕ → Type*} [∀ n, Fintype (V n)] (G : ∀ n, SimpleGraph (V n))
    (htend : Filter.Tendsto (fun n ↦ Fintype.card (V n)) Filter.atTop Filter.atTop)
    (hfree : ∀ n : ℕ, (G n).IsInducedSubgraphFree (cycleGraph (2 * k)))
    (hind : (fun n ↦ (Fintype.card (V n) : ℝ)) =O[Filter.atTop]
      (fun n ↦ ((G n).indepNum : ℝ))) :
    (fun n ↦ ((G n).hittingNum : ℝ)) =o[Filter.atTop] (fun n ↦ (Fintype.card (V n) : ℝ)) :=
  isLittleO_hittingNum_of_eventually_lt G htend hind fun hc hδ ↦
    let ⟨N, hN⟩ := hconj.eventually_lt hk hc hδ
    ⟨N, fun n hcardn hcn ↦ hN (G n) hcardn (hfree n) hcn⟩

/-- Sequence-level conditional consequence of `SimpleGraph.BollobasErdosTuzaConjecture` on
arbitrary finite vertex types `V n` with `|V n| → ∞`. -/
theorem BollobasErdosTuzaConjecture.isLittleO_hittingNum
    (hconj : BollobasErdosTuzaConjecture)
    {V : ℕ → Type*} [∀ n, Fintype (V n)] (G : ∀ n, SimpleGraph (V n))
    (htend : Filter.Tendsto (fun n ↦ Fintype.card (V n)) Filter.atTop Filter.atTop)
    (hind : (fun n ↦ (Fintype.card (V n) : ℝ)) =O[Filter.atTop]
      (fun n ↦ ((G n).indepNum : ℝ))) :
    (fun n ↦ ((G n).hittingNum : ℝ)) =o[Filter.atTop] (fun n ↦ (Fintype.card (V n) : ℝ)) :=
  isLittleO_hittingNum_of_eventually_lt G htend hind fun hc hδ ↦
    let ⟨N, hN⟩ := hconj.eventually_lt hc hδ
    ⟨N, fun n hcardn hcn ↦ hN (G n) hcardn hcn⟩

end ConjectureConnections

/-! ### 5. Intended-Domain Non-Vacuity and Sharpness Witnesses -/

section Witnesses

/-- The `5`-cycle `cycleGraph 5` is induced-`C₆`-free. -/
theorem isInducedSubgraphFree_cycleGraph_five_six :
    (cycleGraph 5).IsInducedSubgraphFree (cycleGraph 6) := by
  rw [isInducedSubgraphFree_iff]
  refine ⟨fun f ↦ ?_⟩
  have hle := Fintype.card_le_of_injective f f.injective
  simp at hle

/-- The `5`-cycle `cycleGraph 5` is not `2`-colorable (non-bipartite). -/
theorem not_colorable_two_cycleGraph_five : ¬ (cycleGraph 5).Colorable 2 := by
  rintro ⟨c⟩
  have h01 : c 0 ≠ c 1 := c.valid (by decide)
  have h12 : c 1 ≠ c 2 := c.valid (by decide)
  have h23 : c 2 ≠ c 3 := c.valid (by decide)
  have h34 : c 3 ≠ c 4 := c.valid (by decide)
  have h40 : c 4 ≠ c 0 := c.valid (by decide)
  omega

/-- The `5`-cycle `cycleGraph 5` has independence number `2`. -/
theorem indepNum_cycleGraph_five : (cycleGraph 5).indepNum = 2 := by
  refine le_antisymm ?_ ?_
  · obtain ⟨I, hI⟩ := (cycleGraph 5).exists_isNIndepSet_indepNum
    rw [← hI.card_eq]
    by_contra hgt
    push Not at hgt
    obtain ⟨a, ha, b, hb, c, hc, hab, hac, hbc⟩ := Finset.two_lt_card.mp hgt
    have h3 : ∀ a b c : Fin 5, a ≠ b → a ≠ c → b ≠ c →
        (cycleGraph 5).Adj a b ∨ (cycleGraph 5).Adj a c ∨ (cycleGraph 5).Adj b c := by decide
    rcases h3 a b c hab hac hbc with h | h | h
    · exact hI.isIndepSet ha hb hab h
    · exact hI.isIndepSet ha hc hac h
    · exact hI.isIndepSet hb hc hbc h
  · have hind : (cycleGraph 5).IsIndepSet (({0, 2} : Finset (Fin 5)) : Set (Fin 5)) := by decide
    simpa using hind.card_le_indepNum

/-- The maximum independent sets of `cycleGraph 5` are the `5` non-adjacent pairs. -/
theorem maxIndepFinsets_cycleGraph_five :
    (cycleGraph 5).maxIndepFinsets = {{0, 2}, {1, 3}, {2, 4}, {3, 0}, {4, 1}} := by
  let ℱ : Finset (Finset (Fin 5)) := {{0, 2}, {1, 3}, {2, 4}, {3, 0}, {4, 1}}
  have hℱsub : ℱ ⊆ (cycleGraph 5).maxIndepFinsets := by
    intro I hI
    rw [mem_maxIndepFinsets_iff, isMaximumIndepSet_iff_isNIndepSet_indepNum,
      indepNum_cycleGraph_five]
    simp only [ℱ, Finset.mem_insert, Finset.mem_singleton] at hI
    rcases hI with rfl | rfl | rfl | rfl | rfl <;> decide
  have hℱcard : ℱ.card = 5 := by decide
  have hcard_le : (cycleGraph 5).maxIndepFinsets.card ≤ ℱ.card := by
    rw [hℱcard, ← maxIndepCount_def]
    exact (cycleGraph 5).maxIndepCount_le_misCount.trans_eq misCount_cycleGraph_five
  exact (Finset.eq_of_subset_of_card_le hℱsub hcard_le).symm

/-- The `5`-cycle `cycleGraph 5` has `5` maximum independent sets. -/
theorem maxIndepCount_cycleGraph_five : (cycleGraph 5).maxIndepCount = 5 := by
  rw [maxIndepCount_def, maxIndepFinsets_cycleGraph_five]
  decide

/-- The `5`-cycle `cycleGraph 5` has maximum-independent-set hitting number `3`. -/
theorem hittingNum_cycleGraph_five : (cycleGraph 5).hittingNum = 3 := by
  refine le_antisymm ?_ ?_
  · have hhit : (cycleGraph 5).IsMaxIndepHittingSet ({0, 1, 2} : Finset (Fin 5)) := fun I hI ↦ by
      have hmem : I ∈ (cycleGraph 5).maxIndepFinsets := (mem_maxIndepFinsets_iff _ I).mpr hI
      rw [maxIndepFinsets_cycleGraph_five] at hmem
      simp only [Finset.mem_insert, Finset.mem_singleton] at hmem
      rcases hmem with rfl | rfl | rfl | rfl | rfl <;>
        [exact ⟨0, by decide, by decide⟩; exact ⟨1, by decide, by decide⟩;
         exact ⟨2, by decide, by decide⟩; exact ⟨0, by decide, by decide⟩;
         exact ⟨1, by decide, by decide⟩]
    simpa using hhit.hittingNum_le
  · obtain ⟨T, hT, hcard⟩ := (cycleGraph 5).exists_isMaxIndepHittingSet_card_eq_hittingNum
    rw [← hcard]; by_contra hlt; push Not at hlt
    have hcheck : ∀ I : Finset (Fin 5), (cycleGraph 5).IsNIndepSet 2 I → ∃ v ∈ T, v ∈ I :=
      fun I hI ↦ hT I ((isMaximumIndepSet_iff_isNIndepSet_indepNum).mpr
        (indepNum_cycleGraph_five ▸ hI))
    have h02 := hcheck {0, 2} (by decide); have h13 := hcheck {1, 3} (by decide)
    have h24 := hcheck {2, 4} (by decide); have h30 := hcheck {3, 0} (by decide)
    have h41 := hcheck {4, 1} (by decide)
    have hT_card_cases : T.card = 0 ∨ T.card = 1 ∨ T.card = 2 := by omega
    rcases hT_card_cases with h0 | h1 | h2
    · obtain ⟨v, hv, -⟩ := h02; rw [Finset.card_eq_zero.mp h0] at hv; exact Finset.notMem_empty v hv
    · obtain ⟨a, rfl⟩ := Finset.card_eq_one.mp h1
      rcases h02 with ⟨v₁, hv₁, hv₁'⟩; rcases h13 with ⟨v₂, hv₂, hv₂'⟩
      rw [Finset.mem_singleton] at hv₁ hv₂
      subst hv₁
      rw [hv₂] at hv₂'
      fin_cases v₁ <;> revert hv₁' hv₂' <;> decide
    · obtain ⟨a, b, _, rfl⟩ := Finset.card_eq_two.mp h2
      have hno2 : ∀ x y : Fin 5, ¬ (
          ((x = 0 ∨ x = 2) ∨ (y = 0 ∨ y = 2)) ∧
          ((x = 1 ∨ x = 3) ∨ (y = 1 ∨ y = 3)) ∧
          ((x = 2 ∨ x = 4) ∨ (y = 2 ∨ y = 4)) ∧
          ((x = 3 ∨ x = 0) ∨ (y = 3 ∨ y = 0)) ∧
          ((x = 4 ∨ x = 1) ∨ (y = 4 ∨ y = 1))) := by decide
      rcases h02 with ⟨x₁, hx₁, hx₁'⟩; rcases h13 with ⟨x₂, hx₂, hx₂'⟩
      rcases h24 with ⟨x₃, hx₃, hx₃'⟩; rcases h30 with ⟨x₄, hx₄, hx₄'⟩
      rcases h41 with ⟨x₅, hx₅, hx₅'⟩
      simp only [Finset.mem_insert, Finset.mem_singleton] at hx₁ hx₂ hx₃ hx₄ hx₅
      simp only [Finset.mem_insert, Finset.mem_singleton] at hx₁' hx₂' hx₃' hx₄' hx₅'
      refine hno2 a b ⟨?_, ?_, ?_, ?_, ?_⟩
      · rcases hx₁ with rfl | rfl <;> [exact Or.inl hx₁'; exact Or.inr hx₁']
      · rcases hx₂ with rfl | rfl <;> [exact Or.inl hx₂'; exact Or.inr hx₂']
      · rcases hx₃ with rfl | rfl <;> [exact Or.inl hx₃'; exact Or.inr hx₃']
      · rcases hx₄ with rfl | rfl <;> [exact Or.inl hx₄'; exact Or.inr hx₄']
      · rcases hx₅ with rfl | rfl <;> [exact Or.inl hx₅'; exact Or.inr hx₅']

/-- Combined non-bipartite sharpness witness for Brandt's theorem: `cycleGraph 5` is maximal
triangle-free, induced-`C₆`-free, non-`2`-colorable, with `indepNum = 2`, `hittingNum = 3`, and
attains equality `misCount = maxIndepCount = Fintype.card (Fin 5) = 5`. -/
theorem cycleGraph_five_brandt_sharpness_witness :
    IsMaximalTriangleFree (cycleGraph 5) ∧
    (cycleGraph 5).IsInducedSubgraphFree (cycleGraph 6) ∧
    ¬ (cycleGraph 5).Colorable 2 ∧
    (cycleGraph 5).indepNum = 2 ∧
    (cycleGraph 5).misCount = 5 ∧
    (cycleGraph 5).maxIndepCount = 5 ∧
    (cycleGraph 5).hittingNum = 3 := by
  have hmtf5 : IsMaximalTriangleFree (cycleGraph 5) := by
    refine ⟨?_, ?_⟩
    · intro s hs
      obtain ⟨a, b, c, hab, hac, hbc, rfl⟩ := Finset.card_eq_three.mp hs.2
      have h1 := hs.1 (by simp) (by simp) hab
      have h2 := hs.1 (by simp) (by simp) hac
      have h3 := hs.1 (by simp) (by simp) hbc
      fin_cases a <;> fin_cases b <;> fin_cases c <;>
        revert hab hac hbc h1 h2 h3 <;> decide
    · decide
  exact ⟨hmtf5, isInducedSubgraphFree_cycleGraph_five_six,
    not_colorable_two_cycleGraph_five, indepNum_cycleGraph_five, misCount_cycleGraph_five,
    maxIndepCount_cycleGraph_five, hittingNum_cycleGraph_five⟩

/-- Every complete bipartite graph `completeBipartiteGraph A B` with nonempty parts is maximal
triangle-free. -/
theorem isMaximalTriangleFree_completeBipartiteGraph {A B : Type*} [Nonempty A] [Nonempty B] :
    IsMaximalTriangleFree (completeBipartiteGraph A B) := by
  classical
  rw [isMaximalTriangleFree_iff]
  refine ⟨?_, ?_⟩
  · intro s hs
    obtain ⟨x, y, z, hxy, hxz, hyz, hs_eq⟩ := Finset.card_eq_three.mp hs.2
    have h1 := hs.1 (hs_eq ▸ by simp) (hs_eq ▸ by simp) hxy
    have h2 := hs.1 (hs_eq ▸ by simp) (hs_eq ▸ by simp) hxz
    have h3 := hs.1 (hs_eq ▸ by simp) (hs_eq ▸ by simp) hyz
    rcases x with a | b <;> rcases y with a' | b' <;> rcases z with a'' | b'' <;>
      simp_all [completeBipartiteGraph_adj]
  · intro u v huv hna
    obtain ⟨a₀⟩ := ‹Nonempty A›
    obtain ⟨b₀⟩ := ‹Nonempty B›
    rcases u with a | b <;> rcases v with a' | b'
    · exact ⟨.inr b₀, by simp, by simp⟩
    · exact (hna (by simp)).elim
    · exact (hna (by simp)).elim
    · exact ⟨.inl a₀, by simp, by simp⟩

/-- Every complete bipartite graph `completeBipartiteGraph A B` is induced-`C₆`-free. -/
theorem isInducedSubgraphFree_completeBipartiteGraph_cycleGraph_six {A B : Type*} :
    (completeBipartiteGraph A B).IsInducedSubgraphFree (cycleGraph 6) := by
  rw [isInducedSubgraphFree_iff]
  refine ⟨fun f ↦ ?_⟩
  have h01 : (completeBipartiteGraph A B).Adj (f 0) (f 1) := f.map_adj_iff.mpr (by decide)
  have h12 : (completeBipartiteGraph A B).Adj (f 1) (f 2) := f.map_adj_iff.mpr (by decide)
  have h23 : (completeBipartiteGraph A B).Adj (f 2) (f 3) := f.map_adj_iff.mpr (by decide)
  have hn03 : ¬ (completeBipartiteGraph A B).Adj (f 0) (f 3) := fun h ↦
    absurd (f.map_adj_iff.mp h) (by decide)
  rcases h0 : f 0 with a₀ | b₀ <;> rcases h1 : f 1 with a₁ | b₁ <;>
    rcases h2 : f 2 with a₂ | b₂ <;> rcases h3 : f 3 with a₃ | b₃ <;>
    simp_all [completeBipartiteGraph_adj]

/-- Every complete bipartite graph `completeBipartiteGraph A B` has no `2`-edge induced
matching. -/
theorem not_exists_isInducedMatching_card_two_completeBipartiteGraph {A B : Type*} :
    ¬ ∃ M : Finset (Sym2 (A ⊕ B)), M.card = 2 ∧
      (completeBipartiteGraph A B).IsInducedMatching (M : Set (Sym2 (A ⊕ B))) := by
  rintro ⟨M, hcard, hM⟩
  obtain ⟨a, b, c, d, _, _, _, _, _, _, hab, hcd, hac, had, hbc, hbd⟩ :=
    exists_isInducedMatching_card_two_iff.mp
      (exists_finset_isInducedMatching_card_two_iff.mp ⟨M, hcard, hM⟩)
  rcases a with a | a <;> rcases b with b | b <;> rcases c with c | c <;>
    rcases d with d | d <;> simp_all [completeBipartiteGraph_adj]

/-- Every complete bipartite graph `completeBipartiteGraph A B` is induced-`2K₂`-free. -/
theorem isInducedSubgraphFree_completeBipartiteGraph_twoK2Graph {A B : Type*} :
    (completeBipartiteGraph A B).IsInducedSubgraphFree twoK2Graph := by
  rw [isInducedSubgraphFree_iff]
  refine ⟨fun f ↦ ?_⟩
  have hex := exists_isInducedMatching_card_two_iff_nonempty_twoK2Graph_embedding.mpr ⟨f⟩
  exact not_exists_isInducedMatching_card_two_completeBipartiteGraph
    (exists_finset_isInducedMatching_card_two_iff.mpr hex)

private lemma isIndepSet_image_inl (m : ℕ) :
    (completeBipartiteGraph (Fin m) (Fin m)).IsIndepSet
      ((Finset.univ.image Sum.inl : Finset (Fin m ⊕ Fin m)) : Set (Fin m ⊕ Fin m)) := by
  intro x hx y hy _ hadj
  simp only [Finset.coe_image, Finset.coe_univ, Set.image_univ, Set.mem_range] at hx hy
  obtain ⟨a, rfl⟩ := hx; obtain ⟨b, rfl⟩ := hy; simp at hadj

private lemma isIndepSet_image_inr (m : ℕ) :
    (completeBipartiteGraph (Fin m) (Fin m)).IsIndepSet
      ((Finset.univ.image Sum.inr : Finset (Fin m ⊕ Fin m)) : Set (Fin m ⊕ Fin m)) := by
  intro x hx y hy _ hadj
  simp only [Finset.coe_image, Finset.coe_univ, Set.image_univ, Set.mem_range] at hx hy
  obtain ⟨a, rfl⟩ := hx; obtain ⟨b, rfl⟩ := hy; simp at hadj

/-- The balanced complete bipartite graph `completeBipartiteGraph (Fin m) (Fin m)` has
independence number `m`. -/
theorem indepNum_completeBipartiteGraph_fin_self (m : ℕ) :
    (completeBipartiteGraph (Fin m) (Fin m)).indepNum = m := by
  refine le_antisymm ?_ ?_
  · obtain ⟨I, hI⟩ := (completeBipartiteGraph (Fin m) (Fin m)).exists_isNIndepSet_indepNum
    rw [← hI.card_eq]
    by_cases hL : ∃ a : Fin m, Sum.inl a ∈ I
    · obtain ⟨a, ha⟩ := hL
      have hsub : I ⊆ Finset.univ.image Sum.inl := fun x hx ↦ by
        rcases x with x | y
        · exact Finset.mem_image_of_mem _ (Finset.mem_univ x)
        · exact (hI.isIndepSet ha hx (by simp) (by simp)).elim
      exact (Finset.card_le_card hsub).trans_eq
        (by rw [Finset.card_image_of_injective _ Sum.inl_injective, Finset.card_fin])
    · push Not at hL
      have hsub : I ⊆ Finset.univ.image Sum.inr := fun x hx ↦ by
        rcases x with x | y
        · exact (hL x hx).elim
        · exact Finset.mem_image_of_mem _ (Finset.mem_univ y)
      exact (Finset.card_le_card hsub).trans_eq
        (by rw [Finset.card_image_of_injective _ Sum.inr_injective, Finset.card_fin])
  · simpa [Finset.card_image_of_injective _ Sum.inl_injective] using
      (isIndepSet_image_inl m).card_le_indepNum

/-- For `m ≥ 1`, the maximal independent sets of `completeBipartiteGraph (Fin m) (Fin m)` are
its two color classes `Finset.univ.image Sum.inl` and `Finset.univ.image Sum.inr`. -/
theorem maximalIndepFinsets_completeBipartiteGraph_fin_self {m : ℕ} (hm : 1 ≤ m) :
    (completeBipartiteGraph (Fin m) (Fin m)).maximalIndepFinsets =
      {Finset.univ.image Sum.inl, Finset.univ.image Sum.inr} := by
  classical
  ext I
  rw [mem_maximalIndepFinsets_iff, maximal_isIndepSet_coe_iff,
    Finset.mem_insert, Finset.mem_singleton]
  constructor
  · rintro ⟨hind, hdom⟩
    by_cases hL : ∃ a : Fin m, Sum.inl a ∈ I
    · left
      obtain ⟨a₀, ha₀⟩ := hL
      ext x; simp only [Finset.mem_image, Finset.mem_univ, true_and]
      refine ⟨fun hx ↦ ?_, fun ⟨a, ha⟩ ↦ ha ▸ by_contra fun haI ↦ ?_⟩
      · rcases x with x | y
        · exact ⟨x, rfl⟩
        · exact (hind ha₀ hx (by simp) (by simp)).elim
      · obtain ⟨u, huI, hua⟩ := hdom (.inl a) haI
        rcases u with a' | b'
        · simp at hua
        · exact hind ha₀ huI (by simp) (by simp)
    · right
      push Not at hL
      ext x; simp only [Finset.mem_image, Finset.mem_univ, true_and]
      refine ⟨fun hx ↦ ?_, fun ⟨b, hb⟩ ↦ hb ▸ by_contra fun hbI ↦ ?_⟩
      · rcases x with x | y
        · exact (hL x hx).elim
        · exact ⟨y, rfl⟩
      · obtain ⟨u, huI, hub⟩ := hdom (.inr b) hbI
        rcases u with a' | b'
        · exact hL a' huI
        · simp at hub
  · rintro (rfl | rfl)
    · refine ⟨isIndepSet_image_inl m, fun w hw ↦ ?_⟩
      rcases w with a | b
      · exact (hw (Finset.mem_image_of_mem _ (Finset.mem_univ a))).elim
      · exact ⟨.inl ⟨0, hm⟩, Finset.mem_image_of_mem _ (Finset.mem_univ _), by simp⟩
    · refine ⟨isIndepSet_image_inr m, fun w hw ↦ ?_⟩
      rcases w with a | b
      · exact ⟨.inr ⟨0, hm⟩, Finset.mem_image_of_mem _ (Finset.mem_univ _), by simp⟩
      · exact (hw (Finset.mem_image_of_mem _ (Finset.mem_univ b))).elim

/-- For `m ≥ 1`, `completeBipartiteGraph (Fin m) (Fin m)` has `2` maximal independent sets. -/
theorem misCount_completeBipartiteGraph_fin_self {m : ℕ} (hm : 1 ≤ m) :
    (completeBipartiteGraph (Fin m) (Fin m)).misCount = 2 := by
  rw [misCount_def, maximalIndepFinsets_completeBipartiteGraph_fin_self hm, Finset.card_pair]
  intro h
  have hmem : Sum.inl ⟨0, hm⟩ ∈ (Finset.univ.image Sum.inr : Finset (Fin m ⊕ Fin m)) :=
    h ▸ Finset.mem_image_of_mem _ (Finset.mem_univ _)
  simp at hmem

/-- For `m ≥ 1`, the maximum independent sets of `completeBipartiteGraph (Fin m) (Fin m)` are
its two color classes `Finset.univ.image Sum.inl` and `Finset.univ.image Sum.inr`. -/
theorem maxIndepFinsets_completeBipartiteGraph_fin_self {m : ℕ} (hm : 1 ≤ m) :
    (completeBipartiteGraph (Fin m) (Fin m)).maxIndepFinsets =
      {Finset.univ.image Sum.inl, Finset.univ.image Sum.inr} := by
  let G := completeBipartiteGraph (Fin m) (Fin m)
  refine Finset.Subset.antisymm (G.maxIndepFinsets_subset_maximalIndepFinsets.trans_eq
    (maximalIndepFinsets_completeBipartiteGraph_fin_self hm)) ?_
  intro I hI
  rw [mem_maxIndepFinsets_iff, isMaximumIndepSet_iff_isNIndepSet_indepNum,
    indepNum_completeBipartiteGraph_fin_self, isNIndepSet_iff]
  simp only [Finset.mem_insert, Finset.mem_singleton] at hI
  rcases hI with rfl | rfl
  · exact ⟨isIndepSet_image_inl m,
      by rw [Finset.card_image_of_injective _ Sum.inl_injective, Finset.card_fin]⟩
  · exact ⟨isIndepSet_image_inr m,
      by rw [Finset.card_image_of_injective _ Sum.inr_injective, Finset.card_fin]⟩

/-- For `m ≥ 1`, `completeBipartiteGraph (Fin m) (Fin m)` has `2` maximum independent sets. -/
theorem maxIndepCount_completeBipartiteGraph_fin_self {m : ℕ} (hm : 1 ≤ m) :
    (completeBipartiteGraph (Fin m) (Fin m)).maxIndepCount = 2 := by
  rw [maxIndepCount_def, maxIndepFinsets_completeBipartiteGraph_fin_self hm, Finset.card_pair]
  intro h
  have hmem : Sum.inl ⟨0, hm⟩ ∈ (Finset.univ.image Sum.inr : Finset (Fin m ⊕ Fin m)) :=
    h ▸ Finset.mem_image_of_mem _ (Finset.mem_univ _)
  simp at hmem

/-- For `m ≥ 1`, `completeBipartiteGraph (Fin m) (Fin m)` has maximum-independent-set hitting
number `2`. -/
theorem hittingNum_completeBipartiteGraph_fin_self {m : ℕ} (hm : 1 ≤ m) :
    (completeBipartiteGraph (Fin m) (Fin m)).hittingNum = 2 := by
  let G := completeBipartiteGraph (Fin m) (Fin m)
  let L : Finset (Fin m ⊕ Fin m) := Finset.univ.image Sum.inl
  let R : Finset (Fin m ⊕ Fin m) := Finset.univ.image Sum.inr
  have : Nonempty (Fin m ⊕ Fin m) := ⟨.inl ⟨0, hm⟩⟩
  have hLmax : G.IsMaximumIndepSet L := (G.mem_maxIndepFinsets_iff L).mp <| by
    rw [maxIndepFinsets_completeBipartiteGraph_fin_self hm]; exact Finset.mem_insert_self _ _
  have hRmax : G.IsMaximumIndepSet R := (G.mem_maxIndepFinsets_iff R).mp <| by
    rw [maxIndepFinsets_completeBipartiteGraph_fin_self hm]
    exact Finset.mem_insert_of_mem (Finset.mem_singleton_self _)
  refine le_antisymm ?_ ?_
  · have hhit : G.IsMaxIndepHittingSet ({.inl ⟨0, hm⟩, .inr ⟨0, hm⟩} : Finset (Fin m ⊕ Fin m)) :=
      fun I hI ↦ by
        have hmem : I ∈ G.maxIndepFinsets := (G.mem_maxIndepFinsets_iff I).mpr hI
        rw [maxIndepFinsets_completeBipartiteGraph_fin_self hm] at hmem
        simp only [Finset.mem_insert, Finset.mem_singleton] at hmem
        rcases hmem with rfl | rfl
        · exact ⟨.inl ⟨0, hm⟩, Finset.mem_insert_self _ _,
            Finset.mem_image_of_mem _ (Finset.mem_univ _)⟩
        · exact ⟨.inr ⟨0, hm⟩, Finset.mem_insert_of_mem (Finset.mem_singleton_self _),
            Finset.mem_image_of_mem _ (Finset.mem_univ _)⟩
    simpa [Finset.card_pair] using hhit.hittingNum_le
  · obtain ⟨T, hT, hcard⟩ := G.exists_isMaxIndepHittingSet_card_eq_hittingNum
    obtain ⟨a, haT, haL⟩ := hT L hLmax
    obtain ⟨b, hbT, hbR⟩ := hT R hRmax
    have hab : a ≠ b := by
      rintro rfl
      simp only [L, R, Finset.mem_image, Finset.mem_univ, true_and] at haL hbR
      obtain ⟨x, hx⟩ := haL; obtain ⟨y, hy⟩ := hbR
      exact absurd (hx.trans hy.symm) (by simp)
    have hsub : ({a, b} : Finset (Fin m ⊕ Fin m)) ⊆ T := fun z hz ↦
      (Finset.mem_insert.mp hz).elim (· ▸ haT) (fun h ↦ Finset.mem_singleton.mp h ▸ hbT)
    rw [← hcard]
    simpa [Finset.card_pair hab] using Finset.card_le_card hsub

/-- Intended-domain non-vacuity witness: for every `m ≥ 2`, `completeBipartiteGraph (Fin m) (Fin m)`
is non-edgeless, non-complete, maximal triangle-free, induced-`C₆`-free, `2`-induced-matching-free,
has `2 * m` vertices, independence number `m = |V| / 2`, `2` maximum independent sets, and
hitting number `2`. -/
theorem completeBipartiteGraph_fin_self_witness {m : ℕ} (hm : 2 ≤ m) :
    let G := completeBipartiteGraph (Fin m) (Fin m)
    G ≠ ⊥ ∧ G ≠ ⊤ ∧ IsMaximalTriangleFree G ∧ G.IsInducedSubgraphFree (cycleGraph 6) ∧
    (∀ M : Finset (Sym2 (Fin m ⊕ Fin m)), M.card = 2 →
      ¬ G.IsInducedMatching (M : Set (Sym2 (Fin m ⊕ Fin m)))) ∧
    Fintype.card (Fin m ⊕ Fin m) = 2 * m ∧
    G.indepNum = m ∧ G.maxIndepCount = 2 ∧ G.hittingNum = 2 := by
  intro G
  have : Nonempty (Fin m) := ⟨⟨0, by omega⟩⟩
  have hne_bot : G ≠ ⊥ := fun h ↦ by
    have hadj : G.Adj (.inl ⟨0, by omega⟩) (.inr ⟨0, by omega⟩) := by simp [G]
    rw [h] at hadj; exact hadj
  have hne_top : G ≠ ⊤ := fun h ↦ by
    have hadj : (⊤ : SimpleGraph (Fin m ⊕ Fin m)).Adj
        (.inl ⟨0, by omega⟩) (.inl ⟨1, by omega⟩) := by simp
    rw [← h] at hadj; simp [G] at hadj
  refine ⟨hne_bot, hne_top, isMaximalTriangleFree_completeBipartiteGraph,
    isInducedSubgraphFree_completeBipartiteGraph_cycleGraph_six,
    fun M hcard hM ↦ not_exists_isInducedMatching_card_two_completeBipartiteGraph ⟨M, hcard, hM⟩,
    ?_, indepNum_completeBipartiteGraph_fin_self m,
    maxIndepCount_completeBipartiteGraph_fin_self (by omega),
    hittingNum_completeBipartiteGraph_fin_self (by omega)⟩
  rw [Fintype.card_sum, Fintype.card_fin]; omega

end Witnesses

end Papers.arxiv_2405_18264
