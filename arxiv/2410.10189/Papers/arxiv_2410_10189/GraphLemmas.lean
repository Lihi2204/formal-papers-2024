module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Nikolai Chukhin, Alexander S. Kulikov, Ivan
   Mihajlin, "Toward Better Depth Lower Bounds: Strong Composition of XOR and a Random
   Function", arXiv:2410.10189, https://arxiv.org/abs/2410.10189. Original paper copyright (c)
   2024 the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2410_10189.Defs
import CslibFrontier.Computability.Circuit.Boolean.Formula.ConstantFree
import CslibFrontier.Computability.Circuit.Boolean.Formula.Restriction
import CslibFrontier.Computability.Circuit.Boolean.KarchmerWigderson
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Data.Fintype.Pi
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.GCongr
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Graph, Projection, Formal Complexity Measure, and Rectangle Lemmas

Formalizes the technical lemmas from Sections 2.1, 2.2, 2.3, 2.4, and 2.5 of
`arXiv:2410.10189`:

* `khrapchenko_subadditive` (Lemma `lemma:khrapchekno_subadditive`): subadditivity of
  Khrapchenko's bipartite graph measure $\psi(G)$ under partitioning either part.
* `minimal_degree_balancing` (Lemma `lemma:minimal_degree_balancing`,
  `\eqref{eq:minimal_degree_balancing:mu}`, `\eqref{eq:minimal_degree_balancing:d_1}`):
  removing a low-degree vertex preserves or increases $\psi(G)$ and the part average degree.
* `sparse_projections_bound` (Lemma `lemma:sparse_projections_bound`): upper bound on the
  number of sparse projections of a large $\alpha$-bounded set of Boolean matrices.
* `formal_complexity_measure_le_formulaSize` (Wegener Lemma 8.1): every real-valued formal
  complexity measure lower-bounds constant-free De Morgan formula size.
* Rectangle formula size (`rectFormulaSize`) API: subadditivity, leaf normality, equivalence
  with KW protocol leaf count on nonempty rectangles, lower bound via `approxFormulaSize`,
  positivity and DNF upper bound on `approxFormulaSize`.
-/

public section

namespace Papers.arxiv_2410_10189

open Cslib Cslib.Circuits Cslib.Communication Finset

/-! ### Section 2.1: Bipartite graph lemmas -/

/-- **Lemma `lemma:khrapchekno_subadditive` (`inverse-andreev.tex:248-259`)**:
Subadditivity of Khrapchenko's bipartite graph measure `ψ(G)` under partitioning the left
part `A = A_L ⊔ A_R`. Holds for all partitions (including when `A_L` or `A_R` is empty). -/
theorem khrapchenko_subadditive {α β : Type*} [DecidableEq α] (G : BipartiteGraph α β)
    (A_L A_R : Finset α)
    (hdisj : Disjoint A_L A_R)
    (hunion : A_L ∪ A_R = G.left) :
    G.graphMeasure ≤
      (G.induce A_L G.right).graphMeasure + (G.induce A_R G.right).graphMeasure := by
  classical
  have hAL_sub : A_L ⊆ G.left := hunion ▸ subset_union_left
  have hAR_sub : A_R ⊆ G.left := hunion ▸ subset_union_right
  have hAL_eq : (G.induce A_L G.right).left = A_L := BipartiteGraph.induce_left_eq hAL_sub _
  have hAR_eq : (G.induce A_R G.right).left = A_R := BipartiteGraph.induce_left_eq hAR_sub _
  have hBR_L : (G.induce A_L G.right).right = G.right :=
    BipartiteGraph.induce_right_eq _ (Subset.refl _)
  have hBR_R : (G.induce A_R G.right).right = G.right :=
    BipartiteGraph.induce_right_eq _ (Subset.refl _)
  have hA_card : G.left.card = A_L.card + A_R.card := by
    rw [← hunion, card_union_of_disjoint hdisj]
  have hE_disj : Disjoint (G.induce A_L G.right).edges (G.induce A_R G.right).edges := by
    rw [Finset.disjoint_left]
    intro e h₁ h₂
    exact Finset.disjoint_left.1 hdisj
      (hAL_eq ▸ (G.induce A_L G.right).mem_left_of_mem_edges h₁)
      (hAR_eq ▸ (G.induce A_R G.right).mem_left_of_mem_edges h₂)
  have hE_union : (G.induce A_L G.right).edges ∪ (G.induce A_R G.right).edges = G.edges := by
    ext e
    simp only [mem_union, BipartiteGraph.mem_edges_induce]
    constructor
    · rintro (⟨he, _⟩ | ⟨he, _⟩) <;> exact he
    · intro he
      have h1 : e.1 ∈ A_L ∪ A_R := hunion.symm ▸ G.mem_left_of_mem_edges he
      have h2 : e.2 ∈ G.right := G.mem_right_of_mem_edges he
      rcases mem_union.1 h1 with hL | hR
      · exact Or.inl ⟨he, hL, h2⟩
      · exact Or.inr ⟨he, hR, h2⟩
  have hE_card : G.edges.card =
      (G.induce A_L G.right).edges.card + (G.induce A_R G.right).edges.card := by
    rw [← hE_union, card_union_of_disjoint hE_disj]
  simp only [BipartiteGraph.graphMeasure_eq_sq_div, hAL_eq, hAR_eq, hBR_L, hBR_R]
  set eL : ℝ := ((G.induce A_L G.right).edges.card : ℝ)
  set eR : ℝ := ((G.induce A_R G.right).edges.card : ℝ)
  set aL : ℝ := (A_L.card : ℝ)
  set aR : ℝ := (A_R.card : ℝ)
  set b : ℝ := (G.right.card : ℝ)
  have hE_cast : (G.edges.card : ℝ) = eL + eR := by simp only [eL, eR]; exact_mod_cast hE_card
  have hA_cast : (G.left.card : ℝ) = aL + aR := by simp only [aL, aR]; exact_mod_cast hA_card
  rw [hE_cast, hA_cast]
  rcases Nat.eq_zero_or_pos G.right.card with hb0 | hbpos
  · simp [b, hb0]
  have hb : 0 < b := Nat.cast_pos.2 hbpos
  rcases Nat.eq_zero_or_pos A_L.card with haL0 | haLpos
  · have hAL_empty : A_L = ∅ := card_eq_zero.1 haL0
    have heL0 : eL = 0 := by
      have : (G.induce A_L G.right).edges = ∅ := by
        ext e; simp [BipartiteGraph.mem_edges_induce, hAL_empty]
      simp [eL, this]
    simp [aL, haL0, heL0]
  rcases Nat.eq_zero_or_pos A_R.card with haR0 | haRpos
  · have hAR_empty : A_R = ∅ := card_eq_zero.1 haR0
    have heR0 : eR = 0 := by
      have : (G.induce A_R G.right).edges = ∅ := by
        ext e; simp [BipartiteGraph.mem_edges_induce, hAR_empty]
      simp [eR, this]
    simp [aR, haR0, heR0]
  have haL : 0 < aL := Nat.cast_pos.2 haLpos
  have haR : 0 < aR := Nat.cast_pos.2 haRpos
  have hden1 : 0 < (aL + aR) * b := by positivity
  have hden2 : 0 < aL * b := by positivity
  have hden3 : 0 < aR * b := by positivity
  rw [div_add_div _ _ hden2.ne' hden3.ne', div_le_div_iff₀ hden1 (mul_pos hden2 hden3)]
  have hsq : 0 ≤ b ^ 2 * (eR * aL - eL * aR) ^ 2 := by positivity
  nlinarith

/-- Symmetric version of `khrapchenko_subadditive` for partitioning the right part `B`. -/
theorem khrapchenko_subadditive_right {α β : Type*} [DecidableEq β] (G : BipartiteGraph α β)
    (B_L B_R : Finset β)
    (hdisj : Disjoint B_L B_R)
    (hunion : B_L ∪ B_R = G.right) :
    G.graphMeasure ≤
      (G.induce G.left B_L).graphMeasure + (G.induce G.left B_R).graphMeasure := by
  have h := khrapchenko_subadditive G.swap B_L B_R hdisj (by
    rw [BipartiteGraph.swap_left]; exact hunion)
  have hswap (B' : Finset β) :
      (G.swap.induce B' G.swap.right).graphMeasure = (G.induce G.left B').graphMeasure := by
    rw [BipartiteGraph.swap_right, ← BipartiteGraph.swap_induce, BipartiteGraph.swap_graphMeasure]
  rwa [BipartiteGraph.swap_graphMeasure, hswap B_L, hswap B_R] at h

/-- **Lemma `lemma:minimal_degree_balancing` (`inverse-andreev.tex:276-286`)**:
Deleting a left vertex `a ∈ A` with `deg(a) ≤ avgdeg(G, A) / 2` does not decrease `ψ(G)`
(`\eqref{eq:minimal_degree_balancing:mu}`) or `avgdeg(G, A)`
(`\eqref{eq:minimal_degree_balancing:d_1}`). -/
theorem minimal_degree_balancing {α β : Type*} [DecidableEq α] (G : BipartiteGraph α β)
    {a : α} (ha : a ∈ G.left)
    (hdeg : (G.degLeft a : ℝ) ≤ G.avgDegLeft / 2) :
    G.graphMeasure ≤ (G.induce (G.left.erase a) G.right).graphMeasure ∧
      G.avgDegLeft ≤ (G.induce (G.left.erase a) G.right).avgDegLeft := by
  classical
  set G' := G.induce (G.left.erase a) G.right
  have hA_sub : G.left.erase a ⊆ G.left := erase_subset a G.left
  have hA'_eq : G'.left = G.left.erase a := BipartiteGraph.induce_left_eq hA_sub _
  have hB'_eq : G'.right = G.right := BipartiteGraph.induce_right_eq _ (Subset.refl _)
  have hA_card : G'.left.card + 1 = G.left.card := by
    rw [hA'_eq, card_erase_add_one ha]
  have hE_card : G'.edges.card + G.degLeft a = G.edges.card :=
    BipartiteGraph.degLeft_erase_left a
  rcases Nat.eq_zero_or_pos G.edges.card with hE0 | hEpos
  · have hE'0 : G'.edges.card = 0 := by omega
    simp [BipartiteGraph.graphMeasure_eq_mul, BipartiteGraph.avgDegLeft_eq_div, hE0, hE'0]
  have hA_pos : 0 < G.left.card := card_pos.2 ⟨a, ha⟩
  have hA_ge2 : 2 ≤ G.left.card := by
    by_contra hlt
    have hA1 : G.left.card = 1 := by omega
    have hdeg_eq : G.degLeft a = G.edges.card := by
      have hsum := G.sum_degLeft_eq_card_edges
      have hsing : G.left = {a} := card_eq_one.1 hA1 |> fun ⟨x, hx⟩ => by
        have hax : a = x := mem_singleton.1 (hx ▸ ha)
        rwa [hax]
      simpa [hsing] using hsum
    rw [BipartiteGraph.avgDegLeft_eq_div, hA1, Nat.cast_one, div_one, hdeg_eq] at hdeg
    have hEposR : (0 : ℝ) < G.edges.card := Nat.cast_pos.2 hEpos
    linarith
  have hA'_pos : 0 < G'.left.card := by omega
  set E : ℝ := (G.edges.card : ℝ)
  set d : ℝ := (G.degLeft a : ℝ)
  set A : ℝ := (G.left.card : ℝ)
  set B : ℝ := (G.right.card : ℝ)
  have hE'_cast : (G'.edges.card : ℝ) = E - d := by
    have : (G'.edges.card : ℝ) + d = E := by simp only [d, E]; exact_mod_cast hE_card
    linarith
  have hA'_cast : (G'.left.card : ℝ) = A - 1 := by
    have : (G'.left.card : ℝ) + 1 = A := by simp only [A]; exact_mod_cast hA_card
    linarith
  have hA_R : 0 < A := Nat.cast_pos.2 hA_pos
  have hA'_R : 0 < A - 1 := by rw [← hA'_cast]; exact Nat.cast_pos.2 hA'_pos
  have hE_R : 0 < E := Nat.cast_pos.2 hEpos
  have hd_bound : 2 * d * A ≤ E := by
    rw [BipartiteGraph.avgDegLeft_eq_div] at hdeg
    have h1 : d * (2 * A) ≤ E := by
      have h2A : (0 : ℝ) < 2 * A := by positivity
      have := mul_le_mul_of_nonneg_right hdeg h2A.le
      have hsimp : E / A / 2 * (2 * A) = E := by field_simp [hA_R.ne']
      linarith
    linarith
  have havg : G.avgDegLeft ≤ G'.avgDegLeft := by
    rw [BipartiteGraph.avgDegLeft_eq_div, BipartiteGraph.avgDegLeft_eq_div, hE'_cast, hA'_cast,
      div_le_div_iff₀ hA_R hA'_R]
    nlinarith [show (0 : ℝ) ≤ d from Nat.cast_nonneg _]
  refine ⟨?_, havg⟩
  rcases Nat.eq_zero_or_pos G.right.card with hB0 | hBpos
  · simp [BipartiteGraph.graphMeasure_eq_sq_div, hB'_eq, hB0]
  have hB_R : 0 < B := Nat.cast_pos.2 hBpos
  rw [BipartiteGraph.graphMeasure_eq_sq_div, BipartiteGraph.graphMeasure_eq_sq_div,
    hE'_cast, hA'_cast, hB'_eq]
  change E ^ 2 / (A * B) ≤ (E - d) ^ 2 / ((A - 1) * B)
  rw [div_le_div_iff₀ (mul_pos hA_R hB_R) (mul_pos hA'_R hB_R)]
  have hsq : 0 ≤ d ^ 2 * A := by positivity
  have hnum : E ^ 2 * (A - 1) ≤ (E - d) ^ 2 * A := by
    nlinarith [mul_nonneg hE_R.le (sub_nonneg.2 hd_bound), hsq]
  nlinarith [mul_le_mul_of_nonneg_right hnum hB_R.le]

/-- Symmetric version of `minimal_degree_balancing` for deleting a low-degree right vertex. -/
theorem minimal_degree_balancing_right {α β : Type*} [DecidableEq β] (G : BipartiteGraph α β)
    {b : β} (hb : b ∈ G.right)
    (hdeg : (G.degRight b : ℝ) ≤ G.avgDegRight / 2) :
    G.graphMeasure ≤ (G.induce G.left (G.right.erase b)).graphMeasure ∧
      G.avgDegRight ≤ (G.induce G.left (G.right.erase b)).avgDegRight := by
  have h := minimal_degree_balancing G.swap (a := b) (by rwa [BipartiteGraph.swap_left]) (by
    rwa [BipartiteGraph.swap_degLeft, BipartiteGraph.swap_avgDegLeft])
  have hswap : G.swap.induce (G.swap.left.erase b) G.swap.right =
      (G.induce G.left (G.right.erase b)).swap := by
    rw [BipartiteGraph.swap_left, BipartiteGraph.swap_right, ← BipartiteGraph.swap_induce]
  rwa [hswap, BipartiteGraph.swap_graphMeasure, BipartiteGraph.swap_graphMeasure,
    BipartiteGraph.swap_avgDegLeft, BipartiteGraph.swap_avgDegLeft] at h

/-! ### Section 2.2: Sparse projections bound -/

/-- A subset `S` of `Fin m → β` has cardinality at most `∏ i, |rowProj i S|`. -/
theorem card_le_prod_card_rowProj {m : ℕ} {β : Type*} (S : Finset (Fin m → β)) :
    S.card ≤ ∏ i : Fin m, (rowProj i S).card := by
  classical
  have hsub : S ⊆ Fintype.piFinset fun i => rowProj i S := by
    intro X hX
    rw [Fintype.mem_piFinset]
    intro i
    exact mem_rowProj.2 ⟨X, hX, rfl⟩
  exact (card_le_card hsub).trans_eq (Fintype.card_piFinset _)

/-- **Lemma `lemma:sparse_projections_bound` (`inverse-andreev.tex:344-360`)** (real-`k`
generalization): if `S ⊆ (Fin m → β)` is `α`-bounded with `3 / 8 < α ≤ 1 / 2` and
`|S| ≥ α^m * m^m / 2^k` (`k ≥ 0`), then the number of sparse projections of `S` is at most
`k / log₂ (8 * α / 3)`. -/
theorem sparse_projections_bound_real {m : ℕ} {β : Type*} {α k : ℝ}
    (hα_lo : (3 / 8 : ℝ) < α) (hk : 0 ≤ k)
    (S : Finset (Fin m → β))
    (hbdd : IsAlphaBounded α S)
    (hcard : α ^ m * (m : ℝ) ^ m / (2 : ℝ) ^ k ≤ (S.card : ℝ)) :
    (sparseProjCount S : ℝ) ≤ k / Real.logb 2 (8 * α / 3) := by
  classical
  rw [sparseProjCount_eq_card]
  set sparse := univ.filter fun i : Fin m => IsSparseProj S i
  set t := sparse.card
  have hratio_gt1 : (1 : ℝ) < 8 * α / 3 := by linarith
  have hlog_pos : 0 < Real.logb 2 (8 * α / 3) :=
    Real.logb_pos (by norm_num) hratio_gt1
  rcases Nat.eq_zero_or_pos t with ht0 | ht_pos
  · rw [ht0, Nat.cast_zero]
    exact div_nonneg hk hlog_pos.le
  have hm_pos : 0 < m := by
    obtain ⟨i, _⟩ := card_pos.1 ht_pos
    exact i.pos
  have hα_pos : 0 < α := by linarith
  have hm_R : (0 : ℝ) < m := Nat.cast_pos.2 hm_pos
  have hαm_pos : 0 < α * m := mul_pos hα_pos hm_R
  have hprod_le : (S.card : ℝ) ≤ ∏ i : Fin m, ((rowProj i S).card : ℝ) := by
    exact_mod_cast card_le_prod_card_rowProj S
  set f : Fin m → ℝ := fun i => ((rowProj i S).card : ℝ) / (α * m)
  have hf_nonneg : ∀ i, 0 ≤ f i := fun i => div_nonneg (Nat.cast_nonneg _) hαm_pos.le
  have hf_le_one : ∀ i, f i ≤ 1 := fun i => (div_le_one hαm_pos).2 (hbdd i)
  have hf_sparse : ∀ i ∈ sparse, f i < 3 / (8 * α) := by
    intro i hi
    have hsp : ((rowProj i S).card : ℝ) < (3 / 8 : ℝ) * m := (mem_filter.1 hi).2
    rw [show f i = ((rowProj i S).card : ℝ) / (α * m) from rfl, div_lt_iff₀ hαm_pos]
    have : 3 / (8 * α) * (α * m) = (3 / 8 : ℝ) * m := by field_simp [hα_pos.ne']
    linarith
  have hprod_eq : ∏ i : Fin m, ((rowProj i S).card : ℝ) = (α * m) ^ m * ∏ i : Fin m, f i := by
    have hrow : ∀ i : Fin m, ((rowProj i S).card : ℝ) = (α * m) * f i := fun i => by
      simp [f, mul_div_cancel₀ _ hαm_pos.ne']
    calc ∏ i : Fin m, ((rowProj i S).card : ℝ)
        = ∏ i : Fin m, ((α * m) * f i) := prod_congr rfl fun i _ => hrow i
      _ = (∏ _i : Fin m, (α * m)) * ∏ i : Fin m, f i := prod_mul_distrib
      _ = (α * m) ^ m * ∏ i : Fin m, f i := by rw [prod_const, card_univ, Fintype.card_fin]
  have hprod_split :
      ∏ i : Fin m, f i = (∏ i ∈ sparse, f i) * ∏ i ∈ sparseᶜ, f i := by
    rw [← prod_union disjoint_compl_right, union_compl]
  have hprod_compl : ∏ i ∈ sparseᶜ, f i ≤ 1 := by
    refine Finset.induction_on sparseᶜ (by simp) fun a s ha ih => ?_
    rw [prod_insert ha]
    have h0 : 0 ≤ ∏ i ∈ s, f i := prod_nonneg fun i _ => hf_nonneg i
    nlinarith [hf_nonneg a, hf_le_one a]
  have hprod_sparse : ∏ i ∈ sparse, f i < (3 / (8 * α)) ^ t := by
    have hgen : ∀ s : Finset (Fin m), s.Nonempty → (∀ i ∈ s, f i < 3 / (8 * α)) →
        ∏ i ∈ s, f i < (3 / (8 * α)) ^ s.card := by
      intro s
      refine Finset.induction_on s (by simp) fun a s ha ih _ hlt => ?_
      rw [prod_insert ha, card_insert_of_notMem ha, pow_succ']
      have ha_lt : f a < 3 / (8 * α) := hlt a (mem_insert_self a s)
      rcases s.eq_empty_or_nonempty with rfl | hsne
      · simpa using ha_lt
      · have hs_lt := ih hsne fun i hi => hlt i (mem_insert_of_mem hi)
        have h0 : 0 ≤ ∏ i ∈ s, f i := prod_nonneg fun i _ => hf_nonneg i
        calc f a * ∏ i ∈ s, f i ≤ (3 / (8 * α)) * ∏ i ∈ s, f i :=
              mul_le_mul_of_nonneg_right ha_lt.le h0
          _ < (3 / (8 * α)) * (3 / (8 * α)) ^ s.card :=
              mul_lt_mul_of_pos_left hs_lt (by positivity)
    exact hgen sparse (card_pos.1 ht_pos) hf_sparse
  have hpow_le : (2 : ℝ) ^ (-k) < (3 / (8 * α)) ^ t := by
    have h1 : (α * m) ^ m * (2 : ℝ) ^ (-k) ≤ (α * m) ^ m * ∏ i : Fin m, f i := by
      rw [← hprod_eq, Real.rpow_neg (by norm_num : (0 : ℝ) ≤ 2), ← div_eq_mul_inv, mul_pow]
      exact hcard.trans hprod_le
    have h2 : (2 : ℝ) ^ (-k) ≤ ∏ i : Fin m, f i :=
      le_of_mul_le_mul_left h1 (pow_pos hαm_pos m)
    have h3 : ∏ i : Fin m, f i ≤ ∏ i ∈ sparse, f i := by
      rw [hprod_split]
      exact mul_le_of_le_one_right (prod_nonneg fun i _ => hf_nonneg i) hprod_compl
    exact (h2.trans h3).trans_lt hprod_sparse
  have hpow_flip : (8 * α / 3) ^ t < (2 : ℝ) ^ k := by
    have hpos1 : 0 < (3 / (8 * α)) ^ t := by positivity
    have hpos2 : 0 < (2 : ℝ) ^ (-k) := Real.rpow_pos_of_pos (by norm_num) _
    have hinv := inv_strictAnti₀ hpos2 hpow_le
    rw [← Real.rpow_neg (by norm_num : (0 : ℝ) ≤ 2), neg_neg, ← inv_pow] at hinv
    have hinv_eq : (3 / (8 * α))⁻¹ = 8 * α / 3 := by field_simp [hα_pos.ne']
    rwa [hinv_eq] at hinv
  have hlog_lt : (t : ℝ) * Real.logb 2 (8 * α / 3) < k := by
    have hlt := Real.logb_lt_logb (by norm_num : (1 : ℝ) < 2)
      (pow_pos (by positivity : (0 : ℝ) < 8 * α / 3) t) hpow_flip
    rw [Real.logb_pow, Real.logb_rpow (by norm_num) (by norm_num)] at hlt
    exact hlt
  exact ((le_div_iff₀ hlog_pos).2 hlog_lt.le)

/-- **Lemma `lemma:sparse_projections_bound` (`inverse-andreev.tex:344-360`)** stated for
`k : ℕ` and `α ∈ (3 / 8, 1 / 2]` on `m × r` Boolean matrices. -/
theorem sparse_projections_bound {m r : ℕ} {k : ℕ} {α : ℝ}
    (hα_lo : (3 / 8 : ℝ) < α) (_hα_hi : α ≤ 1 / 2)
    (S : Finset (Fin m → BitString r))
    (hbdd : IsAlphaBounded α S)
    (hcard : α ^ m * (m : ℝ) ^ m / (2 : ℝ) ^ k ≤ (S.card : ℝ)) :
    (sparseProjCount S : ℝ) ≤ (k : ℝ) / Real.logb 2 (8 * α / 3) := by
  have hcard' : α ^ m * (m : ℝ) ^ m / (2 : ℝ) ^ (k : ℝ) ≤ (S.card : ℝ) := by
    simpa [Real.rpow_natCast] using hcard
  exact sparse_projections_bound_real hα_lo (Nat.cast_nonneg k) S hbdd hcard'

/-- Numerical constant used in `lemma:degree_changes`: `1 / log₂ (8 * 0.49 / 3) < 3`. -/
theorem inv_logb_49_lt_three : 1 / Real.logb 2 (8 * (49 / 100 : ℝ) / 3) < 3 := by
  have hval : (8 * (49 / 100 : ℝ) / 3) = 98 / 75 := by norm_num
  rw [hval]
  have hpos : 0 < Real.logb 2 (98 / 75 : ℝ) := Real.logb_pos (by norm_num) (by norm_num)
  rw [div_lt_iff₀ hpos]
  have hpow : (2 : ℝ) < (98 / 75 : ℝ) ^ (3 : ℕ) := by norm_num
  have hlog := Real.logb_lt_logb (by norm_num : (1 : ℝ) < 2) (by norm_num : (0 : ℝ) < 2) hpow
  rw [Real.logb_self_eq_one (by norm_num), Real.logb_pow] at hlog
  linarith

/-! ### Section 2.5: Formal complexity measures (Wegener Lemma 8.1) -/

/-- Both polarities of a constant-free De Morgan formula are bounded by its leaf size under
any real-valued formal complexity measure. -/
theorem RealFormalComplexityMeasure.eval_le_leafSize {n : ℕ}
    (μ : RealFormalComplexityMeasure n) (F : Formula Boolean.signature n)
    (hF : F.IsConstantFree) :
    μ.measure (F.eval Boolean.interpretation) ≤ (F.leafSize : ℝ) ∧
      μ.measure (fun x => !(F.eval Boolean.interpretation x)) ≤ (F.leafSize : ℝ) := by
  induction F with
  | input i =>
    have hev : (Formula.input i).eval Boolean.interpretation = fun x => x i :=
      funext fun x => Formula.eval_input _ _ _
    simpa only [hev, Formula.leafSize_input, Nat.cast_one] using
      And.intro (μ.input_le i) (μ.not_input_le i)
  | gate op args ih =>
    cases op with
    | const c => exact hF.elim
    | not =>
      obtain ⟨hp, hn⟩ := ih 0 hF
      simpa [Formula.eval, Boolean.interpretation, Formula.leafSize, Fin.sum_univ_one] using
        And.intro hn hp
    | and | or =>
      have hp := add_le_add (ih 0 hF.1).1 (ih 1 hF.2).1
      have hn := add_le_add (ih 0 hF.1).2 (ih 1 hF.2).2
      simp only [Formula.eval, Boolean.interpretation, Formula.leafSize, Fin.sum_univ_two,
        Nat.cast_add, Bool.not_and, Bool.not_or]
      first
      | exact ⟨(μ.and_le _ _).trans hp, (μ.or_le _ _).trans hn⟩
      | exact ⟨(μ.or_le _ _).trans hp, (μ.and_le _ _).trans hn⟩

/-- **Wegener Lemma 8.1 (`inverse-andreev.tex:517-519`)**: for any formal complexity measure
`μ` and any constant-free formula `F` computing `f`, `μ(f) ≤ L(F)`. -/
theorem formal_complexity_measure_le_leafSize {n : ℕ}
    (μ : RealFormalComplexityMeasure n) {f : BooleanFunction n}
    {F : Formula Boolean.signature n} (hF : F.IsConstantFree)
    (hf : F.Computes Boolean.interpretation f) :
    μ.measure f ≤ (F.leafSize : ℝ) :=
  (funext hf : F.eval Boolean.interpretation = f) ▸ (μ.eval_le_leafSize F hF).1

/-- Every Boolean function on `n ≥ 1` variables has a constant-free NNF De Morgan formula. -/
theorem exists_constantFree_isNNF_computes {n : ℕ} (hn : 0 < n) (f : BooleanFunction n) :
    ∃ F : Formula Boolean.signature n,
      F.IsConstantFree ∧ F.IsNNF ∧ F.Computes Boolean.interpretation f := by
  obtain ⟨F₀, hF₀⟩ := Formula.exists_computes f
  obtain ⟨G, hcf, hnnf, heval, -⟩ := Formula.exists_constantFree_isNNF_leafSize_le hn F₀
  exact ⟨G, hcf, hnnf, fun x => (heval x).trans (hF₀ x)⟩

/-- **Wegener Lemma 8.1 (`inverse-andreev.tex:517-519`)**: for any real-valued formal
complexity measure `μ` and any `f ∈ B_n` (`n ≥ 1`), `μ(f) ≤ L(f)`. -/
theorem formal_complexity_measure_le_formulaSize {n : ℕ} (hn : 0 < n)
    (μ : RealFormalComplexityMeasure n) (f : BooleanFunction n) :
    μ.measure f ≤ (deMorganFormulaSize f : ℝ) := by
  obtain ⟨F₀, hcf₀, hnnf₀, hf₀⟩ := exists_constantFree_isNNF_computes hn f
  have hmem := Nat.sInf_mem (s := {L | ∃ F : Formula Boolean.signature n,
    F.IsConstantFree ∧ F.IsNNF ∧ F.Computes Boolean.interpretation f ∧ F.leafSize = L})
    ⟨F₀.leafSize, F₀, hcf₀, hnnf₀, hf₀, rfl⟩
  rcases hmem with ⟨F, hcf, -, hf, hL⟩
  rw [deMorganFormulaSize_eq_sInf, ← hL]
  exact formal_complexity_measure_le_leafSize μ hcf hf

/-! ### Rectangle formula size and approximate formula size API -/

theorem rectFormulaSize_le {r : ℕ} {A B : Set (BitString r)}
    {F : Formula Boolean.signature r} (hF : FormulaSeparates F A B) :
    rectFormulaSize A B ≤ F.leafSize := by
  rw [rectFormulaSize_eq_sInf]
  exact Nat.sInf_le ⟨F, hF, rfl⟩

/-- Every disjoint rectangle `A × B` is separated by some De Morgan formula (e.g., the
indicator of `A`). -/
theorem exists_formulaSeparates_of_disjoint {r : ℕ} {A B : Set (BitString r)}
    (hdisj : Disjoint A B) :
    ∃ F : Formula Boolean.signature r, FormulaSeparates F A B := by
  classical
  let g : BooleanFunction r := fun x => decide (x ∈ A)
  obtain ⟨F, hF⟩ := Formula.exists_computes g
  refine ⟨F, fun a ha => ?_, fun b hb => ?_⟩
  · simpa [g, ha] using hF a
  · have hbA : b ∉ A := Set.disjoint_right.1 hdisj hb
    simpa [g, hbA] using hF b

/-- Attainment of `rectFormulaSize` on disjoint rectangles. -/
theorem exists_formulaSeparates_leafSize_eq {r : ℕ} {A B : Set (BitString r)}
    (hdisj : Disjoint A B) :
    ∃ F : Formula Boolean.signature r, FormulaSeparates F A B ∧
      F.leafSize = rectFormulaSize A B := by
  obtain ⟨F₀, hF₀⟩ := exists_formulaSeparates_of_disjoint hdisj
  rw [rectFormulaSize_eq_sInf]
  exact Nat.sInf_mem
    (s := {L | ∃ F : Formula Boolean.signature r, FormulaSeparates F A B ∧ F.leafSize = L})
    ⟨F₀.leafSize, F₀, hF₀, rfl⟩

theorem rectFormulaSize_eq_zero_of_empty_left {r : ℕ} (B : Set (BitString r)) :
    rectFormulaSize (∅ : Set (BitString r)) B = 0 :=
  Nat.le_zero.1 (rectFormulaSize_le (F := Formula.const false) ⟨by simp, fun _ _ => rfl⟩)

theorem rectFormulaSize_eq_zero_of_empty_right {r : ℕ} (A : Set (BitString r)) :
    rectFormulaSize A (∅ : Set (BitString r)) = 0 :=
  Nat.le_zero.1 (rectFormulaSize_le (F := Formula.const true) ⟨fun _ _ => rfl, by simp⟩)

/-- Subadditivity of `rectFormulaSize` under union on Alice's side. -/
theorem rectFormulaSize_union_left {r : ℕ} {A₁ A₂ B : Set (BitString r)}
    (h₁ : Disjoint A₁ B) (h₂ : Disjoint A₂ B) :
    rectFormulaSize (A₁ ∪ A₂) B ≤ rectFormulaSize A₁ B + rectFormulaSize A₂ B := by
  obtain ⟨F₁, hF₁, hL₁⟩ := exists_formulaSeparates_leafSize_eq h₁
  obtain ⟨F₂, hF₂, hL₂⟩ := exists_formulaSeparates_leafSize_eq h₂
  have hsep : FormulaSeparates (F₁.or F₂) (A₁ ∪ A₂) B := by
    refine ⟨?_, fun b hb => by simp [hF₁.2 b hb, hF₂.2 b hb]⟩
    rintro a (ha | ha)
    · simp [hF₁.1 a ha]
    · simp [hF₂.1 a ha]
  calc rectFormulaSize (A₁ ∪ A₂) B ≤ (F₁.or F₂).leafSize := rectFormulaSize_le hsep
    _ = F₁.leafSize + F₂.leafSize := Formula.leafSize_or F₁ F₂
    _ = rectFormulaSize A₁ B + rectFormulaSize A₂ B := by rw [hL₁, hL₂]

/-- Subadditivity of `rectFormulaSize` under union on Bob's side. -/
theorem rectFormulaSize_union_right {r : ℕ} {A B₁ B₂ : Set (BitString r)}
    (h₁ : Disjoint A B₁) (h₂ : Disjoint A B₂) :
    rectFormulaSize A (B₁ ∪ B₂) ≤ rectFormulaSize A B₁ + rectFormulaSize A B₂ := by
  obtain ⟨F₁, hF₁, hL₁⟩ := exists_formulaSeparates_leafSize_eq h₁
  obtain ⟨F₂, hF₂, hL₂⟩ := exists_formulaSeparates_leafSize_eq h₂
  have hsep : FormulaSeparates (F₁.and F₂) A (B₁ ∪ B₂) := by
    refine ⟨fun a ha => by simp [hF₁.1 a ha, hF₂.1 a ha], ?_⟩
    rintro b (hb | hb)
    · simp [hF₁.2 b hb]
    · simp [hF₂.2 b hb]
  calc rectFormulaSize A (B₁ ∪ B₂) ≤ (F₁.and F₂).leafSize := rectFormulaSize_le hsep
    _ = F₁.leafSize + F₂.leafSize := Formula.leafSize_and F₁ F₂
    _ = rectFormulaSize A B₁ + rectFormulaSize A B₂ := by rw [hL₁, hL₂]

/-- If every `a ∈ A` and `b ∈ B` differ at a fixed coordinate `j`, then
`rectFormulaSize A B ≤ 1`. -/
theorem rectFormulaSize_le_one_of_differsAt {r : ℕ} {A B : Set (BitString r)} {j : Fin r}
    (hdiff : ∀ a ∈ A, ∀ b ∈ B, a j ≠ b j) :
    rectFormulaSize A B ≤ 1 := by
  by_cases hA : A = ∅
  · simp [hA, rectFormulaSize_eq_zero_of_empty_left]
  by_cases hB : B = ∅
  · simp [hB, rectFormulaSize_eq_zero_of_empty_right]
  obtain ⟨a₀, ha₀⟩ := Set.nonempty_iff_ne_empty.2 hA
  obtain ⟨b₀, hb₀⟩ := Set.nonempty_iff_ne_empty.2 hB
  cases ha₀j : a₀ j with
  | true =>
    have hb₀j : b₀ j = false := by
      have h := hdiff a₀ ha₀ b₀ hb₀; rw [ha₀j] at h; cases hb : b₀ j <;> simp_all
    refine (rectFormulaSize_le (F := Formula.input j) ⟨fun a ha => ?_, fun b hb => ?_⟩).trans_eq
      (Formula.leafSize_input j)
    · have h := hdiff a ha b₀ hb₀; rw [hb₀j] at h; cases ha' : a j <;> simp_all
    · have h := hdiff a₀ ha₀ b hb; rw [ha₀j] at h; cases hb' : b j <;> simp_all
  | false =>
    have hb₀j : b₀ j = true := by
      have h := hdiff a₀ ha₀ b₀ hb₀; rw [ha₀j] at h; cases hb : b₀ j <;> simp_all
    refine (rectFormulaSize_le (F := (Formula.input j).not) ⟨fun a ha => ?_, fun b hb => ?_⟩).trans
      (by simp)
    · have h := hdiff a ha b₀ hb₀
      rw [hb₀j] at h
      simp only [Formula.eval_not, Formula.eval_input, Bool.not_eq_true']
      cases ha' : a j <;> simp_all
    · have h := hdiff a₀ ha₀ b hb
      rw [ha₀j] at h
      simp only [Formula.eval_not, Formula.eval_input, Bool.not_eq_false']
      cases hb' : b j <;> simp_all

/-- The KW formula of a protocol has leaf size at most the protocol's leaf count. -/
private theorem leafSize_kwFormula_le {r : ℕ} (p : KWProtocol (Fin r))
    (A B : Set (BitString r)) :
    (p.kwFormula A B).leafSize ≤ p.leafCount := by
  induction p generalizing A B with
  | output i =>
    simp only [Protocol.kwFormula, Protocol.leafCount_output]
    split_ifs <;> simp
  | alice send p₀ p₁ ih₀ ih₁ =>
    rw [Protocol.kwFormula, Formula.leafSize_or, Protocol.leafCount_alice]
    exact Nat.add_le_add (ih₀ _ _) (ih₁ _ _)
  | bob send p₀ p₁ ih₀ ih₁ =>
    rw [Protocol.kwFormula, Formula.leafSize_and, Protocol.leafCount_bob]
    exact Nat.add_le_add (ih₀ _ _) (ih₁ _ _)

/-- A simplified formula's KW protocol has leaf count equal to the formula's leaf size. -/
private theorem leafCount_kwProtocol_of_isSimplified {r : ℕ} [NeZero r]
    {F : Formula Boolean.signature r} (hF : F.IsSimplified) (onAlice : Bool) :
    (F.kwProtocol onAlice).leafCount = F.leafSize := by
  induction hF generalizing onAlice with
  | input i => rfl
  | not_input i => simp [Formula.kwProtocol, Formula.not]
  | and h₁ h₂ ih₁ ih₂ =>
    cases onAlice <;> simp [Formula.kwProtocol, Formula.and, ih₁, ih₂]
  | or h₁ h₂ ih₁ ih₂ =>
    cases onAlice <;> simp [Formula.kwProtocol, Formula.or, ih₁, ih₂, Nat.add_comm]
  | not_and h₁ h₂ ih₁ ih₂ =>
    cases onAlice <;> simp [Formula.kwProtocol, Formula.not, Formula.and, ih₁, ih₂]
  | not_or h₁ h₂ ih₁ ih₂ =>
    cases onAlice <;> simp [Formula.kwProtocol, Formula.not, Formula.or, ih₁, ih₂, Nat.add_comm]

/-- **Equivalence between rectangle formula size and KW protocol leaf count** (Section 2.4):
for nonempty disjoint `A, B ⊆ {0,1}^r`, `rectFormulaSize A B` equals the minimum number of
leaves in a KW protocol separating `A × B`. -/
theorem rectFormulaSize_eq_min_kwProtocol_leafCount {r : ℕ} [NeZero r]
    {A B : Set (BitString r)} (hA : A.Nonempty) (hB : B.Nonempty) (hdisj : Disjoint A B) :
    rectFormulaSize A B =
      sInf {L | ∃ p : KWProtocol (Fin r), p.Solves DiffersAt A B ∧ p.leafCount = L} := by
  obtain ⟨F, hF, hFL⟩ := exists_formulaSeparates_leafSize_eq hdisj
  let F' := F.restrict BitString.PartialAssignment.empty
  have hF'_eval : ∀ x, F'.eval Boolean.interpretation x = F.eval Boolean.interpretation x := by
    intro x; simp [F']
  have hF'_sep : FormulaSeparates F' A B :=
    ⟨fun a ha => (hF'_eval a).trans (hF.1 a ha), fun b hb => (hF'_eval b).trans (hF.2 b hb)⟩
  have hF'_leaf : F'.leafSize ≤ F.leafSize := by
    simpa only [F', BitString.PartialAssignment.free_empty, Formula.leafSizeIn_univ] using
      Formula.leafSize_restrict_le BitString.PartialAssignment.empty F
  have hF'_simp : F'.IsSimplified := by
    rcases Formula.restrict_eq_const_or_isSimplified BitString.PartialAssignment.empty F with
      ⟨c, hc⟩ | hs
    · obtain ⟨a, ha⟩ := hA
      obtain ⟨b, hb⟩ := hB
      have ha' := hF'_sep.1 a ha
      have hb' := hF'_sep.2 b hb
      rw [show F' = Formula.const c from hc, Formula.eval_const] at ha' hb'
      exact Bool.noConfusion (ha'.symm.trans hb')
    · exact hs
  have hp_solves : (F'.kwProtocol true).Solves DiffersAt A B := fun a ha b hb =>
    F'.differsAt_run_kwProtocol true (hF'_sep.1 a ha) (hF'_sep.2 b hb)
  have hnonempty :
      ({L | ∃ p : KWProtocol (Fin r), p.Solves DiffersAt A B ∧ p.leafCount = L}).Nonempty :=
    ⟨(F'.kwProtocol true).leafCount, F'.kwProtocol true, hp_solves, rfl⟩
  refine le_antisymm ?_ ?_
  · obtain ⟨p, hp, hpL⟩ := Nat.sInf_mem hnonempty
    rw [← hpL]
    have hsep : FormulaSeparates (p.kwFormula A B) A B :=
      ⟨fun a ha => Protocol.eval_kwFormula_of_mem_left hp ha,
        fun b hb => Protocol.eval_kwFormula_of_mem_right hp hb⟩
    exact (rectFormulaSize_le hsep).trans (leafSize_kwFormula_le p A B)
  · calc sInf {L | ∃ p : KWProtocol (Fin r), p.Solves DiffersAt A B ∧ p.leafCount = L}
        ≤ (F'.kwProtocol true).leafCount := Nat.sInf_le ⟨F'.kwProtocol true, hp_solves, rfl⟩
      _ = F'.leafSize := leafCount_kwProtocol_of_isSimplified hF'_simp true
      _ ≤ F.leafSize := hF'_leaf
      _ = rectFormulaSize A B := hFL

/-! ### Approximate formula size `L_{3/4}(f)` properties -/

theorem approxFormulaSize_le {r : ℕ} {q : ℝ} {f : BooleanFunction r}
    {F : Formula Boolean.signature r} (hF : Approximates q F f) :
    approxFormulaSize q f ≤ F.leafSize := by
  rw [approxFormulaSize_eq_sInf]
  exact Nat.sInf_le ⟨F, hF, rfl⟩

/-- Every Boolean function `f` is `q`-approximated by itself for all `q ≤ 1`, hence
`approxFormulaSize q f` is attained. -/
theorem exists_approximates_leafSize_eq {r : ℕ} {q : ℝ} (hq : q ≤ 1)
    (f : BooleanFunction r) :
    ∃ F : Formula Boolean.signature r, Approximates q F f ∧
      F.leafSize = approxFormulaSize q f := by
  obtain ⟨F₀, hF₀⟩ := Formula.exists_computes f
  have happrox : Approximates q F₀ f := by
    rw [approximates_iff]
    have hfilt : (univ.filter fun x => F₀.eval Boolean.interpretation x = f x) = univ := by
      ext x; simp [hF₀ x]
    rw [hfilt, card_univ, Fintype.card_fun, Fintype.card_fin, Fintype.card_bool]
    push_cast
    nlinarith [show (0 : ℝ) ≤ (2 : ℝ) ^ r by positivity]
  rw [approxFormulaSize_eq_sInf]
  exact Nat.sInf_mem
    (s := {L | ∃ F : Formula Boolean.signature r, Approximates q F f ∧ F.leafSize = L})
    ⟨F₀.leafSize, F₀, happrox, rfl⟩

/-- If `A ⊆ f⁻¹(b)`, `B ⊆ f⁻¹(!b)` and `|A| + |B| ≥ q * 2^r`, then any formula separating
`A × B` (or its negation) `q`-approximates `f`, so `approxFormulaSize q f ≤ rectFormulaSize A B`. -/
theorem approxFormulaSize_le_rectFormulaSize {r : ℕ} {q : ℝ} {f : BooleanFunction r}
    {A B : Finset (BitString r)} {b : Bool}
    (hA : ∀ a ∈ A, f a = b) (hB : ∀ c ∈ B, f c = !b)
    (hcard : q * (2 ^ r : ℝ) ≤ (A.card : ℝ) + (B.card : ℝ)) :
    approxFormulaSize q f ≤ rectFormulaSize (A : Set (BitString r)) (B : Set (BitString r)) := by
  classical
  have hdisj_fin : Disjoint A B := by
    rw [Finset.disjoint_left]
    intro x hxA hxB
    have h1 := hA x hxA
    have h2 := hB x hxB
    rw [h1] at h2
    cases b <;> simp at h2
  have hdisj : Disjoint (A : Set (BitString r)) (B : Set (BitString r)) :=
    Finset.disjoint_coe.2 hdisj_fin
  obtain ⟨F, hF, hFL⟩ := exists_formulaSeparates_leafSize_eq hdisj
  let G : Formula Boolean.signature r := if b then F else F.not
  have hG_leaf : G.leafSize = F.leafSize := by
    cases b <;> simp [G]
  have hG_approx : Approximates q G f := by
    rw [approximates_iff]
    have hsub : A ∪ B ⊆ univ.filter fun x => G.eval Boolean.interpretation x = f x := by
      intro x hx
      rw [mem_filter]
      refine ⟨mem_univ x, ?_⟩
      rcases mem_union.1 hx with hxA | hxB
      · have := hF.1 x hxA
        have := hA x hxA
        cases b <;> simp_all [G]
      · have := hF.2 x hxB
        have := hB x hxB
        cases b <;> simp_all [G]
    have hle : (A.card : ℝ) + (B.card : ℝ) ≤
        ((univ.filter fun x => G.eval Boolean.interpretation x = f x).card : ℝ) := by
      have := (card_union_of_disjoint hdisj_fin).symm.trans_le (card_le_card hsub)
      exact_mod_cast this
    exact hcard.trans hle
  calc approxFormulaSize q f ≤ G.leafSize := approxFormulaSize_le hG_approx
    _ = F.leafSize := hG_leaf
    _ = rectFormulaSize (A : Set (BitString r)) (B : Set (BitString r)) := hFL

/-- Any `0.49`-balanced Boolean function cannot be `(3 / 4)`-approximated by a constant
formula, so `1 ≤ approxFormulaSize (3 / 4) f`. -/
theorem one_le_approxFormulaSize_of_alphaBalanced {r : ℕ} {f : BooleanFunction r}
    (hf : IsAlphaBalanced (49 / 100) f) :
    1 ≤ approxFormulaSize (3 / 4) f := by
  obtain ⟨F, hF, hFL⟩ := exists_approximates_leafSize_eq (q := 3 / 4) (by norm_num) f
  rw [← hFL]
  by_contra h0
  have hleaf0 : F.leafSize = 0 := by omega
  let c : Bool := F.eval Boolean.interpretation fun _ => false
  have hconst : ∀ x, F.eval Boolean.interpretation x = c := fun x =>
    Formula.eval_eq_of_leafSize_eq_zero hleaf0 Boolean.interpretation x _
  have hfilt : (univ.filter fun x => F.eval Boolean.interpretation x = f x) =
      univ.filter fun x => f x = c := by
    ext x; simp [hconst x, eq_comm]
  rw [approximates_iff, hfilt] at hF
  have hup := isAlphaBalanced_upper hf
  have hpow : (0 : ℝ) < (2 : ℝ) ^ r := by positivity
  rcases Bool.eq_false_or_eq_true c with hc | hc
  · rw [hc] at hF; linarith [hup.1]
  · rw [hc] at hF; linarith [hup.2]

/-- Trivial DNF upper bound: `approxFormulaSize q f ≤ 2^r * r` for any `q ≤ 1`. -/
theorem approxFormulaSize_le_two_pow_mul {r : ℕ} {q : ℝ} (hq : q ≤ 1) (f : BooleanFunction r) :
    approxFormulaSize q f ≤ 2 ^ r * r := by
  classical
  let F : Formula Boolean.signature r :=
    Formula.orList ((univ.filter fun z => f z = true).toList.map fun z =>
      Formula.andList ((List.finRange r).map (Formula.literal z)))
  have hF_comp : F.Computes Boolean.interpretation f := by
    intro x
    rw [Bool.eq_iff_iff]
    simp only [F, Formula.eval_orList, List.any_eq_true, List.mem_map,
      mem_toList, mem_filter, mem_univ, true_and]
    constructor
    · rintro ⟨_, ⟨z, hz, rfl⟩, h⟩
      rw [Formula.eval_andList, List.all_eq_true] at h
      have hxz : x = z := funext fun i => by
        have := h (Formula.literal z i) (List.mem_map.2 ⟨i, List.mem_finRange i, rfl⟩)
        simpa [Formula.eval_literal] using this
      rwa [hxz]
    · intro hx
      refine ⟨_, ⟨x, hx, rfl⟩, ?_⟩
      rw [Formula.eval_andList, List.all_eq_true]
      intro G hG
      rcases List.mem_map.1 hG with ⟨i, -, rfl⟩
      simp
  have hF_approx : Approximates q F f := by
    rw [approximates_iff]
    have hfilt : (univ.filter fun x => F.eval Boolean.interpretation x = f x) = univ := by
      ext x; simp [hF_comp x]
    rw [hfilt, card_univ, Fintype.card_fun, Fintype.card_fin, Fintype.card_bool]
    push_cast
    nlinarith [show (0 : ℝ) ≤ (2 : ℝ) ^ r by positivity]
  have hF_leaf : F.leafSize ≤ 2 ^ r * r := by
    simp only [F, Formula.leafSize_orList, List.map_map, Function.comp_def,
      Formula.leafSize_andList, Formula.leafSize_literal, List.map_const', List.sum_replicate,
      List.length_finRange, smul_eq_mul, mul_one, Finset.length_toList]
    have hcard : (univ.filter fun z : BitString r => f z = true).card ≤ 2 ^ r := by
      calc (univ.filter fun z : BitString r => f z = true).card
          ≤ (univ : Finset (BitString r)).card := card_filter_le _ _
        _ = 2 ^ r := by simp
    exact Nat.mul_le_mul_right r hcard
  exact (approxFormulaSize_le hF_approx).trans hF_leaf

end Papers.arxiv_2410_10189
