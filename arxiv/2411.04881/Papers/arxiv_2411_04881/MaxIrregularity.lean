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

public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Papers.arxiv_2411_04881.PreliminaryLemmas
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Combinatorics.SimpleGraph.Connectivity.Connected
import Mathlib.Combinatorics.SimpleGraph.Metric

/-!
# Maximum $\sigma_t$-Irregularity of Graphs and Complete Split Extremals

Section 3 opening result of *Some results on $\sigma_t$-irregularity*
(`arXiv:2411.04881v1`) by S. Filipovski, D. Dimitrov, M. Knor, and R. Škrekovski: shortest-path
connected edge rotation, Bhatia-Davis universal-vertex bound (`\eqref{maxx}`, `\eqref{glavno}`),
Ábrego-Fernández-Merchant-Neubauer-Watkins $M_1$ envelope, critical-point monotonicity, mod-4
comparison, and sharp complete-split attainment (`\label{prvaa}`, lines 353-463).
Source discrepancies: None.
-/

public section
open scoped Finset
namespace Papers.arxiv_2411_04881

/-! ### 1. Edge Rotation and Shortest-Path Connected Ascent -/

section EdgeRotation
variable {V : Type*}

private def edgeRotate (G : SimpleGraph V) (u w z : V) (huz : u ≠ z) : SimpleGraph V where
  Adj x y := (G.Adj x y ∧ s(x, y) ≠ s(w, z)) ∨ s(x, y) = s(u, z)
  symm := ⟨fun _ _ h ↦ h.elim (fun ⟨ha, hn⟩ ↦ Or.inl ⟨ha.symm, by rwa [Sym2.eq_swap]⟩)
    (fun he ↦ Or.inr (by rwa [Sym2.eq_swap]))⟩
  loopless := ⟨fun x h ↦ h.elim (fun ⟨ha, _⟩ ↦ G.loopless.irrefl x ha) (fun he ↦
    huz ((Sym2.eq_iff.mp he).elim (fun a ↦ a.1.symm.trans a.2) (fun b ↦ b.2.symm.trans b.1)))⟩

private lemma card_edgeFinset_edgeRotate [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj]
    {u w z : V} (huz : u ≠ z) (hnadj : ¬ G.Adj u z) (hadj : G.Adj w z)
    [DecidableRel (edgeRotate G u w z huz).Adj] :
    #(edgeRotate G u w z huz).edgeFinset = #G.edgeFinset := by
  classical
  have heq :
      (edgeRotate G u w z huz).edgeFinset = insert s(u, z) (G.edgeFinset.erase s(w, z)) := by
    ext e; refine Sym2.ind (fun x y ↦ ?_) e
    rw [SimpleGraph.mem_edgeFinset, Finset.mem_insert, Finset.mem_erase, SimpleGraph.mem_edgeFinset]
    change (G.Adj x y ∧ s(x, y) ≠ s(w, z)) ∨ s(x, y) = s(u, z) ↔
      s(x, y) = s(u, z) ∨ s(x, y) ≠ s(w, z) ∧ G.Adj x y
    tauto
  have hm : s(w, z) ∈ G.edgeFinset := SimpleGraph.mem_edgeFinset.mpr hadj
  have hnm : s(u, z) ∉ G.edgeFinset.erase s(w, z) := fun h ↦
    hnadj (SimpleGraph.mem_edgeFinset.mp (Finset.mem_of_mem_erase h))
  rw [heq, Finset.card_insert_of_notMem hnm, Finset.card_erase_of_mem hm,
    Nat.sub_add_cancel (Finset.card_pos.mpr ⟨_, hm⟩)]

private lemma degree_edgeRotate_eq_update [Fintype V] [DecidableEq V] (G : SimpleGraph V)
    [DecidableRel G.Adj] {u w z : V} (huz : u ≠ z) (hnadj : ¬ G.Adj u z) (hadj : G.Adj w z)
    [DecidableRel (edgeRotate G u w z huz).Adj] :
    (fun x : V ↦ ((edgeRotate G u w z huz).degree x : ℝ)) =
      Function.update (Function.update (fun x : V ↦ (G.degree x : ℝ)) u
        ((G.degree u : ℝ) + 1)) w ((G.degree w : ℝ) - 1) := by
  have huw : u ≠ w := fun h ↦ hnadj (h ▸ hadj); have hwz : w ≠ z := G.ne_of_adj hadj
  have hadj_iff : ∀ x y : V, (edgeRotate G u w z huz).Adj x y ↔
      (G.Adj x y ∧ ¬(x = w ∧ y = z) ∧ ¬(x = z ∧ y = w)) ∨ (x = u ∧ y = z) ∨ (x = z ∧ y = u) :=
    fun x y ↦ by
      change (G.Adj x y ∧ s(x, y) ≠ s(w, z)) ∨ s(x, y) = s(u, z) ↔ _
      rw [ne_eq, Sym2.eq_iff, Sym2.eq_iff, not_or]
  ext x; simp only [← SimpleGraph.card_neighborFinset_eq_degree]
  by_cases hxw : x = w
  · subst hxw
    rw [Function.update_self,
      show (edgeRotate G u x z huz).neighborFinset x = (G.neighborFinset x).erase z by
        ext y; simp [hadj_iff]; grind,
      Finset.card_erase_of_mem ((G.mem_neighborFinset x z).mpr hadj),
      G.card_neighborFinset_eq_degree, Nat.cast_sub hadj.degree_pos_left, Nat.cast_one]
  · rw [Function.update_of_ne hxw]; by_cases hxu : x = u
    · subst hxu
      rw [Function.update_self,
        show (edgeRotate G x w z huz).neighborFinset x = insert z (G.neighborFinset x) by
          ext y; simp [hadj_iff]; grind,
        Finset.card_insert_of_notMem (fun h ↦ hnadj ((G.mem_neighborFinset x z).mp h)),
        Nat.cast_add, Nat.cast_one]
    · rw [Function.update_of_ne hxu]; by_cases hxz : x = z
      · subst hxz
        have hun : u ∉ (G.neighborFinset x).erase w := fun h ↦
          hnadj ((G.mem_neighborFinset x u).mp (Finset.mem_of_mem_erase h)).symm
        rw [show (edgeRotate G u w x huz).neighborFinset x =
              insert u ((G.neighborFinset x).erase w) by
            ext y; simp [hadj_iff]; grind,
          Finset.card_insert_of_notMem hun,
          Finset.card_erase_of_mem ((G.mem_neighborFinset x w).mpr hadj.symm),
          G.card_neighborFinset_eq_degree, Nat.sub_add_cancel hadj.symm.degree_pos_left]
      · rw [show (edgeRotate G u w z huz).neighborFinset x = G.neighborFinset x by
          ext y; simp [hadj_iff]; grind]

private lemma sigmaTotalIrregularity_lt_edgeRotate [Fintype V] (G : SimpleGraph V)
    [DecidableRel G.Adj] {u w z : V} (huz : u ≠ z) (hnadj : ¬ G.Adj u z) (hadj : G.Adj w z)
    (hdeg : G.degree w ≤ G.degree u) [DecidableRel (edgeRotate G u w z huz).Adj] :
    G.sigmaTotalIrregularity < (edgeRotate G u w z huz).sigmaTotalIrregularity := by
  classical
  have : Nonempty V := ⟨u⟩
  have hvar : G.degreeVariance < (edgeRotate G u w z huz).degreeVariance := by
    rw [degreeVariance_eq_seqVariance G, degreeVariance_eq_seqVariance _,
      degree_edgeRotate_eq_update G huz hnadj hadj]
    exact seqVariance_lt_of_update_add_one_sub_one (fun h ↦ hnadj (h ▸ hadj))
      (by exact_mod_cast hdeg)
  rw [sigmaTotalIrregularity_eq_card_sq_mul_degreeVariance,
    sigmaTotalIrregularity_eq_card_sq_mul_degreeVariance]
  exact mul_lt_mul_of_pos_left hvar (by positivity)

private lemma exists_nonadj_of_degree_lt [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj]
    {u : V} (hdeg : G.degree u < Fintype.card V - 1) : ∃ z : V, u ≠ z ∧ ¬ G.Adj u z := by
  classical
  have hlt : #(G.neighborFinset u) < #(Finset.univ.erase u) := by
    rw [G.card_neighborFinset_eq_degree, Finset.card_erase_of_mem (Finset.mem_univ u),
      Finset.card_univ]; exact hdeg
  obtain ⟨z, hz1, hz2⟩ := Finset.exists_mem_notMem_of_card_lt_card hlt
  exact ⟨z, (Finset.mem_erase.mp hz1).1.symm, fun ha ↦ hz2 ((G.mem_neighborFinset u z).mpr ha)⟩

/-- If a connected finite simple graph `G` satisfies `G.maxDegree < Fintype.card V - 1`, then
rotating an edge along a shortest path from a maximum-degree vertex to a non-adjacent vertex
produces a connected graph `G'` on `V` with `#G'.edgeFinset = #G.edgeFinset` and strictly larger
$\sigma_t$-irregularity. -/
theorem Connected.exists_connected_sigmaTotalIrregularity_gt_of_maxDegree_lt [Fintype V]
    {G : SimpleGraph V} [DecidableRel G.Adj] (hG : G.Connected)
    (hmax : G.maxDegree < Fintype.card V - 1) :
    ∃ G' : SimpleGraph V, ∀ [DecidableRel G'.Adj],
      G'.Connected ∧ #G'.edgeFinset = #G.edgeFinset ∧
        G.sigmaTotalIrregularity < G'.sigmaTotalIrregularity := by
  classical
  have : Nonempty V := hG.nonempty
  obtain ⟨v₁, hv₁⟩ := G.exists_maximal_degree_vertex
  obtain ⟨u, hv₁u, hnadj⟩ := exists_nonadj_of_degree_lt G (hv₁ ▸ hmax)
  obtain ⟨p, hp⟩ := G.exists_walk_of_dist_ne_zero ((hG u v₁).pos_dist_of_ne hv₁u.symm).ne'
  cases p with
  | nil => exact (hv₁u rfl).elim
  | @cons _ vⱼ _ hadj_uv q =>
    let G' := edgeRotate G v₁ vⱼ u hv₁u; have hadj_vu : G.Adj vⱼ u := hadj_uv.symm
    have hshort : ∀ {x y : V} (r : G.Walk x y),
        y = v₁ → r.length < G.dist u v₁ → G'.Reachable x y := by
      intro x y r; induction r with
      | nil => intro _ _; exact .refl _
      | @cons x y₀ _ hxy r' ih =>
        rintro rfl hlt
        have hne : s(x, y₀) ≠ s(vⱼ, u) := fun heq ↦ by
          rcases Sym2.eq_iff.mp heq with ⟨_, rfl⟩ | ⟨rfl, _⟩
          · have := G.dist_le r'; simp only [SimpleGraph.Walk.length_cons] at hlt; omega
          · have := G.dist_le (SimpleGraph.Walk.cons hxy r'); omega
        exact (SimpleGraph.Adj.reachable (Or.inl ⟨hxy, hne⟩)).trans
          (ih rfl (by simp only [SimpleGraph.Walk.length_cons] at hlt; omega))
    have hreach_vj_u : G'.Reachable vⱼ u := by
      simp only [SimpleGraph.Walk.length_cons] at hp
      exact (hshort q rfl (by omega)).trans (SimpleGraph.Adj.reachable (G := G') (Or.inr rfl))
    have hwalk_tr : ∀ {a b : V} (w : G.Walk a b), G'.Reachable a b := by
      intro a b w; induction w with
      | nil => exact .refl _
      | @cons a c _ hac w' ih =>
        by_cases heq : s(a, c) = s(vⱼ, u)
        · rcases Sym2.eq_iff.mp heq with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
          · exact hreach_vj_u.trans ih
          · exact hreach_vj_u.symm.trans ih
        · exact (SimpleGraph.Adj.reachable (Or.inl ⟨hac, heq⟩)).trans ih
    exact ⟨G', fun [DecidableRel G'.Adj] ↦ ⟨⟨fun a b ↦ hwalk_tr (hG a b).some⟩,
      card_edgeFinset_edgeRotate G hv₁u hnadj hadj_vu, sigmaTotalIrregularity_lt_edgeRotate G hv₁u
        hnadj hadj_vu (hv₁ ▸ G.degree_le_maxDegree vⱼ)⟩⟩

end EdgeRotation

/-! ### 2. Bhatia-Davis Universal-Vertex Bound and Complete Split Characterization -/

section UniversalVertexBound
variable {V : Type*}

/-- Number of universal vertices of `G` having degree `Fintype.card V - 1`. -/
def universalVertexCard [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj] : ℕ :=
  #(Finset.univ.filter fun v : V ↦ G.degree v = Fintype.card V - 1)

/-- Definitional expansion of `universalVertexCard`. -/
theorem universalVertexCard_def [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj] :
    universalVertexCard G =
      #(Finset.univ.filter fun v : V ↦ G.degree v = Fintype.card V - 1) := by rfl

/-- When `G.maxDegree = Fintype.card V - 1`, `universalVertexCard G` coincides with
`maxDegreeCard G`. -/
theorem universalVertexCard_eq_maxDegreeCard [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (h : G.maxDegree = Fintype.card V - 1) : universalVertexCard G = maxDegreeCard G := by
  rw [universalVertexCard_def, maxDegreeCard_def, h]

private lemma adj_of_degree_eq_card_sub_one [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj]
    {u v : V} (hu : G.degree u = Fintype.card V - 1) (hne : u ≠ v) : G.Adj u v := by
  classical
  by_contra hnadj
  have hsub : G.neighborFinset u ⊆ (Finset.univ.erase u).erase v := fun w hw ↦ by
    have ha := (G.mem_neighborFinset u w).mp hw
    exact Finset.mem_erase.mpr ⟨fun h ↦ hnadj (h ▸ ha),
      Finset.mem_erase.mpr ⟨(G.ne_of_adj ha).symm, Finset.mem_univ w⟩⟩
  have hle := Finset.card_le_card hsub
  rw [G.card_neighborFinset_eq_degree, hu, Finset.card_erase_of_mem
      (Finset.mem_erase.mpr ⟨hne.symm, Finset.mem_univ v⟩),
    Finset.card_erase_of_mem (Finset.mem_univ u), Finset.card_univ] at hle
  have : 1 < Fintype.card V := Fintype.one_lt_card_iff.mpr ⟨u, v, hne⟩; omega

/-- If `universalVertexCard G < Fintype.card V`, then every vertex of `G` has degree at least
`universalVertexCard G`. -/
theorem universalVertexCard_le_degree [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (hx : universalVertexCard G < Fintype.card V) (v : V) :
    universalVertexCard G ≤ G.degree v := by
  classical
  by_cases hv : G.degree v = Fintype.card V - 1
  · omega
  · rw [universalVertexCard_def]
    have hsub : (Finset.univ.filter fun w : V ↦ G.degree w = Fintype.card V - 1) ⊆
        G.neighborFinset v := fun u hu ↦ by
      have hdu := (Finset.mem_filter.mp hu).2
      exact (G.mem_neighborFinset v u).mpr
        (adj_of_degree_eq_card_sub_one G hdu (fun h ↦ hv (by subst h; exact hdu))).symm
    exact (Finset.card_le_card hsub).trans_eq (G.card_neighborFinset_eq_degree v)

private lemma universal_deg_bounds [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (hx : universalVertexCard G < Fintype.card V) :
    (∀ v : V, (universalVertexCard G : ℝ) ≤ (G.degree v : ℝ)) ∧
      (∀ v : V, (G.degree v : ℝ) ≤ (Fintype.card V : ℝ) - 1) :=
  ⟨fun v ↦ by exact_mod_cast universalVertexCard_le_degree G hx v, fun v ↦ by
    rw [← Nat.cast_one, ← Nat.cast_sub (by omega : 1 ≤ Fintype.card V)]
    exact_mod_cast Nat.le_sub_one_of_lt (G.degree_lt_card_verts v)⟩

/-- Bhatia-Davis upper bound on $\sigma_t(G)$ in terms of the number `universalVertexCard G` of
universal vertices (`universalVertexCard G < Fintype.card V`). -/
theorem sigmaTotalIrregularity_le_of_universal_count [Fintype V] (G : SimpleGraph V)
    [DecidableRel G.Adj] (hx : universalVertexCard G < Fintype.card V) :
    G.sigmaTotalIrregularity ≤
      (Fintype.card V : ℝ) ^ 2 * ((Fintype.card V : ℝ) - 1 - G.averageDegree) *
        (G.averageDegree - (universalVertexCard G : ℝ)) := by
  have : Nonempty V := Fintype.card_pos_iff.mp (by omega)
  obtain ⟨hm, hM⟩ := universal_deg_bounds G hx
  have hbd := seqVariance_le_sub_mul_sub hm hM
  rw [← degreeVariance_eq_seqVariance, seqMean_def, ← G.averageDegree_eq_sum_degrees_div] at hbd
  rw [sigmaTotalIrregularity_eq_card_sq_mul_degreeVariance, mul_assoc]
  exact mul_le_mul_of_nonneg_left hbd (sq_nonneg _)

/-- Equality holds in `sigmaTotalIrregularity_le_of_universal_count` if and only if every vertex of
`G` has degree `Fintype.card V - 1` or `universalVertexCard G`. -/
theorem sigmaTotalIrregularity_eq_of_universal_count_iff [Fintype V] (G : SimpleGraph V)
    [DecidableRel G.Adj] (hx : universalVertexCard G < Fintype.card V) :
    G.sigmaTotalIrregularity =
        (Fintype.card V : ℝ) ^ 2 * ((Fintype.card V : ℝ) - 1 - G.averageDegree) *
          (G.averageDegree - (universalVertexCard G : ℝ)) ↔
      ∀ v : V, G.degree v = Fintype.card V - 1 ∨ G.degree v = universalVertexCard G := by
  have hc : 1 ≤ Fintype.card V := by omega
  have : Nonempty V := Fintype.card_pos_iff.mp hc
  obtain ⟨hm, hM⟩ := universal_deg_bounds G hx
  rw [sigmaTotalIrregularity_eq_card_sq_mul_degreeVariance, mul_assoc,
    mul_right_inj' (by positivity : (Fintype.card V : ℝ) ^ 2 ≠ 0),
    degreeVariance_eq_seqVariance,
    ← (by rw [seqMean_def, G.averageDegree_eq_sum_degrees_div] :
      seqMean (fun v : V ↦ (G.degree v : ℝ)) = G.averageDegree),
    seqVariance_eq_sub_mul_sub_iff hm hM]
  refine forall_congr' fun v ↦ ?_; rw [← Nat.cast_one, ← Nat.cast_sub hc]
  exact ⟨fun h ↦ h.imp (fun h1 ↦ Nat.cast_injective h1) (fun h2 ↦ Nat.cast_injective h2),
    fun h ↦ h.imp (congrArg Nat.cast) (congrArg Nat.cast)⟩

/-- Every vertex of `G` has degree `Fintype.card V - 1` or `universalVertexCard G` if and only
if `G` is a complete split graph
`IsCompleteSplitGraph G (universalVertexCard G) (Fintype.card V - universalVertexCard G)`. -/
theorem forall_degree_eq_universal_or_iff_isCompleteSplitGraph [Fintype V] (G : SimpleGraph V)
    [DecidableRel G.Adj] :
    (∀ v : V, G.degree v = Fintype.card V - 1 ∨ G.degree v = universalVertexCard G) ↔
      IsCompleteSplitGraph G (universalVertexCard G)
        (Fintype.card V - universalVertexCard G) := by
  classical
  rw [isCompleteSplitGraph_iff]
  let U := Finset.univ.filter fun w : V ↦ G.degree w = Fintype.card V - 1
  refine ⟨fun hall ↦ ?_, fun ⟨C, I, _, _, _, huniv, hCa, _, hC, hI, hCI⟩ v ↦ ?_⟩
  · refine ⟨(U : Set V), ((Finset.univ \ U : Finset V) : Set V),
      Finset.finite_toSet _, Finset.finite_toSet _,
      Finset.disjoint_coe.mpr disjoint_sdiff_self_right,
      by ext v; by_cases hv : v ∈ U <;> simp,
      by rw [Set.ncard_coe_finset, universalVertexCard_def],
      by rw [Set.ncard_coe_finset, Finset.card_sdiff_of_subset (Finset.subset_univ U),
          Finset.card_univ, universalVertexCard_def],
      fun u hu _ _ hne ↦ adj_of_degree_eq_card_sub_one G (Finset.mem_filter.mp hu).2 hne, ?_,
      fun u hu w hw ↦ adj_of_degree_eq_card_sub_one G (Finset.mem_filter.mp hu).2
        (fun h ↦ (Finset.mem_sdiff.mp hw).2 (h ▸ hu))⟩
    intro u hu w hw _ hadj; have huU : u ∉ U := (Finset.mem_sdiff.mp hu).2
    have hdu := (hall u).resolve_left fun h ↦ huU (Finset.mem_filter.mpr ⟨Finset.mem_univ u, h⟩)
    have hsub : U ⊆ G.neighborFinset u := fun z hz ↦ (G.mem_neighborFinset u z).mpr
      (adj_of_degree_eq_card_sub_one G (Finset.mem_filter.mp hz).2
        (fun h ↦ huU (by subst h; exact hz))).symm
    have heq := Finset.eq_of_subset_of_card_le hsub
      (by rw [G.card_neighborFinset_eq_degree, hdu, universalVertexCard_def])
    exact (Finset.mem_sdiff.mp hw).2 (heq ▸ (G.mem_neighborFinset u w).mpr hadj)
  · rcases (huniv ▸ Set.mem_univ v : v ∈ C ∪ I) with hvC | hvI
    · left; have hnb : G.neighborFinset v = Finset.univ.erase v := by
        ext w; simp only [SimpleGraph.mem_neighborFinset, Finset.mem_erase, Finset.mem_univ,
          and_true]
        exact ⟨fun ha ↦ (G.ne_of_adj ha).symm, fun hne ↦ (huniv ▸ Set.mem_univ w : w ∈ C ∪ I).elim
          (fun hwC ↦ hC hvC hwC hne.symm) (fun hwI ↦ hCI v hvC w hwI)⟩
      rw [← G.card_neighborFinset_eq_degree, hnb, Finset.card_erase_of_mem (Finset.mem_univ v),
        Finset.card_univ]
    · right; have hnb : (G.neighborFinset v : Set V) = C := by
        ext w; simp only [Finset.mem_coe, SimpleGraph.mem_neighborFinset]
        exact ⟨fun ha ↦ (huniv ▸ Set.mem_univ w : w ∈ C ∪ I).elim id
          (fun hwI ↦ (hI hvI hwI (G.ne_of_adj ha) ha).elim), fun hwC ↦ (hCI w hwC v hvI).symm⟩
      have hnc := congrArg Set.ncard hnb
      rwa [Set.ncard_coe_finset, G.card_neighborFinset_eq_degree, hCa] at hnc

end UniversalVertexBound

/-! ### 3. Quasi-Star / Quasi-Complete First-Zagreb Envelope and Split Polynomial Bound -/

section AbregoBellEnvelope
variable {V : Type*}

/-- Quartic split-graph irregularity polynomial $f_n(x) = x (n - x) (n - 1 - x)^2$. -/
def splitPoly (n x : ℝ) : ℝ := x * (n - x) * (n - 1 - x) ^ 2

/-- Definitional expansion of `splitPoly`. -/
theorem splitPoly_def (n x : ℝ) : splitPoly n x = x * (n - x) * (n - 1 - x) ^ 2 := by rfl

@[simp, grind =] theorem splitPoly_zero (n : ℝ) : splitPoly n 0 = 0 := by simp [splitPoly_def]
@[simp, grind =] theorem splitPoly_self (n : ℝ) : splitPoly n n = 0 := by simp [splitPoly_def]
@[simp, grind =] theorem splitPoly_sub_one (n : ℝ) : splitPoly n (n - 1) = 0 := by
  simp [splitPoly_def]

private lemma two_mul_choose_two (k : ℕ) : 2 * k.choose 2 = k * (k - 1) := by
  rw [Nat.choose_two_right, mul_comm, Nat.div_mul_cancel (Nat.even_mul_pred_self k).two_dvd]

private lemma choose_two_succ (k : ℕ) : (k + 1).choose 2 = k.choose 2 + k := by
  have h1 := two_mul_choose_two k; have h2 := two_mul_choose_two (k + 1)
  have h3 : (k + 1) * k = k * (k - 1) + 2 * k := by
    cases k with | zero => rfl | succ m => rw [Nat.add_sub_cancel]; ring
  rw [Nat.add_sub_cancel] at h2; omega

private lemma two_mul_add_compl_real {n m mp : ℕ} (hn : 1 ≤ n) (h : m + mp = n.choose 2) :
    2 * ((m : ℝ) + (mp : ℝ)) = (n : ℝ) * ((n : ℝ) - 1) := by
  have hnat : 2 * (m + mp) = n * (n - 1) := by have := two_mul_choose_two n; omega
  have hcast : (2 : ℝ) * ((m : ℝ) + (mp : ℝ)) = (n : ℝ) * ((n - 1 : ℕ) : ℝ) := by
    exact_mod_cast hnat
  rwa [Nat.cast_sub hn, Nat.cast_one] at hcast

private lemma card_edgeFinset_add_compl [Fintype V] [DecidableEq V] (G : SimpleGraph V)
    [DecidableRel G.Adj] : #G.edgeFinset + #Gᶜ.edgeFinset = (Fintype.card V).choose 2 := by
  have h1 := G.sum_degrees_eq_twice_card_edges; have h2 := Gᶜ.sum_degrees_eq_twice_card_edges
  have hsum : ∑ v : V, (G.degree v + Gᶜ.degree v) = Fintype.card V * (Fintype.card V - 1) := by
    have hpt : ∀ v : V, G.degree v + Gᶜ.degree v = Fintype.card V - 1 := fun v ↦ by
      rw [G.degree_compl v]; have := G.degree_lt_card_verts v; omega
    simp [hpt]
  rw [Finset.sum_add_distrib, h1, h2] at hsum; have := two_mul_choose_two (Fintype.card V); omega

/-- Exact complement identity for the first Zagreb index on a nonempty finite vertex type `V`:
$M_1(G^c) = n (n - 1)^2 - 4 (n - 1) m + M_1(G)$. -/
theorem firstZagrebIndex_compl [Fintype V] [DecidableEq V] [Nonempty V] (G : SimpleGraph V)
    [DecidableRel G.Adj] :
    Gᶜ.firstZagrebIndex =
      (Fintype.card V : ℝ) * ((Fintype.card V : ℝ) - 1) ^ 2 -
        4 * ((Fintype.card V : ℝ) - 1) * (#G.edgeFinset : ℝ) + G.firstZagrebIndex := by
  have hn : 1 ≤ Fintype.card V := Fintype.card_pos
  have hdeg_sum : ∑ v : V, (G.degree v : ℝ) = 2 * (#G.edgeFinset : ℝ) := by
    exact_mod_cast G.sum_degrees_eq_twice_card_edges
  rw [Gᶜ.firstZagrebIndex_eq_sum_degree_sq]
  have hcongr : ∑ v : V, (Gᶜ.degree v : ℝ) ^ 2 = ∑ v : V, (((Fintype.card V : ℝ) - 1) ^ 2 -
      2 * ((Fintype.card V : ℝ) - 1) * (G.degree v : ℝ) + (G.degree v : ℝ) ^ 2) :=
    Finset.sum_congr rfl fun v _ ↦ by
      rw [G.degree_compl v, Nat.cast_sub (Nat.le_sub_one_of_lt (G.degree_lt_card_verts v)),
        Nat.cast_sub hn, Nat.cast_one]; ring
  rw [hcongr, Finset.sum_add_distrib, Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ,
    nsmul_eq_mul, ← Finset.mul_sum, hdeg_sum, ← G.firstZagrebIndex_eq_sum_degree_sq]; ring

/-- Graph complementation preserves $\sigma_t$-irregularity. -/
theorem sigmaTotalIrregularity_compl [Fintype V] [DecidableEq V] (G : SimpleGraph V)
    [DecidableRel G.Adj] : Gᶜ.sigmaTotalIrregularity = G.sigmaTotalIrregularity := by
  cases isEmpty_or_nonempty V
  · simp [G.sigmaTotalIrregularity_eq_zero_of_subsingleton,
      Gᶜ.sigmaTotalIrregularity_eq_zero_of_subsingleton]
  · have hcast := two_mul_add_compl_real Fintype.card_pos (card_edgeFinset_add_compl G)
    rw [sigmaTotalIrregularity_eq_card_mul_firstZagrebIndex_sub Gᶜ,
      sigmaTotalIrregularity_eq_card_mul_firstZagrebIndex_sub G, firstZagrebIndex_compl G]
    nlinarith

/-- Largest positive integer $k \ge 1$ satisfying $\binom{k}{2} \le m$, given in closed form by
$\lfloor (\lfloor \sqrt{8m + 1} \rfloor + 1) / 2 \rfloor$. -/
def qcK (m : ℕ) : ℕ := (Nat.sqrt (8 * m + 1) + 1) / 2

/-- Definitional expansion of `qcK`. -/
theorem qcK_def (m : ℕ) : qcK m = (Nat.sqrt (8 * m + 1) + 1) / 2 := by rfl

private lemma qcK_spec (m : ℕ) : 1 ≤ qcK m ∧ (qcK m).choose 2 ≤ m ∧ m < (qcK m + 1).choose 2 := by
  let s := Nat.sqrt (8 * m + 1)
  have hs1 := Nat.sqrt_le (8 * m + 1); have hs2 := Nat.lt_succ_sqrt (8 * m + 1)
  have hs_pos : 1 ≤ s := by nlinarith
  have hk_eq : qcK m = (s + 1) / 2 := rfl; have hk1 : 1 ≤ qcK m := by omega
  have hlo : (2 * qcK m - 1) * (2 * qcK m - 1) ≤ 8 * m + 1 :=
    (Nat.mul_le_mul (by omega) (by omega)).trans hs1
  have hhi : 8 * m + 1 < (2 * qcK m + 1) * (2 * qcK m + 1) :=
    lt_of_lt_of_le hs2 (Nat.mul_le_mul (by omega) (by omega))
  have hc1 := two_mul_choose_two (qcK m)
  have hc2 := two_mul_choose_two (qcK m + 1); rw [Nat.add_sub_cancel] at hc2
  have h1 : 4 * (qcK m * (qcK m - 1)) + 1 = (2 * qcK m - 1) * (2 * qcK m - 1) := by
    zify [hk1, (by omega : 1 ≤ 2 * qcK m)]; ring
  have h2 : 4 * ((qcK m + 1) * qcK m) + 1 = (2 * qcK m + 1) * (2 * qcK m + 1) := by ring
  exact ⟨hk1, by omega, by omega⟩

private lemma qcK_eq_iff {m k : ℕ} (hk : 1 ≤ k) :
    qcK m = k ↔ k.choose 2 ≤ m ∧ m < (k + 1).choose 2 := by
  obtain ⟨_, hlo, hhi⟩ := qcK_spec m
  refine ⟨fun h ↦ h ▸ ⟨hlo, hhi⟩, fun ⟨hk1, hk2⟩ ↦ ?_⟩
  rcases lt_trichotomy (qcK m) k with hlt | rfl | hgt
  · have := Nat.choose_le_choose 2 (Nat.succ_le_of_lt hlt); rw [Nat.succ_eq_add_one] at this; omega
  · rfl
  · have := Nat.choose_le_choose 2 (Nat.succ_le_of_lt hgt); rw [Nat.succ_eq_add_one] at this; omega

/-- First-Zagreb envelope of the quasi-complete graph on `m` edges:
$\mathrm{qcM1}(m) = k(k - 1)^2 + r(2k - 1) + r^2$ where $k = \mathrm{qcK}(m)$ and
$r = m - \binom{k}{2}$. -/
def qcM1 (m : ℕ) : ℝ :=
  (qcK m : ℝ) * ((qcK m : ℝ) - 1) ^ 2 +
    ((m - (qcK m).choose 2 : ℕ) : ℝ) * (2 * (qcK m : ℝ) - 1) +
    ((m - (qcK m).choose 2 : ℕ) : ℝ) ^ 2

/-- Definitional expansion of `qcM1`. -/
theorem qcM1_def (m : ℕ) :
    qcM1 m = (qcK m : ℝ) * ((qcK m : ℝ) - 1) ^ 2 +
      ((m - (qcK m).choose 2 : ℕ) : ℝ) * (2 * (qcK m : ℝ) - 1) +
      ((m - (qcK m).choose 2 : ℕ) : ℝ) ^ 2 := by rfl

/-- First-Zagreb envelope of the quasi-star graph on `n` vertices and `m` edges (`m ≤ n.choose 2`).
-/
def qsM1 (n m : ℕ) : ℝ :=
  4 * ((n : ℝ) - 1) * (m : ℝ) - (n : ℝ) * ((n : ℝ) - 1) ^ 2 + qcM1 (n.choose 2 - m)

/-- Definitional expansion of `qsM1`. -/
theorem qsM1_def (n m : ℕ) :
    qsM1 n m =
      4 * ((n : ℝ) - 1) * (m : ℝ) - (n : ℝ) * ((n : ℝ) - 1) ^ 2 + qcM1 (n.choose 2 - m) := by rfl

private lemma qcM1_choose_add {k r : ℕ} (hk : 1 ≤ k) (hr : r ≤ k) :
    qcM1 (k.choose 2 + r) =
      (k : ℝ) * ((k : ℝ) - 1) ^ 2 + (r : ℝ) * (2 * (k : ℝ) - 1) + (r : ℝ) ^ 2 := by
  have hs := choose_two_succ k
  rcases eq_or_lt_of_le hr with hrk | hlt
  · rw [hrk, ← hs]
    have hqk : qcK ((k + 1).choose 2) = k + 1 :=
      (qcK_eq_iff (by omega)).mpr ⟨le_rfl, by have := choose_two_succ (k + 1); omega⟩
    rw [qcM1_def, hqk, Nat.sub_self]; push_cast; ring
  · rw [qcM1_def, (qcK_eq_iff hk).mpr ⟨Nat.le_add_right _ _, by omega⟩, Nat.add_sub_cancel_left]

private lemma qc_decomp (x : ℕ) :
    ∃ k r : ℕ, 1 ≤ k ∧ r < k ∧ x = k.choose 2 + r ∧
      2 * (x : ℝ) = (k : ℝ) * ((k : ℝ) - 1) + 2 * (r : ℝ) ∧
      qcM1 x = (k : ℝ) * ((k : ℝ) - 1) ^ 2 + (r : ℝ) * (2 * (k : ℝ) - 1) + (r : ℝ) ^ 2 := by
  obtain ⟨hk, hlo, hhi⟩ := qcK_spec x; have hs := choose_two_succ (qcK x)
  let k := qcK x; let r := x - k.choose 2
  have hx_eq : x = k.choose 2 + r := (Nat.add_sub_of_le hlo).symm
  have hr_lt : r < k := by dsimp [k, r]; omega
  have h2x : 2 * (x : ℝ) = (k : ℝ) * ((k : ℝ) - 1) + 2 * (r : ℝ) := by
    have hnat : 2 * x = k * (k - 1) + 2 * r := by have := two_mul_choose_two k; omega
    have hcast : (2 : ℝ) * (x : ℝ) = (k : ℝ) * ((k - 1 : ℕ) : ℝ) + 2 * (r : ℝ) := by
      exact_mod_cast hnat
    rwa [Nat.cast_sub hk, Nat.cast_one] at hcast
  exact ⟨k, r, hk, hr_lt, hx_eq, h2x, by rw [hx_eq, qcM1_choose_add hk hr_lt.le]⟩

private lemma qcM1_le_mul_add_one (m : ℕ) : qcM1 m ≤ (m : ℝ) * ((m : ℝ) + 1) := by
  obtain ⟨k, r, hk, hr_lt, hm_eq, h2m, hqc⟩ := qc_decomp m; rw [hqc]
  have hm_sub : (m : ℝ) = ((k : ℝ) * ((k : ℝ) - 1) + 2 * (r : ℝ)) / 2 := by linarith
  rcases eq_or_lt_of_le hk with hk1 | hk2
  · have hr0 : r = 0 := by omega
    have hm0 : m = 0 := by rw [hm_eq, ← hk1, hr0]; rfl
    rw [hm0, ← hk1, hr0]; norm_num
  · rcases eq_or_lt_of_le (Nat.succ_le_of_lt hk2) with hk2_eq | hk3
    · rw [← hk2_eq] at hm_sub ⊢; have hr1 : r ≤ 1 := by omega
      interval_cases r <;> (rw [hm_sub]; norm_num)
    · have hk3' : (3 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk3
      have hid : 4 * ((m : ℝ) * ((m : ℝ) + 1) -
          ((k : ℝ) * ((k : ℝ) - 1) ^ 2 + (r : ℝ) * (2 * (k : ℝ) - 1) + (r : ℝ) ^ 2)) =
          ((k : ℝ) - 1) * ((k : ℝ) - 2) * ((k : ℝ) * ((k : ℝ) - 3) + 4 * (r : ℝ)) := by
        rw [hm_sub]; ring
      have hnn : 0 ≤ ((k : ℝ) - 1) * ((k : ℝ) - 2) * ((k : ℝ) * ((k : ℝ) - 3) + 4 * (r : ℝ)) :=
        mul_nonneg (mul_nonneg (by linarith) (by linarith))
          (add_nonneg (mul_nonneg (by linarith) (by linarith)) (by positivity))
      linarith

private lemma qcM1_le_sqrt_bound (x : ℕ) :
    qcM1 x ≤ (x : ℝ) * (Real.sqrt (8 * (x : ℝ) + 1) - 1) := by
  obtain ⟨k, r, hk, hr_lt, _, h2x, hqc⟩ := qc_decomp x; rw [hqc]
  have hk_pos : (0 : ℝ) < (k : ℝ) := by positivity
  have hk_r : (r : ℝ) ≤ (k : ℝ) := by exact_mod_cast hr_lt.le
  have h1 : 2 * (k : ℝ) - 1 + 2 * (r : ℝ) / (k : ℝ) ≤ Real.sqrt (8 * (x : ℝ) + 1) := by
    refine Real.le_sqrt_of_sq_le ?_
    have hnn : 0 ≤ 4 * (r : ℝ) * ((k : ℝ) - (r : ℝ)) / (k : ℝ) ^ 2 := by positivity
    have hid : (2 * (k : ℝ) - 1 + 2 * (r : ℝ) / (k : ℝ)) ^ 2 +
        4 * (r : ℝ) * ((k : ℝ) - (r : ℝ)) / (k : ℝ) ^ 2 =
        4 * ((k : ℝ) * ((k : ℝ) - 1) + 2 * (r : ℝ)) + 1 := by field_simp; ring
    linarith [h2x]
  have hmul : (k : ℝ) * ((k : ℝ) * ((k : ℝ) - 1) ^ 2 + (r : ℝ) * (2 * (k : ℝ) - 1) +
      (r : ℝ) ^ 2) ≤ (k : ℝ) * ((x : ℝ) * (2 * (k : ℝ) - 2 + 2 * (r : ℝ) / (k : ℝ))) := by
    have hx_sub : (x : ℝ) = ((k : ℝ) * ((k : ℝ) - 1) + 2 * (r : ℝ)) / 2 := by linarith
    have hid : (k : ℝ) * ((x : ℝ) * (2 * (k : ℝ) - 2 + 2 * (r : ℝ) / (k : ℝ))) -
        (k : ℝ) * ((k : ℝ) * ((k : ℝ) - 1) ^ 2 + (r : ℝ) * (2 * (k : ℝ) - 1) + (r : ℝ) ^ 2) =
        (r : ℝ) * ((k : ℝ) - (r : ℝ)) * ((k : ℝ) - 2) := by rw [hx_sub]; field_simp; ring
    have hnn : 0 ≤ (r : ℝ) * ((k : ℝ) - (r : ℝ)) * ((k : ℝ) - 2) := by
      rcases eq_or_lt_of_le hk with hk1' | hk2
      · have hr0 : r = 0 := by omega
        simp [hr0]
      · have : (2 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk2
        exact mul_nonneg (mul_nonneg (Nat.cast_nonneg r) (by linarith)) (by linarith)
    linarith
  exact (le_of_mul_le_mul_left hmul hk_pos).trans
    (mul_le_mul_of_nonneg_left (by linarith) (Nat.cast_nonneg x))

private lemma sqrt_bound_le_qcM1 (x : ℕ) :
    (x : ℝ) * (Real.sqrt (8 * (x : ℝ) + 1) - 3 / 2) ≤ qcM1 x := by
  obtain ⟨k, r, hk, hr_lt, _, h2x, hqc⟩ := qc_decomp x; rw [hqc]
  let q : ℝ := (k : ℝ) * ((k : ℝ) - 1) ^ 2 + (r : ℝ) * (2 * (k : ℝ) - 1) + (r : ℝ) ^ 2
  have hx_sub : (x : ℝ) = ((k : ℝ) * ((k : ℝ) - 1) + 2 * (r : ℝ)) / 2 := by linarith
  let s : ℝ := ((k - 1 - r : ℕ) : ℝ)
  have hk_eq : (k : ℝ) = (r : ℝ) + s + 1 := by
    have hcast : (k : ℝ) = ((r + (k - 1 - r) + 1 : ℕ) : ℝ) := by
      exact_mod_cast (by omega : k = r + (k - 1 - r) + 1)
    simpa [s, Nat.cast_add] using hcast
  have hr_nn : 0 ≤ (r : ℝ) := Nat.cast_nonneg r; have hs_nn : 0 ≤ s := Nat.cast_nonneg _
  have hsq : 4 * (x : ℝ) ^ 2 * (8 * (x : ℝ) + 1) ≤ (2 * q + 3 * (x : ℝ)) ^ 2 := by
    have hid : (2 * q + 3 * (x : ℝ)) ^ 2 - 4 * (x : ℝ) ^ 2 * (8 * (x : ℝ) + 1) =
        2 * ((r : ℝ) + s) ^ 3 * ((r : ℝ) - s) ^ 2 + 5 / 4 * s ^ 2 + 9 / 2 * s ^ 3 +
          21 / 4 * s ^ 4 + 27 / 2 * (r : ℝ) * s + 65 / 2 * (r : ℝ) * s ^ 2 +
          21 * (r : ℝ) * s ^ 3 + 133 / 4 * (r : ℝ) ^ 2 + 99 / 2 * (r : ℝ) ^ 2 * s +
          27 / 2 * (r : ℝ) ^ 2 * s ^ 2 + 19 / 2 * (r : ℝ) ^ 3 + (r : ℝ) ^ 3 * s +
          29 / 4 * (r : ℝ) ^ 4 := by dsimp [q]; rw [hx_sub, hk_eq]; ring
    linarith [show 0 ≤ (2 * q + 3 * (x : ℝ)) ^ 2 - 4 * (x : ℝ) ^ 2 * (8 * (x : ℝ) + 1) from by
      rw [hid]; positivity]
  have hq_nn : 0 ≤ 2 * q + 3 * (x : ℝ) := by
    have h1 : (1 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk
    have hk_sub : 0 ≤ (k : ℝ) - 1 := by linarith
    have hk2 : 0 ≤ 2 * (k : ℝ) - 1 := by linarith
    have hq0 : 0 ≤ q := by dsimp [q]; positivity
    positivity
  have hsqrt : 2 * (x : ℝ) * Real.sqrt (8 * (x : ℝ) + 1) ≤ 2 * q + 3 * (x : ℝ) := by
    rw [← Real.sqrt_sq hq_nn, show 2 * (x : ℝ) * Real.sqrt (8 * (x : ℝ) + 1) =
      Real.sqrt (4 * (x : ℝ) ^ 2 * (8 * (x : ℝ) + 1)) from by
        rw [Real.sqrt_mul (by positivity), show 4 * (x : ℝ) ^ 2 = (2 * (x : ℝ)) ^ 2 by ring,
          Real.sqrt_sq (by positivity)]]
    exact Real.sqrt_le_sqrt hsq
  change (x : ℝ) * (Real.sqrt (8 * (x : ℝ) + 1) - 3 / 2) ≤ q; linarith

private def qcKAux (m : ℕ) : ℕ → ℕ
  | 0 => 1
  | k + 1 => if (k + 1) * k ≤ 2 * m then k + 1 else qcKAux m k

private lemma qcKAux_spec (m k : ℕ) :
    1 ≤ qcKAux m k ∧ qcKAux m k * (qcKAux m k - 1) ≤ 2 * m ∧
      (2 * m < (k + 1) * k → 2 * m < (qcKAux m k + 1) * qcKAux m k) := by
  induction k with
  | zero => exact ⟨le_rfl, by simp [qcKAux], fun h ↦ by simp at h⟩
  | succ k ih =>
    simp only [qcKAux]; split_ifs with hle
    · exact ⟨by omega, hle, id⟩
    · exact ⟨ih.1, ih.2.1, fun _ ↦ ih.2.2 (by omega)⟩

private lemma qcK_eq_qcKAux {m : ℕ} (hm : m < 190) : qcK m = qcKAux m 19 := by
  obtain ⟨h1, hlo, hhi⟩ := qcKAux_spec m 19; have h2 := hhi (by omega)
  have hc1 := two_mul_choose_two (qcKAux m 19)
  have hc2 := two_mul_choose_two (qcKAux m 19 + 1); rw [Nat.add_sub_cancel] at hc2
  exact (qcK_eq_iff h1).mpr ⟨by omega, by omega⟩

private lemma lhs2_small_check :
    ((List.range' 8 13).all fun D ↦ (List.range' D (D * (D - 1) / 2)).all fun mp ↦
      decide (3 * mp < D * (D - 1) / 2 → let C := D * (D - 1) / 2; let m := C - mp
        let k1 := qcKAux m 19; let r1 := m - k1 * (k1 - 1) / 2
        let k2 := qcKAux mp 19; let r2 := mp - k2 * (k2 - 1) / 2
        2 * (D - 1) * (m - mp) + (k2 * (k2 - 1) ^ 2 + r2 * (2 * k2 - 1) + r2 ^ 2) ≤
          k1 * (k1 - 1) ^ 2 + r1 * (2 * k1 - 1) + r1 ^ 2)) = true := by decide

private lemma lhs2_large_R_pos {u v w : ℝ} (hu_pos : 0 < u) (hv_pos : 0 < v)
    (hu_le_v_sq : 2 * v ^ 2 + 7 ≤ u ^ 2) (huv_w : u ^ 2 + v ^ 2 = w ^ 2 + 1)
    (hw_pos : 0 ≤ w) (hv_lo : 4 * w + 5 ≤ v ^ 2) (hu_33 : 33 ≤ u) :
    0 < 2 * v ^ 2 * (u - v) ^ 2 - 2 * u ^ 3 - 2 * u ^ 2 - 2 * v ^ 2 + 4 * u * v + 2 * u := by
  have h4uv : 0 ≤ -2 * v ^ 2 + 4 * u * v := by nlinarith
  rcases le_or_gt (2 * v) u with huv2 | huv2
  · have hv1 : 1 ≤ v ^ 2 := by nlinarith
    have hu_le_w : u ≤ w := by nlinarith
    have hv2_4u : 4 * u + 5 ≤ v ^ 2 := by linarith
    have hsq_sub : u ^ 2 / 4 ≤ (u - v) ^ 2 := by nlinarith
    have hmain : (4 * u + 5) * (u ^ 2 / 2) ≤ 2 * v ^ 2 * (u - v) ^ 2 :=
      (mul_le_mul_of_nonneg_right hv2_4u (by positivity)).trans
        ((by ring : v ^ 2 * (u ^ 2 / 2) = 2 * v ^ 2 * (u ^ 2 / 4)).trans_le
          (mul_le_mul_of_nonneg_left hsq_sub (by positivity)))
    have hpoly : 2 * u ^ 3 + 2 * u ^ 2 ≤ (4 * u + 5) * (u ^ 2 / 2) := by nlinarith [sq_nonneg u]
    linarith
  · have huv57 : 7 * v ≤ 5 * u := by nlinarith
    have hprod : 10 * u ^ 2 ≤ 49 * (v * (u - v)) := by
      have hfac : 49 * (v * (u - v)) - 10 * u ^ 2 = (7 * v - 2 * u) * (5 * u - 7 * v) := by ring
      have : 0 ≤ (7 * v - 2 * u) * (5 * u - 7 * v) := mul_nonneg (by linarith) (by linarith)
      linarith
    have hsq_prod : 100 * u ^ 4 ≤ 2401 * (v ^ 2 * (u - v) ^ 2) := by
      have := mul_self_le_mul_self (by positivity : 0 ≤ 10 * u ^ 2) hprod
      linarith [show (10 * u ^ 2) ^ 2 = 100 * u ^ 4 by ring,
        show (49 * (v * (u - v))) ^ 2 = 2401 * (v ^ 2 * (u - v) ^ 2) by ring]
    have hpoly : 2401 * (u ^ 3 + u ^ 2) < 100 * u ^ 4 := by
      have hid : 100 * u ^ 4 - 2401 * (u ^ 3 + u ^ 2) =
          u ^ 2 * (100 * (u - 33) * (u + 8) + 99 * (u - 33) + 27266) := by ring
      have hsub33 : 0 ≤ u - 33 := by linarith
      have hpos : 0 < u ^ 2 * (100 * (u - 33) * (u + 8) + 99 * (u - 33) + 27266) := by positivity
      linarith
    linarith

private lemma lhs2_large_real {D m mp : ℕ} (hD_ge : 21 ≤ D) (hmp_D : D ≤ mp)
    (h2C : 2 * ((m : ℝ) + (mp : ℝ)) = (D : ℝ) * ((D : ℝ) - 1)) (hm_2mp : 2 * mp + 1 ≤ m) :
    2 * ((D : ℝ) - 1) * ((m : ℝ) - (mp : ℝ)) +
        (mp : ℝ) * (Real.sqrt (8 * (mp : ℝ) + 1) - 1) ≤
      (m : ℝ) * (Real.sqrt (8 * (m : ℝ) + 1) - 3 / 2) := by
  set u := Real.sqrt (8 * (m : ℝ) + 1); set v := Real.sqrt (8 * (mp : ℝ) + 1)
  set w : ℝ := 2 * (D : ℝ) - 1
  have hu_pos : 0 < u := Real.sqrt_pos.mpr (by positivity)
  have hv_pos : 0 < v := Real.sqrt_pos.mpr (by positivity)
  have hu_sq : u ^ 2 = 8 * (m : ℝ) + 1 := Real.sq_sqrt (by positivity)
  have hv_sq : v ^ 2 = 8 * (mp : ℝ) + 1 := Real.sq_sqrt (by positivity)
  have huv_w : u ^ 2 + v ^ 2 = w ^ 2 + 1 := by
    rw [hu_sq, hv_sq]; dsimp [w]; linear_combination 4 * h2C
  have hw_mul : 2 * u * w ≤ 2 * u ^ 2 + v ^ 2 - 1 := by
    have hid : (2 * u ^ 2 + v ^ 2 - 1) ^ 2 - (2 * u * w) ^ 2 =
        (v ^ 2 - 1) ^ 2 + 4 * u ^ 2 * (u ^ 2 + v ^ 2 - 1 - w ^ 2) := by ring
    have hnn : 0 ≤ 2 * u ^ 2 + v ^ 2 - 1 := by linarith [hu_sq, hv_sq]
    nlinarith [sq_nonneg (v ^ 2 - 1), sq_nonneg (2 * u ^ 2 + v ^ 2 - 1 - 2 * u * w)]
  have hm_r : 2 * (mp : ℝ) + 1 ≤ (m : ℝ) := by exact_mod_cast hm_2mp
  have hu2_2v2 : 2 * v ^ 2 + 7 ≤ u ^ 2 := by linarith [hu_sq, hv_sq]
  have hu_gt_v : v ≤ u := by nlinarith [hu2_2v2]
  have hD_real : (21 : ℝ) ≤ (D : ℝ) := by exact_mod_cast hD_ge
  have hmp_real : (D : ℝ) ≤ (mp : ℝ) := by exact_mod_cast hmp_D
  have hw_pos : 0 ≤ w := by dsimp [w]; linarith
  have hv_lo : 4 * w + 5 ≤ v ^ 2 := by rw [hv_sq]; dsimp [w]; linarith
  have hu_ge33 : 33 ≤ u := by
    have hm140 : 140 ≤ (m : ℝ) := by nlinarith
    nlinarith [hu_sq, hu_pos]
  have hR_pos := lhs2_large_R_pos hu_pos hv_pos hu2_2v2 huv_w hw_pos hv_lo hu_ge33
  have hid : 2 * u * ((u ^ 2 - 1) * (2 * u - 3) - (v ^ 2 - 1) * (2 * v - 2)) -
      2 * (2 * u ^ 2 + v ^ 2 - 1 - 2 * u) * (u ^ 2 - v ^ 2) =
      2 * v ^ 2 * (u - v) ^ 2 - 2 * u ^ 3 - 2 * u ^ 2 - 2 * v ^ 2 + 4 * u * v + 2 * u := by ring
  have hmul_w : 2 * u * (2 * (w - 1) * (u ^ 2 - v ^ 2)) ≤
      2 * (2 * u ^ 2 + v ^ 2 - 1 - 2 * u) * (u ^ 2 - v ^ 2) := by
    have hu2v2 : 0 ≤ u ^ 2 - v ^ 2 := by nlinarith
    nlinarith [hw_mul]
  have hP_pos : 0 ≤ (u ^ 2 - 1) * (2 * u - 3) - (v ^ 2 - 1) * (2 * v - 2) -
      2 * (w - 1) * (u ^ 2 - v ^ 2) := (pos_of_mul_pos_right (by linarith) hu_pos.le).le
  have hscale : (u ^ 2 - 1) * (2 * u - 3) - (v ^ 2 - 1) * (2 * v - 2) -
      2 * (w - 1) * (u ^ 2 - v ^ 2) =
      16 * ((m : ℝ) * (u - 3 / 2) - (mp : ℝ) * (v - 1) -
        2 * ((D : ℝ) - 1) * ((m : ℝ) - (mp : ℝ))) := by rw [hu_sq, hv_sq]; dsimp [w]; ring
  linarith

private lemma qsM1_pred_le_max_step1 {D k2 r2 k3 r3 : ℕ}
    (hk2 : 1 ≤ k2) (hD : 1 ≤ D) (hr2_lt : r2 < k2) (hr3_lt : r3 < k3)
    (hmp_eq : 2 * (k2.choose 2 + r2) + 2 * D = 2 * (k3.choose 2 + r3))
    (hm_le : 2 * (k2.choose 2 + r2) ≤ D * (D - 1))
    (h3m : D * (D - 1) ≤ 6 * (k2.choose 2 + r2)) :
    k2 ≤ D ∧ k2 < k3 ∧ k3 ≤ k2 + 2 ∧ (k3 = k2 + 2 → r3 ≤ r2) := by
  have hc_k2 := two_mul_choose_two k2; have hc_k3 := two_mul_choose_two k3
  have hc_D := two_mul_choose_two D
  have h1 : k2 ≤ D := by
    by_contra! hgt
    have hle := Nat.choose_le_choose 2 (by omega : D + 1 ≤ k2)
    have hD1 := two_mul_choose_two (D + 1); rw [Nat.add_sub_cancel] at hD1
    have h2mp_ge : 2 * (D + 1).choose 2 ≤ 2 * D.choose 2 := by omega
    rw [hD1, hc_D] at h2mp_ge
    zify [hD] at h2mp_ge; nlinarith
  have h2 : k2 < k3 := by
    by_contra! hle
    have hch := Nat.choose_le_choose 2 hle; have hs3 := choose_two_succ k3
    have hch2 : (k3 + 1).choose 2 ≤ k2.choose 2 := Nat.choose_le_choose 2 (by omega)
    omega
  have h3 : k3 ≤ k2 + 2 := by
    by_contra! hgt
    have hch := Nat.choose_le_choose 2 (by omega : k2 + 3 ≤ k3)
    have hc3 := two_mul_choose_two (k2 + 3); rw [show k2 + 3 - 1 = k2 + 2 by omega] at hc3
    have hc21 := two_mul_choose_two (k2 + 1); rw [Nat.add_sub_cancel] at hc21
    have hup1 : 2 * (k2.choose 2 + r2) ≤ (k2 + 1) * k2 - 2 := by have := choose_two_succ k2; omega
    have hup2 : (k2 + 3) * (k2 + 2) ≤ 2 * (k2.choose 2 + r2 + D) := by omega
    have hk2_pos : 2 ≤ (k2 + 1) * k2 := by nlinarith
    zify [hk2_pos, hD] at hup1 hup2 h3m; nlinarith
  have h4 : k3 = k2 + 2 → r3 ≤ r2 := by
    intro hk3_eq; by_contra! hgt
    have hs22 : (k2 + 2).choose 2 = k2.choose 2 + 2 * k2 + 1 := by
      rw [choose_two_succ (k2 + 1), choose_two_succ k2]; omega
    have hD_ge : 2 * k2 + 2 ≤ D := by rw [hk3_eq, hs22] at hmp_eq; omega
    have h6mp : D * (D - 1) ≤ 3 * (k2 * (k2 - 1) + 2 * r2) := by omega
    zify [hk2, hD] at hD_ge h6mp hgt hr2_lt; nlinarith
  exact ⟨h1, h2, h3, h4⟩

private lemma qsM1_pred_le_max {n m : ℕ} (hn : 2 ≤ n) (hm : m ≤ (n - 1).choose 2) :
    qsM1 (n - 1) m ≤ max (qsM1 n m) (qcM1 m) := by
  let D := n - 1; have hD : 1 ≤ D := by omega
  have hn_eq : n = D + 1 := by omega
  let C := D.choose 2; let mp := C - m; have hm_mp : m + mp = C := Nat.add_sub_of_le hm
  have h2C : 2 * C = D * (D - 1) := two_mul_choose_two D
  have hnc_sub : n.choose 2 - m = mp + D := by
    have := choose_two_succ D; rw [hn_eq, this]; omega
  have h2C_real := two_mul_add_compl_real hD hm_mp
  rcases le_or_gt (3 * m) (2 * C) with hcase1 | hcase2
  · refine le_max_of_le_left ?_
    have hdiff_qs : qsM1 n m - qsM1 D m =
        qcM1 (mp + D) - qcM1 mp - (D : ℝ) * ((D : ℝ) + 1) - 4 * (mp : ℝ) := by
      rw [qsM1_def, qsM1_def, hnc_sub, show C - m = mp from rfl, hn_eq]
      push_cast; linear_combination 2 * h2C_real
    obtain ⟨k2, r2, hk2, hr2_lt, hmp_eq, h2mp_real, hqc2⟩ := qc_decomp mp
    obtain ⟨k3, r3, _, hr3_lt, hmpD_eq, _, hqc3⟩ := qc_decomp (mp + D)
    have hs2 := choose_two_succ k2
    obtain ⟨hk2_le_D, hk2_lt_k3, hk3_le, hr3_le_fn⟩ := qsM1_pred_le_max_step1 hk2 hD hr2_lt hr3_lt
      (by rw [← hmp_eq, ← hmpD_eq]; ring) (by omega) (by omega)
    rcases (by omega : k3 = k2 + 1 ∨ k3 = k2 + 2) with hk3_1 | hk3_2
    · have hD_r : (r3 : ℝ) = (r2 : ℝ) + (D : ℝ) - (k2 : ℝ) := by
        have hcast : (r3 : ℝ) + (k2 : ℝ) = (r2 : ℝ) + (D : ℝ) := by
          exact_mod_cast (by rw [hk3_1, hs2] at hmpD_eq; omega : r3 + k2 = r2 + D)
        linarith
      have hval : qsM1 n m - qsM1 D m = 2 * (r2 : ℝ) * ((D : ℝ) - 1 - (k2 : ℝ)) := by
        rw [hdiff_qs, hqc3, hqc2, hk3_1, hD_r]; push_cast; linear_combination -2 * h2mp_real
      rcases eq_or_lt_of_le hk2_le_D with rfl | hk2lt
      · have hr2_zero : r2 = 0 := by have := two_mul_choose_two D; dsimp [C] at hm_mp; omega
        rw [hr2_zero] at hval; simp only [Nat.cast_zero, mul_zero, zero_mul] at hval; linarith
      · have : (k2 : ℝ) + 1 ≤ (D : ℝ) := by exact_mod_cast hk2lt
        nlinarith [show (0 : ℝ) ≤ (r2 : ℝ) from Nat.cast_nonneg r2]
    · have hs22 : (k2 + 2).choose 2 = k2.choose 2 + 2 * k2 + 1 := by
        rw [choose_two_succ (k2 + 1), hs2]; omega
      have hD_r : (D : ℝ) = 2 * (k2 : ℝ) + 1 + (r3 : ℝ) - (r2 : ℝ) := by
        have hcast : (D : ℝ) + (r2 : ℝ) = 2 * (k2 : ℝ) + 1 + (r3 : ℝ) := by
          exact_mod_cast (by rw [hk3_2, hs22] at hmpD_eq; omega : D + r2 = 2 * k2 + 1 + r3)
        linarith
      have hval : qsM1 n m - qsM1 D m = 2 * ((k2 : ℝ) - (r2 : ℝ)) * ((r2 : ℝ) - (r3 : ℝ)) := by
        rw [hdiff_qs, hqc3, hqc2, hk3_2, hD_r]; push_cast; linear_combination -2 * h2mp_real
      have : (r2 : ℝ) ≤ (k2 : ℝ) := by exact_mod_cast hr2_lt.le
      have : (r3 : ℝ) ≤ (r2 : ℝ) := by exact_mod_cast hr3_le_fn hk3_2
      nlinarith
  · refine le_max_of_le_right ?_
    have hdiff_qc : qcM1 m - qsM1 D m =
        qcM1 m - qcM1 mp - 2 * ((D : ℝ) - 1) * ((m : ℝ) - (mp : ℝ)) := by
      rw [qsM1_def, show C - m = mp from rfl]; linear_combination -((D : ℝ) - 1) * h2C_real
    rcases lt_or_ge mp D with hmp_lt | hmp_ge
    · have hD2 : 2 ≤ D := by
        by_contra! hD1_le; have hd1 : D = 1 := by omega
        have hc0 : C = 0 := by simp [C, hd1]
        omega
      have hm_ch : m = (D - 1).choose 2 + (D - 1 - mp) := by
        have hs := choose_two_succ (D - 1)
        rw [Nat.sub_add_cancel hD] at hs; dsimp [C] at hm_mp; omega
      have hqcm : qcM1 m = ((D : ℝ) - 1) * ((D : ℝ) - 2) ^ 2 +
          ((D : ℝ) - 1 - (mp : ℝ)) * (2 * (D : ℝ) - 3) + ((D : ℝ) - 1 - (mp : ℝ)) ^ 2 := by
        rw [hm_ch, qcM1_choose_add (by omega) (by omega)]
        have h1 : ((D - 1 : ℕ) : ℝ) = (D : ℝ) - 1 := by rw [Nat.cast_sub hD, Nat.cast_one]
        have h2 : ((D - 1 - mp : ℕ) : ℝ) = (D : ℝ) - 1 - (mp : ℝ) := by
          rw [Nat.cast_sub (by omega : mp ≤ D - 1), h1]
        rw [h1, h2]; ring
      have hexact : qcM1 m - 2 * ((D : ℝ) - 1) * ((m : ℝ) - (mp : ℝ)) =
          (mp : ℝ) * ((mp : ℝ) + 1) := by rw [hqcm]; linear_combination -((D : ℝ) - 1) * h2C_real
      linarith [qcM1_le_mul_add_one mp]
    · have h3mp : 3 * mp < C := by omega
      have hD8 : 8 ≤ D := by zify [hD] at hmp_ge h3mp h2C; nlinarith
      rcases lt_or_ge D 21 with hD_lt | hD_ge
      · have hC_eq : D * (D - 1) / 2 = C := (Nat.choose_two_right D).symm
        have hm190 : m < 190 := by
          have : C ≤ 190 := (Nat.choose_le_choose 2 (by omega : D ≤ 20)).trans (by decide)
          omega
        have hmp190 : mp < 190 := by omega
        have h2 := of_decide_eq_true (List.all_eq_true.mp (List.all_eq_true.mp lhs2_small_check D
          (List.mem_range'.mpr ⟨D - 8, by omega, by omega⟩)) mp
          (List.mem_range'.mpr ⟨mp - D, by rw [hC_eq]; omega, by omega⟩)) (by rwa [hC_eq])
        dsimp only at h2
        rw [hC_eq, show C - mp = m by omega, ← qcK_eq_qcKAux hm190, ← qcK_eq_qcKAux hmp190] at h2
        obtain ⟨hk1, _, _⟩ := qcK_spec m; obtain ⟨hk2, _, _⟩ := qcK_spec mp
        have hcast : (2 : ℝ) * ((D - 1 : ℕ) : ℝ) * ((m - mp : ℕ) : ℝ) + qcM1 mp ≤ qcM1 m := by
          rw [qcM1_def, qcM1_def, Nat.choose_two_right, Nat.choose_two_right]
          have h2r : ((2 * (D - 1) * (m - mp) + (qcK mp * (qcK mp - 1) ^ 2 +
              (mp - qcK mp * (qcK mp - 1) / 2) * (2 * qcK mp - 1) +
              (mp - qcK mp * (qcK mp - 1) / 2) ^ 2) : ℕ) : ℝ) ≤ ((qcK m * (qcK m - 1) ^ 2 +
              (m - qcK m * (qcK m - 1) / 2) * (2 * qcK m - 1) +
              (m - qcK m * (qcK m - 1) / 2) ^ 2 : ℕ) : ℝ) := by exact_mod_cast h2
          push_cast [Nat.cast_sub hk1, Nat.cast_sub hk2, Nat.cast_sub (by omega : 1 ≤ 2 * qcK m),
            Nat.cast_sub (by omega : 1 ≤ 2 * qcK mp)] at h2r
          exact h2r
        rw [Nat.cast_sub hD, Nat.cast_one, Nat.cast_sub (by omega : mp ≤ m)] at hcast; linarith
      · have hbd := lhs2_large_real hD_ge hmp_ge h2C_real (by omega : 2 * mp + 1 ≤ m)
        linarith [sqrt_bound_le_qcM1 m, qcM1_le_sqrt_bound mp]

private lemma complement_duality_max {n m : ℕ} (hn : 1 ≤ n) (hm : m ≤ n.choose 2) :
    4 * ((n : ℝ) - 1) * (m : ℝ) - (n : ℝ) * ((n : ℝ) - 1) ^ 2 +
        max (qsM1 n (n.choose 2 - m)) (qcM1 (n.choose 2 - m)) = max (qsM1 n m) (qcM1 m) := by
  let mp := n.choose 2 - m
  have h2sum := two_mul_add_compl_real hn (Nat.add_sub_of_le hm)
  have hadd_max : ∀ a b c : ℝ, a + max b c = max (a + b) (a + c) := fun a b c ↦ by
    rcases le_total b c with h | h <;> simp [h]
  rw [hadd_max, max_comm, qsM1_def, qsM1_def]; congr 1
  rw [Nat.sub_sub_self hm]
  change 4 * ((n : ℝ) - 1) * (m : ℝ) - (n : ℝ) * ((n : ℝ) - 1) ^ 2 +
      (4 * ((n : ℝ) - 1) * (mp : ℝ) - (n : ℝ) * ((n : ℝ) - 1) ^ 2 + qcM1 m) = qcM1 m
  linear_combination 2 * ((n : ℝ) - 1) * h2sum

private lemma sum_degree_sq_le_card_mul [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj] :
    ∑ v : V, G.degree v ^ 2 ≤ Fintype.card V * (Fintype.card V - 1) ^ 2 :=
  (Finset.sum_le_sum fun v _ ↦
    Nat.pow_le_pow_left (Nat.le_sub_one_of_lt (G.degree_lt_card_verts v)) 2).trans_eq (by simp)

private lemma sum_degree_sq_lt_of_sigma_lt [Fintype V] {G H : SimpleGraph V}
    [DecidableRel G.Adj] [DecidableRel H.Adj] (he : #H.edgeFinset = #G.edgeFinset)
    (hsig : G.sigmaTotalIrregularity < H.sigmaTotalIrregularity) :
    ∑ v : V, G.degree v ^ 2 < ∑ v : V, H.degree v ^ 2 := by
  have : Nonempty V := by
    by_contra! hempty; have : IsEmpty V := hempty
    simp [G.sigmaTotalIrregularity_eq_zero_of_subsingleton,
      H.sigmaTotalIrregularity_eq_zero_of_subsingleton] at hsig
  have hnpos : (0 : ℝ) < (Fintype.card V : ℝ) := by positivity
  rw [sigmaTotalIrregularity_eq_card_mul_firstZagrebIndex_sub G,
    sigmaTotalIrregularity_eq_card_mul_firstZagrebIndex_sub H, he] at hsig
  have hM1 : G.firstZagrebIndex < H.firstZagrebIndex := by nlinarith
  exact_mod_cast (by simpa [G.firstZagrebIndex_eq_sum_degree_sq,
    H.firstZagrebIndex_eq_sum_degree_sq] using hM1 :
    ((∑ v : V, G.degree v ^ 2 : ℕ) : ℝ) < ((∑ v : V, H.degree v ^ 2 : ℕ) : ℝ))

private lemma firstZagrebIndex_le_max_qsM1_qcM1_aux (n : ℕ) :
    ∀ {W : Type*} [Fintype W] (H : SimpleGraph W) [DecidableRel H.Adj], Fintype.card W = n →
      H.firstZagrebIndex ≤ max (qsM1 n #H.edgeFinset) (qcM1 #H.edgeFinset) := by
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    intro W _ H _ hcard; classical
    rcases le_or_gt n 1 with hn1 | hn2
    · have : Subsingleton W := Fintype.card_le_one_iff_subsingleton.mp (hcard.trans_le hn1)
      have hE : H.edgeFinset = ∅ := Finset.eq_empty_of_forall_notMem fun e he ↦
        Sym2.ind (fun u v huv ↦ H.ne_of_adj (SimpleGraph.mem_edgeFinset.mp huv)
          (Subsingleton.elim u v)) e he
      have hM0 : H.firstZagrebIndex = 0 := by
        rw [H.firstZagrebIndex_eq_sum_degree_sq]
        exact Finset.sum_eq_zero fun u _ ↦ by rw [H.degree_eq_zero_of_subsingleton u]; simp
      have hqc0 : qcM1 0 = 0 := by norm_num [qcM1_def, qcK_def]
      rw [hE, hM0, Finset.card_empty]; exact le_max_of_le_right hqc0.ge
    · have iso_step : ∀ (K : SimpleGraph W) [DecidableRel K.Adj], (∃ v₀ : W, K.degree v₀ = 0) →
          K.firstZagrebIndex ≤ max (qsM1 n #K.edgeFinset) (qcM1 #K.edgeFinset) := by
        intro K _ ⟨v₀, hv₀⟩
        let S : Set W := {u : W | u ≠ v₀}; let K' : SimpleGraph S := K.induce S
        have hcardS : Fintype.card S = n - 1 := by
          rw [Fintype.card_of_subtype (Finset.univ.erase v₀) (fun _ ↦ by simp [S]),
            Finset.card_erase_of_mem (Finset.mem_univ v₀), Finset.card_univ, hcard]
        have : Nonempty S := Fintype.card_pos_iff.mp (by omega)
        have hdeg_eq : ∀ u : S, K'.degree u = K.degree u.1 := fun ⟨u, _⟩ ↦ by
          rw [← K'.card_neighborFinset_eq_degree, ← K.card_neighborFinset_eq_degree]
          refine Finset.card_bij (fun w _ ↦ w.1)
            (fun w hw ↦ (K.mem_neighborFinset u w.1).mpr ((K'.mem_neighborFinset _ w).mp hw))
            (fun _ _ _ _ h ↦ Subtype.ext h) (fun w hw ↦ ?_)
          have hadj := (K.mem_neighborFinset u w).mp hw
          have hw_ne : w ≠ v₀ := fun h ↦ by subst h; have := hadj.symm.degree_pos_left; omega
          exact ⟨⟨w, hw_ne⟩, (K'.mem_neighborFinset _ ⟨w, hw_ne⟩).mpr hadj, rfl⟩
        have hsum_deg_fn : ∀ (f : ℕ → ℕ), ∑ u : S, f (K'.degree u) =
            ∑ u ∈ Finset.univ.erase v₀, f (K.degree u) := fun f ↦
          Finset.sum_nbij' (fun u ↦ u.1)
            (fun w ↦ if hw : w ∈ Finset.univ.erase v₀ then
              ⟨w, (Finset.mem_erase.mp hw).1⟩ else Classical.arbitrary S)
            (fun u _ ↦ Finset.mem_erase.mpr ⟨u.2, Finset.mem_univ _⟩) (fun _ _ ↦ Finset.mem_univ _)
            (fun u _ ↦ by simp [Finset.mem_erase.mpr ⟨u.2, Finset.mem_univ _⟩])
            (fun _ hw ↦ by simp [hw]) (fun u _ ↦ congrArg f (hdeg_eq u))
        have hedge_eq : #K'.edgeFinset = #K.edgeFinset := by
          have h1 := K'.sum_degrees_eq_twice_card_edges
          have h2 := K.sum_degrees_eq_twice_card_edges
          have hsumS := hsum_deg_fn id; dsimp only [id] at hsumS
          rw [← Finset.add_sum_erase _ _ (Finset.mem_univ v₀), hv₀, zero_add, ← hsumS, h1] at h2
          omega
        have hM1_eq : K.firstZagrebIndex = K'.firstZagrebIndex := by
          rw [K.firstZagrebIndex_eq_sum_degree_sq, K'.firstZagrebIndex_eq_sum_degree_sq,
            ← Finset.add_sum_erase _ _ (Finset.mem_univ v₀), hv₀]
          have hsum_real : ∑ u : S, (K'.degree u : ℝ) ^ 2 =
              ∑ x ∈ Finset.univ.erase v₀, (K.degree x : ℝ) ^ 2 := by
            exact_mod_cast hsum_deg_fn (fun d ↦ d ^ 2)
          rw [hsum_real]; norm_num
        have hm_le : #K'.edgeFinset ≤ (n - 1).choose 2 :=
          (Finset.card_le_card (SimpleGraph.edgeFinset_mono le_top)).trans_eq
            (by rw [SimpleGraph.card_edgeFinset_top_eq_card_choose_two, hcardS])
        rw [hM1_eq, ← hedge_eq]
        rcases le_max_iff.mp (ih (n - 1) (by omega) K' hcardS) with hqs | hqc
        · exact hqs.trans (qsM1_pred_le_max hn2 hm_le)
        · exact le_max_of_le_right hqc
      suffices hgap : ∀ (gap : ℕ) (K : SimpleGraph W) [DecidableRel K.Adj],
          n * (n - 1) ^ 2 - ∑ v : W, K.degree v ^ 2 = gap →
          K.firstZagrebIndex ≤ max (qsM1 n #K.edgeFinset) (qcM1 #K.edgeFinset) from hgap _ H rfl
      intro gap; induction gap using Nat.strong_induction_on with
      | ind gap ih_gap =>
        intro K _ hgap_eq
        by_cases hiso : ∃ v₀ : W, K.degree v₀ = 0
        · exact iso_step K hiso
        · push Not at hiso; by_cases huniv : ∃ v₀ : W, K.degree v₀ = n - 1
          · obtain ⟨v₀, hv₀⟩ := huniv; have : Nonempty W := ⟨v₀⟩
            have hcompl_le :=
              iso_step Kᶜ ⟨v₀, by rw [K.degree_compl v₀, hcard, hv₀, Nat.sub_self]⟩
            have hm_add := card_edgeFinset_add_compl K; rw [hcard] at hm_add
            have hc := firstZagrebIndex_compl K; rw [hcard] at hc
            rw [show #Kᶜ.edgeFinset = n.choose 2 - #K.edgeFinset by omega] at hcompl_le
            calc K.firstZagrebIndex
                = 4 * ((n : ℝ) - 1) * (#K.edgeFinset : ℝ) - (n : ℝ) * ((n : ℝ) - 1) ^ 2 +
                    Kᶜ.firstZagrebIndex := by linarith
              _ ≤ 4 * ((n : ℝ) - 1) * (#K.edgeFinset : ℝ) - (n : ℝ) * ((n : ℝ) - 1) ^ 2 +
                    max (qsM1 n (n.choose 2 - #K.edgeFinset))
                      (qcM1 (n.choose 2 - #K.edgeFinset)) := by linarith
              _ = max (qsM1 n #K.edgeFinset) (qcM1 #K.edgeFinset) :=
                  complement_duality_max (by omega) (by omega)
          · push Not at huniv
            have : Nonempty W := Fintype.card_pos_iff.mp (hcard ▸ by omega)
            obtain ⟨u, hu⟩ := K.exists_maximal_degree_vertex
            have hdu_lt : K.degree u < Fintype.card W - 1 := by
              have := K.degree_lt_card_verts u; have := huniv u; omega
            obtain ⟨z, huz, hnadj⟩ := exists_nonadj_of_degree_lt K hdu_lt
            obtain ⟨w, hadj_zw⟩ := Finset.card_pos.mp
              (K.card_neighborFinset_eq_degree z ▸ Nat.pos_of_ne_zero (hiso z))
            have hadj_wz : K.Adj w z := ((K.mem_neighborFinset z w).mp hadj_zw).symm
            let K' := edgeRotate K u w z huz
            have hedge_K' := card_edgeFinset_edgeRotate K huz hnadj hadj_wz
            have hsum_lt : ∑ v : W, K.degree v ^ 2 < ∑ v : W, K'.degree v ^ 2 :=
              sum_degree_sq_lt_of_sigma_lt hedge_K'
                (sigmaTotalIrregularity_lt_edgeRotate K huz hnadj hadj_wz
                  (hu ▸ K.degree_le_maxDegree w))
            have hbk : ∑ v : W, K.degree v ^ 2 ≤ n * (n - 1) ^ 2 := by
              simpa [hcard] using sum_degree_sq_le_card_mul K
            have hbk' : ∑ v : W, K'.degree v ^ 2 ≤ n * (n - 1) ^ 2 := by
              simpa [hcard] using sum_degree_sq_le_card_mul K'
            have hM1_le : K.firstZagrebIndex ≤ K'.firstZagrebIndex := by
              rw [K.firstZagrebIndex_eq_sum_degree_sq, K'.firstZagrebIndex_eq_sum_degree_sq]
              exact_mod_cast hsum_lt.le
            have hK'_le := ih_gap _ (by omega) K' rfl; rw [hedge_K'] at hK'_le
            exact hM1_le.trans hK'_le

/-- Every finite simple graph `G` satisfies the quasi-star / quasi-complete first-Zagreb upper
bound $M_1(G) \le \max(\mathrm{qsM1}(|V|, |E|), \mathrm{qcM1}(|E|))$. -/
theorem firstZagrebIndex_le_max_qsM1_qcM1 [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj] :
    G.firstZagrebIndex ≤ max (qsM1 (Fintype.card V) #G.edgeFinset) (qcM1 #G.edgeFinset) :=
  firstZagrebIndex_le_max_qsM1_qcM1_aux (Fintype.card V) G rfl

private lemma qcM1_sigma_le_splitPoly {n x : ℕ} (hn : 3 ≤ n) (hx : x ≤ n.choose 2) :
    ∃ j : ℕ, j ≤ n ∧ (n : ℝ) * qcM1 x - 4 * (x : ℝ) ^ 2 ≤ splitPoly (n : ℝ) (j : ℝ) := by
  rcases eq_or_lt_of_le hn with rfl | hn4
  · have hx3 : x ≤ 3 := by simpa using hx
    refine ⟨1, by omega, ?_⟩
    have hq_eq : qcM1 x = (qcKAux x 19 : ℝ) * ((qcKAux x 19 : ℝ) - 1) ^ 2 +
        ((x - (qcKAux x 19).choose 2 : ℕ) : ℝ) * (2 * (qcKAux x 19 : ℝ) - 1) +
        ((x - (qcKAux x 19).choose 2 : ℕ) : ℝ) ^ 2 := by
      rw [qcM1_def, qcK_eq_qcKAux (by omega : x < 190)]
    rw [hq_eq]; interval_cases x <;> norm_num [qcKAux, splitPoly_def]
  · rcases eq_or_lt_of_le hx with rfl | hx_lt
    · refine ⟨0, Nat.zero_le n, ?_⟩; have hsucc := choose_two_succ n
      have hqn : qcK (n.choose 2) = n := (qcK_eq_iff (by omega)).mpr ⟨le_rfl, by omega⟩
      have h2x : 2 * (n.choose 2 : ℝ) = (n : ℝ) * ((n : ℝ) - 1) := by
        simpa using two_mul_add_compl_real (by omega : 1 ≤ n) (add_zero (n.choose 2))
      rw [qcM1_def, hqn, Nat.sub_self, Nat.cast_zero, splitPoly_zero]; nlinarith [h2x]
    · obtain ⟨k, r, hk, hr_lt, _, h2x, hqc⟩ := qc_decomp x
      have hk1_le_n : k + 1 ≤ n := by
        by_contra! hgt; have := Nat.choose_le_choose 2 (Nat.le_of_lt_succ hgt)
        have ⟨_, hlo, _⟩ := qcK_spec x
        have hkeq : k = qcK x := (qcK_eq_iff hk).mpr
          ⟨by omega, by have := choose_two_succ k; omega⟩ |> Eq.symm
        omega
      let φ : ℝ → ℝ := fun t ↦
        (n : ℝ) * ((k : ℝ) * ((k : ℝ) - 1) ^ 2 + t * (2 * (k : ℝ) - 1) + t ^ 2) -
          ((k : ℝ) * ((k : ℝ) - 1) + 2 * t) ^ 2
      have hval_r : (n : ℝ) * qcM1 x - 4 * (x : ℝ) ^ 2 = φ (r : ℝ) := by
        rw [hqc]; dsimp [φ]; nlinarith [h2x]
      have hφ0 : φ 0 = splitPoly (n : ℝ) ((n - k : ℕ) : ℝ) := by
        rw [splitPoly_def, Nat.cast_sub (by omega : k ≤ n)]; dsimp [φ]; ring
      have hφk : φ (k : ℝ) = splitPoly (n : ℝ) ((n - (k + 1) : ℕ) : ℝ) := by
        rw [splitPoly_def, Nat.cast_sub hk1_le_n, Nat.cast_add, Nat.cast_one]; dsimp [φ]; ring
      have hn4' : (4 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn4
      have hr_k : (r : ℝ) ≤ (k : ℝ) := by exact_mod_cast hr_lt.le
      have hconv : (k : ℝ) * φ (r : ℝ) ≤ ((k : ℝ) - (r : ℝ)) * φ 0 + (r : ℝ) * φ (k : ℝ) := by
        have hid : ((k : ℝ) - (r : ℝ)) * φ 0 + (r : ℝ) * φ (k : ℝ) - (k : ℝ) * φ (r : ℝ) =
            ((n : ℝ) - 4) * (k : ℝ) * (r : ℝ) * ((k : ℝ) - (r : ℝ)) := by dsimp [φ]; ring
        have hnn : 0 ≤ ((n : ℝ) - 4) * (k : ℝ) * (r : ℝ) * ((k : ℝ) - (r : ℝ)) := by positivity
        linarith
      have hk_pos : (0 : ℝ) < (k : ℝ) := by positivity
      rcases le_total (φ 0) (φ (k : ℝ)) with h0k | hk0
      · exact ⟨n - (k + 1), Nat.sub_le _ _, by
          rw [hval_r, ← hφk]; exact le_of_mul_le_mul_left (by nlinarith) hk_pos⟩
      · exact ⟨n - k, Nat.sub_le _ _, by
          rw [hval_r, ← hφ0]; exact le_of_mul_le_mul_left (by nlinarith) hk_pos⟩

/-- For any finite simple graph `G` on `n = Fintype.card V ≥ 3` vertices, there exists an integer
`j ≤ n` such that $\sigma_t(G) \le \mathrm{splitPoly}(n, j)$. -/
theorem exists_le_card_sigmaTotalIrregularity_le_splitPoly [Fintype V] (G : SimpleGraph V)
    [DecidableRel G.Adj] (hn : 3 ≤ Fintype.card V) :
    ∃ j : ℕ, j ≤ Fintype.card V ∧
      G.sigmaTotalIrregularity ≤ splitPoly (Fintype.card V : ℝ) (j : ℝ) := by
  classical
  let n := Fintype.card V; let m := #G.edgeFinset
  have hm_le : m ≤ n.choose 2 :=
    (Finset.card_le_card (SimpleGraph.edgeFinset_mono le_top)).trans_eq
      SimpleGraph.card_edgeFinset_top_eq_card_choose_two
  let mp := n.choose 2 - m
  have h2sum := two_mul_add_compl_real (by omega : 1 ≤ n) (Nat.add_sub_of_le hm_le)
  rw [sigmaTotalIrregularity_eq_card_mul_firstZagrebIndex_sub G]
  rcases le_max_iff.mp (firstZagrebIndex_le_max_qsM1_qcM1 G) with hqs | hqc
  · have hqs_eq : (n : ℝ) * qsM1 n m - 4 * (m : ℝ) ^ 2 = (n : ℝ) * qcM1 mp - 4 * (mp : ℝ) ^ 2 := by
      rw [qsM1_def]; change (n : ℝ) * (4 * ((n : ℝ) - 1) * (m : ℝ) - (n : ℝ) * ((n : ℝ) - 1) ^ 2 +
        qcM1 mp) - 4 * (m : ℝ) ^ 2 = (n : ℝ) * qcM1 mp - 4 * (mp : ℝ) ^ 2; nlinarith [h2sum]
    obtain ⟨j, hj, hle⟩ := qcM1_sigma_le_splitPoly hn (Nat.sub_le (n.choose 2) m)
    exact ⟨j, hj, by linarith [mul_le_mul_of_nonneg_left hqs (Nat.cast_nonneg n)]⟩
  · obtain ⟨j, hj, hle⟩ := qcM1_sigma_le_splitPoly hn hm_le
    exact ⟨j, hj, by linarith [mul_le_mul_of_nonneg_left hqc (Nat.cast_nonneg n)]⟩

end AbregoBellEnvelope

/-! ### 4. Critical-Point Monotonicity, Mod-4 Comparison, and Maximum $\sigma_t$-Irregularity -/

section CriticalPointAndMaxSplit

/-- Exact derivative of `splitPoly n` at any point `x : ℝ`. -/
theorem hasDerivAt_splitPoly (n x : ℝ) :
    HasDerivAt (splitPoly n)
      (-4 * x ^ 3 + 3 * (3 * n - 2) * x ^ 2 - 2 * (3 * n ^ 2 - 4 * n + 1) * x +
        n ^ 3 - 2 * n ^ 2 + n) x := by
  have hx : HasDerivAt (fun t : ℝ ↦ t) 1 x := hasDerivAt_id x
  have h1 : HasDerivAt (fun t : ℝ ↦ n - t) (0 - 1) x := (hasDerivAt_const x n).sub hx
  have h2 : HasDerivAt (fun t : ℝ ↦ n - 1 - t) (0 - 1) x := (hasDerivAt_const x (n - 1)).sub hx
  convert (hx.mul h1).mul (h2.pow 2) using 1
  · ext t; rfl
  · simp only [Pi.mul_apply, Pi.pow_apply]; ring

/-- Closed-form derivative formula for `splitPoly n`. -/
theorem deriv_splitPoly (n x : ℝ) :
    deriv (splitPoly n) x =
      -4 * x ^ 3 + 3 * (3 * n - 2) * x ^ 2 - 2 * (3 * n ^ 2 - 4 * n + 1) * x +
        n ^ 3 - 2 * n ^ 2 + n :=
  (hasDerivAt_splitPoly n x).deriv

/-- Factored form of `deriv (splitPoly n) x` isolating the critical point `n - 1` and the
quadratic factor `4 * x ^ 2 - (5 * n - 2) * x + n * (n - 1)`. -/
theorem deriv_splitPoly_factored (n x : ℝ) :
    deriv (splitPoly n) x =
      -(x - (n - 1)) * (4 * x ^ 2 - (5 * n - 2) * x + n * (n - 1)) := by
  rw [deriv_splitPoly]; ring

private lemma quad_factor_eq_roots (n : ℕ) (x : ℝ) :
    4 * x ^ 2 - (5 * (n : ℝ) - 2) * x + (n : ℝ) * ((n : ℝ) - 1) =
      4 * (x - splitCriticalRoot n) *
        (x - (5 * (n : ℝ) - 2 + Real.sqrt (9 * (n : ℝ) ^ 2 - 4 * (n : ℝ) + 4)) / 8) := by
  set s := Real.sqrt (9 * (n : ℝ) ^ 2 - 4 * (n : ℝ) + 4)
  have hdisc : 0 ≤ 9 * (n : ℝ) ^ 2 - 4 * (n : ℝ) + 4 := by
    nlinarith [sq_nonneg (3 * (n : ℝ) - 2 / 3)]
  have hsq : s ^ 2 = 9 * (n : ℝ) ^ 2 - 4 * (n : ℝ) + 4 := Real.sq_sqrt hdisc
  rw [splitCriticalRoot_def]
  calc 4 * x ^ 2 - (5 * (n : ℝ) - 2) * x + (n : ℝ) * ((n : ℝ) - 1)
      = 4 * x ^ 2 - (5 * (n : ℝ) - 2) * x + ((5 * (n : ℝ) - 2) ^ 2 -
          (9 * (n : ℝ) ^ 2 - 4 * (n : ℝ) + 4)) / 16 := by ring
    _ = 4 * x ^ 2 - (5 * (n : ℝ) - 2) * x + ((5 * (n : ℝ) - 2) ^ 2 - s ^ 2) / 16 := by rw [hsq]
    _ = 4 * (x - (5 * (n : ℝ) - 2 - s) / 8) * (x - (5 * (n : ℝ) - 2 + s) / 8) := by ring

private lemma upper_root_ge_sub_one {n : ℕ} (hn : 1 ≤ n) :
    (n : ℝ) - 1 ≤ (5 * (n : ℝ) - 2 + Real.sqrt (9 * (n : ℝ) ^ 2 - 4 * (n : ℝ) + 4)) / 8 := by
  have hn' : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
  rcases le_or_gt (3 * (n : ℝ) - 6) 0 with hle | hgt
  · linarith [Real.sqrt_nonneg (9 * (n : ℝ) ^ 2 - 4 * (n : ℝ) + 4)]
  · have hsqrt : 3 * (n : ℝ) - 6 ≤ Real.sqrt (9 * (n : ℝ) ^ 2 - 4 * (n : ℝ) + 4) := by
      rw [← Real.sqrt_sq hgt.le]; exact Real.sqrt_le_sqrt (by nlinarith)
    linarith

/-- For `2 ≤ n`, `splitPoly (n : ℝ)` is monotone nondecreasing on
`Set.Icc 0 (splitCriticalRoot n)`. -/
theorem monotoneOn_splitPoly_Icc_zero_splitCriticalRoot {n : ℕ} (hn : 2 ≤ n) :
    MonotoneOn (splitPoly (n : ℝ)) (Set.Icc 0 (splitCriticalRoot n)) := by
  have hcont : Continuous (splitPoly (n : ℝ)) := by
    change Continuous (fun x ↦ x * ((n : ℝ) - x) * ((n : ℝ) - 1 - x) ^ 2); fun_prop
  refine monotoneOn_of_deriv_nonneg (convex_Icc _ _) hcont.continuousOn
    (Differentiable.differentiableOn fun x ↦ (hasDerivAt_splitPoly (n : ℝ) x).differentiableAt) ?_
  intro x hx; rw [interior_Icc] at hx
  have hr2 := upper_root_ge_sub_one (by omega : 1 ≤ n)
  have hr1_lt : splitCriticalRoot n < (n : ℝ) - 1 := by
    have hn' : (2 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
    linarith [splitCriticalRoot_lt_div_four (by omega : 1 ≤ n)]
  rw [deriv_splitPoly_factored, quad_factor_eq_roots]
  have hx23 : 0 ≤ (x - splitCriticalRoot n) *
      (x - (5 * (n : ℝ) - 2 + Real.sqrt (9 * (n : ℝ) ^ 2 - 4 * (n : ℝ) + 4)) / 8) :=
    mul_nonneg_of_nonpos_of_nonpos (by linarith [hx.2]) (by linarith [hx.2])
  exact mul_nonneg (by linarith [hx.2]) (by linarith)

/-- For `2 ≤ n`, `splitPoly (n : ℝ)` is antitone (nonincreasing) on
`Set.Icc (splitCriticalRoot n) ((n : ℝ) - 1)`. -/
theorem antitoneOn_splitPoly_Icc_splitCriticalRoot_sub_one {n : ℕ} (hn : 2 ≤ n) :
    AntitoneOn (splitPoly (n : ℝ)) (Set.Icc (splitCriticalRoot n) ((n : ℝ) - 1)) := by
  have hcont : Continuous (splitPoly (n : ℝ)) := by
    change Continuous (fun x ↦ x * ((n : ℝ) - x) * ((n : ℝ) - 1 - x) ^ 2); fun_prop
  refine antitoneOn_of_deriv_nonpos (convex_Icc _ _) hcont.continuousOn
    (Differentiable.differentiableOn fun x ↦ (hasDerivAt_splitPoly (n : ℝ) x).differentiableAt) ?_
  intro x hx; rw [interior_Icc] at hx
  have hr2 := upper_root_ge_sub_one (by omega : 1 ≤ n)
  rw [deriv_splitPoly_factored, quad_factor_eq_roots]
  have hx23 : (x - splitCriticalRoot n) *
      (x - (5 * (n : ℝ) - 2 + Real.sqrt (9 * (n : ℝ) ^ 2 - 4 * (n : ℝ) + 4)) / 8) ≤ 0 :=
    mul_nonpos_of_nonneg_of_nonpos (by linarith [hx.1]) (by linarith [hx.2])
  exact mul_nonpos_of_nonneg_of_nonpos (by linarith [hx.2]) (by linarith)

/-- For `3 ≤ n` and every natural number `j ≤ n`, `splitPoly n j` is bounded above by the maximum
of `splitPoly n` at the floor and ceiling of `splitCriticalRoot n`. -/
theorem splitPoly_nat_le_max_floor_ceil {n j : ℕ} (hn : 3 ≤ n) (hj : j ≤ n) :
    splitPoly (n : ℝ) (j : ℝ) ≤
      max (splitPoly (n : ℝ) (⌊splitCriticalRoot n⌋ : ℝ))
        (splitPoly (n : ℝ) (⌈splitCriticalRoot n⌉ : ℝ)) := by
  have hn' : (3 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
  have hlo := sub_quarter_lt_splitCriticalRoot (by omega : 2 ≤ n)
  have hhi := splitCriticalRoot_lt_div_four (by omega : 1 ≤ n)
  have hfl_nn : 0 ≤ (⌊splitCriticalRoot n⌋ : ℝ) := by
    exact_mod_cast Int.floor_nonneg.mpr (by linarith : 0 ≤ splitCriticalRoot n)
  have hcl_le : (⌈splitCriticalRoot n⌉ : ℝ) ≤ (n : ℝ) - 1 := by
    exact_mod_cast (Int.ceil_le.mpr (by push_cast; linarith) : ⌈splitCriticalRoot n⌉ ≤ (n : ℤ) - 1)
  rcases eq_or_lt_of_le hj with hjn | hj_lt
  · have hcl_nn : 0 ≤ (⌈splitCriticalRoot n⌉ : ℝ) :=
      (by linarith : 0 ≤ splitCriticalRoot n).trans (Int.le_ceil _)
    rw [hjn, splitPoly_self]; exact le_max_of_le_right
      (by rw [splitPoly_def]; exact mul_nonneg (mul_nonneg hcl_nn (by linarith)) (sq_nonneg _))
  · have hj_le_sub : (j : ℝ) ≤ (n : ℝ) - 1 := by
      have hcast : (j : ℝ) ≤ ((n - 1 : ℕ) : ℝ) := by exact_mod_cast (by omega : j ≤ n - 1)
      rwa [Nat.cast_sub (by omega : 1 ≤ n), Nat.cast_one] at hcast
    rcases le_or_gt (j : ℝ) (splitCriticalRoot n) with hj_le | hj_gt
    · exact le_max_of_le_left (monotoneOn_splitPoly_Icc_zero_splitCriticalRoot (by omega)
        ⟨Nat.cast_nonneg j, hj_le⟩ ⟨hfl_nn, Int.floor_le _⟩
        (by exact_mod_cast (Int.le_floor.mpr (by exact_mod_cast hj_le) : (j : ℤ) ≤ _)))
    · exact le_max_of_le_right (antitoneOn_splitPoly_Icc_splitCriticalRoot_sub_one (by omega)
        ⟨Int.le_ceil _, hcl_le⟩ ⟨hj_gt.le, hj_le_sub⟩
        (by exact_mod_cast (Int.ceil_le.mpr (by exact_mod_cast hj_gt.le) : _ ≤ (j : ℤ))))

private lemma floor_nat_div_four (m : ℕ) : (⌊(m : ℝ) / 4⌋ : ℝ) = ((m / 4 : ℕ) : ℝ) := by
  congr 1; refine Int.floor_eq_iff.mpr ⟨?_, ?_⟩
  · have hle : (4 : ℝ) * ((m / 4 : ℕ) : ℝ) ≤ (m : ℝ) := by exact_mod_cast Nat.mul_div_le m 4
    exact_mod_cast (le_div_iff₀ (by norm_num)).mpr (by linarith)
  · have hlt : (m : ℝ) < (4 : ℝ) * ((m / 4 : ℕ) : ℝ) + 4 := by
      exact_mod_cast (by omega : m < 4 * (m / 4) + 4)
    have hdiv : (m : ℝ) / 4 < ((m / 4 : ℕ) : ℝ) + 1 := (div_lt_iff₀ (by norm_num)).mpr (by linarith)
    exact_mod_cast hdiv

private lemma ceil_nat_div_four (m : ℕ) : (⌈(m : ℝ) / 4⌉ : ℝ) = (((m + 3) / 4 : ℕ) : ℝ) := by
  congr 1; refine Int.ceil_eq_iff.mpr ⟨?_, ?_⟩
  · have hlt : (4 : ℝ) * (((m + 3) / 4 : ℕ) : ℝ) - 4 < (m : ℝ) := by
      exact_mod_cast (by omega : 4 * ((m + 3) / 4 : ℤ) - 4 < (m : ℤ))
    exact_mod_cast (by linarith : (((m + 3) / 4 : ℕ) : ℝ) - 1 < (m : ℝ) / 4)
  · have hle : (m : ℝ) ≤ (4 : ℝ) * (((m + 3) / 4 : ℕ) : ℝ) := by
      exact_mod_cast (by omega : m ≤ 4 * ((m + 3) / 4))
    exact_mod_cast (div_le_iff₀ (by norm_num)).mpr (by linarith)

private lemma max_floor_ceil_splitPoly_eq {n : ℕ} (hn : 3 ≤ n) :
    max (splitPoly (n : ℝ) (⌊splitCriticalRoot n⌋ : ℝ))
        (splitPoly (n : ℝ) (⌈splitCriticalRoot n⌉ : ℝ)) =
      if n % 4 = 0 ∨ n % 4 = 3 then
        (⌈(n : ℝ) / 4⌉ : ℝ) * (⌊3 * (n : ℝ) / 4⌋ : ℝ) *
          ((n : ℝ) - 1 - (⌈(n : ℝ) / 4⌉ : ℝ)) ^ 2
      else
        (⌊(n : ℝ) / 4⌋ : ℝ) * (⌈3 * (n : ℝ) / 4⌉ : ℝ) *
          ((n : ℝ) - 1 - (⌊(n : ℝ) / 4⌋ : ℝ)) ^ 2 := by
  let k := n / 4
  rw [ceil_splitCriticalRoot_eq (by omega), floor_splitCriticalRoot_eq (by omega)]
  have hf1 := floor_nat_div_four n; have hc1 := ceil_nat_div_four n
  have hf3 : (⌊3 * (n : ℝ) / 4⌋ : ℝ) = ((3 * n / 4 : ℕ) : ℝ) := by
    simpa [Nat.cast_mul] using floor_nat_div_four (3 * n)
  have hc3 : (⌈3 * (n : ℝ) / 4⌉ : ℝ) = (((3 * n + 3) / 4 : ℕ) : ℝ) := by
    simpa [Nat.cast_mul] using ceil_nat_div_four (3 * n)
  rcases (by omega : n % 4 = 0 ∨ n % 4 = 1 ∨ n % 4 = 2 ∨ n % 4 = 3) with h0 | h1 | h2 | h3
  · have hn_eq : n = 4 * k := by omega
    have hk1 : (1 : ℝ) ≤ (k : ℝ) := by exact_mod_cast (by omega : 1 ≤ k)
    rw [ite_eq_left_iff.mpr (fun h ↦ (h ⟨k, hn_eq⟩).elim),
      ite_eq_left_iff.mpr (fun h ↦ (h (Or.inl h0)).elim)]
    simp only [Int.cast_sub, Int.cast_one, hf1, hc1, hf3,
      show n / 4 = k from rfl, show (n + 3) / 4 = k by omega, show 3 * n / 4 = 3 * k by omega]
    rw [hn_eq]; push_cast
    have hdiff : splitPoly (4 * (k : ℝ)) ((k : ℝ) - 1) - splitPoly (4 * (k : ℝ)) (k : ℝ) =
        -12 * (k : ℝ) ^ 2 := by rw [splitPoly_def, splitPoly_def]; ring
    rw [max_eq_right (by nlinarith), splitPoly_def]; ring
  · have hn_eq : n = 4 * k + 1 := by omega
    have hk1 : (1 : ℝ) ≤ (k : ℝ) := by exact_mod_cast (by omega : 1 ≤ k)
    rw [ite_eq_right_iff.mpr (fun h ↦ by omega), ite_eq_right_iff.mpr (fun h ↦ by omega)]
    simp only [hf1, hc1, hc3, show n / 4 = k from rfl, show (n + 3) / 4 = k + 1 by omega,
      show (3 * n + 3) / 4 = 3 * k + 1 by omega]
    rw [hn_eq]; push_cast
    have hdiff : splitPoly (4 * (k : ℝ) + 1) (k : ℝ) -
        splitPoly (4 * (k : ℝ) + 1) ((k : ℝ) + 1) = 15 * (k : ℝ) ^ 2 - 3 * (k : ℝ) := by
      rw [splitPoly_def, splitPoly_def]; ring
    rw [max_eq_left (by nlinarith), splitPoly_def]; ring
  · have hn_eq : n = 4 * k + 2 := by omega
    have hk1 : (1 : ℝ) ≤ (k : ℝ) := by exact_mod_cast (by omega : 1 ≤ k)
    rw [ite_eq_right_iff.mpr (fun h ↦ by omega), ite_eq_right_iff.mpr (fun h ↦ by omega)]
    simp only [hf1, hc1, hc3, show n / 4 = k from rfl, show (n + 3) / 4 = k + 1 by omega,
      show (3 * n + 3) / 4 = 3 * k + 2 by omega]
    rw [hn_eq]; push_cast
    have hdiff : splitPoly (4 * (k : ℝ) + 2) (k : ℝ) -
        splitPoly (4 * (k : ℝ) + 2) ((k : ℝ) + 1) = 6 * (k : ℝ) ^ 2 + 2 * (k : ℝ) := by
      rw [splitPoly_def, splitPoly_def]; ring
    rw [max_eq_left (by nlinarith), splitPoly_def]; ring
  · have hn_eq : n = 4 * k + 3 := by omega
    rw [ite_eq_right_iff.mpr (fun h ↦ by omega), ite_eq_left_iff.mpr (fun h ↦ (h (Or.inr h3)).elim)]
    simp only [hc1, hf1, hf3, show n / 4 = k from rfl, show (n + 3) / 4 = k + 1 by omega,
      show 3 * n / 4 = 3 * k + 2 by omega]
    rw [hn_eq]; push_cast
    have hdiff : splitPoly (4 * (k : ℝ) + 3) (k : ℝ) -
        splitPoly (4 * (k : ℝ) + 3) ((k : ℝ) + 1) = -3 * (k : ℝ) ^ 2 - 5 * (k : ℝ) - 2 := by
      rw [splitPoly_def, splitPoly_def]; ring
    have hk_nn : 0 ≤ (k : ℝ) := Nat.cast_nonneg k
    rw [max_eq_right (by nlinarith), splitPoly_def]; ring

/-- For any finite simple graph `Γ` on `n = Fintype.card V ≥ 3` vertices, $\sigma_t(\Gamma)$ is
bounded above by $\lceil n/4 \rceil \lfloor 3n/4 \rfloor (n - 1 - \lceil n/4 \rceil)^2$ when
`n % 4 = 0 ∨ n % 4 = 3`, and by
$\lfloor n/4 \rfloor \lceil 3n/4 \rceil (n - 1 - \lfloor n/4 \rfloor)^2$ when
`n % 4 = 1 ∨ n % 4 = 2`. -/
theorem sigmaTotalIrregularity_le_max_split {V : Type*} [Fintype V] (Γ : SimpleGraph V)
    [DecidableRel Γ.Adj] (hn : 3 ≤ Fintype.card V) :
    Γ.sigmaTotalIrregularity ≤
      if Fintype.card V % 4 = 0 ∨ Fintype.card V % 4 = 3 then
        (⌈(Fintype.card V : ℝ) / 4⌉ : ℝ) * (⌊3 * (Fintype.card V : ℝ) / 4⌋ : ℝ) *
          ((Fintype.card V : ℝ) - 1 - (⌈(Fintype.card V : ℝ) / 4⌉ : ℝ)) ^ 2
      else
        (⌊(Fintype.card V : ℝ) / 4⌋ : ℝ) * (⌈3 * (Fintype.card V : ℝ) / 4⌉ : ℝ) *
          ((Fintype.card V : ℝ) - 1 - (⌊(Fintype.card V : ℝ) / 4⌋ : ℝ)) ^ 2 := by
  obtain ⟨j, hj, hle⟩ := exists_le_card_sigmaTotalIrregularity_le_splitPoly Γ hn
  exact hle.trans ((splitPoly_nat_le_max_floor_ceil hn hj).trans_eq
    (max_floor_ceil_splitPoly_eq hn))

/-- Connected-graph maximum $\sigma_t$-irregularity bound: for a connected graph `Γ` on
`n = Fintype.card V ≥ 3` vertices, $\sigma_t(\Gamma)$ is at most
$\lceil n/4 \rceil \lfloor 3n/4 \rfloor (n - 1 - \lceil n/4 \rceil)^2$ when
`n % 4 = 0 ∨ n % 4 = 3`, and at most
$\lfloor n/4 \rfloor \lceil 3n/4 \rceil (n - 1 - \lfloor n/4 \rfloor)^2$ otherwise. -/
theorem Connected.sigmaTotalIrregularity_le_max_split {V : Type*} [Fintype V] {Γ : SimpleGraph V}
    [DecidableRel Γ.Adj] (hΓ : Γ.Connected) (hn : 3 ≤ Fintype.card V) :
    Γ.sigmaTotalIrregularity ≤
      if Fintype.card V % 4 = 0 ∨ Fintype.card V % 4 = 3 then
        (⌈(Fintype.card V : ℝ) / 4⌉ : ℝ) * (⌊3 * (Fintype.card V : ℝ) / 4⌋ : ℝ) *
          ((Fintype.card V : ℝ) - 1 - (⌈(Fintype.card V : ℝ) / 4⌉ : ℝ)) ^ 2
      else
        (⌊(Fintype.card V : ℝ) / 4⌋ : ℝ) * (⌈3 * (Fintype.card V : ℝ) / 4⌉ : ℝ) *
          ((Fintype.card V : ℝ) - 1 - (⌊(Fintype.card V : ℝ) / 4⌋ : ℝ)) ^ 2 := by
  classical
  let n := Fintype.card V
  suffices hascent : ∀ (gap : ℕ) {G : SimpleGraph V} [DecidableRel G.Adj],
      G.Connected → n * (n - 1) ^ 2 - ∑ v : V, G.degree v ^ 2 = gap →
      ∃ H : SimpleGraph V, ∀ [DecidableRel H.Adj],
        H.Connected ∧ (∃ u : V, H.degree u = n - 1) ∧
          G.sigmaTotalIrregularity ≤ H.sigmaTotalIrregularity by
    obtain ⟨H, hH⟩ := hascent _ hΓ rfl; obtain ⟨_, _, hle_H⟩ := hH
    exact hle_H.trans (Papers.arxiv_2411_04881.sigmaTotalIrregularity_le_max_split H hn)
  intro gap; induction gap using Nat.strong_induction_on with
  | ind gap ih =>
    intro G _ hG hgap; have : Nonempty V := hG.nonempty
    rcases eq_or_lt_of_le (Nat.le_sub_one_of_lt G.maxDegree_lt_card_verts) with hmax_eq | hmax_lt
    · obtain ⟨v, hv⟩ := G.exists_maximal_degree_vertex
      refine ⟨G, fun [DecidableRel G.Adj] ↦ ⟨hG, ⟨v, ?_⟩, ?_⟩⟩
      · convert hv.symm.trans hmax_eq using 1
        simp only [← SimpleGraph.card_neighborFinset_eq_degree]
        congr 1; ext w; simp [SimpleGraph.mem_neighborFinset]
      · rw [SimpleGraph.sigmaTotalIrregularity_congr_decidable]
    · obtain ⟨G', hG'⟩ :=
        Connected.exists_connected_sigmaTotalIrregularity_gt_of_maxDegree_lt hG hmax_lt
      obtain ⟨hG'_conn, hedge_eq, hsig_lt⟩ := hG'
      have hsum_lt := sum_degree_sq_lt_of_sigma_lt hedge_eq hsig_lt
      have hbound_G' : ∑ v : V, G'.degree v ^ 2 ≤ n * (n - 1) ^ 2 :=
        sum_degree_sq_le_card_mul G'
      obtain ⟨H, hH⟩ := ih (n * (n - 1) ^ 2 - ∑ v : V, G'.degree v ^ 2) (by omega) hG'_conn rfl
      refine ⟨H, fun [DecidableRel H.Adj] ↦ ?_⟩
      obtain ⟨hHc, hHu, hHle⟩ := hH
      exact ⟨hHc, hHu, hsig_lt.le.trans hHle⟩

/-- For `3 ≤ n` with `n % 4 = 0 ∨ n % 4 = 3`, the canonical complete split graph
`SimpleGraph.completeSplitGraph ((n + 3) / 4) (3 * n / 4)` has `n` vertices, is connected, and
attains the maximum $\sigma_t$-irregularity bound. -/
theorem sigmaTotalIrregularity_completeSplitGraph_mod_zero_or_three {n : ℕ} (hn : 3 ≤ n)
    (hmod : n % 4 = 0 ∨ n % 4 = 3) :
    Fintype.card (Fin ((n + 3) / 4) ⊕ Fin (3 * n / 4)) = n ∧
      (SimpleGraph.completeSplitGraph ((n + 3) / 4) (3 * n / 4)).Connected ∧
      (SimpleGraph.completeSplitGraph ((n + 3) / 4) (3 * n / 4)).sigmaTotalIrregularity =
        (⌈(n : ℝ) / 4⌉ : ℝ) * (⌊3 * (n : ℝ) / 4⌋ : ℝ) *
          ((n : ℝ) - 1 - (⌈(n : ℝ) / 4⌉ : ℝ)) ^ 2 ∧
      (SimpleGraph.completeSplitGraph ((n + 3) / 4) (3 * n / 4)).sigmaTotalIrregularity =
        if n % 4 = 0 ∨ n % 4 = 3 then
          (⌈(n : ℝ) / 4⌉ : ℝ) * (⌊3 * (n : ℝ) / 4⌋ : ℝ) *
            ((n : ℝ) - 1 - (⌈(n : ℝ) / 4⌉ : ℝ)) ^ 2
        else
          (⌊(n : ℝ) / 4⌋ : ℝ) * (⌈3 * (n : ℝ) / 4⌉ : ℝ) *
            ((n : ℝ) - 1 - (⌊(n : ℝ) / 4⌋ : ℝ)) ^ 2 := by
  have hcard : Fintype.card (Fin ((n + 3) / 4) ⊕ Fin (3 * n / 4)) = n := by
    rw [Fintype.card_sum, Fintype.card_fin, Fintype.card_fin]; omega
  have heval :
      (SimpleGraph.completeSplitGraph ((n + 3) / 4) (3 * n / 4)).sigmaTotalIrregularity =
      (⌈(n : ℝ) / 4⌉ : ℝ) * (⌊3 * (n : ℝ) / 4⌋ : ℝ) *
        ((n : ℝ) - 1 - (⌈(n : ℝ) / 4⌉ : ℝ)) ^ 2 := by
    rw [sigmaTotalIrregularity_completeSplitGraph_eq_add_sub, ceil_nat_div_four]
    rw [show (⌊3 * (n : ℝ) / 4⌋ : ℝ) = ((3 * n / 4 : ℕ) : ℝ) by
        simpa [Nat.cast_mul] using floor_nat_div_four (3 * n),
      show (((n + 3) / 4 : ℕ) : ℝ) + ((3 * n / 4 : ℕ) : ℝ) = (n : ℝ) by
        exact_mod_cast (by omega : (n + 3) / 4 + 3 * n / 4 = n)]
  exact ⟨hcard, connected_completeSplitGraph (by omega), heval,
    heval.trans (ite_eq_left_iff.mpr fun h ↦ (h hmod).elim).symm⟩

/-- For `3 ≤ n` with `n % 4 = 1 ∨ n % 4 = 2`, the canonical complete split graph
`SimpleGraph.completeSplitGraph (n / 4) ((3 * n + 3) / 4)` has `n` vertices, is connected, and
attains the maximum $\sigma_t$-irregularity bound. -/
theorem sigmaTotalIrregularity_completeSplitGraph_mod_one_or_two {n : ℕ} (hn : 3 ≤ n)
    (hmod : n % 4 = 1 ∨ n % 4 = 2) :
    Fintype.card (Fin (n / 4) ⊕ Fin ((3 * n + 3) / 4)) = n ∧
      (SimpleGraph.completeSplitGraph (n / 4) ((3 * n + 3) / 4)).Connected ∧
      (SimpleGraph.completeSplitGraph (n / 4) ((3 * n + 3) / 4)).sigmaTotalIrregularity =
        (⌊(n : ℝ) / 4⌋ : ℝ) * (⌈3 * (n : ℝ) / 4⌉ : ℝ) *
          ((n : ℝ) - 1 - (⌊(n : ℝ) / 4⌋ : ℝ)) ^ 2 ∧
      (SimpleGraph.completeSplitGraph (n / 4) ((3 * n + 3) / 4)).sigmaTotalIrregularity =
        if n % 4 = 0 ∨ n % 4 = 3 then
          (⌈(n : ℝ) / 4⌉ : ℝ) * (⌊3 * (n : ℝ) / 4⌋ : ℝ) *
            ((n : ℝ) - 1 - (⌈(n : ℝ) / 4⌉ : ℝ)) ^ 2
        else
          (⌊(n : ℝ) / 4⌋ : ℝ) * (⌈3 * (n : ℝ) / 4⌉ : ℝ) *
            ((n : ℝ) - 1 - (⌊(n : ℝ) / 4⌋ : ℝ)) ^ 2 := by
  have hcard : Fintype.card (Fin (n / 4) ⊕ Fin ((3 * n + 3) / 4)) = n := by
    rw [Fintype.card_sum, Fintype.card_fin, Fintype.card_fin]; omega
  have heval :
      (SimpleGraph.completeSplitGraph (n / 4) ((3 * n + 3) / 4)).sigmaTotalIrregularity =
      (⌊(n : ℝ) / 4⌋ : ℝ) * (⌈3 * (n : ℝ) / 4⌉ : ℝ) *
        ((n : ℝ) - 1 - (⌊(n : ℝ) / 4⌋ : ℝ)) ^ 2 := by
    rw [sigmaTotalIrregularity_completeSplitGraph_eq_add_sub, floor_nat_div_four]
    rw [show (⌈3 * (n : ℝ) / 4⌉ : ℝ) = (((3 * n + 3) / 4 : ℕ) : ℝ) by
        simpa [Nat.cast_mul] using ceil_nat_div_four (3 * n),
      show ((n / 4 : ℕ) : ℝ) + (((3 * n + 3) / 4 : ℕ) : ℝ) = (n : ℝ) by
        exact_mod_cast (by omega : n / 4 + (3 * n + 3) / 4 = n)]
  exact ⟨hcard, connected_completeSplitGraph (by omega), heval,
    heval.trans (ite_eq_right_iff.mpr fun h ↦ by omega).symm⟩

end CriticalPointAndMaxSplit

end Papers.arxiv_2411_04881
