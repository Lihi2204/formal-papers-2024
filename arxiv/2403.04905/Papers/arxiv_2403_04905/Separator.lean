module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Boris Aronov, Mark de Berg, Leonidas
   Theocharous, "A Clique-Based Separator for Intersection Graphs of Geodesic Disks in
   $\mathbb{R}^2$", arXiv:2403.04905, https://arxiv.org/abs/2403.04905. Original paper copyright
   (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2403_04905.Defs
public import Papers.arxiv_2403_04905.EdgeBound
public import Papers.arxiv_2403_04905.PlanarRegionRep
public import Mathlib.Combinatorics.SimpleGraph.Coloring.Vertex

import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Data.Finset.Card

/-!
# Clique-Based Separators and Sub-Exponential `q`-Coloring (Sections 2.1–2.2)

Constructs the balanced clique-based separators of Aronov, de Berg, and Theocharous
(arXiv:2403.04905) and derives the recursive clique-separator tree and sub-exponential
`q`-coloring algorithm:

- Greedy ply reduction (`exists_ply_reduction_cliques`) and high-degree vertex pruning
  (`exists_degree_pruning_step`).
- **Proposition 2.3** (`proposition_2_3_separator`): $O(n^{4/5})$ balanced clique-based separator.
- Basic single bootstrapping (`separator_single_bootstrap`): $O(n^{10/13})$ cliques.
- **Theorem 2.5** (`theorem_2_5_separator`): repeated bootstrapping yields
  a $2/3$-balanced clique-based separator of size $O_\varepsilon(n^{3/4 + \varepsilon})$ for every
  $\varepsilon > 0$.
- Recursive `CliqueSeparatorTree` decomposition (`exists_cliqueSeparatorTree`).
- **Corollary 2.6** (`corollary_2_6_q_coloring`): recursive list-coloring / $q$-coloring solver
  `solveListColoring` / `solveQColoring` with soundness, completeness, and
  $2^{O_{q,\varepsilon}(n^{3/4 + \varepsilon})}$ step bound.

## Main definitions

- `prop23Const`, `singleBootstrapConst`, `separatorConst`: explicit constants for the clique-based
  separator bounds.
- `CliqueSeparatorTree`, `CliqueSeparatorTree.HasSizeBound`: recursive balanced clique-separator
  decomposition tree over a subset `U : Finset V`.
- `IsValidListColoring`, `solveListColoring`, `solveQColoring`, `listColoringSteps`: recursive
  divide-and-conquer list-$q$-coloring and $q$-coloring algorithm and its step count.

## Main results

- `proposition_2_3_separator`: $O(n^{4/5})$ balanced clique-based separator.
- `separator_single_bootstrap`: $O(n^{10/13})$ balanced clique-based separator.
- `theorem_2_5_separator_explicit`, `theorem_2_5_separator`: $O_\varepsilon(n^{3/4 + \varepsilon})$
  balanced clique-based separator (Theorem 2.5).
- `exists_cliqueSeparatorTree`: existence of a `CliqueSeparatorTree` with
  $O_\varepsilon(n^{3/4 + \varepsilon})$ root separator size at every recursive node.
- `solveListColoring_sound`, `solveListColoring_complete`, `listColoringSteps_le`,
  `corollary_2_6_q_coloring`: soundness, completeness, and
  $2^{O_{q,\varepsilon}(n^{3/4 + \varepsilon})}$ step bound for $q$-coloring (Corollary 2.6).

## References

- B. Aronov, M. de Berg, L. Theocharous, *A Clique-Based Separator for Intersection Graphs of
  Geodesic Disks in $\mathbb{R}^2$*, SoCG 2024, arXiv:2403.04905, Sections 2.1–2.2.
-/

namespace Papers.arxiv_2403_04905

public section

open SimpleGraph Set EdgeBound
open scoped BigOperators

section Separator

/-! ### 1. Ply Reduction, Degree Pruning, and Lifting Separators -/

/-- Passing to a subset of disks does not increase `diskPly`. -/
lemma diskPly_mono_subset {F : Set Plane} {M : ShortestPathMetric F} {ι : Type*}
    (D : ι → GeodesicDisk M) {U₁ U₂ : Finset ι} (hsub : U₁ ⊆ U₂) :
    diskPly (fun x : U₁ ↦ D x.1) ≤ diskPly (fun x : U₂ ↦ D x.1) := by
  classical
  rw [diskPly_le_iff]
  intro p
  have hle : pointPly (fun x : U₁ ↦ D x.1) p ≤ pointPly (fun x : U₂ ↦ D x.1) p := by
    rw [pointPly_eq_card_disksAt, pointPly_eq_card_disksAt]
    refine Finset.card_le_card_of_injOn (fun x : U₁ ↦ (⟨x.1, hsub x.2⟩ : U₂)) ?_ ?_
    · intro x hx
      rw [Finset.mem_coe, mem_disksAt_iff] at hx ⊢
      exact hx
    · intro x₁ _ x₂ _ heq
      exact Subtype.ext (congrArg (Subtype.val : U₂ → ι) heq)
  exact hle.trans (pointPly_le_diskPly _ p)

/-- Combining a collection `S_pre` of cliques covering `Remᶜ` with a balanced vertex separator `T`
of `G.induce Rem` yields a balanced clique-based separator of `G` of size at most
`S_pre.card + T.card`. -/
lemma isBalancedCliqueSeparator_of_preCliques_and_subSep {ι : Type*} [Finite ι] [DecidableEq ι]
    {G : SimpleGraph ι} {Rem : Finset ι} {S_pre : Finset (Finset ι)}
    (hclq : ∀ C ∈ S_pre, G.IsClique (C : Set ι))
    (hcov : ∀ i : ι, i ∉ Rem → i ∈ S_pre.biUnion id)
    {T : Finset Rem} (hT : IsBalancedSeparator (G.induce (Rem : Set ι)) (T : Set Rem)) :
    let S_final : Finset (Finset ι) := S_pre ∪ T.image (fun x : Rem ↦ ({x.1} : Finset ι))
    IsBalancedCliqueSeparator G S_final ∧ S_final.card ≤ S_pre.card + T.card := by
  classical
  let _ : Fintype ι := Fintype.ofFinite ι
  intro S_final
  have hclq_f : ∀ C ∈ S_final, G.IsClique (C : Set ι) := by
    intro C hC
    rcases Finset.mem_union.mp hC with hC1 | hC2
    · exact hclq C hC1
    · rcases Finset.mem_image.mp hC2 with ⟨x, _, rfl⟩
      simp
  have hcard_f : S_final.card ≤ S_pre.card + T.card :=
    (Finset.card_union_le _ _).trans (Nat.add_le_add_left Finset.card_image_le _)
  refine ⟨⟨hclq_f, ?_⟩, hcard_f⟩
  let U : Set ι := (S_final.biUnion id : Set ι)
  intro comp
  obtain ⟨⟨v₀, hv₀U⟩, hv₀_mem⟩ := comp.nonempty_supp
  have hv₀_not_pre : v₀ ∉ S_pre.biUnion id := fun hm ↦ by
    apply hv₀U
    rw [Finset.mem_biUnion] at hm
    rw [Finset.mem_coe, Finset.mem_biUnion]
    rcases hm with ⟨C, hC, hvC⟩
    exact ⟨C, Finset.mem_union_left _ hC, hvC⟩
  have hv₀_Rem : v₀ ∈ Rem := by
    by_contra hnot; exact hv₀_not_pre (hcov v₀ hnot)
  have hv₀_not_T : (⟨v₀, hv₀_Rem⟩ : Rem) ∉ T := fun hm ↦ by
    apply hv₀U
    rw [Finset.mem_coe, Finset.mem_biUnion]
    exact ⟨{v₀}, Finset.mem_union_right _ (Finset.mem_image_of_mem _ hm),
      Finset.mem_singleton_self _⟩
  let G_Rem := G.induce (Rem : Set ι)
  let comp' : (G_Rem.induce (T : Set Rem)ᶜ).ConnectedComponent :=
    (G_Rem.induce (T : Set Rem)ᶜ).connectedComponentMk ⟨⟨v₀, hv₀_Rem⟩, hv₀_not_T⟩
  have hsub : Subtype.val '' comp.supp ⊆
      (fun x : Rem ↦ x.1) '' (Subtype.val '' comp'.supp) := by
    rintro v ⟨⟨w, hwU⟩, hw_mem, rfl⟩
    have hw_not_pre : w ∉ S_pre.biUnion id := fun hm ↦ by
      apply hwU
      rw [Finset.mem_biUnion] at hm
      rw [Finset.mem_coe, Finset.mem_biUnion]
      rcases hm with ⟨C, hC, hwC⟩
      exact ⟨C, Finset.mem_union_left _ hC, hwC⟩
    have hw_Rem : w ∈ Rem := by
      by_contra hnot; exact hw_not_pre (hcov w hnot)
    have hw_not_T : (⟨w, hw_Rem⟩ : Rem) ∉ T := fun hm ↦ by
      apply hwU
      rw [Finset.mem_coe, Finset.mem_biUnion]
      exact ⟨{w}, Finset.mem_union_right _ (Finset.mem_image_of_mem _ hm),
        Finset.mem_singleton_self _⟩
    have hreach : (G.induce Uᶜ).Reachable ⟨v₀, hv₀U⟩ ⟨w, hwU⟩ :=
      ConnectedComponent.exact (hv₀_mem.trans hw_mem.symm)
    obtain ⟨p⟩ := hreach
    have hlift_not_pre : ∀ x : {z : ι // z ∉ U}, x.1 ∈ Rem := fun x ↦ by
      by_contra hnot
      apply x.2
      have hm := hcov x.1 hnot
      rw [Finset.mem_coe, Finset.mem_biUnion]
      rcases Finset.mem_biUnion.mp hm with ⟨C, hC, hxC⟩
      exact ⟨C, Finset.mem_union_left _ hC, hxC⟩
    have hlift_not_T : ∀ x : {z : ι // z ∉ U}, (⟨x.1, hlift_not_pre x⟩ : Rem) ∉ T :=
      fun x hm ↦ by
        apply x.2
        rw [Finset.mem_coe, Finset.mem_biUnion]
        exact ⟨{x.1}, Finset.mem_union_right _ (Finset.mem_image_of_mem _ hm),
          Finset.mem_singleton_self _⟩
    let f : G.induce Uᶜ →g G_Rem.induce (T : Set Rem)ᶜ :=
      { toFun := fun x ↦ ⟨⟨x.1, hlift_not_pre x⟩, hlift_not_T x⟩
        map_rel' := fun h ↦ h }
    refine ⟨⟨w, hw_Rem⟩, ⟨⟨⟨w, hw_Rem⟩, hw_not_T⟩, ?_, rfl⟩, rfl⟩
    change (G_Rem.induce (T : Set Rem)ᶜ).connectedComponentMk ⟨⟨w, hw_Rem⟩, hw_not_T⟩ = comp'
    exact ConnectedComponent.eq.mpr ⟨(p.map f).reverse⟩
  have hnc_le1 : (Subtype.val '' comp.supp).ncard ≤
      ((fun x : Rem ↦ x.1) '' (Subtype.val '' comp'.supp)).ncard :=
    Set.ncard_le_ncard hsub (Set.toFinite _)
  have hnc_le2 : ((fun x : Rem ↦ x.1) '' (Subtype.val '' comp'.supp)).ncard ≤
      (Subtype.val '' comp'.supp).ncard :=
    Set.ncard_image_le (Set.toFinite _)
  have hcomp'_le := hT comp'
  have hcard_Rem_le : (Nat.card (Rem : Set ι) : ℝ) ≤ (Nat.card ι : ℝ) := by
    rw [Nat.card_coe_set_eq, Set.ncard_coe_finset, Nat.card_eq_fintype_card]
    exact Nat.cast_le.mpr (Finset.card_le_univ Rem)
  have h1 : ((Subtype.val '' comp.supp).ncard : ℝ) ≤ ((Subtype.val '' comp'.supp).ncard : ℝ) :=
    Nat.cast_le.mpr (hnc_le1.trans hnc_le2)
  calc ((Subtype.val '' comp.supp).ncard : ℝ)
      ≤ ((Subtype.val '' comp'.supp).ncard : ℝ) := h1
    _ ≤ 2 * (Nat.card (Rem : Set ι) : ℝ) / 3 := hcomp'_le
    _ ≤ 2 * (Nat.card ι : ℝ) / 3 := by linarith

/-- **Step 1 (Greedy ply reduction, `main.tex:527-543`)**: For any finite collection `D` of geodesic
disks and any positive threshold `thresh > 0`, repeatedly extracting point-cliques of size at least
`thresh` yields a subset `Rem : Finset ι` and a family `S_ply` of cliques in
`diskIntersectionGraph D` covering `Remᶜ` such that `|S_ply| * thresh ≤ |ι|` and
`diskPly (D|_Rem) < thresh`. -/
theorem exists_ply_reduction_cliques {F : Set Plane} {M : ShortestPathMetric F} {ι : Type*}
    [Fintype ι] [DecidableEq ι] (D : ι → GeodesicDisk M) {thresh : ℝ} (hthresh : 0 < thresh) :
    ∃ (Rem : Finset ι) (S_ply : Finset (Finset ι)),
      (∀ C ∈ S_ply, (diskIntersectionGraph D).IsClique (C : Set ι)) ∧
      (∀ i : ι, i ∉ Rem → i ∈ S_ply.biUnion id) ∧
      (S_ply.card : ℝ) * thresh ≤ (Fintype.card ι : ℝ) ∧
      (diskPly (fun x : Rem ↦ D x.1) : ℝ) < thresh := by
  classical
  have haux : ∀ (m : ℕ) (R : Finset ι), R.card ≤ m →
      ∃ (Rem : Finset ι) (S_ply : Finset (Finset ι)),
        Rem ⊆ R ∧
        (∀ C ∈ S_ply, (diskIntersectionGraph D).IsClique (C : Set ι)) ∧
        (∀ i ∈ R, i ∉ Rem → i ∈ S_ply.biUnion id) ∧
        (S_ply.card : ℝ) * thresh ≤ ((R \ Rem).card : ℝ) ∧
        (diskPly (fun x : Rem ↦ D x.1) : ℝ) < thresh := by
    intro m
    induction m with
    | zero =>
      intro R hR
      have hRe : R = ∅ := Finset.card_eq_zero.mp (Nat.eq_zero_of_le_zero hR)
      subst hRe
      refine ⟨∅, ∅, Finset.Subset.rfl, by simp, by simp, by simp, ?_⟩
      rw [diskPly_lt_iff_of_pos _ hthresh]
      intro p
      have h0 : pointPly (fun x : (∅ : Finset ι) ↦ D x.1) p = 0 :=
        Nat.eq_zero_of_le_zero ((pointPly_le_card _ p).trans (by simp))
      rw [h0]; simpa using hthresh
    | succ m ih =>
      intro R hR
      by_cases hlow : (diskPly (fun x : R ↦ D x.1) : ℝ) < thresh
      · exact ⟨R, ∅, Finset.Subset.rfl, by simp, fun _ _ hnot ↦ (hnot ‹_›).elim, by simp, hlow⟩
      · rw [diskPly_lt_iff_of_pos _ hthresh] at hlow
        push Not at hlow
        obtain ⟨p, hp⟩ := hlow
        let C : Finset ι := R.filter (fun i ↦ p ∈ (D i).carrier)
        have hC_sub : C ⊆ R := Finset.filter_subset _ _
        have hC_card_eq : C.card = pointPly (fun x : R ↦ D x.1) p := by
          rw [pointPly_eq_card_disksAt]
          refine Finset.card_bij (fun i hi ↦ ⟨i, (Finset.mem_filter.mp hi).1⟩) ?_ ?_ ?_
          · intro i hi
            rw [mem_disksAt_iff]
            exact (Finset.mem_filter.mp hi).2
          · intro i₁ _ i₂ _ heq
            exact congrArg Subtype.val heq
          · rintro ⟨i, hiR⟩ hi
            rw [mem_disksAt_iff] at hi
            exact ⟨i, Finset.mem_filter.mpr ⟨hiR, hi⟩, rfl⟩
        have hC_ge : thresh ≤ (C.card : ℝ) := by rw [hC_card_eq]; exact hp
        have hC_pos : 0 < C.card := by
          have : (0 : ℝ) < (C.card : ℝ) := lt_of_lt_of_le hthresh hC_ge
          exact Nat.cast_pos.mp this
        have hC_clq : (diskIntersectionGraph D).IsClique (C : Set ι) := by
          intro i hi j hj hij
          rw [Finset.mem_coe] at hi hj
          exact diskIntersectionGraph_adj.mpr
            ⟨hij, ⟨p, (Finset.mem_filter.mp hi).2, (Finset.mem_filter.mp hj).2⟩⟩
        let R' : Finset ι := R \ C
        have hR'_card : R'.card ≤ m := by
          have h1 : R'.card + C.card = R.card := Finset.card_sdiff_add_card_eq_card hC_sub
          omega
        obtain ⟨Rem, S', hRem_sub, hS'_clq, hS'_cov, hS'_bound, hRem_ply⟩ := ih R' hR'_card
        have hRem_R : Rem ⊆ R := hRem_sub.trans Finset.sdiff_subset
        refine ⟨Rem, insert C S', hRem_R, ?_, ?_, ?_, hRem_ply⟩
        · intro K hK
          rcases Finset.mem_insert.mp hK with rfl | hKS'
          · exact hC_clq
          · exact hS'_clq K hKS'
        · intro i hiR hiRem
          by_cases hiC : i ∈ C
          · exact Finset.mem_biUnion.mpr ⟨C, Finset.mem_insert_self C S', hiC⟩
          · have hiR' : i ∈ R' := Finset.mem_sdiff.mpr ⟨hiR, hiC⟩
            rcases Finset.mem_biUnion.mp (hS'_cov i hiR' hiRem) with ⟨K, hKS', hiK⟩
            exact Finset.mem_biUnion.mpr ⟨K, Finset.mem_insert_of_mem hKS', hiK⟩
        · have hdisj : Disjoint (R' \ Rem) C := by
            rw [Finset.disjoint_left]
            intro i hi1 hi2
            exact (Finset.mem_sdiff.mp (Finset.mem_sdiff.mp hi1).1).2 hi2
          have hunion : (R' \ Rem) ∪ C = R \ Rem := by
            ext i
            simp only [Finset.mem_union, Finset.mem_sdiff, R']
            constructor
            · rintro (⟨⟨hiR, _⟩, hiRem⟩ | hiC)
              · exact ⟨hiR, hiRem⟩
              · exact ⟨hC_sub hiC, fun hm ↦ (Finset.mem_sdiff.mp (hRem_sub hm)).2 hiC⟩
            · rintro ⟨hiR, hiRem⟩
              by_cases hiC : i ∈ C
              · exact Or.inr hiC
              · exact Or.inl ⟨⟨hiR, hiC⟩, hiRem⟩
          have hcard_eq : (R \ Rem).card = (R' \ Rem).card + C.card := by
            rw [← hunion, Finset.card_union_of_disjoint hdisj]
          have hcard_ins : ((insert C S').card : ℝ) ≤ (S'.card : ℝ) + 1 := by
            exact_mod_cast Finset.card_insert_le C S'
          have hcard_r : ((R \ Rem).card : ℝ) = ((R' \ Rem).card : ℝ) + (C.card : ℝ) := by
            exact_mod_cast hcard_eq
          nlinarith
  obtain ⟨Rem, S_ply, _, hclq, hcov, hbound, hply⟩ :=
    haux (Fintype.card ι) Finset.univ (by simp)
  have hsdiff_le : ((Finset.univ \ Rem).card : ℝ) ≤ (Fintype.card ι : ℝ) := by
    exact_mod_cast (Finset.card_le_univ (Finset.univ \ Rem))
  exact ⟨Rem, S_ply, hclq, fun i hi ↦ hcov i (Finset.mem_univ i) hi, hbound.trans hsdiff_le, hply⟩

/-- **Degree pruning step (`main.tex:722-727`)**: Given a disk subset `U : Finset ι` and a positive
degree threshold `degThresh > 0`, removing all vertices of `G_U := diskIntersectionGraph (D|_U)`
with degree `> degThresh` leaves a subset `U' ⊆ U` whose maximum degree is `≤ degThresh`, whose
ply is `≤ diskPly (D|_U)`, and such that `|(U \ U')| * degThresh ≤ 2 * |E(G_U)|`. -/
theorem exists_degree_pruning_step {F : Set Plane} {M : ShortestPathMetric F} {ι : Type*}
    [DecidableEq ι] (D : ι → GeodesicDisk M) (U : Finset ι)
    (degThresh : ℝ) :
    ∃ (U' High : Finset ι),
      U' ⊆ U ∧ High ⊆ U ∧ U' = U \ High ∧
      (High.card : ℝ) * degThresh ≤
        2 * ((diskIntersectionGraph (fun x : U ↦ D x.1)).edgeSet.ncard : ℝ) ∧
      (diskPly (fun x : U' ↦ D x.1) ≤ diskPly (fun x : U ↦ D x.1)) ∧
      (∀ x : U', ((@SimpleGraph.degree _ (diskIntersectionGraph (fun y : U' ↦ D y.1)) x
        (Fintype.ofFinite _)) : ℝ) ≤ degThresh) := by
  classical
  let G_U := diskIntersectionGraph (fun x : U ↦ D x.1)
  let HighSub : Finset U :=
    Finset.univ.filter (fun x : U ↦
      degThresh < ((@SimpleGraph.degree _ G_U x (Fintype.ofFinite _)) : ℝ))
  let High : Finset ι := HighSub.image Subtype.val
  let U' : Finset ι := U \ High
  have hHigh_sub : High ⊆ U := by
    intro i hi
    rcases Finset.mem_image.mp hi with ⟨x, _, rfl⟩
    exact x.2
  have hHigh_card : High.card = HighSub.card :=
    Finset.card_image_of_injective _ Subtype.val_injective
  have hsum_deg : ∑ x : U, @SimpleGraph.degree _ G_U x (Fintype.ofFinite _) =
      2 * G_U.edgeSet.ncard := by
    have h1 := G_U.sum_degrees_eq_twice_card_edges
    have h2 : G_U.edgeSet.ncard = G_U.edgeFinset.card := by
      rw [← Set.ncard_coe_finset]; simp [SimpleGraph.coe_edgeFinset]
    have hdeg_eq : ∀ x : U, @SimpleGraph.degree _ G_U x (Fintype.ofFinite _) = G_U.degree x := by
      intro x; unfold SimpleGraph.degree; congr 1; ext y; simp [SimpleGraph.mem_neighborFinset]
    simp_rw [hdeg_eq]; rw [h2, h1]
  have hHigh_bound : (High.card : ℝ) * degThresh ≤ 2 * (G_U.edgeSet.ncard : ℝ) := by
    rw [hHigh_card]
    have h1 : (HighSub.card : ℝ) * degThresh ≤
        ∑ x ∈ HighSub, ((@SimpleGraph.degree _ G_U x (Fintype.ofFinite _)) : ℝ) := by
      calc (HighSub.card : ℝ) * degThresh
          = ∑ _x ∈ HighSub, degThresh := by simp
        _ ≤ ∑ x ∈ HighSub, ((@SimpleGraph.degree _ G_U x (Fintype.ofFinite _)) : ℝ) :=
            Finset.sum_le_sum fun x hx ↦ le_of_lt (Finset.mem_filter.mp hx).2
    have h2 : ∑ x ∈ HighSub, ((@SimpleGraph.degree _ G_U x (Fintype.ofFinite _)) : ℝ) ≤
        ∑ x : U, ((@SimpleGraph.degree _ G_U x (Fintype.ofFinite _)) : ℝ) :=
      Finset.sum_le_univ_sum_of_nonneg fun _ ↦ Nat.cast_nonneg _
    have h3 : ∑ x : U, ((@SimpleGraph.degree _ G_U x (Fintype.ofFinite _)) : ℝ) =
        2 * (G_U.edgeSet.ncard : ℝ) := by exact_mod_cast hsum_deg
    linarith
  have hU'_deg : ∀ x : U', ((@SimpleGraph.degree _ (diskIntersectionGraph (fun y : U' ↦ D y.1)) x
      (Fintype.ofFinite _)) : ℝ) ≤ degThresh := by
    intro x
    let G_U' := diskIntersectionGraph (fun y : U' ↦ D y.1)
    have hxU : x.1 ∈ U := (Finset.mem_sdiff.mp x.2).1
    have hx_notH : x.1 ∉ High := (Finset.mem_sdiff.mp x.2).2
    have hdeg_le : @SimpleGraph.degree _ G_U' x (Fintype.ofFinite _) ≤
        @SimpleGraph.degree _ G_U ⟨x.1, hxU⟩ (Fintype.ofFinite _) := by
      rw [← SimpleGraph.card_neighborFinset_eq_degree, ← SimpleGraph.card_neighborFinset_eq_degree]
      refine Finset.card_le_card_of_injOn (fun y : U' ↦ (⟨y.1, (Finset.mem_sdiff.mp y.2).1⟩ : U))
        ?_ ?_
      · intro y hy
        rw [Finset.mem_coe, SimpleGraph.mem_neighborFinset] at hy ⊢
        have hy' := diskIntersectionGraph_adj.mp hy
        exact diskIntersectionGraph_adj.mpr
          ⟨fun h ↦ hy'.1 (Subtype.ext (congrArg (Subtype.val : U → ι) h)), hy'.2⟩
      · intro y₁ _ y₂ _ heq
        exact Subtype.ext (congrArg (Subtype.val : U → ι) heq)
    have hx_not_sub : (⟨x.1, hxU⟩ : U) ∉ HighSub := fun hm ↦
      hx_notH (Finset.mem_image_of_mem Subtype.val hm)
    have hx_le : ((@SimpleGraph.degree _ G_U ⟨x.1, hxU⟩ (Fintype.ofFinite _)) : ℝ) ≤ degThresh := by
      by_contra hgt
      exact hx_not_sub (Finset.mem_filter.mpr ⟨Finset.mem_univ _, not_le.mp hgt⟩)
    exact (Nat.cast_le.mpr hdeg_le).trans hx_le
  exact ⟨U', High, Finset.sdiff_subset, hHigh_sub, rfl, hHigh_bound,
    diskPly_mono_subset D Finset.sdiff_subset, hU'_deg⟩

/-- Helper: adding singleton cliques for a finite vertex subset `High` preserves the clique and
coverage invariants while adding at most `High.card` cliques. -/
private lemma add_singletons_to_cliques {ι : Type*} [DecidableEq ι] {G : SimpleGraph ι}
    {U U' High : Finset ι} (hU' : U' = U \ High)
    {S : Finset (Finset ι)}
    (hclq : ∀ C ∈ S, G.IsClique (C : Set ι))
    (hcov : ∀ i : ι, i ∉ U → i ∈ S.biUnion id) :
    let S' : Finset (Finset ι) := S ∪ High.image (fun i ↦ ({i} : Finset ι))
    (∀ C ∈ S', G.IsClique (C : Set ι)) ∧
    (∀ i : ι, i ∉ U' → i ∈ S'.biUnion id) ∧
    S'.card ≤ S.card + High.card := by
  classical
  intro S'
  refine ⟨?_, ?_, (Finset.card_union_le _ _).trans (Nat.add_le_add_left Finset.card_image_le _)⟩
  · intro C hC
    rcases Finset.mem_union.mp hC with hC1 | hC2
    · exact hclq C hC1
    · rcases Finset.mem_image.mp hC2 with ⟨i, _, rfl⟩
      simp
  · intro i hi
    by_cases hiU : i ∈ U
    · have hiH : i ∈ High := by
        rw [hU', Finset.mem_sdiff] at hi
        by_contra hnot; exact hi ⟨hiU, hnot⟩
      exact Finset.mem_biUnion.mpr
        ⟨{i}, Finset.mem_union_right _ (Finset.mem_image_of_mem _ hiH), Finset.mem_singleton_self _⟩
    · rcases Finset.mem_biUnion.mp (hcov i hiU) with ⟨C, hCS, hiC⟩
      exact Finset.mem_biUnion.mpr ⟨C, Finset.mem_union_left _ hCS, hiC⟩

/-- Helper: `diskIntersectionGraph (fun x : U ↦ D x.1)` is definitionally equal to
`(diskIntersectionGraph D).induce (U : Set ι)`. -/
private lemma diskIntersectionGraph_restrict_eq_induce {F : Set Plane} {M : ShortestPathMetric F}
    {ι : Type*} (D : ι → GeodesicDisk M) (U : Finset ι) :
    diskIntersectionGraph (fun x : U ↦ D x.1) = (diskIntersectionGraph D).induce (U : Set ι) := by
  ext x y
  rw [diskIntersectionGraph_adj, SimpleGraph.induce_adj, diskIntersectionGraph_adj,
    ne_eq, Subtype.ext_iff]

/-- Helper: real-power algebra for taking square roots of `16 * n ^ e`. -/
private lemma sqrt_sixteen_mul_rpow {n e : ℝ} (hn : 0 < n) :
    Real.sqrt (16 * n ^ e) = 4 * n ^ (e / 2) := by
  rw [Real.sqrt_mul (by norm_num : (0 : ℝ) ≤ 16),
    show Real.sqrt (16 : ℝ) = 4 by
      rw [show (16 : ℝ) = 4 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)],
    Real.sqrt_eq_rpow, ← Real.rpow_mul (le_of_lt hn)]
  congr 2; ring

/-- Helper: `n / ((1 / 4) * n ^ e) = 4 * n ^ (1 - e)` for `0 < n`. -/
private lemma div_quarter_rpow {n e : ℝ} (hn : 0 < n) :
    n / ((1 / 4 : ℝ) * n ^ e) = 4 * n ^ (1 - e) := by
  have h1 : n / n ^ e = n ^ (1 - e) := by
    conv_lhs => arg 1; rw [← Real.rpow_one n]
    rw [← Real.rpow_sub hn]
  rw [show n / ((1 / 4 : ℝ) * n ^ e) = 4 * (n / n ^ e) by ring, h1]

/-! ### 2. Proposition 2.3 (`O(n^{4/5})`) and Single Bootstrapping (`O(n^{10/13})`) -/

/-- Explicit constant for Proposition 2.3 (`O(n^{4/5})`). -/
noncomputable def prop23Const : ℝ := 5 + 4 * leeSeparatorConst

/-- `prop23Const` is strictly positive. -/
theorem prop23Const_pos : 0 < prop23Const := by
  unfold prop23Const
  have := leeSeparatorConst_pos
  linarith

/-- **Proposition 2.3 (`main.tex:700-704`)**: Every intersection graph of `n` geodesic disks in a
well-behaved shortest-path metric admits a `2/3`-balanced clique-based separator consisting of at
most `prop23Const * n^(4/5)` cliques. -/
theorem proposition_2_3_separator :
    ∃ C : ℝ, 0 < C ∧
      ∀ {F : Set Plane} {M : ShortestPathMetric F} (_ : IsWellBehavedMetric M)
        {ι : Type*} [Fintype ι] [DecidableEq ι] (D : ι → GeodesicDisk M),
        ∃ S : Finset (Finset ι),
          IsBalancedCliqueSeparator (diskIntersectionGraph D) S ∧
          (S.card : ℝ) ≤ C * (Fintype.card ι : ℝ) ^ ((4 : ℝ) / 5) := by
  refine ⟨prop23Const, prop23Const_pos, ?_⟩
  intro F M hM ι _ _ D
  classical
  by_cases hn0 : Fintype.card ι = 0
  · have : IsEmpty ι := Fintype.card_eq_zero_iff.mp hn0
    refine ⟨∅, ⟨by simp, fun comp ↦ ?_⟩, by simp⟩
    obtain ⟨⟨v, _⟩, _⟩ := comp.nonempty_supp
    exact IsEmpty.elim ‹IsEmpty ι› v
  · have hn_ge1 : (1 : ℝ) ≤ (Fintype.card ι : ℝ) :=
      Nat.one_le_cast.mpr (Nat.pos_of_ne_zero hn0)
    set nR : ℝ := (Fintype.card ι : ℝ)
    have hn_pos : 0 < nR := by linarith
    have hthresh_pos : 0 < (1 / 4 : ℝ) * nR ^ ((1 : ℝ) / 5) := by positivity
    obtain ⟨Rem, S_ply, hclq_ply, hcov_ply, hbound_ply, hply_Rem⟩ :=
      exists_ply_reduction_cliques D hthresh_pos
    have hS_ply_le : (S_ply.card : ℝ) ≤ 4 * nR ^ ((4 : ℝ) / 5) := by
      have hdiv : (S_ply.card : ℝ) ≤ nR / ((1 / 4 : ℝ) * nR ^ ((1 : ℝ) / 5)) :=
        (le_div_iff₀ hthresh_pos).mpr hbound_ply
      have heq : nR / ((1 / 4 : ℝ) * nR ^ ((1 : ℝ) / 5)) = 4 * nR ^ ((4 : ℝ) / 5) := by
        rw [div_quarter_rpow hn_pos]; congr 2; norm_num
      rwa [heq] at hdiv
    let D₁ : Rem → GeodesicDisk M := fun x ↦ D x.1
    have hcard_Rem : (Fintype.card Rem : ℝ) ≤ nR := by
      rw [Fintype.card_coe]; exact Nat.cast_le.mpr (Finset.card_le_univ Rem)
    have hE₁ := lemma_2_2_subquadratic hM D₁ hn_ge1 hcard_Rem (by norm_num) hply_Rem
    rw [sqrt_four_div_crossingConst] at hE₁
    have hexp_eq : ((3 : ℝ) + (1 : ℝ) / 5) / 2 = (8 : ℝ) / 5 := by norm_num
    rw [hexp_eq] at hE₁
    obtain ⟨T, hT_sep, hT_card⟩ := exists_balanced_separator_diskIntersectionGraph hM D₁
    rw [diskIntersectionGraph_restrict_eq_induce] at hT_sep
    obtain ⟨hfinal_sep, hfinal_card⟩ :=
      isBalancedCliqueSeparator_of_preCliques_and_subSep hclq_ply hcov_ply hT_sep
    refine ⟨S_ply ∪ T.image (fun x : Rem ↦ ({x.1} : Finset ι)), hfinal_sep, ?_⟩
    have hsqrt_E₁ : Real.sqrt ((diskIntersectionGraph D₁).edgeSet.ncard : ℝ) ≤
        4 * nR ^ ((4 : ℝ) / 5) := by
      have h1 := Real.sqrt_le_sqrt hE₁
      rw [sqrt_sixteen_mul_rpow hn_pos] at h1
      simpa only [show ((8 : ℝ) / 5) / 2 = (4 : ℝ) / 5 by norm_num] using h1
    have hT_le : (T.card : ℝ) ≤ (4 * leeSeparatorConst + 1) * nR ^ ((4 : ℝ) / 5) := by
      have hlee_pos := leeSeparatorConst_pos
      have h1_le : (1 : ℝ) ≤ nR ^ ((4 : ℝ) / 5) := Real.one_le_rpow hn_ge1 (by norm_num)
      nlinarith
    have hfc_r : ((S_ply ∪ T.image (fun x : Rem ↦ ({x.1} : Finset ι))).card : ℝ) ≤
        (S_ply.card : ℝ) + (T.card : ℝ) := by exact_mod_cast hfinal_card
    unfold prop23Const
    linarith

/-- Explicit constant for the single bootstrapping bound (`O(n^{10/13})`). -/
noncomputable def singleBootstrapConst : ℝ := 37 + 4 * leeSeparatorConst

/-- `singleBootstrapConst` is strictly positive. -/
theorem singleBootstrapConst_pos : 0 < singleBootstrapConst := by
  unfold singleBootstrapConst
  have := leeSeparatorConst_pos
  linarith

/-- **Basic bootstrapping bound (`main.tex:718-767`)**: Applying one round of degree pruning
(`α = 3/13`, `β = 11/13`) improves the balanced clique-based separator size to
`singleBootstrapConst * n^(10/13)`. -/
theorem separator_single_bootstrap :
    ∃ C : ℝ, 0 < C ∧
      ∀ {F : Set Plane} {M : ShortestPathMetric F} (_ : IsWellBehavedMetric M)
        {ι : Type*} [Fintype ι] [DecidableEq ι] (D : ι → GeodesicDisk M),
        ∃ S : Finset (Finset ι),
          IsBalancedCliqueSeparator (diskIntersectionGraph D) S ∧
          (S.card : ℝ) ≤ C * (Fintype.card ι : ℝ) ^ ((10 : ℝ) / 13) := by
  refine ⟨singleBootstrapConst, singleBootstrapConst_pos, ?_⟩
  intro F M hM ι _ _ D
  classical
  by_cases hn0 : Fintype.card ι = 0
  · have : IsEmpty ι := Fintype.card_eq_zero_iff.mp hn0
    refine ⟨∅, ⟨by simp, fun comp ↦ ?_⟩, by simp⟩
    obtain ⟨⟨v, _⟩, _⟩ := comp.nonempty_supp
    exact IsEmpty.elim ‹IsEmpty ι› v
  · have hn_ge1 : (1 : ℝ) ≤ (Fintype.card ι : ℝ) :=
      Nat.one_le_cast.mpr (Nat.pos_of_ne_zero hn0)
    set nR : ℝ := (Fintype.card ι : ℝ)
    have hn_pos : 0 < nR := by linarith
    have hthresh_pos : 0 < (1 / 4 : ℝ) * nR ^ ((3 : ℝ) / 13) := by positivity
    obtain ⟨Rem₁, S_ply, hclq_ply, hcov_ply, hbound_ply, hply_Rem₁⟩ :=
      exists_ply_reduction_cliques D hthresh_pos
    have hS_ply_le : (S_ply.card : ℝ) ≤ 4 * nR ^ ((10 : ℝ) / 13) := by
      have hdiv : (S_ply.card : ℝ) ≤ nR / ((1 / 4 : ℝ) * nR ^ ((3 : ℝ) / 13)) :=
        (le_div_iff₀ hthresh_pos).mpr hbound_ply
      have heq : nR / ((1 / 4 : ℝ) * nR ^ ((3 : ℝ) / 13)) = 4 * nR ^ ((10 : ℝ) / 13) := by
        rw [div_quarter_rpow hn_pos]; congr 2; norm_num
      rwa [heq] at hdiv
    let D₁ : Rem₁ → GeodesicDisk M := fun x ↦ D x.1
    have hcard_Rem₁ : (Fintype.card Rem₁ : ℝ) ≤ nR := by
      rw [Fintype.card_coe]; exact Nat.cast_le.mpr (Finset.card_le_univ Rem₁)
    have hE₁ := lemma_2_2_subquadratic hM D₁ hn_ge1 hcard_Rem₁ (by norm_num) hply_Rem₁
    rw [sqrt_four_div_crossingConst, show ((3 : ℝ) + (3 : ℝ) / 13) / 2 = (21 : ℝ) / 13 by norm_num]
      at hE₁
    have hdeg_pos : 0 < nR ^ ((11 : ℝ) / 13) := Real.rpow_pos_of_pos hn_pos _
    obtain ⟨Rem₂, High, _, _, hRem₂_eq, hHigh_bound, hply_le, hdeg_Rem₂⟩ :=
      exists_degree_pruning_step D Rem₁ (nR ^ ((11 : ℝ) / 13))
    have hHigh_le : (High.card : ℝ) ≤ 32 * nR ^ ((10 : ℝ) / 13) := by
      have h1 : (High.card : ℝ) * nR ^ ((11 : ℝ) / 13) ≤ 32 * nR ^ ((21 : ℝ) / 13) := by linarith
      have h2 : (High.card : ℝ) ≤ 32 * nR ^ ((21 : ℝ) / 13) / nR ^ ((11 : ℝ) / 13) :=
        (le_div_iff₀ hdeg_pos).mpr h1
      have h3 : 32 * nR ^ ((21 : ℝ) / 13) / nR ^ ((11 : ℝ) / 13) = 32 * nR ^ ((10 : ℝ) / 13) := by
        rw [mul_div_assoc, ← Real.rpow_sub hn_pos]; congr 2; norm_num
      rwa [h3] at h2
    obtain ⟨hclq₂, hcov₂, hcard₂⟩ := add_singletons_to_cliques hRem₂_eq hclq_ply hcov_ply
    let D₂ : Rem₂ → GeodesicDisk M := fun x ↦ D x.1
    have hcard_Rem₂ : (Fintype.card Rem₂ : ℝ) ≤ nR := by
      rw [Fintype.card_coe]; exact Nat.cast_le.mpr (Finset.card_le_univ Rem₂)
    have hply_Rem₂ : (diskPly D₂ : ℝ) < (1 / 4 : ℝ) * nR ^ ((3 : ℝ) / 13) :=
      lt_of_le_of_lt (Nat.cast_le.mpr hply_le) hply_Rem₁
    have hE₂ := lemma_2_4_subquadratic_better hM D₂ hn_ge1 hcard_Rem₂ (by norm_num) (by norm_num)
      hply_Rem₂ hdeg_Rem₂
    rw [sqrt_four_div_crossingConst,
      show (1 : ℝ) + ((3 : ℝ) / 13 + (11 : ℝ) / 13) / 2 = (20 : ℝ) / 13 by norm_num] at hE₂
    obtain ⟨T, hT_sep, hT_card⟩ := exists_balanced_separator_diskIntersectionGraph hM D₂
    rw [diskIntersectionGraph_restrict_eq_induce] at hT_sep
    obtain ⟨hfinal_sep, hfinal_card⟩ :=
      isBalancedCliqueSeparator_of_preCliques_and_subSep hclq₂ hcov₂ hT_sep
    refine ⟨_, hfinal_sep, ?_⟩
    have hsqrt_E₂ : Real.sqrt ((diskIntersectionGraph D₂).edgeSet.ncard : ℝ) ≤
        4 * nR ^ ((10 : ℝ) / 13) := by
      have h1 := Real.sqrt_le_sqrt hE₂
      rw [sqrt_sixteen_mul_rpow hn_pos] at h1
      simpa only [show ((20 : ℝ) / 13) / 2 = (10 : ℝ) / 13 by norm_num] using h1
    have hT_le : (T.card : ℝ) ≤ (4 * leeSeparatorConst + 1) * nR ^ ((10 : ℝ) / 13) := by
      have hlee_pos := leeSeparatorConst_pos
      have h1_le : (1 : ℝ) ≤ nR ^ ((10 : ℝ) / 13) := Real.one_le_rpow hn_ge1 (by norm_num)
      nlinarith
    have hcard₂_r : ((S_ply ∪ High.image (fun i ↦ ({i} : Finset ι))).card : ℝ) ≤
        (S_ply.card : ℝ) + (High.card : ℝ) := by exact_mod_cast hcard₂
    have hfc_r :
        (((S_ply ∪ High.image (fun i ↦ ({i} : Finset ι))) ∪
          T.image (fun x : Rem₂ ↦ ({x.1} : Finset ι))).card : ℝ) ≤
        ((S_ply ∪ High.image (fun i ↦ ({i} : Finset ι))).card : ℝ) + (T.card : ℝ) := by
      exact_mod_cast hfinal_card
    unfold singleBootstrapConst
    linarith

/-! ### 3. Theorem 2.5 (`\label{thm:separator}`, Repeated Bootstrapping to `O(n^{3/4+ε})`) -/

/-- Explicit constant `C(ε)` for Theorem 2.5 (`O_ε(n^{3/4 + ε})`). -/
noncomputable def separatorConst (ε : ℝ) : ℝ :=
  5 + 32 * (max 2 (Nat.ceil (1 / ε)) : ℝ) + 4 * leeSeparatorConst

/-- `separatorConst ε` is strictly positive for all `ε : ℝ`. -/
theorem separatorConst_pos (ε : ℝ) : 0 < separatorConst ε := by
  unfold separatorConst
  have hlee := leeSeparatorConst_pos
  have hk : (0 : ℝ) ≤ (max 2 (Nat.ceil (1 / ε)) : ℝ) := by positivity
  linarith

/-- Explicit-constant form of **Theorem 2.5**: for every `ε > 0` and
every finite family `D` of geodesic disks in a well-behaved shortest-path metric `M`,
`diskIntersectionGraph D` admits a `2/3`-balanced clique-based separator of size at most
`separatorConst ε * n^(3/4 + ε)`. -/
theorem theorem_2_5_separator_explicit {ε : ℝ} (hε : 0 < ε)
    {F : Set Plane} {M : ShortestPathMetric F} (hM : IsWellBehavedMetric M)
    {ι : Type*} [Fintype ι] [DecidableEq ι] (D : ι → GeodesicDisk M) :
    ∃ S : Finset (Finset ι),
      IsBalancedCliqueSeparator (diskIntersectionGraph D) S ∧
      (S.card : ℝ) ≤ separatorConst ε * (Fintype.card ι : ℝ) ^ ((3 : ℝ) / 4 + ε) := by
  classical
  by_cases hn0 : Fintype.card ι = 0
  · have : IsEmpty ι := Fintype.card_eq_zero_iff.mp hn0
    refine ⟨∅, ⟨by simp, fun comp ↦ ?_⟩, ?_⟩
    · obtain ⟨⟨v, _⟩, _⟩ := comp.nonempty_supp
      exact IsEmpty.elim ‹IsEmpty ι› v
    · simp only [Finset.card_empty, Nat.cast_zero, hn0]
      exact mul_nonneg (le_of_lt (separatorConst_pos ε))
        (Real.rpow_nonneg (le_refl 0) _)
  · have hn_ge1 : (1 : ℝ) ≤ (Fintype.card ι : ℝ) :=
      Nat.one_le_cast.mpr (Nat.pos_of_ne_zero hn0)
    set nR : ℝ := (Fintype.card ι : ℝ)
    have hn_pos : 0 < nR := by linarith
    let k : ℕ := max 2 (Nat.ceil (1 / ε))
    have hk_ge2 : 2 ≤ k := le_max_left _ _
    have hk_ge_inv : 1 / ε ≤ (k : ℝ) :=
      (Nat.le_ceil (1 / ε)).trans (Nat.cast_le.mpr (le_max_right _ _))
    have h2k_ge4 : (4 : ℝ) ≤ (2 : ℝ) ^ k := by
      have hnat : 2 ^ 2 ≤ 2 ^ k := Nat.pow_le_pow_right (by norm_num) hk_ge2
      exact_mod_cast hnat
    have hden_pos : (0 : ℝ) < 4 * (2 : ℝ) ^ k - 3 := by linarith
    let α₁ : ℝ := ((2 : ℝ) ^ k - 1) / (4 * (2 : ℝ) ^ k - 3)
    have hα₁_pos : 0 < α₁ := div_pos (by linarith) hden_pos
    have h1_sub_3α₁ : 1 - 3 * α₁ = (2 : ℝ) ^ k / (4 * (2 : ℝ) ^ k - 3) := by
      dsimp only [α₁]
      apply mul_right_cancel₀ (ne_of_gt hden_pos)
      rw [sub_mul, mul_assoc, div_mul_cancel₀ _ (ne_of_gt hden_pos),
        div_mul_cancel₀ _ (ne_of_gt hden_pos)]
      ring
    have h1_sub_α₁_pos : 0 < 1 - α₁ := by
      dsimp only [α₁]
      rw [sub_pos, div_lt_one hden_pos]
      linarith
    have h1_sub_α₁_le : 1 - α₁ ≤ (3 : ℝ) / 4 + ε := by
      have hdiff : (1 - α₁) - (3 : ℝ) / 4 = 1 / (4 * (4 * (2 : ℝ) ^ k - 3)) := by
        dsimp only [α₁]
        have h4d : (4 : ℝ) * (4 * (2 : ℝ) ^ k - 3) ≠ 0 := by positivity
        apply mul_right_cancel₀ h4d
        rw [div_mul_cancel₀ _ h4d]
        have hmul : α₁ * (4 * (4 * (2 : ℝ) ^ k - 3)) = 4 * ((2 : ℝ) ^ k - 1) := by
          dsimp only [α₁]
          rw [show (4 : ℝ) * (4 * (2 : ℝ) ^ k - 3) = (4 * (2 : ℝ) ^ k - 3) * 4 by ring,
            ← mul_assoc, div_mul_cancel₀ _ (ne_of_gt hden_pos)]
          ring
        linarith
      have h2k_gt_k : (k : ℝ) < (2 : ℝ) ^ k := by exact_mod_cast Nat.lt_two_pow_self (n := k)
      have h4den_gt : 1 / ε < 4 * (4 * (2 : ℝ) ^ k - 3) := by linarith
      have hinv_lt : 1 / (4 * (4 * (2 : ℝ) ^ k - 3)) < ε := by
        rw [div_lt_iff₀ (by positivity)]
        have h1 : 1 < ε * (4 * (4 * (2 : ℝ) ^ k - 3)) := by
          have := (div_lt_iff₀ hε).mp h4den_gt
          linarith
        linarith
      linarith
    -- Uniform degree-exponent sequence `β j = 3 * α₁ + (1 - 3 * α₁) / 2^j`:
    let β : ℕ → ℝ := fun j ↦ 3 * α₁ + (1 - 3 * α₁) / (2 : ℝ) ^ j
    have hβ0 : β 0 = 1 := by simp [β]
    have hβ_pos : ∀ j : ℕ, 0 < β j := fun j ↦ by
      dsimp only [β]
      rw [h1_sub_3α₁]
      have h1 : 0 < (2 : ℝ) ^ k / (4 * (2 : ℝ) ^ k - 3) / (2 : ℝ) ^ j := by positivity
      linarith
    have hβ_step : ∀ j : ℕ, 1 + (α₁ + β j) / 2 - β (j + 1) = 1 - α₁ := fun j ↦ by
      dsimp only [β]
      rw [pow_succ]
      have h2j : (2 : ℝ) ^ j ≠ 0 := pow_ne_zero j (by norm_num)
      field_simp [h2j]
      ring
    have hβ_term : (2 + α₁ + β (k - 1)) / 4 = 1 - α₁ := by
      dsimp only [β]
      rw [h1_sub_3α₁]
      have hpow : (2 : ℝ) ^ k = (2 : ℝ) ^ (k - 1) * 2 := by
        conv_lhs => rw [show k = (k - 1) + 1 by omega, pow_succ]
      have h2km1 : (2 : ℝ) ^ (k - 1) ≠ 0 := pow_ne_zero _ (by norm_num)
      have hdiv2 : (2 : ℝ) ^ k / (4 * (2 : ℝ) ^ k - 3) / (2 : ℝ) ^ (k - 1) =
          2 / (4 * (2 : ℝ) ^ k - 3) := by
        rw [hpow, div_div, mul_comm (4 * ((2 : ℝ) ^ (k - 1) * 2) - 3),
          ← div_div, mul_div_cancel_left₀ _ h2km1]
      rw [hdiv2]
      apply mul_right_cancel₀ (ne_of_gt hden_pos)
      have hα_mul : α₁ * (4 * (2 : ℝ) ^ k - 3) = (2 : ℝ) ^ k - 1 :=
        div_mul_cancel₀ _ (ne_of_gt hden_pos)
      have h2_mul : (2 / (4 * (2 : ℝ) ^ k - 3)) * (4 * (2 : ℝ) ^ k - 3) = 2 :=
        div_mul_cancel₀ _ (ne_of_gt hden_pos)
      linarith
    -- Induction over `j = 0, ..., k - 1`: maintain ply `< (1/4) n^α₁` and max degree `≤ n^(β j)`.
    have hboot : ∀ j : ℕ,
        ∃ (U : Finset ι) (S : Finset (Finset ι)),
          (∀ C ∈ S, (diskIntersectionGraph D).IsClique (C : Set ι)) ∧
          (∀ i : ι, i ∉ U → i ∈ S.biUnion id) ∧
          (S.card : ℝ) ≤ (4 + 32 * (j : ℝ)) * nR ^ (1 - α₁) ∧
          (diskPly (fun x : U ↦ D x.1) : ℝ) < (1 / 4 : ℝ) * nR ^ α₁ ∧
          (∀ x : U, ((@SimpleGraph.degree _ (diskIntersectionGraph (fun y : U ↦ D y.1)) x
            (Fintype.ofFinite _)) : ℝ) ≤ nR ^ (β j)) := by
      intro j
      induction j with
      | zero =>
        have hthresh_pos : 0 < (1 / 4 : ℝ) * nR ^ α₁ := by positivity
        obtain ⟨U₀, S₀, hclq₀, hcov₀, hbound₀, hply₀⟩ :=
          exists_ply_reduction_cliques D hthresh_pos
        have hS₀_le : (S₀.card : ℝ) ≤ 4 * nR ^ (1 - α₁) := by
          have hdiv : (S₀.card : ℝ) ≤ nR / ((1 / 4 : ℝ) * nR ^ α₁) :=
            (le_div_iff₀ hthresh_pos).mpr hbound₀
          rwa [div_quarter_rpow hn_pos] at hdiv
        refine ⟨U₀, S₀, hclq₀, hcov₀, by simpa using hS₀_le, hply₀, fun x ↦ ?_⟩
        rw [hβ0, Real.rpow_one]
        have h1 : @SimpleGraph.degree _ (diskIntersectionGraph (fun y : U₀ ↦ D y.1)) x
            (Fintype.ofFinite _) ≤ Fintype.card U₀ := by
          unfold SimpleGraph.degree
          exact (Finset.card_le_univ _).trans_eq Finset.card_univ
        have h2 : Fintype.card U₀ ≤ Fintype.card ι := by
          rw [Fintype.card_coe]; exact Finset.card_le_univ U₀
        exact Nat.cast_le.mpr (h1.trans h2)
      | succ j ih =>
        obtain ⟨U, S, hclq, hcov, hS_le, hply, hdeg⟩ := ih
        let D_U : U → GeodesicDisk M := fun x ↦ D x.1
        have hcard_U : (Fintype.card U : ℝ) ≤ nR := by
          rw [Fintype.card_coe]; exact Nat.cast_le.mpr (Finset.card_le_univ U)
        have hE := lemma_2_4_subquadratic_better hM D_U hn_ge1 hcard_U
          (le_of_lt hα₁_pos) (le_of_lt (hβ_pos j)) hply hdeg
        rw [sqrt_four_div_crossingConst] at hE
        have hdeg_next_pos : 0 < nR ^ (β (j + 1)) := Real.rpow_pos_of_pos hn_pos _
        obtain ⟨U', High, _, _, hU'_eq, hHigh_bound, hply_le, hdeg'⟩ :=
          exists_degree_pruning_step D U (nR ^ (β (j + 1)))
        have hHigh_le : (High.card : ℝ) ≤ 32 * nR ^ (1 - α₁) := by
          have h1 : (High.card : ℝ) * nR ^ (β (j + 1)) ≤ 32 * nR ^ (1 + (α₁ + β j) / 2) := by
            linarith
          have h2 : (High.card : ℝ) ≤ 32 * nR ^ (1 + (α₁ + β j) / 2) / nR ^ (β (j + 1)) :=
            (le_div_iff₀ hdeg_next_pos).mpr h1
          have h3 : 32 * nR ^ (1 + (α₁ + β j) / 2) / nR ^ (β (j + 1)) = 32 * nR ^ (1 - α₁) := by
            rw [mul_div_assoc, ← Real.rpow_sub hn_pos, hβ_step j]
          rwa [h3] at h2
        obtain ⟨hclq', hcov', hcard'⟩ := add_singletons_to_cliques hU'_eq hclq hcov
        refine ⟨U', S ∪ High.image (fun i ↦ ({i} : Finset ι)), hclq', hcov', ?_,
          lt_of_le_of_lt (Nat.cast_le.mpr hply_le) hply, hdeg'⟩
        have hcard'_r : ((S ∪ High.image (fun i ↦ ({i} : Finset ι))).card : ℝ) ≤
            (S.card : ℝ) + (High.card : ℝ) := by exact_mod_cast hcard'
        push_cast
        linarith
    obtain ⟨U, S, hclq, hcov, hS_le, hply, hdeg⟩ := hboot (k - 1)
    let D_U : U → GeodesicDisk M := fun x ↦ D x.1
    have hcard_U : (Fintype.card U : ℝ) ≤ nR := by
      rw [Fintype.card_coe]; exact Nat.cast_le.mpr (Finset.card_le_univ U)
    have hE := lemma_2_4_subquadratic_better hM D_U hn_ge1 hcard_U
      (le_of_lt hα₁_pos) (le_of_lt (hβ_pos (k - 1))) hply hdeg
    rw [sqrt_four_div_crossingConst] at hE
    obtain ⟨T, hT_sep, hT_card⟩ := exists_balanced_separator_diskIntersectionGraph hM D_U
    rw [diskIntersectionGraph_restrict_eq_induce] at hT_sep
    obtain ⟨hfinal_sep, hfinal_card⟩ :=
      isBalancedCliqueSeparator_of_preCliques_and_subSep hclq hcov hT_sep
    refine ⟨S ∪ T.image (fun x : U ↦ ({x.1} : Finset ι)), hfinal_sep, ?_⟩
    have hsqrt_E : Real.sqrt ((diskIntersectionGraph D_U).edgeSet.ncard : ℝ) ≤
        4 * nR ^ (1 - α₁) := by
      have h1 := Real.sqrt_le_sqrt hE
      rw [sqrt_sixteen_mul_rpow hn_pos] at h1
      have hexp : (1 + (α₁ + β (k - 1)) / 2) / 2 = 1 - α₁ := by linarith [hβ_term]
      rwa [hexp] at h1
    have hT_le : (T.card : ℝ) ≤ (4 * leeSeparatorConst + 1) * nR ^ (1 - α₁) := by
      have hlee := leeSeparatorConst_pos
      have h1_le : (1 : ℝ) ≤ nR ^ (1 - α₁) := Real.one_le_rpow hn_ge1 (le_of_lt h1_sub_α₁_pos)
      nlinarith
    have hfc_r : ((S ∪ T.image (fun x : U ↦ ({x.1} : Finset ι))).card : ℝ) ≤
        (S.card : ℝ) + (T.card : ℝ) := by exact_mod_cast hfinal_card
    have hkm1_le : ((k - 1 : ℕ) : ℝ) ≤ (k : ℝ) := Nat.cast_le.mpr (Nat.sub_le k 1)
    have hrpow_le : nR ^ (1 - α₁) ≤ nR ^ ((3 : ℝ) / 4 + ε) :=
      Real.rpow_le_rpow_of_exponent_le hn_ge1 h1_sub_α₁_le
    have hS_total : ((S ∪ T.image (fun x : U ↦ ({x.1} : Finset ι))).card : ℝ) ≤
        separatorConst ε * nR ^ (1 - α₁) := by
      have hpos_rpow : 0 ≤ nR ^ (1 - α₁) := Real.rpow_nonneg (le_of_lt hn_pos) _
      have hcoef : 4 + 32 * ((k - 1 : ℕ) : ℝ) + (4 * leeSeparatorConst + 1) ≤ separatorConst ε := by
        unfold separatorConst
        have hk_eq : (k : ℝ) = max (2 : ℝ) (Nat.ceil (1 / ε) : ℝ) := by
          dsimp only [k]; rw [Nat.cast_max]; norm_num
        rw [← hk_eq]
        linarith
      nlinarith
    exact hS_total.trans (mul_le_mul_of_nonneg_left hrpow_le (le_of_lt (separatorConst_pos ε)))

/-- **Theorem 2.5 (`\label{thm:separator}`, `main.tex:779-783`)**: For every `ε > 0`, there exists
a constant `C > 0` (depending only on `ε`) such that for every well-behaved shortest-path metric
`M` on a closed path-connected `F ⊆ ℝ²` and every finite collection `D` of `n` geodesic disks,
`diskIntersectionGraph D` has a `2/3`-balanced clique-based separator consisting of at most
`C * n^(3/4 + ε)` cliques. -/
theorem theorem_2_5_separator {ε : ℝ} (hε : 0 < ε) :
    ∃ C : ℝ, 0 < C ∧
      ∀ {F : Set Plane} {M : ShortestPathMetric F} (_ : IsWellBehavedMetric M)
        {ι : Type*} [Fintype ι] [DecidableEq ι] (D : ι → GeodesicDisk M),
        ∃ S : Finset (Finset ι),
          IsBalancedCliqueSeparator (diskIntersectionGraph D) S ∧
          (S.card : ℝ) ≤ C * (Fintype.card ι : ℝ) ^ ((3 : ℝ) / 4 + ε) :=
  ⟨separatorConst ε, separatorConst_pos ε,
    fun {_ _} hM {_ _ _} D ↦ theorem_2_5_separator_explicit hε hM D⟩

/-! ### 4. Recursive Clique-Separator Tree -/

/-- A recursive `2/3`-balanced clique-based separator tree for the induced subgraph of `G` on a
finite vertex subset `U : Finset V`, bottoming out at leaves of size `≤ 1`. -/
inductive CliqueSeparatorTree {V : Type*} [DecidableEq V] (G : SimpleGraph V) :
    Finset V → Type _
  | leaf (U : Finset V) (hU : U.card ≤ 1) : CliqueSeparatorTree G U
  | node (U : Finset V) (hU : 2 ≤ U.card) (S : Finset (Finset V)) (A B : Finset V)
      (hclq : ∀ C ∈ S, G.IsClique (C : Set V))
      (hsub : S.biUnion id ⊆ U)
      (hAB : Disjoint A B)
      (hAS : Disjoint A (S.biUnion id))
      (hBS : Disjoint B (S.biUnion id))
      (hcov : A ∪ B ∪ S.biUnion id = U)
      (hnoedge : ∀ a ∈ A, ∀ b ∈ B, ¬ G.Adj a b)
      (hA_le : (A.card : ℝ) ≤ 2 * (U.card : ℝ) / 3)
      (hB_le : (B.card : ℝ) ≤ 2 * (U.card : ℝ) / 3)
      (left : CliqueSeparatorTree G A)
      (right : CliqueSeparatorTree G B) :
      CliqueSeparatorTree G U

/-- Predicate asserting that every internal node `(U, S, ...)` of a `CliqueSeparatorTree` has
separator size `|S| ≤ C * |U|^β`. -/
@[expose] def CliqueSeparatorTree.HasSizeBound {V : Type*} [DecidableEq V] {G : SimpleGraph V}
    (C β : ℝ) : ∀ {U : Finset V}, CliqueSeparatorTree G U → Prop
  | _, .leaf _ _ => True
  | U, .node _ _ S _ _ _ _ _ _ _ _ _ _ _ left right =>
      (S.card : ℝ) ≤ C * (U.card : ℝ) ^ β ∧ left.HasSizeBound C β ∧ right.HasSizeBound C β

/-- Helper: given any subset `U : Finset ι`, lift a `2/3`-balanced clique separator of
`diskIntersectionGraph (D|_U)` to a `CliqueSeparatorTree` node split of `U`. -/
private lemma exists_subset_clique_split {F : Set Plane} {M : ShortestPathMetric F}
    (hM : IsWellBehavedMetric M) {ι : Type*} [DecidableEq ι]
    (D : ι → GeodesicDisk M) {ε : ℝ} (hε : 0 < ε) (U : Finset ι) :
    ∃ (S : Finset (Finset ι)) (A B : Finset ι),
      (∀ C ∈ S, (diskIntersectionGraph D).IsClique (C : Set ι)) ∧
      S.biUnion id ⊆ U ∧ Disjoint A B ∧ Disjoint A (S.biUnion id) ∧
      Disjoint B (S.biUnion id) ∧ A ∪ B ∪ S.biUnion id = U ∧
      (∀ a ∈ A, ∀ b ∈ B, ¬ (diskIntersectionGraph D).Adj a b) ∧
      (A.card : ℝ) ≤ 2 * (U.card : ℝ) / 3 ∧
      (B.card : ℝ) ≤ 2 * (U.card : ℝ) / 3 ∧
      (S.card : ℝ) ≤ separatorConst ε * (U.card : ℝ) ^ ((3 : ℝ) / 4 + ε) := by
  classical
  let D_U : U → GeodesicDisk M := fun x ↦ D x.1
  obtain ⟨S_sub, hS_sub_sep, hS_sub_card⟩ := theorem_2_5_separator_explicit hε hM D_U
  obtain ⟨A_sub, B_sub, hAB_s, hAS_s, hBS_s, hcov_s, hno_s, hA_s, hB_s⟩ :=
    exists_isBalancedTwoSplit_of_isBalancedSeparator hS_sub_sep.2
  let S : Finset (Finset ι) := S_sub.image (fun C ↦ C.image Subtype.val)
  let A : Finset ι := A_sub.image Subtype.val
  let B : Finset ι := B_sub.image Subtype.val
  have hSV_eq : S.biUnion id = (S_sub.biUnion id).image Subtype.val := by
    ext i
    simp only [S, Finset.mem_biUnion, Finset.mem_image, id_eq]
    constructor
    · rintro ⟨K, ⟨C, hC, rfl⟩, hiK⟩
      rcases Finset.mem_image.mp hiK with ⟨x, hxC, rfl⟩
      exact ⟨x, ⟨C, hC, hxC⟩, rfl⟩
    · rintro ⟨x, ⟨C, hC, hxC⟩, rfl⟩
      exact ⟨C.image Subtype.val, ⟨C, hC, rfl⟩, Finset.mem_image_of_mem _ hxC⟩
  have hS_clq : ∀ C ∈ S, (diskIntersectionGraph D).IsClique (C : Set ι) := by
    intro C hC
    rcases Finset.mem_image.mp hC with ⟨C₀, hC₀, rfl⟩
    intro i hi j hj hij
    rw [Finset.mem_coe, Finset.mem_image] at hi hj
    rcases hi with ⟨x, hx, rfl⟩
    rcases hj with ⟨y, hy, rfl⟩
    have hxy : x ≠ y := fun h ↦ hij (congrArg Subtype.val h)
    have hadj := diskIntersectionGraph_adj.mp (hS_sub_sep.1 C₀ hC₀ hx hy hxy)
    exact diskIntersectionGraph_adj.mpr ⟨hij, hadj.2⟩
  have hS_sub_U : S.biUnion id ⊆ U := by
    rw [hSV_eq]
    intro i hi
    rcases Finset.mem_image.mp hi with ⟨x, _, rfl⟩
    exact x.2
  have hAB : Disjoint A B := by
    rw [Finset.disjoint_left]
    intro i hiA hiB
    rcases Finset.mem_image.mp hiA with ⟨x, hxA, rfl⟩
    rcases Finset.mem_image.mp hiB with ⟨y, hyB, hxy⟩
    have : x = y := Subtype.ext hxy.symm
    exact Finset.disjoint_left.mp hAB_s hxA (this ▸ hyB)
  have hAS : Disjoint A (S.biUnion id) := by
    rw [hSV_eq, Finset.disjoint_left]
    intro i hiA hiS
    rcases Finset.mem_image.mp hiA with ⟨x, hxA, rfl⟩
    rcases Finset.mem_image.mp hiS with ⟨y, hyS, hxy⟩
    have : x = y := Subtype.ext hxy.symm
    exact Finset.disjoint_left.mp hAS_s hxA (this ▸ hyS)
  have hBS : Disjoint B (S.biUnion id) := by
    rw [hSV_eq, Finset.disjoint_left]
    intro i hiB hiS
    rcases Finset.mem_image.mp hiB with ⟨x, hxB, rfl⟩
    rcases Finset.mem_image.mp hiS with ⟨y, hyS, hxy⟩
    have : x = y := Subtype.ext hxy.symm
    exact Finset.disjoint_left.mp hBS_s hxB (this ▸ hyS)
  have hcov : A ∪ B ∪ S.biUnion id = U := by
    rw [hSV_eq]
    ext i
    simp only [A, B, Finset.mem_union, Finset.mem_image]
    constructor
    · rintro ((⟨x, _, rfl⟩ | ⟨x, _, rfl⟩) | ⟨x, _, rfl⟩) <;> exact x.2
    · intro hiU
      have hm : (⟨i, hiU⟩ : U) ∈ A_sub ∪ B_sub ∪ S_sub.biUnion id :=
        hcov_s ▸ Finset.mem_univ _
      rcases Finset.mem_union.mp hm with hABm | hSm
      · rcases Finset.mem_union.mp hABm with hAm | hBm
        · exact Or.inl (Or.inl ⟨⟨i, hiU⟩, hAm, rfl⟩)
        · exact Or.inl (Or.inr ⟨⟨i, hiU⟩, hBm, rfl⟩)
      · exact Or.inr ⟨⟨i, hiU⟩, hSm, rfl⟩
  have hnoedge : ∀ a ∈ A, ∀ b ∈ B, ¬ (diskIntersectionGraph D).Adj a b := by
    intro a ha b hb hadj
    rcases Finset.mem_image.mp ha with ⟨x, hxA, rfl⟩
    rcases Finset.mem_image.mp hb with ⟨y, hyB, rfl⟩
    have hadj' := diskIntersectionGraph_adj.mp hadj
    exact hno_s x hxA y hyB
      (diskIntersectionGraph_adj.mpr ⟨fun h ↦ hadj'.1 (congrArg Subtype.val h), hadj'.2⟩)
  have hA_card : A.card = A_sub.card := Finset.card_image_of_injective _ Subtype.val_injective
  have hB_card : B.card = B_sub.card := Finset.card_image_of_injective _ Subtype.val_injective
  have hS_card : S.card ≤ S_sub.card := Finset.card_image_le
  rw [Fintype.card_coe] at hA_s hB_s hS_sub_card
  exact ⟨S, A, B, hS_clq, hS_sub_U, hAB, hAS, hBS, hcov, hnoedge,
    by rwa [hA_card], by rwa [hB_card], (Nat.cast_le.mpr hS_card).trans hS_sub_card⟩

/-- Existence of a recursive `CliqueSeparatorTree` for any geodesic disk intersection graph with
root separator size `≤ separatorConst ε * |U|^(3/4 + ε)` at every internal node. -/
theorem exists_cliqueSeparatorTree {F : Set Plane} {M : ShortestPathMetric F}
    (hM : IsWellBehavedMetric M) {ι : Type*} [Fintype ι] [DecidableEq ι]
    (D : ι → GeodesicDisk M) {ε : ℝ} (hε : 0 < ε) :
    ∃ T : CliqueSeparatorTree (diskIntersectionGraph D) Finset.univ,
      T.HasSizeBound (separatorConst ε) ((3 : ℝ) / 4 + ε) := by
  have haux : ∀ (m : ℕ) (U : Finset ι), U.card ≤ m →
      ∃ T : CliqueSeparatorTree (diskIntersectionGraph D) U,
        T.HasSizeBound (separatorConst ε) ((3 : ℝ) / 4 + ε) := by
    intro m
    induction m with
    | zero =>
      intro U hU
      exact ⟨.leaf U (by omega), by simp [CliqueSeparatorTree.HasSizeBound]⟩
    | succ m ih =>
      intro U hU
      by_cases hle1 : U.card ≤ 1
      · exact ⟨.leaf U hle1, by simp [CliqueSeparatorTree.HasSizeBound]⟩
      · obtain ⟨S, A, B, hclq, hsub, hAB, hAS, hBS, hcov, hno, hA_le, hB_le, hS_le⟩ :=
          exists_subset_clique_split hM D hε U
        have hA_lt : A.card ≤ m := by
          have h1 : (A.card : ℝ) < (U.card : ℝ) := by
            have hU2 : (2 : ℝ) ≤ (U.card : ℝ) := by exact_mod_cast (by omega : 2 ≤ U.card)
            linarith
          have h2 : A.card < U.card := Nat.cast_lt.mp h1
          omega
        have hB_lt : B.card ≤ m := by
          have h1 : (B.card : ℝ) < (U.card : ℝ) := by
            have hU2 : (2 : ℝ) ≤ (U.card : ℝ) := by exact_mod_cast (by omega : 2 ≤ U.card)
            linarith
          have h2 : B.card < U.card := Nat.cast_lt.mp h1
          omega
        obtain ⟨left, hleft⟩ := ih A hA_lt
        obtain ⟨right, hright⟩ := ih B hB_lt
        exact ⟨.node U (by omega) S A B hclq hsub hAB hAS hBS hcov hno hA_le hB_le left right,
          by simp [CliqueSeparatorTree.HasSizeBound, hS_le, hleft, hright]⟩
  exact haux (Fintype.card ι) Finset.univ (by simp)

/-! ### 5. Corollary 2.6: Sub-Exponential List-`q`-Coloring and `q`-Coloring -/

/-- A function `f : V → Fin q` is a valid **list coloring** on `U : Finset V` with respect to color
lists `L : V → Finset (Fin q)` if every vertex `u ∈ U` gets a color in `L u` and adjacent vertices
in `U` receive distinct colors. -/
@[expose] def IsValidListColoring {V : Type*} (G : SimpleGraph V) (U : Finset V) {q : ℕ}
    (L : V → Finset (Fin q)) (f : V → Fin q) : Prop :=
  (∀ u ∈ U, f u ∈ L u) ∧ (∀ u ∈ U, ∀ v ∈ U, G.Adj u v → f u ≠ f v)

/-- Restrict color lists `L` by removing colors already assigned to adjacent separator vertices
in `SV` under `φ : SV → Fin q`. -/
noncomputable def restrictLists {V : Type*} (G : SimpleGraph V) (SV : Finset V)
    {q : ℕ} (φ : SV → Fin q) (L : V → Finset (Fin q)) (v : V) : Finset (Fin q) :=
  @Finset.filter (Fin q) (fun c ↦ ∀ u : SV, G.Adj v u.1 → φ u ≠ c) (Classical.decPred _) (L v)

/-- Combine a partial coloring `φ` on `SV`, a coloring `fA` on `A`, and a coloring `fB` on `B`. -/
def combineColoring {V : Type*} [DecidableEq V] (SV A : Finset V) {q : ℕ}
    (φ : SV → Fin q) (fA fB : V → Fin q) (v : V) : Fin q :=
  if hv : v ∈ SV then φ ⟨v, hv⟩ else if v ∈ A then fA v else fB v

/-- Recursive divide-and-conquer list-`q`-coloring algorithm over a `CliqueSeparatorTree`:
at each internal node `(U, S, A, B)`, immediately rejects if any clique `C ∈ S` has size `> q`;
otherwise enumerates all valid partial colorings `φ : (S.biUnion id) → Fin q` (at most `q^(q*|S|)`
assignments) and recurses independently on `A` and `B` with restricted color lists. -/
noncomputable def solveListColoring {V : Type*} [DecidableEq V] {G : SimpleGraph V}
    {q : ℕ} (hq : 0 < q) :
    ∀ {U : Finset V}, CliqueSeparatorTree G U → (V → Finset (Fin q)) → Option (V → Fin q)
  | U, .leaf _ _, L =>
      @dite (Option (V → Fin q)) (∀ u ∈ U, (L u).Nonempty) (Classical.propDecidable _)
        (fun h ↦ some (fun v ↦ if hv : v ∈ U then (h v hv).choose else ⟨0, hq⟩))
        (fun _ ↦ none)
  | _, .node _ _ S A _ _ _ _ _ _ _ _ _ _ left right, L =>
      if ∃ C ∈ S, q < C.card then
        none
      else
        let SV := S.biUnion id
        let tryAssign (φ : SV → Fin q) : Option (V → Fin q) :=
          @ite (Option (V → Fin q))
            ((∀ v : SV, φ v ∈ L v.1) ∧ (∀ u v : SV, G.Adj u.1 v.1 → φ u ≠ φ v))
            (Classical.propDecidable _)
            (match solveListColoring hq left (restrictLists G SV φ L),
                   solveListColoring hq right (restrictLists G SV φ L) with
             | some fA, some fB => some (combineColoring SV A φ fA fB)
             | _, _ => none)
            none
        (Finset.univ : Finset (SV → Fin q)).toList.findSome? tryAssign

/-- Step-count upper bound for `solveListColoring` on a `CliqueSeparatorTree`. -/
noncomputable def listColoringSteps {V : Type*} [DecidableEq V] {G : SimpleGraph V} (q : ℕ) :
    ∀ {U : Finset V}, CliqueSeparatorTree G U → ℕ
  | _, .leaf _ _ => 1
  | _, .node _ _ S _ _ _ _ _ _ _ _ _ _ _ left right =>
      if ∃ C ∈ S, q < C.card then 1
      else 1 + q ^ (S.biUnion id).card * (1 + listColoringSteps q left + listColoringSteps q right)

/-- Soundness of `solveListColoring`: any returned assignment `some f` is a valid list coloring on
`U`. -/
theorem solveListColoring_sound {V : Type*} [DecidableEq V] {G : SimpleGraph V}
    {q : ℕ} (hq : 0 < q) :
    ∀ {U : Finset V} (T : CliqueSeparatorTree G U) (L : V → Finset (Fin q)) {f : V → Fin q},
      solveListColoring hq T L = some f → IsValidListColoring G U L f
  | U, .leaf _ hU, L, f, hres => by
      dsimp only [solveListColoring] at hres
      split_ifs at hres with h
      have hf : (fun v ↦ if hv : v ∈ U then (h v hv).choose else ⟨0, hq⟩) = f :=
        Option.some.inj hres
      subst hf
      refine ⟨fun u hu ↦ ?_, fun u hu v hv hadj ↦ ?_⟩
      · simp only [hu, ↓reduceDIte]; exact (h u hu).choose_spec
      · exfalso
        have hpair : ({u, v} : Finset V) ⊆ U := by
          intro x hx
          rcases Finset.mem_insert.mp hx with rfl | hx'
          · exact hu
          · rw [Finset.mem_singleton.mp hx']; exact hv
        have h2 : 2 ≤ U.card := by
          calc 2 = ({u, v} : Finset V).card := (Finset.card_pair hadj.ne).symm
            _ ≤ U.card := Finset.card_le_card hpair
        omega
  | U, .node _ _ S A B _ hsub hAB hAS hBS hcov hno _ _ left right, L, f, hres => by
      dsimp only [solveListColoring] at hres
      split_ifs at hres with hbig
      · let SV := S.biUnion id
        rw [List.findSome?_eq_some_iff] at hres
        obtain ⟨l₁, φ, l₂, _, htry, _⟩ := hres
        split_ifs at htry with hφ
        cases hL : solveListColoring hq left (restrictLists G SV φ L) with
        | none => rw [hL] at htry; cases htry
        | some fA =>
          cases hR : solveListColoring hq right (restrictLists G SV φ L) with
          | none => rw [hL, hR] at htry; cases htry
          | some fB =>
            rw [hL, hR] at htry
            have hf : combineColoring SV A φ fA fB = f := Option.some.inj htry
            subst hf
            have hfA := solveListColoring_sound hq left _ hL
            have hfB := solveListColoring_sound hq right _ hR
            have hmemU : ∀ u ∈ U, u ∈ SV ∨ u ∈ A ∨ u ∈ B := fun u hu ↦ by
              rw [← hcov] at hu
              rcases Finset.mem_union.mp hu with hABm | hSm
              · rcases Finset.mem_union.mp hABm with hAm | hBm
                · exact Or.inr (Or.inl hAm)
                · exact Or.inr (Or.inr hBm)
              · exact Or.inl hSm
            have hcomb_SV : ∀ {u}, (hu : u ∈ SV) →
                combineColoring SV A φ fA fB u = φ ⟨u, hu⟩ := fun hu ↦ by
              simp [combineColoring, hu]
            have hcomb_A : ∀ {u}, u ∈ A → combineColoring SV A φ fA fB u = fA u := fun {u} hu ↦ by
              have hnotS : u ∉ SV := Finset.disjoint_left.mp hAS hu
              simp [combineColoring, hnotS, hu]
            have hcomb_B : ∀ {u}, u ∈ B → combineColoring SV A φ fA fB u = fB u := fun {u} hu ↦ by
              have hnotS : u ∉ SV := Finset.disjoint_left.mp hBS hu
              have hnotA : u ∉ A := Finset.disjoint_right.mp hAB hu
              simp [combineColoring, hnotS, hnotA]
            refine ⟨fun u hu ↦ ?_, fun u hu v hv hadj ↦ ?_⟩
            · rcases hmemU u hu with huS | huA | huB
              · rw [hcomb_SV huS]; exact hφ.1 ⟨u, huS⟩
              · rw [hcomb_A huA]
                exact (@Finset.mem_filter _ _ (Classical.decPred _) _ _).mp (hfA.1 u huA) |>.1
              · rw [hcomb_B huB]
                exact (@Finset.mem_filter _ _ (Classical.decPred _) _ _).mp (hfB.1 u huB) |>.1
            · rcases hmemU u hu with huS | huA | huB <;>
                rcases hmemU v hv with hvS | hvA | hvB
              · rw [hcomb_SV huS, hcomb_SV hvS]; exact hφ.2 ⟨u, huS⟩ ⟨v, hvS⟩ hadj
              · rw [hcomb_SV huS, hcomb_A hvA]
                exact ((@Finset.mem_filter _ _ (Classical.decPred _) _ _).mp
                  (hfA.1 v hvA)).2 ⟨u, huS⟩ hadj.symm
              · rw [hcomb_SV huS, hcomb_B hvB]
                exact ((@Finset.mem_filter _ _ (Classical.decPred _) _ _).mp
                  (hfB.1 v hvB)).2 ⟨u, huS⟩ hadj.symm
              · rw [hcomb_A huA, hcomb_SV hvS]
                exact (((@Finset.mem_filter _ _ (Classical.decPred _) _ _).mp
                  (hfA.1 u huA)).2 ⟨v, hvS⟩ hadj).symm
              · rw [hcomb_A huA, hcomb_A hvA]; exact hfA.2 u huA v hvA hadj
              · exact (hno u huA v hvB hadj).elim
              · rw [hcomb_B huB, hcomb_SV hvS]
                exact (((@Finset.mem_filter _ _ (Classical.decPred _) _ _).mp
                  (hfB.1 u huB)).2 ⟨v, hvS⟩ hadj).symm
              · exact (hno v hvA u huB hadj.symm).elim
              · rw [hcomb_B huB, hcomb_B hvB]; exact hfB.2 u huB v hvB hadj

/-- Completeness of `solveListColoring`: whenever `U` admits a valid list coloring,
`solveListColoring` returns `some _`. -/
theorem solveListColoring_complete {V : Type*} [DecidableEq V] {G : SimpleGraph V}
    {q : ℕ} (hq : 0 < q) :
    ∀ {U : Finset V} (T : CliqueSeparatorTree G U) (L : V → Finset (Fin q)) {f : V → Fin q},
      IsValidListColoring G U L f → (solveListColoring hq T L).isSome
  | U, .leaf _ _, L, f, hf => by
      dsimp only [solveListColoring]
      have hne : ∀ u ∈ U, (L u).Nonempty := fun u hu ↦ ⟨f u, hf.1 u hu⟩
      split_ifs; rfl
  | U, .node _ _ S A B hclq hsub _ _ _ hcov _ _ _ left right, L, f, hf => by
      dsimp only [solveListColoring]
      have hnobig : ¬ ∃ C ∈ S, q < C.card := by
        rintro ⟨C, hCS, hCgt⟩
        have hC_sub : C ⊆ U := fun x hx ↦ hsub (Finset.mem_biUnion.mpr ⟨C, hCS, hx⟩)
        have hinj : Set.InjOn f (C : Set V) := by
          intro x hx y hy hxy
          by_contra hne
          exact hf.2 x (hC_sub hx) y (hC_sub hy) (hclq C hCS hx hy hne) hxy
        have hle : C.card ≤ Fintype.card (Fin q) := by
          calc C.card = (C.image f).card := (Finset.card_image_of_injOn hinj).symm
            _ ≤ (Finset.univ : Finset (Fin q)).card := Finset.card_le_univ _
            _ = Fintype.card (Fin q) := Finset.card_univ
        rw [Fintype.card_fin] at hle
        omega
      simp only [hnobig, ↓reduceIte]
      let SV := S.biUnion id
      let φ : SV → Fin q := fun x ↦ f x.1
      have hφ_ok : (∀ v : SV, φ v ∈ L v.1) ∧ (∀ u v : SV, G.Adj u.1 v.1 → φ u ≠ φ v) :=
        ⟨fun v ↦ hf.1 v.1 (hsub v.2), fun u v hadj ↦ hf.2 u.1 (hsub u.2) v.1 (hsub v.2) hadj⟩
      have hA_sub : A ⊆ U :=
        fun a ha ↦ hcov ▸ Finset.mem_union_left _ (Finset.mem_union_left _ ha)
      have hB_sub : B ⊆ U :=
        fun b hb ↦ hcov ▸ Finset.mem_union_left _ (Finset.mem_union_right _ hb)
      have hfA_valid : IsValidListColoring G A (restrictLists G SV φ L) f :=
        ⟨fun a ha ↦ (@Finset.mem_filter _ _ (Classical.decPred _) _ _).mpr
            ⟨hf.1 a (hA_sub ha), fun u hadj ↦ (hf.2 a (hA_sub ha) u.1 (hsub u.2) hadj).symm⟩,
         fun a ha b hb hadj ↦ hf.2 a (hA_sub ha) b (hA_sub hb) hadj⟩
      have hfB_valid : IsValidListColoring G B (restrictLists G SV φ L) f :=
        ⟨fun b hb ↦ (@Finset.mem_filter _ _ (Classical.decPred _) _ _).mpr
            ⟨hf.1 b (hB_sub hb), fun u hadj ↦ (hf.2 b (hB_sub hb) u.1 (hsub u.2) hadj).symm⟩,
         fun a ha b hb hadj ↦ hf.2 a (hB_sub ha) b (hB_sub hb) hadj⟩
      have hL_some := solveListColoring_complete hq left _ hfA_valid
      have hR_some := solveListColoring_complete hq right _ hfB_valid
      obtain ⟨fA, hfA⟩ := Option.isSome_iff_exists.mp hL_some
      obtain ⟨fB, hfB⟩ := Option.isSome_iff_exists.mp hR_some
      rw [Option.isSome_iff_ne_none]
      intro hnone
      rw [List.findSome?_eq_none_iff] at hnone
      have hmem : φ ∈ (Finset.univ : Finset (SV → Fin q)).toList :=
        Finset.mem_toList.mpr (Finset.mem_univ φ)
      have hbad := hnone φ hmem
      split_ifs at hbad with hok
      · rw [hfA, hfB] at hbad; cases hbad
      · exact hok hφ_ok

/-- Elementary inequality `q ≤ 2 ^ q` for all natural numbers `q`. -/
private lemma nat_le_two_pow (q : ℕ) : q ≤ 2 ^ q :=
  le_of_lt Nat.lt_two_pow_self

/-- Step-count recurrence bound for `listColoringSteps`: if every internal node of `T` has
separator size `≤ C * |U|^β` (with `C > 0` and `β ≥ 3/4`), then
`listColoringSteps q T ≤ 2 ^ (K * |U|^β)` for `K := (2 + q^2 * C) / (1 - (2/3)^(3/4))`. -/
theorem listColoringSteps_le {V : Type*} [DecidableEq V] {G : SimpleGraph V}
    {q : ℕ} (hq : 1 ≤ q) {C β : ℝ} (hC : 0 < C) (hβ : (3 : ℝ) / 4 ≤ β) :
    let θ : ℝ := ((2 : ℝ) / 3) ^ ((3 : ℝ) / 4)
    let K : ℝ := (2 + (q : ℝ) ^ 2 * C) / (1 - θ)
    ∀ {U : Finset V} (T : CliqueSeparatorTree G U), T.HasSizeBound C β →
      (listColoringSteps q T : ℝ) ≤ (2 : ℝ) ^ (K * (U.card : ℝ) ^ β) := by
  intro θ K
  have hθ_lt1 : θ < 1 := Real.rpow_lt_one (by norm_num) (by norm_num) (by norm_num)
  have hθ_pos : 0 < θ := Real.rpow_pos_of_pos (by norm_num) _
  have h1mθ_pos : 0 < 1 - θ := sub_pos.mpr hθ_lt1
  have hK_pos : 0 < K := div_pos (by positivity) h1mθ_pos
  have hβ_pos : 0 < β := by linarith
  have h23_le : ((2 : ℝ) / 3) ^ β ≤ θ :=
    Real.rpow_le_rpow_of_exponent_ge (by norm_num) (by norm_num) hβ
  intro U T
  induction T with
  | leaf U _ =>
    intro _
    simp only [listColoringSteps, Nat.cast_one]
    have hexp_nn : 0 ≤ K * (U.card : ℝ) ^ β :=
      mul_nonneg (le_of_lt hK_pos) (Real.rpow_nonneg (Nat.cast_nonneg _) _)
    exact Real.one_le_rpow (by norm_num) hexp_nn
  | node U hU S A B _ _ _ _ _ _ _ hA_le hB_le left right ihL ihR =>
    rintro ⟨hS_le, hleft, hright⟩
    dsimp only [listColoringSteps]
    split_ifs with hbig
    · simp only [Nat.cast_one]
      have hexp_nn : 0 ≤ K * (U.card : ℝ) ^ β :=
        mul_nonneg (le_of_lt hK_pos) (Real.rpow_nonneg (Nat.cast_nonneg _) _)
      exact Real.one_le_rpow (by norm_num) hexp_nn
    · push Not at hbig
      have hSV_card : (S.biUnion id).card ≤ q * S.card := by
        calc (S.biUnion id).card ≤ ∑ C ∈ S, C.card := Finset.card_biUnion_le
          _ ≤ ∑ _C ∈ S, q := Finset.sum_le_sum fun C hC ↦ hbig C hC
          _ = q * S.card := by simp [mul_comm]
      have hq_r : (1 : ℝ) ≤ (q : ℝ) := Nat.one_le_cast.mpr hq
      have hq_le_2q : (q : ℝ) ≤ (2 : ℝ) ^ (q : ℝ) := by
        rw [Real.rpow_natCast]; exact_mod_cast nat_le_two_pow q
      have hqpow_le : ((q : ℝ) ^ (S.biUnion id).card) ≤
          (2 : ℝ) ^ ((q : ℝ) ^ 2 * C * (U.card : ℝ) ^ β) := by
        have h1 : (q : ℝ) ^ (S.biUnion id).card ≤ ((2 : ℝ) ^ (q : ℝ)) ^ (S.biUnion id).card :=
          pow_le_pow_left₀ (by positivity) hq_le_2q _
        have h2 : ((2 : ℝ) ^ (q : ℝ)) ^ (S.biUnion id).card =
            (2 : ℝ) ^ ((q : ℝ) * ((S.biUnion id).card : ℝ)) := by
          rw [← Real.rpow_natCast, ← Real.rpow_mul (by norm_num)]
        have h3 : (q : ℝ) * ((S.biUnion id).card : ℝ) ≤ (q : ℝ) ^ 2 * C * (U.card : ℝ) ^ β := by
          have hSV_r : ((S.biUnion id).card : ℝ) ≤ (q : ℝ) * (S.card : ℝ) := by
            exact_mod_cast hSV_card
          nlinarith
        exact h1.trans (h2 ▸ Real.rpow_le_rpow_of_exponent_le (by norm_num) h3)
      have hA_pow : (A.card : ℝ) ^ β ≤ θ * (U.card : ℝ) ^ β := by
        have h1 : (A.card : ℝ) ^ β ≤ (2 / 3 * (U.card : ℝ)) ^ β :=
          Real.rpow_le_rpow (Nat.cast_nonneg _) (by linarith) (le_of_lt hβ_pos)
        rw [Real.mul_rpow (by norm_num) (Nat.cast_nonneg _)] at h1
        exact h1.trans (mul_le_mul_of_nonneg_right h23_le (Real.rpow_nonneg (Nat.cast_nonneg _) _))
      have hB_pow : (B.card : ℝ) ^ β ≤ θ * (U.card : ℝ) ^ β := by
        have h1 : (B.card : ℝ) ^ β ≤ (2 / 3 * (U.card : ℝ)) ^ β :=
          Real.rpow_le_rpow (Nat.cast_nonneg _) (by linarith) (le_of_lt hβ_pos)
        rw [Real.mul_rpow (by norm_num) (Nat.cast_nonneg _)] at h1
        exact h1.trans (mul_le_mul_of_nonneg_right h23_le (Real.rpow_nonneg (Nat.cast_nonneg _) _))
      have hL_le : (listColoringSteps q left : ℝ) ≤ (2 : ℝ) ^ (K * (θ * (U.card : ℝ) ^ β)) :=
        (ihL hleft).trans (Real.rpow_le_rpow_of_exponent_le (by norm_num)
          (mul_le_mul_of_nonneg_left hA_pow (le_of_lt hK_pos)))
      have hR_le : (listColoringSteps q right : ℝ) ≤ (2 : ℝ) ^ (K * (θ * (U.card : ℝ) ^ β)) :=
        (ihR hright).trans (Real.rpow_le_rpow_of_exponent_le (by norm_num)
          (mul_le_mul_of_nonneg_left hB_pow (le_of_lt hK_pos)))
      have h1_le_2 : (1 : ℝ) ≤ (2 : ℝ) ^ (K * (θ * (U.card : ℝ) ^ β)) :=
        Real.one_le_rpow (by norm_num)
          (mul_nonneg (le_of_lt hK_pos) (mul_nonneg (le_of_lt hθ_pos)
            (Real.rpow_nonneg (Nat.cast_nonneg _) _)))
      have h1_le_qpow : (1 : ℝ) ≤ (q : ℝ) ^ (S.biUnion id).card := one_le_pow₀ hq_r
      have hU_ge1 : (1 : ℝ) ≤ (U.card : ℝ) := Nat.one_le_cast.mpr (by omega)
      have hU_rpow_ge1 : (1 : ℝ) ≤ (U.card : ℝ) ^ β :=
        Real.one_le_rpow hU_ge1 (le_of_lt hβ_pos)
      have hstep_r :
          ((1 + q ^ (S.biUnion id).card *
            (1 + listColoringSteps q left + listColoringSteps q right) : ℕ) : ℝ) ≤
          4 * (q : ℝ) ^ (S.biUnion id).card * (2 : ℝ) ^ (K * (θ * (U.card : ℝ) ^ β)) := by
        push_cast
        nlinarith
      have h4_eq : (4 : ℝ) = (2 : ℝ) ^ (2 : ℝ) := by norm_num
      have hprod : 4 * (q : ℝ) ^ (S.biUnion id).card * (2 : ℝ) ^ (K * (θ * (U.card : ℝ) ^ β)) ≤
          (2 : ℝ) ^ (2 + (q : ℝ) ^ 2 * C * (U.card : ℝ) ^ β + K * (θ * (U.card : ℝ) ^ β)) := by
        rw [h4_eq, Real.rpow_add (by norm_num), Real.rpow_add (by norm_num)]
        have hpos2 : (0 : ℝ) < (2 : ℝ) ^ (K * (θ * (U.card : ℝ) ^ β)) := by positivity
        have hpos4 : (0 : ℝ) < (2 : ℝ) ^ (2 : ℝ) := by positivity
        nlinarith
      have hexp_le : 2 + (q : ℝ) ^ 2 * C * (U.card : ℝ) ^ β + K * (θ * (U.card : ℝ) ^ β) ≤
          K * (U.card : ℝ) ^ β := by
        have hK_eq : K * (1 - θ) = 2 + (q : ℝ) ^ 2 * C := div_mul_cancel₀ _ (ne_of_gt h1mθ_pos)
        nlinarith
      exact hstep_r.trans (hprod.trans (Real.rpow_le_rpow_of_exponent_le (by norm_num) hexp_le))

/-- Wrapper converting `solveListColoring` with universal lists into a `SimpleGraph.Coloring`
solver. -/
noncomputable def solveQColoring {V : Type*} [DecidableEq V] [Fintype V] {G : SimpleGraph V}
    {q : ℕ} (hq : 0 < q) (T : CliqueSeparatorTree G Finset.univ) :
    Option (G.Coloring (Fin q)) :=
  match h : solveListColoring hq T (fun _ ↦ Finset.univ) with
  | none => none
  | some f =>
      some (SimpleGraph.Coloring.mk f fun hadj ↦
        (solveListColoring_sound hq T (fun _ ↦ Finset.univ) h).2 _ (Finset.mem_univ _)
          _ (Finset.mem_univ _) hadj)

/-- Exact correctness of `solveQColoring`: returns `some` iff `G` is `q`-colorable. -/
theorem solveQColoring_isSome_iff {V : Type*} [DecidableEq V] [Fintype V] {G : SimpleGraph V}
    {q : ℕ} (hq : 0 < q) (T : CliqueSeparatorTree G Finset.univ) :
    (solveQColoring hq T).isSome ↔ Nonempty (G.Coloring (Fin q)) := by
  constructor
  · intro hs
    obtain ⟨c, _⟩ := Option.isSome_iff_exists.mp hs
    exact ⟨c⟩
  · rintro ⟨c⟩
    have hv : IsValidListColoring G Finset.univ (fun _ ↦ Finset.univ) c :=
      ⟨fun _ _ ↦ Finset.mem_univ _, fun _ _ _ _ hadj ↦ c.valid hadj⟩
    have hs := solveListColoring_complete hq T (fun _ ↦ Finset.univ) hv
    obtain ⟨f, hf⟩ := Option.isSome_iff_exists.mp hs
    unfold solveQColoring
    split
    · rename_i hnone; rw [hf] at hnone; cases hnone
    · rfl

/-- **Corollary 2.6 (`main.tex:874-880`)**: For every `q ≥ 1` and `ε > 0`, there exists a constant
`K > 0` (depending only on `q` and `ε`) such that for every well-behaved shortest-path metric `M`
and every finite collection `D` of `n` geodesic disks, there is a recursive clique-separator tree
`T` whose solver `solveQColoring` decides `q`-colorability of `diskIntersectionGraph D` (returning
a valid `q`-coloring whenever one exists) in at most `2 ^ (K * n^(3/4 + ε))` steps. -/
theorem corollary_2_6_q_coloring {q : ℕ} (hq : 0 < q) {ε : ℝ} (hε : 0 < ε) :
    ∃ K : ℝ, 0 < K ∧
      ∀ {F : Set Plane} {M : ShortestPathMetric F} (_ : IsWellBehavedMetric M)
        {ι : Type*} [Fintype ι] [DecidableEq ι] (D : ι → GeodesicDisk M),
        ∃ T : CliqueSeparatorTree (diskIntersectionGraph D) Finset.univ,
          ((solveQColoring hq T).isSome ↔ Nonempty ((diskIntersectionGraph D).Coloring (Fin q))) ∧
          (listColoringSteps q T : ℝ) ≤
            (2 : ℝ) ^ (K * (Fintype.card ι : ℝ) ^ ((3 : ℝ) / 4 + ε)) := by
  let θ : ℝ := ((2 : ℝ) / 3) ^ ((3 : ℝ) / 4)
  let K : ℝ := (2 + (q : ℝ) ^ 2 * separatorConst ε) / (1 - θ)
  have hθ_lt1 : θ < 1 := Real.rpow_lt_one (by norm_num) (by norm_num) (by norm_num)
  have hK_pos : 0 < K := div_pos (by have := separatorConst_pos ε; positivity) (sub_pos.mpr hθ_lt1)
  refine ⟨K, hK_pos, ?_⟩
  intro F M hM ι _ _ D
  obtain ⟨T, hT⟩ := exists_cliqueSeparatorTree hM D hε
  refine ⟨T, solveQColoring_isSome_iff hq T, ?_⟩
  have hsteps := listColoringSteps_le hq (separatorConst_pos ε) (by linarith) T hT
  simpa only [Finset.card_univ] using hsteps

end Separator

end

end Papers.arxiv_2403_04905
