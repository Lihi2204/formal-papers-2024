module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Chris Jones, Lucas Pesenti, "Fourier
   Analysis of Iterative Algorithms", arXiv:2404.07881v2, https://arxiv.org/abs/2404.07881.
   Original paper copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2404_07881.HermiteScalarBase

import Mathlib.Combinatorics.SimpleGraph.Acyclic
import Mathlib.Data.Fintype.Perm

/-!
# Scalar Hermite Classification of Unlabeled Forest Diagrams (`lem:Ztau-hermite`)

Proves the scalar part of Lemma `lem:Ztau-hermite` from Jones and Pesenti,
*"Fourier Analysis of Iterative Algorithms"* (`arXiv:2404.07881v2`, `app-scalars.tex`):

- `unlabeledTree_mul_unlabeledForest_eqInf`: two-factor product rule for unlabeled trees and
  unlabeled forests:
  $$n^{-1/2} Z_\tau \cdot n^{-c(\rho)/2} Z_\rho \simeq_\infty
    n^{-(c(\rho)+1)/2} Z_{\tau \sqcup \rho} +
    (\rho.\mathrm{components}.\mathrm{count}\;\tau) \cdot |\mathrm{Aut}(\tau)| \cdot
    n^{-(c(\rho)-1)/2} Z_{\rho - \tau}.$$
- `genHermite_mul_unlabeledForest_eqInf`: Hermite polynomial multiplication rule on forests.
- `unlabeledForest_eqInf_prod_genHermite` (`lem:Ztau-hermite`, scalar part):
  $$n^{-c(\rho)/2} Z_\rho \simeq_\infty
    \prod_{\tau \in \rho.\mathrm{components}.\mathrm{toFinset}}
      h_{d_\tau}\!\bigl(n^{-1/2} Z_\tau;\; |\mathrm{Aut}(\tau)|\bigr).$$
-/

public section

namespace Papers.arxiv_2404_07881

open scoped BigOperators
open Polynomial

private lemma compOf_eq_of_reachable {V : Type*} [Fintype V]
    {E : Multiset (Sym2 V)} {u v : V} (h : (simpleGraphOfEdges E).Reachable u v) :
    compOf E u = compOf E v :=
  (compOf_eq_of_mem (mem_compOf_iff.mpr h)).symm

private lemma coeffDecayHalf_pow_neg_half (m : ℕ) :
    CoeffDecayHalf (fun n ↦ (n : ℝ) ^ (-(m : ℝ) / 2)) m :=
  ⟨1, zero_le_one, fun n _ ↦ by
    rw [one_mul, abs_of_nonneg (Real.rpow_nonneg (Nat.cast_nonneg n) _)]⟩

/-- For any non-bottom scalar intersection pattern `P` on `(a, disjointUnion b)` (where `a` and
all `b j` are unlabeled trees), we have `γ.numComponents ≤ m + 1`, `γ.numIsolatedComponents ≤ 1`,
hence `γ.combExponent ≤ m + 2`; and equality `γ.combExponent = m + 2` holds iff `P = patOfIsoS j₀ φ`
for some component `j₀` and isomorphism `φ : ScalarDiagram.Iso a (b j₀)`. -/
private lemma twoFamS_nonbot_bound_and_char {m : ℕ} {a : ScalarDiagram} (ha : a.IsTree)
    {b : Fin (m + 1) → ScalarDiagram} (hb : ∀ j, (b j).IsTree)
    (P : ScalarIntersectionPattern (twoFamS a (ScalarDiagram.disjointUnion b)))
    (hP_ne : P.1 ≠ ⊥) :
    let γ :=
      (ScalarDiagram.disjointUnion (twoFamS a (ScalarDiagram.disjointUnion b))).quotientBy P.1
    γ.combExponent ≤ (m + 2 : ℤ) ∧
      (γ.combExponent = (m + 2 : ℤ) →
        ∃ (j₀ : Fin (m + 1)) (φ : ScalarDiagram.Iso a (b j₀)), P = patOfIsoS j₀ φ) := by
  classical
  intro γ
  let t := ScalarDiagram.disjointUnion b
  let f := twoFamS a t
  let G := ScalarDiagram.disjointUnion f
  let q := unrootedQuotientMap P.1
  let qA : Fin a.numVerts → Fin γ.numVerts := q ∘ scalarDisjointUnionIncl f 0
  let qT : Fin t.numVerts → Fin γ.numVerts := q ∘ scalarDisjointUnionIncl f 1
  let qB (j : Fin (m + 1)) : Fin (b j).numVerts → Fin γ.numVerts :=
    qT ∘ scalarDisjointUnionIncl b j
  have hqA_inj : Function.Injective qA :=
    fun u v h ↦ P.2 0 u v ((unrootedQuotientMap_eq_iff P.1 _ _).mp h)
  have hqT_inj : Function.Injective qT :=
    fun u v h ↦ P.2 1 u v ((unrootedQuotientMap_eq_iff P.1 _ _).mp h)
  have hqB_inj : ∀ j, Function.Injective (qB j) :=
    fun j ↦ hqT_inj.comp (scalarDisjointUnionIncl b j).injective
  have ht_for : t.IsForest := disjointUnion_trees_isForest b hb
  have hγE2 : γ.edges2 = 0 := by
    change G.edges2.map (Sym2.map q) = 0
    have hG2 : G.edges2 = a.edges2.map (Sym2.map (scalarDisjointUnionIncl f 0)) +
        t.edges2.map (Sym2.map (scalarDisjointUnionIncl f 1)) := Fin.sum_univ_two _
    rw [hG2, ha.1.1, ht_for.1.1, Multiset.map_zero, Multiset.map_zero, add_zero, Multiset.map_zero]
  have hγE1 : γ.edges1 = a.edges1.map (Sym2.map qA) + t.edges1.map (Sym2.map qT) := by
    change G.edges1.map (Sym2.map q) = _
    have hG1 : G.edges1 = a.edges1.map (Sym2.map (scalarDisjointUnionIncl f 0)) +
        t.edges1.map (Sym2.map (scalarDisjointUnionIncl f 1)) := Fin.sum_univ_two _
    rw [hG1, Multiset.map_add, Multiset.map_map, Multiset.map_map]
    congr 1 <;> refine Multiset.map_congr rfl fun e _ ↦ ?_ <;>
      induction e using Sym2.ind with | _ x y => rfl
  have hγ_all : γ.allEdges = γ.edges1 := by simp [ScalarDiagram.allEdges_eq, hγE2]
  have hA_adj : ∀ {x y}, a.underlyingGraph.Adj x y → γ.underlyingGraph.Adj (qA x) (qA y) := by
    intro x y hadj
    refine ⟨fun h ↦ hadj.1 (hqA_inj h), ?_⟩
    have he1 : s(x, y) ∈ a.edges1 := by
      rcases Multiset.mem_add.mp hadj.2 with h1 | h2
      · exact h1
      · rw [ha.1.1] at h2; exact False.elim (Multiset.notMem_zero _ h2)
    rw [hγ_all, hγE1]
    exact Multiset.mem_add.mpr (Or.inl (Multiset.mem_map_of_mem _ he1))
  have hB_adj : ∀ {j x y}, (b j).underlyingGraph.Adj x y →
      γ.underlyingGraph.Adj (qB j x) (qB j y) := by
    intro j x y hadj
    refine ⟨fun h ↦ hadj.1 (hqB_inj j h), ?_⟩
    have he1 : s(x, y) ∈ (b j).edges1 := by
      rcases Multiset.mem_add.mp hadj.2 with h1 | h2
      · exact h1
      · rw [(hb j).1.1] at h2; exact False.elim (Multiset.notMem_zero _ h2)
    rw [hγ_all, hγE1]
    refine Multiset.mem_add.mpr (Or.inr ?_)
    have hmk : s(qB j x, qB j y) = (s(x, y).map (scalarDisjointUnionIncl b j)).map qT := rfl
    rw [hmk]
    refine Multiset.mem_map_of_mem _ ?_
    change _ ∈ ∑ r, (b r).edges1.map (Sym2.map (scalarDisjointUnionIncl b r))
    rw [← Multiset.count_pos, multiset_count_finset_sum]
    exact Finset.sum_pos' (fun _ _ ↦ Nat.zero_le _)
      ⟨j, Finset.mem_univ j, Multiset.count_pos.mpr (Multiset.mem_map_of_mem _ he1)⟩
  let homA : a.underlyingGraph →g γ.underlyingGraph := ⟨qA, fun h ↦ hA_adj h⟩
  let homB (j : Fin (m + 1)) : (b j).underlyingGraph →g γ.underlyingGraph :=
    ⟨qB j, fun h ↦ hB_adj h⟩
  have hA_reach : ∀ x y : Fin a.numVerts, γ.underlyingGraph.Reachable (qA x) (qA y) := by
    intro x y
    obtain ⟨p⟩ := ha.2.connected.preconnected x y
    exact ⟨p.map homA⟩
  have hB_reach : ∀ (j : Fin (m + 1)) (x y : Fin (b j).numVerts),
      γ.underlyingGraph.Reachable (qB j x) (qB j y) := by
    intro j x y
    obtain ⟨p⟩ := (hb j).2.connected.preconnected x y
    exact ⟨p.map (homB j)⟩
  -- Since `P ≠ ⊥`, there exist `x_a : Fin a.numVerts`, `j₀ : Fin (m + 1)`, `x_b : Fin (b
  -- j₀).numVerts`
  -- with `qA x_a = qB j₀ x_b`!
  have hex_hit : ∃ (x_a : Fin a.numVerts) (j₀ : Fin (m + 1)) (x_b : Fin (b j₀).numVerts),
      qA x_a = qB j₀ x_b := by
    by_contra hno
    push Not at hno
    apply hP_ne
    ext w₁ w₂
    change P.1.r w₁ w₂ ↔ w₁ = w₂
    refine ⟨fun hr ↦ ?_, fun h ↦ h ▸ P.1.refl w₁⟩
    have hqEq : q w₁ = q w₂ := (unrootedQuotientMap_eq_iff P.1 w₁ w₂).mpr hr
    obtain ⟨⟨_ | _ | r₁, hr₁⟩, u₁, rfl⟩ := disjointUnion_vertex_cases f w₁
    · obtain ⟨⟨_ | _ | r₂, hr₂⟩, u₂, rfl⟩ := disjointUnion_vertex_cases f w₂
      · exact congrArg (scalarDisjointUnionIncl f 0) (hqA_inj hqEq)
      · obtain ⟨j, x_b, rfl⟩ := disjointUnion_vertex_cases b u₂
        exact False.elim (hno u₁ j x_b hqEq)
      · omega
    · obtain ⟨⟨_ | _ | r₂, hr₂⟩, u₂, rfl⟩ := disjointUnion_vertex_cases f w₂
      · obtain ⟨j, x_b, rfl⟩ := disjointUnion_vertex_cases b u₁
        exact False.elim (hno u₂ j x_b hqEq.symm)
      · exact congrArg (scalarDisjointUnionIncl f 1) (hqT_inj hqEq)
      · omega
    · omega
  obtain ⟨x_a, j₀, x_b, hhit⟩ := hex_hit
  let repVert (j : Fin (m + 1)) : Fin (b j).numVerts := Classical.choice (hb j).2.connected.nonempty
  -- Every component of `γ` is `compOf γ.allEdges (qB j (repVert j))` for some `j`!
  have hcomp_surj : componentsFinset γ.allEdges =
      Finset.univ.image (fun j : Fin (m + 1) ↦ compOf γ.allEdges (qB j (repVert j))) := by
    ext S
    simp only [componentsFinset_eq, Finset.mem_image, Finset.mem_univ, true_and]
    constructor
    · rintro ⟨z, rfl⟩
      obtain ⟨w, rfl⟩ := unrootedQuotientMap_surjective P.1 z
      obtain ⟨⟨_ | _ | r, hr⟩, u, rfl⟩ := disjointUnion_vertex_cases f w
      · refine ⟨j₀, compOf_eq_of_reachable ?_⟩
        exact (hB_reach j₀ (repVert j₀) x_b).trans (hhit ▸ hA_reach x_a u)
      · obtain ⟨j, x, rfl⟩ := disjointUnion_vertex_cases b u
        exact ⟨j, compOf_eq_of_reachable (hB_reach j (repVert j) x)⟩
      · omega
    · rintro ⟨j, rfl⟩
      exact ⟨qB j (repVert j), rfl⟩
  have hγ_c_le : γ.numComponents ≤ m + 1 := by
    change (componentsFinset γ.allEdges).card ≤ m + 1
    rw [hcomp_surj]
    exact (Finset.card_image_le).trans (by simp)
  -- Any isolated component MUST equal `compOf γ.allEdges (qA x_a)`!
  have hiso_only : ∀ S ∈ componentsFinset γ.allEdges, S ⊆ γ.isolatedSet →
      S = compOf γ.allEdges (qA x_a) := by
    intro S hS hsub
    obtain ⟨z, _, rfl⟩ := Finset.mem_image.mp hS
    -- Show some vertex of `S` lies in `Set.range qA`!
    have hexA : ∃ x : Fin a.numVerts, qA x ∈ compOf γ.allEdges z := by
      by_contra hnoA
      push Not at hnoA
      obtain ⟨w, hwEq⟩ := unrootedQuotientMap_surjective P.1 z
      obtain ⟨⟨_ | _ | r, hr⟩, u, rfl⟩ := disjointUnion_vertex_cases f w
      · exact hnoA u (hwEq ▸ mem_compOf_self _ _)
      · obtain ⟨j, x, rfl⟩ := disjointUnion_vertex_cases b u
        obtain ⟨e, he, hxe⟩ := (b j).no_isolated x
        have he1 : e ∈ (b j).edges1 := by
          rcases Multiset.mem_add.mp he with h1 | h2
          · exact h1
          · rw [(hb j).1.1] at h2; exact False.elim (Multiset.notMem_zero _ h2)
        have hz_iso : z ∈ γ.isolatedSet := hsub (mem_compOf_self _ _)
        have he_memT : e.map (qB j) ∈ t.edges1.map (Sym2.map qT) := by
          have hcomp : (e.map (scalarDisjointUnionIncl b j)).map qT = e.map (qB j) := by
            induction e using Sym2.ind with | _ x₁ y₁ => rfl
          rw [← hcomp]
          refine Multiset.mem_map_of_mem _ ?_
          change _ ∈ ∑ s, (b s).edges1.map (Sym2.map (scalarDisjointUnionIncl b s))
          rw [← Multiset.count_pos, multiset_count_finset_sum]
          exact Finset.sum_pos' (fun _ _ ↦ Nat.zero_le _)
            ⟨j, Finset.mem_univ j, Multiset.count_pos.mpr (Multiset.mem_map_of_mem _ he1)⟩
        have he_mem : e.map (qB j) ∈ γ.allEdges := by
          rw [hγ_all, hγE1]; exact Multiset.mem_add.mpr (Or.inr he_memT)
        have hz_in : z ∈ e.map (qB j) := by
          rw [← hwEq]; exact Sym2.mem_map.mpr ⟨x, hxe, rfl⟩
        rcases (Finset.mem_filter.mp hz_iso).2 _ he_mem hz_in with hd | hc2
        · induction e using Sym2.ind with | _ x₁ x₂ =>
          simp only [Sym2.map_mk, Sym2.mk_isDiag_iff] at hd
          exact (hb j).1.2.2 _ he1 (hqB_inj j hd ▸ Sym2.mk_isDiag_iff.mpr rfl)
        · have hT_nd : (t.edges1.map (Sym2.map qT)).Nodup :=
            ht_for.1.2.1.map (Sym2.map.injective hqT_inj)
          have hT_le1 : (t.edges1.map (Sym2.map qT)).count (e.map (qB j)) ≤ 1 :=
            Multiset.nodup_iff_count_le_one.mp hT_nd _
          rw [hγ_all, hγE1, Multiset.count_add] at hc2
          have hmA : e.map (qB j) ∈ a.edges1.map (Sym2.map qA) :=
            Multiset.count_pos.mp (by omega)
          obtain ⟨eA, _, hEqA⟩ := Multiset.mem_map.mp hmA
          have hz_in_A : z ∈ eA.map qA := by rwa [hEqA]
          obtain ⟨xA, _, hxA⟩ := Sym2.mem_map.mp hz_in_A
          exact hnoA xA (hxA.symm ▸ mem_compOf_self _ _)
      · omega
    obtain ⟨x, hx⟩ := hexA
    exact compOf_eq_of_reachable ((Finset.mem_filter.mp hx).2.trans (hA_reach x x_a))
  have hγ_cI_le : γ.numIsolatedComponents ≤ 1 := by
    change ((componentsFinset γ.allEdges).filter (fun S ↦ S ⊆ γ.isolatedSet)).card ≤ 1
    have hsub : (componentsFinset γ.allEdges).filter (fun S ↦ S ⊆ γ.isolatedSet) ⊆
        {compOf γ.allEdges (qA x_a)} := by
      intro S hS
      obtain ⟨h1, h2⟩ := Finset.mem_filter.mp hS
      exact Finset.mem_singleton.mpr (hiso_only S h1 h2)
    exact (Finset.card_le_card hsub).trans (by simp)
  have hle_tot : γ.combExponent ≤ (m + 2 : ℤ) :=
    (ScalarDiagram.combExponent_le_components γ).trans (by omega)
  refine ⟨hle_tot, fun hord ↦ ?_⟩
  have hle_c := ScalarDiagram.combExponent_le_components γ
  have hγ_c : γ.numComponents = m + 1 := by omega
  have hγ_cI : γ.numIsolatedComponents = 1 := by omega
  have hγ_eq_c : γ.combExponent = (γ.numComponents + γ.numIsolatedComponents : ℤ) := by omega
  have hcond := (ScalarDiagram.combExponent_eq_components_iff γ).mp hγ_eq_c
  have hnodiag : ∀ e ∈ γ.allEdges, ¬ e.IsDiag := hcond.2.2.2.2
  -- Step A: `j ↦ compOf γ.allEdges (qB j (repVert j))` is injective!
  have hcomp_inj : Function.Injective
      (fun j : Fin (m + 1) ↦ compOf γ.allEdges (qB j (repVert j))) := by
    have hcard : (Finset.univ.image
        (fun j : Fin (m + 1) ↦ compOf γ.allEdges (qB j (repVert j)))).card =
        (Finset.univ : Finset (Fin (m + 1))).card := by
      rw [← hcomp_surj, Finset.card_fin]; exact hγ_c
    exact Finset.injOn_of_card_image_eq hcard |> fun h a b hab ↦
      h (Finset.mem_univ a) (Finset.mem_univ b) hab
  -- Step B: `compOf γ.allEdges (qA x_a) ⊆ γ.isolatedSet`!
  have hC0_iso : compOf γ.allEdges (qA x_a) ⊆ γ.isolatedSet := by
    have hpos : 0 < ((componentsFinset γ.allEdges).filter (fun S ↦ S ⊆ γ.isolatedSet)).card := by
      change 0 < γ.numIsolatedComponents; omega
    obtain ⟨S, hS⟩ := Finset.card_pos.mp hpos
    obtain ⟨hS1, hS2⟩ := Finset.mem_filter.mp hS
    rwa [hiso_only S hS1 hS2] at hS2
  have hA_iso : ∀ x : Fin a.numVerts, qA x ∈ γ.isolatedSet := fun x ↦
    hC0_iso (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hA_reach x_a x⟩)
  have hBj0_iso : ∀ y : Fin (b j₀).numVerts, qB j₀ y ∈ γ.isolatedSet := fun y ↦
    hC0_iso (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hhit ▸ hB_reach j₀ x_b y⟩)
  -- Step C: `a.edges1.map (Sym2.map qA) = (b j₀).edges1.map (Sym2.map (qB j₀))`!
  have hA_nd : (a.edges1.map (Sym2.map qA)).Nodup :=
    ha.1.2.1.map (Sym2.map.injective hqA_inj)
  have hBj0_nd : ((b j₀).edges1.map (Sym2.map (qB j₀))).Nodup :=
    (hb j₀).1.2.1.map (Sym2.map.injective (hqB_inj j₀))
  have hT_nd : (t.edges1.map (Sym2.map qT)).Nodup :=
    ht_for.1.2.1.map (Sym2.map.injective hqT_inj)
  have hmem_iff : ∀ e, e ∈ a.edges1.map (Sym2.map qA) ↔
      e ∈ (b j₀).edges1.map (Sym2.map (qB j₀)) := by
    intro e
    constructor
    · intro heA
      obtain ⟨e₀, he₀, rfl⟩ := Multiset.mem_map.mp heA
      induction e₀ using Sym2.ind with | _ x₁ x₂ =>
      have hv_iso : qA x₁ ∈ γ.isolatedSet := hA_iso x₁
      have he_mem : s(x₁, x₂).map qA ∈ γ.allEdges := by
        rw [hγ_all, hγE1]; exact Multiset.mem_add.mpr (Or.inl (Multiset.mem_map_of_mem _ he₀))
      have hc2 : 2 ≤ γ.edges1.count (s(x₁, x₂).map qA) := by
        rcases (Finset.mem_filter.mp hv_iso).2 _ he_mem
            (Sym2.mem_map.mpr ⟨x₁, Sym2.mem_mk_left _ _, rfl⟩) with hd | hc
        · exact False.elim (hnodiag _ he_mem hd)
        · rwa [hγ_all] at hc
      have hA_le1 := Multiset.nodup_iff_count_le_one.mp hA_nd (s(x₁, x₂).map qA)
      have hmT : s(x₁, x₂).map qA ∈ t.edges1.map (Sym2.map qT) := by
        rw [hγE1, Multiset.count_add] at hc2
        exact Multiset.count_pos.mp (by omega)
      obtain ⟨eT, heT, hEqT⟩ := Multiset.mem_map.mp hmT
      change eT ∈ ∑ j : Fin (m + 1),
        (b j).edges1.map (Sym2.map (scalarDisjointUnionIncl b j)) at heT
      have hpos := Multiset.count_pos.mpr heT
      rw [multiset_count_finset_sum] at hpos
      obtain ⟨j, _, hj⟩ := Finset.exists_ne_zero_of_sum_ne_zero (Nat.ne_of_gt hpos)
      obtain ⟨eB, heB, rfl⟩ := Multiset.mem_map.mp (Multiset.count_pos.mp (Nat.pos_of_ne_zero hj))
      have hcomp : (eB.map (scalarDisjointUnionIncl b j)).map qT = eB.map (qB j) := by
        induction eB using Sym2.ind with | _ u₁ u₂ => rfl
      have hx1_in : qA x₁ ∈ eB.map (qB j) := by
        rw [← hcomp, hEqT]; exact Sym2.mem_map.mpr ⟨x₁, Sym2.mem_mk_left _ _, rfl⟩
      obtain ⟨w, _, hwEq⟩ := Sym2.mem_map.mp hx1_in
      have hjj : j = j₀ := hcomp_inj (compOf_eq_of_reachable
        ((hB_reach j (repVert j) w).trans (hwEq ▸ (hA_reach x₁ x_a).trans
          (hhit ▸ hB_reach j₀ x_b (repVert j₀)))))
      subst hjj
      refine Multiset.mem_map.mpr ⟨eB, heB, ?_⟩
      rw [← hcomp, hEqT]
    · intro heB
      obtain ⟨e₀, he₀, rfl⟩ := Multiset.mem_map.mp heB
      induction e₀ using Sym2.ind with | _ y₁ y₂ =>
      have hv_iso : qB j₀ y₁ ∈ γ.isolatedSet := hBj0_iso y₁
      have he_memT : s(y₁, y₂).map (qB j₀) ∈ t.edges1.map (Sym2.map qT) := by
        have hcomp : (s(y₁, y₂).map (scalarDisjointUnionIncl b j₀)).map qT =
            s(y₁, y₂).map (qB j₀) := rfl
        rw [← hcomp]
        refine Multiset.mem_map_of_mem _ ?_
        change _ ∈ ∑ r, (b r).edges1.map (Sym2.map (scalarDisjointUnionIncl b r))
        rw [← Multiset.count_pos, multiset_count_finset_sum]
        exact Finset.sum_pos' (fun _ _ ↦ Nat.zero_le _)
          ⟨j₀, Finset.mem_univ j₀, Multiset.count_pos.mpr (Multiset.mem_map_of_mem _ he₀)⟩
      have he_mem : s(y₁, y₂).map (qB j₀) ∈ γ.allEdges := by
        rw [hγ_all, hγE1]; exact Multiset.mem_add.mpr (Or.inr he_memT)
      have hc2 : 2 ≤ γ.edges1.count (s(y₁, y₂).map (qB j₀)) := by
        rcases (Finset.mem_filter.mp hv_iso).2 _ he_mem
            (Sym2.mem_map.mpr ⟨y₁, Sym2.mem_mk_left _ _, rfl⟩) with hd | hc
        · exact False.elim (hnodiag _ he_mem hd)
        · rwa [hγ_all] at hc
      have hT_le1 := Multiset.nodup_iff_count_le_one.mp hT_nd (s(y₁, y₂).map (qB j₀))
      rw [hγE1, Multiset.count_add] at hc2
      exact Multiset.count_pos.mp (by omega)
  have hedges_eq : a.edges1.map (Sym2.map qA) = (b j₀).edges1.map (Sym2.map (qB j₀)) := by
    refine Multiset.ext.mpr fun e ↦ ?_
    by_cases hA : e ∈ a.edges1.map (Sym2.map qA)
    · have hB := (hmem_iff e).mp hA
      have hcA := Multiset.nodup_iff_count_le_one.mp hA_nd e
      have hcB := Multiset.nodup_iff_count_le_one.mp hBj0_nd e
      have hpA := Multiset.count_pos.mpr hA
      have hpB := Multiset.count_pos.mpr hB
      omega
    · have hB : e ∉ (b j₀).edges1.map (Sym2.map (qB j₀)) := fun h ↦ hA ((hmem_iff e).mpr h)
      rw [Multiset.count_eq_zero.mpr hA, Multiset.count_eq_zero.mpr hB]
  -- Step D: Construct `φ : ScalarDiagram.Iso a (b j₀)` satisfying `qB j₀ (φ u) = qA u`!
  have hrange_A : ∀ u : Fin a.numVerts, ∃ v : Fin (b j₀).numVerts, qB j₀ v = qA u := by
    intro u
    obtain ⟨e, he, hue⟩ := a.no_isolated u
    have he1 : e ∈ a.edges1 := by
      rcases Multiset.mem_add.mp he with h1 | h2
      · exact h1
      · rw [ha.1.1] at h2; exact False.elim (Multiset.notMem_zero _ h2)
    have hmem : e.map qA ∈ (b j₀).edges1.map (Sym2.map (qB j₀)) := by
      rw [← hedges_eq]; exact Multiset.mem_map_of_mem _ he1
    obtain ⟨e', _, he'⟩ := Multiset.mem_map.mp hmem
    have hq_in : qA u ∈ e'.map (qB j₀) := by rw [he']; exact Sym2.mem_map.mpr ⟨u, hue, rfl⟩
    obtain ⟨v, _, hv⟩ := Sym2.mem_map.mp hq_in
    exact ⟨v, hv⟩
  have hrange_B : ∀ v : Fin (b j₀).numVerts, ∃ u : Fin a.numVerts, qA u = qB j₀ v := by
    intro v
    obtain ⟨e, he, hve⟩ := (b j₀).no_isolated v
    have he1 : e ∈ (b j₀).edges1 := by
      rcases Multiset.mem_add.mp he with h1 | h2
      · exact h1
      · rw [(hb j₀).1.1] at h2; exact False.elim (Multiset.notMem_zero _ h2)
    have hmem : e.map (qB j₀) ∈ a.edges1.map (Sym2.map qA) := by
      rw [hedges_eq]; exact Multiset.mem_map_of_mem _ he1
    obtain ⟨e', _, he'⟩ := Multiset.mem_map.mp hmem
    have hq_in : qB j₀ v ∈ e'.map qA := by rw [he']; exact Sym2.mem_map.mpr ⟨v, hve, rfl⟩
    obtain ⟨u, _, hu⟩ := Sym2.mem_map.mp hq_in
    exact ⟨u, hu⟩
  let toF (u : Fin a.numVerts) : Fin (b j₀).numVerts := Classical.choose (hrange_A u)
  have htoF_spec : ∀ u, qB j₀ (toF u) = qA u := fun u ↦ Classical.choose_spec (hrange_A u)
  have htoF_bij : Function.Bijective toF :=
    ⟨fun u₁ u₂ h ↦ hqA_inj (by rw [← htoF_spec u₁, ← htoF_spec u₂, h]),
     fun v ↦ by
      obtain ⟨u, hu⟩ := hrange_B v
      exact ⟨u, hqB_inj j₀ ((htoF_spec u).trans hu)⟩⟩
  let φ : ScalarDiagram.Iso a (b j₀) :=
    { toEquiv := Equiv.ofBijective toF htoF_bij
      map_edges1 := by
        apply Multiset.map_injective (Sym2.map.injective (hqB_inj j₀))
        rw [Multiset.map_map]
        have hcomp : a.edges1.map (Sym2.map (qB j₀) ∘ Sym2.map (Equiv.ofBijective toF htoF_bij)) =
            a.edges1.map (Sym2.map qA) := by
          refine Multiset.map_congr rfl fun e _ ↦ ?_
          induction e using Sym2.ind with | _ x y =>
          simp only [Function.comp_apply, Sym2.map_mk]
          change s(qB j₀ (toF x), qB j₀ (toF y)) = s(qA x, qA y)
          rw [htoF_spec x, htoF_spec y]
        rw [hcomp, hedges_eq]
      map_edges2 := by simp [ha.1.1, (hb j₀).1.1] }
  refine ⟨j₀, φ, ?_⟩
  ext w₁ w₂
  rw [patOfIsoS_rel j₀ φ w₁ w₂]
  rw [← unrootedQuotientMap_eq_iff P.1 w₁ w₂]
  have hq_eq : ∀ w, q w = qT (collapseMapS j₀ φ w) := fun w ↦ by
    obtain ⟨⟨_ | _ | r, hr⟩, x, rfl⟩ := disjointUnion_vertex_cases f w
    · change qA x = qT (collapseMapS j₀ φ (scalarDisjointUnionIncl (twoFamS a t) 0 x))
      rw [collapseMapS_incl0]
      exact (htoF_spec x).symm
    · change qT x = qT (collapseMapS j₀ φ (scalarDisjointUnionIncl (twoFamS a t) 1 x))
      rw [collapseMapS_incl1]
    · omega
  change q w₁ = q w₂ ↔ _
  rw [hq_eq w₁, hq_eq w₂]
  exact ⟨fun h ↦ hqT_inj h, fun h ↦ congrArg qT h⟩

/-! ### Section 3: Two-Factor Product Rule and Scalar Hermite Classification (`lem:Ztau-hermite`) -/

private lemma finset_toList_map_sum_hs {α : Type*} (s : Finset α) (f : α → ℝ) :
    (s.toList.map f).sum = ∑ x ∈ s, f x := by
  rw [← Multiset.sum_coe, ← Multiset.map_coe, Finset.coe_toList]; rfl

private lemma multiset_count_coe_eq_card_hs {α : Type*} [DecidableEq α] (L : List α) (x : α) :
    (L : Multiset α).count x = (Finset.univ.filter (fun j : Fin L.length ↦ L.get j = x)).card := by
  induction L with
  | nil => simp
  | cons y ys ih =>
    change (y ::ₘ (ys : Multiset α)).count x =
      (Finset.univ.filter (fun j : Fin (ys.length + 1) ↦ (y :: ys).get j = x)).card
    rw [Multiset.count_cons, ih]
    have hfin : (Finset.univ.filter (fun j : Fin (ys.length + 1) ↦ (y :: ys).get j = x)).card =
        (if y = x then 1 else 0) +
        (Finset.univ.filter (fun j : Fin ys.length ↦ ys.get j = x)).card := by
      rw [Finset.card_eq_sum_ones, Finset.sum_filter, Fin.sum_univ_succ,
        Finset.card_eq_sum_ones, Finset.sum_filter]
      rfl
    rw [hfin]; by_cases hy : y = x <;> simp [hy, Ne.symm, add_comm]

private lemma disjointUnion_eq_of_length_eq {n m : ℕ} (h : n = m)
    (f : Fin n → ScalarDiagram) (g : Fin m → ScalarDiagram)
    (hfg : ∀ i : Fin n, f i = g (Fin.cast h i)) :
    ScalarDiagram.disjointUnion f = ScalarDiagram.disjointUnion g := by
  subst h
  congr 1
  funext i
  exact hfg i

/-- **Two-factor product rule for unlabeled trees and forests**:
for any unlabeled tree $\tau \in \mathcal{T}_{\mathrm{scalar}}$ and unlabeled forest
$\rho \in \mathcal{F}_{\mathrm{scalar}}$ with $c = \rho.\mathrm{components}.\mathrm{card}$,
$$n^{-1/2} Z_\tau \cdot n^{-c/2} Z_\rho \simeq_\infty
  n^{-(c+1)/2} Z_{\tau \sqcup \rho} +
  (\rho.\mathrm{components}.\mathrm{count}\;\tau) \cdot |\mathrm{Aut}(\tau)| \cdot
  n^{-(c-1)/2} Z_{\rho - \tau}.$$ -/
theorem unlabeledTree_mul_unlabeledForest_eqInf (τ : UnlabeledTree) (ρ : UnlabeledForest) :
    ScalarDiagramEqInf
      (fun n A ↦ ((n : ℝ) ^ (-(1 : ℝ) / 2) * τ.1.evalScalar A) *
        ((n : ℝ) ^ (-(ρ.1.numComponents : ℝ) / 2) * ρ.1.evalScalar A))
      (fun n A ↦
        (n : ℝ) ^ (-((disjointUnionTreeMultiset (τ ::ₘ ρ.components)).1.numComponents : ℝ) / 2) *
          (disjointUnionTreeMultiset (τ ::ₘ ρ.components)).1.evalScalar A +
        ((ρ.components.count τ : ℝ) * (τ.1.autCard : ℝ)) *
          ((n : ℝ) ^ (-((disjointUnionTreeMultiset (ρ.components.erase τ)).1.numComponents : ℝ)
            / 2) *
          (disjointUnionTreeMultiset (ρ.components.erase τ)).1.evalScalar A)) := by
  classical
  obtain ⟨L, hL⟩ := Quot.exists_rep ρ.components
  have hL_eq : (L : Multiset UnlabeledTree) = ρ.components := hL
  rcases L with _ | ⟨τ₀, L'⟩
  · have hρ0 : ρ.components = 0 := hL_eq.symm
    have hρ_empty : ρ.1 = ScalarFourierDiagram.empty := by
      rw [← disjointUnionTreeMultiset_components ρ, hρ0]
      have h0 : (([] : List UnlabeledTree) : Multiset UnlabeledTree) = 0 := rfl
      rw [← h0, disjointUnionTreeMultiset_coe, disjointUnionTreeFamily_val]
      refine Quotient.sound ⟨{
        toEquiv := Equiv.refl _
        map_edges1 := by simp
        map_edges2 := by simp }⟩
    have hτ_single : (disjointUnionTreeMultiset (τ ::ₘ 0)).1 = τ.1 := by
      let ρτ : UnlabeledForest := ⟨τ.1, τ.2.isForest⟩
      have h1 : ρτ.components = τ ::ₘ 0 := by
        simpa [ρτ] using UnlabeledForest.components_single τ
      rw [← h1, disjointUnionTreeMultiset_components]
    have hρ_c : ρ.1.numComponents = 0 := by
      rw [← UnlabeledForest.components_card ρ, hρ0]; rfl
    have hτ_c : (disjointUnionTreeMultiset (τ ::ₘ 0)).1.numComponents = 1 := by
      rw [disjointUnionTreeMultiset_numComponents]; rfl
    have heq : (fun (n : ℕ) (A : Matrix (Fin n) (Fin n) ℝ) ↦
        ((n : ℝ) ^ (-(1 : ℝ) / 2) * τ.1.evalScalar A) *
          ((n : ℝ) ^ (-(ρ.1.numComponents : ℝ) / 2) * ρ.1.evalScalar A)) =
        (fun (n : ℕ) (A : Matrix (Fin n) (Fin n) ℝ) ↦
          (n : ℝ) ^ (-((disjointUnionTreeMultiset (τ ::ₘ ρ.components)).1.numComponents : ℝ) / 2) *
            (disjointUnionTreeMultiset (τ ::ₘ ρ.components)).1.evalScalar A +
          ((ρ.components.count τ : ℝ) * (τ.1.autCard : ℝ)) *
            ((n : ℝ) ^ (-((disjointUnionTreeMultiset (ρ.components.erase τ)).1.numComponents : ℝ)
              / 2) *
            (disjointUnionTreeMultiset (ρ.components.erase τ)).1.evalScalar A)) := by
      funext n A
      rw [hρ_c, hρ0, hρ_empty, hτ_c, hτ_single, Multiset.count_zero]
      have hemp : ScalarFourierDiagram.empty.evalScalar A = 1 := ScalarDiagram.evalScalar_empty A
      rw [hemp]; simp
    rw [heq]; exact ScalarDiagramEqInf.refl _
  let L : List UnlabeledTree := τ₀ :: L'
  let m := L'.length
  let b : Fin (m + 1) → ScalarDiagram := fun j ↦ Quotient.out (L.get j).1
  have hb : ∀ j, (b j).IsTree := fun j ↦ by
    have h := (L.get j).2; rwa [← Quotient.out_eq (L.get j).1] at h
  let a : ScalarDiagram := Quotient.out τ.1
  have ha : a.IsTree := by
    have h := τ.2; rwa [← Quotient.out_eq τ.1] at h
  let t : ScalarDiagram := ScalarDiagram.disjointUnion b
  have ha_mk : ScalarFourierDiagram.mk a = τ.1 := Quotient.out_eq τ.1
  have ht_mk : ScalarFourierDiagram.mk t = ρ.1 := by
    rw [← disjointUnionTreeMultiset_components ρ, ← hL_eq, disjointUnionTreeMultiset_coe,
      disjointUnionTreeFamily_val]
    rfl
  have hcons_mk : ScalarFourierDiagram.mk (ScalarDiagram.disjointUnion (Fin.cons a b)) =
      (disjointUnionTreeMultiset (τ ::ₘ ρ.components)).1 := by
    have hcons_L : ((τ :: L : List UnlabeledTree) : Multiset UnlabeledTree) =
      τ ::ₘ ρ.components := by
      rw [← hL_eq]; rfl
    rw [← hcons_L, disjointUnionTreeMultiset_coe, disjointUnionTreeFamily_val]
    apply congrArg ScalarFourierDiagram.mk
    apply congrArg ScalarDiagram.disjointUnion
    funext r
    cases r using Fin.cases with
    | zero => rfl
    | succ j => rfl
  have hρ_c : ρ.1.numComponents = m + 1 := by
    rw [← UnlabeledForest.components_card ρ, ← hL_eq, Multiset.coe_card]; rfl
  have hcons_c : (disjointUnionTreeMultiset (τ ::ₘ ρ.components)).1.numComponents = m + 2 := by
    rw [disjointUnionTreeMultiset_numComponents, Multiset.card_cons, ← hL_eq, Multiset.coe_card]
    rfl
  let f := twoFamS a t
  let G := ScalarDiagram.disjointUnion f
  let P_bot : ScalarIntersectionPattern f :=
    ⟨⊥, fun r u v h ↦ (scalarDisjointUnionIncl f r).injective h⟩
  let S_good : Finset (ScalarIntersectionPattern f) :=
    Finset.univ.filter (fun P ↦ P ≠ P_bot ∧ (G.quotientBy P.1).combExponent = (m + 2 : ℤ))
  let S_neg : Finset (ScalarIntersectionPattern f) :=
    Finset.univ.filter (fun P ↦ P ≠ P_bot ∧ (G.quotientBy P.1).combExponent ≠ (m + 2 : ℤ))
  have hdisj_gn : Disjoint S_good S_neg :=
    Finset.disjoint_filter.mpr fun _ _ h1 h2 ↦ h2.2 h1.2
  have hunion_nonbot : S_good ∪ S_neg = Finset.univ.erase P_bot := by
    ext P
    simp only [S_good, S_neg, Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and,
      Finset.mem_erase]
    tauto
  -- Step 1: Identify `S_good` with `Σ j : Fin (m + 1), ScalarDiagram.Iso a (b j)`!
  have hgood_img : S_good =
      Finset.univ.image
        (fun p : Σ j : Fin (m + 1), ScalarDiagram.Iso a (b j) ↦ patOfIsoS p.1 p.2) := by
    ext P
    simp only [S_good, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_image]
    constructor
    · rintro ⟨hP_ne, hord⟩
      have hne1 : P.1 ≠ ⊥ := fun h ↦ hP_ne (Subtype.ext h)
      obtain ⟨j₀, φ, rfl⟩ := (twoFamS_nonbot_bound_and_char ha hb P hne1).2 hord
      exact ⟨⟨j₀, φ⟩, rfl⟩
    · rintro ⟨⟨j₀, φ⟩, rfl⟩
      exact ⟨fun h ↦ patOfIsoS_ne_bot ha j₀ φ (congrArg Subtype.val h),
        (patOfIsoS_quotient_eqInf ha hb j₀ φ).1⟩
  -- Step 2: Count `S_good.card = (ρ.components.count τ) * τ.1.autCard`!
  have hgood_card : S_good.card = ρ.components.count τ * τ.1.autCard := by
    rw [hgood_img, Finset.card_image_of_injective _ (patOfIsoS_injective ha),
      Finset.card_univ, Fintype.card_sigma]
    have hcnt_L : ρ.components.count τ =
        (Finset.univ.filter (fun j : Fin (m + 1) ↦ L.get j = τ)).card := by
      rw [← hL_eq]; exact multiset_count_coe_eq_card_hs L τ
    rw [hcnt_L, Finset.card_eq_sum_ones, Finset.sum_filter, Finset.sum_mul]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    by_cases hj : L.get j = τ
    · rw [ite_eq_left hj, one_mul]
      have hiso : Nonempty (ScalarDiagram.Iso a (b j)) := by
        have hb_mk : ScalarFourierDiagram.mk (b j) = (L.get j).1 := Quotient.out_eq _
        exact Quotient.exact (show ScalarFourierDiagram.mk a = ScalarFourierDiagram.mk (b j) by
          rw [ha_mk, hb_mk, hj])
      have hcard_eq := scalarDiagram_iso_autCard hiso
      have haut : a.autCard = τ.1.autCard := congrArg ScalarFourierDiagram.autCard ha_mk
      rw [hcard_eq, haut]
    · rw [ite_eq_right hj, zero_mul]
      rw [Fintype.card_eq_zero_iff]
      refine ⟨fun φ ↦ hj ?_⟩
      apply Subtype.ext
      have heq : ScalarFourierDiagram.mk (b j) = ScalarFourierDiagram.mk a :=
        Quotient.sound ⟨φ.symm⟩
      have hb_mk : ScalarFourierDiagram.mk (b j) = (L.get j).1 := Quotient.out_eq _
      rwa [hb_mk, ha_mk] at heq
  -- Step 3: Every `P ∈ S_good` reduces to `n^{-c'/2} * (disjointUnionTreeMultiset
  -- (ρ.components.erase τ)).1`!
  have hgood_eqInf : ∀ P ∈ S_good,
      ScalarDiagramEqInf
        (fun n A ↦ (n : ℝ) ^ (-((m + 2 : ℕ) : ℝ) / 2) * (G.quotientBy P.1).evalScalar A)
        (fun n A ↦
          (n : ℝ) ^ (-((disjointUnionTreeMultiset (ρ.components.erase τ)).1.numComponents : ℝ)
            / 2) *
          (disjointUnionTreeMultiset (ρ.components.erase τ)).1.evalScalar A) := by
    intro P hP
    rw [hgood_img, Finset.mem_image] at hP
    obtain ⟨⟨j₀, φ⟩, _, rfl⟩ := hP
    have hτ_eq : L.get j₀ = τ := by
      apply Subtype.ext
      have heq : ScalarFourierDiagram.mk (b j₀) = ScalarFourierDiagram.mk a :=
        Quotient.sound ⟨φ.symm⟩
      have hb_mk : ScalarFourierDiagram.mk (b j₀) = (L.get j₀).1 := Quotient.out_eq _
      rwa [hb_mk, ha_mk] at heq
    have hred := (patOfIsoS_quotient_eqInf ha hb j₀ φ).2
    let g : Fin m → UnlabeledTree := fun i ↦ L.get (j₀.succAbove i)
    let L₀ : List UnlabeledTree := List.ofFn g
    have herase : (L₀ : Multiset UnlabeledTree) = ρ.components.erase τ := by
      have hcons_eq : τ ::ₘ (L₀ : Multiset UnlabeledTree) = ρ.components := by
        rw [← hL_eq, Multiset.ext]; intro x
        rw [Multiset.count_cons, multiset_count_coe_eq_card_hs L₀ x,
          multiset_count_coe_eq_card_hs L x]
        have hL0_card : (Finset.univ.filter (fun i : Fin L₀.length ↦ L₀.get i = x)).card =
            (Finset.univ.filter (fun i : Fin m ↦ g i = x)).card := by
          refine Finset.card_bij (fun i _ ↦ Fin.cast List.length_ofFn i)
            (fun i hi ↦ ?_) (fun i₁ _ i₂ _ h ↦ Fin.cast_injective _ h) (fun j hj ↦ ?_)
          · simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hi ⊢
            simpa [L₀, Fin.cast] using hi
          · refine ⟨Fin.cast List.length_ofFn.symm j, ?_, by simp⟩
            simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hj ⊢
            simpa [L₀, Fin.cast] using hj
        rw [hL0_card, Finset.card_eq_sum_ones, Finset.sum_filter,
          Finset.card_eq_sum_ones, Finset.sum_filter]
        change (∑ a : Fin m, if g a = x then 1 else 0) + (if x = τ then 1 else 0) =
          ∑ a : Fin (m + 1), if L.get a = x then 1 else 0
        rw [Fin.sum_univ_succAbove (fun j : Fin (m + 1) ↦ if L.get j = x then 1 else 0) j₀,
          hτ_eq]
        by_cases hx : x = τ <;> simp [hx, Ne.symm, g, add_comm]
      rw [← hcons_eq, Multiset.erase_cons_head]
    have herase_c : (disjointUnionTreeMultiset (ρ.components.erase τ)).1.numComponents = m := by
      rw [disjointUnionTreeMultiset_numComponents, ← herase, Multiset.coe_card, List.length_ofFn]
    have htarget : ScalarFourierDiagram.mk
        (ScalarDiagram.disjointUnion (fun i : Fin m ↦ b (j₀.succAbove i))) =
        (disjointUnionTreeMultiset (ρ.components.erase τ)).1 := by
      rw [← herase, disjointUnionTreeMultiset_coe, disjointUnionTreeFamily_val]
      apply congrArg ScalarFourierDiagram.mk
      refine disjointUnion_eq_of_length_eq List.length_ofFn.symm _ _ fun i ↦ ?_
      have hget : L₀.get (Fin.cast List.length_ofFn.symm i) = g i := by simp [L₀]
      rw [hget]
    have heval_eq : (fun (n : ℕ) (A : Matrix (Fin n) (Fin n) ℝ) ↦
        (n : ℝ) ^ (-(m : ℝ) / 2) *
          (ScalarDiagram.disjointUnion (fun i : Fin m ↦ b (j₀.succAbove i))).evalScalar A) =
        (fun (n : ℕ) (A : Matrix (Fin n) (Fin n) ℝ) ↦
          (n : ℝ) ^ (-((disjointUnionTreeMultiset (ρ.components.erase τ)).1.numComponents : ℝ)
            / 2) *
          (disjointUnionTreeMultiset (ρ.components.erase τ)).1.evalScalar A) := by
      funext n A
      rw [herase_c, ← htarget]; rfl
    rwa [heval_eq] at hred
  -- Step 4: Every `P ∈ S_neg` scaled by `n^{-(m+2)/2}` is combinatorially negligible!
  have hneg_P : ∀ P ∈ S_neg,
      IsCombNegScalarTerm (fun n ↦ (n : ℝ) ^ (-((m + 2 : ℕ) : ℝ) / 2)) (G.quotientBy P.1) := by
    intro P hP
    obtain ⟨hP_ne, hne⟩ := (Finset.mem_filter.mp hP).2
    have hne1 : P.1 ≠ ⊥ := fun h ↦ hP_ne (Subtype.ext h)
    have hle := (twoFamS_nonbot_bound_and_char ha hb P hne1).1
    refine ⟨m + 2, coeffDecayHalf_pow_neg_half (m + 2), ?_⟩
    dsimp only [G, f, t] at hne ⊢
    omega
  -- Step 5: Assemble the sum over `P_bot`, `S_good`, and `S_neg`!
  have hsum_good : ScalarDiagramEqInf
      (fun n A ↦ ∑ P ∈ S_good,
        (n : ℝ) ^ (-((m + 2 : ℕ) : ℝ) / 2) * (G.quotientBy P.1).evalScalar A)
      (fun n A ↦ ((ρ.components.count τ : ℝ) * (τ.1.autCard : ℝ)) *
        ((n : ℝ) ^ (-((disjointUnionTreeMultiset (ρ.components.erase τ)).1.numComponents : ℝ) / 2) *
          (disjointUnionTreeMultiset (ρ.components.erase τ)).1.evalScalar A)) := by
    have h1 : ∀ T : Finset (ScalarIntersectionPattern f),
        (∀ P ∈ T, ScalarDiagramEqInf
          (fun n A ↦ (n : ℝ) ^ (-((m + 2 : ℕ) : ℝ) / 2) * (G.quotientBy P.1).evalScalar A)
          (fun n A ↦
            (n : ℝ) ^ (-((disjointUnionTreeMultiset (ρ.components.erase τ)).1.numComponents : ℝ)
              / 2) *
            (disjointUnionTreeMultiset (ρ.components.erase τ)).1.evalScalar A)) →
        ScalarDiagramEqInf
          (fun n A ↦ ∑ P ∈ T,
            (n : ℝ) ^ (-((m + 2 : ℕ) : ℝ) / 2) * (G.quotientBy P.1).evalScalar A)
          (fun n A ↦ ∑ _P ∈ T,
            (n : ℝ) ^ (-((disjointUnionTreeMultiset (ρ.components.erase τ)).1.numComponents : ℝ)
              / 2) *
            (disjointUnionTreeMultiset (ρ.components.erase τ)).1.evalScalar A) := by
      intro T
      induction T using Finset.induction_on with
      | empty => intro _; simp only [Finset.sum_empty]; exact ScalarDiagramEqInf.refl _
      | @insert P S hP_not ih =>
        intro hsub
        have hP := hsub P (Finset.mem_insert_self P S)
        have hS := ih (fun Q hQ ↦ hsub Q (Finset.mem_insert_of_mem hQ))
        simpa only [Finset.sum_insert hP_not] using ScalarDiagramEqInf.add hP hS
    have h1' := h1 S_good hgood_eqInf
    have h2 : (fun (n : ℕ) (A : Matrix (Fin n) (Fin n) ℝ) ↦
        ∑ _P ∈ S_good,
          (n : ℝ) ^ (-((disjointUnionTreeMultiset (ρ.components.erase τ)).1.numComponents : ℝ)
            / 2) *
          (disjointUnionTreeMultiset (ρ.components.erase τ)).1.evalScalar A) =
        (fun (n : ℕ) (A : Matrix (Fin n) (Fin n) ℝ) ↦
          ((ρ.components.count τ : ℝ) * (τ.1.autCard : ℝ)) *
            ((n : ℝ) ^ (-((disjointUnionTreeMultiset (ρ.components.erase τ)).1.numComponents : ℝ)
              / 2) *
            (disjointUnionTreeMultiset (ρ.components.erase τ)).1.evalScalar A)) := by
      funext n A
      rw [Finset.sum_const, nsmul_eq_mul, hgood_card, Nat.cast_mul]
    rwa [h2] at h1'
  have hneg_part : ScalarDiagramEqInf
      (fun n A ↦ ((n : ℝ) ^ (-(1 : ℝ) / 2) * τ.1.evalScalar A) *
        ((n : ℝ) ^ (-(ρ.1.numComponents : ℝ) / 2) * ρ.1.evalScalar A))
      (fun n A ↦
        (n : ℝ) ^ (-((disjointUnionTreeMultiset (τ ::ₘ ρ.components)).1.numComponents : ℝ) / 2) *
          (disjointUnionTreeMultiset (τ ::ₘ ρ.components)).1.evalScalar A +
        ∑ P ∈ S_good, (n : ℝ) ^ (-((m + 2 : ℕ) : ℝ) / 2) * (G.quotientBy P.1).evalScalar A) := by
    refine ⟨S_neg.toList.map (fun P ↦ (fun n ↦ (n : ℝ) ^ (-((m + 2 : ℕ) : ℝ) / 2),
        G.quotientBy P.1)), ?_, ?_⟩
    · intro x hx
      obtain ⟨P, hPm, rfl⟩ := List.mem_map.mp hx
      exact hneg_P P (Finset.mem_toList.mp hPm)
    · intro n hn A _
      have hpos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn
      have ha_ev : τ.1.evalScalar A = a.evalScalar A := by rw [← ha_mk]; rfl
      have ht_ev : ρ.1.evalScalar A = t.evalScalar A := by rw [← ht_mk]; rfl
      have hprod := prod_evalScalar_eq_sum_intersectionPattern f A
      rw [Fin.prod_univ_two] at hprod
      have hbot_ev : (G.quotientBy P_bot.1).evalScalar A =
          (disjointUnionTreeMultiset (τ ::ₘ ρ.components)).1.evalScalar A := by
        rw [← hcons_mk]
        exact (disjointUnion_twoFamS_bot_iso a b).some.evalScalar_eq A
      have hsplit : ∑ P : ScalarIntersectionPattern f, (G.quotientBy P.1).evalScalar A =
          (G.quotientBy P_bot.1).evalScalar A +
          (∑ P ∈ S_good, (G.quotientBy P.1).evalScalar A) +
          ∑ P ∈ S_neg, (G.quotientBy P.1).evalScalar A := by
        rw [← Finset.add_sum_erase _ _ (Finset.mem_univ P_bot), ← hunion_nonbot,
          Finset.sum_union hdisj_gn, add_assoc]
      have hpow : (n : ℝ) ^ (-(1 : ℝ) / 2) * (n : ℝ) ^ (-((m + 1 : ℕ) : ℝ) / 2) =
          (n : ℝ) ^ (-((m + 2 : ℕ) : ℝ) / 2) := by
        rw [← Real.rpow_add hpos]
        congr 1; push_cast; ring
      dsimp only
      rw [ha_ev, ht_ev, hρ_c, hcons_c]
      have hlhs : ((n : ℝ) ^ (-(1 : ℝ) / 2) * a.evalScalar A) *
          ((n : ℝ) ^ (-((m + 1 : ℕ) : ℝ) / 2) * t.evalScalar A) =
          (n : ℝ) ^ (-((m + 2 : ℕ) : ℝ) / 2) * (a.evalScalar A * t.evalScalar A) := by
        rw [← hpow]; ring
      rw [hlhs]
      change (n : ℝ) ^ (-((m + 2 : ℕ) : ℝ) / 2) * ((f 0).evalScalar A * (f 1).evalScalar A) - _ = _
      rw [hprod, hsplit, hbot_ev, List.map_map]
      have hsum := finset_toList_map_sum_hs S_neg
        (fun P ↦ (n : ℝ) ^ (-((m + 2 : ℕ) : ℝ) / 2) * (G.quotientBy P.1).evalScalar A)
      change _ = (S_neg.toList.map
        (fun P ↦ (n : ℝ) ^ (-((m + 2 : ℕ) : ℝ) / 2) * (G.quotientBy P.1).evalScalar A)).sum
      rw [hsum, ← Finset.mul_sum, ← Finset.mul_sum]
      ring
  exact ScalarDiagramEqInf.trans hneg_part
    (ScalarDiagramEqInf.add (ScalarDiagramEqInf.refl _) hsum_good)

private lemma isOrderAtMostOne_unlabeledForest (ρ : UnlabeledForest) :
    IsOrderAtMostOneScalarExpr
      (fun n A ↦ (n : ℝ) ^ (-(ρ.1.numComponents : ℝ) / 2) * ρ.1.evalScalar A) := by
  let a := Quotient.out ρ.1
  have ha_for : a.IsForest := by
    have h := ρ.2; rwa [← Quotient.out_eq ρ.1] at h
  have ha_c : a.numComponents = ρ.1.numComponents :=
    congrArg ScalarFourierDiagram.numComponents (Quotient.out_eq ρ.1)
  have ha_cI : a.numIsolatedComponents = 0 := by
    change ((componentsFinset a.allEdges).filter (fun S ↦ S ⊆ a.isolatedSet)).card = 0
    rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
    intro S hS hsub
    obtain ⟨v, _, rfl⟩ := Finset.mem_image.mp hS
    have hv_iso : v ∈ a.isolatedSet := hsub (mem_compOf_self _ _)
    obtain ⟨e, he, hve⟩ := a.no_isolated v
    have he1 : e ∈ a.edges1 := by
      rcases Multiset.mem_add.mp he with h1 | h2
      · exact h1
      · rw [ha_for.1.1] at h2; exact False.elim (Multiset.notMem_zero _ h2)
    have hall : a.allEdges = a.edges1 := by simp [ScalarDiagram.allEdges_eq, ha_for.1.1]
    rcases (Finset.mem_filter.mp hv_iso).2 e (by rwa [hall]) hve with hd | hc2
    · exact ha_for.1.2.2 e he1 hd
    · rw [hall] at hc2
      have hle := Multiset.nodup_iff_count_le_one.mp ha_for.1.2.1 e
      omega
  refine ⟨[(fun n ↦ (n : ℝ) ^ (-(ρ.1.numComponents : ℝ) / 2), a)], ?_, fun n _ A _ ↦ ?_⟩
  · intro t ht
    simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
    subst ht
    refine ⟨ρ.1.numComponents, coeffDecayHalf_pow_neg_half _, ?_⟩
    have hle := ScalarDiagram.combExponent_le_components a
    dsimp only
    rw [ha_c, ha_cI] at hle; omega
  · simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero]
    have heq : ScalarFourierDiagram.mk a = ρ.1 := Quotient.out_eq ρ.1
    rw [← heq]; rfl

private lemma isOrderAtMostOne_unlabeledTree (τ : UnlabeledTree) :
    IsOrderAtMostOneScalarExpr
      (fun n A ↦ (n : ℝ) ^ (-(1 : ℝ) / 2) * τ.1.evalScalar A) := by
  let ρ : UnlabeledForest := ⟨τ.1, τ.2.isForest⟩
  have hc : ρ.1.numComponents = 1 := by
    rw [← UnlabeledForest.components_card ρ, UnlabeledForest.components_single τ]
    simp
  simpa [ρ, hc] using isOrderAtMostOne_unlabeledForest ρ

private lemma isOrderAtMostOne_genHermite_unlabeledTree (τ : UnlabeledTree) (d : ℕ) :
    IsOrderAtMostOneScalarExpr
      (fun n A ↦ (genHermitePoly d (τ.1.autCard : ℝ)).eval
        ((n : ℝ) ^ (-(1 : ℝ) / 2) * τ.1.evalScalar A)) := by
  have hpoly : ∀ (p : ℝ[X]), IsOrderAtMostOneScalarExpr
      (fun n A ↦ p.eval ((n : ℝ) ^ (-(1 : ℝ) / 2) * τ.1.evalScalar A)) := fun p ↦ by
    induction p using Polynomial.induction_on' with
    | add p q ihp ihq => simpa only [Polynomial.eval_add] using ihp.add ihq
    | monomial k c =>
      have hpow : ∀ m : ℕ, IsOrderAtMostOneScalarExpr
          (fun n A ↦ ((n : ℝ) ^ (-(1 : ℝ) / 2) * τ.1.evalScalar A) ^ m) := fun m ↦ by
        induction m with
        | zero => simpa using IsOrderAtMostOneScalarExpr.const 1
        | succ m ihm => simpa only [pow_succ] using ihm.mul (isOrderAtMostOne_unlabeledTree τ)
      simpa only [Polynomial.eval_monomial] using
        (IsOrderAtMostOneScalarExpr.const c).mul (hpow k)
  exact hpoly _

/-- Multiplying an unlabeled forest `ρ` (containing no component isomorphic to `τ`) by
`h_d(n^{-1/2} Z_τ; |Aut(τ)|)` adds `d` copies of `τ` to `ρ` up to combinatorially negligible
terms. -/
theorem genHermite_mul_unlabeledForest_eqInf (τ : UnlabeledTree) (d : ℕ) (ρ : UnlabeledForest)
    (h0 : ρ.components.count τ = 0) :
    ScalarDiagramEqInf
      (fun n A ↦ (genHermitePoly d (τ.1.autCard : ℝ)).eval
          ((n : ℝ) ^ (-(1 : ℝ) / 2) * τ.1.evalScalar A) *
        ((n : ℝ) ^ (-(ρ.1.numComponents : ℝ) / 2) * ρ.1.evalScalar A))
      (fun n A ↦
        (n : ℝ) ^ (-((disjointUnionTreeMultiset (Multiset.replicate d τ +
          ρ.components)).1.numComponents : ℝ)
          / 2) *
        (disjointUnionTreeMultiset (Multiset.replicate d τ + ρ.components)).1.evalScalar A) := by
  induction d using Nat.strong_induction_on with
  | ind d ih =>
    match d with
    | 0 =>
      simp only [genHermitePoly_zero, Polynomial.eval_one, one_mul, Multiset.replicate_zero,
        zero_add, disjointUnionTreeMultiset_components]
      exact ScalarDiagramEqInf.refl _
    | 1 =>
      simp only [genHermitePoly_one, Polynomial.eval_X, Multiset.replicate_one,
        Multiset.singleton_add]
      have h1 := unlabeledTree_mul_unlabeledForest_eqInf τ ρ
      simpa only [h0, Nat.cast_zero, zero_mul, add_zero] using h1
    | k + 2 =>
      have hih1 := ih (k + 1) (by omega)
      have hih0 := ih k (by omega)
      let ρ1 := disjointUnionTreeMultiset (Multiset.replicate (k + 1) τ + ρ.components)
      let ρ0 := disjointUnionTreeMultiset (Multiset.replicate k τ + ρ.components)
      let ρ2 := disjointUnionTreeMultiset (Multiset.replicate (k + 2) τ + ρ.components)
      have hcnt1 : ρ1.components.count τ = k + 1 := by
        dsimp only [ρ1]
        rw [components_disjointUnionTreeMultiset, Multiset.count_add, Multiset.count_replicate_self,
          h0, add_zero]
      have hadd1 : τ ::ₘ ρ1.components = Multiset.replicate (k + 2) τ + ρ.components := by
        dsimp only [ρ1]
        rw [components_disjointUnionTreeMultiset, ← Multiset.cons_add, ← Multiset.replicate_succ]
      have herase1 : ρ1.components.erase τ = Multiset.replicate k τ + ρ.components := by
        dsimp only [ρ1]
        rw [components_disjointUnionTreeMultiset, Multiset.replicate_succ, Multiset.cons_add,
          Multiset.erase_cons_head]
      have hmul1 : ScalarDiagramEqInf
          (fun n A ↦ ((n : ℝ) ^ (-(1 : ℝ) / 2) * τ.1.evalScalar A) *
            ((genHermitePoly (k + 1) (τ.1.autCard : ℝ)).eval
                ((n : ℝ) ^ (-(1 : ℝ) / 2) * τ.1.evalScalar A) *
              ((n : ℝ) ^ (-(ρ.1.numComponents : ℝ) / 2) * ρ.1.evalScalar A)))
          (fun n A ↦ ((n : ℝ) ^ (-(1 : ℝ) / 2) * τ.1.evalScalar A) *
            ((n : ℝ) ^ (-(ρ1.1.numComponents : ℝ) / 2) * ρ1.1.evalScalar A)) :=
        scalarDiagramEqInf_mul (ScalarDiagramEqInf.refl _) hih1
          (isOrderAtMostOne_unlabeledTree τ)
          ((isOrderAtMostOne_genHermite_unlabeledTree τ (k + 1)).mul
            (isOrderAtMostOne_unlabeledForest ρ))
      have hstep := unlabeledTree_mul_unlabeledForest_eqInf τ ρ1
      rw [hcnt1, hadd1, herase1] at hstep
      have hterm1 := ScalarDiagramEqInf.trans hmul1 hstep
      have hterm2 := ScalarDiagramEqInf.const_mul (-(((k + 1 : ℕ) : ℝ) * (τ.1.autCard : ℝ))) hih0
      have hcomb := ScalarDiagramEqInf.add hterm1 hterm2
      have hlhs : (fun (n : ℕ) (A : Matrix (Fin n) (Fin n) ℝ) ↦
          (genHermitePoly (k + 2) (τ.1.autCard : ℝ)).eval
              ((n : ℝ) ^ (-(1 : ℝ) / 2) * τ.1.evalScalar A) *
            ((n : ℝ) ^ (-(ρ.1.numComponents : ℝ) / 2) * ρ.1.evalScalar A)) =
          (fun (n : ℕ) (A : Matrix (Fin n) (Fin n) ℝ) ↦
            ((n : ℝ) ^ (-(1 : ℝ) / 2) * τ.1.evalScalar A) *
              ((genHermitePoly (k + 1) (τ.1.autCard : ℝ)).eval
                  ((n : ℝ) ^ (-(1 : ℝ) / 2) * τ.1.evalScalar A) *
                ((n : ℝ) ^ (-(ρ.1.numComponents : ℝ) / 2) * ρ.1.evalScalar A)) +
            (-(((k + 1 : ℕ) : ℝ) * (τ.1.autCard : ℝ))) *
              ((genHermitePoly k (τ.1.autCard : ℝ)).eval
                  ((n : ℝ) ^ (-(1 : ℝ) / 2) * τ.1.evalScalar A) *
                ((n : ℝ) ^ (-(ρ.1.numComponents : ℝ) / 2) * ρ.1.evalScalar A))) := by
        funext n A
        rw [genHermitePoly_add_two]
        simp only [Polynomial.eval_sub, Polynomial.eval_mul, Polynomial.eval_X,
          Polynomial.eval_smul, Polynomial.eval_C, smul_eq_mul]
        ring
      have hrhs : (fun (n : ℕ) (A : Matrix (Fin n) (Fin n) ℝ) ↦
          ((n : ℝ) ^ (-(ρ2.1.numComponents : ℝ) / 2) * ρ2.1.evalScalar A +
            (((k + 1 : ℕ) : ℝ) * (τ.1.autCard : ℝ)) *
              ((n : ℝ) ^ (-(ρ0.1.numComponents : ℝ) / 2) * ρ0.1.evalScalar A)) +
          (-(((k + 1 : ℕ) : ℝ) * (τ.1.autCard : ℝ))) *
            ((n : ℝ) ^ (-(ρ0.1.numComponents : ℝ) / 2) * ρ0.1.evalScalar A)) =
          (fun (n : ℕ) (A : Matrix (Fin n) (Fin n) ℝ) ↦
            (n : ℝ) ^ (-(ρ2.1.numComponents : ℝ) / 2) * ρ2.1.evalScalar A) := by
        funext n A; ring
      rw [hlhs]; rwa [hrhs] at hcomb

/-- **Scalar Hermite classification (`lem:Ztau-hermite`, scalar part)**:
for any unlabeled forest $\rho \in \mathcal{F}_{\mathrm{scalar}}$ consisting of $d_\tau$ copies
of each unlabeled tree $\tau \in \mathcal{T}_{\mathrm{scalar}}$,
$$n^{-c(\rho)/2} Z_\rho \simeq_\infty
  \prod_{\tau \in \rho.\mathrm{components}.\mathrm{toFinset}}
    h_{d_\tau}\!\bigl(n^{-1/2} Z_\tau;\; |\mathrm{Aut}(\tau)|\bigr).$$ -/
theorem unlabeledForest_eqInf_prod_genHermite (ρ : UnlabeledForest) :
    ScalarDiagramEqInf
      (fun n A ↦ (n : ℝ) ^ (-(ρ.1.numComponents : ℝ) / 2) * ρ.1.evalScalar A)
      (fun n A ↦ ∏ τ ∈ ρ.components.toFinset,
        (genHermitePoly (ρ.components.count τ) (τ.1.autCard : ℝ)).eval
          ((n : ℝ) ^ (-(1 : ℝ) / 2) * τ.1.evalScalar A)) := by
  suffices h : ∀ (S : Finset UnlabeledTree) (M : Multiset UnlabeledTree),
      M.toFinset ⊆ S →
      ScalarDiagramEqInf
        (fun n A ↦ ∏ τ ∈ S,
          (genHermitePoly (M.count τ) (τ.1.autCard : ℝ)).eval
            ((n : ℝ) ^ (-(1 : ℝ) / 2) * τ.1.evalScalar A))
        (fun n A ↦
          (n : ℝ) ^ (-((disjointUnionTreeMultiset M).1.numComponents : ℝ) / 2) *
            (disjointUnionTreeMultiset M).1.evalScalar A) by
    have h0 := h ρ.components.toFinset ρ.components Finset.Subset.rfl
    rw [disjointUnionTreeMultiset_components] at h0
    exact ScalarDiagramEqInf.symm h0
  intro S
  induction S using Finset.induction_on with
  | empty =>
    intro M hsub
    have hM0 : M = 0 := by
      rw [Multiset.eq_zero_iff_forall_notMem]
      intro x hx
      exact Finset.notMem_empty x (hsub (Multiset.mem_toFinset.mpr hx))
    subst hM0
    have h1 : (disjointUnionTreeMultiset 0).1 = ScalarFourierDiagram.empty := by
      have h0 : (([] : List UnlabeledTree) : Multiset UnlabeledTree) = 0 := rfl
      rw [← h0, disjointUnionTreeMultiset_coe, disjointUnionTreeFamily_val]
      refine Quotient.sound ⟨{
        toEquiv := Equiv.refl _
        map_edges1 := by simp
        map_edges2 := by simp }⟩
    have hc0 : (disjointUnionTreeMultiset 0).1.numComponents = 0 := by
      rw [disjointUnionTreeMultiset_numComponents]; rfl
    have heq : (fun (n : ℕ) (A : Matrix (Fin n) (Fin n) ℝ) ↦
        (n : ℝ) ^ (-((disjointUnionTreeMultiset 0).1.numComponents : ℝ) / 2) *
          (disjointUnionTreeMultiset 0).1.evalScalar A) = (fun _ _ ↦ (1 : ℝ)) := by
      funext n A
      rw [hc0, h1]
      have hemp : ScalarFourierDiagram.empty.evalScalar A = 1 := ScalarDiagram.evalScalar_empty A
      simp [hemp]
    simp only [Finset.prod_empty, heq]
    exact ScalarDiagramEqInf.refl _
  | @insert τ S hτ_not ih =>
    intro M hsub
    let M' := M.filter (· ≠ τ)
    have hM'_sub : M'.toFinset ⊆ S := by
      intro x hx
      have hmem := Multiset.mem_filter.mp (Multiset.mem_toFinset.mp hx)
      rcases Finset.mem_insert.mp (hsub (Multiset.mem_toFinset.mpr hmem.1)) with rfl | hS
      · exact False.elim (hmem.2 rfl)
      · exact hS
    have hM_split : Multiset.replicate (M.count τ) τ + M' = M := by
      rw [Multiset.ext]; intro x
      rw [Multiset.count_add, Multiset.count_replicate, Multiset.count_filter]
      by_cases hx : x = τ
      · subst hx; simp
      · simp [Ne.symm hx, hx]
    have hM'_cnt_τ : M'.count τ = 0 := by
      rw [Multiset.count_filter]; simp
    have hM'_cnt_S : ∀ x ∈ S, M'.count x = M.count x := fun x hx ↦ by
      have hne : x ≠ τ := fun h ↦ hτ_not (h ▸ hx)
      rw [Multiset.count_filter, ite_eq_left hne]
    have hih := ih M' hM'_sub
    have hord_prod : IsOrderAtMostOneScalarExpr
        (fun n A ↦ ∏ x ∈ S,
          (genHermitePoly (M'.count x) (x.1.autCard : ℝ)).eval
            ((n : ℝ) ^ (-(1 : ℝ) / 2) * x.1.evalScalar A)) := by
      suffices hall : ∀ T : Finset UnlabeledTree, IsOrderAtMostOneScalarExpr
          (fun n A ↦ ∏ x ∈ T,
            (genHermitePoly (M'.count x) (x.1.autCard : ℝ)).eval
              ((n : ℝ) ^ (-(1 : ℝ) / 2) * x.1.evalScalar A)) from
        hall S
      intro T
      induction T using Finset.induction_on with
      | empty => simpa using IsOrderAtMostOneScalarExpr.const 1
      | @insert x U hx ihU =>
        simpa only [Finset.prod_insert hx] using
          (isOrderAtMostOne_genHermite_unlabeledTree x _).mul ihU
    have hmul : ScalarDiagramEqInf
        (fun n A ↦
          (genHermitePoly (M.count τ) (τ.1.autCard : ℝ)).eval
              ((n : ℝ) ^ (-(1 : ℝ) / 2) * τ.1.evalScalar A) *
          ∏ x ∈ S, (genHermitePoly (M'.count x) (x.1.autCard : ℝ)).eval
            ((n : ℝ) ^ (-(1 : ℝ) / 2) * x.1.evalScalar A))
        (fun n A ↦
          (genHermitePoly (M.count τ) (τ.1.autCard : ℝ)).eval
              ((n : ℝ) ^ (-(1 : ℝ) / 2) * τ.1.evalScalar A) *
          ((n : ℝ) ^ (-((disjointUnionTreeMultiset M').1.numComponents : ℝ) / 2) *
            (disjointUnionTreeMultiset M').1.evalScalar A)) :=
      scalarDiagramEqInf_mul (ScalarDiagramEqInf.refl _) hih
        (isOrderAtMostOne_genHermite_unlabeledTree τ _) hord_prod
    have hstep := genHermite_mul_unlabeledForest_eqInf τ (M.count τ)
      (disjointUnionTreeMultiset M') (by rwa [components_disjointUnionTreeMultiset])
    rw [components_disjointUnionTreeMultiset, hM_split] at hstep
    have hprod_eq : (fun (n : ℕ) (A : Matrix (Fin n) (Fin n) ℝ) ↦
        ∏ x ∈ insert τ S,
          (genHermitePoly (M.count x) (x.1.autCard : ℝ)).eval
            ((n : ℝ) ^ (-(1 : ℝ) / 2) * x.1.evalScalar A)) =
        (fun (n : ℕ) (A : Matrix (Fin n) (Fin n) ℝ) ↦
          (genHermitePoly (M.count τ) (τ.1.autCard : ℝ)).eval
              ((n : ℝ) ^ (-(1 : ℝ) / 2) * τ.1.evalScalar A) *
          ∏ x ∈ S, (genHermitePoly (M'.count x) (x.1.autCard : ℝ)).eval
            ((n : ℝ) ^ (-(1 : ℝ) / 2) * x.1.evalScalar A)) := by
      funext n A
      rw [Finset.prod_insert hτ_not]
      congr 1
      exact Finset.prod_congr rfl fun x hx ↦ by rw [hM'_cnt_S x hx]
    rw [hprod_eq]
    exact ScalarDiagramEqInf.trans hmul hstep

end Papers.arxiv_2404_07881
