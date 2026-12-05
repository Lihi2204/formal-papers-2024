module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ted Dobson, Gregory Robson, "On the BCI
   Problem", arXiv:2411.07652, https://arxiv.org/abs/2411.07652. Original paper copyright (c)
   2024 the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.Algebra.Field.ZMod
public import Mathlib.Algebra.Module.ZMod
public import Mathlib.Combinatorics.SimpleGraph.Connectivity.Connected
public import Mathlib.GroupTheory.FiniteAbelian.Basic
public import Mathlib.GroupTheory.SpecificGroups.Cyclic
public import Mathlib.GroupTheory.Sylow
public import Mathlib.LinearAlgebra.Basis.VectorSpace
public import Mathlib.LinearAlgebra.Dimension.Free
public import Mathlib.LinearAlgebra.Projection
public import Papers.arxiv_2411_07652.CombinatorialCI

import Mathlib.Algebra.BigOperators.Finsupp.Basic
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring

/-!
# Sylow Structure, Homogeneity, and Abelian Haar-Graph Isomorphism Properties

This module formalizes the finite abelian group theory and Sylow subgroup structure underlying
Sections 4 and 5 of Dobson and Robson ("On the BCI Problem", arXiv:2411.07652v1) in Lean with
standard axioms:

## Main declarations

1. **Sylow and homogeneity predicates**: `IsElementaryAbelianPGroup`, `IsElementaryAbelianSylow`,
   `IsElementaryAbelianOrCyclicSylow`, `IsHomogeneousGroup`.
2. **Disconnected subgroup Haar graphs and necessary condition for ABCI-groups**:
   `haarGraph_subgroup_iso_of_card_eq`, `exists_haarIsoSet_haarGraph_subgroup_iff`,
   `haarGraph_subgroup_component_iso`, `isABCIGraph_univ`,
   `exists_noniso_subgroups_of_not_isElementaryAbelianOrCyclicSylow`,
   `isElementaryAbelianOrCyclicSylow_of_isABCIGraphGroup`.
3. **Structural properties under `IsElementaryAbelianOrCyclicSylow`**: `pPrimarySubgroup`,
   `IsElementaryAbelianOrCyclicSylow.subgroup`, `IsElementaryAbelianOrCyclicSylow.quotient`,
   `isHomogeneousGroup_of_isElementaryAbelianOrCyclicSylow`, `exists_mulAut_map_eq_of_card_eq`,
   `exists_mulAut_map_eq_of_quotient_card_eq`, `exists_mulAut_lift_quotient`.
4. **Homocyclic `ZMod 9 × ZMod 9` counterexample**: `zmod9SqFirstSubgroup`,
   `isHomogeneousGroup_zmod9_prod_zmod9`, `cor_4_28_homocyclic_counterexample`.

## Source correspondence

- Section 4, Example 4.23 (`\label{disconnected bad}`) and Corollary 4.24:
  `haarGraph_subgroup_iso_of_card_eq`, `exists_haarIsoSet_haarGraph_subgroup_iff`,
  `isElementaryAbelianOrCyclicSylow_of_isABCIGraphGroup`.
- Section 4, Lemma 4.20 (`\label{action unfaithful 3}`), Corollary 4.26
  (`\label{disconnected cyclic and ea}`), Definition 4.27, and Section 5, Corollaries 5.10–5.11:
  `IsHomogeneousGroup`, `IsElementaryAbelianOrCyclicSylow.subgroup`,
  `IsElementaryAbelianOrCyclicSylow.quotient`, `exists_mulAut_map_eq_of_card_eq`,
  `isHomogeneousGroup_of_isElementaryAbelianOrCyclicSylow`, `exists_mulAut_lift_quotient`.
- Section 4, Corollary 4.28 (`\label{disconnected ABCI}`) source erratum:
  `cor_4_28_homocyclic_counterexample` demonstrates on `A = Multiplicative (ZMod 9 × ZMod 9)` that
  disconnected Haar graphs `haarGraph A H₁` of a finite odd-order homocyclic homogeneous abelian
  group with `K_{9, 9}` components (`IsABCIGraph H₁ Set.univ`) need not satisfy `IsABCIGraph A H₁`
  when Sylow subgroups have rank `≥ 2` and exponent `≥ p^2`. Strengthening homocyclicity to
  `IsElementaryAbelianOrCyclicSylow A` restores equal-order subgroup transitivity
  (`exists_mulAut_map_eq_of_card_eq`) and homogeneity
  (`isHomogeneousGroup_of_isElementaryAbelianOrCyclicSylow`).
-/

@[expose] public section

namespace Papers.arxiv_2411_07652

open scoped Pointwise

/-! ### Core Sylow and Homogeneity Predicates -/

section Predicates

/-- A group `P` is an elementary abelian `p`-group if it is commutative, a `p`-group, and every
element satisfies `x ^ p = 1`. -/
def IsElementaryAbelianPGroup (p : ℕ) (P : Type*) [Group P] : Prop :=
  IsMulCommutative P ∧ IsPGroup p P ∧ ∀ x : P, x ^ p = 1

/-- Definitional unfolding of `IsElementaryAbelianPGroup`. -/
lemma isElementaryAbelianPGroup_def (p : ℕ) (P : Type*) [Group P] :
    IsElementaryAbelianPGroup p P = (IsMulCommutative P ∧ IsPGroup p P ∧ ∀ x : P, x ^ p = 1) := rfl

/-- On a commutative group `P`, `IsElementaryAbelianPGroup p P` holds iff `∀ x : P, x ^ p = 1`. -/
@[simp, grind =]
theorem isElementaryAbelianPGroup_comm_iff {p : ℕ} (P : Type*) [CommGroup P] :
    IsElementaryAbelianPGroup p P ↔ ∀ x : P, x ^ p = 1 :=
  ⟨fun h ↦ h.2.2, fun h ↦ ⟨inferInstance, fun x ↦ ⟨1, by simpa using h x⟩, h⟩⟩

/-- Every Sylow subgroup of `G` is elementary abelian. -/
def IsElementaryAbelianSylow (G : Type*) [Group G] : Prop :=
  ∀ (p : ℕ) [Fact p.Prime] (P : Sylow p G), IsElementaryAbelianPGroup p P

/-- Definitional unfolding of `IsElementaryAbelianSylow`. -/
lemma isElementaryAbelianSylow_def (G : Type*) [Group G] :
    IsElementaryAbelianSylow G =
      ∀ (p : ℕ) [Fact p.Prime] (P : Sylow p G), IsElementaryAbelianPGroup p P := rfl

/-- On a commutative group `A`, `IsElementaryAbelianSylow A` holds iff every Sylow `p`-subgroup has
exponent dividing `p`. -/
@[simp, grind =]
theorem isElementaryAbelianSylow_comm_iff (A : Type*) [CommGroup A] :
    IsElementaryAbelianSylow A ↔ ∀ (p : ℕ) [Fact p.Prime] (P : Sylow p A) (x : P), x ^ p = 1 :=
  forall_congr' fun _ ↦ forall_congr' fun _ ↦ forall_congr' fun P ↦
    isElementaryAbelianPGroup_comm_iff P

/-- Every Sylow subgroup of `G` is either cyclic or elementary abelian. -/
def IsElementaryAbelianOrCyclicSylow (G : Type*) [Group G] : Prop :=
  ∀ (p : ℕ) [Fact p.Prime] (P : Sylow p G), IsCyclic P ∨ IsElementaryAbelianPGroup p P

/-- Definitional unfolding of `IsElementaryAbelianOrCyclicSylow`. -/
lemma isElementaryAbelianOrCyclicSylow_def (G : Type*) [Group G] :
    IsElementaryAbelianOrCyclicSylow G =
      ∀ (p : ℕ) [Fact p.Prime] (P : Sylow p G), IsCyclic P ∨ IsElementaryAbelianPGroup p P := rfl

/-- On a commutative group `A`, `IsElementaryAbelianOrCyclicSylow A` holds iff every Sylow
`p`-subgroup is cyclic or satisfies `∀ x, x ^ p = 1`. -/
@[simp, grind =]
theorem isElementaryAbelianOrCyclicSylow_comm_iff (A : Type*) [CommGroup A] :
    IsElementaryAbelianOrCyclicSylow A ↔
      ∀ (p : ℕ) [Fact p.Prime] (P : Sylow p A), IsCyclic P ∨ ∀ x : P, x ^ p = 1 :=
  forall_congr' fun _ ↦ forall_congr' fun _ ↦ forall_congr' fun P ↦
    or_congr_right (isElementaryAbelianPGroup_comm_iff P)

/-- Every group with elementary abelian Sylow subgroups satisfies
`IsElementaryAbelianOrCyclicSylow`. -/
theorem IsElementaryAbelianSylow.to_or_cyclic {G : Type*} [Group G]
    (h : IsElementaryAbelianSylow G) : IsElementaryAbelianOrCyclicSylow G :=
  fun p _ P ↦ Or.inr (h p P)

/-- Every cyclic group satisfies `IsElementaryAbelianOrCyclicSylow`. -/
theorem isElementaryAbelianOrCyclicSylow_of_isCyclic {G : Type*} [Group G] [IsCyclic G] :
    IsElementaryAbelianOrCyclicSylow G :=
  fun _ _ P ↦ Or.inl (Subgroup.isCyclic (P : Subgroup G))

/-- A group `G` is **homogeneous** if every group isomorphism between any two subgroups of `G`
extends to an automorphism of `G`. -/
def IsHomogeneousGroup (G : Type*) [Group G] : Prop :=
  ∀ (H K : Subgroup G) (e : H ≃* K), ∃ α : MulAut G, ∀ x : H, α x.1 = (e x).1

/-- Definitional unfolding of `IsHomogeneousGroup`. -/
lemma isHomogeneousGroup_def (G : Type*) [Group G] :
    IsHomogeneousGroup G =
      ∀ (H K : Subgroup G) (e : H ≃* K), ∃ α : MulAut G, ∀ x : H, α x.1 = (e x).1 := rfl

/-- In a homogeneous group `G`, the extending automorphism `α` of `e : H ≃* K` maps `H` onto `K`. -/
theorem IsHomogeneousGroup.exists_mulAut_map_eq {G : Type*} [Group G]
    (hG : IsHomogeneousGroup G) {H K : Subgroup G} (e : H ≃* K) :
    ∃ α : MulAut G, H.map α.toMonoidHom = K ∧ ∀ x : H, α x.1 = (e x).1 := by
  obtain ⟨α, hα⟩ := hG H K e; refine ⟨α, ?_, hα⟩
  ext y; simp only [Subgroup.mem_map, MulEquiv.coe_toMonoidHom]
  exact ⟨fun ⟨x, hx, hy⟩ ↦ hy ▸ hα ⟨x, hx⟩ ▸ (e ⟨x, hx⟩).2,
    fun hy ↦ ⟨(e.symm ⟨y, hy⟩).1, (e.symm ⟨y, hy⟩).2, by rw [hα, e.apply_symm_apply]⟩⟩

/-- In a homogeneous group `G`, every `β : MulAut H` of `H ≤ G` extends to `α : MulAut G`
stabilizing `H`. -/
theorem IsHomogeneousGroup.exists_mulAut_extend_aut {G : Type*} [Group G]
    (hG : IsHomogeneousGroup G) (H : Subgroup G) (β : MulAut H) :
    ∃ α : MulAut G, H.map α.toMonoidHom = H ∧ ∀ x : H, α x.1 = (β x).1 :=
  hG.exists_mulAut_map_eq β

end Predicates

/-! ### Subgroup Haar Graphs and Necessary Condition for Abelian ABCI-Groups -/

section SubgroupHaarGraphs

private lemma zmod2_eq_zero_or_one (i : ZMod 2) : i = 0 ∨ i = 1 := by
  fin_cases i
  · exact Or.inl rfl
  · exact Or.inr rfl

/-- `haarGraph G` is injective in the connection set `S`. -/
@[simp]
theorem haarGraph_eq_iff {G : Type*} [Group G] {S T : Set G} :
    haarGraph G S = haarGraph G T ↔ S = T := by
  refine ⟨fun h ↦ ?_, fun h ↦ h ▸ rfl⟩
  ext g; simpa [haarGraph_adj_zero_one] using
    congr_fun (congr_fun (SimpleGraph.ext_iff.mp h) (0, 1)) (1, g)

/-- Adjacency in `haarGraph G (H : Set G)` holds iff the vertices lie in opposite bipartition parts
and represent the same left coset in `G ⧸ H`. -/
theorem haarGraph_subgroup_adj_iff {G : Type*} [Group G] (H : Subgroup G) (p q : ZMod 2 × G) :
    (haarGraph G (H : Set G)).Adj p q ↔ p.1 ≠ q.1 ∧ (p.2 : G ⧸ H) = (q.2 : G ⧸ H) := by
  rcases p with ⟨i, x⟩; rcases q with ⟨j, y⟩
  rcases zmod2_eq_zero_or_one i with rfl | rfl <;> rcases zmod2_eq_zero_or_one j with rfl | rfl
  · simp
  · rw [haarGraph_adj_zero_one]; simp [zero_ne_one, QuotientGroup.eq]
  · rw [haarGraph_adj_one_zero]
    simp only [ne_eq, one_ne_zero, not_false_eq_true, true_and, QuotientGroup.eq]
    exact ⟨fun h ↦ by simpa using H.inv_mem h, fun h ↦ by simpa using H.inv_mem h⟩
  · simp

/-- Reachability in `haarGraph G (H : Set G)` holds iff the vertices project to the same left coset
in `G ⧸ H`. -/
theorem haarGraph_subgroup_reachable_iff {G : Type*} [Group G] (H : Subgroup G)
    (p q : ZMod 2 × G) :
    (haarGraph G (H : Set G)).Reachable p q ↔ (p.2 : G ⧸ H) = (q.2 : G ⧸ H) := by
  constructor
  · rintro ⟨w⟩; induction w with
    | nil => rfl
    | cons hadj _ ih => exact ((haarGraph_subgroup_adj_iff H _ _).mp hadj).2.trans ih
  · intro hcoset; by_cases hfst : p.1 = q.1
    · let r : ZMod 2 × G := (p.1 + 1, p.2)
      have hne1 : p.1 ≠ r.1 := by
        rcases zmod2_eq_zero_or_one p.1 with h0 | h1 <;>
          (change p.1 ≠ p.1 + 1; first | rw [h0] | rw [h1]) <;> decide
      exact ((haarGraph_subgroup_adj_iff H p r).mpr ⟨hne1, rfl⟩).reachable.trans
        ((haarGraph_subgroup_adj_iff H r q).mpr ⟨hfst ▸ hne1.symm, hcoset⟩).reachable
    · exact ((haarGraph_subgroup_adj_iff H p q).mpr ⟨hfst, hcoset⟩).reachable

/-- For any proper subgroup `H < ⊤`, `haarGraph G (H : Set G)` is disconnected. -/
theorem haarGraph_subgroup_not_connected_of_lt_top {G : Type*} [Group G]
    {H : Subgroup G} (hH : H < ⊤) : ¬ (haarGraph G (H : Set G)).Connected := by
  intro hconn; obtain ⟨g, _, hg⟩ := IsConcreteLE.exists_of_lt hH
  have hreach : (haarGraph G (H : Set G)).Reachable (0, 1) (0, g) := hconn (0, 1) (0, g)
  rw [haarGraph_subgroup_reachable_iff, QuotientGroup.eq, inv_one, one_mul] at hreach
  exact hg hreach

/-- Every connected component of `haarGraph G (H : Set G)` is isomorphic to `haarGraph H Set.univ`.
-/
theorem haarGraph_subgroup_component_iso {G : Type*} [Group G] (H : Subgroup G)
    (C : (haarGraph G (H : Set G)).ConnectedComponent) :
    Nonempty (C.toSimpleGraph ≃g haarGraph H Set.univ) := by
  refine C.ind fun ⟨i₀, g₀⟩ ↦ ?_
  let C₀ := (haarGraph G (H : Set G)).connectedComponentMk (i₀, g₀)
  have hmem (i : ZMod 2) (x : G) : (i, x) ∈ C₀ ↔ g₀⁻¹ * x ∈ H := by
    change (haarGraph G (H : Set G)).connectedComponentMk (i, x) =
      (haarGraph G (H : Set G)).connectedComponentMk (i₀, g₀) ↔ g₀⁻¹ * x ∈ H
    rw [SimpleGraph.ConnectedComponent.eq, haarGraph_subgroup_reachable_iff, eq_comm,
      QuotientGroup.eq]
  let e : C₀ ≃ ZMod 2 × H :=
    { toFun := fun v ↦ (v.1.1, ⟨g₀⁻¹ * v.1.2, (hmem v.1.1 v.1.2).mp v.2⟩)
      invFun := fun p ↦ ⟨(p.1, g₀ * p.2.1), (hmem p.1 (g₀ * p.2.1)).mpr (by simp)⟩
      left_inv := fun ⟨⟨_, _⟩, _⟩ ↦ by apply Subtype.ext; simp
      right_inv := fun ⟨_, _⟩ ↦ by ext <;> simp }
  refine ⟨⟨e, ?_⟩⟩; rintro ⟨⟨i, x⟩, hx⟩ ⟨⟨j, y⟩, hy⟩
  have hcos_x : (x : G ⧸ H) = (g₀ : G ⧸ H) := (QuotientGroup.eq.mpr ((hmem i x).mp hx)).symm
  have hcos_y : (y : G ⧸ H) = (g₀ : G ⧸ H) := (QuotientGroup.eq.mpr ((hmem j y).mp hy)).symm
  change (haarGraph H Set.univ).Adj (i, ⟨g₀⁻¹ * x, _⟩) (j, ⟨g₀⁻¹ * y, _⟩) ↔
    (haarGraph G (H : Set G)).Adj (i, x) (j, y)
  rw [haarGraph_subgroup_adj_iff]
  rcases zmod2_eq_zero_or_one i with rfl | rfl <;> rcases zmod2_eq_zero_or_one j with rfl | rfl
  · simp
  · simp [hcos_x, hcos_y, zero_ne_one]
  · simp [hcos_x, hcos_y, one_ne_zero]
  · simp

/-- On any finite group `G`, the complete bipartite Haar graph `haarGraph G Set.univ` is an
ABCI-graph of `G`. -/
theorem isABCIGraph_univ (G : Type*) [Group G] [Finite G] : IsABCIGraph G Set.univ := by
  classical
  intro T; refine ⟨?_, fun ⟨ψ, _, h⟩ ↦ h ▸ ⟨isoPermMapGraph ψ (haarGraph G Set.univ)⟩⟩
  rintro ⟨e⟩
  suffices hT : T = Set.univ by exact hT ▸ ⟨1, one_mem_haarIsoSet G, permMapGraph_one _⟩
  let _ : Fintype G := Fintype.ofFinite G
  let U := Finset.univ.filter fun pq : (ZMod 2 × G) × (ZMod 2 × G) ↦ (haarGraph G T).Adj pq.1 pq.2
  let W := Finset.univ.filter fun pq : (ZMod 2 × G) × (ZMod 2 × G) ↦
    (haarGraph G Set.univ).Adj pq.1 pq.2
  have hsub : U ⊆ W := fun pq hpq ↦ Finset.mem_filter.mpr
    ⟨Finset.mem_univ _, haarGraph_mono G (Set.subset_univ T) (Finset.mem_filter.mp hpq).2⟩
  let φ : W ≃ U :=
    { toFun := fun pq ↦ ⟨(e pq.1.1, e pq.1.2), Finset.mem_filter.mpr
        ⟨Finset.mem_univ _, e.map_rel_iff.mpr (Finset.mem_filter.mp pq.2).2⟩⟩
      invFun := fun pq ↦ ⟨(e.symm pq.1.1, e.symm pq.1.2), Finset.mem_filter.mpr
        ⟨Finset.mem_univ _, e.symm.map_rel_iff.mpr (Finset.mem_filter.mp pq.2).2⟩⟩
      left_inv := fun _ ↦ by ext <;> simp
      right_inv := fun _ ↦ by ext <;> simp }
  have heqUW : U = W := Finset.eq_of_subset_of_card_le hsub
    (by simpa [Fintype.card_coe] using (Fintype.card_congr φ).le)
  ext g; simp only [Set.mem_univ, iff_true]
  have hmemW : ((0, 1), (1, g)) ∈ W := Finset.mem_filter.mpr ⟨Finset.mem_univ _, by simp⟩
  simpa [U, Finset.mem_filter] using (heqUW ▸ hmemW : ((0, 1), (1, g)) ∈ U)

private noncomputable def groupCosetProdEquiv {G : Type*} [Group G] (H : Subgroup G) :
    G ≃ (G ⧸ H) × H where
  toFun g := ((g : G ⧸ H), ⟨(Quotient.out (g : G ⧸ H))⁻¹ * g,
    QuotientGroup.eq.mp (Quotient.out_eq (g : G ⧸ H))⟩)
  invFun p := Quotient.out p.1 * p.2.1
  left_inv g := mul_inv_cancel_left _ _
  right_inv := fun ⟨c, h⟩ ↦ by
    have hcos : ((Quotient.out c * h.1 : G) : G ⧸ H) = c :=
      (QuotientGroup.eq.mpr (by simp)).symm.trans (Quotient.out_eq c)
    ext; · exact hcos
    change (Quotient.out ((Quotient.out c * h.1 : G) : G ⧸ H))⁻¹ * (Quotient.out c * h.1) = h.1
    rw [hcos, inv_mul_cancel_left]

/-- For any two subgroups `H₁, H₂ ≤ G` of a finite group `G` with `Nat.card H₁ = Nat.card H₂`,
`haarGraph G (H₁ : Set G)` and `haarGraph G (H₂ : Set G)` are isomorphic as graphs. -/
theorem haarGraph_subgroup_iso_of_card_eq {G : Type*} [Group G] [Finite G]
    {H₁ H₂ : Subgroup G} (hcard : Nat.card H₁ = Nat.card H₂) :
    Nonempty (haarGraph G (H₁ : Set G) ≃g haarGraph G (H₂ : Set G)) := by
  have hquot : Nat.card (G ⧸ H₁) = Nat.card (G ⧸ H₂) := by
    have h1 := Subgroup.card_eq_card_quotient_mul_card_subgroup H₁
    have h2 := Subgroup.card_eq_card_quotient_mul_card_subgroup H₂
    rw [hcard] at h1; exact Nat.mul_right_cancel Nat.card_pos (h1.symm.trans h2)
  let _ := Fintype.ofFinite (G ⧸ H₁); let _ := Fintype.ofFinite (G ⧸ H₂)
  let _ := Fintype.ofFinite H₁; let _ := Fintype.ofFinite H₂
  have eQ : (G ⧸ H₁) ≃ (G ⧸ H₂) :=
    Fintype.equivOfCardEq (by simpa [Nat.card_eq_fintype_card] using hquot)
  have eH : H₁ ≃ H₂ := Fintype.equivOfCardEq (by simpa [Nat.card_eq_fintype_card] using hcard)
  let σ : G ≃ G :=
    ((groupCosetProdEquiv H₁).trans (eQ.prodCongr eH)).trans (groupCosetProdEquiv H₂).symm
  have hσ_cos (x : G) : (σ x : G ⧸ H₂) = eQ (x : G ⧸ H₁) :=
    congrArg Prod.fst ((groupCosetProdEquiv H₂).apply_symm_apply _)
  refine ⟨⟨Equiv.prodCongr (Equiv.refl (ZMod 2)) σ, ?_⟩⟩
  intro p q; rw [haarGraph_subgroup_adj_iff, haarGraph_subgroup_adj_iff]
  simp [hσ_cos, eQ.injective.eq_iff]

/-- An element of `haarIsoSet G` maps `haarGraph G (H₁ : Set G)` to `haarGraph G (H₂ : Set G)` if
and only if some group automorphism `α : MulAut G` maps `H₁` onto `H₂`. -/
theorem exists_haarIsoSet_haarGraph_subgroup_iff {G : Type*} [Group G] (H₁ H₂ : Subgroup G) :
    (∃ ψ ∈ haarIsoSet G,
        permMapGraph ψ (haarGraph G (H₁ : Set G)) = haarGraph G (H₂ : Set G)) ↔
      ∃ α : MulAut G, H₁.map α.toMonoidHom = H₂ := by
  constructor
  · rintro ⟨ψ, ⟨i, α, g, rfl⟩, hmap⟩; refine ⟨α, ?_⟩
    let U : Set G := α '' ((H₁ : Set G) * {g⁻¹})
    have hU_or : U = (H₂ : Set G) ∨ U⁻¹ = (H₂ : Set G) := by
      rcases zmod2_eq_zero_or_one i with rfl | rfl
      · rw [ite_eq_left rfl, one_mul, permMapGraph_mul, permMapGraph_haarRightUpper,
          permMapGraph_haarLiftAut, haarGraph_eq_iff] at hmap
        exact Or.inl hmap
      · rw [ite_eq_right one_ne_zero, permMapGraph_mul, permMapGraph_mul,
          permMapGraph_haarRightUpper, permMapGraph_haarLiftAut, permMapGraph_haarSwap,
          haarGraph_eq_iff] at hmap
        exact Or.inr hmap
    have h1U : (1 : G) ∈ U := by
      rcases hU_or with hU | hUinv
      · exact hU ▸ H₂.one_mem
      · have h1inv : (1 : G) ∈ U⁻¹ := hUinv ▸ H₂.one_mem; simpa using h1inv
    rcases h1U with ⟨_, ⟨h, hh, _, rfl, rfl⟩, hy1⟩
    have hg_mem : g ∈ H₁ :=
      (eq_of_mul_inv_eq_one (α.injective (hy1.trans (map_one α).symm))).symm ▸ hh
    have hmul_eq : (H₁ : Set G) * {g⁻¹} = (H₁ : Set G) := by
      ext z; simp only [Set.mem_mul, Set.mem_singleton_iff, SetLike.mem_coe]
      exact ⟨fun ⟨x, hx, _, hr, hxz⟩ ↦ hxz ▸ hr ▸ H₁.mul_mem hx (H₁.inv_mem hg_mem),
        fun hz ↦ ⟨z * g, H₁.mul_mem hz hg_mem, g⁻¹, rfl, mul_inv_cancel_right z g⟩⟩
    have hU_sub : U = ((H₁.map α.toMonoidHom : Subgroup G) : Set G) := by dsimp [U]; rw [hmul_eq]
    have hUinv_eq : U⁻¹ = U := by
      rw [hU_sub]; ext z; simp only [Set.mem_inv, SetLike.mem_coe, inv_mem_iff]
    exact SetLike.coe_injective
      (hU_sub.symm.trans (hU_or.elim id fun hUinv ↦ hUinv_eq ▸ hUinv))
  · rintro ⟨α, hα⟩; refine ⟨haarLiftAutHom G α, ⟨0, α, 1, by simp⟩, ?_⟩
    rw [permMapGraph_haarLiftAut, haarGraph_eq_iff, ← hα, Subgroup.coe_map]; rfl

/-- If `H₁, H₂ ≤ G` have equal finite cardinality and no automorphism of `G` maps `H₁` onto `H₂`,
then `haarGraph G (H₁ : Set G)` is not an ABCI-graph of `G`. -/
theorem not_isABCIGraph_subgroup_of_not_exists_mulAut {G : Type*} [Group G] [Finite G]
    {H₁ H₂ : Subgroup G} (hcard : Nat.card H₁ = Nat.card H₂)
    (hno : ¬ ∃ α : MulAut G, H₁.map α.toMonoidHom = H₂) : ¬ IsABCIGraph G (H₁ : Set G) :=
  fun hABCI ↦ hno ((exists_haarIsoSet_haarGraph_subgroup_iff H₁ H₂).mp
    ((hABCI (H₂ : Set G)).mp (haarGraph_subgroup_iso_of_card_eq hcard)))

/-- Every finite abelian group `A` failing `IsElementaryAbelianOrCyclicSylow A` contains two proper
subgroups `H₁, H₂ < ⊤` of equal cardinality such that `H₁` is cyclic and `H₂` is not cyclic. -/
theorem exists_noniso_subgroups_of_not_isElementaryAbelianOrCyclicSylow
    {A : Type*} [CommGroup A] [Finite A] (hA : ¬ IsElementaryAbelianOrCyclicSylow A) :
    ∃ H₁ H₂ : Subgroup A,
      H₁ < ⊤ ∧ H₂ < ⊤ ∧ Nat.card H₁ = Nat.card H₂ ∧ IsCyclic H₁ ∧ ¬ IsCyclic H₂ := by
  classical
  rw [isElementaryAbelianOrCyclicSylow_comm_iff] at hA; push Not at hA
  rcases hA with ⟨p, hpFact, P, hnotCycP, x₀, hx₀⟩; have hp : p.Prime := hpFact.out
  obtain ⟨ι, _, n, hn1, ⟨eP⟩⟩ := CommGroup.equiv_prod_multiplicative_zmod_of_finite P
  let Q := (i : ι) → Multiplicative (ZMod (n i))
  have hcardPQ : Nat.card P = Nat.card Q := Nat.card_congr eP.toEquiv
  obtain ⟨mP, hmP⟩ := P.isPGroup.exists_card_eq
  have hz_card (i : ι) : Nat.card (Multiplicative (ZMod (n i))) = n i := by
    rw [Nat.card_congr Multiplicative.toAdd, Nat.card_zmod]
  have hcardQ_eq : ∏ i : ι, n i = p ^ mP := by
    have hprod : Nat.card Q = ∏ i : ι, Nat.card (Multiplicative (ZMod (n i))) := Nat.card_pi
    simp_rw [hz_card] at hprod; exact hprod.symm.trans (hcardPQ.symm.trans hmP)
  have hdvd_ni (i : ι) : p ∣ n i := by
    rcases (Nat.dvd_prime_pow hp).mp
      (hcardQ_eq ▸ Finset.dvd_prod_of_mem n (Finset.mem_univ i)) with ⟨k, _, hk⟩
    have hk_ne : k ≠ 0 := by rintro rfl; rw [pow_zero] at hk; have := hn1 i; omega
    exact hk ▸ dvd_pow_self p hk_ne
  have hnot_sub : ¬ Subsingleton ι := fun hsub ↦ hnotCycP <| by
    rcases isEmpty_or_nonempty ι with hemp | hne_ι
    · have : IsEmpty ι := hemp; have : Subsingleton Q := inferInstance
      exact isCyclic_of_injective eP.toMonoidHom eP.injective
    · rcases hne_ι with ⟨i₀⟩; let _ : Unique ι := ⟨⟨i₀⟩, fun j ↦ Subsingleton.elim j i₀⟩
      have : IsCyclic (Multiplicative (ZMod (n i₀))) :=
        isCyclic_multiplicative_iff.mpr inferInstance
      have : IsCyclic Q := isCyclic_of_injective
        (MulEquiv.piUnique (fun i ↦ Multiplicative (ZMod (n i)))).toMonoidHom
        (MulEquiv.injective _)
      exact isCyclic_of_injective eP.toMonoidHom eP.injective
  obtain ⟨j₀, hj₀_pow⟩ : ∃ j₀ : ι, (eP x₀ j₀) ^ p ≠ 1 := by
    by_contra! hall; exact hx₀ (eP.injective (by rw [map_pow, map_one]; ext j; exact hall j))
  have hp2_dvd : p ^ 2 ∣ n j₀ := by
    rcases (Nat.dvd_prime_pow hp).mp
      (hcardQ_eq ▸ Finset.dvd_prod_of_mem n (Finset.mem_univ j₀)) with ⟨k, _, hk⟩
    have hk2 : 2 ≤ k := by
      by_contra hlt; rcases (by omega : k = 0 ∨ k = 1) with rfl | rfl
      · rw [pow_zero] at hk; have := hn1 j₀; omega
      · rw [pow_one] at hk
        have hexp_eq : Nat.card (Multiplicative (ZMod (n j₀))) = p := (hz_card j₀).trans hk
        have hpow_eq : (eP x₀ j₀) ^ Nat.card (Multiplicative (ZMod (n j₀))) = 1 := pow_card_eq_one'
        rw [hexp_eq] at hpow_eq; exact hj₀_pow hpow_eq
    exact hk ▸ pow_dvd_pow p hk2
  obtain ⟨j₁, hj₁_ne⟩ : ∃ j₁ : ι, j₁ ≠ j₀ := by
    rw [not_subsingleton_iff_nontrivial] at hnot_sub; rcases exists_pair_ne ι with ⟨a, b, hab⟩
    exact if ha : a = j₀ then ⟨b, ha ▸ hab.symm⟩ else ⟨a, ha⟩
  have : Finite (Multiplicative (ZMod (n j₀))) := by
    have : NeZero (n j₀) := ⟨(zero_lt_one.trans (hn1 j₀)).ne'⟩; infer_instance
  have : Finite (Multiplicative (ZMod (n j₁))) := by
    have : NeZero (n j₁) := ⟨(zero_lt_one.trans (hn1 j₁)).ne'⟩; infer_instance
  obtain ⟨C₁, hC₁_card⟩ := Sylow.exists_subgroup_card_pow_prime
    (G := Multiplicative (ZMod (n j₀))) p ((hz_card j₀).symm ▸ hp2_dvd)
  obtain ⟨K₀, hK₀_card⟩ := Sylow.exists_subgroup_card_pow_prime
    (G := Multiplicative (ZMod (n j₀))) p (n := 1) (by rw [pow_one, hz_card j₀]; exact hdvd_ni j₀)
  obtain ⟨K₁, hK₁_card⟩ := Sylow.exists_subgroup_card_pow_prime
    (G := Multiplicative (ZMod (n j₁))) p (n := 1) (by rw [pow_one, hz_card j₁]; exact hdvd_ni j₁)
  let embPA : Q →* A := (P : Subgroup A).subtype.comp eP.symm.toMonoidHom
  have hembPA_inj : Function.Injective embPA :=
    (Subgroup.subtype_injective _).comp eP.symm.injective
  let single₀ : Multiplicative (ZMod (n j₀)) →* Q :=
    { toFun := Pi.mulSingle (M := fun i ↦ Multiplicative (ZMod (n i))) j₀
      map_one' := Pi.mulSingle_one j₀
      map_mul' := fun x y ↦ Pi.mulSingle_mul (f := fun i ↦ Multiplicative (ZMod (n i))) j₀ x y }
  let f₁ : C₁ →* A := embPA.comp (single₀.comp C₁.subtype)
  have hf₁_inj : Function.Injective f₁ :=
    hembPA_inj.comp ((Pi.mulSingle_injective j₀).comp C₁.subtype_injective)
  let f₂_Q : K₀ × K₁ →* Q :=
    { toFun := fun uv ↦ Pi.mulSingle j₀ uv.1.1 * Pi.mulSingle j₁ uv.2.1
      map_one' := by simp
      map_mul' := fun _ _ ↦ by
        simp only [Prod.fst_mul, Subgroup.coe_mul, Pi.mulSingle_mul, Prod.snd_mul]; ac_rfl }
  have hf₂_Q_inj : Function.Injective f₂_Q := by
    rintro ⟨u₁, v₁⟩ ⟨u₂, v₂⟩ heq; have h0 := congr_fun heq j₀; have h1 := congr_fun heq j₁
    dsimp only [f₂_Q, MonoidHom.coe_mk, OneHom.coe_mk] at h0 h1
    rw [Pi.mul_apply, Pi.mul_apply, Pi.mulSingle_eq_same, Pi.mulSingle_eq_of_ne hj₁_ne.symm,
      mul_one, Pi.mulSingle_eq_same, Pi.mulSingle_eq_of_ne hj₁_ne.symm, mul_one] at h0
    rw [Pi.mul_apply, Pi.mul_apply, Pi.mulSingle_eq_of_ne hj₁_ne, Pi.mulSingle_eq_same,
      one_mul, Pi.mulSingle_eq_of_ne hj₁_ne, Pi.mulSingle_eq_same, one_mul] at h1
    exact Prod.ext (Subtype.ext h0) (Subtype.ext h1)
  let H₁ : Subgroup A := f₁.range; let H₂ : Subgroup A := (embPA.comp f₂_Q).range
  let hH₁_equiv : C₁ ≃* H₁ := MonoidHom.ofInjective hf₁_inj
  let hH₂_equiv : (K₀ × K₁) ≃* H₂ := MonoidHom.ofInjective (hembPA_inj.comp hf₂_Q_inj)
  have hH₁_card : Nat.card H₁ = p ^ 2 := (Nat.card_congr hH₁_equiv.symm.toEquiv).trans hC₁_card
  have hH₂_card : Nat.card H₂ = p ^ 2 := by
    rw [Nat.card_congr hH₂_equiv.symm.toEquiv, Nat.card_prod, hK₀_card, hK₁_card, pow_one, sq]
  have hH₁_cyc : IsCyclic H₁ := by
    have : IsCyclic (Multiplicative (ZMod (n j₀))) :=
      isCyclic_multiplicative_iff.mpr inferInstance
    have : IsCyclic C₁ := Subgroup.isCyclic C₁
    exact isCyclic_of_surjective hH₁_equiv.toMonoidHom hH₁_equiv.surjective
  have hH₂_not_cyc : ¬ IsCyclic H₂ := fun hcyc ↦ by
    have hcop := (Group.isCyclic_prod_iff.mp
      (isCyclic_of_injective hH₂_equiv.toMonoidHom hH₂_equiv.injective)).2.2
    rw [hK₀_card, hK₁_card, pow_one, Nat.coprime_self] at hcop; exact hp.ne_one hcop
  have hp3_le : p ^ 3 ≤ Nat.card A := by
    have hpair_dvd : n j₀ * n j₁ ∣ ∏ i : ι, n i := by
      rw [← Finset.prod_pair hj₁_ne.symm]
      exact Finset.prod_dvd_prod_of_subset ({j₀, j₁} : Finset ι) Finset.univ n
        (Finset.subset_univ _)
    have hp3_dvd_Q : p ^ 3 ∣ ∏ i : ι, n i :=
      (by ring : p ^ 3 = p ^ 2 * p) ▸ (mul_dvd_mul hp2_dvd (hdvd_ni j₁)).trans hpair_dvd
    have hp3_P : p ^ 3 ∣ Nat.card P := by rwa [hmP, ← hcardQ_eq]
    exact Nat.le_of_dvd Nat.card_pos (hp3_P.trans (P : Subgroup A).card_subgroup_dvd_card)
  have hp2_lt_p3 : p ^ 2 < p ^ 3 := Nat.pow_lt_pow_right hp.one_lt (by omega)
  have hlt_top (H : Subgroup A) (hH : Nat.card H = p ^ 2) : H < ⊤ := by
    rw [lt_top_iff_ne_top]; intro htop
    have : Nat.card H = Nat.card A := by rw [htop, Subgroup.card_top]
    omega
  exact ⟨H₁, H₂, hlt_top H₁ hH₁_card, hlt_top H₂ hH₂_card,
    hH₁_card.trans hH₂_card.symm, hH₁_cyc, hH₂_not_cyc⟩

/-- Every finite abelian ABCI-graph group has only elementary abelian or cyclic Sylow subgroups. -/
theorem isElementaryAbelianOrCyclicSylow_of_isABCIGraphGroup
    {A : Type*} [CommGroup A] [Finite A] (h : IsABCIGraphGroup A) :
    IsElementaryAbelianOrCyclicSylow A := by
  by_contra hnot
  obtain ⟨H₁, H₂, _, _, hcard, hcyc, hnot_cyc⟩ :=
    exists_noniso_subgroups_of_not_isElementaryAbelianOrCyclicSylow hnot
  have hno_aut : ¬ ∃ α : MulAut A, H₁.map α.toMonoidHom = H₂ := fun ⟨α, hα⟩ ↦
    hnot_cyc (isCyclic_of_surjective ((H₁.equivMapOfInjective α.toMonoidHom α.injective).trans
      (MulEquiv.subgroupCongr hα)).toMonoidHom (MulEquiv.surjective _))
  exact not_isABCIGraph_subgroup_of_not_exists_mulAut hcard hno_aut (h (H₁ : Set A))

end SubgroupHaarGraphs

/-! ### Primary Decomposition and Structural Properties under `IsElementaryAbelianOrCyclicSylow` -/

section PrimaryAndSylowStructure

/-- The `p`-primary torsion subgroup `{a : A | ∃ k : ℕ, a ^ (p ^ k) = 1}` of an abelian group `A`.
-/
def pPrimarySubgroup (A : Type*) [CommGroup A] (p : ℕ) : Subgroup A where
  carrier := {a : A | ∃ k : ℕ, a ^ (p ^ k) = 1}
  one_mem' := ⟨0, by simp⟩
  mul_mem' := fun ⟨k₁, ha⟩ ⟨k₂, hb⟩ ↦ ⟨k₁ + k₂, by
    rw [mul_pow, pow_add, pow_mul, ha, one_pow, one_mul, mul_comm (p ^ k₁), pow_mul, hb, one_pow]⟩
  inv_mem' := fun ⟨k, ha⟩ ↦ ⟨k, by rw [inv_pow, ha, inv_one]⟩

/-- Definitional unfolding of `pPrimarySubgroup`. -/
lemma pPrimarySubgroup_def (A : Type*) [CommGroup A] (p : ℕ) :
    (pPrimarySubgroup A p : Set A) = {a : A | ∃ k : ℕ, a ^ (p ^ k) = 1} := rfl

/-- Membership in `pPrimarySubgroup A p`. -/
@[simp, grind =]
theorem mem_pPrimarySubgroup_iff {A : Type*} [CommGroup A] {p : ℕ} {a : A} :
    a ∈ pPrimarySubgroup A p ↔ ∃ k : ℕ, a ^ (p ^ k) = 1 := Iff.rfl

/-- `pPrimarySubgroup A p` is a `p`-group. -/
theorem isPGroup_pPrimarySubgroup (A : Type*) [CommGroup A] (p : ℕ) :
    IsPGroup p (pPrimarySubgroup A p) := fun ⟨_, k, hk⟩ ↦ ⟨k, Subtype.ext hk⟩

/-- In a commutative group `A`, every Sylow `p`-subgroup equals `pPrimarySubgroup A p`. -/
theorem sylow_eq_pPrimarySubgroup {A : Type*} [CommGroup A] {p : ℕ} (P : Sylow p A) :
    (P : Subgroup A) = pPrimarySubgroup A p := by
  refine le_antisymm (fun a ha ↦ ?_) ((isPGroup_pPrimarySubgroup A p).le_sylow_of_normal P)
  rcases P.isPGroup ⟨a, ha⟩ with ⟨k, hk⟩; exact ⟨k, congrArg Subtype.val hk⟩

/-- `IsElementaryAbelianSylow` passes to every subgroup `H` of a commutative group `A`. -/
theorem IsElementaryAbelianSylow.subgroup {A : Type*} [CommGroup A]
    (hA : IsElementaryAbelianSylow A) (H : Subgroup A) : IsElementaryAbelianSylow H := by
  rw [isElementaryAbelianSylow_comm_iff] at hA ⊢; intro p _ Q x; let P : Sylow p A := default
  have hxP : x.1.1 ∈ (P : Subgroup A) := by
    rw [sylow_eq_pPrimarySubgroup P, mem_pPrimarySubgroup_iff]
    rcases ((sylow_eq_pPrimarySubgroup Q) ▸ x.2 : x.1 ∈ pPrimarySubgroup H p) with ⟨k, hk⟩
    exact ⟨k, congrArg Subtype.val hk⟩
  exact Subtype.ext (Subtype.ext (by simpa using congrArg Subtype.val (hA p P ⟨x.1.1, hxP⟩)))

/-- `IsElementaryAbelianSylow` passes to every quotient `A ⧸ H` of a finite abelian group `A`. -/
theorem IsElementaryAbelianSylow.quotient {A : Type*} [CommGroup A] [Finite A]
    (hA : IsElementaryAbelianSylow A) (H : Subgroup A) : IsElementaryAbelianSylow (A ⧸ H) := by
  rw [isElementaryAbelianSylow_comm_iff] at hA ⊢; intro p _ Q y
  obtain ⟨P, hPQ⟩ := Sylow.mapSurjective_surjective (QuotientGroup.mk'_surjective H) p Q
  have hy_map : y.1 ∈ (P : Subgroup A).map (QuotientGroup.mk' H) := by
    rw [← Sylow.coe_mapSurjective (QuotientGroup.mk'_surjective H) P, hPQ]; exact y.2
  rcases hy_map with ⟨x, hxP, hxy⟩
  have hx_pow : x ^ p = 1 := by simpa using congrArg Subtype.val (hA p P ⟨x, hxP⟩)
  apply Subtype.ext; change y.1 ^ p = 1; rw [← hxy, ← map_pow, hx_pow, map_one]

/-- `IsElementaryAbelianOrCyclicSylow` passes to every subgroup `H` of a commutative group `A`. -/
theorem IsElementaryAbelianOrCyclicSylow.subgroup {A : Type*} [CommGroup A]
    (hA : IsElementaryAbelianOrCyclicSylow A) (H : Subgroup A) :
    IsElementaryAbelianOrCyclicSylow H := by
  rw [isElementaryAbelianOrCyclicSylow_comm_iff] at hA ⊢; intro p _ Q; let P : Sylow p A := default
  have hmem (x : Q) : x.1.1 ∈ (P : Subgroup A) := by
    rw [sylow_eq_pPrimarySubgroup P, mem_pPrimarySubgroup_iff]
    rcases ((sylow_eq_pPrimarySubgroup Q) ▸ x.2 : x.1 ∈ pPrimarySubgroup H p) with ⟨k, hk⟩
    exact ⟨k, congrArg Subtype.val hk⟩
  let ι : Q →* P := { toFun := fun x ↦ ⟨x.1.1, hmem x⟩, map_one' := rfl, map_mul' := fun _ _ ↦ rfl }
  have hι : Function.Injective ι := fun _ _ hxy ↦
    Subtype.ext (Subtype.ext (congrArg (fun z : P ↦ z.1) hxy))
  rcases hA p P with hcyc | hexp
  · exact Or.inl (isCyclic_of_injective ι hι)
  · exact Or.inr fun x ↦ hι (by rw [map_pow, map_one]; exact hexp (ι x))

/-- `IsElementaryAbelianOrCyclicSylow` passes to every quotient `A ⧸ H` of a finite abelian group
`A`. -/
theorem IsElementaryAbelianOrCyclicSylow.quotient {A : Type*} [CommGroup A] [Finite A]
    (hA : IsElementaryAbelianOrCyclicSylow A) (H : Subgroup A) :
    IsElementaryAbelianOrCyclicSylow (A ⧸ H) := by
  rw [isElementaryAbelianOrCyclicSylow_comm_iff] at hA ⊢; intro p _ Q
  obtain ⟨P, hPQ⟩ := Sylow.mapSurjective_surjective (QuotientGroup.mk'_surjective H) p Q
  have hmap_eq : (P : Subgroup A).map (QuotientGroup.mk' H) = (Q : Subgroup (A ⧸ H)) := by
    rw [← Sylow.coe_mapSurjective (QuotientGroup.mk'_surjective H) P, hPQ]
  let π : P →* Q :=
    { toFun := fun x ↦ ⟨QuotientGroup.mk' H x.1, hmap_eq ▸ ⟨x.1, x.2, rfl⟩⟩
      map_one' := Subtype.ext (map_one _), map_mul' := fun x y ↦ Subtype.ext (map_mul _ x.1 y.1) }
  have hπ : Function.Surjective π := fun y ↦ by
    rcases (hmap_eq.symm ▸ y.2 : y.1 ∈ (P : Subgroup A).map (QuotientGroup.mk' H)) with
      ⟨x, hx, hxy⟩
    exact ⟨⟨x, hx⟩, Subtype.ext hxy⟩
  rcases hA p P with hcyc | hexp
  · exact Or.inl (isCyclic_of_surjective π hπ)
  · refine Or.inr fun y ↦ ?_; obtain ⟨x, rfl⟩ := hπ y; rw [← map_pow, hexp x, map_one]

/-! #### Primary Product Decomposition Helpers -/

private noncomputable def primaryExp (A : Type*)
    (p : (Nat.card A).primeFactors) : ℤ :=
  let q : ℕ := p.1 ^ (Nat.card A).factorization p.1; let r : ℕ := Nat.card A / q
  (r : ℤ) * ((q : ℤ).gcdB (r : ℤ))
private lemma primary_ord_coprime (A : Type*) [CommGroup A] [Finite A]
    (p : (Nat.card A).primeFactors) :
    (p.1 ^ (Nat.card A).factorization p.1) *
        (Nat.card A / (p.1 ^ (Nat.card A).factorization p.1)) = Nat.card A ∧
      Nat.Coprime (p.1 ^ (Nat.card A).factorization p.1)
        (Nat.card A / (p.1 ^ (Nat.card A).factorization p.1)) :=
  ⟨Nat.mul_div_cancel' (Nat.ordProj_dvd (Nat.card A) p.1),
    (Nat.coprime_ordCompl (Nat.prime_of_mem_primeFactors p.2) Nat.card_pos.ne').pow_left _⟩
private lemma card_pPrimarySubgroup_eq (A : Type*) [CommGroup A] [Finite A]
    (p : (Nat.card A).primeFactors) :
    Nat.card (pPrimarySubgroup A p.1) = p.1 ^ (Nat.card A).factorization p.1 := by
  have : Fact p.1.Prime := ⟨Nat.prime_of_mem_primeFactors p.2⟩
  let P : Sylow p.1 A := default; rw [← sylow_eq_pPrimarySubgroup P]; exact P.card_eq_multiplicity
private lemma zpow_primaryExp_mem (A : Type*) [CommGroup A] [Finite A]
    (p : (Nat.card A).primeFactors) (a : A) : a ^ primaryExp A p ∈ pPrimarySubgroup A p.1 := by
  obtain ⟨hmul, _⟩ := primary_ord_coprime A p; refine ⟨(Nat.card A).factorization p.1, ?_⟩
  unfold primaryExp; set q : ℕ := p.1 ^ (Nat.card A).factorization p.1; set r : ℕ := Nat.card A / q
  have hqr : (q : ℤ) * (r : ℤ) = (Nat.card A : ℤ) := by exact_mod_cast hmul
  have hexp : ((r : ℤ) * (q : ℤ).gcdB (r : ℤ)) * q = (Nat.card A : ℤ) * (q : ℤ).gcdB (r : ℤ) := by
    linear_combination ((q : ℤ).gcdB (r : ℤ)) * hqr
  rw [← zpow_natCast _ q, ← zpow_mul, hexp, zpow_mul, zpow_natCast, pow_card_eq_one', one_zpow]
private lemma zpow_primaryExp_self {A : Type*} [CommGroup A] [Finite A]
    (p : (Nat.card A).primeFactors) {x : A} (hx : x ∈ pPrimarySubgroup A p.1) :
    x ^ primaryExp A p = x := by
  obtain ⟨_, hcop⟩ := primary_ord_coprime A p; unfold primaryExp
  set q : ℕ := p.1 ^ (Nat.card A).factorization p.1; set r : ℕ := Nat.card A / q
  have hxq : x ^ q = 1 := by
    have hpow : (⟨x, hx⟩ : pPrimarySubgroup A p.1) ^ Nat.card (pPrimarySubgroup A p.1) = 1 :=
      pow_card_eq_one'
    rw [card_pPrimarySubgroup_eq A p] at hpow; exact congrArg Subtype.val hpow
  have hbez := Int.gcd_eq_gcd_ab (q : ℤ) (r : ℤ)
  have hgcd1 : ((q : ℤ).gcd (r : ℤ) : ℤ) = 1 := by exact_mod_cast hcop.gcd_eq_one
  rw [hgcd1] at hbez
  calc x ^ ((r : ℤ) * (q : ℤ).gcdB (r : ℤ))
      = (x ^ (q : ℤ)) ^ ((q : ℤ).gcdA (r : ℤ)) * x ^ ((r : ℤ) * (q : ℤ).gcdB (r : ℤ)) := by
        rw [zpow_natCast, hxq, one_zpow, one_mul]
    _ = x ^ ((q : ℤ) * (q : ℤ).gcdA (r : ℤ) + (r : ℤ) * (q : ℤ).gcdB (r : ℤ)) := by
        rw [← zpow_mul, ← zpow_add]
    _ = x ^ (1 : ℤ) := by rw [← hbez]
    _ = x := zpow_one x
private lemma zpow_primaryExp_of_ne {A : Type*} [CommGroup A] [Finite A]
    {p p' : (Nat.card A).primeFactors} (hne : p' ≠ p)
    {y : A} (hy : y ∈ pPrimarySubgroup A p'.1) : y ^ primaryExp A p = 1 := by
  obtain ⟨hmul, _⟩ := primary_ord_coprime A p; unfold primaryExp
  set q : ℕ := p.1 ^ (Nat.card A).factorization p.1; set r : ℕ := Nat.card A / q
  set q' : ℕ := p'.1 ^ (Nat.card A).factorization p'.1
  have hcop_qq' : Nat.Coprime q' q := Nat.coprime_pow_primes _ _
    (Nat.prime_of_mem_primeFactors p'.2) (Nat.prime_of_mem_primeFactors p.2)
    (fun hv ↦ hne (Subtype.ext hv))
  have hdvdN : q' ∣ q * r := by rw [hmul]; exact Nat.ordProj_dvd (Nat.card A) p'.1
  rcases hcop_qq'.dvd_of_dvd_mul_left hdvdN with ⟨t, hr_eq⟩
  have hyq' : y ^ q' = 1 := by
    have hpow : (⟨y, hy⟩ : pPrimarySubgroup A p'.1) ^ Nat.card (pPrimarySubgroup A p'.1) = 1 :=
      pow_card_eq_one'
    rw [card_pPrimarySubgroup_eq A p'] at hpow; exact congrArg Subtype.val hpow
  have hyr : y ^ r = 1 := by rw [hr_eq, pow_mul, hyq', one_pow]
  rw [zpow_mul, zpow_natCast, hyr, one_zpow]
private noncomputable def primaryProdHom (A : Type*) [CommGroup A] :
    (∀ p : (Nat.card A).primeFactors, pPrimarySubgroup A p.1) →* A where
  toFun f := ∏ p : (Nat.card A).primeFactors, (f p).1
  map_one' := Finset.prod_const_one; map_mul' _ _ := Finset.prod_mul_distrib
private noncomputable def primaryProjHom (A : Type*) [CommGroup A] [Finite A] :
    A →* ∀ p : (Nat.card A).primeFactors, pPrimarySubgroup A p.1 where
  toFun a p := ⟨a ^ primaryExp A p, zpow_primaryExp_mem A p a⟩
  map_one' := by ext p; simp
  map_mul' a b := by ext p; exact mul_zpow a b (primaryExp A p)
private lemma primaryProj_comp_prod (A : Type*) [CommGroup A] [Finite A]
    (f : ∀ p : (Nat.card A).primeFactors, pPrimarySubgroup A p.1) :
    primaryProjHom A (primaryProdHom A f) = f := by
  ext p
  change (zpowGroupHom (primaryExp A p)) (∏ p' : (Nat.card A).primeFactors, (f p').1) = (f p).1
  rw [map_prod, Finset.prod_eq_single p
    (fun p' _ hne ↦ by exact zpow_primaryExp_of_ne hne (f p').2)
    (fun hp_abs ↦ False.elim (hp_abs (Finset.mem_univ p)))]
  exact zpow_primaryExp_self p (f p).2
private noncomputable def primaryProdEquiv (A : Type*) [CommGroup A] [Finite A] :
    (∀ p : (Nat.card A).primeFactors, pPrimarySubgroup A p.1) ≃* A := by
  have hinj := Function.LeftInverse.injective (primaryProj_comp_prod A)
  have hcard : Nat.card (∀ p : (Nat.card A).primeFactors, pPrimarySubgroup A p.1) = Nat.card A := by
    rw [Nat.card_pi]
    have h1 : (∏ p : (Nat.card A).primeFactors, Nat.card (pPrimarySubgroup A p.1)) =
        ∏ p : (Nat.card A).primeFactors, p.1 ^ (Nat.card A).factorization p.1 :=
      Finset.prod_congr rfl fun p _ ↦ card_pPrimarySubgroup_eq A p
    rw [h1, Finset.univ_eq_attach, Finsupp.prod_attach_index]
    exact (Nat.prod_primeFactors_pow_factorization (Nat.card_pos (α := A)).ne').symm
  exact MulEquiv.ofBijective (primaryProdHom A)
    ((Nat.bijective_iff_injective_and_card (primaryProdHom A)).mpr ⟨hinj, hcard⟩)
private lemma primaryProdEquiv_symm_eq (A : Type*) [CommGroup A] [Finite A] (a : A) :
    (primaryProdEquiv A).symm a = primaryProjHom A a := by
  obtain ⟨f, rfl⟩ := (primaryProdEquiv A).surjective a
  exact ((primaryProdEquiv A).symm_apply_apply f).trans (primaryProj_comp_prod A f).symm
private lemma prod_zpow_primaryExp_eq {A : Type*} [CommGroup A] [Finite A] (a : A) :
    ∏ p : (Nat.card A).primeFactors, a ^ primaryExp A p = a := by
  have h := (primaryProdEquiv A).apply_symm_apply a; rwa [primaryProdEquiv_symm_eq] at h
private lemma primaryProdEquiv_mem_subgroup_iff {A : Type*} [CommGroup A] [Finite A]
    (H : Subgroup A) (f : ∀ p : (Nat.card A).primeFactors, pPrimarySubgroup A p.1) :
    primaryProdEquiv A f ∈ H ↔ ∀ p, (f p).1 ∈ H := by
  refine ⟨fun hmem p ↦ ?_, fun hall ↦ ?_⟩
  · exact (congrArg Subtype.val (congr_fun (primaryProj_comp_prod A f) p)) ▸
      H.zpow_mem hmem (primaryExp A p)
  · change ∏ p : (Nat.card A).primeFactors, (f p).1 ∈ H; exact prod_mem fun p _ ↦ hall p
private noncomputable def subgroupPrimaryProdEquiv {A : Type*} [CommGroup A] [Finite A]
    (L : Subgroup A) :
    (∀ q : (Nat.card A).primeFactors, L.subgroupOf (pPrimarySubgroup A q.1)) ≃* L where
  toFun g := ⟨primaryProdEquiv A (fun q ↦ (g q).1),
    (primaryProdEquiv_mem_subgroup_iff L _).mpr fun q ↦ (g q).2⟩
  invFun x q := ⟨(primaryProdEquiv A).symm x.1 q, by
    rw [primaryProdEquiv_symm_eq]; exact L.zpow_mem x.2 (primaryExp A q)⟩
  left_inv g := by
    ext q; exact congrArg Subtype.val (congr_fun ((primaryProdEquiv A).symm_apply_apply _) q)
  right_inv x := Subtype.ext ((primaryProdEquiv A).apply_symm_apply x.1)
  map_mul' _ _ := Subtype.ext (map_mul (primaryProdEquiv A) _ _)

/-! #### Local `p`-Group Automorphism Extension and Quotient Lifting -/

private noncomputable def mulAutPowOfCoprime {P : Type*} [CommGroup P] [Finite P]
    {r : ℕ} (hcop : Nat.Coprime r (Nat.card P)) : MulAut P :=
  MulEquiv.ofBijective (powMonoidHom r) <| Finite.injective_iff_bijective.mp <| by
    have hbez := Int.gcd_eq_gcd_ab (r : ℤ) (Nat.card P : ℤ)
    have hgcd1 : ((r : ℤ).gcd (Nat.card P : ℤ) : ℤ) = 1 := by exact_mod_cast hcop.gcd_eq_one
    rw [hgcd1] at hbez
    refine Function.LeftInverse.injective (g := fun y ↦ y ^ ((r : ℤ).gcdA (Nat.card P : ℤ)))
      fun x ↦ ?_
    calc (x ^ r) ^ ((r : ℤ).gcdA (Nat.card P : ℤ))
        = (x ^ r) ^ ((r : ℤ).gcdA (Nat.card P : ℤ)) *
            (x ^ Nat.card P) ^ ((r : ℤ).gcdB (Nat.card P : ℤ)) := by
          rw [pow_card_eq_one', one_zpow, mul_one]
      _ = x ^ ((r : ℤ) * (r : ℤ).gcdA (Nat.card P : ℤ) +
            (Nat.card P : ℤ) * (r : ℤ).gcdB (Nat.card P : ℤ)) := by
          rw [← zpow_natCast x r, ← zpow_natCast x (Nat.card P), ← zpow_mul, ← zpow_mul, ← zpow_add]
      _ = x ^ (1 : ℤ) := by rw [← hbez]
      _ = x := zpow_one x
@[simp] private lemma mulAutPowOfCoprime_apply {P : Type*} [CommGroup P] [Finite P]
    {r : ℕ} (hcop : Nat.Coprime r (Nat.card P)) (x : P) : mulAutPowOfCoprime hcop x = x ^ r := rfl

private lemma exists_pow_coprime_of_cyclic_pGroup {G : Type*} [CommGroup G] [Finite G]
    [IsCyclic G] {p : ℕ} (hp : p.Prime) (hG : IsPGroup p G) (β : MulAut G) :
    ∃ r : ℕ, Nat.Coprime r p ∧ ∀ x : G, β x = x ^ r := by
  have : Fact p.Prime := ⟨hp⟩; rcases subsingleton_or_nontrivial G with hsub | hnontriv
  · exact ⟨1, Nat.coprime_one_left p, fun _ ↦ Subsingleton.elim _ _⟩
  · obtain ⟨g, hg⟩ := IsCyclic.exists_generator (α := G)
    have hord_eq : orderOf g = Nat.card G := orderOf_eq_card_of_forall_mem_zpowers hg
    obtain ⟨k, hk_card⟩ := hG.exists_card_eq
    have hk_pos : 1 ≤ k := by
      by_contra hk0; rw [(by omega : k = 0), pow_zero] at hk_card
      exact (Finite.one_lt_card (α := G)).ne' hk_card
    rcases mem_powers_iff_mem_zpowers.mpr (hg (β g)) with ⟨r, hr⟩; dsimp only at hr
    have hord_βg : orderOf (β g) = p ^ k := by rw [MulEquiv.orderOf_eq β g, hord_eq, hk_card]
    rw [← hr, orderOf_pow, hord_eq, hk_card] at hord_βg
    have hpos_pk : 0 < p ^ k := pow_pos hp.pos k
    have hgcd_eq_one : (p ^ k).gcd r = 1 := by
      have hmul := Nat.div_mul_cancel (Nat.gcd_dvd_left (p ^ k) r); rw [hord_βg] at hmul; nlinarith
    have hcop_p : Nat.Coprime r p :=
      (Nat.coprime_comm.mp hgcd_eq_one).coprime_dvd_right (dvd_pow_self p (by omega))
    refine ⟨r, hcop_p, fun x ↦ ?_⟩; rcases hg x with ⟨m, rfl⟩; change β (g ^ m) = (g ^ m) ^ r
    rw [map_zpow, ← hr, ← zpow_natCast (g ^ m) r, ← zpow_natCast g r, ← zpow_mul, ← zpow_mul,
      mul_comm]

private lemma cyclic_pGroup_extend_iso {P : Type*} [CommGroup P] [Finite P] [IsCyclic P]
    {p : ℕ} (hp : p.Prime) (hP : IsPGroup p P) {H K : Subgroup P} (e : H ≃* K) :
    ∃ α : MulAut P, ∀ x : H, α x.1 = (e x).1 := by
  have : Fact p.Prime := ⟨hp⟩
  have hHK : H = K := IsCyclic.subgroup_eq_iff_card_eq.mpr (Nat.card_congr e.toEquiv)
  subst hHK; have : IsCyclic H := Subgroup.isCyclic H
  obtain ⟨r, hcop_p, hr⟩ := exists_pow_coprime_of_cyclic_pGroup hp (hP.to_subgroup H) e
  obtain ⟨n, hn⟩ := hP.exists_card_eq
  refine ⟨mulAutPowOfCoprime (hn ▸ hcop_p.pow_right n), fun x ↦ ?_⟩
  rw [mulAutPowOfCoprime_apply, hr x, Subgroup.coe_pow]

private lemma cyclic_pGroup_lift_quotient {P : Type*} [CommGroup P] [Finite P] [IsCyclic P]
    {p : ℕ} (hp : p.Prime) (hP : IsPGroup p P) (H : Subgroup P) (β : MulAut (P ⧸ H)) :
    ∃ (α : MulAut P) (hH : H.map (α : P →* P) = H), QuotientGroup.congr H H α hH = β := by
  have : Fact p.Prime := ⟨hp⟩
  have : IsCyclic (P ⧸ H) :=
    isCyclic_of_surjective (QuotientGroup.mk' H) (QuotientGroup.mk'_surjective H)
  obtain ⟨r, hcop_p, hr⟩ := exists_pow_coprime_of_cyclic_pGroup hp (hP.to_quotient H) β
  obtain ⟨n, hn⟩ := hP.exists_card_eq
  let α : MulAut P := mulAutPowOfCoprime (hn ▸ hcop_p.pow_right n)
  have hH : H.map (α : P →* P) = H :=
    Subgroup.eq_of_le_of_card_ge (by rintro _ ⟨x, hx, rfl⟩; exact H.pow_mem hx r)
      (Subgroup.card_map_of_injective α.injective).ge
  refine ⟨α, hH, ?_⟩; ext q; obtain ⟨x, rfl⟩ := QuotientGroup.mk_surjective q
  rw [QuotientGroup.congr_mk, hr]; rfl

private lemma finrank_eq_of_card_eq_zmod {p : ℕ} [hp : Fact p.Prime]
    {U V : Type*} [AddCommGroup U] [Module (ZMod p) U] [Finite U]
    [AddCommGroup V] [Module (ZMod p) V] [Finite V] (hcard : Nat.card U = Nat.card V) :
    Module.finrank (ZMod p) U = Module.finrank (ZMod p) V := by
  have : Module.Finite (ZMod p) U := Module.Finite.of_finite
  have : Module.Finite (ZMod p) V := Module.Finite.of_finite
  have hcU : Nat.card U = p ^ Module.finrank (ZMod p) U := by
    rw [Nat.card_congr (Module.finBasis (ZMod p) U).equivFun.toEquiv, Nat.card_pi]; simp
  have hcV : Nat.card V = p ^ Module.finrank (ZMod p) V := by
    rw [Nat.card_congr (Module.finBasis (ZMod p) V).equivFun.toEquiv, Nat.card_pi]; simp
  rw [hcU, hcV] at hcard; exact (Nat.pow_right_inj hp.out.one_lt).mp hcard

private lemma elemAb_add_extend_iso {M : Type*} [AddCommGroup M] [Finite M]
    {p : ℕ} [Fact p.Prime] [instMod : Module (ZMod p) M]
    {H K : AddSubgroup M} (e : H ≃+ K) : ∃ L : AddAut M, ∀ x : H, L x.1 = (e x).1 := by
  have : Module.Finite (ZMod p) M := Module.Finite.of_finite
  let U := AddSubgroup.toZModSubmodule p H; let V := AddSubgroup.toZModSubmodule p K
  let eAdd : U ≃+ V := e
  let eLin : U ≃ₗ[ZMod p] V :=
    { eAdd with map_smul' := fun c u ↦ ZMod.map_smul eAdd.toAddMonoidHom c u }
  obtain ⟨U', hU'⟩ := Submodule.exists_isCompl U; obtain ⟨V', hV'⟩ := Submodule.exists_isCompl V
  let pU := Submodule.prodEquivOfIsCompl U U' hU'; let pV := Submodule.prodEquivOfIsCompl V V' hV'
  have hcard_compl : Nat.card U' = Nat.card V' := by
    have h1 : Nat.card U * Nat.card U' = Nat.card M := by
      rw [← Nat.card_prod, Nat.card_congr pU.toEquiv]
    have h2 : Nat.card V * Nat.card V' = Nat.card M := by
      rw [← Nat.card_prod, Nat.card_congr pV.toEquiv]
    rw [Nat.card_congr eLin.toEquiv] at h1
    exact Nat.mul_left_cancel Nat.card_pos (h1.trans h2.symm)
  let eCompl : U' ≃ₗ[ZMod p] V' :=
    LinearEquiv.ofFinrankEq U' V' (finrank_eq_of_card_eq_zmod hcard_compl)
  let L : M ≃ₗ[ZMod p] M := (pU.symm.trans (eLin.prodCongr eCompl)).trans pV
  refine ⟨L.toAddEquiv, fun x ↦ ?_⟩
  have hsymm := Submodule.prodEquivOfIsCompl_symm_apply_left U U' hU' ⟨x.1, x.2⟩
  change L x.1 = (e x).1; dsimp [L, pV]; rw [hsymm]
  simp only [map_zero, ZeroMemClass.coe_zero, add_zero]; rfl

private lemma elemAb_extend_iso {P : Type*} [CommGroup P] [Finite P]
    {p : ℕ} [Fact p.Prime] (hexp : ∀ x : P, x ^ p = 1)
    {H K : Subgroup P} (e : H ≃* K) : ∃ α : MulAut P, ∀ x : H, α x.1 = (e x).1 := by
  have hnsmul : ∀ m : Additive P, p • m = 0 := fun m ↦ by
    change Multiplicative.ofAdd (p • m) = Multiplicative.ofAdd 0
    rw [ofAdd_nsmul]; exact hexp (Multiplicative.ofAdd m)
  obtain ⟨L, hL⟩ := @elemAb_add_extend_iso (Additive P) _ _ p _
    (AddCommGroup.zmodModule hnsmul) H.toAddSubgroup K.toAddSubgroup e.toAdditive
  exact ⟨L.toMultiplicative, fun x ↦ hL x⟩

private lemma elemAb_nonempty_iso_of_card_eq {P : Type*} [CommGroup P] [Finite P]
    {p : ℕ} [Fact p.Prime] (hexp : ∀ x : P, x ^ p = 1)
    {H K : Subgroup P} (hcard : Nat.card H = Nat.card K) : Nonempty (H ≃* K) := by
  have hnsmul : ∀ m : Additive P, p • m = 0 := fun m ↦ by
    change Multiplicative.ofAdd (p • m) = Multiplicative.ofAdd 0
    rw [ofAdd_nsmul]; exact hexp (Multiplicative.ofAdd m)
  have aux : ∀ [Module (ZMod p) (Additive P)], Nonempty (H ≃* K) :=
    fun [Module (ZMod p) (Additive P)] ↦ by
      have : Module.Finite (ZMod p) (Additive P) := Module.Finite.of_finite
      let U := AddSubgroup.toZModSubmodule p H.toAddSubgroup
      let V := AddSubgroup.toZModSubmodule p K.toAddSubgroup
      have hcU : Nat.card U = Nat.card H := Nat.card_congr
        { toFun := fun u : U ↦ (⟨Multiplicative.ofAdd u.1, u.2⟩ : H)
          invFun := fun x : H ↦ (⟨Additive.ofMul x.1, x.2⟩ : U)
          left_inv := fun _ ↦ rfl, right_inv := fun _ ↦ rfl }
      have hcV : Nat.card V = Nat.card K := Nat.card_congr
        { toFun := fun v : V ↦ (⟨Multiplicative.ofAdd v.1, v.2⟩ : K)
          invFun := fun y : K ↦ (⟨Additive.ofMul y.1, y.2⟩ : V)
          left_inv := fun _ ↦ rfl, right_inv := fun _ ↦ rfl }
      exact ⟨(LinearEquiv.ofFinrankEq U V (finrank_eq_of_card_eq_zmod (p := p)
        (hcU.trans (hcard.trans hcV.symm)))).toAddEquiv.toMultiplicative⟩
  exact @aux (AddCommGroup.zmodModule hnsmul)

private lemma elemAb_lift_quotient {P : Type*} [CommGroup P] [Finite P]
    {p : ℕ} [Fact p.Prime] (hexp : ∀ x : P, x ^ p = 1) (H : Subgroup P) (β : MulAut (P ⧸ H)) :
    ∃ (α : MulAut P) (hH : H.map (α : P →* P) = H), QuotientGroup.congr H H α hH = β := by
  have hnsmul : ∀ m : Additive P, p • m = 0 := fun m ↦ by
    change Multiplicative.ofAdd (p • m) = Multiplicative.ofAdd 0
    rw [ofAdd_nsmul]; exact hexp (Multiplicative.ofAdd m)
  have aux : ∀ [Module (ZMod p) (Additive P)],
      ∃ (α : MulAut P) (hH : H.map (α : P →* P) = H), QuotientGroup.congr H H α hH = β :=
    fun [Module (ZMod p) (Additive P)] ↦ by
      let U : Submodule (ZMod p) (Additive P) := AddSubgroup.toZModSubmodule p H.toAddSubgroup
      obtain ⟨W, hUW⟩ := Submodule.exists_isCompl U
      let pUW := Submodule.prodEquivOfIsCompl U W hUW
      let toQ : P →* Multiplicative (Additive P ⧸ U) :=
        { toFun := fun x ↦ Multiplicative.ofAdd (U.mkQ (Additive.ofMul x))
          map_one' := by simp
          map_mul' := fun x y ↦ by
            change Multiplicative.ofAdd (U.mkQ (Additive.ofMul x + Additive.ofMul y)) = _
            rw [map_add, ofAdd_add] }
      have hker : H.map (MulEquiv.refl P : P →* P) = toQ.ker := by
        rw [MulEquiv.toMonoidHom_refl, Subgroup.map_id]
        ext x; simp only [MonoidHom.mem_ker, toQ, MonoidHom.coe_mk, OneHom.coe_mk, ofAdd_eq_one,
          Submodule.mkQ_apply, Submodule.Quotient.mk_eq_zero]; rfl
      have hsurj : Function.Surjective toQ := fun q ↦ by
        obtain ⟨m, hm⟩ := Submodule.Quotient.mk_surjective U (Multiplicative.toAdd q)
        exact ⟨Multiplicative.ofAdd m, congrArg Multiplicative.ofAdd hm⟩
      let qEquiv : (P ⧸ H) ≃* Multiplicative (Additive P ⧸ U) :=
        (QuotientGroup.congr H toQ.ker (MulEquiv.refl P) hker).trans
          (QuotientGroup.quotientKerEquivOfSurjective toQ hsurj)
      have hmk_eq (y : P) :
          qEquiv (QuotientGroup.mk y) = Multiplicative.ofAdd (U.mkQ (Additive.ofMul y)) := rfl
      let βAdd : AddAut (Additive P ⧸ U) := (qEquiv.symm.trans (β.trans qEquiv)).toAdditiveRight
      let βLin : (Additive P ⧸ U) ≃ₗ[ZMod p] (Additive P ⧸ U) :=
        { βAdd with map_smul' := fun c q ↦ ZMod.map_smul βAdd.toAddMonoidHom c q }
      let φ : W ≃ₗ[ZMod p] (Additive P ⧸ U) := (Submodule.quotientEquivOfIsCompl U W hUW).symm
      have hφ_apply (w : W) : φ w = U.mkQ w.1 :=
        LinearMap.congr_fun (Submodule.toLinearMap_symm_quotientEquivOfIsCompl hUW) w
      let WAut : W ≃ₗ[ZMod p] W := (φ.trans βLin).trans φ.symm
      let L : Additive P ≃ₗ[ZMod p] Additive P :=
        (pUW.symm.trans ((LinearEquiv.refl (ZMod p) U).prodCongr WAut)).trans pUW
      let α : MulAut P := L.toAddEquiv.toMultiplicative
      have hα_on_H (x : H) : α x.1 = x.1 := by
        have hsymm := Submodule.prodEquivOfIsCompl_symm_apply_left U W hUW ⟨Additive.ofMul x.1, x.2⟩
        change Multiplicative.ofAdd (L (Additive.ofMul x.1)) = x.1; dsimp [L, pUW]; rw [hsymm]
        simp only [map_zero, ZeroMemClass.coe_zero, ofAdd_zero, mul_one]; rfl
      have hH : H.map (α : P →* P) = H :=
        Subgroup.eq_of_le_of_card_ge (by rintro _ ⟨x, hx, rfl⟩; exact hα_on_H ⟨x, hx⟩ ▸ hx)
          (Subgroup.card_map_of_injective α.injective).ge
      refine ⟨α, hH, ?_⟩; ext q; obtain ⟨x, rfl⟩ := QuotientGroup.mk_surjective q
      apply qEquiv.injective; rw [QuotientGroup.congr_mk, hmk_eq (α x)]
      have hβ_rhs : qEquiv (β (QuotientGroup.mk x)) =
          Multiplicative.ofAdd (βLin (U.mkQ (Additive.ofMul x))) := by
        change qEquiv (β (QuotientGroup.mk x)) =
          qEquiv (β (qEquiv.symm (Multiplicative.ofAdd (U.mkQ (Additive.ofMul x)))))
        rw [← hmk_eq x, qEquiv.symm_apply_apply]
      rw [hβ_rhs]; congr 1; set pair := pUW.symm (Additive.ofMul x)
      have hx_decomp : Additive.ofMul x = (pair.1 : Additive P) + (pair.2 : Additive P) :=
        (pUW.apply_symm_apply (Additive.ofMul x)).symm
      have hLx : L (Additive.ofMul x) = (pair.1 : Additive P) + (WAut pair.2 : Additive P) := rfl
      have hmkQ_u : U.mkQ (pair.1 : Additive P) = 0 :=
        (Submodule.Quotient.mk_eq_zero U).mpr pair.1.2
      have hmkQ_w : U.mkQ (WAut pair.2 : Additive P) = βLin (U.mkQ (pair.2 : Additive P)) := by
        rw [← hφ_apply (WAut pair.2)]; dsimp [WAut]; rw [φ.apply_symm_apply]
        exact congrArg βLin (hφ_apply pair.2)
      have hrhs_mkQ : U.mkQ (Additive.ofMul x) = U.mkQ (pair.2 : Additive P) := by
        rw [hx_decomp, map_add, hmkQ_u, zero_add]
      change U.mkQ (L (Additive.ofMul x)) = βLin (U.mkQ (Additive.ofMul x))
      rw [hLx, map_add, hmkQ_u, zero_add, hmkQ_w, hrhs_mkQ]
  exact @aux (AddCommGroup.zmodModule hnsmul)

/-! #### Global Theorems on Finite Abelian Groups under `IsElementaryAbelianOrCyclicSylow` -/

private lemma pPrimary_cyclic_or_exp {A : Type*} [CommGroup A]
    (hA : IsElementaryAbelianOrCyclicSylow A) (p : (Nat.card A).primeFactors) :
    IsCyclic (pPrimarySubgroup A p.1) ∨ ∀ z : pPrimarySubgroup A p.1, z ^ p.1 = 1 := by
  have : Fact p.1.Prime := ⟨Nat.prime_of_mem_primeFactors p.2⟩
  let P : Sylow p.1 A := default
  let eqv : P ≃* pPrimarySubgroup A p.1 := MulEquiv.subgroupCongr (sylow_eq_pPrimarySubgroup P)
  rcases (isElementaryAbelianOrCyclicSylow_comm_iff A).mp hA p.1 P with hcyc | hexp
  · exact Or.inl (isCyclic_of_surjective eqv.toMonoidHom eqv.surjective)
  · refine Or.inr fun z ↦ ?_
    have hz := congrArg eqv (hexp (eqv.symm z))
    rwa [map_pow, eqv.apply_symm_apply, map_one] at hz

/-- Every finite abelian group whose Sylow subgroups are elementary abelian or cyclic is a
homogeneous group: every isomorphism between subgroups extends to an automorphism of `A`. -/
theorem isHomogeneousGroup_of_isElementaryAbelianOrCyclicSylow
    {A : Type*} [CommGroup A] [Finite A] (hA : IsElementaryAbelianOrCyclicSylow A) :
    IsHomogeneousGroup A := by
  intro H K e; let ps := (Nat.card A).primeFactors
  let HP (p : ps) := H.subgroupOf (pPrimarySubgroup A p.1)
  let KP (p : ps) := K.subgroupOf (pPrimarySubgroup A p.1)
  have hmem_map {L₁ L₂ : Subgroup A} (f : L₁ ≃* L₂) (p : ps)
      (x : L₁.subgroupOf (pPrimarySubgroup A p.1)) :
      (f ⟨x.1.1, x.2⟩).1 ∈ pPrimarySubgroup A p.1 := by
    rcases x.1.2 with ⟨k, hk⟩; have hx_pow : (⟨x.1.1, x.2⟩ : L₁) ^ (p.1 ^ k) = 1 := Subtype.ext hk
    exact ⟨k, congrArg Subtype.val ((map_pow f _ _).symm.trans (hx_pow ▸ map_one f))⟩
  let ep (p : ps) : HP p ≃* KP p :=
    { toFun := fun x ↦ ⟨⟨(e ⟨x.1.1, x.2⟩).1, hmem_map e p x⟩, (e ⟨x.1.1, x.2⟩).2⟩
      invFun := fun y ↦ ⟨⟨(e.symm ⟨y.1.1, y.2⟩).1, hmem_map e.symm p y⟩, (e.symm ⟨y.1.1, y.2⟩).2⟩
      left_inv := fun x ↦ Subtype.ext (Subtype.ext
        (congrArg (fun z : H ↦ z.1) (e.symm_apply_apply ⟨x.1.1, x.2⟩)))
      right_inv := fun y ↦ Subtype.ext (Subtype.ext
        (congrArg (fun z : K ↦ z.1) (e.apply_symm_apply ⟨y.1.1, y.2⟩)))
      map_mul' := fun x₁ x₂ ↦ Subtype.ext (Subtype.ext
        (congrArg (fun z : K ↦ z.1) (map_mul e ⟨x₁.1.1, x₁.2⟩ ⟨x₂.1.1, x₂.2⟩))) }
  have hex_p (p : ps) :
      ∃ αp : MulAut (pPrimarySubgroup A p.1), ∀ x : HP p, αp x.1 = (ep p x).1 := by
    have hp : p.1.Prime := Nat.prime_of_mem_primeFactors p.2; have : Fact p.1.Prime := ⟨hp⟩
    exact (pPrimary_cyclic_or_exp hA p).elim
      (fun _ ↦ cyclic_pGroup_extend_iso hp (isPGroup_pPrimarySubgroup A p.1) (ep p))
      (fun hexp' ↦ elemAb_extend_iso hexp' (ep p))
  choose αp hαp using hex_p
  let α : MulAut A :=
    ((primaryProdEquiv A).symm.trans (MulEquiv.piCongrRight αp)).trans (primaryProdEquiv A)
  refine ⟨α, fun x ↦ ?_⟩
  have hx_prodH : ∏ p : ps, (⟨x.1 ^ primaryExp A p, H.zpow_mem x.2 _⟩ : H) = x :=
    Subtype.ext (by simpa using prod_zpow_primaryExp_eq x.1)
  have he_prod : (e x).1 = ∏ p : ps, (e ⟨x.1 ^ primaryExp A p, H.zpow_mem x.2 _⟩).1 := by
    conv_lhs => rw [← hx_prodH, map_prod]
    exact map_prod K.subtype _ _
  have hα_apply : α x.1 =
      ∏ p : ps, (αp p ⟨x.1 ^ primaryExp A p, zpow_primaryExp_mem A p x.1⟩).1 := by
    dsimp [α]; rw [primaryProdEquiv_symm_eq]; rfl
  rw [hα_apply, he_prod]
  exact Finset.prod_congr rfl fun p _ ↦ congrArg Subtype.val
    (hαp p ⟨⟨x.1 ^ primaryExp A p, zpow_primaryExp_mem A p x.1⟩, H.zpow_mem x.2 _⟩)

/-- In a finite abelian group `A` whose Sylow subgroups are elementary abelian or cyclic, any two
subgroups `H, K ≤ A` of equal cardinality are mapped onto each other by an automorphism of `A`. -/
theorem exists_mulAut_map_eq_of_card_eq {A : Type*} [CommGroup A] [Finite A]
    (hA : IsElementaryAbelianOrCyclicSylow A) {H K : Subgroup A}
    (hcard : Nat.card H = Nat.card K) : ∃ α : MulAut A, K.map α.toMonoidHom = H := by
  let ps := (Nat.card A).primeFactors
  let HP (p : ps) := H.subgroupOf (pPrimarySubgroup A p.1)
  let KP (p : ps) := K.subgroupOf (pPrimarySubgroup A p.1)
  have hsub_card (L : Subgroup A) (p : ps) :
      Nat.card (L.subgroupOf (pPrimarySubgroup A p.1)) = p.1 ^ (Nat.card L).factorization p.1 := by
    have hprod : ∏ q : ps, Nat.card (L.subgroupOf (pPrimarySubgroup A q.1)) = Nat.card L := by
      rw [← Nat.card_pi, Nat.card_congr (subgroupPrimaryProdEquiv L).toEquiv]
    have hpow_each (q : ps) :
        ∃ k : ℕ, Nat.card (L.subgroupOf (pPrimarySubgroup A q.1)) = q.1 ^ k := by
      have : Fact q.1.Prime := ⟨Nat.prime_of_mem_primeFactors q.2⟩
      exact ((isPGroup_pPrimarySubgroup A q.1).to_subgroup _).exists_card_eq
    choose k hk using hpow_each
    have hfac : (Nat.card L).factorization p.1 = k p := by
      rw [← hprod]; simp_rw [hk]
      rw [Nat.factorization_prod (fun q _ ↦ pow_ne_zero (k q)
        (Nat.prime_of_mem_primeFactors q.2).ne_zero), Finset.sum_apply', Finset.sum_eq_single p]
      · rw [(Nat.prime_of_mem_primeFactors p.2).factorization_pow, Finsupp.single_eq_same]
      · intro q _ hqp; rw [(Nat.prime_of_mem_primeFactors q.2).factorization_pow,
          Finsupp.single_eq_of_ne (fun hv ↦ hqp (Subtype.ext hv.symm))]
      · intro hp_abs; exact False.elim (hp_abs (Finset.mem_univ p))
    rw [hfac, hk p]
  have hex_iso (p : ps) : Nonempty (KP p ≃* HP p) := by
    have hcard_p : Nat.card (KP p) = Nat.card (HP p) := by
      rw [hsub_card K p, hsub_card H p, hcard]
    have : Fact p.1.Prime := ⟨Nat.prime_of_mem_primeFactors p.2⟩
    rcases pPrimary_cyclic_or_exp hA p with hcyc | hexp'
    · have : IsCyclic (KP p) := Subgroup.isCyclic (KP p)
      have : IsCyclic (HP p) := Subgroup.isCyclic (HP p)
      exact ⟨mulEquivOfCyclicCardEq hcard_p⟩
    · exact elemAb_nonempty_iso_of_card_eq hexp' hcard_p
  let ep (p : ps) : KP p ≃* HP p := (hex_iso p).some
  let eKH : K ≃* H := ((subgroupPrimaryProdEquiv K).symm.trans (MulEquiv.piCongrRight ep)).trans
    (subgroupPrimaryProdEquiv H)
  obtain ⟨α, hmap, _⟩ :=
    (isHomogeneousGroup_of_isElementaryAbelianOrCyclicSylow hA).exists_mulAut_map_eq eKH
  exact ⟨α, hmap⟩

/-- In a finite abelian group `A` with `IsElementaryAbelianOrCyclicSylow A`, any two quotients
`A ⧸ H` and `A ⧸ K` of equal cardinality have kernels mapped onto each other by an automorphism
`α : MulAut A`. -/
theorem exists_mulAut_map_eq_of_quotient_card_eq {A : Type*} [CommGroup A] [Finite A]
    (hA : IsElementaryAbelianOrCyclicSylow A) {H K : Subgroup A}
    (hcard : Nat.card (A ⧸ H) = Nat.card (A ⧸ K)) : ∃ α : MulAut A, K.map α.toMonoidHom = H := by
  have h1 := Subgroup.card_eq_card_quotient_mul_card_subgroup H
  have h2 := Subgroup.card_eq_card_quotient_mul_card_subgroup K; rw [hcard] at h1
  exact exists_mulAut_map_eq_of_card_eq hA (Nat.mul_left_cancel Nat.card_pos (h1.symm.trans h2))

private lemma pGroupPi_offDiag_eq_one {ι : Type*} [DecidableEq ι] {p : ι → ℕ}
    (hp : ∀ i, (p i).Prime) {Q : ι → Type*} [∀ i, Group (Q i)]
    (hQ : ∀ i, IsPGroup (p i) (Q i)) (hp_inj : Function.Injective p)
    (δ : (∀ i, Q i) →* (∀ i, Q i)) {i j : ι} (hne : j ≠ i) (u : Q i) :
    δ (Pi.mulSingle (M := Q) i u) j = 1 := by
  rcases hQ i u with ⟨k₁, hk₁⟩; rcases hQ j (δ (Pi.mulSingle (M := Q) i u) j) with ⟨k₂, hk₂⟩
  have hpow1 : (δ (Pi.mulSingle (M := Q) i u) j) ^ (p i ^ k₁) = 1 := by
    have h1 : (Pi.mulSingle (M := Q) i u) ^ (p i ^ k₁) = 1 := by
      rw [← Pi.mulSingle_pow, hk₁, Pi.mulSingle_one]
    have h2 := congr_fun (map_pow δ (Pi.mulSingle (M := Q) i u) (p i ^ k₁)) j
    rw [h1, map_one, Pi.one_apply] at h2; exact h2.symm
  have hcop : Nat.Coprime (p i ^ k₁) (p j ^ k₂) :=
    Nat.coprime_pow_primes k₁ k₂ (hp i) (hp j) (fun hv ↦ hne (hp_inj hv).symm)
  exact orderOf_eq_one_iff.mp (Nat.eq_one_of_dvd_coprimes hcop
    (orderOf_dvd_iff_pow_eq_one.mpr hpow1) (orderOf_dvd_iff_pow_eq_one.mpr hk₂))

/-- In a finite abelian group `A` with `IsElementaryAbelianOrCyclicSylow A`, every automorphism
`β : MulAut (A ⧸ H)` of a quotient group lifts to an automorphism `α : MulAut A` stabilizing `H`. -/
theorem exists_mulAut_lift_quotient {A : Type*} [CommGroup A] [Finite A]
    (hA : IsElementaryAbelianOrCyclicSylow A) (H : Subgroup A) (β : MulAut (A ⧸ H)) :
    ∃ (α : MulAut A) (hH : H.map (α : A →* A) = H), QuotientGroup.congr H H α hH = β := by
  classical
  let ps := (Nat.card A).primeFactors
  let HP (p : ps) := H.subgroupOf (pPrimarySubgroup A p.1)
  let Qp (p : ps) := pPrimarySubgroup A p.1 ⧸ HP p
  let ιp (p : ps) : Qp p →* (A ⧸ H) :=
    QuotientGroup.lift (HP p) ((QuotientGroup.mk' H).comp (pPrimarySubgroup A p.1).subtype)
      fun x hx ↦ (QuotientGroup.eq_one_iff x.1).mpr hx
  let qProdHom : (∀ p : ps, Qp p) →* (A ⧸ H) :=
    { toFun := fun g ↦ ∏ p : ps, ιp p (g p), map_one' := by simp
      map_mul' := fun _ _ ↦ by simp [Finset.prod_mul_distrib] }
  have hqProd_mk (f : ∀ p : ps, pPrimarySubgroup A p.1) :
      qProdHom (fun p ↦ QuotientGroup.mk (f p)) = QuotientGroup.mk (primaryProdEquiv A f) :=
    (map_prod (QuotientGroup.mk' H) (fun p : ps ↦ (f p).1) Finset.univ).symm
  have hqProd_surj : Function.Surjective qProdHom := fun q ↦ by
    obtain ⟨a, rfl⟩ := QuotientGroup.mk_surjective q
    exact ⟨fun p ↦ QuotientGroup.mk ((primaryProdEquiv A).symm a p), by
      rw [hqProd_mk, MulEquiv.apply_symm_apply]⟩
  have hqProd_inj : Function.Injective qProdHom := by
    rw [← MonoidHom.ker_eq_bot_iff, eq_bot_iff]; intro g hg
    choose f hf using fun p : ps ↦ QuotientGroup.mk_surjective (g p)
    have hfg : g = fun p ↦ QuotientGroup.mk (f p) := funext fun p ↦ (hf p).symm
    rw [hfg, MonoidHom.mem_ker, hqProd_mk, QuotientGroup.eq_one_iff,
      primaryProdEquiv_mem_subgroup_iff] at hg
    rw [hfg]; ext p; exact (QuotientGroup.eq_one_iff (f p)).mpr (hg p)
  let qEquiv : (∀ p : ps, Qp p) ≃* (A ⧸ H) :=
    MulEquiv.ofBijective qProdHom ⟨hqProd_inj, hqProd_surj⟩
  let γ : MulAut (∀ p : ps, Qp p) := qEquiv.trans (β.trans qEquiv.symm)
  have hp_ps (p : ps) : p.1.Prime := Nat.prime_of_mem_primeFactors p.2
  have hQ_pgroup (p : ps) : IsPGroup p.1 (Qp p) :=
    (isPGroup_pPrimarySubgroup A p.1).to_quotient (HP p)
  have hsingle_eq (δ : (∀ p : ps, Qp p) →* (∀ p : ps, Qp p)) (p : ps) (u : Qp p) :
      δ (Pi.mulSingle (M := Qp) p u) =
        Pi.mulSingle (M := Qp) p (δ (Pi.mulSingle (M := Qp) p u) p) := by
    ext p'; by_cases hp' : p' = p
    · subst hp'; simp
    · rw [pGroupPi_offDiag_eq_one hp_ps hQ_pgroup Subtype.val_injective δ hp' u,
        Pi.mulSingle_eq_of_ne hp']
  have hinv_p (δ₁ δ₂ : MulAut (∀ p : ps, Qp p)) (hδ : ∀ x, δ₁ (δ₂ x) = x) (p : ps) (u : Qp p) :
      δ₁ (Pi.mulSingle (M := Qp) p (δ₂ (Pi.mulSingle (M := Qp) p u) p)) p = u := by
    have h := congr_fun (hδ (Pi.mulSingle (M := Qp) p u)) p
    have hs : δ₂ (Pi.mulSingle (M := Qp) p u) =
        Pi.mulSingle (M := Qp) p (δ₂ (Pi.mulSingle (M := Qp) p u) p) :=
      hsingle_eq δ₂.toMonoidHom p u
    rw [hs] at h; simpa using h
  let βp (p : ps) : MulAut (Qp p) :=
    { toFun := fun u ↦ γ (Pi.mulSingle (M := Qp) p u) p
      invFun := fun u ↦ γ.symm (Pi.mulSingle (M := Qp) p u) p
      left_inv := hinv_p γ.symm γ γ.symm_apply_apply p
      right_inv := hinv_p γ γ.symm γ.apply_symm_apply p
      map_mul' := fun _ _ ↦ by rw [Pi.mulSingle_mul, map_mul, Pi.mul_apply] }
  have hγ_eq_pi (g : ∀ p : ps, Qp p) : γ g = fun p ↦ βp p (g p) := by
    have hg_prod : ∏ p : ps, Pi.mulSingle (M := Qp) p (g p) = g := by
      ext p'; rw [Finset.prod_apply, Finset.prod_eq_single p'
        (fun p _ hne ↦ Pi.mulSingle_eq_of_ne (M := Qp) hne.symm (g p))
        (fun hp_abs ↦ False.elim (hp_abs (Finset.mem_univ p'))), Pi.mulSingle_eq_same]
    conv_lhs => rw [← hg_prod, map_prod]
    ext p'; rw [Finset.prod_apply]
    refine Finset.prod_eq_single p' (fun p _ hne ↦ ?_)
      (fun hp_abs ↦ False.elim (hp_abs (Finset.mem_univ p')))
    exact pGroupPi_offDiag_eq_one hp_ps hQ_pgroup Subtype.val_injective γ.toMonoidHom
      hne.symm (g p)
  have hlift_p (p : ps) :
      ∃ (αp : MulAut (pPrimarySubgroup A p.1))
        (hpH : (HP p).map (αp : pPrimarySubgroup A p.1 →* pPrimarySubgroup A p.1) = HP p),
        QuotientGroup.congr (HP p) (HP p) αp hpH = βp p := by
    have : Fact p.1.Prime := ⟨hp_ps p⟩
    exact (pPrimary_cyclic_or_exp hA p).elim
      (fun _ ↦ cyclic_pGroup_lift_quotient (hp_ps p) (isPGroup_pPrimarySubgroup A p.1) (HP p)
        (βp p))
      (fun hexp' ↦ elemAb_lift_quotient hexp' (HP p) (βp p))
  choose αp hpH hcongr_p using hlift_p
  let α : MulAut A :=
    ((primaryProdEquiv A).symm.trans (MulEquiv.piCongrRight αp)).trans (primaryProdEquiv A)
  have hH : H.map (α : A →* A) = H := by
    refine Subgroup.eq_of_le_of_card_ge ?_ (Subgroup.card_map_of_injective α.injective).ge
    rintro _ ⟨x, hx, rfl⟩; dsimp [α]; rw [primaryProdEquiv_mem_subgroup_iff]; intro p
    have hmem_p : ((primaryProdEquiv A).symm x p) ∈ HP p := by
      rw [primaryProdEquiv_symm_eq]; exact H.zpow_mem hx (primaryExp A p)
    have hmap_mem : αp p ((primaryProdEquiv A).symm x p) ∈
        (HP p).map (αp p : pPrimarySubgroup A p.1 →* pPrimarySubgroup A p.1) :=
      ⟨(primaryProdEquiv A).symm x p, hmem_p, rfl⟩
    rwa [hpH p] at hmap_mem
  refine ⟨α, hH, ?_⟩; ext q; obtain ⟨a, rfl⟩ := QuotientGroup.mk_surjective q
  obtain ⟨f, rfl⟩ := (primaryProdEquiv A).surjective a; rw [QuotientGroup.congr_mk]
  have hα_f : α (primaryProdEquiv A f) = primaryProdEquiv A (fun p ↦ αp p (f p)) := by
    dsimp [α]; rw [MulEquiv.symm_apply_apply]; rfl
  have hmk : qEquiv (fun p ↦ QuotientGroup.mk (f p)) = QuotientGroup.mk (primaryProdEquiv A f) :=
    hqProd_mk f
  have hβ_q : β (QuotientGroup.mk (primaryProdEquiv A f)) =
      qEquiv (γ (fun p ↦ QuotientGroup.mk (f p))) := by
    change β (QuotientGroup.mk (primaryProdEquiv A f)) =
      qEquiv (qEquiv.symm (β (qEquiv (fun p ↦ QuotientGroup.mk (f p)))))
    rw [hmk, qEquiv.apply_symm_apply]
  rw [hα_f, ← hqProd_mk, hβ_q, hγ_eq_pi]
  change qProdHom (fun p ↦ QuotientGroup.mk (αp p (f p))) =
    qProdHom (fun p ↦ βp p (QuotientGroup.mk (f p)))
  congr 1; ext p; rw [← hcongr_p p, QuotientGroup.congr_mk]

end PrimaryAndSylowStructure

/-! ### Homocyclic `ZMod 9 × ZMod 9` Counterexample to Unrepaired Corollary 4.28 -/

section HomocyclicCounterexample

private def zmod9SqLinAut (a b c d u : ZMod 9) (hu : u * (a * d - b * c) = 1) :
    AddAut (ZMod 9 × ZMod 9) where
  toFun p := (a * p.1 + b * p.2, c * p.1 + d * p.2)
  invFun q := (u * (d * q.1 - b * q.2), u * (-c * q.1 + a * q.2))
  left_inv p := by
    ext <;> dsimp <;> first | linear_combination p.1 * hu | linear_combination p.2 * hu
  right_inv q := by
    ext <;> dsimp <;> first | linear_combination q.1 * hu | linear_combination q.2 * hu
  map_add' _ _ := by ext <;> dsimp <;> ring

private lemma zmod9_unit_of_three_mul_ne_zero :
    ∀ x : ZMod 9, 3 * x ≠ 0 → ∃ u : ZMod 9, u * x = 1 := by decide
private lemma zmod9_exists_three_mul_of_three_mul_eq_zero :
    ∀ x : ZMod 9, 3 * x = 0 → ∃ y : Fin 3, 3 * (y.1 : ZMod 9) = x := by decide
private lemma zmod9_exists_mul_of_nsmul_eq_zero : ∀ b₀ c : ZMod 9,
    (∀ m : Fin 10, (m.1 : ZMod 9) * b₀ = 0 → (m.1 : ZMod 9) * c = 0) → ∃ t : ZMod 9, t * b₀ = c :=
  by decide
private lemma zmod9_three_torsion_mat_unit : ∀ a b c d : Fin 3,
    (∀ r s : Fin 3, 3 * ((a.1 : ZMod 9) * r.1 + (b.1 : ZMod 9) * s.1) = 0 →
      3 * ((c.1 : ZMod 9) * r.1 + (d.1 : ZMod 9) * s.1) = 0 → r = 0 ∧ s = 0) →
    ∃ u : ZMod 9, u * ((a.1 : ZMod 9) * d.1 - (b.1 : ZMod 9) * c.1) = 1 := by decide

private lemma zmod9_same_zmultiples_unit : ∀ b₀ d : ZMod 9,
    (∀ x : ZMod 9, x ∈ AddSubgroup.zmultiples b₀ ↔ x ∈ AddSubgroup.zmultiples d) →
    ∃ u v : ZMod 9, v * u = 1 ∧ u * b₀ = d := by
  have hmem : ∀ y x : ZMod 9,
      x ∈ AddSubgroup.zmultiples y ↔ ∃ k : Fin 9, (k.1 : ZMod 9) * y = x := by
    intro y x; rw [AddSubgroup.mem_zmultiples_iff]
    refine ⟨?_, fun ⟨k, hk⟩ ↦ ⟨k.1, by simpa using hk⟩⟩; rintro ⟨m, rfl⟩
    have hnonneg := Int.emod_nonneg m (by omega : (9 : ℤ) ≠ 0)
    have hmod := Int.emod_lt_of_pos m (by omega : (0 : ℤ) < 9)
    refine ⟨⟨(m % 9).toNat, by omega⟩, ?_⟩
    have h1 : (((m % 9).toNat : ℤ) : ZMod 9) = ((m % 9 : ℤ) : ZMod 9) :=
      congrArg Int.cast (Int.toNat_of_nonneg hnonneg)
    have hm : ((m % 9).toNat : ZMod 9) = (m : ZMod 9) :=
      (Int.cast_natCast _).symm.trans (h1.trans (ZMod.intCast_mod m 9))
    rw [hm, zsmul_eq_mul]
  intro b₀ d h; simp_rw [hmem] at h; revert b₀ d h; decide

private lemma exists_addAut_one_zero_eq {v : ZMod 9 × ZMod 9} (hv : 3 • v ≠ 0) :
    ∃ φ : AddAut (ZMod 9 × ZMod 9), φ (1, 0) = v := by
  rcases v with ⟨a, b⟩; by_cases ha : 3 * a ≠ 0
  · obtain ⟨u, hu⟩ := zmod9_unit_of_three_mul_ne_zero a ha
    exact ⟨zmod9SqLinAut a 0 b 1 u (by simpa using hu), by ext <;> simp [zmod9SqLinAut]⟩
  · push Not at ha
    have hb : 3 * b ≠ 0 := fun hb0 ↦ hv (Prod.ext (by simpa [nsmul_eq_mul] using ha)
      (by simpa [nsmul_eq_mul] using hb0))
    obtain ⟨u, hu⟩ := zmod9_unit_of_three_mul_ne_zero b hb
    exact ⟨zmod9SqLinAut a 1 b 0 (-u) (by linear_combination hu), by ext <;> simp [zmod9SqLinAut]⟩

private def zmod9SqThreeTorsionAdd : AddSubgroup (ZMod 9 × ZMod 9) where
  carrier := {v | 3 • v = 0}; zero_mem' := by simp
  add_mem' {x y} hx hy := by change 3 • (x + y) = 0; rw [smul_add, hx, hy, add_zero]
  neg_mem' {x} hx := by change 3 • (-x) = 0; rw [smul_neg, hx, neg_zero]

private lemma card_zmod9SqThreeTorsionAdd : Nat.card zmod9SqThreeTorsionAdd = 9 := by
  let S : Finset (ZMod 9 × ZMod 9) := Finset.univ.filter fun v ↦ 3 • v = 0
  have hcardS : S.card = 9 := by decide
  let eqv : zmod9SqThreeTorsionAdd ≃ S :=
    { toFun := fun x ↦ ⟨x.1, Finset.mem_filter.mpr ⟨Finset.mem_univ _, x.2⟩⟩
      invFun := fun x ↦ ⟨x.1, (Finset.mem_filter.mp x.2).2⟩
      left_inv := fun _ ↦ rfl, right_inv := fun _ ↦ rfl }
  rw [Nat.card_congr eqv, Nat.card_eq_fintype_card, Fintype.card_coe, hcardS]

private lemma zmod9Sq_extend_three_torsion {H K : AddSubgroup (ZMod 9 × ZMod 9)}
    (hH3 : ∀ v ∈ H, 3 • v = 0) (e : H ≃+ K) :
    ∃ L : AddAut (ZMod 9 × ZMod 9), ∀ x : H, L x.1 = (e x).1 := by
  have hK3 : ∀ w ∈ K, 3 • w = 0 := fun w hw ↦ by
    let hx := e.symm ⟨w, hw⟩; have hx0 : 3 • hx = 0 := Subtype.ext (hH3 hx.1 hx.2)
    have hew : e (3 • hx) = 3 • e hx := map_nsmul e 3 hx
    rw [hx0, map_zero, e.apply_symm_apply] at hew; exact congrArg Subtype.val hew.symm
  have : Fact (Nat.Prime 3) := ⟨by decide⟩
  have hnsmul₃ : ∀ z : zmod9SqThreeTorsionAdd, 3 • z = 0 := fun z ↦ Subtype.ext z.2
  let H₃ := H.addSubgroupOf zmod9SqThreeTorsionAdd; let K₃ := K.addSubgroupOf zmod9SqThreeTorsionAdd
  let e₃ : H₃ ≃+ K₃ :=
    { toFun := fun x ↦ ⟨⟨(e ⟨x.1.1, x.2⟩).1, hK3 _ (e ⟨x.1.1, x.2⟩).2⟩, (e ⟨x.1.1, x.2⟩).2⟩
      invFun := fun y ↦ ⟨⟨(e.symm ⟨y.1.1, y.2⟩).1, hH3 _ (e.symm ⟨y.1.1, y.2⟩).2⟩,
        (e.symm ⟨y.1.1, y.2⟩).2⟩
      left_inv := fun x ↦ Subtype.ext (Subtype.ext
        (congrArg (fun z : H ↦ z.1) (e.symm_apply_apply ⟨x.1.1, x.2⟩)))
      right_inv := fun y ↦ Subtype.ext (Subtype.ext
        (congrArg (fun z : K ↦ z.1) (e.apply_symm_apply ⟨y.1.1, y.2⟩)))
      map_add' := fun x₁ x₂ ↦ Subtype.ext (Subtype.ext
        (congrArg (fun z : K ↦ z.1) (map_add e ⟨x₁.1.1, x₁.2⟩ ⟨x₂.1.1, x₂.2⟩))) }
  obtain ⟨α₀, hα₀⟩ := @elemAb_add_extend_iso zmod9SqThreeTorsionAdd _ _ 3 _
    (AddCommGroup.zmodModule hnsmul₃) H₃ K₃ e₃
  let e₁ : zmod9SqThreeTorsionAdd :=
    ⟨(3, 0), by change 3 • ((3 : ZMod 9), (0 : ZMod 9)) = 0; decide⟩
  let e₂ : zmod9SqThreeTorsionAdd :=
    ⟨(0, 3), by change 3 • ((0 : ZMod 9), (3 : ZMod 9)) = 0; decide⟩
  have hfst3 (z : zmod9SqThreeTorsionAdd) : 3 * z.1.1 = 0 := by
    simpa [nsmul_eq_mul] using congrArg Prod.fst z.2
  have hsnd3 (z : zmod9SqThreeTorsionAdd) : 3 * z.1.2 = 0 := by
    simpa [nsmul_eq_mul] using congrArg Prod.snd z.2
  obtain ⟨a, ha⟩ := zmod9_exists_three_mul_of_three_mul_eq_zero (α₀ e₁).1.1 (hfst3 (α₀ e₁))
  obtain ⟨c, hc⟩ := zmod9_exists_three_mul_of_three_mul_eq_zero (α₀ e₁).1.2 (hsnd3 (α₀ e₁))
  obtain ⟨b, hb⟩ := zmod9_exists_three_mul_of_three_mul_eq_zero (α₀ e₂).1.1 (hfst3 (α₀ e₂))
  obtain ⟨d, hd⟩ := zmod9_exists_three_mul_of_three_mul_eq_zero (α₀ e₂).1.2 (hsnd3 (α₀ e₂))
  have hinj_mat (r s : Fin 3) (hr1 : 3 * ((a.1 : ZMod 9) * r.1 + (b.1 : ZMod 9) * s.1) = 0)
      (hr2 : 3 * ((c.1 : ZMod 9) * r.1 + (d.1 : ZMod 9) * s.1) = 0) : r = 0 ∧ s = 0 := by
    have hα_zero : α₀ (r.1 • e₁ + s.1 • e₂) = 0 := by
      apply Subtype.ext; rw [map_add, map_nsmul, map_nsmul]
      change r.1 • (α₀ e₁).1 + s.1 • (α₀ e₂).1 = (0, 0); ext
      · change r.1 • (α₀ e₁).1.1 + s.1 • (α₀ e₂).1.1 = 0
        rw [nsmul_eq_mul, nsmul_eq_mul, ← ha, ← hb]; linear_combination hr1
      · change r.1 • (α₀ e₁).1.2 + s.1 • (α₀ e₂).1.2 = 0
        rw [nsmul_eq_mul, nsmul_eq_mul, ← hc, ← hd]; linear_combination hr2
    have hcomb : r.1 • e₁ + s.1 • e₂ = 0 := α₀.injective (hα_zero.trans (map_zero α₀).symm)
    have hfin3 : ∀ t : Fin 3, (t.1 : ZMod 9) * 3 = 0 → t = 0 := by decide
    exact ⟨hfin3 r (by simpa [e₁, e₂, nsmul_eq_mul] using congrArg (fun u ↦ u.1.1) hcomb),
      hfin3 s (by simpa [e₁, e₂, nsmul_eq_mul] using congrArg (fun u ↦ u.1.2) hcomb)⟩
  obtain ⟨u, hu⟩ := zmod9_three_torsion_mat_unit a b c d hinj_mat
  let L := zmod9SqLinAut a.1 b.1 c.1 d.1 u hu
  have hLe₁ : L e₁.1 = (α₀ e₁).1 := by
    ext <;> dsimp [L, zmod9SqLinAut, e₁] <;> [rw [← ha]; rw [← hc]] <;> ring
  have hLe₂ : L e₂.1 = (α₀ e₂).1 := by
    ext <;> dsimp [L, zmod9SqLinAut, e₂] <;> [rw [← hb]; rw [← hd]] <;> ring
  refine ⟨L, fun x ↦ ?_⟩; let z : zmod9SqThreeTorsionAdd := ⟨x.1, hH3 x.1 x.2⟩
  obtain ⟨r, hr⟩ := zmod9_exists_three_mul_of_three_mul_eq_zero z.1.1 (hfst3 z)
  obtain ⟨s, hs⟩ := zmod9_exists_three_mul_of_three_mul_eq_zero z.1.2 (hsnd3 z)
  have hz_eq : z = r.1 • e₁ + s.1 • e₂ := by
    apply Subtype.ext; ext
    · change z.1.1 = r.1 • (3 : ZMod 9) + s.1 • (0 : ZMod 9)
      rw [nsmul_eq_mul, nsmul_eq_mul, ← hr]; ring
    · change z.1.2 = r.1 • (0 : ZMod 9) + s.1 • (3 : ZMod 9)
      rw [nsmul_eq_mul, nsmul_eq_mul, ← hs]; ring
  have hLz : L z.1 = (α₀ z).1 := by
    rw [hz_eq]; change L (r.1 • e₁.1 + s.1 • e₂.1) = (α₀ (r.1 • e₁ + s.1 • e₂)).1
    rw [map_add, map_nsmul, map_nsmul, hLe₁, hLe₂, map_add, map_nsmul, map_nsmul]; rfl
  exact hLz.trans (congrArg Subtype.val (hα₀ ⟨z, x.2⟩))

/-- `Multiplicative (ZMod 9 × ZMod 9)` is a homogeneous group: every isomorphism between subgroups
extends to an automorphism of `Multiplicative (ZMod 9 × ZMod 9)`. -/
theorem isHomogeneousGroup_zmod9_prod_zmod9 :
    IsHomogeneousGroup (Multiplicative (ZMod 9 × ZMod 9)) := by
  intro H K e
  let H_add : AddSubgroup (ZMod 9 × ZMod 9) := H.toAddSubgroup
  let K_add : AddSubgroup (ZMod 9 × ZMod 9) := K.toAddSubgroup
  let e_add : H_add ≃+ K_add := e.toAdditive
  suffices ∃ L : AddAut (ZMod 9 × ZMod 9), ∀ x : H_add, L x.1 = (e_add x).1 by
    rcases this with ⟨L, hL⟩; exact ⟨L.toMultiplicative, fun x ↦ hL x⟩
  by_cases h3 : ∀ v ∈ H_add, 3 • v = 0
  · exact zmod9Sq_extend_three_torsion h3 e_add
  · push Not at h3; rcases h3 with ⟨v₀, hv₀H, hv₀_ne⟩; let w₀ : K_add := e_add ⟨v₀, hv₀H⟩
    have hw₀_ne : 3 • w₀.1 ≠ 0 := fun hw0 ↦ by
      have h0 : e_add (3 • ⟨v₀, hv₀H⟩) = 0 := (map_nsmul e_add 3 _).trans (Subtype.ext hw0)
      exact hv₀_ne (congrArg Subtype.val (e_add.injective (h0.trans (map_zero _).symm)))
    obtain ⟨φ₁, hφ₁⟩ := exists_addAut_one_zero_eq hv₀_ne
    obtain ⟨φ₂, hφ₂⟩ := exists_addAut_one_zero_eq hw₀_ne
    let sliceOf (φ : AddAut (ZMod 9 × ZMod 9)) (M : AddSubgroup (ZMod 9 × ZMod 9)) :=
      M.comap (φ.toAddMonoidHom.comp (AddMonoidHom.inr (ZMod 9) (ZMod 9)))
    have hslice_mem_card (φ : AddAut (ZMod 9 × ZMod 9)) (M : AddSubgroup (ZMod 9 × ZMod 9))
        (h10 : φ (1, 0) ∈ M) :
        (∀ a b : ZMod 9, φ (a, b) ∈ M ↔ b ∈ sliceOf φ M) ∧
          9 * Nat.card (sliceOf φ M) = Nat.card M := by
      have hmem (a b : ZMod 9) : φ (a, b) ∈ M ↔ b ∈ sliceOf φ M := by
        have ha : φ (a, 0) ∈ M := by
          have hns : a.val • ((1 : ZMod 9), (0 : ZMod 9)) = (a, 0) := by ext <;> simp [nsmul_eq_mul]
          rw [← hns, map_nsmul]; exact M.nsmul_mem h10 a.val
        have hd : φ (a, b) = φ (a, 0) + φ (0, b) := by rw [← map_add]; congr 1; ext <;> simp
        exact hd ▸ M.add_mem_cancel_left ha
      let eqv : (ZMod 9 × sliceOf φ M) ≃ M :=
        { toFun := fun p ↦ ⟨φ (p.1, p.2.1), (hmem p.1 p.2.1).mpr p.2.2⟩
          invFun := fun x ↦ ((φ.symm x.1).1, ⟨(φ.symm x.1).2, (hmem _ _).mp
            (by rw [Prod.mk.eta, φ.apply_symm_apply]; exact x.2)⟩)
          left_inv := fun p ↦ by ext <;> simp
          right_inv := fun x ↦ Subtype.ext (φ.apply_symm_apply x.1) }
      exact ⟨hmem, by simpa [Nat.card_prod, Nat.card_zmod] using Nat.card_congr eqv⟩
    let sliceH := sliceOf φ₁ H_add; let sliceK := sliceOf φ₂ K_add
    obtain ⟨hmemH, hc1⟩ := hslice_mem_card φ₁ H_add (hφ₁.symm ▸ hv₀H)
    obtain ⟨hmemK, hc2⟩ := hslice_mem_card φ₂ K_add (hφ₂.symm ▸ w₀.2)
    obtain ⟨gB, hgB⟩ := IsAddCyclic.exists_generator (α := sliceH)
    let b₀ : ZMod 9 := gB.1; have hb₀H : φ₁ (0, b₀) ∈ H_add := gB.2
    let cd : ZMod 9 × ZMod 9 := φ₂.symm (e_add ⟨φ₁ (0, b₀), hb₀H⟩).1
    have hcd_eq : φ₂ cd = (e_add ⟨φ₁ (0, b₀), hb₀H⟩).1 := φ₂.apply_symm_apply _
    have hcdK : φ₂ cd ∈ K_add := hcd_eq ▸ (e_add ⟨φ₁ (0, b₀), hb₀H⟩).2
    have hsliceH_eq : sliceH = AddSubgroup.zmultiples b₀ := by
      ext b; rw [AddSubgroup.mem_zmultiples_iff]
      refine ⟨fun hb ↦ ?_, fun ⟨m, hm⟩ ↦ hm ▸ sliceH.zsmul_mem gB.2 m⟩
      rcases hgB ⟨b, hb⟩ with ⟨m, hm⟩; exact ⟨m, congrArg Subtype.val hm⟩
    have hx_decomp_H (x : H_add) :
        ∃ m : ℤ, x = ((φ₁.symm x.1).1.val : ℤ) • ⟨v₀, hv₀H⟩ + m • ⟨φ₁ (0, b₀), hb₀H⟩ := by
      set p := φ₁.symm x.1; have hpH : φ₁ (p.1, p.2) ∈ H_add := by simp [p]
      rcases hgB ⟨p.2, (hmemH p.1 p.2).mp hpH⟩ with ⟨m, hm⟩; refine ⟨m, Subtype.ext ?_⟩
      have hm' : m • b₀ = p.2 := congrArg Subtype.val hm
      have hp_eq : (p.1, p.2) = (p.1.val : ℤ) • ((1 : ZMod 9), (0 : ZMod 9)) + m • (0, b₀) := by
        ext <;> simp [zsmul_eq_mul, ← hm']
      calc x.1 = φ₁ (p.1, p.2) := (φ₁.apply_symm_apply x.1).symm
        _ = (p.1.val : ℤ) • v₀ + m • φ₁ (0, b₀) := by
          rw [hp_eq, map_add, map_zsmul, map_zsmul, hφ₁]
    have hsliceK_eq : sliceK = AddSubgroup.zmultiples cd.2 := by
      ext b; rw [AddSubgroup.mem_zmultiples_iff]
      refine ⟨fun hb ↦ ?_, fun ⟨m, hm⟩ ↦ hm ▸ sliceK.zsmul_mem ((hmemK cd.1 cd.2).mp hcdK) m⟩
      obtain ⟨x, hx⟩ := e_add.surjective ⟨φ₂ (0, b), hb⟩; rcases hx_decomp_H x with ⟨m, hxm⟩
      have he_x : (e_add x).1 = φ₂ (0, b) := congrArg Subtype.val hx
      rw [hxm, map_add, map_zsmul, map_zsmul] at he_x
      change ((φ₁.symm x.1).1.val : ℤ) • w₀.1 + m • (e_add ⟨φ₁ (0, b₀), hb₀H⟩).1 =
        φ₂ (0, b) at he_x
      rw [← hφ₂, ← hcd_eq, ← map_zsmul, ← map_zsmul, ← map_add] at he_x
      exact ⟨m, by simpa using congrArg Prod.snd (φ₂.injective he_x)⟩
    have hslices_eq : sliceH = sliceK := by
      have hcHK : Nat.card H_add = Nat.card K_add := Nat.card_congr e_add.toEquiv
      have hcard_s : Nat.card sliceH = Nat.card sliceK := by dsimp only [sliceH, sliceK]; omega
      apply AddSubgroup.toSubgroup.injective
      have : IsCyclic (Multiplicative (ZMod 9)) := isCyclic_multiplicative_iff.mpr inferInstance
      exact IsCyclic.subgroup_eq_iff_card_eq.mpr hcard_s
    obtain ⟨u, v, huv, hub₀⟩ := zmod9_same_zmultiples_unit b₀ cd.2 fun z ↦ by
      rw [← hsliceH_eq, ← hsliceK_eq, hslices_eq]
    have hann : ∀ m : Fin 10, (m.1 : ZMod 9) * b₀ = 0 → (m.1 : ZMod 9) * cd.1 = 0 := fun m hm0 ↦ by
      have hm_zero : m.1 • (⟨φ₁ (0, b₀), hb₀H⟩ : H_add) = 0 := Subtype.ext <| by
        change m.1 • φ₁ (0, b₀) = 0; rw [← map_nsmul]
        have h0 : m.1 • ((0 : ZMod 9), b₀) = 0 := by ext <;> simp [nsmul_eq_mul, hm0]
        rw [h0, map_zero]
      have he_m := congrArg (fun q : K_add ↦ (φ₂.symm q.1).1)
        (map_nsmul e_add m.1 ⟨φ₁ (0, b₀), hb₀H⟩)
      rw [hm_zero, map_zero] at he_m
      have hlhs : (φ₂.symm (0 : K_add).1).1 = 0 := by change (φ₂.symm 0).1 = 0; rw [map_zero]; rfl
      have hrhs : (φ₂.symm ((m.1 • e_add ⟨φ₁ (0, b₀), hb₀H⟩).1)).1 = (m.1 • cd).1 :=
        congrArg Prod.fst (map_nsmul φ₂.symm m.1 (e_add ⟨φ₁ (0, b₀), hb₀H⟩).1)
      rw [hlhs, hrhs] at he_m; simpa [nsmul_eq_mul] using he_m.symm
    obtain ⟨t, htb₀⟩ := zmod9_exists_mul_of_nsmul_eq_zero b₀ cd.1 hann
    let L' : AddAut (ZMod 9 × ZMod 9) := zmod9SqLinAut 1 t 0 u v (by linear_combination huv)
    let L : AddAut (ZMod 9 × ZMod 9) := φ₁.symm.trans (L'.trans φ₂)
    have hLv₀ : L v₀ = w₀.1 := by
      dsimp [L]; rw [← hφ₁, φ₁.symm_apply_apply]
      have h10 : L' (1, 0) = (1, 0) := by ext <;> simp [L', zmod9SqLinAut]
      rw [h10, hφ₂]
    have hLb₀ : L (φ₁ (0, b₀)) = (e_add ⟨φ₁ (0, b₀), hb₀H⟩).1 := by
      dsimp [L]; rw [φ₁.symm_apply_apply]
      have h0b : L' (0, b₀) = cd := by ext <;> simp [L', zmod9SqLinAut, htb₀, hub₀]
      rw [h0b, hcd_eq]
    refine ⟨L, fun x ↦ ?_⟩; rcases hx_decomp_H x with ⟨m, hxm⟩; rw [hxm]
    change L (((φ₁.symm x.1).1.val : ℤ) • v₀ + m • φ₁ (0, b₀)) =
      (e_add (((φ₁.symm x.1).1.val : ℤ) • ⟨v₀, hv₀H⟩ + m • ⟨φ₁ (0, b₀), hb₀H⟩)).1
    rw [map_add, map_zsmul, map_zsmul, hLv₀, hLb₀, map_add, map_zsmul, map_zsmul]; rfl

/-- The cyclic subgroup of `Multiplicative (ZMod 9 × ZMod 9)` of order `9` corresponding to the
first factor `ZMod 9 × {0}`. -/
def zmod9SqFirstSubgroup : Subgroup (Multiplicative (ZMod 9 × ZMod 9)) where
  carrier := {x | (Multiplicative.toAdd x).2 = 0}; one_mem' := rfl
  mul_mem' {x y} hx hy := by
    change (Multiplicative.toAdd x + Multiplicative.toAdd y).2 = 0
    rw [Prod.snd_add, hx, hy, add_zero]
  inv_mem' {x} hx := by change (-Multiplicative.toAdd x).2 = 0; rw [Prod.snd_neg, hx, neg_zero]

/-- Definitional unfolding of `zmod9SqFirstSubgroup`. -/
lemma zmod9SqFirstSubgroup_def : (zmod9SqFirstSubgroup : Set (Multiplicative (ZMod 9 × ZMod 9))) =
    {x | (Multiplicative.toAdd x).2 = 0} := rfl

/-- Membership in `zmod9SqFirstSubgroup`. -/
@[simp, grind =]
theorem mem_zmod9SqFirstSubgroup_iff {x : Multiplicative (ZMod 9 × ZMod 9)} :
    x ∈ zmod9SqFirstSubgroup ↔ (Multiplicative.toAdd x).2 = 0 := Iff.rfl

/-- Counterexample on the odd-order homocyclic homogeneous abelian group
`A = Multiplicative (ZMod 9 × ZMod 9)` (`|A| = 81`) with `H₁ = zmod9SqFirstSubgroup`
(`ZMod 9 × {0}`): `A` is homogeneous of odd order, `haarGraph A (H₁ : Set A)` is disconnected,
every connected component is isomorphic to `haarGraph H₁ Set.univ` (`K_{9, 9}`), and
`IsABCIGraph H₁ Set.univ` holds, yet `haarGraph A (H₁ : Set A)` fails `IsABCIGraph A (H₁ : Set A)`.
-/
theorem cor_4_28_homocyclic_counterexample :
    let A := Multiplicative (ZMod 9 × ZMod 9); let H₁ := zmod9SqFirstSubgroup
    Nat.card A = 81 ∧ Odd (Nat.card A) ∧ IsHomogeneousGroup A ∧ H₁ < ⊤ ∧
      ¬ (haarGraph A (H₁ : Set A)).Connected ∧
      (∀ C : (haarGraph A (H₁ : Set A)).ConnectedComponent,
        Nonempty (C.toSimpleGraph ≃g haarGraph H₁ Set.univ)) ∧
      IsABCIGraph H₁ Set.univ ∧ ¬ IsABCIGraph A (H₁ : Set A) := by
  dsimp only; set A := Multiplicative (ZMod 9 × ZMod 9); set H₁ := zmod9SqFirstSubgroup
  have hcardA : Nat.card A = 81 := by
    change Nat.card (Multiplicative (ZMod 9 × ZMod 9)) = 81
    rw [Nat.card_congr Multiplicative.toAdd, Nat.card_prod, Nat.card_zmod]
  have hH₁_lt : H₁ < ⊤ := by
    rw [lt_top_iff_ne_top]; intro htop
    have hmem : Multiplicative.ofAdd ((0 : ZMod 9), (1 : ZMod 9)) ∈ H₁ := htop ▸ Subgroup.mem_top _
    exact (by decide : (1 : ZMod 9) ≠ 0) hmem
  have hcardH₁ : Nat.card H₁ = 9 := by
    let eqv : ZMod 9 ≃ H₁ :=
      { toFun := fun a ↦ ⟨Multiplicative.ofAdd (a, 0), rfl⟩
        invFun := fun x ↦ (Multiplicative.toAdd x.1).1
        left_inv := fun _ ↦ rfl, right_inv := fun ⟨_, hx⟩ ↦ Subtype.ext (Prod.ext rfl hx.symm) }
    rw [Nat.card_congr eqv.symm, Nat.card_zmod]
  let H₂ : Subgroup A := AddSubgroup.toSubgroup zmod9SqThreeTorsionAdd
  have hcardH₂ : Nat.card H₂ = 9 := card_zmod9SqThreeTorsionAdd
  have hno_aut : ¬ ∃ α : MulAut A, H₁.map α.toMonoidHom = H₂ := by
    rintro ⟨α, hα⟩; let g₁ : A := Multiplicative.ofAdd ((1 : ZMod 9), (0 : ZMod 9))
    have hαg₁ : α g₁ ∈ H₂ := hα ▸ ⟨g₁, rfl, rfl⟩
    have h3smul : 3 • Multiplicative.toAdd (α g₁) = (0 : ZMod 9 × ZMod 9) := hαg₁
    have hpow3 : (α g₁) ^ 3 = 1 := by
      have h := congrArg Multiplicative.ofAdd h3smul; rw [ofAdd_nsmul, ofAdd_zero] at h; exact h
    have hg₁_pow3 : g₁ ^ 3 = 1 :=
      α.injective ((map_pow α g₁ 3).trans (hpow3.trans (map_one α).symm))
    have h30 : 3 • ((1 : ZMod 9), (0 : ZMod 9)) = (0, 0) :=
      Multiplicative.ofAdd.injective ((ofAdd_nsmul 3 ((1 : ZMod 9), (0 : ZMod 9))).trans hg₁_pow3)
    exact (by decide : (3 : ZMod 9) ≠ 0) (by simpa [nsmul_eq_mul] using congrArg Prod.fst h30)
  exact ⟨hcardA, hcardA ▸ by decide, isHomogeneousGroup_zmod9_prod_zmod9, hH₁_lt,
    haarGraph_subgroup_not_connected_of_lt_top hH₁_lt, haarGraph_subgroup_component_iso H₁,
    isABCIGraph_univ H₁,
    not_isABCIGraph_subgroup_of_not_exists_mulAut (hcardH₁.trans hcardH₂.symm) hno_aut⟩

end HomocyclicCounterexample

end Papers.arxiv_2411_07652
