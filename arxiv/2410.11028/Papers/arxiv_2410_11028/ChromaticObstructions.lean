module
/- Source paper attribution (adapted work):
Adapted (AI-generated Lean 4 formalization) from: Mike Krebs, Maya Sankar,
"Abelian groups without 3-chromatic Cayley graphs",
arXiv:2410.11028, https://arxiv.org/abs/2410.11028.
Original paper copyright (c) 2024 the author(s), licensed under CC BY 4.0
(https://creativecommons.org/licenses/by/4.0/), provided without warranties
(see https://creativecommons.org/licenses/by/4.0/legalcode).
Modifications: mathematical statements and proofs translated and formalized in
Lean 4; no endorsement by the original authors is implied.
See README.md. -/

public import PaperLib.Combinatorics.SimpleGraph.NeighborhoodComplex.Lovasz
public import Mathlib.Combinatorics.SimpleGraph.Bipartite
public import Mathlib.GroupTheory.Torsion
public import Papers.arxiv_2410_11028.ExponentThreeChromatic
public import Papers.arxiv_2410_11028.WindingNumber
import Mathlib.Combinatorics.SimpleGraph.Coloring.Constructions

/-!
# Topological Obstructions to 3-Colorability and Classification of Abelian Cayley Graphs

This module formalizes Section 4 and all main theorems of Section 1 of Mike Krebs and Maya Sankar,
*"Abelian groups without 3-chromatic Cayley graphs"* (`arXiv:2410.11028`):

* **Discrete `π₁` torsion obstruction (`thm:torsion-implies-chi4`)**: if `X` is a connected
  non-bipartite graph whose discrete fundamental group `DiscreteFundamentalGroup X v₀` is torsion,
  then `(4 : ℕ∞) ≤ X.chromaticNumber` (together with its multi-component version assuming torsion at
  every vertex).
* **Complete abelian classification (`thm:chi3iff`)**: for an abelian group `G` (in both additive
  `AddCommGroup` and multiplicative `CommGroup` forms, with or without `(0 : G) ∉ S`), there exists
  a symmetric subset `S` of `G` with `χ(Cay(G, S)) = 3` if and only if `exp(G) ∉ {1, 2, 4}`.
* **Payan's theorem on binary Cayley graphs (`thm:Payan`)**: for `G = (Fin m → ZMod 2)` and any
  symmetric subset `S ⊆ G`, `(addCayley S).chromaticNumber ≠ 3`.
* **Neighborhood-complex `π₁` torsion obstruction (`cor:pi1-torsion`)**: if `X` is connected and
  non-bipartite and `FundamentalGroup X.NeighborhoodRealization y₀` is torsion, then
  `(4 : ℕ∞) ≤ X.chromaticNumber` (proved under standard Lean axioms).
* **Neighborhood-complex `H₁` torsion obstruction (`thm:homology`)**: if `X` is connected and
  non-bipartite and singular `H₁(X.NeighborhoodRealization; ULift.{u} ℤ)` is torsion, then
  `(4 : ℕ∞) ≤ X.chromaticNumber` (proved under standard Lean axioms).
* **Lovász's `k`-connectivity theorem (`thm:lovasz`)**: if `X.NeighborhoodRealization` is
  `k`-connected, then `(k + 3 : ℕ∞) ≤ X.chromaticNumber`.

## Main declarations

* `Papers.arxiv_2410_11028.chromaticNumber_ge_four_of_isMulTorsion_discreteFundamentalGroup`:
  connected non-bipartite graph with torsion `π₁(X, v₀)` has `χ(X) ≥ 4`.
* `Papers.arxiv_2410_11028.exists_three_chromatic_addCayley_iff_exponent_not_mem`:
  `(∃ S : Set G, S = -S ∧ (addCayley S).chromaticNumber = 3) ↔ AddMonoid.exponent G ∉ {1, 2, 4}`.
* `Papers.arxiv_2410_11028.exists_three_chromatic_mulCayley_iff_exponent_not_mem`:
  multiplicative counterpart on `CommGroup G`.
* `Papers.arxiv_2410_11028.chromaticNumber_binaryAddCayley_ne_three`:
  Payan's theorem on `(Fin m → ZMod 2)`.
* `Papers.arxiv_2410_11028.chromaticNumber_ge_four_of_isMulTorsion_neighborhoodFundamentalGroup`:
  `π₁(|N(X)|, y₀)` torsion implies `χ(X) ≥ 4`.
* `Papers.arxiv_2410_11028.chromaticNumber_ge_four_of_isAddTorsion_neighborhoodHomologyOne`:
  `H₁(|N(X)|)` torsion implies `χ(X) ≥ 4`.
* `Papers.arxiv_2410_11028.chromaticNumber_ge_of_isNConnected_neighborhoodRealization`:
  Lovász's `k`-connectivity lower bound.

## Source correspondence

* `thm:Payan` (`revision-to-main.tex:152`):
  `chromaticNumber_binaryAddCayley_ne_three`.
* `thm:chi3iff` (`revision-to-main.tex:163`):
  `exists_three_chromatic_addCayley_iff_exponent_not_mem`,
  `exists_loopless_three_chromatic_addCayley_iff_exponent_not_mem`,
  `exists_three_chromatic_mulCayley_iff_exponent_not_mem`,
  `exists_loopless_three_chromatic_mulCayley_iff_exponent_not_mem`.
* `thm:lovasz` (`revision-to-main.tex:170`):
  `chromaticNumber_ge_of_isNConnected_neighborhoodRealization`.
* `thm:homology` (`revision-to-main.tex:177`):
  `chromaticNumber_ge_four_of_isAddTorsion_neighborhoodHomologyOne`.
* `cor:pi1-torsion` (`revision-to-main.tex:183`):
  `chromaticNumber_ge_four_of_isMulTorsion_neighborhoodFundamentalGroup`.
* `thm:torsion-implies-chi4` (`revision-to-main.tex:348`):
  `chromaticNumber_ge_four_of_forall_isMulTorsion_discreteFundamentalGroup`,
  `chromaticNumber_ge_four_of_isMulTorsion_discreteFundamentalGroup`.

## Formalization notes

None.
-/

public section

noncomputable section

open CategoryTheory Set SimpleGraph

universe u

namespace Papers.arxiv_2410_11028

open scoped Pointwise

private theorem isMulTorsion_of_mulEquiv {M N : Type*} [Monoid M] [Monoid N]
    (e : M ≃* N) (hN : IsMulTorsion N) : IsMulTorsion M := by
  intro m
  rw [isOfFinOrder_iff_pow_eq_one]
  obtain ⟨k, hk, hpow⟩ := isOfFinOrder_iff_pow_eq_one.mp (hN (e m))
  refine ⟨k, hk, e.injective ?_⟩
  rw [map_pow, map_one, hpow]

private theorem isAddTorsion_of_addEquiv {A B : Type*} [AddMonoid A] [AddMonoid B]
    (e : A ≃+ B) (hB : IsAddTorsion B) : IsAddTorsion A := by
  intro a
  rw [isOfFinAddOrder_iff_nsmul_eq_zero]
  obtain ⟨k, hk, hsmul⟩ := isOfFinAddOrder_iff_nsmul_eq_zero.mp (hB (e a))
  refine ⟨k, hk, e.injective ?_⟩
  rw [map_nsmul, map_zero, hsmul]

/-- Multi-component form of the discrete `π₁` torsion obstruction: if `X` is non-bipartite and
`DiscreteFundamentalGroup X v₀` is torsion for every vertex `v₀ : V`, then
`(4 : ℕ∞) ≤ X.chromaticNumber`. -/
theorem chromaticNumber_ge_four_of_forall_isMulTorsion_discreteFundamentalGroup
    {V : Type u} {X : SimpleGraph V} (hnb : ¬ X.IsBipartite)
    (htors : ∀ v₀ : V, IsMulTorsion (DiscreteFundamentalGroup X v₀)) :
    (4 : ℕ∞) ≤ X.chromaticNumber := by
  by_contra hlt
  have hle3 : X.chromaticNumber ≤ (3 : ℕ) := Order.le_of_lt_add_one (not_le.mp hlt)
  obtain ⟨C₀⟩ := chromaticNumber_le_iff_colorable.mp hle3
  let c := coloringFinThreeToZModThree C₀
  have hnot2 : ¬ X.IsBipartite := hnb
  rw [isBipartite_iff_forall_walk_even_length] at hnot2
  push Not at hnot2
  obtain ⟨w₀, W, hoddW⟩ := hnot2
  have hodd_wind : Odd (walkWinding c W) := odd_walkWinding_of_odd_length c W hoddW
  have hne0 : walkWinding c W ≠ 0 := by
    obtain ⟨m, hm⟩ := hodd_wind
    omega
  obtain ⟨k, hkpos, hkpow⟩ :=
    isOfFinOrder_iff_pow_eq_one.mp (htors w₀ (DiscreteFundamentalGroup.mk W))
  have hwind_pow : (windingHom c w₀ (DiscreteFundamentalGroup.mk W)) ^ k = 1 := by
    rw [← map_pow, hkpow, map_one]
  rw [windingHom_mk, ← ofAdd_nsmul] at hwind_pow
  have hzero : (k : ℤ) * walkWinding c W = 0 := by
    simpa only [nsmul_eq_mul] using Multiplicative.ofAdd.injective hwind_pow
  rcases mul_eq_zero.mp hzero with hk0 | hw0
  · omega
  · exact hne0 hw0

/-- **Discrete `π₁` torsion obstruction to `3`-colorability**: if `X` is a connected non-bipartite
graph and `DiscreteFundamentalGroup X v₀` is torsion at a vertex `v₀ : V`, then
`(4 : ℕ∞) ≤ X.chromaticNumber`. -/
theorem chromaticNumber_ge_four_of_isMulTorsion_discreteFundamentalGroup
    {V : Type u} {X : SimpleGraph V} (hconn : X.Connected) (hnb : ¬ X.IsBipartite) {v₀ : V}
    (htors : IsMulTorsion (DiscreteFundamentalGroup X v₀)) :
    (4 : ℕ∞) ≤ X.chromaticNumber := by
  refine chromaticNumber_ge_four_of_forall_isMulTorsion_discreteFundamentalGroup hnb fun w ↦ ?_
  exact isMulTorsion_of_mulEquiv (discreteFundamentalGroupConnectedMulEquiv X hconn w v₀) htors

private theorem four_nsmul_mem_homotopyRelationAmbSubgroup_of_exponent_dvd_four
    {G : Type u} [AddCommGroup G] {S : Set G} (hsymm : S = -S)
    (hexp : AddMonoid.exponent G ∣ 4) (f : S →₀ ℤ) :
    (4 : ℕ) • f ∈ homotopyRelationAmbSubgroup S hsymm := by
  classical
  have h4s : ∀ g : G, (4 : ℕ) • g = 0 :=
    AddMonoid.exponent_dvd_iff_forall_nsmul_eq_zero.mp hexp
  have hsingle4 : ∀ (s : S) (c : ℤ),
      (4 : ℕ) • Finsupp.single s c ∈ homotopyRelationAmbSubgroup S hsymm := by
    intro s c
    have hsum_eq : (s : G) + s = symmNeg hsymm s + symmNeg hsymm s := by
      have h4 := h4s (s : G)
      rw [coe_symmNeg]
      have h4'' : ((s : G) + s) + ((s : G) + s) = 0 := by
        calc
          ((s : G) + s) + ((s : G) + s) = (2 : ℕ) • (s : G) + (2 : ℕ) • (s : G) := by
            rw [two_nsmul]
          _ = (4 : ℕ) • (s : G) := by rw [← add_nsmul]
          _ = 0 := h4
      exact eq_neg_of_add_eq_zero_left h4'' |>.trans (neg_add (s : G) s)
    have hg1 : Finsupp.single s 1 + Finsupp.single s 1 -
        Finsupp.single (symmNeg hsymm s) 1 - Finsupp.single (symmNeg hsymm s) 1 ∈
        homotopyRelationAmbSubgroup S hsymm :=
      fourCycle_mem_homotopyRelationAmbSubgroup hsymm hsum_eq
    have hg2 : Finsupp.single s 1 + Finsupp.single (symmNeg hsymm s) 1 ∈
        homotopyRelationAmbSubgroup S hsymm :=
      spur_mem_homotopyRelationAmbSubgroup hsymm s
    have hcomb := (homotopyRelationAmbSubgroup S hsymm).add_mem hg1
      ((homotopyRelationAmbSubgroup S hsymm).nsmul_mem hg2 2)
    have h4one : Finsupp.single s (4 : ℤ) ∈ homotopyRelationAmbSubgroup S hsymm := by
      have heq : (Finsupp.single s (1 : ℤ) + Finsupp.single s 1 -
          Finsupp.single (symmNeg hsymm s) 1 - Finsupp.single (symmNeg hsymm s) 1) +
          (2 : ℕ) • (Finsupp.single s 1 + Finsupp.single (symmNeg hsymm s) 1) =
          Finsupp.single s 4 := by
        rw [two_nsmul]
        have h11 : Finsupp.single s (1 : ℤ) + Finsupp.single s 1 = Finsupp.single s 2 := by
          rw [← Finsupp.single_add]; rfl
        have h22 : Finsupp.single s (2 : ℤ) + Finsupp.single s 2 = Finsupp.single s 4 := by
          rw [← Finsupp.single_add]; rfl
        calc
          (Finsupp.single s (1 : ℤ) + Finsupp.single s 1 -
              Finsupp.single (symmNeg hsymm s) 1 - Finsupp.single (symmNeg hsymm s) 1) +
              ((Finsupp.single s 1 + Finsupp.single (symmNeg hsymm s) 1) +
                (Finsupp.single s 1 + Finsupp.single (symmNeg hsymm s) 1))
            = (Finsupp.single s 1 + Finsupp.single s 1) +
                (Finsupp.single s 1 + Finsupp.single s 1) := by abel
          _ = Finsupp.single s 4 := by rw [h11, h22]
      rwa [heq] at hcomb
    have hzc := (homotopyRelationAmbSubgroup S hsymm).zsmul_mem h4one c
    have hzc_eq : c • Finsupp.single s (4 : ℤ) = (4 : ℕ) • Finsupp.single s c := by
      rw [← natCast_zsmul, Finsupp.smul_single, Finsupp.smul_single, smul_eq_mul, smul_eq_mul,
        mul_comm]
      rfl
    rwa [hzc_eq] at hzc
  refine Finsupp.induction f (by simp) fun s c g _ _ ih ↦ ?_
  rw [smul_add]
  exact (homotopyRelationAmbSubgroup S hsymm).add_mem (hsingle4 s c) ih

/-- If `G` is an additive abelian group whose exponent is in `{1, 2, 4}`, then for every symmetric
subset `S ⊆ G` and every vertex `v₀ : G`, `DiscreteFundamentalGroup (addCayley S) v₀` has exponent
dividing `4` (and in particular is torsion), and `(addCayley S).chromaticNumber ≠ 3`. -/
theorem chromaticNumber_addCayley_ne_three_of_exponent_mem {G : Type u} [AddCommGroup G]
    (hexp : AddMonoid.exponent G ∈ ({1, 2, 4} : Set ℕ)) {S : Set G} (hsymm : S = -S) :
    (addCayley S).chromaticNumber ≠ 3 := by
  have hdvd : AddMonoid.exponent G ∣ 4 := exponent_mem_one_two_four_iff_dvd_four.mp hexp
  let S' : Set G := S \ {0}
  have hsymm' : S' = -S' := by
    ext g
    simp only [S', mem_sdiff, mem_singleton_iff, mem_neg, neg_eq_zero]
    rw [← mem_neg, ← hsymm]
  have h0' : (0 : G) ∉ S' := fun h ↦ h.2 rfl
  have hgraph : addCayley S' = addCayley S := addCayley_erase_zero S
  rw [← hgraph]
  by_cases hbip : (addCayley S').IsBipartite
  · have hle2 : (addCayley S').chromaticNumber ≤ 2 :=
      chromaticNumber_le_two_iff_isBipartite.mpr hbip
    intro h3
    rw [h3] at hle2
    norm_num at hle2
  · have htors : ∀ v₀ : G, IsMulTorsion (DiscreteFundamentalGroup (addCayley S') v₀) := by
      intro v₀
      refine isMulTorsion_of_mulEquiv
        (discreteFundamentalGroupAddCayleyAnyBaseMulEquiv hsymm' h0' v₀) fun y ↦ ?_
      rw [isOfFinOrder_iff_pow_eq_one]
      refine ⟨4, by decide, ?_⟩
      obtain ⟨r, hr⟩ := QuotientAddGroup.mk_surjective (Multiplicative.toAdd y)
      have hy_eq : y = Multiplicative.ofAdd (QuotientAddGroup.mk r) :=
        Multiplicative.toAdd.injective (by rw [toAdd_ofAdd, hr])
      rw [hy_eq, ← ofAdd_nsmul, ← QuotientAddGroup.mk_nsmul]
      have hmem : (4 : ℕ) • r ∈ homotopyRelationSubgroup S' hsymm' :=
        (mem_homotopyRelationSubgroup_iff hsymm').mpr
          (four_nsmul_mem_homotopyRelationAmbSubgroup_of_exponent_dvd_four hsymm' hdvd r.1)
      have hq0 : QuotientAddGroup.mk ((4 : ℕ) • r) =
          (0 : relationLattice S' ⧸ homotopyRelationSubgroup S' hsymm') :=
        (QuotientAddGroup.eq_zero_iff _).mpr hmem
      rw [hq0, ofAdd_zero]
    have hge4 :=
      chromaticNumber_ge_four_of_forall_isMulTorsion_discreteFundamentalGroup hbip htors
    intro h3
    rw [h3] at hge4
    norm_num at hge4

/-- **Characterization of abelian groups admitting a `3`-chromatic Cayley graph** (additive loopless
form): for any additive abelian group `G`, there exists a symmetric loopless subset `S ⊆ G` with
`(addCayley S).chromaticNumber = 3` if and only if `AddMonoid.exponent G ∉ {1, 2, 4}`. -/
theorem exists_loopless_three_chromatic_addCayley_iff_exponent_not_mem
    {G : Type u} [AddCommGroup G] :
    (∃ S : Set G, S = -S ∧ (0 : G) ∉ S ∧ (addCayley S).chromaticNumber = 3) ↔
      AddMonoid.exponent G ∉ ({1, 2, 4} : Set ℕ) :=
  ⟨fun ⟨_, hsymm, _, hchi⟩ hexp ↦
    chromaticNumber_addCayley_ne_three_of_exponent_mem hexp hsymm hchi,
   exists_loopless_three_chromatic_addCayley_of_exponent_not_mem⟩

/-- **Characterization of abelian groups admitting a `3`-chromatic Cayley graph** (additive form):
for any additive abelian group `G`, there exists a symmetric subset `S ⊆ G` with
`(addCayley S).chromaticNumber = 3` if and only if `AddMonoid.exponent G ∉ {1, 2, 4}`. -/
theorem exists_three_chromatic_addCayley_iff_exponent_not_mem {G : Type u} [AddCommGroup G] :
    (∃ S : Set G, S = -S ∧ (addCayley S).chromaticNumber = 3) ↔
      AddMonoid.exponent G ∉ ({1, 2, 4} : Set ℕ) :=
  ⟨fun ⟨_, hsymm, hchi⟩ hexp ↦
    chromaticNumber_addCayley_ne_three_of_exponent_mem hexp hsymm hchi,
   exists_three_chromatic_addCayley_of_exponent_not_mem⟩

/-- Graph isomorphism identifying `addCayley Sa` on `Additive G` with
`mulCayley (Additive.toMul '' Sa)` on `G`. -/
def addCayleyAdditiveIsoMulCayley {G : Type u} [Group G] (Sa : Set (Additive G)) :
    addCayley Sa ≃g mulCayley (Additive.toMul '' Sa) where
  toEquiv := Additive.toMul
  map_rel_iff' {u v} := by
    rw [mulCayley_adj, addCayley_adj]
    simp [← toMul_neg, ← toMul_add]

/-- Multiplicative loopless counterpart of `exists_three_chromatic_addCayley_iff_exponent_not_mem`
for any commutative group `G`. -/
theorem exists_loopless_three_chromatic_mulCayley_iff_exponent_not_mem
    {G : Type u} [CommGroup G] :
    (∃ S : Set G, S⁻¹ = S ∧ (1 : G) ∉ S ∧ (mulCayley S).chromaticNumber = 3) ↔
      Monoid.exponent G ∉ ({1, 2, 4} : Set ℕ) := by
  refine ⟨fun ⟨S, hsymm, _, hchi⟩ hexp ↦ ?_,
    exists_loopless_three_chromatic_mulCayley_of_exponent_not_mem⟩
  have hexp_add : AddMonoid.exponent (Additive G) ∈ ({1, 2, 4} : Set ℕ) := by
    rwa [AddMonoid.exponent_additive]
  let Sa : Set (Additive G) := Additive.ofMul '' S
  have hsymm_a : Sa = -Sa := by
    ext x
    simp only [Sa, mem_neg, mem_image]
    constructor
    · rintro ⟨g, hg, rfl⟩
      refine ⟨g⁻¹, ?_, by simp⟩
      rw [← hsymm]
      exact inv_mem_inv.mpr hg
    · rintro ⟨g, hg, heq⟩
      refine ⟨g⁻¹, ?_, ?_⟩
      · rw [← hsymm]
        exact inv_mem_inv.mpr hg
      · rw [ofMul_inv, heq, neg_neg]
  have himg : Additive.toMul '' Sa = S := by
    ext g; simp [Sa]
  have hiso := addCayleyAdditiveIsoMulCayley Sa
  have hcol : ∀ k : ℕ, (addCayley Sa).Colorable k ↔ (mulCayley S).Colorable k := fun k ↦ by
    rw [← himg]
    exact ⟨fun ⟨c⟩ ↦ ⟨c.comp hiso.symm.toHom⟩, fun ⟨c⟩ ↦ ⟨c.comp hiso.toHom⟩⟩
  have hchi_eq : (addCayley Sa).chromaticNumber = (mulCayley S).chromaticNumber := by
    simp only [chromaticNumber_eq_biInf, Set.mem_ofPred, hcol]
  exact chromaticNumber_addCayley_ne_three_of_exponent_mem hexp_add hsymm_a (hchi_eq.trans hchi)

/-- Multiplicative counterpart of `exists_three_chromatic_addCayley_iff_exponent_not_mem` for any
commutative group `G`. -/
theorem exists_three_chromatic_mulCayley_iff_exponent_not_mem {G : Type u} [CommGroup G] :
    (∃ S : Set G, S⁻¹ = S ∧ (mulCayley S).chromaticNumber = 3) ↔
      Monoid.exponent G ∉ ({1, 2, 4} : Set ℕ) := by
  refine ⟨fun ⟨S, hsymm, hchi⟩ hexp ↦ ?_,
    exists_three_chromatic_mulCayley_of_exponent_not_mem⟩
  have hnot := exists_loopless_three_chromatic_mulCayley_iff_exponent_not_mem (G := G)
  have hS' : (S \ {1})⁻¹ = S \ {1} := by
    ext g
    simp only [mem_inv, mem_sdiff, mem_singleton_iff, inv_eq_one]
    rw [← mem_inv, hsymm]
  have hchi' : (mulCayley (S \ {1})).chromaticNumber = 3 := by
    rwa [mulCayley_erase_one]
  exact (hnot.mp ⟨S \ {1}, hS', fun h ↦ h.2 rfl, hchi'⟩) hexp

/-- **Payan's theorem on binary Cayley graphs**: for `G = (Fin m → ZMod 2)` and any symmetric subset
`S ⊆ G`, the Cayley graph `addCayley S` cannot have chromatic number `3`. -/
theorem chromaticNumber_binaryAddCayley_ne_three (m : ℕ) {S : Set (Fin m → ZMod 2)}
    (hsymm : S = -S) :
    (addCayley S).chromaticNumber ≠ 3 := by
  have hdvd : AddMonoid.exponent (Fin m → ZMod 2) ∣ 4 := by
    rw [AddMonoid.exponent_dvd_iff_forall_nsmul_eq_zero]
    intro f
    funext i
    change (4 : ℕ) • f i = 0
    have h2 : ∀ z : ZMod 2, (4 : ℕ) • z = 0 := by decide
    exact h2 (f i)
  exact chromaticNumber_addCayley_ne_three_of_exponent_mem
    (exponent_mem_one_two_four_iff_dvd_four.mpr hdvd) hsymm

/-- Every subset `S` of `(Fin m → ZMod 2)` is automatically symmetric, so `(addCayley S)` never has
chromatic number `3`. -/
theorem chromaticNumber_binaryAddCayley_ne_three_unconditional (m : ℕ)
    (S : Set (Fin m → ZMod 2)) :
    (addCayley S).chromaticNumber ≠ 3 := by
  have hsymm : S = -S := by
    ext f
    simp only [mem_neg]
    have hneg : -f = f := by
      funext i
      have h2 : ∀ z : ZMod 2, -z = z := by decide
      exact h2 (f i)
    rw [hneg]
  exact chromaticNumber_binaryAddCayley_ne_three m hsymm

/-- **Neighborhood-complex `π₁` torsion obstruction**: if `X` is a connected non-bipartite graph and
`FundamentalGroup X.NeighborhoodRealization y₀` is torsion, then `(4 : ℕ∞) ≤ X.chromaticNumber`
(proved under standard Lean axioms without invoking Lovász's theorem). -/
theorem chromaticNumber_ge_four_of_isMulTorsion_neighborhoodFundamentalGroup
    {V : Type u} {X : SimpleGraph V} (hconn : X.Connected) (hnb : ¬ X.IsBipartite)
    {y₀ : X.NeighborhoodRealization}
    (htors : IsMulTorsion (FundamentalGroup X.NeighborhoodRealization y₀)) :
    (4 : ℕ∞) ≤ X.chromaticNumber := by
  have hpc : PathConnectedSpace X.NeighborhoodRealization :=
    X.pathConnectedSpace_neighborhoodRealization_of_connected_not_isBipartite hconn hnb
  have hneV : Nonempty V := hconn.nonempty
  obtain ⟨v₀⟩ := hneV
  let hdom := X.exists_adj_of_connected_not_isBipartite hconn hnb
  have htors_vx : IsMulTorsion
      (FundamentalGroup X.NeighborhoodRealization (X.neighborhoodVertex hdom v₀)) :=
    isMulTorsion_of_mulEquiv
      (FundamentalGroup.fundamentalGroupMulEquivOfPathConnected
        (X.neighborhoodVertex hdom v₀) y₀) htors
  have htors_even : IsMulTorsion (evenDiscreteFundamentalGroup X v₀) :=
    isMulTorsion_of_mulEquiv
      (evenDiscreteFundamentalGroupMulEquivFundamentalGroup X hconn hnb v₀) htors_vx
  have htors_pi1 : IsMulTorsion (DiscreteFundamentalGroup X v₀) := by
    intro g
    induction g using DiscreteFundamentalGroup.ind with
    | hmk W =>
      have hev : DiscreteFundamentalGroup.mk (W.append W) ∈
          evenDiscreteFundamentalGroup X v₀ := by
        rw [mem_evenDiscreteFundamentalGroup_mk, Walk.length_append]
        exact ⟨W.length, rfl⟩
      obtain ⟨k, hkpos, hkpow⟩ :=
        isOfFinOrder_iff_pow_eq_one.mp (htors_even ⟨DiscreteFundamentalGroup.mk (W.append W), hev⟩)
      rw [isOfFinOrder_iff_pow_eq_one]
      refine ⟨2 * k, by omega, ?_⟩
      have hval : (DiscreteFundamentalGroup.mk (W.append W)) ^ k = 1 :=
        congr_arg Subtype.val hkpow
      rw [DiscreteFundamentalGroup.mk_append, ← sq, ← pow_mul] at hval
      exact hval
  exact chromaticNumber_ge_four_of_isMulTorsion_discreteFundamentalGroup hconn hnb htors_pi1

/-- **Neighborhood-complex `H₁` torsion obstruction**: if `X` is a connected non-bipartite graph and
its first singular homology group `H₁(X.NeighborhoodRealization; ULift.{u} ℤ)` is torsion, then
`(4 : ℕ∞) ≤ X.chromaticNumber` (proved under standard Lean axioms). -/
theorem chromaticNumber_ge_four_of_isAddTorsion_neighborhoodHomologyOne
    {V : Type u} {X : SimpleGraph V} (hconn : X.Connected) (hnb : ¬ X.IsBipartite)
    (htors : IsAddTorsion
      (((AlgebraicTopology.singularHomologyFunctor.{u} (ModuleCat.{u} (ULift.{u} ℤ)) 1).obj
        (ModuleCat.of (ULift.{u} ℤ) (ULift.{u} ℤ))).obj
          (TopCat.of X.NeighborhoodRealization))) :
    (4 : ℕ∞) ≤ X.chromaticNumber := by
  by_contra hlt
  have hle3 : X.chromaticNumber ≤ (3 : ℕ) := Order.le_of_lt_add_one (not_le.mp hlt)
  obtain ⟨C₀⟩ := chromaticNumber_le_iff_colorable.mp hle3
  let c := coloringFinThreeToZModThree C₀
  have hnot2 : ¬ X.IsBipartite := hnb
  rw [isBipartite_iff_forall_walk_even_length] at hnot2
  push Not at hnot2
  obtain ⟨v₀, W, hoddW⟩ := hnot2
  have hodd_wind : Odd (walkWinding c W) := odd_walkWinding_of_odd_length c W hoddW
  have hne0 : walkWinding c W ≠ 0 := by
    obtain ⟨m, hm⟩ := hodd_wind
    omega
  have hpc : PathConnectedSpace X.NeighborhoodRealization :=
    X.pathConnectedSpace_neighborhoodRealization_of_connected_not_isBipartite hconn hnb
  let hdom := X.exists_adj_of_connected_not_isBipartite hconn hnb
  let eEvenFG := evenDiscreteFundamentalGroupMulEquivFundamentalGroup X hconn hnb v₀
  let eAb : Additive (Group.Abelianization (evenDiscreteFundamentalGroup X v₀)) ≃+
      (((AlgebraicTopology.singularHomologyFunctor.{u} (ModuleCat.{u} (ULift.{u} ℤ)) 1).obj
        (ModuleCat.of (ULift.{u} ℤ) (ULift.{u} ℤ))).obj
          (TopCat.of X.NeighborhoodRealization)) :=
    (MulEquiv.toAdditive (MulEquiv.abelianizationCongr eEvenFG)).trans
      (X.abelianizationNeighborhoodFundamentalGroupAddEquivSingularHomologyOne hdom v₀)
  have htors_ab :
      IsAddTorsion (Additive (Group.Abelianization (evenDiscreteFundamentalGroup X v₀))) :=
    isAddTorsion_of_addEquiv eAb htors
  have hevW2 : DiscreteFundamentalGroup.mk (W.append W) ∈ evenDiscreteFundamentalGroup X v₀ := by
    rw [mem_evenDiscreteFundamentalGroup_mk, Walk.length_append]
    exact ⟨W.length, rfl⟩
  let gEven : evenDiscreteFundamentalGroup X v₀ := ⟨DiscreteFundamentalGroup.mk (W.append W), hevW2⟩
  let windEven : evenDiscreteFundamentalGroup X v₀ →* Multiplicative ℤ :=
    (windingHom c v₀).comp (evenDiscreteFundamentalGroup X v₀).subtype
  let windAb : Group.Abelianization (evenDiscreteFundamentalGroup X v₀) →* Multiplicative ℤ :=
    Group.Abelianization.lift windEven
  obtain ⟨k, hkpos, hk0⟩ :=
    isOfFinAddOrder_iff_nsmul_eq_zero.mp
      (htors_ab (Additive.ofMul (Group.Abelianization.of gEven)))
  have hpow : (Group.Abelianization.of gEven) ^ k = 1 := by
    rw [← ofMul_pow, ← ofMul_one] at hk0
    exact Additive.ofMul.injective hk0
  have hwind_pow : (windAb (Group.Abelianization.of gEven)) ^ k = 1 := by
    rw [← map_pow, hpow, map_one]
  have hwind_val : windAb (Group.Abelianization.of gEven) =
      Multiplicative.ofAdd (2 * walkWinding c W) := by
    dsimp only [windAb, windEven, gEven]
    rw [Group.Abelianization.lift_apply_of, MonoidHom.comp_apply, Subgroup.coe_subtype,
      windingHom_mk, walkWinding_append]
    congr 1
    omega
  rw [hwind_val, ← ofAdd_nsmul] at hwind_pow
  have hzero : (k : ℤ) * (2 * walkWinding c W) = 0 := by
    simpa only [nsmul_eq_mul] using Multiplicative.ofAdd.injective hwind_pow
  have : walkWinding c W = 0 := by
    have hk_ne : (k : ℤ) ≠ 0 := by omega
    have h2w : 2 * walkWinding c W = 0 := (mul_eq_zero.mp hzero).resolve_left hk_ne
    omega
  exact hne0 this

/-- **Lovász's neighborhood-connectivity theorem**: if the neighborhood realization
`X.NeighborhoodRealization` of a simple graph `X` is `k`-connected, then
`(k + 3 : ℕ∞) ≤ X.chromaticNumber`. -/
theorem chromaticNumber_ge_of_isNConnected_neighborhoodRealization
    {V : Type u} (X : SimpleGraph V) (k : ℕ)
    (hconn : TopologicalSpace.IsNConnected k X.NeighborhoodRealization) :
    (k + 3 : ℕ∞) ≤ X.chromaticNumber :=
  X.chromaticNumber_ge_of_neighborhoodRealization_isNConnected k hconn

end Papers.arxiv_2410_11028
