module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ted Dobson, Gregory Robson, "On the BCI
   Problem", arXiv:2411.07652, https://arxiv.org/abs/2411.07652. Original paper copyright (c)
   2024 the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/


public import PaperLib.Combinatorics.FailedZeroForcing.Products
public import Mathlib.GroupTheory.QuotientGroup.Basic
public import Papers.arxiv_2411_07652.MorrisStability

/-!
# Sabidussi Twin Quotients, Wreath Automorphism Decomposition, and CI Twin Quotients

This module establishes Sabidussi's twin-quotient and lexicographic wreath automorphism theory
(`[Sabidussi1959]`, `[Sabidussi1964]`, `[DobsonM2009]`) together with Dobson–Morris CI preservation
under maximal twin quotients (`[DobsonM2015a]`) under standard Lean axioms:

1. **Sabidussi's twin subgroup, twin-free quotient, and wreath automorphism decomposition**:
   the maximal twin subgroup `cayleyTwinSubgroup A S`, neighborhood-equivalence and twin-freeness
   characterizations for `Digraph.cayley`, `SimpleGraph.mulCayley`, and `ZMod 2 × A` bipartite
   graphs, unconditional twin-freeness of the quotient by `cayleyTwinSubgroup A S`, coset-fiber
   lexicographic (`lexProd ⊥`) graph isomorphisms (`mulCayleyIsoQuotLexBot`,
   `zmodTwoBipartiteIsoQuotLexBot`), and the exact wreath-product decomposition
   `lexProdBot_aut_decomp` of `Aut(Γ.lexProd (⊥ : SimpleGraph W))` when `Γ` is twin-free.
2. **Dobson–Morris CI-quotient theorem for maximal twin quotients**:
   group-automorphism equivariance `cayleyTwinSubgroup_map_mulAut` and preservation of the Cayley
   isomorphism property under quotienting by the maximal twin subgroup for both Cayley digraphs
   (`ciDigraph_twinQuotient_of_ciDigraph`) and undirected Cayley graphs
   (`ciGraph_twinQuotient_of_ciGraph`).
3. **Intended-domain wreath witness**:
   `zmod_fifteen_wreath_cayley_witness` on `Multiplicative (ZMod 15)` (`C_5 ≀ K̄_3`), exhibiting a
   nontrivial proper twin subgroup of order `3` whose twin-free quotient on `A ⧸ H` is connected
   and stable by Morris's theorem.

## Main declarations

* `Papers.«arxiv-2411.07652».cayleyTwinSubgroup`,
  `Papers.«arxiv-2411.07652».sameNeighbor_cayley_iff_mem_cayleyTwinSubgroup`,
  `Papers.«arxiv-2411.07652».isTwinFree_cayley_iff_cayleyTwinSubgroup_eq_bot`,
  `Papers.«arxiv-2411.07652».isTwinFree_mulCayley_iff_cayleyTwinSubgroup_eq_bot`,
  `Papers.«arxiv-2411.07652».isTwinFree_zmodTwoBipartite_iff`,
  `Papers.«arxiv-2411.07652».cayleyTwinSubgroup_quotient_eq_bot`,
  `Papers.«arxiv-2411.07652».cosetProdEquiv`,
  `Papers.«arxiv-2411.07652».mulCayleyIsoQuotLexBot`,
  `Papers.«arxiv-2411.07652».zmodTwoBipartiteIsoQuotLexBot`,
  `Papers.«arxiv-2411.07652».lexWreathAut`,
  `Papers.«arxiv-2411.07652».lexProdBot_aut_decomp`:
  Sabidussi twin subgroup, twin-free quotient, and wreath automorphism decomposition.
* `Papers.«arxiv-2411.07652».cayleyTwinSubgroup_map_mulAut`,
  `Papers.«arxiv-2411.07652».ciDigraph_twinQuotient_of_ciDigraph`,
  `Papers.«arxiv-2411.07652».ciGraph_twinQuotient_of_ciGraph`:
  Dobson–Morris CI preservation under maximal twin quotients.
* `Papers.«arxiv-2411.07652».zmod_fifteen_wreath_cayley_witness`:
  concrete `3`-fold wreath Cayley witness on `Multiplicative (ZMod 15)`.

## Source correspondence

* `main.tex` (arXiv:2411.07652v1):
  * Section 4, Case 2 (`\label{automorphism main result}`(2), `\label{action unfaithful 1}`,
    `\label{action unfaithful 3}`): `cayleyTwinSubgroup`, `cayleyTwinSubgroup_quotient_eq_bot`,
    `zmodTwoBipartiteIsoQuotLexBot`, `lexWreathAut`, `lexProdBot_aut_decomp`.
  * Section 5, Corollary 5.10 (L1290–1307, `[DobsonM2015a]`):
    `ciDigraph_twinQuotient_of_ciDigraph`, `ciGraph_twinQuotient_of_ciGraph`.

## Formalization notes

None in this module.
-/

@[expose] public section

namespace Papers.arxiv_2411_07652

open scoped Pointwise

/-! ### 1. Sabidussi Twin Subgroup, Twin-Free Quotient, and Wreath Decomposition -/

section SabidussiTwinWreath
private lemma zmod_two_eq_zero_or_one (i : ZMod 2) : i = 0 ∨ i = 1 := by revert i; decide

/-- The Sabidussi twin subgroup of `S : Set A` in an abelian group `A`: the subgroup of elements
`h : A` satisfying `x * h ∈ S ↔ x ∈ S` for all `x : A`. -/
def cayleyTwinSubgroup (A : Type*) [CommGroup A] (S : Set A) : Subgroup A where
  carrier := {h : A | ∀ x : A, x * h ∈ S ↔ x ∈ S}
  one_mem' x := by simp
  mul_mem' {a b} ha hb x := by rw [← mul_assoc, hb, ha]
  inv_mem' {a} ha x := by rw [← ha (x * a⁻¹), inv_mul_cancel_right]

/-- Definitional unfolding of `cayleyTwinSubgroup`. -/
lemma cayleyTwinSubgroup_def (A : Type*) [CommGroup A] (S : Set A) :
    (cayleyTwinSubgroup A S : Set A) = {h : A | ∀ x : A, x * h ∈ S ↔ x ∈ S} := rfl

/-- Membership characterization for `cayleyTwinSubgroup`. -/
@[simp, grind =] theorem mem_cayleyTwinSubgroup_iff {A : Type*} [CommGroup A] {S : Set A} {h : A} :
    h ∈ cayleyTwinSubgroup A S ↔ ∀ x : A, x * h ∈ S ↔ x ∈ S := Iff.rfl

/-- Out-neighborhood equivalence in `Digraph.cayley A S` is governed by `cayleyTwinSubgroup A S`. -/
theorem sameOutNeighbor_cayley_iff_mem_cayleyTwinSubgroup {A : Type*} [CommGroup A]
    (S : Set A) (u v : A) :
    (Digraph.cayley A S).SameOutNeighbor u v ↔ u⁻¹ * v ∈ cayleyTwinSubgroup A S := by
  rw [Digraph.sameOutNeighbor_iff, mem_cayleyTwinSubgroup_iff]
  simp only [Digraph.cayley_adj]
  have heq : ∀ y : A, v⁻¹ * (u * y) = y * (u⁻¹ * v)⁻¹ := fun y ↦
    calc v⁻¹ * (u * y) = (v⁻¹ * u) * y := (mul_assoc _ _ _).symm
      _ = y * (v⁻¹ * u) := mul_comm _ _
      _ = y * (u⁻¹ * v)⁻¹ := by rw [mul_inv_rev, inv_inv]
  constructor
  · intro h x
    have hinv := (cayleyTwinSubgroup A S).inv_mem (x := (u⁻¹ * v)⁻¹) (fun y ↦ by
      have hy := h (u * y)
      rw [inv_mul_cancel_left, heq y] at hy
      exact hy.symm)
    rw [inv_inv] at hinv
    exact hinv x
  · intro h w
    have hw := h (v⁻¹ * w)
    have h2 : v⁻¹ * w * (u⁻¹ * v) = u⁻¹ * w := by
      rw [mul_comm (v⁻¹ * w), ← mul_assoc, mul_inv_cancel_right]
    rwa [h2] at hw

/-- In-neighborhood equivalence in `Digraph.cayley A S` is governed by `cayleyTwinSubgroup A S`. -/
theorem sameInNeighbor_cayley_iff_mem_cayleyTwinSubgroup {A : Type*} [CommGroup A]
    (S : Set A) (u v : A) :
    (Digraph.cayley A S).SameInNeighbor u v ↔ u⁻¹ * v ∈ cayleyTwinSubgroup A S := by
  rw [Digraph.sameInNeighbor_iff, mem_cayleyTwinSubgroup_iff]
  simp only [Digraph.cayley_adj]
  have heq1 : ∀ y : A, (v * y⁻¹)⁻¹ * u = y * (u⁻¹ * v)⁻¹ := fun y ↦ by
    rw [mul_inv_rev, inv_inv, mul_inv_rev, inv_inv, mul_assoc]
  have heq2 : ∀ y : A, (v * y⁻¹)⁻¹ * v = y := fun y ↦ by
    rw [mul_inv_rev, inv_inv, mul_assoc, inv_mul_cancel, mul_one]
  constructor
  · intro h x
    have hinv := (cayleyTwinSubgroup A S).inv_mem (x := (u⁻¹ * v)⁻¹) (fun y ↦ by
      have hy := h (v * y⁻¹)
      rwa [heq1 y, heq2 y] at hy)
    rw [inv_inv] at hinv
    exact hinv x
  · intro h w
    have hw := (h (w⁻¹ * u)).symm
    have h2 : w⁻¹ * u * (u⁻¹ * v) = w⁻¹ * v := by rw [mul_assoc, mul_inv_cancel_left]
    rwa [h2] at hw

/-- Full neighborhood equivalence (`Digraph.SameNeighbor`) in `Digraph.cayley A S` is equivalent to
`u⁻¹ * v ∈ cayleyTwinSubgroup A S`. -/
theorem sameNeighbor_cayley_iff_mem_cayleyTwinSubgroup {A : Type*} [CommGroup A]
    (S : Set A) (u v : A) :
    (Digraph.cayley A S).SameNeighbor u v ↔ u⁻¹ * v ∈ cayleyTwinSubgroup A S := by
  rw [Digraph.sameNeighbor_iff, sameOutNeighbor_cayley_iff_mem_cayleyTwinSubgroup,
    sameInNeighbor_cayley_iff_mem_cayleyTwinSubgroup, and_self]

/-- `Digraph.cayley A S` is twin-free if and only if `cayleyTwinSubgroup A S = ⊥`. -/
theorem isTwinFree_cayley_iff_cayleyTwinSubgroup_eq_bot {A : Type*} [CommGroup A] (S : Set A) :
    (Digraph.cayley A S).IsTwinFree ↔ cayleyTwinSubgroup A S = ⊥ := by
  rw [Digraph.isTwinFree_iff_sameNeighbor_eq, Subgroup.eq_bot_iff_forall]
  exact ⟨fun htf h hh ↦ (htf ((sameNeighbor_cayley_iff_mem_cayleyTwinSubgroup S 1 h).mpr
      (by simpa using hh))).symm,
    fun hbot _ _ huv ↦ inv_mul_eq_one.mp
      (hbot _ ((sameNeighbor_cayley_iff_mem_cayleyTwinSubgroup S _ _).mp huv))⟩

/-- Equal neighborhoods in `SimpleGraph.mulCayley S` are governed by
`cayleyTwinSubgroup A (mulCayleySymmSet A S)`. -/
theorem neighborSet_mulCayley_eq_iff_mem_cayleyTwinSubgroup {A : Type*} [CommGroup A]
    (S : Set A) (u v : A) :
    (SimpleGraph.mulCayley S).neighborSet u = (SimpleGraph.mulCayley S).neighborSet v ↔
      u⁻¹ * v ∈ cayleyTwinSubgroup A (mulCayleySymmSet A S) := by
  rw [← sameOutNeighbor_cayley_iff_mem_cayleyTwinSubgroup, Digraph.sameOutNeighbor_iff, Set.ext_iff]
  simp only [SimpleGraph.mem_neighborSet, mulCayley_adj_iff_mem_mulCayleySymmSet,
    Digraph.cayley_adj]

/-- `SimpleGraph.mulCayley S` is twin-free if and only if
`cayleyTwinSubgroup A (mulCayleySymmSet A S) = ⊥`. -/
theorem isTwinFree_mulCayley_iff_cayleyTwinSubgroup_symm_eq_bot {A : Type*} [CommGroup A]
    (S : Set A) :
    (SimpleGraph.mulCayley S).IsTwinFree ↔
      cayleyTwinSubgroup A (mulCayleySymmSet A S) = ⊥ := by
  rw [SimpleGraph.isTwinFree_iff, Subgroup.eq_bot_iff_forall]
  exact ⟨fun htf h hh ↦ (htf ((neighborSet_mulCayley_eq_iff_mem_cayleyTwinSubgroup S 1 h).mpr
      (by simpa using hh))).symm,
    fun hbot _ _ huv ↦ inv_mul_eq_one.mp
      (hbot _ ((neighborSet_mulCayley_eq_iff_mem_cayleyTwinSubgroup S _ _).mp huv))⟩

/-- When `1 ∉ S` and `S⁻¹ = S`, `SimpleGraph.mulCayley S` is twin-free if and only if
`cayleyTwinSubgroup A S = ⊥`. -/
theorem isTwinFree_mulCayley_iff_cayleyTwinSubgroup_eq_bot {A : Type*} [CommGroup A] {S : Set A}
    (h1 : (1 : A) ∉ S) (hinv : S⁻¹ = S) :
    (SimpleGraph.mulCayley S).IsTwinFree ↔ cayleyTwinSubgroup A S = ⊥ := by
  rw [isTwinFree_mulCayley_iff_cayleyTwinSubgroup_symm_eq_bot, mulCayleySymmSet_eq_self h1 hinv]

/-- In any `ZMod 2 × A` bipartite graph `B` with cross-edges `B.Adj (0, x) (1, y) ↔ x⁻¹ * y ∈ S`,
`(0, u)` and `(0, v)` have equal neighborhoods if and only if `u⁻¹ * v ∈ cayleyTwinSubgroup A S`.
-/
theorem neighborSet_zmodTwo_zero_eq_iff {A : Type*} [CommGroup A] {S : Set A}
    (B : SimpleGraph (ZMod 2 × A))
    (h01 : ∀ x y : A, B.Adj (0, x) (1, y) ↔ x⁻¹ * y ∈ S)
    (hsame : ∀ (i : ZMod 2) (x y : A), ¬ B.Adj (i, x) (i, y)) (u v : A) :
    B.neighborSet (0, u) = B.neighborSet (0, v) ↔ u⁻¹ * v ∈ cayleyTwinSubgroup A S := by
  rw [← sameOutNeighbor_cayley_iff_mem_cayleyTwinSubgroup, Digraph.sameOutNeighbor_iff, Set.ext_iff]
  constructor
  · intro h w
    simpa [SimpleGraph.mem_neighborSet, h01, Digraph.cayley_adj] using h (1, w)
  · rintro h ⟨j, w⟩
    rcases zmod_two_eq_zero_or_one j with rfl | rfl
    · simp only [SimpleGraph.mem_neighborSet]
      exact ⟨fun h1 ↦ (hsame 0 u w h1).elim, fun h1 ↦ (hsame 0 v w h1).elim⟩
    · simp only [SimpleGraph.mem_neighborSet, h01]
      exact h w

/-- In any `ZMod 2 × A` bipartite graph `B` with cross-edges `B.Adj (0, x) (1, y) ↔ x⁻¹ * y ∈ S`,
`(1, u)` and `(1, v)` have equal neighborhoods if and only if `u⁻¹ * v ∈ cayleyTwinSubgroup A S`.
-/
theorem neighborSet_zmodTwo_one_eq_iff {A : Type*} [CommGroup A] {S : Set A}
    (B : SimpleGraph (ZMod 2 × A))
    (h01 : ∀ x y : A, B.Adj (0, x) (1, y) ↔ x⁻¹ * y ∈ S)
    (hsame : ∀ (i : ZMod 2) (x y : A), ¬ B.Adj (i, x) (i, y)) (u v : A) :
    B.neighborSet (1, u) = B.neighborSet (1, v) ↔ u⁻¹ * v ∈ cayleyTwinSubgroup A S := by
  rw [← sameInNeighbor_cayley_iff_mem_cayleyTwinSubgroup, Digraph.sameInNeighbor_iff, Set.ext_iff]
  constructor
  · intro h w
    simpa [SimpleGraph.mem_neighborSet, B.adj_comm, h01, Digraph.cayley_adj] using h (0, w)
  · rintro h ⟨j, w⟩
    rcases zmod_two_eq_zero_or_one j with rfl | rfl
    · simp only [SimpleGraph.mem_neighborSet, B.adj_comm, h01]
      exact h w
    · simp only [SimpleGraph.mem_neighborSet]
      exact ⟨fun h1 ↦ (hsame 1 u w h1).elim, fun h1 ↦ (hsame 1 v w h1).elim⟩

/-- For nonempty `S : Set A`, any `ZMod 2 × A` bipartite graph `B` with cross-edges
`B.Adj (0, x) (1, y) ↔ x⁻¹ * y ∈ S` is twin-free if and only if `cayleyTwinSubgroup A S = ⊥`. -/
theorem isTwinFree_zmodTwoBipartite_iff {A : Type*} [CommGroup A] {S : Set A} (hS : S.Nonempty)
    (B : SimpleGraph (ZMod 2 × A))
    (h01 : ∀ x y : A, B.Adj (0, x) (1, y) ↔ x⁻¹ * y ∈ S)
    (hsame : ∀ (i : ZMod 2) (x y : A), ¬ B.Adj (i, x) (i, y)) :
    B.IsTwinFree ↔ cayleyTwinSubgroup A S = ⊥ := by
  rw [SimpleGraph.isTwinFree_iff, Subgroup.eq_bot_iff_forall]
  constructor
  · intro htf h hh
    have heq := (neighborSet_zmodTwo_zero_eq_iff B h01 hsame 1 h).mpr (by simpa using hh)
    exact (congrArg Prod.snd (htf heq)).symm
  · intro hbot ⟨i, u⟩ ⟨j, v⟩ huv
    obtain ⟨s₀, hs₀⟩ := hS
    rcases zmod_two_eq_zero_or_one i with rfl | rfl <;>
      rcases zmod_two_eq_zero_or_one j with rfl | rfl
    · exact Prod.ext rfl (inv_mul_eq_one.mp
        (hbot _ ((neighborSet_zmodTwo_zero_eq_iff B h01 hsame u v).mp huv)))
    · exfalso
      have hw : (1, u * s₀) ∈ B.neighborSet (0, u) := by
        rw [SimpleGraph.mem_neighborSet, h01, inv_mul_cancel_left]; exact hs₀
      rw [huv, SimpleGraph.mem_neighborSet] at hw
      exact hsame 1 v (u * s₀) hw
    · exfalso
      have hw : (1, v * s₀) ∈ B.neighborSet (0, v) := by
        rw [SimpleGraph.mem_neighborSet, h01, inv_mul_cancel_left]; exact hs₀
      rw [← huv, SimpleGraph.mem_neighborSet] at hw
      exact hsame 1 u (v * s₀) hw
    · exact Prod.ext rfl (inv_mul_eq_one.mp
        (hbot _ ((neighborSet_zmodTwo_one_eq_iff B h01 hsame u v).mp huv)))

/-- Coset-saturation characterization of `H ≤ cayleyTwinSubgroup A S`: `S` is saturated under `H`
(`QuotientGroup.mk' H ⁻¹' (QuotientGroup.mk' H '' S) = S`) if and only if
`H ≤ cayleyTwinSubgroup A S`. -/
theorem subgroup_le_cayleyTwinSubgroup_iff_preimage_image {A : Type*} [CommGroup A]
    (S : Set A) (H : Subgroup A) :
    H ≤ cayleyTwinSubgroup A S ↔
      QuotientGroup.mk' H ⁻¹' (QuotientGroup.mk' H '' S) = S := by
  constructor
  · intro hle
    ext x
    simp only [Set.mem_preimage, Set.mem_image, QuotientGroup.mk'_apply, QuotientGroup.eq]
    refine ⟨fun ⟨s, hs, hxs⟩ ↦ ?_, fun hx ↦ ⟨x, hx, by simp⟩⟩
    have hmem : s⁻¹ * x ∈ cayleyTwinSubgroup A S := hle hxs
    have hprod := (hmem s).mpr hs
    rwa [mul_inv_cancel_left] at hprod
  · intro hsat h hh x
    have hx : QuotientGroup.mk' H (x * h) = QuotientGroup.mk' H x := by
      rw [map_mul, QuotientGroup.mk'_apply H h, (QuotientGroup.eq_one_iff h).mpr hh, mul_one]
    have h1 := Set.ext_iff.mp hsat (x * h)
    have h2 := Set.ext_iff.mp hsat x
    simp only [Set.mem_preimage, hx] at h1 h2
    exact h1.symm.trans h2

/-- Exact pullback formula for `cayleyTwinSubgroup` along a quotient by
`H ≤ cayleyTwinSubgroup A S`. -/
theorem comap_cayleyTwinSubgroup_quotient {A : Type*} [CommGroup A] {S : Set A} {H : Subgroup A}
    (hle : H ≤ cayleyTwinSubgroup A S) :
    (cayleyTwinSubgroup (A ⧸ H) (QuotientGroup.mk' H '' S)).comap (QuotientGroup.mk' H) =
      cayleyTwinSubgroup A S := by
  have hsat := (subgroup_le_cayleyTwinSubgroup_iff_preimage_image S H).mp hle
  have hmem_iff : ∀ z : A, QuotientGroup.mk' H z ∈ QuotientGroup.mk' H '' S ↔ z ∈ S :=
    fun z ↦ Set.ext_iff.mp hsat z
  ext a
  simp only [Subgroup.mem_comap, mem_cayleyTwinSubgroup_iff]
  constructor
  · intro ha x
    have hx := ha (QuotientGroup.mk' H x)
    rwa [← map_mul, hmem_iff, hmem_iff] at hx
  · intro ha q
    obtain ⟨x, rfl⟩ := QuotientGroup.mk'_surjective H q
    rw [← map_mul, hmem_iff, hmem_iff]
    exact ha x

/-- Quotienting `A` by `H := cayleyTwinSubgroup A S` kills all twins:
`cayleyTwinSubgroup (A ⧸ H) (QuotientGroup.mk' H '' S) = ⊥`. -/
theorem cayleyTwinSubgroup_quotient_eq_bot (A : Type*) [CommGroup A] (S : Set A) :
    cayleyTwinSubgroup (A ⧸ cayleyTwinSubgroup A S)
      (QuotientGroup.mk' (cayleyTwinSubgroup A S) '' S) = ⊥ := by
  rw [Subgroup.eq_bot_iff_forall]
  intro q hq
  obtain ⟨a, rfl⟩ := QuotientGroup.mk'_surjective (cayleyTwinSubgroup A S) q
  have ha : a ∈ cayleyTwinSubgroup A S := by
    rw [← comap_cayleyTwinSubgroup_quotient (le_refl (cayleyTwinSubgroup A S))]
    exact hq
  exact (QuotientGroup.eq_one_iff a).mpr ha

/-- The quotient Cayley digraph on `A ⧸ cayleyTwinSubgroup A S` is unconditionally twin-free. -/
theorem isTwinFree_cayley_quotient_cayleyTwinSubgroup (A : Type*) [CommGroup A] (S : Set A) :
    (Digraph.cayley (A ⧸ cayleyTwinSubgroup A S)
      (QuotientGroup.mk' (cayleyTwinSubgroup A S) '' S)).IsTwinFree :=
  (isTwinFree_cayley_iff_cayleyTwinSubgroup_eq_bot _).mpr
    (cayleyTwinSubgroup_quotient_eq_bot A S)

/-- If `H ≤ cayleyTwinSubgroup A S` and `1 ∉ S`, then `1 ∉ QuotientGroup.mk' H '' S`. -/
theorem one_notMem_image_of_le_cayleyTwinSubgroup {A : Type*} [CommGroup A] {S : Set A}
    {H : Subgroup A} (hle : H ≤ cayleyTwinSubgroup A S) (h1 : (1 : A) ∉ S) :
    (1 : A ⧸ H) ∉ QuotientGroup.mk' H '' S := by
  have hsat := (subgroup_le_cayleyTwinSubgroup_iff_preimage_image S H).mp hle
  intro hm
  have : (1 : A) ∈ QuotientGroup.mk' H ⁻¹' (QuotientGroup.mk' H '' S) := by
    simpa only [Set.mem_preimage, map_one] using hm
  rw [hsat] at this
  exact h1 this

/-- If `S⁻¹ = S`, then `(QuotientGroup.mk' H '' S)⁻¹ = QuotientGroup.mk' H '' S`. -/
theorem inv_image_quotientGroup_of_inv_eq_self {A : Type*} [CommGroup A] {S : Set A}
    (H : Subgroup A) (hinv : S⁻¹ = S) :
    (QuotientGroup.mk' H '' S)⁻¹ = QuotientGroup.mk' H '' S := by
  ext q
  simp only [Set.mem_inv, Set.mem_image]
  exact ⟨fun ⟨s, hs, hsq⟩ ↦ ⟨s⁻¹, by rw [← hinv, Set.mem_inv, inv_inv]; exact hs,
      by rw [map_inv, hsq, inv_inv]⟩,
    fun ⟨s, hs, hsq⟩ ↦ ⟨s⁻¹, by rw [← hinv, Set.mem_inv, inv_inv]; exact hs,
      by rw [map_inv, hsq]⟩⟩

/-- When `1 ∉ S` and `S⁻¹ = S`, the quotient Cayley graph `SimpleGraph.mulCayley (π '' S)` on
`A ⧸ cayleyTwinSubgroup A S` is twin-free. -/
theorem isTwinFree_mulCayley_quotient_cayleyTwinSubgroup {A : Type*} [CommGroup A] {S : Set A}
    (h1 : (1 : A) ∉ S) (hinv : S⁻¹ = S) :
    (SimpleGraph.mulCayley
      (QuotientGroup.mk' (cayleyTwinSubgroup A S) '' S)).IsTwinFree :=
  (isTwinFree_mulCayley_iff_cayleyTwinSubgroup_eq_bot
    (one_notMem_image_of_le_cayleyTwinSubgroup (le_refl _) h1)
    (inv_image_quotientGroup_of_inv_eq_self _ hinv)).mpr
    (cayleyTwinSubgroup_quotient_eq_bot A S)

/-- Coset-fiber equivalence `G ≃ (G ⧸ H) × H` for any subgroup `H : Subgroup G`, projecting in its
first coordinate to `QuotientGroup.mk`. -/
noncomputable def cosetProdEquiv {G : Type*} [Group G] (H : Subgroup G) :
    G ≃ (G ⧸ H) × H where
  toFun g :=
    (QuotientGroup.mk g,
      ⟨(Quotient.out (QuotientGroup.mk (s := H) g))⁻¹ * g,
        QuotientGroup.eq.mp (Quotient.out_eq (QuotientGroup.mk (s := H) g))⟩)
  invFun p := Quotient.out p.1 * p.2.1
  left_inv g := mul_inv_cancel_left _ g
  right_inv := fun ⟨q, h⟩ ↦ by
    have hq : QuotientGroup.mk (s := H) (Quotient.out q * h.1) = q := by
      have hrel : (Quotient.out q * h.1)⁻¹ * Quotient.out q ∈ H := by
        rw [mul_inv_rev, mul_assoc, inv_mul_cancel, mul_one]
        exact Subgroup.inv_mem H h.2
      exact (QuotientGroup.eq.mpr hrel).trans (Quotient.out_eq q)
    refine Prod.ext hq (Subtype.ext ?_)
    dsimp only
    rw [hq, inv_mul_cancel_left]

/-- The first coordinate of `cosetProdEquiv H g` is the coset `QuotientGroup.mk g`. -/
@[simp, grind =] theorem cosetProdEquiv_fst {G : Type*} [Group G] (H : Subgroup G) (g : G) :
    (cosetProdEquiv H g).1 = QuotientGroup.mk g := rfl

/-- When `1 ∉ S`, `S⁻¹ = S`, and `H ≤ cayleyTwinSubgroup A S`, `SimpleGraph.mulCayley S` is
canonically isomorphic via `cosetProdEquiv H` to the lexicographic wreath product
`(SimpleGraph.mulCayley (QuotientGroup.mk' H '' S)).lexProd (⊥ : SimpleGraph H)`. -/
noncomputable def mulCayleyIsoQuotLexBot {A : Type*} [CommGroup A] {S : Set A} {H : Subgroup A}
    (h1 : (1 : A) ∉ S) (hinv : S⁻¹ = S) (hle : H ≤ cayleyTwinSubgroup A S) :
    SimpleGraph.mulCayley S ≃g
      (SimpleGraph.mulCayley (QuotientGroup.mk' H '' S)).lexProd (⊥ : SimpleGraph H) where
  toEquiv := cosetProdEquiv H
  map_rel_iff' {x y} := by
    have hsat := (subgroup_le_cayleyTwinSubgroup_iff_preimage_image S H).mp hle
    have h1Q := one_notMem_image_of_le_cayleyTwinSubgroup hle h1
    have hinvQ := inv_image_quotientGroup_of_inv_eq_self H hinv
    rw [SimpleGraph.lexProd_adj]
    simp only [SimpleGraph.bot_adj, and_false, or_false, cosetProdEquiv_fst,
      mulCayley_adj_of_loopless_symm h1Q hinvQ, mulCayley_adj_of_loopless_symm h1 hinv]
    change (QuotientGroup.mk' H x)⁻¹ * QuotientGroup.mk' H y ∈ QuotientGroup.mk' H '' S ↔
      x⁻¹ * y ∈ S
    rw [← map_inv, ← map_mul]
    exact Set.ext_iff.mp hsat (x⁻¹ * y)

/-- When `H ≤ cayleyTwinSubgroup A S`, any `ZMod 2 × A` bipartite graph `B` with connection set
`S` is canonically isomorphic to the lexicographic wreath product
`Bq.lexProd (⊥ : SimpleGraph H)` of the quotient `ZMod 2 × (A ⧸ H)` bipartite graph `Bq` with
connection set `QuotientGroup.mk' H '' S`. -/
noncomputable def zmodTwoBipartiteIsoQuotLexBot {A : Type*} [CommGroup A] {S : Set A}
    {H : Subgroup A} (hle : H ≤ cayleyTwinSubgroup A S)
    (B : SimpleGraph (ZMod 2 × A))
    (h01 : ∀ x y : A, B.Adj (0, x) (1, y) ↔ x⁻¹ * y ∈ S)
    (hsame : ∀ (i : ZMod 2) (x y : A), ¬ B.Adj (i, x) (i, y))
    (Bq : SimpleGraph (ZMod 2 × (A ⧸ H)))
    (hq01 : ∀ q r : A ⧸ H, Bq.Adj (0, q) (1, r) ↔ q⁻¹ * r ∈ QuotientGroup.mk' H '' S)
    (hqsame : ∀ (i : ZMod 2) (q r : A ⧸ H), ¬ Bq.Adj (i, q) (i, r)) :
    B ≃g Bq.lexProd (⊥ : SimpleGraph H) where
  toEquiv :=
    { toFun := fun p ↦ ((p.1, (cosetProdEquiv H p.2).1), (cosetProdEquiv H p.2).2)
      invFun := fun q ↦ (q.1.1, (cosetProdEquiv H).symm (q.1.2, q.2))
      left_inv := fun ⟨i, a⟩ ↦ by
        exact Prod.ext rfl ((cosetProdEquiv H).symm_apply_apply a)
      right_inv := fun ⟨⟨i, q⟩, h⟩ ↦ by simp }
  map_rel_iff' := by
    rintro ⟨i, x⟩ ⟨j, y⟩
    have hsat := (subgroup_le_cayleyTwinSubgroup_iff_preimage_image S H).mp hle
    rw [SimpleGraph.lexProd_adj]
    simp only [Equiv.coe_fn_mk, SimpleGraph.bot_adj, and_false, or_false, cosetProdEquiv_fst]
    rcases zmod_two_eq_zero_or_one i with rfl | rfl <;>
      rcases zmod_two_eq_zero_or_one j with rfl | rfl
    · exact ⟨fun h ↦ (hqsame 0 _ _ h).elim, fun h ↦ (hsame 0 x y h).elim⟩
    · change Bq.Adj (0, QuotientGroup.mk' H x) (1, QuotientGroup.mk' H y) ↔ B.Adj (0, x) (1, y)
      rw [hq01, h01, ← map_inv, ← map_mul]
      exact Set.ext_iff.mp hsat (x⁻¹ * y)
    · change Bq.Adj (1, QuotientGroup.mk' H x) (0, QuotientGroup.mk' H y) ↔ B.Adj (1, x) (0, y)
      rw [Bq.adj_comm, B.adj_comm, hq01, h01, ← map_inv, ← map_mul]
      exact Set.ext_iff.mp hsat (y⁻¹ * x)
    · exact ⟨fun h ↦ (hqsame 1 _ _ h).elim, fun h ↦ (hsame 1 x y h).elim⟩

/-- Wreath-product graph automorphism `(u, w) ↦ (σ u, τ u w)` of `Γ.lexProd (⊥ : SimpleGraph W)`
associated to a base automorphism `σ : Γ ≃g Γ` and a fiber-permutation family
`τ : V → Equiv.Perm W`. -/
def lexWreathAut {V W : Type*} {Γ : SimpleGraph V} (σ : Γ ≃g Γ) (τ : V → Equiv.Perm W) :
    Γ.lexProd (⊥ : SimpleGraph W) ≃g Γ.lexProd (⊥ : SimpleGraph W) where
  toEquiv :=
    { toFun := fun p ↦ (σ p.1, τ p.1 p.2)
      invFun := fun q ↦ (σ.symm q.1, (τ (σ.symm q.1)).symm q.2)
      left_inv := fun ⟨u, w⟩ ↦ by simp
      right_inv := fun ⟨u, w⟩ ↦ by simp }
  map_rel_iff' := by
    rintro ⟨u₁, w₁⟩ ⟨u₂, w₂⟩
    simp [SimpleGraph.lexProd_adj, σ.map_rel_iff]

/-- Definitional evaluation of `lexWreathAut`. -/
@[simp, grind =] theorem lexWreathAut_apply {V W : Type*} {Γ : SimpleGraph V} (σ : Γ ≃g Γ)
    (τ : V → Equiv.Perm W) (p : V × W) :
    lexWreathAut σ τ p = (σ p.1, τ p.1 p.2) := rfl

/-- Composition (multiplication) law for wreath automorphisms `lexWreathAut`. -/
@[simp] theorem lexWreathAut_mul {V W : Type*} {Γ : SimpleGraph V}
    (σ₁ σ₂ : Γ ≃g Γ) (τ₁ τ₂ : V → Equiv.Perm W) :
    lexWreathAut σ₁ τ₁ * lexWreathAut σ₂ τ₂ =
      lexWreathAut (σ₁ * σ₂) (fun u ↦ τ₁ (σ₂ u) * τ₂ u) := by
  ext ⟨u, w⟩ <;> rfl

/-- In `Γ.lexProd (⊥ : SimpleGraph W)` with `[Nonempty W]` and `Γ.IsTwinFree`, two vertices have
the same open neighborhood if and only if they share the same first coordinate. -/
theorem neighborSet_lexProdBot_eq_iff {V W : Type*} [Nonempty W] {Γ : SimpleGraph V}
    (htf : Γ.IsTwinFree) (p q : V × W) :
    (Γ.lexProd (⊥ : SimpleGraph W)).neighborSet p =
        (Γ.lexProd (⊥ : SimpleGraph W)).neighborSet q ↔
      p.1 = q.1 := by
  obtain ⟨w₀⟩ := ‹Nonempty W›
  refine ⟨fun h ↦ htf (Set.ext fun z ↦ ?_), fun h ↦ ?_⟩
  · simpa [SimpleGraph.mem_neighborSet, SimpleGraph.lexProd_adj] using Set.ext_iff.mp h (z, w₀)
  · ext ⟨z, w⟩
    simp [SimpleGraph.mem_neighborSet, SimpleGraph.lexProd_adj, h]

/-- **Sabidussi's Wreath Automorphism Decomposition**: if `Γ : SimpleGraph V` is twin-free and `W`
is nonempty, then every automorphism `Φ` of `Γ.lexProd (⊥ : SimpleGraph W)` decomposes uniquely as
`Φ = lexWreathAut σ τ` for a base automorphism `σ : Γ ≃g Γ` and a family `τ : V → Equiv.Perm W`. -/
theorem lexProdBot_aut_decomp {V W : Type*} [Nonempty W] {Γ : SimpleGraph V}
    (htf : Γ.IsTwinFree)
    (Φ : Γ.lexProd (⊥ : SimpleGraph W) ≃g Γ.lexProd (⊥ : SimpleGraph W)) :
    ∃! p : (Γ ≃g Γ) × (V → Equiv.Perm W), Φ = lexWreathAut p.1 p.2 := by
  obtain ⟨w₀⟩ := ‹Nonempty W›
  let L := Γ.lexProd (⊥ : SimpleGraph W)
  have hfst_const : ∀ (Ψ : L ≃g L) (u : V) (w : W), (Ψ (u, w)).1 = (Ψ (u, w₀)).1 :=
    fun Ψ u w ↦ by
      have hsame : L.neighborSet (u, w) = L.neighborSet (u, w₀) :=
        (neighborSet_lexProdBot_eq_iff htf (u, w) (u, w₀)).mpr rfl
      have himg : L.neighborSet (Ψ (u, w)) = L.neighborSet (Ψ (u, w₀)) := by
        ext z
        have hz := Set.ext_iff.mp hsame (Ψ.symm z)
        rw [SimpleGraph.mem_neighborSet, SimpleGraph.mem_neighborSet] at hz ⊢
        have h1 : L.Adj (Ψ (u, w)) z ↔ L.Adj (u, w) (Ψ.symm z) := by
          conv_lhs => rw [← Ψ.apply_symm_apply z]
          exact Ψ.map_rel_iff
        have h2 : L.Adj (Ψ (u, w₀)) z ↔ L.Adj (u, w₀) (Ψ.symm z) := by
          conv_lhs => rw [← Ψ.apply_symm_apply z]
          exact Ψ.map_rel_iff
        exact h1.trans (hz.trans h2.symm)
      exact (neighborSet_lexProdBot_eq_iff htf _ _).mp himg
  let σ : Γ ≃g Γ :=
    { toFun := fun u ↦ (Φ (u, w₀)).1
      invFun := fun u ↦ (Φ.symm (u, w₀)).1
      left_inv := fun u ↦ by
        dsimp only
        have h1 := hfst_const Φ.symm (Φ (u, w₀)).1 (Φ (u, w₀)).2
        have h2 : ((Φ (u, w₀)).1, (Φ (u, w₀)).2) = Φ (u, w₀) := Prod.mk.eta
        rw [← h1, h2, Φ.symm_apply_apply]
      right_inv := fun u ↦ by
        dsimp only
        have h1 := hfst_const Φ (Φ.symm (u, w₀)).1 (Φ.symm (u, w₀)).2
        have h2 : ((Φ.symm (u, w₀)).1, (Φ.symm (u, w₀)).2) = Φ.symm (u, w₀) := Prod.mk.eta
        rw [← h1, h2, Φ.apply_symm_apply]
      map_rel_iff' := fun {u₁ u₂} ↦ by
        simpa [L, SimpleGraph.lexProd_adj] using Φ.map_rel_iff (a := (u₁, w₀)) (b := (u₂, w₀)) }
  let τ : V → Equiv.Perm W := fun u ↦
    { toFun := fun w ↦ (Φ (u, w)).2
      invFun := fun w' ↦ (Φ.symm (σ u, w')).2
      left_inv := fun w ↦ by
        dsimp only
        have h1 : (σ u, (Φ (u, w)).2) = Φ (u, w) := Prod.ext (hfst_const Φ u w).symm rfl
        rw [h1, Φ.symm_apply_apply]
      right_inv := fun w' ↦ by
        dsimp only
        have h1 : (u, (Φ.symm (σ u, w')).2) = Φ.symm (σ u, w') := by
          refine Prod.ext ?_ rfl
          have hs : (Φ.symm (σ u, w')).1 = σ.symm (σ u) := hfst_const Φ.symm (σ u) w'
          rw [hs, σ.symm_apply_apply]
        rw [h1, Φ.apply_symm_apply] }
  refine ⟨(σ, τ), ?_, ?_⟩
  · ext ⟨u, w⟩
    · exact hfst_const Φ u w
    · rfl
  · rintro ⟨σ', τ'⟩ hEq
    exact Prod.ext
      (RelIso.ext fun u ↦ (congrArg Prod.fst (DFunLike.congr_fun hEq (u, w₀))).symm)
      (funext fun u ↦ Equiv.ext fun w ↦ (congrArg Prod.snd (DFunLike.congr_fun hEq (u, w))).symm)

end SabidussiTwinWreath

/-! ### 2. Dobson–Morris CI Preservation Under Maximal Twin Quotients -/

section DobsonMorrisCIQuotient
private lemma mem_image_mulAut {G : Type*} [Group G] (α : MulAut G) (S : Set G) (x : G) :
    α x ∈ α '' S ↔ x ∈ S :=
  ⟨fun ⟨_s, hs, h⟩ ↦ α.injective h ▸ hs, fun h ↦ ⟨x, h, rfl⟩⟩
private noncomputable def liftQuotientEquiv {G : Type*} [Group G] (H : Subgroup G)
    (eQ : (G ⧸ H) ≃ (G ⧸ H)) : G ≃ G :=
  ((cosetProdEquiv H).trans (eQ.prodCongr (Equiv.refl H))).trans (cosetProdEquiv H).symm
private lemma mk_liftQuotientEquiv {G : Type*} [Group G] (H : Subgroup G) [H.Normal]
    (eQ : (G ⧸ H) ≃ (G ⧸ H)) (g : G) :
    QuotientGroup.mk' H (liftQuotientEquiv H eQ g) = eQ (QuotientGroup.mk' H g) := by
  let e := cosetProdEquiv H
  change QuotientGroup.mk (s := H) (e.symm (eQ (e g).1, (e g).2)) = eQ (e g).1
  rw [← cosetProdEquiv_fst H (e.symm (eQ (e g).1, (e g).2)), e.apply_symm_apply]
private lemma cayleyTwinSubgroup_preimage_of_eq_bot {A : Type*} [CommGroup A] (H : Subgroup A)
    {W : Set (A ⧸ H)} (hbot : cayleyTwinSubgroup (A ⧸ H) W = ⊥) :
    cayleyTwinSubgroup A (QuotientGroup.mk' H ⁻¹' W) = H := by
  let π := QuotientGroup.mk' H
  ext a
  simp only [mem_cayleyTwinSubgroup_iff, Set.mem_preimage]
  have hq_iff : (∀ x : A, π (x * a) ∈ W ↔ π x ∈ W) ↔ π a ∈ cayleyTwinSubgroup (A ⧸ H) W := by
    rw [mem_cayleyTwinSubgroup_iff]
    refine ⟨fun ha q ↦ ?_, fun ha x ↦ by rw [map_mul]; exact ha (π x)⟩
    obtain ⟨x, rfl⟩ := QuotientGroup.mk'_surjective H q
    rw [← map_mul]; exact ha x
  rw [hq_iff, hbot, Subgroup.mem_bot]
  exact QuotientGroup.eq_one_iff a
private lemma descendMulAut_image_eq {A : Type*} [CommGroup A] {H : Subgroup A}
    {U : Set A} {W : Set (A ⧸ H)} (α : MulAut A) (hα : α '' U = QuotientGroup.mk' H ⁻¹' W)
    (hmap : H.map α.toMonoidHom = H) :
    (QuotientGroup.congr H H α hmap) '' (QuotientGroup.mk' H '' U) = W := by
  let π := QuotientGroup.mk' H
  ext q; simp only [Set.mem_image]
  refine ⟨?_, fun hq ↦ ?_⟩
  · rintro ⟨_, ⟨s, hs, rfl⟩, rfl⟩
    change π (α s) ∈ W
    have hmem : α s ∈ π ⁻¹' W := hα ▸ ⟨s, hs, rfl⟩
    exact hmem
  · obtain ⟨y, rfl⟩ := QuotientGroup.mk'_surjective H q
    obtain ⟨s, hs, rfl⟩ : y ∈ α '' U := hα.symm ▸ hq
    exact ⟨π s, ⟨s, hs, rfl⟩, rfl⟩

/-- Equality of Cayley digraphs on `G` coincides with equality of their connection sets. -/
theorem cayley_eq_cayley_iff {G : Type*} [Group G] (S T : Set G) :
    Digraph.cayley G S = Digraph.cayley G T ↔ S = T := by
  refine ⟨fun h ↦ ?_, fun h ↦ h ▸ rfl⟩
  rw [← Digraph.outNeighborSet_cayley_one S, ← Digraph.outNeighborSet_cayley_one T, h]

/-- Group automorphisms transport `cayleyTwinSubgroup` equivariantly:
`(cayleyTwinSubgroup A S).map α.toMonoidHom = cayleyTwinSubgroup A (α '' S)`. -/
theorem cayleyTwinSubgroup_map_mulAut {A : Type*} [CommGroup A] (S : Set A) (α : MulAut A) :
    (cayleyTwinSubgroup A S).map α.toMonoidHom = cayleyTwinSubgroup A (α '' S) := by
  ext b
  simp only [Subgroup.mem_map, MulEquiv.coe_toMonoidHom, mem_cayleyTwinSubgroup_iff]
  refine ⟨?_, fun hb ↦ ⟨α.symm b, fun x ↦ ?_, α.apply_symm_apply b⟩⟩
  · rintro ⟨h, hh, rfl⟩ y
    obtain ⟨x, rfl⟩ := α.surjective y
    rw [← map_mul, mem_image_mulAut, mem_image_mulAut]; exact hh x
  · have hx := hb (α x)
    rwa [← α.apply_symm_apply b, ← map_mul, mem_image_mulAut, mem_image_mulAut] at hx

/-- Every group automorphism `α : MulAut G` induces a digraph isomorphism
`(Digraph.cayley G S).Iso (Digraph.cayley G (α '' S))`. -/
def mulAutCayleyDigraphIso {G : Type*} [Group G] (α : MulAut G) (S : Set G) :
    (Digraph.cayley G S).Iso (Digraph.cayley G (α '' S)) where
  toEquiv := α.toEquiv
  map_rel_iff' {x y} := by
    change (α x)⁻¹ * α y ∈ α '' S ↔ x⁻¹ * y ∈ S
    rw [← map_inv, ← map_mul, mem_image_mulAut]

/-- **CI-Quotient Theorem for Maximal Twin Digraph Quotients**: if `Digraph.cayley A S` has the
CI property on an abelian group `A`, then its maximal twin-free quotient
`Digraph.cayley (A ⧸ H) (QuotientGroup.mk' H '' S)` (where `H = cayleyTwinSubgroup A S`) also
has the CI property. -/
theorem ciDigraph_twinQuotient_of_ciDigraph {A : Type*} [CommGroup A] {S : Set A}
    (hCI : ∀ T : Set A, Nonempty ((Digraph.cayley A S).Iso (Digraph.cayley A T)) →
      ∃ α : MulAut A, α '' S = T) :
    let H := cayleyTwinSubgroup A S
    let π := QuotientGroup.mk' H
    ∀ V : Set (A ⧸ H),
      Nonempty ((Digraph.cayley (A ⧸ H) (π '' S)).Iso (Digraph.cayley (A ⧸ H) V)) ↔
        ∃ β : MulAut (A ⧸ H), β '' (π '' S) = V := by
  intro H π V
  refine ⟨fun ⟨φ₀⟩ ↦ ?_, fun ⟨β, hβ⟩ ↦ ⟨hβ ▸ mulAutCayleyDigraphIso β (π '' S)⟩⟩
  let φEquiv : A ≃ A := liftQuotientEquiv H φ₀.toEquiv
  have hsat := (subgroup_le_cayleyTwinSubgroup_iff_preimage_image S H).mp (le_refl H)
  let T : Set A := π ⁻¹' V
  let φ : (Digraph.cayley A S).Iso (Digraph.cayley A T) :=
    { toEquiv := φEquiv
      map_rel_iff' := fun {x y} ↦ by
        change π ((φEquiv x)⁻¹ * φEquiv y) ∈ V ↔ x⁻¹ * y ∈ S
        rw [map_mul, map_inv, mk_liftQuotientEquiv, mk_liftQuotientEquiv,
          ← Set.ext_iff.mp hsat (x⁻¹ * y)]
        change (Digraph.cayley (A ⧸ H) V).Adj (φ₀ (π x)) (φ₀ (π y)) ↔ π (x⁻¹ * y) ∈ π '' S
        rw [φ₀.map_rel_iff, map_mul, map_inv]; rfl }
  obtain ⟨α, hα⟩ := hCI T ⟨φ⟩
  have hV_bot : cayleyTwinSubgroup (A ⧸ H) V = ⊥ :=
    (isTwinFree_cayley_iff_cayleyTwinSubgroup_eq_bot V).mp
      ((Digraph.Iso.isTwinFree_iff φ₀).mp (isTwinFree_cayley_quotient_cayleyTwinSubgroup A S))
  have hmap_H : H.map α.toMonoidHom = H := by
    change (cayleyTwinSubgroup A S).map α.toMonoidHom = H
    rw [cayleyTwinSubgroup_map_mulAut, hα, cayleyTwinSubgroup_preimage_of_eq_bot H hV_bot]
  exact ⟨QuotientGroup.congr H H α hmap_H, descendMulAut_image_eq α hα hmap_H⟩

/-- Every group automorphism `α : MulAut G` induces a graph isomorphism
`SimpleGraph.mulCayley S ≃g SimpleGraph.mulCayley (α '' S)`. -/
def mulAutMulCayleyIso {G : Type*} [Group G] (α : MulAut G) (S : Set G) :
    SimpleGraph.mulCayley S ≃g SimpleGraph.mulCayley (α '' S) where
  toEquiv := α.toEquiv
  map_rel_iff' {x y} := by
    rw [SimpleGraph.mulCayley_adj, SimpleGraph.mulCayley_adj]
    change α x ≠ α y ∧ ((α x)⁻¹ * α y ∈ α '' S ∨ (α y)⁻¹ * α x ∈ α '' S) ↔ _
    rw [α.injective.ne_iff, ← map_inv, ← map_mul, ← map_inv, ← map_mul,
      mem_image_mulAut, mem_image_mulAut]

/-- **CI-Quotient Theorem for Maximal Twin Undirected Cayley Graph Quotients**: if
`SimpleGraph.mulCayley S` has the undirected CI property on an abelian group `A`, then its maximal
twin-free quotient `SimpleGraph.mulCayley (π '' S₀)` on `A ⧸ cayleyTwinSubgroup A S₀` (where
`S₀ = mulCayleySymmSet A S`) also has the undirected CI property. -/
theorem ciGraph_twinQuotient_of_ciGraph {A : Type*} [CommGroup A] {S : Set A}
    (hCI : ∀ T : Set A, Nonempty (SimpleGraph.mulCayley S ≃g SimpleGraph.mulCayley T) →
      ∃ α : MulAut A, SimpleGraph.mulCayley (α '' S) = SimpleGraph.mulCayley T) :
    let S₀ := mulCayleySymmSet A S
    let H := cayleyTwinSubgroup A S₀
    let π := QuotientGroup.mk' H
    ∀ V : Set (A ⧸ H),
      Nonempty (SimpleGraph.mulCayley (π '' S₀) ≃g SimpleGraph.mulCayley V) ↔
        ∃ β : MulAut (A ⧸ H),
          SimpleGraph.mulCayley (β '' (π '' S₀)) = SimpleGraph.mulCayley V := by
  intro S₀ H π V
  refine ⟨fun ⟨φ₀⟩ ↦ ?_, fun ⟨β, hβ⟩ ↦ ⟨hβ ▸ mulAutMulCayleyIso β (π '' S₀)⟩⟩
  have h1S₀ : (1 : A) ∉ S₀ := one_notMem_mulCayleySymmSet A S
  have hinvS₀ : S₀⁻¹ = S₀ := inv_mulCayleySymmSet A S
  have h1U : (1 : A ⧸ H) ∉ π '' S₀ := one_notMem_image_of_le_cayleyTwinSubgroup (le_refl H) h1S₀
  have hinvU : (π '' S₀)⁻¹ = π '' S₀ := inv_image_quotientGroup_of_inv_eq_self H hinvS₀
  let V₀ : Set (A ⧸ H) := mulCayleySymmSet (A ⧸ H) V
  have h1V₀ : (1 : A ⧸ H) ∉ V₀ := one_notMem_mulCayleySymmSet (A ⧸ H) V
  have hinvV₀ : V₀⁻¹ = V₀ := inv_mulCayleySymmSet (A ⧸ H) V
  have hV_eq : SimpleGraph.mulCayley V₀ = SimpleGraph.mulCayley V :=
    mulCayley_mulCayleySymmSet (A ⧸ H) V
  let φ₀' : SimpleGraph.mulCayley (π '' S₀) ≃g SimpleGraph.mulCayley V₀ := hV_eq ▸ φ₀
  let φEquiv : A ≃ A := liftQuotientEquiv H φ₀'.toEquiv
  have hsat := (subgroup_le_cayleyTwinSubgroup_iff_preimage_image S₀ H).mp (le_refl H)
  let T : Set A := π ⁻¹' V₀
  have h1T : (1 : A) ∉ T := by change π 1 ∉ V₀; rw [map_one]; exact h1V₀
  have hinvT : T⁻¹ = T := by
    ext x; change π x⁻¹ ∈ V₀ ↔ π x ∈ V₀; rw [map_inv, inv_mem_mulCayleySymmSet_iff]
  let φ : SimpleGraph.mulCayley S ≃g SimpleGraph.mulCayley T :=
    { toEquiv := φEquiv
      map_rel_iff' := fun {x y} ↦ by
        rw [mulCayley_adj_of_loopless_symm h1T hinvT, mulCayley_adj_iff_mem_mulCayleySymmSet]
        change π ((φEquiv x)⁻¹ * φEquiv y) ∈ V₀ ↔ x⁻¹ * y ∈ S₀
        rw [map_mul, map_inv, mk_liftQuotientEquiv, mk_liftQuotientEquiv,
          ← mulCayley_adj_of_loopless_symm h1V₀ hinvV₀]
        change (SimpleGraph.mulCayley V₀).Adj (φ₀' (π x)) (φ₀' (π y)) ↔ x⁻¹ * y ∈ S₀
        rw [φ₀'.map_rel_iff, mulCayley_adj_of_loopless_symm h1U hinvU, ← map_inv, ← map_mul]
        exact Set.ext_iff.mp hsat (x⁻¹ * y) }
  obtain ⟨α, hα_graph⟩ := hCI T ⟨φ⟩
  have himg_symm : mulCayleySymmSet A (α '' S) = α '' S₀ := by
    ext z; obtain ⟨x, rfl⟩ := α.surjective z
    simp only [S₀, mem_mulCayleySymmSet_iff, ← map_inv, mem_image_mulAut]
    exact ⟨fun ⟨hor, hne⟩ ↦ ⟨hor, fun hx1 ↦ hne (hx1 ▸ map_one α)⟩,
      fun ⟨hor, hne⟩ ↦ ⟨hor, fun hα1 ↦ hne (α.injective (hα1.trans (map_one α).symm))⟩⟩
  have hα_S0_graph : SimpleGraph.mulCayley (α '' S₀) = SimpleGraph.mulCayley T := by
    rw [← himg_symm, mulCayley_mulCayleySymmSet, hα_graph]
  have h1_αS₀ : (1 : A) ∉ α '' S₀ := fun ⟨s, hs, hs1⟩ ↦
    h1S₀ (α.injective (hs1.trans (map_one α).symm) ▸ hs)
  have hinv_αS₀ : (α '' S₀)⁻¹ = α '' S₀ := by
    ext z; obtain ⟨x, rfl⟩ := α.surjective z
    rw [Set.mem_inv, ← map_inv, mem_image_mulAut, mem_image_mulAut]
    exact inv_mem_mulCayleySymmSet_iff S x
  have hα : α '' S₀ = T := Set.ext fun x ↦ by
    have hx := congrFun (congrFun (SimpleGraph.ext_iff.mp hα_S0_graph) 1) x
    rwa [eq_iff_iff, mulCayley_adj_of_loopless_symm h1_αS₀ hinv_αS₀,
      mulCayley_adj_of_loopless_symm h1T hinvT, inv_one, one_mul] at hx
  have hV₀_bot : cayleyTwinSubgroup (A ⧸ H) V₀ = ⊥ :=
    (isTwinFree_mulCayley_iff_cayleyTwinSubgroup_eq_bot h1V₀ hinvV₀).mp
      (φ₀'.isTwinFree_iff.mp (isTwinFree_mulCayley_quotient_cayleyTwinSubgroup h1S₀ hinvS₀))
  have hmap_H : H.map α.toMonoidHom = H := by
    change (cayleyTwinSubgroup A S₀).map α.toMonoidHom = H
    rw [cayleyTwinSubgroup_map_mulAut, hα, cayleyTwinSubgroup_preimage_of_eq_bot H hV₀_bot]
  exact ⟨QuotientGroup.congr H H α hmap_H,
    by rw [descendMulAut_image_eq α hα hmap_H, hV_eq]⟩

end DobsonMorrisCIQuotient

/-! ### 3. Intended-Domain Wreath Cayley Witness -/

section Witnesses
private lemma zmod_mulCayley_adj_iff {n : ℕ} (J : Finset (ZMod n))
    (h0 : (0 : ZMod n) ∉ J) (hsymm : ∀ x : ZMod n, -x ∈ J ↔ x ∈ J)
    (u v : Multiplicative (ZMod n)) :
    (SimpleGraph.mulCayley (Multiplicative.ofAdd '' (J : Set (ZMod n)))).Adj u v ↔
      v.toAdd - u.toAdd ∈ J := by
  have hmem : ∀ z : Multiplicative (ZMod n),
      z ∈ Multiplicative.ofAdd '' (J : Set (ZMod n)) ↔ z.toAdd ∈ J := fun z ↦
    ⟨by rintro ⟨x, hx, rfl⟩; exact hx, fun hz ↦ ⟨z.toAdd, hz, rfl⟩⟩
  have h1 : (1 : Multiplicative (ZMod n)) ∉ Multiplicative.ofAdd '' (J : Set (ZMod n)) := by
    rw [hmem]; exact h0
  have hinv : (Multiplicative.ofAdd '' (J : Set (ZMod n)))⁻¹ =
      Multiplicative.ofAdd '' (J : Set (ZMod n)) := by
    ext z; rw [Set.mem_inv, hmem, hmem]; exact hsymm z.toAdd
  rw [mulCayley_adj_of_loopless_symm h1 hinv, hmem]
  change -u.toAdd + v.toAdd ∈ J ↔ v.toAdd - u.toAdd ∈ J
  rw [sub_eq_add_neg, add_comm]
private lemma zmod_mulCayley_connected {n : ℕ} [NeZero n] (J : Finset (ZMod n))
    (h0 : (0 : ZMod n) ∉ J) (hsymm : ∀ x : ZMod n, -x ∈ J ↔ x ∈ J) (h1 : (1 : ZMod n) ∈ J) :
    (SimpleGraph.mulCayley (Multiplicative.ofAdd '' (J : Set (ZMod n)))).Connected := by
  let S := Multiplicative.ofAdd '' (J : Set (ZMod n))
  have hstep : ∀ x : ZMod n,
      (SimpleGraph.mulCayley S).Reachable (Multiplicative.ofAdd x)
        (Multiplicative.ofAdd (x + 1)) := fun x ↦
    SimpleGraph.Adj.reachable ((zmod_mulCayley_adj_iff J h0 hsymm _ _).mpr (by
      change (x + 1) - x ∈ J; have : (x + 1) - x = 1 := by ring
      rwa [this]))
  have hreach0 : ∀ k : ℕ, (SimpleGraph.mulCayley S).Reachable (Multiplicative.ofAdd 0)
      (Multiplicative.ofAdd (k : ZMod n)) := fun k ↦ by
    induction k with
    | zero => rw [Nat.cast_zero]
    | succ k ih => rw [Nat.cast_succ]; exact ih.trans (hstep k)
  refine ⟨fun u v ↦ ?_⟩
  have hu : u = Multiplicative.ofAdd (u.toAdd.val : ZMod n) := by rw [ZMod.natCast_zmod_val]; rfl
  have hv : v = Multiplicative.ofAdd (v.toAdd.val : ZMod n) := by rw [ZMod.natCast_zmod_val]; rfl
  rw [hu, hv]
  exact (hreach0 u.toAdd.val).symm.trans (hreach0 v.toAdd.val)

/-- Joint intended-domain witness on `Multiplicative (ZMod 15)` (`C_5 ≀ K̄_3`): the connection set
`{1, 4, 6, 9, 11, 14}` has nontrivial proper twin subgroup `H = {0, 5, 10}` of cardinality `3`,
decomposes as a lexicographic wreath product over `A ⧸ H`, and its twin-free quotient Cayley graph
on `A ⧸ H` is connected and stable by Morris's theorem. -/
theorem zmod_fifteen_wreath_cayley_witness :
    let A := Multiplicative (ZMod 15)
    let S : Set A :=
      Multiplicative.ofAdd '' (({1, 4, 6, 9, 11, 14} : Finset (ZMod 15)) : Set (ZMod 15))
    let H := cayleyTwinSubgroup A S
    let π := QuotientGroup.mk' H
    Nat.card H = 3 ∧ ¬ (SimpleGraph.mulCayley S).IsTwinFree ∧
      (SimpleGraph.mulCayley (π '' S)).Connected ∧
      (SimpleGraph.mulCayley (π '' S)).IsTwinFree ∧
      (SimpleGraph.mulCayley (π '' S)).IsStable := by
  intro A S H π
  let J : Finset (ZMod 15) := {1, 4, 6, 9, 11, 14}
  have h0 : (0 : ZMod 15) ∉ J := by decide
  have hsymm : ∀ x : ZMod 15, -x ∈ J ↔ x ∈ J := by decide
  have hmemS : ∀ z : A, z ∈ S ↔ z.toAdd ∈ J := fun z ↦
    ⟨by rintro ⟨x, hx, rfl⟩; exact hx, fun hz ↦ ⟨z.toAdd, hz, rfl⟩⟩
  have h1 : (1 : A) ∉ S := by rw [hmemS]; exact h0
  have hinv : S⁻¹ = S := by ext z; rw [Set.mem_inv, hmemS, hmemS]; exact hsymm z.toAdd
  have hH_iff : ∀ z : A, z ∈ H ↔ z.toAdd ∈ ({0, 5, 10} : Finset (ZMod 15)) := fun z ↦ by
    change z ∈ cayleyTwinSubgroup A S ↔ _
    rw [mem_cayleyTwinSubgroup_iff]
    have hcheck : ∀ b : ZMod 15,
        (∀ a : ZMod 15, a + b ∈ J ↔ a ∈ J) ↔ b ∈ ({0, 5, 10} : Finset (ZMod 15)) := by decide
    rw [← hcheck z.toAdd]
    refine ⟨fun hz a ↦ ?_, fun hz x ↦ ?_⟩
    · have h := hz (Multiplicative.ofAdd a); rwa [hmemS, hmemS] at h
    · have h := hz x.toAdd; rw [hmemS, hmemS]; exact h
  have hcardH : Nat.card H = 3 := by
    classical
    rw [Nat.card_eq_fintype_card]
    let eH : H ≃ ({0, 5, 10} : Finset (ZMod 15)) :=
      { toFun := fun z ↦ ⟨z.1.toAdd, (hH_iff z.1).mp z.2⟩
        invFun := fun y ↦ ⟨Multiplicative.ofAdd y.1, (hH_iff _).mpr y.2⟩
        left_inv := fun _ ↦ Subtype.ext rfl, right_inv := fun _ ↦ Subtype.ext rfl }
    rw [Fintype.card_congr eH]; decide
  have hntf : ¬ (SimpleGraph.mulCayley S).IsTwinFree := by
    rw [isTwinFree_mulCayley_iff_cayleyTwinSubgroup_eq_bot h1 hinv]
    intro hbot
    have h5 : Multiplicative.ofAdd (5 : ZMod 15) ∈ cayleyTwinSubgroup A S :=
      (hH_iff _).mpr (by decide)
    rw [hbot, Subgroup.mem_bot] at h5
    exact absurd (congrArg Multiplicative.toAdd h5) (by decide)
  have htfQ := isTwinFree_mulCayley_quotient_cayleyTwinSubgroup h1 hinv
  have hconnS := zmod_mulCayley_connected J h0 hsymm (by decide)
  have hconnQ : (SimpleGraph.mulCayley (π '' S)).Connected := by
    let hom : SimpleGraph.mulCayley S →g SimpleGraph.mulCayley (π '' S) :=
      { toFun := π
        map_rel' := fun {x y} hxy ↦ by
          rw [mulCayley_adj_of_loopless_symm
            (one_notMem_image_of_le_cayleyTwinSubgroup (le_refl H) h1)
            (inv_image_quotientGroup_of_inv_eq_self H hinv), ← map_inv, ← map_mul]
          exact ⟨x⁻¹ * y, (mulCayley_adj_of_loopless_symm h1 hinv x y).mp hxy, rfl⟩ }
    refine ⟨fun q₁ q₂ ↦ ?_⟩
    obtain ⟨u, rfl⟩ := QuotientGroup.mk'_surjective H q₁
    obtain ⟨v, rfl⟩ := QuotientGroup.mk'_surjective H q₂
    obtain ⟨p⟩ := hconnS.preconnected u v; exact (p.map hom).reachable
  have hoddQ : Odd (Nat.card (A ⧸ H)) := by
    have hcardA : Nat.card A = 15 := by
      rw [Nat.card_eq_fintype_card, Fintype.card_multiplicative, ZMod.card 15]
    have hlag := Subgroup.card_eq_card_quotient_mul_card_subgroup H
    rw [hcardA, hcardH] at hlag
    have h5 : Nat.card (A ⧸ H) = 5 := by omega
    rw [h5]; exact ⟨2, rfl⟩
  exact ⟨hcardH, hntf, hconnQ, htfQ, isStable_mulCayley_of_odd_card hoddQ hconnQ htfQ⟩

end Witnesses

end Papers.arxiv_2411_07652
