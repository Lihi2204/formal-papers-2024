module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Pierrette Cassou-Noguès, Daniel Daigle,
   "Decorated trees", arXiv:2409.11559v3, https://arxiv.org/abs/2409.11559. Original paper
   copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Algebra.GCDMonoid.Finset
public import Mathlib.Algebra.Polynomial.Basic
public import Mathlib.Algebra.Polynomial.FieldDivision
public import Mathlib.Basic.Complex.Basic
public import Mathlib.Combinatorics.SimpleGraph.Acyclic
public import Mathlib.Combinatorics.SimpleGraph.Finite
public import Mathlib.FieldTheory.RatFunc.Basic
public import Mathlib.RingTheory.Polynomial.Content
public import Mathlib.RingTheory.Polynomial.Cyclotomic.Basic

import Mathlib.Analysis.Complex.Polynomial.Basic
import Mathlib.Combinatorics.SimpleGraph.Connectivity.Connected
import Mathlib.RingTheory.EuclideanDomain
import Mathlib.RingTheory.Polynomial.Cyclotomic.Roots
import Mathlib.Tactic.Ring

/-!
# Decorated Trees: Cyclotomic Subgroup and Tree Quotients

This module formalizes the cyclotomic polynomial monoid $\mathscr{M}_{\mathrm{pol}}$, the
multiplicative subgroup $\mathscr{M} \le \mathbb{Q}(t)^*$, the base polynomials
$\mathfrak{F}(n) = t^n - 1$, and the graph-theoretic divisibility criteria for tree quotients
under standard Lean axioms, following Cassou-Noguès and Daigle (`arXiv:2409.11559v3`).

## Main declarations

* `Papers.arxiv_2409_11559.MPol`, `Papers.arxiv_2409_11559.MPolRatFunc`,
  `Papers.arxiv_2409_11559.MSet`, `Papers.arxiv_2409_11559.MSubgroup`: the monoid of monic
  rational polynomials whose complex roots are roots of unity, its image in `RatFunc ℚ`, and the
  associated subgroup of `(RatFunc ℚ)ˣ`.
* `Papers.arxiv_2409_11559.mem_MPol_iff_exists_prod_cyclotomic`,
  `Papers.arxiv_2409_11559.exists_int_poly_of_mem_MPol`,
  `Papers.arxiv_2409_11559.gcd_mem_MPol`,
  `Papers.arxiv_2409_11559.div_gcd_left_mem_MPol`,
  `Papers.arxiv_2409_11559.div_gcd_right_mem_MPol`,
  `Papers.arxiv_2409_11559.dvd_in_MPol_of_map_complex_dvd`,
  `Papers.arxiv_2409_11559.MSet_inter_complexPoly`: structural properties of `MPol` and `MSet`.
* `Papers.arxiv_2409_11559.cyclotomicBase`, `Papers.arxiv_2409_11559.cyclotomicBaseRat`:
  the cyclotomic base polynomials $t^n - 1$ and their divisibility/LCM identities.
* `Papers.arxiv_2409_11559.isTree_card_subset_le_card_incidentEdges`: subset-incident-edge
  cardinality inequality for finite trees.
* `Papers.arxiv_2409_11559.cyclotomicTreeQuotient`,
  `Papers.arxiv_2409_11559.cyclotomicTreeQuotient_mem_MPolRatFunc`: tree cyclotomic quotients
  and membership in `MPolRatFunc`.

## Source correspondence

* Notation 5.7 and Paragraph 5.8 (`MPol`, `MSet`, `MSubgroup`) — `MPol`, `MPolRatFunc`, `MSet`,
  `MSubgroup`, `mem_MPol_iff_exists_prod_cyclotomic`, `exists_int_poly_of_mem_MPol`, `gcd_mem_MPol`,
  `div_gcd_left_mem_MPol`, `div_gcd_right_mem_MPol`, `dvd_in_MPol_of_map_complex_dvd`,
  `MSet_inter_complexPoly`.
* Lemma 5.9 — `isTree_card_subset_le_card_incidentEdges`.
* Lemma 5.10 — `cyclotomicTreeQuotient`, `cyclotomicTreeQuotient_mem_MPolRatFunc`.
* Notation 5.12 — `cyclotomicBase`, `cyclotomicBaseRat`, `cyclotomicBase_eq_prod_cyclotomic`,
  `cyclotomicBase_dvd_iff`, `cyclotomicBase_eq_mul_prod_cyclotomic_of_dvd`,
  `cyclotomicBase_lcm_identity`, `cyclotomicBaseRat_lcm_identity`.
-/

public section

namespace Papers.arxiv_2409_11559

open Polynomial

/-! ### Cyclotomic polynomial monoid `MPol` and subgroup `MSubgroup` -/

/-- The set of monic polynomials over `ℚ` whose complex roots are all roots of unity. -/
def MPol : Set ℚ[X] :=
  { f : ℚ[X] | f.Monic ∧ ∀ z : ℂ, f.aeval z = 0 → ∃ n : ℕ, 0 < n ∧ z ^ n = 1 }

theorem MPol_def :
    MPol = { f : ℚ[X] | f.Monic ∧ ∀ z : ℂ, f.aeval z = 0 → ∃ n : ℕ, 0 < n ∧ z ^ n = 1 } := by
  rfl

theorem mem_MPol_iff {f : ℚ[X]} :
    f ∈ MPol ↔ f.Monic ∧ ∀ z : ℂ, f.aeval z = 0 → ∃ n : ℕ, 0 < n ∧ z ^ n = 1 :=
  Iff.rfl

/-- Every polynomial in `MPol` is monic. -/
theorem MPol.monic {f : ℚ[X]} (hf : f ∈ MPol) : f.Monic :=
  hf.1

/-- Every polynomial in `MPol` is nonzero. -/
theorem MPol.ne_zero {f : ℚ[X]} (hf : f ∈ MPol) : f ≠ 0 :=
  hf.1.ne_zero

/-- The constant polynomial `1` belongs to `MPol`. -/
theorem one_mem_MPol : (1 : ℚ[X]) ∈ MPol :=
  ⟨monic_one, fun z hz ↦ by simp at hz⟩

/-- `MPol` is closed under polynomial multiplication. -/
theorem mul_mem_MPol {f g : ℚ[X]} (hf : f ∈ MPol) (hg : g ∈ MPol) : f * g ∈ MPol := by
  refine ⟨hf.1.mul hg.1, fun z hz ↦ ?_⟩
  rw [map_mul, mul_eq_zero] at hz
  rcases hz with hfz | hgz
  · exact hf.2 z hfz
  · exact hg.2 z hgz

/-- `MPol` is closed under natural-number powers. -/
theorem pow_mem_MPol {f : ℚ[X]} (hf : f ∈ MPol) (k : ℕ) : f ^ k ∈ MPol := by
  induction k with
  | zero => simpa using one_mem_MPol
  | succ k ih => simpa [pow_succ] using mul_mem_MPol ih hf

/-- `MPol` is closed under finite products. -/
theorem prod_mem_MPol {ι : Type*} (s : Finset ι) (f : ι → ℚ[X])
    (hf : ∀ i ∈ s, f i ∈ MPol) : (∏ i ∈ s, f i) ∈ MPol := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using one_mem_MPol
  | insert a s ha ih =>
    rw [Finset.prod_insert ha]
    exact mul_mem_MPol (hf a (Finset.mem_insert_self a s))
      (ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi))

/-- `MPol` is closed under multiset products. -/
theorem multiset_prod_mem_MPol (l : Multiset ℚ[X]) (hl : ∀ f ∈ l, f ∈ MPol) :
    l.prod ∈ MPol := by
  induction l using Multiset.induction_on with
  | empty => simpa using one_mem_MPol
  | cons a l ih =>
    rw [Multiset.prod_cons]
    exact mul_mem_MPol (hl a (Multiset.mem_cons_self a l))
      (ih fun f hf ↦ hl f (Multiset.mem_cons_of_mem hf))

/-- Every cyclotomic polynomial `cyclotomic s ℚ` with `0 < s` belongs to `MPol`. -/
theorem cyclotomic_mem_MPol {s : ℕ} (hs : 0 < s) : Polynomial.cyclotomic s ℚ ∈ MPol := by
  refine ⟨Polynomial.cyclotomic.monic s ℚ, fun z hz ↦ ⟨s, hs, ?_⟩⟩
  have hroot : (Polynomial.cyclotomic s ℂ).IsRoot z := by
    rwa [← Polynomial.map_cyclotomic s (algebraMap ℚ ℂ), Polynomial.IsRoot,
      Polynomial.eval_map_algebraMap]
  exact ((Polynomial.isRoot_cyclotomic_iff_charZero hs).mp hroot).pow_eq_one

/-- The image of `MPol` in `RatFunc ℚ`. -/
def MPolRatFunc : Set (RatFunc ℚ) :=
  { r : RatFunc ℚ | ∃ f ∈ MPol, r = algebraMap ℚ[X] (RatFunc ℚ) f }

theorem MPolRatFunc_def :
    MPolRatFunc = { r : RatFunc ℚ | ∃ f ∈ MPol, r = algebraMap ℚ[X] (RatFunc ℚ) f } := by
  rfl

theorem mem_MPolRatFunc_iff {r : RatFunc ℚ} :
    r ∈ MPolRatFunc ↔ ∃ f ∈ MPol, r = algebraMap ℚ[X] (RatFunc ℚ) f :=
  Iff.rfl

/-- `1` belongs to `MPolRatFunc`. -/
theorem one_mem_MPolRatFunc : (1 : RatFunc ℚ) ∈ MPolRatFunc :=
  ⟨1, one_mem_MPol, by simp⟩

/-- `MPolRatFunc` is closed under multiplication. -/
theorem mul_mem_MPolRatFunc {r₁ r₂ : RatFunc ℚ} (h₁ : r₁ ∈ MPolRatFunc) (h₂ : r₂ ∈ MPolRatFunc) :
    r₁ * r₂ ∈ MPolRatFunc := by
  rcases h₁ with ⟨f₁, hf₁, rfl⟩
  rcases h₂ with ⟨f₂, hf₂, rfl⟩
  exact ⟨f₁ * f₂, mul_mem_MPol hf₁ hf₂, by simp⟩

/-- `MPolRatFunc` is closed under finite products. -/
theorem prod_mem_MPolRatFunc {ι : Type*} (s : Finset ι) (f : ι → RatFunc ℚ)
    (hf : ∀ i ∈ s, f i ∈ MPolRatFunc) : (∏ i ∈ s, f i) ∈ MPolRatFunc := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using one_mem_MPolRatFunc
  | insert a s ha ih =>
    rw [Finset.prod_insert ha]
    exact mul_mem_MPolRatFunc (hf a (Finset.mem_insert_self a s))
      (ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi))

/-- The set of quotients `f / g` in `RatFunc ℚ` with `f, g ∈ MPol`. -/
def MSet : Set (RatFunc ℚ) :=
  { r : RatFunc ℚ |
    ∃ f ∈ MPol, ∃ g ∈ MPol, r = algebraMap ℚ[X] (RatFunc ℚ) f / algebraMap ℚ[X] (RatFunc ℚ) g }

theorem MSet_def :
    MSet = { r : RatFunc ℚ | ∃ f ∈ MPol, ∃ g ∈ MPol,
      r = algebraMap ℚ[X] (RatFunc ℚ) f / algebraMap ℚ[X] (RatFunc ℚ) g } := by
  rfl

theorem mem_MSet_iff {r : RatFunc ℚ} :
    r ∈ MSet ↔ ∃ f ∈ MPol, ∃ g ∈ MPol,
      r = algebraMap ℚ[X] (RatFunc ℚ) f / algebraMap ℚ[X] (RatFunc ℚ) g :=
  Iff.rfl

/-- Every element of `MSet` is nonzero in `RatFunc ℚ`. -/
theorem MSet.ne_zero {r : RatFunc ℚ} (hr : r ∈ MSet) : r ≠ 0 := by
  rcases hr with ⟨f, hf, g, hg, rfl⟩
  exact div_ne_zero (RatFunc.algebraMap_ne_zero (MPol.ne_zero hf))
    (RatFunc.algebraMap_ne_zero (MPol.ne_zero hg))

/-- `MPolRatFunc` is a subset of `MSet`. -/
theorem MPolRatFunc_subset_MSet : MPolRatFunc ⊆ MSet := by
  rintro _ ⟨f, hf, rfl⟩
  exact ⟨f, hf, 1, one_mem_MPol, by simp⟩

/-- `1` belongs to `MSet`. -/
theorem one_mem_MSet : (1 : RatFunc ℚ) ∈ MSet :=
  MPolRatFunc_subset_MSet one_mem_MPolRatFunc

/-- `MSet` is closed under multiplication. -/
theorem mul_mem_MSet {r₁ r₂ : RatFunc ℚ} (h₁ : r₁ ∈ MSet) (h₂ : r₂ ∈ MSet) : r₁ * r₂ ∈ MSet := by
  rcases h₁ with ⟨f₁, hf₁, g₁, hg₁, rfl⟩
  rcases h₂ with ⟨f₂, hf₂, g₂, hg₂, rfl⟩
  refine ⟨f₁ * f₂, mul_mem_MPol hf₁ hf₂, g₁ * g₂, mul_mem_MPol hg₁ hg₂, ?_⟩
  rw [div_mul_div_comm, map_mul, map_mul]

/-- `MSet` is closed under multiplicative inversion. -/
theorem inv_mem_MSet {r : RatFunc ℚ} (hr : r ∈ MSet) : r⁻¹ ∈ MSet := by
  rcases hr with ⟨f, hf, g, hg, rfl⟩
  exact ⟨g, hg, f, hf, inv_div _ _⟩

/-- `MSet` is closed under division. -/
theorem div_mem_MSet {r₁ r₂ : RatFunc ℚ} (h₁ : r₁ ∈ MSet) (h₂ : r₂ ∈ MSet) : r₁ / r₂ ∈ MSet := by
  rw [div_eq_mul_inv]
  exact mul_mem_MSet h₁ (inv_mem_MSet h₂)

/-- `MSet` is closed under finite products. -/
theorem prod_mem_MSet {ι : Type*} (s : Finset ι) (f : ι → RatFunc ℚ)
    (hf : ∀ i ∈ s, f i ∈ MSet) : (∏ i ∈ s, f i) ∈ MSet := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using one_mem_MSet
  | insert a s ha ih =>
    rw [Finset.prod_insert ha]
    exact mul_mem_MSet (hf a (Finset.mem_insert_self a s))
      (ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi))

private theorem mem_MPol_aux :
    ∀ (n : ℕ) (f : ℚ[X]), f.natDegree ≤ n → f ∈ MPol →
      ∃ l : Multiset ℕ, (∀ s ∈ l, 0 < s) ∧ f = (l.map fun s ↦ Polynomial.cyclotomic s ℚ).prod := by
  intro n
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    intro f hdeg hf
    by_cases h0 : f.natDegree = 0
    · refine ⟨0, fun s hs ↦ by simp at hs, ?_⟩
      simpa using Polynomial.eq_one_of_monic_natDegree_zero hf.1 h0
    · have hpos : 0 < (f.map (algebraMap ℚ ℂ)).degree := by
        rw [Polynomial.degree_map]
        exact Polynomial.natDegree_pos_iff_degree_pos.mp (Nat.pos_of_ne_zero h0)
      obtain ⟨z, hz⟩ := IsAlgClosed.exists_root (f.map (algebraMap ℚ ℂ)) hpos.ne'
      have haeval : f.aeval z = 0 := by
        simpa [Polynomial.IsRoot, Polynomial.eval_map_algebraMap] using hz
      obtain ⟨m, hm, hzm⟩ := hf.2 z haeval
      have hfin : IsOfFinOrder z := isOfFinOrder_iff_pow_eq_one.mpr ⟨m, hm, hzm⟩
      set d := orderOf z
      have hdpos : 0 < d := orderOf_pos_iff.mpr hfin
      have hprim : IsPrimitiveRoot z d := by
        rw [IsPrimitiveRoot.iff_def]
        exact ⟨pow_orderOf_eq_one z, fun k hk ↦ orderOf_dvd_of_pow_eq_one hk⟩
      have hmin : Polynomial.cyclotomic d ℚ = minpoly ℚ z :=
        Polynomial.cyclotomic_eq_minpoly_rat hprim hdpos
      have hdvd : Polynomial.cyclotomic d ℚ ∣ f := by
        rw [hmin]
        exact minpoly.dvd ℚ z haeval
      obtain ⟨g, hfg⟩ := hdvd
      have hg_monic : g.Monic :=
        Monic.of_mul_monic_left (Polynomial.cyclotomic.monic d ℚ) (hfg ▸ hf.1)
      have hg_mem : g ∈ MPol := by
        refine ⟨hg_monic, fun w hw ↦ hf.2 w ?_⟩
        rw [hfg, map_mul, hw, mul_zero]
      have hcycd : Polynomial.cyclotomic d ℚ ≠ 0 := Polynomial.cyclotomic_ne_zero d ℚ
      have hg0 : g ≠ 0 := hg_monic.ne_zero
      have hfdeg : f.natDegree = (Polynomial.cyclotomic d ℚ).natDegree + g.natDegree := by
        rw [hfg, Polynomial.natDegree_mul hcycd hg0]
      have hcdpos : 0 < (Polynomial.cyclotomic d ℚ).natDegree := by
        rw [Polynomial.natDegree_cyclotomic]
        exact Nat.totient_pos.mpr hdpos
      have hgdeg : g.natDegree < n := by omega
      obtain ⟨l, hlpos, hgl⟩ := ih g.natDegree hgdeg g le_rfl hg_mem
      refine ⟨d ::ₘ l, fun s hs ↦ ?_, ?_⟩
      · rcases Multiset.mem_cons.mp hs with rfl | hsl
        · exact hdpos
        · exact hlpos s hsl
      · rw [Multiset.map_cons, Multiset.prod_cons, ← hgl, ← hfg]

/-- A polynomial in `ℚ[X]` belongs to `MPol` if and only if it is a finite product of cyclotomic
polynomials of positive index. -/
theorem mem_MPol_iff_exists_prod_cyclotomic (f : ℚ[X]) :
    f ∈ MPol ↔
      ∃ (l : Multiset ℕ), (∀ s ∈ l, 0 < s) ∧
        f = (l.map fun s ↦ Polynomial.cyclotomic s ℚ).prod := by
  constructor
  · intro hf
    exact mem_MPol_aux f.natDegree f le_rfl hf
  · rintro ⟨l, hl, rfl⟩
    refine multiset_prod_mem_MPol _ ?_
    intro p hp
    rw [Multiset.mem_map] at hp
    rcases hp with ⟨s, hs, rfl⟩
    exact cyclotomic_mem_MPol (hl s hs)

/-- Every polynomial in `MPol` is the cast of a monic integer polynomial. -/
theorem exists_int_poly_of_mem_MPol {f : ℚ[X]} (hf : f ∈ MPol) :
    ∃ g : ℤ[X], g.Monic ∧ f = g.map (Int.castRingHom ℚ) := by
  obtain ⟨l, _, rfl⟩ := (mem_MPol_iff_exists_prod_cyclotomic f).mp hf
  refine ⟨(l.map fun s ↦ Polynomial.cyclotomic s ℤ).prod, ?_, ?_⟩
  · apply Polynomial.monic_multiset_prod_of_monic
    intro s _
    exact Polynomial.cyclotomic.monic s ℤ
  · rw [Polynomial.map_multiset_prod, Multiset.map_map]
    congr 1
    exact Multiset.map_congr rfl fun s _ ↦ (Polynomial.map_cyclotomic_int s ℚ).symm

/-- The monic (normalized) GCD of two elements of `MPol` belongs to `MPol`. -/
theorem gcd_mem_MPol {f g : ℚ[X]} (hf : f ∈ MPol) (_hg : g ∈ MPol) : gcd f g ∈ MPol := by
  have hne : gcd f g ≠ 0 := gcd_ne_zero_of_left (MPol.ne_zero hf)
  have hnorm : normalize (gcd f g) = gcd f g := normalize_gcd f g
  have hmonic : (gcd f g).Monic := hnorm ▸ Polynomial.monic_normalize hne
  refine ⟨hmonic, fun z hz ↦ hf.2 z ?_⟩
  obtain ⟨q, hq⟩ := gcd_dvd_left f g
  rw [hq, map_mul, hz, zero_mul]

/-- Dividing `f ∈ MPol` by its monic GCD with `g ∈ MPol` yields an element of `MPol`. -/
theorem div_gcd_left_mem_MPol {f g : ℚ[X]} (hf : f ∈ MPol) (hg : g ∈ MPol) :
    f / gcd f g ∈ MPol := by
  have hg_mem := gcd_mem_MPol hf hg
  have hmul : gcd f g * (f / gcd f g) = f :=
    EuclideanDomain.mul_div_cancel' (MPol.ne_zero hg_mem) (gcd_dvd_left f g)
  have hmul_monic : (gcd f g * (f / gcd f g)).Monic := by
    rw [hmul]
    exact hf.1
  refine ⟨Monic.of_mul_monic_left hg_mem.1 hmul_monic, fun z hz ↦ hf.2 z ?_⟩
  rw [← hmul, map_mul, hz, mul_zero]

/-- Product identity for dividing `f ∈ MPol` by `gcd f g`. -/
theorem mul_div_gcd_left {f g : ℚ[X]} (hf : f ∈ MPol) : gcd f g * (f / gcd f g) = f :=
  EuclideanDomain.mul_div_cancel' (gcd_ne_zero_of_left (MPol.ne_zero hf)) (gcd_dvd_left f g)

/-- Dividing `g ∈ MPol` by its monic GCD with `f ∈ MPol` yields an element of `MPol`. -/
theorem div_gcd_right_mem_MPol {f g : ℚ[X]} (hf : f ∈ MPol) (hg : g ∈ MPol) :
    g / gcd f g ∈ MPol := by
  have hg_mem := gcd_mem_MPol hf hg
  have hmul : gcd f g * (g / gcd f g) = g :=
    EuclideanDomain.mul_div_cancel' (MPol.ne_zero hg_mem) (gcd_dvd_right f g)
  have hmul_monic : (gcd f g * (g / gcd f g)).Monic := by
    rw [hmul]
    exact hg.1
  refine ⟨Monic.of_mul_monic_left hg_mem.1 hmul_monic, fun z hz ↦ hg.2 z ?_⟩
  rw [← hmul, map_mul, hz, mul_zero]

/-- Product identity for dividing `g ∈ MPol` by `gcd f g`. -/
theorem mul_div_gcd_right {f g : ℚ[X]} (hg : g ∈ MPol) : gcd f g * (g / gcd f g) = g :=
  EuclideanDomain.mul_div_cancel' (gcd_ne_zero_of_right (MPol.ne_zero hg)) (gcd_dvd_right f g)

/-- The multiplicative subgroup of `(RatFunc ℚ)ˣ` whose elements lie in `MSet`. -/
def MSubgroup : Subgroup (RatFunc ℚ)ˣ where
  carrier := { u : (RatFunc ℚ)ˣ | (u : RatFunc ℚ) ∈ MSet }
  mul_mem' := by
    intro a b ha hb
    simpa using mul_mem_MSet ha hb
  one_mem' := by simpa using one_mem_MSet
  inv_mem' := by
    intro a ha
    simpa using inv_mem_MSet ha

@[simp]
theorem mem_MSubgroup {u : (RatFunc ℚ)ˣ} : u ∈ MSubgroup ↔ (u : RatFunc ℚ) ∈ MSet :=
  Iff.rfl

/-- If `f, g ∈ MPol` and `f ∣ g` over `ℂ`, then `f ∣ g` in `MPol`. -/
theorem dvd_in_MPol_of_map_complex_dvd {f g : ℚ[X]} (hf : f ∈ MPol) (hg : g ∈ MPol)
    (hdvd : f.map (algebraMap ℚ ℂ) ∣ g.map (algebraMap ℚ ℂ)) :
    ∃ h ∈ MPol, f * h = g := by
  obtain ⟨h, hfg⟩ := (Polynomial.map_dvd_map' (algebraMap ℚ ℂ)).mp hdvd
  have hmul_monic : (f * h).Monic := by
    rw [← hfg]
    exact hg.1
  refine ⟨h, ⟨Monic.of_mul_monic_left hf.1 hmul_monic, fun z hz ↦ hg.2 z ?_⟩, hfg.symm⟩
  rw [hfg, map_mul, hz, mul_zero]

/-- Canonical ring homomorphism `RatFunc ℚ →+* RatFunc ℂ` extending coefficient inclusion. -/
noncomputable def ratFuncMapComplex : RatFunc ℚ →+* RatFunc ℂ :=
  RatFunc.mapRingHom (Polynomial.mapRingHom (algebraMap ℚ ℂ))
    (nonZeroDivisors_le_comap_nonZeroDivisors_of_injective _
      (Polynomial.map_injective _ (algebraMap ℚ ℂ).injective))

theorem ratFuncMapComplex_def :
    ratFuncMapComplex =
      RatFunc.mapRingHom (Polynomial.mapRingHom (algebraMap ℚ ℂ))
        (nonZeroDivisors_le_comap_nonZeroDivisors_of_injective _
          (Polynomial.map_injective _ (algebraMap ℚ ℂ).injective)) := by
  rfl

theorem ratFuncMapComplex_div (f g : ℚ[X]) :
    ratFuncMapComplex (algebraMap ℚ[X] (RatFunc ℚ) f / algebraMap ℚ[X] (RatFunc ℚ) g) =
      algebraMap ℂ[X] (RatFunc ℂ) (f.map (algebraMap ℚ ℂ)) /
        algebraMap ℂ[X] (RatFunc ℂ) (g.map (algebraMap ℚ ℂ)) := by
  rw [ratFuncMapComplex_def, RatFunc.coe_mapRingHom_eq_coe_map, RatFunc.map_apply_div]
  rfl

@[simp]
theorem ratFuncMapComplex_algebraMap (f : ℚ[X]) :
    ratFuncMapComplex (algebraMap ℚ[X] (RatFunc ℚ) f) =
      algebraMap ℂ[X] (RatFunc ℂ) (f.map (algebraMap ℚ ℂ)) := by
  simpa using ratFuncMapComplex_div f 1

/-- An element of `MSet` that becomes a polynomial over `ℂ` already lies in `MPolRatFunc`. -/
theorem MSet_inter_complexPoly {r : RatFunc ℚ} (hr : r ∈ MSet) {p : ℂ[X]}
    (hp : ratFuncMapComplex r = algebraMap ℂ[X] (RatFunc ℂ) p) :
    r ∈ MPolRatFunc := by
  rcases hr with ⟨f, hf, g, hg, rfl⟩
  rw [ratFuncMapComplex_div] at hp
  have hgℂ : g.map (algebraMap ℚ ℂ) ≠ 0 := Polynomial.map_ne_zero (MPol.ne_zero hg)
  have hgRat : algebraMap ℂ[X] (RatFunc ℂ) (g.map (algebraMap ℚ ℂ)) ≠ 0 :=
    RatFunc.algebraMap_ne_zero hgℂ
  have hmul : algebraMap ℂ[X] (RatFunc ℂ) (f.map (algebraMap ℚ ℂ)) =
      algebraMap ℂ[X] (RatFunc ℂ) (p * g.map (algebraMap ℚ ℂ)) := by
    rw [map_mul, ← hp, div_mul_cancel₀ _ hgRat]
  have heq : f.map (algebraMap ℚ ℂ) = p * g.map (algebraMap ℚ ℂ) :=
    RatFunc.algebraMap_injective ℂ hmul
  have hdvd : g.map (algebraMap ℚ ℂ) ∣ f.map (algebraMap ℚ ℂ) := ⟨p, by rw [heq, mul_comm]⟩
  obtain ⟨h, hh, hgh⟩ := dvd_in_MPol_of_map_complex_dvd hg hf hdvd
  refine ⟨h, hh, ?_⟩
  rw [← hgh, map_mul, mul_div_cancel_left₀ _ (RatFunc.algebraMap_ne_zero (MPol.ne_zero hg))]

/-! ### Cyclotomic base polynomials `t ^ n - 1` -/

/-- The cyclotomic base polynomial `t ^ n - 1` over `ℚ`. -/
noncomputable def cyclotomicBase (n : ℕ) : ℚ[X] :=
  Polynomial.X ^ n - 1

theorem cyclotomicBase_def (n : ℕ) : cyclotomicBase n = Polynomial.X ^ n - 1 := by
  rfl

/-- The rational-function image of `cyclotomicBase n`. -/
noncomputable def cyclotomicBaseRat (n : ℕ) : RatFunc ℚ :=
  algebraMap ℚ[X] (RatFunc ℚ) (cyclotomicBase n)

theorem cyclotomicBaseRat_def (n : ℕ) :
    cyclotomicBaseRat n = algebraMap ℚ[X] (RatFunc ℚ) (cyclotomicBase n) := by
  rfl

/-- `cyclotomicBase n` is monic for `0 < n`. -/
theorem cyclotomicBase_monic {n : ℕ} (hn : 0 < n) : (cyclotomicBase n).Monic :=
  Polynomial.monic_X_pow_sub_C 1 hn.ne'

/-- `cyclotomicBase n` is nonzero for `0 < n`. -/
theorem cyclotomicBase_ne_zero {n : ℕ} (hn : 0 < n) : cyclotomicBase n ≠ 0 :=
  (cyclotomicBase_monic hn).ne_zero

/-- `cyclotomicBaseRat n` is nonzero for `0 < n`. -/
theorem cyclotomicBaseRat_ne_zero {n : ℕ} (hn : 0 < n) : cyclotomicBaseRat n ≠ 0 :=
  RatFunc.algebraMap_ne_zero (cyclotomicBase_ne_zero hn)

/-- `cyclotomicBase n` has degree `n`. -/
theorem cyclotomicBase_natDegree {n : ℕ} : (cyclotomicBase n).natDegree = n := by
  by_cases hn : n = 0
  · subst hn
    simp [cyclotomicBase]
  · simpa [cyclotomicBase] using Polynomial.natDegree_X_pow_sub_C (n := n) (1 : ℚ)

/-- `cyclotomicBase n` belongs to `MPol` for `0 < n`. -/
theorem cyclotomicBase_mem_MPol {n : ℕ} (hn : 0 < n) : cyclotomicBase n ∈ MPol := by
  refine ⟨cyclotomicBase_monic hn, fun z hz ↦ ⟨n, hn, ?_⟩⟩
  rw [cyclotomicBase, map_sub, map_pow, map_one, aeval_X, sub_eq_zero] at hz
  exact hz

/-- `cyclotomicBaseRat n` belongs to `MPolRatFunc` for `0 < n`. -/
theorem cyclotomicBaseRat_mem_MPolRatFunc {n : ℕ} (hn : 0 < n) :
    cyclotomicBaseRat n ∈ MPolRatFunc :=
  ⟨cyclotomicBase n, cyclotomicBase_mem_MPol hn, rfl⟩

/-- Factorization of `cyclotomicBase n` into cyclotomic polynomials over divisors of `n`. -/
theorem cyclotomicBase_eq_prod_cyclotomic {n : ℕ} (hn : 0 < n) :
    cyclotomicBase n = ∏ s ∈ n.divisors, Polynomial.cyclotomic s ℚ :=
  (Polynomial.prod_cyclotomic_eq_X_pow_sub_one hn ℚ).symm

/-- Divisibility equivalence `cyclotomicBase m ∣ cyclotomicBase n ↔ m ∣ n` for positive `m, n`. -/
theorem cyclotomicBase_dvd_iff {m n : ℕ} (hm : 0 < m) (hn : 0 < n) :
    cyclotomicBase m ∣ cyclotomicBase n ↔ m ∣ n := by
  constructor
  · rintro ⟨q, hq⟩
    set ζ := Complex.exp (2 * Real.pi * Complex.I / m)
    have hprim : IsPrimitiveRoot ζ m := Complex.isPrimitiveRoot_exp m hm.ne'
    have hz_m : (cyclotomicBase m).aeval ζ = 0 := by
      rw [cyclotomicBase, map_sub, map_pow, map_one, aeval_X, hprim.pow_eq_one, sub_self]
    have hz_n : ζ ^ n = 1 := by
      have h0 : (cyclotomicBase n).aeval ζ = 0 := by rw [hq, map_mul, hz_m, zero_mul]
      rwa [cyclotomicBase, map_sub, map_pow, map_one, aeval_X, sub_eq_zero] at h0
    exact hprim.pow_eq_one_iff_dvd n |>.mp hz_n
  · intro hdvd
    exact ⟨∏ x ∈ n.divisors \ m.divisors, Polynomial.cyclotomic x ℚ,
      (Polynomial.X_pow_sub_one_mul_prod_cyclotomic_eq_X_pow_sub_one_of_dvd ℚ
        hdvd hn.ne').symm⟩

/-- Quotient factorization
`cyclotomicBase n = cyclotomicBase m * ∏ s ∈ n.divisors \ m.divisors, Φ_s`. -/
theorem cyclotomicBase_eq_mul_prod_cyclotomic_of_dvd {m n : ℕ} (_hm : 0 < m) (hn : 0 < n)
    (hdvd : m ∣ n) :
    cyclotomicBase n =
      cyclotomicBase m * ∏ s ∈ n.divisors \ m.divisors, Polynomial.cyclotomic s ℚ :=
  (Polynomial.X_pow_sub_one_mul_prod_cyclotomic_eq_X_pow_sub_one_of_dvd ℚ hdvd hn.ne').symm

/-- LCM product identity for two cyclotomic base polynomials. -/
theorem cyclotomicBase_lcm_identity {a b : ℕ} (ha : 0 < a) (hb : 0 < b) :
    cyclotomicBase a * cyclotomicBase b =
      cyclotomicBase (Nat.gcd a b) *
        ∏ s ∈ a.divisors ∪ b.divisors, Polynomial.cyclotomic s ℚ := by
  have hgcd : 0 < Nat.gcd a b := Nat.gcd_pos_of_pos_left b ha
  rw [cyclotomicBase_eq_prod_cyclotomic ha, cyclotomicBase_eq_prod_cyclotomic hb,
    cyclotomicBase_eq_prod_cyclotomic hgcd]
  have hinter : a.divisors ∩ b.divisors = (Nat.gcd a b).divisors := by
    ext s
    simp [Nat.mem_divisors, Nat.dvd_gcd_iff, ha.ne', hb.ne', hgcd.ne']
  rw [← hinter, ← Finset.prod_union_inter, mul_comm]

/-- Rational-function LCM identity for two cyclotomic base polynomials. -/
theorem cyclotomicBaseRat_lcm_identity {a b : ℕ} (ha : 0 < a) (hb : 0 < b) :
    (cyclotomicBaseRat a * cyclotomicBaseRat b) / cyclotomicBaseRat (Nat.gcd a b) =
      algebraMap ℚ[X] (RatFunc ℚ) (∏ s ∈ a.divisors ∪ b.divisors, Polynomial.cyclotomic s ℚ) := by
  have hgcd : 0 < Nat.gcd a b := Nat.gcd_pos_of_pos_left b ha
  have hid := congrArg (algebraMap ℚ[X] (RatFunc ℚ)) (cyclotomicBase_lcm_identity ha hb)
  simp only [map_mul] at hid
  change cyclotomicBaseRat a * cyclotomicBaseRat b =
      cyclotomicBaseRat (Nat.gcd a b) *
        algebraMap ℚ[X] (RatFunc ℚ) (∏ s ∈ a.divisors ∪ b.divisors, Polynomial.cyclotomic s ℚ)
    at hid
  rw [hid, mul_div_cancel_left₀ _ (cyclotomicBaseRat_ne_zero hgcd)]

/-! ### Subset-incident-edge inequality on finite trees -/

private theorem walk_exists_boundary_edge {V : Type*} (G : SimpleGraph V) (V' : Finset V)
    {u a : V} (q : G.Walk u a) (hu : u ∈ V') (ha : a ∉ V') :
    ∃ (x : V) (hx : x ∈ V') (y : V) (_hy : y ∉ V'),
      G.Adj x y ∧
        (G.induce (V' : Set V)).connectedComponentMk ⟨x, hx⟩ =
          (G.induce (V' : Set V)).connectedComponentMk ⟨u, hu⟩ := by
  induction q with
  | nil => exact absurd hu ha
  | @cons u w a hadj q' ih =>
    by_cases hw : w ∈ V'
    · obtain ⟨x, hx, y, hy, hxy, hcc⟩ := ih hw ha
      refine ⟨x, hx, y, hy, hxy, hcc.trans ?_⟩
      exact SimpleGraph.ConnectedComponent.connectedComponentMk_eq_of_adj
        (show (G.induce (V' : Set V)).Adj ⟨w, hw⟩ ⟨u, hu⟩ from hadj.symm)
    · exact ⟨u, hu, w, hw, hadj, rfl⟩

/-- For any proper vertex subset `V'` of a finite tree `G`, `|V'|` is at most the number of edges
incident to at least one vertex in `V'`. -/
theorem isTree_card_subset_le_card_incidentEdges {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (hG : G.IsTree) (V' : Finset V)
    (hne : V' ≠ Finset.univ) :
    V'.card ≤ (G.edgeFinset.filter fun e ↦ ∃ v ∈ V', v ∈ e).card := by
  classical
  let E' := G.edgeFinset.filter fun e ↦ ∃ v ∈ V', v ∈ e
  let E₁ := G.edgeFinset.filter fun e ↦ (∃ v ∈ V', v ∈ e) ∧ (∃ w ∉ V', w ∈ e)
  let E₂ := G.edgeFinset.filter fun e ↦ ∀ v ∈ e, v ∈ V'
  have hdisj : Disjoint E₁ E₂ := by
    rw [Finset.disjoint_left]
    intro e he₁ he₂
    simp only [E₁, E₂, Finset.mem_filter] at he₁ he₂
    obtain ⟨w, hw, hwe⟩ := he₁.2.2
    exact hw (he₂.2 w hwe)
  have hunion : E' = E₁ ∪ E₂ := by
    ext e
    simp only [E', E₁, E₂, Finset.mem_union, Finset.mem_filter]
    constructor
    · rintro ⟨he, v, hv, hve⟩
      by_cases hw : ∃ w ∉ V', w ∈ e
      · exact Or.inl ⟨he, ⟨v, hv, hve⟩, hw⟩
      · exact Or.inr ⟨he, fun w hwe ↦ by_contra fun hnw ↦ hw ⟨w, hnw, hwe⟩⟩
    · rintro (⟨he, ⟨v, hv, hve⟩, _⟩ | ⟨he, hall⟩)
      · exact ⟨he, v, hv, hve⟩
      · exact ⟨he, e.out.1, hall _ (Sym2.out_fst_mem e), Sym2.out_fst_mem e⟩
  have hcard_E' : E'.card = E₁.card + E₂.card := by
    rw [hunion, Finset.card_union_of_disjoint hdisj]
  let F := G.induce (V' : Set V)
  have hF_edge : F.edgeFinset.card = E₂.card := by
    refine Finset.card_bij (fun e _ ↦ e.map Subtype.val) ?_ ?_ ?_
    · intro e he
      rw [SimpleGraph.mem_edgeFinset] at he
      induction e using Sym2.ind with
      | _ u v =>
        simp only [Sym2.map_mk, E₂, Finset.mem_filter, SimpleGraph.mem_edgeFinset,
          SimpleGraph.mem_edgeSet] at he ⊢
        refine ⟨he, fun w hw ↦ ?_⟩
        rw [Sym2.mem_iff] at hw
        rcases hw with rfl | rfl
        · exact u.2
        · exact v.2
    · intro e₁ _ e₂ _ h
      exact Sym2.map.injective Subtype.coe_injective h
    · intro e he
      simp only [E₂, Finset.mem_filter, SimpleGraph.mem_edgeFinset] at he
      induction e using Sym2.ind with
      | _ a b =>
        have ha : a ∈ V' := he.2 a (Sym2.mem_mk_left a b)
        have hb : b ∈ V' := he.2 b (Sym2.mem_mk_right a b)
        refine ⟨s(⟨a, ha⟩, ⟨b, hb⟩), ?_, rfl⟩
        rw [SimpleGraph.mem_edgeFinset, SimpleGraph.mem_edgeSet, SimpleGraph.induce_adj]
        exact he.1
  have hacyc : F.IsAcyclic := hG.isAcyclic.induce (V' : Set V)
  have heuler := hacyc.ncard_edgeSet_add_card_connectedComponent
  have hF_ncard : F.edgeSet.ncard = E₂.card := by
    rw [← SimpleGraph.coe_edgeFinset, Set.ncard_coe_finset, hF_edge]
  have hV'_ncard : Nat.card ↥(V' : Set V) = V'.card := Set.ncard_coe_finset V'
  rw [hF_ncard, hV'_ncard] at heuler
  obtain ⟨a, ha⟩ : ∃ a : V, a ∉ V' := by
    by_contra! hall
    exact hne (Finset.eq_univ_iff_forall.mpr hall)
  let φ : E₁ → F.ConnectedComponent := fun e ↦
    let h := (Finset.mem_filter.mp e.2).2.1
    F.connectedComponentMk ⟨h.choose, h.choose_spec.1⟩
  have hsurj : Function.Surjective φ := by
    intro C
    refine C.ind (fun ⟨u, hu⟩ ↦ ?_)
    obtain ⟨p⟩ := hG.connected u a
    obtain ⟨x, hx, y, hy, hxy, hcc⟩ := walk_exists_boundary_edge G V' p hu ha
    have he₁ : s(x, y) ∈ E₁ := by
      simp only [E₁, Finset.mem_filter, SimpleGraph.mem_edgeFinset, SimpleGraph.mem_edgeSet]
      exact ⟨hxy, ⟨x, hx, Sym2.mem_mk_left x y⟩, ⟨y, hy, Sym2.mem_mk_right x y⟩⟩
    refine ⟨⟨s(x, y), he₁⟩, ?_⟩
    dsimp only [φ]
    set h := (Finset.mem_filter.mp he₁).2.1
    have hmem : h.choose ∈ s(x, y) := h.choose_spec.2
    have hvx : h.choose = x := by
      rcases Sym2.mem_iff.mp hmem with h1 | h2
      · exact h1
      · exact absurd (h2 ▸ h.choose_spec.1) hy
    have hsub : (⟨h.choose, h.choose_spec.1⟩ : { z : V // z ∈ V' }) = ⟨x, hx⟩ :=
      Subtype.ext hvx
    rw [hsub]
    exact hcc
  have hcomp_le : Nat.card F.ConnectedComponent ≤ E₁.card := by
    have hcard := Nat.card_le_card_of_surjective φ hsurj
    simpa [Nat.card_eq_fintype_card] using hcard
  change V'.card ≤ E'.card
  omega

/-! ### Tree cyclotomic quotients -/

/-- The cyclotomic quotient associated to a finite graph `G` with vertex weights `ρV` and edge
weights `ρE`. -/
noncomputable def cyclotomicTreeQuotient {V : Type*} [Fintype V] (G : SimpleGraph V)
    (ρV : V → ℕ) (ρE : Sym2 V → ℕ) : RatFunc ℚ :=
  (cyclotomicBaseRat (Finset.univ.gcd ρV) *
    ∏ e ∈ (Set.toFinite G.edgeSet).toFinset, cyclotomicBaseRat (ρE e)) /
    ∏ v : V, cyclotomicBaseRat (ρV v)

theorem cyclotomicTreeQuotient_def {V : Type*} [Fintype V] (G : SimpleGraph V)
    (ρV : V → ℕ) (ρE : Sym2 V → ℕ) :
    cyclotomicTreeQuotient G ρV ρE =
      (cyclotomicBaseRat (Finset.univ.gcd ρV) *
        ∏ e ∈ (Set.toFinite G.edgeSet).toFinset, cyclotomicBaseRat (ρE e)) /
        ∏ v : V, cyclotomicBaseRat (ρV v) := by
  rfl

/-- Reformulation of `cyclotomicTreeQuotient` using `G.edgeFinset` when `[Fintype G.edgeSet]` is
available. -/
theorem cyclotomicTreeQuotient_eq {V : Type*} [Fintype V] (G : SimpleGraph V)
    [Fintype G.edgeSet] (ρV : V → ℕ) (ρE : Sym2 V → ℕ) :
    cyclotomicTreeQuotient G ρV ρE =
      (cyclotomicBaseRat (Finset.univ.gcd ρV) *
        ∏ e ∈ G.edgeFinset, cyclotomicBaseRat (ρE e)) /
        ∏ v : V, cyclotomicBaseRat (ρV v) := by
  rw [cyclotomicTreeQuotient_def]
  congr 3
  ext e
  simp

private theorem cyclotomicBase_eq_prod_pow_ind {S : Finset ℕ} {n : ℕ} (hn : 0 < n)
    (hsub : n.divisors ⊆ S) :
    cyclotomicBase n =
      ∏ s ∈ S, Polynomial.cyclotomic s ℚ ^ (if s ∣ n then (1 : ℕ) else 0) := by
  rw [cyclotomicBase_eq_prod_cyclotomic hn]
  have hfilter : S.filter (fun s ↦ s ∣ n) = n.divisors := by
    ext s
    simp only [Finset.mem_filter, Nat.mem_divisors]
    constructor
    · rintro ⟨_, hsn⟩
      exact ⟨hsn, hn.ne'⟩
    · rintro ⟨hsn, _⟩
      exact ⟨hsub (Nat.mem_divisors.mpr ⟨hsn, hn.ne'⟩), hsn⟩
  rw [← hfilter, Finset.prod_filter]
  refine Finset.prod_congr rfl fun s _ ↦ ?_
  split_ifs <;> simp

/-- For a finite tree `G` and positive vertex/edge weights `ρV, ρE` satisfying the divisibility
condition along every incident edge-vertex pair, `cyclotomicTreeQuotient G ρV ρE` belongs to
`MPolRatFunc`. -/
theorem cyclotomicTreeQuotient_mem_MPolRatFunc {V : Type*} [Fintype V] (G : SimpleGraph V)
    (hG : G.IsTree) (ρV : V → ℕ) (ρE : Sym2 V → ℕ) (hρV : ∀ v : V, 0 < ρV v)
    (hρE : ∀ e ∈ G.edgeSet, 0 < ρE e)
    (hdvd : ∀ (v : V) (e : Sym2 V), e ∈ G.edgeSet → v ∈ e → ρV v ∣ ρE e) :
    cyclotomicTreeQuotient G ρV ρE ∈ MPolRatFunc := by
  classical
  let E : Finset (Sym2 V) := (Set.toFinite G.edgeSet).toFinset
  have hE_eq : E = G.edgeFinset := by
    ext e
    simp [E]
  let d : ℕ := Finset.univ.gcd ρV
  have hdpos : 0 < d := by
    obtain ⟨v₀⟩ := hG.nonempty
    have hdv : d ∣ ρV v₀ := Finset.gcd_dvd (Finset.mem_univ v₀)
    exact Nat.pos_of_ne_zero fun hd0 ↦ by
      rw [hd0, zero_dvd_iff] at hdv
      exact (hρV v₀).ne' hdv
  let S : Finset ℕ :=
    d.divisors ∪ E.biUnion (fun e ↦ (ρE e).divisors) ∪
      Finset.univ.biUnion (fun v ↦ (ρV v).divisors)
  have hSpos : ∀ s ∈ S, 0 < s := by
    intro s hs
    simp only [S, Finset.mem_union, Finset.mem_biUnion, Finset.mem_univ, true_and] at hs
    rcases hs with (hs | ⟨e, _, hs⟩) | ⟨v, hs⟩
    · exact Nat.pos_of_mem_divisors hs
    · exact Nat.pos_of_mem_divisors hs
    · exact Nat.pos_of_mem_divisors hs
  have hd_sub : d.divisors ⊆ S :=
    Finset.subset_union_left.trans Finset.subset_union_left
  have hE_sub : ∀ e ∈ E, (ρE e).divisors ⊆ S := fun e he ↦
    (Finset.subset_biUnion_of_mem (fun e ↦ (ρE e).divisors) he).trans
      (Finset.subset_union_right.trans Finset.subset_union_left)
  have hV_sub : ∀ v : V, (ρV v).divisors ⊆ S := fun v ↦
    (Finset.subset_biUnion_of_mem (fun v ↦ (ρV v).divisors) (Finset.mem_univ v)).trans
      Finset.subset_union_right
  let ind : ℕ → ℕ → ℕ := fun s n ↦ if s ∣ n then 1 else 0
  let countN : ℕ → ℕ := fun s ↦ ind s d + ∑ e ∈ E, ind s (ρE e)
  let countD : ℕ → ℕ := fun s ↦ ∑ v : V, ind s (ρV v)
  let N : ℚ[X] := cyclotomicBase d * ∏ e ∈ E, cyclotomicBase (ρE e)
  let D : ℚ[X] := ∏ v : V, cyclotomicBase (ρV v)
  have hN_eq : N = ∏ s ∈ S, Polynomial.cyclotomic s ℚ ^ countN s := by
    have h₁ : cyclotomicBase d = ∏ s ∈ S, Polynomial.cyclotomic s ℚ ^ ind s d :=
      cyclotomicBase_eq_prod_pow_ind hdpos hd_sub
    have h₂ : (∏ e ∈ E, cyclotomicBase (ρE e)) =
        ∏ e ∈ E, ∏ s ∈ S, Polynomial.cyclotomic s ℚ ^ ind s (ρE e) := by
      refine Finset.prod_congr rfl fun e he ↦ ?_
      have heset : e ∈ G.edgeSet := by simpa [E] using he
      exact cyclotomicBase_eq_prod_pow_ind (hρE e heset) (hE_sub e he)
    dsimp only [N]
    rw [h₁, h₂, Finset.prod_comm, ← Finset.prod_mul_distrib]
    refine Finset.prod_congr rfl fun s _ ↦ ?_
    rw [Finset.prod_pow_eq_pow_sum, ← pow_add]
  have hD_eq : D = ∏ s ∈ S, Polynomial.cyclotomic s ℚ ^ countD s := by
    have h₁ : D = ∏ v : V, ∏ s ∈ S, Polynomial.cyclotomic s ℚ ^ ind s (ρV v) := by
      refine Finset.prod_congr rfl fun v _ ↦ ?_
      exact cyclotomicBase_eq_prod_pow_ind (hρV v) (hV_sub v)
    rw [h₁, Finset.prod_comm]
    refine Finset.prod_congr rfl fun s _ ↦ ?_
    rw [Finset.prod_pow_eq_pow_sum]
  have hle : ∀ s ∈ S, countD s ≤ countN s := by
    intro s _
    let V' : Finset V := Finset.univ.filter fun v ↦ s ∣ ρV v
    have hcountD : countD s = V'.card := by
      dsimp only [countD, ind]
      rw [← Finset.sum_filter (p := fun v ↦ s ∣ ρV v)]
      simp [V']
    by_cases huniv : V' = Finset.univ
    · have hsd : s ∣ d := Finset.dvd_gcd fun v _ ↦ by
        have hv : v ∈ V' := huniv ▸ Finset.mem_univ v
        exact (Finset.mem_filter.mp hv).2
      have hse : ∀ e ∈ E, s ∣ ρE e := by
        intro e he
        have heset : e ∈ G.edgeSet := by simpa [E] using he
        have hmem : e.out.1 ∈ e := Sym2.out_fst_mem e
        have hv : e.out.1 ∈ V' := huniv ▸ Finset.mem_univ _
        exact (Finset.mem_filter.mp hv).2.trans (hdvd e.out.1 e heset hmem)
      have hind_d : ind s d = 1 := ite_eq_left_iff.mpr fun h ↦ (h hsd).elim
      have hsum_E : (∑ e ∈ E, ind s (ρE e)) = E.card := by
        calc (∑ e ∈ E, ind s (ρE e))
            = ∑ _e ∈ E, 1 := Finset.sum_congr rfl fun e he ↦
              ite_eq_left_iff.mpr fun h ↦ (h (hse e he)).elim
          _ = E.card := by simp
      have hcardV : V'.card = Fintype.card V := by rw [huniv, Finset.card_univ]
      have htree : E.card + 1 = Fintype.card V := by
        rw [hE_eq]
        exact hG.card_edgeFinset
      dsimp only [countN]
      omega
    · have hineq := isTree_card_subset_le_card_incidentEdges G hG V' huniv
      let E' : Finset (Sym2 V) := E.filter fun e ↦ ∃ v ∈ V', v ∈ e
      have hE'_card : V'.card ≤ E'.card := by
        simpa [E', hE_eq] using hineq
      have hse' : ∀ e ∈ E', s ∣ ρE e := by
        intro e he
        simp only [E', Finset.mem_filter] at he
        obtain ⟨heE, v, hv, hve⟩ := he
        have heset : e ∈ G.edgeSet := by simpa [E] using heE
        exact (Finset.mem_filter.mp hv).2.trans (hdvd v e heset hve)
      have hsum_le : E'.card ≤ ∑ e ∈ E, ind s (ρE e) := by
        calc E'.card
            = ∑ _e ∈ E', 1 := by simp
          _ = ∑ e ∈ E', ind s (ρE e) := Finset.sum_congr rfl fun e he ↦
              (ite_eq_left_iff.mpr fun h ↦ (h (hse' e he)).elim).symm
          _ ≤ ∑ e ∈ E, ind s (ρE e) :=
            Finset.sum_le_sum_of_subset (Finset.filter_subset _ _)
      dsimp only [countN]
      omega
  let H : ℚ[X] := ∏ s ∈ S, Polynomial.cyclotomic s ℚ ^ (countN s - countD s)
  have hH_mem : H ∈ MPol :=
    prod_mem_MPol S _ fun s hs ↦ pow_mem_MPol (cyclotomic_mem_MPol (hSpos s hs)) _
  have hNDH : N = D * H := by
    rw [hN_eq, hD_eq, ← Finset.prod_mul_distrib]
    refine Finset.prod_congr rfl fun s hs ↦ ?_
    rw [← pow_add, Nat.add_sub_of_le (hle s hs)]
  have hD_ne : D ≠ 0 := by
    rw [Finset.prod_ne_zero_iff]
    intro v _
    exact cyclotomicBase_ne_zero (hρV v)
  have hDRat_ne : algebraMap ℚ[X] (RatFunc ℚ) D ≠ 0 := RatFunc.algebraMap_ne_zero hD_ne
  refine ⟨H, hH_mem, ?_⟩
  rw [cyclotomicTreeQuotient_def]
  have hnum : cyclotomicBaseRat d * ∏ e ∈ E, cyclotomicBaseRat (ρE e) =
      algebraMap ℚ[X] (RatFunc ℚ) N := by
    simp only [N, map_mul, map_prod]
    rfl
  have hden : (∏ v : V, cyclotomicBaseRat (ρV v)) = algebraMap ℚ[X] (RatFunc ℚ) D := by
    simp only [D, map_prod]
    rfl
  change (cyclotomicBaseRat d * ∏ e ∈ E, cyclotomicBaseRat (ρE e)) /
      (∏ v : V, cyclotomicBaseRat (ρV v)) = algebraMap ℚ[X] (RatFunc ℚ) H
  rw [hnum, hden, hNDH, map_mul, mul_div_cancel_left₀ _ hDRat_ne]

/-- Variant of `cyclotomicTreeQuotient_mem_MPolRatFunc` stated with `G.edgeFinset`. -/
theorem cyclotomicTreeQuotient_mem_MPolRatFunc_edgeFinset {V : Type*} [Fintype V]
    (G : SimpleGraph V) [Fintype G.edgeSet] (hG : G.IsTree) (ρV : V → ℕ) (ρE : Sym2 V → ℕ)
    (hρV : ∀ v : V, 0 < ρV v) (hρE : ∀ e ∈ G.edgeFinset, 0 < ρE e)
    (hdvd : ∀ (v : V) (e : Sym2 V), e ∈ G.edgeFinset → v ∈ e → ρV v ∣ ρE e) :
    cyclotomicTreeQuotient G ρV ρE ∈ MPolRatFunc :=
  cyclotomicTreeQuotient_mem_MPolRatFunc G hG ρV ρE hρV
    (fun e he ↦ hρE e (G.mem_edgeFinset.mpr he))
    (fun v e he hv ↦ hdvd v e (G.mem_edgeFinset.mpr he) hv)

end Papers.arxiv_2409_11559
