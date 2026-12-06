module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Talia Fernós, "Le Conte de la Mesure sur
   les Complexes Cubiques CAT(0)", arXiv:2403.16360v1, https://arxiv.org/abs/2403.16360. Original
   paper copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.GroupTheory.Geometric.CubeComplexes
public import Mathlib.Data.Finset.Card
public import Mathlib.Topology.Constructions

import Mathlib.Data.Set.Card

/-!
# Median Algebras, Helly's Theorem, and Signed-Permutation Rigidity

Self-contained foundational infrastructure for median algebras, topological median algebras,
convexity and halfspaces, the finite Helly property for convex subsets of a median algebra, and
signed-permutation rigidity for Hamming isometries of median cube sets
(`PaperLib.CubicalComplex.IsMedianCubeSet`).

## Main declarations

- `Papers.arxiv_2403_16360.MedianAlgebra`, `Papers.arxiv_2403_16360.MedianAlgebra.interval`,
  `Papers.arxiv_2403_16360.MedianAlgebra.IsConvex`,
  `Papers.arxiv_2403_16360.MedianAlgebra.IsHalfSpace`,
  `Papers.arxiv_2403_16360.MedianAlgebra.ContinuousMedian`: median algebra axioms, intervals,
  convexity, halfspaces, and jointly continuous medians.
- `Papers.arxiv_2403_16360.MedianAlgebra.sInter_finset_nonempty_of_pairwise_nonempty_inter`:
  Helly's theorem for finite pairwise-intersecting families of convex subsets in a median algebra.
- `Papers.arxiv_2403_16360.IsMedianSubalgebra`: median-closed subsets and inherited median algebra
  instances on `Bool`, products, dependent functions, and median subalgebras.
- `Papers.arxiv_2403_16360.exists_signedPerm_of_hammingIso`: every Hamming-distance-preserving
  bijection `V ≃ V` of a median cube set `V ⊆ (H → Bool)` is given on `activeCoords V` by a signed
  permutation `(σ, ε)`.
-/

public section

open Set Topology

namespace Papers.arxiv_2403_16360

/-! ### Median algebras, intervals, convexity, and continuous medians -/

/-- A **median algebra** `(M, median)` is a set equipped with a symmetric, majority, distributive
ternary median operation. -/
class MedianAlgebra (M : Type*) where
  /-- The ternary median operation `m(x, y, z)`. -/
  median : M → M → M → M
  /-- Right commutativity `m(x, y, z) = m(x, z, y)`. -/
  median_comm_right : ∀ x y z : M, median x y z = median x z y
  /-- Left commutativity `m(x, y, z) = m(y, x, z)`. -/
  median_comm_left : ∀ x y z : M, median x y z = median y x z
  /-- Majority law `m(x, x, y) = x`. -/
  median_self_left : ∀ x y : M, median x x y = x
  /-- Ternary self-distributivity `m(x, y, m(z, u, v)) = m(m(x, y, z), m(x, y, u), v)`. -/
  median_distrib : ∀ x y z u v : M,
    median x y (median z u v) = median (median x y z) (median x y u) v

namespace MedianAlgebra

section Basic

variable {M : Type*} [MedianAlgebra M]

@[simp] theorem median_self_mid (x y : M) : median x y x = x := by
  rw [median_comm_right, median_self_left]

@[simp] theorem median_self_right (x y : M) : median x y y = y := by
  rw [median_comm_left, median_comm_right, median_self_left]

theorem median_rotate (x y z : M) : median x y z = median y z x := by
  rw [median_comm_left, median_comm_right]

/-- The median interval `[x, y] = {z | m(x, y, z) = z}`. -/
@[expose] def interval (x y : M) : Set M := {z : M | median x y z = z}

lemma interval_def (x y : M) : interval x y = {z : M | median x y z = z} := by rfl

@[simp, grind =] lemma mem_interval_iff {x y z : M} :
    z ∈ interval x y ↔ median x y z = z := by exact Iff.rfl

theorem left_mem_interval (x y : M) : x ∈ interval x y :=
  median_self_mid x y

theorem right_mem_interval (x y : M) : y ∈ interval x y :=
  median_self_right x y

theorem interval_comm (x y : M) : interval x y = interval y x := by
  ext z
  simp only [mem_interval_iff, median_comm_left]

theorem median_mem_interval (x y z : M) : median x y z ∈ interval x y := by
  rw [mem_interval_iff, median_distrib, median_self_mid, median_self_right]

/-- A subset `s ⊆ M` of a median algebra is **convex** if it contains `[x, y]` for all
`x, y ∈ s`. -/
@[expose] def IsConvex (s : Set M) : Prop :=
  ∀ ⦃x⦄, x ∈ s → ∀ ⦃y⦄, y ∈ s → ∀ ⦃z⦄, z ∈ interval x y → z ∈ s

lemma isConvex_def (s : Set M) :
    IsConvex s = (∀ ⦃x⦄, x ∈ s → ∀ ⦃y⦄, y ∈ s → ∀ ⦃z⦄, z ∈ interval x y → z ∈ s) := by rfl

lemma isConvex_iff {s : Set M} :
    IsConvex s ↔ ∀ ⦃x⦄, x ∈ s → ∀ ⦃y⦄, y ∈ s → ∀ ⦃z⦄, z ∈ interval x y → z ∈ s := by
  exact Iff.rfl

/-- A **halfspace** in a median algebra is a nonempty proper convex subset with convex
complement. -/
@[expose] def IsHalfSpace (s : Set M) : Prop :=
  s.Nonempty ∧ sᶜ.Nonempty ∧ IsConvex s ∧ IsConvex sᶜ

lemma isHalfSpace_def (s : Set M) :
    IsHalfSpace s = (s.Nonempty ∧ sᶜ.Nonempty ∧ IsConvex s ∧ IsConvex sᶜ) := by rfl

lemma isHalfSpace_iff {s : Set M} :
    IsHalfSpace s ↔ s.Nonempty ∧ sᶜ.Nonempty ∧ IsConvex s ∧ IsConvex sᶜ := by
  exact Iff.rfl

/-- **Helly's theorem** for median algebras: any finite nonempty pairwise-intersecting family of
convex subsets has nonempty total intersection. -/
theorem sInter_finset_nonempty_of_pairwise_nonempty_inter {ι : Type*}
    {s : Finset ι} {C : ι → Set M} (hs : s.Nonempty)
    (hconv : ∀ i ∈ s, IsConvex (C i))
    (hpw : ∀ i ∈ s, ∀ j ∈ s, (C i ∩ C j).Nonempty) :
    (⋂ i ∈ s, C i).Nonempty := by
  classical
  induction hn : s.card using Nat.strong_induction_on generalizing s with
  | ind n ih =>
    rcases Nat.lt_or_ge n 3 with hlt | hge
    · have hpos : 0 < s.card := Finset.card_pos.mpr hs
      rw [hn] at hpos
      have hn12 : n = 1 ∨ n = 2 := by omega
      rcases hn12 with rfl | rfl
      · obtain ⟨a, rfl⟩ := Finset.card_eq_one.mp hn
        obtain ⟨x, hx, _⟩ := hpw a (Finset.mem_singleton_self a) a (Finset.mem_singleton_self a)
        exact ⟨x, by simpa using hx⟩
      · obtain ⟨a, b, -, rfl⟩ := Finset.card_eq_two.mp hn
        obtain ⟨x, hxa, hxb⟩ := hpw a (by simp) b (by simp)
        refine ⟨x, Set.mem_iInter₂.mpr fun i hi ↦ ?_⟩
        simp only [Finset.mem_insert, Finset.mem_singleton] at hi
        rcases hi with rfl | rfl
        · exact hxa
        · exact hxb
    · have hcard : 3 ≤ s.card := hn ▸ hge
      obtain ⟨a, ha⟩ := hs
      have hcard_a : 2 ≤ (s.erase a).card := by
        rw [Finset.card_erase_of_mem ha]
        omega
      obtain ⟨b, hb_er⟩ := Finset.card_pos.mp (by omega : 0 < (s.erase a).card)
      have hb : b ∈ s := Finset.mem_of_mem_erase hb_er
      have hba : b ≠ a := Finset.ne_of_mem_erase hb_er
      have hcard_ab : 1 ≤ ((s.erase a).erase b).card := by
        rw [Finset.card_erase_of_mem hb_er]
        omega
      obtain ⟨c, hc_er⟩ := Finset.card_pos.mp (by omega : 0 < ((s.erase a).erase b).card)
      have hc_a : c ∈ s.erase a := Finset.mem_of_mem_erase hc_er
      have hc : c ∈ s := Finset.mem_of_mem_erase hc_a
      have hcb : c ≠ b := Finset.ne_of_mem_erase hc_er
      have hca : c ≠ a := Finset.ne_of_mem_erase hc_a
      have hstep : ∀ d ∈ s, (⋂ i ∈ s.erase d, C i).Nonempty := fun d hd ↦ by
        have hlt_n : (s.erase d).card < n := by
          rw [Finset.card_erase_of_mem hd, hn]
          omega
        have hne_d : (s.erase d).Nonempty := Finset.card_pos.mp (by
          rw [Finset.card_erase_of_mem hd, hn]; omega)
        exact ih (s.erase d).card hlt_n hne_d
          (fun i hi ↦ hconv i (Finset.mem_of_mem_erase hi))
          (fun i hi j hj ↦ hpw i (Finset.mem_of_mem_erase hi) j (Finset.mem_of_mem_erase hj))
          rfl
      obtain ⟨x₁, hx₁⟩ := hstep a ha
      obtain ⟨x₂, hx₂⟩ := hstep b hb
      obtain ⟨x₃, hx₃⟩ := hstep c hc
      rw [Set.mem_iInter₂] at hx₁ hx₂ hx₃
      refine ⟨median x₁ x₂ x₃, Set.mem_iInter₂.mpr fun i hi ↦ ?_⟩
      by_cases hia : i = a
      · subst hia
        have h₂ : x₂ ∈ C i := hx₂ i (Finset.mem_erase.mpr ⟨hba.symm, hi⟩)
        have h₃ : x₃ ∈ C i := hx₃ i (Finset.mem_erase.mpr ⟨hca.symm, hi⟩)
        rw [median_rotate]
        exact hconv i hi h₂ h₃ (median_mem_interval x₂ x₃ x₁)
      · by_cases hib : i = b
        · subst hib
          have h₁ : x₁ ∈ C i := hx₁ i (Finset.mem_erase.mpr ⟨hba, hi⟩)
          have h₃ : x₃ ∈ C i := hx₃ i (Finset.mem_erase.mpr ⟨hcb.symm, hi⟩)
          rw [median_comm_right]
          exact hconv i hi h₁ h₃ (median_mem_interval x₁ x₃ x₂)
        · have h₁ : x₁ ∈ C i := hx₁ i (Finset.mem_erase.mpr ⟨hia, hi⟩)
          have h₂ : x₂ ∈ C i := hx₂ i (Finset.mem_erase.mpr ⟨hib, hi⟩)
          exact hconv i hi h₁ h₂ (median_mem_interval x₁ x₂ x₃)

end Basic

section Topological

/-- A topological median algebra has a jointly continuous ternary median operation. -/
class ContinuousMedian (M : Type*) [TopologicalSpace M] [MedianAlgebra M] : Prop where
  /-- Joint continuity of `median : M × M × M → M`. -/
  continuous_median : Continuous (fun p : M × M × M ↦ median p.1 p.2.1 p.2.2)

theorem isClosed_interval {M : Type*} [TopologicalSpace M] [T2Space M] [MedianAlgebra M]
    [ContinuousMedian M] (x y : M) : IsClosed (interval x y) := by
  have hcont : Continuous (fun z : M ↦ median x y z) :=
    ContinuousMedian.continuous_median.comp
      (continuous_const.prodMk (continuous_const.prodMk continuous_id))
  exact isClosed_eq hcont continuous_id

end Topological

end MedianAlgebra

/-! ### Standard median algebra instances -/

instance instMedianAlgebraBool : MedianAlgebra Bool where
  median := Bool.median3
  median_comm_right := Bool.median3_comm_right
  median_comm_left := Bool.median3_comm_left
  median_self_left := Bool.median3_self_left
  median_distrib := Bool.median3_median3_distrib_right

@[simp] lemma bool_median_eq (a b c : Bool) :
    MedianAlgebra.median a b c = Bool.median3 a b c := rfl

instance instMedianAlgebraProd {M N : Type*} [MedianAlgebra M] [MedianAlgebra N] :
    MedianAlgebra (M × N) where
  median x y z := (MedianAlgebra.median x.1 y.1 z.1, MedianAlgebra.median x.2 y.2 z.2)
  median_comm_right x y z :=
    Prod.ext (MedianAlgebra.median_comm_right x.1 y.1 z.1)
      (MedianAlgebra.median_comm_right x.2 y.2 z.2)
  median_comm_left x y z :=
    Prod.ext (MedianAlgebra.median_comm_left x.1 y.1 z.1)
      (MedianAlgebra.median_comm_left x.2 y.2 z.2)
  median_self_left x y :=
    Prod.ext (MedianAlgebra.median_self_left x.1 y.1)
      (MedianAlgebra.median_self_left x.2 y.2)
  median_distrib x y z u v :=
    Prod.ext (MedianAlgebra.median_distrib x.1 y.1 z.1 u.1 v.1)
      (MedianAlgebra.median_distrib x.2 y.2 z.2 u.2 v.2)

@[simp] lemma prod_median_apply {M N : Type*} [MedianAlgebra M] [MedianAlgebra N]
    (x y z : M × N) :
    MedianAlgebra.median x y z =
      (MedianAlgebra.median x.1 y.1 z.1, MedianAlgebra.median x.2 y.2 z.2) := rfl

instance instMedianAlgebraPi {ι : Type*} {α : ι → Type*} [∀ i, MedianAlgebra (α i)] :
    MedianAlgebra (∀ i, α i) where
  median x y z i := MedianAlgebra.median (x i) (y i) (z i)
  median_comm_right x y z := funext fun i ↦ MedianAlgebra.median_comm_right (x i) (y i) (z i)
  median_comm_left x y z := funext fun i ↦ MedianAlgebra.median_comm_left (x i) (y i) (z i)
  median_self_left x y := funext fun i ↦ MedianAlgebra.median_self_left (x i) (y i)
  median_distrib x y z u v :=
    funext fun i ↦ MedianAlgebra.median_distrib (x i) (y i) (z i) (u i) (v i)

@[simp] lemma pi_median_apply {ι : Type*} {α : ι → Type*} [∀ i, MedianAlgebra (α i)]
    (x y z : ∀ i, α i) (i : ι) :
    MedianAlgebra.median x y z i = MedianAlgebra.median (x i) (y i) (z i) := rfl

/-- A subset `S ⊆ M` closed under the ternary median operation. -/
class IsMedianSubalgebra {M : Type*} [MedianAlgebra M] (S : Set M) : Prop where
  /-- Closure under ternary medians. -/
  median_mem : ∀ ⦃x y z : M⦄, x ∈ S → y ∈ S → z ∈ S → MedianAlgebra.median x y z ∈ S

instance instMedianAlgebraSubtype {M : Type*} [MedianAlgebra M] {S : Set M}
    [IsMedianSubalgebra S] : MedianAlgebra S where
  median x y z := ⟨MedianAlgebra.median x.1 y.1 z.1, IsMedianSubalgebra.median_mem x.2 y.2 z.2⟩
  median_comm_right x y z := Subtype.ext (MedianAlgebra.median_comm_right x.1 y.1 z.1)
  median_comm_left x y z := Subtype.ext (MedianAlgebra.median_comm_left x.1 y.1 z.1)
  median_self_left x y := Subtype.ext (MedianAlgebra.median_self_left x.1 y.1)
  median_distrib x y z u v := Subtype.ext (MedianAlgebra.median_distrib x.1 y.1 z.1 u.1 v.1)

@[simp] lemma subtype_coe_median {M : Type*} [MedianAlgebra M] {S : Set M}
    [IsMedianSubalgebra S] (x y z : S) :
    (MedianAlgebra.median x y z).1 = MedianAlgebra.median x.1 y.1 z.1 := rfl

/-! ### Signed-permutation rigidity for Hamming isometries of median cube sets -/

section SignedPermRigidity

variable {H : Type*}

private lemma diffSet_flipCoord_eq_insert {a b : H → Bool} {j : H} (heq : b j = a j) :
    PaperLib.CubicalComplex.diffSet (PaperLib.CubicalComplex.flipCoord a j) b =
      insert j (PaperLib.CubicalComplex.diffSet a b) := by
  ext k
  by_cases hkj : k = j
  · subst hkj
    simp only [PaperLib.CubicalComplex.mem_diffSet_iff, PaperLib.CubicalComplex.flipCoord_self,
      Set.mem_insert_iff, true_or, iff_true, heq]
    cases a k <;> decide
  · simp [PaperLib.CubicalComplex.flipCoord_ne, hkj]

private lemma eq_at_coord_iff_ncard_flipCoord_eq_succ {a b : H → Bool} {j : H}
    (hfin : (PaperLib.CubicalComplex.diffSet a b).Finite) :
    b j = a j ↔
      (PaperLib.CubicalComplex.diffSet (PaperLib.CubicalComplex.flipCoord a j) b).ncard =
        (PaperLib.CubicalComplex.diffSet a b).ncard + 1 := by
  constructor
  · intro heq
    have hj_not : j ∉ PaperLib.CubicalComplex.diffSet a b := by
      simp [PaperLib.CubicalComplex.mem_diffSet_iff, heq]
    rw [diffSet_flipCoord_eq_insert heq, Set.ncard_insert_of_notMem hj_not hfin]
  · intro hcard
    by_contra hne
    have hj_mem : j ∈ PaperLib.CubicalComplex.diffSet a b := fun h ↦ hne h.symm
    have hdiff := PaperLib.CubicalComplex.diffSet_flipCoord_of_mem hj_mem
    have hcard_sdiff :
        (PaperLib.CubicalComplex.diffSet (PaperLib.CubicalComplex.flipCoord a j) b).ncard + 1 =
          (PaperLib.CubicalComplex.diffSet a b).ncard := by
      rw [hdiff, ← Set.ncard_insert_of_notMem (by simp : j ∉ _ \ {j}) (hfin.sdiff),
        Set.insert_sdiff_singleton, Set.insert_eq_of_mem hj_mem]
    omega

private lemma exists_coord_sign_of_hammingIso {V : Set (H → Bool)}
    [PaperLib.CubicalComplex.IsMedianCubeSet V] (f : V ≃ V)
    (hf : ∀ u v : V,
      (PaperLib.CubicalComplex.diffSet (f u).1 (f v).1).ncard =
        (PaperLib.CubicalComplex.diffSet u.1 v.1).ncard) :
    ∃ (σ : PaperLib.CubicalComplex.activeCoords V → PaperLib.CubicalComplex.activeCoords V)
      (ε : PaperLib.CubicalComplex.activeCoords V → Bool),
      ∀ (v : H → Bool) (hv : v ∈ V) (h : PaperLib.CubicalComplex.activeCoords V),
        (f ⟨v, hv⟩).1 (σ h).1 = xor (v h.1) (ε h) := by
  have hex : ∀ h : PaperLib.CubicalComplex.activeCoords V,
      ∃ (k : PaperLib.CubicalComplex.activeCoords V) (e : Bool),
        ∀ (v : H → Bool) (hv : v ∈ V), (f ⟨v, hv⟩).1 k.1 = xor (v h.1) e := by
    intro h
    obtain ⟨u₀, hu₀⟩ := PaperLib.CubicalComplex.nonempty_carrier_of_mem_activeCoords h.2
    let u₁ : H → Bool := PaperLib.CubicalComplex.flipCoord u₀ h.1
    have hu₀V : u₀ ∈ V := hu₀.1
    have hu₀h : u₀ h.1 = false := hu₀.2.1
    have hu₁V : u₁ ∈ V := hu₀.2.2
    have hcard1 :
        (PaperLib.CubicalComplex.diffSet (f ⟨u₀, hu₀V⟩).1 (f ⟨u₁, hu₁V⟩).1).ncard = 1 := by
      rw [hf ⟨u₀, hu₀V⟩ ⟨u₁, hu₁V⟩, PaperLib.CubicalComplex.diffSet_flipCoord_self,
        Set.ncard_singleton]
    obtain ⟨k, hk_eq⟩ := Set.ncard_eq_one.mp hcard1
    have hk_diff : (f ⟨u₀, hu₀V⟩).1 k ≠ (f ⟨u₁, hu₁V⟩).1 k := by
      have hk_mem : k ∈ PaperLib.CubicalComplex.diffSet (f ⟨u₀, hu₀V⟩).1 (f ⟨u₁, hu₁V⟩).1 := by
        rw [hk_eq]; exact Set.mem_singleton k
      exact hk_mem
    have hk_act : k ∈ PaperLib.CubicalComplex.activeCoords V :=
      ⟨(f ⟨u₀, hu₀V⟩).1, (f ⟨u₀, hu₀V⟩).2, (f ⟨u₁, hu₁V⟩).1, (f ⟨u₁, hu₁V⟩).2, hk_diff⟩
    have hf1_eq : (f ⟨u₁, hu₁V⟩).1 = PaperLib.CubicalComplex.flipCoord (f ⟨u₀, hu₀V⟩).1 k := by
      ext j
      by_cases hjk : j = k
      · subst hjk
        rw [PaperLib.CubicalComplex.flipCoord_self]
        cases ha : (f ⟨u₀, hu₀V⟩).1 j <;> cases hb : (f ⟨u₁, hu₁V⟩).1 j <;>
          simp [ha, hb] at hk_diff ⊢
      · rw [PaperLib.CubicalComplex.flipCoord_ne _ hjk]
        by_contra hne
        have hj_mem : j ∈ PaperLib.CubicalComplex.diffSet (f ⟨u₀, hu₀V⟩).1 (f ⟨u₁, hu₁V⟩).1 :=
          fun heq ↦ hne heq.symm
        rw [hk_eq, Set.mem_singleton_iff] at hj_mem
        exact hjk hj_mem
    refine ⟨⟨k, hk_act⟩, (f ⟨u₀, hu₀V⟩).1 k, fun v hv ↦ ?_⟩
    have hiff₁ : v h.1 = false ↔
        (PaperLib.CubicalComplex.diffSet u₁ v).ncard =
          (PaperLib.CubicalComplex.diffSet u₀ v).ncard + 1 := by
      simpa only [u₁, hu₀h] using
        eq_at_coord_iff_ncard_flipCoord_eq_succ
          (PaperLib.CubicalComplex.IsMedianCubeSet.finite_diffSet hu₀V hv) (j := h.1)
    have hiff₂ : (f ⟨v, hv⟩).1 k = (f ⟨u₀, hu₀V⟩).1 k ↔
        (PaperLib.CubicalComplex.diffSet (f ⟨u₁, hu₁V⟩).1 (f ⟨v, hv⟩).1).ncard =
          (PaperLib.CubicalComplex.diffSet (f ⟨u₀, hu₀V⟩).1 (f ⟨v, hv⟩).1).ncard + 1 := by
      simpa only [hf1_eq] using
        eq_at_coord_iff_ncard_flipCoord_eq_succ
          (PaperLib.CubicalComplex.IsMedianCubeSet.finite_diffSet (f ⟨u₀, hu₀V⟩).2
            (f ⟨v, hv⟩).2) (j := k)
    have heqv : v h.1 = false ↔ (f ⟨v, hv⟩).1 k = (f ⟨u₀, hu₀V⟩).1 k := by
      rw [hiff₁, hiff₂, hf ⟨u₁, hu₁V⟩ ⟨v, hv⟩, hf ⟨u₀, hu₀V⟩ ⟨v, hv⟩]
    cases hv' : v h.1 <;> cases he : (f ⟨u₀, hu₀V⟩).1 k <;> cases hfv : (f ⟨v, hv⟩).1 k <;>
      simp [hv', he, hfv] at heqv ⊢
  choose σ ε hspec using hex
  exact ⟨σ, ε, fun v hv h ↦ hspec h v hv⟩

/-- **Signed-permutation rigidity**: every Hamming-distance-preserving bijection `f : V ≃ V` of a
median cube set `V ⊆ (H → Bool)` acts on `activeCoords V` by a signed permutation `(σ, ε)`. -/
theorem exists_signedPerm_of_hammingIso {V : Set (H → Bool)}
    [PaperLib.CubicalComplex.IsMedianCubeSet V] (f : V ≃ V)
    (hf : ∀ u v : V,
      (PaperLib.CubicalComplex.diffSet (f u).1 (f v).1).ncard =
        (PaperLib.CubicalComplex.diffSet u.1 v.1).ncard) :
    ∃ (σ : PaperLib.CubicalComplex.activeCoords V ≃ PaperLib.CubicalComplex.activeCoords V)
      (ε : PaperLib.CubicalComplex.activeCoords V → Bool),
      ∀ (v : H → Bool) (hv : v ∈ V) (h : PaperLib.CubicalComplex.activeCoords V),
        (f ⟨v, hv⟩).1 (σ h).1 = xor (v h.1) (ε h) := by
  obtain ⟨σFun, ε, hspec⟩ := exists_coord_sign_of_hammingIso f hf
  have hf_inv : ∀ u v : V,
      (PaperLib.CubicalComplex.diffSet (f.symm u).1 (f.symm v).1).ncard =
        (PaperLib.CubicalComplex.diffSet u.1 v.1).ncard := fun u v ↦ by
    have h := hf (f.symm u) (f.symm v)
    simpa only [Equiv.apply_symm_apply] using h.symm
  obtain ⟨τFun, δ, hspec_inv⟩ := exists_coord_sign_of_hammingIso f.symm hf_inv
  have hleft : Function.LeftInverse τFun σFun := fun h ↦ by
    obtain ⟨u₀, hu₀⟩ := PaperLib.CubicalComplex.nonempty_carrier_of_mem_activeCoords h.2
    let u₁ : H → Bool := PaperLib.CubicalComplex.flipCoord u₀ h.1
    have h1 := hspec u₀ hu₀.1 h
    have h2 := hspec u₁ hu₀.2.2 h
    rw [show u₁ h.1 = !u₀ h.1 from PaperLib.CubicalComplex.flipCoord_self u₀ h.1] at h2
    have hne_f : (f ⟨u₀, hu₀.1⟩).1 (σFun h).1 ≠ (f ⟨u₁, hu₀.2.2⟩).1 (σFun h).1 := by
      rw [h1, h2]
      cases u₀ h.1 <;> cases ε h <;> decide
    have hi1 := hspec_inv (f ⟨u₀, hu₀.1⟩).1 (f ⟨u₀, hu₀.1⟩).2 (σFun h)
    have hi2 := hspec_inv (f ⟨u₁, hu₀.2.2⟩).1 (f ⟨u₁, hu₀.2.2⟩).2 (σFun h)
    have hne_u : u₀ (τFun (σFun h)).1 ≠ u₁ (τFun (σFun h)).1 := by
      have heq1 : (f.symm (f ⟨u₀, hu₀.1⟩)).1 = u₀ := by simp
      have heq2 : (f.symm (f ⟨u₁, hu₀.2.2⟩)).1 = u₁ := by simp
      rw [← heq1, ← heq2]
      change (f.symm ⟨(f ⟨u₀, hu₀.1⟩).1, (f ⟨u₀, hu₀.1⟩).2⟩).1 (τFun (σFun h)).1 ≠
        (f.symm ⟨(f ⟨u₁, hu₀.2.2⟩).1, (f ⟨u₁, hu₀.2.2⟩).2⟩).1 (τFun (σFun h)).1
      rw [hi1, hi2]
      intro hcontra
      exact hne_f (Bool.xor_left_inj.mp hcontra)
    apply Subtype.ext
    by_contra hne_coord
    exact hne_u (PaperLib.CubicalComplex.flipCoord_ne u₀ hne_coord).symm
  have hright : Function.RightInverse τFun σFun := fun k ↦ by
    obtain ⟨w₀, hw₀⟩ := PaperLib.CubicalComplex.nonempty_carrier_of_mem_activeCoords k.2
    let w₁ : H → Bool := PaperLib.CubicalComplex.flipCoord w₀ k.1
    have h1 := hspec_inv w₀ hw₀.1 k
    have h2 := hspec_inv w₁ hw₀.2.2 k
    rw [show w₁ k.1 = !w₀ k.1 from PaperLib.CubicalComplex.flipCoord_self w₀ k.1] at h2
    have hne_f : (f.symm ⟨w₀, hw₀.1⟩).1 (τFun k).1 ≠ (f.symm ⟨w₁, hw₀.2.2⟩).1 (τFun k).1 := by
      rw [h1, h2]
      cases w₀ k.1 <;> cases δ k <;> decide
    have hi1 := hspec (f.symm ⟨w₀, hw₀.1⟩).1 (f.symm ⟨w₀, hw₀.1⟩).2 (τFun k)
    have hi2 := hspec (f.symm ⟨w₁, hw₀.2.2⟩).1 (f.symm ⟨w₁, hw₀.2.2⟩).2 (τFun k)
    have hne_w : w₀ (σFun (τFun k)).1 ≠ w₁ (σFun (τFun k)).1 := by
      have heq1 : (f (f.symm ⟨w₀, hw₀.1⟩)).1 = w₀ := by simp
      have heq2 : (f (f.symm ⟨w₁, hw₀.2.2⟩)).1 = w₁ := by simp
      rw [← heq1, ← heq2]
      change (f ⟨(f.symm ⟨w₀, hw₀.1⟩).1, (f.symm ⟨w₀, hw₀.1⟩).2⟩).1 (σFun (τFun k)).1 ≠
        (f ⟨(f.symm ⟨w₁, hw₀.2.2⟩).1, (f.symm ⟨w₁, hw₀.2.2⟩).2⟩).1 (σFun (τFun k)).1
      rw [hi1, hi2]
      intro hcontra
      exact hne_f (Bool.xor_left_inj.mp hcontra)
    apply Subtype.ext
    by_contra hne_coord
    exact hne_w (PaperLib.CubicalComplex.flipCoord_ne w₀ hne_coord).symm
  exact ⟨⟨σFun, τFun, hleft, hright⟩, ε, hspec⟩

end SignedPermRigidity

end Papers.arxiv_2403_16360
