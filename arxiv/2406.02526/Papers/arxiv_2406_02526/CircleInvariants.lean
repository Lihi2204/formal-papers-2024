module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: S. S. Podkorytov, "Homotopy similarity of
   maps. Maps of the circle", arXiv:2406.02526, https://arxiv.org/abs/2406.02526. Original paper
   copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Data.ENat.Lattice
public import Mathlib.RingTheory.Ideal.Operations
public import Papers.arxiv_2406_02526.CircleEnsemble
public import TauCeti.Algebra.MonoidAlgebra.Augmentation
public import TauCeti.AlgebraicTopology.UniversalCover.Circle.FundamentalGroup
public import TauCeti.Topology.CWComplex.Classical.Image
public import TauCeti.Topology.CWComplex.Classical.WedgeCircles

import Mathlib.Algebra.BigOperators.Ring.Finset
import TauCeti.Algebra.MonoidAlgebra.Exactness

/-!
# Finite-Order Invariants on the Fundamental Group and Group-Ring Degree

This module formalizes §12 of Podkorytov's paper under standard Lean axioms, proving that on any
Hausdorff CW complex `Y` the homotopy-invariant order `ord f` of a function
`f : FundamentalGroup Y y₀ → L` into an abelian group `L` coincides with its algebraic group-ring
degree `deg f` in `WithBot ℕ∞` (`{-\infty, 0, 1, ..., \infty}`).

First, we define the integral group-ring augmentation ideal `augmentationIdeal G` and tuple-product
homomorphism `groupRingTupleProd : ((Fin n → G) →₀ ℤ) →+ MonoidAlgebra ℤ G`, and prove that any
formal tuple combination `Z` whose coordinate projections `tupleProjEnsemble K Z` vanish for all
`K.card ≤ r` maps under `groupRingTupleProd` into `augmentationIdeal G ^ (r + 1)`
(`groupRingTupleProd_mem_augmentationIdeal_pow`).

Second, we define the algebraic degree `groupFuncDegree f : WithBot ℕ∞` for functions `f : G → L`
and the homotopy-invariant order `homotopyInvariantOrder f : WithBot ℕ∞` (along with its circle
specialization `circleInvariantOrder`), establish their order-theoretic characterizations, and
prove `circleInvariantOrder f = groupFuncDegree f` (`circleInvariantOrder_eq_groupFuncDegree`) by
combining `(r + 1)`-fold circle comultiplication over wedge cubes with the coherent circle-ensemble
tuple decomposition and the augmentation-ideal power bound.

Finally, we equip `(Set.univ : Set Circle)` with a classical CW complex structure
(`instCWComplexUnivCircle`) transported from `TauCeti.WedgeSum.circleCWComplex`, and exhibit an
explicit quadratic invariant `quadCircleInvariant : FundamentalGroup Circle 1 → ℤ` (`g ↦ deg(g)^2`)
having both `circleInvariantOrder` and `groupFuncDegree` equal to `2`.

## Main declarations

* `Papers.arxiv_2406_02526.augmentationIdeal`, `Papers.arxiv_2406_02526.groupRingTupleProd`,
  `Papers.arxiv_2406_02526.liftGroupRing`: augmentation ideal `[G] ⊆ ℤ[G]`, induced tuple-product
  homomorphism `⟨M⟩ : ⟨G^n⟩ →+ ℤ[G]`, and additive extension `⁺f : ℤ[G] →+ L`.
* `Papers.arxiv_2406_02526.groupRingTupleProd_mem_augmentationIdeal_pow`: vanishing of all
  `≤ r`-coordinate projections of `Z ∈ ⟨G^n⟩` implies `⟨M⟩(Z) ∈ [G]^{r + 1}`.
* `Papers.arxiv_2406_02526.groupFuncDegree`, `Papers.arxiv_2406_02526.homotopyInvariantOrder`,
  `Papers.arxiv_2406_02526.circleInvariantOrder`: algebraic degree `deg f` and homotopy-invariant
  order `ord f` in `WithBot ℕ∞`.
* `Papers.arxiv_2406_02526.circleInvariantOrder_eq_groupFuncDegree`,
  `Papers.arxiv_2406_02526.homotopyInvariantOrder_circle_eq_groupFuncDegree`: equality
  `ord f = deg f` for circle invariants into any Hausdorff CW complex.
* `Papers.arxiv_2406_02526.wedgeUnitCircleHomeomorph`,
  `Papers.arxiv_2406_02526.instCWComplexUnivCircle`,
  `Papers.arxiv_2406_02526.quadCircleInvariant`,
  `Papers.arxiv_2406_02526.groupFuncDegree_quadCircleInvariant`,
  `Papers.arxiv_2406_02526.circleInvariantOrder_quadCircleInvariant`: classical CW structure on
  `Circle` and concrete degree-2 / order-2 witness on `π₁(Circle, 1)`.

## Source correspondence

* Source file: `sim-1.tex` (`arXiv:2406.02526`)
* §12 opening and Lemma 12.1: `augmentationIdeal`, `groupRingTupleProd`,
  `groupRingTupleProd_mem_augmentationIdeal_pow`.
* §12 (`⁺f`, `deg f`, `ord f`) and Theorem 12.2: `liftGroupRing`, `groupFuncDegree`,
  `homotopyInvariantOrder`, `circleInvariantOrder`, `circleInvariantOrder_eq_groupFuncDegree`,
  `homotopyInvariantOrder_circle_eq_groupFuncDegree`.

## Formalization Notes

None.
-/

public section

noncomputable section

open Function Set Topology TauCeti

namespace Papers.arxiv_2406_02526

/-! ### 1. Group-ring augmentation ideal and tuple-projection vanishing (§12, Lemma 12.1) -/

/-- The augmentation ideal `[G] = ker(ℤ[G] → ℤ)` of the integral group ring `MonoidAlgebra ℤ G`. -/
def augmentationIdeal (G : Type*) [Group G] : Ideal (MonoidAlgebra ℤ G) :=
  RingHom.ker (MonoidAlgebra.augmentation ℤ G)

/-- Definitional unfolding of `augmentationIdeal`. -/
theorem augmentationIdeal_def (G : Type*) [Group G] :
    augmentationIdeal G = RingHom.ker (MonoidAlgebra.augmentation ℤ G) := by
  rw [augmentationIdeal]

@[simp, grind =]
theorem mem_augmentationIdeal_iff {G : Type*} [Group G] {x : MonoidAlgebra ℤ G} :
    x ∈ augmentationIdeal G ↔ MonoidAlgebra.augmentation ℤ G x = 0 := by
  rw [augmentationIdeal_def, RingHom.mem_ker]

theorem one_sub_single_mem_augmentationIdeal {G : Type*} [Group G] (g : G) :
    1 - MonoidAlgebra.single g (1 : ℤ) ∈ augmentationIdeal G := by
  rw [mem_augmentationIdeal_iff, map_sub, map_one, MonoidAlgebra.augmentation_single,
    sub_self]

/-- Induced additive group homomorphism `⟨M⟩ : ((Fin n → G) →₀ ℤ) →+ MonoidAlgebra ℤ G` sending a
basis tuple `z` to `MonoidAlgebra.single (tupleProd z) 1`. -/
def groupRingTupleProd {G : Type*} [Group G] {n : ℕ} :
    ((Fin n → G) →₀ ℤ) →+ MonoidAlgebra ℤ G :=
  MonoidAlgebra.coeffAddEquiv.symm.toAddMonoidHom.comp (Finsupp.mapDomain.addMonoidHom tupleProd)

/-- Definitional unfolding of `groupRingTupleProd`. -/
theorem groupRingTupleProd_def {G : Type*} [Group G] {n : ℕ} (Z : (Fin n → G) →₀ ℤ) :
    groupRingTupleProd Z = MonoidAlgebra.ofCoeff (Finsupp.mapDomain tupleProd Z) := by
  rw [groupRingTupleProd]; rfl

@[simp, grind =]
theorem groupRingTupleProd_single {G : Type*} [Group G] {n : ℕ} (z : Fin n → G) (c : ℤ) :
    groupRingTupleProd (Finsupp.single z c) = MonoidAlgebra.single (tupleProd z) c := by
  simp [groupRingTupleProd]

/-- Unique additive group homomorphism `⁺f : MonoidAlgebra ℤ G →+ L` extending `f : G → L` by
`MonoidAlgebra.single g 1 ↦ f g`. -/
def liftGroupRing {G L : Type*} [AddCommGroup L] (f : G → L) :
    MonoidAlgebra ℤ G →+ L :=
  (liftEnsemble f).comp MonoidAlgebra.coeffAddEquiv.toAddMonoidHom

/-- Definitional unfolding of `liftGroupRing`. -/
theorem liftGroupRing_def {G L : Type*} [AddCommGroup L] (f : G → L)
    (x : MonoidAlgebra ℤ G) :
    liftGroupRing f x = liftEnsemble f x.coeff := by
  rw [liftGroupRing]; rfl

@[simp, grind =]
theorem liftGroupRing_single {G L : Type*} [AddCommGroup L] (f : G → L)
    (g : G) (c : ℤ) :
    liftGroupRing f (MonoidAlgebra.single g c) = c • f g := by
  simp [liftGroupRing]

@[grind =]
theorem liftGroupRing_single_one {G L : Type*} [AddCommGroup L] (f : G → L) (g : G) :
    liftGroupRing f (MonoidAlgebra.single g 1) = f g := by
  simp

@[simp, grind =]
theorem liftGroupRing_one {G L : Type*} [Group G] [AddCommGroup L] (f : G → L) :
    liftGroupRing f 1 = f 1 := by
  rw [MonoidAlgebra.one_def, liftGroupRing_single_one]

theorem liftGroupRing_comp_groupRingTupleProd {G L : Type*} [Group G] [AddCommGroup L] {n : ℕ}
    (f : G → L) :
    (liftGroupRing f).comp (groupRingTupleProd (G := G) (n := n)) =
      liftEnsemble (f ∘ tupleProd) := by
  ext z; simp [liftGroupRing, groupRingTupleProd, liftEnsemble_single]

private def tupleZeroExtend {G : Type*} [One G] {n : ℕ} (K : Finset (Fin n)) (w : K → G) :
    Fin n → G :=
  fun k ↦ if hk : k ∈ K then w ⟨k, hk⟩ else 1

private def tupleMask {G : Type*} [One G] {n : ℕ} (K : Finset (Fin n)) (z : Fin n → G) :
    Fin n → G :=
  tupleZeroExtend K (tupleProj K z)

private lemma tupleMask_apply {G : Type*} [One G] {n : ℕ} (K : Finset (Fin n))
    (z : Fin n → G) (k : Fin n) :
    tupleMask K z k = if k ∈ K then z k else 1 := by
  simp [tupleMask, tupleZeroExtend]

private def tupleMaskEnsemble {G : Type*} [One G] {n : ℕ} (K : Finset (Fin n)) :
    ((Fin n → G) →₀ ℤ) →+ ((Fin n → G) →₀ ℤ) :=
  Finsupp.mapDomain.addMonoidHom (tupleMask K)

private lemma tupleMaskEnsemble_eq_comp {G : Type*} [One G] {n : ℕ} (K : Finset (Fin n)) :
    tupleMaskEnsemble (G := G) K =
      (Finsupp.mapDomain.addMonoidHom (tupleZeroExtend K)).comp (tupleProjEnsemble K) := by
  ext z; simp [tupleMaskEnsemble, tupleMask]

private lemma sum_addMonoidHom_apply {ι A B : Type*} [AddCommMonoid A] [AddCommMonoid B]
    (s : Finset ι) (f : ι → A →+ B) (x : A) :
    (∑ i ∈ s, f i) x = ∑ i ∈ s, f i x := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih => simp [Finset.sum_insert ha, ih]

private def altTupleMaskSum {G : Type*} [One G] {n : ℕ} (K : Finset (Fin n)) :
    ((Fin n → G) →₀ ℤ) →+ ((Fin n → G) →₀ ℤ) :=
  ∑ L ∈ K.powerset, (-1 : ℤ) ^ L.card • tupleMaskEnsemble L

private def maskedFactorProd {G : Type*} [Group G] {n : ℕ} (K : Finset (Fin n))
    (z : Fin n → G) : MonoidAlgebra ℤ G :=
  (List.ofFn fun k : Fin n ↦ if k ∈ K then 1 - MonoidAlgebra.single (z k) (1 : ℤ) else 1).prod

private lemma maskedFactorProd_empty {G : Type*} [Group G] {n : ℕ} (z : Fin n → G) :
    maskedFactorProd (∅ : Finset (Fin n)) z = 1 := by
  induction n with
  | zero => simp [maskedFactorProd]
  | succ m ih =>
    rw [maskedFactorProd, List.ofFn_succ, List.prod_cons]
    have htail : (List.ofFn fun i : Fin m ↦
        if i.succ ∈ (∅ : Finset (Fin (m + 1))) then
          1 - MonoidAlgebra.single (z i.succ) (1 : ℤ) else 1).prod =
        maskedFactorProd ∅ (fun i ↦ z i.succ) := by
      rw [maskedFactorProd]; simp
    rw [htail, ih]
    simp

private lemma finset_succPreimage_card {m : ℕ} (K : Finset (Fin (m + 1))) :
    let K' := K.preimage Fin.succ (Fin.succ_injective m).injOn
    let emb : Fin m ↪ Fin (m + 1) := ⟨Fin.succ, Fin.succ_injective m⟩
    (0 ∉ K'.map emb) ∧
      (if (0 : Fin (m + 1)) ∈ K then K = insert 0 (K'.map emb) ∧ K.card = 1 + K'.card
       else K = K'.map emb ∧ K.card = K'.card) := by
  intro K' emb
  have h0_not : (0 : Fin (m + 1)) ∉ K'.map emb := by
    simp [emb]
  refine ⟨h0_not, ?_⟩
  split_ifs with h0
  · have hK : K = insert 0 (K'.map emb) := by
      ext k
      refine Fin.cases ?_ ?_ k
      · simp [h0]
      · intro i; simp [K', emb]
    refine ⟨hK, ?_⟩
    rw [hK, Finset.card_insert_of_notMem h0_not, Finset.card_map, add_comm]
  · have hK : K = K'.map emb := by
      ext k
      refine Fin.cases ?_ ?_ k
      · simp [h0, h0_not]
      · intro i; simp [K', emb]
    exact ⟨hK, by rw [hK, Finset.card_map]⟩

private lemma maskedFactorProd_mem_augmentationIdeal_pow {G : Type*} [Group G] {n : ℕ}
    (K : Finset (Fin n)) (z : Fin n → G) :
    maskedFactorProd K z ∈ augmentationIdeal G ^ K.card := by
  induction n with
  | zero =>
    have hK : K = ∅ := Finset.eq_empty_of_isEmpty K
    subst hK
    rw [Finset.card_empty, Submodule.pow_zero, Ideal.one_eq_top]
    exact Submodule.mem_top
  | succ m ih =>
    rw [maskedFactorProd, List.ofFn_succ, List.prod_cons]
    let K' : Finset (Fin m) := K.preimage Fin.succ (Fin.succ_injective m).injOn
    let z' : Fin m → G := fun i ↦ z i.succ
    have htail : (List.ofFn fun i : Fin m ↦
        if i.succ ∈ K then 1 - MonoidAlgebra.single (z i.succ) (1 : ℤ) else 1).prod =
        maskedFactorProd K' z' := by
      rw [maskedFactorProd]
      congr 1; apply List.ofFn_inj.mpr; ext i
      simp [K', z']
    rw [htail]
    have hcard := finset_succPreimage_card K
    dsimp only at hcard
    rcases hcard with ⟨_, hcases⟩
    split_ifs at hcases ⊢ with h0
    · rw [hcases.2]
      by_cases hK' : K' = ∅
      · have hK'_card : (K.preimage Fin.succ (Fin.succ_injective m).injOn).card = 0 := by
          change K'.card = 0; simp [hK']
        rw [hK'_card, add_zero, Submodule.pow_one, hK', maskedFactorProd_empty, mul_one]
        exact one_sub_single_mem_augmentationIdeal (z 0)
      · have hcard_ne : K'.card ≠ 0 :=
          Finset.card_ne_zero.mpr (Finset.nonempty_iff_ne_empty.mpr hK')
        rw [(augmentationIdeal G).pow_add hcard_ne, Submodule.pow_one]
        exact Submodule.mul_mem_mul (one_sub_single_mem_augmentationIdeal (z 0)) (ih K' z')
    · rw [one_mul, hcases.2]
      exact ih K' z'

private lemma groupRingTupleProd_altTupleMaskSum_single {G : Type*} [Group G] {n : ℕ}
    (K : Finset (Fin n)) (z : Fin n → G) :
    groupRingTupleProd (altTupleMaskSum K (Finsupp.single z 1)) = maskedFactorProd K z := by
  induction n with
  | zero =>
    have hK : K = ∅ := Finset.eq_empty_of_isEmpty K
    subst hK
    simp [altTupleMaskSum, tupleMaskEnsemble, maskedFactorProd, MonoidAlgebra.one_def]
  | succ m ih =>
    let K' : Finset (Fin m) := K.preimage Fin.succ (Fin.succ_injective m).injOn
    let emb : Fin m ↪ Fin (m + 1) := ⟨Fin.succ, Fin.succ_injective m⟩
    let z' : Fin m → G := fun i ↦ z i.succ
    have htail_prod : (List.ofFn fun i : Fin m ↦
        if i.succ ∈ K then 1 - MonoidAlgebra.single (z i.succ) (1 : ℤ) else 1).prod =
        maskedFactorProd K' z' := by
      rw [maskedFactorProd]
      congr 1; apply List.ofFn_inj.mpr; ext i
      simp [K', z']
    have hmap_sum :
        groupRingTupleProd (altTupleMaskSum (K'.map emb) (Finsupp.single z 1)) =
          maskedFactorProd K' z' := by
      rw [← ih K' z']
      have ha₁ : altTupleMaskSum (K'.map emb) (Finsupp.single z 1) =
          ∑ L ∈ (K'.map emb).powerset, ((-1 : ℤ) ^ L.card • tupleMaskEnsemble L)
            (Finsupp.single z 1) :=
        sum_addMonoidHom_apply _ _ _
      have ha₂ : altTupleMaskSum K' (Finsupp.single z' 1) =
          ∑ L' ∈ K'.powerset, ((-1 : ℤ) ^ L'.card • tupleMaskEnsemble L')
            (Finsupp.single z' 1) :=
        sum_addMonoidHom_apply _ _ _
      rw [ha₁, ha₂, map_sum, map_sum]
      symm
      refine Finset.sum_bij (fun L' _ ↦ L'.map emb) ?_ ?_ ?_ ?_
      · intro L' hL'
        rw [Finset.mem_powerset] at hL' ⊢
        exact Finset.map_subset_map.mpr hL'
      · intro L₁ _ L₂ _ h
        exact Finset.map_injective emb h
      · intro L hL
        rw [Finset.mem_powerset] at hL
        let L' := L.preimage Fin.succ (Fin.succ_injective m).injOn
        refine ⟨L', Finset.mem_powerset.mpr fun i hi ↦ ?_, ?_⟩
        · have hmem : i.succ ∈ L := Finset.mem_preimage.mp hi
          have hmemK : i.succ ∈ K'.map emb := hL hmem
          simpa [emb] using hmemK
        · ext k
          refine Fin.cases ?_ ?_ k
          · have h0not : (0 : Fin (m + 1)) ∉ K'.map emb := by simp [emb]
            have h0L : (0 : Fin (m + 1)) ∉ L := fun h0 ↦ h0not (hL h0)
            simp [emb, h0L]
          · intro i; simp [L', emb]
      · intro L' _
        simp only [AddMonoidHom.smul_apply, map_zsmul, Finset.card_map, tupleMaskEnsemble,
          Finsupp.mapDomain.addMonoidHom_apply, Finsupp.mapDomain_single, groupRingTupleProd_single]
        congr 2
        rw [tupleProd_succ]
        have h0 : tupleMask (L'.map emb) z 0 = 1 := by
          rw [tupleMask_apply, ite_eq_right (by simp [emb])]
        have hsucc : (fun i : Fin m ↦ tupleMask (L'.map emb) z i.succ) = tupleMask L' z' := by
          ext i; simp [tupleMask_apply, emb, z']
        rw [h0, one_mul, hsucc]
    have hcard := finset_succPreimage_card K
    rcases hcard with ⟨h0_not, hcases⟩
    rw [maskedFactorProd, List.ofFn_succ, List.prod_cons, htail_prod]
    by_cases h0 : (0 : Fin (m + 1)) ∈ K
    · rw [ite_eq_left h0] at hcases ⊢
      rw [hcases.1, ← hmap_sum]
      let S := K'.map emb
      change groupRingTupleProd (altTupleMaskSum (insert 0 S) (Finsupp.single z 1)) =
        (1 - MonoidAlgebra.single (z 0) 1) *
          groupRingTupleProd (altTupleMaskSum S (Finsupp.single z 1))
      have hb₁ : altTupleMaskSum (insert 0 S) (Finsupp.single z 1) =
          ∑ L ∈ (insert 0 S).powerset, ((-1 : ℤ) ^ L.card • tupleMaskEnsemble L)
            (Finsupp.single z 1) :=
        sum_addMonoidHom_apply _ _ _
      have hb₂ : altTupleMaskSum S (Finsupp.single z 1) =
          ∑ L ∈ S.powerset, ((-1 : ℤ) ^ L.card • tupleMaskEnsemble L)
            (Finsupp.single z 1) :=
        sum_addMonoidHom_apply _ _ _
      rw [hb₁, hb₂, map_sum, map_sum, Finset.mul_sum, Finset.powerset_insert]
      have hdisj : Disjoint S.powerset (S.powerset.image (insert 0)) := by
        rw [Finset.disjoint_left]
        intro L hL₁ hL₂
        have h0L : (0 : Fin (m + 1)) ∉ L := fun h ↦ h0_not (Finset.mem_powerset.mp hL₁ h)
        rcases Finset.mem_image.mp hL₂ with ⟨M, _, rfl⟩
        exact h0L (Finset.mem_insert_self 0 M)
      have hinj :
          Set.InjOn (insert (0 : Fin (m + 1))) (S.powerset : Set (Finset (Fin (m + 1)))) := by
        intro L₁ hL₁ L₂ hL₂ heq
        have h1 : (0 : Fin (m + 1)) ∉ L₁ := fun h ↦ h0_not (Finset.mem_powerset.mp hL₁ h)
        have h2 : (0 : Fin (m + 1)) ∉ L₂ := fun h ↦ h0_not (Finset.mem_powerset.mp hL₂ h)
        have herase := congrArg (fun T : Finset (Fin (m + 1)) ↦ T.erase 0) heq
        simpa [Finset.erase_insert h1, Finset.erase_insert h2] using herase
      rw [Finset.sum_union hdisj, Finset.sum_image hinj, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun L hL ↦ ?_
      have h0L : (0 : Fin (m + 1)) ∉ L := fun h ↦ h0_not (Finset.mem_powerset.mp hL h)
      simp only [AddMonoidHom.smul_apply, map_zsmul, tupleMaskEnsemble,
        Finsupp.mapDomain.addMonoidHom_apply, Finsupp.mapDomain_single, groupRingTupleProd_single,
        Finset.card_insert_of_notMem h0L]
      have hmask_L : tupleProd (tupleMask L z) =
          tupleProd (fun i : Fin m ↦ tupleMask L z i.succ) := by
        rw [tupleProd_succ, tupleMask_apply, ite_eq_right h0L, one_mul]
      have hmask_ins : tupleProd (tupleMask (insert 0 L) z) =
          z 0 * tupleProd (fun i : Fin m ↦ tupleMask L z i.succ) := by
        rw [tupleProd_succ, tupleMask_apply, ite_eq_left (Finset.mem_insert_self 0 L)]
        congr 1; apply congrArg tupleProd; ext i
        rw [tupleMask_apply, tupleMask_apply]
        have hne : i.succ ≠ 0 := Fin.succ_ne_zero i
        simp [hne]
      rw [hmask_L, hmask_ins, pow_succ, mul_neg_one, neg_smul,
        show MonoidAlgebra.single (z 0 * tupleProd (fun i : Fin m ↦ tupleMask L z i.succ))
            (1 : ℤ) =
          MonoidAlgebra.single (z 0) (1 : ℤ) *
            MonoidAlgebra.single (tupleProd (fun i : Fin m ↦ tupleMask L z i.succ)) (1 : ℤ) by
          rw [MonoidAlgebra.single_mul_single, one_mul]]
      set w := MonoidAlgebra.single (tupleProd (fun i : Fin m ↦ tupleMask L z i.succ)) (1 : ℤ)
      set c : ℤ := (-1 : ℤ) ^ L.card
      rw [sub_mul, one_mul, mul_smul_comm, sub_eq_add_neg]
    · rw [ite_eq_right h0] at hcases ⊢
      rw [one_mul, hcases.1, hmap_sum]

private lemma groupRingTupleProd_altTupleMaskSum_mem_pow {G : Type*} [Group G] {n : ℕ}
    (K : Finset (Fin n)) (Z : (Fin n → G) →₀ ℤ) :
    groupRingTupleProd (altTupleMaskSum K Z) ∈ augmentationIdeal G ^ K.card := by
  induction Z using Finsupp.induction_linear with
  | zero => simp
  | add Z₁ Z₂ h₁ h₂ =>
    rw [map_add, map_add]
    exact add_mem h₁ h₂
  | single z c =>
    have hsingle : Finsupp.single z c = c • Finsupp.single z (1 : ℤ) := by
      rw [Finsupp.smul_single_one]
    rw [hsingle, map_zsmul, map_zsmul, groupRingTupleProd_altTupleMaskSum_single]
    exact zsmul_mem (maskedFactorProd_mem_augmentationIdeal_pow K z) c

private lemma alternating_superset_sum {α : Type*} [Fintype α] [DecidableEq α] (L : Finset α) :
    (∑ K ∈ Finset.univ.filter (fun K : Finset α ↦ L ⊆ K), (-1 : ℤ) ^ (K.card + L.card)) =
      if L = Finset.univ then 1 else 0 := by
  split_ifs with hL
  · subst hL
    have hfilt : Finset.univ.filter (fun K : Finset α ↦ Finset.univ ⊆ K) = {Finset.univ} := by
      ext K; simp [Finset.univ_subset_iff]
    rw [hfilt, Finset.sum_singleton, ← two_mul, pow_mul, neg_one_sq, one_pow]
  · have hex : ∃ a : α, a ∉ L := by
      by_contra! hall
      exact hL (Finset.eq_univ_of_forall hall)
    rcases hex with ⟨a, haL⟩
    let F := Finset.univ.filter (fun K : Finset α ↦ L ⊆ K)
    let flip : Finset α → Finset α := fun K ↦ if a ∈ K then K.erase a else insert a K
    have hflip_inv (K : Finset α) : flip (flip K) = K := by
      dsimp only [flip]
      by_cases ha : a ∈ K
      · rw [ite_eq_left ha, ite_eq_right (Finset.notMem_erase a K), Finset.insert_erase ha]
      · rw [ite_eq_right ha, ite_eq_left (Finset.mem_insert_self a K), Finset.erase_insert ha]
    have hpart : F = F.filter (fun K ↦ a ∉ K) ∪ F.filter (fun K ↦ a ∈ K) := by
      ext K; simp only [Finset.mem_union, Finset.mem_filter]
      tauto
    have hdisj : Disjoint (F.filter (fun K ↦ a ∉ K)) (F.filter (fun K ↦ a ∈ K)) := by
      rw [Finset.disjoint_left]
      intro K h₁ h₂
      exact (Finset.mem_filter.mp h₁).2 (Finset.mem_filter.mp h₂).2
    let term : Finset α → ℤ := fun K ↦ (-1 : ℤ) ^ (K.card + L.card)
    change ∑ K ∈ F, term K = 0
    have hsum_eq : (∑ K ∈ F, term K) =
        ∑ K ∈ F.filter (fun K ↦ a ∉ K), (term K + term (flip K)) := by
      rw [Finset.sum_add_distrib]
      conv_lhs => rw [hpart, Finset.sum_union hdisj]
      congr 1
      refine Finset.sum_bij (fun K _ ↦ flip K) ?_ ?_ ?_ ?_
      · intro K hK
        rcases Finset.mem_filter.mp hK with ⟨hKF, haK⟩
        have hLK : L ⊆ K := (Finset.mem_filter.mp hKF).2
        have hflip_K : flip K = K.erase a := ite_eq_left haK
        rw [hflip_K, Finset.mem_filter]
        refine ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, fun x hxL ↦ ?_⟩,
          Finset.notMem_erase a K⟩
        exact Finset.mem_erase.mpr ⟨fun hxa ↦ haL (hxa ▸ hxL), hLK hxL⟩
      · intro K₁ _ K₂ _ h
        have h' := congrArg flip h
        rwa [hflip_inv, hflip_inv] at h'
      · intro K hK
        rcases Finset.mem_filter.mp hK with ⟨hKF, haK⟩
        have hLK : L ⊆ K := (Finset.mem_filter.mp hKF).2
        refine ⟨flip K, ?_, hflip_inv K⟩
        have hflip_K : flip K = insert a K := ite_eq_right haK
        rw [hflip_K, Finset.mem_filter]
        exact ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, hLK.trans (Finset.subset_insert a K)⟩,
          Finset.mem_insert_self a K⟩
      · intro K _
        exact congrArg term (hflip_inv K).symm
    rw [hsum_eq]
    refine Finset.sum_eq_zero fun K hK ↦ ?_
    have haK : a ∉ K := (Finset.mem_filter.mp hK).2
    dsimp only [term, flip]
    rw [ite_eq_right haK, Finset.card_insert_of_notMem haK, add_right_comm, pow_succ]
    ring

private lemma sum_altTupleMaskSum_eq_id {G : Type*} [One G] {n : ℕ} :
    (∑ K : Finset (Fin n), (-1 : ℤ) ^ K.card • altTupleMaskSum (G := G) K) =
      AddMonoidHom.id ((Fin n → G) →₀ ℤ) := by
  classical
  have hswap :
      (∑ K : Finset (Fin n), (-1 : ℤ) ^ K.card • altTupleMaskSum (G := G) K) =
        ∑ L : Finset (Fin n),
          (∑ K ∈ Finset.univ.filter (fun K : Finset (Fin n) ↦ L ⊆ K),
            (-1 : ℤ) ^ (K.card + L.card)) • tupleMaskEnsemble (G := G) L := by
    simp only [altTupleMaskSum, Finset.smul_sum, smul_smul, ← pow_add]
    have hfilter (K : Finset (Fin n)) :
        K.powerset = Finset.univ.filter (fun L : Finset (Fin n) ↦ L ⊆ K) := by
      ext L; simp
    simp_rw [hfilter, Finset.sum_filter]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun L _ ↦ ?_
    rw [Finset.sum_smul]
    refine Finset.sum_congr rfl fun K _ ↦ ?_
    split_ifs <;> simp
  rw [hswap]
  simp_rw [alternating_superset_sum, ite_smul, one_smul, zero_smul]
  rw [Finset.sum_ite_eq' Finset.univ (Finset.univ : Finset (Fin n))]
  simp only [Finset.mem_univ, ↓reduceIte]
  ext z
  have hmask_univ : tupleMask (Finset.univ : Finset (Fin n)) z = z := by
    ext k; simp [tupleMask_apply]
  simp [tupleMaskEnsemble, hmask_univ]

/-- If `Z : (Fin n → G) →₀ ℤ` vanishes under all coordinate projections `tupleProjEnsemble K` with
`K.card ≤ r`, then `groupRingTupleProd Z` belongs to `augmentationIdeal G ^ (r + 1)`. -/
theorem groupRingTupleProd_mem_augmentationIdeal_pow {G : Type*} [Group G] {n r : ℕ}
    (Z : (Fin n → G) →₀ ℤ)
    (hZ : ∀ K : Finset (Fin n), K.card ≤ r → tupleProjEnsemble K Z = 0) :
    groupRingTupleProd Z ∈ augmentationIdeal G ^ (r + 1) := by
  have hSK_zero {K : Finset (Fin n)} (hK : K.card ≤ r) : altTupleMaskSum K Z = 0 := by
    rw [altTupleMaskSum, sum_addMonoidHom_apply]
    refine Finset.sum_eq_zero fun L hL ↦ ?_
    have hL_le : L.card ≤ r := (Finset.card_le_card (Finset.mem_powerset.mp hL)).trans hK
    rw [AddMonoidHom.smul_apply, tupleMaskEnsemble_eq_comp, AddMonoidHom.comp_apply,
      hZ L hL_le, map_zero, smul_zero]
  have hZ_sum : Z =
      ∑ K ∈ Finset.univ.filter (fun K : Finset (Fin n) ↦ r + 1 ≤ K.card),
        (-1 : ℤ) ^ K.card • altTupleMaskSum K Z := by
    have hid := DFunLike.congr_fun (sum_altTupleMaskSum_eq_id (G := G) (n := n)) Z
    rw [AddMonoidHom.id_apply, sum_addMonoidHom_apply] at hid
    conv_lhs => rw [← hid]
    rw [Finset.sum_filter]
    refine Finset.sum_congr rfl fun K _ ↦ ?_
    rw [AddMonoidHom.smul_apply]
    split_ifs with hge
    · rfl
    · have hle : K.card ≤ r := by omega
      rw [hSK_zero hle, smul_zero]
  rw [hZ_sum, map_sum]
  refine Submodule.sum_mem _ fun K hK ↦ ?_
  have hge : r + 1 ≤ K.card := (Finset.mem_filter.mp hK).2
  rw [map_zsmul]
  exact zsmul_mem (Ideal.pow_le_pow_right hge (groupRingTupleProd_altTupleMaskSum_mem_pow K Z)) _

/-! ### 2. Group-ring degree `deg f` and homotopy-invariant order `ord f` in `WithBot ℕ∞` -/

/-- The algebraic degree `deg f ∈ WithBot ℕ∞` (`{-\infty, 0, 1, ..., \infty}`) of a function
`f : G → L` from a group `G` to an abelian group `L`, equal to `⊥` when `f = 0` and otherwise to
the infimum of `r : ℕ` such that `liftGroupRing f` vanishes on `augmentationIdeal G ^ (r + 1)`. -/
def groupFuncDegree {G L : Type*} [Group G] [AddCommGroup L] (f : G → L) : WithBot ℕ∞ := by
  classical
  exact if ∀ g : G, f g = 0 then ⊥
    else ↑(⨅ (r : ℕ) (_ : ∀ x ∈ augmentationIdeal G ^ (r + 1), liftGroupRing f x = 0), (r : ℕ∞))

/-- Definitional unfolding of `groupFuncDegree`. -/
theorem groupFuncDegree_def {G L : Type*} [Group G] [AddCommGroup L] (f : G → L) :
    groupFuncDegree f =
      have _ := Classical.propDecidable (∀ g : G, f g = 0)
      if ∀ g : G, f g = 0 then ⊥
      else ↑(⨅ (r : ℕ) (_ : ∀ x ∈ augmentationIdeal G ^ (r + 1), liftGroupRing f x = 0),
        (r : ℕ∞)) := by
  rw [groupFuncDegree]

/-- The homotopy-invariant order `ord f ∈ WithBot ℕ∞` (`{-\infty, 0, 1, ..., \infty}`) of a
function `f : PointedHomotopySet X x₀ Y y₀ → L` into an abelian group `L`, equal to `⊥` when
`f = 0` and otherwise to the infimum of `r : ℕ` such that the induced linear functional on
ensembles vanishes on `coherentSubgroup (r + 1) X Y x₀ y₀`. -/
def homotopyInvariantOrder {X Y L : Type*} [TopologicalSpace X] [TopologicalSpace Y]
    {x₀ : X} {y₀ : Y} [AddCommGroup L] (f : PointedHomotopySet X x₀ Y y₀ → L) : WithBot ℕ∞ := by
  classical
  exact if ∀ α : PointedHomotopySet X x₀ Y y₀, f α = 0 then ⊥
    else ↑(⨅ (r : ℕ) (_ : ∀ A ∈ coherentSubgroup (r + 1) X Y x₀ y₀,
        liftEnsemble (fun a ↦ f (PointedHomotopySet.mk a)) A = 0), (r : ℕ∞))

/-- Definitional unfolding of `homotopyInvariantOrder`. -/
theorem homotopyInvariantOrder_def {X Y L : Type*} [TopologicalSpace X] [TopologicalSpace Y]
    {x₀ : X} {y₀ : Y} [AddCommGroup L] (f : PointedHomotopySet X x₀ Y y₀ → L) :
    homotopyInvariantOrder f =
      have _ := Classical.propDecidable (∀ α : PointedHomotopySet X x₀ Y y₀, f α = 0)
      if ∀ α : PointedHomotopySet X x₀ Y y₀, f α = 0 then ⊥
      else ↑(⨅ (r : ℕ) (_ : ∀ A ∈ coherentSubgroup (r + 1) X Y x₀ y₀,
          liftEnsemble (fun a ↦ f (PointedHomotopySet.mk a)) A = 0), (r : ℕ∞)) := by
  rw [homotopyInvariantOrder]

/-- Circle homotopy-invariant order `ord f ∈ WithBot ℕ∞` of a function
`f : FundamentalGroup Y y₀ → L`, defined via `circleFundamentalGroupMulEquiv Y y₀`. -/
def circleInvariantOrder {Y L : Type*} [TopologicalSpace Y] {y₀ : Y} [AddCommGroup L]
    (f : FundamentalGroup Y y₀ → L) : WithBot ℕ∞ :=
  homotopyInvariantOrder (X := Circle) (x₀ := 1) (Y := Y) (y₀ := y₀)
    (fun α ↦ f (circleFundamentalGroupMulEquiv Y y₀ α))

/-- Definitional unfolding of `circleInvariantOrder`. -/
theorem circleInvariantOrder_def {Y L : Type*} [TopologicalSpace Y] {y₀ : Y} [AddCommGroup L]
    (f : FundamentalGroup Y y₀ → L) :
    circleInvariantOrder f =
      homotopyInvariantOrder (X := Circle) (x₀ := 1) (Y := Y) (y₀ := y₀)
        (fun α ↦ f (circleFundamentalGroupMulEquiv Y y₀ α)) := by
  rw [circleInvariantOrder]

@[simp, grind =]
theorem groupFuncDegree_eq_bot_iff {G L : Type*} [Group G] [AddCommGroup L] {f : G → L} :
    groupFuncDegree f = ⊥ ↔ ∀ g : G, f g = 0 := by
  classical
  rw [groupFuncDegree_def]
  split_ifs with h <;> simp [h]

@[simp, grind =]
theorem homotopyInvariantOrder_eq_bot_iff {X Y L : Type*} [TopologicalSpace X] [TopologicalSpace Y]
    {x₀ : X} {y₀ : Y} [AddCommGroup L] {f : PointedHomotopySet X x₀ Y y₀ → L} :
    homotopyInvariantOrder f = ⊥ ↔ ∀ α : PointedHomotopySet X x₀ Y y₀, f α = 0 := by
  classical
  rw [homotopyInvariantOrder_def]
  split_ifs with h <;> simp [h]

@[simp, grind =]
theorem circleInvariantOrder_eq_bot_iff {Y L : Type*} [TopologicalSpace Y] {y₀ : Y}
    [AddCommGroup L] {f : FundamentalGroup Y y₀ → L} :
    circleInvariantOrder f = ⊥ ↔ ∀ g : FundamentalGroup Y y₀, f g = 0 := by
  rw [circleInvariantOrder_def, homotopyInvariantOrder_eq_bot_iff]
  refine ⟨fun h g ↦ ?_, fun h α ↦ h _⟩
  simpa using h ((circleFundamentalGroupMulEquiv Y y₀).symm g)

private lemma iInf_nat_le_iff_of_mono {P : ℕ → Prop} (hmono : Monotone P) (r : ℕ) :
    (⨅ (k : ℕ) (_ : P k), (k : ℕ∞)) ≤ (r : ℕ∞) ↔ P r := by
  refine ⟨fun hle ↦ ?_, fun hr ↦ iInf₂_le r hr⟩
  have hlt : (⨅ (k : ℕ) (_ : P k), (k : ℕ∞)) < ((r + 1 : ℕ) : ℕ∞) :=
    lt_of_le_of_lt hle (by exact_mod_cast Nat.lt_succ_self r)
  rcases iInf_lt_iff.mp hlt with ⟨k, hk_lt⟩
  rcases iInf_lt_iff.mp hk_lt with ⟨hk, hk_bound⟩
  have hkr : k < r + 1 := by exact_mod_cast hk_bound
  exact hmono (by omega) hk

/-- Upper-bound characterization of `groupFuncDegree`: for every `r : ℕ`,
`groupFuncDegree f ≤ r` iff `liftGroupRing f` vanishes on `augmentationIdeal G ^ (r + 1)`. -/
@[simp, grind =]
theorem groupFuncDegree_le_natCast_iff {G L : Type*} [Group G] [AddCommGroup L]
    {f : G → L} (r : ℕ) :
    groupFuncDegree f ≤ (r : WithBot ℕ∞) ↔
      ∀ x ∈ augmentationIdeal G ^ (r + 1), liftGroupRing f x = 0 := by
  classical
  rw [groupFuncDegree_def]
  split_ifs with hzero
  · refine ⟨fun _ x _ ↦ ?_, fun _ ↦ bot_le⟩
    have hf0 : f = 0 := funext hzero
    subst hf0
    rw [liftGroupRing_def, liftEnsemble_def]
    simp
  · change (↑(⨅ (k : ℕ) (_ : ∀ x ∈ augmentationIdeal G ^ (k + 1), liftGroupRing f x = 0),
        (k : ℕ∞)) : WithBot ℕ∞) ≤ ↑(r : ℕ∞) ↔ _
    rw [WithBot.coe_le_coe]
    exact iInf_nat_le_iff_of_mono
      (P := fun k ↦ ∀ x ∈ augmentationIdeal G ^ (k + 1), liftGroupRing f x = 0)
      (fun k₁ k₂ hk h₁ x hx ↦ h₁ x (Ideal.pow_le_pow_right (Nat.succ_le_succ hk) hx)) r

/-- Upper-bound characterization of `homotopyInvariantOrder`: for every `r : ℕ`,
`homotopyInvariantOrder f ≤ r` iff `liftEnsemble (fun a ↦ f [a])` vanishes on
`coherentSubgroup (r + 1) X Y x₀ y₀`. -/
@[simp, grind =]
theorem homotopyInvariantOrder_le_natCast_iff {X Y L : Type*} [TopologicalSpace X]
    [TopologicalSpace Y] {x₀ : X} {y₀ : Y} [AddCommGroup L]
    {f : PointedHomotopySet X x₀ Y y₀ → L} (r : ℕ) :
    homotopyInvariantOrder f ≤ (r : WithBot ℕ∞) ↔
      ∀ A ∈ coherentSubgroup (r + 1) X Y x₀ y₀,
        liftEnsemble (fun a ↦ f (PointedHomotopySet.mk a)) A = 0 := by
  classical
  rw [homotopyInvariantOrder_def]
  split_ifs with hzero
  · refine ⟨fun _ A _ ↦ ?_, fun _ ↦ bot_le⟩
    rw [liftEnsemble_def]
    simp [hzero]
  · change (↑(⨅ (k : ℕ) (_ : ∀ A ∈ coherentSubgroup (k + 1) X Y x₀ y₀,
        liftEnsemble (fun a ↦ f (PointedHomotopySet.mk a)) A = 0),
        (k : ℕ∞)) : WithBot ℕ∞) ≤ ↑(r : ℕ∞) ↔ _
    rw [WithBot.coe_le_coe]
    exact iInf_nat_le_iff_of_mono
      (P := fun k ↦ ∀ A ∈ coherentSubgroup (k + 1) X Y x₀ y₀,
        liftEnsemble (fun a ↦ f (PointedHomotopySet.mk a)) A = 0)
      (fun k₁ k₂ hk h₁ A hA ↦ h₁ A (coherentSubgroup_antitone (Nat.succ_le_succ hk) hA)) r

@[simp, grind =]
theorem circleInvariantOrder_le_natCast_iff {Y L : Type*} [TopologicalSpace Y] {y₀ : Y}
    [AddCommGroup L] {f : FundamentalGroup Y y₀ → L} (r : ℕ) :
    circleInvariantOrder f ≤ (r : WithBot ℕ∞) ↔
      ∀ A ∈ coherentSubgroup (r + 1) Circle Y 1 y₀,
        liftEnsemble (fun a ↦ f (circleFundamentalGroupMulEquiv Y y₀ (PointedHomotopySet.mk a)))
          A = 0 := by
  rw [circleInvariantOrder_def, homotopyInvariantOrder_le_natCast_iff]

private lemma withBotENat_ext {x y : WithBot ℕ∞}
    (hbot : x = ⊥ ↔ y = ⊥)
    (hle : ∀ r : ℕ, x ≤ (r : WithBot ℕ∞) ↔ y ≤ (r : WithBot ℕ∞)) :
    x = y := by
  cases x with
  | bot => exact (hbot.mp rfl).symm
  | coe a =>
    cases y with
    | bot => exact absurd (hbot.mpr rfl) WithBot.coe_ne_bot
    | coe b =>
      congr 1
      cases a with
      | top =>
        cases b with
        | top => rfl
        | coe n =>
          have hn : (↑(n : ℕ∞) : WithBot ℕ∞) ≤ (n : WithBot ℕ∞) := le_rfl
          have ht := WithBot.coe_le_coe.mp ((hle n).mpr hn)
          exact absurd ht (not_le_of_gt (ENat.natCast_lt_top n))
      | coe m =>
        cases b with
        | top =>
          have hm : (↑(m : ℕ∞) : WithBot ℕ∞) ≤ (m : WithBot ℕ∞) := le_rfl
          have ht := WithBot.coe_le_coe.mp ((hle m).mp hm)
          exact absurd ht (not_le_of_gt (ENat.natCast_lt_top m))
        | coe n =>
          have hmn : m ≤ n := by
            have h := WithBot.coe_le_coe.mp ((hle n).mpr le_rfl)
            exact_mod_cast h
          have hnm : n ≤ m := by
            have h := WithBot.coe_le_coe.mp ((hle m).mp le_rfl)
            exact_mod_cast h
          exact congrArg Nat.cast (le_antisymm hmn hnm)

/-! ### 3. Equality `ord f = deg f` on `π₁(Y)` (§12, Theorem 12.2) -/

private def augDiffTupleProd {G : Type*} [Group G] {s : ℕ} (g : Fin s → G) :
    MonoidAlgebra ℤ G :=
  (List.ofFn fun k : Fin s ↦ 1 - MonoidAlgebra.single (g k) (1 : ℤ)).prod

private def augDiffSpanSet (G : Type*) [Group G] (s : ℕ) : Set (MonoidAlgebra ℤ G) :=
  Set.range (augDiffTupleProd (G := G) (s := s))

private lemma single_mul_mem_span_augDiffSpanSet {G : Type*} [Group G] (r : ℕ) (h : G)
    {u : MonoidAlgebra ℤ G} (hu : u ∈ Submodule.span ℤ (augDiffSpanSet G (r + 1))) :
    MonoidAlgebra.single h (1 : ℤ) * u ∈ Submodule.span ℤ (augDiffSpanSet G (r + 1)) := by
  induction hu using Submodule.span_induction with
  | mem x hx =>
    rcases hx with ⟨g, rfl⟩
    let tail : MonoidAlgebra ℤ G :=
      (List.ofFn fun i : Fin r ↦ 1 - MonoidAlgebra.single (g i.succ) (1 : ℤ)).prod
    have hsplit : augDiffTupleProd g = (1 - MonoidAlgebra.single (g 0) (1 : ℤ)) * tail := by
      rw [augDiffTupleProd, List.ofFn_succ, List.prod_cons]
    have hident :
        MonoidAlgebra.single h (1 : ℤ) * ((1 - MonoidAlgebra.single (g 0) (1 : ℤ)) * tail) =
          augDiffTupleProd (Fin.cons (h * g 0) (fun i : Fin r ↦ g i.succ)) -
            augDiffTupleProd (Fin.cons h (fun i : Fin r ↦ g i.succ)) := by
      have hc₁ : augDiffTupleProd (Fin.cons (h * g 0) (fun i : Fin r ↦ g i.succ)) =
          (1 - MonoidAlgebra.single (h * g 0) (1 : ℤ)) * tail := by
        rw [augDiffTupleProd, List.ofFn_succ, List.prod_cons]
        simp [tail]
      have hc₂ : augDiffTupleProd (Fin.cons h (fun i : Fin r ↦ g i.succ)) =
          (1 - MonoidAlgebra.single h (1 : ℤ)) * tail := by
        rw [augDiffTupleProd, List.ofFn_succ, List.prod_cons]
        simp [tail]
      rw [hc₁, hc₂, ← sub_mul, ← mul_assoc, mul_sub, mul_one, MonoidAlgebra.single_mul_single,
        one_mul, sub_sub_sub_cancel_left]
    rw [hsplit, hident]
    exact sub_mem (Submodule.subset_span ⟨_, rfl⟩) (Submodule.subset_span ⟨_, rfl⟩)
  | zero => simp
  | add x y _ _ hx hy => rw [mul_add]; exact add_mem hx hy
  | smul c x _ hx => rw [mul_smul_comm]; exact Submodule.smul_mem _ c hx

private def augDiffIdeal (G : Type*) [Group G] (r : ℕ) : Ideal (MonoidAlgebra ℤ G) where
  carrier := Submodule.span ℤ (augDiffSpanSet G (r + 1))
  add_mem' ha hb := add_mem ha hb
  zero_mem' := zero_mem _
  smul_mem' a {u} hu := by
    change a * u ∈ Submodule.span ℤ (augDiffSpanSet G (r + 1))
    induction a using MonoidAlgebra.induction_linear with
    | zero => simp
    | add a₁ a₂ h₁ h₂ => rw [add_mul]; exact add_mem h₁ h₂
    | single h c =>
      have hsc : MonoidAlgebra.single h c = c • MonoidAlgebra.single h (1 : ℤ) := by
        ext k; simp
      rw [hsc, smul_mul_assoc]
      exact Submodule.smul_mem _ c (single_mul_mem_span_augDiffSpanSet r h hu)

private lemma augmentationIdeal_le_augDiffIdeal_zero (G : Type*) [Group G] :
    augmentationIdeal G ≤ augDiffIdeal G 0 := by
  intro x hx
  have hdiff : x - MonoidAlgebra.single 1 (MonoidAlgebra.augmentation ℤ G x) ∈
      Submodule.span ℤ (augDiffSpanSet G 1) := by
    clear hx
    induction x using MonoidAlgebra.induction_linear with
    | zero => simp
    | add x y hx hy =>
      simpa only [map_add, MonoidAlgebra.single_add, add_sub_add_comm] using add_mem hx hy
    | single g c =>
      rw [MonoidAlgebra.augmentation_single]
      have hsc (u : G) : c • MonoidAlgebra.single u (1 : ℤ) = MonoidAlgebra.single u c := by
        ext k; simp
      have hrewrite : MonoidAlgebra.single g c - MonoidAlgebra.single 1 c =
          (-c) • augDiffTupleProd (fun _ : Fin 1 ↦ g) := by
        rw [augDiffTupleProd, List.ofFn_succ, List.ofFn_zero, List.prod_cons, List.prod_nil,
          mul_one, neg_smul, smul_sub, MonoidAlgebra.one_def, hsc 1, hsc g, neg_sub]
      rw [hrewrite]
      exact Submodule.smul_mem _ (-c) (Submodule.subset_span ⟨fun _ ↦ g, rfl⟩)
  rw [mem_augmentationIdeal_iff.mp hx, MonoidAlgebra.single_zero, sub_zero] at hdiff
  exact hdiff

private lemma augmentationIdeal_pow_le_augDiffIdeal (G : Type*) [Group G] (r : ℕ) :
    augmentationIdeal G ^ (r + 1) ≤ augDiffIdeal G r := by
  induction r with
  | zero =>
    rw [zero_add, Submodule.pow_one]
    exact augmentationIdeal_le_augDiffIdeal_zero G
  | succ m ih =>
    rw [(augmentationIdeal G).pow_succ' (Nat.succ_ne_zero m), Submodule.mul_le]
    intro x hx y hy
    have hx' : x ∈ Submodule.span ℤ (augDiffSpanSet G 1) :=
      augmentationIdeal_le_augDiffIdeal_zero G hx
    have hy' : y ∈ Submodule.span ℤ (augDiffSpanSet G (m + 1)) := ih hy
    clear hx hy
    change x * y ∈ Submodule.span ℤ (augDiffSpanSet G (m + 2))
    induction hx' using Submodule.span_induction with
    | mem x₀ hx₀ =>
      rcases hx₀ with ⟨g₀, rfl⟩
      have hg₀ : augDiffTupleProd g₀ = 1 - MonoidAlgebra.single (g₀ 0) (1 : ℤ) := by
        rw [augDiffTupleProd, List.ofFn_succ, List.ofFn_zero, List.prod_cons, List.prod_nil,
          mul_one]
      rw [hg₀]
      induction hy' using Submodule.span_induction with
      | mem y₀ hy₀ =>
        rcases hy₀ with ⟨g, rfl⟩
        have hcons : (1 - MonoidAlgebra.single (g₀ 0) (1 : ℤ)) * augDiffTupleProd g =
            augDiffTupleProd (Fin.cons (g₀ 0) g) := by
          rw [augDiffTupleProd, augDiffTupleProd, List.ofFn_succ, List.prod_cons]
          simp
        rw [hcons]
        exact Submodule.subset_span ⟨Fin.cons (g₀ 0) g, rfl⟩
      | zero => simp
      | add y₁ y₂ _ _ h₁ h₂ => rw [mul_add]; exact add_mem h₁ h₂
      | smul c y₁ _ h₁ => rw [mul_smul_comm]; exact Submodule.smul_mem _ c h₁
    | zero => simp
    | add x₁ x₂ _ _ h₁ h₂ => rw [add_mul]; exact add_mem h₁ h₂
    | smul c x₁ _ h₁ => rw [smul_mul_assoc]; exact Submodule.smul_mem _ c h₁

private def iteratedComulAux {X : Type*} [TopologicalSpace X] (x₀ : X)
    (μ : BasedMap X (WedgeSum (fun _ : Bool ↦ x₀)) x₀ (WedgeSum.base _)) :
    ∀ n : ℕ, BasedMap X (WedgeSum (fun _ : Fin n ↦ x₀)) x₀ (WedgeSum.base _)
  | 0 => constBasedMap X _ x₀ (WedgeSum.base _)
  | m + 1 =>
      let shift : BasedMap (WedgeSum (fun _ : Fin m ↦ x₀))
          (WedgeSum (fun _ : Fin (m + 1) ↦ x₀)) (WedgeSum.base _) (WedgeSum.base _) :=
        wedgeFoldBasedMap fun i : Fin m ↦
          wedgeInclBasedMap (fun _ : Fin (m + 1) ↦ x₀) i.succ
      compBasedMap
        (wedgeBasedMap (wedgeInclBasedMap (fun _ : Fin (m + 1) ↦ x₀) 0)
          (compBasedMap shift (iteratedComulAux x₀ μ m)))
        μ

private lemma mk_comp_wedgeFold_iteratedComulAux {X Y : Type*} [TopologicalSpace X]
    [TopologicalSpace Y] {x₀ : X} {y₀ : Y} [AdmissibleCouple X x₀ Y y₀] :
    ∀ {n : ℕ} (b : Fin n → BasedMap X Y x₀ y₀),
      PointedHomotopySet.mk
        (compBasedMap (wedgeFoldBasedMap b)
          (iteratedComulAux x₀
            (AdmissibleCouple.comul (X := X) (x₀ := x₀) (Y := Y) (y₀ := y₀)) n)) =
        tupleProd (fun k : Fin n ↦ PointedHomotopySet.mk (b k))
  | 0, b => by
      rw [iteratedComulAux, compBasedMap_const_right, mk_constBasedMap,
        AdmissibleCouple.const_eq_one, tupleProd_zero]
  | m + 1, b => by
      let μ := AdmissibleCouple.comul (X := X) (x₀ := x₀) (Y := Y) (y₀ := y₀)
      let shift : BasedMap (WedgeSum (fun _ : Fin m ↦ x₀))
          (WedgeSum (fun _ : Fin (m + 1) ↦ x₀)) (WedgeSum.base _) (WedgeSum.base _) :=
        wedgeFoldBasedMap fun i : Fin m ↦
          wedgeInclBasedMap (fun _ : Fin (m + 1) ↦ x₀) i.succ
      have hcomp :
          compBasedMap (wedgeFoldBasedMap b) (iteratedComulAux x₀ μ (m + 1)) =
            AdmissibleCouple.mapMul (b 0)
              (compBasedMap (wedgeFoldBasedMap (fun i : Fin m ↦ b i.succ))
                (iteratedComulAux x₀ μ m)) := by
        rw [iteratedComulAux, AdmissibleCouple.mapMul_def, ← compBasedMap_assoc]
        congr 1
        apply Subtype.ext
        refine WedgeSum.hom_ext (by simp) fun j ↦ ?_
        ext x; cases j
        · simp
        · simp only [ContinuousMap.comp_apply, compBasedMap_apply, wedgeBasedMap_incl_true]
          generalize (iteratedComulAux x₀ μ m).1 x = w
          induction w using WedgeSum.ind with
          | base => simp
          | incl i z => simp
      change PointedHomotopySet.mk
        (compBasedMap (wedgeFoldBasedMap b) (iteratedComulAux x₀ μ (m + 1))) = _
      rw [hcomp, AdmissibleCouple.mk_mapMul_eq, mk_comp_wedgeFold_iteratedComulAux,
        tupleProd_succ]

private lemma augDiffTupleProd_eq_cubeSum {G : Type*} [Group G] {n : ℕ} (g : Fin n → G) :
    augDiffTupleProd g =
      ∑ d : Fin n → Bool,
        (-1 : ℤ) ^ (Finset.univ.filter (fun k ↦ d k = true)).card •
          MonoidAlgebra.single (tupleProd (fun k ↦ if d k = true then g k else 1)) 1 := by
  classical
  have huniv : augDiffTupleProd g = maskedFactorProd Finset.univ g := by
    rw [augDiffTupleProd, maskedFactorProd]
    congr 1; apply List.ofFn_inj.mpr; ext k; simp
  rw [huniv, ← groupRingTupleProd_altTupleMaskSum_single Finset.univ g,
    altTupleMaskSum, sum_addMonoidHom_apply, map_sum]
  have hpow : (Finset.univ : Finset (Fin n)).powerset = Finset.univ := by
    ext L; simp
  rw [hpow]
  refine Finset.sum_bij (fun L _ ↦ fun k ↦ decide (k ∈ L)) ?_ ?_ ?_ ?_
  · intro L _; exact Finset.mem_univ _
  · intro L₁ _ L₂ _ h
    ext k
    have hk := congrFun h k
    simpa using hk
  · intro d _
    refine ⟨Finset.univ.filter (fun k ↦ d k = true), Finset.mem_univ _, ?_⟩
    ext k; simp
  · intro L _
    simp only [AddMonoidHom.smul_apply, map_zsmul, tupleMaskEnsemble,
      Finsupp.mapDomain.addMonoidHom_apply, Finsupp.mapDomain_single, groupRingTupleProd_single]
    have hcard : (Finset.univ.filter (fun k : Fin n ↦ decide (k ∈ L) = true)) = L := by
      ext k; simp
    have hmask : (fun k : Fin n ↦ if decide (k ∈ L) = true then g k else 1) = tupleMask L g := by
      ext k; simp [tupleMask_apply]
    rw [hcard, hmask]

/-- For any Hausdorff space `Y` with `[Topology.CWComplex (Set.univ : Set Y)]`, basepoint `y₀ : Y`,
abelian group `L`, and function `f : FundamentalGroup Y y₀ → L`, the homotopy-invariant order
`circleInvariantOrder f` equals the algebraic group-ring degree `groupFuncDegree f` in
`WithBot ℕ∞`. -/
theorem circleInvariantOrder_eq_groupFuncDegree
    {Y : Type*} [TopologicalSpace Y] [T2Space Y] [Topology.CWComplex (Set.univ : Set Y)]
    {y₀ : Y} {L : Type*} [AddCommGroup L] (f : FundamentalGroup Y y₀ → L) :
    circleInvariantOrder (y₀ := y₀) f = groupFuncDegree f := by
  refine withBotENat_ext ?_ fun r ↦ ?_
  · rw [circleInvariantOrder_eq_bot_iff, groupFuncDegree_eq_bot_iff]
  · rw [circleInvariantOrder_le_natCast_iff, groupFuncDegree_le_natCast_iff]
    constructor
    · intro hord x hx
      have hspan : x ∈ Submodule.span ℤ (augDiffSpanSet (FundamentalGroup Y y₀) (r + 1)) :=
        augmentationIdeal_pow_le_augDiffIdeal (FundamentalGroup Y y₀) r hx
      have hker : Submodule.span ℤ (augDiffSpanSet (FundamentalGroup Y y₀) (r + 1)) ≤
          (liftGroupRing f).ker.toIntSubmodule := by
        rw [Submodule.span_le]
        rintro _ ⟨g, rfl⟩
        change liftGroupRing f (augDiffTupleProd g) = 0
        have hex_map (k : Fin (r + 1)) :
            ∃ a : BasedMap Circle Y 1 y₀,
              circleFundamentalGroupMulEquiv Y y₀ (PointedHomotopySet.mk a) = g k := by
          induction hsymm : (circleFundamentalGroupMulEquiv Y y₀).symm (g k) with
          | hmk a =>
            exact ⟨a, by rw [← hsymm, MulEquiv.apply_symm_apply]⟩
        choose a ha using hex_map
        let x₀_fam : Fin (r + 1) → Circle := fun _ ↦ (1 : Circle)
        let p : BasedMap Circle (WedgeSum x₀_fam) 1 (WedgeSum.base x₀_fam) :=
          iteratedComulAux (1 : Circle)
            (AdmissibleCouple.comul (X := Circle) (x₀ := 1) (Y := Y) (y₀ := y₀)) (r + 1)
        let q : BasedMap (WedgeSum x₀_fam) Y (WedgeSum.base x₀_fam) y₀ :=
          wedgeFoldBasedMap (x₀ := x₀_fam) a
        have hcoh := alternatingWedgeCube_mem_coherentSubgroup x₀_fam p q
        have hvan := hord _ hcoh
        rw [map_sum] at hvan
        rw [augDiffTupleProd_eq_cubeSum, map_sum, ← hvan]
        refine Finset.sum_congr rfl fun d _ ↦ ?_
        rw [map_zsmul, map_zsmul, liftGroupRing_single_one, liftEnsemble_singleMap]
        congr 1
        have hcomp_q :
            compBasedMap q (wedgeCubeProj x₀_fam d) =
              wedgeFoldBasedMap (x₀ := x₀_fam) (fun k : Fin (r + 1) ↦
                if d k = true then a k else constBasedMap Circle Y 1 y₀) := by
          dsimp only [q]
          apply Subtype.ext
          refine WedgeSum.hom_ext ?_ fun k ↦ ?_
          · rw [compBasedMap_apply, wedgeCubeProj_base, wedgeFoldBasedMap_base,
              wedgeFoldBasedMap_base]
          · ext z
            rw [ContinuousMap.comp_apply, ContinuousMap.comp_apply, compBasedMap_apply,
              wedgeCubeProj_incl, wedgeFoldBasedMap_incl]
            split_ifs with hd
            · rw [wedgeFoldBasedMap_incl]
            · rw [wedgeFoldBasedMap_base, constBasedMap_apply]
        rw [← compBasedMap_assoc, hcomp_q]
        apply congrArg f
        rw [mk_comp_wedgeFold_iteratedComulAux, map_tupleProd]
        congr 1; funext k
        split_ifs with hd
        · exact (ha k).symm
        · rw [mk_constBasedMap, AdmissibleCouple.const_eq_one, map_one]
      exact hker hspan
    · intro hdeg A hA
      have hA_coh : IsCoherentZero r A := (isCoherentZero_def r A).mpr hA
      obtain ⟨n, _, z, hz_prod, hz_proj⟩ :=
        exists_fundamentalGroupTuple_of_isCoherentZero y₀ A hA_coh
      let Z : (Fin n → FundamentalGroup Y y₀) →₀ ℤ :=
        ∑ a : A.support, A a.1 • Finsupp.single (z a) 1
      have hmem := groupRingTupleProd_mem_augmentationIdeal_pow Z hz_proj
      have h0 := hdeg (groupRingTupleProd Z) hmem
      have hZ_eval :
          liftGroupRing f (groupRingTupleProd Z) =
            liftEnsemble
              (fun b ↦ f (circleFundamentalGroupMulEquiv Y y₀ (PointedHomotopySet.mk b))) A := by
        dsimp only [Z]
        rw [map_sum, map_sum, liftEnsemble_def, Finsupp.sum,
          ← Finset.sum_coe_sort A.support
            (fun b ↦ A b • f (circleFundamentalGroupMulEquiv Y y₀ (PointedHomotopySet.mk b)))]
        refine Finset.sum_congr rfl fun a _ ↦ ?_
        rw [map_zsmul, map_zsmul, groupRingTupleProd_single, liftGroupRing_single_one, hz_prod a]
      rw [← hZ_eval, h0]

/-- Pointed-homotopy-set formulation of `circleInvariantOrder_eq_groupFuncDegree`: for any
`f' : PointedHomotopySet Circle 1 Y y₀ → L`, its homotopy-invariant order equals the group-ring
degree of `f' ∘ (circleFundamentalGroupMulEquiv Y y₀).symm`. -/
theorem homotopyInvariantOrder_circle_eq_groupFuncDegree
    {Y : Type*} [TopologicalSpace Y] [T2Space Y] [Topology.CWComplex (Set.univ : Set Y)]
    {y₀ : Y} {L : Type*} [AddCommGroup L] (f' : PointedHomotopySet Circle 1 Y y₀ → L) :
    homotopyInvariantOrder f' =
      groupFuncDegree (f' ∘ (circleFundamentalGroupMulEquiv Y y₀).symm) := by
  have heq := circleInvariantOrder_eq_groupFuncDegree
    (y₀ := y₀) (f' ∘ (circleFundamentalGroupMulEquiv Y y₀).symm)
  rw [circleInvariantOrder_def] at heq
  have hfun :
      (fun α ↦ (f' ∘ (circleFundamentalGroupMulEquiv Y y₀).symm)
        (circleFundamentalGroupMulEquiv Y y₀ α)) = f' := by
    ext α; simp
  rwa [hfun] at heq

/-! ### 4. Classical CW structure on `Circle` and quadratic degree-2 / order-2 witness -/

/-- Homeomorphism between the single-summand wedge of circles `WedgeSum (fun _ : Unit ↦ 1)` and
`Circle`. -/
def wedgeUnitCircleHomeomorph :
    WedgeSum (fun _ : Unit ↦ (1 : Circle)) ≃ₜ Circle :=
  let liftMap : C(WedgeSum (fun _ : Unit ↦ (1 : Circle)), Circle) :=
    WedgeSum.lift (x := fun _ : Unit ↦ (1 : Circle))
      (fun _ : Unit ↦ ContinuousMap.id Circle) 1 (fun _ ↦ ContinuousMap.id_apply 1)
  { toFun := liftMap
    invFun := WedgeSum.incl (fun _ : Unit ↦ (1 : Circle)) ()
    left_inv := fun w ↦ by
      induction w using WedgeSum.ind with
      | base =>
        dsimp only [liftMap]
        rw [WedgeSum.lift_base]
        exact WedgeSum.incl_apply_self (x := fun _ : Unit ↦ (1 : Circle)) ()
      | incl u z =>
        cases u
        dsimp only [liftMap]
        rw [WedgeSum.lift_incl, ContinuousMap.id_apply]
    right_inv := fun z ↦ by
      dsimp only [liftMap]
      rw [WedgeSum.lift_incl, ContinuousMap.id_apply]
    continuous_toFun := liftMap.continuous
    continuous_invFun := (WedgeSum.incl (fun _ : Unit ↦ (1 : Circle)) ()).continuous }

/-- Classical CW complex structure on `(Set.univ : Set Circle)`, transported from the single-circle
case of `TauCeti.WedgeSum.circleCWComplex` along `wedgeUnitCircleHomeomorph`. -/
local instance instCWComplexUnivCircle : Topology.CWComplex (Set.univ : Set Circle) :=
  (wedgeUnitCircleHomeomorph.isClosedEmbedding.relCWComplex
    (C := Set.univ) (D := ∅) (C' := Set.univ) (D' := ∅)
    (by simp [wedgeUnitCircleHomeomorph.surjective.range_eq])
    (Set.image_empty _)).toCWComplex

/-- Explicit quadratic homotopy invariant `g ↦ (deg g)^2` on `FundamentalGroup Circle 1`, where
`deg g : ℤ` is the winding number assigned by `Circle.fundamentalGroupMulEquiv 1`. -/
def quadCircleInvariant (g : FundamentalGroup Circle 1) : ℤ :=
  ((Circle.fundamentalGroupMulEquiv 1 g).toAdd) ^ 2

/-- Definitional unfolding of `quadCircleInvariant`. -/
theorem quadCircleInvariant_def (g : FundamentalGroup Circle 1) :
    quadCircleInvariant g = ((Circle.fundamentalGroupMulEquiv 1 g).toAdd) ^ 2 := by
  rw [quadCircleInvariant]

/-- The quadratic invariant `quadCircleInvariant` on `FundamentalGroup Circle 1` has algebraic
group-ring degree equal to `2`. -/
theorem groupFuncDegree_quadCircleInvariant :
    groupFuncDegree quadCircleInvariant = (2 : WithBot ℕ∞) := by
  have hle2 : groupFuncDegree quadCircleInvariant ≤ ((2 : ℕ) : WithBot ℕ∞) := by
    rw [groupFuncDegree_le_natCast_iff]
    intro x hx
    have hspan : x ∈ Submodule.span ℤ (augDiffSpanSet (FundamentalGroup Circle 1) 3) :=
      augmentationIdeal_pow_le_augDiffIdeal (FundamentalGroup Circle 1) 2 hx
    have hker : Submodule.span ℤ (augDiffSpanSet (FundamentalGroup Circle 1) 3) ≤
        (liftGroupRing quadCircleInvariant).ker.toIntSubmodule := by
      rw [Submodule.span_le]
      rintro _ ⟨g, rfl⟩
      change liftGroupRing quadCircleInvariant (augDiffTupleProd g) = 0
      rw [augDiffTupleProd, List.ofFn_succ, List.ofFn_succ, List.ofFn_succ, List.ofFn_zero,
        List.prod_cons, List.prod_cons, List.prod_cons, List.prod_nil, mul_one]
      let g₀ := g 0
      let g₁ := g 1
      let g₂ := g 2
      change liftGroupRing quadCircleInvariant
        ((1 - MonoidAlgebra.single g₀ 1) *
          ((1 - MonoidAlgebra.single g₁ 1) * (1 - MonoidAlgebra.single g₂ 1))) = 0
      have hexpand :
          (1 - MonoidAlgebra.single g₀ (1 : ℤ)) *
            ((1 - MonoidAlgebra.single g₁ (1 : ℤ)) * (1 - MonoidAlgebra.single g₂ (1 : ℤ))) =
          1 - MonoidAlgebra.single g₀ 1 - MonoidAlgebra.single g₁ 1 - MonoidAlgebra.single g₂ 1 +
            MonoidAlgebra.single (g₀ * g₁) 1 + MonoidAlgebra.single (g₀ * g₂) 1 +
            MonoidAlgebra.single (g₁ * g₂) 1 - MonoidAlgebra.single (g₀ * g₁ * g₂) 1 := by
        simp only [mul_sub, sub_mul, mul_one, one_mul, MonoidAlgebra.single_mul_single]
        abel_nf
        rw [mul_assoc]
      rw [hexpand]
      simp only [map_sub, map_add, liftGroupRing_one, liftGroupRing_single_one,
        quadCircleInvariant_def]
      simp only [map_one, map_mul, toAdd_one, toAdd_mul]
      ring
    exact hker hspan
  let t : FundamentalGroup Circle 1 :=
    (Circle.fundamentalGroupMulEquiv 1).symm (Multiplicative.ofAdd 1)
  have ht_add : (Circle.fundamentalGroupMulEquiv 1 t).toAdd = 1 := by
    simp [t]
  have hnot_bot : groupFuncDegree quadCircleInvariant ≠ ⊥ := by
    rw [Ne, groupFuncDegree_eq_bot_iff, not_forall]
    refine ⟨t, ?_⟩
    rw [quadCircleInvariant_def, ht_add]
    norm_num
  have hnot_le1 : ¬(groupFuncDegree quadCircleInvariant ≤ ((1 : ℕ) : WithBot ℕ∞)) := by
    rw [groupFuncDegree_le_natCast_iff]
    intro h1
    let w : MonoidAlgebra ℤ (FundamentalGroup Circle 1) :=
      (1 - MonoidAlgebra.single t 1) * (1 - MonoidAlgebra.single t 1)
    have hw_mem : w ∈ augmentationIdeal (FundamentalGroup Circle 1) ^ 2 := by
      rw [Submodule.pow_succ, Submodule.pow_one]
      exact Submodule.mul_mem_mul (one_sub_single_mem_augmentationIdeal t)
        (one_sub_single_mem_augmentationIdeal t)
    have hw_zero := h1 w hw_mem
    have hw_exp : w = 1 - MonoidAlgebra.single t 1 - MonoidAlgebra.single t 1 +
        MonoidAlgebra.single (t * t) 1 := by
      dsimp only [w]
      simp only [mul_sub, sub_mul, mul_one, one_mul, MonoidAlgebra.single_mul_single]
      abel
    rw [hw_exp] at hw_zero
    simp only [map_add, map_sub, liftGroupRing_one, liftGroupRing_single_one,
      quadCircleInvariant_def] at hw_zero
    simp only [map_one, map_mul, toAdd_one, toAdd_mul, ht_add] at hw_zero
    norm_num at hw_zero
  generalize hd : groupFuncDegree quadCircleInvariant = d at hle2 hnot_bot hnot_le1
  cases d with
  | bot => exact (hnot_bot rfl).elim
  | coe a =>
    cases a with
    | top =>
      have ht := WithBot.coe_le_coe.mp hle2
      exact absurd ht (not_le_of_gt (ENat.natCast_lt_top 2))
    | coe k =>
      have hk2 : k ≤ 2 := by
        have h := WithBot.coe_le_coe.mp hle2
        exact_mod_cast h
      have hk1 : ¬(k ≤ 1) := fun hk ↦ hnot_le1 (WithBot.coe_le_coe.mpr (by exact_mod_cast hk))
      have hk_eq : k = 2 := by omega
      subst hk_eq
      rfl

/-- The quadratic invariant `quadCircleInvariant` on `FundamentalGroup Circle 1` has circle
homotopy-invariant order equal to `2`. -/
theorem circleInvariantOrder_quadCircleInvariant :
    circleInvariantOrder (y₀ := (1 : Circle)) quadCircleInvariant = (2 : WithBot ℕ∞) := by
  rw [circleInvariantOrder_eq_groupFuncDegree, groupFuncDegree_quadCircleInvariant]

end Papers.arxiv_2406_02526
