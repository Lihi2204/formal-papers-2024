module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Shripad Garge, Uday Bhaskar Sharma, "A
   Frobenius-Type Formula for Compact Lie Groups", arXiv:2410.12282,
   https://arxiv.org/abs/2410.12282. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.GroupTheory.CompactLie.ClassicalFamilies
public import PaperLib.GroupTheory.Growth.LocallySubexponential
public import PaperLib.Topology.LocallyCompactGroupLie.Basic
public import Papers.arxiv_2410_12282.Defs

import PaperLib.Topology.LocallyCompactGroupLie.GleasonYamabe.LieQuotient
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import TauCeti.Geometry.Lie.Exponential.CommutativeGroup.Classification
import TauCeti.Topology.Algebra.ContinuousMonoidHom.QuotientKerEquiv
import TauCeti.Topology.Algebra.UnitaryGroup
import TauCeti.Topology.Instances.Matrix

/-!
# Structure Theorem for Compact Lie FC Groups

Self-contained formalization of the structure theorem for compact finite-dimensional real Lie
FC groups in Section 4 (`\label{StrLieFC}`, lines 405–422) of Garge and Sharma
(`arXiv:2410.12282`), proved under standard Lean axioms via central 2-cocycle averaging, together
with the structural analysis of the maximal-torus normalizer `N_{SU(n)}(T)` refuting the
Section 4 claim (`main.tex:371`) that `N_{SU(n)}(T)` is an FC group for `n > 1`:

1. For a Hausdorff finite-dimensional smooth real Lie group `G`, `G⁰` is an open real Lie
   subgroup, and if `G` is FC then `G⁰ ≤ Subgroup.center G`.
2. For compact Lie FC `G`, `G⁰ ≃ₜ* CompactTorus k`, hence `G⁰` is divisible with finite torsion.
3. Averaging the central 2-cocycle over `G ⧸ G⁰` yields finite `Δ ≤ G` with `G⁰ ⊔ Δ = ⊤`, so
   `(u, δ) ↦ (u : G) * (δ : G)` induces `((G⁰ × Δ) ⧸ N) ≃ₜ* G` with central diagonal kernel
   `N` (`N₀ = G⁰ ⊓ Δ`).
4. For every `2 ≤ n`, `N_{SU(n)}(T)` is not an FC group
   (`not_isFCGroup_normalizer_specialUnitaryMaximalTorus`), while for `n = 2` it is a compact
   finite-dimensional smooth real Lie group containing an open finite-index commutative subgroup
   isomorphic to `Circle` (`isFiniteDimRealLieGroup_normalizer_specialUnitaryMaximalTorus_two`).

## Main declarations

* `Papers.«arxiv-2410.12282».isOpen_connectedComponentOfOne`,
  `isFiniteDimRealLieGroup_connectedComponentOfOne`,
  `connectedComponentOfOne_le_center_of_isFCGroup`,
  `isMulCommutative_connectedComponentOfOne_of_isFCGroup`,
  `compactSpace_connectedComponentOfOne`, `finite_quotient_connectedComponentOfOne`.
* `Papers.«arxiv-2410.12282».nonempty_continuousMulEquiv_compactTorus_of_isFCGroup`,
  `pow_surjective_compactTorus`, `finite_torsion_compactTorus`.
* `Papers.«arxiv-2410.12282».exists_finite_subgroup_sup_connectedComponentOfOne_eq_top`.
* `Papers.«arxiv-2410.12282».fcProductMulHom`, `fcProductMulHom_def`, `fcProductMulHom_apply`,
  `mem_ker_fcProductMulHom_iff`, `surjective_fcProductMulHom_iff`,
  `ker_fcProductMulHom_le_center`, `finite_ker_fcProductMulHom`.
* `Papers.«arxiv-2410.12282».exists_compact_lie_fc_structure`,
  `exists_compact_lie_fc_structure_circle`, `exists_compact_lie_fc_structure_perm_three`.
* `Papers.«arxiv-2410.12282».not_isFCGroup_normalizer_specialUnitaryMaximalTorus`,
  `isClosed_normalizer_specialUnitaryMaximalTorus`,
  `isFiniteDimRealLieGroup_normalizer_specialUnitaryMaximalTorus_two`.

## Source correspondence

* `main.tex` (`arXiv:2410.12282`):
  * Section 4, line 371: `not_isFCGroup_normalizer_specialUnitaryMaximalTorus`.
  * Section 4, lines 405–422 (`\label{StrLieFC}`): `exists_compact_lie_fc_structure` and
    supporting lemmas `isFiniteDimRealLieGroup_connectedComponentOfOne`,
    `connectedComponentOfOne_le_center_of_isFCGroup`,
    `nonempty_continuousMulEquiv_compactTorus_of_isFCGroup`, and
    `exists_finite_subgroup_sup_connectedComponentOfOne_eq_top`.

-/

public section

namespace Papers.arxiv_2410_12282

open TauCeti TopologicalGroup
open scoped ContDiff Manifold Matrix Pointwise

section IdentityComponentAndCentrality

/-- The identity connected component of a Hausdorff finite-dimensional smooth real Lie group is
open. -/
theorem isOpen_connectedComponentOfOne {G : Type*} [Group G] [TopologicalSpace G]
    [IsTopologicalGroup G] (hG : IsFiniteDimRealLieGroup G) :
    IsOpen (Subgroup.connectedComponentOfOne G : Set G) := by
  rw [Subgroup.coe_connectedComponentOfOne]
  exact hG.isOpen_connectedComponent (1 : G)

/-- The identity connected component of a Hausdorff finite-dimensional smooth real Lie group is
itself a Hausdorff finite-dimensional smooth real Lie group. -/
theorem isFiniteDimRealLieGroup_connectedComponentOfOne {G : Type*} [Group G]
    [TopologicalSpace G] [IsTopologicalGroup G] (hG : IsFiniteDimRealLieGroup G) :
    IsFiniteDimRealLieGroup (Subgroup.connectedComponentOfOne G) := by
  let U : OpenSubgroup G :=
    { toSubgroup := Subgroup.connectedComponentOfOne G
      isOpen' := isOpen_connectedComponentOfOne hG }
  exact hG.openSubgroup U

/-- In any Hausdorff topological FC group, the identity connected component is contained in the
center. -/
theorem connectedComponentOfOne_le_center_of_isFCGroup {G : Type*} [Group G]
    [TopologicalSpace G] [IsTopologicalGroup G] [T2Space G] [Group.IsFCGroup G] :
    Subgroup.connectedComponentOfOne G ≤ Subgroup.center G := by
  intro g hg
  rw [Subgroup.mem_center_iff]
  intro x
  have hfin : (Subgroup.centralizer ({x} : Set G)).FiniteIndex :=
    Group.isFCGroup_iff_finite_index_centralizer.mp ‹_› x
  have hclosed : IsClosed (Subgroup.centralizer ({x} : Set G) : Set G) :=
    Set.isClosed_centralizer {x}
  have hopen : IsOpen (Subgroup.centralizer ({x} : Set G) : Set G) :=
    (Subgroup.centralizer ({x} : Set G)).isOpen_of_isClosed_of_finiteIndex hclosed
  have hle : Subgroup.connectedComponentOfOne G ≤ Subgroup.centralizer ({x} : Set G) :=
    Subgroup.connectedComponentOfOne_le_of_isOpen hopen
  exact Subgroup.mem_centralizer_iff.mp (hle hg) x rfl

/-- In any Hausdorff topological FC group, the identity connected component is commutative. -/
theorem isMulCommutative_connectedComponentOfOne_of_isFCGroup {G : Type*} [Group G]
    [TopologicalSpace G] [IsTopologicalGroup G] [T2Space G] [Group.IsFCGroup G] :
    IsMulCommutative (Subgroup.connectedComponentOfOne G) :=
  ⟨⟨fun a b ↦ Subtype.ext <|
    (Subgroup.mem_center_iff.mp (connectedComponentOfOne_le_center_of_isFCGroup a.2) b.1).symm⟩⟩

/-- In a compact topological group, the identity connected component is compact. -/
theorem compactSpace_connectedComponentOfOne {G : Type*} [Group G] [TopologicalSpace G]
    [IsTopologicalGroup G] [CompactSpace G] :
    CompactSpace (Subgroup.connectedComponentOfOne G) :=
  isCompact_iff_compactSpace.mp Subgroup.isClosed_connectedComponentOfOne.isCompact

/-- The component quotient `G ⧸ Subgroup.connectedComponentOfOne G` of a compact Hausdorff
finite-dimensional smooth real Lie group is finite. -/
theorem finite_quotient_connectedComponentOfOne {G : Type*} [Group G] [TopologicalSpace G]
    [IsTopologicalGroup G] (hG : IsFiniteDimRealLieGroup G) [CompactSpace G] :
    Finite (G ⧸ Subgroup.connectedComponentOfOne G) := by
  have _ : DiscreteTopology (G ⧸ Subgroup.connectedComponentOfOne G) :=
    QuotientGroup.discreteTopology (isOpen_connectedComponentOfOne hG)
  have _ : CompactSpace (G ⧸ Subgroup.connectedComponentOfOne G) := Quotient.compactSpace
  exact finite_of_compact_of_discrete

end IdentityComponentAndCentrality

section CompactTorusIdentificationAndDivisibility

private noncomputable def piCircleContinuousMulEquivCompactTorus (k : ℕ) :
    (Fin k → Circle) ≃ₜ* CompactTorus k :=
  let e := AddCircle.homeomorphCircle (one_ne_zero : (1 : ℝ) ≠ 0)
  { toFun := fun f j ↦ Multiplicative.ofAdd (e.symm (f j))
    invFun := fun t j ↦ e (Multiplicative.toAdd (t j))
    left_inv := fun f ↦ funext fun j ↦ e.apply_symm_apply (f j)
    right_inv := fun t ↦ funext fun j ↦ e.symm_apply_apply (Multiplicative.toAdd (t j))
    continuous_toFun := continuous_pi fun j ↦
      continuous_ofAdd.comp (e.symm.continuous.comp (continuous_apply j))
    continuous_invFun := continuous_pi fun j ↦
      e.continuous.comp (continuous_toAdd.comp (continuous_apply j))
    map_mul' := fun f₁ f₂ ↦ funext fun j ↦ by
      rw [Pi.mul_apply, Pi.mul_apply, ← ofAdd_add]
      refine congrArg Multiplicative.ofAdd (e.injective ?_)
      rw [e.apply_symm_apply, AddCircle.homeomorphCircle_apply, AddCircle.toCircle_add,
        ← AddCircle.homeomorphCircle_apply one_ne_zero,
        ← AddCircle.homeomorphCircle_apply one_ne_zero, e.apply_symm_apply, e.apply_symm_apply] }

/-- The identity connected component of a compact finite-dimensional smooth real Lie FC group is
topologically isomorphic to `CompactTorus k` for some `k : ℕ`. -/
theorem nonempty_continuousMulEquiv_compactTorus_of_isFCGroup {G : Type*} [Group G]
    [TopologicalSpace G] [IsTopologicalGroup G] (hG : IsFiniteDimRealLieGroup G)
    [CompactSpace G] [Group.IsFCGroup G] :
    ∃ k : ℕ, Nonempty (Subgroup.connectedComponentOfOne G ≃ₜ* CompactTorus k) := by
  have _ : T2Space G := hG.t2Space
  obtain ⟨_, d, cs, hlie⟩ := isFiniteDimRealLieGroup_connectedComponentOfOne hG
  let _ := cs
  have _ : LieGroup (𝓡 d) ∞ (Subgroup.connectedComponentOfOne G) := hlie
  have _ := isMulCommutative_connectedComponentOfOne_of_isFCGroup (G := G)
  have _ := compactSpace_connectedComponentOfOne (G := G)
  have _ : PreconnectedSpace (Subgroup.connectedComponentOfOne G) :=
    Subtype.preconnectedSpace (s := (Subgroup.connectedComponentOfOne G : Set G))
      isPreconnected_connectedComponent
  obtain ⟨e₁⟩ := TauCeti.nonempty_continuousMulEquiv_pi_circle
    (I := 𝓡 d) (G := Subgroup.connectedComponentOfOne G)
  exact ⟨_, ⟨e₁.trans (piCircleContinuousMulEquivCompactTorus _)⟩⟩

/-- For every `m > 0`, the `m`-th power map on `CompactTorus k` is surjective. -/
theorem pow_surjective_compactTorus {k m : ℕ} (hm : 0 < m) :
    Function.Surjective (fun x : CompactTorus k ↦ x ^ m) := by
  intro y
  have hm_ne : ((m : ℤ) : ℤ) ≠ 0 := Int.natCast_ne_zero.mpr hm.ne'
  refine ⟨fun j ↦ Multiplicative.ofAdd (DivisibleBy.div (Multiplicative.toAdd (y j)) (m : ℤ)),
    ?_⟩
  ext j
  simp only [Pi.pow_apply, ← ofAdd_nsmul, ← natCast_zsmul]
  rw [DivisibleBy.div_cancel _ hm_ne, ofAdd_toAdd]

/-- For every `m > 0`, the `m`-torsion subset `{ x : CompactTorus k | x ^ m = 1 }` is finite. -/
theorem finite_torsion_compactTorus {k m : ℕ} (hm : 0 < m) :
    Finite { x : CompactTorus k | x ^ m = 1 } := by
  have htor : ({ u : AddCircle (1 : ℝ) | m • u = 0 }).Finite :=
    AddCircle.finite_torsion (1 : ℝ) hm
  have _ : Finite ({ u : AddCircle (1 : ℝ) | m • u = 0 }) := htor.to_subtype
  let f : { x : CompactTorus k | x ^ m = 1 } →
      (Fin k → { u : AddCircle (1 : ℝ) | m • u = 0 }) :=
    fun x j ↦ ⟨Multiplicative.toAdd (x.1 j), by
      have hj := congrArg (fun t : CompactTorus k ↦ Multiplicative.toAdd (t j)) x.2
      simpa [Pi.pow_apply, toAdd_pow] using hj⟩
  refine Finite.of_injective f fun x y hxy ↦ Subtype.ext (funext fun j ↦ ?_)
  exact Multiplicative.toAdd.injective (congrArg Subtype.val (congrFun hxy j))

end CompactTorusIdentificationAndDivisibility

section FiniteSupplementViaCocycleAveraging

private lemma exists_normalized_section (G : Type*) [Group G] (N : Subgroup G) [N.Normal] :
    ∃ s : (G ⧸ N) → G, s 1 = 1 ∧ ∀ q : G ⧸ N, (QuotientGroup.mk (s q) : G ⧸ N) = q := by
  classical
  refine ⟨fun q ↦ if q = 1 then 1 else Quotient.out q, by simp, fun q ↦ ?_⟩
  by_cases hq : q = 1
  · subst hq; simp
  · simp [hq, Quotient.out_eq]

private lemma cocycle_avg_relation {Q A : Type*} [Group Q] [Fintype Q] [CommGroup A]
    (c : Q → Q → A) (hc : ∀ x y z : Q, c y z * c x (y * z) = c x y * c (x * y) z) (x y : Q) :
    (∏ z : Q, c y z) * (∏ z : Q, c x z) =
      (c x y) ^ (Fintype.card Q) * (∏ z : Q, c (x * y) z) := by
  have hshift : ∏ z : Q, c x z = ∏ z : Q, c x (y * z) :=
    (Fintype.prod_bijective (fun z : Q ↦ y * z) (Group.mulLeft_bijective y)
      (fun z ↦ c x (y * z)) (fun z ↦ c x z) (fun _ ↦ rfl)).symm
  rw [hshift, ← Finset.prod_mul_distrib, Finset.prod_congr rfl fun z _ ↦ hc x y z,
    Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ]

private lemma exists_torsion_section_data {G : Type*} [Group G] [TopologicalSpace G]
    [IsTopologicalGroup G] (hG : IsFiniteDimRealLieGroup G) [CompactSpace G]
    [Group.IsFCGroup G] :
    let Q := G ⧸ Subgroup.connectedComponentOfOne G
    ∃ (m : ℕ) (s' : Q → G), 0 < m ∧ s' 1 = 1 ∧
      (∀ q : Q, (QuotientGroup.mk (s' q) : Q) = q) ∧
      (∀ x y : Q, s' x * s' y * (s' (x * y))⁻¹ ∈ Subgroup.connectedComponentOfOne G) ∧
      (∀ x y : Q, (s' x * s' y * (s' (x * y))⁻¹) ^ m = 1) := by
  have _ : T2Space G := hG.t2Space
  let G0 := Subgroup.connectedComponentOfOne G
  let Q := G ⧸ G0
  have _ : Finite Q := finite_quotient_connectedComponentOfOne hG
  have _ : Fintype Q := Fintype.ofFinite Q
  let m : ℕ := Fintype.card Q
  have hm : 0 < m := Fintype.card_pos
  obtain ⟨k, ⟨eT⟩⟩ := nonempty_continuousMulEquiv_compactTorus_of_isFCGroup hG
  obtain ⟨s, hs1, hsmk⟩ := exists_normalized_section G G0
  have hcent : G0 ≤ Subgroup.center G := connectedComponentOfOne_le_center_of_isFCGroup
  have hc_mem : ∀ x y : Q, s x * s y * (s (x * y))⁻¹ ∈ G0 := fun x y ↦ by
    rw [← QuotientGroup.eq_one_iff]
    change QuotientGroup.mk' G0 (s x * s y * (s (x * y))⁻¹) = 1
    rw [map_mul, map_mul, map_inv, QuotientGroup.coe_mk', hsmk, hsmk, hsmk, mul_inv_cancel]
  let c : Q → Q → G0 := fun x y ↦ ⟨s x * s y * (s (x * y))⁻¹, hc_mem x y⟩
  have hcocycle : ∀ x y z : Q, c y z * c x (y * z) = c x y * c (x * y) z := fun x y z ↦ by
    apply Subtype.ext
    have hcomm : (c y z : G) * s x = s x * (c y z : G) :=
      (Subgroup.mem_center_iff.mp (hcent (c y z).2) (s x)).symm
    change (c y z : G) * (s x * s (y * z) * (s (x * (y * z)))⁻¹) =
      (s x * s y * (s (x * y))⁻¹) * (s (x * y) * s z * (s ((x * y) * z))⁻¹)
    rw [← mul_assoc (c y z : G), ← mul_assoc (c y z : G), hcomm, mul_assoc]
    dsimp only [c]; simp only [mul_assoc, inv_mul_cancel_left]
  let cT : Q → Q → CompactTorus k := fun x y ↦ eT (c x y)
  have hcT : ∀ x y z : Q, cT y z * cT x (y * z) = cT x y * cT (x * y) z := fun x y z ↦ by
    simp only [cT, ← map_mul, hcocycle x y z]
  let dT : Q → CompactTorus k := fun x ↦ ∏ z : Q, cT x z
  have hdT_rel : ∀ x y : Q, dT y * dT x = (cT x y) ^ m * dT (x * y) :=
    cocycle_avg_relation cT hcT
  have hbT_ex : ∀ x : Q, ∃ b : CompactTorus k, b ^ m = dT x :=
    fun x ↦ pow_surjective_compactTorus hm (dT x)
  classical
  let bT : Q → CompactTorus k := fun x ↦ if x = 1 then 1 else (hbT_ex x).choose
  have hc1 : ∀ z : Q, c 1 z = 1 := fun z ↦ Subtype.ext (by simp [c, hs1])
  have hdT1 : dT 1 = 1 := by simp [dT, cT, hc1]
  have hbT_pow : ∀ x : Q, (bT x) ^ m = dT x := fun x ↦ by
    by_cases hx : x = 1
    · subst hx; simp [bT, hdT1]
    · simp [bT, hx, (hbT_ex x).choose_spec]
  let b : Q → G0 := fun x ↦ eT.symm (bT x)
  have hb1 : b 1 = 1 := by simp [b, bT]
  let s' : Q → G := fun x ↦ (b x : G)⁻¹ * s x
  have hs'1 : s' 1 = 1 := by simp [s', hb1, hs1]
  have hs'mk : ∀ q : Q, (QuotientGroup.mk (s' q) : Q) = q := fun q ↦ by
    change QuotientGroup.mk' G0 ((b q : G)⁻¹ * s q) = q
    have hq1 : (QuotientGroup.mk (b q : G) : Q) = 1 := (QuotientGroup.eq_one_iff _).mpr (b q).2
    rw [map_mul, map_inv, QuotientGroup.coe_mk', hq1, inv_one, one_mul, hsmk]
  have hs'_mem : ∀ x y : Q, s' x * s' y * (s' (x * y))⁻¹ ∈ G0 := fun x y ↦ by
    rw [← QuotientGroup.eq_one_iff]
    change QuotientGroup.mk' G0 (s' x * s' y * (s' (x * y))⁻¹) = 1
    rw [map_mul, map_mul, map_inv, QuotientGroup.coe_mk', hs'mk, hs'mk, hs'mk, mul_inv_cancel]
  have hs'_pow : ∀ x y : Q, (s' x * s' y * (s' (x * y))⁻¹) ^ m = 1 := fun x y ↦ by
    let c'xy : G0 := ⟨s' x * s' y * (s' (x * y))⁻¹, hs'_mem x y⟩
    have hc'eq : c'xy = (b x)⁻¹ * (b y)⁻¹ * b (x * y) * c x y := by
      apply Subtype.ext
      have h1 : s x * (b y : G)⁻¹ = (b y : G)⁻¹ * s x :=
        Subgroup.mem_center_iff.mp (hcent (G0.inv_mem (b y).2)) (s x)
      have h2 : (s x * s y * (s (x * y))⁻¹) * (b (x * y) : G) =
          (b (x * y) : G) * (s x * s y * (s (x * y))⁻¹) :=
        Subgroup.mem_center_iff.mp (hcent (b (x * y)).2) _
      change (b x : G)⁻¹ * s x * ((b y : G)⁻¹ * s y) * ((b (x * y) : G)⁻¹ * s (x * y))⁻¹ =
        (b x : G)⁻¹ * (b y : G)⁻¹ * (b (x * y) : G) * (s x * s y * (s (x * y))⁻¹)
      calc
        (b x : G)⁻¹ * s x * ((b y : G)⁻¹ * s y) * ((b (x * y) : G)⁻¹ * s (x * y))⁻¹
            = (b x : G)⁻¹ * (s x * (b y : G)⁻¹) * s y * (s (x * y))⁻¹ * (b (x * y) : G) := by
                simp only [mul_inv_rev, inv_inv, mul_assoc]
        _ = (b x : G)⁻¹ * (b y : G)⁻¹ * ((s x * s y * (s (x * y))⁻¹) * (b (x * y) : G)) := by
              rw [h1]; simp only [mul_assoc]
        _ = (b x : G)⁻¹ * (b y : G)⁻¹ * (b (x * y) : G) * (s x * s y * (s (x * y))⁻¹) := by
              rw [h2]; simp only [mul_assoc]
    have heT_pow : (eT c'xy) ^ m = 1 := by
      have heT_val : eT c'xy = (bT x)⁻¹ * (bT y)⁻¹ * bT (x * y) * cT x y := by
        rw [hc'eq, map_mul, map_mul, map_mul, map_inv, map_inv]; simp [b, cT]
      rw [heT_val, mul_pow, mul_pow, mul_pow, inv_pow, inv_pow, hbT_pow, hbT_pow, hbT_pow]
      have hinv : (dT x)⁻¹ * (dT y)⁻¹ * dT (x * y) * (cT x y) ^ m =
          (dT y * dT x)⁻¹ * ((cT x y) ^ m * dT (x * y)) := by rw [mul_inv_rev]; ac_rfl
      rw [hinv, hdT_rel x y, inv_mul_cancel]
    have hc'1 : c'xy ^ m = 1 := eT.injective (by rw [map_pow, heT_pow, map_one])
    simpa [c'xy] using congrArg Subtype.val hc'1
  exact ⟨m, s', hm, hs'1, hs'mk, hs'_mem, hs'_pow⟩

/-- For any compact finite-dimensional smooth real Lie FC group `G`, there exists a finite
subgroup `Δ : Subgroup G` such that `Subgroup.connectedComponentOfOne G ⊔ Δ = ⊤`. -/
theorem exists_finite_subgroup_sup_connectedComponentOfOne_eq_top {G : Type*} [Group G]
    [TopologicalSpace G] [IsTopologicalGroup G] (hG : IsFiniteDimRealLieGroup G)
    [CompactSpace G] [Group.IsFCGroup G] :
    ∃ Δ : Subgroup G, Finite Δ ∧ Subgroup.connectedComponentOfOne G ⊔ Δ = ⊤ := by
  have _ : T2Space G := hG.t2Space
  let G0 := Subgroup.connectedComponentOfOne G
  let Q := G ⧸ G0
  have _ : Finite Q := finite_quotient_connectedComponentOfOne hG
  have hcent : G0 ≤ Subgroup.center G := connectedComponentOfOne_le_center_of_isFCGroup
  obtain ⟨m, s', hm, hs'1, hs'mk, hs'_mem, hs'_pow⟩ := exists_torsion_section_data hG
  let K : Subgroup G :=
    { carrier := { a : G | a ∈ G0 ∧ a ^ m = 1 }
      one_mem' := ⟨G0.one_mem, one_pow m⟩
      mul_mem' := fun {a b} ha hb ↦ ⟨G0.mul_mem ha.1 hb.1, by
        rw [Commute.mul_pow (Subgroup.mem_center_iff.mp (hcent ha.1) b).symm,
          ha.2, hb.2, mul_one]⟩
      inv_mem' := fun {a} ha ↦ ⟨G0.inv_mem ha.1, by rw [inv_pow, ha.2, inv_one]⟩ }
  have hK_fin : Finite K := by
    obtain ⟨k, ⟨eT⟩⟩ := nonempty_continuousMulEquiv_compactTorus_of_isFCGroup hG
    have _ : Finite { t : CompactTorus k | t ^ m = 1 } := finite_torsion_compactTorus hm
    let φ : K → { t : CompactTorus k | t ^ m = 1 } := fun a ↦ ⟨eT ⟨a.1, a.2.1⟩, by
      change (eT ⟨a.1, a.2.1⟩) ^ m = 1
      rw [← map_pow, show (⟨a.1, a.2.1⟩ : G0) ^ m = 1 from Subtype.ext a.2.2, map_one]⟩
    exact Finite.of_injective φ fun a₁ a₂ ha ↦
      Subtype.ext (congrArg (Subtype.val : G0 → G) (eT.injective (congrArg Subtype.val ha)))
  let Δ : Subgroup G :=
    { carrier := { g : G | ∃ a ∈ K, ∃ q : Q, g = a * s' q }
      one_mem' := ⟨1, K.one_mem, 1, by simp [hs'1]⟩
      mul_mem' := fun {g₁ g₂} hg₁ hg₂ ↦ by
        obtain ⟨a₁, ha₁, q₁, rfl⟩ := hg₁; obtain ⟨a₂, ha₂, q₂, rfl⟩ := hg₂
        let c' : G := s' q₁ * s' q₂ * (s' (q₁ * q₂))⁻¹
        have hcomm : s' q₁ * a₂ = a₂ * s' q₁ :=
          Subgroup.mem_center_iff.mp (hcent ha₂.1) (s' q₁)
        refine ⟨a₁ * a₂ * c', K.mul_mem (K.mul_mem ha₁ ha₂) ⟨hs'_mem q₁ q₂, hs'_pow q₁ q₂⟩,
          q₁ * q₂, ?_⟩
        rw [mul_assoc a₁, ← mul_assoc (s' q₁) a₂, hcomm]
        dsimp only [c']; simp only [mul_assoc, inv_mul_cancel, mul_one]
      inv_mem' := fun {g} hg ↦ by
        obtain ⟨a, ha, q, rfl⟩ := hg
        let c' : G := s' q⁻¹ * s' q * (s' 1)⁻¹
        have hc'K : c' ∈ K :=
          ⟨by simpa only [c', inv_mul_cancel] using hs'_mem q⁻¹ q,
           by simpa only [c', inv_mul_cancel] using hs'_pow q⁻¹ q⟩
        have hs'_inv : (s' q)⁻¹ = c'⁻¹ * s' q⁻¹ := by
          dsimp only [c']; rw [hs'1, inv_one, mul_one]; group
        have hcomm : s' q⁻¹ * a⁻¹ = a⁻¹ * s' q⁻¹ :=
          Subgroup.mem_center_iff.mp (hcent (G0.inv_mem ha.1)) (s' q⁻¹)
        refine ⟨c'⁻¹ * a⁻¹, K.mul_mem (K.inv_mem hc'K) (K.inv_mem ha), q⁻¹, ?_⟩
        rw [mul_inv_rev, hs'_inv, mul_assoc, hcomm, ← mul_assoc] }
  have hΔ_fin : Finite Δ :=
    Finite.of_surjective (fun p : K × Q ↦ (⟨p.1.1 * s' p.2, p.1.1, p.1.2, p.2, rfl⟩ : Δ))
      fun ⟨_, a, ha, q, hg⟩ ↦ ⟨(⟨a, ha⟩, q), Subtype.ext hg.symm⟩
  have hsup : G0 ⊔ Δ = ⊤ := by
    rw [eq_top_iff]; intro g _
    let q : Q := QuotientGroup.mk g
    have hu : g * (s' q)⁻¹ ∈ G0 := by
      rw [← QuotientGroup.eq_one_iff]
      change QuotientGroup.mk' G0 (g * (s' q)⁻¹) = 1
      rw [map_mul, map_inv, QuotientGroup.coe_mk', hs'mk q, mul_inv_cancel]
    simpa only [inv_mul_cancel_right] using (G0 ⊔ Δ).mul_mem (Subgroup.mem_sup_left hu)
      (Subgroup.mem_sup_right ⟨1, K.one_mem, q, (one_mul _).symm⟩)
  exact ⟨Δ, hΔ_fin, hsup⟩

end FiniteSupplementViaCocycleAveraging

section FCGroupStructureTheorem

/-- The continuous multiplication homomorphism `(u, δ) ↦ (u : G) * (δ : G)` from
`Subgroup.connectedComponentOfOne G × Δ` into a Hausdorff topological FC group `G`. -/
def fcProductMulHom (G : Type*) [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [T2Space G] [Group.IsFCGroup G] (Δ : Subgroup G) :
    (Subgroup.connectedComponentOfOne G × Δ) →ₜ* G where
  toFun p := (p.1 : G) * (p.2 : G)
  map_one' := mul_one 1
  map_mul' p₁ p₂ := by
    have hcomm : (p₁.2 : G) * (p₂.1 : G) = (p₂.1 : G) * (p₁.2 : G) :=
      Subgroup.mem_center_iff.mp
        (connectedComponentOfOne_le_center_of_isFCGroup p₂.1.2) (p₁.2 : G)
    simp only [Prod.fst_mul, Prod.snd_mul, Subgroup.coe_mul, mul_assoc]
    rw [← mul_assoc (p₂.1 : G), ← hcomm, mul_assoc]
  continuous_toFun :=
    (continuous_subtype_val.comp continuous_fst).mul (continuous_subtype_val.comp continuous_snd)

/-- Definitional unfolding of `fcProductMulHom`. -/
theorem fcProductMulHom_def (G : Type*) [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [T2Space G] [Group.IsFCGroup G] (Δ : Subgroup G) :
    ⇑(fcProductMulHom G Δ) =
      fun p : Subgroup.connectedComponentOfOne G × Δ ↦ (p.1 : G) * (p.2 : G) := by rfl

/-- Pointwise evaluation of `fcProductMulHom`. -/
@[simp, grind =]
theorem fcProductMulHom_apply {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [T2Space G] [Group.IsFCGroup G] (Δ : Subgroup G)
    (p : Subgroup.connectedComponentOfOne G × Δ) :
    fcProductMulHom G Δ p = (p.1 : G) * (p.2 : G) := by rfl

/-- Membership characterization for the kernel of `fcProductMulHom`. -/
theorem mem_ker_fcProductMulHom_iff {G : Type*} [Group G] [TopologicalSpace G]
    [IsTopologicalGroup G] [T2Space G] [Group.IsFCGroup G] (Δ : Subgroup G)
    (p : Subgroup.connectedComponentOfOne G × Δ) :
    p ∈ (fcProductMulHom G Δ).toMonoidHom.ker ↔ (p.1 : G) * (p.2 : G) = 1 := by
  change (fcProductMulHom G Δ) p = 1 ↔ _
  rw [fcProductMulHom_apply]

/-- Surjectivity of `fcProductMulHom G Δ` is equivalent to
`Subgroup.connectedComponentOfOne G ⊔ Δ = ⊤`. -/
theorem surjective_fcProductMulHom_iff {G : Type*} [Group G] [TopologicalSpace G]
    [IsTopologicalGroup G] [T2Space G] [Group.IsFCGroup G] (Δ : Subgroup G) :
    Function.Surjective (fcProductMulHom G Δ) ↔
      Subgroup.connectedComponentOfOne G ⊔ Δ = ⊤ := by
  let G0 := Subgroup.connectedComponentOfOne G
  constructor
  · intro hsurj
    rw [eq_top_iff]; intro g _; obtain ⟨⟨u, δ⟩, rfl⟩ := hsurj g
    exact (G0 ⊔ Δ).mul_mem (Subgroup.mem_sup_left u.2) (Subgroup.mem_sup_right δ.2)
  · intro hsup g
    have hg : g ∈ ((G0 ⊔ Δ : Subgroup G) : Set G) := hsup ▸ Subgroup.mem_top g
    rw [Subgroup.normal_mul G0 Δ] at hg
    obtain ⟨u, hu, δ, hδ, hmul_eq⟩ := Set.mem_mul.mp hg
    exact ⟨(⟨u, hu⟩, ⟨δ, hδ⟩), hmul_eq⟩

/-- The kernel of `fcProductMulHom G Δ` lies in the center of
`Subgroup.connectedComponentOfOne G × Δ`. -/
theorem ker_fcProductMulHom_le_center {G : Type*} [Group G] [TopologicalSpace G]
    [IsTopologicalGroup G] [T2Space G] [Group.IsFCGroup G] (Δ : Subgroup G) :
    (fcProductMulHom G Δ).toMonoidHom.ker ≤
      Subgroup.center (Subgroup.connectedComponentOfOne G × Δ) := by
  intro p hp
  rw [mem_ker_fcProductMulHom_iff] at hp
  have hp2 : (p.2 : G) = (p.1 : G)⁻¹ := eq_inv_of_mul_eq_one_right hp
  have hp2_center : (p.2 : G) ∈ Subgroup.center G :=
    hp2 ▸ Subgroup.inv_mem (Subgroup.center G)
      (connectedComponentOfOne_le_center_of_isFCGroup p.1.2)
  rw [Subgroup.mem_center_iff]; intro q; ext
  · exact Subgroup.mem_center_iff.mp
      (connectedComponentOfOne_le_center_of_isFCGroup p.1.2) q.1.1
  · exact Subgroup.mem_center_iff.mp hp2_center q.2.1

/-- When `Δ` is finite, the kernel of `fcProductMulHom G Δ` is finite. -/
theorem finite_ker_fcProductMulHom {G : Type*} [Group G] [TopologicalSpace G]
    [IsTopologicalGroup G] [T2Space G] [Group.IsFCGroup G] (Δ : Subgroup G) [Finite Δ] :
    Finite (fcProductMulHom G Δ).toMonoidHom.ker := by
  let f : (fcProductMulHom G Δ).toMonoidHom.ker → Δ := fun p ↦ p.1.2
  refine Finite.of_injective f fun p₁ p₂ hp ↦ Subtype.ext (Prod.ext (Subtype.ext ?_) hp)
  have h₁ := (mem_ker_fcProductMulHom_iff Δ p₁.1).mp p₁.2
  have h₂ := (mem_ker_fcProductMulHom_iff Δ p₂.1).mp p₂.2
  exact (eq_inv_of_mul_eq_one_left h₁).trans
    ((congrArg Inv.inv (congrArg Subtype.val hp)).trans (eq_inv_of_mul_eq_one_left h₂).symm)

/-- For a compact finite-dimensional smooth real Lie FC group `G`, `G` is topologically
isomorphic to `(G⁰ × Δ) ⧸ N`, where `G⁰ = Subgroup.connectedComponentOfOne G`, `Δ ≤ G` is
finite, `N₀ = G⁰ ⊓ Δ` is finite and normal in both `G⁰` and `Δ`, `N ≤ G⁰ × Δ` is the finite
central diagonal subgroup `{ p | (p.1 : G) * (p.2 : G) = 1 } = {(n, n⁻¹) | n ∈ N₀}`, and the
equivalence is induced by `(u, δ) ↦ (u : G) * (δ : G)`. -/
theorem exists_compact_lie_fc_structure {G : Type*} [Group G] [TopologicalSpace G]
    [IsTopologicalGroup G] (hG : IsFiniteDimRealLieGroup G) [CompactSpace G]
    [Group.IsFCGroup G] :
    ∃ (Δ N₀ : Subgroup G)
      (N : Subgroup (Subgroup.connectedComponentOfOne G × Δ))
      (_ : N.Normal)
      (e : ((Subgroup.connectedComponentOfOne G × Δ) ⧸ N) ≃ₜ* G),
      Finite Δ ∧ Finite N₀ ∧ Finite N ∧
      N₀ ≤ Subgroup.connectedComponentOfOne G ∧ N₀ ≤ Δ ∧
      (N₀.subgroupOf (Subgroup.connectedComponentOfOne G)).Normal ∧
      (N₀.subgroupOf Δ).Normal ∧
      N ≤ Subgroup.center (Subgroup.connectedComponentOfOne G × Δ) ∧
      (N : Set (Subgroup.connectedComponentOfOne G × Δ)) =
        { p | (p.1 : G) * (p.2 : G) = 1 } ∧
      (∀ p, p ∈ N ↔ ∃ n ∈ N₀, (p.1 : G) = n ∧ (p.2 : G) = n⁻¹) ∧
      (∀ u : Subgroup.connectedComponentOfOne G, ∀ δ : Δ,
        e (QuotientGroup.mk (u, δ)) = (u : G) * (δ : G)) := by
  have _ : T2Space G := hG.t2Space
  let G0 := Subgroup.connectedComponentOfOne G
  obtain ⟨Δ, hΔ_fin, hsup⟩ := exists_finite_subgroup_sup_connectedComponentOfOne_eq_top hG
  let N₀ : Subgroup G := G0 ⊓ Δ
  let φ := fcProductMulHom G Δ
  let N : Subgroup (G0 × Δ) := φ.toMonoidHom.ker
  have hφ_surj : Function.Surjective φ := (surjective_fcProductMulHom_iff Δ).mpr hsup
  have _ : CompactSpace G0 := compactSpace_connectedComponentOfOne
  have _ : CompactSpace Δ := Finite.compactSpace
  let e : ((G0 × Δ) ⧸ N) ≃ₜ* G := φ.quotientKerEquivOfSurjective hφ_surj
  have hN₀_fin : Finite N₀ :=
    Finite.of_injective _ (Subgroup.inclusion_injective (inf_le_right : N₀ ≤ Δ))
  have _ : IsMulCommutative G0 := isMulCommutative_connectedComponentOfOne_of_isFCGroup
  have hN₀_norm_G0 : (N₀.subgroupOf G0).Normal := Subgroup.normal_of_isMulCommutative _
  have hN₀_norm_Δ : (N₀.subgroupOf Δ).Normal := ⟨fun n hn δ ↦ by
    change (δ : G) * (n : G) * (δ : G)⁻¹ ∈ N₀
    have hcomm : (δ : G) * (n : G) = (n : G) * (δ : G) :=
      Subgroup.mem_center_iff.mp (connectedComponentOfOne_le_center_of_isFCGroup hn.1) (δ : G)
    rw [hcomm, mul_inv_cancel_right]; exact hn⟩
  have hN_set : (N : Set (G0 × Δ)) = { p | (p.1 : G) * (p.2 : G) = 1 } := by
    ext p; exact mem_ker_fcProductMulHom_iff Δ p
  have hN_diag : ∀ p : G0 × Δ, p ∈ N ↔ ∃ n ∈ N₀, (p.1 : G) = n ∧ (p.2 : G) = n⁻¹ := fun p ↦ by
    rw [show p ∈ N ↔ (p.1 : G) * (p.2 : G) = 1 from mem_ker_fcProductMulHom_iff Δ p]
    refine ⟨fun hp ↦ ?_, fun ⟨n, _, hp₁, hp₂⟩ ↦ by rw [hp₁, hp₂, mul_inv_cancel]⟩
    have hp_inv : (p.2 : G) = (p.1 : G)⁻¹ := eq_inv_of_mul_eq_one_right hp
    have hp₁_Δ : (p.1 : G) ∈ Δ := by simpa only [hp_inv, inv_inv] using Δ.inv_mem p.2.2
    exact ⟨(p.1 : G), ⟨p.1.2, hp₁_Δ⟩, rfl, hp_inv⟩
  refine ⟨Δ, N₀, N, inferInstance, e, hΔ_fin, hN₀_fin, finite_ker_fcProductMulHom Δ, inf_le_left,
    inf_le_right, hN₀_norm_G0, hN₀_norm_Δ, ker_fcProductMulHom_le_center Δ, hN_set, hN_diag,
    fun u δ ↦ φ.quotientKerEquivOfSurjective_apply_mk hφ_surj (u, δ)⟩

/-- Intended-domain witness: `Circle` satisfies `exists_compact_lie_fc_structure`. -/
theorem exists_compact_lie_fc_structure_circle :
    ∃ (Δ N₀ : Subgroup Circle)
      (N : Subgroup (Subgroup.connectedComponentOfOne Circle × Δ)) (_ : N.Normal)
      (e : ((Subgroup.connectedComponentOfOne Circle × Δ) ⧸ N) ≃ₜ* Circle),
      Finite Δ ∧ Finite N₀ ∧
      ∀ u δ, e (QuotientGroup.mk (u, δ)) = (u : Circle) * (δ : Circle) := by
  obtain ⟨Δ, N₀, N, hN_norm, e, hΔ_fin, hN₀_fin, -, -, -, -, -, -, -, -, he⟩ :=
    exists_compact_lie_fc_structure (G := Circle) isFiniteDimRealLieGroup_circle
  exact ⟨Δ, N₀, N, hN_norm, e, hΔ_fin, hN₀_fin, he⟩

/-- Intended-domain non-abelian witness: `Equiv.Perm (Fin 3)` with the discrete topology
satisfies `exists_compact_lie_fc_structure`. -/
theorem exists_compact_lie_fc_structure_perm_three :
    let _ : TopologicalSpace (Equiv.Perm (Fin 3)) := ⊥
    let _ : DiscreteTopology (Equiv.Perm (Fin 3)) := ⟨rfl⟩
    ∃ (Δ N₀ : Subgroup (Equiv.Perm (Fin 3)))
      (N : Subgroup (Subgroup.connectedComponentOfOne (Equiv.Perm (Fin 3)) × Δ)) (_ : N.Normal)
      (e : ((Subgroup.connectedComponentOfOne (Equiv.Perm (Fin 3)) × Δ) ⧸ N) ≃ₜ*
        Equiv.Perm (Fin 3)),
      Finite Δ ∧ Finite N₀ ∧ ∀ u δ,
        e (QuotientGroup.mk (u, δ)) = (u : Equiv.Perm (Fin 3)) * (δ : Equiv.Perm (Fin 3)) := by
  let _ : TopologicalSpace (Equiv.Perm (Fin 3)) := ⊥
  have _ : DiscreteTopology (Equiv.Perm (Fin 3)) := ⟨rfl⟩
  have hPerm := isFiniteDimRealLieGroup_of_discreteTopology (Equiv.Perm (Fin 3))
  have _ := hPerm.isTopologicalGroup
  obtain ⟨Δ, N₀, N, hN_norm, e, hΔ_fin, hN₀_fin, -, -, -, -, -, -, -, -, he⟩ :=
    exists_compact_lie_fc_structure (G := Equiv.Perm (Fin 3)) hPerm
  exact ⟨Δ, N₀, N, hN_norm, e, hΔ_fin, hN₀_fin, he⟩

end FCGroupStructureTheorem

section NormalizerOfMaximalTorusInSU

private def swapSpecialUnitaryMat {n : ℕ} (hn : 2 ≤ n) : Matrix (Fin n) (Fin n) ℂ :=
  let i0 : Fin n := ⟨0, by omega⟩
  let i1 : Fin n := ⟨1, by omega⟩
  let sgn : Fin n → ℂ := fun i ↦ if i = i0 then -1 else 1
  Matrix.diagonal sgn * (Equiv.swap i0 i1).permMatrix ℂ

private lemma swapSpecialUnitaryMat_apply {n : ℕ} (hn : 2 ≤ n) (i j : Fin n) :
    swapSpecialUnitaryMat hn i j =
      if Equiv.swap (⟨0, by omega⟩ : Fin n) ⟨1, by omega⟩ i = j then
        (if i = ⟨0, by omega⟩ then (-1 : ℂ) else 1)
      else 0 := by
  dsimp only [swapSpecialUnitaryMat]
  rw [Matrix.diagonal_mul]
  simp only [Equiv.Perm.permMatrix, PEquiv.toMatrix_apply, Equiv.toPEquiv_apply,
    Option.mem_def, Option.some.injEq, eq_comm]
  split_ifs <;> simp

private lemma swapSpecialUnitaryMat_mem {n : ℕ} (hn : 2 ≤ n) :
    swapSpecialUnitaryMat hn ∈ Matrix.specialUnitaryGroup (Fin n) ℂ := by
  let i0 : Fin n := ⟨0, by omega⟩
  let i1 : Fin n := ⟨1, by omega⟩
  let σ : Equiv.Perm (Fin n) := Equiv.swap i0 i1
  let sgn : Fin n → ℂ := fun i ↦ if i = i0 then -1 else 1
  have hdiag_unit : Matrix.diagonal sgn ∈ Matrix.unitaryGroup (Fin n) ℂ :=
    Matrix.diagonal_mem_unitary.mpr (Pi.mem_unitary_iff.mpr fun i ↦ by
      by_cases hi0 : i = i0 <;> simp [sgn, hi0, Unitary.mem_iff])
  have hperm_unit : σ.permMatrix ℂ ∈ Matrix.unitaryGroup (Fin n) ℂ := by
    rw [Matrix.mem_unitaryGroup_iff, Matrix.star_eq_conjTranspose, Matrix.conjTranspose_permMatrix,
      ← Matrix.permMatrix_mul, inv_mul_cancel, Matrix.permMatrix_one]
  have hunit : swapSpecialUnitaryMat hn ∈ Matrix.unitaryGroup (Fin n) ℂ :=
    Submonoid.mul_mem _ hdiag_unit hperm_unit
  have hdet_sgn : (Matrix.diagonal sgn).det = -1 := by
    rw [Matrix.det_diagonal]
    have h1 : ∏ i : Fin n, sgn i = sgn i0 * ∏ i ∈ Finset.univ.erase i0, sgn i :=
      (Finset.mul_prod_erase Finset.univ sgn (Finset.mem_univ i0)).symm
    have h2 : ∏ i ∈ Finset.univ.erase i0, sgn i = 1 :=
      Finset.prod_eq_one fun i hi ↦ by simp [sgn, (Finset.mem_erase.mp hi).1]
    rw [h1, h2, mul_one]
    simp [sgn]
  have hdet_perm : (σ.permMatrix ℂ).det = -1 := by
    have hi01 : i0 ≠ i1 := by simp [i0, i1, Fin.ext_iff]
    rw [Matrix.det_permutation, Equiv.Perm.sign_swap hi01]
    simp
  rw [Matrix.mem_specialUnitaryGroup_iff]
  refine ⟨hunit, ?_⟩
  change (Matrix.diagonal sgn * σ.permMatrix ℂ).det = 1
  rw [Matrix.det_mul, hdet_sgn, hdet_perm, neg_one_mul, neg_neg]

private noncomputable def swapSpecialUnitary {n : ℕ} (hn : 2 ≤ n) :
    Matrix.specialUnitaryGroup (Fin n) ℂ :=
  ⟨swapSpecialUnitaryMat hn, swapSpecialUnitaryMat_mem hn⟩

private lemma swapSpecialUnitary_mem_normalizer {n : ℕ} (hn : 2 ≤ n) :
    swapSpecialUnitary hn ∈
      Subgroup.normalizer
        (Matrix.specialUnitaryMaximalTorus n : Set (Matrix.specialUnitaryGroup (Fin n) ℂ)) := by
  let i0 : Fin n := ⟨0, by omega⟩
  let i1 : Fin n := ⟨1, by omega⟩
  let σ : Equiv.Perm (Fin n) := Equiv.swap i0 i1
  let w₀ := swapSpecialUnitary hn
  have hconj : ∀ (H : Matrix (Fin n) (Fin n) ℂ), H.IsDiag →
      ((w₀ : Matrix (Fin n) (Fin n) ℂ) * H *
        ((w₀⁻¹ : Matrix.specialUnitaryGroup (Fin n) ℂ) : Matrix (Fin n) (Fin n) ℂ)).IsDiag :=
    fun H hH i j hij ↦ by
      have hwinv : ((w₀⁻¹ : Matrix.specialUnitaryGroup (Fin n) ℂ) : Matrix (Fin n) (Fin n) ℂ) =
          (w₀ : Matrix (Fin n) (Fin n) ℂ)ᴴ := rfl
      dsimp only
      rw [hwinv, Matrix.mul_apply]
      refine Finset.sum_eq_zero fun k _ ↦ ?_
      rw [Matrix.mul_apply, Finset.sum_eq_single (σ i)]
      · rw [Matrix.conjTranspose_apply]
        change (swapSpecialUnitaryMat hn i (σ i) * H (σ i) k) *
          star (swapSpecialUnitaryMat hn j k) = 0
        by_cases hkj : σ j = k
        · subst hkj
          rw [hH (σ.injective.ne hij), mul_zero, zero_mul]
        · simp [swapSpecialUnitaryMat_apply, σ, i0, i1, hkj]
      · intro l _ hli
        change swapSpecialUnitaryMat hn i l * H l k = 0
        simp [swapSpecialUnitaryMat_apply, σ, i0, i1, hli.symm]
      · intro hmem
        exact absurd (Finset.mem_univ (σ i)) hmem
  have hconj_inv : ∀ (H : Matrix (Fin n) (Fin n) ℂ), H.IsDiag →
      (((w₀⁻¹ : Matrix.specialUnitaryGroup (Fin n) ℂ) : Matrix (Fin n) (Fin n) ℂ) * H *
        (w₀ : Matrix (Fin n) (Fin n) ℂ)).IsDiag := fun H hH i j hij ↦ by
    have hwinv : ((w₀⁻¹ : Matrix.specialUnitaryGroup (Fin n) ℂ) : Matrix (Fin n) (Fin n) ℂ) =
        (w₀ : Matrix (Fin n) (Fin n) ℂ)ᴴ := rfl
    dsimp only
    rw [hwinv, Matrix.mul_apply]
    refine Finset.sum_eq_zero fun k _ ↦ ?_
    rw [Matrix.mul_apply, Finset.sum_eq_single (σ i)]
    · change (star (swapSpecialUnitaryMat hn (σ i) i) * H (σ i) k) *
        swapSpecialUnitaryMat hn k j = 0
      by_cases hkj : σ k = j
      · have hne : σ i ≠ k := fun heq ↦ hij (by rw [← hkj, ← heq]; simp [σ])
        rw [hH hne, mul_zero, zero_mul]
      · simp [swapSpecialUnitaryMat_apply, σ, i0, i1, hkj]
    · intro l _ hli
      rw [Matrix.conjTranspose_apply]
      change star (swapSpecialUnitaryMat hn l i) * H l k = 0
      have hl : σ l ≠ i := fun heq ↦ hli (by rw [← heq]; simp [σ])
      simp [swapSpecialUnitaryMat_apply, σ, i0, i1, hl]
    · intro hmem
      exact absurd (Finset.mem_univ (σ i)) hmem
  rw [Subgroup.mem_normalizer_iff]
  intro h
  constructor
  · intro hh
    rw [Matrix.mem_specialUnitaryMaximalTorus_iff] at hh ⊢
    exact hconj (h : Matrix (Fin n) (Fin n) ℂ) hh
  · intro hh
    rw [Matrix.mem_specialUnitaryMaximalTorus_iff] at hh ⊢
    have heq : (h : Matrix (Fin n) (Fin n) ℂ) =
        ((w₀⁻¹ : Matrix.specialUnitaryGroup (Fin n) ℂ) : Matrix (Fin n) (Fin n) ℂ) *
          ((w₀ * h * w₀⁻¹ : Matrix.specialUnitaryGroup (Fin n) ℂ) : Matrix (Fin n) (Fin n) ℂ) *
          (w₀ : Matrix (Fin n) (Fin n) ℂ) := by
      have hgroup : h = w₀⁻¹ * (w₀ * h * w₀⁻¹) * w₀ := by group
      exact congrArg Subtype.val hgroup
    rw [heq]
    exact hconj_inv _ hh

/-- Disproof of the Section 4 example (`arXiv:2410.12282`, line 371): for every `2 ≤ n`, the
normalizer `N_{SU(n)}(T)` of the diagonal maximal torus in `SU(n)` is **not** an FC group. -/
theorem not_isFCGroup_normalizer_specialUnitaryMaximalTorus {n : ℕ} (hn : 2 ≤ n) :
    ¬ Group.IsFCGroup
      (Subgroup.normalizer
        (Matrix.specialUnitaryMaximalTorus n : Set (Matrix.specialUnitaryGroup (Fin n) ℂ))) := by
  intro hfc
  let T := Matrix.specialUnitaryMaximalTorus n
  let N := Subgroup.normalizer (T : Set (Matrix.specialUnitaryGroup (Fin n) ℂ))
  let i0 : Fin n := ⟨0, by omega⟩
  let i1 : Fin n := ⟨1, by omega⟩
  have hi01 : i0 ≠ i1 := by simp [i0, i1, Fin.ext_iff]
  let w₀ := swapSpecialUnitary hn
  let w : N := ⟨w₀, swapSpecialUnitary_mem_normalizer hn⟩
  have hw₀_01 : (w₀ : Matrix (Fin n) (Fin n) ℂ) i0 i1 = -1 := by
    change swapSpecialUnitaryMat hn i0 i1 = -1
    simp [swapSpecialUnitaryMat_apply, i0, i1]
  let dθ : ℝ → Fin n → Circle := fun θ i ↦
    if i = i0 then Circle.exp θ else if i = i1 then Circle.exp (-θ) else 1
  have hprod : ∀ θ : ℝ, ∏ i : Fin n, dθ θ i = 1 := fun θ ↦ by
    have h1 : ∏ i : Fin n, dθ θ i = dθ θ i0 * ∏ i ∈ Finset.univ.erase i0, dθ θ i :=
      (Finset.mul_prod_erase Finset.univ (dθ θ) (Finset.mem_univ i0)).symm
    have hi1_er : i1 ∈ Finset.univ.erase i0 := Finset.mem_erase.mpr ⟨hi01.symm, Finset.mem_univ i1⟩
    have h2 : ∏ i ∈ Finset.univ.erase i0, dθ θ i =
        dθ θ i1 * ∏ i ∈ (Finset.univ.erase i0).erase i1, dθ θ i :=
      (Finset.mul_prod_erase (Finset.univ.erase i0) (dθ θ) hi1_er).symm
    have h3 : ∏ i ∈ (Finset.univ.erase i0).erase i1, dθ θ i = 1 :=
      Finset.prod_eq_one fun i hi ↦ by
        have hi1' : i ≠ i1 := (Finset.mem_erase.mp hi).1
        have hi0' : i ≠ i0 := (Finset.mem_erase.mp (Finset.mem_erase.mp hi).2).1
        simp [dθ, hi0', hi1']
    rw [h1, h2, h3, mul_one]
    simp [dθ, hi01.symm]
  let t : ℝ → Matrix.specialUnitaryGroup (Fin n) ℂ := fun θ ↦
    ⟨(TauCeti.unitaryTorusHom (Fin n) (dθ θ) : Matrix (Fin n) (Fin n) ℂ), by
      rw [Matrix.mem_specialUnitaryGroup_iff]
      refine ⟨(TauCeti.unitaryTorusHom (Fin n) (dθ θ)).2, ?_⟩
      simp only [TauCeti.coe_unitaryTorusHom, Matrix.det_diagonal]
      have hdet := congrArg Circle.coeHom (hprod θ)
      rw [map_prod, map_one] at hdet
      exact hdet⟩
  have ht_mem : ∀ θ : ℝ, t θ ∈ T := fun θ ↦
    Matrix.mem_specialUnitaryMaximalTorus_iff.mpr (by
      simp only [t, TauCeti.coe_unitaryTorusHom]
      exact Matrix.isDiag_diagonal _)
  let tN : ℝ → N := fun θ ↦ ⟨t θ, Subgroup.le_normalizer (ht_mem θ)⟩
  let f : ℝ → N := fun θ ↦ tN θ * w * (tN θ)⁻¹
  have hf_sub : f '' Set.Ioo (0 : ℝ) (Real.pi / 2) ⊆ conjugatesOf w := by
    rintro _ ⟨θ, -, rfl⟩
    exact isConj_iff.mpr ⟨tN θ, rfl⟩
  have hf_entry : ∀ θ : ℝ,
      ((f θ : Matrix.specialUnitaryGroup (Fin n) ℂ) : Matrix (Fin n) (Fin n) ℂ) i0 i1 =
        -Complex.exp (2 * (θ : ℂ) * Complex.I) := fun θ ↦ by
    have hmul_one : t θ * t (-θ) = 1 := Subtype.ext (by
      change (t θ : Matrix (Fin n) (Fin n) ℂ) * (t (-θ) : Matrix (Fin n) (Fin n) ℂ) = 1
      simp only [t, TauCeti.coe_unitaryTorusHom, Matrix.diagonal_mul_diagonal]
      rw [← Matrix.diagonal_one]
      congr 1
      ext i
      by_cases h0 : i = i0
      · subst h0; simp [dθ]
      · by_cases h1 : i = i1
        · subst h1; simp [dθ, hi01.symm]
        · simp [dθ, h0, h1])
    have hinv_mat : ((t θ)⁻¹ : Matrix.specialUnitaryGroup (Fin n) ℂ) = t (-θ) :=
      inv_eq_of_mul_eq_one_right hmul_one
    have hmul :
        ((f θ : Matrix.specialUnitaryGroup (Fin n) ℂ) : Matrix (Fin n) (Fin n) ℂ) =
          (t θ : Matrix (Fin n) (Fin n) ℂ) * (w₀ : Matrix (Fin n) (Fin n) ℂ) *
            (t (-θ) : Matrix (Fin n) (Fin n) ℂ) := by
      change (t θ * w₀ * (t θ)⁻¹ : Matrix.specialUnitaryGroup (Fin n) ℂ).1 = _
      rw [hinv_mat]
      rfl
    rw [hmul]
    simp only [t, TauCeti.coe_unitaryTorusHom, Matrix.diagonal_mul, Matrix.mul_diagonal, hw₀_01,
      dθ, hi01.symm, ↓reduceIte, neg_neg, Circle.coe_exp]
    rw [mul_neg_one, neg_mul, ← Complex.exp_add]
    congr 2
    ring
  have hf_inj : Set.InjOn f (Set.Ioo (0 : ℝ) (Real.pi / 2)) := by
    intro θ₁ h₁ θ₂ h₂ hEq
    have hmat := congrFun (congrFun (congrArg (fun x : N ↦ (x.1 : Matrix (Fin n) (Fin n) ℂ)) hEq)
      i0) i1
    rw [hf_entry θ₁, hf_entry θ₂, neg_inj] at hmat
    have hcos : Real.cos (2 * θ₁) = Real.cos (2 * θ₂) := by
      have hre := congrArg Complex.re hmat
      simpa only [show (2 : ℂ) * (θ₁ : ℂ) * Complex.I = ((2 * θ₁ : ℝ) : ℂ) * Complex.I by
        push_cast; ring, show (2 : ℂ) * (θ₂ : ℂ) * Complex.I = ((2 * θ₂ : ℝ) : ℂ) * Complex.I by
        push_cast; ring, Complex.exp_ofReal_mul_I_re] using hre
    have h2eq : 2 * θ₁ = 2 * θ₂ := Real.strictAntiOn_cos.injOn
      ⟨by linarith [h₁.1], by linarith [h₁.2]⟩ ⟨by linarith [h₂.1], by linarith [h₂.2]⟩ hcos
    linarith
  have hinf_img : (f '' Set.Ioo (0 : ℝ) (Real.pi / 2)).Infinite :=
    (Set.Ioo_infinite (by positivity : (0 : ℝ) < Real.pi / 2)).image hf_inj
  exact hinf_img ((Group.isFCGroup_iff.mp hfc w).subset hf_sub)

/-- For every `n : ℕ`, the normalizer `N_{SU(n)}(T)` is closed in `SU(n)`. -/
theorem isClosed_normalizer_specialUnitaryMaximalTorus (n : ℕ) :
    IsClosed
      (Subgroup.normalizer
        (Matrix.specialUnitaryMaximalTorus n : Set (Matrix.specialUnitaryGroup (Fin n) ℂ)) :
        Set (Matrix.specialUnitaryGroup (Fin n) ℂ)) := by
  have hT_cl : IsClosed
      (Matrix.specialUnitaryMaximalTorus n : Set (Matrix.specialUnitaryGroup (Fin n) ℂ)) := by
    have heq :
        (Matrix.specialUnitaryMaximalTorus n : Set (Matrix.specialUnitaryGroup (Fin n) ℂ)) =
          ⋂ (i : Fin n) (j : Fin n) (_ : i ≠ j),
            {U : Matrix.specialUnitaryGroup (Fin n) ℂ |
              (U : Matrix (Fin n) (Fin n) ℂ) i j = 0} := by
      ext U
      simp only [SetLike.mem_coe, Matrix.mem_specialUnitaryMaximalTorus_iff, Matrix.IsDiag,
        Set.mem_iInter, Set.mem_ofPred_eq]
      rfl
    rw [heq]
    refine isClosed_iInter fun i ↦ isClosed_iInter fun j ↦ isClosed_iInter fun _ ↦
      isClosed_eq ?_ continuous_const
    exact (continuous_apply j).comp ((continuous_apply i).comp continuous_subtype_val)
  have hN_eq :
      (Subgroup.normalizer
        (Matrix.specialUnitaryMaximalTorus n : Set (Matrix.specialUnitaryGroup (Fin n) ℂ)) :
        Set (Matrix.specialUnitaryGroup (Fin n) ℂ)) =
      (⋂ h : Matrix.specialUnitaryMaximalTorus n,
        {g : Matrix.specialUnitaryGroup (Fin n) ℂ |
          g * h.1 * g⁻¹ ∈ Matrix.specialUnitaryMaximalTorus n}) ∩
      (⋂ h : Matrix.specialUnitaryMaximalTorus n,
        {g : Matrix.specialUnitaryGroup (Fin n) ℂ |
          g⁻¹ * h.1 * g ∈ Matrix.specialUnitaryMaximalTorus n}) := by
    ext g
    simp only [SetLike.mem_coe, Subgroup.mem_normalizer_iff, Set.mem_inter_iff, Set.mem_iInter,
      Set.mem_ofPred_eq]
    refine ⟨fun hg ↦ ⟨fun h ↦ (hg h.1).mp h.2, fun h ↦ (hg (g⁻¹ * h.1 * g)).mpr ?_⟩,
      fun ⟨h1, h2⟩ h ↦ ⟨fun hh ↦ h1 ⟨h, hh⟩, fun hg ↦ ?_⟩⟩
    · simp [mul_assoc, h.2]
    · simpa [mul_assoc] using h2 ⟨g * h * g⁻¹, hg⟩
  rw [hN_eq]
  refine (isClosed_iInter fun h ↦ hT_cl.preimage ?_).inter
    (isClosed_iInter fun h ↦ hT_cl.preimage ?_)
  · exact (continuous_id.mul continuous_const).mul continuous_inv
  · exact (continuous_inv.mul continuous_const).mul continuous_id

private lemma isDiag_of_comm_diag_i_neg_i {U : Matrix.specialUnitaryGroup (Fin 2) ℂ}
    (hcomm : (U : Matrix (Fin 2) (Fin 2) ℂ) * Matrix.diagonal ![Complex.I, -Complex.I] =
      Matrix.diagonal ![Complex.I, -Complex.I] * (U : Matrix (Fin 2) (Fin 2) ℂ)) :
    U ∈ Matrix.specialUnitaryMaximalTorus 2 := by
  rw [Matrix.mem_specialUnitaryMaximalTorus_iff]
  intro i j hij
  fin_cases i <;> fin_cases j
  · exact absurd rfl hij
  · have h01 := congrFun (congrFun hcomm 0) 1
    simp only [Matrix.mul_diagonal, Matrix.diagonal_mul, Matrix.cons_val_zero,
      Matrix.cons_val_one, Matrix.cons_val_fin_one] at h01
    have h2I : (2 : ℂ) * Complex.I * (U : Matrix (Fin 2) (Fin 2) ℂ) 0 1 = 0 := by
      linear_combination -h01
    exact (mul_eq_zero.mp h2I).resolve_left (mul_ne_zero two_ne_zero Complex.I_ne_zero)
  · have h10 := congrFun (congrFun hcomm 1) 0
    simp only [Matrix.mul_diagonal, Matrix.diagonal_mul, Matrix.cons_val_zero,
      Matrix.cons_val_one, Matrix.cons_val_fin_one] at h10
    have h2I : (2 : ℂ) * Complex.I * (U : Matrix (Fin 2) (Fin 2) ℂ) 1 0 = 0 := by
      linear_combination h10
    exact (mul_eq_zero.mp h2I).resolve_left (mul_ne_zero two_ne_zero Complex.I_ne_zero)
  · exact absurd rfl hij

/-- The diagonal maximal torus `T₂ ≤ N_{SU(2)}(T₂)` is an open commutative subgroup of finite
index (`≃ₜ* Circle`), making `N_{SU(2)}(T₂)` a compact Hausdorff finite-dimensional smooth real Lie
group. -/
theorem isFiniteDimRealLieGroup_normalizer_specialUnitaryMaximalTorus_two :
    let N := Subgroup.normalizer
      (Matrix.specialUnitaryMaximalTorus 2 : Set (Matrix.specialUnitaryGroup (Fin 2) ℂ))
    CompactSpace N ∧ T2Space N ∧ IsFiniteDimRealLieGroup N ∧
      ∃ Tsub : Subgroup N,
        IsOpen (Tsub : Set N) ∧ Tsub.FiniteIndex ∧ ∀ x ∈ Tsub, ∀ y ∈ Tsub, x * y = y * x := by
  let N := Subgroup.normalizer
    (Matrix.specialUnitaryMaximalTorus 2 : Set (Matrix.specialUnitaryGroup (Fin 2) ℂ))
  let Tsub : Subgroup N := (Matrix.specialUnitaryMaximalTorus 2).subgroupOf N
  have hN_cl : IsClosed (N : Set (Matrix.specialUnitaryGroup (Fin 2) ℂ)) :=
    isClosed_normalizer_specialUnitaryMaximalTorus 2
  have _ : CompactSpace N := isCompact_iff_compactSpace.mp hN_cl.isCompact
  have _ : T2Space N := inferInstance
  let d₀Mat : Matrix (Fin 2) (Fin 2) ℂ := Matrix.diagonal ![Complex.I, -Complex.I]
  have hd₀_mem : d₀Mat ∈ Matrix.specialUnitaryGroup (Fin 2) ℂ := by
    rw [Matrix.mem_specialUnitaryGroup_iff]
    refine ⟨Matrix.diagonal_mem_unitary.mpr (Pi.mem_unitary_iff.mpr fun i ↦ ?_),
      by simp [d₀Mat, Matrix.det_diagonal, Fin.prod_univ_two]⟩
    fin_cases i <;> simp [Unitary.mem_iff]
  let d₀ : Matrix.specialUnitaryGroup (Fin 2) ℂ := ⟨d₀Mat, hd₀_mem⟩
  have hd₀_T : d₀ ∈ Matrix.specialUnitaryMaximalTorus 2 :=
    Matrix.mem_specialUnitaryMaximalTorus_iff.mpr (Matrix.isDiag_diagonal _)
  let w₀ := swapSpecialUnitary (n := 2) (by decide)
  let w : N := ⟨w₀, swapSpecialUnitary_mem_normalizer (by decide)⟩
  have hT_finIdx : Tsub.FiniteIndex := by
    have hcov : ∀ g : N,
        (QuotientGroup.mk g : N ⧸ Tsub) = 1 ∨
          (QuotientGroup.mk g : N ⧸ Tsub) = QuotientGroup.mk w := fun g ↦ by
      let h : Matrix.specialUnitaryGroup (Fin 2) ℂ := g.1 * d₀ * g.1⁻¹
      have hh_T : h ∈ Matrix.specialUnitaryMaximalTorus 2 :=
        (Subgroup.mem_normalizer_iff.mp g.2 d₀).mp hd₀_T
      have hh_diag : (h : Matrix (Fin 2) (Fin 2) ℂ).IsDiag :=
        Matrix.mem_specialUnitaryMaximalTorus_iff.mp hh_T
      have hh_sq : (h : Matrix (Fin 2) (Fin 2) ℂ) * (h : Matrix (Fin 2) (Fin 2) ℂ) = -1 := by
        have hd_sq : d₀Mat * d₀Mat = -1 := by
          ext i j; fin_cases i <;> fin_cases j <;> simp [d₀Mat]
        change (g.1.1 * d₀Mat * g.1⁻¹.1) * (g.1.1 * d₀Mat * g.1⁻¹.1) = -1
        have hinv : g.1⁻¹.1 * g.1.1 = (1 : Matrix (Fin 2) (Fin 2) ℂ) :=
          congrArg Subtype.val (inv_mul_cancel g.1)
        have hmul : g.1.1 * g.1⁻¹.1 = (1 : Matrix (Fin 2) (Fin 2) ℂ) :=
          congrArg Subtype.val (mul_inv_cancel g.1)
        calc (g.1.1 * d₀Mat * g.1⁻¹.1) * (g.1.1 * d₀Mat * g.1⁻¹.1)
            = g.1.1 * d₀Mat * ((g.1⁻¹.1 * g.1.1) * d₀Mat * g.1⁻¹.1) := by
                simp only [mul_assoc]
          _ = g.1.1 * (d₀Mat * d₀Mat) * g.1⁻¹.1 := by
                rw [hinv, one_mul]; simp only [mul_assoc]
          _ = g.1.1 * (-1) * g.1⁻¹.1 := by rw [hd_sq]
          _ = -(g.1.1 * g.1⁻¹.1) := by simp
          _ = -1 := by rw [hmul]
      have h00_sq : ((h : Matrix (Fin 2) (Fin 2) ℂ) 0 0) ^ 2 = -1 := by
        have hs := congrFun (congrFun hh_sq 0) 0
        rw [Matrix.mul_apply, Fin.sum_univ_two, hh_diag (by decide : (0 : Fin 2) ≠ 1)] at hs
        simpa [sq] using hs
      have hdet_h :
          (h : Matrix (Fin 2) (Fin 2) ℂ) 0 0 * (h : Matrix (Fin 2) (Fin 2) ℂ) 1 1 = 1 := by
        have hd := (Matrix.mem_specialUnitaryGroup_iff.mp h.2).2
        have h01 : (h : Matrix (Fin 2) (Fin 2) ℂ) 0 1 = 0 := hh_diag (by decide : (0 : Fin 2) ≠ 1)
        rw [Matrix.det_fin_two, h01, zero_mul, sub_zero] at hd
        exact hd
      have h00_cases : (h : Matrix (Fin 2) (Fin 2) ℂ) 0 0 = Complex.I ∨
          (h : Matrix (Fin 2) (Fin 2) ℂ) 0 0 = -Complex.I := by
        have hfac : ((h : Matrix (Fin 2) (Fin 2) ℂ) 0 0 - Complex.I) *
            ((h : Matrix (Fin 2) (Fin 2) ℂ) 0 0 + Complex.I) = 0 := by
          linear_combination h00_sq - Complex.I_sq
        rcases mul_eq_zero.mp hfac with hm | hp
        · exact Or.inl (sub_eq_zero.mp hm)
        · exact Or.inr (eq_neg_of_add_eq_zero_left hp)
      rcases h00_cases with hI | hnI
      · left
        have h11 : (h : Matrix (Fin 2) (Fin 2) ℂ) 1 1 = -Complex.I := by
          rw [hI] at hdet_h
          calc (h : Matrix (Fin 2) (Fin 2) ℂ) 1 1
              = (-Complex.I * Complex.I) * (h : Matrix (Fin 2) (Fin 2) ℂ) 1 1 := by simp
            _ = -Complex.I * (Complex.I * (h : Matrix (Fin 2) (Fin 2) ℂ) 1 1) := by ring
            _ = -Complex.I := by rw [hdet_h, mul_one]
        have hh_eq : h = d₀ := Subtype.ext (by
          ext i j
          fin_cases i <;> fin_cases j
          · exact hI
          · exact hh_diag (by decide)
          · exact hh_diag (by decide)
          · exact h11)
        have hg_comm : (g.1 : Matrix (Fin 2) (Fin 2) ℂ) * d₀Mat =
            d₀Mat * (g.1 : Matrix (Fin 2) (Fin 2) ℂ) := by
          have hg1 : h * g.1 = d₀ * g.1 := by rw [hh_eq]
          have hg2 : g.1 * d₀ = h * g.1 := by simp [h, mul_assoc]
          exact congrArg Subtype.val (hg2.trans hg1)
        rw [QuotientGroup.eq_one_iff]
        exact isDiag_of_comm_diag_i_neg_i hg_comm
      · right
        have h11 : (h : Matrix (Fin 2) (Fin 2) ℂ) 1 1 = Complex.I := by
          rw [hnI] at hdet_h
          calc (h : Matrix (Fin 2) (Fin 2) ℂ) 1 1
              = (Complex.I * (-Complex.I)) * (h : Matrix (Fin 2) (Fin 2) ℂ) 1 1 := by simp
            _ = Complex.I * (-Complex.I * (h : Matrix (Fin 2) (Fin 2) ℂ) 1 1) := by ring
            _ = Complex.I := by rw [hdet_h, mul_one]
        have hw_mat : (w₀ : Matrix (Fin 2) (Fin 2) ℂ) = !![0, -1; 1, 0] := by
          ext i j
          change swapSpecialUnitaryMat (by decide) i j = _
          fin_cases i <;> fin_cases j <;> simp [swapSpecialUnitaryMat_apply]
        have hwinv_mat : ((w₀⁻¹ : Matrix.specialUnitaryGroup (Fin 2) ℂ) :
            Matrix (Fin 2) (Fin 2) ℂ) = !![0, 1; -1, 0] := by
          change (w₀ : Matrix (Fin 2) (Fin 2) ℂ)ᴴ = !![0, 1; -1, 0]
          rw [hw_mat]
          ext i j; fin_cases i <;> fin_cases j <;> simp
        have hh_mat : (h : Matrix (Fin 2) (Fin 2) ℂ) = !![-Complex.I, 0; 0, Complex.I] := by
          ext i j
          fin_cases i <;> fin_cases j
          · exact hnI
          · exact hh_diag (by decide)
          · exact hh_diag (by decide)
          · exact h11
        have hconj_eq : w₀⁻¹ * h * w₀ = d₀ := Subtype.ext (by
          change ((w₀⁻¹ : Matrix.specialUnitaryGroup (Fin 2) ℂ) : Matrix (Fin 2) (Fin 2) ℂ) *
            (h : Matrix (Fin 2) (Fin 2) ℂ) * (w₀ : Matrix (Fin 2) (Fin 2) ℂ) = d₀Mat
          rw [hw_mat, hwinv_mat, hh_mat]
          ext i j; fin_cases i <;> fin_cases j <;>
            simp [Matrix.mul_apply, Fin.sum_univ_two, d₀Mat])
        have hwg_comm : ((w⁻¹ * g).1 : Matrix (Fin 2) (Fin 2) ℂ) * d₀Mat =
            d₀Mat * ((w⁻¹ * g).1 : Matrix (Fin 2) (Fin 2) ℂ) := by
          have hw1 : (w₀⁻¹ * g.1) * d₀ = d₀ * (w₀⁻¹ * g.1) := by
            calc (w₀⁻¹ * g.1) * d₀ = w₀⁻¹ * (g.1 * d₀ * g.1⁻¹) * g.1 := by group
              _ = (w₀⁻¹ * h * w₀) * (w₀⁻¹ * g.1) := by simp [h, mul_assoc]
              _ = d₀ * (w₀⁻¹ * g.1) := by rw [hconj_eq]
          exact congrArg Subtype.val hw1
        exact ((QuotientGroup.eq (s := Tsub) (a := w) (b := g)).mpr
          (isDiag_of_comm_diag_i_neg_i hwg_comm)).symm
    have hfinQ : Finite (N ⧸ Tsub) := by
      have huniv : (Set.univ : Set (N ⧸ Tsub)) ⊆ ({1, QuotientGroup.mk w} : Set (N ⧸ Tsub)) := by
        intro q _
        obtain ⟨g, rfl⟩ := QuotientGroup.mk_surjective q
        exact hcov g
      exact Set.finite_univ_iff.mp (((Set.finite_singleton 1).union
        (Set.finite_singleton (QuotientGroup.mk w))).subset huniv)
    exact Tsub.finiteIndex_of_finite_quotient
  have hT_cl : IsClosed (Tsub : Set N) := by
    have heq : (Tsub : Set N) =
        {g : N | (g.1 : Matrix (Fin 2) (Fin 2) ℂ) 0 1 = 0} ∩
          {g : N | (g.1 : Matrix (Fin 2) (Fin 2) ℂ) 1 0 = 0} := by
      ext g
      simp only [Tsub, SetLike.mem_coe, Subgroup.mem_subgroupOf,
        Matrix.mem_specialUnitaryMaximalTorus_iff, Matrix.IsDiag, Set.mem_inter_iff,
        Set.mem_ofPred_eq]
      constructor
      · intro hd; exact ⟨hd (by decide), hd (by decide)⟩
      · rintro ⟨h01, h10⟩ i j hij
        fin_cases i <;> fin_cases j <;> simp_all
    rw [heq]
    have hval_cont : Continuous fun g : N ↦ (g.1 : Matrix (Fin 2) (Fin 2) ℂ) :=
      (continuous_subtype_val :
        Continuous fun U : Matrix.specialUnitaryGroup (Fin 2) ℂ ↦
          (U : Matrix (Fin 2) (Fin 2) ℂ)).comp continuous_subtype_val
    refine (isClosed_eq ?_ continuous_const).inter (isClosed_eq ?_ continuous_const)
    · exact (continuous_apply 1).comp ((continuous_apply 0).comp hval_cont)
    · exact (continuous_apply 0).comp ((continuous_apply 1).comp hval_cont)
  have hT_open : IsOpen (Tsub : Set N) := Tsub.isOpen_of_isClosed_of_finiteIndex hT_cl
  let ιC : Circle →* Tsub :=
    { toFun := fun z ↦
        ⟨⟨⟨(TauCeti.unitaryTorusHom (Fin 2) ![z, z⁻¹] : Matrix (Fin 2) (Fin 2) ℂ), by
          rw [Matrix.mem_specialUnitaryGroup_iff]
          refine ⟨(TauCeti.unitaryTorusHom (Fin 2) ![z, z⁻¹]).2, ?_⟩
          simp [TauCeti.coe_unitaryTorusHom, Matrix.det_diagonal, Fin.prod_univ_two]⟩,
          Subgroup.le_normalizer (Matrix.mem_specialUnitaryMaximalTorus_iff.mpr (by
            simp [TauCeti.coe_unitaryTorusHom, Matrix.isDiag_diagonal]))⟩,
          Matrix.mem_specialUnitaryMaximalTorus_iff.mpr (by
            simp [TauCeti.coe_unitaryTorusHom, Matrix.isDiag_diagonal])⟩
      map_one' := Subtype.ext (Subtype.ext (Subtype.ext (by
        change (TauCeti.unitaryTorusHom (Fin 2) ![1, 1⁻¹] : Matrix (Fin 2) (Fin 2) ℂ) = 1
        rw [TauCeti.coe_unitaryTorusHom, Matrix.diagonal_eq_one]
        ext i; fin_cases i <;> simp)))
      map_mul' := fun z₁ z₂ ↦ Subtype.ext (Subtype.ext (Subtype.ext (by
        change (TauCeti.unitaryTorusHom (Fin 2) ![z₁ * z₂, (z₁ * z₂)⁻¹] :
            Matrix (Fin 2) (Fin 2) ℂ) =
          (TauCeti.unitaryTorusHom (Fin 2) ![z₁, z₁⁻¹] : Matrix (Fin 2) (Fin 2) ℂ) *
            (TauCeti.unitaryTorusHom (Fin 2) ![z₂, z₂⁻¹] : Matrix (Fin 2) (Fin 2) ℂ)
        simp only [TauCeti.coe_unitaryTorusHom, Matrix.diagonal_mul_diagonal]
        congr 1; ext i
        fin_cases i <;> simp [mul_comm]))) }
  have hιC_cont : Continuous ιC := by
    refine Continuous.subtype_mk (Continuous.subtype_mk (Continuous.subtype_mk ?_ _) _) _
    exact continuous_subtype_val.comp
      (TauCeti.continuous_unitaryTorusHom.comp (continuous_pi fun i ↦
        by fin_cases i <;> [exact continuous_id; exact continuous_inv]))
  have hιC_inj : Function.Injective ιC := fun z₁ z₂ h ↦ by
    have h00 := congrFun (congrFun (congrArg (fun x : Tsub ↦ (x.1.1 : Matrix (Fin 2) (Fin 2) ℂ))
      h) 0) 0
    simp only [ιC, MonoidHom.coe_mk, OneHom.coe_mk, TauCeti.coe_unitaryTorusHom,
      Matrix.diagonal_apply_eq, Matrix.cons_val_zero] at h00
    exact Circle.ext h00
  have hιC_surj : Function.Surjective ιC := fun ⟨⟨u, _⟩, hu⟩ ↦ by
    obtain ⟨d, hd_prod, hd_mat⟩ :=
      Matrix.mem_specialUnitaryMaximalTorus_iff_exists_prod_eq_one.mp hu
    change ((u : Matrix (Fin 2) (Fin 2) ℂ)) = Matrix.diagonal fun i ↦ (d i : ℂ) at hd_mat
    have hd1 : d 1 = (d 0)⁻¹ := by
      have hp : d 0 * d 1 = 1 := by simpa [Fin.prod_univ_two] using hd_prod
      exact eq_inv_of_mul_eq_one_right hp
    refine ⟨d 0, Subtype.ext (Subtype.ext (Subtype.ext ?_))⟩
    change (TauCeti.unitaryTorusHom (Fin 2) ![d 0, (d 0)⁻¹] : Matrix (Fin 2) (Fin 2) ℂ) =
      (u : Matrix (Fin 2) (Fin 2) ℂ)
    rw [TauCeti.coe_unitaryTorusHom, hd_mat]
    ext i j
    fin_cases i <;> fin_cases j <;> simp [hd1]
  let eC_mul : Circle ≃* Tsub := MulEquiv.ofBijective ιC ⟨hιC_inj, hιC_surj⟩
  have heC_symm_cont : Continuous eC_mul.symm := continuous_iff_isClosed.mpr fun s hs ↦ by
    have him : eC_mul.symm ⁻¹' s = eC_mul '' s := by
      ext u
      constructor
      · intro hu; exact ⟨eC_mul.symm u, hu, eC_mul.apply_symm_apply u⟩
      · rintro ⟨z, hz, rfl⟩; simpa using hz
    rw [him]
    exact (hs.isCompact.image hιC_cont).isClosed
  let eC : Tsub ≃ₜ* Circle :=
    { toMulEquiv := eC_mul.symm
      continuous_toFun := heC_symm_cont
      continuous_invFun := hιC_cont }
  let U : OpenSubgroup N := ⟨Tsub, hT_open⟩
  have hU_lie : IsFiniteDimRealLieGroup U :=
    (isFiniteDimRealLieGroup_congr eC).mpr isFiniteDimRealLieGroup_circle
  have hN_lie : IsFiniteDimRealLieGroup N := isFiniteDimRealLieGroup_of_openSubgroup U hU_lie
  have hT_comm : ∀ x ∈ Tsub, ∀ y ∈ Tsub, x * y = y * x := fun x hx y hy ↦ by
    have hmul : (⟨x, hx⟩ : Tsub) * ⟨y, hy⟩ = ⟨y, hy⟩ * ⟨x, hx⟩ :=
      eC.injective (by rw [map_mul, map_mul, mul_comm])
    exact congrArg Subtype.val hmul
  exact ⟨inferInstance, inferInstance, hN_lie, Tsub, hT_open, hT_finIdx, hT_comm⟩

end NormalizerOfMaximalTorusInSU

end Papers.arxiv_2410_12282
