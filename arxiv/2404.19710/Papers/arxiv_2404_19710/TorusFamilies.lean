module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Kosio Beshkov, Gaute T. Einevoll, "A rank
   decomposition for the topological classification of neural representations", arXiv:2404.19710
   (v3), https://arxiv.org/abs/2404.19710. Original paper copyright (c) 2024 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2404_19710.IntegralHomology
public import Papers.arxiv_2404_19710.TorusGrid
import TauCeti.AlgebraicTopology.Singular.Homotopy.Invariance

/-!
# Concrete Parameterized Subspace Families in `S¹` and `T²` (Appendix Sec. 7.4)

This module constructs concrete all-`n` and all-`(n, m)` parameterized subspaces inside `S¹` and
`T²` for Appendix Section 7.4 (Equations (14)–(15) and Tables 1–2) of Beshkov and Einevoll
(`arXiv:2404.19710v3`), and computes their PID and integral singular homology groups and
inclusion-map ranges in `H₁(T²; R)`.

## Main declarations

* `Papers.arxiv_2404_19710.subspaceHomology_finitePoints_pid`: singular homology over any PID `R`
  of any finite injective set of points in a Hausdorff space.
* `Papers.arxiv_2404_19710.circlePointsSet`: `n` distinct points on `S¹` (Eq. 14).
* `Papers.arxiv_2404_19710.torus2Points`: `n` distinct points on `T²` (Eq. 15, Case 1).
* `Papers.arxiv_2404_19710.torus2TrivialCircles`: `n` pairwise disjoint contractible circles
  inside a contractible open patch of `T²` (Eq. 15, Case 2).
* `Papers.arxiv_2404_19710.torus2InnerLoops`, `Papers.arxiv_2404_19710.torus2OuterLoops`: `m`
  (resp. `n`) pairwise disjoint inner or outer essential loops in `T²` (Eq. 15, Case 3) with exact
  image `⊤ × ⊥` (resp. `⊥ × ⊤`) under `torus2H1ProjIsoPid`.
* `Papers.arxiv_2404_19710.torus2Table1Witness`, `Papers.arxiv_2404_19710.torus2Table2Witness`:
  concrete all-`(n, m)` geometric witnesses for Table 1 (`I_n ⨆ S¹_m`) and Table 2
  (`S¹_n ⨆ S^{1,1}_m`).
-/

public section

namespace Papers.arxiv_2404_19710

open CategoryTheory Limits AlgebraicTopology Metric NormedSpace
open scoped unitInterval EuclideanSpace

/-! ### 1. PID Topological Helpers and Finite Point Sets -/

section Helpers

universe u

/-- If `A ⊆ U ⊆ X` and `U` is contractible, then `ι₁^* : H_1(A; R) → H_1(X; R)` is zero over any
nontrivial commutative ring `R`. -/
theorem subspaceInclusionHomologyMap_eq_zero_of_subset_contractible_ring
    (R : Type u) [CommRing R] {X : TopCat.{u}} {A U : Set X} (hAU : A ⊆ U)
    [ContractibleSpace U] :
    subspaceInclusionHomologyMap R A 1 = 0 := by
  let M := ModuleCat.of R R
  let F := (singularHomologyFunctor (ModuleCat.{u} R) 1).obj M
  let j : TopCat.of A ⟶ TopCat.of U := TopCat.ofHom (ContinuousMap.inclusion hAU)
  let inclU : TopCat.of U ⟶ X := TopCat.ofHom (ContinuousMap.subtypeVal U)
  have hfac : TopCat.ofHom (ContinuousMap.subtypeVal A) = j ≫ inclU := rfl
  have hzeroU : IsZero (F.obj (TopCat.of U)) :=
    TauCeti.isZero_singularHomologyFunctor_of_contractibleSpace M (TopCat.of U) one_ne_zero
  change F.map (TopCat.ofHom (ContinuousMap.subtypeVal A)) = 0
  rw [hfac, F.map_comp, hzeroU.eq_of_src (F.map inclU) 0, Limits.comp_zero]

private def unionLeftHomeo {X : Type*} [TopologicalSpace X] {A B : Set X} :
    {y : ↥(A ∪ B) // y.1 ∈ A} ≃ₜ A where
  toFun y := ⟨y.1.1, y.2⟩
  invFun a := ⟨⟨a.1, Or.inl a.2⟩, a.2⟩
  left_inv _ := by ext; rfl
  right_inv _ := by ext; rfl
  continuous_toFun := (continuous_subtype_val.comp continuous_subtype_val).subtype_mk _
  continuous_invFun := (continuous_subtype_val.subtype_mk _).subtype_mk _

private def unionRightHomeo {X : Type*} [TopologicalSpace X] {A B : Set X} :
    {y : ↥(A ∪ B) // y.1 ∈ B} ≃ₜ B where
  toFun y := ⟨y.1.1, y.2⟩
  invFun b := ⟨⟨b.1, Or.inr b.2⟩, b.2⟩
  left_inv _ := by ext; rfl
  right_inv _ := by ext; rfl
  continuous_toFun := (continuous_subtype_val.comp continuous_subtype_val).subtype_mk _
  continuous_invFun := (continuous_subtype_val.subtype_mk _).subtype_mk _

/-- For disjoint closed subsets `A, B ⊆ X`, if `ι₁^* : H₁(A; R) → H₁(X; R)` is zero, then the
image of `ι₁^*` on `A ∪ B` equals the image of `ι₁^*` on `B`. -/
theorem range_subspaceInclusionHomologyMap_union_eq_right_of_left_zero
    (R : Type u) [CommRing R] {X : TopCat.{u}} {A B : Set X}
    (hA : IsClosed A) (hB : IsClosed B) (hAB : Disjoint A B)
    (hιA : subspaceInclusionHomologyMap R A 1 = 0) :
    LinearMap.range (subspaceInclusionHomologyMap R (A ∪ B) 1).hom =
      LinearMap.range (subspaceInclusionHomologyMap R B 1).hom := by
  let M := ModuleCat.of R R
  let Y := TopCat.of ↥(A ∪ B)
  let U : Set Y := {y : Y | y.1 ∈ A}
  let V : Set Y := {y : Y | y.1 ∈ B}
  have hU : IsOpen U := by
    have hEq : U = {y : Y | y.1 ∉ B} := by
      ext y
      refine ⟨fun hy hyB ↦ Set.disjoint_left.mp hAB hy hyB,
        fun hyB ↦ y.2.resolve_right hyB⟩
    rw [hEq]
    exact (hB.preimage continuous_subtype_val).isOpen_compl
  have hV : IsOpen V := by
    have hEq : V = {y : Y | y.1 ∉ A} := by
      ext y
      refine ⟨fun hy hyA ↦ Set.disjoint_left.mp hAB hyA hy,
        fun hyA ↦ y.2.resolve_left hyA⟩
    rw [hEq]
    exact (hA.preimage continuous_subtype_val).isOpen_compl
  have hUV : U ∪ V = Set.univ := by
    ext y
    exact ⟨fun _ ↦ trivial, fun _ ↦ y.2⟩
  have hDisj : Disjoint U V := by
    rw [Set.disjoint_left]
    intro y hyU hyV
    exact Set.disjoint_left.mp hAB hyU hyV
  let eU : TopCat.of A ≅ TopCat.of U := TopCat.isoOfHomeo (unionLeftHomeo (A := A)).symm
  let eV : TopCat.of B ≅ TopCat.of V := TopCat.isoOfHomeo (unionRightHomeo (B := B)).symm
  let F := (singularHomologyFunctor (ModuleCat.{u} R) 1).obj M
  let mv := SSet.mayerVietorisFromBiprod M
    (TopCat.toSSet.map (TopCat.ofHom (ContinuousMap.subtypeVal U)))
    (TopCat.toSSet.map (TopCat.ofHom (ContinuousMap.subtypeVal V))) 1
  have hmv : IsIso mv := isIso_mayerVietorisFromBiprod_of_disjoint M hU hV hUV hDisj 1
  let iso : subspaceHomology R A 1 ⊞ subspaceHomology R B 1 ≅ subspaceHomology R (A ∪ B) 1 :=
    biprod.mapIso (F.mapIso eU) (F.mapIso eV) ≪≫ @asIso _ _ _ _ mv hmv
  have hcomp : iso.hom ≫ subspaceInclusionHomologyMap R (A ∪ B) 1 =
      biprod.desc (subspaceInclusionHomologyMap R A 1) (subspaceInclusionHomologyMap R B 1) := by
    have hInl : biprod.inl ≫ iso.hom =
        F.map eU.hom ≫ F.map (TopCat.ofHom (ContinuousMap.subtypeVal U)) := by
      have h1 : biprod.inl ≫ mv = F.map (TopCat.ofHom (ContinuousMap.subtypeVal U)) :=
        SSet.inl_mayerVietorisFromBiprod M _ _ 1
      exact (biprod.inl_map_assoc (F.map eU.hom) (F.map eV.hom) mv).trans
        (congrArg (F.map eU.hom ≫ ·) h1)
    have hInr : biprod.inr ≫ iso.hom =
        F.map eV.hom ≫ F.map (TopCat.ofHom (ContinuousMap.subtypeVal V)) := by
      have h1 : biprod.inr ≫ mv = F.map (TopCat.ofHom (ContinuousMap.subtypeVal V)) :=
        SSet.inr_mayerVietorisFromBiprod M _ _ 1
      exact (biprod.inr_map_assoc (F.map eU.hom) (F.map eV.hom) mv).trans
        (congrArg (F.map eV.hom ≫ ·) h1)
    have hinclA : subspaceInclusionHomologyMap R A 1 =
        F.map (TopCat.ofHom (ContinuousMap.subtypeVal A)) := rfl
    have hinclB : subspaceInclusionHomologyMap R B 1 =
        F.map (TopCat.ofHom (ContinuousMap.subtypeVal B)) := rfl
    have hinclAB : subspaceInclusionHomologyMap R (A ∪ B) 1 =
        F.map (TopCat.ofHom (ContinuousMap.subtypeVal (A ∪ B))) := rfl
    apply biprod.hom_ext'
    · rw [biprod.inl_desc, ← Category.assoc, hInl, hinclAB, hinclA, Category.assoc,
        ← F.map_comp, ← F.map_comp]
      congr 1
    · rw [biprod.inr_desc, ← Category.assoc, hInr, hinclAB, hinclB, Category.assoc,
        ← F.map_comp, ← F.map_comp]
      congr 1
  rw [hιA] at hcomp
  ext y
  constructor
  · rintro ⟨x, rfl⟩
    let u := iso.inv.hom x
    have hdesc : (iso.hom ≫ subspaceInclusionHomologyMap R (A ∪ B) 1).hom u =
        (subspaceInclusionHomologyMap R (A ∪ B) 1).hom x := by
      change (iso.inv ≫ iso.hom ≫ subspaceInclusionHomologyMap R (A ∪ B) 1).hom x = _
      rw [iso.inv_hom_id_assoc]
    rw [← hdesc, hcomp]
    have htot : biprod.desc (0 : subspaceHomology R A 1 ⟶ _)
        (subspaceInclusionHomologyMap R B 1) =
        biprod.snd ≫ subspaceInclusionHomologyMap R B 1 := by
      apply biprod.hom_ext' <;> simp
    rw [htot]
    exact ⟨(biprod.snd : subspaceHomology R A 1 ⊞ subspaceHomology R B 1 ⟶ _).hom u, rfl⟩
  · rintro ⟨b, rfl⟩
    refine ⟨iso.hom.hom ((biprod.inr : _ ⟶ subspaceHomology R A 1 ⊞ _).hom b), ?_⟩
    change (biprod.inr ≫ iso.hom ≫ subspaceInclusionHomologyMap R (A ∪ B) 1).hom b = _
    rw [hcomp, biprod.inr_desc]

end Helpers

private theorem contractibleSpace_singleton' {X : Type*} [TopologicalSpace X] (p : X) :
    ContractibleSpace ({p} : Set X) := by
  let e : ({p} : Set X) ≃ₜ Unit :=
    { toFun := fun _ ↦ ()
      invFun := fun _ ↦ ⟨p, rfl⟩
      left_inv := fun x ↦ Subtype.ext x.2.symm
      right_inv := fun _ ↦ rfl
      continuous_toFun := continuous_const
      continuous_invFun := continuous_const }
  exact e.contractibleSpace

/-- Over any PID `R`, any finite injective set of points `p : Fin n → X` into a Hausdorff space
`X` is closed and has `H₀ ≅ R^n`, `H_k = 0` for `k ≥ 1`, and `ι₁^* = 0`. -/
theorem subspaceHomology_finitePoints_pid
    (R : Type) [CommRing R] [IsDomain R] [IsPrincipalIdealRing R]
    {X : TopCat.{0}} [T2Space X] {n : ℕ} (p : Fin n → X) (hp : Function.Injective p) :
    IsClosed (Set.range p) ∧
      Module.Free R (subspaceHomology R (Set.range p) 0) ∧
      Module.Finite R (subspaceHomology R (Set.range p) 0) ∧
      Module.finrank R (subspaceHomology R (Set.range p) 0) = n ∧
      (∀ k ≥ 1, IsZero (subspaceHomology R (Set.range p) k)) ∧
      subspaceInclusionHomologyMap R (Set.range p) 1 = 0 := by
  let S : Finset (Fin n) → Set X := fun s ↦ p '' (s : Set (Fin n))
  have hS_cl : ∀ s : Finset (Fin n), IsClosed (S s) :=
    fun s ↦ (s.finite_toSet.image p).isClosed
  have hS_hom : ∀ s : Finset (Fin n),
      Module.Free R (subspaceHomology R (S s) 0) ∧
        Module.Finite R (subspaceHomology R (S s) 0) ∧
        Module.finrank R (subspaceHomology R (S s) 0) = s.card ∧
        (∀ k ≥ 1, IsZero (subspaceHomology R (S s) k)) := by
    intro s
    induction s using Finset.induction_on with
    | empty =>
      have hEmp : IsEmpty (TopCat.of ↥(S ∅)) := ⟨fun ⟨_, hy⟩ ↦ by simp [S] at hy⟩
      have hz0 := isZero_singularHomology_of_isEmpty (ModuleCat.of R R) hEmp 0
      have : Subsingleton (subspaceHomology R (S ∅) 0) :=
        ModuleCat.isZero_iff_subsingleton.mp hz0
      refine ⟨inferInstance, Module.Finite.of_finite, ?_, fun k _ ↦
        isZero_singularHomology_of_isEmpty (ModuleCat.of R R) hEmp k⟩
      simp [Module.finrank_zero_of_subsingleton]
    | @insert i s hi ih =>
      have hSu : S (insert i s) = ({p i} : Set X) ∪ S s := by
        ext y; simp [S]
      have hP_cl : IsClosed ({p i} : Set X) := isClosed_singleton
      have hDisj : Disjoint ({p i} : Set X) (S s) := by
        rw [Set.disjoint_left]
        rintro _ rfl ⟨j, hj, hji⟩
        exact hi ((hp hji) ▸ hj)
      have : ContractibleSpace ↥({p i} : Set X) := contractibleSpace_singleton' (p i)
      rcases subspaceHomology_of_contractible_pid R ({p i} : Set X) with
        ⟨hP0fr, hP0f, hP0, hPZ, _⟩
      rcases ih with ⟨hs0fr, hs0f, hs0, hsZ⟩
      have : Module.Free R (subspaceHomology R ({p i} : Set X) 0) := hP0fr
      have : Module.Finite R (subspaceHomology R ({p i} : Set X) 0) := hP0f
      have : Module.Free R (subspaceHomology R (S s) 0) := hs0fr
      have : Module.Finite R (subspaceHomology R (S s) 0) := hs0f
      rcases subspaceHomology_union_pid R hP_cl (hS_cl s) hDisj 0 with ⟨hu0fr, hu0f, hu0⟩
      rw [hSu]
      refine ⟨hu0fr, hu0f, ?_, fun k hk ↦ ?_⟩
      · rw [hu0, hP0, hs0, Finset.card_insert_of_notMem hi]; omega
      · exact isZero_subspaceHomology_union_of_isClosed_disjoint R hP_cl (hS_cl s) hDisj k
          (hPZ k hk) (hsZ k hk)
  have hUniv : S Finset.univ = Set.range p := by
    ext y; simp [S]
  rcases hS_hom Finset.univ with ⟨h0fr, h0f, h0, hZ⟩
  rw [hUniv] at h0fr h0f h0 hZ
  rw [Finset.card_fin] at h0
  exact ⟨hUniv ▸ hS_cl Finset.univ, h0fr, h0f, h0, hZ, (hZ 1 le_rfl).eq_of_src _ _⟩

private theorem subspaceHomology_fin_iUnion_circles_pid
    (R : Type) [CommRing R] [IsDomain R] [IsPrincipalIdealRing R]
    {X : TopCat.{0}} {n : ℕ} (C : Fin n → Set X)
    (hCl : ∀ i, IsClosed (C i)) (hDisj : ∀ i j, i ≠ j → Disjoint (C i) (C j))
    (e : ∀ i, ↥(C i) ≃ₜ TopCat.sphere.{0} 1) :
    IsClosed (⋃ i, C i) ∧
      Module.Free R (subspaceHomology R (⋃ i, C i) 0) ∧
      Module.Finite R (subspaceHomology R (⋃ i, C i) 0) ∧
      Module.finrank R (subspaceHomology R (⋃ i, C i) 0) = n ∧
      Module.Free R (subspaceHomology R (⋃ i, C i) 1) ∧
      Module.Finite R (subspaceHomology R (⋃ i, C i) 1) ∧
      Module.finrank R (subspaceHomology R (⋃ i, C i) 1) = n ∧
      (∀ d ≥ 2, IsZero (subspaceHomology R (⋃ i, C i) d)) := by
  let S : Finset (Fin n) → Set X := fun s ↦ ⋃ i ∈ s, C i
  have hS_cl : ∀ s : Finset (Fin n), IsClosed (S s) := fun s ↦ by
    induction s using Finset.induction_on with
    | empty =>
      have : S ∅ = ∅ := by ext f; simp [S]
      rw [this]; exact isClosed_empty
    | @insert i s _ ih =>
      have hSu : S (insert i s) = C i ∪ S s := by ext f; simp [S]
      rw [hSu]; exact (hCl i).union ih
  have hS_hom : ∀ s : Finset (Fin n),
      Module.Free R (subspaceHomology R (S s) 0) ∧
        Module.Finite R (subspaceHomology R (S s) 0) ∧
        Module.finrank R (subspaceHomology R (S s) 0) = s.card ∧
        Module.Free R (subspaceHomology R (S s) 1) ∧
        Module.Finite R (subspaceHomology R (S s) 1) ∧
        Module.finrank R (subspaceHomology R (S s) 1) = s.card ∧
        (∀ d ≥ 2, IsZero (subspaceHomology R (S s) d)) := by
    intro s
    induction s using Finset.induction_on with
    | empty =>
      have hEmp : IsEmpty (TopCat.of ↥(S ∅)) := ⟨fun ⟨_, hf⟩ ↦ by simp [S] at hf⟩
      have hz0 := isZero_singularHomology_of_isEmpty (ModuleCat.of R R) hEmp 0
      have hz1 := isZero_singularHomology_of_isEmpty (ModuleCat.of R R) hEmp 1
      have : Subsingleton (subspaceHomology R (S ∅) 0) :=
        ModuleCat.isZero_iff_subsingleton.mp hz0
      have : Subsingleton (subspaceHomology R (S ∅) 1) :=
        ModuleCat.isZero_iff_subsingleton.mp hz1
      refine ⟨inferInstance, Module.Finite.of_finite, ?_,
        inferInstance, Module.Finite.of_finite, ?_,
        fun d _ ↦ isZero_singularHomology_of_isEmpty (ModuleCat.of R R) hEmp d⟩
      · simp [Module.finrank_zero_of_subsingleton]
      · simp [Module.finrank_zero_of_subsingleton]
    | @insert i s hi ih =>
      have hSu : S (insert i s) = C i ∪ S s := by ext f; simp [S]
      have hDisj' : Disjoint (C i) (S s) := by
        rw [Set.disjoint_left]
        intro f hf1 hf2
        rcases Set.mem_iUnion₂.mp hf2 with ⟨j, hj, hfj⟩
        exact Set.disjoint_left.mp (hDisj i j (fun h ↦ hi (h ▸ hj))) hf1 hfj
      rcases subspaceHomology_of_homeomorph_sphere_pid (C i) (e i) R with
        ⟨hC0fr, hC0f, hC0, hC1fr, hC1f, hC1, hCZ⟩
      rcases ih with ⟨hs0fr, hs0f, hs0, hs1fr, hs1f, hs1, hsZ⟩
      have : Module.Free R (subspaceHomology R (C i) 0) := hC0fr
      have : Module.Finite R (subspaceHomology R (C i) 0) := hC0f
      have : Module.Free R (subspaceHomology R (C i) 1) := hC1fr
      have : Module.Finite R (subspaceHomology R (C i) 1) := hC1f
      have : Module.Free R (subspaceHomology R (S s) 0) := hs0fr
      have : Module.Finite R (subspaceHomology R (S s) 0) := hs0f
      have : Module.Free R (subspaceHomology R (S s) 1) := hs1fr
      have : Module.Finite R (subspaceHomology R (S s) 1) := hs1f
      rcases subspaceHomology_union_pid R (hCl i) (hS_cl s) hDisj' 0 with ⟨hu0fr, hu0f, hu0⟩
      rcases subspaceHomology_union_pid R (hCl i) (hS_cl s) hDisj' 1 with ⟨hu1fr, hu1f, hu1⟩
      rw [hSu]
      refine ⟨hu0fr, hu0f, ?_, hu1fr, hu1f, ?_, fun d hd ↦ ?_⟩
      · rw [hu0, hC0, hs0, Finset.card_insert_of_notMem hi]; omega
      · rw [hu1, hC1, hs1, Finset.card_insert_of_notMem hi]; omega
      · exact isZero_subspaceHomology_union_of_isClosed_disjoint R (hCl i) (hS_cl s) hDisj' d
          (hCZ d hd) (hsZ d hd)
  have hUniv : S Finset.univ = ⋃ i, C i := by ext f; simp [S]
  rcases hS_hom Finset.univ with ⟨h0fr, h0f, h0, h1fr, h1f, h1, hZ⟩
  rw [hUniv] at h0fr h0f h0 h1fr h1f h1 hZ
  rw [Finset.card_fin] at h0 h1
  exact ⟨hUniv ▸ hS_cl Finset.univ, h0fr, h0f, h0, h1fr, h1f, h1, hZ⟩

/-! ### 2. Concrete Parameterized Point, Circle, Loop, and Table 1–2 Families -/

section ParameterizedFamilies

private noncomputable def circlePt (x y : ℝ) (h : x ^ 2 + y ^ 2 = 1) : TopCat.sphere.{0} 1 :=
  ⟨⟨!₂[x, y], by
    rw [Metric.mem_sphere, dist_zero_right]
    have hsq : ‖!₂[x, y]‖ ^ 2 = 1 := by
      rw [EuclideanSpace.norm_sq_eq]
      simp [Fin.sum_univ_two, Real.norm_eq_abs, h]
    nlinarith [norm_nonneg (!₂[x, y] : EuclideanSpace ℝ (Fin 2))]⟩⟩

private noncomputable def westPt : TopCat.sphere.{0} 1 :=
  circlePt (-1) 0 (by norm_num)

private noncomputable def arcPt (t : ℝ) (ht : t ^ 2 ≤ 1) : TopCat.sphere.{0} 1 :=
  circlePt (Real.sqrt (1 - t ^ 2)) t (by rw [Real.sq_sqrt (by linarith)]; ring)

private theorem arcPt_zero_pos {t : ℝ} (ht : t ^ 2 < 1) :
    0 < (arcPt t ht.le).down.1 0 :=
  Real.sqrt_pos.mpr (by linarith)

private theorem continuous_arcPt_comp {X : Type*} [TopologicalSpace X]
    {g : X → ℝ} (hg : Continuous g) (hbd : ∀ x, (g x) ^ 2 ≤ 1) :
    Continuous (fun x ↦ arcPt (g x) (hbd x)) := by
  refine continuous_uliftUp.comp (Continuous.subtype_mk ?_ _)
  refine (PiLp.continuous_toLp 2 (fun _ : Fin 2 ↦ ℝ)).comp (continuous_pi fun i ↦ ?_)
  fin_cases i
  · exact Real.continuous_sqrt.comp (continuous_const.sub (hg.pow 2))
  · exact hg

private noncomputable def seqPt (k : ℕ) : ℝ := 1 / (2 * ((k : ℝ) + 2))

private theorem seqPt_pos (k : ℕ) : 0 < seqPt k := by unfold seqPt; positivity

private theorem seqPt_sq_lt_one (k : ℕ) : (seqPt k) ^ 2 < 1 := by
  have h1 : seqPt k ≤ 1 / 4 := by
    unfold seqPt
    have hk : (0 : ℝ) ≤ (k : ℝ) := Nat.cast_nonneg k
    exact one_div_le_one_div_of_le (by norm_num) (by linarith)
  have h0 := seqPt_pos k
  nlinarith

private theorem seqPt_injective : Function.Injective seqPt := by
  intro k₁ k₂ h
  unfold seqPt at h
  have hk1 : (0 : ℝ) < 2 * ((k₁ : ℝ) + 2) := by positivity
  have hk2 : (0 : ℝ) < 2 * ((k₂ : ℝ) + 2) := by positivity
  field_simp at h
  have h2 : (k₁ : ℝ) = (k₂ : ℝ) := by linarith
  exact Nat.cast_injective h2

/-- Point on `S¹` in the right half-circle `(x > 0)`, distinct for distinct `k : ℕ`. -/
noncomputable def posCirclePt (k : ℕ) : TopCat.sphere.{0} 1 :=
  arcPt (seqPt k) (seqPt_sq_lt_one k).le

/-- Point on `S¹` in the left half-circle `(x < 0)`, distinct for distinct `k : ℕ`. -/
noncomputable def negCirclePt (k : ℕ) : TopCat.sphere.{0} 1 :=
  circlePt (-Real.sqrt (1 - (seqPt k) ^ 2)) (seqPt k)
    (by
      have h := (seqPt_sq_lt_one k).le
      rw [neg_sq, Real.sq_sqrt (by linarith)]; ring)

private theorem posCirclePt_coord0_pos (k : ℕ) : 0 < (posCirclePt k).down.1 0 :=
  arcPt_zero_pos (seqPt_sq_lt_one k)

theorem negCirclePt_coord0_neg (k : ℕ) : (negCirclePt k).down.1 0 < 0 := by
  change -Real.sqrt (1 - (seqPt k) ^ 2) < 0
  exact neg_lt_zero.mpr (Real.sqrt_pos.mpr (by linarith [seqPt_sq_lt_one k]))

private theorem posCirclePt_injective : Function.Injective posCirclePt := by
  intro k₁ k₂ h
  have hy : (posCirclePt k₁).down.1 1 = (posCirclePt k₂).down.1 1 :=
    congrArg (fun z : TopCat.sphere.{0} 1 ↦ z.down.1 1) h
  exact seqPt_injective hy

private theorem negCirclePt_injective : Function.Injective negCirclePt := by
  intro k₁ k₂ h
  have hy : (negCirclePt k₁).down.1 1 = (negCirclePt k₂).down.1 1 :=
    congrArg (fun z : TopCat.sphere.{0} 1 ↦ z.down.1 1) h
  exact seqPt_injective hy

/-- Injective family of `n` distinct points on `S¹` in the right half-circle. -/
noncomputable def posCirclePoints (n : ℕ) (i : Fin n) : TopCat.sphere.{0} 1 :=
  posCirclePt i.1

/-- Injective family of `n` distinct points on `S¹` in the left half-circle. -/
noncomputable def negCirclePoints (n : ℕ) (i : Fin n) : TopCat.sphere.{0} 1 :=
  negCirclePt i.1

theorem posCirclePoints_injective (n : ℕ) : Function.Injective (posCirclePoints n) :=
  fun _ _ h ↦ Fin.ext (posCirclePt_injective h)

theorem negCirclePoints_injective (n : ℕ) : Function.Injective (negCirclePoints n) :=
  fun _ _ h ↦ Fin.ext (negCirclePt_injective h)

/-- Concrete `n`-point subspace of `S¹` realizing Equation (14) for all `n ≥ 1`. -/
noncomputable def circlePointsSet (n : ℕ) : Set (TopCat.sphere.{0} 1) :=
  Set.range (posCirclePoints n)

theorem circlePointsSet_nonempty {n : ℕ} (hn : 1 ≤ n) : (circlePointsSet n).Nonempty :=
  ⟨posCirclePoints n ⟨0, hn⟩, ⟨0, hn⟩, rfl⟩

theorem circlePointsSet_homology_pid
    (R : Type) [CommRing R] [IsDomain R] [IsPrincipalIdealRing R] (n : ℕ) :
    IsClosed (circlePointsSet n) ∧
      Module.Free R (subspaceHomology R (circlePointsSet n) 0) ∧
      Module.Finite R (subspaceHomology R (circlePointsSet n) 0) ∧
      Module.finrank R (subspaceHomology R (circlePointsSet n) 0) = n ∧
      (∀ k ≥ 1, IsZero (subspaceHomology R (circlePointsSet n) k)) ∧
      subspaceInclusionHomologyMap R (circlePointsSet n) 1 = 0 := by
  have : T2Space (TopCat.sphere.{0} 1) := Homeomorph.ulift.symm.t2Space
  exact subspaceHomology_finitePoints_pid R (posCirclePoints n) (posCirclePoints_injective n)

/-- Concrete `n`-point subspace of `T²` realizing Equation (15), Case 1 for all `n ≥ 1`. -/
noncomputable def torus2Points (n : ℕ) : Set torus2 :=
  Set.range (fun i : Fin n ↦ ![negCirclePt i.1, eastPoint])

theorem torus2Points_nonempty {n : ℕ} (hn : 1 ≤ n) : (torus2Points n).Nonempty :=
  ⟨![negCirclePt 0, eastPoint], ⟨0, hn⟩, rfl⟩

private theorem torus2PointMap_injective (n : ℕ) :
    Function.Injective (fun i : Fin n ↦ (![negCirclePt i.1, eastPoint] : torus2)) := by
  intro i₁ i₂ h
  exact Fin.ext (negCirclePt_injective (congrArg (fun f : torus2 ↦ f 0) h))

theorem torus2Points_coord0_neg {n : ℕ} {f : torus2} (hf : f ∈ torus2Points n) :
    (f 0).down.1 0 < 0 := by
  rcases hf with ⟨i, rfl⟩
  exact negCirclePt_coord0_neg i.1

theorem torus2Points_homology_pid
    (R : Type) [CommRing R] [IsDomain R] [IsPrincipalIdealRing R] (n : ℕ) :
    IsClosed (torus2Points n) ∧
      Module.Free R (subspaceHomology R (torus2Points n) 0) ∧
      Module.Finite R (subspaceHomology R (torus2Points n) 0) ∧
      Module.finrank R (subspaceHomology R (torus2Points n) 0) = n ∧
      (∀ k ≥ 1, IsZero (subspaceHomology R (torus2Points n) k)) ∧
      subspaceInclusionHomologyMap R (torus2Points n) 1 = 0 := by
  have : T2Space (TopCat.sphere.{0} 1) := Homeomorph.ulift.symm.t2Space
  have : T2Space torus2 := Pi.t2Space
  exact subspaceHomology_finitePoints_pid R _ (torus2PointMap_injective n)

private noncomputable def smallCircleCenter (j : ℕ) : ℝ := 1 / (2 * ((j : ℝ) + 2))

private noncomputable def smallCircleRadius (j : ℕ) : ℝ :=
  1 / (8 * ((j : ℝ) + 2) * ((j : ℝ) + 3))

private theorem smallCircle_y_bounds (j : ℕ) {y : ℝ} (hy : y ^ 2 ≤ 1) :
    0 < smallCircleCenter j + smallCircleRadius j * y ∧
      smallCircleCenter j + smallCircleRadius j * y < 1 / 2 := by
  have h1y : -1 ≤ y ∧ y ≤ 1 := ⟨by nlinarith, by nlinarith⟩
  have hc_pos : 0 < smallCircleCenter j := by unfold smallCircleCenter; positivity
  have hc_le : smallCircleCenter j ≤ 1 / 4 := by
    unfold smallCircleCenter
    have hj : (0 : ℝ) ≤ (j : ℝ) := Nat.cast_nonneg j
    exact one_div_le_one_div_of_le (by norm_num) (by linarith)
  have hr_pos : 0 < smallCircleRadius j := by unfold smallCircleRadius; positivity
  have hr_le : smallCircleRadius j ≤ 1 / 48 := by
    unfold smallCircleRadius
    have hj : (0 : ℝ) ≤ (j : ℝ) := Nat.cast_nonneg j
    exact one_div_le_one_div_of_le (by norm_num) (by nlinarith)
  have h_gap : smallCircleRadius j < smallCircleCenter j := by
    unfold smallCircleCenter smallCircleRadius
    have hj : (0 : ℝ) ≤ (j : ℝ) := Nat.cast_nonneg j
    exact one_div_lt_one_div_of_lt (by positivity) (by nlinarith)
  constructor <;> nlinarith

private theorem smallCircle_y_disjoint {j₁ j₂ : ℕ} (hj : j₁ < j₂) {y₁ y₂ : ℝ}
    (hy₁ : y₁ ^ 2 ≤ 1) (hy₂ : y₂ ^ 2 ≤ 1) :
    smallCircleCenter j₂ + smallCircleRadius j₂ * y₂ <
      smallCircleCenter j₁ + smallCircleRadius j₁ * y₁ := by
  have h1y₁ : -1 ≤ y₁ ∧ y₁ ≤ 1 := ⟨by nlinarith, by nlinarith⟩
  have h1y₂ : -1 ≤ y₂ ∧ y₂ ≤ 1 := ⟨by nlinarith, by nlinarith⟩
  have hr₁ : 0 < smallCircleRadius j₁ := by unfold smallCircleRadius; positivity
  have hr₂ : 0 < smallCircleRadius j₂ := by unfold smallCircleRadius; positivity
  have hstep : 1 / (2 * ((j₁ : ℝ) + 2) * ((j₁ : ℝ) + 3)) ≤
      smallCircleCenter j₁ - smallCircleCenter j₂ := by
    have hj_succ : ((j₁ : ℝ) + 3) ≤ (j₂ : ℝ) + 2 := by
      have : j₁ + 1 ≤ j₂ := hj
      have : (j₁ : ℝ) + 1 ≤ (j₂ : ℝ) := by exact_mod_cast this
      linarith
    have hc_le : smallCircleCenter j₂ ≤ 1 / (2 * ((j₁ : ℝ) + 3)) := by
      unfold smallCircleCenter
      exact one_div_le_one_div_of_le (by positivity) (by linarith)
    have hid : 1 / (2 * ((j₁ : ℝ) + 2)) - 1 / (2 * ((j₁ : ℝ) + 3)) =
        1 / (2 * ((j₁ : ℝ) + 2) * ((j₁ : ℝ) + 3)) := by
      field_simp
      ring
    unfold smallCircleCenter at hc_le ⊢
    linarith
  have hr_sum : smallCircleRadius j₁ + smallCircleRadius j₂ <
      1 / (2 * ((j₁ : ℝ) + 2) * ((j₁ : ℝ) + 3)) := by
    have hr₂_le : smallCircleRadius j₂ ≤ smallCircleRadius j₁ := by
      unfold smallCircleRadius
      have : (j₁ : ℝ) ≤ (j₂ : ℝ) := by exact_mod_cast hj.le
      exact one_div_le_one_div_of_le (by positivity) (by nlinarith)
    have h2r : 2 * smallCircleRadius j₁ = 1 / (4 * ((j₁ : ℝ) + 2) * ((j₁ : ℝ) + 3)) := by
      unfold smallCircleRadius
      field_simp
      ring
    have hlt : 1 / (4 * ((j₁ : ℝ) + 2) * ((j₁ : ℝ) + 3)) <
        1 / (2 * ((j₁ : ℝ) + 2) * ((j₁ : ℝ) + 3)) := by
      have ha : (0 : ℝ) < ((j₁ : ℝ) + 2) * ((j₁ : ℝ) + 3) := by positivity
      exact one_div_lt_one_div_of_lt (by positivity) (by nlinarith)
    linarith
  nlinarith

/-- `j`-th small contractible circle embedded inside `torus2OpenPatch westPt westPt`. -/
noncomputable def smallCircleFamilyMap (j : ℕ) (z : TopCat.sphere.{0} 1) : torus2 :=
  let hx : (z.down.1 0 / 2) ^ 2 ≤ 1 := by
    have := sphere_down_val_sq_sum z
    nlinarith [sq_nonneg (z.down.1 1)]
  let hy_sq : (z.down.1 1) ^ 2 ≤ 1 := by
    have := sphere_down_val_sq_sum z
    nlinarith [sq_nonneg (z.down.1 0)]
  let hy : (smallCircleCenter j + smallCircleRadius j * z.down.1 1) ^ 2 ≤ 1 := by
    have hb := smallCircle_y_bounds j hy_sq
    nlinarith
  ![arcPt (z.down.1 0 / 2) hx,
    arcPt (smallCircleCenter j + smallCircleRadius j * z.down.1 1) hy]

/-- Image of the `j`-th small circle in `T²`. -/
noncomputable def smallCircleFamilyRange (j : ℕ) : Set torus2 :=
  Set.range (smallCircleFamilyMap j)

private theorem continuous_smallCircleFamilyMap (j : ℕ) : Continuous (smallCircleFamilyMap j) := by
  have hc0 : Continuous (fun z : ↥(TopCat.sphere.{0} 1) ↦ z.down.1 0 / 2) :=
    ((PiLp.continuous_apply 2 (fun _ : Fin 2 ↦ ℝ) 0).comp
      (continuous_subtype_val.comp continuous_uliftDown)).div_const 2
  have hc1 : Continuous (fun z : ↥(TopCat.sphere.{0} 1) ↦
      smallCircleCenter j + smallCircleRadius j * z.down.1 1) :=
    continuous_const.add (continuous_const.mul
      ((PiLp.continuous_apply 2 (fun _ : Fin 2 ↦ ℝ) 1).comp
        (continuous_subtype_val.comp continuous_uliftDown)))
  refine continuous_pi fun i ↦ ?_
  fin_cases i
  · exact continuous_arcPt_comp hc0 fun z ↦ by
      have := sphere_down_val_sq_sum z
      change (z.down.1 0 / 2) ^ 2 ≤ 1
      nlinarith [sq_nonneg (z.down.1 1)]
  · exact continuous_arcPt_comp hc1 fun z ↦ by
      have hysq : (z.down.1 1) ^ 2 ≤ 1 := by
        have := sphere_down_val_sq_sum z
        nlinarith [sq_nonneg (z.down.1 0)]
      have hb := smallCircle_y_bounds j hysq
      change (smallCircleCenter j + smallCircleRadius j * z.down.1 1) ^ 2 ≤ 1
      nlinarith

private theorem injective_smallCircleFamilyMap (j : ℕ) :
    Function.Injective (smallCircleFamilyMap j) := by
  intro z₁ z₂ h
  have hx : z₁.down.1 0 = z₂.down.1 0 := by
    have h0 := congrArg (fun f : torus2 ↦ (f 0).down.1 1) h
    change z₁.down.1 0 / 2 = z₂.down.1 0 / 2 at h0
    linarith
  have hy : z₁.down.1 1 = z₂.down.1 1 := by
    have h1 := congrArg (fun f : torus2 ↦ (f 1).down.1 1) h
    change smallCircleCenter j + smallCircleRadius j * z₁.down.1 1 =
      smallCircleCenter j + smallCircleRadius j * z₂.down.1 1 at h1
    have hr_pos : 0 < smallCircleRadius j := by unfold smallCircleRadius; positivity
    exact mul_left_cancel₀ hr_pos.ne' (by linarith)
  apply ULift.ext; apply Subtype.ext
  ext i
  fin_cases i
  · exact hx
  · exact hy

private theorem isClosedEmbedding_smallCircleFamilyMap (j : ℕ) :
    Topology.IsClosedEmbedding (smallCircleFamilyMap j) := by
  have : CompactSpace (Metric.sphere (0 : EuclideanSpace ℝ (Fin 2)) 1) :=
    isCompact_iff_compactSpace.mp (isCompact_sphere 0 1)
  have : CompactSpace (TopCat.sphere.{0} 1) := Homeomorph.ulift.symm.compactSpace
  have : T2Space (TopCat.sphere.{0} 1) := Homeomorph.ulift.symm.t2Space
  have : T2Space torus2 := Pi.t2Space
  exact (continuous_smallCircleFamilyMap j).isClosedEmbedding (injective_smallCircleFamilyMap j)

private theorem smallCircleFamilyRange_coord_pos (j : ℕ) {f : torus2}
    (hf : f ∈ smallCircleFamilyRange j) (i : Fin 2) : 0 < (f i).down.1 0 := by
  rcases hf with ⟨z, rfl⟩
  fin_cases i
  · refine arcPt_zero_pos ?_
    have := sphere_down_val_sq_sum z
    nlinarith [sq_nonneg (z.down.1 1)]
  · refine arcPt_zero_pos ?_
    have hy_sq : (z.down.1 1) ^ 2 ≤ 1 := by
      have := sphere_down_val_sq_sum z
      nlinarith [sq_nonneg (z.down.1 0)]
    have hb := smallCircle_y_bounds j hy_sq
    nlinarith

private def openPatch (u v : TopCat.sphere.{0} 1) : Set torus2 := {f | f 0 ≠ u ∧ f 1 ≠ v}

private theorem openPatch_contractible (u v : TopCat.sphere.{0} 1) :
    ContractibleSpace (openPatch u v) := by
  have : ContractibleSpace ({u.down}ᶜ : Set (Metric.sphere (0 : EuclideanSpace ℝ (Fin 2)) 1)) :=
    TauCeti.contractibleSpace_sphere_compl_singleton u.down
  have : ContractibleSpace ({v.down}ᶜ : Set (Metric.sphere (0 : EuclideanSpace ℝ (Fin 2)) 1)) :=
    TauCeti.contractibleSpace_sphere_compl_singleton v.down
  let e : openPatch u v ≃ₜ
      ({u.down}ᶜ : Set (Metric.sphere (0 : EuclideanSpace ℝ (Fin 2)) 1)) ×
        ({v.down}ᶜ : Set (Metric.sphere (0 : EuclideanSpace ℝ (Fin 2)) 1)) :=
    { toFun := fun f ↦
        (⟨(f.1 0).down, fun h ↦ f.2.1 (ULift.ext (Subtype.ext (congrArg Subtype.val h)))⟩,
          ⟨(f.1 1).down, fun h ↦ f.2.2 (ULift.ext (Subtype.ext (congrArg Subtype.val h)))⟩)
      invFun := fun p ↦
        ⟨![⟨p.1.1⟩, ⟨p.2.1⟩],
          ⟨fun h ↦ p.1.2 (congrArg ULift.down h), fun h ↦ p.2.2 (congrArg ULift.down h)⟩⟩
      left_inv := fun f ↦ by ext i; fin_cases i <;> rfl
      right_inv := fun p ↦ by ext <;> rfl
      continuous_toFun := by
        refine Continuous.prodMk ?_ ?_
        · exact (continuous_uliftDown.comp ((continuous_apply 0).comp
            continuous_subtype_val)).subtype_mk _
        · exact (continuous_uliftDown.comp ((continuous_apply 1).comp
            continuous_subtype_val)).subtype_mk _
      continuous_invFun := by
        refine (continuous_pi fun i ↦ ?_).subtype_mk _
        fin_cases i
        · exact continuous_uliftUp.comp (continuous_subtype_val.comp continuous_fst)
        · exact continuous_uliftUp.comp (continuous_subtype_val.comp continuous_snd) }
  exact e.contractibleSpace

private theorem smallCircleFamilyRange_subset_openPatch (j : ℕ) :
    smallCircleFamilyRange j ⊆ openPatch westPt westPt := by
  intro f hf
  refine ⟨?_, ?_⟩
  · intro h0
    have hp := smallCircleFamilyRange_coord_pos j hf 0
    rw [h0] at hp
    change 0 < (-1 : ℝ) at hp
    linarith
  · intro h1
    have hp := smallCircleFamilyRange_coord_pos j hf 1
    rw [h1] at hp
    change 0 < (-1 : ℝ) at hp
    linarith

private theorem disjoint_smallCircleFamilyRange {j₁ j₂ : ℕ} (hj : j₁ ≠ j₂) :
    Disjoint (smallCircleFamilyRange j₁) (smallCircleFamilyRange j₂) := by
  rw [Set.disjoint_left]
  rintro f ⟨z₁, rfl⟩ ⟨z₂, hz₂⟩
  have h1 : smallCircleCenter j₁ + smallCircleRadius j₁ * z₁.down.1 1 =
      smallCircleCenter j₂ + smallCircleRadius j₂ * z₂.down.1 1 :=
    congrArg (fun g : torus2 ↦ (g 1).down.1 1) hz₂.symm
  have hy₁ : (z₁.down.1 1) ^ 2 ≤ 1 := by
    have := sphere_down_val_sq_sum z₁
    nlinarith [sq_nonneg (z₁.down.1 0)]
  have hy₂ : (z₂.down.1 1) ^ 2 ≤ 1 := by
    have := sphere_down_val_sq_sum z₂
    nlinarith [sq_nonneg (z₂.down.1 0)]
  rcases lt_or_gt_of_ne hj with hlt | hgt
  · linarith [smallCircle_y_disjoint hlt hy₁ hy₂]
  · linarith [smallCircle_y_disjoint hgt hy₂ hy₁]

/-- Disjoint union of `n` small contractible circles inside a contractible patch of `T²`
(realizing Equation (15), Case 2 for all `n ≥ 1`). -/
noncomputable def torus2TrivialCircles (n : ℕ) : Set torus2 :=
  ⋃ j : Fin n, smallCircleFamilyRange j.1

theorem torus2TrivialCircles_coord_pos {n : ℕ} {f : torus2}
    (hf : f ∈ torus2TrivialCircles n) (i : Fin 2) : 0 < (f i).down.1 0 := by
  rcases Set.mem_iUnion.mp hf with ⟨j, hj⟩
  exact smallCircleFamilyRange_coord_pos j.1 hj i

private theorem torus2TrivialCircles_subset_openPatch (n : ℕ) :
    torus2TrivialCircles n ⊆ openPatch westPt westPt := by
  intro f hf
  rcases Set.mem_iUnion.mp hf with ⟨j, hj⟩
  exact smallCircleFamilyRange_subset_openPatch j.1 hj

theorem torus2TrivialCircles_homology_pid
    (R : Type) [CommRing R] [IsDomain R] [IsPrincipalIdealRing R] (n : ℕ) :
    IsClosed (torus2TrivialCircles n) ∧
      Module.Free R (subspaceHomology R (torus2TrivialCircles n) 0) ∧
      Module.Finite R (subspaceHomology R (torus2TrivialCircles n) 0) ∧
      Module.finrank R (subspaceHomology R (torus2TrivialCircles n) 0) = n ∧
      Module.Free R (subspaceHomology R (torus2TrivialCircles n) 1) ∧
      Module.Finite R (subspaceHomology R (torus2TrivialCircles n) 1) ∧
      Module.finrank R (subspaceHomology R (torus2TrivialCircles n) 1) = n ∧
      (∀ d ≥ 2, IsZero (subspaceHomology R (torus2TrivialCircles n) d)) ∧
      subspaceInclusionHomologyMap R (torus2TrivialCircles n) 1 = 0 := by
  rcases subspaceHomology_fin_iUnion_circles_pid R (fun j : Fin n ↦ smallCircleFamilyRange j.1)
      (fun j ↦ (isClosedEmbedding_smallCircleFamilyMap j.1).isClosed_range)
      (fun j₁ j₂ hne ↦ disjoint_smallCircleFamilyRange (Fin.val_ne_of_ne hne))
      (fun j ↦ (isClosedEmbedding_smallCircleFamilyMap j.1).isEmbedding.toHomeomorph.symm) with
    ⟨hcl, h0fr, h0f, h0, h1fr, h1f, h1, hZ⟩
  have : ContractibleSpace ↥(openPatch westPt westPt) :=
    openPatch_contractible westPt westPt
  have hι := subspaceInclusionHomologyMap_eq_zero_of_subset_contractible_ring R
    (torus2TrivialCircles_subset_openPatch n)
  exact ⟨hcl, h0fr, h0f, h0, h1fr, h1f, h1, hZ, hι⟩

/-- Disjoint union of `m` inner loops `S¹ × {q_j}` in `T²`. -/
def torus2InnerLoops {m : ℕ} (q : Fin m → TopCat.sphere.{0} 1) : Set torus2 :=
  ⋃ j : Fin m, torus2InnerLoop (q j)

/-- Disjoint union of `n` outer loops `{p_i} × S¹` in `T²`. -/
def torus2OuterLoops {n : ℕ} (p : Fin n → TopCat.sphere.{0} 1) : Set torus2 :=
  ⋃ i : Fin n, torus2OuterLoop (p i)

theorem torus2InnerLoops_homology_pid
    (R : Type) [CommRing R] [IsDomain R] [IsPrincipalIdealRing R]
    {m : ℕ} (q : Fin m → TopCat.sphere.{0} 1) (hq : Function.Injective q) :
    IsClosed (torus2InnerLoops q) ∧
      Module.Free R (subspaceHomology R (torus2InnerLoops q) 0) ∧
      Module.Finite R (subspaceHomology R (torus2InnerLoops q) 0) ∧
      Module.finrank R (subspaceHomology R (torus2InnerLoops q) 0) = m ∧
      Module.Free R (subspaceHomology R (torus2InnerLoops q) 1) ∧
      Module.Finite R (subspaceHomology R (torus2InnerLoops q) 1) ∧
      Module.finrank R (subspaceHomology R (torus2InnerLoops q) 1) = m ∧
      (∀ d ≥ 2, IsZero (subspaceHomology R (torus2InnerLoops q) d)) := by
  refine subspaceHomology_fin_iUnion_circles_pid R (fun j ↦ torus2InnerLoop (q j))
    (fun j ↦ isClosed_torus2InnerLoop (q j)) ?_ (fun j ↦ torus2InnerLoopHomeomorph (q j))
  intro i j hij
  rw [Set.disjoint_left]
  intro f hfi hfj
  rw [mem_torus2InnerLoop_iff] at hfi hfj
  exact hij (hq (hfi.symm.trans hfj))

theorem torus2OuterLoops_homology_pid
    (R : Type) [CommRing R] [IsDomain R] [IsPrincipalIdealRing R]
    {n : ℕ} (p : Fin n → TopCat.sphere.{0} 1) (hp : Function.Injective p) :
    IsClosed (torus2OuterLoops p) ∧
      Module.Free R (subspaceHomology R (torus2OuterLoops p) 0) ∧
      Module.Finite R (subspaceHomology R (torus2OuterLoops p) 0) ∧
      Module.finrank R (subspaceHomology R (torus2OuterLoops p) 0) = n ∧
      Module.Free R (subspaceHomology R (torus2OuterLoops p) 1) ∧
      Module.Finite R (subspaceHomology R (torus2OuterLoops p) 1) ∧
      Module.finrank R (subspaceHomology R (torus2OuterLoops p) 1) = n ∧
      (∀ d ≥ 2, IsZero (subspaceHomology R (torus2OuterLoops p) d)) := by
  refine subspaceHomology_fin_iUnion_circles_pid R (fun i ↦ torus2OuterLoop (p i))
    (fun i ↦ isClosed_torus2OuterLoop (p i)) ?_ (fun i ↦ torus2OuterLoopHomeomorph (p i))
  intro i j hij
  rw [Set.disjoint_left]
  intro f hfi hfj
  rw [mem_torus2OuterLoop_iff] at hfi hfj
  exact hij (hp (hfi.symm.trans hfj))

theorem torus2InnerLoops_range_map_eq_fst
    (R : Type) [CommRing R] [IsDomain R] [IsPrincipalIdealRing R]
    {m : ℕ} (hm : 1 ≤ m) (q : Fin m → TopCat.sphere.{0} 1) (hq : Function.Injective q) :
    (LinearMap.range (subspaceInclusionHomologyMap R (torus2InnerLoops q) 1).hom).map
        (torus2H1ProjIsoPid R).toLinearMap =
      Submodule.prod ⊤ ⊥ := by
  let M := ModuleCat.of R R
  let F := (singularHomologyFunctor (ModuleCat.{0} R) 1).obj M
  let H1S1 := F.obj (TopCat.sphere.{0} 1)
  let A := torus2InnerLoops q
  let i₁ := subspaceInclusionHomologyMap R A 1
  let pr0 : torus2 ⟶ TopCat.sphere.{0} 1 := TopCat.ofHom ⟨fun f ↦ f 0, continuous_apply 0⟩
  let pr1 : torus2 ⟶ TopCat.sphere.{0} 1 := TopCat.ofHom ⟨fun f ↦ f 1, continuous_apply 1⟩
  let q₀ := q ⟨0, hm⟩
  let ein : TopCat.sphere.{0} 1 ⟶ TopCat.of A :=
    TopCat.ofHom ⟨fun x ↦ ⟨![x, q₀],
        Set.mem_iUnion.mpr ⟨⟨0, hm⟩, (mem_torus2InnerLoop_iff q₀ ![x, q₀]).mpr rfl⟩⟩,
      (continuous_pi fun i ↦ by
        fin_cases i <;> [exact continuous_id; exact continuous_const]).subtype_mk _⟩
  let inclA : TopCat.of A ⟶ torus2 := TopCat.ofHom (ContinuousMap.subtypeVal A)
  have hidIn : ein ≫ inclA ≫ pr0 = 𝟙 (TopCat.sphere.{0} 1) := by ext x; rfl
  have hconstIn : ein ≫ inclA ≫ pr1 =
      TopCat.ofHom ⟨fun _ ↦ q₀, continuous_const⟩ := by ext x; rfl
  have hpr1_zero : i₁ ≫ F.map pr1 = 0 := by
    have : T2Space (TopCat.sphere.{0} 1) := Homeomorph.ulift.symm.t2Space
    have hpts := subspaceHomology_finitePoints_pid R q hq
    have hZ : IsZero (subspaceHomology R (Set.range q) 1) := hpts.2.2.2.2.1 1 le_rfl
    let π : TopCat.of A ⟶ TopCat.of (Set.range q) :=
      TopCat.ofHom ⟨fun f ↦ ⟨f.1 1, by
        rcases Set.mem_iUnion.mp f.2 with ⟨j, hj⟩
        rw [mem_torus2InnerLoop_iff] at hj
        exact ⟨j, hj.symm⟩⟩,
        ((continuous_apply 1).comp continuous_subtype_val).subtype_mk fun f ↦ by
          rcases Set.mem_iUnion.mp f.2 with ⟨j, hj⟩
          rw [mem_torus2InnerLoop_iff] at hj
          exact ⟨j, hj.symm⟩⟩
    let jQ : TopCat.of (Set.range q) ⟶ TopCat.sphere.{0} 1 :=
      TopCat.ofHom (ContinuousMap.subtypeVal (Set.range q))
    have hfac : inclA ≫ pr1 = π ≫ jQ := by ext f; rfl
    have hiA : i₁ = F.map inclA := rfl
    rw [hiA, ← F.map_comp, hfac, F.map_comp, hZ.eq_of_src (F.map jQ) 0, Limits.comp_zero]
  ext ⟨u, v⟩
  constructor
  · rintro ⟨w, ⟨a, rfl⟩, h⟩
    have hv : (torus2H1ProjIsoPid R (i₁.hom a)).2 = 0 := by
      rw [torus2H1ProjIsoPid_apply]
      change (F.map pr1).hom (i₁.hom a) = 0
      simpa only [ModuleCat.hom_comp, ModuleCat.hom_zero, LinearMap.comp_apply,
        LinearMap.zero_apply] using
        congrArg (fun φ : subspaceHomology R A 1 ⟶ H1S1 ↦ φ.hom a) hpr1_zero
    have hv' : v = 0 := by
      have h2 : (torus2H1ProjIsoPid R (i₁.hom a)).2 = v := congrArg Prod.snd h
      rw [hv] at h2
      exact h2.symm
    exact ⟨trivial, hv'⟩
  · rintro ⟨_, hv⟩
    have hv0 : v = 0 := hv
    rw [hv0]
    let a : subspaceHomology R A 1 := (F.map ein).hom u
    refine ⟨i₁.hom a, ⟨a, rfl⟩, ?_⟩
    have hiA : i₁ = F.map inclA := rfl
    have h0 : F.map ein ≫ i₁ ≫ F.map pr0 = 𝟙 H1S1 := by
      rw [hiA, ← F.map_comp, ← F.map_comp, hidIn, F.map_id]
    have h1 : F.map ein ≫ i₁ ≫ F.map pr1 = 0 := by
      rw [hiA, ← F.map_comp, ← F.map_comp, hconstIn]
      exact singularHomologyFunctor_map_const_eq_zero (X := TopCat.sphere.{0} 1) R q₀ le_rfl
    have hp0 : (F.map pr0).hom (i₁.hom a) = u := by
      simpa only [Category.assoc, ModuleCat.hom_comp, ModuleCat.hom_id, LinearMap.comp_apply,
        LinearMap.id_apply] using congrArg (fun φ : H1S1 ⟶ H1S1 ↦ φ.hom u) h0
    have hp1 : (F.map pr1).hom (i₁.hom a) = 0 := by
      simpa only [Category.assoc, ModuleCat.hom_comp, ModuleCat.hom_zero, LinearMap.comp_apply,
        LinearMap.zero_apply] using congrArg (fun φ : H1S1 ⟶ H1S1 ↦ φ.hom u) h1
    change torus2H1ProjIsoPid R (i₁.hom a) = (u, 0)
    rw [torus2H1ProjIsoPid_apply]
    exact Prod.ext hp0 hp1

theorem torus2OuterLoops_range_map_eq_snd
    (R : Type) [CommRing R] [IsDomain R] [IsPrincipalIdealRing R]
    {n : ℕ} (hn : 1 ≤ n) (p : Fin n → TopCat.sphere.{0} 1) (hp : Function.Injective p) :
    (LinearMap.range (subspaceInclusionHomologyMap R (torus2OuterLoops p) 1).hom).map
        (torus2H1ProjIsoPid R).toLinearMap =
      Submodule.prod ⊥ ⊤ := by
  let M := ModuleCat.of R R
  let F := (singularHomologyFunctor (ModuleCat.{0} R) 1).obj M
  let H1S1 := F.obj (TopCat.sphere.{0} 1)
  let A := torus2OuterLoops p
  let i₁ := subspaceInclusionHomologyMap R A 1
  let pr0 : torus2 ⟶ TopCat.sphere.{0} 1 := TopCat.ofHom ⟨fun f ↦ f 0, continuous_apply 0⟩
  let pr1 : torus2 ⟶ TopCat.sphere.{0} 1 := TopCat.ofHom ⟨fun f ↦ f 1, continuous_apply 1⟩
  let p₀ := p ⟨0, hn⟩
  let eout : TopCat.sphere.{0} 1 ⟶ TopCat.of A :=
    TopCat.ofHom ⟨fun y ↦ ⟨![p₀, y],
        Set.mem_iUnion.mpr ⟨⟨0, hn⟩, (mem_torus2OuterLoop_iff p₀ ![p₀, y]).mpr rfl⟩⟩,
      (continuous_pi fun i ↦ by
        fin_cases i <;> [exact continuous_const; exact continuous_id]).subtype_mk _⟩
  let inclA : TopCat.of A ⟶ torus2 := TopCat.ofHom (ContinuousMap.subtypeVal A)
  have hconstOut : eout ≫ inclA ≫ pr0 =
      TopCat.ofHom ⟨fun _ ↦ p₀, continuous_const⟩ := by ext y; rfl
  have hidOut : eout ≫ inclA ≫ pr1 = 𝟙 (TopCat.sphere.{0} 1) := by ext y; rfl
  have hpr0_zero : i₁ ≫ F.map pr0 = 0 := by
    have : T2Space (TopCat.sphere.{0} 1) := Homeomorph.ulift.symm.t2Space
    have hpts := subspaceHomology_finitePoints_pid R p hp
    have hZ : IsZero (subspaceHomology R (Set.range p) 1) := hpts.2.2.2.2.1 1 le_rfl
    let π : TopCat.of A ⟶ TopCat.of (Set.range p) :=
      TopCat.ofHom ⟨fun f ↦ ⟨f.1 0, by
        rcases Set.mem_iUnion.mp f.2 with ⟨i, hi⟩
        rw [mem_torus2OuterLoop_iff] at hi
        exact ⟨i, hi.symm⟩⟩,
        ((continuous_apply 0).comp continuous_subtype_val).subtype_mk fun f ↦ by
          rcases Set.mem_iUnion.mp f.2 with ⟨i, hi⟩
          rw [mem_torus2OuterLoop_iff] at hi
          exact ⟨i, hi.symm⟩⟩
    let jP : TopCat.of (Set.range p) ⟶ TopCat.sphere.{0} 1 :=
      TopCat.ofHom (ContinuousMap.subtypeVal (Set.range p))
    have hfac : inclA ≫ pr0 = π ≫ jP := by ext f; rfl
    have hiA : i₁ = F.map inclA := rfl
    rw [hiA, ← F.map_comp, hfac, F.map_comp, hZ.eq_of_src (F.map jP) 0, Limits.comp_zero]
  ext ⟨u, v⟩
  constructor
  · rintro ⟨w, ⟨a, rfl⟩, h⟩
    have hu : (torus2H1ProjIsoPid R (i₁.hom a)).1 = 0 := by
      rw [torus2H1ProjIsoPid_apply]
      change (F.map pr0).hom (i₁.hom a) = 0
      simpa only [ModuleCat.hom_comp, ModuleCat.hom_zero, LinearMap.comp_apply,
        LinearMap.zero_apply] using
        congrArg (fun φ : subspaceHomology R A 1 ⟶ H1S1 ↦ φ.hom a) hpr0_zero
    have hu' : u = 0 := by
      have h1 : (torus2H1ProjIsoPid R (i₁.hom a)).1 = u := congrArg Prod.fst h
      rw [hu] at h1
      exact h1.symm
    exact ⟨hu', trivial⟩
  · rintro ⟨hu, _⟩
    have hu0 : u = 0 := hu
    rw [hu0]
    let a : subspaceHomology R A 1 := (F.map eout).hom v
    refine ⟨i₁.hom a, ⟨a, rfl⟩, ?_⟩
    have hiA : i₁ = F.map inclA := rfl
    have h0 : F.map eout ≫ i₁ ≫ F.map pr0 = 0 := by
      rw [hiA, ← F.map_comp, ← F.map_comp, hconstOut]
      exact singularHomologyFunctor_map_const_eq_zero (X := TopCat.sphere.{0} 1) R p₀ le_rfl
    have h1 : F.map eout ≫ i₁ ≫ F.map pr1 = 𝟙 H1S1 := by
      rw [hiA, ← F.map_comp, ← F.map_comp, hidOut, F.map_id]
    have hp0 : (F.map pr0).hom (i₁.hom a) = 0 := by
      simpa only [Category.assoc, ModuleCat.hom_comp, ModuleCat.hom_zero, LinearMap.comp_apply,
        LinearMap.zero_apply] using congrArg (fun φ : H1S1 ⟶ H1S1 ↦ φ.hom v) h0
    have hp1 : (F.map pr1).hom (i₁.hom a) = v := by
      simpa only [Category.assoc, ModuleCat.hom_comp, ModuleCat.hom_id, LinearMap.comp_apply,
        LinearMap.id_apply] using congrArg (fun φ : H1S1 ⟶ H1S1 ↦ φ.hom v) h1
    change torus2H1ProjIsoPid R (i₁.hom a) = (0, v)
    rw [torus2H1ProjIsoPid_apply]
    exact Prod.ext hp0 hp1

theorem torus2TrivialCircles_nonempty {n : ℕ} (hn : 1 ≤ n) :
    (torus2TrivialCircles n).Nonempty :=
  ⟨smallCircleFamilyMap 0 eastPoint, Set.mem_iUnion.mpr ⟨⟨0, hn⟩, eastPoint, rfl⟩⟩

theorem torus2InnerLoops_nonempty {m : ℕ} (hm : 1 ≤ m) (q : Fin m → TopCat.sphere.{0} 1) :
    (torus2InnerLoops q).Nonempty :=
  ⟨![eastPoint, q ⟨0, hm⟩], Set.mem_iUnion.mpr ⟨⟨0, hm⟩, (mem_torus2InnerLoop_iff _ _).mpr rfl⟩⟩

theorem torus2OuterLoops_nonempty {n : ℕ} (hn : 1 ≤ n) (p : Fin n → TopCat.sphere.{0} 1) :
    (torus2OuterLoops p).Nonempty :=
  ⟨![p ⟨0, hn⟩, eastPoint], Set.mem_iUnion.mpr ⟨⟨0, hn⟩, (mem_torus2OuterLoop_iff _ _).mpr rfl⟩⟩

/-- Concrete `(n, m)` geometric witness for Table 1 (`I_n ⨆ S¹_m`): `n` disjoint points and `m`
disjoint contractible circles in `T²`. -/
noncomputable def torus2Table1Witness (n m : ℕ) : Set torus2 :=
  torus2Points n ∪ torus2TrivialCircles m

theorem torus2Table1Witness_nonempty {n m : ℕ} (hnm : 1 ≤ n + m) :
    (torus2Table1Witness n m).Nonempty := by
  by_cases hn : 1 ≤ n
  · obtain ⟨x, hx⟩ := torus2Points_nonempty hn
    exact ⟨x, Or.inl hx⟩
  · have hm : 1 ≤ m := by omega
    obtain ⟨x, hx⟩ := torus2TrivialCircles_nonempty hm
    exact ⟨x, Or.inr hx⟩

private theorem table1_disjoint (n m : ℕ) :
    Disjoint (torus2Points n) (torus2TrivialCircles m) := by
  rw [Set.disjoint_left]
  intro f hf1 hf2
  have hn := torus2Points_coord0_neg hf1
  have hp := torus2TrivialCircles_coord_pos hf2 0
  linarith

theorem torus2Table1Witness_homology_pid
    (R : Type) [CommRing R] [IsDomain R] [IsPrincipalIdealRing R] (n m : ℕ) :
    Module.Free R (subspaceHomology R (torus2Table1Witness n m) 0) ∧
      Module.Finite R (subspaceHomology R (torus2Table1Witness n m) 0) ∧
      Module.finrank R (subspaceHomology R (torus2Table1Witness n m) 0) = n + m ∧
      Module.Free R (subspaceHomology R (torus2Table1Witness n m) 1) ∧
      Module.Finite R (subspaceHomology R (torus2Table1Witness n m) 1) ∧
      Module.finrank R (subspaceHomology R (torus2Table1Witness n m) 1) = m ∧
      (∀ d ≥ 2, IsZero (subspaceHomology R (torus2Table1Witness n m) d)) ∧
      subspaceInclusionHomologyMap R (torus2Table1Witness n m) 1 = 0 := by
  rcases torus2Points_homology_pid R n with ⟨hAcl, hA0fr, hA0f, hA0, hAZ, hAι⟩
  rcases torus2TrivialCircles_homology_pid R m with
    ⟨hBcl, hB0fr, hB0f, hB0, hB1fr, hB1f, hB1, hBZ, hBι⟩
  have hDisj := table1_disjoint n m
  have : Subsingleton (subspaceHomology R (torus2Points n) 1) :=
    ModuleCat.isZero_iff_subsingleton.mp (hAZ 1 le_rfl)
  have : Module.Free R (subspaceHomology R (torus2Points n) 0) := hA0fr
  have : Module.Finite R (subspaceHomology R (torus2Points n) 0) := hA0f
  have : Module.Free R (subspaceHomology R (torus2Points n) 1) := inferInstance
  have : Module.Finite R (subspaceHomology R (torus2Points n) 1) := inferInstance
  have : Module.Free R (subspaceHomology R (torus2TrivialCircles m) 0) := hB0fr
  have : Module.Finite R (subspaceHomology R (torus2TrivialCircles m) 0) := hB0f
  have : Module.Free R (subspaceHomology R (torus2TrivialCircles m) 1) := hB1fr
  have : Module.Finite R (subspaceHomology R (torus2TrivialCircles m) 1) := hB1f
  rcases subspaceHomology_union_pid R hAcl hBcl hDisj 0 with ⟨hu0fr, hu0f, hu0⟩
  rcases subspaceHomology_union_pid R hAcl hBcl hDisj 1 with ⟨hu1fr, hu1f, hu1⟩
  have hA1 : Module.finrank R (subspaceHomology R (torus2Points n) 1) = 0 :=
    Module.finrank_zero_of_subsingleton
  refine ⟨hu0fr, hu0f, ?_, hu1fr, hu1f, ?_, fun d hd ↦ ?_, ?_⟩
  · change Module.finrank R (subspaceHomology R (torus2Points n ∪ torus2TrivialCircles m) 0) =
      n + m
    rw [hu0, hA0, hB0]
  · change Module.finrank R (subspaceHomology R (torus2Points n ∪ torus2TrivialCircles m) 1) = m
    rw [hu1, hA1, hB1, zero_add]
  · exact isZero_subspaceHomology_union_of_isClosed_disjoint R hAcl hBcl hDisj d
      (hAZ d (by omega)) (hBZ d hd)
  · exact subspaceInclusionHomologyMap_union_eq_zero R hAcl hBcl hDisj hAι hBι

/-- Concrete `(n, m)` geometric witness for Table 2 (`S¹_n ⨆ S^{1,1}_m`): `n` disjoint
contractible circles and `m` disjoint inner loops in `T²`. -/
noncomputable def torus2Table2Witness (n m : ℕ) : Set torus2 :=
  torus2TrivialCircles n ∪ torus2InnerLoops (negCirclePoints m)

theorem torus2Table2Witness_nonempty (n : ℕ) {m : ℕ} (hm : 1 ≤ m) :
    (torus2Table2Witness n m).Nonempty := by
  obtain ⟨x, hx⟩ := torus2InnerLoops_nonempty hm (negCirclePoints m)
  exact ⟨x, Or.inr hx⟩

private theorem table2_disjoint (n m : ℕ) :
    Disjoint (torus2TrivialCircles n) (torus2InnerLoops (negCirclePoints m)) := by
  rw [Set.disjoint_left]
  intro f hf1 hf2
  have hp := torus2TrivialCircles_coord_pos hf1 1
  rcases Set.mem_iUnion.mp hf2 with ⟨k, hk⟩
  have hn : (f 1).down.1 0 < 0 := by
    rw [(mem_torus2InnerLoop_iff _ _).mp hk]
    exact negCirclePt_coord0_neg k.1
  linarith

theorem torus2Table2Witness_homology_pid
    (R : Type) [CommRing R] [IsDomain R] [IsPrincipalIdealRing R] (n m : ℕ) :
    Module.Free R (subspaceHomology R (torus2Table2Witness n m) 0) ∧
      Module.Finite R (subspaceHomology R (torus2Table2Witness n m) 0) ∧
      Module.finrank R (subspaceHomology R (torus2Table2Witness n m) 0) = n + m ∧
      Module.Free R (subspaceHomology R (torus2Table2Witness n m) 1) ∧
      Module.Finite R (subspaceHomology R (torus2Table2Witness n m) 1) ∧
      Module.finrank R (subspaceHomology R (torus2Table2Witness n m) 1) = n + m ∧
      (∀ d ≥ 2, IsZero (subspaceHomology R (torus2Table2Witness n m) d)) := by
  rcases torus2TrivialCircles_homology_pid R n with
    ⟨hAcl, hA0fr, hA0f, hA0, hA1fr, hA1f, hA1, hAZ, _⟩
  rcases torus2InnerLoops_homology_pid R (negCirclePoints m) (negCirclePoints_injective m) with
    ⟨hBcl, hB0fr, hB0f, hB0, hB1fr, hB1f, hB1, hBZ⟩
  have hDisj := table2_disjoint n m
  have : Module.Free R (subspaceHomology R (torus2TrivialCircles n) 0) := hA0fr
  have : Module.Finite R (subspaceHomology R (torus2TrivialCircles n) 0) := hA0f
  have : Module.Free R (subspaceHomology R (torus2TrivialCircles n) 1) := hA1fr
  have : Module.Finite R (subspaceHomology R (torus2TrivialCircles n) 1) := hA1f
  have : Module.Free R (subspaceHomology R (torus2InnerLoops (negCirclePoints m)) 0) := hB0fr
  have : Module.Finite R (subspaceHomology R (torus2InnerLoops (negCirclePoints m)) 0) := hB0f
  have : Module.Free R (subspaceHomology R (torus2InnerLoops (negCirclePoints m)) 1) := hB1fr
  have : Module.Finite R (subspaceHomology R (torus2InnerLoops (negCirclePoints m)) 1) := hB1f
  rcases subspaceHomology_union_pid R hAcl hBcl hDisj 0 with ⟨hu0fr, hu0f, hu0⟩
  rcases subspaceHomology_union_pid R hAcl hBcl hDisj 1 with ⟨hu1fr, hu1f, hu1⟩
  refine ⟨hu0fr, hu0f, ?_, hu1fr, hu1f, ?_, fun d hd ↦ ?_⟩
  · change Module.finrank R (subspaceHomology R
        (torus2TrivialCircles n ∪ torus2InnerLoops (negCirclePoints m)) 0) = n + m
    rw [hu0, hA0, hB0]
  · change Module.finrank R (subspaceHomology R
        (torus2TrivialCircles n ∪ torus2InnerLoops (negCirclePoints m)) 1) = n + m
    rw [hu1, hA1, hB1]
  · exact isZero_subspaceHomology_union_of_isClosed_disjoint R hAcl hBcl hDisj d
      (hAZ d hd) (hBZ d hd)

theorem torus2Table2Witness_range_map_eq_fst
    (R : Type) [CommRing R] [IsDomain R] [IsPrincipalIdealRing R]
    (n : ℕ) {m : ℕ} (hm : 1 ≤ m) :
    (LinearMap.range (subspaceInclusionHomologyMap R (torus2Table2Witness n m) 1).hom).map
        (torus2H1ProjIsoPid R).toLinearMap =
      Submodule.prod ⊤ ⊥ := by
  rcases torus2TrivialCircles_homology_pid R n with ⟨hAcl, _, _, _, _, _, _, _, hAι⟩
  rcases torus2InnerLoops_homology_pid R (negCirclePoints m) (negCirclePoints_injective m) with
    ⟨hBcl, _⟩
  change (LinearMap.range (subspaceInclusionHomologyMap R
      (torus2TrivialCircles n ∪ torus2InnerLoops (negCirclePoints m)) 1).hom).map
      (torus2H1ProjIsoPid R).toLinearMap = Submodule.prod ⊤ ⊥
  rw [range_subspaceInclusionHomologyMap_union_eq_right_of_left_zero R hAcl hBcl
    (table2_disjoint n m) hAι]
  exact torus2InnerLoops_range_map_eq_fst R hm (negCirclePoints m) (negCirclePoints_injective m)

end ParameterizedFamilies

end Papers.arxiv_2404_19710
