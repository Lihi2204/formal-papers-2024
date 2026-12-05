module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Kosio Beshkov, Gaute T. Einevoll, "A rank
   decomposition for the topological classification of neural representations", arXiv:2404.19710
   (v1), https://arxiv.org/abs/2404.19710. Original paper copyright (c) 2024 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Mathlib.Algebra.Exact.Basic
public import Mathlib.Algebra.Homology.ShortComplex.ModuleCat
public import Mathlib.LinearAlgebra.Dimension.DivisionRing
public import Mathlib.LinearAlgebra.Dimension.RankNullity
public import Papers.arxiv_2404_19710.RelativeHomology
public import TauCeti.AlgebraicTopology.Singular.MayerVietoris.Basic
public import TauCeti.AlgebraicTopology.Singular.MayerVietoris.Finrank
public import TauCeti.AlgebraicTopology.Singular.Sphere
public import TauCeti.AlgebraicTopology.Singular.Torus.Basic

/-!
# Classifying Spaces of $S^1$ and $T^2$ via Relative Singular Homology

This module formalizes Appendix Section 6.4 of Beshkov and Einevoll (`arXiv:2404.19710v1`) under
standard Lean axioms:

1. **Exact-sequence and clopen Mayer–Vietoris homology tools**: rank-nullity exactness helpers,
   vanishing singular homology of empty spaces (`isZero_singularHomology_of_isEmpty`), clopen
   disjoint-union biproduct decomposition (`subspaceHomology_union_iso_biprod`,
   `finrank_subspaceHomology_union_of_isClosed_disjoint`), and inclusion-map image rank behavior.
2. **Circle $S^1$ classifying space $[W]_{S^1}$ (Equations (12)–(14))**: Betti numbers of $S^1$,
   diagram chase `circle_relativeHomology_rank_of_disjoint_segments`, `circleClassifyingSpace`
   $= \{(0, n, 0, \dots) \mid n \ge 0\}$, and concrete singleton/full-space witnesses.
3. **Torus $T^2$ classifying space $[W]_{T^2}$ (Equation (15) and Tables 1–3)**: Betti numbers of
   $T^2$, master exact-sequence diagram chase `torus_relativeHomology_ranks_of_exact`, all three
   regimes of Equation (15) (`torus_eq15_case1_disks`, `torus_eq15_case2_trivialCircles`,
   `torus_eq15_case3_parallelLoops`), Tables 1–2 (including the Table 1 $(3, 1)$ repair from
   $(5\mathbb{Z}, \mathbb{Z})$ to $(5, 2)$), and the Table 3 distinction between a disjoint grid of
   $n$ inner and $m$ outer loops (`torus_table3_grid_of_homological`, yielding $(0, nm)$) versus a
   non-disjoint $1$-point bouquet $\bigvee_{n+m} S^1$ (`torus_table3_bouquet_of_homological`,
   yielding $(0, n + m - 1)$).

Concrete geometric witnesses on `torus2` (Table 1 `(3, 1)`, Table 2 `(1, 1)`, and Table 3
$1$-point bouquet `(1, 1)`) reside in `Papers.arxiv_2404_19710.TorusWitnesses`, while the full
disjoint grid `torus2Grid` and the $(2, 2)$ Table 3 counterexample reside in
`Papers.arxiv_2404_19710.TorusGrid`.

## Main declarations

* `Papers.arxiv_2404_19710.subspaceHomology`,
  `Papers.arxiv_2404_19710.subspaceInclusionHomologyMap`,
  `Papers.arxiv_2404_19710.subspaceH₁ImageRank`
* `Papers.arxiv_2404_19710.subspaceHomology_union_iso_biprod`,
  `Papers.arxiv_2404_19710.finrank_subspaceHomology_union_of_isClosed_disjoint`,
  `Papers.arxiv_2404_19710.subspaceH₁ImageRank_union_eq_right_of_left_zero`
* `Papers.arxiv_2404_19710.circleClassifyingSpace`,
  `Papers.arxiv_2404_19710.circleRankProfile`,
  `Papers.arxiv_2404_19710.circle_relativeHomologyRankProfile_of_homological`
* `Papers.arxiv_2404_19710.torus2`, `Papers.arxiv_2404_19710.torusRankProfile`,
  `Papers.arxiv_2404_19710.torus_relativeHomologyRankProfile_of_homological`
* `Papers.arxiv_2404_19710.torus_eq15_case1_disks`,
  `Papers.arxiv_2404_19710.torus_eq15_case2_trivialCircles`,
  `Papers.arxiv_2404_19710.torus_eq15_case3_parallelLoops`
* `Papers.arxiv_2404_19710.torus_table1_grid`,
  `Papers.arxiv_2404_19710.torus_table1_row3_col1_corrected`,
  `Papers.arxiv_2404_19710.torus_table2_grid`,
  `Papers.arxiv_2404_19710.torus_table3_grid_of_homological`,
  `Papers.arxiv_2404_19710.torus_table3_bouquet_of_homological`

## Source correspondence

* Appendix Section 6.4, Equations (12)–(14) (lines 390–412): `circleClassifyingSpace`,
  `circleRankProfile`, `circle_relativeHomology_rank_of_disjoint_segments`,
  `circle_relativeHomologyRankProfile_of_homological`,
  `relativeHomologyRankProfile_circle_singleton`, `relativeHomologyRankProfile_circle_univ`.
* Appendix Section 6.4, Equation (15) (lines 414–423): `torus2`, `torusRankProfile`,
  `torus_relativeHomology_ranks_of_exact`, `torus_relativeHomologyRankProfile_of_homological`,
  `torus_eq15_case1_disks`, `torus_eq15_case2_trivialCircles`, `torus_eq15_case3_parallelLoops`.
* Appendix Section 6.4, Tables 1–3 (lines 425–471): `torus_table1_disks_and_trivialCircles`,
  `torus_table1_grid`, `torus_table1_row3_col1_corrected`,
  `torus_table2_trivialCircles_and_innerLoops`, `torus_table2_grid`,
  `torus_table3_grid_of_homological`, `torus_table3_grid_table`,
  `torus_table3_bouquet_of_homological`, `torus_table3_bouquet_grid`.

## Formalization Notes

* Table 1 $(3, 1)$ entry (`main.tex:437`): corrected from $(5\mathbb{Z}, \mathbb{Z})$ to
  $(5, 2)$ (`torus_table1_row3_col1_corrected`, logged in `README.md#formalization-notes`).
* Table 3 disjoint-grid vs bouquet formula (`main.tex:425, 460–470`): disjoint parallel loops on
  $T^2$ yield $b_1(A) = nm + 1$ and $(0, nm)$ (`torus_table3_grid_of_homological`), whereas
  $(0, n + m - 1)$ requires a $1$-point bouquet $\bigvee_{n+m} S^1$
  (`torus_table3_bouquet_of_homological`, logged in `README.md#formalization-notes`).
-/

public section

namespace Papers.arxiv_2404_19710

open CategoryTheory Limits AlgebraicTopology

/-! ### 1. Exact-Sequence, Rank-Nullity, and Clopen Mayer–Vietoris Helpers -/

section SubspaceHomology

universe u

/-- Singular homology module $H_i(A; k)$ of a subspace $A \subseteq X$ with coefficients in
$k$. -/
noncomputable abbrev subspaceHomology (k : Type u) [CommRing k] {X : TopCat.{u}}
    (A : Set X) (i : ℕ) : ModuleCat.{u} k :=
  ((singularHomologyFunctor (ModuleCat.{u} k) i).obj (ModuleCat.of k k)).obj (TopCat.of A)

/-- Map $\iota_i^* : H_i(A; k) \to H_i(X; k)$ induced on singular homology by $A \hookrightarrow X$.
-/
noncomputable abbrev subspaceInclusionHomologyMap (k : Type u) [CommRing k] {X : TopCat.{u}}
    (A : Set X) (i : ℕ) :
    subspaceHomology k A i ⟶
      ((singularHomologyFunctor (ModuleCat.{u} k) i).obj (ModuleCat.of k k)).obj X :=
  SSet.homologyMap (TopCat.toSSet.map (TopPair.ofSubset A).map) (ModuleCat.of k k) i

/-- Rank $r_1 = \dim_K(\mathrm{im}\, \iota_1^*)$ of the image of $H_1(A; K)$ inside $H_1(X; K)$.
-/
noncomputable abbrev subspaceH₁ImageRank (K : Type u) [CommRing K] {X : TopCat.{u}}
    (A : Set X) : ℕ :=
  Module.finrank K (LinearMap.range (subspaceInclusionHomologyMap K A 1).hom)

end SubspaceHomology

section ShortComplexHelpers

universe v

/-- Exactness of $U \xrightarrow{f} V \xrightarrow{g} W$ in `ModuleCat.{v} K` implies
`Function.Exact f.hom g.hom`. -/
theorem function_exact_of_shortComplex_exact {K : Type*} [Ring K]
    {U V W : ModuleCat.{v} K} {f : U ⟶ V} {g : V ⟶ W} {hfg : f ≫ g = 0}
    (hS : (ShortComplex.mk f g hfg).Exact) : Function.Exact f.hom g.hom :=
  (LinearMap.exact_iff).mpr hS.moduleCat_range_eq_ker.symm

/-- In an exact short complex $U \xrightarrow{f} V \xrightarrow{g} W$ over a field $K$,
finite-dimensionality of $U$ and $W$ implies finite-dimensionality of $V$. -/
theorem module_finite_of_shortComplex_exact {K : Type*} [Field K]
    {U V W : ModuleCat.{v} K} {f : U ⟶ V} {g : V ⟶ W} {hfg : f ≫ g = 0}
    (hS : (ShortComplex.mk f g hfg).Exact) [Module.Finite K U] [Module.Finite K W] :
    Module.Finite K V := by
  have hrng_f : Module.Finite K (LinearMap.range f.hom) := Module.Finite.range f.hom
  have hker : Module.Finite K (LinearMap.ker g.hom) :=
    Module.Finite.equiv (LinearEquiv.ofEq _ _ hS.moduleCat_range_eq_ker)
  have hrng_g : Module.Finite K (LinearMap.range g.hom) := inferInstance
  have hquot : Module.Finite K (V ⧸ LinearMap.ker g.hom) :=
    Module.Finite.equiv g.hom.quotKerEquivRange.symm
  exact Module.Finite.of_submodule_quotient (LinearMap.ker g.hom)

/-- If $U$ is zero in an exact short complex $U \xrightarrow{f} V \xrightarrow{g} W$, then
$g$ is injective. -/
theorem injective_of_shortComplex_exact_of_isZero {K : Type*} [Ring K]
    {U V W : ModuleCat.{v} K} {f : U ⟶ V} {g : V ⟶ W} {hfg : f ≫ g = 0}
    (hS : (ShortComplex.mk f g hfg).Exact) (hU : IsZero U) : Function.Injective g.hom :=
  (ModuleCat.mono_iff_injective g).mp (hS.mono_g (hU.eq_of_src _ _))

/-- If $W$ is zero in an exact short complex $U \xrightarrow{f} V \xrightarrow{g} W$, then
$f$ is surjective. -/
theorem surjective_of_shortComplex_exact_of_isZero {K : Type*} [Ring K]
    {U V W : ModuleCat.{v} K} {f : U ⟶ V} {g : V ⟶ W} {hfg : f ≫ g = 0}
    (hS : (ShortComplex.mk f g hfg).Exact) (hW : IsZero W) : Function.Surjective f.hom :=
  (ModuleCat.epi_iff_surjective f).mp (hS.epi_f (hW.eq_of_tgt _ _))

/-- If both endpoints $U$ and $W$ are zero in an exact short complex, then $V$ is zero. -/
theorem isZero_of_shortComplex_exact_of_isZero {K : Type*} [Ring K]
    {U V W : ModuleCat.{v} K} {f : U ⟶ V} {g : V ⟶ W} {hfg : f ≫ g = 0}
    (hS : (ShortComplex.mk f g hfg).Exact) (hU : IsZero U) (hW : IsZero W) : IsZero V := by
  have : Subsingleton W := ModuleCat.isZero_iff_subsingleton.mp hW
  exact ModuleCat.isZero_iff_subsingleton.mpr
    (injective_of_shortComplex_exact_of_isZero hS hU).subsingleton

/-- If both endpoints $U$ and $W$ are zero in an exact short complex over a nontrivial ring $K$,
then $\dim_K V = 0$. -/
theorem finrank_eq_zero_of_shortComplex_exact_of_isZero {K : Type*} [Ring K] [Nontrivial K]
    {U V W : ModuleCat.{v} K} {f : U ⟶ V} {g : V ⟶ W} {hfg : f ≫ g = 0}
    (hS : (ShortComplex.mk f g hfg).Exact) (hU : IsZero U) (hW : IsZero W) :
    Module.finrank K V = 0 := by
  have : Subsingleton V :=
    ModuleCat.isZero_iff_subsingleton.mp (isZero_of_shortComplex_exact_of_isZero hS hU hW)
  exact Module.finrank_zero_of_subsingleton

end ShortComplexHelpers

section RankNullityHelpers

variable {K : Type*} [DivisionRing K]

private theorem finrank_range_add_finrank_ker {V W : Type*} [AddCommGroup V] [Module K V]
    [Module.Finite K V] [AddCommGroup W] [Module K W] (f : V →ₗ[K] W) :
    Module.finrank K (LinearMap.range f) + Module.finrank K (LinearMap.ker f) =
      Module.finrank K V := by
  rw [← f.quotKerEquivRange.finrank_eq, Submodule.finrank_quotient_add_finrank]

private theorem finrank_range_of_injective {V W : Type*} [AddCommGroup V] [Module K V]
    [AddCommGroup W] [Module K W] {f : V →ₗ[K] W} (hf : Function.Injective f) :
    Module.finrank K (LinearMap.range f) = Module.finrank K V :=
  (LinearEquiv.ofInjective f hf).finrank_eq.symm

private theorem finrank_range_of_surjective {V W : Type*} [AddCommGroup V] [Module K V]
    [AddCommGroup W] [Module K W] {f : V →ₗ[K] W} (hf : Function.Surjective f) :
    Module.finrank K (LinearMap.range f) = Module.finrank K W := by
  rw [LinearMap.range_eq_top.mpr hf, finrank_top]

private theorem finrank_eq_finrank_range_add_finrank_range_of_exact {U V W : Type*}
    [AddCommGroup U] [Module K U] [AddCommGroup V] [Module K V] [Module.Finite K V]
    [AddCommGroup W] [Module K W] {f : U →ₗ[K] V} {g : V →ₗ[K] W} (hfg : Function.Exact f g) :
    Module.finrank K V =
      Module.finrank K (LinearMap.range g) + Module.finrank K (LinearMap.range f) := by
  rw [← finrank_range_add_finrank_ker g, hfg.linearMap_ker_eq]

end RankNullityHelpers

section TopologicalHomologyHelpers

universe u

/-- The singular homology of an empty topological space vanishes in every degree $n \in \mathbb{N}$.
-/
theorem isZero_singularHomology_of_isEmpty {A : Type*} [Category A] [HasCoproducts.{u} A]
    [Abelian A] (R : A) {Y : TopCat.{u}} (hY : IsEmpty Y) (n : ℕ) :
    IsZero (((singularHomologyFunctor A n).obj R).obj Y) := by
  have : TotallyDisconnectedSpace Y := inferInstance
  rcases n with _ | k
  · have hinit : Limits.IsInitial (∐ fun _ : Y ↦ R) :=
      Limits.IsInitial.ofUniqueHom (fun Z ↦ Limits.Sigma.desc fun y ↦ hY.elim y)
        (fun Z m ↦ Limits.Sigma.hom_ext _ _ fun y ↦ hY.elim y)
    exact (Limits.IsInitial.isZero hinit).of_iso
      (singularHomologyFunctorZeroOfTotallyDisconnectedSpace A R Y)
  · exact isZero_singularHomologyFunctor_of_totallyDisconnectedSpace A (k + 1) R Y
      (Nat.succ_ne_zero k)

/-- When a space $Y$ is covered by two disjoint open (hence clopen) sets $U, V$, the Mayer–Vietoris
map $H_n(U; R) \oplus H_n(V; R) \to H_n(Y; R)$ is an isomorphism in every degree $n$. -/
theorem isIso_mayerVietorisFromBiprod_of_disjoint
    {A : Type*} [Category A] [HasCoproducts.{u} A] [Abelian A] (R : A)
    {Y : TopCat.{u}} {U V : Set Y} (hU : IsOpen U) (hV : IsOpen V)
    (hUV : U ∪ V = Set.univ) (hDisj : Disjoint U V) (n : ℕ) :
    IsIso (SSet.mayerVietorisFromBiprod R
      (TopCat.toSSet.map (TopCat.ofHom (ContinuousMap.subtypeVal U)))
      (TopCat.toSSet.map (TopCat.ofHom (ContinuousMap.subtypeVal V))) n) := by
  have hEmpty : IsEmpty (TopCat.of ↥(U ∩ V)) :=
    ⟨fun x ↦ Set.disjoint_left.mp hDisj x.2.1 x.2.2⟩
  have hZero : ∀ m, IsZero ((TopCat.toSSet.obj (TopCat.of ↥(U ∩ V))).homology R m) :=
    fun m ↦ isZero_singularHomology_of_isEmpty R hEmpty m
  have hExact₂ := TopCat.mayerVietoris_exact₂ R hU hV hUV n
  have hMono : Mono (SSet.mayerVietorisFromBiprod R
      (TopCat.toSSet.map (TopCat.ofHom (ContinuousMap.subtypeVal U)))
      (TopCat.toSSet.map (TopCat.ofHom (ContinuousMap.subtypeVal V))) n) :=
    hExact₂.mono_g ((hZero n).eq_of_src _ _)
  have hEpi : Epi (SSet.mayerVietorisFromBiprod R
      (TopCat.toSSet.map (TopCat.ofHom (ContinuousMap.subtypeVal U)))
      (TopCat.toSSet.map (TopCat.ofHom (ContinuousMap.subtypeVal V))) n) := by
    rcases n with _ | k
    · exact TopCat.epi_mayerVietorisFromBiprod_zero R hUV
    · exact (TopCat.mayerVietoris_exact₃ R hU hV hUV (k + 1) k).epi_f ((hZero k).eq_of_tgt _ _)
  exact isIso_of_mono_of_epi _

private def unionLeftHomeomorph {X : Type*} [TopologicalSpace X] {A B : Set X} :
    {y : ↥(A ∪ B) // y.1 ∈ A} ≃ₜ A where
  toFun y := ⟨y.1.1, y.2⟩
  invFun a := ⟨⟨a.1, Or.inl a.2⟩, a.2⟩
  left_inv y := by ext; rfl
  right_inv a := by ext; rfl
  continuous_toFun := (continuous_subtype_val.comp continuous_subtype_val).subtype_mk _
  continuous_invFun := (continuous_subtype_val.subtype_mk _).subtype_mk _

private def unionRightHomeomorph {X : Type*} [TopologicalSpace X] {A B : Set X} :
    {y : ↥(A ∪ B) // y.1 ∈ B} ≃ₜ B where
  toFun y := ⟨y.1.1, y.2⟩
  invFun b := ⟨⟨b.1, Or.inr b.2⟩, b.2⟩
  left_inv y := by ext; rfl
  right_inv b := by ext; rfl
  continuous_toFun := (continuous_subtype_val.comp continuous_subtype_val).subtype_mk _
  continuous_invFun := (continuous_subtype_val.subtype_mk _).subtype_mk _

private theorem isOpen_unionLeft_of_isClosed_disjoint {X : Type*} [TopologicalSpace X]
    {A B : Set X} (hB : IsClosed B) (hAB : Disjoint A B) :
    IsOpen {y : ↥(A ∪ B) | y.1 ∈ A} := by
  have hcompl : {y : ↥(A ∪ B) | y.1 ∈ A} = ({y : ↥(A ∪ B) | y.1 ∈ B})ᶜ := by
    ext y
    rcases y.2 with hyA | hyB
    · simp [hyA, Set.disjoint_left.mp hAB hyA]
    · simp [hyB, Set.disjoint_right.mp hAB hyB]
  rw [hcompl]
  exact (hB.preimage continuous_subtype_val).isOpen_compl

private theorem isOpen_unionRight_of_isClosed_disjoint {X : Type*} [TopologicalSpace X]
    {A B : Set X} (hA : IsClosed A) (hAB : Disjoint A B) :
    IsOpen {y : ↥(A ∪ B) | y.1 ∈ B} := by
  have hcompl : {y : ↥(A ∪ B) | y.1 ∈ B} = ({y : ↥(A ∪ B) | y.1 ∈ A})ᶜ := by
    ext y
    rcases y.2 with hyA | hyB
    · simp [hyA, Set.disjoint_left.mp hAB hyA]
    · simp [hyB, Set.disjoint_right.mp hAB hyB]
  rw [hcompl]
  exact (hA.preimage continuous_subtype_val).isOpen_compl

/-- Canonical isomorphism $H_n(A \cup B; K) \cong H_n(A; K) \oplus H_n(B; K)$ when $A, B \subseteq
X$ are disjoint closed subsets, together with the compatibility with inclusions into $X$. -/
private noncomputable def subspaceHomologyUnionBiprodIso
    (K : Type u) [CommRing K] {X : TopCat.{u}} {A B : Set X}
    (hA : IsClosed A) (hB : IsClosed B) (hAB : Disjoint A B) (n : ℕ) :
    subspaceHomology K A n ⊞ subspaceHomology K B n ≅ subspaceHomology K (A ∪ B) n := by
  let R := ModuleCat.of K K
  let Y := TopCat.of ↥(A ∪ B)
  let U : Set Y := {y : Y | y.1 ∈ A}
  let V : Set Y := {y : Y | y.1 ∈ B}
  have hU : IsOpen U := isOpen_unionLeft_of_isClosed_disjoint hB hAB
  have hV : IsOpen V := isOpen_unionRight_of_isClosed_disjoint hA hAB
  have hUV : U ∪ V = Set.univ := by
    ext y
    exact ⟨fun _ ↦ trivial, fun _ ↦ y.2⟩
  have hDisj : Disjoint U V := by
    rw [Set.disjoint_left]
    intro y hyU hyV
    exact Set.disjoint_left.mp hAB hyU hyV
  let eU : TopCat.of A ≅ TopCat.of U := TopCat.isoOfHomeo (unionLeftHomeomorph (A := A)).symm
  let eV : TopCat.of B ≅ TopCat.of V := TopCat.isoOfHomeo (unionRightHomeomorph (B := B)).symm
  let F := (singularHomologyFunctor (ModuleCat.{u} K) n).obj R
  let φU : subspaceHomology K A n ≅ subspaceHomology K U n := F.mapIso eU
  let φV : subspaceHomology K B n ≅ subspaceHomology K V n := F.mapIso eV
  let mv := SSet.mayerVietorisFromBiprod R
    (TopCat.toSSet.map (TopCat.ofHom (ContinuousMap.subtypeVal U)))
    (TopCat.toSSet.map (TopCat.ofHom (ContinuousMap.subtypeVal V))) n
  have hmv : IsIso mv := isIso_mayerVietorisFromBiprod_of_disjoint R hU hV hUV hDisj n
  exact biprod.mapIso φU φV ≪≫ @asIso _ _ _ _ mv hmv

private theorem subspaceHomologyUnionBiprodIso_hom_comp
    (K : Type u) [CommRing K] {X : TopCat.{u}} {A B : Set X}
    (hA : IsClosed A) (hB : IsClosed B) (hAB : Disjoint A B) (n : ℕ) :
    (subspaceHomologyUnionBiprodIso K hA hB hAB n).hom ≫ subspaceInclusionHomologyMap K (A ∪ B) n =
      biprod.desc (subspaceInclusionHomologyMap K A n) (subspaceInclusionHomologyMap K B n) := by
  let R := ModuleCat.of K K
  let Y := TopCat.of ↥(A ∪ B)
  let U : Set Y := {y : Y | y.1 ∈ A}
  let V : Set Y := {y : Y | y.1 ∈ B}
  let F := (singularHomologyFunctor (ModuleCat.{u} K) n).obj R
  let eU : TopCat.of A ≅ TopCat.of U := TopCat.isoOfHomeo (unionLeftHomeomorph (A := A)).symm
  let eV : TopCat.of B ≅ TopCat.of V := TopCat.isoOfHomeo (unionRightHomeomorph (B := B)).symm
  let mv : F.obj (TopCat.of U) ⊞ F.obj (TopCat.of V) ⟶ F.obj Y :=
    SSet.mayerVietorisFromBiprod R
      (TopCat.toSSet.map (TopCat.ofHom (ContinuousMap.subtypeVal U)))
      (TopCat.toSSet.map (TopCat.ofHom (ContinuousMap.subtypeVal V))) n
  have hInl : biprod.inl ≫ (subspaceHomologyUnionBiprodIso K hA hB hAB n).hom =
      F.map eU.hom ≫ F.map (TopCat.ofHom (ContinuousMap.subtypeVal U)) := by
    have hmv : biprod.inl ≫ mv = F.map (TopCat.ofHom (ContinuousMap.subtypeVal U)) :=
      SSet.inl_mayerVietorisFromBiprod R _ _ n
    exact (biprod.inl_map_assoc (F.map eU.hom) (F.map eV.hom) mv).trans
      (congrArg (F.map eU.hom ≫ ·) hmv)
  have hInr : biprod.inr ≫ (subspaceHomologyUnionBiprodIso K hA hB hAB n).hom =
      F.map eV.hom ≫ F.map (TopCat.ofHom (ContinuousMap.subtypeVal V)) := by
    have hmv : biprod.inr ≫ mv = F.map (TopCat.ofHom (ContinuousMap.subtypeVal V)) :=
      SSet.inr_mayerVietorisFromBiprod R _ _ n
    exact (biprod.inr_map_assoc (F.map eU.hom) (F.map eV.hom) mv).trans
      (congrArg (F.map eV.hom ≫ ·) hmv)
  have hinclA : subspaceInclusionHomologyMap K A n =
      F.map (TopCat.ofHom (ContinuousMap.subtypeVal A)) := by rfl
  have hinclB : subspaceInclusionHomologyMap K B n =
      F.map (TopCat.ofHom (ContinuousMap.subtypeVal B)) := by rfl
  have hinclAB : subspaceInclusionHomologyMap K (A ∪ B) n =
      F.map (TopCat.ofHom (ContinuousMap.subtypeVal (A ∪ B))) := by rfl
  apply biprod.hom_ext'
  · rw [biprod.inl_desc, ← Category.assoc, hInl, hinclAB, hinclA, Category.assoc,
      ← F.map_comp, ← F.map_comp]
    congr 1
  · rw [biprod.inr_desc, ← Category.assoc, hInr, hinclAB, hinclB, Category.assoc,
      ← F.map_comp, ← F.map_comp]
    congr 1

/-- For disjoint closed subsets $A, B \subseteq X$, $H_n(A \cup B; K) \cong H_n(A; K) \oplus
H_n(B; K)$ in every degree $n \in \mathbb{N}$. -/
noncomputable def subspaceHomology_union_iso_biprod
    (K : Type u) [CommRing K] {X : TopCat.{u}} {A B : Set X}
    (hA : IsClosed A) (hB : IsClosed B) (hAB : Disjoint A B) (n : ℕ) :
    subspaceHomology K (A ∪ B) n ≅ subspaceHomology K A n ⊞ subspaceHomology K B n :=
  (subspaceHomologyUnionBiprodIso K hA hB hAB n).symm

/-- For disjoint closed subsets $A, B \subseteq X$ with finite-dimensional singular homology over a
division ring $K$, $H_n(A \cup B; K)$ is finite-dimensional and
$\dim_K H_n(A \cup B; K) = \dim_K H_n(A; K) + \dim_K H_n(B; K)$. -/
theorem finrank_subspaceHomology_union_of_isClosed_disjoint
    (K : Type u) [Field K] {X : TopCat.{u}} {A B : Set X}
    (hA : IsClosed A) (hB : IsClosed B) (hAB : Disjoint A B) (n : ℕ)
    [Module.Finite K (subspaceHomology K A n)]
    [Module.Finite K (subspaceHomology K B n)] :
    Module.Finite K (subspaceHomology K (A ∪ B) n) ∧
      Module.finrank K (subspaceHomology K (A ∪ B) n) =
        Module.finrank K (subspaceHomology K A n) + Module.finrank K (subspaceHomology K B n) := by
  let iso := (subspaceHomology_union_iso_biprod K hA hB hAB n).trans
    (ModuleCat.biprodIsoProd (subspaceHomology K A n) (subspaceHomology K B n))
  have hfin : Module.Finite K (subspaceHomology K (A ∪ B) n) :=
    Module.Finite.equiv iso.symm.toLinearEquiv
  have hrank : Module.finrank K (subspaceHomology K (A ∪ B) n) =
      Module.finrank K (subspaceHomology K A n) + Module.finrank K (subspaceHomology K B n) := by
    rw [iso.toLinearEquiv.finrank_eq]
    exact Module.finrank_prod
  exact ⟨hfin, hrank⟩

/-- For disjoint closed subsets $A, B \subseteq X$, if both $H_n(A; K)$ and $H_n(B; K)$ vanish
then $H_n(A \cup B; K)$ vanishes as well. -/
theorem isZero_subspaceHomology_union_of_isClosed_disjoint
    (K : Type u) [CommRing K] {X : TopCat.{u}} {A B : Set X}
    (hA : IsClosed A) (hB : IsClosed B) (hAB : Disjoint A B) (n : ℕ)
    (hZA : IsZero (subspaceHomology K A n)) (hZB : IsZero (subspaceHomology K B n)) :
    IsZero (subspaceHomology K (A ∪ B) n) := by
  have : Subsingleton (subspaceHomology K A n) := ModuleCat.isZero_iff_subsingleton.mp hZA
  have : Subsingleton (subspaceHomology K B n) := ModuleCat.isZero_iff_subsingleton.mp hZB
  let iso := (subspaceHomology_union_iso_biprod K hA hB hAB n).trans
    (ModuleCat.biprodIsoProd (subspaceHomology K A n) (subspaceHomology K B n))
  exact ModuleCat.isZero_iff_subsingleton.mpr iso.toLinearEquiv.toEquiv.subsingleton

/-- For disjoint closed subsets $A, B \subseteq X$, if $\iota_1^* : H_1(A; K) \to H_1(X; K)$
and $\iota_1^* : H_1(B; K) \to H_1(X; K)$ are both zero, then $\iota_1^* : H_1(A \cup B; K) \to
H_1(X; K)$ is zero. -/
theorem subspaceInclusionHomologyMap_union_eq_zero
    (K : Type u) [CommRing K] {X : TopCat.{u}} {A B : Set X}
    (hA : IsClosed A) (hB : IsClosed B) (hAB : Disjoint A B)
    (hιA : subspaceInclusionHomologyMap K A 1 = 0)
    (hιB : subspaceInclusionHomologyMap K B 1 = 0) :
    subspaceInclusionHomologyMap K (A ∪ B) 1 = 0 := by
  let iso := subspaceHomologyUnionBiprodIso K hA hB hAB 1
  have hcomp : iso.hom ≫ subspaceInclusionHomologyMap K (A ∪ B) 1 = 0 := by
    rw [subspaceHomologyUnionBiprodIso_hom_comp, hιA, hιB]
    apply biprod.hom_ext' <;> simp
  calc
    subspaceInclusionHomologyMap K (A ∪ B) 1
        = iso.inv ≫ (iso.hom ≫ subspaceInclusionHomologyMap K (A ∪ B) 1) := by simp
    _ = iso.inv ≫ 0 := by rw [hcomp]
    _ = 0 := by simp

/-- For disjoint closed subsets $A, B \subseteq X$, if $\iota_1^* : H_1(A; K) \to H_1(X; K)$ is
zero, then $\mathrm{rank}(\mathrm{im}\, \iota_1^*|_{A \cup B}) =
\mathrm{rank}(\mathrm{im}\, \iota_1^*|_B)$. -/
theorem subspaceH₁ImageRank_union_eq_right_of_left_zero
    (K : Type u) [CommRing K] {X : TopCat.{u}} {A B : Set X}
    (hA : IsClosed A) (hB : IsClosed B) (hAB : Disjoint A B)
    (hιA : subspaceInclusionHomologyMap K A 1 = 0) :
    subspaceH₁ImageRank K (A ∪ B) = subspaceH₁ImageRank K B := by
  let iso := subspaceHomologyUnionBiprodIso K hA hB hAB 1
  have hcomp := subspaceHomologyUnionBiprodIso_hom_comp K hA hB hAB 1
  rw [hιA] at hcomp
  have hrng : LinearMap.range (subspaceInclusionHomologyMap K (A ∪ B) 1).hom =
      LinearMap.range (subspaceInclusionHomologyMap K B 1).hom := by
    ext y
    constructor
    · rintro ⟨x, rfl⟩
      let u := iso.inv.hom x
      have hdesc : (iso.hom ≫ subspaceInclusionHomologyMap K (A ∪ B) 1).hom u =
          (subspaceInclusionHomologyMap K (A ∪ B) 1).hom x := by
        change (iso.inv ≫ iso.hom ≫ subspaceInclusionHomologyMap K (A ∪ B) 1).hom x = _
        rw [iso.inv_hom_id_assoc]
      rw [← hdesc, hcomp]
      have htot : biprod.desc (0 : subspaceHomology K A 1 ⟶ _)
          (subspaceInclusionHomologyMap K B 1) =
          biprod.snd ≫ subspaceInclusionHomologyMap K B 1 := by
        apply biprod.hom_ext' <;> simp
      rw [htot]
      exact ⟨(biprod.snd : subspaceHomology K A 1 ⊞ subspaceHomology K B 1 ⟶ _).hom u, rfl⟩
    · rintro ⟨b, rfl⟩
      refine ⟨iso.hom.hom ((biprod.inr : _ ⟶ subspaceHomology K A 1 ⊞ _).hom b), ?_⟩
      change (biprod.inr ≫ iso.hom ≫ subspaceInclusionHomologyMap K (A ∪ B) 1).hom b = _
      rw [hcomp, biprod.inr_desc]
  change Module.finrank K (LinearMap.range (subspaceInclusionHomologyMap K (A ∪ B) 1).hom) =
    Module.finrank K (LinearMap.range (subspaceInclusionHomologyMap K B 1).hom)
  rw [hrng]

/-- Any contractible subspace $A \subseteq X$ has $b_0(A) = 1$, vanishing homology in degrees
$k \ge 1$, and zero inclusion map $\iota_1^* = 0$ on $H_1$. -/
theorem isZero_subspaceHomology_of_contractible
    (K : Type u) [Field K] {X : TopCat.{u}} (A : Set X) [ContractibleSpace A] :
    Module.Finite K (subspaceHomology K A 0) ∧
      Module.finrank K (subspaceHomology K A 0) = 1 ∧
      (∀ k ≥ 1, IsZero (subspaceHomology K A k)) ∧
      subspaceInclusionHomologyMap K A 1 = 0 := by
  refine ⟨inferInstance, ?_, ?_, ?_⟩
  · rw [ModuleCat.finrank_singularHomology_of_contractibleSpace]; simp [Module.finrank_self]
  · intro k hk
    exact TauCeti.isZero_singularHomologyFunctor_of_contractibleSpace
      (ModuleCat.of K K) (TopCat.of A) (by omega)
  · have hZ : IsZero (subspaceHomology K A 1) :=
      TauCeti.isZero_singularHomologyFunctor_of_contractibleSpace
        (ModuleCat.of K K) (TopCat.of A) one_ne_zero
    exact hZ.eq_of_src _ _

private theorem pair_degree_zero_exact_props
    (K : Type u) [Field K] {X : TopCat.{u}} [PathConnectedSpace X]
    (hX₀ : Module.finrank K (((singularHomologyFunctor (ModuleCat.{u} K) 0).obj
      (ModuleCat.of K K)).obj X) = 1)
    {A : Set X} (hA : A.Nonempty) (hfin : Module.Finite K (subspaceHomology K A 0)) :
    IsZero ((TopPair.ofSubset A).singularHomology (C := ModuleCat.{u} K)
      (ModuleCat.of K K) 0) ∧
      Function.Surjective (subspaceInclusionHomologyMap K A 0).hom ∧
      1 ≤ Module.finrank K (subspaceHomology K A 0) := by
  let P : TopPair.{u} := TopPair.ofSubset A
  let R : ModuleCat.{u} K := ModuleCat.of K K
  have : PathConnectedSpace P.fst := ‹PathConnectedSpace X›
  have : Nonempty P.snd := hA.to_subtype
  have hRel0 : IsZero (P.singularHomology (C := ModuleCat.{u} K) R 0) :=
    TopPair.isZero_singularHomology_zero P R
  let i₀ : subspaceHomology K A 0 ⟶
      ((singularHomologyFunctor (ModuleCat.{u} K) 0).obj R).obj X :=
    subspaceInclusionHomologyMap K A 0
  let j₀ : ((singularHomologyFunctor (ModuleCat.{u} K) 0).obj R).obj X ⟶
      (P.singularHomology (C := ModuleCat.{u} K) R 0 : ModuleCat.{u} K) :=
    P.singularHomologyπ R 0
  have hExS0 : (ShortComplex.mk i₀ j₀ (P.homologyMap_comp_singularHomologyπ R 0)).Exact :=
    P.singularHomology_exact_space R 0
  have hi₀ : Function.Surjective i₀.hom := surjective_of_shortComplex_exact_of_isZero hExS0 hRel0
  have hrng : Module.finrank K (LinearMap.range i₀.hom) = 1 := by
    rw [LinearMap.range_eq_top.mpr hi₀, finrank_top, hX₀]
  have hbd := i₀.hom.finrank_range_le
  rw [hrng] at hbd
  exact ⟨hRel0, hi₀, hbd⟩

private theorem pair_singularHomology_finite (K : Type u) [Field K] {X : TopCat.{u}} (A : Set X)
    (n : ℕ)
    [Module.Finite K (((singularHomologyFunctor (ModuleCat.{u} K) (n + 1)).obj
      (ModuleCat.of K K)).obj X)]
    [Module.Finite K (subspaceHomology K A n)] :
    Module.Finite K ((TopPair.ofSubset A).singularHomology (C := ModuleCat.{u} K)
      (ModuleCat.of K K) (n + 1)) := by
  let P : TopPair.{u} := TopPair.ofSubset A
  let R : ModuleCat.{u} K := ModuleCat.of K K
  let f : ((singularHomologyFunctor (ModuleCat.{u} K) (n + 1)).obj R).obj X ⟶
      (P.singularHomology (C := ModuleCat.{u} K) R (n + 1) : ModuleCat.{u} K) :=
    P.singularHomologyπ R (n + 1)
  let g : (P.singularHomology (C := ModuleCat.{u} K) R (n + 1) : ModuleCat.{u} K) ⟶
      subspaceHomology K A n :=
    P.singularHomologyδ R (n + 1) n
  exact module_finite_of_shortComplex_exact (f := f) (g := g)
    (P.singularHomology_exact_relative R (n + 1) n)

end TopologicalHomologyHelpers

/-! ### 2. Circle $S^1$ Homology and Representation Classifying Space $[W]_{S^1}$ (Eqs. (12)–(14))
-/

/-- Over any nontrivial commutative ring $k$, the singular homology groups of $S^1$ have ranks
$b_0(S^1) = 1$, $b_1(S^1) = 1$, and $b_i(S^1) = 0$ for $i \ge 2$. -/
theorem finrank_singularHomology_circle (k : Type) [CommRing k] [Nontrivial k] (i : ℕ) :
    Module.finrank k (((singularHomologyFunctor (ModuleCat.{0} k) i).obj
      (ModuleCat.of k k)).obj (TopCat.sphere.{0} 1)) =
      (if i = 1 then 1 else 0) + if i = 0 then 1 else 0 := by
  rw [ModuleCat.finrank_singularHomology_sphere, Module.finrank_self]

/-- Zeroth Betti number $b_0(S^1) = 1$. -/
theorem finrank_singularHomology_circle_zero (k : Type) [CommRing k] [Nontrivial k] :
    Module.finrank k (((singularHomologyFunctor (ModuleCat.{0} k) 0).obj
      (ModuleCat.of k k)).obj (TopCat.sphere.{0} 1)) = 1 := by
  rw [finrank_singularHomology_circle]; rfl

/-- First Betti number $b_1(S^1) = 1$. -/
theorem finrank_singularHomology_circle_one (k : Type) [CommRing k] [Nontrivial k] :
    Module.finrank k (((singularHomologyFunctor (ModuleCat.{0} k) 1).obj
      (ModuleCat.of k k)).obj (TopCat.sphere.{0} 1)) = 1 := by
  rw [finrank_singularHomology_circle]; rfl

/-- Higher Betti numbers $b_i(S^1) = 0$ for $i \ge 2$. -/
theorem finrank_singularHomology_circle_of_ge_two (k : Type) [CommRing k] [Nontrivial k]
    {i : ℕ} (hi : 2 ≤ i) :
    Module.finrank k (((singularHomologyFunctor (ModuleCat.{0} k) i).obj
      (ModuleCat.of k k)).obj (TopCat.sphere.{0} 1)) = 0 := by
  rw [finrank_singularHomology_circle]
  have h1 : i ≠ 1 := by omega
  have h0 : i ≠ 0 := by omega
  simp [h1, h0]

/-- The standard circle $S^1 = \mathrm{TopCat.sphere}\, 1$ is path-connected. -/
theorem pathConnectedSpace_circle : PathConnectedSpace (TopCat.sphere.{0} 1) := by
  change PathConnectedSpace (ULift (Metric.sphere (0 : EuclideanSpace ℝ (Fin 2)) 1))
  have hrank : 1 < Module.rank ℝ (EuclideanSpace ℝ (Fin 2)) := by
    rw [← Module.finrank_eq_rank, finrank_euclideanSpace_fin]; norm_num
  have hpc : PathConnectedSpace (Metric.sphere (0 : EuclideanSpace ℝ (Fin 2)) 1) :=
    isPathConnected_iff_pathConnectedSpace.mp (isPathConnected_sphere hrank 0 (by norm_num))
  exact Homeomorph.ulift.symm.pathConnectedSpace

/-- For any field $K$ and degree $i \ge 2$, the singular homology module $H_i(S^1; K)$ is zero. -/
theorem isZero_singularHomology_circle_of_ge_two (K : Type) [Field K] {i : ℕ} (hi : 2 ≤ i) :
    IsZero (((singularHomologyFunctor (ModuleCat.{0} K) i).obj
      (ModuleCat.of K K)).obj (TopCat.sphere.{0} 1)) :=
  ModuleCat.isZero_iff_subsingleton.mpr
    ((Module.finrank_eq_zero_iff_of_free K _).mp (finrank_singularHomology_circle_of_ge_two K hi))

/-- **Exact-sequence diagram chase for $(S^1, \Omega_0)$ with $n \ge 1$ disjoint segments**
(Equations (12)–(13)): in $0 \to H_1(S^1) \xrightarrow{j^*} H_1(S^1, \Omega_0)
\xrightarrow{\partial^*} H_0(\Omega_0) \xrightarrow{\iota^*} H_0(S^1) \to 0$ with
$\dim H_1(S^1) = 1$, $\dim H_0(\Omega_0) = n$, and $\dim H_0(S^1) = 1$, exactness forces
$\dim(\mathrm{im}\, j^*) = 1$, $\dim(\ker \iota^*) = n - 1$, $\dim(\mathrm{im}\, \partial^*) =
n - 1$, and $\dim H_1(S^1, \Omega_0) = n$. -/
theorem circle_relativeHomology_rank_of_disjoint_segments
    {K : Type*} [DivisionRing K] {H₁S1 H₁Rel H₀Ω H₀S1 : Type*}
    [AddCommGroup H₁S1] [Module K H₁S1] [AddCommGroup H₁Rel] [Module K H₁Rel]
    [Module.Finite K H₁Rel] [AddCommGroup H₀Ω] [Module K H₀Ω] [Module.Finite K H₀Ω]
    [AddCommGroup H₀S1] [Module K H₀S1]
    (jStar : H₁S1 →ₗ[K] H₁Rel) (dStar : H₁Rel →ₗ[K] H₀Ω) (iStar : H₀Ω →ₗ[K] H₀S1)
    (hj : Function.Injective jStar) (hExact1 : Function.Exact jStar dStar)
    (hExact0 : Function.Exact dStar iStar) (hi : Function.Surjective iStar)
    (hH₁S1 : Module.finrank K H₁S1 = 1) (hH₀S1 : Module.finrank K H₀S1 = 1)
    {n : ℕ} (hn : 1 ≤ n) (hH₀Ω : Module.finrank K H₀Ω = n) :
    Module.finrank K (LinearMap.range jStar) = 1 ∧
      Module.finrank K (LinearMap.ker iStar) = n - 1 ∧
      Module.finrank K (LinearMap.range dStar) = n - 1 ∧ Module.finrank K H₁Rel = n := by
  have him_j : Module.finrank K (LinearMap.range jStar) = 1 := by
    rw [finrank_range_of_injective hj, hH₁S1]
  have him_i : Module.finrank K (LinearMap.range iStar) = 1 := by
    rw [finrank_range_of_surjective hi, hH₀S1]
  have hrn_i := finrank_range_add_finrank_ker iStar
  rw [him_i, hH₀Ω] at hrn_i
  have hker_i : Module.finrank K (LinearMap.ker iStar) = n - 1 := by omega
  have him_d : Module.finrank K (LinearMap.range dStar) = n - 1 := by
    rw [← hExact0.linearMap_ker_eq, hker_i]
  have hrel := finrank_eq_finrank_range_add_finrank_range_of_exact hExact1
  rw [him_d, him_j] at hrel
  exact ⟨him_j, hker_i, him_d, by omega⟩

/-- The representation classifying space $[W]_{S^1} = \{(0, n, 0, 0, \dots) \mid n \ge 0\}$
(Equation (14)). -/
def circleClassifyingSpace : Set HomologyRankProfile :=
  {p | ∃ n : ℕ, p 0 = 0 ∧ p 1 = n ∧ ∀ i ≥ 2, p i = 0}

/-- The canonical rank profile $(0, n, 0, 0, \dots)$ in $[W]_{S^1}$. -/
def circleRankProfile (n : ℕ) : HomologyRankProfile
  | 0 => 0
  | 1 => n
  | _ + 2 => 0

@[simp] theorem circleRankProfile_zero (n : ℕ) : circleRankProfile n 0 = 0 := by rfl
@[simp] theorem circleRankProfile_one (n : ℕ) : circleRankProfile n 1 = n := by rfl
@[simp] theorem circleRankProfile_add_two (n k : ℕ) : circleRankProfile n (k + 2) = 0 := by rfl

theorem circleRankProfile_of_ge_two (n : ℕ) {i : ℕ} (hi : 2 ≤ i) :
    circleRankProfile n i = 0 := by
  obtain ⟨k, rfl⟩ : ∃ k, i = k + 2 := ⟨i - 2, by omega⟩
  rfl

/-- `circleClassifyingSpace` equals `Set.range circleRankProfile`. -/
theorem circleClassifyingSpace_eq_range :
    circleClassifyingSpace = Set.range circleRankProfile := by
  ext p
  simp only [circleClassifyingSpace, Set.mem_ofPred, Set.mem_range]
  refine ⟨fun ⟨n, h0, h1, hge⟩ ↦ ⟨n, ?_⟩, fun ⟨n, hn⟩ ↦ ⟨n, ?_⟩⟩
  · ext i; rcases i with _ | _ | k
    · exact h0.symm
    · exact h1.symm
    · exact (hge (k + 2) (by omega)).symm
  · subst hn; exact ⟨by rfl, by rfl, fun i hi ↦ circleRankProfile_of_ge_two n hi⟩

/-- **Relative homology rank profile of $(S^1, \Omega_0)$** (Equation (14)): for any nonempty
subspace $\Omega_0 \subseteq S^1$ with $b_0(\Omega_0) = n$ and $H_k(\Omega_0; K) = 0$ for
$k \ge 1$, the pair `TopPair.ofSubset Ω₀` satisfies $1 \le n$,
`relativeHomologyRankProfile K (TopCat.sphere 1) Ω₀ = circleRankProfile n`, and lies in
`circleClassifyingSpace`. -/
theorem circle_relativeHomologyRankProfile_of_homological
    (K : Type) [Field K] (Ω₀ : Set (TopCat.sphere.{0} 1)) (hΩ_ne : Ω₀.Nonempty) {n : ℕ}
    (hH₀fin : Module.Finite K (subspaceHomology K Ω₀ 0))
    (hH₀ : Module.finrank K (subspaceHomology K Ω₀ 0) = n)
    (hHpos : ∀ k ≥ 1, IsZero (subspaceHomology K Ω₀ k)) :
    1 ≤ n ∧
      relativeHomologyRankProfile K (TopCat.sphere.{0} 1) Ω₀ = circleRankProfile n ∧
      relativeHomologyRankProfile K (TopCat.sphere.{0} 1) Ω₀ ∈ circleClassifyingSpace := by
  let P : TopPair.{0} := TopPair.ofSubset Ω₀
  let R : ModuleCat.{0} K := ModuleCat.of K K
  have : PathConnectedSpace (TopCat.sphere.{0} 1) := pathConnectedSpace_circle
  rcases pair_degree_zero_exact_props K (finrank_singularHomology_circle_zero K) hΩ_ne hH₀fin with
    ⟨hRel0, hi₀, hle⟩
  rw [hH₀] at hle
  let rel1 : ModuleCat.{0} K := P.singularHomology (C := ModuleCat.{0} K) R 1
  let j₁ : ((singularHomologyFunctor (ModuleCat.{0} K) 1).obj R).obj (TopCat.sphere.{0} 1) ⟶
      rel1 := P.singularHomologyπ R 1
  let d₁ : rel1 ⟶ subspaceHomology K Ω₀ 0 := P.singularHomologyδ R 1 0
  let i₀ : subspaceHomology K Ω₀ 0 ⟶
      ((singularHomologyFunctor (ModuleCat.{0} K) 0).obj R).obj (TopCat.sphere.{0} 1) :=
    subspaceInclusionHomologyMap K Ω₀ 0
  have hExS1 : (ShortComplex.mk (subspaceInclusionHomologyMap K Ω₀ 1) j₁
      (P.homologyMap_comp_singularHomologyπ R 1)).Exact := P.singularHomology_exact_space R 1
  have hExRel1 : (ShortComplex.mk j₁ d₁ (P.singularHomologyπ_comp_singularHomologyδ R 1 0)).Exact :=
    P.singularHomology_exact_relative R 1 0
  have hExSub0 : (ShortComplex.mk d₁ i₀ (P.singularHomologyδ_comp R 1 0)).Exact :=
    P.singularHomology_exact_subspace R 1 0
  have hj : Function.Injective j₁.hom :=
    injective_of_shortComplex_exact_of_isZero hExS1 (hHpos 1 le_rfl)
  have hFinRel1 : Module.Finite K rel1 := pair_singularHomology_finite K Ω₀ 0
  have hRank1 := circle_relativeHomology_rank_of_disjoint_segments
    j₁.hom d₁.hom i₀.hom hj
    (function_exact_of_shortComplex_exact hExRel1)
    (function_exact_of_shortComplex_exact hExSub0)
    hi₀ (finrank_singularHomology_circle_one K) (finrank_singularHomology_circle_zero K) hle hH₀
  have hprof : relativeHomologyRankProfile K (TopCat.sphere.{0} 1) Ω₀ = circleRankProfile n := by
    ext i
    rw [relativeHomologyRankProfile_apply]
    rcases i with _ | _ | k
    · have : Subsingleton (P.singularHomology (C := ModuleCat.{0} K) R 0 : ModuleCat.{0} K) :=
        ModuleCat.isZero_iff_subsingleton.mp hRel0
      exact Module.finrank_zero_of_subsingleton
    · exact hRank1.2.2.2
    · exact finrank_eq_zero_of_shortComplex_exact_of_isZero
        (P.singularHomology_exact_relative R (k + 2) (k + 1))
        (isZero_singularHomology_circle_of_ge_two K (by omega)) (hHpos (k + 1) (by omega))
  refine ⟨hle, hprof, ?_⟩
  rw [hprof, circleClassifyingSpace_eq_range]; exact Set.mem_range_self n

/-- Concrete witness for $(S^1, \{p\})$ ($n = 1$): quotiening a single point of $S^1$ yields
relative homology rank profile `circleRankProfile 1 = (0, 1, 0, ...)`. -/
theorem relativeHomologyRankProfile_circle_singleton (K : Type) [Field K]
    (p : TopCat.sphere.{0} 1) :
    relativeHomologyRankProfile K (TopCat.sphere.{0} 1)
      ({p} : Set (TopCat.sphere.{0} 1)) = circleRankProfile 1 := by
  have : ContractibleSpace ({p} : Set (TopCat.sphere.{0} 1)) := inferInstance
  rcases isZero_subspaceHomology_of_contractible K ({p} : Set (TopCat.sphere.{0} 1)) with
    ⟨hH₀fin, hH₀, hHpos, _⟩
  exact (circle_relativeHomologyRankProfile_of_homological K {p} (Set.singleton_nonempty p)
    hH₀fin hH₀ hHpos).2.1

/-- When $\Omega_0 = S^1$ (the $n = 0$ degenerate case in Equation (14)), the relative homology
rank profile of $(S^1, S^1)$ equals `circleRankProfile 0 = (0, 0, 0, ...)`. -/
theorem relativeHomologyRankProfile_circle_univ (k : Type) [CommRing k] [Nontrivial k] :
    relativeHomologyRankProfile k (TopCat.sphere.{0} 1) Set.univ = circleRankProfile 0 := by
  ext i
  have hzero : IsZero (((TopPair.ofSubset (Set.univ : Set (TopCat.sphere.{0} 1))).singularHomology
      (C := ModuleCat.{0} k) (ModuleCat.of k k) i : ModuleCat.{0} k)) :=
    isZero_singularHomology_selfPair (TopCat.sphere.{0} 1) (ModuleCat.of k k) i
  have : Subsingleton (((TopPair.ofSubset (Set.univ : Set (TopCat.sphere.{0} 1))).singularHomology
      (C := ModuleCat.{0} k) (ModuleCat.of k k) i : ModuleCat.{0} k)) :=
    ModuleCat.isZero_iff_subsingleton.mp hzero
  rw [relativeHomologyRankProfile_apply, Module.finrank_zero_of_subsingleton]
  rcases i with _ | _ | _ <;> rfl

/-! ### 3. Torus $T^2$ Homology, Master Diagram Chase, Equation (15), and Tables 1–3 -/

/-- The 2-torus $T^2 = S^1 \times S^1$ modeled as `Fin 2 → TopCat.sphere.{0} 1`. -/
noncomputable abbrev torus2 : TopCat.{0} := TopCat.of (Fin 2 → TopCat.sphere.{0} 1)

/-- The 2-torus $T^2 = S^1 \times S^1$ is path-connected. -/
theorem pathConnectedSpace_torus2 : PathConnectedSpace torus2 := Pi.instPathConnectedSpace

/-- Over any nontrivial commutative ring $k$, the singular homology groups of $T^2$ have rank
$\binom{2}{i}$. -/
theorem finrank_singularHomology_torus2 (k : Type) [CommRing k] [Nontrivial k] (i : ℕ) :
    Module.finrank k (((singularHomologyFunctor (ModuleCat.{0} k) i).obj
      (ModuleCat.of k k)).obj torus2) = Nat.choose 2 i := by
  rw [ModuleCat.finrank_singularHomology_torus, Module.finrank_self, mul_one]; simp

/-- Zeroth Betti number $b_0(T^2) = 1$. -/
theorem finrank_singularHomology_torus2_zero (k : Type) [CommRing k] [Nontrivial k] :
    Module.finrank k (((singularHomologyFunctor (ModuleCat.{0} k) 0).obj
      (ModuleCat.of k k)).obj torus2) = 1 := by
  rw [finrank_singularHomology_torus2]; rfl

/-- First Betti number $b_1(T^2) = 2$. -/
theorem finrank_singularHomology_torus2_one (k : Type) [CommRing k] [Nontrivial k] :
    Module.finrank k (((singularHomologyFunctor (ModuleCat.{0} k) 1).obj
      (ModuleCat.of k k)).obj torus2) = 2 := by
  rw [finrank_singularHomology_torus2]; rfl

/-- Second Betti number $b_2(T^2) = 1$. -/
theorem finrank_singularHomology_torus2_two (k : Type) [CommRing k] [Nontrivial k] :
    Module.finrank k (((singularHomologyFunctor (ModuleCat.{0} k) 2).obj
      (ModuleCat.of k k)).obj torus2) = 1 := by
  rw [finrank_singularHomology_torus2]; rfl

/-- Higher Betti numbers $b_i(T^2) = 0$ for $i \ge 3$. -/
theorem finrank_singularHomology_torus2_of_ge_three (k : Type) [CommRing k] [Nontrivial k]
    {i : ℕ} (hi : 3 ≤ i) :
    Module.finrank k (((singularHomologyFunctor (ModuleCat.{0} k) i).obj
      (ModuleCat.of k k)).obj torus2) = 0 := by
  rw [finrank_singularHomology_torus2]; exact Nat.choose_eq_zero_of_lt (by omega)

/-- For any field $K$ and degree $i \ge 3$, the singular homology module $H_i(T^2; K)$ is zero. -/
theorem isZero_singularHomology_torus2_of_ge_three (K : Type) [Field K] {i : ℕ} (hi : 3 ≤ i) :
    IsZero (((singularHomologyFunctor (ModuleCat.{0} K) i).obj
      (ModuleCat.of K K)).obj torus2) :=
  ModuleCat.isZero_iff_subsingleton.mpr
    ((Module.finrank_eq_zero_iff_of_free K _).mp (finrank_singularHomology_torus2_of_ge_three K hi))

/-- **Master exact-sequence diagram chase for $(T^2, A)$**:
in $0 \to H_2(T^2) \xrightarrow{j_2^*} H_2(T^2, A) \xrightarrow{\partial_2^*} H_1(A)
\xrightarrow{\iota_1^*} H_1(T^2) \xrightarrow{j_1^*} H_1(T^2, A) \xrightarrow{\partial_1^*}
H_0(A) \xrightarrow{\iota_0^*} H_0(T^2) \to 0$ with $\dim H_0(A) = c \ge 1$, $\dim H_1(A) = b_1$,
and $r_1 = \dim(\mathrm{im}\, \iota_1^*)$, exactness forces $r_1 \le b_1$, $r_1 \le 2$,
$\dim H_1(T^2, A) = c + 1 - r_1$, and $\dim H_2(T^2, A) = 1 + (b_1 - r_1)$. -/
theorem torus_relativeHomology_ranks_of_exact
    {K : Type*} [DivisionRing K] {H₂T2 H₂Rel H₁A H₁T2 H₁Rel H₀A H₀T2 : Type*}
    [AddCommGroup H₂T2] [Module K H₂T2] [AddCommGroup H₂Rel] [Module K H₂Rel]
    [Module.Finite K H₂Rel] [AddCommGroup H₁A] [Module K H₁A] [Module.Finite K H₁A]
    [AddCommGroup H₁T2] [Module K H₁T2] [Module.Finite K H₁T2] [AddCommGroup H₁Rel]
    [Module K H₁Rel] [Module.Finite K H₁Rel] [AddCommGroup H₀A] [Module K H₀A]
    [Module.Finite K H₀A] [AddCommGroup H₀T2] [Module K H₀T2]
    (j₂ : H₂T2 →ₗ[K] H₂Rel) (d₂ : H₂Rel →ₗ[K] H₁A) (i₁ : H₁A →ₗ[K] H₁T2)
    (j₁ : H₁T2 →ₗ[K] H₁Rel) (d₁ : H₁Rel →ₗ[K] H₀A) (i₀ : H₀A →ₗ[K] H₀T2)
    (hj₂ : Function.Injective j₂) (hEx₂Rel : Function.Exact j₂ d₂)
    (hEx₁A : Function.Exact d₂ i₁) (hEx₁T2 : Function.Exact i₁ j₁)
    (hEx₁Rel : Function.Exact j₁ d₁) (hEx₀A : Function.Exact d₁ i₀)
    (hi₀ : Function.Surjective i₀) (hH₂T2 : Module.finrank K H₂T2 = 1)
    (hH₁T2 : Module.finrank K H₁T2 = 2) (hH₀T2 : Module.finrank K H₀T2 = 1)
    {c b₁ r₁ : ℕ} (hc : 1 ≤ c) (hH₀A : Module.finrank K H₀A = c)
    (hH₁A : Module.finrank K H₁A = b₁) (hr₁ : Module.finrank K (LinearMap.range i₁) = r₁) :
    r₁ ≤ b₁ ∧ r₁ ≤ 2 ∧
      Module.finrank K H₁Rel = c + 1 - r₁ ∧ Module.finrank K H₂Rel = 1 + (b₁ - r₁) := by
  have him_i₀ : Module.finrank K (LinearMap.range i₀) = 1 := by
    rw [finrank_range_of_surjective hi₀, hH₀T2]
  have hrn_i₀ := finrank_range_add_finrank_ker i₀
  rw [him_i₀, hH₀A] at hrn_i₀
  have him_d₁ : Module.finrank K (LinearMap.range d₁) = c - 1 := by
    rw [← hEx₀A.linearMap_ker_eq]; omega
  have hrn_j₁ := finrank_eq_finrank_range_add_finrank_range_of_exact hEx₁T2
  rw [hH₁T2, hr₁] at hrn_j₁
  have hrn_d₁ := finrank_eq_finrank_range_add_finrank_range_of_exact hEx₁Rel
  rw [him_d₁] at hrn_d₁
  have hrn_i₁ := finrank_eq_finrank_range_add_finrank_range_of_exact hEx₁A
  rw [hH₁A, hr₁] at hrn_i₁
  have him_j₂ : Module.finrank K (LinearMap.range j₂) = 1 := by
    rw [finrank_range_of_injective hj₂, hH₂T2]
  have hrn_d₂ := finrank_eq_finrank_range_add_finrank_range_of_exact hEx₂Rel
  rw [him_j₂] at hrn_d₂
  exact ⟨by omega, by omega, by omega, by omega⟩

/-- Full relative homology rank profile $(0, c + 1 - r_1, 1 + (b_1 - r_1), 0, \dots)$ of
$(T^2, A)$. -/
def torusRankProfile (c b₁ r₁ : ℕ) : HomologyRankProfile
  | 0 => 0
  | 1 => c + 1 - r₁
  | 2 => 1 + (b₁ - r₁)
  | _ + 3 => 0

@[simp] theorem torusRankProfile_zero (c b₁ r₁ : ℕ) : torusRankProfile c b₁ r₁ 0 = 0 := by rfl
@[simp] theorem torusRankProfile_one (c b₁ r₁ : ℕ) :
    torusRankProfile c b₁ r₁ 1 = c + 1 - r₁ := by rfl
@[simp] theorem torusRankProfile_two (c b₁ r₁ : ℕ) :
    torusRankProfile c b₁ r₁ 2 = 1 + (b₁ - r₁) := by rfl
@[simp] theorem torusRankProfile_add_three (c b₁ r₁ k : ℕ) :
    torusRankProfile c b₁ r₁ (k + 3) = 0 := by rfl

theorem torusRankProfile_of_ge_three (c b₁ r₁ : ℕ) {i : ℕ} (hi : 3 ≤ i) :
    torusRankProfile c b₁ r₁ i = 0 := by
  obtain ⟨k, rfl⟩ : ∃ k, i = k + 3 := ⟨i - 3, by omega⟩
  rfl

/-- **Relative homology rank profile of $(T^2, A)$**: for nonempty $A \subseteq T^2$ with
$b_0(A) = c$, $b_1(A) = b_1$, $H_k(A; K) = 0$ for $k \ge 2$, and $r_1 =
\mathrm{rank}(\mathrm{im}\,\iota_1^*)$, `TopPair.ofSubset A` satisfies $1 \le c$, $r_1 \le b_1$,
$r_1 \le 2$, and `relativeHomologyRankProfile K torus2 A = torusRankProfile c b₁ r₁`. -/
theorem torus_relativeHomologyRankProfile_of_homological
    (K : Type) [Field K] (A : Set torus2) (hA_ne : A.Nonempty) {c b₁ : ℕ}
    (hH₀fin : Module.Finite K (subspaceHomology K A 0))
    (hH₀ : Module.finrank K (subspaceHomology K A 0) = c)
    (hH₁fin : Module.Finite K (subspaceHomology K A 1))
    (hH₁ : Module.finrank K (subspaceHomology K A 1) = b₁)
    (hHge2 : ∀ k ≥ 2, IsZero (subspaceHomology K A k)) :
    let r₁ := subspaceH₁ImageRank K A
    1 ≤ c ∧ r₁ ≤ b₁ ∧ r₁ ≤ 2 ∧
      relativeHomologyRankProfile K torus2 A = torusRankProfile c b₁ r₁ := by
  let P : TopPair.{0} := TopPair.ofSubset A
  let R : ModuleCat.{0} K := ModuleCat.of K K
  have : PathConnectedSpace torus2 := pathConnectedSpace_torus2
  rcases pair_degree_zero_exact_props K (finrank_singularHomology_torus2_zero K) hA_ne hH₀fin with
    ⟨hRel0, hi₀, hc⟩
  rw [hH₀] at hc
  let rel2 : ModuleCat.{0} K := P.singularHomology (C := ModuleCat.{0} K) R 2
  let rel1 : ModuleCat.{0} K := P.singularHomology (C := ModuleCat.{0} K) R 1
  let j₂ : ((singularHomologyFunctor (ModuleCat.{0} K) 2).obj R).obj torus2 ⟶ rel2 :=
    P.singularHomologyπ R 2
  let d₂ : rel2 ⟶ subspaceHomology K A 1 := P.singularHomologyδ R 2 1
  let i₁ : subspaceHomology K A 1 ⟶
      ((singularHomologyFunctor (ModuleCat.{0} K) 1).obj R).obj torus2 :=
    subspaceInclusionHomologyMap K A 1
  let j₁ : ((singularHomologyFunctor (ModuleCat.{0} K) 1).obj R).obj torus2 ⟶ rel1 :=
    P.singularHomologyπ R 1
  let d₁ : rel1 ⟶ subspaceHomology K A 0 := P.singularHomologyδ R 1 0
  let i₀ : subspaceHomology K A 0 ⟶
      ((singularHomologyFunctor (ModuleCat.{0} K) 0).obj R).obj torus2 :=
    subspaceInclusionHomologyMap K A 0
  have hExS2 : (ShortComplex.mk (subspaceInclusionHomologyMap K A 2) j₂
      (P.homologyMap_comp_singularHomologyπ R 2)).Exact := P.singularHomology_exact_space R 2
  have hExRel2 : (ShortComplex.mk j₂ d₂ (P.singularHomologyπ_comp_singularHomologyδ R 2 1)).Exact :=
    P.singularHomology_exact_relative R 2 1
  have hExSub1 : (ShortComplex.mk d₂ i₁ (P.singularHomologyδ_comp R 2 1)).Exact :=
    P.singularHomology_exact_subspace R 2 1
  have hExS1 : (ShortComplex.mk i₁ j₁ (P.homologyMap_comp_singularHomologyπ R 1)).Exact :=
    P.singularHomology_exact_space R 1
  have hExRel1 : (ShortComplex.mk j₁ d₁ (P.singularHomologyπ_comp_singularHomologyδ R 1 0)).Exact :=
    P.singularHomology_exact_relative R 1 0
  have hExSub0 : (ShortComplex.mk d₁ i₀ (P.singularHomologyδ_comp R 1 0)).Exact :=
    P.singularHomology_exact_subspace R 1 0
  have hj₂ : Function.Injective j₂.hom :=
    injective_of_shortComplex_exact_of_isZero hExS2 (hHge2 2 le_rfl)
  have hFinRel2 : Module.Finite K rel2 := pair_singularHomology_finite K A 1
  have hFinRel1 : Module.Finite K rel1 := pair_singularHomology_finite K A 0
  have hRanks := torus_relativeHomology_ranks_of_exact
    j₂.hom d₂.hom i₁.hom j₁.hom d₁.hom i₀.hom hj₂
    (function_exact_of_shortComplex_exact hExRel2) (function_exact_of_shortComplex_exact hExSub1)
    (function_exact_of_shortComplex_exact hExS1) (function_exact_of_shortComplex_exact hExRel1)
    (function_exact_of_shortComplex_exact hExSub0) hi₀
    (finrank_singularHomology_torus2_two K) (finrank_singularHomology_torus2_one K)
    (finrank_singularHomology_torus2_zero K) hc hH₀ hH₁ rfl
  refine ⟨hc, hRanks.1, hRanks.2.1, ?_⟩
  ext i
  rw [relativeHomologyRankProfile_apply]
  rcases i with _ | _ | _ | k
  · have : Subsingleton (P.singularHomology (C := ModuleCat.{0} K) R 0 : ModuleCat.{0} K) :=
      ModuleCat.isZero_iff_subsingleton.mp hRel0
    exact Module.finrank_zero_of_subsingleton
  · exact hRanks.2.2.1
  · exact hRanks.2.2.2
  · exact finrank_eq_zero_of_shortComplex_exact_of_isZero
      (P.singularHomology_exact_relative R (k + 3) (k + 2))
      (isZero_singularHomology_torus2_of_ge_three K (by omega)) (hHge2 (k + 2) (by omega))

/-- **Case 1 of Equation (15) ($n \ge 1$ disjoint copies of $I^2$)**:
for nonempty $A \subseteq T^2$ with $b_0(A) = n$ and $H_k(A; K) = 0$ for $k \ge 1$, $b_1(A) = 0$
forces $r_1 = 0$, giving profile $(0, n + 1, 1, 0, \dots)$. -/
theorem torus_eq15_case1_disks (K : Type) [Field K] (A : Set torus2) (hA_ne : A.Nonempty)
    {n : ℕ} (hH₀fin : Module.Finite K (subspaceHomology K A 0))
    (hH₀ : Module.finrank K (subspaceHomology K A 0) = n)
    (hHpos : ∀ k ≥ 1, IsZero (subspaceHomology K A k)) :
    1 ≤ n ∧ relativeHomologyRankProfile K torus2 A = torusRankProfile n 0 0 ∧
      (relativeHomologyRankProfile K torus2 A 1,
        relativeHomologyRankProfile K torus2 A 2) = (n + 1, 1) := by
  have : Subsingleton (subspaceHomology K A 1) :=
    ModuleCat.isZero_iff_subsingleton.mp (hHpos 1 le_rfl)
  have hH₁fin : Module.Finite K (subspaceHomology K A 1) := Module.Finite.of_finite
  have hH₁ : Module.finrank K (subspaceHomology K A 1) = 0 := Module.finrank_zero_of_subsingleton
  rcases torus_relativeHomologyRankProfile_of_homological K A hA_ne
      hH₀fin hH₀ hH₁fin hH₁ (fun k hk ↦ hHpos k (by omega)) with
    ⟨hn, hr₁0, _, hprof⟩
  have hr₁_eq : subspaceH₁ImageRank K A = 0 := by omega
  rw [hr₁_eq] at hprof
  refine ⟨hn, hprof, ?_⟩; rw [hprof]; rfl

section

universe u

theorem finrank_range_subspaceInclusionHomologyMap_eq_zero
    (K : Type u) [Field K] {X : TopCat.{u}} (A : Set X)
    (hι₁ : subspaceInclusionHomologyMap K A 1 = 0) :
    subspaceH₁ImageRank K A = 0 := by
  have hhom : (subspaceInclusionHomologyMap K A 1).hom = 0 := congrArg ModuleCat.Hom.hom hι₁
  change Module.finrank K (LinearMap.range (subspaceInclusionHomologyMap K A 1).hom) = 0
  rw [hhom, LinearMap.range_zero, finrank_bot]

end

/-- **Case 2 of Equation (15) ($n \ge 1$ disjoint copies of trivial loops $S^1$)**:
for nonempty $A \subseteq T^2$ with $b_0(A) = n$, $b_1(A) = n$, $H_k(A; K) = 0$ for $k \ge 2$, and
$\iota_1^* = 0$, the relative homology rank profile is $(0, n + 1, n + 1, 0, \dots)$. -/
theorem torus_eq15_case2_trivialCircles (K : Type) [Field K] (A : Set torus2)
    (hA_ne : A.Nonempty) {n : ℕ} (hH₀fin : Module.Finite K (subspaceHomology K A 0))
    (hH₀ : Module.finrank K (subspaceHomology K A 0) = n)
    (hH₁fin : Module.Finite K (subspaceHomology K A 1))
    (hH₁ : Module.finrank K (subspaceHomology K A 1) = n)
    (hHge2 : ∀ k ≥ 2, IsZero (subspaceHomology K A k))
    (hι₁ : subspaceInclusionHomologyMap K A 1 = 0) :
    1 ≤ n ∧ relativeHomologyRankProfile K torus2 A = torusRankProfile n n 0 ∧
      (relativeHomologyRankProfile K torus2 A 1,
        relativeHomologyRankProfile K torus2 A 2) = (n + 1, n + 1) := by
  rcases torus_relativeHomologyRankProfile_of_homological K A hA_ne
      hH₀fin hH₀ hH₁fin hH₁ hHge2 with ⟨hn, _, _, hprof⟩
  rw [finrank_range_subspaceInclusionHomologyMap_eq_zero K A hι₁] at hprof
  refine ⟨hn, hprof, ?_⟩; rw [hprof]; simp [Nat.add_comm 1 n]

/-- **Case 3 of Equation (15) ($n \ge 1$ disjoint copies of outer xor inner loops $S^1$)**:
for nonempty $A \subseteq T^2$ with $b_0(A) = n$, $b_1(A) = n$, $H_k(A; K) = 0$ for $k \ge 2$, and
$r_1 = 1$, we have $1 \le n$ and profile $(0, n, n, 0, \dots)$. -/
theorem torus_eq15_case3_parallelLoops (K : Type) [Field K] (A : Set torus2)
    (hA_ne : A.Nonempty) {n : ℕ} (hH₀fin : Module.Finite K (subspaceHomology K A 0))
    (hH₀ : Module.finrank K (subspaceHomology K A 0) = n)
    (hH₁fin : Module.Finite K (subspaceHomology K A 1))
    (hH₁ : Module.finrank K (subspaceHomology K A 1) = n)
    (hHge2 : ∀ k ≥ 2, IsZero (subspaceHomology K A k)) (hr₁ : subspaceH₁ImageRank K A = 1) :
    1 ≤ n ∧ relativeHomologyRankProfile K torus2 A = torusRankProfile n n 1 ∧
      (relativeHomologyRankProfile K torus2 A 1,
        relativeHomologyRankProfile K torus2 A 2) = (n, n) := by
  rcases torus_relativeHomologyRankProfile_of_homological K A hA_ne
      hH₀fin hH₀ hH₁fin hH₁ hHge2 with ⟨hn, _, _, hprof⟩
  rw [hr₁] at hprof
  refine ⟨hn, hprof, ?_⟩
  rw [hprof, torusRankProfile_one, torusRankProfile_two]
  exact Prod.ext (by omega) (by omega)

/-- **Table 1 ($I_n \bigsqcup S^1_m$, $n$ disks and $m$ trivial circles)**:
for nonempty $A \subseteq T^2$ with $b_0(A) = n + m$, $b_1(A) = m$, $H_k(A; K) = 0$ for $k \ge 2$,
and $\iota_1^* = 0$, the profile is `torusRankProfile (n + m) m 0` with $(H_1, H_2) =
(n + m + 1, m + 1)$. -/
theorem torus_table1_disks_and_trivialCircles (K : Type) [Field K] (A : Set torus2)
    (hA_ne : A.Nonempty) (n m : ℕ) (hH₀fin : Module.Finite K (subspaceHomology K A 0))
    (hH₀ : Module.finrank K (subspaceHomology K A 0) = n + m)
    (hH₁fin : Module.Finite K (subspaceHomology K A 1))
    (hH₁ : Module.finrank K (subspaceHomology K A 1) = m)
    (hHge2 : ∀ k ≥ 2, IsZero (subspaceHomology K A k))
    (hι₁ : subspaceInclusionHomologyMap K A 1 = 0) :
    1 ≤ n + m ∧ relativeHomologyRankProfile K torus2 A = torusRankProfile (n + m) m 0 ∧
      (relativeHomologyRankProfile K torus2 A 1,
        relativeHomologyRankProfile K torus2 A 2) = (n + m + 1, m + 1) := by
  rcases torus_relativeHomologyRankProfile_of_homological K A hA_ne
      hH₀fin hH₀ hH₁fin hH₁ hHge2 with ⟨hnm, _, _, hprof⟩
  rw [finrank_range_subspaceInclusionHomologyMap_eq_zero K A hι₁] at hprof
  refine ⟨hnm, hprof, ?_⟩; rw [hprof]; simp [Nat.add_comm 1 m]

/-- Verification of all 9 cells $(n, m) \in \{1, 2, 3\}^2$ of Table 1 on `TopPair.ofSubset A`,
with the corrected $(n, m) = (3, 1)$ entry $(5, 2)$. -/
theorem torus_table1_grid (K : Type) [Field K] :
    let Cell (n m b₁ b₂ : ℕ) : Prop :=
      ∀ A : Set torus2, A.Nonempty → Module.Finite K (subspaceHomology K A 0) →
        Module.finrank K (subspaceHomology K A 0) = n + m →
        Module.Finite K (subspaceHomology K A 1) →
        Module.finrank K (subspaceHomology K A 1) = m →
        (∀ k ≥ 2, IsZero (subspaceHomology K A k)) → subspaceInclusionHomologyMap K A 1 = 0 →
        relativeHomologyRankProfile K torus2 A = torusRankProfile (n + m) m 0 ∧
          (relativeHomologyRankProfile K torus2 A 1,
            relativeHomologyRankProfile K torus2 A 2) = (b₁, b₂)
    Cell 1 1 3 2 ∧ Cell 1 2 4 3 ∧ Cell 1 3 5 4 ∧ Cell 2 1 4 2 ∧ Cell 2 2 5 3 ∧
      Cell 2 3 6 4 ∧ Cell 3 1 5 2 ∧ Cell 3 2 6 3 ∧ Cell 3 3 7 4 := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
    exact fun A hA h0f h0 h1f h1 h2 hι ↦
      have h := (torus_table1_disks_and_trivialCircles K A hA _ _ h0f h0 h1f h1 h2 hι).2
      ⟨h.1, by rw [h.2]⟩

/-- Corrected $(n, m) = (3, 1)$ cell of Table 1: $(H_1, H_2) = (5, 2) \ne (5, 1)$. -/
theorem torus_table1_row3_col1_corrected (K : Type) [Field K] (A : Set torus2)
    (hA_ne : A.Nonempty) (hH₀fin : Module.Finite K (subspaceHomology K A 0))
    (hH₀ : Module.finrank K (subspaceHomology K A 0) = 3 + 1)
    (hH₁fin : Module.Finite K (subspaceHomology K A 1))
    (hH₁ : Module.finrank K (subspaceHomology K A 1) = 1)
    (hHge2 : ∀ k ≥ 2, IsZero (subspaceHomology K A k))
    (hι₁ : subspaceInclusionHomologyMap K A 1 = 0) :
    relativeHomologyRankProfile K torus2 A = torusRankProfile (3 + 1) 1 0 ∧
      (relativeHomologyRankProfile K torus2 A 1,
        relativeHomologyRankProfile K torus2 A 2) = (5, 2) ∧
      (relativeHomologyRankProfile K torus2 A 1,
        relativeHomologyRankProfile K torus2 A 2) ≠ (5, 1) := by
  rcases torus_table1_disks_and_trivialCircles K A hA_ne 3 1 hH₀fin hH₀ hH₁fin hH₁ hHge2 hι₁ with
    ⟨_, hprof, hpair⟩
  refine ⟨hprof, hpair, ?_⟩; rw [hpair]; decide

/-- **Table 2 ($S^1_n \bigsqcup S^{1,1}_m$, $n$ trivial circles and $m \ge 1$ inner loops)**:
for nonempty $A \subseteq T^2$ with $b_0(A) = n + m$, $b_1(A) = n + m$, $H_k(A; K) = 0$ for
$k \ge 2$, and $r_1 = 1$, the profile is `torusRankProfile (n + m) (n + m) 1` with $(H_1, H_2) =
(n + m, n + m)$. -/
theorem torus_table2_trivialCircles_and_innerLoops (K : Type) [Field K] (A : Set torus2)
    (hA_ne : A.Nonempty) (n m : ℕ) (hm : 1 ≤ m)
    (hH₀fin : Module.Finite K (subspaceHomology K A 0))
    (hH₀ : Module.finrank K (subspaceHomology K A 0) = n + m)
    (hH₁fin : Module.Finite K (subspaceHomology K A 1))
    (hH₁ : Module.finrank K (subspaceHomology K A 1) = n + m)
    (hHge2 : ∀ k ≥ 2, IsZero (subspaceHomology K A k)) (hr₁ : subspaceH₁ImageRank K A = 1) :
    relativeHomologyRankProfile K torus2 A = torusRankProfile (n + m) (n + m) 1 ∧
      (relativeHomologyRankProfile K torus2 A 1,
        relativeHomologyRankProfile K torus2 A 2) = (n + m, n + m) := by
  have hprof := (torus_relativeHomologyRankProfile_of_homological K A hA_ne
    hH₀fin hH₀ hH₁fin hH₁ hHge2).2.2.2
  rw [hr₁] at hprof
  refine ⟨hprof, ?_⟩
  rw [hprof, torusRankProfile_one, torusRankProfile_two]
  exact Prod.ext (by omega) (by omega)

/-- Verification of all 9 cells $(n, m) \in \{1, 2, 3\}^2$ of Table 2 on `TopPair.ofSubset A`. -/
theorem torus_table2_grid (K : Type) [Field K] :
    let Cell (n m b₁ b₂ : ℕ) : Prop :=
      ∀ A : Set torus2, A.Nonempty → Module.Finite K (subspaceHomology K A 0) →
        Module.finrank K (subspaceHomology K A 0) = n + m →
        Module.Finite K (subspaceHomology K A 1) →
        Module.finrank K (subspaceHomology K A 1) = n + m →
        (∀ k ≥ 2, IsZero (subspaceHomology K A k)) → subspaceH₁ImageRank K A = 1 →
        relativeHomologyRankProfile K torus2 A = torusRankProfile (n + m) (n + m) 1 ∧
          (relativeHomologyRankProfile K torus2 A 1,
            relativeHomologyRankProfile K torus2 A 2) = (b₁, b₂)
    Cell 1 1 2 2 ∧ Cell 1 2 3 3 ∧ Cell 1 3 4 4 ∧ Cell 2 1 3 3 ∧ Cell 2 2 4 4 ∧
      Cell 2 3 5 5 ∧ Cell 3 1 4 4 ∧ Cell 3 2 5 5 ∧ Cell 3 3 6 6 := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
    exact fun A hA h0f h0 h1f h1 h2 hr ↦
      have h := torus_table2_trivialCircles_and_innerLoops K A hA _ _
        (by omega) h0f h0 h1f h1 h2 hr
      ⟨h.1, by rw [h.2]⟩

/-- **Table 3 disjoint-grid relative homology ($n \ge 1$ disjoint inner loops and $m \ge 1$ disjoint
outer loops)**: since each inner loop intersects each outer loop, the union grid $A \subseteq T^2$
has $b_0(A) = 1$, $b_1(A) = nm + 1$, $H_{\ge 2}(A) = 0$, and $r_1 = 2$, yielding
`torusRankProfile 1 (n * m + 1) 2` and $(H_1, H_2) = (0, nm)$. -/
theorem torus_table3_grid_of_homological (K : Type) [Field K] (A : Set torus2)
    (hA_ne : A.Nonempty) (n m : ℕ) (hn : 1 ≤ n) (hm : 1 ≤ m)
    (hH₀fin : Module.Finite K (subspaceHomology K A 0))
    (hH₀ : Module.finrank K (subspaceHomology K A 0) = 1)
    (hH₁fin : Module.Finite K (subspaceHomology K A 1))
    (hH₁ : Module.finrank K (subspaceHomology K A 1) = n * m + 1)
    (hHge2 : ∀ k ≥ 2, IsZero (subspaceHomology K A k)) (hr₁ : subspaceH₁ImageRank K A = 2) :
    relativeHomologyRankProfile K torus2 A = torusRankProfile 1 (n * m + 1) 2 ∧
      (relativeHomologyRankProfile K torus2 A 1,
        relativeHomologyRankProfile K torus2 A 2) = (0, n * m) := by
  have hprof := (torus_relativeHomologyRankProfile_of_homological K A hA_ne
    hH₀fin hH₀ hH₁fin hH₁ hHge2).2.2.2
  rw [hr₁] at hprof
  refine ⟨hprof, ?_⟩
  rw [hprof, torusRankProfile_one, torusRankProfile_two]
  have hnm : 1 ≤ n * m := Nat.mul_pos hn hm
  exact Prod.ext (by omega) (by omega)

/-- Corrected 9-cell Table 3 values $(0, nm)$ for $1 \le n, m \le 3$ realized by a disjoint grid
of $n$ inner and $m$ outer loops on $T^2$ (`b₀ = 1, b₁ = nm + 1, H_{≥2} = 0, r₁ = 2`). -/
theorem torus_table3_grid_table (K : Type) [Field K] :
    let Cell (n m b₁ b₂ : ℕ) : Prop :=
      ∀ A : Set torus2, A.Nonempty → Module.Finite K (subspaceHomology K A 0) →
        Module.finrank K (subspaceHomology K A 0) = 1 →
        Module.Finite K (subspaceHomology K A 1) →
        Module.finrank K (subspaceHomology K A 1) = n * m + 1 →
        (∀ k ≥ 2, IsZero (subspaceHomology K A k)) → subspaceH₁ImageRank K A = 2 →
        relativeHomologyRankProfile K torus2 A = torusRankProfile 1 (n * m + 1) 2 ∧
          (relativeHomologyRankProfile K torus2 A 1,
            relativeHomologyRankProfile K torus2 A 2) = (b₁, b₂)
    Cell 1 1 0 1 ∧ Cell 1 2 0 2 ∧ Cell 1 3 0 3 ∧ Cell 2 1 0 2 ∧ Cell 2 2 0 4 ∧
      Cell 2 3 0 6 ∧ Cell 3 1 0 3 ∧ Cell 3 2 0 6 ∧ Cell 3 3 0 9 := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
    exact fun A hA h0f h0 h1f h1 h2 hr ↦
      have h := torus_table3_grid_of_homological K A hA _ _ (by omega) (by omega)
        h0f h0 h1f h1 h2 hr
      ⟨h.1, by rw [h.2]⟩

/-- **Table 3 1-point bouquet characterization ($\bigvee_{n+m} S^1 \hookrightarrow T^2$)**:
for a wedge of $n \ge 1$ inner/trivial and $m \ge 1$ outer/trivial loops glued at a single common
basepoint ($b_0(A) = 1$, $b_1(A) = n + m$, $H_k(A; K) = 0$ for $k \ge 2$, and $r_1 = 2$), the
profile is `torusRankProfile 1 (n + m) 2` with $(H_1, H_2) = (0, n + m - 1)$ (matching the printed
Table 3 entries, which do not hold for $n, m \ge 2$ pairwise disjoint inner/outer loops). -/
theorem torus_table3_bouquet_of_homological (K : Type) [Field K] (A : Set torus2)
    (hA_ne : A.Nonempty) (n m : ℕ) (hn : 1 ≤ n) (hm : 1 ≤ m)
    (hH₀fin : Module.Finite K (subspaceHomology K A 0))
    (hH₀ : Module.finrank K (subspaceHomology K A 0) = 1)
    (hH₁fin : Module.Finite K (subspaceHomology K A 1))
    (hH₁ : Module.finrank K (subspaceHomology K A 1) = n + m)
    (hHge2 : ∀ k ≥ 2, IsZero (subspaceHomology K A k)) (hr₁ : subspaceH₁ImageRank K A = 2) :
    relativeHomologyRankProfile K torus2 A = torusRankProfile 1 (n + m) 2 ∧
      (relativeHomologyRankProfile K torus2 A 1,
        relativeHomologyRankProfile K torus2 A 2) = (0, n + m - 1) := by
  rcases torus_relativeHomologyRankProfile_of_homological K A hA_ne
      hH₀fin hH₀ hH₁fin hH₁ hHge2 with ⟨_, _, _, hprof⟩
  rw [hr₁] at hprof
  refine ⟨hprof, ?_⟩
  rw [hprof, torusRankProfile_one, torusRankProfile_two]
  exact Prod.ext (by omega) (by omega)

/-- Printed 9-cell Table 3 values $(0, n + m - 1)$ for $1 \le n, m \le 3$, conditional on the
1-point bouquet invariants ($b_0(A) = 1$, $b_1(A) = n + m$, $r_1 = 2$). -/
theorem torus_table3_bouquet_grid (K : Type) [Field K] :
    let Cell (n m b₁ b₂ : ℕ) : Prop :=
      ∀ A : Set torus2, A.Nonempty → Module.Finite K (subspaceHomology K A 0) →
        Module.finrank K (subspaceHomology K A 0) = 1 →
        Module.Finite K (subspaceHomology K A 1) →
        Module.finrank K (subspaceHomology K A 1) = n + m →
        (∀ k ≥ 2, IsZero (subspaceHomology K A k)) → subspaceH₁ImageRank K A = 2 →
        relativeHomologyRankProfile K torus2 A = torusRankProfile 1 (n + m) 2 ∧
          (relativeHomologyRankProfile K torus2 A 1,
            relativeHomologyRankProfile K torus2 A 2) = (b₁, b₂)
    Cell 1 1 0 1 ∧ Cell 1 2 0 2 ∧ Cell 1 3 0 3 ∧ Cell 2 1 0 2 ∧ Cell 2 2 0 3 ∧
      Cell 2 3 0 4 ∧ Cell 3 1 0 3 ∧ Cell 3 2 0 4 ∧ Cell 3 3 0 5 := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
    exact fun A hA h0f h0 h1f h1 h2 hr ↦
      have h := torus_table3_bouquet_of_homological K A hA _ _ (by omega) (by omega)
        h0f h0 h1f h1 h2 hr
      ⟨h.1, by rw [h.2]⟩

end Papers.arxiv_2404_19710
