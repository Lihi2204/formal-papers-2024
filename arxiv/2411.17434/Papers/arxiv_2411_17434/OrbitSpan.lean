module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Dustin G. Mixon, Brantley Vose, "Recovering
   a group from few orbits", arXiv:2411.17434v1, https://arxiv.org/abs/2411.17434v1 (2024 preprint;
   journal version DOI: https://doi.org/10.1016/j.acha.2025.101836). Original preprint copyright
   (c) 2024 the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2411_17434.SubsetAut
public import PaperLib.RepresentationTheory.FDRep.Semisimple
public import PaperLib.RepresentationTheory.Rep.DirectSum
public import PaperLib.RepresentationTheory.Rep.EquivariantEndomorphism

import TauCeti.CategoryTheory.Semisimple.Finrank

/-!
# Regular Representation Orbit Maps and Simple Multiplicities

Formalization of the representation-theoretic setup in Section 3.2 (*Linearly extending the
action*) of *Recovering a group from few orbits* (`arXiv:2411.17434`) by Dustin G. Mixon and
Brantley Vose:

1. **Regular representation orbit maps (`\label{lem:regular-rep-maps}`)**:
   the canonical representation `subgroupRepresentation F V G` of `G ≤ (V ≃ₗᵢ[F] V)`, the linear
   orbit `repOrbit ρ v`, the identity basis tuples `regTupleBasisVec F G k i` in
   `(MonoidAlgebra F G)^k`, realization of arbitrary `k`-tuples as images of `G`-intertwining
   maps (`exists_intertwiningMap_regTuple_eq`), and equality between the range of any intertwining
   map from `(F[G])^k` and the linear span of the orbits of the images of the identity basis
   tuples (`range_intertwiningMap_regTuple_eq_span`).
2. **Simple multiplicities and minimum nontrivial representation dimension**: the trivial-class
   predicate `isTrivialSimpleClass`, Maschke decomposition multiplicities `repMultiplicity`,
   isotypic biproduct and direct-sum decompositions (`exists_isotypic_iso_fdRep`,
   `exists_isotypic_equiv_directSum`), strict positivity of regular-representation multiplicities
   (`repMultiplicity_leftRegular_pos`), the complex multiplicity identity
   `repMultiplicity_leftRegular_complex`, and the minimum nontrivial representation dimension
   `minNontrivialRepDim` together with its lower bound and attainment (`one_le_minNontrivialRepDim`,
   `minNontrivialRepDim_le_finrank_of_nontrivial`,
   `exists_nontrivial_rep_finrank_eq_minNontrivialRepDim`).

## Main declarations

- Regular representation orbit maps: `Papers.arxiv_2411_17434.subgroupRepresentation`,
  `Papers.arxiv_2411_17434.repOrbit`, `Papers.arxiv_2411_17434.repOrbit_subgroupRepresentation`,
  `Papers.arxiv_2411_17434.regTupleBasisVec`,
  `Papers.arxiv_2411_17434.exists_intertwiningMap_regTuple_eq`,
  `Papers.arxiv_2411_17434.range_intertwiningMap_regTuple_eq_span`.
- Multiplicities and minimum nontrivial dimension:
  `Papers.arxiv_2411_17434.isTrivialSimpleClass`,
  `Papers.arxiv_2411_17434.repMultiplicity`,
  `Papers.arxiv_2411_17434.exists_isotypic_iso_fdRep`,
  `Papers.arxiv_2411_17434.exists_isotypic_equiv_directSum`,
  `Papers.arxiv_2411_17434.repMultiplicity_leftRegular_pos`,
  `Papers.arxiv_2411_17434.repMultiplicity_leftRegular_complex`,
  `Papers.arxiv_2411_17434.minNontrivialRepDim`,
  `Papers.arxiv_2411_17434.one_le_minNontrivialRepDim`,
  `Papers.arxiv_2411_17434.minNontrivialRepDim_le_finrank_of_nontrivial`,
  `Papers.arxiv_2411_17434.exists_nontrivial_rep_finrank_eq_minNontrivialRepDim`.

## Source correspondence

- Section 3.2 (`\label{sec:concrete recovery}`, Subsection `Linearly extending the action`):
  - Lemma 3.3 (`\label{lem:regular-rep-maps}`):
    * Part (a) (`\label{item.reg rep b}`): `exists_intertwiningMap_regTuple_eq`.
    * Part (b) (`\label{item.reg rep a}`): `range_intertwiningMap_regTuple_eq_span`.
  - Section 3.2 definitions (`n_π(V)` and `r`): `repMultiplicity`, `minNontrivialRepDim`.
-/

@[expose] public section

open CategoryTheory CategoryTheory.Limits MonoidalCategory
open scoped BigOperators Matrix MonoidAlgebra

universe u v w

namespace Papers.arxiv_2411_17434

/-! ### 1. Subgroup Representations and Regular Representation Orbit Maps -/

section RegularRepMaps

/-- The canonical linear representation `Representation F G V` of a subgroup
`G ≤ (V ≃ₗᵢ[F] V)` of linear isometric automorphisms of `V`. -/
def subgroupRepresentation (F V : Type*) [RCLike F] [NormedAddCommGroup V]
    [InnerProductSpace F V] (G : Subgroup (V ≃ₗᵢ[F] V)) : Representation F G V where
  toFun g := g.1.toLinearMap
  map_one' := rfl
  map_mul' _ _ := rfl

@[simp, grind =]
theorem subgroupRepresentation_apply {F V : Type*} [RCLike F] [NormedAddCommGroup V]
    [InnerProductSpace F V] (G : Subgroup (V ≃ₗᵢ[F] V)) (g : G) (v : V) :
    subgroupRepresentation F V G g v = g • v := rfl

/-- The `G`-orbit of `v : V` under a linear representation `ρ : Representation F G V`. -/
def repOrbit {F G V : Type*} [Semiring F] [Monoid G] [AddCommMonoid V] [Module F V]
    (ρ : Representation F G V) (v : V) : Set V :=
  Set.range fun g : G ↦ ρ g v

theorem repOrbit_def {F G V : Type*} [Semiring F] [Monoid G] [AddCommMonoid V] [Module F V]
    (ρ : Representation F G V) (v : V) :
    repOrbit ρ v = {y : V | ∃ g : G, ρ g v = y} := rfl

@[simp, grind =]
theorem mem_repOrbit_iff {F G V : Type*} [Semiring F] [Monoid G] [AddCommMonoid V] [Module F V]
    (ρ : Representation F G V) (v y : V) :
    y ∈ repOrbit ρ v ↔ ∃ g : G, ρ g v = y := Iff.rfl

/-- For `G ≤ (V ≃ₗᵢ[F] V)`, the representation orbit `repOrbit (subgroupRepresentation F V G) v`
coincides with `MulAction.orbit G v`. -/
@[simp, grind =]
theorem repOrbit_subgroupRepresentation {F V : Type*} [RCLike F] [NormedAddCommGroup V]
    [InnerProductSpace F V] (G : Subgroup (V ≃ₗᵢ[F] V)) (v : V) :
    repOrbit (subgroupRepresentation F V G) v = MulAction.orbit G v := by
  ext y
  simp [repOrbit_def, MulAction.mem_orbit_iff]

/-- Every vector `v` lies in its own `ρ`-orbit. -/
theorem self_mem_repOrbit {F G V : Type*} [Semiring F] [Monoid G] [AddCommMonoid V] [Module F V]
    (ρ : Representation F G V) (v : V) : v ∈ repOrbit ρ v :=
  ⟨1, by simp⟩

/-- Every group translate `ρ g v` lies in the `ρ`-orbit of `v`. -/
theorem apply_mem_repOrbit {F G V : Type*} [Semiring F] [Monoid G] [AddCommMonoid V] [Module F V]
    (ρ : Representation F G V) (g : G) (v : V) : ρ g v ∈ repOrbit ρ v :=
  ⟨g, rfl⟩

/-- The `i`-th identity basis tuple `e_i ∈ (MonoidAlgebra F G)^k`, having `MonoidAlgebra.single 1 1`
in coordinate `i` and `0` in all other coordinates. -/
noncomputable def regTupleBasisVec (F G : Type*) [Semiring F] [Group G] (k : ℕ) (i : Fin k) :
    Fin k → MonoidAlgebra F G :=
  Pi.single i (MonoidAlgebra.single (1 : G) (1 : F))

theorem regTupleBasisVec_def (F G : Type*) [Semiring F] [Group G] (k : ℕ) (i : Fin k) :
    regTupleBasisVec F G k i = Pi.single i (MonoidAlgebra.single (1 : G) (1 : F)) := rfl

@[simp, grind =]
theorem regTupleBasisVec_apply_same (F G : Type*) [Semiring F] [Group G] (k : ℕ) (i : Fin k) :
    regTupleBasisVec F G k i i = MonoidAlgebra.single (1 : G) (1 : F) :=
  Pi.single_eq_same i _

@[simp, grind =]
theorem regTupleBasisVec_apply_of_ne (F G : Type*) [Semiring F] [Group G] (k : ℕ)
    {i j : Fin k} (hij : j ≠ i) :
    regTupleBasisVec F G k i j = 0 :=
  Pi.single_eq_of_ne hij _

private noncomputable def orbitExtendSingle {F G V : Type*} [Field F] [Group G]
    [AddCommGroup V] [Module F V] (ρ : Representation F G V) (w : V) :
    (Representation.leftRegular F G).IntertwiningMap ρ where
  toLinearMap := (LinearMap.applyₗ w).comp (Representation.asAlgebraHom ρ).toLinearMap
  isIntertwining' h := by
    ext g
    simp only [LinearMap.comp_apply, AlgHom.toLinearMap_apply, LinearMap.applyₗ_apply_apply,
      MonoidAlgebra.lsingle_apply]
    have hact : Representation.leftRegular F G h (MonoidAlgebra.single g (1 : F)) =
        MonoidAlgebra.single (h * g) (1 : F) :=
      Representation.ofMulAction_single (k := F) (G := G) (H := G) h g (1 : F)
    rw [hact, Representation.asAlgebraHom_single_one, Representation.asAlgebraHom_single_one,
      map_mul, mul_apply_eq_comp]

private lemma orbitExtendSingle_apply_one {F G V : Type*} [Field F] [Group G]
    [AddCommGroup V] [Module F V] (ρ : Representation F G V) (w : V) :
    orbitExtendSingle ρ w (MonoidAlgebra.single (1 : G) (1 : F)) = w := by
  change (Representation.asAlgebraHom ρ) (MonoidAlgebra.single (1 : G) (1 : F)) w = w
  rw [← MonoidAlgebra.one_def, map_one, one_apply_eq_self]

/-- **Lemma 3.3(a)**: for any `k`-tuple `v : Fin k → V`, there exists a `G`-equivariant linear map
`φ` from the `k`-fold product of the left regular representation to `V` sending
`regTupleBasisVec F G k i` to `v i` for every `i : Fin k`. -/
theorem exists_intertwiningMap_regTuple_eq {F G V : Type*} [Field F] [Group G] [Finite G]
    [AddCommGroup V] [Module F V] (ρ : Representation F G V) (k : ℕ) (v : Fin k → V) :
    ∃ φ : (Representation.pi fun _ : Fin k ↦ Representation.leftRegular F G).IntertwiningMap ρ,
      ∀ i : Fin k, φ (regTupleBasisVec F G k i) = v i := by
  let _ : Finite G := ‹Finite G›
  refine ⟨⟨∑ i : Fin k, (orbitExtendSingle ρ (v i)).toLinearMap ∘ₗ LinearMap.proj i,
    fun h ↦ LinearMap.ext fun x ↦ ?_⟩, fun i ↦ ?_⟩
  · simp only [LinearMap.comp_apply, LinearMap.sum_apply, LinearMap.proj_apply,
      Representation.pi_apply, map_sum]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    exact LinearMap.congr_fun ((orbitExtendSingle ρ (v j)).isIntertwining' h) (x j)
  · simp only [Representation.IntertwiningMap.coe_mk, LinearMap.sum_apply, LinearMap.comp_apply,
      LinearMap.proj_apply]
    rw [Finset.sum_eq_single i]
    · rw [regTupleBasisVec_apply_same]
      exact orbitExtendSingle_apply_one ρ (v i)
    · intro j _ hji
      rw [regTupleBasisVec_apply_of_ne F G k hji, map_zero]
    · intro hi
      exact False.elim (hi (Finset.mem_univ i))

private lemma pi_leftRegular_smul_regTupleBasisVec {F G : Type*} [Field F] [Group G]
    (k : ℕ) (g : G) (i : Fin k) :
    (Representation.pi fun _ : Fin k ↦ Representation.leftRegular F G) g
        (regTupleBasisVec F G k i) =
      Pi.single i (MonoidAlgebra.single g (1 : F)) := by
  ext j h
  by_cases hji : j = i
  · subst hji
    simp only [Representation.pi_apply, regTupleBasisVec_apply_same, Pi.single_eq_same]
    have hact : Representation.leftRegular F G g (MonoidAlgebra.single (1 : G) (1 : F)) =
        MonoidAlgebra.single (g * 1) (1 : F) :=
      Representation.ofMulAction_single (k := F) (G := G) (H := G) g (1 : G) (1 : F)
    rw [hact, mul_one]
  · simp [Representation.pi_apply, regTupleBasisVec_apply_of_ne F G k hji,
      Pi.single_eq_of_ne hji]

/-- **Lemma 3.3(b)**: for any `G`-equivariant linear map `φ` from the `k`-fold product of the left
regular representation to `V`, the image of `φ` equals the `F`-linear span of the union of the
`G`-orbits of `φ (regTupleBasisVec F G k i)`. -/
theorem range_intertwiningMap_regTuple_eq_span {F G V : Type*} [Field F] [Group G] [Finite G]
    [AddCommGroup V] [Module F V] (ρ : Representation F G V) (k : ℕ)
    (φ : (Representation.pi fun _ : Fin k ↦ Representation.leftRegular F G).IntertwiningMap ρ) :
    LinearMap.range φ.toLinearMap =
      Submodule.span F (⋃ i : Fin k, repOrbit ρ (φ (regTupleBasisVec F G k i))) := by
  cases nonempty_fintype G
  refine le_antisymm ?_ (Submodule.span_le.mpr ?_)
  · rintro _ ⟨x, rfl⟩
    have hx : x = ∑ i : Fin k, ∑ g : G,
        (x i).coeff g • ((Representation.pi fun _ : Fin k ↦ Representation.leftRegular F G) g
          (regTupleBasisVec F G k i)) := by
      ext j h
      rw [Finset.sum_apply, Finset.sum_eq_single j]
      · simp only [pi_leftRegular_smul_regTupleBasisVec, Finset.sum_apply, Pi.smul_apply,
          Pi.single_eq_same]
        have hx_sum : ∑ g : G, (x j).coeff g • MonoidAlgebra.single g (1 : F) = x j := by
          apply MonoidAlgebra.ext
          rw [MonoidAlgebra.coeff_sum]
          simp only [MonoidAlgebra.coeff_smul, MonoidAlgebra.coeff_single]
          rw [← Finsupp.sum_fintype (x j).coeff
            (fun g c ↦ c • Finsupp.single g (1 : F)) (fun _ ↦ zero_smul _ _)]
          simp only [Finsupp.smul_single, smul_eq_mul, mul_one, Finsupp.sum_single]
        exact congrArg (fun f : F[G] ↦ f.coeff h) hx_sum.symm
      · intro i _ hij
        simp [pi_leftRegular_smul_regTupleBasisVec, Pi.single_eq_of_ne hij.symm]
      · intro hj
        exact False.elim (hj (Finset.mem_univ j))
    rw [hx, map_sum]
    refine Submodule.sum_mem _ fun i _ ↦ ?_
    rw [map_sum]
    refine Submodule.sum_mem _ fun g _ ↦ ?_
    rw [map_smul]
    refine Submodule.smul_mem _ _ (Submodule.subset_span ?_)
    rw [Set.mem_iUnion]
    refine ⟨i, (mem_repOrbit_iff ρ _ _).mpr ⟨g, ?_⟩⟩
    exact (LinearMap.congr_fun (φ.isIntertwining' g) (regTupleBasisVec F G k i)).symm
  · intro y hy
    rw [Set.mem_iUnion] at hy
    obtain ⟨i, hyi⟩ := hy
    obtain ⟨g, rfl⟩ := (mem_repOrbit_iff ρ _ _).mp hyi
    refine ⟨(Representation.pi fun _ : Fin k ↦ Representation.leftRegular F G) g
      (regTupleBasisVec F G k i), ?_⟩
    exact LinearMap.congr_fun (φ.isIntertwining' g) (regTupleBasisVec F G k i)

end RegularRepMaps

/-! ### 2. Multiplicities and Minimum Nontrivial Representation Dimension -/

section MultiplicitiesAndMinDim

/-- A simple isomorphism class `S : TauCeti.SimpleClasses (FDRep F G)` is trivial if its
representative `S.repr` is isomorphic to the monoidal unit `𝟙_ (FDRep F G)`. -/
@[nolint unusedArguments]
def isTrivialSimpleClass {F G : Type*} [Field F] [Group G] [Finite G]
    (S : TauCeti.SimpleClasses (FDRep F G)) : Prop :=
  Nonempty (S.repr ≅ 𝟙_ (FDRep F G))

theorem isTrivialSimpleClass_def {F G : Type*} [Field F] [Group G] [Finite G]
    (S : TauCeti.SimpleClasses (FDRep F G)) :
    isTrivialSimpleClass S = Nonempty (S.repr ≅ 𝟙_ (FDRep F G)) := rfl

@[simp, grind =]
theorem isTrivialSimpleClass_iff {F G : Type*} [Field F] [Group G] [Finite G]
    (S : TauCeti.SimpleClasses (FDRep F G)) :
    isTrivialSimpleClass S ↔ Nonempty (S.repr ≅ 𝟙_ (FDRep F G)) := Iff.rfl

/-- Any trivial simple representation class has dimension `1`. -/
theorem finrank_eq_one_of_isTrivialSimpleClass {F G : Type*} [Field F] [Group G]
    [Finite G] {S : TauCeti.SimpleClasses (FDRep F G)}
    (hS : isTrivialSimpleClass S) : Module.finrank F S.repr = 1 := by
  obtain ⟨e⟩ := hS
  exact (FDRep.isoToLinearEquiv e).finrank_eq.trans (Module.finrank_self F)

private lemma isTrivialSimpleClass_iff_isTrivial {F G : Type*} [Field F] [Group G]
    [Finite G] (S : TauCeti.SimpleClasses (FDRep F G)) :
    isTrivialSimpleClass S ↔ Representation.IsTrivial S.repr.ρ := by
  constructor
  · rintro ⟨e⟩
    refine ⟨fun g ↦ LinearMap.ext fun v ↦ ?_⟩
    apply (FDRep.isoToLinearEquiv e).injective
    have hcomm := LinearMap.congr_fun (FDRep.hom_hom_hom_comm e.hom g) v
    exact hcomm
  · intro htriv
    have hirr : Representation.IsIrreducible S.repr.ρ :=
      (FDRep.simple_iff_isIrreducible S.repr).mp inferInstance
    obtain ⟨v₀, w₀, hw₀⟩ := hirr.nontrivial.exists_pair_ne
    let v₁ : S.repr := v₀ - w₀
    have hv₁ : v₁ ≠ 0 := sub_ne_zero.mpr hw₀
    let W : Subrepresentation S.repr.ρ :=
      { toSubmodule := Submodule.span F {v₁}
        apply_mem_toSubmodule := fun g x hx ↦ by
          rw [Submodule.mem_span_singleton] at hx ⊢
          obtain ⟨c, rfl⟩ := hx
          have hg : S.repr.ρ g v₁ = v₁ := LinearMap.congr_fun (htriv.out g) v₁
          exact ⟨c, by simp [hg]⟩ }
    have hW_ne : W ≠ ⊥ := by
      intro hbot
      have hmem : v₁ ∈ (⊥ : Submodule F S.repr) := by
        change v₁ ∈ (⊥ : Subrepresentation S.repr.ρ).toSubmodule
        rw [← hbot]
        exact Submodule.subset_span (Set.mem_singleton v₁)
      exact hv₁ ((Submodule.mem_bot F).mp hmem)
    have hW_top : W.toSubmodule = ⊤ :=
      congrArg Subrepresentation.toSubmodule (hirr.eq_bot_or_eq_top W |>.resolve_left hW_ne)
    have hfin_le : Module.finrank F S.repr ≤ 1 := by
      have htop : Module.finrank F (⊤ : Submodule F S.repr) = Module.finrank F S.repr :=
        finrank_top F S.repr
      rw [← htop, ← hW_top]
      exact (finrank_span_singleton hv₁).le
    have : Nontrivial S.repr := hirr.nontrivial
    have hfin_pos : 0 < Module.finrank F S.repr := Module.finrank_pos
    have hfin1 : Module.finrank F S.repr = 1 := by omega
    let b := Module.finBasisOfFinrankEq F S.repr hfin1
    let eLin : S.repr ≃ₗ[F] (𝟙_ (FDRep F G)) :=
      b.equivFun.trans (LinearEquiv.funUnique (Fin 1) F F)
    refine ⟨LinearEquiv.toFDRepIso eLin fun g x ↦ ?_⟩
    have hg : S.repr.ρ g x = x := LinearMap.congr_fun (htriv.out g) x
    rw [hg]
    rfl

private noncomputable def ofShrinkIsoOf {F : Type u} {G : Type v} {V : Type u} [Field F]
    [Group G] [AddCommGroup V] [Module F V] [FiniteDimensional F V]
    (ρ : Representation F G V) : FDRep.ofShrink ρ ≅ FDRep.of ρ :=
  LinearEquiv.toFDRepIso (FDRep.ofShrinkEquiv ρ).toLinearEquiv fun g x ↦
    LinearMap.congr_fun ((FDRep.ofShrinkEquiv ρ).isIntertwining' g) x

/-- The multiplicity `n_π(V)` of a simple isomorphism class `S` in the Maschke simple decomposition
of a finite-dimensional representation `ρ : Representation F G V`. -/
noncomputable def repMultiplicity {F G V : Type*} [Field F] [Group G] [Finite G]
    [NeZero (Nat.card G : F)] [AddCommGroup V] [Module F V] [FiniteDimensional F V]
    (ρ : Representation F G V) (S : TauCeti.SimpleClasses (FDRep F G)) : ℕ :=
  TauCeti.simpleMultiplicities (FDRep.ofShrink ρ) S

theorem repMultiplicity_def {F G V : Type*} [Field F] [Group G] [Finite G]
    [NeZero (Nat.card G : F)] [AddCommGroup V] [Module F V] [FiniteDimensional F V]
    (ρ : Representation F G V) (S : TauCeti.SimpleClasses (FDRep F G)) :
    repMultiplicity ρ S = TauCeti.simpleMultiplicities (FDRep.ofShrink ρ) S := rfl

private lemma repMultiplicity_eq_simpleMultiplicities_of {F : Type u} {G : Type v} {V : Type u}
    [Field F] [Group G] [Finite G] [NeZero (Nat.card G : F)]
    [AddCommGroup V] [Module F V] [FiniteDimensional F V]
    (ρ : Representation F G V) (S : TauCeti.SimpleClasses (FDRep F G)) :
    repMultiplicity ρ S = TauCeti.simpleMultiplicities (FDRep.of ρ) S := by
  rw [repMultiplicity_def, TauCeti.simpleMultiplicities_eq_of_iso (ofShrinkIsoOf ρ)]

private lemma repMultiplicity_congr {F G V W : Type*} [Field F] [Group G] [Finite G]
    [NeZero (Nat.card G : F)] [AddCommGroup V] [Module F V] [FiniteDimensional F V]
    [AddCommGroup W] [Module F W] [FiniteDimensional F W]
    {ρ : Representation F G V} {σ : Representation F G W} (e : ρ.Equiv σ)
    (S : TauCeti.SimpleClasses (FDRep F G)) :
    repMultiplicity ρ S = repMultiplicity σ S := by
  have heq : Representation.Equiv (FDRep.ofShrink ρ).ρ (FDRep.ofShrink σ).ρ :=
    (FDRep.ofShrinkEquiv ρ).trans (e.trans (FDRep.ofShrinkEquiv σ).symm)
  have hiso : FDRep.ofShrink ρ ≅ FDRep.ofShrink σ :=
    LinearEquiv.toFDRepIso heq.toLinearEquiv fun g x ↦
      LinearMap.congr_fun (heq.isIntertwining' g) x
  rw [repMultiplicity_def, repMultiplicity_def, TauCeti.simpleMultiplicities_eq_of_iso hiso]

private noncomputable def biproductEquivIso {C : Type u} [Category.{v} C] [Preadditive C]
    [HasFiniteBiproducts C] {ι κ : Type*} [Fintype ι] [Fintype κ] (e : ι ≃ κ) (f : κ → C) :
    (⨁ f) ≅ ⨁ fun i ↦ f (e i) where
  hom := biproduct.lift fun i ↦ biproduct.π f (e i)
  inv := biproduct.lift fun k ↦ biproduct.π (fun i ↦ f (e i)) (e.symm k) ≫ eqToHom (by simp)
  hom_inv_id := by
    apply biproduct.hom_ext
    intro k
    simp [biproduct.lift_π]
  inv_hom_id := by
    apply biproduct.hom_ext
    intro i
    simp [biproduct.lift_π]

private noncomputable def biproductSigmaIso {C : Type u} [Category.{v} C] [Preadditive C]
    [HasFiniteBiproducts C] {α : Type*} [Fintype α] {β : α → Type*} [∀ a, Fintype (β a)]
    (f : ∀ a, β a → C) :
    (⨁ fun p : Σ a, β a ↦ f p.1 p.2) ≅ ⨁ fun a ↦ ⨁ fun b ↦ f a b where
  hom := biproduct.lift fun a ↦ biproduct.lift fun b ↦
    biproduct.π (fun p : Σ a, β a ↦ f p.1 p.2) ⟨a, b⟩
  inv := biproduct.lift fun p : Σ a, β a ↦
    biproduct.π (fun a ↦ ⨁ fun b ↦ f a b) p.1 ≫ biproduct.π (f p.1) p.2
  hom_inv_id := by
    apply biproduct.hom_ext
    rintro ⟨a, b⟩
    simp
  inv_hom_id := by
    apply biproduct.hom_ext
    intro a
    apply biproduct.hom_ext
    intro b
    simp

/-- **Isotypic biproduct decomposition in `FDRep F G`**: every finite-dimensional representation
`ρ` on `V : Type u` is isomorphic in `FDRep F G` to the isotypic biproduct
`⨁ fun S ↦ ⨁ fun _ : Fin (repMultiplicity ρ S) ↦ S.repr`. -/
theorem exists_isotypic_iso_fdRep {F : Type u} {G : Type v} {V : Type u} [Field F] [Group G]
    [Finite G] [NeZero (Nat.card G : F)]
    [AddCommGroup V] [Module F V] [FiniteDimensional F V] (ρ : Representation F G V) :
    let _ : HasFiniteBiproducts (FDRep F G) := Abelian.hasFiniteBiproducts
    Nonempty ((FDRep.of ρ) ≅
      ⨁ fun S : TauCeti.SimpleClasses (FDRep F G) ↦
        ⨁ fun _ : Fin (repMultiplicity ρ S) ↦ S.repr) := by
  classical
  cases nonempty_fintype (TauCeti.SimpleClasses (FDRep F G))
  let _ : HasFiniteBiproducts (FDRep F G) := Abelian.hasFiniteBiproducts
  obtain ⟨ι, hι, f, hf, hbf, ⟨e⟩⟩ :=
    TauCeti.IsFiniteSemisimpleCategory.exists_biproduct_simples (FDRep.of ρ)
  let _ := hι
  let _ := hf
  let _ := hbf
  let c : ι → TauCeti.SimpleClasses (FDRep F G) := fun i ↦ TauCeti.SimpleClasses.classOf (f i)
  have hcard (S : TauCeti.SimpleClasses (FDRep F G)) :
      Fintype.card {i : ι // c i = S} = repMultiplicity ρ S := by
    rw [← Nat.card_eq_fintype_card, repMultiplicity_eq_simpleMultiplicities_of]
    exact (TauCeti.simpleMultiplicities_apply_eq_card f e S).symm
  let efib (S : TauCeti.SimpleClasses (FDRep F G)) :
      Fin (repMultiplicity ρ S) ≃ {i : ι // c i = S} :=
    (Fintype.equivFinOfCardEq (hcard S)).symm
  let a : (Σ S : TauCeti.SimpleClasses (FDRep F G), Fin (repMultiplicity ρ S)) ≃ ι :=
    (Equiv.sigmaCongrRight efib).trans (Equiv.sigmaFiberEquiv c)
  have ha (p : Σ S : TauCeti.SimpleClasses (FDRep F G), Fin (repMultiplicity ρ S)) :
      c (a p) = p.1 := (efib p.1 p.2).2
  let ei (p : Σ S : TauCeti.SimpleClasses (FDRep F G), Fin (repMultiplicity ρ S)) :
      f (a p) ≅ p.1.repr :=
    ((TauCeti.SimpleClasses.classOf_eq_iff_nonempty_iso (f (a p)) p.1.repr).mp
      ((ha p).trans (TauCeti.SimpleClasses.classOf_repr p.1).symm)).some
  refine ⟨e ≪≫ biproductEquivIso a f ≪≫
    biproduct.mapIso (f := fun p ↦ f (a p)) (g := fun p ↦ p.1.repr) ei ≪≫
    biproductSigmaIso (fun (S : TauCeti.SimpleClasses (FDRep F G))
      (_ : Fin (repMultiplicity ρ S)) ↦ S.repr)⟩

private noncomputable def fdRepBiproductEquivDirectSum {F : Type u} {G : Type v} [Field F] [Group G]
    {ι : Type*} [Fintype ι] [DecidableEq ι] (X : ι → FDRep.{u} F G) [HasBiproduct X] :
    Representation.Equiv (⨁ X).ρ (Representation.directSum fun i ↦ (X i).ρ) := by
  let B : FDRep.{u} F G := ⨁ X
  let fwd : B →ₗ[F] (DirectSum ι fun i ↦ (X i : Type u)) :=
    ∑ i : ι, DirectSum.lof F ι (fun j ↦ (X j : Type u)) i ∘ₗ (biproduct.π X i).hom.hom.hom
  let bwd : (DirectSum ι fun i ↦ (X i : Type u)) →ₗ[F] B :=
    DirectSum.toModule F ι B fun i ↦ (biproduct.ι X i).hom.hom.hom
  have hleft : ∀ x : B, bwd (fwd x) = x := by
    intro x
    simp only [fwd, bwd, LinearMap.sum_apply, LinearMap.comp_apply, map_sum, DirectSum.toModule_lof]
    have hsum : ∀ s : Finset ι,
        (∑ i ∈ s, (biproduct.ι X i).hom.hom.hom ((biproduct.π X i).hom.hom.hom x)) =
          (∑ i ∈ s, biproduct.π X i ≫ biproduct.ι X i).hom.hom.hom x := by
      intro s
      induction s using Finset.induction_on with
      | empty => simp
      | insert a s ha ih =>
        rw [Finset.sum_insert ha, Finset.sum_insert ha, ih]
        rfl
    rw [hsum Finset.univ, biproduct.total]
    rfl
  have hright : ∀ y : DirectSum ι fun i ↦ (X i : Type u), fwd (bwd y) = y := by
    intro y
    have hcomp : fwd.comp bwd = LinearMap.id :=
      DirectSum.linearMap_ext F fun j ↦ LinearMap.ext fun v ↦ ?_
    · exact LinearMap.congr_fun hcomp y
    simp only [fwd, bwd, LinearMap.comp_apply, DirectSum.toModule_lof, LinearMap.sum_apply]
    rw [Finset.sum_eq_single j]
    · have hij : (biproduct.ι X j ≫ biproduct.π X j).hom.hom.hom v = v := by
        rw [biproduct.ι_π]
        simp
      exact congrArg (DirectSum.lof F ι (fun l ↦ (X l : Type u)) j) hij
    · intro i _ hij
      have h0 : (biproduct.ι X j ≫ biproduct.π X i).hom.hom.hom v = 0 := by
        rw [biproduct.ι_π_ne _ hij.symm]; rfl
      change DirectSum.lof F ι (fun l ↦ (X l : Type u)) i
        ((biproduct.ι X j ≫ biproduct.π X i).hom.hom.hom v) = 0
      rw [h0, map_zero]
    · intro hj
      exact False.elim (hj (Finset.mem_univ j))
  refine Representation.Equiv.mk
    (LinearEquiv.ofLinearMap fwd bwd (LinearMap.ext hright) (LinearMap.ext hleft)) fun g ↦ ?_
  refine LinearMap.ext fun x ↦ ?_
  change fwd (B.ρ g x) = Representation.directSum (fun j ↦ (X j).ρ) g (fwd x)
  simp only [fwd, LinearMap.sum_apply, LinearMap.comp_apply, Representation.directSum_apply,
    map_sum, DirectSum.lmap_lof]
  refine Finset.sum_congr rfl fun l _ ↦ ?_
  exact congrArg (DirectSum.lof F ι (fun m ↦ (X m : Type u)) l)
    (LinearMap.congr_fun (FDRep.hom_hom_hom_comm (biproduct.π X l) g) x)

/-- **Isotypic direct-sum decomposition for arbitrary carrier universes**: any finite-dimensional
`F`-representation `ρ` is equivalent to the external direct sum of `repMultiplicity ρ S` copies
of `S.repr.ρ` over all simple isomorphism classes `S`. -/
theorem exists_isotypic_equiv_directSum {F G V : Type*} [Field F] [Group G] [Finite G]
    [NeZero (Nat.card G : F)] [AddCommGroup V] [Module F V] [FiniteDimensional F V]
    (ρ : Representation F G V) :
    Nonempty (ρ.Equiv (Representation.directSum
      fun p : Σ S : TauCeti.SimpleClasses (FDRep F G), Fin (repMultiplicity ρ S) ↦
        p.1.repr.ρ)) := by
  classical
  cases nonempty_fintype (TauCeti.SimpleClasses (FDRep F G))
  let _ : HasFiniteBiproducts (FDRep F G) := Abelian.hasFiniteBiproducts
  obtain ⟨eFD⟩ := exists_isotypic_iso_fdRep (V := (FDRep.ofShrink ρ)) (FDRep.ofShrink ρ).ρ
  have hmult : ∀ S, repMultiplicity (FDRep.ofShrink ρ).ρ S = repMultiplicity ρ S :=
    fun S ↦ repMultiplicity_congr (FDRep.ofShrinkEquiv ρ) S
  let eIdx :
      (Σ S : TauCeti.SimpleClasses (FDRep F G), Fin (repMultiplicity (FDRep.ofShrink ρ).ρ S)) ≃
      (Σ S : TauCeti.SimpleClasses (FDRep F G), Fin (repMultiplicity ρ S)) :=
    Equiv.sigmaCongrRight fun S ↦ finCongr (hmult S)
  let eSigma : (⨁ fun S : TauCeti.SimpleClasses (FDRep F G) ↦
        ⨁ fun _ : Fin (repMultiplicity (FDRep.ofShrink ρ).ρ S) ↦ S.repr) ≅
      (⨁ fun p : Σ S : TauCeti.SimpleClasses (FDRep F G), Fin (repMultiplicity ρ S) ↦
        p.1.repr) :=
    (biproductSigmaIso (fun (S : TauCeti.SimpleClasses (FDRep F G))
      (_ : Fin (repMultiplicity (FDRep.ofShrink ρ).ρ S)) ↦ S.repr)).symm ≪≫
      (biproductEquivIso eIdx
        (fun p : Σ S : TauCeti.SimpleClasses (FDRep F G), Fin (repMultiplicity ρ S) ↦
          p.1.repr)).symm
  refine ⟨(FDRep.ofShrinkEquiv ρ).symm.trans ?_⟩
  exact (FDRep.isoToEquiv (eFD ≪≫ eSigma)).trans (fdRepBiproductEquivDirectSum _)

private noncomputable def intertwiningMapLeftRegularEquivDual
    {F G U : Type*} [Field F] [Group G] [Fintype G] [AddCommGroup U] [Module F U]
    (τ : Representation F G U) :
    τ.IntertwiningMap (Representation.leftRegular F G) ≃ₗ[F] Module.Dual F U := by
  classical
  let toFun (f : τ.IntertwiningMap (Representation.leftRegular F G)) : Module.Dual F U :=
    { toFun := fun u ↦ (f u).coeff 1
      map_add' := fun u v ↦ by simp
      map_smul' := fun r u ↦ by simp }
  let invLin (φ : Module.Dual F U) : U →ₗ[F] F[G] :=
    { toFun := fun u ↦ ∑ g : G, MonoidAlgebra.single g (φ (τ g⁻¹ u))
      map_add' := fun u v ↦ by simp only [map_add, MonoidAlgebra.single_add, Finset.sum_add_distrib]
      map_smul' := fun r u ↦ by
        simp only [map_smul, MonoidAlgebra.smul_single, Finset.smul_sum, RingHom.id_apply] }
  have hinv_inter (φ : Module.Dual F U) (x : G) (u : U) :
      invLin φ (τ x u) = Representation.leftRegular F G x (invLin φ u) := by
    simp only [invLin, LinearMap.coe_mk, AddHom.coe_mk, map_sum,
      Representation.ofMulAction_single, smul_eq_mul]
    symm
    refine Fintype.sum_equiv (Equiv.mulLeft x) _ _ fun g ↦ ?_
    congr 2
    simp only [Equiv.coe_mulLeft, mul_inv_rev, map_mul, mul_apply_eq_comp]
    have hxx : τ x⁻¹ (τ x u) = u := by
      rw [← LinearMap.comp_apply, ← Module.End.mul_eq_comp, ← map_mul, inv_mul_cancel,
        map_one, one_apply_eq_self]
    rw [hxx]
  have hcoeff_inv (φ : Module.Dual F U) (u : U) (g : G) :
      (invLin φ u).coeff g = φ (τ g⁻¹ u) := by
    simp only [invLin, LinearMap.coe_mk, AddHom.coe_mk, MonoidAlgebra.coeff_sum,
      MonoidAlgebra.coeff_single, Finset.sum_apply', Finsupp.single_apply]
    rw [Finset.sum_eq_single g (fun _ _ hhg ↦ ite_eq_right_iff.mpr fun hgh ↦ False.elim (hhg hgh))
      (fun hmem ↦ False.elim (hmem (Finset.mem_univ g)))]
    simp
  exact
    { toFun := toFun
      invFun := fun φ ↦ ⟨invLin φ, fun x ↦ LinearMap.ext (hinv_inter φ x)⟩
      left_inv := fun f ↦ by
        apply Representation.IntertwiningMap.ext; ext u g
        change (invLin (toFun f) u).coeff g = (f u).coeff g
        rw [hcoeff_inv]
        have hf := congrArg (fun z : F[G] ↦ z.coeff 1)
          (Representation.IntertwiningMap.isIntertwining τ (Representation.leftRegular F G) f g⁻¹ u)
        simpa [toFun, Representation.coeff_ofMulAction] using hf
      right_inv := fun φ ↦ by
        ext u; change (invLin φ u).coeff 1 = φ u
        rw [hcoeff_inv, inv_one, map_one, one_apply_eq_self]
      map_add' := fun _ _ ↦ by ext u; simp [toFun]
      map_smul' := fun _ _ ↦ by ext u; simp [toFun] }

/-- Every simple representation `S` occurs with strictly positive multiplicity in the left regular
representation `Representation.leftRegular F G`. -/
theorem repMultiplicity_leftRegular_pos {F G : Type*} [Field F] [Group G] [Finite G]
    [NeZero (Nat.card G : F)] (S : TauCeti.SimpleClasses (FDRep F G)) :
    0 < repMultiplicity (Representation.leftRegular F G) S := by
  classical
  cases nonempty_fintype G
  have hirr : Representation.IsIrreducible S.repr.ρ :=
    (FDRep.simple_iff_isIrreducible S.repr).mp inferInstance
  have : Nontrivial S.repr := hirr.nontrivial
  obtain ⟨v₀, hv₀⟩ := exists_ne (0 : S.repr)
  let b := Module.finBasis F S.repr
  have hcoord_ex : ∃ i, b.coord i v₀ ≠ 0 := by
    by_contra! hall
    apply hv₀
    rw [← b.sum_repr v₀]
    refine Finset.sum_eq_zero fun i _ ↦ ?_
    have h0 : b.repr v₀ i = 0 := hall i
    rw [h0, zero_smul]
  obtain ⟨i₀, hi₀⟩ := hcoord_ex
  let φ₀ := (intertwiningMapLeftRegularEquivDual S.repr.ρ).symm (b.coord i₀)
  let ψ : Representation.IntertwiningMap S.repr.ρ
      (FDRep.ofShrink (Representation.leftRegular F G)).ρ :=
    (FDRep.ofShrinkEquiv (Representation.leftRegular F G)).symm.toIntertwiningMap.comp φ₀
  let fHom : S.repr ⟶ FDRep.ofShrink (Representation.leftRegular F G) :=
    (FDRep.forget₂HomLinearEquiv S.repr (FDRep.ofShrink (Representation.leftRegular F G)))
      (Rep.ofHom ψ)
  have hf_ne : fHom ≠ 0 := by
    intro h0
    have hv : fHom.hom.hom.hom v₀ = 0 := by rw [h0]; rfl
    have hψv : ψ v₀ = 0 := hv
    have hφv : φ₀ v₀ = 0 :=
      (FDRep.ofShrinkEquiv (Representation.leftRegular F G)).symm.injective (by simpa [ψ] using hψv)
    have hc : (intertwiningMapLeftRegularEquivDual S.repr.ρ φ₀) v₀ = 0 := by
      change (φ₀ v₀).coeff 1 = 0
      rw [hφv]
      simp
    rw [LinearEquiv.apply_symm_apply] at hc
    exact hi₀ hc
  rw [repMultiplicity_def, ← TauCeti.SimpleClasses.classOf_repr S, pos_iff_ne_zero]
  exact (TauCeti.simpleMultiplicities_apply_classOf_ne_zero_iff
    (FDRep.ofShrink (Representation.leftRegular F G)) S.repr).mpr ⟨fHom, hf_ne⟩

/-- Over `ℂ`, the multiplicity of each simple representation `S` in the regular representation
equals its dimension `Module.finrank ℂ S.repr`. -/
theorem repMultiplicity_leftRegular_complex {G : Type*} [Group G] [Finite G]
    (S : TauCeti.SimpleClasses (FDRep ℂ G)) :
    repMultiplicity (Representation.leftRegular ℂ G) S = Module.finrank ℂ S.repr := by
  cases nonempty_fintype G
  have : NeZero (Nat.card G : ℂ) := ⟨Nat.cast_ne_zero.mpr Nat.card_pos.ne'⟩
  let eShrink := FDRep.ofShrinkEquiv (Representation.leftRegular ℂ G)
  let eHom : (S.repr ⟶ FDRep.ofShrink (Representation.leftRegular ℂ G)) ≃ₗ[ℂ]
      Representation.IntertwiningMap S.repr.ρ (Representation.leftRegular ℂ G) :=
    (FDRep.forget₂HomLinearEquiv S.repr
      (FDRep.ofShrink (Representation.leftRegular ℂ G))).symm.trans
      { toFun := fun g ↦ eShrink.toIntertwiningMap.comp g.hom
        invFun := fun g ↦ Rep.ofHom (eShrink.symm.toIntertwiningMap.comp g)
        left_inv := fun g ↦ by
          apply Rep.hom_ext
          apply Representation.IntertwiningMap.ext
          ext x : 1
          exact eShrink.symm_apply_apply _
        right_inv := fun g ↦ by
          apply Representation.IntertwiningMap.ext
          ext x : 1
          exact eShrink.apply_symm_apply _
        map_add' := fun g₁ g₂ ↦ by
          apply Representation.IntertwiningMap.ext
          ext x : 1
          change eShrink (g₁.hom x + g₂.hom x) = eShrink (g₁.hom x) + eShrink (g₂.hom x)
          exact map_add eShrink _ _
        map_smul' := fun c g ↦ by
          apply Representation.IntertwiningMap.ext
          ext x : 1
          change eShrink (c • g.hom x) = c • eShrink (g.hom x)
          exact map_smul eShrink _ _ }
  rw [repMultiplicity_def]
  nth_rw 1 [← TauCeti.SimpleClasses.classOf_repr S]
  rw [← TauCeti.finrank_hom_simple_eq_simpleMultiplicities ℂ S.repr
      (FDRep.ofShrink (Representation.leftRegular ℂ G)),
    eHom.finrank_eq, (intertwiningMapLeftRegularEquivDual S.repr.ρ).finrank_eq,
    Subspace.dual_finrank_eq]

/-- The minimum dimension `r` of a nontrivial irreducible `F`-representation of `G`. -/
noncomputable def minNontrivialRepDim (F G : Type*) [Field F] [Group G] [Finite G] : ℕ :=
  sInf {d : ℕ | ∃ S : TauCeti.SimpleClasses (FDRep F G),
    ¬isTrivialSimpleClass S ∧ Module.finrank F S.repr = d}

theorem minNontrivialRepDim_def (F G : Type*) [Field F] [Group G] [Finite G] :
    minNontrivialRepDim F G =
      sInf {d : ℕ | ∃ S : TauCeti.SimpleClasses (FDRep F G),
        ¬isTrivialSimpleClass S ∧ Module.finrank F S.repr = d} := rfl

private lemma isTrivial_of_forall_simple_isTrivial {F G W : Type*} [Field F] [Group G]
    [Finite G] [NeZero (Nat.card G : F)] [AddCommGroup W] [Module F W] [FiniteDimensional F W]
    (σ : Representation F G W)
    (hall : ∀ S : TauCeti.SimpleClasses (FDRep F G),
      0 < repMultiplicity σ S → isTrivialSimpleClass S) :
    Representation.IsTrivial σ := by
  obtain ⟨e⟩ := exists_isotypic_equiv_directSum σ
  refine ⟨fun g ↦ LinearMap.ext fun w ↦ ?_⟩
  apply e.injective
  have hc := LinearMap.congr_fun (e.isIntertwining' g) w
  refine hc.trans ?_
  ext p
  have hp_pos : 0 < repMultiplicity σ p.1 := Nat.lt_of_le_of_lt (Nat.zero_le _) p.2.2
  have htriv_p : Representation.IsTrivial p.1.repr.ρ :=
    (isTrivialSimpleClass_iff_isTrivial p.1).mp (hall p.1 hp_pos)
  simp only [Representation.directSum_apply]
  exact LinearMap.congr_fun (htriv_p.out g) _

private lemma minNontrivialRepDim_set_nonempty {F G : Type*} [Field F] [Group G] [Finite G]
    [NeZero (Nat.card G : F)] [Nontrivial G] :
    {d : ℕ | ∃ S : TauCeti.SimpleClasses (FDRep F G),
      ¬isTrivialSimpleClass S ∧ Module.finrank F S.repr = d}.Nonempty := by
  by_contra! hne
  have hall : ∀ S : TauCeti.SimpleClasses (FDRep F G),
      0 < repMultiplicity (Representation.leftRegular F G) S → isTrivialSimpleClass S := by
    intro S _
    by_contra hnt
    rw [Set.ext_iff] at hne
    exact (hne (Module.finrank F S.repr)).mp ⟨S, hnt, rfl⟩
  have htriv := isTrivial_of_forall_simple_isTrivial (Representation.leftRegular F G) hall
  obtain ⟨g₀, hg₀⟩ := exists_ne (1 : G)
  have hact := LinearMap.congr_fun (htriv.out g₀) (MonoidAlgebra.single (1 : G) (1 : F))
  have hmul : Representation.leftRegular F G g₀ (MonoidAlgebra.single (1 : G) (1 : F)) =
      MonoidAlgebra.single (g₀ * 1) (1 : F) :=
    Representation.ofMulAction_single (k := F) (G := G) (H := G) g₀ (1 : G) (1 : F)
  rw [hmul, mul_one] at hact
  have hcoeff := congrArg (fun z : F[G] ↦ z.coeff g₀) hact
  simp [hg₀] at hcoeff

/-- When `G` is nontrivial, `1 ≤ minNontrivialRepDim F G`. -/
theorem one_le_minNontrivialRepDim {F G : Type*} [Field F] [Group G] [Finite G]
    [NeZero (Nat.card G : F)] [Nontrivial G] :
    1 ≤ minNontrivialRepDim F G := by
  obtain ⟨S, _, hdim⟩ := Nat.sInf_mem (minNontrivialRepDim_set_nonempty (F := F) (G := G))
  have : Nontrivial S.repr :=
    (FDRep.simple_iff_isIrreducible S.repr).mp inferInstance |>.nontrivial
  rw [minNontrivialRepDim_def, ← hdim]
  exact Module.finrank_pos

/-- Every nontrivial finite-dimensional `F`-representation `σ` of `G` has dimension at least
`minNontrivialRepDim F G`. -/
theorem minNontrivialRepDim_le_finrank_of_nontrivial {F G W : Type*} [Field F] [Group G]
    [Finite G] [NeZero (Nat.card G : F)]
    [AddCommGroup W] [Module F W] [FiniteDimensional F W]
    (σ : Representation F G W) (hσ : ¬Representation.IsTrivial σ) :
    minNontrivialRepDim F G ≤ Module.finrank F W := by
  have hexS : ∃ S : TauCeti.SimpleClasses (FDRep F G),
      0 < repMultiplicity σ S ∧ ¬isTrivialSimpleClass S := by
    by_contra! hall
    exact hσ (isTrivial_of_forall_simple_isTrivial σ hall)
  obtain ⟨S₀, hpos, hnt⟩ := hexS
  have hmin_le : minNontrivialRepDim F G ≤ Module.finrank F S₀.repr :=
    Nat.sInf_le ⟨S₀, hnt, rfl⟩
  have hne0 : TauCeti.simpleMultiplicities (FDRep.ofShrink σ)
      (TauCeti.SimpleClasses.classOf S₀.repr) ≠ 0 := by
    rw [TauCeti.SimpleClasses.classOf_repr S₀]
    exact hpos.ne'
  obtain ⟨fHom, hf_ne⟩ :=
    (TauCeti.simpleMultiplicities_apply_classOf_ne_zero_iff (FDRep.ofShrink σ) S₀.repr).mp hne0
  have hirr : Representation.IsIrreducible S₀.repr.ρ :=
    (FDRep.simple_iff_isIrreducible S₀.repr).mp inferInstance
  let fInt : Representation.IntertwiningMap S₀.repr.ρ (FDRep.ofShrink σ).ρ :=
    ((FDRep.forget₂HomLinearEquiv S₀.repr (FDRep.ofShrink σ)).symm fHom).hom
  let K : Subrepresentation S₀.repr.ρ :=
    { toSubmodule := LinearMap.ker fInt.toLinearMap
      apply_mem_toSubmodule := fun g x hx ↦ by
        rw [LinearMap.mem_ker] at hx ⊢
        have hc := LinearMap.congr_fun (fInt.isIntertwining' g) x
        simp only [LinearMap.comp_apply] at hc
        rw [hc, hx, map_zero] }
  have hK_ne_top : K ≠ ⊤ := by
    intro htop
    apply hf_ne
    apply Action.Hom.ext
    ext x
    have hx : x ∈ K.toSubmodule := by rw [htop]; trivial
    exact LinearMap.mem_ker.mp hx
  have hK_bot : K.toSubmodule = ⊥ :=
    congrArg Subrepresentation.toSubmodule (hirr.eq_bot_or_eq_top K |>.resolve_right hK_ne_top)
  have hinj : Function.Injective fHom.hom.hom.hom := LinearMap.ker_eq_bot.mp hK_bot
  calc
    minNontrivialRepDim F G ≤ Module.finrank F S₀.repr := hmin_le
    _ ≤ Module.finrank F (FDRep.ofShrink σ) := LinearMap.finrank_le_finrank_of_injective hinj
    _ = Module.finrank F W := FDRep.finrank_ofShrink σ

/-- When `G` is nontrivial, there exists a nontrivial finite-dimensional `F`-representation of `G`
whose dimension equals `minNontrivialRepDim F G`. -/
theorem exists_nontrivial_rep_finrank_eq_minNontrivialRepDim {F : Type u} {G : Type*}
    [Field F] [Group G] [Finite G] [NeZero (Nat.card G : F)] [Nontrivial G] :
    ∃ (W : Type u) (_ : AddCommGroup W) (_ : Module F W) (_ : FiniteDimensional F W)
      (σ : Representation F G W),
      ¬Representation.IsTrivial σ ∧ Module.finrank F W = minNontrivialRepDim F G := by
  obtain ⟨S, hS_nt, hS_dim⟩ := Nat.sInf_mem (minNontrivialRepDim_set_nonempty (F := F) (G := G))
  refine ⟨S.repr, inferInstance, inferInstance, inferInstance, S.repr.ρ, ?_, hS_dim⟩
  rwa [← isTrivialSimpleClass_iff_isTrivial]

end MultiplicitiesAndMinDim

end Papers.arxiv_2411_17434
