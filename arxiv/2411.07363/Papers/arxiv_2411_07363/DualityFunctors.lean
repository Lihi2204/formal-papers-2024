module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Safal Raman Aryal, "Intuitionistic logic,
   dual intuitionistic logic, and modality", arXiv:2411.07363 (v1),
   https://arxiv.org/abs/2411.07363. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Order.Frame.Point
public import Mathlib.Topology.AlexandrovDiscrete
public import Papers.arxiv_2411_07363.CoheytingAlgebra
public import Papers.arxiv_2411_07363.HeytingOpenSets

/-!
# Section 2: Abstract Duality, Open Maps, and Frame–Space Functors

This module formalizes Section 2 (*Abstract duality and functors*, `coheyting.tex`, lines 374–562)
together with the categorical functor-dualization and closed-set Stone representation bridges in
Section 3 (`coheyting.tex`, lines 677–720) of Safal Raman Aryal, *Intuitionistic logic, dual
intuitionistic logic, and modality* (`arXiv:2411.07363v1`), under standard Lean axioms.

Starting from open-set characterizations of continuous maps and open maps, we construct the
contravariant prime-filter pullback `primeFilterPullback` along bounded lattice and Heyting
algebra homomorphisms, prove its continuity with respect to the Stone topology on `PrimeFilterSpec`
and its naturality with respect to Stone's embedding `stoneHeytingHom`, and bundle the contravariant
spectrum functor `heytSpecFunctor : HeytAlg.{u} ⥤ TopCat.{u}ᵒᵖ`. We then study when the open-set
preimage frame homomorphism `TopologicalSpace.Opens.comap f` preserves Heyting implication: we
prove the unconditional sufficiency of openness (`opensComapHeytingHomOfIsOpenMap`), establish the
exact universal preimage-interior and preimage-closure characterizations (`opensComap_map_himp_iff`,
`opensComap_map_himp_iff_preimage_closure`), prove the sharp equivalence with `IsOpenMap f` when
the codomain is Alexandrov-discrete (in particular finite) and `T₀`
(`opensComap_preserves_himp_iff_isOpenMap_of_alexandrov_t0`,
`opensComap_preserves_himp_iff_isOpenMap_of_finite_t0`), and give a two-point counterexample on
`Bool` showing that continuity, bijectivity, and Heyting-homomorphism pullback do not imply openness
in general (`exists_continuous_bijective_heytingPullback_not_isOpenMap`).

In the categorical setting, we construct the open-set frame functor
`topToFrmOpFunctor : TopCat.{u} ⥤ Frm.{u}ᵒᵖ` and both contravariant spectrum functors from frames
to spaces: `frmPrimeSpecFunctor` (via ordinary prime filters `PrimeFilterSpec H`) and
`frmPointFunctor` (via localic points / completely prime filters `Locale.PT H`). We establish the
point-free Johnstone adjunction `adjunctionTopToFrmOpPoint : topToFrmOpFunctor ⊣
frmPointFunctor.leftOp`, the bounded-distributive-lattice Stone adjunction
`adjunctionTopToBddDistLatOpPrimeSpec : topToBddDistLatOpFunctor ⊣
bddDistLatPrimeSpecFunctor.leftOp`, the homeomorphism `Locale.PT H ≃ₜ PrimeFilterSpec H` for finite
frames (`homeomorphPTPrimeFilterSpecOfFinite`), and the impossibility of an adjunction
`topToFrmOpFunctor.{0} ⊣ frmPrimeSpecFunctor.{0}.leftOp` using the pointless atomless complete
Boolean frame of regular opens of `ℚ` (`isEmpty_adjunction_topToFrmOp_primeSpec`). Finally, we
formalize opposite-functor dualization for `frmPointFunctor` and `coheytSpecFunctor`, and prove
James's dual Stone representation theorem embedding every co-Heyting algebra `H` into
`TopologicalSpace.Closeds (PrimeFilterSpec Hᵒᵈ)` (`coheytingStoneClosedsHom`,
`coheytingStoneClosedsHom_injective`, `coheytingStoneClosedsOrderIsoOfFinite`).

## Main declarations

- `continuous_iff_forall_opens_preimage`, `isOpenMap_iff_forall_opens_image`: open-set
  characterizations of continuous and open maps.
- `primeFilterPullback`, `mem_primeFilterPullback_iff`,
  `preimage_primeFilterPullback_stoneBasisSet`, `continuous_primeFilterPullback_boundedLatticeHom`,
  `continuous_primeFilterPullback`, `stoneHeytingHom_apply_map`, `primeFilterPullback_id`,
  `primeFilterPullback_comp`, `heytSpecFunctor`: contravariant prime-filter pullback, Stone
  continuity, naturality, and the functor `HeytAlg.{u} ⥤ TopCat.{u}ᵒᵖ`.
- `opensComap_himp_of_isOpenMap`, `preimage_coe_himp_of_isOpenMap`,
  `opensComapHeytingHomOfIsOpenMap`, `opensComap_map_himp_iff`,
  `opensComap_map_himp_iff_preimage_closure`,
  `opensComap_preserves_himp_iff_isOpenMap_of_alexandrov_t0`,
  `opensComap_preserves_himp_iff_isOpenMap_of_finite_t0`,
  `exists_continuous_bijective_heytingPullback_not_isOpenMap`: Heyting-implication preservation by
  open-set preimage, universal interior/closure criteria, Alexandrov-discrete `T₀` openness
  equivalence, and the indiscrete `Bool` counterexample.
- `topToFrmOpFunctor`, `frmPrimeSpecFunctor`, `frmPointFunctor`, `adjunctionTopToFrmOpPoint`,
  `topToFrmOpPointHomEquiv`, `topToBddDistLatOpFunctor`, `bddDistLatPrimeSpecFunctor`,
  `adjunctionTopToBddDistLatOpPrimeSpec`, `topToBddDistLatOpPrimeSpecHomEquiv`,
  `homeomorphPTPrimeFilterSpecOfFinite`, `isEmpty_adjunction_topToFrmOp_primeSpec`: frame–space
  functors, localic and Stone adjunctions, finite-frame spectrum agreement, and non-existence of a
  frame adjunction for ordinary prime filters.
- `frmPointFunctor_leftOp_eq_localePt`, `frmPointFunctorLeftOpRightOpIso`, `coheytSpecFunctor`,
  `coheytingStoneClosedsHom`, `coheytingStoneClosedsHom_le_iff`,
  `coheytingStoneClosedsHom_injective`, `coheytingStoneClosedsOrderIsoOfFinite`,
  `coheytingStoneClosedsHom_eval_eq_top_iff`, `coheytingStoneClosedsHom_eval_eq_bot_iff`:
  opposite-functor dualization and James's dual Stone embedding of co-Heyting algebras into lattices
  of closed sets.

## Source correspondence

- Definitions 2.0.1–2.0.2 & Proposition 2.0.1 (`coheyting.tex`, lines 380–411):
  `continuous_iff_forall_opens_preimage`, `isOpenMap_iff_forall_opens_image`,
  `primeFilterPullback`, `preimage_primeFilterPullback_stoneBasisSet`,
  `continuous_primeFilterPullback`, `stoneHeytingHom_apply_map`, `heytSpecFunctor`.
- Frame-pullback remark & Proposition 2.0.2 (`coheyting.tex`, lines 412–436):
  `opensComap_himp_of_isOpenMap`, `preimage_coe_himp_of_isOpenMap`,
  `opensComapHeytingHomOfIsOpenMap`, `opensComap_map_himp_iff`,
  `opensComap_map_himp_iff_preimage_closure`,
  `opensComap_preserves_himp_iff_isOpenMap_of_alexandrov_t0`,
  `opensComap_preserves_himp_iff_isOpenMap_of_finite_t0`,
  `exists_continuous_bijective_heytingPullback_not_isOpenMap`.
- Definitions 2.0.3–2.0.5 & Propositions 2.0.3–2.0.5 (`coheyting.tex`, lines 442–559):
  `topToFrmOpFunctor`, `frmPrimeSpecFunctor`, `frmPointFunctor`, `adjunctionTopToFrmOpPoint`,
  `topToFrmOpPointHomEquiv`, `topToBddDistLatOpFunctor`, `bddDistLatPrimeSpecFunctor`,
  `adjunctionTopToBddDistLatOpPrimeSpec`, `homeomorphPTPrimeFilterSpecOfFinite`,
  `isEmpty_adjunction_topToFrmOp_primeSpec`.
- Section 3 functor dualization & closed-set Stone representation (`coheyting.tex`, lines 677–720):
  `frmPointFunctor_leftOp_eq_localePt`, `frmPointFunctorLeftOpRightOpIso`, `coheytSpecFunctor`,
  `coheytingStoneClosedsHom`, `coheytingStoneClosedsHom_le_iff`,
  `coheytingStoneClosedsHom_injective`, `coheytingStoneClosedsOrderIsoOfFinite`,
  `DualIntFormula.map_coheytingHom_eval`, `coheytingStoneClosedsHom_eval_eq_top_iff`,
  `coheytingStoneClosedsHom_eval_eq_bot_iff`.
-/

@[expose] public section

namespace Papers.arxiv_2411_07363

open CategoryTheory Opposite Order OrderDual Set TopologicalSpace Topology

universe u v w

/-! ### Continuous Maps, Open Maps, and Contravariant Prime-Filter Pullback -/

section PrimeFilterPullback

/-- Open-set preimage characterization of continuity: a map `f : X → Y` between topological spaces
is continuous if and only if `f ⁻¹' U` is open in `X` for every bundled open set `U : Opens Y`. -/
theorem continuous_iff_forall_opens_preimage {X : Type u} {Y : Type v} [TopologicalSpace X]
    [TopologicalSpace Y] (f : X → Y) :
    Continuous f ↔ ∀ U : TopologicalSpace.Opens Y, IsOpen (f ⁻¹' U) :=
  ⟨fun hf U ↦ U.isOpen.preimage hf, fun h ↦ continuous_def.mpr fun s hs ↦ h ⟨s, hs⟩⟩

/-- Open-set image characterization of open maps: a map `f : X → Y` between topological spaces is
an open map if and only if `f '' U` is open in `Y` for every bundled open set `U : Opens X`. -/
theorem isOpenMap_iff_forall_opens_image {X : Type u} {Y : Type v} [TopologicalSpace X]
    [TopologicalSpace Y] (f : X → Y) :
    IsOpenMap f ↔ ∀ U : TopologicalSpace.Opens X, IsOpen (f '' U) :=
  ⟨fun ho U ↦ ho U U.isOpen, fun h s hs ↦ h ⟨s, hs⟩⟩

/-- Contravariant pullback of prime filters along a bounded lattice homomorphism
`φ : BoundedLatticeHom H K`, sending each prime filter `Q : PrimeFilterSpec K` to `φ⁻¹(Q)`. -/
def primeFilterPullback {H : Type u} {K : Type v} [DistribLattice H] [BoundedOrder H]
    [DistribLattice K] [BoundedOrder K] (φ : BoundedLatticeHom H K) (Q : PrimeFilterSpec K) :
    PrimeFilterSpec H :=
  ⟨{ dual :=
      { carrier := {a : Hᵒᵈ | φ (ofDual a) ∈ Q.1}
        lower' := fun {_ _} hab ha ↦ Q.1.mem_of_le (OrderHomClass.mono φ hab) ha
        nonempty' := ⟨toDual ⊤, by change φ ⊤ ∈ Q.1; rw [map_top]; exact Q.1.top_mem⟩
        directed' := fun a ha b hb ↦
          ⟨toDual (ofDual a ⊓ ofDual b),
            by change φ (ofDual a ⊓ ofDual b) ∈ Q.1; rw [map_inf]; exact Q.1.inf_mem ha hb,
            by change ofDual a ⊓ ofDual b ≤ ofDual a; exact inf_le_left,
            by change ofDual a ⊓ ofDual b ≤ ofDual b; exact inf_le_right⟩ } },
    by
      refine { compl_ideal := { IsLowerSet := ?_, Nonempty := ?_, Directed := ?_ } }
      · exact fun {_ _} hab hb ha ↦ hb (Q.1.mem_of_le (OrderHomClass.mono φ hab) ha)
      · refine ⟨⊥, fun hb ↦ ?_⟩
        obtain ⟨m, hm⟩ := Q.2.compl_ideal.Nonempty
        have hb' : φ ⊥ ∈ Q.1 := hb
        rw [map_bot] at hb'
        exact hm (Q.1.mem_of_le bot_le hb')
      · intro a ha b hb
        obtain ⟨z, hz, haz, hbz⟩ := Q.2.compl_ideal.Directed (φ a) ha (φ b) hb
        refine ⟨a ⊔ b, fun hab ↦ hz ?_, le_sup_left, le_sup_right⟩
        have hsup : φ (a ⊔ b) ∈ Q.1 := hab
        rw [map_sup] at hsup
        exact Q.1.mem_of_le (sup_le haz hbz) hsup⟩

/-- Underlying filter characterization of `primeFilterPullback`: an element `h : H` belongs to
`(primeFilterPullback φ Q).1` if and only if `φ h ∈ Q.1`. -/
@[simp, grind =]
theorem mem_primeFilterPullback_iff {H : Type u} {K : Type v} [DistribLattice H] [BoundedOrder H]
    [DistribLattice K] [BoundedOrder K] {φ : BoundedLatticeHom H K} {Q : PrimeFilterSpec K}
    {h : H} :
    h ∈ (primeFilterPullback φ Q).1 ↔ φ h ∈ Q.1 := Iff.rfl

/-- Preimage of the basic Stone open `stoneBasisSet h` under `primeFilterPullback φ` equals
`stoneBasisSet (φ h)`. -/
@[grind =]
theorem preimage_primeFilterPullback_stoneBasisSet {H : Type u} {K : Type v} [DistribLattice H]
    [BoundedOrder H] [DistribLattice K] [BoundedOrder K] (φ : BoundedLatticeHom H K) (h : H) :
    primeFilterPullback φ ⁻¹' stoneBasisSet h = stoneBasisSet (φ h) := rfl

/-- For every bounded lattice homomorphism `φ : BoundedLatticeHom H K`, the induced map
`primeFilterPullback φ : PrimeFilterSpec K → PrimeFilterSpec H` is continuous for the Stone
topologies. -/
theorem continuous_primeFilterPullback_boundedLatticeHom {H : Type u} {K : Type v}
    [DistribLattice H] [BoundedOrder H] [DistribLattice K] [BoundedOrder K]
    (φ : BoundedLatticeHom H K) :
    Continuous (primeFilterPullback φ) := by
  refine continuous_generateFrom_iff.mpr ?_
  rintro _ ⟨h, rfl⟩
  rw [preimage_primeFilterPullback_stoneBasisSet]
  exact isOpen_stoneBasisSet (φ h)

/-- Every Heyting algebra homomorphism `φ : HeytingHom H K` induces a continuous map
`PrimeFilterSpec K → PrimeFilterSpec H` by pulling back prime filters. -/
theorem continuous_primeFilterPullback {H : Type u} {K : Type v} [HeytingAlgebra H]
    [HeytingAlgebra K] (φ : HeytingHom H K) :
    Continuous (primeFilterPullback (φ : BoundedLatticeHom H K)) :=
  continuous_primeFilterPullback_boundedLatticeHom (φ : BoundedLatticeHom H K)

/-- Naturality of Stone's representation homomorphism `stoneHeytingHom` with respect to
`primeFilterPullback`: pulling back `stoneHeytingHom H h` along `primeFilterPullback φ` recovers
`stoneHeytingHom K (φ h)`. -/
theorem stoneHeytingHom_apply_map {H : Type u} {K : Type v} [HeytingAlgebra H] [HeytingAlgebra K]
    (φ : HeytingHom H K) (h : H) :
    stoneHeytingHom K (φ h) =
      TopologicalSpace.Opens.comap
        ⟨primeFilterPullback (φ : BoundedLatticeHom H K), continuous_primeFilterPullback φ⟩
        (stoneHeytingHom H h) :=
  TopologicalSpace.Opens.ext
    (preimage_primeFilterPullback_stoneBasisSet (φ : BoundedLatticeHom H K) h).symm

/-- Pulling back prime filters along the identity bounded lattice homomorphism is the identity map
on `PrimeFilterSpec H`. -/
@[simp, grind =]
theorem primeFilterPullback_id (H : Type u) [DistribLattice H] [BoundedOrder H] :
    primeFilterPullback (BoundedLatticeHom.id H) = id := by
  funext Q
  exact PrimeFilterSpec.ext (SetLike.ext' rfl)

/-- Contravariant composition law for `primeFilterPullback`: pulling back along `ψ.comp φ` equals
`primeFilterPullback φ ∘ primeFilterPullback ψ`. -/
theorem primeFilterPullback_comp {H : Type u} {K : Type v} {L : Type w} [DistribLattice H]
    [BoundedOrder H] [DistribLattice K] [BoundedOrder K] [DistribLattice L] [BoundedOrder L]
    (ψ : BoundedLatticeHom K L) (φ : BoundedLatticeHom H K) :
    primeFilterPullback (ψ.comp φ) = primeFilterPullback φ ∘ primeFilterPullback ψ := by
  funext Q
  exact PrimeFilterSpec.ext (SetLike.ext' rfl)

/-- Contravariant prime-filter spectrum functor `HeytAlg.{u} ⥤ TopCat.{u}ᵒᵖ` sending each Heyting
algebra `H` to `PrimeFilterSpec H` and each Heyting homomorphism `φ : H ⟶ K` to the continuous
pullback `primeFilterPullback φ`. -/
def heytSpecFunctor : HeytAlg.{u} ⥤ TopCat.{u}ᵒᵖ where
  obj H := op (TopCat.of (PrimeFilterSpec H))
  map φ := op (TopCat.ofHom
    ⟨primeFilterPullback (φ.hom : BoundedLatticeHom _ _), continuous_primeFilterPullback φ.hom⟩)
  map_id _ := Quiver.Hom.unop_inj (TopCat.ext fun _ ↦ PrimeFilterSpec.ext (SetLike.ext' rfl))
  map_comp _ _ :=
    Quiver.Hom.unop_inj (TopCat.ext fun _ ↦ PrimeFilterSpec.ext (SetLike.ext' rfl))

/-- Action of `heytSpecFunctor` on objects. -/
@[simp, grind =]
theorem heytSpecFunctor_obj (H : HeytAlg.{u}) :
    heytSpecFunctor.obj H = op (TopCat.of (PrimeFilterSpec H)) := rfl

/-- Action of `heytSpecFunctor` on morphisms. -/
@[simp, grind =]
theorem heytSpecFunctor_map {H K : HeytAlg.{u}} (φ : H ⟶ K) :
    heytSpecFunctor.map φ = op (TopCat.ofHom
      ⟨primeFilterPullback (φ.hom : BoundedLatticeHom H K),
        continuous_primeFilterPullback φ.hom⟩) := rfl

end PrimeFilterPullback

/-! ### Open Continuous Maps vs. Heyting Algebra Pullbacks on Open Sets -/

section OpenMapHeytingPullback

/-- If `f : Y → X` is continuous and open, then open-set pullback `Opens.comap ⟨f, hf⟩` preserves
Heyting implication `U ⇨ V` for all `U, V : Opens X`. -/
theorem opensComap_himp_of_isOpenMap {X : Type u} {Y : Type v} [TopologicalSpace X]
    [TopologicalSpace Y] {f : Y → X} (hf : Continuous f) (ho : IsOpenMap f)
    (U V : TopologicalSpace.Opens X) :
    TopologicalSpace.Opens.comap ⟨f, hf⟩ (U ⇨ V) =
      TopologicalSpace.Opens.comap ⟨f, hf⟩ U ⇨ TopologicalSpace.Opens.comap ⟨f, hf⟩ V := by
  let fc : C(Y, X) := ⟨f, hf⟩
  refine le_antisymm ?_ ?_
  · rw [le_himp_iff, ← map_inf]
    exact TopologicalSpace.Opens.comap_mono fc himp_inf_le
  · intro y hy
    let W : TopologicalSpace.Opens Y :=
      TopologicalSpace.Opens.comap fc U ⇨ TopologicalSpace.Opens.comap fc V
    let WX : TopologicalSpace.Opens X := ⟨f '' W, ho W W.isOpen⟩
    have hWX : WX ≤ U ⇨ V := by
      rw [le_himp_iff]
      rintro x ⟨⟨y', hy'W, rfl⟩, hfy'U⟩
      have hmem : y' ∈ W ⊓ TopologicalSpace.Opens.comap fc U := ⟨hy'W, hfy'U⟩
      exact (opens_le_iff_subset _ (TopologicalSpace.Opens.comap fc V)).mp himp_inf_le hmem
    exact hWX ⟨y, hy, rfl⟩

/-- Carrier-level preimage identity for Heyting implication along a continuous open map `f : Y → X`.
-/
theorem preimage_coe_himp_of_isOpenMap {X : Type u} {Y : Type v} [TopologicalSpace X]
    [TopologicalSpace Y] {f : Y → X} (hf : Continuous f) (ho : IsOpenMap f)
    (U V : TopologicalSpace.Opens X) :
    f ⁻¹' ((U ⇨ V : TopologicalSpace.Opens X) : Set X) =
      ((TopologicalSpace.Opens.comap ⟨f, hf⟩ U ⇨
        TopologicalSpace.Opens.comap ⟨f, hf⟩ V : TopologicalSpace.Opens Y) : Set Y) :=
  congrArg SetLike.coe (opensComap_himp_of_isOpenMap hf ho U V)

/-- Bundled Heyting algebra homomorphism `Opens X → Opens Y` induced by preimage along a continuous
open map `f : Y → X`. -/
def opensComapHeytingHomOfIsOpenMap {X : Type u} {Y : Type v} [TopologicalSpace X]
    [TopologicalSpace Y] {f : Y → X} (hf : Continuous f) (ho : IsOpenMap f) :
    HeytingHom (TopologicalSpace.Opens X) (TopologicalSpace.Opens Y) where
  toFun := TopologicalSpace.Opens.comap ⟨f, hf⟩
  map_sup' := map_sup (TopologicalSpace.Opens.comap ⟨f, hf⟩)
  map_inf' := map_inf (TopologicalSpace.Opens.comap ⟨f, hf⟩)
  map_bot' := map_bot (TopologicalSpace.Opens.comap ⟨f, hf⟩)
  map_himp' := opensComap_himp_of_isOpenMap hf ho

/-- Pointwise evaluation of `opensComapHeytingHomOfIsOpenMap` agrees with `Opens.comap ⟨f, hf⟩`. -/
@[simp, grind =]
theorem opensComapHeytingHomOfIsOpenMap_apply {X : Type u} {Y : Type v} [TopologicalSpace X]
    [TopologicalSpace Y] {f : Y → X} (hf : Continuous f) (ho : IsOpenMap f)
    (U : TopologicalSpace.Opens X) :
    opensComapHeytingHomOfIsOpenMap hf ho U = TopologicalSpace.Opens.comap ⟨f, hf⟩ U := rfl

/-- Universal interior criterion: for any continuous map `f : C(Y, X)` between arbitrary topological
spaces, `Opens.comap f` preserves Heyting implication if and only if preimage under `f` commutes
with `interior` on `(U : Set X)ᶜ ∪ V` for all open `U, V : Opens X`. -/
theorem opensComap_map_himp_iff {X : Type u} {Y : Type v} [TopologicalSpace X] [TopologicalSpace Y]
    (f : C(Y, X)) :
    (∀ U V : TopologicalSpace.Opens X,
      TopologicalSpace.Opens.comap f (U ⇨ V) =
        TopologicalSpace.Opens.comap f U ⇨ TopologicalSpace.Opens.comap f V) ↔
      ∀ U V : TopologicalSpace.Opens X,
        f ⁻¹' interior ((U : Set X)ᶜ ∪ V) = interior (f ⁻¹' ((U : Set X)ᶜ ∪ V)) := by
  refine forall₂_congr fun U V ↦ ?_
  rw [← SetLike.coe_injective.eq_iff, TopologicalSpace.Opens.coe_comap, opens_coe_himp,
    opens_coe_himp, TopologicalSpace.Opens.coe_comap, TopologicalSpace.Opens.coe_comap,
    preimage_union, preimage_compl]

/-- Universal closure criterion: for any continuous map `f : C(Y, X)` between arbitrary topological
spaces, `Opens.comap f` preserves Heyting implication if and only if preimage under `f` commutes
with `closure` on `(U : Set X) \ V` for all open `U, V : Opens X`. -/
theorem opensComap_map_himp_iff_preimage_closure {X : Type u} {Y : Type v} [TopologicalSpace X]
    [TopologicalSpace Y] (f : C(Y, X)) :
    (∀ U V : TopologicalSpace.Opens X,
      TopologicalSpace.Opens.comap f (U ⇨ V) =
        TopologicalSpace.Opens.comap f U ⇨ TopologicalSpace.Opens.comap f V) ↔
      ∀ U V : TopologicalSpace.Opens X,
        f ⁻¹' closure ((U : Set X) \ V) = closure (f ⁻¹' ((U : Set X) \ V)) := by
  rw [opensComap_map_himp_iff]
  refine forall₂_congr fun U V ↦ ?_
  have hset : (U : Set X)ᶜ ∪ V = ((U : Set X) \ V)ᶜ := by
    rw [sdiff_eq, compl_inter, compl_compl]
  rw [hset, preimage_compl, interior_compl, interior_compl, preimage_compl, compl_inj_iff]

/-- Sharp openness equivalence over Alexandrov-discrete `T₀` codomains: when
`[AlexandrovDiscrete X]` and `[T0Space X]`, a continuous map `f : C(Y, X)` induces a Heyting
algebra homomorphism via `Opens.comap f` if and only if `f` is an open map. -/
theorem opensComap_preserves_himp_iff_isOpenMap_of_alexandrov_t0 {X : Type u} {Y : Type v}
    [TopologicalSpace X] [TopologicalSpace Y] [AlexandrovDiscrete X] [T0Space X] (f : C(Y, X)) :
    (∀ U V : TopologicalSpace.Opens X,
      TopologicalSpace.Opens.comap f (U ⇨ V) =
        TopologicalSpace.Opens.comap f U ⇨ TopologicalSpace.Opens.comap f V) ↔
      IsOpenMap f := by
  refine ⟨fun hpres W hW ↦ isOpen_iff_forall_mem_open.mpr ?_,
    fun ho U V ↦ opensComap_himp_of_isOpenMap f.continuous ho U V⟩
  rintro x ⟨y, hyW, rfl⟩
  let W' : TopologicalSpace.Opens Y := ⟨W, hW⟩
  let Ux : TopologicalSpace.Opens X := ⟨nhdsKer {f y}, isOpen_nhdsKer⟩
  refine ⟨Ux, ?_, Ux.isOpen, subset_nhdsKer (mem_singleton (f y))⟩
  by_contra hnot
  obtain ⟨z, hzUx, hzW⟩ := not_subset.mp hnot
  let Uz : TopologicalSpace.Opens X := ⟨nhdsKer {z}, isOpen_nhdsKer⟩
  let Vz : TopologicalSpace.Opens X :=
    sSup {V : TopologicalSpace.Opens X | V ≤ Uz ∧ z ∉ V}
  have hzVz : z ∉ Vz := by
    rw [TopologicalSpace.Opens.mem_sSup]
    rintro ⟨V, ⟨-, hznot⟩, hzV⟩
    exact hznot hzV
  have hwVz : ∀ {w : X}, w ∈ Uz → w ≠ z → w ∈ Vz := fun {w} hwUz hwz ↦ by
    have hnot_insep : ¬ Inseparable w z := mt Inseparable.eq hwz
    rw [inseparable_iff_forall_isOpen] at hnot_insep
    push Not at hnot_insep
    obtain ⟨O, hO, ⟨hwO, hzO⟩ | ⟨hwO, hzO⟩⟩ := hnot_insep
    · exact TopologicalSpace.Opens.mem_sSup.mpr
        ⟨⟨O, hO⟩ ⊓ Uz, ⟨inf_le_right, fun h ↦ hzO h.1⟩, ⟨hwO, hwUz⟩⟩
    · exact (hwO (nhdsKer_minimal (singleton_subset_iff.mpr hzO) hO hwUz)).elim
  have hle : W' ⊓ TopologicalSpace.Opens.comap f Uz ≤ TopologicalSpace.Opens.comap f Vz := by
    rintro y' ⟨hy'W, hfy'Uz⟩
    exact hwVz hfy'Uz (fun hfy'z ↦ hzW ⟨y', hy'W, hfy'z⟩)
  have hW'_le : W' ≤ TopologicalSpace.Opens.comap f (Uz ⇨ Vz) := by
    rw [hpres Uz Vz, le_himp_iff]
    exact hle
  have hfy_mem : f y ∈ (Uz ⇨ Vz : TopologicalSpace.Opens X) := hW'_le hyW
  have hz_himp : z ∈ (Uz ⇨ Vz : TopologicalSpace.Opens X) :=
    nhdsKer_minimal (singleton_subset_iff.mpr hfy_mem) (Uz ⇨ Vz).isOpen hzUx
  have hz_uz : z ∈ Uz := subset_nhdsKer (mem_singleton z)
  exact hzVz ((opens_le_iff_subset _ _).mp himp_inf_le ⟨hz_himp, hz_uz⟩)

/-- Corollary for finite `T₀` codomains: when `[Finite X]` and `[T0Space X]`, open-set pullback
`Opens.comap f` along `f : C(Y, X)` preserves Heyting implication if and only if `f` is open. -/
theorem opensComap_preserves_himp_iff_isOpenMap_of_finite_t0 {X : Type u} {Y : Type v}
    [TopologicalSpace X] [TopologicalSpace Y] [Finite X] [T0Space X] (f : C(Y, X)) :
    (∀ U V : TopologicalSpace.Opens X,
      TopologicalSpace.Opens.comap f (U ⇨ V) =
        TopologicalSpace.Opens.comap f U ⇨ TopologicalSpace.Opens.comap f V) ↔
      IsOpenMap f :=
  opensComap_preserves_himp_iff_isOpenMap_of_alexandrov_t0 f

/-- Two-point counterexample on `Bool` (from discrete `(Bool, ⊥)` to indiscrete `(Bool, ⊤)` via
`id`): there exist topological spaces `Y, X` and a continuous bijection `f : C(Y, X)` whose induced
map `Opens.comap f` is injective and preserves Heyting implication `⇨` (hence is an injective
Heyting algebra homomorphism), yet `f` is not an open map. -/
theorem exists_continuous_bijective_heytingPullback_not_isOpenMap :
    ∃ (Y X : Type) (_ : TopologicalSpace Y) (_ : TopologicalSpace X) (f : C(Y, X)),
      Function.Bijective f ∧
        Function.Injective (TopologicalSpace.Opens.comap f) ∧
        (∀ U V : TopologicalSpace.Opens X,
          TopologicalSpace.Opens.comap f (U ⇨ V) =
            TopologicalSpace.Opens.comap f U ⇨ TopologicalSpace.Opens.comap f V) ∧
        ¬ IsOpenMap f := by
  let tY : TopologicalSpace Bool := ⊥
  let tX : TopologicalSpace Bool := ⊤
  let f : @ContinuousMap Bool Bool tY tX := @ContinuousMap.mk Bool Bool tY tX id continuous_top
  have hOpenX : ∀ U : @TopologicalSpace.Opens Bool tX, U = ⊥ ∨ U = ⊤ := fun U ↦ by
    have hU : IsOpen[⊤] (U : Set Bool) := U.2
    rw [TopologicalSpace.isOpen_top_iff] at hU
    rcases hU with h | h
    · exact Or.inl (SetLike.ext' h)
    · exact Or.inr (SetLike.ext' h)
  refine ⟨Bool, Bool, tY, tX, f, Function.bijective_id, ?_, ?_, ?_⟩
  · intro U V hUV
    exact SetLike.ext fun b ↦ by simpa [f] using SetLike.ext_iff.mp hUV b
  · intro U V
    rcases hOpenX U with rfl | rfl
    · simp only [bot_himp, map_bot, map_top]
    · simp only [top_himp, map_top]
  · intro ho
    have htrue_open : IsOpen[tY] ({true} : Set Bool) := trivial
    have himg : IsOpen[⊤] ((id : Bool → Bool) '' ({true} : Set Bool)) := ho {true} htrue_open
    rw [image_id, TopologicalSpace.isOpen_top_iff] at himg
    rcases himg with h | h
    · exact singleton_ne_empty true h
    · have hfalse : false ∈ ({true} : Set Bool) := h.symm ▸ mem_univ false
      exact Bool.false_ne_true (mem_singleton_iff.mp hfalse)

end OpenMapHeytingPullback

/-! ### Frame–Space Contravariant Functors, Repaired Adjunctions, and Regular-Opens Obstruction -/

section FrameSpaceAdjunctions

/-- Contravariant open-set frame functor `TopCat.{u} ⥤ Frm.{u}ᵒᵖ` sending each space `X` to
`op (Frm.of (Opens X))` and each continuous map `f : Y ⟶ X` to `(Frm.ofHom (Opens.comap f.hom)).op`.
-/
def topToFrmOpFunctor : TopCat.{u} ⥤ Frm.{u}ᵒᵖ where
  obj X := op (Frm.of (TopologicalSpace.Opens X))
  map f := op (Frm.ofHom (TopologicalSpace.Opens.comap f.hom))
  map_id _ := Quiver.Hom.unop_inj (Frm.ext fun _ ↦ rfl)
  map_comp _ _ := Quiver.Hom.unop_inj (Frm.ext fun _ ↦ rfl)

/-- Object assignment of `topToFrmOpFunctor`. -/
@[simp, grind =]
theorem topToFrmOpFunctor_obj (X : TopCat.{u}) :
    topToFrmOpFunctor.obj X = op (Frm.of (TopologicalSpace.Opens X)) := rfl

/-- Morphism assignment of `topToFrmOpFunctor`. -/
@[simp, grind =]
theorem topToFrmOpFunctor_map {Y X : TopCat.{u}} (f : Y ⟶ X) :
    topToFrmOpFunctor.map f = op (Frm.ofHom (TopologicalSpace.Opens.comap f.hom)) := rfl

/-- Identification of `topToFrmOpFunctor` with `topToLocale` under `Locale = Frmᵒᵖ`. -/
theorem topToFrmOpFunctor_eq_topToLocale : topToFrmOpFunctor.{u} = topToLocale.{u} := rfl

/-- Contravariant prime-filter spectrum functor `Frm.{u} ⥤ TopCat.{u}ᵒᵖ` sending each frame `H` to
`PrimeFilterSpec H` and each frame homomorphism `f : H ⟶ K` to `primeFilterPullback f.hom`. -/
def frmPrimeSpecFunctor : Frm.{u} ⥤ TopCat.{u}ᵒᵖ where
  obj H := op (TopCat.of (PrimeFilterSpec H))
  map {H K} f := op (TopCat.ofHom
    ⟨primeFilterPullback (f.hom : BoundedLatticeHom H K),
      continuous_primeFilterPullback_boundedLatticeHom (f.hom : BoundedLatticeHom H K)⟩)
  map_id _ := Quiver.Hom.unop_inj (TopCat.ext fun _ ↦ PrimeFilterSpec.ext (SetLike.ext' rfl))
  map_comp _ _ :=
    Quiver.Hom.unop_inj (TopCat.ext fun _ ↦ PrimeFilterSpec.ext (SetLike.ext' rfl))

/-- Object assignment of `frmPrimeSpecFunctor`. -/
@[simp, grind =]
theorem frmPrimeSpecFunctor_obj (H : Frm.{u}) :
    frmPrimeSpecFunctor.obj H = op (TopCat.of (PrimeFilterSpec H)) := rfl

/-- Morphism assignment of `frmPrimeSpecFunctor`. -/
@[simp, grind =]
theorem frmPrimeSpecFunctor_map {H K : Frm.{u}} (f : H ⟶ K) :
    frmPrimeSpecFunctor.map f = op (TopCat.ofHom
      ⟨primeFilterPullback (f.hom : BoundedLatticeHom H K),
        continuous_primeFilterPullback_boundedLatticeHom (f.hom : BoundedLatticeHom H K)⟩) := rfl

/-- Contravariant localic-point spectrum functor `Frm.{u} ⥤ TopCat.{u}ᵒᵖ` sending each frame `H`
to its space of localic points `Locale.PT H` (`= FrameHom H Prop`, isomorphic to
`Order.CompletelyPrimeFilter H`) and each frame homomorphism `f : H ⟶ K` to precomposition
`p ↦ p.comp f.hom`. -/
def frmPointFunctor : Frm.{u} ⥤ TopCat.{u}ᵒᵖ where
  obj H := op (TopCat.of (Locale.PT H))
  map f := op (TopCat.ofHom
    ⟨fun p ↦ p.comp f.hom, continuous_def.mpr <| by rintro _ ⟨u, rfl⟩; exact ⟨f.hom u, rfl⟩⟩)
  map_id _ := Quiver.Hom.unop_inj (TopCat.ext fun _ ↦ FrameHom.ext fun _ ↦ rfl)
  map_comp _ _ := Quiver.Hom.unop_inj (TopCat.ext fun _ ↦ FrameHom.ext fun _ ↦ rfl)

/-- Object assignment of `frmPointFunctor`. -/
@[simp, grind =]
theorem frmPointFunctor_obj (H : Frm.{u}) :
    frmPointFunctor.obj H = op (TopCat.of (Locale.PT H)) := rfl

/-- Morphism assignment of `frmPointFunctor`. -/
@[simp, grind =]
theorem frmPointFunctor_map {H K : Frm.{u}} (f : H ⟶ K) :
    frmPointFunctor.map f = op (TopCat.ofHom
      ⟨fun p ↦ p.comp f.hom, continuous_def.mpr <| by rintro _ ⟨u, rfl⟩; exact ⟨f.hom u, rfl⟩⟩) :=
  rfl

/-- Point-free Johnstone adjunction between `topToFrmOpFunctor : TopCat.{u} ⥤ Frm.{u}ᵒᵖ` and the
covariant localic-point functor `frmPointFunctor.{u}.leftOp : Frm.{u}ᵒᵖ ⥤ TopCat.{u}`. -/
def adjunctionTopToFrmOpPoint : topToFrmOpFunctor.{u} ⊣ frmPointFunctor.{u}.leftOp :=
  Locale.adjunctionTopToLocalePT

/-- Explicit natural hom-set bijection `(topToFrmOpFunctor.obj X ⟶ op H) ≃
(X ⟶ frmPointFunctor.leftOp.obj (op H))` between frame homomorphisms `H → Opens X` and continuous
maps `X → Locale.PT H`. -/
def topToFrmOpPointHomEquiv (X : TopCat.{u}) (H : Frm.{u}) :
    (topToFrmOpFunctor.obj X ⟶ op H) ≃ (X ⟶ frmPointFunctor.leftOp.obj (op H)) :=
  adjunctionTopToFrmOpPoint.homEquiv X (op H)

/-- Left naturality of `topToFrmOpPointHomEquiv` along continuous maps `g : Y ⟶ X`. -/
theorem topToFrmOpPointHomEquiv_naturality_left {Y X : TopCat.{u}} (g : Y ⟶ X) (H : Frm.{u})
    (φ : topToFrmOpFunctor.obj X ⟶ op H) :
    topToFrmOpPointHomEquiv Y H (topToFrmOpFunctor.map g ≫ φ) =
      g ≫ topToFrmOpPointHomEquiv X H φ :=
  adjunctionTopToFrmOpPoint.homEquiv_naturality_left g φ

/-- Right naturality of `topToFrmOpPointHomEquiv` along frame homomorphisms `h : K ⟶ H`. -/
theorem topToFrmOpPointHomEquiv_naturality_right (X : TopCat.{u}) {H K : Frm.{u}} (h : K ⟶ H)
    (φ : topToFrmOpFunctor.obj X ⟶ op H) :
    topToFrmOpPointHomEquiv X K (φ ≫ h.op) =
      topToFrmOpPointHomEquiv X H φ ≫ frmPointFunctor.leftOp.map h.op :=
  adjunctionTopToFrmOpPoint.homEquiv_naturality_right φ h.op

/-- Contravariant open-set bounded-distributive-lattice functor `TopCat.{u} ⥤ BddDistLat.{u}ᵒᵖ`
sending `X` to `op (BddDistLat.of (Opens X))` and `f : Y ⟶ X` to `(Opens.comap f.hom).op`. -/
def topToBddDistLatOpFunctor : TopCat.{u} ⥤ BddDistLat.{u}ᵒᵖ where
  obj X := op (BddDistLat.of (TopologicalSpace.Opens X))
  map f := op (BddDistLat.ofHom
    (TopologicalSpace.Opens.comap f.hom :
      BoundedLatticeHom (TopologicalSpace.Opens _) (TopologicalSpace.Opens _)))
  map_id _ := Quiver.Hom.unop_inj (BddDistLat.ext fun _ ↦ rfl)
  map_comp _ _ := Quiver.Hom.unop_inj (BddDistLat.ext fun _ ↦ rfl)

/-- Object assignment of `topToBddDistLatOpFunctor`. -/
@[simp, grind =]
theorem topToBddDistLatOpFunctor_obj (X : TopCat.{u}) :
    topToBddDistLatOpFunctor.obj X = op (BddDistLat.of (TopologicalSpace.Opens X)) := rfl

/-- Morphism assignment of `topToBddDistLatOpFunctor`. -/
@[simp, grind =]
theorem topToBddDistLatOpFunctor_map {Y X : TopCat.{u}} (f : Y ⟶ X) :
    topToBddDistLatOpFunctor.map f = op (BddDistLat.ofHom
      (TopologicalSpace.Opens.comap f.hom :
        BoundedLatticeHom (TopologicalSpace.Opens X) (TopologicalSpace.Opens Y))) := rfl

/-- Contravariant prime-filter spectrum functor `BddDistLat.{u} ⥤ TopCat.{u}ᵒᵖ` sending each
bounded distributive lattice `L` to `PrimeFilterSpec L` and each `φ : L ⟶ M` to
`primeFilterPullback φ.hom`. -/
def bddDistLatPrimeSpecFunctor : BddDistLat.{u} ⥤ TopCat.{u}ᵒᵖ where
  obj L := op (TopCat.of (PrimeFilterSpec L))
  map φ := op (TopCat.ofHom
    ⟨primeFilterPullback φ.hom, continuous_primeFilterPullback_boundedLatticeHom φ.hom⟩)
  map_id _ := Quiver.Hom.unop_inj (TopCat.ext fun _ ↦ PrimeFilterSpec.ext (SetLike.ext' rfl))
  map_comp _ _ :=
    Quiver.Hom.unop_inj (TopCat.ext fun _ ↦ PrimeFilterSpec.ext (SetLike.ext' rfl))

/-- Object assignment of `bddDistLatPrimeSpecFunctor`. -/
@[simp, grind =]
theorem bddDistLatPrimeSpecFunctor_obj (L : BddDistLat.{u}) :
    bddDistLatPrimeSpecFunctor.obj L = op (TopCat.of (PrimeFilterSpec L)) := rfl

/-- Morphism assignment of `bddDistLatPrimeSpecFunctor`. -/
@[simp, grind =]
theorem bddDistLatPrimeSpecFunctor_map {L M : BddDistLat.{u}} (φ : L ⟶ M) :
    bddDistLatPrimeSpecFunctor.map φ = op (TopCat.ofHom
      ⟨primeFilterPullback φ.hom, continuous_primeFilterPullback_boundedLatticeHom φ.hom⟩) := rfl

/-- Unit of the bounded-distributive-lattice Stone adjunction at `X`, sending each point `x : X` to
the prime filter `{U : Opens X | x ∈ U}` of open neighborhoods of `x`. -/
def openNhdsPrimeSpec {X : Type u} [TopologicalSpace X] (x : X) :
    PrimeFilterSpec (TopologicalSpace.Opens X) :=
  ⟨{ dual :=
      { carrier := {U : (TopologicalSpace.Opens X)ᵒᵈ | x ∈ ofDual U}
        lower' := fun {_ _} hUV hxU ↦ hUV hxU
        nonempty' := ⟨toDual ⊤, trivial⟩
        directed' := fun U hxU V hxV ↦
          ⟨toDual (ofDual U ⊓ ofDual V), ⟨hxU, hxV⟩,
            by change ofDual U ⊓ ofDual V ≤ ofDual U; exact inf_le_left,
            by change ofDual U ⊓ ofDual V ≤ ofDual V; exact inf_le_right⟩ } },
    by
      refine { compl_ideal := { IsLowerSet := ?_, Nonempty := ⟨⊥, id⟩, Directed := ?_ } }
      · exact fun {_ _} hUV hxV hxU ↦ hxV (hUV hxU)
      · exact fun U hxU V hxV ↦ ⟨U ⊔ V, fun h ↦ h.elim hxU hxV, le_sup_left, le_sup_right⟩⟩

/-- Membership in `(openNhdsPrimeSpec x).1` holds if and only if `x ∈ U`. -/
@[simp, grind =]
theorem mem_openNhdsPrimeSpec_iff {X : Type u} [TopologicalSpace X] {x : X}
    {U : TopologicalSpace.Opens X} :
    U ∈ (openNhdsPrimeSpec x).1 ↔ x ∈ U := Iff.rfl

/-- Continuity of `openNhdsPrimeSpec : X → PrimeFilterSpec (Opens X)`. -/
theorem continuous_openNhdsPrimeSpec (X : Type u) [TopologicalSpace X] :
    Continuous (openNhdsPrimeSpec (X := X)) := by
  refine continuous_generateFrom_iff.mpr ?_
  rintro _ ⟨U, rfl⟩
  change IsOpen (U : Set X)
  exact U.isOpen

/-- Stone representation bounded lattice homomorphism `L → Opens (PrimeFilterSpec L)` for any
bounded distributive lattice `L`, forming the counit of the Stone adjunction. -/
def stoneBoundedLatticeHom (L : Type u) [DistribLattice L] [BoundedOrder L] :
    BoundedLatticeHom L (TopologicalSpace.Opens (PrimeFilterSpec L)) where
  toFun a := ⟨stoneBasisSet a, isOpen_stoneBasisSet a⟩
  map_sup' a b := TopologicalSpace.Opens.ext (stoneBasisSet_sup a b)
  map_inf' a b := TopologicalSpace.Opens.ext (stoneBasisSet_inf a b)
  map_top' := TopologicalSpace.Opens.ext stoneBasisSet_top
  map_bot' := TopologicalSpace.Opens.ext stoneBasisSet_bot

/-- Underlying open set of `stoneBoundedLatticeHom L a` is `stoneBasisSet a`. -/
@[simp, grind =]
theorem coe_stoneBoundedLatticeHom (L : Type u) [DistribLattice L] [BoundedOrder L] (a : L) :
    ((stoneBoundedLatticeHom L a : TopologicalSpace.Opens (PrimeFilterSpec L)) :
      Set (PrimeFilterSpec L)) = stoneBasisSet a := rfl

/-- Membership in `stoneBoundedLatticeHom L a` coincides with `a ∈ P.1`. -/
@[simp, grind =]
theorem mem_stoneBoundedLatticeHom_iff {L : Type u} [DistribLattice L] [BoundedOrder L] {a : L}
    {P : PrimeFilterSpec L} :
    P ∈ stoneBoundedLatticeHom L a ↔ a ∈ P.1 := Iff.rfl

/-- Stone adjunction between `topToBddDistLatOpFunctor : TopCat.{u} ⥤ BddDistLat.{u}ᵒᵖ` and
`bddDistLatPrimeSpecFunctor.{u}.leftOp : BddDistLat.{u}ᵒᵖ ⥤ TopCat.{u}` via prime filters. -/
def adjunctionTopToBddDistLatOpPrimeSpec :
    topToBddDistLatOpFunctor.{u} ⊣ bddDistLatPrimeSpecFunctor.{u}.leftOp :=
  Adjunction.mkOfUnitCounit
    { unit :=
        { app := fun X ↦ TopCat.ofHom ⟨openNhdsPrimeSpec, continuous_openNhdsPrimeSpec X⟩
          naturality := fun _ _ _ ↦ TopCat.ext fun _ ↦ PrimeFilterSpec.ext (SetLike.ext' rfl) }
      counit :=
        { app := fun L ↦ op (BddDistLat.ofHom (stoneBoundedLatticeHom L.unop))
          naturality := fun _ _ _ ↦
            Quiver.Hom.unop_inj (BddDistLat.ext fun _ ↦ TopologicalSpace.Opens.ext rfl) }
      left_triangle := NatTrans.ext (funext fun _ ↦
        Quiver.Hom.unop_inj (BddDistLat.ext fun _ ↦ TopologicalSpace.Opens.ext rfl))
      right_triangle := NatTrans.ext (funext fun _ ↦
        TopCat.ext fun _ ↦ PrimeFilterSpec.ext (SetLike.ext' rfl)) }

/-- Natural hom-set bijection `(topToBddDistLatOpFunctor.obj X ⟶ op L) ≃
(X ⟶ bddDistLatPrimeSpecFunctor.leftOp.obj (op L))` between bounded lattice homomorphisms
`L → Opens X` and continuous maps `X → PrimeFilterSpec L`. -/
def topToBddDistLatOpPrimeSpecHomEquiv (X : TopCat.{u}) (L : BddDistLat.{u}) :
    (topToBddDistLatOpFunctor.obj X ⟶ op L) ≃
      (X ⟶ bddDistLatPrimeSpecFunctor.leftOp.obj (op L)) :=
  adjunctionTopToBddDistLatOpPrimeSpec.homEquiv X (op L)

/-- Every localic point `ξ : Locale.PT H` of a frame `H` defines a prime filter `{u : H | ξ u}` in
`PrimeFilterSpec H`. -/
def ptToPrimeFilterSpec {H : Type u} [Order.Frame H] (ξ : Locale.PT H) : PrimeFilterSpec H :=
  ⟨{ dual :=
      { carrier := {u : Hᵒᵈ | ξ (ofDual u)}
        lower' := fun {_ _} huv hξu ↦ (OrderHomClass.mono ξ huv : ξ _ → ξ _) hξu
        nonempty' := ⟨toDual ⊤, by change ξ ⊤; rw [map_top]; trivial⟩
        directed' := fun u hξu v hξv ↦
          ⟨toDual (ofDual u ⊓ ofDual v),
            by change ξ (ofDual u ⊓ ofDual v); rw [map_inf]; exact ⟨hξu, hξv⟩,
            by change ofDual u ⊓ ofDual v ≤ ofDual u; exact inf_le_left,
            by change ofDual u ⊓ ofDual v ≤ ofDual v; exact inf_le_right⟩ } },
    by
      refine { compl_ideal := { IsLowerSet := ?_, Nonempty := ?_, Directed := ?_ } }
      · exact fun {_ _} huv hξv hξu ↦ hξv ((OrderHomClass.mono ξ huv : ξ _ → ξ _) hξu)
      · exact ⟨⊥, by change ¬ ξ ⊥; rw [map_bot]; exact not_false⟩
      · intro u hξu v hξv
        refine ⟨u ⊔ v, ?_, le_sup_left, le_sup_right⟩
        change ¬ ξ (u ⊔ v)
        rw [map_sup]
        exact fun h ↦ h.elim hξu hξv⟩

/-- Membership in `(ptToPrimeFilterSpec ξ).1` coincides with `ξ u`. -/
@[simp, grind =]
theorem mem_ptToPrimeFilterSpec_iff {H : Type u} [Order.Frame H] {ξ : Locale.PT H} {u : H} :
    u ∈ (ptToPrimeFilterSpec ξ).1 ↔ ξ u := Iff.rfl

/-- Inclusion of localic points `Locale.PT H → PrimeFilterSpec H` is continuous for every frame `H`.
-/
theorem continuous_ptToPrimeFilterSpec (H : Type u) [Order.Frame H] :
    Continuous (ptToPrimeFilterSpec (H := H)) := by
  refine continuous_generateFrom_iff.mpr ?_
  rintro _ ⟨u, rfl⟩
  exact ⟨u, rfl⟩

/-- On a finite frame `H`, every prime filter `P : PrimeFilterSpec H` is a completely prime filter.
-/
theorem isCompletelyPrimeFilter_of_finite {H : Type u} [Order.Frame H] [Finite H]
    (P : PrimeFilterSpec H) :
    Order.IsCompletelyPrimeFilter (P.1 : Set H) := by
  refine ⟨P.1.top_mem,
    fun hb ↦ let ⟨m, hm⟩ := P.2.compl_ideal.Nonempty; hm (P.1.mem_of_le bot_le hb),
    fun _ _ hx hy ↦ P.1.inf_mem hx hy,
    fun _ _ hx hxy ↦ P.1.mem_of_le hxy hx,
    fun S hS ↦ ?_⟩
  let hfin : S.Finite := Set.toFinite S
  have hsSup : sSup S = hfin.toFinset.sup id :=
    le_antisymm (sSup_le fun s hs ↦ Finset.le_sup (f := id) (hfin.mem_toFinset.mpr hs))
      (Finset.sup_le fun s hs ↦ le_sSup (hfin.mem_toFinset.mp hs))
  have hmem : P ∈ stoneBasisSet (hfin.toFinset.sup id) := hsSup ▸ hS
  rw [stoneBasisSet_finsetSup, mem_iUnion₂] at hmem
  obtain ⟨s, hs, hsP⟩ := hmem
  exact ⟨s, hfin.mem_toFinset.mp hs, hsP⟩

/-- For any finite frame `H`, localic points `Locale.PT H` and ordinary prime filters
`PrimeFilterSpec H` are canonically homeomorphic. -/
def homeomorphPTPrimeFilterSpecOfFinite (H : Type u) [Order.Frame H] [Finite H] :
    Locale.PT H ≃ₜ PrimeFilterSpec H where
  toFun := ptToPrimeFilterSpec
  invFun P := Locale.PT.ofCompletelyPrimeFilter (.ofSet (P.1 : Set H)
    (isCompletelyPrimeFilter_of_finite P))
  left_inv _ := FrameHom.ext fun _ ↦ rfl
  right_inv _ := PrimeFilterSpec.ext (SetLike.ext' rfl)
  continuous_toFun := continuous_ptToPrimeFilterSpec H
  continuous_invFun := continuous_def.mpr <| by rintro _ ⟨u, rfl⟩; exact isOpen_stoneBasisSet u

/-- Forward evaluation of `homeomorphPTPrimeFilterSpecOfFinite H`. -/
@[simp, grind =]
theorem homeomorphPTPrimeFilterSpecOfFinite_apply (H : Type u) [Order.Frame H] [Finite H]
    (ξ : Locale.PT H) :
    homeomorphPTPrimeFilterSpecOfFinite H ξ = ptToPrimeFilterSpec ξ := rfl

/-- Inverse evaluation of `homeomorphPTPrimeFilterSpecOfFinite H` at `P : PrimeFilterSpec H` and
`u : H`. -/
@[simp, grind =]
theorem homeomorphPTPrimeFilterSpecOfFinite_symm_apply (H : Type u) [Order.Frame H] [Finite H]
    (P : PrimeFilterSpec H) (u : H) :
    (homeomorphPTPrimeFilterSpecOfFinite H).symm P u ↔ u ∈ P.1 := Iff.rfl

/-- There is no adjunction `topToFrmOpFunctor.{0} ⊣ frmPrimeSpecFunctor.{0}.leftOp` between
`TopCat.{0}` and `Frm.{0}ᵒᵖ` when the spectrum is formed from all prime filters rather than
completely prime filters: evaluating at `X = TopCat.of PUnit` and the pointless nontrivial complete
Boolean frame `H = Frm.of (TopologicalSpace.Opens.regularOpensSublocale ℚ)` yields an empty left
hom-set and a nonempty right hom-set. -/
theorem isEmpty_adjunction_topToFrmOp_primeSpec :
    IsEmpty (topToFrmOpFunctor.{0} ⊣ frmPrimeSpecFunctor.{0}.leftOp) := by
  refine ⟨fun adj ↦ ?_⟩
  let R : Type := TopologicalSpace.Opens.regularOpensSublocale ℚ
  have _ : Nontrivial R := TopologicalSpace.Opens.nontrivial_regularOpensSublocale_rat
  obtain ⟨P₀⟩ := nonempty_primeFilterSpec_of_nontrivial R
  let X : TopCat.{0} := TopCat.of PUnit
  let H : Frm.{0} := Frm.of R
  let f₀ : X ⟶ frmPrimeSpecFunctor.{0}.leftOp.obj (op H) :=
    TopCat.ofHom ⟨fun _ ↦ P₀, continuous_const⟩
  let g : topToFrmOpFunctor.{0}.obj X ⟶ op H := (adj.homEquiv X (op H)).symm f₀
  let ξ : Locale.PT R := (Locale.localePointOfSpacePoint PUnit PUnit.unit).comp g.unop.hom
  exact TopologicalSpace.Opens.instIsEmptyPTRegularOpensSublocaleRat.false ξ

end FrameSpaceAdjunctions

/-! ### Functor Dualization and James's Dual Stone Representation for Co-Heyting Algebras -/

section CoheytingStoneRepresentation

/-- Dualizing the domain and codomain of `frmPointFunctor : Frm.{u} ⥤ TopCat.{u}ᵒᵖ` via
`Functor.leftOp` recovers the covariant localic-point functor `Locale.pt : Frm.{u}ᵒᵖ ⥤ TopCat.{u}`.
-/
theorem frmPointFunctor_leftOp_eq_localePt : frmPointFunctor.{u}.leftOp = Locale.pt.{u} := rfl

/-- Natural isomorphism between `frmPointFunctor.leftOp.rightOp` and `frmPointFunctor`, witnessing
that contravariant functors `Frm.{u} ⥤ TopCat.{u}ᵒᵖ` and covariant functors `Frm.{u}ᵒᵖ ⥤ TopCat.{u}`
determine each other up to canonical isomorphism. -/
def frmPointFunctorLeftOpRightOpIso :
    frmPointFunctor.{u}.leftOp.rightOp ≅ frmPointFunctor.{u} :=
  frmPointFunctor.{u}.leftOpRightOpIso

/-- Contravariant spectrum functor `CoheytAlg.{u} ⥤ TopCat.{u}ᵒᵖ` on co-Heyting algebras obtained
by composing `coheytToHeytFunctor` (`H ↦ Hᵒᵈ`) with `heytSpecFunctor`. -/
def coheytSpecFunctor : CoheytAlg.{u} ⥤ TopCat.{u}ᵒᵖ :=
  coheytToHeytFunctor.{u} ⋙ heytSpecFunctor.{u}

/-- Object assignment of `coheytSpecFunctor`: each co-Heyting algebra `H` maps to the Stone space
`PrimeFilterSpec H.carrierᵒᵈ` of prime filters on `Hᵒᵈ` (equivalently prime ideals on `H`). -/
@[simp, grind =]
theorem coheytSpecFunctor_obj (H : CoheytAlg.{u}) :
    coheytSpecFunctor.obj H = op (TopCat.of (PrimeFilterSpec H.carrierᵒᵈ)) := rfl

/-- James's dual Stone representation homomorphism for a co-Heyting algebra `H`, embedding `H` into
the co-Heyting algebra `TopologicalSpace.Closeds (PrimeFilterSpec Hᵒᵈ)` of closed subsets of
`PrimeFilterSpec Hᵒᵈ` via `a ↦ (stoneHeytingHom Hᵒᵈ (toDual a)).compl`. -/
def coheytingStoneClosedsHom (H : Type u) [CoheytingAlgebra H] :
    CoheytingHom H (TopologicalSpace.Closeds (PrimeFilterSpec Hᵒᵈ)) :=
  ((TopologicalSpace.Closeds.complOrderIso (PrimeFilterSpec Hᵒᵈ)).symm :
      CoheytingHom (TopologicalSpace.Opens (PrimeFilterSpec Hᵒᵈ))ᵒᵈ
        (TopologicalSpace.Closeds (PrimeFilterSpec Hᵒᵈ))).comp
    ((heytingHomOrderDualEquiv Hᵒᵈ (TopologicalSpace.Opens (PrimeFilterSpec Hᵒᵈ))
        (stoneHeytingHom Hᵒᵈ)).comp
      (coheytDoubleDualIso (CoheytAlg.of H)).inv.hom)

/-- Underlying closed set of `coheytingStoneClosedsHom H a` is the set-theoretic complement
`(stoneBasisSet (toDual a))ᶜ`. -/
@[grind =]
theorem coe_coheytingStoneClosedsHom (H : Type u) [CoheytingAlgebra H] (a : H) :
    ((coheytingStoneClosedsHom H a : TopologicalSpace.Closeds (PrimeFilterSpec Hᵒᵈ)) :
      Set (PrimeFilterSpec Hᵒᵈ)) = (stoneBasisSet (toDual a))ᶜ := rfl

/-- Membership in `coheytingStoneClosedsHom H a` holds if and only if `toDual a ∉ P.1`. -/
@[simp, grind =]
theorem mem_coheytingStoneClosedsHom_iff {H : Type u} [CoheytingAlgebra H] {a : H}
    {P : PrimeFilterSpec Hᵒᵈ} :
    P ∈ coheytingStoneClosedsHom H a ↔ toDual a ∉ P.1 := Iff.rfl

/-- Composing `coheytingStoneClosedsHom H` with `closedsComplCoheytingHom` recovers the order-dual
Stone open `toDual (stoneHeytingHom Hᵒᵈ (toDual a))`. -/
theorem closedsComplCoheytingHom_comp_coheytingStoneClosedsHom (H : Type u) [CoheytingAlgebra H]
    (a : H) :
    closedsComplCoheytingHom (PrimeFilterSpec Hᵒᵈ) (coheytingStoneClosedsHom H a) =
      toDual (stoneHeytingHom Hᵒᵈ (toDual a)) := by
  exact OrderDual.ofDual_inj.mp (TopologicalSpace.Opens.compl_compl _)

/-- Order-preservation and reflection for `coheytingStoneClosedsHom H`:
`coheytingStoneClosedsHom H a ≤ coheytingStoneClosedsHom H b ↔ a ≤ b`. -/
@[grind =]
theorem coheytingStoneClosedsHom_le_iff {H : Type u} [CoheytingAlgebra H] {a b : H} :
    coheytingStoneClosedsHom H a ≤ coheytingStoneClosedsHom H b ↔ a ≤ b := by
  rw [← SetLike.coe_subset_coe, coe_coheytingStoneClosedsHom, coe_coheytingStoneClosedsHom,
    compl_subset_compl, stoneBasisSet_subset_iff, toDual_le_toDual]

/-- James's dual Stone representation theorem: every co-Heyting algebra `H` embeds injectively via
`coheytingStoneClosedsHom H` into the co-Heyting algebra `Closeds (PrimeFilterSpec Hᵒᵈ)` of closed
subsets of a topological space. -/
theorem coheytingStoneClosedsHom_injective (H : Type u) [CoheytingAlgebra H] :
    Function.Injective (coheytingStoneClosedsHom H) :=
  fun _ _ hab ↦
    le_antisymm (coheytingStoneClosedsHom_le_iff.mp hab.le)
      (coheytingStoneClosedsHom_le_iff.mp hab.ge)

/-- When the co-Heyting algebra `H` is finite, `coheytingStoneClosedsHom H` is surjective onto
`Closeds (PrimeFilterSpec Hᵒᵈ)`. -/
theorem coheytingStoneClosedsHom_surjective_of_finite (H : Type u) [CoheytingAlgebra H]
    [Finite H] :
    Function.Surjective (coheytingStoneClosedsHom H) := by
  intro C
  obtain ⟨u, hu⟩ := stoneHeytingHom_surjective_of_finite Hᵒᵈ C.compl
  refine ⟨ofDual u, ?_⟩
  apply TopologicalSpace.Closeds.ext
  rw [coe_coheytingStoneClosedsHom, toDual_ofDual, ← coe_stoneHeytingHom, hu,
    TopologicalSpace.Closeds.coe_compl, compl_compl]

/-- For any finite co-Heyting algebra `H`, `coheytingStoneClosedsHom H` upgrades to an order
isomorphism (hence co-Heyting algebra isomorphism) `H ≃o Closeds (PrimeFilterSpec Hᵒᵈ)`. -/
noncomputable def coheytingStoneClosedsOrderIsoOfFinite (H : Type u) [CoheytingAlgebra H]
    [Finite H] :
    H ≃o TopologicalSpace.Closeds (PrimeFilterSpec Hᵒᵈ) :=
  { Equiv.ofBijective (coheytingStoneClosedsHom H)
      ⟨coheytingStoneClosedsHom_injective H, coheytingStoneClosedsHom_surjective_of_finite H⟩ with
    map_rel_iff' := coheytingStoneClosedsHom_le_iff }

/-- Forward evaluation of `coheytingStoneClosedsOrderIsoOfFinite H` agrees with
`coheytingStoneClosedsHom H`. -/
@[simp, grind =]
theorem coheytingStoneClosedsOrderIsoOfFinite_apply (H : Type u) [CoheytingAlgebra H] [Finite H]
    (a : H) :
    coheytingStoneClosedsOrderIsoOfFinite H a = coheytingStoneClosedsHom H a := rfl

/-- Co-Heyting algebra homomorphisms commute with `DualIntFormula.eval`. -/
@[grind =]
theorem DualIntFormula.map_coheytingHom_eval {P : Type u} {H : Type v} {K : Type w}
    [CoheytingAlgebra H] [CoheytingAlgebra K] (f : CoheytingHom H K) (V : P → H)
    (φ : DualIntFormula P) :
    φ.eval (f ∘ V) = f (φ.eval V) := by
  induction φ with
  | var _ => rfl
  | top => exact (map_top f).symm
  | bot => exact (map_bot f).symm
  | and _ _ ih₁ ih₂ => rw [eval_and, eval_and, map_inf, ih₁, ih₂]
  | or _ _ ih₁ ih₂ => rw [eval_or, eval_or, map_sup, ih₁, ih₂]
  | coimp _ _ ih₁ ih₂ => rw [eval_coimp, eval_coimp, map_sdiff, ih₁, ih₂]

/-- Topological validity reflection for dual-intuitionistic formulas along
`coheytingStoneClosedsHom H`: a formula `φ : DualIntFormula P` evaluates to `⊤` (designated truth
under `DualIntEntails`) in `H` under `V` if and only if it evaluates to `⊤` (`Set.univ`) in
`Closeds (PrimeFilterSpec Hᵒᵈ)` under `coheytingStoneClosedsHom H ∘ V`. -/
theorem coheytingStoneClosedsHom_eval_eq_top_iff {P : Type u} {H : Type v} [CoheytingAlgebra H]
    (V : P → H) (φ : DualIntFormula P) :
    φ.eval (coheytingStoneClosedsHom H ∘ V) = ⊤ ↔ φ.eval V = ⊤ := by
  rw [DualIntFormula.map_coheytingHom_eval, ← map_top (coheytingStoneClosedsHom H)]
  exact (coheytingStoneClosedsHom_injective H).eq_iff

/-- Topological refutation reflection for dual-intuitionistic formulas along
`coheytingStoneClosedsHom H`: a formula `φ : DualIntFormula P` evaluates to the bottom value `⊥` in
`H` under `V` if and only if it evaluates to `⊥` (`∅`) in `Closeds (PrimeFilterSpec Hᵒᵈ)` under
`coheytingStoneClosedsHom H ∘ V`. -/
theorem coheytingStoneClosedsHom_eval_eq_bot_iff {P : Type u} {H : Type v} [CoheytingAlgebra H]
    (V : P → H) (φ : DualIntFormula P) :
    φ.eval (coheytingStoneClosedsHom H ∘ V) = ⊥ ↔ φ.eval V = ⊥ := by
  rw [DualIntFormula.map_coheytingHom_eval, ← map_bot (coheytingStoneClosedsHom H)]
  exact (coheytingStoneClosedsHom_injective H).eq_iff

end CoheytingStoneRepresentation

end Papers.arxiv_2411_07363
