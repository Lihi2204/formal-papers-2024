module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Thomas Chaplin, Heather A. Harrington,
   Ulrike Tillmann, "A notion of homotopy for directed graphs and their flag complexes",
   arXiv:2411.04572 (v1), https://arxiv.org/abs/2411.04572v1. Original paper copyright (c) 2024 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.Combinatorics.Digraph.Components
public import Mathlib.Algebra.Homology.ShortComplex.ModuleCat
public import Mathlib.LinearAlgebra.Dimension.Constructions
public import Mathlib.LinearAlgebra.Dimension.RankNullity
public import Papers.arxiv_2411_04572.ChainComplexes
public import Papers.arxiv_2411_04572.DigraphComplexes
import Mathlib.Tactic.Abel

/-!
# Degree-Zero Digraph Homology, Weakly Connected Components, and Euler Characteristics

Explicit homology identifications, Euler-characteristic formulas on ordered simplicial complexes,
and degree-`0` homology isomorphisms for directed flag complexes `dFl G` and allowed path
complexes `allowedPathComplex G` over an arbitrary field `𝔽`, proved under standard Lean axioms:

1. **Explicit homology bridges & low-dimensional Euler characteristics**: canonical `ModuleCat`
   and linear equivalences `omegaHomologyZeroIso`, `omegaHomologyZeroEquiv`, and
   `omegaHomologySuccEquiv`, exactness criterion `isZero_omegaHomology_succ_iff`, two- and
   three-term Euler-characteristic identities, high-degree vanishing above `Fintype.card V`, and
   non-vanishing of `H_1(dFl G)` from un-coned reciprocal edges.
2. **Degree-`0` homology and weakly connected components**: equality of `0`- and `1`-chain spaces
   of `dFl G` and `allowedPathComplex G` on loopless digraphs, canonical `H_0` isomorphisms
   `dFlHomologyZeroIsoAllowedOnDigraph` and `dFlHomologyZeroIsoAllowed`, linear equivalences
   `dFlHomologyZeroLinearEquivWCC` and `allowedHomologyZeroLinearEquivWCC` with `G.WCC →₀ 𝔽`
   (natural along weak digraph maps), and cardinal/finite dimension formulas.

## Main declarations

- `omegaHomologyZeroIso`, `omegaHomologyZeroEquiv`, `omegaHomologySuccEquiv`,
  `isZero_omegaHomology_succ_iff`, `three_term_osc_euler_finrank`, `two_term_osc_euler_finrank`.
- `dFlHomologyZeroIsoAllowedOnDigraph`, `dFlHomologyZeroIsoAllowed`,
  `dFlHomologyZeroLinearEquivWCC`, `allowedHomologyZeroLinearEquivWCC`,
  `allowedHomologyZeroLinearEquivWCC_naturality`, `rank_dFl_homology_zero`,
  `finrank_dFl_homology_zero`.

## Source correspondence

- `arXiv:2411.04572v1`, Section 2.3 (`sec:chain_complexes`, lines 583–587) and low-degree homology
  foundations for Sections 5.2–5.3.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2411_04572

open CategoryTheory Limits

universe u v w

/-! ### Explicit homology bridges and low-dimensional Euler characteristics -/

section HomologyBridge
variable (𝔽 : Type v) [Field 𝔽] {V : Type u}

lemma allowedSubmodule_toPathComplex_eq_supported (K : OrderedSimplicialComplex V) (k : ℕ) :
    allowedSubmodule 𝔽 K.toPathComplex k = Finsupp.supported 𝔽 𝔽 (K.simplices k) :=
  (omegaSubmodule_toPathComplex 𝔽 K k).symm.trans (omegaSubmodule_toPathComplex_eq_supported 𝔽 K k)

@[simp] lemma pair_deleteVertex_zero (x y : V) :
    (ElementaryPath.pair x y).deleteVertex 0 = ElementaryPath.singleton y := by ext i; rfl
@[simp] lemma pair_deleteVertex_one (x y : V) :
    (ElementaryPath.pair x y).deleteVertex 1 = ElementaryPath.singleton x := by
  ext i; rw [Fin.eq_zero i]; rfl
@[simp] lemma triple_deleteVertex_zero (x y z : V) :
    (ElementaryPath.triple x y z).deleteVertex 0 = ElementaryPath.pair y z := by
  ext ⟨i, hi⟩; match i, hi with | 0, _ => rfl | 1, _ => rfl
@[simp] lemma triple_deleteVertex_one (x y z : V) :
    (ElementaryPath.triple x y z).deleteVertex 1 = ElementaryPath.pair x z := by
  ext ⟨i, hi⟩; match i, hi with | 0, _ => rfl | 1, _ => rfl
@[simp] lemma triple_deleteVertex_two (x y z : V) :
    (ElementaryPath.triple x y z).deleteVertex 2 = ElementaryPath.pair x y := by
  ext ⟨i, hi⟩; match i, hi with | 0, _ => rfl | 1, _ => rfl

lemma omegaBoundary_oscOmegaBasis_pair (K : OrderedSimplicialComplex V) {x y : V}
    (hxy : ElementaryPath.pair x y ∈ K.simplices 1) :
    omegaBoundary 𝔽 K.toPathComplex 0 (oscOmegaBasis 𝔽 K 1 ⟨ElementaryPath.pair x y, hxy⟩) =
      oscOmegaBasis 𝔽 K 0 ⟨ElementaryPath.singleton y, K.singleton_mem y⟩ -
        oscOmegaBasis 𝔽 K 0 ⟨ElementaryPath.singleton x, K.singleton_mem x⟩ := by
  rw [omegaBoundary_oscOmegaBasis 𝔽 K, Fin.sum_univ_two]
  simp only [Fin.val_zero, pow_zero, one_smul, Fin.val_one, pow_one, neg_one_smul,
    pair_deleteVertex_zero, pair_deleteVertex_one, sub_eq_add_neg]

lemma omegaBoundary_oscOmegaBasis_triple (K : OrderedSimplicialComplex V) {x y z : V}
    (hxyz : ElementaryPath.triple x y z ∈ K.simplices 2) :
    omegaBoundary 𝔽 K.toPathComplex 1 (oscOmegaBasis 𝔽 K 2 ⟨ElementaryPath.triple x y z, hxyz⟩) =
      oscOmegaBasis 𝔽 K 1 ⟨ElementaryPath.pair y z, by simpa using K.deleteVertex_mem 0 hxyz⟩ -
        oscOmegaBasis 𝔽 K 1 ⟨ElementaryPath.pair x z, by simpa using K.deleteVertex_mem 1 hxyz⟩ +
        oscOmegaBasis 𝔽 K 1
          ⟨ElementaryPath.pair x y, by simpa using K.deleteVertex_mem 2 hxyz⟩ := by
  rw [omegaBoundary_oscOmegaBasis 𝔽 K, Fin.sum_univ_three]; simp [sub_eq_add_neg]

lemma omegaHomology_sc'_f_apply (P : PathComplex V) (k j : ℕ)
    (x : omegaSubmodule 𝔽 P (k + 1)) :
    ((omegaChainComplex 𝔽 P).sc' (k + 1) k j).f x = omegaBoundary 𝔽 P k x := by
  change ((omegaChainComplex 𝔽 P).d (k + 1) k) x = _; rw [omegaChainComplex_d]; rfl

lemma omegaSc0_ker_g (P : PathComplex V) :
    LinearMap.ker ((omegaChainComplex 𝔽 P).sc' 1 0 0).g.hom = ⊤ := by
  have hg : ((omegaChainComplex 𝔽 P).sc' 1 0 0).g = 0 :=
    (omegaChainComplex 𝔽 P).shape 0 0 (by simp)
  rw [hg]; exact LinearMap.ker_zero

/-- Quotient equivalence identifying the `sc' 1 0 0` homology model of `Ω(P)` with
`Ω_0(P) ⧸ range ∂_1`. -/
noncomputable def omegaSc0QuotEquiv (P : PathComplex V) :
    (LinearMap.ker ((omegaChainComplex 𝔽 P).sc' 1 0 0).g.hom ⧸
        LinearMap.range ((omegaChainComplex 𝔽 P).sc' 1 0 0).moduleCatToCycles) ≃ₗ[𝔽]
      (omegaSubmodule 𝔽 P 0 ⧸ LinearMap.range (omegaBoundary 𝔽 P 0)) :=
  Submodule.Quotient.equiv _ _ (LinearEquiv.ofTop _ (omegaSc0_ker_g 𝔽 P)) <| by
    ext x; simp only [Submodule.mem_map, LinearMap.mem_range]; constructor
    · rintro ⟨⟨a, _⟩, ⟨y, hy⟩, hax⟩
      exact ⟨y, ((omegaHomology_sc'_f_apply 𝔽 P 0 0 y).symm.trans
        (congrArg Subtype.val hy)).trans hax⟩
    · rintro ⟨y, hy⟩
      refine ⟨⟨x, by rw [omegaSc0_ker_g]; trivial⟩, ⟨y, Subtype.ext ?_⟩, rfl⟩
      exact (omegaHomology_sc'_f_apply 𝔽 P 0 0 y).trans hy

/-- Linear equivalence identifying `H_0(Ω(P))` with `Ω_0(P) ⧸ range ∂_1`. -/
noncomputable def omegaHomologyZeroEquiv (P : PathComplex V) :
    ((omegaChainComplex 𝔽 P).homology 0 : Type (max u v)) ≃ₗ[𝔽]
      (omegaSubmodule 𝔽 P 0 ⧸ LinearMap.range (omegaBoundary 𝔽 P 0)) :=
  (ShortComplex.homologyMapIso ((omegaChainComplex 𝔽 P).isoSc' 1 0 0
      ((ComplexShape.down ℕ).prev_eq' rfl) ((ComplexShape.down ℕ).next_eq_self' 0 (by simp))) ≪≫
    ((omegaChainComplex 𝔽 P).sc' 1 0 0).moduleCatHomologyIso).toLinearEquiv.trans
    (omegaSc0QuotEquiv 𝔽 P)

/-- Canonical `ModuleCat` isomorphism identifying `H_0(Ω(P))` with `Ω_0(P) ⧸ range ∂_1`. -/
noncomputable def omegaHomologyZeroIso (P : PathComplex V) :
    (omegaChainComplex 𝔽 P).homology 0 ≅
      ModuleCat.of 𝔽 (omegaSubmodule 𝔽 P 0 ⧸ LinearMap.range (omegaBoundary 𝔽 P 0)) :=
  (omegaHomologyZeroEquiv 𝔽 P).toModuleIso

lemma omegaHomologyZeroIso_naturality {V₁ V₂ : Type u} {P₁ : PathComplex V₁}
    {P₂ : PathComplex V₂} {f : V₁ → V₂} (hf : IsWeakPathMorphism P₁ P₂ f) :
    HomologicalComplex.homologyMap (omegaChainMap 𝔽 hf) 0 ≫ (omegaHomologyZeroIso 𝔽 P₂).hom =
      (omegaHomologyZeroIso 𝔽 P₁).hom ≫
        ModuleCat.ofHom (Submodule.mapQ _ _ (omegaComponentMap 𝔽 hf 0) (by
          rintro _ ⟨c, rfl⟩
          exact ⟨omegaComponentMap 𝔽 hf 1 c,
            LinearMap.congr_fun (omegaBoundary_comp_omegaComponentMap 𝔽 hf 0) c⟩)) := by
  let φ := omegaChainMap 𝔽 hf
  have hprev : (ComplexShape.down ℕ).prev 0 = 1 := (ComplexShape.down ℕ).prev_eq' rfl
  have hnext : (ComplexShape.down ℕ).next 0 = 0 :=
    (ComplexShape.down ℕ).next_eq_self' 0 (by simp)
  have h1 : HomologicalComplex.homologyMap φ 0 ≫
      ShortComplex.homologyMap (((omegaChainComplex 𝔽 P₂).isoSc' 1 0 0 hprev hnext).hom) =
      ShortComplex.homologyMap (((omegaChainComplex 𝔽 P₁).isoSc' 1 0 0 hprev hnext).hom) ≫
        ShortComplex.homologyMap ((HomologicalComplex.shortComplexFunctor' _ _ 1 0 0).map φ) := by
    let α := HomologicalComplex.natIsoSc' (ModuleCat.{max u v} 𝔽)
      (ComplexShape.down ℕ) 1 0 0 hprev hnext
    exact (ShortComplex.homologyFunctor (ModuleCat.{max u v} 𝔽)).map_comp _ _
      |>.symm.trans <|
      (congrArg (ShortComplex.homologyFunctor _).map (α.hom.naturality φ)).trans <|
      (ShortComplex.homologyFunctor (ModuleCat.{max u v} 𝔽)).map_comp _ _
  have hπ : ∀ {W : Type u} (P : PathComplex W) (c : ((omegaChainComplex 𝔽 P).sc' 1 0 0).cycles),
      ((((omegaChainComplex 𝔽 P).sc' 1 0 0).moduleCatHomologyIso ≪≫
          (omegaSc0QuotEquiv 𝔽 P).toModuleIso).hom)
        (((omegaChainComplex 𝔽 P).sc' 1 0 0).homologyπ c) =
        Submodule.Quotient.mk (((omegaChainComplex 𝔽 P).sc' 1 0 0).iCycles c) := fun P c ↦ by
    let S := (omegaChainComplex 𝔽 P).sc' 1 0 0
    have hp : S.moduleCatHomologyIso.hom (S.homologyπ c) =
        Submodule.Quotient.mk (S.moduleCatCyclesIso.hom c) :=
      ConcreteCategory.congr_hom S.π_moduleCatCyclesIso_hom c
    exact (congrArg (omegaSc0QuotEquiv 𝔽 P) hp).trans
      (congrArg (Submodule.Quotient.mk (p := _))
        (ConcreteCategory.congr_hom S.moduleCatCyclesIso_hom_i c))
  let qMap := Submodule.mapQ (LinearMap.range (omegaBoundary 𝔽 P₁ 0))
    (LinearMap.range (omegaBoundary 𝔽 P₂ 0)) (omegaComponentMap 𝔽 hf 0) (by
      rintro _ ⟨c, rfl⟩
      exact ⟨omegaComponentMap 𝔽 hf 1 c,
        LinearMap.congr_fun (omegaBoundary_comp_omegaComponentMap 𝔽 hf 0) c⟩)
  have hmid : ShortComplex.homologyMap ((HomologicalComplex.shortComplexFunctor' _ _ 1 0 0).map φ) ≫
      (((omegaChainComplex 𝔽 P₂).sc' 1 0 0).moduleCatHomologyIso ≪≫
        (omegaSc0QuotEquiv 𝔽 P₂).toModuleIso).hom =
      (((omegaChainComplex 𝔽 P₁).sc' 1 0 0).moduleCatHomologyIso ≪≫
        (omegaSc0QuotEquiv 𝔽 P₁).toModuleIso).hom ≫ ModuleCat.ofHom qMap := by
    rw [← cancel_epi ((omegaChainComplex 𝔽 P₁).sc' 1 0 0).homologyπ,
      ShortComplex.homologyπ_naturality_assoc]
    apply ModuleCat.hom_ext; refine LinearMap.ext fun c ↦ ?_
    let ψ := (HomologicalComplex.shortComplexFunctor' _ _ 1 0 0).map φ
    exact (hπ P₂ (ShortComplex.cyclesMap ψ c)).trans <|
      (congrArg (Submodule.Quotient.mk (p := _))
        (ConcreteCategory.congr_hom (ShortComplex.cyclesMap_i ψ) c)).trans <|
      (congrArg qMap (hπ P₁ c)).symm
  exact (Category.assoc _ _ _).symm.trans <|
    (h1 =≫ _).trans <|
      (Category.assoc _ _ _).trans <|
        (_ ≫= hmid).trans (Category.assoc _ _ _).symm

/-- Linear equivalence identifying `H_{m+1}(Ω(P))` with `ker ∂_{m+1} ⧸ im ∂_{m+2}`. -/
noncomputable def omegaHomologySuccEquiv (P : PathComplex V) (m : ℕ) :
    ((omegaChainComplex 𝔽 P).homology (m + 1) : Type (max u v)) ≃ₗ[𝔽]
      (LinearMap.ker (omegaBoundary 𝔽 P m) ⧸
        (LinearMap.range (omegaBoundary 𝔽 P (m + 1))).comap
          (LinearMap.ker (omegaBoundary 𝔽 P m)).subtype) := by
  let C := omegaChainComplex 𝔽 P
  have hg : (C.sc' (m + 2) (m + 1) m).g = ModuleCat.ofHom (omegaBoundary 𝔽 P m) :=
    omegaChainComplex_d 𝔽 P m
  refine (ShortComplex.homologyMapIso (C.isoSc' (m + 2) (m + 1) m
      ((ComplexShape.down ℕ).prev_eq' rfl) ((ComplexShape.down ℕ).next_eq' rfl)) ≪≫
    (C.sc' (m + 2) (m + 1) m).moduleCatHomologyIso).toLinearEquiv.trans
    (Submodule.Quotient.equiv _ _ (LinearEquiv.ofEq _ _ (by rw [hg]; rfl)) ?_)
  ext ⟨x, hx⟩
  simp only [Submodule.mem_map, LinearMap.mem_range, Submodule.mem_comap, Submodule.coe_subtype]
  constructor
  · rintro ⟨⟨a, _⟩, ⟨y, hy⟩, hax⟩
    exact ⟨y, ((omegaHomology_sc'_f_apply 𝔽 P (m + 1) m y).symm.trans
      (congrArg Subtype.val hy)).trans (congrArg Subtype.val hax)⟩
  · rintro ⟨y, hy⟩
    refine ⟨⟨x, by rw [hg]; exact hx⟩, ⟨y, Subtype.ext ?_⟩, rfl⟩
    exact (omegaHomology_sc'_f_apply 𝔽 P (m + 1) m y).trans hy

/-- Exactness criterion for vanishing of `H_{m+1}(Ω(P))`. -/
theorem isZero_omegaHomology_succ_iff (P : PathComplex V) (m : ℕ) :
    IsZero ((omegaChainComplex 𝔽 P).homology (m + 1)) ↔
      LinearMap.ker (omegaBoundary 𝔽 P m) ≤ LinearMap.range (omegaBoundary 𝔽 P (m + 1)) := by
  let C := omegaChainComplex 𝔽 P
  have hg : (C.sc' (m + 2) (m + 1) m).g = ModuleCat.ofHom (omegaBoundary 𝔽 P m) :=
    omegaChainComplex_d 𝔽 P m
  have hf : (C.sc' (m + 2) (m + 1) m).f = ModuleCat.ofHom (omegaBoundary 𝔽 P (m + 1)) :=
    omegaChainComplex_d 𝔽 P (m + 1)
  change IsZero ((C.sc (m + 1)).homology) ↔ _
  rw [← (C.sc (m + 1)).exact_iff_isZero_homology,
    ShortComplex.exact_iff_of_iso (C.isoSc' (m + 2) (m + 1) m
      ((ComplexShape.down ℕ).prev_eq' rfl) ((ComplexShape.down ℕ).next_eq' rfl)),
    ShortComplex.moduleCat_exact_iff_ker_sub_range, hg, hf]; rfl

lemma finrank_eq_zero_of_isZero {M : ModuleCat.{max u v} 𝔽} (hM : IsZero M) :
    Module.finrank 𝔽 M = 0 := by
  have : Subsingleton M := ModuleCat.subsingleton_of_isZero hM
  exact Module.finrank_zero_of_subsingleton

/-- If an ordered simplicial complex has no `k`-simplices, its `k`-th homology vanishes. -/
theorem isZero_osc_homology_of_simplices_empty (K : OrderedSimplicialComplex V) {k : ℕ}
    (hk : K.simplices k = ∅) :
    IsZero ((omegaChainComplex 𝔽 K.toPathComplex).homology k) := by
  apply ShortComplex.isZero_homology_of_isZero_X₂
  change IsZero (ModuleCat.of 𝔽 (omegaSubmodule 𝔽 K.toPathComplex k))
  rw [ModuleCat.isZero_of_iff_subsingleton, omegaSubmodule_toPathComplex_eq_supported, hk,
    Finsupp.supported_empty]; infer_instance

lemma omegaBoundary_rem_eq_zero (P : PathComplex V) {z r : omegaSubmodule 𝔽 P 1}
    (hz : z ∈ LinearMap.ker (omegaBoundary 𝔽 P 0))
    (hr : z - r ∈ LinearMap.range (omegaBoundary 𝔽 P 1)) :
    omegaBoundary 𝔽 P 0 r = 0 := by
  rcases hr with ⟨y, hy⟩
  have hzy := congrArg (omegaBoundary 𝔽 P 0) hy
  have hdd : omegaBoundary 𝔽 P 0 (omegaBoundary 𝔽 P 1 y) = 0 :=
    LinearMap.congr_fun (omegaBoundary_comp_omegaBoundary 𝔽 P 0) y
  rw [hdd, map_sub, LinearMap.mem_ker.mp hz, zero_sub] at hzy; exact neg_eq_zero.mp hzy.symm

/-- Coordinate functional evaluating a `0`-chain of `K` at `[singleton u]`. -/
noncomputable def evalSingleton (K : OrderedSimplicialComplex V) (u : V) :
    omegaSubmodule 𝔽 K.toPathComplex 0 →ₗ[𝔽] 𝔽 :=
  (Finsupp.lapply (ElementaryPath.singleton u)).comp (omegaSubmodule 𝔽 K.toPathComplex 0).subtype

lemma evalSingleton_basis [DecidableEq V] (K : OrderedSimplicialComplex V) (u v : V) :
    evalSingleton 𝔽 K u (oscOmegaBasis 𝔽 K 0 ⟨ElementaryPath.singleton v, K.singleton_mem v⟩) =
      if v = u then 1 else 0 := by
  simp only [evalSingleton, LinearMap.comp_apply, Submodule.coe_subtype,
    coe_oscOmegaBasis_apply 𝔽 (K := K), Finsupp.lapply_apply, Finsupp.single_apply,
    ElementaryPath.singleton_inj]

/-- Euler-characteristic identity for ordered simplicial complexes with `K.simplices 3 = ∅`. -/
theorem three_term_osc_euler_finrank [Finite V] (K : OrderedSimplicialComplex V)
    (h3 : K.simplices 3 = ∅) :
    Module.finrank 𝔽 ((omegaChainComplex 𝔽 K.toPathComplex).homology 0) +
        Module.finrank 𝔽 (omegaSubmodule 𝔽 K.toPathComplex 1) +
        Module.finrank 𝔽 ((omegaChainComplex 𝔽 K.toPathComplex).homology 2) =
      Module.finrank 𝔽 (omegaSubmodule 𝔽 K.toPathComplex 0) +
        Module.finrank 𝔽 ((omegaChainComplex 𝔽 K.toPathComplex).homology 1) +
        Module.finrank 𝔽 (omegaSubmodule 𝔽 K.toPathComplex 2) := by
  cases nonempty_fintype V
  have : ∀ k, Module.Finite 𝔽 (omegaSubmodule 𝔽 K.toPathComplex k) := fun k ↦
    Module.Finite.equiv (oscOmegaEquiv 𝔽 K k).symm
  have h0 : Module.finrank 𝔽 ((omegaChainComplex 𝔽 K.toPathComplex).homology 0) +
      Module.finrank 𝔽 (LinearMap.range (omegaBoundary 𝔽 K.toPathComplex 0)) =
      Module.finrank 𝔽 (omegaSubmodule 𝔽 K.toPathComplex 0) := by
    rw [(omegaHomologyZeroEquiv 𝔽 K.toPathComplex).finrank_eq]
    exact Submodule.finrank_quotient_add_finrank _
  have hd0 : Module.finrank 𝔽 (LinearMap.range (omegaBoundary 𝔽 K.toPathComplex 0)) +
      Module.finrank 𝔽 (LinearMap.ker (omegaBoundary 𝔽 K.toPathComplex 0)) =
      Module.finrank 𝔽 (omegaSubmodule 𝔽 K.toPathComplex 1) :=
    LinearMap.finrank_range_add_finrank_ker (omegaBoundary 𝔽 K.toPathComplex 0)
  have hd1 : Module.finrank 𝔽 (LinearMap.range (omegaBoundary 𝔽 K.toPathComplex 1)) +
      Module.finrank 𝔽 (LinearMap.ker (omegaBoundary 𝔽 K.toPathComplex 1)) =
      Module.finrank 𝔽 (omegaSubmodule 𝔽 K.toPathComplex 2) :=
    LinearMap.finrank_range_add_finrank_ker (omegaBoundary 𝔽 K.toPathComplex 1)
  have hle1 : LinearMap.range (omegaBoundary 𝔽 K.toPathComplex 1) ≤
      LinearMap.ker (omegaBoundary 𝔽 K.toPathComplex 0) := by
    rintro _ ⟨x, rfl⟩
    exact LinearMap.congr_fun (omegaBoundary_comp_omegaBoundary 𝔽 K.toPathComplex 0) x
  have h1 : Module.finrank 𝔽 ((omegaChainComplex 𝔽 K.toPathComplex).homology 1) +
      Module.finrank 𝔽 (LinearMap.range (omegaBoundary 𝔽 K.toPathComplex 1)) =
      Module.finrank 𝔽 (LinearMap.ker (omegaBoundary 𝔽 K.toPathComplex 0)) := by
    rw [(omegaHomologySuccEquiv 𝔽 K.toPathComplex 0).finrank_eq,
      ← (Submodule.comapSubtypeEquivOfLe hle1).finrank_eq]
    exact Submodule.finrank_quotient_add_finrank _
  have hbot3 : omegaSubmodule 𝔽 K.toPathComplex 3 = ⊥ := by
    rw [omegaSubmodule_toPathComplex_eq_supported, h3, Finsupp.supported_empty]
  have hran2 : (LinearMap.range (omegaBoundary 𝔽 K.toPathComplex 2)).comap
      (LinearMap.ker (omegaBoundary 𝔽 K.toPathComplex 1)).subtype = ⊥ := by
    rw [eq_bot_iff]; rintro ⟨x, _⟩ ⟨y, hy⟩
    have hy0 : y = 0 := Subtype.ext ((Submodule.mem_bot 𝔽).mp (hbot3 ▸ y.2))
    subst hy0; simp at hy; exact Subtype.ext hy.symm
  have h2 : Module.finrank 𝔽 ((omegaChainComplex 𝔽 K.toPathComplex).homology 2) =
      Module.finrank 𝔽 (LinearMap.ker (omegaBoundary 𝔽 K.toPathComplex 1)) := by
    rw [(omegaHomologySuccEquiv 𝔽 K.toPathComplex 1).finrank_eq, hran2]
    exact (Submodule.quotEquivOfEqBot _ rfl).finrank_eq
  omega

/-- Euler-characteristic identity for ordered simplicial complexes with `K.simplices 2 = ∅`. -/
theorem two_term_osc_euler_finrank [Finite V] (K : OrderedSimplicialComplex V)
    (h2 : K.simplices 2 = ∅) :
    Module.finrank 𝔽 ((omegaChainComplex 𝔽 K.toPathComplex).homology 0) +
        Module.finrank 𝔽 (omegaSubmodule 𝔽 K.toPathComplex 1) =
      Module.finrank 𝔽 (omegaSubmodule 𝔽 K.toPathComplex 0) +
        Module.finrank 𝔽 ((omegaChainComplex 𝔽 K.toPathComplex).homology 1) := by
  have h3 : K.simplices 3 = ∅ := by
    ext p; simp only [Set.mem_empty_iff_false, iff_false]
    intro hp; exact Set.eq_empty_iff_forall_notMem.mp h2 _ (K.deleteVertex_mem 0 hp)
  have heuler := three_term_osc_euler_finrank 𝔽 K h3
  have hc2 : Module.finrank 𝔽 (omegaSubmodule 𝔽 K.toPathComplex 2) = 0 := by
    rw [omegaSubmodule_toPathComplex_eq_supported, h2, Finsupp.supported_empty]
    exact Module.finrank_zero_of_subsingleton
  rw [finrank_eq_zero_of_isZero 𝔽 (isZero_osc_homology_of_simplices_empty 𝔽 K h2), hc2] at heuler
  omega

/-- High-degree simplices vanish above the vertex cardinality of an ordered simplicial complex. -/
theorem simplices_eq_empty_of_card_le [Fintype V] (K : OrderedSimplicialComplex V)
    {k : ℕ} (hk : Fintype.card V ≤ k) : K.simplices k = ∅ := by
  ext p; simp only [Set.mem_empty_iff_false, iff_false]; intro hp
  obtain ⟨i, j, hij, heq⟩ := Fintype.exists_ne_map_eq_of_card_lt p (by simp; omega)
  exact hij (K.isSimplicial hp heq)

/-- Chain groups of an ordered simplicial complex vanish in degrees `k ≥ Fintype.card V`. -/
theorem omegaSubmodule_eq_bot_of_card_le [Fintype V]
    (K : OrderedSimplicialComplex V) {k : ℕ} (hk : Fintype.card V ≤ k) :
    omegaSubmodule 𝔽 K.toPathComplex k = ⊥ := by
  rw [omegaSubmodule_toPathComplex_eq_supported, simplices_eq_empty_of_card_le K hk,
    Finsupp.supported_empty]

/-- Homology of any ordered simplicial complex vanishes in degrees `k ≥ Fintype.card V`. -/
theorem isZero_osc_homology_of_card_le [Fintype V]
    (K : OrderedSimplicialComplex V) {k : ℕ} (hk : Fintype.card V ≤ k) :
    IsZero ((omegaChainComplex 𝔽 K.toPathComplex).homology k) :=
  isZero_osc_homology_of_simplices_empty 𝔽 K (simplices_eq_empty_of_card_le K hk)

/-- Any reciprocal edge `u ↔ v` (`u ≠ v`) in a digraph with no directed `2`-simplices generates
a non-trivial homology class in `H_1(dFl G)`. -/
theorem not_isZero_dFl_homology_one_of_reciprocal_of_simplices_two_eq_empty
    {G : Digraph V} {u v : V} (huv : u ≠ v) (hadj₁ : G.Adj u v) (hadj₂ : G.Adj v u)
    (h2 : (dFl G).simplices 2 = ∅) :
    ¬ IsZero ((omegaChainComplex 𝔽 (dFl G).toPathComplex).homology 1) := by
  let K := dFl G; rw [isZero_omegaHomology_succ_iff]; intro hle
  let c : omegaSubmodule 𝔽 K.toPathComplex 1 :=
    oscOmegaBasis 𝔽 K 1 ⟨ElementaryPath.pair u v, pair_mem_dFl_iff.mpr ⟨huv, hadj₁⟩⟩ +
      oscOmegaBasis 𝔽 K 1 ⟨ElementaryPath.pair v u, pair_mem_dFl_iff.mpr ⟨huv.symm, hadj₂⟩⟩
  have hc : c ∈ LinearMap.ker (omegaBoundary 𝔽 K.toPathComplex 0) := by
    rw [LinearMap.mem_ker, map_add, omegaBoundary_oscOmegaBasis_pair,
      omegaBoundary_oscOmegaBasis_pair]; abel
  rcases hle hc with ⟨y, hy⟩
  have hy0 : y = 0 := Subtype.ext ((Submodule.mem_bot 𝔽).mp
    ((by rw [omegaSubmodule_toPathComplex_eq_supported, h2, Finsupp.supported_empty] :
      omegaSubmodule 𝔽 K.toPathComplex 2 = ⊥) ▸ y.2))
  subst hy0; simp at hy
  have hval := congrArg (fun w : omegaSubmodule 𝔽 K.toPathComplex 1 ↦
    w.1 (ElementaryPath.pair u v)) hy.symm
  have hne : ElementaryPath.pair v u ≠ ElementaryPath.pair u v := fun h ↦
    huv (congrArg (fun p ↦ p 0) h).symm
  simp [c, hne] at hval

/-- Decidable membership in `(dFl G).simplices k` on vertex types with decidable equality and
arcs. -/
instance instDecidablePredSimplices [DecidableEq V]
    (G : Digraph V) [DecidableRel G.Adj] (k : ℕ) :
    DecidablePred (· ∈ (dFl G).simplices k) := fun p ↦
  decidable_of_iff
    ((∀ i j : Fin (k + 1), p i = p j → i = j) ∧
      ∀ i j : Fin (k + 1), i < j → G.Adj (p i) (p j))
    ⟨fun ⟨h1, h2⟩ ↦ ⟨fun _ _ h ↦ h1 _ _ h, fun _ _ h ↦ h2 _ _ h⟩,
      fun ⟨h1, h2⟩ ↦ ⟨fun _ _ h ↦ h1 h, fun _ _ h ↦ h2 h⟩⟩

end HomologyBridge

/-! ### Degree-`0` homology, allowed path homology, and weakly connected components -/

section DegreeZeroWCC
variable (𝔽 : Type v) [Field 𝔽]

@[simp] lemma allowedSubmodule_zero_eq_top {V : Type u} (P : PathComplex V) :
    allowedSubmodule 𝔽 P 0 = ⊤ := by ext x; simp [mem_allowedSubmodule_iff, P.zero_mem]
lemma omegaSubmodule_zero_eq_top {V : Type u} (P : PathComplex V) :
    omegaSubmodule 𝔽 P 0 = ⊤ := allowedSubmodule_zero_eq_top 𝔽 P
@[simp] lemma omegaSubmodule_one_eq_allowedSubmodule {V : Type u} (P : PathComplex V) :
    omegaSubmodule 𝔽 P 1 = allowedSubmodule 𝔽 P 1 := by
  ext c; simp [mem_omegaSubmodule_succ, allowedSubmodule_zero_eq_top 𝔽 P]

/-- On any digraph `G`, `(dFl G).toPathComplex` and `allowedPathComplex G` share `0`-chains. -/
theorem omegaSubmodule_zero_dFl_eq_allowed {V : Type u} (G : Digraph V) :
    omegaSubmodule 𝔽 (dFl G).toPathComplex 0 = omegaSubmodule 𝔽 (allowedPathComplex G) 0 := by
  simp

/-- On a loopless digraph `G`, `(dFl G).toPathComplex` and `allowedPathComplex G` have identical
`1`-chain spaces `Ω_1`. -/
theorem omegaSubmodule_one_dFl_eq_allowed {V : Type u} {G : Digraph V} (hG : G.IsLoopless) :
    omegaSubmodule 𝔽 (dFl G).toPathComplex 1 = omegaSubmodule 𝔽 (allowedPathComplex G) 1 := by
  ext x
  simp only [omegaSubmodule_one_eq_allowedSubmodule, mem_allowedSubmodule_iff]
  refine forall_congr' fun p ↦ ?_
  rw [p.eq_pair, OrderedSimplicialComplex.toPathComplex_paths,
    pair_mem_dFl_iff_of_isLoopless hG, pair_mem_allowedPathComplex_iff]

/-- Canonical isomorphism `H_0(dFl G) ≅ H_0(𝒜(G))` induced by `dFl G ↪ 𝒜(G)` on a loopless
digraph `G`. -/
noncomputable def dFlHomologyZeroIsoAllowedOnDigraph {V : Type u} (G : Digraph V)
    (hG : G.IsLoopless) :
    (omegaChainComplex 𝔽 (dFl G).toPathComplex).homology 0 ≅
      (omegaChainComplex 𝔽 (allowedPathComplex G)).homology 0 := by
  let hf := (isStrongPathMorphism_id_dFl_to_allowedPathComplex G).isWeakPathMorphism
  let eId := LinearEquiv.ofEq _ _ (omegaSubmodule_zero_dFl_eq_allowed 𝔽 G)
  have hmap : Submodule.map eId.toLinearMap
        (LinearMap.range (omegaBoundary 𝔽 (dFl G).toPathComplex 0)) =
      LinearMap.range (omegaBoundary 𝔽 (allowedPathComplex G) 0) := by
    ext x; simp only [Submodule.mem_map, LinearMap.mem_range]; constructor
    · rintro ⟨_, ⟨c, rfl⟩, rfl⟩
      exact ⟨⟨c.1, omegaSubmodule_one_dFl_eq_allowed 𝔽 hG ▸ c.2⟩, rfl⟩
    · rintro ⟨c, rfl⟩
      exact ⟨_, ⟨⟨c.1, (omegaSubmodule_one_dFl_eq_allowed 𝔽 hG).symm ▸ c.2⟩, rfl⟩, rfl⟩
  let eComp := omegaHomologyZeroIso 𝔽 (dFl G).toPathComplex ≪≫
    (Submodule.Quotient.equiv _ _ eId hmap).toModuleIso ≪≫
    (omegaHomologyZeroIso 𝔽 (allowedPathComplex G)).symm
  have hhom : HomologicalComplex.homologyMap (omegaChainMap 𝔽 hf) 0 = eComp.hom := by
    rw [← cancel_mono (omegaHomologyZeroIso 𝔽 (allowedPathComplex G)).hom,
      omegaHomologyZeroIso_naturality 𝔽 hf]
    dsimp only [eComp, Iso.trans_hom, Iso.symm_hom]
    rw [Category.assoc, Category.assoc, Iso.inv_hom_id, Category.comp_id]
    congr 1; apply ModuleCat.hom_ext; ext c
    apply congrArg (Submodule.Quotient.mk (p := _)); apply Subtype.ext
    exact regPushforward_id_apply_of_mem 𝔽 ((mem_regPathSubmodule_iff 𝔽).mpr fun p hp ↦
      absurd (p.eq_singleton ▸ ElementaryPath.isRegular_singleton (p 0)) hp)
  exact
    { hom := HomologicalComplex.homologyMap (omegaChainMap 𝔽 hf) 0
      inv := eComp.inv
      hom_inv_id := by rw [hhom, eComp.hom_inv_id]
      inv_hom_id := by rw [hhom, eComp.inv_hom_id] }

/-- Bundled `WkDgr` isomorphism `(H_0 ∘ Ω ∘ dFl)(X) ≅ (H_0 ∘ Ω ∘ 𝒜)(X)`. -/
noncomputable def dFlHomologyZeroIsoAllowed (X : WkDgr.{u}) :
    (pathHomologyFunctor 𝔽 0).obj
        (tcOSCToWkRPC.obj (dFlTcFunctor.obj ⟨X.V, X.digraph, X.isLoopless⟩)) ≅
      (pathHomologyFunctor 𝔽 0).obj (allowedWkFunctor.obj X) :=
  dFlHomologyZeroIsoAllowedOnDigraph 𝔽 X.digraph X.isLoopless

/-- Linear projection `Ω_0(P) →ₗ[𝔽] (G.WCC →₀ 𝔽)` sending `[singleton v]` to `[G.toWCC v]`. -/
noncomputable def wccChainMap {V : Type u} (G : Digraph V) (P : PathComplex V) :
    omegaSubmodule 𝔽 P 0 →ₗ[𝔽] (G.WCC →₀ 𝔽) :=
  (Finsupp.lmapDomain 𝔽 𝔽 (fun p : ElementaryPath V 0 ↦ G.toWCC (p 0))).comp
    (omegaSubmodule 𝔽 P 0).subtype

lemma wccChainMap_single {V : Type u} (G : Digraph V) (P : PathComplex V)
    (v : V) (c : 𝔽) :
    wccChainMap 𝔽 G P ⟨Finsupp.single (ElementaryPath.singleton v) c,
      single_mem_allowedSubmodule 𝔽 (P.singleton_mem v) c⟩ = Finsupp.single (G.toWCC v) c := by
  have _ := P.singleton_mem v
  change Finsupp.mapDomain (fun p : ElementaryPath V 0 ↦ G.toWCC (p 0))
    (Finsupp.single (ElementaryPath.singleton v) c) = _; simp

lemma wccChainMap_surjective {V : Type u} (G : Digraph V) (P : PathComplex V) :
    Function.Surjective (wccChainMap 𝔽 G P) := by
  intro y; induction y using Finsupp.induction_linear with
  | zero => exact ⟨0, map_zero _⟩
  | add _ _ hx hy => rcases hx with ⟨a, rfl⟩; rcases hy with ⟨b, rfl⟩; exact ⟨a + b, map_add _ a b⟩
  | single W c =>
    obtain ⟨v, rfl⟩ := G.toWCC_surjective W
    exact ⟨⟨Finsupp.single (ElementaryPath.singleton v) c,
      single_mem_allowedSubmodule 𝔽 (P.singleton_mem v) c⟩, wccChainMap_single 𝔽 G P v c⟩

lemma singleton_sub_mem_range_dFl_boundary {V : Type u} (G : Digraph V) {u v : V}
    (huv : G.toWCC u = G.toWCC v) :
    (⟨Finsupp.single (ElementaryPath.singleton u) 1 -
        Finsupp.single (ElementaryPath.singleton v) 1,
      by simp⟩ : omegaSubmodule 𝔽 (dFl G).toPathComplex 0) ∈
      LinearMap.range (omegaBoundary 𝔽 (dFl G).toPathComplex 0) := by
  rw [Digraph.toWCC_eq_iff_reachable] at huv
  obtain ⟨w⟩ := huv
  induction w with
  | nil => exact ⟨0, by rw [map_zero]; apply Subtype.ext; simp⟩
  | @cons x y z hadj _ ih =>
    have hstep : (⟨Finsupp.single (ElementaryPath.singleton x) 1 -
          Finsupp.single (ElementaryPath.singleton y) 1,
        by simp⟩ : omegaSubmodule 𝔽 (dFl G).toPathComplex 0) ∈
        LinearMap.range (omegaBoundary 𝔽 (dFl G).toPathComplex 0) := by
      rcases hadj with ⟨hxy, hdir | hdir⟩
      · refine ⟨-oscOmegaBasis 𝔽 (dFl G) 1 ⟨ElementaryPath.pair x y,
          pair_mem_dFl_iff.mpr ⟨hxy, hdir⟩⟩, ?_⟩
        rw [map_neg, omegaBoundary_oscOmegaBasis_pair]
        apply Subtype.ext; simp only [Submodule.coe_neg, Submodule.coe_sub,
          coe_oscOmegaBasis_apply]; abel
      · refine ⟨oscOmegaBasis 𝔽 (dFl G) 1 ⟨ElementaryPath.pair y x,
          pair_mem_dFl_iff.mpr ⟨hxy.symm, hdir⟩⟩, ?_⟩
        rw [omegaBoundary_oscOmegaBasis_pair]
        apply Subtype.ext; simp only [Submodule.coe_sub, coe_oscOmegaBasis_apply]
    convert Submodule.add_mem _ hstep ih using 1
    apply Subtype.ext; simp only [Submodule.coe_add]; abel

lemma ker_wccChainMap_dFl {V : Type u} (G : Digraph V) :
    LinearMap.ker (wccChainMap 𝔽 G (dFl G).toPathComplex) =
      LinearMap.range (omegaBoundary 𝔽 (dFl G).toPathComplex 0) := by
  let K := dFl G; refine le_antisymm ?_ ?_
  · intro c hc
    let rep : G.WCC → V := fun W ↦ (G.toWCC_surjective W).choose
    let liftWCC := Finsupp.lmapDomain 𝔽 𝔽 (fun W : G.WCC ↦ ElementaryPath.singleton (rep W))
    have hzero : liftWCC (wccChainMap 𝔽 G K.toPathComplex c) = 0 := by
      rw [LinearMap.mem_ker.mp hc, map_zero]
    suffices hdiff : ∀ x : ElementaryPath V 0 →₀ 𝔽,
        (⟨x - liftWCC (Finsupp.lmapDomain 𝔽 𝔽 (fun p : ElementaryPath V 0 ↦ G.toWCC (p 0)) x),
          by simp⟩ : omegaSubmodule 𝔽 K.toPathComplex 0) ∈
          LinearMap.range (omegaBoundary 𝔽 K.toPathComplex 0) by
      have hce : (⟨c.1 - liftWCC (Finsupp.lmapDomain 𝔽 𝔽
            (fun p : ElementaryPath V 0 ↦ G.toWCC (p 0)) c.1),
          by simp⟩ : omegaSubmodule 𝔽 K.toPathComplex 0) = c := Subtype.ext (by
        change c.1 - liftWCC (wccChainMap 𝔽 G K.toPathComplex c) = c.1; rw [hzero, sub_zero])
      exact hce ▸ hdiff c.1
    intro x; induction x using Finsupp.induction_linear with
    | zero =>
      convert Submodule.zero_mem (LinearMap.range (omegaBoundary 𝔽 K.toPathComplex 0)) using 1
      apply Subtype.ext; simp
    | add _ _ hy hz =>
      convert Submodule.add_mem _ hy hz using 1
      apply Subtype.ext; simp only [Submodule.coe_add, map_add]; abel
    | single p a =>
      have heq : G.toWCC (p 0) = G.toWCC (rep (G.toWCC (p 0))) :=
        ((G.toWCC_surjective _).choose_spec).symm
      convert Submodule.smul_mem _ a (singleton_sub_mem_range_dFl_boundary 𝔽 G heq) using 1
      apply Subtype.ext
      change Finsupp.single p a -
          liftWCC (Finsupp.mapDomain (fun q : ElementaryPath V 0 ↦ G.toWCC (q 0))
            (Finsupp.single p a)) =
        a • (Finsupp.single (ElementaryPath.singleton (p 0)) 1 -
          Finsupp.single (ElementaryPath.singleton (rep (G.toWCC (p 0)))) 1)
      conv_lhs => rw [p.eq_singleton]
      simp [liftWCC, smul_sub]
  · rintro _ ⟨x, rfl⟩
    rw [LinearMap.mem_ker]
    change Finsupp.lmapDomain 𝔽 𝔽 (fun q : ElementaryPath V 0 ↦ G.toWCC (q 0))
      (regBoundary 𝔽 V 0 x.1) = 0
    have hx := x.2.1
    rw [allowedSubmodule_toPathComplex_eq_supported, Finsupp.supported_eq_span_single] at hx
    generalize x.1 = y at hx
    induction hx using Submodule.span_induction with
    | zero => simp
    | add _ _ _ _ hy hz => simp [map_add, hy, hz]
    | smul _ _ _ hy => simp [map_smul, hy]
    | mem _ hp =>
      rcases hp with ⟨p, hp, rfl⟩
      rw [p.eq_pair] at hp ⊢
      rw [regBoundary_single_of_mem_simplices 𝔽 K hp, Fin.sum_univ_two]
      simp [map_add, map_neg, G.toWCC_eq_of_adj (pair_mem_dFl_iff.mp hp).2]

lemma ker_wccChainMap_allowed {V : Type u} {G : Digraph V} (hG : G.IsLoopless) :
    LinearMap.ker (wccChainMap 𝔽 G (allowedPathComplex G)) =
      LinearMap.range (omegaBoundary 𝔽 (allowedPathComplex G) 0) := by
  ext c; constructor
  · intro hc
    have hc' : (⟨c.1, by simp⟩ : omegaSubmodule 𝔽 (dFl G).toPathComplex 0) ∈
        LinearMap.range (omegaBoundary 𝔽 (dFl G).toPathComplex 0) :=
      ker_wccChainMap_dFl 𝔽 G ▸ hc
    rcases hc' with ⟨y, hy⟩
    exact ⟨⟨y.1, omegaSubmodule_one_dFl_eq_allowed 𝔽 hG ▸ y.2⟩,
      Subtype.ext (congrArg (Subtype.val : omegaSubmodule 𝔽 (dFl G).toPathComplex 0 → _) hy)⟩
  · rintro ⟨y, rfl⟩
    have hmem : omegaBoundary 𝔽 (dFl G).toPathComplex 0
        ⟨y.1, (omegaSubmodule_one_dFl_eq_allowed 𝔽 hG).symm ▸ y.2⟩ ∈
        LinearMap.ker (wccChainMap 𝔽 G (dFl G).toPathComplex) := by
      rw [ker_wccChainMap_dFl]; exact ⟨_, rfl⟩
    exact hmem

/-- Canonical linear equivalence `H_0(dFl G) ≃ₗ[𝔽] (G.WCC →₀ 𝔽)` for any digraph `G`. -/
noncomputable def dFlHomologyZeroLinearEquivWCC {V : Type u} (G : Digraph V) :
    ((omegaChainComplex 𝔽 (dFl G).toPathComplex).homology 0 : Type (max u v)) ≃ₗ[𝔽]
      (G.WCC →₀ 𝔽) :=
  (omegaHomologyZeroEquiv 𝔽 (dFl G).toPathComplex).trans <|
    (Submodule.quotEquivOfEq _ _ (ker_wccChainMap_dFl 𝔽 G).symm).trans <|
      LinearMap.quotKerEquivOfSurjective (wccChainMap 𝔽 G (dFl G).toPathComplex)
        (wccChainMap_surjective 𝔽 G (dFl G).toPathComplex)

/-- Canonical linear equivalence `H_0(𝒜(G)) ≃ₗ[𝔽] (G.WCC →₀ 𝔽)` on a loopless digraph `G`. -/
noncomputable def allowedHomologyZeroLinearEquivWCC {V : Type u} (G : Digraph V)
    (hG : G.IsLoopless) :
    ((omegaChainComplex 𝔽 (allowedPathComplex G)).homology 0 : Type (max u v)) ≃ₗ[𝔽]
      (G.WCC →₀ 𝔽) :=
  (omegaHomologyZeroEquiv 𝔽 (allowedPathComplex G)).trans <|
    (Submodule.quotEquivOfEq _ _ (ker_wccChainMap_allowed 𝔽 hG).symm).trans <|
      LinearMap.quotKerEquivOfSurjective (wccChainMap 𝔽 G (allowedPathComplex G))
        (wccChainMap_surjective 𝔽 G (allowedPathComplex G))

/-- Pushforward of weakly connected components along a weak digraph map `f : G₁ → G₂`. -/
@[expose] def mapWCC {V₁ : Type u} {V₂ : Type w} {G₁ : Digraph V₁} {G₂ : Digraph V₂} {f : V₁ → V₂}
    (hf : IsWeakDigraphMap G₁ G₂ f) : G₁.WCC → G₂.WCC :=
  SimpleGraph.ConnectedComponent.lift (fun v ↦ G₂.toWCC (f v)) fun _ _ p _ ↦ by
    clear ‹p.IsPath›
    induction p with
    | nil => rfl
    | @cons _ _ _ hadj _ ih =>
      refine Eq.trans ?_ ih
      rcases hadj with ⟨_, hdir | hdir⟩
      · exact (hf hdir).elim (congrArg G₂.toWCC) G₂.toWCC_eq_of_adj
      · exact (hf hdir).elim (fun h ↦ congrArg G₂.toWCC h.symm)
          fun h ↦ (G₂.toWCC_eq_of_adj h).symm

@[simp] lemma mapWCC_toWCC {V₁ : Type u} {V₂ : Type w} {G₁ : Digraph V₁} {G₂ : Digraph V₂}
    {f : V₁ → V₂} (hf : IsWeakDigraphMap G₁ G₂ f) (v : V₁) :
    mapWCC hf (G₁.toWCC v) = G₂.toWCC (f v) := rfl

/-- Naturality of `allowedHomologyZeroLinearEquivWCC` with respect to weak digraph maps. -/
theorem allowedHomologyZeroLinearEquivWCC_naturality {V₁ V₂ : Type u}
    {G₁ : Digraph V₁} {G₂ : Digraph V₂} (hG₁ : G₁.IsLoopless) (hG₂ : G₂.IsLoopless)
    {f : V₁ → V₂} (hf : IsWeakDigraphMap G₁ G₂ f)
    (z : (omegaChainComplex 𝔽 (allowedPathComplex G₁)).homology 0) :
    allowedHomologyZeroLinearEquivWCC 𝔽 G₂ hG₂
        (HomologicalComplex.homologyMap
          (omegaChainMap 𝔽 hf.isWeakPathMorphism_allowedPathComplex) 0 z) =
      Finsupp.lmapDomain 𝔽 𝔽 (mapWCC hf)
        (allowedHomologyZeroLinearEquivWCC 𝔽 G₁ hG₁ z) := by
  have hnat : omegaHomologyZeroEquiv 𝔽 (allowedPathComplex G₂)
        (HomologicalComplex.homologyMap
          (omegaChainMap 𝔽 hf.isWeakPathMorphism_allowedPathComplex) 0 z) =
      Submodule.mapQ _ _ (omegaComponentMap 𝔽 hf.isWeakPathMorphism_allowedPathComplex 0) (by
          rintro _ ⟨c, rfl⟩
          exact ⟨omegaComponentMap 𝔽 hf.isWeakPathMorphism_allowedPathComplex 1 c,
            LinearMap.congr_fun
              (omegaBoundary_comp_omegaComponentMap 𝔽 hf.isWeakPathMorphism_allowedPathComplex 0)
              c⟩)
        (omegaHomologyZeroEquiv 𝔽 (allowedPathComplex G₁) z) :=
    congr($(omegaHomologyZeroIso_naturality 𝔽 hf.isWeakPathMorphism_allowedPathComplex) z)
  simp only [allowedHomologyZeroLinearEquivWCC, LinearEquiv.trans_apply, hnat]
  generalize omegaHomologyZeroEquiv 𝔽 (allowedPathComplex G₁) z = q
  induction q using Quotient.inductionOn with
  | h c =>
    rcases c with ⟨x, _⟩
    change Finsupp.lmapDomain 𝔽 𝔽 (fun p : ElementaryPath V₂ 0 ↦ G₂.toWCC (p 0))
        (regPushforward 𝔽 f 0 x) =
      Finsupp.lmapDomain 𝔽 𝔽 (mapWCC hf)
        (Finsupp.lmapDomain 𝔽 𝔽 (fun p : ElementaryPath V₁ 0 ↦ G₁.toWCC (p 0)) x)
    induction x using Finsupp.induction_linear with
    | zero => simp
    | add _ _ hy hz => simp [map_add, hy, hz]
    | single p a =>
      have hreg : (p.map f).IsRegular :=
        (p.map f).eq_singleton ▸ ElementaryPath.isRegular_singleton _
      simp [hreg]

/-- Cardinal dimension formula `dim_𝔽 H_0(dFl G) = #WCC(G)`. -/
theorem rank_dFl_homology_zero {V : Type u} (G : Digraph V) :
    Module.rank 𝔽 ((omegaChainComplex 𝔽 (dFl G).toPathComplex).homology 0) =
      Cardinal.lift.{v} (Cardinal.mk G.WCC) := by
  rw [(dFlHomologyZeroLinearEquivWCC 𝔽 G).rank_eq, rank_finsupp_self]

/-- Finite-dimensional formula `finrank_𝔽 H_0(dFl G) = Fintype.card G.WCC`. -/
theorem finrank_dFl_homology_zero {V : Type u} (G : Digraph V) [Fintype G.WCC] :
    Module.finrank 𝔽 ((omegaChainComplex 𝔽 (dFl G).toPathComplex).homology 0) =
      Fintype.card G.WCC := by
  rw [(dFlHomologyZeroLinearEquivWCC 𝔽 G).finrank_eq, Module.finrank_finsupp_self]

/-- On an edgeless finite digraph `⊥ : Digraph V`, `finrank_𝔽 H_0(dFl ⊥) = Fintype.card V`. -/
theorem finrank_dFl_homology_zero_bot (V : Type u) [Fintype V] :
    Module.finrank 𝔽 ((omegaChainComplex 𝔽 (dFl (⊥ : Digraph V)).toPathComplex).homology 0) =
      Fintype.card V := by
  have heq : Function.Bijective (⊥ : Digraph V).toWCC := by
    refine ⟨fun u v huv ↦ ?_, (⊥ : Digraph V).toWCC_surjective⟩
    rw [Digraph.toWCC_eq_iff_reachable] at huv; obtain ⟨w⟩ := huv
    cases w with | nil => rfl | cons hadj _ => rcases hadj.2 with h | h <;> cases h
  let e := Equiv.ofBijective _ heq
  let : Fintype (⊥ : Digraph V).WCC := Fintype.ofEquiv V e
  rw [finrank_dFl_homology_zero 𝔽 (⊥ : Digraph V)]; exact Fintype.card_congr e.symm

end DegreeZeroWCC

end Papers.arxiv_2411_04572
