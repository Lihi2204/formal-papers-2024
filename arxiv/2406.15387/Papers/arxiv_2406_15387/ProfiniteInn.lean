module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Alexander W. Byard, Brian Cai, Nathan P.
   Jones, Lucy H. Vuong, David N. Yetter, "On Profinite Quandles", arXiv:2406.15387v2,
   https://arxiv.org/abs/2406.15387. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2406_15387.Basic
public import Papers.arxiv_2406_15387.InverseSystem
public import Papers.arxiv_2406_15387.Constructions
public import TauCeti.Topology.Algebra.Group.Profinite.Completion

/-!
# Profinite Inner Automorphism Groups and Continuous Actions

Formalization of the general theory of profinite inner automorphism groups and their continuous
right actions on profinite quandles from Byard, Cai, Jones, Vuong, and Yetter, *On Profinite
Quandles* (`arXiv:2406.15387v2`), proved under standard Lean axioms.

Given a surjective inverse system `D` of quandles, the right-acting inner automorphism group
functor induces an inverse system of groups `D.rightInnSystem hsurj` whose inverse limit
`ProfiniteInnDiagram D hsurj` models `\widehat{\mathrm{Inn}}_D(Q)`. When the projections from
`D.Limit` are surjective, `RightInn D.Limit` embeds into `ProfiniteInnDiagram D hsurj` as a dense
subgroup, and `ProfiniteInnDiagram D hsurj` acts continuously on the right of `D.Limit` by
topological quandle automorphisms. Passing to the diagram-independent profinite completion
`ProfiniteInn Q` of `RightInn Q`, every profinite quandle `Q` carries a unique continuous right
action `rProfiniteInnSmul` extending `rInnSmul`, and the union of `ProfiniteInn Q`-orbits of any
compact subset `C ⊆ Q` forms a closed profinite subquandle `profiniteInnOrbitSubquandle C`.

## Main declarations

- `RightInn.ext_rInnSmul`, `RightInn.closure_range_symmInn`, `RightInn.map`,
  `RightInn.rInnSmul_map`, `RightInn.map_symmInn`, `RightInn.surjective_map`,
  `RightInn.mulEquivCongr`: extensionality, symmetry generation, and covariant functoriality of
  `RightInn` along surjective rack homomorphisms and rack equivalences.
- `QuandleInverseSystem.rightInnSystem`, `QuandleInverseSystem.isSurjective_rightInnSystem`,
  `ProfiniteInnDiagram`, `isProfiniteGroup_profiniteInnDiagram`: diagram-dependent profinite inner
  automorphism group `\widehat{\mathrm{Inn}}_D(Q)` of a surjective quandle inverse system.
- `rightInnToDiagram`, `injective_rightInnToDiagram`, `denseRange_rightInnToDiagram`,
  `rightInnEquivRangeDiagram`, `rightInnToDiagramOfEquiv`: canonical injective homomorphism with
  dense range from `RightInn` into `ProfiniteInnDiagram`.
- `rDiagramInnSmul`, `continuous_rDiagramInnSmul`, `diagramInnTopQuandleEquiv`: continuous right
  action of `ProfiniteInnDiagram D hsurj` on `D.Limit` by topological quandle automorphisms.
- `ProfiniteInn`, `instIsProfiniteGroupProfiniteInn`, `toProfiniteInn`,
  `denseRange_toProfiniteInn`, `profiniteSymmInn`, `ProfiniteInn.map`,
  `ProfiniteInn.continuousMulEquivCongr`, `profiniteInnToDiagram`,
  `surjective_profiniteInnToDiagram`: diagram-independent profinite inner automorphism group
  `\widehat{\mathrm{Inn}(Q)}` and canonical continuous surjection onto `ProfiniteInnDiagram`.
- `rProfiniteInnSmul`, `continuous_rProfiniteInnSmul`, `rProfiniteInnSmul_toProfiniteInn`,
  `rProfiniteInnSmul_conj_profiniteSymmInn`, `existsUnique_continuous_profiniteInn_action`,
  `rProfiniteInnSmul_eq_of_diagram`, `profiniteInnTopQuandleEquiv`: canonical diagram-independent
  continuous right action of `ProfiniteInn Q` on any profinite quandle `Q`.
- `profiniteInnOrbitSubquandle`, `isClosed_profiniteInnOrbitSubquandle`,
  `isProfiniteQuandle_profiniteInnOrbitSubquandle`, `rightInnOrbitSubquandle`,
  `subquandleTopologicalClosure_rightInnOrbitSubquandle`: orbit-union subquandles under
  `ProfiniteInn Q` and `RightInn Q`, and profiniteness for compact generating sets `C`.
- `IsProfinitelyConnected`, `TopologicallyGenerates`: profinite algebraic connectedness (single
  orbit under `ProfiniteInn Q`) and topological generation of topological groups.

## Source correspondence

- `main.tex` (`arXiv:2406.15387v2`, Section 4, lines 1136--1155 and
  1181--1241, and Section 5 definitions on lines 1246--1255; Counterexample 4.3 on lines
  1156--1179 is formalized in `NonprofiniteInn.lean`):
  - Definition 4.1 (lines 1140--1142): `QuandleInverseSystem.rightInnSystem`,
    `ProfiniteInnDiagram`.
  - Proposition 4.2 (`\label{Inn_dense}`, lines 1146--1154): `rightInnToDiagram`,
    `injective_rightInnToDiagram`, `denseRange_rightInnToDiagram`, `rightInnEquivRangeDiagram`.
  - Proposition 4.4 (lines 1183--1191): `rDiagramInnSmul`, `continuous_rDiagramInnSmul`,
    `diagramInnTopQuandleEquiv`.
  - Proposition 4.5 (lines 1195--1228): `ProfiniteInn`, `profiniteInnToDiagram`,
    `rProfiniteInnSmul`, `continuous_rProfiniteInnSmul`,
    `existsUnique_continuous_profiniteInn_action`, `rProfiniteInnSmul_eq_of_diagram`.
  - Proposition 4.6 and closing remark (lines 1232--1240): `profiniteInnOrbitSubquandle`,
    `isProfiniteQuandle_profiniteInnOrbitSubquandle`, `rightInnOrbitSubquandle`.
  - Definitions 5.1--5.2 (`\label{pacq}`, lines 1246--1254): `IsProfinitelyConnected`,
    `TopologicallyGenerates`.
-/

@[expose] public section

open scoped Quandles Topology

namespace Papers.arxiv_2406_15387

universe u v w

/-! ### 1. Functoriality of `RightInn` Along Surjective Homomorphisms -/

section RightInnFunctoriality

/-- Right-action inverse cancellation `(x · g) · g⁻¹ = x` for `g : RightInn Q`. -/
@[grind =] theorem rInnSmul_inv_cancel {Q : Type*} [Rack Q] (x : Q) (g : RightInn Q) :
    rInnSmul (rInnSmul x g) g⁻¹ = x := by
  rw [← rInnSmul_mul, mul_inv_cancel, rInnSmul_one]

/-- Right-action inverse cancellation `(x · g⁻¹) · g = x` for `g : RightInn Q`. -/
@[grind =] theorem rInnSmul_inv_cancel' {Q : Type*} [Rack Q] (x : Q) (g : RightInn Q) :
    rInnSmul (rInnSmul x g⁻¹) g = x := by
  rw [← rInnSmul_mul, inv_mul_cancel, rInnSmul_one]

/-- Every element of `RightInn Q` preserves the right rack operation `rAct`. -/
@[grind =] theorem rInnSmul_rAct {Q : Type*} [Rack Q] (x y : Q) (g : RightInn Q) :
    rInnSmul (rAct x y) g = rAct (rInnSmul x g) (rInnSmul y g) :=
  g.1.unop.map_act y x

/-- Every element of `RightInn Q` preserves the inverse right rack operation `rInvAct`. -/
@[grind =] theorem rInnSmul_rInvAct {Q : Type*} [Rack Q] (x y : Q) (g : RightInn Q) :
    rInnSmul (rInvAct x y) g = rInvAct (rInnSmul x g) (rInnSmul y g) :=
  g.1.unop.map_invAct y x

/-- Right action of an inverse symmetry `(symmInn y)⁻¹` equals `rInvAct x y`. -/
@[grind =] theorem rInnSmul_symmInn_inv {Q : Type*} [Rack Q] (x y : Q) :
    rInnSmul x (symmInn y)⁻¹ = rInvAct x y := rfl

namespace RightInn

/-- Two inner automorphisms in `RightInn Q` are equal iff they act identically on all `x : Q`. -/
@[ext] theorem ext_rInnSmul {Q : Type*} [Rack Q] {g₁ g₂ : RightInn Q}
    (h : ∀ x : Q, rInnSmul x g₁ = rInnSmul x g₂) : g₁ = g₂ :=
  Subtype.ext (MulOpposite.unop_injective (ShelfEquiv.ext h))

/-- The group `RightInn Q` is generated by the symmetries `{symmInn y | y : Q}`. -/
theorem closure_range_symmInn (Q : Type*) [Rack Q] :
    Subgroup.closure (Set.range (symmInn : Q → RightInn Q)) = ⊤ := by
  rw [Subgroup.eq_top_iff']
  intro g
  have hg : g.1 ∈ Subgroup.closure (Set.range (symmAut : Q → RightAut Q)) := by
    rw [← rightInn_eq_closure_symmAut]; exact g.2
  have hmem : ∀ (u : RightAut Q)
      (hu : u ∈ Subgroup.closure (Set.range (symmAut : Q → RightAut Q))),
      (⟨u, by rwa [rightInn_eq_closure_symmAut]⟩ : RightInn Q) ∈
        Subgroup.closure (Set.range (symmInn : Q → RightInn Q)) := by
    intro u hu
    induction hu using Subgroup.closure_induction with
    | mem v hv => obtain ⟨y, rfl⟩ := hv; exact Subgroup.subset_closure ⟨y, rfl⟩
    | one => exact Subgroup.one_mem _
    | mul _ _ _ _ ih₁ ih₂ => exact Subgroup.mul_mem _ ih₁ ih₂
    | inv _ _ ih => exact Subgroup.inv_mem _ ih
  exact hmem g.1 hg

/-- Every rack homomorphism `φ : Q₁ →◃ Q₂` intertwines each `g : RightInn Q₁` with some
`g' : RightInn Q₂` under `rInnSmul`. -/
theorem exists_map {Q₁ Q₂ : Type*} [Rack Q₁] [Rack Q₂]
    (φ : Q₁ →◃ Q₂) (g : RightInn Q₁) :
    ∃ g' : RightInn Q₂, ∀ x : Q₁, rInnSmul (φ x) g' = φ (rInnSmul x g) := by
  obtain ⟨u, hu, hφu⟩ := Rack.exists_innerAutSubgroup_map φ g.2
  exact ⟨⟨MulOpposite.op u, hu⟩, fun x ↦ (hφu x).symm⟩

/-- Functorial group homomorphism `RightInn Q₁ →* RightInn Q₂` induced by a surjective rack
homomorphism `φ : Q₁ →◃ Q₂`. -/
noncomputable def map {Q₁ Q₂ : Type*} [Rack Q₁] [Rack Q₂]
    (φ : Q₁ →◃ Q₂) (hφ : Function.Surjective φ) : RightInn Q₁ →* RightInn Q₂ where
  toFun g := (exists_map φ g).choose
  map_one' := by
    refine ext_rInnSmul fun y ↦ ?_
    obtain ⟨x, rfl⟩ := hφ y
    rw [(exists_map φ 1).choose_spec x, rInnSmul_one, rInnSmul_one]
  map_mul' := by
    intro g₁ g₂
    refine ext_rInnSmul fun y ↦ ?_
    obtain ⟨x, rfl⟩ := hφ y
    rw [rInnSmul_mul, (exists_map φ (g₁ * g₂)).choose_spec x, rInnSmul_mul,
      ← (exists_map φ g₂).choose_spec (rInnSmul x g₁),
      ← (exists_map φ g₁).choose_spec x]

/-- Equivariance of `RightInn.map φ hφ` with respect to `rInnSmul`. -/
@[simp high, grind =] theorem rInnSmul_map {Q₁ Q₂ : Type*} [Rack Q₁] [Rack Q₂]
    (φ : Q₁ →◃ Q₂) (hφ : Function.Surjective φ) (x : Q₁) (g : RightInn Q₁) :
    rInnSmul (φ x) (map φ hφ g) = φ (rInnSmul x g) :=
  (exists_map φ g).choose_spec x

/-- Equivariance of `RightInn.map φ hφ` expressed via `rAutSmul` on the underlying automorphism. -/
@[simp, grind =] theorem rAutSmul_coe_map {Q₁ Q₂ : Type*} [Rack Q₁] [Rack Q₂]
    (φ : Q₁ →◃ Q₂) (hφ : Function.Surjective φ) (x : Q₁) (g : RightInn Q₁) :
    rAutSmul (φ x) (map φ hφ g).1 = φ (rAutSmul x g.1) :=
  (exists_map φ g).choose_spec x

/-- Uniqueness of `RightInn.map φ hφ` as the homomorphism intertwining `rInnSmul` along `φ`. -/
theorem map_unique {Q₁ Q₂ : Type*} [Rack Q₁] [Rack Q₂]
    (φ : Q₁ →◃ Q₂) (hφ : Function.Surjective φ) {ψ : RightInn Q₁ →* RightInn Q₂}
    (hψ : ∀ (x : Q₁) (g : RightInn Q₁), rInnSmul (φ x) (ψ g) = φ (rInnSmul x g)) :
    ψ = map φ hφ := by
  ext g y
  obtain ⟨x, rfl⟩ := hφ y
  rw [hψ x g, rInnSmul_map]

/-- `RightInn.map φ hφ` sends the symmetry `symmInn x` to `symmInn (φ x)`. -/
@[simp, grind =] theorem map_symmInn {Q₁ Q₂ : Type*} [Rack Q₁] [Rack Q₂]
    (φ : Q₁ →◃ Q₂) (hφ : Function.Surjective φ) (x : Q₁) :
    map φ hφ (symmInn x) = symmInn (φ x) :=
  ext_rInnSmul fun y ↦ by
    obtain ⟨z, rfl⟩ := hφ y
    rw [rInnSmul_map, rInnSmul_symmInn, rInnSmul_symmInn, map_rAct]

/-- For a surjective rack homomorphism `φ`, `RightInn.map φ hφ` is surjective. -/
theorem surjective_map {Q₁ Q₂ : Type*} [Rack Q₁] [Rack Q₂]
    (φ : Q₁ →◃ Q₂) (hφ : Function.Surjective φ) :
    Function.Surjective (map φ hφ) := by
  rw [← MonoidHom.range_eq_top, eq_top_iff, ← closure_range_symmInn Q₂, Subgroup.closure_le]
  rintro _ ⟨y, rfl⟩
  obtain ⟨x, rfl⟩ := hφ y
  exact ⟨symmInn x, map_symmInn φ hφ x⟩

/-- Functorial identity law `RightInn.map (ShelfHom.id Q) h = MonoidHom.id (RightInn Q)`. -/
@[simp, grind =] theorem map_id (Q : Type*) [Rack Q]
    (h : Function.Surjective (ShelfHom.id Q)) :
    map (ShelfHom.id Q) h = MonoidHom.id (RightInn Q) :=
  MonoidHom.ext fun g ↦ ext_rInnSmul fun x ↦ rInnSmul_map (ShelfHom.id Q) h x g

/-- Pointwise evaluation of `RightInn.map (ShelfHom.id Q) h`. -/
theorem map_id_apply {Q : Type*} [Rack Q] (h : Function.Surjective (ShelfHom.id Q))
    (g : RightInn Q) : map (ShelfHom.id Q) h g = g := by
  rw [map_id Q h, MonoidHom.id_apply]

/-- Covariant composition law for `RightInn.map` along composable surjective rack homomorphisms. -/
theorem map_comp {Q₁ Q₂ Q₃ : Type*} [Rack Q₁] [Rack Q₂] [Rack Q₃]
    (ψ : Q₂ →◃ Q₃) (hψ : Function.Surjective ψ)
    (φ : Q₁ →◃ Q₂) (hφ : Function.Surjective φ)
    (hψφ : Function.Surjective (ψ.comp φ)) :
    (map ψ hψ).comp (map φ hφ) = map (ψ.comp φ) hψφ :=
  MonoidHom.ext fun g ↦ ext_rInnSmul fun z ↦ by
    obtain ⟨x, rfl⟩ := hψφ z
    change rInnSmul (ψ (φ x)) (map ψ hψ (map φ hφ g)) =
      rInnSmul ((ψ.comp φ) x) (map (ψ.comp φ) hψφ g)
    rw [rInnSmul_map, rInnSmul_map, rInnSmul_map, ShelfHom.comp_apply]

/-- Pointwise covariant composition law for `RightInn.map`. -/
theorem map_comp_apply {Q₁ Q₂ Q₃ : Type*} [Rack Q₁] [Rack Q₂] [Rack Q₃]
    (ψ : Q₂ →◃ Q₃) (hψ : Function.Surjective ψ)
    (φ : Q₁ →◃ Q₂) (hφ : Function.Surjective φ)
    (hψφ : Function.Surjective (ψ.comp φ)) (g : RightInn Q₁) :
    map ψ hψ (map φ hφ g) = map (ψ.comp φ) hψφ g :=
  DFunLike.congr_fun (map_comp ψ hψ φ hφ hψφ) g

/-- Group isomorphism `RightInn Q₁ ≃* RightInn Q₂` induced by a rack equivalence `e : Q₁ ≃◃ Q₂`. -/
noncomputable def mulEquivCongr {Q₁ Q₂ : Type*} [Rack Q₁] [Rack Q₂] (e : Q₁ ≃◃ Q₂) :
    RightInn Q₁ ≃* RightInn Q₂ where
  toFun := map e.toShelfHom e.surjective
  invFun := map e.symm.toShelfHom e.symm.surjective
  left_inv := by
    intro g; refine ext_rInnSmul fun x ↦ ?_
    have h₁ := rInnSmul_map e.symm.toShelfHom e.symm.surjective (e x)
      (map e.toShelfHom e.surjective g)
    have h₂ := rInnSmul_map e.toShelfHom e.surjective x g
    change rInnSmul (e.symm (e x)) _ = e.symm (rInnSmul (e x) _) at h₁
    change rInnSmul (e x) _ = e (rInnSmul x g) at h₂
    rw [e.symm_apply_apply] at h₁
    rw [h₁, h₂, e.symm_apply_apply]
  right_inv := by
    intro g; refine ext_rInnSmul fun y ↦ ?_
    have h₁ := rInnSmul_map e.toShelfHom e.surjective (e.symm y)
      (map e.symm.toShelfHom e.symm.surjective g)
    have h₂ := rInnSmul_map e.symm.toShelfHom e.symm.surjective y g
    change rInnSmul (e (e.symm y)) _ = e (rInnSmul (e.symm y) _) at h₁
    change rInnSmul (e.symm y) _ = e.symm (rInnSmul y g) at h₂
    rw [e.apply_symm_apply] at h₁
    rw [h₁, h₂, e.apply_symm_apply]
  map_mul' := by exact (map e.toShelfHom e.surjective).map_mul

/-- Underlying monoid homomorphism of `RightInn.mulEquivCongr e`. -/
theorem mulEquivCongr_toMonoidHom {Q₁ Q₂ : Type*} [Rack Q₁] [Rack Q₂] (e : Q₁ ≃◃ Q₂) :
    (mulEquivCongr e : RightInn Q₁ →* RightInn Q₂) = map e.toShelfHom e.surjective := rfl

/-- Evaluation of `RightInn.mulEquivCongr e` in terms of `RightInn.map`. -/
theorem mulEquivCongr_apply {Q₁ Q₂ : Type*} [Rack Q₁] [Rack Q₂] (e : Q₁ ≃◃ Q₂)
    (g : RightInn Q₁) : mulEquivCongr e g = map e.toShelfHom e.surjective g := rfl

/-- Symmetry of `RightInn.mulEquivCongr` commutes with `.symm`. -/
@[simp, grind =] theorem mulEquivCongr_symm {Q₁ Q₂ : Type*} [Rack Q₁] [Rack Q₂] (e : Q₁ ≃◃ Q₂) :
    (mulEquivCongr e).symm = mulEquivCongr e.symm := rfl

/-- Equivariance of `RightInn.mulEquivCongr e` with respect to `rInnSmul`. -/
@[simp high, grind =] theorem rInnSmul_mulEquivCongr {Q₁ Q₂ : Type*} [Rack Q₁] [Rack Q₂]
    (e : Q₁ ≃◃ Q₂) (x : Q₁) (g : RightInn Q₁) :
    rInnSmul (e x) (mulEquivCongr e g) = e (rInnSmul x g) :=
  rInnSmul_map e.toShelfHom e.surjective x g

/-- Equivariance of `RightInn.mulEquivCongr e` expressed via `rAutSmul`. -/
@[simp, grind =] theorem rAutSmul_coe_mulEquivCongr {Q₁ Q₂ : Type*} [Rack Q₁] [Rack Q₂]
    (e : Q₁ ≃◃ Q₂) (x : Q₁) (g : RightInn Q₁) :
    rAutSmul (e x) (mulEquivCongr e g).1 = e (rAutSmul x g.1) :=
  rAutSmul_coe_map e.toShelfHom e.surjective x g

/-- Action formula `rInnSmul y (mulEquivCongr e g) = e (rInnSmul (e.symm y) g)` on any `y : Q₂`. -/
theorem rInnSmul_mulEquivCongr_apply {Q₁ Q₂ : Type*} [Rack Q₁] [Rack Q₂]
    (e : Q₁ ≃◃ Q₂) (y : Q₂) (g : RightInn Q₁) :
    rInnSmul y (mulEquivCongr e g) = e (rInnSmul (e.symm y) g) := by
  have h := rInnSmul_mulEquivCongr e (e.symm y) g
  rwa [e.apply_symm_apply] at h

/-- `RightInn.mulEquivCongr e` sends `symmInn x` to `symmInn (e x)`. -/
@[simp, grind =] theorem mulEquivCongr_symmInn {Q₁ Q₂ : Type*} [Rack Q₁] [Rack Q₂]
    (e : Q₁ ≃◃ Q₂) (x : Q₁) :
    mulEquivCongr e (symmInn x) = symmInn (e x) :=
  map_symmInn e.toShelfHom e.surjective x

end RightInn
end RightInnFunctoriality

/-! ### 2. Diagram-Dependent Profinite Inner Automorphism Group `ProfiniteInnDiagram` -/

section DiagramSystem

namespace QuandleInverseSystem
variable {Λ : Type u} [PartialOrder Λ]

/-- Inverse system of inner automorphism groups `RightInn (D.obj α)` associated to a surjective
quandle inverse system `D`. -/
noncomputable def rightInnSystem (D : QuandleInverseSystem.{u, v} Λ) (hsurj : D.IsSurjective) :
    GroupInverseSystem.{u, v} Λ where
  obj α := RightInn (D.obj α)
  map {_ _} h := RightInn.map (D.map h) (D.isSurjective_iff.mp hsurj h)
  map_refl := by
    intro α
    refine MonoidHom.ext fun g ↦ RightInn.ext_rInnSmul fun x ↦ ?_
    have h₁ := RightInn.rInnSmul_map (D.map (le_refl α))
      (D.isSurjective_iff.mp hsurj (le_refl α)) x g
    rw [D.map_refl_apply, D.map_refl_apply] at h₁
    exact h₁
  map_trans := by
    intro _ _ _ hαβ hβδ
    refine MonoidHom.ext fun g ↦ RightInn.ext_rInnSmul fun x ↦ ?_
    obtain ⟨z, rfl⟩ := D.isSurjective_iff.mp hsurj (hαβ.trans hβδ) x
    change rInnSmul (D.map (hαβ.trans hβδ) z)
        (RightInn.map (D.map hαβ) (D.isSurjective_iff.mp hsurj hαβ)
          (RightInn.map (D.map hβδ) (D.isSurjective_iff.mp hsurj hβδ) g)) =
      rInnSmul (D.map (hαβ.trans hβδ) z)
        (RightInn.map (D.map (hαβ.trans hβδ))
          (D.isSurjective_iff.mp hsurj (hαβ.trans hβδ)) g)
    rw [RightInn.rInnSmul_map, ← D.map_trans_apply hαβ hβδ z,
      RightInn.rInnSmul_map, RightInn.rInnSmul_map, D.map_trans_apply hαβ hβδ]

/-- Component group of `D.rightInnSystem hsurj` at `α : Λ` is `RightInn (D.obj α)`. -/
theorem rightInnSystem_obj (D : QuandleInverseSystem.{u, v} Λ) (hsurj : D.IsSurjective)
    (α : Λ) : (D.rightInnSystem hsurj).obj α = RightInn (D.obj α) := rfl

/-- Transition homomorphism of `D.rightInnSystem hsurj` along `h : α ≤ β`. -/
@[simp] theorem rightInnSystem_map (D : QuandleInverseSystem.{u, v} Λ) (hsurj : D.IsSurjective)
    {α β : Λ} (h : α ≤ β) :
    (D.rightInnSystem hsurj).map h =
      RightInn.map (D.map h) (D.isSurjective_iff.mp hsurj h) := rfl

/-- Every transition homomorphism in `D.rightInnSystem hsurj` is surjective. -/
theorem isSurjective_rightInnSystem (D : QuandleInverseSystem.{u, v} Λ) (hsurj : D.IsSurjective) :
    (D.rightInnSystem hsurj).IsSurjective :=
  fun _ _ h ↦ RightInn.surjective_map (D.map h) (D.isSurjective_iff.mp hsurj h)

/-- When every component quandle `D.obj α` is finite, every component group of
`D.rightInnSystem hsurj` is finite. -/
instance instFiniteRightInnSystemObj (D : QuandleInverseSystem.{u, v} Λ) (hsurj : D.IsSurjective)
    [∀ α, Finite (D.obj α)] (α : Λ) : Finite ((D.rightInnSystem hsurj).obj α) :=
  inferInstanceAs (Finite (RightInn (D.obj α)))

end QuandleInverseSystem

/-- Diagram-dependent profinite inner automorphism group `\widehat{\mathrm{Inn}}_D(Q)`, defined as
the inverse limit `(D.rightInnSystem hsurj).Limit` of the component inner automorphism groups. -/
noncomputable abbrev ProfiniteInnDiagram {Λ : Type u} [PartialOrder Λ]
    (D : QuandleInverseSystem.{u, v} Λ) (hsurj : D.IsSurjective) : Type (max u v) :=
  (D.rightInnSystem hsurj).Limit

/-- Over a nonempty directed poset of finite quandles, `ProfiniteInnDiagram D hsurj` is a profinite
group. -/
theorem isProfiniteGroup_profiniteInnDiagram {Λ : Type u} [PartialOrder Λ]
    [IsDirected Λ (· ≤ ·)] [Nonempty Λ] (D : QuandleInverseSystem.{u, u} Λ)
    [∀ α, Finite (D.obj α)] (hsurj : D.IsSurjective) :
    IsProfiniteGroup (ProfiniteInnDiagram D hsurj) :=
  inferInstance

end DiagramSystem

/-! ### 3. Injective Dense-Range Embedding into `ProfiniteInnDiagram` -/

section EmbeddingAndDensity

private theorem rightInnToDiagram_compat {Λ : Type u} [PartialOrder Λ]
    (D : QuandleInverseSystem.{u, v} Λ) (hsurj : D.IsSurjective)
    (hproj : ∀ α : Λ, Function.Surjective (D.proj α))
    ⦃α β : Λ⦄ (h : α ≤ β) :
    ((D.rightInnSystem hsurj).map h).comp (RightInn.map (D.proj β) (hproj β)) =
      RightInn.map (D.proj α) (hproj α) := by
  refine MonoidHom.ext fun g ↦ RightInn.ext_rInnSmul fun y ↦ ?_
  obtain ⟨q, rfl⟩ := hproj α y
  change rInnSmul (D.proj α q)
      (RightInn.map (D.map h) (D.isSurjective_iff.mp hsurj h)
        (RightInn.map (D.proj β) (hproj β) g)) =
    rInnSmul (D.proj α q) (RightInn.map (D.proj α) (hproj α) g)
  rw [RightInn.rInnSmul_map, ← D.map_proj h q, RightInn.rInnSmul_map,
    RightInn.rInnSmul_map, D.map_proj h]

/-- Canonical group homomorphism `RightInn D.Limit →* ProfiniteInnDiagram D hsurj` induced by the
surjective projections `D.proj α : D.Limit →◃ D.obj α`. -/
noncomputable def rightInnToDiagram {Λ : Type u} [PartialOrder Λ]
    (D : QuandleInverseSystem.{u, v} Λ) (hsurj : D.IsSurjective)
    (hproj : ∀ α : Λ, Function.Surjective (D.proj α)) :
    RightInn D.Limit →* ProfiniteInnDiagram D hsurj :=
  (D.rightInnSystem hsurj).liftHom (fun α ↦ RightInn.map (D.proj α) (hproj α))
    (by exact rightInnToDiagram_compat D hsurj hproj)

/-- Specialization of `rightInnToDiagram` to a surjective inverse system of finite quandles over a
directed poset, discharging projection surjectivity automatically via `D.surjective_proj hsurj`. -/
noncomputable abbrev rightInnToDiagramOfFinite {Λ : Type u} [PartialOrder Λ]
    [IsDirected Λ (· ≤ ·)] (D : QuandleInverseSystem.{u, v} Λ)
    [∀ α, Finite (D.obj α)] (hsurj : D.IsSurjective) :
    RightInn D.Limit →* ProfiniteInnDiagram D hsurj :=
  rightInnToDiagram D hsurj (D.surjective_proj hsurj)

/-- Coordinate evaluation of `rightInnToDiagram D hsurj hproj g` at `α : Λ`. -/
@[simp, grind =] theorem rightInnToDiagram_apply {Λ : Type u} [PartialOrder Λ]
    (D : QuandleInverseSystem.{u, v} Λ) (hsurj : D.IsSurjective)
    (hproj : ∀ α : Λ, Function.Surjective (D.proj α)) (g : RightInn D.Limit) (α : Λ) :
    rightInnToDiagram D hsurj hproj g α = RightInn.map (D.proj α) (hproj α) g := rfl

/-- Projection of `rightInnToDiagram D hsurj hproj g` onto component `α : Λ`. -/
@[simp, grind =] theorem proj_rightInnToDiagram {Λ : Type u} [PartialOrder Λ]
    (D : QuandleInverseSystem.{u, v} Λ) (hsurj : D.IsSurjective)
    (hproj : ∀ α : Λ, Function.Surjective (D.proj α)) (α : Λ) (g : RightInn D.Limit) :
    (D.rightInnSystem hsurj).proj α (rightInnToDiagram D hsurj hproj g) =
      RightInn.map (D.proj α) (hproj α) g := rfl

/-- `rightInnToDiagram` maps a symmetry `symmInn q` to the thread `α ↦ symmInn (q α)`. -/
@[grind =] theorem rightInnToDiagram_symmInn {Λ : Type u} [PartialOrder Λ]
    (D : QuandleInverseSystem.{u, v} Λ) (hsurj : D.IsSurjective)
    (hproj : ∀ α : Λ, Function.Surjective (D.proj α)) (q : D.Limit) (α : Λ) :
    rightInnToDiagram D hsurj hproj (symmInn q) α = symmInn (q α) :=
  RightInn.map_symmInn (D.proj α) (hproj α) q

/-- The canonical homomorphism `rightInnToDiagram D hsurj hproj` is injective. -/
theorem injective_rightInnToDiagram {Λ : Type u} [PartialOrder Λ]
    (D : QuandleInverseSystem.{u, v} Λ) (hsurj : D.IsSurjective)
    (hproj : ∀ α : Λ, Function.Surjective (D.proj α)) :
    Function.Injective (rightInnToDiagram D hsurj hproj) := by
  intro g₁ g₂ h
  refine RightInn.ext_rInnSmul fun q ↦ D.eq_of_proj_eq fun α ↦ ?_
  have hα : RightInn.map (D.proj α) (hproj α) g₁ = RightInn.map (D.proj α) (hproj α) g₂ :=
    congrArg (fun x : ProfiniteInnDiagram D hsurj ↦ x α) h
  rw [← RightInn.rInnSmul_map (D.proj α) (hproj α) q g₁, hα,
    RightInn.rInnSmul_map (D.proj α) (hproj α) q g₂]

/-- Over a nonempty directed poset, `rightInnToDiagram D hsurj hproj` has dense range in
`ProfiniteInnDiagram D hsurj`. -/
theorem denseRange_rightInnToDiagram {Λ : Type u} [PartialOrder Λ]
    [IsDirected Λ (· ≤ ·)] [Nonempty Λ]
    (D : QuandleInverseSystem.{u, v} Λ) (hsurj : D.IsSurjective)
    (hproj : ∀ α : Λ, Function.Surjective (D.proj α)) :
    DenseRange (rightInnToDiagram D hsurj hproj) := by
  rw [DenseRange, dense_iff_inter_open]
  intro U hU ⟨x, hxU⟩
  obtain ⟨_, ⟨α, y, rfl⟩, _, hBU⟩ :=
    (D.rightInnSystem hsurj).isTopologicalBasis_slimBasis.mem_nhds_iff.mp (hU.mem_nhds hxU)
  obtain ⟨g, hg⟩ := RightInn.surjective_map (D.proj α) (hproj α) y
  exact ⟨rightInnToDiagram D hsurj hproj g, hBU hg, ⟨g, rfl⟩⟩

/-- Bundled group isomorphism between `RightInn D.Limit` and its image subgroup in
`ProfiniteInnDiagram D hsurj`. -/
noncomputable def rightInnEquivRangeDiagram {Λ : Type u} [PartialOrder Λ]
    (D : QuandleInverseSystem.{u, v} Λ) (hsurj : D.IsSurjective)
    (hproj : ∀ α : Λ, Function.Surjective (D.proj α)) :
    RightInn D.Limit ≃* (rightInnToDiagram D hsurj hproj).range :=
  MonoidHom.ofInjective (injective_rightInnToDiagram D hsurj hproj)

/-- Evaluation of `(rightInnEquivRangeDiagram D hsurj hproj g).1`. -/
@[simp, grind =] theorem coe_rightInnEquivRangeDiagram {Λ : Type u} [PartialOrder Λ]
    (D : QuandleInverseSystem.{u, v} Λ) (hsurj : D.IsSurjective)
    (hproj : ∀ α : Λ, Function.Surjective (D.proj α)) (g : RightInn D.Limit) :
    (rightInnEquivRangeDiagram D hsurj hproj g : ProfiniteInnDiagram D hsurj) =
      rightInnToDiagram D hsurj hproj g := rfl

/-- Density of the image subgroup `(rightInnToDiagram D hsurj hproj).range` in
`ProfiniteInnDiagram D hsurj`. -/
theorem dense_range_rightInnToDiagram {Λ : Type u} [PartialOrder Λ]
    [IsDirected Λ (· ≤ ·)] [Nonempty Λ]
    (D : QuandleInverseSystem.{u, v} Λ) (hsurj : D.IsSurjective)
    (hproj : ∀ α : Λ, Function.Surjective (D.proj α)) :
    Dense ((rightInnToDiagram D hsurj hproj).range : Set (ProfiniteInnDiagram D hsurj)) :=
  denseRange_rightInnToDiagram D hsurj hproj

/-- Canonical group homomorphism `RightInn Q →* ProfiniteInnDiagram D hsurj` induced by a rack
equivalence `e : Q ≃◃ D.Limit`. -/
noncomputable def rightInnToDiagramOfEquiv {Q : Type w} [Quandle Q] {Λ : Type u} [PartialOrder Λ]
    (D : QuandleInverseSystem.{u, v} Λ) (hsurj : D.IsSurjective)
    (hproj : ∀ α : Λ, Function.Surjective (D.proj α)) (e : Q ≃◃ D.Limit) :
    RightInn Q →* ProfiniteInnDiagram D hsurj :=
  (rightInnToDiagram D hsurj hproj).comp (RightInn.mulEquivCongr e).toMonoidHom

/-- Coordinate evaluation of `rightInnToDiagramOfEquiv D hsurj hproj e`. -/
@[simp, grind =] theorem rightInnToDiagramOfEquiv_apply {Q : Type w} [Quandle Q]
    {Λ : Type u} [PartialOrder Λ] (D : QuandleInverseSystem.{u, v} Λ) (hsurj : D.IsSurjective)
    (hproj : ∀ α : Λ, Function.Surjective (D.proj α)) (e : Q ≃◃ D.Limit)
    (g : RightInn Q) (α : Λ) :
    rightInnToDiagramOfEquiv D hsurj hproj e g α =
      RightInn.map (D.proj α) (hproj α) (RightInn.mulEquivCongr e g) := rfl

/-- Injectivity of `rightInnToDiagramOfEquiv D hsurj hproj e`. -/
theorem injective_rightInnToDiagramOfEquiv {Q : Type w} [Quandle Q] {Λ : Type u} [PartialOrder Λ]
    (D : QuandleInverseSystem.{u, v} Λ) (hsurj : D.IsSurjective)
    (hproj : ∀ α : Λ, Function.Surjective (D.proj α)) (e : Q ≃◃ D.Limit) :
    Function.Injective (rightInnToDiagramOfEquiv D hsurj hproj e) :=
  (injective_rightInnToDiagram D hsurj hproj).comp (RightInn.mulEquivCongr e).injective

private theorem denseRange_comp_surjective {α β γ : Type*} [TopologicalSpace γ]
    {f : β → γ} {g : α → β} (hf : DenseRange f) (hg : Function.Surjective g) :
    DenseRange (f ∘ g) := by
  simpa only [DenseRange, Set.range_comp f g, hg.range_eq, Set.image_univ] using hf

/-- Dense range of `rightInnToDiagramOfEquiv D hsurj hproj e` over a nonempty directed poset. -/
theorem denseRange_rightInnToDiagramOfEquiv {Q : Type w} [Quandle Q] {Λ : Type u} [PartialOrder Λ]
    [IsDirected Λ (· ≤ ·)] [Nonempty Λ]
    (D : QuandleInverseSystem.{u, v} Λ) (hsurj : D.IsSurjective)
    (hproj : ∀ α : Λ, Function.Surjective (D.proj α)) (e : Q ≃◃ D.Limit) :
    DenseRange (rightInnToDiagramOfEquiv D hsurj hproj e) := by
  change DenseRange (⇑(rightInnToDiagram D hsurj hproj) ∘ ⇑(RightInn.mulEquivCongr e))
  exact denseRange_comp_surjective (denseRange_rightInnToDiagram D hsurj hproj)
    (RightInn.mulEquivCongr e).surjective

end EmbeddingAndDensity

/-! ### 4. Continuous Right Action of `ProfiniteInnDiagram` on `D.Limit` -/

section DiagramAction

/-- Coordinatewise right action of `ProfiniteInnDiagram D hsurj` on `D.Limit`. -/
noncomputable def rDiagramInnSmul {Λ : Type u} [PartialOrder Λ]
    {D : QuandleInverseSystem.{u, v} Λ} {hsurj : D.IsSurjective}
    (q : D.Limit) (g : ProfiniteInnDiagram D hsurj) : D.Limit :=
  ⟨fun α ↦ rInnSmul (q α) (g α), by
    intro α β h
    dsimp only
    have hq : q α = D.map h (q β) := D.prop q h
    have hg : g α = RightInn.map (D.map h) (D.isSurjective_iff.mp hsurj h) (g β) :=
      (D.rightInnSystem hsurj).prop g h
    rw [hq, hg]
    exact RightInn.rInnSmul_map (D.map h) (D.isSurjective_iff.mp hsurj h) (q β) (g β)⟩

/-- Coordinate evaluation of `rDiagramInnSmul q g` at `α : Λ`. -/
@[simp, grind =] theorem rDiagramInnSmul_apply {Λ : Type u} [PartialOrder Λ]
    {D : QuandleInverseSystem.{u, v} Λ} {hsurj : D.IsSurjective}
    (q : D.Limit) (g : ProfiniteInnDiagram D hsurj) (α : Λ) :
    rDiagramInnSmul q g α = rInnSmul (q α) (g α) := rfl

/-- Right-action identity law `rDiagramInnSmul q 1 = q`. -/
@[simp, grind =] theorem rDiagramInnSmul_one {Λ : Type u} [PartialOrder Λ]
    {D : QuandleInverseSystem.{u, v} Λ} {hsurj : D.IsSurjective} (q : D.Limit) :
    rDiagramInnSmul q (1 : ProfiniteInnDiagram D hsurj) = q :=
  QuandleInverseSystem.Limit.ext fun _ ↦ rfl

/-- Right-action multiplication law `rDiagramInnSmul q (g₁ * g₂) = (q · g₁) · g₂`. -/
@[simp, grind =] theorem rDiagramInnSmul_mul {Λ : Type u} [PartialOrder Λ]
    {D : QuandleInverseSystem.{u, v} Λ} {hsurj : D.IsSurjective}
    (q : D.Limit) (g₁ g₂ : ProfiniteInnDiagram D hsurj) :
    rDiagramInnSmul q (g₁ * g₂) = rDiagramInnSmul (rDiagramInnSmul q g₁) g₂ :=
  QuandleInverseSystem.Limit.ext fun _ ↦ rfl

/-- Right-action inverse cancellation `(q · g) · g⁻¹ = q` for `rDiagramInnSmul`. -/
@[simp, grind =] theorem rDiagramInnSmul_inv_cancel {Λ : Type u} [PartialOrder Λ]
    {D : QuandleInverseSystem.{u, v} Λ} {hsurj : D.IsSurjective}
    (q : D.Limit) (g : ProfiniteInnDiagram D hsurj) :
    rDiagramInnSmul (rDiagramInnSmul q g) g⁻¹ = q := by
  rw [← rDiagramInnSmul_mul, mul_inv_cancel, rDiagramInnSmul_one]

/-- Right-action inverse cancellation `(q · g⁻¹) · g = q` for `rDiagramInnSmul`. -/
@[simp, grind =] theorem rDiagramInnSmul_inv_cancel' {Λ : Type u} [PartialOrder Λ]
    {D : QuandleInverseSystem.{u, v} Λ} {hsurj : D.IsSurjective}
    (q : D.Limit) (g : ProfiniteInnDiagram D hsurj) :
    rDiagramInnSmul (rDiagramInnSmul q g⁻¹) g = q := by
  rw [← rDiagramInnSmul_mul, inv_mul_cancel, rDiagramInnSmul_one]

/-- Every element of `ProfiniteInnDiagram D hsurj` acts on `D.Limit` by preserving `rAct`. -/
@[simp, grind =] theorem rDiagramInnSmul_rAct {Λ : Type u} [PartialOrder Λ]
    {D : QuandleInverseSystem.{u, v} Λ} {hsurj : D.IsSurjective}
    (q₁ q₂ : D.Limit) (g : ProfiniteInnDiagram D hsurj) :
    rDiagramInnSmul (rAct q₁ q₂) g = rAct (rDiagramInnSmul q₁ g) (rDiagramInnSmul q₂ g) :=
  QuandleInverseSystem.Limit.ext fun α ↦ rInnSmul_rAct (q₁ α) (q₂ α) (g α)

/-- Every element of `ProfiniteInnDiagram D hsurj` acts on `D.Limit` by preserving `rInvAct`. -/
@[simp, grind =] theorem rDiagramInnSmul_rInvAct {Λ : Type u} [PartialOrder Λ]
    {D : QuandleInverseSystem.{u, v} Λ} {hsurj : D.IsSurjective}
    (q₁ q₂ : D.Limit) (g : ProfiniteInnDiagram D hsurj) :
    rDiagramInnSmul (rInvAct q₁ q₂) g = rInvAct (rDiagramInnSmul q₁ g) (rDiagramInnSmul q₂ g) :=
  QuandleInverseSystem.Limit.ext fun α ↦ rInnSmul_rInvAct (q₁ α) (q₂ α) (g α)

/-- Compatibility of `rDiagramInnSmul` with `rightInnToDiagram`: embedded inner automorphisms act
by `rInnSmul`. -/
@[simp, grind =] theorem rDiagramInnSmul_rightInnToDiagram {Λ : Type u} [PartialOrder Λ]
    {D : QuandleInverseSystem.{u, v} Λ} {hsurj : D.IsSurjective}
    (hproj : ∀ α : Λ, Function.Surjective (D.proj α))
    (q : D.Limit) (g : RightInn D.Limit) :
    rDiagramInnSmul q (rightInnToDiagram D hsurj hproj g) = rInnSmul q g :=
  QuandleInverseSystem.Limit.ext fun α ↦ RightInn.rInnSmul_map (D.proj α) (hproj α) q g

/-- Joint continuity of the right action `D.Limit × ProfiniteInnDiagram D hsurj → D.Limit`. -/
theorem continuous_rDiagramInnSmul {Λ : Type u} [PartialOrder Λ]
    {D : QuandleInverseSystem.{u, v} Λ} {hsurj : D.IsSurjective} :
    Continuous (fun p : D.Limit × ProfiniteInnDiagram D hsurj ↦ rDiagramInnSmul p.1 p.2) := by
  let _ : ∀ α : Λ, TopologicalSpace (D.obj α) := fun _ ↦ ⊥
  let _ : ∀ α : Λ, TopologicalSpace ((D.rightInnSystem hsurj).obj α) := fun _ ↦ ⊥
  have _ : ∀ α : Λ, DiscreteTopology (D.obj α) := fun _ ↦ ⟨rfl⟩
  have _ : ∀ α : Λ, DiscreteTopology ((D.rightInnSystem hsurj).obj α) := fun _ ↦ ⟨rfl⟩
  rw [continuous_induced_rng, continuous_pi_iff]
  intro α
  exact (continuous_of_discreteTopology
    (f := fun x : D.obj α × (D.rightInnSystem hsurj).obj α ↦ rInnSmul x.1 x.2)).comp
    (((D.continuous_proj α).comp continuous_fst).prodMk
      (((D.rightInnSystem hsurj).continuous_proj α).comp continuous_snd))

/-- Bundled topological quandle automorphism of `D.Limit` induced by an element
`g : ProfiniteInnDiagram D hsurj`. -/
noncomputable def diagramInnTopQuandleEquiv {Λ : Type u} [PartialOrder Λ]
    {D : QuandleInverseSystem.{u, v} Λ} {hsurj : D.IsSurjective}
    (g : ProfiniteInnDiagram D hsurj) : TopQuandleEquiv D.Limit D.Limit where
  toFun q := rDiagramInnSmul q g
  invFun q := rDiagramInnSmul q g⁻¹
  left_inv q := rDiagramInnSmul_inv_cancel q g
  right_inv q := rDiagramInnSmul_inv_cancel' q g
  map_act' {x y} := rDiagramInnSmul_rAct y x g
  continuous_toFun := continuous_rDiagramInnSmul.comp (continuous_id.prodMk continuous_const)
  continuous_invFun := continuous_rDiagramInnSmul.comp (continuous_id.prodMk continuous_const)

/-- Evaluation of `diagramInnTopQuandleEquiv g` at `q : D.Limit`. -/
@[simp, grind =] theorem diagramInnTopQuandleEquiv_apply {Λ : Type u} [PartialOrder Λ]
    {D : QuandleInverseSystem.{u, v} Λ} {hsurj : D.IsSurjective}
    (g : ProfiniteInnDiagram D hsurj) (q : D.Limit) :
    diagramInnTopQuandleEquiv g q = rDiagramInnSmul q g := rfl

/-- Inverse of `diagramInnTopQuandleEquiv g` equals `diagramInnTopQuandleEquiv g⁻¹`. -/
@[simp, grind =] theorem diagramInnTopQuandleEquiv_symm {Λ : Type u} [PartialOrder Λ]
    {D : QuandleInverseSystem.{u, v} Λ} {hsurj : D.IsSurjective}
    (g : ProfiniteInnDiagram D hsurj) :
    (diagramInnTopQuandleEquiv g).symm = diagramInnTopQuandleEquiv g⁻¹ := rfl

end DiagramAction

/-! ### 5. Canonical Diagram-Independent Action of `ProfiniteInn Q` -/

section CanonicalProfiniteInn

/-- Canonical diagram-independent profinite inner automorphism group `\widehat{\mathrm{Inn}(Q)}`,
defined as the profinite completion of `RightInn Q`. -/
abbrev ProfiniteInn (Q : Type u) [Rack Q] : Type u :=
  ProfiniteGrp.ProfiniteCompletion.completion (GrpCat.of (RightInn Q))

/-- For every rack `Q`, `ProfiniteInn Q` is a profinite group. -/
instance instIsProfiniteGroupProfiniteInn (Q : Type u) [Rack Q] :
    IsProfiniteGroup (ProfiniteInn Q) :=
  (isProfiniteGroup_iff (ProfiniteInn Q)).mpr ⟨inferInstance, inferInstance, inferInstance⟩

/-- Canonical group homomorphism `RightInn Q →* ProfiniteInn Q` into the profinite completion. -/
def toProfiniteInn {Q : Type u} [Rack Q] : RightInn Q →* ProfiniteInn Q :=
  (ProfiniteGrp.ProfiniteCompletion.eta (GrpCat.of (RightInn Q))).hom

/-- Definitional unfolding of `toProfiniteInn`. -/
theorem toProfiniteInn_def {Q : Type u} [Rack Q] :
    toProfiniteInn (Q := Q) =
      (ProfiniteGrp.ProfiniteCompletion.eta (GrpCat.of (RightInn Q))).hom := rfl

/-- The canonical homomorphism `toProfiniteInn : RightInn Q →* ProfiniteInn Q` has dense range. -/
theorem denseRange_toProfiniteInn (Q : Type u) [Rack Q] :
    DenseRange (toProfiniteInn (Q := Q)) :=
  ProfiniteGrp.ProfiniteCompletion.denseRange (G := GrpCat.of (RightInn Q))

/-- Symmetry `S_q` viewed in the profinite completion `ProfiniteInn Q`. -/
def profiniteSymmInn {Q : Type u} [Rack Q] (q : Q) : ProfiniteInn Q :=
  toProfiniteInn (symmInn q)

/-- Definitional unfolding of `profiniteSymmInn`. -/
theorem profiniteSymmInn_def {Q : Type u} [Rack Q] (q : Q) :
    profiniteSymmInn q = toProfiniteInn (symmInn q) := rfl

/-- Conjugation formula `profiniteSymmInn (q · k) = (toProfiniteInn k)⁻¹ * profiniteSymmInn q *
toProfiniteInn k` for algebraic inner automorphisms `k : RightInn Q`. -/
theorem profiniteSymmInn_rInnSmul {Q : Type u} [Rack Q] (q : Q) (k : RightInn Q) :
    profiniteSymmInn (rInnSmul q k) =
      (toProfiniteInn k)⁻¹ * profiniteSymmInn q * toProfiniteInn k := by
  rw [profiniteSymmInn_def, profiniteSymmInn_def, symmInn_rInnSmul, map_mul, map_mul, map_inv]

/-- Two continuous monoid homomorphisms out of `ProfiniteInn Q` into a Hausdorff monoid agree iff
they agree on `toProfiniteInn g` for all `g : RightInn Q`. -/
theorem profiniteInn_continuousMonoidHom_ext {Q : Type u} [Rack Q]
    {M : Type v} [Monoid M] [TopologicalSpace M] [T2Space M]
    {f₁ f₂ : ProfiniteInn Q →ₜ* M}
    (h : ∀ g : RightInn Q, f₁ (toProfiniteInn g) = f₂ (toProfiniteInn g)) : f₁ = f₂ :=
  TauCeti.ProfiniteCompletion.continuousMonoidHom_ext (RightInn Q) h

/-- Universal property equivalence `(ProfiniteInn Q →ₜ* P) ≃ (RightInn Q →* P)` for any compact
totally disconnected topological group `P`. -/
noncomputable def profiniteInnContinuousMonoidHomEquiv (Q : Type u) [Rack Q]
    (P : Type v) [Group P] [TopologicalSpace P] [IsTopologicalGroup P]
    [CompactSpace P] [TotallyDisconnectedSpace P] :
    (ProfiniteInn Q →ₜ* P) ≃ (RightInn Q →* P) :=
  TauCeti.ProfiniteCompletion.continuousMonoidHomEquiv (RightInn Q) P

/-- Evaluation of `profiniteInnContinuousMonoidHomEquiv Q P` on `f : ProfiniteInn Q →ₜ* P`. -/
@[simp, grind =] theorem profiniteInnContinuousMonoidHomEquiv_apply {Q : Type u} [Rack Q]
    {P : Type v} [Group P] [TopologicalSpace P] [IsTopologicalGroup P]
    [CompactSpace P] [TotallyDisconnectedSpace P]
    (f : ProfiniteInn Q →ₜ* P) (g : RightInn Q) :
    profiniteInnContinuousMonoidHomEquiv Q P f g = f (toProfiniteInn g) :=
  TauCeti.ProfiniteCompletion.continuousMonoidHomEquiv_apply (RightInn Q) P f g

/-- Evaluation of `(profiniteInnContinuousMonoidHomEquiv Q P).symm φ` on `toProfiniteInn g`. -/
@[simp, grind =] theorem profiniteInnContinuousMonoidHomEquiv_symm_toProfiniteInn
    {Q : Type u} [Rack Q] {P : Type v} [Group P] [TopologicalSpace P] [IsTopologicalGroup P]
    [CompactSpace P] [TotallyDisconnectedSpace P]
    (φ : RightInn Q →* P) (g : RightInn Q) :
    (profiniteInnContinuousMonoidHomEquiv Q P).symm φ (toProfiniteInn g) = φ g :=
  TauCeti.ProfiniteCompletion.continuousMonoidHomEquiv_symm_apply_etaFn (RightInn Q) P φ g

namespace ProfiniteInn

/-- Functorial continuous group homomorphism `ProfiniteInn Q₁ →ₜ* ProfiniteInn Q₂` induced by a
surjective rack homomorphism `φ : Q₁ →◃ Q₂`. -/
noncomputable def map {Q₁ : Type u} {Q₂ : Type v} [Rack Q₁] [Rack Q₂]
    (φ : Q₁ →◃ Q₂) (hφ : Function.Surjective φ) : ProfiniteInn Q₁ →ₜ* ProfiniteInn Q₂ :=
  (profiniteInnContinuousMonoidHomEquiv Q₁ (ProfiniteInn Q₂)).symm
    (toProfiniteInn.comp (RightInn.map φ hφ))

/-- Evaluation of `ProfiniteInn.map φ hφ` on `toProfiniteInn g`. -/
@[simp, grind =] theorem map_toProfiniteInn {Q₁ : Type u} {Q₂ : Type v} [Rack Q₁] [Rack Q₂]
    (φ : Q₁ →◃ Q₂) (hφ : Function.Surjective φ) (g : RightInn Q₁) :
    map φ hφ (toProfiniteInn g) = toProfiniteInn (RightInn.map φ hφ g) :=
  profiniteInnContinuousMonoidHomEquiv_symm_toProfiniteInn _ g

/-- `ProfiniteInn.map φ hφ` maps `profiniteSymmInn x` to `profiniteSymmInn (φ x)`. -/
@[simp, grind =] theorem map_profiniteSymmInn {Q₁ : Type u} {Q₂ : Type v} [Rack Q₁] [Rack Q₂]
    (φ : Q₁ →◃ Q₂) (hφ : Function.Surjective φ) (x : Q₁) :
    map φ hφ (profiniteSymmInn x) = profiniteSymmInn (φ x) := by
  rw [profiniteSymmInn_def, map_toProfiniteInn, RightInn.map_symmInn, ← profiniteSymmInn_def]

/-- Surjectivity of `ProfiniteInn.map φ hφ` for any surjective rack homomorphism `φ`. -/
theorem surjective_map {Q₁ : Type u} {Q₂ : Type v} [Rack Q₁] [Rack Q₂]
    (φ : Q₁ →◃ Q₂) (hφ : Function.Surjective φ) :
    Function.Surjective (map φ hφ) := by
  refine TauCeti.ProfiniteCompletion.surjective_continuousMonoidHom_of_denseRange
    (RightInn Q₁) (map φ hφ) ?_
  change DenseRange (fun g : RightInn Q₁ ↦ map φ hφ (toProfiniteInn g))
  have h_eq : (fun g : RightInn Q₁ ↦ map φ hφ (toProfiniteInn g)) =
      toProfiniteInn ∘ RightInn.map φ hφ :=
    funext (map_toProfiniteInn φ hφ)
  rw [h_eq]
  exact denseRange_comp_surjective (denseRange_toProfiniteInn Q₂) (RightInn.surjective_map φ hφ)

private theorem map_symm_comp_map {Q₁ : Type u} {Q₂ : Type v} [Rack Q₁] [Rack Q₂]
    (e : Q₁ ≃◃ Q₂) :
    (map e.symm.toShelfHom e.symm.surjective).comp (map e.toShelfHom e.surjective) =
      ContinuousMonoidHom.id (ProfiniteInn Q₁) :=
  profiniteInn_continuousMonoidHom_ext fun g ↦ by
    change map e.symm.toShelfHom e.symm.surjective
      (map e.toShelfHom e.surjective (toProfiniteInn g)) = toProfiniteInn g
    rw [map_toProfiniteInn, map_toProfiniteInn]
    exact congrArg toProfiniteInn ((RightInn.mulEquivCongr e).left_inv g)

private theorem map_comp_map_symm {Q₁ : Type u} {Q₂ : Type v} [Rack Q₁] [Rack Q₂]
    (e : Q₁ ≃◃ Q₂) :
    (map e.toShelfHom e.surjective).comp (map e.symm.toShelfHom e.symm.surjective) =
      ContinuousMonoidHom.id (ProfiniteInn Q₂) :=
  profiniteInn_continuousMonoidHom_ext fun g ↦ by
    change map e.toShelfHom e.surjective
      (map e.symm.toShelfHom e.symm.surjective (toProfiniteInn g)) = toProfiniteInn g
    rw [map_toProfiniteInn, map_toProfiniteInn]
    exact congrArg toProfiniteInn ((RightInn.mulEquivCongr e).right_inv g)

/-- Topological group isomorphism `ProfiniteInn Q₁ ≃ₜ* ProfiniteInn Q₂` induced by a rack
equivalence `e : Q₁ ≃◃ Q₂`. -/
noncomputable def continuousMulEquivCongr {Q₁ : Type u} {Q₂ : Type v} [Rack Q₁] [Rack Q₂]
    (e : Q₁ ≃◃ Q₂) : ProfiniteInn Q₁ ≃ₜ* ProfiniteInn Q₂ where
  toFun := map e.toShelfHom e.surjective
  invFun := map e.symm.toShelfHom e.symm.surjective
  left_inv := by intro x; exact DFunLike.congr_fun (map_symm_comp_map e) x
  right_inv := by intro y; exact DFunLike.congr_fun (map_comp_map_symm e) y
  map_mul' := by exact (map e.toShelfHom e.surjective).map_mul
  continuous_toFun := by exact (map e.toShelfHom e.surjective).continuous
  continuous_invFun := by exact (map e.symm.toShelfHom e.symm.surjective).continuous

/-- Evaluation of `ProfiniteInn.continuousMulEquivCongr e` on `toProfiniteInn g`. -/
@[simp, grind =] theorem continuousMulEquivCongr_toProfiniteInn
    {Q₁ : Type u} {Q₂ : Type v} [Rack Q₁] [Rack Q₂]
    (e : Q₁ ≃◃ Q₂) (g : RightInn Q₁) :
    continuousMulEquivCongr e (toProfiniteInn g) =
      toProfiniteInn (RightInn.mulEquivCongr e g) :=
  map_toProfiniteInn e.toShelfHom e.surjective g

/-- `ProfiniteInn.continuousMulEquivCongr e` maps `profiniteSymmInn x` to
`profiniteSymmInn (e x)`. -/
@[simp, grind =] theorem continuousMulEquivCongr_profiniteSymmInn
    {Q₁ : Type u} {Q₂ : Type v} [Rack Q₁] [Rack Q₂]
    (e : Q₁ ≃◃ Q₂) (x : Q₁) :
    continuousMulEquivCongr e (profiniteSymmInn x) = profiniteSymmInn (e x) :=
  map_profiniteSymmInn e.toShelfHom e.surjective x

/-- Symmetry of `ProfiniteInn.continuousMulEquivCongr` commutes with `.symm`. -/
@[simp, grind =] theorem continuousMulEquivCongr_symm
    {Q₁ : Type u} {Q₂ : Type v} [Rack Q₁] [Rack Q₂] (e : Q₁ ≃◃ Q₂) :
    (continuousMulEquivCongr e).symm = continuousMulEquivCongr e.symm := rfl

end ProfiniteInn

/-- Canonical continuous group homomorphism `ProfiniteInn D.Limit →ₜ* ProfiniteInnDiagram D hsurj`
extending `rightInnToDiagram D hsurj hproj`. -/
noncomputable def profiniteInnToDiagram {Λ : Type u} [PartialOrder Λ]
    (D : QuandleInverseSystem.{u, v} Λ) [∀ α, Finite (D.obj α)]
    (hsurj : D.IsSurjective) (hproj : ∀ α : Λ, Function.Surjective (D.proj α)) :
    ProfiniteInn D.Limit →ₜ* ProfiniteInnDiagram D hsurj :=
  (profiniteInnContinuousMonoidHomEquiv D.Limit (ProfiniteInnDiagram D hsurj)).symm
    (rightInnToDiagram D hsurj hproj)

/-- Evaluation of `profiniteInnToDiagram D hsurj hproj` on `toProfiniteInn g`. -/
@[simp, grind =] theorem profiniteInnToDiagram_toProfiniteInn {Λ : Type u} [PartialOrder Λ]
    (D : QuandleInverseSystem.{u, v} Λ) [∀ α, Finite (D.obj α)]
    (hsurj : D.IsSurjective) (hproj : ∀ α : Λ, Function.Surjective (D.proj α))
    (g : RightInn D.Limit) :
    profiniteInnToDiagram D hsurj hproj (toProfiniteInn g) =
      rightInnToDiagram D hsurj hproj g :=
  profiniteInnContinuousMonoidHomEquiv_symm_toProfiniteInn _ g

/-- Uniqueness and existence of the continuous homomorphism
`ProfiniteInn D.Limit →ₜ* ProfiniteInnDiagram D hsurj` extending `rightInnToDiagram`. -/
theorem existsUnique_profiniteInnToDiagram {Λ : Type u} [PartialOrder Λ]
    (D : QuandleInverseSystem.{u, v} Λ) [∀ α, Finite (D.obj α)]
    (hsurj : D.IsSurjective) (hproj : ∀ α : Λ, Function.Surjective (D.proj α)) :
    ∃! Ψ : ProfiniteInn D.Limit →ₜ* ProfiniteInnDiagram D hsurj,
      ∀ g : RightInn D.Limit, Ψ (toProfiniteInn g) = rightInnToDiagram D hsurj hproj g :=
  ⟨profiniteInnToDiagram D hsurj hproj,
    profiniteInnToDiagram_toProfiniteInn D hsurj hproj,
    fun _ hΨ ↦ profiniteInn_continuousMonoidHom_ext fun g ↦
      (hΨ g).trans (profiniteInnToDiagram_toProfiniteInn D hsurj hproj g).symm⟩

/-- Over a nonempty directed poset of finite quandles, `profiniteInnToDiagram D hsurj hproj` is
surjective. -/
theorem surjective_profiniteInnToDiagram {Λ : Type u} [PartialOrder Λ]
    [IsDirected Λ (· ≤ ·)] [Nonempty Λ]
    (D : QuandleInverseSystem.{u, v} Λ) [∀ α, Finite (D.obj α)]
    (hsurj : D.IsSurjective) (hproj : ∀ α : Λ, Function.Surjective (D.proj α)) :
    Function.Surjective (profiniteInnToDiagram D hsurj hproj) := by
  refine TauCeti.ProfiniteCompletion.surjective_continuousMonoidHom_of_denseRange
    (RightInn D.Limit) (profiniteInnToDiagram D hsurj hproj) ?_
  change DenseRange (fun g : RightInn D.Limit ↦
    profiniteInnToDiagram D hsurj hproj (toProfiniteInn g))
  have h_eq : (fun g : RightInn D.Limit ↦ profiniteInnToDiagram D hsurj hproj (toProfiniteInn g)) =
      rightInnToDiagram D hsurj hproj :=
    funext (profiniteInnToDiagram_toProfiniteInn D hsurj hproj)
  rw [h_eq]
  exact denseRange_rightInnToDiagram D hsurj hproj

/-- Canonical continuous group homomorphism `ProfiniteInn Q →ₜ* ProfiniteInnDiagram D hsurj`
associated to an inverse-limit presentation `e : Q ≃◃ D.Limit`. -/
noncomputable def profiniteInnToDiagramOfEquiv {Q : Type w} [Quandle Q]
    {Λ : Type u} [PartialOrder Λ] (D : QuandleInverseSystem.{u, v} Λ) [∀ α, Finite (D.obj α)]
    (hsurj : D.IsSurjective) (hproj : ∀ α : Λ, Function.Surjective (D.proj α))
    (e : Q ≃◃ D.Limit) : ProfiniteInn Q →ₜ* ProfiniteInnDiagram D hsurj :=
  (profiniteInnToDiagram D hsurj hproj).comp (ProfiniteInn.map e.toShelfHom e.surjective)

/-- Evaluation of `profiniteInnToDiagramOfEquiv` on `toProfiniteInn g`. -/
@[simp, grind =] theorem profiniteInnToDiagramOfEquiv_toProfiniteInn
    {Q : Type w} [Quandle Q] {Λ : Type u} [PartialOrder Λ]
    (D : QuandleInverseSystem.{u, v} Λ) [∀ α, Finite (D.obj α)]
    (hsurj : D.IsSurjective) (hproj : ∀ α : Λ, Function.Surjective (D.proj α))
    (e : Q ≃◃ D.Limit) (g : RightInn Q) :
    profiniteInnToDiagramOfEquiv D hsurj hproj e (toProfiniteInn g) =
      rightInnToDiagramOfEquiv D hsurj hproj e g := by
  change profiniteInnToDiagram D hsurj hproj
    (ProfiniteInn.map e.toShelfHom e.surjective (toProfiniteInn g)) = _
  rw [ProfiniteInn.map_toProfiniteInn, profiniteInnToDiagram_toProfiniteInn]
  rfl

/-- Over a nonempty directed poset of finite quandles, `profiniteInnToDiagramOfEquiv` is
surjective. -/
theorem surjective_profiniteInnToDiagramOfEquiv {Q : Type w} [Quandle Q]
    {Λ : Type u} [PartialOrder Λ] [IsDirected Λ (· ≤ ·)] [Nonempty Λ]
    (D : QuandleInverseSystem.{u, v} Λ) [∀ α, Finite (D.obj α)]
    (hsurj : D.IsSurjective) (hproj : ∀ α : Λ, Function.Surjective (D.proj α))
    (e : Q ≃◃ D.Limit) :
    Function.Surjective (profiniteInnToDiagramOfEquiv D hsurj hproj e) :=
  (surjective_profiniteInnToDiagram D hsurj hproj).comp
    (ProfiniteInn.surjective_map e.toShelfHom e.surjective)

/-- Right action of `ProfiniteInn Q` on `Q` factored through a given finite-quandle diagram
presentation `(D, hsurj, hproj, e)`. -/
noncomputable def rProfiniteInnSmulOfDiagram {Q : Type w} [Quandle Q] [TopologicalSpace Q]
    {Λ : Type u} [PartialOrder Λ] (D : QuandleInverseSystem.{u, v} Λ) [∀ α, Finite (D.obj α)]
    (hsurj : D.IsSurjective) (hproj : ∀ α : Λ, Function.Surjective (D.proj α))
    (e : TopQuandleEquiv Q D.Limit) (q : Q) (g : ProfiniteInn Q) : Q :=
  e.symm (rDiagramInnSmul (e q) (profiniteInnToDiagramOfEquiv D hsurj hproj e.toShelfEquiv g))

/-- Joint continuity of `rProfiniteInnSmulOfDiagram D hsurj hproj e`. -/
theorem continuous_rProfiniteInnSmulOfDiagram {Q : Type w} [Quandle Q] [TopologicalSpace Q]
    {Λ : Type u} [PartialOrder Λ] (D : QuandleInverseSystem.{u, v} Λ) [∀ α, Finite (D.obj α)]
    (hsurj : D.IsSurjective) (hproj : ∀ α : Λ, Function.Surjective (D.proj α))
    (e : TopQuandleEquiv Q D.Limit) :
    Continuous (fun p : Q × ProfiniteInn Q ↦
      rProfiniteInnSmulOfDiagram D hsurj hproj e p.1 p.2) :=
  e.continuous_symm.comp <|
    continuous_rDiagramInnSmul.comp <|
      (e.continuous.comp continuous_fst).prodMk <|
        (profiniteInnToDiagramOfEquiv D hsurj hproj e.toShelfEquiv).continuous.comp continuous_snd

/-- `rProfiniteInnSmulOfDiagram` agrees with `rInnSmul` on `toProfiniteInn g`. -/
theorem rProfiniteInnSmulOfDiagram_toProfiniteInn {Q : Type w} [Quandle Q] [TopologicalSpace Q]
    {Λ : Type u} [PartialOrder Λ] (D : QuandleInverseSystem.{u, v} Λ) [∀ α, Finite (D.obj α)]
    (hsurj : D.IsSurjective) (hproj : ∀ α : Λ, Function.Surjective (D.proj α))
    (e : TopQuandleEquiv Q D.Limit) (q : Q) (g : RightInn Q) :
    rProfiniteInnSmulOfDiagram D hsurj hproj e q (toProfiniteInn g) = rInnSmul q g := by
  dsimp only [rProfiniteInnSmulOfDiagram]
  rw [profiniteInnToDiagramOfEquiv_toProfiniteInn]
  change e.symm (rDiagramInnSmul (e q)
    (rightInnToDiagram D hsurj hproj (RightInn.mulEquivCongr e.toShelfEquiv g))) = rInnSmul q g
  rw [rDiagramInnSmul_rightInnToDiagram]
  change e.symm (rInnSmul (e.toShelfEquiv q) (RightInn.mulEquivCongr e.toShelfEquiv g)) =
    rInnSmul q g
  rw [RightInn.rInnSmul_mulEquivCongr, TopQuandleEquiv.coe_toShelfEquiv, e.symm_apply_apply]

/-- Existence of a jointly continuous right map `Q → ProfiniteInn Q → Q` extending `rInnSmul`. -/
theorem exists_continuous_profiniteInn_action (Q : Type u) [Quandle Q] [TopologicalSpace Q]
    [IsProfiniteQuandle Q] :
    ∃ act : Q → ProfiniteInn Q → Q,
      Continuous (fun p : Q × ProfiniteInn Q ↦ act p.1 p.2) ∧
        ∀ (q : Q) (g : RightInn Q), act q (toProfiniteInn g) = rInnSmul q g := by
  obtain ⟨Λ, _, _, _, D, _, hsurj, hproj, ⟨e⟩⟩ :=
    IsProfiniteQuandle.exists_surjective_limit_equiv Q
  exact ⟨rProfiniteInnSmulOfDiagram D hsurj hproj e,
    continuous_rProfiniteInnSmulOfDiagram D hsurj hproj e,
    rProfiniteInnSmulOfDiagram_toProfiniteInn D hsurj hproj e⟩

/-- Canonical diagram-independent continuous right action of `ProfiniteInn Q` on a profinite
quandle `Q`. -/
noncomputable def rProfiniteInnSmul {Q : Type u} [Quandle Q] [TopologicalSpace Q]
    [IsProfiniteQuandle Q] : Q → ProfiniteInn Q → Q :=
  (exists_continuous_profiniteInn_action Q).choose

/-- Joint continuity of the canonical right action `Q × ProfiniteInn Q → Q`. -/
theorem continuous_rProfiniteInnSmul {Q : Type u} [Quandle Q] [TopologicalSpace Q]
    [IsProfiniteQuandle Q] :
    Continuous (fun p : Q × ProfiniteInn Q ↦ rProfiniteInnSmul p.1 p.2) :=
  (exists_continuous_profiniteInn_action Q).choose_spec.1

/-- Continuity of `g ↦ rProfiniteInnSmul q g` for fixed `q : Q`. -/
theorem continuous_rProfiniteInnSmul_right {Q : Type u} [Quandle Q] [TopologicalSpace Q]
    [IsProfiniteQuandle Q] (q : Q) :
    Continuous (fun g : ProfiniteInn Q ↦ rProfiniteInnSmul q g) :=
  continuous_rProfiniteInnSmul.comp (continuous_const.prodMk continuous_id)

/-- Continuity of `q ↦ rProfiniteInnSmul q g` for fixed `g : ProfiniteInn Q`. -/
theorem continuous_rProfiniteInnSmul_left {Q : Type u} [Quandle Q] [TopologicalSpace Q]
    [IsProfiniteQuandle Q] (g : ProfiniteInn Q) :
    Continuous (fun q : Q ↦ rProfiniteInnSmul q g) :=
  continuous_rProfiniteInnSmul.comp (continuous_id.prodMk continuous_const)

/-- On elements in the image of `toProfiniteInn`, `rProfiniteInnSmul` agrees with `rInnSmul`. -/
@[simp, grind =] theorem rProfiniteInnSmul_toProfiniteInn {Q : Type u} [Quandle Q]
    [TopologicalSpace Q] [IsProfiniteQuandle Q] (q : Q) (g : RightInn Q) :
    rProfiniteInnSmul q (toProfiniteInn g) = rInnSmul q g :=
  (exists_continuous_profiniteInn_action Q).choose_spec.2 q g

/-- Any map `act : Q → ProfiniteInn Q → Q` continuous in the second variable that extends
`rInnSmul` along `toProfiniteInn` equals `rProfiniteInnSmul`. -/
theorem eq_rProfiniteInnSmul_of_continuous {Q : Type u} [Quandle Q] [TopologicalSpace Q]
    [IsProfiniteQuandle Q] {act : Q → ProfiniteInn Q → Q}
    (hcont : ∀ q : Q, Continuous (act q))
    (hext : ∀ (q : Q) (g : RightInn Q), act q (toProfiniteInn g) = rInnSmul q g) :
    act = rProfiniteInnSmul := by
  have _ : T2Space Q := IsProfiniteQuandle.t2Space
  funext q
  exact (denseRange_toProfiniteInn Q).equalizer (hcont q) (continuous_rProfiniteInnSmul_right q)
    (funext fun g ↦ (hext q g).trans (rProfiniteInnSmul_toProfiniteInn q g).symm)

/-- Existence and uniqueness of the continuous right action of `ProfiniteInn Q` on a profinite
quandle `Q` extending `rInnSmul`. -/
theorem existsUnique_continuous_profiniteInn_action (Q : Type u) [Quandle Q] [TopologicalSpace Q]
    [IsProfiniteQuandle Q] :
    ∃! act : Q → ProfiniteInn Q → Q,
      Continuous (fun p : Q × ProfiniteInn Q ↦ act p.1 p.2) ∧
        ∀ (q : Q) (g : RightInn Q), act q (toProfiniteInn g) = rInnSmul q g :=
  ⟨rProfiniteInnSmul,
    ⟨continuous_rProfiniteInnSmul, rProfiniteInnSmul_toProfiniteInn⟩,
    fun _ ⟨hcont, hext⟩ ↦
      eq_rProfiniteInnSmul_of_continuous
        (fun _ ↦ hcont.comp (continuous_const.prodMk continuous_id)) hext⟩

/-- Diagram independence of `rProfiniteInnSmul`: for any surjective inverse system `D` of finite
quandles with surjective projections and any `e : TopQuandleEquiv Q D.Limit`, `rProfiniteInnSmul`
agrees with the action factored through `ProfiniteInnDiagram D hsurj`. -/
theorem rProfiniteInnSmul_eq_of_diagram {Q : Type u} [Quandle Q] [TopologicalSpace Q]
    [IsProfiniteQuandle Q] {Λ : Type v} [PartialOrder Λ]
    (D : QuandleInverseSystem.{v, w} Λ) [∀ α, Finite (D.obj α)]
    (hsurj : D.IsSurjective) (hproj : ∀ α : Λ, Function.Surjective (D.proj α))
    (e : TopQuandleEquiv Q D.Limit) (q : Q) (g : ProfiniteInn Q) :
    rProfiniteInnSmul q g =
      e.symm (rDiagramInnSmul (e q)
        (profiniteInnToDiagramOfEquiv D hsurj hproj e.toShelfEquiv g)) := by
  have h_eq : rProfiniteInnSmulOfDiagram D hsurj hproj e = rProfiniteInnSmul :=
    eq_rProfiniteInnSmul_of_continuous
      (fun _ ↦ (continuous_rProfiniteInnSmulOfDiagram D hsurj hproj e).comp
        (continuous_const.prodMk continuous_id))
      (rProfiniteInnSmulOfDiagram_toProfiniteInn D hsurj hproj e)
  exact (congrFun (congrFun h_eq q) g).symm

/-- On `D.Limit` over a nonempty directed poset of finite quandles, `rProfiniteInnSmul` coincides
with `rDiagramInnSmul` composed with `profiniteInnToDiagram`. -/
theorem rProfiniteInnSmul_limit_eq {Λ : Type u} [PartialOrder Λ]
    [IsDirected Λ (· ≤ ·)] [Nonempty Λ]
    (D : QuandleInverseSystem.{u, u} Λ) [∀ α, Finite (D.obj α)]
    (hsurj : D.IsSurjective) (hproj : ∀ α : Λ, Function.Surjective (D.proj α))
    (q : D.Limit) (g : ProfiniteInn D.Limit) :
    rProfiniteInnSmul q g = rDiagramInnSmul q (profiniteInnToDiagram D hsurj hproj g) := by
  have _ : T2Space D.Limit := inferInstance
  have hcont₁ : Continuous (fun k : ProfiniteInn D.Limit ↦ rProfiniteInnSmul q k) :=
    continuous_rProfiniteInnSmul_right q
  have hcont₂ : Continuous (fun k : ProfiniteInn D.Limit ↦
      rDiagramInnSmul q (profiniteInnToDiagram D hsurj hproj k)) :=
    continuous_rDiagramInnSmul.comp
      (continuous_const.prodMk (profiniteInnToDiagram D hsurj hproj).continuous)
  exact congrFun ((denseRange_toProfiniteInn D.Limit).equalizer hcont₁ hcont₂
    (funext fun k ↦ by
      simp only [Function.comp_apply, rProfiniteInnSmul_toProfiniteInn,
        profiniteInnToDiagram_toProfiniteInn, rDiagramInnSmul_rightInnToDiagram])) g

/-- Action of `profiniteSymmInn y` via `rProfiniteInnSmul` recovers `rAct x y`. -/
@[simp, grind =] theorem rProfiniteInnSmul_profiniteSymmInn {Q : Type u} [Quandle Q]
    [TopologicalSpace Q] [IsProfiniteQuandle Q] (x y : Q) :
    rProfiniteInnSmul x (profiniteSymmInn y) = rAct x y := by
  rw [profiniteSymmInn_def, rProfiniteInnSmul_toProfiniteInn, rInnSmul_symmInn]

/-- Action of `(profiniteSymmInn y)⁻¹` via `rProfiniteInnSmul` recovers `rInvAct x y`. -/
@[simp, grind =] theorem rProfiniteInnSmul_profiniteSymmInn_inv {Q : Type u} [Quandle Q]
    [TopologicalSpace Q] [IsProfiniteQuandle Q] (x y : Q) :
    rProfiniteInnSmul x (profiniteSymmInn y)⁻¹ = rInvAct x y := by
  rw [profiniteSymmInn_def, ← map_inv, rProfiniteInnSmul_toProfiniteInn, rInnSmul_symmInn_inv]

/-- Identity law `rProfiniteInnSmul q 1 = q`. -/
@[simp, grind =] theorem rProfiniteInnSmul_one {Q : Type u} [Quandle Q] [TopologicalSpace Q]
    [IsProfiniteQuandle Q] (q : Q) :
    rProfiniteInnSmul q (1 : ProfiniteInn Q) = q := by
  have h1 : (1 : ProfiniteInn Q) = toProfiniteInn 1 := (map_one toProfiniteInn).symm
  rw [h1, rProfiniteInnSmul_toProfiniteInn, rInnSmul_one]

/-- Multiplication law `rProfiniteInnSmul q (g₁ * g₂) = (q · g₁) · g₂`. -/
@[simp, grind =] theorem rProfiniteInnSmul_mul {Q : Type u} [Quandle Q] [TopologicalSpace Q]
    [IsProfiniteQuandle Q] (q : Q) (g₁ g₂ : ProfiniteInn Q) :
    rProfiniteInnSmul q (g₁ * g₂) = rProfiniteInnSmul (rProfiniteInnSmul q g₁) g₂ := by
  have _ : T2Space Q := IsProfiniteQuandle.t2Space
  have h₁ : Continuous (fun p : ProfiniteInn Q × ProfiniteInn Q ↦
      rProfiniteInnSmul q (p.1 * p.2)) :=
    (continuous_rProfiniteInnSmul_right q).comp continuous_mul
  have h₂ : Continuous (fun p : ProfiniteInn Q × ProfiniteInn Q ↦
      rProfiniteInnSmul (rProfiniteInnSmul q p.1) p.2) :=
    continuous_rProfiniteInnSmul.comp
      (((continuous_rProfiniteInnSmul_right q).comp continuous_fst).prodMk continuous_snd)
  have hdense : DenseRange (fun p : RightInn Q × RightInn Q ↦
      (toProfiniteInn p.1, toProfiniteInn p.2)) :=
    (denseRange_toProfiniteInn Q).prodMap (denseRange_toProfiniteInn Q)
  exact congrFun (hdense.equalizer h₁ h₂ (funext fun ⟨k₁, k₂⟩ ↦ by
    simp only [Function.comp_apply, ← map_mul, rProfiniteInnSmul_toProfiniteInn, rInnSmul_mul]))
    (g₁, g₂)

/-- Right-action inverse cancellation `(q · g) · g⁻¹ = q` for `rProfiniteInnSmul`. -/
@[simp, grind =] theorem rProfiniteInnSmul_inv_cancel {Q : Type u} [Quandle Q] [TopologicalSpace Q]
    [IsProfiniteQuandle Q] (q : Q) (g : ProfiniteInn Q) :
    rProfiniteInnSmul (rProfiniteInnSmul q g) g⁻¹ = q := by
  rw [← rProfiniteInnSmul_mul, mul_inv_cancel, rProfiniteInnSmul_one]

/-- Right-action inverse cancellation `(q · g⁻¹) · g = q` for `rProfiniteInnSmul`. -/
@[simp, grind =] theorem rProfiniteInnSmul_inv_cancel' {Q : Type u} [Quandle Q]
    [TopologicalSpace Q] [IsProfiniteQuandle Q] (q : Q) (g : ProfiniteInn Q) :
    rProfiniteInnSmul (rProfiniteInnSmul q g⁻¹) g = q := by
  rw [← rProfiniteInnSmul_mul, inv_mul_cancel, rProfiniteInnSmul_one]

/-- Every element of `ProfiniteInn Q` acts as a quandle automorphism preserving `rAct`. -/
@[simp, grind =] theorem rProfiniteInnSmul_rAct {Q : Type u} [Quandle Q] [TopologicalSpace Q]
    [IsProfiniteQuandle Q] (q₁ q₂ : Q) (g : ProfiniteInn Q) :
    rProfiniteInnSmul (rAct q₁ q₂) g =
      rAct (rProfiniteInnSmul q₁ g) (rProfiniteInnSmul q₂ g) := by
  have _ : T2Space Q := IsProfiniteQuandle.t2Space
  have h₁ : Continuous (fun k : ProfiniteInn Q ↦ rProfiniteInnSmul (rAct q₁ q₂) k) :=
    continuous_rProfiniteInnSmul_right (rAct q₁ q₂)
  have h₂ : Continuous (fun k : ProfiniteInn Q ↦
      rAct (rProfiniteInnSmul q₁ k) (rProfiniteInnSmul q₂ k)) :=
    IsTopologicalQuandle.continuous_act_of_continuous
      (continuous_rProfiniteInnSmul_right q₂) (continuous_rProfiniteInnSmul_right q₁)
  exact congrFun ((denseRange_toProfiniteInn Q).equalizer h₁ h₂ (funext fun k ↦ by
    simp only [Function.comp_apply, rProfiniteInnSmul_toProfiniteInn]
    exact rInnSmul_rAct q₁ q₂ k)) g

/-- Every element of `ProfiniteInn Q` acts as a quandle automorphism preserving `rInvAct`. -/
@[simp, grind =] theorem rProfiniteInnSmul_rInvAct {Q : Type u} [Quandle Q] [TopologicalSpace Q]
    [IsProfiniteQuandle Q] (q₁ q₂ : Q) (g : ProfiniteInn Q) :
    rProfiniteInnSmul (rInvAct q₁ q₂) g =
      rInvAct (rProfiniteInnSmul q₁ g) (rProfiniteInnSmul q₂ g) := by
  have _ : T2Space Q := IsProfiniteQuandle.t2Space
  have h₁ : Continuous (fun k : ProfiniteInn Q ↦ rProfiniteInnSmul (rInvAct q₁ q₂) k) :=
    continuous_rProfiniteInnSmul_right (rInvAct q₁ q₂)
  have h₂ : Continuous (fun k : ProfiniteInn Q ↦
      rInvAct (rProfiniteInnSmul q₁ k) (rProfiniteInnSmul q₂ k)) :=
    IsTopologicalQuandle.continuous_invAct_of_continuous
      (continuous_rProfiniteInnSmul_right q₂) (continuous_rProfiniteInnSmul_right q₁)
  exact congrFun ((denseRange_toProfiniteInn Q).equalizer h₁ h₂ (funext fun k ↦ by
    simp only [Function.comp_apply, rProfiniteInnSmul_toProfiniteInn]
    exact rInnSmul_rInvAct q₁ q₂ k)) g

/-- Conjugation action identity `x · (g⁻¹ * profiniteSymmInn q * g) = x ◁ (q · g)` for any
`x, q : Q` and `g : ProfiniteInn Q`. -/
theorem rProfiniteInnSmul_conj_profiniteSymmInn {Q : Type u} [Quandle Q] [TopologicalSpace Q]
    [IsProfiniteQuandle Q] (x q : Q) (g : ProfiniteInn Q) :
    rProfiniteInnSmul x (g⁻¹ * profiniteSymmInn q * g) =
      rAct x (rProfiniteInnSmul q g) := by
  calc rProfiniteInnSmul x (g⁻¹ * profiniteSymmInn q * g)
      = rProfiniteInnSmul (rProfiniteInnSmul (rProfiniteInnSmul x g⁻¹)
          (profiniteSymmInn q)) g := by
        rw [rProfiniteInnSmul_mul, rProfiniteInnSmul_mul]
    _ = rProfiniteInnSmul (rAct (rProfiniteInnSmul x g⁻¹) q) g := by
        rw [rProfiniteInnSmul_profiniteSymmInn]
    _ = rAct (rProfiniteInnSmul (rProfiniteInnSmul x g⁻¹) g) (rProfiniteInnSmul q g) := by
        rw [rProfiniteInnSmul_rAct]
    _ = rAct x (rProfiniteInnSmul q g) := by
        rw [rProfiniteInnSmul_inv_cancel']

/-- Naturality of `rProfiniteInnSmul` along any continuous surjective quandle homomorphism
`φ : Q₁ →◃ Q₂` between profinite quandles. -/
theorem map_rProfiniteInnSmul {Q₁ : Type u} {Q₂ : Type v} [Quandle Q₁] [TopologicalSpace Q₁]
    [IsProfiniteQuandle Q₁] [Quandle Q₂] [TopologicalSpace Q₂] [IsProfiniteQuandle Q₂]
    (φ : Q₁ →◃ Q₂) (hφ_cont : Continuous φ) (hφ_surj : Function.Surjective φ)
    (q : Q₁) (g : ProfiniteInn Q₁) :
    φ (rProfiniteInnSmul q g) =
      rProfiniteInnSmul (φ q) (ProfiniteInn.map φ hφ_surj g) := by
  have _ : T2Space Q₂ := IsProfiniteQuandle.t2Space
  have h₁ : Continuous (fun k : ProfiniteInn Q₁ ↦ φ (rProfiniteInnSmul q k)) :=
    hφ_cont.comp (continuous_rProfiniteInnSmul_right q)
  have h₂ : Continuous (fun k : ProfiniteInn Q₁ ↦
      rProfiniteInnSmul (φ q) (ProfiniteInn.map φ hφ_surj k)) :=
    (continuous_rProfiniteInnSmul_right (φ q)).comp (ProfiniteInn.map φ hφ_surj).continuous
  exact congrFun ((denseRange_toProfiniteInn Q₁).equalizer h₁ h₂ (funext fun k ↦ by
    simp only [Function.comp_apply, rProfiniteInnSmul_toProfiniteInn,
      ProfiniteInn.map_toProfiniteInn, RightInn.rInnSmul_map])) g

/-- Topological quandle automorphism of `Q` induced by `g : ProfiniteInn Q`. -/
noncomputable def profiniteInnTopQuandleEquiv {Q : Type u} [Quandle Q] [TopologicalSpace Q]
    [IsProfiniteQuandle Q] (g : ProfiniteInn Q) : TopQuandleEquiv Q Q where
  toFun q := rProfiniteInnSmul q g
  invFun q := rProfiniteInnSmul q g⁻¹
  left_inv q := rProfiniteInnSmul_inv_cancel q g
  right_inv q := rProfiniteInnSmul_inv_cancel' q g
  map_act' {x y} := rProfiniteInnSmul_rAct y x g
  continuous_toFun := continuous_rProfiniteInnSmul_left g
  continuous_invFun := continuous_rProfiniteInnSmul_left g⁻¹

/-- Evaluation of `profiniteInnTopQuandleEquiv g` at `q : Q`. -/
@[simp, grind =] theorem profiniteInnTopQuandleEquiv_apply {Q : Type u} [Quandle Q]
    [TopologicalSpace Q] [IsProfiniteQuandle Q] (g : ProfiniteInn Q) (q : Q) :
    profiniteInnTopQuandleEquiv g q = rProfiniteInnSmul q g := rfl

/-- Inverse of `profiniteInnTopQuandleEquiv g` equals `profiniteInnTopQuandleEquiv g⁻¹`. -/
@[simp, grind =] theorem profiniteInnTopQuandleEquiv_symm {Q : Type u} [Quandle Q]
    [TopologicalSpace Q] [IsProfiniteQuandle Q] (g : ProfiniteInn Q) :
    (profiniteInnTopQuandleEquiv g).symm = profiniteInnTopQuandleEquiv g⁻¹ := by
  ext q; rfl

/-- Group homomorphism `ProfiniteInn Q →* RightAut Q` realizing the right action by quandle
automorphisms. -/
noncomputable def profiniteInnToRightAut (Q : Type u) [Quandle Q] [TopologicalSpace Q]
    [IsProfiniteQuandle Q] : ProfiniteInn Q →* RightAut Q where
  toFun g := MulOpposite.op (profiniteInnTopQuandleEquiv g).toShelfEquiv
  map_one' := by
    exact MulOpposite.unop_injective <| ShelfEquiv.ext fun q ↦ rProfiniteInnSmul_one q
  map_mul' := by
    intro g₁ g₂
    exact MulOpposite.unop_injective <| ShelfEquiv.ext fun q ↦ rProfiniteInnSmul_mul q g₁ g₂

/-- Evaluation of `profiniteInnToRightAut Q` via `rAutSmul`. -/
@[simp, grind =] theorem rAutSmul_profiniteInnToRightAut {Q : Type u} [Quandle Q]
    [TopologicalSpace Q] [IsProfiniteQuandle Q] (q : Q) (g : ProfiniteInn Q) :
    rAutSmul q (profiniteInnToRightAut Q g) = rProfiniteInnSmul q g := rfl

end CanonicalProfiniteInn

/-! ### 6. Orbit-Union Subquandles and Compact Profinite Subquandles -/

section OrbitSubquandles

/-- Subquandle of `Q` given by the union of `RightInn Q`-orbits of elements of `C : Set Q`. -/
def rightInnOrbitSubquandle {Q : Type*} [Quandle Q] (C : Set Q) : Subquandle Q where
  carrier := { y : Q | ∃ c ∈ C, ∃ g : RightInn Q, rInnSmul c g = y }
  act_mem' {a _} _ hb := by
    obtain ⟨c, hc, g, rfl⟩ := hb
    exact ⟨c, hc, g * symmInn a, rInnSmul_mul c g (symmInn a)⟩
  invAct_mem' {a _} _ hb := by
    obtain ⟨c, hc, g, rfl⟩ := hb
    exact ⟨c, hc, g * (symmInn a)⁻¹, rInnSmul_mul c g (symmInn a)⁻¹⟩

/-- Underlying set of `rightInnOrbitSubquandle C`. -/
@[simp] theorem coe_rightInnOrbitSubquandle {Q : Type*} [Quandle Q] (C : Set Q) :
    (rightInnOrbitSubquandle C : Set Q) =
      { y : Q | ∃ c ∈ C, ∃ g : RightInn Q, rInnSmul c g = y } := rfl

/-- Membership characterization for `rightInnOrbitSubquandle C`. -/
@[simp, grind =] theorem mem_rightInnOrbitSubquandle {Q : Type*} [Quandle Q] {C : Set Q} {y : Q} :
    y ∈ rightInnOrbitSubquandle C ↔ ∃ c ∈ C, ∃ g : RightInn Q, rInnSmul c g = y := Iff.rfl

/-- Every generating element in `C` belongs to `rightInnOrbitSubquandle C`. -/
theorem subset_rightInnOrbitSubquandle {Q : Type*} [Quandle Q] (C : Set Q) :
    C ⊆ (rightInnOrbitSubquandle C : Set Q) :=
  fun c hc ↦ ⟨c, hc, 1, rInnSmul_one c⟩

/-- `rightInnOrbitSubquandle C` is invariant under the right action of `RightInn Q`. -/
theorem rInnSmul_mem_rightInnOrbitSubquandle {Q : Type*} [Quandle Q] {C : Set Q} {y : Q}
    (hy : y ∈ rightInnOrbitSubquandle C) (g : RightInn Q) :
    rInnSmul y g ∈ rightInnOrbitSubquandle C := by
  obtain ⟨c, hc, k, rfl⟩ := hy
  exact ⟨c, hc, k * g, rInnSmul_mul c k g⟩

/-- Subquandle `Q_C` of a profinite quandle `Q` given by the union of `ProfiniteInn Q`-orbits of
elements of `C : Set Q`. -/
def profiniteInnOrbitSubquandle {Q : Type u} [Quandle Q] [TopologicalSpace Q]
    [IsProfiniteQuandle Q] (C : Set Q) : Subquandle Q where
  carrier := { y : Q | ∃ c ∈ C, ∃ g : ProfiniteInn Q, rProfiniteInnSmul c g = y }
  act_mem' {a _} _ hb := by
    obtain ⟨c, hc, g, rfl⟩ := hb
    refine ⟨c, hc, g * profiniteSymmInn a, ?_⟩
    rw [rProfiniteInnSmul_mul, rProfiniteInnSmul_profiniteSymmInn, rAct_def]
  invAct_mem' {a _} _ hb := by
    obtain ⟨c, hc, g, rfl⟩ := hb
    refine ⟨c, hc, g * (profiniteSymmInn a)⁻¹, ?_⟩
    rw [rProfiniteInnSmul_mul, rProfiniteInnSmul_profiniteSymmInn_inv, rInvAct_def]

/-- Underlying set of `profiniteInnOrbitSubquandle C`. -/
@[simp] theorem coe_profiniteInnOrbitSubquandle {Q : Type u} [Quandle Q] [TopologicalSpace Q]
    [IsProfiniteQuandle Q] (C : Set Q) :
    (profiniteInnOrbitSubquandle C : Set Q) =
      { y : Q | ∃ c ∈ C, ∃ g : ProfiniteInn Q, rProfiniteInnSmul c g = y } := rfl

/-- Membership characterization for `profiniteInnOrbitSubquandle C`. -/
@[simp, grind =] theorem mem_profiniteInnOrbitSubquandle {Q : Type u} [Quandle Q]
    [TopologicalSpace Q] [IsProfiniteQuandle Q] {C : Set Q} {y : Q} :
    y ∈ profiniteInnOrbitSubquandle C ↔
      ∃ c ∈ C, ∃ g : ProfiniteInn Q, rProfiniteInnSmul c g = y := Iff.rfl

/-- Every element of `C` lies in `profiniteInnOrbitSubquandle C`. -/
theorem subset_profiniteInnOrbitSubquandle {Q : Type u} [Quandle Q] [TopologicalSpace Q]
    [IsProfiniteQuandle Q] (C : Set Q) :
    C ⊆ (profiniteInnOrbitSubquandle C : Set Q) :=
  fun c hc ↦ ⟨c, hc, 1, rProfiniteInnSmul_one c⟩

/-- `profiniteInnOrbitSubquandle C` is invariant under the right action of `ProfiniteInn Q`. -/
theorem rProfiniteInnSmul_mem_profiniteInnOrbitSubquandle {Q : Type u} [Quandle Q]
    [TopologicalSpace Q] [IsProfiniteQuandle Q] {C : Set Q} {y : Q}
    (hy : y ∈ profiniteInnOrbitSubquandle C) (g : ProfiniteInn Q) :
    rProfiniteInnSmul y g ∈ profiniteInnOrbitSubquandle C := by
  obtain ⟨c, hc, k, rfl⟩ := hy
  exact ⟨c, hc, k * g, rProfiniteInnSmul_mul c k g⟩

/-- Every `RightInn Q`-orbit union is contained in the corresponding `ProfiniteInn Q`-orbit
union. -/
theorem rightInnOrbitSubquandle_le_profiniteInnOrbitSubquandle {Q : Type u} [Quandle Q]
    [TopologicalSpace Q] [IsProfiniteQuandle Q] (C : Set Q) :
    rightInnOrbitSubquandle C ≤ profiniteInnOrbitSubquandle C := by
  rintro _ ⟨c, hc, g, rfl⟩
  exact ⟨c, hc, toProfiniteInn g, rProfiniteInnSmul_toProfiniteInn c g⟩

/-- Presentation of `profiniteInnOrbitSubquandle C` as the image of `C ×ˢ Set.univ` under
`rProfiniteInnSmul`. -/
theorem coe_profiniteInnOrbitSubquandle_eq_image {Q : Type u} [Quandle Q] [TopologicalSpace Q]
    [IsProfiniteQuandle Q] (C : Set Q) :
    (profiniteInnOrbitSubquandle C : Set Q) =
      (fun p : Q × ProfiniteInn Q ↦ rProfiniteInnSmul p.1 p.2) '' (C ×ˢ Set.univ) := by
  ext y
  constructor
  · rintro ⟨c, hc, g, rfl⟩
    exact ⟨(c, g), ⟨hc, trivial⟩, rfl⟩
  · rintro ⟨⟨c, g⟩, ⟨hc, _⟩, rfl⟩
    exact ⟨c, hc, g, rfl⟩

/-- If `C` is compact in a profinite quandle `Q`, then `profiniteInnOrbitSubquandle C` is
compact. -/
theorem isCompact_profiniteInnOrbitSubquandle {Q : Type u} [Quandle Q] [TopologicalSpace Q]
    [IsProfiniteQuandle Q] {C : Set Q} (hC : IsCompact C) :
    IsCompact (profiniteInnOrbitSubquandle C : Set Q) := by
  rw [coe_profiniteInnOrbitSubquandle_eq_image]
  exact (hC.prod isCompact_univ).image continuous_rProfiniteInnSmul

/-- If `C` is compact in a profinite quandle `Q`, then `profiniteInnOrbitSubquandle C` is closed
in `Q`. -/
theorem isClosed_profiniteInnOrbitSubquandle {Q : Type u} [Quandle Q] [TopologicalSpace Q]
    [IsProfiniteQuandle Q] {C : Set Q} (hC : IsCompact C) :
    IsClosed (profiniteInnOrbitSubquandle C : Set Q) := by
  have _ : T2Space Q := IsProfiniteQuandle.t2Space
  exact (isCompact_profiniteInnOrbitSubquandle hC).isClosed

/-- For any compact subset `C` of a profinite quandle `Q`, the orbit-union subquandle
`profiniteInnOrbitSubquandle C` is a profinite quandle. -/
theorem isProfiniteQuandle_profiniteInnOrbitSubquandle {Q : Type u} [Quandle Q]
    [TopologicalSpace Q] [IsProfiniteQuandle Q] {C : Set Q} (hC : IsCompact C) :
    IsProfiniteQuandle (profiniteInnOrbitSubquandle C) :=
  (isProfiniteQuandle_subquandle_iff_isClosed (profiniteInnOrbitSubquandle C)).mpr
    (isClosed_profiniteInnOrbitSubquandle hC)

/-- For any compact subset `C` of a profinite quandle `Q`, `profiniteInnOrbitSubquandle C` equals
the topological closure of the algebraic orbit-union subquandle `rightInnOrbitSubquandle C`. -/
theorem subquandleTopologicalClosure_rightInnOrbitSubquandle {Q : Type u} [Quandle Q]
    [TopologicalSpace Q] [IsProfiniteQuandle Q] {C : Set Q} (hC : IsCompact C) :
    subquandleTopologicalClosure (rightInnOrbitSubquandle C) = profiniteInnOrbitSubquandle C := by
  refine le_antisymm
    (subquandleTopologicalClosure_minimal
      (rightInnOrbitSubquandle_le_profiniteInnOrbitSubquandle C)
      (isClosed_profiniteInnOrbitSubquandle hC)) ?_
  rintro _ ⟨c, hc, g, rfl⟩
  change rProfiniteInnSmul c g ∈ closure (rightInnOrbitSubquandle C : Set Q)
  rw [mem_closure_iff]
  intro U hU hcg
  have hN : (fun k : ProfiniteInn Q ↦ rProfiniteInnSmul c k) ⁻¹' U ∈ nhds g :=
    ((continuous_rProfiniteInnSmul_right c).isOpen_preimage U hU).mem_nhds hcg
  obtain ⟨_, ⟨k, rfl⟩, hkU⟩ := (denseRange_toProfiniteInn Q).inter_nhds_nonempty hN
  refine ⟨rInnSmul c k, ?_, ⟨c, hc, k, rfl⟩⟩
  simpa only [Set.mem_preimage, rProfiniteInnSmul_toProfiniteInn] using hkU

end OrbitSubquandles

/-! ### 7. Profinite Algebraic Connectedness and Topological Generation -/

section ProfiniteConnectedDefs

/-- A profinite quandle `Q` is (profinitely) algebraically connected if `Q` is nonempty and forms a
single orbit under the canonical continuous right action of `ProfiniteInn Q`. -/
def IsProfinitelyConnected (Q : Type u) [Quandle Q] [TopologicalSpace Q]
    [IsProfiniteQuandle Q] : Prop :=
  Nonempty Q ∧ ∀ x y : Q, ∃ g : ProfiniteInn Q, rProfiniteInnSmul x g = y

/-- Explicit unfolding of `IsProfinitelyConnected`. -/
theorem isProfinitelyConnected_def (Q : Type u) [Quandle Q] [TopologicalSpace Q]
    [IsProfiniteQuandle Q] :
    IsProfinitelyConnected Q =
      (Nonempty Q ∧ ∀ x y : Q, ∃ g : ProfiniteInn Q, rProfiniteInnSmul x g = y) := rfl

/-- Characterization of `IsProfinitelyConnected Q` via `profiniteInnOrbitSubquandle {q} = ⊤`. -/
theorem isProfinitelyConnected_iff_orbit (Q : Type u) [Quandle Q] [TopologicalSpace Q]
    [IsProfiniteQuandle Q] :
    IsProfinitelyConnected Q ↔
      Nonempty Q ∧ ∀ q : Q, profiniteInnOrbitSubquandle ({q} : Set Q) = ⊤ := by
  refine and_congr_right fun _ ↦ ⟨fun h q ↦ ?_, fun h x y ↦ ?_⟩
  · ext y; simp only [mem_profiniteInnOrbitSubquandle, Set.mem_singleton_iff, exists_eq_left,
      Subrack.mem_top, iff_true]
    exact h q y
  · have hy : y ∈ profiniteInnOrbitSubquandle ({x} : Set Q) := by rw [h x]; trivial
    simpa only [mem_profiniteInnOrbitSubquandle, Set.mem_singleton_iff, exists_eq_left] using hy

/-- Every algebraically connected profinite quandle is profinitely connected. -/
theorem IsAlgConnected.isProfinitelyConnected {Q : Type u} [Quandle Q] [TopologicalSpace Q]
    [IsProfiniteQuandle Q] (hQ : IsAlgConnected Q) : IsProfinitelyConnected Q :=
  ⟨hQ.1, fun x y ↦ let ⟨g, hg⟩ := hQ.2 x y; ⟨toProfiniteInn g, by
    rw [rProfiniteInnSmul_toProfiniteInn, hg]⟩⟩

/-- Invariance of `IsProfinitelyConnected` under topological quandle isomorphism. -/
theorem TopQuandleEquiv.isProfinitelyConnected_iff {Q₁ : Type u} {Q₂ : Type v}
    [Quandle Q₁] [TopologicalSpace Q₁] [IsProfiniteQuandle Q₁]
    [Quandle Q₂] [TopologicalSpace Q₂] [IsProfiniteQuandle Q₂]
    (e : TopQuandleEquiv Q₁ Q₂) :
    IsProfinitelyConnected Q₁ ↔ IsProfinitelyConnected Q₂ := by
  refine ⟨fun ⟨⟨q₀⟩, htr⟩ ↦ ⟨⟨e q₀⟩, fun x y ↦ ?_⟩,
    fun ⟨⟨q₀⟩, htr⟩ ↦ ⟨⟨e.symm q₀⟩, fun x y ↦ ?_⟩⟩
  · obtain ⟨g, hg⟩ := htr (e.symm x) (e.symm y)
    refine ⟨ProfiniteInn.map e.toShelfHom e.surjective g, ?_⟩
    have hm := map_rProfiniteInnSmul e.toShelfHom e.continuous e.surjective (e.symm x) g
    change e (rProfiniteInnSmul (e.symm x) g) =
      rProfiniteInnSmul (e (e.symm x)) (ProfiniteInn.map e.toShelfHom e.surjective g) at hm
    rw [hg, e.apply_symm_apply, e.apply_symm_apply] at hm
    exact hm.symm
  · obtain ⟨g, hg⟩ := htr (e x) (e y)
    refine ⟨ProfiniteInn.map e.symm.toShelfHom e.symm.surjective g, ?_⟩
    have hm := map_rProfiniteInnSmul e.symm.toShelfHom e.continuous_symm e.symm.surjective (e x) g
    change e.symm (rProfiniteInnSmul (e x) g) =
      rProfiniteInnSmul (e.symm (e x))
        (ProfiniteInn.map e.symm.toShelfHom e.symm.surjective g) at hm
    rw [hg, e.symm_apply_apply, e.symm_apply_apply] at hm
    exact hm.symm

/-- A subset `S` of a topological group `G` topologically generates `G` if the topological closure
of the subgroup generated by `S` equals `Set.univ`. -/
def TopologicallyGenerates {G : Type*} [Group G] [TopologicalSpace G] (S : Set G) : Prop :=
  closure (Subgroup.closure S : Set G) = Set.univ

/-- Explicit unfolding of `TopologicallyGenerates`. -/
theorem topologicallyGenerates_def {G : Type*} [Group G] [TopologicalSpace G] (S : Set G) :
    TopologicallyGenerates S = (closure (Subgroup.closure S : Set G) = Set.univ) := rfl

/-- `TopologicallyGenerates S` holds iff `Subgroup.closure S` is dense in `G`. -/
@[simp, grind =] theorem topologicallyGenerates_iff_dense {G : Type*} [Group G]
    [TopologicalSpace G] (S : Set G) :
    TopologicallyGenerates S ↔ Dense (Subgroup.closure S : Set G) :=
  dense_iff_closure_eq.symm

end ProfiniteConnectedDefs

end Papers.arxiv_2406_15387
