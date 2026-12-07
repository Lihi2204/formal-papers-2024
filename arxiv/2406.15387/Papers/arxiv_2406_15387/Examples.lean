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

public import PaperLib.Combinatorics.SimpleGraph.MetricBall
public import PaperLib.Combinatorics.SimpleGraph.RootedTreeAut
public import Mathlib.FieldTheory.Galois.Profinite
public import Mathlib.FieldTheory.IsSepClosed
public import Mathlib.NumberTheory.Padics.PadicIntegers
public import Mathlib.NumberTheory.Padics.RingHoms
public import Mathlib.RingTheory.AlgebraicIndependent.TranscendenceBasis
public import Mathlib.Topology.Algebra.Category.ProfiniteGrp.Completion
public import Mathlib.Topology.Compactification.OnePoint.Basic
public import Papers.arxiv_2406_15387.Basic
public import Papers.arxiv_2406_15387.InverseSystem
public import TauCeti.NumberTheory.Padics.InverseLimit
public import TauCeti.Topology.Algebra.Group.Profinite.ZHat.Ring

/-!
# Examples of Profinite Groups, Profinite Quandles, and Stone Topological Quandles

Formalization of the concrete profinite quandle, profinite group, and non-profinite Stone
topological quandle examples from Sections 3.1 and 3.2 of Byard, Cai, Jones, Vuong, and Yetter,
*On Profinite Quandles* (`arXiv:2406.15387v2`), proved under standard Lean axioms.

## Main declarations

- `instIsTopologicalQuandleRightConj`, `instIsTopologicalQuandleConj`, `rightConjTopEquivConj`,
  `GroupInverseSystem.rightConjSystem`, `GroupInverseSystem.rightConjLimitEquiv`,
  `GroupInverseSystem.conjSystem`, `GroupInverseSystem.conjLimitEquiv`,
  `adconjLimitHomEquiv`, `instIsProfiniteQuandleRightConj`, `instIsProfiniteQuandleConj`:
  conjugation quandles of topological and profinite groups, inverse-limit preservation, and
  compatibility with the left adjoint `Adconj`.
- `instTopologicalSpaceAddCore`, `addCoreHomeomorph`, `instIsTopologicalQuandleAddCore`,
  `AddGroupInverseSystem.addCoreSystem`, `AddGroupInverseSystem.addCoreLimitEquiv`,
  `adTakLimitHomEquiv`, `instIsProfiniteQuandleAddCore`,
  `isProfiniteQuandle_and_isInvolutory_addCore`: Takasaki core quandles of topological and
  profinite additive groups, inverse-limit preservation, and profinite kei structure.
- `padicIntZModSystem`, `padicIntContinuousAddEquivLimit`, `instIsProfiniteAddGroupPadicInt`,
  `isProfiniteQuandle_addCore_padicInt`: the `p`-adic integers `ℤ_[p]` as the inverse limit of
  `ℤ / p^(n + 1) ℤ` and as a profinite abelian group, together with `Quandle.AddCore ℤ_[p]`.
- `instIsProfiniteGroupZHat`, `instIsProfiniteAddGroupAdditiveZHat`,
  `instIsProfiniteAddGroupIntCompletion`: profiniteness of the profinite integers `ℤ̂` in both
  multiplicative (`TauCeti.zHat`) and additive presentations.
- `instIsProfiniteGroupGal`, `AbsoluteGaloisGroup`, `isGalois_separableClosure`,
  `instIsProfiniteGroupAbsoluteGaloisGroup`, `isAlgClosed_separableClosure_of_perfectField`,
  `separableClosure_eq_top_of_perfectField`, `imperfect_field_prime_char_and_pos_trdeg`:
  profiniteness of Galois groups and the absolute Galois group `Gal(K_sep / K)`, together with the
  characterization of separable closures of perfect fields and positive characteristic / positive
  transcendence degree of imperfect fields.
- `instTopologicalSpaceRootedTreeAut`, `isTree_induce_metricBall`, `rootedTreeBallAutSystem`,
  `rootedTreeBallAutEquivLimit`, `instIsProfiniteGroupRootedTreeAut`,
  `hasseIntNegAut`, `instNontrivialRootedTreeAutHasseInt`: pointwise-convergence topology,
  finite metric-ball inverse system, and profiniteness of the automorphism group of any locally
  finite rooted tree, instantiated on the infinite rooted tree `(SimpleGraph.hasse ℤ, 0)`.
- `DavisQuandle`, `DavisQuandle.homeomorphSum`, `DavisQuandle.instQuandle`,
  `DavisQuandle.instIsTopologicalQuandle`, `not_isProfiniteQuandle_davisQuandle`,
  `DavisModQuandle`, `davisQuotHom`, `isResiduallyFiniteQuandle_davisQuandle`,
  `not_isOpen_singleton_davisInfty`, `not_continuous_davisQuotHom`: Ariel Davis's Stone
  topological quandle `ℤ_* ⊔ {s}`, its residual finiteness via finite modular quotients with
  discontinuous projections, and proof that it is not a profinite quandle.

## Source correspondence

- `main.tex` (`arXiv:2406.15387v2`, Section 3.1, lines 801–827):
  conjugation quandles of profinite groups (lines 801–803), Takasaki quandles of profinite abelian
  groups (lines 805–807), `p`-adic integers `ℤ_[p]` (lines 811–815, `\label{p-adics}`), profinite
  completion `ℤ̂` (lines 817–819), absolute Galois group `G_K = Gal(K_sep / K)` and perfect /
  imperfect field recall (lines 821–823), and automorphism group of a locally finite rooted tree
  (lines 825–827).
- `main.tex` (`arXiv:2406.15387v2`, Section 3.2, lines 849–860):
  Ariel Davis's non-profinite Stone topological quandle `ℤ_* ⊔ {s}` and its finite quotients.
-/

@[expose] public section

open scoped Quandles Topology

namespace Papers.arxiv_2406_15387

universe u v w

private theorem continuous_bot_comp {X Y A B : Type*}
    [tX : TopologicalSpace X] [tY : TopologicalSpace Y] {g : X → Y} {f : Y → A} (e : A → B)
    (hf : @Continuous Y A tY ⊥ f) (hg : Continuous g) :
    @Continuous X B tX ⊥ (fun x ↦ e (f (g x))) :=
  (@continuous_def X B tX ⊥ _).mpr fun U _ ↦
    hg.isOpen_preimage _ ((@continuous_def Y A tY ⊥ f).mp hf (e ⁻¹' U) trivial)

private theorem continuous_bot_map {X A B : Type*} [tX : TopologicalSpace X] {f : X → A}
    (e : A → B) (hf : @Continuous X A tX ⊥ f) : @Continuous X B tX ⊥ (fun x ↦ e (f x)) :=
  continuous_bot_comp e hf continuous_id

/-! ### 1. Conjugation Quandles of Topological and Profinite Groups -/

section ConjugationQuandles

/-- Right conjugation `RightConj G` on a topological group `G` is a topological quandle. -/
instance instIsTopologicalQuandleRightConj {G : Type*} [Group G] [TopologicalSpace G]
    [IsTopologicalGroup G] : IsTopologicalQuandle (RightConj G) where
  continuous_act := by
    rw [continuous_induced_rng]
    have hv : Continuous (RightConj.val : RightConj G → G) := continuous_induced_dom
    exact (((hv.comp continuous_fst).inv.mul (hv.comp continuous_snd)).mul
      (hv.comp continuous_fst))
  continuous_invAct := by
    rw [continuous_induced_rng]
    have hv : Continuous (RightConj.val : RightConj G → G) := continuous_induced_dom
    exact (((hv.comp continuous_fst).mul (hv.comp continuous_snd)).mul
      (hv.comp continuous_fst).inv)

/-- Left conjugation `Quandle.Conj G` on a topological group `G` is a topological quandle. -/
instance instIsTopologicalQuandleConj {G : Type*} [Group G] [TopologicalSpace G]
    [IsTopologicalGroup G] : IsTopologicalQuandle (Quandle.Conj G) where
  continuous_act :=
    ((continuous_fst (X := G) (Y := G)).mul continuous_snd).mul
      (continuous_fst (X := G) (Y := G)).inv
  continuous_invAct :=
    ((continuous_fst (X := G) (Y := G)).inv.mul continuous_snd).mul
      (continuous_fst (X := G) (Y := G))

/-- Canonical topological quandle isomorphism `RightConj G ≃ Quandle.Conj G` via `x ↦ x.val⁻¹`. -/
def rightConjTopEquivConj (G : Type*) [Group G] [TopologicalSpace G] [IsTopologicalGroup G] :
    TopQuandleEquiv (RightConj G) (Quandle.Conj G) :=
  { rightConjEquivConj G, (RightConj.homeomorph G).trans (Homeomorph.inv G) with }

/-- Evaluation of `rightConjTopEquivConj G`. -/
@[simp, grind =] theorem rightConjTopEquivConj_apply {G : Type*} [Group G] [TopologicalSpace G]
    [IsTopologicalGroup G] (x : RightConj G) :
    rightConjTopEquivConj G x = (x.val⁻¹ : Quandle.Conj G) := rfl

/-- Evaluation of `(rightConjTopEquivConj G).symm`. -/
@[simp, grind =] theorem rightConjTopEquivConj_symm_apply {G : Type*} [Group G]
    [TopologicalSpace G] [IsTopologicalGroup G] (g : Quandle.Conj G) :
    (rightConjTopEquivConj G).symm g = RightConj.ofVal (g : G)⁻¹ := rfl

/-- Every topological group isomorphism `G ≃ₜ* H` induces a topological quandle isomorphism
`RightConj G ≃ RightConj H`. -/
def RightConj.topMapEquiv {G H : Type*} [Group G] [TopologicalSpace G]
    [Group H] [TopologicalSpace H] (e : G ≃ₜ* H) :
    TopQuandleEquiv (RightConj G) (RightConj H) :=
  { RightConj.mapEquiv e.toMulEquiv,
    (RightConj.homeomorph G).trans (e.toHomeomorph.trans (RightConj.homeomorph H).symm) with }

/-- Evaluation of `RightConj.topMapEquiv e`. -/
@[simp, grind =] theorem RightConj.topMapEquiv_apply {G H : Type*} [Group G] [TopologicalSpace G]
    [Group H] [TopologicalSpace H] (e : G ≃ₜ* H) (x : RightConj G) :
    RightConj.topMapEquiv e x = RightConj.ofVal (e x.val) := rfl

/-- Every topological group isomorphism `G ≃ₜ* H` induces a topological quandle isomorphism
`Quandle.Conj G ≃ Quandle.Conj H`. -/
def conjTopMapEquiv {G H : Type*} [Group G] [TopologicalSpace G]
    [Group H] [TopologicalSpace H] (e : G ≃ₜ* H) :
    TopQuandleEquiv (Quandle.Conj G) (Quandle.Conj H) where
  toFun := e
  invFun := e.symm
  left_inv := e.left_inv
  right_inv := e.right_inv
  map_act' := by
    intro x y
    change e (x * y * x⁻¹) = e x * e y * (e x)⁻¹
    simp [map_mul, map_inv]
  continuous_toFun := e.continuous
  continuous_invFun := e.symm.continuous

/-- Evaluation of `conjTopMapEquiv e`. -/
@[simp, grind =] theorem conjTopMapEquiv_apply {G H : Type*} [Group G] [TopologicalSpace G]
    [Group H] [TopologicalSpace H] (e : G ≃ₜ* H) (x : Quandle.Conj G) :
    conjTopMapEquiv e x = (e x : Quandle.Conj H) := rfl

namespace GroupInverseSystem
variable {Λ : Type u} [PartialOrder Λ] (S : GroupInverseSystem.{u, v} Λ)

/-- Inverse system of right conjugation quandles `RightConj (S.obj α)` associated to `S`. -/
def rightConjSystem : QuandleInverseSystem.{u, v} Λ where
  obj α := RightConj (S.obj α)
  map {_ _} h := RightConj.map (S.map h)
  map_refl α := by rw [S.map_refl α, RightConj.map_id]
  map_trans {_ _ _} hαβ hβδ := by rw [← S.map_trans hαβ hβδ, RightConj.map_comp]

/-- Finiteness of each component of `S.rightConjSystem` when `S` has finite components. -/
instance instFiniteRightConjSystemObj [∀ α, Finite (S.obj α)] (α : Λ) :
    Finite (S.rightConjSystem.obj α) := by
  dsimp [rightConjSystem]
  infer_instance

/-- Canonical topological quandle isomorphism `RightConj S.Limit ≃ S.rightConjSystem.Limit`
witnessing that `RightConj` preserves inverse limits. -/
def rightConjLimitEquiv : TopQuandleEquiv (RightConj S.Limit) S.rightConjSystem.Limit where
  toFun x := ⟨fun α ↦ RightConj.ofVal (x.val α),
    by intro _ _ h; exact congrArg RightConj.ofVal (x.val.2 h)⟩
  invFun q := RightConj.ofVal ⟨fun α ↦ (q α).val,
    by intro _ _ h; exact congrArg RightConj.val (q.2 h)⟩
  left_inv := by intro _; exact RightConj.ext (Limit.ext fun _ ↦ rfl)
  right_inv := by intro _; exact QuandleInverseSystem.Limit.ext fun _ ↦ rfl
  map_act' := by intro _ _; exact QuandleInverseSystem.Limit.ext fun _ ↦ rfl
  continuous_toFun := by
    let _ : ∀ α : Λ, TopologicalSpace (S.rightConjSystem.obj α) := fun _ ↦ ⊥
    refine continuous_induced_rng.mpr (continuous_pi fun α ↦ ?_)
    exact continuous_bot_comp RightConj.ofVal (S.continuous_proj α)
      (RightConj.homeomorph S.Limit).continuous
  continuous_invFun := by
    refine (RightConj.homeomorph S.Limit).symm.continuous.comp ?_
    let _ : ∀ α : Λ, TopologicalSpace (S.obj α) := fun _ ↦ ⊥
    refine continuous_induced_rng.mpr (continuous_pi fun α ↦ ?_)
    exact continuous_bot_map RightConj.val (S.rightConjSystem.continuous_proj α)

/-- Coordinate evaluation of `S.rightConjLimitEquiv`. -/
@[simp, grind =] theorem rightConjLimitEquiv_apply (x : RightConj S.Limit) (α : Λ) :
    S.rightConjLimitEquiv x α = RightConj.ofVal (x.val α) := rfl

/-- Inverse system of left conjugation quandles `Quandle.Conj (S.obj α)` associated to `S`. -/
def conjSystem : QuandleInverseSystem.{u, v} Λ where
  obj α := Quandle.Conj (S.obj α)
  map {_ _} h := Quandle.Conj.map (S.map h)
  map_refl α := by ext x; exact S.map_refl_apply α x
  map_trans {_ _ _} hαβ hβδ := by ext x; exact S.map_trans_apply hαβ hβδ x

/-- Finiteness of each component of `S.conjSystem` when `S` has finite components. -/
instance instFiniteConjSystemObj [∀ α, Finite (S.obj α)] (α : Λ) :
    Finite (S.conjSystem.obj α) := by
  dsimp [conjSystem]
  infer_instance

/-- Canonical topological quandle isomorphism `Quandle.Conj S.Limit ≃ S.conjSystem.Limit`
witnessing that `Quandle.Conj` preserves inverse limits. -/
def conjLimitEquiv : TopQuandleEquiv (Quandle.Conj S.Limit) S.conjSystem.Limit where
  toFun g := ⟨fun α ↦ (g : S.Limit) α, by intro _ _ h; exact (g : S.Limit).2 h⟩
  invFun q := (⟨fun α ↦ q α, by intro _ _ h; exact q.2 h⟩ : S.Limit)
  left_inv := by intro _; exact Limit.ext fun _ ↦ rfl
  right_inv := by intro _; exact QuandleInverseSystem.Limit.ext fun _ ↦ rfl
  map_act' := by intro _ _; exact QuandleInverseSystem.Limit.ext fun _ ↦ rfl
  continuous_toFun := by
    let _ : ∀ α : Λ, TopologicalSpace (S.conjSystem.obj α) := fun _ ↦ ⊥
    exact continuous_induced_rng.mpr (continuous_pi fun α ↦ S.continuous_proj α)
  continuous_invFun := by
    let _ : ∀ α : Λ, TopologicalSpace (S.obj α) := fun _ ↦ ⊥
    exact continuous_induced_rng.mpr (continuous_pi fun α ↦ S.conjSystem.continuous_proj α)

/-- Coordinate evaluation of `S.conjLimitEquiv`. -/
@[simp, grind =] theorem conjLimitEquiv_apply (g : Quandle.Conj S.Limit) (α : Λ) :
    S.conjLimitEquiv g α = ((g : S.Limit) α : Quandle.Conj (S.obj α)) := rfl

end GroupInverseSystem

/-- Adjunction bridge `(Adconj Q →* S.Limit) ≃ (Q →◃ S.rightConjSystem.Limit)` expressing limit
preservation of `RightConj` via its left adjoint `Adconj`. -/
def adconjLimitHomEquiv {Λ : Type u} [PartialOrder Λ] (Q : Type w) [Quandle Q]
    (S : GroupInverseSystem.{u, v} Λ) :
    (Adconj Q →* S.Limit) ≃ (Q →◃ S.rightConjSystem.Limit) :=
  (adconjHomEquiv Q S.Limit).trans
    { toFun := fun f ↦ S.rightConjLimitEquiv.toShelfEquiv.toShelfHom.comp f
      invFun := fun g ↦ S.rightConjLimitEquiv.symm.toShelfEquiv.toShelfHom.comp g
      left_inv := fun f ↦ DFunLike.ext _ _ fun x ↦ S.rightConjLimitEquiv.symm_apply_apply (f x)
      right_inv := fun g ↦ DFunLike.ext _ _ fun x ↦ S.rightConjLimitEquiv.apply_symm_apply (g x) }

/-- Right conjugation quandle `RightConj G` of any profinite group `G` is a profinite quandle. -/
instance instIsProfiniteQuandleRightConj {G : Type u} [Group G] [TopologicalSpace G]
    [h : IsProfiniteGroup G] : IsProfiniteQuandle (RightConj G) :=
  ⟨by obtain ⟨Λ, instPO, instDir, instNe, S, instFin, ⟨e⟩⟩ := h.exists_limit_equiv
      exact ⟨Λ, instPO, instDir, instNe, S.rightConjSystem, inferInstance,
        ⟨(RightConj.topMapEquiv e).trans S.rightConjLimitEquiv⟩⟩⟩

/-- Left conjugation quandle `Quandle.Conj G` of any profinite group `G` is a profinite quandle. -/
instance instIsProfiniteQuandleConj {G : Type u} [Group G] [TopologicalSpace G]
    [h : IsProfiniteGroup G] : IsProfiniteQuandle (Quandle.Conj G) :=
  ⟨by obtain ⟨Λ, instPO, instDir, instNe, S, instFin, ⟨e⟩⟩ := h.exists_limit_equiv
      exact ⟨Λ, instPO, instDir, instNe, S.conjSystem, inferInstance,
        ⟨(conjTopMapEquiv e).trans S.conjLimitEquiv⟩⟩⟩

end ConjugationQuandles

/-! ### 2. Takasaki Quandles of Topological and Profinite Abelian Groups -/

section TakasakiQuandles

/-- Topology on `Quandle.AddCore A` induced from `A` via `Quandle.AddCore.val`. -/
scoped instance instTopologicalSpaceAddCore {A : Type*} [TopologicalSpace A] :
    TopologicalSpace (Quandle.AddCore A) :=
  TopologicalSpace.induced Quandle.AddCore.val inferInstance

/-- Canonical homeomorphism `Quandle.AddCore A ≃ₜ A`. -/
def addCoreHomeomorph (A : Type*) [TopologicalSpace A] : Quandle.AddCore A ≃ₜ A where
  toEquiv := Quandle.AddCore.equiv A
  continuous_toFun := continuous_induced_dom
  continuous_invFun := continuous_induced_rng.mpr continuous_id

/-- Evaluation of `addCoreHomeomorph A`. -/
@[simp, grind =] theorem addCoreHomeomorph_apply {A : Type*} [TopologicalSpace A]
    (x : Quandle.AddCore A) : addCoreHomeomorph A x = x.val := rfl

/-- Evaluation of `(addCoreHomeomorph A).symm`. -/
@[simp, grind =] theorem addCoreHomeomorph_symm_apply {A : Type*} [TopologicalSpace A] (a : A) :
    (addCoreHomeomorph A).symm a = Quandle.AddCore.ofVal a := rfl

/-- For any topological additive group `A`, `Quandle.AddCore A` is a topological quandle. -/
instance instIsTopologicalQuandleAddCore {A : Type*} [AddGroup A] [TopologicalSpace A]
    [IsTopologicalAddGroup A] : IsTopologicalQuandle (Quandle.AddCore A) where
  continuous_act := by
    rw [continuous_induced_rng]
    have hv : Continuous (Quandle.AddCore.val : Quandle.AddCore A → A) := continuous_induced_dom
    exact ((hv.comp continuous_fst).sub (hv.comp continuous_snd)).add (hv.comp continuous_fst)
  continuous_invAct := by
    rw [continuous_induced_rng]
    have hv : Continuous (Quandle.AddCore.val : Quandle.AddCore A → A) := continuous_induced_dom
    exact ((hv.comp continuous_fst).sub (hv.comp continuous_snd)).add (hv.comp continuous_fst)

/-- Every topological additive group isomorphism `A ≃ₜ+ B` induces a topological quandle
isomorphism `Quandle.AddCore A ≃ Quandle.AddCore B`. -/
def addCoreTopMapEquiv {A B : Type*} [AddGroup A] [TopologicalSpace A]
    [AddGroup B] [TopologicalSpace B] (e : A ≃ₜ+ B) :
    TopQuandleEquiv (Quandle.AddCore A) (Quandle.AddCore B) :=
  { Quandle.AddCore.mapEquiv e.toAddEquiv,
    (addCoreHomeomorph A).trans (e.toHomeomorph.trans (addCoreHomeomorph B).symm) with }

/-- Evaluation of `addCoreTopMapEquiv e`. -/
@[simp, grind =] theorem addCoreTopMapEquiv_apply {A B : Type*} [AddGroup A] [TopologicalSpace A]
    [AddGroup B] [TopologicalSpace B] (e : A ≃ₜ+ B) (x : Quandle.AddCore A) :
    addCoreTopMapEquiv e x = Quandle.AddCore.ofVal (e x.val) := rfl

namespace AddGroupInverseSystem
variable {Λ : Type u} [PartialOrder Λ] (S : AddGroupInverseSystem.{u, v} Λ)

/-- Coordinatewise `AddCommGroup` structure on `S.Limit` when all component operations commute,
extending `S.instAddGroupLimit` without introducing an `AddGroup` diamond. -/
@[instance_reducible]
def limitAddCommGroup (hcomm : ∀ (α : Λ) (x y : S.obj α), x + y = y + x) :
    AddCommGroup S.Limit :=
  { S.instAddGroupLimit with
    add_comm := fun a b ↦ Limit.ext fun α ↦ hcomm α (a α) (b α) }

/-- Inverse system of additive core / Takasaki quandles `Quandle.AddCore (S.obj α)`. -/
def addCoreSystem : QuandleInverseSystem.{u, v} Λ where
  obj α := Quandle.AddCore (S.obj α)
  map {_ _} h := Quandle.AddCore.map (S.map h)
  map_refl α := by rw [S.map_refl α, Quandle.AddCore.map_id]
  map_trans {_ _ _} hαβ hβδ := by rw [← S.map_trans hαβ hβδ, Quandle.AddCore.map_comp]

/-- Finiteness of each component of `S.addCoreSystem` when `S` has finite components. -/
instance instFiniteAddCoreSystemObj [∀ α, Finite (S.obj α)] (α : Λ) :
    Finite (S.addCoreSystem.obj α) := by
  dsimp [addCoreSystem]
  infer_instance

/-- Canonical topological quandle isomorphism `Quandle.AddCore S.Limit ≃ S.addCoreSystem.Limit`
witnessing that `Quandle.AddCore` preserves inverse limits. -/
def addCoreLimitEquiv : TopQuandleEquiv (Quandle.AddCore S.Limit) S.addCoreSystem.Limit where
  toFun x := ⟨fun α ↦ Quandle.AddCore.ofVal (x.val α),
    by intro _ _ h; exact congrArg Quandle.AddCore.ofVal (x.val.2 h)⟩
  invFun q := Quandle.AddCore.ofVal ⟨fun α ↦ (q α).val,
    by intro _ _ h; exact congrArg Quandle.AddCore.val (q.2 h)⟩
  left_inv := by intro _; exact Quandle.AddCore.ext (Limit.ext fun _ ↦ rfl)
  right_inv := by intro _; exact QuandleInverseSystem.Limit.ext fun _ ↦ rfl
  map_act' := by intro _ _; exact QuandleInverseSystem.Limit.ext fun _ ↦ rfl
  continuous_toFun := by
    let _ : ∀ α : Λ, TopologicalSpace (S.addCoreSystem.obj α) := fun _ ↦ ⊥
    refine continuous_induced_rng.mpr (continuous_pi fun α ↦ ?_)
    exact continuous_bot_comp Quandle.AddCore.ofVal (S.continuous_proj α)
      (addCoreHomeomorph S.Limit).continuous
  continuous_invFun := by
    refine (addCoreHomeomorph S.Limit).symm.continuous.comp ?_
    let _ : ∀ α : Λ, TopologicalSpace (S.obj α) := fun _ ↦ ⊥
    refine continuous_induced_rng.mpr (continuous_pi fun α ↦ ?_)
    exact continuous_bot_map Quandle.AddCore.val (S.addCoreSystem.continuous_proj α)

/-- Coordinate evaluation of `S.addCoreLimitEquiv`. -/
@[simp, grind =] theorem addCoreLimitEquiv_apply (x : Quandle.AddCore S.Limit) (α : Λ) :
    S.addCoreLimitEquiv x α = Quandle.AddCore.ofVal (x.val α) := rfl

end AddGroupInverseSystem

/-- Adjunction bridge `(AdTak Q →+ S.Limit) ≃ (Q →◃ S.addCoreSystem.Limit)` expressing limit
preservation of the Takasaki functor `Quandle.AddCore` on abelian groups via `AdTak`. -/
def adTakLimitHomEquiv {Λ : Type u} [PartialOrder Λ] (Q : Type w) [Quandle Q]
    (S : AddGroupInverseSystem.{u, v} Λ)
    (hcomm : ∀ (α : Λ) (x y : S.obj α), x + y = y + x) :
    (AdTak Q →+ S.Limit) ≃ (Q →◃ S.addCoreSystem.Limit) :=
  (@adTakHomEquiv Q _ S.Limit (S.limitAddCommGroup hcomm)).trans
    { toFun := fun f ↦ S.addCoreLimitEquiv.toShelfEquiv.toShelfHom.comp f
      invFun := fun g ↦ S.addCoreLimitEquiv.symm.toShelfEquiv.toShelfHom.comp g
      left_inv := fun f ↦ DFunLike.ext _ _ fun x ↦ S.addCoreLimitEquiv.symm_apply_apply (f x)
      right_inv := fun g ↦ DFunLike.ext _ _ fun x ↦ S.addCoreLimitEquiv.apply_symm_apply (g x) }

/-- The additive core / Takasaki quandle `Quandle.AddCore A` of any profinite additive group `A`
is a profinite quandle. -/
instance instIsProfiniteQuandleAddCore {A : Type u} [AddGroup A] [TopologicalSpace A]
    [h : IsProfiniteAddGroup A] : IsProfiniteQuandle (Quandle.AddCore A) :=
  ⟨by obtain ⟨Λ, instPO, instDir, instNe, S, instFin, ⟨e⟩⟩ := h.exists_limit_equiv
      exact ⟨Λ, instPO, instDir, instNe, S.addCoreSystem, inferInstance,
        ⟨(addCoreTopMapEquiv e).trans S.addCoreLimitEquiv⟩⟩⟩

/-- For any profinite abelian group `A`, the Takasaki quandle `Quandle.AddCore A` is a profinite
kei (a profinite involutory quandle). -/
theorem isProfiniteQuandle_and_isInvolutory_addCore (A : Type u) [AddCommGroup A]
    [TopologicalSpace A] [IsProfiniteAddGroup A] :
    IsProfiniteQuandle (Quandle.AddCore A) ∧ Rack.IsInvolutory (Quandle.AddCore A) :=
  ⟨inferInstance, Rack.isInvolutory_addCore⟩

end TakasakiQuandles

/-! ### 3. The `p`-adic Integers `ℤ_[p]` -/

section PadicIntegers

/-- Explicit `ℕ`-indexed inverse system `ℤ / p ℤ ← ℤ / p^2 ℤ ← ℤ / p^3 ℤ ← ⋯` of finite cyclic
additive groups `ZMod (p ^ (n + 1))` with canonical reduction homomorphisms. -/
def padicIntZModSystem (p : ℕ) : AddGroupInverseSystem.{0, 0} ℕ where
  obj n := ZMod (p ^ (n + 1))
  map {m n} h :=
    (ZMod.castHom (pow_dvd_pow p (Nat.add_le_add_right h 1)) (ZMod (p ^ (m + 1)))).toAddMonoidHom
  map_refl n := by ext x; simp
  map_trans {k m n} hkm hmn := by
    ext x
    exact DFunLike.congr_fun
      (RingHom.ext_zmod
        ((ZMod.castHom (pow_dvd_pow p (Nat.add_le_add_right hkm 1)) (ZMod (p ^ (k + 1)))).comp
          (ZMod.castHom (pow_dvd_pow p (Nat.add_le_add_right hmn 1)) (ZMod (p ^ (m + 1)))))
        (ZMod.castHom (pow_dvd_pow p (Nat.add_le_add_right (hkm.trans hmn) 1))
          (ZMod (p ^ (k + 1))))) x

/-- Every component `ZMod (p ^ (n + 1))` of `padicIntZModSystem p` is finite for `p ≠ 0`. -/
instance instFinitePadicIntZModSystemObj (p : ℕ) [NeZero p] (n : ℕ) :
    Finite ((padicIntZModSystem p).obj n) :=
  inferInstanceAs (Finite (ZMod (p ^ (n + 1))))

/-- Re-indexes a compatible thread in `(padicIntZModSystem p).Limit` into `PadicInt.inverseLimit p`
by inserting the unique `ZMod (p ^ 0)` residue at index `0`. -/
def padicIntLimitToInverseLimit (p : ℕ) (y : (padicIntZModSystem p).Limit) :
    PadicInt.inverseLimit p :=
  ⟨fun k ↦ match k with
    | 0 => 0
    | n + 1 => y n,
   by
     refine PadicInt.mem_inverseLimit_iff.mpr fun m k h ↦ ?_
     cases m with
     | zero =>
       have hsub : Subsingleton (ZMod (p ^ 0)) := by rw [pow_zero]; infer_instance
       exact hsub.elim _ _
     | succ m' =>
       cases k with
       | zero => omega
       | succ n' => exact (y.2 (Nat.le_of_succ_le_succ h)).symm⟩

/-- Explicit topological additive group isomorphism `ℤ_[p] ≃ₜ+ (padicIntZModSystem p).Limit`
realizing `ℤ_[p]` as the inverse limit of `ZMod (p ^ (n + 1))`. -/
noncomputable def padicIntContinuousAddEquivLimit (p : ℕ) [Fact p.Prime] :
    ℤ_[p] ≃ₜ+ (padicIntZModSystem p).Limit :=
  let f : ∀ n : ℕ, ℤ_[p] →+ (padicIntZModSystem p).obj n :=
    fun n ↦ (PadicInt.toZModPow (n + 1)).toAddMonoidHom
  have hf : ∀ ⦃m n : ℕ⦄ (h : m ≤ n),
      ((padicIntZModSystem p).map h).comp (f n) = f m := by
    intro m n h
    ext x
    exact PadicInt.cast_toZModPow (m + 1) (n + 1) (Nat.add_le_add_right h 1) x
  let φ : ℤ_[p] ≃+ (padicIntZModSystem p).Limit :=
    { toFun := (padicIntZModSystem p).liftHom f hf
      invFun := fun y ↦ PadicInt.fromInverseLimit p (padicIntLimitToInverseLimit p y)
      left_inv := by
        intro x
        refine PadicInt.ext_of_toZModPow.mp fun k ↦ ?_
        cases k with
        | zero =>
          have hsub : Subsingleton (ZMod (p ^ 0)) := by rw [pow_zero]; infer_instance
          exact hsub.elim _ _
        | succ n =>
          change ((PadicInt.toZModPow (n + 1)).comp (PadicInt.fromInverseLimit p))
              (padicIntLimitToInverseLimit p ((padicIntZModSystem p).liftHom f hf x)) =
            PadicInt.toZModPow (n + 1) x
          rw [PadicInt.toZModPow_fromInverseLimit, PadicInt.inverseLimit.proj_apply]
          rfl
      right_inv := by
        intro y
        ext n
        change ((PadicInt.toZModPow (n + 1)).comp (PadicInt.fromInverseLimit p))
            (padicIntLimitToInverseLimit p y) = y n
        rw [PadicInt.toZModPow_fromInverseLimit, PadicInt.inverseLimit.proj_apply]
        rfl
      map_add' := ((padicIntZModSystem p).liftHom f hf).map_add }
  have hcont : Continuous φ := by
    refine ((padicIntZModSystem p).continuous_liftHom_iff f hf).mpr fun n ↦ ?_
    change @Continuous ℤ_[p] (ZMod (p ^ (n + 1))) inferInstance ⊥ (PadicInt.toZModPow (n + 1))
    have htop : (inferInstance : TopologicalSpace (ZMod (p ^ (n + 1)))) = ⊥ :=
      DiscreteTopology.eq_bot
    rw [← htop]
    exact PadicInt.continuous_toZModPow (p := p) (n + 1)
  { toAddEquiv := φ
    continuous_toFun := hcont
    continuous_invFun := by
      exact (Continuous.homeoOfEquivCompactToT2 (f := φ.toEquiv) hcont).continuous_invFun }

/-- Coordinate evaluation of `padicIntContinuousAddEquivLimit p`. -/
@[simp, grind =] theorem padicIntContinuousAddEquivLimit_apply (p : ℕ) [Fact p.Prime]
    (x : ℤ_[p]) (n : ℕ) :
    padicIntContinuousAddEquivLimit p x n = PadicInt.toZModPow (n + 1) x := rfl

/-- For every prime `p`, the additive group of `p`-adic integers `ℤ_[p]` is a profinite additive
group. -/
instance instIsProfiniteAddGroupPadicInt (p : ℕ) [Fact p.Prime] : IsProfiniteAddGroup ℤ_[p] :=
  ⟨⟨ℕ, inferInstance, inferInstance, inferInstance, padicIntZModSystem p, inferInstance,
    ⟨padicIntContinuousAddEquivLimit p⟩⟩⟩

/-- For every prime `p`, the Takasaki quandle `Quandle.AddCore ℤ_[p]` is a profinite kei. -/
theorem isProfiniteQuandle_addCore_padicInt (p : ℕ) [Fact p.Prime] :
    IsProfiniteQuandle (Quandle.AddCore ℤ_[p]) ∧ Rack.IsInvolutory (Quandle.AddCore ℤ_[p]) :=
  isProfiniteQuandle_and_isInvolutory_addCore ℤ_[p]

end PadicIntegers

/-! ### 4. The Profinite Integers `ℤ̂` -/

section ProfiniteIntegers

/-- The multiplicative group of profinite integers `TauCeti.zHat` is a profinite group. -/
instance instIsProfiniteGroupZHat : IsProfiniteGroup TauCeti.zHat.{u} :=
  (isProfiniteGroup_iff _).mpr ⟨inferInstance, inferInstance, inferInstance⟩

/-- The additive group `Additive TauCeti.zHat` of profinite integers is a profinite additive group.
-/
instance instIsProfiniteAddGroupAdditiveZHat : IsProfiniteAddGroup (Additive TauCeti.zHat.{u}) :=
  (isProfiniteAddGroup_iff _).mpr ⟨inferInstance, inferInstance, inferInstance⟩

/-- The profinite completion `ProfiniteAddGrp.ProfiniteCompletion.completion (AddGrpCat.of ℤ)` of
the additive group `ℤ` is a profinite additive group. -/
instance instIsProfiniteAddGroupIntCompletion :
    IsProfiniteAddGroup (ProfiniteAddGrp.ProfiniteCompletion.completion (AddGrpCat.of ℤ)) :=
  (isProfiniteAddGroup_iff _).mpr ⟨inferInstance, inferInstance, inferInstance⟩

/-- The Takasaki quandle `Quandle.AddCore (Additive TauCeti.zHat)` of the profinite integers is a
profinite kei. -/
theorem isProfiniteQuandle_addCore_zHat :
    IsProfiniteQuandle (Quandle.AddCore (Additive TauCeti.zHat.{u})) ∧
      Rack.IsInvolutory (Quandle.AddCore (Additive TauCeti.zHat.{u})) :=
  isProfiniteQuandle_and_isInvolutory_addCore (Additive TauCeti.zHat.{u})

end ProfiniteIntegers

/-! ### 5. The Absolute Galois Group `G_K = Gal(K_sep / K)` -/

section AbsoluteGaloisGroup

/-- For any Galois field extension `L / K`, the Galois group `L ≃ₐ[K] L` equipped with the Krull
topology is a profinite group. -/
instance instIsProfiniteGroupGal {K L : Type*} [Field K] [Field L] [Algebra K L] [IsGalois K L] :
    IsProfiniteGroup (L ≃ₐ[K] L) :=
  (isProfiniteGroup_iff (L ≃ₐ[K] L)).mpr ⟨inferInstance, inferInstance, inferInstance⟩

/-- The absolute Galois group `Gal(K_sep / K)` of a field `K`, defined as the `K`-automorphism
group of its separable closure `SeparableClosure K` with the Krull topology. -/
abbrev AbsoluteGaloisGroup (K : Type*) [Field K] : Type _ :=
  SeparableClosure K ≃ₐ[K] SeparableClosure K

/-- The separable closure `SeparableClosure K` of any field `K` is a Galois extension of `K`. -/
theorem isGalois_separableClosure (K : Type*) [Field K] : IsGalois K (SeparableClosure K) :=
  inferInstance

/-- For every field `K`, the absolute Galois group `AbsoluteGaloisGroup K` is a profinite group. -/
instance instIsProfiniteGroupAbsoluteGaloisGroup (K : Type*) [Field K] :
    IsProfiniteGroup (AbsoluteGaloisGroup K) :=
  inferInstance

/-- For any perfect field `K`, its separable closure `SeparableClosure K` is algebraically closed.
-/
theorem isAlgClosed_separableClosure_of_perfectField (K : Type*) [Field K] [PerfectField K] :
    IsAlgClosed (SeparableClosure K) := by
  have _ : PerfectField (SeparableClosure K) :=
    (separableClosure.isAlgebraic K (AlgebraicClosure K)).perfectField
  exact inferInstance

/-- For any perfect field `K`, the separable closure of `K` inside `AlgebraicClosure K` equals the
entire algebraic closure `⊤`. -/
theorem separableClosure_eq_top_of_perfectField (K : Type*) [Field K] [PerfectField K] :
    separableClosure K (AlgebraicClosure K) = ⊤ :=
  (separableClosure.eq_top_iff K (AlgebraicClosure K)).mpr
    (IsAlgClosure.isAlgebraic (R := K) (K := AlgebraicClosure K)).isSeparable_of_perfectField

/-- Every imperfect field `K` has prime (positive) characteristic and strictly positive
transcendence degree over its prime subfield `⊥ : Subfield K`. -/
theorem imperfect_field_prime_char_and_pos_trdeg {K : Type*} [Field K] (hK : ¬ PerfectField K) :
    (ringChar K).Prime ∧ 0 < Algebra.trdeg (⊥ : Subfield K) K := by
  let p := ringChar K
  have hchar : CharP K p := ringChar.charP K
  have hp : p.Prime := by
    rcases CharP.char_is_prime_or_zero K p with hp | hp0
    · exact hp
    · rw [hp0] at hchar
      have : CharZero K := CharP.charP_to_charZero K
      exact (hK PerfectField.ofCharZero).elim
  refine ⟨hp, ?_⟩
  let _ : Fact p.Prime := ⟨hp⟩
  let φ : ZMod p →+* K := ZMod.castHom (dvd_refl p) K
  have hbot : (⊥ : Subfield K) ≤ φ.fieldRange := bot_le
  have _ : Finite (⊥ : Subfield K) :=
    Finite.of_injective (fun x : (⊥ : Subfield K) ↦ Classical.choose (hbot x.2)) fun x y hxy ↦
      Subtype.ext <| (Classical.choose_spec (hbot x.2)).symm.trans
        ((congrArg φ hxy).trans (Classical.choose_spec (hbot y.2)))
  have _ : PerfectField (⊥ : Subfield K) := PerfectField.ofFinite
  by_contra hle
  have hzero : Algebra.trdeg (⊥ : Subfield K) K = 0 := nonpos_iff_eq_zero.mp (not_lt.mp hle)
  obtain ⟨s, hs⟩ := exists_isTranscendenceBasis (⊥ : Subfield K) K
  have hemp : IsEmpty s := Cardinal.mk_eq_zero_iff.mp (hs.cardinalMk_eq_trdeg.trans hzero)
  have halg : Algebra.IsAlgebraic (⊥ : Subfield K) K := hs.isEmpty_iff_isAlgebraic.mp hemp
  exact hK halg.perfectField

end AbsoluteGaloisGroup

/-! ### 6. Automorphism Group of a Locally Finite Rooted Tree -/

section RootedTreeAutomorphisms

/-- Pointwise-convergence topology on the automorphism group `SimpleGraph.RootedTreeAut hG o` of a
rooted tree `(G, o)`, induced from `V → V` where `V` carries the discrete topology `⊥`. -/
scoped instance instTopologicalSpaceRootedTreeAut {V : Type*} {G : SimpleGraph V}
    (hG : G.IsTree) (o : V) : TopologicalSpace (SimpleGraph.RootedTreeAut hG o) :=
  TopologicalSpace.induced (fun e : SimpleGraph.RootedTreeAut hG o ↦ (⇑e : V → V))
    (@Pi.topologicalSpace V (fun _ ↦ V) (fun _ ↦ ⊥))

/-- On a rooted tree `(G, o)`, membership in `G.metricBall o n` is equivalent to
`G.vertexLength o v ≤ n`. -/
theorem mem_metricBall_iff_vertexLength_le {V : Type*} {G : SimpleGraph V} (hG : G.IsTree)
    {o v : V} {n : ℕ} : v ∈ G.metricBall o n ↔ G.vertexLength o v ≤ n := by
  rw [SimpleGraph.mem_metricBall_iff_exists_walk, SimpleGraph.vertexLength_def]
  exact ⟨fun ⟨p, hp⟩ ↦ (SimpleGraph.dist_le p).trans hp,
    fun h ↦ ⟨hG.uniquePath o v, (hG.uniquePath_length_eq_dist o v).le.trans h⟩⟩

/-- Every closed metric ball `G.metricBall o n` around the root `o` of a tree `G` is geodesically
convex. -/
theorem mem_metricBall_of_mem_uniquePath {V : Type*} {G : SimpleGraph V} (hG : G.IsTree)
    {o x y w : V} {n : ℕ} (hx : x ∈ G.metricBall o n) (hy : y ∈ G.metricBall o n)
    (hw : w ∈ (hG.uniquePath x y).support) : w ∈ G.metricBall o n := by
  classical
  rw [mem_metricBall_iff_vertexLength_le hG, SimpleGraph.vertexLength_def] at hx hy ⊢
  let q : G.Walk x y := (hG.uniquePath x o).append (hG.uniquePath o y)
  have hbp := q.support_bypass_subset_support ((hG.uniquePath_eq_of_isPath q.bypass_isPath) ▸ hw)
  rcases (SimpleGraph.Walk.mem_support_append_iff _ _).mp hbp with hwx | hwy
  · rw [← hG.uniquePath_reverse o x, SimpleGraph.Walk.support_reverse, List.mem_reverse] at hwx
    have hadd := hG.dist_add_dist_eq_of_mem_uniquePath_support hwx
    omega
  · have hadd := hG.dist_add_dist_eq_of_mem_uniquePath_support hwy
    omega

/-- For every `n : ℕ`, the induced subgraph `G.induce (G.metricBall o n)` on the closed `n`-ball
around `o` in a tree `G` is itself a tree. -/
theorem isTree_induce_metricBall {V : Type*} {G : SimpleGraph V} (hG : G.IsTree) (o : V) (n : ℕ) :
    (G.induce (G.metricBall o n)).IsTree := by
  have _ : Nonempty (G.metricBall o n) := ⟨⟨o, G.self_mem_metricBall o n⟩⟩
  exact ⟨⟨fun x y ↦ ⟨(hG.uniquePath x.1 y.1).induce (G.metricBall o n)
      fun _ hw ↦ mem_metricBall_of_mem_uniquePath hG x.2 y.2 hw⟩⟩,
    hG.isAcyclic.comap (SimpleGraph.Embedding.induce _).toHom Subtype.val_injective⟩

/-- Root vertex `⟨o, ...⟩` of the `n`-ball tree `G.induce (G.metricBall o n)`. -/
def metricBallRoot {V : Type*} (G : SimpleGraph V) (o : V) (n : ℕ) : G.metricBall o n :=
  ⟨o, G.self_mem_metricBall o n⟩

private theorem length_walk_induce_ball {V : Type*} {G : SimpleGraph V} {s : Set V} {a b : V}
    (w : G.Walk a b) (hw : ∀ x ∈ w.support, x ∈ s) : (w.induce s hw).length = w.length := by
  induction w with
  | nil => rfl
  | cons _ _ ih => simp [ih]

/-- Graph distance from `metricBallRoot G o n` in `G.induce (G.metricBall o n)` coincides with
ambient `G.vertexLength o`. -/
@[simp] theorem vertexLength_induce_metricBall {V : Type*} {G : SimpleGraph V} (hG : G.IsTree)
    (o : V) (n : ℕ) (x : G.metricBall o n) :
    (G.induce (G.metricBall o n)).vertexLength (metricBallRoot G o n) x =
      G.vertexLength o x.1 := by
  rw [SimpleGraph.vertexLength_def, SimpleGraph.vertexLength_def]
  refine le_antisymm ?_ ?_
  · let p := (hG.uniquePath o x.1).induce (G.metricBall o n) fun _ hw ↦
      mem_metricBall_of_mem_uniquePath hG (G.self_mem_metricBall o n) x.2 hw
    exact ((length_walk_induce_ball _ _).trans (hG.uniquePath_length_eq_dist o x.1)) ▸
      SimpleGraph.dist_le p
  · obtain ⟨q, hq⟩ := (isTree_induce_metricBall hG o n).connected.exists_walk_length_eq_dist
      (metricBallRoot G o n) x
    have hlen : (q.map (⟨Subtype.val, fun h ↦ h⟩ :
        G.induce (G.metricBall o n) →g G)).length = q.length := q.length_map _
    rw [← hq, ← hlen]
    exact SimpleGraph.dist_le _

private theorem map_mem_metricBall_of_le {V : Type*} {G : SimpleGraph V} (hG : G.IsTree) (o : V)
    {n m : ℕ} (h : n ≤ m)
    (f : SimpleGraph.RootedTreeAut (isTree_induce_metricBall hG o m) (metricBallRoot G o m))
    (x : G.metricBall o n) :
    (f ⟨x.1, G.metricBall_mono h x.2⟩).1 ∈ G.metricBall o n := by
  rw [mem_metricBall_iff_vertexLength_le hG, ← vertexLength_induce_metricBall hG o m,
    f.map_vertexLength, vertexLength_induce_metricBall hG o m]
  exact (mem_metricBall_iff_vertexLength_le hG).mp x.2

/-- Restriction homomorphism from `m`-ball rooted automorphisms to `n`-ball rooted automorphisms
for `n ≤ m`. -/
def restrictMetricBallAut {V : Type*} {G : SimpleGraph V} (hG : G.IsTree) (o : V)
    {n m : ℕ} (h : n ≤ m) :
    SimpleGraph.RootedTreeAut (isTree_induce_metricBall hG o m) (metricBallRoot G o m) →*
      SimpleGraph.RootedTreeAut (isTree_induce_metricBall hG o n) (metricBallRoot G o n) where
  toFun g :=
    ⟨⟨⟨fun x ↦ ⟨(g ⟨x.1, G.metricBall_mono h x.2⟩).1, by exact map_mem_metricBall_of_le hG o h g x⟩,
       fun x ↦ ⟨(g.symm ⟨x.1, G.metricBall_mono h x.2⟩).1,
         by exact map_mem_metricBall_of_le hG o h g.symm x⟩,
       by
         intro x
         ext
         exact congrArg (Subtype.val : G.metricBall o m → V)
           (g.symm_apply_apply ⟨x.1, G.metricBall_mono h x.2⟩),
       by
         intro x
         ext
         exact congrArg (Subtype.val : G.metricBall o m → V)
           (g.apply_symm_apply ⟨x.1, G.metricBall_mono h x.2⟩)⟩,
      by intro _ _; exact g.map_adj_iff⟩,
     by ext; exact congrArg (Subtype.val : G.metricBall o m → V) g.map_root⟩
  map_one' := by exact SimpleGraph.TreeRootedIso.ext fun _ ↦ Subtype.ext rfl
  map_mul' := by intro _ _; exact SimpleGraph.TreeRootedIso.ext fun _ ↦ Subtype.ext rfl

/-- Evaluation of `restrictMetricBallAut hG o h` on `x : G.metricBall o n`. -/
@[simp, grind =] theorem coe_restrictMetricBallAut_apply {V : Type*} {G : SimpleGraph V}
    (hG : G.IsTree) (o : V) {n m : ℕ} (h : n ≤ m)
    (g : SimpleGraph.RootedTreeAut (isTree_induce_metricBall hG o m) (metricBallRoot G o m))
    (x : G.metricBall o n) :
    (restrictMetricBallAut hG o h g x).1 = (g ⟨x.1, G.metricBall_mono h x.2⟩).1 := rfl

private theorem map_mem_metricBall {V : Type*} {G : SimpleGraph V} (hG : G.IsTree) (o : V) (n : ℕ)
    (f : SimpleGraph.RootedTreeAut hG o) (x : G.metricBall o n) :
    f x.1 ∈ G.metricBall o n := by
  rw [mem_metricBall_iff_vertexLength_le hG, f.map_vertexLength]
  exact (mem_metricBall_iff_vertexLength_le hG).mp x.2

/-- Restriction of a global rooted tree automorphism `e : SimpleGraph.RootedTreeAut hG o` to the
`n`-ball around `o`. -/
def restrictToMetricBallAut {V : Type*} {G : SimpleGraph V} (hG : G.IsTree) (o : V) (n : ℕ) :
    SimpleGraph.RootedTreeAut hG o →*
      SimpleGraph.RootedTreeAut (isTree_induce_metricBall hG o n) (metricBallRoot G o n) where
  toFun e :=
    ⟨⟨⟨fun x ↦ ⟨e x.1, by exact map_mem_metricBall hG o n e x⟩,
       fun x ↦ ⟨e.symm x.1, by exact map_mem_metricBall hG o n e.symm x⟩,
       by intro x; exact Subtype.ext (e.symm_apply_apply x.1),
       by intro x; exact Subtype.ext (e.apply_symm_apply x.1)⟩,
      by intro _ _; exact e.map_adj_iff⟩,
     by dsimp; exact Subtype.ext e.map_root⟩
  map_one' := by exact SimpleGraph.TreeRootedIso.ext fun _ ↦ Subtype.ext rfl
  map_mul' := by intro _ _; exact SimpleGraph.TreeRootedIso.ext fun _ ↦ Subtype.ext rfl

/-- Evaluation of `restrictToMetricBallAut hG o n` on `x : G.metricBall o n`. -/
@[simp, grind =] theorem coe_restrictToMetricBallAut_apply {V : Type*} {G : SimpleGraph V}
    (hG : G.IsTree) (o : V) (n : ℕ) (e : SimpleGraph.RootedTreeAut hG o)
    (x : G.metricBall o n) : (restrictToMetricBallAut hG o n e x).1 = e x.1 := rfl

/-- Inverse system over `ℕ` of rooted-ball automorphism groups
`SimpleGraph.RootedTreeAut (isTree_induce_metricBall hG o n) (metricBallRoot G o n)`. -/
def rootedTreeBallAutSystem {V : Type u} {G : SimpleGraph V} (hG : G.IsTree) (o : V) :
    GroupInverseSystem.{0, u} ℕ where
  obj n := SimpleGraph.RootedTreeAut (isTree_induce_metricBall hG o n) (metricBallRoot G o n)
  map {_ _} h := restrictMetricBallAut hG o h
  map_refl _ := by exact MonoidHom.ext fun _ ↦ SimpleGraph.TreeRootedIso.ext fun _ ↦ Subtype.ext rfl
  map_trans {_ _ _} _ _ := by
    exact MonoidHom.ext fun _ ↦ SimpleGraph.TreeRootedIso.ext fun _ ↦ Subtype.ext rfl

/-- When `G` is locally finite, every component of `rootedTreeBallAutSystem hG o` is a finite
group. -/
instance instFiniteRootedTreeBallAutSystemObj {V : Type u} {G : SimpleGraph V} (hG : G.IsTree)
    (o : V) [G.LocallyFinite] (n : ℕ) : Finite ((rootedTreeBallAutSystem hG o).obj n) := by
  have _ : Finite (G.metricBall o n) := G.finite_metricBall o n
  dsimp [rootedTreeBallAutSystem]
  infer_instance

/-- Evaluates a thread `g : (rootedTreeBallAutSystem hG o).Limit` at radius `n : ℕ` as an explicit
`SimpleGraph.RootedTreeAut`. -/
def ballAutAt {V : Type u} {G : SimpleGraph V} {hG : G.IsTree} {o : V}
    (g : (rootedTreeBallAutSystem hG o).Limit) (n : ℕ) :
    SimpleGraph.RootedTreeAut (isTree_induce_metricBall hG o n) (metricBallRoot G o n) :=
  g n

private theorem ballAutAt_le {V : Type u} {G : SimpleGraph V} {hG : G.IsTree} {o : V}
    (g : (rootedTreeBallAutSystem hG o).Limit) {n m : ℕ} (h : n ≤ m) :
    ballAutAt g n = restrictMetricBallAut hG o h (ballAutAt g m) :=
  g.2 h

private theorem ballAutAt_apply_eq {V : Type u} {G : SimpleGraph V} {hG : G.IsTree} {o : V}
    (g : (rootedTreeBallAutSystem hG o).Limit) (w : V) (n : ℕ) (hwn : w ∈ G.metricBall o n) :
    (ballAutAt g n ⟨w, hwn⟩).1 =
      (ballAutAt g (G.vertexLength o w)
        ⟨w, (mem_metricBall_iff_vertexLength_le hG).mpr le_rfl⟩).1 := by
  have hle : G.vertexLength o w ≤ n := (mem_metricBall_iff_vertexLength_le hG).mp hwn
  exact (congrArg (Subtype.val : G.metricBall o (G.vertexLength o w) → V)
    (DFunLike.congr_fun (ballAutAt_le g hle)
      ⟨w, (mem_metricBall_iff_vertexLength_le hG).mpr le_rfl⟩)).symm

/-- Reconstructs a global rooted tree automorphism on `(G, o)` from a compatible sequence of
rooted metric-ball automorphisms `g : (rootedTreeBallAutSystem hG o).Limit`. -/
noncomputable def autOfBallThread {V : Type u} {G : SimpleGraph V} (hG : G.IsTree) (o : V)
    (g : (rootedTreeBallAutSystem hG o).Limit) : SimpleGraph.RootedTreeAut hG o :=
  let hv : ∀ v : V, v ∈ G.metricBall o (G.vertexLength o v) :=
    fun v ↦ (mem_metricBall_iff_vertexLength_le hG).mpr le_rfl
  let toF : V → V := fun v ↦ (ballAutAt g (G.vertexLength o v) ⟨v, hv v⟩).1
  let invF : V → V := fun v ↦ ((ballAutAt g (G.vertexLength o v)).symm ⟨v, hv v⟩).1
  ⟨⟨⟨toF, invF,
     by
       intro v
       let n := G.vertexLength o v
       have hlen : G.vertexLength o (toF v) = n := by
         have h1 := (ballAutAt g n).map_vertexLength ⟨v, hv v⟩
         rwa [vertexLength_induce_metricBall hG o n, vertexLength_induce_metricBall hG o n] at h1
       have hmem : toF v ∈ G.metricBall o n :=
         (mem_metricBall_iff_vertexLength_le hG).mpr hlen.le
       have hinv_eq : ((ballAutAt g n).symm ⟨toF v, hmem⟩).1 = invF (toF v) :=
         ballAutAt_apply_eq g⁻¹ (toF v) n hmem
       rw [← hinv_eq]
       exact congrArg Subtype.val ((ballAutAt g n).symm_apply_apply ⟨v, hv v⟩),
     by
       intro v
       let n := G.vertexLength o v
       have hlen : G.vertexLength o (invF v) = n := by
         have h1 := (ballAutAt g n).symm.map_vertexLength ⟨v, hv v⟩
         rwa [vertexLength_induce_metricBall hG o n, vertexLength_induce_metricBall hG o n] at h1
       have hmem : invF v ∈ G.metricBall o n :=
         (mem_metricBall_iff_vertexLength_le hG).mpr hlen.le
       dsimp [toF]
       rw [← ballAutAt_apply_eq g (invF v) n hmem]
       exact congrArg Subtype.val ((ballAutAt g n).apply_symm_apply ⟨v, hv v⟩)⟩,
    by
      intro u v
      let n := max (G.vertexLength o u) (G.vertexLength o v)
      have hu : u ∈ G.metricBall o n :=
        (mem_metricBall_iff_vertexLength_le hG).mpr (le_max_left _ _)
      have hv' : v ∈ G.metricBall o n :=
        (mem_metricBall_iff_vertexLength_le hG).mpr (le_max_right _ _)
      dsimp [toF]
      rw [← ballAutAt_apply_eq g u n hu, ← ballAutAt_apply_eq g v n hv']
      exact (ballAutAt g n).map_adj_iff (u := ⟨u, hu⟩) (v := ⟨v, hv'⟩)⟩,
   by
     dsimp [toF]
     rw [← ballAutAt_apply_eq g o 0 (G.self_mem_metricBall o 0)]
     exact congrArg Subtype.val (ballAutAt g 0).map_root⟩

/-- Topological group isomorphism between `SimpleGraph.RootedTreeAut hG o` (with the
pointwise-convergence topology) and `(rootedTreeBallAutSystem hG o).Limit` for any locally finite
rooted tree `(G, o)`. -/
noncomputable def rootedTreeBallAutEquivLimit {V : Type u} {G : SimpleGraph V} (hG : G.IsTree)
    (o : V) [G.LocallyFinite] :
    SimpleGraph.RootedTreeAut hG o ≃ₜ* (rootedTreeBallAutSystem hG o).Limit :=
  let f : ∀ n : ℕ, SimpleGraph.RootedTreeAut hG o →* (rootedTreeBallAutSystem hG o).obj n :=
    fun n ↦ restrictToMetricBallAut hG o n
  have hf : ∀ ⦃n m : ℕ⦄ (h : n ≤ m),
      ((rootedTreeBallAutSystem hG o).map h).comp (f m) = f n := by
    intro _ _ _
    exact MonoidHom.ext fun _ ↦ SimpleGraph.TreeRootedIso.ext fun _ ↦ Subtype.ext rfl
  let Φ : SimpleGraph.RootedTreeAut hG o ≃* (rootedTreeBallAutSystem hG o).Limit :=
    { toFun := (rootedTreeBallAutSystem hG o).liftHom f hf
      invFun := autOfBallThread hG o
      left_inv := by intro e; exact SimpleGraph.TreeRootedIso.ext fun _ ↦ rfl
      right_inv := by
        intro g
        refine GroupInverseSystem.Limit.ext fun n ↦ ?_
        change restrictToMetricBallAut hG o n (autOfBallThread hG o g) = ballAutAt g n
        refine SimpleGraph.TreeRootedIso.ext fun x ↦ Subtype.ext ?_
        have hle : G.vertexLength o x.1 ≤ n := (mem_metricBall_iff_vertexLength_le hG).mp x.2
        exact congrArg (Subtype.val : G.metricBall o (G.vertexLength o x.1) → V)
          (DFunLike.congr_fun (ballAutAt_le g hle)
            ⟨x.1, (mem_metricBall_iff_vertexLength_le hG).mpr le_rfl⟩)
      map_mul' := ((rootedTreeBallAutSystem hG o).liftHom f hf).map_mul }
  { toMulEquiv := Φ
    continuous_toFun := by
      refine ((rootedTreeBallAutSystem hG o).continuous_liftHom_iff f hf).mpr fun n ↦ ?_
      change @Continuous (SimpleGraph.RootedTreeAut hG o)
        (SimpleGraph.RootedTreeAut (isTree_induce_metricBall hG o n) (metricBallRoot G o n))
        inferInstance ⊥ (restrictToMetricBallAut hG o n)
      let _ : TopologicalSpace V := ⊥
      have _ : DiscreteTopology V := ⟨rfl⟩
      have _ : Finite (G.metricBall o n) := G.finite_metricBall o n
      let j : SimpleGraph.RootedTreeAut (isTree_induce_metricBall hG o n) (metricBallRoot G o n) →
          (G.metricBall o n → V) := fun α x ↦ (α x).1
      have hj_inj : Function.Injective j := fun α₁ α₂ h ↦
        SimpleGraph.TreeRootedIso.ext fun x ↦ Subtype.ext (congrFun h x)
      have hjf_cont : Continuous (j ∘ restrictToMetricBallAut hG o n) := by
        refine continuous_pi fun x ↦ ?_
        change @Continuous (SimpleGraph.RootedTreeAut hG o) V inferInstance ⊥ (fun e ↦ e x.1)
        exact (@continuous_apply V (fun _ ↦ V) (fun _ ↦ ⊥) x.1).comp continuous_induced_dom
      refine (@continuous_def _ _ inferInstance ⊥ _).mpr fun U _ ↦ ?_
      have h_eq : restrictToMetricBallAut hG o n ⁻¹' U =
          ⋃ α ∈ U, (j ∘ restrictToMetricBallAut hG o n) ⁻¹' {j α} := by
        ext e
        simp only [Set.mem_preimage, Set.mem_iUnion, Set.mem_singleton_iff, Function.comp_apply,
          hj_inj.eq_iff]
        exact ⟨fun he ↦ ⟨restrictToMetricBallAut hG o n e, he, rfl⟩,
          fun ⟨α, hα, he⟩ ↦ he ▸ hα⟩
      rw [h_eq]
      exact isOpen_biUnion fun α _ ↦ (isOpen_discrete {j α}).preimage hjf_cont
    continuous_invFun := by
      let _ : TopologicalSpace V := ⊥
      refine continuous_induced_rng.mpr (continuous_pi fun v ↦ ?_)
      let n := G.vertexLength o v
      let xv : G.metricBall o n := ⟨v, (mem_metricBall_iff_vertexLength_le hG).mpr le_rfl⟩
      exact continuous_bot_comp
        (fun α : SimpleGraph.RootedTreeAut (isTree_induce_metricBall hG o n)
            (metricBallRoot G o n) ↦ (α xv).1)
        ((rootedTreeBallAutSystem hG o).continuous_proj n) continuous_id }

/-- Coordinate evaluation of `rootedTreeBallAutEquivLimit hG o`. -/
@[simp, grind =] theorem rootedTreeBallAutEquivLimit_apply {V : Type u} {G : SimpleGraph V}
    (hG : G.IsTree) (o : V) [G.LocallyFinite] (e : SimpleGraph.RootedTreeAut hG o) (n : ℕ) :
    ballAutAt (rootedTreeBallAutEquivLimit hG o e) n = restrictToMetricBallAut hG o n e := rfl

/-- The automorphism group `SimpleGraph.RootedTreeAut hG o` of any locally finite rooted tree
`(G, o)` is a profinite group under the pointwise-convergence topology. -/
instance instIsProfiniteGroupRootedTreeAut {V : Type u} {G : SimpleGraph V} (hG : G.IsTree)
    (o : V) [G.LocallyFinite] : IsProfiniteGroup (SimpleGraph.RootedTreeAut hG o) := by
  let e := rootedTreeBallAutEquivLimit hG o
  have htop : IsTopologicalGroup (SimpleGraph.RootedTreeAut hG o) :=
    { continuous_mul := by
        have heq : (fun p : SimpleGraph.RootedTreeAut hG o × SimpleGraph.RootedTreeAut hG o ↦
            p.1 * p.2) = fun p ↦ e.symm (e p.1 * e p.2) := by
          ext ⟨x, y⟩
          rw [← map_mul, e.symm_apply_apply]
        rw [heq]
        exact e.symm.continuous.comp
          ((e.continuous.comp continuous_fst).mul (e.continuous.comp continuous_snd))
      continuous_inv := by
        have heq : (fun x : SimpleGraph.RootedTreeAut hG o ↦ x⁻¹) =
            fun x ↦ e.symm (e x)⁻¹ := by
          ext x
          rw [← map_inv, e.symm_apply_apply]
        rw [heq]
        exact e.symm.continuous.comp e.continuous.inv }
  exact (isProfiniteGroup_iff _).mpr
    ⟨htop, e.symm.toHomeomorph.compactSpace, e.symm.toHomeomorph.totallyDisconnectedSpace⟩

/-- Reflection automorphism `n ↦ -n` of the infinite locally finite rooted tree
`(SimpleGraph.hasse ℤ, 0)`. -/
def hasseIntNegAut : SimpleGraph.RootedTreeAut SimpleGraph.isTree_hasse_int (0 : ℤ) :=
  ⟨⟨Equiv.neg ℤ, by
      intro a b
      simp only [Equiv.neg_apply, SimpleGraph.hasse_int_adj_iff]
      omega⟩,
   neg_zero⟩

/-- Evaluation of `hasseIntNegAut` on `a : ℤ`. -/
@[simp, grind =] theorem hasseIntNegAut_apply (a : ℤ) : hasseIntNegAut a = -a := rfl

/-- Non-vacuity witness on an infinite locally finite rooted tree: `(SimpleGraph.hasse ℤ, 0)` has
infinitely many vertices, finite vertex degrees, and a nontrivial profinite automorphism group. -/
scoped instance instNontrivialRootedTreeAutHasseInt :
    Nontrivial (SimpleGraph.RootedTreeAut SimpleGraph.isTree_hasse_int (0 : ℤ)) :=
  ⟨hasseIntNegAut, 1, fun h ↦ by
    have h1 : hasseIntNegAut (1 : ℤ) = (1 : SimpleGraph.RootedTreeAut _ _) (1 : ℤ) :=
      DFunLike.congr_fun h 1
    simp at h1⟩

/-- The automorphism group of `(SimpleGraph.hasse ℤ, 0)` is a nontrivial profinite group, and its
right conjugation quandle is a nontrivial profinite quandle. -/
theorem isProfiniteQuandle_rightConj_hasseIntAut :
    Infinite ℤ ∧ Nontrivial (RightConj
      (SimpleGraph.RootedTreeAut SimpleGraph.isTree_hasse_int (0 : ℤ))) ∧
      IsProfiniteQuandle (RightConj
        (SimpleGraph.RootedTreeAut SimpleGraph.isTree_hasse_int (0 : ℤ))) :=
  ⟨inferInstance, inferInstance, inferInstance⟩

end RootedTreeAutomorphisms

/-! ### 7. Ariel Davis's Non-Profinite Stone Topological Quandle `ℤ_* ⊔ {s}` -/

section DavisQuandle

/-- Carrier of Ariel Davis's Stone topological quandle `ℤ_* ⊔ {s}`, where `ℤ_* = OnePoint ℤ` is
the one-point compactification of the discrete integers and `s` is an isolated point. -/
@[ext] structure DavisQuandle : Type where
  /-- Wraps an element of `OnePoint ℤ ⊕ Unit` into `DavisQuandle`. -/
  ofSum ::
  /-- Extracts the underlying point in `OnePoint ℤ ⊕ Unit`. -/
  toSum : OnePoint ℤ ⊕ Unit

namespace DavisQuandle

/-- Canonical bijection `DavisQuandle ≃ OnePoint ℤ ⊕ Unit`. -/
def equivSum : DavisQuandle ≃ OnePoint ℤ ⊕ Unit :=
  ⟨toSum, ofSum, fun _ ↦ rfl, fun _ ↦ rfl⟩

/-- Evaluation of `DavisQuandle.equivSum`. -/
@[simp, grind =] theorem equivSum_apply (x : DavisQuandle) : equivSum x = x.toSum := rfl

/-- Evaluation of `DavisQuandle.equivSum.symm`. -/
@[simp, grind =] theorem equivSum_symm_apply (z : OnePoint ℤ ⊕ Unit) :
    equivSum.symm z = ofSum z := rfl

/-- Embeds an integer `n : ℤ` into `DavisQuandle` inside `OnePoint ℤ`. -/
def ofInt (n : ℤ) : DavisQuandle := ofSum (Sum.inl (n : OnePoint ℤ))

/-- The point at infinity `∞ ∈ OnePoint ℤ` inside `DavisQuandle`. -/
def infty : DavisQuandle := ofSum (Sum.inl OnePoint.infty)

/-- The isolated acting point `s` of `DavisQuandle`. -/
def s : DavisQuandle := ofSum (Sum.inr ())

/-- `DavisQuandle` is inhabited by `infty`. -/
instance instInhabited : Inhabited DavisQuandle := ⟨infty⟩

/-- Injectivity of `DavisQuandle.ofInt`. -/
theorem ofInt_injective : Function.Injective ofInt := fun _ _ h ↦
  OnePoint.coe_injective (Sum.inl.inj (congrArg toSum h))

/-- `ofInt n` is never equal to `infty`. -/
@[simp] theorem ofInt_ne_infty (n : ℤ) : ofInt n ≠ infty :=
  fun h ↦ OnePoint.coe_ne_infty n (Sum.inl.inj (congrArg toSum h))

/-- `ofInt n` is never equal to `s`. -/
@[simp] theorem ofInt_ne_s (n : ℤ) : ofInt n ≠ s :=
  fun h ↦ Sum.inl_ne_inr (congrArg toSum h)

/-- `infty` is distinct from `s`. -/
@[simp] theorem infty_ne_s : infty ≠ s :=
  fun h ↦ Sum.inl_ne_inr (congrArg toSum h)

/-- Case-analysis principle for `DavisQuandle` into `ofInt n`, `infty`, or `s`. -/
def elimCases {motive : DavisQuandle → Sort*}
    (ofInt : ∀ n : ℤ, motive (ofInt n)) (infty : motive infty) (s : motive s) :
    ∀ x : DavisQuandle, motive x
  | ⟨Sum.inl z⟩ => OnePoint.rec infty ofInt z
  | ⟨Sum.inr ()⟩ => s

/-- Stone topology on `DavisQuandle` induced from `OnePoint ℤ ⊕ Unit`. -/
instance instTopologicalSpace : TopologicalSpace DavisQuandle :=
  TopologicalSpace.induced toSum inferInstance

/-- Canonical homeomorphism `DavisQuandle ≃ₜ OnePoint ℤ ⊕ Unit`. -/
def homeomorphSum : DavisQuandle ≃ₜ OnePoint ℤ ⊕ Unit where
  toEquiv := equivSum
  continuous_toFun := continuous_induced_dom
  continuous_invFun := continuous_induced_rng.mpr continuous_id

/-- Evaluation of `DavisQuandle.homeomorphSum`. -/
@[simp, grind =] theorem homeomorphSum_apply (x : DavisQuandle) : homeomorphSum x = x.toSum := rfl

/-- Evaluation of `DavisQuandle.homeomorphSum.symm`. -/
@[simp, grind =] theorem homeomorphSum_symm_apply (z : OnePoint ℤ ⊕ Unit) :
    homeomorphSum.symm z = ofSum z := rfl

/-- `DavisQuandle` is compact. -/
instance instCompactSpace : CompactSpace DavisQuandle := homeomorphSum.symm.compactSpace

/-- `DavisQuandle` is Hausdorff. -/
instance instT2Space : T2Space DavisQuandle := homeomorphSum.symm.t2Space

/-- `DavisQuandle` is totally disconnected (hence a Stone space). -/
instance instTotallyDisconnectedSpace : TotallyDisconnectedSpace DavisQuandle :=
  homeomorphSum.symm.totallyDisconnectedSpace

/-- Translation homeomorphism `n ↦ n + 1` on the discrete integers `ℤ`. -/
def intAddOneHomeo : ℤ ≃ₜ ℤ where
  toFun n := n + 1
  invFun n := n - 1
  left_inv n := add_sub_cancel_right n 1
  right_inv n := sub_add_cancel n 1
  continuous_toFun := continuous_of_discreteTopology
  continuous_invFun := continuous_of_discreteTopology

/-- Shift homeomorphism on `DavisQuandle` translating `ofInt n ↦ ofInt (n + 1)` and fixing `infty`
and `s`. -/
def shiftHomeomorph : DavisQuandle ≃ₜ DavisQuandle where
  toFun
    | ⟨Sum.inl z⟩ => ofSum (Sum.inl (OnePoint.map (· + 1) z))
    | ⟨Sum.inr ()⟩ => s
  invFun
    | ⟨Sum.inl z⟩ => ofSum (Sum.inl (OnePoint.map (· - 1) z))
    | ⟨Sum.inr ()⟩ => s
  left_inv := by
    rintro ⟨z | ⟨⟩⟩
    · induction z using OnePoint.rec with
      | infty => rfl
      | coe n => exact congrArg ofInt (add_sub_cancel_right n 1)
    · rfl
  right_inv := by
    rintro ⟨z | ⟨⟩⟩
    · induction z using OnePoint.rec with
      | infty => rfl
      | coe n => exact congrArg ofInt (sub_add_cancel n 1)
    · rfl
  continuous_toFun := by
    let h : DavisQuandle ≃ₜ DavisQuandle :=
      homeomorphSum.trans
        ((intAddOneHomeo.onePointCongr.sumCongr (Homeomorph.refl Unit)).trans homeomorphSum.symm)
    refine h.continuous.congr ?_
    rintro ⟨z | ⟨⟩⟩ <;> rfl
  continuous_invFun := by
    let h : DavisQuandle ≃ₜ DavisQuandle :=
      homeomorphSum.trans
        ((intAddOneHomeo.symm.onePointCongr.sumCongr
          (Homeomorph.refl Unit)).trans homeomorphSum.symm)
    refine h.continuous.congr ?_
    rintro ⟨z | ⟨⟩⟩ <;> rfl

/-- `shiftHomeomorph` shifts `ofInt n` to `ofInt (n + 1)`. -/
@[simp, grind =] theorem shiftHomeomorph_ofInt (n : ℤ) :
    shiftHomeomorph (ofInt n) = ofInt (n + 1) := rfl

/-- `shiftHomeomorph` fixes `infty`. -/
@[simp, grind =] theorem shiftHomeomorph_infty : shiftHomeomorph infty = infty := rfl

/-- `shiftHomeomorph` fixes `s`. -/
@[simp, grind =] theorem shiftHomeomorph_s : shiftHomeomorph s = s := rfl

/-- `shiftHomeomorph.symm` shifts `ofInt n` to `ofInt (n - 1)`. -/
@[simp, grind =] theorem shiftHomeomorph_symm_ofInt (n : ℤ) :
    shiftHomeomorph.symm (ofInt n) = ofInt (n - 1) := rfl

/-- `shiftHomeomorph.symm` fixes `infty`. -/
@[simp, grind =] theorem shiftHomeomorph_symm_infty : shiftHomeomorph.symm infty = infty := rfl

/-- `shiftHomeomorph.symm` fixes `s`. -/
@[simp, grind =] theorem shiftHomeomorph_symm_s : shiftHomeomorph.symm s = s := rfl

/-- Explicit right quandle operation on `DavisQuandle`: `x ◁ s = shiftHomeomorph x` (shifting
`ofInt n` to `ofInt (n + 1)` and fixing `infty` and `s`) and `x ◁ y = x` for `y ≠ s`. -/
def rOp (x y : DavisQuandle) : DavisQuandle :=
  match y.toSum with
  | Sum.inl _ => x
  | Sum.inr () => shiftHomeomorph x

/-- Explicit inverse right quandle operation on `DavisQuandle`. -/
def rInvOp (x y : DavisQuandle) : DavisQuandle :=
  match y.toSum with
  | Sum.inl _ => x
  | Sum.inr () => shiftHomeomorph.symm x

/-- Quandle structure on `DavisQuandle`. -/
instance instQuandle : Quandle DavisQuandle :=
  quandleOfRightOps DavisQuandle rOp rInvOp
    (by rintro ⟨z | ⟨⟩⟩ <;> rfl)
    (by rintro x ⟨z | ⟨⟩⟩; exacts [rfl, shiftHomeomorph.symm_apply_apply x])
    (by rintro x ⟨z | ⟨⟩⟩; exacts [rfl, shiftHomeomorph.apply_symm_apply x])
    (by rintro ⟨x' | ⟨⟩⟩ ⟨y' | ⟨⟩⟩ ⟨z' | ⟨⟩⟩ <;> rfl)

/-- Action of `s` on `ofInt n` shifts `n` to `n + 1`. -/
@[simp, grind =] theorem rAct_ofInt_s (n : ℤ) : rAct (ofInt n) s = ofInt (n + 1) := rfl

/-- Inverse action of `s` on `ofInt n` shifts `n` to `n - 1`. -/
@[simp, grind =] theorem rInvAct_ofInt_s (n : ℤ) : rInvAct (ofInt n) s = ofInt (n - 1) := rfl

/-- Action of `s` fixes `infty`. -/
@[simp, grind =] theorem rAct_infty_s : rAct infty s = infty := rfl

/-- Action of `ofInt m` fixes every `x : DavisQuandle`. -/
@[simp, grind =] theorem rAct_ofInt_right (x : DavisQuandle) (m : ℤ) : rAct x (ofInt m) = x := rfl

/-- Action of `infty` fixes every `x : DavisQuandle`. -/
@[simp, grind =] theorem rAct_infty_right (x : DavisQuandle) : rAct x infty = x := rfl

private theorem continuous_by_right_cases {f : DavisQuandle → DavisQuandle} (hf : Continuous f) :
    Continuous (fun p : DavisQuandle × DavisQuandle ↦
      match p.2.toSum with
      | Sum.inl _ => p.1
      | Sum.inr () => f p.1) := by
  let U₁ : Set (DavisQuandle × DavisQuandle) :=
    Set.univ ×ˢ (toSum ⁻¹' Set.range (Sum.inl : OnePoint ℤ → OnePoint ℤ ⊕ Unit))
  let U₂ : Set (DavisQuandle × DavisQuandle) :=
    Set.univ ×ˢ (toSum ⁻¹' Set.range (Sum.inr : Unit → OnePoint ℤ ⊕ Unit))
  have hU₁ : IsOpen U₁ :=
    isOpen_univ.prod (isOpen_range_inl.preimage homeomorphSum.continuous)
  have hU₂ : IsOpen U₂ :=
    isOpen_univ.prod (isOpen_range_inr.preimage homeomorphSum.continuous)
  refine continuous_iff_continuousAt.mpr fun p ↦ ?_
  rcases hp : p.2.toSum with z | ⟨⟩
  · have hmem : p ∈ U₁ := ⟨trivial, ⟨z, hp.symm⟩⟩
    refine continuousAt_fst.congr_of_eventuallyEq ?_
    filter_upwards [hU₁.mem_nhds hmem] with q ⟨_, z', hz'⟩
    change (match q.2.toSum with | Sum.inl _ => q.1 | Sum.inr () => f q.1) = q.1
    rw [← hz']
  · have hmem : p ∈ U₂ := ⟨trivial, ⟨(), hp.symm⟩⟩
    refine (hf.continuousAt.comp continuousAt_fst).congr_of_eventuallyEq ?_
    filter_upwards [hU₂.mem_nhds hmem] with q ⟨_, ⟨⟩, hz'⟩
    change (match q.2.toSum with | Sum.inl _ => q.1 | Sum.inr () => f q.1) = f q.1
    rw [← hz']

/-- `DavisQuandle` is a Stone topological quandle. -/
instance instIsTopologicalQuandle : IsTopologicalQuandle DavisQuandle :=
  (isTopologicalQuandle_iff_swap DavisQuandle).mpr
    ⟨continuous_by_right_cases shiftHomeomorph.continuous,
     continuous_by_right_cases shiftHomeomorph.symm.continuous⟩

end DavisQuandle

/-- The singleton `{DavisQuandle.infty}` is not open in `DavisQuandle`. -/
theorem not_isOpen_singleton_davisInfty : ¬ IsOpen ({DavisQuandle.infty} : Set DavisQuandle) := by
  intro hopen
  have hinl : Continuous (fun z : OnePoint ℤ ↦ DavisQuandle.ofSum (Sum.inl z)) :=
    DavisQuandle.homeomorphSum.symm.continuous.comp continuous_inl
  have hopen_onePoint : IsOpen ({OnePoint.infty} : Set (OnePoint ℤ)) := by
    have heq : (fun z : OnePoint ℤ ↦ DavisQuandle.ofSum (Sum.inl z)) ⁻¹' {DavisQuandle.infty} =
        {OnePoint.infty} := by
      ext z
      simp [DavisQuandle.infty, DavisQuandle.ext_iff]
    rw [← heq]
    exact hopen.preimage hinl
  have hcomp : IsCompact (((↑) : ℤ → OnePoint ℤ) ⁻¹' {OnePoint.infty})ᶜ :=
    ((OnePoint.isOpen_iff_of_mem rfl).mp hopen_onePoint).2
  rw [OnePoint.coe_preimage_infty, Set.compl_empty] at hcomp
  exact Set.infinite_univ (hcomp.finite (isDiscrete_iff_discreteTopology.mpr inferInstance))

/-- Ariel Davis's Stone topological quandle `DavisQuandle` is not a profinite quandle. -/
theorem not_isProfiniteQuandle_davisQuandle : ¬ IsProfiniteQuandle DavisQuandle := by
  intro hprof
  obtain ⟨Λ, _, _, _, D, _, ⟨e⟩⟩ := hprof.exists_limit_equiv
  have hne01 : e (DavisQuandle.ofInt 0) ≠ e (DavisQuandle.ofInt 1) :=
    fun h ↦ absurd (DavisQuandle.ofInt_injective (e.injective h)) (by decide)
  have hex : ∃ α : Λ, D.proj α (e (DavisQuandle.ofInt 0)) ≠
      D.proj α (e (DavisQuandle.ofInt 1)) := by
    by_contra hall
    push Not at hall
    exact hne01 (QuandleInverseSystem.Limit.ext hall)
  obtain ⟨α, hα⟩ := hex
  let _ : TopologicalSpace (D.obj α) := ⊥
  have _ : DiscreteTopology (D.obj α) := ⟨rfl⟩
  let f : DavisQuandle →◃ D.obj α := (D.proj α).comp e.toShelfHom
  have hf_cont : Continuous f := (D.continuous_proj α).comp e.continuous
  let c : D.obj α := f DavisQuandle.infty
  have hc_fix : rAct c (f DavisQuandle.s) = c := by
    rw [← map_rAct f DavisQuandle.infty DavisQuandle.s, DavisQuandle.rAct_infty_s]
  have hstep : ∀ n : ℤ, f (DavisQuandle.ofInt (n + 1)) = c ↔ f (DavisQuandle.ofInt n) = c := by
    intro n
    have hm : f (DavisQuandle.ofInt (n + 1)) = rAct (f (DavisQuandle.ofInt n)) (f DavisQuandle.s) :=
      map_rAct f (DavisQuandle.ofInt n) DavisQuandle.s
    rw [hm, ← hc_fix, rAct_right_cancel, hc_fix]
  let g : OnePoint ℤ → D.obj α := fun z ↦ f (DavisQuandle.ofSum (Sum.inl z))
  have hg_cont : Continuous g :=
    hf_cont.comp (DavisQuandle.homeomorphSum.symm.continuous.comp continuous_inl)
  have hg_open : IsOpen (g ⁻¹' {c}) := (isOpen_discrete {c}).preimage hg_cont
  let S : Set ℤ := ((↑) : ℤ → OnePoint ℤ) ⁻¹' (g ⁻¹' {c})
  have hS_fin : Sᶜ.Finite :=
    ((OnePoint.isOpen_iff_of_mem (rfl : g OnePoint.infty = c)).mp hg_open).2.finite
      (isDiscrete_iff_discreteTopology.mpr inferInstance)
  have hS_ne : S.Nonempty := by
    by_contra hemp
    rw [Set.not_nonempty_iff_eq_empty] at hemp
    rw [hemp, Set.compl_empty] at hS_fin
    exact Set.infinite_univ hS_fin
  obtain ⟨n₀, hn₀⟩ := hS_ne
  have hn₀' : f (DavisQuandle.ofInt n₀) = c := hn₀
  have hall_int : ∀ k : ℤ, f (DavisQuandle.ofInt (n₀ + k)) = c := by
    intro k
    induction k using Int.induction_on with
    | zero => simpa using hn₀'
    | succ i ih =>
      have heq : n₀ + ((i : ℤ) + 1) = (n₀ + (i : ℤ)) + 1 := by omega
      rw [heq]
      exact (hstep (n₀ + i)).mpr ih
    | pred i ih =>
      refine (hstep (n₀ + (-(i : ℤ) - 1))).mp ?_
      have heq : (n₀ + (-(i : ℤ) - 1)) + 1 = n₀ + (-(i : ℤ)) := by omega
      rwa [heq]
  have h0 : f (DavisQuandle.ofInt 0) = c := by simpa using hall_int (-n₀)
  have h1 : f (DavisQuandle.ofInt 1) = c := by
    have heq : n₀ + (1 - n₀) = 1 := by omega
    simpa [heq] using hall_int (1 - n₀)
  exact hα (h0.trans h1.symm)

/-- Finite quotient quandle `(ℤ / n ℤ) ⊔ {∞} ⊔ {s}` of `DavisQuandle` at modulus `n : ℕ`. -/
@[ext] structure DavisModQuandle (n : ℕ) : Type where
  /-- Wraps an element of `(ZMod n ⊕ Unit) ⊕ Unit` into `DavisModQuandle n`. -/
  ofSum ::
  /-- Extracts the underlying point in `(ZMod n ⊕ Unit) ⊕ Unit`. -/
  toSum : (ZMod n ⊕ Unit) ⊕ Unit

namespace DavisModQuandle

/-- Canonical equivalence `DavisModQuandle n ≃ (ZMod n ⊕ Unit) ⊕ Unit`. -/
def equivSum (n : ℕ) : DavisModQuandle n ≃ (ZMod n ⊕ Unit) ⊕ Unit :=
  ⟨toSum, ofSum, fun _ ↦ rfl, fun _ ↦ rfl⟩

/-- `DavisModQuandle n` is finite whenever `n ≠ 0`. -/
instance instFinite (n : ℕ) [NeZero n] : Finite (DavisModQuandle n) :=
  Finite.of_equiv ((ZMod n ⊕ Unit) ⊕ Unit) (equivSum n).symm

/-- Residue point `[x] ∈ ℤ / n ℤ` inside `DavisModQuandle n`. -/
def ofZMod {n : ℕ} (x : ZMod n) : DavisModQuandle n := ofSum (Sum.inl (Sum.inl x))

/-- Infinity point `∞` inside `DavisModQuandle n`. -/
def infty (n : ℕ) : DavisModQuandle n := ofSum (Sum.inl (Sum.inr ()))

/-- Acting point `s` inside `DavisModQuandle n`. -/
def s (n : ℕ) : DavisModQuandle n := ofSum (Sum.inr ())

/-- Injectivity of `DavisModQuandle.ofZMod`. -/
theorem ofZMod_injective {n : ℕ} : Function.Injective (ofZMod (n := n)) := fun _ _ h ↦
  Sum.inl.inj (Sum.inl.inj (congrArg toSum h))

/-- `ofZMod x` is distinct from `infty n`. -/
@[simp] theorem ofZMod_ne_infty {n : ℕ} (x : ZMod n) : ofZMod x ≠ infty n :=
  fun h ↦ Sum.inl_ne_inr (Sum.inl.inj (congrArg toSum h))

/-- `ofZMod x` is distinct from `s n`. -/
@[simp] theorem ofZMod_ne_s {n : ℕ} (x : ZMod n) : ofZMod x ≠ s n :=
  fun h ↦ Sum.inl_ne_inr (congrArg toSum h)

/-- `infty n` is distinct from `s n`. -/
@[simp] theorem infty_ne_s (n : ℕ) : infty n ≠ s n :=
  fun h ↦ Sum.inl_ne_inr (congrArg toSum h)

/-- Shift equivalence on `DavisModQuandle n` sending `ofZMod x ↦ ofZMod (x + 1)` and fixing `infty`
and `s`. -/
def shiftEquiv (n : ℕ) : DavisModQuandle n ≃ DavisModQuandle n where
  toFun
    | ⟨Sum.inl (Sum.inl x)⟩ => ofZMod (x + 1)
    | ⟨Sum.inl (Sum.inr ())⟩ => infty n
    | ⟨Sum.inr ()⟩ => s n
  invFun
    | ⟨Sum.inl (Sum.inl x)⟩ => ofZMod (x - 1)
    | ⟨Sum.inl (Sum.inr ())⟩ => infty n
    | ⟨Sum.inr ()⟩ => s n
  left_inv := by
    rintro ⟨(x | ⟨⟩) | ⟨⟩⟩
    · simp [ofZMod]
    · rfl
    · rfl
  right_inv := by
    rintro ⟨(x | ⟨⟩) | ⟨⟩⟩
    · simp [ofZMod]
    · rfl
    · rfl

/-- Right operation on `DavisModQuandle n`. -/
def rOp {n : ℕ} (x y : DavisModQuandle n) : DavisModQuandle n :=
  match y.toSum with
  | Sum.inl _ => x
  | Sum.inr () => shiftEquiv n x

/-- Inverse right operation on `DavisModQuandle n`. -/
def rInvOp {n : ℕ} (x y : DavisModQuandle n) : DavisModQuandle n :=
  match y.toSum with
  | Sum.inl _ => x
  | Sum.inr () => (shiftEquiv n).symm x

/-- Quandle structure on `DavisModQuandle n`. -/
instance instQuandle (n : ℕ) : Quandle (DavisModQuandle n) :=
  quandleOfRightOps (DavisModQuandle n) rOp rInvOp
    (by rintro ⟨(x' | ⟨⟩) | ⟨⟩⟩ <;> rfl)
    (by rintro x ⟨_ | ⟨⟩⟩; exacts [rfl, (shiftEquiv n).symm_apply_apply x])
    (by rintro x ⟨_ | ⟨⟩⟩; exacts [rfl, (shiftEquiv n).apply_symm_apply x])
    (by rintro ⟨(x' | ⟨⟩) | ⟨⟩⟩ ⟨(y' | ⟨⟩) | ⟨⟩⟩ ⟨(z' | ⟨⟩) | ⟨⟩⟩ <;> rfl)

end DavisModQuandle

/-- Canonical surjective quandle quotient homomorphism `DavisQuandle →◃ DavisModQuandle n` reducing
integers modulo `n` and preserving `∞` and `s`. -/
def davisQuotHom (n : ℕ) : DavisQuandle →◃ DavisModQuandle n where
  toFun
    | ⟨Sum.inl z⟩ => OnePoint.rec (DavisModQuandle.infty n) (fun k ↦ DavisModQuandle.ofZMod k) z
    | ⟨Sum.inr ()⟩ => DavisModQuandle.s n
  map_act' := by
    intro x y
    induction x using DavisQuandle.elimCases with
    | ofInt _ => rfl
    | infty => rfl
    | s =>
      induction y using DavisQuandle.elimCases with
      | ofInt k => exact congrArg DavisModQuandle.ofZMod (by push_cast; rfl)
      | infty => rfl
      | s => rfl

/-- Evaluation of `davisQuotHom n` on `DavisQuandle.ofInt k`. -/
@[simp, grind =] theorem davisQuotHom_ofInt (n : ℕ) (k : ℤ) :
    davisQuotHom n (DavisQuandle.ofInt k) = DavisModQuandle.ofZMod (k : ZMod n) := rfl

/-- Evaluation of `davisQuotHom n` on `DavisQuandle.infty`. -/
@[simp, grind =] theorem davisQuotHom_infty (n : ℕ) :
    davisQuotHom n DavisQuandle.infty = DavisModQuandle.infty n := rfl

/-- Evaluation of `davisQuotHom n` on `DavisQuandle.s`. -/
@[simp, grind =] theorem davisQuotHom_s (n : ℕ) :
    davisQuotHom n DavisQuandle.s = DavisModQuandle.s n := rfl

/-- The fiber of `davisQuotHom n` over `DavisModQuandle.infty n` is the non-open singleton
`{DavisQuandle.infty}`. -/
@[simp] theorem preimage_davisQuotHom_infty (n : ℕ) :
    davisQuotHom n ⁻¹' {DavisModQuandle.infty n} = {DavisQuandle.infty} := by
  ext x
  induction x using DavisQuandle.elimCases with
  | ofInt _ => simp
  | infty => simp
  | s => simp [Ne.symm (DavisModQuandle.infty_ne_s n), Ne.symm DavisQuandle.infty_ne_s]

/-- For every `n : ℕ`, `davisQuotHom n` is discontinuous when `DavisModQuandle n` carries the
discrete topology `⊥`. -/
theorem not_continuous_davisQuotHom (n : ℕ) :
    ¬ @Continuous DavisQuandle (DavisModQuandle n) inferInstance ⊥ (davisQuotHom n) := by
  let _ : TopologicalSpace (DavisModQuandle n) := ⊥
  have _ : DiscreteTopology (DavisModQuandle n) := ⟨rfl⟩
  intro hcont
  have hopen : IsOpen (davisQuotHom n ⁻¹' {DavisModQuandle.infty n}) :=
    (isOpen_discrete {DavisModQuandle.infty n}).preimage hcont
  rw [preimage_davisQuotHom_infty] at hopen
  exact not_isOpen_singleton_davisInfty hopen

/-- Underlying abstract quandle of `DavisQuandle` is residually finite (separated by the finite
quotients `DavisModQuandle n`), even though `DavisQuandle` is not profinite as a topological
quandle. -/
theorem isResiduallyFiniteQuandle_davisQuandle : IsResiduallyFiniteQuandle DavisQuandle := by
  intro x y hne
  induction x using DavisQuandle.elimCases with
  | ofInt k₁ =>
    induction y using DavisQuandle.elimCases with
    | ofInt k₂ =>
      have hk : k₁ ≠ k₂ := fun h ↦ hne (congrArg DavisQuandle.ofInt h)
      let m : ℕ := (k₁ - k₂).natAbs + 1
      have _ : NeZero m := ⟨Nat.succ_ne_zero _⟩
      refine ⟨DavisModQuandle m, inferInstance, inferInstance, davisQuotHom m, ?_⟩
      intro heq
      have hz : (k₁ : ZMod m) = (k₂ : ZMod m) :=
        DavisModQuandle.ofZMod_injective (by simpa using heq)
      have hdvd : (m : ℤ) ∣ (k₂ - k₁) := (ZMod.intCast_eq_intCast_iff_dvd_sub k₁ k₂ m).mp hz
      have hle : m ≤ (k₂ - k₁).natAbs :=
        Int.natAbs_le_of_dvd_ne_zero hdvd (sub_ne_zero.mpr hk.symm)
      have hsymm : (k₂ - k₁).natAbs = (k₁ - k₂).natAbs := by rw [← neg_sub, Int.natAbs_neg]
      omega
    | infty =>
      exact ⟨DavisModQuandle 1, inferInstance, inferInstance, davisQuotHom 1, by simp⟩
    | s =>
      exact ⟨DavisModQuandle 1, inferInstance, inferInstance, davisQuotHom 1, by simp⟩
  | infty =>
    induction y using DavisQuandle.elimCases with
    | ofInt _ =>
      exact ⟨DavisModQuandle 1, inferInstance, inferInstance, davisQuotHom 1,
        by simp [Ne.symm (DavisModQuandle.ofZMod_ne_infty _)]⟩
    | infty => exact (hne rfl).elim
    | s =>
      exact ⟨DavisModQuandle 1, inferInstance, inferInstance, davisQuotHom 1, by simp⟩
  | s =>
    induction y using DavisQuandle.elimCases with
    | ofInt _ =>
      exact ⟨DavisModQuandle 1, inferInstance, inferInstance, davisQuotHom 1,
        by simp [Ne.symm (DavisModQuandle.ofZMod_ne_s _)]⟩
    | infty =>
      exact ⟨DavisModQuandle 1, inferInstance, inferInstance, davisQuotHom 1,
        by simp [Ne.symm (DavisModQuandle.infty_ne_s 1)]⟩
    | s => exact (hne rfl).elim

end DavisQuandle

end Papers.arxiv_2406_15387
