module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Chunlin Wang, "Expansions in completions of
   global function fields", arXiv:2404.09175v1, https://arxiv.org/abs/2404.09175. Original paper
   copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Algebra.Algebra.ZMod
public import Mathlib.Algebra.Field.ZMod
public import Mathlib.FieldTheory.AlgebraicClosure
public import TauCeti.FieldTheory.FunctionField.Place.Completion.Extension

import Mathlib.FieldTheory.PrimitiveElement
import Mathlib.RingTheory.Valuation.Discrete.RankOne
import Mathlib.Topology.Algebra.Module.FiniteDimension
import Mathlib.Topology.Algebra.Valued.NormedValued
import TauCeti.FieldTheory.FunctionField.ConstantField
import TauCeti.FieldTheory.IntermediateField.FieldRange
import TauCeti.FieldTheory.Minpoly.IsIntegrallyClosedIn

/-!
# Additive Closure in Characteristic `p` and Relative Algebraic Closures in Completions

This module formalizes additive closure in prime characteristic, the relative algebraic closure
`K^a` inside a place completion `K_v`, functoriality and tower multiplicativity along place
extensions, and the local algebraic-closure degree identity for finite separable extensions from
Section 3 of `arXiv:2404.09175v1` ("Expansions in completions of global function fields"). In
`Set.isAddClosed_iff_exists_submodule` and `Set.isAddClosed_iff_exists_subspace_of_charP`, the
nonemptiness hypothesis `hS : S.Nonempty` (`0 ∉ ∅`) is made explicit.

## Main declarations

* `Set.IsAddClosed`, `Set.isAddClosed_iff_exists_submodule`, and
  `Set.isAddClosed_iff_exists_subspace_of_charP`: additive closure and its characterization as the
  underlying set of an `𝔽_p`-linear subspace.
* `Place.algClosure`: the relative algebraic closure `K^a` of `K` inside `K_v`, as an
  intermediate field over the constant field.
* `Place.completionExtensionAlgHom`, `Place.algClosureExtension`,
  `Place.algClosureExtensionAlgHom`, and `Place.algClosureExtensionAlgebra`: functorial extensions
  `K_v →ₐ[k] L_w` and `K^a →ₐ[k] L^a` along an extension of places `w ∣ v`.
* `Place.restrict_trans`, `Place.finrank_completion_tower`, and `Place.finrank_algClosure_tower`:
  tower transitivity and degree multiplicativity for completions and local algebraic closures.
* `Place.finrank_algClosure_eq_of_isSeparable`: `[L^a : K^a] = [L_w : K_v]` for finite separable
  extensions.

## Source correspondence

* `Set.isAddClosed_iff_exists_submodule`: `arXiv:2404.09175v1`, Section 3, Lemma 3.3
  (`\label{add-cls set}`).
* `Place.finrank_algClosure_eq_of_isSeparable`: `arXiv:2404.09175v1`, Section 3, Lemma 3.6
  (`\label{separable case}`).
-/

public section

open scoped WithZero IntermediateField Polynomial

namespace Papers.arxiv_2404_09175

open TauCeti (Place)

namespace Set

/-- A subset `S` of an additive magma is **additively closed** if `x + y ∈ S` whenever
`x ∈ S` and `y ∈ S`. -/
def IsAddClosed {α : Type*} [Add α] (S : Set α) : Prop :=
  ∀ ⦃x⦄, x ∈ S → ∀ ⦃y⦄, y ∈ S → x + y ∈ S

/-- Definitional unfolding of `Set.IsAddClosed`. -/
theorem isAddClosed_def {α : Type*} [Add α] (S : Set α) :
    IsAddClosed S ↔ ∀ ⦃x⦄, x ∈ S → ∀ ⦃y⦄, y ∈ S → x + y ∈ S :=
  Iff.rfl

/-- Characterization of `Set.IsAddClosed` by pairwise membership. -/
@[simp, grind =]
theorem isAddClosed_iff {α : Type*} [Add α] (S : Set α) :
    IsAddClosed S ↔ ∀ ⦃x⦄, x ∈ S → ∀ ⦃y⦄, y ∈ S → x + y ∈ S :=
  Iff.rfl

/-- A nonempty subset of an `𝔽_p`-vector space is additively closed if and only if it is the
underlying set of an `𝔽_p`-subspace. -/
theorem isAddClosed_iff_exists_submodule {p : ℕ} [Fact p.Prime] {V : Type*} [AddCommGroup V]
    [Module (ZMod p) V] {S : Set V} (hS : S.Nonempty) :
    IsAddClosed S ↔ ∃ W : Submodule (ZMod p) V, (W : Set V) = S := by
  refine ⟨fun h ↦ ?_, ?_⟩
  · have hnsmul : ∀ {x : V}, x ∈ S → ∀ n : ℕ, 1 ≤ n → n • x ∈ S := by
      intro x hx n hn
      induction n with
      | zero => omega
      | succ m ih =>
        rcases Nat.eq_zero_or_pos m with rfl | hm
        · simpa using hx
        · rw [succ_nsmul]
          exact h (ih hm) hx
    have hzero : (0 : V) ∈ S := by
      obtain ⟨x₀, hx₀⟩ := hS
      have hp : (p : ℕ) • x₀ ∈ S := hnsmul hx₀ p (Fact.out : p.Prime).one_le
      rwa [← Nat.cast_smul_eq_nsmul (ZMod p), ZMod.natCast_self, zero_smul] at hp
    refine ⟨{
      carrier := S
      zero_mem' := hzero
      add_mem' := fun hx hy ↦ h hx hy
      smul_mem' := fun c {x} hx ↦ ?_ }, rfl⟩
    rcases eq_or_ne c 0 with rfl | hc
    · simpa using hzero
    · have hval : 1 ≤ c.val := Nat.pos_of_ne_zero ((ZMod.val_eq_zero c).not.mpr hc)
      have hsm : c.val • x ∈ S := hnsmul hx c.val hval
      rwa [← Nat.cast_smul_eq_nsmul (ZMod p), ZMod.natCast_zmod_val] at hsm
  · rintro ⟨W, rfl⟩ x hx y hy
    exact W.add_mem hx hy

/-- Specialization of `Set.isAddClosed_iff_exists_submodule` to a ring of prime characteristic
`p`, using the canonical `ZMod p`-algebra structure. -/
theorem isAddClosed_iff_exists_subspace_of_charP {p : ℕ} [Fact p.Prime] {K : Type*} [Ring K]
    [CharP K p] {S : Set K} (hS : S.Nonempty) :
    let _ := ZMod.algebra K p
    IsAddClosed S ↔ ∃ W : Submodule (ZMod p) K, (W : Set K) = S := by
  let _ := ZMod.algebra K p
  exact isAddClosed_iff_exists_submodule hS

end Set

namespace Place

open TauCeti (Place)

section AlgClosure

variable {k F : Type*} [Field k] [Field F] [Algebra k F] (P : TauCeti.Place k F)

/-- The relative algebraic closure `K^a` of the image of `F` inside the completion `P.Completion`,
viewed as an intermediate field over the constant field `k`. -/
noncomputable def algClosure : IntermediateField k P.Completion :=
  (algebraicClosure P.completionEmbedding.fieldRange P.Completion).restrictScalars k

/-- Definitional unfolding of `Place.algClosure`. -/
theorem algClosure_def :
    (algClosure P) =
      (algebraicClosure P.completionEmbedding.fieldRange P.Completion).restrictScalars k := by
  rw [algClosure]

/-- An element of the completion lies in `(algClosure P)` if and only if it is algebraic over the
image of `F`. -/
@[simp, grind =]
theorem mem_algClosure_iff {x : P.Completion} :
    x ∈ (algClosure P) ↔ IsAlgebraic P.completionEmbedding.fieldRange x := by
  rw [algClosure_def]
  exact (IntermediateField.mem_restrictScalars (K := k)).trans mem_algebraicClosure_iff

/-- Every element of `F` embeds into `(algClosure P)`. -/
theorem completionEmbedding_mem_algClosure (x : F) : P.completionEmbedding x ∈ (algClosure P) :=
  (mem_algClosure_iff P).mpr <| isAlgebraic_algebraMap
    (R := P.completionEmbedding.fieldRange) (⟨P.completionEmbedding x, x, rfl⟩)

/-- `(algClosure P)` is integrally closed (relatively algebraically closed) in `P.Completion`. -/
theorem isIntegrallyClosedIn_algClosure : IsIntegrallyClosedIn (algClosure P) P.Completion := by
  refine IsIntegrallyClosedIn.of_ringEquiv
    (TauCeti.isIntegrallyClosedIn_algebraicClosure (k := P.completionEmbedding.fieldRange)
      (F := P.Completion))
    { toFun := fun x ↦ ⟨x.1, (mem_algClosure_iff P).mpr (mem_algebraicClosure_iff.mp x.2)⟩
      invFun := fun x ↦ ⟨x.1, mem_algebraicClosure_iff.mpr ((mem_algClosure_iff P).mp x.2)⟩
      left_inv := fun _ ↦ rfl
      right_inv := fun _ ↦ rfl
      map_mul' := fun _ _ ↦ rfl
      map_add' := fun _ _ ↦ rfl }
    (RingEquiv.refl P.Completion) fun _ ↦ rfl

end AlgClosure

section Extension

variable {k K L : Type*} [Field k] [Field K] [Field L]
  [Algebra k K] [Algebra k L] [Algebra K L] [IsScalarTower k K L]
  [Algebra.IsIntegral K L] (v : TauCeti.Place k K) (w : TauCeti.Place k L) (hw : w.restrict k K = v)

/-- The canonical `k`-algebra embedding `K_v →ₐ[k] L_w` induced by `w ∣ v`. -/
noncomputable def completionExtensionAlgHom : v.Completion →ₐ[k] w.Completion :=
  { v.completionExtension w hw with
    commutes' := fun c ↦ by
      simpa only [RingHom.toMonoidHom_eq_coe, OneHom.toFun_eq_coe, MonoidHom.toOneHom_coe,
        MonoidHom.coe_ofClass, Algebra.algebraMap_self_apply] using
        v.completionExtension_algebraMap w hw c }

/-- Definitional unfolding of `Place.completionExtensionAlgHom`. -/
theorem completionExtensionAlgHom_def :
    (completionExtensionAlgHom v w hw : v.Completion →+* w.Completion) =
      v.completionExtension w hw := by rw [completionExtensionAlgHom]; rfl

/-- Evaluating `completionExtensionAlgHom` recovers `completionExtension`. -/
@[simp, grind =]
theorem completionExtensionAlgHom_apply (x : v.Completion) :
    completionExtensionAlgHom v w hw x = v.completionExtension w hw x := by
  rw [completionExtensionAlgHom]; rfl

/-- The completion extension maps `K^a` into `L^a`. -/
theorem completionExtension_mem_algClosure {x : v.Completion} (hx : x ∈ algClosure v) :
    v.completionExtension w hw x ∈ (algClosure w) := by
  rw [mem_algClosure_iff] at hx ⊢
  let φ : v.completionEmbedding.fieldRange →+* w.completionEmbedding.fieldRange :=
    { toFun := fun y ↦ ⟨v.completionExtension w hw y, by
        obtain ⟨u, hu⟩ := y.2
        refine ⟨algebraMap K L u, ?_⟩
        simp only [AlgHom.toRingHom_eq_coe, RingHom.coe_coe] at hu ⊢
        rw [← hu, v.completionExtension_completionEmbedding]⟩
      map_one' := Subtype.ext (map_one _)
      map_mul' := fun _ _ ↦ Subtype.ext (map_mul _ _ _)
      map_zero' := Subtype.ext (map_zero _)
      map_add' := fun _ _ ↦ Subtype.ext (map_add _ _ _) }
  have hφ_inj : Function.Injective φ := fun a b h ↦ Subtype.ext <|
    (v.completionExtension w hw).injective (congrArg Subtype.val h)
  exact hx.ringHom_of_comp_eq φ (v.completionExtension w hw) hφ_inj (RingHom.ext fun _ ↦ rfl)

/-- The induced ring homomorphism `K^a →+* L^a` between relative algebraic closures. -/
noncomputable def algClosureExtension : (algClosure v) →+* (algClosure w) where
  toFun x := ⟨v.completionExtension w hw x, completionExtension_mem_algClosure v w hw x.2⟩
  map_one' := Subtype.ext (map_one _)
  map_mul' _ _ := Subtype.ext (map_mul _ _ _)
  map_zero' := Subtype.ext (map_zero _)
  map_add' _ _ := Subtype.ext (map_add _ _ _)

/-- Coercing `algClosureExtension` to `L_w` agrees with `completionExtension`. -/
@[simp, grind =]
theorem coe_algClosureExtension (x : algClosure v) :
    (algClosureExtension v w hw x : w.Completion) = v.completionExtension w hw x := by
  rw [algClosureExtension]; rfl

/-- The induced `k`-algebra homomorphism `K^a →ₐ[k] L^a` between relative algebraic closures. -/
noncomputable def algClosureExtensionAlgHom : (algClosure v) →ₐ[k] (algClosure w) where
  toRingHom := algClosureExtension v w hw
  commutes' c := Subtype.ext (by
    simpa [coe_algClosureExtension] using v.completionExtension_algebraMap w hw c)

/-- Definitional unfolding of `Place.algClosureExtensionAlgHom`. -/
theorem algClosureExtensionAlgHom_def :
    (algClosureExtensionAlgHom v w hw : (algClosure v) →+* algClosure w) =
      algClosureExtension v w hw := by rw [algClosureExtensionAlgHom]; rfl

/-- Evaluating `algClosureExtensionAlgHom` recovers `algClosureExtension`. -/
@[simp, grind =]
theorem algClosureExtensionAlgHom_apply (x : algClosure v) :
    algClosureExtensionAlgHom v w hw x = algClosureExtension v w hw x := by
  rw [algClosureExtensionAlgHom]; rfl

/-- The algebra structure on `L^a` over `K^a` induced by `w ∣ v`. Installed locally where
needed. -/
@[instance_reducible]
noncomputable def algClosureExtensionAlgebra : Algebra (algClosure v) (algClosure w) :=
  (algClosureExtension v w hw).toAlgebra

/-- The algebra map of `algClosureExtensionAlgebra` is `algClosureExtension`. -/
theorem algebraMap_algClosureExtensionAlgebra :
    let _ := algClosureExtensionAlgebra v w hw
    algebraMap (algClosure v) (algClosure w) = algClosureExtension v w hw := by
  dsimp only
  rw [algClosureExtensionAlgebra, RingHom.algebraMap_toAlgebra]

/-- Coercing `algebraMap (algClosure v) (algClosure w)` to `w.Completion` agrees with
`completionExtension`. -/
theorem coe_algebraMap_algClosureExtensionAlgebra (x : algClosure v) :
    let _ := algClosureExtensionAlgebra v w hw
    (algebraMap (algClosure v) (algClosure w) x : w.Completion) = v.completionExtension w hw x := by
  dsimp only
  rw [algClosureExtensionAlgebra, RingHom.algebraMap_toAlgebra]
  exact coe_algClosureExtension v w hw x

end Extension

private theorem finrank_comp_fieldRange {k A B C : Type*} [Field k] [Field A] [Field B] [Field C]
    [Algebra k A] [Algebra k B] [Algebra k C] (f : A →ₐ[k] B) (g : B →ₐ[k] C) :
    Module.finrank (g.comp f).fieldRange C =
      Module.finrank f.fieldRange B * Module.finrank g.fieldRange C := by
  have hle : (g.comp f).fieldRange ≤ g.fieldRange := by
    rw [AlgHom.fieldRange_eq_map, AlgHom.fieldRange_eq_map, ← IntermediateField.map_map]
    exact IntermediateField.map_mono g le_top
  rw [← IntermediateField.relfinrank_mul_finrank_top hle]
  congr 1
  rw [AlgHom.fieldRange_eq_map, AlgHom.fieldRange_eq_map, ← IntermediateField.map_map,
    ← AlgHom.fieldRange_eq_map, AlgHom.fieldRange_eq_map, IntermediateField.relfinrank_map_map,
    IntermediateField.relfinrank_top_right]

section Tower

variable {k K M L : Type*} [Field k] [Field K] [Field M] [Field L]
  [Algebra k K] [Algebra k M] [Algebra k L]
  [Algebra K M] [Algebra M L] [Algebra K L]
  [IsScalarTower k K M] [IsScalarTower k M L] [IsScalarTower k K L] [IsScalarTower K M L]
  [Algebra.IsIntegral K M] [Algebra.IsIntegral M L]
  (v : TauCeti.Place k K) (u : TauCeti.Place k M) (w : TauCeti.Place k L)
  (hu : u.restrict k K = v) (hwu : w.restrict k M = u)

include hu hwu in
/-- Place restriction is transitive across an integral tower `K / M / L`. -/
theorem restrict_trans :
    let _ : Algebra.IsIntegral K L := Algebra.IsIntegral.trans M
    w.restrict k K = v := by
  let _ : Algebra.IsIntegral K L := Algebra.IsIntegral.trans M
  rw [← hu, ← hwu]
  exact (w.restrict_restrict (k₀ := k) (F₀ := K) (k₁ := k) (F₁ := M)).symm

/-- Completion extension degrees multiply across an integral tower of places `w ∣ u ∣ v`. -/
theorem finrank_completion_tower :
    let _ : Algebra.IsIntegral K L := Algebra.IsIntegral.trans M
    Module.finrank (completionExtensionAlgHom v w (restrict_trans v u w hu hwu)).fieldRange
        w.Completion =
      Module.finrank (completionExtensionAlgHom v u hu).fieldRange u.Completion *
        Module.finrank (completionExtensionAlgHom u w hwu).fieldRange w.Completion := by
  let _ : Algebra.IsIntegral K L := Algebra.IsIntegral.trans M
  have hcomp : (completionExtensionAlgHom u w hwu).comp (completionExtensionAlgHom v u hu) =
      completionExtensionAlgHom v w (restrict_trans v u w hu hwu) := by
    ext x
    simp only [AlgHom.comp_apply, completionExtensionAlgHom_apply]
    exact congrArg (fun f : v.Completion →+* w.Completion ↦ f x)
      (v.completionExtension_comp (k' := k) (F' := M) (k'' := k) (F'' := L) u hu w hwu)
  rw [← hcomp]
  exact finrank_comp_fieldRange _ _

/-- Relative algebraic closure extension degrees multiply across an integral tower of places
`w ∣ u ∣ v`. -/
theorem finrank_algClosure_tower :
    let _ : Algebra.IsIntegral K L := Algebra.IsIntegral.trans M
    Module.finrank (algClosureExtensionAlgHom v w (restrict_trans v u w hu hwu)).fieldRange
        (algClosure w) =
      Module.finrank (algClosureExtensionAlgHom v u hu).fieldRange (algClosure u) *
        Module.finrank (algClosureExtensionAlgHom u w hwu).fieldRange (algClosure w) := by
  let _ : Algebra.IsIntegral K L := Algebra.IsIntegral.trans M
  have hcomp : (algClosureExtensionAlgHom u w hwu).comp (algClosureExtensionAlgHom v u hu) =
      algClosureExtensionAlgHom v w (restrict_trans v u w hu hwu) := by
    ext x
    simp only [AlgHom.comp_apply, algClosureExtensionAlgHom_apply, coe_algClosureExtension]
    exact congrArg (fun f : v.Completion →+* w.Completion ↦ f x)
      (v.completionExtension_comp (k' := k) (F' := M) (k'' := k) (F'' := L) u hu w hwu)
  rw [← hcomp]
  exact finrank_comp_fieldRange _ _

end Tower

section TopologicalHelpers

open scoped Valued

variable {k K L : Type*} [Field k] [Field K] [Field L]
  [Algebra k K] [Algebra k L] [Algebra K L] [IsScalarTower k K L]
  [Algebra.IsIntegral K L] (v : TauCeti.Place k K) (w : TauCeti.Place k L) (hw : w.restrict k K = v)

private theorem isClosed_submodule_completion_of_finiteDimensional
    (S : Submodule (completionExtensionAlgHom v w hw).fieldRange w.Completion)
    [FiniteDimensional (completionExtensionAlgHom v w hw).fieldRange S] :
    IsClosed (S : Set w.Completion) := by
  let _ := v.completionExtensionAlgebra w hw
  have hv_eq : (Valued.v : Valuation v.Completion ℤᵐ⁰) = v.completionPlace.valuation :=
    Valuation.ext fun x ↦ (v.completionPlace_valuation x).symm
  have _inst_disc : Valuation.IsRankOneDiscrete (Valued.v : Valuation v.Completion ℤᵐ⁰) :=
    hv_eq ▸ inferInstance
  let _ : Valuation.RankOne (Valued.v : Valuation v.Completion ℤᵐ⁰) :=
    Valuation.IsRankOneDiscrete.rankOne _ (by norm_num : (1 : NNReal) < 2)
  have hsmul : (fun p : v.Completion × w.Completion ↦ p.1 • p.2) =
      fun p ↦ v.completionExtension w hw p.1 * p.2 :=
    funext fun p ↦ by rw [Algebra.smul_def, v.algebraMap_completionExtensionAlgebra w hw]
  have : ContinuousSMul v.Completion w.Completion := by
    refine ⟨?_⟩
    rw [hsmul]
    exact Continuous.mul
      ((v.continuous_completionExtension w hw).comp continuous_fst) continuous_snd
  let Ev := (completionExtensionAlgHom v w hw).fieldRange
  let e : v.Completion ≃+* Ev := (completionExtensionAlgHom v w hw).equivFieldRange.toRingEquiv
  let S' : Submodule v.Completion w.Completion :=
    { carrier := S
      zero_mem' := S.zero_mem
      add_mem' := fun ha hb ↦ S.add_mem ha hb
      smul_mem' := fun c {x} hx ↦ by
        have hsm : (c • x : w.Completion) =
            (completionExtensionAlgHom v w hw).equivFieldRange c • x := by
          rw [Algebra.smul_def, Algebra.smul_def, v.algebraMap_completionExtensionAlgebra w hw,
            IntermediateField.algebraMap_apply, AlgHom.equivFieldRange_apply_coe,
            completionExtensionAlgHom_apply]
        rw [hsm]
        exact S.smul_mem _ hx }
  have hfin : FiniteDimensional v.Completion S' := by
    classical
    obtain ⟨s, hs⟩ := Module.Finite.fg_top (R := Ev) (M := S)
    let t : Finset S' := s.attach.map
      ⟨fun i ↦ ⟨(i.1 : w.Completion), i.1.2⟩, fun a b h ↦
        Subtype.ext (Subtype.ext (congrArg Subtype.val h))⟩
    refine Module.Finite.of_fg_top ⟨t, eq_top_iff.mpr fun x _ ↦ ?_⟩
    have hx_top : (⟨x.1, x.2⟩ : S) ∈ Submodule.span Ev (s : Set S) := hs ▸ Submodule.mem_top
    obtain ⟨g, _, hg⟩ := Submodule.mem_span_finset.mp hx_top
    have hsum : x = ∑ a ∈ s.attach, e.symm (g a.1) •
        (⟨(a.1 : w.Completion), a.1.2⟩ : S') := by
      apply Subtype.ext
      have hcoe := congrArg (fun u : S ↦ (u : w.Completion)) hg
      rw [← hcoe]
      conv_lhs => rw [← Finset.sum_attach s fun a ↦ g a • a]
      push_cast
      refine Finset.sum_congr rfl fun a _ ↦ ?_
      rw [Algebra.smul_def, Algebra.smul_def, v.algebraMap_completionExtensionAlgebra w hw,
        IntermediateField.algebraMap_apply]
      have he : v.completionExtension w hw (e.symm (g a.1)) = (g a.1 : w.Completion) := by
        change ((completionExtensionAlgHom v w hw).equivFieldRange
          ((completionExtensionAlgHom v w hw).equivFieldRange.symm (g a.1)) : w.Completion) =
          (g a.1 : w.Completion)
        simp
      rw [he]
    rw [hsum]
    refine Submodule.sum_mem _ fun a _ ↦ Submodule.smul_mem _ _ (Submodule.subset_span ?_)
    exact Finset.mem_coe.mpr (Finset.mem_map.mpr ⟨a, Finset.mem_attach s _, rfl⟩)
  exact Submodule.isClosed_of_finiteDimensional S'

/-- The image of `v.Completion` inside `w.Completion` under `completionExtensionAlgHom` is
topologically closed. -/
theorem isClosed_fieldRange_completionExtensionAlgHom :
    IsClosed ((completionExtensionAlgHom v w hw).fieldRange : Set w.Completion) := by
  let Ev := (completionExtensionAlgHom v w hw).fieldRange
  let S : Submodule Ev w.Completion := Submodule.span Ev {(1 : w.Completion)}
  have hsub : (Ev : Set w.Completion) = (S : Set w.Completion) := by
    ext x
    simp only [S, SetLike.mem_coe, Submodule.mem_span_singleton, Algebra.smul_def, mul_one,
      IntermediateField.algebraMap_apply]
    exact ⟨fun hx ↦ ⟨⟨x, hx⟩, rfl⟩, fun ⟨y, hy⟩ ↦ hy ▸ y.2⟩
  have hfin : FiniteDimensional Ev S := Module.Finite.of_fg (Submodule.fg_span_singleton _)
  rw [hsub]
  exact isClosed_submodule_completion_of_finiteDimensional v w hw S

private theorem isIntegral_completionEmbedding_over (S : IntermediateField k w.Completion)
    (hS : ∀ c : K, v.completionExtension w hw (v.completionEmbedding c) ∈ S) (z : L) :
    IsIntegral S (w.completionEmbedding z) := by
  have hz : IsIntegral K z := Algebra.IsIntegral.isIntegral z
  let φ : K →+* S :=
    { toFun := fun c ↦ ⟨v.completionExtension w hw (v.completionEmbedding c), hS c⟩
      map_one' := Subtype.ext (by simp)
      map_mul' := fun _ _ ↦ Subtype.ext (by simp)
      map_zero' := Subtype.ext (by simp)
      map_add' := fun _ _ ↦ Subtype.ext (by simp) }
  have hcomp : (algebraMap S w.Completion).comp φ =
      w.completionEmbedding.toRingHom.comp (algebraMap K L) := by
    ext c
    exact v.completionExtension_completionEmbedding w hw c
  refine ⟨(minpoly K z).map φ, (minpoly.monic hz).map φ, ?_⟩
  have h0 := congrArg w.completionEmbedding.toRingHom (minpoly.aeval K z)
  rw [Polynomial.aeval_def, Polynomial.hom_eval₂, map_zero] at h0
  rw [Polynomial.eval₂_map, hcomp]
  exact h0

/-- An element of `v.Completion` whose image in `w.Completion` lies in `algClosure w` already lies
in `algClosure v`. -/
theorem mem_algClosure_of_completionExtension_mem_algClosure {y : v.Completion}
    (hy : v.completionExtension w hw y ∈ algClosure w) : y ∈ (algClosure v) := by
  rw [mem_algClosure_iff]
  let MK : IntermediateField k w.Completion :=
    (v.completionEmbedding.fieldRange).map (completionExtensionAlgHom v w hw)
  have hMK_K : ∀ c : K, v.completionExtension w hw (v.completionEmbedding c) ∈ MK := fun c ↦
    ⟨v.completionEmbedding c, ⟨c, rfl⟩, rfl⟩
  let Msup : IntermediateField MK w.Completion :=
    IntermediateField.adjoin MK (w.completionEmbedding.fieldRange : Set w.Completion)
  have hsup_alg : Algebra.IsAlgebraic MK Msup := by
    refine (IntermediateField.isAlgebraic_adjoin_iff_isAlgebraic MK w.Completion).mpr ?_
    rintro _ ⟨z, rfl⟩
    exact isAlgebraic_iff_isIntegral.mpr (isIntegral_completionEmbedding_over v w hw MK hMK_K z)
  have hB_le : w.completionEmbedding.fieldRange.toSubfield ≤ Msup.toSubfield := fun _ h ↦
    IntermediateField.subset_adjoin MK _ h
  let _ : Algebra w.completionEmbedding.fieldRange Msup := (Subfield.inclusion hB_le).toAlgebra
  have _ : IsScalarTower w.completionEmbedding.fieldRange Msup w.Completion :=
    IsScalarTower.of_algebraMap_eq fun _ ↦ rfl
  have hx_B : IsIntegral w.completionEmbedding.fieldRange (v.completionExtension w hw y) :=
    isAlgebraic_iff_isIntegral.mp ((mem_algClosure_iff w).mp hy)
  have hx_Msup : IsIntegral Msup (v.completionExtension w hw y) := IsIntegral.tower_top hx_B
  have : Algebra.IsIntegral MK Msup := Algebra.isAlgebraic_iff_isIntegral.mp hsup_alg
  have hMK : IsAlgebraic MK (v.completionExtension w hw y) :=
    isAlgebraic_iff_isIntegral.mpr (isIntegral_trans (R := MK) (A := Msup) _ hx_Msup)
  let ψ : v.completionEmbedding.fieldRange →+* MK :=
    { toFun := fun u ↦ ⟨completionExtensionAlgHom v w hw u.1, ⟨u.1, u.2, rfl⟩⟩
      map_one' := Subtype.ext (map_one _)
      map_mul' := fun _ _ ↦ Subtype.ext (map_mul _ _ _)
      map_zero' := Subtype.ext (map_zero _)
      map_add' := fun _ _ ↦ Subtype.ext (map_add _ _ _) }
  have hψ_surj : Function.Surjective ψ := by
    rintro ⟨_, u, hu, rfl⟩
    exact ⟨⟨u, hu⟩, rfl⟩
  exact hMK.of_ringHom_of_comp_eq ψ (v.completionExtension w hw) hψ_surj
    (v.completionExtension w hw).injective (RingHom.ext fun _ ↦ rfl)

end TopologicalHelpers

section SeparableCase

variable {k K L : Type*} [Field k] [Field K] [Field L]
  [Algebra k K] [Algebra k L] [Algebra K L] [IsScalarTower k K L]

private theorem range_completionEmbedding_le_adjoin [Algebra.IsIntegral K L]
    (v : TauCeti.Place k K) (w : TauCeti.Place k L) (hw : w.restrict k K = v)
    (S : IntermediateField k w.Completion)
    (hS : ∀ c : K, v.completionExtension w hw (v.completionEmbedding c) ∈ S)
    {α : L} (hα : K⟮α⟯ = ⊤) (z : L) :
    w.completionEmbedding z ∈ IntermediateField.adjoin S {w.completionEmbedding α} := by
  let Ssub : Subfield L :=
    (IntermediateField.adjoin S {w.completionEmbedding α}).toSubfield.comap
      w.completionEmbedding.toRingHom
  let M : IntermediateField K L := Ssub.toIntermediateField fun c ↦ by
    change w.completionEmbedding (algebraMap K L c) ∈
      IntermediateField.adjoin S {w.completionEmbedding α}
    rw [← v.completionExtension_completionEmbedding w hw c]
    exact (IntermediateField.adjoin S {w.completionEmbedding α}).algebraMap_mem ⟨_, hS c⟩
  have hαM : α ∈ M := IntermediateField.mem_adjoin_simple_self S (w.completionEmbedding α)
  have hM : M = ⊤ := top_le_iff.mp (hα ▸ IntermediateField.adjoin_simple_le_iff.mpr hαM)
  have hzM : z ∈ M := hM.symm ▸ IntermediateField.mem_top
  exact hzM

open TauCeti.IntermediateField
  (finrank_adjoin_simple_eq_finrank_adjoin_simple_of_isIntegrallyClosedIn) in
/-- If `L / K` is a finite separable extension and `w ∣ v` is an extension of places over `k`,
then `[L^a : K^a] = [L_w : K_v]`. -/
theorem finrank_algClosure_eq_of_isSeparable [FiniteDimensional K L] [Algebra.IsSeparable K L]
    (v : TauCeti.Place k K) (w : TauCeti.Place k L) (hw : w.restrict k K = v) :
    Module.finrank (algClosureExtensionAlgHom v w hw).fieldRange (algClosure w) =
      Module.finrank (completionExtensionAlgHom v w hw).fieldRange w.Completion := by
  obtain ⟨α, hα⟩ := Field.exists_primitive_element K L
  let α' : w.Completion := w.completionEmbedding α
  let Ev := (completionExtensionAlgHom v w hw).fieldRange
  let Ea : IntermediateField k w.Completion :=
    (algClosure v).map (completionExtensionAlgHom v w hw)
  have hEv_K : ∀ c : K, v.completionExtension w hw (v.completionEmbedding c) ∈ Ev :=
    fun c ↦ ⟨v.completionEmbedding c, rfl⟩
  have hEa_K : ∀ c : K, v.completionExtension w hw (v.completionEmbedding c) ∈ Ea :=
    fun c ↦ ⟨v.completionEmbedding c, completionEmbedding_mem_algClosure v c, rfl⟩
  have hα'_int_Ev : IsIntegral Ev α' := isIntegral_completionEmbedding_over v w hw Ev hEv_K α
  have hα'_int_Ea : IsIntegral Ea α' := isIntegral_completionEmbedding_over v w hw Ea hEa_K α
  have hEvα'_top : IntermediateField.adjoin Ev {α'} = ⊤ := by
    have hclosed : IsClosed ((IntermediateField.adjoin Ev {α'}).toSubmodule : Set w.Completion) :=
      have : FiniteDimensional Ev (IntermediateField.adjoin Ev {α'}).toSubmodule :=
        IntermediateField.adjoin.finiteDimensional hα'_int_Ev
      isClosed_submodule_completion_of_finiteDimensional v w hw _
    have hrange : Set.range w.completionEmbedding ⊆
        (IntermediateField.adjoin Ev {α'} : Set w.Completion) := by
      rintro _ ⟨z, rfl⟩
      exact range_completionEmbedding_le_adjoin v w hw Ev hEv_K hα z
    have huniv : ((IntermediateField.adjoin Ev {α'}).toSubmodule : Set w.Completion) = Set.univ :=
      Set.eq_univ_of_subset (hclosed.closure_subset_iff.mpr hrange)
        w.denseRange_completionEmbedding.closure_range
    exact eq_top_iff.mpr fun x _ ↦ by
      have hx : x ∈ ((IntermediateField.adjoin Ev {α'}).toSubmodule : Set w.Completion) :=
        huniv ▸ Set.mem_univ x
      exact hx
  have hfin_Ev : FiniteDimensional Ev w.Completion := by
    have : FiniteDimensional Ev (IntermediateField.adjoin Ev {α'}) :=
      IntermediateField.adjoin.finiteDimensional hα'_int_Ev
    exact ((IntermediateField.equivOfEq hEvα'_top).trans
      IntermediateField.topEquiv).toLinearEquiv.finiteDimensional
  have hEa_le_Ev : Ea ≤ Ev := by rintro _ ⟨x, _, rfl⟩; exact ⟨x, rfl⟩
  have hEa_le_wa : Ea ≤ (algClosure w) := by
    rintro _ ⟨x, hx, rfl⟩; exact completionExtension_mem_algClosure v w hw hx
  let _ : Algebra Ea Ev := (IntermediateField.inclusion hEa_le_Ev).toAlgebra
  have _ : IsScalarTower Ea Ev w.Completion := IsScalarTower.of_algebraMap_eq fun _ ↦ rfl
  let _ : Algebra Ea (algClosure w) := (IntermediateField.inclusion hEa_le_wa).toAlgebra
  have _ : IsScalarTower Ea (algClosure w) w.Completion :=
    IsScalarTower.of_algebraMap_eq fun _ ↦ rfl
  have hEa_ic : IsIntegrallyClosedIn Ea Ev := by
    let e : v.Completion ≃+* Ev := (completionExtensionAlgHom v w hw).equivFieldRange.toRingEquiv
    let σ : (algClosure v) ≃+* Ea :=
      { toFun := fun x ↦ ⟨completionExtensionAlgHom v w hw x, ⟨x.1, x.2, rfl⟩⟩
        invFun := fun y ↦ ⟨(completionExtensionAlgHom v w hw).equivFieldRange.symm
          ⟨y.1, hEa_le_Ev y.2⟩, by
            obtain ⟨x, hx, hxy⟩ := y.2
            have hsym : (completionExtensionAlgHom v w hw).equivFieldRange.symm
                ⟨y.1, hEa_le_Ev y.2⟩ = x :=
              (completionExtensionAlgHom v w hw).equivFieldRange.symm_apply_eq.mpr
                (Subtype.ext hxy.symm)
            simpa [hsym] using hx⟩
        left_inv := fun x ↦ Subtype.ext <|
          (completionExtensionAlgHom v w hw).equivFieldRange.symm_apply_apply x.1
        right_inv := fun y ↦ Subtype.ext <| by
          change ((completionExtensionAlgHom v w hw).equivFieldRange
            ((completionExtensionAlgHom v w hw).equivFieldRange.symm ⟨y.1, hEa_le_Ev y.2⟩) :
              w.Completion) = y.1
          simp
        map_mul' := fun _ _ ↦ Subtype.ext (map_mul _ _ _)
        map_add' := fun _ _ ↦ Subtype.ext (map_add _ _ _) }
    exact IsIntegrallyClosedIn.of_ringEquiv (isIntegrallyClosedIn_algClosure v) σ e
      fun r ↦ Subtype.ext rfl
  have hwa_int_Ea : ∀ β : (algClosure w), IsIntegral Ea (β : w.Completion) := by
    intro β
    let Eaα' := IntermediateField.adjoin Ea {α'}
    have hB_le : w.completionEmbedding.fieldRange.toSubfield ≤ Eaα'.toSubfield := by
      rintro _ ⟨z, rfl⟩; exact range_completionEmbedding_le_adjoin v w hw Ea hEa_K hα z
    have hβ_B : IsIntegral w.completionEmbedding.fieldRange (β : w.Completion) :=
      isAlgebraic_iff_isIntegral.mp ((mem_algClosure_iff w).mp β.2)
    let _ : Algebra w.completionEmbedding.fieldRange Eaα' := (Subfield.inclusion hB_le).toAlgebra
    have : IsScalarTower w.completionEmbedding.fieldRange Eaα' w.Completion :=
      IsScalarTower.of_algebraMap_eq fun _ ↦ rfl
    have hβ_Eaα' : IsIntegral Eaα' (β : w.Completion) := IsIntegral.tower_top hβ_B
    have : FiniteDimensional Ea Eaα' := IntermediateField.adjoin.finiteDimensional hα'_int_Ea
    have : Algebra.IsIntegral Ea Eaα' := Algebra.IsIntegral.of_finite Ea Eaα'
    exact isIntegral_trans (β : w.Completion) hβ_Eaα'
  have hsep_Ev : Algebra.IsSeparable Ev w.Completion := by
    have hα_sep : (minpoly K α).Separable := Algebra.IsSeparable.isSeparable K α
    let φ : K →+* Ev := (completionExtensionAlgHom v w hw).equivFieldRange.toRingHom.comp
      v.completionEmbedding.toRingHom
    have hcomp : (algebraMap Ev w.Completion).comp φ =
        w.completionEmbedding.toRingHom.comp (algebraMap K L) := by
      ext c; exact v.completionExtension_completionEmbedding w hw c
    have hroot : Polynomial.aeval α' ((minpoly K α).map φ) = 0 := by
      have h0 := congrArg w.completionEmbedding.toRingHom (minpoly.aeval K α)
      rw [Polynomial.aeval_def, Polynomial.hom_eval₂, map_zero] at h0
      rw [Polynomial.aeval_def, Polynomial.eval₂_map, hcomp]
      exact h0
    have hα'_sep : IsSeparable Ev α' :=
      (Polynomial.Separable.map hα_sep).of_dvd (minpoly.dvd Ev α' hroot)
    have : Algebra.IsSeparable Ev (IntermediateField.adjoin Ev {α'}) :=
      (IntermediateField.isSeparable_adjoin_iff_isSeparable Ev w.Completion).mpr <| by
        rintro _ rfl; exact hα'_sep
    exact AlgEquiv.Algebra.isSeparable
      ((IntermediateField.equivOfEq hEvα'_top).trans IntermediateField.topEquiv)
  have hwa_sep_Ea : ∀ β : (algClosure w), IsSeparable Ea (β : w.Completion) := by
    intro β
    have hmin := TauCeti.minpoly.map_algebraMap_of_isIntegrallyClosedIn hEa_ic (hwa_int_Ea β)
    have hsep_v : (minpoly Ev (β : w.Completion)).Separable :=
      Algebra.IsSeparable.isSeparable Ev (β : w.Completion)
    rw [← hmin, Polynomial.separable_map] at hsep_v
    exact hsep_v
  have hmem_adjoin : ∀ β : (algClosure w),
      (β : w.Completion) ∈ IntermediateField.adjoin Ea {α'} := by
    intro β
    let M : IntermediateField Ea w.Completion :=
      IntermediateField.adjoin Ea ({α', (β : w.Completion)} : Set w.Completion)
    have hM_int : ∀ x ∈ ({α', (β : w.Completion)} : Set w.Completion), IsIntegral Ea x := by
      rintro x (rfl | rfl)
      · exact hα'_int_Ea
      · exact hwa_int_Ea β
    have hM_sep : ∀ x ∈ ({α', (β : w.Completion)} : Set w.Completion), IsSeparable Ea x := by
      rintro x (rfl | rfl)
      · exact hwa_sep_Ea ⟨α', completionEmbedding_mem_algClosure w α⟩
      · exact hwa_sep_Ea β
    have : FiniteDimensional Ea M := IntermediateField.finiteDimensional_adjoin hM_int
    have : Algebra.IsSeparable Ea M :=
      (IntermediateField.isSeparable_adjoin_iff_isSeparable Ea w.Completion).mpr hM_sep
    obtain ⟨θ₀, hθ₀⟩ := Field.exists_primitive_element Ea M
    let θ : w.Completion := θ₀
    have hθ_int : IsIntegral Ea θ := (IsIntegral.of_finite Ea θ₀).map M.val
    have hEaθ_eq_M : IntermediateField.adjoin Ea {θ} = M := by
      refine le_antisymm (IntermediateField.adjoin_simple_le_iff.mpr θ₀.2) fun x hx ↦ ?_
      have hxM : (⟨x, hx⟩ : M) ∈ IntermediateField.adjoin Ea {θ₀} :=
        hθ₀.symm ▸ IntermediateField.mem_top
      have him : M.val ⟨x, hx⟩ ∈ (IntermediateField.adjoin Ea {θ₀}).map M.val :=
        ⟨⟨x, hx⟩, hxM, rfl⟩
      simpa [IntermediateField.adjoin_map, θ] using him
    have hfin_θ : Module.finrank Ea M ≤ Module.finrank Ea (IntermediateField.adjoin Ea {α'}) := by
      have hθ := finrank_adjoin_simple_eq_finrank_adjoin_simple_of_isIntegrallyClosedIn
        hEa_ic hθ_int
      have hα' := finrank_adjoin_simple_eq_finrank_adjoin_simple_of_isIntegrallyClosedIn
        hEa_ic hα'_int_Ea
      rw [← hEaθ_eq_M, ← hθ, ← hα']
      have htop_ev : Module.finrank Ev (IntermediateField.adjoin Ev {α'}) =
          Module.finrank Ev w.Completion :=
        ((IntermediateField.equivOfEq hEvα'_top).trans
          IntermediateField.topEquiv).toLinearEquiv.finrank_eq
      rw [htop_ev]
      exact Submodule.finrank_le (IntermediateField.adjoin Ev {θ}).toSubmodule
    have hα'_le_M : IntermediateField.adjoin Ea {α'} ≤ M :=
      IntermediateField.adjoin_simple_le_iff.mpr (IntermediateField.subset_adjoin Ea _ (by simp))
    exact (IntermediateField.eq_of_le_of_finrank_le hα'_le_M hfin_θ) ▸
      IntermediateField.subset_adjoin Ea _ (by simp)
  have hEaα'_eq_wa : (IntermediateField.adjoin Ea {α'}).restrictScalars k = (algClosure w) := by
    refine le_antisymm ?_ (fun x hx ↦ hmem_adjoin ⟨x, hx⟩)
    let M' : IntermediateField Ea w.Completion :=
      (algClosure w).toSubfield.toIntermediateField fun c ↦ hEa_le_wa c.2
    have hle : IntermediateField.adjoin Ea {α'} ≤ M' :=
      IntermediateField.adjoin_simple_le_iff.mpr (completionEmbedding_mem_algClosure w α)
    exact fun x hx ↦ hle hx
  have hRa_eq_Ea :
      ((algClosureExtensionAlgHom v w hw).fieldRange).map (algClosure w).val = Ea := by
    ext x
    simp only [IntermediateField.mem_map, AlgHom.mem_fieldRange,
      algClosureExtensionAlgHom_apply, Ea]
    constructor
    · rintro ⟨_, ⟨y, rfl⟩, rfl⟩
      exact ⟨y.1, y.2, by simp [coe_algClosureExtension v w hw y]⟩
    · rintro ⟨y, hy, hyx⟩
      refine ⟨algClosureExtension v w hw ⟨y, hy⟩, ⟨⟨y, hy⟩, rfl⟩, ?_⟩
      change ((algClosureExtension v w hw ⟨y, hy⟩ : algClosure w) : w.Completion) = x
      rw [coe_algClosureExtension v w hw ⟨y, hy⟩, ← completionExtensionAlgHom_apply v w hw y]
      exact hyx
  let Ra := (algClosureExtensionAlgHom v w hw).fieldRange
  have hfin_Ra : Module.finrank Ra (algClosure w) =
      Module.finrank Ea (IntermediateField.adjoin Ea {α'}) := by
    let φ : Ra →ₐ[k] Ea :=
      { toFun := fun x ↦ ⟨x.1.1, hRa_eq_Ea ▸ ⟨x.1, x.2, rfl⟩⟩
        map_one' := Subtype.ext rfl
        map_mul' := fun _ _ ↦ Subtype.ext rfl
        map_zero' := Subtype.ext rfl
        map_add' := fun _ _ ↦ Subtype.ext rfl
        commutes' := fun _ ↦ Subtype.ext rfl }
    have hφ_bij : Function.Bijective φ := by
      refine ⟨fun a b hab ↦ Subtype.ext (Subtype.ext (congrArg (fun z : Ea ↦ (z : w.Completion))
        hab)), fun b ↦ ?_⟩
      have hb : (b : w.Completion) ∈ Ra.map (algClosure w).val := hRa_eq_Ea.symm ▸ b.2
      obtain ⟨x, hx, hxb⟩ := hb
      exact ⟨⟨x, hx⟩, Subtype.ext hxb⟩
    let e₁ : Ra ≃+* Ea := (AlgEquiv.ofBijective φ hφ_bij).toRingEquiv
    let e₂ : (algClosure w) ≃+* IntermediateField.adjoin Ea {α'} :=
      (IntermediateField.equivOfEq hEaα'_eq_wa.symm).toRingEquiv
    exact Algebra.finrank_eq_of_equiv_equiv e₁ e₂ (RingHom.ext fun _ ↦ rfl)
  have heq := finrank_adjoin_simple_eq_finrank_adjoin_simple_of_isIntegrallyClosedIn
    hEa_ic hα'_int_Ea
  rw [hfin_Ra, ← heq]
  exact ((IntermediateField.equivOfEq hEvα'_top).trans
    IntermediateField.topEquiv).toLinearEquiv.finrank_eq

end SeparableCase

end Place

end Papers.arxiv_2404_09175
