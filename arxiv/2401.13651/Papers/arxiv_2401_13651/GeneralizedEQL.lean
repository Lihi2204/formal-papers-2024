module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Dominika Burešová, Pavel Pták, "Quantum
   Logics that are Symmetric-difference-closed", arXiv:2401.13651,
   https://arxiv.org/abs/2401.13651v1, DOI: https://doi.org/10.1007/s10773-021-04950-6. Original
   paper copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.LinearAlgebra.AffineSpace.SimplexChart
public import PaperLib.Order.Lattice.OrthomodularPoset.StateSpace
public import Mathlib.SetTheory.Cardinal.Basic

/-!
# Generalized Enriched Quantum Logics and Simplex State Spaces

This module formalizes generalized enriched quantum logics (GEQLs), their compact convex state
spaces, the Pták–Voráček stateless GEQL witness `StatelessGEQL`, and the realization of every
finite-dimensional simplex as the state space of a GEQL with arbitrarily high non-compatibility.

## Main declarations

All declarations live in `namespace Papers.arxiv_2401_13651`:

- `GeneralizedEnrichedQuantumLogic`, `GeneralizedEnrichedQuantumLogic.toOrthomodularPoset`,
  `GeneralizedEnrichedQuantumLogic.orthJoin_eq_symmDiff`
- `GeneralizedEnrichedQuantumLogic.ofBooleanAlgebra`,
  `GeneralizedEnrichedQuantumLogic.instProd`,
  `GeneralizedEnrichedQuantumLogic.instPi`,
  `GeneralizedEnrichedQuantumLogic.instProdPiLeft`, `GEQLIso`
- `GeneralizedEnrichedQuantumLogic.IsState`, `GeneralizedEnrichedQuantumLogic.stateSpace`,
  `GeneralizedEnrichedQuantumLogic.convex_stateSpace`,
  `GeneralizedEnrichedQuantumLogic.isClosed_stateSpace`,
  `GeneralizedEnrichedQuantumLogic.isCompact_stateSpace`, `GEQLIso.stateSpaceAffineHomeomorph`
- `StatelessGEQL`, `StatelessGEQL.instGeneralizedEnrichedQuantumLogic`,
  `StatelessGEQL.stateSpace_eq_empty`, `StatelessGEQL.not_areCompatible_witness`
- `GeneralizedEnrichedQuantumLogic.piStateSpaceAffineHomeomorphStdSimplex`,
  `GeneralizedEnrichedQuantumLogic.piStateSpaceAffineHomeomorphSimplex`,
  `GeneralizedEnrichedQuantumLogic.exists_geql_stateSpace_affineHomeomorph_simplex_tvs`,
  `GeneralizedEnrichedQuantumLogic.exists_geql_stateSpace_affineHomeomorph_simplex`,
  `GeneralizedEnrichedQuantumLogic.exists_geql_stdEuclideanSimplex_two_aleph0`

## Source correspondence

Corresponds to `main.tex` (`arXiv:2401.13651`, lines 398–474):
- `\label{GEQL1}`–`\label{GEQL3}`: `GeneralizedEnrichedQuantumLogic`.
- Orthomodularity: `GeneralizedEnrichedQuantumLogic.isLUB_symmDiff_of_orth`,
  `GeneralizedEnrichedQuantumLogic.isGLB_compl_symmDiff_of_le`, `toOrthomodularPoset`.
- State spaces: `GeneralizedEnrichedQuantumLogic.IsState`, `stateSpace`, `convex_stateSpace`,
  `isCompact_stateSpace`.
- Stateless GEQL (`[PtakVoracek]`): `StatelessGEQL`, `StatelessGEQL.stateSpace_eq_empty`.
- Simplex realization:
  `GeneralizedEnrichedQuantumLogic.exists_geql_stateSpace_affineHomeomorph_simplex_tvs`,
  `GeneralizedEnrichedQuantumLogic.exists_geql_stateSpace_affineHomeomorph_simplex`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2401_13651

open PaperLib

section GEQLClass

/-- A **generalized enriched quantum logic** (GEQL) is a nontrivial (`⊥ ≠ ⊤`) orthocomplemented
poset equipped with an associative binary symmetric-difference operation `symmDiff` such that
`symmDiff x ⊤ = symmDiff ⊤ x = xᶜ` and `x ≤ z → y ≤ z → symmDiff x y ≤ z`. -/
class GeneralizedEnrichedQuantumLogic (P : Type*) extends Orthoposet P, Nontrivial P where
  /-- Symmetric-difference operation on `P`. -/
  symmDiff : P → P → P
  /-- Associativity of symmetric difference. -/
  symmDiff_assoc (x y z : P) : symmDiff x (symmDiff y z) = symmDiff (symmDiff x y) z
  /-- Right symmetric difference with `⊤` yields orthocomplementation. -/
  symmDiff_top (x : P) : symmDiff x ⊤ = xᶜ
  /-- Left symmetric difference with `⊤` yields orthocomplementation. -/
  top_symmDiff (x : P) : symmDiff ⊤ x = xᶜ
  /-- Upper bounds are preserved by symmetric difference. -/
  symmDiff_le {x y z : P} : x ≤ z → y ≤ z → symmDiff x y ≤ z

namespace GeneralizedEnrichedQuantumLogic

section ElementaryLaws
variable {P : Type*} [GeneralizedEnrichedQuantumLogic P]
attribute [local simp] symmDiff_top top_symmDiff

/-- Symmetric difference of `⊤` with itself equals `⊥`. -/
theorem top_symmDiff_top : symmDiff (⊤ : P) ⊤ = ⊥ := by
  rw [symmDiff_top, Orthoposet.compl_top]

/-- Bottom is a right identity for symmetric difference. -/
@[simp] theorem symmDiff_bot (x : P) : symmDiff x ⊥ = x := by
  rw [← top_symmDiff_top, symmDiff_assoc, symmDiff_top, symmDiff_top, Orthoposet.compl_compl]

/-- Bottom is a left identity for symmetric difference. -/
@[simp] theorem bot_symmDiff (x : P) : symmDiff ⊥ x = x := by
  rw [← top_symmDiff_top, ← symmDiff_assoc, top_symmDiff, top_symmDiff, Orthoposet.compl_compl]

/-- Complementing the left argument complements the symmetric difference. -/
theorem compl_symmDiff (x y : P) : symmDiff xᶜ y = (symmDiff x y)ᶜ := by
  rw [← top_symmDiff x, ← symmDiff_assoc, top_symmDiff]

/-- Complementing the right argument complements the symmetric difference. -/
theorem symmDiff_compl (x y : P) : symmDiff x yᶜ = (symmDiff x y)ᶜ := by
  rw [← symmDiff_top y, symmDiff_assoc, symmDiff_top]

/-- Symmetric difference is invariant under complementing both arguments. -/
@[simp] theorem compl_symmDiff_compl (x y : P) : symmDiff xᶜ yᶜ = symmDiff x y := by
  rw [compl_symmDiff, symmDiff_compl, Orthoposet.compl_compl]

/-- Every element is nilpotent under symmetric difference: `symmDiff x x = ⊥`. -/
@[simp] theorem symmDiff_self (x : P) : symmDiff x x = ⊥ :=
  le_bot_iff.mp ((Orthoposet.isGLB_compl x).2 (by
    rintro u (rfl | rfl)
    · exact symmDiff_le le_rfl le_rfl
    · rw [← compl_symmDiff_compl]; exact symmDiff_le le_rfl le_rfl))

/-- Symmetric difference in any GEQL is commutative. -/
theorem symmDiff_comm (x y : P) : symmDiff x y = symmDiff y x := by
  have hinv : symmDiff (symmDiff x y) (symmDiff y x) = ⊥ := by
    rw [← symmDiff_assoc, symmDiff_assoc y y x, symmDiff_self, bot_symmDiff, symmDiff_self]
  rw [← symmDiff_bot (symmDiff x y), ← symmDiff_self (symmDiff y x), symmDiff_assoc, hinv,
    bot_symmDiff]

/-- Left cancellation law for symmetric difference. -/
@[simp] theorem symmDiff_cancel_left (x y : P) : symmDiff x (symmDiff x y) = y := by
  rw [symmDiff_assoc, symmDiff_self, bot_symmDiff]

/-- Right cancellation law for symmetric difference. -/
@[simp] theorem symmDiff_cancel_right (x y : P) : symmDiff (symmDiff x y) y = x := by
  rw [← symmDiff_assoc, symmDiff_self, symmDiff_bot]

/-- Symmetric difference equals `⊥` if and only if its arguments coincide. -/
@[simp] theorem symmDiff_eq_bot_iff {x y : P} : symmDiff x y = ⊥ ↔ x = y :=
  ⟨fun h ↦ by simpa only [symmDiff_cancel_right, bot_symmDiff] using
      congrArg (fun t ↦ symmDiff t y) h, fun h ↦ h ▸ symmDiff_self x⟩

end ElementaryLaws

section Orthomodularity
variable {P : Type*} [GeneralizedEnrichedQuantumLogic P]

/-- For orthogonal elements `Orthoposet.Orthogonal x y`, `symmDiff x y` is the least upper
bound of `{x, y}`. -/
theorem isLUB_symmDiff_of_orth {x y : P} (h : Orthoposet.Orthogonal x y) :
    IsLUB {x, y} (symmDiff x y) := by
  have hx : x ≤ symmDiff x y := by
    rw [← Orthoposet.compl_le_compl_iff, ← compl_symmDiff]
    exact symmDiff_le le_rfl h.symm
  have hy : y ≤ symmDiff x y := by
    rw [← Orthoposet.compl_le_compl_iff, ← symmDiff_compl]; exact symmDiff_le h le_rfl
  refine ⟨?_, fun u hu ↦ symmDiff_le (hu (Set.mem_insert x _))
      (hu (Set.mem_insert_of_mem x (Set.mem_singleton y)))⟩
  rintro u (rfl | hu); exacts [hx, Set.mem_singleton_iff.mp hu ▸ hy]

/-- For comparable elements `x ≤ y`, `symmDiff y x` is the greatest lower bound of `{y, xᶜ}`. -/
theorem isGLB_compl_symmDiff_of_le {x y : P} (h : x ≤ y) : IsGLB {y, xᶜ} (symmDiff y x) := by
  have hlub : IsLUB {yᶜ, xᶜᶜ} (symmDiff y x)ᶜ := by
    rw [Orthoposet.compl_compl, ← compl_symmDiff]
    exact isLUB_symmDiff_of_orth (Orthoposet.compl_anti h)
  simpa only [Orthoposet.compl_compl] using
    (Orthoposet.isLUB_pair_compl_iff_isGLB (x := y) (y := xᶜ) (z := (symmDiff y x)ᶜ)).mp hlub

/-- Every generalized enriched quantum logic is canonically an orthomodular poset. -/
@[instance_reducible]
instance (priority := 100) toOrthomodularPoset : OrthomodularPoset P :=
  OrthomodularPoset.ofOrthogonalExists
    (fun {a b} hab ↦ ⟨symmDiff a b, isLUB_symmDiff_of_orth hab⟩)
    (fun {a b} hab ↦ by
      have hglb := isGLB_compl_symmDiff_of_le hab
      have horth : Orthoposet.Orthogonal a (symmDiff b a) :=
        Orthoposet.le_compl_iff_le_compl.mp (hglb.1 (Set.mem_insert_of_mem b rfl))
      have heq : symmDiff a (symmDiff b a) = b := by
        rw [symmDiff_comm b a, symmDiff_cancel_left]
      have hlub := isLUB_symmDiff_of_orth horth
      rw [heq] at hlub
      exact ⟨symmDiff b a, horth, hlub⟩)

/-- On orthogonal elements `h : Orthoposet.Orthogonal x y`, the orthomodular join agrees with
`symmDiff x y`. -/
@[simp] theorem orthJoin_eq_symmDiff {x y : P} (h : Orthoposet.Orthogonal x y) :
    OrthomodularPoset.orthJoin h = symmDiff x y :=
  (OrthomodularPoset.eq_orthJoin_of_isLUB h (isLUB_symmDiff_of_orth h)).symm

end Orthomodularity
end GeneralizedEnrichedQuantumLogic
end GEQLClass

section CanonicalInstances

namespace GeneralizedEnrichedQuantumLogic

/-- Every nontrivial Boolean algebra is a GEQL under `_root_.symmDiff`. -/
@[instance_reducible]
instance (priority := 90) ofBooleanAlgebra
    {B : Type*} [BooleanAlgebra B] [Nontrivial B] : GeneralizedEnrichedQuantumLogic B where
  __ := Ortholattice.toOrthoposet
  symmDiff := _root_.symmDiff
  symmDiff_assoc x y z := (_root_.symmDiff_assoc x y z).symm
  symmDiff_top x := by simp [_root_.symmDiff_eq]
  top_symmDiff x := by simp [_root_.symmDiff_eq]
  symmDiff_le {x y z} hx hy := _root_.symmDiff_le (hx.trans le_sup_right) (hy.trans le_sup_right)

section ProdInstances
variable {P Q : Type*}

/-- Coordinatewise GEQL structure on `P × Q`. -/
@[instance_reducible]
instance instProd
    [GeneralizedEnrichedQuantumLogic P] [GeneralizedEnrichedQuantumLogic Q] :
    GeneralizedEnrichedQuantumLogic (P × Q) where
  __ := Prod.instOrthoposet
  exists_pair_ne := ⟨(⊥, ⊥), (⊤, ⊤), fun h ↦ bot_ne_top (congrArg Prod.fst h)⟩
  symmDiff x y := (symmDiff x.1 y.1, symmDiff x.2 y.2)
  symmDiff_assoc _ _ _ := Prod.ext (symmDiff_assoc _ _ _) (symmDiff_assoc _ _ _)
  symmDiff_top _ := Prod.ext (symmDiff_top _) (symmDiff_top _)
  top_symmDiff _ := Prod.ext (top_symmDiff _) (top_symmDiff _)
  symmDiff_le hx hy := ⟨symmDiff_le hx.1 hy.1, symmDiff_le hx.2 hy.2⟩

/-- Binary product `(ι → P₀) × Q₀` is a GEQL for arbitrary (possibly empty) `ι`, inheriting
nontriviality from `Q₀`. -/
@[instance_reducible]
instance (priority := 50) instProdPiLeft
    {ι P₀ Q₀ : Type*} [GeneralizedEnrichedQuantumLogic P₀] [GeneralizedEnrichedQuantumLogic Q₀] :
    GeneralizedEnrichedQuantumLogic ((ι → P₀) × Q₀) where
  __ := Prod.instOrthoposet
  exists_pair_ne := ⟨(⊥, ⊥), (⊥, ⊤), fun h ↦ bot_ne_top (congrArg Prod.snd h)⟩
  symmDiff x y := (fun i ↦ symmDiff (x.1 i) (y.1 i), symmDiff x.2 y.2)
  symmDiff_assoc _ _ _ := Prod.ext (funext fun _ ↦ symmDiff_assoc _ _ _) (symmDiff_assoc _ _ _)
  symmDiff_top _ := Prod.ext (funext fun _ ↦ symmDiff_top _) (symmDiff_top _)
  top_symmDiff _ := Prod.ext (funext fun _ ↦ top_symmDiff _) (top_symmDiff _)
  symmDiff_le hx hy := ⟨fun i ↦ symmDiff_le (hx.1 i) (hy.1 i), symmDiff_le hx.2 hy.2⟩

@[simp] theorem prod_symmDiff_fst [GeneralizedEnrichedQuantumLogic P]
    [GeneralizedEnrichedQuantumLogic Q] (x y : P × Q) :
    (symmDiff x y).1 = symmDiff x.1 y.1 := rfl
@[simp] theorem prod_symmDiff_snd [GeneralizedEnrichedQuantumLogic P]
    [GeneralizedEnrichedQuantumLogic Q] (x y : P × Q) :
    (symmDiff x y).2 = symmDiff x.2 y.2 := rfl
end ProdInstances

section PiInstances

/-- Coordinatewise GEQL structure on `∀ i, P i` over a nonempty index type `ι`. -/
@[instance_reducible]
instance instPi {ι : Type*} {P : ι → Type*} [Nonempty ι]
    [∀ i, GeneralizedEnrichedQuantumLogic (P i)] :
    GeneralizedEnrichedQuantumLogic (∀ i, P i) where
  __ := Pi.instOrthoposet
  exists_pair_ne := let ⟨i⟩ := ‹Nonempty ι›; ⟨⊥, ⊤, fun h ↦ bot_ne_top (congrFun h i)⟩
  symmDiff f g i := symmDiff (f i) (g i)
  symmDiff_assoc _ _ _ := funext fun _ ↦ symmDiff_assoc _ _ _
  symmDiff_top _ := funext fun _ ↦ symmDiff_top _
  top_symmDiff _ := funext fun _ ↦ top_symmDiff _
  symmDiff_le hf hg i := symmDiff_le (hf i) (hg i)

@[simp] theorem pi_symmDiff_apply {ι : Type*} {P : ι → Type*} [Nonempty ι]
    [∀ i, GeneralizedEnrichedQuantumLogic (P i)] (f g : ∀ i, P i) (i : ι) :
    symmDiff f g i = symmDiff (f i) (g i) := rfl
end PiInstances

end GeneralizedEnrichedQuantumLogic
end CanonicalInstances

section GEQLIsomorphisms

/-- A **GEQL isomorphism** between generalized enriched quantum logics `P` and `Q` is an
orthoposet isomorphism preserving symmetric difference. -/
structure GEQLIso (P Q : Type*) [GeneralizedEnrichedQuantumLogic P]
    [GeneralizedEnrichedQuantumLogic Q] extends OrthoposetIso P Q where
  /-- GEQL isomorphisms preserve `symmDiff`. -/
  map_symmDiff' (x y : P) :
    toHom (GeneralizedEnrichedQuantumLogic.symmDiff x y) =
      GeneralizedEnrichedQuantumLogic.symmDiff (toHom x) (toHom y)

namespace GEQLIso

/-- Scoped notation for a GEQL isomorphism. -/
scoped infixl:25 " ≃geql " => GEQLIso

variable {P Q R : Type*} [GeneralizedEnrichedQuantumLogic P]
  [GeneralizedEnrichedQuantumLogic Q] [GeneralizedEnrichedQuantumLogic R]

/-- `EquivLike` instance for `GEQLIso`. -/
@[instance_reducible]
instance instEquivLike : EquivLike (P ≃geql Q) P Q where
  coe f := f.toOrthoposetIso
  inv f := f.toOrthoposetIso.symm
  left_inv f := f.toOrthoposetIso.symm_apply_apply
  right_inv f := f.toOrthoposetIso.apply_symm_apply
  coe_injective' f g h _ := by cases f; cases g; congr; exact DFunLike.coe_injective h

/-- Extensionality for GEQL isomorphisms. -/
@[ext] theorem ext {e₁ e₂ : P ≃geql Q} (h : ∀ x : P, e₁ x = e₂ x) : e₁ = e₂ := DFunLike.ext e₁ e₂ h

@[simp] theorem coe_toOrthoposetIso (e : P ≃geql Q) : ⇑e.toOrthoposetIso = e := rfl
@[simp] theorem map_symmDiff (e : P ≃geql Q) (x y : P) :
    e (GeneralizedEnrichedQuantumLogic.symmDiff x y) =
      GeneralizedEnrichedQuantumLogic.symmDiff (e x) (e y) := e.map_symmDiff' x y
@[simp] theorem map_bot (e : P ≃geql Q) : e ⊥ = ⊥ := e.toOrthoposetIso.map_bot
@[simp] theorem map_top (e : P ≃geql Q) : e ⊤ = ⊤ := e.toOrthoposetIso.map_top
@[simp] theorem map_compl (e : P ≃geql Q) (x : P) : e xᶜ = (e x)ᶜ := e.toOrthoposetIso.map_compl x
@[simp] theorem map_le_map_iff (e : P ≃geql Q) {x y : P} : e x ≤ e y ↔ x ≤ y :=
  e.toOrthoposetIso.map_le_map_iff

variable (P) in
/-- Identity GEQL isomorphism on `P`. -/
def refl : P ≃geql P where
  toOrthoposetIso := OrthoposetIso.refl P
  map_symmDiff' _ _ := by simp

@[simp] theorem refl_apply (x : P) : refl P x = x := by
  change (OrthoposetIso.refl P) x = x
  simp

/-- Inverse of a GEQL isomorphism. -/
def symm (e : P ≃geql Q) : Q ≃geql P where
  toOrthoposetIso := e.toOrthoposetIso.symm
  map_symmDiff' x y := EquivLike.injective e (by
    change e (e.toOrthoposetIso.symm (GeneralizedEnrichedQuantumLogic.symmDiff x y)) =
      e (GeneralizedEnrichedQuantumLogic.symmDiff (e.toOrthoposetIso.symm x)
        (e.toOrthoposetIso.symm y))
    rw [e.map_symmDiff, ← coe_toOrthoposetIso e, e.toOrthoposetIso.apply_symm_apply,
      e.toOrthoposetIso.apply_symm_apply, e.toOrthoposetIso.apply_symm_apply])

/-- Composition of GEQL isomorphisms. -/
def trans (e₁ : P ≃geql Q) (e₂ : Q ≃geql R) : P ≃geql R where
  toOrthoposetIso := e₁.toOrthoposetIso.trans e₂.toOrthoposetIso
  map_symmDiff' x y := by
    simp only [OrthoposetIso.toHom_apply, OrthoposetIso.trans_apply, coe_toOrthoposetIso,
      e₁.map_symmDiff, e₂.map_symmDiff]

@[simp] theorem trans_apply (e₁ : P ≃geql Q) (e₂ : Q ≃geql R) (x : P) :
    (e₁.trans e₂) x = e₂ (e₁ x) := by
  change (e₁.toOrthoposetIso.trans e₂.toOrthoposetIso) x = e₂ (e₁ x)
  simp [coe_toOrthoposetIso]
@[simp] theorem apply_symm_apply (e : P ≃geql Q) (y : Q) : e (e.symm y) = y :=
  e.toOrthoposetIso.apply_symm_apply y
@[simp] theorem symm_apply_apply (e : P ≃geql Q) (x : P) : e.symm (e x) = x :=
  e.toOrthoposetIso.symm_apply_apply x

end GEQLIso
end GEQLIsomorphisms

section GEQLStates
namespace GeneralizedEnrichedQuantumLogic
section StateAPI
variable {P : Type*} [GeneralizedEnrichedQuantumLogic P]

/-- A **GEQL state** on `P` is a normalized, nonnegative, finitely orthogonal-additive function
`P → ℝ` that is subadditive with respect to `symmDiff`. -/
def IsState (s : P → ℝ) : Prop :=
  (∀ x : P, 0 ≤ s x) ∧ s ⊤ = 1 ∧
    (∀ ⦃a b : P⦄ (hab : Orthoposet.Orthogonal a b),
      s (OrthomodularPoset.orthJoin hab) = s a + s b) ∧
    ∀ a b : P, s (symmDiff a b) ≤ s a + s b

/-- Definitional unfolding of `GeneralizedEnrichedQuantumLogic.IsState`. -/
lemma isState_def (s : P → ℝ) :
    IsState s =
      ((∀ x : P, 0 ≤ s x) ∧ s ⊤ = 1 ∧
        (∀ ⦃a b : P⦄ (hab : Orthoposet.Orthogonal a b),
          s (OrthomodularPoset.orthJoin hab) = s a + s b) ∧
        ∀ a b : P, s (symmDiff a b) ≤ s a + s b) := by
  dsimp only [IsState]

/-- Characterization of `IsState` directly in terms of `symmDiff`. -/
theorem isState_iff_symmDiff {s : P → ℝ} :
    IsState s ↔ (∀ x : P, 0 ≤ s x) ∧ s ⊤ = 1 ∧
      (∀ ⦃a b : P⦄, Orthoposet.Orthogonal a b → s (symmDiff a b) = s a + s b) ∧
      ∀ a b : P, s (symmDiff a b) ≤ s a + s b := by
  dsimp only [IsState]
  constructor <;> rintro ⟨h0, h1, ha, hs⟩ <;>
    exact ⟨h0, h1, fun a b hab ↦ by simpa [orthJoin_eq_symmDiff hab] using ha hab, hs⟩

namespace IsState

/-- Every GEQL state restricts to an orthomodular poset state. -/
theorem toOMPState {s : P → ℝ} (hs : IsState s) : OrthomodularPoset.IsState s :=
  OrthomodularPoset.isState_iff_orthJoin.mpr ⟨hs.1, hs.2.1, hs.2.2.1⟩

/-- Every GEQL state is nonnegative. -/
theorem nonneg {s : P → ℝ} (hs : IsState s) (x : P) : 0 ≤ s x := hs.1 x

/-- Every GEQL state satisfies `s ⊤ = 1`. -/
theorem apply_top {s : P → ℝ} (hs : IsState s) : s ⊤ = 1 := hs.2.1

/-- Every GEQL state is additive on orthogonal pairs in terms of `symmDiff`. -/
theorem apply_symmDiff_of_orth {s : P → ℝ} (hs : IsState s) {a b : P}
    (hab : Orthoposet.Orthogonal a b) : s (symmDiff a b) = s a + s b :=
  (isState_iff_symmDiff.mp hs).2.2.1 hab

/-- Every GEQL state is subadditive under symmetric difference. -/
theorem apply_symmDiff_le {s : P → ℝ} (hs : IsState s) (a b : P) :
    s (symmDiff a b) ≤ s a + s b := hs.2.2.2 a b

/-- Every GEQL state maps `⊥` to `0`. -/
theorem apply_bot {s : P → ℝ} (hs : IsState s) : s ⊥ = 0 := hs.toOMPState.apply_bot

/-- Every GEQL state satisfies `s xᶜ = 1 - s x`. -/
theorem apply_compl {s : P → ℝ} (hs : IsState s) (x : P) : s xᶜ = 1 - s x :=
  hs.toOMPState.apply_compl x

/-- Every GEQL state is order-preserving. -/
theorem mono {s : P → ℝ} (hs : IsState s) {x y : P} (hxy : x ≤ y) : s x ≤ s y :=
  hs.toOMPState.mono hxy

/-- Every GEQL state is bounded above by `1`. -/
theorem le_one {s : P → ℝ} (hs : IsState s) (x : P) : s x ≤ 1 := hs.toOMPState.le_one x

/-- Every GEQL state takes values in `[0, 1]`. -/
theorem mem_Icc {s : P → ℝ} (hs : IsState s) (x : P) : s x ∈ Set.Icc (0 : ℝ) 1 :=
  hs.toOMPState.mem_Icc x

end IsState
end StateAPI

/-- The **GEQL state space** of `P`, viewed as a subset of `P → ℝ`. -/
def stateSpace (P : Type*) [GeneralizedEnrichedQuantumLogic P] : Set (P → ℝ) := {s | IsState s}

/-- Definitional unfolding of `GeneralizedEnrichedQuantumLogic.stateSpace`. -/
theorem stateSpace_def (P : Type*) [GeneralizedEnrichedQuantumLogic P] :
    stateSpace P = {s | IsState s} := by
  dsimp only [stateSpace]

@[simp, grind =] theorem mem_stateSpace_iff {P : Type*} [GeneralizedEnrichedQuantumLogic P]
    {s : P → ℝ} : s ∈ stateSpace P ↔ IsState s := by
  dsimp only [stateSpace]; exact Iff.rfl

/-- Every GEQL state belongs to the underlying orthomodular poset state space. -/
theorem stateSpace_subset_ompStateSpace (P : Type*) [GeneralizedEnrichedQuantumLogic P] :
    stateSpace P ⊆ OrthomodularPoset.stateSpace P := fun _ hs ↦
  OrthomodularPoset.mem_stateSpace_iff.mpr hs.toOMPState

/-- The state space of any GEQL is convex in `P → ℝ`. -/
theorem convex_stateSpace (P : Type*) [GeneralizedEnrichedQuantumLogic P] :
    Convex ℝ (stateSpace P) := fun s₁ hs₁ s₂ hs₂ a b ha hb hab ↦
  ⟨fun x ↦ add_nonneg (mul_nonneg ha (hs₁.nonneg x)) (mul_nonneg hb (hs₂.nonneg x)),
    by simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, hs₁.apply_top, hs₂.apply_top,
      mul_one, hab],
    fun x y hxy ↦ by simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul,
      hs₁.toOMPState.apply_orthJoin hxy, hs₂.toOMPState.apply_orthJoin hxy]; ring,
    fun x y ↦ by simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]; linarith [
      mul_le_mul_of_nonneg_left (hs₁.apply_symmDiff_le x y) ha,
      mul_le_mul_of_nonneg_left (hs₂.apply_symmDiff_le x y) hb]⟩

/-- The state space of any GEQL is closed in the product topology on `P → ℝ`. -/
theorem isClosed_stateSpace (P : Type*) [GeneralizedEnrichedQuantumLogic P] :
    IsClosed (stateSpace P) := by
  rw [show stateSpace P = OrthomodularPoset.stateSpace P ∩
      ⋂ a : P, ⋂ b : P, {s : P → ℝ | s (symmDiff a b) ≤ s a + s b} by
    ext s; simp only [Set.mem_inter_iff, mem_stateSpace_iff, OrthomodularPoset.mem_stateSpace_iff,
      OrthomodularPoset.isState_iff_orthJoin, IsState, Set.mem_iInter, Set.mem_ofPred_eq]
    tauto]
  exact (OrthomodularPoset.isClosed_stateSpace P).inter (isClosed_iInter fun a ↦ isClosed_iInter
    fun b ↦ isClosed_le (continuous_apply (symmDiff a b))
      ((continuous_apply a).add (continuous_apply b)))

/-- The state space of any GEQL is compact in the product topology on `P → ℝ`. -/
theorem isCompact_stateSpace (P : Type*) [GeneralizedEnrichedQuantumLogic P] :
    IsCompact (stateSpace P) :=
  (OrthomodularPoset.isCompact_stateSpace P).of_isClosed_subset
    (isClosed_stateSpace P) (stateSpace_subset_ompStateSpace P)

end GeneralizedEnrichedQuantumLogic

namespace GEQLIso
open GeneralizedEnrichedQuantumLogic
variable {P Q : Type*} [GeneralizedEnrichedQuantumLogic P] [GeneralizedEnrichedQuantumLogic Q]

/-- Pullback of a GEQL state along a GEQL isomorphism `e : P ≃geql Q` is a GEQL state on `P`. -/
theorem comp_mem_stateSpace (e : P ≃geql Q) {t : Q → ℝ} (ht : t ∈ stateSpace Q) :
    t ∘ e ∈ stateSpace P := by
  rw [mem_stateSpace_iff, isState_iff_symmDiff]
  refine ⟨fun x ↦ ht.nonneg (e x), by simp [ht.apply_top], fun a b hab ↦ ?_,
    fun a b ↦ by simp only [Function.comp_apply, e.map_symmDiff]; exact ht.apply_symmDiff_le _ _⟩
  simp only [Function.comp_apply, e.map_symmDiff]
  exact ht.apply_symmDiff_of_orth (e.toOrthoposetIso.map_orthogonal_iff.mpr hab)

/-- Pullback along `e : P ≃geql Q` induces a convex affine homeomorphism
`stateSpace Q ≃ stateSpace P`. -/
def stateSpaceAffineHomeomorph (e : P ≃geql Q) :
    Convex.AffineHomeomorph (stateSpace Q) (stateSpace P) :=
  let h : stateSpace Q ≃ₜ stateSpace P :=
    { toFun := fun t ↦ ⟨(t : Q → ℝ) ∘ e, comp_mem_stateSpace e t.2⟩
      invFun := fun s ↦ ⟨(s : P → ℝ) ∘ e.symm, comp_mem_stateSpace e.symm s.2⟩
      left_inv := fun _ ↦ Subtype.ext (funext fun _ ↦ by simp)
      right_inv := fun _ ↦ Subtype.ext (funext fun _ ↦ by simp)
      continuous_toFun := Continuous.subtype_mk (continuous_pi fun x ↦ (continuous_apply (e x)).comp
        (continuous_subtype_val : Continuous (Subtype.val : stateSpace Q → _))) _
      continuous_invFun := Continuous.subtype_mk (continuous_pi fun y ↦ (continuous_apply
        (e.symm y)).comp (continuous_subtype_val : Continuous (Subtype.val : stateSpace P → _))) _ }
  Convex.AffineHomeomorph.ofConvex (convex_stateSpace Q) h fun _ _ _ _ _ _ _ _ ↦ rfl

@[simp] theorem stateSpaceAffineHomeomorph_apply (e : P ≃geql Q) (t : stateSpace Q) (x : P) :
    (stateSpaceAffineHomeomorph e t : P → ℝ) x = (t : Q → ℝ) (e x) := by
  dsimp only [stateSpaceAffineHomeomorph]
  rw [Convex.AffineHomeomorph.ofConvex_apply]
  rfl

end GEQLIso
end GEQLStates

section StatelessWitness

/-- Carrier for the Pták–Voráček generalized enriched quantum logic in `Fin 9 → Bool` with
empty state space and non-compatible elements. -/
@[ext]
structure StatelessGEQL where
  /-- Binary vector of length `9` representing an element in `𝔽₂^9`. -/
  val : Fin 9 → Bool
  deriving DecidableEq

namespace StatelessGEQL

/-- Bottom element `0` in `StatelessGEQL`. -/
@[instance_reducible]
instance instBot : Bot StatelessGEQL where bot := ⟨fun _ ↦ false⟩

/-- Top element `e₀` in `StatelessGEQL`. -/
@[instance_reducible]
instance instTop : Top StatelessGEQL where top := ⟨fun k ↦ decide (k = 0)⟩

/-- Orthocomplementation in `StatelessGEQL` given by XOR with `⊤`. -/
@[instance_reducible]
instance instCompl : Compl StatelessGEQL where
  compl x := ⟨fun k ↦ xor (x.val k) (decide (k = 0))⟩

/-- Three injective `𝔽₂`-linear embeddings `(Fin 5 → Bool) → StatelessGEQL` sending `⊤` to `⊤`
whose images intersect only at `⊥` and `⊤`. -/
def blockMap (i : Fin 3) (u : Fin 5 → Bool) : StatelessGEQL :=
  ⟨match i with
    | 0 => ![u 4, xor (u 0) (u 4), xor (u 1) (u 4), xor (u 2) (u 4), xor (u 3) (u 4),
        false, false, false, false]
    | 1 => ![u 4, false, false, false, false,
        xor (u 0) (u 4), xor (u 1) (u 4), xor (u 2) (u 4), xor (u 3) (u 4)]
    | 2 => ![xor (u 0) (xor (u 1) (xor (u 2) (xor (u 3) (u 4)))),
        xor (u 0) (u 4), xor (u 1) (u 4), xor (u 2) (u 4), xor (u 3) (u 4),
        xor (u 0) (u 4), xor (u 1) (u 4), xor (u 2) (u 4), xor (u 3) (u 4)]⟩

lemma bot_ne_top_aux : (⊥ : StatelessGEQL) ≠ ⊤ := fun h ↦ by
  cases congrArg (fun x : StatelessGEQL ↦ x.val 0) h
lemma compl_bot_aux : (⊥ : StatelessGEQL)ᶜ = ⊤ := by ext k; exact Bool.false_xor _
lemma compl_top_aux : (⊤ : StatelessGEQL)ᶜ = ⊥ := by ext k; exact Bool.xor_self _
lemma compl_involutive_aux (x : StatelessGEQL) : xᶜᶜ = x := by
  ext k; simp only [Compl.compl, Bool.xor_assoc, Bool.xor_self, Bool.xor_false]

lemma blockMap_bot (i : Fin 3) : blockMap i ⊥ = ⊥ := by
  fin_cases i <;> ext k <;> fin_cases k <;> rfl
lemma blockMap_top (i : Fin 3) : blockMap i ⊤ = ⊤ := by
  fin_cases i <;> ext k <;> fin_cases k <;> rfl

private lemma blockMap_xor (i : Fin 3) (u v : Fin 5 → Bool) :
    blockMap i (fun k ↦ xor (u k) (v k)) =
      ⟨fun k ↦ xor ((blockMap i u).val k) ((blockMap i v).val k)⟩ := by
  have hp : ∀ a₁ a₂ b₁ b₂ : Bool, xor (xor a₁ a₂) (xor b₁ b₂) = xor (xor a₁ b₁) (xor a₂ b₂) :=
    fun a₁ a₂ b₁ b₂ ↦ by cases a₁ <;> cases a₂ <;> cases b₁ <;> cases b₂ <;> rfl
  have h5 : ∀ u₀ u₁ u₂ u₃ u₄ v₀ v₁ v₂ v₃ v₄ : Bool,
      xor (xor u₀ v₀) (xor (xor u₁ v₁) (xor (xor u₂ v₂) (xor (xor u₃ v₃) (xor u₄ v₄)))) =
        xor (xor u₀ (xor u₁ (xor u₂ (xor u₃ u₄)))) (xor v₀ (xor v₁ (xor v₂ (xor v₃ v₄)))) :=
    fun _ _ _ _ _ _ _ _ _ _ ↦ by simp only [Bool.xor_assoc, Bool.xor_left_comm]
  fin_cases i <;> ext k <;> fin_cases k <;> dsimp only [blockMap] <;>
    first | rfl | exact hp _ _ _ _ | exact h5 _ _ _ _ _ _ _ _ _ _

private lemma blockMap_compl (i : Fin 3) (u : Fin 5 → Bool) :
    blockMap i uᶜ = (blockMap i u)ᶜ := by
  have hc : uᶜ = fun r ↦ xor (u r) true := funext fun r ↦ by rw [Pi.compl_apply]; cases u r <;> rfl
  have h := blockMap_xor i u (⊤ : Fin 5 → Bool); rw [blockMap_top i] at h
  exact (congrArg (blockMap i) hc).trans h

lemma blockMap_injective (i : Fin 3) : Function.Injective (blockMap i) := by
  intro u v huv
  have hval := fun k : Fin 9 ↦ congrArg (fun t : StatelessGEQL ↦ t.val k) huv
  fin_cases i
  · have h4 : u 4 = v 4 := hval 0; ext k; fin_cases k <;>
      [simpa [blockMap, h4] using hval 1; simpa [blockMap, h4] using hval 2;
        simpa [blockMap, h4] using hval 3; simpa [blockMap, h4] using hval 4; exact h4]
  · have h4 : u 4 = v 4 := hval 0; ext k; fin_cases k <;>
      [simpa [blockMap, h4] using hval 5; simpa [blockMap, h4] using hval 6;
        simpa [blockMap, h4] using hval 7; simpa [blockMap, h4] using hval 8; exact h4]
  · have h04 : xor (u 0) (u 4) = xor (v 0) (v 4) := hval 1
    have h14 : xor (u 1) (u 4) = xor (v 1) (v 4) := hval 2
    have h24 : xor (u 2) (u 4) = xor (v 2) (v 4) := hval 3
    have h34 : xor (u 3) (u 4) = xor (v 3) (v 4) := hval 4
    have h0 : xor (u 0) (xor (u 1) (xor (u 2) (xor (u 3) (u 4)))) =
        xor (v 0) (xor (v 1) (xor (v 2) (xor (v 3) (v 4)))) := hval 0
    have hsum : ∀ a b c d e : Bool, xor (xor a e) (xor (xor b e) (xor (xor c e) (xor (xor d e)
        (xor a (xor b (xor c (xor d e))))))) = e := by decide
    have h4 : u 4 = v 4 := by
      rw [← hsum (u 0) (u 1) (u 2) (u 3) (u 4), ← hsum (v 0) (v 1) (v 2) (v 3) (v 4),
        h0, h04, h14, h24, h34]
    have hxi : ∀ {a b e : Bool}, xor a e = xor b e → a = b := fun {a b e} ↦ by cases e <;> simp
    ext k; fin_cases k <;>
      [exact hxi (h4 ▸ h04); exact hxi (h4 ▸ h14); exact hxi (h4 ▸ h24);
        exact hxi (h4 ▸ h34); exact h4]

private lemma eq_bot_or_top_of_xor_false (i : Fin 3) (u : Fin 5 → Bool)
    (h0 : xor (u 0) (u 4) = false) (h1 : xor (u 1) (u 4) = false)
    (h2 : xor (u 2) (u 4) = false) (h3 : xor (u 3) (u 4) = false) :
    blockMap i u = ⊥ ∨ blockMap i u = ⊤ := by
  have hx : ∀ a b : Bool, xor a b = false → a = b := fun a b ↦ by cases a <;> cases b <;> decide
  have hc : ∀ k : Fin 5, u k = u 4 := fun k ↦ by
    fin_cases k <;> [exact hx _ _ h0; exact hx _ _ h1; exact hx _ _ h2; exact hx _ _ h3; rfl]
  cases h4 : u 4
  · exact Or.inl (by rw [show u = ⊥ from funext fun k ↦ (hc k).trans h4, blockMap_bot])
  · exact Or.inr (by rw [show u = ⊤ from funext fun k ↦ (hc k).trans h4, blockMap_top])

lemma blockMap_inter {i j : Fin 3} (hij : i ≠ j) {u v : Fin 5 → Bool}
    (heq : blockMap i u = blockMap j v) : blockMap i u = ⊥ ∨ blockMap i u = ⊤ := by
  have hval := fun k : Fin 9 ↦ congrArg (fun t : StatelessGEQL ↦ t.val k) heq
  fin_cases i <;> fin_cases j <;> first
    | exact absurd rfl hij
    | exact eq_bot_or_top_of_xor_false 0 u (hval 1) (hval 2) (hval 3) (hval 4)
    | exact eq_bot_or_top_of_xor_false 2 u (hval 5) (hval 6) (hval 7) (hval 8)
    | exact eq_bot_or_top_of_xor_false 2 u (hval 1) (hval 2) (hval 3) (hval 4)
    | (rw [heq]; exact eq_bot_or_top_of_xor_false 2 v
        (hval 5).symm (hval 6).symm (hval 7).symm (hval 8).symm)
    | (rw [heq]; exact eq_bot_or_top_of_xor_false 0 v
        (hval 1).symm (hval 2).symm (hval 3).symm (hval 4).symm)
    | (rw [heq]; exact eq_bot_or_top_of_xor_false 2 v
        (hval 1).symm (hval 2).symm (hval 3).symm (hval 4).symm)

lemma eq_bot_of_le_blockMap_bot {i : Fin 3} {u v : Fin 5 → Bool}
    (hv : blockMap i v = ⊥) (huv : u ≤ v) : blockMap i u = ⊥ := by
  rw [blockMap_injective i (hv.trans (blockMap_bot i).symm)] at huv
  rw [le_bot_iff.mp huv, blockMap_bot]

lemma eq_top_of_top_blockMap_le {i : Fin 3} {u v : Fin 5 → Bool}
    (hu : blockMap i u = ⊤) (huv : u ≤ v) : blockMap i v = ⊤ := by
  rw [blockMap_injective i (hu.trans (blockMap_top i).symm)] at huv
  rw [top_le_iff.mp huv, blockMap_top]

lemma le_bot_aux {x : StatelessGEQL}
    (hx : x = ⊥ ∨ (⊥ : StatelessGEQL) = ⊤ ∨ x = ⊥ ∨ ∃ (i : Fin 3) (u v : Fin 5 → Bool),
      x = blockMap i u ∧ (⊥ : StatelessGEQL) = blockMap i v ∧ u ≤ v) : x = ⊥ := by
  rcases hx with rfl | h | rfl | ⟨i, u, v, rfl, hv, huv⟩
  exacts [rfl, absurd h bot_ne_top_aux, rfl, eq_bot_of_le_blockMap_bot hv.symm huv]

lemma top_le_aux {y : StatelessGEQL}
    (hy : (⊤ : StatelessGEQL) = ⊥ ∨ y = ⊤ ∨ (⊤ : StatelessGEQL) = y ∨ ∃ (i : Fin 3)
      (u v : Fin 5 → Bool), (⊤ : StatelessGEQL) = blockMap i u ∧ y = blockMap i v ∧ u ≤ v) :
    y = ⊤ := by
  rcases hy with h | rfl | h | ⟨i, u, v, hu, rfl, huv⟩
  exacts [absurd h.symm bot_ne_top_aux, rfl, h.symm, eq_top_of_top_blockMap_le hu.symm huv]

/-- Partial order on `StatelessGEQL` pasting three copies of `Fin 5 → Bool` at `⊥` and `⊤`. -/
@[instance_reducible]
instance instPartialOrder : PartialOrder StatelessGEQL where
  le x y := x = ⊥ ∨ y = ⊤ ∨ x = y ∨
    ∃ (i : Fin 3) (u v : Fin 5 → Bool), x = blockMap i u ∧ y = blockMap i v ∧ u ≤ v
  le_refl _ := Or.inr (Or.inr (Or.inl rfl))
  le_trans x y z hxy hyz := by
    rcases hxy with rfl | h | rfl | ⟨i, u, v, rfl, rfl, huv⟩
    · exact Or.inl rfl
    · exact Or.inr (Or.inl (top_le_aux (h ▸ hyz)))
    · exact hyz
    · rcases hyz with h | rfl | rfl | ⟨j, u', v', hy, rfl, huv'⟩
      · rw [eq_bot_of_le_blockMap_bot h huv]; exact Or.inl rfl
      · exact Or.inr (Or.inl rfl)
      · exact Or.inr (Or.inr (Or.inr ⟨i, u, v, rfl, rfl, huv⟩))
      · by_cases hij : i = j
        · subst hij; exact Or.inr (Or.inr (Or.inr
            ⟨i, u, v', rfl, rfl, huv.trans (blockMap_injective i hy ▸ huv')⟩))
        · rcases blockMap_inter hij hy with hbot | htop
          · rw [eq_bot_of_le_blockMap_bot hbot huv]; exact Or.inl rfl
          · rw [eq_top_of_top_blockMap_le (hy.symm.trans htop) huv']; exact Or.inr (Or.inl rfl)
  le_antisymm x y hxy hyx := by
    rcases hxy with rfl | rfl | rfl | ⟨i, u, v, rfl, rfl, huv⟩
    · exact (le_bot_aux hyx).symm
    · exact top_le_aux hyx
    · rfl
    · rcases hyx with h | h | h | ⟨j, u', v', hy, hx, huv'⟩
      · exact (eq_bot_of_le_blockMap_bot h huv).trans h.symm
      · exact h.trans (eq_top_of_top_blockMap_le h huv).symm
      · exact h.symm
      · by_cases hij : i = j
        · subst hij; rw [blockMap_injective i hx.symm, blockMap_injective i hy.symm] at huv'
          rw [le_antisymm huv huv']
        · rcases blockMap_inter hij hx with hbot | htop
          · exact hbot.trans (le_bot_aux (hbot ▸ hy.symm ▸
              Or.inr (Or.inr (Or.inr ⟨j, u', v', rfl, hx, huv'⟩)))).symm
          · rw [htop, eq_top_of_top_blockMap_le htop huv]

/-- Bounded order on `StatelessGEQL`. -/
@[instance_reducible]
instance instBoundedOrder : BoundedOrder StatelessGEQL where
  __ := instBot
  __ := instTop
  bot_le _ := Or.inl rfl
  le_top _ := Or.inr (Or.inl rfl)

lemma compl_anti_aux {x y : StatelessGEQL} (hxy : x ≤ y) : yᶜ ≤ xᶜ := by
  rcases hxy with rfl | rfl | rfl | ⟨i, u, v, rfl, rfl, huv⟩
  · rw [compl_bot_aux]; exact le_top
  · rw [compl_top_aux]; exact bot_le
  · exact le_rfl
  · rw [← blockMap_compl, ← blockMap_compl]
    exact Or.inr (Or.inr (Or.inr ⟨i, vᶜ, uᶜ, rfl, rfl, compl_le_compl huv⟩))

private lemma le_compl_eq_bot {y : StatelessGEQL} (hy : y ≤ yᶜ) : y = ⊥ := by
  rcases hy with rfl | h | h | ⟨i, u, v, hy, hyc, huv⟩
  · rfl
  · have hbot := congrArg Compl.compl h
    rw [compl_involutive_aux, compl_top_aux] at hbot; exact hbot
  · have h0 := congrArg (fun t : StatelessGEQL ↦ t.val 0) h
    simp only [Compl.compl, decide_true] at h0; cases hx : y.val 0 <;> simp [hx] at h0
  · rw [blockMap_injective i (hyc.symm.trans (hy ▸ (blockMap_compl i u).symm))] at huv
    rw [hy, le_bot_iff.mp ((le_inf le_rfl huv).trans inf_compl_eq_bot.le), blockMap_bot]

lemma inf_compl_bot_aux {x y : StatelessGEQL} (hyx : y ≤ x) (hyxc : y ≤ xᶜ) : y = ⊥ := by
  rcases hyx with rfl | hx | rfl | ⟨i, u, v, hy, hx, huv⟩
  · rfl
  · rw [hx, compl_top_aux] at hyxc; exact le_bot_aux hyxc
  · exact le_compl_eq_bot hyxc
  · rcases hyxc with hbot | htop | hself | ⟨j, u', v', hy', hxc, huv'⟩
    · exact hbot
    · have hxbot := congrArg Compl.compl htop; rw [compl_involutive_aux, compl_top_aux] at hxbot
      exact hy.trans (eq_bot_of_le_blockMap_bot (hx.symm.trans hxbot) huv)
    · rw [hself]; exact le_compl_eq_bot ((compl_involutive_aux x).symm ▸
        Or.inr (Or.inr (Or.inr ⟨i, u, v, hself.symm.trans hy, hx, huv⟩)))
    · by_cases hij : i = j
      · subst hij; rw [blockMap_injective i (hy'.symm.trans hy),
          blockMap_injective i (hxc.symm.trans (hx ▸ (blockMap_compl i v).symm))] at huv'
        rw [hy, le_bot_iff.mp ((le_inf huv huv').trans inf_compl_eq_bot.le), blockMap_bot]
      · rcases blockMap_inter hij (hy.symm.trans hy') with hbot | htop
        · exact hy.trans hbot
        · have h1 := hy.trans htop
          have hx1 : x = ⊤ := top_le_aux (h1 ▸ Or.inr (Or.inr (Or.inr ⟨i, u, v, hy, hx, huv⟩)))
          have hx2 : xᶜ = ⊤ :=
            top_le_aux (h1 ▸ Or.inr (Or.inr (Or.inr ⟨j, u', v', hy', hxc, huv'⟩)))
          rw [hx1, compl_top_aux] at hx2; exact absurd hx2 bot_ne_top_aux

/-- Orthocomplemented poset structure on `StatelessGEQL`. -/
@[instance_reducible]
instance instOrthoposet : Orthoposet StatelessGEQL where
  __ := instPartialOrder
  __ := instBoundedOrder
  __ := instCompl
  compl_compl := by exact compl_involutive_aux
  compl_anti := by exact compl_anti_aux
  isLUB_compl x := ⟨by rintro u (rfl | rfl) <;> exact le_top, fun w hw ↦ by
    have ht := congrArg Compl.compl
      (inf_compl_bot_aux
        (compl_involutive_aux x ▸ compl_anti_aux (hw (Set.mem_insert_of_mem x rfl)))
        (compl_anti_aux (hw (Set.mem_insert x {xᶜ}))))
    rw [compl_involutive_aux, compl_bot_aux] at ht
    exact ht.ge⟩
  isGLB_compl x := ⟨by rintro u (rfl | rfl) <;> exact bot_le, fun y hy ↦
    (inf_compl_bot_aux (hy (Set.mem_insert x {xᶜ})) (hy (Set.mem_insert_of_mem x rfl))).le⟩

private lemma bool_symmDiff_eq_xor (a b : Bool) : _root_.symmDiff a b = xor a b := by
  cases a <;> cases b <;> rfl

private lemma blockMap_xor_eq_symmDiff (i : Fin 3) (u v : Fin 5 → Bool) :
    (⟨fun k ↦ xor ((blockMap i u).val k) ((blockMap i v).val k)⟩ : StatelessGEQL) =
      blockMap i (_root_.symmDiff u v) := by
  rw [← blockMap_xor i u v]; congr 1; ext k; exact (bool_symmDiff_eq_xor (u k) (v k)).symm

theorem stateless_symmDiff_le {x y z : StatelessGEQL} (hxz : x ≤ z) (hyz : y ≤ z) :
    (⟨fun k ↦ xor (x.val k) (y.val k)⟩ : StatelessGEQL) ≤ z := by
  have hx_bot (w : StatelessGEQL) : (⟨fun k ↦ xor ((⊥ : StatelessGEQL).val k) (w.val k)⟩) = w :=
    by ext k; exact Bool.false_xor _
  have h_bot_x (w : StatelessGEQL) : (⟨fun k ↦ xor (w.val k) ((⊥ : StatelessGEQL).val k)⟩) = w :=
    by ext k; exact Bool.xor_false _
  have h_self (w : StatelessGEQL) : (⟨fun k ↦ xor (w.val k) (w.val k)⟩ : StatelessGEQL) = ⊥ := by
    ext k; exact Bool.xor_self _
  rcases hxz with rfl | rfl | rfl | ⟨i, u₁, w₁, rfl, rfl, huw₁⟩
  · rwa [hx_bot]
  · exact le_top
  · rcases hyz with rfl | rfl | rfl | ⟨i, u, v, rfl, rfl, huv⟩
    · rw [h_bot_x]
    · exact le_top
    · rw [h_self]; exact bot_le
    · rw [blockMap_xor_eq_symmDiff]; exact Or.inr (Or.inr (Or.inr
        ⟨i, _root_.symmDiff v u, v, rfl, rfl,
          _root_.symmDiff_le le_sup_right (huv.trans le_sup_right)⟩))
  · rcases hyz with rfl | htop | heq | ⟨j, u₂, w₂, rfl, hw, huw₂⟩
    · rw [h_bot_x]; exact Or.inr (Or.inr (Or.inr ⟨i, u₁, w₁, rfl, rfl, huw₁⟩))
    · rw [htop]; exact le_top
    · rw [heq, blockMap_xor_eq_symmDiff]; exact Or.inr (Or.inr (Or.inr
        ⟨i, _root_.symmDiff u₁ w₁, w₁, rfl, rfl,
          _root_.symmDiff_le (huw₁.trans le_sup_right) le_sup_right⟩))
    · by_cases hij : i = j
      · subst hij; rw [blockMap_xor_eq_symmDiff]; exact Or.inr (Or.inr (Or.inr
          ⟨i, _root_.symmDiff u₁ u₂, w₁, rfl, rfl, _root_.symmDiff_le (huw₁.trans le_sup_right)
            ((blockMap_injective i hw ▸ huw₂).trans le_sup_right)⟩))
      · rcases blockMap_inter hij hw with hbot | htop
        · rw [eq_bot_of_le_blockMap_bot hbot huw₁,
            eq_bot_of_le_blockMap_bot (hw.symm.trans hbot) huw₂, h_self]; exact bot_le
        · rw [htop]; exact le_top

/-- Generalized enriched quantum logic instance on `StatelessGEQL`. -/
@[instance_reducible]
instance instGeneralizedEnrichedQuantumLogic : GeneralizedEnrichedQuantumLogic StatelessGEQL where
  __ := instOrthoposet
  exists_pair_ne := by exact ⟨⊥, ⊤, bot_ne_top_aux⟩
  symmDiff x y := ⟨fun k ↦ xor (x.val k) (y.val k)⟩
  symmDiff_assoc x y z := by ext k; exact (Bool.xor_assoc (x.val k) (y.val k) (z.val k)).symm
  symmDiff_top _ := rfl
  top_symmDiff x := by ext k; exact Bool.xor_comm ((⊤ : StatelessGEQL).val k) (x.val k)
  symmDiff_le := by exact stateless_symmDiff_le

private lemma blockMap_symmDiff (i : Fin 3) (u v : Fin 5 → Bool) :
    blockMap i (_root_.symmDiff u v) =
      GeneralizedEnrichedQuantumLogic.symmDiff (blockMap i u) (blockMap i v) :=
  (blockMap_xor_eq_symmDiff i u v).symm

private lemma blockMap_orth_add {i : Fin 3} {s : StatelessGEQL → ℝ}
    (hs : GeneralizedEnrichedQuantumLogic.IsState s) {u v : Fin 5 → Bool} (h : u ≤ vᶜ) :
    s (blockMap i (_root_.symmDiff u v)) = s (blockMap i u) + s (blockMap i v) := by
  rw [blockMap_symmDiff]
  exact hs.apply_symmDiff_of_orth (by
    rw [Orthoposet.orthogonal_iff]
    exact blockMap_compl i v ▸ Or.inr (Or.inr (Or.inr ⟨i, u, vᶜ, rfl, rfl, h⟩)))

private lemma sum_five_eq_top_and_orth (i : Fin 3) (s : StatelessGEQL → ℝ)
    (hs : GeneralizedEnrichedQuantumLogic.IsState s) :
    (∑ k : Fin 5, s (blockMap i fun j ↦ decide (j = k))) = 1 := by
  let b : Fin 5 → Fin 5 → Bool := fun k j ↦ decide (j = k)
  let c₁ : Fin 5 → Bool := fun j ↦ decide (j.val < 2)
  let c₂ : Fin 5 → Bool := fun j ↦ decide (j.val < 3)
  let c₃ : Fin 5 → Bool := fun j ↦ decide (j.val < 4)
  have e01 : _root_.symmDiff (b 0) (b 1) = c₁ := by ext r; fin_cases r <;> decide
  have e12 : _root_.symmDiff c₁ (b 2) = c₂ := by ext r; fin_cases r <;> decide
  have e23 : _root_.symmDiff c₂ (b 3) = c₃ := by ext r; fin_cases r <;> decide
  have e34 : _root_.symmDiff c₃ (b 4) = ⊤ := by ext r; fin_cases r <;> decide
  have hsum : s ⊤ = s (blockMap i (b 0)) + s (blockMap i (b 1)) + s (blockMap i (b 2)) +
      s (blockMap i (b 3)) + s (blockMap i (b 4)) := by
    rw [← blockMap_top i, ← e34, blockMap_orth_add hs (u := c₃) (v := b 4) (by decide),
      ← e23, blockMap_orth_add hs (u := c₂) (v := b 3) (by decide),
      ← e12, blockMap_orth_add hs (u := c₁) (v := b 2) (by decide),
      ← e01, blockMap_orth_add hs (u := b 0) (v := b 1) (by decide)]
  rw [hs.apply_top] at hsum; rw [Fin.sum_univ_five]; exact hsum.symm

private lemma blockMap_triple_symmDiff_eq_top (k : Fin 5) :
    GeneralizedEnrichedQuantumLogic.symmDiff (blockMap 0 fun j ↦ decide (j = k))
      (GeneralizedEnrichedQuantumLogic.symmDiff (blockMap 1 fun j ↦ decide (j = k))
        (blockMap 2 fun j ↦ decide (j = k))) = ⊤ := by
  fin_cases k <;> ext r <;> fin_cases r <;> rfl

/-- The Pták–Voráček GEQL `StatelessGEQL` admits no GEQL states. -/
theorem stateSpace_eq_empty : GeneralizedEnrichedQuantumLogic.stateSpace StatelessGEQL = ∅ := by
  ext s; simp only [GeneralizedEnrichedQuantumLogic.mem_stateSpace_iff, Set.mem_empty_iff_false,
    iff_false]; intro hs
  let b : Fin 5 → Fin 5 → Bool := fun k j ↦ decide (j = k)
  have hrow : ∀ i : Fin 3, (∑ k : Fin 5, s (blockMap i (b k))) = 1 :=
    fun i ↦ sum_five_eq_top_and_orth i s hs
  have hcol : ∀ k : Fin 5,
      (1 : ℝ) ≤ s (blockMap 0 (b k)) + s (blockMap 1 (b k)) + s (blockMap 2 (b k)) := fun k ↦ by
    have hle1 : s ⊤ ≤ s (blockMap 0 (b k)) +
        s (GeneralizedEnrichedQuantumLogic.symmDiff (blockMap 1 (b k)) (blockMap 2 (b k))) :=
      (blockMap_triple_symmDiff_eq_top k) ▸ hs.apply_symmDiff_le _ _
    linarith [hs.apply_symmDiff_le (blockMap 1 (b k)) (blockMap 2 (b k)), hs.apply_top]
  have hsum_col := Finset.sum_le_sum fun k (_ : k ∈ (Finset.univ : Finset (Fin 5))) ↦ hcol k
  simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
    Finset.sum_add_distrib, hrow 0, hrow 1, hrow 2] at hsum_col
  norm_num at hsum_col

/-- First explicit non-compatible witness element in `StatelessGEQL`. -/
def witnessA : StatelessGEQL := blockMap 0 fun j ↦ decide (j = 0)
/-- Second explicit non-compatible witness element in `StatelessGEQL`. -/
def witnessB : StatelessGEQL := blockMap 1 fun j ↦ decide (j = 0)
/-- `witnessA` is distinct from `⊥`. -/
theorem witnessA_ne_bot : witnessA ≠ ⊥ := fun h ↦ by
  cases congrArg (fun x : StatelessGEQL ↦ x.val 1) h
/-- `witnessB` is distinct from `⊥`. -/
theorem witnessB_ne_bot : witnessB ≠ ⊥ := fun h ↦ by
  cases congrArg (fun x : StatelessGEQL ↦ x.val 5) h

private lemma witnessA_eq_blockMap_zero {i : Fin 3} {u : Fin 5 → Bool}
    (ha : witnessA = blockMap i u) : i = 0 ∧ u = fun j ↦ decide (j = 0) := by
  fin_cases i
  · exact ⟨rfl, (blockMap_injective 0 ha).symm⟩
  · cases congrArg (fun t : StatelessGEQL ↦ t.val 1) ha
  · have h1 : true = xor (u 0) (u 4) := congrArg (fun t : StatelessGEQL ↦ t.val 1) ha
    have h5 : false = xor (u 0) (u 4) := congrArg (fun t : StatelessGEQL ↦ t.val 5) ha
    cases h1.trans h5.symm

private lemma not_witnessA_le_witnessB : ¬ witnessA ≤ witnessB := by
  intro h; rcases h with hbot | htop | heq | ⟨i, u, v, ha, hb, _⟩
  · exact witnessA_ne_bot hbot
  · cases congrArg (fun x : StatelessGEQL ↦ x.val 5) htop
  · cases congrArg (fun x : StatelessGEQL ↦ x.val 1) heq
  · obtain ⟨rfl, _⟩ := witnessA_eq_blockMap_zero ha
    cases congrArg (fun t : StatelessGEQL ↦ t.val 5) hb

private lemma not_witnessA_le_witnessB_compl : ¬ witnessA ≤ witnessBᶜ := by
  intro h; rcases h with hbot | htop | heq | ⟨i, u, v, ha, hbc, _⟩
  · exact witnessA_ne_bot hbot
  · exact witnessB_ne_bot (Orthoposet.compl_eq_top.mp htop)
  · cases congrArg (fun t : StatelessGEQL ↦ t.val 1) heq
  · obtain ⟨rfl, _⟩ := witnessA_eq_blockMap_zero ha
    cases congrArg (fun t : StatelessGEQL ↦ t.val 5) hbc

private lemma eq_bot_or_self_of_le_witnessA {u : StatelessGEQL} (hu : u ≤ witnessA) :
    u = ⊥ ∨ u = witnessA := by
  rcases hu with rfl | htop | rfl | ⟨i, u', v', rfl, ha, huv⟩
  · exact Or.inl rfl
  · cases congrArg (fun t : StatelessGEQL ↦ t.val 1) htop
  · exact Or.inr rfl
  · obtain ⟨rfl, hv⟩ := witnessA_eq_blockMap_zero ha; rw [hv] at huv
    have hne0 : ∀ j : Fin 5, j ≠ 0 → u' j = false :=
      fun j hj ↦ le_bot_iff.mp (by simpa [hj] using huv j)
    cases hu0 : u' 0
    · exact Or.inl (by rw [show u' = ⊥ from funext fun k ↦ by
        by_cases hk : k = 0 <;> simp [hk, hu0, hne0], blockMap_bot])
    · exact Or.inr (congrArg (blockMap 0) (funext fun k ↦ by
        by_cases hk : k = 0 <;> simp [hk, hu0, hne0]))

/-- `witnessA` and `witnessB` are not compatible in `StatelessGEQL`. -/
theorem not_areCompatible_witnessA_witnessB :
    ¬ OrthomodularPoset.AreCompatible witnessA witnessB := by
  intro hcompat
  obtain ⟨u, v, w, huv, huw, hvw, ha, hb⟩ :=
    OrthomodularPoset.areCompatible_iff_exists_orthJoin_triple.mp hcompat
  have hu_bot : u = ⊥ := (eq_bot_or_self_of_le_witnessA
    (ha ▸ OrthomodularPoset.le_orthJoin_left huv)).resolve_right fun h ↦
      not_witnessA_le_witnessB (h ▸ hb ▸ OrthomodularPoset.le_orthJoin_left huw)
  rw [show v = witnessA by simpa [hu_bot] using ha.symm,
    show w = witnessB by simpa [hu_bot] using hb.symm] at hvw
  exact not_witnessA_le_witnessB_compl hvw

/-- There exist non-compatible elements in `StatelessGEQL`. -/
theorem not_areCompatible_witness :
    ∃ a b : StatelessGEQL, ¬ OrthomodularPoset.AreCompatible a b :=
  ⟨witnessA, witnessB, not_areCompatible_witnessA_witnessB⟩

end StatelessGEQL
end StatelessWitness

section SimplexTheorem

namespace GeneralizedEnrichedQuantumLogic

section ProductGEQLSimplex

private lemma piSlice_pairwise {ι : Type*} [DecidableEq ι] {P : ι → Type*}
    [∀ i, GeneralizedEnrichedQuantumLogic (P i)] (x : ∀ j, P j) :
    Pairwise fun i j : ι ↦
      Orthoposet.Orthogonal (Function.update (⊥ : ∀ k, P k) i (x i))
        (Function.update (⊥ : ∀ k, P k) j (x j)) := by
  intro i j hij k; rcases eq_or_ne k j with rfl | hkj
  · simp [Function.update_of_ne hij.symm]
  · simp [Function.update_of_ne hkj]

private lemma isLUB_range_piSlice {ι : Type*} [DecidableEq ι] {P : ι → Type*}
    [∀ i, GeneralizedEnrichedQuantumLogic (P i)] (x : ∀ j, P j) :
    IsLUB (Set.range fun i : ι ↦ Function.update (⊥ : ∀ k, P k) i (x i)) x :=
  ⟨by rintro _ ⟨i, rfl⟩ k; by_cases hki : k = i <;> [subst hki; skip] <;>
      simp [Function.update_of_ne, *],
    fun _ hu k ↦ by simpa only [Function.update_self] using hu ⟨k, rfl⟩ k⟩

private lemma update_orth {ι : Type*} [DecidableEq ι] {P : ι → Type*}
    [∀ i, GeneralizedEnrichedQuantumLogic (P i)] {i : ι} {a b : P i}
    (hab : Orthoposet.Orthogonal a b) :
    Orthoposet.Orthogonal (Function.update (⊥ : ∀ k, P k) i a)
      (Function.update (⊥ : ∀ k, P k) i b) := fun k ↦ by
  rcases eq_or_ne k i with rfl | hki
  · simpa using hab
  · simp [Function.update_of_ne hki]

private lemma update_symmDiff {ι : Type*} [Nonempty ι] [DecidableEq ι] {P : ι → Type*}
    [∀ i, GeneralizedEnrichedQuantumLogic (P i)] (i : ι) (a b : P i) :
    symmDiff (Function.update (⊥ : ∀ k, P k) i a) (Function.update (⊥ : ∀ k, P k) i b) =
      Function.update (⊥ : ∀ k, P k) i (symmDiff a b) := by
  ext k; by_cases hki : k = i <;> [subst hki; skip] <;> simp [Function.update_of_ne, *]

/-- Any GEQL state on a finite nonempty product of singleton-state GEQLs decomposes as a convex
combination of coordinate states. -/
theorem piState_decompose {ι : Type*} [Fintype ι] [Nonempty ι] [DecidableEq ι]
    {P : ι → Type*} [∀ i, GeneralizedEnrichedQuantumLogic (P i)] {s : ∀ i, P i → ℝ}
    (hs : ∀ i, stateSpace (P i) = {s i}) {μ : (∀ i, P i) → ℝ} (hμ : μ ∈ stateSpace (∀ i, P i))
    (x : ∀ i, P i) :
    μ x = ∑ i : ι, μ (Function.update (⊥ : ∀ k, P k) i ⊤) * s i (x i) := by
  let g : ι → ∀ k, P k := fun i ↦ Function.update ⊥ i (x i)
  rw [hμ.toOMPState.finset_orth_lub_sum Finset.univ g ((piSlice_pairwise x).set_pairwise _)
    (by simpa only [Finset.coe_univ, Set.image_univ] using isLUB_range_piSlice x)]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  by_cases h0 : μ (Function.update (⊥ : ∀ k, P k) i ⊤) = 0
  · have hle : g i ≤ Function.update (⊥ : ∀ k, P k) i ⊤ := fun k ↦ by
      by_cases hki : k = i <;> [subst hki; skip] <;> simp [g, Function.update_of_ne, *]
    rw [le_antisymm (h0 ▸ hμ.mono hle) (hμ.nonneg _), h0, zero_mul]
  · have hpos : 0 < μ (Function.update (⊥ : ∀ k, P k) i ⊤) :=
      lt_of_le_of_ne (hμ.nonneg _) (Ne.symm h0)
    let t : P i → ℝ :=
      fun a ↦ (μ (Function.update (⊥ : ∀ k, P k) i ⊤))⁻¹ * μ (Function.update ⊥ i a)
    have ht : t ∈ stateSpace (P i) := by
      rw [mem_stateSpace_iff, isState_iff_symmDiff]
      refine ⟨fun a ↦ mul_nonneg (inv_nonneg.mpr hpos.le) (hμ.nonneg _), inv_mul_cancel₀ h0,
        fun a b hab ↦ ?_, fun a b ↦ ?_⟩
      · dsimp only [t]; rw [← update_symmDiff i a b, hμ.apply_symmDiff_of_orth (update_orth hab),
          mul_add]
      · dsimp only [t]; rw [← update_symmDiff i a b, ← mul_add]
        exact mul_le_mul_of_nonneg_left (hμ.apply_symmDiff_le _ _) (inv_nonneg.mpr hpos.le)
    rw [hs i] at ht
    have hval := congrFun (Set.mem_singleton_iff.mp ht) (x i)
    dsimp only [t] at hval; rw [← hval, ← mul_assoc, mul_inv_cancel₀ h0, one_mul]

/-- Any simplex combination of singleton GEQL states yields a GEQL state on the product. -/
theorem piState_reconstruct_mem {ι : Type*} [Fintype ι] [Nonempty ι] {P : ι → Type*}
    [∀ i, GeneralizedEnrichedQuantumLogic (P i)] {s : ∀ i, P i → ℝ}
    (hs : ∀ i, stateSpace (P i) = {s i}) {w : ι → ℝ}
    (hw : w ∈ Set.range (fun t : Convexity.StdSimplex ℝ ι ↦ (t.weights : ι → ℝ))) :
    (fun x : ∀ i, P i ↦ ∑ i : ι, w i * s i (x i)) ∈ stateSpace (∀ i, P i) := by
  obtain ⟨t, rfl⟩ := hw
  have hsi : ∀ i, IsState (s i) := fun i ↦ by rw [← mem_stateSpace_iff, hs i]; simp
  rw [mem_stateSpace_iff, isState_iff_symmDiff]
  refine ⟨fun x ↦ Finset.sum_nonneg fun i _ ↦
      mul_nonneg (t.weights_nonneg i) ((hsi i).nonneg (x i)),
    by simp only [Pi.top_apply, fun i ↦ (hsi i).apply_top, mul_one,
      Convexity.StdSimplex.total_of_fintype],
    fun x y hxy ↦ by simp only [pi_symmDiff_apply,
      fun i ↦ (hsi i).apply_symmDiff_of_orth (hxy i), mul_add, Finset.sum_add_distrib],
    fun x y ↦ by
      simp only [pi_symmDiff_apply, ← Finset.sum_add_distrib]
      exact Finset.sum_le_sum fun i _ ↦ by
        rw [← mul_add]
        exact mul_le_mul_of_nonneg_left ((hsi i).apply_symmDiff_le _ _) (t.weights_nonneg i)⟩

private lemma geql_piState_basis_mem_stdSimplex {m : ℕ} {P : Fin (m + 1) → Type*}
    [∀ i, GeneralizedEnrichedQuantumLogic (P i)] {μ : (∀ i, P i) → ℝ}
    (hμ : μ ∈ stateSpace (∀ i, P i)) :
    (fun i : Fin (m + 1) ↦ μ (Function.update (⊥ : ∀ k, P k) i ⊤)) ∈
      Set.range
        (fun w : Convexity.StdSimplex ℝ (Fin (m + 1)) ↦ (w.weights : Fin (m + 1) → ℝ)) := by
  rw [Convexity.StdSimplex.range_toFun_comp_weights]
  refine ⟨Set.mem_iInter.mpr fun _ ↦ hμ.nonneg _, ?_⟩
  change ∑ i : Fin (m + 1), μ (Function.update (⊥ : ∀ k, P k) i ⊤) = 1
  have htop_sum := hμ.toOMPState.finset_orth_lub_sum Finset.univ
    (fun i ↦ Function.update (⊥ : ∀ k, P k) i ⊤)
    ((piSlice_pairwise (⊤ : ∀ j, P j)).set_pairwise _)
    (by
      simpa only [Finset.coe_univ, Set.image_univ, Pi.top_apply] using
        isLUB_range_piSlice (⊤ : ∀ j, P j))
  rw [hμ.apply_top] at htop_sum
  exact htop_sum.symm

/-- For an `(m + 1)`-tuple of GEQLs `(P i)` with singleton state spaces `{s i}`,
`stateSpace (∀ i, P i)` is affinely homeomorphic to the weight-range of
`Convexity.StdSimplex ℝ (Fin (m + 1))`. -/
noncomputable def piStateSpaceAffineHomeomorphStdSimplex {m : ℕ} {P : Fin (m + 1) → Type*}
    [∀ i, GeneralizedEnrichedQuantumLogic (P i)] (s : ∀ i, P i → ℝ)
    (hs : ∀ i, stateSpace (P i) = {s i}) :
    Convex.AffineHomeomorph (stateSpace (∀ i, P i))
      (Set.range
        (fun w : Convexity.StdSimplex ℝ (Fin (m + 1)) ↦ (w.weights : Fin (m + 1) → ℝ))) :=
  let S :=
    Set.range (fun w : Convexity.StdSimplex ℝ (Fin (m + 1)) ↦ (w.weights : Fin (m + 1) → ℝ))
  let hsi : ∀ i, IsState (s i) := fun i ↦ by rw [← mem_stateSpace_iff, hs i]; simp
  let basis : Fin (m + 1) → ∀ j, P j := fun i ↦ Function.update (⊥ : ∀ k, P k) i ⊤
  let e : stateSpace (∀ i, P i) ≃ₜ S :=
    { toFun := fun μ ↦ ⟨fun i ↦ (μ : (∀ j, P j) → ℝ) (basis i),
        geql_piState_basis_mem_stdSimplex μ.2⟩
      invFun := fun w ↦
        ⟨fun x ↦ ∑ i, (w : Fin (m + 1) → ℝ) i * s i (x i), piState_reconstruct_mem hs w.2⟩
      left_inv := fun μ ↦ Subtype.ext (funext fun x ↦ (piState_decompose hs μ.2 x).symm)
      right_inv := fun w ↦ Subtype.ext (funext fun i ↦ by
        dsimp only; rw [Finset.sum_eq_single i]
        · simp [basis, (hsi i).apply_top]
        · intro j _ hji; simp [basis, Function.update_of_ne hji, Pi.bot_apply, (hsi j).apply_bot]
        · intro hi; exact False.elim (hi (Finset.mem_univ i)))
      continuous_toFun := Continuous.subtype_mk (continuous_pi fun i ↦
        (continuous_apply (basis i)).comp
          (continuous_subtype_val : Continuous (Subtype.val : stateSpace (∀ j, P j) → _))) _
      continuous_invFun := Continuous.subtype_mk (continuous_pi fun x ↦ continuous_finsetSum
        Finset.univ fun i _ ↦ ((continuous_apply i).comp (continuous_subtype_val :
          Continuous (Subtype.val : S → _))).mul
        continuous_const) _ }
  Convex.AffineHomeomorph.ofConvex (convex_stateSpace (∀ i, P i)) e fun _ _ _ _ _ _ _ _ ↦ rfl

/-- For an `(m + 1)`-tuple of GEQLs `(P i)` with singleton state spaces `{s i}` and any
`m`-simplex `K` in a Hausdorff real TVS `E`, `stateSpace (∀ i, P i)` is affinely homeomorphic
to `K.closedSimplex`. -/
noncomputable def piStateSpaceAffineHomeomorphSimplex {E : Type*}
    [AddCommGroup E] [Module ℝ E] [TopologicalSpace E] [IsTopologicalAddGroup E]
    [ContinuousSMul ℝ E] [T2Space E] {m : ℕ} (K : Affine.Simplex ℝ E m) {P : Fin (m + 1) → Type*}
    [∀ i, GeneralizedEnrichedQuantumLogic (P i)] (s : ∀ i, P i → ℝ)
    (hs : ∀ i, stateSpace (P i) = {s i}) :
    Convex.AffineHomeomorph (stateSpace (∀ i, P i)) K.closedSimplex :=
  (piStateSpaceAffineHomeomorphStdSimplex s hs).trans K.stdSimplexAffineHomeomorph

end ProductGEQLSimplex

section UniqueStateProduct

private theorem statelessPiBool_uniqueState (ι : Type*) :
    stateSpace ((ι → StatelessGEQL) × Bool) = {fun q ↦ if q.2 then (1 : ℝ) else 0} := by
  let Q := (ι → StatelessGEQL) × Bool
  ext s; simp only [mem_stateSpace_iff, Set.mem_singleton_iff]; constructor
  · intro hs
    have htop_false : s (⊤, false) = 0 := by
      by_contra hne
      have hpos : 0 < s (⊤, false) := lt_of_le_of_ne (hs.nonneg _) (Ne.symm hne)
      by_cases hι : IsEmpty ι
      · exact hne ((Prod.ext (funext fun i ↦ isEmptyElim i) rfl :
          ((⊤ : ι → StatelessGEQL), false) = (⊥ : Q)) ▸ hs.apply_bot)
      · have hne_ι : Nonempty ι := not_isEmpty_iff.mp hι
        let emb : StatelessGEQL → Q := fun x ↦ (fun _ ↦ x, false)
        let s₀ : StatelessGEQL → ℝ := fun x ↦ (s (⊤, false))⁻¹ * s (emb x)
        have hemb_sd : ∀ a b, emb (symmDiff a b) = symmDiff (emb a) (emb b) := fun _ _ ↦ rfl
        have hs₀ : s₀ ∈ stateSpace StatelessGEQL := by
          rw [mem_stateSpace_iff, isState_iff_symmDiff]
          refine ⟨fun x ↦ mul_nonneg (inv_nonneg.mpr hpos.le) (hs.nonneg _), inv_mul_cancel₀ hne,
            fun a b hab ↦ by
              dsimp only [s₀]
              rw [hemb_sd, hs.apply_symmDiff_of_orth (by
                rw [Orthoposet.orthogonal_iff]
                exact ⟨fun _ ↦ (Orthoposet.orthogonal_iff a b).mp hab, bot_le⟩), mul_add],
            fun a b ↦ by
              dsimp only [s₀]; rw [hemb_sd, ← mul_add]
              exact mul_le_mul_of_nonneg_left (hs.apply_symmDiff_le _ _) (inv_nonneg.mpr hpos.le)⟩
        rw [StatelessGEQL.stateSpace_eq_empty] at hs₀; exact hs₀
    have hfalse : ∀ u : ι → StatelessGEQL, s (u, false) = 0 := fun u ↦ le_antisymm
      (htop_false ▸ hs.mono (x := (u, false)) (y := ((⊤ : ι → StatelessGEQL), false))
        ⟨le_top, le_rfl⟩) (hs.nonneg _)
    funext q; cases hq : q.2
    · rw [show q = (q.1, false) from Prod.ext rfl hq, hfalse q.1]; rfl
    · rw [show q = ((q.1ᶜ, false) : Q)ᶜ from
          Prod.ext (Orthoposet.compl_compl q.1).symm (hq ▸ Orthoposet.compl_bot.symm),
        hs.apply_compl, hfalse q.1ᶜ, sub_zero]; rfl
  · rintro rfl; rw [isState_iff_symmDiff]
    refine ⟨fun q ↦ by cases q.2 <;> norm_num, rfl, fun a b hab ↦ ?_, fun a b ↦ ?_⟩
    · have hab' := hab; rw [Orthoposet.orthogonal_iff] at hab'
      have hb2 : @LE.le Bool (Ortholattice.toOrthoposet).toLE a.2 b.2ᶜ := hab'.2
      change (if _root_.symmDiff a.2 b.2 then (1 : ℝ) else 0) =
        (if a.2 then 1 else 0) + if b.2 then 1 else 0
      cases ha : a.2 <;> cases hb : b.2 <;> first
        | (simp; done)
        | (rw [ha, hb] at hb2; change (⊤ : Bool) ≤ (⊤ : Bool)ᶜ at hb2
           rw [Orthoposet.compl_top, top_le_iff] at hb2; exact absurd hb2 bot_ne_top)
    · change (if _root_.symmDiff a.2 b.2 then (1 : ℝ) else 0) ≤
        (if a.2 then 1 else 0) + if b.2 then 1 else 0
      cases a.2 <;> cases b.2 <;> simp

end UniqueStateProduct

section MainTheorem
universe u

/-- General topological-vector-space simplex realization theorem: for any `m`-simplex `K` in a
Hausdorff real TVS `E` and any cardinal `k : Cardinal.{u}`, there exists a GEQL `P : Type u` whose
state space is affinely homeomorphic to `K.closedSimplex` and that admits `k` non-compatible
pairs. -/
theorem exists_geql_stateSpace_affineHomeomorph_simplex_tvs {E : Type*}
    [AddCommGroup E] [Module ℝ E] [TopologicalSpace E] [IsTopologicalAddGroup E]
    [ContinuousSMul ℝ E] [T2Space E] {m : ℕ} (K : Affine.Simplex ℝ E m) (k : Cardinal.{u}) :
    ∃ (P : Type u) (_ : GeneralizedEnrichedQuantumLogic P),
      Nonempty (Convex.AffineHomeomorph (stateSpace P) K.closedSimplex) ∧
      (∃ N : Set (P × P),
        (∀ p ∈ N, ¬ OrthomodularPoset.AreCompatible p.1 p.2) ∧ Cardinal.mk N = k) ∧
      k ≤ Cardinal.mk {p : P × P | ¬ OrthomodularPoset.AreCompatible p.1 p.2} := by
  classical
  let ι : Type u := k.out; let Q : Type u := (ι → StatelessGEQL) × Bool
  let P : Type u := Fin (m + 1) → Q
  refine ⟨P, inferInstance, ⟨piStateSpaceAffineHomeomorphSimplex K
    (fun _ (q : Q) ↦ if q.2 then (1 : ℝ) else 0) (fun _ ↦ statelessPiBool_uniqueState ι)⟩, ?_⟩
  let f : ι → P × P := fun i ↦
    (Function.update (⊥ : P) 0 (Function.update (⊥ : ι → StatelessGEQL) i StatelessGEQL.witnessA,
        false),
      Function.update (⊥ : P) 0 (Function.update (⊥ : ι → StatelessGEQL) i StatelessGEQL.witnessB,
        false))
  have hf_inj : Function.Injective f := fun i j hij ↦ by
    by_contra hne; have hval := congrArg (fun p : P × P ↦ (p.1 0).1 i) hij; dsimp only [f] at hval
    simp only [Function.update_self, Function.update_of_ne hne, Pi.bot_apply] at hval
    exact StatelessGEQL.witnessA_ne_bot hval
  have hf_nocomp : ∀ i : ι,
      ¬ @OrthomodularPoset.AreCompatible P toOrthomodularPoset (f i).1 (f i).2 := fun i hc ↦ by
    have hc' : @OrthomodularPoset.AreCompatible P Pi.instOrthomodularPoset (f i).1 (f i).2 := by
      rwa [@OrthomodularPoset.areCompatible_iff_exists_orth_triple P Pi.instOrthomodularPoset,
        ← @OrthomodularPoset.areCompatible_iff_exists_orth_triple P toOrthomodularPoset]
    have hs := Pi.areCompatible_iff.mp ((Prod.areCompatible_iff.mp
      (Pi.areCompatible_iff.mp hc' 0)).1) i
    dsimp only [f] at hs; simp only [Function.update_self] at hs
    exact StatelessGEQL.not_areCompatible_witnessA_witnessB hs
  have hN : ∀ p ∈ Set.range f, ¬ OrthomodularPoset.AreCompatible p.1 p.2 := by
    rintro _ ⟨i, rfl⟩; exact hf_nocomp i
  have hc : Cardinal.mk (Set.range f) = k := by rw [Cardinal.mk_range_eq f hf_inj, Cardinal.mk_out]
  exact ⟨⟨Set.range f, hN, hc⟩, hc ▸ Cardinal.mk_le_mk_of_subset hN⟩

/-- Euclidean simplex realization theorem: for any `m`-simplex `K` in `ℝⁿ` and any cardinal
`k : Cardinal.{u}`, there exists a GEQL `P : Type u` whose state space is affinely homeomorphic
to `K.closedSimplex` and that admits `k` non-compatible pairs. -/
theorem exists_geql_stateSpace_affineHomeomorph_simplex {n m : ℕ}
    (K : Affine.Simplex ℝ (EuclideanSpace ℝ (Fin n)) m) (k : Cardinal.{u}) :
    ∃ (P : Type u) (_ : GeneralizedEnrichedQuantumLogic P),
      Nonempty (Convex.AffineHomeomorph (stateSpace P) K.closedSimplex) ∧
      (∃ N : Set (P × P),
        (∀ p ∈ N, ¬ OrthomodularPoset.AreCompatible p.1 p.2) ∧ Cardinal.mk N = k) ∧
      k ≤ Cardinal.mk {p : P × P | ¬ OrthomodularPoset.AreCompatible p.1 p.2} :=
  exists_geql_stateSpace_affineHomeomorph_simplex_tvs K k

/-- Concrete non-vacuity witness: the canonical Euclidean 2-simplex in `ℝ²` and cardinal `ℵ₀` are
realized by a GEQL with `ℵ₀` non-compatible pairs. -/
theorem exists_geql_stdEuclideanSimplex_two_aleph0 :
    ∃ (P : Type) (_ : GeneralizedEnrichedQuantumLogic P),
      Nonempty (Convex.AffineHomeomorph (stateSpace P)
        (Affine.Simplex.stdEuclideanSimplex 2).closedSimplex) ∧
      (∃ N : Set (P × P),
        (∀ p ∈ N, ¬ OrthomodularPoset.AreCompatible p.1 p.2) ∧ Cardinal.mk N = Cardinal.aleph0) ∧
      Cardinal.aleph0 ≤ Cardinal.mk {p : P × P | ¬ OrthomodularPoset.AreCompatible p.1 p.2} :=
  exists_geql_stateSpace_affineHomeomorph_simplex
    (Affine.Simplex.stdEuclideanSimplex 2) Cardinal.aleph0

end MainTheorem
end GeneralizedEnrichedQuantumLogic
end SimplexTheorem
end Papers.arxiv_2401_13651
