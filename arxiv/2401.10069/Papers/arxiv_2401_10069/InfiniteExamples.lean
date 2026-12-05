module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jesús Efrén Pérez Terrazas, Luis Fernando
   Tzec Poot, "A second note on homological systems", arXiv:2401.10069,
   https://arxiv.org/abs/2401.10069. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Algebra.Module.Projective
public import Mathlib.Algebra.Ring.Subring.Defs
public import Mathlib.Data.Rat.Defs
public import Papers.arxiv_2401_10069.DirectSummands

import Mathlib.Algebra.Category.ModuleCat.Projective
import Mathlib.Algebra.Homology.DerivedCategory.Ext.EnoughProjectives
import Mathlib.Algebra.Ring.Subring.Basic
import Mathlib.Data.Rat.Lemmas
import Mathlib.Data.Set.Finite.Basic
import Mathlib.Order.WellFoundedSet
import Mathlib.RingTheory.LocalRing.RingHom.Basic
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Ring

/-!
# Infinite b-Homological Systems of Arbitrary Cardinality

Formalization of Example `\ref{ejemplazo}` from Section 2 of *A second note on homological systems*
(`arXiv:2401.10069v1`), exhibiting b-homological systems $(\Delta; \Omega, \le)$ with $\Delta$
infinite (and of arbitrarily large infinite cardinality, matching Treffinger `\cite{Tr}`).

For any preordered index type $(\Omega, \le)$ in universe `v`, let `CofiniteConstRat Ω` be the
commutative subring of `Ω → ℚ` consisting of functions constant outside a finite subset of `Ω`. For
each `ω : Ω`, coordinate evaluation equips `CofiniteEvalMod Ω ω` (`ULift.{v} ℚ`) with the structure
of a cyclic projective (hence finitely presented) left `CofiniteConstRat Ω`-module whose
endomorphism ring is isomorphic to `ℚ` (a local ring), with pairwise vanishing `Hom` for `ω ≠ ω'`
and vanishing `Ext¹`. Consequently `(CofiniteEvalMod Ω; Ω, ≤)` forms a `HomologicalSystem` of
arbitrary infinite index cardinality `#Ω`, on which `isExtendedDeltaFiltered_of_isCompl` applies to
infinite-multiplicity extended `Δ`-filtered modules.

## Main declarations

* `Papers.«arxiv-2401.10069».CofiniteConstRat`, `Papers.«arxiv-2401.10069».CofiniteEvalMod`:
  cofinite-constant rational function ring over `Ω` and coordinate evaluation modules.
* `Papers.«arxiv-2401.10069».cofiniteEvalEndEquiv`,
  `Papers.«arxiv-2401.10069».infiniteHomologicalSystem`: b-homological system indexed by any
  preordered type `(Ω : Type v)` (in particular any `[Infinite Ω]` of arbitrary cardinality).
* `Papers.«arxiv-2401.10069».exists_infinite_homologicalSystem_of_cardinal`: existence of an
  infinite b-homological system `(Δ; Ω, ≤)` with `Cardinal.mk Ω = κ` for every infinite cardinal
  `κ : Cardinal.{v}`.
* `Papers.«arxiv-2401.10069».natInfiniteHomologicalSystem`,
  `Papers.«arxiv-2401.10069».natInfiniteWitness_closed_summands`: concrete countably infinite
  b-homological system over `ℕ` and direct-summand closure witness.

## Source correspondence

* `main.tex` (`arXiv:2401.10069v1`):
  - Example `\ref{ejemplazo}`: `CofiniteConstRat`, `CofiniteEvalMod`, `infiniteHomologicalSystem`,
    `exists_infinite_homologicalSystem_of_cardinal`, `natInfiniteHomologicalSystem`,
    `natInfiniteWitness_closed_summands`.
-/

public section

namespace Papers.arxiv_2401_10069

open CategoryTheory CategoryTheory.Abelian Cardinal

universe v

section ArbitraryInfiniteSystem

/-- The commutative subring of `Ω → ℚ` consisting of functions constant outside a finite subset of
`Ω`. -/
def CofiniteConstRat (Ω : Type v) : Subring (Ω → ℚ) where
  carrier := {f : Ω → ℚ | ∃ c : ℚ, {ω : Ω | f ω ≠ c}.Finite}
  mul_mem' := by
    rintro f g ⟨c₁, hf⟩ ⟨c₂, hg⟩
    refine ⟨c₁ * c₂, (hf.union hg).subset fun ω h ↦ ?_⟩
    by_contra hnot
    rcases not_or.mp hnot with ⟨h1, h2⟩
    have hfω : f ω = c₁ := not_ne_iff.mp h1
    have hgω : g ω = c₂ := not_ne_iff.mp h2
    exact h (by change f ω * g ω = c₁ * c₂; rw [hfω, hgω])
  one_mem' := ⟨1, by simp⟩
  add_mem' := by
    rintro f g ⟨c₁, hf⟩ ⟨c₂, hg⟩
    refine ⟨c₁ + c₂, (hf.union hg).subset fun ω h ↦ ?_⟩
    by_contra hnot
    rcases not_or.mp hnot with ⟨h1, h2⟩
    have hfω : f ω = c₁ := not_ne_iff.mp h1
    have hgω : g ω = c₂ := not_ne_iff.mp h2
    exact h (by change f ω + g ω = c₁ + c₂; rw [hfω, hgω])
  zero_mem' := ⟨0, by simp⟩
  neg_mem' := by
    rintro f ⟨c, hf⟩
    refine ⟨-c, hf.subset fun ω h ↦ ?_⟩
    intro hfc
    exact h (by change -f ω = -c; rw [hfc])

private def cofiniteConst (Ω : Type v) (c : ℚ) : CofiniteConstRat Ω :=
  ⟨fun _ ↦ c, ⟨c, by simp⟩⟩

private noncomputable def cofiniteSingle (Ω : Type v) (ω : Ω) (q : ℚ) : CofiniteConstRat Ω := by
  classical
  refine ⟨fun ω' ↦ if ω' = ω then q else 0, ⟨0, (Set.finite_singleton ω).subset fun ω' h ↦ ?_⟩⟩
  by_contra hne
  exact h (ite_eq_right hne)

private lemma cofiniteSingle_apply_self (Ω : Type v) (ω : Ω) (q : ℚ) :
    (cofiniteSingle Ω ω q).1 ω = q := by
  classical
  simp [cofiniteSingle]

private lemma cofiniteSingle_apply_ne (Ω : Type v) {ω ω' : Ω} (hne : ω' ≠ ω) (q : ℚ) :
    (cofiniteSingle Ω ω q).1 ω' = 0 := by
  classical
  simp [cofiniteSingle, hne]

/-- One-dimensional rational evaluation module at `ω : Ω` over `CofiniteConstRat Ω`, living in
universe `v`. -/
@[ext]
structure CofiniteEvalMod (Ω : Type v) (ω : Ω) : Type v where
  /-- Underlying `v`-lifted rational value. -/
  val : ULift.{v} ℚ

section CofiniteEvalModInstances

variable (Ω : Type v) (ω : Ω)

instance : Zero (CofiniteEvalMod Ω ω) := ⟨⟨⟨0⟩⟩⟩
instance : Add (CofiniteEvalMod Ω ω) := ⟨fun x y ↦ ⟨⟨x.val.down + y.val.down⟩⟩⟩
instance : Neg (CofiniteEvalMod Ω ω) := ⟨fun x ↦ ⟨⟨-x.val.down⟩⟩⟩
instance : Sub (CofiniteEvalMod Ω ω) := ⟨fun x y ↦ ⟨⟨x.val.down - y.val.down⟩⟩⟩
instance : SMul ℕ (CofiniteEvalMod Ω ω) := ⟨fun n x ↦ ⟨⟨n • x.val.down⟩⟩⟩
instance : SMul ℤ (CofiniteEvalMod Ω ω) := ⟨fun n x ↦ ⟨⟨n • x.val.down⟩⟩⟩

instance : AddCommGroup (CofiniteEvalMod Ω ω) :=
  Function.Injective.addCommGroup (fun x : CofiniteEvalMod Ω ω ↦ x.val.down)
    (fun _ _ h ↦ CofiniteEvalMod.ext (ULift.ext h))
    rfl (fun _ _ ↦ rfl) (fun _ ↦ rfl) (fun _ _ ↦ rfl) (fun _ _ ↦ rfl) (fun _ _ ↦ rfl)

instance : Module (CofiniteConstRat Ω) (CofiniteEvalMod Ω ω) where
  smul r x := ⟨⟨r.1 ω * x.val.down⟩⟩
  one_smul x := CofiniteEvalMod.ext (ULift.ext (one_mul x.val.down))
  mul_smul r s x := CofiniteEvalMod.ext (ULift.ext (mul_assoc (r.1 ω) (s.1 ω) x.val.down))
  smul_zero r := CofiniteEvalMod.ext (ULift.ext (mul_zero (r.1 ω)))
  smul_add r x y := CofiniteEvalMod.ext (ULift.ext (mul_add (r.1 ω) x.val.down y.val.down))
  add_smul r s x := CofiniteEvalMod.ext (ULift.ext (add_mul (r.1 ω) (s.1 ω) x.val.down))
  zero_smul x := CofiniteEvalMod.ext (ULift.ext (zero_mul x.val.down))

@[simp]
private lemma cofiniteEvalMod_smul_down (r : CofiniteConstRat Ω) (x : CofiniteEvalMod Ω ω) :
    (r • x).val.down = r.1 ω * x.val.down := rfl

@[simp]
private lemma cofiniteEvalMod_zero_down : (0 : CofiniteEvalMod Ω ω).val.down = 0 := rfl

private def cofiniteEvalProj :
    CofiniteConstRat Ω →ₗ[CofiniteConstRat Ω] CofiniteEvalMod Ω ω where
  toFun r := ⟨⟨r.1 ω⟩⟩
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

private noncomputable def cofiniteEvalSect :
    CofiniteEvalMod Ω ω →ₗ[CofiniteConstRat Ω] CofiniteConstRat Ω where
  toFun x := cofiniteSingle Ω ω x.val.down
  map_add' x y := by
    classical
    ext ω'
    change (if ω' = ω then x.val.down + y.val.down else 0) =
      (if ω' = ω then x.val.down else 0) + (if ω' = ω then y.val.down else 0)
    split_ifs <;> ring
  map_smul' r x := by
    classical
    ext ω'
    change (if ω' = ω then r.1 ω * x.val.down else 0) =
      r.1 ω' * (if ω' = ω then x.val.down else 0)
    split_ifs with h
    · subst h; rfl
    · simp

private lemma cofiniteEvalProj_comp_sect :
    (cofiniteEvalProj Ω ω).comp (cofiniteEvalSect Ω ω) = LinearMap.id := by
  ext x
  change (cofiniteSingle Ω ω x.val.down).1 ω = x.val.down
  exact cofiniteSingle_apply_self Ω ω x.val.down

instance : Module.Projective (CofiniteConstRat Ω) (CofiniteEvalMod Ω ω) :=
  Module.Projective.of_split (cofiniteEvalSect Ω ω) (cofiniteEvalProj Ω ω)
    (cofiniteEvalProj_comp_sect Ω ω)

instance : Module.Finite (CofiniteConstRat Ω) (CofiniteEvalMod Ω ω) :=
  Module.Finite.of_surjective (cofiniteEvalProj Ω ω) fun x ↦
    ⟨cofiniteEvalSect Ω ω x, LinearMap.congr_fun (cofiniteEvalProj_comp_sect Ω ω) x⟩

instance : Module.FinitePresentation (CofiniteConstRat Ω) (CofiniteEvalMod Ω ω) :=
  Module.finitePresentation_of_projective (CofiniteConstRat Ω) (CofiniteEvalMod Ω ω)

private lemma cofiniteEvalEnd_apply (φ : Module.End (CofiniteConstRat Ω) (CofiniteEvalMod Ω ω))
    (x : CofiniteEvalMod Ω ω) :
    (φ x).val.down = (φ ⟨⟨1⟩⟩).val.down * x.val.down := by
  have hx : x = cofiniteConst Ω x.val.down • (⟨⟨1⟩⟩ : CofiniteEvalMod Ω ω) := by
    ext
    change x.val.down = x.val.down * 1
    ring
  conv_lhs => rw [hx, map_smul]
  change x.val.down * (φ ⟨⟨1⟩⟩).val.down = (φ ⟨⟨1⟩⟩).val.down * x.val.down
  ring

/-- The endomorphism ring of `CofiniteEvalMod Ω ω` over `CofiniteConstRat Ω` is canonically
isomorphic to `ℚ`. -/
def cofiniteEvalEndEquiv :
    Module.End (CofiniteConstRat Ω) (CofiniteEvalMod Ω ω) ≃+* ℚ where
  toFun φ := (φ ⟨⟨1⟩⟩).val.down
  invFun q :=
    { toFun := fun x ↦ ⟨⟨q * x.val.down⟩⟩
      map_add' := fun x y ↦ CofiniteEvalMod.ext (ULift.ext (mul_add q x.val.down y.val.down))
      map_smul' := fun r x ↦ CofiniteEvalMod.ext (ULift.ext (by
        change q * (r.1 ω * x.val.down) = r.1 ω * (q * x.val.down); ring)) }
  left_inv φ := LinearMap.ext fun x ↦
    CofiniteEvalMod.ext (ULift.ext (cofiniteEvalEnd_apply Ω ω φ x).symm)
  right_inv q := mul_one q
  map_mul' φ ψ := by
    change (φ (ψ ⟨⟨1⟩⟩)).val.down = (φ ⟨⟨1⟩⟩).val.down * (ψ ⟨⟨1⟩⟩).val.down
    exact cofiniteEvalEnd_apply Ω ω φ (ψ ⟨⟨1⟩⟩)
  map_add' _ _ := rfl

instance : IsLocalRing (Module.End (CofiniteConstRat Ω) (CofiniteEvalMod Ω ω)) := by
  let e := cofiniteEvalEndEquiv Ω ω
  have : Nontrivial (Module.End (CofiniteConstRat Ω) (CofiniteEvalMod Ω ω)) :=
    e.symm.injective.nontrivial
  refine IsLocalRing.of_isUnit_or_isUnit_one_sub_self fun φ ↦ ?_
  by_cases h0 : e φ = 0
  · right
    exact ⟨⟨1 - φ, e.symm 1, e.injective (by simp [map_sub, h0]),
      e.injective (by simp [map_sub, h0])⟩, rfl⟩
  · left
    exact ⟨⟨φ, e.symm (e φ)⁻¹, e.injective (by simp [map_mul, mul_inv_cancel₀ h0]),
      e.injective (by simp [map_mul, inv_mul_cancel₀ h0])⟩, rfl⟩

end CofiniteEvalModInstances

/-- Distinct indices `ω ≠ ω'` admit no nonzero morphism
`CofiniteEvalMod Ω ω → CofiniteEvalMod Ω ω'`. -/
theorem cofiniteEvalMod_hom_eq_zero_of_ne {Ω : Type v} {ω ω' : Ω} (hne : ω ≠ ω')
    (f : CofiniteEvalMod Ω ω →ₗ[CofiniteConstRat Ω] CofiniteEvalMod Ω ω') : f = 0 := by
  ext x
  have hx : x = cofiniteSingle Ω ω 1 • x :=
    CofiniteEvalMod.ext (ULift.ext (by
      change x.val.down = (cofiniteSingle Ω ω 1).1 ω * x.val.down
      rw [cofiniteSingle_apply_self, one_mul]))
  have hf := congrArg (fun y : CofiniteEvalMod Ω ω' ↦ y.val.down) (congrArg f hx)
  rw [map_smul, cofiniteEvalMod_smul_down, cofiniteSingle_apply_ne Ω hne.symm, zero_mul] at hf
  exact hf

/-- For any preordered index type `(Ω : Type v) [Preorder Ω]`, the family `CofiniteEvalMod Ω`
over `CofiniteConstRat Ω` forms a `HomologicalSystem` (providing infinite b-homological systems of
arbitrary cardinality whenever `[Infinite Ω]`). -/
noncomputable def infiniteHomologicalSystem (Ω : Type v) [Preorder Ω] :
    HomologicalSystem.{v, v, v} (CofiniteConstRat Ω) Ω where
  Δ := CofiniteEvalMod Ω
  noniso_of_ne {ω ω'} hne := ⟨fun φ ↦ by
    have h0 := cofiniteEvalMod_hom_eq_zero_of_ne hne φ.toLinearMap
    have h1 : (⟨⟨1⟩⟩ : CofiniteEvalMod Ω ω) = 0 :=
      φ.injective ((LinearMap.congr_fun h0 ⟨⟨1⟩⟩).trans (map_zero φ).symm)
    exact one_ne_zero (congrArg (fun z : CofiniteEvalMod Ω ω ↦ z.val.down) h1)⟩
  hom_nonzero_le {ω ω'} hnt := by
    by_cases h : ω = ω'
    · subst h; exact le_rfl
    · obtain ⟨f, g, hfg⟩ := hnt
      exact False.elim (hfg ((cofiniteEvalMod_hom_eq_zero_of_ne h f).trans
        (cofiniteEvalMod_hom_eq_zero_of_ne h g).symm))
  ext_nonzero_lt {ω ω'} hext := by
    have : CategoryTheory.Projective (ModuleCat.of (CofiniteConstRat Ω) (CofiniteEvalMod Ω ω)) :=
      ModuleCat.projective_of_categoryTheory_projective _
    exact False.elim (not_nontrivial_iff_subsingleton.mpr
      (Ext.subsingleton_of_projective _ _ 0) hext)

/-- For every infinite cardinal `κ : Cardinal.{v}`, there exist a commutative ring `R`, an
infinite partially ordered index set `Ω` with `#Ω = κ`, and a b-homological system `(Δ; Ω, ≤)`
over `R`. -/
theorem exists_infinite_homologicalSystem_of_cardinal (κ : Cardinal.{v}) (hκ : ℵ₀ ≤ κ) :
    ∃ (R : Type v) (_ : CommRing R) (Ω : Type v) (_ : PartialOrder Ω),
      Infinite Ω ∧ Cardinal.mk Ω = κ ∧ Nonempty (HomologicalSystem.{v, v, v} R Ω) := by
  let Ω : Type v := κ.out
  have hmk : Cardinal.mk Ω = κ := Cardinal.mk_out κ
  have hinf : Infinite Ω := Cardinal.infinite_iff.mpr (hmk ▸ hκ)
  let instPO : PartialOrder Ω :=
    { le := Eq
      lt := fun _ _ ↦ False
      le_refl := fun _ ↦ rfl
      le_trans := fun _ _ _ ↦ Eq.trans
      le_antisymm := fun _ _ h _ ↦ h
      lt_iff_le_not_ge := fun _ _ ↦ ⟨False.elim, fun ⟨h, hn⟩ ↦ hn h.symm⟩ }
  exact ⟨CofiniteConstRat Ω, inferInstance, Ω, instPO, hinf, hmk,
    ⟨@infiniteHomologicalSystem Ω instPO.toPreorder⟩⟩

/-- Concrete countably infinite b-homological system indexed by `(ℕ, ≤)`. -/
noncomputable def natInfiniteHomologicalSystem :
    HomologicalSystem.{0, 0, 0} (CofiniteConstRat ℕ) ℕ :=
  infiniteHomologicalSystem ℕ

/-- Concrete direct-summand closure witness on `natInfiniteHomologicalSystem`: the product of an
infinite direct sum `ℕ →₀ Δ_0` and `Δ_1` lies in `widetilde{ℱ}(Δ)`, both summands lie in
`widetilde{ℱ}(Δ)`, and `ℓ_0 = ℵ₀`, `ℓ_1 = 1`. -/
theorem natInfiniteWitness_closed_summands :
    Infinite ℕ ∧
      IsExtendedDeltaFiltered natInfiniteHomologicalSystem
        ((ℕ →₀ CofiniteEvalMod ℕ 0) × CofiniteEvalMod ℕ 1) ∧
      IsExtendedDeltaFiltered natInfiniteHomologicalSystem (ℕ →₀ CofiniteEvalMod ℕ 0) ∧
      IsExtendedDeltaFiltered natInfiniteHomologicalSystem (CofiniteEvalMod ℕ 1) ∧
      ∀ (hL : IsExtendedDeltaFiltered natInfiniteHomologicalSystem (ℕ →₀ CofiniteEvalMod ℕ 0))
        (hR : IsExtendedDeltaFiltered natInfiniteHomologicalSystem (CofiniteEvalMod ℕ 1)),
        hL.cardinality natInfiniteHomologicalSystem 0 = ℵ₀ ∧
          hR.cardinality natInfiniteHomologicalSystem 1 = 1 := by
  classical
  let SL : SlimExtendedDeltaFiltration natInfiniteHomologicalSystem (ℕ →₀ CofiniteEvalMod ℕ 0) :=
    { length := 1, submod := ![⊥, ⊤], submod_zero := rfl, submod_last := rfl,
      strictMono := fun k ↦ by
        fin_cases k
        have : Nontrivial (CofiniteEvalMod ℕ 0) := ⟨⟨⟨⟨1⟩⟩, 0, fun h ↦
          one_ne_zero (congrArg (fun z : CofiniteEvalMod ℕ 0 ↦ z.val.down) h)⟩⟩
        have : Nontrivial (ℕ →₀ CofiniteEvalMod ℕ 0) :=
          (Finsupp.single_injective (0 : ℕ)).nontrivial
        exact bot_lt_top,
      label := fun _ ↦ 0, indexType := fun _ ↦ ℕ,
      stepIso := fun k ↦ by
        fin_cases k
        have hcom : Submodule.comap
            (⊤ : Submodule (CofiniteConstRat ℕ) (ℕ →₀ CofiniteEvalMod ℕ 0)).subtype ⊥ = ⊥ := by
          rw [Submodule.comap_bot, Submodule.ker_subtype]
        exact ⟨((Submodule.quotEquivOfEq _ ⊥ hcom).trans
          (Submodule.quotEquivOfEqBot _ rfl)).trans Submodule.topEquiv⟩ }
  let SR : SlimExtendedDeltaFiltration natInfiniteHomologicalSystem (CofiniteEvalMod ℕ 1) :=
    { length := 1, submod := ![⊥, ⊤], submod_zero := rfl, submod_last := rfl,
      strictMono := fun k ↦ by
        fin_cases k
        have : Nontrivial (CofiniteEvalMod ℕ 1) := ⟨⟨⟨⟨1⟩⟩, 0, fun h ↦
          one_ne_zero (congrArg (fun z : CofiniteEvalMod ℕ 1 ↦ z.val.down) h)⟩⟩
        exact bot_lt_top,
      label := fun _ ↦ 1, indexType := fun _ ↦ PUnit,
      stepIso := fun k ↦ by
        fin_cases k
        have hcom : Submodule.comap
            (⊤ : Submodule (CofiniteConstRat ℕ) (CofiniteEvalMod ℕ 1)).subtype ⊥ = ⊥ := by
          rw [Submodule.comap_bot, Submodule.ker_subtype]
        exact ⟨(((Submodule.quotEquivOfEq _ ⊥ hcom).trans
          (Submodule.quotEquivOfEqBot _ rfl)).trans Submodule.topEquiv).trans
          (Finsupp.uniqueLinearEquiv (CofiniteConstRat ℕ)
            (CofiniteEvalMod ℕ 1) PUnit.unit).symm⟩ }
  have hL0 : IsExtendedDeltaFiltered natInfiniteHomologicalSystem (ℕ →₀ CofiniteEvalMod ℕ 0) :=
    ⟨SL.toExtended natInfiniteHomologicalSystem⟩
  have hR0 : IsExtendedDeltaFiltered natInfiniteHomologicalSystem (CofiniteEvalMod ℕ 1) :=
    ⟨SR.toExtended natInfiniteHomologicalSystem⟩
  have hProd : IsExtendedDeltaFiltered natInfiniteHomologicalSystem
      ((ℕ →₀ CofiniteEvalMod ℕ 0) × CofiniteEvalMod ℕ 1) :=
    isExtendedDeltaFiltered_of_shortExact natInfiniteHomologicalSystem
      (LinearMap.inl _ _ _) (LinearMap.snd _ _ _) LinearMap.inl_injective LinearMap.snd_surjective
      (by ext ⟨x, y⟩; simp [LinearMap.mem_range, LinearMap.mem_ker, eq_comm]) hL0 hR0
  obtain ⟨hL_cl, hR_cl⟩ := isExtendedDeltaFiltered_of_prod natInfiniteHomologicalSystem hProd
  refine ⟨inferInstance, hProd, hL_cl, hR_cl, fun hL hR ↦ ⟨?_, ?_⟩⟩
  · rw [IsExtendedDeltaFiltered.cardinality_eq_slim natInfiniteHomologicalSystem hL SL 0,
      SlimExtendedDeltaFiltration.cardinality_def]
    simp [SL]
  · rw [IsExtendedDeltaFiltered.cardinality_eq_slim natInfiniteHomologicalSystem hR SR 1,
      SlimExtendedDeltaFiltration.cardinality_def]
    simp [SR]

end ArbitraryInfiniteSystem

end Papers.arxiv_2401_10069
