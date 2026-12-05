module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Shubhanshi Gupta, "On the restriction of
   some irreducible mod $p$ representations", arXiv:2405.20007,
   https://arxiv.org/abs/2405.20007. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.RepresentationTheory.AlgebraRepresentation.BrauerNesbitt
public import PaperLib.RepresentationTheory.Rep.DirectSum
public import Mathlib.RepresentationTheory.Basic
public import Mathlib.RepresentationTheory.Character
public import Mathlib.RepresentationTheory.Irreducible
public import Mathlib.RepresentationTheory.Semisimple
public import TauCeti.RepresentationTheory.AsModule
public import TauCeti.RepresentationTheory.Irreducible
public import TauCeti.RepresentationTheory.Rep.DirectSum.Character
public import TauCeti.RingTheory.Semisimple.Multiplicity

import Mathlib.LinearAlgebra.Dimension.Finrank

/-!
# Character Theory and Semisimplification

This module formalizes the Brauer–Nesbitt theorem and semisimplification foundations from
Section 2.1 ("Character theory") of Shubhanshi Gupta, *"On the restriction of some irreducible
mod $p$ representations"* (`arXiv:2405.20007`):

* `brauerNesbitt_modEq_of_character_eq` (`\label{T5}`): modular Brauer–Nesbitt congruence
  $[V_1 : W] \equiv [V_2 : W] \pmod p$ for two finite-dimensional representations over an
  algebraically closed field of characteristic $p$ with equal characters.
* `semisimplification`: explicit semisimplification $V^{\mathrm{ss}}$ constructed as the direct
  sum of the simple subquotients along a composition series of `ρ.asModule`, preserving dimension,
  character, and all Jordan–Hölder multiplicities.
* `nonempty_equiv_semisimplification_of_isSemisimple`,
  `nonempty_equiv_of_isSemisimple_of_jordanHolderMultiplicity_eq`,
  `isSemisimpleRepresentation_directSum`, `jordanHolderMultiplicity_directSum_eq_natCard`:
  semisimplicity recognition and direct-sum multiplicity formulas.
-/

public section

namespace Papers.arxiv_2405_20007

open scoped MonoidAlgebra DirectSum

universe u v w w₁ w₂ w₃ z

section TraceCharacterBridge

variable {k : Type u} {G : Type v} {V : Type w₁} {W : Type w₂}
  [Field k] [Monoid G]
  [AddCommGroup V] [Module k V]
  [AddCommGroup W] [Module k W]

/-- The algebra representation trace of `ρ.asModule` on `MonoidAlgebra.single g 1` equals
`ρ.character g`. -/
theorem repTrace_asModule_single_one (ρ : Representation k G V) (g : G) :
    Algebra.repTrace k k[G] ρ.asModule (MonoidAlgebra.single g (1 : k)) = ρ.character g := by
  rw [Algebra.repTrace_apply, Representation.character,
    ← LinearMap.trace_conj' _ ρ.asModuleEquiv]
  congr 1
  ext v
  rw [LinearEquiv.conj_apply_apply, Algebra.lsmul_apply, Representation.asModuleEquiv_map_smul,
    Representation.asAlgebraHom_single_one, LinearEquiv.apply_symm_apply]

/-- Two finite-dimensional `G`-representations have equal representation traces on `k[G]` if and
only if they have equal group characters. -/
theorem repTrace_asModule_eq_iff_character_eq
    (ρ : Representation k G V) (σ : Representation k G W) :
    Algebra.repTrace k k[G] ρ.asModule = Algebra.repTrace k k[G] σ.asModule ↔
      ρ.character = σ.character := by
  refine ⟨fun h ↦ funext fun g ↦ ?_, fun h ↦ LinearMap.ext fun a ↦ ?_⟩
  · have hg := LinearMap.congr_fun h (MonoidAlgebra.single g (1 : k))
    rwa [repTrace_asModule_single_one, repTrace_asModule_single_one] at hg
  · induction a using MonoidAlgebra.induction_linear with
    | zero => simp only [map_zero]
    | add x y hx hy => simp only [map_add, hx, hy]
    | single g c =>
      have hsc : MonoidAlgebra.single g c = c • MonoidAlgebra.single g (1 : k) := by
        rw [MonoidAlgebra.smul_single, smul_eq_mul, mul_one]
      rw [hsc, map_smul, map_smul, repTrace_asModule_single_one, repTrace_asModule_single_one, h]

end TraceCharacterBridge

section ModuleHelpers

variable {k : Type u} {G : Type v} {V : Type w₁} {W : Type w₂}
  [Field k] [Monoid G]
  [AddCommGroup V] [Module k V] [FiniteDimensional k V]
  [AddCommGroup W] [Module k W] [FiniteDimensional k W]

/-- Any finite-dimensional `k`-representation of `G` has finite length (is Noetherian and Artinian)
as a left `k[G]`-module. -/
theorem isNoetherian_asModule (ρ : Representation k G V) : IsNoetherian k[G] ρ.asModule :=
  isNoetherian_of_tower k inferInstance

/-- Any finite-dimensional `k`-representation of `G` is Artinian as a left `k[G]`-module. -/
theorem isArtinian_asModule (ρ : Representation k G V) : IsArtinian k[G] ρ.asModule :=
  isArtinian_of_tower k inferInstance

/-- Any finite-dimensional `k`-representation of `G` is finitely generated over `k[G]`. -/
theorem moduleFinite_asModule (ρ : Representation k G V) : Module.Finite k[G] ρ.asModule :=
  Module.Finite.of_restrictScalars_finite k k[G] ρ.asModule

/-- For a direct sum over a `Fintype`, `(Representation.directSum ρ).asModule` is `k[G]`-linearly
equivalent to the product `∀ i, (ρ i).asModule`. -/
noncomputable def directSumAsModuleEquivPi {ι : Type z} [Fintype ι]
    {U : ι → Type w} [∀ i, AddCommGroup (U i)] [∀ i, Module k (U i)]
    (ρ : ∀ i, Representation k G (U i)) :
    (Representation.directSum ρ).asModule ≃ₗ[k[G]] (∀ i, (ρ i).asModule) := by
  let e₀ : (Representation.directSum ρ).asModule ≃ₗ[k] (∀ i, (ρ i).asModule) :=
    ((Representation.directSum ρ).asModuleEquiv).trans
      ((DirectSum.linearEquivFunOnFintype k ι U).trans
        (LinearEquiv.piCongrRight fun i ↦ (ρ i).asModuleEquiv.symm))
  refine { e₀ with map_smul' := fun r x ↦ ?_ }
  change e₀ (r • x) = r • e₀ x
  revert x
  induction r using MonoidAlgebra.induction_linear with
  | zero => intro x; simp only [zero_smul, map_zero]
  | add a b ha hb =>
    intro x
    rw [add_smul, map_add, add_smul, ha x, hb x]
  | single g c =>
    intro x
    have hsc : MonoidAlgebra.single g c = c • MonoidAlgebra.single g (1 : k) := by
      rw [MonoidAlgebra.smul_single, smul_eq_mul, mul_one]
    rw [hsc, smul_assoc, e₀.map_smul, smul_assoc]
    congr 1
    ext i
    simp only [e₀, LinearEquiv.trans_apply, Pi.smul_apply, Representation.single_smul, one_smul,
      Representation.asModuleEquiv_apply, Representation.directSum_apply]
    change (ρ i).asModuleEquiv.symm
        ((DirectSum.lmap fun j ↦ ρ j g) ((Representation.directSum ρ).asModuleEquiv x) i) =
      (ρ i).asModuleEquiv.symm (ρ i g ((ρ i).asModuleEquiv
        ((ρ i).asModuleEquiv.symm ((Representation.directSum ρ).asModuleEquiv x i))))
    rw [DirectSum.lmap_apply, LinearEquiv.apply_symm_apply]

/-- The `k[G]`-module of `Representation.ofModule' M` is `k[G]`-linearly equivalent to `M`. -/
noncomputable def ofModule'AsModuleEquiv (M : Type w) [AddCommGroup M] [Module k M]
    [Module k[G] M] [IsScalarTower k k[G] M] :
    (Representation.ofModule' (k := k) (G := G) M).asModule ≃ₗ[k[G]] M where
  toAddEquiv := (Representation.ofModule' (k := k) (G := G) M).asModuleEquiv.toAddEquiv
  map_smul' r m := by
    change (Representation.ofModule' (k := k) (G := G) M).asAlgebraHom r
      ((Representation.ofModule' (k := k) (G := G) M).asModuleEquiv m) =
      r • ((Representation.ofModule' (k := k) (G := G) M).asModuleEquiv m)
    induction r using MonoidAlgebra.induction_linear with
    | zero => simp only [map_zero, LinearMap.zero_apply, zero_smul]
    | add a b ha hb => simp only [map_add, LinearMap.add_apply, add_smul, ha, hb]
    | single g c =>
      have hsc : MonoidAlgebra.single g c = c • MonoidAlgebra.single g (1 : k) := by
        rw [MonoidAlgebra.smul_single, smul_eq_mul, mul_one]
      rw [hsc, map_smul, LinearMap.smul_apply, Representation.asAlgebraHom_single_one,
        smul_assoc]
      congr 1

end ModuleHelpers

section BrauerNesbitt

variable {k : Type u} {G : Type v} {V₁ : Type w₁} {V₂ : Type w₂} {W : Type w₃}
  [Field k] [IsAlgClosed k] (p : ℕ) [CharP k p] [Monoid G]
  [AddCommGroup V₁] [Module k V₁] [FiniteDimensional k V₁]
  [AddCommGroup V₂] [Module k V₂] [FiniteDimensional k V₂]
  [AddCommGroup W] [Module k W]

/-- **Theorem `\label{T5}` (Gupta, Section 2.1; Benson Theorem 7.2).**
If two finite-dimensional representations $V_1$ and $V_2$ over an algebraically closed field of
characteristic $p$ have the same ordinary character, then for every irreducible representation $W$,
the composition-factor multiplicity of $W$ in $V_1$ is congruent modulo $p$ to that in $V_2$. -/
theorem brauerNesbitt_modEq_of_character_eq
    {ρ₁ : Representation k G V₁} {ρ₂ : Representation k G V₂}
    (hchar : ρ₁.character = ρ₂.character)
    (σ : Representation k G W) (hσ : σ.IsIrreducible) :
    let _ : IsNoetherian k[G] ρ₁.asModule := isNoetherian_asModule ρ₁
    let _ : IsArtinian k[G] ρ₁.asModule := isArtinian_asModule ρ₁
    let _ : IsNoetherian k[G] ρ₂.asModule := isNoetherian_asModule ρ₂
    let _ : IsArtinian k[G] ρ₂.asModule := isArtinian_asModule ρ₂
    TauCeti.jordanHolderMultiplicity k[G] ρ₁.asModule σ.asModule ≡
      TauCeti.jordanHolderMultiplicity k[G] ρ₂.asModule σ.asModule [MOD p] := by
  have _ : IsNoetherian k[G] ρ₁.asModule := isNoetherian_asModule ρ₁
  have _ : IsArtinian k[G] ρ₁.asModule := isArtinian_asModule ρ₁
  have _ : IsNoetherian k[G] ρ₂.asModule := isNoetherian_asModule ρ₂
  have _ : IsArtinian k[G] ρ₂.asModule := isArtinian_asModule ρ₂
  let e₁ : ULift.{w₂} ρ₁.asModule ≃ₗ[k[G]] ρ₁.asModule := ULift.moduleEquiv
  let e₂ : ULift.{w₁} ρ₂.asModule ≃ₗ[k[G]] ρ₂.asModule := ULift.moduleEquiv
  have _ : FiniteDimensional k (ULift.{w₂} ρ₁.asModule) :=
    Module.Finite.equiv (ULift.moduleEquiv (R := k) (M := ρ₁.asModule)).symm
  have _ : FiniteDimensional k (ULift.{w₁} ρ₂.asModule) :=
    Module.Finite.equiv (ULift.moduleEquiv (R := k) (M := ρ₂.asModule)).symm
  have htr : Algebra.repTrace k k[G] (ULift.{w₂} ρ₁.asModule) =
      Algebra.repTrace k k[G] (ULift.{w₁} ρ₂.asModule) := by
    rw [Algebra.repTrace_congr e₁, Algebra.repTrace_congr e₂,
      repTrace_asModule_eq_iff_character_eq]
    exact hchar
  have hmod := (Algebra.repTrace_eq_iff_jordanHolderMultiplicity_modEq.{u, max u v, max w₁ w₂, w₃}
    (k := k) (A := k[G]) (M := ULift.{w₂} ρ₁.asModule) (N := ULift.{w₁} ρ₂.asModule) p).mp htr
  let eS : ULift.{max u v} σ.asModule ≃ₗ[k[G]] σ.asModule := ULift.moduleEquiv
  have hsim : IsSimpleModule k[G] σ.asModule :=
    (Representation.irreducible_iff_isSimpleModule_asModule σ).mp hσ
  have hsimLift : IsSimpleModule k[G] (ULift.{max u v} σ.asModule) :=
    IsSimpleModule.congr eS
  have hmult := hmod (ULift.{max u v} σ.asModule)
  have _ : IsNoetherian k[G] (ULift.{w₂} ρ₁.asModule) :=
    isNoetherian_of_tower k inferInstance
  have _ : IsArtinian k[G] (ULift.{w₂} ρ₁.asModule) :=
    isArtinian_of_tower k inferInstance
  have _ : IsNoetherian k[G] (ULift.{w₁} ρ₂.asModule) :=
    isNoetherian_of_tower k inferInstance
  have _ : IsArtinian k[G] (ULift.{w₁} ρ₂.asModule) :=
    isArtinian_of_tower k inferInstance
  rwa [TauCeti.jordanHolderMultiplicity_congr (M := ULift.{w₂} ρ₁.asModule) eS,
    TauCeti.jordanHolderMultiplicity_congr (M := ULift.{w₁} ρ₂.asModule) eS,
    ← TauCeti.jordanHolderMultiplicity_eq_of_linearEquiv e₁.symm,
    ← TauCeti.jordanHolderMultiplicity_eq_of_linearEquiv e₂.symm] at hmult

end BrauerNesbitt

section Semisimplification

variable {k : Type u} {G : Type v} {V : Type w}
  [Field k] [Monoid G] [AddCommGroup V] [Module k V] [FiniteDimensional k V]

/-- Chosen composition series of `ρ.asModule` over `k[G]` for a finite-dimensional
representation `ρ`. -/
noncomputable def semisimplificationSeries (ρ : Representation k G V) :
    CompositionSeries (Submodule k[G] ρ.asModule) :=
  have _ : IsNoetherian k[G] ρ.asModule := isNoetherian_asModule ρ
  have _ : IsArtinian k[G] ρ.asModule := isArtinian_asModule ρ
  (exists_compositionSeries_of_isNoetherian_isArtinian k[G] ρ.asModule).choose

/-- Head of `semisimplificationSeries ρ` is `⊥`. -/
theorem semisimplificationSeries_head (ρ : Representation k G V) :
    (semisimplificationSeries ρ).head = ⊥ :=
  have _ : IsNoetherian k[G] ρ.asModule := isNoetherian_asModule ρ
  have _ : IsArtinian k[G] ρ.asModule := isArtinian_asModule ρ
  (exists_compositionSeries_of_isNoetherian_isArtinian k[G] ρ.asModule).choose_spec.1

/-- Last term of `semisimplificationSeries ρ` is `⊤`. -/
theorem semisimplificationSeries_last (ρ : Representation k G V) :
    (semisimplificationSeries ρ).last = ⊤ :=
  have _ : IsNoetherian k[G] ρ.asModule := isNoetherian_asModule ρ
  have _ : IsArtinian k[G] ρ.asModule := isArtinian_asModule ρ
  (exists_compositionSeries_of_isNoetherian_isArtinian k[G] ρ.asModule).choose_spec.2

/-- The `i`-th simple composition subquotient of `semisimplificationSeries ρ`. -/
abbrev SemisimplificationFactor (ρ : Representation k G V)
    (i : Fin (semisimplificationSeries ρ).length) : Type w :=
  ↥((semisimplificationSeries ρ) i.succ) ⧸
    Submodule.comap ((semisimplificationSeries ρ) i.succ).subtype
      ((semisimplificationSeries ρ) i.castSucc)

/-- Each composition subquotient `SemisimplificationFactor ρ i` is a simple `k[G]`-module. -/
instance instIsSimpleModuleSemisimplificationFactor (ρ : Representation k G V)
    (i : Fin (semisimplificationSeries ρ).length) :
    IsSimpleModule k[G] (SemisimplificationFactor ρ i) :=
  TauCeti.isSimpleModule_subquotient (semisimplificationSeries ρ) i

/-- Each composition subquotient `SemisimplificationFactor ρ i` is finite-dimensional over `k`. -/
instance instFiniteDimensionalSemisimplificationFactor (ρ : Representation k G V)
    (i : Fin (semisimplificationSeries ρ).length) :
    FiniteDimensional k (SemisimplificationFactor ρ i) :=
  CompositionSeries.finiteDimensional_subquotient k (semisimplificationSeries ρ) i

/-- Carrier vector space of the semisimplification $V^{\mathrm{ss}}$. -/
abbrev SemisimplificationSpace (ρ : Representation k G V) : Type w :=
  ⨁ i : Fin (semisimplificationSeries ρ).length, SemisimplificationFactor ρ i

/-- The **semisimplification** $V^{\mathrm{ss}}$ of a finite-dimensional representation `ρ`,
defined as the direct sum of the simple composition factors along `semisimplificationSeries ρ`. -/
noncomputable def semisimplification (ρ : Representation k G V) :
    Representation k G (SemisimplificationSpace ρ) :=
  Representation.directSum fun i ↦
    Representation.ofModule' (k := k) (G := G) (SemisimplificationFactor ρ i)

/-- `semisimplification ρ` is a semisimple `G`-representation. -/
theorem isSemisimpleRepresentation_semisimplification (ρ : Representation k G V) :
    (semisimplification ρ).IsSemisimpleRepresentation := by
  classical
  rw [Representation.isSemisimpleRepresentation_iff_isSemisimpleModule_asModule]
  let e₁ := directSumAsModuleEquivPi
    (fun i ↦ Representation.ofModule' (k := k) (G := G) (SemisimplificationFactor ρ i))
  let e₂ : (∀ i, (Representation.ofModule' (k := k) (G := G)
      (SemisimplificationFactor ρ i)).asModule) ≃ₗ[k[G]]
      (∀ i, SemisimplificationFactor ρ i) :=
    LinearEquiv.piCongrRight fun i ↦ ofModule'AsModuleEquiv (SemisimplificationFactor ρ i)
  exact (LinearEquiv.isSemisimpleModule_iff (e₁.trans e₂)).mpr inferInstance

/-- Sum of `k`-dimensions along any composition series equals the `k`-dimension of the ambient
module. -/
theorem finrank_eq_sum_compositionSeries
    {X : Type w} [AddCommGroup X] [Module k X] [Module k[G] X] [IsScalarTower k k[G] X]
    [FiniteDimensional k X] (s : CompositionSeries (Submodule k[G] X))
    (hbot : s.head = ⊥) (htop : s.last = ⊤) :
    Module.finrank k X = ∑ i : Fin s.length,
      Module.finrank k (↥(s i.succ) ⧸ Submodule.comap (s i.succ).subtype (s i.castSucc)) := by
  let f : Fin s.length → ℕ := fun i ↦
    Module.finrank k (↥(s i.succ) ⧸ Submodule.comap (s i.succ).subtype (s i.castSucc))
  have hstep : ∀ n : Fin (s.length + 1),
      Module.finrank k ↥((s n).restrictScalars k) =
        ∑ r : Fin n.1, f ⟨r.1, r.2.trans_le (Nat.le_of_lt_succ n.2)⟩ := by
    intro n
    induction n using Fin.induction with
    | zero =>
      have h0 : (s 0).restrictScalars k = ⊥ := by
        rw [Submodule.restrictScalars_eq_bot_iff, s.apply_zero, hbot]
      rw [h0, finrank_bot]
      exact (Finset.sum_empty (f := fun r : Fin 0 ↦ f ⟨r.1, r.2.trans_le (Nat.zero_le _)⟩)).symm
    | succ j ih =>
      let P : Submodule k X := (s j.succ).restrictScalars k
      let Q : Submodule k P := (Submodule.comap (s j.succ).subtype (s j.castSucc)).restrictScalars k
      have hle : s j.castSucc ≤ s j.succ := (s.step j).le
      have heQ : ↥Q ≃ₗ[k] ↥((s j.castSucc).restrictScalars k) :=
        { toFun := fun x ↦ ⟨x.1.1, x.2⟩
          invFun := fun y ↦ ⟨⟨y.1, hle y.2⟩, y.2⟩
          left_inv := fun _ ↦ rfl
          right_inv := fun _ ↦ rfl
          map_add' := fun _ _ ↦ rfl
          map_smul' := fun _ _ ↦ rfl }
      have hquot : (P ⧸ Q) ≃ₗ[k]
          (↥(s j.succ) ⧸ Submodule.comap (s j.succ).subtype (s j.castSucc)) :=
        { AddEquiv.refl _ with map_smul' := fun _ _ ↦ rfl }
      have hsum := Submodule.finrank_quotient_add_finrank Q
      rw [heQ.finrank_eq, hquot.finrank_eq, ih, add_comm] at hsum
      change Module.finrank k P = _
      rw [← hsum]
      exact (Fin.sum_univ_castSucc (n := j.1)
        (fun r : Fin (j.1 + 1) ↦ f ⟨r.1, r.2.trans_le j.2⟩)).symm
  have htop' : (s (Fin.last s.length)).restrictScalars k = ⊤ := by
    rw [Submodule.restrictScalars_eq_top_iff, s.apply_last, htop]
  have hX : Module.finrank k X = Module.finrank k ↥((s (Fin.last s.length)).restrictScalars k) := by
    rw [htop', finrank_top]
  rw [hX, hstep (Fin.last s.length)]
  rfl

/-- Semisimplification preserves vector-space dimension: $\dim V^{\mathrm{ss}} = \dim V$. -/
theorem finrank_semisimplification (ρ : Representation k G V) :
    Module.finrank k (SemisimplificationSpace ρ) = Module.finrank k V := by
  classical
  let eDir : SemisimplificationSpace ρ ≃ₗ[k]
      (∀ i : Fin (semisimplificationSeries ρ).length, SemisimplificationFactor ρ i) :=
    DirectSum.linearEquivFunOnFintype k (Fin (semisimplificationSeries ρ).length)
      (SemisimplificationFactor ρ)
  rw [eDir.finrank_eq, Module.finrank_pi_fintype,
    ← finrank_eq_sum_compositionSeries (semisimplificationSeries ρ)
      (semisimplificationSeries_head ρ) (semisimplificationSeries_last ρ),
    ρ.asModuleEquiv.finrank_eq]

/-- Semisimplification preserves the ordinary character: $\chi_{V^{\mathrm{ss}}} = \chi_V$. -/
theorem character_semisimplification (ρ : Representation k G V) :
    (semisimplification ρ).character = ρ.character := by
  classical
  ext g
  rw [semisimplification, Representation.char_directSum]
  have htr : Algebra.repTrace k k[G] ρ.asModule =
      ∑ r : Fin (semisimplificationSeries ρ).length,
        Algebra.repTrace k k[G] (SemisimplificationFactor ρ r) :=
    Algebra.repTrace_eq_sum_compositionSeries (semisimplificationSeries ρ)
      (semisimplificationSeries_head ρ) (semisimplificationSeries_last ρ)
  have hg := LinearMap.congr_fun htr (MonoidAlgebra.single g (1 : k))
  rw [repTrace_asModule_single_one, LinearMap.sum_apply] at hg
  rw [hg]
  refine Finset.sum_congr rfl fun r _ ↦ ?_
  have he := Algebra.repTrace_congr (k := k) (A := k[G])
    (ofModule'AsModuleEquiv (k := k) (G := G) (SemisimplificationFactor ρ r))
  have hrg := LinearMap.congr_fun he (MonoidAlgebra.single g (1 : k))
  rwa [repTrace_asModule_single_one] at hrg

/-- Semisimplification preserves every Jordan–Hölder composition-factor multiplicity. -/
theorem jordanHolderMultiplicity_semisimplification (ρ : Representation k G V)
    (S : Type w₁) [AddCommGroup S] [Module k[G] S]
    [IsNoetherian k[G] (semisimplification ρ).asModule]
    [IsArtinian k[G] (semisimplification ρ).asModule]
    [IsNoetherian k[G] ρ.asModule]
    [IsArtinian k[G] ρ.asModule] :
    TauCeti.jordanHolderMultiplicity k[G] (semisimplification ρ).asModule S =
      TauCeti.jordanHolderMultiplicity k[G] ρ.asModule S := by
  classical
  let e₁ : (semisimplification ρ).asModule ≃ₗ[k[G]]
      (∀ i, (Representation.ofModule' (k := k) (G := G)
        (SemisimplificationFactor ρ i)).asModule) :=
    directSumAsModuleEquivPi
      (fun i ↦ Representation.ofModule' (k := k) (G := G) (SemisimplificationFactor ρ i))
  let e₂ : (∀ i, (Representation.ofModule' (k := k) (G := G)
      (SemisimplificationFactor ρ i)).asModule) ≃ₗ[k[G]]
      (∀ i, SemisimplificationFactor ρ i) :=
    LinearEquiv.piCongrRight fun i ↦ ofModule'AsModuleEquiv (SemisimplificationFactor ρ i)
  have _ : ∀ i, IsNoetherian k[G] (SemisimplificationFactor ρ i) :=
    fun i ↦ isNoetherian_of_tower k inferInstance
  have _ : ∀ i, IsArtinian k[G] (SemisimplificationFactor ρ i) :=
    fun i ↦ isArtinian_of_tower k inferInstance
  rw [TauCeti.jordanHolderMultiplicity_eq_of_linearEquiv (e₁.trans e₂),
    TauCeti.jordanHolderMultiplicity_pi,
    ← TauCeti.compositionMultiplicity_eq_jordanHolderMultiplicity
      (semisimplificationSeries ρ) (semisimplificationSeries_head ρ)
      (semisimplificationSeries_last ρ) S,
    TauCeti.compositionMultiplicity_eq_sum_ite]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  by_cases hS : IsSimpleModule k[G] S
  · have _ : IsSimpleModule k[G] S := hS
    by_cases hfac : TauCeti.IsCompositionFactorAt (semisimplificationSeries ρ) i S
    · simp only [hfac, ↓reduceIte]
      obtain ⟨e⟩ := TauCeti.isCompositionFactorAt_iff.mp hfac
      exact TauCeti.jordanHolderMultiplicity_eq_one_of_isSimpleModule_of_linearEquiv S e
    · simp only [hfac, ↓reduceIte]
      refine TauCeti.jordanHolderMultiplicity_eq_zero_of_isEmpty_linearEquiv_of_isSimpleModule S
        ⟨fun e ↦ hfac (TauCeti.isCompositionFactorAt_iff.mpr ⟨e⟩)⟩
  · have hnot : ¬ TauCeti.IsCompositionFactorAt (semisimplificationSeries ρ) i S := by
      intro hfac
      obtain ⟨e⟩ := TauCeti.isCompositionFactorAt_iff.mp hfac
      exact hS (IsSimpleModule.congr e.symm)
    rw [TauCeti.jordanHolderMultiplicity_eq_zero_of_not_isSimpleModule S hS]
    simp only [hnot, ↓reduceIte]

/-- A semisimple representation is isomorphic to its own semisimplification. -/
theorem nonempty_equiv_semisimplification_of_isSemisimple (ρ : Representation k G V)
    [ρ.IsSemisimpleRepresentation] :
    Nonempty ((semisimplification ρ).Equiv ρ) := by
  have _ : IsSemisimpleModule k[G] (semisimplification ρ).asModule :=
    (Representation.isSemisimpleRepresentation_iff_isSemisimpleModule_asModule
      (semisimplification ρ)).mp (isSemisimpleRepresentation_semisimplification ρ)
  have _ : IsSemisimpleModule k[G] ρ.asModule :=
    (Representation.isSemisimpleRepresentation_iff_isSemisimpleModule_asModule ρ).mp ‹_›
  have _ : Module.Finite k[G] (semisimplification ρ).asModule :=
    moduleFinite_asModule (semisimplification ρ)
  have _ : Module.Finite k[G] ρ.asModule := moduleFinite_asModule ρ
  have _ : IsNoetherian k[G] (semisimplification ρ).asModule :=
    isNoetherian_asModule (semisimplification ρ)
  have _ : IsArtinian k[G] (semisimplification ρ).asModule :=
    isArtinian_asModule (semisimplification ρ)
  have _ : IsNoetherian k[G] ρ.asModule := isNoetherian_asModule ρ
  have _ : IsArtinian k[G] ρ.asModule := isArtinian_asModule ρ
  rw [TauCeti.Representation.nonempty_equiv_iff]
  refine IsSemisimpleModule.nonempty_linearEquiv_of_jordanHolderMultiplicity_eq
    (semisimplification ρ).asModule ρ.asModule fun S _ _ _ ↦ ?_
  exact jordanHolderMultiplicity_semisimplification ρ S

/-- Two finite-dimensional semisimple representations are isomorphic if and only if they have the
same Jordan–Hölder multiplicities at every simple `k[G]`-module. -/
theorem nonempty_equiv_of_isSemisimple_of_jordanHolderMultiplicity_eq
    {W : Type w₂} [AddCommGroup W] [Module k W] [FiniteDimensional k W]
    (ρ : Representation k G V) (σ : Representation k G W)
    [ρ.IsSemisimpleRepresentation] [σ.IsSemisimpleRepresentation]
    [IsNoetherian k[G] ρ.asModule] [IsArtinian k[G] ρ.asModule]
    [IsNoetherian k[G] σ.asModule] [IsArtinian k[G] σ.asModule]
    (hmult : ∀ (S : Type (max u v)) [AddCommGroup S] [Module k[G] S] [IsSimpleModule k[G] S],
      TauCeti.jordanHolderMultiplicity k[G] ρ.asModule S =
        TauCeti.jordanHolderMultiplicity k[G] σ.asModule S) :
    Nonempty (ρ.Equiv σ) := by
  have _ : IsSemisimpleModule k[G] ρ.asModule :=
    (Representation.isSemisimpleRepresentation_iff_isSemisimpleModule_asModule ρ).mp ‹_›
  have _ : IsSemisimpleModule k[G] σ.asModule :=
    (Representation.isSemisimpleRepresentation_iff_isSemisimpleModule_asModule σ).mp ‹_›
  have _ : Module.Finite k[G] ρ.asModule := moduleFinite_asModule ρ
  have _ : Module.Finite k[G] σ.asModule := moduleFinite_asModule σ
  rw [TauCeti.Representation.nonempty_equiv_iff]
  exact IsSemisimpleModule.nonempty_linearEquiv_of_jordanHolderMultiplicity_eq _ _ hmult

/-- A direct sum of irreducible representations is semisimple. -/
theorem isSemisimpleRepresentation_directSum {ι : Type z} [Finite ι]
    {U : ι → Type w₁} [∀ i, AddCommGroup (U i)] [∀ i, Module k (U i)]
    (W : ∀ i, Representation k G (U i)) (hW : ∀ i, (W i).IsIrreducible) :
    (Representation.directSum W).IsSemisimpleRepresentation := by
  classical
  let _ : Fintype ι := Fintype.ofFinite ι
  rw [Representation.isSemisimpleRepresentation_iff_isSemisimpleModule_asModule]
  have _ : ∀ i, IsSimpleModule k[G] (W i).asModule :=
    fun i ↦ (Representation.irreducible_iff_isSimpleModule_asModule (W i)).mp (hW i)
  exact (LinearEquiv.isSemisimpleModule_iff (directSumAsModuleEquivPi W)).mpr inferInstance

/-- Jordan–Hölder multiplicity of a simple module `S` in `Representation.directSum W` for a
finite family `W` of irreducible representations equals the count of `i` with
`(W i).asModule ≃ S`. -/
theorem jordanHolderMultiplicity_directSum_eq_natCard {ι : Type z} [Finite ι]
    {U : ι → Type w₁} [∀ i, AddCommGroup (U i)] [∀ i, Module k (U i)]
    [∀ i, FiniteDimensional k (U i)]
    (W : ∀ i, Representation k G (U i)) (hW : ∀ i, (W i).IsIrreducible)
    (S : Type w₂) [AddCommGroup S] [Module k[G] S] :
    have _ : IsNoetherian k[G] (Representation.directSum W).asModule :=
      isNoetherian_asModule (Representation.directSum W)
    have _ : IsArtinian k[G] (Representation.directSum W).asModule :=
      isArtinian_asModule (Representation.directSum W)
    TauCeti.jordanHolderMultiplicity k[G] (Representation.directSum W).asModule S =
      Nat.card {i : ι // Nonempty (S ≃ₗ[k[G]] (W i).asModule)} := by
  classical
  let _ : Fintype ι := Fintype.ofFinite ι
  have _ : IsNoetherian k[G] (Representation.directSum W).asModule :=
    isNoetherian_asModule (Representation.directSum W)
  have _ : IsArtinian k[G] (Representation.directSum W).asModule :=
    isArtinian_asModule (Representation.directSum W)
  have _ : ∀ i, IsSimpleModule k[G] (W i).asModule :=
    fun i ↦ (Representation.irreducible_iff_isSimpleModule_asModule (W i)).mp (hW i)
  have _ : ∀ i, IsNoetherian k[G] (W i).asModule := fun i ↦ isNoetherian_asModule (W i)
  have _ : ∀ i, IsArtinian k[G] (W i).asModule := fun i ↦ isArtinian_asModule (W i)
  dsimp only
  rw [TauCeti.jordanHolderMultiplicity_eq_of_linearEquiv (directSumAsModuleEquivPi W),
    TauCeti.jordanHolderMultiplicity_pi_eq_natCard]

end Semisimplification

end Papers.arxiv_2405_20007

end
