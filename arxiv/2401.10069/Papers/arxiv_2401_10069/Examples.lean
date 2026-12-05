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

public import PaperLib.Algebra.Homology.ExtDirectSum
public import Mathlib.Algebra.Algebra.Subalgebra.Basic
public import Mathlib.Data.Matrix.Basic
public import Mathlib.RingTheory.Artinian.Ring
public import Mathlib.RingTheory.Ideal.Defs
public import Mathlib.RingTheory.Ideal.Operations
public import Mathlib.RingTheory.Ideal.Quotient.Defs
public import Mathlib.RingTheory.Jacobson.Radical
public import Mathlib.RingTheory.SimpleModule.Basic
public import Papers.arxiv_2401_10069.Filtrations
public import TauCeti.RingTheory.KrullSchmidt.Indecomposable

import PaperLib.RingTheory.KrullSchmidt.CrawleyJonssonWarfield
import Mathlib.Algebra.Category.ModuleCat.Projective
import Mathlib.Algebra.DirectSum.Finsupp
import Mathlib.Algebra.Homology.ShortComplex.ModuleCat
import Mathlib.Order.Extension.Linear
import Mathlib.RingTheory.HopkinsLevitzki
import Mathlib.RingTheory.Ideal.Maps
import Mathlib.RingTheory.Ideal.Quotient.Operations
import Mathlib.RingTheory.Jacobson.Ideal
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.NoncommRing
import TauCeti.Algebra.Homology.Ext.Basic
import TauCeti.Algebra.Module.Submodule.Quotient
import TauCeti.RingTheory.Artinian.Subalgebra
import TauCeti.RingTheory.Idempotents.Primitive.Decomposition
import TauCeti.RingTheory.Idempotents.Projective
import TauCeti.RingTheory.KrullSchmidt.DirectSum
import TauCeti.RingTheory.Semisimple.Schur

/-!
# Examples of b-Homological Systems

Formalization of the examples in Section 2 of *A second note on homological systems*
(`arXiv:2401.10069v1`).

## Main declarations

* **Projective modules over an Artinian ring** (`artinianIndecProj`, `homTransPreorder`,
  `projectiveHomologicalSystem`, `isExtendedDeltaFiltered_projectiveSystem_iff`): over any left
  Artinian ring `Λ`, a finite irredundant family of indecomposable projectives forms a
  `HomologicalSystem` whose extended `Δ`-filtered modules are precisely the projective modules.
* **Simple modules and quasi-hereditary algebras** (`IsHeredityIdeal`, `IsQuasiHereditary`,
  `simplesHomologicalSystem`, `exists_totalOrder_simples_homologicalSystem_iff`): a finite
  irredundant family of finitely presented simples admits a linear order forming a
  `HomologicalSystem` iff its `Ext¹`-quiver is acyclic.
* **Counterexample `AuslanderQ2`**: the 5-dimensional quasi-hereditary `ℚ`-subalgebra of lower-
  triangular `3 × 3` matrices with equal `(0, 0)` and `(2, 2)` entries has two irredundant simple
  modules `AuslanderSimple0`, `AuslanderSimple1` (`auslander_simple_exhaustive`) with both
  `Ext¹(S₀, S₁) ≠ 0` and `Ext¹(S₁, S₀) ≠ 0`, so no preorder satisfies HS4
  (`no_preorder_homologicalSystem_auslanderQ2`, `no_homologicalSystem_simples_auslanderQ2`,
  `no_homologicalSystem_complete_simples_auslanderQ2`).
* **Positive witness `UpperTriangular2`**: upper-triangular `2 × 2` matrices over `ℚ` are
  quasi-hereditary (`isQuasiHereditary_upperTriangular2`) and their simples form a
  `HomologicalSystem` (`utSimplesHomologicalSystem`).

## Source correspondence

* `main.tex` (`arXiv:2401.10069v1`):
  - Example `\ref{ejemplito_1}`: `artinianIndecProj`, `homTransPreorder`,
    `projectiveHomologicalSystem`, `isExtendedDeltaFiltered_projectiveSystem_iff`.
  - Example `\ref{ejemplito_2}`: `IsHeredityIdeal`, `IsQuasiHereditary`,
    `simplesHomologicalSystem`, `exists_totalOrder_simples_homologicalSystem_iff`, `AuslanderQ2`,
    `isQuasiHereditary_auslanderQ2`, `no_preorder_homologicalSystem_auslanderQ2`,
    `no_homologicalSystem_simples_auslanderQ2`, `UpperTriangular2`, `utSimplesHomologicalSystem`.
-/

public section

namespace Papers.arxiv_2401_10069

open CategoryTheory CategoryTheory.Abelian
open scoped DirectSum

universe u u₀ v v' w

/-! ### 1. Projective modules over an Artinian ring -/

section ProjectiveSystem

private noncomputable def linearEquivOfIndexEq {Λ : Type u} [Ring Λ] {ι : Type*}
    (P : ι → Type v) [∀ i, AddCommGroup (P i)] [∀ i, Module Λ (P i)]
    {a b : ι} (h : a = b) : P a ≃ₗ[Λ] P b := h ▸ LinearEquiv.refl Λ (P a)

private lemma isCompl_range_ker_of_comp_eq_id {Λ : Type u} [Ring Λ] {M N : Type*}
    [AddCommGroup M] [Module Λ M] [AddCommGroup N] [Module Λ N]
    {s : M →ₗ[Λ] N} {π : N →ₗ[Λ] M} (hπs : π ∘ₗ s = LinearMap.id) :
    IsCompl (LinearMap.range s) (LinearMap.ker π) := by
  let p : Module.End Λ N := s ∘ₗ π
  have hp : IsIdempotentElem p := by
    ext x; change s (π (s (π x))) = s (π x)
    rw [show π (s (π x)) = π x from LinearMap.congr_fun hπs (π x)]
  have hrange : LinearMap.range p = LinearMap.range s :=
    le_antisymm (fun _ ⟨x, hx⟩ ↦ ⟨π x, hx⟩) fun _ ⟨m, hm⟩ ↦ ⟨s m, by
      change s (π (s m)) = _; rw [show π (s m) = m from LinearMap.congr_fun hπs m, hm]⟩
  have hker : LinearMap.ker p = LinearMap.ker π := le_antisymm
    (fun x hx ↦ by
      rw [LinearMap.mem_ker] at hx ⊢
      have h : π (s (π x)) = π x := LinearMap.congr_fun hπs (π x)
      rw [← h, show s (π x) = 0 from hx, map_zero])
    (fun x hx ↦ by rw [LinearMap.mem_ker] at hx ⊢; change s (π x) = 0; rw [hx, map_zero])
  rw [← hrange, ← hker]; exact LinearMap.IsIdempotentElem.isCompl hp

private noncomputable def directSumDegroupEquiv {Λ : Type u} [Ring Λ] {ι : Type*}
    {m : ℕ} (P : Fin m → Type v) [∀ i, AddCommGroup (P i)] [∀ i, Module Λ (P i)]
    (S : Set ι) (idx : ι → Fin m) :
    (let _ : DecidableEq S := Classical.decEq S; ⨁ (t : S), P (idx t.1)) ≃ₗ[Λ]
      (let _ : DecidableEq (Fin m) := Classical.decEq (Fin m);
        ⨁ (i : Fin m), ({t : S // idx t.1 = i} →₀ P i)) := by
  classical
  let I : Fin m → Type _ := fun i ↦ {t : S // idx t.1 = i}
  let eS : S ≃ Σ i : Fin m, I i :=
    { toFun := fun t ↦ ⟨idx t.1, ⟨t, rfl⟩⟩, invFun := fun p ↦ p.2.1,
      left_inv := fun _ ↦ rfl, right_inv := fun ⟨_, _, rfl⟩ ↦ rfl }
  exact (DirectSum.lequivCongrLeft Λ eS).trans ((DirectSum.congrLinearEquiv fun p ↦
    linearEquivOfIndexEq P (p.2.2 : idx (eS.symm p).1 = p.1)).trans
      ((DirectSum.sigmaLcurryEquiv Λ (δ := fun i (_ : I i) ↦ P i)).trans
        (DirectSum.congrLinearEquiv fun i ↦ (finsuppLEquivDirectSum Λ (P i) (I i)).symm)))

/-- Existence of a finite irredundant regular decomposition of a left Artinian ring `Λ`. -/
lemma exists_artinian_regular_decomp (Λ : Type u) [Ring Λ] [IsArtinianRing Λ] [Small.{v} Λ] :
    ∃ (m : ℕ) (P : Fin m → Type v) (_ : ∀ i, AddCommGroup (P i)) (_ : ∀ i, Module Λ (P i)),
      (∀ i, Module.Finite Λ (P i)) ∧ (∀ i, Module.Projective Λ (P i)) ∧
      (∀ i, TauCeti.IsIndecomposableModule Λ (P i)) ∧ (∀ i, IsLocalRing (Module.End Λ (P i))) ∧
      (∀ {i j}, i ≠ j → IsEmpty (P i ≃ₗ[Λ] P j)) ∧
      (∃ (n : ℕ) (repIdx : Fin n → Fin m), Nonempty (Λ ≃ₗ[Λ] ⨁ (k : Fin n), P (repIdx k))) := by
  classical
  obtain ⟨n, e, he, hprim⟩ := TauCeti.exists_completeOrthogonalIdempotents_isPrimitiveIdempotent Λ
  let E : Fin n → Type u := fun k ↦ (Ideal.span {e k} : Ideal Λ)
  let S : Setoid (Fin n) :=
    { r := fun k₁ k₂ ↦ Nonempty (E k₁ ≃ₗ[Λ] E k₂)
      iseqv :=
        { refl := fun k ↦ ⟨LinearEquiv.refl Λ (E k)⟩, symm := fun ⟨φ⟩ ↦ ⟨φ.symm⟩,
          trans := fun ⟨φ⟩ ⟨ψ⟩ ↦ ⟨φ.trans ψ⟩ } }
  let Q := Quotient S; have hQfin : Finite Q := Quotient.finite S
  let _ : Fintype Q := Fintype.ofFinite Q
  let m : ℕ := Fintype.card Q; let eqv : Q ≃ Fin m := Fintype.equivFin Q
  let rep : Fin m → Fin n := fun i ↦ Quotient.out (eqv.symm i)
  let repIdx : Fin n → Fin m := fun k ↦ eqv (Quotient.mk S k)
  let P : Fin m → Type v := fun i ↦ Shrink.{v} (E (rep i))
  let eP : ∀ i : Fin m, P i ≃ₗ[Λ] E (rep i) := fun i ↦ Shrink.linearEquiv Λ (E (rep i))
  have hPind : ∀ i : Fin m, TauCeti.IsIndecomposableModule Λ (P i) := fun i ↦
    (hprim (rep i)).isIndecomposableModule.of_linearEquiv (eP i).symm
  have hEk_iso : ∀ k : Fin n, Nonempty (E k ≃ₗ[Λ] P (repIdx k)) := fun k ↦ by
    have hmk : Quotient.mk S k = Quotient.mk S (rep (repIdx k)) := by
      dsimp only [rep, repIdx]; rw [eqv.symm_apply_apply, Quotient.out_eq]
    obtain ⟨ψ⟩ := Quotient.exact (s := S) hmk; exact ⟨ψ.trans (eP (repIdx k)).symm⟩
  exact ⟨m, P, inferInstance, inferInstance,
    fun i ↦ have : Module.Finite Λ (E (rep i)) :=
      Module.Finite.iff_fg.mpr (Submodule.fg_span_singleton (e (rep i)));
      Module.Finite.equiv (eP i).symm,
    fun i ↦ have : Module.Projective Λ (E (rep i)) := (he.idem (rep i)).projective_span_singleton;
      Module.Projective.of_equiv' (eP i).symm,
    hPind,
    fun i ↦ TauCeti.isLocalRing_end_of_isIndecomposable
      (isFiniteLength_iff_isNoetherian_isArtinian.mpr ⟨inferInstance, inferInstance⟩) (hPind i),
    fun {i j} hij ↦ ⟨fun φ ↦ hij (eqv.symm.injective (by
      rw [← Quotient.out_eq (eqv.symm i), ← Quotient.out_eq (eqv.symm j)]
      exact Quotient.sound ⟨(eP i).symm.trans (φ.trans (eP j))⟩))⟩,
    n, repIdx, ⟨(LinearEquiv.ofBijective (DirectSum.coeLinearMap _)
      he.isInternal_span_singleton).symm.trans
        (DirectSum.congrLinearEquiv fun k ↦ (hEk_iso k).some)⟩⟩

/-- Canonical number of isomorphism classes of indecomposable projective left `Λ`-modules over a
left Artinian ring `Λ`. -/
@[expose]
noncomputable def artinianIndecProjCount (Λ : Type u) [Ring Λ] [IsArtinianRing Λ] : ℕ :=
  (exists_artinian_regular_decomp.{u, u} Λ).choose

/-- Base universe-`u` family of irredundant indecomposable projective left `Λ`-modules. -/
@[expose]
noncomputable def artinianRegularP (Λ : Type u) [Ring Λ] [IsArtinianRing Λ] :
    Fin (artinianIndecProjCount Λ) → Type u :=
  (exists_artinian_regular_decomp.{u, u} Λ).choose_spec.choose

noncomputable instance artinianRegularP_addCommGroup (Λ : Type u) [Ring Λ] [IsArtinianRing Λ]
    (i : Fin (artinianIndecProjCount Λ)) : AddCommGroup (artinianRegularP Λ i) :=
  (exists_artinian_regular_decomp.{u, u} Λ).choose_spec.choose_spec.choose i

noncomputable instance artinianRegularP_module (Λ : Type u) [Ring Λ] [IsArtinianRing Λ]
    (i : Fin (artinianIndecProjCount Λ)) : Module Λ (artinianRegularP Λ i) :=
  (exists_artinian_regular_decomp.{u, u} Λ).choose_spec.choose_spec.choose_spec.choose i

lemma artinianIndecProj_small (Λ : Type u) [Ring Λ] [IsArtinianRing Λ] [Small.{v} Λ]
    (i : Fin (artinianIndecProjCount Λ)) : Small.{v} (artinianRegularP Λ i) := by
  have hfin : Module.Finite Λ (artinianRegularP Λ i) :=
    (exists_artinian_regular_decomp.{u, u} Λ).choose_spec.choose_spec.choose_spec.choose_spec.1 i
  obtain ⟨_, _, hf⟩ := Module.Finite.exists_fin' Λ (artinianRegularP Λ i)
  exact small_of_surjective.{v, u, u} hf

noncomputable instance artinianRegularP_small_inst (Λ : Type u) [Ring Λ] [IsArtinianRing Λ]
    [Small.{v} Λ] (i : Fin (artinianIndecProjCount Λ)) : Small.{v} (artinianRegularP Λ i) :=
  artinianIndecProj_small Λ i

/-- A complete irredundant family of representatives of indecomposable projective left `Λ`-modules
in universe `v`, over a left Artinian ring `Λ` with `[Small.{v} Λ]`. -/
noncomputable abbrev artinianIndecProj (Λ : Type u) [Ring Λ] [IsArtinianRing Λ] [Small.{v} Λ] :
    Fin (artinianIndecProjCount Λ) → Type v := fun i ↦ Shrink.{v} (artinianRegularP Λ i)

private lemma artinianIndecProj_spec (Λ : Type u) [Ring Λ] [IsArtinianRing Λ] [Small.{v} Λ] :
    let m := artinianIndecProjCount Λ; let P := artinianIndecProj.{u, v} Λ
    (∀ i, Module.FinitePresentation Λ (P i)) ∧ (∀ i, Module.Projective Λ (P i)) ∧
    (∀ i, TauCeti.IsIndecomposableModule Λ (P i)) ∧ (∀ i, IsLocalRing (Module.End Λ (P i))) ∧
    (∀ {i j}, i ≠ j → IsEmpty (P i ≃ₗ[Λ] P j)) ∧
    (∃ (n : ℕ) (repIdx : Fin n → Fin m), Nonempty (Λ ≃ₗ[Λ] ⨁ (k : Fin n), P (repIdx k))) := by
  have hspec : (∀ i, Module.Finite Λ (artinianRegularP Λ i)) ∧
      (∀ i, Module.Projective Λ (artinianRegularP Λ i)) ∧
      (∀ i, TauCeti.IsIndecomposableModule Λ (artinianRegularP Λ i)) ∧
      (∀ i, IsLocalRing (Module.End Λ (artinianRegularP Λ i))) ∧
      (∀ {i j}, i ≠ j → IsEmpty (artinianRegularP Λ i ≃ₗ[Λ] artinianRegularP Λ j)) ∧
      (∃ (n : ℕ) (repIdx : Fin n → Fin (artinianIndecProjCount Λ)),
        Nonempty (Λ ≃ₗ[Λ] ⨁ (k : Fin n), artinianRegularP Λ (repIdx k))) :=
    (exists_artinian_regular_decomp.{u, u} Λ).choose_spec.choose_spec.choose_spec.choose_spec
  rcases hspec with ⟨hfin, hproj, hind, hloc, hnoniso, n, repIdx, ⟨eΛ⟩⟩
  let eS : ∀ i, artinianIndecProj.{u, v} Λ i ≃ₗ[Λ] artinianRegularP Λ i := fun i ↦
    Shrink.linearEquiv Λ (artinianRegularP Λ i)
  refine ⟨fun i ↦ ?_, fun i ↦ ?_, fun i ↦ (hind i).of_linearEquiv (eS i).symm, fun i ↦ ?_,
    fun {i j} hij ↦ ⟨fun φ ↦ (hnoniso hij).false ((eS i).symm.trans (φ.trans (eS j)))⟩,
    n, repIdx, ⟨eΛ.trans (DirectSum.congrLinearEquiv fun k ↦ (eS (repIdx k)).symm)⟩⟩
  · have := hfin i; have := hproj i
    have : Module.Projective Λ (artinianIndecProj.{u, v} Λ i) :=
      Module.Projective.of_equiv' (eS i).symm
    have : Module.Finite Λ (artinianIndecProj.{u, v} Λ i) := Module.Finite.equiv (eS i).symm
    exact Module.finitePresentation_of_projective Λ _
  · have := hproj i; exact Module.Projective.of_equiv' (eS i).symm
  · have := hloc i; exact (eS i).symm.conjRingEquiv.isLocalRing

theorem artinianIndecProj_finitePresentation (Λ : Type u) [Ring Λ] [IsArtinianRing Λ]
    [Small.{v} Λ] (i : Fin (artinianIndecProjCount Λ)) :
    Module.FinitePresentation Λ (artinianIndecProj.{u, v} Λ i) :=
  (artinianIndecProj_spec.{u, v} Λ).1 i

theorem artinianIndecProj_projective (Λ : Type u) [Ring Λ] [IsArtinianRing Λ] [Small.{v} Λ]
    (i : Fin (artinianIndecProjCount Λ)) :
    Module.Projective Λ (artinianIndecProj.{u, v} Λ i) :=
  (artinianIndecProj_spec.{u, v} Λ).2.1 i

theorem artinianIndecProj_indecomposable (Λ : Type u) [Ring Λ] [IsArtinianRing Λ] [Small.{v} Λ]
    (i : Fin (artinianIndecProjCount Λ)) :
    TauCeti.IsIndecomposableModule Λ (artinianIndecProj.{u, v} Λ i) :=
  (artinianIndecProj_spec.{u, v} Λ).2.2.1 i

theorem artinianIndecProj_localEnd (Λ : Type u) [Ring Λ] [IsArtinianRing Λ] [Small.{v} Λ]
    (i : Fin (artinianIndecProjCount Λ)) :
    IsLocalRing (Module.End Λ (artinianIndecProj.{u, v} Λ i)) :=
  (artinianIndecProj_spec.{u, v} Λ).2.2.2.1 i

theorem artinianIndecProj_noniso_of_ne (Λ : Type u) [Ring Λ] [IsArtinianRing Λ] [Small.{v} Λ]
    {i j : Fin (artinianIndecProjCount Λ)} (hij : i ≠ j) :
    IsEmpty (artinianIndecProj.{u, v} Λ i ≃ₗ[Λ] artinianIndecProj.{u, v} Λ j) :=
  (artinianIndecProj_spec.{u, v} Λ).2.2.2.2.1 hij

private theorem projective_split_directSum_of_regular_decomp {Λ : Type u} [Ring Λ]
    {m n : ℕ} (P : Fin m → Type v) [∀ i, AddCommGroup (P i)] [∀ i, Module Λ (P i)]
    (hPfin : ∀ i, Module.Finite Λ (P i)) (hPloc : ∀ i, IsLocalRing (Module.End Λ (P i)))
    (repIdx : Fin n → Fin m) (eΛ : Λ ≃ₗ[Λ] ⨁ (k : Fin n), P (repIdx k))
    (M : Type v') [AddCommGroup M] [Module Λ M] [Module.Projective Λ M] :
    ∃ I : Fin m → Type v', Nonempty (M ≃ₗ[Λ] ⨁ i : Fin m, (I i →₀ P i)) := by
  classical
  obtain ⟨s, hs⟩ := Module.Projective.out (R := Λ) (P := M)
  let π : (M →₀ Λ) →ₗ[Λ] M := Finsupp.linearCombination Λ id
  have hs_inj : Function.Injective s := Function.HasLeftInverse.injective ⟨π, hs⟩
  have hcompl := isCompl_range_ker_of_comp_eq_id (LinearMap.ext hs : π ∘ₗ s = LinearMap.id)
  let eF : (M →₀ Λ) ≃ₗ[Λ] ⨁ (t : Σ _ : M, Fin n), P (repIdx t.2) :=
    (finsuppLEquivDirectSum Λ Λ M).trans ((DirectSum.congrLinearEquiv fun _ ↦ eΛ).trans
      (DirectSum.sigmaLcurryEquiv Λ (δ := fun (_ : M) (k : Fin n) ↦ P (repIdx k))).symm)
  obtain ⟨S, ⟨eS⟩, _⟩ := Module.crawleyJonssonWarfield_of_finite
    (fun t ↦ hPfin (repIdx t.2)) (fun t ↦ hPloc (repIdx t.2)) eF hcompl
  refine ⟨fun i ↦ {t : S // repIdx t.1.2 = i}, ⟨(LinearEquiv.ofInjective s hs_inj).trans
    (eS.trans (directSumDegroupEquiv P S (fun t ↦ repIdx t.2)))⟩⟩

private theorem exists_regular_decomp_of_exhaustive (Λ : Type u) [Ring Λ] [IsArtinianRing Λ]
    [Small.{v} Λ] {m : ℕ} (P : Fin m → Type v) [∀ i, AddCommGroup (P i)] [∀ i, Module Λ (P i)]
    (hexh : ∀ (Q : Type v) [AddCommGroup Q] [Module Λ Q] [Module.Projective Λ Q],
      TauCeti.IsIndecomposableModule Λ Q → ∃ i, Nonempty (Q ≃ₗ[Λ] P i)) :
    ∃ (n : ℕ) (repIdx : Fin n → Fin m), Nonempty (Λ ≃ₗ[Λ] ⨁ (k : Fin n), P (repIdx k)) := by
  classical
  obtain ⟨n, e, he, hprim⟩ := TauCeti.exists_completeOrthogonalIdempotents_isPrimitiveIdempotent Λ
  let E : Fin n → Type u := fun k ↦ (Ideal.span {e k} : Ideal Λ)
  let S : Fin n → Type v := fun k ↦ Shrink.{v} (E k)
  let eS : ∀ k, S k ≃ₗ[Λ] E k := fun k ↦ Shrink.linearEquiv Λ (E k)
  have hS_iso : ∀ k, ∃ i, Nonempty (S k ≃ₗ[Λ] P i) := fun k ↦
    have : Module.Projective Λ (E k) := (he.idem k).projective_span_singleton
    have : Module.Projective Λ (S k) := Module.Projective.of_equiv' (eS k).symm
    hexh (S k) ((hprim k).isIndecomposableModule.of_linearEquiv (eS k).symm)
  choose repIdx hrep using hS_iso
  exact ⟨n, repIdx, ⟨(LinearEquiv.ofBijective (DirectSum.coeLinearMap _)
    he.isInternal_span_singleton).symm.trans
      (DirectSum.congrLinearEquiv fun k ↦ (eS k).symm.trans (hrep k).some)⟩⟩

/-- Exhaustiveness of `artinianIndecProj Λ` across arbitrary universes `v'`: every indecomposable
projective left `Λ`-module `Q : Type v'` is isomorphic to `artinianIndecProj Λ i` for some `i`. -/
theorem artinianIndecProj_exhaustive (Λ : Type u) [Ring Λ] [IsArtinianRing Λ] [Small.{v} Λ]
    (Q : Type v') [AddCommGroup Q] [Module Λ Q] [Module.Projective Λ Q]
    (hQind : TauCeti.IsIndecomposableModule Λ Q) :
    ∃ i : Fin (artinianIndecProjCount Λ), Nonempty (Q ≃ₗ[Λ] artinianIndecProj.{u, v} Λ i) := by
  classical
  obtain ⟨hfp, _, _, hloc, _, n, repIdx, ⟨eΛ⟩⟩ := artinianIndecProj_spec.{u, v} Λ
  obtain ⟨s, hs⟩ := Module.Projective.out (R := Λ) (P := Q)
  let π : (Q →₀ Λ) →ₗ[Λ] Q := Finsupp.linearCombination Λ id
  have hs_inj : Function.Injective s := Function.HasLeftInverse.injective ⟨π, hs⟩
  have hcompl := isCompl_range_ker_of_comp_eq_id (LinearMap.ext hs : π ∘ₗ s = LinearMap.id)
  let eF : (Q →₀ Λ) ≃ₗ[Λ]
      ⨁ (t : Σ _ : Q, Fin n), artinianIndecProj.{u, v} Λ (repIdx t.2) :=
    (finsuppLEquivDirectSum Λ Λ Q).trans ((DirectSum.congrLinearEquiv fun _ ↦ eΛ).trans
      (DirectSum.sigmaLcurryEquiv Λ (δ := fun (_ : Q) (k : Fin n) ↦
        artinianIndecProj.{u, v} Λ (repIdx k))).symm)
  obtain ⟨S, ⟨eS⟩, _⟩ := Module.crawleyJonssonWarfield_of_finite
    (fun t ↦ have := hfp (repIdx t.2); inferInstance) (fun t ↦ hloc (repIdx t.2)) eF hcompl
  obtain ⟨t, ht⟩ := hQind.exists_nonempty_linearEquiv_of_directSum
    ((LinearEquiv.ofInjective s hs_inj).trans eS)
  exact ⟨repIdx t.1.2, ht⟩

/-- Existence of a finite irredundant family of indecomposable projective left `Λ`-modules over
any left Artinian ring `Λ` (in particular any Artin algebra). -/
theorem exists_complete_indecomposable_projectives (Λ : Type u) [Ring Λ] [IsArtinianRing Λ]
    [Small.{v} Λ] :
    ∃ (m : ℕ) (P : Fin m → Type v) (_ : ∀ i, AddCommGroup (P i)) (_ : ∀ i, Module Λ (P i)),
      (∀ i, Module.FinitePresentation Λ (P i)) ∧ (∀ i, Module.Projective Λ (P i)) ∧
      (∀ i, TauCeti.IsIndecomposableModule Λ (P i)) ∧ (∀ i, IsLocalRing (Module.End Λ (P i))) ∧
      (∀ {i j}, i ≠ j → IsEmpty (P i ≃ₗ[Λ] P j)) ∧
      (∀ (Q : Type v) [AddCommGroup Q] [Module Λ Q] [Module.Projective Λ Q],
        TauCeti.IsIndecomposableModule Λ Q → ∃ i, Nonempty (Q ≃ₗ[Λ] P i)) :=
  ⟨artinianIndecProjCount Λ, artinianIndecProj.{u, v} Λ, inferInstance, inferInstance,
    artinianIndecProj_finitePresentation Λ, artinianIndecProj_projective Λ,
    artinianIndecProj_indecomposable Λ, artinianIndecProj_localEnd Λ,
    artinianIndecProj_noniso_of_ne Λ, fun Q _ _ _ hQ ↦ artinianIndecProj_exhaustive Λ Q hQ⟩

/-- Specialization of `exists_complete_indecomposable_projectives` to an Artin `C`-algebra. -/
theorem exists_complete_indecomposable_projectives_of_artinAlgebra
    (C : Type u₀) (Λ : Type u) [CommRing C] [IsArtinianRing C] [Ring Λ]
    [Algebra C Λ] [Module.Finite C Λ] [Small.{v} Λ] :
    ∃ (m : ℕ) (P : Fin m → Type v) (_ : ∀ i, AddCommGroup (P i)) (_ : ∀ i, Module Λ (P i)),
      (∀ i, Module.FinitePresentation Λ (P i)) ∧ (∀ i, Module.Projective Λ (P i)) ∧
      (∀ i, TauCeti.IsIndecomposableModule Λ (P i)) ∧ (∀ i, IsLocalRing (Module.End Λ (P i))) ∧
      (∀ {i j}, i ≠ j → IsEmpty (P i ≃ₗ[Λ] P j)) ∧
      (∀ (Q : Type v) [AddCommGroup Q] [Module Λ Q] [Module.Projective Λ Q],
        TauCeti.IsIndecomposableModule Λ Q → ∃ i, Nonempty (Q ≃ₗ[Λ] P i)) :=
  have : IsArtinianRing Λ := IsArtinianRing.of_finite C Λ
  exists_complete_indecomposable_projectives Λ

/-- Preorder on `Fin m` given by the transitive closure of the nonzero-`Hom` relation on a family
of nontrivial modules `P : Fin m → Type v`. -/
@[instance_reducible, expose]
def homTransPreorder (Λ : Type u) [Ring Λ] {m : ℕ} (P : Fin m → Type v)
    [∀ i, AddCommGroup (P i)] [∀ i, Module Λ (P i)] [∀ i, Nontrivial (P i)] :
    Preorder (Fin m) where
  le a b := Relation.TransGen (fun i j ↦ Nontrivial (P i →ₗ[Λ] P j)) a b
  lt a b := Relation.TransGen (fun i j ↦ Nontrivial (P i →ₗ[Λ] P j)) a b ∧
    ¬ Relation.TransGen (fun i j ↦ Nontrivial (P i →ₗ[Λ] P j)) b a
  le_refl a := Relation.TransGen.single
    ⟨⟨LinearMap.id, 0, fun h ↦ by
      obtain ⟨x, hx⟩ := exists_ne (0 : P a); exact hx (DFunLike.congr_fun h x)⟩⟩
  le_trans _ _ _ h₁ h₂ := Relation.TransGen.trans h₁ h₂
  lt_iff_le_not_ge _ _ := Iff.rfl

@[simp]
theorem homTransPreorder_le_iff (Λ : Type u) [Ring Λ] {m : ℕ} (P : Fin m → Type v)
    [∀ i, AddCommGroup (P i)] [∀ i, Module Λ (P i)] [∀ i, Nontrivial (P i)] (a b : Fin m) :
    (homTransPreorder Λ P).le a b ↔
      Relation.TransGen (fun i j ↦ Nontrivial (P i →ₗ[Λ] P j)) a b := Iff.rfl

/-- Any irredundant finite family `P : Fin m → Type v` of finitely presented projective left
`Λ`-modules with local endomorphism rings forms a `HomologicalSystem` under `homTransPreorder`. -/
noncomputable def projectiveHomologicalSystem (Λ : Type u) [Ring Λ] [Small.{v} Λ]
    {m : ℕ} (P : Fin m → Type v) [∀ i, AddCommGroup (P i)] [∀ i, Module Λ (P i)]
    [hfp : ∀ i, Module.FinitePresentation Λ (P i)] [hproj : ∀ i, Module.Projective Λ (P i)]
    [hloc : ∀ i, IsLocalRing (Module.End Λ (P i))]
    (hnoniso : ∀ {i j}, i ≠ j → IsEmpty (P i ≃ₗ[Λ] P j)) :
    @HomologicalSystem.{u, v, 0} Λ _ _ (Fin m) (@homTransPreorder Λ _ m P _ _ fun i ↦
      TauCeti.nontrivial_of_nontrivial_end (R := Λ) (M := P i)) :=
  let _ : ∀ i, Nontrivial (P i) := fun i ↦ TauCeti.nontrivial_of_nontrivial_end (R := Λ) (M := P i)
  let _ : Preorder (Fin m) := homTransPreorder Λ P
  { Δ := P, finitePresentation := hfp, localEnd := hloc, noniso_of_ne := hnoniso,
    hom_nonzero_le := fun h ↦ Relation.TransGen.single h,
    ext_nonzero_lt := fun {i j} hext ↦ by
      have := hproj i; have : CategoryTheory.Projective (ModuleCat.of Λ (P i)) :=
        ModuleCat.projective_of_categoryTheory_projective _
      exact False.elim (not_nontrivial_iff_subsingleton.mpr
        (Ext.subsingleton_of_projective _ _ 0) hext) }

/-- Canonical `HomologicalSystem` of irredundant indecomposable projective left `Λ`-modules over
a left Artinian ring `Λ`. -/
noncomputable def artinianProjectiveHomologicalSystem (Λ : Type u) [Ring Λ] [IsArtinianRing Λ]
    [Small.{v} Λ] :
    @HomologicalSystem.{u, v, 0} Λ _ _ (Fin (artinianIndecProjCount Λ))
      (@homTransPreorder Λ _ (artinianIndecProjCount Λ) (artinianIndecProj.{u, v} Λ) _ _
        fun i ↦ (artinianIndecProj_indecomposable Λ i).nontrivial) :=
  @projectiveHomologicalSystem.{u, v} Λ _ _ (artinianIndecProjCount Λ)
    (artinianIndecProj.{u, v} Λ) _ _ (artinianIndecProj_finitePresentation Λ)
    (artinianIndecProj_projective Λ) (artinianIndecProj_localEnd Λ)
    (artinianIndecProj_noniso_of_ne Λ)

private lemma isProjective_of_extendedDeltaFiltration_aux {Λ : Type u} [Ring Λ] [Small.{v} Λ]
    {Ω : Type w} [Preorder Ω] {H : HomologicalSystem.{u, v, w} Λ Ω}
    (hHproj : ∀ ω : Ω, Module.Projective Λ (H.Δ ω)) :
    ∀ (n : ℕ) (M : Type v) [AddCommGroup M] [Module Λ M]
      (F : ExtendedDeltaFiltration H M), F.length = n → Module.Projective Λ M
  | 0, M, _, _, F, hlen => by
    have hbot : (⊥ : Submodule Λ M) = ⊤ := by
      rw [← F.submod_zero, ← F.submod_last]; congr 1; ext; simp [hlen]
    have : Subsingleton (⊤ : Submodule Λ M) :=
      hbot ▸ (inferInstance : Subsingleton (⊥ : Submodule Λ M))
    have : Subsingleton M := (Submodule.topEquiv (R := Λ) (M := M)).symm.subsingleton
    exact ⟨⟨0, fun _ ↦ Subsingleton.elim _ _⟩⟩
  | n + 1, M, _, _, F, hlen => by
    classical
    let k0 : Fin F.length := ⟨0, by omega⟩; let Q := M ⧸ F.submod k0.succ
    let g : M →ₗ[Λ] Q := (F.submod k0.succ).mkQ
    have hg : Function.Surjective g := Submodule.mkQ_surjective _
    have hcomap : Submodule.comap (F.submod k0.succ).subtype (F.submod k0.castSucc) = ⊥ := by
      rw [show k0.castSucc = 0 from rfl, F.submod_zero, Submodule.comap_bot, Submodule.ker_subtype]
    obtain ⟨φ0⟩ := F.stepIso k0
    let eM1 : ↥(F.submod k0.succ) ≃ₗ[Λ] (let _ : DecidableEq Ω := Classical.decEq Ω;
        ⨁ (ω : F.support k0), (F.indexType k0 ω →₀ H.Δ ω.1)) :=
      ((Submodule.quotEquivOfEq _ ⊥ hcomap).trans (Submodule.quotEquivOfEqBot _ rfl)).symm.trans φ0
    have : ∀ ω : F.support k0, Module.Projective Λ (F.indexType k0 ω →₀ H.Δ ω.1) := fun ω ↦
      have := hHproj ω.1
      Module.Projective.of_equiv' (finsuppLEquivDirectSum Λ (H.Δ ω.1) (F.indexType k0 ω)).symm
    have : Module.Projective Λ (let _ : DecidableEq Ω := Classical.decEq Ω;
        ⨁ (ω : F.support k0), (F.indexType k0 ω →₀ H.Δ ω.1)) := Module.Projective.directSum
    have : Module.Projective Λ ↥(F.submod k0.succ) := Module.Projective.of_equiv' eM1.symm
    have hmono : Monotone F.submod := fun a b hab ↦ by
      induction b using Fin.inductionOn with
      | zero => obtain rfl : a = 0 := le_bot_iff.mp hab; exact le_rfl
      | succ b ihb =>
        rcases hab.lt_or_eq with hlt | rfl
        · exact (ihb (Fin.le_castSucc_iff.mpr hlt)).trans (F.strictMono b).le
        · exact le_rfl
    let FQ : ExtendedDeltaFiltration H Q :=
      { length := n, submod := fun j ↦ (F.submod ⟨j + 1, by omega⟩).map g,
        submod_zero := by
          rw [show (⟨(0 : Fin (n + 1)) + 1, by omega⟩ : Fin (F.length + 1)) = k0.succ from
            Fin.ext rfl, eq_bot_iff]
          rintro _ ⟨_, hx, rfl⟩
          exact (Submodule.mem_bot Λ).mpr ((Submodule.Quotient.mk_eq_zero _).mpr hx),
        submod_last := by
          rw [show (⟨(Fin.last n : Fin (n + 1)) + 1, by omega⟩ : Fin (F.length + 1)) =
            Fin.last F.length from Fin.ext (by simp [hlen]), F.submod_last, Submodule.map_top]
          exact LinearMap.range_eq_top.mpr hg,
        strictMono := fun j ↦ by
          have h1 := hmono (by simp [k0] : k0.succ ≤ ⟨j.castSucc + 1, by omega⟩)
          have h2 := hmono (by simp [k0] : k0.succ ≤ ⟨j.succ + 1, by omega⟩)
          rw [← Submodule.ker_mkQ (F.submod k0.succ)] at h1 h2
          have hlt : F.submod ⟨j.castSucc + 1, by omega⟩ <
              F.submod ⟨j.succ + 1, by omega⟩ := by
            convert F.strictMono ⟨j + 1, by omega⟩ using 2 <;> ext <;>
              simp [Fin.val_castSucc, Fin.val_succ]
          refine lt_of_le_of_ne (Submodule.map_mono hlt.le) fun heq ↦ hlt.ne ?_
          rw [← Submodule.comap_map_eq_self h1, heq, Submodule.comap_map_eq_self h2],
        support := fun j ↦ F.support ⟨j + 1, by omega⟩,
        indexType := fun j ↦ F.indexType ⟨j + 1, by omega⟩,
        stepIso := fun j ↦ by
          let j' : Fin F.length := ⟨j + 1, by omega⟩
          let A := (F.submod ⟨(j.castSucc : ℕ) + 1, by omega⟩).map g
          let B := (F.submod ⟨(j.succ : ℕ) + 1, by omega⟩).map g
          have hA : A.comap g = F.submod j'.castSucc := by
            have := Submodule.comap_map_eq_self (f := g) (p := F.submod j'.castSucc)
              (by rw [Submodule.ker_mkQ]; exact hmono (by simp [k0, j']))
            dsimp only [A]; rwa [show (⟨(j.castSucc : ℕ) + 1, by omega⟩ : Fin (F.length + 1)) =
              j'.castSucc from Fin.ext (by simp [j', Fin.val_castSucc])]
          have hB : B.comap g = F.submod j'.succ := by
            have := Submodule.comap_map_eq_self (f := g) (p := F.submod j'.succ)
              (by rw [Submodule.ker_mkQ]; exact hmono (by simp [k0, j']))
            dsimp only [B]; rwa [show (⟨(j.succ : ℕ) + 1, by omega⟩ : Fin (F.length + 1)) =
              j'.succ from Fin.ext (by simp [j', Fin.val_succ])]
          obtain ⟨φ⟩ := F.stepIso j'
          exact ⟨(LinearMap.comapSubquotientEquivOfSurjective g hg A B).symm.trans
            ((Submodule.subquotientEquivOfEq (A.comap g) (B.comap g)
              (F.submod j'.castSucc) (F.submod j'.succ) hA hB).trans φ)⟩ }
    have : Module.Projective Λ Q := isProjective_of_extendedDeltaFiltration_aux hHproj n Q FQ rfl
    obtain ⟨σ, hσ⟩ := LinearMap.exists_rightInverse_of_surjective g (LinearMap.range_eq_top.mpr hg)
    have : Module.Projective Λ (LinearMap.range σ) := Module.Projective.of_equiv'
      (LinearEquiv.ofInjective σ (Function.HasLeftInverse.injective ⟨g, LinearMap.congr_fun hσ⟩))
    have hcompl_step : IsCompl (F.submod k0.succ) (LinearMap.range σ) := by
      have h := (isCompl_range_ker_of_comp_eq_id hσ).symm; rwa [Submodule.ker_mkQ] at h
    exact Module.Projective.of_equiv' (Submodule.prodEquivOfIsCompl _ _ hcompl_step)

private lemma isExtendedDeltaFiltered_of_proj_aux {Λ : Type u} [Ring Λ] [IsArtinianRing Λ]
    [Small.{v} Λ] {m : ℕ} (P : Fin m → Type v) [∀ i, AddCommGroup (P i)] [∀ i, Module Λ (P i)]
    (hPfin : ∀ i, Module.Finite Λ (P i)) (hPloc : ∀ i, IsLocalRing (Module.End Λ (P i)))
    (hexh : ∀ (Q : Type v) [AddCommGroup Q] [Module Λ Q] [Module.Projective Λ Q],
      TauCeti.IsIndecomposableModule Λ Q → ∃ i, Nonempty (Q ≃ₗ[Λ] P i))
    {Ω : Type w} [Preorder Ω] (H : HomologicalSystem.{u, v, w} Λ Ω)
    (hΔ : Ω ≃ Fin m) (hiso : ∀ ω, Nonempty (H.Δ ω ≃ₗ[Λ] P (hΔ ω)))
    (M : Type v) [AddCommGroup M] [Module Λ M] (hMproj : Module.Projective Λ M) :
    IsExtendedDeltaFiltered H M := by
  classical
  let _ : Fintype Ω := Fintype.ofEquiv (Fin m) hΔ.symm
  rcases subsingleton_or_nontrivial M with _ | _
  · exact isExtendedDeltaFiltered_zero H M
  · obtain ⟨_, repIdx, ⟨eΛ⟩⟩ := exists_regular_decomp_of_exhaustive Λ P hexh
    obtain ⟨I, ⟨eM⟩⟩ := projective_split_directSum_of_regular_decomp P hPfin hPloc repIdx eΛ M
    have hcom : Submodule.comap (⊤ : Submodule Λ M).subtype (⊥ : Submodule Λ M) = ⊥ := by
      rw [Submodule.comap_bot, Submodule.ker_subtype]
    let eUniv : Fin m ≃ (Finset.univ : Finset Ω) :=
      { toFun := fun i ↦ ⟨hΔ.symm i, Finset.mem_univ _⟩, invFun := fun ω ↦ hΔ ω.1,
        left_inv := hΔ.apply_symm_apply,
        right_inv := fun ⟨ω, _⟩ ↦ Subtype.ext (hΔ.symm_apply_apply ω) }
    let eStep : (↥(⊤ : Submodule Λ M) ⧸
        Submodule.comap (⊤ : Submodule Λ M).subtype (⊥ : Submodule Λ M)) ≃ₗ[Λ]
        (let _ : DecidableEq Ω := Classical.decEq Ω;
          ⨁ (ω : (Finset.univ : Finset Ω)), (I (hΔ ω.1) →₀ H.Δ ω.1)) :=
      ((Submodule.quotEquivOfEq _ ⊥ hcom).trans (Submodule.quotEquivOfEqBot _ rfl)).trans
        (Submodule.topEquiv.trans (eM.trans ((DirectSum.lequivCongrLeft Λ eUniv).trans
          (DirectSum.congrLinearEquiv fun ω ↦ Finsupp.mapRange.linearEquiv (hiso ω.1).some.symm))))
    refine ⟨{
      length := 1, submod := ![⊥, ⊤], submod_zero := rfl, submod_last := rfl,
      strictMono := fun k ↦ by fin_cases k; exact bot_lt_top,
      support := fun _ ↦ Finset.univ, indexType := fun _ ω ↦ I (hΔ ω),
      stepIso := fun k ↦ by fin_cases k; exact ⟨eStep⟩ }⟩

/-- For any left Artinian ring `Λ` and complete irredundant family `P : Fin m → Type v` of
indecomposable projective left `Λ`-modules, the extended `Δ`-filtered modules under
`projectiveHomologicalSystem Λ P` are precisely the projective left `Λ`-modules. -/
theorem isExtendedDeltaFiltered_projectiveSystem_iff (Λ : Type u) [Ring Λ] [IsArtinianRing Λ]
    [Small.{v} Λ] {m : ℕ} (P : Fin m → Type v) [∀ i, AddCommGroup (P i)] [∀ i, Module Λ (P i)]
    [hfp : ∀ i, Module.FinitePresentation Λ (P i)] [hproj : ∀ i, Module.Projective Λ (P i)]
    [hloc : ∀ i, IsLocalRing (Module.End Λ (P i))]
    (hnoniso : ∀ {i j}, i ≠ j → IsEmpty (P i ≃ₗ[Λ] P j))
    (hexh : ∀ (Q : Type v) [AddCommGroup Q] [Module Λ Q] [Module.Projective Λ Q],
      TauCeti.IsIndecomposableModule Λ Q → ∃ i, Nonempty (Q ≃ₗ[Λ] P i))
    (M : Type v) [AddCommGroup M] [Module Λ M] :
    @IsExtendedDeltaFiltered Λ _ _ (Fin m)
        (@homTransPreorder Λ _ m P _ _ fun i ↦
          TauCeti.nontrivial_of_nontrivial_end (R := Λ) (M := P i))
        (projectiveHomologicalSystem Λ P hnoniso) M _ _ ↔ Module.Projective Λ M := by
  let _ : ∀ i, Nontrivial (P i) := fun i ↦ TauCeti.nontrivial_of_nontrivial_end (R := Λ) (M := P i)
  let _ : Preorder (Fin m) := homTransPreorder Λ P
  exact ⟨fun ⟨F⟩ ↦ isProjective_of_extendedDeltaFiltration_aux hproj F.length M F rfl,
    isExtendedDeltaFiltered_of_proj_aux P (fun i ↦ have := hfp i; inferInstance) hloc hexh
      (projectiveHomologicalSystem Λ P hnoniso) (Equiv.refl _)
      (fun i ↦ ⟨LinearEquiv.refl Λ (P i)⟩) M⟩

/-- Canonical `artinianProjectiveHomologicalSystem` specialization of
`isExtendedDeltaFiltered_projectiveSystem_iff`. -/
theorem isExtendedDeltaFiltered_artinianProjectiveSystem_iff (Λ : Type u) [Ring Λ]
    [IsArtinianRing Λ] [Small.{v} Λ] (M : Type v) [AddCommGroup M] [Module Λ M] :
    @IsExtendedDeltaFiltered Λ _ _ (Fin (artinianIndecProjCount Λ))
        (@homTransPreorder Λ _ (artinianIndecProjCount Λ) (artinianIndecProj.{u, v} Λ) _ _
          fun i ↦ (artinianIndecProj_indecomposable Λ i).nontrivial)
        (artinianProjectiveHomologicalSystem.{u, v} Λ) M _ _ ↔ Module.Projective Λ M := by
  let _ := artinianIndecProj_finitePresentation.{u, v} Λ
  let _ := artinianIndecProj_projective.{u, v} Λ; let _ := artinianIndecProj_localEnd.{u, v} Λ
  let _ : ∀ i, Nontrivial (artinianIndecProj.{u, v} Λ i) := fun i ↦
    (artinianIndecProj_indecomposable Λ i).nontrivial
  let _ : Preorder (Fin (artinianIndecProjCount Λ)) :=
    homTransPreorder Λ (artinianIndecProj.{u, v} Λ)
  exact isExtendedDeltaFiltered_projectiveSystem_iff Λ (artinianIndecProj.{u, v} Λ)
    (artinianIndecProj_noniso_of_ne Λ)
    (fun Q _ _ _ hQ ↦ artinianIndecProj_exhaustive Λ Q hQ) M

end ProjectiveSystem

/-! ### 2. Simple modules, heredity ideals, quasi-hereditary algebras, and `AuslanderQ2` -/

section QuasiHereditary

/-- A two-sided ideal `J` of a ring `Λ` is a **heredity ideal** if it is idempotent (`J ^ 2 = J`),
satisfies `J * Ring.jacobson Λ * J = ⊥`, and is projective as a left `Λ`-module. -/
structure IsHeredityIdeal (Λ : Type u) [Ring Λ] (J : Ideal Λ) : Prop where
  isTwoSided : J.IsTwoSided
  sq_eq : J ^ 2 = J
  mul_jacobson_mul_eq_bot : J * Ring.jacobson Λ * J = ⊥
  projective : Module.Projective Λ J

theorem isHeredityIdeal_def {Λ : Type u} [Ring Λ] {J : Ideal Λ} :
    IsHeredityIdeal Λ J ↔
      J.IsTwoSided ∧ J ^ 2 = J ∧ J * Ring.jacobson Λ * J = ⊥ ∧ Module.Projective Λ J :=
  ⟨fun h ↦ ⟨h.1, h.2, h.3, h.4⟩, fun ⟨h1, h2, h3, h4⟩ ↦ ⟨h1, h2, h3, h4⟩⟩

lemma mul_jacobson_mul_eq_bot_iff {Λ : Type u} [Ring Λ] (J : Ideal Λ) :
    J * Ring.jacobson Λ * J = ⊥ ↔
      ∀ x ∈ J, ∀ r ∈ Ring.jacobson Λ, ∀ y ∈ J, x * r * y = 0 := by
  refine ⟨fun h x hx r hr y hy ↦ Ideal.mem_bot.mp
    (h ▸ Ideal.mul_mem_mul (Ideal.mul_mem_mul hx hr) hy), fun h ↦ ?_⟩
  rw [eq_bot_iff, Ideal.mul_le]; intro z hz y hy
  let φ : Λ →ₗ[Λ] Λ :=
    { toFun := (· * y), map_add' := fun a b ↦ add_mul a b y,
      map_smul' := fun a b ↦ mul_assoc a b y }
  change z ∈ LinearMap.ker φ
  exact (Ideal.mul_le.mpr fun x hx r hr ↦ LinearMap.mem_ker.mpr (h x hx r hr y hy)) hz

/-- A ring `Λ` is **quasi-hereditary** (in the Dlab–Ringel heredity-chain sense) if it admits a
finite strictly increasing chain `⊥ = J₀ < J₁ < ⋯ < Jₜ = ⊤` of two-sided ideals such that each
subquotient `J_{k+1} / J_k` is a heredity ideal in `Λ ⧸ J_k`. -/
@[expose]
def IsQuasiHereditary (Λ : Type u) [Ring Λ] : Prop :=
  ∃ (t : ℕ) (J : Fin (t + 1) → Ideal Λ) (hTwo : ∀ k, (J k).IsTwoSided),
    J 0 = ⊥ ∧ J (Fin.last t) = ⊤ ∧ (∀ k : Fin t, J k.castSucc < J k.succ) ∧
      ∀ k : Fin t, let _ := hTwo k.castSucc
        IsHeredityIdeal (Λ ⧸ J k.castSucc) ((J k.succ).map (Ideal.Quotient.mk (J k.castSucc)))

private lemma ideal_sq_eq_mul {R : Type*} [Ring R] (I : Ideal R) : I ^ 2 = I * I := by
  rw [Submodule.pow_succ, Submodule.pow_one]

private lemma isHeredityIdeal_top_of_divisionRing (D : Type u) [DivisionRing D] :
    IsHeredityIdeal D (⊤ : Ideal D) where
  isTwoSided := inferInstance
  sq_eq := by rw [ideal_sq_eq_mul, Ideal.top_mul]
  mul_jacobson_mul_eq_bot := by
    have := Ideal.bot_isMaximal (K := D)
    rw [le_bot_iff.mp (Ring.jacobson_le_of_isMaximal (⊥ : Ideal D)), Ideal.mul_bot, Ideal.bot_mul]
  projective := Module.Projective.of_equiv' Submodule.topEquiv.symm

private lemma isHeredityIdeal_of_ringEquiv {R S : Type*} [Ring R] [Ring S] (e : R ≃+* S)
    {I : Ideal R} {J : Ideal S} (hI : IsHeredityIdeal R I)
    (hIJ : ∀ x : S, x ∈ J ↔ e.symm x ∈ I) : IsHeredityIdeal S J := by
  have hI2 : I.IsTwoSided := hI.isTwoSided
  have hJ2 : J.IsTwoSided := ⟨fun b hx ↦ (hIJ _).mpr
    (by simpa [map_mul] using I.mul_mem_right (e.symm b) ((hIJ _).mp hx))⟩
  have hsq : J ^ 2 = J := by
    rw [ideal_sq_eq_mul]; refine le_antisymm Ideal.mul_le_left fun y hy ↦ ?_
    have him : e.symm y ∈ I • I := by
      change e.symm y ∈ I * I; rw [← ideal_sq_eq_mul, hI.sq_eq]; exact (hIJ y).mp hy
    let φ : R →ₛₗ[e.toRingHom] S :=
      { toFun := e, map_add' := e.map_add, map_smul' := fun r x ↦ e.map_mul r x }
    have : RingHomSurjective e.toRingHom := ⟨e.surjective⟩
    obtain ⟨z, hz, rfl⟩ := (e.apply_symm_apply y ▸
      Submodule.mem_map_of_mem (f := φ) him : y ∈ Submodule.map φ (I • I))
    refine Submodule.smul_induction_on hz ?_
      fun a b ha hb ↦ by rw [map_add]; exact Submodule.add_mem _ ha hb
    intro r hr s hs; change e (r * s) ∈ J * J; rw [map_mul]
    exact Ideal.mul_mem_mul ((hIJ (e r)).mpr (by simp [hr])) ((hIJ (e s)).mpr (by simp [hs]))
  have hjac : J * Ring.jacobson S * J = ⊥ := by
    rw [mul_jacobson_mul_eq_bot_iff]; intro x hx r hr y hy
    exact e.symm.injective (by
      simpa [map_mul] using (mul_jacobson_mul_eq_bot_iff I).mp hI.mul_jacobson_mul_eq_bot
        (e.symm x) ((hIJ x).mp hx) (e.symm r) (Ring.le_comap_jacobson (e.symm : S →+* R) hr)
        (e.symm y) ((hIJ y).mp hy))
  have hproj : Module.Projective S J := by
    have : Module.Projective R I := hI.projective
    have : RingHomInvPair e.toRingHom e.symm.toRingHom :=
      ⟨RingHom.ext e.symm_apply_apply, RingHom.ext e.apply_symm_apply⟩
    have : RingHomInvPair e.symm.toRingHom e.toRingHom :=
      ⟨RingHom.ext e.apply_symm_apply, RingHom.ext e.symm_apply_apply⟩
    exact Module.Projective.of_equiv
      ({ toFun := fun x ↦ ⟨e x.1, (hIJ (e x.1)).mpr (by simp [x.2])⟩,
         invFun := fun y ↦ ⟨e.symm y.1, (hIJ y.1).mp y.2⟩,
         left_inv := fun x ↦ Subtype.ext (e.symm_apply_apply x.1),
         right_inv := fun y ↦ Subtype.ext (e.apply_symm_apply y.1),
         map_add' := fun a b ↦ Subtype.ext (e.map_add a.1 b.1),
         map_smul' := fun r a ↦ Subtype.ext (e.map_mul r a.1) } : I ≃ₛₗ[e.toRingHom] J)
  exact ⟨hJ2, hsq, hjac, hproj⟩

private lemma isQuasiHereditary_of_two_step {Λ D : Type u} [Ring Λ] [DivisionRing D]
    (J₁ : Ideal Λ) [hJ₁2 : J₁.IsTwoSided] (hJ₁_bot : J₁ ≠ ⊥) (hJ₁_top : J₁ ≠ ⊤)
    (hJ₁_her : IsHeredityIdeal Λ J₁) (eQuot : Λ ⧸ J₁ ≃+* D) : IsQuasiHereditary Λ := by
  let J : Fin 3 → Ideal Λ := ![⊥, J₁, ⊤]
  have hTwo : ∀ k : Fin 3, (J k).IsTwoSided := fun k ↦ by
    fin_cases k <;> dsimp [J] <;> infer_instance
  refine ⟨2, J, hTwo, rfl, rfl, fun k ↦ ?_, fun k ↦ ?_⟩
  · fin_cases k; exacts [lt_of_le_of_ne bot_le hJ₁_bot.symm, lt_of_le_of_ne le_top hJ₁_top]
  · fin_cases k
    · let e0 : Λ ≃+* Λ ⧸ (⊥ : Ideal Λ) := RingEquiv.ofBijective (Ideal.Quotient.mk ⊥)
        ⟨(RingHom.injective_iff_ker_eq_bot _).mpr Ideal.mk_ker, Ideal.Quotient.mk_surjective⟩
      dsimp [J]; refine isHeredityIdeal_of_ringEquiv e0 hJ₁_her fun x ↦ ?_
      change x ∈ Ideal.map (Ideal.Quotient.mk (⊥ : Ideal Λ)) J₁ ↔ e0.symm x ∈ J₁
      have : RingHomSurjective (Ideal.Quotient.mk (⊥ : Ideal Λ)) := ⟨Ideal.Quotient.mk_surjective⟩
      rw [Ideal.mem_map_iff_of_surjective _ Ideal.Quotient.mk_surjective]
      exact ⟨fun ⟨_, ha, hae⟩ ↦ (e0.injective ((e0.apply_symm_apply x).trans hae.symm)) ▸ ha,
        fun hx ↦ ⟨e0.symm x, hx, e0.apply_symm_apply x⟩⟩
    · dsimp [J]; have : RingHomSurjective (Ideal.Quotient.mk J₁) := ⟨Ideal.Quotient.mk_surjective⟩
      refine isHeredityIdeal_of_ringEquiv eQuot.symm (isHeredityIdeal_top_of_divisionRing D)
        fun x ↦ ?_
      change x ∈ Ideal.map (Ideal.Quotient.mk J₁) ⊤ ↔ eQuot x ∈ (⊤ : Ideal D)
      simp only [Submodule.mem_top, iff_true]
      obtain ⟨a, rfl⟩ := Ideal.Quotient.mk_surjective x
      exact Ideal.mem_map_of_mem _ Submodule.mem_top

/-- Any family of pairwise non-isomorphic finitely presented simple left `R`-modules indexed by
a preorder `(Ω, ≤)` satisfying HS4 forms a `HomologicalSystem`. -/
def simplesHomologicalSystem (R : Type u) [Ring R] [Small.{v} R] {Ω : Type w} [Preorder Ω]
    (S : Ω → Type v) [∀ ω, AddCommGroup (S ω)] [∀ ω, Module R (S ω)]
    [hfp : ∀ ω, Module.FinitePresentation R (S ω)] [hsimp : ∀ ω, IsSimpleModule R (S ω)]
    (hnoniso : ∀ {ω ω'}, ω ≠ ω' → IsEmpty (S ω ≃ₗ[R] S ω'))
    (hext : ∀ {ω ω'},
      Nontrivial (Ext.{v} (ModuleCat.of R (S ω)) (ModuleCat.of R (S ω')) 1) →
        ω ≤ ω' ∧ ¬ (ω' ≤ ω)) : HomologicalSystem.{u, v, w} R Ω where
  Δ := S; finitePresentation := hfp
  localEnd ω := by
    have : Nontrivial (S ω) := IsSimpleModule.nontrivial R (S ω)
    have : Nontrivial (Module.End R (S ω)) := ⟨⟨LinearMap.id, 0, fun h ↦ by
      obtain ⟨x, hx⟩ := exists_ne (0 : S ω); exact hx (DFunLike.congr_fun h x)⟩⟩
    exact IsLocalRing.of_isUnit_or_isUnit_one_sub_self fun f ↦ by
      rcases f.bijective_or_eq_zero with hf | hf
      · exact Or.inl ((Module.End.isUnit_iff f).mpr hf)
      · rw [hf, sub_zero]; exact Or.inr isUnit_one
  noniso_of_ne := hnoniso
  hom_nonzero_le {ω ω'} hhom := by
    obtain ⟨φ⟩ := (TauCeti.nontrivial_linearMap_iff_nonempty_linearEquiv).mp hhom
    by_contra hnot; have heq : ω = ω' := by by_contra hne; exact (hnoniso hne).false φ
    subst heq; exact hnot le_rfl
  ext_nonzero_lt := hext

private def OrderWrap (α : Type*) := α

/-- A finite irredundant family `S : Fin m → Type v` of finitely presented simple left `R`-modules
admits a total order `≤` making `(S; Fin m, ≤)` a `HomologicalSystem` if and only if its
`Ext¹`-relation `fun a b ↦ Nontrivial (Ext¹(S a, S b))` is acyclic. -/
theorem exists_totalOrder_simples_homologicalSystem_iff (R : Type u) [Ring R] [Small.{v} R]
    {m : ℕ} (S : Fin m → Type v) [∀ i, AddCommGroup (S i)] [∀ i, Module R (S i)]
    [hfp : ∀ i, Module.FinitePresentation R (S i)] [hsimp : ∀ i, IsSimpleModule R (S i)]
    (hnoniso : ∀ {i j}, i ≠ j → IsEmpty (S i ≃ₗ[R] S j)) :
    (∃ (inst : LinearOrder (Fin m)) (H : @HomologicalSystem.{u, v, 0} R _ _ (Fin m)
        inst.toPreorder),
        ∀ i : Fin m,
          Nonempty (@HomologicalSystem.Δ R _ _ (Fin m) inst.toPreorder H i ≃ₗ[R] S i)) ↔
      ∀ i : Fin m, ¬ Relation.TransGen (fun a b ↦
        Nontrivial (Ext.{v} (ModuleCat.of R (S a)) (ModuleCat.of R (S b)) 1)) i i := by
  let E : Fin m → Fin m → Prop := fun a b ↦
    Nontrivial (Ext.{v} (ModuleCat.of R (S a)) (ModuleCat.of R (S b)) 1)
  constructor
  · rintro ⟨inst, H, heq⟩ i hcycle
    have hlt : ∀ {a b}, E a b → inst.lt a b := fun {a b} hab ↦ by
      let ⟨φa⟩ := heq a; let ⟨φb⟩ := heq b
      have hab' : Nontrivial (Ext.{v} (ModuleCat.of R (S a)) (ModuleCat.of R (S b)) 1) := hab
      have hext : Nontrivial (Ext.{v}
          (ModuleCat.of R (@HomologicalSystem.Δ R _ _ (Fin m) inst.toPreorder H a))
          (ModuleCat.of R (@HomologicalSystem.Δ R _ _ (Fin m) inst.toPreorder H b)) 1) :=
        (TauCeti.extAddEquivOfIso φa.symm.toModuleIso φb.symm.toModuleIso
          1).nontrivial_congr.mp hab'
      exact (inst.lt_iff_le_not_ge a b).mpr
        (@HomologicalSystem.ext_nonzero_lt R _ _ (Fin m) inst.toPreorder H a b hext)
    have htr : ∀ {a b}, Relation.TransGen E a b → inst.lt a b := fun {a b} h ↦ by
      induction h with
      | single hab => exact hlt hab
      | tail _ hbc ih => exact @lt_trans _ inst.toPreorder _ _ _ ih (hlt hbc)
    exact @lt_irrefl _ inst.toPreorder i (htr hcycle)
  · intro hacyc
    let r : Fin m → Fin m → Prop := Relation.ReflTransGen E
    have hr_po : IsPartialOrder (Fin m) r :=
      { refl := fun _ ↦ Relation.ReflTransGen.refl,
        trans := fun _ _ _ h1 h2 ↦ Relation.ReflTransGen.trans h1 h2,
        antisymm := fun a b hab hba ↦ by
          by_contra hne; have hne' : b ≠ a := fun h ↦ hne h.symm
          exact hacyc a (Relation.TransGen.trans
            ((Relation.reflTransGen_iff_eq_or_transGen.mp hab).resolve_left hne')
            ((Relation.reflTransGen_iff_eq_or_transGen.mp hba).resolve_left hne)) }
    obtain ⟨s, hs_lin, hrs⟩ := @extend_partialOrder (Fin m) r hr_po
    classical
    let instWrap : LinearOrder (OrderWrap (Fin m)) :=
      { le := s, le_refl := hs_lin.refl, le_trans := hs_lin.trans,
        le_antisymm := hs_lin.antisymm, le_total := hs_lin.total,
        toDecidableLE := Classical.decRel s }
    let inst : LinearOrder (Fin m) :=
      @LinearOrder.lift' (Fin m) (OrderWrap (Fin m)) instWrap id Function.injective_id
    let H := @simplesHomologicalSystem.{u, v, 0} R _ _ (Fin m) inst.toPreorder S _ _ hfp hsimp
      hnoniso (fun {i j} hij ↦ ⟨hrs _ _ (Relation.ReflTransGen.single hij), fun hji ↦ by
        have heq := hs_lin.antisymm i j (hrs _ _ (Relation.ReflTransGen.single hij)) hji
        subst heq; exact hacyc i (Relation.TransGen.single hij)⟩)
    exact ⟨inst, H, fun i ↦ ⟨LinearEquiv.refl R (S i)⟩⟩

/-- One-dimensional `ℚ`-vector space equipped with the left `R`-module structure induced by
a ring homomorphism `φ : R →+* ℚ`. -/
@[ext]
structure RingHomRatMod {R : Type*} [NonAssocSemiring R] (φ : R →+* ℚ) : Type where
  /-- Underlying rational scalar. -/
  val : ℚ

section RingHomRatModInst
variable {R : Type*} [NonAssocSemiring R] (φ : R →+* ℚ)
instance : Zero (RingHomRatMod φ) := ⟨⟨0⟩⟩
instance : Add (RingHomRatMod φ) := ⟨fun x y ↦ ⟨x.val + y.val⟩⟩
instance : Neg (RingHomRatMod φ) := ⟨fun x ↦ ⟨-x.val⟩⟩
instance : Sub (RingHomRatMod φ) := ⟨fun x y ↦ ⟨x.val - y.val⟩⟩
instance : SMul ℕ (RingHomRatMod φ) := ⟨fun n x ↦ ⟨n • x.val⟩⟩
instance : SMul ℤ (RingHomRatMod φ) := ⟨fun n x ↦ ⟨n • x.val⟩⟩
instance : AddCommGroup (RingHomRatMod φ) :=
  Function.Injective.addCommGroup RingHomRatMod.val (fun _ _ h ↦ RingHomRatMod.ext h)
    rfl (fun _ _ ↦ rfl) (fun _ ↦ rfl) (fun _ _ ↦ rfl) (fun _ _ ↦ rfl) (fun _ _ ↦ rfl)
end RingHomRatModInst

instance {R : Type*} [Ring R] (φ : R →+* ℚ) : Module R (RingHomRatMod φ) where
  smul r x := ⟨φ r * x.val⟩
  one_smul x := RingHomRatMod.ext (by change φ 1 * x.val = x.val; simp)
  mul_smul r s x := RingHomRatMod.ext
    (by change φ (r * s) * x.val = φ r * (φ s * x.val); rw [map_mul, mul_assoc])
  smul_zero r := RingHomRatMod.ext (by change φ r * 0 = 0; exact mul_zero _)
  smul_add r x y := RingHomRatMod.ext
    (by change φ r * (x.val + y.val) = φ r * x.val + φ r * y.val; ring)
  add_smul r s x := RingHomRatMod.ext
    (by change φ (r + s) * x.val = φ r * x.val + φ s * x.val; rw [map_add, add_mul])
  zero_smul x := RingHomRatMod.ext (by change φ 0 * x.val = 0; simp)

private lemma isSimpleModule_ringHomRatMod {R : Type*} [Ring R] [Algebra ℚ R] (φ : R →+* ℚ)
    (hφ : ∀ q : ℚ, φ (algebraMap ℚ R q) = q) : IsSimpleModule R (RingHomRatMod φ) :=
  isSimpleModule_iff_toSpanSingleton_surjective.mpr
    ⟨⟨⟨1⟩, 0, fun h ↦ one_ne_zero (congrArg RingHomRatMod.val h)⟩, fun v hv w ↦
      ⟨algebraMap ℚ R (w.val / v.val), RingHomRatMod.ext (by
        change φ (algebraMap ℚ R (w.val / v.val)) * v.val = w.val
        rw [hφ]; exact div_mul_cancel₀ w.val (fun h ↦ hv (RingHomRatMod.ext h)))⟩⟩

private lemma nontrivial_ext_of_non_split_ulift {R : Type u} [Ring R] [Small.{v'} R]
    {A M B : Type} [AddCommGroup A] [Module R A] [AddCommGroup M] [Module R M]
    [AddCommGroup B] [Module R B] (f : A →ₗ[R] M) (g : M →ₗ[R] B)
    (hf : Function.Injective f) (hg : Function.Surjective g)
    (hfg : LinearMap.range f = LinearMap.ker g)
    (hns : ¬ ∃ σ : M →ₗ[R] A, σ.comp f = LinearMap.id) :
    Nontrivial (Ext.{v'} (ModuleCat.of R (ULift.{v', 0} B))
      (ModuleCat.of R (ULift.{v', 0} A)) 1) := by
  let eA : ULift.{v', 0} A ≃ₗ[R] A := ULift.moduleEquiv
  let eM : ULift.{v', 0} M ≃ₗ[R] M := ULift.moduleEquiv
  let eB : ULift.{v', 0} B ≃ₗ[R] B := ULift.moduleEquiv
  let f' : ModuleCat.of R (ULift.{v', 0} A) ⟶ ModuleCat.of R (ULift.{v', 0} M) :=
    ModuleCat.ofHom (eM.symm.toLinearMap ∘ₗ f ∘ₗ eA.toLinearMap)
  let g' : ModuleCat.of R (ULift.{v', 0} M) ⟶ ModuleCat.of R (ULift.{v', 0} B) :=
    ModuleCat.ofHom (eB.symm.toLinearMap ∘ₗ g ∘ₗ eM.toLinearMap)
  have hfg' : f' ≫ g' = 0 := ModuleCat.hom_ext <| LinearMap.ext fun x ↦ eB.injective (by
    have hx : f (eA x) ∈ LinearMap.ker g := hfg ▸ ⟨eA x, rfl⟩
    simpa [f', g', eB, eM, eA] using LinearMap.mem_ker.mp hx)
  let S : ShortComplex (ModuleCat.{v'} R) := ShortComplex.mk f' g' hfg'
  have hS : S.ShortExact := by
    refine ModuleCat.shortComplex_shortExact S ?_ ?_ ?_
    · intro x; refine ⟨fun hx ↦ ?_, fun ⟨a, ha⟩ ↦ ?_⟩
      · have hker : eM x ∈ LinearMap.ker g := LinearMap.mem_ker.mpr
          (by have := congrArg eB hx; simpa [S, g', eB, eM] using this)
        obtain ⟨a, ha⟩ := hfg.symm.le hker
        exact ⟨eA.symm a, eM.injective (by simpa [S, f', eA, eM] using ha)⟩
      · rw [← ha]; apply eB.injective
        have : f (eA a) ∈ LinearMap.ker g := hfg ▸ ⟨eA a, rfl⟩
        simpa [S, f', g', eB, eM, eA] using LinearMap.mem_ker.mp this
    · intro a b hab; apply eA.injective; apply hf; simpa [S, f', eM] using congrArg eM hab
    · intro y; obtain ⟨m, hm⟩ := hg (eB y)
      exact ⟨eM.symm m, eB.injective (by simpa [S, g', eB, eM] using hm)⟩
  refine nontrivial_of_ne hS.extClass 0 fun hzero ↦ ?_
  have hcomp : hS.extClass.comp (Ext.mk₀ (𝟙 (ModuleCat.of R (ULift.{v', 0} A)))) (add_zero 1) =
      0 := by rw [hzero, Ext.zero_comp]
  obtain ⟨x₂, hx₂⟩ := Ext.contravariant_sequence_exact₁ hS (ModuleCat.of R (ULift.{v', 0} A))
    (Ext.mk₀ (𝟙 (ModuleCat.of R (ULift.{v', 0} A)))) rfl hcomp
  have hx₂' : ((Ext.mk₀ f').comp (Ext.mk₀ (Ext.addEquiv₀ x₂)) (zero_add 0)) =
      Ext.mk₀ (𝟙 (ModuleCat.of R (ULift.{v', 0} A))) := by
    simpa [Ext.mk₀_addEquiv₀_apply] using hx₂
  rw [Ext.mk₀_comp_mk₀] at hx₂'
  refine hns ⟨eA.toLinearMap ∘ₗ (Ext.addEquiv₀ x₂).hom ∘ₗ eM.symm.toLinearMap,
    LinearMap.ext fun a ↦ ?_⟩
  have h1 := congrArg (fun (m : ModuleCat.of R (ULift.{v', 0} A) ⟶
      ModuleCat.of R (ULift.{v', 0} A)) ↦ eA (m.hom (eA.symm a)))
    (Ext.addEquiv₀.symm.injective hx₂')
  simpa [S, f', eA, eM] using h1

/-! #### 2a. The 5-dimensional quasi-hereditary counterexample `AuslanderQ2` -/

/-- The 5-dimensional `ℚ`-subalgebra of lower-triangular `3 × 3` matrices over `ℚ` whose `(0, 0)`
and `(2, 2)` entries coincide (isomorphic to the Auslander algebra of `ℚ[x]/(x²)`). -/
@[expose]
def AuslanderQ2 : Subalgebra ℚ (Matrix (Fin 3) (Fin 3) ℚ) where
  carrier := {M | M 0 1 = 0 ∧ M 0 2 = 0 ∧ M 1 2 = 0 ∧ M 2 2 = M 0 0}
  mul_mem' {M N} hM hN := by
    rcases hM with ⟨hM01, hM02, hM12, hM22⟩; rcases hN with ⟨hN01, hN02, hN12, hN22⟩
    simp only [Set.mem_ofPred_eq, Matrix.mul_apply, Fin.sum_univ_three]
    exact ⟨by simp [hM01, hM02, hN01], by simp [hM01, hM02, hN02, hN12],
      by simp [hM12, hN02, hN12], by simp [hM01, hM02, hM22, hN02, hN12, hN22]⟩
  one_mem' := by simp
  add_mem' {M N} hM hN := by
    rcases hM with ⟨hM01, hM02, hM12, hM22⟩; rcases hN with ⟨hN01, hN02, hN12, hN22⟩
    simp only [Set.mem_ofPred_eq, Matrix.add_apply]
    exact ⟨by simp [hM01, hN01], by simp [hM02, hN02], by simp [hM12, hN12], by simp [hM22, hN22]⟩
  zero_mem' := by simp
  algebraMap_mem' q := by simp [Algebra.algebraMap_eq_smul_one]

instance : IsArtinianRing AuslanderQ2 := Subalgebra.isArtinianRing AuslanderQ2

private lemma auslanderQ2_mul_00 (M N : AuslanderQ2) : (M * N).1 0 0 = M.1 0 0 * N.1 0 0 := by
  simp [Matrix.mul_apply, Fin.sum_univ_three, M.2.1, M.2.2.1]

private lemma auslanderQ2_mul_11 (M N : AuslanderQ2) : (M * N).1 1 1 = M.1 1 1 * N.1 1 1 := by
  simp [Matrix.mul_apply, Fin.sum_univ_three, M.2.2.2.1, N.2.1]

private lemma auslanderQ2_mul_10 (M N : AuslanderQ2) :
    (M * N).1 1 0 = M.1 1 0 * N.1 0 0 + M.1 1 1 * N.1 1 0 := by
  simp [Matrix.mul_apply, Fin.sum_univ_three, M.2.2.2.1]

private lemma auslanderQ2_mul_21 (M N : AuslanderQ2) :
    (M * N).1 2 1 = M.1 2 1 * N.1 1 1 + M.1 0 0 * N.1 2 1 := by
  simp [Matrix.mul_apply, Fin.sum_univ_three, M.2.2.2.2, N.2.1]

private def mkAuslander (a b c d e : ℚ) : AuslanderQ2 :=
  ⟨!![a, 0, 0; c, b, 0; e, d, a], ⟨rfl, rfl, rfl, rfl⟩⟩

private def auslanderE0 : AuslanderQ2 := mkAuslander 1 0 0 0 0
private def auslanderE1 : AuslanderQ2 := mkAuslander 0 1 0 0 0
private def auslanderE10 : AuslanderQ2 := mkAuslander 0 0 1 0 0
private def auslanderE21 : AuslanderQ2 := mkAuslander 0 0 0 1 0

private lemma auslanderE1_idem : IsIdempotentElem auslanderE1 := by
  ext i j; change (auslanderE1.1 * auslanderE1.1) i j = auslanderE1.1 i j
  fin_cases i <;> fin_cases j <;>
    simp [auslanderE1, mkAuslander, Matrix.mul_apply, Fin.sum_univ_three]

/-- Coordinate projection `M ↦ M 0 0` from `AuslanderQ2` to `ℚ`. -/
def auslanderProj00 : AuslanderQ2 →+* ℚ where
  toFun M := M.1 0 0; map_one' := rfl; map_mul' := auslanderQ2_mul_00; map_zero' := rfl
  map_add' _ _ := rfl

/-- Coordinate projection `M ↦ M 1 1` from `AuslanderQ2` to `ℚ`. -/
def auslanderProj11 : AuslanderQ2 →+* ℚ where
  toFun M := M.1 1 1; map_one' := rfl; map_mul' := auslanderQ2_mul_11; map_zero' := rfl
  map_add' _ _ := rfl

/-- The two-sided heredity ideal `J₁ = ker(M ↦ M 0 0)` of `AuslanderQ2`. -/
def auslanderJ1 : Ideal AuslanderQ2 := RingHom.ker auslanderProj00

instance : auslanderJ1.IsTwoSided := inferInstanceAs (RingHom.ker auslanderProj00).IsTwoSided

@[simp]
theorem mem_auslanderJ1_iff (M : AuslanderQ2) : M ∈ auslanderJ1 ↔ M.1 0 0 = 0 := Iff.rfl

private def auslanderPi : AuslanderQ2 →+* ℚ × ℚ := auslanderProj00.prod auslanderProj11

private lemma ker_auslanderPi_eq_jacobson :
    RingHom.ker auslanderPi = Ring.jacobson AuslanderQ2 := by
  refine le_antisymm ?_ ?_
  · intro X hX; rw [← Ideal.jacobson_bot, Ideal.mem_jacobson_iff]; intro Y; let Z := Y * X
    have hX00 : X.1 0 0 = 0 := (congrArg Prod.fst hX :)
    have hX11 : X.1 1 1 = 0 := (congrArg Prod.snd hX :)
    have hZ00 : Z.1 0 0 = 0 := by rw [auslanderQ2_mul_00, hX00, mul_zero]
    have hZ11 : Z.1 1 1 = 0 := by rw [auslanderQ2_mul_11, hX11, mul_zero]
    have hZ3 : Z * Z * Z = 0 := by
      ext i j; change ((Z.1 * Z.1) * Z.1) i j = 0; have hZ := Z.2
      fin_cases i <;> fin_cases j <;>
        simp [Matrix.mul_apply, Fin.sum_univ_three, hZ.1, hZ.2.1, hZ.2.2.1, hZ.2.2.2, hZ00, hZ11]
    refine ⟨1 - Z + Z ^ 2, Ideal.mem_bot.mpr ?_⟩
    calc (1 - Z + Z ^ 2) * Y * X + (1 - Z + Z ^ 2) - 1
        = (1 - Z + Z ^ 2) * Z + (1 - Z + Z ^ 2) - 1 := by rw [mul_assoc]
      _ = Z * Z * Z := by rw [pow_two]; noncomm_ring
      _ = 0 := hZ3
  · have : RingHomSurjective auslanderPi := ⟨fun ⟨a, b⟩ ↦ ⟨mkAuslander a b 0 0 0, rfl⟩⟩
    have hprod_jac : Ring.jacobson (ℚ × ℚ) = ⊥ :=
      IsArtinianRing.isSemisimpleRing_iff_jacobson.mp inferInstance
    rw [RingHom.ker_eq_comap_bot, ← hprod_jac]; exact Ring.le_comap_jacobson auslanderPi

/-- `auslanderJ1` is a heredity ideal of `AuslanderQ2`. -/
theorem isHeredityIdeal_auslanderJ1 : IsHeredityIdeal AuslanderQ2 auslanderJ1 := by
  have hsq : auslanderJ1 ^ 2 = auslanderJ1 := by
    rw [ideal_sq_eq_mul]; refine le_antisymm Ideal.mul_le_left fun X hX ↦ ?_
    have hX00 : X.1 0 0 = 0 := (mem_auslanderJ1_iff X).mp hX
    let Y : AuslanderQ2 := mkAuslander 0 (X.1 2 1) (X.1 2 0) 0 0
    have hXeq : X = auslanderE1 * X + auslanderE21 * Y := by
      ext i j; change X.1 i j = (auslanderE1.1 * X.1 + auslanderE21.1 * Y.1) i j
      simp only [Matrix.add_apply, Matrix.mul_apply, Fin.sum_univ_three]
      have hXm := X.2; fin_cases i <;> fin_cases j <;> simp [auslanderE1, auslanderE21,
        mkAuslander, Y, hXm.1, hXm.2.1, hXm.2.2.1, hXm.2.2.2, hX00]
    rw [hXeq]; exact (auslanderJ1 * auslanderJ1).add_mem
      (Ideal.mul_mem_mul ((mem_auslanderJ1_iff _).mpr rfl) hX)
      (Ideal.mul_mem_mul ((mem_auslanderJ1_iff _).mpr rfl) ((mem_auslanderJ1_iff Y).mpr rfl))
  have hjac : auslanderJ1 * Ring.jacobson AuslanderQ2 * auslanderJ1 = ⊥ := by
    rw [mul_jacobson_mul_eq_bot_iff]; intro X hX R hR Y hY
    have hRker : R ∈ RingHom.ker auslanderPi := ker_auslanderPi_eq_jacobson ▸ hR
    have hX00 : X.1 0 0 = 0 := (mem_auslanderJ1_iff X).mp hX
    have hR00 : R.1 0 0 = 0 := (congrArg Prod.fst hRker :)
    have hR11 : R.1 1 1 = 0 := (congrArg Prod.snd hRker :)
    have hY00 : Y.1 0 0 = 0 := (mem_auslanderJ1_iff Y).mp hY
    have hXm := X.2; have hRm := R.2; have hYm := Y.2
    ext i j; change ((X.1 * R.1) * Y.1) i j = 0; fin_cases i <;> fin_cases j <;>
      simp [Matrix.mul_apply, Fin.sum_univ_three, hXm.1, hXm.2.1, hXm.2.2.1, hXm.2.2.2,
        hRm.1, hRm.2.1, hRm.2.2.1, hYm.1, hYm.2.1, hYm.2.2.1, hYm.2.2.2, hX00, hR00, hR11, hY00]
  have hproj : Module.Projective AuslanderQ2 auslanderJ1 := by
    let P1 : Ideal AuslanderQ2 := Ideal.span {auslanderE1}
    have : Module.Projective AuslanderQ2 P1 := auslanderE1_idem.projective_span_singleton
    let mkP1 : ℚ → ℚ → P1 := fun b d ↦ ⟨mkAuslander 0 b 0 d 0, by
      rw [TauCeti.mem_span_singleton_iff_mul_eq_self auslanderE1_idem]; ext i j
      change ((mkAuslander 0 b 0 d 0).1 * auslanderE1.1) i j = (mkAuslander 0 b 0 d 0).1 i j
      fin_cases i <;> fin_cases j <;>
        simp [auslanderE1, mkAuslander, Matrix.mul_apply, Fin.sum_univ_three]⟩
    let φ : auslanderJ1 →ₗ[AuslanderQ2] P1 × P1 :=
      { toFun := fun X ↦ (mkP1 (X.1.1 1 0) (X.1.1 2 0), mkP1 (X.1.1 1 1) (X.1.1 2 1)),
        map_add' := fun _ _ ↦ by
          apply Prod.ext <;> apply Subtype.ext <;> ext i j <;> fin_cases i <;> fin_cases j <;>
            simp [mkP1, mkAuslander],
        map_smul' := fun A X ↦ by
          have hX00 : X.1.1 0 0 = 0 := (mem_auslanderJ1_iff X.1).mp X.2
          have hA := A.2; have hX := X.1.2
          apply Prod.ext <;> apply Subtype.ext <;> ext i j <;>
            change (mkP1 _ _).1.1 i j = (A.1 * (mkP1 _ _).1.1) i j <;>
            fin_cases i <;> fin_cases j <;> simp [mkP1, mkAuslander, Matrix.mul_apply,
              Fin.sum_univ_three, hA.1, hA.2.1, hA.2.2.1, hA.2.2.2, hX.1, hX00] }
    have hP1col : ∀ u : P1, u.1.1 0 0 = 0 ∧ u.1.1 1 0 = 0 ∧ u.1.1 2 0 = 0 := fun u ↦ by
      have hu := (TauCeti.mem_span_singleton_iff_mul_eq_self auslanderE1_idem).mp u.2
      refine ⟨?_, ?_, ?_⟩ <;> [have h := congrArg (fun M : AuslanderQ2 ↦ M.1 0 0) hu;
        have h := congrArg (fun M : AuslanderQ2 ↦ M.1 1 0) hu;
        have h := congrArg (fun M : AuslanderQ2 ↦ M.1 2 0) hu] <;>
        exact (by simpa [auslanderE1, mkAuslander, Matrix.mul_apply, Fin.sum_univ_three] using
          h.symm)
    exact Module.Projective.of_equiv' ({ φ with
      invFun := fun uv ↦ ⟨mkAuslander 0 (uv.2.1.1 1 1) (uv.1.1.1 1 1) (uv.2.1.1 2 1)
        (uv.1.1.1 2 1), (mem_auslanderJ1_iff _).mpr rfl⟩,
      left_inv := fun X ↦ Subtype.ext (by
        have hX00 : X.1.1 0 0 = 0 := (mem_auslanderJ1_iff X.1).mp X.2; have hX := X.1.2
        ext i j; fin_cases i <;> fin_cases j <;>
          simp [φ, mkP1, mkAuslander, hX.1, hX.2.1, hX.2.2.1, hX.2.2.2, hX00]),
      right_inv := fun ⟨u, v⟩ ↦ by
        obtain ⟨hu00, hu10, hu20⟩ := hP1col u; obtain ⟨hv00, hv10, hv20⟩ := hP1col v
        have huM := u.1.2; have hvM := v.1.2
        apply Prod.ext <;> apply Subtype.ext <;> ext i j <;> fin_cases i <;> fin_cases j <;>
          simp [φ, mkP1, mkAuslander, hu00, hu10, hu20, hv00, hv10, hv20, huM.1, huM.2.1,
            huM.2.2.1, huM.2.2.2, hvM.1, hvM.2.1, hvM.2.2.1, hvM.2.2.2] } :
      auslanderJ1 ≃ₗ[AuslanderQ2] P1 × P1).symm
  exact ⟨inferInstance, hsq, hjac, hproj⟩

/-- `AuslanderQ2` is quasi-hereditary, witnessed by the 2-step heredity chain
`⊥ < auslanderJ1 < ⊤`. -/
theorem isQuasiHereditary_auslanderQ2 : IsQuasiHereditary AuslanderQ2 := by
  have hne_bot : auslanderJ1 ≠ ⊥ := fun h ↦ one_ne_zero (congrArg (fun M : AuslanderQ2 ↦ M.1 1 1)
    (Ideal.mem_bot.mp (h ▸ ((mem_auslanderJ1_iff auslanderE1).mpr rfl))))
  have hne_top : auslanderJ1 ≠ ⊤ := fun h ↦ one_ne_zero
    ((mem_auslanderJ1_iff 1).mp (h ▸ Submodule.mem_top))
  exact isQuasiHereditary_of_two_step auslanderJ1 hne_bot hne_top isHeredityIdeal_auslanderJ1
    (RingHom.quotientKerEquivOfSurjective fun q ↦ ⟨mkAuslander q 0 0 0 0, rfl⟩)

/-- The first simple `AuslanderQ2`-module, on which `M : AuslanderQ2` acts by `M 0 0`. -/
abbrev AuslanderSimple0 : Type := RingHomRatMod auslanderProj00

/-- The second simple `AuslanderQ2`-module, on which `M : AuslanderQ2` acts by `M 1 1`. -/
abbrev AuslanderSimple1 : Type := RingHomRatMod auslanderProj11

instance : IsSimpleModule AuslanderQ2 AuslanderSimple0 :=
  isSimpleModule_ringHomRatMod auslanderProj00 fun q ↦ by
    change (algebraMap ℚ (Matrix (Fin 3) (Fin 3) ℚ) q) 0 0 = q
    simp [Algebra.algebraMap_eq_smul_one]

instance : IsSimpleModule AuslanderQ2 AuslanderSimple1 :=
  isSimpleModule_ringHomRatMod auslanderProj11 fun q ↦ by
    change (algebraMap ℚ (Matrix (Fin 3) (Fin 3) ℚ) q) 1 1 = q
    simp [Algebra.algebraMap_eq_smul_one]

theorem isEmpty_auslanderSimple_equiv :
    IsEmpty (AuslanderSimple0 ≃ₗ[AuslanderQ2] AuslanderSimple1) := by
  refine ⟨fun φ ↦ ?_⟩
  have h1 : auslanderE0 • (⟨1⟩ : AuslanderSimple0) = ⟨1⟩ := by
    ext; change (auslanderE0.1 0 0) * 1 = 1; simp [auslanderE0, mkAuslander]
  have h0 : auslanderE0 • φ ⟨1⟩ = 0 := by
    ext; change (auslanderE0.1 1 1) * (φ ⟨1⟩).val = 0; simp [auslanderE0, mkAuslander]
  have heq : φ ⟨1⟩ = 0 := by rw [← h1, map_smul, h0]
  exact one_ne_zero (congrArg RingHomRatMod.val (φ.injective (heq.trans (map_zero φ).symm)))

/-- Every simple left `AuslanderQ2`-module in any universe `v'` is isomorphic to either
`AuslanderSimple0` or `AuslanderSimple1`. -/
theorem auslander_simple_exhaustive (T : Type v') [AddCommGroup T] [Module AuslanderQ2 T]
    [IsSimpleModule AuslanderQ2 T] :
    Nonempty (T ≃ₗ[AuslanderQ2] AuslanderSimple0) ∨
      Nonempty (T ≃ₗ[AuslanderQ2] AuslanderSimple1) := by
  have : Nontrivial T := IsSimpleModule.nontrivial AuslanderQ2 T
  have hrad : Ring.jacobson AuslanderQ2 • (⊤ : Submodule AuslanderQ2 T) = ⊥ :=
    (IsSimpleOrder.eq_bot_or_eq_top _).resolve_right
      (Submodule.FG.jacobson_smul_lt top_ne_bot Module.Finite.fg_top).ne
  have hann : ∀ R ∈ Ring.jacobson AuslanderQ2, ∀ t : T, R • t = 0 := fun R hR t ↦
    (Submodule.mem_bot (R := AuslanderQ2)).mp (hrad ▸ Submodule.smul_mem_smul hR Submodule.mem_top)
  obtain ⟨t, ht⟩ := exists_ne (0 : T)
  have hesum : auslanderE0 + auslanderE1 = 1 := by
    ext i j; fin_cases i <;> fin_cases j <;> simp [auslanderE0, auslanderE1, mkAuslander]
  have hsplit : auslanderE0 • t + auslanderE1 • t = t := by rw [← add_smul, hesum, one_smul]
  have mkIso : ∀ (e : AuslanderQ2) (proj : AuslanderQ2 →+* ℚ)
      [IsSimpleModule AuslanderQ2 (RingHomRatMod proj)]
      (hjac : ∀ M : AuslanderQ2,
        M * e - algebraMap ℚ AuslanderQ2 (proj M) * e ∈ Ring.jacobson AuslanderQ2)
      (hne : e • t ≠ 0), Nonempty (T ≃ₗ[AuslanderQ2] RingHomRatMod proj) := by
    intro e proj _ hjac hne; let v := e • t
    let f : RingHomRatMod proj →ₗ[AuslanderQ2] T :=
      { toFun := fun x ↦ algebraMap ℚ AuslanderQ2 x.val • v,
        map_add' := fun a b ↦ by
          change algebraMap ℚ AuslanderQ2 (a.val + b.val) • v = _; rw [map_add, add_smul],
        map_smul' := fun M x ↦ by
          have hact : M • v = algebraMap ℚ AuslanderQ2 (proj M) • v := by
            have h0' := hann _ (hjac M) t; rwa [sub_smul, mul_smul, mul_smul, sub_eq_zero] at h0'
          change (algebraMap ℚ AuslanderQ2 (proj M * x.val)) • v =
            M • (algebraMap ℚ AuslanderQ2 x.val • v)
          rw [mul_comm (proj M) x.val, map_mul, mul_smul, ← hact, ← mul_smul,
            Algebra.commutes, mul_smul] }
    exact ⟨(LinearEquiv.ofBijective f (f.bijective_of_ne_zero fun h ↦
      hne (by simpa [f] using DFunLike.congr_fun h ⟨1⟩))).symm⟩
  by_cases h0 : auslanderE0 • t = 0
  · right; have h1 : auslanderE1 • t ≠ 0 := fun h1 ↦
      ht (by rw [h0, h1, add_zero] at hsplit; exact hsplit.symm)
    refine mkIso auslanderE1 auslanderProj11 (fun M ↦ ?_) h1
    rw [← ker_auslanderPi_eq_jacobson, RingHom.mem_ker]
    refine Prod.ext (by
      change (M * auslanderE1 - algebraMap ℚ AuslanderQ2 (M.1 1 1) * auslanderE1).1 0 0 = 0
      rw [Subalgebra.coe_sub, Matrix.sub_apply, auslanderQ2_mul_00, auslanderQ2_mul_00]
      simp [auslanderE1, mkAuslander]) (by
      change (M * auslanderE1 - algebraMap ℚ AuslanderQ2 (M.1 1 1) * auslanderE1).1 1 1 = 0
      rw [Subalgebra.coe_sub, Matrix.sub_apply, auslanderQ2_mul_11, auslanderQ2_mul_11]
      simp [auslanderE1, mkAuslander, Algebra.algebraMap_eq_smul_one])
  · left; refine mkIso auslanderE0 auslanderProj00 (fun M ↦ ?_) h0
    rw [← ker_auslanderPi_eq_jacobson, RingHom.mem_ker]
    refine Prod.ext (by
      change (M * auslanderE0 - algebraMap ℚ AuslanderQ2 (M.1 0 0) * auslanderE0).1 0 0 = 0
      rw [Subalgebra.coe_sub, Matrix.sub_apply, auslanderQ2_mul_00, auslanderQ2_mul_00]
      simp [auslanderE0, mkAuslander, Algebra.algebraMap_eq_smul_one]) (by
      change (M * auslanderE0 - algebraMap ℚ AuslanderQ2 (M.1 0 0) * auslanderE0).1 1 1 = 0
      rw [Subalgebra.coe_sub, Matrix.sub_apply, auslanderQ2_mul_11, auslanderQ2_mul_11]
      simp [auslanderE0, mkAuslander])

private def AuslanderExtMod (_φ₀ _φ₁ : AuslanderQ2 →+* ℚ) (_c : AuslanderQ2 → ℚ) : Type := ℚ × ℚ

private instance {φ₀ φ₁ c} : AddCommGroup (AuslanderExtMod φ₀ φ₁ c) :=
  inferInstanceAs (AddCommGroup (ℚ × ℚ))

private lemma nontrivial_ext_auslander_aux {φ₀ φ₁ : AuslanderQ2 →+* ℚ} {c : AuslanderQ2 → ℚ}
    (hc_mul : ∀ M N, c (M * N) = c M * φ₀ N + φ₁ M * c N)
    (hc_add : ∀ M N, c (M + N) = c M + c N) (hc1 : c 1 = 0) (hc0 : c 0 = 0)
    (e : AuslanderQ2) (hce : c e = 1) (hφ0e : φ₀ e = 0) (hφ1e : φ₁ e = 0) :
    Nontrivial (Ext.{v'} (ModuleCat.of AuslanderQ2 (ULift.{v', 0} (RingHomRatMod φ₀)))
      (ModuleCat.of AuslanderQ2 (ULift.{v', 0} (RingHomRatMod φ₁))) 1) := by
  let _ : Module AuslanderQ2 (AuslanderExtMod φ₀ φ₁ c) :=
    { smul := fun M x ↦ (φ₀ M * x.1, c M * x.1 + φ₁ M * x.2)
      one_smul := fun x ↦ Prod.ext (by change φ₀ 1 * x.1 = x.1; simp)
        (by change c 1 * x.1 + φ₁ 1 * x.2 = x.2; simp [hc1])
      mul_smul := fun M N x ↦ Prod.ext
        (by change φ₀ (M * N) * x.1 = φ₀ M * (φ₀ N * x.1); rw [map_mul, mul_assoc])
        (by change c (M * N) * x.1 + φ₁ (M * N) * x.2 =
              c M * (φ₀ N * x.1) + φ₁ M * (c N * x.1 + φ₁ N * x.2)
            rw [hc_mul, map_mul]; ring)
      smul_zero := fun M ↦ Prod.ext (by change φ₀ M * 0 = 0; ring)
        (by change c M * 0 + φ₁ M * 0 = 0; ring)
      smul_add := fun M x y ↦ Prod.ext
        (by change φ₀ M * (x.1 + y.1) = φ₀ M * x.1 + φ₀ M * y.1; ring)
        (by change c M * (x.1 + y.1) + φ₁ M * (x.2 + y.2) =
              (c M * x.1 + φ₁ M * x.2) + (c M * y.1 + φ₁ M * y.2); ring)
      add_smul := fun M N x ↦ Prod.ext
        (by change φ₀ (M + N) * x.1 = φ₀ M * x.1 + φ₀ N * x.1; rw [map_add, add_mul])
        (by change c (M + N) * x.1 + φ₁ (M + N) * x.2 =
              (c M * x.1 + φ₁ M * x.2) + (c N * x.1 + φ₁ N * x.2)
            rw [hc_add, map_add]; ring)
      zero_smul := fun x ↦ Prod.ext (by change φ₀ 0 * x.1 = 0; simp)
        (by change c 0 * x.1 + φ₁ 0 * x.2 = 0; simp [hc0]) }
  let f : RingHomRatMod φ₁ →ₗ[AuslanderQ2] AuslanderExtMod φ₀ φ₁ c :=
    { toFun := fun a ↦ (0, a.val), map_add' := fun _ _ ↦ Prod.ext (zero_add 0).symm rfl,
      map_smul' := fun M a ↦ Prod.ext (by change 0 = φ₀ M * 0; exact (mul_zero _).symm)
        (by change φ₁ M * a.val = c M * 0 + φ₁ M * a.val; simp) }
  let g : AuslanderExtMod φ₀ φ₁ c →ₗ[AuslanderQ2] RingHomRatMod φ₀ :=
    { toFun := fun x ↦ ⟨x.1⟩, map_add' := fun _ _ ↦ rfl, map_smul' := fun _ _ ↦ rfl }
  refine nontrivial_ext_of_non_split_ulift f g (fun _ _ h ↦ RingHomRatMod.ext (congrArg Prod.snd h))
    (fun y ↦ ⟨(y.val, 0), rfl⟩) (le_antisymm (by rintro _ ⟨⟨q⟩, rfl⟩; rfl) fun x hx ↦
      ⟨⟨x.2⟩, Prod.ext (congrArg RingHomRatMod.val hx).symm rfl⟩) fun ⟨σ, hσ⟩ ↦ ?_
  let v : AuslanderExtMod φ₀ φ₁ c := ((1 : ℚ), (0 : ℚ))
  have hact : e • v = f ⟨1⟩ :=
    Prod.ext (by change φ₀ e * 1 = 0; simp [hφ0e]) (by change c e * 1 + φ₁ e * 0 = 1; simp [hce])
  have h1 : (σ (f ⟨1⟩)).val = 1 := congrArg RingHomRatMod.val (LinearMap.congr_fun hσ ⟨1⟩)
  have h2 : (σ (e • v)).val = 0 := by rw [map_smul]; change φ₁ e * (σ v).val = 0; simp [hφ1e]
  rw [← hact, h2] at h1; exact zero_ne_one h1

theorem nontrivial_ext_auslander_0_1_ulift :
    Nontrivial (Ext.{v'} (ModuleCat.of AuslanderQ2 (ULift.{v', 0} AuslanderSimple0))
      (ModuleCat.of AuslanderQ2 (ULift.{v', 0} AuslanderSimple1)) 1) :=
  nontrivial_ext_auslander_aux (φ₀ := auslanderProj00) (φ₁ := auslanderProj11)
    (c := fun M ↦ M.1 1 0) auslanderQ2_mul_10 (fun _ _ ↦ rfl) rfl rfl auslanderE10 rfl rfl rfl

theorem nontrivial_ext_auslander_1_0_ulift :
    Nontrivial (Ext.{v'} (ModuleCat.of AuslanderQ2 (ULift.{v', 0} AuslanderSimple1))
      (ModuleCat.of AuslanderQ2 (ULift.{v', 0} AuslanderSimple0)) 1) :=
  nontrivial_ext_auslander_aux (φ₀ := auslanderProj11) (φ₁ := auslanderProj00)
    (c := fun M ↦ M.1 2 1) auslanderQ2_mul_21 (fun _ _ ↦ rfl) rfl rfl auslanderE21 rfl rfl rfl

/-- `Ext¹_{AuslanderQ2}(AuslanderSimple0, AuslanderSimple1)` is nontrivial. -/
theorem nontrivial_ext_auslander_0_1 :
    Nontrivial (Ext.{0} (ModuleCat.of AuslanderQ2 AuslanderSimple0)
      (ModuleCat.of AuslanderQ2 AuslanderSimple1) 1) :=
  (TauCeti.extAddEquivOfIso
    (ULift.moduleEquiv : ULift.{0, 0} AuslanderSimple0 ≃ₗ[AuslanderQ2] AuslanderSimple0).toModuleIso
    (ULift.moduleEquiv : ULift.{0, 0} AuslanderSimple1 ≃ₗ[AuslanderQ2] AuslanderSimple1).toModuleIso
    1).nontrivial_congr.mp nontrivial_ext_auslander_0_1_ulift.{0}

/-- `Ext¹_{AuslanderQ2}(AuslanderSimple1, AuslanderSimple0)` is nontrivial. -/
theorem nontrivial_ext_auslander_1_0 :
    Nontrivial (Ext.{0} (ModuleCat.of AuslanderQ2 AuslanderSimple1)
      (ModuleCat.of AuslanderQ2 AuslanderSimple0) 1) :=
  (TauCeti.extAddEquivOfIso
    (ULift.moduleEquiv : ULift.{0, 0} AuslanderSimple1 ≃ₗ[AuslanderQ2] AuslanderSimple1).toModuleIso
    (ULift.moduleEquiv : ULift.{0, 0} AuslanderSimple0 ≃ₗ[AuslanderQ2] AuslanderSimple0).toModuleIso
    1).nontrivial_congr.mp nontrivial_ext_auslander_1_0_ulift.{0}

/-- No preorder on `Fin 2` (and in particular no linear order) satisfies HS4 for the complete
irredundant family `(AuslanderSimple0, AuslanderSimple1)` of simple `AuslanderQ2`-modules. -/
theorem no_preorder_homologicalSystem_auslanderQ2 :
    let S : Fin 2 → Type := fun i ↦
      RingHomRatMod (match i.val with | 0 => auslanderProj00 | _ => auslanderProj11)
    ¬ ∃ _ : Preorder (Fin 2), ∀ i j : Fin 2,
      Nontrivial (Ext.{0} (ModuleCat.of AuslanderQ2 (S i))
        (ModuleCat.of AuslanderQ2 (S j)) 1) → i ≤ j ∧ ¬ (j ≤ i) := by
  dsimp only; rintro ⟨_, hHS4⟩
  exact (hHS4 0 1 nontrivial_ext_auslander_0_1).2 (hHS4 1 0 nontrivial_ext_auslander_1_0).1

/-- No `HomologicalSystem` over `AuslanderQ2` (for any preordered index set `(Ω, ≤)` and any
module universe `v'`) can contain representatives of both `AuslanderSimple0` and
`AuslanderSimple1`. -/
theorem no_homologicalSystem_simples_auslanderQ2 {Ω : Type w} [Preorder Ω]
    (H : HomologicalSystem.{0, v', w} AuslanderQ2 Ω)
    (h0 : ∃ ω₀ : Ω, Nonempty (H.Δ ω₀ ≃ₗ[AuslanderQ2] AuslanderSimple0))
    (h1 : ∃ ω₁ : Ω, Nonempty (H.Δ ω₁ ≃ₗ[AuslanderQ2] AuslanderSimple1)) : False := by
  obtain ⟨ω₀, ⟨φ₀⟩⟩ := h0; obtain ⟨ω₁, ⟨φ₁⟩⟩ := h1
  let e0 : ULift.{v', 0} AuslanderSimple0 ≃ₗ[AuslanderQ2] AuslanderSimple0 := ULift.moduleEquiv
  let e1 : ULift.{v', 0} AuslanderSimple1 ≃ₗ[AuslanderQ2] AuslanderSimple1 := ULift.moduleEquiv
  let ψ₀ : H.Δ ω₀ ≃ₗ[AuslanderQ2] ULift.{v', 0} AuslanderSimple0 := φ₀.trans e0.symm
  let ψ₁ : H.Δ ω₁ ≃ₗ[AuslanderQ2] ULift.{v', 0} AuslanderSimple1 := φ₁.trans e1.symm
  exact (H.ext_nonzero_lt
      ((TauCeti.extAddEquivOfIso ψ₀.symm.toModuleIso ψ₁.symm.toModuleIso 1).nontrivial_congr.mp
        nontrivial_ext_auslander_0_1_ulift.{v'})).2
    (H.ext_nonzero_lt
      ((TauCeti.extAddEquivOfIso ψ₁.symm.toModuleIso ψ₀.symm.toModuleIso 1).nontrivial_congr.mp
        nontrivial_ext_auslander_1_0_ulift.{v'})).1

/-- In particular, no `HomologicalSystem` over `AuslanderQ2` has a family `H.Δ` exhausting all
simple left `AuslanderQ2`-modules. -/
theorem no_homologicalSystem_complete_simples_auslanderQ2 {Ω : Type w} [Preorder Ω]
    (H : HomologicalSystem.{0, v', w} AuslanderQ2 Ω)
    (hcomp : ∀ (T : Type v') [AddCommGroup T] [Module AuslanderQ2 T],
      IsSimpleModule AuslanderQ2 T → ∃ ω, Nonempty (T ≃ₗ[AuslanderQ2] H.Δ ω)) : False := by
  let e0 : ULift.{v', 0} AuslanderSimple0 ≃ₗ[AuslanderQ2] AuslanderSimple0 := ULift.moduleEquiv
  let e1 : ULift.{v', 0} AuslanderSimple1 ≃ₗ[AuslanderQ2] AuslanderSimple1 := ULift.moduleEquiv
  obtain ⟨ω₀, ⟨φ₀⟩⟩ := hcomp (ULift.{v', 0} AuslanderSimple0) (IsSimpleModule.congr e0)
  obtain ⟨ω₁, ⟨φ₁⟩⟩ := hcomp (ULift.{v', 0} AuslanderSimple1) (IsSimpleModule.congr e1)
  exact no_homologicalSystem_simples_auslanderQ2 H
    ⟨ω₀, ⟨φ₀.symm.trans e0⟩⟩ ⟨ω₁, ⟨φ₁.symm.trans e1⟩⟩

/-! #### 2b. Positive quasi-hereditary witness `UpperTriangular2` -/

/-- Upper-triangular `2 × 2` matrices over `ℚ`, a 3-dimensional quasi-hereditary algebra whose
simple modules admit a linear order forming a `HomologicalSystem`. -/
@[expose]
def UpperTriangular2 : Subalgebra ℚ (Matrix (Fin 2) (Fin 2) ℚ) where
  carrier := {M | M 1 0 = 0}
  mul_mem' {M N} hM hN := by
    rw [Set.mem_ofPred_eq] at hM hN ⊢; simp [Matrix.mul_apply, Fin.sum_univ_two, hM, hN]
  one_mem' := by simp
  add_mem' {M N} hM hN := by rw [Set.mem_ofPred_eq] at hM hN ⊢; simp [hM, hN]
  zero_mem' := by simp
  algebraMap_mem' q := by simp [Algebra.algebraMap_eq_smul_one]

instance : IsArtinianRing UpperTriangular2 := Subalgebra.isArtinianRing UpperTriangular2

private def mkUT (a b d : ℚ) : UpperTriangular2 := ⟨!![a, b; 0, d], rfl⟩

private lemma ut_mul_00 (M N : UpperTriangular2) : (M * N).1 0 0 = M.1 0 0 * N.1 0 0 := by
  have hN : N.1 1 0 = 0 := N.2
  change (M.1 * N.1) 0 0 = _; simp [Matrix.mul_apply, Fin.sum_univ_two, hN]

private lemma ut_mul_11 (M N : UpperTriangular2) : (M * N).1 1 1 = M.1 1 1 * N.1 1 1 := by
  have hM : M.1 1 0 = 0 := M.2
  change (M.1 * N.1) 1 1 = _; simp [Matrix.mul_apply, Fin.sum_univ_two, hM]

/-- Coordinate projection `M ↦ M 0 0` from `UpperTriangular2` to `ℚ`. -/
def utProj00 : UpperTriangular2 →+* ℚ where
  toFun M := M.1 0 0; map_one' := rfl; map_mul' := ut_mul_00; map_zero' := rfl
  map_add' _ _ := rfl

/-- Coordinate projection `M ↦ M 1 1` from `UpperTriangular2` to `ℚ`. -/
def utProj11 : UpperTriangular2 →+* ℚ where
  toFun M := M.1 1 1; map_one' := rfl; map_mul' := ut_mul_11; map_zero' := rfl
  map_add' _ _ := rfl

private def utE0 : UpperTriangular2 := mkUT 1 0 0
private def utE1 : UpperTriangular2 := mkUT 0 0 1

private lemma utE0_idem : IsIdempotentElem utE0 := by
  ext i j; change (utE0.1 * utE0.1) i j = utE0.1 i j
  fin_cases i <;> fin_cases j <;> simp [utE0, mkUT, Matrix.mul_apply, Fin.sum_univ_two]

private lemma utE1_idem : IsIdempotentElem utE1 := by
  ext i j; change (utE1.1 * utE1.1) i j = utE1.1 i j
  fin_cases i <;> fin_cases j <;> simp [utE1, mkUT, Matrix.mul_apply, Fin.sum_univ_two]

private def utJ1 : Ideal UpperTriangular2 := RingHom.ker utProj00
private instance : utJ1.IsTwoSided := inferInstanceAs (RingHom.ker utProj00).IsTwoSided

/-- `UpperTriangular2` is quasi-hereditary via the 2-step chain `⊥ < utJ1 < ⊤`. -/
theorem isQuasiHereditary_upperTriangular2 : IsQuasiHereditary UpperTriangular2 := by
  have hpi : RingHom.ker (utProj00.prod utProj11) = Ring.jacobson UpperTriangular2 := by
    refine le_antisymm ?_ ?_
    · intro X hX; rw [← Ideal.jacobson_bot, Ideal.mem_jacobson_iff]; intro Y; let Z := Y * X
      have hX00 : X.1 0 0 = 0 := (congrArg Prod.fst hX :)
      have hX11 : X.1 1 1 = 0 := (congrArg Prod.snd hX :)
      have hZ00 : Z.1 0 0 = 0 := by rw [ut_mul_00, hX00, mul_zero]
      have hZ11 : Z.1 1 1 = 0 := by rw [ut_mul_11, hX11, mul_zero]
      have hZ2 : Z * Z = 0 := by
        ext i j; change (Z.1 * Z.1) i j = 0; have hZ : Z.1 1 0 = 0 := Z.2
        fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, Fin.sum_univ_two, hZ, hZ00, hZ11]
      refine ⟨1 - Z, Ideal.mem_bot.mpr ?_⟩
      calc (1 - Z) * Y * X + (1 - Z) - 1 = (1 - Z) * Z + (1 - Z) - 1 := by rw [mul_assoc]
        _ = -(Z * Z) := by noncomm_ring
        _ = 0 := by rw [hZ2, neg_zero]
    · have : RingHomSurjective (utProj00.prod utProj11) := ⟨fun ⟨a, b⟩ ↦ ⟨mkUT a 0 b, rfl⟩⟩
      have hprod : Ring.jacobson (ℚ × ℚ) = ⊥ :=
        IsArtinianRing.isSemisimpleRing_iff_jacobson.mp inferInstance
      rw [RingHom.ker_eq_comap_bot, ← hprod]; exact Ring.le_comap_jacobson (utProj00.prod utProj11)
  have hutJ1_her : IsHeredityIdeal UpperTriangular2 utJ1 := by
    have hsq : utJ1 ^ 2 = utJ1 := by
      rw [ideal_sq_eq_mul]; refine le_antisymm Ideal.mul_le_left fun X hX ↦ ?_
      have hX10 : X.1 1 0 = 0 := X.2; have hX00 : X.1 0 0 = 0 := hX
      have hXeq : X = X * utE1 := by
        ext i j; change X.1 i j = (X.1 * utE1.1) i j
        fin_cases i <;> fin_cases j <;>
          simp [utE1, mkUT, Matrix.mul_apply, Fin.sum_univ_two, Fin.isValue, hX10, hX00]
      exact hXeq ▸ Ideal.mul_mem_mul hX (rfl : utE1 ∈ utJ1)
    have hjac : utJ1 * Ring.jacobson UpperTriangular2 * utJ1 = ⊥ := by
      rw [mul_jacobson_mul_eq_bot_iff]; intro X hX R hR Y _
      have hRker := hpi ▸ hR; have hX10 : X.1 1 0 = 0 := X.2
      have hR10 : R.1 1 0 = 0 := R.2; have hY10 : Y.1 1 0 = 0 := Y.2
      have hX00 : X.1 0 0 = 0 := hX; have hR11 : R.1 1 1 = 0 := (congrArg Prod.snd hRker :)
      ext i j; change ((X.1 * R.1) * Y.1) i j = 0; fin_cases i <;> fin_cases j <;>
        simp [Matrix.mul_apply, Fin.sum_univ_two, Fin.isValue, hX10, hR10, hY10, hX00, hR11]
    have hproj : Module.Projective UpperTriangular2 utJ1 := by
      have heq : utJ1 = Ideal.span {utE1} := by
        ext X; rw [TauCeti.mem_span_singleton_iff_mul_eq_self utE1_idem]
        refine ⟨fun hX00 ↦ ?_, fun h ↦ ?_⟩
        · have hX10 : X.1 1 0 = 0 := X.2; have h00 : X.1 0 0 = 0 := hX00
          ext i j; change (X.1 * utE1.1) i j = X.1 i j
          fin_cases i <;> fin_cases j <;>
            simp [utE1, mkUT, Matrix.mul_apply, Fin.sum_univ_two, Fin.isValue, hX10, h00]
        · have h0 := congrArg (fun M : UpperTriangular2 ↦ M.1 0 0) h
          change (X.1 * utE1.1) 0 0 = X.1 0 0 at h0
          exact (by simpa [utE1, mkUT, Matrix.mul_apply, Fin.sum_univ_two] using h0.symm :
            X.1 0 0 = 0)
      exact heq ▸ utE1_idem.projective_span_singleton
    exact ⟨inferInstance, hsq, hjac, hproj⟩
  have hne_bot : utJ1 ≠ ⊥ := fun h ↦ one_ne_zero (congrArg (fun M : UpperTriangular2 ↦ M.1 1 1)
    (Ideal.mem_bot.mp (h ▸ (show utE1 ∈ utJ1 from rfl))))
  have hne_top : utJ1 ≠ ⊤ := fun h ↦ one_ne_zero
    (show (1 : UpperTriangular2) ∈ utJ1 from h ▸ Submodule.mem_top)
  exact isQuasiHereditary_of_two_step utJ1 hne_bot hne_top hutJ1_her
    (RingHom.quotientKerEquivOfSurjective fun q ↦ ⟨mkUT q 0 0, rfl⟩)

/-- First simple `UpperTriangular2`-module (`M ↦ M 0 0`). -/
abbrev UTSimple0 : Type := RingHomRatMod utProj00

/-- Second simple `UpperTriangular2`-module (`M ↦ M 1 1`). -/
abbrev UTSimple1 : Type := RingHomRatMod utProj11

instance : IsSimpleModule UpperTriangular2 UTSimple0 :=
  isSimpleModule_ringHomRatMod utProj00 fun q ↦ by
    change (algebraMap ℚ (Matrix (Fin 2) (Fin 2) ℚ) q) 0 0 = q
    simp [Algebra.algebraMap_eq_smul_one]

instance : IsSimpleModule UpperTriangular2 UTSimple1 :=
  isSimpleModule_ringHomRatMod utProj11 fun q ↦ by
    change (algebraMap ℚ (Matrix (Fin 2) (Fin 2) ℚ) q) 1 1 = q
    simp [Algebra.algebraMap_eq_smul_one]

theorem isEmpty_utSimple_equiv : IsEmpty (UTSimple0 ≃ₗ[UpperTriangular2] UTSimple1) := by
  refine ⟨fun φ ↦ ?_⟩
  have h1 : utE0 • (⟨1⟩ : UTSimple0) = ⟨1⟩ := by
    ext; change (utE0.1 0 0) * 1 = 1; simp [utE0, mkUT]
  have h0 : utE0 • φ ⟨1⟩ = 0 := by
    ext; change (utE0.1 1 1) * (φ ⟨1⟩).val = 0; simp [utE0, mkUT]
  exact one_ne_zero (congrArg RingHomRatMod.val
    (φ.injective ((by rw [← h1, map_smul, h0] : φ ⟨1⟩ = 0).trans (map_zero φ).symm)))

private lemma utSimple0_projective : Module.Projective UpperTriangular2 UTSimple0 := by
  let P0 := (Ideal.span {utE0} : Ideal UpperTriangular2)
  have : Module.Projective UpperTriangular2 P0 := utE0_idem.projective_span_singleton
  exact Module.Projective.of_equiv' ({
    toFun := fun X ↦ ⟨X.1.1 0 0⟩,
    invFun := fun ⟨q⟩ ↦ ⟨mkUT q 0 0, by
      rw [TauCeti.mem_span_singleton_iff_mul_eq_self utE0_idem]; ext i j
      change ((mkUT q 0 0).1 * utE0.1) i j = (mkUT q 0 0).1 i j
      fin_cases i <;> fin_cases j <;> simp [utE0, mkUT, Matrix.mul_apply, Fin.sum_univ_two]⟩,
    left_inv := fun X ↦ Subtype.ext (by
      have h := (TauCeti.mem_span_singleton_iff_mul_eq_self utE0_idem).mp X.2; ext i j
      have hE : (X.1.1 * utE0.1) i j = X.1.1 i j := congrArg (fun M : UpperTriangular2 ↦ M.1 i j) h
      fin_cases i <;> fin_cases j <;>
        first | rfl | exact X.1.2.symm |
          simpa [utE0, mkUT, Matrix.mul_apply, Fin.sum_univ_two] using hE),
    right_inv := fun _ ↦ rfl, map_add' := fun _ _ ↦ rfl,
    map_smul' := fun M X ↦ RingHomRatMod.ext (ut_mul_00 M X.1) } :
    P0 ≃ₗ[UpperTriangular2] UTSimple0)

private lemma ext_subsingleton_utSimple1_utSimple1 :
    Subsingleton (Ext.{0} (ModuleCat.of UpperTriangular2 UTSimple1)
      (ModuleCat.of UpperTriangular2 UTSimple1) 1) := by
  let P1 := (Ideal.span {utE1} : Ideal UpperTriangular2)
  have : Module.Projective UpperTriangular2 P1 := utE1_idem.projective_span_singleton
  have : CategoryTheory.Projective (ModuleCat.of UpperTriangular2 P1) :=
    ModuleCat.projective_of_categoryTheory_projective _
  have hmem : ∀ q : ℚ, mkUT 0 q 0 ∈ P1 := fun q ↦ by
    rw [TauCeti.mem_span_singleton_iff_mul_eq_self utE1_idem]; ext i j
    change ((mkUT 0 q 0).1 * utE1.1) i j = (mkUT 0 q 0).1 i j
    fin_cases i <;> fin_cases j <;> simp [utE1, mkUT, Matrix.mul_apply, Fin.sum_univ_two]
  let f : ModuleCat.of UpperTriangular2 UTSimple0 ⟶ ModuleCat.of UpperTriangular2 P1 :=
    ModuleCat.ofHom
      { toFun := fun x ↦ ⟨mkUT 0 x.val 0, hmem x.val⟩,
        map_add' := fun a b ↦ Subtype.ext (Subtype.ext (by
          change (mkUT 0 (a.val + b.val) 0).1 = (mkUT 0 a.val 0).1 + (mkUT 0 b.val 0).1
          ext i j; fin_cases i <;> fin_cases j <;> simp [mkUT])),
        map_smul' := fun M x ↦ Subtype.ext (by
          have hM10 : M.1 1 0 = 0 := M.2
          ext i j; change (mkUT 0 (M.1 0 0 * x.val) 0).1 i j = (M.1 * (mkUT 0 x.val 0).1) i j
          fin_cases i <;> fin_cases j <;>
            simp [mkUT, Matrix.mul_apply, Fin.sum_univ_two, Fin.isValue, hM10]) }
  let g : ModuleCat.of UpperTriangular2 P1 ⟶ ModuleCat.of UpperTriangular2 UTSimple1 :=
    ModuleCat.ofHom
      { toFun := fun X ↦ ⟨X.1.1 1 1⟩, map_add' := fun _ _ ↦ rfl,
        map_smul' := fun M X ↦ RingHomRatMod.ext (ut_mul_11 M X.1) }
  let C := ShortComplex.mk f g (ModuleCat.hom_ext <| LinearMap.ext fun _ ↦ RingHomRatMod.ext rfl)
  have hf_eq : ∀ (q : ℚ) (X : P1), (mkUT 0 q 0).1 = X.1.1 → C.f ⟨q⟩ = X := fun _ _ h ↦
    Subtype.ext (Subtype.ext h)
  have hC : C.ShortExact := by
    refine ModuleCat.shortComplex_shortExact C ?_ ?_ ?_
    · intro X
      have h00 : X.1.1 0 0 = 0 := by
        have := congrArg (fun M : UpperTriangular2 ↦ M.1 0 0)
          ((TauCeti.mem_span_singleton_iff_mul_eq_self utE1_idem).mp X.2)
        change (X.1.1 * utE1.1) 0 0 = X.1.1 0 0 at this
        simpa [utE1, mkUT, Matrix.mul_apply, Fin.sum_univ_two] using this.symm
      refine ⟨fun hX11 ↦ ⟨⟨X.1.1 0 1⟩, hf_eq _ X ?_⟩, fun h ↦ ?_⟩
      · change (⟨X.1.1 1 1⟩ : UTSimple1) = 0 at hX11
        have h11 : X.1.1 1 1 = 0 := congrArg RingHomRatMod.val hX11
        ext i j; fin_cases i <;> fin_cases j <;>
          first | rfl | exact h00.symm | exact X.1.2.symm | exact h11.symm
      · obtain ⟨_, ha⟩ := h; rw [← ha]; rfl
    · intro _ _ hab; exact RingHomRatMod.ext (congrArg (fun X : P1 ↦ X.1.1 0 1) hab)
    · intro y; refine ⟨⟨mkUT 0 0 y.val, ?_⟩, rfl⟩
      rw [TauCeti.mem_span_singleton_iff_mul_eq_self utE1_idem]; ext i j
      change ((mkUT 0 0 y.val).1 * utE1.1) i j = (mkUT 0 0 y.val).1 i j
      fin_cases i <;> fin_cases j <;> simp [utE1, mkUT, Matrix.mul_apply, Fin.sum_univ_two]
  refine subsingleton_of_forall_eq 0 fun e ↦ ?_
  obtain ⟨x₀, hx₀⟩ := Ext.contravariant_sequence_exact₃ hC
    (ModuleCat.of UpperTriangular2 UTSimple1) e (Ext.eq_zero_of_projective _) (add_zero 1)
  have : Subsingleton (UTSimple0 →ₗ[UpperTriangular2] UTSimple1) :=
    TauCeti.subsingleton_linearMap_of_isEmpty_linearEquiv isEmpty_utSimple_equiv
  have hx0 : x₀ = 0 := Ext.addEquiv₀.injective
    (by rw [map_zero]; exact ModuleCat.hom_ext (Subsingleton.elim _ _))
  rw [← hx₀, hx0, Ext.comp_zero]

/-- Positive quasi-hereditary witness: on `UpperTriangular2`, the irredundant simple modules
`(UTSimple0, UTSimple1)` form a `HomologicalSystem` under the linear order `1 ≤ 0`. -/
noncomputable def utSimplesHomologicalSystem :
    @HomologicalSystem.{0, 0, 0} UpperTriangular2 _ _ (OrderDual (Fin 2)) inferInstance :=
  let proj : OrderDual (Fin 2) → (UpperTriangular2 →+* ℚ) := fun i ↦
    match (OrderDual.ofDual i).val with | 0 => utProj00 | _ => utProj11
  let S : OrderDual (Fin 2) → Type := fun i ↦ RingHomRatMod (proj i)
  have hsimp : ∀ i, IsSimpleModule UpperTriangular2 (S i) := fun i ↦ by
    fin_cases i <;> [exact inferInstanceAs (IsSimpleModule UpperTriangular2 UTSimple0);
      exact inferInstanceAs (IsSimpleModule UpperTriangular2 UTSimple1)]
  have hfp : ∀ i, Module.FinitePresentation UpperTriangular2 (S i) := fun i ↦
    Module.finitePresentation_of_finite UpperTriangular2 (S i)
  have hnoniso : ∀ {i j : OrderDual (Fin 2)}, i ≠ j → IsEmpty (S i ≃ₗ[UpperTriangular2] S j) := by
    intro i j hij; fin_cases i <;> fin_cases j <;>
      first | exact absurd rfl hij | exact isEmpty_utSimple_equiv |
        exact ⟨fun φ ↦ isEmpty_utSimple_equiv.false φ.symm⟩
  @simplesHomologicalSystem UpperTriangular2 _ _ (OrderDual (Fin 2)) inferInstance S _ _ hfp
    hsimp hnoniso fun {i j} hext ↦ by
    have : Module.Projective UpperTriangular2 UTSimple0 := utSimple0_projective
    have : CategoryTheory.Projective (ModuleCat.of UpperTriangular2 UTSimple0) :=
      ModuleCat.projective_of_categoryTheory_projective _
    fin_cases i <;> fin_cases j
    · change Nontrivial (Ext.{0} (ModuleCat.of UpperTriangular2 UTSimple0)
        (ModuleCat.of UpperTriangular2 UTSimple0) 1) at hext
      exact False.elim (not_nontrivial_iff_subsingleton.mpr
        (Ext.subsingleton_of_projective _ _ 0) hext)
    · change Nontrivial (Ext.{0} (ModuleCat.of UpperTriangular2 UTSimple0)
        (ModuleCat.of UpperTriangular2 UTSimple1) 1) at hext
      exact False.elim (not_nontrivial_iff_subsingleton.mpr
        (Ext.subsingleton_of_projective _ _ 0) hext)
    · constructor <;> decide
    · change Nontrivial (Ext.{0} (ModuleCat.of UpperTriangular2 UTSimple1)
        (ModuleCat.of UpperTriangular2 UTSimple1) 1) at hext
      exact False.elim (not_nontrivial_iff_subsingleton.mpr
        ext_subsingleton_utSimple1_utSimple1 hext)

end QuasiHereditary

end Papers.arxiv_2401_10069
