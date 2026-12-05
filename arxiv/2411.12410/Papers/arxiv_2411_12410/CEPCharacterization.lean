module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Nasief Khlaif, Mohammad Saleh, "Further
   Notes on Tightness", arXiv:2411.12410, https://arxiv.org/abs/2411.12410. Original paper
   copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.RingTheory.Artinian.CEPRing
public import Papers.arxiv_2411_12410.CEPRings

import PaperLib.RingTheory.Artinian.CEPRingArtinian
import PaperLib.RingTheory.QuasiFrobenius.Nakayama
import PaperLib.RingTheory.SimpleModule.Socle
import Mathlib.LinearAlgebra.DFinsupp
import Mathlib.RingTheory.Artinian.Module
import Mathlib.RingTheory.FiniteLength
import Mathlib.RingTheory.HopkinsLevitzki
import TauCeti.Algebra.Module.ProjectiveCover.Basic
import TauCeti.RingTheory.Idempotents.Primitive.Decomposition
import TauCeti.RingTheory.Idempotents.Simple.Basic
import TauCeti.RingTheory.Jacobson.Semiprimary

/-!
# Characterization of CEP Rings via Quasi Tight and Minimally Tight Modules

Formalizes Theorem 4.12 (Section 4.1) and Lemmas 4.20–4.21 and Theorem 4.22 (Section 4.2) from
Nasief Khlaif and Mohammad Saleh, *Further Notes on Tightness* (`arXiv:2411.12410`), in both
left-module form (`[Module R M]`, `Ring.IsLeftCEPRing`) and right-module form (`[Module Rᵐᵒᵖ M]`,
`Ring.IsRightCEPRing`).

## Main declarations

* Theorem 4.12 (`thm_4_12_left`, `thm_4_12_right`, and the direct backward proofs
  `thm_4_12_left_mpr`, `thm_4_12_right_mpr`): a ring `R` is left (resp. right) CEP iff `R` is
  left (resp. right) Artinian and every indecomposable projective left (resp. right) `R`-module is
  uniform and quasi `R`-tight. Both directions hold under standard Lean axioms, with the forward
  directions using the `Ring.isArtinianRing_of_isLeftCEPRing` pillar.
* Lemma 4.20 (`lem_4_20_equiv_of_relNonzeroMinimallyTight`, `lem_4_20_right`, plus literal
  counterparts `lem_4_20_literal`, `lem_4_20_literal_right`): finitely generated modules over an
  Artinian ring that are mutually (nonzero-)minimally tight with isomorphic socles are isomorphic.
* Lemma 4.21 (`lem_4_21_1`, `lem_4_21_2`, `lem_4_21_3`, `lem_4_21`, `*_right`, and literal
  `lem_4_21_literal`, `lem_4_21_literal_right`): socle and projective classification over Artinian
  rings whose indecomposable projectives are uniform and minimally `R`-tight.
* Theorem 4.22 (`thm_4_22_left`, `thm_4_22_right`, and the direct backward proofs
  `thm_4_22_left_mpr`, `thm_4_22_right_mpr`): sharp characterization of left and right CEP rings
  via Artinianity and uniform nonzero-minimally `R`-tight indecomposable projectives (repairing the
  literal `K = ⊤` degeneracy witness in `MinimalCounterexamples.lean`).

## Source correspondence

* `paper.tex` (`arXiv:2411.12410`):
  * Section 4.1, Theorem 4.12 (lines 324–335).
  * Section 4.2, Lemma 4.20 (lines 393–395), Lemma 4.21 (lines 397–404),
    Theorem 4.22 (lines 406–413).
-/

public section

namespace Papers.arxiv_2411_12410

universe u v w

/-! ### Internal Structural, Socle, and Projective-Top Helpers -/

private lemma isIndecomposableModule_of_isUniform {R : Type u} {M : Type v} [Ring R]
    [AddCommGroup M] [Module R M] (hM : Module.IsUniform R M) :
    TauCeti.IsIndecomposableModule R M := by
  rw [TauCeti.isIndecomposableModule_iff_nontrivial_and_forall_isCompl]
  refine ⟨hM.nontrivial, fun A B hAB ↦ ?_⟩
  by_contra! h
  exact (Module.isUniform_iff_not_disjoint.mp hM).2 h.1 h.2 hAB.disjoint

private lemma isUniform_of_isSimpleModule {R : Type u} {S : Type v} [Ring R]
    [AddCommGroup S] [Module R S] [IsSimpleModule R S] : Module.IsUniform R S := by
  rw [Module.isUniform_iff_inf_ne_bot]
  refine ⟨IsSimpleModule.nontrivial R S, fun A B hA hB ↦ ?_⟩
  rcases eq_bot_or_eq_top A with rfl | rfl <;> rcases eq_bot_or_eq_top B with rfl | rfl <;>
    simp_all [top_ne_bot]

private lemma isUniform_of_linearEquiv {R : Type u} {M : Type v} {N : Type w} [Ring R]
    [AddCommGroup M] [Module R M] [AddCommGroup N] [Module R N]
    (e : M ≃ₗ[R] N) (hM : Module.IsUniform R M) : Module.IsUniform R N :=
  (isUniform_iff_of_isEssentialEmbedding (isEssentialEmbedding_of_linearEquiv e)).mp hM

private lemma socle_map_eq_of_isEssentialEmbedding {R : Type u} {A : Type v} {B : Type w}
    [Ring R] [AddCommGroup A] [Module R A] [AddCommGroup B] [Module R B]
    {f : A →ₗ[R] B} (hf : IsEssentialEmbedding f) :
    (TauCeti.socle R A).map f = TauCeti.socle R B := by
  refine le_antisymm (TauCeti.map_socle_le f) (TauCeti.socle_le fun S hS ↦ ?_)
  have hS_atom : IsAtom S := isSimpleModule_iff_isAtom.mp hS
  have hinf : S ⊓ LinearMap.range f ≠ ⊥ := fun h0 ↦
    hS_atom.1 ((TauCeti.isEssential_iff.mp hf.isEssential_range) S (by rwa [inf_comm]))
  have hS_le : S ≤ LinearMap.range f :=
    inf_eq_left.mp ((hS_atom.le_iff.mp inf_le_left).resolve_left hinf)
  let g : S.comap f →ₗ[R] S := (f.domRestrict (S.comap f)).codRestrict S fun x ↦ x.2
  have hg_bij : Function.Bijective g :=
    ⟨fun a b hab ↦ Subtype.ext (hf.injective (congrArg (fun z : S ↦ (z : B)) hab)),
      fun ⟨y, hy⟩ ↦ by obtain ⟨x, rfl⟩ := hS_le hy; exact ⟨⟨x, hy⟩, rfl⟩⟩
  have : IsSimpleModule R (S.comap f) := IsSimpleModule.congr (LinearEquiv.ofBijective g hg_bij)
  have hle : S.comap f ≤ TauCeti.socle R A := TauCeti.le_socle ‹_›
  intro y hy
  obtain ⟨x, rfl⟩ := hS_le hy
  exact ⟨x, hle hy, rfl⟩

private noncomputable def socleEquivOfIsEssentialEmbedding {R : Type u} {A : Type v} {B : Type w}
    [Ring R] [AddCommGroup A] [Module R A] [AddCommGroup B] [Module R B]
    {f : A →ₗ[R] B} (hf : IsEssentialEmbedding f) :
    TauCeti.socle R A ≃ₗ[R] TauCeti.socle R B :=
  ((TauCeti.socle R A).equivMapOfInjective f hf.injective).trans
    (LinearEquiv.ofEq _ _ (socle_map_eq_of_isEssentialEmbedding hf))

private lemma exists_linearEquiv_envelopes_of_socle_equiv {R : Type u} {M : Type v} {N : Type w}
    {EM : Type (max u v)} {EN : Type (max u w)} [Ring R] [AddCommGroup M] [Module R M]
    [IsArtinian R M] [AddCommGroup N] [Module R N] [IsArtinian R N] [AddCommGroup EM] [Module R EM]
    [AddCommGroup EN] [Module R EN] {εM : M →ₗ[R] EM} {εN : N →ₗ[R] EN}
    (hεM : TauCeti.IsInjectiveEnvelope εM) (hεN : TauCeti.IsInjectiveEnvelope εN)
    (esoc : TauCeti.socle R M ≃ₗ[R] TauCeti.socle R N) : Nonempty (EM ≃ₗ[R] EN) := by
  have : Small.{max u v} R := ⟨ULift.{v} R, ⟨Equiv.ulift.symm⟩⟩
  have : Small.{max u w} R := ⟨ULift.{w} R, ⟨Equiv.ulift.symm⟩⟩
  have hM_soc : TauCeti.IsInjectiveEnvelope (εM ∘ₗ (TauCeti.socle R M).subtype) :=
    hεM.comp Subtype.val_injective
      (by rw [Submodule.range_subtype]; exact TauCeti.isEssential_socle R M)
  have hN_soc0 : TauCeti.IsInjectiveEnvelope (εN ∘ₗ (TauCeti.socle R N).subtype) :=
    hεN.comp Subtype.val_injective
      (by rw [Submodule.range_subtype]; exact TauCeti.isEssential_socle R N)
  have hN_soc :
      TauCeti.IsInjectiveEnvelope ((εN ∘ₗ (TauCeti.socle R N).subtype) ∘ₗ esoc.toLinearMap) :=
    hN_soc0.comp esoc.injective (by rw [LinearEquiv.range]; exact TauCeti.isEssential_top)
  obtain ⟨eE, _⟩ := hM_soc.exists_linearEquiv hN_soc
  exact ⟨eE⟩

private def piFinConsEquiv {R : Type u} [Ring R] {k : ℕ} (M : Fin (k + 1) → Type v)
    [∀ i, AddCommGroup (M i)] [∀ i, Module R (M i)] :
    (M 0 × ∀ i : Fin k, M i.succ) ≃ₗ[R] (∀ i : Fin (k + 1), M i) where
  toFun p := Fin.cons p.1 p.2
  invFun v := (v 0, fun i ↦ v i.succ)
  left_inv _ := by ext <;> simp
  right_inv _ := by ext i; refine Fin.cases ?_ ?_ i <;> simp
  map_add' _ _ := by ext i; refine Fin.cases ?_ ?_ i <;> simp
  map_smul' _ _ := by ext i; refine Fin.cases ?_ ?_ i <;> simp

private lemma isRelQuasiTight_pi_fin {R : Type u} {N : Type w} [Ring R]
    [AddCommGroup N] [Module R N] :
    ∀ (n : ℕ) (M : Fin n → Type v) [∀ i, AddCommGroup (M i)] [∀ i, Module R (M i)],
      (∀ i, IsRelQuasiTight R (M i) N) → IsRelQuasiTight R (∀ i : Fin n, M i) N
  | 0, M, _, _, _ => by
    rw [isRelQuasiTight_def]; intro E _ _ ε hε K ⟨f, hf⟩
    have : Subsingleton (∀ i : Fin 0, M i) := inferInstance
    have hbot : LinearMap.range ε = ⊥ := by
      ext y; simp only [LinearMap.mem_range, Submodule.mem_bot]
      exact ⟨fun ⟨x, hx⟩ ↦ by rw [← hx, Subsingleton.elim x 0, map_zero],
        fun hy ↦ ⟨0, by simp [hy]⟩⟩
    have : Subsingleton E := TauCeti.isEssential_bot_iff.mp (hbot ▸ hε.isEssential_range)
    have : Subsingleton (N ⧸ K) := Function.Injective.subsingleton hf.injective
    exact ⟨0, fun a b _ ↦ Subsingleton.elim a b⟩
  | k + 1, M, _, _, hM => isRelQuasiTight_of_linearEquiv_left (piFinConsEquiv M)
    (isRelQuasiTight_prod (hM 0) (isRelQuasiTight_pi_fin k (fun i ↦ M i.succ) fun i ↦ hM i.succ))

private noncomputable def dfinsuppSocleEquiv {R : Type u} {A : Type v} [Ring R]
    (M : A → Type w) [∀ a, AddCommGroup (M a)] [∀ a, Module R (M a)] :
    TauCeti.socle R (Π₀ a : A, M a) ≃ₗ[R] (Π₀ a : A, TauCeti.socle R (M a)) := by
  classical
  let toF (x : TauCeti.socle R (Π₀ a : A, M a)) : Π₀ a : A, TauCeti.socle R (M a) :=
    DFinsupp.mk x.1.support fun a ↦ ⟨x.1 a.1, (TauCeti.mem_socle_dfinsupp_iff.mp x.2) a.1⟩
  have hto : ∀ x a, ((toF x a : TauCeti.socle R (M a)) : M a) = x.1 a := fun x a ↦ by
    dsimp only [toF]; rw [DFinsupp.mk_apply]; split_ifs with ha
    · rfl
    · exact (DFinsupp.notMem_support_iff.mp ha).symm
  let invF (y : Π₀ a : A, TauCeti.socle R (M a)) : TauCeti.socle R (Π₀ a : A, M a) :=
    ⟨DFinsupp.mk y.support fun a ↦ (y a.1).1, TauCeti.mem_socle_dfinsupp_iff.mpr fun a ↦ by
      rw [DFinsupp.mk_apply]; split_ifs
      · exact (y a).2
      · exact Submodule.zero_mem _⟩
  have hinv : ∀ y a, (invF y).1 a = (y a : M a) := fun y a ↦ by
    dsimp only [invF]; rw [DFinsupp.mk_apply]; split_ifs with ha
    · rfl
    · simp [DFinsupp.notMem_support_iff.mp ha]
  exact
    { toFun := toF, invFun := invF
      left_inv := fun x ↦ Subtype.ext (DFinsupp.ext fun a ↦ (hinv (toF x) a).trans (hto x a))
      right_inv := fun y ↦ DFinsupp.ext fun a ↦ Subtype.ext ((hto (invF y) a).trans (hinv y a))
      map_add' := fun _ _ ↦ DFinsupp.ext fun a ↦ Subtype.ext (by simp [hto])
      map_smul' := fun _ _ ↦ DFinsupp.ext fun a ↦ Subtype.ext (by simp [hto]) }

private noncomputable def piFinSocleEquiv {R : Type u} [Ring R] (n : ℕ) (M : Fin n → Type v)
    [∀ i, AddCommGroup (M i)] [∀ i, Module R (M i)] :
    TauCeti.socle R (∀ i : Fin n, M i) ≃ₗ[R] (∀ i : Fin n, TauCeti.socle R (M i)) :=
  ((TauCeti.socleEquiv (DFinsupp.linearEquivFunOnFintype (R := R) (M := M)).symm).trans
    (dfinsuppSocleEquiv M)).trans
    (DFinsupp.linearEquivFunOnFintype (R := R) (M := fun i ↦ ↥(TauCeti.socle R (M i))))

private lemma isArtinian_pi_fin {R : Type u} [Ring R] [IsArtinianRing R] :
    ∀ (n : ℕ) (M : Fin n → Type v) [∀ i, AddCommGroup (M i)] [∀ i, Module R (M i)],
      (∀ i, IsArtinian R (M i)) → IsArtinian R (∀ i : Fin n, M i)
  | 0, M, _, _, _ =>
    isArtinian_of_injective (0 : (∀ i : Fin 0, M i) →ₗ[R] R) fun a b _ ↦ Subsingleton.elim a b
  | k + 1, M, _, _, hM =>
    have : IsArtinian R (M 0) := hM 0
    have : IsArtinian R (∀ i : Fin k, M i.succ) :=
      isArtinian_pi_fin k (fun i ↦ M i.succ) fun i ↦ hM i.succ
    isArtinian_of_linearEquiv (piFinConsEquiv M)

private noncomputable def topEquiv (R : Type u) [Ring R] [IsArtinianRing R] :
    Ring.IndecomposableProjectiveIsoClass R ≃ Ring.SimpleModuleIsoClass R := by
  let J : Ideal R := Ring.jacobson R
  have hJ : IsNilpotent J := IsSemiprimaryRing.isNilpotent
  let top (P : Type u) [AddCommGroup P] [Module R P] := P ⧸ J • (⊤ : Submodule R P)
  have htop_simple : ∀ (P : Type u) [AddCommGroup P] [Module R P] [Module.Projective R P],
      TauCeti.IsIndecomposableModule R P → IsSimpleModule R (top P) := fun P _ _ _ hP ↦
    TauCeti.isIndecomposableModule_iff_isSimpleModule_quotient_jacobson_smul_top.mp hP
  let φ : Ring.IndecomposableProjectiveIsoClass R → Ring.SimpleModuleIsoClass R :=
    Quotient.map'
      (fun P ↦ by
        have : Module.Projective R P.1 := P.2.1
        exact ⟨ModuleCat.of R (top P.1), htop_simple P.1 P.2.2⟩)
      (fun P₁ P₂ ⟨i⟩ ↦ by
        have : Module.Projective R P₁.1 := P₁.2.1; have : Module.Projective R P₂.1 := P₂.2.1
        have : IsSimpleModule R (top P₂.1) := htop_simple P₂.1 P₂.2.2
        have : Nontrivial (top P₂.1) := IsSimpleModule.nontrivial R _
        exact ⟨(P₁.2.2.quotientJacobsonEquivOfSurjective (top P₂.1)
          ((J • (⊤ : Submodule R P₂.1)).mkQ ∘ₗ i.toLinearEquiv.toLinearMap)
          ((Submodule.mkQ_surjective _).comp i.toLinearEquiv.surjective)).toModuleIso⟩)
  have hφ_inj : Function.Injective φ := Quotient.ind₂ fun P₁ P₂ h ↦ Quotient.sound <| by
    obtain ⟨ψ⟩ := Quotient.exact h
    have : Module.Projective R P₁.1 := P₁.2.1; have : Module.Projective R P₂.1 := P₂.2.1
    have : IsSimpleModule R (top P₂.1) := htop_simple P₂.1 P₂.2.2
    have : Nontrivial (top P₂.1) := IsSimpleModule.nontrivial R _
    obtain ⟨e, _⟩ := (P₁.2.2.isProjectiveCover_of_surjective (top P₂.1)
      (ψ.toLinearEquiv.toLinearMap ∘ₗ (J • (⊤ : Submodule R P₁.1)).mkQ)
      (ψ.toLinearEquiv.surjective.comp (Submodule.mkQ_surjective _))).exists_linearEquiv
      (TauCeti.isProjectiveCover_mkQ_smul_top_of_isNilpotent hJ)
    exact ⟨e.toModuleIso⟩
  have hφ_surj : Function.Surjective φ := by
    obtain ⟨_, e, he, hprim⟩ :=
      TauCeti.exists_completeOrthogonalIdempotents_isPrimitiveIdempotent R
    refine Quotient.ind fun S ↦ ?_
    have : IsSimpleModule R S.1 := S.2; have : Nontrivial S.1 := IsSimpleModule.nontrivial R S.1
    obtain ⟨i, f, hf⟩ := he.exists_surjective_of_isSimpleModule S.1
    have : Module.Projective R (Ideal.span {e i} : Ideal R) :=
      (he.idem i).projective_span_singleton
    have : IsSimpleModule R (top (Ideal.span {e i} : Ideal R)) :=
      htop_simple _ (hprim i).isIndecomposableModule
    let eTop := (hprim i).isIndecomposableModule.quotientJacobsonEquivOfSurjective S.1 f hf
    refine ⟨Ring.IndecomposableProjectiveIsoClass.mk R (Ideal.span {e i} : Ideal R)
      (hprim i).isIndecomposableModule, ?_⟩
    rw [Ring.IndecomposableProjectiveIsoClass.mk_def]
    exact Quotient.sound ⟨eTop.toModuleIso⟩
  exact Equiv.ofBijective φ ⟨hφ_inj, hφ_surj⟩

/-! ### Theorem 4.12 (Backward Direction Under Standard Lean Axioms) -/

/-- **Theorem 4.12 (←, left-module version)** (`paper.tex` lines 324–335): if `R` is left Artinian
and every indecomposable projective left `R`-module is uniform and quasi `R`-tight, then `R` is a
left CEP ring (proved unconditionally under standard Lean axioms). -/
theorem thm_4_12_left_mpr (R : Type u) [Ring R] [IsArtinianRing R]
    (hInd : ∀ (P : Type u) [AddCommGroup P] [Module R P] [Module.Projective R P],
      TauCeti.IsIndecomposableModule R P → Module.IsUniform R P ∧ IsRelQuasiTight R P R) :
    Ring.IsLeftCEPRing R := by
  rw [Ring.isLeftCEPRing_iff]
  intro I
  let C := R ⧸ I
  have : IsArtinian R C := inferInstance
  have : IsSemisimpleModule R (TauCeti.socle R C) := TauCeti.isSemisimpleModule_socle
  have : IsArtinian R (TauCeti.socle R C) := inferInstance
  have : Module.Finite R (TauCeti.socle R C) :=
    ((IsSemisimpleModule.finite_tfae (R := R) (M := TauCeti.socle R C)).out 3 1).mp
      (inferInstance : IsArtinian R (TauCeti.socle R C))
  obtain ⟨k, S, eS, hS_simple⟩ :=
    IsSemisimpleModule.exists_linearEquiv_fin_dfinsupp (R := R) (M := TauCeti.socle R C)
  have hP_ex : ∀ j : Fin k, ∃ (P : Type u) (_ : AddCommGroup P) (_ : Module R P),
      Module.Projective R P ∧ TauCeti.IsIndecomposableModule R P ∧
        Nonempty (S j ≃ₗ[R] TauCeti.socle R P) := fun j ↦
    have : IsSimpleModule R (S j) := hS_simple j
    lem_4_11_1 hInd (S j)
  let P (j : Fin k) : Type u := (hP_ex j).choose
  let _ (j : Fin k) : AddCommGroup (P j) := (hP_ex j).choose_spec.choose
  let _ (j : Fin k) : Module R (P j) := (hP_ex j).choose_spec.choose_spec.choose
  have hP_proj (j : Fin k) : Module.Projective R (P j) :=
    (hP_ex j).choose_spec.choose_spec.choose_spec.1
  have hP_ind (j : Fin k) : TauCeti.IsIndecomposableModule R (P j) :=
    (hP_ex j).choose_spec.choose_spec.choose_spec.2.1
  let α (j : Fin k) : S j ≃ₗ[R] TauCeti.socle R (P j) :=
    Classical.choice (hP_ex j).choose_spec.choose_spec.choose_spec.2.2
  let Q : Type u := ∀ j : Fin k, P j
  have hQ_proj : Module.Projective R Q :=
    Module.Projective.of_equiv' (DFinsupp.linearEquivFunOnFintype (R := R) (M := P))
  have hP_art : ∀ j : Fin k, IsArtinian R (P j) := fun j ↦ by
    obtain ⟨_, _, ⟨φ⟩⟩ :=
      Ring.exists_isPrimitiveIdempotent_linearEquiv_of_projective_of_isIndecomposableModule
        (hP_ind j)
    exact isArtinian_of_linearEquiv φ.symm
  have hQ_art : IsArtinian R Q := isArtinian_pi_fin k P hP_art
  have hQ_qt : IsRelQuasiTight R Q R :=
    isRelQuasiTight_pi_fin k P fun j ↦ (hInd (P j) (hP_ind j)).2
  let esoc : TauCeti.socle R C ≃ₗ[R] TauCeti.socle R Q :=
    ((eS.trans (DFinsupp.mapRange.linearEquiv α)).trans
      (DFinsupp.linearEquivFunOnFintype (R := R) (M := fun j ↦ ↥(TauCeti.socle R (P j))))).trans
      (piFinSocleEquiv k P).symm
  obtain ⟨EC, _, _, εC, hεC⟩ := exists_isInjectiveEnvelope_max R C
  obtain ⟨EQ, _, _, εQ, hεQ⟩ := exists_isInjectiveEnvelope_max R Q
  obtain ⟨eE⟩ := exists_linearEquiv_envelopes_of_socle_equiv hεC hεQ esoc
  have hf_ess : IsEssentialEmbedding (eE.toLinearMap ∘ₗ εC) :=
    (isEssentialEmbedding_of_linearEquiv eE).comp (.mk hεC.injective hεC.isEssential_range)
  rw [isRelQuasiTight_def] at hQ_qt
  obtain ⟨g, hg⟩ := hQ_qt hεQ I ⟨eE.toLinearMap ∘ₗ εC, hf_ess⟩
  let gSoc : TauCeti.socle R C →ₗ[R] TauCeti.socle R Q :=
    (g ∘ₗ (TauCeti.socle R C).subtype).codRestrict _ fun x ↦ TauCeti.map_socle_le g ⟨x.1, x.2, rfl⟩
  have hgSoc_inj : Function.Injective gSoc := fun x y hxy ↦
    Subtype.ext (hg (congrArg (fun z : TauCeti.socle R Q ↦ (z : Q)) hxy))
  let ψ : TauCeti.socle R C →ₗ[R] TauCeti.socle R C := esoc.symm.toLinearMap ∘ₗ gSoc
  have hψ_bij : Function.Bijective ψ :=
    IsArtinian.bijective_of_injective_endomorphism ψ (esoc.symm.injective.comp hgSoc_inj)
  have hsoc_le : TauCeti.socle R Q ≤ LinearMap.range g := fun y hy ↦ by
    obtain ⟨x, hx⟩ := hψ_bij.2 (esoc.symm ⟨y, hy⟩)
    have hgx : gSoc x = ⟨y, hy⟩ := esoc.symm.injective hx
    exact ⟨x.1, congrArg (fun z : TauCeti.socle R Q ↦ (z : Q)) hgx⟩
  exact ⟨Q, inferInstance, inferInstance, hQ_proj, g, hg,
    (TauCeti.isEssential_socle R Q).mono hsoc_le⟩

/-- **Theorem 4.12 (←, right-module version)** (`paper.tex` lines 324–335): if `R` is right
Artinian and every indecomposable projective right `R`-module is uniform and quasi `R`-tight, then
`R` is a right CEP ring (proved unconditionally under standard Lean axioms). -/
theorem thm_4_12_right_mpr (R : Type u) [Ring R] [IsArtinianRing Rᵐᵒᵖ]
    (hInd : ∀ (P : Type u) [AddCommGroup P] [Module Rᵐᵒᵖ P] [Module.Projective Rᵐᵒᵖ P],
      TauCeti.IsIndecomposableModule Rᵐᵒᵖ P →
        Module.IsUniform Rᵐᵒᵖ P ∧ IsRelQuasiTight Rᵐᵒᵖ P Rᵐᵒᵖ) :
    Ring.IsRightCEPRing R :=
  (Ring.isRightCEPRing_iff_isLeftCEPRing_mulOpposite R).mpr (thm_4_12_left_mpr Rᵐᵒᵖ hInd)

/-! ### Forward Structural Engine for Theorems 4.12 and 4.22 -/

private lemma exists_indecProj_of_isSimple_of_isLeftCEPRing (R : Type u) [Ring R]
    [IsArtinianRing R] (hCEP : Ring.IsLeftCEPRing R)
    (S : Type u) [AddCommGroup S] [Module R S] [IsSimpleModule R S] :
    ∃ (Q : Type u) (_ : AddCommGroup Q) (_ : Module R Q),
      Module.Projective R Q ∧ TauCeti.IsIndecomposableModule R Q ∧ Module.IsUniform R Q ∧
        Nonempty (TauCeti.socle R Q ≃ₗ[R] S) := by
  have : Nontrivial S := IsSimpleModule.nontrivial R S
  obtain ⟨s₀, hs₀⟩ := exists_ne (0 : S)
  have hS_cyc : ∃ s : S, Submodule.span R ({s} : Set S) = ⊤ :=
    ⟨s₀, IsSimpleModule.span_singleton_eq_top R hs₀⟩
  obtain ⟨Q, _, _, hQ_proj, f, hf_inj, hf_ess⟩ :=
    Ring.IsLeftCEPRing.forall_cyclic.{u, u, u} hCEP S hS_cyc
  obtain ⟨m, g, hg⟩ :=
    Ring.exists_injective_fin_pi_of_isEssential_projective hS_cyc f hf_inj hf_ess
  have hQ_art : IsArtinian R Q := isArtinian_of_injective g hg
  have hf_emb : IsEssentialEmbedding f := .mk hf_inj hf_ess
  have hQ_unif : Module.IsUniform R Q :=
    (isUniform_iff_of_isEssentialEmbedding hf_emb).mp isUniform_of_isSimpleModule
  have hQ_ind : TauCeti.IsIndecomposableModule R Q := isIndecomposableModule_of_isUniform hQ_unif
  have hS_top : TauCeti.socle R S = ⊤ := TauCeti.socle_eq_top
  let esoc : TauCeti.socle R Q ≃ₗ[R] S :=
    (socleEquivOfIsEssentialEmbedding hf_emb).symm.trans
      ((LinearEquiv.ofEq _ _ hS_top).trans Submodule.topEquiv)
  exact ⟨Q, inferInstance, inferInstance, hQ_proj, hQ_ind, hQ_unif, ⟨esoc⟩⟩

private lemma isUniform_and_socleInj_of_isLeftCEPRing (R : Type u) [Ring R] [IsArtinianRing R]
    (hCEP : Ring.IsLeftCEPRing R) :
    (∀ (P : Type u) [AddCommGroup P] [Module R P] [Module.Projective R P],
      TauCeti.IsIndecomposableModule R P → Module.IsUniform R P) ∧
    (∀ (P₁ P₂ : Type u) [AddCommGroup P₁] [Module R P₁] [Module.Projective R P₁]
      [AddCommGroup P₂] [Module R P₂] [Module.Projective R P₂],
      TauCeti.IsIndecomposableModule R P₁ → TauCeti.IsIndecomposableModule R P₂ →
        Nonempty (TauCeti.socle R P₁ ≃ₗ[R] TauCeti.socle R P₂) → Nonempty (P₁ ≃ₗ[R] P₂)) := by
  have hex : ∀ c : Ring.SimpleModuleIsoClass R,
      ∃ (Q : Type u) (_ : AddCommGroup Q) (_ : Module R Q),
        Module.Projective R Q ∧ TauCeti.IsIndecomposableModule R Q ∧ Module.IsUniform R Q ∧
          Nonempty (TauCeti.socle R Q ≃ₗ[R] c.out.1) := fun c ↦
    have : IsSimpleModule R c.out.1 := c.out.2
    exists_indecProj_of_isSimple_of_isLeftCEPRing R hCEP c.out.1
  let Q (c : Ring.SimpleModuleIsoClass R) : Type u := (hex c).choose
  let _ (c : Ring.SimpleModuleIsoClass R) : AddCommGroup (Q c) := (hex c).choose_spec.choose
  let _ (c : Ring.SimpleModuleIsoClass R) : Module R (Q c) :=
    (hex c).choose_spec.choose_spec.choose
  have _ (c : Ring.SimpleModuleIsoClass R) : Module.Projective R (Q c) :=
    (hex c).choose_spec.choose_spec.choose_spec.1
  have hQ_ind (c : Ring.SimpleModuleIsoClass R) : TauCeti.IsIndecomposableModule R (Q c) :=
    (hex c).choose_spec.choose_spec.choose_spec.2.1
  have hQ_unif (c : Ring.SimpleModuleIsoClass R) : Module.IsUniform R (Q c) :=
    (hex c).choose_spec.choose_spec.choose_spec.2.2.1
  let eSoc (c : Ring.SimpleModuleIsoClass R) : TauCeti.socle R (Q c) ≃ₗ[R] c.out.1 :=
    Classical.choice (hex c).choose_spec.choose_spec.choose_spec.2.2.2
  let fMap : Ring.SimpleModuleIsoClass R → Ring.IndecomposableProjectiveIsoClass R :=
    fun c ↦ Ring.IndecomposableProjectiveIsoClass.mk R (Q c) (hQ_ind c)
  have hfMap_inj : Function.Injective fMap := fun c₁ c₂ h ↦ by
    obtain ⟨φ⟩ := (Ring.IndecomposableProjectiveIsoClass.mk_eq_mk_iff _ _).mp h
    let α : c₁.out.1 ≃ₗ[R] c₂.out.1 :=
      ((eSoc c₁).symm.trans (TauCeti.socleEquiv φ)).trans (eSoc c₂)
    rw [← Quotient.out_eq c₁, ← Quotient.out_eq c₂]
    exact Quotient.sound ⟨α.toModuleIso⟩
  have hcomp_surj : Function.Surjective (topEquiv R ∘ fMap) :=
    Finite.injective_iff_surjective.mp ((topEquiv R).injective.comp hfMap_inj)
  have hfMap_surj : Function.Surjective fMap := fun y ↦ by
    obtain ⟨c, hc⟩ := hcomp_surj (topEquiv R y)
    exact ⟨c, (topEquiv R).injective hc⟩
  refine ⟨fun P _ _ _ hP ↦ ?_, fun P₁ P₂ _ _ _ _ _ _ hP₁ hP₂ ⟨β⟩ ↦ ?_⟩
  · obtain ⟨c, hc⟩ := hfMap_surj (Ring.IndecomposableProjectiveIsoClass.mk R P hP)
    obtain ⟨φ⟩ := (Ring.IndecomposableProjectiveIsoClass.mk_eq_mk_iff _ _).mp hc
    exact isUniform_of_linearEquiv φ (hQ_unif c)
  · obtain ⟨c₁, hc₁⟩ := hfMap_surj (Ring.IndecomposableProjectiveIsoClass.mk R P₁ hP₁)
    obtain ⟨c₂, hc₂⟩ := hfMap_surj (Ring.IndecomposableProjectiveIsoClass.mk R P₂ hP₂)
    obtain ⟨φ₁⟩ := (Ring.IndecomposableProjectiveIsoClass.mk_eq_mk_iff _ _).mp hc₁
    obtain ⟨φ₂⟩ := (Ring.IndecomposableProjectiveIsoClass.mk_eq_mk_iff _ _).mp hc₂
    let α : c₁.out.1 ≃ₗ[R] c₂.out.1 :=
      (((eSoc c₁).symm.trans (TauCeti.socleEquiv φ₁)).trans β).trans
        ((TauCeti.socleEquiv φ₂).symm.trans (eSoc c₂))
    have hc12 : c₁ = c₂ := by
      rw [← Quotient.out_eq c₁, ← Quotient.out_eq c₂]
      exact Quotient.sound ⟨α.toModuleIso⟩
    have hP12 : Ring.IndecomposableProjectiveIsoClass.mk R P₁ hP₁ =
        Ring.IndecomposableProjectiveIsoClass.mk R P₂ hP₂ := by
      rw [← hc₁, ← hc₂, hc12]
    exact (Ring.IndecomposableProjectiveIsoClass.mk_eq_mk_iff hP₁ hP₂).mp hP12

private lemma isRelNonzeroMinimallyTight_of_isWeaklyRelInjective_of_isUniform
    {R : Type u} {M : Type v} {N : Type w} [Ring R] [AddCommGroup M] [Module R M]
    [AddCommGroup N] [Module R N] (hM : Module.IsUniform R M)
    (hW : IsWeaklyRelInjective R M N) : IsRelNonzeroMinimallyTight R M N := by
  rw [isRelNonzeroMinimallyTight_def]
  intro E _ _ ε hε K hK ⟨f, hf⟩
  have hT := hW.isRelTight
  rw [isRelTight_def] at hT
  obtain ⟨g, hg⟩ := hT hε K ⟨f, hf⟩
  have hrange_ne : LinearMap.range g ≠ ⊥ := fun hbot ↦ by
    apply hK; rw [eq_top_iff]; intro n _
    have hn : g (K.mkQ n) ∈ LinearMap.range g := ⟨K.mkQ n, rfl⟩
    rw [hbot, Submodule.mem_bot] at hn
    exact (Submodule.Quotient.mk_eq_zero K).mp (hg (by simpa using hn))
  exact ⟨g, .mk hg (hM.isEssential_of_ne_bot hrange_ne)⟩

private lemma isUniform_and_isRelNonzeroMinimallyTight_of_isLeftCEPRing (R : Type u) [Ring R]
    (hCEP : Ring.IsLeftCEPRing R) :
    IsArtinianRing R ∧
      ∀ (P : Type u) [AddCommGroup P] [Module R P] [Module.Projective R P],
        TauCeti.IsIndecomposableModule R P →
          Module.IsUniform R P ∧ IsRelNonzeroMinimallyTight R P R := by
  have hArt : IsArtinianRing R := Ring.isArtinianRing_of_isLeftCEPRing R hCEP
  obtain ⟨hUnifAll, hSocInj⟩ := isUniform_and_socleInj_of_isLeftCEPRing R hCEP
  refine ⟨hArt, fun P _ _ _ hP ↦ ?_⟩
  have hP_unif : Module.IsUniform R P := hUnifAll P hP
  have hW : IsWeaklyRelInjective R P R := by
    rw [isWeaklyRelInjective_def]
    intro E _ _ ε hε σ
    by_cases hσ : σ = 0
    · refine ⟨LinearMap.range ε, ?_, ⟨(LinearEquiv.ofInjective ε hε.injective).symm⟩⟩
      rintro _ ⟨r, rfl⟩
      rw [hσ, LinearMap.zero_apply]
      exact Submodule.zero_mem _
    · let C : Submodule R E := LinearMap.range σ
      have hC_ne : C ≠ ⊥ := fun hbot ↦ hσ (LinearMap.ext fun r ↦ by
        have hr : σ r ∈ C := ⟨r, rfl⟩
        rwa [hbot, Submodule.mem_bot] at hr)
      have hE_unif : Module.IsUniform R E :=
        (isUniform_iff_of_isEssentialEmbedding (.mk hε.injective hε.isEssential_range)).mp hP_unif
      have hC_ess : TauCeti.IsEssential C := hE_unif.isEssential_of_ne_bot hC_ne
      have hιC_emb : IsEssentialEmbedding C.subtype :=
        .mk C.injective_subtype (by rwa [Submodule.range_subtype])
      have hC_unif : Module.IsUniform R C :=
        (isUniform_iff_of_isEssentialEmbedding hιC_emb).mpr hE_unif
      have hC_cyc : ∃ c : C, Submodule.span R ({c} : Set C) = ⊤ := by
        refine ⟨⟨σ 1, ⟨1, rfl⟩⟩, eq_top_iff.mpr fun ⟨y, r, hr⟩ _ ↦ ?_⟩
        refine Submodule.mem_span_singleton.mpr ⟨r, Subtype.ext ?_⟩
        change r • σ 1 = y
        rw [← σ.map_smul, smul_eq_mul, mul_one, hr]
      obtain ⟨Q, _, _, hQ_proj, j, hj_inj, hj_ess⟩ :=
        Ring.IsLeftCEPRing.forall_cyclic.{u, u, u} hCEP C hC_cyc
      obtain ⟨m, g, hg⟩ :=
        Ring.exists_injective_fin_pi_of_isEssential_projective hC_cyc j hj_inj hj_ess
      have : IsArtinian R Q := isArtinian_of_injective g hg
      have hj_emb : IsEssentialEmbedding j := .mk hj_inj hj_ess
      have hQ_ind : TauCeti.IsIndecomposableModule R Q :=
        isIndecomposableModule_of_isUniform
          ((isUniform_iff_of_isEssentialEmbedding hj_emb).mp hC_unif)
      let esoc : TauCeti.socle R Q ≃ₗ[R] TauCeti.socle R P :=
        (socleEquivOfIsEssentialEmbedding hj_emb).symm.trans
          ((socleEquivOfIsEssentialEmbedding hιC_emb).trans
            (socleEquivOfIsEssentialEmbedding (.mk hε.injective hε.isEssential_range)).symm)
      obtain ⟨eQP⟩ := hSocInj Q P hQ_ind hP ⟨esoc⟩
      obtain ⟨ψ, hψ⟩ :=
        (Module.Baer.of_injective hε.moduleInjective).extension_property j hj_inj C.subtype
      have hψ_inj : Function.Injective ψ :=
        hj_ess.injective_of_injective_comp (by rw [hψ]; exact C.injective_subtype)
      refine ⟨LinearMap.range ψ, ?_, ⟨(LinearEquiv.ofInjective ψ hψ_inj).symm.trans eQP⟩⟩
      rintro _ ⟨r, rfl⟩
      exact ⟨j ⟨σ r, ⟨r, rfl⟩⟩, LinearMap.congr_fun hψ ⟨σ r, ⟨r, rfl⟩⟩⟩
  exact ⟨hP_unif, isRelNonzeroMinimallyTight_of_isWeaklyRelInjective_of_isUniform hP_unif hW⟩

/-- **Theorem 4.12 (left-module version)** (`paper.tex` lines 324–335): a ring `R` is a left CEP
ring if and only if `R` is left Artinian and every indecomposable projective left `R`-module is
uniform and quasi `R`-tight. -/
theorem thm_4_12_left (R : Type u) [Ring R] :
    Ring.IsLeftCEPRing R ↔
      IsArtinianRing R ∧
        ∀ (P : Type u) [AddCommGroup P] [Module R P] [Module.Projective R P],
          TauCeti.IsIndecomposableModule R P → Module.IsUniform R P ∧ IsRelQuasiTight R P R :=
  ⟨fun hCEP ↦
    let ⟨hArt, hInd⟩ := isUniform_and_isRelNonzeroMinimallyTight_of_isLeftCEPRing R hCEP
    ⟨hArt, fun P _ _ _ hP ↦
      let ⟨hU, hMin⟩ := hInd P hP
      ⟨hU, hMin.isRelTight.isRelQuasiTight⟩⟩,
   fun ⟨hArt, hInd⟩ ↦ @thm_4_12_left_mpr R _ hArt hInd⟩

/-- **Theorem 4.12 (right-module version)** (`paper.tex` lines 324–335): a ring `R` is a right
CEP ring if and only if `R` is right Artinian (`IsArtinianRing Rᵐᵒᵖ`) and every indecomposable
projective right `R`-module is uniform and quasi `R`-tight. -/
theorem thm_4_12_right (R : Type u) [Ring R] :
    Ring.IsRightCEPRing R ↔
      IsArtinianRing Rᵐᵒᵖ ∧
        ∀ (P : Type u) [AddCommGroup P] [Module Rᵐᵒᵖ P] [Module.Projective Rᵐᵒᵖ P],
          TauCeti.IsIndecomposableModule Rᵐᵒᵖ P →
            Module.IsUniform Rᵐᵒᵖ P ∧ IsRelQuasiTight Rᵐᵒᵖ P Rᵐᵒᵖ :=
  (Ring.isRightCEPRing_iff_isLeftCEPRing_mulOpposite R).trans (thm_4_12_left Rᵐᵒᵖ)

/-! ### Lemma 4.20 -/

/-- **Lemma 4.20 (nonzero-quotient version, left-module)** (`paper.tex` lines 393–395): finitely
generated modules `M` and `N` over a left Artinian ring `R` that are mutually nonzero-minimally
tight with isomorphic socles are isomorphic. -/
theorem lem_4_20_equiv_of_relNonzeroMinimallyTight {R : Type u} {M : Type v} {N : Type w} [Ring R]
    [IsArtinianRing R] [AddCommGroup M] [Module R M] [Module.Finite R M]
    [AddCommGroup N] [Module R N] [Module.Finite R N]
    (hMN : IsRelNonzeroMinimallyTight R M N) (hNM : IsRelNonzeroMinimallyTight R N M)
    (hsoc : Nonempty (TauCeti.socle R M ≃ₗ[R] TauCeti.socle R N)) :
    Nonempty (M ≃ₗ[R] N) :=
  lem_4_10_equiv_of_relQuasiTight
    hMN.isRelTight.isRelQuasiTight hNM.isRelTight.isRelQuasiTight hsoc

/-- **Lemma 4.20 (nonzero-quotient version, right-module)** (`paper.tex` lines 393–395). -/
theorem lem_4_20_right {R : Type u} {M : Type v} {N : Type w} [Ring R]
    [IsArtinianRing Rᵐᵒᵖ] [AddCommGroup M] [Module Rᵐᵒᵖ M] [Module.Finite Rᵐᵒᵖ M]
    [AddCommGroup N] [Module Rᵐᵒᵖ N] [Module.Finite Rᵐᵒᵖ N]
    (hMN : IsRelNonzeroMinimallyTight Rᵐᵒᵖ M N) (hNM : IsRelNonzeroMinimallyTight Rᵐᵒᵖ N M)
    (hsoc : Nonempty (TauCeti.socle Rᵐᵒᵖ M ≃ₗ[Rᵐᵒᵖ] TauCeti.socle Rᵐᵒᵖ N)) :
    Nonempty (M ≃ₗ[Rᵐᵒᵖ] N) :=
  lem_4_20_equiv_of_relNonzeroMinimallyTight (R := Rᵐᵒᵖ) hMN hNM hsoc

/-- **Lemma 4.20 (literal version, left-module)** (`paper.tex` lines 393–395): under literal
`IsRelMinimallyTight`, both `M` and `N` are trivial (`Subsingleton`), hence isomorphic. -/
theorem lem_4_20_literal {R : Type u} {M : Type v} {N : Type w} [Ring R]
    [IsArtinianRing R] [AddCommGroup M] [Module R M] [Module.Finite R M]
    [AddCommGroup N] [Module R N] [Module.Finite R N]
    (hMN : IsRelMinimallyTight R M N) (hNM : IsRelMinimallyTight R N M)
    (hsoc : Nonempty (TauCeti.socle R M ≃ₗ[R] TauCeti.socle R N)) :
    Nonempty (M ≃ₗ[R] N) :=
  lem_4_10_equiv_of_relQuasiTight
    hMN.isRelTight.isRelQuasiTight hNM.isRelTight.isRelQuasiTight hsoc

/-- **Lemma 4.20 (literal version, right-module)** (`paper.tex` lines 393–395). -/
theorem lem_4_20_literal_right {R : Type u} {M : Type v} {N : Type w} [Ring R]
    [IsArtinianRing Rᵐᵒᵖ] [AddCommGroup M] [Module Rᵐᵒᵖ M] [Module.Finite Rᵐᵒᵖ M]
    [AddCommGroup N] [Module Rᵐᵒᵖ N] [Module.Finite Rᵐᵒᵖ N]
    (hMN : IsRelMinimallyTight Rᵐᵒᵖ M N) (hNM : IsRelMinimallyTight Rᵐᵒᵖ N M)
    (hsoc : Nonempty (TauCeti.socle Rᵐᵒᵖ M ≃ₗ[Rᵐᵒᵖ] TauCeti.socle Rᵐᵒᵖ N)) :
    Nonempty (M ≃ₗ[Rᵐᵒᵖ] N) :=
  lem_4_20_literal (R := Rᵐᵒᵖ) hMN hNM hsoc

/-! ### Lemma 4.21 -/

private lemma hInd_quasiTight_of_relNonzeroMinimallyTight {R : Type u} [Ring R]
    (hInd : ∀ (P : Type u) [AddCommGroup P] [Module R P] [Module.Projective R P],
      TauCeti.IsIndecomposableModule R P →
        Module.IsUniform R P ∧ IsRelNonzeroMinimallyTight R P R) :
    ∀ (P : Type u) [AddCommGroup P] [Module R P] [Module.Projective R P],
      TauCeti.IsIndecomposableModule R P → Module.IsUniform R P ∧ IsRelQuasiTight R P R :=
  fun P _ _ _ hP ↦ let ⟨hU, hMin⟩ := hInd P hP; ⟨hU, hMin.isRelTight.isRelQuasiTight⟩

/-- **Lemma 4.21(1)** (`paper.tex` line 400, left-module version): over a left Artinian ring `R`
whose indecomposable projective left modules are uniform and nonzero-minimally `R`-tight, every
simple left `R`-module is isomorphic to the socle of an indecomposable projective module. -/
theorem lem_4_21_1 {R : Type u} [Ring R] [IsArtinianRing R]
    (hInd : ∀ (P : Type u) [AddCommGroup P] [Module R P] [Module.Projective R P],
      TauCeti.IsIndecomposableModule R P → Module.IsUniform R P ∧ IsRelNonzeroMinimallyTight R P R)
    (S : Type v) [AddCommGroup S] [Module R S] [IsSimpleModule R S] :
    ∃ (P : Type u) (_ : AddCommGroup P) (_ : Module R P),
      Module.Projective R P ∧ TauCeti.IsIndecomposableModule R P ∧
        Nonempty (S ≃ₗ[R] TauCeti.socle R P) :=
  lem_4_11_1 (hInd_quasiTight_of_relNonzeroMinimallyTight hInd) S

/-- **Lemma 4.21(2)** (`paper.tex` line 401, left-module version). -/
theorem lem_4_21_2 {R : Type u} [Ring R] [IsArtinianRing R]
    (hInd : ∀ (P : Type u) [AddCommGroup P] [Module R P] [Module.Projective R P],
      TauCeti.IsIndecomposableModule R P → Module.IsUniform R P ∧ IsRelNonzeroMinimallyTight R P R)
    (S : Type v) [AddCommGroup S] [Module R S] [IsSimpleModule R S] :
    ∃ f : S →ₗ[R] TauCeti.socle R R, Function.Injective f :=
  lem_4_11_2 (hInd_quasiTight_of_relNonzeroMinimallyTight hInd) S

/-- **Lemma 4.21(3)** (`paper.tex` line 402, left-module version). -/
theorem lem_4_21_3 {R : Type u} {P : Type v} {Q : Type w} [Ring R] [IsArtinianRing R]
    (hInd : ∀ (P₀ : Type u) [AddCommGroup P₀] [Module R P₀] [Module.Projective R P₀],
      TauCeti.IsIndecomposableModule R P₀ →
        Module.IsUniform R P₀ ∧ IsRelNonzeroMinimallyTight R P₀ R)
    [AddCommGroup P] [Module R P] [Module.Projective R P]
    [AddCommGroup Q] [Module R Q] [Module.Projective R Q]
    (hsoc : Nonempty (TauCeti.socle R P ≃ₗ[R] TauCeti.socle R Q)) :
    Nonempty (P ≃ₗ[R] Q) :=
  lem_4_11_3 (hInd_quasiTight_of_relNonzeroMinimallyTight hInd) hsoc

/-- **Lemma 4.21** (`paper.tex` lines 397–404, left-module version). -/
theorem lem_4_21 {R : Type u} [Ring R] [IsArtinianRing R]
    (hInd : ∀ (P : Type u) [AddCommGroup P] [Module R P] [Module.Projective R P],
      TauCeti.IsIndecomposableModule R P →
        Module.IsUniform R P ∧ IsRelNonzeroMinimallyTight R P R) :
    (∀ (S : Type v) [AddCommGroup S] [Module R S] [IsSimpleModule R S],
      ∃ (P : Type u) (_ : AddCommGroup P) (_ : Module R P),
        Module.Projective R P ∧ TauCeti.IsIndecomposableModule R P ∧
          Nonempty (S ≃ₗ[R] TauCeti.socle R P)) ∧
    (∀ (S : Type v) [AddCommGroup S] [Module R S] [IsSimpleModule R S],
      ∃ f : S →ₗ[R] TauCeti.socle R R, Function.Injective f) ∧
    (∀ (P : Type v) (Q : Type w) [AddCommGroup P] [Module R P] [Module.Projective R P]
      [AddCommGroup Q] [Module R Q] [Module.Projective R Q],
      Nonempty (TauCeti.socle R P ≃ₗ[R] TauCeti.socle R Q) → Nonempty (P ≃ₗ[R] Q)) :=
  lem_4_11 (hInd_quasiTight_of_relNonzeroMinimallyTight hInd)

/-- **Lemma 4.21(1) (right-module version)** (`paper.tex` line 400). -/
theorem lem_4_21_1_right {R : Type u} [Ring R] [IsArtinianRing Rᵐᵒᵖ]
    (hInd : ∀ (P : Type u) [AddCommGroup P] [Module Rᵐᵒᵖ P] [Module.Projective Rᵐᵒᵖ P],
      TauCeti.IsIndecomposableModule Rᵐᵒᵖ P →
        Module.IsUniform Rᵐᵒᵖ P ∧ IsRelNonzeroMinimallyTight Rᵐᵒᵖ P Rᵐᵒᵖ)
    (S : Type v) [AddCommGroup S] [Module Rᵐᵒᵖ S] [IsSimpleModule Rᵐᵒᵖ S] :
    ∃ (P : Type u) (_ : AddCommGroup P) (_ : Module Rᵐᵒᵖ P),
      Module.Projective Rᵐᵒᵖ P ∧ TauCeti.IsIndecomposableModule Rᵐᵒᵖ P ∧
        Nonempty (S ≃ₗ[Rᵐᵒᵖ] TauCeti.socle Rᵐᵒᵖ P) :=
  lem_4_21_1 (R := Rᵐᵒᵖ) hInd S

/-- **Lemma 4.21(2) (right-module version)** (`paper.tex` line 401). -/
theorem lem_4_21_2_right {R : Type u} [Ring R] [IsArtinianRing Rᵐᵒᵖ]
    (hInd : ∀ (P : Type u) [AddCommGroup P] [Module Rᵐᵒᵖ P] [Module.Projective Rᵐᵒᵖ P],
      TauCeti.IsIndecomposableModule Rᵐᵒᵖ P →
        Module.IsUniform Rᵐᵒᵖ P ∧ IsRelNonzeroMinimallyTight Rᵐᵒᵖ P Rᵐᵒᵖ)
    (S : Type v) [AddCommGroup S] [Module Rᵐᵒᵖ S] [IsSimpleModule Rᵐᵒᵖ S] :
    ∃ f : S →ₗ[Rᵐᵒᵖ] TauCeti.socle Rᵐᵒᵖ Rᵐᵒᵖ, Function.Injective f :=
  lem_4_21_2 (R := Rᵐᵒᵖ) hInd S

/-- **Lemma 4.21(3) (right-module version)** (`paper.tex` line 402). -/
theorem lem_4_21_3_right {R : Type u} {P : Type v} {Q : Type w} [Ring R] [IsArtinianRing Rᵐᵒᵖ]
    (hInd : ∀ (P₀ : Type u) [AddCommGroup P₀] [Module Rᵐᵒᵖ P₀] [Module.Projective Rᵐᵒᵖ P₀],
      TauCeti.IsIndecomposableModule Rᵐᵒᵖ P₀ →
        Module.IsUniform Rᵐᵒᵖ P₀ ∧ IsRelNonzeroMinimallyTight Rᵐᵒᵖ P₀ Rᵐᵒᵖ)
    [AddCommGroup P] [Module Rᵐᵒᵖ P] [Module.Projective Rᵐᵒᵖ P]
    [AddCommGroup Q] [Module Rᵐᵒᵖ Q] [Module.Projective Rᵐᵒᵖ Q]
    (hsoc : Nonempty (TauCeti.socle Rᵐᵒᵖ P ≃ₗ[Rᵐᵒᵖ] TauCeti.socle Rᵐᵒᵖ Q)) :
    Nonempty (P ≃ₗ[Rᵐᵒᵖ] Q) :=
  lem_4_21_3 (R := Rᵐᵒᵖ) hInd hsoc

/-- **Lemma 4.21 (right-module version)** (`paper.tex` lines 397–404). -/
theorem lem_4_21_right {R : Type u} [Ring R] [IsArtinianRing Rᵐᵒᵖ]
    (hInd : ∀ (P : Type u) [AddCommGroup P] [Module Rᵐᵒᵖ P] [Module.Projective Rᵐᵒᵖ P],
      TauCeti.IsIndecomposableModule Rᵐᵒᵖ P →
        Module.IsUniform Rᵐᵒᵖ P ∧ IsRelNonzeroMinimallyTight Rᵐᵒᵖ P Rᵐᵒᵖ) :
    (∀ (S : Type v) [AddCommGroup S] [Module Rᵐᵒᵖ S] [IsSimpleModule Rᵐᵒᵖ S],
      ∃ (P : Type u) (_ : AddCommGroup P) (_ : Module Rᵐᵒᵖ P),
        Module.Projective Rᵐᵒᵖ P ∧ TauCeti.IsIndecomposableModule Rᵐᵒᵖ P ∧
          Nonempty (S ≃ₗ[Rᵐᵒᵖ] TauCeti.socle Rᵐᵒᵖ P)) ∧
    (∀ (S : Type v) [AddCommGroup S] [Module Rᵐᵒᵖ S] [IsSimpleModule Rᵐᵒᵖ S],
      ∃ f : S →ₗ[Rᵐᵒᵖ] TauCeti.socle Rᵐᵒᵖ Rᵐᵒᵖ, Function.Injective f) ∧
    (∀ (P : Type v) (Q : Type w) [AddCommGroup P] [Module Rᵐᵒᵖ P] [Module.Projective Rᵐᵒᵖ P]
      [AddCommGroup Q] [Module Rᵐᵒᵖ Q] [Module.Projective Rᵐᵒᵖ Q],
      Nonempty (TauCeti.socle Rᵐᵒᵖ P ≃ₗ[Rᵐᵒᵖ] TauCeti.socle Rᵐᵒᵖ Q) → Nonempty (P ≃ₗ[Rᵐᵒᵖ] Q)) :=
  lem_4_21 (R := Rᵐᵒᵖ) hInd

/-- **Lemma 4.21 (literal version, left-module)** (`paper.tex` lines 397–404). -/
theorem lem_4_21_literal {R : Type u} [Ring R] [IsArtinianRing R]
    (hInd : ∀ (P : Type u) [AddCommGroup P] [Module R P] [Module.Projective R P],
      TauCeti.IsIndecomposableModule R P → Module.IsUniform R P ∧ IsRelMinimallyTight R P R) :
    (∀ (S : Type v) [AddCommGroup S] [Module R S] [IsSimpleModule R S],
      ∃ (P : Type u) (_ : AddCommGroup P) (_ : Module R P),
        Module.Projective R P ∧ TauCeti.IsIndecomposableModule R P ∧
          Nonempty (S ≃ₗ[R] TauCeti.socle R P)) ∧
    (∀ (S : Type v) [AddCommGroup S] [Module R S] [IsSimpleModule R S],
      ∃ f : S →ₗ[R] TauCeti.socle R R, Function.Injective f) ∧
    (∀ (P : Type v) (Q : Type w) [AddCommGroup P] [Module R P] [Module.Projective R P]
      [AddCommGroup Q] [Module R Q] [Module.Projective R Q],
      Nonempty (TauCeti.socle R P ≃ₗ[R] TauCeti.socle R Q) → Nonempty (P ≃ₗ[R] Q)) :=
  lem_4_11 fun P _ _ _ hP ↦ let ⟨hU, hMin⟩ := hInd P hP; ⟨hU, hMin.isRelTight.isRelQuasiTight⟩

/-- **Lemma 4.21 (literal version, right-module)** (`paper.tex` lines 397–404). -/
theorem lem_4_21_literal_right {R : Type u} [Ring R] [IsArtinianRing Rᵐᵒᵖ]
    (hInd : ∀ (P : Type u) [AddCommGroup P] [Module Rᵐᵒᵖ P] [Module.Projective Rᵐᵒᵖ P],
      TauCeti.IsIndecomposableModule Rᵐᵒᵖ P →
        Module.IsUniform Rᵐᵒᵖ P ∧ IsRelMinimallyTight Rᵐᵒᵖ P Rᵐᵒᵖ) :
    (∀ (S : Type v) [AddCommGroup S] [Module Rᵐᵒᵖ S] [IsSimpleModule Rᵐᵒᵖ S],
      ∃ (P : Type u) (_ : AddCommGroup P) (_ : Module Rᵐᵒᵖ P),
        Module.Projective Rᵐᵒᵖ P ∧ TauCeti.IsIndecomposableModule Rᵐᵒᵖ P ∧
          Nonempty (S ≃ₗ[Rᵐᵒᵖ] TauCeti.socle Rᵐᵒᵖ P)) ∧
    (∀ (S : Type v) [AddCommGroup S] [Module Rᵐᵒᵖ S] [IsSimpleModule Rᵐᵒᵖ S],
      ∃ f : S →ₗ[Rᵐᵒᵖ] TauCeti.socle Rᵐᵒᵖ Rᵐᵒᵖ, Function.Injective f) ∧
    (∀ (P : Type v) (Q : Type w) [AddCommGroup P] [Module Rᵐᵒᵖ P] [Module.Projective Rᵐᵒᵖ P]
      [AddCommGroup Q] [Module Rᵐᵒᵖ Q] [Module.Projective Rᵐᵒᵖ Q],
      Nonempty (TauCeti.socle Rᵐᵒᵖ P ≃ₗ[Rᵐᵒᵖ] TauCeti.socle Rᵐᵒᵖ Q) → Nonempty (P ≃ₗ[Rᵐᵒᵖ] Q)) :=
  lem_4_21_literal (R := Rᵐᵒᵖ) hInd

/-! ### Theorem 4.22 (Sharp Nonzero-Minimally Tight Characterization) -/

/-- **Theorem 4.22 (←, left-module version)** (`paper.tex` lines 406–413): if `R` is left Artinian
and every indecomposable projective left `R`-module is uniform and nonzero-minimally `R`-tight,
then `R` is a left CEP ring (proved unconditionally under standard Lean axioms). -/
theorem thm_4_22_left_mpr (R : Type u) [Ring R] [IsArtinianRing R]
    (hInd : ∀ (P : Type u) [AddCommGroup P] [Module R P] [Module.Projective R P],
      TauCeti.IsIndecomposableModule R P →
        Module.IsUniform R P ∧ IsRelNonzeroMinimallyTight R P R) :
    Ring.IsLeftCEPRing R :=
  thm_4_12_left_mpr R (hInd_quasiTight_of_relNonzeroMinimallyTight hInd)

/-- **Theorem 4.22 (←, right-module version)** (`paper.tex` lines 406–413): proved
unconditionally under standard Lean axioms. -/
theorem thm_4_22_right_mpr (R : Type u) [Ring R] [IsArtinianRing Rᵐᵒᵖ]
    (hInd : ∀ (P : Type u) [AddCommGroup P] [Module Rᵐᵒᵖ P] [Module.Projective Rᵐᵒᵖ P],
      TauCeti.IsIndecomposableModule Rᵐᵒᵖ P →
        Module.IsUniform Rᵐᵒᵖ P ∧ IsRelNonzeroMinimallyTight Rᵐᵒᵖ P Rᵐᵒᵖ) :
    Ring.IsRightCEPRing R :=
  (Ring.isRightCEPRing_iff_isLeftCEPRing_mulOpposite R).mpr (thm_4_22_left_mpr Rᵐᵒᵖ hInd)

/-- **Theorem 4.22 (left-module version)** (`paper.tex` lines 406–413, sharp nonzero-quotient
repair): a ring `R` is a left CEP ring if and only if `R` is left Artinian and every indecomposable
projective left `R`-module is uniform and nonzero-minimally `R`-tight. -/
theorem thm_4_22_left (R : Type u) [Ring R] :
    Ring.IsLeftCEPRing R ↔
      IsArtinianRing R ∧
        ∀ (P : Type u) [AddCommGroup P] [Module R P] [Module.Projective R P],
          TauCeti.IsIndecomposableModule R P →
            Module.IsUniform R P ∧ IsRelNonzeroMinimallyTight R P R :=
  ⟨isUniform_and_isRelNonzeroMinimallyTight_of_isLeftCEPRing R,
   fun ⟨hArt, hInd⟩ ↦ @thm_4_22_left_mpr R _ hArt hInd⟩

/-- **Theorem 4.22 (right-module version)** (`paper.tex` lines 406–413, sharp nonzero-quotient
repair): a ring `R` is a right CEP ring if and only if `R` is right Artinian and every
indecomposable projective right `R`-module is uniform and nonzero-minimally `R`-tight. -/
theorem thm_4_22_right (R : Type u) [Ring R] :
    Ring.IsRightCEPRing R ↔
      IsArtinianRing Rᵐᵒᵖ ∧
        ∀ (P : Type u) [AddCommGroup P] [Module Rᵐᵒᵖ P] [Module.Projective Rᵐᵒᵖ P],
          TauCeti.IsIndecomposableModule Rᵐᵒᵖ P →
            Module.IsUniform Rᵐᵒᵖ P ∧ IsRelNonzeroMinimallyTight Rᵐᵒᵖ P Rᵐᵒᵖ :=
  (Ring.isRightCEPRing_iff_isLeftCEPRing_mulOpposite R).trans (thm_4_22_left Rᵐᵒᵖ)

end Papers.arxiv_2411_12410

end
