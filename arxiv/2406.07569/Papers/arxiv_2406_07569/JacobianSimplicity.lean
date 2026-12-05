module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: V. V. Bavula, "$\D$-locally nilpotent
   algebras, their ideal structure and simplicity criteria", arXiv:2406.07569,
   https://arxiv.org/abs/2406.07569. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.RingTheory.Etale.DifferentialOperator
public import Mathlib.Data.List.TFAE
public import Mathlib.RingTheory.Algebraic.Defs
public import Mathlib.RingTheory.AlgebraicIndependent.Defs
public import Mathlib.RingTheory.Etale.Field
public import Mathlib.RingTheory.RegularLocalRing.Defs
public import Papers.arxiv_2406_07569.JacobianIdeal
public import TauCeti.RingTheory.RegularLocalRing.Basic
public import TauCeti.RingTheory.RegularLocalRing.Smooth
public import TauCeti.RingTheory.Smooth.Field
public import TauCeti.RingTheory.Smooth.Jacobian
public import TauCeti.RingTheory.Smooth.Regular

import Mathlib.Algebra.Algebra.Equiv
import Mathlib.Algebra.MvPolynomial.Equiv
import Mathlib.Algebra.MvPolynomial.Expand
import Mathlib.Algebra.MvPolynomial.PDeriv
import Mathlib.Algebra.MvPolynomial.Rename
import Mathlib.FieldTheory.Perfect
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
import Mathlib.Order.Lattice.Nat
import Mathlib.RingTheory.Algebraic.Integral
import Mathlib.RingTheory.AlgebraicIndependent.Basic
import Mathlib.RingTheory.Etale.Basic
import Mathlib.RingTheory.Etale.Kaehler
import Mathlib.RingTheory.Finiteness.Ideal
import Mathlib.RingTheory.Flat.Basic
import Mathlib.RingTheory.Ideal.IdempotentFG
import Mathlib.RingTheory.Ideal.Maps
import Mathlib.RingTheory.Ideal.Maximal
import Mathlib.RingTheory.Ideal.Operations
import Mathlib.RingTheory.Ideal.Quotient.Operations
import Mathlib.RingTheory.Kaehler.Polynomial
import Mathlib.RingTheory.LocalProperties.Submodule
import Mathlib.RingTheory.LocalRing.Module
import Mathlib.RingTheory.Localization.AtPrime.Basic
import Mathlib.RingTheory.Localization.Away.Basic
import Mathlib.RingTheory.Localization.LocalizationLocalization
import Mathlib.RingTheory.Localization.Submodule
import Mathlib.RingTheory.RegularLocalRing.Polynomial
import Mathlib.RingTheory.SimpleRing.Congr
import Mathlib.RingTheory.SimpleRing.Field
import Mathlib.RingTheory.Smooth.Basic
import Mathlib.RingTheory.Smooth.StandardSmoothOfFree
import Mathlib.RingTheory.Unramified.Finite
import Papers.arxiv_2406_07569.Localization
import TauCeti.RingTheory.MvPolynomial.Expand

/-!
# Étale Coordinate Charts on Non-Singular Jacobian Minor Localizations

This module constructs the étale coordinate charts on non-singular maximal-rank Jacobian minor
localizations used for the Jacobian simplicity and regularity criteria of V. V. Bavula,
arXiv:2406.07569, in Lean under standard Lean axioms:

1. For any `EssFinitePresentation K A` of a domain $A$ of essentially finite type over a perfect
   field $K$ and any non-singular maximal-rank Jacobian minor
   $\Delta(\mathbf{i}, \mathbf{j}) \neq 0$, `isDomain_localizationAway_jacobiMinor` proves that
   $B = A_\Delta$ is an integral domain.
2. `kaehlerBasisLocalizationAway` constructs a free $B$-basis of the Kähler differentials
   $\Omega_{B/K}$ given by the complementary coordinate differentials
   $\{dx_\ell : \ell \notin \mathbf{j}\}$.
3. `algebraicIndependent_localizationAway_val` proves algebraic independence of the complementary
   coordinates in $B$ over $K$.
4. `localizationAway_chart_properties` proves that $B = A_\Delta$ is a regular ring, formally smooth
   over $K$, formally étale over the polynomial ring $K[x_\ell : \ell \notin \mathbf{j}]$, and
   algebraic at the fraction field level.

The downstream simplicity and regularity theorems (`\label{CXA9Jul19}`(3), `\label{CX9Jul19}`, and
the Jacobian criterion of regularity) are proved in `Papers.«arxiv-2406.07569».JacobianCriteria`.

## Source correspondence

- Source preprint: V. V. Bavula, arXiv:2406.07569 (`main.tex` lines 1655–1710).

## Formalization notes

None.
-/

public section

namespace Papers.arxiv_2406_07569

/-! ### 1. Étale coordinate chart on `Localization.Away (P.jacobiMinor i j)` and simplicity -/

section EtaleChart

open scoped TensorProduct

section ChartConstruction

variable {K A : Type*} [Field K] [CommRing A] [IsDomain A] [Algebra K A]
  (P : EssFinitePresentation K A) {i : Fin P.jacobiRank ↪o Fin P.m}
  {j : Fin P.jacobiRank ↪o Fin P.n} (hminor : P.jacobiMinor i j ≠ 0)

include hminor in
/-- For a nonzero Jacobian minor $\Delta(\mathbf{i}, \mathbf{j}) \neq 0$, the localization
`Localization.Away (P.jacobiMinor i j)` is an integral domain. -/
theorem isDomain_localizationAway_jacobiMinor :
    IsDomain (Localization.Away (P.jacobiMinor i j)) := by
  have hle : Submonoid.powers (P.jacobiMinor i j) ≤ nonZeroDivisors A := by
    rintro x ⟨k, rfl⟩
    exact mem_nonZeroDivisors_iff_ne_zero.mpr (pow_ne_zero k hminor)
  exact IsLocalization.isDomain_of_le_nonZeroDivisors
    (Localization.Away (P.jacobiMinor i j)) hle

private lemma algebraMap_injective_localizationAway (hminor : P.jacobiMinor i j ≠ 0) :
    Function.Injective (algebraMap A (Localization.Away (P.jacobiMinor i j))) := by
  have hle : Submonoid.powers (P.jacobiMinor i j) ≤ nonZeroDivisors A := by
    rintro x ⟨k, rfl⟩
    exact mem_nonZeroDivisors_iff_ne_zero.mpr (pow_ne_zero k hminor)
  exact IsLocalization.injective (Localization.Away (P.jacobiMinor i j)) hle

private noncomputable def coordEquiv {r n : ℕ} (j : Fin r ↪o Fin n) :
    Fin r ⊕ {l : Fin n // l ∉ Set.range j} ≃ Fin n where
  toFun := Sum.elim j Subtype.val
  invFun k := by
    classical
    exact if hk : k ∈ Set.range j then Sum.inl hk.choose else Sum.inr ⟨k, hk⟩
  left_inv x := by
    classical
    rcases x with b | ⟨k, hk⟩
    · have hb : j b ∈ Set.range j := ⟨b, rfl⟩
      simp only [Sum.elim_inl, hb, ↓reduceDIte]
      exact congrArg Sum.inl (j.injective hb.choose_spec)
    · simp [hk]
  right_inv k := by
    classical
    by_cases hk : k ∈ Set.range j
    · simp [hk, hk.choose_spec]
    · simp [hk]

private lemma card_compl_range_eq {r n : ℕ} (j : Fin r ↪o Fin n) (hle : r ≤ n) :
    Fintype.card {l : Fin n // l ∉ Set.range j} = n - r := by
  classical
  have h := Fintype.card_congr (coordEquiv j)
  rw [Fintype.card_sum, Fintype.card_fin, Fintype.card_fin] at h
  omega

private lemma aeval_f_eq_zero (P : EssFinitePresentation K A) (a : Fin P.m) :
    MvPolynomial.aeval (R := K) P.val (P.f a) = 0 := by
  change (MvPolynomial.aeval (R := K) P.val).toRingHom (P.f a) = 0
  rw [← RingHom.mem_ker, ← P.span_range_f_eq_ker]
  exact Ideal.subset_span ⟨a, rfl⟩

private lemma barJacobiMatrix_row_sum_D (P : EssFinitePresentation K A) (a : Fin P.m) :
    ∑ c : Fin P.n, P.barJacobiMatrix a c • KaehlerDifferential.D K A (P.val c) = 0 := by
  have hD := kaehler_D_aeval_eq_sum (K := K) P.val (P.f a)
  rw [aeval_f_eq_zero P a, map_zero] at hD
  refine Eq.trans ?_ hD.symm
  refine Finset.sum_congr rfl fun c _ ↦ ?_
  rw [EssFinitePresentation.barJacobiMatrix_apply]

private lemma kaehlerSpanLocalizationAway (hminor : P.jacobiMinor i j ≠ 0) :
    ⊤ ≤ Submodule.span (Localization.Away (P.jacobiMinor i j))
      (Set.range fun l : {l : Fin P.n // l ∉ Set.range j} ↦
        KaehlerDifferential.D K (Localization.Away (P.jacobiMinor i j))
          (algebraMap A (Localization.Away (P.jacobiMinor i j)) (P.val l.1))) := by
  classical
  let B := Localization.Away (P.jacobiMinor i j)
  have : IsDomain B := isDomain_localizationAway_jacobiMinor P hminor
  let CoordIdx := {l : Fin P.n // l ∉ Set.range j}
  let v : CoordIdx → Ω[B⁄K] := fun l ↦ KaehlerDifferential.D K B (algebraMap A B (P.val l.1))
  let spanV := Submodule.span B (Set.range v)
  have : Algebra.FormallyEtale A B :=
    .of_isLocalization (M := Submonoid.powers (P.jacobiMinor i j)) (Rₘ := B)
  let eK : B ⊗[A] Ω[A⁄K] ≃ₗ[B] Ω[B⁄K] :=
    KaehlerDifferential.tensorKaehlerEquivOfFormallyEtale K A B
  have hD_gen : ∀ k : Fin P.n, KaehlerDifferential.D K B (algebraMap A B (P.val k)) ∈ spanV := by
    have hD_j : ∀ b : Fin P.jacobiRank,
        KaehlerDifferential.D K B (algebraMap A B (P.val (j b))) ∈ spanV := by
      let M : Matrix (Fin P.jacobiRank) (Fin P.jacobiRank) B :=
        (P.barJacobiMatrix.map (algebraMap A B)).submatrix i j
      have hM_det : M.det = algebraMap A B (P.jacobiMinor i j) := by
        have hM_eq : M = (algebraMap A B).mapMatrix (P.barJacobiMatrix.submatrix i j) := rfl
        rw [hM_eq, ← RingHom.map_det, ← EssFinitePresentation.jacobiMinor_def]
      have hM_unit : IsUnit M.det := hM_det ▸ IsLocalization.Away.algebraMap_isUnit _
      have hinv := Matrix.nonsing_inv_mul M hM_unit
      have hrow : ∀ a : Fin P.jacobiRank,
          ∑ b' : Fin P.jacobiRank, M a b' •
            KaehlerDifferential.D K B (algebraMap A B (P.val (j b'))) =
            - ∑ l : CoordIdx, algebraMap A B (P.barJacobiMatrix (i a) l.1) • v l := by
        intro a
        have hsum_A := barJacobiMatrix_row_sum_D P (i a)
        have hsum_B : ∑ c : Fin P.n, algebraMap A B (P.barJacobiMatrix (i a) c) •
            KaehlerDifferential.D K B (algebraMap A B (P.val c)) = 0 := by
          have hm := congrArg (KaehlerDifferential.map K K A B) hsum_A
          rw [map_sum, map_zero] at hm
          refine (Finset.sum_congr rfl fun c _ ↦ ?_).trans hm
          rw [IsScalarTower.algebraMap_smul, ← KaehlerDifferential.map_D K K A B (P.val c),
            ← (KaehlerDifferential.map K K A B).map_smul]
        have hsplit := Fintype.sum_equiv (coordEquiv j)
          (fun x ↦ algebraMap A B (P.barJacobiMatrix (i a) (coordEquiv j x)) •
            KaehlerDifferential.D K B (algebraMap A B (P.val (coordEquiv j x))))
          (fun c ↦ algebraMap A B (P.barJacobiMatrix (i a) c) •
            KaehlerDifferential.D K B (algebraMap A B (P.val c)))
          (fun _ ↦ rfl)
        rw [← hsplit, Fintype.sum_sum_type] at hsum_B
        exact eq_neg_of_add_eq_zero_left hsum_B
      intro b
      have hcomb : KaehlerDifferential.D K B (algebraMap A B (P.val (j b))) =
          ∑ a : Fin P.jacobiRank, M⁻¹ b a •
            (∑ b' : Fin P.jacobiRank, M a b' •
              KaehlerDifferential.D K B (algebraMap A B (P.val (j b')))) := by
        simp_rw [Finset.smul_sum, smul_smul]
        rw [Finset.sum_comm]
        have hcoeff : ∀ b' : Fin P.jacobiRank,
            (∑ a : Fin P.jacobiRank, M⁻¹ b a * M a b') = if b = b' then 1 else 0 := fun b' ↦ by
          have := congrFun (congrFun hinv b) b'
          simpa [Matrix.mul_apply, Matrix.one_apply] using this
        have hterm : ∀ b' : Fin P.jacobiRank,
            (∑ a : Fin P.jacobiRank, (M⁻¹ b a * M a b') •
              KaehlerDifferential.D K B (algebraMap A B (P.val (j b')))) =
              if b = b' then KaehlerDifferential.D K B (algebraMap A B (P.val (j b')))
              else 0 := fun b' ↦ by
          rw [← Finset.sum_smul, hcoeff b']
          split_ifs <;> simp
        rw [Finset.sum_congr rfl fun b' _ ↦ hterm b']
        rw [Finset.sum_eq_single b]
        · simp
        · intro b' _ hne
          exact ite_eq_right_iff.mpr fun h ↦ (hne h.symm).elim
        · intro hb
          exact (hb (Finset.mem_univ b)).elim
      rw [hcomb]
      refine Submodule.sum_mem _ fun a _ ↦ Submodule.smul_mem _ _ ?_
      rw [hrow a]
      exact Submodule.neg_mem _ (Submodule.sum_mem _ fun l _ ↦
        Submodule.smul_mem _ _ (Submodule.subset_span ⟨l, rfl⟩))
    intro k
    by_cases hk : k ∈ Set.range j
    · obtain ⟨b, rfl⟩ := hk
      exact hD_j b
    · exact Submodule.subset_span ⟨⟨k, hk⟩, rfl⟩
  intro ω _
  obtain ⟨t, rfl⟩ := eK.surjective ω
  refine TensorProduct.inductionOn (motive := fun x ↦ eK x ∈ spanV) t
    (fun b η ↦ ?_)
    (fun t₁ t₂ ih₁ ih₂ ↦ by rw [map_add]; exact add_mem ih₁ ih₂)
  have hη_span : η ∈ Submodule.span A (Set.range fun x : A ↦ KaehlerDifferential.D K A x) :=
    (KaehlerDifferential.span_range_derivation K A).symm ▸ Submodule.mem_top
  refine Submodule.span_induction (p := fun y _ ↦ eK (b ⊗ₜ[A] y) ∈ spanV)
    (fun y hy ↦ ?_) (by rw [TensorProduct.tmul_zero, map_zero]; exact Submodule.zero_mem _)
    (fun y₁ y₂ _ _ ih₁ ih₂ ↦ by
      rw [TensorProduct.tmul_add, map_add]; exact add_mem ih₁ ih₂)
    (fun a y _ ih ↦ by
      have hsm : (algebraMap A B a * b) ⊗ₜ[A] y = algebraMap A B a • (b ⊗ₜ[A] y) := by
        rw [← smul_eq_mul, ← TensorProduct.smul_tmul']
      rw [← TensorProduct.smul_tmul, Algebra.smul_def, hsm, map_smul]
      exact Submodule.smul_mem _ _ ih) hη_span
  obtain ⟨x, rfl⟩ := hy
  rw [KaehlerDifferential.tensorKaehlerEquivOfFormallyEtale_apply,
    KaehlerDifferential.mapBaseChange_tmul, KaehlerDifferential.map_D]
  have := P.isLocalization
  let A₀ := (MvPolynomial.aeval (R := K) P.val).range
  obtain ⟨⟨a₀, s₀⟩, hs₀⟩ := IsLocalization.surj P.submonoid x
  have hD_A₀ : ∀ z : A₀,
      KaehlerDifferential.D K B (algebraMap A B (algebraMap A₀ A z)) ∈ spanV := by
    rintro ⟨_, ⟨g, rfl⟩⟩
    change KaehlerDifferential.D K B
      ((IsScalarTower.toAlgHom K A B) (MvPolynomial.aeval P.val g)) ∈ spanV
    rw [← AlgHom.comp_apply, MvPolynomial.comp_aeval]
    change KaehlerDifferential.D K B (MvPolynomial.aeval (algebraMap A B ∘ P.val) g) ∈ spanV
    rw [kaehler_D_aeval_eq_sum]
    exact Submodule.sum_mem _ fun k _ ↦ Submodule.smul_mem _ _ (hD_gen k)
  have hu : IsUnit (algebraMap A B (algebraMap A₀ A s₀)) :=
    (IsLocalization.map_units A s₀).map (algebraMap A B)
  have hleib := (KaehlerDifferential.D K B).leibniz
    (algebraMap A B x) (algebraMap A B (algebraMap A₀ A s₀))
  rw [← map_mul, hs₀] at hleib
  have hD_x : KaehlerDifferential.D K B (algebraMap A B x) =
      hu.unit⁻¹ • (KaehlerDifferential.D K B (algebraMap A B (algebraMap A₀ A a₀)) -
        algebraMap A B x • KaehlerDifferential.D K B (algebraMap A B (algebraMap A₀ A s₀))) := by
    have hmul : hu.unit • KaehlerDifferential.D K B (algebraMap A B x) =
        KaehlerDifferential.D K B (algebraMap A B (algebraMap A₀ A a₀)) -
          algebraMap A B x • KaehlerDifferential.D K B (algebraMap A B (algebraMap A₀ A s₀)) := by
      rw [Units.smul_def]
      change algebraMap A B (algebraMap A₀ A s₀) • _ = _
      rw [hleib]; abel
    rw [← hmul, inv_smul_smul]
  rw [hD_x]
  exact Submodule.smul_mem _ _ (Submodule.smul_mem _ _
    (sub_mem (hD_A₀ a₀) (Submodule.smul_mem _ _ (hD_A₀ s₀))))

private lemma kaehlerLinearIndepLocalizationAway (hminor : P.jacobiMinor i j ≠ 0) :
    LinearIndependent (Localization.Away (P.jacobiMinor i j))
      (fun l : {l : Fin P.n // l ∉ Set.range j} ↦
        KaehlerDifferential.D K (Localization.Away (P.jacobiMinor i j))
          (algebraMap A (Localization.Away (P.jacobiMinor i j)) (P.val l.1))) := by
  classical
  let B := Localization.Away (P.jacobiMinor i j)
  have : IsDomain B := isDomain_localizationAway_jacobiMinor P hminor
  let CoordIdx := {l : Fin P.n // l ∉ Set.range j}
  let v : CoordIdx → Ω[B⁄K] := fun l ↦ KaehlerDifferential.D K B (algebraMap A B (P.val l.1))
  let spanV := Submodule.span B (Set.range v)
  have hsp : spanV = ⊤ := eq_top_iff.mpr (kaehlerSpanLocalizationAway P hminor)
  have hle_nz : Submonoid.powers (P.jacobiMinor i j) ≤ nonZeroDivisors A := by
    rintro x ⟨k, rfl⟩
    exact mem_nonZeroDivisors_iff_ne_zero.mpr (pow_ne_zero k hminor)
  let Q := FractionRing B
  have : Algebra.FormallyEtale B Q := .of_isLocalization (M := nonZeroDivisors B) (Rₘ := Q)
  let eBQ : Q ⊗[B] Ω[B⁄K] ≃ₗ[Q] Ω[Q⁄K] :=
    KaehlerDifferential.tensorKaehlerEquivOfFormallyEtale K B Q
  let vQ : CoordIdx → Ω[Q⁄K] := fun l ↦ KaehlerDifferential.map K K B Q (v l)
  have hspQ : ⊤ ≤ Submodule.span Q (Set.range vQ) := by
    intro ω _
    obtain ⟨t, rfl⟩ := eBQ.surjective ω
    refine TensorProduct.inductionOn (motive := fun x ↦ eBQ x ∈ Submodule.span Q (Set.range vQ))
      t (fun q η ↦ ?_) (fun t₁ t₂ ih₁ ih₂ ↦ by rw [map_add]; exact add_mem ih₁ ih₂)
    have hη : η ∈ spanV := hsp ▸ Submodule.mem_top
    refine Submodule.span_induction (p := fun y _ ↦ eBQ (q ⊗ₜ[B] y) ∈
        Submodule.span Q (Set.range vQ))
      (fun y hy ↦ ?_) (by rw [TensorProduct.tmul_zero, map_zero]; exact Submodule.zero_mem _)
      (fun y₁ y₂ _ _ ih₁ ih₂ ↦ by
        rw [TensorProduct.tmul_add, map_add]; exact add_mem ih₁ ih₂)
      (fun b y _ ih ↦ by
        have hsm : (algebraMap B Q b * q) ⊗ₜ[B] y = algebraMap B Q b • (q ⊗ₜ[B] y) := by
          rw [← smul_eq_mul, ← TensorProduct.smul_tmul']
        rw [← TensorProduct.smul_tmul, Algebra.smul_def, hsm, map_smul]
        exact Submodule.smul_mem _ _ ih) hη
    obtain ⟨l, rfl⟩ := hy
    rw [KaehlerDifferential.tensorKaehlerEquivOfFormallyEtale_apply,
      KaehlerDifferential.mapBaseChange_tmul]
    exact Submodule.smul_mem _ q (Submodule.subset_span ⟨l, rfl⟩)
  have hcard_eq : Fintype.card CoordIdx = Module.finrank Q Ω[Q⁄K] := by
    have hrank : P.jacobiRank + Module.finrank (FractionRing A) Ω[FractionRing A⁄K] = P.n :=
      jacobiRank_add_finrank_kaehler_eq P
    have heQA : FractionRing A ≃ₐ[K] Q :=
      fractionRingAlgEquivOfIsLocalization K A B (Submonoid.powers _) hle_nz
    have hfin_QA : Module.Finite (FractionRing A) Ω[FractionRing A⁄K] := by
      have := P.essFiniteType
      have := essFiniteType_fractionRing K A
      infer_instance
    have hfr_eq :
        Module.finrank (FractionRing A) Ω[FractionRing A⁄K] = Module.finrank Q Ω[Q⁄K] := by
      let _ : Algebra (FractionRing A) Q := heQA.toRingHom.toAlgebra
      have : IsScalarTower K (FractionRing A) Q :=
        .of_algebraMap_eq fun k ↦ (heQA.commutes k).symm
      have : Algebra.FormallyEtale (FractionRing A) Q :=
        .of_equiv (AlgEquiv.ofRingEquiv (f := heQA.toRingEquiv) fun _ ↦ rfl :
          FractionRing A ≃ₐ[FractionRing A] Q)
      let b₁ := Module.finBasis (FractionRing A) Ω[FractionRing A⁄K]
      let b₂ : Module.Basis (Fin (Module.finrank (FractionRing A) Ω[FractionRing A⁄K])) Q
          Ω[Q⁄K] :=
        (b₁.baseChange Q).map (KaehlerDifferential.tensorKaehlerEquivOfFormallyEtale K _ Q)
      exact ((Module.finrank_eq_card_basis b₂).trans (Fintype.card_fin _)).symm
    rw [card_compl_range_eq j (by omega), ← hfr_eq]
    omega
  have hliQ : LinearIndependent Q vQ :=
    linearIndependent_of_top_le_span_of_card_eq_finrank hspQ hcard_eq
  rw [Fintype.linearIndependent_iff]
  intro c hc l
  have hcQ : ∑ m : CoordIdx, algebraMap B Q (c m) • vQ m = 0 := by
    have hm := congrArg (KaehlerDifferential.map K K B Q) hc
    rw [map_sum, map_zero] at hm
    refine (Finset.sum_congr rfl fun m _ ↦ ?_).trans hm
    rw [IsScalarTower.algebraMap_smul, ← (KaehlerDifferential.map K K B Q).map_smul]
  have h0 := Fintype.linearIndependent_iff.mp hliQ _ hcQ l
  exact IsFractionRing.injective B Q (h0.trans (map_zero _).symm)

/-- Over the localization $B = A_{\Delta(\mathbf{i}, \mathbf{j})}$ at a nonzero maximal-rank
Jacobian minor, the differentials $d(\bar{x}_\ell)$ for $\ell \notin \mathrm{range}(\mathbf{j})$
form a $B$-basis of $\Omega_{B/K}$. -/
noncomputable def kaehlerBasisLocalizationAway (hminor : P.jacobiMinor i j ≠ 0) :
    Module.Basis {l : Fin P.n // l ∉ Set.range j} (Localization.Away (P.jacobiMinor i j))
      Ω[Localization.Away (P.jacobiMinor i j)⁄K] :=
  let _ : IsDomain (Localization.Away (P.jacobiMinor i j)) :=
    isDomain_localizationAway_jacobiMinor P hminor
  Module.Basis.mk (kaehlerLinearIndepLocalizationAway P hminor)
    (kaehlerSpanLocalizationAway P hminor)

@[simp]
theorem kaehlerBasisLocalizationAway_apply (hminor : P.jacobiMinor i j ≠ 0)
    (l : {l : Fin P.n // l ∉ Set.range j}) :
    kaehlerBasisLocalizationAway P hminor l =
      KaehlerDifferential.D K (Localization.Away (P.jacobiMinor i j))
        (algebraMap A (Localization.Away (P.jacobiMinor i j)) (P.val l.1)) := by
  unfold kaehlerBasisLocalizationAway
  exact Module.Basis.mk_apply _ _ l

end ChartConstruction

section EtaleAndSimplicity

open MvPolynomial

private lemma exists_expand_eq_of_forall_pderiv_eq_zero {K σ : Type*} [Field K] [PerfectField K]
    {g : MvPolynomial σ K} (_hg0 : g ≠ 0) (hd : ∀ l : σ, MvPolynomial.pderiv l g = 0) :
    (∃ c : K, g = MvPolynomial.C c) ∨
      ∃ (p : ℕ) (h : MvPolynomial σ K), p.Prime ∧ h ^ p = g ∧ h.totalDegree < g.totalDegree := by
  classical
  by_cases hcz : CharZero K
  · left
    exact ⟨g.coeff 0, by
      ext m
      by_cases hm : m = 0
      · simp [hm]
      · obtain ⟨l, hl⟩ := Finsupp.ne_iff.mp hm
        have hpos : 0 < m l := Nat.pos_of_ne_zero (by simpa using hl)
        let m' := m - Finsupp.single l 1
        have hm_eq : m' + Finsupp.single l 1 = m := by
          ext x
          by_cases hx : x = l
          · subst hx; simp [m', Nat.sub_add_cancel hpos]
          · simp [m', hx]
        have hm'l : m' l + 1 = m l := by
          simpa using congrArg (fun f : σ →₀ ℕ ↦ f l) hm_eq
        have hpd := congrArg (fun q : MvPolynomial σ K ↦ q.coeff m') (hd l)
        rw [MvPolynomial.coeff_pderiv, hm_eq] at hpd
        have hpd0 : g.coeff m * ((m' l + 1 : ℕ) : K) = 0 := by
          simpa [Nat.cast_add, Nat.cast_one] using hpd
        have hne0 : ((m' l + 1 : ℕ) : K) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.succ_ne_zero _)
        have hcm : g.coeff m = 0 := (mul_eq_zero.mp hpd0).resolve_right hne0
        rw [hcm, MvPolynomial.coeff_C]
        exact (ite_eq_right_iff.mpr fun h ↦ (hm h.symm).elim).symm⟩
  · obtain ⟨p, hp⟩ := CharP.exists K
    have hp_prime : p.Prime := by
      rcases CharP.char_is_prime_or_zero K p with hp' | rfl
      · exact hp'
      · exact (hcz (CharP.charP_to_charZero K)).elim
    have : Fact p.Prime := ⟨hp_prime⟩
    have : ExpChar K p := .prime hp_prime
    have hdiv : ∀ m ∈ g.support, ∀ l : σ, p ∣ m l := by
      intro m hm l
      by_contra hndvd
      have hm_ne : g.coeff m ≠ 0 := MvPolynomial.mem_support_iff.mp hm
      by_cases hml : m l = 0
      · exact hndvd (hml ▸ dvd_zero p)
      · have hpos : 0 < m l := Nat.pos_of_ne_zero hml
        let m' := m - Finsupp.single l 1
        have hm_eq : m' + Finsupp.single l 1 = m := by
          ext x
          by_cases hx : x = l
          · subst hx; simp [m', Nat.sub_add_cancel hpos]
          · simp [m', hx]
        have hm'l : m' l + 1 = m l := by
          simpa using congrArg (fun f : σ →₀ ℕ ↦ f l) hm_eq
        have hpd := congrArg (fun q : MvPolynomial σ K ↦ q.coeff m') (hd l)
        rw [MvPolynomial.coeff_pderiv, hm_eq] at hpd
        have hpd0 : g.coeff m * ((m l : ℕ) : K) = 0 := by
          simpa [← hm'l, Nat.cast_add, Nat.cast_one] using hpd
        have hcast0 : ((m l : ℕ) : K) = 0 := (mul_eq_zero.mp hpd0).resolve_left hm_ne
        exact hndvd ((CharP.cast_eq_zero_iff K p (m l)).mp hcast0)
    by_cases hgdeg0 : g.totalDegree = 0
    · left
      refine ⟨g.coeff 0, ?_⟩
      ext m
      by_cases hm : m = 0
      · simp [hm]
      · have hm_not : m ∉ g.support := by
          intro hms
          have hle := MvPolynomial.le_totalDegree hms
          obtain ⟨l, hl⟩ := Finsupp.ne_iff.mp hm
          have hpos : 0 < m l := Nat.pos_of_ne_zero (by simpa using hl)
          have hsum_pos : 0 < m.sum fun _ e ↦ e := calc
            0 < m l := hpos
            _ ≤ m.sum fun _ e ↦ e := Finset.single_le_sum (fun _ _ ↦ Nat.zero_le _)
              (Finsupp.mem_support_iff.mpr (by simpa using hl))
          omega
        rw [MvPolynomial.notMem_support_iff.mp hm_not, MvPolynomial.coeff_C]
        exact (ite_eq_right_iff.mpr fun h ↦ (hm h.symm).elim).symm
    · right
      have hdeg : 0 < g.totalDegree := Nat.pos_of_ne_zero hgdeg0
      let h₀ : MvPolynomial σ K := ∑ m ∈ g.support,
        MvPolynomial.monomial (m.mapRange (· / p) (Nat.zero_div p)) (g.coeff m)
      let h : MvPolynomial σ K := MvPolynomial.map (frobeniusEquiv K p).symm h₀
      have hexp : MvPolynomial.expand p h₀ = g := by
        rw [map_sum]
        conv_rhs => rw [MvPolynomial.as_sum g]
        refine Finset.sum_congr rfl fun m hm ↦ ?_
        have hpm : p • m.mapRange (· / p) (Nat.zero_div p) = m := by
          ext l
          simp [Nat.mul_div_cancel' (hdiv m hm l)]
        rw [MvPolynomial.expand_monomial, hpm]
      have hpow : h ^ p = g := by
        rw [← MvPolynomial.expand_eq_map_frobeniusEquiv_symm_pow p h₀, hexp]
      refine ⟨p, h, hp_prime, hpow, ?_⟩
      have htd : h.totalDegree * p = g.totalDegree := by
        calc h.totalDegree * p = (MvPolynomial.expand p h).totalDegree :=
              (MvPolynomial.totalDegree_expand h).symm
          _ = (MvPolynomial.map (frobeniusEquiv K p).symm
                (MvPolynomial.expand p h₀)).totalDegree := by
              rw [← MvPolynomial.map_expand]
          _ = (MvPolynomial.map (frobeniusEquiv K p).symm g).totalDegree := by rw [hexp]
          _ = g.totalDegree := by
              rw [MvPolynomial.totalDegree_eq, MvPolynomial.totalDegree_eq,
                MvPolynomial.support_map_of_injective _ (frobeniusEquiv K p).symm.injective]
      have hp1 : 1 < p := hp_prime.one_lt
      nlinarith

/-- Over a perfect field $K$, the complementary coordinates
$\{\bar{x}_\ell \mid \ell \notin \mathrm{range}(\mathbf{j})\}$ are algebraically independent over
$K$ in $B = A_{\Delta(\mathbf{i}, \mathbf{j})}$. -/
theorem algebraicIndependent_localizationAway_val {K A : Type*} [Field K] [PerfectField K]
    [CommRing A] [IsDomain A] [Algebra K A] (P : EssFinitePresentation K A)
    {i : Fin P.jacobiRank ↪o Fin P.m} {j : Fin P.jacobiRank ↪o Fin P.n}
    (hminor : P.jacobiMinor i j ≠ 0) :
    AlgebraicIndependent K (fun l : {l : Fin P.n // l ∉ Set.range j} ↦
      algebraMap A (Localization.Away (P.jacobiMinor i j)) (P.val l.1)) := by
  classical
  let B := Localization.Away (P.jacobiMinor i j)
  have : IsDomain B := isDomain_localizationAway_jacobiMinor P hminor
  let CoordIdx := {l : Fin P.n // l ∉ Set.range j}
  let xB : CoordIdx → B := fun l ↦ algebraMap A B (P.val l.1)
  rw [algebraicIndependent_iff_ker_eq_bot, RingHom.ker_eq_bot_iff_eq_zero]
  by_contra hne
  push Not at hne
  let S : Set ℕ := {d | ∃ g : MvPolynomial CoordIdx K, g ≠ 0 ∧ MvPolynomial.aeval xB g = 0 ∧
    g.totalDegree = d}
  have hS : S.Nonempty := by
    obtain ⟨g, hga, hg0⟩ := hne
    exact ⟨g.totalDegree, g, hg0, hga, rfl⟩
  let d₀ := sInf S
  obtain ⟨g, hg0, hga, hgdeg⟩ := Nat.sInf_mem hS
  have hD_sum : ∑ l : CoordIdx, MvPolynomial.aeval xB (MvPolynomial.pderiv l g) •
      kaehlerBasisLocalizationAway P hminor l = 0 := by
    let eCoord : CoordIdx ≃ Fin (Fintype.card CoordIdx) := Fintype.equivFin CoordIdx
    have hD_g : KaehlerDifferential.D K B (MvPolynomial.aeval xB g) = 0 := by
      rw [show MvPolynomial.aeval xB g = 0 from hga, map_zero]
    have hchain : ∀ q : MvPolynomial CoordIdx K,
        KaehlerDifferential.D K B (MvPolynomial.aeval xB q) =
          ∑ l : CoordIdx, MvPolynomial.aeval xB (MvPolynomial.pderiv l q) •
            KaehlerDifferential.D K B (xB l) := by
      intro q
      have hsub := kaehler_D_aeval_eq_sum (K := K) (xB ∘ eCoord.symm)
        (MvPolynomial.rename eCoord q)
      have h1 : MvPolynomial.aeval (xB ∘ eCoord.symm) (MvPolynomial.rename eCoord q) =
          MvPolynomial.aeval xB q := by
        rw [MvPolynomial.aeval_rename]
        congr 1; ext l; simp
      rw [h1] at hsub
      rw [hsub]
      refine (Fintype.sum_equiv eCoord
        (fun l : CoordIdx ↦ MvPolynomial.aeval xB (MvPolynomial.pderiv l q) •
          KaehlerDifferential.D K B (xB l))
        (fun a : Fin (Fintype.card CoordIdx) ↦
          MvPolynomial.aeval (xB ∘ eCoord.symm)
            (MvPolynomial.pderiv a (MvPolynomial.rename eCoord q)) •
            KaehlerDifferential.D K B ((xB ∘ eCoord.symm) a))
        fun l ↦ ?_).symm
      simp only [Function.comp_apply, eCoord.symm_apply_apply]
      rw [MvPolynomial.pderiv_rename eCoord.injective, MvPolynomial.aeval_rename]
      congr 2
      ext x
      simp [eCoord.symm_apply_apply]
    rw [hchain g] at hD_g
    refine (Finset.sum_congr rfl fun l _ ↦ ?_).trans hD_g
    rw [kaehlerBasisLocalizationAway_apply P hminor l]
  have hpderiv_eval : ∀ l : CoordIdx, MvPolynomial.aeval xB (MvPolynomial.pderiv l g) = 0 :=
    fun l ↦ (Fintype.linearIndependent_iff.mp
      (kaehlerBasisLocalizationAway P hminor).linearIndependent) _ hD_sum l
  have hpderiv_zero : ∀ l : CoordIdx, MvPolynomial.pderiv l g = 0 := by
    intro l
    by_contra hpd0
    have hlt := MvPolynomial.totalDegree_pderiv_lt hpd0
    have hmem : (MvPolynomial.pderiv l g).totalDegree ∈ S :=
      ⟨MvPolynomial.pderiv l g, hpd0, hpderiv_eval l, rfl⟩
    have hle := Nat.sInf_le hmem
    omega
  rcases exists_expand_eq_of_forall_pderiv_eq_zero hg0 hpderiv_zero with
    ⟨c, rfl⟩ | ⟨p, h, hp_prime, hpow, hlt⟩
  · have hc0 : algebraMap K B c = 0 := by simpa using hga
    have hcinj : Function.Injective (algebraMap K B) := RingHom.injective (algebraMap K B)
    exact hg0 (by rw [hcinj (hc0.trans (map_zero _).symm), map_zero])
  · have hha0 : MvPolynomial.aeval xB h ^ p = 0 := by
      rw [← map_pow, hpow, hga]
    have hha : MvPolynomial.aeval xB h = 0 := eq_zero_of_pow_eq_zero hha0
    have hh0 : h ≠ 0 := by
      intro hh
      rw [hh, zero_pow hp_prime.ne_zero] at hpow
      exact hg0 hpow.symm
    have hle : d₀ ≤ h.totalDegree := Nat.sInf_le ⟨h, hh0, hha, rfl⟩
    omega

private lemma algHom_mvPolynomial_localizationAway_injective {K A : Type*} [Field K]
    [PerfectField K] [CommRing A] [IsDomain A] [Algebra K A] (P : EssFinitePresentation K A)
    {i : Fin P.jacobiRank ↪o Fin P.m} {j : Fin P.jacobiRank ↪o Fin P.n}
    (hminor : P.jacobiMinor i j ≠ 0) :
    Function.Injective (MvPolynomial.aeval (R := K) fun l : {l : Fin P.n // l ∉ Set.range j} ↦
      algebraMap A (Localization.Away (P.jacobiMinor i j)) (P.val l.1)) :=
  algebraicIndependent_iff_injective_aeval.mp
    (algebraicIndependent_localizationAway_val P hminor)

private lemma coordEquiv_symm_inl {r n : ℕ} (j : Fin r ↪o Fin n) (b : Fin r) :
    (coordEquiv j).symm (j b) = Sum.inl b := by
  have hb : (coordEquiv j) (Sum.inl b) = j b := rfl
  exact (coordEquiv j).symm_apply_eq.mpr hb.symm

private lemma coordEquiv_symm_inr {r n : ℕ} (j : Fin r ↪o Fin n)
    (l : {k : Fin n // k ∉ Set.range j}) :
    (coordEquiv j).symm l.1 = Sum.inr l := by
  have hl : (coordEquiv j) (Sum.inr l) = l.1 := rfl
  exact (coordEquiv j).symm_apply_eq.mpr hl.symm

private lemma injective_of_formallyEtale_atPrime {R₀ R_ci S : Type*} [CommRing R₀] [IsDomain R₀]
    [CommRing R_ci] [Algebra R₀ R_ci] [Algebra.FormallyEtale R₀ R_ci]
    [Algebra.EssFiniteType R₀ R_ci] (p_ci : Ideal R_ci) [p_ci.IsPrime]
    [IsDomain (Localization.AtPrime p_ci)] [CommRing S] [IsDomain S]
    (f_loc : Localization.AtPrime p_ci →+* S) (g_R₀S : R₀ →+* S)
    (hinj_R₀S : Function.Injective g_R₀S)
    (hf_R₀ : ∀ r : R₀,
      f_loc (algebraMap R_ci (Localization.AtPrime p_ci) (algebraMap R₀ R_ci r)) = g_R₀S r) :
    Function.Injective f_loc := by
  let D := Localization.AtPrime p_ci
  let M₀ : Submonoid R₀ := nonZeroDivisors R₀
  let g_R₀D : R₀ →+* D := (algebraMap R_ci D).comp (algebraMap R₀ R_ci)
  let M_D : Submonoid D := M₀.map g_R₀D
  let M_S : Submonoid S := M₀.map g_R₀S
  let D₀ := Localization M_D
  let S₀ := Localization M_S
  have hMD_nz : M_D ≤ nonZeroDivisors D := by
    rintro _ ⟨r, hr, rfl⟩
    rw [mem_nonZeroDivisors_iff_ne_zero]
    intro h0
    have hf0 : f_loc (g_R₀D r) = 0 := by rw [h0, map_zero]
    rw [show f_loc (g_R₀D r) = g_R₀S r from hf_R₀ r] at hf0
    exact (mem_nonZeroDivisors_iff_ne_zero.mp hr) (hinj_R₀S (hf0.trans (map_zero _).symm))
  have hdom_D₀ : IsDomain D₀ :=
    IsLocalization.isDomain_of_le_nonZeroDivisors D₀ hMD_nz
  let K₀ := FractionRing R₀
  let liftK₀D₀ : K₀ →+* D₀ := IsLocalization.lift (M := M₀) (P := D₀)
    (g := (algebraMap D D₀).comp g_R₀D) (fun y ↦
      IsLocalization.map_units (M := M_D) D₀ ⟨g_R₀D y.1, ⟨y.1, y.2, rfl⟩⟩)
  let _ : Algebra K₀ D₀ := liftK₀D₀.toAlgebra
  let R_ci0 := Localization (M₀.map (algebraMap R₀ R_ci))
  let _ : Algebra K₀ R_ci0 :=
    (IsLocalization.map R_ci0 (algebraMap R₀ R_ci) (M₀.le_comap_map)).toAlgebra
  let _ : IsScalarTower R₀ K₀ R_ci0 := .of_algebraMap_eq fun r ↦ by
    rw [IsScalarTower.algebraMap_apply R₀ R_ci R_ci0]
    change algebraMap R_ci R_ci0 (algebraMap R₀ R_ci r) =
      (IsLocalization.map R_ci0 (algebraMap R₀ R_ci) (M₀.le_comap_map)) (algebraMap R₀ K₀ r)
    exact (IsLocalization.map_eq _ r).symm
  have het_K₀_Rci0 : Algebra.FormallyEtale K₀ R_ci0 :=
    Algebra.FormallyEtale.localization_base M₀ (Sₘ := R_ci0)
  have hess_K₀_Rci0 : Algebra.EssFiniteType K₀ R_ci0 :=
    Algebra.EssFiniteType.of_comp R₀ K₀ R_ci0
  have hfin_K₀_Rci0 : Module.Finite K₀ R_ci0 :=
    Algebra.FormallyUnramified.finite_of_free K₀ R_ci0
  have halg_K₀_Rci0 : Algebra.IsAlgebraic K₀ R_ci0 :=
    Algebra.IsAlgebraic.of_finite K₀ R_ci0
  let liftRci0D₀ : R_ci0 →+* D₀ := IsLocalization.lift
    (M := M₀.map (algebraMap R₀ R_ci)) (P := D₀)
    (g := (algebraMap D D₀).comp (algebraMap R_ci D)) (by
      rintro ⟨_, ⟨r, hr, rfl⟩⟩
      exact IsLocalization.map_units (M := M_D) D₀ ⟨g_R₀D r, ⟨r, hr, rfl⟩⟩)
  have hlift_K₀ : ∀ k : K₀, liftRci0D₀ (algebraMap K₀ R_ci0 k) = liftK₀D₀ k := by
    intro k
    obtain ⟨⟨r, m⟩, hm⟩ := IsLocalization.surj M₀ k
    have hu_m : IsUnit (liftK₀D₀ (algebraMap R₀ K₀ m.1)) := by
      rw [IsLocalization.lift_eq]
      exact IsLocalization.map_units (M := M_D) D₀ ⟨g_R₀D m.1, ⟨m.1, m.2, rfl⟩⟩
    apply hu_m.mul_right_cancel
    have h1 : algebraMap K₀ R_ci0 k * algebraMap K₀ R_ci0 (algebraMap R₀ K₀ m.1) =
        algebraMap K₀ R_ci0 (algebraMap R₀ K₀ r) := by
      rw [← map_mul, hm]
    have h2 : liftK₀D₀ k * liftK₀D₀ (algebraMap R₀ K₀ m.1) =
        liftK₀D₀ (algebraMap R₀ K₀ r) := by
      rw [← map_mul, hm]
    have hR₀ : ∀ x : R₀, liftRci0D₀ (algebraMap K₀ R_ci0 (algebraMap R₀ K₀ x)) =
        liftK₀D₀ (algebraMap R₀ K₀ x) := fun x ↦ by
      rw [← IsScalarTower.algebraMap_apply R₀ K₀ R_ci0,
        IsScalarTower.algebraMap_apply R₀ R_ci R_ci0]
      dsimp [liftRci0D₀, liftK₀D₀]
      rw [IsLocalization.lift_eq, IsLocalization.lift_eq]
      rfl
    calc liftRci0D₀ (algebraMap K₀ R_ci0 k) * liftK₀D₀ (algebraMap R₀ K₀ m.1)
        = liftRci0D₀ (algebraMap K₀ R_ci0 k) *
            liftRci0D₀ (algebraMap K₀ R_ci0 (algebraMap R₀ K₀ m.1)) := by rw [hR₀ m.1]
      _ = liftRci0D₀ (algebraMap K₀ R_ci0 (algebraMap R₀ K₀ r)) := by rw [← map_mul, h1]
      _ = liftK₀D₀ (algebraMap R₀ K₀ r) := hR₀ r
      _ = liftK₀D₀ k * liftK₀D₀ (algebraMap R₀ K₀ m.1) := h2.symm
  let g_ci_D₀ : R_ci0 →ₐ[K₀] D₀ :=
    { liftRci0D₀ with commutes' := hlift_K₀ }
  have halg_K₀_D₀ : Algebra.IsAlgebraic K₀ D₀ := by
    refine ⟨fun z ↦ ?_⟩
    obtain ⟨⟨d, m⟩, hm⟩ := IsLocalization.surj M_D z
    obtain ⟨⟨x, s⟩, hs⟩ := IsLocalization.surj p_ci.primeCompl d
    obtain ⟨r, hr, hmr⟩ := m.2
    have hm_eq : algebraMap D D₀ m.1 = algebraMap K₀ D₀ (algebraMap R₀ K₀ r) := by
      change algebraMap D D₀ m.1 = liftK₀D₀ (algebraMap R₀ K₀ r)
      dsimp [liftK₀D₀]
      rw [IsLocalization.lift_eq]
      exact congrArg (algebraMap D D₀) hmr.symm
    have hx_alg : IsAlgebraic K₀ (g_ci_D₀ (algebraMap R_ci R_ci0 x)) :=
      (halg_K₀_Rci0.1 (algebraMap R_ci R_ci0 x)).algHom g_ci_D₀
    have hs_alg : IsAlgebraic K₀ (g_ci_D₀ (algebraMap R_ci R_ci0 s.1)) :=
      (halg_K₀_Rci0.1 (algebraMap R_ci R_ci0 s.1)).algHom g_ci_D₀
    have hgx : g_ci_D₀ (algebraMap R_ci R_ci0 x) = algebraMap D D₀ (algebraMap R_ci D x) := by
      change liftRci0D₀ (algebraMap R_ci R_ci0 x) = _
      dsimp [liftRci0D₀]
      rw [IsLocalization.lift_eq]; rfl
    have hgs : g_ci_D₀ (algebraMap R_ci R_ci0 s.1) =
        algebraMap D D₀ (algebraMap R_ci D s.1) := by
      change liftRci0D₀ (algebraMap R_ci R_ci0 s.1) = _
      dsimp [liftRci0D₀]
      rw [IsLocalization.lift_eq]; rfl
    rw [hgx] at hx_alg
    rw [hgs] at hs_alg
    have hu_sD₀ : IsUnit (algebraMap D D₀ (algebraMap R_ci D s.1)) :=
      (IsLocalization.map_units D s).map (algebraMap D D₀)
    let _ := hu_sD₀.invertible
    have hd_eq : algebraMap D D₀ d =
        algebraMap D D₀ (algebraMap R_ci D x) * ⅟(algebraMap D D₀ (algebraMap R_ci D s.1)) := by
      apply hu_sD₀.mul_right_cancel
      rw [mul_assoc, invOf_mul_self, mul_one, ← map_mul, hs]
    have hd_alg : IsAlgebraic K₀ (algebraMap D D₀ d) := by
      rw [hd_eq]
      exact hx_alg.mul hs_alg.invOf
    have hu_mD₀ : IsUnit (algebraMap D D₀ m.1) := IsLocalization.map_units D₀ m
    let _ := hu_mD₀.invertible
    have hz_eq : z = algebraMap D D₀ d * ⅟(algebraMap D D₀ m.1) := by
      apply hu_mD₀.mul_right_cancel
      rw [mul_assoc, invOf_mul_self, mul_one, hm]
    rw [hz_eq]
    refine hd_alg.mul ?_
    apply IsAlgebraic.invOf
    rw [hm_eq]
    exact isAlgebraic_algebraMap _
  have hint_K₀_D₀ : Algebra.IsIntegral K₀ D₀ := Algebra.IsAlgebraic.isIntegral
  have hfield_D₀ : IsField D₀ :=
    isField_of_isIntegral_of_isField' (Field.toIsField K₀)
  have hMS_nz : M_S ≤ nonZeroDivisors S := by
    rintro _ ⟨r, hr, rfl⟩
    rw [mem_nonZeroDivisors_iff_ne_zero]
    intro h0
    exact (mem_nonZeroDivisors_iff_ne_zero.mp hr) (hinj_R₀S (h0.trans (map_zero _).symm))
  have _ : IsDomain S₀ := IsLocalization.isDomain_of_le_nonZeroDivisors S₀ hMS_nz
  let f₀ : D₀ →+* S₀ := IsLocalization.map (M := M_D) (T := M_S) S₀ f_loc (by
    rintro _ ⟨r, hr, rfl⟩
    exact ⟨r, hr, (hf_R₀ r).symm⟩)
  let _ := hfield_D₀.toField
  have _ : IsSimpleRing D₀ := DivisionRing.isSimpleRing D₀
  have hf₀_inj : Function.Injective f₀ := RingHom.injective f₀
  intro d₁ d₂ hd
  have h0 : algebraMap D D₀ d₁ = algebraMap D D₀ d₂ := hf₀_inj (by
    rw [IsLocalization.map_eq, IsLocalization.map_eq, hd])
  exact IsLocalization.injective D₀ hMD_nz h0

/-- For a non-singular maximal-rank Jacobian minor $\Delta(\mathbf{i}, \mathbf{j}) \neq 0$ of an
`EssFinitePresentation K A` over a perfect field $K$, the localization $B = A_\Delta$ is regular,
formally smooth over $K$, formally étale over the polynomial ring $R_0 = K[x_\ell : \ell \notin
\mathbf{j}]$, and algebraic over $R_0$ on fraction fields. -/
theorem localizationAway_chart_properties {K A : Type*} [Field K] [PerfectField K]
    [CommRing A] [IsDomain A] [Algebra K A] (P : EssFinitePresentation K A)
    {i : Fin P.jacobiRank ↪o Fin P.m} {j : Fin P.jacobiRank ↪o Fin P.n}
    (hminor : P.jacobiMinor i j ≠ 0) :
    let B := Localization.Away (P.jacobiMinor i j)
    let CoordIdx := {l : Fin P.n // l ∉ Set.range j}
    let φ : MvPolynomial CoordIdx K →ₐ[K] B :=
      MvPolynomial.aeval fun l : CoordIdx ↦ algebraMap A B (P.val l.1)
    let _ : Algebra (MvPolynomial CoordIdx K) B := φ.toAlgebra
    IsRegularRing B ∧ Algebra.FormallySmooth K B ∧
      Algebra.FormallyEtale (MvPolynomial CoordIdx K) B ∧
      Algebra.IsAlgebraic (MvPolynomial CoordIdx K) (FractionRing B) := by
  classical
  intro B CoordIdx φ _
  have : IsDomain B := isDomain_localizationAway_jacobiMinor P hminor
  have hinj_φ : Function.Injective φ :=
    algHom_mvPolynomial_localizationAway_injective P hminor
  let R₀ := MvPolynomial CoordIdx K
  let eSum : MvPolynomial (Fin P.n) K ≃ₐ[K] MvPolynomial (Fin P.jacobiRank) R₀ :=
    (MvPolynomial.renameEquiv K (coordEquiv j).symm).trans
      (MvPolynomial.sumAlgEquiv K (Fin P.jacobiRank) CoordIdx)
  let v : Fin P.jacobiRank → MvPolynomial (Fin P.jacobiRank) R₀ := fun a ↦ eSum (P.f (i a))
  let I_v : Ideal (MvPolynomial (Fin P.jacobiRank) R₀) := Ideal.span (Set.range v)
  let R_ci_base := MvPolynomial (Fin P.jacobiRank) R₀ ⧸ I_v
  let P_pres : Algebra.PreSubmersivePresentation R₀ R_ci_base (Fin P.jacobiRank)
      (Fin P.jacobiRank) :=
    Algebra.PreSubmersivePresentation.naive (R := R₀) (v := v) id Function.injective_id
  let R_ci := Localization.Away P_pres.jacobian
  have hdim0 : P_pres.dimension = 0 := by
    simp [Algebra.Presentation.dimension]
  have hstd : Algebra.IsStandardSmoothOfRelativeDimension 0 R₀ R_ci :=
    hdim0 ▸ P_pres.isStandardSmoothOfRelativeDimension_localizationAway R_ci
  have het_ci : Algebra.Etale R₀ R_ci :=
    Algebra.Etale.iff_isStandardSmoothOfRelativeDimension_zero.mpr hstd
  have hsm_ci : Algebra.Smooth R₀ R_ci := inferInstance
  have hreg_R0 : IsRegularRing R₀ :=
    MvPolynomial.isRegularRing_of_isRegularRing K
  have hreg_ci : IsRegularRing R_ci :=
    TauCeti.IsRegularRing.of_smooth (R := R₀) (S := R_ci)
  have hnoeth_ci : IsNoetherianRing R_ci := inferInstance
  -- Canonical map `MvPolynomial (Fin P.n) K →ₐ[K] B`
  let ψ_pol : MvPolynomial (Fin P.n) K →ₐ[K] B :=
    MvPolynomial.aeval fun k ↦ algebraMap A B (P.val k)
  let A₀ := (MvPolynomial.aeval (R := K) P.val).range
  have := P.isLocalization
  -- `MvPolynomial (Fin P.jacobiRank) R₀ →ₐ[R₀] B` sending `X b` to `val (j b)`
  let χ : MvPolynomial (Fin P.jacobiRank) R₀ →ₐ[R₀] B :=
    MvPolynomial.aeval fun b : Fin P.jacobiRank ↦ algebraMap A B (P.val (j b))
  have hχ_comp : ∀ g : MvPolynomial (Fin P.n) K, χ (eSum g) = ψ_pol g := by
    intro g
    have hcomp_eq : χ.toRingHom.comp eSum.toRingHom = ψ_pol.toRingHom := by
      apply MvPolynomial.ringHom_ext
      · intro k
        change χ (eSum (C k)) = ψ_pol (C k)
        have heC : eSum (C k) = algebraMap K (MvPolynomial (Fin P.jacobiRank) R₀) k := by
          change eSum (algebraMap K (MvPolynomial (Fin P.n) K) k) = _
          exact eSum.commutes k
        rw [heC, IsScalarTower.algebraMap_apply K R₀ (MvPolynomial (Fin P.jacobiRank) R₀),
          AlgHom.commutes, ← IsScalarTower.algebraMap_apply K R₀ B]
        change algebraMap K B k = ψ_pol (C k)
        rw [MvPolynomial.aeval_C]
      · intro k
        change χ (sumAlgEquiv K (Fin P.jacobiRank) CoordIdx
          (renameEquiv K (coordEquiv j).symm (X k))) = ψ_pol (X k)
        rw [renameEquiv_apply, rename_X]
        by_cases hk : k ∈ Set.range j
        · obtain ⟨b, rfl⟩ := hk
          rw [coordEquiv_symm_inl, sumAlgEquiv_X_inl]
          simp [χ, ψ_pol]
        · rw [coordEquiv_symm_inr j ⟨k, hk⟩, sumAlgEquiv_X_inr]
          have hCX : C (X ⟨k, hk⟩ : R₀) =
              algebraMap R₀ (MvPolynomial (Fin P.jacobiRank) R₀) (X ⟨k, hk⟩) := rfl
          rw [hCX, AlgHom.commutes]
          change φ (X ⟨k, hk⟩) = ψ_pol (X k)
          simp [φ, ψ_pol]
    exact RingHom.congr_fun hcomp_eq g
  have hker_v : ∀ a : Fin P.jacobiRank, χ (v a) = 0 := fun a ↦ by
    change χ (eSum (P.f (i a))) = 0
    rw [hχ_comp]
    have ha0 : MvPolynomial.aeval (R := K) P.val (P.f (i a)) = 0 := aeval_f_eq_zero P (i a)
    have hψ_eq : ψ_pol (P.f (i a)) = algebraMap A B (MvPolynomial.aeval (R := K) P.val
        (P.f (i a))) := by
      change ψ_pol (P.f (i a)) = (IsScalarTower.toAlgHom K A B) (MvPolynomial.aeval P.val
        (P.f (i a)))
      rw [MvPolynomial.comp_aeval_apply]
      rfl
    rw [hψ_eq, ha0, map_zero]
  have hIv_le : I_v ≤ RingHom.ker χ.toRingHom := Ideal.span_le.mpr fun _ ⟨a, ha⟩ ↦
    ha ▸ hker_v a
  -- Induced algebra hom `R_ci_base →ₐ[R₀] B`
  let π_base : R_ci_base →ₐ[R₀] B := Ideal.Quotient.liftₐ I_v χ fun _ hx ↦ hIv_le hx
  have hπ_base_jac : π_base P_pres.jacobian = algebraMap A B (P.jacobiMinor i j) := by
    rw [Algebra.PreSubmersivePresentation.jacobian_eq_jacobiMatrix_det]
    have hdet : π_base (algebraMap P_pres.Ring R_ci_base P_pres.jacobiMatrix.det) =
        ((π_base.comp (Ideal.Quotient.mkₐ R₀ I_v)).mapMatrix P_pres.jacobiMatrix).det := by
      change π_base (Ideal.Quotient.mk I_v P_pres.jacobiMatrix.det) = _
      rw [← Ideal.Quotient.mkₐ_eq_mk R₀ I_v, ← AlgHom.comp_apply, AlgHom.map_det]
    rw [hdet]
    have hcomp_mk : π_base.comp (Ideal.Quotient.mkₐ R₀ I_v) = χ := by
      ext b
      change Ideal.Quotient.liftₐ I_v χ (fun _ hx ↦ hIv_le hx) (Ideal.Quotient.mk I_v (X b)) =
        χ (X b)
      rfl
    rw [hcomp_mk]
    have hmat : χ.mapMatrix P_pres.jacobiMatrix =
        ((P.barJacobiMatrix.map (algebraMap A B)).submatrix i j).transpose := by
      ext a b
      simp only [AlgHom.mapMatrix_apply, Matrix.map_apply, Matrix.transpose_apply,
        Matrix.submatrix_apply]
      have hjm : P_pres.jacobiMatrix a b = (v b).pderiv a :=
        Algebra.PreSubmersivePresentation.jacobiMatrix_naive id Function.injective_id _ _ a b
      change χ (P_pres.jacobiMatrix a b) = algebraMap A B (P.barJacobiMatrix (i b) (j a))
      rw [hjm]
      have hpder : (v b).pderiv a = eSum ((P.f (i b)).pderiv (j a)) := by
        change ((sumAlgEquiv K (Fin P.jacobiRank) CoordIdx)
          ((renameEquiv K (coordEquiv j).symm) (P.f (i b)))).pderiv a =
          (sumAlgEquiv K (Fin P.jacobiRank) CoordIdx)
            ((renameEquiv K (coordEquiv j).symm) ((P.f (i b)).pderiv (j a)))
        rw [MvPolynomial.pderiv_sumAlgEquiv, renameEquiv_apply, renameEquiv_apply,
          ← coordEquiv_symm_inl j a, MvPolynomial.pderiv_rename (coordEquiv j).symm.injective]
      rw [hpder, hχ_comp]
      have hψ_pder : ψ_pol ((P.f (i b)).pderiv (j a)) =
          algebraMap A B (MvPolynomial.aeval (R := K) P.val ((P.f (i b)).pderiv (j a))) := by
        change ψ_pol _ = (IsScalarTower.toAlgHom K A B) (MvPolynomial.aeval P.val _)
        rw [MvPolynomial.comp_aeval_apply]; rfl
      rw [hψ_pder, EssFinitePresentation.barJacobiMatrix_apply]
    rw [hmat, Matrix.det_transpose]
    change ((algebraMap A B).mapMatrix (P.barJacobiMatrix.submatrix i j)).det = _
    rw [← RingHom.map_det, ← EssFinitePresentation.jacobiMinor_def]
  have hunit_jac : IsUnit (π_base P_pres.jacobian) := by
    rw [hπ_base_jac]
    exact IsLocalization.Away.algebraMap_isUnit (P.jacobiMinor i j)
  -- Lift `π_base` to `π : R_ci →ₐ[R₀] B`
  let π_ring : R_ci →+* B := IsLocalization.Away.lift P_pres.jacobian hunit_jac
  let π : R_ci →ₐ[R₀] B :=
    { π_ring with
      commutes' := fun r₀ ↦ by
        rw [IsScalarTower.algebraMap_apply R₀ R_ci_base R_ci]
        change IsLocalization.Away.lift P_pres.jacobian hunit_jac
          (algebraMap R_ci_base R_ci (algebraMap R₀ R_ci_base r₀)) = _
        rw [IsLocalization.Away.lift_eq]
        exact π_base.commutes r₀ }
  have hπ_eSum : ∀ g : MvPolynomial (Fin P.n) K,
      π (algebraMap R_ci_base R_ci (Ideal.Quotient.mk I_v (eSum g))) = ψ_pol g := fun g ↦ by
    change IsLocalization.Away.lift P_pres.jacobian hunit_jac
      (algebraMap R_ci_base R_ci (Ideal.Quotient.mk I_v (eSum g))) = _
    rw [IsLocalization.Away.lift_eq]
    change χ (eSum g) = ψ_pol g
    exact hχ_comp g
  have hψ_aeval : ∀ g : MvPolynomial (Fin P.n) K,
      ψ_pol g = algebraMap A B (MvPolynomial.aeval (R := K) P.val g) := fun g ↦ by
    change ψ_pol g = (IsScalarTower.toAlgHom K A B) (MvPolynomial.aeval P.val g)
    rw [MvPolynomial.comp_aeval_apply]; rfl
  -- Prove that for every prime `q` of `B`, `(R_ci)_{π⁻¹ q} ≃+* B_q`.
  have hB_loc_prime : ∀ (q : Ideal B) [q.IsPrime],
      Function.Bijective (Localization.localRingHom (q.comap π.toRingHom) q π.toRingHom rfl) := by
    intro q hq
    let p_ci := q.comap π.toRingHom
    let D := Localization.AtPrime p_ci
    let S := Localization.AtPrime q
    let f_loc : D →+* S := Localization.localRingHom p_ci q π.toRingHom rfl
    have hmap_jac : π (algebraMap R_ci_base R_ci P_pres.jacobian) =
        algebraMap A B (P.jacobiMinor i j) := by
      change IsLocalization.Away.lift P_pres.jacobian hunit_jac
        (algebraMap R_ci_base R_ci P_pres.jacobian) = _
      rw [IsLocalization.Away.lift_eq]
      exact hπ_base_jac
    have hf_surj : Function.Surjective f_loc := by
      have hA₀_mem : ∀ a₀ : A₀,
          ∃ d : D, f_loc d = algebraMap B S (algebraMap A B (algebraMap A₀ A a₀)) := by
        intro a₀
        obtain ⟨g, hg⟩ := (MvPolynomial.aeval (R := K) P.val).rangeRestrict_surjective a₀
        have hg' : MvPolynomial.aeval (R := K) P.val g = algebraMap A₀ A a₀ :=
          congrArg Subtype.val hg
        refine ⟨algebraMap R_ci D (algebraMap R_ci_base R_ci (Ideal.Quotient.mk I_v (eSum g))), ?_⟩
        rw [Localization.localRingHom_to_map]
        change algebraMap B S (π ((algebraMap R_ci_base R_ci) (Ideal.Quotient.mk I_v (eSum g)))) =
          algebraMap B S (algebraMap A B (algebraMap A₀ A a₀))
        rw [hπ_eSum, hψ_aeval, hg']
      have hB_mem : ∀ b : B, ∃ d : D, f_loc d = algebraMap B S b := by
        intro b
        obtain ⟨⟨a, m⟩, hm⟩ := IsLocalization.surj (Submonoid.powers (P.jacobiMinor i j)) b
        obtain ⟨k, hmk⟩ := m.2
        have hm_eq : b * algebraMap A B (P.jacobiMinor i j ^ k) = algebraMap A B a := by
          simpa [hmk] using hm
        obtain ⟨⟨a₁, s₁⟩, hs₁⟩ := IsLocalization.surj P.submonoid a
        have hb_eq : b * (algebraMap A B (P.jacobiMinor i j) ^ k *
            algebraMap A B (algebraMap A₀ A s₁.1)) =
            algebraMap A B (algebraMap A₀ A a₁) := by
          calc b * (algebraMap A B (P.jacobiMinor i j) ^ k *
                algebraMap A B (algebraMap A₀ A s₁.1))
              = (b * algebraMap A B (P.jacobiMinor i j ^ k)) *
                  algebraMap A B (algebraMap A₀ A s₁.1) := by rw [map_pow]; ring
            _ = algebraMap A B a * algebraMap A B (algebraMap A₀ A s₁.1) := by rw [hm_eq]
            _ = algebraMap A B (algebraMap A₀ A a₁) := by rw [← map_mul, hs₁]
        obtain ⟨g_s, hg_s⟩ := (MvPolynomial.aeval (R := K) P.val).rangeRestrict_surjective s₁.1
        have hg_s' : MvPolynomial.aeval (R := K) P.val g_s = algebraMap A₀ A s₁.1 :=
          congrArg Subtype.val hg_s
        let r_s : R_ci := algebraMap R_ci_base R_ci (Ideal.Quotient.mk I_v (eSum g_s))
        have hr_s : π r_s = algebraMap A B (algebraMap A₀ A s₁.1) := by
          rw [hπ_eSum, hψ_aeval, hg_s']
        let denom_ci : R_ci := algebraMap R_ci_base R_ci P_pres.jacobian ^ k * r_s
        have hden_img : π denom_ci =
            algebraMap A B (P.jacobiMinor i j) ^ k * algebraMap A B (algebraMap A₀ A s₁.1) := by
          rw [map_mul, map_pow, hr_s, hmap_jac]
        have hu_den : IsUnit (π denom_ci) := hden_img ▸
          ((IsLocalization.Away.algebraMap_isUnit (P.jacobiMinor i j)).pow k).mul
            ((IsLocalization.map_units A s₁).map (algebraMap A B))
        have hdenom_not : denom_ci ∈ p_ci.primeCompl := fun hmem ↦
          hq.ne_top (q.eq_top_of_isUnit_mem hmem hu_den)
        obtain ⟨d_a₁, hd_a₁⟩ := hA₀_mem a₁
        refine ⟨d_a₁ * IsLocalization.mk' D 1 ⟨denom_ci, hdenom_not⟩, ?_⟩
        have hden_S_unit : IsUnit (algebraMap B S (π denom_ci)) := hu_den.map (algebraMap B S)
        apply hden_S_unit.mul_right_cancel
        rw [map_mul, hd_a₁, mul_assoc]
        have hinv : f_loc (IsLocalization.mk' D 1 ⟨denom_ci, hdenom_not⟩) *
            algebraMap B S (π denom_ci) = 1 := by
          have hf_den : algebraMap B S (π denom_ci) = f_loc (algebraMap R_ci D denom_ci) := by
            change (algebraMap B S) (π.toRingHom denom_ci) =
              f_loc (algebraMap R_ci D denom_ci)
            exact (Localization.localRingHom_to_map p_ci q π.toRingHom rfl denom_ci).symm
          rw [hf_den, ← map_mul, IsLocalization.mk'_spec, map_one, map_one]
        rw [hinv, mul_one, ← map_mul, hden_img, hb_eq]
      intro s
      obtain ⟨⟨b, t⟩, ht⟩ := IsLocalization.surj q.primeCompl s
      obtain ⟨d_b, hd_b⟩ := hB_mem b
      obtain ⟨d_t, hd_t⟩ := hB_mem t.1
      have hd_t_unit : IsUnit d_t := by
        have : IsLocalHom f_loc := Localization.isLocalHom_localRingHom p_ci q π.toRingHom rfl
        exact isUnit_of_map_unit f_loc d_t (hd_t ▸ IsLocalization.map_units S t)
      refine ⟨d_b * hd_t_unit.unit⁻¹.1, ?_⟩
      apply (IsLocalization.map_units S t).mul_right_cancel
      rw [map_mul, mul_assoc, hd_b]
      have h1 : f_loc hd_t_unit.unit⁻¹.1 * algebraMap B S t.1 = 1 := by
        have hdt_inv : hd_t_unit.unit⁻¹.1 * d_t = 1 := by
          nth_rw 2 [← hd_t_unit.unit_spec]
          exact hd_t_unit.unit.inv_mul
        rw [← hd_t, ← map_mul, hdt_inv, map_one]
      rw [h1, mul_one, ht]
    have hreg_D : IsRegularLocalRing D := by
      have := hreg_ci
      exact (isRegularRing_iff.mp hreg_ci) p_ci
    have hdom_D : IsDomain D := TauCeti.IsRegularLocalRing.isDomain
    have hdom_S : IsDomain S := IsLocalization.isDomain_of_atPrime S q
    have hf_inj : Function.Injective f_loc := by
      have hBS_inj : Function.Injective (algebraMap B S) :=
        IsLocalization.injective S q.primeCompl_le_nonZeroDivisors
      exact injective_of_formallyEtale_atPrime p_ci f_loc ((algebraMap B S).comp φ.toRingHom)
        (hBS_inj.comp hinj_φ) fun r ↦ by
          change f_loc (algebraMap R_ci D (algebraMap R₀ R_ci r)) =
            algebraMap B S (algebraMap R₀ B r)
          rw [Localization.localRingHom_to_map, AlgHom.toRingHom_eq_coe, RingHom.coe_coe,
            π.commutes]
    exact ⟨hf_inj, hf_surj⟩
  -- Now derive all 4 conclusions from `hB_loc_prime`!
  have hB_ess : Algebra.EssFiniteType K B := by
    have := P.essFiniteType
    infer_instance
  have hB_noeth : IsNoetherianRing B := Algebra.EssFiniteType.isNoetherianRing K B
  have hB_reg : IsRegularRing B := by
    rw [isRegularRing_iff]
    intro q hq
    have hbij := hB_loc_prime q
    let e := RingEquiv.ofBijective _ hbij
    have hreg_D : IsRegularLocalRing (Localization.AtPrime (q.comap π.toRingHom)) :=
      (isRegularRing_iff.mp hreg_ci) (q.comap π.toRingHom)
    exact IsRegularLocalRing.of_ringEquiv e
  have hB_sm : Algebra.FormallySmooth K B := by
    have : Module.Free B Ω[B⁄K] := .of_basis (kaehlerBasisLocalizationAway P hminor)
    have hproj : Module.Projective B Ω[B⁄K] := Module.Projective.of_free
    refine ⟨hproj, ?_⟩
    exact Module.subsingleton_of_localization_maximal
      (fun (m : Ideal B) _ ↦ Algebra.H1Cotangent K (Localization.AtPrime m))
      (fun (m : Ideal B) _ ↦ Algebra.H1Cotangent.map K K B (Localization.AtPrime m))
      fun (m : Ideal B) hm ↦ by
        have hreg_m : IsRegularLocalRing (Localization.AtPrime m) :=
          (isRegularRing_iff.mp hB_reg) m
        have hsm_res : Algebra.FormallySmooth K
            (IsLocalRing.ResidueField (Localization.AtPrime m)) :=
          TauCeti.formallySmooth_of_perfectField
        have hsm_m : Algebra.FormallySmooth K (Localization.AtPrime m) :=
          TauCeti.formallySmooth_of_isRegularLocalRing
        exact Algebra.FormallySmooth.subsingleton_h1Cotangent
  have hB_et : Algebra.FormallyEtale R₀ B := by
    have : Algebra.FormallySmooth K B := hB_sm
    exact TauCeti.formallyEtale_of_bijective_mapBaseChange
      (TauCeti.bijective_mapBaseChange_of_basis (KaehlerDifferential.mvPolynomialBasis K CoordIdx)
        (kaehlerBasisLocalizationAway P hminor) fun l ↦ by
          rw [KaehlerDifferential.mvPolynomialBasis_apply, kaehlerBasisLocalizationAway_apply,
            KaehlerDifferential.map_D]
          rw [RingHom.algebraMap_toAlgebra]
          dsimp [φ]
          rw [MvPolynomial.aeval_X])
  have hB_alg : Algebra.IsAlgebraic R₀ (FractionRing B) := by
    let Q := FractionRing B
    let K₀ := FractionRing R₀
    have hBQ_et : Algebra.FormallyEtale B Q :=
      .of_isLocalization (M := nonZeroDivisors B) (Rₘ := Q)
    have hR₀Q_et : Algebra.FormallyEtale R₀ Q := by
      have := hB_et
      exact Algebra.FormallyEtale.comp R₀ B Q
    let liftK₀Q : K₀ →+* Q :=
      IsLocalization.lift (M := nonZeroDivisors R₀) (P := Q)
        (g := (algebraMap B Q).comp φ.toRingHom) (fun y ↦
          IsUnit.mk0 _ fun h0 ↦ (mem_nonZeroDivisors_iff_ne_zero.mp y.2)
            (hinj_φ (IsFractionRing.injective B Q (h0.trans (map_zero _).symm))))
    let _ : Algebra K₀ Q := liftK₀Q.toAlgebra
    have hsc_R₀K₀Q : IsScalarTower R₀ K₀ Q := .of_algebraMap_eq fun r ↦ by
      change algebraMap B Q (φ r) = liftK₀Q (algebraMap R₀ K₀ r)
      dsimp [liftK₀Q]
      exact (IsLocalization.lift_eq (M := nonZeroDivisors R₀) (S := K₀) (P := Q)
        (g := (algebraMap B Q).comp φ.toRingHom) _ r).symm
    have hK₀Q_et : Algebra.FormallyEtale K₀ Q :=
      Algebra.FormallyEtale.localization_base (nonZeroDivisors R₀) (Sₘ := Q)
    have hQ_ess : Algebra.EssFiniteType K Q := essFiniteType_fractionRing K B
    have hK₀Q_ess : Algebra.EssFiniteType K₀ Q := by
      have : Algebra.EssFiniteType R₀ B := Algebra.EssFiniteType.of_comp K R₀ B
      have : Algebra.EssFiniteType R₀ Q := Algebra.EssFiniteType.comp R₀ B Q
      exact Algebra.EssFiniteType.of_comp R₀ K₀ Q
    have hK₀Q_fin : Module.Finite K₀ Q := Algebra.FormallyUnramified.finite_of_free K₀ Q
    have hK₀Q_alg : Algebra.IsAlgebraic K₀ Q := Algebra.IsAlgebraic.of_finite K₀ Q
    have hR₀K₀_alg : Algebra.IsAlgebraic R₀ K₀ :=
      IsLocalization.isAlgebraic K₀ (nonZeroDivisors R₀)
    exact Algebra.IsAlgebraic.trans R₀ K₀ Q
  exact ⟨hB_reg, hB_sm, hB_et, hB_alg⟩

end EtaleAndSimplicity

end EtaleChart

end Papers.arxiv_2406_07569
