module
/- Source paper attribution (adapted work):
Adapted (AI-generated Lean 4 formalization) from: Tony J. Puthenpurakal,
"A convenient category to study asymptotic primes and related questions",
arXiv:2401.02751 (v1), https://arxiv.org/abs/2401.02751.
Original paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
(https://creativecommons.org/licenses/by/4.0/), provided without warranties
(see https://creativecommons.org/licenses/by/4.0/legalcode).
Modifications: mathematical statements and proofs translated and formalized in
Lean 4; no endorsement by the original authors is implied.
See README.md. -/

public import Mathlib.RingTheory.Depth.Basic
public import Mathlib.RingTheory.Ideal.KrullsHeightTheorem
public import Mathlib.RingTheory.Length
public import TauCeti.RingTheory.Depth.Basic
public import TauCeti.RingTheory.Depth.WeaklyRegular
public import Papers.arxiv_2401_02751.AmaoAnalogue
public import Papers.arxiv_2401_02751.CoherentExamples
public import Papers.arxiv_2401_02751.LocalizeCatA
public import Papers.arxiv_2401_02751.QuasiFinite

import Mathlib.RingTheory.Ideal.Quotient.Noetherian
import Mathlib.RingTheory.KrullDimension.Module
import Mathlib.RingTheory.KrullDimension.Regular
import Mathlib.RingTheory.Localization.Ideal
import Mathlib.RingTheory.Localization.Submodule
import Mathlib.RingTheory.Regular.Flat
import TauCeti.RingTheory.Finiteness.Nakayama
import TauCeti.RingTheory.KrullDimension.Regular
import TauCeti.RingTheory.Localization.Annihilator
import TauCeti.RingTheory.Regular.RegularSequence
import Papers.arxiv_2401_02751.AssociatedPrimesRestrict

/-!
# Main Theorem on the Category `𝔄(ℛ)` and Corollary on Coherent Quotients (Section 6)

This module proves **Theorem 1.4 / Theorem 6.1** (`\label{main}` / `\label{main-body}`) and the
concluding **Corollary** (answering Questions 1.1(1)–(3), lines 661–675) of Tony J. Puthenpurakal,
*"A convenient category to study asymptotic primes and related questions"* (`arXiv:2401.02751`),
under standard Lean axioms:

* `InCatA.associatedPrimes_finite`: every `X ∈ 𝔄(ℛ)` has finite `Ass_A(X)`.
* `InCatA.hilbertPoly_of_finiteLength` (**Theorem 1.4(3) / Theorem 6.1(3)**): if `(A, 𝔪)` is local
  and `ℓ_A(𝒳 n) < ∞` for all `n ∈ ℤ`, then `n ↦ ℓ_A(𝒳 n)` is of polynomial type.
* `InCatA.hasStableAss` (**Theorem 1.4(2) / Theorem 6.1(2)**): for any `X ∈ 𝔄(ℛ)`, `Ass_A(𝒳 n)` is
  eventually constant for `n ≫ 0`.
* `ideal_depth_le_card_generators`: sharp generator bound `J.depth E ≤ s.card` whenever
  `J = Ideal.span s` and `J • ⊤ ≠ ⊤` for a finitely generated `A`-module `E`.
* `InCatA.eventually_const_depth` (**Theorem 1.4(5) / Theorem 6.1(5)**): for any ideal `J` of `A`,
  `grade(J, 𝒳 n) = J.depth (ModuleCat.of A (𝒳 n))` is eventually constant for `n ≫ 0`.
* `main_theorem_catA`: unified **Theorem 1.4 / Theorem 6.1** packaging Parts (1)–(5).
* `corollary_coherent_quotient_asymptotics`: **Corollary (Section 6, lines 661–675)** answering
  Questions 1.1(1)–(3) affirmatively for `F(N_n / M_n)`.

## Source correspondence

* `main.tex`:
  * Section 1, Questions 1.1 (`\label{question}`, lines 94–111) and Theorem 1.4 (`\label{main}`,
    lines 160–170).
  * Section 6, Theorem 6.1 (`\label{main-body}`, lines 601–658) and Corollary (lines 661–675).

## Formalization notes

Two internal proof-step slips in Section 6 (neither affecting the truth of Theorem 1.1 / 6.1 or the
Corollary) are documented in `README.md#formalization-notes` and refuted by concrete
counterexample theorems in `Papers/arxiv-2401.02751/WitnessesAndErrata.lean`:
1. Line 625 asserts `H^0_{ℛ_+}(X)_n = H^0_{ℛ_+}(𝒮)_n` for `n ≫ 0` for an arbitrary
   `X = N / M ∈ 𝔄(ℛ)(1)`; we prove Theorem 6.1(2) cleanly by localizing `X ∈ 𝔄(ℛ)` at each
   prime `P ∈ Ass_A(X)` and applying the coherent representable functor `Hom_{A_P}(k(P), -)`
   together with Theorem 6.1(3).
2. Line 651 writes `r ≤ m - 1` after correctly noting `grade(J, E) ≤ m` on line 650; the sharp
   bound is `r ≤ m` (`ideal_depth_le_card_generators`), so inspecting coherent functors
   `Ext^i_A(A ⧸ J, -)` for `0 ≤ i ≤ m` establishes Theorem 6.1(5) in full generality.
-/

public section

namespace Papers.arxiv_2401_02751

open CategoryTheory CategoryTheory.Abelian DirectSum Pointwise
open scoped Papers.arxiv_2401_02751

universe u

/-! ### Finiteness of `Ass_A(X)` and Theorem 6.1(3) (Hilbert Polynomial) -/

section FiniteAssAndHilbertPoly

/-- Every `X ∈ 𝔄(ℛ)` has a finite set of associated primes over `A`. -/
theorem InCatA.associatedPrimes_finite {A R X : Type u}
    [CommRing A] [CommRing R] [Algebra A R] [IsNoetherianRing A]
    {ℛ : ℕ → Submodule A R} [GradedAlgebra ℛ] [IsStandardGraded A ℛ]
    [AddCommGroup X] [Module R X] [Module A X] [IsScalarTower A R X]
    {𝒳 : ℤ → Submodule A X} (hX : InCatA ℛ 𝒳) :
    (associatedPrimes A X).Finite := by
  rcases inCatA2_iff.mp (inCatA_iff.mp hX) with
    ⟨_, Y, _, _, _, _, 𝒴, D, _, _, _, _, 𝒟, hY, hD, f, g, _, _, hf_inj, _, hfg_ex⟩
  have _ : IsNoetherianRing R := IsStandardGraded.isNoetherianRing ℛ
  have _ : Module.Finite R D := hD.finite
  have hD_fin : (associatedPrimes A D).Finite :=
    associatedPrimes_restrictScalars_finite (R := A) (S := R) (M := D)
  have hY_fin : (associatedPrimes A Y).Finite := hY.associatedPrimes_finite
  have hsub : associatedPrimes A X ⊆ associatedPrimes A Y ∪ associatedPrimes A D :=
    associatedPrimes.subset_union_of_exact
      (f := f.restrictScalars A) (g := g.restrictScalars A) hf_inj hfg_ex
  exact (hY_fin.union hD_fin).subset hsub

/-- **Theorem 1.4(3) / Theorem 6.1(3) (`\label{main-body}`)**: Over a local Noetherian ring `A`, if
`X ∈ 𝔄(ℛ)` has finite-length graded pieces `𝒳 n` for all `n ∈ ℤ`, then `n ↦ ℓ_A(𝒳 n)` is of
polynomial type. -/
theorem InCatA.hilbertPoly_of_finiteLength {A R X : Type u}
    [CommRing A] [IsLocalRing A] [CommRing R] [Algebra A R] [IsNoetherianRing A]
    {ℛ : ℕ → Submodule A R} [GradedAlgebra ℛ] [IsStandardGraded A ℛ]
    [AddCommGroup X] [Module R X] [Module A X] [IsScalarTower A R X]
    {𝒳 : ℤ → Submodule A X} (hX : InCatA ℛ 𝒳)
    (hfl : ∀ n : ℤ, IsFiniteLength A (𝒳 n)) :
    IsPolynomialType (fun n : ℕ ↦ (Module.length A (𝒳 (n : ℤ))).toNat) := by
  rcases inCatA2_iff.mp (inCatA_iff.mp hX) with
    ⟨hModX, Y, _, _, _, _, 𝒴, D, _, _, _, _, 𝒟, hY, hD, f, g, hf_gr, hg_gr,
      hf_inj, hg_surj, hfg_ex⟩
  let _ := hModX
  let _ := hY.isGradedMod
  let _ := hD.isGradedMod
  have hlen_add : ∀ n : ℤ,
      Module.length A (𝒳 n) = Module.length A (𝒴 n) + Module.length A (𝒟 n) :=
    fun n ↦ Module.length_eq_add_of_exact
      (gradedPieceLinearMap hf_gr n)
      (gradedPieceLinearMap hg_gr n)
      (injective_gradedPieceLinearMap hf_gr hf_inj n)
      (surjective_gradedPieceLinearMap (ℛ := ℛ) hg_gr hg_surj n)
      (exact_gradedPieceLinearMap (ℛ := ℛ) hf_gr hg_gr hfg_ex n)
  have hflY : ∀ n : ℤ, IsFiniteLength A (𝒴 n) := by
    intro n
    apply Module.length_ne_top_iff.mp
    intro htop
    have hX_ne := Module.length_ne_top_iff.mpr (hfl n)
    rw [hlen_add n, htop, top_add] at hX_ne
    exact hX_ne rfl
  have hflD : ∀ n : ℤ, IsFiniteLength A (𝒟 n) := by
    intro n
    apply Module.length_ne_top_iff.mp
    intro htop
    have hX_ne := Module.length_ne_top_iff.mpr (hfl n)
    rw [hlen_add n, htop, add_top] at hX_ne
    exact hX_ne rfl
  have hpolyY : IsPolynomialType (fun n : ℕ ↦ (Module.length A (𝒴 (n : ℤ))).toNat) :=
    hY.hilbertPoly_of_finiteLength hflY
  have hpolyD : IsPolynomialType (fun n : ℕ ↦ (Module.length A (𝒟 (n : ℤ))).toNat) :=
    (hilbertPoly_inGMod_of_finiteLength hD hflD).isPolynomialType
  have hsum := hpolyY.add hpolyD
  obtain ⟨P, n₀, hP⟩ := (isPolynomialType_iff _).mp hsum
  refine (isPolynomialType_iff _).mpr ⟨P, n₀, fun n hn ↦ ?_⟩
  have htoNat : (Module.length A (𝒳 (n : ℤ))).toNat =
      (Module.length A (𝒴 (n : ℤ))).toNat + (Module.length A (𝒟 (n : ℤ))).toNat := by
    rw [hlen_add (n : ℤ),
      ENat.toNat_add (Module.length_ne_top_iff.mpr (hflY (n : ℤ)))
        (Module.length_ne_top_iff.mpr (hflD (n : ℤ)))]
  rw [htoNat]
  exact hP n hn

end FiniteAssAndHilbertPoly

/-! ### Theorem 6.1(2) (Asymptotic Stability of Associated Primes) -/

section StableAss

@[ext]
private structure ResVec (V : Type u) where
  val : V

private instance {V : Type u} [AddCommGroup V] : AddCommGroup (ResVec V) where
  zero := ⟨0⟩
  add x y := ⟨x.val + y.val⟩
  neg x := ⟨-x.val⟩
  sub x y := ⟨x.val - y.val⟩
  nsmul k x := ⟨k • x.val⟩
  zsmul k x := ⟨k • x.val⟩
  add_assoc _ _ _ := ResVec.ext (add_assoc _ _ _)
  zero_add _ := ResVec.ext (zero_add _)
  add_zero _ := ResVec.ext (add_zero _)
  nsmul_zero _ := ResVec.ext (zero_smul ℕ _)
  nsmul_succ _ _ := ResVec.ext (succ_nsmul _ _)
  sub_eq_add_neg _ _ := ResVec.ext (sub_eq_add_neg _ _)
  zsmul_zero' _ := ResVec.ext (zero_smul ℤ _)
  zsmul_succ' _ _ := ResVec.ext (SubNegMonoid.zsmul_succ' _ _)
  zsmul_neg' _ _ := ResVec.ext (SubNegMonoid.zsmul_neg' _ _)
  neg_add_cancel _ := ResVec.ext (neg_add_cancel _)
  add_comm _ _ := ResVec.ext (add_comm _ _)

private lemma isFiniteLength_of_maximalIdeal_ann {L V : Type u}
    [CommRing L] [IsLocalRing L] [AddCommGroup V] [Module L V] [Module.Finite L V]
    (hann : ∀ m ∈ IsLocalRing.maximalIdeal L, ∀ v : V, m • v = 0) :
    IsFiniteLength L V := by
  let 𝔪 := IsLocalRing.maximalIdeal L
  have _ : 𝔪.IsMaximal := IsLocalRing.maximalIdeal.isMaximal L
  let k := L ⧸ 𝔪
  let _ : Field k := Ideal.Quotient.field 𝔪
  let _ : Module L (ResVec V) :=
    { smul c x := ⟨c • x.val⟩
      one_smul x := ResVec.ext (one_smul L x.val)
      mul_smul c₁ c₂ x := ResVec.ext (mul_smul c₁ c₂ x.val)
      smul_zero c := ResVec.ext (smul_zero c)
      smul_add c x y := ResVec.ext (smul_add c x.val y.val)
      add_smul c₁ c₂ x := ResVec.ext (add_smul c₁ c₂ x.val)
      zero_smul x := ResVec.ext (zero_smul L x.val) }
  let smulK : k → ResVec V → ResVec V := fun q x ↦
    Quotient.liftOn' q (fun c ↦ ⟨c • x.val⟩) fun c₁ c₂ hrel ↦ ResVec.ext (by
      have hdiff : c₁ - c₂ ∈ 𝔪 := (Submodule.quotientRel_def 𝔪).mp hrel
      rw [← sub_eq_zero]
      change c₁ • x.val - c₂ • x.val = 0
      rw [← sub_smul]
      exact hann (c₁ - c₂) hdiff x.val)
  let _ : Module k (ResVec V) :=
    { smul := smulK
      one_smul x := ResVec.ext (one_smul L x.val)
      mul_smul q₁ q₂ x := by
        obtain ⟨c₁, rfl⟩ := Ideal.Quotient.mk_surjective q₁
        obtain ⟨c₂, rfl⟩ := Ideal.Quotient.mk_surjective q₂
        exact ResVec.ext (mul_smul c₁ c₂ x.val)
      smul_zero q := by
        obtain ⟨c, rfl⟩ := Ideal.Quotient.mk_surjective q
        exact ResVec.ext (smul_zero c)
      smul_add q x y := by
        obtain ⟨c, rfl⟩ := Ideal.Quotient.mk_surjective q
        exact ResVec.ext (smul_add c x.val y.val)
      add_smul q₁ q₂ x := by
        obtain ⟨c₁, rfl⟩ := Ideal.Quotient.mk_surjective q₁
        obtain ⟨c₂, rfl⟩ := Ideal.Quotient.mk_surjective q₂
        exact ResVec.ext (add_smul c₁ c₂ x.val)
      zero_smul x := ResVec.ext (zero_smul L x.val) }
  have _ : IsScalarTower L k (ResVec V) :=
    ⟨fun c q x ↦ by
      obtain ⟨d, rfl⟩ := Ideal.Quotient.mk_surjective q
      have hcd : c • Ideal.Quotient.mk 𝔪 d = Ideal.Quotient.mk 𝔪 (c * d) := by
        rw [Algebra.smul_def, Ideal.Quotient.algebraMap_eq, ← map_mul]
      rw [hcd]
      exact ResVec.ext (mul_smul c d x.val)⟩
  have _ : Module.Finite k (ResVec V) := by
    obtain ⟨m₀, p₀, hp₀⟩ := Module.Finite.exists_fin' L V
    let q₀ : (Fin m₀ → k) →ₗ[k] ResVec V :=
      { toFun u := ∑ i : Fin m₀, u i • ⟨p₀ (Pi.single i 1)⟩
        map_add' u₁ u₂ := by simp [add_smul, Finset.sum_add_distrib]
        map_smul' q u := by simp [mul_smul, Finset.smul_sum] }
    refine Module.Finite.of_surjective q₀ fun x ↦ ?_
    obtain ⟨w, hw⟩ := hp₀ x.val
    refine ⟨fun i ↦ Ideal.Quotient.mk 𝔪 (w i), ResVec.ext ?_⟩
    have hw_sum : p₀ w = ∑ i : Fin m₀, w i • p₀ (Pi.single i 1) := by
      conv_lhs => rw [show w = ∑ i : Fin m₀, w i • Pi.single i 1 by
        ext i; simp [Finset.sum_apply, Pi.single_apply]]
      rw [map_sum]
      exact Finset.sum_congr rfl fun i _ ↦ map_smul p₀ (w i) _
    rw [← hw, hw_sum]
    have hval_sum : ∀ t : Finset (Fin m₀),
        (∑ i ∈ t, (Ideal.Quotient.mk 𝔪 (w i) • (⟨p₀ (Pi.single i 1)⟩ : ResVec V))).val =
          ∑ i ∈ t, w i • p₀ (Pi.single i 1) :=
      Finset.induction (by rfl) fun i t hi ih ↦ by
        rw [Finset.sum_insert hi, Finset.sum_insert hi]
        exact congrArg (w i • p₀ (Pi.single i 1) + ·) ih
    exact hval_sum Finset.univ
  let eqvL : V ≃ₗ[L] ResVec V :=
    { toFun v := ⟨v⟩
      invFun v := v.val
      left_inv _ := rfl
      right_inv _ := rfl
      map_add' _ _ := rfl
      map_smul' _ _ := rfl }
  apply Module.length_ne_top_iff.mp
  rw [eqvL.length_eq,
    Module.length_eq_of_surjective (S := L) (R := k) (M := ResVec V) Ideal.Quotient.mk_surjective,
    Module.length_eq_finrank k (ResVec V)]
  exact ENat.natCast_ne_top _

private lemma nontrivial_hom_residueField_localized_iff {A M : Type u}
    [CommRing A] [IsNoetherianRing A] (P : Ideal A) [P.IsPrime]
    [AddCommGroup M] [Module A M] :
    Nontrivial
      ((Localization.AtPrime P ⧸ IsLocalRing.maximalIdeal (Localization.AtPrime P)) →ₗ[
          Localization.AtPrime P]
        LocalizedModule P.primeCompl M) ↔
      P ∈ associatedPrimes A M := by
  let L := Localization.AtPrime P
  let k := L ⧸ IsLocalRing.maximalIdeal L
  rw [← TauCeti.depth_localizedModule_eq_zero_iff (R := A) (M := M) (p := P)]
  have hdepth : IsLocalRing.depth (ModuleCat.of L (LocalizedModule P.primeCompl M)) =
      (ModuleCat.of L k).depth (ModuleCat.of L (LocalizedModule P.primeCompl M)) :=
    ModuleCat.depth_eq_of_linearEquiv (Shrink.linearEquiv L k)
      (LinearEquiv.refl L (LocalizedModule P.primeCompl M))
  rw [hdepth, ModuleCat.depth_eq_zero_iff_nontrivial_linearMap]

private lemma eventually_const_mem_ass_of_prime {A R X : Type u}
    [CommRing A] [CommRing R] [Algebra A R] [IsNoetherianRing A]
    {ℛ : ℕ → Submodule A R} [GradedAlgebra ℛ] [IsStandardGraded A ℛ]
    [AddCommGroup X] [Module R X] [Module A X] [IsScalarTower A R X]
    {𝒳 : ℤ → Submodule A X} (hX : InCatA ℛ 𝒳) (P : Ideal A) [P.IsPrime] :
    ∃ N₀ : ℕ, ∀ n : ℤ, (N₀ : ℤ) ≤ n →
      (P ∈ associatedPrimes A (𝒳 n) ↔ P ∈ associatedPrimes A (𝒳 (N₀ : ℤ))) := by
  classical
  let p := P.primeCompl
  let L := Localization.AtPrime P
  let ℛ_P := locAlgGrade p ℛ
  have _ : IsStandardGraded L ℛ_P := isStandardGraded_locAlgGrade p ℛ
  let 𝒳_P : ℤ → Submodule L (LocalizedModule p X) := fun n ↦ (𝒳 n).localized p
  have hX_P : InCatA ℛ_P 𝒳_P := inCatA_localized p hX
  let _ := hX_P.isGradedMod
  let hfin_P := hX_P.inLModF.finite_grade
  let 𝔪 := IsLocalRing.maximalIdeal L
  let k := L ⧸ 𝔪
  let K_fg : FGModuleCat.{u} L := FGModuleCat.of L k
  let F_P := homFGFunctor K_fg
  have hF_P : IsCoherentFunctor F_P :=
    (isRepresentableFunctor_iff.mpr ⟨K_fg, ⟨Iso.refl _⟩⟩).isCoherentFunctor
  let 𝒲 := applyGradedFunctorGrade ℛ_P 𝒳_P hfin_P F_P
  have hW : InCatA ℛ_P 𝒲 := inCatA_applyGradedFunctor hX_P hF_P
  let _ := hW.isGradedMod
  have hW_fin : ∀ n : ℤ, Module.Finite L (𝒲 n) := hW.inLModF.finite_grade
  have heqv_W : ∀ n : ℤ,
      Nonempty (𝒲 n ≃ₗ[L] (k →ₗ[L] LocalizedModule p (𝒳 n))) := by
    intro n
    let e₁ : 𝒲 n ≃ₗ[L] (k →ₗ[L] 𝒳_P n) :=
      applyGradedFunctorPieceEquiv ℛ_P 𝒳_P hfin_P F_P n
    let e₃ : (k →ₗ[L] 𝒳_P n) ≃ₗ[L] (k →ₗ[L] LocalizedModule p (𝒳 n)) :=
      ((𝒳 n).localizedEquiv p).congrRight
    exact ⟨e₁.trans e₃⟩
  have hW_fl : ∀ n : ℤ, IsFiniteLength L (𝒲 n) := by
    intro n
    have _ : Module.Finite L (𝒲 n) := hW_fin n
    obtain ⟨eqv⟩ := heqv_W n
    refine isFiniteLength_of_maximalIdeal_ann fun m hm w ↦ eqv.injective ?_
    rw [map_smul, map_zero]
    apply LinearMap.ext
    intro q
    change m • (eqv w q) = 0
    rw [← map_smul]
    have hmq : m • q = 0 := by
      obtain ⟨c, rfl⟩ := Ideal.Quotient.mk_surjective q
      change Ideal.Quotient.mk 𝔪 m * Ideal.Quotient.mk 𝔪 c = 0
      rw [Ideal.Quotient.eq_zero_iff_mem.mpr hm, zero_mul]
    rw [hmq, map_zero]
  have hW_nontriv_iff : ∀ n : ℤ, Nontrivial (𝒲 n) ↔ P ∈ associatedPrimes A (𝒳 n) := by
    intro n
    obtain ⟨eqv⟩ := heqv_W n
    exact eqv.toEquiv.nontrivial_congr.trans (nontrivial_hom_residueField_localized_iff P)
  obtain ⟨Q, n₁, hQ⟩ := (isPolynomialType_iff _).mp (hW.hilbertPoly_of_finiteLength hW_fl)
  by_cases hQ0 : Q = 0
  · refine ⟨n₁, fun n hn ↦ ?_⟩
    have hn_nat : ∃ k : ℕ, k ≥ n₁ ∧ n = (k : ℤ) := ⟨n.toNat, by omega, by omega⟩
    obtain ⟨k, hk, rfl⟩ := hn_nat
    have hvan : ∀ j ≥ n₁, P ∉ associatedPrimes A (𝒳 (j : ℤ)) := by
      intro j hj
      rw [← hW_nontriv_iff (j : ℤ), not_nontrivial_iff_subsingleton,
        ← Module.length_eq_zero_iff (R := L)]
      have heval := hQ j hj
      rw [hQ0, Polynomial.eval_zero] at heval
      have htoNat0 : (Module.length L (𝒲 (j : ℤ))).toNat = 0 := by exact_mod_cast heval
      exact (ENat.toNat_eq_zero.mp htoNat0).resolve_right
        (Module.length_ne_top_iff.mpr (hW_fl (j : ℤ)))
    exact iff_of_false (hvan k hk) (hvan n₁ le_rfl)
  · let B : ℕ := max n₁ (Q.roots.toFinset.sup fun q : ℚ ↦ q.num.toNat + 1)
    refine ⟨B, fun n hn ↦ ?_⟩
    have hn_nat : ∃ k : ℕ, k ≥ B ∧ n = (k : ℤ) := ⟨n.toNat, by omega, by omega⟩
    obtain ⟨k, hk, rfl⟩ := hn_nat
    have hmem_all : ∀ j ≥ B, P ∈ associatedPrimes A (𝒳 (j : ℤ)) := by
      intro j hj
      rw [← hW_nontriv_iff (j : ℤ), ← Module.length_pos_iff (R := L), pos_iff_ne_zero]
      intro hlen0
      have heval := hQ j ((le_max_left _ _).trans hj)
      rw [hlen0, ENat.toNat_zero, Nat.cast_zero] at heval
      have hroot : (j : ℚ) ∈ Q.roots.toFinset :=
        Multiset.mem_toFinset.mpr ((Polynomial.mem_roots hQ0).mpr heval.symm)
      have hle_sup : ((j : ℚ).num.toNat + 1) ≤
          Q.roots.toFinset.sup (fun q : ℚ ↦ q.num.toNat + 1) :=
        Finset.le_sup (f := fun q : ℚ ↦ q.num.toNat + 1) hroot
      have hnum : (j : ℚ).num.toNat = j := by simp
      rw [hnum] at hle_sup
      have hj_le : j + 1 ≤ B := hle_sup.trans (le_max_right _ _)
      omega
    exact iff_of_true (hmem_all k hk) (hmem_all B le_rfl)

/-- **Theorem 1.4(2) / Theorem 6.1(2) (`\label{main-body}`)**: For any `X ∈ 𝔄(ℛ)` over a standard
graded algebra `ℛ` with Noetherian base `A`, `Ass_A(𝒳 n)` stabilizes for `n ≫ 0`. -/
theorem InCatA.hasStableAss {A R X : Type u}
    [CommRing A] [CommRing R] [Algebra A R] [IsNoetherianRing A]
    {ℛ : ℕ → Submodule A R} [GradedAlgebra ℛ] [IsStandardGraded A ℛ]
    [AddCommGroup X] [Module R X] [Module A X] [IsScalarTower A R X]
    {𝒳 : ℤ → Submodule A X} (hX : InCatA ℛ 𝒳) :
    HasStableAss A 𝒳 := by
  classical
  let _ := hX.isGradedMod
  have hSX : (associatedPrimes A X).Finite := hX.associatedPrimes_finite
  have hsub_n : ∀ n : ℤ, associatedPrimes A (𝒳 n) ⊆ associatedPrimes A X := by
    intro n
    rw [associatedPrimes_graded_eq_iUnion ℛ 𝒳]
    exact Set.subset_iUnion (fun k : ℤ ↦ associatedPrimes A (𝒳 k)) n
  have hex_N : ∀ P : hSX.toFinset,
      ∃ N₀ : ℕ, ∀ n : ℤ, (N₀ : ℤ) ≤ n →
        (P.1 ∈ associatedPrimes A (𝒳 n) ↔ P.1 ∈ associatedPrimes A (𝒳 (N₀ : ℤ))) := by
    intro P
    have hP_ass : IsAssociatedPrime P.1 X :=
      AssociatedPrimes.mem_iff.mp (hSX.mem_toFinset.mp P.2)
    have _ : P.1.IsPrime := hP_ass.isPrime
    exact eventually_const_mem_ass_of_prime hX P.1
  choose N_of hN_of using hex_N
  let N_max : ℕ := Finset.univ.sup N_of
  refine hasStableAss_iff.mpr ⟨(N_max : ℤ), fun n hn ↦ Set.ext fun P ↦ ?_⟩
  by_cases hP : P ∈ associatedPrimes A X
  · let idx : hSX.toFinset := ⟨P, hSX.mem_toFinset.mpr hP⟩
    have hle : N_of idx ≤ N_max := Finset.le_sup (Finset.mem_univ idx)
    have h1 := hN_of idx n (by omega)
    have h2 := hN_of idx (N_max : ℤ) (by omega)
    exact h1.trans h2.symm
  · exact iff_of_false (fun hPn ↦ hP (hsub_n n hPn)) (fun hPm ↦ hP (hsub_n (N_max : ℤ) hPm))

end StableAss

/-! ### Sharp Generator Bound on Grade and Theorem 6.1(5) -/

section GradeStabilization

/-- Every `X ∈ 𝔄(ℛ)` stabilizes in truth value of `Subsingleton (𝒳 n)` for `n ≫ 0`. -/
theorem InCatA.eventually_subsingleton_iff {A R X : Type u}
    [CommRing A] [CommRing R] [Algebra A R] [IsNoetherianRing A]
    {ℛ : ℕ → Submodule A R} [GradedAlgebra ℛ] [IsStandardGraded A ℛ]
    [AddCommGroup X] [Module R X] [Module A X] [IsScalarTower A R X]
    {𝒳 : ℤ → Submodule A X} (hX : InCatA ℛ 𝒳) :
    ∃ n₀ : ℤ, ∀ n ≥ n₀, Subsingleton (𝒳 n) ↔ Subsingleton (𝒳 n₀) := by
  obtain ⟨n₀, hn₀⟩ := hasStableAss_iff.mp hX.hasStableAss
  have hsub_iff : ∀ M : Type u, [AddCommGroup M] → [Module A M] →
      (Subsingleton M ↔ associatedPrimes A M = ∅) := fun M _ _ ↦
    ⟨fun _ ↦ associatedPrimes.eq_empty_of_subsingleton,
      fun hemp ↦ by
        by_contra hns
        rw [not_subsingleton_iff_nontrivial] at hns
        exact (associatedPrimes.nonempty A M).ne_empty hemp⟩
  refine ⟨n₀, fun n hn ↦ ?_⟩
  rw [hsub_iff (𝒳 n), hsub_iff (𝒳 n₀), hn₀ n hn]

/-- **Sharp generator bound on `Ideal.depth` (`main.tex` line 650, correcting line 651's off-by-one
`r ≤ m - 1`)**: If `A` is Noetherian, `E` is a finitely generated `A`-module, `s : Finset A`, and
`Ideal.span s • ⊤ ≠ ⊤`, then `(Ideal.span s).depth (ModuleCat.of A E) ≤ s.card`. -/
theorem ideal_depth_le_card_generators {A E : Type u}
    [CommRing A] [IsNoetherianRing A] [AddCommGroup E] [Module A E] [Module.Finite A E]
    (s : Finset A) (hJ : Ideal.span (s : Set A) • (⊤ : Submodule A E) ≠ ⊤) :
    (Ideal.span (s : Set A)).depth (ModuleCat.of A E) ≤ s.card := by
  classical
  let J := Ideal.span (s : Set A)
  let K := Module.annihilator A E
  have hJK_ne_top : J ⊔ K ≠ ⊤ :=
    mt (Ideal.smul_top_eq_top_iff_sup_annihilator_eq_top J).mpr hJ
  let q := Ideal.Quotient.mk K
  let A_bar := A ⧸ K
  let J_bar : Ideal A_bar := J.map q
  have hJ_bar_ne_top : J_bar ≠ ⊤ := by
    intro htop
    rw [Ideal.eq_top_iff_one] at htop
    have hcomap : (1 : A) ∈ J_bar.comap q := by
      rw [Ideal.mem_comap, map_one]; exact htop
    rw [Ideal.comap_map_of_surjective q Ideal.Quotient.mk_surjective,
      ← RingHom.ker_eq_comap_bot, Ideal.mk_ker] at hcomap
    exact hJK_ne_top (Ideal.eq_top_iff_one _ |>.mpr hcomap)
  have hJ_bar_span : J_bar = Ideal.span ((s.image q : Finset A_bar) : Set A_bar) := by
    dsimp only [J_bar, J]; rw [Finset.coe_image, Ideal.map_span]
  obtain ⟨P_bar, hP_bar⟩ := Ideal.nonempty_minimalPrimes hJ_bar_ne_top
  have _ : P_bar.IsPrime := hP_bar.isPrime
  have hht_le : P_bar.height ≤ s.card := by
    have h1 : P_bar.height ≤ (s.image q).card :=
      Ideal.height_le_card_of_mem_minimalPrimes_span_finset (hJ_bar_span ▸ hP_bar)
    exact h1.trans (Nat.cast_le.mpr Finset.card_image_le)
  let P : Ideal A := P_bar.comap q
  have _ : P.IsPrime := Ideal.IsPrime.comap q
  have hJP : J ≤ P := Ideal.le_comap_of_map_le hP_bar.le
  have hKP : K ≤ P := fun x hx ↦ by
    rw [Ideal.mem_comap]; dsimp only [q]
    rw [Ideal.Quotient.eq_zero_iff_mem.mpr hx]
    exact P_bar.zero_mem
  have hP_map : P.map q = P_bar :=
    Ideal.map_comap_of_surjective q Ideal.Quotient.mk_surjective P_bar
  let A_P := Localization.AtPrime P
  let E_P := LocalizedModule P.primeCompl E
  have _ : Nontrivial E_P := Module.mem_support_iff.mp <|
    (Module.mem_support_iff_of_finite (p := ⟨P, inferInstance⟩)).mpr hKP
  have hsupp_le : Module.supportDim A_P E_P ≤ P_bar.height := by
    rw [Module.supportDim_eq_ringKrullDim_quotient_annihilator,
      IsLocalizedModule.annihilator_eq_map P.primeCompl A_P
        (LocalizedModule.mkLinearMap P.primeCompl E)]
    let K_P := K.map (algebraMap A A_P)
    let q_P := Ideal.Quotient.mk K_P
    let toIic :
        PrimeSpectrum (A_P ⧸ K_P) → Set.Iic (⟨P_bar, inferInstance⟩ : PrimeSpectrum A_bar) :=
      fun Q₀ ↦
        let Q₁ : Ideal A_P := Q₀.asIdeal.comap q_P
        have _ : Q₁.IsPrime := Q₀.isPrime.comap q_P
        let Q₂ : Ideal A := Q₁.comap (algebraMap A A_P)
        have _ : Q₂.IsPrime := Ideal.IsPrime.comap (algebraMap A A_P)
        have hKQ₂ : K ≤ Q₂ := Ideal.map_le_iff_le_comap.mp fun z hz ↦ by
          rw [Ideal.mem_comap]; dsimp only [q_P]
          rw [Ideal.Quotient.eq_zero_iff_mem.mpr hz]
          exact Q₀.asIdeal.zero_mem
        have hQ₂P : Q₂ ≤ P :=
          (Ideal.comap_mono (IsLocalRing.le_maximalIdeal (Ideal.IsPrime.ne_top ‹_›))).trans_eq
            Localization.AtPrime.under_maximalIdeal
        let Q' : Ideal A_bar := Q₂.map q
        have hQ'_prime : Q'.IsPrime :=
          Ideal.map_isPrime_of_surjective Ideal.Quotient.mk_surjective (by rwa [Ideal.mk_ker])
        have hQ'_le : Q' ≤ P_bar := hP_map ▸ Ideal.map_mono hQ₂P
        ⟨⟨Q', hQ'_prime⟩, hQ'_le⟩
    have hstrict : StrictMono toIic := by
      intro Q₀ R₀ hlt
      refine lt_of_le_of_ne ?_ ?_
      · exact Ideal.map_mono (Ideal.comap_mono (Ideal.comap_mono hlt.le))
      · intro heq
        apply hlt.ne
        have hmap_eq : ((Q₀.asIdeal.comap q_P).comap (algebraMap A A_P)).map q =
            ((R₀.asIdeal.comap q_P).comap (algebraMap A A_P)).map q :=
          congrArg (fun z : Set.Iic (⟨P_bar, inferInstance⟩ : PrimeSpectrum A_bar) ↦ z.1.asIdeal)
            heq
        have hKQ : K ≤ (Q₀.asIdeal.comap q_P).comap (algebraMap A A_P) :=
          Ideal.map_le_iff_le_comap.mp fun z hz ↦ by
            rw [Ideal.mem_comap]; dsimp only [q_P]
            rw [Ideal.Quotient.eq_zero_iff_mem.mpr hz]
            exact Q₀.asIdeal.zero_mem
        have hKR : K ≤ (R₀.asIdeal.comap q_P).comap (algebraMap A A_P) :=
          Ideal.map_le_iff_le_comap.mp fun z hz ↦ by
            rw [Ideal.mem_comap]; dsimp only [q_P]
            rw [Ideal.Quotient.eq_zero_iff_mem.mpr hz]
            exact R₀.asIdeal.zero_mem
        have hQ₂_eq : (Q₀.asIdeal.comap q_P).comap (algebraMap A A_P) =
            (R₀.asIdeal.comap q_P).comap (algebraMap A A_P) := by
          have hc := congrArg (Ideal.comap q) hmap_eq
          dsimp only [q] at hc
          simpa only [Ideal.comap_map_of_surjective (Ideal.Quotient.mk K)
              Ideal.Quotient.mk_surjective,
            ← RingHom.ker_eq_comap_bot, Ideal.mk_ker,
            sup_eq_left.mpr hKQ, sup_eq_left.mpr hKR] using hc
        have hQ₁_eq : Q₀.asIdeal.comap q_P = R₀.asIdeal.comap q_P := by
          ext z
          obtain ⟨a, t, rfl⟩ := IsLocalization.exists_mk'_eq P.primeCompl z
          rw [IsLocalization.mk'_mem_iff, IsLocalization.mk'_mem_iff]
          exact SetLike.ext_iff.mp hQ₂_eq a
        exact PrimeSpectrum.ext (by
          rw [← Ideal.map_comap_of_surjective q_P Ideal.Quotient.mk_surjective Q₀.asIdeal,
            ← Ideal.map_comap_of_surjective q_P Ideal.Quotient.mk_surjective R₀.asIdeal, hQ₁_eq])
    calc ringKrullDim (A_P ⧸ K_P)
        ≤ Order.krullDim (Set.Iic (⟨P_bar, inferInstance⟩ : PrimeSpectrum A_bar)) :=
          Order.krullDim_le_of_strictMono toIic hstrict
      _ = (Order.height (⟨P_bar, inferInstance⟩ : PrimeSpectrum A_bar) : WithBot ℕ∞) := by
          rw [Order.height_eq_krullDim_Iic]
      _ = (P_bar.height : WithBot ℕ∞) := by
          rw [← PrimeSpectrum.height_eq_orderHeight (⟨P_bar, inferInstance⟩ : PrimeSpectrum A_bar)]
  rw [Ideal.depth_eq_sSup_length_isRegular J (ModuleCat.of A E) hJ.lt_top]
  refine sSup_le ?_
  rintro _ ⟨rs, reg, mem, rfl⟩
  have reg_P := reg.toIsWeaklyRegular.isRegular_of_isLocalizedModule_of_mem A_P P
    (LocalizedModule.mkLinearMap P.primeCompl E) fun r hr ↦ hJP (mem r hr)
  have hlen_le : ((rs.length : ℕ∞) : WithBot ℕ∞) ≤ (P_bar.height : WithBot ℕ∞) := calc
    ((rs.length : ℕ∞) : WithBot ℕ∞) = ((rs.map (algebraMap A A_P)).length : ℕ∞) := by simp
    _ ≤ Module.supportDim A_P E_P := reg_P.length_le_supportDim
    _ ≤ P_bar.height := hsupp_le
  exact (WithBot.coe_le_coe.mp hlen_le).trans hht_le

/-- **Theorem 1.4(5) / Theorem 6.1(5) (`\label{main-body}`)**: Let `J` be an ideal of `A` and
`X ∈ 𝔄(ℛ)`. Then there exists `c_J : ℤ` such that `J.depth (ModuleCat.of A (𝒳 n)) =
J.depth (ModuleCat.of A (𝒳 c_J))` for all `n ≥ c_J`. -/
theorem InCatA.eventually_const_depth {A R X : Type u}
    [CommRing A] [CommRing R] [Algebra A R] [IsNoetherianRing A]
    {ℛ : ℕ → Submodule A R} [GradedAlgebra ℛ] [IsStandardGraded A ℛ]
    [AddCommGroup X] [Module R X] [Module A X] [IsScalarTower A R X]
    {𝒳 : ℤ → Submodule A X} (hX : InCatA ℛ 𝒳) (J : Ideal A) :
    ∃ c_J : ℤ, ∀ n ≥ c_J,
      J.depth (ModuleCat.of A (𝒳 n)) = J.depth (ModuleCat.of A (𝒳 c_J)) := by
  classical
  let _ := hX.isGradedMod
  let hfin := hX.inLModF.finite_grade
  -- Step 1: Stabilize `J • ⊤ = ⊤` via coherent functor `modIdealFGFunctor J`
  have hModJ_catA : InCatA ℛ (applyGradedFunctorGrade ℛ 𝒳 hfin (modIdealFGFunctor J)) :=
    inCatA_applyGradedFunctor hX (isCoherentFunctor_modIdealFGFunctor J)
  obtain ⟨c₀, hc₀⟩ := hModJ_catA.eventually_subsingleton_iff
  have hsmul_top_const : ∀ n ≥ c₀,
      (J • (⊤ : Submodule A (𝒳 n)) = ⊤ ↔ J • (⊤ : Submodule A (𝒳 c₀)) = ⊤) := by
    intro n hn
    have eqv_sub : ∀ k : ℤ,
        Subsingleton (applyGradedFunctorGrade ℛ 𝒳 hfin (modIdealFGFunctor J) k) ↔
          J • (⊤ : Submodule A (𝒳 k)) = ⊤ := fun k ↦
      (applyGradedFunctorPieceEquiv ℛ 𝒳 hfin (modIdealFGFunctor J)
        k).toEquiv.subsingleton_congr.trans Submodule.Quotient.subsingleton_iff
    rw [← eqv_sub n, ← eqv_sub c₀]
    exact hc₀ n hn
  by_cases htop : J • (⊤ : Submodule A (𝒳 c₀)) = ⊤
  · refine ⟨c₀, fun n hn ↦ ?_⟩
    have _ : Module.Finite A (𝒳 n) := hfin n
    have _ : Module.Finite A (𝒳 c₀) := hfin c₀
    rw [(Ideal.depth_eq_top_iff J (ModuleCat.of A (𝒳 n))).mpr ((hsmul_top_const n hn).mpr htop),
      (Ideal.depth_eq_top_iff J (ModuleCat.of A (𝒳 c₀))).mpr htop]
  · -- Step 2: `J = Ideal.span s` with `m = s.card`; stabilize `Ext^i_A(A ⧸ J, 𝒳 n)` for `i ≤ m`
    obtain ⟨s, hs⟩ := IsNoetherian.noetherian J
    let m : ℕ := s.card
    let Q_fg : FGModuleCat.{u} A := FGModuleCat.of A (A ⧸ J)
    have hex_ci : ∀ i : Fin (m + 1),
        ∃ c : ℤ, ∀ n ≥ c,
          (Subsingleton (Ext (ModuleCat.of A (A ⧸ J)) (ModuleCat.of A (𝒳 n)) i.1) ↔
            Subsingleton (Ext (ModuleCat.of A (A ⧸ J)) (ModuleCat.of A (𝒳 c)) i.1)) := by
      intro i
      have hExti_catA : InCatA ℛ (applyGradedFunctorGrade ℛ 𝒳 hfin (extFGFunctor Q_fg i.1)) :=
        inCatA_applyGradedFunctor hX (isCoherentFunctor_extFGFunctor Q_fg i.1)
      obtain ⟨c, hc⟩ := hExti_catA.eventually_subsingleton_iff
      refine ⟨c, fun n hn ↦ ?_⟩
      have heqv_k : ∀ k : ℤ,
          Subsingleton (applyGradedFunctorGrade ℛ 𝒳 hfin (extFGFunctor Q_fg i.1) k) ↔
            Subsingleton (Ext (ModuleCat.of A (A ⧸ J)) (ModuleCat.of A (𝒳 k)) i.1) :=
        fun k ↦ (applyGradedFunctorPieceEquiv ℛ 𝒳 hfin
          (extFGFunctor Q_fg i.1) k).toEquiv.subsingleton_congr
      rw [← heqv_k n, ← heqv_k c]
      exact hc n hn
    choose c_of hc_of using hex_ci
    let c_J : ℤ := max c₀ (Finset.univ.sup' Finset.univ_nonempty c_of)
    refine ⟨c_J, fun n hn ↦ ?_⟩
    have hc₀_le : c₀ ≤ c_J := le_max_left _ _
    have hn_ne_top : J • (⊤ : Submodule A (𝒳 n)) ≠ ⊤ :=
      mt (hsmul_top_const n (hc₀_le.trans hn)).mp htop
    have hcJ_ne_top : J • (⊤ : Submodule A (𝒳 c_J)) ≠ ⊤ :=
      mt (hsmul_top_const c_J hc₀_le).mp htop
    have _ : Module.Finite A (𝒳 c_J) := hfin c_J
    have hbound : J.depth (ModuleCat.of A (𝒳 c_J)) ≤ m := by
      rw [← hs] at hcJ_ne_top ⊢
      exact ideal_depth_le_card_generators s hcJ_ne_top
    have hlt_top : J.depth (ModuleCat.of A (𝒳 c_J)) < ⊤ :=
      hbound.trans_lt (ENat.natCast_lt_top m)
    obtain ⟨r, hr_eq⟩ := ENat.ne_top_iff_exists.mp hlt_top.ne
    have hr_le : r ≤ m := Nat.cast_le.mp (hr_eq ▸ hbound)
    have hdepth_unshrink : ∀ k : ℤ,
        J.depth (ModuleCat.of A (𝒳 k)) =
          (ModuleCat.of A (A ⧸ J)).depth (ModuleCat.of A (𝒳 k)) :=
      fun k ↦ ModuleCat.depth_eq_of_linearEquiv (Shrink.linearEquiv A (A ⧸ J))
        (LinearEquiv.refl A (𝒳 k))
    have hext_iff : ∀ i ≤ m,
        Subsingleton (Ext (ModuleCat.of A (A ⧸ J)) (ModuleCat.of A (𝒳 n)) i) ↔
          Subsingleton (Ext (ModuleCat.of A (A ⧸ J)) (ModuleCat.of A (𝒳 c_J)) i) := by
      intro i hi
      let idx : Fin (m + 1) := ⟨i, by omega⟩
      have hci : c_of idx ≤ c_J :=
        (Finset.le_sup' c_of (Finset.mem_univ idx)).trans (le_max_right c₀ _)
      exact (hc_of idx n (hci.trans hn)).trans (hc_of idx c_J hci).symm
    have hcJ_char :
        Nontrivial (Ext (ModuleCat.of A (A ⧸ J)) (ModuleCat.of A (𝒳 c_J)) r) ∧
          ∀ i < r, Subsingleton (Ext (ModuleCat.of A (A ⧸ J)) (ModuleCat.of A (𝒳 c_J)) i) := by
      rw [← ModuleCat.depth_eq_iff, ← hdepth_unshrink c_J]
      exact hr_eq.symm
    rw [← hr_eq, hdepth_unshrink n, ModuleCat.depth_eq_iff]
    refine ⟨?_, fun i hi ↦ (hext_iff i (by omega)).mpr (hcJ_char.2 i hi)⟩
    rw [← not_subsingleton_iff_nontrivial, hext_iff r hr_le, not_subsingleton_iff_nontrivial]
    exact hcJ_char.1

end GradeStabilization

/-! ### Unified Theorem 1.4 / Theorem 6.1 and Section 6 Corollary -/

section MainTheoremAndCorollary

/-- **Theorem 1.4 / Theorem 6.1 (`\label{main}` / `\label{main-body}`)**: Complete five-part main
theorem on Puthenpurakal's category `𝔄(ℛ)` over a standard `ℕ`-graded `A`-algebra `ℛ` with
Noetherian base ring `A`:
1. `X_i` is finitely generated over `A` for all `i ∈ ℤ` and `X_i = 0` for `i ≪ 0` (`InLModF ℛ 𝒳`).
2. `Ass_A(X_n)` is eventually constant for `n ≫ 0` (`HasStableAss A 𝒳`).
3. If `A` is local and `ℓ_A(X_n) < ∞` for all `n`, then `n ↦ ℓ_A(X_n)` is of polynomial type.
4. For every coherent `A`-linear functor `F` on `mod(A)`, `F(X) ∈ 𝔄(ℛ)`.
5. For every ideal `J` of `A`, `grade(J, X_n)` is eventually constant for `n ≫ 0`. -/
theorem main_theorem_catA {A R X : Type u}
    [CommRing A] [CommRing R] [Algebra A R] [IsNoetherianRing A]
    {ℛ : ℕ → Submodule A R} [GradedAlgebra ℛ] [IsStandardGraded A ℛ]
    [AddCommGroup X] [Module R X] [Module A X] [IsScalarTower A R X]
    {𝒳 : ℤ → Submodule A X} (hX : InCatA ℛ 𝒳) :
    InLModF ℛ 𝒳 ∧
      HasStableAss A 𝒳 ∧
      ([IsLocalRing A] → (∀ n : ℤ, IsFiniteLength A (𝒳 n)) →
        IsPolynomialType (fun n : ℕ ↦ (Module.length A (𝒳 (n : ℤ))).toNat)) ∧
      (∀ (F : FGModuleCat.{u} A ⥤ FGModuleCat.{u} A) [F.Additive] [Functor.Linear A F],
        IsCoherentFunctor F →
          let _ := hX.isGradedMod
          InCatA ℛ (applyGradedFunctorGrade ℛ 𝒳 hX.inLModF.finite_grade F)) ∧
      (∀ J : Ideal A, ∃ c_J : ℤ, ∀ n ≥ c_J,
        J.depth (ModuleCat.of A (𝒳 n)) = J.depth (ModuleCat.of A (𝒳 c_J))) := by
  refine ⟨hX.inLModF,
    hX.hasStableAss,
    ?_,
    fun _ _ _ hF ↦ inCatA_applyGradedFunctor hX hF,
    fun J ↦ hX.eventually_const_depth J⟩
  intro _ hfl
  exact hX.hilbertPoly_of_finiteLength hfl

/-- **Corollary (Section 6, lines 661–675, answering Questions 1.1(1)–(3))**: Let `ℛ ⊆ 𝒮` be an
inclusion of standard `ℕ`-graded `A`-algebras over a Noetherian ring `A` with `ℛ_0 = 𝒮_0 = A`, let
`M ∈ gmod(ℛ)` and `N ∈ gmod(𝒮)` with a graded `R`-linear inclusion `ι : M →ₗ[R] N`, and let `F` be
any coherent `A`-linear functor on `mod(A)`. Set `Q_n = (N ⧸ range ι)_n`. Then:
1. `Ass_A(F(Q_n))` stabilizes for `n ≫ 0`;
2. for every ideal `J` of `A`, `grade(J, F(Q_n))` is eventually constant for `n ≫ 0`;
3. if `A` is local and `F(Q_n)` has finite length over `A` for all `n ∈ ℤ`, then
   `n ↦ ℓ_A(F(Q_n))` is of polynomial type. -/
theorem corollary_coherent_quotient_asymptotics {A R S M N : Type u}
    [CommRing A] [CommRing R] [CommRing S] [Algebra A R] [Algebra A S] [IsNoetherianRing A]
    {ℛ : ℕ → Submodule A R} [GradedAlgebra ℛ] [IsStandardGraded A ℛ]
    {𝒮 : ℕ → Submodule A S} [GradedAlgebra 𝒮] [IsStandardGraded A 𝒮]
    (φ : R →ₐ[A] S) (hφ_inj : Function.Injective φ) (hφ_gr : ∀ m : ℕ, ∀ r ∈ ℛ m, φ r ∈ 𝒮 m)
    [AddCommGroup M] [Module R M] [Module A M] [IsScalarTower A R M]
    [AddCommGroup N] [Module S N] [Module A N] [IsScalarTower A S N]
    {ℳ : ℤ → Submodule A M} {𝒩 : ℤ → Submodule A N}
    (hM : InGMod ℛ ℳ) (hN : InGMod 𝒮 𝒩)
    (ι : let _ : Module R N := Module.compHom N φ.toRingHom; M →ₗ[R] N)
    (hι_inj : Function.Injective ι)
    (hι_gr : let _ : Module R N := Module.compHom N φ.toRingHom; IsGradedHom ℳ 𝒩 ι)
    {F : FGModuleCat.{u} A ⥤ FGModuleCat.{u} A} [F.Additive] [Functor.Linear A F]
    (hF : IsCoherentFunctor F) :
    let _ : Module R N := Module.compHom N φ.toRingHom
    let _ : IsScalarTower A R N := scalarTower_of_algHom φ
    let 𝒬 := quotientGrade 𝒩 (LinearMap.range ι)
    have hfinQ : ∀ n : ℤ, Module.Finite A (𝒬 n) := fun n ↦ by
      let _ := hM.isGradedMod
      let _ : IsGradedMod ℛ 𝒩 :=
        ⟨hN.isGradedMod.isInternal, ⟨fun m k r v hr hv ↦
          @SetLike.GradedSMul.smul_mem _ _ _ _ _ _ _ _ _ _ 𝒮 𝒩 hN.isGradedMod.graded_smul m k
            (φ r) v (hφ_gr m r hr) hv⟩⟩
      let _ : IsGradedMod ℛ 𝒬 := isGradedMod_quotientGrade (IsHomogeneousSubmodule.range hι_gr)
      have _ : Module.Finite A (𝒩 n) := hN.inLModF.finite_grade n
      exact Module.Finite.of_surjective
        (gradedPieceLinearMap (isGradedHom_mkQ 𝒩 (LinearMap.range ι)) n)
        (surjective_gradedPieceLinearMap (ℛ := ℛ) (isGradedHom_mkQ 𝒩 (LinearMap.range ι))
          (Submodule.mkQ_surjective _) n)
    (∃ n₀ : ℤ, ∀ n ≥ n₀,
      associatedPrimes A (F.obj (FGModuleCat.of A (𝒬 n))) =
        associatedPrimes A (F.obj (FGModuleCat.of A (𝒬 n₀)))) ∧
    (∀ J : Ideal A, ∃ c_J : ℤ, ∀ n ≥ c_J,
      J.depth (F.obj (FGModuleCat.of A (𝒬 n))).obj =
        J.depth (F.obj (FGModuleCat.of A (𝒬 c_J))).obj) ∧
    ([IsLocalRing A] → (∀ n : ℤ, IsFiniteLength A (F.obj (FGModuleCat.of A (𝒬 n)))) →
      IsPolynomialType
        (fun n : ℕ ↦ (Module.length A (F.obj (FGModuleCat.of A (𝒬 (n : ℤ))))).toNat)) := by
  dsimp only
  let _ : Module R N := Module.compHom N φ.toRingHom
  let _ : IsScalarTower A R N := scalarTower_of_algHom φ
  let _ := hM.isGradedMod
  let _ : IsGradedMod ℛ 𝒩 :=
    ⟨hN.isGradedMod.isInternal, ⟨fun m k r v hr hv ↦
      @SetLike.GradedSMul.smul_mem _ _ _ _ _ _ _ _ _ _ 𝒮 𝒩 hN.isGradedMod.graded_smul m k
        (φ r) v (hφ_gr m r hr) hv⟩⟩
  let 𝒬 := quotientGrade 𝒩 (LinearMap.range ι)
  let _ : IsGradedMod ℛ 𝒬 := isGradedMod_quotientGrade (IsHomogeneousSubmodule.range hι_gr)
  have hQ_A1 : InCatA1 ℛ 𝒬 := by
    rw [inCatA1_iff]
    exact ⟨inferInstance, S, inferInstance, inferInstance, 𝒮, inferInstance, inferInstance,
      φ, hφ_inj, hφ_gr,
      M, inferInstance, inferInstance, inferInstance, inferInstance, ℳ,
      N, inferInstance, inferInstance, inferInstance, inferInstance, 𝒩,
      hM, hN, ι, hι_inj, hι_gr, LinearEquiv.refl R _,
      (isGradedEquiv_iff _ _ _).mpr fun _ _ ↦ Iff.rfl⟩
  have hQ_catA : InCatA ℛ 𝒬 := hQ_A1.inCatA
  let hfinQ := hQ_catA.inLModF.finite_grade
  let ℱ𝒬 := applyGradedFunctorGrade ℛ 𝒬 hfinQ F
  have hFQ_catA : InCatA ℛ ℱ𝒬 := inCatA_applyGradedFunctor hQ_catA hF
  have heqv : ∀ n : ℤ, ℱ𝒬 n ≃ₗ[A] (F.obj (FGModuleCat.of A (𝒬 n)) : Type u) :=
    fun n ↦ applyGradedFunctorPieceEquiv ℛ 𝒬 hfinQ F n
  refine ⟨?_, ?_, ?_⟩
  · obtain ⟨n₀, hn₀⟩ := hasStableAss_iff.mp hFQ_catA.hasStableAss
    refine ⟨n₀, fun n hn ↦ ?_⟩
    rw [← LinearEquiv.AssociatedPrimes.eq (heqv n),
      ← LinearEquiv.AssociatedPrimes.eq (heqv n₀)]
    exact hn₀ n hn
  · intro J
    obtain ⟨c_J, hc_J⟩ := hFQ_catA.eventually_const_depth J
    refine ⟨c_J, fun n hn ↦ ?_⟩
    rw [← Ideal.depth_eq_of_linearEquiv J (heqv n),
      ← Ideal.depth_eq_of_linearEquiv J (heqv c_J)]
    exact hc_J n hn
  · intro _ hfl
    have hfl_FQ : ∀ n : ℤ, IsFiniteLength A (ℱ𝒬 n) := by
      intro n
      apply Module.length_ne_top_iff.mp
      rw [(heqv n).length_eq]
      exact Module.length_ne_top_iff.mpr (hfl n)
    obtain ⟨P, n₀, hP⟩ := (isPolynomialType_iff _).mp (hFQ_catA.hilbertPoly_of_finiteLength hfl_FQ)
    refine (isPolynomialType_iff _).mpr ⟨P, n₀, fun n hn ↦ ?_⟩
    rw [← (heqv (n : ℤ)).length_eq]
    exact hP n hn

end MainTheoremAndCorollary

end Papers.arxiv_2401_02751
