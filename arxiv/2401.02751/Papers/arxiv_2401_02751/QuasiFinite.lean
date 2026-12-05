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

public import Mathlib.RingTheory.Ideal.AssociatedPrime.Basic
public import Papers.arxiv_2401_02751.CoherentFunctors

import Mathlib.RingTheory.Ideal.AssociatedPrime.Localization

/-!
# Quasi-Finite Modules and Asymptotic Stability Criterion (Section 4)

This module formalizes Section 4 of Tony J. Puthenpurakal,
*"A convenient category to study asymptotic primes and related questions"* (`arXiv:2401.02751`),
under standard Lean axioms:

* `irrelevantTorsion`: the `ℛ_+`-torsion submodule `H^0_{ℛ_+}(X)` of an `R`-module `X`, and its
  homogeneity `isHomogeneousSubmodule_irrelevantTorsion`.
* `IsQuasiFinite` and `InGMod.isQuasiFinite`: quasi-finite modules in `^*Mod_f(ℛ)` and the fact
  that every finitely generated graded `R`-module is quasi-finite.
* `irrelevantTorsion_quotient_irrelevantTorsion_eq_bot` and
  `InLModF.isQuasiFinite_quotient_irrelevantTorsion`: **Proposition 4.1 (`\label{mod}`)**.
* `associatedPrimes_mono_eventually_of_isQuasiFinite`: **Proposition 4.2 (`\label{ass-qf}`)**.
* `HasStableAss`: asymptotic stability of `Ass_A(X_n)` for `n ≫ 0`.
* `associatedPrimes_eq_union_irrelevantTorsion` and
  `exists_mem_associatedPrimes_add_of_mem_quotient_irrelevantTorsion`:
  **Proposition 4.4 (`\label{exact}`)**.
* `hasStableAss_of_finite_of_irrelevantTorsion_stable`: **Theorem 4.5 (`\label{ass-stable}`)**.

## Source correspondence

* `main.tex`:
  * Section 4 opening (lines 427–430): `irrelevantTorsion`, `IsQuasiFinite`,
    `InGMod.isQuasiFinite`.
  * Proposition 4.1 (`\label{mod}`, lines 432–439):
    `irrelevantTorsion_quotient_irrelevantTorsion_eq_bot`,
    `InLModF.isQuasiFinite_quotient_irrelevantTorsion`.
  * Proposition 4.2 (`\label{ass-qf}`, lines 442–455):
    `associatedPrimes_mono_eventually_of_isQuasiFinite`.
  * Definition of stable associated primes (lines 456–457): `HasStableAss`.
  * Proposition 4.4 (`\label{exact}`, lines 458–469):
    `associatedPrimes_eq_union_irrelevantTorsion`,
    `exists_mem_associatedPrimes_add_of_mem_quotient_irrelevantTorsion`.
  * Theorem 4.5 (`\label{ass-stable}`, lines 471–536):
    `hasStableAss_of_finite_of_irrelevantTorsion_stable`.

## Formalization notes

None in Section 4.
-/

public section

namespace Papers.arxiv_2401_02751

open DirectSum Pointwise
open scoped Papers.arxiv_2401_02751

universe u

/-! ### Irrelevant torsion submodule `H^0_{ℛ_+}(X)` and standard graded powers -/

section IrrelevantTorsion

/-- In a standard graded `A`-algebra `ℛ`, `ℛ (a + b) = ℛ a * ℛ b` for all `a b : ℕ`. -/
theorem IsStandardGraded.grade_add_eq_mul {A R : Type u} [CommRing A] [CommRing R] [Algebra A R]
    (ℛ : ℕ → Submodule A R) [GradedAlgebra ℛ] [IsStandardGraded A ℛ] :
    ∀ a b : ℕ, ℛ (a + b) = ℛ a * ℛ b
  | 0, b => by
    rw [Nat.zero_add]
    apply le_antisymm
    · intro x hx
      rw [← one_mul x]
      exact Submodule.mul_mem_mul SetLike.GradedOne.one_mem hx
    · exact Submodule.mul_le.mpr fun _ hx _ hy ↦ by
        simpa using SetLike.GradedMul.mul_mem hx hy
  | a + 1, b => by
    calc ℛ (a + 1 + b)
        = ℛ ((a + b) + 1) := by rw [Nat.add_right_comm]
      _ = ℛ 1 * ℛ (a + b) := IsStandardGraded.grade_succ_eq_mul ℛ (a + b)
      _ = ℛ 1 * (ℛ a * ℛ b) := by rw [IsStandardGraded.grade_add_eq_mul ℛ a b]
      _ = (ℛ 1 * ℛ a) * ℛ b := (mul_assoc _ _ _).symm
      _ = ℛ (a + 1) * ℛ b := by rw [← IsStandardGraded.grade_succ_eq_mul ℛ a]

/-- In a standard graded `A`-algebra `ℛ`, every homogeneous piece `ℛ m` with `k ≤ m` lies in
`ℛ_+^k`. -/
theorem IsStandardGraded.grade_ge_le_irrelevant_pow {A R : Type u} [CommRing A] [CommRing R]
    [Algebra A R] (ℛ : ℕ → Submodule A R) [GradedAlgebra ℛ] [IsStandardGraded A ℛ] :
    ∀ {k m : ℕ}, k ≤ m →
      ℛ m ≤ ((HomogeneousIdeal.irrelevant ℛ).toIdeal ^ k).restrictScalars A
  | 0, _, _ => by
    intro x _
    change x ∈ (HomogeneousIdeal.irrelevant ℛ).toIdeal ^ 0
    rw [pow_zero, Ideal.one_eq_top]
    exact Submodule.mem_top
  | k + 1, m, hkm => by
    obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hkm
    have hm_eq : k + 1 + d = (k + d) + 1 := by omega
    rw [hm_eq, IsStandardGraded.grade_succ_eq_mul ℛ (k + d)]
    refine Submodule.mul_le.mpr fun u hu v hv ↦ ?_
    change u * v ∈ (HomogeneousIdeal.irrelevant ℛ).toIdeal ^ (k + 1)
    rw [pow_succ']
    have hu' : u ∈ (HomogeneousIdeal.irrelevant ℛ).toIdeal :=
      HomogeneousIdeal.mem_irrelevant_of_mem ℛ Nat.one_pos hu
    have hv' : v ∈ (HomogeneousIdeal.irrelevant ℛ).toIdeal ^ k :=
      IsStandardGraded.grade_ge_le_irrelevant_pow ℛ (Nat.le_add_right k d) hv
    exact Submodule.mul_mem_mul hu' hv'

/-- Over a standard graded `A`-algebra `ℛ`, annihilation by `ℛ_+^k` is equivalent to annihilation
by the homogeneous piece `ℛ k`. -/
theorem forall_mem_irrelevant_pow_smul_eq_zero_iff {A R X : Type u}
    [CommRing A] [CommRing R] [Algebra A R]
    (ℛ : ℕ → Submodule A R) [GradedAlgebra ℛ] [IsStandardGraded A ℛ]
    [AddCommGroup X] [Module R X] (k : ℕ) (x : X) :
    (∀ r ∈ (HomogeneousIdeal.irrelevant ℛ).toIdeal ^ k, r • x = 0) ↔
      ∀ r ∈ ℛ k, r • x = 0 := by
  refine ⟨fun h r hr ↦ h r (IsStandardGraded.grade_ge_le_irrelevant_pow ℛ (le_refl k) hr), ?_⟩
  induction k generalizing x with
  | zero =>
    intro h r _
    have hx0 : x = 0 := by simpa using h 1 SetLike.GradedOne.one_mem
    rw [hx0, smul_zero]
  | succ k ih =>
    intro h r hr
    have hu_ih : ∀ u ∈ ℛ 1, ∀ w ∈ (HomogeneousIdeal.irrelevant ℛ).toIdeal ^ k,
        (w * u) • x = 0 := by
      intro u hu w hw
      rw [mul_smul]
      refine ih (u • x) (fun v hv ↦ ?_) w hw
      rw [← mul_smul, mul_comm]
      exact h (u * v) ((Nat.add_comm 1 k) ▸ SetLike.GradedMul.mul_mem hu hv)
    have hpow : (HomogeneousIdeal.irrelevant ℛ).toIdeal ^ (k + 1) =
        (HomogeneousIdeal.irrelevant ℛ).toIdeal ^ k * Ideal.span (ℛ 1 : Set R) := by
      rw [pow_succ]; congr 1; exact IsStandardGraded.irrelevant_eq_span_grade_one ℛ
    rw [hpow] at hr
    refine Submodule.mul_induction_on hr ?_ ?_
    · intro w hw z hz
      induction hz using Submodule.span_induction with
      | mem u hu => exact hu_ih u hu w hw
      | zero => simp
      | add z₁ z₂ _ _ ih₁ ih₂ => rw [mul_add, add_smul, ih₁, ih₂, add_zero]
      | smul c z' _ ih' =>
        change (w * (c * z')) • x = 0
        rw [mul_left_comm, mul_smul, ih', smul_zero]
    · intro r₁ r₂ h₁ h₂
      rw [add_smul, h₁, h₂, add_zero]

/-- The `ℛ_+`-torsion submodule `H^0_{ℛ_+}(X) = { x ∈ X | ∃ k, ℛ_+^k • x = 0 }`. -/
def irrelevantTorsion {A R : Type u} [CommRing A] [CommRing R] [Algebra A R]
    (ℛ : ℕ → Submodule A R) [GradedAlgebra ℛ]
    (X : Type u) [AddCommGroup X] [Module R X] : Submodule R X where
  carrier := { x : X | ∃ k : ℕ, ∀ r ∈ (HomogeneousIdeal.irrelevant ℛ).toIdeal ^ k, r • x = 0 }
  zero_mem' := ⟨0, fun _ _ ↦ smul_zero _⟩
  add_mem' := by
    rintro x y ⟨k₁, hk₁⟩ ⟨k₂, hk₂⟩
    refine ⟨k₁ + k₂, fun r hr ↦ ?_⟩
    have hr₁ := Ideal.pow_le_pow_right (Nat.le_add_right k₁ k₂) hr
    have hr₂ := Ideal.pow_le_pow_right (Nat.le_add_left k₂ k₁) hr
    rw [smul_add, hk₁ r hr₁, hk₂ r hr₂, add_zero]
  smul_mem' := by
    rintro c x ⟨k, hk⟩
    refine ⟨k, fun r hr ↦ ?_⟩
    rw [smul_comm, hk r hr, smul_zero]

@[simp]
theorem mem_irrelevantTorsion_iff {A R X : Type u} [CommRing A] [CommRing R] [Algebra A R]
    {ℛ : ℕ → Submodule A R} [GradedAlgebra ℛ] [AddCommGroup X] [Module R X] {x : X} :
    x ∈ irrelevantTorsion ℛ X ↔
      ∃ k : ℕ, ∀ r ∈ (HomogeneousIdeal.irrelevant ℛ).toIdeal ^ k, r • x = 0 := by
  rfl

/-- Characterization of `irrelevantTorsion` via homogeneous pieces `ℛ k` when `ℛ` is standard
graded. -/
theorem mem_irrelevantTorsion_iff_grade {A R X : Type u} [CommRing A] [CommRing R] [Algebra A R]
    {ℛ : ℕ → Submodule A R} [GradedAlgebra ℛ] [IsStandardGraded A ℛ]
    [AddCommGroup X] [Module R X] {x : X} :
    x ∈ irrelevantTorsion ℛ X ↔ ∃ k : ℕ, ∀ r ∈ ℛ k, r • x = 0 := by
  rw [mem_irrelevantTorsion_iff]
  exact exists_congr fun k ↦ forall_mem_irrelevant_pow_smul_eq_zero_iff ℛ k x

/-- `H^0_{ℛ_+}(X)` is a homogeneous `R`-submodule of any graded `R`-module `X` over a standard
graded `A`-algebra `ℛ`. -/
theorem isHomogeneousSubmodule_irrelevantTorsion {A R X : Type u}
    [CommRing A] [CommRing R] [Algebra A R]
    (ℛ : ℕ → Submodule A R) [GradedAlgebra ℛ] [IsStandardGraded A ℛ]
    [AddCommGroup X] [Module R X] [Module A X] [IsScalarTower A R X]
    (𝒳 : ℤ → Submodule A X) [hX : IsGradedMod ℛ 𝒳] :
    let _ := hX.decomposition
    IsHomogeneousSubmodule 𝒳 (irrelevantTorsion ℛ X) := by
  classical
  let _ := hX.decomposition
  rw [isHomogeneousSubmodule_iff]
  intro x hx n
  obtain ⟨k, hk⟩ := mem_irrelevantTorsion_iff_grade.mp hx
  refine mem_irrelevantTorsion_iff_grade.mpr ⟨k, fun r hr ↦ ?_⟩
  have hsum : r • x = ∑ m ∈ (DirectSum.decompose 𝒳 x).support,
      r • (DirectSum.decompose 𝒳 x m : X) := by
    conv_lhs => rw [← DirectSum.sum_support_decompose 𝒳 x, Finset.smul_sum]
  have h0 : r • x = 0 := hk r hr
  rw [h0] at hsum
  have hdec := congrArg (fun z : X ↦ (DirectSum.decompose 𝒳 z ((k : ℤ) + n) : X)) hsum.symm
  rw [DirectSum.decompose_zero, DirectSum.zero_apply, Submodule.coe_zero,
    DirectSum.decompose_sum, DFinsupp.finsetSum_apply, Submodule.coe_sum] at hdec
  by_cases hn : n ∈ (DirectSum.decompose 𝒳 x).support
  · rw [Finset.sum_eq_single n] at hdec
    · have hmem : r • (DirectSum.decompose 𝒳 x n : X) ∈ 𝒳 ((k : ℤ) + n) :=
        (nat_vadd_int k n) ▸ hX.graded_smul.smul_mem hr (SetLike.coe_mem _)
      rwa [DirectSum.decompose_of_mem_same 𝒳 hmem] at hdec
    · intro m _ hmn
      have hmem : r • (DirectSum.decompose 𝒳 x m : X) ∈ 𝒳 ((k : ℤ) + m) :=
        (nat_vadd_int k m) ▸ hX.graded_smul.smul_mem hr (SetLike.coe_mem _)
      exact DirectSum.decompose_of_mem_ne 𝒳 hmem (by omega)
    · intro hnot; exact absurd hn hnot
  · have hxn : (DirectSum.decompose 𝒳 x n : X) = 0 := by
      rw [DFinsupp.notMem_support_iff.mp hn, Submodule.coe_zero]
    rw [hxn, smul_zero]

/-- `^*Mod_f(ℛ)` is closed under homogeneous submodules over a Noetherian base ring `A`. -/
theorem InLModF.submodule {A R X : Type u} [CommRing A] [CommRing R] [Algebra A R]
    [IsNoetherianRing A] {ℛ : ℕ → Submodule A R} [GradedAlgebra ℛ]
    [AddCommGroup X] [Module R X] [Module A X] [IsScalarTower A R X]
    {𝒳 : ℤ → Submodule A X} (hX : InLModF ℛ 𝒳) (K : Submodule R X)
    (hK : let _ := hX.isGradedMod.decomposition; IsHomogeneousSubmodule 𝒳 K) :
    InLModF ℛ (submoduleGrade 𝒳 K) := by
  let _ := hX.isGradedMod
  let _ := hX.isGradedMod.decomposition
  refine inLModF_iff.mpr ⟨isGradedMod_submoduleGrade hK, fun n ↦ ?_, ?_⟩
  · have := hX.finite_grade n
    exact Module.Finite.of_injective (gradedPieceLinearMap (isGradedHom_subtype 𝒳 K) n)
      (injective_gradedPieceLinearMap (isGradedHom_subtype 𝒳 K) K.injective_subtype n)
  · obtain ⟨n₀, hn₀⟩ := hX.eventually_bot_neg
    refine ⟨n₀, fun n hn ↦ eq_bot_iff.mpr fun y hy ↦ ?_⟩
    have hy' : (y.1 : X) ∈ 𝒳 n := mem_submoduleGrade.mp hy
    rw [hn₀ n hn, Submodule.mem_bot] at hy'
    rw [Submodule.mem_bot]
    exact Subtype.ext hy'

/-- `^*Mod_f(ℛ)` is closed under quotients by homogeneous submodules. -/
theorem InLModF.quotient {A R X : Type u} [CommRing A] [CommRing R] [Algebra A R]
    {ℛ : ℕ → Submodule A R} [GradedAlgebra ℛ]
    [AddCommGroup X] [Module R X] [Module A X] [IsScalarTower A R X]
    {𝒳 : ℤ → Submodule A X} (hX : InLModF ℛ 𝒳) (K : Submodule R X)
    (hK : let _ := hX.isGradedMod.decomposition; IsHomogeneousSubmodule 𝒳 K) :
    InLModF ℛ (quotientGrade 𝒳 K) := by
  let _ := hX.isGradedMod
  let _ := hX.isGradedMod.decomposition
  have hQ : IsGradedMod ℛ (quotientGrade 𝒳 K) := isGradedMod_quotientGrade hK
  refine inLModF_iff.mpr ⟨hQ, fun n ↦ ?_, ?_⟩
  · have := hX.finite_grade n
    exact Module.Finite.of_surjective (gradedPieceLinearMap (isGradedHom_mkQ 𝒳 K) n)
      (surjective_gradedPieceLinearMap (ℛ := ℛ) (isGradedHom_mkQ 𝒳 K) K.mkQ_surjective n)
  · obtain ⟨n₀, hn₀⟩ := hX.eventually_bot_neg
    refine ⟨n₀, fun n hn ↦ eq_bot_iff.mpr fun q hq ↦ ?_⟩
    rcases mem_quotientGrade.mp hq with ⟨x, hx, rfl⟩
    rw [hn₀ n hn, Submodule.mem_bot] at hx
    rw [hx, map_zero, Submodule.mem_bot]

end IrrelevantTorsion

/-! ### Quasi-finite modules and Proposition 4.1 (`\label{mod}`) -/

section QuasiFinite

/-- **Section 4 definition (line 429)**: `X ∈ ^*Mod_f(ℛ)` is *quasi-finite* if
`(H^0_{ℛ_+}(X))_n = 0` for all `n ≫ 0`. -/
def IsQuasiFinite {A R X : Type u} [CommRing A] [CommRing R] [Algebra A R]
    (ℛ : ℕ → Submodule A R) [GradedAlgebra ℛ]
    [AddCommGroup X] [Module R X] [Module A X] [IsScalarTower A R X]
    (𝒳 : ℤ → Submodule A X) : Prop :=
  InLModF ℛ 𝒳 ∧ ∃ n₀ : ℤ, ∀ n ≥ n₀, submoduleGrade 𝒳 (irrelevantTorsion ℛ X) n = ⊥

theorem isQuasiFinite_def {A R X : Type u} [CommRing A] [CommRing R] [Algebra A R]
    (ℛ : ℕ → Submodule A R) [GradedAlgebra ℛ]
    [AddCommGroup X] [Module R X] [Module A X] [IsScalarTower A R X]
    (𝒳 : ℤ → Submodule A X) :
    IsQuasiFinite ℛ 𝒳 =
      (InLModF ℛ 𝒳 ∧ ∃ n₀ : ℤ, ∀ n ≥ n₀, submoduleGrade 𝒳 (irrelevantTorsion ℛ X) n = ⊥) := by
  rfl

@[simp]
theorem isQuasiFinite_iff {A R X : Type u} [CommRing A] [CommRing R] [Algebra A R]
    {ℛ : ℕ → Submodule A R} [GradedAlgebra ℛ]
    [AddCommGroup X] [Module R X] [Module A X] [IsScalarTower A R X]
    {𝒳 : ℤ → Submodule A X} :
    IsQuasiFinite ℛ 𝒳 ↔
      InLModF ℛ 𝒳 ∧ ∃ n₀ : ℤ, ∀ n ≥ n₀, submoduleGrade 𝒳 (irrelevantTorsion ℛ X) n = ⊥ := by
  rfl

/-- Every finitely generated graded `R`-module `X ∈ gmod(ℛ)` is quasi-finite (Section 4, line 429).
-/
theorem InGMod.isQuasiFinite {A R X : Type u} [CommRing A] [CommRing R] [Algebra A R]
    [IsNoetherianRing A] {ℛ : ℕ → Submodule A R} [GradedAlgebra ℛ] [IsStandardGraded A ℛ]
    [AddCommGroup X] [Module R X] [Module A X] [IsScalarTower A R X]
    {𝒳 : ℤ → Submodule A X} (hX : InGMod ℛ 𝒳) : IsQuasiFinite ℛ 𝒳 := by
  classical
  let _ := hX.isGradedMod
  let _ := hX.isGradedMod.decomposition
  let D := irrelevantTorsion ℛ X
  have hD_hom : IsHomogeneousSubmodule 𝒳 D := isHomogeneousSubmodule_irrelevantTorsion ℛ 𝒳
  have hD_gmod : InGMod ℛ (submoduleGrade 𝒳 D) := InGMod.of_submodule hX hD_hom
  let _ := hD_gmod.isGradedMod.decomposition
  have := hD_gmod.finite
  obtain ⟨s, hs⟩ := Module.Finite.fg_top (R := R) (M := D)
  let degs : Finset ℤ := s.biUnion fun g ↦ (DirectSum.decompose (submoduleGrade 𝒳 D) g).support
  let d_max : ℤ := degs.fold max 0 id
  have hd_le : ∀ g ∈ s, ∀ d ∈ (DirectSum.decompose (submoduleGrade 𝒳 D) g).support, d ≤ d_max :=
    fun g hg d hd ↦
      (Finset.le_fold_max (c := d)).mpr (Or.inr ⟨d, Finset.mem_biUnion.mpr ⟨g, hg, hd⟩, le_rfl⟩)
  choose k_fn hk_fn using fun g : D ↦ mem_irrelevantTorsion_iff.mp g.2
  let K : ℕ := s.sup k_fn
  refine isQuasiFinite_iff.mpr ⟨hX.inLModF, d_max + (K : ℤ), fun n hn ↦ ?_⟩
  rw [eq_bot_iff]
  intro y hy
  rw [Submodule.mem_bot]
  obtain ⟨coeff, _, hcoeff⟩ := Submodule.mem_span_finset.mp (hs ▸ Submodule.mem_top : y ∈ _)
  have hy_val : y.1 = ∑ g ∈ s, coeff g • g.1 := by
    have h1 := congrArg Subtype.val hcoeff.symm
    rwa [Submodule.coe_sum] at h1
  apply Subtype.ext
  change y.1 = 0
  rw [← DirectSum.decompose_of_mem_same 𝒳 (mem_submoduleGrade.mp hy), hy_val,
    DirectSum.decompose_sum, DFinsupp.finsetSum_apply, Submodule.coe_sum]
  refine Finset.sum_eq_zero fun g hg ↦ ?_
  have hg_sum : g.1 = ∑ d ∈ (DirectSum.decompose (submoduleGrade 𝒳 D) g).support,
      ((DirectSum.decompose (submoduleGrade 𝒳 D) g d : submoduleGrade 𝒳 D d) : D).1 := by
    have h1 := congrArg Subtype.val (DirectSum.sum_support_decompose (submoduleGrade 𝒳 D) g).symm
    rwa [Submodule.coe_sum] at h1
  have hsm : coeff g • g.1 =
      ∑ m ∈ (DirectSum.decompose ℛ (coeff g)).support,
        ∑ d ∈ (DirectSum.decompose (submoduleGrade 𝒳 D) g).support,
          (DirectSum.decompose ℛ (coeff g) m : R) •
            ((DirectSum.decompose (submoduleGrade 𝒳 D) g d : submoduleGrade 𝒳 D d) : D).1 := by
    conv_lhs => rw [← DirectSum.sum_support_decompose ℛ (coeff g), hg_sum, Finset.sum_smul]
    exact Finset.sum_congr rfl fun m _ ↦ Finset.smul_sum
  rw [hsm, DirectSum.decompose_sum, DFinsupp.finsetSum_apply, Submodule.coe_sum]
  refine Finset.sum_eq_zero fun m _ ↦ ?_
  rw [DirectSum.decompose_sum, DFinsupp.finsetSum_apply, Submodule.coe_sum]
  refine Finset.sum_eq_zero fun d hd ↦ ?_
  set gd := ((DirectSum.decompose (submoduleGrade 𝒳 D) g d : submoduleGrade 𝒳 D d) : D)
  have hgd_mem : gd.1 ∈ 𝒳 d :=
    mem_submoduleGrade.mp (DirectSum.decompose (submoduleGrade 𝒳 D) g d).2
  have hmem_md : (DirectSum.decompose ℛ (coeff g) m : R) • gd.1 ∈ 𝒳 ((m : ℤ) + d) :=
    (nat_vadd_int m d) ▸ hX.isGradedMod.graded_smul.smul_mem (SetLike.coe_mem _) hgd_mem
  by_cases hmd : (m : ℤ) + d = n
  · have hd_bound : d ≤ d_max := hd_le g hg d hd
    have hm_ge_K : K ≤ m := by omega
    have hk_le_m : k_fn g ≤ m := le_trans (Finset.le_sup hg) hm_ge_K
    have hgd_eq : gd.1 = (DirectSum.decompose 𝒳 g.1 d : X) := by
      have h1 : ∀ z : D,
          ((DirectSum.decompose (submoduleGrade 𝒳 D) z d : submoduleGrade 𝒳 D d) : D).1 =
            (DirectSum.decompose 𝒳 z.1 d : X) := by
        intro z
        conv_rhs => rw [← DirectSum.sum_support_decompose (submoduleGrade 𝒳 D) z]
        have hval : (∑ j ∈ (DirectSum.decompose (submoduleGrade 𝒳 D) z).support,
            (DirectSum.decompose (submoduleGrade 𝒳 D) z j : D)).1 =
            ∑ j ∈ (DirectSum.decompose (submoduleGrade 𝒳 D) z).support,
              ((DirectSum.decompose (submoduleGrade 𝒳 D) z j : submoduleGrade 𝒳 D j) : D).1 :=
          map_sum D.subtype _ _
        rw [hval, DirectSum.decompose_sum, DFinsupp.finsetSum_apply, Submodule.coe_sum]
        by_cases hdz : d ∈ (DirectSum.decompose (submoduleGrade 𝒳 D) z).support
        · rw [Finset.sum_eq_single d]
          · exact (DirectSum.decompose_of_mem_same 𝒳
              (mem_submoduleGrade.mp (DirectSum.decompose (submoduleGrade 𝒳 D) z d).2)).symm
          · intro j _ hjd
            exact DirectSum.decompose_of_mem_ne 𝒳
              (mem_submoduleGrade.mp (DirectSum.decompose (submoduleGrade 𝒳 D) z j).2) hjd
          · intro hnot; exact absurd hdz hnot
        · have hlhs : ((DirectSum.decompose (submoduleGrade 𝒳 D) z d :
              submoduleGrade 𝒳 D d) : D).1 = 0 := by
            rw [DFinsupp.notMem_support_iff.mp hdz]; rfl
          rw [hlhs]
          symm
          refine Finset.sum_eq_zero fun j hj ↦ ?_
          have hjd : j ≠ d := fun h ↦ hdz (h ▸ hj)
          exact DirectSum.decompose_of_mem_ne 𝒳
            (mem_submoduleGrade.mp (DirectSum.decompose (submoduleGrade 𝒳 D) z j).2) hjd
      exact h1 g
    have hgd_kill : ∀ r ∈ ℛ (k_fn g), r • gd.1 = 0 := by
      intro r hr
      rw [hgd_eq]
      have hsum : r • g.1 = ∑ j ∈ (DirectSum.decompose 𝒳 g.1).support,
          r • (DirectSum.decompose 𝒳 g.1 j : X) := by
        conv_lhs => rw [← DirectSum.sum_support_decompose 𝒳 g.1, Finset.smul_sum]
      have h0 : r • g.1 = 0 :=
        hk_fn g r (IsStandardGraded.grade_ge_le_irrelevant_pow ℛ (le_refl _) hr)
      rw [h0] at hsum
      have hdec := congrArg (fun z : X ↦ (DirectSum.decompose 𝒳 z ((k_fn g : ℤ) + d) : X)) hsum.symm
      rw [DirectSum.decompose_zero, DirectSum.zero_apply, Submodule.coe_zero,
        DirectSum.decompose_sum, DFinsupp.finsetSum_apply, Submodule.coe_sum] at hdec
      by_cases hdg : d ∈ (DirectSum.decompose 𝒳 g.1).support
      · rw [Finset.sum_eq_single d] at hdec
        · have hrm : r • (DirectSum.decompose 𝒳 g.1 d : X) ∈ 𝒳 ((k_fn g : ℤ) + d) :=
            (nat_vadd_int (k_fn g) d) ▸
              hX.isGradedMod.graded_smul.smul_mem hr (SetLike.coe_mem _)
          rwa [DirectSum.decompose_of_mem_same 𝒳 hrm] at hdec
        · intro j _ hjd
          have hrm : r • (DirectSum.decompose 𝒳 g.1 j : X) ∈ 𝒳 ((k_fn g : ℤ) + j) :=
            (nat_vadd_int (k_fn g) j) ▸
              hX.isGradedMod.graded_smul.smul_mem hr (SetLike.coe_mem _)
          exact DirectSum.decompose_of_mem_ne 𝒳 hrm (by omega)
        · intro hnot; exact absurd hdg hnot
      · rw [DFinsupp.notMem_support_iff.mp hdg, Submodule.coe_zero, smul_zero]
    have hgd_pow := (forall_mem_irrelevant_pow_smul_eq_zero_iff ℛ (k_fn g) gd.1).mpr hgd_kill
    have hrm_mem : (DirectSum.decompose ℛ (coeff g) m : R) ∈
        (HomogeneousIdeal.irrelevant ℛ).toIdeal ^ k_fn g :=
      IsStandardGraded.grade_ge_le_irrelevant_pow ℛ hk_le_m (SetLike.coe_mem _)
    rw [hgd_pow _ hrm_mem, DirectSum.decompose_zero, DirectSum.zero_apply, Submodule.coe_zero]
  · exact DirectSum.decompose_of_mem_ne 𝒳 hmem_md hmd

/-- **Proposition 4.1 (`\label{mod}`, part 1)**: `H^0_{ℛ_+}(X ⧸ H^0_{ℛ_+}(X)) = ⊥`. -/
theorem irrelevantTorsion_quotient_irrelevantTorsion_eq_bot {A R X : Type u}
    [CommRing A] [CommRing R] [Algebra A R]
    (ℛ : ℕ → Submodule A R) [GradedAlgebra ℛ] [IsStandardGraded A ℛ]
    [AddCommGroup X] [Module R X] :
    irrelevantTorsion ℛ (X ⧸ irrelevantTorsion ℛ X) = ⊥ := by
  classical
  let D := irrelevantTorsion ℛ X
  rw [eq_bot_iff]
  intro q hq
  obtain ⟨x, rfl⟩ := Submodule.mkQ_surjective D q
  obtain ⟨s, hs⟩ := mem_irrelevantTorsion_iff_grade.mp hq
  have hs_mem : ∀ r ∈ ℛ s, r • x ∈ D := by
    intro r hr
    rw [← Submodule.Quotient.mk_eq_zero D]
    exact hs r hr
  have := IsStandardGraded.moduleFinite_grade ℛ s
  obtain ⟨G_s, hGs⟩ := Module.Finite.fg_top (R := A) (M := ℛ s)
  choose k_fn hk_fn using fun g : ℛ s ↦ mem_irrelevantTorsion_iff.mp (hs_mem g.1 g.2)
  let l : ℕ := G_s.sup k_fn
  have hkill_s : ∀ u : ℛ s, u ∈ Submodule.span A (G_s : Set (ℛ s)) →
      ∀ w ∈ ℛ l, w • (u.1 • x) = 0 := by
    intro u hu
    induction hu using Submodule.span_induction with
    | mem g hg =>
      intro w hw
      have hwl : w ∈ (HomogeneousIdeal.irrelevant ℛ).toIdeal ^ k_fn g :=
        IsStandardGraded.grade_ge_le_irrelevant_pow ℛ (Finset.le_sup hg) hw
      exact hk_fn g w hwl
    | zero =>
      intro w _; simp
    | add u₁ u₂ _ _ ih₁ ih₂ =>
      intro w hw
      change w • ((u₁.1 + u₂.1) • x) = 0
      rw [add_smul, smul_add, ih₁ w hw, ih₂ w hw, add_zero]
    | smul a u' _ ih' =>
      intro w hw
      change w • ((a • u'.1) • x) = 0
      rw [Algebra.smul_def, mul_smul, smul_comm w (algebraMap A R a), ih' w hw, smul_zero]
  have hx_mem : x ∈ D := by
    refine mem_irrelevantTorsion_iff_grade.mpr ⟨l + s, fun z hz ↦ ?_⟩
    rw [IsStandardGraded.grade_add_eq_mul ℛ l s] at hz
    refine Submodule.mul_induction_on hz ?_ ?_
    · intro w hw u hu
      rw [mul_smul]
      exact hkill_s ⟨u, hu⟩ (hGs ▸ Submodule.mem_top) w hw
    · intro z₁ z₂ h₁ h₂
      rw [add_smul, h₁, h₂, add_zero]
  rw [Submodule.mem_bot]
  exact (Submodule.Quotient.mk_eq_zero D).mpr hx_mem

/-- **Proposition 4.1 (`\label{mod}`, part 2)**: For any `X ∈ ^*Mod_f(ℛ)`, `X ⧸ H^0_{ℛ_+}(X)` is
quasi-finite. -/
theorem InLModF.isQuasiFinite_quotient_irrelevantTorsion {A R X : Type u}
    [CommRing A] [CommRing R] [Algebra A R]
    {ℛ : ℕ → Submodule A R} [GradedAlgebra ℛ] [IsStandardGraded A ℛ]
    [AddCommGroup X] [Module R X] [Module A X] [IsScalarTower A R X]
    {𝒳 : ℤ → Submodule A X} (hX : InLModF ℛ 𝒳) :
    IsQuasiFinite ℛ (quotientGrade 𝒳 (irrelevantTorsion ℛ X)) := by
  let _ := hX.isGradedMod
  let _ := hX.isGradedMod.decomposition
  have hhom := isHomogeneousSubmodule_irrelevantTorsion ℛ 𝒳
  refine isQuasiFinite_iff.mpr ⟨hX.quotient (irrelevantTorsion ℛ X) hhom, 0, fun n _ ↦ ?_⟩
  rw [eq_bot_iff]
  intro y _
  let z : X ⧸ irrelevantTorsion ℛ X := y.1
  have hz : z ∈ irrelevantTorsion ℛ (X ⧸ irrelevantTorsion ℛ X) := y.2
  rw [irrelevantTorsion_quotient_irrelevantTorsion_eq_bot ℛ, Submodule.mem_bot] at hz
  rw [Submodule.mem_bot]
  exact Subtype.ext hz

end QuasiFinite

/-! ### Associated primes of graded modules, Proposition 4.2, Proposition 4.4, Theorem 4.5 -/

section AssociatedPrimesStability

/-- Over a Noetherian base ring `A`, the associated primes of any `ℤ`-graded `R`-module `X` over
`A` equal the union of the associated primes of its homogeneous pieces `𝒳 n`. -/
theorem associatedPrimes_graded_eq_iUnion {A R X : Type u}
    [CommRing A] [CommRing R] [Algebra A R] [IsNoetherianRing A]
    (ℛ : ℕ → Submodule A R) [GradedAlgebra ℛ]
    [AddCommGroup X] [Module R X] [Module A X] [IsScalarTower A R X]
    (𝒳 : ℤ → Submodule A X) [hX : IsGradedMod ℛ 𝒳] :
    associatedPrimes A X = ⋃ n : ℤ, associatedPrimes A (𝒳 n) := by
  classical
  let _ := hX.decomposition
  apply Set.Subset.antisymm
  · intro P hP
    rw [AssociatedPrimes.mem_iff, isAssociatedPrime_iff] at hP
    obtain ⟨hP_prime, x, hxP⟩ := hP
    let S := (DirectSum.decompose 𝒳 x).support
    have hcomp_smul : ∀ (a : A) (n : ℤ),
        (DirectSum.decompose 𝒳 (a • x) n : X) = a • (DirectSum.decompose 𝒳 x n : X) := by
      intro a n
      change ((DirectSum.decomposeLinearEquiv 𝒳 : X ≃ₗ[A] ⨁ k, 𝒳 k) (a • x) n : X) = _
      rw [map_smul, DFinsupp.smul_apply, SetLike.val_smul]; rfl
    have hP_le : ∀ n : ℤ, P ≤ (⊥ : Submodule A X).colon {(DirectSum.decompose 𝒳 x n : X)} := by
      intro n a ha
      have hax : a • x = 0 := by
        have ha' : a ∈ (⊥ : Submodule A X).colon {x} := hxP ▸ ha
        simpa [Submodule.mem_colon_singleton] using ha'
      rw [Submodule.mem_colon_singleton, Submodule.mem_bot, ← hcomp_smul, hax,
        DirectSum.decompose_zero, DirectSum.zero_apply, Submodule.coe_zero]
    have hex_eq : ∃ n ∈ S, (⊥ : Submodule A X).colon {(DirectSum.decompose 𝒳 x n : X)} = P := by
      by_contra! hne
      have hex_b : ∀ n : S, ∃ b : A, b • (DirectSum.decompose 𝒳 x n.1 : X) = 0 ∧ b ∉ P := by
        intro n
        have hlt : P < (⊥ : Submodule A X).colon {(DirectSum.decompose 𝒳 x n.1 : X)} :=
          lt_of_le_of_ne (hP_le n.1) (hne n.1 n.2).symm
        obtain ⟨b, hb_mem, hb_not⟩ := Set.exists_of_ssubset hlt
        exact ⟨b, by simpa [Submodule.mem_colon_singleton] using hb_mem, hb_not⟩
      choose b hb_zero hb_not using hex_b
      let B : A := ∏ n : S, b n
      have hB_not : B ∉ P := P.primeCompl.prod_mem fun n _ ↦ hb_not n
      have hBx : B • x = 0 := by
        conv_lhs => rw [← DirectSum.sum_support_decompose 𝒳 x, Finset.smul_sum]
        refine Finset.sum_eq_zero fun n hn ↦ ?_
        obtain ⟨c, hc⟩ := Finset.dvd_prod_of_mem b (Finset.mem_univ (⟨n, hn⟩ : S))
        change (∏ m : S, b m) • (DirectSum.decompose 𝒳 x n : X) = 0
        rw [hc, mul_comm, mul_smul, hb_zero ⟨n, hn⟩, smul_zero]
      have hB_mem : B ∈ P := by
        rw [hxP, Submodule.mem_colon_singleton, Submodule.mem_bot]
        exact hBx
      exact hB_not hB_mem
    obtain ⟨n, _, hn_eq⟩ := hex_eq
    refine Set.mem_iUnion.mpr ⟨n, (isAssociatedPrime_iff).mpr ⟨hP_prime,
      DirectSum.decompose 𝒳 x n, ?_⟩⟩
    ext a
    rw [← hn_eq, Submodule.mem_colon_singleton, Submodule.mem_colon_singleton,
      Submodule.mem_bot, Submodule.mem_bot]
    exact ⟨fun h ↦ Subtype.ext h, fun h ↦ congrArg Subtype.val h⟩
  · refine Set.iUnion_subset fun n ↦ ?_
    exact associatedPrimes.subset_of_injective (𝒳 n).injective_subtype

/-- Associated primes of a finite product `Fin s → M` lie in `associatedPrimes A M`. -/
theorem associatedPrimes_pi_subset {A M : Type u} [CommRing A] [AddCommGroup M] [Module A M] :
    ∀ s : ℕ, associatedPrimes A (Fin s → M) ⊆ associatedPrimes A M
  | 0 => by
    rw [associatedPrimes.eq_empty_of_subsingleton]
    exact Set.empty_subset _
  | s + 1 => by
    let eqv : (Fin (s + 1) → M) ≃ₗ[A] M × (Fin s → M) :=
      { toFun f := (f 0, fun i ↦ f i.succ)
        invFun p := Fin.cons p.1 p.2
        left_inv f := Fin.cons_self_tail f
        right_inv := fun ⟨x, f⟩ ↦ by ext <;> simp
        map_add' _ _ := rfl
        map_smul' _ _ := rfl }
    rw [LinearEquiv.AssociatedPrimes.eq eqv, associatedPrimes.prod]
    exact Set.union_subset Set.Subset.rfl (associatedPrimes_pi_subset s)

/-- Multiplication by homogeneous generators of `ℛ 1` induces an `A`-linear map
`𝒳 n →ₗ[A] (Fin s → 𝒳 (n + 1))`. -/
private def smulGeneratorsPieceMap {A R X : Type u} [CommRing A] [CommRing R] [Algebra A R]
    (ℛ : ℕ → Submodule A R) [GradedAlgebra ℛ]
    [AddCommGroup X] [Module R X] [Module A X] [IsScalarTower A R X]
    (𝒳 : ℤ → Submodule A X) [hX : IsGradedMod ℛ 𝒳]
    {s : ℕ} (gen : Fin s → ℛ 1) (n : ℤ) :
    𝒳 n →ₗ[A] (Fin s → 𝒳 (n + 1)) where
  toFun x i := ⟨(gen i).1 • x.1, by
    have hmem : (gen i).1 • x.1 ∈ 𝒳 (1 +ᵥ n) := hX.graded_smul.smul_mem (gen i).2 x.2
    simpa [nat_vadd_int, add_comm] using hmem⟩
  map_add' x y := by ext i; exact smul_add (gen i).1 x.1 y.1
  map_smul' a x := by
    ext i
    change (gen i).1 • (a • x.1) = a • ((gen i).1 • x.1)
    rw [← algebraMap_smul R a x.1, ← algebraMap_smul R a ((gen i).1 • x.1), smul_comm]

private lemma injective_smulGeneratorsPieceMap_of_torsion_eq_bot {A R X : Type u}
    [CommRing A] [CommRing R] [Algebra A R]
    (ℛ : ℕ → Submodule A R) [GradedAlgebra ℛ] [IsStandardGraded A ℛ]
    [AddCommGroup X] [Module R X] [Module A X] [IsScalarTower A R X]
    (𝒳 : ℤ → Submodule A X) [IsGradedMod ℛ 𝒳]
    {s : ℕ} {p : (Fin s → A) →ₗ[A] ℛ 1} (hp : Function.Surjective p)
    (htors : irrelevantTorsion ℛ X = ⊥) (n : ℤ) :
    Function.Injective (smulGeneratorsPieceMap ℛ 𝒳 (fun i ↦ p (Pi.single i 1)) n) := by
  rw [← LinearMap.ker_eq_bot, eq_bot_iff]
  intro x hx
  rw [Submodule.mem_bot]
  have hx_kill : ∀ r ∈ ℛ 1, r • x.1 = 0 := by
    intro r hr
    obtain ⟨v, hv⟩ := hp ⟨r, hr⟩
    have hv_sum : v = ∑ i : Fin s, v i • Pi.single i 1 := by
      ext i; simp [Finset.sum_apply, Pi.single_apply]
    have hr_eq : r = ∑ i : Fin s, v i • (p (Pi.single i 1)).1 := by
      have h1 : r = (p v).1 := congrArg Subtype.val hv.symm
      rw [hv_sum, map_sum, Submodule.coe_sum] at h1
      rw [h1]
      exact Finset.sum_congr rfl fun i _ ↦ by rw [map_smul, SetLike.val_smul]
    rw [hr_eq, Finset.sum_smul]
    refine Finset.sum_eq_zero fun i _ ↦ ?_
    rw [Algebra.smul_def, mul_smul]
    have hi0 : (p (Pi.single i 1)).1 • x.1 = 0 :=
      congrArg Subtype.val (congrFun (LinearMap.mem_ker.mp hx) i)
    rw [hi0, smul_zero]
  have hx_mem : x.1 ∈ irrelevantTorsion ℛ X :=
    mem_irrelevantTorsion_iff_grade.mpr ⟨1, hx_kill⟩
  rw [htors, Submodule.mem_bot] at hx_mem
  exact Subtype.ext hx_mem

/-- **Proposition 4.2 (`\label{ass-qf}`)**: If `X ∈ ^*Mod_f(ℛ)` is quasi-finite, then
`Ass_A(X_n) ⊆ Ass_A(X_{n+1})` for all `n ≫ 0`. -/
theorem associatedPrimes_mono_eventually_of_isQuasiFinite {A R X : Type u}
    [CommRing A] [CommRing R] [Algebra A R]
    {ℛ : ℕ → Submodule A R} [GradedAlgebra ℛ] [IsStandardGraded A ℛ]
    [AddCommGroup X] [Module R X] [Module A X] [IsScalarTower A R X]
    {𝒳 : ℤ → Submodule A X} (hX : IsQuasiFinite ℛ 𝒳) :
    ∃ n₀ : ℤ, ∀ n ≥ n₀, associatedPrimes A (𝒳 n) ⊆ associatedPrimes A (𝒳 (n + 1)) := by
  classical
  obtain ⟨hXL, n₀, hn₀⟩ := isQuasiFinite_iff.mp hX
  let _ := hXL.isGradedMod
  let _ := hXL.isGradedMod.decomposition
  let D := irrelevantTorsion ℛ X
  have hD_hom := isHomogeneousSubmodule_irrelevantTorsion ℛ 𝒳
  let 𝒴 := quotientGrade 𝒳 D
  have : IsGradedMod ℛ 𝒴 := isGradedMod_quotientGrade hD_hom
  have hY_tors : irrelevantTorsion ℛ (X ⧸ D) = ⊥ :=
    irrelevantTorsion_quotient_irrelevantTorsion_eq_bot ℛ
  have := (isStandardGraded_iff ℛ).mp ‹_› |>.2.2.2
  obtain ⟨s, p, hp⟩ := Module.Finite.exists_fin' A (ℛ 1)
  have heqv : ∀ k ≥ n₀, Nonempty (𝒳 k ≃ₗ[A] 𝒴 k) := by
    intro k hk
    let f_k := gradedPieceLinearMap (isGradedHom_mkQ 𝒳 D) k
    have hf_surj := surjective_gradedPieceLinearMap (ℛ := ℛ) (isGradedHom_mkQ 𝒳 D)
      (Submodule.mkQ_surjective D) k
    have hf_inj : Function.Injective f_k := by
      rw [← LinearMap.ker_eq_bot, eq_bot_iff]
      intro x hx
      rw [LinearMap.mem_ker] at hx
      have hx0 : D.mkQ x.1 = 0 := by simpa [f_k] using congrArg Subtype.val hx
      have hxD : x.1 ∈ D := (Submodule.Quotient.mk_eq_zero D).mp hx0
      have hy : (⟨x.1, hxD⟩ : D) ∈ submoduleGrade 𝒳 D k := mem_submoduleGrade.mpr x.2
      rw [hn₀ k hk, Submodule.mem_bot] at hy
      rw [Submodule.mem_bot]
      exact Subtype.ext (congrArg (Subtype.val : D → X) hy)
    exact ⟨LinearEquiv.ofBijective f_k ⟨hf_inj, hf_surj⟩⟩
  refine ⟨n₀, fun n hn ↦ ?_⟩
  obtain ⟨e_n⟩ := heqv n hn
  obtain ⟨e_n1⟩ := heqv (n + 1) (by omega)
  rw [LinearEquiv.AssociatedPrimes.eq e_n, LinearEquiv.AssociatedPrimes.eq e_n1]
  have hinj := injective_smulGeneratorsPieceMap_of_torsion_eq_bot ℛ 𝒴 hp hY_tors n
  exact (associatedPrimes.subset_of_injective hinj).trans (associatedPrimes_pi_subset s)

/-- **Section 4 definition (line 456)**: A `ℤ`-graded family `𝒳` of `A`-modules has *stable
associated primes* if `Ass_A(𝒳 n) = Ass_A(𝒳 n₀)` for all `n ≥ n₀`. -/
def HasStableAss (A : Type u) {X : Type u} [CommRing A] [AddCommGroup X] [Module A X]
    (𝒳 : ℤ → Submodule A X) : Prop :=
  ∃ n₀ : ℤ, ∀ n ≥ n₀, associatedPrimes A (𝒳 n) = associatedPrimes A (𝒳 n₀)

theorem hasStableAss_def (A : Type u) {X : Type u} [CommRing A] [AddCommGroup X] [Module A X]
    (𝒳 : ℤ → Submodule A X) :
    HasStableAss A 𝒳 =
      ∃ n₀ : ℤ, ∀ n ≥ n₀, associatedPrimes A (𝒳 n) = associatedPrimes A (𝒳 n₀) := by
  rfl

@[simp]
theorem hasStableAss_iff {A X : Type u} [CommRing A] [AddCommGroup X] [Module A X]
    {𝒳 : ℤ → Submodule A X} :
    HasStableAss A 𝒳 ↔
      ∃ n₀ : ℤ, ∀ n ≥ n₀, associatedPrimes A (𝒳 n) = associatedPrimes A (𝒳 n₀) := by
  rfl

/-- Any eventually increasing `ℤ`-indexed sequence of subsets of a finite set is eventually
constant. -/
theorem eventually_const_of_mono_of_subset_finite {α : Type*} {S : Set α} (hS : S.Finite)
    {F : ℤ → Set α} {n₀ : ℤ} (hsub : ∀ n ≥ n₀, F n ⊆ S)
    (hmono : ∀ n ≥ n₀, F n ⊆ F (n + 1)) :
    ∃ N : ℤ, ∀ n ≥ N, F n = F N := by
  classical
  have hmono_le : ∀ {a b : ℤ}, n₀ ≤ a → a ≤ b → F a ⊆ F b := by
    intro a b ha hab
    let k : ℕ := (b - a).toNat
    have hbk : b = a + (k : ℤ) := by omega
    rw [hbk]
    clear hbk hab
    induction k with
    | zero => simp
    | succ k ih =>
      have hstep := hmono (a + (k : ℤ)) (by omega)
      have hcast : a + ((k + 1 : ℕ) : ℤ) = a + (k : ℤ) + 1 := by omega
      rw [hcast]
      exact ih.trans hstep
  let U : Set α := ⋃ k : ℕ, F (n₀ + (k : ℤ))
  have hU_fin : U.Finite := hS.subset (Set.iUnion_subset fun k ↦ hsub _ (by omega))
  let _ : Fintype U := hU_fin.fintype
  choose k_fn hk_fn using fun u : U ↦ Set.mem_iUnion.mp u.2
  let K : ℕ := Finset.univ.sup k_fn
  let N : ℤ := n₀ + (K : ℤ)
  refine ⟨N, fun n hn ↦ Set.Subset.antisymm (fun x hx ↦ ?_) (hmono_le (by omega) hn)⟩
  let m : ℕ := (n - n₀).toNat
  have hnm : n = n₀ + (m : ℤ) := by omega
  have hxU : x ∈ U := Set.mem_iUnion.mpr ⟨m, hnm ▸ hx⟩
  let u₀ : U := ⟨x, hxU⟩
  have hk_le : k_fn u₀ ≤ K := Finset.le_sup (Finset.mem_univ u₀)
  exact hmono_le (by omega) (by omega) (hk_fn u₀)

/-- **Proposition 4.4 (`\label{exact}`, part 2)**: Let `X ∈ ^*Mod_f(ℛ)` and `Y = X ⧸ H^0_{ℛ_+}(X)`.
If `P ∈ Ass_A(Y_s)`, then `P ∈ Ass_A(X_{s + r})` for some `r ≥ 1`. -/
theorem exists_mem_associatedPrimes_add_of_mem_quotient_irrelevantTorsion {A R X : Type u}
    [CommRing A] [CommRing R] [Algebra A R] [IsNoetherianRing A]
    {ℛ : ℕ → Submodule A R} [GradedAlgebra ℛ] [IsStandardGraded A ℛ]
    [AddCommGroup X] [Module R X] [Module A X] [IsScalarTower A R X]
    {𝒳 : ℤ → Submodule A X} (hX : InLModF ℛ 𝒳) {s : ℤ} {P : Ideal A}
    (hP : P ∈ associatedPrimes A (quotientGrade 𝒳 (irrelevantTorsion ℛ X) s)) :
    ∃ r : ℕ, 1 ≤ r ∧ P ∈ associatedPrimes A (𝒳 (s + (r : ℤ))) := by
  classical
  let _ := hX.isGradedMod
  let _ := hX.isGradedMod.decomposition
  let D := irrelevantTorsion ℛ X
  let 𝒴 := quotientGrade 𝒳 D
  rw [AssociatedPrimes.mem_iff, isAssociatedPrime_iff] at hP
  obtain ⟨hP_prime, y_q, hPy⟩ := hP
  rcases mem_quotientGrade.mp y_q.2 with ⟨y, hy_s, hy_mk⟩
  have ha_mem_D : ∀ a ∈ P, a • y ∈ D := by
    intro a ha
    have ha_col : a ∈ (⊥ : Submodule A (𝒴 s)).colon {y_q} := hPy ▸ ha
    have ha_zero : D.mkQ (a • y) = 0 := by
      have h1 := congrArg Subtype.val ((Submodule.mem_colon_singleton).mp ha_col)
      change a • y_q.1 = 0 at h1
      rw [← hy_mk] at h1
      simpa using h1
    exact (Submodule.Quotient.mk_eq_zero D).mp ha_zero
  obtain ⟨G_P, hGP⟩ := (isNoetherianRing_iff_ideal_fg A).mp ‹_› P
  choose k_P hk_P using fun g : G_P ↦ mem_irrelevantTorsion_iff.mp (ha_mem_D g.1 (hGP ▸
    Ideal.subset_span g.2))
  let l : ℕ := max 1 (Finset.univ.sup k_P)
  have hl_ge_one : 1 ≤ l := le_max_left 1 _
  have hPl_zero : ∀ a ∈ P, ∀ r ∈ ℛ l, r • (a • y) = 0 := by
    intro a ha
    rw [← hGP] at ha
    induction ha using Submodule.span_induction with
    | mem z hz =>
      intro r hr
      have hkl : k_P ⟨z, hz⟩ ≤ l :=
        le_trans (Finset.le_sup (Finset.mem_univ (⟨z, hz⟩ : G_P))) (le_max_right 1 _)
      exact hk_P ⟨z, hz⟩ r (IsStandardGraded.grade_ge_le_irrelevant_pow ℛ hkl hr)
    | zero => intro r _; simp
    | add a₁ a₂ _ _ ih₁ ih₂ =>
      intro r hr
      rw [add_smul, smul_add, ih₁ r hr, ih₂ r hr, add_zero]
    | smul c a' _ ih' =>
      intro r hr
      change r • ((c * a') • y) = 0
      rw [mul_smul, ← algebraMap_smul R c (a' • y), smul_comm r (algebraMap A R c),
        ih' r hr, smul_zero]
  have := IsStandardGraded.moduleFinite_grade ℛ l
  obtain ⟨G_l, hGl⟩ := Module.Finite.fg_top (R := A) (M := ℛ l)
  let elem_l : ℛ l → 𝒳 (s + (l : ℤ)) := fun w ↦
    ⟨w.1 • y, by
      have hmem : w.1 • y ∈ 𝒳 (l +ᵥ s) := hX.isGradedMod.graded_smul.smul_mem w.2 hy_s
      simpa [nat_vadd_int, add_comm] using hmem⟩
  let W : Submodule A (𝒳 (s + (l : ℤ))) := Submodule.span A (elem_l '' (G_l : Set (ℛ l)))
  have : Module.Finite A W :=
    Module.Finite.iff_fg.mpr ⟨G_l.image elem_l, by rw [Finset.coe_image]⟩
  have hann_eq : Module.annihilator A W = P := by
    apply le_antisymm
    · intro t ht
      rw [Module.mem_annihilator] at ht
      have hty_kill : ∀ w : ℛ l, w ∈ Submodule.span A (G_l : Set (ℛ l)) →
          w.1 • (t • y) = 0 := by
        intro w hw
        induction hw using Submodule.span_induction with
        | mem g hg =>
          have htg : t • elem_l g = 0 :=
            congrArg Subtype.val (ht ⟨elem_l g, Submodule.subset_span ⟨g, hg, rfl⟩⟩)
          have htg' : t • (g.1 • y) = 0 := congrArg Subtype.val htg
          rw [← algebraMap_smul R t y, smul_comm, algebraMap_smul R t (g.1 • y)]
          exact htg'
        | zero => simp
        | add w₁ w₂ _ _ ih₁ ih₂ =>
          change (w₁.1 + w₂.1) • (t • y) = 0
          rw [add_smul, ih₁, ih₂, add_zero]
        | smul c w' _ ih' =>
          change (c • w'.1) • (t • y) = 0
          rw [Algebra.smul_def, mul_smul, ih', smul_zero]
      have hty_D : t • y ∈ D :=
        mem_irrelevantTorsion_iff_grade.mpr ⟨l, fun r hr ↦
          hty_kill ⟨r, hr⟩ (hGl ▸ Submodule.mem_top)⟩
      have hty_q : t • y_q = 0 := by
        apply Subtype.ext
        change t • y_q.1 = 0
        rw [← hy_mk, ← algebraMap_smul R t (D.mkQ y), ← map_smul, algebraMap_smul]
        exact (Submodule.Quotient.mk_eq_zero D).mpr hty_D
      rw [hPy, Submodule.mem_colon_singleton, Submodule.mem_bot]
      exact hty_q
    · intro a ha
      rw [Module.mem_annihilator]
      rintro ⟨z, hz⟩
      apply Subtype.ext
      change a • z = 0
      induction hz using Submodule.span_induction with
      | mem u hu =>
        rcases hu with ⟨g, _, rfl⟩
        apply Subtype.ext
        change a • (g.1 • y) = 0
        rw [← algebraMap_smul R a (g.1 • y), smul_comm, algebraMap_smul]
        exact hPl_zero a ha g.1 g.2
      | zero => exact smul_zero a
      | add u₁ u₂ _ _ ih₁ ih₂ => rw [smul_add, ih₁, ih₂, add_zero]
      | smul c u' _ ih' => rw [smul_comm, ih', smul_zero]
  have hP_min : P ∈ (Module.annihilator A W).minimalPrimes := by
    rw [hann_eq]
    exact ⟨⟨hP_prime, le_rfl⟩, fun _ hQ _ ↦ hQ.2⟩
  have hP_W : P ∈ associatedPrimes A W :=
    Module.associatedPrimes.minimalPrimes_annihilator_subset_associatedPrimes A W hP_min
  exact ⟨l, hl_ge_one, associatedPrimes.subset_of_injective W.injective_subtype hP_W⟩

/-- **Proposition 4.4 (`\label{exact}`, part 1)**: For `X ∈ ^*Mod_f(ℛ)` and `Y = X ⧸ H^0_{ℛ_+}(X)`,
`Ass_A(X) = Ass_A(Y) ∪ Ass_A(H^0_{ℛ_+}(X))`. -/
theorem associatedPrimes_eq_union_irrelevantTorsion {A R X : Type u}
    [CommRing A] [CommRing R] [Algebra A R] [IsNoetherianRing A]
    {ℛ : ℕ → Submodule A R} [GradedAlgebra ℛ] [IsStandardGraded A ℛ]
    [AddCommGroup X] [Module R X] [Module A X] [IsScalarTower A R X]
    {𝒳 : ℤ → Submodule A X} (hX : InLModF ℛ 𝒳) :
    associatedPrimes A X =
      associatedPrimes A (X ⧸ irrelevantTorsion ℛ X) ∪
        associatedPrimes A (irrelevantTorsion ℛ X) := by
  let _ := hX.isGradedMod
  let _ := hX.isGradedMod.decomposition
  let D := irrelevantTorsion ℛ X
  have hD_hom := isHomogeneousSubmodule_irrelevantTorsion ℛ 𝒳
  have : IsGradedMod ℛ (quotientGrade 𝒳 D) := isGradedMod_quotientGrade hD_hom
  apply Set.Subset.antisymm
  · rw [Set.union_comm]
    exact associatedPrimes.subset_union_of_exact
      (f := D.subtype.restrictScalars A) (g := D.mkQ.restrictScalars A)
      D.injective_subtype
      (LinearMap.exact_iff.mpr (by ext z; simp))
  · refine Set.union_subset ?_
      (associatedPrimes.subset_of_injective (f := D.subtype.restrictScalars A) D.injective_subtype)
    intro P hP
    rw [associatedPrimes_graded_eq_iUnion ℛ (quotientGrade 𝒳 D), Set.mem_iUnion] at hP
    obtain ⟨s, hPs⟩ := hP
    obtain ⟨r, _, hPx⟩ :=
      exists_mem_associatedPrimes_add_of_mem_quotient_irrelevantTorsion hX hPs
    rw [associatedPrimes_graded_eq_iUnion ℛ 𝒳]
    exact Set.mem_iUnion.mpr ⟨s + (r : ℤ), hPx⟩

/-- **Theorem 4.5 (`\label{ass-stable}`)**: Let `X ∈ ^*Mod_f(ℛ)` with `Ass_A(X)` finite. If
`Ass_A(H^0_{ℛ_+}(X)_n)` is stable for `n ≫ 0`, then `Ass_A(X_n)` is stable for `n ≫ 0`. -/
theorem hasStableAss_of_finite_of_irrelevantTorsion_stable {A R X : Type u}
    [CommRing A] [CommRing R] [Algebra A R] [IsNoetherianRing A]
    {ℛ : ℕ → Submodule A R} [GradedAlgebra ℛ] [IsStandardGraded A ℛ]
    [AddCommGroup X] [Module R X] [Module A X] [IsScalarTower A R X]
    {𝒳 : ℤ → Submodule A X} (hX : InLModF ℛ 𝒳)
    (hfin : (associatedPrimes A X).Finite)
    (hD_stab : HasStableAss A (submoduleGrade 𝒳 (irrelevantTorsion ℛ X))) :
    HasStableAss A 𝒳 := by
  classical
  let _ := hX.isGradedMod
  let _ := hX.isGradedMod.decomposition
  let D := irrelevantTorsion ℛ X
  have hD_hom := isHomogeneousSubmodule_irrelevantTorsion ℛ 𝒳
  let 𝒟 := submoduleGrade 𝒳 D
  let 𝒴 := quotientGrade 𝒳 D
  have : IsGradedMod ℛ 𝒟 := isGradedMod_submoduleGrade hD_hom
  have : IsGradedMod ℛ 𝒴 := isGradedMod_quotientGrade hD_hom
  have hY_tors : irrelevantTorsion ℛ (X ⧸ D) = ⊥ :=
    irrelevantTorsion_quotient_irrelevantTorsion_eq_bot ℛ
  have := (isStandardGraded_iff ℛ).mp ‹_› |>.2.2.2
  obtain ⟨l, p, hp⟩ := Module.Finite.exists_fin' A (ℛ 1)
  let gen : Fin l → ℛ 1 := fun i ↦ p (Pi.single i 1)
  obtain ⟨n₀, hn₀⟩ := hasStableAss_iff.mp hD_stab
  have hmono : ∀ n ≥ n₀, associatedPrimes A (𝒳 n) ⊆ associatedPrimes A (𝒳 (n + 1)) := by
    intro n hn Q hQ
    by_cases hQD : Q ∈ associatedPrimes A (𝒟 n)
    · have hQD1 : Q ∈ associatedPrimes A (𝒟 (n + 1)) := by
        rw [hn₀ (n + 1) (by omega), ← hn₀ n hn]
        exact hQD
      exact associatedPrimes.subset_of_injective
        (injective_gradedPieceLinearMap (isGradedHom_subtype 𝒳 D) D.injective_subtype (n + 1)) hQD1
    · rw [AssociatedPrimes.mem_iff, isAssociatedPrime_iff] at hQ
      obtain ⟨hQ_prime, x, hxQ⟩ := hQ
      let ι_n := gradedPieceLinearMap (isGradedHom_subtype 𝒳 D) n
      let π_n := gradedPieceLinearMap (isGradedHom_mkQ 𝒳 D) n
      let π_n1 := gradedPieceLinearMap (isGradedHom_mkQ 𝒳 D) (n + 1)
      have hex_n := exact_gradedPieceLinearMap (ℛ := ℛ) (isGradedHom_subtype 𝒳 D)
        (isGradedHom_mkQ 𝒳 D) (LinearMap.exact_iff.mpr (by ext z; simp)) n
      let φ_X := smulGeneratorsPieceMap ℛ 𝒳 gen n
      let φ_Y := smulGeneratorsPieceMap ℛ 𝒴 gen n
      have hφY_inj := injective_smulGeneratorsPieceMap_of_torsion_eq_bot ℛ 𝒴 hp hY_tors n
      have hcomm : ∀ z : 𝒳 n, (fun i ↦ π_n1 (φ_X z i)) = φ_Y (π_n z) := by
        intro z; funext i; apply Subtype.ext
        simp [φ_X, φ_Y, π_n, π_n1, smulGeneratorsPieceMap]
      have hann_πx : (⊥ : Submodule A (𝒴 n)).colon {π_n x} = Q := by
        apply le_antisymm
        · intro s hs
          rw [Submodule.mem_colon_singleton, Submodule.mem_bot, ← map_smul] at hs
          obtain ⟨d, hd⟩ := (hex_n (s • x)).mp hs
          by_contra hs_not
          have hann_d : (⊥ : Submodule A (𝒟 n)).colon {d} = Q := by
            ext b
            rw [Submodule.mem_colon_singleton, Submodule.mem_bot]
            have hbd : b • d = 0 ↔ b • (s • x) = 0 := by
              refine ⟨fun h ↦ by rw [← hd, ← map_smul, h, map_zero], fun h ↦ ?_⟩
              apply injective_gradedPieceLinearMap (isGradedHom_subtype 𝒳 D) D.injective_subtype n
              rw [map_smul, hd, h, map_zero]
            rw [hbd, ← mul_smul]
            have hmem_iff : (b * s) • x = 0 ↔ b * s ∈ Q := by
              rw [hxQ, Submodule.mem_colon_singleton, Submodule.mem_bot]
            rw [hmem_iff]
            exact ⟨fun hbs ↦ (hQ_prime.mem_or_mem hbs).resolve_right hs_not,
              fun hb ↦ Ideal.mul_mem_right s Q hb⟩
          exact hQD ((isAssociatedPrime_iff).mpr ⟨hQ_prime, d, hann_d.symm⟩)
        · intro a ha
          have hax : a • x = 0 := by
            have ha' : a ∈ (⊥ : Submodule A (𝒳 n)).colon {x} := hxQ ▸ ha
            simpa [Submodule.mem_colon_singleton] using ha'
          rw [Submodule.mem_colon_singleton, Submodule.mem_bot, ← map_smul, hax, map_zero]
      have hann_φx : (⊥ : Submodule A (Fin l → 𝒳 (n + 1))).colon {φ_X x} = Q := by
        apply le_antisymm
        · intro a ha
          rw [Submodule.mem_colon_singleton, Submodule.mem_bot] at ha
          have ha_φY : a • φ_Y (π_n x) = 0 := by
            rw [← hcomm x]
            refine funext fun i ↦ ?_
            change a • π_n1 (φ_X x i) = 0
            rw [← map_smul]
            have hai : (a • φ_X x) i = 0 := congrFun ha i
            change a • (φ_X x i) = 0 at hai
            rw [hai, map_zero]
          have ha_πx : a • π_n x = 0 :=
            hφY_inj (by rw [map_smul, ha_φY, map_zero])
          rw [← hann_πx, Submodule.mem_colon_singleton, Submodule.mem_bot]
          exact ha_πx
        · intro a ha
          have hax : a • x = 0 := by
            have ha' : a ∈ (⊥ : Submodule A (𝒳 n)).colon {x} := hxQ ▸ ha
            simpa [Submodule.mem_colon_singleton] using ha'
          rw [Submodule.mem_colon_singleton, Submodule.mem_bot, ← map_smul, hax, map_zero]
      have hQ_pi : Q ∈ associatedPrimes A (Fin l → 𝒳 (n + 1)) :=
        (isAssociatedPrime_iff).mpr ⟨hQ_prime, φ_X x, hann_φx.symm⟩
      exact associatedPrimes_pi_subset l hQ_pi
  have hsub : ∀ n ≥ n₀, associatedPrimes A (𝒳 n) ⊆ associatedPrimes A X :=
    fun n _ ↦ associatedPrimes.subset_of_injective (𝒳 n).injective_subtype
  obtain ⟨N, hN⟩ := eventually_const_of_mono_of_subset_finite hfin hsub hmono
  exact hasStableAss_iff.mpr ⟨N, hN⟩

end AssociatedPrimesStability

end Papers.arxiv_2401_02751
