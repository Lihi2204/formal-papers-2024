module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: K. Mahesh Krishna, "Nonlinear Maccone-Pati
   Uncertainty Principle", arXiv:2402.08591, https://arxiv.org/abs/2402.08591. Original paper
   copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.InnerProductSpace.Basic
public import Mathlib.Analysis.Real.Sqrt
public import Mathlib.Basic.Complex.Basic

/-!
# Hilbert Space Uncertainty Principles

This module formalizes Section 1 (Introduction) of K. Mahesh Krishna, *Nonlinear Maccone-Pati
Uncertainty Principle* (`arXiv:2402.08591v1`), establishing the classical Hilbert-space uncertainty
principles for possibly unbounded symmetric operators `A : D_A →ₗ[ℂ] H` and `B : D_B →ₗ[ℂ] H` on a
complex inner product space `H` under standard Lean axioms (`propext`, `Classical.choice`,
`Quot.sound`).

## Main declarations

* `Papers.arxiv_2402_08591.IsSymmetricOn`: symmetry predicate `⟪A x, y⟫_ℂ = ⟪x, A y⟫_ℂ` for a
  complex-linear operator defined on a subspace `D : Submodule ℂ H`.
* `Papers.arxiv_2402_08591.operatorUncertainty`, `operatorUncertainty_sq_eq`,
  `operatorUncertainty_eq_sqrt`: standard deviation `Δ_h(A) := ‖A h - ⟪A h, h⟫_ℂ • h‖` and its
  variance and square-root identities at unit vectors `h ∈ D`.
* `Papers.arxiv_2402_08591.commutatorAt`, `anticommutatorAt`: commutator `[A, B] h` and
  anticommutator `{A, B} h` on the common second domain `h ∈ D_A ∩ D_B` with `A h ∈ D_B` and
  `B h ∈ D_A`.
* `Papers.arxiv_2402_08591.heisenberg_robertson_schrodinger`: the Schrödinger uncertainty
  inequality and covariance decomposition (`MACCONE-PATI.tex`, Section 1).
* `Papers.arxiv_2402_08591.heisenberg_robertson`: the three-step Heisenberg–Robertson
  uncertainty chain.
* `Papers.arxiv_2402_08591.maccone_pati_first`: the first Maccone–Pati variance-sum
  inequality.
* `Papers.arxiv_2402_08591.maccone_pati_second_plus`, `maccone_pati_second_minus`: the two
  conjugate branches of the second Maccone–Pati variance-sum inequality (recording the corrected
  sign pairing documented in `Papers/arxiv_2402_08591/Errata.lean`).
-/

@[expose] public section

open scoped InnerProductSpace

namespace Papers.arxiv_2402_08591

section SymmetricOperators

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]

/-- A complex-linear operator `A : D →ₗ[ℂ] H` defined on a linear subspace `D : Submodule ℂ H` is
symmetric on `D` if `⟪A x, y⟫_ℂ = ⟪x, A y⟫_ℂ` for all `x, y ∈ D`. -/
def IsSymmetricOn {D : Submodule ℂ H} (A : D →ₗ[ℂ] H) : Prop :=
  ∀ x y : D, ⟪A x, (y : H)⟫_ℂ = ⟪(x : H), A y⟫_ℂ

/-- Equational unfolding of `IsSymmetricOn`. -/
theorem isSymmetricOn_def {D : Submodule ℂ H} (A : D →ₗ[ℂ] H) :
    IsSymmetricOn A = ∀ x y : D, ⟪A x, (y : H)⟫_ℂ = ⟪(x : H), A y⟫_ℂ :=
  rfl

/-- For a symmetric operator `A`, the expectation value `⟪A h, h⟫_ℂ` is invariant under complex
conjugation. -/
theorem IsSymmetricOn.inner_self_conj {D : Submodule ℂ H} {A : D →ₗ[ℂ] H}
    (hA : IsSymmetricOn A) (h : D) :
    starRingEnd ℂ ⟪A h, (h : H)⟫_ℂ = ⟪A h, (h : H)⟫_ℂ := by
  rw [inner_conj_symm]
  exact (hA h h).symm

/-- For a symmetric operator `A`, the expectation value `⟪A h, h⟫_ℂ` has zero imaginary part. -/
@[simp]
theorem IsSymmetricOn.im_inner_self_eq_zero {D : Submodule ℂ H} {A : D →ₗ[ℂ] H}
    (hA : IsSymmetricOn A) (h : D) :
    (⟪A h, (h : H)⟫_ℂ).im = 0 := by
  have him := congrArg Complex.im (hA.inner_self_conj h)
  simp only [Complex.conj_im] at him
  linarith

/-- For a symmetric operator `A`, `⟪A h, h⟫_ℂ` equals the complex coercion of its real part. -/
theorem IsSymmetricOn.inner_self_eq_re {D : Submodule ℂ H} {A : D →ₗ[ℂ] H}
    (hA : IsSymmetricOn A) (h : D) :
    ⟪A h, (h : H)⟫_ℂ = ((RCLike.re ⟪A h, (h : H)⟫_ℂ : ℝ) : ℂ) := by
  apply Complex.ext
  · rfl
  · simp [hA.im_inner_self_eq_zero h]

/-- The quantum uncertainty (standard deviation) `Δ_h(A) := ‖A h - ⟪A h, h⟫_ℂ • h‖` of an
operator `A : D →ₗ[ℂ] H` at `h ∈ D`. -/
noncomputable def operatorUncertainty {D : Submodule ℂ H} (A : D →ₗ[ℂ] H) (h : D) : ℝ :=
  ‖A h - ⟪A h, (h : H)⟫_ℂ • (h : H)‖

/-- Equational unfolding of `operatorUncertainty`. -/
theorem operatorUncertainty_def {D : Submodule ℂ H} (A : D →ₗ[ℂ] H) (h : D) :
    operatorUncertainty A h = ‖A h - ⟪A h, (h : H)⟫_ℂ • (h : H)‖ :=
  rfl

/-- Quantum uncertainty is nonnegative. -/
theorem operatorUncertainty_nonneg {D : Submodule ℂ H} (A : D →ₗ[ℂ] H) (h : D) :
    0 ≤ operatorUncertainty A h :=
  norm_nonneg _

/-- Centered vector `A h - ⟪A h, h⟫_ℂ • h` is orthogonal to `h` when `A` is symmetric and
`‖h‖ = 1`. -/
private theorem inner_centered_self_eq_zero {D : Submodule ℂ H} {A : D →ₗ[ℂ] H}
    (hA : IsSymmetricOn A) (h : D) (hh : ‖(h : H)‖ = 1) :
    ⟪A h - ⟪A h, (h : H)⟫_ℂ • (h : H), (h : H)⟫_ℂ = 0 := by
  have hhh : ⟪(h : H), (h : H)⟫_ℂ = 1 := by
    rw [inner_self_eq_norm_sq_to_K, hh]
    simp
  rw [inner_sub_left, inner_smul_left, hA.inner_self_conj h, hhh, mul_one, sub_self]

/-- Centered vector `A h - ⟪A h, h⟫_ℂ • h` has the same inner product with any vector `k`
orthogonal to `h` as `A h`. -/
private theorem inner_centered_orth_eq {D : Submodule ℂ H} (A : D →ₗ[ℂ] H) (h : D)
    {k : H} (hhk : ⟪(h : H), k⟫_ℂ = 0) :
    ⟪A h - ⟪A h, (h : H)⟫_ℂ • (h : H), k⟫_ℂ = ⟪A h, k⟫_ℂ := by
  rw [inner_sub_left, inner_smul_left, hhk, mul_zero, sub_zero]

/-- Variance identity `Δ_h(A)^2 = ‖A h‖^2 - (Re ⟪A h, h⟫_ℂ)^2` for a symmetric operator `A` at
a unit vector `h ∈ D`. -/
theorem operatorUncertainty_sq_eq {D : Submodule ℂ H} {A : D →ₗ[ℂ] H}
    (hA : IsSymmetricOn A) (h : D) (hh : ‖(h : H)‖ = 1) :
    operatorUncertainty A h ^ 2 = ‖A h‖ ^ 2 - (RCLike.re ⟪A h, (h : H)⟫_ℂ) ^ 2 := by
  have hhh : ⟪(h : H), (h : H)⟫_ℂ = 1 := by
    rw [inner_self_eq_norm_sq_to_K, hh]
    simp
  have hconj := hA.inner_self_conj h
  have hre := hA.inner_self_eq_re h
  have hsym : ⟪(h : H), A h⟫_ℂ = ⟪A h, (h : H)⟫_ℂ := (hA h h).symm
  rw [operatorUncertainty_def, norm_sq_eq_re_inner (𝕜 := ℂ)]
  have hinner :
      ⟪A h - ⟪A h, (h : H)⟫_ℂ • (h : H), A h - ⟪A h, (h : H)⟫_ℂ • (h : H)⟫_ℂ =
        ⟪A h, A h⟫_ℂ - ⟪A h, (h : H)⟫_ℂ ^ 2 := by
    rw [inner_sub_left, inner_sub_right, inner_sub_right, inner_smul_right, inner_smul_left,
      inner_smul_left, inner_smul_right, hconj, hsym, hhh]
    ring
  rw [hinner, map_sub, ← norm_sq_eq_re_inner (𝕜 := ℂ), hre]
  simp [sq]

/-- Square-root formula `Δ_h(A) = √(‖A h‖^2 - (Re ⟪A h, h⟫_ℂ)^2)` for a symmetric operator `A` at
a unit vector `h ∈ D` (`MACCONE-PATI.tex`, Section 1). -/
theorem operatorUncertainty_eq_sqrt {D : Submodule ℂ H} {A : D →ₗ[ℂ] H}
    (hA : IsSymmetricOn A) (h : D) (hh : ‖(h : H)‖ = 1) :
    operatorUncertainty A h = Real.sqrt (‖A h‖ ^ 2 - (RCLike.re ⟪A h, (h : H)⟫_ℂ) ^ 2) := by
  rw [← operatorUncertainty_sq_eq hA h hh, Real.sqrt_sq (operatorUncertainty_nonneg A h)]

end SymmetricOperators

section CommutatorAndUncertainty

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]

/-- Commutator `[A, B] h := A (B h) - B (A h)` on the common second domain `h ∈ D_A ∩ D_B` with
`A h ∈ D_B` and `B h ∈ D_A`. -/
def commutatorAt {D_A D_B : Submodule ℂ H} (A : D_A →ₗ[ℂ] H) (B : D_B →ₗ[ℂ] H)
    (h : H) (ha : h ∈ D_A) (hb : h ∈ D_B)
    (hab : A ⟨h, ha⟩ ∈ D_B) (hba : B ⟨h, hb⟩ ∈ D_A) : H :=
  A ⟨B ⟨h, hb⟩, hba⟩ - B ⟨A ⟨h, ha⟩, hab⟩

/-- Equational unfolding of `commutatorAt`. -/
theorem commutatorAt_def {D_A D_B : Submodule ℂ H} (A : D_A →ₗ[ℂ] H) (B : D_B →ₗ[ℂ] H)
    (h : H) (ha : h ∈ D_A) (hb : h ∈ D_B)
    (hab : A ⟨h, ha⟩ ∈ D_B) (hba : B ⟨h, hb⟩ ∈ D_A) :
    commutatorAt A B h ha hb hab hba = A ⟨B ⟨h, hb⟩, hba⟩ - B ⟨A ⟨h, ha⟩, hab⟩ :=
  rfl

/-- Anticommutator `{A, B} h := A (B h) + B (A h)` on the common second domain `h ∈ D_A ∩ D_B` with
`A h ∈ D_B` and `B h ∈ D_A`. -/
def anticommutatorAt {D_A D_B : Submodule ℂ H} (A : D_A →ₗ[ℂ] H) (B : D_B →ₗ[ℂ] H)
    (h : H) (ha : h ∈ D_A) (hb : h ∈ D_B)
    (hab : A ⟨h, ha⟩ ∈ D_B) (hba : B ⟨h, hb⟩ ∈ D_A) : H :=
  A ⟨B ⟨h, hb⟩, hba⟩ + B ⟨A ⟨h, ha⟩, hab⟩

/-- Equational unfolding of `anticommutatorAt`. -/
theorem anticommutatorAt_def {D_A D_B : Submodule ℂ H} (A : D_A →ₗ[ℂ] H) (B : D_B →ₗ[ℂ] H)
    (h : H) (ha : h ∈ D_A) (hb : h ∈ D_B)
    (hab : A ⟨h, ha⟩ ∈ D_B) (hba : B ⟨h, hb⟩ ∈ D_A) :
    anticommutatorAt A B h ha hb hab hba = A ⟨B ⟨h, hb⟩, hba⟩ + B ⟨A ⟨h, ha⟩, hab⟩ :=
  rfl

/-- Expectation of `[A, B] h` at `h` for symmetric operators `A` and `B`:
`⟪[A, B] h, h⟫_ℂ = -2 i Im ⟪A h, B h⟫_ℂ`. -/
theorem inner_commutatorAt_self {D_A D_B : Submodule ℂ H}
    {A : D_A →ₗ[ℂ] H} {B : D_B →ₗ[ℂ] H}
    (hA : IsSymmetricOn A) (hB : IsSymmetricOn B)
    {h : H} (ha : h ∈ D_A) (hb : h ∈ D_B)
    (hab : A ⟨h, ha⟩ ∈ D_B) (hba : B ⟨h, hb⟩ ∈ D_A) :
    ⟪commutatorAt A B h ha hb hab hba, h⟫_ℂ =
      -2 * Complex.I * ((⟪A ⟨h, ha⟩, B ⟨h, hb⟩⟫_ℂ).im : ℂ) := by
  have h1 : ⟪A ⟨B ⟨h, hb⟩, hba⟩, h⟫_ℂ = starRingEnd ℂ ⟪A ⟨h, ha⟩, B ⟨h, hb⟩⟫_ℂ := by
    calc ⟪A ⟨B ⟨h, hb⟩, hba⟩, h⟫_ℂ
      _ = ⟪B ⟨h, hb⟩, A ⟨h, ha⟩⟫_ℂ := hA ⟨B ⟨h, hb⟩, hba⟩ ⟨h, ha⟩
      _ = starRingEnd ℂ ⟪A ⟨h, ha⟩, B ⟨h, hb⟩⟫_ℂ := (inner_conj_symm (𝕜 := ℂ) _ _).symm
  have h2 : ⟪B ⟨A ⟨h, ha⟩, hab⟩, h⟫_ℂ = ⟪A ⟨h, ha⟩, B ⟨h, hb⟩⟫_ℂ :=
    hB ⟨A ⟨h, ha⟩, hab⟩ ⟨h, hb⟩
  rw [commutatorAt_def, inner_sub_left, h1, h2]
  apply Complex.ext <;>
    simp only [Complex.sub_re, Complex.sub_im, Complex.conj_re, Complex.conj_im, Complex.mul_re,
      Complex.mul_im, Complex.I_re, Complex.I_im, Complex.ofReal_re, Complex.ofReal_im,
      Complex.re_ofNat, Complex.im_ofNat, Complex.neg_re, Complex.neg_im] <;>
    ring

/-- For symmetric `A` and `B`, `⟪[A, B] h, h⟫_ℂ` has zero real part. -/
@[simp]
theorem re_inner_commutatorAt_self {D_A D_B : Submodule ℂ H}
    {A : D_A →ₗ[ℂ] H} {B : D_B →ₗ[ℂ] H}
    (hA : IsSymmetricOn A) (hB : IsSymmetricOn B)
    {h : H} (ha : h ∈ D_A) (hb : h ∈ D_B)
    (hab : A ⟨h, ha⟩ ∈ D_B) (hba : B ⟨h, hb⟩ ∈ D_A) :
    (⟪commutatorAt A B h ha hb hab hba, h⟫_ℂ).re = 0 := by
  rw [inner_commutatorAt_self hA hB ha hb hab hba]
  simp

/-- For symmetric `A` and `B`, `i ⟪[A, B] h, h⟫_ℂ` is purely real (`im = 0`). -/
theorem im_i_mul_inner_commutatorAt_self {D_A D_B : Submodule ℂ H}
    {A : D_A →ₗ[ℂ] H} {B : D_B →ₗ[ℂ] H}
    (hA : IsSymmetricOn A) (hB : IsSymmetricOn B)
    {h : H} (ha : h ∈ D_A) (hb : h ∈ D_B)
    (hab : A ⟨h, ha⟩ ∈ D_B) (hba : B ⟨h, hb⟩ ∈ D_A) :
    (Complex.I * ⟪commutatorAt A B h ha hb hab hba, h⟫_ℂ).im = 0 := by
  rw [inner_commutatorAt_self hA hB ha hb hab hba]
  simp

/-- For symmetric `A` and `B`, `-i ⟪[A, B] h, h⟫_ℂ` is purely real (`im = 0`). -/
theorem im_neg_i_mul_inner_commutatorAt_self {D_A D_B : Submodule ℂ H}
    {A : D_A →ₗ[ℂ] H} {B : D_B →ₗ[ℂ] H}
    (hA : IsSymmetricOn A) (hB : IsSymmetricOn B)
    {h : H} (ha : h ∈ D_A) (hb : h ∈ D_B)
    (hab : A ⟨h, ha⟩ ∈ D_B) (hba : B ⟨h, hb⟩ ∈ D_A) :
    (-Complex.I * ⟪commutatorAt A B h ha hb hab hba, h⟫_ℂ).im = 0 := by
  rw [inner_commutatorAt_self hA hB ha hb hab hba]
  simp

/-- Real part identity `(i ⟪[A, B] h, h⟫_ℂ).re = 2 Im ⟪A h, B h⟫_ℂ` for symmetric `A, B`. -/
theorem re_i_mul_inner_commutatorAt_self {D_A D_B : Submodule ℂ H}
    {A : D_A →ₗ[ℂ] H} {B : D_B →ₗ[ℂ] H}
    (hA : IsSymmetricOn A) (hB : IsSymmetricOn B)
    {h : H} (ha : h ∈ D_A) (hb : h ∈ D_B)
    (hab : A ⟨h, ha⟩ ∈ D_B) (hba : B ⟨h, hb⟩ ∈ D_A) :
    (Complex.I * ⟪commutatorAt A B h ha hb hab hba, h⟫_ℂ).re =
      2 * (⟪A ⟨h, ha⟩, B ⟨h, hb⟩⟫_ℂ).im := by
  rw [inner_commutatorAt_self hA hB ha hb hab hba]
  simp

/-- Expectation of `{A, B} h` at `h` for symmetric operators `A` and `B`:
`⟪{A, B} h, h⟫_ℂ = 2 Re ⟪A h, B h⟫_ℂ`. -/
theorem inner_anticommutatorAt_self {D_A D_B : Submodule ℂ H}
    {A : D_A →ₗ[ℂ] H} {B : D_B →ₗ[ℂ] H}
    (hA : IsSymmetricOn A) (hB : IsSymmetricOn B)
    {h : H} (ha : h ∈ D_A) (hb : h ∈ D_B)
    (hab : A ⟨h, ha⟩ ∈ D_B) (hba : B ⟨h, hb⟩ ∈ D_A) :
    ⟪anticommutatorAt A B h ha hb hab hba, h⟫_ℂ =
      2 * ((⟪A ⟨h, ha⟩, B ⟨h, hb⟩⟫_ℂ).re : ℂ) := by
  have h1 : ⟪A ⟨B ⟨h, hb⟩, hba⟩, h⟫_ℂ = starRingEnd ℂ ⟪A ⟨h, ha⟩, B ⟨h, hb⟩⟫_ℂ := by
    calc ⟪A ⟨B ⟨h, hb⟩, hba⟩, h⟫_ℂ
      _ = ⟪B ⟨h, hb⟩, A ⟨h, ha⟩⟫_ℂ := hA ⟨B ⟨h, hb⟩, hba⟩ ⟨h, ha⟩
      _ = starRingEnd ℂ ⟪A ⟨h, ha⟩, B ⟨h, hb⟩⟫_ℂ := (inner_conj_symm (𝕜 := ℂ) _ _).symm
  have h2 : ⟪B ⟨A ⟨h, ha⟩, hab⟩, h⟫_ℂ = ⟪A ⟨h, ha⟩, B ⟨h, hb⟩⟫_ℂ :=
    hB ⟨A ⟨h, ha⟩, hab⟩ ⟨h, hb⟩
  rw [anticommutatorAt_def, inner_add_left, h1, h2]
  apply Complex.ext <;>
    simp only [Complex.add_re, Complex.add_im, Complex.conj_re, Complex.conj_im, Complex.mul_re,
      Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im, Complex.re_ofNat, Complex.im_ofNat] <;>
    ring

/-- Inner product of the centered vectors `u = A h - ⟪A h, h⟫_ℂ • h` and `v = B h - ⟪B h, h⟫_ℂ • h`
equals the covariance `⟪A h, B h⟫_ℂ - ⟪A h, h⟫_ℂ * ⟪B h, h⟫_ℂ`. -/
private theorem inner_centered_eq_cov {D_A D_B : Submodule ℂ H}
    {A : D_A →ₗ[ℂ] H} {B : D_B →ₗ[ℂ] H}
    (hA : IsSymmetricOn A) (hB : IsSymmetricOn B)
    {h : H} (ha : h ∈ D_A) (hb : h ∈ D_B) (hh : ‖h‖ = 1) :
    ⟪A ⟨h, ha⟩ - ⟪A ⟨h, ha⟩, h⟫_ℂ • h, B ⟨h, hb⟩ - ⟪B ⟨h, hb⟩, h⟫_ℂ • h⟫_ℂ =
      ⟪A ⟨h, ha⟩, B ⟨h, hb⟩⟫_ℂ - ⟪A ⟨h, ha⟩, h⟫_ℂ * ⟪B ⟨h, hb⟩, h⟫_ℂ := by
  have hhh : ⟪h, h⟫_ℂ = 1 := by
    rw [inner_self_eq_norm_sq_to_K, hh]
    simp
  have hconjA : starRingEnd ℂ ⟪A ⟨h, ha⟩, h⟫_ℂ = ⟪A ⟨h, ha⟩, h⟫_ℂ := hA.inner_self_conj ⟨h, ha⟩
  have hBh : ⟪h, B ⟨h, hb⟩⟫_ℂ = ⟪B ⟨h, hb⟩, h⟫_ℂ := (hB ⟨h, hb⟩ ⟨h, hb⟩).symm
  rw [inner_sub_left, inner_sub_right, inner_sub_right, inner_smul_right, inner_smul_left,
    inner_smul_left, inner_smul_right, hconjA, hBh, hhh]
  ring

/-- **Heisenberg–Robertson–Schrödinger Uncertainty Principle** (`MACCONE-PATI.tex`, Section 1):
for symmetric operators `A` and `B` and a unit vector `h` in the common second domain,
`Δ_h(A) Δ_h(B) ≥ ‖⟪A h, B h⟫_ℂ - ⟪A h, h⟫_ℂ ⟪B h, h⟫_ℂ‖` and this covariance norm equals
`(1 / 2) √(‖⟪[A, B] h, h⟫_ℂ‖^2 + ‖⟪{A, B} h, h⟫_ℂ - 2 ⟪A h, h⟫_ℂ ⟪B h, h⟫_ℂ‖^2)`. -/
theorem heisenberg_robertson_schrodinger {D_A D_B : Submodule ℂ H}
    {A : D_A →ₗ[ℂ] H} {B : D_B →ₗ[ℂ] H}
    (hA : IsSymmetricOn A) (hB : IsSymmetricOn B)
    {h : H} (ha : h ∈ D_A) (hb : h ∈ D_B)
    (hab : A ⟨h, ha⟩ ∈ D_B) (hba : B ⟨h, hb⟩ ∈ D_A) (hh : ‖h‖ = 1) :
    ‖⟪A ⟨h, ha⟩, B ⟨h, hb⟩⟫_ℂ - ⟪A ⟨h, ha⟩, h⟫_ℂ * ⟪B ⟨h, hb⟩, h⟫_ℂ‖ ≤
      operatorUncertainty A ⟨h, ha⟩ * operatorUncertainty B ⟨h, hb⟩ ∧
    ‖⟪A ⟨h, ha⟩, B ⟨h, hb⟩⟫_ℂ - ⟪A ⟨h, ha⟩, h⟫_ℂ * ⟪B ⟨h, hb⟩, h⟫_ℂ‖ =
      Real.sqrt (‖⟪commutatorAt A B h ha hb hab hba, h⟫_ℂ‖ ^ 2 +
        ‖⟪anticommutatorAt A B h ha hb hab hba, h⟫_ℂ -
          2 * ⟪A ⟨h, ha⟩, h⟫_ℂ * ⟪B ⟨h, hb⟩, h⟫_ℂ‖ ^ 2) / 2 := by
  constructor
  · rw [← inner_centered_eq_cov hA hB ha hb hh, operatorUncertainty_def, operatorUncertainty_def]
    exact norm_inner_le_norm _ _
  · set z : ℂ := ⟪A ⟨h, ha⟩, B ⟨h, hb⟩⟫_ℂ
    set α : ℂ := ⟪A ⟨h, ha⟩, h⟫_ℂ
    set β : ℂ := ⟪B ⟨h, hb⟩, h⟫_ℂ
    have hα : α = ((RCLike.re α : ℝ) : ℂ) := hA.inner_self_eq_re ⟨h, ha⟩
    have hβ : β = ((RCLike.re β : ℝ) : ℂ) := hB.inner_self_eq_re ⟨h, hb⟩
    have hcomm_norm :
        ‖⟪commutatorAt A B h ha hb hab hba, h⟫_ℂ‖ ^ 2 = 4 * z.im ^ 2 := by
      rw [inner_commutatorAt_self hA hB ha hb hab hba, Complex.sq_norm, Complex.normSq_apply]
      simp [sq]
      ring
    have hanti_eq :
        ⟪anticommutatorAt A B h ha hb hab hba, h⟫_ℂ - 2 * α * β =
          ((2 * (z.re - RCLike.re α * RCLike.re β) : ℝ) : ℂ) := by
      rw [inner_anticommutatorAt_self hA hB ha hb hab hba]
      conv_lhs => rw [hα, hβ]
      push_cast
      ring
    have hanti_norm :
        ‖⟪anticommutatorAt A B h ha hb hab hba, h⟫_ℂ - 2 * α * β‖ ^ 2 =
          4 * (z.re - RCLike.re α * RCLike.re β) ^ 2 := by
      rw [hanti_eq, Complex.norm_real, Real.norm_eq_abs, sq_abs]
      ring
    have hcov_norm :
        ‖z - α * β‖ ^ 2 = (z.re - RCLike.re α * RCLike.re β) ^ 2 + z.im ^ 2 := by
      have hcov_eq : z - α * β =
          ⟨z.re - RCLike.re α * RCLike.re β, z.im⟩ := by
        apply Complex.ext
        · conv_lhs => rw [hα, hβ]
          simp
        · conv_lhs => rw [hα, hβ]
          simp
      rw [hcov_eq, Complex.sq_norm, Complex.normSq_apply]
      simp [sq]
    have hrad :
        ‖⟪commutatorAt A B h ha hb hab hba, h⟫_ℂ‖ ^ 2 +
          ‖⟪anticommutatorAt A B h ha hb hab hba, h⟫_ℂ - 2 * α * β‖ ^ 2 =
          (2 * ‖z - α * β‖) ^ 2 := by
      rw [hcomm_norm, hanti_norm, mul_pow, hcov_norm]
      ring
    rw [hrad, Real.sqrt_sq (by positivity)]
    ring

/-- **Heisenberg–Robertson Uncertainty Principle** (`MACCONE-PATI.tex`, Equation `\ref{HR}`):
for symmetric operators `A` and `B` and a unit vector `h` in the common second domain,
`(1 / 2) (Δ_h(A)^2 + Δ_h(B)^2) ≥ (1 / 4) (Δ_h(A) + Δ_h(B))^2 ≥ Δ_h(A) Δ_h(B)` and
`Δ_h(A) Δ_h(B) ≥ (1 / 2) ‖⟪[A, B] h, h⟫_ℂ‖`. -/
theorem heisenberg_robertson {D_A D_B : Submodule ℂ H}
    {A : D_A →ₗ[ℂ] H} {B : D_B →ₗ[ℂ] H}
    (hA : IsSymmetricOn A) (hB : IsSymmetricOn B)
    {h : H} (ha : h ∈ D_A) (hb : h ∈ D_B)
    (hab : A ⟨h, ha⟩ ∈ D_B) (hba : B ⟨h, hb⟩ ∈ D_A) (hh : ‖h‖ = 1) :
    (1 / 4 : ℝ) * (operatorUncertainty A ⟨h, ha⟩ + operatorUncertainty B ⟨h, hb⟩) ^ 2 ≤
      (1 / 2 : ℝ) *
        (operatorUncertainty A ⟨h, ha⟩ ^ 2 + operatorUncertainty B ⟨h, hb⟩ ^ 2) ∧
    operatorUncertainty A ⟨h, ha⟩ * operatorUncertainty B ⟨h, hb⟩ ≤
      (1 / 4 : ℝ) * (operatorUncertainty A ⟨h, ha⟩ + operatorUncertainty B ⟨h, hb⟩) ^ 2 ∧
    (1 / 2 : ℝ) * ‖⟪commutatorAt A B h ha hb hab hba, h⟫_ℂ‖ ≤
      operatorUncertainty A ⟨h, ha⟩ * operatorUncertainty B ⟨h, hb⟩ := by
  set dA := operatorUncertainty A ⟨h, ha⟩
  set dB := operatorUncertainty B ⟨h, hb⟩
  have h1 : (1 / 4 : ℝ) * (dA + dB) ^ 2 ≤ (1 / 2 : ℝ) * (dA ^ 2 + dB ^ 2) := by
    nlinarith [sq_nonneg (dA - dB)]
  have h2 : dA * dB ≤ (1 / 4 : ℝ) * (dA + dB) ^ 2 := by
    nlinarith [sq_nonneg (dA - dB)]
  obtain ⟨hhrs_le, hhrs_eq⟩ := heisenberg_robertson_schrodinger hA hB ha hb hab hba hh
  have hcomm_le_sqrt :
      ‖⟪commutatorAt A B h ha hb hab hba, h⟫_ℂ‖ ≤
        Real.sqrt (‖⟪commutatorAt A B h ha hb hab hba, h⟫_ℂ‖ ^ 2 +
          ‖⟪anticommutatorAt A B h ha hb hab hba, h⟫_ℂ -
            2 * ⟪A ⟨h, ha⟩, h⟫_ℂ * ⟪B ⟨h, hb⟩, h⟫_ℂ‖ ^ 2) := by
    calc ‖⟪commutatorAt A B h ha hb hab hba, h⟫_ℂ‖
      _ = Real.sqrt (‖⟪commutatorAt A B h ha hb hab hba, h⟫_ℂ‖ ^ 2) :=
        (Real.sqrt_sq (norm_nonneg _)).symm
      _ ≤ Real.sqrt (‖⟪commutatorAt A B h ha hb hab hba, h⟫_ℂ‖ ^ 2 +
            ‖⟪anticommutatorAt A B h ha hb hab hba, h⟫_ℂ -
              2 * ⟪A ⟨h, ha⟩, h⟫_ℂ * ⟪B ⟨h, hb⟩, h⟫_ℂ‖ ^ 2) :=
        Real.sqrt_le_sqrt (le_add_of_nonneg_right (sq_nonneg _))
  have h3 : (1 / 2 : ℝ) * ‖⟪commutatorAt A B h ha hb hab hba, h⟫_ℂ‖ ≤ dA * dB := by
    linarith
  exact ⟨h1, h2, h3⟩

/-- Parallelogram identity `‖u + v‖^2 + ‖u - v‖^2 = 2 (‖u‖^2 + ‖v‖^2)` on a complex inner
product space. -/
private theorem norm_add_sq_add_norm_sub_sq (u v : H) :
    ‖u + v‖ ^ 2 + ‖u - v‖ ^ 2 = 2 * (‖u‖ ^ 2 + ‖v‖ ^ 2) := by
  rw [norm_sq_eq_re_inner (𝕜 := ℂ), norm_sq_eq_re_inner (𝕜 := ℂ),
    norm_sq_eq_re_inner (𝕜 := ℂ), norm_sq_eq_re_inner (𝕜 := ℂ)]
  have hexp :
      ⟪u + v, u + v⟫_ℂ + ⟪u - v, u - v⟫_ℂ = 2 * (⟪u, u⟫_ℂ + ⟪v, v⟫_ℂ) := by
    rw [inner_add_left, inner_add_right, inner_add_right, inner_sub_left, inner_sub_right,
      inner_sub_right]
    ring
  have hre := congrArg RCLike.re hexp
  simpa [map_add, map_mul] using hre

/-- **First Maccone–Pati Uncertainty Principle** (`MACCONE-PATI.tex`, Theorem `\ref{MP}`):
for symmetric operators `A` and `B`, any unit vector `h ∈ D_A ∩ D_B`, and any unit vector `k ∈ H`
orthogonal to `h`,
`Δ_h(A)^2 + Δ_h(B)^2 ≥ (1 / 2) (‖⟪(A + B) h, k⟫_ℂ‖^2 + ‖⟪(A - B) h, k⟫_ℂ‖^2)`. -/
theorem maccone_pati_first {D_A D_B : Submodule ℂ H}
    {A : D_A →ₗ[ℂ] H} {B : D_B →ₗ[ℂ] H}
    (_hA : IsSymmetricOn A) (_hB : IsSymmetricOn B)
    {h k : H} (ha : h ∈ D_A) (hb : h ∈ D_B)
    (_hh : ‖h‖ = 1) (hk : ‖k‖ = 1) (hhk : ⟪h, k⟫_ℂ = 0) :
    (1 / 2 : ℝ) *
      (‖⟪A ⟨h, ha⟩ + B ⟨h, hb⟩, k⟫_ℂ‖ ^ 2 + ‖⟪A ⟨h, ha⟩ - B ⟨h, hb⟩, k⟫_ℂ‖ ^ 2) ≤
      operatorUncertainty A ⟨h, ha⟩ ^ 2 + operatorUncertainty B ⟨h, hb⟩ ^ 2 := by
  set u : H := A ⟨h, ha⟩ - ⟪A ⟨h, ha⟩, h⟫_ℂ • h
  set v : H := B ⟨h, hb⟩ - ⟪B ⟨h, hb⟩, h⟫_ℂ • h
  have huk : ⟪u, k⟫_ℂ = ⟪A ⟨h, ha⟩, k⟫_ℂ := inner_centered_orth_eq A ⟨h, ha⟩ hhk
  have hvk : ⟪v, k⟫_ℂ = ⟪B ⟨h, hb⟩, k⟫_ℂ := inner_centered_orth_eq B ⟨h, hb⟩ hhk
  have hplus_inner : ⟪u + v, k⟫_ℂ = ⟪A ⟨h, ha⟩ + B ⟨h, hb⟩, k⟫_ℂ := by
    rw [inner_add_left, huk, hvk, inner_add_left]
  have hminus_inner : ⟪u - v, k⟫_ℂ = ⟪A ⟨h, ha⟩ - B ⟨h, hb⟩, k⟫_ℂ := by
    rw [inner_sub_left, huk, hvk, inner_sub_left]
  have hcs_plus : ‖⟪u + v, k⟫_ℂ‖ ^ 2 ≤ ‖u + v‖ ^ 2 := by
    have hle : ‖⟪u + v, k⟫_ℂ‖ ≤ ‖u + v‖ := by
      simpa [hk] using norm_inner_le_norm (u + v) k
    nlinarith [norm_nonneg ⟪u + v, k⟫_ℂ, norm_nonneg (u + v)]
  have hcs_minus : ‖⟪u - v, k⟫_ℂ‖ ^ 2 ≤ ‖u - v‖ ^ 2 := by
    have hle : ‖⟪u - v, k⟫_ℂ‖ ≤ ‖u - v‖ := by
      simpa [hk] using norm_inner_le_norm (u - v) k
    nlinarith [norm_nonneg ⟪u - v, k⟫_ℂ, norm_nonneg (u - v)]
  have hpara : ‖u + v‖ ^ 2 + ‖u - v‖ ^ 2 = 2 * (‖u‖ ^ 2 + ‖v‖ ^ 2) :=
    norm_add_sq_add_norm_sub_sq u v
  rw [← hplus_inner, ← hminus_inner, operatorUncertainty_def, operatorUncertainty_def]
  change (1 / 2 : ℝ) * (‖⟪u + v, k⟫_ℂ‖ ^ 2 + ‖⟪u - v, k⟫_ℂ‖ ^ 2) ≤ ‖u‖ ^ 2 + ‖v‖ ^ 2
  linarith

/-- **Second Maccone–Pati Uncertainty Principle (Plus Branch)** (`MACCONE-PATI.tex`, Section 1):
for symmetric operators `A` and `B`, a unit vector `h` in the common second domain, and any unit
vector `k ∈ H` orthogonal to `h`,
`Δ_h(A)^2 + Δ_h(B)^2 ≥ Re (i ⟪[A, B] h, h⟫_ℂ) + ‖⟪(A + i B) h, k⟫_ℂ‖^2`. -/
theorem maccone_pati_second_plus {D_A D_B : Submodule ℂ H}
    {A : D_A →ₗ[ℂ] H} {B : D_B →ₗ[ℂ] H}
    (hA : IsSymmetricOn A) (hB : IsSymmetricOn B)
    {h k : H} (ha : h ∈ D_A) (hb : h ∈ D_B)
    (hab : A ⟨h, ha⟩ ∈ D_B) (hba : B ⟨h, hb⟩ ∈ D_A)
    (hh : ‖h‖ = 1) (hk : ‖k‖ = 1) (hhk : ⟪h, k⟫_ℂ = 0) :
    (Complex.I * ⟪commutatorAt A B h ha hb hab hba, h⟫_ℂ).re +
      ‖⟪A ⟨h, ha⟩ + Complex.I • B ⟨h, hb⟩, k⟫_ℂ‖ ^ 2 ≤
      operatorUncertainty A ⟨h, ha⟩ ^ 2 + operatorUncertainty B ⟨h, hb⟩ ^ 2 := by
  set u : H := A ⟨h, ha⟩ - ⟪A ⟨h, ha⟩, h⟫_ℂ • h
  set v : H := B ⟨h, hb⟩ - ⟪B ⟨h, hb⟩, h⟫_ℂ • h
  have huk : ⟪u, k⟫_ℂ = ⟪A ⟨h, ha⟩, k⟫_ℂ := inner_centered_orth_eq A ⟨h, ha⟩ hhk
  have hvk : ⟪v, k⟫_ℂ = ⟪B ⟨h, hb⟩, k⟫_ℂ := inner_centered_orth_eq B ⟨h, hb⟩ hhk
  have hinner_k : ⟪u + Complex.I • v, k⟫_ℂ = ⟪A ⟨h, ha⟩ + Complex.I • B ⟨h, hb⟩, k⟫_ℂ := by
    rw [inner_add_left, inner_smul_left, huk, hvk, inner_add_left, inner_smul_left]
  have hcs : ‖⟪u + Complex.I • v, k⟫_ℂ‖ ^ 2 ≤ ‖u + Complex.I • v‖ ^ 2 := by
    have hle : ‖⟪u + Complex.I • v, k⟫_ℂ‖ ≤ ‖u + Complex.I • v‖ := by
      simpa [hk] using norm_inner_le_norm (u + Complex.I • v) k
    nlinarith [norm_nonneg ⟪u + Complex.I • v, k⟫_ℂ, norm_nonneg (u + Complex.I • v)]
  have huv_cov : ⟪u, v⟫_ℂ =
      ⟪A ⟨h, ha⟩, B ⟨h, hb⟩⟫_ℂ - ⟪A ⟨h, ha⟩, h⟫_ℂ * ⟪B ⟨h, hb⟩, h⟫_ℂ :=
    inner_centered_eq_cov hA hB ha hb hh
  have huv_im : (⟪u, v⟫_ℂ).im = (⟪A ⟨h, ha⟩, B ⟨h, hb⟩⟫_ℂ).im := by
    rw [huv_cov]
    have hα := hA.inner_self_eq_re ⟨h, ha⟩
    have hβ := hB.inner_self_eq_re ⟨h, hb⟩
    conv_lhs => rw [hα, hβ]
    simp
  have hnorm_sq : ‖u + Complex.I • v‖ ^ 2 = ‖u‖ ^ 2 + ‖v‖ ^ 2 - 2 * (⟪u, v⟫_ℂ).im := by
    rw [norm_sq_eq_re_inner (𝕜 := ℂ), norm_sq_eq_re_inner (𝕜 := ℂ),
      norm_sq_eq_re_inner (𝕜 := ℂ)]
    have hexp : ⟪u + Complex.I • v, u + Complex.I • v⟫_ℂ =
        ⟪u, u⟫_ℂ + Complex.I * ⟪u, v⟫_ℂ - Complex.I * starRingEnd ℂ ⟪u, v⟫_ℂ + ⟪v, v⟫_ℂ := by
      have hvu : ⟪v, u⟫_ℂ = starRingEnd ℂ ⟪u, v⟫_ℂ := (inner_conj_symm (𝕜 := ℂ) _ _).symm
      simp only [inner_add_left, inner_add_right, inner_smul_left, inner_smul_right,
        Complex.conj_I, hvu]
      linear_combination -⟪v, v⟫_ℂ * Complex.I_mul_I
    rw [hexp]
    simp only [RCLike.re_to_complex, Complex.add_re, Complex.sub_re, Complex.I_re, Complex.I_im,
      Complex.mul_re, Complex.conj_re, Complex.conj_im, zero_mul, one_mul]
    ring
  have hcomm_re := re_i_mul_inner_commutatorAt_self hA hB ha hb hab hba
  rw [← hinner_k, operatorUncertainty_def, operatorUncertainty_def]
  change (Complex.I * ⟪commutatorAt A B h ha hb hab hba, h⟫_ℂ).re +
      ‖⟪u + Complex.I • v, k⟫_ℂ‖ ^ 2 ≤ ‖u‖ ^ 2 + ‖v‖ ^ 2
  linarith

/-- **Second Maccone–Pati Uncertainty Principle (Minus Branch)** (`MACCONE-PATI.tex`, Section 1):
for symmetric operators `A` and `B`, a unit vector `h` in the common second domain, and any unit
vector `k ∈ H` orthogonal to `h`,
`Δ_h(A)^2 + Δ_h(B)^2 ≥ Re (-i ⟪[A, B] h, h⟫_ℂ) + ‖⟪(A - i B) h, k⟫_ℂ‖^2`. -/
theorem maccone_pati_second_minus {D_A D_B : Submodule ℂ H}
    {A : D_A →ₗ[ℂ] H} {B : D_B →ₗ[ℂ] H}
    (hA : IsSymmetricOn A) (hB : IsSymmetricOn B)
    {h k : H} (ha : h ∈ D_A) (hb : h ∈ D_B)
    (hab : A ⟨h, ha⟩ ∈ D_B) (hba : B ⟨h, hb⟩ ∈ D_A)
    (hh : ‖h‖ = 1) (hk : ‖k‖ = 1) (hhk : ⟪h, k⟫_ℂ = 0) :
    (-Complex.I * ⟪commutatorAt A B h ha hb hab hba, h⟫_ℂ).re +
      ‖⟪A ⟨h, ha⟩ - Complex.I • B ⟨h, hb⟩, k⟫_ℂ‖ ^ 2 ≤
      operatorUncertainty A ⟨h, ha⟩ ^ 2 + operatorUncertainty B ⟨h, hb⟩ ^ 2 := by
  set u : H := A ⟨h, ha⟩ - ⟪A ⟨h, ha⟩, h⟫_ℂ • h
  set v : H := B ⟨h, hb⟩ - ⟪B ⟨h, hb⟩, h⟫_ℂ • h
  have huk : ⟪u, k⟫_ℂ = ⟪A ⟨h, ha⟩, k⟫_ℂ := inner_centered_orth_eq A ⟨h, ha⟩ hhk
  have hvk : ⟪v, k⟫_ℂ = ⟪B ⟨h, hb⟩, k⟫_ℂ := inner_centered_orth_eq B ⟨h, hb⟩ hhk
  have hinner_k : ⟪u - Complex.I • v, k⟫_ℂ = ⟪A ⟨h, ha⟩ - Complex.I • B ⟨h, hb⟩, k⟫_ℂ := by
    rw [inner_sub_left, inner_smul_left, huk, hvk, inner_sub_left, inner_smul_left]
  have hcs : ‖⟪u - Complex.I • v, k⟫_ℂ‖ ^ 2 ≤ ‖u - Complex.I • v‖ ^ 2 := by
    have hle : ‖⟪u - Complex.I • v, k⟫_ℂ‖ ≤ ‖u - Complex.I • v‖ := by
      simpa [hk] using norm_inner_le_norm (u - Complex.I • v) k
    nlinarith [norm_nonneg ⟪u - Complex.I • v, k⟫_ℂ, norm_nonneg (u - Complex.I • v)]
  have huv_cov : ⟪u, v⟫_ℂ =
      ⟪A ⟨h, ha⟩, B ⟨h, hb⟩⟫_ℂ - ⟪A ⟨h, ha⟩, h⟫_ℂ * ⟪B ⟨h, hb⟩, h⟫_ℂ :=
    inner_centered_eq_cov hA hB ha hb hh
  have huv_im : (⟪u, v⟫_ℂ).im = (⟪A ⟨h, ha⟩, B ⟨h, hb⟩⟫_ℂ).im := by
    rw [huv_cov]
    have hα := hA.inner_self_eq_re ⟨h, ha⟩
    have hβ := hB.inner_self_eq_re ⟨h, hb⟩
    conv_lhs => rw [hα, hβ]
    simp
  have hnorm_sq : ‖u - Complex.I • v‖ ^ 2 = ‖u‖ ^ 2 + ‖v‖ ^ 2 + 2 * (⟪u, v⟫_ℂ).im := by
    rw [norm_sq_eq_re_inner (𝕜 := ℂ), norm_sq_eq_re_inner (𝕜 := ℂ),
      norm_sq_eq_re_inner (𝕜 := ℂ)]
    have hexp : ⟪u - Complex.I • v, u - Complex.I • v⟫_ℂ =
        ⟪u, u⟫_ℂ - Complex.I * ⟪u, v⟫_ℂ + Complex.I * starRingEnd ℂ ⟪u, v⟫_ℂ + ⟪v, v⟫_ℂ := by
      have hvu : ⟪v, u⟫_ℂ = starRingEnd ℂ ⟪u, v⟫_ℂ := (inner_conj_symm (𝕜 := ℂ) _ _).symm
      simp only [inner_sub_left, inner_sub_right, inner_smul_left, inner_smul_right,
        Complex.conj_I, hvu]
      linear_combination -⟪v, v⟫_ℂ * Complex.I_mul_I
    rw [hexp]
    simp only [RCLike.re_to_complex, Complex.add_re, Complex.sub_re, Complex.I_re, Complex.I_im,
      Complex.mul_re, Complex.conj_re, Complex.conj_im, zero_mul, one_mul]
    ring
  have hcomm_re : (-Complex.I * ⟪commutatorAt A B h ha hb hab hba, h⟫_ℂ).re =
      -(2 * (⟪A ⟨h, ha⟩, B ⟨h, hb⟩⟫_ℂ).im) := by
    have hpos := re_i_mul_inner_commutatorAt_self hA hB ha hb hab hba
    have hneg : (-Complex.I * ⟪commutatorAt A B h ha hb hab hba, h⟫_ℂ).re =
        -(Complex.I * ⟪commutatorAt A B h ha hb hab hba, h⟫_ℂ).re := by
      simp
    linarith
  rw [← hinner_k, operatorUncertainty_def, operatorUncertainty_def]
  change (-Complex.I * ⟪commutatorAt A B h ha hb hab hba, h⟫_ℂ).re +
      ‖⟪u - Complex.I • v, k⟫_ℂ‖ ^ 2 ≤ ‖u‖ ^ 2 + ‖v‖ ^ 2
  linarith

end CommutatorAndUncertainty

end Papers.arxiv_2402_08591
