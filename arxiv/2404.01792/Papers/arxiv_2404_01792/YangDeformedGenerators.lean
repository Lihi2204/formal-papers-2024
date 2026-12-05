module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: T. Martinić-Bilać, S. Meljanac, S. Mignemi,
   "Realizations and star-product of doubly $\kappa$-deformed Yang models", arXiv:2404.01792
   (v1), https://arxiv.org/abs/2404.01792v1. Original paper copyright (c) 2024 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2404_01792.YangAlgebra
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Inverse

import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Module
import Mathlib.Tactic.Ring

/-!
# Deformed Yang Generators, Inverse Transformations, KL Isomorphism, and $\mathfrak{so}(2,4)$

Formalization of eqs. (176), (178), (183–184), (208), (275–283) of Martinić-Bilać, Meljanac, and
Mignemi, "Realizations and star-product of doubly $\kappa$-deformed Yang models"
(`arXiv:2404.01792v1`), under standard Lean axioms.

## Main declarations

- `deformedGen`, `deformedX`, `deformedP`, `deformedH`: explicit linear combinations (eqs.
  `tran`, 208) and congruence pushforward.
- `yangX_eq_inverse_deformed`, `yangP_eq_inverse_deformed`, and real specializations: inverse
  transformations (eqs. 183–184).
- `deformedGenerators_isSo15gGenerators`: direct verification that `(yangM, deformedX, deformedP,
  deformedH)` satisfy `IsSo15gGenerators` for `deformedMetric`.
- `klYang_isomorphism`: explicit Khruschev–Leznov–Yang isomorphism when $a = b = 0$ and
  $A^2 B^2 > \tilde{\rho}^2$ (lines 275–278).
- `lowerTriangularS_so24_congruence`, `hyperbolicS_isSo15gGenerators`,
  `hyperbolicS_diag_isSo15gGenerators`, `hyperbolic_complexGen_so24_witness`: hyperbolic
  $\mathfrak{so}(2,4)$ congruence analogue (lines 280–283).

## Source correspondence

- Matches Section 2 (lines 172–209 and 275–284) of `main.tex`
  (`arXiv:2404.01792v1`).
-/

public section

namespace Papers.arxiv_2404_01792

open Matrix

attribute [local instance 100] LieRing.ofAssociativeRing

/-! ### 1. Deformed Yang generators (eqs. 176, 178, 208) and inverses (eqs. 183–184) -/

section DeformedGenerators

/-- Congruence-pushed $6\mathrm{D}$ generators
$\tilde{M}_{\mu\nu} = (T \hat{M} T^{\mathsf{T}})_{\mu\nu}$ under `fullTransformT`
(eqs. 176, 178, 208, 219). -/
@[expose]
def deformedGen {R L : Type*} [Ring R] [AddCommMonoid L] [Module R L]
    (A B cφ sφ cθ sθ : R) (a b : Fin 4 → R) (M : Fin 6 → Fin 6 → L) : Fin 6 → Fin 6 → L :=
  congruentGen (fullTransformT A B cφ sφ cθ sθ a b) M

theorem deformedGen_def {R L : Type*} [Ring R] [AddCommMonoid L] [Module R L]
    (A B cφ sφ cθ sθ : R) (a b : Fin 4 → R) (M : Fin 6 → Fin 6 → L) :
    deformedGen A B cφ sφ cθ sθ a b M = congruentGen (fullTransformT A B cφ sφ cθ sθ a b) M := rfl

/-- Deformed Yang position generator
$\tilde{X}_i = A(c_\phi \hat{x}_i + s_\phi \beta \hat{M}_{i5}) + \beta \sum_k a^k \hat{M}_{ik}$
(eq. 176). -/
@[expose]
def deformedX {R L : Type*} [Ring R] [AddCommGroup L] [Module R L]
    (A cφ sφ β : R) (a : Fin 4 → R) (M : Fin 6 → Fin 6 → L) (i : Fin 4) : L :=
  (A * cφ) • yangX β M i + (A * sφ * β) • M (i.castAdd 2) 5 +
    β • ∑ k : Fin 4, raise4 a k • yangM M i k

/-- Deformed Yang momentum generator
$\tilde{P}_i = B(c_\theta \hat{p}_i + s_\theta \alpha \hat{M}_{i4}) +
\alpha \sum_k b^k \hat{M}_{ik}$ (eq. 178). -/
@[expose]
def deformedP {R L : Type*} [Ring R] [AddCommGroup L] [Module R L]
    (B cθ sθ α : R) (b : Fin 4 → R) (M : Fin 6 → Fin 6 → L) (i : Fin 4) : L :=
  (B * cθ) • yangP α M i + (B * sθ * α) • M (i.castAdd 2) 4 +
    α • ∑ k : Fin 4, raise4 b k • yangM M i k

/-- Deformed Yang generator
$\tilde{H} = A B (c_\phi c_\theta - s_\phi s_\theta) \hat{h} + \beta a \cdot \tilde{P} -
\alpha b \cdot \tilde{X} - \alpha \beta \sum_{h,k} a^h b^k \hat{M}_{hk}$ (eq. 208). -/
@[expose]
def deformedH {R L : Type*} [Ring R] [AddCommGroup L] [Module R L]
    (A B cφ sφ cθ sθ α β : R) (a b : Fin 4 → R) (M : Fin 6 → Fin 6 → L) : L :=
  (A * B * (cφ * cθ - sφ * sθ)) • yangH α β M +
    β • ∑ k : Fin 4, raise4 a k • deformedP B cθ sθ α b M k -
    α • ∑ k : Fin 4, raise4 b k • deformedX A cφ sφ β a M k -
    (α * β) • ∑ h : Fin 4, ∑ k : Fin 4, (raise4 a h * raise4 b k) • yangM M h k

theorem deformedX_def {R L : Type*} [Ring R] [AddCommGroup L] [Module R L]
    (A cφ sφ β : R) (a : Fin 4 → R) (M : Fin 6 → Fin 6 → L) (i : Fin 4) :
    deformedX A cφ sφ β a M i = (A * cφ) • yangX β M i + (A * sφ * β) • M (i.castAdd 2) 5 +
      β • ∑ k : Fin 4, raise4 a k • yangM M i k := rfl

theorem deformedP_def {R L : Type*} [Ring R] [AddCommGroup L] [Module R L]
    (B cθ sθ α : R) (b : Fin 4 → R) (M : Fin 6 → Fin 6 → L) (i : Fin 4) :
    deformedP B cθ sθ α b M i = (B * cθ) • yangP α M i + (B * sθ * α) • M (i.castAdd 2) 4 +
      α • ∑ k : Fin 4, raise4 b k • yangM M i k := rfl

theorem deformedH_def {R L : Type*} [Ring R] [AddCommGroup L] [Module R L]
    (A B cφ sφ cθ sθ α β : R) (a b : Fin 4 → R) (M : Fin 6 → Fin 6 → L) :
    deformedH A B cφ sφ cθ sθ α β a b M = (A * B * (cφ * cθ - sφ * sθ)) • yangH α β M +
      β • ∑ k : Fin 4, raise4 a k • deformedP B cθ sθ α b M k -
      α • ∑ k : Fin 4, raise4 b k • deformedX A cφ sφ β a M k -
      (α * β) • ∑ h : Fin 4, ∑ k : Fin 4, (raise4 a h * raise4 b k) • yangM M h k := rfl

/-- Exact fractional form of eq. (176) when `α` is invertible. -/
theorem deformedX_eq_frac {R L : Type*} [CommRing R] [AddCommGroup L] [Module R L]
    (A cφ sφ α β : R) [Invertible α] (a : Fin 4 → R) (M : Fin 6 → Fin 6 → L) (i : Fin 4) :
    deformedX A cφ sφ β a M i = A • (cφ • yangX β M i + (β * ⅟α * sφ) • yangP α M i) +
      β • ∑ k : Fin 4, raise4 a k • yangM M i k := by
  have hα : A * (β * ⅟α * sφ * α) = A * sφ * β := by
    rw [show A * (β * ⅟α * sφ * α) = (⅟α * α) * (A * sφ * β) by ring, invOf_mul_self, one_mul]
  simp only [deformedX_def, yangP_def, smul_add, smul_smul, hα]

/-- Exact fractional form of eq. (178) when `β` is invertible. -/
theorem deformedP_eq_frac {R L : Type*} [CommRing R] [AddCommGroup L] [Module R L]
    (B cθ sθ α β : R) [Invertible β] (b : Fin 4 → R) (M : Fin 6 → Fin 6 → L) (i : Fin 4) :
    deformedP B cθ sθ α b M i = B • (cθ • yangP α M i + (α * ⅟β * sθ) • yangX β M i) +
      α • ∑ k : Fin 4, raise4 b k • yangM M i k := by
  have hβ : B * (α * ⅟β * sθ * β) = B * sθ * α := by
    rw [show B * (α * ⅟β * sθ * β) = (⅟β * β) * (B * sθ * α) by ring, invOf_mul_self, one_mul]
  simp only [deformedP_def, yangX_def, smul_add, smul_smul, hβ]

private theorem linear_2x2_first {R L : Type*} [CommRing R] [AddCommGroup L] [Module R L]
    (A B cφ sφ cθ sθ α β : R) [Invertible A] [Invertible B] [Invertible α]
    [Invertible (cφ * cθ - sφ * sθ)] (u v : L) :
    β • u = (⅟α * ⅟(cφ * cθ - sφ * sθ)) •
      ((⅟A * α * cθ) • ((A * cφ * β) • u + (A * sφ * β) • v) -
        (⅟B * β * sφ) • ((B * cθ * α) • v + (B * sθ * α) • u)) := by
  match_scalars
  · symm
    calc ⅟α * ⅟(cφ * cθ - sφ * sθ) *
          (⅟A * α * cθ * (A * cφ * β) - ⅟B * β * sφ * (B * sθ * α))
        = (⅟α * α) * β * (((⅟A * A) * cφ * cθ - (⅟B * B) * sφ * sθ) * ⅟(cφ * cθ - sφ * sθ)) := by
          ring
      _ = β := by simp only [invOf_mul_self, one_mul, mul_invOf_self, mul_one]
  · symm
    calc ⅟α * ⅟(cφ * cθ - sφ * sθ) *
          (⅟A * α * cθ * (A * sφ * β) - ⅟B * β * sφ * (B * cθ * α))
        = (⅟α * α) * (⅟A * A - ⅟B * B) * (cθ * sφ * β * ⅟(cφ * cθ - sφ * sθ)) := by ring
      _ = 0 := by simp only [invOf_mul_self, sub_self, mul_zero, zero_mul]

/-- Algebraic inverse transformation for $\hat{x}_i$ (eq. 183). -/
theorem yangX_eq_inverse_deformed {R L : Type*} [CommRing R] [AddCommGroup L] [Module R L]
    (A B cφ sφ cθ sθ α β : R) [Invertible A] [Invertible B] [Invertible α]
    [Invertible (cφ * cθ - sφ * sθ)] (a b : Fin 4 → R) (M : Fin 6 → Fin 6 → L) (i : Fin 4) :
    yangX β M i = (⅟α * ⅟(cφ * cθ - sφ * sθ)) •
      ((⅟A * α * cθ) • (deformedX A cφ sφ β a M i - β • ∑ j : Fin 4, raise4 a j • yangM M i j) -
        (⅟B * β * sφ) •
          (deformedP B cθ sθ α b M i - α • ∑ j : Fin 4, raise4 b j • yangM M i j)) := by
  rw [deformedX_def, deformedP_def, add_sub_cancel_right, add_sub_cancel_right, yangX_def,
    yangP_def, smul_smul, smul_smul]
  exact linear_2x2_first A B cφ sφ cθ sθ α β (M (i.castAdd 2) 4) (M (i.castAdd 2) 5)

/-- Algebraic inverse transformation for $\hat{p}_i$ (eq. 184). -/
theorem yangP_eq_inverse_deformed {R L : Type*} [CommRing R] [AddCommGroup L] [Module R L]
    (A B cφ sφ cθ sθ α β : R) [Invertible A] [Invertible B] [Invertible β]
    [Invertible (cφ * cθ - sφ * sθ)] (a b : Fin 4 → R) (M : Fin 6 → Fin 6 → L) (i : Fin 4) :
    yangP α M i = (⅟β * ⅟(cφ * cθ - sφ * sθ)) •
      ((⅟B * β * cφ) • (deformedP B cθ sθ α b M i - α • ∑ j : Fin 4, raise4 b j • yangM M i j) -
        (⅟A * α * sθ) •
          (deformedX A cφ sφ β a M i - β • ∑ j : Fin 4, raise4 a j • yangM M i j)) := by
  rw [deformedX_def, deformedP_def, add_sub_cancel_right, add_sub_cancel_right, yangX_def,
    yangP_def, smul_smul, smul_smul]
  have hcomm : cθ * cφ - sθ * sφ = cφ * cθ - sφ * sθ := by ring
  let _ : Invertible (cθ * cφ - sθ * sφ) := hcomm.symm ▸ inferInstance
  simpa only [hcomm] using
    linear_2x2_first B A cθ sθ cφ sφ β α (M (i.castAdd 2) 5) (M (i.castAdd 2) 4)

/-- Real trigonometric specialization of inverse formula (183). -/
theorem yangX_eq_inverse_deformed_real {L : Type*} [AddCommGroup L] [Module ℝ L]
    (A B φ θ α β : ℝ) (hA : A ≠ 0) (hB : B ≠ 0) (hα : α ≠ 0)
    (hcos : Real.cos (φ + θ) ≠ 0) (a b : Fin 4 → ℝ) (M : Fin 6 → Fin 6 → L) (i : Fin 4) :
    yangX β M i = (α * Real.cos (φ + θ))⁻¹ •
      ((A⁻¹ * α * Real.cos θ) • (deformedX A (Real.cos φ) (Real.sin φ) β a M i -
          β • ∑ j : Fin 4, raise4 a j • yangM M i j) -
        (B⁻¹ * β * Real.sin φ) • (deformedP B (Real.cos θ) (Real.sin θ) α b M i -
          α • ∑ j : Fin 4, raise4 b j • yangM M i j)) := by
  let _ := invertibleOfNonzero hA; let _ := invertibleOfNonzero hB; let _ := invertibleOfNonzero hα
  have hadd : Real.cos φ * Real.cos θ - Real.sin φ * Real.sin θ = Real.cos (φ + θ) :=
    (Real.cos_add φ θ).symm
  let _ : Invertible (Real.cos φ * Real.cos θ - Real.sin φ * Real.sin θ) :=
    hadd ▸ invertibleOfNonzero hcos
  simpa [invOf_eq_inv, hadd, DivisionMonoid.mul_inv_rev, mul_comm α (Real.cos (φ + θ))] using
    yangX_eq_inverse_deformed A B (Real.cos φ) (Real.sin φ) (Real.cos θ) (Real.sin θ) α β a b M i

/-- Real trigonometric specialization of inverse formula (184). -/
theorem yangP_eq_inverse_deformed_real {L : Type*} [AddCommGroup L] [Module ℝ L]
    (A B φ θ α β : ℝ) (hA : A ≠ 0) (hB : B ≠ 0) (hβ : β ≠ 0)
    (hcos : Real.cos (φ + θ) ≠ 0) (a b : Fin 4 → ℝ) (M : Fin 6 → Fin 6 → L) (i : Fin 4) :
    yangP α M i = (β * Real.cos (φ + θ))⁻¹ •
      ((B⁻¹ * β * Real.cos φ) • (deformedP B (Real.cos θ) (Real.sin θ) α b M i -
          α • ∑ j : Fin 4, raise4 b j • yangM M i j) -
        (A⁻¹ * α * Real.sin θ) • (deformedX A (Real.cos φ) (Real.sin φ) β a M i -
          β • ∑ j : Fin 4, raise4 a j • yangM M i j)) := by
  let _ := invertibleOfNonzero hA; let _ := invertibleOfNonzero hB; let _ := invertibleOfNonzero hβ
  have hadd : Real.cos φ * Real.cos θ - Real.sin φ * Real.sin θ = Real.cos (φ + θ) :=
    (Real.cos_add φ θ).symm
  let _ : Invertible (Real.cos φ * Real.cos θ - Real.sin φ * Real.sin θ) :=
    hadd ▸ invertibleOfNonzero hcos
  simpa [invOf_eq_inv, hadd, DivisionMonoid.mul_inv_rev, mul_comm β (Real.cos (φ + θ))] using
    yangP_eq_inverse_deformed A B (Real.cos φ) (Real.sin φ) (Real.cos θ) (Real.sin θ) α β a b M i

/-- The congruence pushforward `deformedGen` satisfies `IsSo15gGenerators` for `deformedMetric`. -/
theorem deformedGen_isSo15gGenerators {R L : Type*} [CommRing R] [LieRing L] [LieAlgebra R L]
    {i A B cφ sφ cθ sθ : R} {a b : Fin 4 → R} {M : Fin 6 → Fin 6 → L}
    (hM : IsSo15gGenerators i (eta6 R) M) (hφ : cφ ^ 2 + sφ ^ 2 = 1) (hθ : cθ ^ 2 + sθ ^ 2 = 1) :
    IsSo15gGenerators i (deformedMetric A B (sφ * cθ + cφ * sθ) a b)
      (deformedGen A B cφ sφ cθ sθ a b M) :=
  hM.congruence (fullTransformT A B cφ sφ cθ sθ a b)
    (fullTransformT_mul_eta6_mul_transpose a b hφ hθ)

/-- Real trigonometric specialization of `deformedGen_isSo15gGenerators`. -/
theorem deformedGen_isSo15gGenerators_real {L : Type*} [LieRing L] [LieAlgebra ℝ L]
    {i : ℝ} (A B φ θ : ℝ) (a b : Fin 4 → ℝ) {M : Fin 6 → Fin 6 → L}
    (hM : IsSo15gGenerators i (eta6 ℝ) M) :
    IsSo15gGenerators i (deformedMetric A B (Real.sin (φ + θ)) a b)
      (deformedGen A B (Real.cos φ) (Real.sin φ) (Real.cos θ) (Real.sin θ) a b M) := by
  have h := deformedGen_isSo15gGenerators (A := A) (B := B) (a := a) (b := b) hM
    (Real.cos_sq_add_sin_sq φ) (Real.cos_sq_add_sin_sq θ)
  rwa [← Real.sin_add φ θ] at h

private def deformedRepMat {R : Type*} [Ring R] (A B cφ sφ cθ sθ : R) (a b : Fin 4 → R) :
    Matrix (Fin 6) (Fin 6) R :=
  Matrix.of fun μ ν =>
    if _hμ : μ.1 < 4 then
      if _hν : ν.1 < 4 then if μ = ν then 1 else 0 else 0
    else if μ = 4 then
      if hν : ν.1 < 4 then raise4 a ⟨ν.1, hν⟩ else if ν = 4 then A * cφ else A * sφ
    else
      if hν : ν.1 < 4 then raise4 b ⟨ν.1, hν⟩ else if ν = 4 then B * sθ else B * cθ

private theorem deformedRepMat_topLeft {R : Type*} [Ring R] (A B cφ sφ cθ sθ : R)
    (a b : Fin 4 → R) (j : Fin 4) (γ : Fin 6) :
    deformedRepMat A B cφ sφ cθ sθ a b (j.castAdd 2) γ = if γ = j.castAdd 2 then 1 else 0 := by
  induction γ using fin6_cases_castAdd with
  | h4 k => by_cases hjk : j = k <;> simp [deformedRepMat, j.isLt, k.isLt, hjk, eq_comm]
  | p4 => simp [deformedRepMat, j.isLt, (castAdd_ne_four j).symm]
  | p5 => simp [deformedRepMat, j.isLt, (castAdd_ne_five j).symm]

private theorem deformedRepMat_four_castAdd {R : Type*} [Ring R] (A B cφ sφ cθ sθ : R)
    (a b : Fin 4 → R) (k : Fin 4) :
    deformedRepMat A B cφ sφ cθ sθ a b 4 (k.castAdd 2) = raise4 a k := by
  simp [deformedRepMat, k.isLt, -raise4_apply]

private theorem deformedRepMat_five_castAdd {R : Type*} [Ring R] (A B cφ sφ cθ sθ : R)
    (a b : Fin 4 → R) (k : Fin 4) :
    deformedRepMat A B cφ sφ cθ sθ a b 5 (k.castAdd 2) = raise4 b k := by
  simp [deformedRepMat, k.isLt, -raise4_apply]

private theorem sum_raise4_eta4 {R : Type*} [CommRing R] (a : Fin 4 → R) (j : Fin 4) :
    ∑ k : Fin 4, raise4 a k * eta4 R k j = a j := by fin_cases j <;> simp
private theorem sum_eta4_raise4 {R : Type*} [CommRing R] (i : Fin 4) (a : Fin 4 → R) :
    ∑ k : Fin 4, eta4 R i k * raise4 a k = a i := by fin_cases i <;> simp [Fin.sum_univ_four]
private theorem sum_raise4_eta4_raise4 {R : Type*} [CommRing R] (a b : Fin 4 → R) :
    ∑ k : Fin 4, (∑ h : Fin 4, raise4 a h * eta4 R h k) * raise4 b k = lorentzDot a b := by
  simp_rw [sum_raise4_eta4]; simp [Fin.sum_univ_four, lorentzDot_def]

private theorem deformedRepMat_mul_eta6_mul_transpose {R : Type*} [CommRing R]
    {A B cφ sφ cθ sθ : R} (a b : Fin 4 → R)
    (hφ : cφ ^ 2 + sφ ^ 2 = 1) (hθ : cθ ^ 2 + sθ ^ 2 = 1) :
    deformedRepMat A B cφ sφ cθ sθ a b * eta6 R * (deformedRepMat A B cφ sφ cθ sθ a b)ᵀ =
      deformedMetric A B (sφ * cθ + cφ * sθ) a b := by
  have h44 : deformedRepMat A B cφ sφ cθ sθ a b 4 4 = A * cφ := by simp [deformedRepMat]
  have h45 : deformedRepMat A B cφ sφ cθ sθ a b 4 5 = A * sφ := by simp [deformedRepMat]
  have h54 : deformedRepMat A B cφ sφ cθ sθ a b 5 4 = B * sθ := by simp [deformedRepMat]
  have h55 : deformedRepMat A B cφ sφ cθ sθ a b 5 5 = B * cθ := by simp [deformedRepMat]
  have he44 : eta6 R 4 4 = 1 := by simp
  have he45 : eta6 R 4 5 = 0 := by simp
  have he54 : eta6 R 5 4 = 0 := by simp
  have he55 : eta6 R 5 5 = 1 := by simp
  have he4 : ∀ k : Fin 4, eta6 R (k.castAdd 2) 4 = 0 := fun k => by simp [castAdd_ne_four k]
  have he5 : ∀ k : Fin 4, eta6 R (k.castAdd 2) 5 = 0 := fun k => by simp [castAdd_ne_five k]
  have he4c : ∀ k : Fin 4, eta6 R 4 (k.castAdd 2) = 0 := fun k => by
    simp [(castAdd_ne_four k).symm]
  have he5c : ∀ k : Fin 4, eta6 R 5 (k.castAdd 2) = 0 := fun k => by
    simp [(castAdd_ne_five k).symm]
  ext μ ν; simp only [Matrix.mul_apply, Matrix.transpose_apply, sum_fin6_split]
  induction μ using fin6_cases_castAdd <;> induction ν using fin6_cases_castAdd
  · simp [deformedRepMat_topLeft, eta6_castAdd_castAdd, castAdd2_eq_iff, he4, he5, he4c, he5c,
      (castAdd_ne_four _).symm, (castAdd_ne_five _).symm, -eta6_apply, -eta4_apply]
  · simp [deformedRepMat_topLeft, deformedRepMat_four_castAdd, eta6_castAdd_castAdd,
      castAdd2_eq_iff, he4, he5, he4c, he5c, (castAdd_ne_four _).symm, (castAdd_ne_five _).symm,
      sum_eta4_raise4, -eta6_apply, -eta4_apply, -raise4_apply]
  · simp [deformedRepMat_topLeft, deformedRepMat_five_castAdd, eta6_castAdd_castAdd,
      castAdd2_eq_iff, he4, he5, he4c, he5c, (castAdd_ne_four _).symm, (castAdd_ne_five _).symm,
      sum_eta4_raise4, -eta6_apply, -eta4_apply, -raise4_apply]
  · simp [deformedRepMat_topLeft, deformedRepMat_four_castAdd, eta6_castAdd_castAdd,
      castAdd2_eq_iff, he4, he5, he4c, he5c, (castAdd_ne_four _).symm, (castAdd_ne_five _).symm,
      sum_raise4_eta4, -eta6_apply, -eta4_apply, -raise4_apply]
  · suffices lorentzDot a a + A * cφ * (A * cφ) + A * sφ * (A * sφ) = aTilde A a by
      simpa [deformedRepMat_four_castAdd, h44, h45, eta6_castAdd_castAdd, he4, he5, he4c, he5c,
        he44, he45, he54, he55, sum_raise4_eta4_raise4, -eta6_apply, -eta4_apply, -raise4_apply]
    calc lorentzDot a a + A * cφ * (A * cφ) + A * sφ * (A * sφ)
        = lorentzDot a a + A ^ 2 * (cφ ^ 2 + sφ ^ 2) := by ring
      _ = aTilde A a := by rw [hφ, aTilde_def, lorentzSq_def]; ring
  · simp [deformedRepMat_four_castAdd, deformedRepMat_five_castAdd, h44, h45, h54, h55,
      eta6_castAdd_castAdd, he4, he5, he4c, he5c, he44, he45, he54, he55,
      sum_raise4_eta4_raise4, rhoTilde_def, -eta6_apply, -eta4_apply, -raise4_apply]; ring
  · simp [deformedRepMat_topLeft, deformedRepMat_five_castAdd, eta6_castAdd_castAdd,
      castAdd2_eq_iff, he4, he5, he4c, he5c, (castAdd_ne_four _).symm, (castAdd_ne_five _).symm,
      sum_raise4_eta4, -eta6_apply, -eta4_apply, -raise4_apply]
  · simp [deformedRepMat_four_castAdd, deformedRepMat_five_castAdd, h44, h45, h54, h55,
      eta6_castAdd_castAdd, he4, he5, he4c, he5c, he44, he45, he54, he55,
      sum_raise4_eta4_raise4, rhoTilde_def, lorentzDot_comm,
      -eta6_apply, -eta4_apply, -raise4_apply]; ring
  · suffices lorentzDot b b + B * sθ * (B * sθ) + B * cθ * (B * cθ) = bTilde B b by
      simpa [deformedRepMat_five_castAdd, h54, h55, eta6_castAdd_castAdd, he4, he5, he4c, he5c,
        he44, he45, he54, he55, sum_raise4_eta4_raise4, -eta6_apply, -eta4_apply, -raise4_apply]
    calc lorentzDot b b + B * sθ * (B * sθ) + B * cθ * (B * cθ)
        = lorentzDot b b + B ^ 2 * (cθ ^ 2 + sθ ^ 2) := by ring
      _ = bTilde B b := by rw [hθ, bTilde_def, lorentzSq_def]; ring

/-- Direct $6\mathrm{D}$ generator family realizing `(yangM, deformedX, deformedP, deformedH)`
satisfies `IsSo15gGenerators` for `deformedMetric`. -/
theorem deformedGenerators_isSo15gGenerators {R L : Type*} [CommRing R] [LieRing L] [LieAlgebra R L]
    {i A B cφ sφ cθ sθ α β : R} (a b : Fin 4 → R) {M : Fin 6 → Fin 6 → L}
    (hM : IsSo15gGenerators i (eta6 R) M) (hφ : cφ ^ 2 + sφ ^ 2 = 1) (hθ : cθ ^ 2 + sθ ^ 2 = 1) :
    ∃ Mtilde : Fin 6 → Fin 6 → L,
      IsSo15gGenerators i (deformedMetric A B (sφ * cθ + cφ * sθ) a b) Mtilde ∧
      (∀ j k : Fin 4, yangM Mtilde j k = yangM M j k) ∧
      (∀ j : Fin 4, yangX β Mtilde j = deformedX A cφ sφ β a M j) ∧
      (∀ j : Fin 4, yangP α Mtilde j = deformedP B cθ sθ α b M j) ∧
      yangH α β Mtilde = deformedH A B cφ sφ cθ sθ α β a b M := by
  let T := deformedRepMat A B cφ sφ cθ sθ a b
  let Mtilde := congruentGen T M
  have htop : ∀ j : Fin 4, ∀ γ : Fin 6, T (j.castAdd 2) γ = if γ = j.castAdd 2 then 1 else 0 :=
    deformedRepMat_topLeft A B cφ sφ cθ sθ a b
  have hT4 : ∀ k : Fin 4, T 4 (k.castAdd 2) = raise4 a k :=
    deformedRepMat_four_castAdd A B cφ sφ cθ sθ a b
  have hT5 : ∀ k : Fin 4, T 5 (k.castAdd 2) = raise4 b k :=
    deformedRepMat_five_castAdd A B cφ sφ cθ sθ a b
  have hT44 : T 4 4 = A * cφ := by simp [T, deformedRepMat]
  have hT45 : T 4 5 = A * sφ := by simp [T, deformedRepMat]
  have hT54 : T 5 4 = B * sθ := by simp [T, deformedRepMat]
  have hT55 : T 5 5 = B * cθ := by simp [T, deformedRepMat]
  have hX : ∀ j : Fin 4, yangX β Mtilde j = deformedX A cφ sφ β a M j := fun j => by
    rw [yangX_def]; change β • congruentGen T M (j.castAdd 2) 4 = deformedX A cφ sφ β a M j
    rw [congruentGen_topLeft_col T htop M j 4, deformedX_def, yangX_def]
    simp only [hT4, hT44, hT45, smul_add, smul_smul, Finset.smul_sum]; rw [sum_mul_smul]; module
  have hP : ∀ j : Fin 4, yangP α Mtilde j = deformedP B cθ sθ α b M j := fun j => by
    rw [yangP_def]; change α • congruentGen T M (j.castAdd 2) 5 = deformedP B cθ sθ α b M j
    rw [congruentGen_topLeft_col T htop M j 5, deformedP_def, yangP_def]
    simp only [hT5, hT54, hT55, smul_add, smul_smul, Finset.smul_sum]; rw [sum_mul_smul]; module
  have hH : yangH α β Mtilde = deformedH A B cφ sφ cθ sθ α β a b M := by
    have h4k : ∀ k : Fin 4, (α * β * (A * cφ * raise4 b k)) • M 4 (k.castAdd 2) =
        (-(α * β * (A * cφ)) * raise4 b k) • M (k.castAdd 2) 4 := fun k => by
      rw [hM.antisymm 4 (k.castAdd 2), smul_neg, ← neg_smul]; congr 1; ring
    have h5k : ∀ k : Fin 4, (α * β * (A * sφ * raise4 b k)) • M 5 (k.castAdd 2) =
        (-(α * β * (A * sφ)) * raise4 b k) • M (k.castAdd 2) 5 := fun k => by
      rw [hM.antisymm 5 (k.castAdd 2), smul_neg, ← neg_smul]; congr 1; ring
    calc yangH α β Mtilde
        = (α * β) • ∑ h : Fin 4, ∑ k : Fin 4, (raise4 a h * raise4 b k) • yangM M h k +
            (α * β * (B * sθ)) • ∑ h : Fin 4, raise4 a h • M (h.castAdd 2) 4 +
            (α * β * (B * cθ)) • ∑ h : Fin 4, raise4 a h • M (h.castAdd 2) 5 -
            (α * β * (A * cφ)) • ∑ k : Fin 4, raise4 b k • M (k.castAdd 2) 4 -
            (α * β * (A * sφ)) • ∑ k : Fin 4, raise4 b k • M (k.castAdd 2) 5 +
            (α * β * (A * B * (cφ * cθ - sφ * sθ))) • M 4 5 := by
          rw [yangH_def]; change (α * β) • congruentGen T M 4 5 = _
          conv_lhs =>
            rw [congruentGen_def, sum_fin6_split]; simp only [sum_fin6_split]
            simp only [hT4, hT5, hT44, hT45, hT54, hT55, hM.diag_zero 4, hM.diag_zero 5,
              smul_zero, add_zero, smul_add, Finset.sum_add_distrib, Finset.smul_sum, smul_smul,
              ← yangM_def]
            simp only [h4k, h5k]
            rw [hM.antisymm 5 4, sum2_mul_smul (α * β),
              sum_mul_swap_smul (α * β) (B * sθ) (raise4 a),
              sum_mul_swap_smul (α * β) (B * cθ) (raise4 a),
              sum_mul_smul (-(α * β * (A * cφ))), sum_mul_smul (-(α * β * (A * sφ)))]
          module
      _ = deformedH A B cφ sφ cθ sθ α β a b M := by
          symm
          have h1 : ∀ h k, β * (raise4 a h * (α * raise4 b k)) =
              (α * β) * (raise4 a h * raise4 b k) := fun _ _ => by ring
          have h2 : ∀ h k, α * (raise4 b h * (β * raise4 a k)) =
              (α * β) * (raise4 b h * raise4 a k) := fun _ _ => by ring
          conv_lhs =>
            rw [deformedH_def]
            simp only [deformedP_def, deformedX_def, yangH_def, yangP_def, yangX_def, smul_add,
              Finset.sum_add_distrib, Finset.smul_sum, smul_smul]
            simp only [h1, h2]; simp only [sum2_mul_smul]
            rw [sum_raise4_antisymm M hM a b,
              sum_mul_swap_smul β (B * cθ * α) (raise4 a),
              sum_mul_swap_smul β (B * sθ * α) (raise4 a),
              sum_mul_swap_smul α (A * cφ * β) (raise4 b),
              sum_mul_swap_smul α (A * sφ * β) (raise4 b)]
          module
  exact ⟨Mtilde, hM.congruence T (deformedRepMat_mul_eta6_mul_transpose a b hφ hθ),
    congruentGen_topLeft_castAdd T htop M, hX, hP, hH⟩

end DeformedGenerators

/-! ### 2. KL–Yang isomorphism (lines 275–278) and $\mathfrak{so}(2,4)$ hyperbolic congruence -/

section KLAndHyperbolic

/-- KL–Yang isomorphism (lines 275–278): when $a_k = b_k = 0$ and real $A, B \ne 0$ satisfy
$A^2 B^2 > \tilde{\rho}^2$, setting $\phi = 0$, $\theta = \arcsin(\tilde{\rho}/(AB))$,
$\alpha = \tilde{\alpha}/B$, $\beta = \tilde{\beta}/A$ gives $\cos(\phi+\theta) \ne 0$,
$\tilde{\rho} = A B \sin(\phi+\theta)$, a Lie isomorphism
$\mathfrak{so}(1,5) \simeq_{\mathrm{Lie}} \mathfrak{so}(1,5; g)$, and the KL commutation relations
together with $\hat{h} = \tilde{H}/(AB\cos(\phi+\theta))$. -/
theorem klYang_isomorphism (A B αTilde βTilde ρTilde : ℝ)
    (hA : A ≠ 0) (hB : B ≠ 0) (hρ : A ^ 2 * B ^ 2 > ρTilde ^ 2) :
    let φ : ℝ := 0
    let θ := Real.arcsin (ρTilde / (A * B))
    let α := αTilde / B
    let β := βTilde / A
    Real.cos (φ + θ) ≠ 0 ∧ A * B * Real.sin (φ + θ) = ρTilde ∧
      α ^ 2 = αTilde ^ 2 / B ^ 2 ∧ β ^ 2 = βTilde ^ 2 / A ^ 2 ∧
      Nonempty (so15 ℝ ≃ₗ⁅ℝ⁆ so15Deformed (deformedMetric A B (ρTilde / (A * B)) 0 0)) ∧
      ∀ {L : Type*} [LieRing L] [LieAlgebra ℝ L] {i : ℝ} {Mhat : Fin 6 → Fin 6 → L},
        IsSo15gGenerators i (eta6 ℝ) Mhat →
          let Mtilde := deformedGen A B (Real.cos φ) (Real.sin φ) (Real.cos θ) (Real.sin θ) 0 0 Mhat
          IsSo15gGenerators i (deformedMetric A B (ρTilde / (A * B)) 0 0) Mtilde ∧
            deformedH A B (Real.cos φ) (Real.sin φ) (Real.cos θ) (Real.sin θ) α β 0 0 Mhat =
              (A * B * Real.cos (φ + θ)) • yangH α β Mhat ∧
            yangH α β Mhat = (A * B * Real.cos (φ + θ))⁻¹ •
              deformedH A B (Real.cos φ) (Real.sin φ) (Real.cos θ) (Real.sin θ) α β 0 0 Mhat ∧
            (∀ j k : Fin 4,
              ⁅yangX β Mtilde j, yangX β Mtilde k⁆ = (i * βTilde ^ 2) • yangM Mtilde j k) ∧
            (∀ j k : Fin 4,
              ⁅yangP α Mtilde j, yangP α Mtilde k⁆ = (i * αTilde ^ 2) • yangM Mtilde j k) ∧
            (∀ j k : Fin 4, ⁅yangX β Mtilde j, yangP α Mtilde k⁆ =
              i • (eta4 ℝ j k • yangH α β Mtilde +
                (αTilde * βTilde / (A * B) * ρTilde) • yangM Mtilde j k)) := by
  intro φ θ α β
  have hAB : A * B ≠ 0 := mul_ne_zero hA hB
  have hsq : (ρTilde / (A * B)) ^ 2 < 1 := by
    rw [div_pow, mul_pow, div_lt_one (mul_pos (sq_pos_of_ne_zero hA) (sq_pos_of_ne_zero hB))]
    exact hρ
  have habs := abs_lt.mp ((sq_lt_one_iff_abs_lt_one _).mp hsq)
  have hsin : Real.sin (φ + θ) = ρTilde / (A * B) := by
    rw [zero_add]; exact Real.sin_arcsin (le_of_lt habs.1) (le_of_lt habs.2)
  have hcos : Real.cos (φ + θ) ≠ 0 := ne_of_gt <| by
    rw [zero_add, Real.cos_arcsin]; exact Real.sqrt_pos.mpr (sub_pos.mpr hsq)
  let _ := invertibleOfNonzero hA; let _ := invertibleOfNonzero (mul_ne_zero hB hcos)
  have hiso : Nonempty (so15 ℝ ≃ₗ⁅ℝ⁆ so15Deformed (deformedMetric A B (ρTilde / (A * B)) 0 0)) :=
    ⟨(so15EquivDeformed A B (Real.sin (φ + θ)) (Real.cos (φ + θ))
      (Real.sin_sq_add_cos_sq (φ + θ)) 0 0).trans (LieEquiv.ofEq _ _ (by rw [hsin]))⟩
  refine ⟨hcos, by rw [hsin, mul_div_cancel₀ _ hAB], by simp [α, div_pow], by simp [β, div_pow],
    hiso, ?_⟩
  intro L _ _ i Mhat hMhat
  let Mtilde := deformedGen A B (Real.cos φ) (Real.sin φ) (Real.cos θ) (Real.sin θ) 0 0 Mhat
  have hMtilde : IsSo15gGenerators i (deformedMetric A B (ρTilde / (A * B)) 0 0) Mtilde := by
    simpa [hsin] using deformedGen_isSo15gGenerators_real A B φ θ 0 0 hMhat
  have hH : deformedH A B (Real.cos φ) (Real.sin φ) (Real.cos θ) (Real.sin θ) α β 0 0 Mhat =
      (A * B * Real.cos (φ + θ)) • yangH α β Mhat := by simp [deformedH_def, Real.cos_add]
  have hHinv : yangH α β Mhat = (A * B * Real.cos (φ + θ))⁻¹ •
      deformedH A B (Real.cos φ) (Real.sin φ) (Real.cos θ) (Real.sin θ) α β 0 0 Mhat := by
    rw [hH, smul_smul, inv_mul_cancel₀ (mul_ne_zero hAB hcos), one_smul]
  refine ⟨hMtilde, hH, hHinv, ?_, ?_, ?_⟩
  · intro j k; rw [deformed_yangX_yangX_bracket hMtilde β j k]
    simp only [Pi.zero_apply, zero_smul, sub_zero, smul_zero, add_zero, aTilde_def, lorentzSq_def,
      lorentzDot_def, neg_zero, mul_zero, smul_smul]; congr 1; simp only [β]; field_simp [hA]
  · intro j k; rw [deformed_yangP_yangP_bracket hMtilde α j k]
    simp only [Pi.zero_apply, zero_smul, sub_zero, smul_zero, add_zero, bTilde_def, lorentzSq_def,
      lorentzDot_def, neg_zero, mul_zero, smul_smul]; congr 1; simp only [α]; field_simp [hB]
  · intro j k; rw [deformed_yangX_yangP_bracket hMtilde α β j k]
    simp only [Pi.zero_apply, mul_zero, zero_smul, add_zero, sub_zero, rhoTilde_def,
      lorentzDot_def, neg_zero]; congr 3; simp only [α, β]; field_simp [hA, hB]

/-- Algebraic $\mathfrak{so}(2,4)$ congruence pushforward for $c^2 - s^2 = 1$ (lines 280–283). -/
theorem lowerTriangularS_so24_congruence {R L : Type*} [CommRing R] [LieRing L] [LieAlgebra R L]
    {i A B s c : R} {a b : Fin 4 → R} {Mhat : Fin 6 → Fin 6 → L}
    (hMhat : IsSo15gGenerators i (metricSig6 R 1 (-1)) Mhat) (hc : c ^ 2 - s ^ 2 = 1) :
    IsSo15gGenerators i (deformedMetric24 A B s a b)
      (congruentGen (lowerTriangularS A (B * s) (B * c) a b) Mhat) :=
  hMhat.congruence _ (lowerTriangularS_mul_metricSig6_mul_transpose a b hc)

/-- Hyperbolic $\mathfrak{so}(2,4)$ congruence pushforward under `hyperbolicS` (lines 280–283). -/
theorem hyperbolicS_isSo15gGenerators {L : Type*} [LieRing L] [LieAlgebra ℝ L]
    {i : ℝ} (A B φ θ : ℝ) (a b : Fin 4 → ℝ) {Mhat : Fin 6 → Fin 6 → L}
    (hMhat : IsSo15gGenerators i (metricSig6 ℝ 1 (-1)) Mhat) :
    IsSo15gGenerators i (deformedMetric24 A B (Real.sinh (θ - φ)) a b)
      (congruentGen (hyperbolicS A B φ θ a b) Mhat) :=
  hMhat.congruence _ (hyperbolicS_mul_metricSig6_mul_transpose A B φ θ a b)

/-- Diagonal hyperbolic specialization $\phi = \theta$ where $\sinh(\theta - \phi) = 0$ and
$\tilde{\rho} = a \cdot b$ (lines 282–283). -/
theorem hyperbolicS_diag_isSo15gGenerators {L : Type*} [LieRing L] [LieAlgebra ℝ L]
    {i : ℝ} (A B φ : ℝ) (a b : Fin 4 → ℝ) {Mhat : Fin 6 → Fin 6 → L}
    (hMhat : IsSo15gGenerators i (metricSig6 ℝ 1 (-1)) Mhat) :
    IsSo15gGenerators i (deformedMetric24 A B 0 a b)
      (congruentGen (hyperbolicS A B φ φ a b) Mhat) ∧
      rhoTilde A B (Real.sinh (φ - φ)) a b = lorentzDot a b := by
  have h := hyperbolicS_isSo15gGenerators A B φ φ a b hMhat
  rw [sub_self, Real.sinh_zero] at h
  exact ⟨h, hyperbolicS_diag_rho_eq_zero A B φ a b⟩

/-- Non-vacuous complex $\mathfrak{so}(2,4)$ witness with $c = 5/3, s = 4/3$,
$c_\theta = 13/5, s_\theta = 12/5$, $a \ne 0$, $b \ne 0$. -/
theorem hyperbolic_complexGen_so24_witness :
    let a : Fin 4 → ℂ := ![1, 0, 0, 0]
    let b : Fin 4 → ℂ := ![0, 1, 0, 0]
    let Mhat := complexGen Complex.I (metricSig6 ℂ 1 (-1))
    IsSo15gGenerators Complex.I (deformedMetric24 (2 : ℂ) 3 (4 / 3) a b)
      (congruentGen (lowerTriangularS (2 : ℂ) (3 * (4 / 3)) (3 * (5 / 3)) a b) Mhat) ∧
    IsSo15gGenerators Complex.I (deformedMetric24 (2 : ℂ) 3 (8 / 15) a b)
      (congruentGen (fullTransformT (2 : ℂ) 3 (5 / 3) (4 / 3) (13 / 5) (12 / 5) a b) Mhat) := by
  have hMhat := complexGen_isSo15gGenerators Complex.I_mul_I (metricSig6_transpose ℂ 1 (-1))
  have hS := lowerTriangularS_so24_congruence (A := (2 : ℂ)) (B := 3)
    (a := (![1, 0, 0, 0] : Fin 4 → ℂ)) (b := ![0, 1, 0, 0]) hMhat
    (by norm_num : (5 / 3 : ℂ) ^ 2 - (4 / 3 : ℂ) ^ 2 = 1)
  have hT := hMhat.congruence _ (fullTransformT_so24_mul_metricSig6_mul_transpose
    (A := (2 : ℂ)) (B := 3) (![1, 0, 0, 0] : Fin 4 → ℂ) ![0, 1, 0, 0]
    (by norm_num : (5 / 3 : ℂ) ^ 2 - (4 / 3 : ℂ) ^ 2 = 1)
    (by norm_num : (13 / 5 : ℂ) ^ 2 - (12 / 5 : ℂ) ^ 2 = 1))
  rw [show (5 / 3 : ℂ) * (12 / 5) - (4 / 3) * (13 / 5) = 8 / 15 by norm_num] at hT
  exact ⟨hS, hT⟩

/-- Algebraic 2-angle hyperbolic $\mathfrak{so}(2,4)$ congruence for `fullTransformT` when
$c_\varphi^2 - s_\varphi^2 = 1$ and $c_\theta^2 - s_\theta^2 = 1$ (lines 281–283). -/
theorem fullTransformT_so24_isSo15gGenerators {R L : Type*} [CommRing R] [LieRing L]
    [LieAlgebra R L] {i A B cφ sφ cθ sθ : R} {a b : Fin 4 → R} {Mhat : Fin 6 → Fin 6 → L}
    (hMhat : IsSo15gGenerators i (metricSig6 R 1 (-1)) Mhat)
    (hφ : cφ ^ 2 - sφ ^ 2 = 1) (hθ : cθ ^ 2 - sθ ^ 2 = 1) :
    IsSo15gGenerators i (deformedMetric24 A B (cφ * sθ - sφ * cθ) a b)
      (deformedGen A B cφ sφ cθ sθ a b Mhat) :=
  hMhat.congruence _ (fullTransformT_so24_mul_metricSig6_mul_transpose a b hφ hθ)

/-- Real 2-angle hyperbolic $\mathfrak{so}(2,4)$ congruence with $\cosh, \sinh$, yielding
$\tilde{\rho} = 0$ when $\phi = \theta$ and $a = b = 0$ (lines 281–283). -/
theorem fullTransformT_so24_real_isSo15gGenerators {L : Type*} [LieRing L] [LieAlgebra ℝ L]
    {i : ℝ} (A B φ θ : ℝ) (a b : Fin 4 → ℝ) {Mhat : Fin 6 → Fin 6 → L}
    (hMhat : IsSo15gGenerators i (metricSig6 ℝ 1 (-1)) Mhat) :
    IsSo15gGenerators i (deformedMetric24 A B (Real.sinh (θ - φ)) a b)
      (deformedGen A B (Real.cosh φ) (Real.sinh φ) (Real.cosh θ) (Real.sinh θ) a b Mhat) ∧
      (φ = θ → rhoTilde A B (Real.sinh (θ - φ)) a b = lorentzDot a b) := by
  refine ⟨hMhat.congruence _ (fullTransformT_so24_real_mul_metricSig6_mul_transpose A B φ θ a b),
    fun h => by subst h; simp [rhoTilde_def]⟩

end KLAndHyperbolic

end Papers.arxiv_2404_01792
