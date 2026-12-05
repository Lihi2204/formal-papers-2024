module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Priyabrata Bag, Azad Rohilla, and Harsh Trivedi, "Quantum $U$-channels on $S$-spaces",
arXiv:2404.18160v1, https://arxiv.org/abs/2404.18160. Original paper copyright (c) 2024 the
author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
original authors is implied. See README.md. -/

public import Papers.arxiv_2404_18160.Defs

import PaperLib.Analysis.CStarAlgebra.Stinespring

/-!
# Completely $U$-Positive Maps, Stinespring $U$-Dilation, and Completely $U$-Co-Positive Maps

Formalization of Section 2 (`\label{sec1}`) of Bag, Rohilla, and Trivedi,
*Quantum $U$-channels on $S$-spaces* (`arXiv:2404.18160v1`):

1. **Proposition 2.1 (`\label{prop1}`)**: a linear map
   $\phi : B(\mathcal{H}_1) \to B(\mathcal{H}_2)$ is completely positive if and only if
   $\psi(X) = U_2 \phi(U_1^* X)$ is completely $(U_1, U_2)$-positive.
2. **Theorem 2.2 (`\label{2.2}`, Stinespring-type representation)**: every completely
   $(U_1, U_2)$-positive map $\psi : B(\mathcal{H}_1) \to B(\mathcal{H}_2)$ admits a complex
   Hilbert space $\mathcal{H}$, a unital $\star$-representation
   $\pi : B(\mathcal{H}_1) \to B(\mathcal{H})$ with fundamental unitary $U = \pi(U_1)$, and a
   bounded operator $R : \mathcal{H}_2 \to \mathcal{H}$ such that
   $\psi(V) = R^{\#} \pi(V) R$ where $R^{\#} = U_2 R^* U^*$; moreover, if $\psi(U_1) = U_2$, then
   $R^* R = I_{\mathcal{H}_2}$.
3. **Theorem 2.3 and Remark 2.4**: if $\phi(U_1^* V) = U_2^* \phi(V)$ and
   $\phi(U_1 V) = U_2 \phi(V)$ for all $V \in B(\mathcal{H}_1)$, then $\phi$ is CP if and only if
   $\phi$ is $(U_1, U_2)$-CP (and the single-space specialization $U_1 = U_2 = U$).
4. **Proposition 2.6 (`\label{prop2}`)**: $\phi$ is completely co-positive if and only if
   $\psi(X) = U_2 \phi(U_1^* X)$ is completely $(U_1, U_2)$-co-positive; hence $\phi$ is PPT if and
   only if $\psi$ is $(U_1, U_2)$-PPT.

## Main declarations

- `Papers.«arxiv-2404.18160».IsPositive`,
  `Papers.«arxiv-2404.18160».isPositive_iff_isU1U2Positive_uTwist`,
  `Papers.«arxiv-2404.18160».isU1U2Positive_iff_isPositive_uUntwist`: 1-positivity correspondence
  under the $U$-twist.
- `Papers.«arxiv-2404.18160».isCompletelyPositive_iff_isCompletelyUPositive_uTwist`:
  Proposition 2.1.
- `Papers.«arxiv-2404.18160».isCompletelyUPositive_iff_isCompletelyPositive_uUntwist`: untwisted
  form of Proposition 2.1.
- `Papers.«arxiv-2404.18160».isU1U2Hermitian_of_isU1U2Positive`,
  `Papers.«arxiv-2404.18160».isU1U2Hermitian_of_isCompletelyUPositive`: every
  $(U_1, U_2)$-positive (in particular, every $(U_1, U_2)$-CP) map satisfies the adjoint
  compatibility $\psi(U_1 V^* U_1) = U_2 \psi(V)^* U_2$.
- `Papers.«arxiv-2404.18160».uStinespringDilation`,
  `Papers.«arxiv-2404.18160».exists_uStinespringDilation`,
  `Papers.«arxiv-2404.18160».exists_stinespring_of_isCompletelyUPositive`,
  `Papers.«arxiv-2404.18160».UStinespringDilation.op_adjoint_comp_self_eq_one`,
  `Papers.«arxiv-2404.18160».UStinespringDilation.isCompletelyUPositive`: Stinespring-type
  representation for completely $(U_1, U_2)$-positive maps (Theorem 2.2).
- `Papers.«arxiv-2404.18160».isCompletelyPositive_iff_isCompletelyUPositive_of_comm`: Theorem 2.3.
- `Papers.«arxiv-2404.18160».isCompletelyPositive_iff_isUCP_of_comm`: Remark 2.4.
- `Papers.«arxiv-2404.18160».isCompletelyCoPositive_iff_isCompletelyCoUPositive_uTwist`:
  Proposition 2.6.
- `Papers.«arxiv-2404.18160».isPPT_iff_isUPPT_uTwist`: PPT correspondence corollary of
  Propositions 2.1 and 2.6.

## Source correspondence

All references are to `main.tex` (`arXiv:2404.18160v1`):
- 1-positivity under $U$-twisting (Remark 6.4, line 572):
  `isPositive_iff_isU1U2Positive_uTwist`, `isU1U2Positive_iff_isPositive_uUntwist`,
  `isU1U2Hermitian_of_isU1U2Positive`.
- Proposition 2.1 (`\label{prop1}`, lines 238–260):
  `isCompletelyPositive_iff_isCompletelyUPositive_uTwist`,
  `isCompletelyUPositive_iff_isCompletelyPositive_uUntwist`.
- Theorem 2.2 (`\label{2.2}`, lines 263–276): `uStinespringDilation`,
  `exists_uStinespringDilation`, `exists_stinespring_of_isCompletelyUPositive`,
  `UStinespringDilation.op_adjoint_comp_self_eq_one`,
  `UStinespringDilation.isCompletelyUPositive`.
- Theorem 2.3 & Remark (lines 278–302): `isCompletelyPositive_iff_isCompletelyUPositive_of_comm`,
  `isCompletelyPositive_iff_isUCP_of_comm`.
- Proposition 2.6 (`\label{prop2}`, lines 316–333):
  `isCompletelyCoPositive_iff_isCompletelyCoUPositive_uTwist`,
  `isCompletelyCoUPositive_iff_isCompletelyCoPositive_uUntwist`, `isPPT_iff_isUPPT_uTwist`.
-/

public section

noncomputable section

open scoped CStarAlgebra ComplexOrder InnerProductSpace

namespace Papers.arxiv_2404_18160

section PositiveDef

variable {H₁ H₂ : Type*}
  [NormedAddCommGroup H₁] [InnerProductSpace ℂ H₁]
  [NormedAddCommGroup H₂] [InnerProductSpace ℂ H₂]

/-- A linear map $\phi : B(\mathcal{H}_1) \to B(\mathcal{H}_2)$ is **positive** if $0 \le V$
implies $0 \le \phi(V)$ for all $V \in B(\mathcal{H}_1)$. -/
def IsPositive (φ : (H₁ →L[ℂ] H₁) →ₗ[ℂ] (H₂ →L[ℂ] H₂)) : Prop :=
  ∀ V : H₁ →L[ℂ] H₁, 0 ≤ V → 0 ≤ φ V

/-- Unfolding characterization of `Papers.«arxiv-2404.18160».IsPositive`. -/
@[simp, grind =]
theorem isPositive_iff (φ : (H₁ →L[ℂ] H₁) →ₗ[ℂ] (H₂ →L[ℂ] H₂)) :
    IsPositive φ ↔ ∀ V : H₁ →L[ℂ] H₁, 0 ≤ V → 0 ≤ φ V :=
  Iff.rfl

end PositiveDef

section SectionTwo

variable {H H₁ H₂ : Type*}
  [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
  [NormedAddCommGroup H₁] [InnerProductSpace ℂ H₁] [CompleteSpace H₁]
  [NormedAddCommGroup H₂] [InnerProductSpace ℂ H₂] [CompleteSpace H₂]

/-- A linear map $\phi : B(\mathcal{H}_1) \to B(\mathcal{H}_2)$ is positive if and only if
$\psi(X) = U_2 \phi(U_1^* X)$ is $(U_1, U_2)$-positive. -/
theorem isPositive_iff_isU1U2Positive_uTwist
    (U₁ : unitary (H₁ →L[ℂ] H₁)) (U₂ : unitary (H₂ →L[ℂ] H₂))
    (φ : (H₁ →L[ℂ] H₁) →ₗ[ℂ] (H₂ →L[ℂ] H₂)) :
    IsPositive φ ↔ IsU1U2Positive U₁ U₂ (uTwist U₁ U₂ φ) := by
  rw [isPositive_iff, isU1U2Positive_iff]
  constructor
  · intro hφ V hV
    rw [isUPositive_iff, uTwist_apply, ← mul_assoc, Unitary.coe_star_mul_self, one_mul]
    rw [isUPositive_iff] at hV
    exact hφ (star (U₁ : H₁ →L[ℂ] H₁) * V) hV
  · intro hψ V hV
    have hUV : IsUPositive U₁ ((U₁ : H₁ →L[ℂ] H₁) * V) := isUPositive_unitary_mul hV
    have hmap := hψ ((U₁ : H₁ →L[ℂ] H₁) * V) hUV
    rw [isUPositive_iff, uTwist_apply, ← mul_assoc, Unitary.coe_star_mul_self, one_mul,
      ← mul_assoc, Unitary.coe_star_mul_self, one_mul] at hmap
    exact hmap

/-- Untwisted form of 1-positivity: $\psi : B(\mathcal{H}_1) \to B(\mathcal{H}_2)$ is
$(U_1, U_2)$-positive if and only if $\phi(X) = U_2^* \psi(U_1 X)$ is positive. -/
theorem isU1U2Positive_iff_isPositive_uUntwist
    (U₁ : unitary (H₁ →L[ℂ] H₁)) (U₂ : unitary (H₂ →L[ℂ] H₂))
    (ψ : (H₁ →L[ℂ] H₁) →ₗ[ℂ] (H₂ →L[ℂ] H₂)) :
    IsU1U2Positive U₁ U₂ ψ ↔ IsPositive (uUntwist U₁ U₂ ψ) := by
  have h := isPositive_iff_isU1U2Positive_uTwist U₁ U₂ (uUntwist U₁ U₂ ψ)
  rw [uTwist_uUntwist] at h
  exact h.symm

/-- **Proposition 2.1** (`\label{prop1}`): a linear map
$\phi : B(\mathcal{H}_1) \to B(\mathcal{H}_2)$ is completely positive if and only if
$\psi(X) = U_2 \phi(U_1^* X)$ is completely $(U_1, U_2)$-positive. -/
theorem isCompletelyPositive_iff_isCompletelyUPositive_uTwist
    (U₁ : unitary (H₁ →L[ℂ] H₁)) (U₂ : unitary (H₂ →L[ℂ] H₂))
    (φ : (H₁ →L[ℂ] H₁) →ₗ[ℂ] (H₂ →L[ℂ] H₂)) :
    IsCompletelyPositive φ ↔ IsCompletelyUPositive U₁ U₂ (uTwist U₁ U₂ φ) := by
  rw [isCompletelyPositive_iff, isCompletelyUPositive_iff]
  constructor
  · intro hφ l V hV
    rw [isUlPositive_iff, map_uTwist_eq, ← mul_assoc, star_diagUnitary_mul_self, one_mul]
    rw [isUlPositive_iff] at hV
    exact hφ l (star (diagUnitary U₁ l) * V) hV
  · intro hψ l V hV
    have hUV : IsUlPositive U₁ (diagUnitary U₁ l * V) :=
      (isUlPositive_diagUnitary_mul_iff U₁ V).mpr hV
    have hmap := hψ l (diagUnitary U₁ l * V) hUV
    rw [isUlPositive_iff, map_uTwist_eq, ← mul_assoc, star_diagUnitary_mul_self, one_mul,
      ← mul_assoc, star_diagUnitary_mul_self, one_mul] at hmap
    exact hmap

/-- Untwisted form of **Proposition 2.1**: a linear map
$\psi : B(\mathcal{H}_1) \to B(\mathcal{H}_2)$ is completely $(U_1, U_2)$-positive if and only if
$\phi(X) = U_2^* \psi(U_1 X)$ is completely positive. -/
theorem isCompletelyUPositive_iff_isCompletelyPositive_uUntwist
    (U₁ : unitary (H₁ →L[ℂ] H₁)) (U₂ : unitary (H₂ →L[ℂ] H₂))
    (ψ : (H₁ →L[ℂ] H₁) →ₗ[ℂ] (H₂ →L[ℂ] H₂)) :
    IsCompletelyUPositive U₁ U₂ ψ ↔ IsCompletelyPositive (uUntwist U₁ U₂ ψ) := by
  have h := isCompletelyPositive_iff_isCompletelyUPositive_uTwist U₁ U₂ (uUntwist U₁ U₂ ψ)
  rw [uTwist_uUntwist] at h
  exact h.symm

/-- Every $(U_1, U_2)$-positive map satisfies the adjoint compatibility
$\psi(U_1 V^* U_1) = U_2 \psi(V)^* U_2$. -/
theorem isU1U2Hermitian_of_isU1U2Positive
    {U₁ : unitary (H₁ →L[ℂ] H₁)} {U₂ : unitary (H₂ →L[ℂ] H₂)}
    {ψ : (H₁ →L[ℂ] H₁) →ₗ[ℂ] (H₂ →L[ℂ] H₂)} (hψ : IsU1U2Positive U₁ U₂ ψ) :
    IsU1U2Hermitian U₁ U₂ ψ := by
  have hφ : IsPositive (uUntwist U₁ U₂ ψ) :=
    (isU1U2Positive_iff_isPositive_uUntwist U₁ U₂ ψ).mp hψ
  let φ := uUntwist U₁ U₂ ψ
  have hφ_sa : ∀ A : H₁ →L[ℂ] H₁, IsSelfAdjoint A → IsSelfAdjoint (φ A) := by
    intro A hA
    let M : H₁ →L[ℂ] H₁ := (‖A‖ : ℂ) • (1 : H₁ →L[ℂ] H₁)
    have hM_nonneg : 0 ≤ M := by
      have h1 : (0 : H₁ →L[ℂ] H₁) ≤ 1 := zero_le_one
      have hnorm : (0 : ℂ) ≤ (‖A‖ : ℂ) :=
        Complex.nonneg_iff.mpr ⟨by simp, by simp⟩
      exact smul_nonneg hnorm h1
    have hMA_nonneg : 0 ≤ M + A := by
      rw [ContinuousLinearMap.nonneg_iff_isPositive, ContinuousLinearMap.isPositive_iff_complex]
      intro h
      have hsym : (A : H₁ →L[ℂ] H₁).IsSymmetric :=
        ContinuousLinearMap.isSelfAdjoint_iff_isSymmetric.mp hA
      have hreal : (⟪A h, h⟫_ℂ).im = 0 := by
        rw [← Complex.conj_eq_iff_im]
        calc
          starRingEnd ℂ ⟪A h, h⟫_ℂ = ⟪h, A h⟫_ℂ := inner_conj_symm h (A h)
          _ = ⟪A h, h⟫_ℂ := (hsym h h).symm
      have hbound : ‖⟪A h, h⟫_ℂ‖ ≤ ‖A‖ * ‖h‖ * ‖h‖ := by
        calc
          ‖⟪A h, h⟫_ℂ‖ ≤ ‖A h‖ * ‖h‖ := norm_inner_le_norm (A h) h
          _ ≤ (‖A‖ * ‖h‖) * ‖h‖ := mul_le_mul_of_nonneg_right (A.le_opNorm h) (norm_nonneg h)
          _ = ‖A‖ * ‖h‖ * ‖h‖ := by ring
      have hre_bound : -((‖A‖ : ℝ) * (‖h‖ * ‖h‖)) ≤ (⟪A h, h⟫_ℂ).re := by
        have h1 : ‖(⟪A h, h⟫_ℂ).re‖ ≤ ‖⟪A h, h⟫_ℂ‖ := Complex.abs_re_le_norm _
        have h2 : |(⟪A h, h⟫_ℂ).re| ≤ ‖A‖ * (‖h‖ * ‖h‖) := by
          simpa [Real.norm_eq_abs, mul_assoc] using h1.trans hbound
        exact (abs_le.mp h2).1
      have hinner : ⟪(M + A) h, h⟫_ℂ = ((‖A‖ * (‖h‖ * ‖h‖) + (⟪A h, h⟫_ℂ).re : ℝ) : ℂ) := by
        simp only [M, add_apply, smul_apply, one_apply_eq_self, inner_add_left, inner_smul_left,
          Complex.conj_ofReal, inner_self_eq_norm_sq_to_K, Complex.coe_algebraMap, sq]
        apply Complex.ext
        · simp
        · simp [hreal]
      rw [hinner]
      exact ⟨by simp, by simp; linarith⟩
    have hsub : A = (M + A) - M := (add_sub_cancel_left M A).symm
    have hφ1 : IsSelfAdjoint (φ (M + A)) := IsSelfAdjoint.of_nonneg (hφ (M + A) hMA_nonneg)
    have hφ2 : IsSelfAdjoint (φ M) := IsSelfAdjoint.of_nonneg (hφ M hM_nonneg)
    rw [hsub, map_sub]
    exact hφ1.sub hφ2
  have hφ_star : ∀ X : H₁ →L[ℂ] H₁, φ (star X) = star (φ X) := by
    intro X
    let A : H₁ →L[ℂ] H₁ := (1 / 2 : ℂ) • (X + star X)
    let B : H₁ →L[ℂ] H₁ := (-Complex.I / 2 : ℂ) • (X - star X)
    have hA_sa : IsSelfAdjoint A := by
      rw [IsSelfAdjoint, star_smul, star_add, star_star, add_comm (star X)]
      simp [A]
    have hB_sa : IsSelfAdjoint B := by
      rw [IsSelfAdjoint, star_smul, star_sub, star_star]
      have hconj : star (-Complex.I / 2 : ℂ) = Complex.I / 2 := by
        simp [div_eq_mul_inv]
      rw [hconj]
      ext x
      simp only [B, smul_apply, sub_apply]
      rw [← neg_sub (X x) ((star X) x), smul_neg, ← neg_smul]
      congr 1
      ring
    have hX : A + Complex.I • B = X := by
      ext x
      simp only [A, B, add_apply, smul_apply, sub_apply]
      rw [smul_smul, smul_add, smul_sub]
      have hc1 : Complex.I * (-Complex.I / 2) = (1 / 2 : ℂ) := by
        calc
          Complex.I * (-Complex.I / 2) = -(Complex.I * Complex.I) / 2 := by ring
          _ = -(-1) / 2 := by rw [Complex.I_mul_I]
          _ = 1 / 2 := by ring
      rw [hc1]
      module
    have hstarX : A - Complex.I • B = star X := by
      ext x
      simp only [A, B, sub_apply, add_apply, smul_apply]
      rw [smul_smul, smul_add, smul_sub]
      have hc1 : Complex.I * (-Complex.I / 2) = (1 / 2 : ℂ) := by
        calc
          Complex.I * (-Complex.I / 2) = -(Complex.I * Complex.I) / 2 := by ring
          _ = -(-1) / 2 := by rw [Complex.I_mul_I]
          _ = 1 / 2 := by ring
      rw [hc1]
      module
    have h1 := (hφ_sa A hA_sa).star_eq
    have h2 := (hφ_sa B hB_sa).star_eq
    calc
      φ (star X) = φ (A - Complex.I • B) := by rw [hstarX]
      _ = φ A - Complex.I • φ B := by rw [map_sub, map_smul φ Complex.I B]
      _ = star (φ A) + star (Complex.I : ℂ) • star (φ B) := by
        rw [h1, h2, Complex.star_def, Complex.conj_I, neg_smul, sub_eq_add_neg]
      _ = star (φ A + Complex.I • φ B) := by rw [star_add, star_smul]
      _ = star (φ (A + Complex.I • B)) := by rw [map_add, map_smul φ Complex.I B]
      _ = star (φ X) := by rw [hX]
  rw [isU1U2Hermitian_iff]
  intro V
  have hstar := hφ_star (star (U₁ : H₁ →L[ℂ] H₁) * V)
  simp only [φ, uUntwist_apply, star_mul, star_star] at hstar
  have hU1V : (U₁ : H₁ →L[ℂ] H₁) * (star (U₁ : H₁ →L[ℂ] H₁) * V) = V := by
    rw [← mul_assoc, Unitary.mul_star_self_of_mem U₁.2, one_mul]
  rw [hU1V] at hstar
  calc
    ψ ((U₁ : H₁ →L[ℂ] H₁) * star V * (U₁ : H₁ →L[ℂ] H₁)) =
        (U₂ : H₂ →L[ℂ] H₂) *
          (star (U₂ : H₂ →L[ℂ] H₂) *
            ψ ((U₁ : H₁ →L[ℂ] H₁) * (star V * (U₁ : H₁ →L[ℂ] H₁)))) := by
      rw [← mul_assoc, Unitary.mul_star_self_of_mem U₂.2, one_mul, mul_assoc]
    _ = (U₂ : H₂ →L[ℂ] H₂) * (star (ψ V) * (U₂ : H₂ →L[ℂ] H₂)) := by rw [hstar]
    _ = (U₂ : H₂ →L[ℂ] H₂) * star (ψ V) * (U₂ : H₂ →L[ℂ] H₂) := (mul_assoc _ _ _).symm

/-- Every completely $(U_1, U_2)$-positive map satisfies the adjoint compatibility
$\psi(U_1 V^* U_1) = U_2 \psi(V)^* U_2$. -/
theorem isU1U2Hermitian_of_isCompletelyUPositive
    {U₁ : unitary (H₁ →L[ℂ] H₁)} {U₂ : unitary (H₂ →L[ℂ] H₂)}
    {ψ : (H₁ →L[ℂ] H₁) →ₗ[ℂ] (H₂ →L[ℂ] H₂)} (hψ : IsCompletelyUPositive U₁ U₂ ψ) :
    IsU1U2Hermitian U₁ U₂ ψ := by
  refine isU1U2Hermitian_of_isU1U2Positive ((isU1U2Positive_iff _ _ _).mpr fun V hV ↦ ?_)
  let M : CStarMatrix (Fin 1) (Fin 1) (H₁ →L[ℂ] H₁) :=
    CStarMatrix.ofMatrix (Matrix.of fun (_ _ : Fin 1) ↦ V)
  have hV1 : IsUlPositive U₁ M := by
    rw [isUlPositive_iff_sInnerVec]
    intro h
    simp only [M, CStarMatrix.ofMatrix_apply, Matrix.of_apply, Fin.sum_univ_one]
    exact (isUPositive_iff_sInner U₁ V).mp hV (h 0)
  have hmap := (isCompletelyUPositive_iff U₁ U₂ ψ).mp hψ 1 M hV1
  rw [isUlPositive_iff_sInnerVec] at hmap
  rw [isUPositive_iff_sInner]
  intro h
  simpa [M] using hmap (fun _ ↦ h)

end SectionTwo

section UStinespringSection

universe u v w

namespace UStinespringDilation

/-- Second assertion of **Theorem 2.2** (`\label{2.2}`): if $\psi(U_1) = U_2$, then
$R^* R = I_{\mathcal{H}_2}$. -/
theorem op_adjoint_comp_self_eq_one {H₁ : Type u} {H₂ : Type v}
    [NormedAddCommGroup H₁] [InnerProductSpace ℂ H₁] [CompleteSpace H₁]
    [NormedAddCommGroup H₂] [InnerProductSpace ℂ H₂] [CompleteSpace H₂]
    {U₁ : unitary (H₁ →L[ℂ] H₁)} {U₂ : unitary (H₂ →L[ℂ] H₂)}
    {ψ : (H₁ →L[ℂ] H₁) →ₗ[ℂ] (H₂ →L[ℂ] H₂)}
    (D : UStinespringDilation.{u, v, w} U₁ U₂ ψ)
    (hU : ψ (U₁ : H₁ →L[ℂ] H₁) = (U₂ : H₂ →L[ℂ] H₂)) :
    D.op.adjoint.comp D.op = 1 := by
  have h1 : (U₂ : H₂ →L[ℂ] H₂).comp (D.op.adjoint.comp D.op) = (U₂ : H₂ →L[ℂ] H₂) := by
    have hdil := (D.dilate_eq (U₁ : H₁ →L[ℂ] H₁)).symm.trans hU
    have hunit :
        (D.rep (U₁ : H₁ →L[ℂ] H₁)).adjoint.comp (D.rep (U₁ : H₁ →L[ℂ] H₁)) = 1 := by
      rw [← D.coe_fundUnitary, ← ContinuousLinearMap.star_eq_adjoint,
        ← ContinuousLinearMap.mul_def]
      exact Unitary.coe_star_mul_self D.fundUnitary
    calc
      (U₂ : H₂ →L[ℂ] H₂).comp (D.op.adjoint.comp D.op) =
          (U₂ : H₂ →L[ℂ] H₂).comp
            (D.op.adjoint.comp
              (((D.rep (U₁ : H₁ →L[ℂ] H₁)).adjoint.comp
                (D.rep (U₁ : H₁ →L[ℂ] H₁))).comp D.op)) := by
        rw [hunit, ContinuousLinearMap.one_def, ContinuousLinearMap.id_comp]
      _ = ((U₂ : H₂ →L[ℂ] H₂).comp
            (D.op.adjoint.comp (D.rep (U₁ : H₁ →L[ℂ] H₁)).adjoint)).comp
            ((D.rep (U₁ : H₁ →L[ℂ] H₁)).comp D.op) := by
        simp only [ContinuousLinearMap.comp_assoc]
      _ = (U₂ : H₂ →L[ℂ] H₂) := hdil
  have h2 := congrArg (fun T : H₂ →L[ℂ] H₂ ↦ star (U₂ : H₂ →L[ℂ] H₂) * T) h1
  have hU2 : (star (U₂ : H₂ →L[ℂ] H₂)).comp (U₂ : H₂ →L[ℂ] H₂) = 1 :=
    Unitary.coe_star_mul_self U₂
  simpa only [ContinuousLinearMap.mul_def, ← ContinuousLinearMap.comp_assoc,
    hU2, ContinuousLinearMap.one_def, ContinuousLinearMap.id_comp] using h2

/-- Conversely, every map admitting a `UStinespringDilation` is completely $(U_1, U_2)$-positive. -/
theorem isCompletelyUPositive {H₁ : Type u} {H₂ : Type v}
    [NormedAddCommGroup H₁] [InnerProductSpace ℂ H₁] [CompleteSpace H₁]
    [NormedAddCommGroup H₂] [InnerProductSpace ℂ H₂] [CompleteSpace H₂]
    {U₁ : unitary (H₁ →L[ℂ] H₁)} {U₂ : unitary (H₂ →L[ℂ] H₂)}
    {ψ : (H₁ →L[ℂ] H₁) →ₗ[ℂ] (H₂ →L[ℂ] H₂)}
    (D : UStinespringDilation.{u, v, w} U₁ U₂ ψ) :
    IsCompletelyUPositive U₁ U₂ ψ := by
  rw [isCompletelyUPositive_iff_isCompletelyPositive_uUntwist]
  have hcomp :
      uUntwist U₁ U₂ ψ = CStarAlgebra.compressionLinearMap D.rep.toNonUnitalStarAlgHom D.op := by
    ext V h
    simp only [uUntwist_apply, CStarAlgebra.compressionLinearMap_apply]
    rw [D.dilate_eq ((U₁ : H₁ →L[ℂ] H₁) * V)]
    have hmul :
        star (U₂ : H₂ →L[ℂ] H₂) *
          (((U₂ : H₂ →L[ℂ] H₂).comp
            (D.op.adjoint.comp (D.rep (U₁ : H₁ →L[ℂ] H₁)).adjoint)).comp
              ((D.rep ((U₁ : H₁ →L[ℂ] H₁) * V)).comp D.op)) =
          D.op.adjoint.comp ((D.rep V).comp D.op) := by
      have hU2 : (star (U₂ : H₂ →L[ℂ] H₂)).comp (U₂ : H₂ →L[ℂ] H₂) = 1 :=
        Unitary.coe_star_mul_self U₂
      have hU1 :
          (D.rep (U₁ : H₁ →L[ℂ] H₁)).adjoint.comp (D.rep (U₁ : H₁ →L[ℂ] H₁)) = 1 := by
        rw [← D.coe_fundUnitary, ← ContinuousLinearMap.star_eq_adjoint,
          ← ContinuousLinearMap.mul_def]
        exact Unitary.coe_star_mul_self D.fundUnitary
      rw [map_mul]
      change (star (U₂ : H₂ →L[ℂ] H₂)).comp
        (((U₂ : H₂ →L[ℂ] H₂).comp (D.op.adjoint.comp (D.rep (U₁ : H₁ →L[ℂ] H₁)).adjoint)).comp
          (((D.rep (U₁ : H₁ →L[ℂ] H₁)).comp (D.rep V)).comp D.op)) = _
      simp only [← ContinuousLinearMap.comp_assoc]
      rw [hU2, ContinuousLinearMap.one_def, ContinuousLinearMap.id_comp]
      simp only [ContinuousLinearMap.comp_assoc]
      rw [← ContinuousLinearMap.comp_assoc (D.rep (U₁ : H₁ →L[ℂ] H₁)).adjoint,
        hU1, ContinuousLinearMap.one_def, ContinuousLinearMap.id_comp]
    exact DFunLike.congr_fun hmul h
  rw [hcomp, isCompletelyPositive_iff]
  intro l M hM
  exact (CStarAlgebra.compressionCP D.rep.toNonUnitalStarAlgHom D.op).map_cstarMatrix_nonneg' l M hM

end UStinespringDilation

/-- **Theorem 2.2** (`\label{2.2}`, Stinespring-type representation for completely
$(U_1, U_2)$-positive maps): if $\psi : B(\mathcal{H}_1) \to B(\mathcal{H}_2)$ is completely
$(U_1, U_2)$-positive, then it admits a Stinespring $U$-dilation
$(\mathcal{H}, U, \pi, R)$ with $U = \pi(U_1)$ and $\psi(V) = R^{\#} \pi(V) R$
where $R^{\#} = U_2 R^* U^*$; moreover, if $\psi(U_1) = U_2$, then $R^* R = I_{\mathcal{H}_2}$. -/
def uStinespringDilation {H₁ : Type u} {H₂ : Type v}
    [NormedAddCommGroup H₁] [InnerProductSpace ℂ H₁] [CompleteSpace H₁]
    [NormedAddCommGroup H₂] [InnerProductSpace ℂ H₂] [CompleteSpace H₂]
    {U₁ : unitary (H₁ →L[ℂ] H₁)} {U₂ : unitary (H₂ →L[ℂ] H₂)}
    {ψ : (H₁ →L[ℂ] H₁) →ₗ[ℂ] (H₂ →L[ℂ] H₂)} (hψ : IsCompletelyUPositive U₁ U₂ ψ) :
    UStinespringDilation.{u, v, max u v} U₁ U₂ ψ :=
  let hφ := (isCompletelyUPositive_iff_isCompletelyPositive_uUntwist U₁ U₂ ψ).mp hψ
  let Φ : (H₁ →L[ℂ] H₁) →CP (H₂ →L[ℂ] H₂) := hφ.toCompletelyPositiveMap
  let D := Φ.stinespringDilation
  { Space := D.Space
    rep := D.rep
    op := D.op
    dilate_eq := fun V ↦ by
      have hcomp := D.compress_eq (star (U₁ : H₁ →L[ℂ] H₁) * V)
      have hΦ : Φ.toLinearMap (star (U₁ : H₁ →L[ℂ] H₁) * V) = star (U₂ : H₂ →L[ℂ] H₂) * ψ V := by
        change Φ (star (U₁ : H₁ →L[ℂ] H₁) * V) = star (U₂ : H₂ →L[ℂ] H₂) * ψ V
        rw [IsCompletelyPositive.toCompletelyPositiveMap_apply, uUntwist_apply,
          ← mul_assoc, Unitary.mul_star_self_of_mem U₁.2, one_mul]
      have hU2 : (U₂ : H₂ →L[ℂ] H₂) * (star (U₂ : H₂ →L[ℂ] H₂) * ψ V) = ψ V := by
        rw [← mul_assoc, Unitary.mul_star_self_of_mem U₂.2, one_mul]
      calc
        ψ V = (U₂ : H₂ →L[ℂ] H₂) * Φ.toLinearMap (star (U₁ : H₁ →L[ℂ] H₁) * V) := by
          rw [hΦ, hU2]
        _ = (U₂ : H₂ →L[ℂ] H₂) *
              (D.op.adjoint.comp ((D.rep (star (U₁ : H₁ →L[ℂ] H₁) * V)).comp D.op)) := by
          rw [hcomp]
        _ = ((U₂ : H₂ →L[ℂ] H₂).comp
              (D.op.adjoint.comp (D.rep (U₁ : H₁ →L[ℂ] H₁)).adjoint)).comp
              ((D.rep V).comp D.op) := by
          rw [map_mul, map_star, ContinuousLinearMap.star_eq_adjoint]
          simp only [ContinuousLinearMap.mul_def, ContinuousLinearMap.comp_assoc] }

/-- Existential form of **Theorem 2.2** (`\label{2.2}`). -/
theorem exists_uStinespringDilation {H₁ : Type u} {H₂ : Type v}
    [NormedAddCommGroup H₁] [InnerProductSpace ℂ H₁] [CompleteSpace H₁]
    [NormedAddCommGroup H₂] [InnerProductSpace ℂ H₂] [CompleteSpace H₂]
    {U₁ : unitary (H₁ →L[ℂ] H₁)} {U₂ : unitary (H₂ →L[ℂ] H₂)}
    {ψ : (H₁ →L[ℂ] H₁) →ₗ[ℂ] (H₂ →L[ℂ] H₂)} (hψ : IsCompletelyUPositive U₁ U₂ ψ) :
    Nonempty (UStinespringDilation.{u, v, max u v} U₁ U₂ ψ) :=
  ⟨uStinespringDilation hψ⟩

/-- Combined existential form of **Theorem 2.2** (`\label{2.2}`): any completely
$(U_1, U_2)$-positive map $\psi : B(\mathcal{H}_1) \to B(\mathcal{H}_2)$ admits a
Stinespring $U$-dilation `D` satisfying $\psi(V) = R^{\#} \pi(V) R$ for all $V$ and,
whenever $\psi(U_1) = U_2$, $R^* R = I_{\mathcal{H}_2}$. -/
theorem exists_stinespring_of_isCompletelyUPositive {H₁ : Type u} {H₂ : Type v}
    [NormedAddCommGroup H₁] [InnerProductSpace ℂ H₁] [CompleteSpace H₁]
    [NormedAddCommGroup H₂] [InnerProductSpace ℂ H₂] [CompleteSpace H₂]
    {U₁ : unitary (H₁ →L[ℂ] H₁)} {U₂ : unitary (H₂ →L[ℂ] H₂)}
    {ψ : (H₁ →L[ℂ] H₁) →ₗ[ℂ] (H₂ →L[ℂ] H₂)} (hψ : IsCompletelyUPositive U₁ U₂ ψ) :
    ∃ D : UStinespringDilation.{u, v, max u v} U₁ U₂ ψ,
      (∀ V, D.opUAdjoint.comp ((D.rep V).comp D.op) = ψ V) ∧
        (ψ (U₁ : H₁ →L[ℂ] H₁) = (U₂ : H₂ →L[ℂ] H₂) → D.op.adjoint.comp D.op = 1) :=
  ⟨uStinespringDilation hψ, (uStinespringDilation hψ).opUAdjoint_comp_rep_comp_op,
    (uStinespringDilation hψ).op_adjoint_comp_self_eq_one⟩

end UStinespringSection

section SectionTwo

variable {H H₁ H₂ : Type*}
  [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
  [NormedAddCommGroup H₁] [InnerProductSpace ℂ H₁] [CompleteSpace H₁]
  [NormedAddCommGroup H₂] [InnerProductSpace ℂ H₂] [CompleteSpace H₂]

/-- **Theorem 2.3** (lines 278–299): if $\phi : B(\mathcal{H}_1) \to B(\mathcal{H}_2)$ satisfies
$\phi(U_1^* V) = U_2^* \phi(V)$ and $\phi(U_1 V) = U_2 \phi(V)$ for all $V \in B(\mathcal{H}_1)$,
then $\phi$ is completely positive if and only if $\phi$ is completely $(U_1, U_2)$-positive. -/
theorem isCompletelyPositive_iff_isCompletelyUPositive_of_comm
    (U₁ : unitary (H₁ →L[ℂ] H₁)) (U₂ : unitary (H₂ →L[ℂ] H₂))
    (φ : (H₁ →L[ℂ] H₁) →ₗ[ℂ] (H₂ →L[ℂ] H₂))
    (hstar : ∀ V, φ (star (U₁ : H₁ →L[ℂ] H₁) * V) = star (U₂ : H₂ →L[ℂ] H₂) * φ V)
    (hunit : ∀ V, φ ((U₁ : H₁ →L[ℂ] H₁) * V) = (U₂ : H₂ →L[ℂ] H₂) * φ V) :
    IsCompletelyPositive φ ↔ IsCompletelyUPositive U₁ U₂ φ := by
  rw [isCompletelyPositive_iff, isCompletelyUPositive_iff]
  constructor
  · intro hφ l V hV
    have hmap : (star (diagUnitary U₁ l) * V).map φ = star (diagUnitary U₂ l) * V.map φ := by
      ext i j
      simp [CStarMatrix.map_apply, star_diagUnitary_mul_apply, hstar]
    rw [isUlPositive_iff, ← hmap]
    rw [isUlPositive_iff] at hV
    exact hφ l (star (diagUnitary U₁ l) * V) hV
  · intro hφ l V hV
    have hmap : (diagUnitary U₁ l * V).map φ = diagUnitary U₂ l * V.map φ := by
      ext i j
      simp [CStarMatrix.map_apply, diagUnitary_mul_apply, hunit]
    have hUV : IsUlPositive U₁ (diagUnitary U₁ l * V) :=
      (isUlPositive_diagUnitary_mul_iff U₁ V).mpr hV
    have hres := hφ l (diagUnitary U₁ l * V) hUV
    rw [isUlPositive_iff, hmap, ← mul_assoc, star_diagUnitary_mul_self, one_mul] at hres
    exact hres

/-- **Remark** following Theorem 2.3 (lines 301–302): single $S$-space specialization
$H_1 = H_2 = H$, $U_1 = U_2 = U$. -/
theorem isCompletelyPositive_iff_isUCP_of_comm
    (U : unitary (H →L[ℂ] H)) (φ : (H →L[ℂ] H) →ₗ[ℂ] (H →L[ℂ] H))
    (hstar : ∀ V, φ (star (U : H →L[ℂ] H) * V) = star (U : H →L[ℂ] H) * φ V)
    (hunit : ∀ V, φ ((U : H →L[ℂ] H) * V) = (U : H →L[ℂ] H) * φ V) :
    IsCompletelyPositive φ ↔ IsUCP U φ := by
  rw [isUCP_iff]
  exact isCompletelyPositive_iff_isCompletelyUPositive_of_comm U U φ hstar hunit

/-- **Proposition 2.6** (`\label{prop2}`, lines 316–333): a linear map
$\phi : B(\mathcal{H}_1) \to B(\mathcal{H}_2)$ is completely co-positive if and only if
$\psi(X) = U_2 \phi(U_1^* X)$ is completely $(U_1, U_2)$-co-positive. -/
theorem isCompletelyCoPositive_iff_isCompletelyCoUPositive_uTwist
    (U₁ : unitary (H₁ →L[ℂ] H₁)) (U₂ : unitary (H₂ →L[ℂ] H₂))
    (φ : (H₁ →L[ℂ] H₁) →ₗ[ℂ] (H₂ →L[ℂ] H₂)) :
    IsCompletelyCoPositive φ ↔ IsCompletelyCoUPositive U₁ U₂ (uTwist U₁ U₂ φ) := by
  rw [isCompletelyCoPositive_iff, isCompletelyCoUPositive_iff]
  constructor
  · intro hφ l
    rw [isLCoUPositive_iff]
    intro V hV
    rw [isUlPositive_iff, transpose_map_uTwist_eq, ← mul_assoc, star_diagUnitary_mul_self, one_mul]
    rw [isUlPositive_iff] at hV
    exact hφ l (star (diagUnitary U₁ l) * V) hV
  · intro hψ l V hV
    have hUV : IsUlPositive U₁ (diagUnitary U₁ l * V) :=
      (isUlPositive_diagUnitary_mul_iff U₁ V).mpr hV
    have hmap := (isLCoUPositive_iff _ _ _ _).mp (hψ l) (diagUnitary U₁ l * V) hUV
    rw [isUlPositive_iff, transpose_map_uTwist_eq, ← mul_assoc, star_diagUnitary_mul_self, one_mul,
      ← mul_assoc, star_diagUnitary_mul_self, one_mul] at hmap
    exact hmap

/-- Untwisted form of **Proposition 2.6**: $\psi$ is completely $(U_1, U_2)$-co-positive if and
only if $\phi(X) = U_2^* \psi(U_1 X)$ is completely co-positive. -/
theorem isCompletelyCoUPositive_iff_isCompletelyCoPositive_uUntwist
    (U₁ : unitary (H₁ →L[ℂ] H₁)) (U₂ : unitary (H₂ →L[ℂ] H₂))
    (ψ : (H₁ →L[ℂ] H₁) →ₗ[ℂ] (H₂ →L[ℂ] H₂)) :
    IsCompletelyCoUPositive U₁ U₂ ψ ↔ IsCompletelyCoPositive (uUntwist U₁ U₂ ψ) := by
  have h := isCompletelyCoPositive_iff_isCompletelyCoUPositive_uTwist U₁ U₂ (uUntwist U₁ U₂ ψ)
  rw [uTwist_uUntwist] at h
  exact h.symm

/-- Combining Propositions 2.1 and 2.6: $\phi$ is PPT (completely positive and completely
co-positive) if and only if $\psi(X) = U_2 \phi(U_1^* X)$ is $(U_1, U_2)$-PPT. -/
theorem isPPT_iff_isUPPT_uTwist
    (U₁ : unitary (H₁ →L[ℂ] H₁)) (U₂ : unitary (H₂ →L[ℂ] H₂))
    (φ : (H₁ →L[ℂ] H₁) →ₗ[ℂ] (H₂ →L[ℂ] H₂)) :
    (IsCompletelyPositive φ ∧ IsCompletelyCoPositive φ) ↔ IsUPPT U₁ U₂ (uTwist U₁ U₂ φ) := by
  rw [isUPPT_iff, isCompletelyPositive_iff_isCompletelyUPositive_uTwist,
    isCompletelyCoPositive_iff_isCompletelyCoUPositive_uTwist]

end SectionTwo

end Papers.arxiv_2404_18160
