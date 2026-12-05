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

public import Papers.arxiv_2404_01792.TwistRealization

import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Module
import Mathlib.Tactic.Ring

/-!
# Original Yang Hopf Structure and $\mathfrak{so}(3,3)$ Congruence

Formalization of Section 6 (lines 523–549) and the $\mathfrak{so}(3,3)$ congruence remark in
Section 2 (line 280) of Martinić-Bilać, Meljanac, and Mignemi, "Realizations and star-product of
doubly $\kappa$-deformed Yang models" (`arXiv:2404.01792v1`), under standard Lean axioms.

## Main declarations

- `aTilde_origYang`, `bTilde_origYang`, `rhoTilde_origYang`, `deformedMetric_origYang`,
  `lowerTriangularS_origYang`, `fullTransformT_origYang` (and real trigonometric variants):
  specialization of the deformed metric, parameters, and congruence matrices to the original Yang
  model ($A = B = 1, \phi = \theta = 0, a = b = 0$).
- `origYang_deltaK_ij`, `origYang_deltaK_Q`, `origYang_deltaK_Y`, `origYang_deltaK_W`,
  `origYang_deltaK_nonDisentangled_W`: repaired $4\mathrm{D}$ coproduct components for the
  original Yang model (lines 530–541) and non-disentanglement in
  `WeylAlgebra ℂ Pair6 ⊗[ℂ] WeylAlgebra ℂ Pair6`.
- `origYang_twistF_fourD`, `origYang_twist_bracket_deltaZero`,
  `origYang_deltaZero_sub_bracket_twistF_eq_deltaK`, `origYang_twist_dual_conj`: repaired
  $4\mathrm{D}$ twist exponent $F$ and twist conjugation identities at $g = \eta_6$ (lines
  544–548).
- `deformedMetric33`, `lowerTriangularS_mul_metricSig6_neg_mul_transpose`,
  `planeRot45_mul_metricSig6_neg_mul_transpose`, `fullTransformT_so33_congruence`,
  `so33_complexGen_witness`: $\mathfrak{so}(3,3)$ congruence construction (line 280).
- `origYang_deltaK_ij_eq530_paper_counterexample`,
  `origYang_deltaK_Q_eq533_paper_counterexample`,
  `origYang_deltaK_Y_eq536_paper_counterexample`,
  `origYang_twistF_eq545_548_paper_counterexample`: genuine-carrier counterexamples in
  `WeylAlgebra ℂ Pair6 ⊗[ℂ] WeylAlgebra ℂ Pair6` to the errata in lines 530–548.

## Source correspondence and errata

- Matches Section 6 (lines 523–549) and Section 2 (line 280) of
  `main.tex` (`arXiv:2404.01792v1`).
- In Section 6, setting $\phi = \theta = 0$ gives $\tilde{\rho} = 0$, killing the
  $\alpha\beta$ cross-terms kept in lines 531, 533, 536, and 546–548; lines 533 and 536 also
  inherit the sign flips on $K \otimes Q - Q \otimes K$, $K \otimes Y - Y \otimes K$, and
  $\beta^2(Q \otimes W - W \otimes Q)$, while lines 545–548 omit $\frac{i}{2}$ and misplace
  lowered indices $Q_i, Y_i$.
-/

public section

namespace Papers.arxiv_2404_01792

open Matrix
open scoped TensorProduct

attribute [local instance 100] LieRing.ofAssociativeRing

/-! ### 1. Original Yang specialization ($A = B = 1, r = 0, a = b = 0$) -/

section OrigYangSpecialization

/-- Undeformed specialization $\tilde{A} = 1$ at $A = 1, a = 0$ (line 525). -/
theorem aTilde_origYang (R : Type*) [Ring R] : aTilde (1 : R) 0 = 1 := by
  simp [aTilde_def, lorentzSq_def, lorentzDot_def]

/-- Undeformed specialization $\tilde{B} = 1$ at $B = 1, b = 0$ (line 525). -/
theorem bTilde_origYang (R : Type*) [Ring R] : bTilde (1 : R) 0 = 1 := by
  simp [bTilde_def, lorentzSq_def, lorentzDot_def]

/-- Undeformed specialization $\tilde{\rho} = 0$ at $A = B = 1, r = 0, a = b = 0$ (line 525). -/
theorem rhoTilde_origYang (R : Type*) [Ring R] : rhoTilde (1 : R) 1 0 0 0 = 0 := by
  simp [rhoTilde_def, lorentzDot_def]

/-- Real trigonometric specialization $\tilde{\rho} = 0$ at $\phi = \theta = 0, a = b = 0$. -/
theorem rhoTilde_origYang_real : rhoTilde (1 : ℝ) 1 (Real.sin (0 + 0)) 0 0 = 0 := by
  simpa using rhoTilde_origYang ℝ

/-- Specialization of the deformed metric `deformedMetric` to $\eta_6$ (line 525). -/
theorem deformedMetric_origYang (R : Type*) [Ring R] :
    deformedMetric (1 : R) 1 0 0 0 = eta6 R := by
  ext μ ν
  induction μ using fin6_cases_castAdd <;> induction ν using fin6_cases_castAdd <;> first
    | rw [deformedMetric_apply_castAdd, eta6_castAdd_castAdd]
    | simp [aTilde_origYang, bTilde_origYang, rhoTilde_origYang, castAdd_ne_four,
        castAdd_ne_five, (castAdd_ne_four _).symm, (castAdd_ne_five _).symm]

/-- Real trigonometric specialization of `deformedMetric` to $\eta_6$ at $\phi = \theta = 0$. -/
theorem deformedMetric_origYang_real :
    deformedMetric (1 : ℝ) 1 (Real.sin (0 + 0)) 0 0 = eta6 ℝ := by
  simpa using deformedMetric_origYang ℝ

/-- Specialization of the lower-triangular congruence matrix $S$ to $1$ (line 525). -/
theorem lowerTriangularS_origYang (R : Type*) [Ring R] :
    lowerTriangularS (1 : R) 0 1 0 0 = 1 := by
  ext μ ν
  induction μ using fin6_cases_castAdd <;> induction ν using fin6_cases_castAdd <;>
    simp [castAdd2_eq_iff, castAdd_ne_four, castAdd_ne_five, (castAdd_ne_four _).symm,
      (castAdd_ne_five _).symm, Matrix.one_apply]

/-- Real trigonometric specialization of `lowerTriangularS` to $1$ at $\phi = \theta = 0$. -/
theorem lowerTriangularS_origYang_real :
    lowerTriangularS (1 : ℝ) (1 * Real.sin (0 + 0)) (1 * Real.cos (0 + 0)) 0 0 = 1 := by
  simpa using lowerTriangularS_origYang ℝ

/-- Specialization of the full transformation matrix $T = S O$ to $1$ (line 525). -/
theorem fullTransformT_origYang (R : Type*) [Ring R] :
    fullTransformT (1 : R) 1 1 0 1 0 0 0 = 1 := by
  ext μ ν
  induction μ using fin6_cases_castAdd <;> induction ν using fin6_cases_castAdd <;>
    simp [castAdd2_eq_iff, castAdd_ne_four, castAdd_ne_five, (castAdd_ne_four _).symm,
      (castAdd_ne_five _).symm, Matrix.one_apply]

/-- Real trigonometric specialization of `fullTransformT` to $1$ at $\phi = \theta = 0$. -/
theorem fullTransformT_origYang_real :
    fullTransformT (1 : ℝ) 1 (Real.cos 0) (Real.sin 0) (Real.cos 0) (Real.sin 0) 0 0 = 1 := by
  simpa using fullTransformT_origYang ℝ

end OrigYangSpecialization

/-! ### 2. Original Yang repaired 4D coproduct components (lines 530–541) -/

section OrigYangCoproduct

/-- Repaired original Yang coproduct $\Delta K^{ij}$ (correcting line 531 by eliminating the
spurious $\alpha\beta(Q^i \otimes Y^j + Y^i \otimes Q^j)$ term since $\tilde{\rho} = 0$). -/
theorem origYang_deltaK_ij {R U : Type*} [CommRing R] [Invertible (2 : R)] [Ring U] [Algebra R U]
    (α αInv β βInv : R) (hα : α * αInv = 1) (hβ : β * βInv = 1)
    (K : Fin 6 → Fin 6 → U) (i j : Fin 4) :
    let K_ij := yangM K; let Q := heisQ βInv K; let Y := heisY αInv K
    let term : Fin 4 → Fin 4 → U ⊗[R] U := fun u v =>
      (∑ k : Fin 4, K_ij u k ⊗ₜ[R] lower4 (fun l => K_ij v l) k) +
        (β ^ 2) • (Q u ⊗ₜ[R] Q v) + (α ^ 2) • (Y u ⊗ₜ[R] Y v)
    yangM (deltaK (eta6 R) K) i j =
      deltaZero (R := R) (K_ij i j) - ⅟(2 : R) • (term i j - term j i) := by
  have h := deltaK_ij (1 : R) 1 0 0 0 α αInv β βInv hα hβ K i j
  rw [deformedMetric_origYang, aTilde_origYang, bTilde_origYang, rhoTilde_origYang] at h
  simpa [mul_zero, zero_smul, add_zero, mul_one] using h

/-- Repaired original Yang coproduct $\Delta Q^i$ (correcting lines 533–534: sign flip on
$K^{ik} \otimes Q_k - Q_k \otimes K^{ik}$ and removal of spurious
$\alpha\beta(Q^i \otimes W - W \otimes Q^i)$). -/
theorem origYang_deltaK_Q {R U : Type*} [CommRing R] [Invertible (2 : R)] [Ring U] [Algebra R U]
    (α αInv β βInv : R) (hα : α * αInv = 1) (hβ : β * βInv = 1)
    {K : Fin 6 → Fin 6 → U} (hK : ∀ μ ν : Fin 6, K μ ν = -K ν μ) (i : Fin 4) :
    let K_ij := yangM K; let Q := heisQ βInv K; let Q_ := lower4 Q
    let Y := heisY αInv K; let W := heisW αInv βInv K
    heisQ βInv (deltaK (eta6 R) K) i =
      deltaZero (R := R) (Q i) - ⅟(2 : R) •
        (-(∑ k : Fin 4, (K_ij i k ⊗ₜ[R] Q_ k - Q_ k ⊗ₜ[R] K_ij i k)) +
          (α ^ 2) • (Y i ⊗ₜ[R] W - W ⊗ₜ[R] Y i)) := by
  have h := deltaK_Q (1 : R) 1 0 0 0 α αInv β βInv hα hβ hK i
  rw [deformedMetric_origYang, bTilde_origYang, rhoTilde_origYang] at h
  simpa [mul_zero, zero_smul, add_zero, mul_one, smul_zero] using h

/-- Repaired original Yang coproduct $\Delta Y^i$ (correcting lines 536–537: sign flips on
$K^{ik} \otimes Y_k - Y_k \otimes K^{ik}$ and $\beta^2(Q^i \otimes W - W \otimes Q^i)$, and
removal of spurious $\alpha\beta(Y^i \otimes W - W \otimes Y^i)$). -/
theorem origYang_deltaK_Y {R U : Type*} [CommRing R] [Invertible (2 : R)] [Ring U] [Algebra R U]
    (α αInv β βInv : R) (hα : α * αInv = 1) (hβ : β * βInv = 1)
    {K : Fin 6 → Fin 6 → U} (hK : ∀ μ ν : Fin 6, K μ ν = -K ν μ) (i : Fin 4) :
    let K_ij := yangM K; let Q := heisQ βInv K; let Y := heisY αInv K
    let Y_ := lower4 Y; let W := heisW αInv βInv K
    heisY αInv (deltaK (eta6 R) K) i =
      deltaZero (R := R) (Y i) - ⅟(2 : R) •
        (-(∑ k : Fin 4, (K_ij i k ⊗ₜ[R] Y_ k - Y_ k ⊗ₜ[R] K_ij i k)) -
          (β ^ 2) • (Q i ⊗ₜ[R] W - W ⊗ₜ[R] Q i)) := by
  have h := deltaK_Y (1 : R) 1 0 0 0 α αInv β βInv hα hβ hK i
  rw [deformedMetric_origYang, aTilde_origYang, rhoTilde_origYang] at h
  simpa [mul_zero, zero_smul, sub_zero, add_zero, mul_one, smul_zero] using h

/-- Original Yang coproduct
$\Delta W = \Delta_0 W - \frac{1}{2}(Q^k \otimes Y_k - Y^k \otimes Q_k)$ (line 539). -/
theorem origYang_deltaK_W {R U : Type*} [CommRing R] [Invertible (2 : R)] [Ring U] [Algebra R U]
    (α αInv β βInv : R) (hα : α * αInv = 1) (hβ : β * βInv = 1)
    {K : Fin 6 → Fin 6 → U} (hK : ∀ μ ν : Fin 6, K μ ν = -K ν μ) :
    let Q := heisQ βInv K; let Q_ := lower4 Q
    let Y := heisY αInv K; let Y_ := lower4 Y; let W := heisW αInv βInv K
    heisW αInv βInv (deltaK (eta6 R) K) =
      deltaZero (R := R) W - ⅟(2 : R) • ∑ k : Fin 4, (Q k ⊗ₜ[R] Y_ k - Y k ⊗ₜ[R] Q_ k) := by
  have h := deltaK_W (1 : R) 1 0 0 0 α αInv β βInv hα hβ hK
  rw [deformedMetric_origYang] at h
  simpa [zero_smul, add_zero] using h

end OrigYangCoproduct

/-! ### 3. Original Yang repaired 4D twist exponent and conjugation (lines 544–548) -/

section OrigYangTwist

/-- Repaired $4\mathrm{D}$ component expansion of `twistF (eta6 R) i X K` for the original Yang
model (restoring $\frac{i}{2}$, $Q^j/Y_j/Q_j$ index positions, and removing spurious
$\tilde{\rho}$ cross-terms in lines 545–548). -/
theorem origYang_twistF_fourD {R A : Type*} [CommRing R] [Invertible (2 : R)] [Ring A]
    [Algebra R A] {i0 α αInv β βInv : R} {X K : Fin 6 → Fin 6 → A}
    (hXK : IsHeisenbergPair i0 X K) (hα : α * αInv = 1) (hβ : β * βInv = 1) (i : R) :
    let X4 := yangX β X; let P4 := yangP α X; let H4 := yangH α β X
    let Xij := yangM X; let Kij := yangM K; let Q := heisQ βInv K
    let Y := heisY αInv K; let W := heisW αInv βInv K
    twistF (eta6 R) i X K = (i * ⅟(2 : R)) • (
      (∑ j : Fin 4, ∑ k : Fin 4, Kij j k ⊗ₜ[R]
        ((∑ l : Fin 4, Xij j l * lower4 (fun m => Kij m l) k) +
          X4 j * lower4 Q k + P4 j * lower4 Y k)) +
      (∑ j : Fin 4, Q j ⊗ₜ[R]
        (-(β ^ 2) • ∑ l : Fin 4, Xij j l * Q l +
          ∑ l : Fin 4, X4 l * lower4 (fun m => Kij m l) j +
          (β ^ 2) • (P4 j * W) - H4 * lower4 Y j)) +
      (∑ j : Fin 4, Y j ⊗ₜ[R]
        (-(α ^ 2) • ∑ l : Fin 4, Xij j l * Y l +
          ∑ l : Fin 4, P4 l * lower4 (fun m => Kij m l) j -
          (α ^ 2) • (X4 j * W) + H4 * lower4 Q j)) +
      W ⊗ₜ[R] ((α ^ 2) • ∑ j : Fin 4, X4 j * Y j -
        (β ^ 2) • ∑ j : Fin 4, P4 j * Q j)) := by
  have h := twistF_fourD hXK hα hβ i (A0 := 1) (B0 := 1) (r := 0) (a := 0) (b := 0)
  rw [deformedMetric_origYang] at h
  rw [h]; congr 1
  simp only [twistFBlockK_apply, twistFBlockQ_apply, twistFBlockY_apply, twistFBlockW_apply,
    aTilde_origYang, bTilde_origYang, rhoTilde_origYang, Pi.zero_apply, mul_zero, zero_smul,
    sub_zero, zero_sub, add_zero, zero_add, mul_one, Finset.sum_const_zero, smul_zero]
  simp only [Algebra.mul_smul_comm, ← Finset.smul_sum, smul_smul, neg_mul, mul_neg,
    smul_neg, ← sq, neg_smul, sub_eq_add_neg]

/-- Specialization of $[F, \Delta_0 K^{\mu\nu}]$ to the undeformed metric $\eta_6$. -/
theorem origYang_twist_bracket_deltaZero {R A : Type*} [CommRing R] [Invertible (2 : R)] [Ring A]
    [Algebra R A] {i : R} (hi : i * i = -1) {X K : Fin 6 → Fin 6 → A}
    (hXK : IsHeisenbergPair i X K) (μ ν : Fin 6) :
    ⁅twistF (eta6 R) i X K, deltaZero (R := R) (K μ ν)⁆ = ⅟(2 : R) • ∑ α : Fin 6,
      (K μ α ⊗ₜ[R] lowerSecondIndex (eta6 R) K ν α -
       K ν α ⊗ₜ[R] lowerSecondIndex (eta6 R) K μ α) :=
  twistF_bracket_deltaZero hi hXK (eta6_transpose R) μ ν

/-- Specialization of $\Delta_0 K^{\mu\nu} - [F, \Delta_0 K^{\mu\nu}] = \Delta K^{\mu\nu}$ to
the undeformed metric $\eta_6$. -/
theorem origYang_deltaZero_sub_bracket_twistF_eq_deltaK {R A : Type*} [CommRing R]
    [Invertible (2 : R)] [Ring A] [Algebra R A] {i : R} (hi : i * i = -1)
    {X K : Fin 6 → Fin 6 → A} (hXK : IsHeisenbergPair i X K) (μ ν : Fin 6) :
    deltaZero (R := R) (K μ ν) - ⁅twistF (eta6 R) i X K, deltaZero (R := R) (K μ ν)⁆ =
      deltaK (eta6 R) K μ ν :=
  deltaZero_sub_bracket_twistF_eq_deltaK hi hXK (eta6_transpose R) μ ν

section
attribute [local instance 100] invertibleTwoDual

/-- Exact dual-number twist conjugation $\exp(-\varepsilon F) \Delta_0(K^{\mu\nu})
\exp(\varepsilon F) = \Delta_\varepsilon K^{\mu\nu}$ at $g = \eta_6$. -/
theorem origYang_twist_dual_conj {R A_D : Type*} [CommRing R] [Invertible (2 : R)]
    [Ring A_D] [Algebra (DualNumber R) A_D] [Algebra ℚ A_D] {i : R} (hi : i * i = -1)
    {X_D K_D : Fin 6 → Fin 6 → A_D}
    (hXK : IsHeisenbergPair (algebraMap R (DualNumber R) i) X_D K_D) (μ ν : Fin 6) :
    let Fε := twistFParam (eta6 (DualNumber R)) (algebraMap R (DualNumber R) i)
      (DualNumber.eps : DualNumber R) X_D K_D
    IsNilpotent.exp (-Fε) * deltaZero (R := DualNumber R) (K_D μ ν) * IsNilpotent.exp Fε =
      deltaKParam (eta6 (DualNumber R)) (DualNumber.eps : DualNumber R) K_D μ ν := by
  intro Fε
  have heta : (eta6 R).map (algebraMap R (DualNumber R)) = eta6 (DualNumber R) := by
    refine Matrix.ext fun a b => ?_
    fin_cases a <;> fin_cases b <;> simp
  have h := twist_dual_deltaZero_conj hi (eta6_transpose R) hXK μ ν
  dsimp only [Fε]; rw [← heta]; exact h
end

end OrigYangTwist

/-! ### 4. Section 2 $\mathfrak{so}(3,3)$ congruence (line 280 completeness) -/

section So33Congruence

/-- Deformed $\mathfrak{so}(3,3)$ metric with $(4,4)$-entry $-A^2 + a^2$,
$(4,5)$-entry $-A B r + a \cdot b$, and $(5,5)$-entry $-B^2 + b^2$ (line 280). -/
def deformedMetric33 {R : Type*} [Ring R] (A B r : R) (a b : Fin 4 → R) :
    Matrix (Fin 6) (Fin 6) R :=
  Matrix.of fun μ ν =>
    if hμ : μ.1 < 4 then
      if hν : ν.1 < 4 then eta4 R ⟨μ.1, hμ⟩ ⟨ν.1, hν⟩
      else if ν = 4 then a ⟨μ.1, hμ⟩ else b ⟨μ.1, hμ⟩
    else if μ = 4 then
      if hν : ν.1 < 4 then a ⟨ν.1, hν⟩
      else if ν = 4 then -A ^ 2 + lorentzSq a else -(A * B * r) + lorentzDot a b
    else
      if hν : ν.1 < 4 then b ⟨ν.1, hν⟩
      else if ν = 4 then -(A * B * r) + lorentzDot a b else -B ^ 2 + lorentzSq b

theorem deformedMetric33_def {R : Type*} [Ring R] (A B r : R) (a b : Fin 4 → R) :
    deformedMetric33 A B r a b = Matrix.of fun μ ν =>
      if hμ : μ.1 < 4 then
        if hν : ν.1 < 4 then eta4 R ⟨μ.1, hμ⟩ ⟨ν.1, hν⟩
        else if ν = 4 then a ⟨μ.1, hμ⟩ else b ⟨μ.1, hμ⟩
      else if μ = 4 then
        if hν : ν.1 < 4 then a ⟨ν.1, hν⟩
        else if ν = 4 then -A ^ 2 + lorentzSq a else -(A * B * r) + lorentzDot a b
      else
        if hν : ν.1 < 4 then b ⟨ν.1, hν⟩
        else if ν = 4 then -(A * B * r) + lorentzDot a b else -B ^ 2 + lorentzSq b := by
  rw [deformedMetric33]

@[simp] theorem deformedMetric33_apply_castAdd {R : Type*} [Ring R] (A B r : R)
    (a b : Fin 4 → R) (i j : Fin 4) :
    deformedMetric33 A B r a b (i.castAdd 2) (j.castAdd 2) = eta4 R i j := by
  rw [deformedMetric33_def]; simp [i.isLt, j.isLt, -eta4_apply]

@[simp] theorem deformedMetric33_apply_castAdd_four {R : Type*} [Ring R] (A B r : R)
    (a b : Fin 4 → R) (i : Fin 4) : deformedMetric33 A B r a b (i.castAdd 2) 4 = a i := by
  rw [deformedMetric33_def]; simp [i.isLt]

@[simp] theorem deformedMetric33_apply_castAdd_five {R : Type*} [Ring R] (A B r : R)
    (a b : Fin 4 → R) (i : Fin 4) : deformedMetric33 A B r a b (i.castAdd 2) 5 = b i := by
  rw [deformedMetric33_def]; simp [i.isLt]

@[simp] theorem deformedMetric33_apply_four_castAdd {R : Type*} [Ring R] (A B r : R)
    (a b : Fin 4 → R) (j : Fin 4) : deformedMetric33 A B r a b 4 (j.castAdd 2) = a j := by
  rw [deformedMetric33_def]; simp [j.isLt]

@[simp] theorem deformedMetric33_apply_five_castAdd {R : Type*} [Ring R] (A B r : R)
    (a b : Fin 4 → R) (j : Fin 4) : deformedMetric33 A B r a b 5 (j.castAdd 2) = b j := by
  rw [deformedMetric33_def]; simp [j.isLt]

@[simp] theorem deformedMetric33_apply_four_four {R : Type*} [Ring R] (A B r : R)
    (a b : Fin 4 → R) : deformedMetric33 A B r a b 4 4 = -A ^ 2 + lorentzSq a := by
  rw [deformedMetric33_def]; simp

@[simp] theorem deformedMetric33_apply_four_five {R : Type*} [Ring R] (A B r : R)
    (a b : Fin 4 → R) : deformedMetric33 A B r a b 4 5 = -(A * B * r) + lorentzDot a b := by
  rw [deformedMetric33_def]; simp

@[simp] theorem deformedMetric33_apply_five_four {R : Type*} [Ring R] (A B r : R)
    (a b : Fin 4 → R) : deformedMetric33 A B r a b 5 4 = -(A * B * r) + lorentzDot a b := by
  rw [deformedMetric33_def]; simp

@[simp] theorem deformedMetric33_apply_five_five {R : Type*} [Ring R] (A B r : R)
    (a b : Fin 4 → R) : deformedMetric33 A B r a b 5 5 = -B ^ 2 + lorentzSq b := by
  rw [deformedMetric33_def]; simp

@[simp] theorem deformedMetric33_transpose {R : Type*} [Ring R] (A B r : R) (a b : Fin 4 → R) :
    (deformedMetric33 A B r a b)ᵀ = deformedMetric33 A B r a b := by
  ext μ ν; induction μ using fin6_cases_castAdd <;> induction ν using fin6_cases_castAdd
  · simp only [transpose_apply, deformedMetric33_apply_castAdd]
    exact congrFun (congrFun (eta4_transpose R) _) _
  all_goals simp

private theorem sum_raise4_eta4' {R : Type*} [CommRing R] (a : Fin 4 → R) (j : Fin 4) :
    ∑ k : Fin 4, raise4 a k * eta4 R k j = a j := by fin_cases j <;> simp

private theorem sum_eta4_raise4' {R : Type*} [CommRing R] (i : Fin 4) (a : Fin 4 → R) :
    ∑ k : Fin 4, eta4 R i k * raise4 a k = a i := by fin_cases i <;> simp [Fin.sum_univ_four]

private theorem sum_dot_raise4' {R : Type*} [CommRing R] (a b : Fin 4 → R) :
    ∑ k : Fin 4, a k * raise4 b k = lorentzDot a b := by
  simp [lorentzDot_def, Fin.sum_univ_four]

private theorem cong_sig33_entry {R : Type*} [CommRing R]
    (S : Matrix (Fin 6) (Fin 6) R) (μ ν : Fin 6) :
    (S * metricSig6 R (-1) (-1) * Sᵀ) μ ν =
      (∑ k : Fin 4, (∑ l : Fin 4, S μ (l.castAdd 2) * eta4 R l k) * S ν (k.castAdd 2)) -
        S μ 4 * S ν 4 - S μ 5 * S ν 5 := by
  have hcc : ∀ l k : Fin 4,
      metricSig6 R (-1) (-1) (l.castAdd 2) (k.castAdd 2) = eta4 R l k := fun l k => by
    fin_cases l <;> fin_cases k <;> simp
  have hc4 : ∀ l : Fin 4, metricSig6 R (-1) (-1) (l.castAdd 2) 4 = 0 := fun l => by
    simp [castAdd_ne_four l]
  have hc5 : ∀ l : Fin 4, metricSig6 R (-1) (-1) (l.castAdd 2) 5 = 0 := fun l => by
    simp [castAdd_ne_five l]
  have h4c : ∀ k : Fin 4, metricSig6 R (-1) (-1) 4 (k.castAdd 2) = 0 := fun k => by
    simp [(castAdd_ne_four k).symm]
  have h5c : ∀ k : Fin 4, metricSig6 R (-1) (-1) 5 (k.castAdd 2) = 0 := fun k => by
    simp [(castAdd_ne_five k).symm]
  have h44 : metricSig6 R (-1) (-1) 4 4 = -1 := by simp
  have h45 : metricSig6 R (-1) (-1) 4 5 = 0 := by simp
  have h54 : metricSig6 R (-1) (-1) 5 4 = 0 := by simp
  have h55 : metricSig6 R (-1) (-1) 5 5 = -1 := by simp
  simp only [Matrix.mul_apply, Matrix.transpose_apply, sum_fin6_split, hcc, hc4, hc5, h4c, h5c,
    h44, h45, h54, h55, mul_zero, add_zero]
  ring

/-- Algebraic $\mathfrak{so}(3,3)$ congruence $S \eta_{3,3} S^{\mathsf{T}} = g_{3,3}$ when
$s^2 + c^2 = 1$ (line 280). -/
theorem lowerTriangularS_mul_metricSig6_neg_mul_transpose {R : Type*} [CommRing R]
    {A B s c : R} (a b : Fin 4 → R) (hs : s ^ 2 + c ^ 2 = 1) :
    lowerTriangularS A (B * s) (B * c) a b * metricSig6 R (-1) (-1) *
      (lowerTriangularS A (B * s) (B * c) a b)ᵀ = deformedMetric33 A B s a b := by
  ext μ ν
  rw [cong_sig33_entry]
  induction μ using fin6_cases_castAdd <;> induction ν using fin6_cases_castAdd
  · simp [-eta4_apply]
  · simp [sum_eta4_raise4', -eta4_apply, -raise4_apply]
  · simp [sum_eta4_raise4', -eta4_apply, -raise4_apply]
  · simp [sum_raise4_eta4', -eta4_apply, -raise4_apply]
  · simp [sum_raise4_eta4', sum_dot_raise4', lorentzSq_def, -eta4_apply, -raise4_apply]; ring
  · simp [sum_raise4_eta4', sum_dot_raise4', -eta4_apply, -raise4_apply]; ring
  · simp [sum_raise4_eta4', -eta4_apply, -raise4_apply]
  · simp [sum_raise4_eta4', sum_dot_raise4', lorentzDot_comm a b, -eta4_apply, -raise4_apply]
    ring
  · simp only [lowerTriangularS_apply_five_castAdd, lowerTriangularS_apply_five_four,
      lowerTriangularS_apply_five_five, deformedMetric33_apply_five_five, sum_raise4_eta4',
      sum_dot_raise4', lorentzSq_def]
    calc lorentzDot b b - B * s * (B * s) - B * c * (B * c)
        = -(B ^ 2 * (s ^ 2 + c ^ 2)) + lorentzDot b b := by ring
      _ = -B ^ 2 + lorentzDot b b := by rw [hs, mul_one]

/-- The $(4,5)$-plane rotation `planeRot45 cφ sφ` preserves `metricSig6 R (-1) (-1)`
($\mathfrak{so}(3,3)$) whenever $c_\varphi^2 + s_\varphi^2 = 1$ (line 280). -/
theorem planeRot45_mul_metricSig6_neg_mul_transpose {R : Type*} [CommRing R] {cφ sφ : R}
    (hφ : cφ ^ 2 + sφ ^ 2 = 1) :
    planeRot45 cφ sφ * metricSig6 R (-1) (-1) * (planeRot45 cφ sφ)ᵀ =
      metricSig6 R (-1) (-1) := by
  ext μ ν
  rw [cong_sig33_entry]
  induction μ using fin6_cases_castAdd <;> induction ν using fin6_cases_castAdd
  · rename_i i j
    simp only [planeRot45_apply_castAdd, planeRot45_apply_castAdd_four,
      planeRot45_apply_castAdd_five, mul_zero, sub_zero, Fin.sum_univ_four]
    fin_cases i <;> fin_cases j <;> simp
  · simp [castAdd_ne_four]
  · simp [castAdd_ne_five]
  · simp [(castAdd_ne_four _).symm]
  · simp only [planeRot45_apply_four_castAdd, zero_mul, Finset.sum_const_zero,
      planeRot45_apply_four_four, planeRot45_apply_four_five, metricSig6_apply, Fin.reduceEq,
      ↓reduceIte, Fin.isValue]
    calc 0 - cφ * cφ - sφ * sφ = -(cφ ^ 2 + sφ ^ 2) := by ring
      _ = -1 := by rw [hφ]
  · simp; ring
  · simp [(castAdd_ne_five _).symm]
  · simp; ring
  · simp only [planeRot45_apply_five_castAdd, zero_mul, Finset.sum_const_zero,
      planeRot45_apply_five_four, planeRot45_apply_five_five, metricSig6_apply, Fin.reduceEq,
      ↓reduceIte, Fin.isValue]
    calc 0 - -sφ * -sφ - cφ * cφ = -(cφ ^ 2 + sφ ^ 2) := by ring
      _ = -1 := by rw [hφ]

/-- Full congruence $T \eta_{3,3} T^{\mathsf{T}} = g_{3,3}$ for `fullTransformT` in the
$\mathfrak{so}(3,3)$ signature (line 280). -/
theorem fullTransformT_so33_congruence {R : Type*} [CommRing R] {A B cφ sφ cθ sθ : R}
    (a b : Fin 4 → R) (hφ : cφ ^ 2 + sφ ^ 2 = 1) (hθ : cθ ^ 2 + sθ ^ 2 = 1) :
    fullTransformT A B cφ sφ cθ sθ a b * metricSig6 R (-1) (-1) *
      (fullTransformT A B cφ sφ cθ sθ a b)ᵀ =
      deformedMetric33 A B (sφ * cθ + cφ * sθ) a b := by
  have hsc : (sφ * cθ + cφ * sθ) ^ 2 + (cφ * cθ - sφ * sθ) ^ 2 = 1 := by
    calc (sφ * cθ + cφ * sθ) ^ 2 + (cφ * cθ - sφ * sθ) ^ 2
        = (cφ ^ 2 + sφ ^ 2) * (cθ ^ 2 + sθ ^ 2) := by ring
      _ = 1 := by rw [hφ, hθ, mul_one]
  rw [← lowerTriangularS_mul_planeRot45 A B cφ sφ cθ sθ a b hφ, Matrix.transpose_mul]
  calc (lowerTriangularS A (B * (sφ * cθ + cφ * sθ)) (B * (cφ * cθ - sφ * sθ)) a b *
        planeRot45 cφ sφ) * metricSig6 R (-1) (-1) *
        ((planeRot45 cφ sφ)ᵀ *
          (lowerTriangularS A (B * (sφ * cθ + cφ * sθ)) (B * (cφ * cθ - sφ * sθ)) a b)ᵀ)
      = lowerTriangularS A (B * (sφ * cθ + cφ * sθ)) (B * (cφ * cθ - sφ * sθ)) a b *
          (planeRot45 cφ sφ * metricSig6 R (-1) (-1) * (planeRot45 cφ sφ)ᵀ) *
          (lowerTriangularS A (B * (sφ * cθ + cφ * sθ)) (B * (cφ * cθ - sφ * sθ)) a b)ᵀ := by
        simp only [Matrix.mul_assoc]
    _ = deformedMetric33 A B (sφ * cθ + cφ * sθ) a b := by
        rw [planeRot45_mul_metricSig6_neg_mul_transpose hφ]
        exact lowerTriangularS_mul_metricSig6_neg_mul_transpose a b hsc

/-- Non-vacuous complex $\mathfrak{so}(3,3)$ witness on `metricSig6 ℂ (-1) (-1)` with
$c_\varphi = 3/5, s_\varphi = 4/5, c_\theta = 5/13, s_\theta = 12/13, a \ne 0, b \ne 0$. -/
theorem so33_complexGen_witness :
    let a : Fin 4 → ℂ := ![1, 0, 0, 0]
    let b : Fin 4 → ℂ := ![0, 1, 0, 0]
    let Mhat := complexGen Complex.I (metricSig6 ℂ (-1) (-1))
    IsSo15gGenerators Complex.I (deformedMetric33 (2 : ℂ) 3 (56 / 65) a b)
      (congruentGen (fullTransformT (2 : ℂ) 3 (3 / 5) (4 / 5) (5 / 13) (12 / 13) a b) Mhat) ∧
    IsSo15gGenerators Complex.I (deformedMetric33 (2 : ℂ) 3 (4 / 5) a b)
      (congruentGen (lowerTriangularS (2 : ℂ) (3 * (4 / 5)) (3 * (3 / 5)) a b) Mhat) := by
  have hMhat := complexGen_isSo15gGenerators Complex.I_mul_I (metricSig6_transpose ℂ (-1) (-1))
  have hT := hMhat.congruence _ (fullTransformT_so33_congruence (A := (2 : ℂ)) (B := 3)
    (![1, 0, 0, 0] : Fin 4 → ℂ) ![0, 1, 0, 0]
    (by norm_num : (3 / 5 : ℂ) ^ 2 + (4 / 5 : ℂ) ^ 2 = 1)
    (by norm_num : (5 / 13 : ℂ) ^ 2 + (12 / 13 : ℂ) ^ 2 = 1))
  rw [show (4 / 5 : ℂ) * (5 / 13) + (3 / 5) * (12 / 13) = 56 / 65 by norm_num] at hT
  have hS := hMhat.congruence _ (lowerTriangularS_mul_metricSig6_neg_mul_transpose
    (A := (2 : ℂ)) (B := 3) (![1, 0, 0, 0] : Fin 4 → ℂ) ![0, 1, 0, 0]
    (by norm_num : (4 / 5 : ℂ) ^ 2 + (3 / 5 : ℂ) ^ 2 = 1))
  exact ⟨hT, hS⟩

end So33Congruence

/-! ### 5. Non-disentanglement and genuine-carrier counterexamples (lines 530–548) -/

section Counterexamples

private noncomputable def weylEv (p : Pair6) : WeylAlgebra ℂ Pair6 →ₗ[ℂ] ℂ where
  toFun T := MvPolynomial.constantCoeff
    ((WeylAlgebra.toPolynomialEndAlgHom ℂ Pair6 T) (MvPolynomial.X p))
  map_add' x y := by simp
  map_smul' c x := by simp

private noncomputable def weylCoeff1 (q r : Pair6) : WeylAlgebra ℂ Pair6 →ₗ[ℂ] ℂ where
  toFun T := ((WeylAlgebra.toPolynomialEndAlgHom ℂ Pair6 T) (MvPolynomial.X r)).coeff
    (Finsupp.single q 1)
  map_add' x y := by simp
  map_smul' c x := by simp

private noncomputable def weylTensorEv2 (p₁ p₂ : Pair6) :
    WeylAlgebra ℂ Pair6 ⊗[ℂ] WeylAlgebra ℂ Pair6 →ₗ[ℂ] ℂ :=
  (LinearMap.mul' ℂ ℂ).comp (TensorProduct.map (weylEv p₁) (weylEv p₂))

private noncomputable def weylTensorEvX (p q r : Pair6) :
    WeylAlgebra ℂ Pair6 ⊗[ℂ] WeylAlgebra ℂ Pair6 →ₗ[ℂ] ℂ :=
  (LinearMap.mul' ℂ ℂ).comp (TensorProduct.map (weylEv p) (weylCoeff1 q r))

private theorem weylTensorEv2_tmul (p₁ p₂ : Pair6) (a b : WeylAlgebra ℂ Pair6) :
    weylTensorEv2 p₁ p₂ (a ⊗ₜ[ℂ] b) = weylEv p₁ a * weylEv p₂ b := by simp [weylTensorEv2]

private theorem weylTensorEvX_tmul (p q r : Pair6) (a b : WeylAlgebra ℂ Pair6) :
    weylTensorEvX p q r (a ⊗ₜ[ℂ] b) = weylEv p a * weylCoeff1 q r b := by simp [weylTensorEvX]

private theorem pair6_swap_ne {a b : Fin 6} (p : Pair6) (h : a < b) : (b, a) ≠ p.1 :=
  fun e => lt_asymm h (by have := p.2; rw [← e] at this; exact this)

private theorem pair6_diag_ne {a : Fin 6} (p : Pair6) : (a, a) ≠ p.1 :=
  fun e => lt_irrefl a (by have := p.2; rw [← e] at this; exact this)

private theorem lin_weylHeisK (L : WeylAlgebra ℂ Pair6 →ₗ[ℂ] ℂ) (r : Pair6) (c : ℂ)
    (hL : ∀ d : Pair6, L (WeylAlgebra.D ℂ d) = if d = r then c else 0) (ρ σ : Fin 6) :
    L (weylHeisK ℂ Complex.I ρ σ) =
      c * (if (ρ, σ) = r.1 then -Complex.I else if (σ, ρ) = r.1 then Complex.I else 0) := by
  have hlt {a b : Fin 6} (hab : a < b) : L (weylHeisK ℂ Complex.I a b) =
      c * (if (a, b) = r.1 then -Complex.I else if (b, a) = r.1 then Complex.I else 0) := by
    rw [weylHeisK_apply_lt ℂ Complex.I hab, map_smul, hL, smul_eq_mul]
    simp only [pair6_swap_ne r hab, ↓reduceIte]
    by_cases hp : ⟨(a, b), hab⟩ = r
    · subst hp; simp [mul_comm]
    · simp [hp, show (a, b) ≠ r.1 from fun h1 => hp (Subtype.ext h1)]
  rcases lt_trichotomy ρ σ with h | rfl | h
  · exact hlt h
  · simp [pair6_diag_ne r]
  · rw [(weylHeis_isHeisenbergPair (R := ℂ) Complex.I).k_antisymm ρ σ, map_neg, hlt h]
    simp only [pair6_swap_ne r h, ↓reduceIte]; split_ifs <;> ring

private theorem weylEv_one (p : Pair6) : weylEv p 1 = 0 := by simp [weylEv]

private theorem weylEv_weylHeisK (p : Pair6) (μ ν : Fin 6) :
    weylEv p (weylHeisK ℂ Complex.I μ ν) =
      if (μ, ν) = p.1 then -Complex.I else if (ν, μ) = p.1 then Complex.I else 0 := by
  simpa using lin_weylHeisK (weylEv p) p 1 (fun d => by
    simp only [weylEv, LinearMap.coe_mk, AddHom.coe_mk, WeylAlgebra.toPolynomialEndAlgHom_D,
      MvPolynomial.weylPderiv_apply, MvPolynomial.pderiv_X, Pi.single_apply]
    exact if h : p = d then by subst h; simp else by simp [h, Ne.symm h]) μ ν

private theorem weylEv_lower4 (p : Pair6) (v : Fin 4 → WeylAlgebra ℂ Pair6) (k : Fin 4) :
    weylEv p (lower4 v k) = if k = 0 then (-1 : ℂ) * weylEv p (v 0) else weylEv p (v k) := by
  fin_cases k <;> simp

private theorem weylCoeff1_weylHeisX_mul_D (q r : Pair6) (μ ν : Fin 6) (d : Pair6) :
    weylCoeff1 q r (weylHeisX ℂ μ ν * WeylAlgebra.D ℂ d) = if d = r then
      (if (μ, ν) = q.1 then (1 : ℂ) else if (ν, μ) = q.1 then -1 else 0) else 0 := by
  have hlt {a b : Fin 6} (h : a < b) : weylCoeff1 q r (weylHeisX ℂ a b * WeylAlgebra.D ℂ d) =
      if d = r then (if (a, b) = q.1 then 1 else 0) else 0 := by
    rw [weylHeisX_apply_lt ℂ h]
    simp only [weylCoeff1, LinearMap.coe_mk, AddHom.coe_mk, map_mul, mul_apply_eq_comp,
      WeylAlgebra.toPolynomialEndAlgHom_D, WeylAlgebra.toPolynomialEndAlgHom_X,
      MvPolynomial.weylPderiv_apply, MvPolynomial.weylMulX_apply, MvPolynomial.pderiv_X,
      Pi.single_apply]
    by_cases hdr : d = r
    · subst hdr; simp only [↓reduceIte, mul_one, MvPolynomial.coeff_X]
      by_cases hp : (⟨(a, b), h⟩ : Pair6) = q
      · subst hp; simp
      · have h1 : (a, b) ≠ q.1 := fun e => hp (Subtype.ext e)
        simp [h1, (Finsupp.single_left_injective one_ne_zero).ne hp]
    · simp [Ne.symm hdr, hdr]
  rcases lt_trichotomy μ ν with h | rfl | h
  · simp only [hlt h, pair6_swap_ne q h, ↓reduceIte]
  · simp [pair6_diag_ne q]
  · rw [(weylHeis_isHeisenbergPair (R := ℂ) Complex.I).x_antisymm μ ν, neg_mul, map_neg, hlt h]
    simp only [pair6_swap_ne q h, ↓reduceIte]; split_ifs <;> simp

private theorem weylCoeff1_weylHeisX_mul_weylHeisK (q r : Pair6) (μ ν ρ σ : Fin 6) :
    weylCoeff1 q r (weylHeisX ℂ μ ν * weylHeisK ℂ Complex.I ρ σ) =
      (if (μ, ν) = q.1 then (1 : ℂ) else if (ν, μ) = q.1 then -1 else 0) *
      (if (ρ, σ) = r.1 then -Complex.I else if (σ, ρ) = r.1 then Complex.I else 0) :=
  lin_weylHeisK ((weylCoeff1 q r).comp (LinearMap.mulLeft ℂ (weylHeisX ℂ μ ν))) r _
    (fun d => weylCoeff1_weylHeisX_mul_D q r μ ν d) ρ σ

/-- Non-disentanglement of momentum components in `WeylAlgebra ℂ Pair6 ⊗[ℂ] WeylAlgebra ℂ Pair6`
for the original Yang coproduct (line 541): $\Delta W \ne \Delta_0 W$ with non-vanishing
cross-component coupling $Q^1 \otimes Y_1 - Y^1 \otimes Q_1 \ne 0$, and
$\Delta Q^i \ne \Delta_0 Q^i$, $\Delta Y^i \ne \Delta_0 Y^i$ for all $i$. -/
theorem origYang_deltaK_nonDisentangled_W :
    let K := weylHeisK ℂ Complex.I
    let Q := heisQ (1 : ℂ) K; let Y := heisY (1 : ℂ) K; let W := heisW (1 : ℂ) 1 K
    IsHeisenbergPair Complex.I (weylHeisX ℂ) K ∧
      heisW (1 : ℂ) 1 (deltaK (eta6 ℂ) K) ≠ deltaZero (R := ℂ) W ∧
      Q 1 ⊗ₜ[ℂ] lower4 Y 1 - Y 1 ⊗ₜ[ℂ] lower4 Q 1 ≠ 0 ∧
      (∀ i : Fin 4, heisQ (1 : ℂ) (deltaK (eta6 ℂ) K) i ≠ deltaZero (R := ℂ) (Q i)) ∧
      (∀ i : Fin 4, heisY (1 : ℂ) (deltaK (eta6 ℂ) K) i ≠ deltaZero (R := ℂ) (Y i)) := by
  have hk := weylHeis_isHeisenbergPair (R := ℂ) Complex.I
  refine ⟨hk, fun hW => ?_, fun hC => ?_, fun i hQ => ?_, fun i hY => ?_⟩
  · rw [origYang_deltaK_W 1 1 1 1 (by norm_num) (by norm_num) hk.k_antisymm] at hW
    have hev := congrArg (weylTensorEv2 ⟨(1, 4), by decide⟩ ⟨(1, 5), by decide⟩) hW
    simp only [map_sub, map_smul, weylTensorEv2_tmul, deltaZero_apply, map_add, weylEv_lower4,
      heisQ_apply, heisY_apply, heisW_apply, Fin.sum_univ_four, invOf_eq_inv, weylEv_weylHeisK,
      weylEv_one] at hev
    norm_num at hev
  · have hev := congrArg (weylTensorEv2 ⟨(1, 4), by decide⟩ ⟨(1, 5), by decide⟩) hC
    simp only [map_sub, map_zero, weylTensorEv2_tmul, weylEv_lower4, heisQ_apply, heisY_apply,
      map_smul, weylEv_weylHeisK] at hev
    norm_num at hev
  · rw [origYang_deltaK_Q 1 1 1 1 (by norm_num) (by norm_num) hk.k_antisymm i] at hQ
    have hev := congrArg (weylTensorEv2 ⟨(i.castAdd 2, 5), by fin_cases i <;> decide⟩
      ⟨(4, 5), by decide⟩) hQ
    simp only [map_sub, map_add, map_smul, map_neg, weylTensorEv2_tmul, deltaZero_apply,
      weylEv_lower4, heisQ_apply, heisY_apply, heisW_apply, yangM_def, Fin.sum_univ_four,
      invOf_eq_inv, weylEv_weylHeisK, weylEv_one] at hev
    fin_cases i <;> simp at hev
  · rw [origYang_deltaK_Y 1 1 1 1 (by norm_num) (by norm_num) hk.k_antisymm i] at hY
    have hev := congrArg (weylTensorEv2 ⟨(i.castAdd 2, 4), by fin_cases i <;> decide⟩
      ⟨(4, 5), by decide⟩) hY
    simp only [map_sub, map_add, map_smul, map_neg, weylTensorEv2_tmul, deltaZero_apply,
      weylEv_lower4, heisQ_apply, heisY_apply, heisW_apply, yangM_def, Fin.sum_univ_four,
      invOf_eq_inv, weylEv_weylHeisK, weylEv_one] at hev
    fin_cases i <;> simp at hev

/-- Genuine-carrier counterexample in `WeylAlgebra ℂ Pair6 ⊗[ℂ] WeylAlgebra ℂ Pair6` to eq. (530)
of `arXiv:2404.01792v1` (spurious $\alpha\beta(Q^i \otimes Y^j + Y^i \otimes Q^j)$ term when
$\phi = \theta = 0, a = b = 0$). -/
theorem origYang_deltaK_ij_eq530_paper_counterexample :
    let K := weylHeisK ℂ Complex.I; let K_ij := yangM K
    let Q := heisQ (1 : ℂ) K; let Y := heisY (1 : ℂ) K
    let term_paper : Fin 4 → Fin 4 → WeylAlgebra ℂ Pair6 ⊗[ℂ] WeylAlgebra ℂ Pair6 := fun u v =>
      (∑ k : Fin 4, K_ij u k ⊗ₜ[ℂ] lower4 (fun l => K_ij v l) k) +
        ((1 : ℂ) ^ 2) • (Q u ⊗ₜ[ℂ] Q v) + ((1 : ℂ) ^ 2) • (Y u ⊗ₜ[ℂ] Y v) +
        ((1 : ℂ) * 1) • (Q u ⊗ₜ[ℂ] Y v + Y u ⊗ₜ[ℂ] Q v)
    IsHeisenbergPair Complex.I (weylHeisX ℂ) K ∧
      yangM (deltaK (eta6 ℂ) K) 1 2 ≠
        deltaZero (R := ℂ) (K_ij 1 2) - ⅟(2 : ℂ) • (term_paper 1 2 - term_paper 2 1) := by
  have hk := weylHeis_isHeisenbergPair (R := ℂ) Complex.I
  refine ⟨hk, fun heq => ?_⟩
  rw [origYang_deltaK_ij 1 1 1 1 (by norm_num) (by norm_num) _ 1 2] at heq
  have hev := congrArg (weylTensorEv2 ⟨(1, 4), by decide⟩ ⟨(2, 5), by decide⟩) heq
  simp only [map_sub, map_add, map_smul, weylTensorEv2_tmul, deltaZero_apply, weylEv_lower4,
    heisQ_apply, heisY_apply, yangM_def, Fin.sum_univ_four, invOf_eq_inv, weylEv_weylHeisK,
    weylEv_one] at hev
  norm_num at hev

/-- Genuine-carrier counterexample in `WeylAlgebra ℂ Pair6 ⊗[ℂ] WeylAlgebra ℂ Pair6` to eq. (533)
of `arXiv:2404.01792v1`, refuting both the sign flip on $K^{ik}\otimes Q_k - Q_k\otimes K^{ik}$
and the spurious $\alpha\beta(Q^i\otimes W - W\otimes Q^i)$ term when $\tilde{\rho} = 0$. -/
theorem origYang_deltaK_Q_eq533_paper_counterexample :
    let K := weylHeisK ℂ Complex.I; let K_ij := yangM K
    let Q := heisQ (1 : ℂ) K; let Y := heisY (1 : ℂ) K; let W := heisW (1 : ℂ) 1 K
    IsHeisenbergPair Complex.I (weylHeisX ℂ) K ∧
      (heisQ (1 : ℂ) (deltaK (eta6 ℂ) K) 1 ≠
        deltaZero (R := ℂ) (Q 1) - ⅟(2 : ℂ) •
          ((∑ k : Fin 4, (K_ij 1 k ⊗ₜ[ℂ] lower4 Q k - lower4 Q k ⊗ₜ[ℂ] K_ij 1 k)) +
            ((1 : ℂ) * 1) • (Q 1 ⊗ₜ[ℂ] W - W ⊗ₜ[ℂ] Q 1) +
            ((1 : ℂ) ^ 2) • (Y 1 ⊗ₜ[ℂ] W - W ⊗ₜ[ℂ] Y 1))) ∧
      (heisQ (1 : ℂ) (deltaK (eta6 ℂ) K) 1 ≠
        deltaZero (R := ℂ) (Q 1) - ⅟(2 : ℂ) •
          (-(∑ k : Fin 4, (K_ij 1 k ⊗ₜ[ℂ] lower4 Q k - lower4 Q k ⊗ₜ[ℂ] K_ij 1 k)) +
            ((1 : ℂ) * 1) • (Q 1 ⊗ₜ[ℂ] W - W ⊗ₜ[ℂ] Q 1) +
            ((1 : ℂ) ^ 2) • (Y 1 ⊗ₜ[ℂ] W - W ⊗ₜ[ℂ] Y 1))) := by
  have hk := weylHeis_isHeisenbergPair (R := ℂ) Complex.I
  refine ⟨hk, fun h1 => ?_, fun h2 => ?_⟩
  · rw [origYang_deltaK_Q 1 1 1 1 (by norm_num) (by norm_num) hk.k_antisymm 1] at h1
    have hev := congrArg (weylTensorEv2 ⟨(1, 2), by decide⟩ ⟨(2, 4), by decide⟩) h1
    simp only [map_sub, map_add, map_smul, map_neg, weylTensorEv2_tmul, deltaZero_apply,
      weylEv_lower4, heisQ_apply, heisY_apply, heisW_apply, yangM_def, Fin.sum_univ_four,
      invOf_eq_inv, weylEv_weylHeisK, weylEv_one] at hev
    norm_num at hev
  · rw [origYang_deltaK_Q 1 1 1 1 (by norm_num) (by norm_num) hk.k_antisymm 1] at h2
    have hev := congrArg (weylTensorEv2 ⟨(1, 4), by decide⟩ ⟨(4, 5), by decide⟩) h2
    simp only [map_sub, map_add, map_smul, map_neg, weylTensorEv2_tmul, deltaZero_apply,
      weylEv_lower4, heisQ_apply, heisY_apply, heisW_apply, yangM_def, Fin.sum_univ_four,
      invOf_eq_inv, weylEv_weylHeisK, weylEv_one] at hev
    norm_num at hev

/-- Genuine-carrier counterexample in `WeylAlgebra ℂ Pair6 ⊗[ℂ] WeylAlgebra ℂ Pair6` to eq. (536)
of `arXiv:2404.01792v1`, refuting the sign flips on $K^{ik}\otimes Y_k - Y_k\otimes K^{ik}$ and
$\beta^2(Q^i\otimes W - W\otimes Q^i)$ as well as the spurious
$-\alpha\beta(Y^i\otimes W - W\otimes Y^i)$ term when $\tilde{\rho} = 0$. -/
theorem origYang_deltaK_Y_eq536_paper_counterexample :
    let K := weylHeisK ℂ Complex.I; let K_ij := yangM K
    let Q := heisQ (1 : ℂ) K; let Y := heisY (1 : ℂ) K; let W := heisW (1 : ℂ) 1 K
    IsHeisenbergPair Complex.I (weylHeisX ℂ) K ∧
      (heisY (1 : ℂ) (deltaK (eta6 ℂ) K) 1 ≠
        deltaZero (R := ℂ) (Y 1) - ⅟(2 : ℂ) •
          ((∑ k : Fin 4, (K_ij 1 k ⊗ₜ[ℂ] lower4 Y k - lower4 Y k ⊗ₜ[ℂ] K_ij 1 k)) -
            ((1 : ℂ) * 1) • (Y 1 ⊗ₜ[ℂ] W - W ⊗ₜ[ℂ] Y 1) +
            ((1 : ℂ) ^ 2) • (Q 1 ⊗ₜ[ℂ] W - W ⊗ₜ[ℂ] Q 1))) ∧
      (heisY (1 : ℂ) (deltaK (eta6 ℂ) K) 1 ≠
        deltaZero (R := ℂ) (Y 1) - ⅟(2 : ℂ) •
          (-(∑ k : Fin 4, (K_ij 1 k ⊗ₜ[ℂ] lower4 Y k - lower4 Y k ⊗ₜ[ℂ] K_ij 1 k)) -
            ((1 : ℂ) * 1) • (Y 1 ⊗ₜ[ℂ] W - W ⊗ₜ[ℂ] Y 1) +
            ((1 : ℂ) ^ 2) • (Q 1 ⊗ₜ[ℂ] W - W ⊗ₜ[ℂ] Q 1))) ∧
      (heisY (1 : ℂ) (deltaK (eta6 ℂ) K) 1 ≠
        deltaZero (R := ℂ) (Y 1) - ⅟(2 : ℂ) •
          (-(∑ k : Fin 4, (K_ij 1 k ⊗ₜ[ℂ] lower4 Y k - lower4 Y k ⊗ₜ[ℂ] K_ij 1 k)) -
            ((1 : ℂ) * 1) • (Y 1 ⊗ₜ[ℂ] W - W ⊗ₜ[ℂ] Y 1) -
            ((1 : ℂ) ^ 2) • (Q 1 ⊗ₜ[ℂ] W - W ⊗ₜ[ℂ] Q 1))) := by
  have hk := weylHeis_isHeisenbergPair (R := ℂ) Complex.I
  refine ⟨hk, fun h1 => ?_, fun h2 => ?_, fun h3 => ?_⟩
  · rw [origYang_deltaK_Y 1 1 1 1 (by norm_num) (by norm_num) hk.k_antisymm 1] at h1
    have hev := congrArg (weylTensorEv2 ⟨(1, 2), by decide⟩ ⟨(2, 5), by decide⟩) h1
    simp only [map_sub, map_add, map_smul, map_neg, weylTensorEv2_tmul, deltaZero_apply,
      weylEv_lower4, heisQ_apply, heisY_apply, heisW_apply, yangM_def, Fin.sum_univ_four,
      invOf_eq_inv, weylEv_weylHeisK, weylEv_one] at hev
    norm_num at hev
  · rw [origYang_deltaK_Y 1 1 1 1 (by norm_num) (by norm_num) hk.k_antisymm 1] at h2
    have hev := congrArg (weylTensorEv2 ⟨(1, 4), by decide⟩ ⟨(4, 5), by decide⟩) h2
    simp only [map_sub, map_add, map_smul, map_neg, weylTensorEv2_tmul, deltaZero_apply,
      weylEv_lower4, heisQ_apply, heisY_apply, heisW_apply, yangM_def, Fin.sum_univ_four,
      invOf_eq_inv, weylEv_weylHeisK, weylEv_one] at hev
    norm_num at hev
  · rw [origYang_deltaK_Y 1 1 1 1 (by norm_num) (by norm_num) hk.k_antisymm 1] at h3
    have hev := congrArg (weylTensorEv2 ⟨(1, 5), by decide⟩ ⟨(4, 5), by decide⟩) h3
    simp only [map_sub, map_add, map_smul, map_neg, weylTensorEv2_tmul, deltaZero_apply,
      weylEv_lower4, heisQ_apply, heisY_apply, heisW_apply, yangM_def, Fin.sum_univ_four,
      invOf_eq_inv, weylEv_weylHeisK, weylEv_one] at hev
    norm_num at hev

/-- Genuine-carrier counterexample in `WeylAlgebra ℂ Pair6 ⊗[ℂ] WeylAlgebra ℂ Pair6` to eqs.
(545)–(548) of `arXiv:2404.01792v1`: refuting (1) the missing overall $\frac{i}{2}$ prefactor,
(2) the spurious $\tilde{\rho} = 1$ cross terms (even with $\frac{i}{2}$ restored), and (3) the
$Q_i / Y^i$ index-placement mismatch in lines 546–547 (even with $\frac{i}{2}$ restored and
spurious $\tilde{\rho} = 1$ terms removed). -/
theorem origYang_twistF_eq545_548_paper_counterexample :
    let x := weylHeisX ℂ; let k := weylHeisK ℂ Complex.I
    let X4 := yangX (1 : ℂ) x; let P4 := yangP (1 : ℂ) x; let H4 := yangH (1 : ℂ) 1 x
    let Xij := yangM x; let Kij := yangM k; let Q := heisQ (1 : ℂ) k
    let Y := heisY (1 : ℂ) k; let W := heisW (1 : ℂ) 1 k
    let F_paper : WeylAlgebra ℂ Pair6 ⊗[ℂ] WeylAlgebra ℂ Pair6 :=
      (∑ i : Fin 4, ∑ j : Fin 4, Kij i j ⊗ₜ[ℂ]
        ((∑ l : Fin 4, Xij i l * lower4 (fun m => Kij m l) j) +
          X4 i * lower4 Q j + P4 i * lower4 Y j)) +
      (∑ i : Fin 4, lower4 Q i ⊗ₜ[ℂ]
        (-(1 : ℂ) • (∑ l : Fin 4, Xij i l * ((1 : ℂ) • Q l + (1 : ℂ) • Y l)) +
          ∑ l : Fin 4, X4 l * lower4 (fun m => Kij m l) i +
          (1 : ℂ) • (((1 : ℂ) • P4 i - (1 : ℂ) • X4 i) * W) - H4 * Y i)) +
      (∑ i : Fin 4, lower4 Y i ⊗ₜ[ℂ]
        (-(1 : ℂ) • (∑ l : Fin 4, Xij i l * ((1 : ℂ) • Y l + (1 : ℂ) • Q l)) +
          ∑ l : Fin 4, P4 l * lower4 (fun m => Kij m l) i +
          (1 : ℂ) • (((1 : ℂ) • P4 i - (1 : ℂ) • X4 i) * W) + H4 * Q i)) +
      W ⊗ₜ[ℂ]
        ((1 : ℂ) • (∑ l : Fin 4, X4 l * ((1 : ℂ) • Y l - (1 : ℂ) • Q l)) -
         (1 : ℂ) • (∑ l : Fin 4, P4 l * ((1 : ℂ) • Q l + (1 : ℂ) • Y l)))
    let F_paper_noRho : WeylAlgebra ℂ Pair6 ⊗[ℂ] WeylAlgebra ℂ Pair6 :=
      (∑ i : Fin 4, ∑ j : Fin 4, Kij i j ⊗ₜ[ℂ]
        ((∑ l : Fin 4, Xij i l * lower4 (fun m => Kij m l) j) +
          X4 i * lower4 Q j + P4 i * lower4 Y j)) +
      (∑ i : Fin 4, lower4 Q i ⊗ₜ[ℂ]
        (-(1 : ℂ) ^ 2 • ∑ l : Fin 4, Xij i l * Q l +
          ∑ l : Fin 4, X4 l * lower4 (fun m => Kij m l) i +
          (1 : ℂ) ^ 2 • (P4 i * W) - H4 * Y i)) +
      (∑ i : Fin 4, lower4 Y i ⊗ₜ[ℂ]
        (-(1 : ℂ) ^ 2 • ∑ l : Fin 4, Xij i l * Y l +
          ∑ l : Fin 4, P4 l * lower4 (fun m => Kij m l) i -
          (1 : ℂ) ^ 2 • (X4 i * W) + H4 * Q i)) +
      W ⊗ₜ[ℂ] ((1 : ℂ) ^ 2 • ∑ l : Fin 4, X4 l * Y l -
        (1 : ℂ) ^ 2 • ∑ l : Fin 4, P4 l * Q l)
    IsHeisenbergPair Complex.I x k ∧
      twistF (eta6 ℂ) Complex.I x k ≠ F_paper ∧
      twistF (eta6 ℂ) Complex.I x k ≠ (Complex.I * ⅟(2 : ℂ)) • F_paper ∧
      twistF (eta6 ℂ) Complex.I x k ≠ (Complex.I * ⅟(2 : ℂ)) • F_paper_noRho := by
  have hk := weylHeis_isHeisenbergPair (R := ℂ) Complex.I
  refine ⟨hk, fun h1 => ?_, fun h2 => ?_, fun h3 => ?_⟩
  · rw [origYang_twistF_fourD hk (α := 1) (αInv := 1) (β := 1) (βInv := 1)
      (by norm_num) (by norm_num) Complex.I] at h1
    have hev := congrArg (weylTensorEvX ⟨(4, 5), by decide⟩ ⟨(0, 4), by decide⟩
      ⟨(0, 5), by decide⟩) h1
    simp only [yangM_def, yangX_def, yangP_def, yangH_def, heisQ_apply, heisY_apply, heisW_apply,
      lower4_apply, Fin.sum_univ_four, Fin.reduceEq, Fin.isValue, ↓reduceIte, map_add, map_sub,
      map_neg, map_smul, weylTensorEvX_tmul, Algebra.smul_mul_assoc, Algebra.mul_smul_comm,
      mul_add, mul_sub, sub_mul, mul_neg, neg_mul, smul_neg, invOf_eq_inv] at hev
    simp only [weylEv_weylHeisK, weylCoeff1_weylHeisX_mul_weylHeisK] at hev
    norm_num [Complex.ext_iff] at hev
  · rw [origYang_twistF_fourD hk (α := 1) (αInv := 1) (β := 1) (βInv := 1)
      (by norm_num) (by norm_num) Complex.I] at h2
    have hev := congrArg (weylTensorEvX ⟨(4, 5), by decide⟩ ⟨(0, 4), by decide⟩
      ⟨(0, 4), by decide⟩) h2
    simp only [yangM_def, yangX_def, yangP_def, yangH_def, heisQ_apply, heisY_apply, heisW_apply,
      lower4_apply, Fin.sum_univ_four, Fin.reduceEq, Fin.isValue, ↓reduceIte, map_add, map_sub,
      map_neg, map_smul, weylTensorEvX_tmul, Algebra.smul_mul_assoc, Algebra.mul_smul_comm,
      mul_add, mul_sub, sub_mul, mul_neg, neg_mul, smul_neg, invOf_eq_inv] at hev
    simp only [weylEv_weylHeisK, weylCoeff1_weylHeisX_mul_weylHeisK] at hev
    norm_num [Complex.ext_iff] at hev
  · rw [origYang_twistF_fourD hk (α := 1) (αInv := 1) (β := 1) (βInv := 1)
      (by norm_num) (by norm_num) Complex.I] at h3
    have hev := congrArg (weylTensorEvX ⟨(0, 4), by decide⟩ ⟨(0, 5), by decide⟩
      ⟨(4, 5), by decide⟩) h3
    simp only [yangM_def, yangX_def, yangP_def, yangH_def, heisQ_apply, heisY_apply, heisW_apply,
      lower4_apply, Fin.sum_univ_four, Fin.reduceEq, Fin.isValue, ↓reduceIte, map_add, map_sub,
      map_neg, map_smul, weylTensorEvX_tmul, Algebra.smul_mul_assoc, Algebra.mul_smul_comm,
      mul_add, mul_sub, mul_neg, neg_mul, smul_neg, invOf_eq_inv] at hev
    simp only [weylEv_weylHeisK, weylCoeff1_weylHeisX_mul_weylHeisK] at hev
    norm_num [Complex.ext_iff] at hev

end Counterexamples

end Papers.arxiv_2404_01792
