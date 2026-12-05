module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Tea Martinić Bilać, Stjepan Meljanac,
   Salvatore Mignemi, "Generalized Triply Special Relativity models and their classical limit",
   arXiv:2407.10616 (v1), https://arxiv.org/abs/2407.10616v1. Original paper copyright (c) 2024
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2407_10616.QuantumTSR
public import Papers.arxiv_2407_10616.PhaseSpacePoisson

import Papers.arxiv_2407_10616.MasterPDEs
import Mathlib.Tactic.Abel
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.NoncommRing
import Mathlib.Tactic.Ring

/-!
# Deformation Parameter Signs and Opposite-Sign Obstruction in Generalized TSR

Formalization of the parameter-sign results in `main.tex`
(`arXiv:2407.10616v1`), Section 1 (lines 125--128) and Section 3 (lines 300--301), under
standard Lean axioms:

1. Complex parameter analysis (`complex_tsr_both_neg_real`, `complex_tsr_opposite_sign_im`):
   when both `α²` and `β²` are negative (`α = i a, β = i b`), the combinations `α β` and `α / β`
   remain real, whereas when `α²` and `β²` are real with opposite signs, `α β` and `α / β` are
   purely imaginary and non-real.
2. Signed generalized TSR algebras (`IsSignedTSRRelations` and `IsSignedTSRPoissonAlgebra`) with
   real structure constants `(σx, σp, γ)` representing `(β², α², α β)`:
   - Explicit realization for negative parameters `σx = -b² < 0, σp = -a² < 0, γ = -a b` on any
     Minkowski Heisenberg algebra (`signed_neg_tsr_realization`) and on smooth classical phase
     space (`signed_neg_tsr_poisson_realization`), together with same-sign non-vacuity witnesses
     (`signed_tsrPoisson_jacobi_nonvacuous_neg`, `signed_tsrPoisson_jacobi_nonvacuous_pos`).
   - Opposite-sign obstructions showing that when `σx * σp < 0`, no real parameter `γ : ℝ` (and
     in the Hermitian star-algebra case, no complex `γ : ℂ` with self-adjoint generators) can
     satisfy the Jacobi-consistent `(φ₁, φ₂) = (1, 1)` Poisson or star-algebra relations with
     nontrivial Lorentz generators `M_{μν}` (`signed_tsrPoisson_jacobi_forces_sq`,
     `signed_tsrPoisson_opposite_sign_false`, `signed_star_tsr_opposite_sign_false`).

## Formalization notes

None.
-/

public section

noncomputable section

namespace Papers.arxiv_2407_10616

private lemma tsrPde1LHS_eq (f g q) : tsrPde1LHS f g q =
    -2 * f q * du f q - 2 * g q * dv g q + invBracket0 f g q + f q * dz g q + g q * dz f q := rfl

/-! ### Complex Parameter Analysis (`α², β² < 0` vs. Opposite Signs) -/

/-- When both `α²` and `β²` are negative (`α = i a`, `β = i b` for `a, b : ℝ`), all structure
constants `(α², β², α β)` and the ratio `α / β` remain real. -/
theorem complex_tsr_both_neg_real (a b : ℝ) :
    let α : ℂ := Complex.I * (a : ℂ)
    let β : ℂ := Complex.I * (b : ℂ)
    α ^ 2 = ((-a ^ 2 : ℝ) : ℂ) ∧ β ^ 2 = ((-b ^ 2 : ℝ) : ℂ) ∧
      α * β = ((-a * b : ℝ) : ℂ) ∧ α / β = ((a / b : ℝ) : ℂ) := by
  intro α β
  refine ⟨?_, ?_, ?_, ?_⟩
  · calc α ^ 2 = (Complex.I * Complex.I) * (a : ℂ) ^ 2 := by ring
      _ = ((-a ^ 2 : ℝ) : ℂ) := by rw [Complex.I_mul_I]; push_cast; ring
  · calc β ^ 2 = (Complex.I * Complex.I) * (b : ℂ) ^ 2 := by ring
      _ = ((-b ^ 2 : ℝ) : ℂ) := by rw [Complex.I_mul_I]; push_cast; ring
  · calc α * β = (Complex.I * Complex.I) * ((a : ℂ) * (b : ℂ)) := by ring
      _ = ((-a * b : ℝ) : ℂ) := by rw [Complex.I_mul_I]; push_cast; ring
  · calc α / β = (Complex.I * (a : ℂ)) / (Complex.I * (b : ℂ)) := rfl
      _ = (a : ℂ) / (b : ℂ) := mul_div_mul_left (a : ℂ) (b : ℂ) Complex.I_ne_zero
      _ = ((a / b : ℝ) : ℂ) := by push_cast; rfl

private lemma sq_eq_neg_real_forces_pure_im {z : ℂ} {r : ℝ} (hz : z ^ 2 = (r : ℂ)) (hr : r < 0) :
    z.re = 0 ∧ z.im ≠ 0 := by
  have hre : z.re ^ 2 - z.im ^ 2 = r := by
    have h := congrArg Complex.re hz
    simpa [sq, Complex.mul_re] using h
  have him : z.re * z.im = 0 := by
    have h := congrArg Complex.im hz
    simp [sq, Complex.mul_im] at h; linarith
  have him_ne : z.im ≠ 0 := by
    intro h0; rw [h0] at hre; nlinarith [sq_nonneg z.re]
  have hre0 : z.re = 0 := by
    rcases mul_eq_zero.mp him with h0 | h0
    · exact h0
    · exact absurd h0 him_ne
  exact ⟨hre0, him_ne⟩

/-- When `α² = σ_p` and `β² = σ_x` are real with opposite signs (`σ_x * σ_p < 0`), both `α * β`
and `α / β` are strictly purely imaginary (`re = 0` and `im ≠ 0`), forcing complex structure
constants in generalized TSR. -/
theorem complex_tsr_opposite_sign_im {α β : ℂ} {σx σp : ℝ} (hα : α ^ 2 = (σp : ℂ))
    (hβ : β ^ 2 = (σx : ℂ)) (hopp : σx * σp < 0) :
    ((α * β).re = 0 ∧ (α * β).im ≠ 0 ∧ ∀ r : ℝ, α * β ≠ (r : ℂ)) ∧
      ((α / β).re = 0 ∧ (α / β).im ≠ 0 ∧ ∀ r : ℝ, α / β ≠ (r : ℂ)) := by
  have hprod : (α * β) ^ 2 = ((σp * σx : ℝ) : ℂ) := by
    rw [mul_pow, hα, hβ]; push_cast; ring
  have hdiv : (α / β) ^ 2 = ((σp / σx : ℝ) : ℂ) := by
    rw [div_pow, hα, hβ]; push_cast; ring
  have hσx_ne : σx ≠ 0 := fun h0 ↦ by rw [h0, zero_mul] at hopp; exact lt_irrefl 0 hopp
  have hdiv_neg : σp / σx < 0 := by
    have hmul : (σp / σx) * σx ^ 2 = σx * σp := by field_simp [hσx_ne]
    nlinarith [sq_pos_of_ne_zero hσx_ne]
  rcases sq_eq_neg_real_forces_pure_im hprod (by linarith) with ⟨hpr, hpi⟩
  rcases sq_eq_neg_real_forces_pure_im hdiv hdiv_neg with ⟨hdr, hdi⟩
  refine ⟨⟨hpr, hpi, fun r hr ↦ hpi ?_⟩, ⟨hdr, hdi, fun r hr ↦ hdi ?_⟩⟩
  · simpa using congrArg Complex.im hr
  · simpa using congrArg Complex.im hr

/-! ### Signed Generalized TSR Quantum Algebra and Negative-Parameter Realizations -/

section SignedQuantum

variable {A : Type*} [Ring A] [Algebra ℂ A]

/-- Signed generalized TSR commutation relations over an associative `ℂ`-algebra `A` with real
parameters `σx, σp, γ : ℝ` representing `(β², α², α β)` (allowing negative signs `σx, σp < 0`). -/
def IsSignedTSRRelations (σx σp γ : ℝ) (xHat pHat : Fin 4 → A) (M : Fin 4 → Fin 4 → A)
    (φ₁ φ₂ : A) : Prop :=
  (∀ μ ν, ⁅xHat μ, xHat ν⁆ = (Complex.I * (σx : ℂ)) • M μ ν) ∧
  (∀ μ ν, ⁅pHat μ, pHat ν⁆ = (Complex.I * (σp : ℂ)) • M μ ν) ∧
  IsLorentzVector M xHat ∧
  IsLorentzVector M pHat ∧
  IsLorentzAlgebra M ∧
  (∀ μ ν, ⁅xHat μ, pHat ν⁆ =
    Complex.I • ((minkowskiMetric μ ν : ℂ) • φ₁ +
      ((σp : ℂ) • (xHat μ * xHat ν) + (σx : ℂ) • (pHat μ * pHat ν) +
        (γ : ℂ) • (xHat μ * pHat ν + pHat μ * xHat ν)) * φ₂ - (γ : ℂ) • M μ ν))

/-- Definitional unfolding of `IsSignedTSRRelations`. -/
theorem isSignedTSRRelations_def (σx σp γ : ℝ) (xHat pHat : Fin 4 → A) (M : Fin 4 → Fin 4 → A)
    (φ₁ φ₂ : A) :
    IsSignedTSRRelations σx σp γ xHat pHat M φ₁ φ₂ ↔
      (∀ μ ν, ⁅xHat μ, xHat ν⁆ = (Complex.I * (σx : ℂ)) • M μ ν) ∧
      (∀ μ ν, ⁅pHat μ, pHat ν⁆ = (Complex.I * (σp : ℂ)) • M μ ν) ∧
      IsLorentzVector M xHat ∧
      IsLorentzVector M pHat ∧
      IsLorentzAlgebra M ∧
      (∀ μ ν, ⁅xHat μ, pHat ν⁆ =
        Complex.I • ((minkowskiMetric μ ν : ℂ) • φ₁ +
          ((σp : ℂ) • (xHat μ * xHat ν) + (σx : ℂ) • (pHat μ * pHat ν) +
            (γ : ℂ) • (xHat μ * pHat ν + pHat μ * xHat ν)) * φ₂ - (γ : ℂ) • M μ ν)) :=
  Iff.rfl

/-- For positive parameters `(σx, σp, γ) = (β², α², α β)`, `IsSignedTSRRelations` coincides with
`IsGeneralizedTSRRelations α β`. -/
theorem isSignedTSRRelations_pos_iff (α β : ℝ) (xHat pHat : Fin 4 → A) (M : Fin 4 → Fin 4 → A)
    (φ₁ φ₂ : A) :
    IsSignedTSRRelations (β ^ 2) (α ^ 2) (α * β) xHat pHat M φ₁ φ₂ ↔
      IsGeneralizedTSRRelations α β xHat pHat M φ₁ φ₂ := by
  rw [isSignedTSRRelations_def, isGeneralizedTSRRelations_def]
  have hq : ∀ μ ν,
      ((α ^ 2 : ℝ) : ℂ) • (xHat μ * xHat ν) + ((β ^ 2 : ℝ) : ℂ) • (pHat μ * pHat ν) +
        ((α * β : ℝ) : ℂ) • (xHat μ * pHat ν + pHat μ * xHat ν) =
      tsrQuadTerm α β xHat pHat μ ν := fun μ ν ↦ by
    rw [tsrQuadTerm_def, smul_add]; abel
  simp_rw [hq]

/-- Signed Lorentz-invariant operator `σp x̂² + σx p̂² + γ (x̂ · p̂ + p̂ · x̂)`. -/
def signedTSRInvOp (σx σp γ : ℝ) (xHat pHat : Fin 4 → A) : A :=
  (σp : ℂ) • minkowskiAlgSq xHat + (σx : ℂ) • minkowskiAlgSq pHat +
    (γ : ℂ) • minkowskiAlgDot xHat pHat + (γ : ℂ) • minkowskiAlgDot pHat xHat

/-- Definitional unfolding of `signedTSRInvOp`. -/
theorem signedTSRInvOp_def (σx σp γ : ℝ) (xHat pHat : Fin 4 → A) :
    signedTSRInvOp σx σp γ xHat pHat =
      (σp : ℂ) • minkowskiAlgSq xHat + (σx : ℂ) • minkowskiAlgSq pHat +
        (γ : ℂ) • minkowskiAlgDot xHat pHat + (γ : ℂ) • minkowskiAlgDot pHat xHat := by
  rfl

/-- Negative-parameter quantum TSR coordinate
`x̂_μ = x_μ φ₁ - b² (x · p) p_μ φ₂` for `α² = -a² < 0`, `β² = -b² < 0`. -/
def negTSRX (b : ℝ) (x p : Fin 4 → A) (φ₁ φ₂ : A) (μ : Fin 4) : A :=
  x μ * φ₁ - (b ^ 2 : ℂ) • (minkowskiAlgDot x p * p μ * φ₂)

/-- Definitional unfolding of `negTSRX`. -/
theorem negTSRX_def (b : ℝ) (x p : Fin 4 → A) (φ₁ φ₂ : A) (μ : Fin 4) :
    negTSRX b x p φ₁ φ₂ μ = x μ * φ₁ - (b ^ 2 : ℂ) • (minkowskiAlgDot x p * p μ * φ₂) := by
  rfl

/-- Negative-parameter quantum TSR momentum `p̂_μ = p_μ - (a / b) x̂_μ` (`α / β = a / b`). -/
def negTSRP (a b : ℝ) (p xHat : Fin 4 → A) (μ : Fin 4) : A :=
  tsrMomentum a b p xHat μ

/-- Definitional unfolding of `negTSRP`. -/
theorem negTSRP_def (a b : ℝ) (p xHat : Fin 4 → A) (μ : Fin 4) :
    negTSRP a b p xHat μ = p μ - ((a / b : ℝ) : ℂ) • xHat μ := by
  rw [negTSRP, tsrMomentum_def]

/-- **Negative-Parameter Quantum TSR Realization (`main.tex` line 300)**: for `b ≠ 0` and any
polynomial pair `(P₁, P₂)` solving the Snyder Jacobi equation, `negTSRX` and `negTSRP` with
`u = -b² p²` satisfy `IsSignedTSRRelations (-b²) (-a²) (-a b)` (all real structure constants!)
with `signedTSRInvOp (-b²) (-a²) (-a b) x̂ p̂ = -b² p²`. -/
theorem signed_neg_tsr_realization {x p : Fin 4 → A} (h : IsMinkowskiHeisenberg x p)
    (a b : ℝ) (hb : b ≠ 0) (P₁ P₂ : Polynomial ℂ)
    (hJac : 1 + 2 * P₁ * P₁.derivative = (P₁ - 2 * Polynomial.X * P₁.derivative) * P₂) :
    let u : A := ((-b ^ 2 : ℝ) : ℂ) • minkowskiAlgSq p
    let xHat := negTSRX b x p (Polynomial.aeval u P₁) (Polynomial.aeval u P₂)
    let pHat := negTSRP a b p xHat
    IsSignedTSRRelations (-b ^ 2) (-a ^ 2) (-a * b) xHat pHat (lorentzAlgGen x p)
        (Polynomial.aeval u P₁) (Polynomial.aeval u P₂) ∧
      signedTSRInvOp (-b ^ 2) (-a ^ 2) (-a * b) xHat pHat = u := by
  intro u xHat pHat
  let x' : Fin 4 → A := fun μ ↦ Complex.I • x μ
  let p' : Fin 4 → A := fun μ ↦ (-Complex.I) • p μ
  have smul_lie_l {c : ℂ} {y z : A} : ⁅c • y, z⁆ = c • ⁅y, z⁆ := by
    simp only [Ring.lie_def, Algebra.smul_mul_assoc, Algebra.mul_smul_comm, smul_sub]
  have lie_smul_r {c : ℂ} {y z : A} : ⁅y, c • z⁆ = c • ⁅y, z⁆ := by
    simp only [Ring.lie_def, Algebra.smul_mul_assoc, Algebra.mul_smul_comm, smul_sub]
  have hH' : IsMinkowskiHeisenberg x' p' := by
    rw [isMinkowskiHeisenberg_def]
    refine ⟨fun μ ν ↦ ?_, fun μ ν ↦ ?_, fun μ ν ↦ ?_⟩
    · dsimp only [x']; rw [smul_lie_l, lie_smul_r, h.comm_x μ ν, smul_zero, smul_zero]
    · dsimp only [p']; rw [smul_lie_l, lie_smul_r, h.comm_p μ ν, smul_zero, smul_zero]
    · dsimp only [x', p']; rw [smul_lie_l, lie_smul_r, h.lie_x_p μ ν, smul_smul, smul_smul]
      congr 1; calc
        Complex.I * -Complex.I * (Complex.I * (minkowskiMetric μ ν : ℂ))
            = (-(Complex.I * Complex.I)) * (Complex.I * (minkowskiMetric μ ν : ℂ)) := by ring
        _ = Complex.I * (minkowskiMetric μ ν : ℂ) := by rw [Complex.I_mul_I, neg_neg, one_mul]
  have hM' : lorentzAlgGen x' p' = lorentzAlgGen x p := by
    ext μ ν; dsimp only [x', p']; rw [lorentzAlgGen_def, lorentzAlgGen_def]
    simp only [Algebra.smul_mul_assoc, Algebra.mul_smul_comm, smul_smul, neg_mul,
      Complex.I_mul_I, neg_neg, one_smul]
  have hp'Sq : ((b ^ 2 : ℝ) : ℂ) • minkowskiAlgSq p' = u := by
    dsimp only [p', u]; rw [minkowskiAlgSq_smul, smul_smul]
    congr 1; calc
      ((b ^ 2 : ℝ) : ℂ) * (-Complex.I) ^ 2 = ((b ^ 2 : ℝ) : ℂ) * (Complex.I * Complex.I) := by ring
      _ = ((-b ^ 2 : ℝ) : ℂ) := by rw [Complex.I_mul_I]; push_cast; ring
  have hdot' : minkowskiAlgDot x' p' = minkowskiAlgDot x p := by
    dsimp only [x', p']; rw [minkowskiAlgDot_smul_left, minkowskiAlgDot_smul_right, smul_smul]
    rw [show Complex.I * -Complex.I = 1 by rw [mul_neg, Complex.I_mul_I, neg_neg], one_smul]
  have hR := tsr_realization_isPolyTSRAlgebra hH' (-a) b hb P₁ P₂ hJac
  dsimp only at hR
  rw [isPolyTSRAlgebra_def, tsrInvOp_tsrMomentum (-a) b hb p', hp'Sq, hM',
    isGeneralizedTSRRelations_def] at hR
  set xS := snyderX b x' p' (Polynomial.aeval u P₁) (Polynomial.aeval u P₂)
  set pS := tsrMomentum (-a) b p' xS
  have hxS_eq : ∀ μ, xS μ = Complex.I • xHat μ := fun μ ↦ by
    dsimp only [xS, xHat]; rw [snyderX_def, negTSRX_def, hdot']; dsimp only [x', p']
    simp only [Algebra.smul_mul_assoc, Algebra.mul_smul_comm, smul_smul,
      ← Complex.ofReal_pow, smul_sub]
    rw [mul_neg, neg_smul, sub_eq_add_neg, mul_comm ((b ^ 2 : ℝ) : ℂ) Complex.I]
  have hpS_eq : ∀ μ, pS μ = (-Complex.I) • pHat μ := fun μ ↦ by
    dsimp only [pS, pHat, negTSRP]; rw [tsrMomentum_def, tsrMomentum_def, hxS_eq]
    dsimp only [p']; simp only [smul_smul, smul_sub, neg_div, Complex.ofReal_neg, neg_smul,
      sub_neg_eq_add, neg_mul]
    rw [mul_comm (((a / b : ℝ) : ℂ)) Complex.I]
  rcases hR with ⟨hxx', hpp', hMx', hMp', hMM, hxp'⟩
  refine ⟨⟨fun μ ν ↦ ?_, fun μ ν ↦ ?_, fun μ ν ρ ↦ ?_, fun μ ν ρ ↦ ?_, hMM, fun μ ν ↦ ?_⟩, ?_⟩
  · have h1 := hxx' μ ν
    rw [hxS_eq μ, hxS_eq ν, smul_lie_l, lie_smul_r, smul_smul, Complex.I_mul_I,
      neg_one_smul] at h1
    rw [← neg_neg ⁅xHat μ, xHat ν⁆, h1, ← neg_smul]; congr 1; push_cast; ring
  · have h1 := hpp' μ ν
    rw [hpS_eq μ, hpS_eq ν, smul_lie_l, lie_smul_r, smul_smul, neg_mul_neg, Complex.I_mul_I,
      neg_one_smul] at h1
    rw [← neg_neg ⁅pHat μ, pHat ν⁆, h1, ← neg_smul]; congr 1; push_cast; ring
  · have h1 := hMx' μ ν ρ; rw [hxS_eq ρ, hxS_eq ν, hxS_eq μ, lie_smul_r,
      smul_comm (minkowskiMetric μ ρ : ℂ) Complex.I,
      smul_comm (minkowskiMetric ν ρ : ℂ) Complex.I, ← smul_sub] at h1
    simpa only [inv_smul_smul₀ Complex.I_ne_zero] using congrArg (Complex.I⁻¹ • ·) h1
  · have h1 := hMp' μ ν ρ; rw [hpS_eq ρ, hpS_eq ν, hpS_eq μ, lie_smul_r,
      smul_comm (minkowskiMetric μ ρ : ℂ) (-Complex.I),
      smul_comm (minkowskiMetric ν ρ : ℂ) (-Complex.I), ← smul_sub] at h1
    have h2 := congrArg ((-Complex.I)⁻¹ • ·) h1
    rw [inv_smul_smul₀ (neg_ne_zero.mpr Complex.I_ne_zero), ← mul_smul, ← mul_smul] at h2
    have hc : (-Complex.I)⁻¹ * Complex.I * -Complex.I = Complex.I := by
      field_simp [Complex.I_ne_zero]
    rwa [hc] at h2
  · have h1 := hxp' μ ν
    rw [hxS_eq μ, hpS_eq ν, smul_lie_l, lie_smul_r, smul_smul, mul_neg, Complex.I_mul_I, neg_neg,
      one_smul] at h1
    rw [h1, tsrQuadTerm_def, hxS_eq μ, hxS_eq ν, hpS_eq μ, hpS_eq ν]
    simp only [Algebra.smul_mul_assoc, Algebra.mul_smul_comm, smul_smul]
    simp only [Complex.I_mul_I, mul_neg, neg_mul, neg_neg, mul_one, smul_add]
    have hc1 : -((((-a) ^ 2 : ℝ) : ℂ)) = ((-a ^ 2 : ℝ) : ℂ) := by push_cast; ring
    have hc2 : -(((b ^ 2 : ℝ) : ℂ)) = ((-b ^ 2 : ℝ) : ℂ) := by push_cast; ring
    rw [hc1, hc2, add_assoc]
  · have hinv := tsrInvOp_tsrMomentum (-a) b hb p' xS
    have hpS_eq' : tsrMomentum (-a) b p' xS = fun μ ↦ (-Complex.I) • pHat μ := funext hpS_eq
    have hxS_fun : xS = fun μ ↦ Complex.I • xHat μ := funext hxS_eq
    rw [hp'Sq, tsrInvOp_def, minkowskiAlgSq_def, minkowskiAlgSq_def, hpS_eq', hxS_fun,
      minkowskiAlgDot_smul_left, minkowskiAlgDot_smul_right,
      minkowskiAlgDot_smul_left, minkowskiAlgDot_smul_right, minkowskiAlgDot_smul_left,
      minkowskiAlgDot_smul_right, minkowskiAlgDot_smul_left, minkowskiAlgDot_smul_right] at hinv
    simp only [← mul_smul, Complex.I_mul_I, mul_neg, neg_mul, neg_neg, mul_one] at hinv
    rw [← hinv, signedTSRInvOp_def, minkowskiAlgSq_def, minkowskiAlgSq_def]
    have hc1 : ((-a ^ 2 : ℝ) : ℂ) = -(((-a) ^ 2 : ℝ) : ℂ) := by push_cast; ring
    have hc2 : ((-b ^ 2 : ℝ) : ℂ) = -((b ^ 2 : ℝ) : ℂ) := by push_cast; ring
    have hc3 : ((-a * b : ℝ) : ℂ) = ((-(a * b) : ℝ) : ℂ) := by push_cast; ring
    rw [hc1, hc2, hc3]

/-- **Star-Algebra Opposite-Sign Obstruction (`main.tex` line 127 & line 301)**: in any
`ℂ`-star-algebra, if Hermitian generators `(x̂, p̂, M)` and Hermitian `φ₁` satisfy the signed TSR
relations (`φ₂ = 0` case) with a possibly complex coupling `γ : ℂ` satisfying `γ² = σx * σp`, and
some Lorentz generator `M_{μ₀ ν₀}` is nonzero, then `σx` and `σp` cannot have opposite signs
(`0 ≤ σx * σp`). -/
theorem signed_star_tsr_opposite_sign_false [StarRing A] [StarModule ℂ A]
    {σx σp : ℝ} {γ : ℂ} {xHat pHat : Fin 4 → A} {M : Fin 4 → Fin 4 → A} {φ₁ : A}
    (hx : ∀ μ, IsSelfAdjoint (xHat μ)) (hp : ∀ μ, IsSelfAdjoint (pHat μ))
    (hM : ∀ μ ν, IsSelfAdjoint (M μ ν)) (hφ₁ : IsSelfAdjoint φ₁)
    (hxp : ∀ μ ν, ⁅xHat μ, pHat ν⁆ = Complex.I • ((minkowskiMetric μ ν : ℂ) • φ₁ - γ • M μ ν))
    (hγsq : γ ^ 2 = ((σx * σp : ℝ) : ℂ)) {μ₀ ν₀ : Fin 4} (hMne : M μ₀ ν₀ ≠ 0) :
    0 ≤ σx * σp := by
  by_contra hopp
  rw [not_le] at hopp
  rcases sq_eq_neg_real_forces_pure_im hγsq hopp with ⟨hre, him⟩
  have hstar_lie : star ⁅xHat μ₀, pHat ν₀⁆ = -⁅xHat μ₀, pHat ν₀⁆ := by
    rw [Ring.lie_def, star_sub, star_mul, star_mul, (hx μ₀).star_eq, (hp ν₀).star_eq, neg_sub]
  have hstar_rhs :
      star (Complex.I • ((minkowskiMetric μ₀ ν₀ : ℂ) • φ₁ - γ • M μ₀ ν₀)) =
        Complex.I • (-(minkowskiMetric μ₀ ν₀ : ℂ) • φ₁ + (star γ) • M μ₀ ν₀) := by
    rw [star_smul, Complex.star_def, Complex.conj_I, star_sub, star_smul, star_smul,
      hφ₁.star_eq, (hM μ₀ ν₀).star_eq,
      show star (minkowskiMetric μ₀ ν₀ : ℂ) = (minkowskiMetric μ₀ ν₀ : ℂ) from
        Complex.conj_ofReal _,
      smul_add, smul_sub, neg_smul, neg_smul, neg_smul, sub_neg_eq_add, smul_neg,
      Complex.star_def]
  have hdiff : (Complex.I * (star γ - γ)) • M μ₀ ν₀ = 0 := by
    have heq := hstar_lie; rw [hxp μ₀ ν₀, hstar_rhs] at heq
    have heq' := sub_eq_zero.mpr heq
    rw [sub_neg_eq_add, smul_add, smul_sub, neg_smul, smul_neg,
      ← mul_smul, ← mul_smul, ← mul_smul] at heq'
    rw [mul_sub, sub_smul, ← heq']
    abel
  have hγ_real : star γ = γ := by
    by_contra hne
    have hc : Complex.I * (star γ - γ) ≠ 0 :=
      mul_ne_zero Complex.I_ne_zero (sub_ne_zero.mpr hne)
    have h0 := congrArg ((Complex.I * (star γ - γ))⁻¹ • ·) hdiff
    rw [inv_smul_smul₀ hc, smul_zero] at h0
    exact hMne h0
  have him0 : γ.im = 0 := by
    have h := congrArg Complex.im hγ_real
    rw [Complex.star_def, Complex.conj_im] at h; linarith
  exact him him0

end SignedQuantum

/-! ### Signed Classical TSR Poisson Algebras and Jacobi Obstruction -/

section SignedPoisson

variable {P : Type*} [CommRing P] [Algebra ℝ P]

/-- Signed generalized TSR Poisson algebra relations on a commutative `ℝ`-algebra `P` with
bracket `B` and real structure constants `(σx, σp, γ)` representing `(β², α², α β)`. -/
def IsSignedTSRPoissonAlgebra (B : P →ₗ[ℝ] P →ₗ[ℝ] P) (σx σp γ : ℝ)
    (xHat pHat : Fin 4 → P) (M : Fin 4 → Fin 4 → P) (φ₁ φ₂ : P) : Prop :=
  (∀ μ ν ρ σ, B (M μ ν) (M ρ σ) =
    minkowskiMetric μ ρ • M ν σ - minkowskiMetric μ σ • M ν ρ -
      minkowskiMetric ν ρ • M μ σ + minkowskiMetric ν σ • M μ ρ) ∧
  (∀ μ ν ρ, B (M μ ν) (xHat ρ) =
    minkowskiMetric μ ρ • xHat ν - minkowskiMetric ν ρ • xHat μ) ∧
  (∀ μ ν ρ, B (M μ ν) (pHat ρ) =
    minkowskiMetric μ ρ • pHat ν - minkowskiMetric ν ρ • pHat μ) ∧
  (∀ μ ν, B (xHat μ) (xHat ν) = σx • M μ ν) ∧
  (∀ μ ν, B (pHat μ) (pHat ν) = σp • M μ ν) ∧
  (∀ μ ν, B (xHat μ) (pHat ν) =
    minkowskiMetric μ ν • φ₁ +
      (σp • (xHat μ * xHat ν) + σx • (pHat μ * pHat ν) +
        γ • (xHat μ * pHat ν + pHat μ * xHat ν)) * φ₂ -
      γ • M μ ν)

/-- Definitional unfolding of `IsSignedTSRPoissonAlgebra`. -/
theorem isSignedTSRPoissonAlgebra_def (B : P →ₗ[ℝ] P →ₗ[ℝ] P) (σx σp γ : ℝ)
    (xHat pHat : Fin 4 → P) (M : Fin 4 → Fin 4 → P) (φ₁ φ₂ : P) :
    IsSignedTSRPoissonAlgebra B σx σp γ xHat pHat M φ₁ φ₂ ↔
      (∀ μ ν ρ σ, B (M μ ν) (M ρ σ) =
        minkowskiMetric μ ρ • M ν σ - minkowskiMetric μ σ • M ν ρ -
          minkowskiMetric ν ρ • M μ σ + minkowskiMetric ν σ • M μ ρ) ∧
      (∀ μ ν ρ, B (M μ ν) (xHat ρ) =
        minkowskiMetric μ ρ • xHat ν - minkowskiMetric ν ρ • xHat μ) ∧
      (∀ μ ν ρ, B (M μ ν) (pHat ρ) =
        minkowskiMetric μ ρ • pHat ν - minkowskiMetric ν ρ • pHat μ) ∧
      (∀ μ ν, B (xHat μ) (xHat ν) = σx • M μ ν) ∧
      (∀ μ ν, B (pHat μ) (pHat ν) = σp • M μ ν) ∧
      (∀ μ ν, B (xHat μ) (pHat ν) =
        minkowskiMetric μ ν • φ₁ +
          (σp • (xHat μ * xHat ν) + σx • (pHat μ * pHat ν) +
            γ • (xHat μ * pHat ν + pHat μ * xHat ν)) * φ₂ -
          γ • M μ ν) :=
  Iff.rfl

/-- For positive parameters `(σx, σp, γ) = (β², α², α β)`, `IsSignedTSRPoissonAlgebra` coincides
with `IsTSRPoissonAlgebra B α β`. -/
theorem isSignedTSRPoissonAlgebra_pos_iff (B : P →ₗ[ℝ] P →ₗ[ℝ] P) (α β : ℝ)
    (xHat pHat : Fin 4 → P) (M : Fin 4 → Fin 4 → P) (φ₁ φ₂ : P) :
    IsSignedTSRPoissonAlgebra B (β ^ 2) (α ^ 2) (α * β) xHat pHat M φ₁ φ₂ ↔
      IsTSRPoissonAlgebra B α β xHat pHat M φ₁ φ₂ := by
  rw [isSignedTSRPoissonAlgebra_def, isTSRPoissonAlgebra_def]
  have hq : ∀ μ ν,
      (α ^ 2) • (xHat μ * xHat ν) + (β ^ 2) • (pHat μ * pHat ν) +
        (α * β) • (xHat μ * pHat ν + pHat μ * xHat ν) =
      (α • xHat μ + β • pHat μ) * (α • xHat ν + β • pHat ν) := fun μ ν ↦ by
    simp only [Algebra.smul_def, map_pow, map_mul]; ring
  simp_rw [hq]

private lemma isSignedTSRPoissonAlgebra_bornDual {B : P →ₗ[ℝ] P →ₗ[ℝ] P}
    (hB : B.IsPoissonBracket) {σx σp γ : ℝ} {xHat pHat : Fin 4 → P} {M : Fin 4 → Fin 4 → P}
    (hTSR : IsSignedTSRPoissonAlgebra B σx σp γ xHat pHat M 1 1)
    (hMskew : ∀ μ ν, M ν μ = -M μ ν) :
    IsSignedTSRPoissonAlgebra B σp σx (-γ) pHat (fun μ ↦ -xHat μ) M 1 1 := by
  rcases (isSignedTSRPoissonAlgebra_def B σx σp γ xHat pHat M 1 1).mp hTSR with
    ⟨hMM, hMx, hMp, hxx, hpp, hxp⟩
  rw [isSignedTSRPoissonAlgebra_def]
  refine ⟨hMM, hMp, fun μ ν ρ ↦ ?_, hpp, fun μ ν ↦ ?_, fun μ ν ↦ ?_⟩
  · rw [map_neg, hMx μ ν ρ]; simp only [smul_neg, neg_sub, sub_neg_eq_add]; abel
  · rw [map_neg, map_neg, LinearMap.neg_apply, neg_neg, hxx μ ν]
  · rw [map_neg, hB.skew (pHat μ) (xHat ν), neg_neg, hxp ν μ, minkowskiMetric_symm ν μ, hMskew ν μ]
    simp only [mul_one, neg_mul, mul_neg, neg_neg, Algebra.smul_def, map_neg]
    ring

private lemma signed_tsrPoisson_jacobi_mul_xHat {B : P →ₗ[ℝ] P →ₗ[ℝ] P}
    (hB : B.IsPoissonBracket) {σx σp γ : ℝ} {xHat pHat : Fin 4 → P} {M : Fin 4 → Fin 4 → P}
    (hTSR : IsSignedTSRPoissonAlgebra B σx σp γ xHat pHat M 1 1)
    (hMdef : ∀ μ ν, M μ ν = xHat μ * pHat ν - xHat ν * pHat μ) :
    ∀ μ ν ρ : Fin 4, (γ ^ 2 - σx * σp) • (M μ ν * xHat ρ) = 0 := by
  intro μ ν ρ
  rcases (isSignedTSRPoissonAlgebra_def B σx σp γ xHat pHat M 1 1).mp hTSR with
    ⟨_, hMx, hMp, hxx, _, hxp⟩
  have hJ := hB.jacobi (xHat μ) (xHat ν) (pHat ρ)
  rw [hB.skew (pHat ρ) (xHat μ), hxp ν ρ, hxp μ ρ, hxx μ ν] at hJ
  simp only [mul_one, map_neg, map_sub, map_add, map_smul, hB.apply_one_right,
    hB.leibniz_right, smul_zero, zero_add] at hJ
  rw [hxx μ ν, hxx μ ρ, hxp μ ν, hxp μ ρ, hB.skew (xHat μ) (M ν ρ), hMx ν ρ μ,
    hxx ν μ, hxx ν ρ, hxp ν μ, hxp ν ρ, hB.skew (xHat ν) (M μ ρ), hMx μ ρ ν,
    hB.skew (pHat ρ) (M μ ν), hMp μ ν ρ] at hJ
  have h4 : (-(4 * (γ ^ 2 - σx * σp))) • (M μ ν * xHat ρ) = 0 := by
    rw [← hJ]
    simp only [mul_one, hMdef, minkowskiMetric_symm ν μ, minkowskiMetric_symm ρ μ,
      minkowskiMetric_symm ρ ν, Algebra.smul_def, map_neg, map_mul, map_sub, map_pow, map_ofNat]
    ring
  have h0 := congrArg ((-(4 : ℝ)⁻¹) • ·) h4
  rw [smul_smul, smul_zero] at h0
  have hc : -(4 : ℝ)⁻¹ * -(4 * (γ ^ 2 - σx * σp)) = γ ^ 2 - σx * σp := by ring
  rwa [hc] at h0

private lemma exists_fin4_ne_two (μ ν : Fin 4) : ∃ ρ : Fin 4, ρ ≠ μ ∧ ρ ≠ ν := by
  fin_cases μ <;> fin_cases ν <;> decide

/-- **Poisson Jacobi Parameter Constraint (`main.tex` line 301)**: in any Poisson algebra `(P, B)`
satisfying the Jacobi-consistent `(φ₁, φ₂) = (1, 1)` signed TSR Poisson algebra relations with
`M_{μν} = x̂_μ p̂_ν - x̂_ν p̂_μ`, the Jacobi identity forces `(γ² - σx σp) • M_{μν} = 0` for all
`μ, ν`. -/
theorem signed_tsrPoisson_jacobi_forces_sq {B : P →ₗ[ℝ] P →ₗ[ℝ] P}
    (hB : B.IsPoissonBracket) {σx σp γ : ℝ} {xHat pHat : Fin 4 → P} {M : Fin 4 → Fin 4 → P}
    (hTSR : IsSignedTSRPoissonAlgebra B σx σp γ xHat pHat M 1 1)
    (hMdef : ∀ μ ν, M μ ν = xHat μ * pHat ν - xHat ν * pHat μ) :
    ∀ μ ν : Fin 4, (γ ^ 2 - σx * σp) • M μ ν = 0 := by
  have hMskew : ∀ μ ν, M ν μ = -M μ ν := fun μ ν ↦ by rw [hMdef ν μ, hMdef μ ν]; ring
  have hMdiag : ∀ μ, M μ μ = 0 := fun μ ↦ by rw [hMdef μ μ, sub_self]
  have hMx : ∀ μ ν ρ : Fin 4, (γ ^ 2 - σx * σp) • (M μ ν * xHat ρ) = 0 :=
    signed_tsrPoisson_jacobi_mul_xHat hB hTSR hMdef
  have hMp : ∀ μ ν ρ : Fin 4, (γ ^ 2 - σx * σp) • (M μ ν * pHat ρ) = 0 := by
    have hDual := isSignedTSRPoissonAlgebra_bornDual hB hTSR hMskew
    have hMdef' : ∀ μ ν, M μ ν = pHat μ * (-xHat ν) - pHat ν * (-xHat μ) := fun μ ν ↦ by
      rw [hMdef μ ν]; ring
    intro μ ν ρ
    have h := signed_tsrPoisson_jacobi_mul_xHat hB hDual hMdef' μ ν ρ
    have hc : (-γ) ^ 2 - σp * σx = γ ^ 2 - σx * σp := by ring
    rwa [hc] at h
  rcases (isSignedTSRPoissonAlgebra_def B σx σp γ xHat pHat M 1 1).mp hTSR with
    ⟨_, _, hMpb, _, _, hxp⟩
  intro μ ν
  by_cases hμν : μ = ν
  · subst hμν; rw [hMdiag μ, smul_zero]
  · rcases exists_fin4_ne_two μ ν with ⟨ρ, hρμ, hρν⟩
    set c : ℝ := γ ^ 2 - σx * σp
    have h0 : B (pHat ρ) (c • (M μ ν * xHat ρ)) = 0 := by rw [hMx μ ν ρ, map_zero]
    rw [map_smul, hB.leibniz_right, hB.skew (pHat ρ) (M μ ν), hMpb μ ν ρ,
      minkowskiMetric_of_ne hρμ.symm, minkowskiMetric_of_ne hρν.symm,
      zero_smul, zero_smul, sub_self, neg_zero, zero_mul, zero_add,
      hB.skew (pHat ρ) (xHat ρ), hxp ρ ρ, hMdiag ρ, minkowskiMetric_self,
      mul_one, smul_zero, sub_zero, mul_neg, smul_neg, neg_eq_zero] at h0
    have hxx0 : c • (M μ ν * (σp • (xHat ρ * xHat ρ))) = 0 := by
      calc c • (M μ ν * (σp • (xHat ρ * xHat ρ)))
          = σp • ((c • (M μ ν * xHat ρ)) * xHat ρ) := by
              simp only [Algebra.smul_def]; ring
        _ = 0 := by rw [hMx μ ν ρ, zero_mul, smul_zero]
    have hpp0 : c • (M μ ν * (σx • (pHat ρ * pHat ρ))) = 0 := by
      calc c • (M μ ν * (σx • (pHat ρ * pHat ρ)))
          = σx • ((c • (M μ ν * pHat ρ)) * pHat ρ) := by
              simp only [Algebra.smul_def]; ring
        _ = 0 := by rw [hMp μ ν ρ, zero_mul, smul_zero]
    have hxp0 : c • (M μ ν * (γ • (xHat ρ * pHat ρ + pHat ρ * xHat ρ))) = 0 := by
      calc c • (M μ ν * (γ • (xHat ρ * pHat ρ + pHat ρ * xHat ρ)))
          = (2 * γ) • ((c • (M μ ν * xHat ρ)) * pHat ρ) := by
              simp only [Algebra.smul_def, map_mul, map_ofNat]; ring
        _ = 0 := by rw [hMx μ ν ρ, zero_mul, smul_zero]
    rw [mul_add, mul_add, mul_add, smul_add, smul_add, smul_add,
      hxx0, hpp0, hxp0, add_zero, add_zero, add_zero,
      mul_smul_comm, mul_one, smul_comm c (minkowskiSign ρ)] at h0
    have h1 := congrArg (minkowskiSign ρ • ·) h0
    rw [← mul_smul, minkowskiSign_mul_self, one_smul, smul_zero] at h1
    exact h1

/-- **Poisson Opposite-Sign Impossibility (`main.tex` line 301)**: if `σx * σp < 0` and some
Lorentz generator `M_{μ₀ ν₀} = x̂_{μ₀} p̂_{ν₀} - x̂_{ν₀} p̂_{μ₀}` is nonzero, no real coupling
`γ : ℝ` can satisfy the Jacobi-consistent `(φ₁, φ₂) = (1, 1)` signed TSR Poisson algebra
relations. -/
theorem signed_tsrPoisson_opposite_sign_false {B : P →ₗ[ℝ] P →ₗ[ℝ] P}
    (hB : B.IsPoissonBracket) {σx σp γ : ℝ} (hopp : σx * σp < 0)
    {xHat pHat : Fin 4 → P} {M : Fin 4 → Fin 4 → P}
    (hMdef : ∀ μ ν, M μ ν = xHat μ * pHat ν - xHat ν * pHat μ)
    {μ₀ ν₀ : Fin 4} (hMne : M μ₀ ν₀ ≠ 0) :
    ¬ IsSignedTSRPoissonAlgebra B σx σp γ xHat pHat M 1 1 := by
  intro hTSR
  have hM := signed_tsrPoisson_jacobi_forces_sq hB hTSR hMdef μ₀ ν₀
  have hsc : γ ^ 2 - σx * σp ≠ 0 := by nlinarith [sq_nonneg γ]
  have h0 := congrArg ((γ ^ 2 - σx * σp)⁻¹ • ·) hM
  rw [inv_smul_smul₀ hsc, smul_zero] at h0
  exact hMne h0

private lemma smoothPhaseFun_ext_of_mem {Ω : Set PhaseSpace} {F G : SmoothPhaseFun Ω}
    (h : ∀ w ∈ Ω, F w = G w) : F = G := by
  ext w; by_cases hw : w ∈ Ω
  · exact h w hw
  · rw [F.eq_zero_of_not_mem hw, G.eq_zero_of_not_mem hw]

private lemma canonicalPoissonBracket_eq_of_mem {Ω : Set PhaseSpace} (hΩ : IsOpen Ω)
    {F G H : SmoothPhaseFun Ω} {f g : PhaseSpace → ℝ}
    (hf : ∀ w ∈ Ω, F w = f w) (hg : ∀ w ∈ Ω, G w = g w)
    (hfg : ∀ w ∈ Ω, pointwisePoisson f g w = H w) : canonicalPoissonBracket Ω hΩ F G = H :=
  smoothPhaseFun_ext_of_mem fun w hw ↦ by
    rw [canonicalPoissonBracket_apply_of_mem Ω hΩ _ _ hw, ← hfg w hw]
    simp_rw [pointwisePoisson_def, partialX_def, partialP_def,
      (Filter.eventuallyEq_of_mem (hΩ.mem_nhds hw) hf).fderiv_eq,
      (Filter.eventuallyEq_of_mem (hΩ.mem_nhds hw) hg).fderiv_eq]

/-- Classical negative-parameter Poisson realization (`σx = -b², σp = -a², γ = -a b`) for
`φ₁ = φ₂ = 1` on `PhaseSpace`: choosing `x̂_μ = x_μ - b² (x · p) p_μ` and `p̂_μ = p_μ - (a/b) x̂_μ`
gives a smooth `IsSignedTSRPoissonAlgebra` realization on any open `Ω ⊆ PhaseSpace` (`b ≠ 0`). -/
theorem signed_neg_tsr_poisson_realization {Ω : Set PhaseSpace} (hΩ : IsOpen Ω)
    {a b : ℝ} (hb : b ≠ 0) :
    let xHat : Fin 4 → SmoothPhaseFun Ω := fun μ ↦
      SmoothPhaseFun.ofContDiffOn
        (fun w ↦ w.1 μ - b ^ 2 * minkowskiDot w.1 w.2 * w.2 μ)
        ((((ContinuousLinearMap.proj (R := ℝ) (ι := Fin 4) (φ := fun _ ↦ ℝ) μ).comp
          (ContinuousLinearMap.fst ℝ Spacetime Spacetime)).contDiff.sub
          (((contDiff_const (c := b ^ 2)).mul contDiff_minkowskiDot).mul
            ((ContinuousLinearMap.proj (R := ℝ) (ι := Fin 4) (φ := fun _ ↦ ℝ) μ).comp
              (ContinuousLinearMap.snd ℝ Spacetime Spacetime)).contDiff)).contDiffOn)
    let pHat : Fin 4 → SmoothPhaseFun Ω := fun μ ↦
      coordP Ω μ - (a / b) • xHat μ
    IsSignedTSRPoissonAlgebra (canonicalPoissonBracket Ω hΩ) (-b ^ 2) (-a ^ 2) (-a * b)
      xHat pHat (lorentzPhaseGen Ω) 1 1 := by
  intro xHat pHat
  have hx_val : ∀ μ (w : PhaseSpace), w ∈ Ω →
      xHat μ w = w.1 μ - b ^ 2 * minkowskiDot w.1 w.2 * w.2 μ := fun μ w hw ↦ by
    dsimp only [xHat]; exact SmoothPhaseFun.ofContDiffOn_apply_of_mem _ hw
  have hp_val : ∀ μ (w : PhaseSpace), w ∈ Ω →
      pHat μ w = w.2 μ - (a / b) * (w.1 μ - b ^ 2 * minkowskiDot w.1 w.2 * w.2 μ) :=
    fun μ w hw ↦ by
      simp only [pHat, SmoothPhaseFun.sub_apply, SmoothPhaseFun.smul_apply,
        coordP_apply_of_mem μ hw, hx_val μ w hw]
  let gFun : ℝ × ℝ × ℝ → ℝ := fun q ↦ -q.2.2
  have hdg : ∀ q : ℝ × ℝ × ℝ, DifferentiableAt ℝ gFun q := fun _ ↦
    ((ContinuousLinearMap.snd ℝ ℝ ℝ).comp
      (ContinuousLinearMap.snd ℝ ℝ (ℝ × ℝ))).differentiableAt.neg
  have hx_ans : ∀ μ (w : PhaseSpace),
      w.1 μ - b ^ 2 * minkowskiDot w.1 w.2 * w.2 μ =
        ansatzX 1 b (fun _ ↦ 1) gFun μ w := fun μ w ↦ by
    rw [ansatzX_def, phaseInvMap_def, phaseZ_def]; dsimp only [gFun]; field_simp; ring
  have hM := fun μ ν (w : PhaseSpace) (hw : w ∈ Ω) ↦ lorentzPhaseGen_apply_of_mem μ ν hw
  have hX (μ) (w) (hw : w ∈ Ω) := hx_val μ w hw
  have hP (μ) (w) (hw : w ∈ Ω) := hp_val μ w hw
  have hd_id : ∀ μ, Differentiable ℝ
      (fun w : PhaseSpace ↦ w.1 μ - b ^ 2 * minkowskiDot w.1 w.2 * w.2 μ) :=
    fun μ ↦ (((ContinuousLinearMap.proj (R := ℝ) (ι := Fin 4) (φ := fun _ ↦ ℝ) μ).comp
      (ContinuousLinearMap.fst ℝ Spacetime Spacetime)).contDiff.sub
        (((contDiff_const (c := b ^ 2)).mul contDiff_minkowskiDot).mul
          ((ContinuousLinearMap.proj (R := ℝ) (ι := Fin 4) (φ := fun _ ↦ ℝ) μ).comp
            (ContinuousLinearMap.snd ℝ Spacetime Spacetime)).contDiff)).differentiable (by simp)
  have hMx : ∀ μ ν ρ w,
      pointwisePoisson (fun y : PhaseSpace ↦ lorentzTensor y.1 y.2 μ ν)
        (fun y ↦ y.1 ρ - b ^ 2 * minkowskiDot y.1 y.2 * y.2 ρ) w =
      minkowskiMetric μ ρ * (w.1 ν - b ^ 2 * minkowskiDot w.1 w.2 * w.2 ν) -
        minkowskiMetric ν ρ * (w.1 μ - b ^ 2 * minkowskiDot w.1 w.2 * w.2 μ) := by
    intro μ ν ρ w
    rw [funext (hx_ans ρ), pointwisePoisson_lorentzTensor_ansatzX 1 b
      (differentiableAt_const 1) (hdg _)]
    simp only [← hx_ans]
  have hxx_pw : ∀ μ ν w,
      pointwisePoisson (fun y ↦ y.1 μ - b ^ 2 * minkowskiDot y.1 y.2 * y.2 μ)
        (fun y ↦ y.1 ν - b ^ 2 * minkowskiDot y.1 y.2 * y.2 ν) w =
      -b ^ 2 * lorentzTensor w.1 w.2 μ ν := by
    intro μ ν w
    rw [funext (hx_ans μ), funext (hx_ans ν),
      pointwisePoisson_ansatzX_ansatzX one_ne_zero (differentiableAt_const 1) (hdg _)]
    have hpde : tsrPde1LHS (fun _ ↦ (1 : ℝ)) gFun (phaseInvMap 1 b w) = -1 := by
      have d1 : HasFDerivAt (fun _ : ℝ × ℝ × ℝ ↦ (1 : ℝ)) (0 : (ℝ × ℝ × ℝ) →L[ℝ] ℝ)
          (phaseInvMap 1 b w) := hasFDerivAt_const 1 _
      have d2 : HasFDerivAt gFun
          (-(ContinuousLinearMap.snd ℝ ℝ ℝ).comp (ContinuousLinearMap.snd ℝ ℝ (ℝ × ℝ)))
          (phaseInvMap 1 b w) :=
        ((ContinuousLinearMap.snd ℝ ℝ ℝ).comp
          (ContinuousLinearMap.snd ℝ ℝ (ℝ × ℝ))).hasFDerivAt.neg
      have hu1 : du (fun _ ↦ (1 : ℝ)) (phaseInvMap 1 b w) = 0 := by rw [du_def, d1.fderiv]; simp
      have dv1 : dv (fun _ ↦ (1 : ℝ)) (phaseInvMap 1 b w) = 0 := by rw [dv_def, d1.fderiv]; simp
      have dz1 : dz (fun _ ↦ (1 : ℝ)) (phaseInvMap 1 b w) = 0 := by rw [dz_def, d1.fderiv]; simp
      have hu2 : du gFun (phaseInvMap 1 b w) = 0 := by rw [du_def, d2.fderiv]; simp
      have dv2 : dv gFun (phaseInvMap 1 b w) = 0 := by rw [dv_def, d2.fderiv]; simp
      have dz2 : dz gFun (phaseInvMap 1 b w) = -1 := by rw [dz_def, d2.fderiv]; simp
      rw [tsrPde1LHS_eq, invBracket0_def, hu1, dv1, dz1, hu2, dv2, dz2]; ring
    rw [hpde]; ring
  have hxp_coord : ∀ μ ν w,
      pointwisePoisson (fun y ↦ y.1 μ - b ^ 2 * minkowskiDot y.1 y.2 * y.2 μ)
        (fun y : PhaseSpace ↦ y.2 ν) w =
      minkowskiMetric μ ν - b ^ 2 * w.2 μ * w.2 ν := by
    intro μ ν w
    have hL1 : HasFDerivAt (fun y : PhaseSpace ↦ y.1 μ)
        ((ContinuousLinearMap.proj (R := ℝ) (ι := Fin 4) (φ := fun _ ↦ ℝ) μ).comp
          (ContinuousLinearMap.fst ℝ Spacetime Spacetime)) w :=
      ((ContinuousLinearMap.proj (R := ℝ) (ι := Fin 4) (φ := fun _ ↦ ℝ) μ).comp
        (ContinuousLinearMap.fst ℝ Spacetime Spacetime)).hasFDerivAt
    have hL2 : HasFDerivAt (fun y : PhaseSpace ↦ y.2 μ)
        ((ContinuousLinearMap.proj (R := ℝ) (ι := Fin 4) (φ := fun _ ↦ ℝ) μ).comp
          (ContinuousLinearMap.snd ℝ Spacetime Spacetime)) w :=
      ((ContinuousLinearMap.proj (R := ℝ) (ι := Fin 4) (φ := fun _ ↦ ℝ) μ).comp
        (ContinuousLinearMap.snd ℝ Spacetime Spacetime)).hasFDerivAt
    have hL3 : HasFDerivAt (fun y : PhaseSpace ↦ y.2 ν)
        ((ContinuousLinearMap.proj (R := ℝ) (ι := Fin 4) (φ := fun _ ↦ ℝ) ν).comp
          (ContinuousLinearMap.snd ℝ Spacetime Spacetime)) w :=
      ((ContinuousLinearMap.proj (R := ℝ) (ι := Fin 4) (φ := fun _ ↦ ℝ) ν).comp
        (ContinuousLinearMap.snd ℝ Spacetime Spacetime)).hasFDerivAt
    have h1 : DifferentiableAt ℝ (fun y : PhaseSpace ↦ y.1 μ) w := hL1.differentiableAt
    have hdot : DifferentiableAt ℝ (fun y : PhaseSpace ↦ minkowskiDot y.1 y.2) w :=
      contDiff_minkowskiDot.differentiable (by simp) w
    rw [show (fun y : PhaseSpace ↦ y.1 μ - b ^ 2 * minkowskiDot y.1 y.2 * y.2 μ) =
        fun y ↦ y.1 μ + (-(b ^ 2) * minkowskiDot y.1 y.2) * y.2 μ from funext fun y ↦ by ring]
    have h5 : DifferentiableAt ℝ (fun y : PhaseSpace ↦ -(b ^ 2) * minkowskiDot y.1 y.2) w :=
      ((contDiff_const (c := -(b ^ 2))).mul contDiff_minkowskiDot).differentiable (by simp) w
    have h6 : DifferentiableAt ℝ (fun y : PhaseSpace ↦ y.2 μ) w := hL2.differentiableAt
    have h4 :
        DifferentiableAt ℝ (fun y : PhaseSpace ↦ (-(b ^ 2) * minkowskiDot y.1 y.2) * y.2 μ) w :=
      (((contDiff_const (c := -(b ^ 2))).mul contDiff_minkowskiDot).mul
        ((ContinuousLinearMap.proj (R := ℝ) (ι := Fin 4) (φ := fun _ ↦ ℝ) μ).comp
          (ContinuousLinearMap.snd ℝ Spacetime Spacetime)).contDiff).differentiable (by simp) w
    have hxp1 : pointwisePoisson (fun y : PhaseSpace ↦ y.1 μ) (fun y : PhaseSpace ↦ y.2 ν) w =
        minkowskiMetric μ ν := by
      have hpX : ∀ ρ : Fin 4, partialX ρ (fun y : PhaseSpace ↦ y.1 μ) w =
          if μ = ρ then 1 else 0 := fun ρ ↦ by
        rw [HasFDerivAt.partialX hL1 ρ]; simp [Pi.single_apply]
      have hp2 : ∀ ρ : Fin 4, partialP ρ (fun y : PhaseSpace ↦ y.1 μ) w = 0 := fun ρ ↦ by
        rw [HasFDerivAt.partialP hL1 ρ]; rfl
      have hq1 : ∀ ρ : Fin 4, partialX ρ (fun y : PhaseSpace ↦ y.2 ν) w = 0 := fun ρ ↦ by
        rw [HasFDerivAt.partialX hL3 ρ]; rfl
      have hq2 : ∀ ρ : Fin 4, partialP ρ (fun y : PhaseSpace ↦ y.2 ν) w =
          if ν = ρ then 1 else 0 := fun ρ ↦ by
        rw [HasFDerivAt.partialP hL3 ρ]; simp [Pi.single_apply]
      rw [pointwisePoisson_def]
      simp_rw [hpX, hq1, hq2, hp2, mul_zero, sub_zero]
      rw [minkowskiMetric_def]
      fin_cases μ <;> fin_cases ν <;> simp
    have hpp0 : pointwisePoisson (fun y : PhaseSpace ↦ y.2 μ) (fun y : PhaseSpace ↦ y.2 ν) w =
        0 := by
      have hq1 : ∀ ρ : Fin 4, partialX ρ (fun y : PhaseSpace ↦ y.2 μ) w = 0 := fun ρ ↦ by
        rw [HasFDerivAt.partialX hL2 ρ]; rfl
      have hq2 : ∀ ρ : Fin 4, partialX ρ (fun y : PhaseSpace ↦ y.2 ν) w = 0 := fun ρ ↦ by
        rw [HasFDerivAt.partialX hL3 ρ]; rfl
      rw [pointwisePoisson_def]
      simp_rw [hq1, hq2, zero_mul, mul_zero, sub_self, mul_zero, Finset.sum_const_zero]
    rw [pointwisePoisson_add_left h1 h4, hxp1,
      pointwisePoisson_mul_left h5 h6, hpp0,
      pointwisePoisson_smul_left (-(b ^ 2)) hdot]
    have hdp : pointwisePoisson (fun y : PhaseSpace ↦ minkowskiDot y.1 y.2)
        (fun y : PhaseSpace ↦ y.2 ν) w = w.2 ν := by
      have heqdot : (fun y : PhaseSpace ↦ minkowskiDot y.1 y.2) =
          fun y ↦ (1 / (1 * 1)) * (fun q : ℝ × ℝ × ℝ ↦ q.2.2) (phaseInvMap 1 1 y) := by
        ext y; rw [phaseInvMap_def, phaseZ_def]; simp
      have hd_q22 : HasFDerivAt (fun q : ℝ × ℝ × ℝ ↦ q.2.2)
          ((ContinuousLinearMap.snd ℝ ℝ ℝ).comp (ContinuousLinearMap.snd ℝ ℝ (ℝ × ℝ)))
          (phaseInvMap 1 1 w) :=
        ((ContinuousLinearMap.snd ℝ ℝ ℝ).comp
          (ContinuousLinearMap.snd ℝ ℝ (ℝ × ℝ))).hasFDerivAt
      have hd_comp : DifferentiableAt ℝ
          (fun y : PhaseSpace ↦ (fun q : ℝ × ℝ × ℝ ↦ q.2.2) (phaseInvMap 1 1 y)) w := by
        have heq1 : (fun y : PhaseSpace ↦ (fun q : ℝ × ℝ × ℝ ↦ q.2.2) (phaseInvMap 1 1 y)) =
            fun y ↦ (1 * 1) * minkowskiDot y.1 y.2 := by
          ext y; rw [phaseInvMap_def, phaseZ_def]
        rw [heq1]
        exact ((contDiff_const (c := (1 : ℝ) * 1)).mul contDiff_minkowskiDot).differentiable
          (by simp) w
      rw [heqdot, pointwisePoisson_smul_left (1 / (1 * 1)) hd_comp]
      rw [pointwisePoisson_comp_phaseInvMap_coordP 1 1 hd_q22.differentiableAt ν]
      have dz : dz (fun q : ℝ × ℝ × ℝ ↦ q.2.2) (phaseInvMap 1 1 w) = 1 := by
        rw [dz_def, hd_q22.fderiv]; simp
      have dv : dv (fun q : ℝ × ℝ × ℝ ↦ q.2.2) (phaseInvMap 1 1 w) = 0 := by
        rw [dv_def, hd_q22.fderiv]; simp
      rw [dz, dv]; ring
    rw [hdp]; ring
  rw [isSignedTSRPoissonAlgebra_def]
  refine ⟨canonicalPoissonBracket_lorentzPhaseGen Ω hΩ,
    fun μ ν ρ ↦ canonicalPoissonBracket_eq_of_mem hΩ (hM μ ν) (hX ρ) fun w hw ↦ by
      rw [hMx μ ν ρ w, ← hX ν w hw, ← hX μ w hw]; rfl,
    fun μ ν ρ ↦ ?_,
    fun μ ν ↦ canonicalPoissonBracket_eq_of_mem hΩ (hX μ) (hX ν) fun w hw ↦ by
      rw [hxx_pw μ ν w]; change _ = (-b ^ 2) * (lorentzPhaseGen Ω μ ν) w
      rw [lorentzPhaseGen_apply_of_mem μ ν hw],
    fun μ ν ↦ ?_,
    fun μ ν ↦ ?_⟩
  · have hMx' : canonicalPoissonBracket Ω hΩ (lorentzPhaseGen Ω μ ν) (xHat ρ) =
        minkowskiMetric μ ρ • xHat ν - minkowskiMetric ν ρ • xHat μ :=
      canonicalPoissonBracket_eq_of_mem hΩ (hM μ ν) (hX ρ) fun w hw ↦ by
        rw [hMx μ ν ρ w, ← hX ν w hw, ← hX μ w hw]; rfl
    have hMp0 := canonicalPoissonBracket_lorentzPhaseGen_coordP Ω hΩ μ ν ρ
    dsimp only [pHat]
    rw [map_sub, map_smul, hMp0, hMx']
    simp only [smul_sub, smul_smul, mul_comm (a / b)]; abel
  · dsimp only [pHat]
    have hxx : canonicalPoissonBracket Ω hΩ (xHat μ) (xHat ν) = (-b ^ 2) • lorentzPhaseGen Ω μ ν :=
      canonicalPoissonBracket_eq_of_mem hΩ (hX μ) (hX ν) fun w hw ↦ by
        rw [hxx_pw μ ν w]; change _ = (-b ^ 2) * (lorentzPhaseGen Ω μ ν) w
        rw [lorentzPhaseGen_apply_of_mem μ ν hw]
    have hxp : canonicalPoissonBracket Ω hΩ (xHat μ) (coordP Ω ν) =
        canonicalPoissonBracket Ω hΩ (xHat ν) (coordP Ω μ) := by
      ext w
      by_cases hw : w ∈ Ω
      · have hx₁ := (Filter.eventuallyEq_of_mem (hΩ.mem_nhds hw) (hX μ)).fderiv_eq (𝕜 := ℝ)
        have hp₁ := (Filter.eventuallyEq_of_mem (hΩ.mem_nhds hw)
          fun y hy ↦ coordP_apply_of_mem ν hy).fderiv_eq (𝕜 := ℝ)
        have hx₂ := (Filter.eventuallyEq_of_mem (hΩ.mem_nhds hw) (hX ν)).fderiv_eq (𝕜 := ℝ)
        have hp₂ := (Filter.eventuallyEq_of_mem (hΩ.mem_nhds hw)
          fun y hy ↦ coordP_apply_of_mem μ hy).fderiv_eq (𝕜 := ℝ)
        have hl : canonicalPoissonBracket Ω hΩ (xHat μ) (coordP Ω ν) w =
            minkowskiMetric μ ν - b ^ 2 * w.2 μ * w.2 ν := by
          rw [canonicalPoissonBracket_apply_of_mem Ω hΩ _ _ hw, ← hxp_coord μ ν w]
          simp_rw [pointwisePoisson_def, partialX_def, partialP_def, hx₁, hp₁]
        have hr : canonicalPoissonBracket Ω hΩ (xHat ν) (coordP Ω μ) w =
            minkowskiMetric ν μ - b ^ 2 * w.2 ν * w.2 μ := by
          rw [canonicalPoissonBracket_apply_of_mem Ω hΩ _ _ hw, ← hxp_coord ν μ w]
          simp_rw [pointwisePoisson_def, partialX_def, partialP_def, hx₂, hp₂]
        rw [hl, hr, minkowskiMetric_symm ν μ]; ring
      · rw [canonicalPoissonBracket_apply_of_notMem Ω hΩ _ _ hw,
          canonicalPoissonBracket_apply_of_notMem Ω hΩ _ _ hw]
    have hsub : ∀ f g h k : SmoothPhaseFun Ω,
        canonicalPoissonBracket Ω hΩ (f - g) (h - k) =
          canonicalPoissonBracket Ω hΩ f h - canonicalPoissonBracket Ω hΩ f k -
            (canonicalPoissonBracket Ω hΩ g h - canonicalPoissonBracket Ω hΩ g k) :=
      fun f g h k ↦ by
        rw [map_sub (canonicalPoissonBracket Ω hΩ), LinearMap.sub_apply, map_sub, map_sub]
    rw [hsub]
    simp only [map_smul, LinearMap.smul_apply, canonicalPoissonBracket_coordP_coordP, zero_sub,
      (isPoissonBracket_canonicalPoissonBracket Ω hΩ).skew (coordP Ω μ) (xHat ν), hxp, hxx]
    simp only [smul_neg, neg_neg, smul_smul]
    have hcoeff : (a / b) * (a / b * -b ^ 2) = -a ^ 2 := by field_simp [hb]
    rw [hcoeff, sub_sub_cancel]
  · refine canonicalPoissonBracket_eq_of_mem hΩ (hX μ) (hP ν) fun w hw ↦ ?_
    have h2 : DifferentiableAt ℝ (fun y : PhaseSpace ↦ y.2 ν) w :=
      ((ContinuousLinearMap.proj (R := ℝ) (ι := Fin 4) (φ := fun _ ↦ ℝ) ν).comp
        (ContinuousLinearMap.snd ℝ Spacetime Spacetime)).differentiableAt
    have hd_scaled : DifferentiableAt ℝ
        (fun y : PhaseSpace ↦ -(a / b) * (y.1 ν - b ^ 2 * minkowskiDot y.1 y.2 * y.2 ν)) w :=
      ((contDiff_const (c := -(a / b))).mul
        (((ContinuousLinearMap.proj (R := ℝ) (ι := Fin 4) (φ := fun _ ↦ ℝ) ν).comp
          (ContinuousLinearMap.fst ℝ Spacetime Spacetime)).contDiff.sub
          (((contDiff_const (c := b ^ 2)).mul contDiff_minkowskiDot).mul
            ((ContinuousLinearMap.proj (R := ℝ) (ι := Fin 4) (φ := fun _ ↦ ℝ) ν).comp
              (ContinuousLinearMap.snd ℝ Spacetime Spacetime)).contDiff))).differentiable
        (by simp) w
    rw [show (fun y : PhaseSpace ↦ y.2 ν - (a / b) * (y.1 ν -
      b ^ 2 * minkowskiDot y.1 y.2 * y.2 ν)) =
        fun y ↦ y.2 ν + (-(a / b)) * (y.1 ν - b ^ 2 * minkowskiDot y.1 y.2 * y.2 ν) from
      funext fun y ↦ by ring,
      pointwisePoisson_add_right h2 hd_scaled,
      pointwisePoisson_smul_right (-(a / b)) (hd_id ν w), hxp_coord μ ν w, hxx_pw μ ν w]
    change _ = (minkowskiMetric μ ν * (1 : SmoothPhaseFun Ω) w +
      ((-a ^ 2) * (xHat μ w * xHat ν w) + (-b ^ 2) * (pHat μ w * pHat ν w) +
        (-a * b) * (xHat μ w * pHat ν w + pHat μ w * xHat ν w)) * (1 : SmoothPhaseFun Ω) w -
      (-a * b) * (lorentzPhaseGen Ω μ ν) w)
    rw [SmoothPhaseFun.one_apply_of_mem hw, lorentzPhaseGen_apply_of_mem μ ν hw,
      hX μ w hw, hX ν w hw, hP μ w hw, hP ν w hw]
    field_simp [hb]; ring

private lemma lorentzPhaseGen_univ_01_ne_zero : lorentzPhaseGen Set.univ 0 1 ≠ 0 := by
  intro h
  let w : PhaseSpace := (![1, 0, 0, 0], ![0, 1, 0, 0])
  have hw := congrArg (fun F : SmoothPhaseFun Set.univ ↦ F w) h
  rw [lorentzPhaseGen_apply_of_mem 0 1 (Set.mem_univ w), lorentzTensor_def,
    SmoothPhaseFun.zero_apply] at hw
  norm_num [w] at hw

/-- Non-vacuity witness for `signed_tsrPoisson_jacobi_forces_sq` at negative same-sign parameters
`(σx, σp, γ) = (-1, -1, -1)` on `SmoothPhaseFun Set.univ`: exhibits smooth generators `(x̂, p̂)`
realizing `IsSignedTSRPoissonAlgebra ... (-1) (-1) (-1) x̂ p̂ M 1 1` with `M_{μν} = x̂_μ p̂_ν -
x̂_ν p̂_μ` and `M_{01} ≠ 0`. -/
theorem signed_tsrPoisson_jacobi_nonvacuous_neg :
    ∃ xHat pHat : Fin 4 → SmoothPhaseFun Set.univ,
      (canonicalPoissonBracket Set.univ isOpen_univ).IsPoissonBracket ∧
      IsSignedTSRPoissonAlgebra (canonicalPoissonBracket Set.univ isOpen_univ)
        (-1) (-1) (-1) xHat pHat (lorentzPhaseGen Set.univ) 1 1 ∧
      (∀ μ ν, lorentzPhaseGen Set.univ μ ν = xHat μ * pHat ν - xHat ν * pHat μ) ∧
      lorentzPhaseGen Set.univ 0 1 ≠ 0 := by
  have hR := signed_neg_tsr_poisson_realization isOpen_univ (a := 1) (b := 1) one_ne_zero
  dsimp only at hR
  refine ⟨_, _, isPoissonBracket_canonicalPoissonBracket Set.univ isOpen_univ, by simpa using hR,
    ?_, lorentzPhaseGen_univ_01_ne_zero⟩
  intro μ ν
  ext w
  simp only [SmoothPhaseFun.sub_apply, SmoothPhaseFun.mul_apply,
    lorentzPhaseGen_apply_of_mem μ ν (Set.mem_univ w), lorentzTensor_def,
    coordP_apply_of_mem _ (Set.mem_univ w),
    SmoothPhaseFun.ofContDiffOn_apply_of_mem _ (Set.mem_univ w)]
  ring

/-- Non-vacuity witness for `signed_tsrPoisson_jacobi_forces_sq` at positive same-sign parameters
`(σx, σp, γ) = (1, 1, 1)` on `SmoothPhaseFun Set.univ`: exhibits smooth generators `(x̂, p̂)`
realizing `IsSignedTSRPoissonAlgebra ... 1 1 1 x̂ p̂ M 1 1` with `M_{μν} = x̂_μ p̂_ν - x̂_ν p̂_μ`
and `M_{01} ≠ 0`. -/
theorem signed_tsrPoisson_jacobi_nonvacuous_pos :
    ∃ xHat pHat : Fin 4 → SmoothPhaseFun Set.univ,
      (canonicalPoissonBracket Set.univ isOpen_univ).IsPoissonBracket ∧
      IsSignedTSRPoissonAlgebra (canonicalPoissonBracket Set.univ isOpen_univ)
        1 1 1 xHat pHat (lorentzPhaseGen Set.univ) 1 1 ∧
      (∀ μ ν, lorentzPhaseGen Set.univ μ ν = xHat μ * pHat ν - xHat ν * pHat μ) ∧
      lorentzPhaseGen Set.univ 0 1 ≠ 0 := by
  let f : ℝ × ℝ × ℝ → ℝ := fun _ ↦ 1
  let g : ℝ × ℝ × ℝ → ℝ := fun q ↦ q.2.2
  let fT : ℝ × ℝ × ℝ → ℝ := fun q ↦ 1 - q.2.2
  let gT : ℝ × ℝ × ℝ → ℝ := fun _ ↦ -1
  have hProjZ : ContDiff ℝ ⊤ g :=
    ((ContinuousLinearMap.snd ℝ ℝ ℝ).comp (ContinuousLinearMap.snd ℝ ℝ (ℝ × ℝ))).contDiff
  have hf : ContDiffOn ℝ ⊤ f Set.univ := contDiffOn_const
  have hg : ContDiffOn ℝ ⊤ g Set.univ := hProjZ.contDiffOn
  have hfT : ContDiffOn ℝ ⊤ fT Set.univ := contDiffOn_const.sub hProjZ.contDiffOn
  have hgT : ContDiffOn ℝ ⊤ gT Set.univ := contDiffOn_const
  have hMaps : ∀ w ∈ (Set.univ : Set PhaseSpace), phaseInvMap 1 1 w ∈ (Set.univ : Set _) :=
    fun _ _ ↦ Set.mem_univ _
  have hAlg := ansatz_isTSRPoissonAlgebra isOpen_univ isOpen_univ one_ne_zero one_ne_zero hMaps
    hf hg hfT hgT 1 1 fun w _ ↦ by
      set q := phaseInvMap 1 1 w
      have d1 : HasFDerivAt f (0 : (ℝ × ℝ × ℝ) →L[ℝ] ℝ) q := hasFDerivAt_const 1 q
      have d2 : HasFDerivAt g
          ((ContinuousLinearMap.snd ℝ ℝ ℝ).comp (ContinuousLinearMap.snd ℝ ℝ (ℝ × ℝ))) q :=
        ((ContinuousLinearMap.snd ℝ ℝ ℝ).comp
          (ContinuousLinearMap.snd ℝ ℝ (ℝ × ℝ))).hasFDerivAt
      have d3 : HasFDerivAt fT
          (0 - ((ContinuousLinearMap.snd ℝ ℝ ℝ).comp (ContinuousLinearMap.snd ℝ ℝ (ℝ × ℝ)))) q :=
        (hasFDerivAt_const (1 : ℝ) q).sub d2
      have d4 : HasFDerivAt gT (0 : (ℝ × ℝ × ℝ) →L[ℝ] ℝ) q := hasFDerivAt_const (-1 : ℝ) q
      have huf : du f q = 0 := by rw [du_def, d1.fderiv]; simp
      have hvf : dv f q = 0 := by rw [dv_def, d1.fderiv]; simp
      have hzf : dz f q = 0 := by rw [dz_def, d1.fderiv]; simp
      have hug : du g q = 0 := by rw [du_def, d2.fderiv]; simp
      have hvg : dv g q = 0 := by rw [dv_def, d2.fderiv]; simp
      have hzg : dz g q = 1 := by rw [dz_def, d2.fderiv]; simp
      have hufT : du fT q = 0 := by rw [du_def, d3.fderiv]; simp
      have hvfT : dv fT q = 0 := by rw [dv_def, d3.fderiv]; simp
      have hzfT : dz fT q = -1 := by rw [dz_def, d3.fderiv]; simp
      have hugT : du gT q = 0 := by rw [du_def, d4.fderiv]; simp
      have hvgT : dv gT q = 0 := by rw [dv_def, d4.fderiv]; simp
      have hzgT : dz gT q = 0 := by rw [dz_def, d4.fderiv]; simp
      rw [isTSRPdeAt_def, SmoothPhaseFun.one_apply_of_mem (Set.mem_univ w)]
      refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
      · change -2 * f q * du f q - 2 * g q * dv g q + invBracket0 f g q +
            f q * dz g q + g q * dz f q = 1
        simp [invBracket0_def, f, g, huf, hvf, hzf, hug, hvg, hzg]
      · change -2 * fT q * dv fT q - 2 * gT q * du gT q - invBracket0 fT gT q +
            fT q * dz gT q + gT q * dz fT q = 1
        simp [invBracket0_def, fT, gT, hufT, hvfT, hzfT, hugT, hvgT, hzgT]
      · change f q * fT q - g q * gT q = 1
        simp [f, g, fT, gT]
      · change 2 * fT q * dv f q - 2 * g q * dv gT q + invBracket0 f gT q +
            f q * dz gT q - gT q * dz f q = (f q + gT q) ^ 2 * 1
        simp [invBracket0_def, f, g, fT, gT, huf, hvf, hzf, hugT, hvgT, hzgT]
      · change 2 * f q * du fT q - 2 * gT q * du g q - invBracket0 fT g q +
            fT q * dz g q - g q * dz fT q = (fT q + g q) ^ 2 * 1
        simp [invBracket0_def, f, g, fT, gT, hug, hvg, hzg, hufT, hvfT, hzfT]
      · change -2 * gT q * du f q - 2 * g q * dv fT q + invBracket0 f fT q +
            f q * dz fT q + fT q * dz f q = (f q + gT q) * (fT q + g q) * 1 - 1
        simp [invBracket0_def, f, g, fT, gT, huf, hvf, hzf, hufT, hvfT, hzfT]
      · change 2 * f q * du gT q + 2 * fT q * dv g q + invBracket0 g gT q -
            g q * dz gT q - gT q * dz g q = (f q + gT q) * (fT q + g q) * 1 + 1
        simp [invBracket0_def, f, g, fT, gT, hug, hvg, hzg, hugT, hvgT, hzgT]
  refine ⟨ansatzXFun Set.univ 1 1 hMaps hf hg, ansatzPFun Set.univ 1 1 hMaps hfT hgT,
    isPoissonBracket_canonicalPoissonBracket Set.univ isOpen_univ, ?_, ?_,
    lorentzPhaseGen_univ_01_ne_zero⟩
  · have hS := (isSignedTSRPoissonAlgebra_pos_iff (canonicalPoissonBracket Set.univ isOpen_univ)
      1 1 (ansatzXFun Set.univ 1 1 hMaps hf hg) (ansatzPFun Set.univ 1 1 hMaps hfT hgT)
      (lorentzPhaseGen Set.univ) 1 1).mpr hAlg
    simpa using hS
  · intro μ ν
    ext w
    simp only [SmoothPhaseFun.sub_apply, SmoothPhaseFun.mul_apply,
      lorentzPhaseGen_apply_of_mem μ ν (Set.mem_univ w), lorentzTensor_def,
      ansatzXFun_apply_of_mem hMaps hf hg _ (Set.mem_univ w),
      ansatzPFun_apply_of_mem hMaps hfT hgT _ (Set.mem_univ w),
      ansatzX_def, ansatzP_def, f, g, fT, gT]
    ring

end SignedPoisson

end Papers.arxiv_2407_10616

end
