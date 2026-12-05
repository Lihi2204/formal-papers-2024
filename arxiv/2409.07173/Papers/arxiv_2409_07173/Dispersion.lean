module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: R. G. Edge, E. Paul, K. H. Madine, D. J.
   Colquitt, T. A. Starkey, G. J. Chaplain, "Discrete Euler-Bernoulli Beam Lattices with Beyond
   Nearest Connections", arXiv:2409.07173 (v1), https://arxiv.org/abs/2409.07173. Original paper
   copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.Calculus.Deriv.Mul
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
public import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
public import «Papers».arxiv_2409_07173.BeamStiffness
import Mathlib.Tactic.FieldSimp

/-!
# Floquet-Bloch Dispersion Relation and Zero Group Velocity Condition

This module formalizes the reciprocal-space equations of motion, the dynamic stiffness matrix
`G(P, μ, ω, k)`, the generalised dispersion polynomial `σ(P, μ, ω, k) = det G`, the non-negativity
and explicit formulas for the two dispersion branches `ω±²(k)`, and the zero group velocity (ZGV)
derivative condition for a 1D discrete Euler-Bernoulli lattice with arbitrary
beyond-nearest-neighbour couplings `P : Finset ℕ`.

## Main declarations

- `Papers.«arxiv-2409.07173».latticeAlpha`, `Papers.«arxiv-2409.07173».latticeBeta`,
  `Papers.«arxiv-2409.07173».latticeGammaReal`, `Papers.«arxiv-2409.07173».latticeGamma`:
  reciprocal-space trigonometric lattice sums `α(k)`, `β(k)`, `γ(k)`.
- `Papers.«arxiv-2409.07173».dynamicMatrix`: reciprocal-space `2 × 2` dynamic stiffness matrix
  `G(P, μ, ω, k)`.
- `Papers.«arxiv-2409.07173».dispersionPoly`: generalised dispersion polynomial `σ(P, μ, ω, k)`.
- `Papers.«arxiv-2409.07173».det_dynamicMatrix_eq_dispersionPoly`: proof that
  `det G(P, μ, ω, k) = σ(P, μ, ω, k)`.
- `Papers.«arxiv-2409.07173».dispersionBranchSqPlus`,
  `Papers.«arxiv-2409.07173».dispersionBranchSqMinus`: upper and lower squared dispersion
  branches `ω±²(k)` together with non-negativity (`dispersionBranchSqMinus_nonneg`) and ZGV
  characterization (`zgv_branchPlus_iff`, `zgv_branchMinus_iff`).

## Source correspondence

- `ArXiv.tex` (`arXiv:2409.07173v1`), Section II
  (`\label{Sec: Theory}`, Eqs. (9)–(13), `\label{Eq: Fourier Space EOM}`,
  `\label{Eq: 1D Dispersion}`) and Section III (`\label{Sec: Results}`, Eq. (14),
  `\label{Eq: Vg=0}`).
-/

public section

namespace Papers.arxiv_2409_07173

open Complex Matrix

/-- Reciprocal-space translational coupling sum `α(k) = ∑_{p ∈ P} p⁻³ (1 - cos(k p))`. -/
noncomputable def latticeAlpha (P : Finset ℕ) (k : ℝ) : ℝ :=
  ∑ p ∈ P, (p : ℝ)⁻¹ ^ 3 * (1 - Real.cos (k * (p : ℝ)))

theorem latticeAlpha_def (P : Finset ℕ) (k : ℝ) :
    latticeAlpha P k = ∑ p ∈ P, (p : ℝ)⁻¹ ^ 3 * (1 - Real.cos (k * (p : ℝ))) := by
  rw [latticeAlpha]

/-- Reciprocal-space rotational coupling sum `β(k) = ∑_{p ∈ P} p⁻¹ (8 + 4 cos(k p))`. -/
noncomputable def latticeBeta (P : Finset ℕ) (k : ℝ) : ℝ :=
  ∑ p ∈ P, (p : ℝ)⁻¹ * (8 + 4 * Real.cos (k * (p : ℝ)))

theorem latticeBeta_def (P : Finset ℕ) (k : ℝ) :
    latticeBeta P k = ∑ p ∈ P, (p : ℝ)⁻¹ * (8 + 4 * Real.cos (k * (p : ℝ))) := by
  rw [latticeBeta]

/-- Real imaginary part `γ̃(k) = ∑_{p ∈ P} 12 p⁻² sin(k p)` of the off-diagonal coupling `γ(k)`. -/
noncomputable def latticeGammaReal (P : Finset ℕ) (k : ℝ) : ℝ :=
  ∑ p ∈ P, 12 * (p : ℝ)⁻¹ ^ 2 * Real.sin (k * (p : ℝ))

theorem latticeGammaReal_def (P : Finset ℕ) (k : ℝ) :
    latticeGammaReal P k = ∑ p ∈ P, 12 * (p : ℝ)⁻¹ ^ 2 * Real.sin (k * (p : ℝ)) := by
  rw [latticeGammaReal]

/-- Reciprocal-space off-diagonal coupling `γ(k) = i γ̃(k) = ∑_{p ∈ P} 12 i p⁻² sin(k p)`. -/
noncomputable def latticeGamma (P : Finset ℕ) (k : ℝ) : ℂ :=
  Complex.I * (latticeGammaReal P k : ℂ)

theorem latticeGamma_def (P : Finset ℕ) (k : ℝ) :
    latticeGamma P k = Complex.I * (latticeGammaReal P k : ℂ) := by
  rw [latticeGamma]

theorem latticeGamma_eq_sum (P : Finset ℕ) (k : ℝ) :
    latticeGamma P k =
      ∑ p ∈ P, 12 * Complex.I * ((p : ℂ)⁻¹ ^ 2) * (Real.sin (k * (p : ℝ)) : ℂ) := by
  rw [latticeGamma_def, latticeGammaReal_def]
  push_cast
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun p _ ↦ ?_
  ring

@[simp]
theorem latticeGamma_sq (P : Finset ℕ) (k : ℝ) :
    latticeGamma P k ^ 2 = -((latticeGammaReal P k : ℂ) ^ 2) := by
  rw [latticeGamma_def]
  calc
    (Complex.I * (latticeGammaReal P k : ℂ)) ^ 2
      = Complex.I ^ 2 * (latticeGammaReal P k : ℂ) ^ 2 := by ring
    _ = -((latticeGammaReal P k : ℂ) ^ 2) := by simp

/-- Floquet-Bloch displacement field `u_n = e^{i k n} U` on the 1D lattice `n ∈ ℤ`. -/
noncomputable def blochWave (U : Fin 2 → ℂ) (k : ℝ) (n : ℤ) : Fin 2 → ℂ :=
  Complex.exp (Complex.I * (k : ℂ) * (n : ℂ)) • U

theorem blochWave_def (U : Fin 2 → ℂ) (k : ℝ) (n : ℤ) :
    blochWave U k n = Complex.exp (Complex.I * (k : ℂ) * (n : ℂ)) • U := by
  rw [blochWave]

/-- Real-space elastic restoring force operator at node `n` summed over `p ∈ P`. -/
noncomputable def latticeStiffnessAction (P : Finset ℕ) (u : ℤ → Fin 2 → ℂ) (n : ℤ) :
    Fin 2 → ℂ :=
  ∑ p ∈ P,
    (stiffnessAPlus p *ᵥ u n + stiffnessBPlus p *ᵥ u (n + (p : ℤ)) +
      stiffnessAMinus p *ᵥ u n + stiffnessBMinus p *ᵥ u (n - (p : ℤ)))

theorem latticeStiffnessAction_def (P : Finset ℕ) (u : ℤ → Fin 2 → ℂ) (n : ℤ) :
    latticeStiffnessAction P u n =
      ∑ p ∈ P,
        (stiffnessAPlus p *ᵥ u n + stiffnessBPlus p *ᵥ u (n + (p : ℤ)) +
          stiffnessAMinus p *ᵥ u n + stiffnessBMinus p *ᵥ u (n - (p : ℤ))) := by
  rw [latticeStiffnessAction]

/-- Reciprocal-space dynamic stiffness matrix `G(P, μ, ω, k)`. -/
noncomputable def dynamicMatrix (P : Finset ℕ) (μ ω k : ℝ) : Matrix (Fin 2) (Fin 2) ℂ :=
  ((ω : ℂ) ^ 2) • inertiaMatrix μ +
    ∑ p ∈ P,
      (stiffnessAPlus p +
        Complex.exp (Complex.I * (k : ℂ) * (p : ℂ)) • stiffnessBPlus p +
        stiffnessAMinus p +
        Complex.exp (-Complex.I * (k : ℂ) * (p : ℂ)) • stiffnessBMinus p)

theorem dynamicMatrix_def (P : Finset ℕ) (μ ω k : ℝ) :
    dynamicMatrix P μ ω k =
      ((ω : ℂ) ^ 2) • inertiaMatrix μ +
        ∑ p ∈ P,
          (stiffnessAPlus p +
            Complex.exp (Complex.I * (k : ℂ) * (p : ℂ)) • stiffnessBPlus p +
            stiffnessAMinus p +
            Complex.exp (-Complex.I * (k : ℂ) * (p : ℂ)) • stiffnessBMinus p) := by
  rw [dynamicMatrix]

/-- Applying the real-space equation of motion to a Floquet-Bloch wave `u_n = e^{i k n} U`
factors out `e^{i k n}` and multiplies `U` by `G(P, μ, ω, k)`. -/
theorem latticeStiffnessAction_blochWave (P : Finset ℕ) (μ ω k : ℝ) (U : Fin 2 → ℂ) (n : ℤ) :
    ((ω : ℂ) ^ 2) • (inertiaMatrix μ *ᵥ blochWave U k n) +
        latticeStiffnessAction P (blochWave U k) n =
      Complex.exp (Complex.I * (k : ℂ) * (n : ℂ)) • (dynamicMatrix P μ ω k *ᵥ U) := by
  simp only [blochWave_def, latticeStiffnessAction_def, dynamicMatrix_def]
  have h1 : ((ω : ℂ) ^ 2) • (inertiaMatrix μ *ᵥ (Complex.exp (Complex.I * (k : ℂ) * (n : ℂ)) • U)) =
      Complex.exp (Complex.I * (k : ℂ) * (n : ℂ)) • (((ω : ℂ) ^ 2 • inertiaMatrix μ) *ᵥ U) := by
    rw [Matrix.mulVec_smul, Matrix.smul_mulVec, smul_smul, mul_comm, ← smul_smul]
  have h2 : ∀ p ∈ P,
      stiffnessAPlus p *ᵥ (Complex.exp (Complex.I * (k : ℂ) * (n : ℂ)) • U) +
        stiffnessBPlus p *ᵥ (Complex.exp (Complex.I * (k : ℂ) * ((n + (p : ℤ) : ℤ) : ℂ)) • U) +
        stiffnessAMinus p *ᵥ (Complex.exp (Complex.I * (k : ℂ) * (n : ℂ)) • U) +
        stiffnessBMinus p *ᵥ (Complex.exp (Complex.I * (k : ℂ) * ((n - (p : ℤ) : ℤ) : ℂ)) • U) =
      Complex.exp (Complex.I * (k : ℂ) * (n : ℂ)) •
        ((stiffnessAPlus p +
            Complex.exp (Complex.I * (k : ℂ) * (p : ℂ)) • stiffnessBPlus p +
            stiffnessAMinus p +
            Complex.exp (-Complex.I * (k : ℂ) * (p : ℂ)) • stiffnessBMinus p) *ᵥ U) := by
    intro p _
    have ep : Complex.exp (Complex.I * (k : ℂ) * ((n + (p : ℤ) : ℤ) : ℂ)) =
        Complex.exp (Complex.I * (k : ℂ) * (n : ℂ)) *
          Complex.exp (Complex.I * (k : ℂ) * (p : ℂ)) := by
      rw [← Complex.exp_add]
      congr 1
      push_cast
      ring
    have em : Complex.exp (Complex.I * (k : ℂ) * ((n - (p : ℤ) : ℤ) : ℂ)) =
        Complex.exp (Complex.I * (k : ℂ) * (n : ℂ)) *
          Complex.exp (-Complex.I * (k : ℂ) * (p : ℂ)) := by
      rw [← Complex.exp_add]
      congr 1
      push_cast
      ring
    rw [ep, em]
    simp only [Matrix.add_mulVec, Matrix.mulVec_smul, Matrix.smul_mulVec, smul_add, smul_smul]
  rw [h1, Finset.sum_congr rfl h2, ← Finset.smul_sum, ← smul_add, Matrix.add_mulVec,
    Matrix.sum_mulVec]

private lemma euler_cos_combination (x : ℝ) :
    Complex.exp (Complex.I * (x : ℂ)) + Complex.exp (-Complex.I * (x : ℂ)) =
      2 * (Real.cos x : ℂ) := by
  have h1 : Complex.exp (Complex.I * (x : ℂ)) =
      (Real.cos x : ℂ) + (Real.sin x : ℂ) * Complex.I := by
    rw [mul_comm, Complex.exp_mul_I, ← Complex.ofReal_cos, ← Complex.ofReal_sin]
  have h2 : Complex.exp (-Complex.I * (x : ℂ)) =
      (Real.cos x : ℂ) - (Real.sin x : ℂ) * Complex.I := by
    have : -Complex.I * (x : ℂ) = ((-x : ℝ) : ℂ) * Complex.I := by push_cast; ring
    rw [this, Complex.exp_mul_I, ← Complex.ofReal_cos, ← Complex.ofReal_sin,
      Real.cos_neg, Real.sin_neg]
    push_cast
    ring
  rw [h1, h2]
  ring

private lemma euler_sin_combination (x : ℝ) :
    Complex.exp (Complex.I * (x : ℂ)) - Complex.exp (-Complex.I * (x : ℂ)) =
      2 * Complex.I * (Real.sin x : ℂ) := by
  have h1 : Complex.exp (Complex.I * (x : ℂ)) =
      (Real.cos x : ℂ) + (Real.sin x : ℂ) * Complex.I := by
    rw [mul_comm, Complex.exp_mul_I, ← Complex.ofReal_cos, ← Complex.ofReal_sin]
  have h2 : Complex.exp (-Complex.I * (x : ℂ)) =
      (Real.cos x : ℂ) - (Real.sin x : ℂ) * Complex.I := by
    have : -Complex.I * (x : ℂ) = ((-x : ℝ) : ℂ) * Complex.I := by push_cast; ring
    rw [this, Complex.exp_mul_I, ← Complex.ofReal_cos, ← Complex.ofReal_sin,
      Real.cos_neg, Real.sin_neg]
    push_cast
    ring
  rw [h1, h2]
  ring

/-- Explicit `2 × 2` matrix entries of `G(P, μ, ω, k)` in terms of `α(k)`, `β(k)`, and `γ(k)`. -/
@[simp]
theorem dynamicMatrix_apply (P : Finset ℕ) (μ ω k : ℝ) (i j : Fin 2) :
    dynamicMatrix P μ ω k i j =
      if i = 0 then
        (if j = 0 then (ω : ℂ) ^ 2 - 24 * (latticeAlpha P k : ℂ) else -latticeGamma P k)
      else
        (if j = 0 then latticeGamma P k else (μ : ℂ) * (ω : ℂ) ^ 2 - (latticeBeta P k : ℂ)) := by
  rw [dynamicMatrix_def]
  simp only [Matrix.add_apply, Matrix.smul_apply, Matrix.sum_apply, smul_eq_mul,
    inertiaMatrix_apply, stiffnessAPlus_apply, stiffnessBPlus_apply,
    stiffnessAMinus_apply, stiffnessBMinus_apply]
  fin_cases i <;> fin_cases j <;>
    simp only [Fin.zero_eta, Fin.mk_one, Fin.isValue, one_ne_zero, ↓reduceIte,
      mul_one, mul_zero, zero_add]
  · rw [latticeAlpha_def]
    push_cast
    rw [Finset.mul_sum, sub_eq_add_neg, ← Finset.sum_neg_distrib]
    congr 1
    refine Finset.sum_congr rfl fun p _ ↦ ?_
    have hc : Complex.exp (Complex.I * (k : ℂ) * (p : ℂ)) +
        Complex.exp (-Complex.I * (k : ℂ) * (p : ℂ)) =
        2 * Complex.cos ((k : ℂ) * (p : ℂ)) := by
      have := euler_cos_combination (k * (p : ℝ))
      push_cast at this
      simpa [mul_assoc] using this
    linear_combination (12 * (p : ℂ)⁻¹ ^ 3) * hc
  · rw [latticeGamma_eq_sum, ← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun p _ ↦ ?_
    have hs : Complex.exp (Complex.I * (k : ℂ) * (p : ℂ)) -
        Complex.exp (-Complex.I * (k : ℂ) * (p : ℂ)) =
        2 * Complex.I * (Real.sin (k * (p : ℝ)) : ℂ) := by
      have := euler_sin_combination (k * (p : ℝ))
      push_cast at this
      simpa [mul_assoc] using this
    linear_combination -(6 * (p : ℂ)⁻¹ ^ 2) * hs
  · rw [latticeGamma_eq_sum]
    refine Finset.sum_congr rfl fun p _ ↦ ?_
    have hs : Complex.exp (Complex.I * (k : ℂ) * (p : ℂ)) -
        Complex.exp (-Complex.I * (k : ℂ) * (p : ℂ)) =
        2 * Complex.I * (Real.sin (k * (p : ℝ)) : ℂ) := by
      have := euler_sin_combination (k * (p : ℝ))
      push_cast at this
      simpa [mul_assoc] using this
    linear_combination (6 * (p : ℂ)⁻¹ ^ 2) * hs
  · rw [latticeBeta_def]
    push_cast
    rw [sub_eq_add_neg, ← Finset.sum_neg_distrib, mul_comm ((ω : ℂ) ^ 2) (μ : ℂ)]
    congr 1
    refine Finset.sum_congr rfl fun p _ ↦ ?_
    have hc : Complex.exp (Complex.I * (k : ℂ) * (p : ℂ)) +
        Complex.exp (-Complex.I * (k : ℂ) * (p : ℂ)) =
        2 * Complex.cos ((k : ℂ) * (p : ℂ)) := by
      have := euler_cos_combination (k * (p : ℝ))
      push_cast at this
      simpa [mul_assoc] using this
    linear_combination -(2 * (p : ℂ)⁻¹) * hc

/-- The dynamic stiffness matrix `G(P, μ, ω, k)` is Hermitian for all real `(μ, ω, k)`. -/
theorem dynamicMatrix_isHermitian (P : Finset ℕ) (μ ω k : ℝ) :
    (dynamicMatrix P μ ω k).IsHermitian := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [latticeGamma_def]

/-- Generalised dispersion polynomial
`σ(P, μ, ω, k) = μ ω⁴ - (24 μ α + β) ω² + 24 α β + γ²` (with `γ² = -γ̃²`). -/
noncomputable def dispersionPoly (P : Finset ℕ) (μ ω k : ℝ) : ℝ :=
  μ * ω ^ 4 - (24 * μ * latticeAlpha P k + latticeBeta P k) * ω ^ 2 +
    24 * latticeAlpha P k * latticeBeta P k - (latticeGammaReal P k) ^ 2

theorem dispersionPoly_def (P : Finset ℕ) (μ ω k : ℝ) :
    dispersionPoly P μ ω k =
      μ * ω ^ 4 - (24 * μ * latticeAlpha P k + latticeBeta P k) * ω ^ 2 +
        24 * latticeAlpha P k * latticeBeta P k - (latticeGammaReal P k) ^ 2 := by
  rw [dispersionPoly]

/-- The determinant of the dynamic stiffness matrix `G(P, μ, ω, k)` equals the generalised
dispersion polynomial `σ(P, μ, ω, k)`. -/
theorem det_dynamicMatrix_eq_dispersionPoly (P : Finset ℕ) (μ ω k : ℝ) :
    (dynamicMatrix P μ ω k).det = (dispersionPoly P μ ω k : ℂ) := by
  rw [Matrix.det_fin_two, dispersionPoly_def]
  simp only [dynamicMatrix_apply, Fin.isValue, ↓reduceIte, one_ne_zero]
  have hsq : - -latticeGamma P k * latticeGamma P k = -((latticeGammaReal P k : ℂ) ^ 2) := by
    rw [neg_neg, ← sq, latticeGamma_sq]
  rw [sub_eq_add_neg, neg_mul_eq_neg_mul, hsq]
  push_cast
  ring

private lemma exists_ne_zero_mulVec_eq_zero_iff_det_eq_zero (G : Matrix (Fin 2) (Fin 2) ℂ) :
    (∃ U : Fin 2 → ℂ, U ≠ 0 ∧ G *ᵥ U = 0) ↔ G.det = 0 := by
  rw [Matrix.det_fin_two]
  constructor
  · rintro ⟨U, hU, hGU⟩
    have h0 : (G *ᵥ U) 0 = 0 := congr_fun hGU 0
    have h1 : (G *ᵥ U) 1 = 0 := congr_fun hGU 1
    simp only [Matrix.mulVec, dotProduct, Fin.sum_univ_two] at h0 h1
    by_contra hdet
    have hu0 : U 0 = 0 := by
      have hcomb : (G 0 0 * G 1 1 - G 0 1 * G 1 0) * U 0 =
          G 1 1 * (G 0 0 * U 0 + G 0 1 * U 1) - G 0 1 * (G 1 0 * U 0 + G 1 1 * U 1) := by ring
      rw [h0, h1, mul_zero, mul_zero, sub_self, mul_eq_zero] at hcomb
      exact hcomb.resolve_left hdet
    have hu1 : U 1 = 0 := by
      have hcomb : (G 0 0 * G 1 1 - G 0 1 * G 1 0) * U 1 =
          -G 1 0 * (G 0 0 * U 0 + G 0 1 * U 1) + G 0 0 * (G 1 0 * U 0 + G 1 1 * U 1) := by ring
      rw [h0, h1, mul_zero, mul_zero, add_zero, mul_eq_zero] at hcomb
      exact hcomb.resolve_left hdet
    apply hU
    ext i
    fin_cases i <;> assumption
  · intro hdet
    by_cases hrow0 : G 0 0 ≠ 0 ∨ G 0 1 ≠ 0
    · refine ⟨![G 0 1, -G 0 0], ?_, ?_⟩
      · intro hzero
        rcases hrow0 with h00 | h01
        · exact h00 (neg_eq_zero.mp (congr_fun hzero 1))
        · exact h01 (congr_fun hzero 0)
      · ext i
        fin_cases i <;>
          simp only [Fin.zero_eta, Fin.mk_one, Fin.isValue, Matrix.mulVec, dotProduct,
            Fin.sum_univ_two, Matrix.cons_val, Pi.zero_apply]
        · ring
        · linear_combination -hdet
    · push Not at hrow0
      by_cases hrow1 : G 1 0 ≠ 0 ∨ G 1 1 ≠ 0
      · refine ⟨![G 1 1, -G 1 0], ?_, ?_⟩
        · intro hzero
          rcases hrow1 with h10 | h11
          · exact h10 (neg_eq_zero.mp (congr_fun hzero 1))
          · exact h11 (congr_fun hzero 0)
        · ext i
          fin_cases i <;>
            simp only [Fin.zero_eta, Fin.mk_one, Fin.isValue, Matrix.mulVec, dotProduct,
              Fin.sum_univ_two, Matrix.cons_val, Pi.zero_apply, hrow0.1, hrow0.2]
          · ring
          · ring
      · push Not at hrow1
        refine ⟨![1, 0], ?_, ?_⟩
        · intro hzero
          have : (1 : ℂ) = 0 := congr_fun hzero 0
          norm_num at this
        · ext i
          fin_cases i <;>
            simp [Matrix.mulVec, dotProduct, Fin.sum_univ_two, hrow0.1, hrow0.2, hrow1.1, hrow1.2]

/-- A nontrivial Bloch amplitude `U ≠ 0` solves `G(P, μ, ω, k) U = 0` if and only if
`σ(P, μ, ω, k) = 0`. -/
theorem exists_ne_zero_mulVec_dynamicMatrix_eq_zero_iff (P : Finset ℕ) (μ ω k : ℝ) :
    (∃ U : Fin 2 → ℂ, U ≠ 0 ∧ dynamicMatrix P μ ω k *ᵥ U = 0) ↔
      dispersionPoly P μ ω k = 0 := by
  rw [exists_ne_zero_mulVec_eq_zero_iff_det_eq_zero, det_dynamicMatrix_eq_dispersionPoly,
    Complex.ofReal_eq_zero]

/-- Discriminant `(24 μ α - β)² - 4 μ γ² = (24 μ α - β)² + 4 μ γ̃²` of `σ(P, μ, ω, k)` in `ω²`. -/
noncomputable def dispersionDiscriminant (P : Finset ℕ) (μ k : ℝ) : ℝ :=
  (24 * μ * latticeAlpha P k - latticeBeta P k) ^ 2 + 4 * μ * (latticeGammaReal P k) ^ 2

theorem dispersionDiscriminant_def (P : Finset ℕ) (μ k : ℝ) :
    dispersionDiscriminant P μ k =
      (24 * μ * latticeAlpha P k - latticeBeta P k) ^ 2 + 4 * μ * (latticeGammaReal P k) ^ 2 := by
  rw [dispersionDiscriminant]

theorem dispersionDiscriminant_nonneg (P : Finset ℕ) {μ : ℝ} (hμ : 0 ≤ μ) (k : ℝ) :
    0 ≤ dispersionDiscriminant P μ k := by
  rw [dispersionDiscriminant_def]
  positivity

theorem latticeAlpha_nonneg (P : Finset ℕ) (k : ℝ) :
    0 ≤ latticeAlpha P k := by
  rw [latticeAlpha_def]
  refine Finset.sum_nonneg fun p _ ↦ ?_
  have h1 : 0 ≤ (p : ℝ)⁻¹ ^ 3 := by positivity
  have h2 : 0 ≤ 1 - Real.cos (k * (p : ℝ)) := sub_nonneg.mpr (Real.cos_le_one _)
  exact mul_nonneg h1 h2

theorem latticeBeta_nonneg (P : Finset ℕ) (k : ℝ) :
    0 ≤ latticeBeta P k := by
  rw [latticeBeta_def]
  refine Finset.sum_nonneg fun p _ ↦ ?_
  have h1 : 0 ≤ (p : ℝ)⁻¹ := by positivity
  have h2 : 0 ≤ 8 + 4 * Real.cos (k * (p : ℝ)) := by
    have := Real.neg_one_le_cos (k * (p : ℝ))
    linarith
  exact mul_nonneg h1 h2

theorem latticeBeta_pos {P : Finset ℕ} (hP : ∀ p ∈ P, 0 < p) (hne : P.Nonempty) (k : ℝ) :
    0 < latticeBeta P k := by
  rw [latticeBeta_def]
  refine Finset.sum_pos (fun p hp ↦ ?_) hne
  have hp0 : (0 : ℝ) < p := Nat.cast_pos.mpr (hP p hp)
  have h1 : 0 < (p : ℝ)⁻¹ := inv_pos.mpr hp0
  have h2 : 0 < 8 + 4 * Real.cos (k * (p : ℝ)) := by
    have := Real.neg_one_le_cos (k * (p : ℝ))
    linarith
  exact mul_pos h1 h2

private lemma pointwise_cauchy_schwarz_term (p : ℕ) (k : ℝ) :
    (12 * (p : ℝ)⁻¹ ^ 2 * Real.sin (k * (p : ℝ))) ^ 2 ≤
      24 * ((p : ℝ)⁻¹ ^ 3 * (1 - Real.cos (k * (p : ℝ)))) *
        ((p : ℝ)⁻¹ * (8 + 4 * Real.cos (k * (p : ℝ)))) := by
  have hsin : Real.sin (k * (p : ℝ)) ^ 2 =
      (1 - Real.cos (k * (p : ℝ))) * (1 + Real.cos (k * (p : ℝ))) := by
    have := Real.sin_sq_add_cos_sq (k * (p : ℝ))
    linarith
  have hcos : 144 * (1 + Real.cos (k * (p : ℝ))) ≤ 24 * (8 + 4 * Real.cos (k * (p : ℝ))) := by
    have := Real.cos_le_one (k * (p : ℝ))
    linarith
  have h1m : 0 ≤ (p : ℝ)⁻¹ ^ 4 * (1 - Real.cos (k * (p : ℝ))) :=
    mul_nonneg (by positivity) (sub_nonneg.mpr (Real.cos_le_one _))
  calc
    (12 * (p : ℝ)⁻¹ ^ 2 * Real.sin (k * (p : ℝ))) ^ 2
      = ((p : ℝ)⁻¹ ^ 4 * (1 - Real.cos (k * (p : ℝ)))) *
          (144 * (1 + Real.cos (k * (p : ℝ)))) := by
        rw [mul_pow, mul_pow, hsin]
        ring
    _ ≤ ((p : ℝ)⁻¹ ^ 4 * (1 - Real.cos (k * (p : ℝ)))) *
          (24 * (8 + 4 * Real.cos (k * (p : ℝ)))) :=
        mul_le_mul_of_nonneg_left hcos h1m
    _ = 24 * ((p : ℝ)⁻¹ ^ 3 * (1 - Real.cos (k * (p : ℝ)))) *
          ((p : ℝ)⁻¹ * (8 + 4 * Real.cos (k * (p : ℝ)))) := by ring

private lemma sum_sq_le_of_pointwise_mul {ι : Type*} (s : Finset ι) (f a b : ι → ℝ)
    (ha : ∀ i ∈ s, 0 ≤ a i) (hb : ∀ i ∈ s, 0 ≤ b i)
    (hf : ∀ i ∈ s, (f i) ^ 2 ≤ a i * b i) :
    (∑ i ∈ s, f i) ^ 2 ≤ (∑ i ∈ s, a i) * (∑ i ∈ s, b i) := by
  have hquad : ∀ t : ℝ,
      0 ≤ (∑ i ∈ s, a i) * (t * t) +
        (-2 * ∑ i ∈ s, Real.sqrt (a i) * Real.sqrt (b i)) * t + (∑ i ∈ s, b i) := by
    intro t
    have hsum : 0 ≤ ∑ i ∈ s, (t * Real.sqrt (a i) - Real.sqrt (b i)) ^ 2 :=
      Finset.sum_nonneg fun i _ ↦ sq_nonneg _
    have hexp : ∑ i ∈ s, (t * Real.sqrt (a i) - Real.sqrt (b i)) ^ 2 =
        (∑ i ∈ s, a i) * (t * t) +
          (-2 * ∑ i ∈ s, Real.sqrt (a i) * Real.sqrt (b i)) * t + (∑ i ∈ s, b i) := by
      have hterm : ∀ i ∈ s, (t * Real.sqrt (a i) - Real.sqrt (b i)) ^ 2 =
          a i * (t * t) + (-2) * (Real.sqrt (a i) * Real.sqrt (b i) * t) + b i := by
        intro i hi
        have hsa : Real.sqrt (a i) ^ 2 = a i := Real.sq_sqrt (ha i hi)
        have hsb : Real.sqrt (b i) ^ 2 = b i := Real.sq_sqrt (hb i hi)
        calc
          (t * Real.sqrt (a i) - Real.sqrt (b i)) ^ 2
            = Real.sqrt (a i) ^ 2 * (t * t) +
                (-2) * (Real.sqrt (a i) * Real.sqrt (b i) * t) + Real.sqrt (b i) ^ 2 := by ring
          _ = a i * (t * t) + (-2) * (Real.sqrt (a i) * Real.sqrt (b i) * t) + b i := by
              rw [hsa, hsb]
      rw [Finset.sum_congr rfl hterm, Finset.sum_add_distrib, Finset.sum_add_distrib,
        ← Finset.sum_mul, ← Finset.mul_sum, ← Finset.sum_mul]
      ring
    linarith
  have hdisc := discrim_le_zero hquad
  rw [discrim] at hdisc
  have hcs : (∑ i ∈ s, Real.sqrt (a i) * Real.sqrt (b i)) ^ 2 ≤
      (∑ i ∈ s, a i) * (∑ i ∈ s, b i) := by linarith
  have habs : |∑ i ∈ s, f i| ≤ ∑ i ∈ s, Real.sqrt (a i) * Real.sqrt (b i) := by
    calc
      |∑ i ∈ s, f i| ≤ ∑ i ∈ s, |f i| := Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ i ∈ s, Real.sqrt (a i) * Real.sqrt (b i) := by
          refine Finset.sum_le_sum fun i hi ↦ ?_
          rw [← Real.sqrt_sq_eq_abs, ← Real.sqrt_mul (ha i hi)]
          exact Real.sqrt_le_sqrt (hf i hi)
  calc
    (∑ i ∈ s, f i) ^ 2 = |∑ i ∈ s, f i| ^ 2 := (sq_abs _).symm
    _ ≤ (∑ i ∈ s, Real.sqrt (a i) * Real.sqrt (b i)) ^ 2 :=
        pow_le_pow_left₀ (abs_nonneg _) habs 2
    _ ≤ (∑ i ∈ s, a i) * (∑ i ∈ s, b i) := hcs

/-- Cauchy-Schwarz inequality `γ̃(k)² ≤ 24 α(k) β(k)`, ensuring the constant term of `σ` in `ω²`
is non-negative and both dispersion branches have `ω±²(k) ≥ 0`. -/
theorem latticeGammaReal_sq_le (P : Finset ℕ) (k : ℝ) :
    (latticeGammaReal P k) ^ 2 ≤ 24 * latticeAlpha P k * latticeBeta P k := by
  rw [latticeGammaReal_def, latticeAlpha_def, latticeBeta_def]
  have h := sum_sq_le_of_pointwise_mul P
    (fun p ↦ 12 * (p : ℝ)⁻¹ ^ 2 * Real.sin (k * (p : ℝ)))
    (fun p ↦ 24 * ((p : ℝ)⁻¹ ^ 3 * (1 - Real.cos (k * (p : ℝ)))))
    (fun p ↦ (p : ℝ)⁻¹ * (8 + 4 * Real.cos (k * (p : ℝ))))
    (fun p _ ↦ mul_nonneg (by norm_num) (mul_nonneg (by positivity)
      (sub_nonneg.mpr (Real.cos_le_one _))))
    (fun p _ ↦ mul_nonneg (by positivity) (by have := Real.neg_one_le_cos (k * (p : ℝ)); linarith))
    (fun p _ ↦ pointwise_cauchy_schwarz_term p k)
  rw [← Finset.mul_sum] at h
  linarith

/-- Upper squared frequency dispersion branch `ω₊²(k)`. -/
noncomputable def dispersionBranchSqPlus (P : Finset ℕ) (μ k : ℝ) : ℝ :=
  (24 * μ * latticeAlpha P k + latticeBeta P k +
    Real.sqrt (dispersionDiscriminant P μ k)) / (2 * μ)

theorem dispersionBranchSqPlus_def (P : Finset ℕ) (μ k : ℝ) :
    dispersionBranchSqPlus P μ k =
      (24 * μ * latticeAlpha P k + latticeBeta P k +
        Real.sqrt (dispersionDiscriminant P μ k)) / (2 * μ) := by
  rw [dispersionBranchSqPlus]

/-- Lower squared frequency dispersion branch `ω₋²(k)`. -/
noncomputable def dispersionBranchSqMinus (P : Finset ℕ) (μ k : ℝ) : ℝ :=
  (24 * μ * latticeAlpha P k + latticeBeta P k -
    Real.sqrt (dispersionDiscriminant P μ k)) / (2 * μ)

theorem dispersionBranchSqMinus_def (P : Finset ℕ) (μ k : ℝ) :
    dispersionBranchSqMinus P μ k =
      (24 * μ * latticeAlpha P k + latticeBeta P k -
        Real.sqrt (dispersionDiscriminant P μ k)) / (2 * μ) := by
  rw [dispersionBranchSqMinus]

/-- Factorization of `σ(P, μ, ω, k)` into the two squared frequency branches `ω₊²(k)` and
`ω₋²(k)` for `μ > 0`. -/
theorem dispersionPoly_eq_mul_branches (P : Finset ℕ) {μ : ℝ} (hμ : 0 < μ) (ω k : ℝ) :
    dispersionPoly P μ ω k =
      μ * (ω ^ 2 - dispersionBranchSqPlus P μ k) * (ω ^ 2 - dispersionBranchSqMinus P μ k) := by
  have hμ0 : μ ≠ 0 := hμ.ne'
  have hdisc : Real.sqrt (dispersionDiscriminant P μ k) ^ 2 = dispersionDiscriminant P μ k :=
    Real.sq_sqrt (dispersionDiscriminant_nonneg P hμ.le k)
  rw [dispersionPoly_def, dispersionBranchSqPlus_def, dispersionBranchSqMinus_def]
  field_simp
  have hsq :
      (μ * ω ^ 2 * 2 - (μ * 24 * latticeAlpha P k + latticeBeta P k)) ^ 2 -
        dispersionDiscriminant P μ k =
      (μ * ω ^ 2 * 2 - (μ * 24 * latticeAlpha P k + latticeBeta P k +
          Real.sqrt (dispersionDiscriminant P μ k))) *
        (μ * ω ^ 2 * 2 - (μ * 24 * latticeAlpha P k + latticeBeta P k -
          Real.sqrt (dispersionDiscriminant P μ k))) := by
    conv_lhs => rw [← hdisc]
    ring
  rw [← hsq, dispersionDiscriminant_def]
  ring

/-- The dispersion relation `σ(P, μ, ω, k) = 0` holds if and only if `ω²` lies on either the
upper branch `ω₊²(k)` or the lower branch `ω₋²(k)`. -/
theorem dispersionPoly_eq_zero_iff (P : Finset ℕ) {μ : ℝ} (hμ : 0 < μ) (ω k : ℝ) :
    dispersionPoly P μ ω k = 0 ↔
      ω ^ 2 = dispersionBranchSqPlus P μ k ∨ ω ^ 2 = dispersionBranchSqMinus P μ k := by
  rw [dispersionPoly_eq_mul_branches P hμ ω k, mul_eq_zero, mul_eq_zero]
  simp [hμ.ne', sub_eq_zero]

/-- Lower branch squared frequency is always non-negative (`ω₋²(k) ≥ 0`) for `μ > 0`. -/
theorem dispersionBranchSqMinus_nonneg (P : Finset ℕ) {μ : ℝ} (hμ : 0 < μ) (k : ℝ) :
    0 ≤ dispersionBranchSqMinus P μ k := by
  rw [dispersionBranchSqMinus_def]
  refine div_nonneg ?_ (by positivity)
  have hsum : 0 ≤ 24 * μ * latticeAlpha P k + latticeBeta P k := by
    have := latticeAlpha_nonneg P k
    have := latticeBeta_nonneg P k
    positivity
  have hcs := latticeGammaReal_sq_le P k
  have hsq : dispersionDiscriminant P μ k ≤ (24 * μ * latticeAlpha P k + latticeBeta P k) ^ 2 := by
    rw [dispersionDiscriminant_def]
    nlinarith
  have hroot : Real.sqrt (dispersionDiscriminant P μ k) ≤
      24 * μ * latticeAlpha P k + latticeBeta P k :=
    (Real.sqrt_le_iff).mpr ⟨hsum, hsq⟩
  linarith

/-- Lower branch never exceeds the upper branch (`ω₋²(k) ≤ ω₊²(k)`). -/
theorem dispersionBranchSqMinus_le_plus (P : Finset ℕ) {μ : ℝ} (hμ : 0 < μ) (k : ℝ) :
    dispersionBranchSqMinus P μ k ≤ dispersionBranchSqPlus P μ k := by
  rw [dispersionBranchSqMinus_def, dispersionBranchSqPlus_def]
  refine div_le_div_of_nonneg_right ?_ (by positivity)
  have := Real.sqrt_nonneg (dispersionDiscriminant P μ k)
  linarith

/-- Upper branch squared frequency is always non-negative (`ω₊²(k) ≥ 0`) for `μ > 0`. -/
theorem dispersionBranchSqPlus_nonneg (P : Finset ℕ) {μ : ℝ} (hμ : 0 < μ) (k : ℝ) :
    0 ≤ dispersionBranchSqPlus P μ k :=
  (dispersionBranchSqMinus_nonneg P hμ k).trans (dispersionBranchSqMinus_le_plus P hμ k)

/-- Zero group velocity (`d(ω₊²)/dk = 0`) holds if and only if the `k`-derivative of the
numerator `24 μ α + β + √((24 μ α - β)² - 4 μ γ²)` vanishes (Eq. 14). -/
theorem zgv_branchPlus_iff (P : Finset ℕ) {μ : ℝ} (hμ : 0 < μ) (k : ℝ) :
    deriv (fun x ↦ dispersionBranchSqPlus P μ x) k = 0 ↔
      deriv (fun x ↦ 24 * μ * latticeAlpha P x + latticeBeta P x +
        Real.sqrt (dispersionDiscriminant P μ x)) k = 0 := by
  have hfn : (fun x ↦ dispersionBranchSqPlus P μ x) =
      fun x ↦ (24 * μ * latticeAlpha P x + latticeBeta P x +
        Real.sqrt (dispersionDiscriminant P μ x)) * (2 * μ)⁻¹ := by
    ext x
    rw [dispersionBranchSqPlus_def, div_eq_mul_inv]
  rw [hfn, deriv_mul_const_field]
  simp [hμ.ne']

/-- Zero group velocity (`d(ω₋²)/dk = 0`) holds if and only if the `k`-derivative of the
numerator `24 μ α + β - √((24 μ α - β)² - 4 μ γ²)` vanishes (Eq. 14). -/
theorem zgv_branchMinus_iff (P : Finset ℕ) {μ : ℝ} (hμ : 0 < μ) (k : ℝ) :
    deriv (fun x ↦ dispersionBranchSqMinus P μ x) k = 0 ↔
      deriv (fun x ↦ 24 * μ * latticeAlpha P x + latticeBeta P x -
        Real.sqrt (dispersionDiscriminant P μ x)) k = 0 := by
  have hfn : (fun x ↦ dispersionBranchSqMinus P μ x) =
      fun x ↦ (24 * μ * latticeAlpha P x + latticeBeta P x -
        Real.sqrt (dispersionDiscriminant P μ x)) * (2 * μ)⁻¹ := by
    ext x
    rw [dispersionBranchSqMinus_def, div_eq_mul_inv]
  rw [hfn, deriv_mul_const_field]
  simp [hμ.ne']

end Papers.arxiv_2409_07173
