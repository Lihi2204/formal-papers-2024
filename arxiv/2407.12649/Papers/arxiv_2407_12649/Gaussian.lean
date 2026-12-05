module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Joshua Cudby, Sergii Strelchuk, "Learning
   Gaussian Operations and the Matchgate Hierarchy", arXiv:2407.12649,
   https://arxiv.org/abs/2407.12649. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.Normed.Algebra.MatrixExponential
public import Mathlib.LinearAlgebra.UnitaryGroup
public import Papers.arxiv_2407_12649.Majorana
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Matrix.Normed
import Mathlib.Analysis.SpecialFunctions.Exponential
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.LinearAlgebra.Matrix.Diagonal
import Mathlib.LinearAlgebra.Matrix.ToLin
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Fermionic Gaussian Operations, Householder Lifting, and Givens Rotations

This module formalizes quadratic Hamiltonians, the matchgate (Gaussian) group `𝒢_n`, their
conjugation action on Majorana operators (`main.tex:109-129,267`), Cartan–Dieudonné lifting from
`O(2n)` to `U(2^n)` via Householder reflections, and two-mode Givens rotations used in the
learning algorithm.

## Main definitions

* `Papers.arxiv_2407_12649.quadraticHamiltonian`: `H = i ∑_{μ,ν} h_{μν} γ_μ γ_ν` (`main.tex:111`).
* `Papers.arxiv_2407_12649.gaussianOfSkew` and `gaussianGroup`: `M = exp(i H(h))` and `𝒢_n`
  (`main.tex:111,156`).
* `Papers.arxiv_2407_12649.householderMajorana`: unitary implementing a Householder reflection.
* `Papers.arxiv_2407_12649.givensRotation`: two-mode `π/4` Givens matchgate rotation.

## Main results

* `gaussianOfSkew_mem_unitaryGroup` and `exp_four_smul_mem_specialOrthogonalGroup`.
* `gaussianOfSkew_conj_majorana`: `M γ_μ M† = ∑_ν (exp (4h))_{μν} γ_ν` (`main.tex:117-119`).
* `exists_unitary_conj_majorana_of_mem_orthogonalGroup`: every `Q ∈ O(2n)` lifts to `M ∈ U(2^n)`.
* `givensRotation_conj_left`, `givensRotation_conj_right`: two-mode Hadamard action.
* `conjTranspose_mul_majorana_pair_mul`: 2-minor conjugation formula (`main.tex:267`).
-/

public section

namespace Papers.arxiv_2407_12649

open Matrix Finset

/-- Canonical algebra equivalence from `Matrix ι ι 𝕜` to continuous endomorphisms of `ι → 𝕜`,
bridging the default matrix topology with the operator-norm Banach algebra for matrix
exponentials. -/
private noncomputable def matToEndCLM (ι 𝕜 : Type*) [Fintype ι] [DecidableEq ι] [RCLike 𝕜] :
    Matrix ι ι 𝕜 ≃ₐ[𝕜] ((ι → 𝕜) →L[𝕜] (ι → 𝕜)) where
  toFun A := (Matrix.toLin' A).toContinuousLinearMap
  invFun T := LinearMap.toMatrix' T.toLinearMap
  left_inv A := LinearMap.toMatrix'_toLin' A
  right_inv T := by
    ext x i
    change ((Matrix.toLin' (LinearMap.toMatrix' T.toLinearMap)) x) i = T x i
    rw [Matrix.toLin'_toMatrix']
    rfl
  map_mul' A B := by
    ext x i
    change (Matrix.toLin' (A * B) x) i = (Matrix.toLin' A (Matrix.toLin' B x)) i
    rw [Matrix.toLin'_mul]
    rfl
  map_add' A B := by
    ext x i
    change (Matrix.toLin' (A + B) x) i = (Matrix.toLin' A x) i + (Matrix.toLin' B x) i
    simp
  commutes' c := by
    ext x i
    change (Matrix.toLin' (algebraMap 𝕜 (Matrix ι ι 𝕜) c) x) i =
      (algebraMap 𝕜 ((ι → 𝕜) →L[𝕜] (ι → 𝕜)) c x) i
    simp [Algebra.algebraMap_eq_smul_one]

private theorem matToEndCLM_apply_single {ι 𝕜 : Type*} [Fintype ι] [DecidableEq ι] [RCLike 𝕜]
    (A : Matrix ι ι 𝕜) (i j : ι) :
    matToEndCLM ι 𝕜 A (Pi.single j 1) i = A i j := by
  change (A *ᵥ Pi.single j 1) i = A i j
  rw [Matrix.mulVec_single_one]
  rfl

private theorem matToEndCLM_symm_continuous {ι 𝕜 : Type*} [Fintype ι] [DecidableEq ι] [RCLike 𝕜] :
    Continuous (matToEndCLM ι 𝕜).symm := by
  refine continuous_matrix fun i j => ?_
  have h : (fun T : (ι → 𝕜) →L[𝕜] (ι → 𝕜) => (matToEndCLM ι 𝕜).symm T i j) =
      fun T => T (Pi.single j 1) i := by
    funext T
    rw [← matToEndCLM_apply_single ((matToEndCLM ι 𝕜).symm T) i j,
        AlgEquiv.apply_symm_apply]
  rw [h]
  exact (continuous_apply i).comp (ContinuousLinearMap.apply 𝕜 (ι → 𝕜) (Pi.single j 1)).continuous

private theorem matToEndCLM_map_exp {ι 𝕜 : Type*} [Fintype ι] [DecidableEq ι] [RCLike 𝕜]
    (A : Matrix ι ι 𝕜) :
    matToEndCLM ι 𝕜 (NormedSpace.exp A) = NormedSpace.exp (matToEndCLM ι 𝕜 A) := by
  rw [NormedSpace.exp_eq_tsum 𝕜, NormedSpace.exp_eq_tsum 𝕜]
  dsimp only
  have hsum_end : Summable (fun k : ℕ => ((k.factorial : 𝕜)⁻¹) • (matToEndCLM ι 𝕜 A) ^ k) := by
    simpa [NormedSpace.expSeries_apply_eq] using
      NormedSpace.expSeries_summable (𝕂 := 𝕜) (matToEndCLM ι 𝕜 A)
  have hhas_mat : HasSum (fun k : ℕ => ((k.factorial : 𝕜)⁻¹) • A ^ k)
      ((matToEndCLM ι 𝕜).symm
        (∑' k : ℕ, ((k.factorial : 𝕜)⁻¹) • (matToEndCLM ι 𝕜 A) ^ k)) := by
    have h := hsum_end.hasSum.map (matToEndCLM ι 𝕜).symm.toAddMonoidHom
      matToEndCLM_symm_continuous
    simpa [Function.comp_def, map_smul, map_pow] using h
  rw [hhas_mat.tsum_eq, AlgEquiv.apply_symm_apply]

private theorem hasDerivAt_matExp_smul_real_apply {ι : Type*} [Fintype ι] [DecidableEq ι]
    (A : Matrix ι ι ℝ) (t : ℝ) (i j : ι) :
    HasDerivAt (fun u : ℝ => (NormedSpace.exp (u • A) : Matrix ι ι ℝ) i j)
      ((NormedSpace.exp (t • A) * A) i j) t := by
  let evalIJ : ((ι → ℝ) →L[ℝ] (ι → ℝ)) →L[ℝ] ℝ :=
    (ContinuousLinearMap.proj (R := ℝ) i).comp
      (ContinuousLinearMap.apply ℝ (ι → ℝ) (Pi.single j 1))
  have hderiv : HasDerivAt (fun u : ℝ => NormedSpace.exp (u • matToEndCLM ι ℝ A))
      (NormedSpace.exp (t • matToEndCLM ι ℝ A) * matToEndCLM ι ℝ A) t :=
    hasDerivAt_exp_smul_const (matToEndCLM ι ℝ A) t
  have hcomp := evalIJ.hasFDerivAt.comp_hasDerivAt t hderiv
  have hfun : (evalIJ ∘ fun u : ℝ => NormedSpace.exp (u • matToEndCLM ι ℝ A)) =
      fun u : ℝ => (NormedSpace.exp (u • A) : Matrix ι ι ℝ) i j := by
    funext u
    simp only [Function.comp_def, evalIJ, ContinuousLinearMap.comp_apply,
      ContinuousLinearMap.proj_apply, ContinuousLinearMap.apply_apply,
      ← map_smul, ← matToEndCLM_map_exp, matToEndCLM_apply_single]
  have hval : evalIJ (NormedSpace.exp (t • matToEndCLM ι ℝ A) * matToEndCLM ι ℝ A) =
      ((NormedSpace.exp (t • A) * A) i j) := by
    simp only [evalIJ, ContinuousLinearMap.comp_apply, ContinuousLinearMap.proj_apply,
      ContinuousLinearMap.apply_apply, ← map_smul, ← matToEndCLM_map_exp, ← map_mul,
      matToEndCLM_apply_single]
  rwa [hfun, hval] at hcomp

/-- Fermionic quadratic Hamiltonian `H = i ∑_{μ,ν} h_{μν} γ_μ γ_ν` (`main.tex:111`). -/
noncomputable def quadraticHamiltonian {n : ℕ}
    (h : Matrix (Fin (2 * n)) (Fin (2 * n)) ℝ) :
    Matrix (Fin n → Bool) (Fin n → Bool) ℂ :=
  Complex.I • ∑ μ : Fin (2 * n), ∑ ν : Fin (2 * n),
    (h μ ν : ℂ) • (majorana μ * majorana ν)

/-- For real skew-symmetric `h`, the quadratic Hamiltonian `H(h)` is Hermitian. -/
theorem quadraticHamiltonian_isHermitian {n : ℕ}
    {h : Matrix (Fin (2 * n)) (Fin (2 * n)) ℝ} (hh : hᵀ = -h) :
    Matrix.IsHermitian (quadraticHamiltonian h) := by
  rw [Matrix.IsHermitian, quadraticHamiltonian, Matrix.conjTranspose_smul,
      Complex.star_def, Complex.conj_I, neg_smul]
  simp only [Matrix.conjTranspose_sum, Matrix.conjTranspose_smul, Matrix.conjTranspose_mul,
    majorana_conjTranspose, Complex.star_def, Complex.conj_ofReal]
  rw [Finset.sum_comm, ← smul_neg, ← Finset.sum_neg_distrib]
  congr 1
  refine Finset.sum_congr rfl fun μ _ => ?_
  rw [← Finset.sum_neg_distrib]
  refine Finset.sum_congr rfl fun ν _ => ?_
  have hskew : h ν μ = -h μ ν := by
    have := congr_fun (congr_fun hh μ) ν
    simpa [Matrix.transpose_apply, Matrix.neg_apply] using this
  rw [hskew, Complex.ofReal_neg, neg_smul, neg_neg]

/-- Fermionic Gaussian unitary `M = exp(i H(h))` (`main.tex:111`). -/
noncomputable def gaussianOfSkew {n : ℕ}
    (h : Matrix (Fin (2 * n)) (Fin (2 * n)) ℝ) :
    Matrix (Fin n → Bool) (Fin n → Bool) ℂ :=
  NormedSpace.exp (Complex.I • quadraticHamiltonian h)

/-- The matchgate / Gaussian group `𝒢_n` (`main.tex:110-156`). -/
def gaussianGroup (n : ℕ) : Set (Matrix (Fin n → Bool) (Fin n → Bool) ℂ) :=
  {M | ∃ (h : Matrix (Fin (2 * n)) (Fin (2 * n)) ℝ), hᵀ = -h ∧ M = gaussianOfSkew h}

/-- Membership characterization of the Gaussian group `𝒢_n`. -/
theorem mem_gaussianGroup_iff {n : ℕ} {M : Matrix (Fin n → Bool) (Fin n → Bool) ℂ} :
    M ∈ gaussianGroup n ↔
      ∃ (h : Matrix (Fin (2 * n)) (Fin (2 * n)) ℝ), hᵀ = -h ∧ M = gaussianOfSkew h := by
  rfl

/-- `gaussianOfSkew h` is unitary whenever `hᵀ = -h`. -/
theorem gaussianOfSkew_mem_unitaryGroup {n : ℕ}
    {h : Matrix (Fin (2 * n)) (Fin (2 * n)) ℝ} (hh : hᵀ = -h) :
    gaussianOfSkew h ∈ Matrix.unitaryGroup (Fin n → Bool) ℂ := by
  have hA : (Complex.I • quadraticHamiltonian h)ᴴ = -(Complex.I • quadraticHamiltonian h) := by
    rw [Matrix.conjTranspose_smul, Complex.star_def, Complex.conj_I,
        (quadraticHamiltonian_isHermitian hh).eq, neg_smul]
  rw [Matrix.mem_unitaryGroup_iff, Matrix.star_eq_conjTranspose, gaussianOfSkew,
      ← Matrix.exp_conjTranspose, hA,
      ← Matrix.exp_add_of_commute (Complex.I • quadraticHamiltonian h) _
        (Commute.neg_right (Commute.refl _)),
      add_neg_cancel, NormedSpace.exp_zero]

/-- Commutator `[i H(h), γ_α] = 4 ∑_ν h_{αν} γ_ν` for skew-symmetric `h`. -/
theorem commutator_i_quadraticHamiltonian_majorana {n : ℕ}
    {h : Matrix (Fin (2 * n)) (Fin (2 * n)) ℝ} (hh : hᵀ = -h) (α : Fin (2 * n)) :
    (Complex.I • quadraticHamiltonian h) * majorana α -
        majorana α * (Complex.I • quadraticHamiltonian h) =
      ∑ ν : Fin (2 * n), ((4 • h) α ν : ℂ) • majorana ν := by
  have hskew : ∀ μ ν, h ν μ = -h μ ν := fun μ ν => by
    have := congr_fun (congr_fun hh μ) ν
    simpa [Matrix.transpose_apply, Matrix.neg_apply] using this
  have hdiag : ∀ μ, h μ μ = 0 := fun μ => by
    have := hskew μ μ; linarith
  have hiH : Complex.I • quadraticHamiltonian h =
      -∑ μ : Fin (2 * n), ∑ ν : Fin (2 * n), (h μ ν : ℂ) • (majorana μ * majorana ν) := by
    rw [quadraticHamiltonian, smul_smul, Complex.I_mul_I, neg_one_smul]
  rw [hiH, neg_mul, Matrix.mul_neg, sub_neg_eq_add, add_comm, ← sub_eq_add_neg,
      Finset.mul_sum, Finset.sum_mul, ← Finset.sum_sub_distrib]
  have hcomm : ∀ μ ν : Fin (2 * n),
      (h μ ν : ℂ) • (majorana α * (majorana μ * majorana ν) -
        (majorana μ * majorana ν) * majorana α) =
      (if α = μ then ((2 : ℂ) * (h μ ν : ℂ)) • majorana ν else 0) +
      (if α = ν then (-((2 : ℂ) * (h μ ν : ℂ))) • majorana μ else 0) := by
    intro μ ν
    by_cases hμν : μ = ν
    · subst hμν
      simp [hdiag μ]
    · by_cases hαμ : α = μ
      · subst hαμ
        have hαν : α ≠ ν := hμν
        simp only [↓reduceIte, hαν, add_zero]
        have h1 : majorana α * (majorana α * majorana ν) = majorana ν := by
          rw [← mul_assoc, majorana_mul_self, one_mul]
        have h2 : (majorana α * majorana ν) * majorana α = -(majorana ν) := by
          rw [mul_assoc, majorana_anticomm (Ne.symm hαν), mul_neg, ← mul_assoc,
              majorana_mul_self, one_mul]
        rw [h1, h2, sub_neg_eq_add, ← two_smul ℂ (majorana ν), smul_smul, mul_comm]
      · by_cases hαν : α = ν
        · subst hαν
          simp only [hαμ, ↓reduceIte, zero_add]
          have h1 : majorana α * (majorana μ * majorana α) = -(majorana μ) := by
            rw [← mul_assoc, majorana_anticomm hαμ, neg_mul, mul_assoc, majorana_mul_self, mul_one]
          have h2 : (majorana μ * majorana α) * majorana α = majorana μ := by
            rw [mul_assoc, majorana_mul_self, mul_one]
          rw [h1, h2, sub_eq_add_neg, ← neg_add, ← two_smul ℂ (majorana μ), smul_neg, smul_smul,
              neg_smul, mul_comm]
        · simp only [hαμ, hαν, ↓reduceIte, add_zero]
          have h1 : majorana α * (majorana μ * majorana ν) =
              (majorana μ * majorana ν) * majorana α := by
            rw [← mul_assoc, majorana_anticomm hαμ, neg_mul, mul_assoc, majorana_anticomm hαν,
                mul_neg, neg_neg, mul_assoc]
          rw [h1, sub_self, smul_zero]
  have hstep :
      (∑ μ : Fin (2 * n), (majorana α * ∑ ν, (h μ ν : ℂ) • (majorana μ * majorana ν) -
        (∑ ν, (h μ ν : ℂ) • (majorana μ * majorana ν)) * majorana α)) =
      ∑ μ : Fin (2 * n), ∑ ν : Fin (2 * n),
        ((if α = μ then ((2 : ℂ) * (h μ ν : ℂ)) • majorana ν else 0) +
         (if α = ν then (-((2 : ℂ) * (h μ ν : ℂ))) • majorana μ else 0)) := by
    refine Finset.sum_congr rfl fun μ _ => ?_
    rw [Finset.mul_sum, Finset.sum_mul, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun ν _ => ?_
    rw [Matrix.mul_smul, Matrix.smul_mul, ← smul_sub]
    exact hcomm μ ν
  rw [hstep]
  simp only [Finset.sum_add_distrib]
  have hfirst :
      (∑ μ : Fin (2 * n), ∑ ν : Fin (2 * n),
        if α = μ then ((2 : ℂ) * (h μ ν : ℂ)) • majorana ν else 0) =
      ∑ ν : Fin (2 * n), ((2 : ℂ) * (h α ν : ℂ)) • majorana ν := by
    rw [Finset.sum_eq_single α (fun μ _ hμα => by simp [Ne.symm hμα]) (by simp)]
    simp
  have hsecond :
      (∑ μ : Fin (2 * n), ∑ ν : Fin (2 * n),
        if α = ν then (-((2 : ℂ) * (h μ ν : ℂ))) • majorana μ else 0) =
      ∑ ν : Fin (2 * n), ((2 : ℂ) * (h α ν : ℂ)) • majorana ν := by
    rw [Finset.sum_comm]
    rw [Finset.sum_eq_single α (fun ν _ hνα => by simp [Ne.symm hνα]) (by simp)]
    refine Finset.sum_congr rfl fun μ _ => ?_
    simp only [↓reduceIte, hskew α μ, Complex.ofReal_neg, mul_neg, neg_neg]
  rw [hfirst, hsecond, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun ν _ => ?_
  rw [← add_smul]
  congr 1
  simp only [Matrix.smul_apply]
  push_cast
  ring

/-- Fundamental conjugation action of a Gaussian operation (`main.tex:117-119`):
`M γ_μ M† = ∑_ν (exp (4h))_{μν} γ_ν`. -/
theorem gaussianOfSkew_conj_majorana {n : ℕ}
    {h : Matrix (Fin (2 * n)) (Fin (2 * n)) ℝ} (hh : hᵀ = -h) (μ : Fin (2 * n)) :
    gaussianOfSkew h * majorana μ * (gaussianOfSkew h)ᴴ =
      ∑ ν : Fin (2 * n), ((NormedSpace.exp (4 • h) : Matrix _ _ ℝ) μ ν : ℂ) • majorana ν := by
  let A : Matrix (Fin n → Bool) (Fin n → Bool) ℂ := Complex.I • quadraticHamiltonian h
  let B : Matrix (Fin (2 * n)) (Fin (2 * n)) ℝ := 4 • h
  let TA : ((Fin n → Bool) → ℂ) →L[ℂ] ((Fin n → Bool) → ℂ) := matToEndCLM (Fin n → Bool) ℂ A
  let g : ℝ → ((Fin n → Bool) → ℂ) →L[ℂ] ((Fin n → Bool) → ℂ) := fun t =>
    ∑ ν : Fin (2 * n), ((NormedSpace.exp (t • B) : Matrix _ _ ℝ) μ ν : ℂ) •
      matToEndCLM (Fin n → Bool) ℂ (majorana ν)
  let F : ℝ → ((Fin n → Bool) → ℂ) →L[ℂ] ((Fin n → Bool) → ℂ) := fun t =>
    NormedSpace.exp (t • (-TA)) * g t * NormedSpace.exp (t • TA)
  have hg_deriv : ∀ t : ℝ, HasDerivAt g (TA * g t - g t * TA) t := by
    intro t
    have hterm : ∀ ν : Fin (2 * n),
        HasDerivAt
          (fun u : ℝ => ((NormedSpace.exp (u • B) : Matrix _ _ ℝ) μ ν : ℂ) •
            matToEndCLM (Fin n → Bool) ℂ (majorana ν))
          ((((NormedSpace.exp (t • B) * B : Matrix _ _ ℝ) μ ν : ℂ)) •
            matToEndCLM (Fin n → Bool) ℂ (majorana ν)) t := by
      intro ν
      have hcoord := hasDerivAt_matExp_smul_real_apply B t μ ν
      have hsmul : HasDerivAt (fun u : ℝ =>
          ((NormedSpace.exp (u • B) : Matrix _ _ ℝ) μ ν) •
            matToEndCLM (Fin n → Bool) ℂ (majorana ν))
          (((NormedSpace.exp (t • B) * B : Matrix _ _ ℝ) μ ν) •
            matToEndCLM (Fin n → Bool) ℂ (majorana ν)) t :=
        hcoord.smul_const (matToEndCLM (Fin n → Bool) ℂ (majorana ν))
      simpa [Complex.real_smul] using hsmul
    have hsum := HasDerivAt.fun_sum (u := Finset.univ) fun ν _ => hterm ν
    convert hsum using 1
    rw [Finset.mul_sum, Finset.sum_mul, ← Finset.sum_sub_distrib]
    have hcomm : ∀ α : Fin (2 * n),
        TA * matToEndCLM (Fin n → Bool) ℂ (majorana α) -
            matToEndCLM (Fin n → Bool) ℂ (majorana α) * TA =
          ∑ ν : Fin (2 * n), (B α ν : ℂ) • matToEndCLM (Fin n → Bool) ℂ (majorana ν) := by
      intro α
      have h0 := congr_arg (matToEndCLM (Fin n → Bool) ℂ)
        (commutator_i_quadraticHamiltonian_majorana hh α)
      rw [map_sub, map_mul, map_mul, map_sum] at h0
      exact h0.trans (Finset.sum_congr rfl fun ν _ => map_smul _ _ _)
    calc
      ∑ α : Fin (2 * n),
          (TA * (((NormedSpace.exp (t • B)) μ α : ℂ) •
              matToEndCLM (Fin n → Bool) ℂ (majorana α)) -
           (((NormedSpace.exp (t • B)) μ α : ℂ) •
              matToEndCLM (Fin n → Bool) ℂ (majorana α)) * TA)
        = ∑ α : Fin (2 * n),
            ((NormedSpace.exp (t • B)) μ α : ℂ) •
              (TA * matToEndCLM (Fin n → Bool) ℂ (majorana α) -
                matToEndCLM (Fin n → Bool) ℂ (majorana α) * TA) := by
          refine Finset.sum_congr rfl fun α _ => by
            rw [mul_smul_comm, smul_mul_assoc, ← smul_sub]
      _ = ∑ α : Fin (2 * n), ∑ ν : Fin (2 * n),
            (((NormedSpace.exp (t • B)) μ α * B α ν : ℝ) : ℂ) •
              matToEndCLM (Fin n → Bool) ℂ (majorana ν) := by
          refine Finset.sum_congr rfl fun α _ => ?_
          rw [hcomm α, Finset.smul_sum]
          refine Finset.sum_congr rfl fun ν _ => by
            rw [smul_smul, Complex.ofReal_mul]
      _ = ∑ ν : Fin (2 * n),
            (((NormedSpace.exp (t • B) * B) μ ν : ℝ) : ℂ) •
              matToEndCLM (Fin n → Bool) ℂ (majorana ν) := by
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun ν _ => ?_
          rw [Matrix.mul_apply, Complex.ofReal_sum, Finset.sum_smul]
  have hF_deriv : ∀ t : ℝ, HasDerivAt F 0 t := by
    intro t
    have h1 : HasDerivAt (fun u : ℝ => NormedSpace.exp (u • (-TA)))
        (NormedSpace.exp (t • (-TA)) * (-TA)) t := hasDerivAt_exp_smul_const (-TA) t
    have h2 : HasDerivAt (fun u : ℝ => NormedSpace.exp (u • TA))
        (TA * NormedSpace.exp (t • TA)) t := hasDerivAt_exp_smul_const' TA t
    have hprod := (h1.mul (hg_deriv t)).mul h2
    convert hprod using 1
    simp only [Pi.mul_apply, mul_neg, neg_mul, mul_sub, sub_mul, add_mul, mul_assoc]
    abel
  have hF_const : F 1 = F 0 := is_const_of_deriv_eq_zero
    (fun t => (hF_deriv t).differentiableAt) (fun t => (hF_deriv t).deriv) 1 0
  have hF0 : F 0 = matToEndCLM (Fin n → Bool) ℂ (majorana μ) := by
    simp only [F, g, zero_smul, NormedSpace.exp_zero, one_mul, mul_one, Matrix.one_apply]
    rw [Finset.sum_eq_single μ (fun ν _ hν => by simp [Ne.symm hν]) (by simp)]
    simp
  have hF1 : F 1 = NormedSpace.exp (-TA) * g 1 * NormedSpace.exp TA := by
    simp [F]
  have hconj : (gaussianOfSkew h)ᴴ = NormedSpace.exp (-A) := by
    have hskew : Aᴴ = -A := by
      dsimp only [A]
      rw [Matrix.conjTranspose_smul, Complex.star_def, Complex.conj_I,
          (quadraticHamiltonian_isHermitian hh).eq, neg_smul]
    rw [gaussianOfSkew, ← Matrix.exp_conjTranspose, hskew]
  have hunit : NormedSpace.exp A * NormedSpace.exp (-A) = 1 := by
    rw [← Matrix.exp_add_of_commute A (-A) (Commute.neg_right (Commute.refl A)), add_neg_cancel,
        NormedSpace.exp_zero]
  have hg1 : g 1 = matToEndCLM (Fin n → Bool) ℂ (∑ ν : Fin (2 * n),
      ((NormedSpace.exp (4 • h) : Matrix _ _ ℝ) μ ν : ℂ) • majorana ν) := by
    simp only [g, B, one_smul, map_sum]
    refine Finset.sum_congr rfl fun ν _ => (map_smul _ _ _).symm
  have hEq_clm : matToEndCLM (Fin n → Bool) ℂ (NormedSpace.exp (-A) *
      (∑ ν : Fin (2 * n), ((NormedSpace.exp (4 • h) : Matrix _ _ ℝ) μ ν : ℂ) • majorana ν) *
      NormedSpace.exp A) = matToEndCLM (Fin n → Bool) ℂ (majorana μ) := by
    rw [map_mul, map_mul, matToEndCLM_map_exp, matToEndCLM_map_exp, map_neg, ← hg1, ← hF1,
        hF_const, hF0]
  have hEq : NormedSpace.exp (-A) *
      (∑ ν : Fin (2 * n), ((NormedSpace.exp (4 • h) : Matrix _ _ ℝ) μ ν : ℂ) • majorana ν) *
      NormedSpace.exp A = majorana μ :=
    (matToEndCLM (Fin n → Bool) ℂ).injective hEq_clm
  calc
    gaussianOfSkew h * majorana μ * (gaussianOfSkew h)ᴴ
        = NormedSpace.exp A * majorana μ * NormedSpace.exp (-A) := by
            rw [hconj]; rfl
    _ = NormedSpace.exp A *
          (NormedSpace.exp (-A) *
            (∑ ν : Fin (2 * n), ((NormedSpace.exp (4 • h) : Matrix _ _ ℝ) μ ν : ℂ) • majorana ν) *
            NormedSpace.exp A) * NormedSpace.exp (-A) := by rw [hEq]
    _ = (NormedSpace.exp A * NormedSpace.exp (-A)) *
          (∑ ν : Fin (2 * n), ((NormedSpace.exp (4 • h) : Matrix _ _ ℝ) μ ν : ℂ) • majorana ν) *
          (NormedSpace.exp A * NormedSpace.exp (-A)) := by noncomm_ring
    _ = ∑ ν : Fin (2 * n), ((NormedSpace.exp (4 • h) : Matrix _ _ ℝ) μ ν : ℂ) • majorana ν := by
          rw [hunit, one_mul, mul_one]

/-- For real skew-symmetric `h`, `exp (4 • h) ∈ SO(2n)` (`main.tex:119`). -/
theorem exp_four_smul_mem_specialOrthogonalGroup {n : ℕ}
    {h : Matrix (Fin (2 * n)) (Fin (2 * n)) ℝ} (hh : hᵀ = -h) :
    (NormedSpace.exp (4 • h) : Matrix (Fin (2 * n)) (Fin (2 * n)) ℝ) ∈
      Matrix.specialOrthogonalGroup (Fin (2 * n)) ℝ := by
  have horth : ∀ s : ℝ,
      (NormedSpace.exp (s • (4 • h)) : Matrix (Fin (2 * n)) (Fin (2 * n)) ℝ) ∈
        Matrix.orthogonalGroup (Fin (2 * n)) ℝ := by
    intro s
    rw [Matrix.mem_orthogonalGroup_iff]
    have h4h : (4 • h)ᵀ = -(4 • h) := by
      rw [Matrix.transpose_smul, hh, smul_neg]
    have htr : (s • (4 • h))ᵀ = -(s • (4 • h)) := by
      rw [Matrix.transpose_smul, h4h, smul_neg]
    have hstar : (NormedSpace.exp (s • (4 • h)) : Matrix (Fin (2 * n)) (Fin (2 * n)) ℝ)ᵀ =
        NormedSpace.exp (-(s • (4 • h))) := by
      rw [← Matrix.exp_transpose, htr]
    rw [hstar,
        ← Matrix.exp_add_of_commute (s • (4 • h)) (-(s • (4 • h)))
          (Commute.neg_right (Commute.refl (s • (4 • h)))),
        add_neg_cancel, NormedSpace.exp_zero]
  rw [Matrix.mem_specialOrthogonalGroup_iff]
  refine ⟨by simpa using horth 1, ?_⟩
  have hsq : Set.EqOn ((fun s : ℝ => (NormedSpace.exp (s • (4 • h))).det) ^ 2)
      ((fun _ : ℝ => (1 : ℝ)) ^ 2) Set.univ := by
    intro s _
    simp only [Pi.pow_apply]
    have h1 : (NormedSpace.exp (s • (4 • h)) : Matrix (Fin (2 * n)) (Fin (2 * n)) ℝ) *
        (NormedSpace.exp (s • (4 • h)))ᵀ = 1 :=
      (Matrix.mem_orthogonalGroup_iff (n := Fin (2 * n)) (R := ℝ)).mp (horth s)
    have hdet := congr_arg Matrix.det h1
    rw [Matrix.det_mul, Matrix.det_transpose, Matrix.det_one] at hdet
    nlinarith
  have hcont : Continuous (fun s : ℝ => (NormedSpace.exp (s • (4 • h))).det) := by
    have hcoord : ∀ i j, Continuous (fun s : ℝ => (NormedSpace.exp (s • (4 • h))) i j) := fun i j =>
      Differentiable.continuous fun s =>
        (hasDerivAt_matExp_smul_real_apply (4 • h) s i j).differentiableAt
    have hmat : Continuous (fun s : ℝ =>
        (NormedSpace.exp (s • (4 • h)) : Matrix (Fin (2 * n)) (Fin (2 * n)) ℝ)) :=
      continuous_matrix hcoord
    exact hmat.matrix_det
  have hone := (isPreconnected_univ : IsPreconnected (Set.univ : Set ℝ)).eq_of_sq_eq
    (f := fun s : ℝ => (NormedSpace.exp (s • (4 • h))).det) (g := fun _ : ℝ => (1 : ℝ))
    hcont.continuousOn continuous_const.continuousOn hsq (by intro _ _; norm_num)
    (y := 0) (by simp) (by simp)
  simpa using hone (Set.mem_univ (1 : ℝ))

/-- Householder Majorana unitary `W_a = γ_{[2n]} (∑_ν a_ν γ_ν)` implementing the Householder
reflection `I - 2 a aᵀ` on the Majorana generators. -/
noncomputable def householderMajorana {n : ℕ} (a : Fin (2 * n) → ℝ) :
    Matrix (Fin n → Bool) (Fin n → Bool) ℂ :=
  majoranaMonomial Finset.univ * ∑ ν : Fin (2 * n), (a ν : ℂ) • majorana ν

/-- `∑_ν a_ν γ_ν` squares to `(∑_ν a_ν^2) • I`. -/
theorem linearComb_majorana_mul_self {n : ℕ} (a : Fin (2 * n) → ℝ) :
    (∑ ν : Fin (2 * n), (a ν : ℂ) • majorana ν) *
        (∑ ν : Fin (2 * n), (a ν : ℂ) • majorana ν) =
      ((∑ ν : Fin (2 * n), a ν ^ 2 : ℝ) : ℂ) • (1 : Matrix (Fin n → Bool) (Fin n → Bool) ℂ) := by
  rw [Finset.sum_mul]
  have hdouble :
      (∑ μ : Fin (2 * n), ((a μ : ℂ) • majorana μ) * ∑ ν, (a ν : ℂ) • majorana ν) =
      ∑ μ : Fin (2 * n), ∑ ν : Fin (2 * n),
        ((a μ * a ν : ℝ) : ℂ) • (majorana μ * majorana ν) := by
    refine Finset.sum_congr rfl fun μ _ => ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun ν _ => ?_
    rw [Matrix.smul_mul, Matrix.mul_smul, smul_smul, Complex.ofReal_mul]
  rw [hdouble]
  have hsym :
      (2 : ℂ) • (∑ μ : Fin (2 * n), ∑ ν : Fin (2 * n),
        ((a μ * a ν : ℝ) : ℂ) • (majorana μ * majorana ν)) =
      ∑ μ : Fin (2 * n), ∑ ν : Fin (2 * n),
        ((a μ * a ν : ℝ) : ℂ) • (majorana μ * majorana ν + majorana ν * majorana μ) := by
    rw [two_smul]
    conv_lhs =>
      arg 2
      rw [Finset.sum_comm]
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun μ _ => ?_
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun ν _ => ?_
    rw [mul_comm (a ν) (a μ), smul_add]
  have h2 : (2 : ℂ) • (∑ μ : Fin (2 * n), ∑ ν : Fin (2 * n),
        ((a μ * a ν : ℝ) : ℂ) • (majorana μ * majorana ν)) =
      (2 : ℂ) • (((∑ ν : Fin (2 * n), a ν ^ 2 : ℝ) : ℂ) •
        (1 : Matrix (Fin n → Bool) (Fin n → Bool) ℂ)) := by
    rw [hsym]
    simp only [majorana_anticommutator, smul_smul]
    have hdiag : ∀ μ : Fin (2 * n),
        (∑ ν : Fin (2 * n),
          (((a μ * a ν : ℝ) : ℂ) * if μ = ν then (2 : ℂ) else 0) •
            (1 : Matrix (Fin n → Bool) (Fin n → Bool) ℂ)) =
        ((2 : ℂ) * ((a μ ^ 2 : ℝ) : ℂ)) • (1 : Matrix (Fin n → Bool) (Fin n → Bool) ℂ) := by
      intro μ
      rw [Finset.sum_eq_single μ (fun ν _ hν => by simp [Ne.symm hν]) (by simp)]
      simp only [↓reduceIte, sq]
      rw [mul_comm]
    simp only [hdiag, ← Finset.sum_smul, ← Finset.mul_sum, Complex.ofReal_sum]
  exact smul_right_injective _ (by norm_num : (2 : ℂ) ≠ 0) h2

/-- A real linear combination `∑_ν a_ν γ_ν` with `∑ a_ν^2 = 1` is unitary. -/
theorem linearComb_majorana_mem_unitaryGroup {n : ℕ} {a : Fin (2 * n) → ℝ}
    (ha : ∑ ν : Fin (2 * n), a ν ^ 2 = 1) :
    (∑ ν : Fin (2 * n), (a ν : ℂ) • majorana ν) ∈ Matrix.unitaryGroup (Fin n → Bool) ℂ := by
  rw [Matrix.mem_unitaryGroup_iff, Matrix.star_eq_conjTranspose]
  have hherm : (∑ ν : Fin (2 * n), (a ν : ℂ) • majorana ν)ᴴ =
      ∑ ν : Fin (2 * n), (a ν : ℂ) • majorana ν := by
    rw [Matrix.conjTranspose_sum]
    refine Finset.sum_congr rfl fun ν _ => by
      rw [Matrix.conjTranspose_smul, Complex.star_def, Complex.conj_ofReal, majorana_conjTranspose]
  rw [hherm, linearComb_majorana_mul_self, ha, Complex.ofReal_one, one_smul]

/-- `householderMajorana a` is unitary whenever `∑_ν a_ν^2 = 1`. -/
theorem householderMajorana_mem_unitaryGroup {n : ℕ} {a : Fin (2 * n) → ℝ}
    (ha : ∑ ν : Fin (2 * n), a ν ^ 2 = 1) :
    householderMajorana a ∈ Matrix.unitaryGroup (Fin n → Bool) ℂ :=
  mul_mem (majoranaMonomial_mem_unitaryGroup Finset.univ)
    (linearComb_majorana_mem_unitaryGroup ha)

/-- Conjugation by `∑_ν a_ν γ_ν` acts by the negated Householder reflection `2 a aᵀ - I`. -/
theorem linearComb_majorana_conj_majorana {n : ℕ} {a : Fin (2 * n) → ℝ}
    (ha : ∑ ν : Fin (2 * n), a ν ^ 2 = 1) (μ : Fin (2 * n)) :
    (∑ ν : Fin (2 * n), (a ν : ℂ) • majorana ν) * majorana μ *
        (∑ ν : Fin (2 * n), (a ν : ℂ) • majorana ν)ᴴ =
      ∑ ν : Fin (2 * n), (((2 * a μ * a ν - if μ = ν then 1 else 0 : ℝ) : ℂ)) • majorana ν := by
  set H := ∑ ν : Fin (2 * n), (a ν : ℂ) • majorana ν
  have hH_herm : Hᴴ = H := by
    rw [Matrix.conjTranspose_sum]
    refine Finset.sum_congr rfl fun ν _ => by
      rw [Matrix.conjTranspose_smul, Complex.star_def, Complex.conj_ofReal, majorana_conjTranspose]
  have hH_sq : H * H = 1 := by
    rw [linearComb_majorana_mul_self, ha, Complex.ofReal_one, one_smul]
  have hanti : H * majorana μ + majorana μ * H = ((2 * a μ : ℝ) : ℂ) • 1 := by
    dsimp only [H]
    rw [Finset.sum_mul, Finset.mul_sum, ← Finset.sum_add_distrib]
    have hterm : ∀ ν : Fin (2 * n),
        ((a ν : ℂ) • majorana ν) * majorana μ + majorana μ * ((a ν : ℂ) • majorana ν) =
        ((a ν : ℂ) * if ν = μ then (2 : ℂ) else 0) •
          (1 : Matrix (Fin n → Bool) (Fin n → Bool) ℂ) := by
      intro ν
      rw [Matrix.smul_mul, Matrix.mul_smul, ← smul_add, majorana_anticommutator, smul_smul]
    simp only [hterm]
    rw [Finset.sum_eq_single μ (fun ν _ hν => by simp [hν]) (by simp)]
    simp only [↓reduceIte, Complex.ofReal_mul, Complex.ofReal_ofNat]
    rw [mul_comm]
  have hHγ : H * majorana μ = ((2 * a μ : ℝ) : ℂ) • 1 - majorana μ * H :=
    eq_sub_of_add_eq hanti
  rw [hH_herm, hHγ, Matrix.sub_mul, Matrix.smul_mul, one_mul, mul_assoc, hH_sq, mul_one]
  have hμ : majorana μ =
      ∑ ν : Fin (2 * n), ((if μ = ν then (1 : ℝ) else 0 : ℝ) : ℂ) • majorana ν := by
    rw [Finset.sum_eq_single μ (fun ν _ hν => by simp [Ne.symm hν]) (by simp)]
    simp
  conv_lhs =>
    arg 1; dsimp only [H]; rw [Finset.smul_sum]
  conv_lhs =>
    arg 2; rw [hμ]
  rw [← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun ν _ => ?_
  rw [smul_smul, ← sub_smul]
  congr 1
  split_ifs <;> push_cast <;> ring

/-- Conjugation by `householderMajorana a` acts by the Householder reflection `I - 2 a aᵀ`. -/
theorem householderMajorana_conj_majorana {n : ℕ} {a : Fin (2 * n) → ℝ}
    (ha : ∑ ν : Fin (2 * n), a ν ^ 2 = 1) (μ : Fin (2 * n)) :
    householderMajorana a * majorana μ * (householderMajorana a)ᴴ =
      ∑ ν : Fin (2 * n), (((if μ = ν then 1 else 0 : ℝ) - 2 * a μ * a ν : ℝ) : ℂ) •
        majorana ν := by
  set H := ∑ ν : Fin (2 * n), (a ν : ℂ) • majorana ν
  have hγ_univ : ∀ ν : Fin (2 * n),
      majoranaMonomial Finset.univ * majorana ν * (majoranaMonomial Finset.univ)ᴴ =
        -(majorana ν) := by
    intro ν
    rw [majoranaMonomial_conj_majorana, ite_eq_left (Finset.mem_univ ν), Finset.card_univ,
        Fintype.card_fin]
    have hodd : Odd (2 * n - 1) := by
      have hpos : 0 < 2 * n := Nat.pos_of_ne_zero (by intro h0; exact Fin.elim0 (h0 ▸ ν))
      exact ⟨n - 1, by omega⟩
    rw [hodd.neg_one_pow, neg_one_smul]
  rw [householderMajorana, Matrix.conjTranspose_mul]
  calc
    majoranaMonomial Finset.univ * H * majorana μ * (Hᴴ * (majoranaMonomial Finset.univ)ᴴ)
        = majoranaMonomial Finset.univ * (H * majorana μ * Hᴴ) *
            (majoranaMonomial Finset.univ)ᴴ := by noncomm_ring
    _ = majoranaMonomial Finset.univ *
          (∑ ν : Fin (2 * n),
            (((2 * a μ * a ν - if μ = ν then 1 else 0 : ℝ) : ℂ)) • majorana ν) *
          (majoranaMonomial Finset.univ)ᴴ := by rw [linearComb_majorana_conj_majorana ha μ]
    _ = ∑ ν : Fin (2 * n), (((2 * a μ * a ν - if μ = ν then 1 else 0 : ℝ) : ℂ)) •
          (majoranaMonomial Finset.univ * majorana ν * (majoranaMonomial Finset.univ)ᴴ) := by
          rw [Finset.mul_sum, Finset.sum_mul]
          refine Finset.sum_congr rfl fun ν _ => by rw [Matrix.mul_smul, Matrix.smul_mul]
    _ = ∑ ν : Fin (2 * n),
          (((if μ = ν then 1 else 0 : ℝ) - 2 * a μ * a ν : ℝ) : ℂ) • majorana ν := by
          refine Finset.sum_congr rfl fun ν _ => ?_
          rw [hγ_univ ν, smul_neg, ← neg_smul]
          congr 1
          split_ifs <;> push_cast <;> ring

private noncomputable def householderMatrix {m : ℕ} (a : Fin m → ℝ) : Matrix (Fin m) (Fin m) ℝ :=
  fun i j => (if i = j then 1 else 0) - 2 * a i * a j

private theorem householderMatrix_mem_orthogonalGroup {m : ℕ} {a : Fin m → ℝ}
    (ha : ∑ i : Fin m, a i ^ 2 = 1) :
    householderMatrix a ∈ Matrix.orthogonalGroup (Fin m) ℝ := by
  rw [Matrix.mem_orthogonalGroup_iff]
  ext i j
  simp only [Matrix.mul_apply, Matrix.transpose_apply, householderMatrix, Matrix.one_apply]
  have hterm : ∀ k : Fin m,
      ((if i = k then (1 : ℝ) else 0) - 2 * a i * a k) *
        ((if j = k then 1 else 0) - 2 * a j * a k) =
      (if i = k ∧ j = k then (1 : ℝ) else 0) -
        (if i = k then 2 * a j * a k else 0) -
        (if j = k then 2 * a i * a k else 0) +
        4 * a i * a j * a k ^ 2 := by
    intro k
    by_cases hik : i = k <;> by_cases hjk : j = k <;> simp [hik, hjk] <;> ring
  simp_rw [hterm, Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum, ha, mul_one]
  have h1 : (∑ k : Fin m, if i = k ∧ j = k then (1 : ℝ) else 0) = if i = j then 1 else 0 := by
    by_cases hij : i = j
    · subst hij
      rw [ite_eq_left rfl, Finset.sum_eq_single i (fun k _ hk => by simp [Ne.symm hk]) (by simp)]
      simp
    · rw [ite_eq_right hij]
      refine Finset.sum_eq_zero fun k _ => ?_
      split_ifs with h
      · exfalso; exact hij (h.1.trans h.2.symm)
      · rfl
  have h2 : (∑ k : Fin m, if i = k then 2 * a j * a k else 0) = 2 * a j * a i := by
    rw [Finset.sum_eq_single i (fun k _ hk => by simp [Ne.symm hk]) (by simp)]; simp
  have h3 : (∑ k : Fin m, if j = k then 2 * a i * a k else 0) = 2 * a i * a j := by
    rw [Finset.sum_eq_single j (fun k _ hk => by simp [Ne.symm hk]) (by simp)]; simp
  rw [h1, h2, h3]
  ring

private theorem householderMatrix_mul_self {m : ℕ} {a : Fin m → ℝ}
    (ha : ∑ i : Fin m, a i ^ 2 = 1) :
    householderMatrix a * householderMatrix a = 1 := by
  have hsym : (householderMatrix a)ᵀ = householderMatrix a := by
    ext i j
    simp only [Matrix.transpose_apply, householderMatrix, eq_comm (a := j) (b := i)]
    ring
  have horth : householderMatrix a * (householderMatrix a)ᵀ = 1 :=
    (Matrix.mem_orthogonalGroup_iff (n := Fin m) (R := ℝ)).mp
      (householderMatrix_mem_orthogonalGroup ha)
  rwa [hsym] at horth

/-- Cartan–Dieudonné lifting via Householder reflections: every orthogonal matrix `Q ∈ O(2n)` is
implemented by a unitary `M ∈ U(2^n)` acting on Majorana generators by
`M γ_μ M† = ∑_ν Q_{μν} γ_ν`. -/
theorem exists_unitary_conj_majorana_of_mem_orthogonalGroup {n : ℕ}
    {Q : Matrix (Fin (2 * n)) (Fin (2 * n)) ℝ}
    (hQ : Q ∈ Matrix.orthogonalGroup (Fin (2 * n)) ℝ) :
    ∃ M ∈ Matrix.unitaryGroup (Fin n → Bool) ℂ,
      ∀ μ : Fin (2 * n), M * majorana μ * Mᴴ = ∑ ν : Fin (2 * n), (Q μ ν : ℂ) • majorana ν := by
  suffices hstep : ∀ (k : ℕ) (Q : Matrix (Fin (2 * n)) (Fin (2 * n)) ℝ),
      Q ∈ Matrix.orthogonalGroup (Fin (2 * n)) ℝ →
      (∀ μ : Fin (2 * n), μ.val + k < 2 * n → Q μ = Pi.single μ 1) →
      ∃ M ∈ Matrix.unitaryGroup (Fin n → Bool) ℂ,
        ∀ μ : Fin (2 * n), M * majorana μ * Mᴴ = ∑ ν : Fin (2 * n), (Q μ ν : ℂ) • majorana ν by
    exact hstep (2 * n) Q hQ (fun μ h => by omega)
  intro k
  induction k with
  | zero =>
    intro Q _ hfix
    refine ⟨1, one_mem _, fun μ => ?_⟩
    have hQμ : Q μ = Pi.single μ 1 := hfix μ (by omega)
    simp only [Matrix.conjTranspose_one, one_mul, mul_one, hQμ]
    rw [Finset.sum_eq_single μ (fun ν _ hν => by simp [Pi.single_eq_of_ne hν]) (by simp)]
    simp
  | succ k ih =>
    intro Q hQ hfix
    by_cases hk : 2 * n ≤ k
    · exact ih Q hQ (fun μ h => hfix μ (by omega))
    · let j : Fin (2 * n) := ⟨2 * n - 1 - k, by omega⟩
      have hj_val : j.val = 2 * n - 1 - k := rfl
      by_cases hrow : Q j = Pi.single j 1
      · refine ih Q hQ fun μ hμ => ?_
        by_cases hlt : μ.val + (k + 1) < 2 * n
        · exact hfix μ hlt
        · have heq : μ = j := Fin.ext (by omega)
          subst heq; exact hrow
      · have hQQT : Q * Qᵀ = 1 :=
          (Matrix.mem_orthogonalGroup_iff (n := Fin (2 * n)) (R := ℝ)).mp hQ
        have hnorm_v : ∑ ν : Fin (2 * n), Q j ν ^ 2 = 1 := by
          have := congr_fun (congr_fun hQQT j) j
          simpa [Matrix.mul_apply, Matrix.transpose_apply, Matrix.one_apply, sq] using this
        have hortho_lt : ∀ i : Fin (2 * n), i.val < j.val → Q j i = 0 := by
          intro i hi
          have hQi : Q i = Pi.single i 1 := hfix i (by omega)
          have hdot := congr_fun (congr_fun hQQT j) i
          have hne : j ≠ i := ne_of_gt hi
          simp only [Matrix.mul_apply, Matrix.transpose_apply, Matrix.one_apply, hne, ↓reduceIte,
            hQi] at hdot
          rw [Finset.sum_eq_single i (fun ν _ hν => by simp [Pi.single_eq_of_ne hν]) (by simp)]
            at hdot
          simpa using hdot
        let ej : Fin (2 * n) → ℝ := Pi.single j 1
        let u : Fin (2 * n) → ℝ := fun ν => Q j ν - ej ν
        have hu_norm_sq : ∑ ν : Fin (2 * n), u ν ^ 2 = 2 * (1 - Q j j) := by
          have hterm : ∀ ν : Fin (2 * n), u ν ^ 2 =
              Q j ν ^ 2 - 2 * Q j ν * ej ν + (ej ν) ^ 2 :=
            fun ν => by dsimp only [u]; ring
          simp_rw [hterm, Finset.sum_add_distrib, Finset.sum_sub_distrib, hnorm_v]
          have hmid : ∑ ν : Fin (2 * n), 2 * Q j ν * ej ν = 2 * Q j j := by
            rw [Finset.sum_eq_single j (fun ν _ hν => by simp [ej, Pi.single_eq_of_ne hν])
                (by simp)]
            simp [ej]
          have hlast : ∑ ν : Fin (2 * n), (ej ν) ^ 2 = 1 := by
            rw [Finset.sum_eq_single j (fun ν _ hν => by simp [ej, Pi.single_eq_of_ne hν])
                (by simp)]
            simp [ej]
          rw [hmid, hlast]; ring
        have hu_pos : 0 < ∑ ν : Fin (2 * n), u ν ^ 2 := by
          have hnn : 0 ≤ ∑ ν : Fin (2 * n), u ν ^ 2 := Finset.sum_nonneg fun _ _ => sq_nonneg _
          refine lt_of_le_of_ne hnn (Ne.symm ?_)
          intro h0
          apply hrow
          funext ν
          have hsq0 : u ν ^ 2 = 0 :=
            (Finset.sum_eq_zero_iff_of_nonneg (fun _ _ => sq_nonneg _)).mp h0 ν (Finset.mem_univ ν)
          have hu0 : u ν = 0 := sq_eq_zero_iff.mp hsq0
          dsimp only [u, ej] at hu0
          linarith
        let r := Real.sqrt (∑ ν : Fin (2 * n), u ν ^ 2)
        have hr_pos : 0 < r := Real.sqrt_pos.mpr hu_pos
        have hr_sq : r ^ 2 = 2 * (1 - Q j j) := by
          dsimp only [r]; rw [Real.sq_sqrt (le_of_lt hu_pos), hu_norm_sq]
        let a : Fin (2 * n) → ℝ := fun ν => u ν / r
        have ha : ∑ ν : Fin (2 * n), a ν ^ 2 = 1 := by
          simp only [a, div_pow, ← Finset.sum_div, r, Real.sq_sqrt (le_of_lt hu_pos)]
          exact div_self (ne_of_gt hu_pos)
        let R := householderMatrix a
        have hR : R ∈ Matrix.orthogonalGroup (Fin (2 * n)) ℝ :=
          householderMatrix_mem_orthogonalGroup ha
        have hQ' : Q * R ∈ Matrix.orthogonalGroup (Fin (2 * n)) ℝ := mul_mem hQ hR
        have ha_lt : ∀ i : Fin (2 * n), i.val < j.val → a i = 0 := by
          intro i hi
          have hne : i ≠ j := ne_of_lt hi
          simp [a, u, ej, hortho_lt i hi, Pi.single_eq_of_ne hne]
        have hfix' : ∀ μ : Fin (2 * n), μ.val + k < 2 * n → (Q * R) μ = Pi.single μ 1 := by
          intro μ hμ
          by_cases hlt : μ.val + (k + 1) < 2 * n
          · have hQμ : Q μ = Pi.single μ 1 := hfix μ hlt
            have hμlt : μ.val < j.val := by omega
            funext ν
            simp only [Matrix.mul_apply, hQμ]
            rw [Finset.sum_eq_single μ (fun α _ hα => by simp [Pi.single_eq_of_ne hα]) (by simp)]
            simp [R, householderMatrix, ha_lt μ hμlt, Pi.single_apply, eq_comm]
          · have heq : μ = j := Fin.ext (by omega)
            subst heq
            funext ν
            simp only [Matrix.mul_apply, R, householderMatrix]
            have hdot_va : ∑ α : Fin (2 * n), Q j α * a α = (1 - Q j j) / r := by
              have hterm : ∀ α : Fin (2 * n), Q j α * a α =
                  (Q j α ^ 2 - Q j α * ej α) / r := fun α => by
                dsimp only [a, u]; ring
              simp_rw [hterm, ← Finset.sum_div, Finset.sum_sub_distrib, hnorm_v]
              congr 1
              have hs : ∑ α : Fin (2 * n), Q j α * ej α = Q j j := by
                rw [Finset.sum_eq_single j (fun α _ hα => by simp [ej, Pi.single_eq_of_ne hα])
                    (by simp)]
                simp [ej]
              rw [hs]
            have hsplit :
                (∑ α : Fin (2 * n), Q j α * ((if α = ν then (1 : ℝ) else 0) - 2 * a α * a ν)) =
                Q j ν - 2 * (∑ α : Fin (2 * n), Q j α * a α) * a ν := by
              have h1 : ∀ α : Fin (2 * n),
                  Q j α * ((if α = ν then (1 : ℝ) else 0) - 2 * a α * a ν) =
                  (if α = ν then Q j α else 0) - 2 * (Q j α * a α) * a ν := fun α => by
                split_ifs <;> ring
              simp_rw [h1, Finset.sum_sub_distrib, ← Finset.sum_mul, ← Finset.mul_sum]
              congr 1
              rw [Finset.sum_eq_single ν (fun α _ hα => by simp [hα]) (by simp)]
              simp
            rw [hsplit, hdot_va]
            have h1sub : 2 * ((1 - Q j j) / r) * a ν = u ν := by
              dsimp only [a]
              have hrne : r ≠ 0 := ne_of_gt hr_pos
              have hrr : r * r = 2 * (1 - Q j j) := by rw [← sq, hr_sq]
              field_simp [hrne]
              linear_combination -(u ν) * hrr
            rw [h1sub]
            dsimp only [u, ej]
            ring
        rcases ih (Q * R) hQ' hfix' with ⟨M', hM', hconj'⟩
        let W := householderMajorana a
        have hW : W ∈ Matrix.unitaryGroup (Fin n → Bool) ℂ :=
          householderMajorana_mem_unitaryGroup ha
        refine ⟨W * M', mul_mem hW hM', fun μ => ?_⟩
        rw [Matrix.conjTranspose_mul]
        calc
          W * M' * majorana μ * (M'ᴴ * Wᴴ)
              = W * (M' * majorana μ * M'ᴴ) * Wᴴ := by noncomm_ring
          _ = W * (∑ α : Fin (2 * n), ((Q * R) μ α : ℂ) • majorana α) * Wᴴ := by
                rw [hconj' μ]
          _ = ∑ α : Fin (2 * n), ((Q * R) μ α : ℂ) • (W * majorana α * Wᴴ) := by
                rw [Finset.mul_sum, Finset.sum_mul]
                refine Finset.sum_congr rfl fun α _ => by rw [Matrix.mul_smul, Matrix.smul_mul]
          _ = ∑ α : Fin (2 * n), ∑ ν : Fin (2 * n),
                (((Q * R) μ α * R α ν : ℝ) : ℂ) • majorana ν := by
                refine Finset.sum_congr rfl fun α _ => ?_
                rw [householderMajorana_conj_majorana ha α, Finset.smul_sum]
                refine Finset.sum_congr rfl fun ν _ => by
                  rw [smul_smul, Complex.ofReal_mul]; rfl
          _ = ∑ ν : Fin (2 * n), (((Q * R * R) μ ν : ℝ) : ℂ) • majorana ν := by
                rw [Finset.sum_comm]
                refine Finset.sum_congr rfl fun ν _ => ?_
                rw [Matrix.mul_apply, Complex.ofReal_sum, Finset.sum_smul]
          _ = ∑ ν : Fin (2 * n), (Q μ ν : ℂ) • majorana ν := by
                rw [Matrix.mul_assoc, householderMatrix_mul_self ha, Matrix.mul_one]

/-- Two-mode Givens matchgate rotation `U = cos(π/8) I + sin(π/8) γ_α γ_β` (`α ≠ β`). -/
noncomputable def givensRotation {n : ℕ} (α β : Fin (2 * n)) :
    Matrix (Fin n → Bool) (Fin n → Bool) ℂ :=
  ((Real.cos (Real.pi / 8) : ℝ) : ℂ) • (1 : Matrix (Fin n → Bool) (Fin n → Bool) ℂ) +
  ((Real.sin (Real.pi / 8) : ℝ) : ℂ) • (majorana α * majorana β)

private theorem cos_sq_sub_sin_sq_pi_div_eight :
    ((Real.cos (Real.pi / 8) : ℝ) : ℂ) * ((Real.cos (Real.pi / 8) : ℝ) : ℂ) -
      ((Real.sin (Real.pi / 8) : ℝ) : ℂ) * ((Real.sin (Real.pi / 8) : ℝ) : ℂ) =
      (((Real.sqrt 2)⁻¹ : ℝ) : ℂ) := by
  have hreal : Real.cos (Real.pi / 8) * Real.cos (Real.pi / 8) -
      Real.sin (Real.pi / 8) * Real.sin (Real.pi / 8) = (Real.sqrt 2)⁻¹ := by
    have h2 : Real.cos (Real.pi / 8) ^ 2 - Real.sin (Real.pi / 8) ^ 2 =
        Real.cos (2 * (Real.pi / 8)) := (Real.cos_two_mul' (Real.pi / 8)).symm
    have harg : 2 * (Real.pi / 8) = Real.pi / 4 := by ring
    rw [harg, Real.cos_pi_div_four] at h2
    have hsq : Real.sqrt 2 * Real.sqrt 2 = 2 := Real.mul_self_sqrt (by norm_num)
    have hpos : Real.sqrt 2 ≠ 0 := by positivity
    have hinv : Real.sqrt 2 / 2 = (Real.sqrt 2)⁻¹ := by
      field_simp [hpos]; linarith
    nlinarith [h2, hinv]
  exact_mod_cast hreal

private theorem two_mul_cos_sin_pi_div_eight :
    (2 : ℂ) * ((Real.cos (Real.pi / 8) : ℝ) : ℂ) * ((Real.sin (Real.pi / 8) : ℝ) : ℂ) =
      (((Real.sqrt 2)⁻¹ : ℝ) : ℂ) := by
  have hreal : 2 * Real.cos (Real.pi / 8) * Real.sin (Real.pi / 8) = (Real.sqrt 2)⁻¹ := by
    have h2 := Real.sin_two_mul (Real.pi / 8)
    have harg : 2 * (Real.pi / 8) = Real.pi / 4 := by ring
    rw [harg, Real.sin_pi_div_four] at h2
    have hsq : Real.sqrt 2 * Real.sqrt 2 = 2 := Real.mul_self_sqrt (by norm_num)
    have hpos : Real.sqrt 2 ≠ 0 := by positivity
    have hinv : Real.sqrt 2 / 2 = (Real.sqrt 2)⁻¹ := by
      field_simp [hpos]; linarith
    linarith
  exact_mod_cast hreal

/-- `givensRotation α β` is unitary for `α ≠ β`. -/
theorem givensRotation_mem_unitaryGroup {n : ℕ} {α β : Fin (2 * n)} (h : α ≠ β) :
    givensRotation α β ∈ Matrix.unitaryGroup (Fin n → Bool) ℂ := by
  rw [Matrix.mem_unitaryGroup_iff, Matrix.star_eq_conjTranspose, givensRotation,
      Matrix.conjTranspose_add, Matrix.conjTranspose_smul, Matrix.conjTranspose_smul,
      Matrix.conjTranspose_one, Matrix.conjTranspose_mul, majorana_conjTranspose,
      majorana_conjTranspose]
  simp only [Complex.star_def, Complex.conj_ofReal]
  have hba : majorana β * majorana α = -(majorana α * majorana β) := majorana_anticomm (Ne.symm h)
  have hsq : (majorana α * majorana β) * (majorana α * majorana β) = -1 := by
    calc
      (majorana α * majorana β) * (majorana α * majorana β)
          = majorana α * (majorana β * majorana α) * majorana β := by noncomm_ring
      _ = -(majorana α * majorana α) * (majorana β * majorana β) := by
          rw [hba]; noncomm_ring
      _ = -1 := by rw [majorana_mul_self, majorana_mul_self, mul_one]
  rw [hba, smul_neg]
  set c : ℂ := ((Real.cos (Real.pi / 8) : ℝ) : ℂ)
  set s : ℂ := ((Real.sin (Real.pi / 8) : ℝ) : ℂ)
  set G := majorana α * majorana β
  have hcs : c * c + s * s = 1 := by
    dsimp only [c, s]
    rw [← Complex.ofReal_mul, ← Complex.ofReal_mul, ← Complex.ofReal_add, ← sq, ← sq,
        Real.cos_sq_add_sin_sq, Complex.ofReal_one]
  calc
    (c • (1 : Matrix _ _ ℂ) + s • G) * (c • 1 + -(s • G))
        = (c * c) • (1 : Matrix _ _ ℂ) - (s * s) • (G * G) := by
          rw [Matrix.add_mul, Matrix.mul_add, Matrix.mul_add]
          simp only [Matrix.mul_neg, Matrix.smul_mul, Matrix.mul_smul, smul_smul, one_mul, mul_one,
            mul_comm s c]
          abel
    _ = (c * c + s * s) • (1 : Matrix _ _ ℂ) := by
          rw [hsq, smul_neg, sub_neg_eq_add, ← add_smul]
    _ = 1 := by rw [hcs, one_smul]

/-- Action of `givensRotation α β` on `γ_α`:
`U γ_α U† = (γ_α - γ_β) / √2`. -/
theorem givensRotation_conj_left {n : ℕ} {α β : Fin (2 * n)} (h : α ≠ β) :
    givensRotation α β * majorana α * (givensRotation α β)ᴴ =
      (((Real.sqrt 2)⁻¹ : ℝ) : ℂ) • (majorana α - majorana β) := by
  have hba : majorana β * majorana α = -(majorana α * majorana β) := majorana_anticomm (Ne.symm h)
  have hGα : (majorana α * majorana β) * majorana α = -(majorana β) := by
    rw [mul_assoc, hba, mul_neg, ← mul_assoc, majorana_mul_self, one_mul]
  have hαG : majorana α * (majorana α * majorana β) = majorana β := by
    rw [← mul_assoc, majorana_mul_self, one_mul]
  have hβG : majorana β * (majorana α * majorana β) = -(majorana α) := by
    rw [← mul_assoc, hba, neg_mul, mul_assoc, majorana_mul_self, mul_one]
  set c : ℂ := ((Real.cos (Real.pi / 8) : ℝ) : ℂ)
  set s : ℂ := ((Real.sin (Real.pi / 8) : ℝ) : ℂ)
  set G := majorana α * majorana β
  have hc_star : star c = c := by
    dsimp only [c]; exact Complex.conj_ofReal _
  have hs_star : star s = s := by
    dsimp only [s]; exact Complex.conj_ofReal _
  have hU : givensRotation α β = c • (1 : Matrix _ _ ℂ) + s • G := rfl
  have hH : (givensRotation α β)ᴴ = c • (1 : Matrix _ _ ℂ) - s • G := by
    rw [hU, Matrix.conjTranspose_add, Matrix.conjTranspose_smul, Matrix.conjTranspose_smul,
        Matrix.conjTranspose_one, Matrix.conjTranspose_mul, majorana_conjTranspose,
        majorana_conjTranspose, hba, hc_star, hs_star, smul_neg, sub_eq_add_neg]
  rw [hH, hU, Matrix.add_mul, Matrix.smul_mul, Matrix.smul_mul, one_mul, hGα,
      Matrix.add_mul, Matrix.mul_sub, Matrix.mul_sub]
  simp only [Matrix.smul_mul, Matrix.mul_smul, smul_smul, mul_one, hαG, hβG, Matrix.neg_mul,
    smul_neg]
  calc
    (c * c) • majorana α - (s * c) • majorana β +
      (-((c * s) • majorana β) - - -((s * s) • majorana α))
      = (c * c - s * s) • majorana α - (2 * c * s) • majorana β := by
        rw [sub_smul, show (2 * c * s) • majorana β = (s * c) • majorana β + (c * s) • majorana β by
          rw [← add_smul]; congr 1; ring]
        abel
    _ = (((Real.sqrt 2)⁻¹ : ℝ) : ℂ) • (majorana α - majorana β) := by
        rw [cos_sq_sub_sin_sq_pi_div_eight, two_mul_cos_sin_pi_div_eight, smul_sub]

/-- Action of `givensRotation α β` on `γ_β`:
`U γ_β U† = (γ_α + γ_β) / √2`. -/
theorem givensRotation_conj_right {n : ℕ} {α β : Fin (2 * n)} (h : α ≠ β) :
    givensRotation α β * majorana β * (givensRotation α β)ᴴ =
      (((Real.sqrt 2)⁻¹ : ℝ) : ℂ) • (majorana α + majorana β) := by
  have hba : majorana β * majorana α = -(majorana α * majorana β) := majorana_anticomm (Ne.symm h)
  have hGβ : (majorana α * majorana β) * majorana β = majorana α := by
    rw [mul_assoc, majorana_mul_self, mul_one]
  have hβG : majorana β * (majorana α * majorana β) = -(majorana α) := by
    rw [← mul_assoc, hba, neg_mul, mul_assoc, majorana_mul_self, mul_one]
  have hαG : majorana α * (majorana α * majorana β) = majorana β := by
    rw [← mul_assoc, majorana_mul_self, one_mul]
  set c : ℂ := ((Real.cos (Real.pi / 8) : ℝ) : ℂ)
  set s : ℂ := ((Real.sin (Real.pi / 8) : ℝ) : ℂ)
  set G := majorana α * majorana β
  have hc_star : star c = c := by
    dsimp only [c]; exact Complex.conj_ofReal _
  have hs_star : star s = s := by
    dsimp only [s]; exact Complex.conj_ofReal _
  have hU : givensRotation α β = c • (1 : Matrix _ _ ℂ) + s • G := rfl
  have hH : (givensRotation α β)ᴴ = c • (1 : Matrix _ _ ℂ) - s • G := by
    rw [hU, Matrix.conjTranspose_add, Matrix.conjTranspose_smul, Matrix.conjTranspose_smul,
        Matrix.conjTranspose_one, Matrix.conjTranspose_mul, majorana_conjTranspose,
        majorana_conjTranspose, hba, hc_star, hs_star, smul_neg, sub_eq_add_neg]
  rw [hH, hU, Matrix.add_mul, Matrix.smul_mul, Matrix.smul_mul, one_mul, hGβ,
      Matrix.add_mul, Matrix.mul_sub, Matrix.mul_sub]
  simp only [Matrix.smul_mul, Matrix.mul_smul, smul_smul, mul_one, hαG, hβG, smul_neg]
  calc
    (c * c) • majorana β - -((s * c) • majorana α) +
      ((c * s) • majorana α - (s * s) • majorana β)
      = (2 * c * s) • majorana α + (c * c - s * s) • majorana β := by
        rw [sub_smul, show (2 * c * s) • majorana α = (s * c) • majorana α + (c * s) • majorana α by
          rw [← add_smul]; congr 1; ring]
        abel
    _ = (((Real.sqrt 2)⁻¹ : ℝ) : ℂ) • (majorana α + majorana β) := by
        rw [cos_sq_sub_sin_sq_pi_div_eight, two_mul_cos_sin_pi_div_eight, smul_add]

/-- `givensRotation α β` acts trivially on any Majorana generator `γ_ν` with `ν ≠ α, β`. -/
theorem givensRotation_conj_other {n : ℕ} {α β ν : Fin (2 * n)}
    (hαβ : α ≠ β) (hνα : ν ≠ α) (hνβ : ν ≠ β) :
    givensRotation α β * majorana ν * (givensRotation α β)ᴴ = majorana ν := by
  have hcomm : (majorana α * majorana β) * majorana ν =
      majorana ν * (majorana α * majorana β) := by
    rw [Matrix.mul_assoc, majorana_anticomm (Ne.symm hνβ), Matrix.mul_neg, ← Matrix.mul_assoc,
        majorana_anticomm (Ne.symm hνα), Matrix.neg_mul, neg_neg, Matrix.mul_assoc]
  have hUcomm : givensRotation α β * majorana ν = majorana ν * givensRotation α β := by
    rw [givensRotation, Matrix.add_mul, Matrix.mul_add, Matrix.smul_mul, Matrix.mul_smul,
        Matrix.smul_mul, Matrix.mul_smul, one_mul, mul_one, hcomm]
  rw [hUcomm, Matrix.mul_assoc]
  have hu : givensRotation α β * (givensRotation α β)ᴴ = 1 := by
    have h := Matrix.mem_unitaryGroup_iff.mp (givensRotation_mem_unitaryGroup hαβ)
    rwa [Matrix.star_eq_conjTranspose] at h
  rw [hu, mul_one]

/-- Two-element minor conjugation formula (`main.tex:267`): for `M` acting on Majoranas by
orthogonal `Q` and `j ≠ k`,
`M† γ_j γ_k M = ∑_{a < b} (Q_{a,j} Q_{b,k} - Q_{b,j} Q_{a,k}) γ_a γ_b`. -/
theorem conjTranspose_mul_majorana_pair_mul {n : ℕ}
    {M : Matrix (Fin n → Bool) (Fin n → Bool) ℂ}
    {Q : Matrix (Fin (2 * n)) (Fin (2 * n)) ℝ}
    (hM : M ∈ Matrix.unitaryGroup (Fin n → Bool) ℂ)
    (hQ : Q ∈ Matrix.orthogonalGroup (Fin (2 * n)) ℝ)
    (hact : ∀ μ : Fin (2 * n), M * majorana μ * Mᴴ = ∑ ν : Fin (2 * n), (Q μ ν : ℂ) • majorana ν)
    {j k : Fin (2 * n)} (hjk : j ≠ k) :
    Mᴴ * (majorana j * majorana k) * M =
      ∑ a : Fin (2 * n), ∑ b ∈ Finset.univ.filter (fun b => a < b),
        ((Q a j * Q b k - Q b j * Q a k : ℝ) : ℂ) • (majorana a * majorana b) := by
  have hMM : M * Mᴴ = 1 := by
    have h := Matrix.mem_unitaryGroup_iff.mp hM
    rwa [Matrix.star_eq_conjTranspose] at h
  have hMM' : Mᴴ * M = 1 := by
    have h := Matrix.mem_unitaryGroup_iff'.mp hM
    rwa [Matrix.star_eq_conjTranspose] at h
  have hQTQ : Qᵀ * Q = 1 :=
    (Matrix.mem_orthogonalGroup_iff' (n := Fin (2 * n)) (R := ℝ)).mp hQ
  have hinv : ∀ ν : Fin (2 * n),
      Mᴴ * majorana ν * M = ∑ a : Fin (2 * n), (Q a ν : ℂ) • majorana a := by
    intro ν
    have h1 : ∑ a : Fin (2 * n), (Q a ν : ℂ) • (M * majorana a * Mᴴ) = majorana ν := by
      simp_rw [hact, Finset.smul_sum]
      rw [Finset.sum_comm]
      have hcol : ∀ μ : Fin (2 * n),
          (∑ a : Fin (2 * n), (Q a ν : ℂ) • (Q a μ : ℂ) • majorana μ) =
            (if ν = μ then (1 : ℂ) else 0) • majorana μ := by
        intro μ
        simp only [smul_smul, ← Finset.sum_smul, ← Complex.ofReal_mul, ← Complex.ofReal_sum]
        have hdot : ∑ a : Fin (2 * n), Q a ν * Q a μ = if ν = μ then 1 else 0 := by
          have := congr_fun (congr_fun hQTQ ν) μ
          simpa [Matrix.mul_apply, Matrix.transpose_apply, Matrix.one_apply] using this
        rw [hdot]
        split_ifs <;> simp
      simp only [hcol]
      rw [Finset.sum_eq_single ν (fun μ _ hμ => by simp [Ne.symm hμ]) (by simp)]
      simp
    calc
      Mᴴ * majorana ν * M
          = Mᴴ * (∑ a : Fin (2 * n), (Q a ν : ℂ) • (M * majorana a * Mᴴ)) * M := by rw [h1]
      _ = ∑ a : Fin (2 * n), (Q a ν : ℂ) • ((Mᴴ * M) * majorana a * (Mᴴ * M)) := by
            rw [Finset.mul_sum, Finset.sum_mul]
            refine Finset.sum_congr rfl fun a _ => ?_
            rw [Matrix.mul_smul, Matrix.smul_mul]
            congr 1; simp only [mul_assoc]
      _ = ∑ a : Fin (2 * n), (Q a ν : ℂ) • majorana a := by simp [hMM']
  have hprod : Mᴴ * (majorana j * majorana k) * M =
      (Mᴴ * majorana j * M) * (Mᴴ * majorana k * M) := by
    calc
      Mᴴ * (majorana j * majorana k) * M
          = Mᴴ * majorana j * (M * Mᴴ) * majorana k * M := by
            rw [hMM]; simp only [mul_assoc, mul_one]
      _ = (Mᴴ * majorana j * M) * (Mᴴ * majorana k * M) := by simp only [mul_assoc]
  rw [hprod, hinv j, hinv k, Finset.sum_mul]
  have hexp :
      (∑ a : Fin (2 * n), ((Q a j : ℂ) • majorana a) * ∑ b, (Q b k : ℂ) • majorana b) =
      ∑ a : Fin (2 * n), ∑ b : Fin (2 * n),
        ((Q a j * Q b k : ℝ) : ℂ) • (majorana a * majorana b) := by
    refine Finset.sum_congr rfl fun a _ => ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun b _ => ?_
    rw [Matrix.smul_mul, Matrix.mul_smul, smul_smul, Complex.ofReal_mul]
  rw [hexp]
  have hsplit : ∀ a : Fin (2 * n),
      (∑ b : Fin (2 * n), ((Q a j * Q b k : ℝ) : ℂ) • (majorana a * majorana b)) =
      ((Q a j * Q a k : ℝ) : ℂ) • (1 : Matrix _ _ ℂ) +
      (∑ b ∈ Finset.univ.filter (fun b => a < b),
        ((Q a j * Q b k : ℝ) : ℂ) • (majorana a * majorana b)) +
      (∑ b ∈ Finset.univ.filter (fun b => b < a),
        ((Q a j * Q b k : ℝ) : ℂ) • (majorana a * majorana b)) := by
    intro a
    rw [← Finset.sum_filter_add_sum_filter_not Finset.univ (fun b => b = a)]
    have heq : (∑ b ∈ Finset.univ.filter (fun b => b = a),
        ((Q a j * Q b k : ℝ) : ℂ) • (majorana a * majorana b)) =
        ((Q a j * Q a k : ℝ) : ℂ) • (1 : Matrix _ _ ℂ) := by
      rw [Finset.filter_eq', ite_eq_left (Finset.mem_univ a), Finset.sum_singleton,
          majorana_mul_self]
    rw [heq, add_assoc]
    congr 1
    rw [← Finset.sum_filter_add_sum_filter_not (Finset.univ.filter (fun b => ¬b = a))
        (fun b => a < b)]
    congr 1
    · refine Finset.sum_congr ?_ (fun _ _ => rfl)
      ext b; simp only [Finset.mem_filter, Finset.mem_univ, true_and]
      exact ⟨fun h => h.2, fun h => ⟨ne_of_gt h, h⟩⟩
    · refine Finset.sum_congr ?_ (fun _ _ => rfl)
      ext b; simp only [Finset.mem_filter, Finset.mem_univ, true_and]
      exact ⟨fun h => lt_of_le_of_ne (not_lt.mp h.2) h.1,
        fun h => ⟨ne_of_lt h, not_lt.mpr (le_of_lt h)⟩⟩
  simp_rw [hsplit, Finset.sum_add_distrib]
  have hdiag_zero :
      (∑ a : Fin (2 * n), ((Q a j * Q a k : ℝ) : ℂ) •
        (1 : Matrix (Fin n → Bool) (Fin n → Bool) ℂ)) = 0 := by
    rw [← Finset.sum_smul, ← Complex.ofReal_sum]
    have hdot : ∑ a : Fin (2 * n), Q a j * Q a k = 0 := by
      have := congr_fun (congr_fun hQTQ j) k
      simpa [Matrix.mul_apply, Matrix.transpose_apply, Matrix.one_apply, hjk] using this
    rw [hdot, Complex.ofReal_zero, zero_smul]
  rw [hdiag_zero, zero_add]
  have hlower :
      (∑ a : Fin (2 * n), ∑ b ∈ Finset.univ.filter (fun b => b < a),
        ((Q a j * Q b k : ℝ) : ℂ) • (majorana a * majorana b)) =
      ∑ a : Fin (2 * n), ∑ b ∈ Finset.univ.filter (fun b => a < b),
        (-((Q b j * Q a k : ℝ) : ℂ)) • (majorana a * majorana b) := by
    have h1 : ∀ a : Fin (2 * n),
        (∑ b ∈ Finset.univ.filter (fun b => b < a),
          ((Q a j * Q b k : ℝ) : ℂ) • (majorana a * majorana b)) =
        ∑ b : Fin (2 * n), if b < a then
          ((Q a j * Q b k : ℝ) : ℂ) • (majorana a * majorana b) else 0 := fun a => by
      rw [Finset.sum_filter]
    have h2 : ∀ a : Fin (2 * n),
        (∑ b ∈ Finset.univ.filter (fun b => a < b),
          (-((Q b j * Q a k : ℝ) : ℂ)) • (majorana a * majorana b)) =
        ∑ b : Fin (2 * n), if a < b then
          (-((Q b j * Q a k : ℝ) : ℂ)) • (majorana a * majorana b) else 0 := fun a => by
      rw [Finset.sum_filter]
    simp_rw [h1, h2]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => ?_
    split_ifs with hab
    · rw [majorana_anticomm (ne_of_gt hab), smul_neg, neg_smul]
    · rfl
  rw [hlower, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun b _ => ?_
  rw [← add_smul, Complex.ofReal_sub, sub_eq_add_neg]

/-- For every `n ≥ 1`, the Gaussian group `𝒢_n` contains a non-identity fermionic phase rotation
`exp(i (π / 2) Z_0) ≠ 1`. -/
theorem exists_ne_one_mem_gaussianGroup {n : ℕ} (hn : 1 ≤ n) :
    ∃ M : Matrix (Fin n → Bool) (Fin n → Bool) ℂ, M ≠ 1 ∧ M ∈ gaussianGroup n := by
  let m0 : Fin (2 * n) := ⟨0, by omega⟩
  let m1 : Fin (2 * n) := ⟨1, by omega⟩
  have hm01 : m0 ≠ m1 := by intro h; simp [m0, m1] at h
  let h : Matrix (Fin (2 * n)) (Fin (2 * n)) ℝ :=
    fun i j => if i = m0 ∧ j = m1 then Real.pi / 4
      else if i = m1 ∧ j = m0 then -(Real.pi / 4) else 0
  have hh : hᵀ = -h := by
    ext i j
    rw [Matrix.transpose_apply, Matrix.neg_apply]
    dsimp only [h]
    by_cases h1 : j = m0 ∧ i = m1
    · rcases h1 with ⟨rfl, rfl⟩; simp [hm01.symm]
    · by_cases h2 : j = m1 ∧ i = m0
      · rcases h2 with ⟨rfl, rfl⟩; simp [hm01]
      · have h1' : ¬(i = m0 ∧ j = m1) := fun ⟨a, b⟩ => h2 ⟨b, a⟩
        have h2' : ¬(i = m1 ∧ j = m0) := fun ⟨a, b⟩ => h1 ⟨b, a⟩
        simp [h1, h2, h1', h2']
  refine ⟨gaussianOfSkew h, ?_, mem_gaussianGroup_iff.mpr ⟨h, hh, rfl⟩⟩
  have hH : Complex.I • quadraticHamiltonian h =
      Matrix.diagonal (fun x : Fin n → Bool =>
        if x ⟨0, by omega⟩ then Complex.I * (Real.pi / 2)
        else -(Complex.I * (Real.pi / 2))) := by
    have hiH : Complex.I • quadraticHamiltonian h =
        -∑ μ : Fin (2 * n), ∑ ν : Fin (2 * n), (h μ ν : ℂ) • (majorana μ * majorana ν) := by
      rw [quadraticHamiltonian, smul_smul, Complex.I_mul_I, neg_one_smul]
    have hinner : ∀ μ : Fin (2 * n),
        (∑ ν : Fin (2 * n), (h μ ν : ℂ) • (majorana μ * majorana ν)) =
        if μ = m0 then ((Real.pi / 4 : ℝ) : ℂ) • (majorana m0 * majorana m1)
        else if μ = m1 then ((-(Real.pi / 4) : ℝ) : ℂ) • (majorana m1 * majorana m0)
        else 0 := by
      intro μ
      by_cases hμ0 : μ = m0
      · subst hμ0
        rw [ite_eq_left rfl, Finset.sum_eq_single m1]
        · simp [h]
        · intro ν _ hν; simp [h, hm01, hν]
        · intro hx; exact absurd (Finset.mem_univ m1) hx
      · rw [ite_eq_right hμ0]
        by_cases hμ1 : μ = m1
        · subst hμ1
          rw [ite_eq_left rfl, Finset.sum_eq_single m0]
          · simp [h, hm01.symm]
          · intro ν _ hν; simp [h, hm01.symm, hν]
          · intro hx; exact absurd (Finset.mem_univ m0) hx
        · rw [ite_eq_right hμ1]
          exact Finset.sum_eq_zero fun ν _ => by simp [h, hμ0, hμ1]
    have hsum :
        (∑ μ : Fin (2 * n), ∑ ν : Fin (2 * n), (h μ ν : ℂ) • (majorana μ * majorana ν)) =
        ((Real.pi / 2 : ℝ) : ℂ) • (majorana m0 * majorana m1) := by
      simp_rw [hinner]
      have houter :
          (∑ μ : Fin (2 * n),
            if μ = m0 then ((Real.pi / 4 : ℝ) : ℂ) • (majorana m0 * majorana m1)
            else if μ = m1 then ((-(Real.pi / 4) : ℝ) : ℂ) • (majorana m1 * majorana m0)
            else 0) =
          ((Real.pi / 4 : ℝ) : ℂ) • (majorana m0 * majorana m1) +
          ((-(Real.pi / 4) : ℝ) : ℂ) • (majorana m1 * majorana m0) := by
        rw [← Finset.sum_subset (Finset.subset_univ ({m0, m1} : Finset _))]
        · rw [Finset.sum_pair hm01]; simp [hm01.symm]
        · intro μ _ hμ
          simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hμ
          simp [hμ.1, hμ.2]
      have h01 : majorana m1 * majorana m0 = -(majorana m0 * majorana m1) :=
        majorana_anticomm hm01.symm
      rw [houter, h01, Complex.ofReal_neg, smul_neg, neg_smul, neg_neg, ← add_smul]
      congr 1; push_cast; ring
    have hpair := majorana_pair_mul (⟨0, by omega⟩ : Fin n)
    change majorana m0 * majorana m1 = Complex.I • qubitZ (⟨0, by omega⟩ : Fin n) at hpair
    rw [hiH, hsum, hpair, smul_smul]
    ext x y
    simp only [Matrix.neg_apply, Matrix.smul_apply, smul_eq_mul, Matrix.diagonal_apply,
      qubitZ_apply_eq]
    by_cases hxy : x = y
    · subst hxy
      rw [ite_eq_left rfl, ite_eq_left rfl]
      cases x ⟨0, by omega⟩ <;> simp <;> ring
    · rw [ite_eq_right hxy, ite_eq_right hxy]; simp
  have hexp : gaussianOfSkew h =
      Matrix.diagonal (fun x : Fin n → Bool =>
        Complex.exp (if x ⟨0, by omega⟩ then Complex.I * (Real.pi / 2)
          else -(Complex.I * (Real.pi / 2)))) := by
    rw [gaussianOfSkew, hH, Matrix.exp_diagonal, Pi.exp_def, ← Complex.exp_eq_exp_ℂ]
  intro heq
  have h00 := congr_fun (congr_fun (hexp.symm.trans heq) (fun _ => false)) (fun _ => false)
  simp only [Matrix.diagonal_apply_eq, Matrix.one_apply_eq, Bool.false_eq_true, ↓reduceIte] at h00
  have harg : -(Complex.I * ((Real.pi : ℂ) / 2)) = -(Real.pi : ℂ) / 2 * Complex.I := by ring
  rw [harg, Complex.exp_neg_pi_div_two_mul_I] at h00
  have hre := congr_arg Complex.re h00
  simp at hre

end Papers.arxiv_2407_12649
