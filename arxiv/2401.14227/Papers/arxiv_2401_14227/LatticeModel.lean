module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Makrina Agaoglou, Michal Feckan, Michal
   Pospisil, Vassilis M. Rothos, Alexander F. Vakakis, "Periodically Forced Nonlinear
   Oscillatory Acoustic Vacuum", arXiv:2401.14227 (v1), https://arxiv.org/abs/2401.14227v1, DOI:
   https://doi.org/10.3390/axioms7040069. Public domain dedication under CC0 1.0
   (https://creativecommons.org/publicdomain/zero/1.0/), provided without warranties (see
   https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications: formalized in
   Lean 4; no endorsement by the original authors is implied. See
   Papers/arxiv_2401_14227/README.md.
-/

public import Papers.arxiv_2401_14227.Defs
public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Complex
public import Mathlib.LinearAlgebra.LinearIndependent.Defs
public import Mathlib.LinearAlgebra.Matrix.Symmetric

import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.LinearAlgebra.LinearIndependent.Basic

/-!
# Acoustic-Vacuum Lattice Spectral Theory and Two-Mode Coordinate Reductions

Formalizes the discrete Laplacian spectral theory, modal projections, and nonlinear normal mode
reductions of Section 2, together with the complex slow-flow to polar and resonant two-mode
coordinate transformations of Section 3 of `arXiv:2401.14227v1`, using only standard Lean axioms.

## Main declarations

* `latticeMatrix_isSymm`, `latticeMatrix_mulVec_apply`, `inner_latticeMatrix_mulVec`,
  `acousticVacuum_componentwise_iff_matrix`: discrete Laplacian matrix identities and equivalence
  of componentwise and matrix forms of the acoustic-vacuum equation.
* `modeFreq_pos`, `modeFreq_ne_zero`, `latticeMatrix_mulVec_modeVec`, `inner_modeVec_self`,
  `inner_modeVec_ne`, `modeVec_ne_zero`, `linearIndependent_modeVec`: sine eigenbasis, natural
  frequencies, orthogonality, and linear independence.
* `singleMode_nnm_reduction`, `forced_modal_projection`, `modal_rescaling_eq`: single-mode NNM
  amplitude ODE, forced modal projection, and modal amplitude rescaling.
* `complexSlowFlow_to_polar`, `polar_to_rhoThetaDelta`, `resonant_reduction_eq29`: Section 3
  coordinate transformations from the averaged complex slow-flow equations to the periodically
  perturbed two-mode system.

## Source correspondence

* `P7.tex` (`arXiv:2401.14227v1`), Section 2 (`eq.6`, `eq.6b`,
  `eq.6c`) and Section 3 (`eq.28`, `eq.29`).
-/

public section

noncomputable section

namespace Papers.arxiv_2401_14227

open Real Complex

/-! ### Section 2: Discrete Laplacian Matrix and Quadratic Form -/

/-- The discrete Laplacian `latticeMatrix N` is symmetric. -/
theorem latticeMatrix_isSymm (N : ℕ) : (latticeMatrix N).IsSymm := by
  ext i j
  simp only [Matrix.transpose_apply, latticeMatrix_apply]
  by_cases hij : j = i
  · subst hij; simp
  · have hji : i ≠ j := Ne.symm hij
    simp only [hij, hji, ↓reduceIte, or_comm]

/-- Applying `latticeMatrix N` to `w : Fin N → ℝ` gives the second-difference stencil
`2 w_i - w_{i+1} - w_{i-1}` with zero boundary conditions (`padBoundary`). -/
theorem latticeMatrix_mulVec_apply {N : ℕ} (w : Fin N → ℝ) (i : Fin N) :
    (latticeMatrix N).mulVec w i =
      2 * w i - padBoundary w ((i : ℕ) + 2) - padBoundary w (i : ℕ) := by
  rw [Matrix.mulVec, dotProduct]
  have hterm : ∀ j : Fin N, latticeMatrix N i j * w j =
      (if j = i then 2 * w i else 0) +
      (if (i : ℕ) + 1 = (j : ℕ) then -w j else 0) +
      (if (j : ℕ) + 1 = (i : ℕ) then -w j else 0) := by
    intro j
    rw [latticeMatrix_apply]
    by_cases h1 : i = j
    · subst h1; simp
    · have h1' : j ≠ i := Ne.symm h1
      by_cases h2 : (i : ℕ) + 1 = (j : ℕ)
      · have h3 : ¬ ((j : ℕ) + 1 = (i : ℕ)) := by omega
        simp [h1, h1', h2, h3]
      · by_cases h3 : (j : ℕ) + 1 = (i : ℕ)
        · simp [h1, h1', h2, h3]
        · simp [h1, h1', h2, h3]
  simp_rw [hterm, Finset.sum_add_distrib]
  have hdiag : ∑ j : Fin N, (if j = i then 2 * w i else 0) = 2 * w i := by simp
  have hright : ∑ j : Fin N, (if (i : ℕ) + 1 = (j : ℕ) then -w j else 0) =
      -padBoundary w ((i : ℕ) + 2) := by
    by_cases hi : (i : ℕ) + 1 < N
    · let j₀ : Fin N := ⟨(i : ℕ) + 1, hi⟩
      have hcond : ∀ j : Fin N, ((i : ℕ) + 1 = (j : ℕ)) ↔ j = j₀ := by
        intro j; simp [j₀, Fin.ext_iff, eq_comm]
      simp_rw [hcond]
      rw [Finset.sum_ite_eq' Finset.univ j₀,
        ite_eq_left_iff.mpr fun h ↦ (h (Finset.mem_univ j₀)).elim]
      have hp : padBoundary w ((i : ℕ) + 2) = w j₀ := padBoundary_succ_fin w j₀
      rw [hp]
    · have hfalse : ∀ j : Fin N, ¬ ((i : ℕ) + 1 = (j : ℕ)) := by
        intro j; have := j.isLt; omega
      have hp : padBoundary w ((i : ℕ) + 2) = 0 := by
        rw [padBoundary_def]
        exact dite_eq_right_iff.mpr fun h ↦ by omega
      simp [hfalse, hp]
  have hleft : ∑ j : Fin N, (if (j : ℕ) + 1 = (i : ℕ) then -w j else 0) =
      -padBoundary w (i : ℕ) := by
    by_cases hi : 0 < (i : ℕ)
    · let j₀ : Fin N := ⟨(i : ℕ) - 1, by omega⟩
      have hcond : ∀ j : Fin N, ((j : ℕ) + 1 = (i : ℕ)) ↔ j = j₀ := by
        intro j; constructor <;> intro h
        · exact Fin.ext (by dsimp [j₀]; omega)
        · subst h; dsimp [j₀]; omega
      simp_rw [hcond]
      rw [Finset.sum_ite_eq' Finset.univ j₀,
        ite_eq_left_iff.mpr fun h ↦ (h (Finset.mem_univ j₀)).elim]
      have hp : padBoundary w (i : ℕ) = w j₀ := by
        have h' : (i : ℕ) = (j₀ : ℕ) + 1 := by dsimp [j₀]; omega
        rw [h', padBoundary_succ_fin]
      rw [hp]
    · have hi0 : (i : ℕ) = 0 := by omega
      simp [hi0]
  rw [hdiag, hright, hleft]
  ring

/-- The quadratic form `⟪M w, w⟫` equals the discrete Dirichlet energy
`∑_{q=0}^{N} (w_{q+1} - w_q)^2` with zero boundary values `w_0 = w_{N+1} = 0`. -/
theorem inner_latticeMatrix_mulVec {N : ℕ} (w : EuclideanSpace ℝ (Fin N)) :
    inner ℝ (WithLp.toLp 2 ((latticeMatrix N).mulVec w)) w =
      ∑ q : Fin (N + 1),
        (padBoundary (w : Fin N → ℝ) ((q : ℕ) + 1) -
          padBoundary (w : Fin N → ℝ) (q : ℕ)) ^ 2 := by
  let p : ℕ → ℝ := padBoundary (w : Fin N → ℝ)
  have hp0 : p 0 = 0 := padBoundary_zero _
  have hpN : p (N + 1) = 0 := padBoundary_succ_self _
  have hp_fin : ∀ i : Fin N, p ((i : ℕ) + 1) = w i := fun i ↦ padBoundary_succ_fin _ i
  have hlhs : inner ℝ (WithLp.toLp 2 ((latticeMatrix N).mulVec w)) w =
      ∑ i : Fin N, (2 * w i ^ 2 - p ((i : ℕ) + 2) * w i - p (i : ℕ) * w i) := by
    rw [PiLp.inner_apply]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    simp only [RCLike.inner_apply, conj_trivial]
    change w i * ((latticeMatrix N).mulVec w i) = _
    rw [latticeMatrix_mulVec_apply]
    change w i * (2 * w i - p ((i : ℕ) + 2) - p (i : ℕ)) = _
    ring
  have hsum1 : ∑ q : Fin (N + 1), p ((q : ℕ) + 1) ^ 2 = ∑ i : Fin N, w i ^ 2 := by
    rw [Fin.sum_univ_castSucc]
    simp [hpN, hp_fin]
  have hsum2 : ∑ q : Fin (N + 1), p (q : ℕ) ^ 2 = ∑ i : Fin N, w i ^ 2 := by
    rw [Fin.sum_univ_succ]
    simp [hp0, hp_fin]
  have hcross1 : ∑ q : Fin (N + 1), p ((q : ℕ) + 1) * p (q : ℕ) =
      ∑ i : Fin N, p (i : ℕ) * w i := by
    rw [Fin.sum_univ_castSucc]
    simp only [Fin.val_last, hpN, zero_mul, add_zero, Fin.val_castSucc]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [hp_fin i, mul_comm]
  have hcross2 : ∑ q : Fin (N + 1), p ((q : ℕ) + 1) * p (q : ℕ) =
      ∑ i : Fin N, p ((i : ℕ) + 2) * w i := by
    rw [Fin.sum_univ_succ]
    simp only [Fin.val_zero, hp0, mul_zero, zero_add, Fin.val_succ]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [hp_fin i]
  have hrhs : ∑ q : Fin (N + 1), (p ((q : ℕ) + 1) - p (q : ℕ)) ^ 2 =
      ∑ i : Fin N, (2 * w i ^ 2 - p ((i : ℕ) + 2) * w i - p (i : ℕ) * w i) := by
    have hexp : ∑ q : Fin (N + 1), (p ((q : ℕ) + 1) - p (q : ℕ)) ^ 2 =
        (∑ q : Fin (N + 1), p ((q : ℕ) + 1) ^ 2) +
          (∑ q : Fin (N + 1), p (q : ℕ) ^ 2) -
          2 * (∑ q : Fin (N + 1), p ((q : ℕ) + 1) * p (q : ℕ)) := by
      have h1 : ∀ q : Fin (N + 1), (p ((q : ℕ) + 1) - p (q : ℕ)) ^ 2 =
          p ((q : ℕ) + 1) ^ 2 + p (q : ℕ) ^ 2 - 2 * (p ((q : ℕ) + 1) * p (q : ℕ)) := fun q ↦ by
        ring
      simp_rw [h1, Finset.sum_sub_distrib, Finset.sum_add_distrib, ← Finset.mul_sum]
    have hrhs' : ∑ i : Fin N, (2 * w i ^ 2 - p ((i : ℕ) + 2) * w i - p (i : ℕ) * w i) =
        2 * (∑ i : Fin N, w i ^ 2) - (∑ i : Fin N, p ((i : ℕ) + 2) * w i) -
          (∑ i : Fin N, p (i : ℕ) * w i) := by
      simp only [Finset.sum_sub_distrib, ← Finset.mul_sum]
    linarith [hexp, hrhs', hsum1, hsum2, hcross1, hcross2]
  rw [hlhs, ← hrhs]

/-- Equivalence between the componentwise acoustic-vacuum equation and its matrix-inner-product
form in `EuclideanSpace ℝ (Fin N)`. -/
theorem acousticVacuum_componentwise_iff_matrix {N : ℕ}
    (w w'' : EuclideanSpace ℝ (Fin N)) :
    (∀ i : Fin N,
      w'' i + 2⁻¹ * ((N : ℝ) + 1)⁻¹ *
        (∑ q : Fin (N + 1),
          (padBoundary (w : Fin N → ℝ) ((q : ℕ) + 1) -
            padBoundary (w : Fin N → ℝ) (q : ℕ)) ^ 2) *
        (2 * w i - padBoundary (w : Fin N → ℝ) ((i : ℕ) + 2) -
          padBoundary (w : Fin N → ℝ) (i : ℕ)) = 0) ↔
    w'' + (2⁻¹ * ((N : ℝ) + 1)⁻¹ *
      inner ℝ (WithLp.toLp 2 ((latticeMatrix N).mulVec w)) w) •
      WithLp.toLp 2 ((latticeMatrix N).mulVec w) = 0 := by
  rw [inner_latticeMatrix_mulVec]
  constructor
  · intro h
    ext i
    simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, PiLp.zero_apply]
    change w'' i + (2⁻¹ * ((N : ℝ) + 1)⁻¹ * _) * ((latticeMatrix N).mulVec w i) = 0
    rw [latticeMatrix_mulVec_apply]
    simpa [mul_assoc] using h i
  · intro h i
    have hi := congr_fun (congr_arg WithLp.ofLp h) i
    simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, PiLp.zero_apply] at hi
    change w'' i + (2⁻¹ * ((N : ℝ) + 1)⁻¹ * _) * ((latticeMatrix N).mulVec w i) = 0 at hi
    rw [latticeMatrix_mulVec_apply] at hi
    simpa [mul_assoc] using hi

/-! ### Section 2: Sine Eigenpairs, Orthogonality, and Linear Independence -/

/-- Every linear natural frequency `ω_{p+1} = 2 sin(π(p+1) / (2(N+1)))` is strictly positive. -/
theorem modeFreq_pos {N : ℕ} (p : Fin N) : 0 < modeFreq N p := by
  rw [modeFreq_def]
  have hden : (0 : ℝ) < 2 * ((N : ℝ) + 1) := by positivity
  have hnum_pos : (0 : ℝ) < Real.pi * ((p : ℕ) + 1 : ℝ) := by positivity
  have hp_lt : ((p : ℕ) + 1 : ℝ) < (N : ℝ) + 1 := by exact_mod_cast Nat.succ_lt_succ p.isLt
  have harg_pos : 0 < Real.pi * ((p : ℕ) + 1 : ℝ) / (2 * ((N : ℝ) + 1)) :=
    div_pos hnum_pos hden
  have harg_lt : Real.pi * ((p : ℕ) + 1 : ℝ) / (2 * ((N : ℝ) + 1)) < Real.pi := by
    rw [div_lt_iff₀ hden]
    nlinarith [Real.pi_pos]
  exact mul_pos two_pos (Real.sin_pos_of_pos_of_lt_pi harg_pos harg_lt)

/-- Every linear natural frequency `ω_{p+1}` is nonzero. -/
theorem modeFreq_ne_zero {N : ℕ} (p : Fin N) : modeFreq N p ≠ 0 :=
  (modeFreq_pos p).ne'

/-- Helper: extending `modeVec N p` by zero at `0` and `N + 1` matches the sine formula for all
`q ≤ N + 1`. -/
private theorem padBoundary_modeVec {N : ℕ} (p : Fin N) {q : ℕ} (hq : q ≤ N + 1) :
    padBoundary (modeVec N p : Fin N → ℝ) q =
      Real.sin (Real.pi * ((p : ℕ) + 1 : ℝ) * (q : ℝ) / ((N : ℝ) + 1)) := by
  by_cases hq0 : q = 0
  · subst hq0; simp
  · by_cases hqN : q = N + 1
    · subst hqN
      rw [padBoundary_succ_self]
      have hN1 : ((N : ℝ) + 1) ≠ 0 := by positivity
      have harg : Real.pi * ((p : ℕ) + 1 : ℝ) * (((N + 1 : ℕ) : ℝ)) / ((N : ℝ) + 1) =
          (((p : ℕ) + 1 : ℕ) : ℝ) * Real.pi := by
        push_cast; field_simp [hN1]
      rw [harg, Real.sin_nat_mul_pi]
    · have h1 : 1 ≤ q ∧ q ≤ N := by omega
      simp [padBoundary_def, h1, modeVec_apply]

/-- Each `modeVec N p` is an eigenvector of `latticeMatrix N` with eigenvalue `modeFreq N p ^ 2`. -/
theorem latticeMatrix_mulVec_modeVec {N : ℕ} (p : Fin N) :
    (latticeMatrix N).mulVec (modeVec N p) =
      (modeFreq N p ^ 2) • (modeVec N p : Fin N → ℝ) := by
  ext i
  rw [latticeMatrix_mulVec_apply, Pi.smul_apply, smul_eq_mul, modeVec_apply, modeFreq_def]
  have hi2 : (i : ℕ) + 2 ≤ N + 1 := by omega
  have hi0 : (i : ℕ) ≤ N + 1 := by omega
  rw [padBoundary_modeVec p hi2, padBoundary_modeVec p hi0]
  have hN1 : ((N : ℝ) + 1) ≠ 0 := by positivity
  set θ : ℝ := Real.pi * ((p : ℕ) + 1 : ℝ) / ((N : ℝ) + 1)
  set a : ℝ := θ * ((i : ℕ) + 1 : ℝ)
  have ha1 : Real.pi * ((p : ℕ) + 1 : ℝ) * ((i : ℕ) + 1 : ℝ) / ((N : ℝ) + 1) = a := by
    simp only [a, θ]; ring
  have ha2 : Real.pi * ((p : ℕ) + 1 : ℝ) * (((i : ℕ) + 2 : ℕ) : ℝ) / ((N : ℝ) + 1) = a + θ := by
    simp only [a, θ]; push_cast; ring
  have ha0 : Real.pi * ((p : ℕ) + 1 : ℝ) * ((i : ℕ) : ℝ) / ((N : ℝ) + 1) = a - θ := by
    simp only [a, θ]; ring
  have hhalf : Real.pi * ((p : ℕ) + 1 : ℝ) / (2 * ((N : ℝ) + 1)) = θ / 2 := by
    simp only [θ]; field_simp [hN1]
  rw [ha1, ha2, ha0, hhalf]
  have hcos : Real.cos θ = 1 - 2 * Real.sin (θ / 2) ^ 2 := by
    have h := Real.cos_two_mul' (θ / 2)
    have h2 : 2 * (θ / 2) = θ := by ring
    rw [h2] at h
    have hsc := Real.sin_sq_add_cos_sq (θ / 2)
    linarith
  rw [Real.sin_add, Real.sin_sub, hcos]
  ring

/-- Helper: closed form for the finite cosine sum `∑_{i=0}^{N-1} cos(m π (i+1) / (N+1))` when
`sin(m π / (2(N+1))) ≠ 0`. -/
private theorem sum_cos_grid {N : ℕ} (m : ℤ)
    (hsin : Real.sin ((m : ℝ) * Real.pi / (2 * ((N : ℝ) + 1))) ≠ 0) :
    ∑ i : Fin N, Real.cos ((m : ℝ) * Real.pi * ((i : ℕ) + 1 : ℝ) / ((N : ℝ) + 1)) =
      -(Real.cos ((m : ℝ) * Real.pi) + 1) / 2 := by
  have hN1 : ((N : ℝ) + 1) ≠ 0 := by positivity
  set φ : ℝ := (m : ℝ) * Real.pi / ((N : ℝ) + 1)
  have hhalf : (m : ℝ) * Real.pi / (2 * ((N : ℝ) + 1)) = φ / 2 := by
    simp only [φ]; field_simp [hN1]
  rw [hhalf] at hsin
  have htel : ∀ i : Fin N,
      2 * Real.sin (φ / 2) * Real.cos (φ * ((i : ℕ) + 1 : ℝ)) =
        Real.sin (φ * (((i : ℕ) + 1 : ℝ) + 1 / 2)) -
          Real.sin (φ * (((i : ℕ) : ℝ) + 1 / 2)) := by
    intro i
    have h1 : φ * (((i : ℕ) + 1 : ℝ) + 1 / 2) = φ * ((i : ℕ) + 1 : ℝ) + φ / 2 := by ring
    have h2 : φ * (((i : ℕ) : ℝ) + 1 / 2) = φ * ((i : ℕ) + 1 : ℝ) - φ / 2 := by ring
    rw [h1, h2, Real.sin_add, Real.sin_sub]
    ring
  have hmul : 2 * Real.sin (φ / 2) *
      ∑ i : Fin N, Real.cos ((m : ℝ) * Real.pi * ((i : ℕ) + 1 : ℝ) / ((N : ℝ) + 1)) =
      Real.sin (φ * ((N : ℝ) + 1 / 2)) - Real.sin (φ / 2) := by
    rw [Finset.mul_sum]
    have hrew : ∀ i : Fin N,
        2 * Real.sin (φ / 2) *
          Real.cos ((m : ℝ) * Real.pi * ((i : ℕ) + 1 : ℝ) / ((N : ℝ) + 1)) =
        Real.sin (φ * (((i : ℕ) + 1 : ℕ) + (1 / 2 : ℝ))) -
          Real.sin (φ * ((i : ℕ) + (1 / 2 : ℝ))) := by
      intro i
      have harg : (m : ℝ) * Real.pi * ((i : ℕ) + 1 : ℝ) / ((N : ℝ) + 1) =
          φ * ((i : ℕ) + 1 : ℝ) := by simp only [φ]; ring
      rw [harg, htel i]
      push_cast; rfl
    simp_rw [hrew]
    rw [Fin.sum_univ_eq_sum_range (fun k ↦
      Real.sin (φ * (((k + 1 : ℕ) : ℝ) + 1 / 2)) - Real.sin (φ * ((k : ℝ) + 1 / 2))) N]
    rw [Finset.sum_range_sub (fun k ↦ Real.sin (φ * ((k : ℝ) + 1 / 2))) N]
    simp only [Nat.cast_zero, zero_add]
    ring_nf
  have hend : φ * ((N : ℝ) + 1 / 2) = (m : ℝ) * Real.pi - φ / 2 := by
    simp only [φ]; field_simp [hN1]; ring
  rw [hend, Real.sin_sub, Real.sin_int_mul_pi] at hmul
  have hmul' : 2 * Real.sin (φ / 2) *
      ∑ i : Fin N, Real.cos ((m : ℝ) * Real.pi * ((i : ℕ) + 1 : ℝ) / ((N : ℝ) + 1)) =
      (2 * Real.sin (φ / 2)) * (-(Real.cos ((m : ℝ) * Real.pi) + 1) / 2) := by
    linarith
  exact mul_left_cancel₀ (mul_ne_zero two_ne_zero hsin) hmul'

/-- Helper: `sin(m π / (2(N+1))) ≠ 0` whenever `0 < m < 2(N+1)`. -/
private theorem sin_pos_grid_ne_zero {N : ℕ} {m : ℤ} (hm0 : 0 < m)
    (hmN : m < 2 * ((N : ℤ) + 1)) :
    Real.sin ((m : ℝ) * Real.pi / (2 * ((N : ℝ) + 1))) ≠ 0 := by
  have hden : (0 : ℝ) < 2 * ((N : ℝ) + 1) := by positivity
  have hm0' : (0 : ℝ) < (m : ℝ) := Int.cast_pos.mpr hm0
  have hmN' : (m : ℝ) < 2 * ((N : ℝ) + 1) := by exact_mod_cast hmN
  have hpos : 0 < (m : ℝ) * Real.pi / (2 * ((N : ℝ) + 1)) :=
    div_pos (mul_pos hm0' Real.pi_pos) hden
  have hlt : (m : ℝ) * Real.pi / (2 * ((N : ℝ) + 1)) < Real.pi := by
    rw [div_lt_iff₀ hden]
    nlinarith [Real.pi_pos]
  exact (Real.sin_pos_of_pos_of_lt_pi hpos hlt).ne'

/-- Squared norm of each sine eigenmode: `⟪φ_p, φ_p⟫ = (N + 1) / 2`. -/
theorem inner_modeVec_self {N : ℕ} (p : Fin N) :
    inner ℝ (modeVec N p) (modeVec N p) = ((N : ℝ) + 1) / 2 := by
  rw [PiLp.inner_apply]
  have hterm : ∀ i : Fin N,
      inner ℝ (modeVec N p i) (modeVec N p i) =
        (1 - Real.cos (((2 * ((p : ℕ) + 1) : ℤ) : ℝ) * Real.pi *
          ((i : ℕ) + 1 : ℝ) / ((N : ℝ) + 1))) / 2 := by
    intro i
    simp only [RCLike.inner_apply, conj_trivial, modeVec_apply]
    set x : ℝ := Real.pi * ((p : ℕ) + 1 : ℝ) * ((i : ℕ) + 1 : ℝ) / ((N : ℝ) + 1)
    have h2x : ((2 * ((p : ℕ) + 1) : ℤ) : ℝ) * Real.pi *
        ((i : ℕ) + 1 : ℝ) / ((N : ℝ) + 1) = 2 * x := by
      simp only [x]; push_cast; ring
    rw [h2x, Real.cos_two_mul']
    have hsc := Real.sin_sq_add_cos_sq x
    linarith
  simp_rw [hterm, ← Finset.sum_div, Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ,
    Fintype.card_fin, nsmul_eq_mul, mul_one]
  set m : ℤ := 2 * ((p : ℕ) + 1)
  have hsin : Real.sin ((m : ℝ) * Real.pi / (2 * ((N : ℝ) + 1))) ≠ 0 := by
    apply sin_pos_grid_ne_zero
    · dsimp [m]; omega
    · dsimp [m]; have := p.isLt; omega
  rw [sum_cos_grid m hsin]
  have hcos : Real.cos ((m : ℝ) * Real.pi) = 1 := by
    have hm : (m : ℝ) * Real.pi = (((p : ℕ) + 1 : ℕ) : ℝ) * (2 * Real.pi) := by
      simp only [m]; push_cast; ring
    rw [hm, ← zero_add ((((p : ℕ) + 1 : ℕ) : ℝ) * (2 * Real.pi)), Real.cos_add_nat_mul_two_pi,
      Real.cos_zero]
  rw [hcos]
  ring

/-- Distinct sine eigenmodes are orthogonal: `⟪φ_p, φ_q⟫ = 0` for `p ≠ q`. -/
theorem inner_modeVec_ne {N : ℕ} {p q : Fin N} (hpq : p ≠ q) :
    inner ℝ (modeVec N p) (modeVec N q) = 0 := by
  rw [PiLp.inner_apply]
  set m₁ : ℤ := ((p : ℕ) : ℤ) - ((q : ℕ) : ℤ)
  set m₂ : ℤ := ((p : ℕ) : ℤ) + ((q : ℕ) : ℤ) + 2
  have hterm : ∀ i : Fin N,
      inner ℝ (modeVec N p i) (modeVec N q i) =
        (Real.cos ((m₁ : ℝ) * Real.pi * ((i : ℕ) + 1 : ℝ) / ((N : ℝ) + 1)) -
         Real.cos ((m₂ : ℝ) * Real.pi * ((i : ℕ) + 1 : ℝ) / ((N : ℝ) + 1))) / 2 := by
    intro i
    simp only [RCLike.inner_apply, conj_trivial, modeVec_apply]
    set A : ℝ := Real.pi * ((p : ℕ) + 1 : ℝ) * ((i : ℕ) + 1 : ℝ) / ((N : ℝ) + 1)
    set B : ℝ := Real.pi * ((q : ℕ) + 1 : ℝ) * ((i : ℕ) + 1 : ℝ) / ((N : ℝ) + 1)
    have hAB1 : (m₁ : ℝ) * Real.pi * ((i : ℕ) + 1 : ℝ) / ((N : ℝ) + 1) = A - B := by
      simp only [m₁, A, B]; push_cast; ring
    have hAB2 : (m₂ : ℝ) * Real.pi * ((i : ℕ) + 1 : ℝ) / ((N : ℝ) + 1) = A + B := by
      simp only [m₂, A, B]; push_cast; ring
    rw [hAB1, hAB2, Real.cos_sub, Real.cos_add]
    ring
  simp_rw [hterm, ← Finset.sum_div, Finset.sum_sub_distrib]
  have hsin₁ : Real.sin ((m₁ : ℝ) * Real.pi / (2 * ((N : ℝ) + 1))) ≠ 0 := by
    have hne : (p : ℕ) ≠ (q : ℕ) := fun h ↦ hpq (Fin.ext h)
    rcases lt_or_gt_of_ne hne with hlt | hgt
    · have hpos := sin_pos_grid_ne_zero (N := N) (m := -m₁)
        (by dsimp [m₁]; omega) (by dsimp [m₁]; have := q.isLt; omega)
      intro hzero
      apply hpos
      have hneg : ((-m₁ : ℤ) : ℝ) * Real.pi / (2 * ((N : ℝ) + 1)) =
          -((m₁ : ℝ) * Real.pi / (2 * ((N : ℝ) + 1))) := by push_cast; ring
      rw [hneg, Real.sin_neg, hzero, neg_zero]
    · exact sin_pos_grid_ne_zero (by dsimp [m₁]; omega)
        (by dsimp [m₁]; have := p.isLt; omega)
  have hsin₂ : Real.sin ((m₂ : ℝ) * Real.pi / (2 * ((N : ℝ) + 1))) ≠ 0 :=
    sin_pos_grid_ne_zero (by dsimp [m₂]; omega)
      (by dsimp [m₂]; have := p.isLt; have := q.isLt; omega)
  rw [sum_cos_grid m₁ hsin₁, sum_cos_grid m₂ hsin₂]
  have hcos : Real.cos ((m₂ : ℝ) * Real.pi) = Real.cos ((m₁ : ℝ) * Real.pi) := by
    have hm : (m₂ : ℝ) * Real.pi =
        (m₁ : ℝ) * Real.pi + (((q : ℕ) + 1 : ℕ) : ℝ) * (2 * Real.pi) := by
      simp only [m₁, m₂]; push_cast; ring
    rw [hm, Real.cos_add_nat_mul_two_pi]
  rw [hcos]
  ring

/-- Every sine eigenmode `modeVec N p` is nonzero. -/
theorem modeVec_ne_zero {N : ℕ} (p : Fin N) : modeVec N p ≠ 0 := by
  intro h
  have hpos : (0 : ℝ) < ((N : ℝ) + 1) / 2 := by positivity
  have h0 : inner ℝ (modeVec N p) (modeVec N p) = 0 := by rw [h, inner_zero_left]
  linarith [inner_modeVec_self p]

/-- The sine eigenmodes `{modeVec N p}_{p : Fin N}` are linearly independent in
`EuclideanSpace ℝ (Fin N)`, hence form an orthogonal basis. -/
theorem linearIndependent_modeVec (N : ℕ) : LinearIndependent ℝ (modeVec N) := by
  rw [Fintype.linearIndependent_iff]
  intro c hc p
  have h0 : inner ℝ (∑ q : Fin N, c q • modeVec N q) (modeVec N p) = 0 := by
    rw [hc, inner_zero_left]
  rw [sum_inner] at h0
  have hsum : ∑ q : Fin N, inner ℝ (c q • modeVec N q) (modeVec N p) =
      c p * (((N : ℝ) + 1) / 2) := by
    rw [Finset.sum_eq_single p]
    · rw [real_inner_smul_left, inner_modeVec_self]
    · intro q _ hqp
      rw [real_inner_smul_left, inner_modeVec_ne hqp, mul_zero]
    · intro hp; exact (hp (Finset.mem_univ p)).elim
  rw [hsum] at h0
  have hpos : (((N : ℝ) + 1) / 2 : ℝ) ≠ 0 := by positivity
  exact (mul_eq_zero.mp h0).resolve_right hpos

/-! ### Section 2: Single-Mode NNM and Forced Modal Projection -/

/-- Helper: action of `latticeMatrix N` on a linear combination of eigenmodes. -/
private theorem latticeMatrix_mulVec_sum_modeVec {N : ℕ} (c : Fin N → ℝ) :
    WithLp.toLp 2
      ((latticeMatrix N).mulVec (∑ p : Fin N, c p • modeVec N p : EuclideanSpace ℝ (Fin N))) =
      ∑ p : Fin N, (c p * modeFreq N p ^ 2) • modeVec N p := by
  ext i
  change (latticeMatrix N).mulVec (∑ p : Fin N, c p • modeVec N p : EuclideanSpace ℝ (Fin N)) i = _
  rw [Matrix.mulVec, dotProduct]
  have hsum_val : ∀ j : Fin N,
      (∑ p : Fin N, c p • modeVec N p : EuclideanSpace ℝ (Fin N)) j =
        ∑ p : Fin N, c p * modeVec N p j := by
    intro j
    simp [Finset.sum_apply]
  simp_rw [hsum_val, Finset.mul_sum]
  rw [Finset.sum_comm]
  have hinner : ∀ p : Fin N,
      ∑ j : Fin N, latticeMatrix N i j * (c p * modeVec N p j) =
        c p * modeFreq N p ^ 2 * modeVec N p i := by
    intro p
    have hmul : ∑ j : Fin N, latticeMatrix N i j * (c p * modeVec N p j) =
        c p * ((latticeMatrix N).mulVec (modeVec N p) i) := by
      rw [Matrix.mulVec, dotProduct, Finset.mul_sum]
      refine Finset.sum_congr rfl fun j _ ↦ by ring
    rw [hmul, latticeMatrix_mulVec_modeVec]
    simp only [Pi.smul_apply, smul_eq_mul]
    ring
  simp_rw [hinner]
  simp [Finset.sum_apply]

/-- Helper: quadratic form `⟪M w, w⟫` in modal coordinates `w = ∑ c_p φ_p`. -/
private theorem inner_latticeMatrix_sum_modeVec {N : ℕ} (c : Fin N → ℝ) :
    let w : EuclideanSpace ℝ (Fin N) := ∑ p : Fin N, c p • modeVec N p
    inner ℝ (WithLp.toLp 2 ((latticeMatrix N).mulVec w)) w =
      (((N : ℝ) + 1) / 2) * ∑ i : Fin N, c i ^ 2 * modeFreq N i ^ 2 := by
  intro w
  rw [latticeMatrix_mulVec_sum_modeVec, sum_inner]
  have hterm : ∀ p : Fin N,
      inner ℝ ((c p * modeFreq N p ^ 2) • modeVec N p) w =
        (((N : ℝ) + 1) / 2) * (c p ^ 2 * modeFreq N p ^ 2) := by
    intro p
    rw [real_inner_smul_left]
    simp only [w, inner_sum]
    rw [Finset.sum_eq_single p]
    · rw [real_inner_smul_right, inner_modeVec_self]; ring
    · intro q _ hqp
      rw [real_inner_smul_right, inner_modeVec_ne (Ne.symm hqp), mul_zero]
    · intro hp; exact (hp (Finset.mem_univ p)).elim
  simp_rw [hterm, ← Finset.mul_sum]

/-- Single-mode nonlinear normal mode (NNM) reduction (`P7.tex:139-145`):
substituting `w(τ) = A(τ) φ_p` into the unforced acoustic-vacuum equation is equivalent to
`A''(τ) + (1/4) ω_p^4 A(τ)^3 = 0`. -/
theorem singleMode_nnm_reduction {N : ℕ} (p : Fin N)
    {A A' A'' : ℝ → ℝ} {τ : ℝ}
    (hA : ∀ t, HasDerivAt A (A' t) t) (hA' : HasDerivAt A' (A'' τ) τ) :
    let w : ℝ → EuclideanSpace ℝ (Fin N) := fun t ↦ A t • modeVec N p
    deriv (deriv w) τ +
      (2⁻¹ * ((N : ℝ) + 1)⁻¹ *
        inner ℝ (WithLp.toLp 2 ((latticeMatrix N).mulVec (w τ))) (w τ)) •
        WithLp.toLp 2 ((latticeMatrix N).mulVec (w τ)) = 0 ↔
      A'' τ + (1 / 4 : ℝ) * modeFreq N p ^ 4 * A τ ^ 3 = 0 := by
  intro w
  have hw' : deriv w = fun t ↦ A' t • modeVec N p := by
    ext t i
    have ht : HasDerivAt w (A' t • modeVec N p) t := (hA t).smul_const (modeVec N p)
    rw [ht.deriv]
  have hw'' : deriv (deriv w) τ = A'' τ • modeVec N p := by
    rw [hw']
    exact (hA'.smul_const (modeVec N p)).deriv
  have hMw : WithLp.toLp 2 ((latticeMatrix N).mulVec (w τ)) =
      (A τ * modeFreq N p ^ 2) • modeVec N p := by
    ext i
    simp only [w, PiLp.smul_apply, smul_eq_mul]
    have hmul : (latticeMatrix N).mulVec (fun j ↦ A τ * modeVec N p j) i =
        A τ * (latticeMatrix N).mulVec (modeVec N p) i := by
      rw [Matrix.mulVec, Matrix.mulVec, dotProduct, dotProduct, Finset.mul_sum]
      refine Finset.sum_congr rfl fun j _ ↦ by ring
    change (latticeMatrix N).mulVec (fun j ↦ A τ * modeVec N p j) i = _
    rw [hmul, latticeMatrix_mulVec_modeVec]
    simp only [Pi.smul_apply, smul_eq_mul]
    ring
  have hinner : inner ℝ (WithLp.toLp 2 ((latticeMatrix N).mulVec (w τ))) (w τ) =
      A τ ^ 2 * modeFreq N p ^ 2 * (((N : ℝ) + 1) / 2) := by
    rw [hMw]
    simp only [w, real_inner_smul_left, real_inner_smul_right, inner_modeVec_self]
    ring
  have hN1 : ((N : ℝ) + 1) ≠ 0 := by positivity
  have hcomb : deriv (deriv w) τ +
      (2⁻¹ * ((N : ℝ) + 1)⁻¹ *
        inner ℝ (WithLp.toLp 2 ((latticeMatrix N).mulVec (w τ))) (w τ)) •
        WithLp.toLp 2 ((latticeMatrix N).mulVec (w τ)) =
      (A'' τ + (1 / 4 : ℝ) * modeFreq N p ^ 4 * A τ ^ 3) • modeVec N p := by
    rw [hw'', hinner, hMw, smul_smul, ← add_smul]
    congr 1
    field_simp [hN1]
    ring
  rw [hcomb, smul_eq_zero]
  simp [modeVec_ne_zero p]

/-- Forced modal projection (`eq.6b` ↔ `eq.6c`, `P7.tex:181-188`):
expanding `w(τ) = ∑_p C_p(τ) φ_p` in the sine eigenbasis converts the forced acoustic-vacuum
vector ODE into the coupled modal amplitude system. -/
theorem forced_modal_projection {N : ℕ}
    {C C' C'' : Fin N → ℝ → ℝ} (F : Fin N → ℝ) {τ : ℝ}
    (hC : ∀ p t, HasDerivAt (C p) (C' p t) t)
    (hC' : ∀ p, HasDerivAt (C' p) (C'' p τ) τ) :
    let w : ℝ → EuclideanSpace ℝ (Fin N) := fun t ↦ ∑ p : Fin N, C p t • modeVec N p
    deriv (deriv w) τ +
      (2⁻¹ * ((N : ℝ) + 1)⁻¹ *
        inner ℝ (WithLp.toLp 2 ((latticeMatrix N).mulVec (w τ))) (w τ)) •
        WithLp.toLp 2 ((latticeMatrix N).mulVec (w τ)) =
      ∑ p : Fin N, (F p * Real.cos (modeFreq N p * τ)) • modeVec N p ↔
    ∀ p : Fin N,
      C'' p τ + (1 / 4 : ℝ) * (∑ i : Fin N, C i τ ^ 2 * modeFreq N i ^ 2) *
        modeFreq N p ^ 2 * C p τ = F p * Real.cos (modeFreq N p * τ) := by
  intro w
  have hw' : deriv w = fun t ↦ ∑ p : Fin N, C' p t • modeVec N p := by
    ext t i
    have ht : HasDerivAt w (∑ p : Fin N, C' p t • modeVec N p) t :=
      HasDerivAt.fun_sum fun p _ ↦ (hC p t).smul_const (modeVec N p)
    rw [ht.deriv]
  have hw'' : deriv (deriv w) τ = ∑ p : Fin N, C'' p τ • modeVec N p := by
    rw [hw']
    have ht : HasDerivAt (fun t ↦ ∑ p : Fin N, C' p t • modeVec N p)
        (∑ p : Fin N, C'' p τ • modeVec N p) τ :=
      HasDerivAt.fun_sum fun p _ ↦ (hC' p).smul_const (modeVec N p)
    exact ht.deriv
  have hN1 : ((N : ℝ) + 1) ≠ 0 := by positivity
  have hcoeff : 2⁻¹ * ((N : ℝ) + 1)⁻¹ *
      inner ℝ (WithLp.toLp 2 ((latticeMatrix N).mulVec (w τ))) (w τ) =
      (1 / 4 : ℝ) * ∑ i : Fin N, C i τ ^ 2 * modeFreq N i ^ 2 := by
    have hi := inner_latticeMatrix_sum_modeVec (fun p ↦ C p τ)
    dsimp only at hi
    dsimp only [w]
    rw [hi]
    field_simp [hN1]
    ring
  have hlhs : deriv (deriv w) τ +
      (2⁻¹ * ((N : ℝ) + 1)⁻¹ *
        inner ℝ (WithLp.toLp 2 ((latticeMatrix N).mulVec (w τ))) (w τ)) •
        WithLp.toLp 2 ((latticeMatrix N).mulVec (w τ)) =
      ∑ p : Fin N,
        (C'' p τ + (1 / 4 : ℝ) * (∑ i : Fin N, C i τ ^ 2 * modeFreq N i ^ 2) *
          modeFreq N p ^ 2 * C p τ) • modeVec N p := by
    rw [hw'', hcoeff]
    have hM := latticeMatrix_mulVec_sum_modeVec (fun p ↦ C p τ)
    dsimp only [w]
    rw [hM, Finset.smul_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun p _ ↦ ?_
    rw [smul_smul, ← add_smul]
    congr 1
    ring
  rw [hlhs]
  constructor
  · intro heq
    have hsub : ∑ p : Fin N,
        (C'' p τ + (1 / 4 : ℝ) * (∑ i : Fin N, C i τ ^ 2 * modeFreq N i ^ 2) *
          modeFreq N p ^ 2 * C p τ - F p * Real.cos (modeFreq N p * τ)) • modeVec N p = 0 := by
      simp_rw [sub_smul, Finset.sum_sub_distrib, heq, sub_self]
    have hlin := Fintype.linearIndependent_iff.mp (linearIndependent_modeVec N) _ hsub
    intro p
    linarith [hlin p]
  · intro h
    refine Finset.sum_congr rfl fun p _ ↦ by rw [h p]

/-- Modal rescaling equivalence (`P7.tex:190-197`):
under `A_p(τ) = (ω_p / 2) C_p(τ)`, the modal system `eq.6c` is equivalent to the rescaled
amplitude equations `A''_p + (∑_i A_i^2) ω_p^2 A_p = (F_p ω_p / 2) cos(ω_p τ)`. -/
theorem modal_rescaling_eq {N : ℕ}
    {C C' C'' : Fin N → ℝ → ℝ} (F : Fin N → ℝ) {τ : ℝ}
    (hC : ∀ p t, HasDerivAt (C p) (C' p t) t)
    (hC' : ∀ p, HasDerivAt (C' p) (C'' p τ) τ) :
    let A : Fin N → ℝ → ℝ := fun p t ↦ (modeFreq N p / 2) * C p t
    (∀ p : Fin N,
      C'' p τ + (1 / 4 : ℝ) * (∑ i : Fin N, C i τ ^ 2 * modeFreq N i ^ 2) *
        modeFreq N p ^ 2 * C p τ = F p * Real.cos (modeFreq N p * τ)) ↔
    (∀ p : Fin N,
      deriv (deriv (A p)) τ + (∑ i : Fin N, A i τ ^ 2) * modeFreq N p ^ 2 * A p τ =
        (F p * modeFreq N p / 2) * Real.cos (modeFreq N p * τ)) := by
  intro A
  have hA'' : ∀ p : Fin N, deriv (deriv (A p)) τ = (modeFreq N p / 2) * C'' p τ := by
    intro p
    have h1 : deriv (A p) = fun t ↦ (modeFreq N p / 2) * C' p t := by
      ext t
      exact ((hC p t).const_mul (modeFreq N p / 2)).deriv
    rw [h1]
    exact ((hC' p).const_mul (modeFreq N p / 2)).deriv
  have hsum : ∑ i : Fin N, A i τ ^ 2 =
      (1 / 4 : ℝ) * ∑ i : Fin N, C i τ ^ 2 * modeFreq N i ^ 2 := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    simp only [A]
    ring
  have hiff : ∀ p : Fin N,
      (C'' p τ + (1 / 4 : ℝ) * (∑ i : Fin N, C i τ ^ 2 * modeFreq N i ^ 2) *
        modeFreq N p ^ 2 * C p τ = F p * Real.cos (modeFreq N p * τ)) ↔
      (deriv (deriv (A p)) τ + (∑ i : Fin N, A i τ ^ 2) * modeFreq N p ^ 2 * A p τ =
        (F p * modeFreq N p / 2) * Real.cos (modeFreq N p * τ)) := by
    intro p
    rw [hA'' p, hsum]
    have hω : modeFreq N p / 2 ≠ 0 := div_ne_zero (modeFreq_ne_zero p) two_ne_zero
    constructor
    · intro h
      have hmul := congr_arg ((modeFreq N p / 2) * ·) h
      simp only [A]
      linarith
    · intro h
      apply mul_left_cancel₀ hω
      simp only [A] at h
      linarith
  exact forall_congr' hiff

/-! ### Section 3: Complex Slow-Flow, Polar, and Resonant Two-Mode Transformations -/

/-- Helper: real and imaginary parts of `exp (I * x)` for `x : ℝ`. -/
private theorem re_exp_I_ofReal (x : ℝ) : (Complex.exp (Complex.I * (x : ℂ))).re = Real.cos x := by
  rw [mul_comm, Complex.exp_ofReal_mul_I_re]

private theorem im_exp_I_ofReal (x : ℝ) : (Complex.exp (Complex.I * (x : ℂ))).im = Real.sin x := by
  rw [mul_comm, Complex.exp_ofReal_mul_I_im]

/-- Helper: derivative of `t ↦ (a t : ℂ) * exp (I * (β t : ℂ))`. -/
private theorem hasDerivAt_polar_complex {a β : ℝ → ℝ} {a' β' τ : ℝ}
    (ha : HasDerivAt a a' τ) (hβ : HasDerivAt β β' τ) :
    HasDerivAt (fun t ↦ (a t : ℂ) * Complex.exp (Complex.I * (β t : ℂ)))
      (((a' : ℂ) + Complex.I * (a τ : ℂ) * (β' : ℂ)) *
        Complex.exp (Complex.I * (β τ : ℂ))) τ := by
  have haC : HasDerivAt (fun t ↦ (a t : ℂ)) (a' : ℂ) τ := ha.ofReal_comp
  have hβC : HasDerivAt (fun t ↦ Complex.I * (β t : ℂ)) (Complex.I * (β' : ℂ)) τ :=
    (hβ.ofReal_comp).const_mul Complex.I
  have hexp : HasDerivAt (fun t ↦ Complex.exp (Complex.I * (β t : ℂ)))
      (Complex.exp (Complex.I * (β τ : ℂ)) * (Complex.I * (β' : ℂ))) τ :=
    hβC.cexp
  convert haC.mul hexp using 1
  ring

/-- Helper: polar algebraic decomposition of one complex slow-flow equation multiplied by
`exp (-I * β₁)`. -/
private theorem complexSlowFlow_polar_re_im
    {ω Ω ε μ τ a₁ a₂ a₁' β₁ β₁' Δ : ℝ}
    (h :
      let e₁ := Complex.exp (Complex.I * (β₁ : ℂ))
      let e₂ := Complex.exp (Complex.I * ((β₁ + Δ : ℝ) : ℂ))
      let ζ₁ := (a₁ : ℂ) * e₁
      let ζ₂ := (a₂ : ℂ) * e₂
      ((a₁' : ℂ) + Complex.I * (a₁ : ℂ) * (β₁' : ℂ)) * e₁ +
        (Complex.I * (Ω : ℂ) / 2) * ζ₁ -
        (Complex.I * (ω : ℂ) ^ 2 / (8 * (Ω : ℂ) ^ 3)) *
          (ζ₂ ^ 2 * starRingEnd ℂ ζ₁ +
            2 * ((‖ζ₂‖ : ℂ) ^ 2) * ζ₁ +
            3 * ((‖ζ₁‖ : ℂ) ^ 2) * ζ₁) +
        ((ε * μ * Real.cos (ω * τ) : ℝ) : ℂ) *
          Complex.exp (-Complex.I * ((Ω * τ : ℝ) : ℂ)) = 0) :
    (a₁' + (ω ^ 2 / (8 * Ω ^ 3)) * a₂ ^ 2 * a₁ * Real.sin (2 * Δ) +
      ε * μ * Real.cos (ω * τ) * Real.cos (Ω * τ + β₁) = 0) ∧
    (a₁ * β₁' + (Ω / 2) * a₁ -
      (ω ^ 2 / (8 * Ω ^ 3)) * a₁ * (3 * a₁ ^ 2 + a₂ ^ 2 * Real.cos (2 * Δ) + 2 * a₂ ^ 2) -
      ε * μ * Real.cos (ω * τ) * Real.sin (Ω * τ + β₁) = 0) := by
  dsimp only at h
  set e₁ := Complex.exp (Complex.I * (β₁ : ℂ))
  set em₁ := Complex.exp (-Complex.I * (β₁ : ℂ))
  set e₂ := Complex.exp (Complex.I * ((β₁ + Δ : ℝ) : ℂ))
  set cω : ℝ := ω ^ 2 / (8 * Ω ^ 3)
  have he₁m : e₁ * em₁ = 1 := by
    simp only [e₁, em₁, ← Complex.exp_add]
    rw [show Complex.I * (β₁ : ℂ) + -Complex.I * (β₁ : ℂ) = 0 by ring, Complex.exp_zero]
  have hnorm : ∀ (a β : ℝ), ‖(a : ℂ) * Complex.exp (Complex.I * (β : ℂ))‖ ^ 2 = a ^ 2 := by
    intro a β
    rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, mul_comm Complex.I,
      Complex.norm_exp_ofReal_mul_I, mul_one, sq_abs]
  have hn₁C : ((‖(a₁ : ℂ) * e₁‖ : ℂ) ^ 2) = ((a₁ ^ 2 : ℝ) : ℂ) := by
    exact_mod_cast hnorm a₁ β₁
  have hn₂C : ((‖(a₂ : ℂ) * e₂‖ : ℂ) ^ 2) = ((a₂ ^ 2 : ℝ) : ℂ) := by
    exact_mod_cast hnorm a₂ (β₁ + Δ)
  have hconj : starRingEnd ℂ ((a₁ : ℂ) * e₁) = (a₁ : ℂ) * em₁ := by
    rw [map_mul, Complex.conj_ofReal]
    congr 1
    simp only [e₁, em₁, ← Complex.exp_conj, map_mul, Complex.conj_I, Complex.conj_ofReal]
  have hE : e₂ ^ 2 * em₁ * em₁ = Complex.exp (Complex.I * ((2 * Δ : ℝ) : ℂ)) := by
    simp only [e₂, em₁, sq, ← Complex.exp_add]
    congr 1; push_cast; ring
  have hforce : Complex.exp (-Complex.I * ((Ω * τ : ℝ) : ℂ)) * em₁ =
      Complex.exp (Complex.I * ((-(Ω * τ + β₁) : ℝ) : ℂ)) := by
    simp only [em₁, ← Complex.exp_add]
    congr 1; push_cast; ring
  have hcω : Complex.I * (ω : ℂ) ^ 2 / (8 * (Ω : ℂ) ^ 3) = Complex.I * (cω : ℂ) := by
    simp only [cω]; push_cast; ring
  have hsimp :
      (a₁' : ℂ) + Complex.I * ((a₁ * β₁' + (Ω / 2) * a₁ : ℝ) : ℂ) -
        Complex.I * (cω : ℂ) *
          (((a₂ ^ 2 * a₁ : ℝ) : ℂ) * Complex.exp (Complex.I * ((2 * Δ : ℝ) : ℂ)) +
            ((2 * a₂ ^ 2 * a₁ + 3 * a₁ ^ 3 : ℝ) : ℂ)) +
        ((ε * μ * Real.cos (ω * τ) : ℝ) : ℂ) *
          Complex.exp (Complex.I * ((-(Ω * τ + β₁) : ℝ) : ℂ)) = 0 := by
    have hmul := congr_arg (· * em₁) h
    rw [zero_mul, hcω, hn₁C, hn₂C, hconj] at hmul
    have hrew :
        (((a₁' : ℂ) + Complex.I * (a₁ : ℂ) * (β₁' : ℂ)) * e₁ +
          (Complex.I * (Ω : ℂ) / 2) * ((a₁ : ℂ) * e₁) -
          (Complex.I * (cω : ℂ)) *
            (((a₂ : ℂ) * e₂) ^ 2 * ((a₁ : ℂ) * em₁) +
              2 * ((a₂ ^ 2 : ℝ) : ℂ) * ((a₁ : ℂ) * e₁) +
              3 * ((a₁ ^ 2 : ℝ) : ℂ) * ((a₁ : ℂ) * e₁)) +
          ((ε * μ * Real.cos (ω * τ) : ℝ) : ℂ) *
            Complex.exp (-Complex.I * ((Ω * τ : ℝ) : ℂ))) * em₁ =
        ((a₁' : ℂ) + Complex.I * (a₁ : ℂ) * (β₁' : ℂ) +
          (Complex.I * (Ω : ℂ) / 2) * (a₁ : ℂ) -
          Complex.I * (cω : ℂ) *
            (2 * ((a₂ ^ 2 : ℝ) : ℂ) * (a₁ : ℂ) + 3 * ((a₁ ^ 2 : ℝ) : ℂ) * (a₁ : ℂ))) *
            (e₁ * em₁) -
          Complex.I * (cω : ℂ) * ((a₂ : ℂ) ^ 2 * (a₁ : ℂ)) * (e₂ ^ 2 * em₁ * em₁) +
          ((ε * μ * Real.cos (ω * τ) : ℝ) : ℂ) *
            (Complex.exp (-Complex.I * ((Ω * τ : ℝ) : ℂ)) * em₁) := by ring
    rw [hrew, he₁m, hE, hforce, mul_one] at hmul
    rw [← hmul]
    push_cast
    ring
  have hre := congr_arg Complex.re hsimp
  have him := congr_arg Complex.im hsimp
  simp only [Complex.add_re, Complex.sub_re, Complex.mul_re, Complex.add_im, Complex.sub_im,
    Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im, Complex.I_re, Complex.I_im,
    re_exp_I_ofReal, im_exp_I_ofReal, Real.cos_neg, Real.sin_neg, Complex.zero_re,
    Complex.zero_im] at hre him
  constructor
  · simp only [cω] at hre; linarith
  · simp only [cω] at him; linarith

/-- Polar reduction of the averaged complex slow-flow equations (`P7.tex:217-236`, `eq.28`):
substituting `ζ₁ = a₁ exp(i β₁)` and `ζ₂ = a₂ exp(i β₂)` with `Δ = β₂ - β₁` and
`a₁(τ), a₂(τ) ≠ 0` yields the polar system `eq.28` for `(a₁', a₂', Δ')`. -/
theorem complexSlowFlow_to_polar
    {ω_k ω_p Ω ε μ₁ μ₂ τ : ℝ}
    {a₁ a₂ β₁ β₂ : ℝ → ℝ} {a₁' a₂' β₁' β₂' : ℝ}
    (ha₁ : HasDerivAt a₁ a₁' τ) (ha₂ : HasDerivAt a₂ a₂' τ)
    (hβ₁ : HasDerivAt β₁ β₁' τ) (hβ₂ : HasDerivAt β₂ β₂' τ)
    (ha₁_ne : a₁ τ ≠ 0) (ha₂_ne : a₂ τ ≠ 0)
    (hζ₁ :
      let ζ₁ : ℝ → ℂ := fun t ↦ (a₁ t : ℂ) * Complex.exp (Complex.I * (β₁ t : ℂ))
      let ζ₂ : ℝ → ℂ := fun t ↦ (a₂ t : ℂ) * Complex.exp (Complex.I * (β₂ t : ℂ))
      deriv ζ₁ τ + (Complex.I * (Ω : ℂ) / 2) * ζ₁ τ -
        (Complex.I * (ω_k : ℂ) ^ 2 / (8 * (Ω : ℂ) ^ 3)) *
          (ζ₂ τ ^ 2 * starRingEnd ℂ (ζ₁ τ) +
            2 * ((‖ζ₂ τ‖ : ℂ) ^ 2) * ζ₁ τ +
            3 * ((‖ζ₁ τ‖ : ℂ) ^ 2) * ζ₁ τ) +
        ((ε * μ₁ * Real.cos (ω_k * τ) : ℝ) : ℂ) *
          Complex.exp (-Complex.I * ((Ω * τ : ℝ) : ℂ)) = 0)
    (hζ₂ :
      let ζ₁ : ℝ → ℂ := fun t ↦ (a₁ t : ℂ) * Complex.exp (Complex.I * (β₁ t : ℂ))
      let ζ₂ : ℝ → ℂ := fun t ↦ (a₂ t : ℂ) * Complex.exp (Complex.I * (β₂ t : ℂ))
      deriv ζ₂ τ + (Complex.I * (Ω : ℂ) / 2) * ζ₂ τ -
        (Complex.I * (ω_p : ℂ) ^ 2 / (8 * (Ω : ℂ) ^ 3)) *
          (ζ₁ τ ^ 2 * starRingEnd ℂ (ζ₂ τ) +
            2 * ((‖ζ₁ τ‖ : ℂ) ^ 2) * ζ₂ τ +
            3 * ((‖ζ₂ τ‖ : ℂ) ^ 2) * ζ₂ τ) +
        ((ε * μ₂ * Real.cos (ω_p * τ) : ℝ) : ℂ) *
          Complex.exp (-Complex.I * ((Ω * τ : ℝ) : ℂ)) = 0) :
    let Δ := β₂ τ - β₁ τ
    let Δ' := β₂' - β₁'
    (a₁' + (ω_k ^ 2 / (8 * Ω ^ 3)) * a₂ τ ^ 2 * a₁ τ * Real.sin (2 * Δ) +
        ε * μ₁ * Real.cos (ω_k * τ) * Real.cos (Ω * τ + β₁ τ) = 0) ∧
    (a₂' - (ω_p ^ 2 / (8 * Ω ^ 3)) * a₁ τ ^ 2 * a₂ τ * Real.sin (2 * Δ) +
        ε * μ₂ * Real.cos (ω_p * τ) * Real.cos (Ω * τ + β₁ τ + Δ) = 0) ∧
    (Δ' - (ω_p ^ 2 / (8 * Ω ^ 3)) *
          (3 * a₂ τ ^ 2 + a₁ τ ^ 2 * Real.cos (2 * Δ) + 2 * a₁ τ ^ 2) +
        (ω_k ^ 2 / (8 * Ω ^ 3)) *
          (3 * a₁ τ ^ 2 + a₂ τ ^ 2 * Real.cos (2 * Δ) + 2 * a₂ τ ^ 2) -
        (ε * μ₂ / a₂ τ) * Real.cos (ω_p * τ) * Real.sin (Ω * τ + β₁ τ + Δ) +
        (ε * μ₁ / a₁ τ) * Real.cos (ω_k * τ) * Real.sin (Ω * τ + β₁ τ) = 0) := by
  dsimp only at hζ₁ hζ₂ ⊢
  set Δ := β₂ τ - β₁ τ
  rw [(hasDerivAt_polar_complex ha₁ hβ₁).deriv] at hζ₁
  rw [(hasDerivAt_polar_complex ha₂ hβ₂).deriv] at hζ₂
  have hβ₂_eq : β₁ τ + Δ = β₂ τ := by simp only [Δ]; ring
  have hβ₁_eq : β₂ τ + (-Δ) = β₁ τ := by simp only [Δ]; ring
  rcases complexSlowFlow_polar_re_im (ω := ω_k) (Ω := Ω) (ε := ε) (μ := μ₁) (τ := τ)
    (a₁ := a₁ τ) (a₂ := a₂ τ) (a₁' := a₁') (β₁ := β₁ τ) (β₁' := β₁') (Δ := Δ)
    (by simpa only [hβ₂_eq] using hζ₁) with ⟨h1_re, h1_im⟩
  rcases complexSlowFlow_polar_re_im (ω := ω_p) (Ω := Ω) (ε := ε) (μ := μ₂) (τ := τ)
    (a₁ := a₂ τ) (a₂ := a₁ τ) (a₁' := a₂') (β₁ := β₂ τ) (β₁' := β₂') (Δ := -Δ)
    (by simpa only [hβ₁_eq] using hζ₂) with ⟨h2_re, h2_im⟩
  have hsin_neg : Real.sin (2 * -Δ) = -Real.sin (2 * Δ) := by
    rw [show 2 * -Δ = -(2 * Δ) by ring, Real.sin_neg]
  have hcos_neg : Real.cos (2 * -Δ) = Real.cos (2 * Δ) := by
    rw [show 2 * -Δ = -(2 * Δ) by ring, Real.cos_neg]
  have hph : Ω * τ + β₂ τ = Ω * τ + β₁ τ + Δ := by simp only [Δ]; ring
  refine ⟨h1_re, ?_, ?_⟩
  · rw [hsin_neg, hph] at h2_re
    linarith
  · rw [hcos_neg, hph] at h2_im
    have hdiv₁ : β₁' + Ω / 2 -
        (ω_k ^ 2 / (8 * Ω ^ 3)) *
          (3 * a₁ τ ^ 2 + a₂ τ ^ 2 * Real.cos (2 * Δ) + 2 * a₂ τ ^ 2) -
        (ε * μ₁ / a₁ τ) * Real.cos (ω_k * τ) * Real.sin (Ω * τ + β₁ τ) = 0 := by
      apply mul_left_cancel₀ ha₁_ne
      have hmul : a₁ τ * (β₁' + Ω / 2 -
          (ω_k ^ 2 / (8 * Ω ^ 3)) *
            (3 * a₁ τ ^ 2 + a₂ τ ^ 2 * Real.cos (2 * Δ) + 2 * a₂ τ ^ 2) -
          (ε * μ₁ / a₁ τ) * Real.cos (ω_k * τ) * Real.sin (Ω * τ + β₁ τ)) =
          a₁ τ * β₁' + (Ω / 2) * a₁ τ -
          (ω_k ^ 2 / (8 * Ω ^ 3)) * a₁ τ *
            (3 * a₁ τ ^ 2 + a₂ τ ^ 2 * Real.cos (2 * Δ) + 2 * a₂ τ ^ 2) -
          ε * μ₁ * Real.cos (ω_k * τ) * Real.sin (Ω * τ + β₁ τ) := by
        field_simp [ha₁_ne]
      rw [hmul, mul_zero]; exact h1_im
    have hdiv₂ : β₂' + Ω / 2 -
        (ω_p ^ 2 / (8 * Ω ^ 3)) *
          (3 * a₂ τ ^ 2 + a₁ τ ^ 2 * Real.cos (2 * Δ) + 2 * a₁ τ ^ 2) -
        (ε * μ₂ / a₂ τ) * Real.cos (ω_p * τ) * Real.sin (Ω * τ + β₁ τ + Δ) = 0 := by
      apply mul_left_cancel₀ ha₂_ne
      have hmul : a₂ τ * (β₂' + Ω / 2 -
          (ω_p ^ 2 / (8 * Ω ^ 3)) *
            (3 * a₂ τ ^ 2 + a₁ τ ^ 2 * Real.cos (2 * Δ) + 2 * a₁ τ ^ 2) -
          (ε * μ₂ / a₂ τ) * Real.cos (ω_p * τ) * Real.sin (Ω * τ + β₁ τ + Δ)) =
          a₂ τ * β₂' + (Ω / 2) * a₂ τ -
          (ω_p ^ 2 / (8 * Ω ^ 3)) * a₂ τ *
            (3 * a₂ τ ^ 2 + a₁ τ ^ 2 * Real.cos (2 * Δ) + 2 * a₁ τ ^ 2) -
          ε * μ₂ * Real.cos (ω_p * τ) * Real.sin (Ω * τ + β₁ τ + Δ) := by
        field_simp [ha₂_ne]
      rw [hmul, mul_zero]; exact h2_im
    linarith

/-- Coordinate transformation from polar amplitudes `(a₁, a₂, Δ)` to `(ρ, θ, Δ)` (`P7.tex:238-246`):
substituting `a₁ = (ρ / ω_p) sin θ` and `a₂ = (ρ / ω_k) cos θ` into `eq.28` produces the
`(ρ', θ', Δ')` ODE system. -/
theorem polar_to_rhoThetaDelta
    {ω_k ω_p Ω ε μ₁ μ₂ β₁ τ : ℝ}
    {ρ θ Δ : ℝ → ℝ} {ρ' θ' Δ' : ℝ}
    (hρ : HasDerivAt ρ ρ' τ) (hθ : HasDerivAt θ θ' τ)
    (hωk : ω_k ≠ 0) (hωp : ω_p ≠ 0) (hρ_ne : ρ τ ≠ 0)
    (hsin_ne : Real.sin (θ τ) ≠ 0) (hcos_ne : Real.cos (θ τ) ≠ 0)
    (h1 :
      let a₁ : ℝ → ℝ := fun t ↦ (ρ t / ω_p) * Real.sin (θ t)
      let a₂ : ℝ → ℝ := fun t ↦ (ρ t / ω_k) * Real.cos (θ t)
      deriv a₁ τ + (ω_k ^ 2 / (8 * Ω ^ 3)) * a₂ τ ^ 2 * a₁ τ * Real.sin (2 * Δ τ) +
        ε * μ₁ * Real.cos (ω_k * τ) * Real.cos (Ω * τ + β₁) = 0)
    (h2 :
      let a₁ : ℝ → ℝ := fun t ↦ (ρ t / ω_p) * Real.sin (θ t)
      let a₂ : ℝ → ℝ := fun t ↦ (ρ t / ω_k) * Real.cos (θ t)
      deriv a₂ τ - (ω_p ^ 2 / (8 * Ω ^ 3)) * a₁ τ ^ 2 * a₂ τ * Real.sin (2 * Δ τ) +
        ε * μ₂ * Real.cos (ω_p * τ) * Real.cos (Ω * τ + β₁ + Δ τ) = 0)
    (h3 :
      let a₁ : ℝ → ℝ := fun t ↦ (ρ t / ω_p) * Real.sin (θ t)
      let a₂ : ℝ → ℝ := fun t ↦ (ρ t / ω_k) * Real.cos (θ t)
      Δ' - (ω_p ^ 2 / (8 * Ω ^ 3)) *
            (3 * a₂ τ ^ 2 + a₁ τ ^ 2 * Real.cos (2 * Δ τ) + 2 * a₁ τ ^ 2) +
          (ω_k ^ 2 / (8 * Ω ^ 3)) *
            (3 * a₁ τ ^ 2 + a₂ τ ^ 2 * Real.cos (2 * Δ τ) + 2 * a₂ τ ^ 2) -
          (ε * μ₂ / a₂ τ) * Real.cos (ω_p * τ) * Real.sin (Ω * τ + β₁ + Δ τ) +
          (ε * μ₁ / a₁ τ) * Real.cos (ω_k * τ) * Real.sin (Ω * τ + β₁) = 0) :
    (ρ' =
      -ε * μ₁ * ω_p * Real.sin (θ τ) * Real.cos (ω_k * τ) * Real.cos (Ω * τ + β₁) -
      ε * μ₂ * ω_k * Real.cos (θ τ) * Real.cos (ω_p * τ) * Real.cos (Ω * τ + Δ τ + β₁)) ∧
    (θ' + (ρ τ ^ 2 / (16 * Ω ^ 3)) * Real.sin (2 * θ τ) * Real.sin (2 * Δ τ) +
      ε * μ₁ * ω_p * (Real.cos (θ τ) / ρ τ) * Real.cos (ω_k * τ) * Real.cos (Ω * τ + β₁) -
      ε * μ₂ * ω_k * (Real.sin (θ τ) / ρ τ) * Real.cos (ω_p * τ) *
        Real.cos (Ω * τ + Δ τ + β₁) = 0) ∧
    (Δ' - (ρ τ ^ 2 / (8 * Ω ^ 3)) *
        (3 * (ω_p ^ 2 / ω_k ^ 2) * Real.cos (θ τ) ^ 2 -
          3 * (ω_k ^ 2 / ω_p ^ 2) * Real.sin (θ τ) ^ 2 -
          Real.cos (2 * θ τ) * (2 + Real.cos (2 * Δ τ))) -
      (ε * μ₂ * ω_k / (ρ τ * Real.cos (θ τ))) * Real.cos (ω_p * τ) *
        Real.sin (Ω * τ + Δ τ + β₁) +
      (ε * μ₁ * ω_p / (ρ τ * Real.sin (θ τ))) * Real.cos (ω_k * τ) *
        Real.sin (Ω * τ + β₁) = 0) := by
  dsimp only at h1 h2 h3
  have hd₁ : deriv (fun t ↦ (ρ t / ω_p) * Real.sin (θ t)) τ =
      (ρ' / ω_p) * Real.sin (θ τ) + (ρ τ / ω_p) * (Real.cos (θ τ) * θ') :=
    ((hρ.div_const ω_p).mul hθ.sin).deriv
  have hd₂ : deriv (fun t ↦ (ρ t / ω_k) * Real.cos (θ t)) τ =
      (ρ' / ω_k) * Real.cos (θ τ) + (ρ τ / ω_k) * (-Real.sin (θ τ) * θ') :=
    ((hρ.div_const ω_k).mul hθ.cos).deriv
  rw [hd₁] at h1
  rw [hd₂] at h2
  have hph : Ω * τ + β₁ + Δ τ = Ω * τ + Δ τ + β₁ := by ring
  rw [hph] at h2 h3
  set sθ := Real.sin (θ τ)
  set cθ := Real.cos (θ τ)
  set F₁ := ε * μ₁ * Real.cos (ω_k * τ) * Real.cos (Ω * τ + β₁)
  set F₂ := ε * μ₂ * Real.cos (ω_p * τ) * Real.cos (Ω * τ + Δ τ + β₁)
  have hsc : sθ ^ 2 + cθ ^ 2 = 1 := Real.sin_sq_add_cos_sq (θ τ)
  have hsin2 : Real.sin (2 * θ τ) = 2 * sθ * cθ := Real.sin_two_mul (θ τ)
  have hcos2 : Real.cos (2 * θ τ) = cθ ^ 2 - sθ ^ 2 := Real.cos_two_mul' (θ τ)
  have h1' : ρ' * sθ + ρ τ * cθ * θ' +
      (ρ τ ^ 3 / (8 * Ω ^ 3)) * cθ ^ 2 * sθ * Real.sin (2 * Δ τ) + ω_p * F₁ = 0 := by
    have hmul := congr_arg (ω_p * ·) h1
    rw [mul_zero] at hmul
    have halg : ω_p * ((ρ' / ω_p) * sθ + (ρ τ / ω_p) * (cθ * θ') +
        (ω_k ^ 2 / (8 * Ω ^ 3)) * ((ρ τ / ω_k) * cθ) ^ 2 * ((ρ τ / ω_p) * sθ) *
          Real.sin (2 * Δ τ) + F₁) =
        ρ' * sθ + ρ τ * cθ * θ' +
          (ρ τ ^ 3 / (8 * Ω ^ 3)) * cθ ^ 2 * sθ * Real.sin (2 * Δ τ) + ω_p * F₁ := by
      field_simp [hωk, hωp]
    rwa [halg] at hmul
  have h2' : ρ' * cθ - ρ τ * sθ * θ' -
      (ρ τ ^ 3 / (8 * Ω ^ 3)) * sθ ^ 2 * cθ * Real.sin (2 * Δ τ) + ω_k * F₂ = 0 := by
    have hmul := congr_arg (ω_k * ·) h2
    rw [mul_zero] at hmul
    have halg : ω_k * ((ρ' / ω_k) * cθ + (ρ τ / ω_k) * (-sθ * θ') -
        (ω_p ^ 2 / (8 * Ω ^ 3)) * ((ρ τ / ω_p) * sθ) ^ 2 * ((ρ τ / ω_k) * cθ) *
          Real.sin (2 * Δ τ) + F₂) =
        ρ' * cθ - ρ τ * sθ * θ' -
          (ρ τ ^ 3 / (8 * Ω ^ 3)) * sθ ^ 2 * cθ * Real.sin (2 * Δ τ) + ω_k * F₂ := by
      field_simp [hωk, hωp]; ring
    rwa [halg] at hmul
  refine ⟨?_, ?_, ?_⟩
  · have hcomb : ρ' * (sθ ^ 2 + cθ ^ 2) + sθ * (ω_p * F₁) + cθ * (ω_k * F₂) = 0 := by
      linear_combination sθ * h1' + cθ * h2'
    rw [hsc, mul_one] at hcomb
    simp only [F₁, F₂] at hcomb
    linarith
  · have hcomb : ρ τ * (sθ ^ 2 + cθ ^ 2) *
        (θ' + (ρ τ ^ 2 / (16 * Ω ^ 3)) * (2 * sθ * cθ) * Real.sin (2 * Δ τ)) +
        cθ * (ω_p * F₁) - sθ * (ω_k * F₂) = 0 := by
      linear_combination cθ * h1' - sθ * h2'
    rw [hsc, mul_one, ← hsin2] at hcomb
    apply mul_left_cancel₀ hρ_ne
    rw [mul_zero]
    have hmul : ρ τ * (θ' + (ρ τ ^ 2 / (16 * Ω ^ 3)) * Real.sin (2 * θ τ) * Real.sin (2 * Δ τ) +
        ε * μ₁ * ω_p * (cθ / ρ τ) * Real.cos (ω_k * τ) * Real.cos (Ω * τ + β₁) -
        ε * μ₂ * ω_k * (sθ / ρ τ) * Real.cos (ω_p * τ) * Real.cos (Ω * τ + Δ τ + β₁)) =
        ρ τ * (θ' + (ρ τ ^ 2 / (16 * Ω ^ 3)) * Real.sin (2 * θ τ) * Real.sin (2 * Δ τ)) +
        cθ * (ω_p * F₁) - sθ * (ω_k * F₂) := by
      simp only [F₁, F₂]; field_simp [hρ_ne]
    rw [hmul]; exact hcomb
  · have hf1 : ε * μ₁ / ((ρ τ / ω_p) * sθ) = ε * μ₁ * ω_p / (ρ τ * sθ) := by
      field_simp [hωp, hρ_ne, hsin_ne]
    have hf2 : ε * μ₂ / ((ρ τ / ω_k) * cθ) = ε * μ₂ * ω_k / (ρ τ * cθ) := by
      field_simp [hωk, hρ_ne, hcos_ne]
    have hbr :
        -(ω_p ^ 2 / (8 * Ω ^ 3)) *
            (3 * ((ρ τ / ω_k) * cθ) ^ 2 + ((ρ τ / ω_p) * sθ) ^ 2 * Real.cos (2 * Δ τ) +
              2 * ((ρ τ / ω_p) * sθ) ^ 2) +
          (ω_k ^ 2 / (8 * Ω ^ 3)) *
            (3 * ((ρ τ / ω_p) * sθ) ^ 2 + ((ρ τ / ω_k) * cθ) ^ 2 * Real.cos (2 * Δ τ) +
              2 * ((ρ τ / ω_k) * cθ) ^ 2) =
        -(ρ τ ^ 2 / (8 * Ω ^ 3)) *
          (3 * (ω_p ^ 2 / ω_k ^ 2) * cθ ^ 2 -
            3 * (ω_k ^ 2 / ω_p ^ 2) * sθ ^ 2 -
            Real.cos (2 * θ τ) * (2 + Real.cos (2 * Δ τ))) := by
      rw [hcos2]
      have h1_term : ω_p ^ 2 *
          (3 * ((ρ τ / ω_k) * cθ) ^ 2 + ((ρ τ / ω_p) * sθ) ^ 2 * Real.cos (2 * Δ τ) +
            2 * ((ρ τ / ω_p) * sθ) ^ 2) =
          ρ τ ^ 2 * (3 * (ω_p ^ 2 / ω_k ^ 2) * cθ ^ 2 +
            sθ ^ 2 * (2 + Real.cos (2 * Δ τ))) := by
        field_simp [hωk, hωp]; ring
      have h2_term : ω_k ^ 2 *
          (3 * ((ρ τ / ω_p) * sθ) ^ 2 + ((ρ τ / ω_k) * cθ) ^ 2 * Real.cos (2 * Δ τ) +
            2 * ((ρ τ / ω_k) * cθ) ^ 2) =
          ρ τ ^ 2 * (3 * (ω_k ^ 2 / ω_p ^ 2) * sθ ^ 2 +
            cθ ^ 2 * (2 + Real.cos (2 * Δ τ))) := by
        field_simp [hωk, hωp]; ring
      linear_combination -(1 / (8 * Ω ^ 3)) * h1_term + (1 / (8 * Ω ^ 3)) * h2_term
    rw [hf1, hf2] at h3
    linarith [h3, hbr]

/-- Resonant reduction to `twoModeVectorField` (`eq.29`, `P7.tex:249-258`):
specializing `ω_p = ω_k = P` (`P ≠ 0`), `Ω = k P`, and rescaling `P μᵢ_raw = μᵢ` reduces the
`(ρ, θ, Δ)` ODE system identically to `twoModeVectorField k P μ₁ μ₂ β₁ ε`. -/
theorem resonant_reduction_eq29
    {k : ℕ} {P μ₁_raw μ₂_raw μ₁ μ₂ β₁ ε τ : ℝ}
    {θ Δ ρ : ℝ → ℝ} {θ' Δ' ρ' : ℝ}
    (hP : P ≠ 0) (hμ₁ : P * μ₁_raw = μ₁) (hμ₂ : P * μ₂_raw = μ₂)
    (hθ : HasDerivAt θ θ' τ) (hΔ : HasDerivAt Δ Δ' τ) (hρ : HasDerivAt ρ ρ' τ)
    (hρ_eq : ρ' =
      -ε * μ₁_raw * P * Real.sin (θ τ) * Real.cos (P * τ) *
        Real.cos ((k : ℝ) * P * τ + β₁) -
      ε * μ₂_raw * P * Real.cos (θ τ) * Real.cos (P * τ) *
        Real.cos ((k : ℝ) * P * τ + Δ τ + β₁))
    (hθ_eq : θ' + (ρ τ ^ 2 / (16 * ((k : ℝ) * P) ^ 3)) *
        Real.sin (2 * θ τ) * Real.sin (2 * Δ τ) +
      ε * μ₁_raw * P * (Real.cos (θ τ) / ρ τ) * Real.cos (P * τ) *
        Real.cos ((k : ℝ) * P * τ + β₁) -
      ε * μ₂_raw * P * (Real.sin (θ τ) / ρ τ) * Real.cos (P * τ) *
        Real.cos ((k : ℝ) * P * τ + Δ τ + β₁) = 0)
    (hΔ_eq : Δ' - (ρ τ ^ 2 / (8 * ((k : ℝ) * P) ^ 3)) *
        (3 * (P ^ 2 / P ^ 2) * Real.cos (θ τ) ^ 2 -
          3 * (P ^ 2 / P ^ 2) * Real.sin (θ τ) ^ 2 -
          Real.cos (2 * θ τ) * (2 + Real.cos (2 * Δ τ))) -
      (ε * μ₂_raw * P / (ρ τ * Real.cos (θ τ))) * Real.cos (P * τ) *
        Real.sin ((k : ℝ) * P * τ + Δ τ + β₁) +
      (ε * μ₁_raw * P / (ρ τ * Real.sin (θ τ))) * Real.cos (P * τ) *
        Real.sin ((k : ℝ) * P * τ + β₁) = 0) :
    HasDerivAt (fun t ↦ (θ t, Δ t, ρ t))
      (twoModeVectorField k P μ₁ μ₂ β₁ ε τ (θ τ, Δ τ, ρ τ)) τ := by
  have hprod : HasDerivAt (fun t ↦ (θ t, Δ t, ρ t)) (θ', Δ', ρ') τ :=
    hθ.prodMk (hΔ.prodMk hρ)
  suffices hvec : (θ', Δ', ρ') = twoModeVectorField k P μ₁ μ₂ β₁ ε τ (θ τ, Δ τ, ρ τ) by
    rwa [← hvec]
  rw [twoModeVectorField_def, g1_def, g2_def, g3_def,
    g11_def, g12_def, g21_def, g22_def, g31_def, g32_def]
  simp only [Prod.mk.injEq]
  have hP2 : P ^ 2 / P ^ 2 = 1 := div_self (pow_ne_zero 2 hP)
  have hcos2θ : Real.cos (2 * θ τ) = Real.cos (θ τ) ^ 2 - Real.sin (θ τ) ^ 2 :=
    Real.cos_two_mul' (θ τ)
  have hcos2Δ : Real.cos (2 * Δ τ) = 1 - 2 * Real.sin (Δ τ) ^ 2 := by
    have h := Real.cos_two_mul' (Δ τ)
    have hsc := Real.sin_sq_add_cos_sq (Δ τ)
    linarith
  refine ⟨?_, ?_, ?_⟩
  · have h1 : θ' =
        -(ρ τ ^ 2 / (16 * (k : ℝ) ^ 3 * P ^ 3)) * Real.sin (2 * θ τ) * Real.sin (2 * Δ τ) +
        ε * (ρ τ)⁻¹ *
          ((P * μ₁_raw) * (-Real.cos (θ τ) * Real.cos (P * τ) *
              Real.cos ((k : ℝ) * P * τ + β₁)) +
            (P * μ₂_raw) * (Real.sin (θ τ) * Real.cos (P * τ) *
              Real.cos ((k : ℝ) * P * τ + Δ τ + β₁))) := by
      have hpow : 16 * ((k : ℝ) * P) ^ 3 = 16 * (k : ℝ) ^ 3 * P ^ 3 := by ring
      rw [hpow] at hθ_eq
      simp only [div_eq_mul_inv] at hθ_eq ⊢
      linarith
    rwa [hμ₁, hμ₂] at h1
  · rw [hP2] at hΔ_eq
    have hbr : 3 * 1 * Real.cos (θ τ) ^ 2 - 3 * 1 * Real.sin (θ τ) ^ 2 -
        Real.cos (2 * θ τ) * (2 + Real.cos (2 * Δ τ)) =
        2 * Real.cos (2 * θ τ) * Real.sin (Δ τ) ^ 2 := by
      rw [hcos2Δ, hcos2θ]; ring
    rw [hbr] at hΔ_eq
    have h2 : Δ' =
        (ρ τ ^ 2 / (4 * (k : ℝ) ^ 3 * P ^ 3)) * Real.cos (2 * θ τ) * Real.sin (Δ τ) ^ 2 +
        ε * (ρ τ)⁻¹ *
          ((P * μ₁_raw) *
              (-(Real.cos (P * τ) / Real.sin (θ τ)) * Real.sin ((k : ℝ) * P * τ + β₁)) +
            (P * μ₂_raw) *
              ((Real.cos (P * τ) / Real.cos (θ τ)) *
                Real.sin ((k : ℝ) * P * τ + Δ τ + β₁))) := by
      have hfac : (ρ τ ^ 2 / (8 * ((k : ℝ) * P) ^ 3)) *
          (2 * Real.cos (2 * θ τ) * Real.sin (Δ τ) ^ 2) =
          (ρ τ ^ 2 / (4 * (k : ℝ) ^ 3 * P ^ 3)) * Real.cos (2 * θ τ) * Real.sin (Δ τ) ^ 2 := by
        simp only [div_eq_mul_inv, mul_pow, mul_inv]
        ring
      rw [hfac] at hΔ_eq
      have hdiv1 : ε * μ₁_raw * P / (ρ τ * Real.sin (θ τ)) =
          ε * (ρ τ)⁻¹ * (P * μ₁_raw) * (Real.sin (θ τ))⁻¹ := by
        simp only [div_eq_mul_inv, mul_inv]; ring
      have hdiv2 : ε * μ₂_raw * P / (ρ τ * Real.cos (θ τ)) =
          ε * (ρ τ)⁻¹ * (P * μ₂_raw) * (Real.cos (θ τ))⁻¹ := by
        simp only [div_eq_mul_inv, mul_inv]; ring
      rw [hdiv1, hdiv2] at hΔ_eq
      simp only [div_eq_mul_inv] at hΔ_eq ⊢
      linarith
    rwa [hμ₁, hμ₂] at h2
  · rw [← hμ₁, ← hμ₂]
    linarith

end Papers.arxiv_2401_14227

end
