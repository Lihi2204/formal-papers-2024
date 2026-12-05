module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Harish S. Bhat, Hardeep Bassi, Christine M.
   Isborn, "Nonlinear Optimal Control of Electron Dynamics within Hartree-Fock Theory",
   arXiv:2412.03672, https://arxiv.org/abs/2412.03672v1. Original paper copyright (c) 2024 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.Matrix.Hermitian
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
public import TauCeti.Analysis.Matrix.Frobenius

import Mathlib.Analysis.Calculus.Deriv.Star
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Complex.RealDeriv
import Mathlib.Analysis.Matrix.Order
import Mathlib.Analysis.Matrix.PosDef

/-!
# Continuous-Time TDHF Dynamics, Fidelity Bounds, and Optimal Control Objective

This module formalizes the continuous-time time-dependent Hartree-Fock (TDHF) formulation from
Bhat, Bassi, and Isborn, *"Nonlinear Optimal Control of Electron Dynamics within Hartree-Fock
Theory"* (`arXiv:2412.03672`), under standard Lean axioms.

## Main declarations

* `commutator`: matrix commutator $[A, B] = A B - B A$ and its trace and adjoint identities.
* `IsContinuousTDHFSolution`, `IsContinuousLvNSolution`: continuous-time TDHF equation
  $i \frac{dP}{dt} = [H(P(t), t), P(t)]$ and linear Liouville-von Neumann specialization.
* `continuousTDHF_trace_eq`, `continuousTDHF_isHermitian`, `continuousTDHF_idempotent`: exact
  conservation of trace, Hermitian symmetry, and idempotency along TDHF trajectories with
  Hermitian Hamiltonians.
* `fidelity`, `fidelity_bounds`, `fidelity_symm`, `frobenius_norm_sq_sub_eq_of_idempotent`,
  `fidelity_eq_iff_eq`, `continuousTDHF_fidelity_bounds`: quantum state fidelity
  $\mathcal{F}(P, P_T) = \mathrm{trace}(P P_T P)$ and its sharp bounds on $[0, N_e / 2]$.
* `continuousObjective`, `continuousObjective_ge_neg_bound`: continuous-time optimal control
  objective functional and its lower bound.
-/

@[expose] public section

noncomputable section

open scoped Matrix Matrix.Norms.Frobenius InnerProductSpace

namespace Papers.arxiv_2412_03672

variable {n : Type*} [Fintype n]

/-! ### Matrix Commutator -/

/-- The matrix commutator `[A, B] = A * B - B * A` on `n × n` complex matrices. -/
def commutator (A B : Matrix n n ℂ) : Matrix n n ℂ :=
  A * B - B * A

/-- Unfolding lemma for `commutator`. -/
theorem commutator_def (A B : Matrix n n ℂ) :
    commutator A B = A * B - B * A :=
  rfl

/-- Entrywise evaluation of `commutator`. -/
@[simp]
theorem commutator_apply (A B : Matrix n n ℂ) (i j : n) :
    commutator A B i j = (A * B) i j - (B * A) i j :=
  rfl

/-- The commutator of a matrix with itself vanishes. -/
@[simp]
theorem commutator_self (A : Matrix n n ℂ) :
    commutator A A = 0 :=
  sub_self (A * A)

/-- Antisymmetry of the matrix commutator. -/
theorem commutator_antisymm (A B : Matrix n n ℂ) :
    commutator A B = -commutator B A :=
  (neg_sub (B * A) (A * B)).symm

/-- Every matrix commutator has zero trace. -/
@[simp]
theorem trace_commutator (A B : Matrix n n ℂ) :
    (commutator A B).trace = 0 := by
  rw [commutator_def, Matrix.trace_sub, Matrix.trace_mul_comm A B, sub_self]

/-- The commutator of two Hermitian matrices is anti-Hermitian. -/
theorem conjTranspose_commutator_of_isHermitian {A B : Matrix n n ℂ}
    (hA : A.IsHermitian) (hB : B.IsHermitian) :
    (commutator A B)ᴴ = -commutator A B := by
  rw [commutator_def, Matrix.conjTranspose_sub, Matrix.conjTranspose_mul,
    Matrix.conjTranspose_mul, hA.eq, hB.eq, neg_sub]

/-! ### Continuous-Time TDHF and Liouville-von Neumann Equations -/

/-- A trajectory `P : ℝ → Matrix n n ℂ` solves the continuous-time TDHF equation on `[0, T]` with
density-dependent Hamiltonian `H` if `dP/dt = -i [H(P(t), t), P(t)]` at every `t ∈ [0, T]`. -/
def IsContinuousTDHFSolution (H : Matrix n n ℂ → ℝ → Matrix n n ℂ)
    (P : ℝ → Matrix n n ℂ) (T : ℝ) : Prop :=
  ∀ t ∈ Set.Icc (0 : ℝ) T,
    HasDerivAt P (-Complex.I • commutator (H (P t) t) (P t)) t

/-- Unfolding lemma for `IsContinuousTDHFSolution`. -/
theorem isContinuousTDHFSolution_def (H : Matrix n n ℂ → ℝ → Matrix n n ℂ)
    (P : ℝ → Matrix n n ℂ) (T : ℝ) :
    IsContinuousTDHFSolution H P T ↔
      ∀ t ∈ Set.Icc (0 : ℝ) T,
        HasDerivAt P (-Complex.I • commutator (H (P t) t) (P t)) t :=
  Iff.rfl

/-- Equivalence between `IsContinuousTDHFSolution` and `i (dP/dt) = [H(P(t), t), P(t)]`. -/
theorem isContinuousTDHFSolution_iff (H : Matrix n n ℂ → ℝ → Matrix n n ℂ)
    (P : ℝ → Matrix n n ℂ) (T : ℝ) :
    IsContinuousTDHFSolution H P T ↔
      ∀ t ∈ Set.Icc (0 : ℝ) T,
        ∃ P', HasDerivAt P P' t ∧ Complex.I • P' = commutator (H (P t) t) (P t) := by
  constructor
  · intro h t ht
    refine ⟨-Complex.I • commutator (H (P t) t) (P t), h t ht, ?_⟩
    rw [smul_smul]
    simp
  · intro h t ht
    obtain ⟨P', hderiv, heq⟩ := h t ht
    have hP' : P' = -Complex.I • commutator (H (P t) t) (P t) := by
      calc P' = (1 : ℂ) • P' := (one_smul ℂ P').symm
        _ = (-Complex.I * Complex.I) • P' := by simp
        _ = -Complex.I • (Complex.I • P') := mul_smul (-Complex.I) Complex.I P'
        _ = -Complex.I • commutator (H (P t) t) (P t) := by rw [heq]
    rwa [← hP']

/-- A trajectory `P : ℝ → Matrix n n ℂ` solves the linear Liouville-von Neumann (LvN) equation on
`[0, T]` with time-dependent Hamiltonian `H` if `dP/dt = -i [H(t), P(t)]` on `[0, T]`. -/
def IsContinuousLvNSolution (H : ℝ → Matrix n n ℂ)
    (P : ℝ → Matrix n n ℂ) (T : ℝ) : Prop :=
  IsContinuousTDHFSolution (fun _ t ↦ H t) P T

/-- Unfolding lemma for `IsContinuousLvNSolution`. -/
theorem isContinuousLvNSolution_def (H : ℝ → Matrix n n ℂ)
    (P : ℝ → Matrix n n ℂ) (T : ℝ) :
    IsContinuousLvNSolution H P T ↔ IsContinuousTDHFSolution (fun _ t ↦ H t) P T :=
  Iff.rfl

/-- Equivalence between `IsContinuousLvNSolution` and `i (dP/dt) = [H(t), P(t)]`. -/
theorem isContinuousLvNSolution_iff (H : ℝ → Matrix n n ℂ)
    (P : ℝ → Matrix n n ℂ) (T : ℝ) :
    IsContinuousLvNSolution H P T ↔
      ∀ t ∈ Set.Icc (0 : ℝ) T,
        ∃ P', HasDerivAt P P' t ∧ Complex.I • P' = commutator (H t) (P t) :=
  isContinuousTDHFSolution_iff (fun _ t ↦ H t) P T

/-! ### Conservation Laws Along Continuous-Time TDHF Trajectories -/

private def traceCLM (m : Type*) [Fintype m] : Matrix m m ℂ →L[ℝ] ℂ :=
  LinearMap.mkContinuous
    { toFun := Matrix.trace
      map_add' := Matrix.trace_add
      map_smul' := fun r A ↦ by simp }
    (Fintype.card m)
    fun A ↦ by
      dsimp [Matrix.trace]
      refine (norm_sum_le _ _).trans ?_
      have hdiag : ∀ i ∈ (Finset.univ : Finset m), ‖A.diag i‖ ≤ ‖A‖ :=
        fun i _ ↦ Matrix.norm_apply_le_frobenius_norm A i i
      simpa using Finset.sum_le_sum hdiag

@[simp]
private lemma traceCLM_apply (m : Type*) [Fintype m] (A : Matrix m m ℂ) :
    traceCLM m A = A.trace :=
  rfl

private lemma frobenius_norm_sq_eq_re_trace (M : Matrix n n ℂ) :
    ‖M‖ ^ 2 = (Mᴴ * M).trace.re := by
  have h : ((‖M‖ ^ 2 : ℝ) : ℂ) = (Mᴴ * M).trace := by
    rw [← Matrix.frobenius_inner_eq_trace_conjTranspose_mul, inner_self_eq_norm_sq_to_K]
    push_cast
    rfl
  rw [← h, Complex.ofReal_re]

private lemma eq_at_zero_of_hasDerivAt_zero {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {f : ℝ → E} {T : ℝ} (hT : 0 ≤ T) (hf : ∀ t ∈ Set.Icc (0 : ℝ) T, HasDerivAt f 0 t)
    {t : ℝ} (ht : t ∈ Set.Icc (0 : ℝ) T) : f t = f 0 := by
  have hle : ‖f t - f 0‖ ≤ (0 : ℝ) * ‖t - 0‖ :=
    (convex_Icc (0 : ℝ) T).norm_image_sub_le_of_norm_hasDerivWithin_le
      (fun s hs ↦ (hf s hs).hasDerivWithinAt) (fun _ _ ↦ by simp) ⟨le_rfl, hT⟩ ht
  exact sub_eq_zero.mp (by simpa using hle)

private lemma eq_zero_of_hasDerivAt_neg_I_smul_commutator
    {A Q : ℝ → Matrix n n ℂ} {T : ℝ} (hT : 0 ≤ T)
    (hA : ∀ t ∈ Set.Icc (0 : ℝ) T, (A t).IsHermitian)
    (hQ : ∀ t ∈ Set.Icc (0 : ℝ) T, HasDerivAt Q (-Complex.I • commutator (A t) (Q t)) t)
    (hQ0 : Q 0 = 0) :
    ∀ t ∈ Set.Icc (0 : ℝ) T, Q t = 0 := by
  classical
  have hderiv : ∀ t ∈ Set.Icc (0 : ℝ) T, HasDerivAt (fun s ↦ ‖Q s‖ ^ 2) 0 t := by
    intro t ht
    set Q' := -Complex.I • commutator (A t) (Q t)
    have hmul : HasDerivAt (fun s ↦ (Q s)ᴴ * Q s) (Q'ᴴ * Q t + (Q t)ᴴ * Q') t :=
      (hQ t ht).star.mul (hQ t ht)
    have htr : HasDerivAt (fun s ↦ ((Q s)ᴴ * Q s).trace.re)
        (Q'ᴴ * Q t + (Q t)ᴴ * Q').trace.re t :=
      (Complex.reCLM.comp (traceCLM n)).hasFDerivAt.comp_hasDerivAt t hmul
    have hzero : (Q'ᴴ * Q t + (Q t)ᴴ * Q').trace.re = 0 := by
      have hconj : (Q'ᴴ * Q t).trace.re = ((Q t)ᴴ * Q').trace.re := by
        have h1 : (Q'ᴴ * Q t).trace = star ((Q t)ᴴ * Q').trace := by
          rw [← Matrix.trace_conjTranspose, Matrix.conjTranspose_mul,
            Matrix.conjTranspose_conjTranspose]
        simpa using congrArg Complex.re h1
      have hAt : (A t)ᴴ = A t := (hA t ht).eq
      have hz1 : star ((Q t)ᴴ * A t * Q t).trace = ((Q t)ᴴ * A t * Q t).trace := by
        rw [← Matrix.trace_conjTranspose, Matrix.conjTranspose_mul, Matrix.conjTranspose_mul,
          Matrix.conjTranspose_conjTranspose, hAt, Matrix.mul_assoc]
      have hz2 : star ((Q t)ᴴ * Q t * A t).trace = ((Q t)ᴴ * Q t * A t).trace := by
        rw [← Matrix.trace_conjTranspose, Matrix.conjTranspose_mul, Matrix.conjTranspose_mul,
          Matrix.conjTranspose_conjTranspose, hAt, Matrix.trace_mul_comm, Matrix.mul_assoc]
      have him1 : ((Q t)ᴴ * A t * Q t).trace.im = 0 := by
        have him := (Complex.ext_iff.mp hz1).2
        simp only [Complex.star_def, Complex.conj_im] at him
        linarith
      have him2 : ((Q t)ᴴ * Q t * A t).trace.im = 0 := by
        have him := (Complex.ext_iff.mp hz2).2
        simp only [Complex.star_def, Complex.conj_im] at him
        linarith
      have hterm : ((Q t)ᴴ * Q').trace.re = 0 := by
        have hexp : (Q t)ᴴ * Q' =
            -Complex.I • ((Q t)ᴴ * A t * Q t - (Q t)ᴴ * Q t * A t) := by
          simp only [Q', commutator_def, mul_smul_comm, mul_sub, Matrix.mul_assoc]
        rw [hexp, Matrix.trace_smul, Matrix.trace_sub, smul_eq_mul]
        simp [him1, him2]
      rw [Matrix.trace_add, Complex.add_re, hconj, hterm, add_zero]
    rw [hzero] at htr
    simpa only [frobenius_norm_sq_eq_re_trace] using htr
  intro t ht
  have hsq : ‖Q t‖ ^ 2 = ‖Q 0‖ ^ 2 := eq_at_zero_of_hasDerivAt_zero hT hderiv ht
  simpa [hQ0] using hsq

/-- Trace is conserved along any continuous-time TDHF trajectory. -/
theorem continuousTDHF_trace_eq {H : Matrix n n ℂ → ℝ → Matrix n n ℂ}
    {P : ℝ → Matrix n n ℂ} {T : ℝ} (hT : 0 ≤ T)
    (hsol : IsContinuousTDHFSolution H P T) :
    ∀ t ∈ Set.Icc (0 : ℝ) T, (P t).trace = (P 0).trace := by
  have hderiv : ∀ t ∈ Set.Icc (0 : ℝ) T, HasDerivAt (fun s ↦ (P s).trace) 0 t := by
    intro t ht
    have htr := (traceCLM n).hasFDerivAt.comp_hasDerivAt t (hsol t ht)
    have h0 : (traceCLM n) (-Complex.I • commutator (H (P t) t) (P t)) = 0 := by
      rw [traceCLM_apply, Matrix.trace_smul, trace_commutator, smul_zero]
    exact htr.congr_deriv h0
  exact fun t ht ↦ eq_at_zero_of_hasDerivAt_zero hT hderiv ht

/-- Hermiticity is conserved along any continuous-time TDHF trajectory with Hermitian
Hamiltonian. -/
theorem continuousTDHF_isHermitian {H : Matrix n n ℂ → ℝ → Matrix n n ℂ}
    {P : ℝ → Matrix n n ℂ} {T : ℝ} (hT : 0 ≤ T)
    (hsol : IsContinuousTDHFSolution H P T)
    (hH : ∀ t ∈ Set.Icc (0 : ℝ) T, (H (P t) t).IsHermitian)
    (hP0 : (P 0).IsHermitian) :
    ∀ t ∈ Set.Icc (0 : ℝ) T, (P t).IsHermitian := by
  let Q : ℝ → Matrix n n ℂ := fun t ↦ P t - (P t)ᴴ
  have hQ : ∀ t ∈ Set.Icc (0 : ℝ) T,
      HasDerivAt Q (-Complex.I • commutator (H (P t) t) (Q t)) t := by
    intro t ht
    have hsub := (hsol t ht).sub (hsol t ht).star
    have hAt : (H (P t) t)ᴴ = H (P t) t := (hH t ht).eq
    have heq : -Complex.I • commutator (H (P t) t) (P t) -
        star (-Complex.I • commutator (H (P t) t) (P t)) =
        -Complex.I • commutator (H (P t) t) (Q t) := by
      simp only [Q, commutator_def, star_smul, star_sub, star_mul,
        Matrix.star_eq_conjTranspose, hAt, star_neg, Complex.star_def,
        Complex.conj_I, neg_neg]
      simp only [smul_sub, mul_sub, sub_mul, neg_smul]
      abel
    rwa [heq] at hsub
  have hQ0 : Q 0 = 0 := sub_eq_zero.mpr hP0.eq.symm
  have hzero := eq_zero_of_hasDerivAt_neg_I_smul_commutator hT hH hQ hQ0
  intro t ht
  exact (sub_eq_zero.mp (hzero t ht)).symm

/-- Idempotency is conserved along any continuous-time TDHF trajectory with Hermitian
Hamiltonian. -/
theorem continuousTDHF_idempotent {H : Matrix n n ℂ → ℝ → Matrix n n ℂ}
    {P : ℝ → Matrix n n ℂ} {T : ℝ} (hT : 0 ≤ T)
    (hsol : IsContinuousTDHFSolution H P T)
    (hH : ∀ t ∈ Set.Icc (0 : ℝ) T, (H (P t) t).IsHermitian)
    (hP0 : P 0 * P 0 = P 0) :
    ∀ t ∈ Set.Icc (0 : ℝ) T, P t * P t = P t := by
  classical
  let R : ℝ → Matrix n n ℂ := fun t ↦ P t * P t - P t
  have hR : ∀ t ∈ Set.Icc (0 : ℝ) T,
      HasDerivAt R (-Complex.I • commutator (H (P t) t) (R t)) t := by
    intro t ht
    set P' := -Complex.I • commutator (H (P t) t) (P t)
    have hsub := ((hsol t ht).mul (hsol t ht)).sub (hsol t ht)
    have heq : P' * P t + P t * P' - P' =
        -Complex.I • commutator (H (P t) t) (R t) := by
      simp only [P', R, commutator_def, smul_mul_assoc, mul_smul_comm,
        ← smul_add, ← smul_sub]
      congr 1
      noncomm_ring
    rwa [heq] at hsub
  have hR0 : R 0 = 0 := sub_eq_zero.mpr hP0
  have hzero := eq_zero_of_hasDerivAt_neg_I_smul_commutator hT hH hR hR0
  intro t ht
  exact sub_eq_zero.mp (hzero t ht)

/-! ### Quantum State Fidelity and Sharp Bounds -/

/-- The quantum state fidelity `F(P, PT) = Re(trace(P * PT * P))` between two density matrices. -/
def fidelity (P PT : Matrix n n ℂ) : ℝ :=
  (P * PT * P).trace.re

/-- Unfolding lemma for `fidelity`. -/
theorem fidelity_def (P PT : Matrix n n ℂ) :
    fidelity P PT = (P * PT * P).trace.re :=
  rfl

/-- For Hermitian matrices `P` and `PT`, `trace(P * PT * P)` is real and equals `fidelity P PT`. -/
theorem trace_mul_mul_eq_fidelity {P PT : Matrix n n ℂ}
    (hP : P.IsHermitian) (hPT : PT.IsHermitian) :
    (P * PT * P).trace = (fidelity P PT : ℂ) := by
  have hconj : star (P * PT * P).trace = (P * PT * P).trace := by
    rw [← Matrix.trace_conjTranspose, Matrix.conjTranspose_mul, Matrix.conjTranspose_mul,
      hP.eq, hPT.eq, Matrix.mul_assoc]
  have him : (P * PT * P).trace.im = 0 := by
    have h := (Complex.ext_iff.mp hconj).2
    simp only [Complex.star_def, Complex.conj_im] at h
    linarith
  exact Complex.ext rfl him

/-- Quantum state fidelity `fidelity P PT` is nonnegative when `P` and `PT` are Hermitian and
`PT` is idempotent. -/
theorem fidelity_nonneg {P PT : Matrix n n ℂ}
    (hP : P.IsHermitian) (hPT : PT.IsHermitian) (hPT_idem : PT * PT = PT) :
    0 ≤ fidelity P PT := by
  open scoped ComplexOrder in
  have hpsd : (0 : ℂ) ≤ ((PT * P)ᴴ * (PT * P)).trace :=
    (Matrix.posSemidef_conjTranspose_mul_self (PT * P)).trace_nonneg
  have hre : 0 ≤ ((PT * P)ᴴ * (PT * P)).trace.re := (Complex.nonneg_iff.mp hpsd).1
  have hmul : (PT * P)ᴴ * (PT * P) = P * PT * P := by
    rw [Matrix.conjTranspose_mul, hP.eq, hPT.eq, Matrix.mul_assoc,
      ← Matrix.mul_assoc PT PT P, hPT_idem, ← Matrix.mul_assoc]
  rwa [hmul, ← fidelity_def] at hre

/-- Quantum state fidelity `fidelity P PT` is bounded above by `Re(trace(P))` when `P` and `PT`
are Hermitian and idempotent. -/
theorem fidelity_le_trace {P PT : Matrix n n ℂ}
    (hP : P.IsHermitian) (hP_idem : P * P = P)
    (hPT : PT.IsHermitian) (hPT_idem : PT * PT = PT) :
    fidelity P PT ≤ P.trace.re := by
  classical
  open scoped ComplexOrder in
  have hpsd : (0 : ℂ) ≤ (((1 - PT) * P)ᴴ * ((1 - PT) * P)).trace :=
    (Matrix.posSemidef_conjTranspose_mul_self ((1 - PT) * P)).trace_nonneg
  have hre : 0 ≤ (((1 - PT) * P)ᴴ * ((1 - PT) * P)).trace.re := (Complex.nonneg_iff.mp hpsd).1
  have hidem : (1 - PT) * (1 - PT) = 1 - PT := by
    simp only [mul_sub, sub_mul, one_mul, mul_one, hPT_idem, sub_self, sub_zero]
  have hmul : ((1 - PT) * P)ᴴ * ((1 - PT) * P) = P - P * PT * P := by
    rw [Matrix.conjTranspose_mul, Matrix.conjTranspose_sub, Matrix.conjTranspose_one,
      hP.eq, hPT.eq, Matrix.mul_assoc, ← Matrix.mul_assoc (1 - PT) (1 - PT) P, hidem,
      ← Matrix.mul_assoc, mul_sub, mul_one, sub_mul, hP_idem]
  rw [hmul, Matrix.trace_sub, Complex.sub_re, ← fidelity_def, sub_nonneg] at hre
  exact hre

/-- Sharp two-sided bounds `0 ≤ fidelity P PT ≤ Ne / 2` for an `Ne`-electron Hermitian idempotent
density matrix `P` and Hermitian idempotent target `PT`. -/
theorem fidelity_bounds {P PT : Matrix n n ℂ} (Ne : ℕ)
    (hP : P.IsHermitian) (hP_idem : P * P = P) (hP_tr : P.trace.re = (Ne : ℝ) / 2)
    (hPT : PT.IsHermitian) (hPT_idem : PT * PT = PT) :
    0 ≤ fidelity P PT ∧ fidelity P PT ≤ (Ne : ℝ) / 2 :=
  ⟨fidelity_nonneg hP hPT hPT_idem,
    hP_tr ▸ fidelity_le_trace hP hP_idem hPT hPT_idem⟩

/-- The fidelity of a Hermitian idempotent matrix `PT` with itself equals `Re(trace(PT))`. -/
theorem fidelity_self_eq {PT : Matrix n n ℂ}
    (hPT : PT.IsHermitian) (hPT_idem : PT * PT = PT) :
    fidelity PT PT = PT.trace.re := by
  have h1 : PTᴴ * PT * PT = PT := by rw [hPT.eq, hPT_idem, hPT_idem]
  rw [fidelity_def]
  calc (PT * PT * PT).trace.re
      = (PTᴴ * PT * PT).trace.re := by rw [hPT.eq]
    _ = PT.trace.re := by rw [h1]

/-- When `P` is idempotent, `fidelity P PT = Re(trace(P * PT))`. -/
theorem fidelity_eq_re_trace_mul {P PT : Matrix n n ℂ} (hP_idem : P * P = P) :
    fidelity P PT = (P * PT).trace.re := by
  rw [fidelity_def, Matrix.trace_mul_cycle, hP_idem]

/-- Fidelity is symmetric on Hermitian idempotent matrices. -/
theorem fidelity_symm {P PT : Matrix n n ℂ}
    (hP : P.IsHermitian) (hP_idem : P * P = P)
    (hPT : PT.IsHermitian) (hPT_idem : PT * PT = PT) :
    fidelity P PT = fidelity PT P := by
  rw [fidelity_eq_re_trace_mul hP_idem, fidelity_eq_re_trace_mul hPT_idem]
  have hconj : (P * PT).trace = star (PT * P).trace := by
    rw [← Matrix.trace_conjTranspose, Matrix.conjTranspose_mul, hP.eq, hPT.eq]
  simpa using congrArg Complex.re hconj

/-- Squared Frobenius distance between two Hermitian idempotent density matrices in terms of
their traces and fidelity. -/
theorem frobenius_norm_sq_sub_eq_of_idempotent {P PT : Matrix n n ℂ}
    (hP : P.IsHermitian) (hP_idem : P * P = P)
    (hPT : PT.IsHermitian) (hPT_idem : PT * PT = PT) :
    ‖P - PT‖ ^ 2 = P.trace.re + PT.trace.re - 2 * fidelity P PT := by
  rw [frobenius_norm_sq_eq_re_trace]
  have hmul : (P - PT)ᴴ * (P - PT) = P - P * PT - PT * P + PT := by
    rw [Matrix.conjTranspose_sub, hP.eq, hPT.eq, sub_mul, mul_sub, mul_sub,
      hP_idem, hPT_idem]
    abel
  rw [hmul, Matrix.trace_add, Matrix.trace_sub, Matrix.trace_sub,
    Complex.add_re, Complex.sub_re, Complex.sub_re,
    ← fidelity_eq_re_trace_mul hP_idem, Matrix.trace_mul_comm PT P,
    ← fidelity_eq_re_trace_mul hP_idem]
  ring

/-- Equality characterization for quantum state fidelity between Hermitian idempotent density
matrices of equal trace: `fidelity P PT = Re(trace(PT))` if and only if `P = PT`. -/
theorem fidelity_eq_iff_eq {P PT : Matrix n n ℂ}
    (hP : P.IsHermitian) (hP_idem : P * P = P)
    (hPT : PT.IsHermitian) (hPT_idem : PT * PT = PT)
    (htr : P.trace.re = PT.trace.re) :
    fidelity P PT = PT.trace.re ↔ P = PT := by
  have hnorm : ‖P - PT‖ ^ 2 = 2 * (PT.trace.re - fidelity P PT) := by
    rw [frobenius_norm_sq_sub_eq_of_idempotent hP hP_idem hPT hPT_idem, htr]
    ring
  have hiff : ‖P - PT‖ ^ 2 = 0 ↔ P = PT := by
    rw [sq_eq_zero_iff, norm_eq_zero, sub_eq_zero]
  rw [← hiff, hnorm]
  constructor <;> intro h <;> linarith

/-- Fidelity bounds along any continuous-time TDHF trajectory starting from an `Ne`-electron
Hermitian idempotent density matrix `P 0` with Hermitian Hamiltonian `H`. -/
theorem continuousTDHF_fidelity_bounds
    {H : Matrix n n ℂ → ℝ → Matrix n n ℂ} {P : ℝ → Matrix n n ℂ}
    {PT : Matrix n n ℂ} {T : ℝ} (Ne : ℕ)
    (hT : 0 ≤ T) (hsol : IsContinuousTDHFSolution H P T)
    (hH : ∀ t ∈ Set.Icc (0 : ℝ) T, (H (P t) t).IsHermitian)
    (hP0_herm : (P 0).IsHermitian) (hP0_idem : P 0 * P 0 = P 0)
    (hP0_tr : (P 0).trace.re = (Ne : ℝ) / 2)
    (hPT_herm : PT.IsHermitian) (hPT_idem : PT * PT = PT) :
    0 ≤ fidelity (P T) PT ∧ fidelity (P T) PT ≤ (Ne : ℝ) / 2 := by
  have hT_mem : T ∈ Set.Icc (0 : ℝ) T := ⟨hT, le_rfl⟩
  have hPT_herm' : (P T).IsHermitian :=
    continuousTDHF_isHermitian hT hsol hH hP0_herm T hT_mem
  have hPT_idem' : P T * P T = P T :=
    continuousTDHF_idempotent hT hsol hH hP0_idem T hT_mem
  have hPT_tr' : (P T).trace.re = (Ne : ℝ) / 2 := by
    rw [continuousTDHF_trace_eq hT hsol T hT_mem, hP0_tr]
  exact fidelity_bounds Ne hPT_herm' hPT_idem' hPT_tr' hPT_herm hPT_idem

/-! ### Continuous-Time Optimal Control Objective -/

/-- The continuous-time TDHF optimal control objective functional combining running control
effort and squared terminal fidelity penalty. -/
def continuousObjective (Vext : Matrix n n ℂ → Matrix n n ℂ)
    (P : ℝ → Matrix n n ℂ) (PT : Matrix n n ℂ) (T ρ : ℝ) : ℝ :=
  (1 / 2 : ℝ) * (∫ t in (0 : ℝ)..T, ‖Vext (P t)‖ ^ 2) -
    (ρ / 2) * (fidelity (P T) PT) ^ 2

/-- Unfolding lemma for `continuousObjective`. -/
theorem continuousObjective_def (Vext : Matrix n n ℂ → Matrix n n ℂ)
    (P : ℝ → Matrix n n ℂ) (PT : Matrix n n ℂ) (T ρ : ℝ) :
    continuousObjective Vext P PT T ρ =
      (1 / 2 : ℝ) * (∫ t in (0 : ℝ)..T, ‖Vext (P t)‖ ^ 2) -
        (ρ / 2) * (fidelity (P T) PT) ^ 2 :=
  rfl

/-- Lower bound on the continuous-time optimal control objective for Hermitian idempotent
terminal and target density matrices and integrable squared control norm on `[0, T]`. -/
theorem continuousObjective_ge_neg_bound
    {Vext : Matrix n n ℂ → Matrix n n ℂ} {P : ℝ → Matrix n n ℂ}
    {PT : Matrix n n ℂ} {T ρ : ℝ} (Ne : ℕ)
    (hT : 0 ≤ T) (hρ : 0 ≤ ρ)
    (hint : IntervalIntegrable (fun t ↦ ‖Vext (P t)‖ ^ 2) MeasureTheory.volume 0 T)
    (hP_herm : (P T).IsHermitian) (hP_idem : P T * P T = P T)
    (hP_tr : (P T).trace.re = (Ne : ℝ) / 2)
    (hPT_herm : PT.IsHermitian) (hPT_idem : PT * PT = PT) :
    -(ρ / 2) * ((Ne : ℝ) / 2) ^ 2 ≤ continuousObjective Vext P PT T ρ := by
  rw [continuousObjective_def]
  have hrhs : 0 ≤ (1 / 2 : ℝ) * (∫ t in (0 : ℝ)..T, ‖Vext (P t)‖ ^ 2) := by
    have h0 : (0 : ℝ) ≤ ∫ t in (0 : ℝ)..T, ‖Vext (P t)‖ ^ 2 := by
      simpa using intervalIntegral.integral_mono hT (IntervalIntegrable.zero) hint fun t ↦
        sq_nonneg ‖Vext (P t)‖
    exact mul_nonneg (by positivity) h0
  obtain ⟨hf_nonneg, hf_le⟩ :=
    fidelity_bounds Ne hP_herm hP_idem hP_tr hPT_herm hPT_idem
  have hsq : (fidelity (P T) PT) ^ 2 ≤ ((Ne : ℝ) / 2) ^ 2 := by
    gcongr
  have hpen : (ρ / 2) * (fidelity (P T) PT) ^ 2 ≤ (ρ / 2) * ((Ne : ℝ) / 2) ^ 2 :=
    mul_le_mul_of_nonneg_left hsq (by positivity)
  linarith

end Papers.arxiv_2412_03672
