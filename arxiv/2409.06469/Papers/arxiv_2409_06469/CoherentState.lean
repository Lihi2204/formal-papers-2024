module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Robert Salzmann, "Quantitative Quantum Zeno
   and Strong Damping Limits in Strong Topology", arXiv:2409.06469 (v1),
   https://arxiv.org/abs/2409.06469v1. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Analysis.OperatorIdeal.LindbladSemigroup.CompletelyPositive
public import Papers.arxiv_2409_06469.Defs

import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.InnerProductSpace.l2Space
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import TauCeti.Analysis.OperatorIdeal.ApproximationNumber.Schmidt
import TauCeti.MeasureTheory.Integral.PolarCoord

/-!
# Bosonic Number Operator, Coherent States, and Pure-State Trace Distance

This module formalizes the bosonic number operator, average particle number, coherent vectors and
density states, the vacuum state projection, exact pure-state trace distance, and overcompleteness
density of coherent states studied in Robert Salzmann,
*Quantitative Quantum Zeno and Strong Damping Limits in Strong Topology* (`arXiv:2409.06469v1`),
stated on canonical `Mathlib`, `TauCeti`, and `PaperLib` carriers.

## Main declarations

- `Papers.arxiv_2409_06469.numberOperatorDomain`, `Papers.arxiv_2409_06469.numberOperator`,
  `Papers.arxiv_2409_06469.particleNumber`, `Papers.arxiv_2409_06469.particleNumberPlusOne`:
  the densely defined bosonic number operator `N` and extended-real average particle numbers
  `Tr(N ρ)` and `Tr((N + 1) ρ)`.
- `Papers.arxiv_2409_06469.coherentVec`, `Papers.arxiv_2409_06469.inner_coherentVec`,
  `Papers.arxiv_2409_06469.coherentState`, `Papers.arxiv_2409_06469.vacuumState`,
  `Papers.arxiv_2409_06469.vacuumProj`: coherent vectors `|α⟩`, exact coherent overlaps,
  coherent density states `|α⟩⟨α|`, and the vacuum projection `P(x) = Tr(x) |0⟩⟨0|`.
- `Papers.arxiv_2409_06469.norm_traceClassRankOne_self_sub_self`,
  `Papers.arxiv_2409_06469.dense_span_range_coherentVec`,
  `Papers.arxiv_2409_06469.dense_span_traceClassRankOne_basis`,
  `Papers.arxiv_2409_06469.ext_of_coherentState`,
  `Papers.arxiv_2409_06469.integrable_inner_coherentVec_mul_inner`,
  `Papers.arxiv_2409_06469.integral_inner_coherentVec_mul_inner`,
  `Papers.arxiv_2409_06469.tendsto_integral_closedBall_coherentState_apply`: exact trace
  distance between pure states, uniqueness of bounded superoperators determined on coherent states,
  and coherent-state resolution of the identity in weak and strong forms.

## Source correspondence

- `Preliminaries.tex`:
  `norm_traceClassRankOne_self_sub_self` (`\eqref{eq:PureTraceDistance}`).
- `General_Bino_Formel_and_Application.tex`:
  `numberOperatorDomain`, `numberOperator`, `particleNumber` (`\eqref{eq:AverageParticleNumber}`),
  `particleNumberPlusOne`, `coherentVec`, `inner_coherentVec` (`\eqref{eq:CoherentOverlap}`),
  `coherentState`, `vacuumState`, `vacuumProj`, `dense_span_range_coherentVec`,
  `ext_of_coherentState`, `integrable_inner_coherentVec_mul_inner`,
  `integral_inner_coherentVec_mul_inner`, and
  `tendsto_integral_closedBall_coherentState_apply` (`\eqref{eq:CoherenIdent}`).

## Formalization Notes

1. **`General_Bino_Formel_and_Application.tex:481` (`\eqref{eq:CoherentOverlap}`)**: The source
   prints `\langle\alpha|\beta\rangle = e^{-( |\alpha|^2 + |\beta|^2 - 2\alpha^*\beta )}`,
   omitting the factor `1/2` in the exponent. The exact overlap is
   `exp(-((‖α‖^2 + ‖β‖^2 - 2 * star α * β) / 2))` (`inner_coherentVec`);
   `coherentVec_overlap_errata_counterexample` exhibits the failure at `α = 1, β = 0` on
   `ℓ²(ℕ, ℂ)`.
2. **`Zeno_Intro_Mainresults.tex:96`**: The introductory definition of the
   coherent state prints `|α⟩ = e^{-|α|^2/2} ∑_{m=0}^∞ (α^m / m!) |m⟩`, omitting the square root
   in `√(m!)`. Without the square root the state is unnormalized (`‖ψ‖ < 1` at `α = 1` on
   `ℓ²(ℕ, ℂ)`, proved in `unnormalized_coherent_series_norm_ne_one`).
-/

public section
noncomputable section

open ContinuousLinearMap Filter InnerProductSpace Set Topology PaperLib.OperatorIdeal
open scoped ENNReal InnerProductSpace NNReal TensorProduct Topology lp

namespace Papers.arxiv_2409_06469

universe u

/-! ### Section 1: Number operator and average particle number -/

section NumberOperator

variable {H : Type u} [NormedAddCommGroup H] [InnerProductSpace ℂ H]

private lemma memℓp_two_iff_summable_norm_sq (f : ℕ → ℂ) :
    Memℓp f 2 ↔ Summable fun n : ℕ ↦ ‖f n‖ ^ 2 := by
  rw [memℓp_gen_iff (by norm_num : 0 < (2 : ℝ≥0∞).toReal)]; simp

/-- The maximal domain `D(N) = {ψ ∈ H | ∑_{n=0}^∞ n^2 |⟪b n, ψ⟫|^2 < ∞}` of the bosonic number
operator associated with an orthonormal basis `b : HilbertBasis ℕ ℂ H`. -/
def numberOperatorDomain (b : HilbertBasis ℕ ℂ H) : Submodule ℂ H where
  carrier := {ψ : H | Summable fun n : ℕ ↦ (n : ℝ) ^ 2 * ‖⟪b n, ψ⟫_ℂ‖ ^ 2}
  zero_mem' := by simp
  add_mem' {ψ φ} hψ hφ := by
    refine ((hψ.add hφ).mul_left 2).of_nonneg_of_le (fun _ ↦ by positivity) fun n ↦ ?_
    have htri : ‖⟪b n, ψ + φ⟫_ℂ‖ ^ 2 ≤ 2 * (‖⟪b n, ψ⟫_ℂ‖ ^ 2 + ‖⟪b n, φ⟫_ℂ‖ ^ 2) := by
      rw [inner_add_right]
      exact (pow_le_pow_left₀ (norm_nonneg _) (norm_add_le _ _) 2).trans
        (by nlinarith [sq_nonneg (‖⟪b n, ψ⟫_ℂ‖ - ‖⟪b n, φ⟫_ℂ‖)])
    exact (mul_le_mul_of_nonneg_left htri (sq_nonneg _)).trans_eq (by ring)
  smul_mem' c {ψ} hψ := (hψ.mul_left (‖c‖ ^ 2)).congr fun n ↦ by
    rw [inner_smul_right, norm_mul, mul_pow]; ring

theorem numberOperatorDomain_def (b : HilbertBasis ℕ ℂ H) :
    (numberOperatorDomain b : Set H) =
      {ψ : H | Summable fun n : ℕ ↦ (n : ℝ) ^ 2 * ‖⟪b n, ψ⟫_ℂ‖ ^ 2} := by rfl

@[simp, grind =]
theorem mem_numberOperatorDomain_iff {b : HilbertBasis ℕ ℂ H} {ψ : H} :
    ψ ∈ numberOperatorDomain b ↔ Summable fun n : ℕ ↦ (n : ℝ) ^ 2 * ‖⟪b n, ψ⟫_ℂ‖ ^ 2 := by rfl

private lemma memℓp_numberOperator_coeff (b : HilbertBasis ℕ ℂ H) (ψ : numberOperatorDomain b) :
    Memℓp (fun n : ℕ ↦ (n : ℂ) * b.repr ψ.1 n) 2 :=
  (memℓp_two_iff_summable_norm_sq _).2 <| ψ.2.congr fun n ↦ by
    rw [norm_mul, Complex.norm_natCast, mul_pow, b.repr_apply_apply]

private def numberOperatorToFun (b : HilbertBasis ℕ ℂ H) : numberOperatorDomain b →ₗ[ℂ] H where
  toFun ψ := b.repr.symm ⟨fun n : ℕ ↦ (n : ℂ) * b.repr ψ.1 n, memℓp_numberOperator_coeff b ψ⟩
  map_add' ψ φ := by
    apply b.repr.injective; ext n
    simp only [map_add, LinearIsometryEquiv.apply_symm_apply, Submodule.coe_add, lp.coeFn_add,
      Pi.add_apply]
    exact mul_add (n : ℂ) (b.repr ψ.1 n) (b.repr φ.1 n)
  map_smul' c ψ := by
    apply b.repr.injective; ext n
    simp only [map_smul, LinearIsometryEquiv.apply_symm_apply, RingHom.id_apply,
      Submodule.coe_smul, lp.coeFn_smul, Pi.smul_apply, smul_eq_mul]
    exact mul_left_comm (n : ℂ) c (b.repr ψ.1 n)

/-- The unbounded bosonic number operator `N : D(N) → H` defined by `N |n⟩ = n |n⟩` on the
orthonormal basis `b : HilbertBasis ℕ ℂ H`. -/
def numberOperator (b : HilbertBasis ℕ ℂ H) : H →ₗ.[ℂ] H where
  domain := numberOperatorDomain b
  toFun := numberOperatorToFun b

theorem numberOperator_domain (b : HilbertBasis ℕ ℂ H) :
    (numberOperator b).domain = numberOperatorDomain b := by rfl

@[simp]
theorem inner_numberOperator (b : HilbertBasis ℕ ℂ H) (ψ : (numberOperator b).domain) (n : ℕ) :
    ⟪b n, numberOperator b ψ⟫_ℂ = (n : ℂ) * ⟪b n, ψ.1⟫_ℂ := by
  rw [← b.repr_apply_apply, ← b.repr_apply_apply]
  change (b.repr (numberOperatorToFun b ψ)) n = (n : ℂ) * (b.repr ψ.1) n; simp [numberOperatorToFun]

/-- Every basis vector `b n` belongs to the domain of `numberOperator b`. -/
theorem basis_mem_numberOperator_domain (b : HilbertBasis ℕ ℂ H) (n : ℕ) :
    b n ∈ (numberOperator b).domain :=
  summable_of_ne_finset_zero (s := {n}) fun k hk ↦ by
    simp [b.orthonormal.2 (Finset.mem_singleton.not.1 hk)]

@[simp]
theorem numberOperator_basis (b : HilbertBasis ℕ ℂ H) (n : ℕ) :
    numberOperator b ⟨b n, basis_mem_numberOperator_domain b n⟩ = (n : ℂ) • b n := by
  apply b.repr.injective; ext k
  rw [b.repr_apply_apply, inner_numberOperator, b.repr_apply_apply, inner_smul_right]
  by_cases hkn : k = n
  · subst hkn; simp
  · simp [b.orthonormal.2 hkn]

/-- The domain of `numberOperator b` is dense in `H`. -/
theorem dense_numberOperator_domain (b : HilbertBasis ℕ ℂ H) :
    Dense ((numberOperator b).domain : Set H) := by
  rw [Submodule.dense_iff_topologicalClosure_eq_top, eq_top_iff, ← b.dense_span]
  exact Submodule.topologicalClosure_mono (Submodule.span_le.2 fun _ ⟨n, hn⟩ ↦
    hn ▸ basis_mem_numberOperator_domain b n)

section TraceClass

variable [CompleteSpace H]

/-- Extended-real average particle number `Tr(N ρ) := ∑_{n=0}^∞ n ⟨n|ρ|n⟩ ∈ [0, ∞]` for a
trace-class operator `ρ` with respect to the number eigenbasis `b`. -/
def particleNumber (b : HilbertBasis ℕ ℂ H) (ρ : TraceClassEnd H) : ℝ≥0∞ :=
  ∑' n : ℕ, (n : ℝ≥0∞) * ENNReal.ofReal (⟪b n, ρ.toContinuousLinearMap (b n)⟫_ℂ).re

theorem particleNumber_def (b : HilbertBasis ℕ ℂ H) (ρ : TraceClassEnd H) :
    particleNumber b ρ =
      ∑' n : ℕ, (n : ℝ≥0∞) * ENNReal.ofReal (⟪b n, ρ.toContinuousLinearMap (b n)⟫_ℂ).re := by rfl

/-- Extended-real shifted particle number `Tr((N + 1) ρ) := ∑_{n=0}^∞ (n + 1) ⟨n|ρ|n⟩ ∈ [0, ∞]`. -/
def particleNumberPlusOne (b : HilbertBasis ℕ ℂ H) (ρ : TraceClassEnd H) : ℝ≥0∞ :=
  ∑' n : ℕ, ((n : ℝ≥0∞) + 1) * ENNReal.ofReal (⟪b n, ρ.toContinuousLinearMap (b n)⟫_ℂ).re

theorem particleNumberPlusOne_def (b : HilbertBasis ℕ ℂ H) (ρ : TraceClassEnd H) :
    particleNumberPlusOne b ρ =
      ∑' n : ℕ, ((n : ℝ≥0∞) + 1) * ENNReal.ofReal (⟪b n, ρ.toContinuousLinearMap (b n)⟫_ℂ).re := by
  rfl

/-- For any positive trace-class operator `ρ`, `∑_{n=0}^∞ ⟨n|ρ|n⟩ = ‖ρ‖₁` in `ℝ≥0∞`. -/
theorem tsum_ofReal_re_inner_eq_ofReal_norm (b : HilbertBasis ℕ ℂ H)
    {ρ : TraceClassEnd H} (hρ : IsTraceClassPositive ρ) :
    (∑' n : ℕ, ENNReal.ofReal (⟪b n, ρ.toContinuousLinearMap (b n)⟫_ℂ).re) =
      ENNReal.ofReal ‖ρ‖ := by
  have hsum_c : HasSum (fun n : ℕ ↦ ⟪b n, ρ.toContinuousLinearMap (b n)⟫_ℂ)
      (TauCeti.traceClassTraceCLM ℂ H ρ) := by
    rw [TauCeti.traceClassTraceCLM_apply,
      ← ρ.toContinuousLinearMap.tsum_inner_apply_eq_operatorTrace_of_mem_traceClass
        ρ.mem_finiteSubmodule b]
    exact (ρ.toContinuousLinearMap.summable_norm_inner_apply_of_mem_traceClass
      ρ.mem_finiteSubmodule b).of_norm.hasSum
  have hsum_re : HasSum (fun n : ℕ ↦ (⟪b n, ρ.toContinuousLinearMap (b n)⟫_ℂ).re) ‖ρ‖ :=
    hρ.norm_eq_re_traceClassTraceCLM ▸ Complex.reCLM.hasSum hsum_c
  have hnonneg (n : ℕ) : 0 ≤ (⟪b n, ρ.toContinuousLinearMap (b n)⟫_ℂ).re := by
    have hp := ((isPositive_iff_complex _).1 (isTraceClassPositive_iff.1 hρ) (b n)).2
    rw [← inner_conj_symm, Complex.conj_re]; exact hp
  rw [← ENNReal.ofReal_tsum_of_nonneg hnonneg hsum_re.summable, hsum_re.tsum_eq]

/-- Identity `Tr((N + 1) ρ) = Tr(N ρ) + ‖ρ‖₁` in `ℝ≥0∞` for positive trace-class operators `ρ`. -/
theorem particleNumberPlusOne_eq_add_norm (b : HilbertBasis ℕ ℂ H)
    {ρ : TraceClassEnd H} (hρ : IsTraceClassPositive ρ) :
    particleNumberPlusOne b ρ = particleNumber b ρ + ENNReal.ofReal ‖ρ‖ := by
  rw [particleNumberPlusOne_def, particleNumber_def, ← tsum_ofReal_re_inner_eq_ofReal_norm b hρ,
    ← Summable.tsum_add CompleteLattice.summable CompleteLattice.summable]
  exact tsum_congr fun n ↦ by rw [add_mul, one_mul]

/-- Alias for `particleNumberPlusOne_eq_add_norm` expressing `‖ρ‖₁` as the positive trace. -/
theorem particleNumberPlusOne_eq_add_trace (b : HilbertBasis ℕ ℂ H)
    {ρ : TraceClassEnd H} (hρ : IsTraceClassPositive ρ) :
    particleNumberPlusOne b ρ = particleNumber b ρ + ENNReal.ofReal ‖ρ‖ :=
  particleNumberPlusOne_eq_add_norm b hρ

end TraceClass

end NumberOperator

/-! ### Section 2: Coherent vectors, coherent states, vacuum projection, and source discrepancies -/

section CoherentStates

variable {H : Type u} [NormedAddCommGroup H] [InnerProductSpace ℂ H]

/-- The `n`-th Fock-basis amplitude `exp(-‖α‖^2 / 2) * (α^n / √(n!))` of a coherent state. -/
def coherentCoeff (α : ℂ) (n : ℕ) : ℂ :=
  (Real.exp (-‖α‖ ^ 2 / 2) : ℂ) * (α ^ n / (Real.sqrt (n.factorial : ℝ) : ℂ))

theorem coherentCoeff_def (α : ℂ) (n : ℕ) :
    coherentCoeff α n =
      (Real.exp (-‖α‖ ^ 2 / 2) : ℂ) * (α ^ n / (Real.sqrt (n.factorial : ℝ) : ℂ)) := by rfl

/-- Square-summability of the Fock-basis amplitudes of a coherent vector. -/
theorem memℓp_coherentCoeff (α : ℂ) : Memℓp (coherentCoeff α) 2 := by
  rw [memℓp_two_iff_summable_norm_sq]
  refine ((Real.summable_pow_div_factorial (‖α‖ ^ 2)).mul_left (Real.exp (-‖α‖ ^ 2))).congr
    fun n ↦ ?_
  simp only [coherentCoeff, norm_mul, Complex.norm_real, Real.norm_of_nonneg (Real.exp_nonneg _),
    norm_div, norm_pow, mul_pow, div_pow, Real.norm_of_nonneg (Real.sqrt_nonneg _),
    Real.sq_sqrt (Nat.cast_nonneg _), ← Real.exp_nat_mul, Nat.cast_ofNat, ← pow_mul, mul_comm 2 n]
  ring_nf

/-- The normalized bosonic coherent vector
`|α⟩ = exp(-‖α‖^2 / 2) ∑_{n=0}^∞ (α^n / √(n!)) |n⟩` in `H` for `α : ℂ`. -/
def coherentVec (b : HilbertBasis ℕ ℂ H) (α : ℂ) : H :=
  b.repr.symm ⟨coherentCoeff α, memℓp_coherentCoeff α⟩

theorem coherentVec_def (b : HilbertBasis ℕ ℂ H) (α : ℂ) :
    coherentVec b α = b.repr.symm ⟨coherentCoeff α, memℓp_coherentCoeff α⟩ := by rfl

@[simp]
theorem inner_basis_coherentVec (b : HilbertBasis ℕ ℂ H) (n : ℕ) (α : ℂ) :
    ⟪b n, coherentVec b α⟫_ℂ =
      (Real.exp (-‖α‖ ^ 2 / 2) : ℂ) * (α ^ n / (Real.sqrt (n.factorial : ℝ) : ℂ)) := by
  rw [← b.repr_apply_apply, coherentVec_def]; simp [coherentCoeff_def]

@[simp]
theorem coherentVec_zero (b : HilbertBasis ℕ ℂ H) : coherentVec b 0 = b 0 := by
  apply b.repr.injective; ext n
  rw [b.repr_apply_apply, inner_basis_coherentVec, b.repr_apply_apply]
  cases n with
  | zero => simp [inner_self_eq_norm_sq_to_K, b.orthonormal.1 0]
  | succ n => simp [b.orthonormal.2 (Nat.succ_ne_zero n)]

/-- Exact overlap `⟪|α⟩, |β⟩⟫ = exp(-((‖α‖^2 + ‖β‖^2 - 2 * star α * β) / 2))` of two coherent
vectors. -/
theorem inner_coherentVec (b : HilbertBasis ℕ ℂ H) (α β : ℂ) :
    ⟪coherentVec b α, coherentVec b β⟫_ℂ =
      Complex.exp (-(((‖α‖ ^ 2 + ‖β‖ ^ 2 : ℝ) : ℂ) - 2 * star α * β) / 2) := by
  rw [← b.tsum_inner_mul_inner (coherentVec b α) (coherentVec b β)]
  have hterm (n : ℕ) : ⟪coherentVec b α, b n⟫_ℂ * ⟪b n, coherentVec b β⟫_ℂ =
      (Complex.exp (-((‖α‖ ^ 2 : ℝ) : ℂ) / 2) * Complex.exp (-((‖β‖ ^ 2 : ℝ) : ℂ) / 2)) *
        ((star α * β) ^ n / (n.factorial : ℂ)) := by
    rw [← inner_conj_symm, inner_basis_coherentVec, inner_basis_coherentVec]
    simp only [map_mul, Complex.conj_ofReal, map_div₀, map_pow, Complex.ofReal_exp,
      Complex.ofReal_div, Complex.ofReal_neg, Complex.ofReal_ofNat]
    have hsqrt : (Real.sqrt (n.factorial : ℝ) : ℂ) * (Real.sqrt (n.factorial : ℝ) : ℂ) =
        (n.factorial : ℂ) := by exact_mod_cast Real.mul_self_sqrt (Nat.cast_nonneg n.factorial)
    have hcexp : starRingEnd ℂ (Complex.exp (-↑(‖α‖ ^ 2) / 2)) = Complex.exp (-↑(‖α‖ ^ 2) / 2) := by
      rw [← Complex.exp_conj, map_div₀, map_neg, Complex.conj_ofReal, map_ofNat]
    rw [hcexp, RCLike.star_def, mul_pow, ← hsqrt]; ring
  simp_rw [hterm]
  rw [tsum_mul_left, ← congrFun NormedSpace.exp_eq_tsum_div (star α * β),
    ← congrFun Complex.exp_eq_exp_ℂ (star α * β), ← Complex.exp_add, ← Complex.exp_add]
  congr 1; push_cast; ring

@[simp]
theorem norm_coherentVec (b : HilbertBasis ℕ ℂ H) (α : ℂ) : ‖coherentVec b α‖ = 1 := by
  have h1 : (‖coherentVec b α‖ ^ 2 : ℂ) = ⟪coherentVec b α, coherentVec b α⟫_ℂ :=
    (inner_self_eq_norm_sq_to_K (coherentVec b α)).symm
  have hconj : star α * α = ((‖α‖ ^ 2 : ℝ) : ℂ) := by simpa [mul_comm] using Complex.mul_conj' α
  rw [inner_coherentVec, show -(((‖α‖ ^ 2 + ‖α‖ ^ 2 : ℝ) : ℂ) - 2 * star α * α) / 2 = 0 by
    rw [mul_assoc, hconj]; push_cast; ring, Complex.exp_zero] at h1
  have hsq : ‖coherentVec b α‖ ^ 2 = 1 := by exact_mod_cast h1
  nlinarith [norm_nonneg (coherentVec b α)]

/-- Squared distance identity `‖|α⟩ - |β⟩‖^2 = 2 (1 - Re ⟪|α⟩, |β⟩⟫)` for coherent vectors. -/
theorem norm_coherentVec_sub_coherentVec_sq (b : HilbertBasis ℕ ℂ H) (α β : ℂ) :
    ‖coherentVec b α - coherentVec b β‖ ^ 2 =
      2 * (1 - (⟪coherentVec b α, coherentVec b β⟫_ℂ).re) := by
  have h1 : ((‖coherentVec b α - coherentVec b β‖ : ℂ) ^ 2) =
      ⟪coherentVec b α - coherentVec b β, coherentVec b α - coherentVec b β⟫_ℂ :=
    (inner_self_eq_norm_sq_to_K (coherentVec b α - coherentVec b β)).symm
  rw [inner_sub_left, inner_sub_right, inner_sub_right, inner_self_eq_norm_sq_to_K,
    inner_self_eq_norm_sq_to_K, norm_coherentVec, norm_coherentVec] at h1
  have hre := congrArg Complex.re h1
  rw [← Complex.ofReal_pow, Complex.ofReal_re] at hre
  simp only [Complex.sub_re, ← inner_conj_symm (coherentVec b β) (coherentVec b α),
    Complex.conj_re] at hre
  norm_num at hre; linarith

/-- The coherent-vector map `α ↦ |α⟩` is continuous from `ℂ` to `H`. -/
theorem continuous_coherentVec (b : HilbertBasis ℕ ℂ H) : Continuous (coherentVec b) := by
  rw [continuous_iff_continuousAt]; intro β; rw [ContinuousAt, Metric.tendsto_nhds]; intro ε hε
  have hg_cont : Continuous fun α : ℂ ↦ 2 * (1 - (⟪coherentVec b α, coherentVec b β⟫_ℂ).re) := by
    refine continuous_const.mul (continuous_const.sub (Complex.continuous_re.comp ?_))
    simp_rw [inner_coherentVec]
    exact Complex.continuous_exp.comp (((Complex.continuous_ofReal.comp
      ((continuous_norm.pow 2).add continuous_const)).sub
        ((continuous_const.mul continuous_star).mul continuous_const)).neg.div_const 2)
  have hg_zero : 2 * (1 - (⟪coherentVec b β, coherentVec b β⟫_ℂ).re) = 0 := by
    rw [← norm_coherentVec_sub_coherentVec_sq]; simp
  refine ((hg_cont.tendsto β).eventually (Metric.ball_mem_nhds _ (sq_pos_of_pos hε))).mono
    fun α hα ↦ ?_
  rw [Real.dist_eq, hg_zero, sub_zero, abs_of_nonneg (by
    rw [← norm_coherentVec_sub_coherentVec_sq]; positivity),
    ← norm_coherentVec_sub_coherentVec_sq] at hα
  rw [dist_eq_norm]; nlinarith [norm_nonneg (coherentVec b α - coherentVec b β)]

/-- Counterexample showing that the overlap formula `exp(-(‖α‖^2 + ‖β‖^2 - 2 * star α * β))`
without the factor `1/2` in the exponent fails at `α = 1, β = 0` on `ℓ²(ℕ, ℂ)`. -/
theorem coherentVec_overlap_errata_counterexample :
    let b : HilbertBasis ℕ ℂ (lp (fun _ : ℕ ↦ ℂ) 2) :=
      HilbertBasis.ofRepr (LinearIsometryEquiv.refl ℂ (lp (fun _ : ℕ ↦ ℂ) 2))
    ⟪coherentVec b 1, coherentVec b 0⟫_ℂ ≠
      Complex.exp (-(((‖(1 : ℂ)‖ ^ 2 + ‖(0 : ℂ)‖ ^ 2 : ℝ) : ℂ) - 2 * star (1 : ℂ) * 0)) := by
  intro b heq; rw [inner_coherentVec] at heq
  have hnorm := congrArg norm heq
  simp only [Complex.norm_exp, Complex.div_ofNat_re, Complex.neg_re, Complex.ofReal_re,
    norm_one, one_pow, norm_zero, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow,
    add_zero, mul_zero, sub_zero] at hnorm
  linarith [Real.exp_injective hnorm]

/-- Counterexample showing that omitting the square root in `√(m!)` yields the vector
`exp(-1/2) ∑_{m=0}^∞ (1 / m!) |m⟩` on `ℓ²(ℕ, ℂ)` whose norm is strictly less than `1`. -/
theorem unnormalized_coherent_series_norm_ne_one :
    let b : HilbertBasis ℕ ℂ (lp (fun _ : ℕ ↦ ℂ) 2) :=
      HilbertBasis.ofRepr (LinearIsometryEquiv.refl ℂ (lp (fun _ : ℕ ↦ ℂ) 2))
    have hmem : Memℓp (fun m : ℕ ↦ (Real.exp (-1 / 2) : ℂ) * (1 / (m.factorial : ℂ))) 2 := by
      rw [memℓp_two_iff_summable_norm_sq]
      refine ((Real.summable_pow_div_factorial 1).mul_left (Real.exp (-1))).of_nonneg_of_le
        (fun _ ↦ sq_nonneg _) fun m ↦ ?_
      simp only [norm_mul, Complex.norm_real, Real.norm_of_nonneg (Real.exp_nonneg _), norm_div,
        norm_one, Complex.norm_natCast, mul_pow, div_pow, one_pow, ← Real.exp_nat_mul,
        Nat.cast_ofNat, show (2 : ℝ) * (-1 / 2) = -1 by ring]
      have hfac : (1 : ℝ) ≤ (m.factorial : ℝ) := by exact_mod_cast Nat.factorial_pos m
      exact mul_le_mul_of_nonneg_left
        (one_div_le_one_div_of_le (by positivity) (by nlinarith)) (Real.exp_nonneg _)
    let ψ : lp (fun _ : ℕ ↦ ℂ) 2 :=
      b.repr.symm ⟨fun m : ℕ ↦ (Real.exp (-1 / 2) : ℂ) * (1 / (m.factorial : ℂ)), hmem⟩
    ‖ψ‖ < 1 ∧ ‖ψ‖ ≠ 1 := by
  intro b hmem ψ
  have hparseval : ‖ψ‖ ^ 2 = ∑' m : ℕ, Real.exp (-1) * ((1 / (m.factorial : ℝ)) ^ 2) := by
    have h1 : (⟪ψ, ψ⟫_ℂ).re = ∑' m : ℕ, (⟪ψ, b m⟫_ℂ * ⟪b m, ψ⟫_ℂ).re := by
      rw [← b.tsum_inner_mul_inner ψ ψ]
      exact (Complex.reCLM.hasSum (b.summable_inner_mul_inner ψ ψ).hasSum).tsum_eq.symm
    have hre_ψ : (⟪ψ, ψ⟫_ℂ).re = ‖ψ‖ ^ 2 := by simpa using (norm_sq_eq_re_inner (𝕜 := ℂ) ψ).symm
    rw [hre_ψ] at h1; rw [h1]; refine tsum_congr fun m ↦ ?_
    rw [← inner_conj_symm, ← Complex.normSq_eq_conj_mul_self, Complex.ofReal_re,
      Complex.normSq_eq_norm_sq, ← b.repr_apply_apply]
    simp only [ψ, LinearIsometryEquiv.apply_symm_apply, norm_mul, Complex.norm_real,
      Real.norm_of_nonneg (Real.exp_nonneg _), norm_div, norm_one, Complex.norm_natCast,
      mul_pow, div_pow, one_pow, ← Real.exp_nat_mul, Nat.cast_ofNat,
      show (2 : ℝ) * (-1 / 2) = -1 by ring]
  have hle_term (m : ℕ) : (1 / (m.factorial : ℝ)) ^ 2 ≤ (1 : ℝ) ^ m / (m.factorial : ℝ) := by
    have hfac : (1 : ℝ) ≤ (m.factorial : ℝ) := by exact_mod_cast Nat.factorial_pos m
    simpa using one_div_le_one_div_of_le (by positivity) (by nlinarith : (m.factorial : ℝ) ≤
      (m.factorial : ℝ) ^ 2)
  have hsum1 : Summable fun m : ℕ ↦ (1 / (m.factorial : ℝ)) ^ 2 :=
    (Real.summable_pow_div_factorial 1).of_nonneg_of_le (fun _ ↦ sq_nonneg _) hle_term
  have hlt := hsum1.tsum_lt_tsum (i := 2) hle_term (by norm_num [Nat.factorial])
    (Real.summable_pow_div_factorial 1)
  rw [← congrFun NormedSpace.exp_eq_tsum_div (1 : ℝ), ← congrFun Real.exp_eq_exp_ℝ 1] at hlt
  have hsq : ‖ψ‖ ^ 2 < 1 := by
    rw [hparseval, tsum_mul_left]
    calc Real.exp (-1) * ∑' m : ℕ, (1 / (m.factorial : ℝ)) ^ 2
        < Real.exp (-1) * Real.exp 1 := mul_lt_mul_of_pos_left hlt (Real.exp_pos _)
      _ = 1 := by rw [← Real.exp_add, neg_add_cancel, Real.exp_zero]
  have hlt1 : ‖ψ‖ < 1 := by nlinarith [norm_nonneg ψ]
  exact ⟨hlt1, hlt1.ne⟩

section TraceClassStates

variable [CompleteSpace H]

/-- The pure coherent density state `|α⟩⟨α| : TraceClassEnd H`. -/
def coherentState (b : HilbertBasis ℕ ℂ H) (α : ℂ) : TraceClassEnd H :=
  traceClassRankOne (coherentVec b α) (coherentVec b α)

theorem coherentState_def (b : HilbertBasis ℕ ℂ H) (α : ℂ) :
    coherentState b α = traceClassRankOne (coherentVec b α) (coherentVec b α) := by rfl

@[simp]
theorem toContinuousLinearMap_coherentState (b : HilbertBasis ℕ ℂ H) (α : ℂ) :
    (coherentState b α).toContinuousLinearMap = rankOne ℂ (coherentVec b α) (coherentVec b α) := by
  rw [coherentState_def, toContinuousLinearMap_traceClassRankOne]

@[simp]
theorem norm_coherentState (b : HilbertBasis ℕ ℂ H) (α : ℂ) : ‖coherentState b α‖ = 1 := by
  rw [coherentState_def, norm_traceClassRankOne, norm_coherentVec, mul_one]

theorem traceClassTraceCLM_coherentState (b : HilbertBasis ℕ ℂ H) (α : ℂ) :
    TauCeti.traceClassTraceCLM ℂ H (coherentState b α) = 1 := by
  rw [coherentState_def, traceClassTraceCLM_traceClassRankOne,
    inner_self_eq_norm_sq_to_K, norm_coherentVec]
  simp

theorem isDensityState_coherentState (b : HilbertBasis ℕ ℂ H) (α : ℂ) :
    IsDensityState (coherentState b α) :=
  isDensityState_traceClassRankOne (norm_coherentVec b α)

/-- The vacuum density state `|0⟩⟨0| : TraceClassEnd H` associated with `b 0`. -/
def vacuumState (b : HilbertBasis ℕ ℂ H) : TraceClassEnd H :=
  traceClassRankOne (b 0) (b 0)

theorem vacuumState_def (b : HilbertBasis ℕ ℂ H) :
    vacuumState b = traceClassRankOne (b 0) (b 0) := by rfl

@[simp]
theorem coherentState_zero (b : HilbertBasis ℕ ℂ H) : coherentState b 0 = vacuumState b := by
  rw [coherentState_def, coherentVec_zero, vacuumState_def]

@[simp]
theorem norm_vacuumState (b : HilbertBasis ℕ ℂ H) : ‖vacuumState b‖ = 1 := by
  rw [vacuumState_def, norm_traceClassRankOne, b.orthonormal.1 0, mul_one]

theorem traceClassTraceCLM_vacuumState (b : HilbertBasis ℕ ℂ H) :
    TauCeti.traceClassTraceCLM ℂ H (vacuumState b) = 1 := by
  rw [vacuumState_def, traceClassTraceCLM_traceClassRankOne,
    inner_self_eq_norm_sq_to_K, b.orthonormal.1 0]
  simp

theorem isDensityState_vacuumState (b : HilbertBasis ℕ ℂ H) :
    IsDensityState (vacuumState b) :=
  isDensityState_traceClassRankOne (b.orthonormal.1 0)

/-- The vacuum-state rank-one projection superoperator `P(x) = Tr(x) |0⟩⟨0|` on
`TraceClassEnd H`. -/
def vacuumProj (b : HilbertBasis ℕ ℂ H) : TraceClassEnd H →L[ℂ] TraceClassEnd H :=
  (TauCeti.traceClassTraceCLM ℂ H).smulRight (vacuumState b)

theorem vacuumProj_def (b : HilbertBasis ℕ ℂ H) :
    vacuumProj b = (TauCeti.traceClassTraceCLM ℂ H).smulRight (vacuumState b) := by rfl

@[simp]
theorem vacuumProj_apply (b : HilbertBasis ℕ ℂ H) (x : TraceClassEnd H) :
    vacuumProj b x = TauCeti.traceClassTraceCLM ℂ H x • vacuumState b := by rfl

@[simp]
theorem vacuumProj_comp_vacuumProj (b : HilbertBasis ℕ ℂ H) :
    (vacuumProj b).comp (vacuumProj b) = vacuumProj b := by
  ext x : 1
  rw [ContinuousLinearMap.comp_apply, vacuumProj_apply, vacuumProj_apply, map_smul,
    traceClassTraceCLM_vacuumState, smul_eq_mul, mul_one]

end TraceClassStates

end CoherentStates

/-! ### Section 3: Pure-state trace distance and coherent-state overcompleteness density -/

section PureTraceDistanceAndDensity

variable {H : Type u} [NormedAddCommGroup H] [InnerProductSpace ℂ H]

private lemma taylor_coeff_eq_zero_of_hasSum {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    {a : ℕ → E} (hnorm : Summable fun n : ℕ ↦ ‖a n‖)
    (hsum : ∀ t : ℝ, |t| ≤ 1 → HasSum (fun n : ℕ ↦ (t : ℂ) ^ n • a n) 0) (k : ℕ) :
    a k = 0 := by
  induction k using Nat.strongRecOn with
  | ind k ih =>
    have hle_all (m : ℕ) : ‖a k‖ ≤ ((m + 1 : ℕ) : ℝ)⁻¹ * ∑' n : ℕ, ‖a n‖ := by
      let t : ℝ := ((m + 1 : ℕ) : ℝ)⁻¹
      have ht_pos : 0 < t := by positivity
      have ht_ne : (t : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 ht_pos.ne'
      have ht_le1 : t ≤ 1 := inv_le_one_of_one_le₀ (by exact_mod_cast Nat.succ_le_succ m.zero_le)
      have h1 : HasSum (fun j : ℕ ↦ (t : ℂ) ^ (j + k) • a (j + k)) 0 := by
        rw [hasSum_nat_add_iff (f := fun n : ℕ ↦ (t : ℂ) ^ n • a n) k]
        have hpref : ∑ i ∈ Finset.range k, (t : ℂ) ^ i • a i = 0 :=
          Finset.sum_eq_zero fun i hi ↦ by rw [ih i (Finset.mem_range.1 hi), smul_zero]
        simpa [hpref] using hsum t (by rwa [abs_of_pos ht_pos])
      have h2 : HasSum (fun j : ℕ ↦ (t : ℂ) ^ j • a (j + k)) 0 := by
        simpa [smul_zero] using (h1.const_smul (((t : ℂ)⁻¹) ^ k)).congr_fun fun j ↦ by
          rw [smul_smul, pow_add, ← mul_assoc, mul_comm (((t : ℂ)⁻¹) ^ k) ((t : ℂ) ^ j), mul_assoc,
            ← mul_pow, inv_mul_cancel₀ ht_ne, one_pow, mul_one]
      have h3 : HasSum (fun j : ℕ ↦ (t : ℂ) ^ (j + 1) • a (j + 1 + k)) (-a k) := by
        rw [hasSum_nat_add_iff (f := fun n : ℕ ↦ (t : ℂ) ^ n • a (n + k)) 1]; simpa using h2
      have hnorm_shift : Summable fun j : ℕ ↦ ‖a (j + 1 + k)‖ :=
        hnorm.comp_injective (fun _ _ (hij : _ + 1 + k = _ + 1 + k) ↦ by omega)
      have hterm_le (j : ℕ) : ‖(t : ℂ) ^ (j + 1) • a (j + 1 + k)‖ ≤ t * ‖a (j + 1 + k)‖ := by
        rw [norm_smul, norm_pow, Complex.norm_real, Real.norm_of_nonneg ht_pos.le, pow_succ',
          mul_assoc]
        exact mul_le_mul_of_nonneg_left (mul_le_of_le_one_left (norm_nonneg _)
          (pow_le_one₀ ht_pos.le ht_le1)) ht_pos.le
      have hsumm_tail : Summable fun j : ℕ ↦ ‖(t : ℂ) ^ (j + 1) • a (j + 1 + k)‖ :=
        (hnorm_shift.mul_left t).of_nonneg_of_le (fun _ ↦ norm_nonneg _) hterm_le
      have hshift_le : (∑' j : ℕ, ‖a (j + 1 + k)‖) ≤ ∑' n : ℕ, ‖a n‖ := by
        have hadd := hnorm.sum_add_tsum_nat_add (1 + k)
        simp_rw [add_assoc] at hadd ⊢
        linarith [Finset.sum_nonneg (s := Finset.range (1 + k)) fun i _ ↦ norm_nonneg (a i)]
      refine (norm_neg (a k)).symm.trans_le ((h3.norm_le_of_bounded hsumm_tail.hasSum
        fun _ ↦ le_rfl).trans ((hsumm_tail.tsum_le_tsum hterm_le (hnorm_shift.mul_left t)).trans
        ?_))
      rw [tsum_mul_left]; exact mul_le_mul_of_nonneg_left hshift_le ht_pos.le
    exact norm_le_zero_iff.1 (le_of_tendsto_of_tendsto tendsto_const_nhds
      (by simpa using tendsto_one_div_add_atTop_nhds_zero_nat.mul_const (∑' n : ℕ, ‖a n‖))
      (Eventually.of_forall hle_all))

private lemma summable_rpow_div_sqrt_factorial (r : ℝ) :
    Summable fun m : ℕ ↦ |r| ^ m / Real.sqrt (m.factorial : ℝ) := by
  refine Summable.of_norm_bounded_eventually_nat
    (summable_geometric_of_lt_one (by norm_num) (by norm_num : (1 / 2 : ℝ) < 1)) ?_
  refine ((Real.summable_pow_div_factorial (4 * r ^ 2)).tendsto_atTop_zero.eventually
    (Iic_mem_nhds zero_lt_one)).mono fun m (hm : (4 * r ^ 2) ^ m / (m.factorial : ℝ) ≤ 1) ↦ ?_
  rw [Real.norm_of_nonneg (by positivity)]
  have hsq : (|r| ^ m / Real.sqrt (m.factorial : ℝ)) ^ 2 ≤ ((1 / 2 : ℝ) ^ m) ^ 2 := by
    rw [div_pow, Real.sq_sqrt (Nat.cast_nonneg _), ← pow_mul, mul_comm m 2, pow_mul, sq_abs]
    have hrew : (r ^ 2) ^ m / (m.factorial : ℝ) =
        ((4 * r ^ 2) ^ m / (m.factorial : ℝ)) * ((1 / 2 : ℝ) ^ m) ^ 2 := by
      rw [div_mul_eq_mul_div, ← pow_mul (1 / 2 : ℝ), mul_comm m 2, pow_mul (1 / 2 : ℝ), ← mul_pow]
      congr 2; ring
    rw [hrew]; exact mul_le_of_le_one_left (sq_nonneg _) hm
  nlinarith [ (by positivity : 0 ≤ (1 / 2 : ℝ) ^ m), (by positivity : 0 ≤ |r| ^ m / Real.sqrt _) ]

private lemma summable_inv_sqrt_factorial :
    Summable fun m : ℕ ↦ (Real.sqrt (m.factorial : ℝ))⁻¹ := by
  simpa using summable_rpow_div_sqrt_factorial 1

/-- The linear span of all coherent vectors `{|α⟩ | α ∈ ℂ}` is dense in `H`. -/
theorem dense_span_range_coherentVec [CompleteSpace H] (b : HilbertBasis ℕ ℂ H) :
    Dense (Submodule.span ℂ (Set.range (coherentVec b)) : Set H) := by
  rw [Submodule.dense_iff_topologicalClosure_eq_top, Submodule.topologicalClosure_eq_top_iff,
    Submodule.eq_bot_iff]
  intro v hv_orth
  have hv_coh (α : ℂ) : ⟪v, coherentVec b α⟫_ℂ = 0 := by
    have h0 := (Submodule.mem_orthogonal _ v).1 hv_orth (coherentVec b α)
      (Submodule.subset_span ⟨α, rfl⟩)
    rwa [← inner_conj_symm, map_eq_zero] at h0
  have hv_basis (n : ℕ) : ⟪v, b n⟫_ℂ = 0 := by
    let a : ℕ → ℂ := fun m ↦ ((Real.sqrt (m.factorial : ℝ) : ℂ)⁻¹) * ⟪v, b m⟫_ℂ
    have ha_norm : Summable fun m : ℕ ↦ ‖a m‖ := by
      refine (summable_inv_sqrt_factorial.mul_left ‖v‖).of_nonneg_of_le (fun _ ↦ norm_nonneg _)
        fun m ↦ ?_
      rw [show a m = ((Real.sqrt (m.factorial : ℝ) : ℂ)⁻¹) * ⟪v, b m⟫_ℂ from rfl, norm_mul,
        norm_inv, Complex.norm_real, Real.norm_of_nonneg (Real.sqrt_nonneg _), mul_comm]
      exact mul_le_mul_of_nonneg_right
        ((norm_inner_le_norm v (b m)).trans_eq (by rw [b.orthonormal.1 m, mul_one]))
        (inv_nonneg.2 (Real.sqrt_nonneg _))
    have ha_sum (t : ℝ) (_ht : |t| ≤ 1) : HasSum (fun m : ℕ ↦ (t : ℂ) ^ m • a m) 0 := by
      have hrepr' : HasSum (fun m : ℕ ↦ (t : ℂ) ^ m • (((Real.sqrt (m.factorial : ℝ) : ℂ)⁻¹) • b m))
          ((Real.exp (t ^ 2 / 2) : ℂ) • coherentVec b (t : ℂ)) :=
        ((b.hasSum_repr (coherentVec b (t : ℂ))).const_smul (Real.exp (t ^ 2 / 2) : ℂ)).congr_fun
          fun m ↦ by
            rw [b.repr_apply_apply, inner_basis_coherentVec, smul_smul, smul_smul, ← mul_assoc,
              show (Real.exp (t ^ 2 / 2) : ℂ) * (Real.exp (-‖(t : ℂ)‖ ^ 2 / 2) : ℂ) = 1 by
                rw [Complex.norm_real, Real.norm_eq_abs, sq_abs, ← Complex.ofReal_mul,
                  ← Real.exp_add, show t ^ 2 / 2 + -t ^ 2 / 2 = 0 by ring, Real.exp_zero,
                  Complex.ofReal_one],
              one_mul, div_eq_mul_inv]
      have hq : HasSum (fun m : ℕ ↦ (t : ℂ) ^ m • a m)
          (innerSL ℂ v ((Real.exp (t ^ 2 / 2) : ℂ) • coherentVec b (t : ℂ))) :=
        ((innerSL ℂ v).hasSum hrepr').congr_fun fun m ↦ by
          rw [map_smul, map_smul, innerSL_apply_apply]; rfl
      simpa [hv_coh (t : ℂ)] using hq
    exact (mul_eq_zero.1 (taylor_coeff_eq_zero_of_hasSum ha_norm ha_sum n)).resolve_left
      (inv_ne_zero (Complex.ofReal_ne_zero.2
        (Real.sqrt_pos.2 (Nat.cast_pos.2 (Nat.factorial_pos n))).ne'))
  apply b.repr.injective; ext n
  rw [map_zero, lp.coeFn_zero, Pi.zero_apply, b.repr_apply_apply,
    ← inner_conj_symm (b n) v, hv_basis n, map_zero]

private lemma rankOne_two_by_two_real_diag (ψ' u : H) (r s a b' : ℝ)
    (hrs : s ^ 2 = 1 - r ^ 2) (hab_diff : b' ^ 2 - a ^ 2 = s) (hab_prod : 2 * a * b' = r) :
    rankOne ℂ ((r : ℂ) • ψ' + (s : ℂ) • u) ((r : ℂ) • ψ' + (s : ℂ) • u) - rankOne ℂ ψ' ψ' =
      (s : ℂ) • (rankOne ℂ ((a : ℂ) • ψ' + (b' : ℂ) • u) ((a : ℂ) • ψ' + (b' : ℂ) • u) -
        rankOne ℂ ((b' : ℂ) • ψ' - (a : ℂ) • u) ((b' : ℂ) • ψ' - (a : ℂ) • u)) := by
  ext x
  simp only [sub_apply, smul_apply, rankOne_apply, inner_add_left, inner_sub_left,
    inner_smul_left, Complex.conj_ofReal]
  have hr_c : (r : ℂ) ^ 2 - 1 = -((s : ℂ) ^ 2) := by
    exact_mod_cast (by linarith : r ^ 2 - 1 = -(s ^ 2))
  have hd_c : (b' : ℂ) ^ 2 - (a : ℂ) ^ 2 = (s : ℂ) := by exact_mod_cast hab_diff
  have hp_c : 2 * (a : ℂ) * (b' : ℂ) = (r : ℂ) := by exact_mod_cast hab_prod
  calc ((r : ℂ) * ⟪ψ', x⟫_ℂ + (s : ℂ) * ⟪u, x⟫_ℂ) • ((r : ℂ) • ψ' + (s : ℂ) • u) - ⟪ψ', x⟫_ℂ • ψ'
      = (((r : ℂ) ^ 2 - 1) * ⟪ψ', x⟫_ℂ + (s : ℂ) * (r : ℂ) * ⟪u, x⟫_ℂ) • ψ' +
          ((s : ℂ) * (r : ℂ) * ⟪ψ', x⟫_ℂ + (s : ℂ) ^ 2 * ⟪u, x⟫_ℂ) • u := by module
    _ = ((s : ℂ) * (-((b' : ℂ) ^ 2 - (a : ℂ) ^ 2) * ⟪ψ', x⟫_ℂ +
          2 * (a : ℂ) * (b' : ℂ) * ⟪u, x⟫_ℂ)) • ψ' + ((s : ℂ) * (2 * (a : ℂ) * (b' : ℂ) *
          ⟪ψ', x⟫_ℂ + ((b' : ℂ) ^ 2 - (a : ℂ) ^ 2) * ⟪u, x⟫_ℂ)) • u := by
        rw [hr_c, hd_c, hp_c]; congr 1 <;> congr 1 <;> ring
    _ = _ := by module

private lemma norm_sq_add_orth_smul {ψ u : H} (hψ : ‖ψ‖ = 1) (hu : ‖u‖ = 1)
    (horth : ⟪ψ, u⟫_ℂ = 0) (z w : ℂ) : ‖z • ψ + w • u‖ ^ 2 = ‖z‖ ^ 2 + ‖w‖ ^ 2 := by
  simpa only [sq, norm_smul, hψ, hu, mul_one] using
    norm_add_sq_eq_norm_sq_add_norm_sq_of_inner_eq_zero (𝕜 := ℂ) (z • ψ) (w • u)
      (by rw [inner_smul_left, inner_smul_right, horth]; simp)

section TraceClassPureDistanceAndDensity

variable [CompleteSpace H]

/-- Trace-norm telescoping bound for a difference of rank-one operators. -/
theorem norm_traceClassRankOne_sub_le (u₁ v₁ u₂ v₂ : H) :
    ‖traceClassRankOne u₁ v₁ - traceClassRankOne u₂ v₂‖ ≤
      ‖u₁ - u₂‖ * ‖v₁‖ + ‖u₂‖ * ‖v₁ - v₂‖ := by
  have hsplit : traceClassRankOne u₁ v₁ - traceClassRankOne u₂ v₂ =
      traceClassRankOne (u₁ - u₂) v₁ + traceClassRankOne u₂ (v₁ - v₂) := by
    apply TauCeti.OperatorGauge.Carrier.ext; ext x
    simp [toContinuousLinearMap_traceClassRankOne, rankOne_apply]
  rw [hsplit]
  exact (norm_add_le _ _).trans (add_le_add
    (by rw [norm_traceClassRankOne]) (by rw [norm_traceClassRankOne]))

private lemma two_le_norm_traceClassRankOne_sub_orth {v₁ v₂ : H}
    (hv₁ : ‖v₁‖ = 1) (hv₂ : ‖v₂‖ = 1) (horth : ⟪v₁, v₂⟫_ℂ = 0) :
    2 ≤ ‖traceClassRankOne v₁ v₁ - traceClassRankOne v₂ v₂‖ := by
  have hv21 : ⟪v₂, v₁⟫_ℂ = 0 := by rw [← inner_conj_symm, horth, map_zero]
  let U : H →L[ℂ] H := rankOne ℂ v₁ v₁ - rankOne ℂ v₂ v₂
  have hU_norm : ‖U‖ ≤ 1 := by
    refine U.opNorm_le_bound zero_le_one fun x ↦ ?_
    rw [one_mul]
    let y : H := ⟪v₁, x⟫_ℂ • v₁ + ⟪v₂, x⟫_ℂ • v₂
    let r : H := x - y
    have hy_sq : ‖y‖ ^ 2 = ‖⟪v₁, x⟫_ℂ‖ ^ 2 + ‖⟪v₂, x⟫_ℂ‖ ^ 2 :=
      norm_sq_add_orth_smul hv₁ hv₂ horth _ _
    have hU_sq : ‖U x‖ ^ 2 = ‖⟪v₁, x⟫_ℂ‖ ^ 2 + ‖⟪v₂, x⟫_ℂ‖ ^ 2 := by
      have h1 := norm_sq_add_orth_smul hv₁ hv₂ horth ⟪v₁, x⟫_ℂ (-⟪v₂, x⟫_ℂ)
      rwa [show ⟪v₁, x⟫_ℂ • v₁ + (-⟪v₂, x⟫_ℂ) • v₂ = U x by
        simp [U, rankOne_apply, sub_eq_add_neg, neg_smul], norm_neg] at h1
    have hr1 : ⟪v₁, r⟫_ℂ = 0 := by simp [r, y, inner_self_eq_norm_sq_to_K, hv₁, horth]
    have hr2 : ⟪v₂, r⟫_ℂ = 0 := by simp [r, y, inner_self_eq_norm_sq_to_K, hv₂, hv21]
    have hry : ⟪r, y⟫_ℂ = 0 := by
      rw [inner_add_right, inner_smul_right, inner_smul_right,
        ← inner_conj_symm r v₁, ← inner_conj_symm r v₂, hr1, hr2]; simp
    have hx_sq : ‖x‖ ^ 2 = ‖r‖ ^ 2 + ‖y‖ ^ 2 := by
      simpa only [sq, r, sub_add_cancel] using
        norm_add_sq_eq_norm_sq_add_norm_sq_of_inner_eq_zero (𝕜 := ℂ) r y hry
    nlinarith [sq_nonneg ‖r‖, norm_nonneg (U x), norm_nonneg x]
  let Δ₀ := traceClassRankOne v₁ v₁ - traceClassRankOne v₂ v₂
  have hm1 : mulLeftCLM U (traceClassRankOne v₁ v₁) =
      traceClassRankOne v₁ v₁ := TauCeti.OperatorGauge.Carrier.ext <| by
    ext x; simp [U, toContinuousLinearMap_mulLeftCLM,
      toContinuousLinearMap_traceClassRankOne, rankOne_apply,
      inner_self_eq_norm_sq_to_K, hv₁, hv21]
  have hm2 : mulLeftCLM U (traceClassRankOne v₂ v₂) =
      -traceClassRankOne v₂ v₂ := TauCeti.OperatorGauge.Carrier.ext <| by
    ext x; simp [U, toContinuousLinearMap_mulLeftCLM,
      toContinuousLinearMap_traceClassRankOne, rankOne_apply,
      inner_self_eq_norm_sq_to_K, hv₂, horth]
  have htr : TauCeti.traceClassTraceCLM ℂ H (mulLeftCLM U Δ₀) = 2 := by
    rw [map_sub, hm1, hm2, sub_neg_eq_add, map_add, traceClassTraceCLM_traceClassRankOne,
      traceClassTraceCLM_traceClassRankOne, inner_self_eq_norm_sq_to_K,
      inner_self_eq_norm_sq_to_K, hv₁, hv₂]; norm_num
  have htr_norm : (2 : ℝ) ≤ ‖mulLeftCLM U Δ₀‖ := by
    rw [show (2 : ℝ) = ‖(2 : ℂ)‖ by norm_num, ← htr]
    exact TauCeti.norm_traceClassTraceCLM_apply_le _
  exact htr_norm.trans (((mulLeftCLM U).le_opNorm Δ₀).trans (by
    simpa only [one_mul] using
      mul_le_mul_of_nonneg_right ((norm_mulLeftCLM_le U).trans hU_norm) (norm_nonneg Δ₀)))

private lemma traceClassRankOne_phase_smul_self (ψ : H) {θ : ℂ} (hθ : ‖θ‖ = 1) :
    traceClassRankOne (θ • ψ) (θ • ψ) = traceClassRankOne ψ ψ := by
  apply TauCeti.OperatorGauge.Carrier.ext; ext x
  have hmul : θ * starRingEnd ℂ θ = 1 := by
    have h1 := Complex.mul_conj' θ; rw [hθ] at h1; simpa using h1
  simp only [toContinuousLinearMap_traceClassRankOne, rankOne_apply, inner_smul_left,
    smul_smul]
  rw [show starRingEnd ℂ θ * ⟪ψ, x⟫_ℂ * θ = (θ * starRingEnd ℂ θ) * ⟪ψ, x⟫_ℂ by ring,
    hmul, one_mul]

/-- Pure-state trace distance: for any two unit vectors `φ, ψ ∈ H`,
`‖|φ⟩⟨φ| - |ψ⟩⟨ψ|‖₁ = 2 √(1 - |⟪ψ, φ⟫|^2)`. -/
theorem norm_traceClassRankOne_self_sub_self {φ ψ : H} (hφ : ‖φ‖ = 1) (hψ : ‖ψ‖ = 1) :
    ‖traceClassRankOne φ φ - traceClassRankOne ψ ψ‖ =
      2 * Real.sqrt (1 - ‖⟪ψ, φ⟫_ℂ‖ ^ 2) := by
  let c : ℂ := ⟪ψ, φ⟫_ℂ
  have hc_le : ‖c‖ ≤ 1 := (norm_inner_le_norm ψ φ).trans_eq (by rw [hψ, hφ, mul_one])
  have h1c : 0 ≤ 1 - ‖c‖ ^ 2 := by nlinarith [norm_nonneg c]
  let s : ℝ := Real.sqrt (1 - ‖c‖ ^ 2)
  have hs_nonneg : 0 ≤ s := Real.sqrt_nonneg _
  have hs_sq : s ^ 2 = 1 - ‖c‖ ^ 2 := Real.sq_sqrt h1c
  let w : H := φ - c • ψ
  have hw_orth : ⟪ψ, w⟫_ℂ = 0 := by simp [w, c, inner_self_eq_norm_sq_to_K, hψ]
  have hw_norm : ‖w‖ = s := by
    have hc_mul : starRingEnd ℂ c * c = ((‖c‖ ^ 2 : ℝ) : ℂ) := by
      simpa [mul_comm] using Complex.mul_conj' c
    have hc_mul' : c * starRingEnd ℂ c = ((‖c‖ ^ 2 : ℝ) : ℂ) := by rw [mul_comm, hc_mul]
    have hw_in : ⟪w, w⟫_ℂ = 1 - ((‖c‖ ^ 2 : ℝ) : ℂ) := by
      calc ⟪w, w⟫_ℂ = (⟪φ, φ⟫_ℂ - c * ⟪φ, ψ⟫_ℂ) -
              (starRingEnd ℂ c * ⟪ψ, φ⟫_ℂ - c * (starRingEnd ℂ c * ⟪ψ, ψ⟫_ℂ)) := by
            rw [inner_sub_left, inner_sub_right, inner_sub_right, inner_smul_right,
              inner_smul_right, inner_smul_left, inner_smul_left]
        _ = 1 - ((‖c‖ ^ 2 : ℝ) : ℂ) := by
            rw [inner_self_eq_norm_sq_to_K, inner_self_eq_norm_sq_to_K, hφ, hψ,
              show ⟪φ, ψ⟫_ℂ = starRingEnd ℂ c by simp [c]]
            change ((1 : ℂ) ^ 2 - c * starRingEnd ℂ c) -
              (starRingEnd ℂ c * c - c * (starRingEnd ℂ c * (1 : ℂ) ^ 2)) = _
            rw [one_pow, mul_one, hc_mul', hc_mul]; ring
    have hre := congrArg Complex.re hw_in
    have hre_w : (⟪w, w⟫_ℂ).re = ‖w‖ ^ 2 := by simpa using (norm_sq_eq_re_inner (𝕜 := ℂ) w).symm
    rw [hre_w, Complex.sub_re, Complex.one_re, Complex.ofReal_re] at hre
    nlinarith [norm_nonneg w]
  change ‖traceClassRankOne φ φ - traceClassRankOne ψ ψ‖ = 2 * s
  rcases eq_or_lt_of_le hs_nonneg with hs0 | hs_pos
  · rw [← hs0, mul_zero]
    have hφ_eq : φ = c • ψ := sub_eq_zero.1 (norm_eq_zero.1 (hw_norm.trans hs0.symm))
    have hc_norm : ‖c‖ = 1 := by nlinarith [hs0 ▸ hs_sq, norm_nonneg c]
    rw [hφ_eq, traceClassRankOne_phase_smul_self ψ hc_norm, sub_self, norm_zero]
  · let θ : ℂ := if c = 0 then 1 else c / (‖c‖ : ℂ)
    have hθ_norm : ‖θ‖ = 1 := by
      by_cases hc0 : c = 0
      · simp [θ, hc0]
      · simp [θ, hc0]
    have hθ_c : (‖c‖ : ℂ) • (θ • ψ) = c • ψ := by
      rw [smul_smul]; congr 1
      by_cases hc0 : c = 0
      · simp [θ, hc0]
      · simp [θ, hc0, mul_div_cancel₀ c (Complex.ofReal_ne_zero.2 (norm_ne_zero_iff.2 hc0))]
    let ψ' : H := θ • ψ
    have hψ'_norm : ‖ψ'‖ = 1 := by rw [norm_smul, hθ_norm, hψ, mul_one]
    let u : H := ((s⁻¹ : ℝ) : ℂ) • w
    have hu_norm : ‖u‖ = 1 := by
      rw [norm_smul, Complex.norm_real, Real.norm_of_nonneg (inv_nonneg.2 hs_pos.le), hw_norm,
        inv_mul_cancel₀ hs_pos.ne']
    have hu_orth : ⟪ψ', u⟫_ℂ = 0 := by simp [ψ', u, hw_orth]
    have hφ_decomp : φ = (‖c‖ : ℂ) • ψ' + (s : ℂ) • u := by
      rw [hθ_c]; dsimp only [u, w]
      rw [smul_smul, ← Complex.ofReal_mul, mul_inv_cancel₀ hs_pos.ne', Complex.ofReal_one,
        one_smul, add_sub_cancel]
    have hs_le_one : s ≤ 1 := by nlinarith [sq_nonneg ‖c‖]
    let a : ℝ := Real.sqrt ((1 - s) / 2)
    let b' : ℝ := Real.sqrt ((1 + s) / 2)
    have ha0 : 0 ≤ a := Real.sqrt_nonneg _
    have hb0 : 0 ≤ b' := Real.sqrt_nonneg _
    have ha_sq : a ^ 2 = (1 - s) / 2 := Real.sq_sqrt (by linarith)
    have hb_sq : b' ^ 2 = (1 + s) / 2 := Real.sq_sqrt (by linarith)
    have hab_sum : a ^ 2 + b' ^ 2 = 1 := by linarith
    have hab_diff : b' ^ 2 - a ^ 2 = s := by linarith
    have hab_prod : 2 * a * b' = ‖c‖ := by
      have hsq : (2 * a * b') ^ 2 = ‖c‖ ^ 2 := by nlinarith [ha_sq, hb_sq, hs_sq]
      nlinarith [mul_nonneg (mul_nonneg two_pos.le ha0) hb0, norm_nonneg c]
    let v₁ : H := (a : ℂ) • ψ' + (b' : ℂ) • u
    let v₂ : H := (b' : ℂ) • ψ' - (a : ℂ) • u
    have hv₁_norm : ‖v₁‖ = 1 := by
      have hsq := norm_sq_add_orth_smul hψ'_norm hu_norm hu_orth (a : ℂ) (b' : ℂ)
      rw [Complex.norm_real, Complex.norm_real, Real.norm_of_nonneg ha0, Real.norm_of_nonneg hb0,
        hab_sum] at hsq
      nlinarith [norm_nonneg v₁]
    have hv₂_norm : ‖v₂‖ = 1 := by
      have hsq := norm_sq_add_orth_smul hψ'_norm hu_norm hu_orth (b' : ℂ) (-(a : ℂ))
      rw [show (b' : ℂ) • ψ' + (-(a : ℂ)) • u = v₂ by simp [v₂, sub_eq_add_neg, neg_smul],
        norm_neg, Complex.norm_real, Complex.norm_real, Real.norm_of_nonneg ha0,
        Real.norm_of_nonneg hb0, add_comm (b' ^ 2), hab_sum] at hsq
      nlinarith [norm_nonneg v₂]
    have hv_orth : ⟪v₁, v₂⟫_ℂ = 0 := by
      have huψ : ⟪u, ψ'⟫_ℂ = 0 := by rw [← inner_conj_symm, hu_orth, map_zero]
      simp only [v₁, v₂, inner_add_left, inner_sub_right, inner_smul_left, inner_smul_right,
        inner_self_eq_norm_sq_to_K, hψ'_norm, hu_norm, hu_orth, huψ, Complex.conj_ofReal]
      ring
    have hdecomp : traceClassRankOne φ φ - traceClassRankOne ψ ψ =
        (s : ℂ) • (traceClassRankOne v₁ v₁ - traceClassRankOne v₂ v₂) := by
      rw [← traceClassRankOne_phase_smul_self ψ hθ_norm]
      apply TauCeti.OperatorGauge.Carrier.ext; rw [hφ_decomp]
      simp only [TauCeti.OperatorGauge.Carrier.toContinuousLinearMap_sub,
        TauCeti.OperatorGauge.Carrier.toContinuousLinearMap_smul,
        toContinuousLinearMap_traceClassRankOne]
      exact rankOne_two_by_two_real_diag ψ' u ‖c‖ s a b' hs_sq hab_diff hab_prod
    rw [hdecomp, norm_smul, Complex.norm_real, Real.norm_of_nonneg hs_pos.le, mul_comm 2 s]
    refine le_antisymm (mul_le_mul_of_nonneg_left ?_ hs_pos.le)
      (mul_le_mul_of_nonneg_left (two_le_norm_traceClassRankOne_sub_orth hv₁_norm hv₂_norm hv_orth)
        hs_pos.le)
    exact (norm_sub_le _ _).trans_eq (by
      rw [norm_traceClassRankOne, norm_traceClassRankOne, hv₁_norm, hv₂_norm]
      norm_num)

private lemma roots_of_unity_orthogonality (k m m₀ : ℕ) (hm : m < k + 1) (hm₀ : m₀ < k + 1) :
    let N : ℕ := 2 * k + 3
    let ω : ℂ := Complex.exp (2 * Real.pi * Complex.I / (N : ℂ))
    (∑ j ∈ Finset.range N,
      ω ^ (-(2 * (m₀ : ℤ) - (k : ℤ)) * (j : ℤ)) *
        Complex.exp ((((2 * (m : ℤ) - (k : ℤ)) : ℂ) *
          ((2 * Real.pi * (j : ℝ) / (N : ℝ) : ℝ) : ℂ)) * Complex.I)) =
      if m = m₀ then (N : ℂ) else 0 := by
  intro N ω
  let ζ : ℂ := ω ^ (2 * ((m : ℤ) - (m₀ : ℤ)))
  have hterm (j : ℕ) : ω ^ (-(2 * (m₀ : ℤ) - (k : ℤ)) * (j : ℤ)) *
      Complex.exp ((((2 * (m : ℤ) - (k : ℤ)) : ℂ) *
        ((2 * Real.pi * (j : ℝ) / (N : ℝ) : ℝ) : ℂ)) * Complex.I) = ζ ^ j := by
    simp only [ζ, ω, ← Complex.exp_int_mul, ← Complex.exp_nat_mul, ← Complex.exp_add]
    congr 1; push_cast; ring
  simp_rw [hterm]
  by_cases heq : m = m₀
  · subst heq; simp [ζ]
  · rw [ite_eq_right_iff.mpr fun h ↦ (heq h).elim]
    have hN_ne : (N : ℂ) ≠ 0 := Nat.cast_ne_zero.2 (by omega)
    have hζ_pow : ζ ^ N = 1 := by
      simp only [ζ, ω, ← Complex.exp_int_mul, ← Complex.exp_nat_mul]
      rw [show (N : ℂ) * (↑(2 * ((m : ℤ) - (m₀ : ℤ))) * (2 * Real.pi * Complex.I / (N : ℂ))) =
        ↑(2 * ((m : ℤ) - (m₀ : ℤ))) * (2 * Real.pi * Complex.I) by field_simp [hN_ne],
        Complex.exp_int_mul_two_pi_mul_I]
    have hζ_ne : ζ ≠ 1 := by
      simp only [ζ, ω, ← Complex.exp_int_mul]; intro h1
      obtain ⟨n, hn⟩ := Complex.exp_eq_one_iff.1 h1
      have h2piI : (2 * Real.pi * Complex.I : ℂ) ≠ 0 :=
        mul_ne_zero (mul_ne_zero two_ne_zero (Complex.ofReal_ne_zero.2 Real.pi_ne_zero))
          Complex.I_ne_zero
      have hdiv : ((2 * ((m : ℤ) - (m₀ : ℤ)) : ℤ) : ℂ) / (N : ℂ) = (n : ℂ) :=
        mul_right_cancel₀ h2piI (by linear_combination hn)
      have heq_z : 2 * ((m : ℤ) - (m₀ : ℤ)) = n * (N : ℤ) := by
        exact_mod_cast (div_eq_iff hN_ne).1 hdiv
      have hbound : -(N : ℤ) < 2 * ((m : ℤ) - (m₀ : ℤ)) ∧ 2 * ((m : ℤ) - (m₀ : ℤ)) < (N : ℤ) := by
        omega
      have hn0 : n = 0 := by
        by_contra hne; rcases lt_or_gt_of_ne hne with hlt | hgt <;> nlinarith
      rw [hn0, zero_mul] at heq_z; omega
    rw [geom_sum_eq hζ_ne, hζ_pow, sub_self, zero_div]

private def antidiagonalEquiv : (Σ k : ℕ, Finset.range (k + 1)) ≃ ℕ × ℕ where
  toFun p := (p.2.1, p.1 - p.2.1)
  invFun q := ⟨q.1 + q.2, ⟨q.1, Finset.mem_range.2 (Nat.lt_succ_of_le (Nat.le_add_right q.1 q.2))⟩⟩
  left_inv p := by
    rcases p with ⟨k, ⟨m, hm⟩⟩
    ext <;> simp [Nat.add_sub_of_le (Nat.lt_succ_iff.1 (Finset.mem_range.1 hm))]
  right_inv q := by rcases q with ⟨a, b⟩; ext <;> simp

omit [CompleteSpace H] in
private lemma clm_eq_of_inner_basis (b : HilbertBasis ℕ ℂ H) {A B : H →L[ℂ] H}
    (h : ∀ m n : ℕ, ⟪b m, A (b n)⟫_ℂ = ⟪b m, B (b n)⟫_ℂ) : A = B := by
  ext v; apply b.repr.injective; ext m; rw [b.repr_apply_apply, b.repr_apply_apply]
  have hp (C : H →L[ℂ] H) : ⟪b m, C v⟫_ℂ = ∑' n : ℕ, ⟪b n, v⟫_ℂ * ⟪b m, C (b n)⟫_ℂ :=
    (((innerSL ℂ (b m)).comp C).hasSum (b.hasSum_repr v)).tsum_eq.symm.trans
      (tsum_congr fun n ↦ by simp [b.repr_apply_apply])
  rw [hp A, hp B]; exact tsum_congr fun n ↦ by rw [h m n]

private lemma coherentState_antidiagonal_hasSum (b : HilbertBasis ℕ ℂ H) (r θ : ℝ) :
    let α : ℂ := (r : ℂ) * Complex.exp ((θ : ℂ) * Complex.I)
    HasSum (fun k : ℕ ↦ (r : ℂ) ^ k •
      ∑ m ∈ Finset.range (k + 1),
        (Complex.exp ((((2 * (m : ℤ) - (k : ℤ)) : ℂ) * (θ : ℂ)) * Complex.I) /
          (Real.sqrt (m.factorial * (k - m).factorial : ℝ) : ℂ)) •
            traceClassRankOne (b m) (b (k - m)))
      ((Real.exp (r ^ 2) : ℂ) • coherentState b α) := by
  intro α
  let T : ℕ × ℕ → TraceClassEnd H := fun p ↦
    ((α ^ p.1 * star α ^ p.2) /
      (Real.sqrt (p.1.factorial : ℝ) * Real.sqrt (p.2.factorial : ℝ) : ℂ)) •
        traceClassRankOne (b p.1) (b p.2)
  have hT_summ : Summable T := Summable.of_norm <| by
    have hT_norm (p : ℕ × ℕ) : ‖T p‖ = (|r| ^ p.1 / Real.sqrt (p.1.factorial : ℝ)) *
        (|r| ^ p.2 / Real.sqrt (p.2.factorial : ℝ)) := by
      simp only [T, norm_smul, norm_div, norm_mul, norm_pow, norm_star,
        show ‖α‖ = |r| by simp [α, Complex.norm_exp], norm_traceClassRankOne,
        b.orthonormal.1, mul_one, Complex.norm_real, Real.norm_of_nonneg (Real.sqrt_nonneg _)]
      ring
    simp_rw [hT_norm]
    exact (summable_rpow_div_sqrt_factorial r).mul_of_nonneg (summable_rpow_div_sqrt_factorial r)
      (fun _ ↦ by positivity) (fun _ ↦ by positivity)
  have hT_sum : (∑' p : ℕ × ℕ, T p) = (Real.exp (r ^ 2) : ℂ) • coherentState b α := by
    apply TauCeti.OperatorGauge.Carrier.ext; refine clm_eq_of_inner_basis b fun m' n' ↦ ?_
    let φ : TraceClassEnd H →L[ℂ] ℂ :=
      (innerSL ℂ (b m')).comp ((ContinuousLinearMap.apply ℂ H (b n')).comp
        (TauCeti.OperatorGauge.Carrier.toContinuousLinearMapL _))
    have hφ (y : TraceClassEnd H) : φ y = ⟪b m', y.toContinuousLinearMap (b n')⟫_ℂ := by
      simp [φ]
    rw [← hφ, ← (φ.hasSum hT_summ.hasSum).tsum_eq]
    have hterm (p : ℕ × ℕ) : φ (T p) = if p = (m', n') then
        ⟪b m', ((Real.exp (r ^ 2) : ℂ) • coherentState b α).toContinuousLinearMap (b n')⟫_ℂ
      else 0 := by
      rw [hφ]
      by_cases hp : p = (m', n')
      · subst hp; simp only [↓reduceIte]
        have hα_norm : ‖α‖ ^ 2 = r ^ 2 := by simp [α, Complex.norm_exp]
        simp only [T, TauCeti.OperatorGauge.Carrier.toContinuousLinearMap_smul,
          toContinuousLinearMap_traceClassRankOne, toContinuousLinearMap_coherentState,
          smul_apply, rankOne_apply, inner_smul_right, inner_self_eq_norm_sq_to_K,
          b.orthonormal.1, ← inner_conj_symm (coherentVec b α) (b n'),
          inner_basis_coherentVec, hα_norm, map_mul, Complex.conj_ofReal, map_div₀, map_pow]
        have hexp : (Real.exp (r ^ 2) : ℂ) *
            ((Real.exp (-r ^ 2 / 2) : ℂ) * (Real.exp (-r ^ 2 / 2) : ℂ)) = 1 := by
          rw [← Complex.ofReal_mul, ← Complex.ofReal_mul, ← Real.exp_add, ← Real.exp_add,
            show r ^ 2 + (-r ^ 2 / 2 + -r ^ 2 / 2) = 0 by ring, Real.exp_zero, Complex.ofReal_one]
        rw [RCLike.star_def]
        trans 1 * ((α ^ m' * starRingEnd ℂ α ^ n') /
          (↑(Real.sqrt ↑m'.factorial) * ↑(Real.sqrt ↑n'.factorial))); · push_cast; ring
        rw [← hexp]; ring
      · rw [ite_eq_right_iff.mpr fun h ↦ (hp h).elim]
        simp only [T, TauCeti.OperatorGauge.Carrier.toContinuousLinearMap_smul,
          toContinuousLinearMap_traceClassRankOne, smul_apply, rankOne_apply,
          inner_smul_right]
        by_cases h1' : p.1 = m'
        · simp [b.orthonormal.2 (fun h ↦ hp (Prod.ext h1' h))]
        · simp [b.orthonormal.2 (Ne.symm h1')]
    simp_rw [hterm]; exact tsum_ite_eq (m', n') _
  have hsigma := (antidiagonalEquiv.hasSum_iff.2 hT_summ.hasSum).sigma fun k ↦
    hasSum_fintype (fun m : Finset.range (k + 1) ↦ T (antidiagonalEquiv ⟨k, m⟩))
  rw [hT_sum] at hsigma
  refine hsigma.congr_fun fun k ↦ ?_
  simp only [antidiagonalEquiv, Equiv.coe_fn_mk]
  rw [Finset.univ_eq_attach, Finset.sum_attach (Finset.range (k + 1)) (fun m ↦ T (m, k - m)),
    Finset.smul_sum]
  refine Finset.sum_congr rfl fun m hm ↦ ?_
  have hmk : m ≤ k := Nat.lt_succ_iff.1 (Finset.mem_range.1 hm)
  simp only [T, smul_smul]; congr 1
  have hα_pow1 : α ^ m = (r : ℂ) ^ m * Complex.exp (((m : ℤ) * (θ : ℂ)) * Complex.I) := by
    simp only [α, mul_pow, ← Complex.exp_nat_mul]; congr 2; push_cast; ring
  have hα_pow2 : star α ^ (k - m) =
      (r : ℂ) ^ (k - m) * Complex.exp ((-((k - m : ℕ) : ℤ) * (θ : ℂ)) * Complex.I) := by
    have hstar : star α = (r : ℂ) * Complex.exp (-(θ : ℂ) * Complex.I) := by
      dsimp only [α]
      rw [RCLike.star_def, map_mul, Complex.conj_ofReal, ← Complex.exp_conj, map_mul,
        Complex.conj_ofReal, Complex.conj_I]; ring_nf
    simp only [hstar, mul_pow, ← Complex.exp_nat_mul]; congr 2; push_cast; ring
  rw [hα_pow1, hα_pow2, ← Complex.ofReal_mul, ← Real.sqrt_mul (Nat.cast_nonneg _),
    show (r : ℂ) ^ k = (r : ℂ) ^ m * (r : ℂ) ^ (k - m) by rw [← pow_add, Nat.add_sub_of_le hmk],
    ← show Complex.exp (((m : ℤ) * (θ : ℂ)) * Complex.I) *
        Complex.exp ((-((k - m : ℕ) : ℤ) * (θ : ℂ)) * Complex.I) =
      Complex.exp ((((2 * (m : ℤ) - (k : ℤ)) : ℂ) * (θ : ℂ)) * Complex.I) by
        rw [← Complex.exp_add]; congr 1; rw [Int.ofNat_sub hmk]; push_cast; ring]
  ring

/-- Singular-value (Schmidt) expansion of a trace-class operator in trace norm. -/
theorem exists_schmidt_traceClass (x : TraceClassEnd H) :
    ∃ (ι : Type u) (e f : ι → H) (σ : ι → ℝ),
      Orthonormal ℂ e ∧ Orthonormal ℂ f ∧ (∀ i, 0 ≤ σ i) ∧ Summable σ ∧
      (∑' i : ι, σ i) = ‖x‖ ∧
      HasSum (fun i : ι ↦ (σ i : ℂ) • traceClassRankOne (f i) (e i)) x := by
  have hfin : x.toContinuousLinearMap.nuclearENorm ≠ ∞ := by
    simpa [TauCeti.OperatorGauge.mem_finiteSubmodule,
      TauCeti.OperatorIdealFamily.operatorGauge_apply,
      TauCeti.OperatorIdealFamily.gauge_traceClass, lt_top_iff_ne_top] using x.mem_finiteSubmodule
  obtain ⟨ι, e, f, σ, _, he, hf, hσ_pos, hσ_null, hT_sum, hsing⟩ :=
    (x.toContinuousLinearMap.isCompactOperator_of_nuclearENorm_ne_top
      hfin).exists_orthonormal_hasSum_rankOne
  have hσ₀ (i : ι) : 0 ≤ σ i := (hσ_pos i).le
  have hsing_nn : Summable x.toContinuousLinearMap.singularValue :=
    (x.toContinuousLinearMap.nuclearENorm_ne_top_iff_summable).1 hfin
  have hσ_sum : Summable σ :=
    (TauCeti.summable_decreasingRearrangement_iff hσ₀ hσ_null).1
      ((NNReal.summable_coe.2 hsing_nn).congr hsing)
  have htsum_σ : (∑' i : ι, σ i) = ‖x‖ := by
    rw [← TauCeti.tsum_decreasingRearrangement hσ₀ hσ_null]
    simp_rw [← hsing]
    rw [TauCeti.OperatorGauge.Carrier.norm_def, TauCeti.OperatorIdealFamily.operatorGauge_apply,
      TauCeti.OperatorIdealFamily.gauge_traceClass, ContinuousLinearMap.nuclearENorm_def,
      ENNReal.tsum_coe_eq hsing_nn.hasSum, ENNReal.coe_toReal, NNReal.coe_tsum]
  have hsumm_tc : Summable fun i : ι ↦ (σ i : ℂ) • traceClassRankOne (f i) (e i) :=
    .of_norm_bounded hσ_sum fun i ↦ by
      rw [norm_smul, Complex.norm_real, Real.norm_of_nonneg (hσ₀ i),
        norm_traceClassRankOne, hf.1 i, he.1 i, mul_one, mul_one]
  have hx_eq : x = ∑' i : ι, (σ i : ℂ) • traceClassRankOne (f i) (e i) := by
    apply TauCeti.OperatorGauge.Carrier.ext
    have hclm : HasSum (fun i : ι ↦ (σ i : ℂ) • rankOne ℂ (f i) (e i))
        (∑' i : ι, (σ i : ℂ) • traceClassRankOne (f i) (e i)).toContinuousLinearMap := by
      simpa using (TauCeti.OperatorGauge.Carrier.toContinuousLinearMapL _).hasSum hsumm_tc.hasSum
    exact hT_sum.unique hclm
  exact ⟨ι, e, f, σ, he, hf, hσ₀, hσ_sum, htsum_σ, hx_eq ▸ hsumm_tc.hasSum⟩

private lemma hasSum_traceClassRankOne_basis_left (b : HilbertBasis ℕ ℂ H) (u : H) (n : ℕ) :
    HasSum (fun m : ℕ ↦ ⟪b m, u⟫_ℂ • traceClassRankOne (b m) (b n))
      (traceClassRankOne u (b n)) := by
  rw [HasSum, Metric.tendsto_nhds]; intro ε hε
  refine (Metric.tendsto_nhds.1 (b.hasSum_repr u) ε hε).mono fun s hs ↦ ?_
  have hsum_eq : (∑ m ∈ s, ⟪b m, u⟫_ℂ • traceClassRankOne (b m) (b n)) =
      traceClassRankOne (∑ m ∈ s, ⟪b m, u⟫_ℂ • b m) (b n) := by
    apply TauCeti.OperatorGauge.Carrier.ext; ext x
    rw [← TauCeti.OperatorGauge.Carrier.toContinuousLinearMapL_apply, map_sum, sum_apply]
    simp [toContinuousLinearMap_traceClassRankOne, rankOne_apply, smul_smul]
  rw [hsum_eq, dist_eq_norm]
  refine (norm_traceClassRankOne_sub_le _ _ _ _).trans_lt ?_
  simpa [b.orthonormal.1 n, b.repr_apply_apply, dist_eq_norm] using hs

private lemma hasSum_traceClassRankOne_basis_right (b : HilbertBasis ℕ ℂ H) (u v : H) :
    HasSum (fun n : ℕ ↦ star ⟪b n, v⟫_ℂ • traceClassRankOne u (b n))
      (traceClassRankOne u v) := by
  rw [HasSum, Metric.tendsto_nhds]; intro ε hε
  by_cases hu0 : u = 0
  · subst hu0; simp [show ∀ w : H, traceClassRankOne (0 : H) w = 0 from
      fun w ↦ TauCeti.OperatorGauge.Carrier.ext (by ext x; simp), hε]
  · have hu_pos : 0 < ‖u‖ := norm_pos_iff.2 hu0
    refine (Metric.tendsto_nhds.1 (b.hasSum_repr v) (ε / ‖u‖) (div_pos hε hu_pos)).mono
      fun s hs ↦ ?_
    have hsum_eq : (∑ n ∈ s, star ⟪b n, v⟫_ℂ • traceClassRankOne u (b n)) =
        traceClassRankOne u (∑ n ∈ s, ⟪b n, v⟫_ℂ • b n) := by
      apply TauCeti.OperatorGauge.Carrier.ext; ext x
      rw [← TauCeti.OperatorGauge.Carrier.toContinuousLinearMapL_apply, map_sum, sum_apply]
      simp [toContinuousLinearMap_traceClassRankOne, rankOne_apply, smul_smul]
    rw [hsum_eq, dist_eq_norm]
    refine (norm_traceClassRankOne_sub_le _ _ _ _).trans_lt ?_
    simpa [b.repr_apply_apply, dist_eq_norm] using
      (mul_lt_mul_of_pos_left hs hu_pos).trans_eq (mul_div_cancel₀ ε hu_pos.ne')

private lemma mem_topologicalClosure_of_hasSum (K : Submodule ℂ (TraceClassEnd H))
    {ι : Type*} {f : ι → TraceClassEnd H} {y : TraceClassEnd H}
    (hf : ∀ i, f i ∈ K.topologicalClosure) (hy : HasSum f y) : y ∈ K.topologicalClosure :=
  K.isClosed_topologicalClosure.mem_of_tendsto hy
    (Eventually.of_forall fun _s ↦ sum_mem fun i _ ↦ hf i)

/-- The linear span of the basis rank-one operators `{|b m⟩⟨b n| | m, n ∈ ℕ}` is dense in
`TraceClassEnd H`. -/
theorem dense_span_traceClassRankOne_basis (b : HilbertBasis ℕ ℂ H) :
    Dense (Submodule.span ℂ
      {x : TraceClassEnd H | ∃ m n : ℕ, x = traceClassRankOne (b m) (b n)} :
        Set (TraceClassEnd H)) := by
  let K := Submodule.span ℂ
    {x : TraceClassEnd H | ∃ m n : ℕ, x = traceClassRankOne (b m) (b n)}
  rw [Submodule.dense_iff_topologicalClosure_eq_top, eq_top_iff]
  have hrk_left (u : H) (n : ℕ) : traceClassRankOne u (b n) ∈ K.topologicalClosure :=
    mem_topologicalClosure_of_hasSum K (fun m ↦ K.topologicalClosure.smul_mem _
      (K.le_topologicalClosure (Submodule.subset_span ⟨m, n, rfl⟩)))
      (hasSum_traceClassRankOne_basis_left b u n)
  have hrk (u v : H) : traceClassRankOne u v ∈ K.topologicalClosure :=
    mem_topologicalClosure_of_hasSum K (fun n ↦ K.topologicalClosure.smul_mem _ (hrk_left u n))
      (hasSum_traceClassRankOne_basis_right b u v)
  intro x _
  obtain ⟨ι, e, f, σ, _, _, _, _, _, hhas⟩ := exists_schmidt_traceClass x
  exact mem_topologicalClosure_of_hasSum K
    (fun i ↦ K.topologicalClosure.smul_mem _ (hrk (f i) (e i))) hhas

/-- Coherent-state uniqueness: any two bounded `ℂ`-linear maps from `TraceClassEnd H` into
a normed `ℂ`-vector space `E` that agree on all coherent states `coherentState b α` (`α : ℂ`) are
equal everywhere. -/
theorem ext_of_coherentState (b : HilbertBasis ℕ ℂ H)
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    {Φ₁ Φ₂ : TraceClassEnd H →L[ℂ] E}
    (h : ∀ α : ℂ, Φ₁ (coherentState b α) = Φ₂ (coherentState b α)) :
    Φ₁ = Φ₂ := by
  refine ContinuousLinearMap.ext_on (dense_span_traceClassRankOne_basis b) ?_
  rintro _ ⟨m, n, rfl⟩
  rw [← sub_eq_zero]
  let Δ : TraceClassEnd H →L[ℂ] E := Φ₁ - Φ₂
  change Δ (traceClassRankOne (b m) (b n)) = 0
  let k : ℕ := m + n
  have hcoeff_zero (θ : ℝ) :
      (∑ i ∈ Finset.range (k + 1),
        (Complex.exp ((((2 * (i : ℤ) - (k : ℤ)) : ℂ) * (θ : ℂ)) * Complex.I) /
          (Real.sqrt (i.factorial * (k - i).factorial : ℝ) : ℂ)) •
            Δ (traceClassRankOne (b i) (b (k - i)))) = 0 := by
    let a : ℕ → E := fun l ↦
      ∑ i ∈ Finset.range (l + 1),
        (Complex.exp ((((2 * (i : ℤ) - (l : ℤ)) : ℂ) * (θ : ℂ)) * Complex.I) /
          (Real.sqrt (i.factorial * (l - i).factorial : ℝ) : ℂ)) •
            Δ (traceClassRankOne (b i) (b (l - i)))
    have ha_norm : Summable fun l : ℕ ↦ ‖a l‖ := by
      let g : ℕ → ℝ := fun l ↦ ∑ i ∈ Finset.range (l + 1),
        (Real.sqrt (i.factorial : ℝ))⁻¹ * (Real.sqrt ((l - i).factorial : ℝ))⁻¹
      have hg_summ : Summable g := by
        have hprod := summable_inv_sqrt_factorial.mul_of_nonneg summable_inv_sqrt_factorial
          (fun _ ↦ inv_nonneg.2 (Real.sqrt_nonneg _)) (fun _ ↦ inv_nonneg.2 (Real.sqrt_nonneg _))
        refine (((antidiagonalEquiv.hasSum_iff.2 hprod.hasSum).sigma
          fun l ↦ hasSum_fintype _).summable).congr fun l ↦ ?_
        simp only [Function.comp_apply, antidiagonalEquiv, Equiv.coe_fn_mk]
        rw [Finset.univ_eq_attach, Finset.sum_attach (Finset.range (l + 1)) fun i ↦
          (Real.sqrt (i.factorial : ℝ))⁻¹ * (Real.sqrt ((l - i).factorial : ℝ))⁻¹]
      refine (hg_summ.mul_left ‖Δ‖).of_nonneg_of_le (fun _ ↦ norm_nonneg _) fun l ↦ ?_
      refine (norm_sum_le _ _).trans ((Finset.sum_le_sum fun i _ ↦ ?_).trans_eq
        (Finset.mul_sum _ _ _).symm)
      have hnorm_exp :
          ‖Complex.exp ((((2 * (i : ℤ) - (l : ℤ)) : ℂ) * (θ : ℂ)) * Complex.I)‖ = 1 := by
        rw [show (((2 * (i : ℤ) - (l : ℤ)) : ℂ) * (θ : ℂ)) * Complex.I =
          ((((2 * (i : ℤ) - (l : ℤ)) : ℝ) * θ : ℝ) : ℂ) * Complex.I by push_cast; ring,
          Complex.norm_exp_ofReal_mul_I]
      have hnorm_rk : ‖Δ (traceClassRankOne (b i) (b (l - i)))‖ ≤ ‖Δ‖ :=
        (Δ.le_opNorm _).trans_eq (by rw [norm_traceClassRankOne, b.orthonormal.1 i,
          b.orthonormal.1 (l - i), mul_one, mul_one])
      rw [norm_smul, norm_div, hnorm_exp, Complex.norm_real,
        Real.norm_of_nonneg (Real.sqrt_nonneg _), Real.sqrt_mul (Nat.cast_nonneg _),
        one_div, mul_inv]
      exact (mul_le_mul_of_nonneg_left hnorm_rk (by positivity)).trans_eq (mul_comm _ _)
    have ha_sum (r : ℝ) (_hr : |r| ≤ 1) : HasSum (fun l : ℕ ↦ (r : ℂ) ^ l • a l) 0 := by
      have h1 : HasSum (fun l : ℕ ↦ (r : ℂ) ^ l • a l)
          (Δ ((Real.exp (r ^ 2) : ℂ) •
            coherentState b ((r : ℂ) * Complex.exp ((θ : ℂ) * Complex.I)))) :=
        (Δ.hasSum (coherentState_antidiagonal_hasSum b r θ)).congr_fun fun l ↦
          Eq.symm (by dsimp only [a]; simp only [map_smul, map_sum])
      simpa [Δ, sub_eq_zero.2 (h _)] using h1
    exact taylor_coeff_eq_zero_of_hasSum ha_norm ha_sum k
  let N : ℕ := 2 * k + 3
  let ω : ℂ := Complex.exp (2 * Real.pi * Complex.I / (N : ℂ))
  have hsum_fourier :
      (∑ j ∈ Finset.range N,
        ω ^ (-(2 * (m : ℤ) - (k : ℤ)) * (j : ℤ)) •
          (∑ i ∈ Finset.range (k + 1),
            (Complex.exp ((((2 * (i : ℤ) - (k : ℤ)) : ℂ) *
              ((2 * Real.pi * (j : ℝ) / (N : ℝ) : ℝ) : ℂ)) * Complex.I) /
                (Real.sqrt (i.factorial * (k - i).factorial : ℝ) : ℂ)) •
                  Δ (traceClassRankOne (b i) (b (k - i))))) = 0 :=
    Finset.sum_eq_zero fun j _ ↦ by rw [hcoeff_zero, smul_zero]
  simp_rw [Finset.smul_sum] at hsum_fourier
  rw [Finset.sum_comm] at hsum_fourier
  have hm_lt : m < k + 1 := Nat.lt_succ_of_le (Nat.le_add_right m n)
  have horth_sum :
      (∑ i ∈ Finset.range (k + 1),
        ((if i = m then (N : ℂ) else 0) /
          (Real.sqrt (i.factorial * (k - i).factorial : ℝ) : ℂ)) •
            Δ (traceClassRankOne (b i) (b (k - i)))) = 0 := by
    rw [← hsum_fourier]
    refine Finset.sum_congr rfl fun i hi ↦ ?_
    rw [← roots_of_unity_orthogonality k i m (Finset.mem_range.1 hi) hm_lt, Finset.sum_div,
      Finset.sum_smul]
    exact Finset.sum_congr rfl fun j _ ↦ by rw [smul_smul, mul_div_assoc]
  rw [Finset.sum_eq_single m (fun i _ him ↦ by simp [him])
    (fun hm_not ↦ (hm_not (Finset.mem_range.2 hm_lt)).elim)] at horth_sum
  simp only [↓reduceIte] at horth_sum
  rw [Nat.add_sub_cancel_left m n] at horth_sum
  exact (smul_eq_zero.1 horth_sum).resolve_left (div_ne_zero (Nat.cast_ne_zero.2 (by omega))
    (Complex.ofReal_ne_zero.2 (Real.sqrt_pos.2 (mul_pos (Nat.cast_pos.2 (Nat.factorial_pos _))
      (Nat.cast_pos.2 (Nat.factorial_pos _)))).ne'))

end TraceClassPureDistanceAndDensity

section CoherentResolution

open MeasureTheory

private lemma intervalIntegral_exp_int_mul_I (k : ℤ) :
    ∫ θ in (-Real.pi)..Real.pi, Complex.exp ((k : ℂ) * (θ : ℂ) * Complex.I) =
      if k = 0 then (2 * Real.pi : ℂ) else 0 := by
  by_cases hk : k = 0
  · subst hk; simp [Complex.real_smul, two_mul]
  · let c : ℂ := (k : ℂ) * Complex.I
    have hc : c ≠ 0 := mul_ne_zero (Int.cast_ne_zero.2 hk) Complex.I_ne_zero
    have hd (θ : ℝ) (_ : θ ∈ Set.uIcc (-Real.pi) Real.pi) : HasDerivAt (fun x : ℝ ↦
        c⁻¹ * Complex.exp (c * (x : ℂ))) (Complex.exp ((k : ℂ) * (θ : ℂ) * Complex.I)) θ := by
      refine (((Complex.ofRealCLM.hasDerivAt (x := θ)).const_mul c).cexp.const_mul
        c⁻¹).congr_deriv ?_
      simp only [Complex.ofRealCLM_apply, Complex.ofReal_one, mul_one, c]
      rw [mul_comm (Complex.exp _), ← mul_assoc, inv_mul_cancel₀ hc, one_mul]; ring_nf
    rw [ite_eq_right_iff.mpr fun h ↦ (hk h).elim, intervalIntegral.integral_eq_sub_of_hasDerivAt hd
      ((by fun_prop : Continuous fun θ : ℝ ↦
        Complex.exp ((k : ℂ) * (θ : ℂ) * Complex.I)).intervalIntegrable _ _), sub_eq_zero]
    congr 1; rw [← div_eq_one_iff_eq (Complex.exp_ne_zero _), ← Complex.exp_sub]
    convert Complex.exp_int_mul_two_pi_mul_I k using 2; dsimp only [c]; push_cast; ring

private def radialWeight (n : ℕ) (R : ℝ) : ℝ :=
  ∫ r in (0 : ℝ)..R, (2 / (n.factorial : ℝ)) * r ^ (2 * n + 1) * Real.exp (-r ^ 2)

private lemma radialWeight_le_one_and_tendsto (n : ℕ) :
    (∀ R : ℝ, radialWeight n R ≤ 1) ∧ Tendsto (radialWeight n) atTop (𝓝 1) := by
  let f : ℕ → ℝ → ℝ := fun m r ↦ (2 / (m.factorial : ℝ)) * r ^ (2 * m + 1) * Real.exp (-r ^ 2)
  have hint (m : ℕ) (R : ℝ) : IntervalIntegrable (f m) volume 0 R :=
    (by fun_prop : Continuous (f m)).intervalIntegrable 0 R
  have hsq : Tendsto (fun R : ℝ ↦ R ^ 2) atTop atTop := tendsto_pow_atTop (by omega)
  induction n with
  | zero =>
    have h0 (R : ℝ) : radialWeight 0 R = 1 - Real.exp (-R ^ 2) := by
      have hd (r : ℝ) (_ : r ∈ Set.uIcc 0 R) :
          HasDerivAt (fun x : ℝ ↦ -Real.exp (-x ^ 2)) (f 0 r) r := by
        convert ((hasDerivAt_pow 2 r).fun_neg.exp.fun_neg).congr_deriv ?_
        dsimp only [f]; simp [Nat.factorial]; ring
      rw [radialWeight, intervalIntegral.integral_eq_sub_of_hasDerivAt hd (hint 0 R)]; simp; ring
    have ht : Tendsto (fun R : ℝ ↦ 1 - Real.exp (-R ^ 2)) atTop (𝓝 1) := by
      simpa using tendsto_const_nhds.sub
        (Real.tendsto_exp_atBot.comp (tendsto_neg_atTop_atBot.comp hsq))
    exact ⟨fun R ↦ by rw [h0]; linarith [Real.exp_pos (-R ^ 2)], ht.congr fun R ↦ (h0 R).symm⟩
  | succ n ih =>
    let G : ℝ → ℝ := fun r ↦ -(r ^ (2 * (n + 1)) * Real.exp (-r ^ 2)) / ((n + 1).factorial : ℝ)
    have hsucc (R : ℝ) : radialWeight (n + 1) R = radialWeight n R + G R := by
      have hd (r : ℝ) (_ : r ∈ Set.uIcc 0 R) : HasDerivAt G (f (n + 1) r - f n r) r := by
        refine (((hasDerivAt_pow (2 * (n + 1)) r).fun_mul
          (hasDerivAt_pow 2 r).fun_neg.exp).fun_neg.div_const _).congr_deriv ?_
        have hn1 : (n : ℝ) + 1 ≠ 0 := by positivity
        dsimp only [f]; rw [Nat.factorial_succ, Nat.cast_mul, Nat.cast_add, Nat.cast_one]
        field_simp [hn1]; norm_num; rw [show 2 * (n + 1) - 1 = 2 * n + 1 by omega,
          show r ^ (2 * (n + 1) + 1) = r ^ (2 * (n + 1)) * r by rw [pow_succ]]; ring
      have heq := intervalIntegral.integral_eq_sub_of_hasDerivAt hd ((hint _ R).sub (hint n R))
      rw [intervalIntegral.integral_sub (hint _ R) (hint n R)] at heq
      change radialWeight (n + 1) R - radialWeight n R = G R - G 0 at heq; simp [G] at heq; linarith
    have hpow : Tendsto (fun R : ℝ ↦ R ^ (2 * (n + 1)) * Real.exp (-R ^ 2)) atTop (𝓝 0) :=
      ((Real.tendsto_pow_mul_exp_neg_atTop_nhds_zero (n + 1)).comp hsq).congr fun R ↦ by
        dsimp; rw [← pow_mul]
    have ht : Tendsto (fun R : ℝ ↦ radialWeight n R + G R) atTop (𝓝 1) := by
      simpa [G] using ih.2.add (hpow.neg.div_const ((n + 1).factorial : ℝ))
    have hG (R : ℝ) : G R ≤ 0 := div_nonpos_of_nonpos_of_nonneg (neg_nonpos.2
      (mul_nonneg (Even.pow_nonneg (even_two_mul _) R) (Real.exp_nonneg _))) (Nat.cast_nonneg _)
    exact ⟨fun R ↦ by linarith [hsucc R, ih.1 R, hG R], ht.congr fun R ↦ (hsucc R).symm⟩

private lemma setIntegral_closedBall_basis_coherentVec (b : HilbertBasis ℕ ℂ H) (m n : ℕ)
    {R : ℝ} (hR : 0 ≤ R) :
    ∫ α in Metric.closedBall (0 : ℂ) R, ⟪b m, coherentVec b α⟫_ℂ * ⟪coherentVec b α, b n⟫_ℂ =
      if m = n then ((Real.pi * radialWeight n R : ℝ) : ℂ) else 0 := by
  rw [show Metric.closedBall (0 : ℂ) R = {z : ℂ | 0 ≤ ‖z - 0‖ ∧ ‖z - 0‖ ≤ R} by
      ext z; simp [Metric.mem_closedBall, dist_eq_norm, norm_nonneg],
    TauCeti.integral_annulus_eq_integral_circleMap le_rfl hR (((continuous_const.inner
      (continuous_coherentVec b)).mul
        ((continuous_coherentVec b).inner continuous_const)).continuousOn)]
  have hslice (r θ : ℝ) :
      ⟪b m, coherentVec b (circleMap 0 r θ)⟫_ℂ * ⟪coherentVec b (circleMap 0 r θ), b n⟫_ℂ =
        ((Real.exp (-r ^ 2) * r ^ (m + n) / (Real.sqrt (m.factorial : ℝ) *
          Real.sqrt (n.factorial : ℝ)) : ℝ) : ℂ) *
          Complex.exp ((((m : ℤ) - (n : ℤ) : ℤ) : ℂ) * (θ : ℂ) * Complex.I) := by
    rw [← inner_conj_symm (coherentVec b (circleMap 0 r θ)) (b n), inner_basis_coherentVec,
      inner_basis_coherentVec, show ‖circleMap (0 : ℂ) r θ‖ ^ 2 = r ^ 2 by
        rw [circleMap_zero]; simp [Complex.norm_exp, sq_abs], circleMap_zero]
    simp only [map_mul, Complex.conj_ofReal, Complex.conj_natCast, map_div₀, map_pow,
      ← Complex.exp_conj, Complex.conj_I, mul_pow, ← Complex.exp_nat_mul]; push_cast
    have hE : Complex.exp (-(r : ℂ) ^ 2 / 2) * Complex.exp (-(r : ℂ) ^ 2 / 2) =
        Complex.exp (-(r : ℂ) ^ 2) := by rw [← Complex.exp_add]; ring_nf
    have hΘ : Complex.exp ((m : ℂ) * ((θ : ℂ) * Complex.I)) *
        Complex.exp ((n : ℂ) * ((θ : ℂ) * -Complex.I)) =
        Complex.exp (((m : ℂ) - (n : ℂ)) * (θ : ℂ) * Complex.I) := by
      rw [← Complex.exp_add]; congr 1; ring
    rw [pow_add, ← hE, ← hΘ]; ring
  simp_rw [hslice, intervalIntegral.integral_const_mul,
    intervalIntegral_exp_int_mul_I ((m : ℤ) - (n : ℤ)), sub_eq_zero, Int.ofNat_inj]
  by_cases hmn : m = n
  · subst hmn; simp only [↓reduceIte]
    simp_rw [show ∀ r : ℝ, r • (((Real.exp (-r ^ 2) * r ^ (m + m) / (Real.sqrt (m.factorial : ℝ) *
        Real.sqrt (m.factorial : ℝ)) : ℝ) : ℂ) * (2 * Real.pi : ℂ)) = ((Real.pi * ((2 /
          (m.factorial : ℝ)) * r ^ (2 * m + 1) * Real.exp (-r ^ 2)) : ℝ) : ℂ) from fun r ↦ by
        rw [Complex.real_smul, Real.mul_self_sqrt (Nat.cast_nonneg _), show m + m = 2 * m by omega]
        push_cast; rw [pow_succ]; ring,
      intervalIntegral.integral_ofReal, intervalIntegral.integral_const_mul, radialWeight]
  · simp [hmn]

private lemma setIntegral_closedBall_finset_norm_sq (b : HilbertBasis ℕ ℂ H) (s : Finset ℕ)
    (c : ℕ → ℂ) {R : ℝ} (hR : 0 ≤ R) :
    ∫ α in Metric.closedBall (0 : ℂ) R, ‖⟪coherentVec b α, ∑ n ∈ s, c n • b n⟫_ℂ‖ ^ 2 =
      Real.pi * ∑ n ∈ s, radialWeight n R * ‖c n‖ ^ 2 := by
  let g : ℕ → ℕ → ℂ → ℂ := fun m n α ↦
    (star (c m) * c n) * (⟪b m, coherentVec b α⟫_ℂ * ⟪coherentVec b α, b n⟫_ℂ)
  have hg (m n : ℕ) : IntegrableOn (g m n) (Metric.closedBall (0 : ℂ) R) :=
    ((continuous_const.mul ((continuous_const.inner (continuous_coherentVec b)).mul
      ((continuous_coherentVec b).inner continuous_const))).continuousOn).integrableOn_compact
      (isCompact_closedBall 0 R)
  have hrew (α : ℂ) : ‖⟪coherentVec b α, ∑ n ∈ s, c n • b n⟫_ℂ‖ ^ 2 =
      Complex.reCLM (∑ m ∈ s, ∑ n ∈ s, g m n α) := by
    refine (Complex.ofReal_re _).symm.trans (congrArg Complex.re ?_)
    rw [Complex.ofReal_pow, ← Complex.mul_conj', mul_comm, inner_conj_symm]
    simp only [sum_inner, inner_sum, inner_smul_left, inner_smul_right, Finset.sum_mul_sum, g,
      RCLike.star_def]
    exact Finset.sum_congr rfl fun m _ ↦ Finset.sum_congr rfl fun n _ ↦ by ring
  simp_rw [hrew]; rw [Complex.reCLM.integral_comp_comm
      (integrable_finsetSum s fun m _ ↦ integrable_finsetSum s fun n _ ↦ hg m n),
    Complex.reCLM_apply, integral_finsetSum s fun m _ ↦ integrable_finsetSum s fun n _ ↦ hg m n,
    ← Complex.ofReal_re (Real.pi * _)]
  congr 1; trans ∑ m ∈ s, ∑ n ∈ s, (star (c m) * c n) *
      if m = n then ((Real.pi * radialWeight n R : ℝ) : ℂ) else 0
  · exact Finset.sum_congr rfl fun m _ ↦ (integral_finsetSum s fun n _ ↦ hg m n).trans
      (Finset.sum_congr rfl fun n _ ↦ by
        rw [integral_const_mul, setIntegral_closedBall_basis_coherentVec b m n hR])
  · simp_rw [mul_ite, mul_zero]
    rw [Finset.sum_congr rfl fun m hm ↦ Finset.sum_ite_eq_of_mem s m _ hm]
    push_cast; rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun m _ ↦ ?_
    rw [RCLike.star_def, mul_comm (starRingEnd ℂ (c m)), Complex.mul_conj']; ring

private lemma integrable_and_integral_norm_sq_le (b : HilbertBasis ℕ ℂ H) (v : H) :
    Integrable (fun α : ℂ ↦ ‖⟪coherentVec b α, v⟫_ℂ‖ ^ 2) ∧
      ∫ α : ℂ, ‖⟪coherentVec b α, v⟫_ℂ‖ ^ 2 ≤ Real.pi * ‖v‖ ^ 2 := by
  let f : ℂ → ℝ := fun α ↦ ‖⟪coherentVec b α, v⟫_ℂ‖ ^ 2
  have hf_cont : Continuous f := ((continuous_coherentVec b).inner continuous_const).norm.pow 2
  have hball (R : ℝ) (hR : 0 ≤ R) :
      ∫ α in Metric.closedBall (0 : ℂ) R, f α ≤ Real.pi * ‖v‖ ^ 2 := by
    let uN : ℕ → H := fun N ↦ ∑ n ∈ Finset.range N, ⟪b n, v⟫_ℂ • b n
    let F : ℕ → ℂ → ℝ := fun N α ↦ ‖⟪coherentVec b α, uN N⟫_ℂ‖ ^ 2
    have huN_norm (N : ℕ) : ‖uN N‖ ≤ ‖v‖ := by
      have hsq : ‖uN N‖ ^ 2 = ∑ n ∈ Finset.range N, ‖⟪b n, v⟫_ℂ‖ ^ 2 := by
        rw [norm_sq_eq_re_inner (𝕜 := ℂ), RCLike.re_to_complex, b.orthonormal.inner_sum,
          Complex.re_sum]
        simp_rw [← Complex.normSq_eq_conj_mul_self, Complex.ofReal_re, Complex.normSq_eq_norm_sq]
      nlinarith [b.orthonormal.sum_inner_products_le (s := Finset.range N) v, norm_nonneg v,
        norm_nonneg (uN N)]
    have hlim := tendsto_integral_of_dominated_convergence (F := F) (fun _ ↦ ‖v‖ ^ 2)
      (fun N ↦
        (((continuous_coherentVec b).inner continuous_const).norm.pow 2).aestronglyMeasurable)
      (continuousOn_const.integrableOn_compact (μ := volume) (isCompact_closedBall (0 : ℂ) R))
      (fun N ↦ ae_of_all _ fun α ↦ by
        dsimp only [F]; rw [Real.norm_of_nonneg (sq_nonneg _), ← one_mul ‖v‖, ← norm_coherentVec b]
        exact pow_le_pow_left₀ (norm_nonneg _) ((norm_inner_le_norm _ _).trans
          (mul_le_mul_of_nonneg_left (huN_norm N) (norm_nonneg _))) 2)
      (ae_of_all _ fun α ↦
        (((continuous_const.inner continuous_id).norm.pow 2).continuousAt.tendsto).comp
          (by simpa [uN, b.repr_apply_apply] using (b.hasSum_repr v).tendsto_sum_nat))
    refine le_of_tendsto hlim (Eventually.of_forall fun N ↦ ?_)
    rw [show ∫ α in Metric.closedBall (0 : ℂ) R, F N α = Real.pi * ∑ n ∈ Finset.range N,
      radialWeight n R * ‖⟪b n, v⟫_ℂ‖ ^ 2 from setIntegral_closedBall_finset_norm_sq b _ _ hR]
    exact mul_le_mul_of_nonneg_left ((Finset.sum_le_sum fun n _ ↦ mul_le_of_le_one_left
      (sq_nonneg _) ((radialWeight_le_one_and_tendsto n).1 R)).trans
      (b.orthonormal.sum_inner_products_le v)) Real.pi_pos.le
  have hlint : ∫⁻ α : ℂ, ENNReal.ofReal (f α) ≤ ENNReal.ofReal (Real.pi * ‖v‖ ^ 2) := by
    have hsup : (fun α ↦ ENNReal.ofReal (f α)) = fun α ↦
        ⨆ k : ℕ, (Metric.closedBall 0 (k : ℝ)).indicator (fun x ↦ ENNReal.ofReal (f x)) α :=
      funext fun α ↦ by
        obtain ⟨k, hk⟩ := exists_nat_ge ‖α‖
        exact le_antisymm (le_iSup_of_le k (by simp [dist_zero_right, hk]))
          (iSup_le fun _ ↦ Set.indicator_le_self _ _ _)
    rw [hsup, lintegral_iSup (fun k ↦ (hf_cont.measurable.ennreal_ofReal).indicator
        measurableSet_closedBall) fun _ _ hk ↦ Set.indicator_le_indicator_of_subset
        (Metric.closedBall_subset_closedBall (Nat.cast_le.2 hk)) (fun _ ↦ zero_le)]
    refine iSup_le fun k ↦ ?_
    rw [lintegral_indicator measurableSet_closedBall, ← ofReal_integral_eq_lintegral_ofReal
      (hf_cont.continuousOn.integrableOn_compact (isCompact_closedBall 0 (k : ℝ)))
      (ae_of_all _ fun _ ↦ sq_nonneg _)]
    exact ENNReal.ofReal_le_ofReal (hball k (Nat.cast_nonneg k))
  refine ⟨⟨hf_cont.aestronglyMeasurable, ?_⟩, ?_⟩
  · rw [HasFiniteIntegral, show (fun α ↦ ‖f α‖ₑ) = fun α ↦ ENNReal.ofReal (f α) from funext fun α ↦
      by rw [Real.eNorm_eq_ofReal_abs, abs_of_nonneg (sq_nonneg _)]]
    exact hlint.trans_lt ENNReal.ofReal_lt_top
  · rw [integral_eq_lintegral_of_nonneg_ae (ae_of_all _ fun _ ↦ sq_nonneg _)
      hf_cont.aestronglyMeasurable]
    exact (ENNReal.toReal_mono ENNReal.ofReal_ne_top hlint).trans_eq
      (ENNReal.toReal_ofReal (mul_nonneg Real.pi_pos.le (sq_nonneg _)))

/-- Integrability of the coherent-state matrix element `α ↦ ⟪ψ, |α⟩⟫ * ⟪|α⟩, φ⟫` over `ℂ`. -/
theorem integrable_inner_coherentVec_mul_inner (b : HilbertBasis ℕ ℂ H) (ψ φ : H) :
    Integrable (fun α : ℂ ↦ ⟪ψ, coherentVec b α⟫_ℂ * ⟪coherentVec b α, φ⟫_ℂ) := by
  refine (((integrable_and_integral_norm_sq_le b ψ).1.add
    (integrable_and_integral_norm_sq_le b φ).1).div_const 2).mono'
    ((continuous_const.inner (continuous_coherentVec b)).mul
      ((continuous_coherentVec b).inner continuous_const)).aestronglyMeasurable
    (ae_of_all _ fun α ↦ ?_)
  rw [norm_mul, norm_inner_symm ψ (coherentVec b α)]; dsimp only [Pi.add_apply]
  nlinarith [sq_nonneg (‖⟪coherentVec b α, ψ⟫_ℂ‖ - ‖⟪coherentVec b α, φ⟫_ℂ‖)]

private lemma integrableOn_closedBall_coherentState (b : HilbertBasis ℕ ℂ H) (R : ℝ) (v : H) :
    IntegrableOn (fun α : ℂ ↦ ⟪coherentVec b α, v⟫_ℂ • coherentVec b α)
      (Metric.closedBall (0 : ℂ) R) :=
  ((((continuous_coherentVec b).inner continuous_const).smul
    (continuous_coherentVec b)).continuousOn).integrableOn_compact (isCompact_closedBall 0 R)

private def coherentCutoff (b : HilbertBasis ℕ ℂ H) (R : ℝ) (v : H) : H :=
  (Real.pi : ℂ)⁻¹ • ∫ α in Metric.closedBall (0 : ℂ) R, ⟪coherentVec b α, v⟫_ℂ • coherentVec b α

private lemma inner_coherentCutoff [CompleteSpace H] (b : HilbertBasis ℕ ℂ H) (R : ℝ) (w v : H) :
    ⟪w, coherentCutoff b R v⟫_ℂ = (Real.pi : ℂ)⁻¹ *
      ∫ α in Metric.closedBall (0 : ℂ) R, ⟪w, coherentVec b α⟫_ℂ * ⟪coherentVec b α, v⟫_ℂ := by
  rw [coherentCutoff, inner_smul_right, ← innerSL_apply_apply (𝕜 := ℂ) w,
    ← (innerSL ℂ w).integral_comp_comm (integrableOn_closedBall_coherentState b R v)]
  congr 1; exact setIntegral_congr_fun measurableSet_closedBall fun α _ ↦ by
    simp [innerSL_apply_apply, mul_comm]

/-- Coherent-state resolution of the identity in strong topology:
`(π⁻¹) ∫_{|α| ≤ R} ⟪|α⟩, ψ⟫ |α⟩ dα → ψ` as `R → ∞`. -/
theorem tendsto_integral_closedBall_coherentState_apply (b : HilbertBasis ℕ ℂ H) (ψ : H) :
    Tendsto (fun R : ℝ ↦ (Real.pi : ℂ)⁻¹ •
      ∫ α in Metric.closedBall (0 : ℂ) R, ⟪coherentVec b α, ψ⟫_ℂ • coherentVec b α)
      atTop (𝓝 ψ) := by
  have : CompleteSpace H := b.repr.toIsometryEquiv.completeSpace
  change Tendsto (fun R : ℝ ↦ coherentCutoff b R ψ) atTop (𝓝 ψ)
  have hnorm_le (R : ℝ) (v : H) : ‖coherentCutoff b R v‖ ≤ ‖v‖ := by
    let w := coherentCutoff b R v
    have hw := integrable_and_integral_norm_sq_le b w
    have hv := integrable_and_integral_norm_sq_le b v
    have hle : ∫ α in Metric.closedBall (0 : ℂ) R,
        ‖⟪w, coherentVec b α⟫_ℂ * ⟪coherentVec b α, v⟫_ℂ‖ ≤
        Real.pi * (‖w‖ ^ 2 + ‖v‖ ^ 2) / 2 := by
      refine (setIntegral_le_integral (integrable_inner_coherentVec_mul_inner b w v).norm
        (ae_of_all _ fun _ ↦ norm_nonneg _)).trans ((integral_mono
        (integrable_inner_coherentVec_mul_inner b w v).norm ((hw.1.add hv.1).div_const 2)
        fun α ↦ by
          rw [norm_mul, norm_inner_symm w]; dsimp only [Pi.add_apply]
          nlinarith [sq_nonneg (‖⟪coherentVec b α, w⟫_ℂ‖ - ‖⟪coherentVec b α, v⟫_ℂ‖)]).trans ?_)
      rw [integral_div]; simp only [Pi.add_apply]
      rw [integral_add hw.1 hv.1]; linarith [hw.2, hv.2]
    have h1 : ‖w‖ ^ 2 ≤ (Real.pi)⁻¹ * ∫ α in Metric.closedBall (0 : ℂ) R,
        ‖⟪w, coherentVec b α⟫_ℂ * ⟪coherentVec b α, v⟫_ℂ‖ := by
      refine (norm_sq_eq_re_inner (𝕜 := ℂ) w).trans_le ((Complex.re_le_norm _).trans ?_)
      rw [inner_coherentCutoff, norm_mul, norm_inv, Complex.norm_real,
        Real.norm_of_nonneg Real.pi_pos.le]
      exact mul_le_mul_of_nonneg_left (norm_integral_le_integral_norm _)
        (inv_nonneg.2 Real.pi_pos.le)
    have h2 : ‖w‖ ^ 2 ≤ (‖w‖ ^ 2 + ‖v‖ ^ 2) / 2 :=
      (h1.trans (mul_le_mul_of_nonneg_left hle (inv_nonneg.2 Real.pi_pos.le))).trans_eq
        (by field_simp [Real.pi_ne_zero])
    nlinarith [norm_nonneg w, norm_nonneg v]
  have hT_basis (n : ℕ) : Tendsto (fun R : ℝ ↦ coherentCutoff b R (b n)) atTop (𝓝 (b n)) := by
    have heq : (fun R : ℝ ↦ coherentCutoff b R (b n)) =ᶠ[atTop]
        fun R : ℝ ↦ (radialWeight n R : ℂ) • b n :=
      (eventually_ge_atTop (0 : ℝ)).mono fun R hR ↦ by
        apply b.repr.injective; ext m
        rw [b.repr_apply_apply, b.repr_apply_apply, inner_coherentCutoff,
          setIntegral_closedBall_basis_coherentVec b m n hR, inner_smul_right]
        by_cases hmn : m = n
        · subst hmn; simp [b.orthonormal.1 m, Complex.ofReal_ne_zero.2 Real.pi_ne_zero]
        · simp [hmn, b.orthonormal.2 hmn]
    have hlim : Tendsto (fun R : ℝ ↦ (radialWeight n R : ℂ) • b n) atTop (𝓝 (b n)) := by
      simpa using (Complex.continuous_ofReal.continuousAt.tendsto.comp
        (radialWeight_le_one_and_tendsto n).2).smul (tendsto_const_nhds (x := b n))
    exact hlim.congr' heq.symm
  rw [Metric.tendsto_nhds]; intro ε hε
  obtain ⟨N, hN⟩ := (Metric.tendsto_nhds.1 (by simpa [b.repr_apply_apply] using
    (b.hasSum_repr ψ).tendsto_sum_nat : Tendsto (fun N ↦ ∑ n ∈ Finset.range N, ⟪b n, ψ⟫_ℂ • b n)
      atTop (𝓝 ψ)) (ε / 3) (by positivity)).exists
  let ψN : H := ∑ n ∈ Finset.range N, ⟪b n, ψ⟫_ℂ • b n
  have hTN : Tendsto (fun R : ℝ ↦ coherentCutoff b R ψN) atTop (𝓝 ψN) := by
    have hsum (R : ℝ) : coherentCutoff b R ψN =
        ∑ n ∈ Finset.range N, ⟪b n, ψ⟫_ℂ • coherentCutoff b R (b n) := by
      dsimp only [coherentCutoff, ψN]; simp_rw [smul_comm (⟪b _, ψ⟫_ℂ) (Real.pi : ℂ)⁻¹]
      rw [← Finset.smul_sum]; congr 1; simp_rw [← integral_smul]
      rw [← integral_finsetSum (f := fun n α ↦
          ⟪b n, ψ⟫_ℂ • (⟪coherentVec b α, b n⟫_ℂ • coherentVec b α)) _ fun n _ ↦
          (integrableOn_closedBall_coherentState b R (b n)).smul _]
      exact setIntegral_congr_fun measurableSet_closedBall fun α _ ↦ by
        simp [smul_smul, Finset.sum_smul]
    simp_rw [hsum]; exact tendsto_finsetSum _ fun n _ ↦ tendsto_const_nhds.smul (hT_basis n)
  refine (Metric.tendsto_nhds.1 hTN (ε / 3) (by positivity)).mono fun R hR ↦ ?_
  have hsub : coherentCutoff b R ψ - coherentCutoff b R ψN = coherentCutoff b R (ψ - ψN) := by
    rw [coherentCutoff, coherentCutoff, coherentCutoff, ← smul_sub, ← integral_sub
      (integrableOn_closedBall_coherentState b R ψ) (integrableOn_closedBall_coherentState b R ψN)]
    congr 1; exact setIntegral_congr_fun measurableSet_closedBall fun α _ ↦ by
      rw [inner_sub_right, sub_smul]
  rw [dist_eq_norm] at hN hR ⊢
  have h1 := norm_add_le (coherentCutoff b R (ψ - ψN)) (coherentCutoff b R ψN - ψN)
  have h2 := norm_add_le (coherentCutoff b R (ψ - ψN) + (coherentCutoff b R ψN - ψN)) (ψN - ψ)
  rw [show coherentCutoff b R ψ - ψ = coherentCutoff b R (ψ - ψN) +
    (coherentCutoff b R ψN - ψN) + (ψN - ψ) by rw [← hsub]; abel_nf]
  linarith [hnorm_le R (ψ - ψN), norm_sub_rev ψ ψN]

/-- Coherent-state resolution of the identity in weak (matrix-element) form:
`(π⁻¹) ∫_{ℂ} ⟪ψ, |α⟩⟫ ⟪|α⟩, φ⟫ dα = ⟪ψ, φ⟫`. -/
theorem integral_inner_coherentVec_mul_inner (b : HilbertBasis ℕ ℂ H) (ψ φ : H) :
    (Real.pi : ℂ)⁻¹ * ∫ α : ℂ, ⟪ψ, coherentVec b α⟫_ℂ * ⟪coherentVec b α, φ⟫_ℂ = ⟪ψ, φ⟫_ℂ := by
  have : CompleteSpace H := b.repr.toIsometryEquiv.completeSpace
  have hlim₁ : Tendsto (fun R : ℝ ↦ (Real.pi : ℂ)⁻¹ * ∫ α in Metric.closedBall (0 : ℂ) R,
      ⟪ψ, coherentVec b α⟫_ℂ * ⟪coherentVec b α, φ⟫_ℂ) atTop (𝓝 ⟪ψ, φ⟫_ℂ) :=
    (((innerSL ℂ ψ).continuous.continuousAt.tendsto).comp
      (tendsto_integral_closedBall_coherentState_apply b φ)).congr fun R ↦
      inner_coherentCutoff b R ψ φ
  have h_union : (⋃ R : ℝ, Metric.closedBall (0 : ℂ) R) = Set.univ :=
    Set.iUnion_eq_univ_iff.2 fun α ↦ ⟨‖α‖, by simp [Metric.mem_closedBall, dist_zero_right]⟩
  have hlim₂ := (tendsto_const_nhds (x := (Real.pi : ℂ)⁻¹)).mul (tendsto_setIntegral_of_monotone
    (s := fun R : ℝ ↦ Metric.closedBall (0 : ℂ) R) (fun _ ↦ measurableSet_closedBall)
    (fun _ _ h ↦ Metric.closedBall_subset_closedBall h)
    (by rw [h_union]; exact (integrable_inner_coherentVec_mul_inner b ψ φ).integrableOn))
  rw [h_union, setIntegral_univ] at hlim₂
  exact tendsto_nhds_unique hlim₂ hlim₁

end CoherentResolution

end PureTraceDistanceAndDensity

end Papers.arxiv_2409_06469
