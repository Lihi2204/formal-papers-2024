module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Mika Göös, Tom Gur, Siddhartha Jain, Jiawei
   Li, "Quantum Communication Advantage in TFNP", arXiv:2411.03296,
   https://arxiv.org/abs/2411.03296. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.RingTheory.Trace.Defs
public import Papers.arxiv_2411_03296.Defs

import Mathlib.Analysis.Complex.Exponential
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.FieldTheory.Finite.Trace
import Mathlib.LinearAlgebra.Dimension.Finrank
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Quantum Fourier Transform over Finite Fields and Quantum SMP Easiness of `BiNC`

This module develops the Quantum Fourier Transform over `𝔽_q`, `Σ = 𝔽_q^m`, and `Σ^n`, and proves
the quantum SMP easiness of `BiNC` (`arXiv:2411.03296`, Section 4.3 and Appendix A):

## Main definitions

* `Papers.arxiv_2411_03296.omegaP`: additive character `ω_p^a = exp(2πi a / p)` on `ZMod p`.
* `Papers.arxiv_2411_03296.qftVec`, `Papers.arxiv_2411_03296.qftInvVec`,
  `Papers.arxiv_2411_03296.qftEquiv`: QFT and inverse QFT over `Fin n → Fin m → F` as unitary
  linear isometries on `EuclideanSpace ℂ (Fin n → Fin m → F)`.
* `Papers.arxiv_2411_03296.unitaryAdd`, `Papers.arxiv_2411_03296.unitaryDecode`: the
  Yamakawa–Zhandry unitaries `U_add` and `U_F`.
* `Papers.arxiv_2411_03296.oracleSingleAmp`, `Papers.arxiv_2411_03296.oracleAmp`,
  `Papers.arxiv_2411_03296.codeAmp`: the state amplitudes `W_i`, `W`, and `V`.
* `Papers.arxiv_2411_03296.bincQSMPProtocol`: the explicit quantum SMP protocol for `BiNC`
  (`alg:smp_protocol`).

## Main results

* `Papers.arxiv_2411_03296.qft_codeAmp_eq_dual`: `QFT |ψ_C⟩` is the uniform superposition over
  the dual code `C^⊥`.
* `Papers.arxiv_2411_03296.yz_main_technical_lemma`: Yamakawa–Zhandry Lemma 5.1
  (`lem: main technical`).
* `Papers.arxiv_2411_03296.claim_6_6_first`, `Papers.arxiv_2411_03296.claim_6_6_second`,
  `Papers.arxiv_2411_03296.expect_qftSingleAmp_mul_conj_eq_zero`: Claims 6.6 (first & second
  halves) and translation-invariance orthogonality.
* `Papers.arxiv_2411_03296.claim_6_4_expected_bounds`: expected `BAD` error bounds
  (`eq:hatV_hatW_exp`, `eq:hatV_hatW_two_exp`, `claim 6.4`).
* `Papers.arxiv_2411_03296.binc_smp_correctness` (`lem: correctness of SMP protocol`) and
  `Papers.arxiv_2411_03296.thm_quantum_easiness` (`thm: quantum easiness`).
-/

public section

noncomputable section

namespace Papers.arxiv_2411_03296

open Finset
open Cslib.Quantum Cslib.Probability
open scoped BigOperators ENNReal ComplexConjugate

/-! ### 1. Additive character `ω_p` and Quantum Fourier Transform over `𝔽_q^{m × n}` -/

section FiniteFieldQFT

/-- The primitive `p`-th root of unity character `a ↦ exp(2πi a / p)` on `ZMod p`. -/
def omegaP (p : ℕ) (a : ZMod p) : ℂ :=
  Complex.exp (2 * Real.pi * Complex.I * (a.val : ℂ) / p)

theorem omegaP_zero (p : ℕ) : omegaP p 0 = 1 := by
  simp [omegaP]

theorem omegaP_add {p : ℕ} [NeZero p] (a b : ZMod p) :
    omegaP p (a + b) = omegaP p a * omegaP p b := by
  unfold omegaP
  rw [← Complex.exp_add]
  have hp : (p : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne p)
  have hmod : ((a + b).val : ℕ) = (a.val + b.val) % p := ZMod.val_add a b
  have hdiv : ((a.val + b.val) / p : ℕ) * p + ((a + b).val : ℕ) = a.val + b.val := by
    rw [hmod, mul_comm, Nat.div_add_mod]
  set k : ℕ := (a.val + b.val) / p
  have hcast : ((a + b).val : ℂ) = (a.val : ℂ) + (b.val : ℂ) - (k : ℂ) * (p : ℂ) := by
    have h1 : (k : ℂ) * (p : ℂ) + ((a + b).val : ℂ) = (a.val : ℂ) + (b.val : ℂ) := by
      exact_mod_cast hdiv
    linear_combination h1
  have hexp :
      2 * Real.pi * Complex.I * ((a + b).val : ℂ) / p =
        (2 * Real.pi * Complex.I * (a.val : ℂ) / p +
          2 * Real.pi * Complex.I * (b.val : ℂ) / p) -
          (k : ℤ) * (2 * Real.pi * Complex.I) := by
    rw [hcast]
    push_cast
    field_simp
  rw [hexp, Complex.exp_sub, Complex.exp_int_mul_two_pi_mul_I, div_one]

theorem omegaP_neg {p : ℕ} [NeZero p] (a : ZMod p) :
    omegaP p (-a) = (omegaP p a)⁻¹ := by
  have h := omegaP_add a (-a)
  rw [add_neg_cancel, omegaP_zero] at h
  exact eq_inv_of_mul_eq_one_right h.symm

theorem norm_omegaP (p : ℕ) (a : ZMod p) : ‖omegaP p a‖ = 1 := by
  unfold omegaP
  have hre : (2 * Real.pi * Complex.I * (a.val : ℂ) / p).re = 0 := by
    have h : 2 * Real.pi * Complex.I * (a.val : ℂ) / p =
        ((2 * Real.pi * (a.val : ℝ) / p : ℝ) : ℂ) * Complex.I := by
      push_cast; ring
    rw [h]
    simp
  rw [Complex.norm_exp, hre, Real.exp_zero]

theorem conj_omegaP {p : ℕ} [NeZero p] (a : ZMod p) :
    conj (omegaP p a) = omegaP p (-a) := by
  have hmul : omegaP p a * conj (omegaP p a) = 1 := by
    rw [Complex.mul_conj, Complex.normSq_eq_norm_sq, norm_omegaP]
    simp
  have hinv := omegaP_neg a
  have h1 : omegaP p a * omegaP p (-a) = 1 := by
    rw [← omegaP_add, add_neg_cancel, omegaP_zero]
  have hne : omegaP p a ≠ 0 := by
    intro h0
    rw [h0, zero_mul] at h1
    exact zero_ne_one h1
  exact mul_left_cancel₀ hne (hmul.trans h1.symm)

theorem omegaP_ne_one_of_ne_zero {p : ℕ} [Fact p.Prime] {a : ZMod p} (ha : a ≠ 0) :
    omegaP p a ≠ 1 := by
  intro h1
  unfold omegaP at h1
  rw [Complex.exp_eq_one_iff] at h1
  obtain ⟨k, hk⟩ := h1
  have hp_pos : (0 : ℝ) < p := Nat.cast_pos.mpr (Fact.out : p.Prime).pos
  have hpi : (Real.pi : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr Real.pi_ne_zero
  have hI : (Complex.I : ℂ) ≠ 0 := Complex.I_ne_zero
  have hdiv : (((a.val : ℝ) / (p : ℝ) : ℝ) : ℂ) = ((k : ℝ) : ℂ) := by
    have hmul : (2 * Real.pi * Complex.I) * ((a.val : ℂ) / p) =
        (2 * Real.pi * Complex.I) * (k : ℂ) := by
      calc (2 * Real.pi * Complex.I) * ((a.val : ℂ) / p)
          = 2 * Real.pi * Complex.I * (a.val : ℂ) / p := by ring
        _ = (k : ℂ) * (2 * Real.pi * Complex.I) := hk
        _ = (2 * Real.pi * Complex.I) * (k : ℂ) := by ring
    have h2piI : (2 * Real.pi * Complex.I : ℂ) ≠ 0 :=
      mul_ne_zero (mul_ne_zero two_ne_zero hpi) hI
    rw [Complex.ofReal_div, Complex.ofReal_natCast, Complex.ofReal_natCast, Complex.ofReal_intCast]
    exact mul_left_cancel₀ h2piI hmul
  have hreal : (a.val : ℝ) / (p : ℝ) = (k : ℝ) := Complex.ofReal_injective hdiv
  have hlt : (a.val : ℝ) < p := Nat.cast_lt.mpr a.val_lt
  have hpos : 0 < (a.val : ℝ) := Nat.cast_pos.mpr (Nat.pos_of_ne_zero (fun h0 => ha (by
    rw [← ZMod.natCast_zmod_val a, h0]; simp)))
  have h01 : (0 : ℝ) < (k : ℝ) ∧ (k : ℝ) < 1 := by
    rw [← hreal]
    exact ⟨div_pos hpos hp_pos, (div_lt_one hp_pos).mpr hlt⟩
  have hk1 : (1 : ℤ) ≤ k := Int.cast_pos.mp h01.1
  have hk0 : k < 1 := by exact_mod_cast h01.2
  omega

/-- Character orthogonality for any `ZMod p`-linear functional `φ : V →ₗ[ZMod p] ZMod p`:
`∑ x : V, ω_p^{φ(x)}` equals `|V|` if `φ = 0` and `0` otherwise. -/
theorem sum_omegaP_linearMap {p : ℕ} [Fact p.Prime] {V : Type*} [AddCommGroup V] [Module (ZMod p) V]
    [Fintype V] (φ : V →ₗ[ZMod p] ZMod p) [Decidable (φ = 0)] :
    ∑ x : V, omegaP p (φ x) = if φ = 0 then (Fintype.card V : ℂ) else 0 := by
  split_ifs with hφ
  · simp [hφ, omegaP_zero]
  · obtain ⟨v, hv⟩ : ∃ v : V, φ v ≠ 0 := by
      by_contra h
      push Not at h
      exact hφ (LinearMap.ext h)
    have hshift :
        omegaP p (φ v) * ∑ x : V, omegaP p (φ x) = ∑ x : V, omegaP p (φ x) := by
      rw [Finset.mul_sum]
      calc ∑ x : V, omegaP p (φ v) * omegaP p (φ x)
          = ∑ x : V, omegaP p (φ (v + x)) := by
            refine Finset.sum_congr rfl fun x _ => ?_
            rw [map_add, omegaP_add]
        _ = ∑ x : V, omegaP p (φ x) :=
            Fintype.sum_equiv (Equiv.addLeft v) _ _ fun _ => rfl
    have hne : omegaP p (φ v) - 1 ≠ 0 := sub_ne_zero.mpr (omegaP_ne_one_of_ne_zero hv)
    have hmul : (omegaP p (φ v) - 1) * ∑ x : V, omegaP p (φ x) = 0 := by
      linear_combination hshift
    exact (mul_eq_zero.mp hmul).resolve_left hne

/-- Non-degeneracy of the trace pairing on a finite field `F` over `ZMod p`: for every nonzero
`a ∈ F`, there exists `b ∈ F` with `Tr(a * b) ≠ 0`. -/
theorem exists_trace_mul_ne_zero {p : ℕ} [Fact p.Prime] {F : Type*} [Field F] [Finite F]
    [Algebra (ZMod p) F] {a : F} (ha : a ≠ 0) :
    ∃ b : F, Algebra.trace (ZMod p) F (a * b) ≠ 0 := by
  have htr := (traceForm_nondegenerate (ZMod p) F).1 a
  simp_rw [Algebra.traceForm_apply] at htr
  by_contra hf
  push Not at hf
  exact ha (htr hf)

section FieldTrace

variable {p : ℕ} [Fact p.Prime] {F : Type*} [Field F] [Fintype F] [Algebra (ZMod p) F]

/-- Trace character orthogonality over `F^m`:
`∑ z : Fin m → F, ω_p^{Tr(x · z)}` equals `|F|^m` if `x = 0` and `0` otherwise. -/
theorem sum_omegaP_trace_dot [DecidableEq F] {m : ℕ} (x : Fin m → F) :
    ∑ z : Fin m → F, omegaP p (Algebra.trace (ZMod p) F (∑ j : Fin m, x j * z j)) =
      if x = 0 then (Fintype.card (Fin m → F) : ℂ) else 0 := by
  classical
  let φ : (Fin m → F) →ₗ[ZMod p] ZMod p :=
    { toFun := fun z => Algebra.trace (ZMod p) F (∑ j : Fin m, x j * z j)
      map_add' := fun z₁ z₂ => by
        simp only [Pi.add_apply, mul_add, Finset.sum_add_distrib, map_add]
      map_smul' := fun c z => by
        simp only [Pi.smul_apply, Algebra.smul_def, RingHom.id_apply]
        have hsum : ∑ j : Fin m, x j * (algebraMap (ZMod p) F c * z j) =
            c • ∑ j : Fin m, x j * z j := by
          rw [Algebra.smul_def, Finset.mul_sum]
          refine Finset.sum_congr rfl fun j _ => by ring
        rw [hsum, map_smul]
        simp [smul_eq_mul] }
  have hiff : φ = 0 ↔ x = 0 := by
    constructor
    · intro hφ
      ext j
      by_contra hxj
      obtain ⟨b, hb⟩ := exists_trace_mul_ne_zero (p := p) hxj
      have h0 : φ (Pi.single j b) = 0 := by rw [hφ]; rfl
      apply hb
      have hsum : ∑ i : Fin m, x i * (Pi.single j b : Fin m → F) i = x j * b := by
        rw [Finset.sum_eq_single j]
        · simp
        · intro i _ hi; simp [Pi.single_eq_of_ne hi]
        · intro h; exact absurd (Finset.mem_univ j) h
      change Algebra.trace (ZMod p) F (∑ i : Fin m, x i * (Pi.single j b : Fin m → F) i) = 0 at h0
      rwa [hsum] at h0
    · rintro rfl
      ext z
      simp [φ]
  rw [show (∑ z : Fin m → F, omegaP p (Algebra.trace (ZMod p) F (∑ j : Fin m, x j * z j))) =
      ∑ z : Fin m → F, omegaP p (φ z) from rfl, sum_omegaP_linearMap]
  by_cases hx : x = 0
  · simp [hiff.mpr hx, hx]
  · simp [mt hiff.mp hx, hx]

/-- Trace character orthogonality over `Fin n → Fin m → F`. -/
theorem sum_omegaP_trace_foldedDot [DecidableEq F] {n m : ℕ} (x : Fin n → Fin m → F) :
    ∑ z : Fin n → Fin m → F, omegaP p (Algebra.trace (ZMod p) F (foldedDot x z)) =
      if x = 0 then (Fintype.card (Fin n → Fin m → F) : ℂ) else 0 := by
  classical
  let φ : (Fin n → Fin m → F) →ₗ[ZMod p] ZMod p :=
    { toFun := fun z => Algebra.trace (ZMod p) F (foldedDot x z)
      map_add' := fun z₁ z₂ => by
        have h : foldedDot x (z₁ + z₂) = foldedDot x z₁ + foldedDot x z₂ := by
          simp only [foldedDot_eq_sum, Pi.add_apply, mul_add, Finset.sum_add_distrib]
        rw [h, map_add]
      map_smul' := fun c z => by
        have h : foldedDot x (c • z) = c • foldedDot x z := by
          simp only [foldedDot_eq_sum, Pi.smul_apply]
          rw [Algebra.smul_def, Finset.mul_sum]
          refine Finset.sum_congr rfl fun i _ => ?_
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun j _ => ?_
          rw [Algebra.smul_def]
          ring
        rw [h, map_smul]
        rfl }
  have hiff : φ = 0 ↔ x = 0 := by
    constructor
    · intro hφ
      ext i j
      by_contra hxij
      obtain ⟨b, hb⟩ := exists_trace_mul_ne_zero (p := p) hxij
      let z : Fin n → Fin m → F := fun i' j' => if i' = i ∧ j' = j then b else 0
      have h0 : φ z = 0 := by rw [hφ]; rfl
      apply hb
      have hdot : foldedDot x z = x i j * b := by
        rw [foldedDot_eq_sum, Finset.sum_eq_single i]
        · rw [Finset.sum_eq_single j]
          · simp [z]
          · intro j' _ hj'; simp [z, hj']
          · intro h; exact absurd (Finset.mem_univ j) h
        · intro i' _ hi'; refine Finset.sum_eq_zero fun j' _ => by simp [z, hi']
        · intro h; exact absurd (Finset.mem_univ i) h
      simpa [φ, hdot] using h0
    · rintro rfl
      ext z
      simp [φ, foldedDot_eq_sum]
  rw [show (∑ z : Fin n → Fin m → F, omegaP p (Algebra.trace (ZMod p) F (foldedDot x z))) =
      ∑ z : Fin n → Fin m → F, omegaP p (φ z) from rfl, sum_omegaP_linearMap]
  by_cases hx : x = 0
  · simp [hiff.mpr hx, hx]
  · simp [mt hiff.mp hx, hx]

end FieldTrace

/-- Single-block Quantum Fourier Transform over `Σ = Fin m → F`. -/
@[expose] def qftSingle (p : ℕ) {F : Type*} [Field F] [Fintype F] [Algebra (ZMod p) F] {m : ℕ}
    (f : (Fin m → F) → ℂ) (z : Fin m → F) : ℂ :=
  ((Real.sqrt (Fintype.card (Fin m → F)))⁻¹ : ℂ) *
    ∑ x : Fin m → F, omegaP p (Algebra.trace (ZMod p) F (∑ j : Fin m, x j * z j)) * f x

theorem qftSingle_apply (p : ℕ) {F : Type*} [Field F] [Fintype F] [Algebra (ZMod p) F] {m : ℕ}
    (f : (Fin m → F) → ℂ) (z : Fin m → F) :
    qftSingle p f z =
      ((Real.sqrt (Fintype.card (Fin m → F)))⁻¹ : ℂ) *
        ∑ x : Fin m → F, omegaP p (Algebra.trace (ZMod p) F (∑ j : Fin m, x j * z j)) * f x := rfl

/-- Full-code-space Quantum Fourier Transform over `Σ^n = Fin n → Fin m → F`. -/
def qftSpace (p : ℕ) {F : Type*} [Field F] [Fintype F] [Algebra (ZMod p) F] {n m : ℕ}
    (f : (Fin n → Fin m → F) → ℂ) (z : Fin n → Fin m → F) : ℂ :=
  ((Real.sqrt (Fintype.card (Fin n → Fin m → F)))⁻¹ : ℂ) *
    ∑ x : Fin n → Fin m → F, omegaP p (Algebra.trace (ZMod p) F (foldedDot x z)) * f x

/-- Inverse Quantum Fourier Transform over `Σ^n = Fin n → Fin m → F`. -/
def qftSpaceInv (p : ℕ) {F : Type*} [Field F] [Fintype F] [Algebra (ZMod p) F] {n m : ℕ}
    (g : (Fin n → Fin m → F) → ℂ) (z : Fin n → Fin m → F) : ℂ :=
  ((Real.sqrt (Fintype.card (Fin n → Fin m → F)))⁻¹ : ℂ) *
    ∑ x : Fin n → Fin m → F, omegaP p (-Algebra.trace (ZMod p) F (foldedDot x z)) * g x

section FieldTrace

variable {p : ℕ} [Fact p.Prime] {F : Type*} [Field F] [Fintype F] [Algebra (ZMod p) F]

theorem qftSpace_prod {n m : ℕ} (f : Fin n → (Fin m → F) → ℂ) (z : Fin n → Fin m → F) :
    qftSpace p (fun x => ∏ i : Fin n, f i (x i)) z =
      ∏ i : Fin n, qftSingle p (f i) (z i) := by
  classical
  unfold qftSpace qftSingle
  rw [Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ, Fintype.card_fin]
  have hsqrt_pow : ∀ (x : ℝ), 0 ≤ x → ∀ k : ℕ, Real.sqrt (x ^ k) = Real.sqrt x ^ k := by
    intro x hx k
    induction k with
    | zero => simp
    | succ k ih => rw [pow_succ, pow_succ, Real.sqrt_mul (pow_nonneg hx _), ih]
  have hsqrt :
      ((Real.sqrt (Fintype.card (Fin n → Fin m → F)))⁻¹ : ℂ) =
        ((Real.sqrt (Fintype.card (Fin m → F)))⁻¹ : ℂ) ^ n := by
    rw [Fintype.card_pi, Finset.prod_const, Finset.card_univ, Fintype.card_fin, Nat.cast_pow,
      hsqrt_pow _ (Nat.cast_nonneg _), inv_pow, Complex.ofReal_pow]
  rw [hsqrt]
  congr 1
  rw [Fintype.prod_sum]
  refine Finset.sum_congr rfl fun x _ => ?_
  rw [Finset.prod_mul_distrib]
  congr 1
  have htr : Algebra.trace (ZMod p) F (foldedDot x z) =
      ∑ i : Fin n, Algebra.trace (ZMod p) F (∑ j : Fin m, x i j * z i j) := by
    rw [foldedDot_eq_sum, map_sum]
  rw [htr]
  clear htr hsqrt
  induction (Finset.univ : Finset (Fin n)) using Finset.cons_induction with
  | empty => simp [omegaP_zero]
  | cons a s ha ih =>
    rw [Finset.sum_cons, omegaP_add, Finset.prod_cons, ih]

theorem qftSpaceInv_qftSpace {n m : ℕ} (f : (Fin n → Fin m → F) → ℂ) :
    qftSpaceInv p (qftSpace p f) = f := by
  classical
  ext z
  unfold qftSpaceInv qftSpace
  set N : ℝ := (Fintype.card (Fin n → Fin m → F) : ℝ)
  have hNpos : 0 < N := Nat.cast_pos.mpr Fintype.card_pos
  have hmul_inv : ((Real.sqrt N)⁻¹ : ℂ) * ((Real.sqrt N)⁻¹ : ℂ) = (N : ℂ)⁻¹ := by
    rw [← mul_inv, ← Complex.ofReal_mul, Real.mul_self_sqrt hNpos.le]
  calc ((Real.sqrt N)⁻¹ : ℂ) *
        ∑ y, omegaP p (-Algebra.trace (ZMod p) F (foldedDot y z)) *
          (((Real.sqrt N)⁻¹ : ℂ) * ∑ x, omegaP p (Algebra.trace (ZMod p) F (foldedDot x y)) * f x)
      = ((Real.sqrt N)⁻¹ : ℂ) * ((Real.sqrt N)⁻¹ : ℂ) *
          ∑ y, ∑ x, f x * omegaP p (Algebra.trace (ZMod p) F (foldedDot (x - z) y)) := by
        simp_rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun y _ => Finset.sum_congr rfl fun x _ => ?_
        have hsub : foldedDot (x - z) y = foldedDot x y - foldedDot y z := by
          simp only [foldedDot_eq_sum, Pi.sub_apply, sub_mul, Finset.sum_sub_distrib]
          congr 1
          refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => mul_comm _ _
        have htr : Algebra.trace (ZMod p) F (foldedDot (x - z) y) =
            -Algebra.trace (ZMod p) F (foldedDot y z) +
              Algebra.trace (ZMod p) F (foldedDot x y) := by
          rw [hsub, map_sub, sub_eq_neg_add]
        rw [htr, omegaP_add]
        ring
    _ = (N : ℂ)⁻¹ *
          ∑ x, f x * ∑ y, omegaP p (Algebra.trace (ZMod p) F (foldedDot (x - z) y)) := by
        rw [hmul_inv, Finset.sum_comm]
        congr 1
        refine Finset.sum_congr rfl fun x _ => by rw [Finset.mul_sum]
    _ = f z := by
        have hinner : ∀ x, ∑ y, omegaP p (Algebra.trace (ZMod p) F (foldedDot (x - z) y)) =
            if x = z then (N : ℂ) else 0 := by
          intro x
          rw [sum_omegaP_trace_foldedDot]
          by_cases hxz : x = z
          · subst hxz; simp [N]
          · simp [mt sub_eq_zero.mp hxz, hxz]
        simp_rw [hinner]
        rw [Finset.sum_eq_single z (fun x _ hx => by simp [hx])
          (fun h => absurd (Finset.mem_univ z) h)]
        have hNC : (N : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hNpos.ne'
        simp only [↓reduceIte]
        rw [mul_comm (f z), ← mul_assoc, inv_mul_cancel₀ hNC, one_mul]

theorem qftSpace_qftSpaceInv {n m : ℕ} (g : (Fin n → Fin m → F) → ℂ) :
    qftSpace p (qftSpaceInv p g) = g := by
  classical
  ext z
  unfold qftSpace qftSpaceInv
  set N : ℝ := (Fintype.card (Fin n → Fin m → F) : ℝ)
  have hNpos : 0 < N := Nat.cast_pos.mpr Fintype.card_pos
  have hmul_inv : ((Real.sqrt N)⁻¹ : ℂ) * ((Real.sqrt N)⁻¹ : ℂ) = (N : ℂ)⁻¹ := by
    rw [← mul_inv, ← Complex.ofReal_mul, Real.mul_self_sqrt hNpos.le]
  calc ((Real.sqrt N)⁻¹ : ℂ) *
        ∑ y, omegaP p (Algebra.trace (ZMod p) F (foldedDot y z)) *
          (((Real.sqrt N)⁻¹ : ℂ) * ∑ x, omegaP p (-Algebra.trace (ZMod p) F (foldedDot x y)) * g x)
      = ((Real.sqrt N)⁻¹ : ℂ) * ((Real.sqrt N)⁻¹ : ℂ) *
          ∑ y, ∑ x, g x * omegaP p (Algebra.trace (ZMod p) F (foldedDot (z - x) y)) := by
        simp_rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun y _ => Finset.sum_congr rfl fun x _ => ?_
        have hsub : foldedDot (z - x) y = foldedDot y z - foldedDot x y := by
          simp only [foldedDot_eq_sum, Pi.sub_apply, sub_mul, Finset.sum_sub_distrib]
          congr 1
          refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => mul_comm _ _
        have htr : Algebra.trace (ZMod p) F (foldedDot (z - x) y) =
            Algebra.trace (ZMod p) F (foldedDot y z) +
              (-Algebra.trace (ZMod p) F (foldedDot x y)) := by
          rw [hsub, map_sub, sub_eq_add_neg]
        rw [htr, omegaP_add]
        ring
    _ = (N : ℂ)⁻¹ *
          ∑ x, g x * ∑ y, omegaP p (Algebra.trace (ZMod p) F (foldedDot (z - x) y)) := by
        rw [hmul_inv, Finset.sum_comm]
        congr 1
        refine Finset.sum_congr rfl fun x _ => by rw [Finset.mul_sum]
    _ = g z := by
        have hinner : ∀ x, ∑ y, omegaP p (Algebra.trace (ZMod p) F (foldedDot (z - x) y)) =
            if z = x then (N : ℂ) else 0 := by
          intro x
          rw [sum_omegaP_trace_foldedDot]
          by_cases hzx : z = x
          · subst hzx; simp [N]
          · simp [mt sub_eq_zero.mp hzx, hzx]
        simp_rw [hinner]
        rw [Finset.sum_eq_single z (fun x _ hx => by simp [Ne.symm hx])
          (fun h => absurd (Finset.mem_univ z) h)]
        have hNC : (N : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hNpos.ne'
        simp only [↓reduceIte]
        rw [mul_comm (g z), ← mul_assoc, inv_mul_cancel₀ hNC, one_mul]

theorem qftSpace_parseval {n m : ℕ} (f : (Fin n → Fin m → F) → ℂ) :
    ∑ z, ‖qftSpace p f z‖ ^ 2 = ∑ x, ‖f x‖ ^ 2 := by
  classical
  have hcomplex :
      (((∑ z, ‖qftSpace p f z‖ ^ 2 : ℝ)) : ℂ) = ((∑ x, ‖f x‖ ^ 2 : ℝ) : ℂ) := by
    have h1 : ∀ z, ((‖qftSpace p f z‖ ^ 2 : ℝ) : ℂ) = conj (qftSpace p f z) * qftSpace p f z := by
      intro z
      rw [mul_comm, Complex.mul_conj, Complex.normSq_eq_norm_sq, Complex.ofReal_pow]
    have h2 : ∀ x, ((‖f x‖ ^ 2 : ℝ) : ℂ) = conj (f x) * f x := by
      intro x
      rw [mul_comm, Complex.mul_conj, Complex.normSq_eq_norm_sq, Complex.ofReal_pow]
    rw [Complex.ofReal_sum, Complex.ofReal_sum]
    simp_rw [h1, h2]
    set N : ℝ := (Fintype.card (Fin n → Fin m → F) : ℝ)
    have hNpos : 0 < N := Nat.cast_pos.mpr Fintype.card_pos
    have hconj : ∀ z, conj (qftSpace p f z) =
        ((Real.sqrt N)⁻¹ : ℂ) *
          ∑ x, omegaP p (-Algebra.trace (ZMod p) F (foldedDot x z)) * conj (f x) := by
      intro z
      unfold qftSpace
      rw [map_mul, map_inv₀, Complex.conj_ofReal, map_sum]
      congr 1
      refine Finset.sum_congr rfl fun x _ => by rw [map_mul, conj_omegaP]
    simp_rw [hconj, qftSpace]
    have hmul_inv : ((Real.sqrt N)⁻¹ : ℂ) * ((Real.sqrt N)⁻¹ : ℂ) = (N : ℂ)⁻¹ := by
      rw [← mul_inv, ← Complex.ofReal_mul, Real.mul_self_sqrt hNpos.le]
    calc ∑ z, (((Real.sqrt N)⁻¹ : ℂ) *
            ∑ x, omegaP p (-Algebra.trace (ZMod p) F (foldedDot x z)) * conj (f x)) *
            (((Real.sqrt N)⁻¹ : ℂ) *
            ∑ y, omegaP p (Algebra.trace (ZMod p) F (foldedDot y z)) * f y)
        = (N : ℂ)⁻¹ * ∑ x, ∑ y, conj (f x) * f y *
            ∑ z, omegaP p (Algebra.trace (ZMod p) F (foldedDot (y - x) z)) := by
          rw [← hmul_inv, Finset.mul_sum]
          trans ∑ z, ((Real.sqrt N)⁻¹ : ℂ) * ((Real.sqrt N)⁻¹ : ℂ) *
              ∑ x, ∑ y, conj (f x) * f y *
                omegaP p (Algebra.trace (ZMod p) F (foldedDot (y - x) z))
          · refine Finset.sum_congr rfl fun z _ => ?_
            rw [mul_mul_mul_comm, Finset.sum_mul_sum]
            congr 1
            refine Finset.sum_congr rfl fun x _ => Finset.sum_congr rfl fun y _ => ?_
            have hsub : foldedDot (y - x) z = foldedDot y z - foldedDot x z := by
              simp only [foldedDot_eq_sum, Pi.sub_apply, sub_mul, Finset.sum_sub_distrib]
            rw [hsub, map_sub, sub_eq_neg_add, omegaP_add]
            ring
          · simp_rw [Finset.mul_sum]
            rw [Finset.sum_comm]
            refine Finset.sum_congr rfl fun x _ => Finset.sum_comm
      _ = ∑ x, conj (f x) * f x := by
          have hinner : ∀ x y : Fin n → Fin m → F,
              ∑ z : Fin n → Fin m → F,
                omegaP p (Algebra.trace (ZMod p) F (foldedDot (y - x) z)) =
                if y = x then (N : ℂ) else 0 := by
            intro x y
            rw [sum_omegaP_trace_foldedDot]
            by_cases hyx : y = x
            · subst hyx; simp [N]
            · simp [mt sub_eq_zero.mp hyx, hyx]
          simp_rw [hinner]
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun x _ => ?_
          rw [Finset.sum_eq_single x (fun y _ hy => by simp [hy])
            (fun h => absurd (Finset.mem_univ x) h)]
          have hNC : (N : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hNpos.ne'
          simp only [↓reduceIte]
          rw [mul_comm (conj (f x) * f x), ← mul_assoc, inv_mul_cancel₀ hNC, one_mul]
  exact Complex.ofReal_injective hcomplex

end FieldTrace

/-- Unitary linear isometry `QFT` on `EuclideanSpace ℂ (Fin n → Fin m → F)`. -/
def qftEquiv (p : ℕ) [Fact p.Prime] (F : Type*) [Field F] [Fintype F]
    [Algebra (ZMod p) F] (n m : ℕ) :
    EuclideanSpace ℂ (Fin n → Fin m → F) ≃ₗᵢ[ℂ] EuclideanSpace ℂ (Fin n → Fin m → F) :=
  LinearIsometryEquiv.ofBounds
    { toFun := fun ψ => WithLp.toLp 2 (qftSpace p ψ.ofLp)
      invFun := fun φ => WithLp.toLp 2 (qftSpaceInv p φ.ofLp)
      left_inv := fun ψ => by
        ext z
        exact congrFun (qftSpaceInv_qftSpace (p := p) ψ.ofLp) z
      right_inv := fun φ => by
        ext z
        exact congrFun (qftSpace_qftSpaceInv (p := p) φ.ofLp) z
      map_add' := fun ψ₁ ψ₂ => by
        ext z
        simp only [WithLp.ofLp_add, Pi.add_apply, qftSpace, mul_add, Finset.sum_add_distrib]
      map_smul' := fun c ψ => by
        ext z
        simp only [WithLp.ofLp_smul, Pi.smul_apply, smul_eq_mul, RingHom.id_apply, qftSpace,
          Finset.mul_sum]
        ring_nf
        refine Finset.sum_congr rfl fun x _ => by ring }
    (by
      intro ψ
      rw [← sq_le_sq₀ (norm_nonneg _) (norm_nonneg _), EuclideanSpace.norm_sq_eq,
        EuclideanSpace.norm_sq_eq]
      exact (qftSpace_parseval (p := p) ψ.ofLp).le)
    (by
      intro φ
      rw [← sq_le_sq₀ (norm_nonneg _) (norm_nonneg _), EuclideanSpace.norm_sq_eq,
        EuclideanSpace.norm_sq_eq]
      have h := qftSpace_parseval (p := p) (qftSpaceInv p φ.ofLp)
      rw [qftSpace_qftSpaceInv] at h
      exact h.symm.le)

section FieldTrace

variable {p : ℕ} [Fact p.Prime] {F : Type*} [Field F] [Fintype F] [Algebra (ZMod p) F]

/-- Convolution theorem for `qftSpaceInv`:
`QFT^{-1}(V̂ * Ŵ)(z) = √(|Σ|^n) * V(z) * W(z)`. -/
theorem qftSpaceInv_conv {n m : ℕ} (V W : (Fin n → Fin m → F) → ℂ) (z : Fin n → Fin m → F) :
    qftSpaceInv p (fun u => ∑ x, qftSpace p V x * qftSpace p W (u - x)) z =
      (Real.sqrt (Fintype.card (Fin n → Fin m → F)) : ℂ) * (V z * W z) := by
  classical
  set N : ℝ := (Fintype.card (Fin n → Fin m → F) : ℝ)
  have hNpos : 0 < N := Nat.cast_pos.mpr Fintype.card_pos
  have hsqrt_ne : (Real.sqrt N : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (Real.sqrt_pos.mpr hNpos).ne'
  have hstep :
      qftSpaceInv p (fun u => ∑ x, qftSpace p V x * qftSpace p W (u - x)) z =
        (Real.sqrt N : ℂ) * (qftSpaceInv p (qftSpace p V) z * qftSpaceInv p (qftSpace p W) z) := by
    unfold qftSpaceInv
    have hmul_sqrt :
        (Real.sqrt N : ℂ) * (((Real.sqrt N)⁻¹ : ℂ) * ((Real.sqrt N)⁻¹ : ℂ)) =
          ((Real.sqrt N)⁻¹ : ℂ) := by
      rw [← mul_assoc, mul_inv_cancel₀ hsqrt_ne, one_mul]
    calc ((Real.sqrt N)⁻¹ : ℂ) *
          ∑ u, omegaP p (-Algebra.trace (ZMod p) F (foldedDot u z)) *
            ∑ x, qftSpace p V x * qftSpace p W (u - x)
        = ((Real.sqrt N)⁻¹ : ℂ) *
          ∑ x, (omegaP p (-Algebra.trace (ZMod p) F (foldedDot x z)) * qftSpace p V x) *
            ∑ e, omegaP p (-Algebra.trace (ZMod p) F (foldedDot e z)) * qftSpace p W e := by
          congr 1
          calc ∑ u, omegaP p (-Algebra.trace (ZMod p) F (foldedDot u z)) *
                  ∑ x, qftSpace p V x * qftSpace p W (u - x)
              = ∑ x, ∑ u, omegaP p (-Algebra.trace (ZMod p) F (foldedDot u z)) *
                  (qftSpace p V x * qftSpace p W (u - x)) := by
                simp_rw [Finset.mul_sum]; exact Finset.sum_comm
            _ = ∑ x, ∑ e, omegaP p (-Algebra.trace (ZMod p) F (foldedDot (x + e) z)) *
                  (qftSpace p V x * qftSpace p W e) := by
                refine Finset.sum_congr rfl fun x _ => ?_
                exact Fintype.sum_equiv (Equiv.subRight x) _ _ fun u => by simp
            _ = _ := by
                refine Finset.sum_congr rfl fun x _ => ?_
                rw [Finset.mul_sum]
                refine Finset.sum_congr rfl fun e _ => ?_
                have hadd : foldedDot (x + e) z = foldedDot x z + foldedDot e z := by
                  simp only [foldedDot_eq_sum, Pi.add_apply, add_mul, Finset.sum_add_distrib]
                rw [hadd, map_add, neg_add, omegaP_add]
                ring
      _ = (Real.sqrt N : ℂ) *
            ((((Real.sqrt N)⁻¹ : ℂ) *
              ∑ x, omegaP p (-Algebra.trace (ZMod p) F (foldedDot x z)) * qftSpace p V x) *
            (((Real.sqrt N)⁻¹ : ℂ) *
              ∑ e, omegaP p (-Algebra.trace (ZMod p) F (foldedDot e z)) * qftSpace p W e)) := by
          rw [← Finset.sum_mul]
          calc ((Real.sqrt N)⁻¹ : ℂ) * _
              = (Real.sqrt N : ℂ) * (((Real.sqrt N)⁻¹ : ℂ) * ((Real.sqrt N)⁻¹ : ℂ)) * _ := by
                rw [hmul_sqrt]
            _ = _ := by ring
  rw [hstep, qftSpaceInv_qftSpace, qftSpaceInv_qftSpace]

end FieldTrace

/-- The uniform superposition amplitude `V_C(x) = 1[x ∈ C] / √|C|` of a linear code `C`. -/
@[expose] def codeAmp {F : Type*} [Field F] {n m : ℕ}
    (C : Submodule F (Fin n → Fin m → F)) (x : Fin n → Fin m → F) : ℂ :=
  have : Decidable (x ∈ C) := Classical.propDecidable _
  if x ∈ C then ((Real.sqrt (Nat.card C))⁻¹ : ℂ) else 0

theorem codeAmp_of_mem {F : Type*} [Field F] {n m : ℕ}
    {C : Submodule F (Fin n → Fin m → F)} {x : Fin n → Fin m → F} (hx : x ∈ C) :
    codeAmp C x = ((Real.sqrt (Nat.card C))⁻¹ : ℂ) := by
  classical
  simp [codeAmp, hx]

theorem codeAmp_of_not_mem {F : Type*} [Field F] {n m : ℕ}
    {C : Submodule F (Fin n → Fin m → F)} {x : Fin n → Fin m → F} (hx : x ∉ C) :
    codeAmp C x = 0 := by
  classical
  simp [codeAmp, hx]

section FieldTrace

variable {p : ℕ} [Fact p.Prime] {F : Type*} [Field F] [Fintype F] [Algebra (ZMod p) F]

/-- The product of cardinalities `|C| * |C^⊥| = |Σ^n|` for any linear code
`C ≤ (Fin n → Fin m → F)`. -/
theorem card_mul_card_dualFoldedCode {n m : ℕ}
    (C : Submodule F (Fin n → Fin m → F)) :
    Nat.card C * Nat.card (dualFoldedCode C) = Fintype.card (Fin n → Fin m → F) := by
  let C0 : Submodule F (Fin (n * m) → F) := C.map (foldLinearEquiv F n m).symm.toLinearMap
  have hC_eq : foldedLinearCode C0 = C := by
    ext z
    rw [mem_foldedLinearCode]
    constructor
    · rintro ⟨w, hw, hwu⟩
      have : w = z := by
        have h1 := congrArg foldWord hwu
        simpa [foldLinearEquiv_symm_apply] using h1
      rwa [← this]
    · intro hz
      exact ⟨z, hz, foldLinearEquiv_symm_apply z⟩
  have hdual_eq : dualFoldedCode C = foldedLinearCode (Submodule.euclideanDual C0) := by
    rw [← hC_eq, foldedLinearCode_euclideanDual]
  have hfin1 : Module.finrank F C = Module.finrank F C0 := by
    rw [← hC_eq, foldedLinearCode_eq_map]
    exact LinearEquiv.finrank_eq
      ((foldLinearEquiv F n m).submoduleMap C0).symm
  have hfin2 : Module.finrank F (dualFoldedCode C) =
      Module.finrank F (Submodule.euclideanDual C0) := by
    rw [hdual_eq, foldedLinearCode_eq_map]
    exact LinearEquiv.finrank_eq
      ((foldLinearEquiv F n m).submoduleMap (Submodule.euclideanDual C0)).symm
  have hadd := Submodule.finrank_add_finrank_euclideanDual C0
  have : Fintype C := Fintype.ofFinite C
  have : Fintype (dualFoldedCode C) := Fintype.ofFinite (dualFoldedCode C)
  rw [Nat.card_eq_fintype_card, Nat.card_eq_fintype_card,
    Module.card_eq_pow_finrank (K := F) (V := C),
    Module.card_eq_pow_finrank (K := F) (V := dualFoldedCode C),
    ← pow_add, hfin1, hfin2, hadd]
  simp only [Fintype.card_pi, Finset.prod_const, Finset.card_univ, Fintype.card_fin]
  rw [← pow_mul, mul_comm]

/-- The QFT of the uniform superposition over a linear code `C` is the uniform superposition over
its Euclidean dual `C^⊥`. -/
theorem qftSpace_codeAmp_eq_dual {n m : ℕ}
    (C : Submodule F (Fin n → Fin m → F)) :
    qftSpace p (codeAmp C) = codeAmp (dualFoldedCode C) := by
  classical
  ext y
  unfold qftSpace codeAmp
  have : Fintype C := Fintype.ofFinite C
  have hsum_eq :
      ∑ x : Fin n → Fin m → F,
        omegaP p (Algebra.trace (ZMod p) F (foldedDot x y)) *
          (if x ∈ C then ((Real.sqrt (Nat.card C))⁻¹ : ℂ) else 0) =
      ((Real.sqrt (Nat.card C))⁻¹ : ℂ) *
        ∑ x : C, omegaP p (Algebra.trace (ZMod p) F (foldedDot x.1 y)) := by
    rw [Finset.mul_sum]
    calc ∑ x : Fin n → Fin m → F,
          omegaP p (Algebra.trace (ZMod p) F (foldedDot x y)) *
            (if x ∈ C then ((Real.sqrt (Nat.card C))⁻¹ : ℂ) else 0)
        = ∑ x ∈ Finset.univ.filter (· ∈ C),
            ((Real.sqrt (Nat.card C))⁻¹ : ℂ) *
              omegaP p (Algebra.trace (ZMod p) F (foldedDot x y)) := by
          rw [Finset.sum_filter]
          refine Finset.sum_congr rfl fun x _ => by split_ifs <;> ring
      _ = ∑ x : C,
            ((Real.sqrt (Nat.card C))⁻¹ : ℂ) *
              omegaP p (Algebra.trace (ZMod p) F (foldedDot x.1 y)) := by
          exact Finset.sum_subtype (Finset.univ.filter (· ∈ C)) (p := (· ∈ C)) (fun x => by simp)
            (fun x => ((Real.sqrt (Nat.card C))⁻¹ : ℂ) *
              omegaP p (Algebra.trace (ZMod p) F (foldedDot x y)))
  let φ : C →ₗ[ZMod p] ZMod p :=
    { toFun := fun x => Algebra.trace (ZMod p) F (foldedDot x.1 y)
      map_add' := fun x₁ x₂ => by
        have h : foldedDot (x₁.1 + x₂.1) y = foldedDot x₁.1 y + foldedDot x₂.1 y := by
          simp only [foldedDot_eq_sum, Pi.add_apply, add_mul, Finset.sum_add_distrib]
        change Algebra.trace (ZMod p) F (foldedDot (x₁.1 + x₂.1) y) = _
        rw [h, map_add]
      map_smul' := fun c x => by
        have h : foldedDot (c • x.1) y = c • foldedDot x.1 y := by
          simp only [foldedDot_eq_sum, Pi.smul_apply]
          rw [Algebra.smul_def, Finset.mul_sum]
          refine Finset.sum_congr rfl fun i _ => ?_
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun j _ => ?_
          rw [Algebra.smul_def]
          ring
        change Algebra.trace (ZMod p) F (foldedDot (c • x.1) y) = _
        rw [h, map_smul]
        rfl }
  have hiff : φ = 0 ↔ y ∈ dualFoldedCode C := by
    rw [mem_dualFoldedCode]
    constructor
    · intro hφ x hx
      by_contra hne
      obtain ⟨b, hb⟩ := exists_trace_mul_ne_zero (p := p) hne
      have hbx : b • x ∈ C := C.smul_mem b hx
      have h0 : φ ⟨b • x, hbx⟩ = 0 := by rw [hφ]; rfl
      have hdot : foldedDot (b • x) y = b * foldedDot x y := by
        simp only [foldedDot_eq_sum, Pi.smul_apply, smul_eq_mul, Finset.mul_sum]
        refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by ring
      apply hb
      rw [mul_comm, ← hdot]
      exact h0
    · intro hy
      ext ⟨x, hx⟩
      simp [φ, hy x hx]
  rw [hsum_eq,
    show (∑ x : C, omegaP p (Algebra.trace (ZMod p) F (foldedDot x.1 y))) =
      ∑ x : C, omegaP p (φ x) from rfl,
    sum_omegaP_linearMap, hiff]
  split_ifs with hy
  · rw [← Nat.card_eq_fintype_card (α := C)]
    have hcard_prod := card_mul_card_dualFoldedCode (F := F) C
    have hC_pos : (0 : ℝ) < Nat.card C := Nat.cast_pos.mpr (Nat.card_pos (α := C))
    have hD_pos : (0 : ℝ) < Nat.card (dualFoldedCode C) :=
      Nat.cast_pos.mpr (Nat.card_pos (α := dualFoldedCode C))
    have hreal :
        (Real.sqrt (Fintype.card (Fin n → Fin m → F)))⁻¹ *
          ((Real.sqrt (Nat.card C))⁻¹ * (Nat.card C : ℝ)) =
        (Real.sqrt (Nat.card (dualFoldedCode C)))⁻¹ := by
      rw [← hcard_prod, Nat.cast_mul, Real.sqrt_mul hC_pos.le]
      have hsq : Real.sqrt (Nat.card C) * Real.sqrt (Nat.card C) = Nat.card C :=
        Real.mul_self_sqrt hC_pos.le
      have h1 : Real.sqrt (Nat.card C) ≠ 0 := (Real.sqrt_pos.mpr hC_pos).ne'
      have h2 : Real.sqrt (Nat.card (dualFoldedCode C)) ≠ 0 := (Real.sqrt_pos.mpr hD_pos).ne'
      field_simp
      linarith [hsq]
    exact_mod_cast hreal
  · simp

end FieldTrace

end FiniteFieldQFT

/-! ### 2. Yamakawa–Zhandry Main Technical Lemma (`lem: main technical`, Lemma 5.1) -/

section MainTechnicalLemma

/-- Unitary `U_add` acting on computational basis states by `|x, e⟩ ↦ |x, x + e⟩`. -/
def unitaryAdd (F : Type*) [Field F] [Fintype F] (n m : ℕ) :
    EuclideanSpace ℂ ((Fin n → Fin m → F) × (Fin n → Fin m → F)) ≃ₗᵢ[ℂ]
      EuclideanSpace ℂ ((Fin n → Fin m → F) × (Fin n → Fin m → F)) :=
  LinearIsometryEquiv.ofBounds
    { toFun := fun ψ => WithLp.toLp 2 fun q => ψ.ofLp (q.1, q.2 - q.1)
      invFun := fun φ => WithLp.toLp 2 fun q => φ.ofLp (q.1, q.1 + q.2)
      left_inv := fun ψ => by ext ⟨x, e⟩; simp
      right_inv := fun φ => by ext ⟨x, z⟩; simp
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl }
    (by
      intro ψ
      rw [← sq_le_sq₀ (norm_nonneg _) (norm_nonneg _), EuclideanSpace.norm_sq_eq,
        EuclideanSpace.norm_sq_eq]
      let e : ((Fin n → Fin m → F) × (Fin n → Fin m → F)) ≃
          ((Fin n → Fin m → F) × (Fin n → Fin m → F)) :=
        { toFun := fun q => (q.1, q.2 - q.1)
          invFun := fun q => (q.1, q.1 + q.2)
          left_inv := fun ⟨_, _⟩ => by simp
          right_inv := fun ⟨_, _⟩ => by simp }
      exact (Fintype.sum_equiv e (fun q => ‖ψ.ofLp (e q)‖ ^ 2) (fun q => ‖ψ.ofLp q‖ ^ 2)
        fun _ => rfl).le)
    (by
      intro φ
      rw [← sq_le_sq₀ (norm_nonneg _) (norm_nonneg _), EuclideanSpace.norm_sq_eq,
        EuclideanSpace.norm_sq_eq]
      let e : ((Fin n → Fin m → F) × (Fin n → Fin m → F)) ≃
          ((Fin n → Fin m → F) × (Fin n → Fin m → F)) :=
        { toFun := fun q => (q.1, q.1 + q.2)
          invFun := fun q => (q.1, q.2 - q.1)
          left_inv := fun ⟨_, _⟩ => by simp
          right_inv := fun ⟨_, _⟩ => by simp }
      exact (Fintype.sum_equiv e (fun q => ‖φ.ofLp (e q)‖ ^ 2) (fun q => ‖φ.ofLp q‖ ^ 2)
        fun _ => rfl).le)

theorem unitaryAdd_apply {F : Type*} [Field F] [Fintype F] {n m : ℕ}
    (ψ : EuclideanSpace ℂ ((Fin n → Fin m → F) × (Fin n → Fin m → F)))
    (q : (Fin n → Fin m → F) × (Fin n → Fin m → F)) :
    (unitaryAdd F n m ψ).ofLp q = ψ.ofLp (q.1, q.2 - q.1) := by rfl

/-- Unitary `U_F` acting on computational basis states by `|x, z⟩ ↦ |x - F_dec z, z⟩`. -/
def unitaryDecode {F : Type*} [Field F] [Fintype F] {n m : ℕ}
    (F_dec : (Fin n → Fin m → F) → (Fin n → Fin m → F)) :
    EuclideanSpace ℂ ((Fin n → Fin m → F) × (Fin n → Fin m → F)) ≃ₗᵢ[ℂ]
      EuclideanSpace ℂ ((Fin n → Fin m → F) × (Fin n → Fin m → F)) :=
  LinearIsometryEquiv.ofBounds
    { toFun := fun ψ => WithLp.toLp 2 fun q => ψ.ofLp (q.1 + F_dec q.2, q.2)
      invFun := fun φ => WithLp.toLp 2 fun q => φ.ofLp (q.1 - F_dec q.2, q.2)
      left_inv := fun ψ => by ext ⟨x, z⟩; simp
      right_inv := fun φ => by ext ⟨u, z⟩; simp
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl }
    (by
      intro ψ
      rw [← sq_le_sq₀ (norm_nonneg _) (norm_nonneg _), EuclideanSpace.norm_sq_eq,
        EuclideanSpace.norm_sq_eq]
      let e : ((Fin n → Fin m → F) × (Fin n → Fin m → F)) ≃
          ((Fin n → Fin m → F) × (Fin n → Fin m → F)) :=
        { toFun := fun q => (q.1 + F_dec q.2, q.2)
          invFun := fun q => (q.1 - F_dec q.2, q.2)
          left_inv := fun ⟨_, _⟩ => by simp
          right_inv := fun ⟨_, _⟩ => by simp }
      exact (Fintype.sum_equiv e (fun q => ‖ψ.ofLp (e q)‖ ^ 2) (fun q => ‖ψ.ofLp q‖ ^ 2)
        fun _ => rfl).le)
    (by
      intro φ
      rw [← sq_le_sq₀ (norm_nonneg _) (norm_nonneg _), EuclideanSpace.norm_sq_eq,
        EuclideanSpace.norm_sq_eq]
      let e : ((Fin n → Fin m → F) × (Fin n → Fin m → F)) ≃
          ((Fin n → Fin m → F) × (Fin n → Fin m → F)) :=
        { toFun := fun q => (q.1 - F_dec q.2, q.2)
          invFun := fun q => (q.1 + F_dec q.2, q.2)
          left_inv := fun ⟨_, _⟩ => by simp
          right_inv := fun ⟨_, _⟩ => by simp }
      exact (Fintype.sum_equiv e (fun q => ‖φ.ofLp (e q)‖ ^ 2) (fun q => ‖φ.ofLp q‖ ^ 2)
        fun _ => rfl).le)

theorem unitaryDecode_apply {F : Type*} [Field F] [Fintype F] {n m : ℕ}
    (F_dec : (Fin n → Fin m → F) → (Fin n → Fin m → F))
    (ψ : EuclideanSpace ℂ ((Fin n → Fin m → F) × (Fin n → Fin m → F)))
    (q : (Fin n → Fin m → F) × (Fin n → Fin m → F)) :
    (unitaryDecode F_dec ψ).ofLp q = ψ.ofLp (q.1 + F_dec q.2, q.2) := by rfl

/-- Unitary `I ⊗ QFT^{-1}` on bipartite code space `Σ^n × Σ^n`. -/
def idTensorQftInv (p : ℕ) [Fact p.Prime] (F : Type*) [Field F] [Fintype F]
    [Algebra (ZMod p) F] (n m : ℕ) :
    EuclideanSpace ℂ ((Fin n → Fin m → F) × (Fin n → Fin m → F)) ≃ₗᵢ[ℂ]
      EuclideanSpace ℂ ((Fin n → Fin m → F) × (Fin n → Fin m → F)) :=
  LinearIsometryEquiv.ofBounds
    { toFun := fun ψ => WithLp.toLp 2 fun q => qftSpaceInv p (fun z => ψ.ofLp (q.1, z)) q.2
      invFun := fun φ => WithLp.toLp 2 fun q => qftSpace p (fun z => φ.ofLp (q.1, z)) q.2
      left_inv := fun ψ => by
        ext ⟨u, z⟩
        exact congrFun (qftSpace_qftSpaceInv (p := p) (fun z' => ψ.ofLp (u, z'))) z
      right_inv := fun φ => by
        ext ⟨u, z⟩
        exact congrFun (qftSpaceInv_qftSpace (p := p) (fun z' => φ.ofLp (u, z'))) z
      map_add' := fun ψ₁ ψ₂ => by
        ext ⟨u, z⟩
        simp only [WithLp.ofLp_add, Pi.add_apply, qftSpaceInv, mul_add, Finset.sum_add_distrib]
      map_smul' := fun c ψ => by
        ext ⟨u, z⟩
        simp only [WithLp.ofLp_smul, Pi.smul_apply, smul_eq_mul, RingHom.id_apply, qftSpaceInv,
          Finset.mul_sum]
        ring_nf
        refine Finset.sum_congr rfl fun x _ => by ring }
    (by
      intro ψ
      rw [← sq_le_sq₀ (norm_nonneg _) (norm_nonneg _), EuclideanSpace.norm_sq_eq,
        EuclideanSpace.norm_sq_eq, Fintype.sum_prod_type, Fintype.sum_prod_type]
      refine Finset.sum_le_sum fun u _ => ?_
      have h := qftSpace_parseval (p := p) (qftSpaceInv p fun z => ψ.ofLp (u, z))
      rw [qftSpace_qftSpaceInv] at h
      exact h.symm.le)
    (by
      intro φ
      rw [← sq_le_sq₀ (norm_nonneg _) (norm_nonneg _), EuclideanSpace.norm_sq_eq,
        EuclideanSpace.norm_sq_eq, Fintype.sum_prod_type, Fintype.sum_prod_type]
      refine Finset.sum_le_sum fun u _ => (qftSpace_parseval (p := p) fun z => φ.ofLp (u, z)).le)

theorem idTensorQftInv_apply {p : ℕ} [Fact p.Prime] {F : Type*} [Field F] [Fintype F]
    [Algebra (ZMod p) F] {n m : ℕ}
    (ψ : EuclideanSpace ℂ ((Fin n → Fin m → F) × (Fin n → Fin m → F)))
    (q : (Fin n → Fin m → F) × (Fin n → Fin m → F)) :
    (idTensorQftInv p F n m ψ).ofLp q = qftSpaceInv p (fun z => ψ.ofLp (q.1, z)) q.2 := by rfl

/-- Unitary `QFT ⊗ QFT` on bipartite code space `Σ^n × Σ^n`. -/
def qftTensorQft (p : ℕ) [Fact p.Prime] (F : Type*) [Field F] [Fintype F]
    [Algebra (ZMod p) F] (n m : ℕ) :
    EuclideanSpace ℂ ((Fin n → Fin m → F) × (Fin n → Fin m → F)) ≃ₗᵢ[ℂ]
      EuclideanSpace ℂ ((Fin n → Fin m → F) × (Fin n → Fin m → F)) :=
  LinearIsometryEquiv.ofBounds
    { toFun := fun ψ => WithLp.toLp 2 fun q =>
        qftSpace p (fun x => qftSpace p (fun e => ψ.ofLp (x, e)) q.2) q.1
      invFun := fun φ => WithLp.toLp 2 fun q =>
        qftSpaceInv p (fun x => qftSpaceInv p (fun e => φ.ofLp (x, e)) q.2) q.1
      left_inv := fun ψ => by
        ext ⟨x, e⟩
        dsimp only [WithLp.ofLp_toLp]
        have h1 : (fun x' => qftSpaceInv p (fun e' =>
            qftSpace p (fun x'' => qftSpace p (fun e'' => ψ.ofLp (x'', e'')) e') x') e) =
            (fun x' => qftSpace p (fun x'' => ψ.ofLp (x'', e)) x') := by
          ext x'
          have hcomm : (fun e' =>
              qftSpace p (fun x'' => qftSpace p (fun e'' => ψ.ofLp (x'', e'')) e') x') =
              qftSpace p (fun e'' => qftSpace p (fun x'' => ψ.ofLp (x'', e'')) x') := by
            ext e'
            simp only [qftSpace, Finset.mul_sum]
            rw [Finset.sum_comm]
            refine Finset.sum_congr rfl fun e'' _ => Finset.sum_congr rfl fun x'' _ => by ring
          rw [hcomm, qftSpaceInv_qftSpace]
        rw [h1, qftSpaceInv_qftSpace]
      right_inv := fun φ => by
        ext ⟨x, e⟩
        dsimp only [WithLp.ofLp_toLp]
        have h1 : (fun x' => qftSpace p (fun e' =>
            qftSpaceInv p (fun x'' => qftSpaceInv p (fun e'' => φ.ofLp (x'', e'')) e') x') e) =
            (fun x' => qftSpaceInv p (fun x'' => φ.ofLp (x'', e)) x') := by
          ext x'
          have hcomm : (fun e' =>
              qftSpaceInv p (fun x'' => qftSpaceInv p (fun e'' => φ.ofLp (x'', e'')) e') x') =
              qftSpaceInv p (fun e'' => qftSpaceInv p (fun x'' => φ.ofLp (x'', e'')) x') := by
            ext e'
            simp only [qftSpaceInv, Finset.mul_sum]
            rw [Finset.sum_comm]
            refine Finset.sum_congr rfl fun e'' _ => Finset.sum_congr rfl fun x'' _ => by ring
          rw [hcomm, qftSpace_qftSpaceInv]
        rw [h1, qftSpace_qftSpaceInv]
      map_add' := fun ψ₁ ψ₂ => by
        ext ⟨x, e⟩
        simp only [WithLp.ofLp_add, Pi.add_apply, qftSpace, mul_add, Finset.sum_add_distrib]
      map_smul' := fun c ψ => by
        ext ⟨x, e⟩
        simp only [WithLp.ofLp_smul, Pi.smul_apply, smul_eq_mul, RingHom.id_apply, qftSpace,
          Finset.mul_sum]
        refine Finset.sum_congr rfl fun x' _ => Finset.sum_congr rfl fun e' _ => by ring }
    (by
      intro ψ
      rw [← sq_le_sq₀ (norm_nonneg _) (norm_nonneg _), EuclideanSpace.norm_sq_eq,
        EuclideanSpace.norm_sq_eq, Fintype.sum_prod_type, Fintype.sum_prod_type]
      calc ∑ x, ∑ e, ‖qftSpace p (fun x' => qftSpace p (fun e' => ψ.ofLp (x', e')) e) x‖ ^ 2
          = ∑ e, ∑ x, ‖qftSpace p (fun x' => qftSpace p (fun e' => ψ.ofLp (x', e')) e) x‖ ^ 2 :=
            Finset.sum_comm
        _ = ∑ e, ∑ x, ‖qftSpace p (fun e' => ψ.ofLp (x, e')) e‖ ^ 2 :=
            Finset.sum_congr rfl fun e _ => qftSpace_parseval (p := p) _
        _ = ∑ x, ∑ e, ‖qftSpace p (fun e' => ψ.ofLp (x, e')) e‖ ^ 2 := Finset.sum_comm
        _ = ∑ x, ∑ e, ‖ψ.ofLp (x, e)‖ ^ 2 :=
            Finset.sum_congr rfl fun x _ => qftSpace_parseval (p := p) _
        _ ≤ _ := le_rfl)
    (by
      intro φ
      rw [← sq_le_sq₀ (norm_nonneg _) (norm_nonneg _), EuclideanSpace.norm_sq_eq,
        EuclideanSpace.norm_sq_eq, Fintype.sum_prod_type, Fintype.sum_prod_type]
      have hinv : ∀ f : (Fin n → Fin m → F) → ℂ, ∑ z, ‖qftSpaceInv p f z‖ ^ 2 = ∑ x, ‖f x‖ ^ 2 := by
        intro f
        have h := qftSpace_parseval (p := p) (qftSpaceInv p f)
        rw [qftSpace_qftSpaceInv] at h
        exact h.symm
      calc ∑ x, ∑ e,
            ‖qftSpaceInv p (fun x' => qftSpaceInv p (fun e' => φ.ofLp (x', e')) e) x‖ ^ 2
          = ∑ e, ∑ x,
              ‖qftSpaceInv p (fun x' => qftSpaceInv p (fun e' => φ.ofLp (x', e')) e) x‖ ^ 2 :=
            Finset.sum_comm
        _ = ∑ e, ∑ x, ‖qftSpaceInv p (fun e' => φ.ofLp (x, e')) e‖ ^ 2 :=
            Finset.sum_congr rfl fun e _ => hinv _
        _ = ∑ x, ∑ e, ‖qftSpaceInv p (fun e' => φ.ofLp (x, e')) e‖ ^ 2 := Finset.sum_comm
        _ = ∑ x, ∑ e, ‖φ.ofLp (x, e)‖ ^ 2 :=
            Finset.sum_congr rfl fun x _ => hinv _
        _ ≤ _ := le_rfl)

variable {p : ℕ} [Fact p.Prime] {F : Type*} [Field F] [Fintype F] [Algebra (ZMod p) F]

theorem qftTensorQft_apply {n m : ℕ}
    (ψ : EuclideanSpace ℂ ((Fin n → Fin m → F) × (Fin n → Fin m → F)))
    (q : (Fin n → Fin m → F) × (Fin n → Fin m → F)) :
    (qftTensorQft p F n m ψ).ofLp q =
      qftSpace p (fun x => qftSpace p (fun e => ψ.ofLp (x, e)) q.2) q.1 := by rfl

theorem qftTensorQft_prodState {n m : ℕ}
    (ψ φ : EuclideanSpace ℂ (Fin n → Fin m → F)) :
    qftTensorQft p F n m (prodState ψ φ) =
      prodState (WithLp.toLp 2 (qftSpace p ψ.ofLp)) (WithLp.toLp 2 (qftSpace p φ.ofLp)) := by
  ext ⟨x, e⟩
  simp only [qftTensorQft_apply, prodState_apply]
  have hinner : ∀ x', qftSpace p (fun e' => ψ.ofLp x' * φ.ofLp e') e =
      ψ.ofLp x' * qftSpace p φ.ofLp e := by
    intro x'
    unfold qftSpace
    rw [Finset.mul_sum, Finset.mul_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun e' _ => by ring
  simp_rw [hinner]
  unfold qftSpace
  rw [mul_assoc, Finset.sum_mul]
  congr 1
  refine Finset.sum_congr rfl fun x' _ => by dsimp only; ring

private theorem sum_filter_sub_compl {α : Type*} [Fintype α] [DecidableEq α]
    (S : Finset α) (P : α → Prop) [DecidablePred P] (f : α → ℂ) :
    (∑ r ∈ Finset.univ.filter P, f r) - (∑ r ∈ Sᶜ.filter P, f r) = ∑ r ∈ S.filter P, f r := by
  have hdisj : Disjoint (S.filter P) (Sᶜ.filter P) :=
    Finset.disjoint_left.mpr fun r h1 h2 =>
      (Finset.mem_compl.mp (Finset.mem_filter.mp h2).1) (Finset.mem_filter.mp h1).1
  have hunion : S.filter P ∪ Sᶜ.filter P = Finset.univ.filter P := by
    ext r
    simp only [Finset.mem_union, Finset.mem_filter, Finset.mem_compl, Finset.mem_univ, true_and]
    tauto
  rw [← hunion, Finset.sum_union hdisj, add_sub_cancel_right]

/-- **Yamakawa–Zhandry Main Technical Lemma** (`lem: main technical`, Lemma 5.1 of [YZ22],
`main.tex:1080-1115`): given `V, W : Σ^n → ℂ`, decoder `F_dec`, and `GOOD ⊆ Σ^n × Σ^n` such that
`F_dec (x + e) = x` on `GOOD`, the state `(I ⊗ QFT^{-1}) U_F U_add (QFT ⊗ QFT) (|ψ⟩|φ⟩)` is within
Euclidean distance `√ε + √δ` of `|Σ|^{n/2} ∑_z (V(z) W(z)) |0⟩|z⟩`. -/
theorem yz_main_technical_lemma [DecidableEq F] {n m : ℕ}
    (V W : (Fin n → Fin m → F) → ℂ)
    (F_dec : (Fin n → Fin m → F) → (Fin n → Fin m → F))
    (GOOD : Finset ((Fin n → Fin m → F) × (Fin n → Fin m → F)))
    (hGOOD : ∀ q ∈ GOOD, F_dec (q.1 + q.2) = q.1)
    {ε δ : ℝ} (_hε0 : 0 ≤ ε) (_hδ0 : 0 ≤ δ)
    (hε : ∑ q ∈ GOODᶜ, ‖qftSpace p V q.1 * qftSpace p W q.2‖ ^ 2 ≤ ε)
    (hδ : ∑ z : Fin n → Fin m → F,
        ‖∑ q ∈ GOODᶜ.filter (fun q => q.1 + q.2 = z),
          qftSpace p V q.1 * qftSpace p W q.2‖ ^ 2 ≤ δ) :
    let ψ : EuclideanSpace ℂ (Fin n → Fin m → F) := WithLp.toLp 2 V
    let φ : EuclideanSpace ℂ (Fin n → Fin m → F) := WithLp.toLp 2 W
    let target : EuclideanSpace ℂ ((Fin n → Fin m → F) × (Fin n → Fin m → F)) :=
      WithLp.toLp 2 fun q =>
        if q.1 = 0 then (Real.sqrt (Fintype.card (Fin n → Fin m → F)) : ℂ) * (V q.2 * W q.2)
        else 0
    ‖idTensorQftInv p F n m (unitaryDecode F_dec (unitaryAdd F n m
        (qftTensorQft p F n m (prodState ψ φ)))) - target‖ ≤
      Real.sqrt ε + Real.sqrt δ := by
  intro ψ φ target
  let U : EuclideanSpace ℂ ((Fin n → Fin m → F) × (Fin n → Fin m → F)) ≃ₗᵢ[ℂ]
      EuclideanSpace ℂ ((Fin n → Fin m → F) × (Fin n → Fin m → F)) :=
    (unitaryAdd F n m).trans ((unitaryDecode F_dec).trans (idTensorQftInv p F n m))
  let α : EuclideanSpace ℂ ((Fin n → Fin m → F) × (Fin n → Fin m → F)) :=
    qftTensorQft p F n m (prodState ψ φ)
  have hα : ∀ q, α.ofLp q = qftSpace p V q.1 * qftSpace p W q.2 := by
    intro ⟨x, e⟩
    rw [show α = prodState (WithLp.toLp 2 (qftSpace p V)) (WithLp.toLp 2 (qftSpace p W)) from
      qftTensorQft_prodState ψ φ]
    simp [prodState_apply]
  let αGood : EuclideanSpace ℂ ((Fin n → Fin m → F) × (Fin n → Fin m → F)) :=
    WithLp.toLp 2 fun q => if q ∈ GOOD then α.ofLp q else 0
  let αBad : EuclideanSpace ℂ ((Fin n → Fin m → F) × (Fin n → Fin m → F)) :=
    WithLp.toLp 2 fun q => if q ∈ GOODᶜ then α.ofLp q else 0
  have hsplit : α = αGood + αBad := by
    ext q
    simp only [WithLp.ofLp_add, Pi.add_apply, αGood, αBad]
    by_cases hq : q ∈ GOOD <;> simp [hq]
  -- Compute `(unitaryDecode F_dec (unitaryAdd F n m αGood))`.
  let βAll : EuclideanSpace ℂ ((Fin n → Fin m → F) × (Fin n → Fin m → F)) :=
    WithLp.toLp 2 fun q =>
      if q.1 = 0 then ∑ x, qftSpace p V x * qftSpace p W (q.2 - x) else 0
  let βBad : EuclideanSpace ℂ ((Fin n → Fin m → F) × (Fin n → Fin m → F)) :=
    WithLp.toLp 2 fun q =>
      if q.1 = 0 then ∑ r ∈ GOODᶜ.filter (fun r => r.1 + r.2 = q.2),
        qftSpace p V r.1 * qftSpace p W r.2
      else 0
  have hGood_map : unitaryDecode F_dec (unitaryAdd F n m αGood) = βAll - βBad := by
    ext ⟨u, z⟩
    simp only [unitaryDecode_apply, unitaryAdd_apply, WithLp.ofLp_sub, Pi.sub_apply, αGood, βAll,
      βBad]
    by_cases hu : u = 0
    · subst hu
      simp only [zero_add, ↓reduceIte]
      have hsum_all :
          ∑ x, qftSpace p V x * qftSpace p W (z - x) =
            ∑ r ∈ (Finset.univ : Finset ((Fin n → Fin m → F) × (Fin n → Fin m → F))).filter
              (fun r => r.1 + r.2 = z), qftSpace p V r.1 * qftSpace p W r.2 := by
        refine Finset.sum_nbij' (fun x => (x, z - x)) (fun r => r.1) ?_ ?_ ?_ ?_ ?_
        · intro x _; simp
        · intro _ _; exact Finset.mem_coe.mpr (Finset.mem_univ _)
        · intro _ _; rfl
        · intro r hr
          have hrz : r.1 + r.2 = z := (Finset.mem_filter.mp (Finset.mem_coe.mp hr)).2
          ext <;> simp [← hrz]
        · intro _ _; rfl
      rw [hsum_all, sum_filter_sub_compl GOOD (fun r => r.1 + r.2 = z)]
      by_cases hmem : (F_dec z, z - F_dec z) ∈ GOOD
      · simp only [hmem, ↓reduceIte, hα]
        symm
        refine Finset.sum_eq_single (F_dec z, z - F_dec z) ?_ ?_
        · intro r hr hne
          exfalso
          obtain ⟨hrG, hrz⟩ := Finset.mem_filter.mp hr
          have hfr : F_dec z = r.1 := by rw [← hrz]; exact hGOOD r hrG
          exact hne (Prod.ext hfr.symm (by rw [hfr, ← hrz]; simp))
        · intro hnot
          exact absurd (Finset.mem_filter.mpr ⟨hmem, by simp⟩) hnot
      · simp only [hmem, ↓reduceIte]
        symm
        refine Finset.sum_eq_zero fun r hr => ?_
        exfalso
        obtain ⟨hrG, hrz⟩ := Finset.mem_filter.mp hr
        have hfr : F_dec z = r.1 := by rw [← hrz]; exact hGOOD r hrG
        have hreq : r = (F_dec z, z - F_dec z) :=
          Prod.ext hfr.symm (by rw [hfr, ← hrz]; simp)
        exact hmem (hreq ▸ hrG)
    · simp only [hu, ↓reduceIte, sub_self]
      have hnot : (u + F_dec z, z - (u + F_dec z)) ∉ GOOD := by
        intro hmem
        have h1 := hGOOD _ hmem
        simp only [add_sub_cancel] at h1
        have h2 : u + F_dec z = 0 + F_dec z := by simpa using h1.symm
        exact hu (add_right_cancel h2)
      simp only [hnot, ↓reduceIte]
  have htarget_eq : idTensorQftInv p F n m βAll = target := by
    ext ⟨u, z⟩
    simp only [idTensorQftInv_apply, βAll, target]
    split_ifs with hu
    · exact qftSpaceInv_conv (p := p) V W z
    · simp [qftSpaceInv]
  have hdiff :
      idTensorQftInv p F n m (unitaryDecode F_dec (unitaryAdd F n m α)) - target =
        U αBad - idTensorQftInv p F n m βBad := by
    have h1 : idTensorQftInv p F n m (unitaryDecode F_dec (unitaryAdd F n m α)) = U α := rfl
    rw [h1, hsplit, map_add]
    have h2 : U αGood = target - idTensorQftInv p F n m βBad := by
      change idTensorQftInv p F n m (unitaryDecode F_dec (unitaryAdd F n m αGood)) = _
      rw [hGood_map, map_sub, htarget_eq]
    rw [h2]
    abel
  have hnorm_bad : ‖αBad‖ ≤ Real.sqrt ε := by
    refine Real.le_sqrt_of_sq_le ?_
    rw [EuclideanSpace.norm_sq_eq]
    have hsum : ∑ q, ‖αBad.ofLp q‖ ^ 2 =
      ∑ q ∈ GOODᶜ, ‖qftSpace p V q.1 * qftSpace p W q.2‖ ^ 2 := by
      rw [← Finset.sum_filter_add_sum_filter_not (s := Finset.univ) (p := (· ∈ GOODᶜ))]
      have h0 : ∑ q ∈ Finset.univ.filter (· ∉ GOODᶜ), ‖αBad.ofLp q‖ ^ 2 = 0 :=
        Finset.sum_eq_zero fun q hq => by
          have hnot : q ∉ GOODᶜ := (Finset.mem_filter.mp hq).2
          simp [αBad, hnot]
      rw [h0, add_zero, show Finset.univ.filter (· ∈ GOODᶜ) = GOODᶜ by ext q; simp]
      refine Finset.sum_congr rfl fun q hq => by simp [αBad, hq, hα]
    rw [hsum]
    exact hε
  have hnorm_beta : ‖βBad‖ ≤ Real.sqrt δ := by
    refine Real.le_sqrt_of_sq_le ?_
    rw [EuclideanSpace.norm_sq_eq, Fintype.sum_prod_type]
    rw [Finset.sum_eq_single (0 : Fin n → Fin m → F)]
    · simpa [βBad] using hδ
    · intro u _ hu
      refine Finset.sum_eq_zero fun z _ => by simp [βBad, hu]
    · intro h; exact absurd (Finset.mem_univ _) h
  calc ‖idTensorQftInv p F n m (unitaryDecode F_dec (unitaryAdd F n m α)) - target‖
      = ‖U αBad - idTensorQftInv p F n m βBad‖ := by rw [hdiff]
    _ ≤ ‖U αBad‖ + ‖idTensorQftInv p F n m βBad‖ := norm_sub_le _ _
    _ = ‖αBad‖ + ‖βBad‖ := by rw [U.norm_map, (idTensorQftInv p F n m).norm_map]
    _ ≤ Real.sqrt ε + Real.sqrt δ := add_le_add hnorm_bad hnorm_beta

end MainTechnicalLemma

end Papers.arxiv_2411_03296
