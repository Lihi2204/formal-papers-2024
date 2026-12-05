module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Yinghao Ma, Jiaxi Su, Dong-Ling Deng,
   "Classical Verification of Quantum Learning Advantages with Noises", arXiv:2411.09210,
   https://arxiv.org/abs/2411.09210. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import CslibFrontier.Computability.Circuit.Quantum.Basic
public import CslibFrontier.Foundations.Quantum.DensityMatrix
public import Papers.arxiv_2411_09210.Defs

import CslibFrontier.Probability.PMF.Uniform
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Quantum Fourier Sampling Circuit and Depolarizing Noise Reduction

This module formalizes the quantum example state (Eq. (1)), the noise-free quantum Fourier
sampling (QFS) circuit and its measurement distribution (Eq. (2)), and the depolarizing noise
channel reduction to an effective independent bit-flip model (Eqs. (5)–(6)) from arXiv:2411.09210.

## Main definitions

* `Papers.arxiv_2411_09210.quantumExampleState`: quantum example superposition
  `|ψ_f⟩ = 2^{-n/2} ∑_x |x, f(x)⟩` (Eq. (1)).
* `Papers.arxiv_2411_09210.qfsCircuit`: `(n + 1)`-qubit Hadamard layer `H^{⊗(n+1)}`.
* `Papers.arxiv_2411_09210.depolarizingChannel`: single-qubit depolarizing channel
  `Λ_dep(ρ) = (1 - η_dep) ρ + (η_dep / 2) I`.
* `Papers.arxiv_2411_09210.effFlipRate`, `Papers.arxiv_2411_09210.effQfsDist`,
  `Papers.arxiv_2411_09210.depolarizedQfsJoint`: effective bit-flip rate, effective clean
  distribution `p_{0,eff}`, and noisy `(n + 1)`-qubit QFS outcome distribution.

## Main results

* `Papers.arxiv_2411_09210.quantumExampleState_measure_eq_randomExample`: measuring `|ψ_f⟩`
  in the computational basis reproduces the classical random example oracle `(x, f(x))`.
* `Papers.arxiv_2411_09210.qfs_output_state`: exact Eq. (2) amplitude identity for
  `H^{⊗(n+1)} |ψ_f⟩`.
* `Papers.arxiv_2411_09210.qfs_measure_last_true_prob` and
  `Papers.arxiv_2411_09210.qfs_measure_cond_last_true`: `Pr[y = 1] = 1/2` and the
  conditional distribution on the first `n` qubits given `y = 1` is `p₀(s) = |ĝ(s)|²`.
* `Papers.arxiv_2411_09210.depolarizingChannel_hadamard_comp` and
  `Papers.arxiv_2411_09210.depolarizedQfs_cond_last_true`: exact reduction of the
  depolarizing-noise QFS circuit to Eqs. (5)–(6).
-/

public section

namespace Papers.arxiv_2411_09210

open Cslib Cslib.BitString Cslib.Probability Cslib.Quantum Finset Matrix
open scoped BigOperators ENNReal ComplexOrder

/-! ### Quantum example state (Eq. (1)) -/

/-- The quantum example state `|ψ_f⟩ = 2^{-n/2} ∑_{x ∈ {0,1}ⁿ} |x, f(x)⟩` (Eq. (1) in
`main.tex:140`). -/
noncomputable def quantumExampleState {n : ℕ} (f : BooleanFunction n) : Qubits (n + 1) :=
  (((Real.sqrt (2 ^ n : ℝ))⁻¹ : ℝ) : ℂ) • ∑ x : BitString n, ket (snocBit x (f x))

theorem quantumExampleState_ofLp {n : ℕ} (f : BooleanFunction n) (z : BitString (n + 1)) :
    (quantumExampleState f).ofLp z =
      if z (Fin.last n) = f (prefixBits (Nat.le_succ n) z) then
        (((Real.sqrt (2 ^ n : ℝ))⁻¹ : ℝ) : ℂ)
      else 0 := by
  simp only [quantumExampleState, WithLp.ofLp_smul, Pi.smul_apply, smul_eq_mul,
    WithLp.ofLp_sum, Finset.sum_apply, ket_apply]
  have huniq :
      (∑ x : BitString n, if z = snocBit x (f x) then (1 : ℂ) else 0) =
        if z (Fin.last n) = f (prefixBits (Nat.le_succ n) z) then 1 else 0 := by
    rw [Finset.sum_eq_single (prefixBits (Nat.le_succ n) z)]
    · have hiff : (z = snocBit (prefixBits (Nat.le_succ n) z) (f (prefixBits (Nat.le_succ n) z))) ↔
          z (Fin.last n) = f (prefixBits (Nat.le_succ n) z) := by
        constructor
        · intro h
          have := congrFun h (Fin.last n)
          simpa [snocBit_last] using this
        · intro h
          rw [← h, snocBit_prefixBits_last]
      simp [hiff]
    · intro x _ hx
      have hne : z ≠ snocBit x (f x) := by
        intro hEq
        apply hx
        rw [hEq, prefixBits_le_succ_snocBit]
      simp [hne]
    · intro h; exact absurd (Finset.mem_univ _) h
  rw [huniq]
  split_ifs <;> simp

theorem norm_quantumExampleState {n : ℕ} (f : BooleanFunction n) :
    ‖quantumExampleState f‖ = 1 := by
  have hsq : ‖quantumExampleState f‖ ^ 2 = 1 := by
    rw [EuclideanSpace.norm_sq_eq]
    let hsplit : (BitString (n + 1)) ≃ (BitString n × Bool) :=
      { toFun := fun z => (prefixBits (Nat.le_succ n) z, z (Fin.last n))
        invFun := fun p => snocBit p.1 p.2
        left_inv := fun z => snocBit_prefixBits_last z
        right_inv := fun ⟨x, b⟩ =>
          Prod.ext (prefixBits_le_succ_snocBit x b) (snocBit_last x b) }
    rw [← Fintype.sum_equiv hsplit.symm _ (fun z => ‖(quantumExampleState f).ofLp z‖ ^ 2)
      (fun _ => rfl), Fintype.sum_prod_type]
    have hterm : ∀ x : BitString n,
        ∑ b : Bool, ‖(quantumExampleState f).ofLp (snocBit x b)‖ ^ 2 = (2 ^ n : ℝ)⁻¹ := by
      intro x
      rw [Fintype.sum_bool]
      have hval : ∀ b : Bool,
          ‖(quantumExampleState f).ofLp (snocBit x b)‖ ^ 2 =
            if b = f x then (2 ^ n : ℝ)⁻¹ else 0 := by
        intro b
        rw [quantumExampleState_ofLp]
        simp only [prefixBits_le_succ_snocBit, snocBit_last]
        split_ifs
        · rw [Complex.norm_real, Real.norm_of_nonneg (by positivity), inv_pow,
            Real.sq_sqrt (by positivity)]
        · simp
      rw [hval true, hval false]
      cases f x <;> simp
    have hsum :
        (∑ x : BitString n, ∑ b : Bool, ‖(quantumExampleState f).ofLp (hsplit.symm (x, b))‖ ^ 2) =
          ∑ x : BitString n, (2 ^ n : ℝ)⁻¹ :=
      Finset.sum_congr rfl fun x _ => hterm x
    rw [hsum]
    simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fun, Fintype.card_fin,
      Fintype.card_bool, nsmul_eq_mul, Nat.cast_pow, Nat.cast_ofNat]
    exact mul_inv_cancel₀ (by positivity)
  nlinarith [norm_nonneg (quantumExampleState f)]

/-- Measuring `|ψ_f⟩` in the computational basis yields `(x, f(x))` with `x ~ U_n`
(`main.tex:142`). -/
theorem quantumExampleState_measure_eq_randomExample {n : ℕ} (f : BooleanFunction n) :
    Quantum.measure (quantumExampleState f) (norm_quantumExampleState f) =
      (PMF.uniformOfFintype (BitString n)).map (fun x => snocBit x (f x)) := by
  classical
  ext z
  rw [Quantum.measure_apply, quantumExampleState_ofLp, PMF.map_apply, tsum_fintype]
  have hcard : (Fintype.card (BitString n) : ENNReal) = (2 : ENNReal) ^ n := by
    rw [Fintype.card_fun, Fintype.card_fin, Fintype.card_bool]
    norm_num
  have huniq :
      (∑ x : BitString n,
        if z = snocBit x (f x) then PMF.uniformOfFintype (BitString n) x else 0) =
      if z (Fin.last n) = f (prefixBits (Nat.le_succ n) z) then ((2 : ENNReal) ^ n)⁻¹ else 0 := by
    rw [Finset.sum_eq_single (prefixBits (Nat.le_succ n) z)]
    · have hiff : (z = snocBit (prefixBits (Nat.le_succ n) z) (f (prefixBits (Nat.le_succ n) z))) ↔
          z (Fin.last n) = f (prefixBits (Nat.le_succ n) z) := by
        constructor
        · intro h
          have := congrFun h (Fin.last n)
          simpa [snocBit_last] using this
        · intro h
          rw [← h, snocBit_prefixBits_last]
      by_cases hz : z (Fin.last n) = f (prefixBits (Nat.le_succ n) z)
      · rw [ite_eq_left_iff.mpr fun hc => absurd (hiff.mpr hz) hc,
          ite_eq_left_iff.mpr fun hc => absurd hz hc, PMF.uniformOfFintype_apply, hcard]
      · rw [ite_eq_right_iff.mpr fun hc => absurd (hiff.mp hc) hz,
          ite_eq_right_iff.mpr fun hc => absurd hc hz]
    · intro x _ hx
      have hne : z ≠ snocBit x (f x) := by
        intro hEq
        apply hx
        rw [hEq, prefixBits_le_succ_snocBit]
      simp [hne]
    · intro h; exact absurd (Finset.mem_univ _) h
  have hcongr :
      (∑ b : BitString n, @ite ℝ≥0∞ (z = snocBit b (f b)) (Classical.propDecidable _)
        (PMF.uniformOfFintype (BitString n) b) 0) =
      if z (Fin.last n) = f (prefixBits (Nat.le_succ n) z) then ((2 : ENNReal) ^ n)⁻¹ else 0 := by
    refine (Finset.sum_congr rfl fun x _ => ?_).trans huniq
    by_cases h : z = snocBit x (f x) <;> simp [h]
  rw [hcongr]
  split_ifs
  · rw [Complex.norm_real, Real.norm_of_nonneg (by positivity), inv_pow,
      Real.sq_sqrt (by positivity), ENNReal.ofReal_inv_of_pos (by positivity)]
    norm_cast
  · simp

/-! ### Noise-free QFS circuit (Eq. (2)) -/

/-- A single Hadamard gate placed on wire `i` of an `m`-qubit register. -/
noncomputable def hadamardOn {m : ℕ} (i : Fin m) : PlacedGate m where
  arity := 1
  gate := Gate.hadamard
  wires := ⟨fun _ => i, fun a b _ => Subsingleton.elim a b⟩

/-- Applying a Hadamard gate on wire `i` transforms amplitude `y` via the `i`-th bit flip. -/
theorem eval_hadamardOn_ofLp {m : ℕ} (i : Fin m) (ψ : Qubits m) (y : BitString m) :
    ((hadamardOn i).eval ψ).ofLp y =
      (((Real.sqrt 2)⁻¹ : ℝ) : ℂ) *
        (ψ.ofLp (Function.update y i false) +
          (if y i then (-1 : ℂ) else 1) * ψ.ofLp (Function.update y i true)) := by
  rw [PlacedGate.eval, unitaryEquiv_apply, Matrix.mulVec, dotProduct]
  have hrow : ∀ x : BitString m,
      ((hadamardOn i).matrix : Matrix _ _ ℂ) y x * ψ.ofLp x =
        if x = Function.update y i false then
          (((Real.sqrt 2)⁻¹ : ℝ) : ℂ) * ψ.ofLp (Function.update y i false)
        else if x = Function.update y i true then
          (((Real.sqrt 2)⁻¹ : ℝ) : ℂ) *
            ((if y i then (-1 : ℂ) else 1) * ψ.ofLp (Function.update y i true))
        else 0 := by
    intro x
    rw [PlacedGate.matrix_apply]
    by_cases hagree : ∀ j : Fin m, (¬∃ a, (hadamardOn i).wires a = j) → y j = x j
    · rw [ite_eq_left_iff.mpr fun hc => absurd hagree hc]
      have hcond : ∀ j : Fin m, j ≠ i → x j = y j := by
        intro j hj
        exact (hagree j (by rintro ⟨_, rfl⟩; exact hj rfl)).symm
      have hx_cases : x = Function.update y i false ∨ x = Function.update y i true := by
        cases hxi : x i
        · left
          funext j
          by_cases hj : j = i
          · subst hj; simp [hxi]
          · simp [Function.update_of_ne hj, hcond j hj]
        · right
          funext j
          by_cases hj : j = i
          · subst hj; simp [hxi]
          · simp [Function.update_of_ne hj, hcond j hj]
      have hne_ft : Function.update y i false ≠ Function.update y i true := by
        intro h
        have := congrFun h i
        simp at this
      have hgate :
          ((hadamardOn i).gate : Matrix _ _ ℂ) (y ∘ (hadamardOn i).wires)
            (x ∘ (hadamardOn i).wires) =
          (if y i && x i then (-1 : ℂ) else 1) * (((Real.sqrt 2)⁻¹ : ℝ) : ℂ) := by
        exact Gate.hadamard_apply (y ∘ (hadamardOn i).wires) (x ∘ (hadamardOn i).wires)
      rw [hgate]
      rcases hx_cases with rfl | rfl
      · simp
      · rw [ite_eq_right_iff.mpr fun hc => absurd hc hne_ft.symm,
          ite_eq_left_iff.mpr fun hc => absurd rfl hc, Function.update_self, Bool.and_true]
        ring
    · rw [ite_eq_right_iff.mpr fun hc => absurd hc hagree]
      have hne0 : x ≠ Function.update y i false := by
        rintro rfl
        apply hagree
        intro j hj
        have hji : j ≠ i := fun h => hj ⟨⟨0, Nat.zero_lt_one⟩, h.symm⟩
        simp [Function.update_of_ne hji]
      have hne1 : x ≠ Function.update y i true := by
        rintro rfl
        apply hagree
        intro j hj
        have hji : j ≠ i := fun h => hj ⟨⟨0, Nat.zero_lt_one⟩, h.symm⟩
        simp [Function.update_of_ne hji]
      simp [hne0, hne1]
  simp_rw [hrow]
  have hne_ft : Function.update y i false ≠ Function.update y i true := by
    intro h
    have := congrFun h i
    simp at this
  rw [Finset.sum_ite, Finset.sum_ite]
  simp only [Finset.sum_const_zero, add_zero]
  have hf1 : (Finset.univ.filter fun x : BitString m => x = Function.update y i false) =
      {Function.update y i false} := by
    ext x; simp
  have hf2 : ((Finset.univ.filter fun x : BitString m => ¬x = Function.update y i false).filter
      fun x => x = Function.update y i true) = {Function.update y i true} := by
    ext x
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton]
    constructor
    · exact fun h => h.2
    · rintro rfl; exact ⟨hne_ft.symm, rfl⟩
  rw [hf1, hf2, Finset.sum_singleton, Finset.sum_singleton]
  ring

/-- Prefix Hadamard circuit applying `H` to wires `0, 1, ..., k - 1` of an `m`-qubit register. -/
noncomputable def hadamardPrefix {m : ℕ} : (k : ℕ) → k ≤ m → Circuit m
  | 0, _ => []
  | k + 1, hk =>
    hadamardPrefix k (Nat.le_of_succ_le hk) ++ [hadamardOn ⟨k, hk⟩]

theorem length_hadamardPrefix {m k : ℕ} (hk : k ≤ m) :
    (hadamardPrefix k hk).length = k := by
  induction k with
  | zero => rfl
  | succ k ih =>
    simp [hadamardPrefix, ih (Nat.le_of_succ_le hk)]

private theorem eval_hadamardPrefix_ofLp {m : ℕ} :
    ∀ (k : ℕ) (hk : k ≤ m) (ψ : Qubits m) (y : BitString m),
      (Circuit.eval (hadamardPrefix k hk) ψ).ofLp y =
        (((Real.sqrt 2)⁻¹ : ℝ) : ℂ) ^ k *
          ∑ x : BitString m,
            (if ∀ j : Fin m, k ≤ j.1 → x j = y j then
              (∏ j : Fin k, if y ⟨j.1, Nat.lt_of_lt_of_le j.2 hk⟩ &&
                x ⟨j.1, Nat.lt_of_lt_of_le j.2 hk⟩ then (-1 : ℂ) else 1) * ψ.ofLp x
            else 0)
  | 0, hk, ψ, y => by
    simp only [hadamardPrefix, Circuit.eval_nil, pow_zero, one_mul, Finset.univ_eq_empty,
      Finset.prod_empty, one_mul]
    rw [Finset.sum_eq_single y]
    · simp
    · intro x _ hxy
      have hnot : ¬∀ j : Fin m, x j = y j := fun h => hxy (funext h)
      simp [hnot]
    · intro h; exact absurd (Finset.mem_univ _) h
  | k + 1, hk, ψ, y => by
    have hk' : k ≤ m := Nat.le_of_succ_le hk
    rw [hadamardPrefix, Circuit.eval_append, Circuit.eval_cons, Circuit.eval_nil,
      eval_hadamardOn_ofLp]
    let i : Fin m := ⟨k, hk⟩
    rw [eval_hadamardPrefix_ofLp k hk' ψ (Function.update y i false),
      eval_hadamardPrefix_ofLp k hk' ψ (Function.update y i true)]
    have hsum_split :
        (∑ x : BitString m,
          if ∀ j : Fin m, k + 1 ≤ j.1 → x j = y j then
            (∏ j : Fin (k + 1), if y ⟨j.1, Nat.lt_of_lt_of_le j.2 hk⟩ &&
              x ⟨j.1, Nat.lt_of_lt_of_le j.2 hk⟩ then (-1 : ℂ) else 1) * ψ.ofLp x
          else 0) =
        (∑ x : BitString m,
          if ∀ j : Fin m, k ≤ j.1 → x j = Function.update y i false j then
            (∏ j : Fin k, if Function.update y i false ⟨j.1, Nat.lt_of_lt_of_le j.2 hk'⟩ &&
              x ⟨j.1, Nat.lt_of_lt_of_le j.2 hk'⟩ then (-1 : ℂ) else 1) * ψ.ofLp x
          else 0) +
        (if y i then (-1 : ℂ) else 1) *
        (∑ x : BitString m,
          if ∀ j : Fin m, k ≤ j.1 → x j = Function.update y i true j then
            (∏ j : Fin k, if Function.update y i true ⟨j.1, Nat.lt_of_lt_of_le j.2 hk'⟩ &&
              x ⟨j.1, Nat.lt_of_lt_of_le j.2 hk'⟩ then (-1 : ℂ) else 1) * ψ.ofLp x
          else 0) := by
      rw [Finset.mul_sum, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun x _ => ?_
      have hprod_lt : ∀ (b : Bool),
          (∏ j : Fin k, if Function.update y i b ⟨j.1, Nat.lt_of_lt_of_le j.2 hk'⟩ &&
            x ⟨j.1, Nat.lt_of_lt_of_le j.2 hk'⟩ then (-1 : ℂ) else 1) =
          (∏ j : Fin k, if y ⟨j.1, Nat.lt_of_lt_of_le j.2 hk'⟩ &&
            x ⟨j.1, Nat.lt_of_lt_of_le j.2 hk'⟩ then (-1 : ℂ) else 1) := by
        intro b
        refine Finset.prod_congr rfl fun j _ => ?_
        have hne : (⟨j.1, Nat.lt_of_lt_of_le j.2 hk'⟩ : Fin m) ≠ i := by
          intro h
          have : j.1 = k := congrArg Fin.val h
          omega
        simp [Function.update_of_ne hne]
      rw [hprod_lt false, hprod_lt true]
      have hcond_eq : ∀ (b : Bool),
          (∀ j : Fin m, k ≤ j.1 → x j = Function.update y i b j) ↔
          ((∀ j : Fin m, k + 1 ≤ j.1 → x j = y j) ∧ x i = b) := by
        intro b
        constructor
        · intro h
          refine ⟨fun j hj => ?_, ?_⟩
          · have hne : j ≠ i := fun heq => by
              have : j.1 = k := congrArg Fin.val heq
              omega
            simpa [Function.update_of_ne hne] using h j (by omega)
          · simpa [Function.update_self] using h i le_rfl
        · rintro ⟨hgt, hi⟩ j hj
          by_cases hji : j = i
          · subst hji; simpa [Function.update_self] using hi
          · have hj1 : k + 1 ≤ j.1 := by
              have : j.1 ≠ k := fun h => hji (Fin.ext h)
              omega
            simpa [Function.update_of_ne hji] using hgt j hj1
      by_cases hgt : ∀ j : Fin m, k + 1 ≤ j.1 → x j = y j
      · rw [ite_eq_left_iff.mpr fun hc => absurd hgt hc, Fin.prod_univ_castSucc]
        cases hxi : x i
        · have hf : ∀ j : Fin m, k ≤ j.1 → x j = Function.update y i false j :=
            (hcond_eq false).mpr ⟨hgt, hxi⟩
          have ht : ¬∀ j : Fin m, k ≤ j.1 → x j = Function.update y i true j := by
            intro h
            have h1 := ((hcond_eq true).mp h).2
            rw [hxi] at h1
            exact Bool.false_ne_true h1
          rw [ite_eq_left_iff.mpr fun hc => absurd hf hc,
            ite_eq_right_iff.mpr fun hc => absurd hc ht]
          have hlast : (⟨(Fin.last k).1, Nat.lt_of_lt_of_le (Fin.last k).2 hk⟩ : Fin m) = i := rfl
          rw [hlast, hxi, Bool.and_false]
          simp only [Bool.false_eq_true, ite_false, mul_one, mul_zero, add_zero]
          rfl
        · have hf : ¬∀ j : Fin m, k ≤ j.1 → x j = Function.update y i false j := by
            intro h
            have h1 := ((hcond_eq false).mp h).2
            rw [hxi] at h1
            exact Bool.false_ne_true h1.symm
          have ht : ∀ j : Fin m, k ≤ j.1 → x j = Function.update y i true j :=
            (hcond_eq true).mpr ⟨hgt, hxi⟩
          rw [ite_eq_right_iff.mpr fun hc => absurd hc hf,
            ite_eq_left_iff.mpr fun hc => absurd ht hc]
          have hlast : (⟨(Fin.last k).1, Nat.lt_of_lt_of_le (Fin.last k).2 hk⟩ : Fin m) = i := rfl
          rw [hlast, hxi, Bool.and_true, zero_add]
          have hcast :
              (∏ j : Fin k, if y ⟨(j.castSucc).1, Nat.lt_of_lt_of_le j.castSucc.2 hk⟩ &&
                x ⟨(j.castSucc).1, Nat.lt_of_lt_of_le j.castSucc.2 hk⟩ then (-1 : ℂ) else 1) =
              ∏ j : Fin k, if y ⟨j.1, Nat.lt_of_lt_of_le j.2 hk'⟩ &&
                x ⟨j.1, Nat.lt_of_lt_of_le j.2 hk'⟩ then (-1 : ℂ) else 1 := rfl
          rw [hcast]
          ring
      · have hf : ¬∀ j : Fin m, k ≤ j.1 → x j = Function.update y i false j := by
          intro h; exact hgt ((hcond_eq false).mp h).1
        have ht : ¬∀ j : Fin m, k ≤ j.1 → x j = Function.update y i true j := by
          intro h; exact hgt ((hcond_eq true).mp h).1
        rw [ite_eq_right_iff.mpr fun hc => absurd hc hgt,
          ite_eq_right_iff.mpr fun hc => absurd hc hf,
          ite_eq_right_iff.mpr fun hc => absurd hc ht]
        ring
    rw [hsum_split]
    ring

/-- The `(n + 1)`-qubit QFS circuit `H^{⊗(n+1)}` (`main.tex:144-149`). -/
noncomputable def qfsCircuit (n : ℕ) : Circuit (n + 1) :=
  hadamardPrefix (n + 1) le_rfl

/-- The QFS circuit uses `n + 1 = O(n)` single-qubit Hadamard gates (`main.tex:149`). -/
theorem qfsCircuit_length (n : ℕ) : (qfsCircuit n).length = n + 1 :=
  length_hadamardPrefix le_rfl

/-- **Exact QFS output state (Eq. (2) in `main.tex:146`)**:
`H^{⊗(n+1)} |ψ_f⟩ = (1/√2)(|0, 0⟩ + ∑_{s ∈ {0,1}ⁿ} ĝ(s) |s, 1⟩)`. -/
theorem qfs_output_state {n : ℕ} (f : BooleanFunction n) (s : BitString n) (y : Bool) :
    (Circuit.eval (qfsCircuit n) (quantumExampleState f)).ofLp (snocBit s y) =
      (((Real.sqrt 2)⁻¹ : ℝ) : ℂ) *
        if y then (fourierHat f s : ℂ) else if s = 0 then 1 else 0 := by
  rw [qfsCircuit, eval_hadamardPrefix_ofLp (n + 1) le_rfl]
  have htriv : ∀ x : BitString (n + 1), (∀ j : Fin (n + 1), n + 1 ≤ j.1 → x j = snocBit s y j) :=
    fun x j hj => absurd hj (not_le_of_gt j.2)
  have hsum_triv :
      (∑ x : BitString (n + 1),
        if ∀ j : Fin (n + 1), n + 1 ≤ j.1 → x j = snocBit s y j then
          (∏ j : Fin (n + 1), if snocBit s y j && x j then (-1 : ℂ) else 1) *
            (quantumExampleState f).ofLp x
        else 0) =
      ∑ x : BitString (n + 1),
        (∏ j : Fin (n + 1), if snocBit s y j && x j then (-1 : ℂ) else 1) *
          (quantumExampleState f).ofLp x :=
    Finset.sum_congr rfl fun x _ => ite_eq_left_iff.mpr fun hc => absurd (htriv x) hc
  rw [hsum_triv]
  simp_rw [quantumExampleState_ofLp]
  let hsplit : (BitString (n + 1)) ≃ (BitString n × Bool) :=
    { toFun := fun w => (prefixBits (Nat.le_succ n) w, w (Fin.last n))
      invFun := fun p => snocBit p.1 p.2
      left_inv := fun w => snocBit_prefixBits_last w
      right_inv := fun ⟨x, b⟩ => Prod.ext (prefixBits_le_succ_snocBit x b) (snocBit_last x b) }
  rw [← Fintype.sum_equiv hsplit.symm _ _ (fun _ => rfl), Fintype.sum_prod_type]
  have hinner : ∀ x : BitString n,
      (∑ b : Bool,
        (∏ j : Fin (n + 1), if snocBit s y j && snocBit x b j then (-1 : ℂ) else 1) *
          (if (snocBit x b) (Fin.last n) = f (prefixBits (Nat.le_succ n) (snocBit x b)) then
            (((Real.sqrt (2 ^ n : ℝ))⁻¹ : ℝ) : ℂ)
          else 0)) =
      (((Real.sqrt (2 ^ n : ℝ))⁻¹ : ℝ) : ℂ) *
        ((chiBit s x : ℂ) * if y then (signOfBool f x : ℂ) else 1) := by
    intro x
    simp only [prefixBits_le_succ_snocBit, snocBit_last]
    rw [Fintype.sum_bool]
    have hprod_eq : ∀ b : Bool,
        (∏ j : Fin (n + 1), if snocBit s y j && snocBit x b j then (-1 : ℂ) else 1) =
          (chiBit s x : ℂ) * (if y && b then (-1 : ℂ) else 1) := by
      intro b
      rw [Fin.prod_univ_castSucc]
      simp only [snocBit_castSucc, snocBit_last]
      congr 1
      rw [chiBit_eq_prod_univ]
      push_cast
      refine Finset.prod_congr rfl fun j _ => ?_
      cases hsj : s j <;> cases hxj : x j <;> simp
    have hpick : ∀ b : Bool,
        (if y && b then (-1 : ℂ) else 1) = if y then (signVal b : ℂ) else 1 := by
      intro b
      cases y <;> cases b <;> simp [signVal_false, signVal_true]
    rw [hprod_eq true, hprod_eq false, hpick true, hpick false]
    have hsig : signOfBool f x = signVal (f x) := by
      rw [signOfBool_eq_one_sub_two_mul, signVal_eq_one_sub_two_mul_bitVal]
    rw [hsig]
    cases f x
    · simp only [Bool.true_eq_false, ite_false, ite_true, mul_zero, zero_add]
      ring
    · simp only [ite_true, Bool.false_eq_true, ite_false, mul_zero, add_zero]
      ring
  have hsum_inner :
      (∑ x : BitString n, ∑ b : Bool,
        (∏ j : Fin (n + 1), if snocBit s y j && hsplit.symm (x, b) j then (-1 : ℂ) else 1) *
          (if hsplit.symm (x, b) (Fin.last n) = f (prefixBits (Nat.le_succ n) (hsplit.symm (x, b)))
            then (((Real.sqrt (2 ^ n : ℝ))⁻¹ : ℝ) : ℂ) else 0)) =
      ∑ x : BitString n,
        (((Real.sqrt (2 ^ n : ℝ))⁻¹ : ℝ) : ℂ) *
          ((chiBit s x : ℂ) * if y then (signOfBool f x : ℂ) else 1) :=
    Finset.sum_congr rfl fun x _ => hinner x
  rw [hsum_inner]
  rw [← Finset.mul_sum]
  have hpow :
      (((Real.sqrt 2)⁻¹ : ℝ) : ℂ) ^ (n + 1) * (((Real.sqrt (2 ^ n : ℝ))⁻¹ : ℝ) : ℂ) =
        (((Real.sqrt 2)⁻¹ : ℝ) : ℂ) * (((2 ^ n : ℝ)⁻¹ : ℝ) : ℂ) := by
    rw [pow_succ', mul_assoc]
    congr 1
    rw [← Complex.ofReal_pow, ← Complex.ofReal_mul]
    congr 1
    have hsqrt_pow : ∀ m : ℕ, (Real.sqrt 2) ^ m = Real.sqrt (2 ^ m : ℝ) := fun m => by
      induction m with
      | zero => simp
      | succ k ih => rw [pow_succ, pow_succ, ih, ← Real.sqrt_mul (by positivity)]
    rw [inv_pow, ← mul_inv, hsqrt_pow n, Real.mul_self_sqrt (by positivity)]
  rw [← mul_assoc, hpow, mul_assoc]
  congr 1
  cases y
  · simp only [Bool.false_eq_true, ite_false, mul_one]
    have hsum_chi : (∑ x : BitString n, (chiBit s x : ℂ)) =
        if s = 0 then ((2 ^ n : ℝ) : ℂ) else 0 := by
      have hR := sum_chi (supportFinset s)
      have hzero_iff : supportFinset s = ∅ ↔ s = 0 := by
        constructor
        · intro h
          funext i
          have hi := Finset.notMem_empty i
          rw [← h, mem_supportFinset] at hi
          cases hsi : s i
          · rfl
          · exact absurd hsi hi
        · rintro rfl; exact supportFinset_zero
      have hR' : ∑ x : BitString n, chiBit s x = if s = 0 then (2 ^ n : ℝ) else 0 := by
        have hch :
            (∑ x : BitString n, chiBit s x) =
              ∑ x : BitString n, chi ℝ (supportFinset s) x := by
          refine Finset.sum_congr rfl fun x _ => ?_
          rw [chiBit_eq_prod_univ, chi_eq_prod_univ]
          refine Finset.prod_congr rfl fun i _ => ?_
          simp [mem_supportFinset]
        rw [hch, hR, Fintype.card_fin]
        by_cases hs : s = 0
        · simp [hs]
        · simp [hs, mt hzero_iff.mp hs]
      have hC : ((∑ x : BitString n, chiBit s x : ℝ) : ℂ) =
          if s = 0 then ((2 ^ n : ℝ) : ℂ) else 0 := by
        rw [hR']
        split_ifs <;> norm_cast
      simpa using hC
    rw [hsum_chi]
    split_ifs
    · rw [← Complex.ofReal_mul, inv_mul_cancel₀ (by positivity), Complex.ofReal_one]
    · simp
  · simp only [ite_true]
    rw [fourierHat_eq_sum]
    push_cast
    rw [div_eq_inv_mul]
    congr 1
    refine Finset.sum_congr rfl fun x _ => mul_comm _ _

/-- Measurement distribution of the noise-free QFS circuit on `|ψ_f⟩`. -/
noncomputable def qfsMeasureDist {n : ℕ} (f : BooleanFunction n) : PMF (BitString (n + 1)) :=
  Quantum.measure (Circuit.eval (qfsCircuit n) (quantumExampleState f)) <| by
    rw [Circuit.norm_eval, norm_quantumExampleState]

theorem qfsMeasureDist_apply {n : ℕ} (f : BooleanFunction n) (s : BitString n) (y : Bool) :
    qfsMeasureDist f (snocBit s y) =
      ENNReal.ofReal ((1 / 2 : ℝ) *
        if y then fourierHat f s ^ 2 else if s = 0 then 1 else 0) := by
  rw [qfsMeasureDist, Quantum.measure_apply, qfs_output_state, norm_mul, mul_pow,
    Complex.norm_real, Real.norm_of_nonneg (by positivity), inv_pow, Real.sq_sqrt (by norm_num)]
  congr 1
  cases y
  · split_ifs <;> simp [one_div]
  · simp [Complex.norm_real, one_div]

/-- The last qubit of noise-free QFS measures `y = 1` with probability `1/2` (`main.tex:148`). -/
theorem qfs_measure_last_true_prob {n : ℕ} (f : BooleanFunction n) :
    ((qfsMeasureDist f).toOuterMeasure {z | z (Fin.last n) = true}).toReal = 1 / 2 := by
  rw [Probability.PMF.toOuterMeasure_apply_toReal]
  let hsplit : (BitString (n + 1)) ≃ (BitString n × Bool) :=
    { toFun := fun z => (prefixBits (Nat.le_succ n) z, z (Fin.last n))
      invFun := fun p => snocBit p.1 p.2
      left_inv := fun z => snocBit_prefixBits_last z
      right_inv := fun ⟨x, b⟩ => Prod.ext (prefixBits_le_succ_snocBit x b) (snocBit_last x b) }
  rw [← Fintype.sum_equiv hsplit.symm _ _ (fun _ => rfl), Fintype.sum_prod_type]
  have hinner : ∀ s : BitString n,
      (∑ b : Bool, if hsplit.symm (s, b) ∈ {z | z (Fin.last n) = true} then
        (qfsMeasureDist f (hsplit.symm (s, b))).toReal else 0) =
      (1 / 2 : ℝ) * fourierHat f s ^ 2 := by
    intro s
    rw [Fintype.sum_bool]
    change (if snocBit s true (Fin.last n) = true then
        (qfsMeasureDist f (snocBit s true)).toReal else 0) +
      (if snocBit s false (Fin.last n) = true then
        (qfsMeasureDist f (snocBit s false)).toReal else 0) = (1 / 2 : ℝ) * fourierHat f s ^ 2
    simp only [snocBit_last, ite_true, Bool.false_eq_true, ite_false, add_zero,
      qfsMeasureDist_apply,
      ENNReal.toReal_ofReal (by positivity : (0 : ℝ) ≤ 1 / 2 * fourierHat f s ^ 2)]
  have hsum_eq :
      (∑ x : BitString n, ∑ y : Bool,
        @ite ℝ (hsplit.symm (x, y) ∈ {z | z (Fin.last n) = true}) (Classical.propDecidable _)
          (qfsMeasureDist f (hsplit.symm (x, y))).toReal 0) =
      ∑ s : BitString n, (1 / 2 : ℝ) * fourierHat f s ^ 2 := by
    refine Finset.sum_congr rfl fun s _ => ?_
    refine (Finset.sum_congr rfl fun b _ => ?_).trans (hinner s)
    by_cases h : hsplit.symm (s, b) ∈ {z | z (Fin.last n) = true} <;> simp [h]
  rw [hsum_eq, ← Finset.mul_sum, sum_fourierHat_sq, mul_one]

/-- Conditioned on `y = 1`, the first `n` qubits of noise-free QFS follow `p₀(s) = |ĝ(s)|²`
(`main.tex:148`). -/
theorem qfs_measure_cond_last_true {n : ℕ} (f : BooleanFunction n) (s : BitString n) :
    (qfsMeasureDist f (snocBit s true)).toReal /
        ((qfsMeasureDist f).toOuterMeasure {z | z (Fin.last n) = true}).toReal =
      (qfsDist f s).toReal := by
  rw [qfsMeasureDist_apply]
  simp only [ite_true, ENNReal.toReal_ofReal (by positivity : (0 : ℝ) ≤ 1 / 2 * fourierHat f s ^ 2),
    qfs_measure_last_true_prob, qfsDist_apply_toReal]
  ring

/-- Conditioned on `y = 0`, the first `n` qubits of noise-free QFS collapse to `|0⟩`
(`main.tex:148`). -/
theorem qfs_measure_last_false {n : ℕ} (f : BooleanFunction n) (s : BitString n) :
    (qfsMeasureDist f (snocBit s false)).toReal = if s = 0 then 1 / 2 else 0 := by
  rw [qfsMeasureDist_apply]
  simp only [Bool.false_eq_true, ite_false]
  split_ifs <;> simp

/-! ### Depolarizing noise model (Eqs. (5)–(6), `main.tex:197-202`) -/

/-- Single-qubit depolarizing channel `Λ_dep(ρ) = (1 - η_dep) ρ + (η_dep / 2) I`
(`main.tex:125`). -/
noncomputable def depolarizingChannel (η_dep : ℝ) (ρ : Matrix Bool Bool ℂ) : Matrix Bool Bool ℂ :=
  ((1 - η_dep : ℝ) : ℂ) • ρ + ((η_dep / 2 : ℝ) : ℂ) • (1 : Matrix Bool Bool ℂ)

/-- The depolarizing channel preserves density matrices for `η_dep ∈ [0, 1]`. -/
theorem isDensityMatrix_depolarizingChannel {η_dep : ℝ} (h0 : 0 ≤ η_dep) (h1 : η_dep ≤ 1)
    {ρ : Matrix Bool Bool ℂ} (hρ : IsDensityMatrix ρ) :
    IsDensityMatrix (depolarizingChannel η_dep ρ) where
  posSemidef := by
    have hsmul : ∀ (r : ℝ) (M : Matrix Bool Bool ℂ),
        ((r : ℂ) • M) = r • M := by
      intro r M
      ext a b
      simp [Complex.real_smul]
    have hA : (((1 - η_dep : ℝ) : ℂ) • ρ).PosSemidef := by
      rw [hsmul]
      exact hρ.posSemidef.smul (sub_nonneg.mpr h1)
    have hB : (((η_dep / 2 : ℝ) : ℂ) • (1 : Matrix Bool Bool ℂ)).PosSemidef := by
      rw [hsmul]
      exact (Matrix.PosSemidef.one (n := Bool) (R := ℂ)).smul
        (by positivity : (0 : ℝ) ≤ η_dep / 2)
    exact hA.add hB
  trace_eq_one := by
    rw [depolarizingChannel, Matrix.trace_add, Matrix.trace_smul, Matrix.trace_smul,
      hρ.trace_eq_one, Matrix.trace_one, Fintype.card_bool]
    push_cast
    ring

/-- Composing a depolarizing channel before and after a single-qubit Hadamard gate yields a single
depolarizing channel of strength `1 - (1 - η_dep)²` (`main.tex:197`). -/
theorem depolarizingChannel_hadamard_comp (η_dep : ℝ) (ρ : Matrix Bool Bool ℂ) :
    depolarizingChannel η_dep
        (Gate.hadamardMatrix * depolarizingChannel η_dep ρ * Gate.hadamardMatrixᴴ) =
      depolarizingChannel (1 - (1 - η_dep) ^ 2)
        (Gate.hadamardMatrix * ρ * Gate.hadamardMatrixᴴ) := by
  have hH : Gate.hadamardMatrix * Gate.hadamardMatrixᴴ = 1 := by
    have hmem := Gate.hadamardMatrix_mem_unitaryGroup.2
    simpa [star_eq_conjTranspose] using hmem
  simp only [depolarizingChannel, Matrix.mul_add, Matrix.add_mul, Matrix.mul_smul, Matrix.smul_mul,
    Matrix.mul_one, hH, smul_add, smul_smul, add_assoc]
  rw [← add_smul]
  congr 1
  · congr 1; push_cast; ring
  · congr 1; push_cast; ring

/-- Effective bit-flip probability `η_eff = η_dep - η_dep² / 2 = (1 - (1 - η_dep)²) / 2`
(Eq. (6), `main.tex:200`). -/
noncomputable def effFlipRate (η_dep : ℝ) : ℝ :=
  η_dep - η_dep ^ 2 / 2

theorem effFlipRate_eq_half_one_sub_sq (η_dep : ℝ) :
    effFlipRate η_dep = (1 - (1 - η_dep) ^ 2) / 2 := by
  unfold effFlipRate
  ring

theorem effFlipRate_nonneg {η_dep : ℝ} (h0 : 0 ≤ η_dep) (h1 : η_dep ≤ 1) :
    0 ≤ effFlipRate η_dep := by
  unfold effFlipRate
  nlinarith

theorem effFlipRate_le_half (η_dep : ℝ) :
    effFlipRate η_dep ≤ 1 / 2 := by
  rw [effFlipRate_eq_half_one_sub_sq]
  nlinarith [sq_nonneg (1 - η_dep)]

/-- Single-qubit computational-basis measurement after `Λ_dep ∘ H ∘ Λ_dep` applies a classical
bit-flip of probability `η_eff` to the noise-free Hadamard measurement probabilities. -/
theorem depolarizing_hadamard_measure_diag (η_dep : ℝ) {ρ : Matrix Bool Bool ℂ}
    (hρ : IsDensityMatrix ρ) (b : Bool) :
    (depolarizingChannel η_dep
        (Gate.hadamardMatrix * depolarizingChannel η_dep ρ * Gate.hadamardMatrixᴴ)) b b =
      ((1 - effFlipRate η_dep : ℝ) : ℂ) *
          (Gate.hadamardMatrix * ρ * Gate.hadamardMatrixᴴ) b b +
        ((effFlipRate η_dep : ℝ) : ℂ) *
          (Gate.hadamardMatrix * ρ * Gate.hadamardMatrixᴴ) (!b) (!b) := by
  rw [depolarizingChannel_hadamard_comp]
  set σ := Gate.hadamardMatrix * ρ * Gate.hadamardMatrixᴴ
  have htr : σ.trace = 1 :=
    (hρ.conj_unitary Gate.hadamardMatrix_mem_unitaryGroup).trace_eq_one
  have hsum : σ b b + σ (!b) (!b) = 1 := by
    have ht : σ true true + σ false false = 1 := by
      simpa [Matrix.trace, Matrix.diag, Fintype.sum_bool] using htr
    cases b
    · simpa [add_comm] using ht
    · exact ht
  have h1 : σ (!b) (!b) = 1 - σ b b := eq_sub_of_add_eq' hsum
  simp only [depolarizingChannel, Matrix.add_apply, Matrix.smul_apply, smul_eq_mul,
    Matrix.one_apply_eq, effFlipRate_eq_half_one_sub_sq, h1]
  push_cast
  ring

/-- The effective clean distribution `p_{0,eff}(s) = (1 - η_eff) p₀(s) + η_eff δ_{s,0}`
(Eq. (6), `main.tex:200`). -/
noncomputable def effQfsDist {n : ℕ} (f : BooleanFunction n) (η_eff : ℝ)
    (h0 : 0 ≤ η_eff) (h1 : η_eff ≤ 1) : PMF (BitString n) :=
  PMF.ofFintype (fun s =>
    ENNReal.ofReal ((1 - η_eff) * (qfsDist f s).toReal + if s = 0 then η_eff else 0)) <| by
    rw [← ENNReal.ofReal_sum_of_nonneg (fun s _ => by
      have : 0 ≤ (1 - η_eff) * (qfsDist f s).toReal :=
        mul_nonneg (sub_nonneg.mpr h1) ENNReal.toReal_nonneg
      split_ifs <;> linarith)]
    rw [Finset.sum_add_distrib, ← Finset.mul_sum, Probability.PMF.sum_toReal, mul_one]
    have hdelta : (∑ s : BitString n, if s = 0 then η_eff else 0) = η_eff := by
      simp
    rw [hdelta]
    simp

theorem effQfsDist_apply_toReal {n : ℕ} (f : BooleanFunction n) {η_eff : ℝ}
    (h0 : 0 ≤ η_eff) (h1 : η_eff ≤ 1) (s : BitString n) :
    (effQfsDist f η_eff h0 h1 s).toReal =
      (1 - η_eff) * fourierHat f s ^ 2 + if s = 0 then η_eff else 0 := by
  rw [effQfsDist, PMF.ofFintype_apply, ENNReal.toReal_ofReal, qfsDist_apply_toReal]
  have : 0 ≤ (1 - η_eff) * (qfsDist f s).toReal :=
    mul_nonneg (sub_nonneg.mpr h1) ENNReal.toReal_nonneg
  split_ifs <;> linarith

/-- Joint `(n + 1)`-qubit outcome distribution of the depolarized QFS circuit, obtained by
applying independent bit-flip noise `η_eff` to all `n + 1` measured qubits (`main.tex:197-201`). -/
noncomputable def depolarizedQfsJoint {n : ℕ} (f : BooleanFunction n) (η_dep : ℝ)
    (h0 : 0 ≤ η_dep) (h1 : η_dep ≤ 1) : PMF (BitString (n + 1)) :=
  bitFlipNoiseDist (qfsMeasureDist f) (effFlipRate η_dep)
    (effFlipRate_nonneg h0 h1) ((effFlipRate_le_half η_dep).trans (by norm_num))

/-- Under depolarizing noise, the last qubit still measures `y = 1` with probability `1/2`, and
conditioned on `y = 1`, the first `n` qubits follow Eqs. (5)–(6) (`main.tex:199-200`). -/
theorem depolarizedQfs_cond_last_true {n : ℕ} (f : BooleanFunction n) {η_dep : ℝ}
    (h0 : 0 ≤ η_dep) (h1 : η_dep ≤ 1) (s : BitString n) :
    let ηe := effFlipRate η_dep
    have hη0 : 0 ≤ ηe := effFlipRate_nonneg h0 h1
    have hη1 : ηe ≤ 1 := (effFlipRate_le_half η_dep).trans (by norm_num)
    ((depolarizedQfsJoint f η_dep h0 h1).toOuterMeasure {z | z (Fin.last n) = true}).toReal =
        1 / 2 ∧
      (depolarizedQfsJoint f η_dep h0 h1 (snocBit s true)).toReal / (1 / 2 : ℝ) =
        (bitFlipNoiseDist (effQfsDist f ηe hη0 hη1) ηe hη0 hη1 s).toReal := by
  intro ηe hη0 hη1
  have hpoint : ∀ u : BitString n,
      (depolarizedQfsJoint f η_dep h0 h1 (snocBit u true)).toReal =
        (1 / 2 : ℝ) * (bitFlipNoiseDist (effQfsDist f ηe hη0 hη1) ηe hη0 hη1 u).toReal := by
    intro u
    rw [depolarizedQfsJoint, bitFlipNoiseDist_apply_toReal, bitFlipNoiseDist_apply_toReal]
    let hsplit : (BitString (n + 1)) ≃ (BitString n × Bool) :=
      { toFun := fun z => (prefixBits (Nat.le_succ n) z, z (Fin.last n))
        invFun := fun p => snocBit p.1 p.2
        left_inv := fun z => snocBit_prefixBits_last z
        right_inv := fun ⟨x, b⟩ => Prod.ext (prefixBits_le_succ_snocBit x b) (snocBit_last x b) }
    rw [← Fintype.sum_equiv hsplit.symm _ _ (fun _ => rfl), Fintype.sum_prod_type, Finset.mul_sum]
    refine Finset.sum_congr rfl fun s' _ => ?_
    rw [Fintype.sum_bool]
    have hdist_true : hammingDist (snocBit u true) (snocBit s' true) = hammingDist u s' := by
      simp only [hammingDist, Finset.card_filter]
      have hcard := Fin.sum_univ_castSucc (n := n)
        (fun i : Fin (n + 1) => if snocBit u true i ≠ snocBit s' true i then (1 : ℕ) else 0)
      simpa only [snocBit_castSucc, snocBit_last, ne_eq, not_true_eq_false, ite_false,
        add_zero] using hcard
    have hdist_false : hammingDist (snocBit u true) (snocBit s' false) = hammingDist u s' + 1 := by
      simp only [hammingDist, Finset.card_filter]
      have hcard := Fin.sum_univ_castSucc (n := n)
        (fun i : Fin (n + 1) => if snocBit u true i ≠ snocBit s' false i then (1 : ℕ) else 0)
      simpa only [snocBit_castSucc, snocBit_last, ne_eq, Bool.true_eq_false, not_false_eq_true,
        ite_true] using hcard
    have hle : hammingDist u s' ≤ n := by
      simpa [Fintype.card_fin] using hammingDist_le_card_fintype (x := u) (y := s')
    have hsub : n + 1 - hammingDist u s' = (n - hammingDist u s') + 1 := by omega
    have hsub2 : n + 1 - (hammingDist u s' + 1) = n - hammingDist u s' := by omega
    have hsym : ∀ b : Bool, hsplit.symm (s', b) = snocBit s' b := fun _ => rfl
    rw [hsym true, hsym false, hdist_true, hdist_false, hsub, hsub2, pow_succ, pow_succ,
      qfsMeasureDist_apply, qfs_measure_last_false, effQfsDist_apply_toReal f hη0 hη1]
    simp only [ite_true,
      ENNReal.toReal_ofReal (by positivity : (0 : ℝ) ≤ 1 / 2 * fourierHat f s' ^ 2)]
    split_ifs <;> ring
  refine ⟨?_, ?_⟩
  · rw [Probability.PMF.toOuterMeasure_apply_toReal]
    let hsplit : (BitString (n + 1)) ≃ (BitString n × Bool) :=
      { toFun := fun z => (prefixBits (Nat.le_succ n) z, z (Fin.last n))
        invFun := fun p => snocBit p.1 p.2
        left_inv := fun z => snocBit_prefixBits_last z
        right_inv := fun ⟨x, b⟩ => Prod.ext (prefixBits_le_succ_snocBit x b) (snocBit_last x b) }
    rw [← Fintype.sum_equiv hsplit.symm _ _ (fun _ => rfl), Fintype.sum_prod_type]
    have hinner : ∀ u : BitString n,
        (∑ b : Bool, if hsplit.symm (u, b) ∈ {z | z (Fin.last n) = true} then
          (depolarizedQfsJoint f η_dep h0 h1 (hsplit.symm (u, b))).toReal else 0) =
        (1 / 2 : ℝ) * (bitFlipNoiseDist (effQfsDist f ηe hη0 hη1) ηe hη0 hη1 u).toReal := by
      intro u
      rw [Fintype.sum_bool]
      change (if snocBit u true (Fin.last n) = true then
          (depolarizedQfsJoint f η_dep h0 h1 (snocBit u true)).toReal else 0) +
        (if snocBit u false (Fin.last n) = true then
          (depolarizedQfsJoint f η_dep h0 h1 (snocBit u false)).toReal else 0) = _
      simp only [snocBit_last, ite_true, Bool.false_eq_true, ite_false, add_zero]
      exact hpoint u
    have hsum_eq :
        (∑ u : BitString n, ∑ b : Bool,
          @ite ℝ (hsplit.symm (u, b) ∈ {z | z (Fin.last n) = true}) (Classical.propDecidable _)
            (depolarizedQfsJoint f η_dep h0 h1 (hsplit.symm (u, b))).toReal 0) =
        ∑ u : BitString n,
          (1 / 2 : ℝ) * (bitFlipNoiseDist (effQfsDist f ηe hη0 hη1) ηe hη0 hη1 u).toReal := by
      refine Finset.sum_congr rfl fun u _ => ?_
      refine (Finset.sum_congr rfl fun b _ => ?_).trans (hinner u)
      by_cases h : hsplit.symm (u, b) ∈ {z | z (Fin.last n) = true} <;> simp [h]
    rw [hsum_eq, ← Finset.mul_sum, Probability.PMF.sum_toReal, mul_one]
  · rw [hpoint s]
    ring

end Papers.arxiv_2411_09210
