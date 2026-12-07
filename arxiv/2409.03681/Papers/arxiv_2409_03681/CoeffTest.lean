module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Lars Rohwedder, Karol Węgrzycki,
   "Space-Efficient Algorithm for Integer Programming with Few Constraints", arXiv:2409.03681,
   https://arxiv.org/abs/2409.03681. Public domain dedication under CC0 1.0
   (https://creativecommons.org/publicdomain/zero/1.0/), provided without warranties (see
   https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications: formalized in
   Lean 4; no endorsement by the original authors is implied. See
   README.md.
-/

public import Mathlib.Algebra.Polynomial.Eval.Defs
public import Mathlib.Data.ZMod.Basic
public import Mathlib.RingTheory.RootsOfUnity.PrimitiveRoots
public import CslibFrontier.Computability.GenericRAM.Native.ExpTimePolySpace
import CslibFrontier.Computability.GenericRAM.Native.IndexFold
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.Binary
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.BinaryDiv
import CslibFrontier.Tactic.PolyTime
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.Ring.GeomSum
import Mathlib.Data.ZMod.Units
import Mathlib.FieldTheory.Finite.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Polynomial Coefficient Test (Theorem 2, cf. Jin et al. 2021 Lemma 3.2)

This module formalizes the expository background **Theorem 2 (`lem:test`, `main.tex:603-609`)**:
deciding whether a target coefficient `α_t` of a degree-`≤ d` polynomial `f ∈ 𝔽[x]` is zero using
black-box evaluation access to `f` in `Õ(d T)` time and `Õ(S)` space.

As documented in `README.md` (`## Formalization Notes`), the literal statement over an arbitrary
field `𝔽` fails when `|𝔽| ≤ d`, since distinct polynomials of degree `≤ d` can have identical
evaluation maps (`coeffTest_small_field_counterexample`). Under the standard hypothesis of Lemma 3.2
in Jin et al. (2021) — a primitive `N`-th root of unity `ω ∈ 𝔽` with `d < N` and `(N : 𝔽) ≠ 0` —
discrete Fourier inversion recovers `α_t` exactly (`coeff_eq_dft_sum`), and a streaming
single-accumulator machine over `ZMod p` decides `α_t = 0` in `O(N · (T + polylog(p)))` time and
`O(S + polylog(p))` space (`coeffTestZMod_time_and_space`).

## Main results

* `Papers.arxiv_2409_03681.coeffTest_small_field_counterexample`: over `ZMod 2` (`d = 2`),
  `X^2 + X` and `0` have identical evaluations at every field element yet different `X^2`
  coefficients.
* `Papers.arxiv_2409_03681.coeff_eq_dft_sum`: exact DFT coefficient extraction formula over any
  field with a primitive `N`-th root of unity (`d < N`, `(N : 𝔽) ≠ 0`).
* `Papers.arxiv_2409_03681.coeffTestZMod_eq_decide`: exactness of the streaming mod-`p` tester.
* `Papers.arxiv_2409_03681.coeffTestZMod_time_and_space`: uniform machine-level time and space
  bounds (constants `C` and `d_exp` independent of `p`, `N`, `ω`, `invT`, `evalF`, `cEval`, `T`,
  `S`) using `Cslib.GenericRAM.IndexFold`.
* `Papers.arxiv_2409_03681.coeffTestZModByDeg_eq_decide`,
  `Papers.arxiv_2409_03681.coeffTestZModByDeg_time_and_space`: target-index `t` variant computing
  `invT = ω ^ (N - t) mod p` on the fly with uniform constants.
-/

public section

namespace Papers.arxiv_2409_03681

open Polynomial Finset Cslib.GenericRAM Turing.MultiTapeTM ComputableInPolyTime

/-- **Formalization Note counterexample (`main.tex:603-609`)**: Over `𝔽 = ZMod 2` and `d = 2`,
the polynomials `X ^ 2 + X` and `0` both have degree at most `2` and agree at every point of `𝔽`,
yet have different degree-`2` coefficients. Hence a black-box evaluation algorithm cannot decide
`α_t = 0` without a field-size / root-of-unity assumption. -/
theorem coeffTest_small_field_counterexample :
    ∃ f₁ f₂ : Polynomial (ZMod 2),
      f₁.natDegree ≤ 2 ∧ f₂.natDegree ≤ 2 ∧
      (∀ a : ZMod 2, f₁.eval a = f₂.eval a) ∧
      f₁.coeff 2 ≠ f₂.coeff 2 := by
  refine ⟨X ^ 2 + X, 0, ?_, by simp, ?_, ?_⟩
  · calc (X ^ 2 + X : Polynomial (ZMod 2)).natDegree
        ≤ max (X ^ 2 : Polynomial (ZMod 2)).natDegree (X : Polynomial (ZMod 2)).natDegree :=
          natDegree_add_le _ _
      _ ≤ 2 := by simp [natDegree_X]
  · intro a
    have ha : a = (0 : ZMod 2) ∨ a = (1 : ZMod 2) := by
      fin_cases a
      · left; rfl
      · right; rfl
    rcases ha with rfl | rfl
    · rw [eval_add, eval_pow, eval_X, eval_zero]; decide
    · rw [eval_add, eval_pow, eval_X, eval_zero]; decide
  · simp [coeff_X_pow, coeff_X]

/-- Exact discrete Fourier coefficient extraction over any field `𝔽` admitting a primitive `N`-th
root of unity `ω` with `d < N` and `(N : 𝔽) ≠ 0`. -/
theorem coeff_eq_dft_sum {𝔽 : Type*} [Field 𝔽] {d N t : ℕ} {ω : 𝔽}
    (hω : IsPrimitiveRoot ω N) (hdN : d < N) (hN0 : (N : 𝔽) ≠ 0) (ht : t ≤ d)
    (f : Polynomial 𝔽) (hf : f.natDegree ≤ d) :
    f.coeff t = (N : 𝔽)⁻¹ * ∑ j ∈ range N, (ω⁻¹) ^ (j * t) * f.eval (ω ^ j) := by
  have hω0 : ω ≠ 0 := hω.ne_zero (by omega)
  have hsum_eval : ∀ j : ℕ, f.eval (ω ^ j) =
      ∑ i ∈ range (d + 1), f.coeff i * (ω ^ j) ^ i := by
    intro j
    rw [eval_eq_sum_range' (Nat.lt_succ_of_le hf)]
  have hmain : ∑ j ∈ range N, (ω⁻¹) ^ (j * t) * f.eval (ω ^ j) = (N : 𝔽) * f.coeff t := by
    simp_rw [hsum_eval, Finset.mul_sum]
    rw [Finset.sum_comm]
    have hinner : ∀ i ∈ range (d + 1),
        ∑ j ∈ range N, (ω⁻¹) ^ (j * t) * (f.coeff i * (ω ^ j) ^ i) =
          if i = t then (N : 𝔽) * f.coeff t else 0 := by
      intro i hi
      have hi_le : i ≤ d := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)
      have hrearr : ∀ j : ℕ, (ω⁻¹) ^ (j * t) * (f.coeff i * (ω ^ j) ^ i) =
          f.coeff i * ((ω ^ i * (ω⁻¹) ^ t) ^ j) := by
        intro j
        rw [mul_pow, ← pow_mul, ← pow_mul, ← pow_mul]
        ring
      simp_rw [hrearr, ← Finset.mul_sum]
      by_cases hit : i = t
      · subst hit
        have h1 : ω ^ i * (ω⁻¹) ^ i = 1 := by
          rw [← mul_pow, mul_inv_cancel₀ hω0, one_pow]
        rw [h1]
        simp [mul_comm]
      · simp only [hit, ↓reduceIte]
        set r : 𝔽 := ω ^ i * (ω⁻¹) ^ t
        have hr_ne1 : r ≠ 1 := by
          intro hr1
          have hpow_eq : ω ^ i = ω ^ t := by
            have hmul := congrArg (· * ω ^ t) hr1
            simp only [r, one_mul, mul_assoc, ← mul_pow, inv_mul_cancel₀ hω0, one_pow,
              mul_one] at hmul
            exact hmul
          have hinj := hω.injOn_pow
            (Finset.mem_coe.mpr (Finset.mem_range.mpr (lt_of_le_of_lt hi_le hdN)))
            (Finset.mem_coe.mpr (Finset.mem_range.mpr (lt_of_le_of_lt ht hdN))) hpow_eq
          exact hit hinj
        have hrN : r ^ N = 1 := by
          dsimp only [r]
          rw [mul_pow, ← pow_mul, mul_comm i N, pow_mul, hω.pow_eq_one, one_pow, one_mul,
            ← pow_mul, mul_comm t N, pow_mul, inv_pow, hω.pow_eq_one, inv_one, one_pow]
        have hgeom := geom_sum_mul r N
        rw [hrN, sub_self] at hgeom
        have hzero : ∑ j ∈ range N, r ^ j = 0 :=
          (mul_eq_zero.mp hgeom).resolve_right (sub_ne_zero.mpr hr_ne1)
        rw [hzero, mul_zero]
    rw [Finset.sum_congr rfl hinner]
    simp [Finset.mem_range.mpr (Nat.lt_succ_of_le ht)]
  rw [hmain, inv_mul_cancel_left₀ hN0]

/-- Corollary: under the hypotheses of `coeff_eq_dft_sum`, `f.coeff t = 0` iff the unnormalized
DFT sum vanishes. -/
theorem coeff_eq_zero_iff_dft_sum {𝔽 : Type*} [Field 𝔽] {d N t : ℕ} {ω : 𝔽}
    (hω : IsPrimitiveRoot ω N) (hdN : d < N) (hN0 : (N : 𝔽) ≠ 0) (ht : t ≤ d)
    (f : Polynomial 𝔽) (hf : f.natDegree ≤ d) :
    f.coeff t = 0 ↔ ∑ j ∈ range N, (ω⁻¹) ^ (j * t) * f.eval (ω ^ j) = 0 := by
  rw [coeff_eq_dft_sum hω hdN hN0 ht f hf, mul_eq_zero]
  simp [inv_ne_zero hN0]

section StreamingModP

/-- Streaming accumulator state for testing `f.coeff t = 0` over `ZMod p` in constant field
elements: `(acc, ω^j mod p, (ω⁻¹ ^ t)^j mod p)`. -/
abbrev CoeffTestState := ℕ × ℕ × ℕ

/-- One streaming step of the mod-`p` coefficient tester calling `evalF : ℕ → ℕ` once. -/
@[expose] def coeffTestStep (p ω invT : ℕ) (evalF : ℕ → ℕ)
    (st : CoeffTestState) : CoeffTestState :=
  let (acc, wPow, invPow) := st
  let val := evalF wPow % p
  ((acc + invPow * val) % p, (wPow * ω) % p, (invPow * invT) % p)

/-- Streaming mod-`p` coefficient tester: runs `N` steps from `(0, 1 % p, 1 % p)` and tests whether
the final accumulator equals `0`. -/
@[expose] def coeffTestZMod (p N ω invT : ℕ) (evalF : ℕ → ℕ) : Bool :=
  let res := (List.range N).foldl (fun st _ ↦ coeffTestStep p ω invT evalF st)
    (0, 1 % p, 1 % p)
  decide (res.1 = 0)

private lemma coeffTestStep_iter (p ω invT : ℕ) (evalF : ℕ → ℕ) (k : ℕ) :
    let res := (List.range k).foldl (fun st _ ↦ coeffTestStep p ω invT evalF st)
      (0, 1 % p, 1 % p)
    ((res.1 : ZMod p) = ∑ j ∈ range k, ((invT : ZMod p) ^ j * (evalF (ω ^ j % p) : ZMod p))) ∧
    res.2.1 = ω ^ k % p ∧
    res.2.2 = invT ^ k % p := by
  induction k with
  | zero =>
    simp
  | succ k ih =>
    simp only [List.range_succ, List.foldl_append, List.foldl_cons, List.foldl_nil]
    set prev := (List.range k).foldl (fun st _ ↦ coeffTestStep p ω invT evalF st)
      (0, 1 % p, 1 % p)
    obtain ⟨hacc, hw, hinv⟩ := ih
    simp only [coeffTestStep]
    refine ⟨?_, ?_, ?_⟩
    · rw [Finset.sum_range_succ, ← hacc, hw, hinv]
      simp only [ZMod.natCast_mod, Nat.cast_add, Nat.cast_mul, Nat.cast_pow]
    · rw [hw, pow_succ, Nat.mod_mul_mod]
    · rw [hinv, pow_succ, Nat.mod_mul_mod]

/-- **Exactness of the streaming mod-`p` coefficient tester (`lem:test`)**: if `p` is prime, `ω`
represents a primitive `N`-th root of unity in `ZMod p` with `d < N < p`, `invT = ω⁻¹ ^ t` in
`ZMod p`, and `evalF` computes `f.eval a` mod `p`, then `coeffTestZMod` returns `true` iff
`f.coeff t = 0`. -/
theorem coeffTestZMod_eq_decide {p d N t ω invT : ℕ} [Fact p.Prime]
    (hω : IsPrimitiveRoot (ω : ZMod p) N) (hdN : d < N) (hNp : N < p) (ht : t ≤ d)
    (hinvT : (invT : ZMod p) = ((ω : ZMod p)⁻¹) ^ t)
    (f : Polynomial (ZMod p)) (hf : f.natDegree ≤ d)
    (evalF : ℕ → ℕ) (heval : ∀ a : ℕ, (evalF a : ZMod p) = f.eval (a : ZMod p)) :
    coeffTestZMod p N ω invT evalF = decide (f.coeff t = 0) := by
  have hp_pos : 0 < p := (Fact.out : p.Prime).pos
  have hN_ne0 : (N : ZMod p) ≠ 0 := by
    intro h0
    have hdvd : p ∣ N := (ZMod.natCast_eq_zero_iff N p).mp h0
    have hNpos : 0 < N := by omega
    have hle : p ≤ N := Nat.le_of_dvd hNpos hdvd
    omega
  obtain ⟨hacc, _, _⟩ := coeffTestStep_iter p ω invT evalF N
  set res := (List.range N).foldl (fun st _ ↦ coeffTestStep p ω invT evalF st)
    (0, 1 % p, 1 % p)
  have hres1_lt : res.1 < p := by
    cases N with
    | zero => omega
    | succ k =>
      simp only [res, List.range_succ, List.foldl_append, List.foldl_cons, List.foldl_nil,
        coeffTestStep]
      exact Nat.mod_lt _ hp_pos
  have hsum_eq : (res.1 : ZMod p) =
      ∑ j ∈ range N, ((ω : ZMod p)⁻¹) ^ (j * t) * f.eval ((ω : ZMod p) ^ j) := by
    rw [hacc]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [heval, hinvT, ← pow_mul, mul_comm t j, ZMod.natCast_mod, Nat.cast_pow]
  have hzero_iff : res.1 = 0 ↔ (res.1 : ZMod p) = 0 := by
    constructor
    · intro h; simp [h]
    · intro h
      have hdvd : p ∣ res.1 := (ZMod.natCast_eq_zero_iff res.1 p).mp h
      exact Nat.eq_zero_of_dvd_of_lt hdvd hres1_lt
  unfold coeffTestZMod
  rw [Bool.eq_iff_iff, decide_eq_true_eq, decide_eq_true_eq, hzero_iff, hsum_eq]
  exact (coeff_eq_zero_iff_dft_sum hω hdN hN_ne0 ht f hf).symm

private lemma coeffTestRunBody_eq (p ω invT : ℕ) (evalF : ℕ → ℕ) (k : ℕ) :
    let body : ℕ × ((ℕ × ℕ × ℕ) × CoeffTestState) → (ℕ × ℕ × ℕ) × CoeffTestState :=
      fun r ↦ (r.2.1, coeffTestStep r.2.1.1 r.2.1.2.1 r.2.1.2.2 evalF r.2.2)
    let res := IndexFold.run body k ((p, ω, invT), (0, 1 % p, 1 % p))
    res.2.1 = (p, ω, invT) ∧
    res.2.2 = (List.range k).foldl (fun st _ ↦ coeffTestStep p ω invT evalF st)
      (0, 1 % p, 1 % p) := by
  intro body
  induction k with
  | zero =>
    simp
  | succ k ih =>
    rw [IndexFold.run_succ]
    obtain ⟨hpar, hst⟩ := ih
    simp only [IndexFold.step, List.range_succ, List.foldl_append, List.foldl_cons, List.foldl_nil]
    refine ⟨hpar, ?_⟩
    dsimp only [body]
    rw [hpar, hst]

private abbrev encCoeffIn : (ℕ × ℕ × ℕ × ℕ) ↪ List Bool :=
  encPair encNat (encPair encNat (encPair encNat encNat))

private abbrev encCoeffParams : (ℕ × ℕ × ℕ) ↪ List Bool :=
  encPair encNat (encPair encNat encNat)

private abbrev encCoeffSt : CoeffTestState ↪ List Bool :=
  encPair encNat (encPair encNat encNat)

private abbrev encCoeffRunSt : ((ℕ × ℕ × ℕ) × CoeffTestState) ↪ List Bool :=
  encPair encCoeffParams encCoeffSt

private def coeffTestStepPostFn (q : (ℕ × ((ℕ × ℕ × ℕ) × CoeffTestState)) × ℕ) :
    (ℕ × ℕ × ℕ) × CoeffTestState :=
  let par := q.1.2.1
  let p := par.1
  let ω := par.2.1
  let invT := par.2.2
  let st := q.1.2.2
  (par, ((st.1 + st.2.2 * (q.2 % p)) % p, (st.2.1 * ω) % p, (st.2.2 * invT) % p))

private theorem coeffTestStepPost_poly :
    ComputableInPolyTime coeffTestStepPostFn
      (encPair (encPair encNat encCoeffRunSt) encNat) encCoeffRunSt := by
  let encQ := encPair (encPair encNat encCoeffRunSt) encNat
  have hrun : ComputableInPolyTime (fun q : (ℕ × ((ℕ × ℕ × ℕ) × CoeffTestState)) × ℕ ↦ q.1.2)
      encQ encCoeffRunSt :=
    (snd encNat encCoeffRunSt).comp (fst (encPair encNat encCoeffRunSt) encNat)
  have hpar : ComputableInPolyTime (fun q : (ℕ × ((ℕ × ℕ × ℕ) × CoeffTestState)) × ℕ ↦ q.1.2.1)
      encQ encCoeffParams :=
    (fst encCoeffParams encCoeffSt).comp hrun
  have hp_c : ComputableInPolyTime
      (fun q : (ℕ × ((ℕ × ℕ × ℕ) × CoeffTestState)) × ℕ ↦ q.1.2.1.1) encQ encNat :=
    (fst encNat (encPair encNat encNat)).comp hpar
  have hpar2 : ComputableInPolyTime
      (fun q : (ℕ × ((ℕ × ℕ × ℕ) × CoeffTestState)) × ℕ ↦ q.1.2.1.2)
      encQ (encPair encNat encNat) :=
    (snd encNat (encPair encNat encNat)).comp hpar
  have hω_c : ComputableInPolyTime
      (fun q : (ℕ × ((ℕ × ℕ × ℕ) × CoeffTestState)) × ℕ ↦ q.1.2.1.2.1) encQ encNat :=
    (fst encNat encNat).comp hpar2
  have hinv_c : ComputableInPolyTime
      (fun q : (ℕ × ((ℕ × ℕ × ℕ) × CoeffTestState)) × ℕ ↦ q.1.2.1.2.2) encQ encNat :=
    (snd encNat encNat).comp hpar2
  have hst : ComputableInPolyTime
      (fun q : (ℕ × ((ℕ × ℕ × ℕ) × CoeffTestState)) × ℕ ↦ q.1.2.2) encQ encCoeffSt :=
    (snd encCoeffParams encCoeffSt).comp hrun
  have hacc : ComputableInPolyTime
      (fun q : (ℕ × ((ℕ × ℕ × ℕ) × CoeffTestState)) × ℕ ↦ q.1.2.2.1) encQ encNat :=
    (fst encNat (encPair encNat encNat)).comp hst
  have hst2 : ComputableInPolyTime
      (fun q : (ℕ × ((ℕ × ℕ × ℕ) × CoeffTestState)) × ℕ ↦ q.1.2.2.2)
      encQ (encPair encNat encNat) :=
    (snd encNat (encPair encNat encNat)).comp hst
  have hw : ComputableInPolyTime
      (fun q : (ℕ × ((ℕ × ℕ × ℕ) × CoeffTestState)) × ℕ ↦ q.1.2.2.2.1) encQ encNat :=
    (fst encNat encNat).comp hst2
  have hinv : ComputableInPolyTime
      (fun q : (ℕ × ((ℕ × ℕ × ℕ) × CoeffTestState)) × ℕ ↦ q.1.2.2.2.2) encQ encNat :=
    (snd encNat encNat).comp hst2
  have hq2 : ComputableInPolyTime
      (fun q : (ℕ × ((ℕ × ℕ × ℕ) × CoeffTestState)) × ℕ ↦ q.2) encQ encNat :=
    snd (encPair encNat encCoeffRunSt) encNat
  have hval : ComputableInPolyTime
      (fun q : (ℕ × ((ℕ × ℕ × ℕ) × CoeffTestState)) × ℕ ↦ q.2 % q.1.2.1.1) encQ encNat :=
    binary_mod' hq2 hp_c
  have hc1 : ComputableInPolyTime
      (fun q : (ℕ × ((ℕ × ℕ × ℕ) × CoeffTestState)) × ℕ ↦
        (q.1.2.2.1 + q.1.2.2.2.2 * (q.2 % q.1.2.1.1)) % q.1.2.1.1) encQ encNat :=
    binary_mod' (binary_add.comp (hacc.prod (binary_mul.comp (hinv.prod hval)))) hp_c
  have hc2 : ComputableInPolyTime
      (fun q : (ℕ × ((ℕ × ℕ × ℕ) × CoeffTestState)) × ℕ ↦
        (q.1.2.2.2.1 * q.1.2.1.2.1) % q.1.2.1.1) encQ encNat :=
    binary_mod' (binary_mul.comp (hw.prod hω_c)) hp_c
  have hc3 : ComputableInPolyTime
      (fun q : (ℕ × ((ℕ × ℕ × ℕ) × CoeffTestState)) × ℕ ↦
        (q.1.2.2.2.2 * q.1.2.1.2.2) % q.1.2.1.1) encQ encNat :=
    binary_mod' (binary_mul.comp (hinv.prod hinv_c)) hp_c
  exact hpar.prod (hc1.prod (hc2.prod hc3))

private theorem coeffTestProjW_poly :
    ComputableInPolyTime
      (fun r : ℕ × ((ℕ × ℕ × ℕ) × CoeffTestState) ↦ r.2.2.2.1)
      (encPair encNat encCoeffRunSt) encNat :=
  ((fst encNat encNat).comp (snd encNat (encPair encNat encNat))).comp
    ((snd encCoeffParams encCoeffSt).comp (snd encNat encCoeffRunSt))

private theorem coeffTestInit_poly :
    ComputableInPolyTime
      (fun q : ℕ × ℕ × ℕ × ℕ ↦ ((q.1, q.2.2.1, q.2.2.2), (0, 1 % q.1, 1 % q.1)))
      encCoeffIn encCoeffRunSt := by
  have hp_in : ComputableInPolyTime (fun q : ℕ × ℕ × ℕ × ℕ ↦ q.1) encCoeffIn encNat :=
    fst encNat (encPair encNat (encPair encNat encNat))
  have hq2 : ComputableInPolyTime (fun q : ℕ × ℕ × ℕ × ℕ ↦ q.2)
      encCoeffIn (encPair encNat (encPair encNat encNat)) :=
    snd encNat (encPair encNat (encPair encNat encNat))
  have hq22 : ComputableInPolyTime (fun q : ℕ × ℕ × ℕ × ℕ ↦ q.2.2)
      encCoeffIn (encPair encNat encNat) :=
    (snd encNat (encPair encNat encNat)).comp hq2
  have hω_in : ComputableInPolyTime (fun q : ℕ × ℕ × ℕ × ℕ ↦ q.2.2.1) encCoeffIn encNat :=
    (fst encNat encNat).comp hq22
  have hinv_in : ComputableInPolyTime (fun q : ℕ × ℕ × ℕ × ℕ ↦ q.2.2.2) encCoeffIn encNat :=
    (snd encNat encNat).comp hq22
  have h0 : ComputableInPolyTime (fun _ : ℕ × ℕ × ℕ × ℕ ↦ (0 : ℕ)) encCoeffIn encNat := const 0
  have h1modp : ComputableInPolyTime (fun q : ℕ × ℕ × ℕ × ℕ ↦ 1 % q.1) encCoeffIn encNat :=
    binary_mod' (const 1) hp_in
  exact (hp_in.prod (hω_in.prod hinv_in)).prod (h0.prod (h1modp.prod h1modp))

private theorem coeffTestCount_poly :
    ComputableInPolyTime (fun q : ℕ × ℕ × ℕ × ℕ ↦ q.2.1) encCoeffIn encNat :=
  (fst encNat (encPair encNat encNat)).comp
    (snd encNat (encPair encNat (encPair encNat encNat)))

private theorem coeffTestDec0_poly :
    ComputableInPolyTime
      (fun rs : (ℕ × ℕ × ℕ) × CoeffTestState ↦ decide (rs.2.1 = 0)) encCoeffRunSt encBool :=
  (binary_le.comp
    (((fst encNat (encPair encNat encNat)).comp (snd encCoeffParams encCoeffSt)).prod
      (const 0))).of_enc_eq fun rs ↦ congrArg encBool (by simp)

private theorem coeffTestRunId_poly :
    ComputableInPolyTime
      (fun r : ℕ × ((ℕ × ℕ × ℕ) × CoeffTestState) ↦ r)
      (encPair encNat encCoeffRunSt) (encPair encNat encCoeffRunSt) :=
  ComputableInPolyTime.id'

private def coeffTestBodyFn (evalF : ℕ → ℕ)
    (r : ℕ × ((ℕ × ℕ × ℕ) × CoeffTestState)) : (ℕ × ℕ × ℕ) × CoeffTestState :=
  (r.2.1, coeffTestStep r.2.1.1 r.2.1.2.1 r.2.1.2.2 evalF r.2.2)

/-- **Machine-level time and space bounds for Theorem 2 (`lem:test`)**: there exist universal
constants `C` and `d_exp` (independent of `evalF`, `cEval`, `p`, `N`, `ω`, `invT`, `T`, `S`)
such that for any evaluation certificate `cEval : NativeCertificate evalF encNat encNat`, a
single multi-tape Turing machine computes `(p, N, ω, invT) ↦ coeffTestZMod p N ω invT evalF`
uniformly across all moduli `p ≥ 2`, `ω < p`, `invT < p`, and `N : ℕ` in time
`≤ C * (N + 1) * (T + (p.size + N.size + 1) ^ d_exp)` and space
`≤ C * (S + (p.size + N.size + 1) ^ d_exp)` whenever `evalF a < p`, `cEval.time a ≤ T`, and
`cEval.space a ≤ S` on `a < p`. -/
theorem coeffTestZMod_time_and_space :
    ∃ C d_exp : ℕ,
      ∀ {evalF : ℕ → ℕ} (cEval : NativeCertificate evalF encNat encNat),
        ∃ cert : NativeCertificate
            (fun q : ℕ × ℕ × ℕ × ℕ ↦ coeffTestZMod q.1 q.2.1 q.2.2.1 q.2.2.2 evalF)
            (encPair encNat (encPair encNat (encPair encNat encNat))) encBool,
          ∀ (p N ω invT T S : ℕ),
            2 ≤ p → ω < p → invT < p →
            (∀ a < p, evalF a < p) →
            (∀ a < p, cEval.time a ≤ T) →
            (∀ a < p, cEval.space a ≤ S) →
            cert.time (p, N, ω, invT) ≤
              C * (N + 1) * (T + (p.size + N.size + 1) ^ d_exp) ∧
            cert.space (p, N, ω, invT) ≤
              C * (S + (p.size + N.size + 1) ^ d_exp) := by
  have hproj_poly := NativeCertificate.ofPolyTime_isPolynomial coeffTestProjW_poly
  have hpost_poly := NativeCertificate.ofPolyTime_isPolynomial coeffTestStepPost_poly
  have hid_poly := NativeCertificate.ofPolyTime_isPolynomial coeffTestRunId_poly
  have hcnt_poly := NativeCertificate.ofPolyTime_isPolynomial coeffTestCount_poly
  have hdec_poly := NativeCertificate.ofPolyTime_isPolynomial coeffTestDec0_poly
  have hinit_poly := NativeCertificate.ofPolyTime_isPolynomial coeffTestInit_poly
  obtain ⟨c1, d1, h1t⟩ := hproj_poly.1.exists_le
  obtain ⟨c1s, d1s, h1s⟩ := hproj_poly.2.exists_le
  obtain ⟨c2, d2, h2t⟩ := hpost_poly.1.exists_le
  obtain ⟨c2s, d2s, h2s⟩ := hpost_poly.2.exists_le
  obtain ⟨c3, d3, h3t⟩ := hid_poly.1.exists_le
  obtain ⟨c3s, d3s, h3s⟩ := hid_poly.2.exists_le
  obtain ⟨c4, d4, h4t⟩ := hcnt_poly.1.exists_le
  obtain ⟨c4s, d4s, h4s⟩ := hcnt_poly.2.exists_le
  obtain ⟨c5, d5, h5t⟩ := hdec_poly.1.exists_le
  obtain ⟨c5s, d5s, h5s⟩ := hdec_poly.2.exists_le
  obtain ⟨c6, d6, h6t⟩ := hinit_poly.1.exists_le
  obtain ⟨c6s, d6s, h6s⟩ := hinit_poly.2.exists_le
  obtain ⟨D, hD2, hd1, hd1s, hd2, hd2s, hd3, hd3s, hd4, hd4s, hd5, hd5s, hd6, hd6s⟩ :
      ∃ D, 2 ≤ D ∧ d1 ≤ D ∧ d1s ≤ D ∧ d2 ≤ D ∧ d2s ≤ D ∧ d3 ≤ D ∧ d3s ≤ D ∧
        d4 ≤ D ∧ d4s ≤ D ∧ d5 ≤ D ∧ d5s ≤ D ∧ d6 ≤ D ∧ d6s ≤ D :=
    ⟨d1 + d1s + d2 + d2s + d3 + d3s + d4 + d4s + d5 + d5s + d6 + d6s + 2,
      by omega, by omega, by omega, by omega, by omega, by omega, by omega,
      by omega, by omega, by omega, by omega, by omega, by omega⟩
  let K0 := 100 ^ D *
    (c1 + c1s + c2 + c2s + c3 + c3s + c4 + c4s + c5 + c5s + c6 + c6s + 20)
  refine ⟨5 * K0 + 200, D, fun {evalF} cEval ↦ ?_⟩
  let cEvalAt : NativeCertificate
      (fun r : ℕ × ((ℕ × ℕ × ℕ) × CoeffTestState) ↦ evalF r.2.2.2.1)
      (encPair encNat encCoeffRunSt) encNat :=
    cEval.comp (NativeCertificate.ofPolyTime coeffTestProjW_poly)
  let cBody : NativeCertificate (coeffTestBodyFn evalF)
      (encPair encNat encCoeffRunSt) encCoeffRunSt :=
    (NativeCertificate.ofPolyTime coeffTestStepPost_poly).comp
      ((NativeCertificate.ofPolyTime coeffTestRunId_poly).prod cEvalAt)
  let cInit : NativeCertificate
      (fun q : ℕ × ℕ × ℕ × ℕ ↦ ((q.1, q.2.2.1, q.2.2.2), (0, 1 % q.1, 1 % q.1)))
      encCoeffIn encCoeffRunSt :=
    NativeCertificate.ofPolyTime coeffTestInit_poly
  let cCount : NativeCertificate (fun q : ℕ × ℕ × ℕ × ℕ ↦ q.2.1) encCoeffIn encNat :=
    NativeCertificate.ofPolyTime coeffTestCount_poly
  -- Build the single uniform certificate via `IndexFold.certificate`.
  let cRun : NativeCertificate
      (fun q : ℕ × ℕ × ℕ × ℕ ↦
        IndexFold.run (coeffTestBodyFn evalF) q.2.1
          ((q.1, q.2.2.1, q.2.2.2), (0, 1 % q.1, 1 % q.1)))
      encCoeffIn (encPair encNat encCoeffRunSt) :=
    IndexFold.certificate cCount cInit cBody
  let cFold : NativeCertificate
      (fun q : ℕ × ℕ × ℕ × ℕ ↦ ((q.1, q.2.2.1, q.2.2.2),
        (List.range q.2.1).foldl (fun st _ ↦ coeffTestStep q.1 q.2.2.1 q.2.2.2 evalF st)
          (0, 1 % q.1, 1 % q.1)))
      encCoeffIn encCoeffRunSt :=
    (cRun.snd).congr fun q ↦ by
      obtain ⟨h1, h2⟩ := coeffTestRunBody_eq q.1 q.2.2.1 q.2.2.2 evalF q.2.1
      exact Prod.ext h1 h2
  let cert : NativeCertificate
      (fun q : ℕ × ℕ × ℕ × ℕ ↦ coeffTestZMod q.1 q.2.1 q.2.2.1 q.2.2.2 evalF)
      encCoeffIn encBool :=
    (NativeCertificate.ofPolyTime coeffTestDec0_poly).comp cFold
  refine ⟨cert, fun p N ω invT T S hp hω_lt hinv_lt heval_lt hT hS ↦ ?_⟩
  let qIn : ℕ × ℕ × ℕ × ℕ := (p, N, ω, invT)
  have henc_len : ∀ n : ℕ, (encNat n).length = n.size := fun n ↦ Nat.size_eq_bits_len n
  have hB1 : 1 ≤ p.size + N.size + 1 := by omega
  let B : ℕ := p.size + N.size + 1
  have hpow_B : ∀ {a e : ℕ}, a ≤ 100 * B → e ≤ D → a ^ e ≤ 100 ^ D * B ^ D := by
    intro a e ha he
    calc a ^ e ≤ (100 * B) ^ e := Nat.pow_le_pow_left ha e
      _ = 100 ^ e * B ^ e := Nat.mul_pow _ _ _
      _ ≤ 100 ^ D * B ^ D := Nat.mul_le_mul
          (Nat.pow_le_pow_right (by omega) he)
          (Nat.pow_le_pow_right hB1 he)
  have hK0_mul : ∀ {c : ℕ},
      c ≤ c1 + c1s + c2 + c2s + c3 + c3s + c4 + c4s + c5 + c5s + c6 + c6s + 20 →
      c * (100 ^ D * B ^ D) ≤ K0 * B ^ D := by
    intro c hc
    calc c * (100 ^ D * B ^ D)
        = (100 ^ D * c) * B ^ D := by ring
      _ ≤ K0 * B ^ D := Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ hc)
  have hst_lt : ∀ j : ℕ,
      let rs := (IndexFold.run (coeffTestBodyFn evalF) j ((p, ω, invT), (0, 1 % p, 1 % p))).2
      rs.1.1 = p ∧ rs.1.2.1 = ω ∧ rs.1.2.2 = invT ∧
      rs.2.1 < p ∧ rs.2.2.1 < p ∧ rs.2.2.2 < p := by
    intro j
    obtain ⟨hpar, hst_eq⟩ := coeffTestRunBody_eq p ω invT evalF j
    have hr1 : ((IndexFold.run (coeffTestBodyFn evalF) j
        ((p, ω, invT), (0, 1 % p, 1 % p))).2).1 = (p, ω, invT) := hpar
    have hr2 : ((IndexFold.run (coeffTestBodyFn evalF) j
        ((p, ω, invT), (0, 1 % p, 1 % p))).2).2 =
        (List.range j).foldl (fun st _ ↦ coeffTestStep p ω invT evalF st) (0, 1 % p, 1 % p) :=
      hst_eq
    refine ⟨by rw [hr1], by rw [hr1], by rw [hr1], ?_, ?_, ?_⟩
    · rw [hr2]
      cases j with
      | zero => simp only [List.range_zero, List.foldl_nil]; omega
      | succ k =>
        simp only [List.range_succ, List.foldl_append, List.foldl_cons, List.foldl_nil,
          coeffTestStep]
        exact Nat.mod_lt _ (by omega)
    · rw [hr2]
      cases j with
      | zero => simp only [List.range_zero, List.foldl_nil]; exact Nat.mod_lt _ (by omega)
      | succ k =>
        simp only [List.range_succ, List.foldl_append, List.foldl_cons, List.foldl_nil,
          coeffTestStep]
        exact Nat.mod_lt _ (by omega)
    · rw [hr2]
      cases j with
      | zero => simp only [List.range_zero, List.foldl_nil]; exact Nat.mod_lt _ (by omega)
      | succ k =>
        simp only [List.range_succ, List.foldl_append, List.foldl_cons, List.foldl_nil,
          coeffTestStep]
        exact Nat.mod_lt _ (by omega)
  have hst_len : ∀ j : ℕ,
      (encCoeffRunSt (IndexFold.run (coeffTestBodyFn evalF) j
        ((p, ω, invT), (0, 1 % p, 1 % p))).2).length ≤ 20 * p.size + 20 := by
    intro j
    obtain ⟨hp_eq, hω_eq, hinv_eq, h1, h2, h3⟩ := hst_lt j
    set rs := (IndexFold.run (coeffTestBodyFn evalF) j ((p, ω, invT), (0, 1 % p, 1 % p))).2
    have hsp : rs.1.1.size ≤ p.size := by rw [hp_eq]
    have hsω : rs.1.2.1.size ≤ p.size := Nat.size_le_size (by rw [hω_eq]; omega)
    have hsi : rs.1.2.2.size ≤ p.size := Nat.size_le_size (by rw [hinv_eq]; omega)
    have hs1 : rs.2.1.size ≤ p.size := Nat.size_le_size h1.le
    have hs2 : rs.2.2.1.size ≤ p.size := Nat.size_le_size h2.le
    have hs3 : rs.2.2.2.size ≤ p.size := Nat.size_le_size h3.le
    simp only [encCoeffRunSt, encCoeffParams, encCoeffSt, length_encPair, henc_len]
    omega
  have hqIn_len : (encCoeffIn qIn).length ≤ 10 * B := by
    have hsω : ω.size ≤ p.size := Nat.size_le_size hω_lt.le
    have hsi : invT.size ≤ p.size := Nat.size_le_size hinv_lt.le
    simp only [encCoeffIn, qIn, length_encPair, henc_len, B]
    omega
  have hr_len : ∀ j, j ≤ N →
      (encPair encNat encCoeffRunSt
        (IndexFold.run (coeffTestBodyFn evalF) j
          ((p, ω, invT), (0, 1 % p, 1 % p)))).length + 1 ≤ 30 * B := by
    intro j hj
    have hq1 : (IndexFold.run (coeffTestBodyFn evalF) j
        ((p, ω, invT), (0, 1 % p, 1 % p))).1 = j :=
      IndexFold.run_index (coeffTestBodyFn evalF) j _
    rw [length_encPair, hq1, henc_len]
    have hjsz : j.size ≤ N.size := Nat.size_le_size hj
    have hsl := hst_len j
    dsimp only [B]
    omega
  have hround_ts : ∀ j, j ≤ N →
      cBody.time (IndexFold.run (coeffTestBodyFn evalF) j
        ((p, ω, invT), (0, 1 % p, 1 % p))) ≤ T + K0 * B ^ D ∧
      cBody.space (IndexFold.run (coeffTestBodyFn evalF) j
        ((p, ω, invT), (0, 1 % p, 1 % p))) ≤ S + K0 * B ^ D := by
    intro j hj
    set r := IndexFold.run (coeffTestBodyFn evalF) j ((p, ω, invT), (0, 1 % p, 1 % p))
    have hrl : (encPair encNat encCoeffRunSt r).length + 1 ≤ 30 * B := hr_len j hj
    have hr_le : (encPair encNat encCoeffRunSt r).length + 1 ≤ 100 * B := by omega
    have hw_lt : r.2.2.2.1 < p := (hst_lt j).2.2.2.2.1
    have hv_lt : evalF r.2.2.2.1 < p := heval_lt r.2.2.2.1 hw_lt
    have hv_len : (encNat (evalF r.2.2.2.1)).length ≤ p.size := by
      rw [henc_len]; exact Nat.size_le_size hv_lt.le
    have hpair_len : (encPair (encPair encNat encCoeffRunSt) encNat
        (r, evalF r.2.2.2.1)).length + 1 ≤ 100 * B := by
      rw [length_encPair]; dsimp only [B] at hrl ⊢; omega
    have ht1 : (NativeCertificate.ofPolyTime coeffTestProjW_poly).time r ≤
        c1 * (100 ^ D * B ^ D) :=
      (h1t r).trans (Nat.mul_le_mul_left c1 (hpow_B hr_le hd1))
    have hs1 : (NativeCertificate.ofPolyTime coeffTestProjW_poly).space r ≤
        c1s * (100 ^ D * B ^ D) :=
      (h1s r).trans (Nat.mul_le_mul_left c1s (hpow_B hr_le hd1s))
    have ht2 : (NativeCertificate.ofPolyTime coeffTestStepPost_poly).time (r, evalF r.2.2.2.1) ≤
        c2 * (100 ^ D * B ^ D) :=
      (h2t (r, evalF r.2.2.2.1)).trans (Nat.mul_le_mul_left c2 (hpow_B hpair_len hd2))
    have hs2 : (NativeCertificate.ofPolyTime coeffTestStepPost_poly).space (r, evalF r.2.2.2.1) ≤
        c2s * (100 ^ D * B ^ D) :=
      (h2s (r, evalF r.2.2.2.1)).trans (Nat.mul_le_mul_left c2s (hpow_B hpair_len hd2s))
    have ht3 : (NativeCertificate.ofPolyTime coeffTestRunId_poly).time r ≤
        c3 * (100 ^ D * B ^ D) :=
      (h3t r).trans (Nat.mul_le_mul_left c3 (hpow_B hr_le hd3))
    have hs3 : (NativeCertificate.ofPolyTime coeffTestRunId_poly).space r ≤
        c3s * (100 ^ D * B ^ D) :=
      (h3s r).trans (Nat.mul_le_mul_left c3s (hpow_B hr_le hd3s))
    have hte := hT r.2.2.2.1 hw_lt
    have hse := hS r.2.2.2.1 hw_lt
    have hcbody_t : cBody.time r =
        (NativeCertificate.ofPolyTime coeffTestRunId_poly).time r +
        ((NativeCertificate.ofPolyTime coeffTestProjW_poly).time r + cEval.time r.2.2.2.1) +
        (NativeCertificate.ofPolyTime coeffTestStepPost_poly).time (r, evalF r.2.2.2.1) := rfl
    have hcbody_s : cBody.space r =
        (NativeCertificate.ofPolyTime coeffTestRunId_poly).space r +
        ((NativeCertificate.ofPolyTime coeffTestProjW_poly).space r + cEval.space r.2.2.2.1) +
        (NativeCertificate.ofPolyTime coeffTestStepPost_poly).space (r, evalF r.2.2.2.1) := rfl
    rw [hcbody_t, hcbody_s]
    have hK0_ge : (c1 + c2 + c3) * (100 ^ D * B ^ D) ≤ K0 * B ^ D := hK0_mul (by omega)
    have hK0_ge_s : (c1s + c2s + c3s) * (100 ^ D * B ^ D) ≤ K0 * B ^ D := hK0_mul (by omega)
    constructor
    · have : c3 * (100 ^ D * B ^ D) + c1 * (100 ^ D * B ^ D) +
          c2 * (100 ^ D * B ^ D) = (c1 + c2 + c3) * (100 ^ D * B ^ D) := by ring
      omega
    · have : c3s * (100 ^ D * B ^ D) + c1s * (100 ^ D * B ^ D) +
          c2s * (100 ^ D * B ^ D) = (c1s + c2s + c3s) * (100 ^ D * B ^ D) := by ring
      omega
  have hqIn_le : (encCoeffIn qIn).length + 1 ≤ 100 * B := by omega
  have ht4 : cCount.time qIn ≤ K0 * B ^ D :=
    ((h4t qIn).trans (Nat.mul_le_mul_left c4 (hpow_B hqIn_le hd4))).trans (hK0_mul (by omega))
  have hs4 : cCount.space qIn ≤ K0 * B ^ D :=
    ((h4s qIn).trans (Nat.mul_le_mul_left c4s (hpow_B hqIn_le hd4s))).trans (hK0_mul (by omega))
  have ht6 : cInit.time qIn ≤ K0 * B ^ D :=
    ((h6t qIn).trans (Nat.mul_le_mul_left c6 (hpow_B hqIn_le hd6))).trans (hK0_mul (by omega))
  have hs6 : cInit.space qIn ≤ K0 * B ^ D :=
    ((h6s qIn).trans (Nat.mul_le_mul_left c6s (hpow_B hqIn_le hd6s))).trans (hK0_mul (by omega))
  set res := ((p, ω, invT),
    (List.range N).foldl (fun st _ ↦ coeffTestStep p ω invT evalF st) (0, 1 % p, 1 % p))
  have hres_len : (encCoeffRunSt res).length + 1 ≤ 20 * B + 20 := by
    have hsl := hst_len N
    obtain ⟨h1, h2⟩ := coeffTestRunBody_eq p ω invT evalF N
    have hres_eq : (IndexFold.run (coeffTestBodyFn evalF) N
        ((p, ω, invT), (0, 1 % p, 1 % p))).2 = res :=
      Prod.ext h1 h2
    rw [hres_eq] at hsl
    dsimp only [B]
    omega
  have hres_le : (encCoeffRunSt res).length + 1 ≤ 100 * B := by omega
  have ht5 : (NativeCertificate.ofPolyTime coeffTestDec0_poly).time res ≤ K0 * B ^ D :=
    ((h5t res).trans (Nat.mul_le_mul_left c5 (hpow_B hres_le hd5))).trans (hK0_mul (by omega))
  have hs5 : (NativeCertificate.ofPolyTime coeffTestDec0_poly).space res ≤ K0 * B ^ D :=
    ((h5s res).trans (Nat.mul_le_mul_left c5s (hpow_B hres_le hd5s))).trans (hK0_mul (by omega))
  have hB_le_BD : B ≤ B ^ D := by
    calc B = B ^ 1 := (pow_one B).symm
      _ ≤ B ^ D := Nat.pow_le_pow_right hB1 (by omega)
  have hBD_ge_B2 : B ^ 2 ≤ B ^ D := Nat.pow_le_pow_right hB1 (by omega)
  have h1_le_BD : 1 ≤ B ^ D := Nat.one_le_pow D B hB1
  have hN_len : (encNat N).length ≤ B := by
    rw [henc_len]; dsimp only [B]; omega
  have hN_sq : ((encNat N).length + 1) ^ 2 ≤ 4 * B ^ 2 := by
    have h1 : (encNat N).length + 1 ≤ 2 * B := by omega
    calc ((encNat N).length + 1) ^ 2 ≤ (2 * B) ^ 2 := Nat.pow_le_pow_left h1 2
      _ = 4 * B ^ 2 := by ring
  let initSt : (ℕ × ℕ × ℕ) × CoeffTestState := ((p, ω, invT), (0, 1 % p, 1 % p))
  have hiter_eq : ∀ j, (IndexFold.step (coeffTestBodyFn evalF))^[j] (0, initSt) =
      IndexFold.run (coeffTestBodyFn evalF) j initSt :=
    fun _ ↦ rfl
  have hmaxT : NativeCertificate.maxRoundTime (IndexFold.roundCertificate cBody) N (0, initSt) ≤
      T + K0 * B ^ D + 36 * B ^ D := by
    apply NativeCertificate.maxRoundTime_le
    intro j hj
    rw [hiter_eq]
    have hjl : (encPair encNat encCoeffRunSt
        (IndexFold.run (coeffTestBodyFn evalF) j initSt)).length ≤ 30 * B := by
      have := hr_len j hj; dsimp only [initSt]; omega
    have hj_sz : (encNat (IndexFold.run (coeffTestBodyFn evalF) j initSt).1).length + 1 ≤
        2 * B := by
      rw [IndexFold.run_index, henc_len]
      have : j.size ≤ N.size := Nat.size_le_size hj
      dsimp only [B]; omega
    have hj_sq : ((encNat (IndexFold.run (coeffTestBodyFn evalF) j initSt).1).length + 1) ^ 2 ≤
        4 * B ^ 2 := by
      calc ((encNat (IndexFold.run (coeffTestBodyFn evalF) j initSt).1).length + 1) ^ 2
          ≤ (2 * B) ^ 2 := Nat.pow_le_pow_left hj_sz 2
        _ = 4 * B ^ 2 := by ring
    have hrt := (hround_ts j hj).1
    dsimp only [IndexFold.roundCertificate, initSt] at *
    omega
  have hmaxS : NativeCertificate.maxRoundSpace (IndexFold.roundCertificate cBody) N (0, initSt) ≤
      S + K0 * B ^ D + 34 * B ^ D := by
    apply NativeCertificate.maxRoundSpace_le
    intro j hj
    rw [hiter_eq]
    have hjl : (encPair encNat encCoeffRunSt
        (IndexFold.run (coeffTestBodyFn evalF) j initSt)).length ≤ 30 * B := by
      have := hr_len j hj; dsimp only [initSt]; omega
    have hj_sz : (encNat (IndexFold.run (coeffTestBodyFn evalF) j initSt).1).length + 1 ≤
        2 * B := by
      rw [IndexFold.run_index, henc_len]
      have : j.size ≤ N.size := Nat.size_le_size hj
      dsimp only [B]; omega
    have hrs := (hround_ts j hj).2
    dsimp only [IndexFold.roundCertificate, initSt] at *
    omega
  have hmaxL : NativeCertificate.maxStateLength (encPair encNat encCoeffRunSt)
      (IndexFold.step (coeffTestBodyFn evalF)) N (0, initSt) ≤ 30 * B ^ D := by
    apply NativeCertificate.maxStateLength_le
    intro j hj
    rw [hiter_eq]
    have hrl := hr_len j hj
    dsimp only [initSt]
    omega
  have hcRun_t : cRun.time qIn ≤
      2 * K0 * B ^ D + 10 * B ^ D + (N + 1) * (T + K0 * B ^ D + 70 * B ^ D) := by
    have hcRun_eq : cRun.time qIn =
        cCount.time qIn + ((encCoeffIn qIn).length + cInit.time qIn) +
        (N + 1) * (NativeCertificate.maxRoundTime (IndexFold.roundCertificate cBody) N (0, initSt) +
          NativeCertificate.maxStateLength (encPair encNat encCoeffRunSt)
            (IndexFold.step (coeffTestBodyFn evalF)) N (0, initSt) +
          ((encNat N).length + 1) ^ 2) := rfl
    have hmul : (N + 1) *
        (NativeCertificate.maxRoundTime (IndexFold.roundCertificate cBody) N (0, initSt) +
          NativeCertificate.maxStateLength (encPair encNat encCoeffRunSt)
            (IndexFold.step (coeffTestBodyFn evalF)) N (0, initSt) +
          ((encNat N).length + 1) ^ 2) ≤
        (N + 1) * (T + K0 * B ^ D + 70 * B ^ D) :=
      Nat.mul_le_mul_left (N + 1) (by omega)
    have h2K0 : 2 * K0 * B ^ D = 2 * (K0 * B ^ D) := by ring
    rw [hcRun_eq, h2K0]
    omega
  have hcRun_s : cRun.space qIn ≤ S + 3 * K0 * B ^ D + 76 * B ^ D := by
    have hcRun_eq : cRun.space qIn =
        cCount.space qIn + ((encCoeffIn qIn).length + cInit.space qIn) +
        NativeCertificate.maxRoundSpace (IndexFold.roundCertificate cBody) N (0, initSt) +
        NativeCertificate.maxStateLength (encPair encNat encCoeffRunSt)
          (IndexFold.step (coeffTestBodyFn evalF)) N (0, initSt) +
        (encNat N).length := rfl
    have h3K0 : 3 * K0 * B ^ D = 3 * (K0 * B ^ D) := by ring
    rw [hcRun_eq, h3K0]
    omega
  have hcert_t : cert.time qIn =
      cRun.time qIn + (NativeCertificate.ofPolyTime coeffTestDec0_poly).time res := rfl
  have hcert_s : cert.space qIn =
      cRun.space qIn + (NativeCertificate.ofPolyTime coeffTestDec0_poly).space res := rfl
  change cert.time qIn ≤ (5 * K0 + 200) * (N + 1) * (T + B ^ D) ∧
    cert.space qIn ≤ (5 * K0 + 200) * (S + B ^ D)
  rw [hcert_t, hcert_s]
  constructor
  · have hextra : 2 * K0 * B ^ D + 10 * B ^ D + K0 * B ^ D ≤
        (N + 1) * ((3 * K0 + 10) * B ^ D) := by
      have h1 : 2 * K0 * B ^ D + 10 * B ^ D + K0 * B ^ D = (3 * K0 + 10) * B ^ D := by ring
      rw [h1]
      exact Nat.le_mul_of_pos_left _ (Nat.succ_pos N)
    have hstep1 : 2 * K0 * B ^ D + 10 * B ^ D +
          (N + 1) * (T + K0 * B ^ D + 70 * B ^ D) + K0 * B ^ D ≤
        (N + 1) * (T + (4 * K0 + 80) * B ^ D) := by
      have heq : (N + 1) * (T + K0 * B ^ D + 70 * B ^ D) + (N + 1) * ((3 * K0 + 10) * B ^ D) =
          (N + 1) * (T + (4 * K0 + 80) * B ^ D) := by ring
      omega
    have hstep2 : (N + 1) * (T + (4 * K0 + 80) * B ^ D) ≤
        (5 * K0 + 200) * (N + 1) * (T + B ^ D) := by
      have hmid : T + (4 * K0 + 80) * B ^ D ≤ (5 * K0 + 200) * (T + B ^ D) := by
        have hTle : T ≤ (5 * K0 + 200) * T := Nat.le_mul_of_pos_left T (by omega)
        have hBle : (4 * K0 + 80) * B ^ D ≤ (5 * K0 + 200) * B ^ D :=
          Nat.mul_le_mul_right _ (by omega)
        rw [Nat.mul_add]
        omega
      calc (N + 1) * (T + (4 * K0 + 80) * B ^ D)
          ≤ (N + 1) * ((5 * K0 + 200) * (T + B ^ D)) := Nat.mul_le_mul_left _ hmid
        _ = (5 * K0 + 200) * (N + 1) * (T + B ^ D) := by ring
    exact le_trans (Nat.add_le_add hcRun_t ht5) (hstep1.trans hstep2)
  · have hSle : S ≤ (5 * K0 + 200) * S := Nat.le_mul_of_pos_left S (by omega)
    have hBle : (4 * K0 + 76) * B ^ D ≤ (5 * K0 + 200) * B ^ D :=
      Nat.mul_le_mul_right _ (by omega)
    have hcomb : S + 3 * K0 * B ^ D + 76 * B ^ D + K0 * B ^ D = S + (4 * K0 + 76) * B ^ D := by
      ring
    rw [Nat.mul_add]
    omega

/-- Target-degree streaming mod-`p` coefficient tester (`lem:test`): computes
`invT = ω ^ (N - t) mod p` in `N - t` modular multiplications and runs `coeffTestZMod`. -/
@[expose] def coeffTestZModByDeg (p N ω t : ℕ) (evalF : ℕ → ℕ) : Bool :=
  let invT := (List.range (N - t)).foldl (fun acc _ ↦ (acc * ω) % p) (1 % p)
  coeffTestZMod p N ω invT evalF

private lemma modPowIter_eq (p ω k : ℕ) :
    (((List.range k).foldl (fun acc _ ↦ (acc * ω) % p) (1 % p) : ℕ) : ZMod p) =
      (ω : ZMod p) ^ k := by
  induction k with
  | zero =>
    simp
  | succ k ih =>
    simp only [List.range_succ, List.foldl_append, List.foldl_cons, List.foldl_nil,
      ZMod.natCast_mod, Nat.cast_mul, pow_succ]
    rw [ih]

/-- **Exactness of `coeffTestZModByDeg` (`lem:test`)**: given target degree `t ≤ d < N < p` and a
primitive `N`-th root of unity `ω` in `ZMod p`, `coeffTestZModByDeg p N ω t evalF` decides
`f.coeff t = 0` without taking `invT` as a separate parameter. -/
theorem coeffTestZModByDeg_eq_decide {p d N t ω : ℕ} [Fact p.Prime]
    (hω : IsPrimitiveRoot (ω : ZMod p) N) (hdN : d < N) (hNp : N < p) (ht : t ≤ d)
    (f : Polynomial (ZMod p)) (hf : f.natDegree ≤ d)
    (evalF : ℕ → ℕ) (heval : ∀ a : ℕ, (evalF a : ZMod p) = f.eval (a : ZMod p)) :
    coeffTestZModByDeg p N ω t evalF = decide (f.coeff t = 0) := by
  unfold coeffTestZModByDeg
  apply coeffTestZMod_eq_decide hω hdN hNp ht _ f hf evalF heval
  rw [modPowIter_eq]
  have hmul : (ω : ZMod p) ^ t * (ω : ZMod p) ^ (N - t) = 1 := by
    rw [← pow_add, show t + (N - t) = N by omega, hω.pow_eq_one]
  calc (ω : ZMod p) ^ (N - t)
      = ((ω : ZMod p) ^ t)⁻¹ := (inv_eq_of_mul_eq_one_right hmul).symm
    _ = ((ω : ZMod p)⁻¹) ^ t := (inv_pow _ _).symm

private lemma modPowRun_state_eq (p ω k : ℕ) :
    let body : ℕ × (ℕ × ℕ × ℕ) → ℕ × ℕ × ℕ :=
      fun r ↦ (r.2.1, r.2.2.1, (r.2.2.2 * r.2.2.1) % r.2.1)
    let res := IndexFold.run body k (p, ω, 1 % p)
    res.2.1 = p ∧ res.2.2.1 = ω ∧
    res.2.2.2 = (List.range k).foldl (fun acc _ ↦ (acc * ω) % p) (1 % p) := by
  intro body
  induction k with
  | zero =>
    simp
  | succ k ih =>
    rw [IndexFold.run_succ]
    obtain ⟨hp_eq, hω_eq, hacc⟩ := ih
    simp only [IndexFold.step, List.range_succ, List.foldl_append, List.foldl_cons, List.foldl_nil]
    refine ⟨hp_eq, hω_eq, ?_⟩
    dsimp only [body]
    rw [hp_eq, hω_eq, hacc]

/-- **Uniform machine-level time and space bounds for `coeffTestZModByDeg` (`lem:test`)**:
universal constants `C` and `d_exp` (independent of `evalF`, `cEval`, `p`, `N`, `ω`, `t`, `T`,
`S`) and a single multi-tape Turing machine computing
`(p, N, ω, t) ↦ coeffTestZModByDeg p N ω t evalF` in time
`≤ C * (N + 1) * (T + (p.size + N.size + 1) ^ d_exp)` and space
`≤ C * (S + (p.size + N.size + 1) ^ d_exp)` whenever `2 ≤ p`, `ω < p`, `t ≤ N`, `evalF a < p`,
`cEval.time a ≤ T`, and `cEval.space a ≤ S` on `a < p`. -/
theorem coeffTestZModByDeg_time_and_space :
    ∃ C d_exp : ℕ,
      ∀ {evalF : ℕ → ℕ} (cEval : NativeCertificate evalF encNat encNat),
        ∃ cert : NativeCertificate
            (fun q : ℕ × ℕ × ℕ × ℕ ↦ coeffTestZModByDeg q.1 q.2.1 q.2.2.1 q.2.2.2 evalF)
            (encPair encNat (encPair encNat (encPair encNat encNat))) encBool,
          ∀ (p N ω t T S : ℕ),
            2 ≤ p → ω < p → t ≤ N →
            (∀ a < p, evalF a < p) →
            (∀ a < p, cEval.time a ≤ T) →
            (∀ a < p, cEval.space a ≤ S) →
            cert.time (p, N, ω, t) ≤
              C * (N + 1) * (T + (p.size + N.size + 1) ^ d_exp) ∧
            cert.space (p, N, ω, t) ≤
              C * (S + (p.size + N.size + 1) ^ d_exp) := by
  let encIn : (ℕ × ℕ × ℕ × ℕ) ↪ List Bool :=
    encPair encNat (encPair encNat (encPair encNat encNat))
  let encSt : (ℕ × ℕ × ℕ) ↪ List Bool := encPair encNat (encPair encNat encNat)
  let bodyPow : ℕ × (ℕ × ℕ × ℕ) → ℕ × ℕ × ℕ :=
    fun r ↦ (r.2.1, r.2.2.1, (r.2.2.2 * r.2.2.1) % r.2.1)
  have hbodyPow_poly : ComputableInPolyTime bodyPow (encPair encNat encSt) encSt := by
    have hst := snd encNat encSt
    have hp := (fst encNat (encPair encNat encNat)).comp hst
    have hst2 := (snd encNat (encPair encNat encNat)).comp hst
    have hω := (fst encNat encNat).comp hst2
    have hacc := (snd encNat encNat).comp hst2
    exact hp.prod (hω.prod (binary_mod' (binary_mul.comp (hacc.prod hω)) hp))
  have hinitPow_poly : ComputableInPolyTime
      (fun q : ℕ × ℕ × ℕ × ℕ ↦ (q.1, q.2.2.1, 1 % q.1)) encIn encSt := by
    have hp := fst encNat (encPair encNat (encPair encNat encNat))
    have hω := (fst encNat encNat).comp
      ((snd encNat (encPair encNat encNat)).comp
        (snd encNat (encPair encNat (encPair encNat encNat))))
    exact hp.prod (hω.prod (binary_mod' (const 1) hp))
  have hcntPow_poly : ComputableInPolyTime
      (fun q : ℕ × ℕ × ℕ × ℕ ↦ q.2.1 - q.2.2.2) encIn encNat := by
    have hq2 := snd encNat (encPair encNat (encPair encNat encNat))
    have hN := (fst encNat (encPair encNat encNat)).comp hq2
    have ht := (snd encNat encNat).comp ((snd encNat (encPair encNat encNat)).comp hq2)
    exact binary_sub.comp (hN.prod ht)
  have hpre_poly : ComputableInPolyTime
      (fun p : (ℕ × ℕ × ℕ × ℕ) × (ℕ × ℕ × ℕ) ↦ (p.1.1, p.1.2.1, p.1.2.2.1, p.2.2.2))
      (encPair encIn encSt) encIn := by
    have hq := fst encIn encSt
    have hst := snd encIn encSt
    have hp := (fst encNat (encPair encNat (encPair encNat encNat))).comp hq
    have hq2 := (snd encNat (encPair encNat (encPair encNat encNat))).comp hq
    have hN := (fst encNat (encPair encNat encNat)).comp hq2
    have hω := (fst encNat encNat).comp ((snd encNat (encPair encNat encNat)).comp hq2)
    have hinvT := (snd encNat encNat).comp ((snd encNat (encPair encNat encNat)).comp hst)
    exact hp.prod (hN.prod (hω.prod hinvT))
  have hidIn_poly := ComputableInPolyTime.id' (encIn := encIn)
  obtain ⟨C0, d0, hCore⟩ := coeffTestZMod_time_and_space
  have hb_poly := NativeCertificate.ofPolyTime_isPolynomial hbodyPow_poly
  have hi_poly := NativeCertificate.ofPolyTime_isPolynomial hinitPow_poly
  have hc_poly := NativeCertificate.ofPolyTime_isPolynomial hcntPow_poly
  have hp_poly := NativeCertificate.ofPolyTime_isPolynomial hpre_poly
  have hid_poly := NativeCertificate.ofPolyTime_isPolynomial hidIn_poly
  obtain ⟨cb, db, hbt⟩ := hb_poly.1.exists_le
  obtain ⟨cbs, dbs, hbs⟩ := hb_poly.2.exists_le
  obtain ⟨ci, di, hit⟩ := hi_poly.1.exists_le
  obtain ⟨cis, dis, his⟩ := hi_poly.2.exists_le
  obtain ⟨cc, dc, hct⟩ := hc_poly.1.exists_le
  obtain ⟨ccs, dcs, hcs⟩ := hc_poly.2.exists_le
  obtain ⟨cp, dp, hpt⟩ := hp_poly.1.exists_le
  obtain ⟨cps, dps, hps⟩ := hp_poly.2.exists_le
  obtain ⟨cid, did, hidt⟩ := hid_poly.1.exists_le
  obtain ⟨cids, dids, hids⟩ := hid_poly.2.exists_le
  obtain ⟨D, hD2, hd0, hdb, hdbs, hdi, hdis, hdc, hdcs, hdp, hdps, hdid, hdids⟩ :
      ∃ D, 2 ≤ D ∧ d0 ≤ D ∧ db ≤ D ∧ dbs ≤ D ∧ di ≤ D ∧ dis ≤ D ∧
        dc ≤ D ∧ dcs ≤ D ∧ dp ≤ D ∧ dps ≤ D ∧ did ≤ D ∧ dids ≤ D :=
    ⟨d0 + db + dbs + di + dis + dc + dcs + dp + dps + did + dids + 2,
      by omega, by omega, by omega, by omega, by omega, by omega,
      by omega, by omega, by omega, by omega, by omega, by omega⟩
  let K1 := 100 ^ D * (cb + cbs + ci + cis + cc + ccs + cp + cps + cid + cids + 20)
  refine ⟨C0 + 5 * K1 + 200, D, fun {evalF} cEval ↦ ?_⟩
  obtain ⟨cert0, hcert0⟩ := hCore cEval
  let cPowRun : NativeCertificate
      (fun q : ℕ × ℕ × ℕ × ℕ ↦
        IndexFold.run bodyPow (q.2.1 - q.2.2.2) (q.1, q.2.2.1, 1 % q.1))
      encIn (encPair encNat encSt) :=
    IndexFold.certificate (NativeCertificate.ofPolyTime hcntPow_poly)
      (NativeCertificate.ofPolyTime hinitPow_poly) (NativeCertificate.ofPolyTime hbodyPow_poly)
  let cPow : NativeCertificate
      (fun q : ℕ × ℕ × ℕ × ℕ ↦
        (q.1, q.2.2.1,
          (List.range (q.2.1 - q.2.2.2)).foldl (fun acc _ ↦ (acc * q.2.2.1) % q.1) (1 % q.1)))
      encIn encSt :=
    (cPowRun.snd).congr fun q ↦ by
      obtain ⟨hp_eq, hω_eq, hacc⟩ := modPowRun_state_eq q.1 q.2.2.1 (q.2.1 - q.2.2.2)
      exact Prod.ext hp_eq (Prod.ext hω_eq hacc)
  let cPrep : NativeCertificate
      (fun q : ℕ × ℕ × ℕ × ℕ ↦
        (q.1, q.2.1, q.2.2.1,
          (List.range (q.2.1 - q.2.2.2)).foldl (fun acc _ ↦ (acc * q.2.2.1) % q.1) (1 % q.1)))
      encIn encIn :=
    (NativeCertificate.ofPolyTime hpre_poly).comp
      ((NativeCertificate.ofPolyTime hidIn_poly).prod cPow)
  let cert : NativeCertificate
      (fun q : ℕ × ℕ × ℕ × ℕ ↦ coeffTestZModByDeg q.1 q.2.1 q.2.2.1 q.2.2.2 evalF)
      encIn encBool :=
    (cert0.comp cPrep).congr fun _ ↦ rfl
  refine ⟨cert, fun p N ω t T S hp hω_lt ht_le heval_lt hT hS ↦ ?_⟩
  let qIn : ℕ × ℕ × ℕ × ℕ := (p, N, ω, t)
  let invT := (List.range (N - t)).foldl (fun acc _ ↦ (acc * ω) % p) (1 % p)
  have hinv_lt : invT < p := by
    dsimp only [invT]
    cases hNt : N - t with
    | zero => simp only [List.range_zero, List.foldl_nil]; exact Nat.mod_lt _ (by omega)
    | succ k =>
      simp only [List.range_succ, List.foldl_append, List.foldl_cons, List.foldl_nil]
      exact Nat.mod_lt _ (by omega)
  have henc_len : ∀ n : ℕ, (encNat n).length = n.size := fun n ↦ Nat.size_eq_bits_len n
  let B : ℕ := p.size + N.size + 1
  have hB1 : 1 ≤ B := by dsimp only [B]; omega
  have hpow_B : ∀ {a e : ℕ}, a ≤ 100 * B → e ≤ D → a ^ e ≤ 100 ^ D * B ^ D := by
    intro a e ha he
    calc a ^ e ≤ (100 * B) ^ e := Nat.pow_le_pow_left ha e
      _ = 100 ^ e * B ^ e := Nat.mul_pow _ _ _
      _ ≤ 100 ^ D * B ^ D := Nat.mul_le_mul
          (Nat.pow_le_pow_right (by omega) he)
          (Nat.pow_le_pow_right hB1 he)
  have hK1_mul : ∀ {c : ℕ},
      c ≤ cb + cbs + ci + cis + cc + ccs + cp + cps + cid + cids + 20 →
      c * (100 ^ D * B ^ D) ≤ K1 * B ^ D := by
    intro c hc
    calc c * (100 ^ D * B ^ D)
        = (100 ^ D * c) * B ^ D := by ring
      _ ≤ K1 * B ^ D := Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ hc)
  have hqIn_len : (encIn qIn).length ≤ 10 * B := by
    have hsω : ω.size ≤ p.size := Nat.size_le_size hω_lt.le
    have hst : t.size ≤ N.size := Nat.size_le_size ht_le
    simp only [encIn, qIn, length_encPair, henc_len, B]
    omega
  have hpow_st_lt : ∀ j : ℕ,
      let st := (IndexFold.run bodyPow j (p, ω, 1 % p)).2
      st.1 = p ∧ st.2.1 = ω ∧ st.2.2 < p := by
    intro j
    obtain ⟨hp_eq, hω_eq, hacc⟩ := modPowRun_state_eq p ω j
    refine ⟨hp_eq, hω_eq, ?_⟩
    rw [hacc]
    cases j with
    | zero => simp only [List.range_zero, List.foldl_nil]; exact Nat.mod_lt _ (by omega)
    | succ k =>
      simp only [List.range_succ, List.foldl_append, List.foldl_cons, List.foldl_nil]
      exact Nat.mod_lt _ (by omega)
  have hpow_st_len : ∀ j : ℕ,
      (encSt (IndexFold.run bodyPow j (p, ω, 1 % p)).2).length ≤ 10 * p.size + 10 := by
    intro j
    obtain ⟨hp_eq, hω_eq, hacc_lt⟩ := hpow_st_lt j
    set st := (IndexFold.run bodyPow j (p, ω, 1 % p)).2
    have hsp : st.1.size ≤ p.size := by rw [hp_eq]
    have hsω : st.2.1.size ≤ p.size := Nat.size_le_size (by rw [hω_eq]; omega)
    have hsi : st.2.2.size ≤ p.size := Nat.size_le_size hacc_lt.le
    simp only [encSt, length_encPair, henc_len]
    omega
  have hr_len : ∀ j, j ≤ N - t →
      (encPair encNat encSt (IndexFold.run bodyPow j (p, ω, 1 % p))).length ≤ 20 * B := by
    intro j hj
    rw [length_encPair, IndexFold.run_index, henc_len]
    have hjsz : j.size ≤ N.size := Nat.size_le_size (by omega)
    have hsl := hpow_st_len j
    dsimp only [B]
    omega
  have hB_le_BD : B ≤ B ^ D := by
    calc B = B ^ 1 := (pow_one B).symm
      _ ≤ B ^ D := Nat.pow_le_pow_right hB1 (by omega)
  have hBD_ge_B2 : B ^ 2 ≤ B ^ D := Nat.pow_le_pow_right hB1 (by omega)
  have h1_le_BD : 1 ≤ B ^ D := Nat.one_le_pow D B hB1
  have hNt_len : (encNat (N - t)).length + 1 ≤ 2 * B := by
    rw [henc_len]
    have : (N - t).size ≤ N.size := Nat.size_le_size (Nat.sub_le N t)
    dsimp only [B]; omega
  have hNt_sq : ((encNat (N - t)).length + 1) ^ 2 ≤ 4 * B ^ 2 := by
    calc ((encNat (N - t)).length + 1) ^ 2 ≤ (2 * B) ^ 2 := Nat.pow_le_pow_left hNt_len 2
      _ = 4 * B ^ 2 := by ring
  have hiter_eq : ∀ j, (IndexFold.step bodyPow)^[j] (0, (p, ω, 1 % p)) =
      IndexFold.run bodyPow j (p, ω, 1 % p) := fun _ ↦ rfl
  have hmaxT : NativeCertificate.maxRoundTime
      (IndexFold.roundCertificate (NativeCertificate.ofPolyTime hbodyPow_poly)) (N - t)
      (0, (p, ω, 1 % p)) ≤ K1 * B ^ D + 24 * B ^ D := by
    apply NativeCertificate.maxRoundTime_le
    intro j hj
    rw [hiter_eq]
    have hrl := hr_len j hj
    have hbt_j : (NativeCertificate.ofPolyTime hbodyPow_poly).time
        (IndexFold.run bodyPow j (p, ω, 1 % p)) ≤ K1 * B ^ D :=
      ((hbt _).trans (Nat.mul_le_mul_left cb (hpow_B (by omega) (by omega)))).trans
        (hK1_mul (by omega))
    have hjsz : (encNat (IndexFold.run bodyPow j (p, ω, 1 % p)).1).length + 1 ≤ 2 * B := by
      rw [IndexFold.run_index, henc_len]
      have : j.size ≤ N.size := Nat.size_le_size (by omega)
      dsimp only [B]; omega
    have hjsq : ((encNat (IndexFold.run bodyPow j (p, ω, 1 % p)).1).length + 1) ^ 2 ≤
        4 * B ^ 2 := by
      calc ((encNat (IndexFold.run bodyPow j (p, ω, 1 % p)).1).length + 1) ^ 2
          ≤ (2 * B) ^ 2 := Nat.pow_le_pow_left hjsz 2
        _ = 4 * B ^ 2 := by ring
    dsimp only [IndexFold.roundCertificate]
    omega
  have hmaxS : NativeCertificate.maxRoundSpace
      (IndexFold.roundCertificate (NativeCertificate.ofPolyTime hbodyPow_poly)) (N - t)
      (0, (p, ω, 1 % p)) ≤ K1 * B ^ D + 22 * B ^ D := by
    apply NativeCertificate.maxRoundSpace_le
    intro j hj
    rw [hiter_eq]
    have hrl := hr_len j hj
    have hbs_j : (NativeCertificate.ofPolyTime hbodyPow_poly).space
        (IndexFold.run bodyPow j (p, ω, 1 % p)) ≤ K1 * B ^ D :=
      ((hbs _).trans (Nat.mul_le_mul_left cbs (hpow_B (by omega) (by omega)))).trans
        (hK1_mul (by omega))
    have hjsz : (encNat (IndexFold.run bodyPow j (p, ω, 1 % p)).1).length + 1 ≤ 2 * B := by
      rw [IndexFold.run_index, henc_len]
      have : j.size ≤ N.size := Nat.size_le_size (by omega)
      dsimp only [B]; omega
    dsimp only [IndexFold.roundCertificate]
    omega
  have hmaxL : NativeCertificate.maxStateLength (encPair encNat encSt)
      (IndexFold.step bodyPow) (N - t) (0, (p, ω, 1 % p)) ≤ 20 * B ^ D := by
    apply NativeCertificate.maxStateLength_le
    intro j hj
    rw [hiter_eq]
    have hrl := hr_len j hj
    omega
  have hct : (NativeCertificate.ofPolyTime hcntPow_poly).time qIn ≤ K1 * B ^ D :=
    ((hct qIn).trans (Nat.mul_le_mul_left cc (hpow_B (by omega) (by omega)))).trans
      (hK1_mul (by omega))
  have hcs : (NativeCertificate.ofPolyTime hcntPow_poly).space qIn ≤ K1 * B ^ D :=
    ((hcs qIn).trans (Nat.mul_le_mul_left ccs (hpow_B (by omega) (by omega)))).trans
      (hK1_mul (by omega))
  have hit_q : (NativeCertificate.ofPolyTime hinitPow_poly).time qIn ≤ K1 * B ^ D :=
    ((hit qIn).trans (Nat.mul_le_mul_left ci (hpow_B (by omega) (by omega)))).trans
      (hK1_mul (by omega))
  have his_q : (NativeCertificate.ofPolyTime hinitPow_poly).space qIn ≤ K1 * B ^ D :=
    ((his qIn).trans (Nat.mul_le_mul_left cis (hpow_B (by omega) (by omega)))).trans
      (hK1_mul (by omega))
  have hidt_q : (NativeCertificate.ofPolyTime hidIn_poly).time qIn ≤ K1 * B ^ D :=
    ((hidt qIn).trans (Nat.mul_le_mul_left cid (hpow_B (by omega) (by omega)))).trans
      (hK1_mul (by omega))
  have hids_q : (NativeCertificate.ofPolyTime hidIn_poly).space qIn ≤ K1 * B ^ D :=
    ((hids qIn).trans (Nat.mul_le_mul_left cids (hpow_B (by omega) (by omega)))).trans
      (hK1_mul (by omega))
  have hpair_pre_len : (encPair encIn encSt (qIn, (p, ω, invT))).length + 1 ≤ 40 * B := by
    have hsω : ω.size ≤ p.size := Nat.size_le_size hω_lt.le
    have hsi : invT.size ≤ p.size := Nat.size_le_size hinv_lt.le
    have hst_p : (encSt (p, ω, invT)).length ≤ 10 * B := by
      simp only [encSt, length_encPair, henc_len, B]; omega
    rw [length_encPair]
    dsimp only [Prod.fst, Prod.snd]
    omega
  have hpt_q : (NativeCertificate.ofPolyTime hpre_poly).time (qIn, (p, ω, invT)) ≤ K1 * B ^ D :=
    ((hpt _).trans (Nat.mul_le_mul_left cp (hpow_B (by omega) (by omega)))).trans
      (hK1_mul (by omega))
  have hps_q : (NativeCertificate.ofPolyTime hpre_poly).space (qIn, (p, ω, invT)) ≤ K1 * B ^ D :=
    ((hps _).trans (Nat.mul_le_mul_left cps (hpow_B (by omega) (by omega)))).trans
      (hK1_mul (by omega))
  have hpowRun_t : cPowRun.time qIn ≤
      2 * K1 * B ^ D + 10 * B ^ D + (N + 1) * (K1 * B ^ D + 48 * B ^ D) := by
    dsimp only [cPowRun, IndexFold.certificate, NativeCertificate.iterate, NativeCertificate.prod,
      NativeCertificate.const, NativeCertificate.linear]
    have hNt_le : N - t + 1 ≤ N + 1 := by omega
    have hmul : (N - t + 1) *
        (NativeCertificate.maxRoundTime
          (IndexFold.roundCertificate (NativeCertificate.ofPolyTime hbodyPow_poly)) (N - t)
          (0, (p, ω, 1 % p)) +
        NativeCertificate.maxStateLength (encPair encNat encSt) (IndexFold.step bodyPow) (N - t)
          (0, (p, ω, 1 % p)) + ((encNat (N - t)).length + 1) ^ 2) ≤
        (N + 1) * (K1 * B ^ D + 48 * B ^ D) := by
      apply Nat.mul_le_mul hNt_le
      omega
    change (NativeCertificate.ofPolyTime hcntPow_poly).time qIn +
      ((encIn qIn).length + (NativeCertificate.ofPolyTime hinitPow_poly).time qIn) +
      (N - t + 1) *
        (NativeCertificate.maxRoundTime
          (IndexFold.roundCertificate (NativeCertificate.ofPolyTime hbodyPow_poly)) (N - t)
          (0, (p, ω, 1 % p)) +
        NativeCertificate.maxStateLength (encPair encNat encSt) (IndexFold.step bodyPow) (N - t)
          (0, (p, ω, 1 % p)) + ((encNat (N - t)).length + 1) ^ 2) ≤ _
    have h2K1 : 2 * K1 * B ^ D = 2 * (K1 * B ^ D) := by ring
    rw [h2K1]
    omega
  have hpowRun_s : cPowRun.space qIn ≤ 3 * K1 * B ^ D + 54 * B ^ D := by
    dsimp only [cPowRun, IndexFold.certificate, NativeCertificate.iterate, NativeCertificate.prod,
      NativeCertificate.const, NativeCertificate.linear]
    have hNt_sz : (encNat (N - t)).length ≤ B := by
      rw [henc_len]; have := Nat.size_le_size (Nat.sub_le N t); dsimp only [B]; omega
    change (NativeCertificate.ofPolyTime hcntPow_poly).space qIn +
      ((encIn qIn).length + (NativeCertificate.ofPolyTime hinitPow_poly).space qIn) +
      NativeCertificate.maxRoundSpace
        (IndexFold.roundCertificate (NativeCertificate.ofPolyTime hbodyPow_poly)) (N - t)
        (0, (p, ω, 1 % p)) +
      NativeCertificate.maxStateLength (encPair encNat encSt) (IndexFold.step bodyPow) (N - t)
        (0, (p, ω, 1 % p)) + (encNat (N - t)).length ≤ _
    have h3K1 : 3 * K1 * B ^ D = 3 * (K1 * B ^ D) := by ring
    rw [h3K1]
    omega
  have hcPrep_t : cPrep.time qIn ≤ (N + 1) * (5 * K1 * B ^ D + 58 * B ^ D) := by
    have hcPow_eq : cPow.time qIn = cPowRun.time qIn := rfl
    have hcPrep_eq : cPrep.time qIn =
        ((NativeCertificate.ofPolyTime hidIn_poly).time qIn + cPow.time qIn) +
        (NativeCertificate.ofPolyTime hpre_poly).time (qIn, (p, ω, invT)) := rfl
    rw [hcPrep_eq, hcPow_eq]
    have hextra : 4 * K1 * B ^ D + 10 * B ^ D ≤ (N + 1) * (4 * K1 * B ^ D + 10 * B ^ D) :=
      Nat.le_mul_of_pos_left _ (Nat.succ_pos N)
    have hsum_eq : (N + 1) * (K1 * B ^ D + 48 * B ^ D) + (N + 1) * (4 * K1 * B ^ D + 10 * B ^ D) =
        (N + 1) * (5 * K1 * B ^ D + 58 * B ^ D) := by ring
    have h2K1 : 2 * K1 * B ^ D = 2 * (K1 * B ^ D) := by ring
    have h4K1 : 4 * K1 * B ^ D = 4 * (K1 * B ^ D) := by ring
    have h5K1 : 5 * K1 * B ^ D = 5 * (K1 * B ^ D) := by ring
    rw [h2K1] at hpowRun_t
    rw [h4K1] at hextra hsum_eq
    rw [h5K1] at hsum_eq ⊢
    omega
  have hcPrep_s : cPrep.space qIn ≤ 5 * K1 * B ^ D + 54 * B ^ D := by
    have hcPow_eq : cPow.space qIn = cPowRun.space qIn := rfl
    have hcPrep_eq : cPrep.space qIn =
        ((NativeCertificate.ofPolyTime hidIn_poly).space qIn + cPow.space qIn) +
        (NativeCertificate.ofPolyTime hpre_poly).space (qIn, (p, ω, invT)) := rfl
    rw [hcPrep_eq, hcPow_eq]
    have h3K1 : 3 * K1 * B ^ D = 3 * (K1 * B ^ D) := by ring
    have h5K1 : 5 * K1 * B ^ D = 5 * (K1 * B ^ D) := by ring
    rw [h3K1] at hpowRun_s
    rw [h5K1]
    omega
  obtain ⟨hc0_t, hc0_s⟩ := hcert0 p N ω invT T S hp hω_lt hinv_lt heval_lt hT hS
  have hBd0_le : B ^ d0 ≤ B ^ D := Nat.pow_le_pow_right hB1 (by omega)
  have hcert_t : cert.time qIn = cPrep.time qIn + cert0.time (p, N, ω, invT) := rfl
  have hcert_s : cert.space qIn = cPrep.space qIn + cert0.space (p, N, ω, invT) := rfl
  change cert.time qIn ≤ (C0 + 5 * K1 + 200) * (N + 1) * (T + B ^ D) ∧
    cert.space qIn ≤ (C0 + 5 * K1 + 200) * (S + B ^ D)
  rw [hcert_t, hcert_s]
  constructor
  · have h0_le : cert0.time (p, N, ω, invT) ≤ C0 * (N + 1) * (T + B ^ D) := by
      have : T + B ^ d0 ≤ T + B ^ D := by omega
      calc cert0.time (p, N, ω, invT) ≤ C0 * (N + 1) * (T + B ^ d0) := hc0_t
        _ ≤ C0 * (N + 1) * (T + B ^ D) := Nat.mul_le_mul_left _ this
    have hprep_le : cPrep.time qIn ≤ (5 * K1 + 200) * (N + 1) * (T + B ^ D) := by
      have h1 : 5 * K1 * B ^ D + 58 * B ^ D ≤ (5 * K1 + 200) * (T + B ^ D) := by
        rw [Nat.mul_add]
        have hBmul : (5 * K1 + 58) * B ^ D ≤ (5 * K1 + 200) * B ^ D :=
          Nat.mul_le_mul_right _ (by omega)
        have hsum : 5 * K1 * B ^ D + 58 * B ^ D = (5 * K1 + 58) * B ^ D := by ring
        omega
      calc cPrep.time qIn ≤ (N + 1) * (5 * K1 * B ^ D + 58 * B ^ D) := hcPrep_t
        _ ≤ (N + 1) * ((5 * K1 + 200) * (T + B ^ D)) := Nat.mul_le_mul_left _ h1
        _ = (5 * K1 + 200) * (N + 1) * (T + B ^ D) := by ring
    have hadd : (5 * K1 + 200) * (N + 1) * (T + B ^ D) + C0 * (N + 1) * (T + B ^ D) =
        (C0 + 5 * K1 + 200) * (N + 1) * (T + B ^ D) := by ring
    omega
  · have h0_le : cert0.space (p, N, ω, invT) ≤ C0 * (S + B ^ D) := by
      have : S + B ^ d0 ≤ S + B ^ D := by omega
      calc cert0.space (p, N, ω, invT) ≤ C0 * (S + B ^ d0) := hc0_s
        _ ≤ C0 * (S + B ^ D) := Nat.mul_le_mul_left _ this
    have hprep_le : cPrep.space qIn ≤ (5 * K1 + 200) * (S + B ^ D) := by
      rw [Nat.mul_add]
      have hBmul : (5 * K1 + 54) * B ^ D ≤ (5 * K1 + 200) * B ^ D :=
        Nat.mul_le_mul_right _ (by omega)
      have hsum : 5 * K1 * B ^ D + 54 * B ^ D = (5 * K1 + 54) * B ^ D := by ring
      omega
    have hadd : (5 * K1 + 200) * (S + B ^ D) + C0 * (S + B ^ D) =
        (C0 + 5 * K1 + 200) * (S + B ^ D) := by ring
    omega

end StreamingModP

end Papers.arxiv_2409_03681
