module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Lars Rohwedder, Karol Węgrzycki,
   "Space-Efficient Algorithm for Integer Programming with Few Constraints", arXiv:2409.03681,
   https://arxiv.org/abs/2409.03681. Public domain dedication under CC0 1.0
   (https://creativecommons.org/publicdomain/zero/1.0/), provided without warranties (see
   https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications: formalized in
   Lean 4; no endorsement by the original authors is implied. See
   Papers/arxiv_2409_03681/README.md.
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
* `Papers.arxiv_2409_03681.coeffTestZMod_time_and_space`: machine-level time and space bounds
  using `Cslib.GenericRAM.IndexFold`.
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

/-- **Machine-level time and space bounds for Theorem 2 (`lem:test`)**: given any prime modulus
`p ≥ 2`, root `ω < p`, inverse power `invT < p`, and a native certificate `cEval` evaluating
`f(a) ∈ {0, …, p - 1}` in time `T` and space `S` on inputs `a < p`, `coeffTestZMod p N ω invT evalF`
is computed by a multi-tape Turing machine in time `O(N · (T + polylog(p, N)))` and space
`O(S + polylog(p, N))`. In particular, for `N ≤ 2 d`, this runs in `Õ(d T)` time and `Õ(S)` space.
-/
theorem coeffTestZMod_time_and_space {p ω invT : ℕ} (hp : 2 ≤ p)
    {evalF : ℕ → ℕ} (cEval : NativeCertificate evalF encNat encNat)
    (heval_lt : ∀ a < p, evalF a < p)
    {T S : ℕ} (hT : ∀ a < p, cEval.time a ≤ T) (hS : ∀ a < p, cEval.space a ≤ S) :
    ∃ (C d_exp : ℕ) (cert : NativeCertificate (fun N : ℕ ↦ coeffTestZMod p N ω invT evalF)
        encNat encBool),
      ∀ N : ℕ,
        cert.time N ≤ C * (N + 1) * (T + (p.size + N.size + 1) ^ d_exp) ∧
        cert.space N ≤ C * (S + (p.size + N.size + 1) ^ d_exp) := by
  let encSt : CoeffTestState ↪ List Bool := encPair encNat (encPair encNat encNat)
  let body : ℕ × CoeffTestState → CoeffTestState := fun q ↦ coeffTestStep p ω invT evalF q.2
  have hstep_post : ComputableInPolyTime
      (fun q : (ℕ × CoeffTestState) × ℕ ↦
        let st := q.1.2
        ((st.1 + st.2.2 * (q.2 % p)) % p, (st.2.1 * ω) % p, (st.2.2 * invT) % p))
      (encPair (encPair encNat encSt) encNat) encSt := by
    let encQ := encPair (encPair encNat encSt) encNat
    have hp_c : ComputableInPolyTime (fun _ : (ℕ × CoeffTestState) × ℕ ↦ p) encQ encNat := const p
    have hω_c : ComputableInPolyTime (fun _ : (ℕ × CoeffTestState) × ℕ ↦ ω) encQ encNat := const ω
    have hinv_c : ComputableInPolyTime (fun _ : (ℕ × CoeffTestState) × ℕ ↦ invT) encQ encNat :=
      const invT
    have hst : ComputableInPolyTime (fun q : (ℕ × CoeffTestState) × ℕ ↦ q.1.2) encQ encSt :=
      (snd encNat encSt).comp (fst (encPair encNat encSt) encNat)
    have hacc : ComputableInPolyTime (fun q : (ℕ × CoeffTestState) × ℕ ↦ q.1.2.1) encQ encNat :=
      (fst encNat (encPair encNat encNat)).comp hst
    have hst2 : ComputableInPolyTime (fun q : (ℕ × CoeffTestState) × ℕ ↦ q.1.2.2)
        encQ (encPair encNat encNat) :=
      (snd encNat (encPair encNat encNat)).comp hst
    have hw : ComputableInPolyTime (fun q : (ℕ × CoeffTestState) × ℕ ↦ q.1.2.2.1) encQ encNat :=
      (fst encNat encNat).comp hst2
    have hinv : ComputableInPolyTime (fun q : (ℕ × CoeffTestState) × ℕ ↦ q.1.2.2.2) encQ encNat :=
      (snd encNat encNat).comp hst2
    have hq2 : ComputableInPolyTime (fun q : (ℕ × CoeffTestState) × ℕ ↦ q.2) encQ encNat :=
      snd (encPair encNat encSt) encNat
    have hval : ComputableInPolyTime (fun q : (ℕ × CoeffTestState) × ℕ ↦ q.2 % p) encQ encNat :=
      binary_mod' hq2 hp_c
    have hc1 : ComputableInPolyTime
        (fun q : (ℕ × CoeffTestState) × ℕ ↦ (q.1.2.1 + q.1.2.2.2 * (q.2 % p)) % p) encQ encNat :=
      binary_mod' (binary_add.comp (hacc.prod (binary_mul.comp (hinv.prod hval)))) hp_c
    have hc2 : ComputableInPolyTime
        (fun q : (ℕ × CoeffTestState) × ℕ ↦ (q.1.2.2.1 * ω) % p) encQ encNat :=
      binary_mod' (binary_mul.comp (hw.prod hω_c)) hp_c
    have hc3 : ComputableInPolyTime
        (fun q : (ℕ × CoeffTestState) × ℕ ↦ (q.1.2.2.2 * invT) % p) encQ encNat :=
      binary_mod' (binary_mul.comp (hinv.prod hinv_c)) hp_c
    exact hc1.prod (hc2.prod hc3)
  have hproj_w : ComputableInPolyTime (fun q : ℕ × CoeffTestState ↦ q.2.2.1)
      (encPair encNat encSt) encNat :=
    ((fst encNat encNat).comp (snd encNat (encPair encNat encNat))).comp (snd encNat encSt)
  let cEvalAt : NativeCertificate (fun q : ℕ × CoeffTestState ↦ evalF q.2.2.1)
      (encPair encNat encSt) encNat :=
    cEval.comp (NativeCertificate.ofPolyTime hproj_w)
  let cBody : NativeCertificate body (encPair encNat encSt) encSt :=
    (NativeCertificate.ofPolyTime hstep_post).comp
      ((NativeCertificate.ofPolyTime
        (ComputableInPolyTime.id' (encIn := encPair encNat encSt))).prod cEvalAt)
  let cInit : NativeCertificate (fun _ : ℕ ↦ ((0, 1 % p, 1 % p) : CoeffTestState)) encNat encSt :=
    NativeCertificate.const (0, 1 % p, 1 % p)
  let cCount : NativeCertificate (fun N : ℕ ↦ N) encNat encNat :=
    NativeCertificate.ofPolyTime (ComputableInPolyTime.id' (encIn := encNat))
  have hdec0 : ComputableInPolyTime (fun st : CoeffTestState ↦ decide (st.1 = 0)) encSt encBool :=
    (binary_le.comp ((fst encNat (encPair encNat encNat)).prod (const 0))).of_enc_eq fun st ↦
      congrArg encBool (by simp)
  have hproj_poly := NativeCertificate.ofPolyTime_isPolynomial hproj_w
  have hpost_poly := NativeCertificate.ofPolyTime_isPolynomial hstep_post
  have hid_poly := NativeCertificate.ofPolyTime_isPolynomial
    (ComputableInPolyTime.id' (encIn := encPair encNat encSt))
  have hcnt_poly := NativeCertificate.ofPolyTime_isPolynomial
    (ComputableInPolyTime.id' (encIn := encNat))
  have hdec_poly := NativeCertificate.ofPolyTime_isPolynomial hdec0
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
  have hst_lt : ∀ j : ℕ,
      let st := (IndexFold.run body j (0, 1 % p, 1 % p)).2
      st.1 < p ∧ st.2.1 < p ∧ st.2.2 < p := by
    intro j
    rw [IndexFold.run_accumulator]
    cases j with
    | zero =>
      simp only [List.range_zero, List.foldl_nil]
      exact ⟨by omega, Nat.mod_lt _ (by omega), Nat.mod_lt _ (by omega)⟩
    | succ k =>
      simp only [List.range_succ, List.foldl_append, List.foldl_cons, List.foldl_nil, body,
        coeffTestStep]
      exact ⟨Nat.mod_lt _ (by omega), Nat.mod_lt _ (by omega), Nat.mod_lt _ (by omega)⟩
  have henc_len : ∀ n : ℕ, (encNat n).length = n.size := fun n ↦ Nat.size_eq_bits_len n
  have hst_len : ∀ j : ℕ,
      (encSt (IndexFold.run body j (0, 1 % p, 1 % p)).2).length ≤ 10 * p.size + 10 := by
    intro j
    obtain ⟨h1, h2, h3⟩ := hst_lt j
    have hs1 : (IndexFold.run body j (0, 1 % p, 1 % p)).2.1.size ≤ p.size :=
      Nat.size_le_size h1.le
    have hs2 : (IndexFold.run body j (0, 1 % p, 1 % p)).2.2.1.size ≤ p.size :=
      Nat.size_le_size h2.le
    have hs3 : (IndexFold.run body j (0, 1 % p, 1 % p)).2.2.2.size ≤ p.size :=
      Nat.size_le_size h3.le
    simp only [encSt, length_encPair, henc_len]
    omega
  set D := max (max (max d1 d1s) (max d2 d2s))
    (max (max d3 d3s) (max (max d4 d4s) (max d5 d5s))) + 2
  set K0 := 100 ^ D * (c1 + c1s + c2 + c2s + c3 + c3s + c4 + c4s + c5 + c5s + 20)
  let Bfn : ℕ → ℕ := fun N ↦ p.size + N.size + 1
  have hpow_B : ∀ {N a e : ℕ}, a ≤ 100 * Bfn N → e ≤ D → a ^ e ≤ 100 ^ D * (Bfn N) ^ D := by
    intro N a e ha he
    have hB1 : 1 ≤ Bfn N := by dsimp only [Bfn]; omega
    calc a ^ e ≤ (100 * Bfn N) ^ e := Nat.pow_le_pow_left ha e
      _ = 100 ^ e * (Bfn N) ^ e := Nat.mul_pow _ _ _
      _ ≤ 100 ^ D * (Bfn N) ^ D := Nat.mul_le_mul
          (Nat.pow_le_pow_right (by omega) he)
          (Nat.pow_le_pow_right hB1 he)
  have hK0_mul : ∀ {N c : ℕ}, c ≤ c1 + c1s + c2 + c2s + c3 + c3s + c4 + c4s + c5 + c5s + 20 →
      c * (100 ^ D * (Bfn N) ^ D) ≤ K0 * (Bfn N) ^ D := by
    intro N c hc
    calc c * (100 ^ D * (Bfn N) ^ D)
        = (100 ^ D * c) * (Bfn N) ^ D := by ring
      _ ≤ K0 * (Bfn N) ^ D := Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ hc)
  have hq_len : ∀ N j, j ≤ N →
      (encPair encNat encSt (IndexFold.run body j (0, 1 % p, 1 % p))).length + 1 ≤ 30 * Bfn N := by
    intro N j hj
    have hq1 : (IndexFold.run body j (0, 1 % p, 1 % p)).1 = j := IndexFold.run_index body j _
    rw [length_encPair, hq1, henc_len]
    have hjsz : j.size ≤ N.size := Nat.size_le_size hj
    have hsl := hst_len j
    dsimp only [Bfn]
    omega
  have hround_ts : ∀ N j, j ≤ N →
      cBody.time (IndexFold.run body j (0, 1 % p, 1 % p)) ≤ T + K0 * (Bfn N) ^ D ∧
      cBody.space (IndexFold.run body j (0, 1 % p, 1 % p)) ≤ S + K0 * (Bfn N) ^ D := by
    intro N j hj
    set q := IndexFold.run body j (0, 1 % p, 1 % p)
    have hql : (encPair encNat encSt q).length + 1 ≤ 30 * Bfn N := hq_len N j hj
    have hw_lt : q.2.2.1 < p := (hst_lt j).2.1
    have hv_lt : evalF q.2.2.1 < p := heval_lt q.2.2.1 hw_lt
    have hv_len : (encNat (evalF q.2.2.1)).length ≤ p.size := by
      rw [henc_len]; exact Nat.size_le_size hv_lt.le
    have hpair_len : (encPair (encPair encNat encSt) encNat (q, evalF q.2.2.1)).length + 1 ≤
        100 * Bfn N := by
      rw [length_encPair]; dsimp only [Bfn] at hql ⊢; omega
    have ht1 : (NativeCertificate.ofPolyTime hproj_w).time q ≤ c1 * (100 ^ D * (Bfn N) ^ D) :=
      (h1t q).trans (Nat.mul_le_mul_left c1 (hpow_B (by omega) (by omega)))
    have hs1 : (NativeCertificate.ofPolyTime hproj_w).space q ≤ c1s * (100 ^ D * (Bfn N) ^ D) :=
      (h1s q).trans (Nat.mul_le_mul_left c1s (hpow_B (by omega) (by omega)))
    have ht2 : (NativeCertificate.ofPolyTime hstep_post).time (q, evalF q.2.2.1) ≤
        c2 * (100 ^ D * (Bfn N) ^ D) :=
      (h2t (q, evalF q.2.2.1)).trans (Nat.mul_le_mul_left c2 (hpow_B hpair_len (by omega)))
    have hs2 : (NativeCertificate.ofPolyTime hstep_post).space (q, evalF q.2.2.1) ≤
        c2s * (100 ^ D * (Bfn N) ^ D) :=
      (h2s (q, evalF q.2.2.1)).trans (Nat.mul_le_mul_left c2s (hpow_B hpair_len (by omega)))
    have ht3 : (NativeCertificate.ofPolyTime (ComputableInPolyTime.id'
        (encIn := encPair encNat encSt))).time q ≤ c3 * (100 ^ D * (Bfn N) ^ D) :=
      (h3t q).trans (Nat.mul_le_mul_left c3 (hpow_B (by omega) (by omega)))
    have hs3 : (NativeCertificate.ofPolyTime (ComputableInPolyTime.id'
        (encIn := encPair encNat encSt))).space q ≤ c3s * (100 ^ D * (Bfn N) ^ D) :=
      (h3s q).trans (Nat.mul_le_mul_left c3s (hpow_B (by omega) (by omega)))
    have hte := hT q.2.2.1 hw_lt
    have hse := hS q.2.2.1 hw_lt
    have hcbody_t : cBody.time q =
        (NativeCertificate.ofPolyTime (ComputableInPolyTime.id'
          (encIn := encPair encNat encSt))).time q +
        ((NativeCertificate.ofPolyTime hproj_w).time q + cEval.time q.2.2.1) +
        (NativeCertificate.ofPolyTime hstep_post).time (q, evalF q.2.2.1) := by
      simp [cBody, cEvalAt, NativeCertificate.comp, NativeCertificate.prod]
    have hcbody_s : cBody.space q =
        (NativeCertificate.ofPolyTime (ComputableInPolyTime.id'
          (encIn := encPair encNat encSt))).space q +
        ((NativeCertificate.ofPolyTime hproj_w).space q + cEval.space q.2.2.1) +
        (NativeCertificate.ofPolyTime hstep_post).space (q, evalF q.2.2.1) := by
      simp [cBody, cEvalAt, NativeCertificate.comp, NativeCertificate.prod]
    rw [hcbody_t, hcbody_s]
    have hK0_ge : (c1 + c2 + c3) * (100 ^ D * (Bfn N) ^ D) ≤ K0 * (Bfn N) ^ D :=
      hK0_mul (by omega)
    have hK0_ge_s : (c1s + c2s + c3s) * (100 ^ D * (Bfn N) ^ D) ≤ K0 * (Bfn N) ^ D :=
      hK0_mul (by omega)
    constructor
    · have : c3 * (100 ^ D * (Bfn N) ^ D) + c1 * (100 ^ D * (Bfn N) ^ D) +
          c2 * (100 ^ D * (Bfn N) ^ D) = (c1 + c2 + c3) * (100 ^ D * (Bfn N) ^ D) := by ring
      omega
    · have : c3s * (100 ^ D * (Bfn N) ^ D) + c1s * (100 ^ D * (Bfn N) ^ D) +
          c2s * (100 ^ D * (Bfn N) ^ D) = (c1s + c2s + c3s) * (100 ^ D * (Bfn N) ^ D) := by ring
      omega
  let Rfn : ℕ → ℕ := fun N ↦ T + K0 * (Bfn N) ^ D
  let Qfn : ℕ → ℕ := fun N ↦ S + K0 * (Bfn N) ^ D
  let Bacc : ℕ → ℕ := fun _ ↦ 10 * p.size + 10
  have hrun_comp := IndexFold.computableInO cCount cInit cBody Rfn Qfn Bacc
    (fun N j hj ↦ (hround_ts N j hj).1)
    (fun N j hj ↦ (hround_ts N j hj).2)
    (fun _ j _ ↦ hst_len j)
  let cRun : NativeCertificate (fun N : ℕ ↦ IndexFold.run body N (0, 1 % p, 1 % p))
      encNat (encPair encNat encSt) :=
    ⟨_, _, hrun_comp⟩
  let cFold : NativeCertificate
      (fun N : ℕ ↦ (List.range N).foldl (fun st _ ↦ coeffTestStep p ω invT evalF st)
        (0, 1 % p, 1 % p)) encNat encSt :=
    (cRun.post (ComputableInO.snd encNat encSt)).congr
      (fun N ↦ IndexFold.run_accumulator body N (0, 1 % p, 1 % p))
  let cert : NativeCertificate (fun N : ℕ ↦ coeffTestZMod p N ω invT evalF) encNat encBool :=
    (NativeCertificate.ofPolyTime hdec0).comp cFold
  refine ⟨4 * K0 + 200, D, cert, fun N ↦ ?_⟩
  set B := Bfn N
  have hB1 : 1 ≤ B := by dsimp only [B, Bfn]; omega
  have hBD_ge_B2 : B ^ 2 ≤ B ^ D := Nat.pow_le_pow_right hB1 (by omega)
  have hB_le_BD : B ≤ B ^ D := by
    calc B = B ^ 1 := (pow_one B).symm
      _ ≤ B ^ D := Nat.pow_le_pow_right hB1 (by omega)
  have h1_le_BD : 1 ≤ B ^ D := Nat.one_le_pow D B hB1
  have hN_len : (encNat N).length ≤ B := by
    rw [henc_len]; dsimp only [B, Bfn]; omega
  have hN1_len : (encNat N).length + 1 ≤ 2 * B := by omega
  have hN_sq : ((encNat N).length + 1) ^ 2 ≤ 4 * B ^ 2 := by
    calc ((encNat N).length + 1) ^ 2 ≤ (2 * B) ^ 2 := Nat.pow_le_pow_left hN1_len 2
      _ = 4 * B ^ 2 := by ring
  have hBacc_le : Bacc N ≤ 10 * B := by
    dsimp only [Bacc, B, Bfn]; omega
  have ht4 : cCount.time N ≤ K0 * B ^ D :=
    ((h4t N).trans (Nat.mul_le_mul_left c4 (hpow_B (N := N) (by omega) (by omega)))).trans
      (hK0_mul (by omega))
  have hs4 : cCount.space N ≤ K0 * B ^ D :=
    ((h4s N).trans (Nat.mul_le_mul_left c4s (hpow_B (N := N) (by omega) (by omega)))).trans
      (hK0_mul (by omega))
  set res := (List.range N).foldl (fun st _ ↦ coeffTestStep p ω invT evalF st) (0, 1 % p, 1 % p)
  have hres_len : (encSt res).length + 1 ≤ 20 * B := by
    have hacc := IndexFold.run_accumulator body N (0, 1 % p, 1 % p)
    have hsl := hst_len N
    rw [hacc] at hsl
    dsimp only [body] at hsl
    change (encSt res).length ≤ 10 * p.size + 10 at hsl
    dsimp only [B, Bfn]
    omega
  have ht5 : (NativeCertificate.ofPolyTime hdec0).time res ≤ K0 * B ^ D :=
    ((h5t res).trans (Nat.mul_le_mul_left c5 (hpow_B (N := N) (by omega) (by omega)))).trans
      (hK0_mul (by omega))
  have hs5 : (NativeCertificate.ofPolyTime hdec0).space res ≤ K0 * B ^ D :=
    ((h5s res).trans (Nat.mul_le_mul_left c5s (hpow_B (N := N) (by omega) (by omega)))).trans
      (hK0_mul (by omega))
  have hinit_t : cInit.time N = (encNat N).length := rfl
  have hinit_s : cInit.space N = (encNat N).length := rfl
  have hcert_t : cert.time N = cRun.time N + (NativeCertificate.ofPolyTime hdec0).time res := rfl
  have hcert_s : cert.space N = cRun.space N + (NativeCertificate.ofPolyTime hdec0).space res := rfl
  rw [hcert_t, hcert_s]
  have hrun_t_le : cRun.time N ≤
      K0 * B ^ D + 2 * B + (N + 1) * (T + K0 * B ^ D + 36 * B ^ D) := by
    change cCount.time N + ((encNat N).length + cInit.time N) +
        (N + 1) * ((2 * (encNat N).length + 1 + Bacc N +
          ((encNat N).length + 1) ^ 2 + Rfn N) +
          (2 * (encNat N).length + 1 + Bacc N) +
          ((encNat N).length + 1) ^ 2) ≤ _
    rw [hinit_t]
    have hinner : (2 * (encNat N).length + 1 + Bacc N + ((encNat N).length + 1) ^ 2 + Rfn N) +
        (2 * (encNat N).length + 1 + Bacc N) + ((encNat N).length + 1) ^ 2 ≤
        T + K0 * B ^ D + 36 * B ^ D := by
      dsimp only [Rfn]
      change (2 * (encNat N).length + 1 + Bacc N + ((encNat N).length + 1) ^ 2 + (T + K0 * B ^ D)) +
        (2 * (encNat N).length + 1 + Bacc N) + ((encNat N).length + 1) ^ 2 ≤
        T + K0 * B ^ D + 36 * B ^ D
      omega
    have hmul := Nat.mul_le_mul_left (N + 1) hinner
    omega
  have hrun_s_le : cRun.space N ≤ S + 2 * K0 * B ^ D + 50 * B ^ D := by
    change cCount.space N + ((encNat N).length + cInit.space N) +
        (2 * (encNat N).length + 1 + Bacc N + ((encNat N).length + 1) + Qfn N) +
        (2 * (encNat N).length + 1 + Bacc N) + (encNat N).length ≤ _
    rw [hinit_s]
    dsimp only [Qfn]
    change cCount.space N + ((encNat N).length + (encNat N).length) +
        (2 * (encNat N).length + 1 + Bacc N + ((encNat N).length + 1) + (S + K0 * B ^ D)) +
        (2 * (encNat N).length + 1 + Bacc N) + (encNat N).length ≤ S + 2 * K0 * B ^ D + 50 * B ^ D
    have h2K : 2 * K0 * B ^ D = 2 * (K0 * B ^ D) := by ring
    omega
  constructor
  · have hextra : K0 * B ^ D + 2 * B + K0 * B ^ D ≤ (N + 1) * ((2 * K0 + 2) * B ^ D) := by
      have h1 : K0 * B ^ D + 2 * B + K0 * B ^ D ≤ (2 * K0 + 2) * B ^ D := by
        have : 2 * B ≤ 2 * B ^ D := Nat.mul_le_mul_left 2 hB_le_BD
        have : K0 * B ^ D + 2 * B ^ D + K0 * B ^ D = (2 * K0 + 2) * B ^ D := by ring
        omega
      exact h1.trans (Nat.le_mul_of_pos_left _ (Nat.succ_pos N))
    have hstep1 : K0 * B ^ D + 2 * B + (N + 1) * (T + K0 * B ^ D + 36 * B ^ D) + K0 * B ^ D ≤
        (N + 1) * (T + (3 * K0 + 38) * B ^ D) := by
      have heq : (N + 1) * (T + K0 * B ^ D + 36 * B ^ D) + (N + 1) * ((2 * K0 + 2) * B ^ D) =
          (N + 1) * (T + (3 * K0 + 38) * B ^ D) := by ring
      omega
    have hstep2 : (N + 1) * (T + (3 * K0 + 38) * B ^ D) ≤
        (4 * K0 + 200) * (N + 1) * (T + B ^ D) := by
      have hmid : T + (3 * K0 + 38) * B ^ D ≤ (4 * K0 + 200) * (T + B ^ D) := by
        have hTle : T ≤ (4 * K0 + 200) * T := Nat.le_mul_of_pos_left T (by omega)
        have hBle : (3 * K0 + 38) * B ^ D ≤ (4 * K0 + 200) * B ^ D :=
          Nat.mul_le_mul_right _ (by omega)
        rw [Nat.mul_add]
        omega
      calc (N + 1) * (T + (3 * K0 + 38) * B ^ D)
          ≤ (N + 1) * ((4 * K0 + 200) * (T + B ^ D)) := Nat.mul_le_mul_left _ hmid
        _ = (4 * K0 + 200) * (N + 1) * (T + B ^ D) := by ring
    exact le_trans (Nat.add_le_add hrun_t_le ht5) (hstep1.trans hstep2)
  · change cRun.space N + (NativeCertificate.ofPolyTime hdec0).space res ≤
      (4 * K0 + 200) * (S + B ^ D)
    have hSle : S ≤ (4 * K0 + 200) * S := Nat.le_mul_of_pos_left S (by omega)
    have hBle : (3 * K0 + 50) * B ^ D ≤ (4 * K0 + 200) * B ^ D :=
      Nat.mul_le_mul_right _ (by omega)
    have hcomb : S + 2 * K0 * B ^ D + 50 * B ^ D + K0 * B ^ D = S + (3 * K0 + 50) * B ^ D := by
      ring
    rw [Nat.mul_add]
    omega

end StreamingModP

end Papers.arxiv_2409_03681
