module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Huiqin Xie, Li Yang, "Quantum Truncated
   Differential and Boomerang Attack", arXiv:2407.15126, https://arxiv.org/abs/2407.15126.
   Original paper copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Cslib.Foundations.Data.BitString
public import CslibFrontier.Probability.Product
public import Mathlib.Analysis.SpecialFunctions.Exp
public import Papers.arxiv_2407_15126.BernsteinVazirani
public import Papers.arxiv_2407_15126.Defs

import CslibFrontier.Probability.PMF
import CslibFrontier.Probability.PMF.Bind
import CslibFrontier.Probability.PMF.Event
import CslibFrontier.Probability.PMF.EventBind
import CslibFrontier.Probability.PMF.Union
import Mathlib.Algebra.BigOperators.Field
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.Convex.SpecificFunctions.Pow
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Quantum Truncated Differential Attack: Algorithm 2, SNR, Theorem 3, and Complexity

This module formalizes Section 3 of Huiqin Xie and Li Yang,
*Quantum Truncated Differential and Boomerang Attack* (`arXiv:2407.15126`):

* Signal-to-noise ratio `S/N = (L · p) / (α · λ)` (`main.tex:286, 363-366`), average count
  `α = L / 2^d`, and the lower bound `S/N ≥ 2^d σ > 1`.
* Algorithm 2 (`main.tex:310-359`): sampling `q` independent BV outputs on each cipher component
  `Enc^t[j] : 𝔽₂^{n+m} → 𝔽₂`, projecting to plaintext coordinates, solving linear systems
  `Z_j^0, Z_j^1`, and selecting a common input difference `a` and truncated output difference `b`.
* The multi-component union bound (Eq. (3)–(4), `main.tex:386-396`), key-averaging expectation
  identity (`main.tex:397-401`), and Markov good-key proportion lemma (`main.tex:402-415`).
* **Theorem 3** (`main.tex:372-421`): proved unconditionally under standard Lean axioms for **all**
  `n ≥ 1`, `m : ℕ`, `0 < σ < 1`, `τ > 0`, and `q ≥ τ^2 n^3 / (2 (1 - σ)^2)` with the exact
  overwhelming probability bound `> 1 - n exp(-n)` — both simultaneously over all valid outputs
  of Algorithm 2 (`theorem_3_simultaneous`) and on the concrete randomized Algorithm 2 distribution
  (`theorem_3`).
* Complexity formulas for Algorithm 2 (`main.tex:425-439`): universal quantum gate count, qubit
  count `n + m + 1`, and classical linear-system count `2n`.

## Main definitions

* `Papers.arxiv_2407_15126.snr`, `Papers.arxiv_2407_15126.avgCountPerPair`: signal-to-noise
  ratio and average count per plaintext pair.
* `Papers.arxiv_2407_15126.alg2SamplesPMF`, `Papers.arxiv_2407_15126.alg2SolSet`,
  `Papers.arxiv_2407_15126.alg2SolUnion`, `Papers.arxiv_2407_15126.ValidAlg2Output`,
  `Papers.arxiv_2407_15126.alg2PMF`: Algorithm 2 quantum sampling, solution sets, and output
  distribution.
* `Papers.arxiv_2407_15126.alg2GateCount`, `Papers.arxiv_2407_15126.alg2QubitCount`,
  `Papers.arxiv_2407_15126.alg2LinearSystemCount`: complexity parameters of Algorithm 2.

## Main results

* `Papers.arxiv_2407_15126.avgCountPerPair_eq`, `Papers.arxiv_2407_15126.snr_ge_two_pow_mul`:
  SNR calculation `S/N ≥ 2^d σ > 1` (`main.tex:363-366`).
* `Papers.arxiv_2407_15126.multiComponent_diffProb_gt`: multi-component differential bound
  (Eq. (3) → Eq. (4), `main.tex:386-396`).
* `Papers.arxiv_2407_15126.markov_good_keys`: key-proportion Markov bound (`main.tex:402-415`).
* `Papers.arxiv_2407_15126.theorem_3_simultaneous`, `Papers.arxiv_2407_15126.theorem_3`:
  Theorem 3 (`main.tex:372-421`).
* `Papers.arxiv_2407_15126.alg2GateCount_eq`: universal gate count formula (`main.tex:429-431`).
-/

public section

namespace Papers.arxiv_2407_15126

open Cslib Cslib.BitString Cslib.Probability Finset

/-! ### Signal-to-Noise Ratio Analysis (`main.tex:284-289`, `363-366`) -/

/-- The signal-to-noise ratio `S/N = (L · p) / (α · λ)` (`main.tex:286`). -/
noncomputable def snr (L p α lam : ℝ) : ℝ :=
  (L * p) / (α * lam)

/-- The average count `α = (|Ω_b| / 2^n) · L` contributed per plaintext pair for a truncated
output difference `b` and `L` candidate subkeys (`main.tex:363`). -/
noncomputable def avgCountPerPair {n : ℕ} (b : TruncatedDiff n) (L : ℝ) : ℝ :=
  (#(matchingSet b) : ℝ) / (2 ^ n : ℝ) * L

/-- For a truncated difference `b` with `d = predictedCount b` predicted bits,
`α = L / 2^d` (`main.tex:363`). -/
theorem avgCountPerPair_eq {n : ℕ} (b : TruncatedDiff n) (L : ℝ) :
    avgCountPerPair b L = L / (2 : ℝ) ^ predictedCount b := by
  rw [avgCountPerPair, card_matchingSet]
  have hd : predictedCount b ≤ n := predictedCount_le b
  have hpow : (2 : ℝ) ^ (n - predictedCount b) * (2 : ℝ) ^ predictedCount b = (2 : ℝ) ^ n := by
    rw [← pow_add, Nat.sub_add_cancel hd]
  have h2n : (2 : ℝ) ^ n ≠ 0 := by positivity
  have h2d : (2 : ℝ) ^ predictedCount b ≠ 0 := by positivity
  rw [Nat.cast_pow, Nat.cast_ofNat]
  field_simp [h2n, h2d]
  calc (2 : ℝ) ^ (n - predictedCount b) * L * (2 : ℝ) ^ predictedCount b
      = L * ((2 : ℝ) ^ (n - predictedCount b) * (2 : ℝ) ^ predictedCount b) := by ring
    _ = L * (2 : ℝ) ^ n := by rw [hpow]
    _ = (2 : ℝ) ^ n * L := mul_comm _ _

/-- Exact signal-to-noise ratio formula (`main.tex:365`) with `λ = 1` and `L ≠ 0`:
`S/N = 2^d · p` where `d = predictedCount b`. -/
theorem snr_eq_two_pow_mul {n : ℕ} (b : TruncatedDiff n) {L : ℝ} (p : ℝ) (hL : L ≠ 0) :
    snr L p (avgCountPerPair b L) 1 = (2 : ℝ) ^ predictedCount b * p := by
  rw [snr, avgCountPerPair_eq, mul_one]
  have h2d : (2 : ℝ) ^ predictedCount b ≠ 0 := by positivity
  field_simp [hL, h2d]

/-- Signal-to-noise ratio lower bound (`main.tex:365-366`): with `λ = 1`, `L > 0`, and `p ≥ σ`,
`S/N ≥ 2^d σ`. -/
theorem snr_ge_two_pow_mul {n : ℕ} (b : TruncatedDiff n) {L p σ : ℝ} (hL : 0 < L) (hp : σ ≤ p) :
    snr L p (avgCountPerPair b L) 1 ≥ (2 : ℝ) ^ predictedCount b * σ := by
  rw [snr_eq_two_pow_mul b p (ne_of_gt hL)]
  exact mul_le_mul_of_nonneg_left hp (by positivity)

/-- Under the Algorithm 2 Step 14 filter `2^d σ > 1`, `S/N > 1` (`main.tex:365-366`). -/
theorem snr_gt_one {n : ℕ} (b : TruncatedDiff n) {L p σ : ℝ} (hL : 0 < L) (hp : σ ≤ p)
    (hstep14 : 1 < (2 : ℝ) ^ predictedCount b * σ) :
    1 < snr L p (avgCountPerPair b L) 1 :=
  lt_of_lt_of_le hstep14 (snr_ge_two_pow_mul b hL hp)

/-! ### Algorithm 2 Definitions and Projection Probabilities (`main.tex:310-359`) -/

/-- The joint distribution of the `n × q` independent BV samples drawn in Steps 3–7 of Algorithm 2
on the component functions `Enc^t[j] : 𝔽₂^{n+m} → 𝔽₂` (`main.tex:323-327`). -/
noncomputable def alg2SamplesPMF {n m : ℕ} (E : BitString m → BitString n → BitString n) (q : ℕ) :
    PMF (Fin n → Fin q → BitString (n + m)) :=
  Cslib.Probability.PMF.pi fun j : Fin n ↦ alg1SamplesPMF (cipherComponent E j) q

/-- The solution set `Z_j^{i_j} = {a ∈ 𝔽₂^n | ∀ l, a · (u_1, …, u_n) = i_j}` computed in
Step 8 of Algorithm 2 (`main.tex:328`). -/
def alg2SolSet {n m q : ℕ} (ω : Fin n → Fin q → BitString (n + m)) (j : Fin n) (i : Bool) :
    Finset (BitString n) :=
  Finset.univ.filter fun a ↦ ∀ l : Fin q, a ⬝ᵥ fstBits (ω j l) = i

/-- Membership in `alg2SolSet ω j i`. -/
theorem mem_alg2SolSet {n m q : ℕ} {ω : Fin n → Fin q → BitString (n + m)} {j : Fin n}
    {i : Bool} {a : BitString n} :
    a ∈ alg2SolSet ω j i ↔ ∀ l : Fin q, a ⬝ᵥ fstBits (ω j l) = i := by
  simp [alg2SolSet]

/-- The combined solution set `Z_j = Z_j^0 ∪ Z_j^1` in Step 9 of Algorithm 2 (`main.tex:329`). -/
def alg2SolUnion {n m q : ℕ} (ω : Fin n → Fin q → BitString (n + m)) (j : Fin n) :
    Finset (BitString n) :=
  alg2SolSet ω j false ∪ alg2SolSet ω j true

/-- Membership in `alg2SolUnion ω j`. -/
theorem mem_alg2SolUnion {n m q : ℕ} {ω : Fin n → Fin q → BitString (n + m)} {j : Fin n}
    {a : BitString n} :
    a ∈ alg2SolUnion ω j ↔ a ∈ alg2SolSet ω j false ∨ a ∈ alg2SolSet ω j true := by
  simp [alg2SolUnion]

/-- For `q ≥ 1`, `Z_j^0` and `Z_j^1` are disjoint, so each `a ∈ Z_j` has a unique associated bit
`i_j` in Step 16–17 of Algorithm 2. -/
theorem disjoint_alg2SolSet {n m q : ℕ} (hq : 1 ≤ q) (ω : Fin n → Fin q → BitString (n + m))
    (j : Fin n) :
    Disjoint (alg2SolSet ω j false) (alg2SolSet ω j true) := by
  rw [Finset.disjoint_left]
  intro a h0 h1
  have hf := (mem_alg2SolSet.mp h0) ⟨0, hq⟩
  have ht := (mem_alg2SolSet.mp h1) ⟨0, hq⟩
  rw [hf] at ht
  exact Bool.false_ne_true ht

/-- Zero-padding identity (`main.tex:379-380`): `a · (u_1, …, u_n) = (a ‖ 0^m) · u`. -/
theorem dotProduct_fstBits_eq_append_zero {n m : ℕ} (a : BitString n) (u : BitString (n + m)) :
    a ⬝ᵥ fstBits u = Fin.append a (0 : BitString m) ⬝ᵥ u := by
  rw [dotProduct, dotProduct, Fin.sum_univ_add]
  have hleft :
      ∑ i : Fin n, Fin.append a (0 : BitString m) (Fin.castAdd m i) * u (Fin.castAdd m i) =
        ∑ i : Fin n, a i * fstBits u i := by
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    simp [Fin.append_left]
  have hright :
      ∑ i : Fin m, Fin.append a (0 : BitString m) (Fin.natAdd n i) * u (Fin.natAdd n i) = 0 := by
    refine Finset.sum_eq_zero fun i _ ↦ ?_
    simp [Fin.append_right]
  rw [hleft, hright, add_zero]

/-- For a fixed component `j`, input difference `a`, and bit `i`, the probability that
`a ∈ Z_j^i` in Algorithm 2 equals `boolDiffProb (cipherComponent E j) (Fin.append a 0) i ^ q`. -/
theorem alg2_mem_solSet_prob {n m q : ℕ} (E : BitString m → BitString n → BitString n)
    (j : Fin n) (a : BitString n) (i : Bool) :
    ((alg2SamplesPMF E q).toOuterMeasure {ω | a ∈ alg2SolSet ω j i}).toReal =
      boolDiffProb (cipherComponent E j) (Fin.append a 0) i ^ q := by
  rw [Cslib.Probability.PMF.toOuterMeasure_apply_toReal]
  trans (∑ ω : Fin n → Fin q → BitString (n + m),
      (alg2SamplesPMF E q ω).toReal *
        (if Fin.append a (0 : BitString m) ∈ alg1SolSet (ω j) i then (1 : ℝ) else 0))
  · refine Finset.sum_congr rfl fun ω _ ↦ ?_
    have hiff : a ∈ alg2SolSet ω j i ↔ Fin.append a (0 : BitString m) ∈ alg1SolSet (ω j) i := by
      simp only [mem_alg2SolSet, mem_alg1SolSet, dotProduct_fstBits_eq_append_zero]
    by_cases h : a ∈ alg2SolSet ω j i
    · have h' : Fin.append a (0 : BitString m) ∈ alg1SolSet (ω j) i := hiff.mp h
      simp [h, h']
    · have h' : Fin.append a (0 : BitString m) ∉ alg1SolSet (ω j) i := fun hh ↦ h (hiff.mpr hh)
      simp [h, h']
  · rw [alg2SamplesPMF, Cslib.Probability.PMF.sum_pi_mul_eval
      (p := fun j ↦ alg1SamplesPMF (cipherComponent E j) q) j
      (fun W ↦ if Fin.append a (0 : BitString m) ∈ alg1SolSet W i then (1 : ℝ) else 0)]
    have h2 :
        (∑ W : Fin q → BitString (n + m),
          (alg1SamplesPMF (cipherComponent E j) q W).toReal *
            (if Fin.append a (0 : BitString m) ∈ alg1SolSet W i then (1 : ℝ) else 0)) =
        ((alg1SamplesPMF (cipherComponent E j) q).toOuterMeasure
          {W | Fin.append a (0 : BitString m) ∈ alg1SolSet W i}).toReal := by
      rw [Cslib.Probability.PMF.toOuterMeasure_apply_toReal]
      refine Finset.sum_congr rfl fun W _ ↦ ?_
      by_cases h : Fin.append a (0 : BitString m) ∈ alg1SolSet W i <;> simp [h]
    rw [h2, alg1_mem_solSet_prob]

/-- Predicate characterizing any truncated differential `(a, b)` that Steps 13–20 of Algorithm 2
(`main.tex:333-358`) can legitimately output given the quantum sample `ω` and threshold `σ`. -/
def ValidAlg2Output {n m q : ℕ} (ω : Fin n → Fin q → BitString (n + m)) (σ : ℝ)
    (a : BitString n) (b : TruncatedDiff n) : Prop :=
  ∃ J : Finset (Fin n),
    J.Nonempty ∧
    1 < (2 : ℝ) ^ #J * σ ∧
    (∃ a₀ : BitString n, a₀ ≠ 0 ∧ ∀ j ∈ J, a₀ ∈ alg2SolUnion ω j) ∧
    ∀ j : Fin n,
      if j ∈ J then ∃ i : Bool, a ∈ alg2SolSet ω j i ∧ b j = some i
      else b j = none

/-- Characterization of `ValidAlg2Output`. -/
theorem validAlg2Output_iff {n m q : ℕ} {ω : Fin n → Fin q → BitString (n + m)} {σ : ℝ}
    {a : BitString n} {b : TruncatedDiff n} :
    ValidAlg2Output ω σ a b ↔
      ∃ J : Finset (Fin n),
        J.Nonempty ∧
        1 < (2 : ℝ) ^ #J * σ ∧
        (∃ a₀ : BitString n, a₀ ≠ 0 ∧ ∀ j ∈ J, a₀ ∈ alg2SolUnion ω j) ∧
        ∀ j : Fin n,
          if j ∈ J then ∃ i : Bool, a ∈ alg2SolSet ω j i ∧ b j = some i
          else b j = none := by
  rfl

/-- The randomized classical postprocessing of Steps 13–20 of Algorithm 2 (`main.tex:333-358`):
find the smallest `d ∈ {1, …, n}` with `2^d σ > 1` admitting `d` distinct indices `J` whose
intersection `⋂_{j ∈ J} Z_j` contains a nonzero vector, choose `a` uniformly at random from
`⋂_{j ∈ J} Z_j`, construct `b`, and output `some (a, b)` (or `none` for `"No"`). -/
noncomputable def alg2Postprocess {n m q : ℕ} (ω : Fin n → Fin q → BitString (n + m)) (σ : ℝ) :
    PMF (Option (BitString n × TruncatedDiff n)) := by
  classical
  let validD : Finset ℕ := (Finset.Icc 1 n).filter fun d ↦
    1 < (2 : ℝ) ^ d * σ ∧
      ∃ J : Finset (Fin n), #J = d ∧ ∃ a₀ : BitString n, a₀ ≠ 0 ∧ ∀ j ∈ J, a₀ ∈ alg2SolUnion ω j
  exact if hD : validD.Nonempty then
    let d := validD.min' hD
    have hd : d ∈ validD := Finset.min'_mem validD hD
    have hJex : ∃ J : Finset (Fin n),
        #J = d ∧ ∃ a₀ : BitString n, a₀ ≠ 0 ∧ ∀ j ∈ J, a₀ ∈ alg2SolUnion ω j :=
      (Finset.mem_filter.mp hd).2.2
    let J := hJex.choose
    let interSet : Finset (BitString n) :=
      Finset.univ.filter fun a ↦ ∀ j ∈ J, a ∈ alg2SolUnion ω j
    have hinter : interSet.Nonempty := by
      obtain ⟨a₀, _, ha₀⟩ := hJex.choose_spec.2
      exact ⟨a₀, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ha₀⟩⟩
    (PMF.uniformOfFinset interSet hinter).map fun a ↦
      some (a, fun j ↦
        if j ∈ J then some (decide (a ∈ alg2SolSet ω j true)) else none)
  else
    PMF.pure none

/-- Every `some (a, b)` in the support of `alg2Postprocess ω σ` satisfies
`ValidAlg2Output ω σ a b`. -/
theorem alg2Postprocess_support_valid {n m q : ℕ} (ω : Fin n → Fin q → BitString (n + m))
    (σ : ℝ) {a : BitString n} {b : TruncatedDiff n}
    (hmem : some (a, b) ∈ (alg2Postprocess ω σ).support) :
    ValidAlg2Output ω σ a b := by
  classical
  unfold alg2Postprocess at hmem
  dsimp only at hmem
  split_ifs at hmem with hD
  · rw [PMF.mem_support_map_iff] at hmem
    obtain ⟨a', ha'mem, ha'eq⟩ := hmem
    rw [PMF.mem_support_uniformOfFinset_iff] at ha'mem
    simp only [Option.some.injEq, Prod.mk.injEq] at ha'eq
    obtain ⟨rfl, rfl⟩ := ha'eq
    have hd := Finset.mem_filter.mp (Finset.min'_mem _ hD)
    have hJspec := hd.2.2.choose_spec
    refine ⟨hd.2.2.choose, ?_, ?_, hJspec.2, ?_⟩
    · rw [← Finset.card_pos, hJspec.1]
      exact (Finset.mem_Icc.mp hd.1).1
    · rw [hJspec.1]
      exact hd.2.1
    · intro j
      by_cases hj : j ∈ hd.2.2.choose
      · rw [ite_eq_left hj]
        have haU : a' ∈ alg2SolUnion ω j := (Finset.mem_filter.mp ha'mem).2 j hj
        by_cases ht : a' ∈ alg2SolSet ω j true
        · exact ⟨true, ht, by simp [hj, ht]⟩
        · have hf : a' ∈ alg2SolSet ω j false := (mem_alg2SolUnion.mp haU).resolve_right ht
          exact ⟨false, hf, by simp [hj, ht]⟩
      · rw [ite_eq_right hj]
        simp [hj]
  · rw [PMF.mem_support_pure_iff] at hmem
    exact absurd hmem (Option.some_ne_none (a, b))

/-- The complete output distribution of Algorithm 2 (`main.tex:310-359`): sample `n × q` BV
measurements and run the classical postprocessing to output either `some (a, b)` or `none`
(`"No"`). -/
noncomputable def alg2PMF {n m : ℕ} (E : BitString m → BitString n → BitString n) (σ : ℝ)
    (q : ℕ) : PMF (Option (BitString n × TruncatedDiff n)) :=
  (alg2SamplesPMF E q).bind fun ω ↦ alg2Postprocess ω σ

/-! ### Multi-Component Differential Bound and Key-Averaging Markov Lemma (`main.tex:386-415`) -/

/-- Multi-component union bound (Eq. (3) → Eq. (4), `main.tex:386-396`): if each predicted
component `j ∈ J` of `Enc^t` has joint `(x, k)` differential probability `> 1 - ε` at
`(a ‖ 0^m, b_j)`, then the joint `(x, k)` truncated differential probability of `(a, b)` is
strictly greater than `1 - |J| · ε`. -/
theorem multiComponent_diffProb_gt {n m : ℕ} (E : BitString m → BitString n → BitString n)
    (a : BitString n) (b : TruncatedDiff n) {J : Finset (Fin n)} (hJne : J.Nonempty) {ε : ℝ}
    (hnone : ∀ j : Fin n, j ∉ J → b j = none)
    (hcomp : ∀ j ∈ J, ∃ i : Bool, b j = some i ∧
      boolDiffProb (cipherComponent E j) (Fin.append a 0) i > 1 - ε) :
    (#(Finset.univ.filter fun p : BitString n × BitString m ↦
        b.Agrees (E p.2 (p.1 + a) + E p.2 p.1)) : ℝ) / (2 ^ (n + m) : ℝ) >
      1 - (#J : ℝ) * ε := by
  have h2pos : (0 : ℝ) < (2 ^ (n + m) : ℝ) := by positivity
  let goodZ : Finset (BitString (n + m)) :=
    Finset.univ.filter fun z ↦ b.Agrees (E (sndBits z) (fstBits z + a) + E (sndBits z) (fstBits z))
  have hcard_eq :
      #(Finset.univ.filter fun p : BitString n × BitString m ↦
          b.Agrees (E p.2 (p.1 + a) + E p.2 p.1)) = #goodZ := by
    refine Finset.card_bij (fun p _ ↦ Fin.append p.1 p.2) ?_ ?_ ?_
    · intro p hp
      simp only [goodZ, Finset.mem_filter, Finset.mem_univ, true_and, fstBits_append,
        sndBits_append] at hp ⊢
      exact hp
    · intro p₁ _ p₂ _ heq
      have h1 := congrArg fstBits heq
      have h2 := congrArg sndBits heq
      simp only [fstBits_append, sndBits_append] at h1 h2
      exact Prod.ext h1 h2
    · intro z hz
      refine ⟨(fstBits z, sndBits z), ?_, append_fstBits_sndBits z⟩
      simp only [goodZ, Finset.mem_filter, Finset.mem_univ, true_and] at hz ⊢
      exact hz
  rw [hcard_eq]
  let badComp (j : Fin n) : Finset (BitString (n + m)) :=
    Finset.univ.filter fun z ↦
      ¬(∀ i : Bool, b j = some i →
        (cipherComponent E j (z + Fin.append a 0) ^^ cipherComponent E j z) = i)
  have hsub : (Finset.univ \ goodZ) ⊆ J.biUnion badComp := by
    intro z hz
    have hnot : ¬ b.Agrees (E (sndBits z) (fstBits z + a) + E (sndBits z) (fstBits z)) := by
      have h1 := (Finset.mem_sdiff.mp hz).2
      simpa only [goodZ, Finset.mem_filter, Finset.mem_univ, true_and] using h1
    simp only [PartialAssignment.Agrees, not_forall] at hnot
    obtain ⟨j, i, hbj, hne⟩ := hnot
    have hj : j ∈ J := by
      by_contra hnot
      rw [hnone j hnot] at hbj
      simp at hbj
    refine Finset.mem_biUnion.mpr ⟨j, hj, ?_⟩
    simp only [badComp, Finset.mem_filter, Finset.mem_univ, true_and, not_forall]
    refine ⟨i, hbj, ?_⟩
    have hfst : fstBits (z + Fin.append a (0 : BitString m)) = fstBits z + a := by
      funext k
      simp only [fstBits_apply, Pi.add_apply, Fin.append_left]
    have hsnd : sndBits (z + Fin.append a (0 : BitString m)) = sndBits z := by
      funext k
      simp only [sndBits_apply, Pi.add_apply, Fin.append_right, Pi.zero_apply, add_zero]
    rw [cipherComponent_apply, cipherComponent_apply, hfst, hsnd]
    exact hne
  have hbad_le : (#(Finset.univ \ goodZ) : ℝ) ≤ ∑ j ∈ J, (#(badComp j) : ℝ) := by
    have h1 : #(Finset.univ \ goodZ) ≤ #(J.biUnion badComp) := Finset.card_le_card hsub
    have h2 : #(J.biUnion badComp) ≤ ∑ j ∈ J, #(badComp j) := Finset.card_biUnion_le
    exact_mod_cast h1.trans h2
  have hcomp_lt : ∀ j ∈ J, (#(badComp j) : ℝ) < ε * (2 ^ (n + m) : ℝ) := by
    intro j hj
    obtain ⟨i, hbj, hprob⟩ := hcomp j hj
    have heq_bad :
        #(badComp j) =
          #(Finset.univ.filter fun z : BitString (n + m) ↦
            (cipherComponent E j (z + Fin.append a 0) ^^ cipherComponent E j z) = !i) := by
      congr 1
      ext z
      simp only [badComp, Finset.mem_filter, Finset.mem_univ, true_and, hbj, Option.some.injEq,
        forall_eq']
      cases cipherComponent E j (z + Fin.append a 0) ^^ cipherComponent E j z <;> cases i <;> simp
    have hprob_not :
        (#(badComp j) : ℝ) / (2 ^ (n + m) : ℝ) =
          1 - boolDiffProb (cipherComponent E j) (Fin.append a 0) i := by
      rw [heq_bad, ← boolDiffProb_not, boolDiffProb_eq_div]
    have hdiv_lt : (#(badComp j) : ℝ) / (2 ^ (n + m) : ℝ) < ε := by linarith
    exact (div_lt_iff₀ h2pos).mp hdiv_lt
  have hsum_lt : ∑ j ∈ J, (#(badComp j) : ℝ) < (#J : ℝ) * (ε * (2 ^ (n + m) : ℝ)) := by
    calc ∑ j ∈ J, (#(badComp j) : ℝ)
        < ∑ _j ∈ J, (ε * (2 ^ (n + m) : ℝ)) := Finset.sum_lt_sum_of_nonempty hJne hcomp_lt
      _ = (#J : ℝ) * (ε * (2 ^ (n + m) : ℝ)) := by simp
  have hcomp_card : (#goodZ : ℝ) + (#(Finset.univ \ goodZ) : ℝ) = (2 ^ (n + m) : ℝ) := by
    have hnat : #goodZ + #(Finset.univ \ goodZ) = Fintype.card (BitString (n + m)) := by
      rw [add_comm, Finset.card_sdiff_add_card_eq_card (Finset.subset_univ goodZ),
        Finset.card_univ]
    rw [BitString.card] at hnat
    exact_mod_cast hnat
  have hgood_gt : (#goodZ : ℝ) > (1 - (#J : ℝ) * ε) * (2 ^ (n + m) : ℝ) := by nlinarith
  exact (lt_div_iff₀ h2pos).mpr hgood_gt

/-- Key-averaging identity (`main.tex:397-401`): the uniform average over keys `k ∈ 𝔽₂^m` of
`Z(k) = exactTruncDiffProb (E k) a b` equals the joint `(x, k)` truncated differential
probability. -/
theorem expect_key_exactTruncDiffProb_eq {n m : ℕ} (E : BitString m → BitString n → BitString n)
    (a : BitString n) (b : TruncatedDiff n) :
    (∑ k : BitString m, exactTruncDiffProb (E k) a b) / (2 ^ m : ℝ) =
      (#(Finset.univ.filter fun p : BitString n × BitString m ↦
          b.Agrees (E p.2 (p.1 + a) + E p.2 p.1)) : ℝ) / (2 ^ (n + m) : ℝ) := by
  have hcard :
      ∑ k : BitString m,
        #(Finset.univ.filter fun x : BitString n ↦ b.Agrees (E k (x + a) + E k x)) =
      #(Finset.univ.filter fun p : BitString n × BitString m ↦
          b.Agrees (E p.2 (p.1 + a) + E p.2 p.1)) := by
    rw [← Finset.card_sigma]
    refine Finset.card_bij (fun s _ ↦ (s.2, s.1)) ?_ ?_ ?_
    · intro s hs
      simp only [Finset.mem_sigma, Finset.mem_univ, true_and, Finset.mem_filter] at hs ⊢
      exact hs
    · intro s₁ _ s₂ _ heq
      cases s₁; cases s₂
      simp only [Prod.mk.injEq] at heq
      cases heq.1; cases heq.2; rfl
    · intro p hp
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hp
      exact ⟨⟨p.2, p.1⟩, by simp [hp], rfl⟩
  have hsum :
      (∑ k : BitString m, exactTruncDiffProb (E k) a b) =
        (#(Finset.univ.filter fun p : BitString n × BitString m ↦
            b.Agrees (E p.2 (p.1 + a) + E p.2 p.1)) : ℝ) / (2 ^ n : ℝ) := by
    simp only [exactTruncDiffProb_eq_div]
    rw [← Finset.sum_div, ← Nat.cast_sum, hcard]
  rw [hsum, div_div, ← pow_add]

/-- Markov key-proportion lemma (`main.tex:402-415`): if `𝔼_k[Z(k)] > 1 - δ` (`τ > 0`), then
strictly more than a `1 - 1/τ` fraction of keys `k ∈ 𝔽₂^m` satisfy `Z(k) > 1 - τ δ`. -/
theorem markov_good_keys {n m : ℕ} (E : BitString m → BitString n → BitString n)
    (a : BitString n) (b : TruncatedDiff n) {δ τ : ℝ} (hτ : 0 < τ)
    (hexp : (∑ k : BitString m, exactTruncDiffProb (E k) a b) / (2 ^ m : ℝ) > 1 - δ) :
    let S : Finset (BitString m) :=
      Finset.univ.filter fun k ↦ exactTruncDiffProb (E k) a b > 1 - τ * δ
    (#S : ℝ) / (2 ^ m : ℝ) > 1 - 1 / τ := by
  intro S
  have h2m : (0 : ℝ) < (2 ^ m : ℝ) := by positivity
  by_contra hle
  push Not at hle
  have hcard_compl : (#(Finset.univ \ S) : ℝ) / (2 ^ m : ℝ) ≥ 1 / τ := by
    have hsum_card : (#S : ℝ) + (#(Finset.univ \ S) : ℝ) = (2 ^ m : ℝ) := by
      have hnat : #S + #(Finset.univ \ S) = Fintype.card (BitString m) := by
        rw [add_comm, Finset.card_sdiff_add_card_eq_card (Finset.subset_univ S), Finset.card_univ]
      rw [BitString.card] at hnat
      exact_mod_cast hnat
    have hdiv : (#S : ℝ) / (2 ^ m : ℝ) + (#(Finset.univ \ S) : ℝ) / (2 ^ m : ℝ) = 1 := by
      rw [← add_div, hsum_card, div_self (ne_of_gt h2m)]
    linarith
  have hnonneg : ∀ k : BitString m, 0 ≤ 1 - exactTruncDiffProb (E k) a b := fun k ↦ by
    linarith [exactTruncDiffProb_le_one (E k) a b]
  have hbad_ge : ∀ k ∈ Finset.univ \ S, τ * δ ≤ 1 - exactTruncDiffProb (E k) a b := by
    intro k hk
    simp only [S, Finset.mem_sdiff, Finset.mem_univ, true_and, Finset.mem_filter, not_lt] at hk
    linarith
  have hsum_compl :
      (#(Finset.univ \ S) : ℝ) * (τ * δ) ≤
        ∑ k ∈ Finset.univ \ S, (1 - exactTruncDiffProb (E k) a b) := by
    calc (#(Finset.univ \ S) : ℝ) * (τ * δ)
        = ∑ _k ∈ Finset.univ \ S, (τ * δ) := by simp
      _ ≤ ∑ k ∈ Finset.univ \ S, (1 - exactTruncDiffProb (E k) a b) :=
          Finset.sum_le_sum hbad_ge
  have hsum_univ :
      ∑ k ∈ Finset.univ \ S, (1 - exactTruncDiffProb (E k) a b) ≤
        ∑ k : BitString m, (1 - exactTruncDiffProb (E k) a b) :=
    Finset.sum_le_univ_sum_of_nonneg hnonneg
  have hsum_eq :
      (∑ k : BitString m, (1 - exactTruncDiffProb (E k) a b)) / (2 ^ m : ℝ) =
        1 - (∑ k : BitString m, exactTruncDiffProb (E k) a b) / (2 ^ m : ℝ) := by
    rw [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, BitString.card, nsmul_eq_mul,
      mul_one, Nat.cast_pow, Nat.cast_ofNat, sub_div, div_self (ne_of_gt h2m)]
  have hδ_nonneg : 0 ≤ δ := by
    have havg_le : (∑ k : BitString m, exactTruncDiffProb (E k) a b) / (2 ^ m : ℝ) ≤ 1 := by
      rw [div_le_one h2m]
      calc ∑ k : BitString m, exactTruncDiffProb (E k) a b
          ≤ ∑ _k : BitString m, (1 : ℝ) :=
            Finset.sum_le_sum fun k _ ↦ exactTruncDiffProb_le_one (E k) a b
        _ = (2 ^ m : ℝ) := by simp
    linarith
  have hdiv_ge :
      (1 / τ) * (τ * δ) ≤
        (∑ k : BitString m, (1 - exactTruncDiffProb (E k) a b)) / (2 ^ m : ℝ) := by
    calc (1 / τ) * (τ * δ)
        ≤ ((#(Finset.univ \ S) : ℝ) / (2 ^ m : ℝ)) * (τ * δ) :=
          mul_le_mul_of_nonneg_right hcard_compl (mul_nonneg hτ.le hδ_nonneg)
      _ = ((#(Finset.univ \ S) : ℝ) * (τ * δ)) / (2 ^ m : ℝ) := by ring
      _ ≤ (∑ k : BitString m, (1 - exactTruncDiffProb (E k) a b)) / (2 ^ m : ℝ) :=
          div_le_div_of_nonneg_right (hsum_compl.trans hsum_univ) h2m.le
  have hcancel : (1 / τ) * (τ * δ) = δ := by
    field_simp [ne_of_gt hτ]
  rw [hcancel, hsum_eq] at hdiv_ge
  linarith

/-! ### Analytical Tail Bounds for Theorem 3 (`main.tex:416`) -/

private theorem one_sub_le_exp_neg_sub_half_sq {t : ℝ} (ht0 : 0 ≤ t) (ht1 : t ≤ 1) :
    1 - t ≤ Real.exp (-t - t ^ 2 / 2) := by
  let h : ℝ → ℝ := fun s ↦ (1 - s) * Real.exp (s + s ^ 2 / 2)
  have hderiv (s : ℝ) : HasDerivAt h (-s ^ 2 * Real.exp (s + s ^ 2 / 2)) s := by
    have h1 : HasDerivAt (fun x : ℝ ↦ 1 - x) (-1) s := (hasDerivAt_id s).const_sub 1
    have h2 : HasDerivAt (fun x : ℝ ↦ x + x ^ 2 / 2) (1 + s) s := by
      have hp : HasDerivAt (fun x : ℝ ↦ x ^ 2 / 2) s s := by
        convert (hasDerivAt_pow 2 s).div_const 2 using 1
        ring
      exact (hasDerivAt_id s).add hp
    have h3 : HasDerivAt (fun x : ℝ ↦ Real.exp (x + x ^ 2 / 2))
        (Real.exp (s + s ^ 2 / 2) * (1 + s)) s := h2.exp
    convert h1.mul h3 using 1
    ring
  have hanti : AntitoneOn h (Set.Icc 0 1) := by
    refine antitoneOn_of_deriv_nonpos (convex_Icc 0 1) (by fun_prop)
      (fun s _ ↦ (hderiv s).differentiableAt.differentiableWithinAt) fun s _ ↦ ?_
    rw [(hderiv s).deriv]
    have hexp : 0 < Real.exp (s + s ^ 2 / 2) := Real.exp_pos _
    nlinarith [sq_nonneg s]
  have hle : h t ≤ h 0 := hanti ⟨le_refl 0, by norm_num⟩ ⟨ht0, ht1⟩ ht0
  have hh0 : h 0 = 1 := by simp [h]
  rw [hh0] at hle
  have hexp_pos : 0 < Real.exp (t + t ^ 2 / 2) := Real.exp_pos _
  have hneg : Real.exp (-t - t ^ 2 / 2) = 1 / Real.exp (t + t ^ 2 / 2) := by
    rw [one_div, ← Real.exp_neg]
    ring_nf
  rw [hneg, le_div_iff₀ hexp_pos]
  exact hle

private theorem pow_add_one_sub_pow_le {p ε : ℝ} {q : ℕ} (hε0 : 0 ≤ ε) (hεp : ε ≤ p)
    (hpε : p ≤ 1 - ε) :
    p ^ q + (1 - p) ^ q ≤ (1 - ε) ^ q + ε ^ q := by
  by_cases hhalf : ε = 1 - ε
  · have hp : p = ε := le_antisymm (hpε.trans_eq hhalf.symm) hεp
    rw [hp, ← hhalf]
  · have hlt : ε < 1 - ε := lt_of_le_of_ne (hεp.trans hpε) hhalf
    have hdiff : 0 < 1 - 2 * ε := by linarith
    let t : ℝ := (p - ε) / (1 - 2 * ε)
    have ht0 : 0 ≤ t := div_nonneg (by linarith) hdiff.le
    have ht1 : 0 ≤ 1 - t := by
      have : t ≤ 1 := (div_le_one hdiff).mpr (by linarith)
      linarith
    have hsum : (1 - t) + t = 1 := by ring
    have hne : 1 - 2 * ε ≠ 0 := ne_of_gt hdiff
    have ht_mul : t * (1 - 2 * ε) = p - ε := div_mul_cancel₀ (p - ε) hne
    have hp_eq : (1 - t) * ε + t * (1 - ε) = p := by
      apply mul_right_cancel₀ hne
      calc ((1 - t) * ε + t * (1 - ε)) * (1 - 2 * ε)
          = ε * (1 - 2 * ε) + t * (1 - 2 * ε) * (1 - 2 * ε) := by ring
        _ = ε * (1 - 2 * ε) + (p - ε) * (1 - 2 * ε) := by rw [ht_mul]
        _ = p * (1 - 2 * ε) := by ring
    have h1p_eq : (1 - t) * (1 - ε) + t * ε = 1 - p := by
      linarith
    have h1ε0 : 0 ≤ 1 - ε := by linarith
    have hconv : ConvexOn ℝ (Set.Ici (0 : ℝ)) (fun x : ℝ ↦ x ^ q) := convexOn_pow q
    have h1 : p ^ q ≤ (1 - t) * ε ^ q + t * (1 - ε) ^ q := by
      have := hconv.2 (x := ε) (y := 1 - ε) (Set.mem_Ici.mpr hε0) (Set.mem_Ici.mpr h1ε0)
        ht1 ht0 hsum
      simpa only [smul_eq_mul, hp_eq] using this
    have h2 : (1 - p) ^ q ≤ (1 - t) * (1 - ε) ^ q + t * ε ^ q := by
      have := hconv.2 (x := 1 - ε) (y := ε) (Set.mem_Ici.mpr h1ε0) (Set.mem_Ici.mpr hε0)
        ht1 ht0 hsum
      simpa only [smul_eq_mul, h1p_eq] using this
    linarith

private theorem exp_poly_lower_4 {x : ℝ} (hx : 0 ≤ x) :
    1 + x + x ^ 2 / 2 + x ^ 3 / 6 ≤ Real.exp x := by
  have h := Real.sum_le_exp_of_nonneg hx 4
  simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, zero_add,
    Nat.factorial, pow_zero, pow_one, div_one, Nat.cast_one] at h
  linarith

private theorem exp_poly_lower_5 {x : ℝ} (hx : 0 ≤ x) :
    1 + x + x ^ 2 / 2 + x ^ 3 / 6 + x ^ 4 / 24 ≤ Real.exp x := by
  have h := Real.sum_le_exp_of_nonneg hx 5
  simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, zero_add,
    Nat.factorial, pow_zero, pow_one, div_one, Nat.cast_one] at h
  linarith

private theorem two_pow_succ_le_exp_quad {n : ℕ} (hn : 4 ≤ n) :
    (2 : ℝ) ^ (n + 1) ≤ Real.exp ((n : ℝ) ^ 2 / 2 - (n : ℝ)) := by
  induction n, hn using Nat.le_induction with
  | base =>
    have he : (5 / 2 : ℝ) < Real.exp 1 := lt_trans (by norm_num) Real.exp_one_gt_d9
    have he4 : (5 / 2 : ℝ) ^ 4 < Real.exp 1 ^ 4 :=
      pow_lt_pow_left₀ he (by norm_num) (by norm_num)
    have hexp4 : Real.exp 1 ^ 4 = Real.exp ((4 : ℝ) ^ 2 / 2 - (4 : ℝ)) := by
      rw [← Real.exp_nat_mul]
      norm_num
    push_cast
    rw [← hexp4]
    norm_num at he4 ⊢
    linarith
  | succ k hk ih =>
    have he1 : (2 : ℝ) ≤ Real.exp 1 := by
      have := Real.add_one_le_exp (1 : ℝ)
      linarith
    have hstep : (k : ℝ) ^ 2 / 2 - (k : ℝ) + 1 ≤
        ((k + 1 : ℕ) : ℝ) ^ 2 / 2 - ((k + 1 : ℕ) : ℝ) := by
      have hk' : (4 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk
      push_cast
      nlinarith
    calc (2 : ℝ) ^ (k + 1 + 1)
        = 2 * (2 : ℝ) ^ (k + 1) := by ring
      _ ≤ Real.exp 1 * Real.exp ((k : ℝ) ^ 2 / 2 - (k : ℝ)) :=
          mul_le_mul he1 ih (by positivity) (by positivity)
      _ = Real.exp ((k : ℝ) ^ 2 / 2 - (k : ℝ) + 1) := by
          rw [← Real.exp_add]; ring_nf
      _ ≤ Real.exp (((k + 1 : ℕ) : ℝ) ^ 2 / 2 - ((k + 1 : ℕ) : ℝ)) :=
          Real.exp_le_exp.mpr hstep

private theorem alg2_union_tail_one {q : ℕ} {ε : ℝ} (hε0 : 0 < ε) (hε_half : ε < 1 / 2)
    (hq_eps : (1 : ℝ) / (2 * ε ^ 2) ≤ (q : ℝ)) (hqe2 : (1 : ℝ) ≤ 2 * (q : ℝ) * ε ^ 2)
    (hpow_exp : (1 - ε) ^ q ≤ Real.exp (-((q : ℝ) * ε + (q : ℝ) * ε ^ 2 / 2))) :
    ((2 ^ 1 - 1 : ℕ) : ℝ) * ((1 - ε) ^ q + ε ^ q) < Real.exp (-((1 : ℕ) : ℝ)) := by
  have hq_gt2 : (2 : ℝ) < (q : ℝ) := by
    have hlt : (1 : ℝ) / (2 * (1 / 2 : ℝ) ^ 2) < (1 : ℝ) / (2 * ε ^ 2) :=
      div_lt_div_of_pos_left (by norm_num) (by positivity) (by nlinarith)
    have h2eq : (1 : ℝ) / (2 * (1 / 2 : ℝ) ^ 2) = 2 := by norm_num
    linarith
  have hq3 : 3 ≤ q := by
    have : 2 < q := by exact_mod_cast hq_gt2
    omega
  have hcard1 : ((2 ^ 1 - 1 : ℕ) : ℝ) = 1 := by norm_num
  rw [hcard1, one_mul]
  have he1_lt : Real.exp 1 < 3 := lt_trans Real.exp_one_lt_d9 (by norm_num)
  have hexp_neg1_gt : (1 / 3 : ℝ) < Real.exp (-1) := by
    rw [Real.exp_neg, one_div, inv_lt_inv₀ (by norm_num) (Real.exp_pos 1)]
    exact he1_lt
  rcases eq_or_lt_of_le hq3 with rfl | hq4
  · have hε_lb : (2 / 5 : ℝ) < ε := by
      norm_num at hqe2
      nlinarith
    have hcubic : (1 - ε) ^ 3 + ε ^ 3 < 7 / 25 := by
      have h1 : (1 - ε) ^ 3 + ε ^ 3 = 3 * (ε - 1 / 2) ^ 2 + 1 / 4 := by ring
      rw [h1]
      nlinarith
    norm_num
    linarith
  · have hq4' : (4 : ℝ) ≤ (q : ℝ) := by exact_mod_cast hq4
    have hqe_lb : (7 / 5 : ℝ) < (q : ℝ) * ε := by
      have hsq : (2 : ℝ) ≤ ((q : ℝ) * ε) ^ 2 := by nlinarith
      nlinarith
    have hsum_lb : (33 / 20 : ℝ) < (q : ℝ) * ε + (q : ℝ) * ε ^ 2 / 2 := by linarith
    have hterm1 : (1 - ε) ^ q ≤ Real.exp (-1) * (20 / 33) := by
      have h1 : (1 - ε) ^ q < Real.exp (-33 / 20) :=
        lt_of_le_of_lt hpow_exp (Real.exp_lt_exp.mpr (by linarith))
      have h2 : Real.exp (-33 / 20) = Real.exp (-1) * Real.exp (-13 / 20) := by
        rw [← Real.exp_add]; ring_nf
      have h3 : Real.exp (-13 / 20) ≤ 20 / 33 := by
        have hge : (33 / 20 : ℝ) ≤ Real.exp (13 / 20) := by
          have := Real.add_one_le_exp (13 / 20 : ℝ); linarith
        rw [show (-13 / 20 : ℝ) = -(13 / 20) by ring, Real.exp_neg]
        calc (Real.exp (13 / 20))⁻¹ ≤ (33 / 20 : ℝ)⁻¹ := inv_anti₀ (by norm_num) hge
          _ = 20 / 33 := by norm_num
      have h4 : Real.exp (-1) * Real.exp (-13 / 20) ≤ Real.exp (-1) * (20 / 33) :=
        mul_le_mul_of_nonneg_left h3 (Real.exp_pos _).le
      linarith
    have hterm2 : ε ^ q < Real.exp (-1) * (3 / 16) := by
      have h1 : ε ^ q < (1 / 2 : ℝ) ^ q := pow_lt_pow_left₀ hε_half hε0.le (by omega)
      have h2 : (1 / 2 : ℝ) ^ q ≤ (1 / 2 : ℝ) ^ 4 :=
        pow_le_pow_of_le_one (by norm_num) (by norm_num) (by omega)
      have h3 : (1 / 2 : ℝ) ^ 4 = (1 / 16 : ℝ) := by norm_num
      nlinarith
    norm_num
    nlinarith [Real.exp_pos (-1 : ℝ)]

private theorem alg2_union_tail_two {q : ℕ} {ε : ℝ} (hε0 : 0 < ε) (hε_38 : ε < 3 / 8)
    (hq_eps : (2 : ℝ) / (2 * ε ^ 2) ≤ (q : ℝ)) (hqe2 : (2 : ℝ) ≤ 2 * (q : ℝ) * ε ^ 2)
    (hqe : (2 : ℝ) / (2 * ε) ≤ (q : ℝ) * ε)
    (hpow_exp : (1 - ε) ^ q ≤ Real.exp (-((q : ℝ) * ε + (q : ℝ) * ε ^ 2 / 2))) :
    ((2 ^ 2 - 1 : ℕ) : ℝ) * ((1 - ε) ^ q + ε ^ q) < Real.exp (-((2 : ℕ) : ℝ)) := by
  have hq_gt7 : (7 : ℝ) < (q : ℝ) := by
    have hlt : (2 : ℝ) / (2 * (3 / 8 : ℝ) ^ 2) < (2 : ℝ) / (2 * ε ^ 2) :=
      div_lt_div_of_pos_left (by norm_num) (by positivity) (by nlinarith)
    norm_num at hlt
    linarith
  have hq8 : 8 ≤ q := by
    have : 7 < q := by exact_mod_cast hq_gt7
    omega
  have hqe_83 : (8 / 3 : ℝ) < (q : ℝ) * ε := by
    have hlt : (2 : ℝ) / (2 * (3 / 8 : ℝ)) < (2 : ℝ) / (2 * ε) :=
      div_lt_div_of_pos_left (by norm_num) (by positivity) (by linarith)
    norm_num at hlt
    linarith
  have hsum_196 : (19 / 6 : ℝ) < (q : ℝ) * ε + (q : ℝ) * ε ^ 2 / 2 := by linarith
  have hterm1 : (1 - ε) ^ q < Real.exp (-2) * (1296 / 4033) := by
    have h1 : (1 - ε) ^ q < Real.exp (-19 / 6) :=
      lt_of_le_of_lt hpow_exp (Real.exp_lt_exp.mpr (by linarith))
    have h2 : Real.exp (-19 / 6) = Real.exp (-2) * Real.exp (-7 / 6) := by
      rw [← Real.exp_add]; ring_nf
    have h3 : Real.exp (-7 / 6) ≤ 1296 / 4033 := by
      have hge : (4033 / 1296 : ℝ) ≤ Real.exp (7 / 6) := by
        have := exp_poly_lower_4 (x := 7 / 6) (by norm_num)
        linarith
      rw [show (-7 / 6 : ℝ) = -(7 / 6) by ring, Real.exp_neg]
      calc (Real.exp (7 / 6))⁻¹ ≤ (4033 / 1296 : ℝ)⁻¹ := inv_anti₀ (by norm_num) hge
        _ = 1296 / 4033 := by norm_num
    have h4 : Real.exp (-2) * Real.exp (-7 / 6) ≤ Real.exp (-2) * (1296 / 4033) :=
      mul_le_mul_of_nonneg_left h3 (Real.exp_pos _).le
    linarith
  have hterm2 : ε ^ q < Real.exp (-2) * (9 * (3 / 8 : ℝ) ^ 8) := by
    have h1 : ε ^ q < (3 / 8 : ℝ) ^ q := pow_lt_pow_left₀ hε_38 hε0.le (by omega)
    have h2 : (3 / 8 : ℝ) ^ q ≤ (3 / 8 : ℝ) ^ 8 :=
      pow_le_pow_of_le_one (by norm_num) (by norm_num) hq8
    have he2 : Real.exp 2 < 9 := by
      have he1 : Real.exp 1 < 3 := lt_trans Real.exp_one_lt_d9 (by norm_num)
      calc Real.exp 2
          = Real.exp 1 * Real.exp 1 := by rw [← Real.exp_add]; norm_num
        _ < 3 * 3 := mul_lt_mul he1 he1.le (Real.exp_pos 1) (by norm_num)
        _ = 9 := by norm_num
    have hinv : (1 : ℝ) < Real.exp (-2) * 9 := by
      have hlt : (1 / 9 : ℝ) < Real.exp (-2) := by
        rw [Real.exp_neg, one_div, inv_lt_inv₀ (by norm_num) (Real.exp_pos 2)]
        exact he2
      linarith
    calc ε ^ q
        < (3 / 8 : ℝ) ^ 8 := lt_of_lt_of_le h1 h2
      _ = 1 * (3 / 8 : ℝ) ^ 8 := (one_mul _).symm
      _ < (Real.exp (-2) * 9) * (3 / 8 : ℝ) ^ 8 := mul_lt_mul_of_pos_right hinv (by positivity)
      _ = Real.exp (-2) * (9 * (3 / 8 : ℝ) ^ 8) := by ring
  have hcard2 : ((2 ^ 2 - 1 : ℕ) : ℝ) = 3 := by norm_num
  have hcoeff : (3 : ℝ) * (1296 / 4033 + 9 * (3 / 8 : ℝ) ^ 8) < 1 := by norm_num
  rw [hcard2]
  calc (3 : ℝ) * ((1 - ε) ^ q + ε ^ q)
      < 3 * (Real.exp (-2) * (1296 / 4033) + Real.exp (-2) * (9 * (3 / 8 : ℝ) ^ 8)) :=
        mul_lt_mul_of_pos_left (add_lt_add hterm1 hterm2) (by norm_num)
    _ = Real.exp (-2) * (3 * (1296 / 4033 + 9 * (3 / 8 : ℝ) ^ 8)) := by ring
    _ < Real.exp (-2) * 1 := mul_lt_mul_of_pos_left hcoeff (Real.exp_pos (-2 : ℝ))
    _ = Real.exp (-((2 : ℕ) : ℝ)) := by norm_num

private theorem alg2_union_tail_three {q : ℕ} {ε : ℝ} (hε0 : 0 < ε) (hε_724 : ε < 7 / 24)
    (hqe2 : (3 : ℝ) ≤ 2 * (q : ℝ) * ε ^ 2) (hqe : (3 : ℝ) / (2 * ε) ≤ (q : ℝ) * ε)
    (hpow_exp : (1 - ε) ^ q ≤ Real.exp (-((q : ℝ) * ε + (q : ℝ) * ε ^ 2 / 2))) :
    ((2 ^ 3 - 1 : ℕ) : ℝ) * ((1 - ε) ^ q + ε ^ q) < Real.exp (-((3 : ℕ) : ℝ)) := by
  have hqe_367 : (36 / 7 : ℝ) < (q : ℝ) * ε := by
    have hlt : (3 : ℝ) / (2 * (7 / 24 : ℝ)) < (3 : ℝ) / (2 * ε) :=
      div_lt_div_of_pos_left (by norm_num) (by positivity) (by linarith)
    norm_num at hlt
    linarith
  have hsum_165 : (165 / 28 : ℝ) < (q : ℝ) * ε + (q : ℝ) * ε ^ 2 / 2 := by linarith
  have hε_pow_le : ε ^ q ≤ (1 - ε) ^ q := pow_le_pow_left₀ hε0.le (by linarith) q
  have h1 : (1 - ε) ^ q < Real.exp (-165 / 28) :=
    lt_of_le_of_lt hpow_exp (Real.exp_lt_exp.mpr (by linarith))
  have h2 : Real.exp (-165 / 28) = Real.exp (-3) * Real.exp (-81 / 28) := by
    rw [← Real.exp_add]; ring_nf
  have h3 : Real.exp (-81 / 28) < 1 / 14 := by
    have hge : (14 : ℝ) < Real.exp (81 / 28) := by
      have := exp_poly_lower_5 (x := 81 / 28) (by norm_num)
      linarith
    rw [show (-81 / 28 : ℝ) = -(81 / 28) by ring, Real.exp_neg, one_div,
      inv_lt_inv₀ (Real.exp_pos _) (by norm_num)]
    exact hge
  have hcard3 : ((2 ^ 3 - 1 : ℕ) : ℝ) = 7 := by norm_num
  have hlt' : (1 - ε) ^ q < Real.exp (-3) * (1 / 14) :=
    lt_trans (lt_of_lt_of_eq h1 h2) (mul_lt_mul_of_pos_left h3 (Real.exp_pos (-3 : ℝ)))
  rw [hcard3]
  calc (7 : ℝ) * ((1 - ε) ^ q + ε ^ q)
      ≤ 7 * (2 * (1 - ε) ^ q) :=
        mul_le_mul_of_nonneg_left (by linarith) (by norm_num)
    _ = 14 * (1 - ε) ^ q := by ring
    _ < 14 * (Real.exp (-3) * (1 / 14)) := mul_lt_mul_of_pos_left hlt' (by norm_num)
    _ = Real.exp (-((3 : ℕ) : ℝ)) := by norm_num; ring

/-- Key analytical union-bound inequality for Theorem 3: for every `n ≥ 1`, `σ ∈ (2^{-n}, 1)`,
`τ ≥ 1`, and `q ≥ τ^2 n^3 / (2 (1 - σ)^2)`, the union bound over all `2^n - 1` nonzero plaintext
differences per cipher component is strictly below `exp (-n)`. -/
theorem alg2_union_tail_lt_exp_neg {n q : ℕ} (hn : 1 ≤ n) {σ τ : ℝ}
    (hσ0 : 1 < (2 : ℝ) ^ n * σ) (hσ1 : σ < 1) (hτ : 1 ≤ τ)
    (hq : τ ^ 2 * (n : ℝ) ^ 3 / (2 * (1 - σ) ^ 2) ≤ (q : ℝ)) :
    ((2 ^ n - 1 : ℕ) : ℝ) *
      ((1 - (1 - σ) / (τ * (n : ℝ))) ^ q + ((1 - σ) / (τ * (n : ℝ))) ^ q) <
      Real.exp (-(n : ℝ)) := by
  set ε : ℝ := (1 - σ) / (τ * (n : ℝ))
  have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast hn
  have h1σ : 0 < 1 - σ := by linarith
  have hε0 : 0 < ε := by positivity
  have h2n_pos : (0 : ℝ) < (2 : ℝ) ^ n := by positivity
  have hσ_gt : 1 / (2 : ℝ) ^ n < σ := (div_lt_iff₀ h2n_pos).mpr (by linarith)
  have hε_ub : ε < (1 - 1 / (2 : ℝ) ^ n) / (n : ℝ) := by
    have h1 : (1 - σ) / (τ * (n : ℝ)) ≤ (1 - σ) / (n : ℝ) := by
      rw [div_le_div_iff₀ (by positivity) hn_pos]
      have hn_le : (n : ℝ) ≤ τ * (n : ℝ) := le_mul_of_one_le_left hn_pos.le hτ
      exact mul_le_mul_of_nonneg_left hn_le h1σ.le
    have h2 : (1 - σ) / (n : ℝ) < (1 - 1 / (2 : ℝ) ^ n) / (n : ℝ) :=
      div_lt_div_of_pos_right (by linarith) hn_pos
    exact lt_of_le_of_lt h1 h2
  have hq_eps : (n : ℝ) / (2 * ε ^ 2) ≤ (q : ℝ) := by
    have heq : (n : ℝ) / (2 * ε ^ 2) = τ ^ 2 * (n : ℝ) ^ 3 / (2 * (1 - σ) ^ 2) := by
      dsimp only [ε]
      field_simp [ne_of_gt h1σ, ne_of_gt hn_pos, ne_of_gt (lt_of_lt_of_le zero_lt_one hτ)]
    rw [heq]
    exact hq
  have hqe2 : (n : ℝ) ≤ 2 * (q : ℝ) * ε ^ 2 := by
    have := (div_le_iff₀ (by positivity : (0 : ℝ) < 2 * ε ^ 2)).mp hq_eps
    linarith
  have hqe : (n : ℝ) / (2 * ε) ≤ (q : ℝ) * ε := by
    exact (div_le_iff₀ (by positivity : (0 : ℝ) < 2 * ε)).mpr
      (by linarith : (n : ℝ) ≤ (q : ℝ) * ε * (2 * ε))
  have hε_lt_half : ε < 1 / 2 := by
    have hle : (1 - 1 / (2 : ℝ) ^ n) / (n : ℝ) ≤ 1 / 2 := by
      rw [div_le_div_iff₀ hn_pos (by norm_num)]
      rcases eq_or_lt_of_le hn with rfl | hgt
      · norm_num
      · have hn2 : (2 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hgt
        have hpos : (0 : ℝ) < 1 / (2 : ℝ) ^ n := by positivity
        linarith
    exact lt_of_lt_of_le hε_ub hle
  have hpow_exp : (1 - ε) ^ q ≤ Real.exp (-((q : ℝ) * ε + (q : ℝ) * ε ^ 2 / 2)) := by
    have hbase := one_sub_le_exp_neg_sub_half_sq hε0.le (by linarith)
    calc (1 - ε) ^ q
        ≤ Real.exp (-ε - ε ^ 2 / 2) ^ q := pow_le_pow_left₀ (by linarith) hbase q
      _ = Real.exp (-((q : ℝ) * ε + (q : ℝ) * ε ^ 2 / 2)) := by
          rw [← Real.exp_nat_mul]
          congr 1
          ring
  by_cases hn4 : 4 ≤ n
  · have hε_lt_inv_n : ε < 1 / (n : ℝ) := by
      have : (0 : ℝ) < 1 / (2 : ℝ) ^ n := by positivity
      have hlt : (1 - 1 / (2 : ℝ) ^ n) / (n : ℝ) < 1 / (n : ℝ) :=
        div_lt_div_of_pos_right (by linarith) hn_pos
      exact lt_trans hε_ub hlt
    have hqe_gt : (n : ℝ) ^ 2 / 2 < (q : ℝ) * ε := by
      have hlt : (n : ℝ) / (2 * (1 / (n : ℝ))) < (n : ℝ) / (2 * ε) :=
        div_lt_div_of_pos_left hn_pos (by positivity) (by linarith)
      have heq : (n : ℝ) / (2 * (1 / (n : ℝ))) = (n : ℝ) ^ 2 / 2 := by
        field_simp [ne_of_gt hn_pos]
      rw [heq] at hlt
      exact lt_of_lt_of_le hlt hqe
    have hexp_lt : (1 - ε) ^ q < Real.exp (-((n : ℝ) ^ 2 / 2)) := by
      refine lt_of_le_of_lt hpow_exp (Real.exp_lt_exp.mpr ?_)
      have hqe2_pos : 0 < (q : ℝ) * ε ^ 2 / 2 := by linarith
      linarith
    have hε_pow_le : ε ^ q ≤ (1 - ε) ^ q := pow_le_pow_left₀ hε0.le (by linarith) q
    have h2n_lt : ((2 ^ n - 1 : ℕ) : ℝ) < (2 : ℝ) ^ n := by
      have h1 : 1 ≤ 2 ^ n := Nat.one_le_pow n 2 (by norm_num)
      rw [Nat.cast_sub h1, Nat.cast_pow, Nat.cast_ofNat, Nat.cast_one]
      linarith
    have h1ε : 0 < 1 - ε := by linarith
    have hquad := two_pow_succ_le_exp_quad hn4
    have hpos_sum : 0 < (1 - ε) ^ q + ε ^ q := by positivity
    calc ((2 ^ n - 1 : ℕ) : ℝ) * ((1 - ε) ^ q + ε ^ q)
        < (2 : ℝ) ^ n * ((1 - ε) ^ q + ε ^ q) := mul_lt_mul_of_pos_right h2n_lt hpos_sum
      _ ≤ (2 : ℝ) ^ n * (2 * (1 - ε) ^ q) :=
          mul_le_mul_of_nonneg_left (by linarith) (by positivity)
      _ = (2 : ℝ) ^ (n + 1) * (1 - ε) ^ q := by ring
      _ ≤ Real.exp ((n : ℝ) ^ 2 / 2 - (n : ℝ)) * Real.exp (-((n : ℝ) ^ 2 / 2)) :=
          mul_le_mul hquad hexp_lt.le (pow_nonneg h1ε.le q) (Real.exp_pos _).le
      _ = Real.exp (-(n : ℝ)) := by rw [← Real.exp_add]; ring_nf
  · interval_cases n
    · exact alg2_union_tail_one hε0 hε_lt_half (by simpa only [Nat.cast_one] using hq_eps)
        (by simpa only [Nat.cast_one] using hqe2) hpow_exp
    · exact alg2_union_tail_two hε0 (by norm_num at hε_ub; linarith)
        (by simpa only [Nat.cast_ofNat] using hq_eps)
        (by simpa only [Nat.cast_ofNat] using hqe2)
        (by simpa only [Nat.cast_ofNat] using hqe) hpow_exp
    · exact alg2_union_tail_three hε0 (by norm_num at hε_ub; linarith)
        (by simpa only [Nat.cast_ofNat] using hqe2)
        (by simpa only [Nat.cast_ofNat] using hqe) hpow_exp

/-! ### Theorem 3 (`main.tex:372-421`) -/

/-- **Theorem 3 (simultaneous form over all valid Algorithm 2 outputs)** (`main.tex:372-421`):
For any block size `n ≥ 1`, key size `m`, cipher `E`, constant `σ ∈ (0, 1)`, parameter `τ > 0`,
and sample size `q ≥ τ^2 n^3 / (2 (1 - σ)^2)`, with probability strictly greater than
`1 - n exp(-n)` over the quantum BV measurements, **every** valid output `(a, b)` of Algorithm 2
admits a subset `S ⊆ 𝔽₂^m` of keys with `|S| / 2^m > 1 - 1/τ` such that
`exactTruncDiffProb (E k) a b > σ` for all `k ∈ S`. -/
theorem theorem_3_simultaneous {n m q : ℕ} (hn : 1 ≤ n)
    (E : BitString m → BitString n → BitString n) {σ τ : ℝ} (hσ0 : 0 < σ) (hσ1 : σ < 1)
    (hτ0 : 0 < τ) (hq : τ ^ 2 * (n : ℝ) ^ 3 / (2 * (1 - σ) ^ 2) ≤ (q : ℝ)) :
    ((alg2SamplesPMF E q).toOuterMeasure
      {ω | ∀ a b, ValidAlg2Output ω σ a b →
        ∃ S : Finset (BitString m),
          (#S : ℝ) / (2 ^ m : ℝ) > 1 - 1 / τ ∧
          ∀ k ∈ S, exactTruncDiffProb (E k) a b > σ}).toReal >
      1 - (n : ℝ) * Real.exp (-(n : ℝ)) := by
  have hone : ((alg2SamplesPMF E q).toOuterMeasure Set.univ).toReal = 1 := by
    have h := Cslib.Probability.PMF.toOuterMeasure_toReal_add_compl (alg2SamplesPMF E q) Set.univ
    have hemp : (alg2SamplesPMF E q).toOuterMeasure ∅ = 0 := by simp
    rw [Set.compl_univ, hemp, ENNReal.toReal_zero, add_zero] at h
    exact h
  have hne_pos : (0 : ℝ) < (n : ℝ) * Real.exp (-(n : ℝ)) := by
    have : (0 : ℝ) < (n : ℝ) := by exact_mod_cast hn
    positivity
  -- Degenerate case 1: τ < 1 (then 1 - 1/τ < 0, so S = ∅ works unconditionally)
  by_cases hτ1 : τ < 1
  · have huniv :
        {ω : Fin n → Fin q → BitString (n + m) | ∀ a b, ValidAlg2Output ω σ a b →
          ∃ S : Finset (BitString m), (#S : ℝ) / (2 ^ m : ℝ) > 1 - 1 / τ ∧
            ∀ k ∈ S, exactTruncDiffProb (E k) a b > σ} = Set.univ := by
      ext ω
      simp only [Set.mem_ofPred_eq, Set.mem_univ, iff_true]
      intro a b _
      refine ⟨∅, ?_, fun k hk ↦ absurd hk (Finset.notMem_empty k)⟩
      have h1 : 1 < 1 / τ := (lt_div_iff₀ hτ0).mpr (by linarith)
      simp only [Finset.card_empty, Nat.cast_zero, zero_div]
      linarith
    rw [huniv, hone]
    linarith
  push Not at hτ1
  -- Degenerate case 2: 2^n * σ ≤ 1 (then 2^#J * σ ≤ 1 for every J ⊆ Fin n, so no valid output)
  by_cases h2nσ : (2 : ℝ) ^ n * σ ≤ 1
  · have huniv :
        {ω : Fin n → Fin q → BitString (n + m) | ∀ a b, ValidAlg2Output ω σ a b →
          ∃ S : Finset (BitString m), (#S : ℝ) / (2 ^ m : ℝ) > 1 - 1 / τ ∧
            ∀ k ∈ S, exactTruncDiffProb (E k) a b > σ} = Set.univ := by
      ext ω
      simp only [Set.mem_ofPred_eq, Set.mem_univ, iff_true]
      intro a b ⟨J, _, h2J, _, _⟩
      have hle : (2 : ℝ) ^ #J ≤ (2 : ℝ) ^ n :=
        pow_le_pow_right₀ (by norm_num) (by simpa using Finset.card_le_univ J)
      have : (2 : ℝ) ^ #J * σ ≤ (2 : ℝ) ^ n * σ := mul_le_mul_of_nonneg_right hle hσ0.le
      linarith
    rw [huniv, hone]
    linarith
  push Not at h2nσ
  -- Main case: τ ≥ 1 and 2^n * σ > 1
  set ε : ℝ := (1 - σ) / (τ * (n : ℝ))
  have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast hn
  have h1σ : 0 < 1 - σ := by linarith
  have hε0 : 0 < ε := by positivity
  have hq_pos : 1 ≤ q := by
    have hpos : (0 : ℝ) < (q : ℝ) := lt_of_lt_of_le (by positivity) hq
    exact_mod_cast Nat.pos_of_ne_zero (by intro h0; rw [h0, Nat.cast_zero] at hpos; linarith)
  have hε_lt_half : ε < 1 / 2 := by
    have h2n_pos : (0 : ℝ) < (2 : ℝ) ^ n := by positivity
    have hσ_gt : 1 / (2 : ℝ) ^ n < σ := (div_lt_iff₀ h2n_pos).mpr (by linarith)
    have h1 : ε ≤ (1 - σ) / (n : ℝ) := by
      dsimp only [ε]
      rw [div_le_div_iff₀ (by positivity) hn_pos]
      have hn_le : (n : ℝ) ≤ τ * (n : ℝ) := le_mul_of_one_le_left hn_pos.le hτ1
      exact mul_le_mul_of_nonneg_left hn_le h1σ.le
    have h2 : (1 - σ) / (n : ℝ) < (1 - 1 / (2 : ℝ) ^ n) / (n : ℝ) :=
      div_lt_div_of_pos_right (by linarith) hn_pos
    have h3 : (1 - 1 / (2 : ℝ) ^ n) / (n : ℝ) ≤ 1 / 2 := by
      rw [div_le_div_iff₀ hn_pos (by norm_num)]
      rcases eq_or_lt_of_le hn with rfl | hgt
      · norm_num
      · have hn2 : (2 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hgt
        have hpos : (0 : ℝ) < 1 / (2 : ℝ) ^ n := by positivity
        linarith
    exact lt_of_lt_of_le (lt_of_le_of_lt h1 h2) h3
  let BadPair (j : Fin n) (a : BitString n) : Set (Fin n → Fin q → BitString (n + m)) :=
    {ω | ∃ i : Bool, a ∈ alg2SolSet ω j i ∧
      boolDiffProb (cipherComponent E j) (Fin.append a 0) i ≤ 1 - ε}
  let GoodEvent : Set (Fin n → Fin q → BitString (n + m)) :=
    {ω | ∀ (j : Fin n) (a : BitString n) (i : Bool),
      a ∈ alg2SolSet ω j i → boolDiffProb (cipherComponent E j) (Fin.append a 0) i > 1 - ε}
  -- Step 1: GoodEvent implies the Theorem 3 conclusion for every valid output (a, b)
  have hGood_sub :
      GoodEvent ⊆
        {ω | ∀ a b, ValidAlg2Output ω σ a b →
          ∃ S : Finset (BitString m), (#S : ℝ) / (2 ^ m : ℝ) > 1 - 1 / τ ∧
            ∀ k ∈ S, exactTruncDiffProb (E k) a b > σ} := by
    intro ω hω a b ⟨J, hJne, _, _, hJbits⟩
    have hnone : ∀ j : Fin n, j ∉ J → b j = none := fun j hj ↦ by
      simpa [hj] using hJbits j
    have hcomp : ∀ j ∈ J, ∃ i : Bool, b j = some i ∧
        boolDiffProb (cipherComponent E j) (Fin.append a 0) i > 1 - ε := by
      intro j hj
      have hjb := hJbits j
      rw [ite_eq_left hj] at hjb
      obtain ⟨i, ha_mem, hbi⟩ := hjb
      exact ⟨i, hbi, hω j a i ha_mem⟩
    have hmulti := multiComponent_diffProb_gt E a b hJne hnone hcomp
    rw [← expect_key_exactTruncDiffProb_eq] at hmulti
    have hmarkov := markov_good_keys E a b hτ0 hmulti
    refine ⟨Finset.univ.filter fun k ↦ exactTruncDiffProb (E k) a b > 1 - τ * ((#J : ℝ) * ε),
      hmarkov, ?_⟩
    intro k hk
    have hgt : exactTruncDiffProb (E k) a b > 1 - τ * ((#J : ℝ) * ε) :=
      (Finset.mem_filter.mp hk).2
    have hJle : (#J : ℝ) ≤ (n : ℝ) := by
      exact_mod_cast (by simpa using Finset.card_le_univ J : #J ≤ n)
    have hbound : τ * ((#J : ℝ) * ε) ≤ 1 - σ := by
      dsimp only [ε]
      have hmul : τ * ((#J : ℝ) * ((1 - σ) / (τ * (n : ℝ)))) = (#J : ℝ) / (n : ℝ) * (1 - σ) := by
        field_simp [ne_of_gt hτ0, ne_of_gt hn_pos]
      rw [hmul]
      have hfrac : (#J : ℝ) / (n : ℝ) ≤ 1 := (div_le_one hn_pos).mpr hJle
      nlinarith
    linarith
  -- Step 2: GoodEventᶜ is covered by the union over j ∈ Fin n and nonzero a ∈ 𝔽₂^n \ {0}
  let nonzeroA : Finset (BitString n) := Finset.univ.erase 0
  have hcompl_sub :
      GoodEventᶜ ⊆ ⋃ j ∈ (Finset.univ : Finset (Fin n)), ⋃ a ∈ nonzeroA, BadPair j a := by
    intro ω hω
    simp only [GoodEvent, Set.mem_compl_iff, Set.mem_ofPred_eq, not_forall, not_lt] at hω
    obtain ⟨j, a, i, ha_mem, hprob_le⟩ := hω
    have ha_ne : a ≠ 0 := by
      intro ha0
      subst ha0
      have happ0 : Fin.append (0 : BitString n) (0 : BitString m) = 0 := by
        funext k
        refine Fin.addCases (fun t ↦ by simp [Fin.append_left])
          (fun t ↦ by simp [Fin.append_right]) k
      cases i
      · rw [happ0, boolDiffProb_zero_false] at hprob_le
        linarith
      · have h0 := (mem_alg2SolSet.mp ha_mem) ⟨0, hq_pos⟩
        rw [zero_dotProduct] at h0
        exact Bool.false_ne_true h0
    refine Set.mem_iUnion₂.mpr ⟨j, Finset.mem_univ j, ?_⟩
    refine Set.mem_iUnion₂.mpr ⟨a, Finset.mem_erase.mpr ⟨ha_ne, Finset.mem_univ a⟩, ?_⟩
    exact ⟨i, ha_mem, hprob_le⟩
  -- Step 3: Bound each BadPair j a by (1 - ε)^q + ε^q
  have hBadPair_le (j : Fin n) (a : BitString n) :
      ((alg2SamplesPMF E q).toOuterMeasure (BadPair j a)).toReal ≤ (1 - ε) ^ q + ε ^ q := by
    set p : ℝ := boolDiffProb (cipherComponent E j) (Fin.append a 0) false
    have hp0 : 0 ≤ p := boolDiffProb_nonneg _ _ _
    have hp1 : p ≤ 1 := boolDiffProb_le_one _ _ _
    have hpt : boolDiffProb (cipherComponent E j) (Fin.append a 0) true = 1 - p := by
      have := boolDiffProb_add_compl (cipherComponent E j) (Fin.append a 0)
      linarith
    by_cases hpf : p ≤ 1 - ε
    · by_cases hpt' : 1 - p ≤ 1 - ε
      · have hunion : BadPair j a ⊆
            ⋃ i ∈ (Finset.univ : Finset Bool), {ω | a ∈ alg2SolSet ω j i} := by
          intro ω ⟨i, hi, _⟩
          exact Set.mem_iUnion₂.mpr ⟨i, Finset.mem_univ i, hi⟩
        have h1 : ((alg2SamplesPMF E q).toOuterMeasure (BadPair j a)).toReal ≤
            ((alg2SamplesPMF E q).toOuterMeasure
              (⋃ i ∈ (Finset.univ : Finset Bool), {ω | a ∈ alg2SolSet ω j i})).toReal :=
          ENNReal.toReal_mono (Cslib.Probability.PMF.toOuterMeasure_ne_top _ _)
            ((alg2SamplesPMF E q).toOuterMeasure.mono hunion)
        have h2 : ((alg2SamplesPMF E q).toOuterMeasure
              (⋃ i ∈ (Finset.univ : Finset Bool), {ω | a ∈ alg2SolSet ω j i})).toReal ≤
            ((alg2SamplesPMF E q).toOuterMeasure {ω | a ∈ alg2SolSet ω j false}).toReal +
            ((alg2SamplesPMF E q).toOuterMeasure {ω | a ∈ alg2SolSet ω j true}).toReal := by
          calc ((alg2SamplesPMF E q).toOuterMeasure
                (⋃ i ∈ (Finset.univ : Finset Bool), {ω | a ∈ alg2SolSet ω j i})).toReal
              ≤ ∑ i ∈ (Finset.univ : Finset Bool),
                  ((alg2SamplesPMF E q).toOuterMeasure {ω | a ∈ alg2SolSet ω j i}).toReal :=
                Cslib.Probability.PMF.toOuterMeasure_toReal_biUnion_finset_le _ _ _
            _ = _ := by rw [Fintype.sum_bool, add_comm]
        rw [alg2_mem_solSet_prob, alg2_mem_solSet_prob, hpt] at h2
        have h3 : p ^ q + (1 - p) ^ q ≤ (1 - ε) ^ q + ε ^ q :=
          pow_add_one_sub_pow_le hε0.le (by linarith) hpf
        linarith
      · have hsub : BadPair j a ⊆ {ω | a ∈ alg2SolSet ω j false} := by
          intro ω ⟨i, hi, hle⟩
          cases i
          · exact hi
          · rw [hpt] at hle
            exact absurd hle hpt'
        have h1 : ((alg2SamplesPMF E q).toOuterMeasure (BadPair j a)).toReal ≤
            ((alg2SamplesPMF E q).toOuterMeasure {ω | a ∈ alg2SolSet ω j false}).toReal :=
          ENNReal.toReal_mono (Cslib.Probability.PMF.toOuterMeasure_ne_top _ _)
            ((alg2SamplesPMF E q).toOuterMeasure.mono hsub)
        rw [alg2_mem_solSet_prob] at h1
        have h2 : p ^ q ≤ ε ^ q := pow_le_pow_left₀ hp0 (by linarith) q
        have h3 : 0 ≤ (1 - ε) ^ q := pow_nonneg (by linarith) q
        linarith
    · have hsub : BadPair j a ⊆ {ω | a ∈ alg2SolSet ω j true} := by
        intro ω ⟨i, hi, hle⟩
        cases i
        · exact absurd hle hpf
        · exact hi
      have h1 : ((alg2SamplesPMF E q).toOuterMeasure (BadPair j a)).toReal ≤
          ((alg2SamplesPMF E q).toOuterMeasure {ω | a ∈ alg2SolSet ω j true}).toReal :=
        ENNReal.toReal_mono (Cslib.Probability.PMF.toOuterMeasure_ne_top _ _)
          ((alg2SamplesPMF E q).toOuterMeasure.mono hsub)
      rw [alg2_mem_solSet_prob, hpt] at h1
      have h2 : (1 - p) ^ q ≤ ε ^ q := pow_le_pow_left₀ (by linarith) (by linarith) q
      have h3 : 0 ≤ (1 - ε) ^ q := pow_nonneg (by linarith) q
      linarith
  -- Step 4: Sum over j ∈ Fin n and a ∈ nonzeroA, and apply alg2_union_tail_lt_exp_neg
  have hcompl_lt :
      ((alg2SamplesPMF E q).toOuterMeasure GoodEventᶜ).toReal < (n : ℝ) * Real.exp (-(n : ℝ)) := by
    have h1 : ((alg2SamplesPMF E q).toOuterMeasure GoodEventᶜ).toReal ≤
        ((alg2SamplesPMF E q).toOuterMeasure
          (⋃ j ∈ (Finset.univ : Finset (Fin n)), ⋃ a ∈ nonzeroA, BadPair j a)).toReal :=
      ENNReal.toReal_mono (Cslib.Probability.PMF.toOuterMeasure_ne_top _ _)
        ((alg2SamplesPMF E q).toOuterMeasure.mono hcompl_sub)
    have h2 :
        ((alg2SamplesPMF E q).toOuterMeasure
          (⋃ j ∈ (Finset.univ : Finset (Fin n)), ⋃ a ∈ nonzeroA, BadPair j a)).toReal ≤
        ∑ j : Fin n,
          ((alg2SamplesPMF E q).toOuterMeasure (⋃ a ∈ nonzeroA, BadPair j a)).toReal :=
      Cslib.Probability.PMF.toOuterMeasure_toReal_biUnion_finset_le _ _ _
    have h3 : ∀ j : Fin n,
        ((alg2SamplesPMF E q).toOuterMeasure (⋃ a ∈ nonzeroA, BadPair j a)).toReal ≤
          ((2 ^ n - 1 : ℕ) : ℝ) * ((1 - ε) ^ q + ε ^ q) := by
      intro j
      calc ((alg2SamplesPMF E q).toOuterMeasure (⋃ a ∈ nonzeroA, BadPair j a)).toReal
          ≤ ∑ a ∈ nonzeroA, ((alg2SamplesPMF E q).toOuterMeasure (BadPair j a)).toReal :=
            Cslib.Probability.PMF.toOuterMeasure_toReal_biUnion_finset_le _ _ _
        _ ≤ ∑ _a ∈ nonzeroA, ((1 - ε) ^ q + ε ^ q) :=
            Finset.sum_le_sum fun a _ ↦ hBadPair_le j a
        _ = (#nonzeroA : ℝ) * ((1 - ε) ^ q + ε ^ q) := by
            rw [Finset.sum_const, nsmul_eq_mul]
        _ = ((2 ^ n - 1 : ℕ) : ℝ) * ((1 - ε) ^ q + ε ^ q) := by
            have hcard : #nonzeroA = 2 ^ n - 1 := by
              rw [Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ, BitString.card]
            rw [hcard]
    have htail :
        ((2 ^ n - 1 : ℕ) : ℝ) * ((1 - ε) ^ q + ε ^ q) < Real.exp (-(n : ℝ)) :=
      alg2_union_tail_lt_exp_neg hn h2nσ hσ1 hτ1 hq
    have h4 :
        (∑ j : Fin n,
          ((alg2SamplesPMF E q).toOuterMeasure (⋃ a ∈ nonzeroA, BadPair j a)).toReal) ≤
        (n : ℝ) * (((2 ^ n - 1 : ℕ) : ℝ) * ((1 - ε) ^ q + ε ^ q)) := by
      calc ∑ j : Fin n,
            ((alg2SamplesPMF E q).toOuterMeasure (⋃ a ∈ nonzeroA, BadPair j a)).toReal
          ≤ ∑ _j : Fin n, (((2 ^ n - 1 : ℕ) : ℝ) * ((1 - ε) ^ q + ε ^ q)) :=
            Finset.sum_le_sum fun j _ ↦ h3 j
        _ = (n : ℝ) * (((2 ^ n - 1 : ℕ) : ℝ) * ((1 - ε) ^ q + ε ^ q)) := by simp
    have h5 :
        (n : ℝ) * (((2 ^ n - 1 : ℕ) : ℝ) * ((1 - ε) ^ q + ε ^ q)) <
          (n : ℝ) * Real.exp (-(n : ℝ)) :=
      mul_lt_mul_of_pos_left htail hn_pos
    linarith
  have hcompl_eq := Cslib.Probability.PMF.toOuterMeasure_toReal_add_compl
    (alg2SamplesPMF E q) GoodEvent
  have hGood_gt : ((alg2SamplesPMF E q).toOuterMeasure GoodEvent).toReal >
      1 - (n : ℝ) * Real.exp (-(n : ℝ)) := by linarith
  exact lt_of_lt_of_le hGood_gt
    (ENNReal.toReal_mono (Cslib.Probability.PMF.toOuterMeasure_ne_top _ _)
      ((alg2SamplesPMF E q).toOuterMeasure.mono hGood_sub))

/-- **Theorem 3** (`main.tex:372-421`): on the concrete randomized output distribution `alg2PMF`
of Algorithm 2, with probability strictly greater than `1 - n exp(-n)`, if Algorithm 2 outputs
`some (a, b)` then there is a subset `S ⊆ 𝔽₂^m` with `|S| / 2^m > 1 - 1/τ` such that
`exactTruncDiffProb (E k) a b > σ` for every key `k ∈ S`. -/
theorem theorem_3 {n m q : ℕ} (hn : 1 ≤ n)
    (E : BitString m → BitString n → BitString n) {σ τ : ℝ} (hσ0 : 0 < σ) (hσ1 : σ < 1)
    (hτ0 : 0 < τ) (hq : τ ^ 2 * (n : ℝ) ^ 3 / (2 * (1 - σ) ^ 2) ≤ (q : ℝ)) :
    ((alg2PMF E σ q).toOuterMeasure
      {out | ∀ a b, out = some (a, b) →
        ∃ S : Finset (BitString m),
          (#S : ℝ) / (2 ^ m : ℝ) > 1 - 1 / τ ∧
          ∀ k ∈ S, exactTruncDiffProb (E k) a b > σ}).toReal >
      1 - (n : ℝ) * Real.exp (-(n : ℝ)) := by
  let P : Option (BitString n × TruncatedDiff n) → Prop :=
    fun out ↦ ∀ a b, out = some (a, b) →
      ∃ S : Finset (BitString m),
        (#S : ℝ) / (2 ^ m : ℝ) > 1 - 1 / τ ∧
        ∀ k ∈ S, exactTruncDiffProb (E k) a b > σ
  let GoodΩ : Set (Fin n → Fin q → BitString (n + m)) :=
    {ω | ∀ a b, ValidAlg2Output ω σ a b →
      ∃ S : Finset (BitString m),
        (#S : ℝ) / (2 ^ m : ℝ) > 1 - 1 / τ ∧
        ∀ k ∈ S, exactTruncDiffProb (E k) a b > σ}
  have hsim := theorem_3_simultaneous hn E hσ0 hσ1 hτ0 hq
  have hle : ((alg2SamplesPMF E q).toOuterMeasure GoodΩ).toReal ≤
      ((alg2PMF E σ q).toOuterMeasure {out | P out}).toReal := by
    have hmul := Cslib.Probability.PMF.toOuterMeasure_bind_ge_mul
      (alg2SamplesPMF E q) (fun ω ↦ alg2Postprocess ω σ) GoodΩ {out | P out}
      (s₁ := ((alg2SamplesPMF E q).toOuterMeasure GoodΩ).toReal) (s₂ := 1)
      zero_le_one (le_refl _) fun ω _ hω ↦ by
        have hzero : ((alg2Postprocess ω σ).toOuterMeasure ({out | P out})ᶜ).toReal = 0 := by
          by_contra hne
          have hpos : 0 < ((alg2Postprocess ω σ).toOuterMeasure ({out | P out})ᶜ).toReal :=
            lt_of_le_of_ne ENNReal.toReal_nonneg (Ne.symm hne)
          obtain ⟨out, hout_notP, hout_supp⟩ :=
            (Cslib.Probability.PMF.toOuterMeasure_toReal_pos_iff _ _).mp hpos
          apply hout_notP
          intro a b heq
          subst heq
          exact hω a b (alg2Postprocess_support_valid ω σ hout_supp)
        have hadd := Cslib.Probability.PMF.toOuterMeasure_toReal_add_compl
          (alg2Postprocess ω σ) {out | P out}
        linarith
    simpa only [alg2PMF, mul_one] using hmul
  exact lt_of_lt_of_le hsim hle

/-! ### Complexity Analysis of Algorithm 2 (`main.tex:425-439`) -/

/-- Total universal quantum gate count of Algorithm 2 (`main.tex:429`):
`q · ∑_{j=1}^n (2(m + n) + 1 + |Enc^t[j]|_Q)`. -/
def alg2GateCount (n m q : ℕ) (compGates : Fin n → ℕ) : ℕ :=
  q * ∑ j : Fin n, bvGateCount (n + m) (compGates j)

/-- Exact closed-form gate count of Algorithm 2 (`main.tex:429-431`):
when `∑_{j=1}^n |Enc^t[j]|_Q = |Enc^t|_Q`, Algorithm 2 uses
`q · (2 n^2 + (2 m + 1) n + |Enc^t|_Q)` universal quantum gates. -/
theorem alg2GateCount_eq (n m q totalGates : ℕ) (compGates : Fin n → ℕ)
    (hsum : ∑ j : Fin n, compGates j = totalGates) :
    alg2GateCount n m q compGates = q * (2 * n ^ 2 + (2 * m + 1) * n + totalGates) := by
  unfold alg2GateCount
  simp only [bvGateCount_eq]
  rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul,
    hsum]
  ring

/-- Total qubit count of Algorithm 2 under sequential reuse (`main.tex:438`): `n + m + 1`. -/
def alg2QubitCount (n m : ℕ) : ℕ :=
  bvQubitCount (n + m)

/-- Algorithm 2 requires `n + m + 1` qubits (`main.tex:438`). -/
theorem alg2QubitCount_eq (n m : ℕ) : alg2QubitCount n m = n + m + 1 := by
  rw [alg2QubitCount, bvQubitCount_eq]

/-- Total number of linear systems solved classically in Algorithm 2 (`main.tex:435`): `2n`. -/
def alg2LinearSystemCount (n : ℕ) : ℕ :=
  2 * n

end Papers.arxiv_2407_15126
