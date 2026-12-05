module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Gabriel Bathie, Panagiotis
   Charalampopoulos, Tatiana Starikovskaya, "Internal Pattern Matching in Small Space and
   Applications", arXiv:2404.17502, https://arxiv.org/abs/2404.17502, DOI:
   https://doi.org/10.4230/LIPIcs.CPM.2024.26. Original paper copyright (c) 2024 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Cslib.Foundations.Data.BitString
public import CslibFrontier.Computability.Streaming.Basic
public import Mathlib.Analysis.SpecialFunctions.BinaryEntropy
public import Papers.arxiv_2404_17502.Strings

import CslibFrontier.Probability.Entropy
import CslibFrontier.Probability.MutualInformation
import CslibFrontier.Probability.PMF.Event
import Mathlib.Analysis.Convex.Jensen
import Mathlib.Data.Fintype.Pi
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Streaming Lower Bounds for LCS and CPM via Augmented Index

Formalizes Section 5 (`LCS and CPM in the Streaming Setting`, lines 536–576) of Gabriel Bathie,
Panagiotis Charalampopoulos, and Tatiana Starikovskaya, *Internal Pattern Matching in Small Space
and Applications* (`arXiv:2404.17502`, CPM 2024) unconditionally on `Cslib.Streaming` and
`Cslib.Probability.PMF`:

* **Theorem 5.1 (`\label{thm:index-lb}`, `augmentedIndex_oneWay_lower_bound`)**:
  unconditional information-theoretic proof (via chain rule, single-bit Fano inequality,
  concavity of `Real.binEntropy`, and Yao averaging) that any randomized one-way protocol for
  **Augmented Index** on `n`-bit strings with error `ε ≤ 1/2` sends `c` bits satisfying
  `(1 - Real.binEntropy ε / Real.log 2) * n ≤ c` (hence `c = Ω(n)` for every `ε < 1/2`).
* **Theorem 5.2 (`\label{thm:lb-lcs}`, `streaming_lcs_space_lower_bound`)**:
  reduction `A = 0^n ++ [$] ++ S`, `B = 0^n ++ [$] ++ S[0..i) ++ [1]` proving
  `lcsLen A B = n + i + 2 ↔ S i = true` (`lcs_reduction_iff`) and unconditional `Ω(n)`-bit
  space lower bound `(1 - Real.binEntropy ε / Real.log 2) * n ≤ b` for any randomized streaming
  algorithm (`Cslib.Streaming.Randomized`) computing `lcsLen`.
* **Theorem 5.3 (`\label{th:streaming-lb-cpm}`, `streaming_cpm_space_lower_bound`)**:
  reduction `A = S ++ [$]`, `B = S ++ [$] ++ S[0..i) ++ [1]` proving
  `IsRotationOcc A B (i + 1) ↔ S i = true` (`cpm_reduction_iff`) and unconditional `Ω(m)`-bit
  space lower bound `(1 - Real.binEntropy ε / Real.log 2) * m ≤ b` for any randomized streaming
  algorithm (`Cslib.Streaming.Randomized`) solving `CPM`.
-/

public section

namespace Papers.arxiv_2404_17502

open Cslib Cslib.Probability.PMF

section AugmentedIndex

/-- Prefix of `S : BitString n` of length `k` (`k ≤ n`). -/
@[expose] def bitPrefix {n : ℕ} (S : BitString n) (k : ℕ) (hk : k ≤ n) : BitString k :=
  fun j => S ⟨j.1, lt_of_lt_of_le j.2 hk⟩

/-- Deterministic one-way communication protocol for **Augmented Index** on `n`-bit strings
with message length `c` bits (`main.tex` lines 543–546). -/
structure OneWayAIProtocol (n c : ℕ) where
  /-- Alice maps her string `S : BitString n` to a `c`-bit message. -/
  alice : BitString n → BitString c
  /-- Bob maps Alice's message, index `i`, and prefix `S[0..i)` to a single-bit guess for `S i`. -/
  bob : BitString c → (i : Fin n) → BitString i.1 → Bool

/-- Predicate that deterministic protocol `π` errs on `(S, i)`. -/
@[expose] def OneWayAIProtocol.errs {n c : ℕ} (π : OneWayAIProtocol n c)
    (S : BitString n) (i : Fin n) : Prop :=
  π.bob (π.alice S) i (bitPrefix S i.1 (le_of_lt i.2)) ≠ S i

theorem OneWayAIProtocol.errs_iff {n c : ℕ} (π : OneWayAIProtocol n c)
    (S : BitString n) (i : Fin n) :
    π.errs S i ↔ π.bob (π.alice S) i (bitPrefix S i.1 (le_of_lt i.2)) ≠ S i :=
  Iff.rfl

instance {n c : ℕ} (π : OneWayAIProtocol n c) (S : BitString n) (i : Fin n) :
    Decidable (π.errs S i) := by
  unfold OneWayAIProtocol.errs; infer_instance

/-- Public-coin randomized one-way protocol for **Augmented Index**: a distribution over
deterministic `OneWayAIProtocol n c`. -/
abbrev RandomizedOneWayAI (n c : ℕ) : Type :=
  PMF (OneWayAIProtocol n c)

/-- Worst-case error probability of a randomized one-way protocol on input `(S, i)`. -/
@[expose] noncomputable def RandomizedOneWayAI.errorProb {n c : ℕ}
    (μ : RandomizedOneWayAI n c) (S : BitString n) (i : Fin n) : ℝ :=
  (μ.toOuterMeasure {π | π.errs S i}).toReal

theorem RandomizedOneWayAI.errorProb_pure_eq_zero {n c : ℕ} (π : OneWayAIProtocol n c)
    (S : BitString n) (i : Fin n) (h : ¬ π.errs S i) :
    RandomizedOneWayAI.errorProb (PMF.pure π) S i = 0 := by
  dsimp only [RandomizedOneWayAI.errorProb]
  simp [PMF.toOuterMeasure_pure_apply, h]

/-- `μ` solves Augmented Index on length-`n` strings with error at most `ε`. -/
@[expose] def RandomizedOneWayAI.Solves {n c : ℕ} (μ : RandomizedOneWayAI n c) (ε : ℝ) : Prop :=
  ∀ (S : BitString n) (i : Fin n), μ.errorProb S i ≤ ε

/-! ### Information-theoretic core lemmas (Chain rule + Single-bit Fano + Concavity) -/

private lemma entropy_pair_eq_add_cond {Ω α β : Type*} [Finite α] [Finite β]
    (ν : PMF Ω) (A : Ω → α) (B : Ω → β) :
    entropy (ν.map fun ω => (A ω, B ω)) =
      entropy (ν.map A) + conditionalEntropy (ν.map fun ω => (A ω, B ω)) := by
  have h1 := mutualInfo_map ν A B
  have h2 := mutualInfo_eq_entropy_map_snd_sub_conditionalEntropy (ν.map fun ω => (A ω, B ω))
  have hsnd : (ν.map fun ω => (A ω, B ω)).map Prod.snd = ν.map B := by
    rw [PMF.map_comp]; rfl
  rw [hsnd] at h2
  linarith

private lemma conditionalEntropy_le_entropy_snd {Ω α β : Type*} [Finite α] [Finite β]
    (ν : PMF Ω) (A : Ω → α) (B : Ω → β) :
    conditionalEntropy (ν.map fun ω => (A ω, B ω)) ≤ entropy (ν.map B) := by
  have h1 := mutualInfo_nonneg (ν.map fun ω => (A ω, B ω))
  have h2 := mutualInfo_eq_entropy_map_snd_sub_conditionalEntropy (ν.map fun ω => (A ω, B ω))
  have hsnd : (ν.map fun ω => (A ω, B ω)).map Prod.snd = ν.map B := by
    rw [PMF.map_comp]; rfl
  rw [hsnd] at h2
  linarith

private lemma entropy_bool_eq_binEntropy (p : PMF Bool) :
    entropy p = Real.binEntropy (p true).toReal / Real.log 2 := by
  rw [entropy_eq_sum, Real.binEntropy_eq_negMulLog_add_negMulLog_one_sub]
  congr 1
  have hsum : (p true).toReal + (p false).toReal = 1 := by
    have h1 := p.tsum_coe
    rw [tsum_fintype, Fintype.sum_bool] at h1
    have hne_t : p true ≠ ⊤ := PMF.apply_ne_top p true
    have hne_f : p false ≠ ⊤ := PMF.apply_ne_top p false
    have h2 := congrArg ENNReal.toReal h1
    rw [ENNReal.toReal_add hne_t hne_f, ENNReal.toReal_one] at h2
    exact h2
  rw [Fintype.sum_bool]
  have hf : (p false).toReal = 1 - (p true).toReal := by linarith
  rw [hf]

/-- Single-bit Fano inequality: if `g : Y → Bool` predicts `B : Ω → Bool` from `Y : Ω → α`,
then `H(B | Y) ≤ binEntropy(Pr[g(Y) ≠ B]) / log 2`. -/
private lemma single_bit_fano {Ω α : Type*} [Finite α]
    (ν : PMF Ω) (Y : Ω → α) (B : Ω → Bool) (g : α → Bool) :
    conditionalEntropy (ν.map fun ω => (Y ω, B ω)) ≤
      Real.binEntropy ((ν.map fun ω => xor (B ω) (g (Y ω))) true).toReal / Real.log 2 := by
  let E : Ω → Bool := fun ω => xor (B ω) (g (Y ω))
  let e : α × Bool → α × Bool := fun p => (p.1, xor p.2 (g p.1))
  have he_inj : Function.Injective e := by
    intro p₁ p₂ h
    dsimp only [e] at h
    have h1 : p₁.1 = p₂.1 := (Prod.mk.inj h).1
    have h2 : xor p₁.2 (g p₁.1) = xor p₂.2 (g p₂.1) := (Prod.mk.inj h).2
    rw [h1] at h2
    have h3 : p₁.2 = p₂.2 := by
      cases b1 : p₁.2 <;> cases b2 : p₂.2 <;> cases g p₂.1 <;> simp_all
    exact Prod.ext h1 h3
  have hent_eq : entropy (ν.map fun ω => (Y ω, E ω)) = entropy (ν.map fun ω => (Y ω, B ω)) :=
    entropy_map_eq_of_comp ν he_inj (fun _ _ => rfl)
  have h1 := entropy_pair_eq_add_cond ν Y B
  have h2 := entropy_pair_eq_add_cond ν Y E
  have hcond_eq : conditionalEntropy (ν.map fun ω => (Y ω, B ω)) =
      conditionalEntropy (ν.map fun ω => (Y ω, E ω)) := by linarith
  rw [hcond_eq]
  exact (conditionalEntropy_le_entropy_snd ν Y E).trans (by rw [entropy_bool_eq_binEntropy])

private lemma card_bitString (k : ℕ) : Fintype.card (BitString k) = 2 ^ k := by
  change Fintype.card (Fin k → Bool) = 2 ^ k
  simp

private lemma entropy_chain_prefixes {n c : ℕ} (f : BitString n → BitString c) :
    ∀ k (hk : k ≤ n),
      entropy ((uniformOfFintype (BitString n)).map fun S => (f S, bitPrefix S k hk)) =
        entropy ((uniformOfFintype (BitString n)).map f) +
        ∑ i : Fin k,
          conditionalEntropy ((uniformOfFintype (BitString n)).map fun S =>
            ((f S, bitPrefix S i.1 (by omega)), S ⟨i.1, lt_of_lt_of_le i.2 hk⟩))
  | 0, _ => by
    simp only [Finset.univ_eq_empty, Finset.sum_empty, add_zero]
    let e : BitString c → BitString c × BitString 0 := fun m => (m, fun j => Fin.elim0 j)
    have he : Function.Injective e := fun a b h => congrArg Prod.fst h
    refine entropy_map_eq_of_comp _ he fun S _ => ?_
    refine Prod.ext rfl ?_
    funext j; exact Fin.elim0 j
  | k + 1, hk => by
    let ν := uniformOfFintype (BitString n)
    have hstep := entropy_pair_eq_add_cond ν
      (fun S => (f S, bitPrefix S k (by omega)))
      (fun S => S ⟨k, by omega⟩)
    let e : (BitString c × BitString k) × Bool → BitString c × BitString (k + 1) :=
      fun p => (p.1.1, fun j => if h : j.1 < k then p.1.2 ⟨j.1, h⟩ else p.2)
    have he : Function.Injective e := by
      intro p₁ p₂ h
      dsimp only [e] at h
      have h1 : p₁.1.1 = p₂.1.1 := (Prod.mk.inj h).1
      have h2 := (Prod.mk.inj h).2
      have hpref : p₁.1.2 = p₂.1.2 := by
        funext j
        have := congrFun h2 ⟨j.1, by omega⟩
        simpa [j.2] using this
      have hbit : p₁.2 = p₂.2 := by
        have := congrFun h2 ⟨k, by omega⟩
        simpa using this
      exact Prod.ext (Prod.ext h1 hpref) hbit
    have heq : entropy (ν.map fun S => (f S, bitPrefix S (k + 1) hk)) =
        entropy (ν.map fun S => ((f S, bitPrefix S k (by omega)), S ⟨k, by omega⟩)) := by
      refine entropy_map_eq_of_comp ν he fun S _ => ?_
      refine Prod.ext rfl ?_
      funext j
      dsimp only [e, bitPrefix]
      split_ifs with hj
      · rfl
      · congr 1; apply Fin.ext; dsimp only; omega
    rw [heq, hstep, entropy_chain_prefixes f k (by omega), Fin.sum_univ_castSucc, add_assoc]
    rfl

/-- Deterministic average-error lower bound for Augmented Index (`main.tex` Theorem 5.1):
if a deterministic `c`-bit one-way protocol has average error at most `ε ≤ 1/2` under the uniform
distribution on `(S, i) ∈ BitString n × Fin n`, then
`(1 - Real.binEntropy ε / Real.log 2) * n ≤ c`. -/
theorem augmentedIndex_det_avg_lower_bound {n c : ℕ} (π : OneWayAIProtocol n c) {ε : ℝ}
    (hε_hi : ε ≤ 2⁻¹)
    (havg : (∑ S : BitString n, ∑ i : Fin n, if π.errs S i then (1 : ℝ) else 0) ≤
      ε * (Fintype.card (BitString n) * n)) :
    (1 - Real.binEntropy ε / Real.log 2) * (n : ℝ) ≤ (c : ℝ) := by
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · simp
  let ν := uniformOfFintype (BitString n)
  have hlog2_pos : (0 : ℝ) < Real.log 2 := Real.log_pos (by norm_num)
  -- Total entropy of (f S, S) is n
  have htotal : entropy (ν.map fun S => (π.alice S, bitPrefix S n le_rfl)) = (n : ℝ) := by
    let e : BitString n → BitString c × BitString n := fun S => (π.alice S, S)
    have he : Function.Injective e := fun a b h => congrArg Prod.snd h
    have h1 : entropy (ν.map fun S => (π.alice S, bitPrefix S n le_rfl)) = entropy (ν.map id) := by
      refine entropy_map_eq_of_comp ν he fun S _ => ?_
      refine Prod.ext rfl ?_
      funext j; rfl
    rw [h1, PMF.map_id, entropy_uniform, card_bitString, Nat.cast_pow, Nat.cast_ofNat,
      Real.logb_pow, Real.logb_self_eq_one (by norm_num), mul_one]
  -- Message entropy is at most c
  have hmsg : entropy (ν.map π.alice) ≤ (c : ℝ) := by
    calc entropy (ν.map π.alice) ≤ Real.logb 2 (Fintype.card (BitString c)) :=
          entropy_le_log_card _
      _ = (c : ℝ) := by
          rw [card_bitString, Nat.cast_pow, Nat.cast_ofNat, Real.logb_pow,
            Real.logb_self_eq_one (by norm_num), mul_one]
  -- Chain rule
  have hchain := entropy_chain_prefixes π.alice n le_rfl
  rw [htotal] at hchain
  -- Per-coordinate error probability e_i
  let errProb : Fin n → ℝ := fun i =>
    ((ν.map fun S => xor (S i) (π.bob (π.alice S) i (bitPrefix S i.1 (le_of_lt i.2)))) true).toReal
  have herrProb_eq : ∀ i : Fin n, errProb i =
      (∑ S : BitString n, if π.errs S i then (1 : ℝ) else 0) /
        (Fintype.card (BitString n) : ℝ) := by
    intro i
    dsimp only [errProb]
    rw [PMF.map_apply, tsum_fintype]
    refine (congrArg ENNReal.toReal
      (show _ = ∑ S : BitString n, if π.errs S i then ν S else 0 from
        Finset.sum_congr rfl fun S _ => by
          have hiff : (true = xor (S i) (π.bob (π.alice S) i (bitPrefix S i.1 (le_of_lt i.2)))) ↔
              π.errs S i := by
            dsimp only [OneWayAIProtocol.errs]
            cases S i <;> cases π.bob (π.alice S) i (bitPrefix S i.1 (le_of_lt i.2)) <;> simp
          by_cases h : π.errs S i
          · rw [ite_eq_left (hiff.mpr h), ite_eq_left h]
          · rw [ite_eq_right (mt hiff.mp h), ite_eq_right h])).trans ?_
    rw [ENNReal.toReal_sum (fun S _ => by split_ifs <;> simp [PMF.apply_ne_top])]
    rw [Finset.sum_div]
    refine Finset.sum_congr rfl fun S _ => ?_
    split_ifs
    · simp [ν, uniformOfFintype_apply, ENNReal.toReal_inv, one_div]
    · simp
  have herrProb_mem : ∀ i : Fin n, errProb i ∈ Set.Icc (0 : ℝ) 1 := by
    intro i
    refine ⟨ENNReal.toReal_nonneg, ?_⟩
    have hle : (ν.map fun S => xor (S i)
        (π.bob (π.alice S) i (bitPrefix S i.1 (le_of_lt i.2)))) true ≤ 1 := PMF.coe_le_one _ _
    exact ENNReal.toReal_le_of_le_ofReal zero_le_one (by simpa using hle)
  -- Apply single-bit Fano to each coordinate
  have hsum_cond :
      (∑ i : Fin n, conditionalEntropy (ν.map fun S =>
        ((π.alice S, bitPrefix S i.1 (le_of_lt i.2)), S i))) ≤
      (∑ i : Fin n, Real.binEntropy (errProb i)) / Real.log 2 := by
    rw [Finset.sum_div]
    refine Finset.sum_le_sum fun i _ => ?_
    exact single_bit_fano ν
      (fun S => (π.alice S, bitPrefix S i.1 (le_of_lt i.2)))
      (fun S => S i)
      (fun p => π.bob p.1 i p.2)
  -- Jensen's inequality on Real.binEntropy
  have hnR : (0 : ℝ) < (n : ℝ) := by positivity
  let avgErr : ℝ := (∑ i : Fin n, errProb i) / (n : ℝ)
  have havg_nonneg : 0 ≤ avgErr := by
    apply div_nonneg (Finset.sum_nonneg fun i _ => (herrProb_mem i).1) (le_of_lt hnR)
  have havg_le_ε : avgErr ≤ ε := by
    have hsum_err : ∑ i : Fin n, errProb i =
        (∑ S : BitString n, ∑ i : Fin n, if π.errs S i then (1 : ℝ) else 0) /
          (Fintype.card (BitString n) : ℝ) := by
      rw [Finset.sum_comm, Finset.sum_div]
      exact Finset.sum_congr rfl fun i _ => herrProb_eq i
    have hcard_pos : (0 : ℝ) < (Fintype.card (BitString n) : ℝ) := by positivity
    dsimp only [avgErr]
    rw [hsum_err, div_div, div_le_iff₀ (mul_pos hcard_pos hnR)]
    linarith
  have hjensen : (∑ i : Fin n, Real.binEntropy (errProb i)) / (n : ℝ) ≤
      Real.binEntropy avgErr := by
    have hconc : ConcaveOn ℝ (Set.Icc (0 : ℝ) 1) Real.binEntropy :=
      Real.strictConcave_binEntropy.concaveOn
    have h := hconc.le_map_sum (t := Finset.univ) (w := fun _ : Fin n => (1 : ℝ) / (n : ℝ))
      (p := errProb)
      (fun _ _ => by positivity)
      (by simp [hnR.ne'])
      (fun i _ => herrProb_mem i)
    have hlhs : ∑ i : Fin n, ((1 : ℝ) / (n : ℝ)) • Real.binEntropy (errProb i) =
        (∑ i : Fin n, Real.binEntropy (errProb i)) / (n : ℝ) := by
      simp only [smul_eq_mul, ← Finset.mul_sum, div_eq_inv_mul, mul_one]
    have hrhs : ∑ i : Fin n, ((1 : ℝ) / (n : ℝ)) • errProb i = avgErr := by
      dsimp only [avgErr]
      simp only [smul_eq_mul, ← Finset.mul_sum, div_eq_inv_mul, mul_one]
    rw [hlhs, hrhs] at h
    exact h
  have hmono : Real.binEntropy avgErr ≤ Real.binEntropy ε := by
    by_cases heq : avgErr = ε
    · rw [heq]
    · exact le_of_lt (Real.binEntropy_strictMonoOn
        ⟨havg_nonneg, havg_le_ε.trans hε_hi⟩ ⟨havg_nonneg.trans havg_le_ε, hε_hi⟩
        (lt_of_le_of_ne havg_le_ε heq))
  have hsum_bin : (∑ i : Fin n, Real.binEntropy (errProb i)) ≤ (n : ℝ) * Real.binEntropy ε := by
    have h1 : (∑ i : Fin n, Real.binEntropy (errProb i)) / (n : ℝ) ≤ Real.binEntropy ε :=
      hjensen.trans hmono
    exact (div_le_iff₀ hnR).mp h1 |> fun h => by linarith
  have hcond_le :
      (∑ i : Fin n, conditionalEntropy (ν.map fun S =>
        ((π.alice S, bitPrefix S i.1 (le_of_lt i.2)), S i))) ≤
      (n : ℝ) * (Real.binEntropy ε / Real.log 2) := by
    calc _ ≤ (∑ i : Fin n, Real.binEntropy (errProb i)) / Real.log 2 := hsum_cond
      _ ≤ ((n : ℝ) * Real.binEntropy ε) / Real.log 2 :=
          div_le_div_of_nonneg_right hsum_bin (le_of_lt hlog2_pos)
      _ = (n : ℝ) * (Real.binEntropy ε / Real.log 2) := by ring
  linarith

/-- **Theorem 5.1 (`\label{thm:index-lb}`, randomized one-way lower bound for Augmented Index)**:
any public-coin randomized one-way protocol solving Augmented Index on `n`-bit strings with
error at most `ε ≤ 1/2` must send `c` bits satisfying
`(1 - Real.binEntropy ε / Real.log 2) * n ≤ c` (in particular, `c = Ω(n)` for every `ε < 1/2`). -/
theorem augmentedIndex_oneWay_lower_bound {n c : ℕ} {μ : RandomizedOneWayAI n c} {ε : ℝ}
    (hε_hi : ε ≤ 2⁻¹) (hsolves : μ.Solves ε) :
    (1 - Real.binEntropy ε / Real.log 2) * (n : ℝ) ≤ (c : ℝ) := by
  -- Yao averaging: find a deterministic protocol in μ.support with average error ≤ ε
  have hex_det : ∃ π : OneWayAIProtocol n c,
      (∑ S : BitString n, ∑ i : Fin n, if π.errs S i then (1 : ℝ) else 0) ≤
        ε * (Fintype.card (BitString n) * n) := by
    -- Express each point's error as a tsum over π
    let errCnt : OneWayAIProtocol n c → ℝ := fun π =>
      ∑ S : BitString n, ∑ i : Fin n, if π.errs S i then (1 : ℝ) else 0
    have herr_nonneg : ∀ π, 0 ≤ errCnt π := fun π =>
      Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => by split_ifs <;> norm_num
    have hμ_summ : Summable fun π : OneWayAIProtocol n c => (μ π).toReal :=
      ENNReal.summable_toReal (by rw [μ.tsum_coe]; exact ENNReal.one_ne_top)
    have hpt_eq : ∀ (S : BitString n) (i : Fin n),
        ∑' π : OneWayAIProtocol n c, (μ π).toReal * (if π.errs S i then (1 : ℝ) else 0) =
          μ.errorProb S i := by
      intro S i
      dsimp only [RandomizedOneWayAI.errorProb]
      rw [toOuterMeasure_eq_tsum_mul_indicator]
      rw [ENNReal.tsum_toReal_eq (fun π => ENNReal.mul_ne_top (PMF.apply_ne_top μ π) (by
        by_cases h : π.errs S i <;> simp [Set.indicator, h]))]
      refine tsum_congr fun π => ?_
      by_cases h : π.errs S i
      · simp [Set.indicator, h]
      · simp [Set.indicator, h]
    have hsumm_term : ∀ (S : BitString n) (i : Fin n),
        Summable fun π : OneWayAIProtocol n c =>
          (μ π).toReal * (if π.errs S i then (1 : ℝ) else 0) := by
      intro S i
      refine Summable.of_nonneg_of_le
        (fun π => mul_nonneg ENNReal.toReal_nonneg (by split_ifs <;> norm_num))
        (fun π => by
          split_ifs
          · simp
          · simp)
        hμ_summ
    have htsum_le : ∑' π : OneWayAIProtocol n c, (μ π).toReal * errCnt π ≤
        ε * (Fintype.card (BitString n) * n) := by
      have hswap : ∑' π : OneWayAIProtocol n c, (μ π).toReal * errCnt π =
          ∑ S : BitString n, ∑ i : Fin n,
            ∑' π : OneWayAIProtocol n c, (μ π).toReal * (if π.errs S i then (1 : ℝ) else 0) := by
        simp_rw [errCnt, Finset.mul_sum]
        rw [Summable.tsum_finsetSum (fun S _ =>
          summable_sum fun i _ => hsumm_term S i)]
        refine Finset.sum_congr rfl fun S _ => ?_
        exact Summable.tsum_finsetSum (fun i _ => hsumm_term S i)
      rw [hswap]
      calc ∑ S : BitString n, ∑ i : Fin n,
              ∑' π : OneWayAIProtocol n c, (μ π).toReal * (if π.errs S i then (1 : ℝ) else 0)
          = ∑ S : BitString n, ∑ i : Fin n, μ.errorProb S i := by
              refine Finset.sum_congr rfl fun S _ => Finset.sum_congr rfl fun i _ => hpt_eq S i
        _ ≤ ∑ _S : BitString n, ∑ _i : Fin n, ε :=
              Finset.sum_le_sum fun S _ => Finset.sum_le_sum fun i _ => hsolves S i
        _ = ε * (Fintype.card (BitString n) * n) := by
              simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
              ring
    by_contra hall
    push Not at hall
    obtain ⟨π₀, hπ₀⟩ := μ.support_nonempty
    have hπ₀_pos : 0 < (μ π₀).toReal :=
      ENNReal.toReal_pos ((PMF.mem_support_iff μ π₀).mp hπ₀) (PMF.apply_ne_top μ π₀)
    have hsumm_lhs : Summable fun π : OneWayAIProtocol n c =>
        (μ π).toReal * (ε * (Fintype.card (BitString n) * n)) :=
      hμ_summ.mul_right _
    have hsumm_rhs : Summable fun π : OneWayAIProtocol n c => (μ π).toReal * errCnt π := by
      simp_rw [errCnt, Finset.mul_sum]
      exact summable_sum fun S _ => summable_sum fun i _ => hsumm_term S i
    have hlt : ∑' π : OneWayAIProtocol n c, (μ π).toReal * (ε * (Fintype.card (BitString n) * n)) <
        ∑' π : OneWayAIProtocol n c, (μ π).toReal * errCnt π := by
      refine Summable.tsum_lt_tsum (i := π₀) ?_ ?_ hsumm_lhs hsumm_rhs
      · intro π
        exact mul_le_mul_of_nonneg_left (le_of_lt (hall π)) ENNReal.toReal_nonneg
      · exact mul_lt_mul_of_pos_left (hall π₀) hπ₀_pos
    have hconst : ∑' π : OneWayAIProtocol n c,
        (μ π).toReal * (ε * (Fintype.card (BitString n) * n)) =
        ε * (Fintype.card (BitString n) * n) := by
      rw [tsum_mul_right]
      have h1 : ∑' π : OneWayAIProtocol n c, (μ π).toReal = 1 := by
        rw [← ENNReal.tsum_toReal_eq (fun π => PMF.apply_ne_top μ π), μ.tsum_coe,
          ENNReal.toReal_one]
      rw [h1, one_mul]
    linarith
  obtain ⟨π, hπ⟩ := hex_det
  exact augmentedIndex_det_avg_lower_bound π hε_hi hπ

end AugmentedIndex

section StreamingReductions

/-! ### Alphabet encoding `{0, 1, $}` as `Fin 3` (`0 = 0`, `1 = 1`, `2 = $`) -/

/-- Encode a single boolean bit into `Fin 3`: `false ↦ 0`, `true ↦ 1` (`2` is the sentinel `$`). -/
@[expose] def bitToFin3 (b : Bool) : Fin 3 :=
  if b then 1 else 0

/-- Encode a `BitString n` as a list over `Fin 3` avoiding the sentinel `2`. -/
@[expose] def encodeBits {n : ℕ} (S : BitString n) : List (Fin 3) :=
  (List.ofFn S).map bitToFin3

theorem encodeBits_length {n : ℕ} (S : BitString n) : (encodeBits S).length = n := by
  simp [encodeBits]

theorem encodeBits_getElem? {n : ℕ} (S : BitString n) (j : ℕ) :
    (encodeBits S)[j]? = if h : j < n then some (bitToFin3 (S ⟨j, h⟩)) else none := by
  by_cases h : j < n
  · rw [dite_eq_left h, encodeBits, List.getElem?_map, List.getElem?_ofFn, dite_eq_left h]
    rfl
  · rw [dite_eq_right h, List.getElem?_eq_none (by rw [encodeBits_length]; omega)]

theorem encodeBits_ne_two {n : ℕ} (S : BitString n) {x : Fin 3} (hx : x ∈ encodeBits S) :
    x ≠ (2 : Fin 3) := by
  obtain ⟨b, _, rfl⟩ := List.mem_map.mp hx
  cases b <;> decide

/-- First string `A = 0^n ++ [$] ++ S` in the LCS reduction (`main.tex` line 557). -/
@[expose] def lcsStrA {n : ℕ} (S : BitString n) : List (Fin 3) :=
  List.replicate n (0 : Fin 3) ++ [(2 : Fin 3)] ++ encodeBits S

/-- Second string `B = 0^n ++ [$] ++ S[0..i) ++ [1]` in the LCS reduction (`main.tex` line 557). -/
@[expose] def lcsStrB {n : ℕ} (i : Fin n) (pref : BitString i.1) : List (Fin 3) :=
  List.replicate n (0 : Fin 3) ++ [(2 : Fin 3)] ++ encodeBits pref ++ [(1 : Fin 3)]

theorem lcsStrA_length {n : ℕ} (S : BitString n) : (lcsStrA S).length = 2 * n + 1 := by
  simp [lcsStrA, encodeBits_length]; omega

theorem lcsStrB_length {n : ℕ} (i : Fin n) (pref : BitString i.1) :
    (lcsStrB i pref).length = n + i.1 + 2 := by
  simp [lcsStrB, encodeBits_length]; omega

private lemma lcsStrA_getElem?_eq_two {n : ℕ} (S : BitString n) {p : ℕ} :
    (lcsStrA S)[p]? = some (2 : Fin 3) ↔ p = n := by
  rw [lcsStrA, List.append_assoc]
  constructor
  · intro h
    by_cases h1 : p < n
    · rw [List.getElem?_append_left (by simp [h1]), List.getElem?_replicate, ite_eq_left h1] at h
      exact absurd (Option.some.inj h) (by decide)
    · by_cases h2 : p = n
      · exact h2
      · rw [List.getElem?_append_right (by simp; omega)] at h
        have hsub : p - (List.replicate n (0 : Fin 3)).length = (p - n - 1) + 1 := by
          rw [List.length_replicate]; omega
        rw [List.singleton_append, hsub, List.getElem?_cons_succ] at h
        have hmem : (2 : Fin 3) ∈ encodeBits S := List.mem_of_getElem? h
        exact absurd rfl (encodeBits_ne_two S hmem)
  · rintro rfl
    rw [List.getElem?_append_right (by simp), List.length_replicate, Nat.sub_self]
    rfl

private lemma lcsStrB_getElem?_eq_two {n : ℕ} (i : Fin n) (pref : BitString i.1) {p : ℕ} :
    (lcsStrB i pref)[p]? = some (2 : Fin 3) ↔ p = n := by
  rw [lcsStrB, List.append_assoc, List.append_assoc]
  constructor
  · intro h
    by_cases h1 : p < n
    · rw [List.getElem?_append_left (by simp [h1]), List.getElem?_replicate, ite_eq_left h1] at h
      exact absurd (Option.some.inj h) (by decide)
    · by_cases h2 : p = n
      · exact h2
      · rw [List.getElem?_append_right (by simp; omega)] at h
        have hsub : p - (List.replicate n (0 : Fin 3)).length = (p - n - 1) + 1 := by
          rw [List.length_replicate]; omega
        rw [List.singleton_append, hsub, List.getElem?_cons_succ] at h
        have hmem : (2 : Fin 3) ∈ encodeBits pref ++ [(1 : Fin 3)] := List.mem_of_getElem? h
        rcases List.mem_append.mp hmem with hmem' | hmem'
        · exact absurd rfl (encodeBits_ne_two pref hmem')
        · rw [List.mem_singleton] at hmem'
          exact absurd hmem' (by decide)
  · rintro rfl
    rw [List.getElem?_append_right (by simp), List.length_replicate, Nat.sub_self]
    rfl

/-- **Theorem 5.2 core reduction (`main.tex` line 558)**:
for `A = 0^n ++ [$] ++ S` and `B = 0^n ++ [$] ++ S[0..i) ++ [1]`,
`lcsLen A B = n + i + 2` (i.e., `B` occurs in `A`) if and only if `S i = true`. -/
theorem lcs_reduction_iff {n : ℕ} (S : BitString n) (i : Fin n) :
    lcsLen (lcsStrA S) (lcsStrB i (bitPrefix S i.1 (le_of_lt i.2))) = n + i.1 + 2 ↔
      S i = true := by
  let A := lcsStrA S
  let B := lcsStrB i (bitPrefix S i.1 (le_of_lt i.2))
  have hAlen : A.length = 2 * n + 1 := lcsStrA_length S
  have hBlen : B.length = n + i.1 + 2 := lcsStrB_length i _
  have hle_B : lcsLen A B ≤ B.length := lcsLen_le_right A B
  constructor
  · intro hlcs
    have hcomm : HasCommonSubstring A B (n + i.1 + 2) := by
      rw [← hlcs]; exact hasCommonSubstring_lcsLen A B
    obtain ⟨u, hulen, huA, huB⟩ := hcomm
    obtain ⟨p, hp, hpslice⟩ := isInfix_iff_exists_occursAt.mp huA
    obtain ⟨q, hq, hqslice⟩ := isInfix_iff_exists_occursAt.mp huB
    have hslice : slice A p (p + (n + i.1 + 2)) = slice B q (q + (n + i.1 + 2)) := by
      rw [← hulen, hpslice, hqslice]
    have hq0 : q = 0 := by omega
    subst hq0
    have hget_two := congrArg (fun l => l[n]?) hslice
    rw [slice_getElem?, slice_getElem?, ite_eq_left (by omega), ite_eq_left (by omega),
      Nat.zero_add] at hget_two
    have hB_two : B[n]? = some (2 : Fin 3) := (lcsStrB_getElem?_eq_two i _).mpr rfl
    rw [hB_two] at hget_two
    have hp0 : p = 0 := by
      have := (lcsStrA_getElem?_eq_two S).mp hget_two
      omega
    subst hp0
    have hget_last := congrArg (fun l => l[n + i.1 + 1]?) hslice
    rw [slice_getElem?, slice_getElem?, ite_eq_left (by omega), ite_eq_left (by omega),
      Nat.zero_add] at hget_last
    have hB_last : B[n + i.1 + 1]? = some (1 : Fin 3) := by
      dsimp only [B, lcsStrB]
      rw [List.getElem?_append_right (by simp [encodeBits_length]; omega)]
      have hidx : n + i.1 + 1 - (List.replicate n (0 : Fin 3) ++ [(2 : Fin 3)] ++
          encodeBits (bitPrefix S i.1 (le_of_lt i.2))).length = 0 := by
        simp [encodeBits_length]
      rw [hidx]; rfl
    have hA_last : A[n + i.1 + 1]? = some (bitToFin3 (S i)) := by
      dsimp only [A, lcsStrA]
      rw [List.getElem?_append_right (by simp)]
      have hidx : n + i.1 + 1 - (List.replicate n (0 : Fin 3) ++ [(2 : Fin 3)]).length = i.1 := by
        simp
      rw [hidx, encodeBits_getElem?, dite_eq_left i.2]
    rw [hA_last, hB_last] at hget_last
    have hbit := Option.some.inj hget_last
    cases hSi : S i
    · rw [hSi] at hbit; exact absurd hbit (by decide)
    · rfl
  · intro hSi
    have hslice_eq : slice A 0 (n + i.1 + 2) = slice B 0 (n + i.1 + 2) := by
      apply slice_eq_of_getElem? (by omega)
      intro k hk
      simp only [Nat.zero_add]
      by_cases h1 : k < n
      · dsimp only [A, B, lcsStrA, lcsStrB]
        rw [List.append_assoc, List.getElem?_append_left (by simp [h1]),
          List.append_assoc, List.append_assoc, List.getElem?_append_left (by simp [h1])]
      · by_cases h2 : k = n
        · subst h2
          rw [(lcsStrA_getElem?_eq_two S).mpr rfl, (lcsStrB_getElem?_eq_two i _).mpr rfl]
        · by_cases h3 : k < n + i.1 + 1
          · dsimp only [A, B, lcsStrA, lcsStrB]
            rw [List.getElem?_append_right (by simp; omega)]
            rw [List.getElem?_append_left (by simp [encodeBits_length]; omega)]
            rw [List.getElem?_append_right (by simp; omega)]
            have hidx : k - (List.replicate n (0 : Fin 3) ++ [(2 : Fin 3)]).length = k - n - 1 := by
              simp; omega
            rw [hidx, encodeBits_getElem?, encodeBits_getElem?,
              dite_eq_left (by omega), dite_eq_left (by omega)]
            rfl
          · have hk_eq : k = n + i.1 + 1 := by omega
            subst hk_eq
            dsimp only [A, B, lcsStrA, lcsStrB]
            rw [List.getElem?_append_right (by simp)]
            rw [List.getElem?_append_right (by simp [encodeBits_length]; omega)]
            have hidxA : n + i.1 + 1 - (List.replicate n (0 : Fin 3) ++ [(2 : Fin 3)]).length =
                i.1 := by simp
            have hidxB : n + i.1 + 1 - (List.replicate n (0 : Fin 3) ++ [(2 : Fin 3)] ++
                encodeBits (bitPrefix S i.1 (le_of_lt i.2))).length = 0 := by
              simp [encodeBits_length]
            rw [hidxA, hidxB, encodeBits_getElem?, dite_eq_left i.2, hSi]
            rfl
    have hcomm : HasCommonSubstring A B (n + i.1 + 2) :=
      ⟨slice A 0 (n + i.1 + 2), by rw [slice_length A (by omega)]; omega,
        slice_isInfix A 0 (n + i.1 + 2), by rw [hslice_eq]; exact slice_isInfix B 0 (n + i.1 + 2)⟩
    have hge : n + i.1 + 2 ≤ lcsLen A B := le_lcsLen_of_hasCommonSubstring hcomm
    change lcsLen A B = n + i.1 + 2
    omega

/-- **Theorem 5.2 (`\label{thm:lb-lcs}`, linear space lower bound for streaming LCS)**:
any randomized streaming algorithm (`Cslib.Streaming.Randomized`) on streams `A ++ B` over
`Fin 3` (with `|A| = 2 * n + 1` and `|B| ≤ 2 * n + 1`, total stream length `≤ 4 * n + 2`) that
outputs `lcsLen A B` with error at most `ε ≤ 1/2` using `b` bits of space must satisfy
`(1 - Real.binEntropy ε / Real.log 2) * n ≤ b` (hence `b = Ω(N)` for strings of length `N`). -/
theorem streaming_lcs_space_lower_bound {σ : Type*} {n b : ℕ} {ε : ℝ}
    (μ : Cslib.Streaming.Randomized σ (Fin 3) ℕ)
    (hε_hi : ε ≤ 2⁻¹)
    (hspace : μ.SpaceLE (2 * n + 1) b)
    (hsolves : ∀ (A B : List (Fin 3)), A.length = 2 * n + 1 → B.length ≤ 2 * n + 1 →
      μ.errorProb (fun s ans => s = A ++ B → ans = lcsLen A B) (A ++ B) ≤ ε) :
    (1 - Real.binEntropy ε / Real.log 2) * (n : ℝ) ≤ (b : ℝ) := by
  classical
  -- Convert each deterministic streaming algorithm A ∈ μ.support to a b-bit one-way AI protocol
  let toProto : Cslib.Streaming.Algorithm σ (Fin 3) ℕ → OneWayAIProtocol n b := fun alg =>
    if h : alg.SpaceLE (2 * n + 1) b then
      let enc : σ → BitString b := h.choose
      let dec : BitString b → σ := fun msg =>
        if hm : ∃ q ∈ alg.reachable (2 * n + 1), enc q = msg then hm.choose else alg.init
      { alice := fun S => enc (alg.state (lcsStrA S))
        bob := fun msg i pref =>
          decide (alg.output (alg.stateFrom (dec msg) (lcsStrB i pref)) = n + i.1 + 2) }
    else
      { alice := fun _ => fun _ => false
        bob := fun _ _ _ => false }
  have hproto_correct : ∀ alg ∈ μ.support, ∀ (S : BitString n) (i : Fin n),
      alg.run (lcsStrA S ++ lcsStrB i (bitPrefix S i.1 (le_of_lt i.2))) =
        lcsLen (lcsStrA S) (lcsStrB i (bitPrefix S i.1 (le_of_lt i.2))) →
      ¬ (toProto alg).errs S i := by
    intro alg halg S i hrun
    have hsp : alg.SpaceLE (2 * n + 1) b := hspace alg halg
    let enc := hsp.choose
    have henc_inj : Set.InjOn enc (alg.reachable (2 * n + 1)) := hsp.choose_spec
    have hreach : alg.state (lcsStrA S) ∈ alg.reachable (2 * n + 1) :=
      alg.state_mem_reachable (by rw [lcsStrA_length])
    have hex : ∃ q ∈ alg.reachable (2 * n + 1), enc q = enc (alg.state (lcsStrA S)) :=
      ⟨alg.state (lcsStrA S), hreach, rfl⟩
    have hdec_eq : hex.choose = alg.state (lcsStrA S) :=
      henc_inj hex.choose_spec.1 hreach hex.choose_spec.2
    have hdec_val : (if hm : ∃ q ∈ alg.reachable (2 * n + 1),
          hsp.choose q = hsp.choose (alg.state (lcsStrA S)) then
        hm.choose else alg.init) = alg.state (lcsStrA S) := by
      rw [dite_eq_left hex]
      exact hdec_eq
    dsimp only [OneWayAIProtocol.errs, toProto]
    rw [dite_eq_left hsp]
    dsimp only
    simp only [hdec_val]
    have hrun' : alg.output (alg.stateFrom (alg.state (lcsStrA S))
        (lcsStrB i (bitPrefix S i.1 (le_of_lt i.2)))) =
        lcsLen (lcsStrA S) (lcsStrB i (bitPrefix S i.1 (le_of_lt i.2))) := by
      simpa only [Cslib.Streaming.Algorithm.run, Cslib.Streaming.Algorithm.state_append] using hrun
    rw [hrun']
    have hiff := lcs_reduction_iff S i
    cases hSi : S i
    · simp [hiff, hSi]
    · simp [hiff, hSi]
  let ν : RandomizedOneWayAI n b := μ.map toProto
  have hν_solves : ν.Solves ε := by
    intro S i
    let A := lcsStrA S
    let B := lcsStrB i (bitPrefix S i.1 (le_of_lt i.2))
    have hA_eq : A.length = 2 * n + 1 := lcsStrA_length S
    have hB_le : B.length ≤ 2 * n + 1 := by rw [lcsStrB_length]; omega
    have hbound := hsolves A B hA_eq hB_le
    dsimp only [RandomizedOneWayAI.errorProb, Cslib.Streaming.Randomized.errorProb] at hbound ⊢
    refine (ENNReal.toReal_mono (toOuterMeasure_ne_top μ _) ?_).trans hbound
    rw [PMF.toOuterMeasure_map_apply]
    -- Compare via toOuterMeasure monotonicity on μ.support
    rw [toOuterMeasure_eq_tsum_mul_indicator, toOuterMeasure_eq_tsum_mul_indicator]
    refine tsum_le_tsum fun alg => ?_
    by_cases halg : alg ∈ μ.support
    · by_cases herr : (toProto alg).errs S i
      · have hfail : alg.run (A ++ B) ≠ lcsLen A B := fun hok =>
          hproto_correct alg halg S i hok herr
        simp [Set.indicator, herr, hfail]
      · simp [Set.indicator, herr]
    · have h0 : μ alg = 0 := by
        by_contra hne
        exact halg ((PMF.mem_support_iff μ alg).mpr hne)
      simp [h0]
  exact augmentedIndex_oneWay_lower_bound hε_hi hν_solves

/-- Pattern `A = S ++ [$]` in the CPM reduction (`main.tex` line 569). -/
@[expose] def cpmStrA {m : ℕ} (S : BitString m) : List (Fin 3) :=
  encodeBits S ++ [(2 : Fin 3)]

/-- Text `B = S ++ [$] ++ S[0..i) ++ [1]` in the CPM reduction (`main.tex` line 569). -/
@[expose] def cpmStrB {m : ℕ} (S : BitString m) (i : Fin m) : List (Fin 3) :=
  encodeBits S ++ [(2 : Fin 3)] ++ encodeBits (bitPrefix S i.1 (le_of_lt i.2)) ++ [(1 : Fin 3)]

theorem cpmStrA_length {m : ℕ} (S : BitString m) : (cpmStrA S).length = m + 1 := by
  simp [cpmStrA, encodeBits_length]

theorem cpmStrB_length {m : ℕ} (S : BitString m) (i : Fin m) :
    (cpmStrB S i).length = m + i.1 + 2 := by
  simp [cpmStrB, encodeBits_length]; omega

/-- **Theorem 5.3 core reduction (`main.tex` line 570)**:
for `A = S ++ [$]` (length `m + 1`) and `B = S ++ [$] ++ S[0..i) ++ [1]` (length `m + i + 2`),
`B` ends with an occurrence of a rotation of `A` (i.e., `IsRotationOcc A B (i + 1)`) if and
only if `S i = true`. -/
theorem cpm_reduction_iff {m : ℕ} (S : BitString m) (i : Fin m) :
    IsRotationOcc (cpmStrA S) (cpmStrB S i) (i.1 + 1) ↔ S i = true := by
  let A := cpmStrA S
  let B := cpmStrB S i
  have hAlen : A.length = m + 1 := cpmStrA_length S
  have hBlen : B.length = m + i.1 + 2 := cpmStrB_length S i
  constructor
  · rintro ⟨Δ, hΔ, _, hocc⟩
    -- Compare the unique position of sentinel `2` inside `A.rotate Δ` and `slice B (i+1) (m+i+2)`
    have hA_two : ∀ k, A[k]? = some (2 : Fin 3) ↔ k = m := by
      intro k
      dsimp only [A, cpmStrA]
      constructor
      · intro h
        by_cases hk : k < m
        · rw [List.getElem?_append_left (by rw [encodeBits_length]; exact hk)] at h
          exact absurd rfl (encodeBits_ne_two S (List.mem_of_getElem? h))
        · rw [List.getElem?_append_right (by rw [encodeBits_length]; omega),
            encodeBits_length] at h
          cases hk' : k - m with
          | zero => omega
          | succ r => rw [hk'] at h; simp at h
      · rintro rfl
        rw [List.getElem?_append_right (by rw [encodeBits_length]), encodeBits_length,
          Nat.sub_self]; rfl
    have hrot_len : (A.rotate Δ).length = m + 1 := by rw [List.length_rotate, hAlen]
    have hocc_eq : slice B (i.1 + 1) (i.1 + 1 + (m + 1)) = A.rotate Δ := by
      have h2 := hocc.2
      change slice B (i.1 + 1) (i.1 + 1 + (A.rotate Δ).length) = A.rotate Δ at h2
      rwa [hrot_len] at h2
    -- Position m - i.1 - 1 in slice B (i.1 + 1) (i.1 + 1 + (m + 1)) is B[m] = 2!
    have hget_two := congrArg (fun l => l[m - (i.1 + 1)]?) hocc_eq
    rw [slice_getElem?, ite_eq_left (by omega)] at hget_two
    have hidx_m : i.1 + 1 + (m - (i.1 + 1)) = m := by omega
    rw [hidx_m] at hget_two
    have hBm : B[m]? = some (2 : Fin 3) := by
      dsimp only [B, cpmStrB]
      rw [List.append_assoc, List.append_assoc,
        List.getElem?_append_right (by rw [encodeBits_length]),
        encodeBits_length, Nat.sub_self]
      rfl
    rw [hBm] at hget_two
    -- In A.rotate Δ, element at pos k is A[(k + Δ) % (m + 1)]
    have hrot_get : ∀ k < m + 1, (A.rotate Δ)[k]? = A[(k + Δ) % (m + 1)]? := by
      intro k hk
      rw [List.getElem?_eq_getElem (by rw [hrot_len]; exact hk),
        List.getElem?_eq_getElem (by rw [hAlen]; exact Nat.mod_lt _ (by omega)),
        List.getElem_rotate]
      simp only [hAlen]
    rw [hrot_get (m - (i.1 + 1)) (by omega)] at hget_two
    have hmod_eq : (m - (i.1 + 1) + Δ) % (m + 1) = m := (hA_two _).mp hget_two.symm
    have hΔ_le : Δ ≤ m + 1 := by
      change Δ ≤ A.length at hΔ
      omega
    have hΔ_eq : Δ = i.1 + 1 := by
      have h2 := Nat.mod_eq_of_lt (a := m - (i.1 + 1) + Δ) (b := m + 1)
      by_cases hlt : m - (i.1 + 1) + Δ < m + 1
      · have := h2 hlt; omega
      · have hsub : (m - (i.1 + 1) + Δ) % (m + 1) = m - (i.1 + 1) + Δ - (m + 1) := by
          rw [Nat.mod_eq_sub_mod (by omega), Nat.mod_eq_of_lt (by omega)]
        omega
    subst hΔ_eq
    -- Now check the last character at index m in the occurrence!
    have hget_last := congrArg (fun l => l[m]?) hocc_eq
    rw [slice_getElem?, ite_eq_left (by omega), hrot_get m (by omega)] at hget_last
    have hmod_i : (m + (i.1 + 1)) % (m + 1) = i.1 := by
      have : m + (i.1 + 1) = (m + 1) + i.1 := by omega
      rw [this, Nat.add_mod_left, Nat.mod_eq_of_lt (by omega)]
    rw [hmod_i] at hget_last
    have hB_last : B[i.1 + 1 + m]? = some (1 : Fin 3) := by
      dsimp only [B, cpmStrB]
      rw [List.getElem?_append_right (by simp [encodeBits_length]; omega)]
      have hidx : i.1 + 1 + m - (encodeBits S ++ [(2 : Fin 3)] ++
          encodeBits (bitPrefix S i.1 (le_of_lt i.2))).length = 0 := by
        simp [encodeBits_length]; omega
      rw [hidx]; rfl
    have hA_i : A[i.1]? = some (bitToFin3 (S i)) := by
      dsimp only [A, cpmStrA]
      rw [List.getElem?_append_left (by rw [encodeBits_length]; exact i.2),
        encodeBits_getElem?, dite_eq_left i.2]
    rw [hB_last, hA_i] at hget_last
    have hbit := Option.some.inj hget_last
    cases hSi : S i
    · rw [hSi] at hbit; exact absurd hbit (by decide)
    · rfl
  · intro hSi
    refine ⟨i.1 + 1, by rw [hAlen]; omega, fun _ => by rw [hAlen]; omega,
      by rw [List.length_rotate, hAlen, hBlen]; omega, ?_⟩
    rw [List.length_rotate, hAlen]
    apply List.ext_getElem?
    intro k
    by_cases hk : k < m + 1
    · rw [slice_getElem?, ite_eq_left (by omega)]
      conv_rhs =>
        rw [List.getElem?_eq_getElem (by rw [List.length_rotate, hAlen]; exact hk),
          List.getElem_rotate]
      -- Show B[i.1 + 1 + k]? = A[(k + (i.1 + 1)) % (m + 1)]?
      have hrhs :
          some (A[(k + (i.1 + 1)) % A.length]'(by rw [hAlen]; exact Nat.mod_lt _ (by omega))) =
          A[(k + (i.1 + 1)) % (m + 1)]? := by
        rw [List.getElem?_eq_getElem (by rw [hAlen]; exact Nat.mod_lt _ (by omega))]
        congr 2; simp only [hAlen]
      rw [hrhs]
      by_cases h1 : i.1 + 1 + k < m
      · have hmod : (k + (i.1 + 1)) % (m + 1) = i.1 + 1 + k := by
          rw [Nat.mod_eq_of_lt (by omega)]; omega
        rw [hmod]
        dsimp only [A, B, cpmStrA, cpmStrB]
        rw [List.append_assoc, List.append_assoc,
          List.getElem?_append_left (by rw [encodeBits_length]; exact h1),
          List.getElem?_append_left (by rw [encodeBits_length]; exact h1)]
      · by_cases h2 : i.1 + 1 + k = m
        · have hmod : (k + (i.1 + 1)) % (m + 1) = m := by
            rw [Nat.mod_eq_of_lt (by omega)]; omega
          rw [hmod, h2]
          dsimp only [A, B, cpmStrA, cpmStrB]
          conv_lhs =>
            rw [List.append_assoc, List.append_assoc,
              List.getElem?_append_right (by rw [encodeBits_length]),
              encodeBits_length, Nat.sub_self]
          conv_rhs =>
            rw [List.getElem?_append_right (by rw [encodeBits_length]),
              encodeBits_length, Nat.sub_self]
          rfl
        · by_cases h3 : k < m
          · have hmod : (k + (i.1 + 1)) % (m + 1) = i.1 + k - m := by
              have : k + (i.1 + 1) = (m + 1) + (i.1 + k - m) := by omega
              rw [this, Nat.add_mod_left, Nat.mod_eq_of_lt (by omega)]
            rw [hmod]
            dsimp only [A, B, cpmStrA, cpmStrB]
            rw [List.getElem?_append_left (by simp [encodeBits_length]; omega)]
            rw [List.getElem?_append_right (by simp [encodeBits_length]; omega)]
            have hidx : i.1 + 1 + k - (encodeBits S ++ [(2 : Fin 3)]).length = i.1 + k - m := by
              simp [encodeBits_length]; omega
            rw [hidx, List.getElem?_append_left (by rw [encodeBits_length]; omega),
              encodeBits_getElem?, encodeBits_getElem?,
              dite_eq_left (by omega), dite_eq_left (by omega)]
            rfl
          · have hk_eq : k = m := by omega
            rw [hk_eq]
            have hmod : (m + (i.1 + 1)) % (m + 1) = i.1 := by
              have : m + (i.1 + 1) = (m + 1) + i.1 := by omega
              rw [this, Nat.add_mod_left, Nat.mod_eq_of_lt (by omega)]
            rw [hmod]
            dsimp only [A, B, cpmStrA, cpmStrB]
            rw [List.getElem?_append_right (by simp [encodeBits_length]; omega)]
            have hidx : i.1 + 1 + m - (encodeBits S ++ [(2 : Fin 3)] ++
                encodeBits (bitPrefix S i.1 (le_of_lt i.2))).length = 0 := by
              simp [encodeBits_length]; omega
            rw [hidx, List.getElem?_append_left (by rw [encodeBits_length]; exact i.2),
              encodeBits_getElem?, dite_eq_left i.2, hSi]
            rfl
    · rw [slice_getElem?, ite_eq_right (by omega),
        List.getElem?_eq_none (by rw [List.length_rotate, hAlen]; omega)]

/-- **Theorem 5.3 (`\label{th:streaming-lb-cpm}`, linear space lower bound for streaming CPM)**:
any randomized streaming algorithm (`Cslib.Streaming.Randomized`) on streams `A ++ B` over `Fin 3`
(for patterns `A` of length `m + 1` and texts `B` of length `≤ 2 * m + 1`) that reports whether
the text ends with an occurrence of a rotation of `A` with error at most `ε ≤ 1/2` using `b` bits
of space must satisfy `(1 - Real.binEntropy ε / Real.log 2) * m ≤ b` (hence `b = Ω(M)` for
patterns of length `M = m + 1`). -/
theorem streaming_cpm_space_lower_bound {σ : Type*} {m b : ℕ} {ε : ℝ}
    (μ : Cslib.Streaming.Randomized σ (Fin 3) Bool)
    (hε_hi : ε ≤ 2⁻¹)
    (hspace : μ.SpaceLE (2 * m + 2) b)
    (hsolves : ∀ (A B : List (Fin 3)), A.length = m + 1 → m + 1 ≤ B.length →
      B.length ≤ 2 * m + 1 →
      μ.errorProb (fun s ans => s = A ++ B → ans = true ↔ IsRotationOcc A B (B.length - A.length))
        (A ++ B) ≤ ε) :
    (1 - Real.binEntropy ε / Real.log 2) * (m : ℝ) ≤ (b : ℝ) := by
  classical
  -- Alice feeds A ++ (S ++ [$]) = (2m + 2) letters; Bob feeds S[0..i) ++ [1]
  let toProto : Cslib.Streaming.Algorithm σ (Fin 3) Bool → OneWayAIProtocol m b := fun alg =>
    if h : alg.SpaceLE (2 * m + 2) b then
      let enc : σ → BitString b := h.choose
      let dec : BitString b → σ := fun msg =>
        if hm : ∃ q ∈ alg.reachable (2 * m + 2), enc q = msg then hm.choose else alg.init
      { alice := fun S => enc (alg.state (cpmStrA S ++ cpmStrA S))
        bob := fun msg i pref =>
          alg.output (alg.stateFrom (dec msg) (encodeBits pref ++ [(1 : Fin 3)])) }
    else
      { alice := fun _ => fun _ => false
        bob := fun _ _ _ => false }
  have hstream_eq : ∀ (S : BitString m) (i : Fin m),
      cpmStrA S ++ cpmStrB S i =
        (cpmStrA S ++ cpmStrA S) ++
          (encodeBits (bitPrefix S i.1 (le_of_lt i.2)) ++ [(1 : Fin 3)]) := by
    intro S i
    simp [cpmStrA, cpmStrB, List.append_assoc]
  have hproto_correct : ∀ alg ∈ μ.support, ∀ (S : BitString m) (i : Fin m),
      (alg.run (cpmStrA S ++ cpmStrB S i) = true ↔
        IsRotationOcc (cpmStrA S) (cpmStrB S i) ((cpmStrB S i).length - (cpmStrA S).length)) →
      ¬ (toProto alg).errs S i := by
    intro alg halg S i hrun
    have hsp : alg.SpaceLE (2 * m + 2) b := hspace alg halg
    let enc := hsp.choose
    have henc_inj : Set.InjOn enc (alg.reachable (2 * m + 2)) := hsp.choose_spec
    have hreach : alg.state (cpmStrA S ++ cpmStrA S) ∈ alg.reachable (2 * m + 2) :=
      alg.state_mem_reachable (by simp [cpmStrA_length]; omega)
    have hex : ∃ q ∈ alg.reachable (2 * m + 2), enc q = enc (alg.state (cpmStrA S ++ cpmStrA S)) :=
      ⟨alg.state (cpmStrA S ++ cpmStrA S), hreach, rfl⟩
    have hdec_eq : hex.choose = alg.state (cpmStrA S ++ cpmStrA S) :=
      henc_inj hex.choose_spec.1 hreach hex.choose_spec.2
    dsimp only [OneWayAIProtocol.errs, toProto]
    rw [dite_eq_left hsp]
    dsimp only
    rw [dite_eq_left hex, hdec_eq]
    have hsub_len : (cpmStrB S i).length - (cpmStrA S).length = i.1 + 1 := by
      rw [cpmStrB_length, cpmStrA_length]; omega
    rw [hsub_len, cpm_reduction_iff S i, hstream_eq S i, Cslib.Streaming.Algorithm.run,
      Cslib.Streaming.Algorithm.state_append] at hrun
    cases h1 : alg.output (alg.stateFrom (alg.state (cpmStrA S ++ cpmStrA S))
        (encodeBits (bitPrefix S i.1 (le_of_lt i.2)) ++ [(1 : Fin 3)])) <;>
      cases h2 : S i <;> simp_all
  let ν : RandomizedOneWayAI m b := μ.map toProto
  have hν_solves : ν.Solves ε := by
    intro S i
    let A := cpmStrA S
    let B := cpmStrB S i
    have hbound := hsolves A B (cpmStrA_length S) (by rw [cpmStrB_length]; omega)
      (by rw [cpmStrB_length]; omega)
    dsimp only [RandomizedOneWayAI.errorProb, Cslib.Streaming.Randomized.errorProb] at hbound ⊢
    refine (ENNReal.toReal_mono (toOuterMeasure_ne_top μ _) ?_).trans hbound
    rw [PMF.toOuterMeasure_map_apply, toOuterMeasure_eq_tsum_mul_indicator,
      toOuterMeasure_eq_tsum_mul_indicator]
    refine tsum_le_tsum fun alg => ?_
    by_cases halg : alg ∈ μ.support
    · by_cases herr : (toProto alg).errs S i
      · have hfail :
            ¬ (alg.run (A ++ B) = true ↔ IsRotationOcc A B (B.length - A.length)) :=
          fun hok => hproto_correct alg halg S i hok herr
        simp [Set.indicator, herr, hfail]
      · simp [Set.indicator, herr]
    · have h0 : μ alg = 0 := by
        by_contra hne
        exact halg ((PMF.mem_support_iff μ alg).mpr hne)
      simp [h0]
  exact augmentedIndex_oneWay_lower_bound hε_hi hν_solves

end StreamingReductions

end Papers.arxiv_2404_17502
