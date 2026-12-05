module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Shuichi Hirahara, Zhenjian Lu, Mikito
   Nanashima, "Optimal Coding for Randomized Kolmogorov Complexity and Its Applications",
   arXiv:2409.12744, https://arxiv.org/abs/2409.12744. Original paper copyright (c) 2024 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2409_12744.ChernoffHash
public import Papers.arxiv_2409_12744.Preliminaries
public import CslibFrontier.Probability.Divergence
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.BitString
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.List
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat
import CslibFrontier.Computability.Probabilistic.CoinTape
import CslibFrontier.Computability.Probabilistic.PPT.Capture
import CslibFrontier.Computability.Probabilistic.Sampling
import CslibFrontier.Probability.BitString
import CslibFrontier.Probability.BitString.List
import CslibFrontier.Probability.PMF.Bind
import CslibFrontier.Probability.PMF.Bool
import CslibFrontier.Probability.PMF.Event
import CslibFrontier.Probability.PMF.Map
import CslibFrontier.Probability.PMF.ToReal
import CslibFrontier.Tactic.ENNRealToReal
import Mathlib.Analysis.SpecialFunctions.Log.Base

/-!
# Worst-Case Error Amplification Codec and Wrong-Code Identity

This module provides the shared randomized compression and amplification primitives used by
`UniformHMS.lean`:

* `Papers.arxiv_2409_12744.listEntropy`, `klDivBits`, `RandomizedCompressesAE`: fixed-width
  Shannon entropy, KL divergence in bits, and almost-everywhere compression.
* `Papers.arxiv_2409_12744.lemma_wrongCode` (`l:wrong-code`, `sec_codingthm.tex:454`):
  `E_{x ~ D}[-log₂ E(x)] = H(D) + KL(D || E) / ln 2`.
* `Papers.arxiv_2409_12744.ampCodec_pointwise` and `Papers.arxiv_2409_12744.lemma_reducingError`
  (`l:reducing-error`, `sec_codingthm.tex:428`): empirical acceptance testing and majority-vote
  decoding reducing worst-case decoding error from `δ(n)` to `2^{-n}` with expected length
  overhead at most `3 * δ(n) * ℓ(n) + 2`.
-/

public section

namespace Papers.arxiv_2409_12744

open Cslib Cslib.Crypto Cslib.Probability Cslib.Probability.PMF Cslib.BitString Filter
  Turing.MultiTapeTM InformationTheory
open scoped BigOperators ENNReal NNReal Cslib.Probability.PMF

/-! ### Section 1: Fixed-width Shannon entropy, KL in bits, and `RandomizedCompressesAE` -/

/-- Shannon entropy of a distribution `p : PMF (List Bool)` viewed over fixed width `m`
(`BitString m`), measured in bits. -/
@[expose] noncomputable def listEntropy (m : ℕ) (p : PMF (List Bool)) : ℝ :=
  PMF.entropy (p.map (BitString.ofList m))
theorem listEntropy_eq (m : ℕ) (p : PMF (List Bool)) :
    listEntropy m p = PMF.entropy (p.map (BitString.ofList m)) := rfl
/-- Kullback–Leibler divergence between finite PMFs measured in bits (`klDiv / ln 2`). -/
@[expose] noncomputable def klDivBits {α : Type*} [MeasurableSpace α] (p q : PMF α) : ℝ :=
  (klDiv p.toMeasure q.toMeasure).toReal / Real.log 2
theorem klDivBits_eq {α : Type*} [MeasurableSpace α] (p q : PMF α) :
    klDivBits p q = (klDiv p.toMeasure q.toMeasure).toReal / Real.log 2 := rfl

/-- Almost-everywhere randomized compression (`t:char-owf`, `sec_codingthm.tex:307-328`):
`(Enc, Dec)` compresses `D` to expected length `k(n)` with worst-case decoding error `δ(n)` on
all sufficiently large `n`. -/
@[expose] def RandomizedCompressesAE (D : ℕ → PMF (List Bool)) (k : ℕ → ℝ) (δ : ℕ → ℝ) :
    Prop :=
  ∃ (Enc : List Bool × ℕ → ProbComp (List Bool))
    (Dec : List Bool × ℕ → ProbComp (List Bool)),
    IsPPTOn (encPair encBits encUnary) encBits Enc ∧
    IsPPTOn (encPair encBits encUnary) encBits Dec ∧
    ∀ᶠ n in atTop,
      (∀ x ∈ (D n).support,
        1 - δ n ≤ (((ProbComp.eval (Enc (x, n))).bind fun e =>
          (ProbComp.eval (Dec (e, n))).map fun x' => decide (x' = x)) true).toReal) ∧
      (∑' x, (D n x).toReal *
        (∑' e, (ProbComp.eval (Enc (x, n)) e).toReal * (e.length : ℝ))) ≤ k n

lemma listEntropy_eq_sum {m : ℕ} {p : PMF (List Bool)}
    (hlen : ∀ x ∈ p.support, x.length = m) :
    listEntropy m p =
      ∑ u : BitString m, Real.negMulLog ((p (List.ofFn u)).toReal) / Real.log 2 := by
  have hval : ∀ u : BitString m, (p.map (BitString.ofList m)) u = p (List.ofFn u) := by
    intro u
    rw [PMF.map_apply, tsum_eq_single (List.ofFn u)]
    · simp [BitString.ofList_ofFn]
    · intro x hx
      by_cases hx_mem : x ∈ p.support
      · have hne : u ≠ BitString.ofList m x := fun h =>
          hx (by rw [h, BitString.ofFn_ofList (hlen x hx_mem)])
        simp [hne]
      · simp [(p.apply_eq_zero_iff x).mpr hx_mem]
  simp only [listEntropy, PMF.entropy_eq_sum, hval, Finset.sum_div]

lemma listEntropy_eq_sum_logb {m : ℕ} {p : PMF (List Bool)}
    (hlen : ∀ x ∈ p.support, x.length = m) :
    listEntropy m p =
      ∑ u : BitString m, (p (List.ofFn u)).toReal * (-Real.logb 2 (p (List.ofFn u)).toReal) := by
  rw [listEntropy_eq_sum hlen]
  refine Finset.sum_congr rfl fun u _ => ?_
  rw [Real.negMulLog, Real.logb]
  ring

lemma listEntropy_nonneg (m : ℕ) (p : PMF (List Bool)) : 0 ≤ listEntropy m p :=
  PMF.entropy_nonneg _

lemma listEntropy_le_self (m : ℕ) (p : PMF (List Bool)) : listEntropy m p ≤ (m : ℝ) := by
  have h := PMF.entropy_le_log_card (p.map (BitString.ofList m))
  have hcard : Real.logb 2 (Fintype.card (BitString m) : ℝ) = (m : ℝ) := by
    rw [Fintype.card_fun, Fintype.card_bool, Fintype.card_fin]
    push_cast
    rw [Real.logb_pow, Real.logb_self_eq_one (by norm_num), mul_one]
  exact h.trans_eq hcard

lemma pmf_map_decide_true_eq_tsum {α : Type*} (p : PMF α) (pred : α → Bool) :
    ((p.map pred) true).toReal = ∑' a : α, if pred a then (p a).toReal else 0 := by
  rw [PMF.map_apply, ENNReal.tsum_toReal_eq (fun _ => by
    split_ifs <;> first | exact PMF.apply_ne_top _ _ | exact ENNReal.zero_ne_top)]
  refine tsum_congr fun a => ?_
  by_cases ha : pred a = true
  · simp [ha]
  · simp [Bool.eq_false_iff.mpr ha]

lemma tsum_list_of_len_eq {m : ℕ} (f : List Bool → ℝ)
    (hzero : ∀ x : List Bool, x.length ≠ m → f x = 0) :
    (∑' x : List Bool, f x) = ∑ u : BitString m, f (List.ofFn u) := by
  classical
  let s : Finset (List Bool) := (Finset.univ : Finset (BitString m)).image List.ofFn
  rw [tsum_eq_sum (s := s) (fun x hx => by
    apply hzero x
    intro hxlen
    exact hx (Finset.mem_image.mpr ⟨BitString.ofList m x, Finset.mem_univ _,
      BitString.ofFn_ofList hxlen⟩))]
  exact Finset.sum_image fun u _ v _ huv => List.ofFn_injective huv

lemma isPPTOn_eval_finite_support {α β : Type} {encA : α ↪ List Bool}
    {encB : β ↪ List Bool} {f : α → ProbComp β} (hf : IsPPTOn encA encB f) (a : α) :
    (ProbComp.eval (f a)).support.Finite := by
  obtain ⟨c, d, evalF, _, _, hlaw⟩ := hf.exists_total_seeded_evaluator
  have hlaw' := hlaw a (c * ((encA a).length + 1) ^ d) le_rfl
  refine ((Set.finite_univ :
    (Set.univ : Set (BitString (c * ((encA a).length + 1) ^ d))).Finite).image
      fun r => evalF a (List.ofFn r)).subset fun b hb => ?_
  rw [hlaw', PMF.mem_support_map_iff] at hb
  rcases hb with ⟨r, hr, rfl⟩
  refine ⟨BitString.ofList _ r, Set.mem_univ _, ?_⟩
  dsimp only
  rw [BitString.ofFn_ofList (BitString.length_of_mem_support_uniformList hr)]

lemma isPPTOn_summable_expect {α β : Type} {encA : α ↪ List Bool}
    {encB : β ↪ List Bool} {f : α → ProbComp β} (hf : IsPPTOn encA encB f) (a : α)
    (g : β → ℝ) : Summable fun b => (ProbComp.eval (f a) b).toReal * g b := by
  classical
  refine summable_of_ne_finset_zero (s :=
    (isPPTOn_eval_finite_support hf a).toFinset) fun b hb => ?_
  have hnot : b ∉ (ProbComp.eval (f a)).support := fun h =>
    hb ((isPPTOn_eval_finite_support hf a).mem_toFinset.mpr h)
  rw [(ProbComp.eval (f a)).apply_eq_zero_iff b |>.mpr hnot, ENNReal.toReal_zero, zero_mul]

lemma uniformList_bind_prob {B : ℕ} (k : List Bool → PMF Bool) :
    (((BitString.uniformList B).bind k) true).toReal =
      ∑ r : BitString B, (1 / (2 : ℝ) ^ B) * ((k (List.ofFn r)) true).toReal := by
  rw [BitString.uniformList, PMF.bind_map, PMF.bind_apply,
    ENNReal.tsum_toReal_eq (fun _ => ENNReal.mul_ne_top (PMF.apply_ne_top _ _)
      (PMF.apply_ne_top _ _)), tsum_fintype]
  refine Finset.sum_congr rfl fun r _ => ?_
  rw [ENNReal.toReal_mul, PMF.uniformOfFintype_apply, Fintype.card_fun, Fintype.card_bool,
    Fintype.card_fin]
  simp [one_div]

private lemma tsum_pmf_bind_expect {α β : Type*} (p : PMF α) (k : α → PMF β)
    (hp : p.support.Finite) (hk : ∀ a ∈ p.support, (k a).support.Finite) (g : β → ℝ) :
    (∑' b : β, ((p.bind k) b).toReal * g b) =
      ∑' a : α, (p a).toReal * (∑' b : β, (k a b).toReal * g b) := by
  classical
  have hsupp : (p.bind k).support.Finite := by
    refine (hp.biUnion fun a ha => hk a ha).subset fun b hb => ?_
    rw [PMF.mem_support_bind_iff] at hb
    rcases hb with ⟨a, ha, hba⟩
    exact Set.mem_iUnion₂.mpr ⟨a, ha, hba⟩
  let SA : Finset α := hp.toFinset
  let SB : Finset β := hsupp.toFinset
  have hL : (∑' b : β, ((p.bind k) b).toReal * g b) = ∑ b ∈ SB, ((p.bind k) b).toReal * g b := by
    refine tsum_eq_sum fun b hb => ?_
    have hnot : b ∉ (p.bind k).support := fun h => hb (hsupp.mem_toFinset.mpr h)
    rw [(p.bind k).apply_eq_zero_iff b |>.mpr hnot, ENNReal.toReal_zero, zero_mul]
  have hR : (∑' a : α, (p a).toReal * (∑' b : β, (k a b).toReal * g b)) =
      ∑ a ∈ SA, (p a).toReal * (∑ b ∈ SB, (k a b).toReal * g b) := by
    rw [tsum_eq_sum (s := SA) fun a ha => by
      have hnot : a ∉ p.support := fun h => ha (hp.mem_toFinset.mpr h)
      rw [p.apply_eq_zero_iff a |>.mpr hnot, ENNReal.toReal_zero, zero_mul]]
    refine Finset.sum_congr rfl fun a ha => ?_
    congr 1
    refine tsum_eq_sum fun b hb => ?_
    have ha_supp : a ∈ p.support := hp.mem_toFinset.mp ha
    have hnot : b ∉ (k a).support := fun h => by
      apply hb
      rw [hsupp.mem_toFinset, PMF.mem_support_bind_iff]
      exact ⟨a, ha_supp, h⟩
    rw [(k a).apply_eq_zero_iff b |>.mpr hnot, ENNReal.toReal_zero, zero_mul]
  rw [hL, hR]
  have hbind_eq : ∀ b ∈ SB, ((p.bind k) b).toReal = ∑ a ∈ SA, (p a).toReal * (k a b).toReal := by
    intro b _
    rw [PMF.bind_apply, tsum_eq_sum (s := SA) (fun a ha => by
      have hnot : a ∉ p.support := fun h => ha (hp.mem_toFinset.mpr h)
      rw [p.apply_eq_zero_iff a |>.mpr hnot, zero_mul]),
      ENNReal.toReal_sum fun a _ =>
        ENNReal.mul_ne_top (PMF.apply_ne_top _ _) (PMF.apply_ne_top _ _)]
    exact Finset.sum_congr rfl fun a _ => ENNReal.toReal_mul
  calc ∑ b ∈ SB, ((p.bind k) b).toReal * g b
      = ∑ b ∈ SB, (∑ a ∈ SA, (p a).toReal * (k a b).toReal) * g b := by
        refine Finset.sum_congr rfl fun b hb => by rw [hbind_eq b hb]
    _ = ∑ b ∈ SB, ∑ a ∈ SA, (p a).toReal * ((k a b).toReal * g b) := by
        refine Finset.sum_congr rfl fun b _ => ?_
        rw [Finset.sum_mul]
        refine Finset.sum_congr rfl fun a _ => by ring
    _ = ∑ a ∈ SA, ∑ b ∈ SB, (p a).toReal * ((k a b).toReal * g b) := Finset.sum_comm
    _ = ∑ a ∈ SA, (p a).toReal * (∑ b ∈ SB, (k a b).toReal * g b) := by
        refine Finset.sum_congr rfl fun a _ => by rw [Finset.mul_sum]

private lemma tsum_pmf_toReal_eq_one {α : Type*} (p : PMF α) :
    (∑' a : α, (p a).toReal) = 1 := by
  rw [← ENNReal.tsum_toReal_eq p.apply_ne_top, p.tsum_coe, ENNReal.toReal_one]

/-! ### Section 2: Wrong-code length identity (`l:wrong-code`, `sec_codingthm.tex:454`) -/

/-- **Lemma (`l:wrong-code`, `sec_codingthm.tex:454`)**:
For every finite distributions `D, E : PMF α` with `KL(D || E) < ∞`, the expected wrong-code length
`E_{x ~ D}[-log₂ E(x)]` equals `H(D) + KL(D || E) / ln 2`. -/
theorem lemma_wrongCode {α : Type*} [Fintype α] [MeasurableSpace α] [MeasurableSingletonClass α]
    (D E : PMF α) (hfin : klDiv D.toMeasure E.toMeasure ≠ ⊤) :
    ∑ x : α, (D x).toReal * PMF.surprisal E x = PMF.entropy D + klDivBits D E := by
  have hsupp : D.support ⊆ E.support := (PMF.klDiv_toMeasure_ne_top_iff).mp hfin
  have hlog2 : Real.log 2 ≠ 0 := (Real.log_pos (by norm_num)).ne'
  have hdiff :
      ∑ x : α, (D x).toReal * (PMF.surprisal E x - PMF.surprisal D x) = klDivBits D E := by
    have hterm : ∀ x : α,
        (D x).toReal * (PMF.surprisal E x - PMF.surprisal D x) =
          (D x).toReal * Real.log ((D x).toReal / (E x).toReal) / Real.log 2 := by
      intro x
      by_cases hxD : D x = 0
      · simp [hxD]
      have hxE : E x ≠ 0 := (PMF.mem_support_iff E x).mp (hsupp ((PMF.mem_support_iff D x).mpr hxD))
      have hDx : (D x).toReal ≠ 0 := by ennreal_to_real using hxD
      have hEx : (E x).toReal ≠ 0 := by ennreal_to_real using hxE
      rw [PMF.surprisal, PMF.surprisal, Real.logb, Real.logb, Real.log_div hDx hEx]
      ring
    simp_rw [hterm, ← Finset.sum_div, ← PMF.toReal_klDiv_toMeasure hsupp, klDivBits]
  simp_rw [mul_sub, Finset.sum_sub_distrib, ← PMF.entropy_eq_sum_surprisal] at hdiff
  linarith

/-! ### Section 3: Error reduction via empirical acceptance & majority vote (`l:reducing-error`) -/

/-- Majority element of a list of bit strings: returns the first element occurring strictly more
than half the length of the list, defaulting to `[]`. -/
@[expose] def majorityBitString (L : List (List Bool)) : List Bool :=
  (L.find? fun y => decide (L.length < 2 * L.count y)).getD []

private lemma list_count_add_le_length (L : List (List Bool)) {x y : List Bool}
    (hne : y ≠ x) : L.count y + L.count x ≤ L.length := by
  induction L with
  | nil => simp
  | cons a l ih =>
    simp only [List.count_cons, List.length_cons, beq_iff_eq]
    split_ifs with h1 h2
    · exact absurd (by simp_all) hne
    · omega
    · omega
    · omega

private lemma majorityBitString_eq_of_two_mul_count_gt {L : List (List Bool)} {x : List Bool}
    (hx : L.length < 2 * L.count x) : majorityBitString L = x := by
  have hx_mem : x ∈ L := List.count_pos_iff.mp (by omega)
  have hfind : ∃ y, L.find? (fun z => decide (L.length < 2 * L.count z)) = some y := by
    by_contra hnone
    have hnone' : L.find? (fun z => decide (L.length < 2 * L.count z)) = none := by
      cases h : L.find? (fun z => decide (L.length < 2 * L.count z))
      · rfl
      · exact absurd ⟨_, h⟩ hnone
    have hf := List.find?_eq_none.mp hnone' x hx_mem
    simp only [decide_eq_true_eq] at hf
    exact hf hx
  rcases hfind with ⟨y, hy⟩
  have hy_prop := List.find?_some hy
  simp only [decide_eq_true_eq] at hy_prop
  have hy_eq_x : y = x := by
    by_contra hne
    have hsum := list_count_add_le_length L hne
    omega
  simp [majorityBitString, hy, hy_eq_x]

@[fun_prop]
private lemma computableInPolyTime_majorityBitString :
    ComputableInPolyTime majorityBitString (encList encBits) encBits := by
  unfold majorityBitString
  have hfind : ComputableInPolyTime
      (fun L : List (List Bool) => L.find? fun y => decide (L.length < 2 * L.count y))
      (encList encBits) (encOption encBits) := by
    refine ComputableInPolyTime.findWithInput (.id') ?_
    have hL : ComputableInPolyTime (fun p : List (List Bool) × List Bool => p.1)
        (encPair (encList encBits) encBits) (encList encBits) := by fun_prop
    have hy : ComputableInPolyTime (fun p : List (List Bool) × List Bool => p.2)
        (encPair (encList encBits) encBits) encBits := by fun_prop
    have hlen : ComputableInPolyTime (fun p : List (List Bool) × List Bool => p.1.length)
        (encPair (encList encBits) encBits) encUnary :=
      (ComputableInPolyTime.length_list encBits).comp hL
    have hcnt : ComputableInPolyTime (fun p : List (List Bool) × List Bool => p.1.count p.2)
        (encPair (encList encBits) encBits) encUnary :=
      ComputableInPolyTime.countWithInput hL hy
    exact ComputableInPolyTime.unary_lt' hlen (ComputableInPolyTime.unary_mul' (.const 2) hcnt)
  exact ComputableInPolyTime.optionGetDWithInput hfind (.const [])

/-- Empirical trial count used inside `ampEnc`: `32768 * (n + ℓ n + 8)`. -/
private def ampEncTrials (ℓ : ℕ → ℕ) (n : ℕ) : ℕ := 32768 * (n + ℓ n + 8)

/-- Majority vote repetition count used inside `ampDec`: `32768 * (n + 8)`. -/
private def ampDecTrials (n : ℕ) : ℕ := 32768 * (n + 8)

private lemma nat_add_one_le_two_pow (m : ℕ) : m + 1 ≤ 2 ^ m := by
  induction m with
  | zero => simp
  | succ m ih =>
    have h1 : 1 ≤ 2 ^ m := Nat.one_le_two_pow
    rw [pow_succ', two_mul]; omega

private lemma chernoff_ampEnc_tail_le (ℓ : ℕ → ℕ) (n : ℕ) (pred : List Bool → Bool) (m : ℕ) :
    let p : ℝ := (((BitString.uniformList m).map pred) true).toReal
    (((BitString.uniformList (ampEncTrials ℓ n * m)).map fun w =>
      decide ((1 / 32 : ℝ) * (ampEncTrials ℓ n : ℝ) ≤
        |(((BitString.listRows (ampEncTrials ℓ n) m w).countP
          (fun r => pred r) : ℕ) : ℝ) - p * (ampEncTrials ℓ n : ℝ)|)) true).toReal ≤
      1 / (4 * (2 : ℝ) ^ n * ((ℓ n + 1 : ℕ) : ℝ)) := by
  intro p
  have hch := listRows_additive_tail (ampEncTrials ℓ n) m pred (ε := 1 / 32)
    (by norm_num) (by norm_num)
  have hexp_eq : -((ampEncTrials ℓ n : ℝ) * (1 / 32 : ℝ) ^ 2 / 8) =
      -(4 * ((n + ℓ n + 8 : ℕ) : ℝ)) := by
    simp only [ampEncTrials, Nat.cast_mul, Nat.cast_add, Nat.cast_ofNat]
    ring
  rw [hexp_eq] at hch
  have hexp_le : 2 * Real.exp (-(4 * ((n + ℓ n + 8 : ℕ) : ℝ))) ≤
      1 / (4 * (2 : ℝ) ^ n * ((ℓ n + 1 : ℕ) : ℝ)) := by
    have h2e : (2 : ℝ) ≤ Real.exp 1 := by linarith [Real.add_one_le_exp (1 : ℝ)]
    have hpow2 : (2 : ℝ) ^ (4 * (n + ℓ n + 8)) ≤ Real.exp (4 * ((n + ℓ n + 8 : ℕ) : ℝ)) := by
      have := pow_le_pow_left₀ (by norm_num) h2e (4 * (n + ℓ n + 8))
      rw [← Real.exp_nat_mul] at this
      simpa [Nat.cast_mul, Nat.cast_add, Nat.cast_ofNat] using this
    rw [Real.exp_neg]
    have hinv : (Real.exp (4 * ((n + ℓ n + 8 : ℕ) : ℝ)))⁻¹ ≤
        ((2 : ℝ) ^ (4 * (n + ℓ n + 8)))⁻¹ := inv_anti₀ (by positivity) hpow2
    have hnat : 8 * (4 * 2 ^ n * (ℓ n + 1)) ≤ 2 ^ (4 * (n + ℓ n + 8)) := by
      have hℓ_pow := nat_add_one_le_two_pow (ℓ n)
      have hExp : n + ℓ n + 5 ≤ 4 * (n + ℓ n + 8) := by omega
      have hmul : 8 * (4 * 2 ^ n * (ℓ n + 1)) = 2 ^ 5 * 2 ^ n * (ℓ n + 1) := by ring
      calc 8 * (4 * 2 ^ n * (ℓ n + 1))
          = 2 ^ 5 * 2 ^ n * (ℓ n + 1) := hmul
        _ ≤ 2 ^ 5 * 2 ^ n * 2 ^ (ℓ n) := Nat.mul_le_mul_left _ hℓ_pow
        _ = 2 ^ (n + ℓ n + 5) := by rw [← pow_add, ← pow_add]; ring_nf
        _ ≤ 2 ^ (4 * (n + ℓ n + 8)) := Nat.pow_le_pow_right (by decide) hExp
    have hr : (8 : ℝ) * (4 * (2 : ℝ) ^ n * ((ℓ n + 1 : ℕ) : ℝ)) ≤
        (2 : ℝ) ^ (4 * (n + ℓ n + 8)) := by exact_mod_cast hnat
    have hpow_pos : (0 : ℝ) < (2 : ℝ) ^ n := by positivity
    have hℓ_pos : (0 : ℝ) < ((ℓ n + 1 : ℕ) : ℝ) := by positivity
    calc 2 * (Real.exp (4 * ((n + ℓ n + 8 : ℕ) : ℝ)))⁻¹
        ≤ 2 * ((2 : ℝ) ^ (4 * (n + ℓ n + 8)))⁻¹ := mul_le_mul_of_nonneg_left hinv (by norm_num)
      _ ≤ 2 * (8 * (4 * (2 : ℝ) ^ n * ((ℓ n + 1 : ℕ) : ℝ)))⁻¹ := by
          refine mul_le_mul_of_nonneg_left (inv_anti₀ (by positivity) hr) (by norm_num)
      _ = 1 / (16 * (2 : ℝ) ^ n * ((ℓ n + 1 : ℕ) : ℝ)) := by ring
      _ ≤ 1 / (4 * (2 : ℝ) ^ n * ((ℓ n + 1 : ℕ) : ℝ)) := by
          refine one_div_le_one_div_of_le (by positivity) ?_
          have h4 : (4 : ℝ) * (2 : ℝ) ^ n ≤ 16 * (2 : ℝ) ^ n := by linarith
          exact mul_le_mul_of_nonneg_right h4 hℓ_pos.le
  exact hch.trans hexp_le

private lemma chernoff_ampDec_tail_le (n : ℕ) (pred : List Bool → Bool) (m : ℕ) :
    let p : ℝ := (((BitString.uniformList m).map pred) true).toReal
    (((BitString.uniformList (ampDecTrials n * m)).map fun w =>
      decide ((1 / 32 : ℝ) * (ampDecTrials n : ℝ) ≤
        |(((BitString.listRows (ampDecTrials n) m w).countP
          (fun r => pred r) : ℕ) : ℝ) - p * (ampDecTrials n : ℝ)|)) true).toReal ≤
      1 / (4 * (2 : ℝ) ^ n) := by
  intro p
  have hch := listRows_additive_tail (ampDecTrials n) m pred (ε := 1 / 32)
    (by norm_num) (by norm_num)
  have hexp_eq : -((ampDecTrials n : ℝ) * (1 / 32 : ℝ) ^ 2 / 8) =
      -(4 * ((n + 8 : ℕ) : ℝ)) := by
    simp only [ampDecTrials, Nat.cast_mul, Nat.cast_add, Nat.cast_ofNat]
    ring
  rw [hexp_eq] at hch
  have hexp_le : 2 * Real.exp (-(4 * ((n + 8 : ℕ) : ℝ))) ≤ 1 / (4 * (2 : ℝ) ^ n) := by
    have h2e : (2 : ℝ) ≤ Real.exp 1 := by linarith [Real.add_one_le_exp (1 : ℝ)]
    have hpow2 : (2 : ℝ) ^ (4 * (n + 8)) ≤ Real.exp (4 * ((n + 8 : ℕ) : ℝ)) := by
      have := pow_le_pow_left₀ (by norm_num) h2e (4 * (n + 8))
      rw [← Real.exp_nat_mul] at this
      simpa [Nat.cast_mul, Nat.cast_add, Nat.cast_ofNat] using this
    rw [Real.exp_neg]
    have hinv : (Real.exp (4 * ((n + 8 : ℕ) : ℝ)))⁻¹ ≤ ((2 : ℝ) ^ (4 * (n + 8)))⁻¹ :=
      inv_anti₀ (by positivity) hpow2
    have hnat : 8 * (4 * 2 ^ n) ≤ 2 ^ (4 * (n + 8)) := by
      have hExp : n + 5 ≤ 4 * (n + 8) := by omega
      have h1 : 8 * (4 * 2 ^ n) = 2 ^ 5 * 2 ^ n := by ring
      rw [h1, ← pow_add, add_comm 5 n]
      exact Nat.pow_le_pow_right (by decide) hExp
    have hr : (8 : ℝ) * (4 * (2 : ℝ) ^ n) ≤ (2 : ℝ) ^ (4 * (n + 8)) := by exact_mod_cast hnat
    have hpow_nn : (0 : ℝ) ≤ (2 : ℝ) ^ n := by positivity
    calc 2 * (Real.exp (4 * ((n + 8 : ℕ) : ℝ)))⁻¹
        ≤ 2 * ((2 : ℝ) ^ (4 * (n + 8)))⁻¹ := mul_le_mul_of_nonneg_left hinv (by norm_num)
      _ ≤ 2 * (8 * (4 * (2 : ℝ) ^ n))⁻¹ :=
          mul_le_mul_of_nonneg_left (inv_anti₀ (by positivity) hr) (by norm_num)
      _ = 1 / (16 * (2 : ℝ) ^ n) := by ring
      _ ≤ 1 / (4 * (2 : ℝ) ^ n) := by
          refine one_div_le_one_div_of_le (by positivity) ?_
          linarith
  exact hch.trans hexp_le

/-- Pointwise worst-case-error amplified codec `(ampEnc, ampDec)` built from any PPT `(Enc₀, Dec₀)`
and unary polytime width `ℓ`. Guarantees worst-case error `≤ 2^{-n}` for ALL inputs `x` and
per-instance expected length bounds for both general `δ_x` and high-probability arithmetic codes. -/
theorem ampCodec_pointwise
    {Enc₀ Dec₀ : List Bool × ℕ → ProbComp (List Bool)} {ℓ : ℕ → ℕ}
    (hEnc₀ : IsPPTOn (encPair encBits encUnary) encBits Enc₀)
    (hDec₀ : IsPPTOn (encPair encBits encUnary) encBits Dec₀)
    (hℓ : ComputableInPolyTime ℓ encUnary encUnary) :
    ∃ (Enc' Dec' : List Bool × ℕ → ProbComp (List Bool)),
      IsPPTOn (encPair encBits encUnary) encBits Enc' ∧
      IsPPTOn (encPair encBits encUnary) encBits Dec' ∧
      -- (1) Unconditional worst-case decoding correctness `≥ 1 - 2^{-n}` for ALL `(x, n)`
      (∀ (n : ℕ) (x : List Bool),
        1 - 1 / (2 : ℝ) ^ n ≤ (((ProbComp.eval (Enc' (x, n))).bind fun cw =>
          (ProbComp.eval (Dec' (cw, n))).map fun x' => decide (x' = x)) true).toReal) ∧
      -- (2) Expected codeword length per `(x, n)` when `x.length = ℓ n` and `Dec₀` error is `δ_x`
      (∀ (n : ℕ) (x : List Bool) (δ_x : ℝ),
        x.length = ℓ n → 0 ≤ δ_x →
        1 - δ_x ≤ (((ProbComp.eval (Enc₀ (x, n))).bind fun e =>
          (ProbComp.eval (Dec₀ (e, n))).map fun x' => decide (x' = x)) true).toReal →
        (∑' cw, (ProbComp.eval (Enc' (x, n)) cw).toReal * (cw.length : ℝ)) ≤
          (∑' e, (ProbComp.eval (Enc₀ (x, n)) e).toReal * (e.length : ℝ)) +
            3 * δ_x * (ℓ n : ℝ) + 2) ∧
      -- (3) On-good-codeword expected length with unconditional length cap `M`
      (∀ (n : ℕ) (x : List Bool) (B M ε_cw : ℝ), 0 ≤ B → 0 ≤ ε_cw → 0 ≤ M →
        (∀ e ∈ (ProbComp.eval (Enc₀ (x, n))).support, (e.length : ℝ) ≤ M) →
        1 - ε_cw ≤ (((ProbComp.eval (Enc₀ (x, n))).map fun e =>
          decide ((e.length : ℝ) ≤ B ∧
            2 / 3 ≤ ((ProbComp.eval (Dec₀ (e, n))) x).toReal)) true).toReal →
        (∑' cw, (ProbComp.eval (Enc' (x, n)) cw).toReal * (cw.length : ℝ)) ≤
          B + 1 + (1 / (4 * ((ℓ n + 1 : ℕ) : ℝ)) + ε_cw) * max (M + 1) ((x.length + 1 : ℕ) : ℝ)) ∧
      -- (4) Codeword length cap inherited from `Enc₀`
      (∀ (n : ℕ) (x cw : List Bool) (M : ℕ),
        x.length ≤ M →
        (∀ e ∈ (ProbComp.eval (Enc₀ (x, n))).support, e.length ≤ M) →
        cw ∈ (ProbComp.eval (Enc' (x, n))).support → cw.length ≤ M + 1) := by
  obtain ⟨cD, dD, evalD, hevalD, _, hlawD⟩ := hDec₀.exists_total_seeded_evaluator
  let BD (e : List Bool) (n : ℕ) : ℕ := cD * (2 * e.length + n + 2) ^ dD
  have hBD_eq (e : List Bool) (n : ℕ) :
      cD * ((encPair encBits encUnary (e, n)).length + 1) ^ dD = BD e n := by
    simp only [BD, length_encPair, encBits_apply, encUnary_apply, List.length_replicate]
    ring_nf
  have hBD_comp : ComputableInPolyTime (fun p : List Bool × ℕ => BD p.1 p.2)
      (encPair encBits encUnary) encUnary := by
    unfold BD
    have he : ComputableInPolyTime (fun p : List Bool × ℕ => p.1)
        (encPair encBits encUnary) encBits := by fun_prop
    have hn : ComputableInPolyTime (fun p : List Bool × ℕ => p.2)
        (encPair encBits encUnary) encUnary := by fun_prop
    have hlen : ComputableInPolyTime (fun p : List Bool × ℕ => p.1.length)
        (encPair encBits encUnary) encUnary :=
      ComputableInPolyTime.length_bits.comp he
    fun_prop
  have hevalD_3 : ComputableInPolyTime
      (fun q : ((List Bool × ℕ) × List Bool) => evalD q.1 q.2)
      (encPair (encPair encBits encUnary) encBits) encBits := hevalD
  let Enc' (xn : List Bool × ℕ) : ProbComp (List Bool) := do
    let e ← Enc₀ xn
    let T := ampEncTrials ℓ xn.2
    let m := BD e xn.2
    let coins ← BitString.sampleList (T * m)
    let cnt := (BitString.listRows T m coins).countP (fun c => decide (evalD (e, xn.2) c = xn.1))
    return if 19 * T ≤ 32 * cnt then false :: e else true :: xn.1
  let Dec' (cn : List Bool × ℕ) : ProbComp (List Bool) := do
    let R := ampDecTrials cn.2
    let e := cn.1.drop 1
    let m := BD e cn.2
    let coins ← BitString.sampleList (R * m)
    let outs := (BitString.listRows R m coins).map (fun c => evalD (e, cn.2) c)
    return if cn.1.isEmpty then [] else
      if cn.1.getD 0 false then e else majorityBitString outs
  have hEnc'_ppt : IsPPTOn (encPair encBits encUnary) encBits Enc' := by
    refine IsPPTOn.bind_with hEnc₀ ?_
    let EIn := encPair (encPair encBits encUnary) encBits
    have hx : ComputableInPolyTime (fun a : (List Bool × ℕ) × List Bool => a.1.1) EIn encBits := by
      fun_prop
    have hn : ComputableInPolyTime (fun a : (List Bool × ℕ) × List Bool => a.1.2) EIn encUnary :=
      by fun_prop
    have he : ComputableInPolyTime (fun a : (List Bool × ℕ) × List Bool => a.2) EIn encBits := by
      fun_prop
    have hT : ComputableInPolyTime (fun a : (List Bool × ℕ) × List Bool => ampEncTrials ℓ a.1.2)
        EIn encUnary := by unfold ampEncTrials; have hℓn := hℓ.comp hn; fun_prop
    have hm : ComputableInPolyTime (fun a : (List Bool × ℕ) × List Bool => BD a.2 a.1.2)
        EIn encUnary := hBD_comp.comp (he.prod hn)
    have hTm : ComputableInPolyTime (fun a : (List Bool × ℕ) × List Bool =>
        ampEncTrials ℓ a.1.2 * BD a.2 a.1.2) EIn encUnary := hT.unary_mul' hm
    simp only [bind_pure_comp]
    refine IsPPTOn.map_with hTm.sampleList ?_
    let EIn2 := encPair EIn encBits
    have ha := ComputableInPolyTime.fst EIn encBits
    have hcoins := ComputableInPolyTime.snd EIn encBits
    have hrows : ComputableInPolyTime
        (fun b : ((List Bool × ℕ) × List Bool) × List Bool =>
          BitString.listRows (ampEncTrials ℓ b.1.1.2) (BD b.1.2 b.1.1.2) b.2)
        EIn2 (encList encBits) := by
      have := hT.comp ha; have := hm.comp ha; fun_prop
    have hcnt : ComputableInPolyTime (fun b : ((List Bool × ℕ) × List Bool) × List Bool =>
        (BitString.listRows (ampEncTrials ℓ b.1.1.2) (BD b.1.2 b.1.1.2) b.2).countP
          (fun c => decide (evalD (b.1.2, b.1.1.2) c = b.1.1.1))) EIn2 encUnary := by
      refine ComputableInPolyTime.countPWithInput hrows ?_
      have hb := ComputableInPolyTime.fst EIn2 encBits
      have hc := ComputableInPolyTime.snd EIn2 encBits
      have hbeq := ComputableInPolyTime.beq
        (hevalD_3.comp (((he.comp (ha.comp hb)).prod (hn.comp (ha.comp hb))).prod hc))
        (hx.comp (ha.comp hb))
      convert hbeq using 1
      funext p; apply Bool.eq_iff_iff.mpr; simp [beq_iff_eq]
    have hcond : ComputableInPolyTime (fun b : ((List Bool × ℕ) × List Bool) × List Bool =>
        decide (19 * ampEncTrials ℓ b.1.1.2 ≤ 32 *
          (BitString.listRows (ampEncTrials ℓ b.1.1.2) (BD b.1.2 b.1.1.2) b.2).countP
            (fun c => decide (evalD (b.1.2, b.1.1.2) c = b.1.1.1)))) EIn2 encBool :=
      ComputableInPolyTime.unary_le' (ComputableInPolyTime.unary_mul' (.const 19) (hT.comp ha))
        (ComputableInPolyTime.unary_mul' (.const 32) hcnt)
    have hT_out : ComputableInPolyTime (fun b : ((List Bool × ℕ) × List Bool) × List Bool =>
        false :: b.1.2) EIn2 encBits :=
      ComputableInPolyTime.listToBits.comp ((ComputableInPolyTime.cons encBool).comp
        ((ComputableInPolyTime.const false).prod (ComputableInPolyTime.bitsToList.comp
          (he.comp ha))))
    have hF_out : ComputableInPolyTime (fun b : ((List Bool × ℕ) × List Bool) × List Bool =>
        true :: b.1.1.1) EIn2 encBits :=
      ComputableInPolyTime.listToBits.comp ((ComputableInPolyTime.cons encBool).comp
        ((ComputableInPolyTime.const true).prod (ComputableInPolyTime.bitsToList.comp
          (hx.comp ha))))
    exact hcond.ite_decide hT_out hF_out
  have hDec'_ppt : IsPPTOn (encPair encBits encUnary) encBits Dec' := by
    let EIn := encPair encBits encUnary
    have hc := ComputableInPolyTime.fst encBits encUnary
    have hn := ComputableInPolyTime.snd encBits encUnary
    have he := ComputableInPolyTime.bitsDropWithInput hc (.const 1)
    have hR : ComputableInPolyTime (fun a : List Bool × ℕ => ampDecTrials a.2) EIn encUnary := by
      unfold ampDecTrials; fun_prop
    have hm := hBD_comp.comp (he.prod hn)
    have hRm : ComputableInPolyTime (fun a : List Bool × ℕ =>
        ampDecTrials a.2 * BD (a.1.drop 1) a.2) EIn encUnary := hR.unary_mul' hm
    dsimp only [Dec']
    simp only [bind_pure_comp]
    refine IsPPTOn.map_with hRm.sampleList ?_
    let EIn2 := encPair EIn encBits
    have ha := ComputableInPolyTime.fst EIn encBits
    have hcoins := ComputableInPolyTime.snd EIn encBits
    have hrows : ComputableInPolyTime
        (fun b : (List Bool × ℕ) × List Bool =>
          BitString.listRows (ampDecTrials b.1.2) (BD (b.1.1.drop 1) b.1.2) b.2)
        EIn2 (encList encBits) := by
      have := hR.comp ha; have := hm.comp ha; fun_prop
    have houts : ComputableInPolyTime (fun b : (List Bool × ℕ) × List Bool =>
        (BitString.listRows (ampDecTrials b.1.2) (BD (b.1.1.drop 1) b.1.2) b.2).map
          (fun c => evalD (b.1.1.drop 1, b.1.2) c)) EIn2 (encList encBits) := by
      refine ComputableInPolyTime.mapWithInput hrows ?_
      have hb := ComputableInPolyTime.fst EIn2 encBits
      have hcb := ComputableInPolyTime.snd EIn2 encBits
      exact hevalD_3.comp (((he.comp (ha.comp hb)).prod (hn.comp (ha.comp hb))).prod hcb)
    have hmaj := computableInPolyTime_majorityBitString.comp' houts
    have hEmpty : ComputableInPolyTime (fun b : (List Bool × ℕ) × List Bool => b.1.1.isEmpty)
        EIn2 encBool := ComputableInPolyTime.bitsIsEmpty.comp (hc.comp ha)
    have hHead : ComputableInPolyTime (fun b : (List Bool × ℕ) × List Bool => b.1.1.getD 0 false)
        EIn2 encBool := ComputableInPolyTime.bitsGetDWithInput (hc.comp ha) (.const 0) false
    have hDrop : ComputableInPolyTime (fun b : (List Bool × ℕ) × List Bool => b.1.1.drop 1)
        EIn2 encBits := he.comp ha
    exact hEmpty.ite (.const []) (hHead.ite hDrop hmaj)
  -- Per-codeword helper facts
  have hdec_good : ∀ (n : ℕ) (x e : List Bool),
      9 / 16 ≤ ((ProbComp.eval (Dec₀ (e, n))) x).toReal →
      1 - 1 / (4 * (2 : ℝ) ^ n) ≤ ((ProbComp.eval (Dec' (false :: e, n))) x).toReal := by
    intro n x e hq
    let R := ampDecTrials n
    let m := BD e n
    let pred : List Bool → Bool := fun c => decide (evalD (e, n) c = x)
    have hp_eq : (((BitString.uniformList m).map pred) true).toReal =
        ((ProbComp.eval (Dec₀ (e, n))) x).toReal := by
      rw [hlawD (e, n) m (by rw [hBD_eq]), PMF.map_apply, PMF.map_apply]
      congr 1; exact tsum_congr fun c => by by_cases hc : evalD (e, n) c = x <;>
        simp [pred, hc, eq_comm]
    have htail := chernoff_ampDec_tail_le n pred m
    rw [hp_eq] at htail
    have hR_pos : 0 < R := by dsimp [R, ampDecTrials]; omega
    have hmap_eq : (ProbComp.eval (Dec' (false :: e, n))) =
        (BitString.uniformList (R * m)).map fun coins =>
          majorityBitString ((BitString.listRows R m coins).map fun c => evalD (e, n) c) := by
      simp [Dec', R, m, BitString.eval_sampleList]
    have hge : 1 - 1 / (4 * (2 : ℝ) ^ n) ≤
        (((BitString.uniformList (R * m)).map fun w =>
          decide (¬ (1 / 32 : ℝ) * (R : ℝ) ≤
            |(((BitString.listRows R m w).countP (fun r => pred r) : ℕ) : ℝ) -
              ((ProbComp.eval (Dec₀ (e, n))) x).toReal * (R : ℝ)|)) true).toReal := by
      have hcomp := Probability.PMF.map_not_true (BitString.uniformList (R * m))
        fun w => decide ((1 / 32 : ℝ) * (R : ℝ) ≤
          |(((BitString.listRows R m w).countP (fun r => pred r) : ℕ) : ℝ) -
            ((ProbComp.eval (Dec₀ (e, n))) x).toReal * (R : ℝ)|)
      have hcomp' :
          ((BitString.uniformList (R * m)).map fun w =>
            decide (¬ (1 / 32 : ℝ) * (R : ℝ) ≤
              |(((BitString.listRows R m w).countP (fun r => pred r) : ℕ) : ℝ) -
                ((ProbComp.eval (Dec₀ (e, n))) x).toReal * (R : ℝ)|)) =
          ((BitString.uniformList (R * m)).map fun w =>
            !decide ((1 / 32 : ℝ) * (R : ℝ) ≤
              |(((BitString.listRows R m w).countP (fun r => pred r) : ℕ) : ℝ) -
                ((ProbComp.eval (Dec₀ (e, n))) x).toReal * (R : ℝ)|)) := rfl
      rw [hcomp', hcomp, ENNReal.toReal_sub_of_le (PMF.coe_le_one _ _) ENNReal.one_ne_top,
        ENNReal.toReal_one]
      linarith
    refine hge.trans (ENNReal.toReal_mono (PMF.apply_ne_top _ _) ?_)
    rw [hmap_eq, PMF.map_apply, PMF.map_apply]
    refine tsum_le_tsum fun coins => ?_
    by_cases hgood : ¬ (1 / 32 : ℝ) * (R : ℝ) ≤
        |(((BitString.listRows R m coins).countP (fun r => pred r) : ℕ) : ℝ) -
          ((ProbComp.eval (Dec₀ (e, n))) x).toReal * (R : ℝ)|
    · have habs := abs_sub_lt_iff.mp (lt_of_not_ge hgood)
      have hR0 : (0 : ℝ) < (R : ℝ) := Nat.cast_pos.mpr hR_pos
      have hqR : (9 / 16 : ℝ) * (R : ℝ) ≤ ((ProbComp.eval (Dec₀ (e, n))) x).toReal * (R : ℝ) :=
        mul_le_mul_of_nonneg_right hq hR0.le
      have hcnt_gt : (R : ℝ) / 2 <
          (((BitString.listRows R m coins).countP (fun r => pred r) : ℕ) : ℝ) := by
            linarith [habs.1]
      have hcnt_nat : R < 2 * ((BitString.listRows R m coins).map
          (fun c => evalD (e, n) c)).count x := by
        have heq_cnt : ((BitString.listRows R m coins).map
            (fun c => evalD (e, n) c)).count x =
            (BitString.listRows R m coins).countP (fun r => pred r) := by
          rw [List.count_eq_countP, List.countP_map]
          exact List.countP_congr fun r _ => by simp [pred]
        rw [heq_cnt]
        exact_mod_cast (by linarith : (R : ℝ) <
          2 * (((BitString.listRows R m coins).countP (fun r => pred r) : ℕ) : ℝ))
      have hlen_rows : ((BitString.listRows R m coins).map
          (fun c => evalD (e, n) c)).length = R := by simp [BitString.length_listRows]
      have hmaj := majorityBitString_eq_of_two_mul_count_gt (by rw [hlen_rows]; exact hcnt_nat)
      simp only [(decide_eq_true_eq.mpr hgood).symm, hmaj.symm, ↓reduceIte, le_rfl]
    · have hneg : ¬ (true = decide (¬ (1 / 32 : ℝ) * (R : ℝ) ≤
          |(((BitString.listRows R m coins).countP (fun r => pred r) : ℕ) : ℝ) -
            ((ProbComp.eval (Dec₀ (e, n))) x).toReal * (R : ℝ)|)) :=
        fun h => hgood (decide_eq_true_eq.mp h.symm)
      simp only [hneg, ↓reduceIte, zero_le]
  have hest_lt_of_bad : ∀ (n : ℕ) (x e : List Bool),
      ((ProbComp.eval (Dec₀ (e, n))) x).toReal < 9 / 16 →
      (((BitString.uniformList (ampEncTrials ℓ n * BD e n)).map fun coins =>
        decide (19 * ampEncTrials ℓ n ≤
          32 * (BitString.listRows (ampEncTrials ℓ n) (BD e n) coins).countP
            (fun c => decide (evalD (e, n) c = x)))) true).toReal ≤
        1 / (4 * (2 : ℝ) ^ n * ((ℓ n + 1 : ℕ) : ℝ)) := by
    intro n x e hq
    let T := ampEncTrials ℓ n
    let m := BD e n
    let pred : List Bool → Bool := fun c => decide (evalD (e, n) c = x)
    have hp_eq : (((BitString.uniformList m).map pred) true).toReal =
        ((ProbComp.eval (Dec₀ (e, n))) x).toReal := by
      rw [hlawD (e, n) m (by rw [hBD_eq]), PMF.map_apply, PMF.map_apply]
      congr 1; exact tsum_congr fun c => by by_cases hc : evalD (e, n) c = x <;>
        simp [pred, hc, eq_comm]
    have htail := chernoff_ampEnc_tail_le ℓ n pred m
    rw [hp_eq] at htail
    refine le_trans (ENNReal.toReal_mono (PMF.apply_ne_top _ _) ?_) htail
    rw [PMF.map_apply, PMF.map_apply]
    refine tsum_le_tsum fun coins => ?_
    by_cases hev : 19 * T ≤ 32 * (BitString.listRows T m coins).countP (fun r => pred r)
    · have hreal : (19 : ℝ) * (T : ℝ) ≤
          32 * (((BitString.listRows T m coins).countP (fun r => pred r) : ℕ) : ℝ) := by
        exact_mod_cast hev
      have hdiff : (1 / 32 : ℝ) * (T : ℝ) ≤
          |(((BitString.listRows T m coins).countP (fun r => pred r) : ℕ) : ℝ) -
            ((ProbComp.eval (Dec₀ (e, n))) x).toReal * (T : ℝ)| := by
        have hpT := mul_le_mul_of_nonneg_right hq.le (Nat.cast_nonneg T)
        exact (by linarith : (1 / 32 : ℝ) * (T : ℝ) ≤
          (((BitString.listRows T m coins).countP (fun r => pred r) : ℕ) : ℝ) -
            ((ProbComp.eval (Dec₀ (e, n))) x).toReal * (T : ℝ)).trans (le_abs_self _)
      dsimp only [T, m, pred] at hev hdiff ⊢
      simp only [decide_eq_true hev, decide_eq_true hdiff, ↓reduceIte]
      exact le_rfl
    · dsimp only [T, m, pred] at hev ⊢
      have hneg : ¬ (true = decide (19 * ampEncTrials ℓ n ≤
          32 * (BitString.listRows (ampEncTrials ℓ n) (BD e n) coins).countP
            (fun r => decide (evalD (e, n) r = x)))) :=
        fun h => hev (decide_eq_true_eq.mp h.symm)
      simp only [hneg, ↓reduceIte]
      exact zero_le
  have hest_ge_of_good : ∀ (n : ℕ) (x e : List Bool),
      5 / 8 ≤ ((ProbComp.eval (Dec₀ (e, n))) x).toReal →
      (((BitString.uniformList (ampEncTrials ℓ n * BD e n)).map fun coins =>
        decide (¬ 19 * ampEncTrials ℓ n ≤
          32 * (BitString.listRows (ampEncTrials ℓ n) (BD e n) coins).countP
            (fun c => decide (evalD (e, n) c = x)))) true).toReal ≤
        1 / (4 * (2 : ℝ) ^ n * ((ℓ n + 1 : ℕ) : ℝ)) := by
    intro n x e hq
    let T := ampEncTrials ℓ n
    let m := BD e n
    let pred : List Bool → Bool := fun c => decide (evalD (e, n) c = x)
    have hp_eq : (((BitString.uniformList m).map pred) true).toReal =
        ((ProbComp.eval (Dec₀ (e, n))) x).toReal := by
      rw [hlawD (e, n) m (by rw [hBD_eq]), PMF.map_apply, PMF.map_apply]
      congr 1; exact tsum_congr fun c => by by_cases hc : evalD (e, n) c = x <;>
        simp [pred, hc, eq_comm]
    have htail := chernoff_ampEnc_tail_le ℓ n pred m
    rw [hp_eq] at htail
    refine le_trans (ENNReal.toReal_mono (PMF.apply_ne_top _ _) ?_) htail
    rw [PMF.map_apply, PMF.map_apply]
    refine tsum_le_tsum fun coins => ?_
    by_cases hev : ¬ 19 * T ≤ 32 * (BitString.listRows T m coins).countP (fun r => pred r)
    · have hlt : 32 * (BitString.listRows T m coins).countP (fun r => pred r) < 19 * T := by omega
      have hreal : 32 * (((BitString.listRows T m coins).countP (fun r => pred r) : ℕ) : ℝ) <
          (19 : ℝ) * (T : ℝ) := by exact_mod_cast hlt
      have hdiff : (1 / 32 : ℝ) * (T : ℝ) ≤
          |(((BitString.listRows T m coins).countP (fun r => pred r) : ℕ) : ℝ) -
            ((ProbComp.eval (Dec₀ (e, n))) x).toReal * (T : ℝ)| := by
        have hpT := mul_le_mul_of_nonneg_right hq (Nat.cast_nonneg T)
        exact (by linarith : (1 / 32 : ℝ) * (T : ℝ) ≤
          ((ProbComp.eval (Dec₀ (e, n))) x).toReal * (T : ℝ) -
            (((BitString.listRows T m coins).countP (fun r => pred r) : ℕ) : ℝ)).trans
          (by rw [← neg_sub]; exact neg_le_abs _)
      dsimp only [T, m, pred] at hev hdiff ⊢
      simp only [decide_eq_true hev, decide_eq_true hdiff, ↓reduceIte]
      exact le_rfl
    · dsimp only [T, m, pred] at hev ⊢
      have hneg : ¬ (true = decide (¬ 19 * ampEncTrials ℓ n ≤
          32 * (BitString.listRows (ampEncTrials ℓ n) (BD e n) coins).countP
            (fun r => decide (evalD (e, n) r = x)))) :=
        fun h => hev (decide_eq_true_eq.mp h.symm)
      simp only [hneg, ↓reduceIte]
      exact zero_le
  -- Shared representation of E[|Enc'(x, n)|]
  have hEnc'_exp : ∀ (n : ℕ) (x : List Bool),
      (∑' cw, (ProbComp.eval (Enc' (x, n)) cw).toReal * (cw.length : ℝ)) =
      ∑' e : List Bool, (ProbComp.eval (Enc₀ (x, n)) e).toReal *
        ((1 - (((BitString.uniformList (ampEncTrials ℓ n * BD e n)).map fun coins =>
          decide (¬ 19 * ampEncTrials ℓ n ≤
            32 * (BitString.listRows (ampEncTrials ℓ n) (BD e n) coins).countP
              (fun c => decide (evalD (e, n) c = x)))) true).toReal) *
            ((e.length + 1 : ℕ) : ℝ) +
          (((BitString.uniformList (ampEncTrials ℓ n * BD e n)).map fun coins =>
            decide (¬ 19 * ampEncTrials ℓ n ≤
              32 * (BitString.listRows (ampEncTrials ℓ n) (BD e n) coins).countP
                (fun c => decide (evalD (e, n) c = x)))) true).toReal *
            ((x.length + 1 : ℕ) : ℝ)) := by
    intro n x
    let kEnc : List Bool → PMF (List Bool) := fun e =>
      (BitString.uniformList (ampEncTrials ℓ n * BD e n)).map fun coins =>
        if 19 * ampEncTrials ℓ n ≤
            32 * (BitString.listRows (ampEncTrials ℓ n) (BD e n) coins).countP
              (fun c => decide (evalD (e, n) c = x)) then
          false :: e
        else true :: x
    have hk_fin : ∀ e ∈ (ProbComp.eval (Enc₀ (x, n))).support, (kEnc e).support.Finite := by
      intro e _
      exact ((Set.finite_singleton (true :: x)).insert (false :: e)).subset
        fun cw hcw => by
          rw [PMF.mem_support_map_iff] at hcw
          rcases hcw with ⟨_, _, rfl⟩
          split_ifs <;> simp
    have hbind_eq : ProbComp.eval (Enc' (x, n)) = (ProbComp.eval (Enc₀ (x, n))).bind kEnc := by
      dsimp only [Enc', kEnc]
      rw [ProbComp.eval_bind]
      congr 1; funext e
      rw [ProbComp.eval_bind, BitString.eval_sampleList]
      change (BitString.uniformList _).bind _ = (BitString.uniformList _).bind _
      congr 1
    rw [hbind_eq, tsum_pmf_bind_expect _ kEnc (isPPTOn_eval_finite_support hEnc₀ (x, n))
      hk_fin]
    refine tsum_congr fun e => ?_
    congr 1
    have hterm :
        (∑' cw : List Bool, (kEnc e cw).toReal * (cw.length : ℝ)) =
        ∑' coins : List Bool, (BitString.uniformList (ampEncTrials ℓ n * BD e n) coins).toReal *
          (((if 19 * ampEncTrials ℓ n ≤
                32 * (BitString.listRows (ampEncTrials ℓ n) (BD e n) coins).countP
                  (fun c => decide (evalD (e, n) c = x)) then
              false :: e
            else true :: x).length : ℕ) : ℝ) := by
      have hk_eq : kEnc e = (BitString.uniformList (ampEncTrials ℓ n * BD e n)).bind
          (fun coins => PMF.pure (if 19 * ampEncTrials ℓ n ≤
              32 * (BitString.listRows (ampEncTrials ℓ n) (BD e n) coins).countP
                (fun c => decide (evalD (e, n) c = x)) then
            false :: e
          else true :: x)) := rfl
      have hu_fin : (BitString.uniformList (ampEncTrials ℓ n * BD e n)).support.Finite := by
        refine ((Set.finite_univ :
          (Set.univ : Set (BitString (ampEncTrials ℓ n * BD e n))).Finite).image List.ofFn).subset
            fun w hw => ?_
        exact ⟨BitString.ofList _ w, Set.mem_univ _,
          BitString.ofFn_ofList (BitString.length_of_mem_support_uniformList hw)⟩
      rw [hk_eq, tsum_pmf_bind_expect _ _ hu_fin (fun _ _ => by simp)]
      refine tsum_congr fun coins => ?_
      congr 1
      rw [tsum_eq_single (if 19 * ampEncTrials ℓ n ≤
            32 * (BitString.listRows (ampEncTrials ℓ n) (BD e n) coins).countP
              (fun c => decide (evalD (e, n) c = x)) then false :: e else true :: x)
          (fun b hb => by rw [PMF.pure_apply]; simp [hb])]
      rw [PMF.pure_apply, ite_eq_left rfl, ENNReal.toReal_one, one_mul]
    rw [hterm]
    let pFail := (((BitString.uniformList (ampEncTrials ℓ n * BD e n)).map fun coins =>
      decide (¬ 19 * ampEncTrials ℓ n ≤
        32 * (BitString.listRows (ampEncTrials ℓ n) (BD e n) coins).countP
          (fun c => decide (evalD (e, n) c = x)))) true).toReal
    have hpFail_eq : pFail =
        ∑' coins : List Bool,
          if ¬ 19 * ampEncTrials ℓ n ≤
              32 * (BitString.listRows (ampEncTrials ℓ n) (BD e n) coins).countP
                (fun c => decide (evalD (e, n) c = x)) then
            (BitString.uniformList (ampEncTrials ℓ n * BD e n) coins).toReal
          else 0 := by
      dsimp only [pFail]
      rw [pmf_map_decide_true_eq_tsum]
      refine tsum_congr fun coins => ?_
      simp only [decide_eq_true_eq]
    have hpPass_eq : 1 - pFail =
        ∑' coins : List Bool,
          if 19 * ampEncTrials ℓ n ≤
              32 * (BitString.listRows (ampEncTrials ℓ n) (BD e n) coins).countP
                (fun c => decide (evalD (e, n) c = x)) then
            (BitString.uniformList (ampEncTrials ℓ n * BD e n) coins).toReal
          else 0 := by
      have hcomp := Probability.PMF.map_not_true (BitString.uniformList (ampEncTrials ℓ n * BD e n))
        fun coins => decide (19 * ampEncTrials ℓ n ≤
          32 * (BitString.listRows (ampEncTrials ℓ n) (BD e n) coins).countP
            (fun c => decide (evalD (e, n) c = x)))
      have hpF_not : pFail = 1 -
          (((BitString.uniformList (ampEncTrials ℓ n * BD e n)).map fun coins =>
            decide (19 * ampEncTrials ℓ n ≤
              32 * (BitString.listRows (ampEncTrials ℓ n) (BD e n) coins).countP
                (fun c => decide (evalD (e, n) c = x)))) true).toReal := by
        have heq :
            ((BitString.uniformList (ampEncTrials ℓ n * BD e n)).map fun coins =>
              decide (¬ 19 * ampEncTrials ℓ n ≤
                32 * (BitString.listRows (ampEncTrials ℓ n) (BD e n) coins).countP
                  (fun c => decide (evalD (e, n) c = x)))) =
            ((BitString.uniformList (ampEncTrials ℓ n * BD e n)).map fun coins =>
              !decide (19 * ampEncTrials ℓ n ≤
                32 * (BitString.listRows (ampEncTrials ℓ n) (BD e n) coins).countP
                  (fun c => decide (evalD (e, n) c = x)))) := rfl
        dsimp only [pFail]
        rw [heq, hcomp, ENNReal.toReal_sub_of_le (PMF.coe_le_one _ _) ENNReal.one_ne_top,
          ENNReal.toReal_one]
      rw [hpF_not, sub_sub_cancel, pmf_map_decide_true_eq_tsum]
      refine tsum_congr fun coins => ?_
      simp only [decide_eq_true_eq]
    dsimp only [pFail] at hpFail_eq hpPass_eq
    have hsPass : Summable fun coins : List Bool =>
        if 19 * ampEncTrials ℓ n ≤
            32 * (BitString.listRows (ampEncTrials ℓ n) (BD e n) coins).countP
              (fun c => decide (evalD (e, n) c = x)) then
          (BitString.uniformList (ampEncTrials ℓ n * BD e n) coins).toReal
        else 0 := by
      refine Summable.of_nonneg_of_le
        (fun _ => by split_ifs <;> first | exact le_rfl | exact ENNReal.toReal_nonneg)
        (fun c => by split_ifs <;> first | exact le_rfl | exact ENNReal.toReal_nonneg)
        (Cslib.Probability.PMF.summable_toReal
          (BitString.uniformList (ampEncTrials ℓ n * BD e n)))
    have hsFail : Summable fun coins : List Bool =>
        if ¬ 19 * ampEncTrials ℓ n ≤
            32 * (BitString.listRows (ampEncTrials ℓ n) (BD e n) coins).countP
              (fun c => decide (evalD (e, n) c = x)) then
          (BitString.uniformList (ampEncTrials ℓ n * BD e n) coins).toReal
        else 0 := by
      refine Summable.of_nonneg_of_le
        (fun _ => by split_ifs <;> first | exact le_rfl | exact ENNReal.toReal_nonneg)
        (fun c => by split_ifs <;> first | exact le_rfl | exact ENNReal.toReal_nonneg)
        (Cslib.Probability.PMF.summable_toReal
          (BitString.uniformList (ampEncTrials ℓ n * BD e n)))
    rw [hpPass_eq, hpFail_eq, ← tsum_mul_right, ← tsum_mul_right,
      ← (hsPass.mul_right _).tsum_add (hsFail.mul_right _)]
    refine tsum_congr fun coins => ?_
    split_ifs <;> simp
  refine ⟨Enc', Dec', hEnc'_ppt, hDec'_ppt, ?_, ?_, ?_, ?_⟩
  · -- (1) Worst-case correctness ≥ 1 - 2^{-n}
    intro n x
    have hfail_le :
        1 - (((ProbComp.eval (Enc' (x, n))).bind fun cw =>
          (ProbComp.eval (Dec' (cw, n))).map fun x' => decide (x' = x)) true).toReal ≤
        1 / (2 : ℝ) ^ n := by
      have hnot :
          1 - (((ProbComp.eval (Enc' (x, n))).bind fun cw =>
            (ProbComp.eval (Dec' (cw, n))).map fun x' => decide (x' = x)) true).toReal =
          (((ProbComp.eval (Enc' (x, n))).bind fun cw =>
            (ProbComp.eval (Dec' (cw, n))).map fun x' => decide (x' ≠ x)) true).toReal := by
        have h1 := Probability.PMF.map_not_true
          ((ProbComp.eval (Enc' (x, n))).bind fun cw => ProbComp.eval (Dec' (cw, n)))
          fun x' => decide (x' = x)
        have heq :
            ((ProbComp.eval (Enc' (x, n))).bind fun cw =>
              (ProbComp.eval (Dec' (cw, n))).map fun x' => decide (x' ≠ x)) =
            (((ProbComp.eval (Enc' (x, n))).bind fun cw =>
              ProbComp.eval (Dec' (cw, n))).map fun x' => !decide (x' = x)) := by
          rw [PMF.map_bind]; simp only [decide_not]
        have h2 :
            (((ProbComp.eval (Enc' (x, n))).bind fun cw => ProbComp.eval (Dec' (cw, n))).map
              fun x' => decide (x' = x)) =
            ((ProbComp.eval (Enc' (x, n))).bind fun cw =>
              (ProbComp.eval (Dec' (cw, n))).map fun x' => decide (x' = x)) := by
          rw [PMF.map_bind]
        rw [heq, h1, h2, ENNReal.toReal_sub_of_le (PMF.coe_le_one _ _) ENNReal.one_ne_top,
          ENNReal.toReal_one]
      rw [hnot]
      let pFailE : List Bool → ℝ≥0∞ := fun e =>
        ((BitString.uniformList (ampEncTrials ℓ n * BD e n)).bind fun coins =>
          if 19 * ampEncTrials ℓ n ≤
              32 * (BitString.listRows (ampEncTrials ℓ n) (BD e n) coins).countP
                (fun c => decide (evalD (e, n) c = x)) then
            ((ProbComp.eval (Dec' (false :: e, n))).map fun x' => decide (x' ≠ x))
          else
            ((ProbComp.eval (Dec' (true :: x, n))).map fun x' => decide (x' ≠ x))) true
      have htrue_zero :
          ((ProbComp.eval (Dec' (true :: x, n))).map fun x' => decide (x' ≠ x)) true = 0 := by
        dsimp only [Dec']
        rw [ProbComp.eval_bind, BitString.eval_sampleList]
        simp only [List.isEmpty_cons, Bool.false_eq_true, ↓reduceIte, List.getD_cons_zero,
          List.drop_succ_cons, List.drop_zero, ProbComp.eval_pure]
        rw [PMF.bind_const, PMF.map_apply]
        simp [PMF.pure_apply]
      have hpFail_le : ∀ e : List Bool, (pFailE e).toReal ≤
          1 / (4 * (2 : ℝ) ^ n * ((ℓ n + 1 : ℕ) : ℝ)) + 1 / (4 * (2 : ℝ) ^ n) := by
        intro e
        by_cases hq : ((ProbComp.eval (Dec₀ (e, n))) x).toReal < 9 / 16
        · have hest := hest_lt_of_bad n x e hq
          have hle1 : (pFailE e).toReal ≤
              (((BitString.uniformList (ampEncTrials ℓ n * BD e n)).map fun coins =>
                decide (19 * ampEncTrials ℓ n ≤
                  32 * (BitString.listRows (ampEncTrials ℓ n) (BD e n) coins).countP
                    (fun c => decide (evalD (e, n) c = x)))) true).toReal := by
            refine ENNReal.toReal_mono (PMF.apply_ne_top _ _) ?_
            dsimp only [pFailE]
            rw [PMF.bind_apply]
            conv_rhs => rw [PMF.map_apply]
            refine tsum_le_tsum fun coins => ?_
            by_cases hif : 19 * ampEncTrials ℓ n ≤
                32 * (BitString.listRows (ampEncTrials ℓ n) (BD e n) coins).countP
                  (fun c => decide (evalD (e, n) c = x))
            · simp only [hif, (decide_eq_true_eq.mpr hif).symm, ↓reduceIte]
              exact (mul_le_mul_of_nonneg_left (PMF.coe_le_one _ true) zero_le).trans_eq
                (mul_one _)
            · simp only [hif, ↓reduceIte, htrue_zero, mul_zero, zero_le]
          exact hle1.trans (hest.trans (le_add_of_nonneg_right (by positivity)))
        · have hq' : 9 / 16 ≤ ((ProbComp.eval (Dec₀ (e, n))) x).toReal := le_of_not_gt hq
          have hdec := hdec_good n x e hq'
          have hdec_fail :
              (((ProbComp.eval (Dec' (false :: e, n))).map fun x' => decide (x' ≠ x)) true).toReal ≤
                1 / (4 * (2 : ℝ) ^ n) := by
            have h1 := Probability.PMF.map_not_true (ProbComp.eval (Dec' (false :: e, n)))
              fun x' => decide (x' = x)
            have heq :
                ((ProbComp.eval (Dec' (false :: e, n))).map fun x' => decide (x' ≠ x)) =
                ((ProbComp.eval (Dec' (false :: e, n))).map fun x' => !decide (x' = x)) := rfl
            have h2 :
                (((ProbComp.eval (Dec' (false :: e, n))).map fun x' =>
                  decide (x' = x)) true).toReal =
                ((ProbComp.eval (Dec' (false :: e, n))) x).toReal := by
              rw [PMF.map_apply, tsum_eq_single x]
              · simp
              · intro x' hx'; simp [hx']
            rw [heq, h1, ENNReal.toReal_sub_of_le (PMF.coe_le_one _ _) ENNReal.one_ne_top,
              ENNReal.toReal_one, h2]
            linarith
          have hle1 : (pFailE e).toReal ≤
              (((ProbComp.eval (Dec' (false :: e, n))).map fun x' =>
                decide (x' ≠ x)) true).toReal := by
            refine ENNReal.toReal_mono (PMF.apply_ne_top _ _) ?_
            dsimp only [pFailE]
            rw [PMF.bind_apply]
            have hpt : ∀ coins,
                BitString.uniformList (ampEncTrials ℓ n * BD e n) coins *
                  (if 19 * ampEncTrials ℓ n ≤
                      32 * (BitString.listRows (ampEncTrials ℓ n) (BD e n) coins).countP
                        (fun c => decide (evalD (e, n) c = x)) then
                    ((ProbComp.eval (Dec' (false :: e, n))).map fun x' => decide (x' ≠ x))
                  else
                    ((ProbComp.eval (Dec' (true :: x, n))).map fun x' => decide (x' ≠ x))) true ≤
                BitString.uniformList (ampEncTrials ℓ n * BD e n) coins *
                  ((ProbComp.eval (Dec' (false :: e, n))).map fun x' => decide (x' ≠ x)) true := by
              intro coins; split_ifs
              · exact le_rfl
              · simp only [htrue_zero, mul_zero, zero_le]
            refine (tsum_le_tsum hpt).trans_eq ?_
            rw [ENNReal.tsum_mul_right, PMF.tsum_coe, one_mul]
          exact hle1.trans (hdec_fail.trans (le_add_of_nonneg_left (by positivity)))
      have hbind_eq' :
          (((ProbComp.eval (Enc' (x, n))).bind fun cw =>
            (ProbComp.eval (Dec' (cw, n))).map fun x' => decide (x' ≠ x)) true).toReal =
          ∑' e : List Bool, (ProbComp.eval (Enc₀ (x, n)) e).toReal * (pFailE e).toReal := by
        have h1 :
            ((ProbComp.eval (Enc' (x, n))).bind fun cw =>
              (ProbComp.eval (Dec' (cw, n))).map fun x' => decide (x' ≠ x)) true =
            ∑' e : List Bool, ProbComp.eval (Enc₀ (x, n)) e * pFailE e := by
          dsimp only [Enc', pFailE]
          rw [ProbComp.eval_bind, PMF.bind_bind, PMF.bind_apply]
          refine tsum_congr fun e => ?_
          congr 1
          rw [ProbComp.eval_bind, BitString.eval_sampleList, PMF.bind_bind, PMF.bind_apply,
            PMF.bind_apply]
          refine tsum_congr fun coins =>
            congrArg (BitString.uniformList (ampEncTrials ℓ n * BD e n) coins * ·) ?_
          rw [ProbComp.eval_pure, PMF.pure_bind]
          by_cases hif : 19 * ampEncTrials ℓ n ≤
              32 * (BitString.listRows (ampEncTrials ℓ n) (BD e n) coins).countP
                (fun c => decide (evalD (e, n) c = x))
          · simp only [hif, ↓reduceIte]
          · simp only [hif, ↓reduceIte]
        rw [h1, ENNReal.tsum_toReal_eq (fun e => ENNReal.mul_ne_top (PMF.apply_ne_top _ _)
          (PMF.apply_ne_top _ _))]
        exact tsum_congr fun e => ENNReal.toReal_mul
      have hsum_le :
          ∑' e : List Bool, (ProbComp.eval (Enc₀ (x, n)) e).toReal * (pFailE e).toReal ≤
          1 / (4 * (2 : ℝ) ^ n * ((ℓ n + 1 : ℕ) : ℝ)) + 1 / (4 * (2 : ℝ) ^ n) := by
        let bound : ℝ := 1 / (4 * (2 : ℝ) ^ n * ((ℓ n + 1 : ℕ) : ℝ)) + 1 / (4 * (2 : ℝ) ^ n)
        have htsum_bd : ∑' e : List Bool, (ProbComp.eval (Enc₀ (x, n)) e).toReal * bound =
          bound := by rw [tsum_mul_right, tsum_pmf_toReal_eq_one, one_mul]
        change _ ≤ bound; rw [← htsum_bd]
        refine Summable.tsum_le_tsum (fun e => mul_le_mul_of_nonneg_left (hpFail_le e)
          ENNReal.toReal_nonneg) (isPPTOn_summable_expect hEnc₀ (x, n) _)
          ((Cslib.Probability.PMF.summable_toReal (ProbComp.eval (Enc₀ (x, n)))).mul_right bound)
      have hbound_le :
          1 / (4 * (2 : ℝ) ^ n * ((ℓ n + 1 : ℕ) : ℝ)) + 1 / (4 * (2 : ℝ) ^ n) ≤
            1 / (2 : ℝ) ^ n := by
        have hℓ1 : (1 : ℝ) ≤ ((ℓ n + 1 : ℕ) : ℝ) := by exact_mod_cast Nat.succ_pos (ℓ n)
        have h1 : 1 / (4 * (2 : ℝ) ^ n * ((ℓ n + 1 : ℕ) : ℝ)) ≤ 1 / (4 * (2 : ℝ) ^ n) := by
          refine one_div_le_one_div_of_le (by positivity) ?_
          simpa only [mul_one] using
            mul_le_mul_of_nonneg_left hℓ1 (by positivity : (0 : ℝ) ≤ 4 * (2 : ℝ) ^ n)
        have h2 : 1 / (4 * (2 : ℝ) ^ n) + 1 / (4 * (2 : ℝ) ^ n) = 1 / (2 * (2 : ℝ) ^ n) := by
          have : (2 : ℝ) ^ n ≠ 0 := by positivity
          field_simp; ring
        have h2n_nn : (0 : ℝ) ≤ (2 : ℝ) ^ n := pow_nonneg (by norm_num) n
        have h3 : 1 / (2 * (2 : ℝ) ^ n) ≤ 1 / (2 : ℝ) ^ n :=
          one_div_le_one_div_of_le (by positivity) (by linarith)
        linarith
      rw [hbind_eq']
      exact hsum_le.trans hbound_le
    linarith
  · -- (2) Expected length under error `δ_x` and `x.length = ℓ n`
    intro n x δ_x hxlen hδ_x hacc
    rw [hEnc'_exp n x]
    by_cases hδ_small : δ_x ≤ 7 / 16
    · have hp_bad_le :
          ∑' e : List Bool, (ProbComp.eval (Enc₀ (x, n)) e).toReal *
            (if ((ProbComp.eval (Dec₀ (e, n))) x).toReal < 5 / 8 then (1 : ℝ) else 0) ≤
          (8 / 3 : ℝ) * δ_x := by
        let q : List Bool → ℝ := fun e => ((ProbComp.eval (Dec₀ (e, n))) x).toReal
        have hacc_eq :
            ∑' e : List Bool, (ProbComp.eval (Enc₀ (x, n)) e).toReal * q e =
            (((ProbComp.eval (Enc₀ (x, n))).bind fun e =>
              (ProbComp.eval (Dec₀ (e, n))).map fun x' => decide (x' = x)) true).toReal := by
          have hb := tsum_pmf_bind_expect (ProbComp.eval (Enc₀ (x, n)))
            (fun e => (ProbComp.eval (Dec₀ (e, n))).map fun x' => decide (x' = x))
            (isPPTOn_eval_finite_support hEnc₀ (x, n))
            (fun _ _ => (Set.finite_univ : (Set.univ : Set Bool).Finite).subset (Set.subset_univ _))
            (fun b => if b then (1 : ℝ) else 0)
          have hL :
              (∑' b : Bool, ((((ProbComp.eval (Enc₀ (x, n))).bind fun e =>
                (ProbComp.eval (Dec₀ (e, n))).map fun x' => decide (x' = x)) b).toReal *
                (if b then (1 : ℝ) else 0))) =
              (((ProbComp.eval (Enc₀ (x, n))).bind fun e =>
                (ProbComp.eval (Dec₀ (e, n))).map fun x' => decide (x' = x)) true).toReal := by
            rw [tsum_fintype, Fintype.sum_bool]; simp
          have hR : ∀ e : List Bool,
              (∑' b : Bool, ((((ProbComp.eval (Dec₀ (e, n))).map fun x' =>
                decide (x' = x)) b).toReal * (if b then (1 : ℝ) else 0))) = q e := by
            intro e; rw [tsum_fintype, Fintype.sum_bool]
            simp only [ite_true, mul_one, q]
            rw [PMF.map_apply, tsum_eq_single x]
            · simp
            · intro x' hx'; simp [hx']
          simp_rw [hR] at hb; linarith
        have hupper :
            ∑' e : List Bool, (ProbComp.eval (Enc₀ (x, n)) e).toReal * q e ≤
            ∑' e : List Bool, (ProbComp.eval (Enc₀ (x, n)) e).toReal *
              (if q e < 5 / 8 then (5 / 8 : ℝ) else 1) := by
          refine Summable.tsum_le_tsum (fun e => mul_le_mul_of_nonneg_left (by
            split_ifs with hlt
            · exact hlt.le
            · exact PMF.toReal_apply_le_one _ _) ENNReal.toReal_nonneg)
            (isPPTOn_summable_expect hEnc₀ (x, n) q) (isPPTOn_summable_expect hEnc₀ (x, n) _)
        have hdecomp :
            ∑' e : List Bool, (ProbComp.eval (Enc₀ (x, n)) e).toReal *
              (if q e < 5 / 8 then (5 / 8 : ℝ) else 1) =
            1 - (3 / 8 : ℝ) * ∑' e : List Bool, (ProbComp.eval (Enc₀ (x, n)) e).toReal *
              (if q e < 5 / 8 then (1 : ℝ) else 0) := by
          have h1 :
              ∑' e : List Bool, (ProbComp.eval (Enc₀ (x, n)) e).toReal *
                (if q e < 5 / 8 then (5 / 8 : ℝ) else 1) +
              (3 / 8 : ℝ) * ∑' e : List Bool, (ProbComp.eval (Enc₀ (x, n)) e).toReal *
                (if q e < 5 / 8 then (1 : ℝ) else 0) = 1 := by
            rw [← tsum_mul_left, ← (isPPTOn_summable_expect hEnc₀ (x, n) _).tsum_add
              ((isPPTOn_summable_expect hEnc₀ (x, n) _).mul_left _)]
            have hpt : ∀ e : List Bool,
                (ProbComp.eval (Enc₀ (x, n)) e).toReal * (if q e < 5 / 8 then (5 / 8 : ℝ) else 1) +
                  (3 / 8 : ℝ) * ((ProbComp.eval (Enc₀ (x, n)) e).toReal *
                    (if q e < 5 / 8 then (1 : ℝ) else 0)) =
                (ProbComp.eval (Enc₀ (x, n)) e).toReal := fun e => by
              split_ifs <;> ring
            simp_rw [hpt, tsum_pmf_toReal_eq_one]
          linarith
        linarith
      have hfail_total :
          ∑' e : List Bool, (ProbComp.eval (Enc₀ (x, n)) e).toReal *
            (((BitString.uniformList (ampEncTrials ℓ n * BD e n)).map fun coins =>
              decide (¬ 19 * ampEncTrials ℓ n ≤
                32 * (BitString.listRows (ampEncTrials ℓ n) (BD e n) coins).countP
                  (fun c => decide (evalD (e, n) c = x)))) true).toReal ≤
          (8 / 3 : ℝ) * δ_x + 1 / (4 * (2 : ℝ) ^ n * ((ℓ n + 1 : ℕ) : ℝ)) := by
        have hpt :
            ∑' e : List Bool, (ProbComp.eval (Enc₀ (x, n)) e).toReal *
              (((BitString.uniformList (ampEncTrials ℓ n * BD e n)).map fun coins =>
                decide (¬ 19 * ampEncTrials ℓ n ≤
                  32 * (BitString.listRows (ampEncTrials ℓ n) (BD e n) coins).countP
                    (fun c => decide (evalD (e, n) c = x)))) true).toReal ≤
            ∑' e : List Bool, (ProbComp.eval (Enc₀ (x, n)) e).toReal *
              ((if ((ProbComp.eval (Dec₀ (e, n))) x).toReal < 5 / 8 then (1 : ℝ) else 0) +
                1 / (4 * (2 : ℝ) ^ n * ((ℓ n + 1 : ℕ) : ℝ))) := by
          refine Summable.tsum_le_tsum (fun e => mul_le_mul_of_nonneg_left (by
            by_cases hlt : ((ProbComp.eval (Dec₀ (e, n))) x).toReal < 5 / 8
            · simp only [hlt, ↓reduceIte]
              have := PMF.toReal_apply_le_one
                ((BitString.uniformList (ampEncTrials ℓ n * BD e n)).map fun coins =>
                  decide (¬ 19 * ampEncTrials ℓ n ≤
                    32 * (BitString.listRows (ampEncTrials ℓ n) (BD e n) coins).countP
                      (fun c => decide (evalD (e, n) c = x)))) true
              linarith [show (0 : ℝ) ≤ 1 / (4 * (2 : ℝ) ^ n * ((ℓ n + 1 : ℕ) : ℝ)) by positivity]
            · simp only [hlt, ↓reduceIte, zero_add]
              exact hest_ge_of_good n x e (le_of_not_gt hlt)) ENNReal.toReal_nonneg)
            (isPPTOn_summable_expect hEnc₀ (x, n) _) (isPPTOn_summable_expect hEnc₀ (x, n) _)
        refine hpt.trans ?_
        have hsplit :
            (∑' e : List Bool, (ProbComp.eval (Enc₀ (x, n)) e).toReal *
              ((if ((ProbComp.eval (Dec₀ (e, n))) x).toReal < 5 / 8 then (1 : ℝ) else 0) +
                1 / (4 * (2 : ℝ) ^ n * ((ℓ n + 1 : ℕ) : ℝ)))) =
            (∑' e : List Bool, (ProbComp.eval (Enc₀ (x, n)) e).toReal *
              (if ((ProbComp.eval (Dec₀ (e, n))) x).toReal < 5 / 8 then (1 : ℝ) else 0)) +
            1 / (4 * (2 : ℝ) ^ n * ((ℓ n + 1 : ℕ) : ℝ)) := by
          simp_rw [mul_add]
          rw [(isPPTOn_summable_expect hEnc₀ (x, n) _).tsum_add
            (isPPTOn_summable_expect hEnc₀ (x, n) _), tsum_mul_right,
            tsum_pmf_toReal_eq_one, one_mul]
        rw [hsplit]
        linarith
      have hterm_le :
          ∑' e : List Bool, (ProbComp.eval (Enc₀ (x, n)) e).toReal *
            ((1 - (((BitString.uniformList (ampEncTrials ℓ n * BD e n)).map fun coins =>
              decide (¬ 19 * ampEncTrials ℓ n ≤
                32 * (BitString.listRows (ampEncTrials ℓ n) (BD e n) coins).countP
                  (fun c => decide (evalD (e, n) c = x)))) true).toReal) *
                ((e.length + 1 : ℕ) : ℝ) +
              (((BitString.uniformList (ampEncTrials ℓ n * BD e n)).map fun coins =>
                decide (¬ 19 * ampEncTrials ℓ n ≤
                  32 * (BitString.listRows (ampEncTrials ℓ n) (BD e n) coins).countP
                    (fun c => decide (evalD (e, n) c = x)))) true).toReal *
                ((x.length + 1 : ℕ) : ℝ)) ≤
          ∑' e : List Bool, (ProbComp.eval (Enc₀ (x, n)) e).toReal *
            ((e.length : ℝ) + 1 +
              (((BitString.uniformList (ampEncTrials ℓ n * BD e n)).map fun coins =>
                decide (¬ 19 * ampEncTrials ℓ n ≤
                  32 * (BitString.listRows (ampEncTrials ℓ n) (BD e n) coins).countP
                    (fun c => decide (evalD (e, n) c = x)))) true).toReal * (ℓ n : ℝ)) := by
        refine Summable.tsum_le_tsum (fun e => mul_le_mul_of_nonneg_left (by
          have hp0 : 0 ≤ (((BitString.uniformList (ampEncTrials ℓ n * BD e n)).map fun coins =>
              decide (¬ 19 * ampEncTrials ℓ n ≤
                32 * (BitString.listRows (ampEncTrials ℓ n) (BD e n) coins).countP
                  (fun c => decide (evalD (e, n) c = x)))) true).toReal := ENNReal.toReal_nonneg
          have hel : (0 : ℝ) ≤ (e.length : ℝ) := Nat.cast_nonneg _
          have hpe : 0 ≤ (((BitString.uniformList (ampEncTrials ℓ n * BD e n)).map fun coins =>
              decide (¬ 19 * ampEncTrials ℓ n ≤
                32 * (BitString.listRows (ampEncTrials ℓ n) (BD e n) coins).countP
                  (fun c => decide (evalD (e, n) c = x)))) true).toReal * (e.length : ℝ) :=
            mul_nonneg hp0 hel
          rw [hxlen]
          push_cast
          linarith) ENNReal.toReal_nonneg)
          (isPPTOn_summable_expect hEnc₀ (x, n) _) (isPPTOn_summable_expect hEnc₀ (x, n) _)
      refine hterm_le.trans ?_
      have hsplit2 :
          (∑' e : List Bool, (ProbComp.eval (Enc₀ (x, n)) e).toReal *
            ((e.length : ℝ) + 1 +
              (((BitString.uniformList (ampEncTrials ℓ n * BD e n)).map fun coins =>
                decide (¬ 19 * ampEncTrials ℓ n ≤
                  32 * (BitString.listRows (ampEncTrials ℓ n) (BD e n) coins).countP
                    (fun c => decide (evalD (e, n) c = x)))) true).toReal * (ℓ n : ℝ))) =
          (∑' e : List Bool, (ProbComp.eval (Enc₀ (x, n)) e).toReal * (e.length : ℝ)) + 1 +
            (∑' e : List Bool, (ProbComp.eval (Enc₀ (x, n)) e).toReal *
              (((BitString.uniformList (ampEncTrials ℓ n * BD e n)).map fun coins =>
                decide (¬ 19 * ampEncTrials ℓ n ≤
                  32 * (BitString.listRows (ampEncTrials ℓ n) (BD e n) coins).countP
                    (fun c => decide (evalD (e, n) c = x)))) true).toReal) * (ℓ n : ℝ) := by
        have hsA := isPPTOn_summable_expect hEnc₀ (x, n) (fun e => (e.length : ℝ))
        have hsB := Cslib.Probability.PMF.summable_toReal (ProbComp.eval (Enc₀ (x, n)))
        have hsC := isPPTOn_summable_expect hEnc₀ (x, n) (fun e =>
          (((BitString.uniformList (ampEncTrials ℓ n * BD e n)).map fun coins =>
            decide (¬ 19 * ampEncTrials ℓ n ≤
              32 * (BitString.listRows (ampEncTrials ℓ n) (BD e n) coins).countP
                (fun c => decide (evalD (e, n) c = x)))) true).toReal)
        have heq1 : (∑' e : List Bool, (ProbComp.eval (Enc₀ (x, n)) e).toReal *
            ((e.length : ℝ) + 1 +
              (((BitString.uniformList (ampEncTrials ℓ n * BD e n)).map fun coins =>
                decide (¬ 19 * ampEncTrials ℓ n ≤
                  32 * (BitString.listRows (ampEncTrials ℓ n) (BD e n) coins).countP
                    (fun c => decide (evalD (e, n) c = x)))) true).toReal * (ℓ n : ℝ))) =
            ∑' e : List Bool,
              (((ProbComp.eval (Enc₀ (x, n)) e).toReal * (e.length : ℝ) +
                (ProbComp.eval (Enc₀ (x, n)) e).toReal) +
              (ProbComp.eval (Enc₀ (x, n)) e).toReal *
                (((BitString.uniformList (ampEncTrials ℓ n * BD e n)).map fun coins =>
                  decide (¬ 19 * ampEncTrials ℓ n ≤
                    32 * (BitString.listRows (ampEncTrials ℓ n) (BD e n) coins).countP
                      (fun c => decide (evalD (e, n) c = x)))) true).toReal * (ℓ n : ℝ)) := by
          refine tsum_congr fun e => by ring
        rw [heq1, (hsA.add hsB).tsum_add (hsC.mul_right _), hsA.tsum_add hsB, tsum_mul_right,
          tsum_pmf_toReal_eq_one]
      rw [hsplit2]
      have hfail_mul :
          (∑' e : List Bool, (ProbComp.eval (Enc₀ (x, n)) e).toReal *
            (((BitString.uniformList (ampEncTrials ℓ n * BD e n)).map fun coins =>
              decide (¬ 19 * ampEncTrials ℓ n ≤
                32 * (BitString.listRows (ampEncTrials ℓ n) (BD e n) coins).countP
                  (fun c => decide (evalD (e, n) c = x)))) true).toReal) * (ℓ n : ℝ) ≤
          ((8 / 3 : ℝ) * δ_x + 1 / (4 * (2 : ℝ) ^ n * ((ℓ n + 1 : ℕ) : ℝ))) * (ℓ n : ℝ) :=
        mul_le_mul_of_nonneg_right hfail_total (Nat.cast_nonneg _)
      have herr_ell : (1 / (4 * (2 : ℝ) ^ n * ((ℓ n + 1 : ℕ) : ℝ))) * (ℓ n : ℝ) ≤ 1 := by
        have hℓ_le : (ℓ n : ℝ) ≤ ((ℓ n + 1 : ℕ) : ℝ) := by exact_mod_cast Nat.le_succ (ℓ n)
        have h2n : (1 : ℝ) ≤ (2 : ℝ) ^ n := by exact_mod_cast Nat.one_le_two_pow (n := n)
        have hpos : (0 : ℝ) < 4 * (2 : ℝ) ^ n * ((ℓ n + 1 : ℕ) : ℝ) := by positivity
        have hmul4 : (ℓ n : ℝ) ≤ 4 * (2 : ℝ) ^ n * ((ℓ n + 1 : ℕ) : ℝ) := by
          have h41 : 4 * ((ℓ n + 1 : ℕ) : ℝ) ≤ 4 * (2 : ℝ) ^ n * ((ℓ n + 1 : ℕ) : ℝ) := by
            simpa [mul_assoc] using
              mul_le_mul_of_nonneg_right (by linarith : (4 : ℝ) ≤ 4 * (2 : ℝ) ^ n)
                (by positivity : (0 : ℝ) ≤ ((ℓ n + 1 : ℕ) : ℝ))
          linarith
        rw [one_div_mul_eq_div, div_le_one hpos]
        exact hmul4
      have h83 : (8 / 3 : ℝ) * δ_x * (ℓ n : ℝ) ≤ 3 * δ_x * (ℓ n : ℝ) := by
        refine mul_le_mul_of_nonneg_right ?_ (Nat.cast_nonneg _)
        linarith
      linarith
    · have hterm_le :
          ∑' e : List Bool, (ProbComp.eval (Enc₀ (x, n)) e).toReal *
            ((1 - (((BitString.uniformList (ampEncTrials ℓ n * BD e n)).map fun coins =>
              decide (¬ 19 * ampEncTrials ℓ n ≤
                32 * (BitString.listRows (ampEncTrials ℓ n) (BD e n) coins).countP
                  (fun c => decide (evalD (e, n) c = x)))) true).toReal) *
                ((e.length + 1 : ℕ) : ℝ) +
              (((BitString.uniformList (ampEncTrials ℓ n * BD e n)).map fun coins =>
                decide (¬ 19 * ampEncTrials ℓ n ≤
                  32 * (BitString.listRows (ampEncTrials ℓ n) (BD e n) coins).countP
                    (fun c => decide (evalD (e, n) c = x)))) true).toReal *
                ((x.length + 1 : ℕ) : ℝ)) ≤
          ∑' e : List Bool, (ProbComp.eval (Enc₀ (x, n)) e).toReal *
            ((e.length : ℝ) + (ℓ n : ℝ) + 1) := by
        refine Summable.tsum_le_tsum (fun e => mul_le_mul_of_nonneg_left (by
          have hp1 := PMF.toReal_apply_le_one
            ((BitString.uniformList (ampEncTrials ℓ n * BD e n)).map fun coins =>
              decide (¬ 19 * ampEncTrials ℓ n ≤
                32 * (BitString.listRows (ampEncTrials ℓ n) (BD e n) coins).countP
                  (fun c => decide (evalD (e, n) c = x)))) true
          have hp0 : 0 ≤ (((BitString.uniformList (ampEncTrials ℓ n * BD e n)).map fun coins =>
              decide (¬ 19 * ampEncTrials ℓ n ≤
                32 * (BitString.listRows (ampEncTrials ℓ n) (BD e n) coins).countP
                  (fun c => decide (evalD (e, n) c = x)))) true).toReal := ENNReal.toReal_nonneg
          have hel : (0 : ℝ) ≤ (e.length : ℝ) := Nat.cast_nonneg _
          have hℓ0 : (0 : ℝ) ≤ (ℓ n : ℝ) := Nat.cast_nonneg _
          have hpe : 0 ≤ (((BitString.uniformList (ampEncTrials ℓ n * BD e n)).map fun coins =>
              decide (¬ 19 * ampEncTrials ℓ n ≤
                32 * (BitString.listRows (ampEncTrials ℓ n) (BD e n) coins).countP
                  (fun c => decide (evalD (e, n) c = x)))) true).toReal * (e.length : ℝ) :=
            mul_nonneg hp0 hel
          have hpℓ : (((BitString.uniformList (ampEncTrials ℓ n * BD e n)).map fun coins =>
              decide (¬ 19 * ampEncTrials ℓ n ≤
                32 * (BitString.listRows (ampEncTrials ℓ n) (BD e n) coins).countP
                  (fun c => decide (evalD (e, n) c = x)))) true).toReal * (ℓ n : ℝ) ≤
              (ℓ n : ℝ) := mul_le_of_le_one_left hℓ0 hp1
          rw [hxlen]; push_cast; linarith) ENNReal.toReal_nonneg)
          (isPPTOn_summable_expect hEnc₀ (x, n) _) (isPPTOn_summable_expect hEnc₀ (x, n) _)
      refine hterm_le.trans ?_
      have hsplit :
          (∑' e : List Bool, (ProbComp.eval (Enc₀ (x, n)) e).toReal *
            ((e.length : ℝ) + (ℓ n : ℝ) + 1)) =
          (∑' e : List Bool, (ProbComp.eval (Enc₀ (x, n)) e).toReal * (e.length : ℝ)) +
            ((ℓ n : ℝ) + 1) := by
        have hsA := isPPTOn_summable_expect hEnc₀ (x, n) (fun e => (e.length : ℝ))
        have hsB := isPPTOn_summable_expect hEnc₀ (x, n) (fun _ => ((ℓ n : ℝ) + 1))
        have heq1 : (∑' e : List Bool, (ProbComp.eval (Enc₀ (x, n)) e).toReal *
            ((e.length : ℝ) + (ℓ n : ℝ) + 1)) =
            ∑' e : List Bool, ((ProbComp.eval (Enc₀ (x, n)) e).toReal * (e.length : ℝ) +
              (ProbComp.eval (Enc₀ (x, n)) e).toReal * ((ℓ n : ℝ) + 1)) := by
          refine tsum_congr fun e => by ring
        rw [heq1, hsA.tsum_add hsB, tsum_mul_right, tsum_pmf_toReal_eq_one, one_mul]
      rw [hsplit]
      have h716 : (1 : ℝ) ≤ 3 * δ_x := by linarith
      have hℓ_mul : (ℓ n : ℝ) ≤ 3 * δ_x * (ℓ n : ℝ) := by
        simpa using mul_le_mul_of_nonneg_right h716 (Nat.cast_nonneg (ℓ n))
      linarith
  · -- (3) Good-codeword expected length with unconditional length cap `M`
    intro n x B M ε_cw hB0 hε0 hM0 hcap hgood
    rw [hEnc'_exp n x]
    let goodE : List Bool → Prop := fun e =>
      (e.length : ℝ) ≤ B ∧ 2 / 3 ≤ ((ProbComp.eval (Dec₀ (e, n))) x).toReal
    let pFail : List Bool → ℝ := fun e =>
      (((BitString.uniformList (ampEncTrials ℓ n * BD e n)).map fun coins =>
        decide (¬ 19 * ampEncTrials ℓ n ≤
          32 * (BitString.listRows (ampEncTrials ℓ n) (BD e n) coins).countP
            (fun c => decide (evalD (e, n) c = x)))) true).toReal
    have hnot_good_le :
        ∑' e : List Bool, (ProbComp.eval (Enc₀ (x, n)) e).toReal *
          (if goodE e then (0 : ℝ) else 1) ≤ ε_cw := by
      have hcomp := Probability.PMF.map_not_true (ProbComp.eval (Enc₀ (x, n)))
        fun e => decide (goodE e)
      have heq_not :
          (((ProbComp.eval (Enc₀ (x, n))).map fun e => decide (¬ goodE e)) true).toReal =
          ∑' e : List Bool, (ProbComp.eval (Enc₀ (x, n)) e).toReal *
            (if goodE e then (0 : ℝ) else 1) := by
        rw [pmf_map_decide_true_eq_tsum]
        refine tsum_congr fun e => ?_
        by_cases hg : goodE e <;> simp [hg]
      have heq_sub :
          (((ProbComp.eval (Enc₀ (x, n))).map fun e => decide (¬ goodE e)) true).toReal ≤ ε_cw := by
        have h1 : ((ProbComp.eval (Enc₀ (x, n))).map fun e => decide (¬ goodE e)) =
            ((ProbComp.eval (Enc₀ (x, n))).map fun e => !decide (goodE e)) := rfl
        rw [h1, hcomp, ENNReal.toReal_sub_of_le (PMF.coe_le_one _ _) ENNReal.one_ne_top,
          ENNReal.toReal_one]
        linarith
      linarith
    let Cmax : ℝ := max (M + 1) ((x.length + 1 : ℕ) : ℝ)
    have hCmax_nn : 0 ≤ Cmax := (by linarith : (0 : ℝ) ≤ M + 1).trans (le_max_left _ _)
    have hpt :
        ∑' e : List Bool, (ProbComp.eval (Enc₀ (x, n)) e).toReal *
          ((1 - pFail e) * ((e.length + 1 : ℕ) : ℝ) +
            pFail e * ((x.length + 1 : ℕ) : ℝ)) ≤
        ∑' e : List Bool, (ProbComp.eval (Enc₀ (x, n)) e).toReal *
          ((B + 1) +
            ((if goodE e then (1 / (4 * ((ℓ n + 1 : ℕ) : ℝ))) else (1 : ℝ))) * Cmax) := by
      refine Summable.tsum_le_tsum (fun e => ?_)
        (isPPTOn_summable_expect hEnc₀ (x, n) _) (isPPTOn_summable_expect hEnc₀ (x, n) _)
      by_cases he : e ∈ (ProbComp.eval (Enc₀ (x, n))).support
      · refine mul_le_mul_of_nonneg_left ?_ ENNReal.toReal_nonneg
        have hpF0 : 0 ≤ pFail e := ENNReal.toReal_nonneg
        have hpF1 : pFail e ≤ 1 := PMF.toReal_apply_le_one _ _
        have hx_le : ((x.length + 1 : ℕ) : ℝ) ≤ Cmax := le_max_right _ _
        have he_le : ((e.length + 1 : ℕ) : ℝ) ≤ Cmax := by
          have := hcap e he
          exact (by push_cast; linarith : ((e.length + 1 : ℕ) : ℝ) ≤ M + 1).trans (le_max_left _ _)
        by_cases hg : goodE e
        · simp only [hg, ↓reduceIte]
          have hB_e : (e.length : ℝ) ≤ B := hg.1
          have h58 : 5 / 8 ≤ ((ProbComp.eval (Dec₀ (e, n))) x).toReal :=
            le_trans (by norm_num) hg.2
          have hpF_le := hest_ge_of_good n x e h58
          have h2n : 1 / (4 * (2 : ℝ) ^ n * ((ℓ n + 1 : ℕ) : ℝ)) ≤
              1 / (4 * ((ℓ n + 1 : ℕ) : ℝ)) := by
            refine one_div_le_one_div_of_le (by positivity) ?_
            have h12n : (1 : ℝ) ≤ (2 : ℝ) ^ n := by exact_mod_cast Nat.one_le_two_pow (n := n)
            have hℓpos : (0 : ℝ) < ((ℓ n + 1 : ℕ) : ℝ) := by positivity
            simpa [mul_assoc] using mul_le_mul_of_nonneg_right
              (by linarith : (4 : ℝ) ≤ 4 * (2 : ℝ) ^ n) hℓpos.le
          have hpF_err : pFail e ≤ 1 / (4 * ((ℓ n + 1 : ℕ) : ℝ)) := by
            dsimp only [pFail]; exact hpF_le.trans h2n
          have hpass : (1 - pFail e) * ((e.length + 1 : ℕ) : ℝ) ≤ B + 1 := by
            have heB : ((e.length + 1 : ℕ) : ℝ) ≤ B + 1 := by push_cast; linarith
            exact (mul_le_of_le_one_left (by positivity) (by linarith)).trans heB
          have hfail : pFail e * ((x.length + 1 : ℕ) : ℝ) ≤
              (1 / (4 * ((ℓ n + 1 : ℕ) : ℝ))) * Cmax :=
            mul_le_mul hpF_err hx_le (by positivity) (by positivity)
          linarith
        · simp only [hg, ↓reduceIte, one_mul]
          have hA : (1 - pFail e) * ((e.length + 1 : ℕ) : ℝ) ≤ (1 - pFail e) * Cmax :=
            mul_le_mul_of_nonneg_left he_le (by linarith)
          have hB : pFail e * ((x.length + 1 : ℕ) : ℝ) ≤ pFail e * Cmax :=
            mul_le_mul_of_nonneg_left hx_le hpF0
          linarith
      · have hz : ProbComp.eval (Enc₀ (x, n)) e = 0 :=
          (ProbComp.eval (Enc₀ (x, n))).apply_eq_zero_iff e |>.mpr he
        simp [hz]
    refine hpt.trans ?_
    have hsplit :
        (∑' e : List Bool, (ProbComp.eval (Enc₀ (x, n)) e).toReal *
          ((B + 1) +
            ((if goodE e then (1 / (4 * ((ℓ n + 1 : ℕ) : ℝ))) else (1 : ℝ))) * Cmax)) =
        (B + 1) +
          (∑' e : List Bool, (ProbComp.eval (Enc₀ (x, n)) e).toReal *
            (if goodE e then (1 / (4 * ((ℓ n + 1 : ℕ) : ℝ))) else (1 : ℝ))) * Cmax := by
      have hsA := isPPTOn_summable_expect hEnc₀ (x, n) (fun _ => B + 1)
      have hsB := isPPTOn_summable_expect hEnc₀ (x, n)
        (fun e => (if goodE e then (1 / (4 * ((ℓ n + 1 : ℕ) : ℝ))) else (1 : ℝ)) * Cmax)
      have heq1 : (∑' e : List Bool, (ProbComp.eval (Enc₀ (x, n)) e).toReal *
          ((B + 1) + (if goodE e then (1 / (4 * ((ℓ n + 1 : ℕ) : ℝ))) else (1 : ℝ)) * Cmax)) =
          ∑' e : List Bool, ((ProbComp.eval (Enc₀ (x, n)) e).toReal * (B + 1) +
            (ProbComp.eval (Enc₀ (x, n)) e).toReal *
              ((if goodE e then (1 / (4 * ((ℓ n + 1 : ℕ) : ℝ))) else (1 : ℝ)) * Cmax)) :=
        tsum_congr fun e => by ring
      rw [heq1, hsA.tsum_add hsB, tsum_mul_right, tsum_pmf_toReal_eq_one, one_mul]
      congr 1
      have heq2 : (∑' e : List Bool, (ProbComp.eval (Enc₀ (x, n)) e).toReal *
          ((if goodE e then (1 / (4 * ((ℓ n + 1 : ℕ) : ℝ))) else (1 : ℝ)) * Cmax)) =
          ∑' e : List Bool, ((ProbComp.eval (Enc₀ (x, n)) e).toReal *
            (if goodE e then (1 / (4 * ((ℓ n + 1 : ℕ) : ℝ))) else (1 : ℝ))) * Cmax :=
        tsum_congr fun e => by ring
      rw [heq2, tsum_mul_right]
    rw [hsplit]
    have hprob_sum :
        (∑' e : List Bool, (ProbComp.eval (Enc₀ (x, n)) e).toReal *
          (if goodE e then (1 / (4 * ((ℓ n + 1 : ℕ) : ℝ))) else (1 : ℝ))) ≤
        1 / (4 * ((ℓ n + 1 : ℕ) : ℝ)) + ε_cw := by
      have hpt2 :
          ∑' e : List Bool, (ProbComp.eval (Enc₀ (x, n)) e).toReal *
            (if goodE e then (1 / (4 * ((ℓ n + 1 : ℕ) : ℝ))) else (1 : ℝ)) ≤
          ∑' e : List Bool, (ProbComp.eval (Enc₀ (x, n)) e).toReal *
            (1 / (4 * ((ℓ n + 1 : ℕ) : ℝ)) + if goodE e then (0 : ℝ) else 1) := by
        refine Summable.tsum_le_tsum (fun e => mul_le_mul_of_nonneg_left (by
          split_ifs <;> linarith [show (0 : ℝ) ≤ 1 / (4 * ((ℓ n + 1 : ℕ) : ℝ)) by positivity])
          ENNReal.toReal_nonneg)
          (isPPTOn_summable_expect hEnc₀ (x, n) _) (isPPTOn_summable_expect hEnc₀ (x, n) _)
      refine hpt2.trans ?_
      have hsplit3 :
          (∑' e : List Bool, (ProbComp.eval (Enc₀ (x, n)) e).toReal *
            (1 / (4 * ((ℓ n + 1 : ℕ) : ℝ)) + if goodE e then (0 : ℝ) else 1)) =
          1 / (4 * ((ℓ n + 1 : ℕ) : ℝ)) +
            ∑' e : List Bool, (ProbComp.eval (Enc₀ (x, n)) e).toReal *
              (if goodE e then (0 : ℝ) else 1) := by
        simp_rw [mul_add]
        rw [(isPPTOn_summable_expect hEnc₀ (x, n) _).tsum_add
          (isPPTOn_summable_expect hEnc₀ (x, n) _), tsum_mul_right,
          tsum_pmf_toReal_eq_one, one_mul]
      rw [hsplit3]
      linarith
    exact add_le_add (le_refl _) (mul_le_mul_of_nonneg_right hprob_sum hCmax_nn)
  · -- (4) Codeword length cap
    intro n x cw M _ heM hcw
    dsimp only [Enc'] at hcw
    rw [ProbComp.eval_bind, PMF.mem_support_bind_iff] at hcw
    rcases hcw with ⟨e, he_supp, hcw⟩
    rw [ProbComp.eval_bind, BitString.eval_sampleList, PMF.mem_support_bind_iff] at hcw
    rcases hcw with ⟨coins, _, hcw⟩
    rw [ProbComp.eval_pure, PMF.mem_support_pure_iff] at hcw
    subst cw
    have he_len := heM e he_supp
    split_ifs <;> simp <;> omega

/-- **Lemma (`l:reducing-error`, `sec_codingthm.tex:428`)**:
For every distribution family `D` supported over `{0, 1}^{ℓ(n)}` (for unary polynomial-time `ℓ`),
if `D` is randomly compressible to expected length `m(n)` with decoding error `δ(n) ≥ 0`, then
`D` is also randomly compressible to expected length `m(n) + 3 * δ(n) * ℓ(n) + 2` with worst-case
decoding error `2^{-n}`. -/
theorem lemma_reducingError {D : ℕ → PMF (List Bool)} {ℓ : ℕ → ℕ} {m δ : ℕ → ℝ}
    (hℓ : ComputableInPolyTime ℓ encUnary encUnary) (hD_len : ∀ n x, x ∈ (D n).support →
      x.length = ℓ n)
    (hδ_nn : ∀ n, 0 ≤ δ n) (hcomp : RandomizedCompresses D m δ) :
    RandomizedCompresses D (fun n => m n + 3 * δ n * (ℓ n : ℝ) + 2)
      (fun n => 1 / (2 : ℝ) ^ n) := by
  rcases hcomp with ⟨Enc₀, Dec₀, hEnc₀, hDec₀, hfreq⟩
  obtain ⟨Enc', Dec', hEnc', hDec', hwc, hlen, -, -⟩ := ampCodec_pointwise hEnc₀ hDec₀ hℓ
  refine ⟨Enc', Dec', hEnc', hDec', hfreq.mono fun n ⟨hdec_n, hexp_n⟩ => ⟨fun x _ => hwc n x, ?_⟩⟩
  have h0 : ∀ g : List Bool → ℝ,
      (∑' x : List Bool, (D n x).toReal * g x) =
        ∑ u : BitString (ℓ n), (D n (List.ofFn u)).toReal * g (List.ofFn u) :=
    fun g => tsum_list_of_len_eq (m := ℓ n) _ fun x hxlen => by
      rw [(D n).apply_eq_zero_iff x |>.mpr (fun hx => hxlen (hD_len n x hx)), ENNReal.toReal_zero,
        zero_mul]
  have hpt :
      ∑' x : List Bool, (D n x).toReal *
        (∑' cw : List Bool, (ProbComp.eval (Enc' (x, n)) cw).toReal * (cw.length : ℝ)) ≤
      ∑' x : List Bool, (D n x).toReal *
        ((∑' e : List Bool, (ProbComp.eval (Enc₀ (x, n)) e).toReal * (e.length : ℝ)) +
          (3 * δ n * (ℓ n : ℝ) + 2)) := by
    rw [h0 _, h0 _]
    refine Finset.sum_le_sum fun u _ => ?_
    by_cases hu : List.ofFn u ∈ (D n).support
    · refine mul_le_mul_of_nonneg_left ?_ ENNReal.toReal_nonneg
      exact (hlen n (List.ofFn u) (δ n) (hD_len n _ hu) (hδ_nn n) (hdec_n _ hu)).trans_eq (by ring)
    · simp [(D n).apply_eq_zero_iff (List.ofFn u) |>.mpr hu]
  have hsum1 : ∑ u : BitString (ℓ n), (D n (List.ofFn u)).toReal = 1 := by
    have hts := tsum_list_of_len_eq (m := ℓ n) (fun x => (D n x).toReal) fun x hxlen => by
      rw [(D n).apply_eq_zero_iff x |>.mpr (fun hx => hxlen (hD_len n x hx)), ENNReal.toReal_zero]
    rw [← hts, tsum_pmf_toReal_eq_one]
  have hsplit :
      (∑' x : List Bool, (D n x).toReal *
        ((∑' e : List Bool, (ProbComp.eval (Enc₀ (x, n)) e).toReal * (e.length : ℝ)) +
          (3 * δ n * (ℓ n : ℝ) + 2))) =
      (∑' x : List Bool, (D n x).toReal *
        (∑' e : List Bool, (ProbComp.eval (Enc₀ (x, n)) e).toReal * (e.length : ℝ))) +
        (3 * δ n * (ℓ n : ℝ) + 2) := by
    rw [h0 _, h0 _]
    simp_rw [mul_add, Finset.sum_add_distrib, ← Finset.sum_mul, hsum1, one_mul]
  linarith [hpt, hsplit]

end Papers.arxiv_2409_12744
