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

public import Papers.arxiv_2409_12744.ArithmeticCodec
public import Papers.arxiv_2409_12744.BinaryParamBridge
import Papers.arxiv_2409_12744.Preliminaries
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.BitString
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.BitString.BinaryWord
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.List
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Plain
import CslibFrontier.Computability.Probabilistic.PPT.Composition
import CslibFrontier.Computability.Probabilistic.UniformNat
import CslibFrontier.Foundations.Data.BitString.List.Binary
import CslibFrontier.Probability.Entropy
import CslibFrontier.Probability.PMF.Bind
import CslibFrontier.Probability.PMF.Bool
import CslibFrontier.Probability.PMF.Map
import CslibFrontier.Probability.PMF.ToReal
import Mathlib.Analysis.SpecialFunctions.Log.Base
import Mathlib.Analysis.SpecialFunctions.Pow.Real

/-!
# Arithmetic Coding Meta-Theorem and Next-Bits-Predictable Coding Theorems

This module formalizes `lemma_arithmeticEncoding`, `thm_nbpToCoding`, `thm_optAvgCodingApprox`,
and `thm_almostOptWstCoding` (`sec_codingthm.tex:47,163,333,362`) on top of the certified PPT
arithmetic encoder/decoder (`ArithmeticCodec.lean`).
-/

public section

namespace Papers.arxiv_2409_12744

open Cslib Cslib.Kolmogorov Cslib.Kolmogorov.DescriptionMethod Cslib.Probability
  Cslib.Probability.PMF Cslib.BitString Turing.MultiTapeTM
open scoped BigOperators ENNReal NNReal

/-- Bernoulli bound: if `m ≤ L` and `2 * L ≤ q'`, then `-log₂ ((1 - 1 / q') ^ m) ≤ 1`. -/
private theorem neg_logb_one_sub_inv_pow_le_one {m q' : ℕ} (hq' : 2 ≤ q') (hm : 2 * m ≤ q') :
    -Real.logb 2 ((1 - 1 / (q' : ℝ)) ^ m) ≤ 1 := by
  have hq'_pos : (0 : ℝ) < (q' : ℝ) := by positivity
  have h1 : (1 / 2 : ℝ) ≤ (1 - 1 / (q' : ℝ)) ^ m := by
    have hbern : 1 - (m : ℝ) * (1 / (q' : ℝ)) ≤ (1 - 1 / (q' : ℝ)) ^ m := by
      have hneg : (-2 : ℝ) ≤ -(1 / (q' : ℝ)) := by
        have : 1 / (q' : ℝ) ≤ 1 := (div_le_one hq'_pos).mpr (by exact_mod_cast (by omega : 1 ≤ q'))
        linarith
      simpa [sub_eq_add_neg] using one_add_mul_le_pow hneg m
    have hmq : (m : ℝ) * (1 / (q' : ℝ)) ≤ 1 / 2 := by
      rw [mul_one_div, div_le_div_iff₀ hq'_pos (by norm_num : (0 : ℝ) < 2)]
      exact_mod_cast (by omega : m * 2 ≤ 1 * q')
    linarith
  have hlog : Real.logb 2 (1 / 2 : ℝ) ≤ Real.logb 2 ((1 - 1 / (q' : ℝ)) ^ m) :=
    Real.logb_le_logb_of_le (by norm_num : (1 : ℝ) < 2) (by norm_num) h1
  have hlog_half : Real.logb 2 (1 / 2 : ℝ) = -1 := by
    rw [one_div, Real.logb_inv, Real.logb_self_eq_one (by norm_num : (1 : ℝ) < 2)]
  linarith

/-- Worst-case length cap for any serialized arithmetic codeword (`≤ ℓ n + 1`). -/
private theorem arithSerialize_length_le (ℓ : ℕ → ℕ) (x : List Bool) (n k α : ℕ)
    (st : ArithEncState) (hx : x.length = ℓ n) :
    (arithSerialize ℓ x n k α st).length ≤ ℓ n + 1 := by
  rw [arithSerialize_eq]
  dsimp only
  split_ifs with h1 h2
  · exact h2
  · simp only [List.length_cons, List.length_drop, hx]; omega
  · simp only [List.length_cons, List.length_drop, hx]; omega

/-- Length of serialized decoder wrapper `hdr ++ encPair encNat encBits (n, cw)`. -/
private lemma hdr_encPair_length (hdr cw : List Bool) (n : ℕ) :
    (hdr ++ encPair encNat encBits (n, cw)).length =
      cw.length + (hdr.length + 2 * n.size + 1) := by
  simp only [List.length_append, length_encPair, encNat_apply, encBits_apply,
    Nat.size_eq_bits_len]
  omega

private lemma cast_add_toReal_le {a b c : ℕ} {d : ℝ} (habc : a ≤ b + c) (hbd : (b : ℝ) ≤ d) :
    (a : ℝ) ≤ d + (c : ℝ) := by
  have h : (a : ℝ) ≤ ((b + c : ℕ) : ℝ) := Nat.cast_le.mpr habc
  rw [Nat.cast_add] at h
  linarith

/-- Deterministic codeword length bound on a good grid table `N0`. -/
private theorem arithSerialize_length_bound {D : PMF (List Bool)} {ℓ q : ℕ → ℕ} {n k α : ℕ}
    {x : List Bool} (hxD : x ∈ D.support) (hxlen : x.length = ℓ n) (hk : k ≤ ℓ n)
    (hq_pos : 0 < q n) (hα : α < arithM ℓ q n)
    {N0 : ℕ → ℕ} (hN0_le : ∀ i, N0 i ≤ arithG ℓ q n)
    (hN0_acc : ∀ i < ℓ n, ∀ b : Bool,
      |((if b then arithG ℓ q n - N0 i else N0 i : ℕ) : ℝ) / (arithG ℓ q n : ℝ) -
        prefixCondProb D [b] (x.take i)| ≤ 1 / ((arithQ' ℓ q n : ℝ) ^ 2)) :
    let st := arithEncDetLoop (arithG ℓ q n) (arithQ' ℓ q n) x N0 k (ℓ n - k)
    ((arithSerialize ℓ x n k α st).length : ℝ) ≤
      -Real.logb 2 (prefixCondProb D (x.drop k) (x.take k)) +
      (lightCountRange D (1 / (q n : ℝ)) x k (ℓ n) : ℝ) * (8 * ((arithL ℓ n).size : ℝ) + 10) +
      (2 * ((2 * arithL ℓ n * arithQ' ℓ q n).size : ℝ) + 2 * ((arithL ℓ n).size : ℝ) + 8) := by
  dsimp only
  set G := arithG ℓ q n
  set q' := arithQ' ℓ q n
  set L := arithL ℓ n
  set m := ℓ n - k
  set st := arithEncDetLoop G q' x N0 k m
  have hG : 0 < G := arithG_pos ℓ q n
  have hq'2 : 2 ≤ q' := arithQ'_ge_two ℓ q n
  have hL_pos : 0 < L := arithL_pos ℓ n
  have hℓ_le_L : ℓ n ≤ L := le_arithL ℓ n
  have hkm : k + m = ℓ n := by omega
  obtain ⟨_, heq_pos, hsum_le, _, _, hmem, _⟩ :=
    arithEncDetLoop_invariants G q' hG (by omega) x N0 hN0_le k m
  have hden_pos : 0 < st.2.2.1 :=
    lt_of_lt_of_le heq_pos (Nat.le_trans (Nat.le_add_left _ _) hsum_le)
  have heq_le_den : st.2.1 ≤ st.2.2.1 := le_trans (Nat.le_add_left _ _) hsum_le
  obtain ⟨hlight_le, hprob_le⟩ :=
    arithEncDetLoop_prob_and_light_bounds hxD hG hq'2 hN0_le
      (fun i hi => hN0_acc i (by omega)) k m (by omega)
  have hdrop_take : (x.drop k).take m = x.drop k :=
    List.take_of_length_le (by simp [hxlen, m])
  rw [hkm] at hlight_le
  rw [hdrop_take] at hprob_le
  -- Bound -log₂(st.2.1 / st.2.2.1) ≤ -log₂ D^*(x.drop k | x.take k) + 1
  have hcond_pos : 0 < prefixCondProb D (x.drop k) (x.take k) := by
    rw [prefixCondProb_eq]
    have hpref_pos : ∀ u : List Bool, u = x.take u.length → 0 < prefixProb D u := by
      intro u hu
      rw [prefixProb_eq]
      have hle : D x ≤ D.map (fun z => decide (z.take u.length = u)) true := by
        rw [PMF.map_apply]
        have h1 : D x =
            @ite ℝ≥0∞ (true = decide (x.take u.length = u))
              (Classical.propDecidable _) (D x) 0 := by simp [hu.symm]
        rw [h1]
        exact le_tsum (fun z => @ite ℝ≥0∞ (true = decide (z.take u.length = u))
          (Classical.propDecidable _) (D z) 0) x
      exact lt_of_lt_of_le (ENNReal.toReal_pos (Function.mem_support.mp hxD) (PMF.apply_ne_top _ _))
        (ENNReal.toReal_mono (PMF.apply_ne_top _ _) hle)
    refine div_pos (hpref_pos (x.take k ++ x.drop k) ?_) (hpref_pos (x.take k) ?_)
    · rw [List.take_append_drop, List.take_length]
    · simp [List.length_take]
  have h1sub_pos : (0 : ℝ) < (1 - 1 / (q' : ℝ)) ^ m := by
    have : 1 / (q' : ℝ) < 1 :=
      (div_lt_one (by positivity)).mpr (by exact_mod_cast (by omega : 1 < q'))
    positivity
  have hlog_st : -Real.logb 2 ((st.2.1 : ℝ) / (st.2.2.1 : ℝ)) ≤
      -Real.logb 2 (prefixCondProb D (x.drop k) (x.take k)) + 1 := by
    have hlog_mono : Real.logb 2 ((1 - 1 / (q' : ℝ)) ^ m * prefixCondProb D (x.drop k) (x.take k)) ≤
        Real.logb 2 ((st.2.1 : ℝ) / (st.2.2.1 : ℝ)) :=
      Real.logb_le_logb_of_le (by norm_num : (1 : ℝ) < 2) (mul_pos h1sub_pos hcond_pos) hprob_le
    rw [Real.logb_mul h1sub_pos.ne' hcond_pos.ne'] at hlog_mono
    have hm2_le : 2 * m ≤ q' := by
      dsimp only [q']; rw [arithQ'_eq]
      have h1 : m ≤ L := Nat.le_trans (Nat.sub_le _ _) hℓ_le_L
      nlinarith
    have hbern : -Real.logb 2 ((1 - 1 / (q' : ℝ)) ^ m) ≤ 1 :=
      neg_logb_one_sub_inv_pow_le_one hq'2 hm2_le
    linarith
  have hLv_bound : (arithCodewordLen st.2.1 st.2.2.1 : ℝ) ≤
      -Real.logb 2 (prefixCondProb D (x.drop k) (x.take k)) + 3 := by
    have h1 := arithCodewordLen_le_neg_logb heq_pos heq_le_den
    linarith
  have h3q' : 3 / (q' : ℝ) ≤ 1 / (q n : ℝ) := by
    have hq_real : (0 : ℝ) < (q n : ℝ) := by exact_mod_cast hq_pos
    have hq'_real : (0 : ℝ) < (q' : ℝ) := by positivity
    rw [div_le_div_iff₀ hq'_real hq_real]
    have h3qn : 3 * q n ≤ q' := by dsimp only [q']; rw [arithQ'_eq]; nlinarith
    have h3qnR : (3 : ℝ) * (q n : ℝ) ≤ (q' : ℝ) := by exact_mod_cast h3qn
    linarith
  have hlight_q : st.2.2.2.length ≤ lightCountRange D (1 / (q n : ℝ)) x k (ℓ n) :=
    hlight_le.trans (lightCountRange_mono_delta D h3q' x k (ℓ n))
  -- Now bound arithSerialize in all branches
  rw [arithSerialize_eq]
  have hk0 : min k (ℓ n) = k := Nat.min_eq_left hk
  dsimp only
  rw [hk0]
  split_ifs with h1 h2
  · -- mainCw branch
    set Lv := arithCodewordLen st.2.1 st.2.2.1
    set vVal := arithMidpointVal st.1.2 st.2.1 st.2.2.1 Lv
    have hv_lt : vVal < 2 ^ Lv := (arithMidpointVal_bounds heq_pos hsum_le).1
    have hv_len : (BitString.binaryWord Lv vVal).length = Lv := BitString.length_binaryWord hv_lt
    have hα_len : (encNat α).length ≤ (2 * L * q').size := by
      rw [encNat_apply, Nat.size_eq_bits_len]
      exact Nat.size_le.mpr hα
    have hk_len : (encNat k).length ≤ L.size := by
      rw [encNat_apply, Nat.size_eq_bits_len]
      exact Nat.size_le_size (hk.trans hℓ_le_L)
    have hlist_len : (encList (encPair encNat encBool) st.2.2.2).length ≤
        st.2.2.2.length * (4 * L.size + 5) :=
      length_encList_natBool_le st.2.2.2 L fun p hp => by
        have := (hmem p hp).2.1; omega
    have htwice : 2 * (st.2.2.2.length * (4 * L.size + 5)) =
        st.2.2.2.length * (8 * L.size + 10) := by ring
    have hcw_nat :
        (true :: encPair encNat (encPair encNat
            (encPair (encList (encPair encNat encBool)) encBits))
          (α, (k, (st.2.2.2, BitString.binaryWord Lv vVal)))).length ≤
        Lv + st.2.2.2.length * (8 * L.size + 10) +
          2 * (2 * L * q').size + 2 * L.size + 4 := by
      simp only [List.length_cons, length_encPair, encBits_apply, hv_len]
      omega
    have hcw_real :
        ((true :: encPair encNat (encPair encNat
            (encPair (encList (encPair encNat encBool)) encBits))
          (α, (k, (st.2.2.2, BitString.binaryWord Lv vVal)))).length : ℝ) ≤
        (Lv : ℝ) + (st.2.2.2.length : ℝ) * (8 * (L.size : ℝ) + 10) +
          2 * ((2 * L * q').size : ℝ) + 2 * (L.size : ℝ) + 4 := by
      exact_mod_cast hcw_nat
    have hlc_real : (st.2.2.2.length : ℝ) ≤ (lightCountRange D (1 / (q n : ℝ)) x k (ℓ n) : ℝ) := by
      exact_mod_cast hlight_q
    have hcoef_nn : (0 : ℝ) ≤ 8 * (L.size : ℝ) + 10 := by positivity
    have hmul_le := mul_le_mul_of_nonneg_right hlc_real hcoef_nn
    linarith
  · -- fallback because mainCw.length > ℓ n + 1
    set Lv := arithCodewordLen st.2.1 st.2.2.1
    set vVal := arithMidpointVal st.1.2 st.2.1 st.2.2.1 Lv
    have hv_lt : vVal < 2 ^ Lv := (arithMidpointVal_bounds heq_pos hsum_le).1
    have hv_len : (BitString.binaryWord Lv vVal).length = Lv := BitString.length_binaryWord hv_lt
    have hα_len : (encNat α).length ≤ (2 * L * q').size := by
      rw [encNat_apply, Nat.size_eq_bits_len]; exact Nat.size_le.mpr hα
    have hk_len : (encNat k).length ≤ L.size := by
      rw [encNat_apply, Nat.size_eq_bits_len]; exact Nat.size_le_size (hk.trans hℓ_le_L)
    have hlist_len : (encList (encPair encNat encBool) st.2.2.2).length ≤
        st.2.2.2.length * (4 * L.size + 5) :=
      length_encList_natBool_le st.2.2.2 L fun p hp => by have := (hmem p hp).2.1; omega
    have htwice : 2 * (st.2.2.2.length * (4 * L.size + 5)) =
        st.2.2.2.length * (8 * L.size + 10) := by ring
    have hfb_le : (false :: x.drop k).length ≤
        (true :: encPair encNat (encPair encNat
            (encPair (encList (encPair encNat encBool)) encBits))
          (α, (k, (st.2.2.2, BitString.binaryWord Lv vVal)))).length := by
      have h1' : (false :: x.drop k).length ≤ ℓ n + 1 := by simp [hxlen]
      omega
    have hcw_nat : (false :: x.drop k).length ≤
        Lv + st.2.2.2.length * (8 * L.size + 10) +
          2 * (2 * L * q').size + 2 * L.size + 4 := by
      refine hfb_le.trans ?_
      simp only [List.length_cons, length_encPair, encBits_apply, hv_len]
      omega
    have hcw_real : ((false :: x.drop k).length : ℝ) ≤
        (Lv : ℝ) + (st.2.2.2.length : ℝ) * (8 * (L.size : ℝ) + 10) +
          2 * ((2 * L * q').size : ℝ) + 2 * (L.size : ℝ) + 4 := by
      exact_mod_cast hcw_nat
    have hlc_real : (st.2.2.2.length : ℝ) ≤ (lightCountRange D (1 / (q n : ℝ)) x k (ℓ n) : ℝ) := by
      exact_mod_cast hlight_q
    have hmul_le :=
      mul_le_mul_of_nonneg_right hlc_real (by positivity : (0 : ℝ) ≤ 8 * (L.size : ℝ) + 10)
    linarith
  · -- fallback because Lv > ℓ n
    have hfb_le : (false :: x.drop k).length ≤ arithCodewordLen st.2.1 st.2.2.1 := by
      simp only [List.length_cons, List.length_drop, hxlen]
      omega
    have hfb_real : ((false :: x.drop k).length : ℝ) ≤ (arithCodewordLen st.2.1 st.2.2.1 : ℝ) := by
      exact_mod_cast hfb_le
    have hnn1 : (0 : ℝ) ≤ (lightCountRange D (1 / (q n : ℝ)) x k (ℓ n) : ℝ) *
        (8 * (L.size : ℝ) + 10) := by positivity
    have hnn2 : (0 : ℝ) ≤ 2 * ((2 * L * q').size : ℝ) + 2 * (L.size : ℝ) := by positivity
    linarith

/-- For a good advice `α` with canonical table `N0`, the decoder recovers `x.drop k` from the
deterministic codeword `arithSerialize ℓ x n k α encFinal` with probability at least
`1 - (ℓ n - k) / arithQP ℓ q n`. -/
private theorem arithDec_detCodeword_prob_ge {ℓ q : ℕ → ℕ}
    {P : (List Bool × Bool) × ℕ → ProbComp (ℕ × ℕ)} {x : List Bool} {n k α : ℕ}
    (hxlen : x.length = ℓ n) (hk : k ≤ ℓ n)
    {N0 : ℕ → ℕ} (hN0_le : ∀ i, N0 i ≤ arithG ℓ q n)
    (hN0_prob : ∀ i < ℓ n,
      1 - 1 / (arithQP ℓ q n : ℝ) ≤
        (((ProbComp.eval (P ((x.take i, false), n))).map fun v =>
          roundToGrid (arithG ℓ q n) (arithM ℓ q n) α v.1 v.2) (N0 i)).toReal) :
    let encFinal := arithEncDetLoop (arithG ℓ q n) (arithQ' ℓ q n) x N0 k (ℓ n - k)
    let cw := arithSerialize ℓ x n k α encFinal
    1 - ((ℓ n - k : ℕ) : ℝ) / (arithQP ℓ q n : ℝ) ≤
      ((ProbComp.eval (arithDec ℓ q P ((n, cw), x.take k))) (x.drop k)).toReal := by
  dsimp only
  set G := arithG ℓ q n
  set M := arithM ℓ q n
  set q' := arithQ' ℓ q n
  set m := ℓ n - k
  set encFinal := arithEncDetLoop G q' x N0 k m
  set cw := arithSerialize ℓ x n k α encFinal
  have hG : 0 < G := arithG_pos ℓ q n
  have hq' : 0 < q' := by have := arithQ'_ge_two ℓ q n; omega
  have hε_nn : (0 : ℝ) ≤ 1 / (arithQP ℓ q n : ℝ) := by positivity
  have hk0 : min k (ℓ n) = k := Nat.min_eq_left hk
  -- Case split on whether arithSerialize took mainCw or fallback
  dsimp only [cw] at *
  rw [arithSerialize_eq]
  dsimp only
  rw [hk0]
  split_ifs with h1 h2
  · -- Main codeword branch
    set Lv := arithCodewordLen encFinal.2.1 encFinal.2.2.1
    set vVal := arithMidpointVal encFinal.1.2 encFinal.2.1 encFinal.2.2.1 Lv
    have hinv := arithEncDetLoop_invariants G q' hG hq' x N0 hN0_le k m
    have hv_lt : vVal < 2 ^ Lv := (arithMidpointVal_bounds hinv.2.1 hinv.2.2.1).1
    have hv_len : (BitString.binaryWord Lv vVal).length = Lv := BitString.length_binaryWord hv_lt
    set rest := encPair encNat (encPair encNat (encPair (encList (encPair encNat encBool)) encBits))
      (α, (k, (encFinal.2.2.2, BitString.binaryWord Lv vVal)))
    have hα_dec : BitString.binaryValue (unframe rest).reverse = α := by
      simp [rest, encPair_apply, unframe_frame_append, encNat_apply,
        BitString.binaryValue_reverse_bits]
    have hk_dec : BitString.binaryValue (unframe (dropFrame rest)).reverse = k := by
      simp [rest, encPair_apply, dropFrame_frame_append, unframe_frame_append, encNat_apply,
        BitString.binaryValue_reverse_bits]
    have hlight_dec : unframe (dropFrame (dropFrame rest)) =
        encList (encPair encNat encBool) encFinal.2.2.2 := by
      simp [rest, encPair_apply, dropFrame_frame_append, unframe_frame_append]
    have hvBits_dec : dropFrame (dropFrame (dropFrame rest)) = BitString.binaryWord Lv vVal := by
      simp [rest, encPair_apply, dropFrame_frame_append, encBits_apply]
    have hLv_dec : min (BitString.binaryWord Lv vVal).length (ℓ n) = Lv := by
      rw [hv_len, Nat.min_eq_left h1]
    have hvVal_dec : BitString.binaryValue ((BitString.binaryWord Lv vVal).take Lv) = vVal := by
      rw [List.take_of_length_le hv_len.le, BitString.binaryValue_binaryWord]
    -- Simplify arithDec on mainCw
    have hdec_eq : arithDec ℓ q P ((n, true :: rest), x.take k) =
        (fun st => st.2.2.2.drop k) <$>
          OracleComp.iterate m
            (arithDecRandStep ℓ q P n α (encList (encPair encNat encBool) encFinal.2.2.2)
              vVal (2 ^ Lv))
            ((k, 0), (1, (1, x.take k))) := by
      simp only [arithDec_eq, List.headD_cons, List.tail_cons, hα_dec, hk_dec, hk0, hlight_dec,
        hvBits_dec, hLv_dec, hvVal_dec]
      rfl
    rw [hdec_eq]
    -- Track deterministic arithDecDetLoop
    let detStep : ArithDecState → ArithDecState := fun st =>
      arithDecStep G vVal (2 ^ Lv) encFinal.2.2.2 (N0 st.1.1) st
    have hdet_eq : ∀ r : ℕ, detStep^[r] ((k, 0), (1, (1, x.take k))) =
        arithDecDetLoop G vVal (2 ^ Lv) encFinal.2.2.2 N0 k (x.take k) r := by
      intro r
      induction r with
      | zero => rfl
      | succ r ih => rw [Function.iterate_succ_apply', ih]; rfl
    have hcorr := arithDecDetLoop_correct G q' hG hq' x N0 hN0_le k m (by omega)
    have hiter_ge := eval_iterate_det_ge
      (arithDecRandStep ℓ q P n α (encList (encPair encNat encBool) encFinal.2.2.2) vVal (2 ^ Lv))
      detStep ((k, 0), (1, (1, x.take k))) m (1 / (arithQP ℓ q n : ℝ)) hε_nn fun r hr => by
        rw [hdet_eq r, hdet_eq (r + 1)]
        set decR := arithDecDetLoop G vVal (2 ^ Lv) encFinal.2.2.2 N0 k (x.take k) r
        obtain ⟨hidx_eq, _, _, _, hacc_eq⟩ := hcorr r (Nat.le_of_lt hr)
        have hmidx : (arithEncDetLoop G q' x N0 k r).1.1 = k + r :=
          (arithEncDetLoop_invariants G q' hG hq' x N0 hN0_le k r).1
        have hidx_r : decR.1.1 = k + r := hidx_eq.trans hmidx
        have hnext_eq : arithDecDetLoop G vVal (2 ^ Lv) encFinal.2.2.2 N0 k (x.take k) (r + 1) =
            arithDecStep G vVal (2 ^ Lv) encFinal.2.2.2 (N0 (k + r)) decR := by
          rw [arithDecDetLoop_succ]
          change arithDecStep G vVal (2 ^ Lv) encFinal.2.2.2 (N0 decR.1.1) decR = _
          rw [hidx_r]
        rw [hnext_eq]
        rw [arithDecRandStep_eq]; dsimp only
        rw [findInEncodedLight_encList]
        cases hfind : encFinal.2.2.2.find? (fun p => p.1 == decR.1.1) with
        | some p =>
          rcases p with ⟨j', b'⟩
          simp only [Option.map_some, arithDecStep_eq, hfind, ProbComp.eval_pure,
            PMF.pure_apply_self, ENNReal.toReal_one]
          linarith
        | none =>
          have hfind_kr : encFinal.2.2.2.find? (fun p => p.1 == k + r) = none := hidx_r ▸ hfind
          simp only [Option.map_none, arithDecStep_eq, hidx_r]
          have hprob_r := hN0_prob (k + r) (by omega)
          refine hprob_r.trans (ENNReal.toReal_mono (PMF.apply_ne_top _ _) ?_)
          simp only [ProbComp.eval_map, PMF.map_apply]
          refine tsum_le_tsum fun v => ?_
          by_cases hv : N0 (k + r) = roundToGrid G M α v.1 v.2
          · rw [← hv, hacc_eq]
            simp [hfind_kr, G]
          · simp [hv]
    have hfinal_drop : (detStep^[m] ((k, 0), (1, (1, x.take k)))).2.2.2.drop k = x.drop k := by
      rw [hdet_eq m]
      have hacc_m := (hcorr m le_rfl).2.2.2.2
      rw [hacc_m, show k + m = ℓ n by omega, ← hxlen, List.take_length]
    have hle_map :
        (ProbComp.eval (OracleComp.iterate m
          (arithDecRandStep ℓ q P n α (encList (encPair encNat encBool) encFinal.2.2.2)
            vVal (2 ^ Lv))
          ((k, 0), (1, (1, x.take k)))) (detStep^[m] ((k, 0), (1, (1, x.take k))))) ≤
        (ProbComp.eval ((fun st => st.2.2.2.drop k) <$>
          OracleComp.iterate m
            (arithDecRandStep ℓ q P n α (encList (encPair encNat encBool) encFinal.2.2.2)
              vVal (2 ^ Lv))
            ((k, 0), (1, (1, x.take k))))) (x.drop k) := by
      rw [ProbComp.eval_map, PMF.map_apply]
      have h1 :
          (ProbComp.eval (OracleComp.iterate m
            (arithDecRandStep ℓ q P n α (encList (encPair encNat encBool) encFinal.2.2.2)
              vVal (2 ^ Lv))
            ((k, 0), (1, (1, x.take k)))) (detStep^[m] ((k, 0), (1, (1, x.take k))))) =
          @ite ℝ≥0∞ (x.drop k = (detStep^[m] ((k, 0), (1, (1, x.take k)))).2.2.2.drop k)
            (Classical.propDecidable _)
            (ProbComp.eval (OracleComp.iterate m
              (arithDecRandStep ℓ q P n α (encList (encPair encNat encBool) encFinal.2.2.2)
                vVal (2 ^ Lv))
              ((k, 0), (1, (1, x.take k)))) (detStep^[m] ((k, 0), (1, (1, x.take k))))) 0 := by
        simp [hfinal_drop]
      rw [h1]
      exact le_tsum (fun st => @ite ℝ≥0∞ (x.drop k = st.2.2.2.drop k)
        (Classical.propDecidable _)
        (ProbComp.eval (OracleComp.iterate m
          (arithDecRandStep ℓ q P n α (encList (encPair encNat encBool) encFinal.2.2.2)
            vVal (2 ^ Lv))
          ((k, 0), (1, (1, x.take k)))) st) 0) _
    have hreal := ENNReal.toReal_mono (PMF.apply_ne_top _ _) hle_map
    have hmul_div : (m : ℝ) * (1 / (arithQP ℓ q n : ℝ)) = (m : ℝ) / (arithQP ℓ q n : ℝ) := by ring
    linarith
  · -- Fallback branch (mainCw.length > ℓ n + 1): decodes with probability 1
    simp only [arithDec_eq, List.headD_cons, beq_self_eq_true, ↓reduceIte, List.tail_cons,
      ProbComp.eval_pure, PMF.pure_apply_self, ENNReal.toReal_one]
    have : 0 ≤ (m : ℝ) / (arithQP ℓ q n : ℝ) := by positivity
    linarith
  · -- Fallback branch (Lv > ℓ n): decodes with probability 1
    simp only [arithDec_eq, List.headD_cons, beq_self_eq_true, ↓reduceIte, List.tail_cons,
      ProbComp.eval_pure, PMF.pure_apply_self, ENNReal.toReal_one]
    have : 0 ≤ (m : ℝ) / (arithQP ℓ q n : ℝ) := by positivity
    linarith

/-- Uniform-advice lower bound over `goodAlpha ⊆ Fin (arithM ℓ q n)` for any predicate `f` on
emitted codewords that holds with value at least `c` on each canonical deterministic codeword
`detCw α`. -/
private theorem arithEnc_goodAlpha_lb
    {ℓ q : ℕ → ℕ} {P : (List Bool × Bool) × ℕ → ProbComp (ℕ × ℕ)}
    {x : List Bool} {n k : ℕ} (hk : k ≤ ℓ n)
    (goodAlpha : Finset (Fin (arithM ℓ q n)))
    (detCw : ℕ → List Bool)
    (hgood_card : arithM ℓ q n - ℓ n ≤ goodAlpha.card)
    (hdet_prob : ∀ α ∈ goodAlpha,
      1 - ((ℓ n - k : ℕ) : ℝ) / (arithQP ℓ q n : ℝ) ≤
        ((ProbComp.eval (do
          let st ← OracleComp.iterate (ℓ n - k) (arithEncRandStep ℓ q P x n α.1)
            ((k, 0), (1, (1, [])))
          pure (arithSerialize ℓ x n k α.1 st))) (detCw α.1)).toReal)
    (f : List Bool → ℝ≥0∞) (hf1 : ∀ cw, f cw ≤ 1)
    {c : ℝ} (_hc0 : 0 ≤ c) (hc1 : c ≤ 1)
    (hfc : ∀ α ∈ goodAlpha, c ≤ (f (detCw α.1)).toReal) :
    1 - (ℓ n : ℝ) / (arithM ℓ q n : ℝ) - ((ℓ n - k : ℕ) : ℝ) / (arithQP ℓ q n : ℝ) - (1 - c) ≤
      (∑' cw : List Bool, (ProbComp.eval (arithEnc ℓ q P ((x, n), k))) cw * f cw).toReal := by
  let L := arithL ℓ n
  let q' := arithQ' ℓ q n
  let M := arithM ℓ q n
  let qP := arithQP ℓ q n
  let m := ℓ n - k
  have hM_b := arithM_bounds ℓ q n
  have hM_pos : 0 < M := by omega
  have hk0 : min k (ℓ n) = k := Nat.min_eq_left hk
  let : Nonempty (Fin M) := ⟨⟨0, hM_pos⟩⟩
  let g : Fin M → PMF (List Bool) := fun α =>
    ProbComp.eval (do
      let st ← OracleComp.iterate m (arithEncRandStep ℓ q P x n α.1) ((k, 0), (1, (1, [])))
      pure (arithSerialize ℓ x n k α.1 st))
  have henc_law : ProbComp.eval (arithEnc ℓ q P ((x, n), k)) =
      (PMF.uniformOfFintype (Fin M)).bind g := by
    simp only [arithEnc_eq, hk0, ProbComp.eval_bind, ProbComp.eval_sampleBinaryNat,
      PMF.bind_map, g, m]
    rfl
  have htsum_eq :
      (∑' cw : List Bool, (ProbComp.eval (arithEnc ℓ q P ((x, n), k))) cw * f cw) =
      ∑ α : Fin M, (M : ℝ≥0∞)⁻¹ * ∑' cw : List Bool, g α cw * f cw := by
    rw [henc_law]
    calc (∑' cw : List Bool, ((PMF.uniformOfFintype (Fin M)).bind g) cw * f cw)
        = ∑' cw : List Bool, (∑' α : Fin M, (M : ℝ≥0∞)⁻¹ * (g α cw * f cw)) := by
          refine tsum_congr fun cw => ?_
          rw [PMF.bind_apply, ← ENNReal.tsum_mul_right]
          refine tsum_congr fun α => ?_
          rw [PMF.uniformOfFintype_apply, Fintype.card_fin, mul_assoc]
      _ = ∑' α : Fin M, ∑' cw : List Bool, (M : ℝ≥0∞)⁻¹ * (g α cw * f cw) := tsum_comm
      _ = ∑ α : Fin M, (M : ℝ≥0∞)⁻¹ * ∑' cw : List Bool, g α cw * f cw := by
          rw [tsum_fintype]
          refine Finset.sum_congr rfl fun α _ => ENNReal.tsum_mul_left
  have hsum_ge :
      ∑ α ∈ goodAlpha, (M : ℝ≥0∞)⁻¹ * (g α (detCw α.1) * f (detCw α.1)) ≤
      ∑ α : Fin M, (M : ℝ≥0∞)⁻¹ * ∑' cw : List Bool, g α cw * f cw := by
    calc ∑ α ∈ goodAlpha, (M : ℝ≥0∞)⁻¹ * (g α (detCw α.1) * f (detCw α.1))
        ≤ ∑ α ∈ goodAlpha, (M : ℝ≥0∞)⁻¹ * ∑' cw : List Bool, g α cw * f cw := by
          refine Finset.sum_le_sum fun α _ => mul_le_mul_of_nonneg_left ?_ bot_le
          exact le_tsum (fun cw => g α cw * f cw) (detCw α.1)
      _ ≤ ∑ α : Fin M, _ := Finset.sum_le_univ_sum_of_nonneg fun _ => bot_le
  have htop_rhs :
      (∑ α : Fin M, (M : ℝ≥0∞)⁻¹ * ∑' cw : List Bool, g α cw * f cw) ≠ ⊤ := by
    rw [← htsum_eq]
    have hle_one :
        (∑' cw : List Bool, (ProbComp.eval (arithEnc ℓ q P ((x, n), k))) cw * f cw) ≤ 1 := by
      calc (∑' cw : List Bool, (ProbComp.eval (arithEnc ℓ q P ((x, n), k))) cw * f cw)
          ≤ ∑' cw : List Bool, (ProbComp.eval (arithEnc ℓ q P ((x, n), k))) cw * 1 :=
            tsum_le_tsum fun cw => mul_le_mul_of_nonneg_left (hf1 cw) bot_le
        _ = 1 := by simp only [mul_one, PMF.tsum_coe]
    exact ne_top_of_le_ne_top ENNReal.one_ne_top hle_one
  rw [htsum_eq]
  have hreal_ge := ENNReal.toReal_mono htop_rhs hsum_ge
  have hterm_ne_top : ∀ α ∈ goodAlpha,
      (M : ℝ≥0∞)⁻¹ * (g α (detCw α.1) * f (detCw α.1)) ≠ ⊤ := by
    intro α _
    exact ENNReal.mul_ne_top (ENNReal.inv_ne_top.mpr (Nat.cast_ne_zero.mpr hM_pos.ne'))
      (ENNReal.mul_ne_top (PMF.apply_ne_top _ _) (ne_top_of_le_ne_top ENNReal.one_ne_top (hf1 _)))
  rw [ENNReal.toReal_sum hterm_ne_top] at hreal_ge
  have hper : ∀ α ∈ goodAlpha,
      (1 / (M : ℝ)) * (c - (m : ℝ) / (qP : ℝ)) ≤
        ((M : ℝ≥0∞)⁻¹ * (g α (detCw α.1) * f (detCw α.1))).toReal := by
    intro α hα
    rw [ENNReal.toReal_mul, ENNReal.toReal_inv, ENNReal.toReal_natCast, ENNReal.toReal_mul,
      ← one_div]
    refine mul_le_mul_of_nonneg_left ?_ (by positivity)
    have hp1 := hdet_prob α hα
    have hp2 := hfc α hα
    have hle1_a := PMF.toReal_apply_le_one (g α) (detCw α.1)
    have hle1_b : (f (detCw α.1)).toReal ≤ 1 := by
      simpa using ENNReal.toReal_mono ENNReal.one_ne_top (hf1 (detCw α.1))
    have hmul := mul_ge_add_sub_one hle1_a hle1_b
    dsimp only [g] at hmul ⊢
    linarith
  have hsum_real : (goodAlpha.card : ℝ) / (M : ℝ) * (c - (m : ℝ) / (qP : ℝ)) ≤
      ∑ α ∈ goodAlpha, ((M : ℝ≥0∞)⁻¹ * (g α (detCw α.1) * f (detCw α.1))).toReal := by
    calc (goodAlpha.card : ℝ) / (M : ℝ) * (c - (m : ℝ) / (qP : ℝ))
        = ∑ _α ∈ goodAlpha, (1 / (M : ℝ)) * (c - (m : ℝ) / (qP : ℝ)) := by
          simp [Finset.sum_const, nsmul_eq_mul]; ring
      _ ≤ _ := Finset.sum_le_sum hper
  have hfrac_le1 : (goodAlpha.card : ℝ) / (M : ℝ) ≤ 1 := by
    rw [div_le_one (by positivity : (0 : ℝ) < (M : ℝ))]
    have : goodAlpha.card ≤ M := by
      calc goodAlpha.card ≤ (Finset.univ : Finset (Fin M)).card := Finset.card_le_univ _
        _ = M := by simp
    exact_mod_cast this
  have hc_sub_le1 : c - (m : ℝ) / (qP : ℝ) ≤ 1 := by
    have : 0 ≤ (m : ℝ) / (qP : ℝ) := by positivity
    linarith
  have hmul_prod := mul_ge_add_sub_one hfrac_le1 hc_sub_le1
  have hsub_frac : 1 - (ℓ n : ℝ) / (M : ℝ) ≤ (goodAlpha.card : ℝ) / (M : ℝ) := by
    have hℓ_le_M : ℓ n ≤ M := by
      have := le_arithL ℓ n; have := hM_b.1; have := arithQ'_ge_two ℓ q n; nlinarith
    have h1 : ((M - ℓ n : ℕ) : ℝ) ≤ (goodAlpha.card : ℝ) := by exact_mod_cast hgood_card
    rw [Nat.cast_sub hℓ_le_M] at h1
    have : 1 - (ℓ n : ℝ) / (M : ℝ) = ((M : ℝ) - (ℓ n : ℝ)) / (M : ℝ) := by
      field_simp [(by positivity : (M : ℝ) ≠ 0)]
    rw [this]
    exact div_le_div_of_nonneg_right h1 (by positivity)
  linarith

/-! ### Section 6: `lemma_arithmeticEncoding` and `thm_nbpToCoding` (`sec_codingthm.tex:47,163`) -/

/-- **Lemma (`lemma: arithmetic encoding`, `sec_codingthm.tex:163`)**:
If `D` over `{0, 1}^{ℓ(n)}` is next-bits-predictable on `S` with error parameter `arithQP ℓ q`
(`= 64 * max(ℓ(n), 1) * (6 * max(ℓ(n), 1) * q(n) + 2)^3`), then `arithEnc` and `arithDec`
form a uniform strict PPT encoding/decoding pair with:
1. Unconditional codeword length cap `|cw| ≤ ℓ(n) + 1` on every output in the support.
2. Joint decoding accuracy `≥ 1 - 1 / (max(ℓ(n), 1) * q(n))`.
3. With probability `≥ 1 - 1 / (max(ℓ(n), 1) * q(n))` over `Enc` alone, the codeword `cw`
   satisfies BOTH the conditional length bound
   `|cw| ≤ -log₂ D_n^*(x_{[k:ℓ(n)]} | x_{[k]}) +
          num^{k,ℓ(n)}_{1/q(n)}(x) * (8 * (max(ℓ n) 1).size + 10)
          + (2 * (2 * max(ℓ n) 1 * arithQ' ℓ q n).size + 2 * (max(ℓ n) 1).size + 8)`
   AND `Pr_{Dec}[Dec((n, cw), x_{[k]}) = x_{[k:ℓ(n)]}] ≥ 2/3`
   (in fact `≥ 1 - 1 / (2 * arithQ' ℓ q n)`).
4. Universal-TM program realization: there exist a monotone polynomial `p` and uniform strict PPT
   `ProgEnc` outputting universal-TM programs `π = hdr ++ encPair encNat encBits (n, cw)`
   satisfying the same conditional length bound plus `hdr.length + 2 * n.size + 1` and
   `2 / 3 ≤ randProb π (x.take k) (p.eval n) (x.drop k)`, hence the `condRK (p.eval n)` bound. -/
theorem lemma_arithmeticEncoding {D : ℕ → PMF (List Bool)} {ℓ q : ℕ → ℕ}
    {S : ℕ → Set (List Bool)}
    (hℓ : ComputableInPolyTime ℓ encUnary encUnary)
    (hD_len : ∀ n x, x ∈ (D n).support → x.length = ℓ n)
    (hq : ComputableInPolyTime q encUnary encUnary)
    (hq_pos : ∀ n, 0 < q n)
    (hNBP : NextBitsPredictable D S (arithQP ℓ q)) :
    ∃ (Enc : (List Bool × ℕ) × ℕ → ProbComp (List Bool))
      (Dec : (ℕ × List Bool) × List Bool → ProbComp (List Bool))
      (ProgEnc : (List Bool × ℕ) × ℕ → ProbComp (List Bool))
      (p : Polynomial ℕ) (cHdr : ℕ),
      IsPPTOn (encPair (encPair encBits encUnary) encUnary) encBits Enc ∧
      IsPPTOn (encPair (encPair encUnary encBits) encBits) encBits Dec ∧
      IsPPTOn (encPair (encPair encBits encUnary) encUnary) encBits ProgEnc ∧
      (∀ n, n + 1 ≤ p.eval n) ∧ Monotone p.eval ∧
      (∀ n x k cw, x.length = ℓ n → cw ∈ (ProbComp.eval (Enc ((x, n), k))).support →
        cw.length ≤ ℓ n + 1) ∧
      ∀ n x, x ∈ S n → x ∈ (D n).support → ∀ k ≤ ℓ n,
        let bound : ℝ :=
          -Real.logb 2 (prefixCondProb (D n) (x.drop k) (x.take k)) +
          (lightCountRange (D n) (1 / (q n : ℝ)) x k (ℓ n) : ℝ) *
            (8 * ((arithL ℓ n).size : ℝ) + 10) +
          (2 * ((2 * arithL ℓ n * arithQ' ℓ q n).size : ℝ) +
            2 * ((arithL ℓ n).size : ℝ) + 8)
        -- (1) Joint decoding accuracy
        1 - 1 / ((arithL ℓ n * q n : ℕ) : ℝ) ≤
          (((ProbComp.eval (Enc ((x, n), k))).bind fun cw =>
            (ProbComp.eval (Dec ((n, cw), x.take k))).map fun z =>
              decide (z = x.drop k)) true).toReal ∧
        -- (2) High-probability length + individual-codeword decodability
        1 - 1 / ((arithL ℓ n * q n : ℕ) : ℝ) ≤
          (((ProbComp.eval (Enc ((x, n), k))).map fun cw =>
            decide ((cw.length : ℝ) ≤ bound ∧
              2 / 3 ≤ ((ProbComp.eval (Dec ((n, cw), x.take k))) (x.drop k)).toReal)) true).toReal ∧
        -- (3) Universal-TM `rK^{p(n)}` bound
        condRK (p.eval n) (x.drop k) (x.take k) ≠ ⊤ ∧
        ((condRK (p.eval n) (x.drop k) (x.take k)).toNat : ℝ) ≤
          bound + (cHdr + 2 * n.size + 1 : ℕ) ∧
        -- (4) Efficient universal-TM program encoder `ProgEnc`
        1 - 1 / ((arithL ℓ n * q n : ℕ) : ℝ) ≤
          (((ProbComp.eval (ProgEnc ((x, n), k))).map fun π =>
            decide ((π.length : ℝ) ≤ bound + (cHdr + 2 * n.size + 1 : ℕ) ∧
              2 / 3 ≤ randProb π (x.take k) (p.eval n) (x.drop k))) true).toReal := by
  rcases hNBP with ⟨P, hP_ppt, hP_acc⟩
  let Enc := arithEnc ℓ q P
  let Dec := arithDec ℓ q P
  have hEnc_ppt : IsPPTOn (encPair (encPair encBits encUnary) encUnary) encBits Enc :=
    isPPTOn_arithEnc hℓ hq hP_ppt
  have hDec_ppt : IsPPTOn (encPair (encPair encUnary encBits) encBits) encBits Dec :=
    isPPTOn_arithDec hℓ hq hP_ppt
  obtain ⟨pDec, hdr, hpDec_ge, hpDec_mono, hpDec_run⟩ :=
    exists_condRandRunFor_of_binaryParam_ppt hDec_ppt
  obtain ⟨cℓ, dℓ, hℓ_bound⟩ := hℓ.polyBounded.exists_le
  let pIn : Polynomial ℕ :=
    Polynomial.X + Polynomial.C (2 * cℓ) * (Polynomial.X + Polynomial.C 1) ^ dℓ + Polynomial.C 1
  let p : Polynomial ℕ := pDec.comp pIn + Polynomial.X + Polynomial.C 1
  let ProgEnc : (List Bool × ℕ) × ℕ → ProbComp (List Bool) := fun a =>
    (fun cw => hdr ++ encPair encNat encBits (a.1.2, cw)) <$> Enc a
  have hProgEnc_ppt : IsPPTOn (encPair (encPair encBits encUnary) encUnary) encBits ProgEnc := by
    have hn_in : ComputableInPolyTime
        (fun z : ((List Bool × ℕ) × ℕ) × List Bool => z.1.1.2)
        (encPair (encPair (encPair encBits encUnary) encUnary) encBits) encNat :=
      ComputableInPolyTime.unary_to_binary.comp
        ((ComputableInPolyTime.snd encBits encUnary).comp
          ((ComputableInPolyTime.fst _ encUnary).comp (ComputableInPolyTime.fst _ encBits)))
    have hcw_in : ComputableInPolyTime
        (fun z : ((List Bool × ℕ) × ℕ) × List Bool => z.2)
        (encPair (encPair (encPair encBits encUnary) encUnary) encBits) encBits :=
      ComputableInPolyTime.snd _ encBits
    have hwrap : ComputableInPolyTime
        (fun z : ((List Bool × ℕ) × ℕ) × List Bool =>
          hdr ++ encPair encNat encBits (z.1.1.2, z.2))
        (encPair (encPair (encPair encBits encUnary) encUnary) encBits) encBits :=
      ComputableInPolyTime.bitsAppend (ComputableInPolyTime.const hdr)
        ((hn_in.prod hcw_in).of_enc_eq fun _ => rfl)
    exact hEnc_ppt.map_with hwrap
  have hp_ge : ∀ n, n + 1 ≤ p.eval n := fun n => by
    simp [p, Polynomial.eval_add, Polynomial.eval_X]
  have hp_mono : Monotone p.eval := fun a b hab => p.monotone_eval hab
  have hpDec_le_p : ∀ (n : ℕ) (cw y : List Bool),
      cw.length ≤ ℓ n + 1 → y.length ≤ ℓ n →
      pDec.eval (n + cw.length + y.length) ≤ p.eval n := by
    intro n cw y hcw hy
    have hℓ_le : ℓ n ≤ cℓ * (n + 1) ^ dℓ := by
      simpa [encUnary_apply] using hℓ_bound n
    have hin : n + cw.length + y.length ≤ pIn.eval n := by
      simp only [pIn, Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_pow,
        Polynomial.eval_C, Polynomial.eval_X]
      nlinarith
    have h1 : pDec.eval (n + cw.length + y.length) ≤ (pDec.comp pIn).eval n := by
      rw [Polynomial.eval_comp]; exact hpDec_mono hin
    have h2 : (pDec.comp pIn).eval n ≤ p.eval n := by
      dsimp only [p]
      simp only [Polynomial.eval_add, Polynomial.eval_X, Polynomial.eval_C]
      omega
    exact h1.trans h2
  refine ⟨Enc, Dec, ProgEnc, p, hdr.length, hEnc_ppt, hDec_ppt, hProgEnc_ppt, hp_ge, hp_mono,
    fun n x k cw hx hcw => arithEnc_support_length_le ℓ q P x n k hx hcw, ?_⟩
  intro n x hxS hxD k hk
  dsimp only
  have hxlen : x.length = ℓ n := hD_len n x hxD
  set L := arithL ℓ n
  set q' := arithQ' ℓ q n
  set G := arithG ℓ q n
  set w := arithW ℓ q n
  set M := arithM ℓ q n
  set qP := arithQP ℓ q n
  set m := ℓ n - k
  have hL_pos : 0 < L := arithL_pos ℓ n
  have hq'_ge2 : 2 ≤ q' := arithQ'_ge_two ℓ q n
  have hG_pos : 0 < G := arithG_pos ℓ q n
  have hM_b := arithM_bounds ℓ q n
  have hM_pos : 0 < M := by omega
  have h4GM : 4 * G * M ≤ qP := four_mul_arithG_mul_arithM_le ℓ q n
  have hqP_pos : 0 < qP := by have := hq_pos n; dsimp only [qP]; rw [arithQP_eq]; positivity
  -- Build good advice set `goodAlpha : Finset (Fin M)` and canonical table `canon : ℕ → ℕ → ℕ`
  classical
  have hbad_exists : ∀ i : Fin (ℓ n), ∃ α₀ : Fin M,
      ∀ α : Fin M, α ≠ α₀ → ∀ v₁ v₂ : ℕ × ℕ,
        |ratOfPair v₁ - prefixCondProb (D n) [false] (x.take i.1)| ≤ 1 / (qP : ℝ) →
        |ratOfPair v₂ - prefixCondProb (D n) [false] (x.take i.1)| ≤ 1 / (qP : ℝ) →
        roundToGrid G M α.1 v₁.1 v₁.2 = roundToGrid G M α.1 v₂.1 v₂.2 := by
    intro i
    have hle_inv : 1 / (qP : ℝ) ≤ 1 / (4 * (G : ℝ) * (M : ℝ)) := by
      apply one_div_le_one_div_of_le (by positivity)
      exact_mod_cast h4GM
    obtain ⟨bad, hbad⟩ :=
      roundToGrid_pseudoDet hG_pos hM_pos (prefixCondProb (D n) [false] (x.take i.1))
    exact ⟨bad, fun α hα w₁ w₂ hw1 hw2 => hbad α hα w₁ w₂ (hw1.trans hle_inv) (hw2.trans hle_inv)⟩
  choose badFn hbadFn using hbad_exists
  let badSet : Finset (Fin M) := Finset.univ.image badFn
  let goodAlpha : Finset (Fin M) := Finset.univ \ badSet
  have hbad_card : badSet.card ≤ ℓ n :=
    (Finset.card_image_le).trans (by simp)
  have hgood_card : M - ℓ n ≤ goodAlpha.card := by
    have h1 : goodAlpha.card = M - badSet.card := by
      have hsub : badSet ⊆ Finset.univ := Finset.subset_univ _
      rw [Finset.card_sdiff_of_subset hsub, Finset.card_univ, Fintype.card_fin]
    omega
  have hex_good_v : ∀ i < ℓ n,
      ∃ v : ℕ × ℕ, |ratOfPair v - prefixCondProb (D n) [false] (x.take i)| ≤ 1 / (qP : ℝ) := by
    intro i hi
    have hacc := hP_acc n x hxS hxD i (by omega) false
    have hqP_ge2 : (2 : ℝ) ≤ (qP : ℝ) := by
      have : 2 ≤ qP := by
        have h1 : 1 ≤ L := hL_pos
        have h3 : 1 ≤ q' ^ 3 := Nat.one_le_pow 3 q' (by omega)
        have h4 : 2 ≤ 64 * L * q' ^ 3 := by nlinarith
        exact h4
      exact_mod_cast this
    have hpos_prob :
        0 < (((ProbComp.eval (P ((x.take i, false), n))).map fun v =>
          decide (|ratOfPair v - prefixCondProb (D n) [false] (x.take i)| ≤
            1 / (qP : ℝ))) true).toReal := by
      have hdiv : 1 / (qP : ℝ) ≤ 1 / 2 := one_div_le_one_div_of_le (by norm_num) hqP_ge2
      linarith
    have hne0 : ((ProbComp.eval (P ((x.take i, false), n))).map fun v =>
        decide (|ratOfPair v - prefixCondProb (D n) [false] (x.take i)| ≤
          1 / (qP : ℝ))) true ≠ 0 := by
      intro hz; rw [hz] at hpos_prob; simp at hpos_prob
    have hmem : true ∈ ((ProbComp.eval (P ((x.take i, false), n))).map fun v =>
        decide (|ratOfPair v - prefixCondProb (D n) [false] (x.take i)| ≤
          1 / (qP : ℝ))).support := Function.mem_support.mpr hne0
    rw [PMF.mem_support_map_iff] at hmem
    rcases hmem with ⟨v, _, hv⟩
    exact ⟨v, of_decide_eq_true hv⟩
  let canonV (i : ℕ) : ℕ × ℕ :=
    if hi : i < ℓ n then Classical.choose (hex_good_v i hi) else (0, 0)
  let canon (α i : ℕ) : ℕ := roundToGrid G M α (canonV i).1 (canonV i).2
  -- Properties of every α ∈ goodAlpha
  have hgood_props : ∀ α ∈ goodAlpha,
      (∀ i, canon α.1 i ≤ G) ∧
      (∀ i < ℓ n, ∀ b : Bool,
        |((if b then G - canon α.1 i else canon α.1 i : ℕ) : ℝ) / (G : ℝ) -
          prefixCondProb (D n) [b] (x.take i)| ≤ 1 / ((q' : ℝ) ^ 2)) ∧
      (∀ i < ℓ n,
        1 - 1 / (qP : ℝ) ≤
          (((ProbComp.eval (P ((x.take i, false), n))).map fun v =>
            roundToGrid G M α.1 v.1 v.2) (canon α.1 i)).toReal) := by
    intro α hα
    refine ⟨fun i => roundToGrid_le _ _ _ _ _, ?_, ?_⟩
    · intro i hi b
      have hcv : |ratOfPair (canonV i) - prefixCondProb (D n) [false] (x.take i)| ≤
        1 / (qP : ℝ) := by
        dsimp only [canonV]
        split_ifs
        exact Classical.choose_spec (hex_good_v i hi)
      have hpref_pos : 0 < prefixProb (D n) (x.take i) := by
        rw [prefixProb_eq]
        have hle : D n x ≤ (D n).map (fun z => decide (z.take (x.take i).length =
          x.take i)) true := by
          rw [PMF.map_apply]
          have h1 : D n x =
              @ite ℝ≥0∞ (true = decide (x.take (x.take i).length = x.take i))
                (Classical.propDecidable _) (D n x) 0 := by
            simp [List.length_take, eq_comm]
          rw [h1]
          exact le_tsum (fun z : List Bool =>
            @ite ℝ≥0∞ (true = decide (z.take (x.take i).length = x.take i))
              (Classical.propDecidable _) (D n z) 0) x
        exact lt_of_lt_of_le
          (ENNReal.toReal_pos (Function.mem_support.mp hxD) (PMF.apply_ne_top _ _))
          (ENNReal.toReal_mono (PMF.apply_ne_top _ _) hle)
      have hsum1 : prefixCondProb (D n) [false] (x.take i) +
          prefixCondProb (D n) [true] (x.take i) = 1 :=
        prefixCondProb_add_bits (D n) (x.take i) hpref_pos fun z hz => by
          rw [hD_len n z hz, List.length_take, Nat.min_eq_left (by omega)]; exact hi
      have hp0_nn : 0 ≤ prefixCondProb (D n) [false] (x.take i) := by
        rw [prefixCondProb_eq, prefixProb_eq]; positivity
      have hp1_nn : 0 ≤ prefixCondProb (D n) [true] (x.take i) := by
        rw [prefixCondProb_eq, prefixProb_eq]; positivity
      have hp0_le1 : prefixCondProb (D n) [false] (x.take i) ≤ 1 := by linarith
      have hle_inv : 1 / (qP : ℝ) ≤ 1 / (4 * (G : ℝ) * (M : ℝ)) :=
        one_div_le_one_div_of_le (by positivity) (by exact_mod_cast h4GM)
      have hdist0 : |(canon α.1 i : ℝ) / (G : ℝ) - prefixCondProb (D n) [false] (x.take i)| ≤
          1 / ((q' : ℝ) ^ 2) := by
        have hd := roundToGrid_dist_le hG_pos hM_pos α.2 hp0_nn hp0_le1 (hcv.trans hle_inv)
        have h2G : 2 / (G : ℝ) ≤ 1 / ((q' : ℝ) ^ 2) := by
          simp only [G, arithG_eq, Nat.cast_mul, Nat.cast_pow, Nat.cast_ofNat]
          rw [div_le_div_iff₀ (by positivity) (by positivity)]; nlinarith
        exact hd.trans h2G
      cases b
      · simpa using hdist0
      · have hle : canon α.1 i ≤ G := roundToGrid_le _ _ _ _ _
        have hG_real : (0 : ℝ) < (G : ℝ) := by positivity
        have heq : ((G - canon α.1 i : ℕ) : ℝ) / (G : ℝ) -
            prefixCondProb (D n) [true] (x.take i) =
            -(((canon α.1 i : ℝ) / (G : ℝ)) - prefixCondProb (D n) [false] (x.take i)) := by
          rw [Nat.cast_sub hle, sub_div, div_self hG_real.ne']; linarith
        simpa [heq, abs_sub_comm] using hdist0
    · intro i hi
      have hnotbad : α ≠ badFn ⟨i, hi⟩ := fun heq =>
        (Finset.mem_sdiff.mp hα).2 (Finset.mem_image.mpr ⟨⟨i, hi⟩, Finset.mem_univ _, heq.symm⟩)
      have hcv : |ratOfPair (canonV i) - prefixCondProb (D n) [false] (x.take i)| ≤
        1 / (qP : ℝ) := by
        dsimp only [canonV]
        split_ifs
        exact Classical.choose_spec (hex_good_v i hi)
      have hacc := hP_acc n x hxS hxD i (by omega) false
      refine hacc.trans (ENNReal.toReal_mono (PMF.apply_ne_top _ _) ?_)
      simp only [PMF.map_apply]
      refine tsum_le_tsum fun v => ?_
      by_cases hv : |ratOfPair v - prefixCondProb (D n) [false] (x.take i)| ≤
          ((arithQP ℓ q n : ℝ))⁻¹
      · have hv' : |ratOfPair v - prefixCondProb (D n) [false] (x.take i)| ≤ 1 / (qP : ℝ) := by
          simpa [one_div] using hv
        have heq := hbadFn ⟨i, hi⟩ α hnotbad v (canonV i) hv' hcv
        simp [hv, canon, heq]
      · simp [hv]
  -- Define deterministic codeword for each α
  let detCw (α : ℕ) : List Bool :=
    arithSerialize ℓ x n k α (arithEncDetLoop G q' x (canon α) k m)
  set bound : ℝ :=
    -Real.logb 2 (prefixCondProb (D n) (x.drop k) (x.take k)) +
    (lightCountRange (D n) (1 / (q n : ℝ)) x k (ℓ n) : ℝ) * (8 * (L.size : ℝ) + 10) +
    (2 * ((2 * L * q').size : ℝ) + 2 * (L.size : ℝ) + 8)
  -- Key per-good-α facts
  have hgood_cw : ∀ α ∈ goodAlpha,
      ((detCw α.1).length : ℝ) ≤ bound ∧
      1 - (m : ℝ) / (qP : ℝ) ≤
        ((ProbComp.eval (Dec ((n, detCw α.1), x.take k))) (x.drop k)).toReal ∧
      1 - (m : ℝ) / (qP : ℝ) ≤
        ((ProbComp.eval (do
          let st ← OracleComp.iterate m (arithEncRandStep ℓ q P x n α.1) ((k, 0), (1, (1, [])))
          pure (arithSerialize ℓ x n k α.1 st))) (detCw α.1)).toReal := by
    intro α hα
    obtain ⟨hN0_le, hN0_acc, hN0_prob⟩ := hgood_props α hα
    refine ⟨arithSerialize_length_bound hxD hxlen hk (hq_pos n) α.2 hN0_le hN0_acc,
      arithDec_detCodeword_prob_ge hxlen hk hN0_le hN0_prob, ?_⟩
    -- Track arithEncRandStep against arithEncDetLoop
    let detStep : ArithEncState → ArithEncState := fun st =>
      arithEncStep G q' (x.getD st.1.1 false) (canon α.1 st.1.1) st
    have hdet_eq : ∀ r : ℕ, detStep^[r] ((k, 0), (1, (1, []))) =
        arithEncDetLoop G q' x (canon α.1) k r := by
      intro r
      induction r with
      | zero => rfl
      | succ r ih => rw [Function.iterate_succ_apply', ih]; rfl
    have hiter := eval_iterate_det_ge (arithEncRandStep ℓ q P x n α.1) detStep
      ((k, 0), (1, (1, []))) m (1 / (qP : ℝ)) (by positivity) fun r hr => by
        rw [hdet_eq r, hdet_eq (r + 1)]
        set stR := arithEncDetLoop G q' x (canon α.1) k r
        have hidx_r : stR.1.1 = k + r :=
          (arithEncDetLoop_invariants G q' hG_pos (by omega) x (canon α.1) hN0_le k r).1
        have hnext_eq : arithEncDetLoop G q' x (canon α.1) k (r + 1) =
            arithEncStep G q' (x.getD (k + r) false) (canon α.1 (k + r)) stR := by
          rw [arithEncDetLoop_succ]
          change arithEncStep G q' (x.getD stR.1.1 false) (canon α.1 stR.1.1) stR = _
          rw [hidx_r]
        rw [hnext_eq]
        rw [arithEncRandStep_eq]; dsimp only
        rw [hidx_r]
        refine (hN0_prob (k + r) (by omega)).trans (ENNReal.toReal_mono (PMF.apply_ne_top _ _) ?_)
        simp only [ProbComp.eval_map, PMF.map_apply]
        refine tsum_le_tsum fun v => ?_
        by_cases hv : canon α.1 (k + r) = roundToGrid G M α.1 v.1 v.2
        · rw [← hv]; simp [G, q']
        · simp [hv]
    have hle_ser :
        (ProbComp.eval (OracleComp.iterate m (arithEncRandStep ℓ q P x n α.1) ((k, 0), (1, (1,
          []))))
          (arithEncDetLoop G q' x (canon α.1) k m)) ≤
        (ProbComp.eval (do
          let st ← OracleComp.iterate m (arithEncRandStep ℓ q P x n α.1) ((k, 0), (1, (1, [])))
          pure (arithSerialize ℓ x n k α.1 st))) (detCw α.1) := by
      rw [ProbComp.eval_bind, PMF.bind_apply]
      have h1 :
          (ProbComp.eval (OracleComp.iterate m (arithEncRandStep ℓ q P x n α.1) ((k, 0), (1, (1,
            []))))
            (arithEncDetLoop G q' x (canon α.1) k m)) =
          (ProbComp.eval (OracleComp.iterate m (arithEncRandStep ℓ q P x n α.1) ((k, 0), (1, (1,
            []))))
            (arithEncDetLoop G q' x (canon α.1) k m)) *
          ProbComp.eval (pure (arithSerialize ℓ x n k α.1 (arithEncDetLoop G q' x (canon α.1) k m)))
            (detCw α.1) := by
        simp [detCw]
      rw [h1]
      exact le_tsum (fun st =>
        (ProbComp.eval (OracleComp.iterate m (arithEncRandStep ℓ q P x n α.1) ((k, 0), (1, (1,
          [])))) st) *
        ProbComp.eval (pure (arithSerialize ℓ x n k α.1 st)) (detCw α.1))
        (arithEncDetLoop G q' x (canon α.1) k m)
    rw [hdet_eq m] at hiter
    have hreal := ENNReal.toReal_mono (PMF.apply_ne_top _ _) hle_ser
    have hmul_div : (m : ℝ) * (1 / (qP : ℝ)) = (m : ℝ) / (qP : ℝ) := by ring
    linarith
  -- Elementary numeric bounds on error probabilities
  have hm_qP_le : (m : ℝ) / (qP : ℝ) ≤ 1 / (4 * (q' : ℝ)) := by
    have h1 : 4 * m * q' ≤ qP := by
      dsimp only [qP]; rw [arithQP_eq]
      have : m ≤ L := Nat.le_trans (Nat.sub_le _ _) (le_arithL ℓ n)
      have := arithQ'_ge_two ℓ q n
      have hq3 : q' ≤ q' ^ 3 := Nat.le_self_pow (by decide : 3 ≠ 0) q'
      nlinarith
    rw [div_le_div_iff₀ (by positivity) (by positivity)]
    have : (m : ℝ) * (4 * (q' : ℝ)) ≤ (qP : ℝ) := by
      exact_mod_cast (by linarith : m * (4 * q') ≤ qP)
    linarith
  have hdec_ge_twothirds : (2 / 3 : ℝ) ≤ 1 - (m : ℝ) / (qP : ℝ) := by
    have : 1 / (4 * (q' : ℝ)) ≤ 1 / 8 :=
      one_div_le_one_div_of_le (by norm_num) (by exact_mod_cast (by omega : 8 ≤ 4 * q'))
    linarith
  have hLM_le : (ℓ n : ℝ) / (M : ℝ) ≤ 1 / (2 * (q' : ℝ)) := by
    have h1 : 2 * ℓ n * q' ≤ M := by
      have : ℓ n ≤ L := le_arithL ℓ n
      have := hM_b.1
      nlinarith
    rw [div_le_div_iff₀ (by positivity) (by positivity)]
    have : (ℓ n : ℝ) * (2 * (q' : ℝ)) ≤ (M : ℝ) := by
      exact_mod_cast (by linarith : ℓ n * (2 * q') ≤ M)
    linarith
  have hgood_frac : 1 - 1 / (2 * (q' : ℝ)) ≤ (goodAlpha.card : ℝ) / (M : ℝ) := by
    have hsub : (M : ℝ) - (ℓ n : ℝ) ≤ (goodAlpha.card : ℝ) := by
      have hℓ_le_M : ℓ n ≤ M := by
        have := le_arithL ℓ n; have := hM_b.1; nlinarith
      have h1 : ((M - ℓ n : ℕ) : ℝ) ≤ (goodAlpha.card : ℝ) := by exact_mod_cast hgood_card
      rw [Nat.cast_sub hℓ_le_M] at h1
      exact h1
    have hdiv : 1 - (ℓ n : ℝ) / (M : ℝ) ≤ (goodAlpha.card : ℝ) / (M : ℝ) := by
      rw [one_sub_div (by positivity : (M : ℝ) ≠ 0)]
      exact div_le_div_of_nonneg_right hsub (by positivity)
    linarith
  have hq'_inv : 1 / (q' : ℝ) ≤ 1 / ((L * q n : ℕ) : ℝ) := by
    apply one_div_le_one_div_of_le (by exact_mod_cast Nat.mul_pos hL_pos (hq_pos n))
    have : L * q n ≤ q' := by dsimp only [q']; rw [arithQ'_eq]; nlinarith
    exact_mod_cast this
  have hq'_sum : 1 / (2 * (q' : ℝ)) + 2 * (1 / (4 * (q' : ℝ))) ≤ 1 / (q' : ℝ) := by
    have hq'_pos : (0 : ℝ) < (q' : ℝ) := by positivity
    field_simp [hq'_pos.ne']
    linarith
  -- (1) Joint decoding accuracy
  have hjoint : 1 - 1 / ((L * q n : ℕ) : ℝ) ≤
      (((ProbComp.eval (Enc ((x, n), k))).bind fun cw =>
        (ProbComp.eval (Dec ((n, cw), x.take k))).map fun z =>
          decide (z = x.drop k)) true).toReal := by
    let f : List Bool → ℝ≥0∞ := fun cw =>
      (ProbComp.eval (Dec ((n, cw), x.take k))) (x.drop k)
    have hdec_eq : ∀ cw,
        ((ProbComp.eval (Dec ((n, cw), x.take k))).map fun z => decide (z = x.drop k)) true =
          f cw := fun cw => by
      rw [PMF.map_apply, tsum_eq_single (x.drop k)]
      · simp [f]
      · intro z hz; simp [hz]
    have hbind_eq :
        ((ProbComp.eval (Enc ((x, n), k))).bind fun cw =>
          (ProbComp.eval (Dec ((n, cw), x.take k))).map fun z => decide (z = x.drop k)) true =
        ∑' cw : List Bool, (ProbComp.eval (Enc ((x, n), k))) cw * f cw := by
      rw [PMF.bind_apply]
      exact tsum_congr fun cw => by rw [hdec_eq cw]
    rw [hbind_eq]
    have hlb := arithEnc_goodAlpha_lb hk goodAlpha detCw hgood_card
      (fun α hα => (hgood_cw α hα).2.2) f (fun cw => PMF.coe_le_one _ _)
      (by linarith) (sub_le_self 1 (by positivity)) (fun α hα => (hgood_cw α hα).2.1)
    dsimp only [Enc]
    linarith
  -- (2) High-probability length + individual-codeword decodability
  have hlen_dec : 1 - 1 / ((L * q n : ℕ) : ℝ) ≤
      (((ProbComp.eval (Enc ((x, n), k))).map fun cw =>
        decide ((cw.length : ℝ) ≤ bound ∧
          2 / 3 ≤ ((ProbComp.eval (Dec ((n, cw), x.take k))) (x.drop k)).toReal)) true).toReal := by
    let pred : List Bool → Bool := fun cw =>
      decide ((cw.length : ℝ) ≤ bound ∧
        2 / 3 ≤ ((ProbComp.eval (Dec ((n, cw), x.take k))) (x.drop k)).toReal)
    let f : List Bool → ℝ≥0∞ := fun cw => if pred cw = true then 1 else 0
    have hmap_eq :
        ((ProbComp.eval (Enc ((x, n), k))).map pred) true =
        ∑' cw : List Bool, (ProbComp.eval (Enc ((x, n), k))) cw * f cw := by
      rw [PMF.map_apply]
      refine tsum_congr fun cw => ?_
      cases hpcw : pred cw <;> simp [f, hpcw]
    rw [hmap_eq]
    have hlb := arithEnc_goodAlpha_lb hk goodAlpha detCw hgood_card
      (fun α hα => (hgood_cw α hα).2.2) f (fun cw => by dsimp [f]; split_ifs <;> simp)
      zero_le_one le_rfl fun α hα => by
        have h1 := (hgood_cw α hα).1
        have h2 := hdec_ge_twothirds.trans (hgood_cw α hα).2.1
        have hp : pred (detCw α.1) = true := decide_eq_true ⟨h1, h2⟩
        simp [f, hp]
    have hpos4 : (0 : ℝ) ≤ 1 / (4 * (q' : ℝ)) := by positivity
    dsimp only [Enc]
    linarith
  -- (3) & (4) Universal-TM `rK^{p(n)}` bound and `ProgEnc`
  have hprog_prob : 1 - 1 / ((L * q n : ℕ) : ℝ) ≤
      (((ProbComp.eval (ProgEnc ((x, n), k))).map fun π =>
        decide ((π.length : ℝ) ≤ bound + (hdr.length + 2 * n.size + 1 : ℕ) ∧
          2 / 3 ≤ randProb π (x.take k) (p.eval n) (x.drop k))) true).toReal := by
    refine hlen_dec.trans (ENNReal.toReal_mono (PMF.apply_ne_top _ _) ?_)
    dsimp only [ProgEnc]
    rw [ProbComp.eval_map, PMF.map_comp]
    refine PMF.map_true_mono _ fun cw hcw_supp hgood => ?_
    simp only [Function.comp_apply, decide_eq_true_eq] at hgood ⊢
    rcases hgood with ⟨hcw_len, hdec_prob⟩
    have hcw_supp' : cw ∈ (ProbComp.eval (arithEnc ℓ q P ((x, n), k))).support := hcw_supp
    have hcw_cap : cw.length ≤ ℓ n + 1 := arithEnc_support_length_le ℓ q P x n k hxlen hcw_supp'
    have hy_cap : (x.take k).length ≤ ℓ n := (List.length_take_le k x).trans hk
    have hrand : randProb (hdr ++ encPair encNat encBits (n, cw)) (x.take k) (p.eval n) (x.drop k) =
        ((ProbComp.eval (Dec ((n, cw), x.take k))) (x.drop k)).toReal :=
      hpDec_run n cw (x.take k) (p.eval n) (hpDec_le_p n cw (x.take k) hcw_cap hy_cap) (x.drop k)
    refine ⟨?_, hrand ▸ hdec_prob⟩
    rw [hdr_encPair_length hdr cw n, Nat.cast_add]
    linarith
  have hgood_nonempty : goodAlpha.Nonempty := by
    rw [Finset.nonempty_iff_ne_empty]
    intro hempty
    rw [hempty, Finset.card_empty] at hgood_card
    have hM_le_l : M ≤ ℓ n := by omega
    have := hM_b.1; have := le_arithL ℓ n; have := arithQ'_ge_two ℓ q n; nlinarith
  rcases hgood_nonempty with ⟨α₀, hα₀⟩
  have hcw₀_len : (detCw α₀.1).length ≤ ℓ n + 1 :=
    arithSerialize_length_le ℓ x n k α₀.1 _ hxlen
  have hπ₀_rand : 2 / 3 ≤ randProb (hdr ++ encPair encNat encBits (n, detCw α₀.1))
      (x.take k) (p.eval n) (x.drop k) := by
    rw [hpDec_run n (detCw α₀.1) (x.take k) (p.eval n)
      (hpDec_le_p n (detCw α₀.1) (x.take k) hcw₀_len ((List.length_take_le k x).trans hk))
      (x.drop k)]
    exact hdec_ge_twothirds.trans (hgood_cw α₀ hα₀).2.1
  have hrk_le : condRK (p.eval n) (x.drop k) (x.take k) ≤
      ((hdr ++ encPair encNat encBits (n, detCw α₀.1)).length : ℕ∞) :=
    condRKAt_le_length hπ₀_rand
  have hrk_ne_top : condRK (p.eval n) (x.drop k) (x.take k) ≠ ⊤ :=
    ne_top_of_le_ne_top (ENat.natCast_ne_top _) hrk_le
  have hrk_toNat : ((condRK (p.eval n) (x.drop k) (x.take k)).toNat : ℝ) ≤
      bound + (hdr.length + 2 * n.size + 1 : ℕ) := by
    have hnat : (condRK (p.eval n) (x.drop k) (x.take k)).toNat ≤
        (hdr ++ encPair encNat encBits (n, detCw α₀.1)).length := by
      rw [← ENat.natCast_le_natCast, ENat.natCast_toNat hrk_ne_top]
      exact hrk_le
    rw [hdr_encPair_length hdr (detCw α₀.1) n] at hnat
    exact cast_add_toReal_le hnat (hgood_cw α₀ hα₀).1
  exact ⟨hjoint, hlen_dec, hrk_ne_top, hrk_toNat, hprog_prob⟩

/-- **Theorem (`thm: nbp to coding`, `sec_codingthm.tex:47`)**:
Meta-theorem converting a next-bits predictor on `S ⊆ supp(D)` into a conditional `rK^{p(n)}`
coding theorem with an efficient PPT encoder `ProgEnc`, with universal hidden constants
independent of `ℓ` and `q`. -/
theorem thm_nbpToCoding {D : ℕ → PMF (List Bool)} {ℓ : ℕ → ℕ} {q : Polynomial ℕ}
    (hℓ : ComputableInPolyTime ℓ encUnary encUnary)
    (hD_len : ∀ n x, x ∈ (D n).support → x.length = ℓ n)
    (hq_pos : ∀ n, 0 < q.eval n) :
    ∃ pReq : Polynomial ℕ, (∀ n, 0 < pReq.eval n) ∧
      ∀ {S : ℕ → Set (List Bool)},
        NextBitsPredictable D S (fun n => pReq.eval n) →
        ∃ (p : Polynomial ℕ) (ProgEnc : (List Bool × ℕ) × ℕ → ProbComp (List Bool)) (C₀ : ℕ),
          IsPPTOn (encPair (encPair encBits encUnary) encUnary) encBits ProgEnc ∧
          (∀ n, n + 1 ≤ p.eval n) ∧ Monotone p.eval ∧
          ∀ n x, x ∈ S n → x ∈ (D n).support → ∀ k ≤ ℓ n,
            let bound : ℝ :=
              -Real.logb 2 (prefixCondProb (D n) (x.drop k) (x.take k)) +
              (lightCountRange (D n) (1 / ((q.eval n : ℕ) : ℝ)) x k (ℓ n) : ℝ) *
                (8 * ((max (ℓ n) 1).size : ℝ) + 10) +
              (2 * ((2 * max (ℓ n) 1 * arithQ' ℓ (fun m => q.eval m) n).size : ℝ) +
                2 * ((max (ℓ n) 1).size : ℝ) + 2 * (n.size : ℝ) + (C₀ : ℝ))
            condRK (p.eval n) (x.drop k) (x.take k) ≠ ⊤ ∧
            ((condRK (p.eval n) (x.drop k) (x.take k)).toNat : ℝ) ≤ bound ∧
            1 - 1 / ((q.eval n : ℕ) : ℝ) ≤
              (((ProbComp.eval (ProgEnc ((x, n), k))).map fun π =>
                decide ((π.length : ℝ) ≤ bound ∧
                  2 / 3 ≤ randProb π (x.take k) (p.eval n) (x.drop k))) true).toReal := by
  obtain ⟨cℓ, dℓ, hℓ_bound⟩ := hℓ.polyBounded.exists_le
  let pL : Polynomial ℕ := Polynomial.C cℓ * (Polynomial.X + Polynomial.C 1) ^ dℓ + Polynomial.C 1
  let pQ' : Polynomial ℕ := Polynomial.C 6 * pL * q + Polynomial.C 2
  let pReq : Polynomial ℕ := Polynomial.C 64 * pL * pQ' ^ 3
  have hpReq_ge : ∀ n, arithQP ℓ (fun m => q.eval m) n ≤ pReq.eval n := fun n => by
    have hℓn : ℓ n ≤ cℓ * (n + 1) ^ dℓ := by simpa [encUnary_apply] using hℓ_bound n
    have hLn : arithL ℓ n ≤ pL.eval n := by
      simp only [arithL_eq, pL, Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_pow,
        Polynomial.eval_C, Polynomial.eval_X]
      omega
    have hQ'n : arithQ' ℓ (fun m => q.eval m) n ≤ pQ'.eval n := by
      simp only [arithQ'_eq, pQ', Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_C]
      nlinarith
    simp only [arithQP_eq, pReq, Polynomial.eval_mul, Polynomial.eval_pow, Polynomial.eval_C]
    have hpow : arithQ' ℓ (fun m => q.eval m) n ^ 3 ≤ pQ'.eval n ^ 3 :=
      Nat.pow_le_pow_left hQ'n 3
    exact Nat.mul_le_mul (Nat.mul_le_mul_left 64 hLn) hpow
  have hpReq_pos : ∀ n, 0 < pReq.eval n := fun n => by
    have h1 := hpReq_ge n
    have h2 : 0 < arithQP ℓ (fun m => q.eval m) n := by
      rw [arithQP_eq]; have := arithL_pos ℓ n; have := arithQ'_ge_two ℓ (fun m => q.eval m) n
      positivity
    omega
  refine ⟨pReq, hpReq_pos, fun {S} hNBP => ?_⟩
  have hNBP' : NextBitsPredictable D S (arithQP ℓ (fun m => q.eval m)) := by
    rcases hNBP with ⟨P, hP_ppt, hP_acc⟩
    refine ⟨P, hP_ppt, fun n x hxS hxD i hi b => ?_⟩
    have hle : arithQP ℓ (fun m => q.eval m) n ≤ pReq.eval n := hpReq_ge n
    have hinv : 1 / ((pReq.eval n : ℕ) : ℝ) ≤ 1 / ((arithQP ℓ (fun m => q.eval m) n : ℕ) : ℝ) :=
      one_div_le_one_div_of_le (by
        have : 0 < arithQP ℓ (fun m => q.eval m) n := by
          rw [arithQP_eq]; have := arithL_pos ℓ n; have := arithQ'_ge_two ℓ (fun m => q.eval m) n
          positivity
        exact_mod_cast this) (by exact_mod_cast hle)
    refine (by linarith : 1 - 1 / ((arithQP ℓ (fun m => q.eval m) n : ℕ) : ℝ) ≤
        1 - 1 / ((pReq.eval n : ℕ) : ℝ)).trans ?_
    refine (hP_acc n x hxS hxD i hi b).trans (ENNReal.toReal_mono (PMF.apply_ne_top _ _) ?_)
    refine PMF.map_true_mono _ fun v _ hv => ?_
    simp only [decide_eq_true_eq] at hv ⊢
    exact hv.trans hinv
  obtain ⟨_, _, ProgEnc, p, cHdr, _, _, hProgEnc_ppt, hp_ge, hp_mono, _, hspec⟩ :=
    lemma_arithmeticEncoding hℓ hD_len (ComputableInPolyTime.unary_eval q) hq_pos hNBP'
  refine ⟨p, ProgEnc, cHdr + 9, hProgEnc_ppt, hp_ge, hp_mono, fun n x hxS hxD k hk => ?_⟩
  obtain ⟨_, _, hrk_ne, hrk_le, hprog⟩ := hspec n x hxS hxD k hk
  have hbound_eq :
      (-Real.logb 2 (prefixCondProb (D n) (x.drop k) (x.take k)) +
        (lightCountRange (D n) (1 / ((q.eval n : ℕ) : ℝ)) x k (ℓ n) : ℝ) *
          (8 * ((arithL ℓ n).size : ℝ) + 10) +
        (2 * ((2 * arithL ℓ n * arithQ' ℓ (fun m => q.eval m) n).size : ℝ) +
          2 * ((arithL ℓ n).size : ℝ) + 8)) +
      ((cHdr + 2 * n.size + 1 : ℕ) : ℝ) =
      -Real.logb 2 (prefixCondProb (D n) (x.drop k) (x.take k)) +
      (lightCountRange (D n) (1 / ((q.eval n : ℕ) : ℝ)) x k (ℓ n) : ℝ) *
        (8 * ((max (ℓ n) 1).size : ℝ) + 10) +
      (2 * ((2 * max (ℓ n) 1 * arithQ' ℓ (fun m => q.eval m) n).size : ℝ) +
        2 * ((max (ℓ n) 1).size : ℝ) + 2 * (n.size : ℝ) + ((cHdr + 9 : ℕ) : ℝ)) := by
    simp only [arithL_eq, Nat.cast_add, Nat.cast_mul, Nat.cast_ofNat]
    ring
  rw [hbound_eq] at hrk_le hprog
  have hinv_Lq : 1 / ((arithL ℓ n * q.eval n : ℕ) : ℝ) ≤ 1 / ((q.eval n : ℕ) : ℝ) := by
    apply one_div_le_one_div_of_le (by exact_mod_cast hq_pos n)
    have : q.eval n ≤ arithL ℓ n * q.eval n :=
      Nat.le_mul_of_pos_left _ (arithL_pos ℓ n)
    exact_mod_cast this
  exact ⟨hrk_ne, hrk_le, (sub_le_sub_left hinv_Lq 1).trans hprog⟩

end Papers.arxiv_2409_12744
