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

public import Papers.arxiv_2409_12744.AmpCodec
public import Papers.arxiv_2409_12744.IOPRG
public import Papers.arxiv_2409_12744.OptimalCoding
import Papers.arxiv_2409_12744.NBPCoding
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.BitString
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.List
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.Binary
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.Div
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.Eq
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.Max
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.Unpair
import CslibFrontier.Computability.Probabilistic.CoinTape.Bounds
import CslibFrontier.Computability.Probabilistic.PPT.Capture
import CslibFrontier.Probability.BitString
import CslibFrontier.Probability.BitString.List
import CslibFrontier.Probability.PMF.Bind
import CslibFrontier.Probability.PMF.Bool
import CslibFrontier.Probability.PMF.Event
import CslibFrontier.Probability.PMF.Map
import CslibFrontier.Probability.PMF.ToReal
import Mathlib.Analysis.SpecialFunctions.Log.Base
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics

/-!
# OWF Characterization via Optimal Uniform Randomized Compression (`t:char-owf`)

This module formalizes Theorem `t:char-owf` (`main.tex:383`) using the amplified error-reduction
codec `Papers.arxiv_2409_12744.ampCodec_pointwise` from `AmpCodec.lean`, the infinitely-often
PRG from `IOPRG.lean`, and the arithmetic optimal coding theorem from `OptimalCoding.lean`.
-/

public section

namespace Papers.arxiv_2409_12744

open Cslib Cslib.Crypto Cslib.Probability Cslib.Probability.PMF Cslib.BitString Filter
  Turing.MultiTapeTM
open scoped BigOperators ENNReal NNReal Cslib.Probability.PMF

/-! ### Section 1: Counting lower bound and uniform probability helpers -/

private lemma nat_sum_two_pow_mul_sub_le (n : ℕ) :
    ∑ k ∈ Finset.range n, 2 ^ k * (n - k) ≤ 2 * 2 ^ n := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Finset.sum_range_succ, show n + 1 - n = 1 by omega, mul_one]
    have hterm : ∑ k ∈ Finset.range n, 2 ^ k * (n + 1 - k) =
        ∑ k ∈ Finset.range n, (2 ^ k * (n - k) + 2 ^ k) := by
      refine Finset.sum_congr rfl fun k hk => ?_
      rw [Finset.mem_range] at hk
      rw [show n + 1 - k = (n - k) + 1 by omega, mul_add, mul_one]
    have hpow_sum : ∑ k ∈ Finset.range n, 2 ^ k ≤ 2 ^ n := by
      clear ih hterm
      induction n with
      | zero => simp
      | succ m ihm =>
        rw [Finset.sum_range_succ, pow_succ']
        omega
    rw [hterm, Finset.sum_add_distrib, pow_succ']
    omega

/-- Injective compression lower bound on `{0, 1}^n`: for any deterministic map
`enc : BitString n → List Bool` and decoder `dec : List Bool → List Bool`, the average truncated
length score `score(x) = if dec (enc x) = List.ofFn x then min (enc x).length n else n` has
expectation at least `n - 2` over `x ~ U_n`. -/
private lemma avg_score_uniform_ge (n : ℕ) (enc : BitString n → List Bool)
    (dec : List Bool → List Bool) :
    ((n : ℝ) - 2) ≤
      ∑ x : BitString n, (1 / (2 : ℝ) ^ n) *
        ((if dec (enc x) = List.ofFn x then min (enc x).length n else n : ℕ) : ℝ) := by
  classical
  let score : BitString n → ℕ := fun x =>
    if dec (enc x) = List.ofFn x then min (enc x).length n else n
  have hscore_le : ∀ x : BitString n, score x ≤ n := fun x => by
    dsimp only [score]
    split_ifs <;> [exact min_le_right _ _; exact le_rfl]
  have hdeficit : ∑ x : BitString n, (n - score x) ≤ 2 * 2 ^ n := by
    let S (k : ℕ) : Finset (BitString n) :=
      Finset.univ.filter fun x => dec (enc x) = List.ofFn x ∧ (enc x).length = k
    have hSk_card : ∀ k, (S k).card ≤ 2 ^ k := by
      intro k
      calc (S k).card
          ≤ ((Finset.univ : Finset (BitString k))).card := by
            refine Finset.card_le_card_of_injOn (fun x => BitString.ofList k (enc x))
              (fun _ _ => Finset.mem_univ _) (fun x hx y hy heq => ?_)
            simp only [S, Finset.mem_coe, Finset.mem_filter, Finset.mem_univ, true_and] at hx hy
            have henc : enc x = enc y := by
              have hof := congrArg (List.ofFn : BitString k → List Bool) heq
              simpa [BitString.ofFn_ofList hx.2, BitString.ofFn_ofList hy.2] using hof
            exact List.ofFn_injective (hx.1.symm.trans (by rw [henc, hy.1]))
        _ = 2 ^ k := by simp [Fintype.card_bool]
    have hpart :
        ∑ x : BitString n, (n - score x) =
        ∑ k ∈ Finset.range n, (S k).card * (n - k) := by
      have hfilter :
          ∑ x : BitString n, (n - score x) =
          ∑ x ∈ (Finset.range n).biUnion S, (n - score x) := by
        symm
        refine Finset.sum_subset (Finset.subset_univ _) fun x _ hx => ?_
        by_contra hnz
        apply hx
        have hlt : score x < n := by omega
        dsimp only [score] at hlt
        split_ifs at hlt with hdec
        · rw [Finset.mem_biUnion]
          exact ⟨(enc x).length, Finset.mem_range.mpr (by omega),
            Finset.mem_filter.mpr ⟨Finset.mem_univ _, hdec, rfl⟩⟩
        · omega
      rw [hfilter, Finset.sum_biUnion (fun i _ j _ hij =>
        Finset.disjoint_filter.mpr fun x _ hi hj => hij (hi.2.symm.trans hj.2))]
      refine Finset.sum_congr rfl fun k hk => ?_
      rw [Finset.mem_range] at hk
      have hconst : ∀ x ∈ S k, n - score x = n - k := fun x hx => by
        simp only [S, Finset.mem_filter, Finset.mem_univ, true_and] at hx
        simp [score, hx.1, hx.2, min_eq_left hk.le]
      rw [Finset.sum_congr rfl hconst, Finset.sum_const, smul_eq_mul]
    rw [hpart]
    calc ∑ k ∈ Finset.range n, (S k).card * (n - k)
        ≤ ∑ k ∈ Finset.range n, 2 ^ k * (n - k) :=
          Finset.sum_le_sum fun k _ => Nat.mul_le_mul_right _ (hSk_card k)
      _ ≤ 2 * 2 ^ n := nat_sum_two_pow_mul_sub_le n
  have hsum_add : ∑ x : BitString n, (score x : ℝ) +
      ∑ x : BitString n, ((n - score x : ℕ) : ℝ) = (n : ℝ) * (2 : ℝ) ^ n := by
    rw [← Finset.sum_add_distrib]
    have hpt : ∀ x : BitString n, (score x : ℝ) + ((n - score x : ℕ) : ℝ) = (n : ℝ) :=
      fun x => by exact_mod_cast Nat.add_sub_cancel' (hscore_le x)
    simp [hpt, Fintype.card_bool, mul_comm]
  have hsum_real : ((n : ℝ) - 2) * (2 : ℝ) ^ n ≤ ∑ x : BitString n, (score x : ℝ) := by
    have hdef_r : ∑ x : BitString n, ((n - score x : ℕ) : ℝ) ≤ 2 * (2 : ℝ) ^ n := by
      exact_mod_cast hdeficit
    linarith
  rw [← Finset.mul_sum]
  have h2n : (0 : ℝ) < (2 : ℝ) ^ n := by positivity
  rw [one_div_mul_eq_div, le_div_iff₀ h2n]
  simpa [score] using hsum_real

private lemma prob_binaryValue_lt_of_le (b s : ℕ) (hs : s ≤ 2 ^ b) :
    (((BitString.uniformList b).map fun r => decide (BitString.binaryValue r < s)) true).toReal =
      (s : ℝ) / (2 : ℝ) ^ b := by
  classical
  rw [BitString.uniformList, PMF.map_comp, PMF.map_apply,
    ENNReal.tsum_toReal_eq (fun _ => by split_ifs <;> simp), tsum_fintype]
  let S : Finset (Fin b → Bool) :=
    Finset.univ.filter fun u => BitString.binaryValue (List.ofFn u) < s
  have hcard : S.card = s := by
    rw [← Finset.card_range s]
    refine Finset.card_bij (fun u _ => BitString.binaryValue (List.ofFn u))
      (fun u hu => Finset.mem_range.mpr (Finset.mem_filter.mp hu).2)
      (fun u₁ _ u₂ _ h => List.ofFn_injective
        (BitString.binaryValue_injective_of_length_eq (by simp) h))
      (fun v hv => by
        obtain ⟨u, hu⟩ :=
          BitString.exists_binaryValue_eq (lt_of_lt_of_le (Finset.mem_range.mp hv) hs)
        exact ⟨u, Finset.mem_filter.mpr ⟨Finset.mem_univ u, hu ▸ Finset.mem_range.mp hv⟩, hu⟩)
  trans ∑ _u ∈ S, (1 / (2 : ℝ) ^ b)
  · dsimp only [S]
    rw [Finset.sum_filter]
    refine Finset.sum_congr rfl fun u _ => ?_
    by_cases hu : BitString.binaryValue (List.ofFn u) < s
    · simp [hu, PMF.uniformOfFintype_apply, Fintype.card_bool, one_div]
    · simp [hu]
  · rw [Finset.sum_const, nsmul_eq_mul, hcard, mul_one_div]

private lemma uniformList_map_expect {α : Type*} (B : ℕ) (g : List Bool → α) (f : α → ℝ) :
    ∑ r : BitString B, (1 / (2 : ℝ) ^ B) * f (g (List.ofFn r)) =
      ∑' a : α, (((BitString.uniformList B).map g) a).toReal * f a := by
  classical
  have hfin : ((BitString.uniformList B).map g).support.Finite := by
    refine ((Set.finite_univ : (Set.univ : Set (BitString B)).Finite).image
      fun r => g (List.ofFn r)).subset fun a ha => ?_
    rw [PMF.mem_support_map_iff] at ha
    rcases ha with ⟨r, hr, rfl⟩
    exact ⟨BitString.ofList B r, Set.mem_univ _, by
      simp [BitString.ofFn_ofList (BitString.length_of_mem_support_uniformList hr)]⟩
  let S : Finset α := hfin.toFinset
  have hR :
      (∑' a : α, (((BitString.uniformList B).map g) a).toReal * f a) =
      ∑ a ∈ S, (((BitString.uniformList B).map g) a).toReal * f a := by
    refine tsum_eq_sum fun a ha => ?_
    have hnot : a ∉ ((BitString.uniformList B).map g).support := fun h =>
      ha (hfin.mem_toFinset.mpr h)
    rw [((BitString.uniformList B).map g).apply_eq_zero_iff a |>.mpr hnot, ENNReal.toReal_zero,
      zero_mul]
  symm
  rw [hR]
  have hpt : ∀ a ∈ S, (((BitString.uniformList B).map g) a).toReal =
      ∑ r : BitString B, if a = g (List.ofFn r) then (1 / (2 : ℝ) ^ B) else 0 := by
    intro a _
    rw [BitString.uniformList, PMF.map_comp, PMF.map_apply,
      ENNReal.tsum_toReal_eq (fun _ => by split_ifs <;> simp), tsum_fintype]
    refine Finset.sum_congr rfl fun r _ => ?_
    by_cases har : a = g (List.ofFn r)
    · simp [har, PMF.uniformOfFintype_apply, Fintype.card_bool, one_div]
    · simp [har]
  calc ∑ a ∈ S, (((BitString.uniformList B).map g) a).toReal * f a
      = ∑ a ∈ S, (∑ r : BitString B, if a = g (List.ofFn r) then (1 / (2 : ℝ) ^ B) else 0) * f a :=
        Finset.sum_congr rfl fun a ha => by rw [hpt a ha]
    _ = ∑ a ∈ S, ∑ r : BitString B,
          (if a = g (List.ofFn r) then (1 / (2 : ℝ) ^ B) * f a else 0) := by
        refine Finset.sum_congr rfl fun a _ => ?_
        rw [Finset.sum_mul]
        refine Finset.sum_congr rfl fun r _ => by split_ifs <;> simp
    _ = ∑ r : BitString B, ∑ a ∈ S,
          (if a = g (List.ofFn r) then (1 / (2 : ℝ) ^ B) * f a else 0) := Finset.sum_comm
    _ = ∑ r : BitString B, (1 / (2 : ℝ) ^ B) * f (g (List.ofFn r)) := by
        refine Finset.sum_congr rfl fun r _ => ?_
        have hmem : g (List.ofFn r) ∈ S := by
          rw [Set.Finite.mem_toFinset]
          refine (PMF.mem_support_map_iff _ _ _).mpr ⟨List.ofFn r, ?_, rfl⟩
          rw [BitString.uniformList, PMF.mem_support_map_iff]
          exact ⟨r, by simp, rfl⟩
        rw [Finset.sum_eq_single (g (List.ofFn r))
          (fun b _ hne => ite_eq_right fun h => absurd h hne) (fun hnot => absurd hmem hnot),
          ite_eq_left rfl]

/-! ### Section 2: Characterization of Infinitely-Often OWFs via Compression (`t:char-owf`) -/

private lemma prefixCondProb_nil_eq_toReal {D : PMF (List Bool)} {m : ℕ}
    (hD_len : ∀ z ∈ D.support, z.length = m) {x : List Bool} (hx : x ∈ D.support) :
    prefixCondProb D (x.drop 0) (x.take 0) = (D x).toReal := by
  have hxlen : x.length = m := hD_len x hx
  rw [List.drop_zero, List.take_zero, prefixCondProb_eq, List.nil_append, prefixProb_nil, div_one]
  rw [prefixProb_eq]
  rw [PMF.map_apply, tsum_eq_single x]
  · simp
  · intro z hz
    by_cases hzm : z ∈ D.support
    · have hzlen : z.length = m := hD_len z hzm
      have htake : z.take x.length = z := List.take_of_length_le (by omega)
      simp [htake, hz]
    · simp [D.apply_eq_zero_iff z |>.mpr hzm]

private lemma charOWF_one_to_two
    (hnoIO : ¬ ∃ F : List Bool → List Bool, IOOneWay F)
    {D : ℕ → PMF (List Bool)} {ℓ : ℕ → ℕ}
    (hℓ : ComputableInPolyTime ℓ encUnary encUnary)
    (hD : PolySamplable D ℓ) :
    ∃ C : ℕ, RandomizedCompressesAE D
      (fun n => listEntropy (ℓ n) (D n) + (C : ℝ) * (Real.logb 2 ((n + 2 : ℕ) : ℝ) + 1))
      (fun n => 1 / (2 : ℝ) ^ n) := by
  classical
  obtain ⟨cℓ, dℓ, hℓ_bound⟩ := hℓ.polyBounded.exists_le
  let pL : Polynomial ℕ := Polynomial.C cℓ * (Polynomial.X + 1) ^ dℓ + Polynomial.C 1
  have hpL_ge : ∀ n, arithL ℓ n ≤ pL.eval n := fun n => by
    have hℓn : ℓ n ≤ cℓ * (n + 1) ^ dℓ := by simpa [encUnary_apply] using hℓ_bound n
    simp only [arithL_eq, pL, Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_pow,
      Polynomial.eval_C, Polynomial.eval_X, Polynomial.eval_one]
    omega
  let q_inner : Polynomial ℕ := Polynomial.C 4 * (pL + 1) ^ 2
  have hq_ge : ∀ n, 4 * (arithL ℓ n + 1) ^ 2 ≤ q_inner.eval n := fun n => by
    have h1 := hpL_ge n
    simp only [q_inner, Polynomial.eval_mul, Polynomial.eval_pow, Polynomial.eval_add,
      Polynomial.eval_C, Polynomial.eval_one]
    exact Nat.mul_le_mul_left 4 (Nat.pow_le_pow_left (by omega) 2)
  have hq_pos : ∀ n, 0 < q_inner.eval n := fun n => by
    have := hq_ge n
    have : 1 ≤ (arithL ℓ n + 1) ^ 2 := Nat.one_le_pow 2 _ (by omega)
    omega
  let s : Polynomial ℕ := Polynomial.C 4 * (pL + 1)
  have hs_ge : ∀ n, 4 * (arithL ℓ n + 1) ≤ s.eval n := fun n => by
    have h1 := hpL_ge n
    simp only [s, Polynomial.eval_mul, Polynomial.eval_add, Polynomial.eval_C, Polynomial.eval_one]
    omega
  have hs_pos : ∀ n, 0 < s.eval n := fun n => by have := hs_ge n; omega
  let pQ' : Polynomial ℕ := Polynomial.C 6 * pL * q_inner + Polynomial.C 2
  let pReq : Polynomial ℕ := Polynomial.C 64 * pL * pQ' ^ 3
  have hpReq_ge : ∀ n, arithQP ℓ (fun m => q_inner.eval m) n ≤ pReq.eval n := fun n => by
    have hLn := hpL_ge n
    have hQ'n : arithQ' ℓ (fun m => q_inner.eval m) n ≤ pQ'.eval n := by
      simp only [arithQ'_eq, pQ', Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_C]
      nlinarith
    simp only [arithQP_eq, pReq, Polynomial.eval_mul, Polynomial.eval_pow, Polynomial.eval_C]
    exact Nat.mul_le_mul (Nat.mul_le_mul_left 64 hLn) (Nat.pow_le_pow_left hQ'n 3)
  have hpReq_pos : ∀ n, 0 < pReq.eval n := fun n => by
    have h1 := hpReq_ge n
    have h2 : 0 < arithQP ℓ (fun m => q_inner.eval m) n := by
      rw [arithQP_eq]; have := arithL_pos ℓ n
      have := arithQ'_ge_two ℓ (fun m => q_inner.eval m) n; positivity
    omega
  obtain ⟨S, hS_sub, hNBP_S, hS_mass⟩ := lemma_ioExtToNBA hnoIO hD hpReq_pos hs_pos
  have hNBP' : NextBitsPredictable D S (arithQP ℓ (fun m => q_inner.eval m)) := by
    rcases hNBP_S with ⟨P, hP_ppt, hP_acc⟩
    refine ⟨P, hP_ppt, fun n x hxS hxD i hi b => ?_⟩
    have hinv : 1 / ((pReq.eval n : ℕ) : ℝ) ≤
        1 / ((arithQP ℓ (fun m => q_inner.eval m) n : ℕ) : ℝ) :=
      one_div_le_one_div_of_le (by
        have : 0 < arithQP ℓ (fun m => q_inner.eval m) n := by
          rw [arithQP_eq]; have := arithL_pos ℓ n
          have := arithQ'_ge_two ℓ (fun m => q_inner.eval m) n; positivity
        exact_mod_cast this) (by exact_mod_cast hpReq_ge n)
    refine (by linarith :
      1 - 1 / ((arithQP ℓ (fun m => q_inner.eval m) n : ℕ) : ℝ) ≤
        1 - 1 / ((pReq.eval n : ℕ) : ℝ)).trans ?_
    refine (hP_acc n x hxS hxD i hi b).trans (ENNReal.toReal_mono (PMF.apply_ne_top _ _) ?_)
    refine PMF.map_true_mono _ fun v _ hv => ?_
    simp only [decide_eq_true_eq] at hv ⊢
    exact hv.trans hinv
  obtain ⟨Enc₀, Dec₀, _, _, _, hEnc₀_ppt, hDec₀_ppt, _, _, _, hEnc₀_cap, harith⟩ :=
    lemma_arithmeticEncoding hℓ hD.support_len (ComputableInPolyTime.unary_eval q_inner) hq_pos
      hNBP'
  let Enc₁ : List Bool × ℕ → ProbComp (List Bool) := fun xn => Enc₀ (xn, 0)
  let Dec₁ : List Bool × ℕ → ProbComp (List Bool) := fun cn => Dec₀ ((cn.2, cn.1), [])
  have hEnc₁_ppt : IsPPTOn (encPair encBits encUnary) encBits Enc₁ :=
    hEnc₀_ppt.preprocess (ComputableInPolyTime.id'.prod (.const 0))
  have hDec₁_ppt : IsPPTOn (encPair encBits encUnary) encBits Dec₁ := by
    let EIn := encPair encBits encUnary
    have hc : ComputableInPolyTime (fun a : List Bool × ℕ => a.1) EIn encBits := by fun_prop
    have hn : ComputableInPolyTime (fun a : List Bool × ℕ => a.2) EIn encUnary := by fun_prop
    exact hDec₀_ppt.preprocess ((hn.prod hc).prod (.const []))
  obtain ⟨Enc', Dec', hEnc', hDec', hwc, -, hgood_len, hcap⟩ :=
    ampCodec_pointwise hEnc₁_ppt hDec₁_ppt hℓ
  obtain ⟨c_ov, d_ov, h_ov_bd⟩ :=
    (ComputableInPolyTime.unary_eval (Polynomial.C 2 * pL * pQ')).polyBounded.exists_le
  let C : ℕ := 2 * (max c_ov 1).size + 2 * d_ov + 2 * (max cℓ 1).size + 2 * dℓ + 24
  refine ⟨C, Enc', Dec', hEnc', hDec', Eventually.of_forall fun n => ?_⟩
  refine ⟨fun x _ => hwc n x, ?_⟩
  have hL_bd : arithL ℓ n ≤ max cℓ 1 * (n + 2) ^ dℓ := by
    have h1 := hpL_ge n
    have hℓn : ℓ n ≤ max cℓ 1 * (n + 1) ^ dℓ :=
      (by simpa [encUnary_apply] using hℓ_bound n : ℓ n ≤ cℓ * (n + 1) ^ dℓ).trans
        (Nat.mul_le_mul_right _ (le_max_left cℓ 1))
    have hpow1 : 1 ≤ max cℓ 1 * (n + 2) ^ dℓ := by
      have : 1 ≤ max cℓ 1 := le_max_right cℓ 1
      have : 1 ≤ (n + 2) ^ dℓ := Nat.one_le_pow _ _ (by omega)
      nlinarith
    have hpow2 : (n + 1) ^ dℓ ≤ (n + 2) ^ dℓ := Nat.pow_le_pow_left (by omega) dℓ
    rw [arithL_eq]
    exact max_le (hℓn.trans (Nat.mul_le_mul_left _ hpow2)) hpow1
  have hQ_bd : 2 * arithL ℓ n * arithQ' ℓ (fun m => q_inner.eval m) n ≤
      max c_ov 1 * (n + 2) ^ d_ov := by
    have h1 : 2 * arithL ℓ n * arithQ' ℓ (fun m => q_inner.eval m) n ≤
        (Polynomial.C 2 * pL * pQ').eval n := by
      have hLn := hpL_ge n
      have hQn : arithQ' ℓ (fun m => q_inner.eval m) n ≤ pQ'.eval n := by
        simp only [arithQ'_eq, pQ', Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_C]
        nlinarith
      simp only [Polynomial.eval_mul, Polynomial.eval_C]
      nlinarith
    have h2 : (Polynomial.C 2 * pL * pQ').eval n ≤ c_ov * (n + 1) ^ d_ov := by
      simpa [encUnary_apply] using h_ov_bd n
    have hpow : (n + 1) ^ d_ov ≤ (n + 2) ^ d_ov := Nat.pow_le_pow_left (by omega) d_ov
    exact h1.trans (h2.trans (Nat.mul_le_mul (le_max_left _ 1) hpow))
  have hsize_pow : ∀ a d : ℕ, (a ^ d).size ≤ d * a.size + 1 := fun a d => by
    induction d with
    | zero => simp [Nat.size_one]
    | succ d ih =>
      rw [pow_succ', Nat.succ_mul]
      exact (Nat.size_mul_le _ _).trans (by omega)
  have hlog_n2 : ((n + 2).size : ℝ) ≤ Real.logb 2 ((n + 2 : ℕ) : ℝ) + 1 := by
    have hn2_ge1 : 1 ≤ (n + 2).size := Nat.size_pos.mpr (by omega)
    have hpow : 2 ^ ((n + 2).size - 1) ≤ n + 2 := Nat.lt_size.mp (by omega)
    have hlog : (((n + 2).size - 1 : ℕ) : ℝ) ≤ Real.logb 2 ((n + 2 : ℕ) : ℝ) := by
      have hpow_eq :
          (((n + 2).size - 1 : ℕ) : ℝ) = Real.logb 2 ((2 : ℝ) ^ ((n + 2).size - 1)) := by
        rw [Real.logb_pow, Real.logb_self_eq_one (by norm_num), mul_one]
      rw [hpow_eq]
      exact Real.logb_le_logb_of_le (by norm_num) (by positivity) (by exact_mod_cast hpow)
    have hn2_cast : (((n + 2).size - 1 : ℕ) : ℝ) = ((n + 2).size : ℝ) - 1 := by
      rw [Nat.cast_sub hn2_ge1, Nat.cast_one]
    linarith
  have hover_le :
      (2 * ((2 * arithL ℓ n * arithQ' ℓ (fun m => q_inner.eval m) n).size : ℝ) +
        2 * ((arithL ℓ n).size : ℝ) + 8) + 3 ≤
      (C : ℝ) * (Real.logb 2 ((n + 2 : ℕ) : ℝ) + 1) := by
    have hszL : (arithL ℓ n).size ≤ (max cℓ 1).size + dℓ * (n + 2).size + 1 :=
      (Nat.size_le_size hL_bd).trans ((Nat.size_mul_le _ _).trans (by
        have := hsize_pow (n + 2) dℓ; omega))
    have hszQ : (2 * arithL ℓ n * arithQ' ℓ (fun m => q_inner.eval m) n).size ≤
        (max c_ov 1).size + d_ov * (n + 2).size + 1 :=
      (Nat.size_le_size hQ_bd).trans ((Nat.size_mul_le _ _).trans (by
        have := hsize_pow (n + 2) d_ov; omega))
    have hszL_r : ((arithL ℓ n).size : ℝ) ≤
        ((max cℓ 1).size : ℝ) + (dℓ : ℝ) * ((n + 2).size : ℝ) + 1 := by exact_mod_cast hszL
    have hszQ_r : ((2 * arithL ℓ n * arithQ' ℓ (fun m => q_inner.eval m) n).size : ℝ) ≤
        ((max c_ov 1).size : ℝ) + (d_ov : ℝ) * ((n + 2).size : ℝ) + 1 := by exact_mod_cast hszQ
    have hlog_ge1 : (1 : ℝ) ≤ Real.logb 2 ((n + 2 : ℕ) : ℝ) + 1 := by
      have : (0 : ℝ) ≤ Real.logb 2 ((n + 2 : ℕ) : ℝ) :=
        Real.logb_nonneg (by norm_num) (by exact_mod_cast (by omega : 1 ≤ n + 2))
      linarith
    have hC_eq : (C : ℝ) =
        2 * ((max c_ov 1).size : ℝ) + 2 * (d_ov : ℝ) + 2 * ((max cℓ 1).size : ℝ) +
          2 * (dℓ : ℝ) + 24 := by
      dsimp only [C]; push_cast; ring
    rw [hC_eq]
    nlinarith [hszL_r, hszQ_r, hlog_n2, hlog_ge1]
  let good : List Bool → Prop := fun x =>
    x ∈ S n ∧ x ∈ (D n).support ∧
      ¬ HasLightNextBit (D n) (1 / ((q_inner.eval n : ℕ) : ℝ)) x
  have hlight_prob :
      (((D n).map fun x =>
        decide (HasLightNextBit (D n) (1 / ((q_inner.eval n : ℕ) : ℝ)) x)) true).toReal ≤
        1 / (4 * ((arithL ℓ n + 1 : ℕ) : ℝ)) := by
    have hhalf : 1 / ((q_inner.eval n : ℕ) : ℝ) < 1 / 2 := by
      have h4 : (4 : ℝ) ≤ ((q_inner.eval n : ℕ) : ℝ) := by
        have := hq_ge n
        have : 1 ≤ (arithL ℓ n + 1) ^ 2 := Nat.one_le_pow 2 _ (by omega)
        exact_mod_cast (by nlinarith : 4 ≤ q_inner.eval n)
      exact (one_div_le_one_div_of_le (by norm_num) h4).trans_lt (by norm_num)
    have hbd := prob_hasLightNextBit_le (D n) (ℓ n) (hD.support_len n) (by positivity) hhalf
    rw [pmf_map_decide_true_eq_tsum]
    have houter : (∑' x : List Bool,
      if decide (HasLightNextBit (D n) (1 / ((q_inner.eval n : ℕ) : ℝ)) x)
        then ((D n) x).toReal else 0) =
        ((D n).toOuterMeasure
          {x | HasLightNextBit (D n) (1 / ((q_inner.eval n : ℕ) : ℝ)) x}).toReal := by
      rw [PMF.toOuterMeasure_apply, ENNReal.tsum_toReal_eq (fun x => by
        simp only [Set.indicator_apply]
        split_ifs <;> first | exact PMF.apply_ne_top _ _ | exact ENNReal.zero_ne_top)]
      refine tsum_congr fun x => ?_
      simp only [one_div]
      by_cases hx : HasLightNextBit (D n) (((q_inner.eval n : ℕ) : ℝ))⁻¹ x
      · rw [decide_eq_true hx, ite_eq_left rfl, Set.indicator_of_mem hx]
      · rw [decide_eq_false hx, ite_eq_right Bool.false_ne_true, Set.indicator_of_notMem hx,
          ENNReal.toReal_zero]
    rw [houter]
    refine hbd.trans ?_
    have hℓL : ℓ n ≤ arithL ℓ n := le_arithL ℓ n
    have hq_bd' : 4 * (ℓ n + 1) * (arithL ℓ n + 1) ≤ q_inner.eval n := by
      have := hq_ge n
      have : (ℓ n + 1) * (arithL ℓ n + 1) ≤ (arithL ℓ n + 1) ^ 2 := by
        rw [sq]; exact Nat.mul_le_mul_right _ (by omega)
      nlinarith
    have hpos_q : (0 : ℝ) < ((q_inner.eval n : ℕ) : ℝ) := by exact_mod_cast hq_pos n
    rw [mul_one_div, div_le_div_iff₀ hpos_q (by positivity)]
    have hnat_ineq : ℓ n * (4 * (arithL ℓ n + 1)) ≤ q_inner.eval n := by nlinarith
    exact_mod_cast (by simpa [mul_comm, mul_assoc] using hnat_ineq :
      ℓ n * (4 * (arithL ℓ n + 1)) ≤ 1 * q_inner.eval n)
  have hnotS_prob :
      (((D n).map fun x => decide (x ∉ S n)) true).toReal ≤
        1 / (4 * ((arithL ℓ n + 1 : ℕ) : ℝ)) := by
    have h1 := hS_mass n
    have hnot :
        (((D n).map fun x => decide (x ∉ S n)) true).toReal =
        1 - ((D n).toOuterMeasure (S n)).toReal := by
      have houter : ((D n).toOuterMeasure (S n)).toReal =
          (((D n).map fun x => decide (x ∈ S n)) true).toReal := by
        rw [PMF.toOuterMeasure_apply, pmf_map_decide_true_eq_tsum,
          ENNReal.tsum_toReal_eq (fun _ => by
            simp only [Set.indicator_apply]
            split_ifs <;> first | exact PMF.apply_ne_top _ _ | exact ENNReal.zero_ne_top)]
        refine tsum_congr fun x => ?_
        by_cases hx : x ∈ S n <;> simp [Set.indicator_of_mem, Set.indicator_of_notMem, hx]
      rw [houter]
      have hc := Probability.PMF.map_not_true (D n) (fun x => decide (x ∈ S n))
      have heq : ((D n).map fun x => decide (x ∉ S n)) =
          ((D n).map fun x => !decide (x ∈ S n)) :=
        congrArg (D n).map (funext fun _ => decide_not)
      rw [heq, hc, ENNReal.toReal_sub_of_le (PMF.coe_le_one _ _) ENNReal.one_ne_top,
        ENNReal.toReal_one]
    have hs_inv : 1 / ((s.eval n : ℕ) : ℝ) ≤ 1 / (4 * ((arithL ℓ n + 1 : ℕ) : ℝ)) :=
      one_div_le_one_div_of_le (by positivity) (by exact_mod_cast hs_ge n)
    linarith
  have hgood_bound : ∀ x, good x →
      (∑' cw, (ProbComp.eval (Enc' (x, n)) cw).toReal * (cw.length : ℝ)) ≤
      -Real.logb 2 ((D n x).toReal) +
        (2 * ((2 * arithL ℓ n * arithQ' ℓ (fun m => q_inner.eval m) n).size : ℝ) +
          2 * ((arithL ℓ n).size : ℝ) + 8) + 2 := by
    rintro x ⟨hxS, hxD, hnoLight⟩
    have hxlen : x.length = ℓ n := hD.support_len n x hxD
    obtain ⟨-, hprob, -, -, -⟩ := harith n x hxS hxD 0 (Nat.zero_le _)
    have hlight0 : lightCountRange (D n) (1 / ((q_inner.eval n : ℕ) : ℝ)) x 0 (ℓ n) = 0 :=
      lightCountRange_eq_zero_of_not_hasLightNextBit hnoLight (ℓ n)
    rw [hlight0, prefixCondProb_nil_eq_toReal (hD.support_len n) hxD] at hprob
    simp only [Nat.cast_zero, zero_mul, add_zero] at hprob
    set B : ℝ :=
      -Real.logb 2 ((D n x).toReal) +
      (2 * ((2 * arithL ℓ n * arithQ' ℓ (fun m => q_inner.eval m) n).size : ℝ) +
        2 * ((arithL ℓ n).size : ℝ) + 8)
    have hB0 : 0 ≤ B := by
      have hlog0 : 0 ≤ -Real.logb 2 ((D n x).toReal) :=
        neg_nonneg.mpr (Real.logb_nonpos (by norm_num) ENNReal.toReal_nonneg
          (PMF.toReal_apply_le_one _ _))
      have : (0 : ℝ) ≤ 2 * ((2 * arithL ℓ n * arithQ' ℓ (fun m => q_inner.eval m) n).size : ℝ) +
          2 * ((arithL ℓ n).size : ℝ) + 8 := by positivity
      linarith
    have hM0 : ∀ e ∈ (ProbComp.eval (Enc₁ (x, n))).support,
        (e.length : ℝ) ≤ ((ℓ n + 1 : ℕ) : ℝ) :=
      fun e he => by exact_mod_cast hEnc₀_cap n x 0 e hxlen he
    have hgood := hgood_len n x B ((ℓ n + 1 : ℕ) : ℝ)
      (1 / ((arithL ℓ n * q_inner.eval n : ℕ) : ℝ)) hB0 (by positivity) (by positivity) hM0 hprob
    have hmax_eq : max (((ℓ n + 1 : ℕ) : ℝ) + 1) ((x.length + 1 : ℕ) : ℝ) =
        ((ℓ n + 2 : ℕ) : ℝ) := by
      rw [hxlen]; push_cast; rw [max_eq_left (by linarith)]; ring
    rw [hmax_eq] at hgood
    have hinv_Lq : 1 / ((arithL ℓ n * q_inner.eval n : ℕ) : ℝ) ≤
        1 / (4 * ((ℓ n + 1 : ℕ) : ℝ)) := by
      apply one_div_le_one_div_of_le (by positivity)
      have h1 : 4 * (ℓ n + 1) ≤ 4 * (arithL ℓ n + 1) ^ 2 := by
        have hℓL : ℓ n + 1 ≤ arithL ℓ n + 1 := Nat.succ_le_succ (le_arithL ℓ n)
        have hsq : arithL ℓ n + 1 ≤ (arithL ℓ n + 1) ^ 2 := by nlinarith
        omega
      have h2 : arithL ℓ n * q_inner.eval n ≥ q_inner.eval n :=
        Nat.le_mul_of_pos_left _ (arithL_pos ℓ n)
      exact_mod_cast (h1.trans ((hq_ge n).trans h2))
    have herr_mul : (1 / (4 * ((ℓ n + 1 : ℕ) : ℝ)) +
        1 / ((arithL ℓ n * q_inner.eval n : ℕ) : ℝ)) * ((ℓ n + 2 : ℕ) : ℝ) ≤ 1 := by
      have hsum_inv : 1 / (4 * ((ℓ n + 1 : ℕ) : ℝ)) +
          1 / ((arithL ℓ n * q_inner.eval n : ℕ) : ℝ) ≤
          1 / (2 * ((ℓ n + 1 : ℕ) : ℝ)) := by
        have heq : 1 / (4 * ((ℓ n + 1 : ℕ) : ℝ)) + 1 / (4 * ((ℓ n + 1 : ℕ) : ℝ)) =
            1 / (2 * ((ℓ n + 1 : ℕ) : ℝ)) := by
          have : ((ℓ n + 1 : ℕ) : ℝ) ≠ 0 := by positivity
          field_simp; ring
        linarith
      have hℓ2_le : ((ℓ n + 2 : ℕ) : ℝ) ≤ 2 * ((ℓ n + 1 : ℕ) : ℝ) := by
        exact_mod_cast (by omega : ℓ n + 2 ≤ 2 * (ℓ n + 1))
      have hmul := mul_le_mul hsum_inv hℓ2_le (by positivity) (by positivity)
      have hne : ((ℓ n + 1 : ℕ) : ℝ) ≠ 0 := by positivity
      refine hmul.trans_eq ?_
      field_simp
    linarith
  have hbad_bound : ∀ x ∈ (D n).support,
      (∑' cw, (ProbComp.eval (Enc' (x, n)) cw).toReal * (cw.length : ℝ)) ≤
        ((ℓ n + 2 : ℕ) : ℝ) := by
    intro x hxD
    have hxlen : x.length = ℓ n := hD.support_len n x hxD
    have hcw_le : ∀ cw ∈ (ProbComp.eval (Enc' (x, n))).support,
        (cw.length : ℝ) ≤ ((ℓ n + 2 : ℕ) : ℝ) := fun cw hcw => by
      exact_mod_cast hcap n x cw (ℓ n + 1) (by omega)
        (fun e he => hEnc₀_cap n x 0 e hxlen he) hcw
    have hpt :
        ∑' cw, (ProbComp.eval (Enc' (x, n)) cw).toReal * (cw.length : ℝ) ≤
        ∑' cw, (ProbComp.eval (Enc' (x, n)) cw).toReal * ((ℓ n + 2 : ℕ) : ℝ) :=
      Summable.tsum_le_tsum (fun cw => by
        by_cases hcw : cw ∈ (ProbComp.eval (Enc' (x, n))).support
        · exact mul_le_mul_of_nonneg_left (hcw_le cw hcw) ENNReal.toReal_nonneg
        · simp [(ProbComp.eval (Enc' (x, n))).apply_eq_zero_iff cw |>.mpr hcw])
        (isPPTOn_summable_expect hEnc' (x, n) _) (isPPTOn_summable_expect hEnc' (x, n) _)
    refine hpt.trans_eq ?_
    rw [tsum_mul_right, ← ENNReal.tsum_toReal_eq (fun _ => PMF.apply_ne_top _ _),
      PMF.tsum_coe, ENNReal.toReal_one, one_mul]
  rw [tsum_list_of_len_eq (m := ℓ n) (f := fun x => ((D n) x).toReal *
    (∑' cw, (ProbComp.eval (Enc' (x, n)) cw).toReal * (cw.length : ℝ))) (fun x hxlen => by
    have hnot : x ∉ (D n).support := fun hx => hxlen (hD.support_len n x hx)
    rw [(D n).apply_eq_zero_iff x |>.mpr hnot, ENNReal.toReal_zero, zero_mul])]
  have hsum_split :
      ∑ u : BitString (ℓ n), ((D n) (List.ofFn u)).toReal *
        (∑' cw, (ProbComp.eval (Enc' (List.ofFn u, n)) cw).toReal * (cw.length : ℝ)) ≤
      ∑ u : BitString (ℓ n),
        (((D n) (List.ofFn u)).toReal * (-Real.logb 2 ((D n (List.ofFn u)).toReal)) +
          ((D n) (List.ofFn u)).toReal *
            ((2 * ((2 * arithL ℓ n * arithQ' ℓ (fun m => q_inner.eval m) n).size : ℝ) +
              2 * ((arithL ℓ n).size : ℝ) + 8) + 2) +
          (if List.ofFn u ∉ S n then ((D n) (List.ofFn u)).toReal * ((ℓ n + 2 : ℕ) : ℝ) else 0) +
          (if HasLightNextBit (D n) (1 / ((q_inner.eval n : ℕ) : ℝ)) (List.ofFn u) then
            ((D n) (List.ofFn u)).toReal * ((ℓ n + 2 : ℕ) : ℝ) else 0)) := by
    refine Finset.sum_le_sum fun u _ => ?_
    by_cases huD : List.ofFn u ∈ (D n).support
    · have hlog_nn : 0 ≤ -Real.logb 2 ((D n (List.ofFn u)).toReal) :=
        neg_nonneg.mpr (Real.logb_nonpos (by norm_num) ENNReal.toReal_nonneg
          (PMF.toReal_apply_le_one _ _))
      have hov_nn : 0 ≤ (2 * ((2 * arithL ℓ n * arithQ' ℓ (fun m => q_inner.eval m) n).size : ℝ) +
          2 * ((arithL ℓ n).size : ℝ) + 8) + 2 := by positivity
      by_cases hgu : good (List.ofFn u)
      · have h1 := mul_le_mul_of_nonneg_left (hgood_bound _ hgu)
          (ENNReal.toReal_nonneg : 0 ≤ ((D n) (List.ofFn u)).toReal)
        have hif1 : (0 : ℝ) ≤ if List.ofFn u ∉ S n then
            ((D n) (List.ofFn u)).toReal * ((ℓ n + 2 : ℕ) : ℝ) else 0 := by
          split_ifs <;> positivity
        have hif2 : (0 : ℝ) ≤ if HasLightNextBit (D n) (1 / ((q_inner.eval n : ℕ) : ℝ))
            (List.ofFn u) then ((D n) (List.ofFn u)).toReal * ((ℓ n + 2 : ℕ) : ℝ) else 0 := by
          split_ifs <;> positivity
        linarith [show ((D n) (List.ofFn u)).toReal * (-Real.logb 2 ((D n (List.ofFn u)).toReal) +
            (2 * ((2 * arithL ℓ n * arithQ' ℓ (fun m => q_inner.eval m) n).size : ℝ) +
              2 * ((arithL ℓ n).size : ℝ) + 8) + 2) =
            ((D n) (List.ofFn u)).toReal * (-Real.logb 2 ((D n (List.ofFn u)).toReal)) +
            ((D n) (List.ofFn u)).toReal *
              ((2 * ((2 * arithL ℓ n * arithQ' ℓ (fun m => q_inner.eval m) n).size : ℝ) +
                2 * ((arithL ℓ n).size : ℝ) + 8) + 2) by ring]
      · have h1 := mul_le_mul_of_nonneg_left (hbad_bound _ huD)
          (ENNReal.toReal_nonneg : 0 ≤ ((D n) (List.ofFn u)).toReal)
        have hor : List.ofFn u ∉ S n ∨
            HasLightNextBit (D n) (1 / ((q_inner.eval n : ℕ) : ℝ)) (List.ofFn u) := by
          by_contra hnor; push Not at hnor
          exact hgu ⟨hnor.1, huD, hnor.2⟩
        have hposA : 0 ≤ ((D n) (List.ofFn u)).toReal *
            (-Real.logb 2 ((D n (List.ofFn u)).toReal)) :=
          mul_nonneg ENNReal.toReal_nonneg hlog_nn
        have hposB : 0 ≤ ((D n) (List.ofFn u)).toReal *
            ((2 * ((2 * arithL ℓ n * arithQ' ℓ (fun m => q_inner.eval m) n).size : ℝ) +
              2 * ((arithL ℓ n).size : ℝ) + 8) + 2) :=
          mul_nonneg ENNReal.toReal_nonneg hov_nn
        rcases hor with hnotS | hlight
        · rw [ite_eq_left hnotS]
          have hif2 : (0 : ℝ) ≤ if HasLightNextBit (D n) (1 / ((q_inner.eval n : ℕ) : ℝ))
              (List.ofFn u) then ((D n) (List.ofFn u)).toReal * ((ℓ n + 2 : ℕ) : ℝ) else 0 := by
            split_ifs <;> positivity
          linarith
        · rw [ite_eq_left hlight]
          have hif1 : (0 : ℝ) ≤ if List.ofFn u ∉ S n then
              ((D n) (List.ofFn u)).toReal * ((ℓ n + 2 : ℕ) : ℝ) else 0 := by
            split_ifs <;> positivity
          linarith
    · simp [(D n).apply_eq_zero_iff (List.ofFn u) |>.mpr huD]
  refine hsum_split.trans ?_
  simp only [Finset.sum_add_distrib]
  have hsum1 : ∑ u : BitString (ℓ n), ((D n) (List.ofFn u)).toReal = 1 := by
    have := tsum_list_of_len_eq (m := ℓ n) (fun x => ((D n) x).toReal) (fun x hxlen => by
      have hnot : x ∉ (D n).support := fun hx => hxlen (hD.support_len n x hx)
      rw [(D n).apply_eq_zero_iff x |>.mpr hnot, ENNReal.toReal_zero])
    rw [← this, ← ENNReal.tsum_toReal_eq (fun _ => PMF.apply_ne_top _ _), PMF.tsum_coe,
      ENNReal.toReal_one]
  have hterm_ent :
      ∑ u : BitString (ℓ n),
        ((D n) (List.ofFn u)).toReal * (-Real.logb 2 ((D n (List.ofFn u)).toReal)) =
      listEntropy (ℓ n) (D n) := (listEntropy_eq_sum_logb (hD.support_len n)).symm
  have hterm_ov :
      ∑ u : BitString (ℓ n), ((D n) (List.ofFn u)).toReal *
        ((2 * ((2 * arithL ℓ n * arithQ' ℓ (fun m => q_inner.eval m) n).size : ℝ) +
          2 * ((arithL ℓ n).size : ℝ) + 8) + 2) =
      (2 * ((2 * arithL ℓ n * arithQ' ℓ (fun m => q_inner.eval m) n).size : ℝ) +
        2 * ((arithL ℓ n).size : ℝ) + 8) + 2 := by
    rw [← Finset.sum_mul, hsum1, one_mul]
  have hterm_notS :
      ∑ u : BitString (ℓ n), (if List.ofFn u ∉ S n then
        ((D n) (List.ofFn u)).toReal * ((ℓ n + 2 : ℕ) : ℝ) else 0) ≤
      (1 / (4 * ((arithL ℓ n + 1 : ℕ) : ℝ))) * ((ℓ n + 2 : ℕ) : ℝ) := by
    have heq :
        (∑ u : BitString (ℓ n), (if List.ofFn u ∉ S n then
          ((D n) (List.ofFn u)).toReal * ((ℓ n + 2 : ℕ) : ℝ) else 0)) =
        (((D n).map fun x => decide (x ∉ S n)) true).toReal * ((ℓ n + 2 : ℕ) : ℝ) := by
      rw [pmf_map_decide_true_eq_tsum,
        tsum_list_of_len_eq (m := ℓ n)
          (fun x => if decide (x ∉ S n) then ((D n) x).toReal else 0)
          (fun x hxlen => by
            have hnot : x ∉ (D n).support := fun hx => hxlen (hD.support_len n x hx)
            rw [(D n).apply_eq_zero_iff x |>.mpr hnot, ENNReal.toReal_zero, ite_self]),
        Finset.sum_mul]
      refine Finset.sum_congr rfl fun u _ => ?_
      simp only [decide_eq_true_eq, ite_mul, zero_mul]
    rw [heq]
    exact mul_le_mul_of_nonneg_right hnotS_prob (by positivity)
  have hterm_light :
      ∑ u : BitString (ℓ n), (if HasLightNextBit (D n) (1 / ((q_inner.eval n : ℕ) : ℝ))
          (List.ofFn u) then
        ((D n) (List.ofFn u)).toReal * ((ℓ n + 2 : ℕ) : ℝ) else 0) ≤
      (1 / (4 * ((arithL ℓ n + 1 : ℕ) : ℝ))) * ((ℓ n + 2 : ℕ) : ℝ) := by
    have heq :
        (∑ u : BitString (ℓ n), (if HasLightNextBit (D n) (1 / ((q_inner.eval n : ℕ) : ℝ))
            (List.ofFn u) then
          ((D n) (List.ofFn u)).toReal * ((ℓ n + 2 : ℕ) : ℝ) else 0)) =
        (((D n).map fun x =>
          decide (HasLightNextBit (D n) (1 / ((q_inner.eval n : ℕ) : ℝ)) x)) true).toReal *
          ((ℓ n + 2 : ℕ) : ℝ) := by
      rw [pmf_map_decide_true_eq_tsum,
        tsum_list_of_len_eq (m := ℓ n)
          (fun x => if decide (HasLightNextBit (D n) (1 / ((q_inner.eval n : ℕ) : ℝ)) x) then
            ((D n) x).toReal else 0)
          (fun x hxlen => by
            have hnot : x ∉ (D n).support := fun hx => hxlen (hD.support_len n x hx)
            rw [(D n).apply_eq_zero_iff x |>.mpr hnot, ENNReal.toReal_zero, ite_self]),
        Finset.sum_mul]
      refine Finset.sum_congr rfl fun u _ => ?_
      simp only [decide_eq_true_eq, ite_mul, zero_mul]
    rw [heq]
    exact mul_le_mul_of_nonneg_right hlight_prob (by positivity)
  have hbad_sum :
      (1 / (4 * ((arithL ℓ n + 1 : ℕ) : ℝ))) * ((ℓ n + 2 : ℕ) : ℝ) +
        (1 / (4 * ((arithL ℓ n + 1 : ℕ) : ℝ))) * ((ℓ n + 2 : ℕ) : ℝ) ≤ 1 := by
    have hℓ_le : ((ℓ n + 2 : ℕ) : ℝ) ≤ 2 * ((arithL ℓ n + 1 : ℕ) : ℝ) := by
      have := le_arithL ℓ n
      exact_mod_cast (by omega : ℓ n + 2 ≤ 2 * (arithL ℓ n + 1))
    have hne : ((arithL ℓ n + 1 : ℕ) : ℝ) ≠ 0 := by positivity
    calc (1 / (4 * ((arithL ℓ n + 1 : ℕ) : ℝ))) * ((ℓ n + 2 : ℕ) : ℝ) +
          (1 / (4 * ((arithL ℓ n + 1 : ℕ) : ℝ))) * ((ℓ n + 2 : ℕ) : ℝ)
        = (1 / (2 * ((arithL ℓ n + 1 : ℕ) : ℝ))) * ((ℓ n + 2 : ℕ) : ℝ) := by
          field_simp; ring
      _ ≤ (1 / (2 * ((arithL ℓ n + 1 : ℕ) : ℝ))) * (2 * ((arithL ℓ n + 1 : ℕ) : ℝ)) :=
          mul_le_mul_of_nonneg_left hℓ_le (by positivity)
      _ = 1 := by field_simp
  linarith

private lemma charOWF_two_to_three
    (h2 : ∀ {D : ℕ → PMF (List Bool)} {ℓ : ℕ → ℕ},
      ComputableInPolyTime ℓ encUnary encUnary → PolySamplable D ℓ →
      ∃ C : ℕ, RandomizedCompressesAE D
        (fun n => listEntropy (ℓ n) (D n) + (C : ℝ) * (Real.logb 2 ((n + 2 : ℕ) : ℝ) + 1))
        (fun n => 1 / (2 : ℝ) ^ n)) :
    ∀ ε : ℝ, 0 < ε → ε < 1 → ∀ {D : ℕ → PMF (List Bool)},
      PolySamplable D id →
      (∀ n, listEntropy n (D n) ≤ (n : ℝ) ^ ε) →
      RandomizedCompressesAE D (fun n => (n : ℝ) - 3) (fun n => 1 / (2 : ℝ) ^ n) := by
  intro ε hε0 hε1 D hD hEnt
  obtain ⟨C, Enc, Dec, hEnc, hDec, hev⟩ := h2 .id' hD
  refine ⟨Enc, Dec, hEnc, hDec, ?_⟩
  have h2_log : Real.log =o[atTop] (fun x : ℝ => x) :=
    Real.isLittleO_log_id_atTop
  have hev_eps : ∀ᶠ n : ℕ in atTop, (n : ℝ) ^ ε ≤ (1 / 4 : ℝ) * (n : ℝ) := by
    have hlim : Tendsto (fun x : ℝ => (x ^ (1 - ε))⁻¹) atTop (nhds 0) :=
      (tendsto_rpow_atTop (by linarith : 0 < 1 - ε)).inv_tendsto_atTop
    filter_upwards [tendsto_natCast_atTop_atTop.eventually
        (hlim.eventually (eventually_le_nhds (by norm_num : (0 : ℝ) < 1 / 4))),
      eventually_ge_atTop 1] with n hn hn1
    have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast hn1
    have hpow : (n : ℝ) ^ ε = (n : ℝ) * ((n : ℝ) ^ (1 - ε))⁻¹ := by
      conv_lhs =>
        rw [show ε = 1 - (1 - ε) by ring, Real.rpow_sub hn_pos, Real.rpow_one, div_eq_mul_inv]
    rw [hpow, mul_comm]
    exact mul_le_mul_of_nonneg_right hn hn_pos.le
  have hev_log : ∀ᶠ n : ℕ in atTop,
      (C : ℝ) * (Real.logb 2 ((n + 2 : ℕ) : ℝ) + 1) ≤ (1 / 4 : ℝ) * (n : ℝ) := by
    have hc_pos : (0 : ℝ) < ((C + 1 : ℕ) : ℝ) * (1 / Real.log 2) := by
      have := Real.log_pos (by norm_num : (1 : ℝ) < 2)
      positivity
    have hbound := h2_log.bound (div_pos (by norm_num : (0 : ℝ) < 1 / 16) hc_pos)
    filter_upwards [(tendsto_natCast_atTop_atTop.comp
        (Filter.tendsto_add_atTop_nat 2)).eventually hbound,
      eventually_ge_atTop (max 8 (8 * C + 8))] with n hn hn_ge
    have hn2_ge1 : (1 : ℝ) ≤ ((n + 2 : ℕ) : ℝ) := by exact_mod_cast (by omega : 1 ≤ n + 2)
    have hlog_nn : 0 ≤ Real.log ((n + 2 : ℕ) : ℝ) := Real.log_nonneg hn2_ge1
    have hnorm : Real.log ((n + 2 : ℕ) : ℝ) ≤
        ((1 / 16 : ℝ) / (((C + 1 : ℕ) : ℝ) * (1 / Real.log 2))) * ((n + 2 : ℕ) : ℝ) := by
      simpa only [Function.comp_apply, Real.norm_eq_abs, abs_of_nonneg hlog_nn,
        abs_of_nonneg (by positivity : (0 : ℝ) ≤ ((n + 2 : ℕ) : ℝ))] using hn
    have hlogb : (C : ℝ) * Real.logb 2 ((n + 2 : ℕ) : ℝ) ≤ (1 / 16 : ℝ) * ((n + 2 : ℕ) : ℝ) := by
      rw [Real.logb]
      have hlog2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
      have hC_le : (C : ℝ) ≤ ((C + 1 : ℕ) : ℝ) := by exact_mod_cast Nat.le_succ C
      calc (C : ℝ) * (Real.log ((n + 2 : ℕ) : ℝ) / Real.log 2)
          = (C : ℝ) * (1 / Real.log 2) * Real.log ((n + 2 : ℕ) : ℝ) := by ring
        _ ≤ (((C + 1 : ℕ) : ℝ) * (1 / Real.log 2)) *
              (((1 / 16 : ℝ) / (((C + 1 : ℕ) : ℝ) * (1 / Real.log 2))) * ((n + 2 : ℕ) : ℝ)) :=
            mul_le_mul (mul_le_mul_of_nonneg_right hC_le (by positivity))
              hnorm hlog_nn (by positivity)
        _ = (1 / 16 : ℝ) * ((n + 2 : ℕ) : ℝ) := by field_simp [hc_pos.ne']
    have hn_r : ((n + 2 : ℕ) : ℝ) ≤ 2 * (n : ℝ) := by
      exact_mod_cast (by have := le_trans (le_max_left _ _) hn_ge; omega : n + 2 ≤ 2 * n)
    have hC_r : (C : ℝ) ≤ (1 / 8 : ℝ) * (n : ℝ) := by
      have : 8 * C ≤ n := (by omega : 8 * C ≤ 8 * C + 8).trans ((le_max_right _ _).trans hn_ge)
      have : (8 : ℝ) * (C : ℝ) ≤ (n : ℝ) := by exact_mod_cast this
      linarith
    rw [mul_add, mul_one]
    nlinarith
  filter_upwards [hev, hev_eps, hev_log, eventually_ge_atTop 12] with n hn heps hlog hn12
  refine ⟨hn.1, hn.2.trans ?_⟩
  have hn_r : (12 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn12
  linarith [hEnt n]

private lemma charOWF_three_to_one
    (h3 : ∀ ε : ℝ, 0 < ε → ε < 1 → ∀ {D : ℕ → PMF (List Bool)},
      PolySamplable D id →
      (∀ n, listEntropy n (D n) ≤ (n : ℝ) ^ ε) →
      RandomizedCompressesAE D (fun n => (n : ℝ) - 3) (fun n => 1 / (2 : ℝ) ^ n)) :
    ¬ ∃ F : List Bool → List Bool, IOOneWay F := by
  rintro ⟨f, hf⟩
  let count : ℕ → ℕ := fun m => 4 * m ^ 2 + 3 * m + 1
  have hcount : ComputableInPolyTime count encUnary encUnary := by dsimp [count]; fun_prop
  have hcount_pos : ∀ m, 0 < count m := fun m => by dsimp [count]; positivity
  obtain ⟨G, I, hI_inf, hG_poly, hG_len, hG_sec⟩ :=
    IOOneWay.exists_ioprg_stretch hf count hcount hcount_pos
  let seedLen (n : ℕ) : ℕ := (Nat.sqrt n - 1) / 2
  have hseedLen : ComputableInPolyTime seedLen encUnary encUnary := by
    unfold seedLen
    have hs := ComputableInPolyTime.unary_sqrt
    exact (ComputableInPolyTime.unary_div_const 2).comp
      (ComputableInPolyTime.unary_sub.comp (hs.prod (.const 1)))
  let mapG (n : ℕ) (s : List Bool) : List Bool :=
    let y := G s
    if y.length = n then y else List.replicate n false
  let sampleD (n : ℕ) : ProbComp (List Bool) :=
    mapG n <$> BitString.sampleList (seedLen n)
  let D (n : ℕ) : PMF (List Bool) := ProbComp.eval (sampleD n)
  have hD_len : ∀ n x, x ∈ (D n).support → x.length = n := by
    intro n x hx
    simp only [D, sampleD, ProbComp.eval_map, BitString.eval_sampleList,
      PMF.mem_support_map_iff] at hx
    rcases hx with ⟨s, _, rfl⟩
    dsimp only [mapG]
    split_ifs with h <;> [exact h; simp]
  have hD_ppt : IsPPTOn encUnary encBits sampleD := by
    refine IsPPTOn.map_with (ComputableInPolyTime.sampleList hseedLen) ?_
    let EIn := encPair encUnary encBits
    have hn : ComputableInPolyTime (fun p : ℕ × List Bool => p.1) EIn encUnary := by fun_prop
    have hs : ComputableInPolyTime (fun p : ℕ × List Bool => p.2) EIn encBits := by fun_prop
    have hy : ComputableInPolyTime (fun p : ℕ × List Bool => G p.2) EIn encBits := hG_poly.comp hs
    have hylen : ComputableInPolyTime (fun p : ℕ × List Bool => (G p.2).length) EIn encUnary :=
      ComputableInPolyTime.length_bits.comp hy
    have hcond : ComputableInPolyTime (fun p : ℕ × List Bool => decide ((G p.2).length = p.1))
        EIn encBool := ComputableInPolyTime.unary_eq' hylen hn
    have hrep : ComputableInPolyTime (fun p : ℕ × List Bool => List.replicate p.1 false)
        EIn encBits := (ComputableInPolyTime.bitsReplicate false).comp hn
    exact hcond.ite_decide hy hrep
  have hD : PolySamplable D id := ⟨.id', hD_len, ⟨sampleD, hD_ppt, fun _ => rfl⟩⟩
  have hEnt : ∀ n, listEntropy n (D n) ≤ (n : ℝ) ^ (1 / 2 : ℝ) := by
    intro n
    have hD_map : (D n).map (BitString.ofList n) =
        (PMF.uniformOfFintype (BitString (seedLen n))).map
          (fun u => BitString.ofList n (mapG n (List.ofFn u))) := by
      dsimp only [D, sampleD]
      rw [ProbComp.eval_map, BitString.eval_sampleList, BitString.uniformList, PMF.map_comp,
        PMF.map_comp]
      rfl
    have hle_seed : listEntropy n (D n) ≤ (seedLen n : ℝ) := by
      rw [listEntropy_eq]
      rw [hD_map]
      refine (PMF.entropy_map_le _ _).trans_eq ?_
      rw [PMF.entropy_uniform, Fintype.card_fun, Fintype.card_bool, Fintype.card_fin]
      push_cast
      rw [Real.logb_pow, Real.logb_self_eq_one (by norm_num), mul_one]
    refine hle_seed.trans ?_
    have hsq : (seedLen n) ^ 2 ≤ n := by
      have h1 : seedLen n ≤ Nat.sqrt n := by dsimp only [seedLen]; omega
      exact (Nat.pow_le_pow_left h1 2).trans (by simpa [sq] using Nat.sqrt_le n)
    have hsq_r : ((seedLen n : ℝ)) ^ 2 ≤ (n : ℝ) := by exact_mod_cast hsq
    calc (seedLen n : ℝ)
        = (((seedLen n : ℝ)) ^ 2) ^ (1 / 2 : ℝ) := by
          rw [← Real.rpow_natCast ((seedLen n : ℝ)) 2, ← Real.rpow_mul (Nat.cast_nonneg _)]
          norm_num
      _ ≤ (n : ℝ) ^ (1 / 2 : ℝ) := Real.rpow_le_rpow (sq_nonneg _) hsq_r (by norm_num)
  obtain ⟨Enc, Dec, hEnc, hDec, hev_comp⟩ := h3 (1 / 2) (by norm_num) (by norm_num) hD hEnt
  obtain ⟨cE, dE, evalE, hevalE, hsuppE, hlawE, hlenE⟩ :=
    hEnc.exists_total_seeded_evaluator_with_length
  obtain ⟨cD, dD, evalD, hevalD, _, hlawD, _⟩ :=
    hDec.exists_total_seeded_evaluator_with_length
  let nFn (m : ℕ) : ℕ := (2 * m + 1) ^ 2
  let BE (m : ℕ) : ℕ := cE * (2 * nFn m + 2 * nFn m + 3) ^ dE
  let BD (m : ℕ) : ℕ := cD * (2 * BE m + 2 * nFn m + 3) ^ dD
  let adv : Distinguisher := fun m y => do
    let n := nFn m
    if y.length = n then
      let rE ← BitString.sampleList (BE m)
      let e := evalE (y, n) rE
      let rD ← BitString.sampleList (BD m)
      let y' := evalD (e, n) rD
      let score := if y' = y then min e.length n else n
      let rU ← BitString.sampleList (n.size + 1)
      let u := min (n + 1) (BitString.binaryValue rU)
      return decide (u < score)
    else return false
  have hadv_ppt : IsPPT encBool adv := by
    apply IsPPTOn.isPPT
    let EIn := encPair encUnary encBits
    have hm : ComputableInPolyTime (fun p : ℕ × List Bool => p.1) EIn encUnary := by fun_prop
    have hy : ComputableInPolyTime (fun p : ℕ × List Bool => p.2) EIn encBits := by fun_prop
    have hn : ComputableInPolyTime (fun p : ℕ × List Bool => nFn p.1) EIn encUnary := by
      dsimp only [nFn]; fun_prop
    have hylen : ComputableInPolyTime (fun p : ℕ × List Bool => p.2.length) EIn encUnary :=
      ComputableInPolyTime.length_bits.comp hy
    have hcond : ComputableInPolyTime (fun p : ℕ × List Bool => decide (p.2.length = nFn p.1))
        EIn encBool := ComputableInPolyTime.unary_eq' hylen hn
    refine IsPPTOn.ite hcond ?_ (ComputableInPolyTime.const (encIn := EIn) false).isPPTOn
    have hBE : ComputableInPolyTime (fun p : ℕ × List Bool => BE p.1) EIn encUnary := by
      dsimp only [BE, nFn]; fun_prop
    refine IsPPTOn.bind_with (ComputableInPolyTime.sampleList hBE) ?_
    let EIn1 := encPair EIn encBits
    have hp1 : ComputableInPolyTime (fun q : (ℕ × List Bool) × List Bool => q.1) EIn1 EIn := by
      fun_prop
    have hrE : ComputableInPolyTime (fun q : (ℕ × List Bool) × List Bool => q.2) EIn1 encBits := by
      fun_prop
    have he : ComputableInPolyTime (fun q : (ℕ × List Bool) × List Bool =>
        evalE (q.1.2, nFn q.1.1) q.2) EIn1 encBits :=
      hevalE.comp (((hy.comp hp1).prod (hn.comp hp1)).prod hrE)
    have hBD : ComputableInPolyTime (fun q : (ℕ × List Bool) × List Bool => BD q.1.1)
        EIn1 encUnary := by
      dsimp only [BD, BE, nFn]; fun_prop
    refine IsPPTOn.bind_with (ComputableInPolyTime.sampleList hBD) ?_
    let EIn2 := encPair EIn1 encBits
    have hq2 : ComputableInPolyTime (fun a : ((ℕ × List Bool) × List Bool) × List Bool => a.1)
        EIn2 EIn1 := by fun_prop
    have hrD : ComputableInPolyTime (fun a : ((ℕ × List Bool) × List Bool) × List Bool => a.2)
        EIn2 encBits := by fun_prop
    have hb_bits : ComputableInPolyTime (fun a : ((ℕ × List Bool) × List Bool) × List Bool =>
        (nFn a.1.1.1).size + 1) EIn2 encUnary := by
      have hnb : ComputableInPolyTime (fun a : ((ℕ × List Bool) × List Bool) × List Bool =>
          nFn a.1.1.1) EIn2 encNat :=
        ComputableInPolyTime.unary_to_binary.comp (hn.comp (hp1.comp hq2))
      exact ComputableInPolyTime.unary_add' (ComputableInPolyTime.binary_size.comp hnb) (.const 1)
    simp only [bind_pure_comp]
    refine IsPPTOn.map_with (ComputableInPolyTime.sampleList hb_bits) ?_
    let EIn3 := encPair EIn2 encBits
    have ha3 : ComputableInPolyTime
        (fun z : (((ℕ × List Bool) × List Bool) × List Bool) × List Bool => z.1) EIn3 EIn2 := by
      fun_prop
    have hrU : ComputableInPolyTime
        (fun z : (((ℕ × List Bool) × List Bool) × List Bool) × List Bool => z.2)
        EIn3 encBits := by fun_prop
    have hn3 := hn.comp (hp1.comp (hq2.comp ha3))
    have hy3 := hy.comp (hp1.comp (hq2.comp ha3))
    have he3 := he.comp (hq2.comp ha3)
    have hy'3 : ComputableInPolyTime
        (fun z : (((ℕ × List Bool) × List Bool) × List Bool) × List Bool =>
          evalD (evalE (z.1.1.1.2, nFn z.1.1.1.1) z.1.1.2, nFn z.1.1.1.1) z.1.2) EIn3 encBits :=
      hevalD.comp ((he3.prod hn3).prod (hrD.comp ha3))
    have heqY : ComputableInPolyTime
        (fun z : (((ℕ × List Bool) × List Bool) × List Bool) × List Bool =>
          decide (evalD (evalE (z.1.1.1.2, nFn z.1.1.1.1) z.1.1.2, nFn z.1.1.1.1) z.1.2 =
            z.1.1.1.2)) EIn3 encBool := by
      convert ComputableInPolyTime.beq hy'3 hy3 using 1
      funext z; apply Bool.eq_iff_iff.mpr; simp [beq_iff_eq]
    have hscore : ComputableInPolyTime
        (fun z : (((ℕ × List Bool) × List Bool) × List Bool) × List Bool =>
          if evalD (evalE (z.1.1.1.2, nFn z.1.1.1.1) z.1.1.2, nFn z.1.1.1.1) z.1.2 = z.1.1.1.2
          then min (evalE (z.1.1.1.2, nFn z.1.1.1.1) z.1.1.2).length (nFn z.1.1.1.1)
          else nFn z.1.1.1.1) EIn3 encUnary := by
      have helen := ComputableInPolyTime.length_bits.comp he3
      exact heqY.ite_decide (ComputableInPolyTime.unary_min' helen hn3) hn3
    have hu : ComputableInPolyTime
        (fun z : (((ℕ × List Bool) × List Bool) × List Bool) × List Bool =>
          min (nFn z.1.1.1.1 + 1) (BitString.binaryValue z.2)) EIn3 encUnary :=
      ComputableInPolyTime.binary_min_unary'
        (ComputableInPolyTime.unary_add' hn3 (.const 1))
        (ComputableInPolyTime.bitsBinaryValue.comp hrU)
    exact ComputableInPolyTime.unary_lt' hu hscore
  have hneg3 := hG_sec adv hadv_ppt 3
  rw [eventually_atTop] at hneg3 hev_comp
  rcases hneg3 with ⟨M₀, hM₀⟩
  rcases hev_comp with ⟨N₀, hN₀⟩
  have hbound_exists : ∃ m ∈ I, max M₀ (max N₀ 64) ≤ m := by
    have hfin : (I \ Set.Iio (max M₀ (max N₀ 64))).Infinite :=
      hI_inf.sdiff (Set.finite_Iio _)
    obtain ⟨m, hm⟩ := hfin.nonempty
    exact ⟨m, hm.1, not_lt.mp hm.2⟩
  rcases hbound_exists with ⟨m, hmI, hm_ge⟩
  have hmM₀ : M₀ ≤ m := (le_max_left _ _).trans hm_ge
  have hn_ge_N₀ : N₀ ≤ nFn m := by
    have h1 : N₀ ≤ m := (le_max_left N₀ 64).trans ((le_max_right M₀ _).trans hm_ge)
    have h2 : m ≤ nFn m := by dsimp only [nFn]; nlinarith
    exact h1.trans h2
  have hm64 : 64 ≤ m := (le_max_right N₀ 64).trans ((le_max_right M₀ _).trans hm_ge)
  set n := nFn m
  obtain ⟨hdec_n, hexp_n⟩ := hN₀ n hn_ge_N₀
  have hcount_eq : m + count m = n := by dsimp only [count, n, nFn]; ring
  have hD_eq : D n = (BitString.uniformList m).map G := by
    have hseed_m : seedLen n = m := by
      have hsqrt : Nat.sqrt n = 2 * m + 1 := by
        dsimp only [n, nFn]
        rw [sq]
        exact Nat.sqrt_eq (2 * m + 1)
      simp [seedLen, hsqrt]
    dsimp only [D, sampleD]
    rw [ProbComp.eval_map, BitString.eval_sampleList, hseed_m]
    refine Probability.PMF.map_congr_on_support _ _ _ fun s hs => ?_
    have hslen : s.length = m := BitString.length_of_mem_support_uniformList hs
    have hGlen : (G s).length = n := by rw [hG_len s, hslen, hcount_eq]
    simp [mapG, hGlen]
  let scoreFn (y rE rD : List Bool) : ℕ :=
    let e := evalE (y, n) rE
    let y' := evalD (e, n) rD
    if y' = y then min e.length n else n
  have hscoreFn_le : ∀ y rE rD, scoreFn y rE rD ≤ n := fun y rE rD => by
    dsimp only [scoreFn]; split_ifs <;> [exact min_le_right _ _; exact le_rfl]
  have hpow_size_gt : n + 1 ≤ 2 ^ (n.size + 1) := by
    have h1 : n < 2 ^ n.size := Nat.lt_size_self n
    have h2 : 2 ^ n.size ≤ 2 ^ (n.size + 1) := Nat.pow_le_pow_right (by omega) (by omega)
    omega
  have hadv_score_prob : ∀ y rE rD,
      (((BitString.uniformList (n.size + 1)).map fun rU =>
        decide (min (n + 1) (BitString.binaryValue rU) < scoreFn y rE rD)) true).toReal =
      ((scoreFn y rE rD : ℝ)) / (2 : ℝ) ^ (n.size + 1) := by
    intro y rE rD
    have hle := hscoreFn_le y rE rD
    have heq :
        ((BitString.uniformList (n.size + 1)).map fun rU =>
          decide (min (n + 1) (BitString.binaryValue rU) < scoreFn y rE rD)) =
        ((BitString.uniformList (n.size + 1)).map fun rU =>
          decide (BitString.binaryValue rU < scoreFn y rE rD)) := by
      congr 1; funext rU
      exact decide_eq_decide.mpr (by omega)
    rw [heq]
    exact prob_binaryValue_lt_of_le (n.size + 1) (scoreFn y rE rD) (hle.trans (by omega))
  have hadv_eq_sum : ∀ y : List Bool, y.length = n →
      (ProbComp.eval (adv m y) true).toReal =
      ∑ rE : BitString (BE m), (1 / (2 : ℝ) ^ (BE m)) *
        ∑ rD : BitString (BD m), (1 / (2 : ℝ) ^ (BD m)) *
          ((scoreFn y (List.ofFn rE) (List.ofFn rD) : ℝ) / (2 : ℝ) ^ (n.size + 1)) := by
    intro y hy
    have hadv_simpl : adv m y =
        BitString.sampleList (BE m) >>= fun rE =>
          BitString.sampleList (BD m) >>= fun rD =>
            (fun rU => decide (min (n + 1) (BitString.binaryValue rU) < scoreFn y rE rD)) <$>
              BitString.sampleList (n.size + 1) := by
      change (if y.length = nFn m then _ else _) = _
      simp [hy, n, scoreFn]
    rw [hadv_simpl, ProbComp.eval_bind, BitString.eval_sampleList, uniformList_bind_prob]
    refine Finset.sum_congr rfl fun rE _ => ?_
    congr 1
    rw [ProbComp.eval_bind, BitString.eval_sampleList, uniformList_bind_prob]
    refine Finset.sum_congr rfl fun rD _ => ?_
    congr 1
    rw [ProbComp.eval_map, BitString.eval_sampleList]
    exact hadv_score_prob y (List.ofFn rE) (List.ofFn rD)
  have hideal_ge :
      ((n : ℝ) - 2) / (2 : ℝ) ^ (n.size + 1) ≤
      (ProbComp.eval (prgIdealGame (fun s => s + count s) adv m) true).toReal := by
    rw [eval_prgIdealGame, distinguishingGame_eq_bind, hcount_eq, PMF.monad_bind_eq_bind,
      uniformList_bind_prob]
    have hswap :
        (∑ u : BitString n, (1 / (2 : ℝ) ^ n) * (ProbComp.eval (adv m (List.ofFn u)) true).toReal) =
        ∑ rE : BitString (BE m), (1 / (2 : ℝ) ^ (BE m)) *
          ∑ rD : BitString (BD m), (1 / (2 : ℝ) ^ (BD m)) *
            ((∑ u : BitString n, (1 / (2 : ℝ) ^ n) *
              (scoreFn (List.ofFn u) (List.ofFn rE) (List.ofFn rD) : ℝ)) /
              (2 : ℝ) ^ (n.size + 1)) := by
      have h1 : ∀ u : BitString n,
          (ProbComp.eval (adv m (List.ofFn u)) true).toReal =
          ∑ rE : BitString (BE m), (1 / (2 : ℝ) ^ (BE m)) *
            ∑ rD : BitString (BD m), (1 / (2 : ℝ) ^ (BD m)) *
              ((scoreFn (List.ofFn u) (List.ofFn rE) (List.ofFn rD) : ℝ) /
                (2 : ℝ) ^ (n.size + 1)) :=
        fun u => hadv_eq_sum (List.ofFn u) (by simp)
      simp_rw [h1, Finset.sum_div]
      simp_rw [Finset.mul_sum]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun rE _ => ?_
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun rD _ => ?_
      refine Finset.sum_congr rfl fun u _ => by ring
    rw [hswap]
    have hsumE : ∑ _rE : BitString (BE m), (1 / (2 : ℝ) ^ (BE m)) = 1 := by
      simp [Fintype.card_bool]
    have hsumD : ∑ _rD : BitString (BD m), (1 / (2 : ℝ) ^ (BD m)) = 1 := by
      simp [Fintype.card_bool]
    calc ((n : ℝ) - 2) / (2 : ℝ) ^ (n.size + 1)
        = ∑ _rE : BitString (BE m), (1 / (2 : ℝ) ^ (BE m)) *
            (((n : ℝ) - 2) / (2 : ℝ) ^ (n.size + 1)) := by
          rw [← Finset.sum_mul, hsumE, one_mul]
      _ ≤ ∑ rE : BitString (BE m), (1 / (2 : ℝ) ^ (BE m)) *
            ∑ rD : BitString (BD m), (1 / (2 : ℝ) ^ (BD m)) *
              ((∑ u : BitString n, (1 / (2 : ℝ) ^ n) *
                (scoreFn (List.ofFn u) (List.ofFn rE) (List.ofFn rD) : ℝ)) /
                (2 : ℝ) ^ (n.size + 1)) := by
          refine Finset.sum_le_sum fun rE _ => mul_le_mul_of_nonneg_left ?_ (by positivity)
          calc ((n : ℝ) - 2) / (2 : ℝ) ^ (n.size + 1)
              = ∑ _rD : BitString (BD m), (1 / (2 : ℝ) ^ (BD m)) *
                  (((n : ℝ) - 2) / (2 : ℝ) ^ (n.size + 1)) := by
                rw [← Finset.sum_mul, hsumD, one_mul]
            _ ≤ _ := by
                refine Finset.sum_le_sum fun rD _ => mul_le_mul_of_nonneg_left ?_ (by positivity)
                refine div_le_div_of_nonneg_right ?_ (by positivity)
                exact avg_score_uniform_ge n (fun u => evalE (List.ofFn u, n) (List.ofFn rE))
                  (fun e => evalD (e, n) (List.ofFn rD))
  have hlen_pair_ub : ∀ w : List Bool, (encPair encBits encUnary (w, n)).length + 1 ≤
      2 * w.length + 2 * n + 3 := by
    intro w
    simp only [length_encPair, encBits_apply, encUnary_apply, List.length_replicate]
    omega
  have hreal_y_le : ∀ y ∈ (D n).support,
      (ProbComp.eval (adv m y) true).toReal ≤
      ((∑' e : List Bool, (ProbComp.eval (Enc (y, n)) e).toReal * (e.length : ℝ)) +
        (n : ℝ) * (1 / (2 : ℝ) ^ n)) / (2 : ℝ) ^ (n.size + 1) := by
    intro y hyD
    have hy_len : y.length = n := hD_len n y hyD
    rw [hadv_eq_sum y hy_len]
    have hE_law : ProbComp.eval (Enc (y, n)) =
        (BitString.uniformList (BE m)).map (evalE (y, n)) := by
      refine hlawE (y, n) (BE m) (Nat.mul_le_mul_left cE (Nat.pow_le_pow_left ?_ dE))
      exact (hlen_pair_ub y).trans (by omega)
    have hstep1 :
        ∑ rE : BitString (BE m), (1 / (2 : ℝ) ^ (BE m)) *
          ∑ rD : BitString (BD m), (1 / (2 : ℝ) ^ (BD m)) *
            ((scoreFn y (List.ofFn rE) (List.ofFn rD) : ℝ) / (2 : ℝ) ^ (n.size + 1)) =
        ∑' e : List Bool, (ProbComp.eval (Enc (y, n)) e).toReal *
          ∑' y' : List Bool, (ProbComp.eval (Dec (e, n)) y').toReal *
            (((if y' = y then min e.length n else n : ℕ) : ℝ) / (2 : ℝ) ^ (n.size + 1)) := by
      have hinner_eq : ∀ rE : BitString (BE m),
          ∑ rD : BitString (BD m), (1 / (2 : ℝ) ^ (BD m)) *
            ((scoreFn y (List.ofFn rE) (List.ofFn rD) : ℝ) / (2 : ℝ) ^ (n.size + 1)) =
          ∑' y' : List Bool, (ProbComp.eval (Dec (evalE (y, n) (List.ofFn rE), n)) y').toReal *
            (((if y' = y then min (evalE (y, n) (List.ofFn rE)).length n else n : ℕ) : ℝ) /
              (2 : ℝ) ^ (n.size + 1)) := by
        intro rE
        set e := evalE (y, n) (List.ofFn rE)
        have he_supp : e ∈ (ProbComp.eval (Enc (y, n))).support := hsuppE (y, n) (List.ofFn rE)
        have he_len : e.length ≤ BE m := by
          have h1 := hlenE (y, n) e he_supp
          simp only [encBits_apply] at h1
          exact h1.trans (Nat.mul_le_mul_left cE (Nat.pow_le_pow_left
            ((hlen_pair_ub y).trans (by omega)) dE))
        have hD_law : ProbComp.eval (Dec (e, n)) =
            (BitString.uniformList (BD m)).map (evalD (e, n)) := by
          refine hlawD (e, n) (BD m) (Nat.mul_le_mul_left cD (Nat.pow_le_pow_left ?_ dD))
          exact (hlen_pair_ub e).trans (by omega)
        rw [hD_law]
        exact uniformList_map_expect (BD m) (evalD (e, n)) fun y' =>
          ((if y' = y then min e.length n else n : ℕ) : ℝ) / (2 : ℝ) ^ (n.size + 1)
      simp_rw [hinner_eq]
      rw [uniformList_map_expect (BE m) (evalE (y, n)) (fun e =>
        ∑' y' : List Bool, (ProbComp.eval (Dec (e, n)) y').toReal *
          (((if y' = y then min e.length n else n : ℕ) : ℝ) / (2 : ℝ) ^ (n.size + 1))),
        ← hE_law]
    rw [hstep1]
    have herr_y :
        (∑' e : List Bool, (ProbComp.eval (Enc (y, n)) e).toReal *
          (((ProbComp.eval (Dec (e, n))).map fun x' => decide (x' ≠ y)) true).toReal) ≤
        1 / (2 : ℝ) ^ n := by
      have hsucc := hdec_n y hyD
      have hnot :
          1 - (((ProbComp.eval (Enc (y, n))).bind fun e =>
            (ProbComp.eval (Dec (e, n))).map fun x' => decide (x' = y)) true).toReal =
          (((ProbComp.eval (Enc (y, n))).bind fun e =>
            (ProbComp.eval (Dec (e, n))).map fun x' => decide (x' ≠ y)) true).toReal := by
        have h1 := Probability.PMF.map_not_true
          ((ProbComp.eval (Enc (y, n))).bind fun e => ProbComp.eval (Dec (e, n)))
          fun x' => decide (x' = y)
        have heq :
            ((ProbComp.eval (Enc (y, n))).bind fun e =>
              (ProbComp.eval (Dec (e, n))).map fun x' => decide (x' ≠ y)) =
            (((ProbComp.eval (Enc (y, n))).bind fun e =>
              ProbComp.eval (Dec (e, n))).map fun x' => !decide (x' = y)) := by
          rw [PMF.map_bind]; simp only [decide_not]
        have h2 :
            (((ProbComp.eval (Enc (y, n))).bind fun e => ProbComp.eval (Dec (e, n))).map
              fun x' => decide (x' = y)) =
            ((ProbComp.eval (Enc (y, n))).bind fun e =>
              (ProbComp.eval (Dec (e, n))).map fun x' => decide (x' = y)) := by
          rw [PMF.map_bind]
        rw [heq, h1, h2, ENNReal.toReal_sub_of_le (PMF.coe_le_one _ _) ENNReal.one_ne_top,
          ENNReal.toReal_one]
      have hbind_eq :
          (((ProbComp.eval (Enc (y, n))).bind fun e =>
            (ProbComp.eval (Dec (e, n))).map fun x' => decide (x' ≠ y)) true).toReal =
          ∑' e : List Bool, (ProbComp.eval (Enc (y, n)) e).toReal *
            (((ProbComp.eval (Dec (e, n))).map fun x' => decide (x' ≠ y)) true).toReal := by
        rw [PMF.bind_apply, ENNReal.tsum_toReal_eq (fun _ =>
          ENNReal.mul_ne_top (PMF.apply_ne_top _ _) (PMF.apply_ne_top _ _))]
        exact tsum_congr fun _ => ENNReal.toReal_mul
      linarith
    have hpt_e :
        ∑' e : List Bool, (ProbComp.eval (Enc (y, n)) e).toReal *
          ∑' y' : List Bool, (ProbComp.eval (Dec (e, n)) y').toReal *
            (((if y' = y then min e.length n else n : ℕ) : ℝ) / (2 : ℝ) ^ (n.size + 1)) ≤
        ∑' e : List Bool, (ProbComp.eval (Enc (y, n)) e).toReal *
          (((e.length : ℝ) + (n : ℝ) *
            (((ProbComp.eval (Dec (e, n))).map fun x' => decide (x' ≠ y)) true).toReal) /
            (2 : ℝ) ^ (n.size + 1)) := by
      refine Summable.tsum_le_tsum (fun e => mul_le_mul_of_nonneg_left ?_
        ENNReal.toReal_nonneg) (isPPTOn_summable_expect hEnc (y, n) _)
        (isPPTOn_summable_expect hEnc (y, n) _)
      have hne_prob :
          ∑' y' : List Bool, (ProbComp.eval (Dec (e, n)) y').toReal *
            (if y' ≠ y then (n : ℝ) else 0) =
          (n : ℝ) * (((ProbComp.eval (Dec (e, n))).map fun x' => decide (x' ≠ y)) true).toReal := by
        rw [pmf_map_decide_true_eq_tsum, ← tsum_mul_left]
        refine tsum_congr fun y' => ?_
        by_cases hy' : y' = y <;> simp [hy', mul_comm]
      have hpt_y' :
          ∑' y' : List Bool, (ProbComp.eval (Dec (e, n)) y').toReal *
            (((if y' = y then min e.length n else n : ℕ) : ℝ) / (2 : ℝ) ^ (n.size + 1)) ≤
          ∑' y' : List Bool, (ProbComp.eval (Dec (e, n)) y').toReal *
            (((e.length : ℝ) + (if y' ≠ y then (n : ℝ) else 0)) / (2 : ℝ) ^ (n.size + 1)) := by
        refine Summable.tsum_le_tsum (fun y' => mul_le_mul_of_nonneg_left
          (div_le_div_of_nonneg_right ?_ (by positivity)) ENNReal.toReal_nonneg)
          (isPPTOn_summable_expect hDec (e, n) _) (isPPTOn_summable_expect hDec (e, n) _)
        by_cases hy' : y' = y
        · simp only [hy', ↓reduceIte, ne_eq, not_true_eq_false, add_zero]
          exact_mod_cast min_le_left e.length n
        · simp only [hy', ↓reduceIte, ne_eq, not_false_eq_true]
          linarith [show (0 : ℝ) ≤ (e.length : ℝ) by positivity]
      refine hpt_y'.trans_eq ?_
      have hs1 := isPPTOn_summable_expect hDec (e, n) fun _ => (e.length : ℝ) / (2 : ℝ) ^ (n.size +
        1)
      have hs2 := isPPTOn_summable_expect hDec (e, n)
        fun y' => (if y' ≠ y then (n : ℝ) else 0) / (2 : ℝ) ^ (n.size + 1)
      have hadd_eq :
          (∑' y' : List Bool, (ProbComp.eval (Dec (e, n)) y').toReal *
            (((e.length : ℝ) + (if y' ≠ y then (n : ℝ) else 0)) / (2 : ℝ) ^ (n.size + 1))) =
          ∑' y' : List Bool,
            ((ProbComp.eval (Dec (e, n)) y').toReal * ((e.length : ℝ) / (2 : ℝ) ^ (n.size + 1)) +
              (ProbComp.eval (Dec (e, n)) y').toReal *
                ((if y' ≠ y then (n : ℝ) else 0) / (2 : ℝ) ^ (n.size + 1))) := by
        refine tsum_congr fun y' => by ring
      rw [hadd_eq, hs1.tsum_add hs2, tsum_mul_right,
        ← ENNReal.tsum_toReal_eq (fun _ => PMF.apply_ne_top _ _), PMF.tsum_coe,
        ENNReal.toReal_one, one_mul]
      have hdiv2 :
          (∑' y' : List Bool, (ProbComp.eval (Dec (e, n)) y').toReal *
            ((if y' ≠ y then (n : ℝ) else 0) / (2 : ℝ) ^ (n.size + 1))) =
          (∑' y' : List Bool, (ProbComp.eval (Dec (e, n)) y').toReal *
            (if y' ≠ y then (n : ℝ) else 0)) / (2 : ℝ) ^ (n.size + 1) := by
        have heq3 :
            (∑' y' : List Bool, (ProbComp.eval (Dec (e, n)) y').toReal *
              ((if y' ≠ y then (n : ℝ) else 0) / (2 : ℝ) ^ (n.size + 1))) =
            ∑' y' : List Bool, ((ProbComp.eval (Dec (e, n)) y').toReal *
              (if y' ≠ y then (n : ℝ) else 0)) / (2 : ℝ) ^ (n.size + 1) := by
          refine tsum_congr fun y' => by ring
        rw [heq3, tsum_div_const]
      rw [hdiv2, hne_prob]
      ring
    refine hpt_e.trans ?_
    have hs1 := isPPTOn_summable_expect hEnc (y, n) fun e => (e.length : ℝ) / (2 : ℝ) ^ (n.size + 1)
    have hs2 := isPPTOn_summable_expect hEnc (y, n) fun e =>
      ((n : ℝ) * (((ProbComp.eval (Dec (e, n))).map fun x' => decide (x' ≠ y)) true).toReal) /
        (2 : ℝ) ^ (n.size + 1)
    have hsplit_e :
        (∑' e : List Bool, (ProbComp.eval (Enc (y, n)) e).toReal *
          (((e.length : ℝ) + (n : ℝ) *
            (((ProbComp.eval (Dec (e, n))).map fun x' => decide (x' ≠ y)) true).toReal) /
            (2 : ℝ) ^ (n.size + 1))) =
        (∑' e : List Bool, (ProbComp.eval (Enc (y, n)) e).toReal *
          ((e.length : ℝ) / (2 : ℝ) ^ (n.size + 1))) +
        ∑' e : List Bool, (ProbComp.eval (Enc (y, n)) e).toReal *
          (((n : ℝ) * (((ProbComp.eval (Dec (e, n))).map fun x' => decide (x' ≠ y)) true).toReal) /
            (2 : ℝ) ^ (n.size + 1)) := by
      have heq :
          (∑' e : List Bool, (ProbComp.eval (Enc (y, n)) e).toReal *
            (((e.length : ℝ) + (n : ℝ) *
              (((ProbComp.eval (Dec (e, n))).map fun x' => decide (x' ≠ y)) true).toReal) /
              (2 : ℝ) ^ (n.size + 1))) =
          ∑' e : List Bool,
            ((ProbComp.eval (Enc (y, n)) e).toReal * ((e.length : ℝ) / (2 : ℝ) ^ (n.size + 1)) +
              (ProbComp.eval (Enc (y, n)) e).toReal *
                (((n : ℝ) * (((ProbComp.eval (Dec (e, n))).map fun x' =>
                  decide (x' ≠ y)) true).toReal) / (2 : ℝ) ^ (n.size + 1))) := by
        refine tsum_congr fun e => by ring
      rw [heq, hs1.tsum_add hs2]
    rw [hsplit_e]
    have hA : (∑' e : List Bool, (ProbComp.eval (Enc (y, n)) e).toReal *
          ((e.length : ℝ) / (2 : ℝ) ^ (n.size + 1))) =
        (∑' e : List Bool, (ProbComp.eval (Enc (y, n)) e).toReal * (e.length : ℝ)) /
          (2 : ℝ) ^ (n.size + 1) := by
      rw [← tsum_div_const]
      exact tsum_congr fun e => by ring
    have hB : (∑' e : List Bool, (ProbComp.eval (Enc (y, n)) e).toReal *
          (((n : ℝ) * (((ProbComp.eval (Dec (e, n))).map fun x' =>
            decide (x' ≠ y)) true).toReal) / (2 : ℝ) ^ (n.size + 1))) =
        ((n : ℝ) * ∑' e : List Bool, (ProbComp.eval (Enc (y, n)) e).toReal *
          (((ProbComp.eval (Dec (e, n))).map fun x' => decide (x' ≠ y)) true).toReal) /
          (2 : ℝ) ^ (n.size + 1) := by
      rw [← tsum_mul_left, ← tsum_div_const]
      exact tsum_congr fun e => by ring
    rw [hA, hB, ← add_div]
    exact div_le_div_of_nonneg_right
      (add_le_add le_rfl (mul_le_mul_of_nonneg_left herr_y (Nat.cast_nonneg n))) (by positivity)
  have hreal_le :
      (ProbComp.eval (prgRealGame G adv m) true).toReal ≤
      (((n : ℝ) - 3) + (n : ℝ) * (1 / (2 : ℝ) ^ n)) / (2 : ℝ) ^ (n.size + 1) := by
    have hGe : generatorEnsemble G m = D n := hD_eq.symm
    rw [eval_prgRealGame, distinguishingGame_eq_bind, PMF.monad_bind_eq_bind, hGe, PMF.bind_apply,
      ENNReal.tsum_toReal_eq (fun _ =>
        ENNReal.mul_ne_top (PMF.apply_ne_top _ _) (PMF.apply_ne_top _ _))]
    have heq_mul :
        (∑' y : List Bool, (D n y * ProbComp.eval (adv m y) true).toReal) =
        ∑ u : BitString n, (D n (List.ofFn u)).toReal *
          (ProbComp.eval (adv m (List.ofFn u)) true).toReal := by
      have heq := tsum_list_of_len_eq (f := fun x => (D n x * ProbComp.eval (adv m x) true).toReal)
        (m := n) (fun x hx => by
          have hnot : x ∉ (D n).support := fun h => hx (hD_len n x h)
          rw [(D n).apply_eq_zero_iff x |>.mpr hnot, zero_mul, ENNReal.toReal_zero])
      rw [heq]
      exact Finset.sum_congr rfl fun u _ => ENNReal.toReal_mul
    rw [heq_mul]
    have hpt_u :
        ∑ u : BitString n, (D n (List.ofFn u)).toReal *
          (ProbComp.eval (adv m (List.ofFn u)) true).toReal ≤
        ∑ u : BitString n, (D n (List.ofFn u)).toReal *
          (((∑' e : List Bool, (ProbComp.eval (Enc (List.ofFn u, n)) e).toReal * (e.length : ℝ)) +
            (n : ℝ) * (1 / (2 : ℝ) ^ n)) / (2 : ℝ) ^ (n.size + 1)) := by
      refine Finset.sum_le_sum fun u _ => ?_
      by_cases hu : List.ofFn u ∈ (D n).support
      · exact mul_le_mul_of_nonneg_left (hreal_y_le _ hu) ENNReal.toReal_nonneg
      · rw [(D n).apply_eq_zero_iff (List.ofFn u) |>.mpr hu, ENNReal.toReal_zero, zero_mul,
          zero_mul]
    refine hpt_u.trans ?_
    have hsum1 : ∑ u : BitString n, ((D n) (List.ofFn u)).toReal = 1 := by
      have heq := tsum_list_of_len_eq (f := fun x => (D n x).toReal) (m := n) (fun x hxlen => by
        have hnot : x ∉ (D n).support := fun hx => hxlen (hD_len n x hx)
        rw [(D n).apply_eq_zero_iff x |>.mpr hnot, ENNReal.toReal_zero])
      rw [← heq, ← ENNReal.tsum_toReal_eq (fun _ => PMF.apply_ne_top _ _), PMF.tsum_coe,
        ENNReal.toReal_one]
    have hhexp :
        ∑ u : BitString n, (D n (List.ofFn u)).toReal *
          (∑' e : List Bool, (ProbComp.eval (Enc (List.ofFn u, n)) e).toReal * (e.length : ℝ)) ≤
        (n : ℝ) - 3 := by
      have heq := tsum_list_of_len_eq
        (f := fun x => (D n x).toReal *
          ∑' e : List Bool, (ProbComp.eval (Enc (x, n)) e).toReal * (e.length : ℝ))
        (m := n) (fun x hxlen => by
          have hnot : x ∉ (D n).support := fun hx => hxlen (hD_len n x hx)
          rw [(D n).apply_eq_zero_iff x |>.mpr hnot, ENNReal.toReal_zero, zero_mul])
      rw [← heq]
      exact hexp_n
    calc ∑ u : BitString n, (D n (List.ofFn u)).toReal *
          (((∑' e : List Bool, (ProbComp.eval (Enc (List.ofFn u, n)) e).toReal * (e.length : ℝ)) +
            (n : ℝ) * (1 / (2 : ℝ) ^ n)) / (2 : ℝ) ^ (n.size + 1))
        = ((∑ u : BitString n, (D n (List.ofFn u)).toReal *
              (∑' e : List Bool, (ProbComp.eval (Enc (List.ofFn u, n)) e).toReal *
                (e.length : ℝ))) +
            (∑ u : BitString n, (D n (List.ofFn u)).toReal) *
              ((n : ℝ) * (1 / (2 : ℝ) ^ n))) / (2 : ℝ) ^ (n.size + 1) := by
          simp_rw [mul_div_assoc', ← Finset.sum_div, mul_add, Finset.sum_add_distrib,
            ← Finset.sum_mul]
          ring
      _ ≤ (((n : ℝ) - 3) + (n : ℝ) * (1 / (2 : ℝ) ^ n)) / (2 : ℝ) ^ (n.size + 1) := by
          rw [hsum1, one_mul]
          exact div_le_div_of_nonneg_right (add_le_add hhexp le_rfl) (by positivity)
  have hpow_le : (2 : ℝ) ^ (n.size + 1) ≤ 4 * (n : ℝ) := by
    have hn_pos : 0 < n := by dsimp only [n, nFn]; positivity
    have hs_pos : 1 ≤ n.size := Nat.size_pos.mpr hn_pos
    have h1 : 2 ^ (n.size - 1) ≤ n := Nat.lt_size.mp (by omega)
    have h2 : 2 ^ (n.size + 1) ≤ 4 * n := by
      rw [show n.size + 1 = (n.size - 1) + 2 by omega, pow_add]
      omega
    exact_mod_cast h2
  have hn_2n : (n : ℝ) * (1 / (2 : ℝ) ^ n) ≤ 1 / 4 := by
    have hn4_fn : ∀ k : ℕ, 16 ≤ k → 4 * k ≤ 2 ^ k := by
      intro k hk
      induction k, hk using Nat.le_induction with
      | base => norm_num
      | succ k _ ih => rw [pow_succ']; omega
    have hn4 : 4 * n ≤ 2 ^ n := hn4_fn n (by dsimp only [n, nFn]; nlinarith)
    have h1 : (4 : ℝ) * (n : ℝ) ≤ (2 : ℝ) ^ n := by exact_mod_cast hn4
    have h2n_pos : (0 : ℝ) < (2 : ℝ) ^ n := by positivity
    rw [mul_one_div, div_le_iff₀ h2n_pos]
    linarith
  have hadv_lt := hM₀ m hmM₀ hmI
  have hadv_diff :
      ((ProbComp.eval (prgIdealGame (fun s => s + count s) adv m) true).toReal -
        (ProbComp.eval (prgRealGame G adv m) true).toReal) ≤
      (Game.advantage
        (ProbComp.eval (prgRealGame G adv m))
        (ProbComp.eval (prgIdealGame (fun s => s + count s) adv m)) : ℝ) := by
    rw [Game.coe_advantage, Game.succProbability, Game.succProbability,
      abs_sub_comm]
    exact le_abs_self _
  have hlower :
      (3 / 4 : ℝ) / (4 * (n : ℝ)) ≤
      (ProbComp.eval (prgIdealGame (fun s => s + count s) adv m) true).toReal -
        (ProbComp.eval (prgRealGame G adv m) true).toReal := by
    have hnum : (3 / 4 : ℝ) / (2 : ℝ) ^ (n.size + 1) ≤
        ((n : ℝ) - 2) / (2 : ℝ) ^ (n.size + 1) -
          (((n : ℝ) - 3) + (n : ℝ) * (1 / (2 : ℝ) ^ n)) / (2 : ℝ) ^ (n.size + 1) := by
      rw [← sub_div]
      refine div_le_div_of_nonneg_right (by linarith) (by positivity)
    have hn_pos : (0 : ℝ) < (n : ℝ) := by
      dsimp only [n, nFn]; exact_mod_cast (by positivity : 0 < n)
    have hden : (3 / 4 : ℝ) / (4 * (n : ℝ)) ≤ (3 / 4 : ℝ) / (2 : ℝ) ^ (n.size + 1) :=
      div_le_div_of_nonneg_left (by norm_num) (by positivity) hpow_le
    linarith
  have hpoly : 1 / ((m + 1 : ℕ) : ℝ) ^ 3 < (3 / 4 : ℝ) / (4 * (n : ℝ)) := by
    have hn_pos : (0 : ℝ) < (n : ℝ) := by
      exact_mod_cast (by dsimp only [n, nFn]; positivity : 0 < n)
    rw [div_lt_div_iff₀ (by positivity) (by positivity)]
    have hnat : 16 * n < 3 * (m + 1) ^ 3 := by
      dsimp only [n, nFn]
      nlinarith
    have hr : (16 : ℝ) * (n : ℝ) < 3 * ((m + 1 : ℕ) : ℝ) ^ 3 := by exact_mod_cast hnat
    linarith
  linarith

/-- **Theorem (`t:char-owf`, `main.tex:383`)**:
Characterization of the non-existence of infinitely-often one-way functions via optimal
compression `H(D_n) + O(log n)` and non-trivial compression to `n - 3` for polynomial-time
samplable distributions with entropy at most `n^ε` (`0 < ε < 1`). -/
theorem thm_charOWF :
    List.TFAE
      [ ¬ ∃ F : List Bool → List Bool, IOOneWay F
      , ∀ {D : ℕ → PMF (List Bool)} {ℓ : ℕ → ℕ},
          ComputableInPolyTime ℓ encUnary encUnary → PolySamplable D ℓ →
          ∃ C : ℕ, RandomizedCompressesAE D
            (fun n => listEntropy (ℓ n) (D n) + (C : ℝ) * (Real.logb 2 ((n + 2 : ℕ) : ℝ) + 1))
            (fun n => 1 / (2 : ℝ) ^ n)
      , ∀ ε : ℝ, 0 < ε → ε < 1 → ∀ {D : ℕ → PMF (List Bool)},
          PolySamplable D id →
          (∀ n, listEntropy n (D n) ≤ (n : ℝ) ^ ε) →
          RandomizedCompressesAE D (fun n => (n : ℝ) - 3) (fun n => 1 / (2 : ℝ) ^ n) ] := by
  tfae_have 1 → 2 := fun h1 _ _ hℓ hD => charOWF_one_to_two h1 hℓ hD
  tfae_have 2 → 3 := charOWF_two_to_three
  tfae_have 3 → 1 := charOWF_three_to_one
  tfae_finish

end Papers.arxiv_2409_12744
