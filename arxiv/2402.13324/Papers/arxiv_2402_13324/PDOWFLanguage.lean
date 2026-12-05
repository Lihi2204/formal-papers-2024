module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Samuel Bouaziz--Ermann, Garazi Muguruza,
   "Quantum Pseudorandomness Cannot Be Shrunk In a Black-Box Way", arXiv:2402.13324,
   https://arxiv.org/abs/2402.13324. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2402_13324.Defs

import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Basic
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.BitString
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.List
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Membership
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat
import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Decoder.Basic
import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Pair
import CslibFrontier.Computability.Machines.Turing.MultiTape.Internal.EqualityPrimitives
import Mathlib.Analysis.Complex.ExponentialBounds
import Papers.arxiv_2402_13324.Combinators
import Papers.arxiv_2402_13324.CombinatorsRep

/-!
# Preimage Promise Language `ℒ`: Lemma `lemma:linqma` and Algorithm 2 Counterexample

Formalizes Lemma `lemma:linqma` (`main.tex:388-441`) for the original fixed-threshold preimage
promise language `ℒ` (`eq:langyes`–`eq:langno`), together with a concrete Case-1 counterexample
to Algorithm 2 / `eq:algo` (`main.tex:475-501`) showing that off-promise queries in `ℒ_⊥` allow
even a zero-error `PromiseBQP` decider to steer Algorithm 2 to a zero-probability preimage.

## Main definitions

* `pushforwardPromise`: pushes a `PromiseProblem α` forward along an injective encoding to
  `PromiseProblem (List Bool)`.
* `fairCoinQPT`, `counterexampleOWF`, `counterexampleDecider`: concrete genuine QPT algorithms
  witnessing the off-promise failure of Algorithm 2 on `ℒ`.

## Main results

* `preimageLanguage_mem_promiseQMA`: **Lemma `lemma:linqma`** (`ℒ ∈ PromiseQMA^O`).
* `algorithm2_offPromise_counterexample`: for every `λ ≥ 2`, `counterexampleDecider` decides `ℒ`
  with zero error, yet Algorithm 2 queries off-promise `ℒ_⊥` and outputs `[false, true]` whose
  output probability for `[true]` is `0`.
-/

open Cslib Cslib.Complexity Cslib.Crypto Cslib.Quantum Turing.MultiTapeTM
open scoped NNReal ENNReal

public section

namespace Papers.arxiv_2402_13324

/-! ### Encoding pushforward and decoding helpers -/

/-- Push a promise problem `Q : PromiseProblem α` forward along an injective encoding
`enc : α ↪ List Bool` to a binary promise problem on `List Bool`. -/
def pushforwardPromise {α : Type} (enc : α ↪ List Bool) (Q : PromiseProblem α) :
    PromiseProblem (List Bool) where
  yes := enc '' Q.yes
  no := enc '' Q.no
  disjoint := by
    rw [Set.disjoint_left]
    rintro _ ⟨a, ha, rfl⟩ ⟨b, hb, hab⟩
    have hEq : a = b := enc.injective hab.symm
    subst hEq
    exact Set.disjoint_left.mp Q.disjoint ha hb

theorem pushforwardPromise_mem_promiseQMAOracle_iff (O : QuantumOracle) {α : Type}
    (enc : α ↪ List Bool) (Q : PromiseProblem α) :
    pushforwardPromise enc Q ∈ PromiseQMAOracle O encBits ↔ Q ∈ PromiseQMAOracle O enc := by
  rw [mem_promiseQMAOracle_iff, mem_promiseQMAOracle_iff]
  constructor
  · rintro ⟨V, hV⟩
    refine ⟨V, fun a => ⟨fun ha => ?_, fun ha => ?_⟩⟩
    · exact (hV (enc a)).1 ⟨a, ha, rfl⟩
    · exact (hV (enc a)).2 ⟨a, ha, rfl⟩
  · rintro ⟨V, hV⟩
    refine ⟨V, fun s => ⟨?_, ?_⟩⟩
    · rintro ⟨a, ha, rfl⟩; exact (hV a).1 ha
    · rintro ⟨a, ha, rfl⟩; exact (hV a).2 ha

theorem pushforwardPromise_mem_promiseBQPOracle_iff (O : QuantumOracle) {α : Type}
    (enc : α ↪ List Bool) (Q : PromiseProblem α) :
    pushforwardPromise enc Q ∈ PromiseBQPOracle O encBits ↔ Q ∈ PromiseBQPOracle O enc := by
  rw [mem_promiseBQPOracle_iff, mem_promiseBQPOracle_iff]
  constructor
  · rintro ⟨A, hq, hA⟩
    refine ⟨A, hq, fun a => ⟨fun ha => ?_, fun ha => ?_⟩⟩
    · exact (hA (enc a)).1 ⟨a, ha, rfl⟩
    · exact (hA (enc a)).2 ⟨a, ha, rfl⟩
  · rintro ⟨A, hq, hA⟩
    refine ⟨A, hq, fun s => ⟨?_, ?_⟩⟩
    · rintro ⟨a, ha, rfl⟩; exact (hA a).1 ha
    · rintro ⟨a, ha, rfl⟩; exact (hA a).2 ha

theorem negligible_eventually_le_inv_pow {ε : ℕ → ℝ≥0} (hε : Negligible ε) (d : ℕ) :
    ∀ᶠ lam : ℕ in Filter.atTop, (ε lam : ℝ) ≤ 1 / (lam : ℝ) ^ d := by
  have hten := hε d
  have hev := hten.eventually (Iio_mem_nhds (zero_lt_one : (0 : ℝ≥0) < 1))
  filter_upwards [hev, Filter.eventually_ge_atTop 1] with lam hlt hlam1
  have hlam_pos : (0 : ℝ) < lam := by exact_mod_cast hlam1
  have hpow_pos : (0 : ℝ) < (lam : ℝ) ^ d := pow_pos hlam_pos d
  have hreal : (lam : ℝ) ^ d * (ε lam : ℝ) < 1 := by
    exact_mod_cast hlt
  rw [le_div_iff₀' hpow_pos]
  exact hreal.le

private def decPreimage : Decoder encPreimageInstance :=
  Decoder.pair Decoder.unary (Decoder.pair Decoder.bits Decoder.bits)

private def decLamY : Decoder (encPair encUnary encBits) :=
  Decoder.pair Decoder.unary Decoder.bits

private def decBitsPair : Decoder (encPair encBits encBits) :=
  Decoder.pair Decoder.bits Decoder.bits

private theorem fst_le_length_encPreimage (p : PreimageInstance) :
    p.1 ≤ (encPreimageInstance p).length := by
  rw [length_encPair]
  have h1 : (encUnary p.1).length = p.1 := List.length_replicate
  omega

private theorem fst_le_length_encLamY (lam : ℕ) (y : List Bool) :
    lam ≤ (encPair encUnary encBits (lam, y)).length := by
  rw [length_encPair]
  dsimp only
  have h1 : (encUnary lam).length = lam := List.length_replicate
  omega

private theorem length_encPair_bits_ge_fst (a b : List Bool) :
    a.length ≤ (encPair encBits encBits (a, b)).length := by
  rw [length_encPair]
  simp only [encBits_apply]
  omega

private theorem computableInPolyTime_isPrefix {γ : Type} {encIn : γ ↪ List Bool}
    {pre word : γ → List Bool}
    (hpre : ComputableInPolyTime pre encIn encBits)
    (hword : ComputableInPolyTime word encIn encBits) :
    ComputableInPolyTime (fun a => decide (pre a <+: word a)) encIn encBool := by
  have hlen : ComputableInPolyTime (fun a => decide ((pre a).length ≤ (word a).length))
      encIn encBool := by fun_prop
  have htake : ComputableInPolyTime (fun a => (word a).take (pre a).length) encIn encBits :=
    ComputableInPolyTime.bitsTakeWithInput hword (by fun_prop)
  have heq : ComputableInPolyTime (fun a => decide ((word a).take (pre a).length = pre a))
      encIn encBool :=
    ComputableInPolyTime.decide_eq' htake hpre
  have hand : ComputableInPolyTime
      (fun a => decide ((pre a).length ≤ (word a).length) &&
        decide ((word a).take (pre a).length = pre a)) encIn encBool := by fun_prop
  refine hand.of_enc_eq fun a => ?_
  congr 1
  rw [Bool.eq_iff_iff]
  simp only [Bool.and_eq_true, decide_eq_true_eq]
  constructor
  · intro h
    exact ⟨List.IsPrefix.length_le h, (List.prefix_iff_eq_take.mp h).symm⟩
  · rintro ⟨_, h⟩
    rw [← h]
    exact List.take_prefix _ _

private theorem computableInPolyTime_encLamY {γ : Type} {encIn : γ ↪ List Bool}
    {lam : γ → ℕ} {x : γ → List Bool}
    (hlam : ComputableInPolyTime lam encIn encUnary)
    (hx : ComputableInPolyTime x encIn encBits) :
    ComputableInPolyTime (fun a => encPair encUnary encBits (lam a, x a)) encIn encBits :=
  (ComputableInPolyTime.of_eq (encIn := encPair encUnary encBits) (encOut := encBits)
    (f := fun p => encPair encUnary encBits p) fun _ => rfl).comp (hlam.prod hx)

private theorem pmf_map_congr_support {α β : Type*} (p : PMF α) {f g : α → β}
    (h : ∀ a ∈ p.support, f a = g a) : p.map f = p.map g := by
  ext b
  rw [PMF.map_apply, PMF.map_apply]
  refine tsum_congr fun a => ?_
  by_cases ha : a ∈ p.support
  · rw [h a ha]
  · rw [PMF.mem_support_iff, not_not] at ha
    simp [ha]

private theorem iidListPMF_take {α : Type*} (p : PMF α) :
    ∀ {k R : ℕ}, k ≤ R → (iidListPMF p R).map (List.take k) = iidListPMF p k
  | k, R, hk => by
    classical
    induction R with
    | zero =>
      have hk0 : k = 0 := Nat.le_zero.mp hk
      subst hk0
      have hmap_id : (iidListPMF p 0).map (List.take 0) = (iidListPMF p 0).map id := by
        refine pmf_map_congr_support _ fun xs hxs => ?_
        have hlen := length_of_mem_support_iidListPMF p hxs
        simp [List.take_of_length_le hlen.le]
      rw [hmap_id, PMF.map_id]
    | succ r ih =>
      by_cases hkr : k ≤ r
      · have hstep : (iidListPMF p (r + 1)).map (List.take k) =
            (iidListPMF p r).map (List.take k) := by
          ext l
          calc (iidListPMF p (r + 1)).map (List.take k) l
              = ∑' xs, iidListPMF p (r + 1) xs * (if l = xs.take k then 1 else 0) := by
                  rw [PMF.map_apply]; exact tsum_congr fun xs => by split_ifs <;> simp
            _ = ∑' xs, iidListPMF p r xs *
                  ∑' y, p y * (if l = (xs ++ [y]).take k then 1 else 0) :=
                  tsum_iidListPMF_mul p _ (r + 1)
            _ = ∑' xs, iidListPMF p r xs * (if l = xs.take k then 1 else 0) := by
                  refine tsum_congr fun xs => ?_
                  by_cases hmem : xs ∈ (iidListPMF p r).support
                  · have hlen : xs.length = r := length_of_mem_support_iidListPMF p hmem
                    have htk : ∀ y, (xs ++ [y]).take k = xs.take k := fun y =>
                      List.take_append_of_le_length (by omega)
                    simp_rw [htk]
                    rw [ENNReal.tsum_mul_right, PMF.tsum_coe, one_mul]
                  · rw [PMF.mem_support_iff, not_not] at hmem
                    simp [hmem]
            _ = (iidListPMF p r).map (List.take k) l := by
                  rw [PMF.map_apply]; exact tsum_congr fun xs => by split_ifs <;> simp
        rw [hstep, ih hkr]
      · have heq : k = r + 1 := by omega
        subst heq
        have hmap_id : (iidListPMF p (r + 1)).map (List.take (r + 1)) =
            (iidListPMF p (r + 1)).map id := by
          refine pmf_map_congr_support _ fun xs hxs => ?_
          have hlen := length_of_mem_support_iidListPMF p hxs
          simp [List.take_of_length_le hlen.le]
        rw [hmap_id, PMF.map_id]

private theorem iidListPMF_all_eq_pow {α : Type*} [DecidableEq α] (p : PMF α) (y : α)
    {k R : ℕ} (hk : k ≤ R) :
    ((iidListPMF p R).map (fun xs => (xs.take k).all (fun z => decide (z = y))) true).toReal =
      (p y).toReal ^ k := by
  have hcomp : (iidListPMF p R).map (fun xs => (xs.take k).all (fun z => decide (z = y))) =
      ((iidListPMF p R).map (List.take k)).map (fun xs => xs.all (fun z => decide (z = y))) := by
    rw [PMF.map_comp]; rfl
  rw [hcomp, iidListPMF_take p hk]
  have hpow : ∀ m : ℕ,
      ((iidListPMF p m).map (fun xs => xs.all (fun z => decide (z = y))) true) = (p y) ^ m := by
    intro m
    induction m with
    | zero =>
      calc ((iidListPMF p 0).map (fun xs => xs.all (fun z => decide (z = y))) true)
          = ∑' xs, iidListPMF p 0 xs *
              (if true = xs.all (fun z => decide (z = y)) then 1 else 0) := by
              rw [PMF.map_apply]; exact tsum_congr fun xs => by split_ifs <;> simp
        _ = (if true = ([] : List α).all (fun z => decide (z = y)) then 1 else 0) :=
              tsum_iidListPMF_mul p _ 0
        _ = (p y) ^ 0 := by simp
    | succ m ih =>
      have hinner : ∀ xs : List α,
          ∑' z, p z * (if true = (xs ++ [z]).all (fun w => decide (w = y)) then 1 else 0) =
            (if true = xs.all (fun w => decide (w = y)) then 1 else 0) * p y := fun xs => by
        cases hall : xs.all (fun w => decide (w = y))
        · simp [List.all_append, hall]
        · simp only [List.all_append, hall, Bool.true_and, List.all_cons, List.all_nil,
            Bool.and_true, ↓reduceIte, one_mul]
          rw [tsum_eq_single y]
          · simp
          · intro z hz; simp [hz]
      calc ((iidListPMF p (m + 1)).map (fun xs => xs.all (fun z => decide (z = y))) true)
          = ∑' xs, iidListPMF p (m + 1) xs *
              (if true = xs.all (fun z => decide (z = y)) then 1 else 0) := by
              rw [PMF.map_apply]; exact tsum_congr fun xs => by split_ifs <;> simp
        _ = ∑' xs, iidListPMF p m xs *
              ∑' z, p z * (if true = (xs ++ [z]).all (fun w => decide (w = y)) then 1 else 0) :=
              tsum_iidListPMF_mul p _ (m + 1)
        _ = (∑' xs, iidListPMF p m xs *
              (if true = xs.all (fun w => decide (w = y)) then 1 else 0)) * p y := by
              simp_rw [hinner, ← mul_assoc]
              rw [ENNReal.tsum_mul_right]
        _ = (iidListPMF p m).map (fun xs => xs.all (fun w => decide (w = y))) true * p y := by
              rw [PMF.map_apply]
              congr 1
              exact tsum_congr fun xs => by split_ifs <;> simp
        _ = (p y) ^ (m + 1) := by rw [ih, pow_succ]
  rw [hpow k, ENNReal.toReal_pow]

/-! ### Lemma `lemma:linqma`: `ℒ ∈ PromiseQMA^O` (`main.tex:388-441`) -/

private theorem one_sub_inv_sq_pow_two_mul_ge {lam : ℕ} (hlam : 6 ≤ lam) :
    (2 / 3 : ℝ) ≤ (1 - 1 / (lam : ℝ) ^ 2) ^ (2 * lam) := by
  have hlamR : (6 : ℝ) ≤ lam := by exact_mod_cast hlam
  have hlam_pos : (0 : ℝ) < lam := by linarith
  have hneg : (-2 : ℝ) ≤ -(1 / (lam : ℝ) ^ 2) := by
    have h1 : (1 : ℝ) ≤ (lam : ℝ) ^ 2 := by nlinarith
    have h2 : 1 / (lam : ℝ) ^ 2 ≤ 1 := div_le_one_of_le₀ h1 (by positivity)
    linarith
  have hbern := one_add_mul_le_pow hneg (2 * lam)
  have hsimp : (1 + -(1 / (lam : ℝ) ^ 2)) ^ (2 * lam) =
      (1 - 1 / (lam : ℝ) ^ 2) ^ (2 * lam) := by ring
  rw [hsimp] at hbern
  have hlin : (2 / 3 : ℝ) ≤ 1 + (2 * lam : ℕ) * -(1 / (lam : ℝ) ^ 2) := by
    have hmul : ((2 * lam : ℕ) : ℝ) * (1 / (lam : ℝ) ^ 2) = 2 / (lam : ℝ) := by
      push_cast
      field_simp [hlam_pos.ne']
    have hdiv : 2 / (lam : ℝ) ≤ 1 / 3 := by
      rw [div_le_div_iff₀ hlam_pos (by norm_num : (0 : ℝ) < 3)]
      linarith
    linarith
  linarith

private theorem one_sub_inv_pow_two_mul_le {lam : ℕ} (hlam : 1 ≤ lam) :
    (1 - 1 / (lam : ℝ)) ^ (2 * lam) ≤ (1 / 3 : ℝ) := by
  have hlam_pos : (0 : ℝ) < lam := by exact_mod_cast hlam
  have hnonneg : 0 ≤ 1 - 1 / (lam : ℝ) := by
    have : 1 / (lam : ℝ) ≤ 1 := div_le_one_of_le₀ (by exact_mod_cast hlam) hlam_pos.le
    linarith
  have hexp1 : 1 - 1 / (lam : ℝ) ≤ Real.exp (-(1 / (lam : ℝ))) := by
    linarith [Real.add_one_le_exp (-(1 / (lam : ℝ)))]
  have hpow : (1 - 1 / (lam : ℝ)) ^ (2 * lam) ≤
      (Real.exp (-(1 / (lam : ℝ)))) ^ (2 * lam) :=
    pow_le_pow_left₀ hnonneg hexp1 _
  have hpow_exp : (Real.exp (-(1 / (lam : ℝ)))) ^ (2 * lam) = Real.exp (-2) := by
    rw [← Real.exp_nat_mul]
    congr 1
    push_cast
    field_simp [hlam_pos.ne']
  have hexp_le : Real.exp (-2 : ℝ) ≤ 1 / 3 := by
    rw [Real.exp_neg, one_div, inv_le_inv₀ (Real.exp_pos 2) (by norm_num : (0 : ℝ) < 3)]
    have h2 := Real.sum_le_exp_of_nonneg (by norm_num : (0 : ℝ) ≤ 2) 3
    simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, Nat.factorial] at h2
    norm_num at h2 ⊢
    linarith
  linarith

private theorem exists_smallYes_list (O : QuantumOracle) (m ℓ : ℕ → ℕ) (F : QPTAlgorithm)
    (ε : ℕ → ℝ≥0) (lam₀ : ℕ) :
    ∃ smallYes : List (List Bool),
      ∀ p : PreimageInstance, p.1 < lam₀ →
        (encPreimageInstance p ∈ smallYes ↔ p ∈ (preimageLanguage O m ℓ F ε).yes) := by
  classical
  let allUpTo : ℕ → Finset (List Bool) := fun B =>
    (Finset.range (B + 1)).biUnion fun k =>
      Finset.univ.image (fun v : Fin k → Bool => List.ofFn v)
  have hmem_allUpTo : ∀ {B : ℕ} {l : List Bool}, l.length ≤ B → l ∈ allUpTo B := by
    intro B l hl
    simp only [allUpTo, Finset.mem_biUnion, Finset.mem_range, Finset.mem_image, Finset.mem_univ,
      true_and]
    refine ⟨l.length, Nat.lt_succ_of_le hl, fun i => l[i.val], ?_⟩
    apply List.ext_getElem <;> simp
  let S : Finset PreimageInstance :=
    (Finset.range lam₀).biUnion fun lam =>
      (allUpTo (m lam)).biUnion fun x' =>
        (allUpTo (ℓ lam)).image fun y => (lam, x', y)
  let Y := (S.filter fun p => p ∈ (preimageLanguage O m ℓ F ε).yes).image encPreimageInstance
  refine ⟨Y.toList, fun p hp => ?_⟩
  simp only [Y, Finset.mem_toList, Finset.mem_image, Finset.mem_filter]
  constructor
  · rintro ⟨q, ⟨_, hqyes⟩, hqeq⟩
    have := encPreimageInstance.injective hqeq
    subst this
    exact hqyes
  · intro hpyes
    refine ⟨p, ⟨?_, hpyes⟩, rfl⟩
    rw [mem_preimageLanguage_yes] at hpyes
    rcases hpyes with ⟨_, _, hylen, x, hpre, _⟩
    have hx'len : p.2.1.length ≤ m p.1 := by
      have := hpre.length_le
      simpa using this
    simp only [S, Finset.mem_biUnion, Finset.mem_range, Finset.mem_image]
    exact ⟨p.1, hp, p.2.1, hmem_allUpTo hx'len, p.2.2, hmem_allUpTo hylen.le, rfl⟩

/-- **Lemma `lemma:linqma` (`main.tex:388-441`)**: for any PD-OWF `F` and negligible `ε`, the
original fixed-threshold preimage promise language `preimageLanguage O m ℓ F ε` belongs to
`PromiseQMAOracle O encPreimageInstance`. -/
theorem preimageLanguage_mem_promiseQMA (O : QuantumOracle) (m ℓ : ℕ → ℕ) (μ : ℕ → ℝ)
    (F : QPTAlgorithm) (hF : IsPDOWF O m ℓ μ F)
    (ε : ℕ → ℝ≥0) (hε : Negligible ε) :
    preimageLanguage O m ℓ F ε ∈ PromiseQMAOracle O encPreimageInstance := by
  have hev := negligible_eventually_le_inv_pow hε 2
  rw [Filter.eventually_atTop] at hev
  obtain ⟨N₀, hN₀⟩ := hev
  let lam₀ : ℕ := max 6 N₀
  obtain ⟨smallYes, hsmall⟩ := exists_smallYes_list O m ℓ F ε lam₀
  let mkQ : List Bool → List Bool := fun u =>
    let pair := decBitsPair.decode u
    let inst := decPreimage.decode pair.1
    encPair encUnary encBits (inst.1, pair.2.take (m inst.1))
  have hmkQ : ComputableInPolyTime mkQ encBits encBits := by
    have hdec2 : ComputableInPolyTime (fun u => (decBitsPair.decode u).2) encBits encBits := by
      fun_prop
    have hlam : ComputableInPolyTime (fun u => (decPreimage.decode (decBitsPair.decode u).1).1)
        encBits encUnary := by fun_prop
    have hm : ComputableInPolyTime (fun u => m (decPreimage.decode (decBitsPair.decode u).1).1)
        encBits encUnary := hF.polyTime_m.comp hlam
    have htake : ComputableInPolyTime
        (fun u => (decBitsPair.decode u).2.take (m (decPreimage.decode (decBitsPair.decode u).1).1))
        encBits encBits := ComputableInPolyTime.bitsTakeWithInput hdec2 hm
    exact computableInPolyTime_encLamY hlam htake
  let post : List Bool × List (List Bool) → List Bool := fun q =>
    let pair := decBitsPair.decode q.1
    let inst := decPreimage.decode pair.1
    let lam := inst.1
    let x' := inst.2.1
    let y := inst.2.2
    let x := pair.2.take (m lam)
    if lam < lam₀ then
      [decide (pair.1 ∈ smallYes)]
    else
      [decide (x' <+: x) && (q.2.take (2 * lam)).all (fun z => decide (z = y))]
  have hpost : ComputableInPolyTime post (encPair encBits (encList encBits)) encBits := by
    have hpair1 : ComputableInPolyTime
        (fun q : List Bool × List (List Bool) => (decBitsPair.decode q.1).1)
        (encPair encBits (encList encBits)) encBits := by fun_prop
    have hpair2 : ComputableInPolyTime
        (fun q : List Bool × List (List Bool) => (decBitsPair.decode q.1).2)
        (encPair encBits (encList encBits)) encBits := by fun_prop
    have hlam : ComputableInPolyTime
        (fun q : List Bool × List (List Bool) => (decPreimage.decode (decBitsPair.decode q.1).1).1)
        (encPair encBits (encList encBits)) encUnary := by fun_prop
    have hx' : ComputableInPolyTime
        (fun q : List Bool × List (List Bool) =>
          (decPreimage.decode (decBitsPair.decode q.1).1).2.1)
        (encPair encBits (encList encBits)) encBits := by fun_prop
    have hy : ComputableInPolyTime
        (fun q : List Bool × List (List Bool) =>
          (decPreimage.decode (decBitsPair.decode q.1).1).2.2)
        (encPair encBits (encList encBits)) encBits := by fun_prop
    have hx : ComputableInPolyTime
        (fun q : List Bool × List (List Bool) =>
          (decBitsPair.decode q.1).2.take (m (decPreimage.decode (decBitsPair.decode q.1).1).1))
        (encPair encBits (encList encBits)) encBits :=
      ComputableInPolyTime.bitsTakeWithInput hpair2 (hF.polyTime_m.comp hlam)
    have hsmall_pt : ComputableInPolyTime
        (fun q : List Bool × List (List Bool) => [decide ((decBitsPair.decode q.1).1 ∈ smallYes)])
        (encPair encBits (encList encBits)) encBits :=
      (ComputableInPolyTime.of_finite (fun b : Bool => [b])).comp
        (ComputableInPolyTime.decide_mem (ComputableInPolyTime.const smallYes) hpair1)
    have hpre_pt := computableInPolyTime_isPrefix hx' hx
    have htake_outs : ComputableInPolyTime
        (fun q : List Bool × List (List Bool) =>
          q.2.take (2 * (decPreimage.decode (decBitsPair.decode q.1).1).1))
        (encPair encBits (encList encBits)) (encList encBits) :=
      ComputableInPolyTime.listTakeWithInput (ComputableInPolyTime.snd _ _) (by fun_prop)
    have hall_pt : ComputableInPolyTime
        (fun q : List Bool × List (List Bool) =>
          (q.2.take (2 * (decPreimage.decode (decBitsPair.decode q.1).1).1)).all
            (fun z => decide (z = (decPreimage.decode (decBitsPair.decode q.1).1).2.2)))
        (encPair encBits (encList encBits)) encBool :=
      ComputableInPolyTime.allWith
        (ComputableInPolyTime.decide_eq' (ComputableInPolyTime.snd _ _)
          (ComputableInPolyTime.fst _ _))
        hy htake_outs
    have hbig_pt : ComputableInPolyTime
        (fun q : List Bool × List (List Bool) =>
          [decide ((decPreimage.decode (decBitsPair.decode q.1).1).2.1 <+:
              (decBitsPair.decode q.1).2.take
                (m (decPreimage.decode (decBitsPair.decode q.1).1).1)) &&
            (q.2.take (2 * (decPreimage.decode (decBitsPair.decode q.1).1).1)).all
              (fun z => decide (z = (decPreimage.decode (decBitsPair.decode q.1).1).2.2))])
        (encPair encBits (encList encBits)) encBits :=
      (ComputableInPolyTime.of_finite (fun b : Bool => [b])).comp (by fun_prop)
    exact ComputableInPolyTime.ite_decide (by fun_prop) hsmall_pt hbig_pt
  let R : ℕ → ℕ := fun N => 2 * N
  let L : ℕ → ℕ := fun N => 2 * N + 1 + maxUpTo m N
  have hR : ComputableInPolyTime R encUnary encUnary := by fun_prop
  have hm_max : ComputableInPolyTime (maxUpTo m) encUnary encUnary :=
    computableInPolyTime_maxUpTo hF.polyTime_m
  have hL : ComputableInPolyTime L encUnary encUnary := by fun_prop
  let B := repeatCall F R L mkQ post hR hL hmkQ hpost
  let V := measureInputThenRun (maxUpTo m) hm_max B
  rw [mem_promiseQMAOracle_iff]
  refine ⟨V, fun p => ?_⟩
  let encP := encPreimageInstance p
  let W := maxUpTo m encP.length
  have hqW : V.qWidth encP.length = W := measureInputThenRun_qWidth (maxUpTo m) hm_max B encP.length
  have hlam_le_enc : p.1 ≤ encP.length := fst_le_length_encPreimage p
  have hm_le_W : m p.1 ≤ W := le_maxUpTo m hlam_le_enc
  have hB_eval : ∀ w : Fin W → Bool,
      B.classicalAcceptProb O (encPair encBits encBits (encP, List.ofFn w)) =
        if p.1 < lam₀ then
          if encP ∈ smallYes then 1 else 0
        else
          if p.2.1 <+: (List.ofFn w).take (m p.1) then
            (owfOutputProb O F p.1 ((List.ofFn w).take (m p.1)) p.2.2) ^ (2 * p.1)
          else 0 := by
    intro w
    let u := encPair encBits encBits (encP, List.ofFn w)
    let x := (List.ofFn w).take (m p.1)
    have hdec_u : decBitsPair.decode u = (encP, List.ofFn w) :=
      decBitsPair.decode_enc (encP, List.ofFn w)
    have hdec_p : decPreimage.decode encP = p := decPreimage.decode_enc p
    have hlam_le_u : p.1 ≤ u.length := hlam_le_enc.trans (length_encPair_bits_ge_fst encP _)
    have hmk_eq : mkQ u = encPair encUnary encBits (p.1, x) := by
      simp only [mkQ, hdec_u, hdec_p, x]
    have hmk_len : (mkQ u).length ≤ L u.length := by
      rw [hmk_eq, length_encPair]
      have h1 : (encUnary p.1).length = p.1 := List.length_replicate
      have h2 : (encBits x).length = x.length := by simp
      have hxlen : x.length ≤ m p.1 := List.length_take_le _ _
      have hm_le_u : m p.1 ≤ maxUpTo m u.length := le_maxUpTo m hlam_le_u
      dsimp only [L]
      omega
    change B.classicalAcceptProb O u = _
    rw [QPTAlgorithm.classicalAcceptProb_eq,
      B.acceptProb_eq_outputPMF_headD O u (ket fun _ => false) (norm_ket _),
      ← QPTAlgorithm.classicalOutputPMF_eq]
    have hB_pmf := classicalOutputPMF_repeatCall F R L mkQ post hR hL hmkQ hpost O u hmk_len
    rw [hB_pmf, PMF.map_comp, hmk_eq, ← evalOWF_eq]
    by_cases hlt : p.1 < lam₀
    · rw [ite_eq_left hlt]
      have hpost_eq : ((fun l : List Bool => l.headD false) ∘ fun outs => post (u, outs)) =
          fun _ => decide (encP ∈ smallYes) := by
        funext outs
        simp only [Function.comp_apply, post, hdec_u, hdec_p, hlt, ↓reduceIte, List.headD_cons]
      rw [hpost_eq]
      by_cases hmem : encP ∈ smallYes
      · rw [ite_eq_left hmem]
        simp only [hmem, decide_true]
        rw [PMF.map_apply]
        simp
      · rw [ite_eq_right hmem]
        simp only [hmem, decide_false]
        rw [PMF.map_apply]
        simp
    · rw [ite_eq_right hlt]
      by_cases hpre : p.2.1 <+: x
      · rw [ite_eq_left hpre]
        have hpost_eq : ((fun l : List Bool => l.headD false) ∘ fun outs => post (u, outs)) =
            fun outs => (outs.take (2 * p.1)).all (fun z => decide (z = p.2.2)) := by
          funext outs
          simp only [Function.comp_apply, post, hdec_u, hdec_p, hlt, ↓reduceIte, x, hpre,
            decide_true, Bool.true_and, List.headD_cons]
        rw [hpost_eq, iidListPMF_all_eq_pow (evalOWF O F p.1 x) p.2.2 (by dsimp only [R]; omega),
          ← owfOutputProb_eq]
      · rw [ite_eq_right hpre]
        have hpost_eq : ((fun l : List Bool => l.headD false) ∘ fun outs => post (u, outs)) =
            fun _ => false := by
          funext outs
          simp only [Function.comp_apply, post, hdec_u, hdec_p, hlt, ↓reduceIte, x, hpre,
            decide_false, Bool.false_and, List.headD_cons]
        rw [hpost_eq, PMF.map_apply]
        simp
  constructor
  · intro hyes
    have hpyes := (mem_preimageLanguage_yes O m ℓ F ε p).mp hyes
    rcases hpyes with ⟨_, _, _, x, hpre, hprob⟩
    let w : Fin W → Bool := fun i => if h : i.val < m p.1 then x ⟨i.val, h⟩ else false
    have htake_w : (List.ofFn w).take (m p.1) = List.ofFn x := by
      apply List.ext_getElem
      · simp [hm_le_W]
      · intro i hi₁ hi₂
        simp only [List.length_ofFn] at hi₂
        simp [w, hi₂]
    refine ⟨castQubits hqW.symm (ket w), by rw [LinearIsometryEquiv.norm_map, norm_ket], ?_⟩
    have hV_eq := acceptProb_measureInputThenRun (maxUpTo m) hm_max B O encP (ket w)
    rw [hV_eq]
    have hsum_ket : (∑ v : Fin W → Bool, ‖(ket w).ofLp v‖ ^ 2 *
          B.classicalAcceptProb O (encPair encBits encBits (encP, List.ofFn v))) =
        B.classicalAcceptProb O (encPair encBits encBits (encP, List.ofFn w)) := by
      rw [Finset.sum_eq_single w]
      · simp
      · intro v _ hvw; simp [ket_apply, hvw]
      · simp
    rw [hsum_ket, hB_eval w, htake_w]
    by_cases hlt : p.1 < lam₀
    · rw [ite_eq_left hlt, ite_eq_left ((hsmall p hlt).mpr hyes)]
      norm_num
    · rw [ite_eq_right hlt, ite_eq_left hpre]
      have hge6 : 6 ≤ p.1 := le_trans (le_max_left 6 N₀) (Nat.le_of_not_lt hlt)
      have hgeN0 : N₀ ≤ p.1 := le_trans (le_max_right 6 N₀) (Nat.le_of_not_lt hlt)
      have hε_le : (ε p.1 : ℝ) ≤ 1 / (p.1 : ℝ) ^ 2 := hN₀ p.1 hgeN0
      have hbase_le : 1 - 1 / (p.1 : ℝ) ^ 2 ≤ owfOutputProb O F p.1 (List.ofFn x) p.2.2 := by
        linarith
      have hbase_nn : 0 ≤ 1 - 1 / (p.1 : ℝ) ^ 2 := by
        have h1 : (1 : ℝ) ≤ (p.1 : ℝ) ^ 2 := by
          have : (6 : ℝ) ≤ p.1 := by exact_mod_cast hge6
          nlinarith
        have h2 : 1 / (p.1 : ℝ) ^ 2 ≤ 1 := div_le_one_of_le₀ h1 (by positivity)
        linarith
      exact (one_sub_inv_sq_pow_two_mul_ge hge6).trans
        (pow_le_pow_left₀ hbase_nn hbase_le _)
  · intro hno ψ hψ
    have hpno := (mem_preimageLanguage_no O m ℓ F ε p).mp hno
    rcases hpno with ⟨hlam1, _, _, hxno⟩
    let ψW : Qubits W := castQubits hqW ψ
    have hψW_norm : ‖ψW‖ = 1 := by rw [LinearIsometryEquiv.norm_map, hψ]
    have hψ_back : ψ = castQubits hqW.symm ψW := by
      dsimp only [ψW]
      have hcancel : ∀ {a b : ℕ} (h : a = b) (v : Qubits a),
          castQubits h.symm (castQubits h v) = v := by
        rintro a _ rfl v; simp [castQubits_refl]
      exact (hcancel hqW ψ).symm
    rw [hψ_back, acceptProb_measureInputThenRun (maxUpTo m) hm_max B O encP ψW]
    have hpt : ∀ w : Fin W → Bool,
        B.classicalAcceptProb O (encPair encBits encBits (encP, List.ofFn w)) ≤ (1 / 3 : ℝ) := by
      intro w
      rw [hB_eval w]
      by_cases hlt : p.1 < lam₀
      · rw [ite_eq_left hlt]
        have hnotyes : p ∉ (preimageLanguage O m ℓ F ε).yes :=
          fun hy => Set.disjoint_left.mp (preimageLanguage O m ℓ F ε).disjoint hy hno
        have hnotmem : encP ∉ smallYes := fun hm => hnotyes ((hsmall p hlt).mp hm)
        rw [ite_eq_right hnotmem]
        norm_num
      · rw [ite_eq_right hlt]
        let x₀ : Fin (m p.1) → Bool := fun i => w ⟨i.val, lt_of_lt_of_le i.isLt hm_le_W⟩
        have htake_eq : (List.ofFn w).take (m p.1) = List.ofFn x₀ := by
          apply List.ext_getElem
          · simp [hm_le_W]
          · intro i hi₁ hi₂
            simp only [List.length_ofFn] at hi₂
            simp [x₀]
        rw [htake_eq]
        by_cases hpre : p.2.1 <+: List.ofFn x₀
        · rw [ite_eq_left hpre]
          rcases hxno x₀ with hnpre | hle
          · exact (hnpre hpre).elim
          · have hle' : owfOutputProb O F p.1 (List.ofFn x₀) p.2.2 ≤ 1 - 1 / (p.1 : ℝ) := by
              simpa [one_div] using hle
            exact (pow_le_pow_left₀ (owfOutputProb_nonneg _ _ _ _ _) hle' _).trans
              (one_sub_inv_pow_two_mul_le hlam1)
        · rw [ite_eq_right hpre]
          norm_num
    calc ∑ w : Fin W → Bool, ‖ψW.ofLp w‖ ^ 2 *
            B.classicalAcceptProb O (encPair encBits encBits (encP, List.ofFn w))
        ≤ ∑ w : Fin W → Bool, ‖ψW.ofLp w‖ ^ 2 * (1 / 3 : ℝ) :=
          Finset.sum_le_sum fun w _ =>
            mul_le_mul_of_nonneg_left (hpt w) (sq_nonneg _)
      _ = (∑ w : Fin W → Bool, ‖ψW.ofLp w‖ ^ 2) * (1 / 3 : ℝ) := by rw [← Finset.sum_mul]
      _ = 1 / 3 := by rw [← EuclideanSpace.norm_sq_eq, hψW_norm, one_pow, one_mul]

/-! ### Counterexample to Algorithm 2 / `eq:algo` on off-promise `ℒ_⊥` (`main.tex:475-501`) -/

/-- A 1-qubit fair quantum coin (`H` on wire `0`, then computational-basis measurement). -/
def fairCoinQPT : QPTAlgorithm where
  width _ := 1
  qWidth _ := 0
  steps _ := 2
  stepOp p := if p.2.length = 0 then .gate (false, true, 0, []) else .measure 0
  finish p := [p.2.getD 1 false]
  computableInPolyTime_width := ComputableInPolyTime.const 1
  computableInPolyTime_qWidth := ComputableInPolyTime.const 0
  computableInPolyTime_steps := ComputableInPolyTime.const 2
  computableInPolyTime_stepOp :=
    ComputableInPolyTime.ite_decide (by fun_prop)
      (ComputableInPolyTime.const (QOp.gate (false, true, 0, [])))
      (ComputableInPolyTime.const (QOp.measure 0))
  computableInPolyTime_finish :=
    (ComputableInPolyTime.of_finite (fun b : Bool => [b])).comp
      (ComputableInPolyTime.bitsGetDWithInput (ComputableInPolyTime.snd _ _)
        (ComputableInPolyTime.const 1) false)
  qWidth_le_width _ := Nat.zero_le _

private theorem classicalOutputPMF_fairCoinQPT (O : QuantumOracle) (b : Bool) :
    fairCoinQPT.classicalOutputPMF O [] [b] = ENNReal.ofReal (1 / 2) := by
  have hsum : fairCoinQPT.classicalOutputPMF O [] [b] =
      ∑' z, fairCoinQPT.classicalOutputPMF O [] z * (if z = [b] then 1 else 0) := by
    rw [tsum_eq_single [b]]; · simp
    · intro z hz; simp [hz]
  rw [hsum, tsum_classicalOutputPMF_mul]
  have hbr : ∀ h : Fin 2 → Bool,
      fairCoinQPT.evalBranch O [] (ket fun _ => false) 2 h =
        if h 0 = false then
          ((Real.sqrt 2 : ℂ)⁻¹) • ket (fun _ => h 1)
        else 0 := fun h => by
    rw [runSteps_evalBranch, initState_ket_false fairCoinQPT [].length]
    change runSteps O 1 (fun l => fairCoinQPT.stepOp ([], l)) (ket fun _ => false) 2 h = _
    rw [runSteps_succ, runSteps_succ, runSteps_zero]
    have h0 : fairCoinQPT.stepOp ([], List.ofFn
        (fun i : Fin 0 => (fun j : Fin 1 => h j.castSucc) i.castSucc)) =
        .gate (false, true, 0, []) := rfl
    have h1 : fairCoinQPT.stepOp ([], List.ofFn (fun i : Fin 1 => h i.castSucc)) = .measure 0 := rfl
    rw [h0, h1, QPTAlgorithm.stepBranch_gate, applyPhaseGate_hadamard_ket (by omega : 0 < 1)]
    have h0eq : h (Fin.last 0).castSucc = h 0 := rfl
    have h1eq : h (Fin.last 1) = h 1 := rfl
    rw [h0eq, h1eq]
    by_cases hh0 : h 0 = false
    · rw [ite_eq_left hh0, ite_eq_left hh0, QPTAlgorithm.stepBranch_measure]
      have hupd : ∀ c : Bool, Function.update (fun _ : Fin 1 => false) ⟨0, by omega⟩ c =
          fun _ => c := fun c => by funext j; fin_cases j; simp
      rw [hupd false, hupd true]
      simp only [map_smul, map_add]
      cases hh1 : h 1
      · simp [projectWire_ket (by omega : 0 < 1)]; rfl
      · simp [projectWire_ket (by omega : 0 < 1)]; rfl
    · rw [ite_eq_right hh0, ite_eq_right hh0, QPTAlgorithm.stepBranch_zero]; rfl
  have hnorm_sq : ∀ h : Fin 2 → Bool,
      ‖fairCoinQPT.evalBranch O [] (ket fun _ => false) 2 h‖ ^ 2 =
        if h 0 = false then (1 / 2 : ℝ) else 0 := fun h => by
    rw [hbr h]
    by_cases hh0 : h 0 = false
    · rw [ite_eq_left hh0, ite_eq_left hh0, norm_smul, norm_ket, mul_one, norm_inv,
        Complex.norm_real, Real.norm_of_nonneg (Real.sqrt_nonneg 2), inv_pow,
        Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2), one_div]
    · rw [ite_eq_right hh0, ite_eq_right hh0]; simp
  let e2 : Bool × Bool ≃ (Fin 2 → Bool) :=
    { toFun := fun p i => if i = 0 then p.1 else p.2
      invFun := fun h => (h 0, h 1)
      left_inv := fun ⟨a, b⟩ => by simp
      right_inv := fun h => by funext i; fin_cases i <;> simp }
  have hget : ∀ a c : Bool, (List.ofFn (e2 (a, c))).getD 1 false = c := fun a c => by
    simp [e2, List.ofFn_succ]
  have htarget :
      (∑ h : Fin 2 → Bool,
        ENNReal.ofReal (‖fairCoinQPT.evalBranch O [] (ket fun _ => false) 2 h‖ ^ 2) *
          (if [(List.ofFn h).getD 1 false] = [b] then 1 else 0)) = ENNReal.ofReal (1 / 2) := by
    rw [← e2.sum_comp, Fintype.sum_prod_type]
    simp_rw [hnorm_sq, hget]
    rw [Fintype.sum_bool, Fintype.sum_bool, Fintype.sum_bool]
    cases b <;> simp [e2]
  exact htarget

private def counterexamplePost : List Bool × List (List Bool) → List Bool := fun q =>
  let p := decLamY.decode q.1
  if p.2 = [false, false] then
    [!(q.2.take (p.1 + 1)).all (fun o => decide (o = [false]))]
  else if p.2 = [false, true] then
    [false]
  else
    [true]

private theorem computableInPolyTime_counterexamplePost :
    ComputableInPolyTime counterexamplePost (encPair encBits (encList encBits)) encBits := by
  unfold counterexamplePost
  have hlam : ComputableInPolyTime
      (fun q : List Bool × List (List Bool) => (decLamY.decode q.1).1)
      (encPair encBits (encList encBits)) encUnary := by fun_prop
  have hx : ComputableInPolyTime
      (fun q : List Bool × List (List Bool) => (decLamY.decode q.1).2)
      (encPair encBits (encList encBits)) encBits := by fun_prop
  have htake : ComputableInPolyTime
      (fun q : List Bool × List (List Bool) => q.2.take ((decLamY.decode q.1).1 + 1))
      (encPair encBits (encList encBits)) (encList encBits) :=
    ComputableInPolyTime.listTakeWithInput (ComputableInPolyTime.snd _ _) (by fun_prop)
  have hall : ComputableInPolyTime
      (fun q : List Bool × List (List Bool) =>
        (q.2.take ((decLamY.decode q.1).1 + 1)).all (fun o => decide (o = [false])))
      (encPair encBits (encList encBits)) encBool :=
    ComputableInPolyTime.allWithInput htake
      (ComputableInPolyTime.decide_eq' (ComputableInPolyTime.snd _ _)
        (ComputableInPolyTime.const [false]))
  have hb1 : ComputableInPolyTime
      (fun q : List Bool × List (List Bool) =>
        [!(q.2.take ((decLamY.decode q.1).1 + 1)).all (fun o => decide (o = [false]))])
      (encPair encBits (encList encBits)) encBits :=
    (ComputableInPolyTime.of_finite (fun b : Bool => [!b])).comp hall
  refine ComputableInPolyTime.ite_decide
    (ComputableInPolyTime.decide_eq' hx (ComputableInPolyTime.const [false, false])) hb1 ?_
  exact ComputableInPolyTime.ite_decide
    (ComputableInPolyTime.decide_eq' hx (ComputableInPolyTime.const [false, true]))
    (ComputableInPolyTime.const [false]) (ComputableInPolyTime.const [true])

/-- Genuine `QPTAlgorithm` `F` on `m(λ) = 2`, `ℓ(λ) = 1`, `O = trivialOracle` whose output
distribution on `[false, false]` outputs `[true]` with probability `1 - 2^{-(λ+1)} ∈ (1 - 1/λ, 1)`
for every `λ ≥ 1`, while `[false, true]` outputs `[false]` w.p. `1` and `[true, _]` outputs `[true]`
w.p. `1`. -/
def counterexampleOWF : QPTAlgorithm :=
  repeatCall fairCoinQPT (fun N => N + 1) (fun _ => 0) (fun _ => []) counterexamplePost
    (by fun_prop) (ComputableInPolyTime.const 0) (ComputableInPolyTime.const [])
    computableInPolyTime_counterexamplePost

private theorem owfOutputProb_counterexampleOWF_ff (lam : ℕ) :
    owfOutputProb trivialOracle counterexampleOWF lam [false, false] [true] =
      1 - (1 / 2 : ℝ) ^ (lam + 1) := by
  let u := encPair encUnary encBits (lam, [false, false])
  have hdec : decLamY.decode u = (lam, [false, false]) := decLamY.decode_enc _
  have hpmf := classicalOutputPMF_repeatCall fairCoinQPT (fun N => N + 1) (fun _ => 0)
    (fun _ => []) counterexamplePost (by fun_prop) (ComputableInPolyTime.const 0)
    (ComputableInPolyTime.const []) computableInPolyTime_counterexamplePost trivialOracle u le_rfl
  rw [owfOutputProb_eq, evalOWF_eq]
  change (counterexampleOWF.classicalOutputPMF trivialOracle u [true]).toReal = _
  rw [show counterexampleOWF.classicalOutputPMF trivialOracle u = _ from hpmf]
  have hfn : (fun outs => counterexamplePost (u, outs)) =
      (fun b : Bool => [!b]) ∘
        (fun outs => (outs.take (lam + 1)).all (fun o => decide (o = [false]))) := by
    funext outs; simp [counterexamplePost, hdec]
  rw [hfn, ← PMF.map_comp]
  set p := (iidListPMF (fairCoinQPT.classicalOutputPMF trivialOracle []) (u.length + 1)).map
    (fun outs => (outs.take (lam + 1)).all (fun o => decide (o = [false])))
  have hp_true : (p true).toReal = (1 / 2 : ℝ) ^ (lam + 1) := by
    have hle : lam + 1 ≤ u.length + 1 := Nat.succ_le_succ (fst_le_length_encLamY lam _)
    rw [iidListPMF_all_eq_pow _ [false] hle, classicalOutputPMF_fairCoinQPT,
      ENNReal.toReal_ofReal (by norm_num)]
  have hmap_true : (p.map (fun b => [!b])) [true] = p false := by
    rw [PMF.map_apply, tsum_eq_single false]
    · simp
    · intro b hb; cases b <;> simp at hb ⊢
  rw [hmap_true]
  have hsum1 : p true + p false = 1 := by
    have := p.tsum_coe
    rw [tsum_fintype, Fintype.sum_bool] at this
    exact this
  have hreal : (p true).toReal + (p false).toReal = 1 := by
    rw [← ENNReal.toReal_add (PMF.apply_ne_top _ _) (PMF.apply_ne_top _ _), hsum1,
      ENNReal.toReal_one]
  linarith

private theorem owfOutputProb_counterexampleOWF_ft (lam : ℕ) :
    owfOutputProb trivialOracle counterexampleOWF lam [false, true] [true] = 0 := by
  let u := encPair encUnary encBits (lam, [false, true])
  have hdec : decLamY.decode u = (lam, [false, true]) := decLamY.decode_enc _
  have hpmf := classicalOutputPMF_repeatCall fairCoinQPT (fun N => N + 1) (fun _ => 0)
    (fun _ => []) counterexamplePost (by fun_prop) (ComputableInPolyTime.const 0)
    (ComputableInPolyTime.const []) computableInPolyTime_counterexamplePost trivialOracle u le_rfl
  rw [owfOutputProb_eq, evalOWF_eq]
  change (counterexampleOWF.classicalOutputPMF trivialOracle u [true]).toReal = 0
  rw [show counterexampleOWF.classicalOutputPMF trivialOracle u = _ from hpmf, PMF.map_apply]
  have h0 : ∀ outs : List (List Bool), ([true] : List Bool) ≠ counterexamplePost (u, outs) :=
    fun outs => by simp [counterexamplePost, hdec]
  simp [h0]

private theorem owfOutputProb_counterexampleOWF_ft_false (lam : ℕ) :
    owfOutputProb trivialOracle counterexampleOWF lam [false, true] [false] = 1 := by
  let u := encPair encUnary encBits (lam, [false, true])
  have hdec : decLamY.decode u = (lam, [false, true]) := decLamY.decode_enc _
  have hpmf := classicalOutputPMF_repeatCall fairCoinQPT (fun N => N + 1) (fun _ => 0)
    (fun _ => []) counterexamplePost (by fun_prop) (ComputableInPolyTime.const 0)
    (ComputableInPolyTime.const []) computableInPolyTime_counterexamplePost trivialOracle u le_rfl
  rw [owfOutputProb_eq, evalOWF_eq]
  change (counterexampleOWF.classicalOutputPMF trivialOracle u [false]).toReal = 1
  rw [show counterexampleOWF.classicalOutputPMF trivialOracle u = _ from hpmf, PMF.map_apply]
  have h1 : ∀ outs : List (List Bool), counterexamplePost (u, outs) = [false] :=
    fun outs => by simp [counterexamplePost, hdec]
  simp only [h1, ↓reduceIte, PMF.tsum_coe, ENNReal.toReal_one]

private theorem owfOutputProb_counterexampleOWF_true_first (lam : ℕ) (b : Bool) :
    owfOutputProb trivialOracle counterexampleOWF lam [true, b] [true] = 1 := by
  let u := encPair encUnary encBits (lam, [true, b])
  have hdec : decLamY.decode u = (lam, [true, b]) := decLamY.decode_enc _
  have hpmf := classicalOutputPMF_repeatCall fairCoinQPT (fun N => N + 1) (fun _ => 0)
    (fun _ => []) counterexamplePost (by fun_prop) (ComputableInPolyTime.const 0)
    (ComputableInPolyTime.const []) computableInPolyTime_counterexamplePost trivialOracle u le_rfl
  rw [owfOutputProb_eq, evalOWF_eq]
  change (counterexampleOWF.classicalOutputPMF trivialOracle u [true]).toReal = 1
  rw [show counterexampleOWF.classicalOutputPMF trivialOracle u = _ from hpmf, PMF.map_apply]
  have h1 : ∀ outs : List (List Bool), counterexamplePost (u, outs) = [true] :=
    fun outs => by simp [counterexamplePost, hdec]
  simp only [h1, ↓reduceIte, PMF.tsum_coe, ENNReal.toReal_one]

/-- Deterministic zero-error `QPTAlgorithm` deciding the fixed-threshold promise language `ℒ` for
`counterexampleOWF` with `ε = 0`, while answering `true` on the off-promise prefix query
`(lam, [false], [true])` and `false` on the off-promise query `(lam, [false, false], [true])`. -/
def counterexampleDecider : QPTAlgorithm where
  width _ := 0
  qWidth _ := 0
  steps _ := 0
  stepOp _ := .noop
  finish p :=
    let inst := decPreimage.decode p.1
    let lam := inst.1
    let x' := inst.2.1
    let y := inst.2.2
    [decide (1 ≤ lam) &&
      ((decide (y = [true]) &&
          (decide (x' ∈ ([[], [true], [true, false], [true, true]] : List (List Bool))) ||
            (decide (2 ≤ lam) && decide (x' = [false])))) ||
        (decide (y = [false]) &&
          decide (x' ∈ ([[], [false], [false, true]] : List (List Bool)))))]
  computableInPolyTime_width := ComputableInPolyTime.const 0
  computableInPolyTime_qWidth := ComputableInPolyTime.const 0
  computableInPolyTime_steps := ComputableInPolyTime.const 0
  computableInPolyTime_stepOp := ComputableInPolyTime.const QOp.noop
  computableInPolyTime_finish := by
    have hlam : ComputableInPolyTime (fun p : List Bool × List Bool => (decPreimage.decode p.1).1)
        (encPair encBits encBits) encUnary := by fun_prop
    have hx' : ComputableInPolyTime (fun p : List Bool × List Bool => (decPreimage.decode p.1).2.1)
        (encPair encBits encBits) encBits := by fun_prop
    have hy : ComputableInPolyTime (fun p : List Bool × List Bool => (decPreimage.decode p.1).2.2)
        (encPair encBits encBits) encBits := by fun_prop
    have hyt : ComputableInPolyTime
        (fun p : List Bool × List Bool => decide ((decPreimage.decode p.1).2.2 = [true]))
        (encPair encBits encBits) encBool :=
      ComputableInPolyTime.decide_eq' hy (ComputableInPolyTime.const [true])
    have hyf : ComputableInPolyTime
        (fun p : List Bool × List Bool => decide ((decPreimage.decode p.1).2.2 = [false]))
        (encPair encBits encBits) encBool :=
      ComputableInPolyTime.decide_eq' hy (ComputableInPolyTime.const [false])
    have hmem1 : ComputableInPolyTime
        (fun p : List Bool × List Bool =>
          decide ((decPreimage.decode p.1).2.1 ∈
            ([[], [true], [true, false], [true, true]] : List (List Bool))))
        (encPair encBits encBits) encBool :=
      ComputableInPolyTime.decide_mem (ComputableInPolyTime.const _) hx'
    have hmem2 : ComputableInPolyTime
        (fun p : List Bool × List Bool =>
          decide ((decPreimage.decode p.1).2.1 ∈
            ([[], [false], [false, true]] : List (List Bool))))
        (encPair encBits encBits) encBool :=
      ComputableInPolyTime.decide_mem (ComputableInPolyTime.const _) hx'
    have hxf : ComputableInPolyTime
        (fun p : List Bool × List Bool => decide ((decPreimage.decode p.1).2.1 = [false]))
        (encPair encBits encBits) encBool :=
      ComputableInPolyTime.decide_eq' hx' (ComputableInPolyTime.const [false])
    exact (ComputableInPolyTime.of_finite (fun b : Bool => [b])).comp (by fun_prop)
  qWidth_le_width _ := le_rfl

private theorem classicalAcceptProb_counterexampleDecider (p : PreimageInstance) :
    counterexampleDecider.classicalAcceptProb trivialOracle (encPreimageInstance p) =
      if (1 ≤ p.1 ∧
          ((p.2.2 = [true] ∧
              (p.2.1 ∈ ([[], [true], [true, false], [true, true]] : List (List Bool)) ∨
                (2 ≤ p.1 ∧ p.2.1 = [false]))) ∨
            (p.2.2 = [false] ∧
              p.2.1 ∈ ([[], [false], [false, true]] : List (List Bool))))) then 1 else 0 := by
  rw [QPTAlgorithm.classicalAcceptProb_eq,
    counterexampleDecider.acceptProb_eq_outputPMF_headD trivialOracle _ (ket fun _ => false)
      (norm_ket _), ← QPTAlgorithm.classicalOutputPMF_eq]
  have h1 : (counterexampleDecider.classicalOutputPMF trivialOracle (encPreimageInstance p)).map
        (fun l => l.headD false) true =
      ∑' z, counterexampleDecider.classicalOutputPMF trivialOracle (encPreimageInstance p) z *
        (if z.headD false = true then 1 else 0) := by
    rw [PMF.map_apply]
    refine tsum_congr fun z => by cases z.headD false <;> simp
  rw [h1, tsum_classicalOutputPMF_mul]
  have hdec := decPreimage.decode_enc p
  have hzero_norm : ∀ h : Fin 0 → Bool,
      ‖counterexampleDecider.evalBranch trivialOracle (encPreimageInstance p)
          (ket fun _ => false) 0 h‖ ^ 2 = 1 := fun h => by
    rw [runSteps_evalBranch, runSteps_zero, initState_ket_false, norm_ket, one_pow]
  have hrew : ∑ h : Fin (counterexampleDecider.steps (encPreimageInstance p).length) → Bool,
        ENNReal.ofReal
          (‖counterexampleDecider.evalBranch trivialOracle (encPreimageInstance p)
            (ket fun _ => false) (counterexampleDecider.steps (encPreimageInstance p).length) h‖
            ^ 2) *
          (if (counterexampleDecider.finish (encPreimageInstance p, List.ofFn h)).headD false = true
            then 1 else 0) =
      ∑ h : Fin 0 → Bool,
        ENNReal.ofReal
          (‖counterexampleDecider.evalBranch trivialOracle (encPreimageInstance p)
            (ket fun _ => false) 0 h‖ ^ 2) *
          (if (counterexampleDecider.finish (encPreimageInstance p, List.ofFn h)).headD false = true
            then 1 else 0) := rfl
  rw [hrew]
  simp only [hzero_norm, ENNReal.ofReal_one, one_mul, Finset.univ_unique, Finset.sum_singleton]
  simp only [counterexampleDecider, hdec, List.headD_cons, Bool.and_eq_true, Bool.or_eq_true,
    decide_eq_true_eq]
  split_ifs <;> simp

/-- **Case-1 counterexample to Algorithm 2 / `eq:algo` (`main.tex:475-501`)**:
for `counterexampleOWF` (`m = 2`, `ℓ = 1`, `ε = 0`, `O = trivialOracle`) and its fixed-threshold
promise language `ℒ = preimageLanguage trivialOracle (fun _ => 2) (fun _ => 1) counterexampleOWF 0`,
`counterexampleDecider` is a **zero-error** `PromiseBQP` decider for `ℒ` (completeness `1`,
soundness `0`), yet for every `λ ≥ 2`:
1. `(λ, [], [true]) ∈ ℒ_yes`;
2. both `(λ, [false], [true])` and `(λ, [false, false], [true])` lie strictly off-promise (`ℒ_⊥`);
3. `counterexampleDecider` accepts `(λ, [false], [true])` w.p. `1` and rejects
   `(λ, [false, false], [true])` w.p. `1`, so Algorithm 2 outputs `x₀ = [false, true]` w.p. `1`;
4. `owfOutputProb trivialOracle counterexampleOWF λ [false, true] [true] = 0`, directly
   contradicting `eq:algo` (`main.tex:498-501`). -/
theorem algorithm2_offPromise_counterexample :
    let L := preimageLanguage trivialOracle (fun _ => 2) (fun _ => 1) counterexampleOWF 0
    (∀ n, counterexampleDecider.qWidth n = 0) ∧
    (∀ p ∈ L.yes, counterexampleDecider.classicalAcceptProb trivialOracle
      (encPreimageInstance p) = 1) ∧
    (∀ p ∈ L.no, counterexampleDecider.classicalAcceptProb trivialOracle
      (encPreimageInstance p) = 0) ∧
    ∀ lam : ℕ, 2 ≤ lam →
      (lam, [], [true]) ∈ L.yes ∧
      (lam, [false], [true]) ∉ L.yes ∧ (lam, [false], [true]) ∉ L.no ∧
      (lam, [false, false], [true]) ∉ L.yes ∧ (lam, [false, false], [true]) ∉ L.no ∧
      counterexampleDecider.classicalAcceptProb trivialOracle
        (encPreimageInstance (lam, [], [true])) = 1 ∧
      counterexampleDecider.classicalAcceptProb trivialOracle
        (encPreimageInstance (lam, [false], [true])) = 1 ∧
      counterexampleDecider.classicalAcceptProb trivialOracle
        (encPreimageInstance (lam, [false, false], [true])) = 0 ∧
      owfOutputProb trivialOracle counterexampleOWF lam [false, true] [true] = 0 := by
  dsimp only
  have hpow_gt : ∀ lam : ℕ, 1 ≤ lam → (lam : ℝ) < (2 : ℝ) ^ (lam + 1) := fun lam _ => by
    have h1 : lam < 2 ^ lam := Nat.lt_two_pow_self
    have h2 : lam < 2 ^ (lam + 1) := lt_of_lt_of_le h1 (Nat.pow_le_pow_right (by norm_num)
      (Nat.le_succ lam))
    exact_mod_cast h2
  have hff_gt : ∀ lam : ℕ, 1 ≤ lam →
      1 - (lam : ℝ)⁻¹ <
        owfOutputProb trivialOracle counterexampleOWF lam [false, false] [true] := by
    intro lam hlam
    rw [owfOutputProb_counterexampleOWF_ff]
    have hlt := hpow_gt lam hlam
    have hlam_pos : (0 : ℝ) < lam := by exact_mod_cast hlam
    have hinv : ((2 : ℝ) ^ (lam + 1))⁻¹ < (lam : ℝ)⁻¹ := inv_strictAnti₀ hlam_pos hlt
    rw [one_div, inv_pow]
    linarith
  have hff_lt1 : ∀ lam : ℕ,
      owfOutputProb trivialOracle counterexampleOWF lam [false, false] [true] < 1 := by
    intro lam
    rw [owfOutputProb_counterexampleOWF_ff]
    have hpos : (0 : ℝ) < (1 / 2 : ℝ) ^ (lam + 1) := by positivity
    linarith
  have hff_false_lt : ∀ lam : ℕ,
      owfOutputProb trivialOracle counterexampleOWF lam [false, false] [false] < 1 := by
    intro lam
    have hsum : owfOutputProb trivialOracle counterexampleOWF lam [false, false] [true] +
        owfOutputProb trivialOracle counterexampleOWF lam [false, false] [false] ≤ 1 := by
      rw [owfOutputProb_eq, owfOutputProb_eq,
        ← ENNReal.toReal_add (PMF.apply_ne_top _ _) (PMF.apply_ne_top _ _)]
      have hle : evalOWF trivialOracle counterexampleOWF lam [false, false] [true] +
          evalOWF trivialOracle counterexampleOWF lam [false, false] [false] ≤ 1 := by
        have htsum := (evalOWF trivialOracle counterexampleOWF lam [false, false]).tsum_coe
        have hfin : ∑ y ∈ ({[true], [false]} : Finset (List Bool)),
            evalOWF trivialOracle counterexampleOWF lam [false, false] y ≤ 1 := by
          rw [← htsum]
          exact sum_le_tsum _
        simpa [Finset.sum_pair (show ([true] : List Bool) ≠ [false] by decide)] using hfin
      exact ENNReal.toReal_le_of_le_ofReal zero_le_one (by simpa using hle)
    have hpos : 0 < owfOutputProb trivialOracle counterexampleOWF lam [false, false] [true] := by
      rw [owfOutputProb_counterexampleOWF_ff]
      have : (1 / 2 : ℝ) ^ (lam + 1) ≤ 1 / 2 := by
        calc (1 / 2 : ℝ) ^ (lam + 1) ≤ (1 / 2 : ℝ) ^ 1 :=
              pow_le_pow_of_le_one (by norm_num) (by norm_num) (by omega)
          _ = 1 / 2 := pow_one _
      linarith
    linarith
  have htf_false_zero : ∀ lam : ℕ, ∀ b : Bool,
      owfOutputProb trivialOracle counterexampleOWF lam [true, b] [false] = 0 := by
    intro lam b
    have hsum : owfOutputProb trivialOracle counterexampleOWF lam [true, b] [true] +
        owfOutputProb trivialOracle counterexampleOWF lam [true, b] [false] ≤ 1 := by
      rw [owfOutputProb_eq, owfOutputProb_eq,
        ← ENNReal.toReal_add (PMF.apply_ne_top _ _) (PMF.apply_ne_top _ _)]
      have hle : evalOWF trivialOracle counterexampleOWF lam [true, b] [true] +
          evalOWF trivialOracle counterexampleOWF lam [true, b] [false] ≤ 1 := by
        have htsum := (evalOWF trivialOracle counterexampleOWF lam [true, b]).tsum_coe
        have hfin : ∑ y ∈ ({[true], [false]} : Finset (List Bool)),
            evalOWF trivialOracle counterexampleOWF lam [true, b] y ≤ 1 := by
          rw [← htsum]
          exact sum_le_tsum _
        simpa [Finset.sum_pair (show ([true] : List Bool) ≠ [false] by decide)] using hfin
      exact ENNReal.toReal_le_of_le_ofReal zero_le_one (by simpa using hle)
    rw [owfOutputProb_counterexampleOWF_true_first lam b] at hsum
    have hnn := owfOutputProb_nonneg trivialOracle counterexampleOWF lam [true, b] [false]
    linarith
  have hlist2 : ∀ x : Fin 2 → Bool, List.ofFn x = [x 0, x 1] := fun x => by
    simp [List.ofFn_succ]
  refine ⟨fun _ => rfl, ?_, ?_, ?_⟩
  · intro p hp
    rw [mem_preimageLanguage_yes] at hp
    rcases hp with ⟨hlam1, _, hylen, x, hpre, hprob⟩
    rw [classicalAcceptProb_counterexampleDecider]
    rw [hlist2] at hpre hprob
    simp only [Pi.zero_apply, NNReal.coe_zero, sub_zero] at hprob
    rcases List.length_eq_one_iff.mp hylen with ⟨yb, hyb⟩
    cases yb
    · have hx : x 0 = false ∧ x 1 = true := by
        cases h0 : x 0 <;> cases h1 : x 1
        · rw [h0, h1, hyb] at hprob; linarith [hff_false_lt p.1]
        · exact ⟨rfl, rfl⟩
        · rw [h0, h1, hyb] at hprob; linarith [htf_false_zero p.1 false]
        · rw [h0, h1, hyb] at hprob; linarith [htf_false_zero p.1 true]
      rw [hx.1, hx.2] at hpre
      have hmem : p.2.1 ∈ ([[], [false], [false, true]] : List (List Bool)) := by
        generalize hs : p.2.1 = s at hpre ⊢
        rcases s with _ | ⟨a, _ | ⟨b, _ | ⟨c, rest⟩⟩⟩
        · simp
        · simp only [List.cons_prefix_cons, List.nil_prefix, and_true] at hpre
          subst hpre; simp
        · simp only [List.cons_prefix_cons, List.nil_prefix, and_true] at hpre
          rcases hpre with ⟨rfl, rfl⟩; simp
        · have hlen := hpre.length_le; simp at hlen
      simp [hlam1, hyb, hmem]
    · have hx0 : x 0 = true := by
        cases h0 : x 0
        · cases h1 : x 1
          · rw [h0, h1, hyb] at hprob; linarith [hff_lt1 p.1]
          · rw [h0, h1, hyb] at hprob; linarith [owfOutputProb_counterexampleOWF_ft p.1]
        · rfl
      rw [hx0] at hpre
      have hmem : p.2.1 ∈ ([[], [true], [true, false], [true, true]] : List (List Bool)) := by
        generalize hs : p.2.1 = s at hpre ⊢
        rcases s with _ | ⟨a, _ | ⟨b, _ | ⟨c, rest⟩⟩⟩
        · simp
        · simp only [List.cons_prefix_cons, List.nil_prefix, and_true] at hpre
          subst hpre; simp
        · simp only [List.cons_prefix_cons, List.nil_prefix, and_true] at hpre
          rcases hpre with ⟨rfl, rfl⟩; cases x 1 <;> simp
        · have hlen := hpre.length_le; simp at hlen
      simp [hlam1, hyb, hmem]
  · intro p hp
    rw [mem_preimageLanguage_no] at hp
    rcases hp with ⟨hlam1, _, _, hxno⟩
    rw [classicalAcceptProb_counterexampleDecider]
    have hnot : ¬ (1 ≤ p.1 ∧
        ((p.2.2 = [true] ∧
            (p.2.1 ∈ ([[], [true], [true, false], [true, true]] : List (List Bool)) ∨
              (2 ≤ p.1 ∧ p.2.1 = [false]))) ∨
          (p.2.2 = [false] ∧
            p.2.1 ∈ ([[], [false], [false, true]] : List (List Bool))))) := by
      rintro ⟨_, ⟨hy, hcases⟩ | ⟨hy, hmem⟩⟩
      · rcases hcases with hmem | ⟨_, hx'⟩
        · have hpre_ex : ∃ b : Bool, p.2.1 <+: [true, b] := by
            simp only [List.mem_cons, List.not_mem_nil, or_false] at hmem
            rcases hmem with h | h | h | h
            · exact ⟨false, by rw [h]; simp⟩
            · exact ⟨false, by rw [h]; simp⟩
            · exact ⟨false, by rw [h]⟩
            · exact ⟨true, by rw [h]⟩
          rcases hpre_ex with ⟨b, hpre⟩
          let x : Fin 2 → Bool := fun i => if i = 0 then true else b
          have hof : List.ofFn x = [true, b] := by simp [x]
          rcases hxno x with hn | hle
          · exact hn (by rwa [hof])
          · rw [hof, hy, owfOutputProb_counterexampleOWF_true_first] at hle
            have hinv_pos : (0 : ℝ) < (p.1 : ℝ)⁻¹ := inv_pos.mpr (by exact_mod_cast hlam1)
            linarith
        · let x : Fin 2 → Bool := fun _ => false
          have hof : List.ofFn x = [false, false] := by simp [x]
          rcases hxno x with hn | hle
          · exact hn (by rw [hof, hx']; simp)
          · rw [hof, hy] at hle
            linarith [hff_gt p.1 hlam1]
      · have hpre : p.2.1 <+: [false, true] := by
          simp only [List.mem_cons, List.not_mem_nil, or_false] at hmem
          rcases hmem with h | h | h
          · rw [h]; simp
          · rw [h]; simp
          · rw [h]
        let x : Fin 2 → Bool := fun i => if i = 0 then false else true
        have hof : List.ofFn x = [false, true] := by simp [x]
        rcases hxno x with hn | hle
        · exact hn (by rwa [hof])
        · rw [hof, hy, owfOutputProb_counterexampleOWF_ft_false] at hle
          have hinv_pos : (0 : ℝ) < (p.1 : ℝ)⁻¹ := inv_pos.mpr (by exact_mod_cast hlam1)
          linarith
    rw [ite_eq_right hnot]
  · intro lam hlam
    have hlam1 : 1 ≤ lam := by omega
    have hinv_pos : (0 : ℝ) < (lam : ℝ)⁻¹ := inv_pos.mpr (by exact_mod_cast hlam1)
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, owfOutputProb_counterexampleOWF_ft lam⟩
    · rw [mem_preimageLanguage_yes]
      refine ⟨hlam1, by simpa using hinv_pos, rfl, fun i => if i = 0 then true else false,
        List.nil_prefix, ?_⟩
      have hof : List.ofFn (fun i : Fin 2 => if i = 0 then true else false) = [true, false] := by
        simp
      rw [hof, owfOutputProb_counterexampleOWF_true_first]
      simp
    · rw [mem_preimageLanguage_yes]
      rintro ⟨_, _, _, x, hpre, hprob⟩
      rw [hlist2] at hpre hprob
      simp only [Pi.zero_apply, NNReal.coe_zero, sub_zero] at hprob
      have hx0 : x 0 = false := by
        simp only [List.cons_prefix_cons, List.nil_prefix, and_true] at hpre
        exact hpre.symm
      cases hx1 : x 1
      · rw [hx0, hx1] at hprob; linarith [hff_lt1 lam]
      · rw [hx0, hx1] at hprob; linarith [owfOutputProb_counterexampleOWF_ft lam]
    · rw [mem_preimageLanguage_no]
      rintro ⟨_, _, _, hxno⟩
      let x : Fin 2 → Bool := fun _ => false
      have hof : List.ofFn x = [false, false] := by simp [x]
      rcases hxno x with hn | hle
      · exact hn (by rw [hof]; simp)
      · rw [hof] at hle; linarith [hff_gt lam hlam1]
    · rw [mem_preimageLanguage_yes]
      rintro ⟨_, _, _, x, hpre, hprob⟩
      rw [hlist2] at hpre hprob
      simp only [Pi.zero_apply, NNReal.coe_zero, sub_zero] at hprob
      have hxeq : [x 0, x 1] = [false, false] := by
        have h1 := List.prefix_iff_eq_take.mp hpre
        simpa using h1.symm
      rw [hxeq] at hprob
      linarith [hff_lt1 lam]
    · rw [mem_preimageLanguage_no]
      rintro ⟨_, _, _, hxno⟩
      let x : Fin 2 → Bool := fun _ => false
      have hof : List.ofFn x = [false, false] := by simp [x]
      rcases hxno x with hn | hle
      · exact hn (by rw [hof])
      · rw [hof] at hle; linarith [hff_gt lam hlam1]
    · rw [classicalAcceptProb_counterexampleDecider]; simp [hlam1]
    · rw [classicalAcceptProb_counterexampleDecider]; simp [hlam1, hlam]
    · rw [classicalAcceptProb_counterexampleDecider]; simp

end Papers.arxiv_2402_13324
