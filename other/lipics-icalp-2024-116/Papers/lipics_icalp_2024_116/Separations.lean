module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Vladimir V. Podolskii and Dmitrii Sluch,
   "One-Way Communication Complexity of Partial XOR Functions", lipics-icalp-2024-116, DOI:
   https://doi.org/10.4230/LIPIcs.ICALP.2024.116. Original paper copyright (c) the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.lipics_icalp_2024_116.Defs
public import Papers.lipics_icalp_2024_116.Covering
public import Mathlib.Analysis.Asymptotics.Defs

import Papers.lipics_icalp_2024_116.Framework
import Papers.lipics_icalp_2024_116.Isoperimetry
import Mathlib.Analysis.Asymptotics.Lemmas
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.LinearAlgebra.Dimension.Finrank
import Mathlib.LinearAlgebra.FiniteDimensional.Defs
import Mathlib.LinearAlgebra.LinearIndependent.Defs
import Mathlib.LinearAlgebra.Span.Basic

/-!
# Separations Between One-Way Communication and Parity Decision Trees (Section 5)

This file formalizes Section 5 of Podolskii & Sluch (ICALP 2024):
- Undefined-input formulas for `fk n k` (`undefCount_fk_add`, `undefCount_fk`).
- **Theorem 26** (`theorem26_fk_complexity`): for `k < n`,
  `NADT^⊕(f_k) = DT^⊕(f_k) = k + 1`, plus compiling boundary witness `fk_theorem26_needs_k_lt_n`.
- **Theorem 28** (`theorem28_covering_messageProtocol`, `theorem28_covering_oneWay`):
  any `(n, K, ⌊(n - k - 1) / 2⌋)` covering code yields a `K`-message one-way protocol for `F_k`;
  for `K = 2^t`, `D_cc^→(F_k) ≤ t`.
- **Theorem 29** (`theorem29_fk_message_upper`, `theorem29_fk_oneWay_upper`,
  `theorem29_rounding_gap_witness`): `K`-message and bit-complexity upper bounds on `F_k`.
- **Corollary 30** (`corollary30_linear_gap`, `corollary30_undef_lt_half`,
  `corollary30_undef_half`, `corollary30_undef_gt_half`): linear-regime separations for `k = ⌊c n⌋`
  and undefined-input asymptotics in all three regimes `c < 1/2`, `c = 1/2`, `c > 1/2`.
- **Corollary 31** (`corollary31_sqrt_log_gap`, `corollary31_undef_asymptotics`):
  `NADT^⊕(f_k) = DT^⊕(f_k) = Θ(√(n log n))`, `D_cc^→(F_k) = O(log n)`, and
  `2^n - undefCount(f_k) = 2^(Θ(√n (log n)^(3/2)))`.
-/

@[expose] public section

namespace Papers.lipics_icalp_2024_116

open scoped BigOperators
open Cslib Filter Asymptotics

/-! ### Helper Lemmas on Bitwise Negation and `undefCount (fk n k)` -/

private def bitNot {n : ℕ} (x : BitString n) : BitString n :=
  fun i => !(x i)

private lemma bitNot_involutive {n : ℕ} (x : BitString n) : bitNot (bitNot x) = x := by
  funext i; simp [bitNot]

private lemma weight_bitNot {n : ℕ} (x : BitString n) :
    BitString.weight (bitNot x) + BitString.weight x = n := by
  have hfilt : (Finset.univ.filter fun i : Fin n => bitNot x i = true) =
      Finset.univ.filter fun i : Fin n => ¬ (x i = true) := by
    ext i; simp only [Finset.mem_filter, Finset.mem_univ, true_and, bitNot]
    cases hx : x i <;> simp [hx]
  rw [BitString.weight, BitString.weight, hfilt, add_comm,
    Finset.card_filter_add_card_filter_not, Finset.card_univ, Fintype.card_fin]

private lemma weight_eq_n_iff {n : ℕ} (x : BitString n) :
    BitString.weight x = n ↔ x = fun _ => true := by
  constructor
  · intro hw
    have hsub : (Finset.univ.filter fun i : Fin n => x i = true) = Finset.univ :=
      Finset.eq_univ_of_card _ (by simpa [BitString.weight] using hw)
    funext i
    have hi : i ∈ Finset.univ.filter fun i : Fin n => x i = true := by
      rw [hsub]; exact Finset.mem_univ i
    exact (Finset.mem_filter.mp hi).2
  · rintro rfl
    simp [BitString.weight]

private lemma weight_add_bitNot {n : ℕ} (x y : BitString n) :
    BitString.weight (x + y) + hammingDist x (bitNot y) = n := by
  have heq : hammingDist x (bitNot y) = BitString.weight (bitNot (x + y)) := by
    rw [hammingDist, BitString.weight]
    congr 1
    refine Finset.filter_congr fun i _ => ?_
    change x i ≠ !(y i) ↔ !(xor (x i) (y i)) = true
    cases x i <;> cases y i <;> decide
  rw [heq, add_comm]
  exact weight_bitNot (x + y)

/-- Exact complement relation: for `k < n`, `undefCount (fk n k) + V(n, k) + 1 = 2^n`. -/
theorem undefCount_fk_add {n k : ℕ} (hk : k < n) :
    undefCount (fk n k) + hammingBallVol n k + 1 = 2 ^ n := by
  have hdom : (Finset.univ.filter fun x : BitString n => (fk n k x).isSome) =
      (Finset.univ.filter fun x : BitString n => BitString.weight x ≤ k) ∪ {fun _ => true} := by
    ext x
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_union,
      Finset.mem_singleton]
    by_cases hwn : BitString.weight x = n
    · rw [fk_eq_some_true hwn, (weight_eq_n_iff x).mp hwn]
      simp
    · by_cases hwk : BitString.weight x ≤ k
      · rw [fk_eq_some_false hk hwk]
        simp [hwk]
      · rw [fk_eq_none (by omega) (by have := BitString.weight_le_length x; omega)]
        simp only [Option.isSome_none, Bool.false_eq_true, false_iff, not_or]
        exact ⟨hwk, fun h => hwn ((weight_eq_n_iff x).mpr h)⟩
  have hnotmem : (fun _ : Fin n => true) ∉
      Finset.univ.filter fun x : BitString n => BitString.weight x ≤ k := by
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, not_le]
    rw [(weight_eq_n_iff (fun _ => true)).mpr rfl]
    exact hk
  have hcard_dom : (Finset.univ.filter fun x : BitString n => (fk n k x).isSome).card =
      hammingBallVol n k + 1 := by
    rw [hdom, Finset.union_comm, Finset.singleton_union, Finset.card_insert_of_notMem hnotmem,
      card_filter_weight_le, add_comm]
  have htot := undefCount_add_dom_card (fk n k)
  rw [hcard_dom] at htot
  omega

/-- Exact Hamming-ball formula for the number of undefined inputs of `fk n k` (`k < n`):
`undefCount (fk n k) = V(n, n - k - 1) - 1`. -/
theorem undefCount_fk {n k : ℕ} (hk : k < n) :
    undefCount (fk n k) = hammingBallVol n (n - k - 1) - 1 := by
  have hsum : hammingBallVol n k + hammingBallVol n (n - k - 1) = 2 ^ n := by
    have hdisj : Disjoint (Finset.range (k + 1))
        ((Finset.range (n - k)).image fun j => n - j) := by
      rw [Finset.disjoint_left]
      intro x hx1 hx2
      rw [Finset.mem_range] at hx1
      rw [Finset.mem_image] at hx2
      rcases hx2 with ⟨j, hj, rfl⟩
      rw [Finset.mem_range] at hj
      omega
    have hunion : Finset.range (k + 1) ∪ (Finset.range (n - k)).image (fun j => n - j) =
        Finset.range (n + 1) := by
      ext x
      simp only [Finset.mem_union, Finset.mem_range, Finset.mem_image]
      constructor
      · rintro (h | ⟨j, hj, rfl⟩) <;> omega
      · intro hx
        by_cases hxk : x < k + 1
        · exact Or.inl hxk
        · exact Or.inr ⟨n - x, by omega, by omega⟩
    have himg : ∑ j ∈ (Finset.range (n - k)).image (fun j => n - j), n.choose j =
        hammingBallVol n (n - k - 1) := by
      rw [Finset.sum_image]
      · rw [show n - k = n - k - 1 + 1 by omega]
        rw [hammingBallVol_eq_sum]
        refine Finset.sum_congr rfl fun j hj => ?_
        rw [Finset.mem_range] at hj
        exact Nat.choose_symm (by omega)
      · intro a ha b hb hab
        rw [Finset.mem_coe, Finset.mem_range] at ha hb
        dsimp only at hab
        omega
    calc
      hammingBallVol n k + hammingBallVol n (n - k - 1)
          = (∑ j ∈ Finset.range (k + 1), n.choose j) +
              ∑ j ∈ (Finset.range (n - k)).image (fun j => n - j), n.choose j := by
            rw [himg]; rfl
      _ = ∑ j ∈ Finset.range (k + 1) ∪ (Finset.range (n - k)).image (fun j => n - j),
            n.choose j := (Finset.sum_union hdisj).symm
      _ = ∑ j ∈ Finset.range (n + 1), n.choose j := by rw [hunion]
      _ = 2 ^ n := Nat.sum_range_choose n
  have h1 := undefCount_fk_add hk
  have hVpos : 1 ≤ hammingBallVol n (n - k - 1) := hammingBallVol_pos n (n - k - 1)
  omega

/-! ### Theorem 26: Exact Parity Decision Tree Complexity of `f_k` -/

private def pathQueries {n : ℕ} : ParityDT n → BitString n → List (BitString n)
  | .leaf _, _ => []
  | .query s t₀ t₁, e =>
    s :: if dotProduct s e then pathQueries t₁ e else pathQueries t₀ e

private lemma length_pathQueries_le_depth {n : ℕ} (T : ParityDT n) (e : BitString n) :
    (pathQueries T e).length ≤ T.depth := by
  induction T with
  | leaf _ => simp [pathQueries, ParityDT.depth_leaf]
  | query s t₀ t₁ ih₀ ih₁ =>
    simp only [pathQueries, List.length_cons, ParityDT.depth_query]
    cases dotProduct s e <;> simp <;> omega

private lemma eval_eq_of_pathQueries_agree {n : ℕ} (T : ParityDT n) (e x : BitString n)
    (h : ∀ s ∈ pathQueries T e, dotProduct s x = dotProduct s e) :
    T.eval x = T.eval e := by
  induction T with
  | leaf b => rfl
  | query s t₀ t₁ ih₀ ih₁ =>
    have hs : dotProduct s x = dotProduct s e := h s (by simp [pathQueries])
    simp only [ParityDT.eval_query, hs]
    cases hse : dotProduct s e
    · simp only [Bool.cond_false]
      exact ih₀ fun s' hs' => h s' (by simp [pathQueries, hse, hs'])
    · simp only [Bool.cond_true]
      exact ih₁ fun s' hs' => h s' (by simp [pathQueries, hse, hs'])

private lemma dotProduct_eq_iff_zmod_sum {n : ℕ} (s x y : BitString n) :
    dotProduct s x = dotProduct s y ↔
      (∑ j : Fin n, (if s j then (1 : ZMod 2) else 0) * (if x j then (1 : ZMod 2) else 0)) =
      (∑ j : Fin n, (if s j then (1 : ZMod 2) else 0) * (if y j then (1 : ZMod 2) else 0)) := by
  have hbool : ∀ a b : BitString n,
      (if dotProduct a b then (1 : ZMod 2) else 0) =
        ∑ j : Fin n, (if a j then (1 : ZMod 2) else 0) * (if b j then (1 : ZMod 2) else 0) := by
    intro a b
    have hmain : ∀ S : Finset (Fin n),
        (if ∑ j ∈ S, (a j && b j) then (1 : ZMod 2) else 0) =
          ∑ j ∈ S, (if a j then (1 : ZMod 2) else 0) * (if b j then (1 : ZMod 2) else 0) := by
      intro S
      induction S using Finset.cons_induction with
      | empty => simp
      | cons i S hi ih =>
        rw [Finset.sum_cons, Finset.sum_cons, ← ih]
        change (if xor (a i && b i) (∑ j ∈ S, (a j && b j)) then (1 : ZMod 2) else 0) = _
        cases a i <;> cases b i <;> cases (∑ j ∈ S, (a j && b j)) <;> decide
    exact hmain Finset.univ
  rw [← hbool s x, ← hbool s y]
  cases dotProduct s x <;> cases dotProduct s y <;> decide

/-- **Theorem 26**: for `k < n`, both the non-adaptive and adaptive parity decision tree
complexities of `f_k` equal `k + 1`. -/
theorem theorem26_fk_complexity {n k : ℕ} (hk : k < n) :
    nadtComplexity (fk n k) = k + 1 ∧ pdtComplexity (fk n k) = k + 1 := by
  have hup : nadtComplexity (fk n k) ≤ k + 1 := by
    let P : NADTProtocol n (k + 1) := {
      queries := fun i j => decide (j.1 = i.1)
      combine := fun a => decide (∀ i : Fin (k + 1), a i = true)
    }
    refine nadtComplexity_le P ?_
    intro x b hfx
    have hdot : ∀ i : Fin (k + 1), dotProduct (P.queries i) x = x ⟨i.1, by omega⟩ := by
      intro i
      rw [dotProduct, Fintype.sum_eq_single (⟨i.1, by omega⟩ : Fin n)]
      · simp only [P, decide_true]
        cases x ⟨i.1, by omega⟩ <;> rfl
      · intro j hj
        have hne : j.1 ≠ i.1 := fun h => hj (Fin.ext h)
        simp only [P, hne, decide_false]
        cases x j <;> rfl
    simp only [NADTProtocol.eval_apply, hdot, P]
    by_cases hwn : BitString.weight x = n
    · rw [fk_eq_some_true hwn] at hfx
      have hb : b = true := (Option.some.inj hfx).symm
      subst hb
      rw [(weight_eq_n_iff x).mp hwn]
      simp
    · by_cases hwk : BitString.weight x ≤ k
      · rw [fk_eq_some_false hk hwk] at hfx
        have hb : b = false := (Option.some.inj hfx).symm
        subst hb
        rw [decide_eq_false_iff_not]
        intro hall
        have hsub : (Finset.univ.image fun i : Fin (k + 1) => (⟨i.1, by omega⟩ : Fin n)) ⊆
            Finset.univ.filter fun j : Fin n => x j = true := by
          intro j hj
          rcases Finset.mem_image.mp hj with ⟨i, _, rfl⟩
          exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hall i⟩
        have hcard := Finset.card_le_card hsub
        rw [Finset.card_image_of_injective _ (fun a b hab => Fin.ext (by
          simpa using congrArg Fin.val hab)), Finset.card_univ, Fintype.card_fin] at hcard
        exact absurd hcard
          (by simpa [BitString.weight] using Nat.not_le.mpr (Nat.lt_succ_of_le hwk))
      · rw [fk_eq_none (by omega) (by have := BitString.weight_le_length x; omega)] at hfx
        cases hfx
  have hlo : k + 1 ≤ pdtComplexity (fk n k) := by
    by_contra hlt
    push Not at hlt
    have hne : {d : ℕ | ∃ T : ParityDT n, T.Computes (fk n k) ∧ T.depth ≤ d}.Nonempty :=
      ⟨k + 1, by
        obtain ⟨P, hP⟩ := exists_nadtProtocol_of_nadtComplexity (fk n k)
        refine ⟨ParityDT.ofNADT P.queries P.combine, fun x b hfx => ?_, ?_⟩
        · rw [ParityDT.eval_ofNADT]; exact hP x b hfx
        · rw [ParityDT.depth_ofNADT]; exact hup⟩
    obtain ⟨T, hT, hTdep⟩ := Nat.sInf_mem hne
    have hdep_le : T.depth ≤ k := by
      change T.depth ≤ pdtComplexity (fk n k) at hTdep
      omega
    let ones : BitString n := fun _ => true
    let L := pathQueries T ones
    set d := L.length
    have hd_le : d ≤ k := (length_pathQueries_le_depth T ones).trans hdep_le
    let v : Fin n → (Fin d → ZMod 2) :=
      fun j i => if L[i.1] j then (1 : ZMod 2) else 0
    let target : Fin d → ZMod 2 := ∑ j : Fin n, v j
    have htarget_mem : target ∈ Submodule.span (ZMod 2) (Set.range v) := by
      refine Submodule.sum_mem _ fun j _ => Submodule.subset_span ⟨j, rfl⟩
    obtain ⟨S, hSsub, hSspan, hSli⟩ := exists_linearIndependent (ZMod 2) (Set.range v)
    classical
    let Sfin : Finset (Fin d → ZMod 2) := S.toFinset
    have hScard : Sfin.card ≤ d := by
      have hcard_le := hSli.fintype_card_le_finrank
      have hrank : Module.finrank (ZMod 2) (Fin d → ZMod 2) = d := by simp
      rw [hrank] at hcard_le
      have hfeq : Fintype.card S = Sfin.card := (Set.toFinset_card S).symm
      simpa [hfeq] using hcard_le
    have hpick : ∀ w ∈ Sfin, ∃ j : Fin n, v j = w := by
      intro w hw
      exact hSsub (Set.mem_toFinset.mp hw)
    let J : Finset (Fin n) := Sfin.attach.image fun w => (hpick w.1 w.2).choose
    have hJcard : J.card ≤ d := by
      calc
        J.card ≤ Sfin.attach.card := Finset.card_image_le
        _ = Sfin.card := Finset.card_attach
        _ ≤ d := hScard
    have hS_sub_vJ : S ⊆ v '' (J : Set (Fin n)) := by
      intro w hw
      have hw' : w ∈ Sfin := Set.mem_toFinset.mpr hw
      refine ⟨(hpick w hw').choose, ?_, (hpick w hw').choose_spec⟩
      exact Finset.mem_coe.mpr (Finset.mem_image.mpr ⟨⟨w, hw'⟩, Finset.mem_attach _ _, rfl⟩)
    have htarget_J : target ∈ Submodule.span (ZMod 2) (v '' (J : Set (Fin n))) := by
      rw [← hSspan] at htarget_mem
      exact Submodule.span_mono hS_sub_vJ htarget_mem
    rw [Finsupp.mem_span_image_iff_linearCombination] at htarget_J
    rcases htarget_J with ⟨l, hl_supp, hl_eq⟩
    let x : BitString n := fun j => decide (l j ≠ 0)
    have hx_weight : BitString.weight x ≤ k := by
      have hsub : (Finset.univ.filter fun j : Fin n => x j = true) ⊆ J := by
        intro j hj
        have hne : l j ≠ 0 := by
          simpa [x] using (Finset.mem_filter.mp hj).2
        exact Finset.mem_coe.mp (hl_supp (Finsupp.mem_support_iff.mpr hne))
      calc
        BitString.weight x ≤ J.card := Finset.card_le_card hsub
        _ ≤ d := hJcard
        _ ≤ k := hd_le
    have hsum_eq : ∀ i : Fin d,
        (∑ j : Fin n, (if L[i.1] j then (1 : ZMod 2) else 0) * (if x j then (1 : ZMod 2) else 0)) =
        (∑ j : Fin n, (if L[i.1] j then (1 : ZMod 2) else 0) *
          (if ones j then (1 : ZMod 2) else 0)) := by
      intro i
      have hi := congrFun hl_eq i
      rw [Finsupp.linearCombination_apply, Finsupp.sum_fintype _ _ (by simp)] at hi
      simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, target] at hi
      have h1 :
          (∑ j : Fin n, (if L[i.1] j then (1 : ZMod 2) else 0) *
            (if x j then (1 : ZMod 2) else 0)) =
          ∑ j : Fin n, l j * v j i := by
        refine Finset.sum_congr rfl fun j _ => ?_
        have hlj : (if x j then (1 : ZMod 2) else 0) = l j := by
          simp only [x]
          rcases eq_or_ne (l j) 0 with h0 | h1
          · simp [h0]
          · rw [ite_eq_left (by simp [h1])]
            have hvlt := (l j).val_lt
            have hv0 : (l j).val ≠ 0 := fun hv => h1 (by
              have hc := ZMod.natCast_zmod_val (l j)
              rw [hv] at hc; simpa using hc.symm)
            have hv1 : (l j).val = 1 := by omega
            have hc := ZMod.natCast_zmod_val (l j)
            rw [hv1] at hc; simpa using hc
        rw [hlj, mul_comm]
      have h2 :
          (∑ j : Fin n, v j i) =
          ∑ j : Fin n, (if L[i.1] j then (1 : ZMod 2) else 0) *
            (if ones j then (1 : ZMod 2) else 0) := by
        refine Finset.sum_congr rfl fun j _ => ?_
        simp [ones, v]
      exact h1.trans (hi.trans h2)
    have hagree : ∀ s ∈ L, dotProduct s x = dotProduct s ones := by
      intro s hs
      obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hs
      exact (dotProduct_eq_iff_zmod_sum L[i] x ones).mpr (hsum_eq ⟨i, hi⟩)
    have heval_eq : T.eval x = T.eval ones := eval_eq_of_pathQueries_agree T ones x hagree
    have hones : T.eval ones = true :=
      hT ones true (fk_eq_some_true ((weight_eq_n_iff ones).mpr rfl))
    have hx_false : T.eval x = false :=
      hT x false (fk_eq_some_false hk hx_weight)
    rw [hones, hx_false] at heval_eq
    exact Bool.false_ne_true heval_eq
  have hle := pdtComplexity_le_nadtComplexity (fk n k)
  omega

/-- Compiling witness showing `k < n` is necessary in Theorem 26: for `n = 2, k = 2`,
`NADT^⊕(f_2) ≤ 2 < 3 = k + 1`. -/
theorem fk_theorem26_needs_k_lt_n :
    nadtComplexity (fk 2 2) < 2 + 1 := by
  have h := nadtComplexity_le_self (fk 2 2)
  omega

/-! ### Theorems 28 and 29: Upper Bounds via Covering Codes -/

/-- **Theorem 28 (General `K`-message form)**: for `k < n`, any `(n, K, ⌊(n - k - 1) / 2⌋)`
covering code yields a `K`-message one-way protocol for `F_k`. -/
theorem theorem28_covering_messageProtocol {n k K : ℕ} (hk : k < n)
    {C : Finset (BitString n)} (hC : IsCoveringCode n K ((n - k - 1) / 2) C) :
    ∃ P : OneWayMessageProtocol n K, P.Computes (fk n k) := by
  classical
  set R := (n - k - 1) / 2
  let eC : C ≃ Fin C.card := C.equivFin
  let h : BitString n → Fin K := fun x =>
    let c := (hC.2 x).choose
    let hc : c ∈ C := (hC.2 x).choose_spec.1
    Fin.castLE hC.1 (eC ⟨c, hc⟩)
  refine ⟨⟨h, fun a y => decide (h (bitNot y) = a)⟩, ?_⟩
  intro x y b hxy
  rw [xorFun_apply] at hxy
  by_cases hwn : BitString.weight (x + y) = n
  · rw [fk_eq_some_true hwn] at hxy
    have hb : b = true := (Option.some.inj hxy).symm
    subst hb
    have hxy_ones : x + y = fun _ => true := (weight_eq_n_iff (x + y)).mp hwn
    have hx_eq : x = bitNot y := by
      funext i
      have hi := congrFun hxy_ones i
      change xor (x i) (y i) = true at hi
      simp only [bitNot]
      cases hxi : x i <;> cases hyi : y i <;> simp [hxi, hyi] at hi ⊢
    simp [hx_eq]
  · by_cases hwk : BitString.weight (x + y) ≤ k
    · rw [fk_eq_some_false hk hwk] at hxy
      have hb : b = false := (Option.some.inj hxy).symm
      subst hb
      rw [decide_eq_false_iff_not]
      intro hheq
      have hcast : eC ⟨(hC.2 (bitNot y)).choose, (hC.2 (bitNot y)).choose_spec.1⟩ =
          eC ⟨(hC.2 x).choose, (hC.2 x).choose_spec.1⟩ :=
        Fin.castLE_injective hC.1 hheq
      have hc_eq : (hC.2 (bitNot y)).choose = (hC.2 x).choose :=
        congrArg Subtype.val (eC.injective hcast)
      have hd1 : hammingDist x (hC.2 x).choose ≤ R := (hC.2 x).choose_spec.2
      have hd2 : hammingDist (bitNot y) (hC.2 x).choose ≤ R :=
        hc_eq ▸ (hC.2 (bitNot y)).choose_spec.2
      have htri : hammingDist x (bitNot y) ≤ 2 * R := by
        have h := hammingDist_triangle x (hC.2 x).choose (bitNot y)
        rw [hammingDist_comm (hC.2 x).choose (bitNot y)] at h
        omega
      have hcomp := weight_add_bitNot x y
      omega
    · rw [fk_eq_none (by omega) (by have := BitString.weight_le_length (x + y); omega)] at hxy
      cases hxy

/-- **Theorem 28 (`2^t`-bit form)**: if there is an `(n, 2^t, ⌊(n - k - 1) / 2⌋)` covering code
(with `k < n`), then `D_cc^→(F_k) ≤ t`. -/
theorem theorem28_covering_oneWay {n k t : ℕ} (hk : k < n)
    {C : Finset (BitString n)} (hC : IsCoveringCode n (2 ^ t) ((n - k - 1) / 2) C) :
    oneWayComplexity (fk n k) ≤ t := by
  obtain ⟨P, hP⟩ := theorem28_covering_messageProtocol hk hC
  exact (oneWayComplexity_le_clog_of_messageProtocol P hP).trans_eq (Nat.clog_pow 2 t (by norm_num))

/-- **Theorem 29 (Exact `K`-message form, zero rounding slack)**: for `k < n`, there exists a
`K`-message one-way protocol for `F_k` with `log₂ K ≤ n - log₂ V(n, ⌊(n - k - 1) / 2⌋) + log₂ n`. -/
theorem theorem29_fk_message_upper {n k : ℕ} (hk : k < n) :
    ∃ K : ℕ, ∃ P : OneWayMessageProtocol n K, 1 ≤ K ∧ P.Computes (fk n k) ∧
      Real.logb 2 K ≤ (n : ℝ) - Real.logb 2 (hammingBallVol n ((n - k - 1) / 2)) +
        Real.logb 2 n := by
  obtain ⟨K, C, hK1, hC, hbound⟩ := theorem6_covering_upper n ((n - k - 1) / 2) (by omega)
  obtain ⟨P, hP⟩ := theorem28_covering_messageProtocol hk hC
  exact ⟨K, P, hK1, hP, hbound⟩

private lemma clog_two_lt_logb_add_one {K : ℕ} (hK : 1 ≤ K) :
    (Nat.clog 2 K : ℝ) < Real.logb 2 K + 1 := by
  by_cases hK1 : K = 1
  · subst hK1; simp
  have hK2 : 2 ≤ K := by omega
  have hpos : 0 < Nat.clog 2 K := Nat.clog_pos (by norm_num) (by omega)
  have hpow_lt : 2 ^ (Nat.clog 2 K - 1) < K := by
    by_contra hle
    push Not at hle
    have hc : Nat.clog 2 K ≤ Nat.clog 2 K - 1 :=
      (Nat.clog_le_iff_le_pow (by norm_num)).mpr hle
    omega
  have hreal : (2 : ℝ) ^ (Nat.clog 2 K - 1) < (K : ℝ) := by exact_mod_cast hpow_lt
  have hlog := Real.logb_lt_logb (by norm_num : (1 : ℝ) < 2) (by positivity) hreal
  rw [Real.logb_pow, Real.logb_self_eq_one (by norm_num), mul_one,
    Nat.cast_sub hpos, Nat.cast_one] at hlog
  linarith

/-- **Theorem 29 (Integer bit-complexity form)**: for `k < n`,
`D_cc^→(F_k) < n - log₂ V(n, ⌊(n - k - 1) / 2⌋) + log₂ n + 1`. -/
theorem theorem29_fk_oneWay_upper {n k : ℕ} (hk : k < n) :
    (oneWayComplexity (fk n k) : ℝ) <
      (n : ℝ) - Real.logb 2 (hammingBallVol n ((n - k - 1) / 2)) + Real.logb 2 n + 1 := by
  obtain ⟨K, P, hK1, hP, hbound⟩ := theorem29_fk_message_upper hk
  have h1 : (oneWayComplexity (fk n k) : ℝ) ≤ (Nat.clog 2 K : ℝ) := by
    exact_mod_cast oneWayComplexity_le_clog_of_messageProtocol P hP
  have h2 := clog_two_lt_logb_add_one hK1
  linarith

/-- Compiling witness showing the `+ 1` ceiling rounding in `theorem29_fk_oneWay_upper` is
genuinely needed when passing from `log₂ K` to `⌈log₂ K⌉`: at `n = 7, R = 2, K = 17`,
`log₂ 17 ≤ 7 - log₂ V(7, 2) + log₂ 7` yet `⌈log₂ 17⌉ = 5 > 7 - log₂ V(7, 2) + log₂ 7`. -/
theorem theorem29_rounding_gap_witness :
    Real.logb 2 (17 : ℕ) ≤ (7 : ℝ) - Real.logb 2 (hammingBallVol 7 2) + Real.logb 2 (7 : ℕ) ∧
    (7 : ℝ) - Real.logb 2 (hammingBallVol 7 2) + Real.logb 2 (7 : ℕ) < (Nat.clog 2 17 : ℝ) := by
  have hV : hammingBallVol 7 2 = 29 := by decide
  have hclog : Nat.clog 2 17 = 5 := by decide
  rw [hV, hclog]
  constructor
  · have hmul : (17 : ℝ) * 29 ≤ 7 * (2 : ℝ) ^ (7 : ℕ) := by norm_num
    have hlog := Real.logb_le_logb_of_le (by norm_num : (1 : ℝ) < 2) (by norm_num) hmul
    rw [Real.logb_mul (by norm_num) (by norm_num), Real.logb_mul (by norm_num) (by positivity),
      Real.logb_pow, Real.logb_self_eq_one (by norm_num), mul_one] at hlog
    push_cast at hlog ⊢; linarith
  · have hmul : (7 : ℝ) * (2 : ℝ) ^ (7 : ℕ) < (2 : ℝ) ^ (5 : ℕ) * 29 := by norm_num
    have hlog := Real.logb_lt_logb (by norm_num : (1 : ℝ) < 2) (by positivity) hmul
    rw [Real.logb_mul (by norm_num) (by positivity), Real.logb_mul (by positivity) (by norm_num),
      Real.logb_pow, Real.logb_pow, Real.logb_self_eq_one (by norm_num), mul_one, mul_one] at hlog
    push_cast at hlog ⊢; linarith

/-! ### Corollary 30: Linear-Regime Separations (`k = ⌊c n⌋`, `0 < c < 1`) -/

/-- Strict concavity inequality used in Corollary 30: `1 - H((1 - c) / 2) < c` for `0 < c < 1`. -/
theorem one_sub_binEntropy_half_sub_lt {c : ℝ} (hc0 : 0 < c) (hc1 : c < 1) :
    1 - binEntropy ((1 - c) / 2) < c := by
  have hconc := Real.strictConcaveOn_qaryEntropyBase (q := 2) le_rfl
  have hx : (1 / 2 : ℝ) ∈ Set.Icc (0 : ℝ) 1 := by norm_num
  have hy : (0 : ℝ) ∈ Set.Icc (0 : ℝ) 1 := by norm_num
  have h := hconc.2 hx hy (by norm_num) (by linarith : (0 : ℝ) < 1 - c) hc0 (by ring)
  simp only [smul_eq_mul, mul_zero, add_zero, Real.qaryEntropyBase_two_half,
    Real.qaryEntropyBase_zero, mul_one] at h
  have harg : (1 - c) * (1 / 2 : ℝ) = (1 - c) / 2 := by ring
  rw [harg] at h
  change 1 - c < binEntropy ((1 - c) / 2) at h
  linarith

/-- **Corollary 30 (Complexity separation)**: for any constant `0 < c < 1` and `k n = ⌊c n⌋`,
eventually `NADT^⊕(f_{k n}) = DT^⊕(f_{k n}) = k n + 1`,
`D_cc^→(F_{k n}) ≤ (1 - H((1 - c) / 2)) n + O(log n)`, and in particular
`D_cc^→(F_{k n}) < NADT^⊕(f_{k n})`. -/
theorem corollary30_linear_gap {c : ℝ} (hc0 : 0 < c) (hc1 : c < 1) :
    let k : ℕ → ℕ := fun n => ⌊c * (n : ℝ)⌋₊
    (∀ᶠ n : ℕ in atTop,
      nadtComplexity (fk n (k n)) = k n + 1 ∧ pdtComplexity (fk n (k n)) = k n + 1) ∧
    (∃ C : ℝ, ∀ᶠ n : ℕ in atTop,
      (oneWayComplexity (fk n (k n)) : ℝ) ≤
        (1 - binEntropy ((1 - c) / 2)) * (n : ℝ) + C * Real.log n) ∧
    (∀ᶠ n : ℕ in atTop, oneWayComplexity (fk n (k n)) < nadtComplexity (fk n (k n))) := by
  intro k
  have hk_lt : ∀ᶠ n : ℕ in atTop, k n < n := by
    filter_upwards [eventually_ge_atTop 1] with n hn
    have hn_pos : (0 : ℝ) < n := by positivity
    have hfl : (k n : ℝ) ≤ c * (n : ℝ) := Nat.floor_le (by positivity)
    have hlt : (k n : ℝ) < (n : ℝ) := hfl.trans_lt (by nlinarith)
    exact_mod_cast hlt
  have hpart1 : ∀ᶠ n : ℕ in atTop,
      nadtComplexity (fk n (k n)) = k n + 1 ∧ pdtComplexity (fk n (k n)) = k n + 1 := by
    filter_upwards [hk_lt] with n hn
    exact theorem26_fk_complexity hn
  let R : ℕ → ℕ := fun n => (n - k n - 1) / 2
  let c' : ℝ := (1 - c) / 2
  have hc'0 : 0 < c' := by dsimp [c']; linarith
  have hc'1 : c' < 1 := by dsimp [c']; linarith
  let α : ℕ → ℝ := fun n => (R n : ℝ) / (n : ℝ) - c'
  have hα_bound : ∀ᶠ n : ℕ in atTop, |α n| ≤ 2 / (n : ℝ) := by
    filter_upwards [hk_lt, eventually_ge_atTop 2] with n hkn hn2
    have hn_pos : (0 : ℝ) < n := by positivity
    have hfl_le : (k n : ℝ) ≤ c * (n : ℝ) := Nat.floor_le (by positivity)
    have hfl_gt : c * (n : ℝ) - 1 < (k n : ℝ) := by
      have := Nat.lt_floor_add_one (c * (n : ℝ)); linarith
    have hR_le : 2 * R n ≤ n - k n - 1 := Nat.mul_div_le (n - k n - 1) 2
    have hR_ge : n - k n - 1 ≤ 2 * R n + 1 := by dsimp [R]; omega
    have hsub_cast : ((n - k n - 1 : ℕ) : ℝ) = (n : ℝ) - (k n : ℝ) - 1 := by
      rw [Nat.cast_sub (by omega), Nat.cast_sub (by omega), Nat.cast_one]
    have hR_upper : (R n : ℝ) ≤ c' * (n : ℝ) := by
      have h1 : 2 * (R n : ℝ) ≤ (n : ℝ) - (k n : ℝ) - 1 := by
        rw [← hsub_cast]; exact_mod_cast hR_le
      dsimp [c']; linarith
    have hR_lower : c' * (n : ℝ) - 2 ≤ (R n : ℝ) := by
      have h1 : (n : ℝ) - (k n : ℝ) - 1 ≤ 2 * (R n : ℝ) + 1 := by
        rw [← hsub_cast]; exact_mod_cast hR_ge
      dsimp [c']; linarith
    have hdiv_le : (R n : ℝ) / (n : ℝ) ≤ c' := (div_le_iff₀ hn_pos).mpr hR_upper
    have hdiv_ge : c' - 2 / (n : ℝ) ≤ (R n : ℝ) / (n : ℝ) := by
      rw [le_div_iff₀ hn_pos]; field_simp [hn_pos.ne']; linarith
    rw [abs_le]; dsimp [α]; constructor <;> linarith
  have hα_tendsto : Tendsto α atTop (nhds 0) := by
    refine squeeze_zero_norm' hα_bound ?_
    have h := (tendsto_one_div_atTop_nhds_zero_nat (𝕜 := ℝ)).const_mul 2
    simpa [div_eq_mul_inv] using h
  obtain ⟨M, hM⟩ := (lemma13_binEntropy_perturbation hc'0 hc'1 hα_tendsto).bound
  let M' : ℝ := max M 0
  have hM'_nn : 0 ≤ M' := le_max_right M 0
  have hlog2_pos : 0 < Real.log 2 := Real.log_pos (by norm_num)
  let C : ℝ := 4 / Real.log 2 + 2 * M' + 2
  have hpart2 : ∀ᶠ n : ℕ in atTop,
      (oneWayComplexity (fk n (k n)) : ℝ) ≤
        (1 - binEntropy c') * (n : ℝ) + C * Real.log n := by
    have hlog_ge1 : ∀ᶠ n : ℕ in atTop, (1 : ℝ) ≤ Real.log n := by
      filter_upwards [tendsto_natCast_atTop_atTop.eventually_ge_atTop (Real.exp 1)] with n hn
      exact (Real.log_exp 1).symm.trans_le (Real.log_le_log (Real.exp_pos 1) hn)
    filter_upwards [hk_lt, hM, hα_bound, hlog_ge1, eventually_ge_atTop 4] with
      n hkn hMn hαn hlog1 hn4
    have hn_pos : (0 : ℝ) < n := by positivity
    have hup := theorem29_fk_oneWay_upper hkn
    have hVlower := TauCeti.rpow_qaryEntropyBase_div_le_hammingBallVolume
      (q := 2) (n := n) (r := R n) le_rfl (by omega) (by dsimp [R]; omega)
    rw [← hammingBallVol_eq_paperLib] at hVlower
    have hlogV : (n : ℝ) * binEntropy ((R n : ℝ) / (n : ℝ)) - Real.logb 2 ((n : ℝ) + 1) ≤
        Real.logb 2 (hammingBallVol n (R n)) := by
      have hlog := Real.logb_le_logb_of_le (by norm_num : (1 : ℝ) < 2) (by positivity) hVlower
      rw [Real.logb_div (by positivity) (by positivity), Nat.cast_ofNat,
        Real.logb_rpow (by norm_num) (by norm_num)] at hlog
      exact hlog
    have hEnt_diff : binEntropy c' - binEntropy ((R n : ℝ) / (n : ℝ)) ≤ 2 * M' / (n : ℝ) := by
      have hrew : c' + α n = (R n : ℝ) / (n : ℝ) := by dsimp [α]; ring
      rw [hrew, Real.norm_eq_abs, Real.norm_eq_abs] at hMn
      calc
        binEntropy c' - binEntropy ((R n : ℝ) / (n : ℝ))
            ≤ |binEntropy ((R n : ℝ) / (n : ℝ)) - binEntropy c'| := by
              rw [abs_sub_comm]; exact le_abs_self _
        _ ≤ M * |α n| := hMn
        _ ≤ M' * |α n| := mul_le_mul_of_nonneg_right (le_max_left M 0) (abs_nonneg _)
        _ ≤ M' * (2 / (n : ℝ)) := mul_le_mul_of_nonneg_left hαn hM'_nn
        _ = 2 * M' / (n : ℝ) := by ring
    have hnH : binEntropy c' * (n : ℝ) - 2 * M' ≤ (n : ℝ) * binEntropy ((R n : ℝ) / (n : ℝ)) := by
      have hm := mul_le_mul_of_nonneg_left hEnt_diff hn_pos.le
      rw [mul_sub, show (n : ℝ) * (2 * M' / (n : ℝ)) = 2 * M' by field_simp [hn_pos.ne']] at hm
      linarith
    have hlogb_n1 : Real.logb 2 ((n : ℝ) + 1) ≤ 2 * Real.log n / Real.log 2 := by
      have hle : (n : ℝ) + 1 ≤ (n : ℝ) ^ 2 := by
        have h4 : (4 : ℝ) ≤ n := by exact_mod_cast hn4
        nlinarith
      rw [Real.logb]
      have h1 : Real.log ((n : ℝ) + 1) ≤ Real.log ((n : ℝ) ^ 2) :=
        Real.log_le_log (by positivity) hle
      rw [Real.log_pow] at h1
      push_cast at h1
      exact div_le_div_of_nonneg_right (by linarith) hlog2_pos.le
    have hlogb_n : Real.logb 2 n ≤ 2 * Real.log n / Real.log 2 := by
      rw [Real.logb]
      exact div_le_div_of_nonneg_right (by linarith) hlog2_pos.le
    have hC_bound : 2 * M' + 4 * Real.log n / Real.log 2 + 1 ≤ C * Real.log n := by
      dsimp [C]
      have h1 : 2 * M' ≤ 2 * M' * Real.log n := by nlinarith
      have h2 : (1 : ℝ) ≤ 2 * Real.log n := by linarith
      have h3 : 4 * Real.log n / Real.log 2 = 4 / Real.log 2 * Real.log n := by ring
      linarith
    dsimp only [R] at hlogV hnH
    have hstep1 : (1 - binEntropy c') * (n : ℝ) = (n : ℝ) - binEntropy c' * (n : ℝ) := by ring
    have hsum_log : 2 * Real.log n / Real.log 2 + 2 * Real.log n / Real.log 2 =
        4 * Real.log n / Real.log 2 := by ring
    linarith
  have hpart3 : ∀ᶠ n : ℕ in atTop, oneWayComplexity (fk n (k n)) < nadtComplexity (fk n (k n)) := by
    have hgap : 0 < c - (1 - binEntropy c') := by
      linarith [one_sub_binEntropy_half_sub_lt hc0 hc1]
    have hlog_div : Tendsto (fun n : ℕ => C * (Real.log n / (n : ℝ))) atTop (nhds 0) := by
      have h1 : Tendsto (fun x : ℝ => Real.log x / x) atTop (nhds 0) := by
        simpa using Real.tendsto_pow_log_div_mul_add_atTop 1 0 1 one_ne_zero
      simpa using (h1.comp tendsto_natCast_atTop_atTop).const_mul C
    have hev := hlog_div.eventually (gt_mem_nhds (by linarith : 0 < (c - (1 - binEntropy c')) / 2))
    filter_upwards [hpart1, hpart2, hev, eventually_ge_atTop 1] with n ⟨hnadt, _⟩ hcc hsmall hn1
    have hn_pos : (0 : ℝ) < n := by positivity
    have hClog : C * Real.log n < ((c - (1 - binEntropy c')) / 2) * (n : ℝ) := by
      have h1 := (div_lt_iff₀ hn_pos).mp (by
        calc
          C * Real.log n / (n : ℝ) = C * (Real.log n / (n : ℝ)) := by ring
          _ < (c - (1 - binEntropy c')) / 2 := hsmall)
      exact h1
    have hkn_gt : c * (n : ℝ) < (k n : ℝ) + 1 := Nat.lt_floor_add_one (c * (n : ℝ))
    have hlt_real : (oneWayComplexity (fk n (k n)) : ℝ) < ((k n + 1 : ℕ) : ℝ) := by
      have hmid : (1 - binEntropy c') * (n : ℝ) + ((c - (1 - binEntropy c')) / 2) * (n : ℝ) <
          c * (n : ℝ) := by nlinarith
      push_cast; linarith
    rw [hnadt]
    exact_mod_cast hlt_real
  exact ⟨hpart1, ⟨C, hpart2⟩, hpart3⟩

/-- **Corollary 30 (Undefined inputs, `c < 1/2`)**:
`2^n - undefCount (fk n ⌊c n⌋) = O(2^(H(c) n) / √n)`. -/
theorem corollary30_undef_lt_half {c : ℝ} (hc0 : 0 < c) (hc1 : c < 1 / 2) :
    (fun n : ℕ => (2 : ℝ) ^ n - (undefCount (fk n ⌊c * (n : ℝ)⌋₊) : ℝ)) =O[atTop]
      (fun n : ℕ => (2 : ℝ) ^ (binEntropy c * (n : ℝ)) / Real.sqrt n) := by
  have h1 := lemma11_hammingBallVol_bigO hc0 hc1
  have h1_const : (fun _ : ℕ => (1 : ℝ)) =O[atTop]
      (fun n : ℕ => (2 : ℝ) ^ (binEntropy c * (n : ℝ)) / Real.sqrt n) := by
    have hHpos : 0 < binEntropy c := Real.qaryEntropyBase_pos (q := 2) le_rfl hc0 (by linarith)
    have htend : Tendsto (fun n : ℕ => Real.sqrt n / (2 : ℝ) ^ (binEntropy c * (n : ℝ)))
        atTop (nhds 0) := by
      have hpow : Tendsto
          (fun x : ℝ => x ^ ((1 : ℝ) / 2) * Real.exp (-(binEntropy c * Real.log 2) * x))
          atTop (nhds 0) := by
        have h := tendsto_rpow_mul_exp_neg_mul_atTop_nhds_zero ((1 : ℝ) / 2)
          (binEntropy c * Real.log 2) (mul_pos hHpos (Real.log_pos (by norm_num)))
        simpa [neg_mul] using h
      refine (hpow.comp tendsto_natCast_atTop_atTop).congr' ?_
      filter_upwards [eventually_ge_atTop 1] with n hn
      simp only [Function.comp_def]
      rw [Real.sqrt_eq_rpow, Real.rpow_def_of_pos (by norm_num : (0 : ℝ) < 2),
        eq_div_iff (Real.exp_pos _).ne', mul_assoc, ← Real.exp_add]
      have h0 : -(binEntropy c * Real.log 2) * (n : ℝ) +
          Real.log 2 * (binEntropy c * (n : ℝ)) = 0 := by ring
      rw [h0, Real.exp_zero, mul_one]
    have hev := htend.eventually (gt_mem_nhds zero_lt_one)
    rw [Asymptotics.isBigO_iff]
    refine ⟨1, ?_⟩
    filter_upwards [hev, eventually_ge_atTop 1] with n hlt hn
    have hpos : 0 < (2 : ℝ) ^ (binEntropy c * (n : ℝ)) := by positivity
    have hle : Real.sqrt n ≤ (2 : ℝ) ^ (binEntropy c * (n : ℝ)) :=
      ((div_lt_one hpos).mp hlt).le
    rw [Real.norm_of_nonneg zero_le_one, Real.norm_of_nonneg (by positivity), one_mul]
    exact (one_le_div (Real.sqrt_pos.mpr (by positivity))).mpr hle
  refine (h1.add h1_const).congr' ?_ EventuallyEq.rfl
  filter_upwards [eventually_ge_atTop 1] with n hn
  have hk_lt : ⌊c * (n : ℝ)⌋₊ < n := by
    have hfl : (⌊c * (n : ℝ)⌋₊ : ℝ) ≤ c * (n : ℝ) := Nat.floor_le (by positivity)
    have hn_pos : (0 : ℝ) < n := by positivity
    have hlt : (⌊c * (n : ℝ)⌋₊ : ℝ) < (n : ℝ) := hfl.trans_lt (by nlinarith)
    exact_mod_cast hlt
  have heq := undefCount_fk_add hk_lt
  have hcast : (undefCount (fk n ⌊c * (n : ℝ)⌋₊) : ℝ) +
      (hammingBallVol n ⌊c * (n : ℝ)⌋₊ : ℝ) + 1 = (2 : ℝ) ^ n := by exact_mod_cast heq
  linarith

/-- **Corollary 30 (Undefined inputs, `c = 1/2`)**:
`undefCount (fk n ⌊n / 2⌋) / 2^(n - 1) → 1` as `n → ∞`. -/
theorem corollary30_undef_half :
    Tendsto (fun n : ℕ => (undefCount (fk n ⌊(1 / 2 : ℝ) * (n : ℝ)⌋₊) : ℝ) /
      (2 : ℝ) ^ (n - 1)) atTop (nhds 1) := by
  have hchoose := lemma11_choose_bigO (c := 1 / 2) (by norm_num) (by norm_num)
  obtain ⟨M, hM⟩ := hchoose.bound
  have hdiff : ∀ᶠ n : ℕ in atTop,
      |(undefCount (fk n ⌊(1 / 2 : ℝ) * (n : ℝ)⌋₊) : ℝ) / (2 : ℝ) ^ (n - 1) - 1| ≤
        (2 * max M 0 + 1) / Real.sqrt n := by
    filter_upwards [hM, eventually_ge_atTop 2] with n hMn hn2
    have hfl_eq : ⌊(1 / 2 : ℝ) * (n : ℝ)⌋₊ = n / 2 := by
      rw [Nat.floor_eq_iff (by positivity)]
      constructor
      · have : 2 * (n / 2) ≤ n := Nat.mul_div_le n 2
        have h : 2 * ((n / 2 : ℕ) : ℝ) ≤ (n : ℝ) := by exact_mod_cast this
        linarith
      · have : n < 2 * (n / 2 + 1) := by omega
        have h : (n : ℝ) < 2 * (((n / 2 : ℕ) : ℝ) + 1) := by exact_mod_cast this
        linarith
    have hk_lt : ⌊(1 / 2 : ℝ) * (n : ℝ)⌋₊ < n := by rw [hfl_eq]; omega
    have heq : (undefCount (fk n ⌊(1 / 2 : ℝ) * (n : ℝ)⌋₊) : ℝ) +
        (hammingBallVol n (n / 2) : ℝ) + 1 = (2 : ℝ) ^ n := by
      have h := undefCount_fk_add hk_lt
      rw [hfl_eq] at h
      have h' : (undefCount (fk n (n / 2)) : ℝ) + (hammingBallVol n (n / 2) : ℝ) + 1 =
          (2 : ℝ) ^ n := by exact_mod_cast h
      rwa [hfl_eq]
    have hV_close : |(hammingBallVol n (n / 2) : ℝ) - (2 : ℝ) ^ (n - 1)| ≤
        (Nat.choose n (n / 2) : ℝ) := by
      rcases Nat.even_or_odd n with ⟨m, rfl⟩ | ⟨m, rfl⟩
      · obtain ⟨k, rfl⟩ : ∃ k, m = k + 1 := ⟨m - 1, by omega⟩
        have hm_div : (k + 1 + (k + 1)) / 2 = k + 1 := by omega
        have h2m : k + 1 + (k + 1) = 2 * (k + 1) := by ring
        rw [hm_div, h2m]
        have hvol_prev := hammingBallVol_even_half k
        have hvol_step : hammingBallVol (2 * (k + 1)) (k + 1) =
            hammingBallVol (2 * (k + 1)) k + (2 * (k + 1)).choose (k + 1) := by
          exact hammingBallVol_succ _ _
        have hvol : 2 * hammingBallVol (2 * (k + 1)) (k + 1) =
            2 ^ (2 * (k + 1)) + (2 * (k + 1)).choose (k + 1) := by omega
        have hcast : 2 * (hammingBallVol (2 * (k + 1)) (k + 1) : ℝ) =
            (2 : ℝ) ^ (2 * (k + 1)) + (Nat.choose (2 * (k + 1)) (k + 1) : ℝ) := by
          exact_mod_cast hvol
        have hpow : (2 : ℝ) ^ (2 * (k + 1)) = 2 * (2 : ℝ) ^ (2 * (k + 1) - 1) := by
          rw [← pow_succ', show 2 * (k + 1) - 1 + 1 = 2 * (k + 1) by omega]
        rw [abs_le]
        constructor <;> linarith [Nat.cast_nonneg (α := ℝ) (Nat.choose (2 * (k + 1)) (k + 1))]
      · have hm_div : (2 * m + 1) / 2 = m := by omega
        rw [hm_div, show 2 * m + 1 - 1 = 2 * m by omega]
        have hvol := hammingBallVol_odd_half m
        have hcast : (hammingBallVol (2 * m + 1) m : ℝ) = (2 : ℝ) ^ (2 * m) := by
          exact_mod_cast hvol
        rw [hcast, sub_self, abs_zero]
        exact Nat.cast_nonneg _
    have hpow_eq : (2 : ℝ) ^ n = 2 * (2 : ℝ) ^ (n - 1) := by
      rw [← pow_succ', show n - 1 + 1 = n by omega]
    have hM_bound : (Nat.choose n (n / 2) : ℝ) ≤ max M 0 * ((2 : ℝ) ^ n / Real.sqrt n) := by
      rw [hfl_eq, binEntropy_eq_qary, Real.qaryEntropyBase_two_half, one_mul, Real.rpow_natCast,
        Real.norm_of_nonneg (Nat.cast_nonneg _), Real.norm_of_nonneg (by positivity)] at hMn
      exact hMn.trans (mul_le_mul_of_nonneg_right (le_max_left M 0) (by positivity))
    have h2pos : (0 : ℝ) < (2 : ℝ) ^ (n - 1) := by positivity
    have hsqrt_le : Real.sqrt n ≤ (2 : ℝ) ^ (n - 1) := by
      have h1 : Real.sqrt n ≤ (n : ℝ) := by
        rw [Real.sqrt_le_left (Nat.cast_nonneg n)]
        have : (2 : ℝ) ≤ n := by exact_mod_cast hn2
        nlinarith
      have h2 : n ≤ 2 ^ (n - 1) := by
        have : ∀ m : ℕ, 1 ≤ m → m + 1 ≤ 2 ^ m := by
          intro m hm
          induction m with
          | zero => omega
          | succ k ih =>
            by_cases hk0 : k = 0
            · subst hk0; decide
            · have := ih (by omega); rw [pow_succ]; omega
        have := this (n - 1) (by omega)
        omega
      exact h1.trans (by exact_mod_cast h2)
    have hnum : |(undefCount (fk n ⌊(1 / 2 : ℝ) * (n : ℝ)⌋₊) : ℝ) - (2 : ℝ) ^ (n - 1)| ≤
        (Nat.choose n (n / 2) : ℝ) + 1 := by
      have hsub : (undefCount (fk n ⌊(1 / 2 : ℝ) * (n : ℝ)⌋₊) : ℝ) - (2 : ℝ) ^ (n - 1) =
          -((hammingBallVol n (n / 2) : ℝ) - (2 : ℝ) ^ (n - 1)) - 1 := by linarith
      rw [hsub]
      calc
        |-((hammingBallVol n (n / 2) : ℝ) - (2 : ℝ) ^ (n - 1)) - 1|
            ≤ |-((hammingBallVol n (n / 2) : ℝ) - (2 : ℝ) ^ (n - 1))| + |(-1 : ℝ)| := by
              simpa [sub_eq_add_neg] using
                abs_add_le (-((hammingBallVol n (n / 2) : ℝ) - (2 : ℝ) ^ (n - 1))) (-1)
        _ = |(hammingBallVol n (n / 2) : ℝ) - (2 : ℝ) ^ (n - 1)| + 1 := by
              rw [abs_neg, abs_neg, abs_one]
        _ ≤ (Nat.choose n (n / 2) : ℝ) + 1 := by linarith
    have hdiv_eq :
        |(undefCount (fk n ⌊(1 / 2 : ℝ) * (n : ℝ)⌋₊) : ℝ) / (2 : ℝ) ^ (n - 1) - 1| =
          |(undefCount (fk n ⌊(1 / 2 : ℝ) * (n : ℝ)⌋₊) : ℝ) - (2 : ℝ) ^ (n - 1)| /
            (2 : ℝ) ^ (n - 1) := by
      rw [show (undefCount (fk n ⌊(1 / 2 : ℝ) * (n : ℝ)⌋₊) : ℝ) / (2 : ℝ) ^ (n - 1) - 1 =
          ((undefCount (fk n ⌊(1 / 2 : ℝ) * (n : ℝ)⌋₊) : ℝ) - (2 : ℝ) ^ (n - 1)) /
            (2 : ℝ) ^ (n - 1) by field_simp [h2pos.ne'], abs_div, abs_of_pos h2pos]
    rw [hdiv_eq]
    calc
      |(undefCount (fk n ⌊(1 / 2 : ℝ) * (n : ℝ)⌋₊) : ℝ) - (2 : ℝ) ^ (n - 1)| / (2 : ℝ) ^ (n - 1)
          ≤ ((Nat.choose n (n / 2) : ℝ) + 1) / (2 : ℝ) ^ (n - 1) :=
            div_le_div_of_nonneg_right hnum h2pos.le
      _ ≤ (max M 0 * ((2 : ℝ) ^ n / Real.sqrt n) + 1) / (2 : ℝ) ^ (n - 1) :=
            div_le_div_of_nonneg_right (by linarith) h2pos.le
      _ = 2 * max M 0 / Real.sqrt n + 1 / (2 : ℝ) ^ (n - 1) := by
            rw [hpow_eq]
            field_simp [h2pos.ne', (Real.sqrt_pos.mpr (by positivity : (0 : ℝ) < n)).ne']
      _ ≤ 2 * max M 0 / Real.sqrt n + 1 / Real.sqrt n := by
            gcongr
      _ = (2 * max M 0 + 1) / Real.sqrt n := by ring
  have hzero : Tendsto (fun n : ℕ =>
      (undefCount (fk n ⌊(1 / 2 : ℝ) * (n : ℝ)⌋₊) : ℝ) / (2 : ℝ) ^ (n - 1) - 1)
      atTop (nhds 0) := by
    refine squeeze_zero_norm' hdiff ?_
    have hsqrt : Tendsto (fun n : ℕ => Real.sqrt n) atTop atTop :=
      Real.tendsto_sqrt_atTop.comp tendsto_natCast_atTop_atTop
    have hinv := tendsto_const_nhds (x := 2 * max M 0 + 1) |>.div_atTop hsqrt
    exact hinv
  simpa using hzero.add_const (1 : ℝ)

/-- **Corollary 30 (Undefined inputs, `c > 1/2`)**:
`undefCount (fk n ⌊c n⌋) = O(2^(H(1 - c) n) / √n)`. -/
theorem corollary30_undef_gt_half {c : ℝ} (hc0 : 1 / 2 < c) (hc1 : c < 1) :
    (fun n : ℕ => (undefCount (fk n ⌊c * (n : ℝ)⌋₊) : ℝ)) =O[atTop]
      (fun n : ℕ => (2 : ℝ) ^ (binEntropy (1 - c) * (n : ℝ)) / Real.sqrt n) := by
  have hball := lemma11_hammingBallVol_bigO (c := 1 - c) (by linarith) (by linarith)
  refine Asymptotics.IsBigO.trans ?_ hball
  rw [Asymptotics.isBigO_iff]
  refine ⟨1, ?_⟩
  filter_upwards [eventually_ge_atTop 1] with n hn
  have hn_pos : (0 : ℝ) < n := by positivity
  have hk_lt : ⌊c * (n : ℝ)⌋₊ < n := by
    have hfl : (⌊c * (n : ℝ)⌋₊ : ℝ) ≤ c * (n : ℝ) := Nat.floor_le (by positivity)
    have hlt : (⌊c * (n : ℝ)⌋₊ : ℝ) < (n : ℝ) := hfl.trans_lt (by nlinarith)
    exact_mod_cast hlt
  have hr_le : n - ⌊c * (n : ℝ)⌋₊ - 1 ≤ ⌊(1 - c) * (n : ℝ)⌋₊ := by
    rw [Nat.le_floor_iff (by positivity)]
    have hfl : c * (n : ℝ) - 1 < (⌊c * (n : ℝ)⌋₊ : ℝ) := by
      have := Nat.lt_floor_add_one (c * (n : ℝ)); linarith
    have hcast : ((n - ⌊c * (n : ℝ)⌋₊ - 1 : ℕ) : ℝ) = (n : ℝ) - (⌊c * (n : ℝ)⌋₊ : ℝ) - 1 := by
      rw [Nat.cast_sub (by omega), Nat.cast_sub (by omega), Nat.cast_one]
    rw [hcast]; linarith
  have hmono : hammingBallVol n (n - ⌊c * (n : ℝ)⌋₊ - 1) ≤
      hammingBallVol n ⌊(1 - c) * (n : ℝ)⌋₊ := by
    rw [hammingBallVol_eq_sum]
    exact Finset.sum_le_sum_of_subset (Finset.range_mono (Nat.succ_le_succ hr_le))
  rw [undefCount_fk hk_lt, Real.norm_of_nonneg (Nat.cast_nonneg _),
    Real.norm_of_nonneg (Nat.cast_nonneg _), one_mul]
  exact_mod_cast (Nat.sub_le _ 1).trans hmono

/-! ### Corollary 31: Largest Gap (`k = Θ(√(n log n))`) -/

/-- **Corollary 31 (Complexity separation)**: for any constant `C > 0` and
`k n = ⌊C √(n log n)⌋`, eventually `NADT^⊕(f_{k n}) = DT^⊕(f_{k n}) = k n + 1` (hence
`Θ(√(n log n))`) while `D_cc^→(F_{k n}) = O(log n)`. -/
theorem corollary31_sqrt_log_gap {C : ℝ} (hC : 0 < C) :
    let k : ℕ → ℕ := fun n => ⌊C * Real.sqrt ((n : ℝ) * Real.log n)⌋₊
    (∀ᶠ n : ℕ in atTop,
      nadtComplexity (fk n (k n)) = k n + 1 ∧ pdtComplexity (fk n (k n)) = k n + 1) ∧
    ((fun n : ℕ => (oneWayComplexity (fk n (k n)) : ℝ)) =O[atTop]
      (fun n : ℕ => Real.log n)) := by
  intro k
  have htend : Tendsto (fun n : ℕ => C * (Real.sqrt ((n : ℝ) * Real.log n) / (n : ℝ)))
      atTop (nhds 0) := by
    have h1 : Tendsto (fun x : ℝ => Real.log x / x) atTop (nhds 0) := by
      simpa using Real.tendsto_pow_log_div_mul_add_atTop 1 0 1 one_ne_zero
    have h2 : Tendsto (fun n : ℕ => Real.sqrt ((n : ℝ) * Real.log n) / (n : ℝ)) atTop (nhds 0) := by
      have hcomp := (Real.continuous_sqrt.tendsto 0).comp (h1.comp tendsto_natCast_atTop_atTop)
      have h2' : Tendsto (fun n : ℕ => Real.sqrt (Real.log (n : ℝ) / (n : ℝ))) atTop (nhds 0) := by
        simpa only [Function.comp_def, Real.sqrt_zero] using hcomp
      refine h2'.congr' ?_
      filter_upwards [eventually_ge_atTop 1] with n hn
      have hn_pos : (0 : ℝ) < n := by positivity
      have hlog_nn : 0 ≤ Real.log (n : ℝ) := Real.log_nonneg (by exact_mod_cast hn)
      rw [Real.sqrt_div hlog_nn, Real.sqrt_mul hn_pos.le]
      field_simp [Real.sqrt_ne_zero'.mpr hn_pos]
      rw [Real.sq_sqrt hn_pos.le]
    simpa using h2.const_mul C
  have hev_small := htend.eventually (gt_mem_nhds (by norm_num : (0 : ℝ) < 1 / 4))
  have hk_lt : ∀ᶠ n : ℕ in atTop, k n < n := by
    filter_upwards [hev_small, eventually_ge_atTop 4] with n hsmall hn4
    have hn_pos : (0 : ℝ) < n := by positivity
    have hfl : (k n : ℝ) ≤ C * Real.sqrt ((n : ℝ) * Real.log n) := Nat.floor_le (by positivity)
    have hlt : C * Real.sqrt ((n : ℝ) * Real.log n) < (n : ℝ) / 4 := by
      have h := (div_lt_iff₀ hn_pos).mp (by
        calc
          C * Real.sqrt ((n : ℝ) * Real.log n) / (n : ℝ)
              = C * (Real.sqrt ((n : ℝ) * Real.log n) / (n : ℝ)) := by ring
          _ < 1 / 4 := hsmall)
      linarith
    have hlt' : (k n : ℝ) < (n : ℝ) := hfl.trans_lt (by linarith)
    exact_mod_cast hlt'
  have hpart1 : ∀ᶠ n : ℕ in atTop,
      nadtComplexity (fk n (k n)) = k n + 1 ∧ pdtComplexity (fk n (k n)) = k n + 1 := by
    filter_upwards [hk_lt] with n hkn
    exact theorem26_fk_complexity hkn
  -- Use Lemma 12 at constant `C' = C + 1` so `n/2 - ⌊C' √(n log n)⌋ ≤ (n - k n - 1) / 2`.
  obtain ⟨d, hd⟩ := lemma12_hammingBallVol_lower (C := C + 1) (by positivity)
  have hlog2_pos : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hev_big : ∀ᶠ n : ℕ in atTop, (4 : ℝ) ≤ Real.sqrt ((n : ℝ) * Real.log n) := by
    have hlog_ge1 : ∀ᶠ n : ℕ in atTop, (1 : ℝ) ≤ Real.log (n : ℝ) := by
      filter_upwards [tendsto_natCast_atTop_atTop.eventually_ge_atTop (Real.exp 1)] with n hn
      exact (Real.log_exp 1).symm.trans_le (Real.log_le_log (Real.exp_pos 1) hn)
    filter_upwards [hlog_ge1, eventually_ge_atTop 16] with n hlog hn16
    have h1 : (16 : ℝ) ≤ (n : ℝ) * Real.log n := by
      have h16 : (16 : ℝ) ≤ n := by exact_mod_cast hn16
      nlinarith
    rw [show (4 : ℝ) = Real.sqrt (4 ^ 2) by rw [Real.sqrt_sq (by norm_num)],
      show (4 : ℝ) ^ 2 = 16 by norm_num]
    exact Real.sqrt_le_sqrt h1
  have hpart2 : (fun n : ℕ => (oneWayComplexity (fk n (k n)) : ℝ)) =O[atTop]
      (fun n : ℕ => Real.log n) := by
    rw [Asymptotics.isBigO_iff]
    refine ⟨((d : ℝ) + 1) / Real.log 2 + 1, ?_⟩
    have hlog_ge1 : ∀ᶠ n : ℕ in atTop, (1 : ℝ) ≤ Real.log (n : ℝ) := by
      filter_upwards [tendsto_natCast_atTop_atTop.eventually_ge_atTop (Real.exp 1)] with n hn
      exact (Real.log_exp 1).symm.trans_le (Real.log_le_log (Real.exp_pos 1) hn)
    filter_upwards [hk_lt, hd, hev_big, hlog_ge1, eventually_ge_atTop 4] with
      n hkn hdn hbig hlog1 hn4
    have hn_pos : (0 : ℝ) < n := by positivity
    have hr_le : n / 2 - ⌊(C + 1) * Real.sqrt ((n : ℝ) * Real.log n)⌋₊ ≤
        (n - k n - 1) / 2 := by
      have h1 : (k n : ℝ) + 3 ≤ 2 * (⌊(C + 1) * Real.sqrt ((n : ℝ) * Real.log n)⌋₊ : ℝ) := by
        have hfl1 : (k n : ℝ) ≤ C * Real.sqrt ((n : ℝ) * Real.log n) := Nat.floor_le (by positivity)
        have hfl2 : (C + 1) * Real.sqrt ((n : ℝ) * Real.log n) - 1 <
            (⌊(C + 1) * Real.sqrt ((n : ℝ) * Real.log n)⌋₊ : ℝ) := by
          have := Nat.lt_floor_add_one ((C + 1) * Real.sqrt ((n : ℝ) * Real.log n)); linarith
        nlinarith
      have hnat : k n + 3 ≤ 2 * ⌊(C + 1) * Real.sqrt ((n : ℝ) * Real.log n)⌋₊ := by
        exact_mod_cast h1
      omega
    have hVmono : (hammingBallVol n (n / 2 - ⌊(C + 1) * Real.sqrt ((n : ℝ) * Real.log n)⌋₊) : ℝ) ≤
        (hammingBallVol n ((n - k n - 1) / 2) : ℝ) := by
      exact_mod_cast Finset.sum_le_sum_of_subset (Finset.range_mono (Nat.succ_le_succ hr_le))
    have hVge : (2 : ℝ) ^ n / (n : ℝ) ^ d ≤ (hammingBallVol n ((n - k n - 1) / 2) : ℝ) :=
      hdn.trans hVmono
    have hlogV : (n : ℝ) - (d : ℝ) * Real.logb 2 n ≤
        Real.logb 2 (hammingBallVol n ((n - k n - 1) / 2)) := by
      have hlog := Real.logb_le_logb_of_le (by norm_num : (1 : ℝ) < 2) (by positivity) hVge
      rw [Real.logb_div (by positivity) (by positivity), Real.logb_pow, Real.logb_pow,
        Real.logb_self_eq_one (by norm_num), mul_one] at hlog
      exact hlog
    have hup := theorem29_fk_oneWay_upper hkn
    rw [Real.norm_of_nonneg (Nat.cast_nonneg _), Real.norm_of_nonneg (by linarith)]
    have hlogb_eq : Real.logb 2 n = Real.log n / Real.log 2 := rfl
    have hstep : (oneWayComplexity (fk n (k n)) : ℝ) <
        ((d : ℝ) + 1) * (Real.log n / Real.log 2) + 1 := by
      rw [← hlogb_eq]; linarith
    have hfinal : ((d : ℝ) + 1) * (Real.log n / Real.log 2) + 1 ≤
        (((d : ℝ) + 1) / Real.log 2 + 1) * Real.log n := by
      have : ((d : ℝ) + 1) * (Real.log n / Real.log 2) =
          ((d : ℝ) + 1) / Real.log 2 * Real.log n := by ring
      linarith
    linarith
  exact ⟨hpart1, hpart2⟩

/-- **Corollary 31 (Undefined input asymptotics)**: for `C > 0` and `k n = ⌊C √(n log n)⌋`,
`2^n - undefCount (f_{k n}) = 2^(Θ(√n (log n)^(3/2)))`. -/
theorem corollary31_undef_asymptotics {C : ℝ} (hC : 0 < C) :
    let k : ℕ → ℕ := fun n => ⌊C * Real.sqrt ((n : ℝ) * Real.log n)⌋₊
    ∃ c₁ c₂ : ℝ, 0 < c₁ ∧ c₁ ≤ c₂ ∧ ∀ᶠ n : ℕ in atTop,
      (2 : ℝ) ^ (c₁ * Real.sqrt n * (Real.log n) ^ ((3 : ℝ) / 2)) ≤
        (2 : ℝ) ^ n - (undefCount (fk n (k n)) : ℝ) ∧
      (2 : ℝ) ^ n - (undefCount (fk n (k n)) : ℝ) ≤
        (2 : ℝ) ^ (c₂ * Real.sqrt n * (Real.log n) ^ ((3 : ℝ) / 2)) := by
  intro k
  have hlog2_pos : 0 < Real.log 2 := Real.log_pos (by norm_num)
  refine ⟨C / (8 * Real.log 2), 2 * C / Real.log 2, by positivity, ?_, ?_⟩
  · have : (1 : ℝ) / 8 ≤ 2 := by norm_num
    calc
      C / (8 * Real.log 2) = (1 / 8) * (C / Real.log 2) := by ring
      _ ≤ 2 * (C / Real.log 2) := mul_le_mul_of_nonneg_right this (by positivity)
      _ = 2 * C / Real.log 2 := by ring
  -- Eventually `n / k n ∈ [n^(1/4), n]` and `C/2 √(n log n) ≤ k n ≤ C √(n log n)`.
  have hlog_div : Tendsto (fun n : ℕ => Real.log n / (n : ℝ) ^ ((1 : ℝ) / 2)) atTop (nhds 0) := by
    have h2 : Tendsto (fun x : ℝ => Real.log x / x ^ ((1 : ℝ) / 2)) atTop (nhds 0) := by
      have hs := isLittleO_log_rpow_atTop (by norm_num : (0 : ℝ) < 1 / 2)
      exact hs.tendsto_div_nhds_zero
    exact h2.comp tendsto_natCast_atTop_atTop
  have hev_rpow := hlog_div.eventually (gt_mem_nhds (by positivity : 0 < 1 / C ^ 2))
  have hev_log_big : ∀ᶠ n : ℕ in atTop, max (2 * Real.exp 1) (2 / C) ^ 2 ≤ (n : ℝ) ∧
      (4 : ℝ) ≤ Real.log n := by
    refine (tendsto_natCast_atTop_atTop.eventually_ge_atTop
      (max (2 * Real.exp 1) (2 / C) ^ 2)).and ?_
    filter_upwards [tendsto_natCast_atTop_atTop.eventually_ge_atTop (Real.exp 4)] with n hn
    exact (Real.log_exp 4).symm.trans_le (Real.log_le_log (Real.exp_pos 4) hn)
  filter_upwards [hev_rpow, hev_log_big, eventually_ge_atTop 16] with n hrpow ⟨hnbig, hlog4⟩ hn16
  have hn_pos : (0 : ℝ) < n := by positivity
  have hlog_pos : 0 < Real.log n := by linarith
  have hsqrt_ge : 2 / C ≤ Real.sqrt ((n : ℝ) * Real.log n) := by
    have h1 : (2 / C) ^ 2 ≤ (n : ℝ) :=
      (pow_le_pow_left₀ (by positivity) (le_max_right _ _) 2).trans hnbig
    have h2 : (2 / C) ^ 2 ≤ (n : ℝ) * Real.log n := by nlinarith
    rw [← Real.sqrt_sq (by positivity : (0 : ℝ) ≤ 2 / C)]
    exact Real.sqrt_le_sqrt h2
  have hk_le : (k n : ℝ) ≤ C * Real.sqrt ((n : ℝ) * Real.log n) := Nat.floor_le (by positivity)
  have hk_ge : C / 2 * Real.sqrt ((n : ℝ) * Real.log n) ≤ (k n : ℝ) := by
    have hfl : C * Real.sqrt ((n : ℝ) * Real.log n) - 1 < (k n : ℝ) := by
      have := Nat.lt_floor_add_one (C * Real.sqrt ((n : ℝ) * Real.log n)); linarith
    have h2 : (2 : ℝ) ≤ C * Real.sqrt ((n : ℝ) * Real.log n) := by
      have := (div_le_iff₀ hC).mp hsqrt_ge; linarith
    linarith
  have hk_pos : (0 : ℝ) < k n := by
    have : 0 < C / 2 * Real.sqrt ((n : ℝ) * Real.log n) := by positivity
    linarith
  have hkn_rpow : C * Real.sqrt ((n : ℝ) * Real.log n) < (n : ℝ) ^ ((3 : ℝ) / 4) := by
    have h1 : C ^ 2 * Real.log n < (n : ℝ) ^ ((1 : ℝ) / 2) := by
      have h := (div_lt_iff₀ (by positivity : (0 : ℝ) < (n : ℝ) ^ ((1 : ℝ) / 2))).mp hrpow
      have h2 := mul_lt_mul_of_pos_left h (by positivity : 0 < C ^ 2)
      rw [show C ^ 2 * (1 / C ^ 2 * (n : ℝ) ^ ((1 : ℝ) / 2)) = (n : ℝ) ^ ((1 : ℝ) / 2) by
        field_simp [hC.ne']] at h2
      linarith
    have h2 : (C * Real.sqrt ((n : ℝ) * Real.log n)) ^ 2 < ((n : ℝ) ^ ((3 : ℝ) / 4)) ^ 2 := by
      rw [mul_pow, Real.sq_sqrt (by positivity), ← Real.rpow_natCast ((n : ℝ) ^ ((3 : ℝ) / 4)) 2,
        ← Real.rpow_mul hn_pos.le]
      have hexp : ((3 : ℝ) / 4) * (2 : ℕ) = 1 + (1 : ℝ) / 2 := by norm_num
      rw [hexp, Real.rpow_add hn_pos, Real.rpow_one]
      have : C ^ 2 * ((n : ℝ) * Real.log n) = (n : ℝ) * (C ^ 2 * Real.log n) := by ring
      rw [this]
      exact mul_lt_mul_of_pos_left h1 hn_pos
    nlinarith [Real.sqrt_nonneg ((n : ℝ) * Real.log n), Real.rpow_nonneg hn_pos.le ((3 : ℝ) / 4)]
  have hk_lt : k n < n := by
    have hlt1 : (n : ℝ) ^ ((3 : ℝ) / 4) < (n : ℝ) := by
      have hn1 : (1 : ℝ) < (n : ℝ) := by exact_mod_cast (by omega : 1 < n)
      conv_rhs => rw [← Real.rpow_one (n : ℝ)]
      exact Real.rpow_lt_rpow_of_exponent_lt hn1 (by norm_num)
    have hlt2 : (k n : ℝ) < (n : ℝ) := hk_le.trans_lt (hkn_rpow.trans hlt1)
    exact_mod_cast hlt2
  have hundef : (2 : ℝ) ^ n - (undefCount (fk n (k n)) : ℝ) =
      (hammingBallVol n (k n) : ℝ) + 1 := by
    have h := undefCount_fk_add hk_lt
    have hc : (undefCount (fk n (k n)) : ℝ) + (hammingBallVol n (k n) : ℝ) + 1 = (2 : ℝ) ^ n := by
      exact_mod_cast h
    linarith
  rw [hundef]
  obtain ⟨hlo10, hup10⟩ := lemma10_hammingBallVol_bounds hk_lt.le
  have hsqrt_pow : Real.sqrt ((n : ℝ) * Real.log n) * Real.log n =
      Real.sqrt n * (Real.log n) ^ ((3 : ℝ) / 2) := by
    rw [Real.sqrt_mul hn_pos.le, mul_assoc]
    congr 1
    rw [Real.sqrt_eq_rpow, show (Real.log n) ^ ((3 : ℝ) / 2) =
        (Real.log n) ^ ((1 : ℝ) / 2 + 1) by norm_num,
      Real.rpow_add hlog_pos, Real.rpow_one]
  constructor
  · -- Lower bound: `((n / k)^k) ≥ 2^(c₁ √n (log n)^(3/2))` since `n / k ≥ n^(1/4)`.
    have hdiv_ge : (n : ℝ) ^ ((1 : ℝ) / 4) ≤ (n : ℝ) / (k n : ℝ) := by
      rw [le_div_iff₀ hk_pos]
      have hmul : (n : ℝ) ^ ((1 : ℝ) / 4) * (n : ℝ) ^ ((3 : ℝ) / 4) = (n : ℝ) := by
        rw [← Real.rpow_add hn_pos]; norm_num
      calc
        (n : ℝ) ^ ((1 : ℝ) / 4) * (k n : ℝ)
            ≤ (n : ℝ) ^ ((1 : ℝ) / 4) * (n : ℝ) ^ ((3 : ℝ) / 4) :=
              mul_le_mul_of_nonneg_left (hk_le.trans hkn_rpow.le) (by positivity)
        _ = (n : ℝ) := hmul
    have hpow_ge : (2 : ℝ) ^ (C / (8 * Real.log 2) * Real.sqrt n * (Real.log n) ^ ((3 : ℝ) / 2)) ≤
        ((n : ℝ) / (k n : ℝ)) ^ (k n) := by
      rw [Real.rpow_def_of_pos (by norm_num : (0 : ℝ) < 2),
        ← Real.rpow_natCast ((n : ℝ) / (k n : ℝ)) (k n),
        Real.rpow_def_of_pos (div_pos hn_pos hk_pos)]
      apply Real.exp_le_exp.mpr
      have hlog_div_ge : (1 / 4 : ℝ) * Real.log n ≤ Real.log ((n : ℝ) / (k n : ℝ)) := by
        have h := Real.log_le_log (by positivity) hdiv_ge
        rwa [Real.log_rpow hn_pos] at h
      calc
        Real.log 2 * (C / (8 * Real.log 2) * Real.sqrt n * (Real.log n) ^ ((3 : ℝ) / 2))
            = (C / 2 * Real.sqrt ((n : ℝ) * Real.log n)) * ((1 / 4 : ℝ) * Real.log n) := by
              rw [show C / (8 * Real.log 2) * Real.sqrt n * (Real.log n) ^ ((3 : ℝ) / 2) =
                C / (8 * Real.log 2) * (Real.sqrt n * (Real.log n) ^ ((3 : ℝ) / 2)) by ring,
                ← hsqrt_pow]
              field_simp [hlog2_pos.ne']
              ring
        _ ≤ (k n : ℝ) * Real.log ((n : ℝ) / (k n : ℝ)) :=
              mul_le_mul hk_ge hlog_div_ge (by positivity) (by positivity)
        _ = Real.log ((n : ℝ) / (k n : ℝ)) * (k n : ℝ) := mul_comm _ _
    linarith [hpow_ge.trans hlo10]
  · -- Upper bound: `V(n, k) + 1 ≤ 2 * (e * n / k)^k ≤ 2 * (n^(3/2))^k`.
    have he_le_n : Real.exp 1 * (n : ℝ) / (k n : ℝ) ≤ (n : ℝ) ^ (3 / 2 : ℝ) := by
      have hk1 : (1 : ℝ) ≤ k n := by
        have : (1 : ℝ) ≤ C / 2 * Real.sqrt ((n : ℝ) * Real.log n) := by
          have := (div_le_iff₀ hC).mp hsqrt_ge; linarith
        linarith
      have hexp_le : Real.exp 1 ≤ (n : ℝ) ^ ((1 : ℝ) / 2) := by
        have h1 : (2 * Real.exp 1) ^ 2 ≤ (n : ℝ) :=
          (pow_le_pow_left₀ (by positivity) (le_max_left _ _) 2).trans hnbig
        have h2 : Real.exp 1 ^ 2 ≤ (n : ℝ) := by nlinarith [Real.exp_pos 1]
        rw [← Real.sqrt_eq_rpow, ← Real.sqrt_sq (Real.exp_pos 1).le]
        exact Real.sqrt_le_sqrt h2
      calc
        Real.exp 1 * (n : ℝ) / (k n : ℝ)
            ≤ Real.exp 1 * (n : ℝ) / 1 := div_le_div_of_nonneg_left (by positivity) zero_lt_one hk1
        _ = Real.exp 1 * (n : ℝ) := div_one _
        _ ≤ (n : ℝ) ^ ((1 : ℝ) / 2) * (n : ℝ) := mul_le_mul_of_nonneg_right hexp_le hn_pos.le
        _ = (n : ℝ) ^ (3 / 2 : ℝ) := by
              rw [show (3 / 2 : ℝ) = (1 : ℝ) / 2 + 1 by norm_num, Real.rpow_add hn_pos,
                Real.rpow_one]
    have hV_le : (hammingBallVol n (k n) : ℝ) + 1 ≤ 2 * ((n : ℝ) ^ (3 / 2 : ℝ)) ^ (k n) := by
      have h1 : ((Real.exp 1 * (n : ℝ) / (k n : ℝ)) ^ (k n)) ≤ ((n : ℝ) ^ (3 / 2 : ℝ)) ^ (k n) :=
        pow_le_pow_left₀ (by positivity) he_le_n (k n)
      have h2 : (1 : ℝ) ≤ ((n : ℝ) ^ (3 / 2 : ℝ)) ^ (k n) :=
        one_le_pow₀ (Real.one_le_rpow (by exact_mod_cast (by omega : 1 ≤ n)) (by norm_num))
      linarith [hup10.trans h1]
    refine hV_le.trans ?_
    rw [Real.rpow_def_of_pos (by norm_num : (0 : ℝ) < 2),
      ← Real.rpow_natCast ((n : ℝ) ^ (3 / 2 : ℝ)) (k n), ← Real.rpow_mul hn_pos.le,
      Real.rpow_def_of_pos hn_pos,
      show (2 : ℝ) * Real.exp (Real.log n * (3 / 2 * (k n : ℝ))) =
        Real.exp (Real.log 2 + Real.log n * (3 / 2 * (k n : ℝ))) by
        rw [Real.exp_add, Real.exp_log (by norm_num)]]
    apply Real.exp_le_exp.mpr
    have hlog2_le : Real.log 2 ≤ (C / 2 * Real.sqrt ((n : ℝ) * Real.log n)) * Real.log n := by
      have h1 : (1 : ℝ) ≤ C / 2 * Real.sqrt ((n : ℝ) * Real.log n) := by
        have := (div_le_iff₀ hC).mp hsqrt_ge; linarith
      have hlog2_le4 : Real.log 2 ≤ 4 := by
        have hlt : Real.log 2 < 2 := by
          rw [Real.log_lt_iff_lt_exp (by norm_num)]
          have := Real.add_one_le_exp (2 : ℝ); linarith
        linarith
      nlinarith
    have hmain : Real.log n * (3 / 2 * (k n : ℝ)) ≤
        (3 / 2 * C * Real.sqrt ((n : ℝ) * Real.log n)) * Real.log n := by
      have := mul_le_mul_of_nonneg_left hk_le (by positivity : 0 ≤ (3 / 2 : ℝ) * Real.log n)
      linarith
    have hrhs : Real.log 2 * (2 * C / Real.log 2 * Real.sqrt n * (Real.log n) ^ ((3 : ℝ) / 2)) =
        2 * C * (Real.sqrt ((n : ℝ) * Real.log n) * Real.log n) := by
      rw [hsqrt_pow]; field_simp [hlog2_pos.ne']
    rw [hrhs]
    linarith

end Papers.lipics_icalp_2024_116
