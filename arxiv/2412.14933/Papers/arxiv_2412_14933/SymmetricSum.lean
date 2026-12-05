module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Daniil Averkov, Tatiana Belova, Gregory
   Emdin, Mikhail Goncharov, Viktoriia Krivogornitsyna, Alexander S. Kulikov, Fedor Kurmazov,
   Daniil Levtsov, Georgie Levtsov, Vsevolod Vaskin, Aleksey Vorobiev, "Cirbo: A New Tool for
   Boolean Circuit Analysis and Synthesis", arXiv:2412.14933, https://arxiv.org/abs/2412.14933.
   Original paper copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2412_14933.Minimization

import Mathlib.Data.Fin.VecNotation
import Mathlib.Tactic.FinCases

/-!
# Symmetric-Function Factorization and Linear-Size `SUM_n` Circuits

This module formalizes Section 4.1 ("Symmetric Functions" and Section 4.1.1 "SUM") of
`arXiv:2412.14933` (`main.tex:735-778`).

## Main definitions

* `compressColumn`: generic column compressor built from a Full Adder (`3 → 2`) and Half Adder
  (`2 → 2`).
* `sumCircuitGeneric`: iterative Full Adder / Half Adder `SUM_n` circuit for any `(fa, ha)` pair.
* `sumCircuitXAIG`, `sumCircuitAIG`: constructive XAIG (`≤ 5n`) and AIG (`≤ 7n`) circuits
  computing `SUM_n` for all `n : ℕ` (`main.tex:755-763`).

## Main results

* `symmetric_factors_through_sumFun`: every symmetric function `f ∈ B_{n, m}` factors as
  `f = g ∘ SUM_n` (`main.tex:747-753`).
* `xaigComplexity_symmetric_le`: `size_XAIG(f) ≤ size_XAIG(SUM_n) + size_XAIG^{range SUM_n}(g)`.
* `xaigComplexity_sumFun_le`, `aigComplexity_sumFun_le`: `size_XAIG(SUM_n) ≤ 5n` and
  `size_AIG(SUM_n) ≤ 7n` for all `n : ℕ` (`main.tex:758`).
* `aigComplexity_sumFun_table3`: exact Table 3 AIG upper bounds (`7, 17, 28, 41, 52, 77` for
  `n = 3, 5, 7, 9, 11, 15`, `main.tex:774`).
-/

public section

namespace Papers.arxiv_2412_14933

open Cslib Cslib.BitString Cslib.Circuits

/-! ### Section 4.1: Symmetric Factorization and Linear-Size `SUM_n` (`main.tex:735-778`) -/

/-- **Symmetric function factorization through `SUM_n` (`main.tex:747-753`)**: every symmetric
Boolean function `f ∈ B_{n,m}` factors as `f = g ∘ SUM_n` for some `g` on `⌈log₂(n + 1)⌉` bits. -/
theorem symmetric_factors_through_sumFun {n m : ℕ} {f : BitString n → BitString m}
    (hf : IsSymmetricMulti f) :
    ∃ g : BitString (sumWidth n) → BitString m, f = g ∘ sumFun n := by
  let g : BitString (sumWidth n) → BitString m := fun b =>
    f (fun i => decide (i.val < natOfBits b))
  refine ⟨g, funext fun x => ?_⟩
  simp only [Function.comp_apply, g, natOfBits_sumFun]
  refine (isSymmetricMulti_iff.mp hf) x (fun i : Fin n => decide (i.val < weight x)) ?_
  have hw : weight x ≤ n := BitString.weight_le_length x
  symm
  have hcard : ({i : Fin n | decide (i.val < weight x) = true} : Finset (Fin n)).card =
      (Finset.range (weight x)).card := by
    refine Finset.card_bij (fun i _ => i.val) ?_ ?_ ?_
    · intro i hi
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, decide_eq_true_eq] at hi
      exact Finset.mem_range.mpr hi
    · intro a _ b _ hab
      exact Fin.ext hab
    · intro k hk
      have hlt : k < weight x := Finset.mem_range.mp hk
      exact ⟨⟨k, hlt.trans_le hw⟩, by simp [hlt], rfl⟩
  change ({i : Fin n | decide (i.val < weight x) = true} : Finset (Fin n)).card = weight x
  rw [hcard, Finset.card_range]

/-- Hybrid complexity upper bound for symmetric functions (`main.tex:748-753`, `781-789`):
every symmetric `f` satisfies `size_XAIG(f) ≤ size_XAIG(SUM_n) + size_XAIG^{range SUM_n}(g)`. -/
theorem xaigComplexity_symmetric_le {n m : ℕ} {f : BitString n → BitString m}
    (hf : IsSymmetricMulti f) :
    ∃ g : BitString (sumWidth n) → BitString m, f = g ∘ sumFun n ∧
      xaigComplexity f ≤
        xaigComplexity (sumFun n) + xaigComplexityOn (Set.range (sumFun n)) g := by
  obtain ⟨g, hfg⟩ := symmetric_factors_through_sumFun hf
  refine ⟨g, hfg, ?_⟩
  rw [hfg]
  exact xaigComplexity_comp_le (sumFun n) g

/-- Width recurrence for `SUM_n`: `⌈log₂(n + 1)⌉ = ⌈log₂(⌊n / 2⌋ + 1)⌉ + 1` for `n ≥ 1`. -/
theorem sumWidth_eq_succ_div_two {n : ℕ} (hn : 1 ≤ n) :
    sumWidth n = sumWidth (n / 2) + 1 := by
  have hdiv : (n + 1 + 2 - 1) / 2 = n / 2 + 1 := by omega
  change Nat.clog 2 (n + 1) = Nat.clog 2 (n / 2 + 1) + 1
  rw [Nat.clog_of_one_lt (by omega : 1 < 2) (by omega : 1 < n + 1), hdiv]

/-- Column compressor built from a Full Adder (`3 → 2`) and Half Adder (`2 → 2`):
reduces `m + 1` weight-`1` bits to `1` least significant bit plus `(m + 1) / 2` carry bits of
weight `2`. -/
def compressColumn {σ : Signature} (fa : Circuit σ 3 2) (ha : Circuit σ 2 2) :
    (m : ℕ) → Circuit σ (m + 1) (1 + (m + 1) / 2)
  | 0 => Circuit.wiring σ (fun _ => 0)
  | 1 => ha
  | n + 2 =>
    let faPart : Circuit σ (n + 3) 2 := fa.mapInputs ![0, 1, 2]
    let restWire : Circuit σ (n + 3) n := Circuit.wiring σ (fun i => ⟨i.val + 3, by omega⟩)
    let stage1 : Circuit σ (n + 3) (2 + n) := faPart.append restWire
    let recIn : Fin (n + 1) → Fin (2 + n) :=
      Fin.cases (Fin.castAdd n 0) (fun i => Fin.natAdd 2 i)
    let recC : Circuit σ (2 + n) (1 + (n + 1) / 2) :=
      (compressColumn fa ha n).mapInputs recIn
    let cWire : Circuit σ (2 + n) 1 := Circuit.wiring σ (fun _ => Fin.castAdd n 1)
    let stage2 : Circuit σ (2 + n) ((1 + (n + 1) / 2) + 1) := recC.append cWire
    let reindex : Fin (1 + (n + 3) / 2) → Fin ((1 + (n + 1) / 2) + 1) := fun i =>
      if h : i.val < 1 + (n + 1) / 2 then Fin.castAdd 1 ⟨i.val, h⟩
      else Fin.natAdd (1 + (n + 1) / 2) 0
    (stage2.comapOutputs reindex).comp stage1

/-- Exact arithmetic invariant of `compressColumn`: output bit `0` plus twice the weight of the
`(m + 1) / 2` carry bits equals `weight x`. -/
theorem compressColumn_arith {σ : Signature} {I : Interpretation σ Bool}
    {fa : Circuit σ 3 2} {ha : Circuit σ 2 2}
    (hfa : ∀ a b c : Bool,
      (fa.eval I ![a, b, c] 0).toNat + 2 * (fa.eval I ![a, b, c] 1).toNat =
        a.toNat + b.toNat + c.toNat)
    (hha : ∀ a b : Bool,
      (ha.eval I ![a, b] 0).toNat + 2 * (ha.eval I ![a, b] 1).toNat = a.toNat + b.toNat) :
    ∀ (m : ℕ) (x : BitString (m + 1)),
      ((compressColumn fa ha m).eval I x 0).toNat +
        2 * weight (fun j : Fin ((m + 1) / 2) =>
          (compressColumn fa ha m).eval I x (Fin.natAdd 1 j)) =
      weight x
  | 0, x => by
    simp only [compressColumn, Circuit.eval_wiring, Function.comp_apply]
    have h0 : weight (fun _ : Fin ((0 + 1) / 2) => x 0) = 0 := by simp [weight]
    rw [h0, mul_zero, add_zero, weight_eq_sum_toNat, Fin.sum_univ_one]
  | 1, x => by
    have hx : x = ![x 0, x 1] := by funext i; fin_cases i <;> rfl
    simp only [compressColumn]
    rw [hx]
    have h1 : weight (fun j : Fin ((1 + 1) / 2) => ha.eval I ![x 0, x 1] (Fin.natAdd 1 j)) =
        (ha.eval I ![x 0, x 1] 1).toNat := by
      rw [weight_eq_sum_toNat, Fin.sum_univ_one]; rfl
    rw [h1, hha (x 0) (x 1), weight_eq_sum_toNat, Fin.sum_univ_two]
    rfl
  | n + 2, x => by
    set s := fa.eval I ![x 0, x 1, x 2] 0
    set c := fa.eval I ![x 0, x 1, x 2] 1
    let y : BitString (n + 1) :=
      Fin.cases s (fun i : Fin n => x ⟨i.val + 3, by omega⟩)
    have hfaEq : (fa.mapInputs ![0, 1, 2]).eval I x = fa.eval I ![x 0, x 1, x 2] := by
      rw [Circuit.eval_mapInputs]
      congr 1; funext k; fin_cases k <;> rfl
    let stage1 : Circuit σ (n + 3) (2 + n) :=
      (fa.mapInputs ![0, 1, 2]).append (Circuit.wiring σ (fun i : Fin n => ⟨i.val + 3, by omega⟩))
    have hst1_in :
        stage1.eval I x ∘ Fin.cases (Fin.castAdd n 0) (fun i => Fin.natAdd 2 i) = y := by
      funext i
      refine Fin.cases ?_ (fun j => ?_) i
      · simp only [Function.comp_apply, Fin.cases_zero, stage1, Circuit.eval_append,
          Fin.append_left, hfaEq, y, s]
      · simp only [Function.comp_apply, Fin.cases_succ, stage1, Circuit.eval_append,
          Fin.append_right, Circuit.eval_wiring, y]
    have hst1_c : stage1.eval I x (Fin.castAdd n 1) = c := by
      simp only [stage1, Circuit.eval_append, Fin.append_left, hfaEq, c]
    have hrec := compressColumn_arith hfa hha n y
    set outRec := (compressColumn fa ha n).eval I y
    set out := (compressColumn fa ha (n + 2)).eval I x
    have hout_lt : ∀ (i : Fin (1 + (n + 3) / 2)) (hi : i.val < 1 + (n + 1) / 2),
        out i = outRec ⟨i.val, hi⟩ := by
      intro i hi
      dsimp only [out, compressColumn]
      rw [Circuit.eval_comp, Circuit.eval_comapOutputs]
      change (((compressColumn fa ha n).mapInputs
          (Fin.cases (Fin.castAdd n 0) (fun i => Fin.natAdd 2 i))).append
        (Circuit.wiring σ (fun _ => Fin.castAdd n 1))).eval I (stage1.eval I x)
        (if h : i.val < 1 + (n + 1) / 2 then Fin.castAdd 1 ⟨i.val, h⟩
          else Fin.natAdd (1 + (n + 1) / 2) 0) = outRec ⟨i.val, hi⟩
      simp only [hi, ↓reduceDIte, Circuit.eval_append, Fin.append_left, Circuit.eval_mapInputs,
        hst1_in, outRec]
    have hout_last : out ⟨1 + (n + 1) / 2, by omega⟩ = c := by
      have hnot : ¬ (1 + (n + 1) / 2 < 1 + (n + 1) / 2) := lt_irrefl _
      dsimp only [out, compressColumn]
      rw [Circuit.eval_comp, Circuit.eval_comapOutputs]
      change (((compressColumn fa ha n).mapInputs
          (Fin.cases (Fin.castAdd n 0) (fun i => Fin.natAdd 2 i))).append
        (Circuit.wiring σ (fun _ => Fin.castAdd n 1))).eval I (stage1.eval I x)
        (if h : 1 + (n + 1) / 2 < 1 + (n + 1) / 2 then Fin.castAdd 1 ⟨1 + (n + 1) / 2, h⟩
          else Fin.natAdd (1 + (n + 1) / 2) 0) = c
      simp only [hnot, ↓reduceDIte, Circuit.eval_append, Fin.append_right, Circuit.eval_wiring,
        Function.comp_apply, hst1_c]
    have h0 : out 0 = outRec 0 := hout_lt 0 (by simp)
    have hcarries :
        weight (fun j : Fin ((n + 3) / 2) => out (Fin.natAdd 1 j)) =
          weight (fun j : Fin ((n + 1) / 2) => outRec (Fin.natAdd 1 j)) + c.toNat := by
      have hdiv : (n + 3) / 2 = (n + 1) / 2 + 1 := by omega
      rw [weight_eq_sum_toNat, weight_eq_sum_toNat]
      have hsum :
          ∑ j : Fin ((n + 3) / 2), (out (Fin.natAdd 1 j)).toNat =
            ∑ j : Fin ((n + 1) / 2 + 1), (out (Fin.natAdd 1 (Fin.cast hdiv.symm j))).toNat :=
        Fintype.sum_equiv (finCongr hdiv) _ _ (fun j => by simp)
      rw [hsum, Fin.sum_univ_castSucc]
      congr 1
      · refine Finset.sum_congr rfl fun j _ => ?_
        have hlt : (Fin.natAdd 1 (Fin.cast hdiv.symm j.castSucc) : Fin (1 + (n + 3) / 2)).val <
            1 + (n + 1) / 2 := by
          simp
        rw [hout_lt _ hlt]
        congr 2
      · have heq : Fin.natAdd 1 (Fin.cast hdiv.symm (Fin.last ((n + 1) / 2))) =
            (⟨1 + (n + 1) / 2, by omega⟩ : Fin (1 + (n + 3) / 2)) := by
          ext; simp
        rw [heq, hout_last]
    have hwy : weight y = s.toNat + ∑ i : Fin n, (x ⟨i.val + 3, by omega⟩).toNat := by
      rw [weight_eq_sum_toNat, Fin.sum_univ_succ]
      simp [y]
    have hwx : weight x = (x 0).toNat + (x 1).toNat + (x 2).toNat +
        ∑ i : Fin n, (x ⟨i.val + 3, by omega⟩).toNat := by
      rw [weight_eq_sum_toNat, Fin.sum_univ_succ, Fin.sum_univ_succ, Fin.sum_univ_succ]
      have h1 : (Fin.succ 0 : Fin (n + 3)) = 1 := rfl
      have h2 : (Fin.succ (Fin.succ 0) : Fin (n + 3)) = 2 := rfl
      have htail : ∀ i : Fin n, x i.succ.succ.succ = x ⟨i.val + 3, by omega⟩ := fun i => by
        congr 1
      simp only [h1, h2, htail, Nat.add_assoc]
    have hfa3 : s.toNat + 2 * c.toNat = (x 0).toNat + (x 1).toNat + (x 2).toNat :=
      hfa (x 0) (x 1) (x 2)
    change (out 0).toNat + 2 * weight (fun j : Fin ((n + 3) / 2) => out (Fin.natAdd 1 j)) = weight x
    rw [h0, hcarries]
    change (outRec 0).toNat +
        2 * weight (fun j : Fin ((n + 1) / 2) => outRec (Fin.natAdd 1 j)) = weight y at hrec
    omega

/-- Exact binary-gate size of `compressColumn`:
`(m / 2) * size(fa) + (m % 2) * size(ha)`. -/
theorem binarySize_compressColumn {σ : Signature} (fa : Circuit σ 3 2) (ha : Circuit σ 2 2) :
    ∀ m : ℕ, binarySize (compressColumn fa ha m) =
      (m / 2) * binarySize fa + (m % 2) * binarySize ha
  | 0 => by simp [compressColumn]
  | 1 => by simp [compressColumn]
  | n + 2 => by
    have ih := binarySize_compressColumn fa ha n
    simp only [compressColumn, binarySize_comp, binarySize_comapOutputs, binarySize_append,
      binarySize_mapInputs, binarySize_wiring, add_zero, ih]
    have hdiv : (n + 2) / 2 = n / 2 + 1 := by omega
    have hmod : (n + 2) % 2 = n % 2 := by omega
    rw [hdiv, hmod, Nat.add_mul, one_mul]
    omega

/-- Generic iterative Full Adder / Half Adder `SUM_n` circuit (`main.tex:755-758`). -/
def sumCircuitGeneric {σ : Signature} (fa : Circuit σ 3 2) (ha : Circuit σ 2 2) :
    (n : ℕ) → Circuit σ n (sumWidth n)
  | 0 => Circuit.wiring σ (fun i => by
      exfalso
      have h0 : sumWidth 0 = 0 := by decide
      exact Nat.not_lt_zero i.val (lt_of_lt_of_eq i.isLt h0))
  | n + 1 =>
    have hlt : (n + 1) / 2 < n + 1 := Nat.div_lt_self (Nat.succ_pos n) (by decide)
    let comp : Circuit σ (n + 1) (1 + (n + 1) / 2) := compressColumn fa ha n
    let recC : Circuit σ (1 + (n + 1) / 2) (sumWidth ((n + 1) / 2)) :=
      (sumCircuitGeneric fa ha ((n + 1) / 2)).mapInputs (Fin.natAdd 1)
    let lsb : Circuit σ (1 + (n + 1) / 2) 1 := Circuit.wiring σ (fun _ => 0)
    let combined : Circuit σ (1 + (n + 1) / 2) (1 + sumWidth ((n + 1) / 2)) := lsb.append recC
    let wEq : sumWidth (n + 1) = sumWidth ((n + 1) / 2) + 1 :=
      sumWidth_eq_succ_div_two (Nat.succ_pos n)
    let reindex : Fin (sumWidth (n + 1)) → Fin (1 + sumWidth ((n + 1) / 2)) := fun i =>
      Fin.cases (Fin.castAdd _ 0) (fun j => Fin.natAdd 1 j) (Fin.cast wEq i)
    (combined.comapOutputs reindex).comp comp
termination_by n => n

/-- Correctness of `sumCircuitGeneric`: computes `SUM_n` for all `n : ℕ`. -/
theorem sumCircuitGeneric_computes {σ : Signature} {I : Interpretation σ Bool}
    {fa : Circuit σ 3 2} {ha : Circuit σ 2 2}
    (hfa : ∀ a b c : Bool,
      (fa.eval I ![a, b, c] 0).toNat + 2 * (fa.eval I ![a, b, c] 1).toNat =
        a.toNat + b.toNat + c.toNat)
    (hha : ∀ a b : Bool,
      (ha.eval I ![a, b] 0).toNat + 2 * (ha.eval I ![a, b] 1).toNat = a.toNat + b.toNat) :
    ∀ (n : ℕ), (sumCircuitGeneric fa ha n).Computes I (sumFun n)
  | 0 => fun x => funext fun i => by
      exfalso
      have h0 : sumWidth 0 = 0 := by decide
      exact Nat.not_lt_zero i.val (lt_of_lt_of_eq i.isLt h0)
  | n + 1 => fun x => by
    have hlt : (n + 1) / 2 < n + 1 := Nat.div_lt_self (Nat.succ_pos n) (by decide)
    have harith := compressColumn_arith hfa hha n x
    set compOut := (compressColumn fa ha n).eval I x
    set b0 : Bool := compOut 0
    set carries : BitString ((n + 1) / 2) := fun j => compOut (Fin.natAdd 1 j)
    have hrec := sumCircuitGeneric_computes hfa hha ((n + 1) / 2) carries
    have wEq : sumWidth (n + 1) = sumWidth ((n + 1) / 2) + 1 :=
      sumWidth_eq_succ_div_two (Nat.succ_pos n)
    funext i
    rw [sumCircuitGeneric]
    simp only [Circuit.eval_comp, Circuit.eval_comapOutputs, Function.comp_apply]
    have hcomb : ∀ (k : Fin (sumWidth ((n + 1) / 2) + 1)),
        ((Circuit.wiring σ (fun _ : Fin 1 => (0 : Fin (1 + (n + 1) / 2)))).append
          ((sumCircuitGeneric fa ha ((n + 1) / 2)).mapInputs (Fin.natAdd 1))).eval I compOut
          (Fin.cases (Fin.castAdd (sumWidth ((n + 1) / 2)) 0) (fun j => Fin.natAdd 1 j) k) =
        Fin.cons (α := fun _ => Bool) b0 (sumFun ((n + 1) / 2) carries) k := by
      intro k
      refine Fin.cases ?_ (fun j => ?_) k
      · simp only [Fin.cases_zero, Fin.cons_zero, Circuit.eval_append, Fin.append_left,
          Circuit.eval_wiring, Function.comp_apply, b0]
      · simp only [Fin.cases_succ, Fin.cons_succ, Circuit.eval_append, Fin.append_right,
          Circuit.eval_mapInputs]
        exact congrFun hrec j
    rw [hcomb (Fin.cast wEq i)]
    have hbin : Fin.cons (α := fun _ => Bool) b0 (sumFun ((n + 1) / 2) carries) =
        binOfNat (sumWidth ((n + 1) / 2) + 1) (weight x) := by
      rw [← harith, binOfNat_cons]
      rfl
    rw [hbin]
    simp [sumFun_testBit, binOfNat_apply]
termination_by n => n

/-- Exact binary-gate size recurrence for `sumCircuitGeneric` at `n + 1`. -/
private theorem binarySize_sumCircuitGeneric_succ {σ : Signature} (fa : Circuit σ 3 2)
    (ha : Circuit σ 2 2) (n : ℕ) :
    binarySize (sumCircuitGeneric fa ha (n + 1)) =
      (n / 2) * binarySize fa + (n % 2) * binarySize ha +
        binarySize (sumCircuitGeneric fa ha ((n + 1) / 2)) := by
  rw [sumCircuitGeneric]
  simp only [binarySize_comp, binarySize_comapOutputs, binarySize_append, binarySize_wiring,
    binarySize_mapInputs, zero_add, binarySize_compressColumn]

private theorem binarySize_sumCircuitGeneric_zero {σ : Signature} (fa : Circuit σ 3 2)
    (ha : Circuit σ 2 2) : binarySize (sumCircuitGeneric fa ha 0) = 0 := by
  rw [sumCircuitGeneric]
  simp

/-- Linear upper bound on `binarySize (sumCircuitGeneric fa ha n)` whenever
`binarySize ha ≤ binarySize fa`: `binarySize ≤ (n - 1) * binarySize fa`. -/
theorem binarySize_sumCircuitGeneric_le {σ : Signature} (fa : Circuit σ 3 2) (ha : Circuit σ 2 2)
    (hle : binarySize ha ≤ binarySize fa) :
    ∀ n : ℕ, binarySize (sumCircuitGeneric fa ha n) ≤ (n - 1) * binarySize fa
  | 0 => by simp [binarySize_sumCircuitGeneric_zero]
  | n + 1 => by
    have hlt : (n + 1) / 2 < n + 1 := Nat.div_lt_self (Nat.succ_pos n) (by decide)
    have ih := binarySize_sumCircuitGeneric_le fa ha hle ((n + 1) / 2)
    rw [binarySize_sumCircuitGeneric_succ]
    cases n with
    | zero =>
      simp [binarySize_sumCircuitGeneric_zero]
    | succ m =>
      have hrem : (m + 1) % 2 = 0 ∨ (m + 1) % 2 = 1 := Nat.mod_two_eq_zero_or_one (m + 1)
      have hsub : m + 1 + 1 - 1 = m + 1 := by omega
      rw [hsub]
      rcases hrem with h0 | h1
      · have hq : (m + 1 + 1) / 2 - 1 ≤ (m + 1) / 2 := by omega
        have h2 : (m + 1) / 2 + (m + 1) / 2 = m + 1 := by omega
        calc (m + 1) / 2 * binarySize fa + (m + 1) % 2 * binarySize ha +
              binarySize (sumCircuitGeneric fa ha ((m + 1 + 1) / 2))
          _ ≤ (m + 1) / 2 * binarySize fa + 0 * binarySize ha +
              ((m + 1 + 1) / 2 - 1) * binarySize fa := by
            rw [h0]; exact Nat.add_le_add_left ih _
          _ ≤ (m + 1) / 2 * binarySize fa + 0 * binarySize ha +
              ((m + 1) / 2) * binarySize fa :=
            Nat.add_le_add_left (Nat.mul_le_mul_right _ hq) _
          _ = ((m + 1) / 2 + (m + 1) / 2) * binarySize fa := by
            rw [zero_mul, add_zero, Nat.add_mul]
          _ = (m + 1) * binarySize fa := by rw [h2]
      · have hq : (m + 1 + 1) / 2 - 1 = (m + 1) / 2 := by omega
        have h2 : (m + 1) / 2 + 1 + (m + 1) / 2 = m + 1 := by omega
        calc (m + 1) / 2 * binarySize fa + (m + 1) % 2 * binarySize ha +
              binarySize (sumCircuitGeneric fa ha ((m + 1 + 1) / 2))
          _ ≤ (m + 1) / 2 * binarySize fa + 1 * binarySize fa +
              ((m + 1 + 1) / 2 - 1) * binarySize fa := by
            rw [h1, one_mul, one_mul]
            exact Nat.add_le_add (Nat.add_le_add_left hle _) ih
          _ = ((m + 1) / 2 + 1 + (m + 1) / 2) * binarySize fa := by
            rw [hq]; simp [Nat.add_mul]
          _ = (m + 1) * binarySize fa := by rw [h2]
termination_by n => n

/-- Constructive XAIG circuit computing `SUM_n` via iterative Full Adders and Half Adders
(`main.tex:755-758`). -/
def sumCircuitXAIG (n : ℕ) : Circuit xaigSignature n (sumWidth n) :=
  sumCircuitGeneric fullAdderXAIG halfAdderXAIG n

/-- `sumCircuitXAIG n` computes `SUM_n`. -/
theorem sumCircuitXAIG_computes (n : ℕ) :
    (sumCircuitXAIG n).Computes xaigInterpretation (sumFun n) :=
  sumCircuitGeneric_computes fullAdderXAIG_arith halfAdderXAIG_arith n

/-- `sumCircuitXAIG n` has binary-gate size at most `5 * n`. -/
theorem binarySize_sumCircuitXAIG_le (n : ℕ) : binarySize (sumCircuitXAIG n) ≤ 5 * n := by
  have h := binarySize_sumCircuitGeneric_le fullAdderXAIG halfAdderXAIG (by simp) n
  simp only [binarySize_fullAdderXAIG] at h
  calc binarySize (sumCircuitXAIG n) ≤ (n - 1) * 5 := h
    _ ≤ 5 * n := by omega

/-- **XAIG `SUM_n` upper bound (`main.tex:758`)**: `size_XAIG(SUM_n) ≤ 5n` for all `n : ℕ`. -/
theorem xaigComplexity_sumFun_le (n : ℕ) : xaigComplexity (sumFun n) ≤ 5 * n :=
  (binaryComplexity_le_of_computes (sumCircuitXAIG n) (sumCircuitXAIG_computes n)).trans
    (binarySize_sumCircuitXAIG_le n)

/-- Constructive AIG circuit computing `SUM_n` via iterative Full Adders and Half Adders
(`main.tex:755-758`). -/
def sumCircuitAIG (n : ℕ) : Circuit aigSignature n (sumWidth n) :=
  sumCircuitGeneric fullAdderAIG halfAdderAIG n

/-- `sumCircuitAIG n` computes `SUM_n`. -/
theorem sumCircuitAIG_computes (n : ℕ) :
    (sumCircuitAIG n).Computes aigInterpretation (sumFun n) :=
  sumCircuitGeneric_computes fullAdderAIG_arith halfAdderAIG_arith n

/-- `sumCircuitAIG n` has binary-gate size at most `7 * n`. -/
theorem binarySize_sumCircuitAIG_le (n : ℕ) : binarySize (sumCircuitAIG n) ≤ 7 * n := by
  have h := binarySize_sumCircuitGeneric_le fullAdderAIG halfAdderAIG (by simp) n
  simp only [binarySize_fullAdderAIG] at h
  calc binarySize (sumCircuitAIG n) ≤ (n - 1) * 7 := h
    _ ≤ 7 * n := by omega

/-- **AIG `SUM_n` upper bound (`main.tex:758`)**: `size_AIG(SUM_n) ≤ 7n` for all `n : ℕ`. -/
theorem aigComplexity_sumFun_le (n : ℕ) : aigComplexity (sumFun n) ≤ 7 * n :=
  (binaryComplexity_le_of_computes (sumCircuitAIG n) (sumCircuitAIG_computes n)).trans
    (binarySize_sumCircuitAIG_le n)

/-- **Table 3 (`main.tex:774`) AIG exact upper bounds for `n ∈ {3, 5, 7, 9, 11, 15}`**:
`sumCircuitAIG` achieves exact binary-gate sizes `7, 17, 28, 41, 52, 77` respectively. -/
theorem aigComplexity_sumFun_table3 :
    aigComplexity (sumFun 3) ≤ 7 ∧
    aigComplexity (sumFun 5) ≤ 17 ∧
    aigComplexity (sumFun 7) ≤ 28 ∧
    aigComplexity (sumFun 9) ≤ 41 ∧
    aigComplexity (sumFun 11) ≤ 52 ∧
    aigComplexity (sumFun 15) ≤ 77 := by
  have h3 : binarySize (sumCircuitAIG 3) = 7 := by
    simp [sumCircuitAIG, binarySize_sumCircuitGeneric_succ, binarySize_sumCircuitGeneric_zero]
  have h5 : binarySize (sumCircuitAIG 5) = 17 := by
    simp [sumCircuitAIG, binarySize_sumCircuitGeneric_succ, binarySize_sumCircuitGeneric_zero]
  have h7 : binarySize (sumCircuitAIG 7) = 28 := by
    simp [sumCircuitAIG, binarySize_sumCircuitGeneric_succ, binarySize_sumCircuitGeneric_zero]
  have h9 : binarySize (sumCircuitAIG 9) = 41 := by
    simp [sumCircuitAIG, binarySize_sumCircuitGeneric_succ, binarySize_sumCircuitGeneric_zero]
  have h11 : binarySize (sumCircuitAIG 11) = 52 := by
    simp [sumCircuitAIG, binarySize_sumCircuitGeneric_succ, binarySize_sumCircuitGeneric_zero]
  have h15 : binarySize (sumCircuitAIG 15) = 77 := by
    simp [sumCircuitAIG, binarySize_sumCircuitGeneric_succ, binarySize_sumCircuitGeneric_zero]
  exact ⟨(binaryComplexity_le_of_computes _ (sumCircuitAIG_computes 3)).trans_eq h3,
    (binaryComplexity_le_of_computes _ (sumCircuitAIG_computes 5)).trans_eq h5,
    (binaryComplexity_le_of_computes _ (sumCircuitAIG_computes 7)).trans_eq h7,
    (binaryComplexity_le_of_computes _ (sumCircuitAIG_computes 9)).trans_eq h9,
    (binaryComplexity_le_of_computes _ (sumCircuitAIG_computes 11)).trans_eq h11,
    (binaryComplexity_le_of_computes _ (sumCircuitAIG_computes 15)).trans_eq h15⟩

end Papers.arxiv_2412_14933
