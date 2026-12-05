module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Harry Buhrman, François Le Gall, Jordi
   Weggemans, "Classical versus quantum queries in quantum PCPs with classical proofs",
   arXiv:2411.00946, https://arxiv.org/abs/2411.00946. Original paper copyright (c) 2024 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2411_00946.ForrelationCircuit
public import CslibFrontier.Foundations.Data.BitString.List.Binary

import CslibFrontier.Computability.Circuit.Boolean.Unbounded.Restriction
import CslibFrontier.Probability.PMF.Expect
import Mathlib.Algebra.BigOperators.Field
import Mathlib.Data.Nat.Log
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Multi-Block Forrelation Distribution and Raz–Tal Lemma (`lem:forr`)

Boosts `forrBlockDist` to an explicit `N`-bit distribution `forrDist` over `BitString N`
(`N ≥ 2 ^ 200`) and proves **Lemma `lem:forr`** (`main.tex:234-245`, Raz–Tal 2022 Theorem 1.2)
unconditionally under standard Lean axioms:

1. The explicit `2 * forrNumBlocks (Nat.log 2 N) = O((log N)^9)`-query quantum algorithm
   (`forrBlockGates` in parallel on `K(log₂ N)` blocks) distinguishes `forrDist` from the uniform
   distribution with advantage `≥ 1 - 1 / N^2` and rejects the all-zero oracle with probability
   `≥ 1 - 1 / (2 * N^2)`.
2. Every unbounded fan-in Boolean circuit `C : Circuit Unbounded.signature N 1` of size `S` and
   depth `d` satisfies `|Pr_{forrDist}[C = 1] - Pr_U[C = 1]| ≤ polylog(N, S)^O(d) / √N`.

## Main definitions

* `Papers.arxiv_2411_00946.forrNumBlocksExp`, `forrNumBlocks`, `forrBlockDim`, `forrDist`
* `Papers.arxiv_2411_00946.forrMultiBlockOutcomePMF`, `forrMultiBlockAcceptProb`

## Main results

* `Papers.arxiv_2411_00946.abs_expect_forrDist_circuit_sub_uniform_le`
* `Papers.arxiv_2411_00946.expect_forrDist_forrMultiBlockAcceptProb_ge`,
  `.expect_uniform_forrMultiBlockAcceptProb_le`, `.forrMultiBlockAcceptProb_zero_le`
* `Papers.arxiv_2411_00946.lem_forr`: Raz–Tal Lemma (`lem:forr`, `main.tex:234-245`).
-/

public section

namespace Papers.arxiv_2411_00946

open Finset Cslib Cslib.Quantum Cslib.BitString Cslib.Circuits Cslib.Circuits.Boolean
open Cslib.Probability
open scoped BigOperators

/-! ### Multi-Block Boosted Forrelation Distribution and Parameters -/

/-- Minimum log-input-length threshold `L ≥ 200` (so `N ≥ 2^200`). -/
@[expose] def forrMinLogN : ℕ := 200

/-- Concrete value `forrMinLogN = 200`. -/
theorem forrMinLogN_eq : forrMinLogN = 200 := rfl

private theorem forrN_pos {N : ℕ} (hN : 2 ^ forrMinLogN ≤ N) : 0 < N :=
  lt_of_lt_of_le (Nat.two_pow_pos _) hN

private theorem forrN_ne_zero {N : ℕ} (hN : 2 ^ forrMinLogN ≤ N) : N ≠ 0 :=
  (forrN_pos hN).ne'

private theorem pmf_toOuterMeasure_ne_top {α : Type*} (p : PMF α) (s : Set α) :
    p.toOuterMeasure s ≠ ⊤ :=
  ne_top_of_le_ne_top ENNReal.one_ne_top (by
    rw [PMF.toOuterMeasure_apply, ← p.tsum_coe]
    exact tsum_le_tsum (fun a => Set.indicator_le_self s p a))

private theorem forrMinLogN_le_log {N : ℕ} (hN : 2 ^ forrMinLogN ≤ N) :
    forrMinLogN ≤ Nat.log 2 N :=
  (Nat.le_log_iff_pow_le (by omega) (forrN_ne_zero hN)).mpr hN

/-- Block-count exponent `k(L) = 41 + 9 * (Nat.log 2 (L + 2) + 1)`. -/
@[expose] def forrNumBlocksExp (L : ℕ) : ℕ := 41 + 9 * (Nat.log 2 (L + 2) + 1)

/-- Explicit formula for `forrNumBlocksExp`. -/
theorem forrNumBlocksExp_eq (L : ℕ) :
    forrNumBlocksExp L = 41 + 9 * (Nat.log 2 (L + 2) + 1) := rfl

/-- Number of independent Forrelation blocks `K(L) = 2 ^ k(L)`. -/
@[expose] def forrNumBlocks (L : ℕ) : ℕ := 2 ^ forrNumBlocksExp L

/-- `forrNumBlocks L` equals `2 ^ forrNumBlocksExp L`. -/
theorem forrNumBlocks_eq_two_pow (L : ℕ) : forrNumBlocks L = 2 ^ forrNumBlocksExp L := rfl

/-- Half-block dimension `m(L) = L - k(L) - 1`. -/
@[expose] def forrBlockDim (L : ℕ) : ℕ := L - forrNumBlocksExp L - 1

/-- For all `L ≥ 200`, `42 ≤ forrBlockDim L` and `forrNumBlocksExp L + 1 + forrBlockDim L = L`. -/
theorem forrBlockDim_ge_42 {L : ℕ} (hL : forrMinLogN ≤ L) :
    42 ≤ forrBlockDim L ∧ forrNumBlocksExp L + 1 + forrBlockDim L = L := by
  have hlog : 9 * (Nat.log 2 (L + 2) + 1) + 84 ≤ L := by
    have haux : ∀ n : ℕ, 200 ≤ n → 9 * (Nat.log 2 (n + 2) + 1) + 84 ≤ n := by
      intro n hn
      -- `Nat.log 2 (n + 2) ≤ (n - 93) / 9`, i.e., `n + 2 < 2 ^ ((n - 93) / 9 + 1)`.
      set q := (n - 93) / 9
      have hq_ge : 11 ≤ q := by dsimp only [q]; omega
      have hpow_gt : n + 2 < 2 ^ (q + 1) := by
        have hlin : ∀ k : ℕ, 11 ≤ k → 9 * (k + 1) + 95 < 2 ^ (k + 1) := by
          intro k hk
          induction k, hk using Nat.le_induction with
          | base => norm_num
          | succ r hr ih =>
            rw [pow_succ]; omega
        have hn_le : n + 2 ≤ 9 * (q + 1) + 95 := by dsimp only [q]; omega
        exact hn_le.trans_lt (hlin q hq_ge)
      have hlog_le : Nat.log 2 (n + 2) ≤ q :=
        Nat.lt_succ_iff.mp ((Nat.log_lt_iff_lt_pow (by omega) (by omega)).mpr hpow_gt)
      dsimp only [q] at hlog_le
      omega
    exact haux L hL
  unfold forrBlockDim forrNumBlocksExp
  omega

/-- Key block-count bounds:
`2 ^ 40 * (L + 2) ^ 9 ≤ forrNumBlocks L ≤ 2 ^ 50 * (L + 2) ^ 9`. -/
theorem forrNumBlocks_bounds (L : ℕ) :
    2 ^ 40 * (L + 2) ^ 9 ≤ forrNumBlocks L ∧
      forrNumBlocks L ≤ 2 ^ 50 * (L + 2) ^ 9 := by
  unfold forrNumBlocks forrNumBlocksExp
  have hlt : L + 2 < 2 ^ (Nat.log 2 (L + 2) + 1) := Nat.lt_pow_succ_log_self one_lt_two _
  have hle : 2 ^ (Nat.log 2 (L + 2)) ≤ L + 2 := Nat.pow_log_le_self 2 (by omega)
  constructor
  · calc 2 ^ 40 * (L + 2) ^ 9
        ≤ 2 ^ 41 * (2 ^ (Nat.log 2 (L + 2) + 1)) ^ 9 :=
          Nat.mul_le_mul (by norm_num) (Nat.pow_le_pow_left hlt.le 9)
      _ = 2 ^ (41 + 9 * (Nat.log 2 (L + 2) + 1)) := by
          rw [← pow_mul, mul_comm _ 9, ← pow_add]
  · calc 2 ^ (41 + 9 * (Nat.log 2 (L + 2) + 1))
        = 2 ^ 41 * (2 * 2 ^ Nat.log 2 (L + 2)) ^ 9 := by
          rw [mul_pow, ← pow_mul, mul_comm _ 9, pow_succ', ← pow_add]
          ring
      _ = 2 ^ 50 * (2 ^ Nat.log 2 (L + 2)) ^ 9 := by
          rw [mul_pow]; ring
      _ ≤ 2 ^ 50 * (L + 2) ^ 9 := Nat.mul_le_mul_left _ (Nat.pow_le_pow_left hle 9)

/-- Key gap inequality for `m ≥ 42`: `1 / 2^m ≤ (forrEps m)^4 / 8`. -/
theorem inv_two_pow_le_forrEps_pow_four_div_eight {m : ℕ} (hm : 42 ≤ m) :
    1 / (2 : ℝ) ^ m ≤ forrEps m ^ 4 / 8 := by
  have hnat : 8 * 16 ^ 4 * m ^ 4 ≤ 2 ^ m := by
    induction m, hm using Nat.le_induction with
    | base => norm_num
    | succ k hk ih =>
      have hk6 : 6 ≤ k := by omega
      have h1 : 6 * k ≤ k * k := Nat.mul_le_mul_right k hk6
      have h2 : 6 * (k * k) ≤ k * k * k := by
        rw [mul_assoc]; exact Nat.mul_le_mul_right (k * k) hk6
      have h3 : 6 * (k * k * k) ≤ k * k * k * k := by
        rw [show k * k * k * k = k * (k * k * k) by ring]
        exact Nat.mul_le_mul_right (k * k * k) hk6
      have hpow4 : k ^ 4 = k * k * k * k := by ring
      have hpow4' : (k + 1) ^ 4 = k * k * k * k + 4 * (k * k * k) + 6 * (k * k) + 4 * k + 1 := by
        ring
      have hstep : (k + 1) ^ 4 ≤ 2 * k ^ 4 := by omega
      rw [pow_succ' 2 k]
      calc 8 * 16 ^ 4 * (k + 1) ^ 4
          ≤ 8 * 16 ^ 4 * (2 * k ^ 4) := Nat.mul_le_mul_left _ hstep
        _ = 2 * (8 * 16 ^ 4 * k ^ 4) := by ring
        _ ≤ 2 * 2 ^ k := Nat.mul_le_mul_left 2 ih
  rw [forrEps_eq_inv]
  have hm_pos : (0 : ℝ) < (m : ℝ) := by exact_mod_cast (by omega : 0 < m)
  rw [div_pow, one_pow, div_div, div_le_div_iff₀ (by positivity) (by positivity)]
  have hR : (8 : ℝ) * 16 ^ 4 * (m : ℝ) ^ 4 ≤ (2 : ℝ) ^ m := by exact_mod_cast hnat
  nlinarith

/-- Explicit coordinate embedding mapping `(blockIdx, (halfBit, innerIdx))` into `Fin (2^L)` via
binary encoding of `[blockIdx, halfBit, innerIdx]`. -/
def forrCoordIndex {L : ℕ} (hL : forrMinLogN ≤ L)
    (b : Fin (forrNumBlocks L)) (p : ForrCoord (forrBlockDim L)) : Fin (2 ^ L) :=
  let k := forrNumBlocksExp L
  let m := forrBlockDim L
  let bits : List Bool := binaryWord k b.1 ++ [p.1] ++ List.ofFn p.2
  ⟨binaryValue bits, by
    have hlen : bits.length = L := by
      have hsum := (forrBlockDim_ge_42 hL).2
      have hbw : (binaryWord k b.1).length = k := length_binaryWord b.2
      simp only [bits, List.length_append, hbw, List.length_singleton, List.length_ofFn, k]
      omega
    simpa [hlen] using binaryValue_lt_two_pow bits⟩

/-- Value of `forrCoordIndex hL b p` as the binary value of `[blockIdx, halfBit, innerIdx]`. -/
theorem forrCoordIndex_val {L : ℕ} (hL : forrMinLogN ≤ L)
    (b : Fin (forrNumBlocks L)) (p : ForrCoord (forrBlockDim L)) :
    (forrCoordIndex hL b p).1 =
      binaryValue (binaryWord (forrNumBlocksExp L) b.1 ++ [p.1] ++ List.ofFn p.2) := by rfl

theorem forrCoordIndex_injective {L : ℕ} (hL : forrMinLogN ≤ L) :
    Function.Injective (fun bp : Fin (forrNumBlocks L) × ForrCoord (forrBlockDim L) =>
      forrCoordIndex hL bp.1 bp.2) := by
  intro ⟨b₁, p₁⟩ ⟨b₂, p₂⟩ heq
  have hval := congrArg Fin.val heq
  dsimp only [forrCoordIndex] at hval
  have hbw₁ := length_binaryWord b₁.2
  have hbw₂ := length_binaryWord b₂.2
  have hbits := binaryValue_injective_of_length_eq (by simp [hbw₁, hbw₂]) hval
  have hb_bits : binaryWord (forrNumBlocksExp L) b₁.1 = binaryWord (forrNumBlocksExp L) b₂.1 := by
    have htake := congrArg (List.take (forrNumBlocksExp L)) hbits
    simpa [List.append_assoc, List.take_append_of_le_length, hbw₁, hbw₂] using htake
  have hb : b₁ = b₂ := Fin.ext (by
    have := congrArg binaryValue hb_bits
    simpa using this)
  subst hb
  simp only [List.append_assoc, List.append_cancel_left_eq, List.cons_append, List.nil_append,
    List.cons.injEq] at hbits
  exact Prod.ext rfl (Prod.ext hbits.1 (List.ofFn_injective hbits.2))

/-- Coordinate equivalence `Fin (2^L) ≃ Fin (forrNumBlocks L) × ForrCoord (forrBlockDim L)`. -/
noncomputable def forrCoordEquiv {L : ℕ} (hL : forrMinLogN ≤ L) :
    Fin (forrNumBlocks L) × ForrCoord (forrBlockDim L) ≃ Fin (2 ^ L) :=
  Equiv.ofBijective _ ((Fintype.bijective_iff_injective_and_card _).mpr
    ⟨forrCoordIndex_injective hL,
    by
      have hsum := (forrBlockDim_ge_42 hL).2
      rw [Fintype.card_prod, Fintype.card_fin, Fintype.card_prod, Fintype.card_bool,
        Fintype.card_fun, Fintype.card_bool, Fintype.card_fin, Fintype.card_fin, forrNumBlocks,
        ← mul_assoc, mul_comm (2 ^ forrNumBlocksExp L) 2, ← pow_succ', ← pow_add, hsum]⟩)

private theorem forrCoordEquiv_apply {L : ℕ} (hL : forrMinLogN ≤ L)
    (b : Fin (forrNumBlocks L)) (p : ForrCoord (forrBlockDim L)) :
    forrCoordEquiv hL (b, p) = forrCoordIndex hL b p := rfl

/-- Assemble `K` block tables and a `tail : Fin (N - 2^L) → Bool` into an `N`-bit string
`BitString N` (where `L = Nat.log 2 N`). -/
noncomputable def assembleForrBits {N : ℕ} (hN : 2 ^ forrMinLogN ≤ N)
    (blocks : Fin (forrNumBlocks (Nat.log 2 N)) → ForrCoord (forrBlockDim (Nat.log 2 N)) → Bool)
    (tail : Fin (N - 2 ^ Nat.log 2 N) → Bool) : BitString N :=
  let L := Nat.log 2 N
  have hL : forrMinLogN ≤ L :=
    forrMinLogN_le_log hN
  fun i =>
    if hi : i.1 < 2 ^ L then
      let bp := (forrCoordEquiv hL).symm ⟨i.1, hi⟩
      blocks bp.1 bp.2
    else
      tail ⟨i.1 - 2 ^ L, by dsimp only [L] at hi ⊢; omega⟩

/-- Extract block `b` from an `N`-bit string `x : BitString N`. -/
def extractForrBlock {N : ℕ} (hN : 2 ^ forrMinLogN ≤ N)
    (x : BitString N) (b : Fin (forrNumBlocks (Nat.log 2 N))) :
    ForrCoord (forrBlockDim (Nat.log 2 N)) → Bool :=
  let L := Nat.log 2 N
  have hL : forrMinLogN ≤ L :=
    forrMinLogN_le_log hN
  have h2L : 2 ^ L ≤ N := Nat.pow_log_le_self 2 (forrN_ne_zero hN)
  fun p => x ⟨(forrCoordIndex hL b p).1, (forrCoordIndex hL b p).2.trans_le h2L⟩

/-- Pointwise evaluation of `extractForrBlock`. -/
theorem extractForrBlock_apply {N : ℕ} (hN : 2 ^ forrMinLogN ≤ N)
    (x : BitString N) (b : Fin (forrNumBlocks (Nat.log 2 N)))
    (p : ForrCoord (forrBlockDim (Nat.log 2 N)))
    (hL : forrMinLogN ≤ Nat.log 2 N) (h2L : 2 ^ Nat.log 2 N ≤ N) :
    extractForrBlock hN x b p =
      x ⟨(forrCoordIndex hL b p).1, (forrCoordIndex hL b p).2.trans_le h2L⟩ := by rfl

theorem extractForrBlock_assemble {N : ℕ} (hN : 2 ^ forrMinLogN ≤ N)
    (blocks : Fin (forrNumBlocks (Nat.log 2 N)) → ForrCoord (forrBlockDim (Nat.log 2 N)) → Bool)
    (tail : Fin (N - 2 ^ Nat.log 2 N) → Bool) (b : Fin (forrNumBlocks (Nat.log 2 N))) :
    extractForrBlock hN (assembleForrBits hN blocks tail) b = blocks b := by
  let L := Nat.log 2 N
  have hL : forrMinLogN ≤ L :=
    forrMinLogN_le_log hN
  funext p
  dsimp only [extractForrBlock, assembleForrBits]
  rw [dite_eq_left (forrCoordIndex hL b p).2]
  have heq : (forrCoordEquiv hL).symm (forrCoordIndex hL b p) = (b, p) :=
    (forrCoordEquiv hL).symm_apply_apply (b, p)
  rw [heq]

/-- Bijection identifying `BitString N` with `(blocks, tail)`. -/
noncomputable def forrBitsEquiv {N : ℕ} (hN : 2 ^ forrMinLogN ≤ N) :
    ((Fin (forrNumBlocks (Nat.log 2 N)) → ForrCoord (forrBlockDim (Nat.log 2 N)) → Bool) ×
      (Fin (N - 2 ^ Nat.log 2 N) → Bool)) ≃ BitString N where
  toFun p := assembleForrBits hN p.1 p.2
  invFun x :=
    (extractForrBlock hN x,
     fun j => x ⟨2 ^ Nat.log 2 N + j.1, by
       have h2L : 2 ^ Nat.log 2 N ≤ N := Nat.pow_log_le_self 2 (forrN_ne_zero hN)
       omega⟩)
  left_inv p := Prod.ext (funext fun b => extractForrBlock_assemble hN p.1 p.2 b)
    (funext fun j => by
    dsimp only [assembleForrBits]
    have hnot : ¬ (2 ^ Nat.log 2 N + j.1 < 2 ^ Nat.log 2 N) := by omega
    rw [dite_eq_right hnot]
    exact congrArg p.2 (Fin.ext (by simp)))
  right_inv x := by
    let L := Nat.log 2 N
    have hL : forrMinLogN ≤ L := forrMinLogN_le_log hN
    funext i
    dsimp only [assembleForrBits]
    by_cases hi : i.1 < 2 ^ L
    · rw [dite_eq_left hi]
      dsimp only [extractForrBlock]
      have hval : (forrCoordIndex hL ((forrCoordEquiv hL).symm ⟨i.1, hi⟩).1
          ((forrCoordEquiv hL).symm ⟨i.1, hi⟩).2).1 = i.1 :=
        congrArg Fin.val ((forrCoordEquiv hL).apply_symm_apply ⟨i.1, hi⟩)
      exact congrArg x (Fin.ext hval)
    · rw [dite_eq_right hi]
      exact congrArg x (Fin.ext (by dsimp only [L] at hi ⊢; omega))

/-- **The explicit boosted Forrelation distribution `forrDist N`** over `BitString N` for
`N ≥ 2 ^ 200`: `K(log₂ N)` independent blocks drawn from `forrBlockDist (m(log₂ N))` plus
`N - 2^(log₂ N)` independent uniform padding bits. -/
noncomputable def forrDist {N : ℕ} (hN : 2 ^ forrMinLogN ≤ N) : PMF (BitString N) :=
  let L := Nat.log 2 N
  have hL : forrMinLogN ≤ L :=
    forrMinLogN_le_log hN
  have hm4 : 4 ≤ forrBlockDim L := by have := (forrBlockDim_ge_42 hL).1; omega
  (PMF.pi (fun _ : Fin (forrNumBlocks L) => forrBlockDist (forrBlockDim L) hm4)).bind fun blocks =>
    (PMF.uniformOfFintype (Fin (N - 2 ^ L) → Bool)).map fun tail =>
      assembleForrBits hN blocks tail

/-! ### `AC⁰` Fooling Bound for Multi-Block `forrDist N` -/

/-- Restricting a Boolean function `f : BitString N → ℝ` along an injection `emb : ι ↪ Fin N`
(fixing all coordinates outside `range emb` to constants `c : Fin N → Bool`) and applying a partial
assignment `ρ : PartialAssignment ι` does not increase the level-`k` Fourier `L₁` norm relative to
the corresponding lifted partial assignment on `Fin N`. -/
private theorem fourierL1Level_embed_restrict_le {ι : Type*} [Fintype ι] [DecidableEq ι]
    {N : ℕ} (emb : ι ↪ Fin N) [DecidablePred fun i : Fin N => ∃ p : ι, emb p = i]
    (c : Fin N → Bool) (ρ : PartialAssignment ι) (f : BitString N → ℝ) (k : ℕ) :
    fourierL1Level
        (fun blk => f (fun i => if h : ∃ p : ι, emb p = i then (ρ.fill blk) h.choose else c i))
        k ≤
      fourierL1Level
        (fun x : BitString N =>
          f (PartialAssignment.fill
            (fun i => if h : ∃ p : ι, emb p = i then ρ h.choose else some (c i)) x)) k := by
  let g : (ι → Bool) → ℝ := fun blk =>
    f (fun i => if h : ∃ p : ι, emb p = i then blk h.choose else c i)
  let ρN : PartialAssignment (Fin N) := fun i =>
    if h : ∃ p : ι, emb p = i then ρ h.choose else some (c i)
  change fourierL1Level (fun blk => g (ρ.fill blk)) k ≤
    fourierL1Level (fun x : BitString N => f (ρN.fill x)) k
  let Off := {i : Fin N // ¬ ∃ p : ι, emb p = i} → Bool
  let spN : BitString N ≃ (ι → Bool) × Off :=
    { toFun := fun x => (fun p => x (emb p), fun j => x j.1)
      invFun := fun q i =>
        if h : ∃ p : ι, emb p = i then q.1 h.choose else q.2 ⟨i, h⟩
      left_inv := fun x => funext fun i => by
        by_cases h : ∃ p : ι, emb p = i
        · simp only [h, ↓reduceDIte, h.choose_spec]
        · simp only [h, ↓reduceDIte]
      right_inv := fun ⟨blk, off⟩ => Prod.ext
        (funext fun p => by
          have hex : ∃ q : ι, emb q = emb p := ⟨p, rfl⟩
          simp only [hex, ↓reduceDIte, emb.injective hex.choose_spec])
        (funext fun ⟨i, hi⟩ => by simp only [hi, ↓reduceDIte]) }
  have hcoeff_eq (S : Finset ι) :
      Cslib.BitString.fourierCoeff (fun blk => g (ρ.fill blk)) S =
        Cslib.BitString.fourierCoeff (fun x : BitString N => f (ρN.fill x)) (S.map emb) := by
    have hfill (blk : ι → Bool) (off : Off) :
        ρN.fill (spN.symm (blk, off)) =
          fun i => if h : ∃ p : ι, emb p = i then (ρ.fill blk) h.choose else c i := by
      funext i
      simp only [PartialAssignment.fill, ρN, spN, Equiv.coe_fn_symm_mk]
      by_cases h : ∃ p : ι, emb p = i
      · simp only [h, ↓reduceDIte]
      · simp only [h, ↓reduceDIte, Option.getD_some]
    have hchi (blk : ι → Bool) (off : Off) :
        chi ℝ (S.map emb) (spN.symm (blk, off)) = chi ℝ S blk := by
      rw [chi, Finset.prod_map, chi]
      refine Finset.prod_congr rfl fun p _ => ?_
      have h1 : spN.symm (blk, off) (emb p) = blk p :=
        congrFun (congrArg Prod.fst (spN.right_inv (blk, off))) p
      rw [h1]
    unfold Cslib.BitString.fourierCoeff
    simp only [Finset.expect_eq_sum_div_card]
    rw [← Equiv.sum_comp spN.symm, Fintype.sum_prod_type]
    simp_rw [hfill, hchi, Finset.sum_const, nsmul_eq_mul, ← Finset.mul_sum,
      Finset.card_univ, Fintype.card_congr spN, Fintype.card_prod, Nat.cast_mul]
    have hoff_ne : (Fintype.card Off : ℝ) ≠ 0 := by positivity
    rw [mul_comm (Fintype.card (ι → Bool) : ℝ), mul_div_mul_left _ _ hoff_ne]
  rw [fourierL1Level_eq_sum]
  simp_rw [hcoeff_eq]
  have hinj : ∑ S ∈ (Finset.univ : Finset ι).powersetCard k,
        |Cslib.BitString.fourierCoeff (fun x : BitString N => f (ρN.fill x)) (S.map emb)| =
      ∑ T ∈ ((Finset.univ : Finset ι).powersetCard k).image (Finset.map emb),
        |Cslib.BitString.fourierCoeff (fun x : BitString N => f (ρN.fill x)) T| := by
    symm
    exact Finset.sum_image fun S₁ _ S₂ _ h => Finset.map_injective emb h
  rw [hinj]
  refine Finset.sum_le_sum_of_subset_of_nonneg ?_ fun _ _ _ => abs_nonneg _
  intro T hT
  obtain ⟨S, hS, rfl⟩ := Finset.mem_image.mp hT
  exact Finset.mem_powersetCard.mpr ⟨Finset.subset_univ _, by
    rw [Finset.card_map, (Finset.mem_powersetCard.mp hS).2]⟩

/-- **Hybrid `AC⁰` fooling bound for `forrDist N`**: for EVERY `N ≥ 2^200` and EVERY unbounded
fan-in Boolean circuit `C : Circuit Unbounded.signature N 1`, letting `L = Nat.log 2 N`,
`K = forrNumBlocks L`, `m = forrBlockDim L`, and `s = max 2 (Nat.log 2 ((C.size + 2) * N + 1) + 2)`,
`|Pr_{x ~ forrDist N}[C(x) = 1] - Pr_{y ~ U_N}[C(y) = 1]| ≤
  (K / 2) * (4 * ε(m)^2 / √(2^m) * (8 * (16 s + 1)^{2(d+1)} * (s^2 + 1)) + 128 / 2^m)`. -/
theorem abs_expect_forrDist_circuit_sub_uniform_le {N : ℕ} (hN : 2 ^ forrMinLogN ≤ N)
    (C : Circuit Unbounded.signature N 1) :
    let L := Nat.log 2 N
    let K := forrNumBlocks L
    let m := forrBlockDim L
    let s := max 2 (Nat.log 2 ((C.size + 2) * N + 1) + 2)
    let L₂ : ℝ := 8 * ((16 * s + 1 : ℝ) ^ (2 * (C.depth + 1))) * ((s : ℝ) ^ 2 + 1)
    |∑ x : BitString N, (forrDist hN x).toReal *
          (if (C.eval Unbounded.interpretation x) 0 then 1 else 0) -
        Finset.univ.expect (fun x : BitString N =>
          if (C.eval Unbounded.interpretation x) 0 then (1 : ℝ) else 0)| ≤
      (K : ℝ) * (4 * forrEps m ^ 2 / Real.sqrt ((2 : ℝ) ^ m) * L₂ + 128 / (2 : ℝ) ^ m) := by
  intro L K m s L₂
  have hL : forrMinLogN ≤ L :=
    forrMinLogN_le_log hN
  have hm4 : 4 ≤ m := by have := (forrBlockDim_ge_42 hL).1; omega
  have h2L_le : 2 ^ L ≤ N := Nat.pow_log_le_self 2 (forrN_ne_zero hN)
  let f : BitString N → ℝ := fun x => signVal ((C.eval Unbounded.interpretation x) 0)
  have hind_eq (x : BitString N) :
      (if (C.eval Unbounded.interpretation x) 0 then (1 : ℝ) else 0) = (1 - f x) / 2 := by
    dsimp only [f]; cases (C.eval Unbounded.interpretation x) 0 <;> simp
  -- Relate indicator difference to `f = signVal ∘ C` difference (`factor 1 / 2`).
  have hsum_forr1 : ∑ x : BitString N, (forrDist hN x).toReal = 1 := by
    have h1 := (forrDist hN).tsum_coe; rw [tsum_fintype] at h1
    have h2 := congrArg ENNReal.toReal h1
    rwa [ENNReal.toReal_sum fun _ _ => PMF.apply_ne_top _ _, ENNReal.toReal_one] at h2
  have hdiff_half :
      |∑ x : BitString N, (forrDist hN x).toReal *
          (if (C.eval Unbounded.interpretation x) 0 then 1 else 0) -
        Finset.univ.expect (fun x : BitString N =>
          if (C.eval Unbounded.interpretation x) 0 then (1 : ℝ) else 0)| ≤
      |∑ x : BitString N, (forrDist hN x).toReal * f x - Finset.univ.expect f| := by
    simp_rw [hind_eq]
    have h1 : ∑ x : BitString N, (forrDist hN x).toReal * ((1 - f x) / 2) =
        (1 - ∑ x : BitString N, (forrDist hN x).toReal * f x) / 2 := by
      have hre (x : BitString N) : (forrDist hN x).toReal * ((1 - f x) / 2) =
          ((forrDist hN x).toReal - (forrDist hN x).toReal * f x) / 2 := by ring
      simp_rw [hre, ← Finset.sum_div, Finset.sum_sub_distrib, hsum_forr1]
    have h2 : Finset.univ.expect (fun x : BitString N => (1 - f x) / 2) =
        (1 - Finset.univ.expect f) / 2 := by
      simp only [Finset.expect_eq_sum_div_card, ← Finset.sum_div, Finset.sum_sub_distrib,
        Finset.sum_const, nsmul_eq_mul, mul_one]
      have hne : ((Finset.univ : Finset (BitString N)).card : ℝ) ≠ 0 := by positivity
      field_simp [hne]
    rw [h1, h2, show (1 - ∑ x, (forrDist hN x).toReal * f x) / 2 - (1 - Finset.univ.expect f) / 2 =
        -(∑ x, (forrDist hN x).toReal * f x - Finset.univ.expect f) / 2 by ring,
      abs_div, abs_neg, abs_of_pos (by norm_num : (0 : ℝ) < 2)]
    linarith [abs_nonneg (∑ x : BitString N, (forrDist hN x).toReal * f x - Finset.univ.expect f)]
  refine hdiff_half.trans ?_
  -- Hybrid distribution `H r`: blocks `< r` from `forrBlockDist m`, blocks `≥ r` uniform,
  -- plus uniform `tail`.
  let Block := ForrCoord m → Bool
  let Tail := Fin (N - 2 ^ L) → Bool
  let hybridPMF (r : ℕ) : PMF (Fin K → Block) :=
    PMF.pi fun b : Fin K => if b.1 < r then forrBlockDist m hm4 else PMF.uniformOfFintype Block
  let hybridExp (r : ℕ) : ℝ :=
    ∑ blocks : Fin K → Block, (hybridPMF r blocks).toReal *
      Finset.univ.expect fun tail : Tail => f (assembleForrBits hN blocks tail)
  have hH_K : hybridExp K = ∑ x : BitString N, (forrDist hN x).toReal * f x := by
    have hforr_eq : forrDist hN =
        (PMF.pi fun _ : Fin K => forrBlockDist m hm4).bind fun blocks =>
          (PMF.uniformOfFintype Tail).map fun tail => assembleForrBits hN blocks tail := rfl
    rw [hforr_eq, PMF.sum_bind_mul]
    dsimp only [hybridExp]
    have hpi : hybridPMF K = PMF.pi fun _ : Fin K => forrBlockDist m hm4 := by
      ext blocks
      simp only [hybridPMF, PMF.pi_apply]
      refine Finset.prod_congr rfl fun b _ => by rw [ite_eq_left b.2]
    rw [hpi]
    refine Finset.sum_congr rfl fun blocks _ => ?_
    refine congrArg (((PMF.pi fun _ : Fin K => forrBlockDist m hm4) blocks).toReal * ·) ?_
    rw [PMF.sum_map_mul]
    have ht_unif (tail : Tail) :
        ((PMF.uniformOfFintype Tail) tail).toReal = (Fintype.card Tail : ℝ)⁻¹ := by
      rw [PMF.uniformOfFintype_apply, ENNReal.toReal_inv, ENNReal.toReal_natCast]
    simp_rw [ht_unif]
    rw [Finset.expect_eq_sum_div_card, div_eq_inv_mul, Finset.mul_sum, Finset.card_univ]
  have hH_0 : hybridExp 0 = Finset.univ.expect f := by
    dsimp only [hybridExp, hybridPMF]
    have hpi0 : (PMF.pi fun b : Fin K =>
          if b.1 < 0 then forrBlockDist m hm4 else PMF.uniformOfFintype Block) =
        PMF.uniformOfFintype (Fin K → Block) := by
      ext blocks
      rw [PMF.pi_apply, PMF.uniformOfFintype_apply]
      have h0 : ∀ b : Fin K, ¬ b.1 < 0 := fun _ => Nat.not_lt_zero _
      simp_rw [ite_eq_right (h0 _)]
      have hb_unif (b : Fin K) :
          (PMF.uniformOfFintype Block) (blocks b) = (Fintype.card Block : ENNReal)⁻¹ :=
        PMF.uniformOfFintype_apply _
      simp_rw [hb_unif]
      have hc : Fintype.card Block ^ K = Fintype.card (Fin K → Block) := by
        symm; rw [Fintype.card_fun, Fintype.card_fin]
      rw [Finset.prod_const, Finset.card_univ, Fintype.card_fin, ← ENNReal.inv_pow,
        ← Nat.cast_pow, hc]
    rw [hpi0]
    simp_rw [PMF.uniformOfFintype_apply, ENNReal.toReal_inv, ENNReal.toReal_natCast,
      Finset.expect_eq_sum_div_card, Finset.card_univ, div_eq_inv_mul, ← Finset.mul_sum]
    rw [← mul_assoc, ← mul_inv, ← Nat.cast_mul, ← Fintype.card_prod,
      ← Fintype.sum_prod_type', Fintype.card_congr (forrBitsEquiv hN)]
    exact congrArg ((Fintype.card (BitString N) : ℝ)⁻¹ * ·)
      (Equiv.sum_comp (forrBitsEquiv hN) f)
  -- Bound each hybrid step `|hybridExp (r + 1) - hybridExp r|` using
  -- `abs_expect_forrBlockDist_sub_uniform_le` + `fourierL1Level_two_circuit_restrict_le`!
  have hstep (r : ℕ) (hr : r < K) :
      |hybridExp (r + 1) - hybridExp r| ≤
        4 * forrEps m ^ 2 / Real.sqrt ((2 : ℝ) ^ m) * L₂ + 128 / (2 : ℝ) ^ m := by
    let b₀ : Fin K := ⟨r, hr⟩
    let Rest := {b : Fin K // b ≠ b₀} → Block
    let split : (Fin K → Block) ≃ Rest × Block :=
      { toFun := fun bs => (fun b => bs b.1, bs b₀)
        invFun := fun p b => if hb : b = b₀ then p.2 else p.1 ⟨b, hb⟩
        left_inv := fun bs => funext fun b => by by_cases hb : b = b₀ <;> simp [hb]
        right_inv := fun ⟨rest, blk⟩ => Prod.ext
          (funext fun ⟨b, hb⟩ => by simp [hb]) (by simp) }
    let P_rest : PMF Rest :=
      PMF.pi fun b : {b : Fin K // b ≠ b₀} =>
        if b.1.1 < r then forrBlockDist m hm4 else PMF.uniformOfFintype Block
    have hsplit_prob (s : ℕ) (hs : s = r ∨ s = r + 1) (rest : Rest) (blk : Block) :
        (hybridPMF s (split.symm (rest, blk))).toReal =
          (P_rest rest).toReal *
            (if s = r + 1 then forrBlockDist m hm4 blk
              else PMF.uniformOfFintype Block blk).toReal := by
      dsimp only [hybridPMF, P_rest]
      rw [PMF.pi_apply, PMF.pi_apply, ENNReal.toReal_prod, ENNReal.toReal_prod,
        ← Finset.mul_prod_erase _ _ (Finset.mem_univ b₀), mul_comm]
      refine congrArg₂ (· * ·) ?_ ?_
      · refine Finset.prod_bij (fun b _ => ⟨b, (Finset.mem_erase.mp (by assumption)).1⟩)
          (fun _ _ => Finset.mem_univ _)
          (fun _ _ _ _ h => congrArg Subtype.val h)
          (fun ⟨b, hb⟩ _ => ⟨b, Finset.mem_erase.mpr ⟨hb, Finset.mem_univ _⟩, rfl⟩)
          fun b hb => ?_
        have hne : b ≠ b₀ := (Finset.mem_erase.mp hb).1
        have hne_val : b.1 ≠ r := fun h => hne (Fin.ext h)
        have hlt_iff : b.1 < s ↔ b.1 < r := by rcases hs with rfl | rfl <;> omega
        simp [split, hne, hlt_iff]
      · rcases hs with rfl | rfl
        · simp [split, b₀]
        · simp [split, b₀]
    have hdiff_eq : hybridExp (r + 1) - hybridExp r =
        ∑ rest : Rest, (P_rest rest).toReal *
          Finset.univ.expect fun tail : Tail =>
            let g : Block → ℝ := fun blk => f (assembleForrBits hN (split.symm (rest, blk)) tail)
            (∑ blk : Block, (forrBlockDist m hm4 blk).toReal * g blk) - Finset.univ.expect g := by
      dsimp only [hybridExp]
      rw [← Equiv.sum_comp split.symm, ← Equiv.sum_comp split.symm,
        Fintype.sum_prod_type, Fintype.sum_prod_type, ← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun rest _ => ?_
      have hsp1 (blk : Block) :
          (hybridPMF (r + 1) (split.symm (rest, blk))).toReal =
            (P_rest rest).toReal * (forrBlockDist m hm4 blk).toReal := by
        simpa only [↓reduceIte] using hsplit_prob (r + 1) (Or.inr rfl) rest blk
      have hsp0 (blk : Block) :
          (hybridPMF r (split.symm (rest, blk))).toReal =
            (P_rest rest).toReal * (PMF.uniformOfFintype Block blk).toReal := by
        simpa only [Nat.ne_of_lt (Nat.lt_succ_self r), ↓reduceIte] using
          hsplit_prob r (Or.inl rfl) rest blk
      simp_rw [hsp1, hsp0, mul_assoc, ← Finset.mul_sum, ← mul_sub]
      refine congrArg ((P_rest rest).toReal * ·) ?_
      have hu : ∑ blk : Block, (PMF.uniformOfFintype Block blk).toReal *
            Finset.univ.expect (fun tail : Tail =>
              f (assembleForrBits hN (split.symm (rest, blk)) tail)) =
          Finset.univ.expect fun tail : Tail =>
            Finset.univ.expect fun blk : Block =>
              f (assembleForrBits hN (split.symm (rest, blk)) tail) := by
        have hbu (blk : Block) :
            (PMF.uniformOfFintype Block blk).toReal = (Fintype.card Block : ℝ)⁻¹ := by
          rw [PMF.uniformOfFintype_apply, ENNReal.toReal_inv, ENNReal.toReal_natCast]
        simp_rw [hbu, ← Finset.mul_sum, Finset.expect_eq_sum_div_card, Finset.card_univ,
          div_eq_inv_mul]
        rw [← Finset.mul_sum, Finset.sum_comm, ← Finset.mul_sum]
        ring
      rw [hu]
      simp_rw [Finset.mul_expect]
      rw [← Finset.expect_sum_comm, ← Finset.expect_sub_distrib]
    -- For every fixed `(rest, tail)`, the slice `g(blk)` is a partial-assignment restriction of
    -- `C` relabeled by the coordinate injection `forrCoordIndex hL b₀`!
    have hg_bound (rest : Rest) (tail : Tail) :
        let g : Block → ℝ := fun blk => f (assembleForrBits hN (split.symm (rest, blk)) tail)
        |∑ blk : Block, (forrBlockDist m hm4 blk).toReal * g blk - Finset.univ.expect g| ≤
          4 * forrEps m ^ 2 / Real.sqrt ((2 : ℝ) ^ m) * L₂ + 128 / (2 : ℝ) ^ m := by
      classical
      intro g
      refine abs_expect_forrBlockDist_sub_uniform_le hm4 g (fun _ => by simp [g, f]) L₂ fun ρ => ?_
      let emb : ForrCoord m ↪ Fin N :=
        ⟨fun p => ⟨(forrCoordIndex hL b₀ p).1, (forrCoordIndex hL b₀ p).2.trans_le h2L_le⟩,
         fun p₁ p₂ h => by
           have hval : (forrCoordIndex hL b₀ p₁).1 = (forrCoordIndex hL b₀ p₂).1 :=
             congrArg (fun x : Fin N => x.1) h
           have h1 : forrCoordIndex hL b₀ p₁ = forrCoordIndex hL b₀ p₂ := Fin.ext hval
           exact congrArg Prod.snd
             (forrCoordIndex_injective hL (a₁ := (b₀, p₁)) (a₂ := (b₀, p₂)) h1)⟩
      let c : Fin N → Bool := assembleForrBits hN (split.symm (rest, fun _ => false)) tail
      let ρN : PartialAssignment (Fin N) := fun i =>
        if h : ∃ p : ForrCoord m, emb p = i then ρ h.choose else some (c i)
      have hg_eq : (fun blk => g (ρ.fill blk)) =
          fun blk => f (fun i => if h : ∃ p : ForrCoord m, emb p = i then (ρ.fill blk) h.choose
            else c i) := by
        funext blk
        refine congrArg f (funext fun i => ?_)
        dsimp only [assembleForrBits, c]
        by_cases hi : i.1 < 2 ^ Nat.log 2 N
        · rw [dite_eq_left hi]
          set bp := (forrCoordEquiv hL).symm ⟨i.1, hi⟩
          by_cases hb : bp.1 = b₀
          · have hbp2 : emb bp.2 = i := by
              refine Fin.ext ?_
              have hap := (forrCoordEquiv hL).apply_symm_apply ⟨i.1, hi⟩
              have hpair : (b₀, bp.2) = bp := Prod.ext hb.symm rfl
              change (forrCoordIndex hL b₀ bp.2).1 = i.1
              rw [← forrCoordEquiv_apply hL, hpair, hap]
            have hex : ∃ p : ForrCoord m, emb p = i := ⟨bp.2, hbp2⟩
            have hch' : hex.choose = bp.2 := emb.injective (hex.choose_spec.trans hbp2.symm)
            rw [dite_eq_left hex, hch']
            simp only [split, Equiv.coe_fn_symm_mk, hb, ↓reduceDIte]
          · have hnex : ¬ ∃ p : ForrCoord m, emb p = i := by
              rintro ⟨p, hp⟩
              have h1 : (⟨i.1, hi⟩ : Fin (2 ^ L)) = forrCoordEquiv hL (b₀, p) := by
                rw [forrCoordEquiv_apply]
                exact Fin.ext (congrArg (fun x : Fin N => x.1) hp.symm)
              have h2 : bp = (b₀, p) := by
                dsimp only [bp]; rw [h1, (forrCoordEquiv hL).symm_apply_apply]
              exact hb (congrArg Prod.fst h2)
            rw [dite_eq_right hnex, dite_eq_left hi]
            have hbp_eq : (forrCoordEquiv (forrMinLogN_le_log hN)).symm ⟨i.1, hi⟩ = bp := rfl
            rw [hbp_eq]
            simp only [split, Equiv.coe_fn_symm_mk, hb, ↓reduceDIte]
        · have hnex : ¬ ∃ p : ForrCoord m, emb p = i := by
            rintro ⟨p, hp⟩
            have hlt : (forrCoordIndex hL b₀ p).1 < 2 ^ Nat.log 2 N := (forrCoordIndex hL b₀ p).2
            have hv : (forrCoordIndex hL b₀ p).1 = i.1 := congrArg (fun x : Fin N => x.1) hp
            omega
          rw [dite_eq_right hi, dite_eq_right hnex, dite_eq_right hi]
      rw [hg_eq]
      have h1 := fourierL1Level_embed_restrict_le emb c ρ
        (fun x => signVal ((C.eval Unbounded.interpretation x) 0)) 2
      have h2 := fourierL1Level_two_circuit_restrict_le C ρN
      exact h1.trans h2
    -- Average `hg_bound` over `rest ~ P_rest` and uniform `tail`.
    rw [hdiff_eq]
    have hsum_P : ∑ rest : Rest, (P_rest rest).toReal = 1 := by
      have h1 := P_rest.tsum_coe; rw [tsum_fintype] at h1
      have h2 := congrArg ENNReal.toReal h1
      rwa [ENNReal.toReal_sum fun _ _ => PMF.apply_ne_top _ _, ENNReal.toReal_one] at h2
    calc |∑ rest : Rest, (P_rest rest).toReal *
            Finset.univ.expect fun tail : Tail =>
              (∑ blk : Block, (forrBlockDist m hm4 blk).toReal *
                  f (assembleForrBits hN (split.symm (rest, blk)) tail)) -
                Finset.univ.expect (fun blk : Block =>
                  f (assembleForrBits hN (split.symm (rest, blk)) tail))|
        ≤ ∑ rest : Rest, (P_rest rest).toReal *
            (4 * forrEps m ^ 2 / Real.sqrt ((2 : ℝ) ^ m) * L₂ + 128 / (2 : ℝ) ^ m) := by
          refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun rest _ => ?_)
          rw [abs_mul, abs_of_nonneg ENNReal.toReal_nonneg]
          refine mul_le_mul_of_nonneg_left ?_ ENNReal.toReal_nonneg
          have hcard_pos : (0 : ℝ) < ((Finset.univ : Finset Tail).card : ℝ) :=
            Nat.cast_pos.mpr Finset.univ_nonempty.card_pos
          rw [Finset.expect_eq_sum_div_card, abs_div, abs_of_pos hcard_pos,
            div_le_iff₀ hcard_pos]
          refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
          calc ∑ tail : Tail, _
              ≤ ∑ _tail : Tail, (4 * forrEps m ^ 2 / Real.sqrt ((2 : ℝ) ^ m) * L₂ +
                  128 / (2 : ℝ) ^ m) := Finset.sum_le_sum fun tail _ => hg_bound rest tail
            _ = _ := by rw [Finset.sum_const, nsmul_eq_mul, mul_comm]
      _ = 4 * forrEps m ^ 2 / Real.sqrt ((2 : ℝ) ^ m) * L₂ + 128 / (2 : ℝ) ^ m := by
          rw [← Finset.sum_mul, hsum_P, one_mul]
  -- Telescope across `r = 0, ..., K - 1`.
  rw [← hH_K, ← hH_0, ← Finset.sum_range_sub hybridExp K]
  calc |∑ r ∈ Finset.range K, (hybridExp (r + 1) - hybridExp r)|
      ≤ ∑ r ∈ Finset.range K, |hybridExp (r + 1) - hybridExp r| := Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ _r ∈ Finset.range K,
          (4 * forrEps m ^ 2 / Real.sqrt ((2 : ℝ) ^ m) * L₂ + 128 / (2 : ℝ) ^ m) :=
        Finset.sum_le_sum fun r hr => hstep r (Finset.mem_range.mp hr)
    _ = (K : ℝ) * (4 * forrEps m ^ 2 / Real.sqrt ((2 : ℝ) ^ m) * L₂ + 128 / (2 : ℝ) ^ m) := by
        rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]

/-! ### Boosted Multi-Block Quantum Distinguisher and `lem_forr` -/

/-- The single-block 2-query acceptance probability `forrPhi m (block b)^2` on an `N`-bit oracle
`x : BitString N` — achieved directly by `forrBlockGates` in 2 quantum queries. -/
noncomputable def forrBlockAcceptProb {N : ℕ} (hN : 2 ^ forrMinLogN ≤ N) (x : BitString N)
    (b : Fin (forrNumBlocks (Nat.log 2 N))) : ℝ :=
  forrPhi (forrBlockDim (Nat.log 2 N)) (extractForrBlock hN x b) ^ 2

theorem forrBlockAcceptProb_mem_Icc {N : ℕ} (hN : 2 ^ forrMinLogN ≤ N) (x : BitString N)
    (b : Fin (forrNumBlocks (Nat.log 2 N))) :
    forrBlockAcceptProb hN x b ∈ Set.Icc 0 1 := by
  unfold forrBlockAcceptProb
  refine ⟨sq_nonneg _, ?_⟩
  have h1 := abs_forrPhi_le_one (forrBlockDim (Nat.log 2 N)) (extractForrBlock hN x b)
  have hsq : |forrPhi (forrBlockDim (Nat.log 2 N)) (extractForrBlock hN x b)| ^ 2 ≤ 1 ^ 2 :=
    pow_le_pow_left₀ (abs_nonneg _) h1 2
  simpa [sq_abs] using hsq

/-- Independent Bernoulli product outcome PMF of running `forrBlockGates` in parallel on all
`K(log₂ N)` blocks (`2 * K(log₂ N)` total quantum queries). -/
noncomputable def forrMultiBlockOutcomePMF {N : ℕ} (hN : 2 ^ forrMinLogN ≤ N) (x : BitString N) :
    PMF (Fin (forrNumBlocks (Nat.log 2 N)) → Bool) :=
  PMF.pi fun b =>
    let p := forrBlockAcceptProb hN x b
    have hp := forrBlockAcceptProb_mem_Icc hN x b
    PMF.ofFintype (fun bit => ENNReal.ofReal (if bit then p else 1 - p)) (by
      rw [Fintype.sum_bool, ite_eq_left rfl, ite_eq_right Bool.false_ne_true,
        ← ENNReal.ofReal_add hp.1 (by linarith [hp.2])]
      dsimp only [p]
      simp)

/-- Acceptance probability of the `2 * K(log₂ N)`-query quantum Forrelation distinguisher on
oracle `x : BitString N`: accepts iff the empirical count of `0^m` block outcomes is at least
`(3 / 16) * ε(m)^4 * K`. -/
noncomputable def forrMultiBlockAcceptProb {N : ℕ} (hN : 2 ^ forrMinLogN ≤ N) (x : BitString N) :
    ℝ :=
  let L := Nat.log 2 N
  let K := forrNumBlocks L
  let m := forrBlockDim L
  ((forrMultiBlockOutcomePMF hN x).toOuterMeasure
    {z | (K : ℝ) * (3 / 16 * forrEps m ^ 4) ≤
      ∑ b : Fin K, if z b then (1 : ℝ) else 0}).toReal

/-- Explicit finite-sum formula for `forrMultiBlockAcceptProb` over block-outcome vectors. -/
theorem forrMultiBlockAcceptProb_eq {N : ℕ} (hN : 2 ^ forrMinLogN ≤ N) (x : BitString N) :
    forrMultiBlockAcceptProb hN x =
      ∑ p : Fin (forrNumBlocks (Nat.log 2 N)) → Bool,
        (∏ b : Fin (forrNumBlocks (Nat.log 2 N)),
          if p b then forrPhi (forrBlockDim (Nat.log 2 N)) (extractForrBlock hN x b) ^ 2
          else 1 - forrPhi (forrBlockDim (Nat.log 2 N)) (extractForrBlock hN x b) ^ 2) *
        if decide ((forrNumBlocks (Nat.log 2 N) : ℝ) *
            (3 / 16 * forrEps (forrBlockDim (Nat.log 2 N)) ^ 4) ≤
            ∑ b : Fin (forrNumBlocks (Nat.log 2 N)), if p b then (1 : ℝ) else 0)
        then 1 else 0 := by
  dsimp only [forrMultiBlockAcceptProb, forrMultiBlockOutcomePMF]
  rw [PMF.toOuterMeasure_apply, tsum_fintype,
    ENNReal.toReal_sum fun p _ => by
      simp only [Set.indicator]; split_ifs
      · exact PMF.apply_ne_top _ p
      · exact ENNReal.zero_ne_top]
  refine Finset.sum_congr rfl fun p _ => ?_
  simp only [Set.indicator, Set.mem_ofPred_eq, PMF.pi_apply, PMF.ofFintype_apply]
  by_cases hth : (forrNumBlocks (Nat.log 2 N) : ℝ) *
      (3 / 16 * forrEps (forrBlockDim (Nat.log 2 N)) ^ 4) ≤
      ∑ b : Fin (forrNumBlocks (Nat.log 2 N)), if p b then (1 : ℝ) else 0
  · simp only [hth, ↓reduceIte, decide_true, mul_one, ENNReal.toReal_prod]
    refine Finset.prod_congr rfl fun b _ => ?_
    have hp := forrBlockAcceptProb_mem_Icc hN x b
    rw [ENNReal.toReal_ofReal (by cases p b <;> simp [hp.1, sub_nonneg.mpr hp.2])]
    rfl
  · simp only [hth, ↓reduceIte, decide_false, Bool.false_eq_true, mul_zero, ENNReal.toReal_zero]

private lemma forrDim_setup {N : ℕ} (hN : 2 ^ forrMinLogN ≤ N) :
    forrMinLogN ≤ Nat.log 2 N ∧ 42 ≤ forrBlockDim (Nat.log 2 N) ∧
      forrBlockDim (Nat.log 2 N) ≤ Nat.log 2 N := by
  have hL := forrMinLogN_le_log hN
  have h42 := forrBlockDim_ge_42 hL
  exact ⟨hL, h42.1, by omega⟩

private lemma forr_hoeffding_exp_le {N : ℕ} (hN : 2 ^ forrMinLogN ≤ N) :
    Real.exp (-2 * (forrNumBlocks (Nat.log 2 N) : ℝ) *
      (forrEps (forrBlockDim (Nat.log 2 N)) ^ 4 / 16) ^ 2) ≤ 1 / (2 * (N : ℝ) ^ 2) := by
  let L := Nat.log 2 N
  let K := forrNumBlocks L
  let m := forrBlockDim L
  obtain ⟨_, hm42, hmL⟩ : forrMinLogN ≤ L ∧ 42 ≤ m ∧ m ≤ L := forrDim_setup hN
  have hN_lt : (N : ℝ) < (2 : ℝ) ^ (L + 1) := by
    have : N < 2 ^ (L + 1) := Nat.lt_pow_succ_log_self one_lt_two N
    exact_mod_cast this
  have hK_ge : (2 : ℝ) ^ 40 * ((L : ℝ) + 2) ^ 9 ≤ (K : ℝ) := by
    exact_mod_cast (forrNumBlocks_bounds L).1
  have hm_le_L2 : (m : ℝ) ≤ (L : ℝ) + 2 := by exact_mod_cast (hmL.trans (by omega))
  have hm_pos : (0 : ℝ) < (m : ℝ) := by exact_mod_cast (by omega : 0 < m)
  have hL2_pos : (0 : ℝ) < (L : ℝ) + 2 := by positivity
  have hgam_ge : (forrEps m ^ 4 / 16) ^ 2 ≥ 1 / ((2 : ℝ) ^ 40 * ((L : ℝ) + 2) ^ 8) := by
    have h1 : (forrEps m ^ 4 / 16) ^ 2 = 1 / ((2 : ℝ) ^ 40 * (m : ℝ) ^ 8) := by
      rw [forrEps_eq_inv]; field_simp [hm_pos.ne']; ring
    rw [h1]
    exact one_div_le_one_div_of_le (by positivity)
      (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hm_pos.le hm_le_L2 8) (by positivity))
  have hprod_ge : 2 * ((L : ℝ) + 2) ≤ 2 * (K : ℝ) * (forrEps m ^ 4 / 16) ^ 2 := by
    calc 2 * ((L : ℝ) + 2)
        = 2 * ((2 : ℝ) ^ 40 * ((L : ℝ) + 2) ^ 9) * (1 / ((2 : ℝ) ^ 40 * ((L : ℝ) + 2) ^ 8)) := by
          field_simp [hL2_pos.ne']
      _ ≤ 2 * (K : ℝ) * (forrEps m ^ 4 / 16) ^ 2 :=
          mul_le_mul (mul_le_mul_of_nonneg_left hK_ge (by norm_num)) hgam_ge (by positivity)
            (by positivity)
  have h2N2 : 2 * (N : ℝ) ^ 2 ≤ Real.exp (2 * ((L : ℝ) + 2)) := by
    have h1 : 2 * (N : ℝ) ^ 2 ≤ (2 : ℝ) ^ (2 * L + 3) := by
      have hsq : (N : ℝ) ^ 2 ≤ ((2 : ℝ) ^ (L + 1)) ^ 2 :=
        pow_le_pow_left₀ (Nat.cast_nonneg _) hN_lt.le 2
      calc 2 * (N : ℝ) ^ 2 ≤ 2 * ((2 : ℝ) ^ (L + 1)) ^ 2 := by linarith
        _ = (2 : ℝ) ^ (2 * L + 3) := by rw [← pow_mul, ← pow_succ']; congr 1; omega
    have h2 : (2 : ℝ) ^ (2 * L + 3) ≤ (2 : ℝ) ^ (2 * (L + 2)) :=
      pow_le_pow_right₀ (by norm_num) (by omega)
    have h3 : (2 : ℝ) ^ (2 * (L + 2)) ≤ Real.exp ((2 * (L + 2) : ℕ) : ℝ) := by
      have hbase : (2 : ℝ) ≤ Real.exp 1 := by linarith [Real.add_one_le_exp (1 : ℝ)]
      calc (2 : ℝ) ^ (2 * (L + 2)) ≤ (Real.exp 1) ^ (2 * (L + 2)) :=
            pow_le_pow_left₀ (by norm_num) hbase _
        _ = Real.exp ((2 * (L + 2) : ℕ) : ℝ) := by rw [← Real.exp_nat_mul, mul_one]
    have hcast : ((2 * (L + 2) : ℕ) : ℝ) = 2 * ((L : ℝ) + 2) := by push_cast; ring
    rw [hcast] at h3
    exact (h1.trans h2).trans h3
  have hexp_mono : Real.exp (-2 * (K : ℝ) * (forrEps m ^ 4 / 16) ^ 2) ≤
      Real.exp (-(2 * ((L : ℝ) + 2))) :=
    Real.exp_le_exp.mpr (by linarith)
  exact hexp_mono.trans (by
    rw [Real.exp_neg, one_div]
    exact inv_anti₀ (by have := forrN_pos hN; positivity) h2N2)

/-- Exact compound-Bernoulli Hoeffding lower bound on `forrMultiBlockAcceptProb` under
`forrDist hN`: `1 - 1 / (2 * N^2) ≤ 𝔼_{x ~ forrDist hN}[forrMultiBlockAcceptProb hN x]`. -/
theorem expect_forrDist_forrMultiBlockAcceptProb_ge {N : ℕ} (hN : 2 ^ forrMinLogN ≤ N) :
    1 - 1 / (2 * (N : ℝ) ^ 2) ≤
      ∑ x : BitString N, (forrDist hN x).toReal * forrMultiBlockAcceptProb hN x := by
  let L := Nat.log 2 N
  let K := forrNumBlocks L
  let m := forrBlockDim L
  obtain ⟨hL, hm42, hmL⟩ : forrMinLogN ≤ L ∧ 42 ≤ m ∧ m ≤ L := forrDim_setup hN
  have hm4 : 4 ≤ m := by omega
  -- Marginal acceptance probability per block under `forrBlockDist m`.
  let pD : ℝ := ∑ w : ForrCoord m → Bool, (forrBlockDist m hm4 w).toReal * forrPhi m w ^ 2
  have hpD_ge : forrEps m ^ 4 / 4 ≤ pD := expect_forrBlockDist_forrPhi_sq_ge hm4
  have hpD_le1 : pD ≤ 1 := by
    have hsum1 : ∑ w : ForrCoord m → Bool, (forrBlockDist m hm4 w).toReal = 1 := by
      have h1 := (forrBlockDist m hm4).tsum_coe; rw [tsum_fintype] at h1
      have h2 := congrArg ENNReal.toReal h1
      rwa [ENNReal.toReal_sum fun _ _ => PMF.apply_ne_top _ _, ENNReal.toReal_one] at h2
    calc pD ≤ ∑ w : ForrCoord m → Bool, (forrBlockDist m hm4 w).toReal * 1 := by
          refine Finset.sum_le_sum fun w _ => mul_le_mul_of_nonneg_left ?_ ENNReal.toReal_nonneg
          have h1 := abs_forrPhi_le_one m w
          have hsq : |forrPhi m w| ^ 2 ≤ 1 ^ 2 := pow_le_pow_left₀ (abs_nonneg _) h1 2
          simpa [sq_abs] using hsq
      _ = 1 := by simp [hsum1]
  have hpD_nn : 0 ≤ pD :=
    Finset.sum_nonneg fun _ _ => mul_nonneg ENNReal.toReal_nonneg (sq_nonneg _)
  let bernD : PMF Bool := PMF.ofFintype (fun b => ENNReal.ofReal (if b then pD else 1 - pD)) (by
    rw [Fintype.sum_bool, ite_eq_left rfl, ite_eq_right Bool.false_ne_true,
      ← ENNReal.ofReal_add hpD_nn (by linarith)]
    simp)
  -- Marginal of `(forrDist hN).bind (forrMultiBlockOutcomePMF hN)` is `PMF.pi (fun _ => bernD)`.
  have hmarg : (forrDist hN).bind (forrMultiBlockOutcomePMF hN) =
      PMF.pi (fun _ : Fin K => bernD) := by
    ext z
    rw [PMF.bind_apply, tsum_fintype]
    unfold forrDist
    simp_rw [PMF.bind_apply, tsum_fintype, PMF.map_apply, tsum_fintype]
    -- Rewrite sum over `x : BitString N` via `forrBitsEquiv hN`.
    rw [← Equiv.sum_comp (forrBitsEquiv hN), Fintype.sum_prod_type]
    have hpt (blocks : Fin K → ForrCoord m → Bool) (tail : Fin (N - 2 ^ L) → Bool) :
        (∑ blocks', PMF.pi (fun _ : Fin K => forrBlockDist m hm4) blocks' *
            ∑ tail', if assembleForrBits hN blocks tail = assembleForrBits hN blocks' tail'
              then PMF.uniformOfFintype (Fin (N - 2 ^ L) → Bool) tail' else 0) *
          forrMultiBlockOutcomePMF hN (assembleForrBits hN blocks tail) z =
        (PMF.uniformOfFintype (Fin (N - 2 ^ L) → Bool) tail) *
          (PMF.pi (fun _ : Fin K => forrBlockDist m hm4) blocks *
            forrMultiBlockOutcomePMF hN (assembleForrBits hN blocks tail) z) := by
      have hinj : ∀ blocks' tail',
          assembleForrBits hN blocks tail = assembleForrBits hN blocks' tail' ↔
            blocks = blocks' ∧ tail = tail' := fun blocks' tail' =>
        ((forrBitsEquiv hN).injective.eq_iff (a := (blocks, tail)) (b := (blocks', tail'))).trans
          Prod.ext_iff
      rw [Finset.sum_eq_single blocks]
      · rw [Finset.sum_eq_single tail]
        · simp [mul_left_comm, mul_comm]
        · intro tail' _ hne; simp [hinj, Ne.symm hne]
        · intro h; exact absurd (Finset.mem_univ _) h
      · intro blocks' _ hne
        have h0 : (∑ tail' : Fin (N - 2 ^ L) → Bool,
            if assembleForrBits hN blocks tail = assembleForrBits hN blocks' tail'
            then PMF.uniformOfFintype (Fin (N - 2 ^ L) → Bool) tail' else 0) = 0 :=
          Finset.sum_eq_zero fun _ _ => by simp [hinj, Ne.symm hne]
        rw [h0, mul_zero]
      · intro h; exact absurd (Finset.mem_univ _) h
    have hfn : ∀ p : (Fin K → ForrCoord m → Bool) × (Fin (N - 2 ^ L) → Bool),
        forrBitsEquiv hN p = assembleForrBits hN p.1 p.2 := fun _ => rfl
    simp_rw [hfn]
    have hsum_pt :
        (∑ blocks : Fin K → ForrCoord m → Bool, ∑ tail : Fin (N - 2 ^ L) → Bool,
          (∑ blocks' : Fin K → ForrCoord m → Bool,
              PMF.pi (fun _ : Fin K => forrBlockDist m hm4) blocks' *
              ∑ tail' : Fin (N - 2 ^ L) → Bool,
                if assembleForrBits hN blocks tail = assembleForrBits hN blocks' tail'
                then PMF.uniformOfFintype (Fin (N - 2 ^ L) → Bool) tail' else 0) *
            forrMultiBlockOutcomePMF hN (assembleForrBits hN blocks tail) z) =
        ∑ blocks : Fin K → ForrCoord m → Bool, ∑ tail : Fin (N - 2 ^ L) → Bool,
          (PMF.uniformOfFintype (Fin (N - 2 ^ L) → Bool) tail) *
            (PMF.pi (fun _ : Fin K => forrBlockDist m hm4) blocks *
              forrMultiBlockOutcomePMF hN (assembleForrBits hN blocks tail) z) :=
      Finset.sum_congr rfl fun blocks _ => Finset.sum_congr rfl fun tail _ => hpt blocks tail
    rw [hsum_pt]
    have htail_sum : ∑ tail : Fin (N - 2 ^ L) → Bool,
        PMF.uniformOfFintype (Fin (N - 2 ^ L) → Bool) tail = 1 := by
      simpa only [tsum_fintype] using (PMF.uniformOfFintype (Fin (N - 2 ^ L) → Bool)).tsum_coe
    have hblock_indep (blocks : Fin K → ForrCoord m → Bool) (tail : Fin (N - 2 ^ L) → Bool) :
        forrMultiBlockOutcomePMF hN (assembleForrBits hN blocks tail) z =
          ∏ b : Fin K, ENNReal.ofReal
            (if z b then forrPhi m (blocks b) ^ 2 else 1 - forrPhi m (blocks b) ^ 2) := by
      unfold forrMultiBlockOutcomePMF forrBlockAcceptProb
      simp only [PMF.pi_apply, PMF.ofFintype_apply, extractForrBlock_assemble]; rfl
    simp_rw [hblock_indep, ← Finset.sum_mul, htail_sum, one_mul, PMF.pi_apply,
      ← Finset.prod_mul_distrib]
    rw [(Fintype.prod_sum fun (b : Fin K) (w : ForrCoord m → Bool) =>
      forrBlockDist m hm4 w *
        ENNReal.ofReal (if z b then forrPhi m w ^ 2 else 1 - forrPhi m w ^ 2)).symm]
    refine Finset.prod_congr rfl fun b _ => ?_
    dsimp only [bernD]
    rw [PMF.ofFintype_apply]
    have h1 : ∀ w : ForrCoord m → Bool,
        forrBlockDist m hm4 w * ENNReal.ofReal
            (if z b then forrPhi m w ^ 2 else 1 - forrPhi m w ^ 2) =
        ENNReal.ofReal ((forrBlockDist m hm4 w).toReal *
            (if z b then forrPhi m w ^ 2 else 1 - forrPhi m w ^ 2)) := fun w => by
      rw [ENNReal.ofReal_mul ENNReal.toReal_nonneg, ENNReal.ofReal_toReal (PMF.apply_ne_top _ _)]
    simp_rw [h1]
    rw [← ENNReal.ofReal_sum_of_nonneg fun w _ => mul_nonneg ENNReal.toReal_nonneg (by
      split_ifs
      · exact sq_nonneg _
      · have h1 := abs_forrPhi_le_one m w
        have hsq : |forrPhi m w| ^ 2 ≤ 1 ^ 2 := pow_le_pow_left₀ (abs_nonneg _) h1 2
        rw [sq_abs] at hsq; linarith)]
    refine congrArg ENNReal.ofReal ?_
    cases z b
    · simp only [Bool.false_eq_true, ↓reduceIte, mul_sub, mul_one, Finset.sum_sub_distrib]
      have hsum1 : ∑ w : ForrCoord m → Bool, (forrBlockDist m hm4 w).toReal = 1 := by
        have h1 := (forrBlockDist m hm4).tsum_coe; rw [tsum_fintype] at h1
        have h2 := congrArg ENNReal.toReal h1
        rwa [ENNReal.toReal_sum fun _ _ => PMF.apply_ne_top _ _, ENNReal.toReal_one] at h2
      rw [hsum1]
    · simp [pD]
  -- Express `𝔼_{forrDist}[accept]` as `Pr_{PMF.pi bernD}[sum ≥ K * 3/16 * ε^4]`.
  let Good : Set (Fin K → Bool) :=
    {z | (K : ℝ) * (3 / 16 * forrEps m ^ 4) ≤ ∑ b : Fin K, if z b then (1 : ℝ) else 0}
  have hexp_eq :
      ∑ x : BitString N, (forrDist hN x).toReal * forrMultiBlockAcceptProb hN x =
        ((PMF.pi fun _ : Fin K => bernD).toOuterMeasure Good).toReal := by
    rw [← hmarg, PMF.toOuterMeasure_bind_apply]
    simp only [forrMultiBlockAcceptProb, tsum_fintype,
      ENNReal.toReal_sum fun _ _ => ENNReal.mul_ne_top (PMF.apply_ne_top _ _)
        (pmf_toOuterMeasure_ne_top _ _)]
    refine Finset.sum_congr rfl fun x _ => ENNReal.toReal_mul.symm
  rw [hexp_eq]
  -- Apply Hoeffding lower-tail `PMF.pi_sum_le_mean_sub_card_mul` with `γ = forrEps m ^ 4 / 16`.
  have hcompl :
      ((PMF.pi fun _ : Fin K => bernD).toOuterMeasure Good).toReal =
        1 - ((PMF.pi fun _ : Fin K => bernD).toOuterMeasure Goodᶜ).toReal := by
    have hadd : (PMF.pi fun _ : Fin K => bernD).toOuterMeasure Good +
        (PMF.pi fun _ : Fin K => bernD).toOuterMeasure Goodᶜ = 1 := by
      rw [PMF.toOuterMeasure_apply, PMF.toOuterMeasure_apply, ← tsum_add]
      have hfn : (fun z => Set.indicator Good (PMF.pi fun _ : Fin K => bernD) z +
            Set.indicator Goodᶜ (PMF.pi fun _ : Fin K => bernD) z) =
          PMF.pi fun _ : Fin K => bernD := funext fun z => by
        by_cases h : z ∈ Good <;> simp [Set.indicator, h]
      rw [hfn, (PMF.pi fun _ : Fin K => bernD).tsum_coe]
    have hr := congrArg ENNReal.toReal hadd
    rw [ENNReal.toReal_add (pmf_toOuterMeasure_ne_top _ _) (pmf_toOuterMeasure_ne_top _ _),
      ENNReal.toReal_one] at hr
    linarith
  rw [hcompl]
  have hhoeff := PMF.pi_sum_le_mean_sub_card_mul (fun _ : Fin K => bernD)
    (fun _ b => if b then (1 : ℝ) else 0)
    (fun _ b _ => by cases b <;> simp) (γ := forrEps m ^ 4 / 16) (by positivity)
  have hmean :
      ∑ a : Bool, (bernD a).toReal * (if a then (1 : ℝ) else 0) = pD := by
    rw [Fintype.sum_bool]
    simp [bernD, ENNReal.toReal_ofReal hpD_nn]
  have hsub : Goodᶜ ⊆ {z : Fin K → Bool | (∑ b : Fin K, if z b then (1 : ℝ) else 0) ≤
      (∑ _b : Fin K, ∑ a : Bool, (bernD a).toReal * (if a then (1 : ℝ) else 0)) -
        (K : ℝ) * (forrEps m ^ 4 / 16)} := by
    intro z hz
    simp only [Good, Set.mem_compl_iff, Set.mem_ofPred_eq, not_le] at hz
    simp only [Set.mem_ofPred_eq, hmean, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
      nsmul_eq_mul]
    have hK_nn : (0 : ℝ) ≤ (K : ℝ) := Nat.cast_nonneg K
    nlinarith
  have htail_le :
      ((PMF.pi fun _ : Fin K => bernD).toOuterMeasure Goodᶜ).toReal ≤
        Real.exp (-2 * (K : ℝ) * (forrEps m ^ 4 / 16) ^ 2) := by
    rw [Fintype.card_fin] at hhoeff
    exact (ENNReal.toReal_mono (pmf_toOuterMeasure_ne_top _ _)
      ((PMF.pi fun _ : Fin K => bernD).toOuterMeasure.mono hsub)).trans hhoeff
  have hexp_le : Real.exp (-2 * (K : ℝ) * (forrEps m ^ 4 / 16) ^ 2) ≤ 1 / (2 * (N : ℝ) ^ 2) :=
    forr_hoeffding_exp_le hN
  linarith

/-- Symmetric Hoeffding upper bound under the uniform distribution `U_N`:
`𝔼_{x ~ U_N}[forrMultiBlockAcceptProb hN x] ≤ 1 / (2 * N^2)`. -/
theorem expect_uniform_forrMultiBlockAcceptProb_le {N : ℕ} (hN : 2 ^ forrMinLogN ≤ N) :
    Finset.univ.expect (fun x : BitString N => forrMultiBlockAcceptProb hN x) ≤
      1 / (2 * (N : ℝ) ^ 2) := by
  let L := Nat.log 2 N
  let K := forrNumBlocks L
  let m := forrBlockDim L
  obtain ⟨hL, hm42, hmL⟩ : forrMinLogN ≤ L ∧ 42 ≤ m ∧ m ≤ L := forrDim_setup hN
  let pU : ℝ := 1 / (2 : ℝ) ^ m
  have hpU_le : pU ≤ forrEps m ^ 4 / 8 := inv_two_pow_le_forrEps_pow_four_div_eight hm42
  have hpU_nn : 0 ≤ pU := by dsimp only [pU]; positivity
  have hpU_le1 : pU ≤ 1 := by
    dsimp only [pU]; rw [div_le_one (by positivity)]; exact one_le_pow₀ (by norm_num)
  let bernU : PMF Bool := PMF.ofFintype (fun b => ENNReal.ofReal (if b then pU else 1 - pU)) (by
    rw [Fintype.sum_bool, ite_eq_left rfl, ite_eq_right Bool.false_ne_true,
      ← ENNReal.ofReal_add hpU_nn (by linarith)]
    simp)
  -- Marginal of `(uniform (BitString N)).bind (forrMultiBlockOutcomePMF hN)` is `PMF.pi bernU`.
  have hmarg : (PMF.uniformOfFintype (BitString N)).bind (forrMultiBlockOutcomePMF hN) =
      PMF.pi (fun _ : Fin K => bernU) := by
    ext z
    rw [PMF.bind_apply, tsum_fintype, ← Equiv.sum_comp (forrBitsEquiv hN), Fintype.sum_prod_type]
    have hcard_eq : (Fintype.card (BitString N) : ENNReal) =
        (Fintype.card (Fin K → ForrCoord m → Bool) : ENNReal) *
          (Fintype.card (Fin (N - 2 ^ L) → Bool) : ENNReal) := by
      rw [← Nat.cast_mul, ← Fintype.card_prod, Fintype.card_congr (forrBitsEquiv hN)]
    have hblock_indep (blocks : Fin K → ForrCoord m → Bool) (tail : Fin (N - 2 ^ L) → Bool) :
        forrMultiBlockOutcomePMF hN (assembleForrBits hN blocks tail) z =
          ∏ b : Fin K, ENNReal.ofReal
            (if z b then forrPhi m (blocks b) ^ 2 else 1 - forrPhi m (blocks b) ^ 2) := by
      unfold forrMultiBlockOutcomePMF forrBlockAcceptProb
      simp only [PMF.pi_apply, PMF.ofFintype_apply, extractForrBlock_assemble]; rfl
    have hfn : ∀ p, forrBitsEquiv hN p = assembleForrBits hN p.1 p.2 := fun _ => rfl
    have hcard_ne0 : (Fintype.card (Fin K → ForrCoord m → Bool) : ENNReal) ≠ 0 :=
      Nat.cast_ne_zero.mpr Fintype.card_ne_zero
    have htail_ne0 : (Fintype.card (Fin (N - 2 ^ L) → Bool) : ENNReal) ≠ 0 :=
      Nat.cast_ne_zero.mpr Fintype.card_ne_zero
    simp_rw [hfn, PMF.uniformOfFintype_apply, hcard_eq,
      ENNReal.mul_inv (Or.inl hcard_ne0) (Or.inl (ENNReal.natCast_ne_top _)), hblock_indep,
      Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
    have htail_cancel :
        (Fintype.card (Fin (N - 2 ^ L) → Bool) : ENNReal) *
          (((Fintype.card (Fin K → ForrCoord m → Bool) : ENNReal))⁻¹ *
            ((Fintype.card (Fin (N - 2 ^ L) → Bool) : ENNReal))⁻¹) =
        ((Fintype.card (Fin K → ForrCoord m → Bool) : ENNReal))⁻¹ := by
      rw [mul_left_comm, ENNReal.mul_inv_cancel htail_ne0 (ENNReal.natCast_ne_top _), mul_one]
    have hpull :
        ∑ blocks : Fin K → ForrCoord m → Bool,
          (Fintype.card (Fin (N - 2 ^ L) → Bool) : ENNReal) *
            ((((Fintype.card (Fin K → ForrCoord m → Bool) : ENNReal))⁻¹ *
                ((Fintype.card (Fin (N - 2 ^ L) → Bool) : ENNReal))⁻¹) *
              ∏ b : Fin K, ENNReal.ofReal
                (if z b then forrPhi m (blocks b) ^ 2 else 1 - forrPhi m (blocks b) ^ 2)) =
        ∑ blocks : Fin K → ForrCoord m → Bool,
          ∏ b : Fin K, ((Fintype.card (ForrCoord m → Bool) : ENNReal)⁻¹ *
            ENNReal.ofReal
              (if z b then forrPhi m (blocks b) ^ 2 else 1 - forrPhi m (blocks b) ^ 2)) := by
      refine Finset.sum_congr rfl fun blocks _ => ?_
      rw [← mul_assoc, htail_cancel, Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ,
        Fintype.card_fin, ← ENNReal.inv_pow, Fintype.card_fun, Fintype.card_fin, Nat.cast_pow]
    rw [hpull]
    rw [(Fintype.prod_sum fun (b : Fin K) (w : ForrCoord m → Bool) =>
      (Fintype.card (ForrCoord m → Bool) : ENNReal)⁻¹ *
        ENNReal.ofReal (if z b then forrPhi m w ^ 2 else 1 - forrPhi m w ^ 2)).symm, PMF.pi_apply]
    refine Finset.prod_congr rfl fun b _ => ?_
    dsimp only [bernU]
    rw [PMF.ofFintype_apply]
    have h1 (w : ForrCoord m → Bool) :
        (Fintype.card (ForrCoord m → Bool) : ENNReal)⁻¹ *
          ENNReal.ofReal (if z b then forrPhi m w ^ 2 else 1 - forrPhi m w ^ 2) =
        ENNReal.ofReal ((Fintype.card (ForrCoord m → Bool) : ℝ)⁻¹ *
          (if z b then forrPhi m w ^ 2 else 1 - forrPhi m w ^ 2)) := by
      rw [ENNReal.ofReal_mul (by positivity), ENNReal.ofReal_inv_of_pos (by positivity),
        ENNReal.ofReal_natCast]
    simp_rw [h1]
    rw [← ENNReal.ofReal_sum_of_nonneg fun w _ => mul_nonneg (by positivity) (by
      split_ifs
      · exact sq_nonneg _
      · have h1 := abs_forrPhi_le_one m w
        have hsq : |forrPhi m w| ^ 2 ≤ 1 ^ 2 := pow_le_pow_left₀ (abs_nonneg _) h1 2
        rw [sq_abs] at hsq; linarith)]
    refine congrArg ENNReal.ofReal ?_
    rw [← Finset.mul_sum, ← div_eq_inv_mul, ← Finset.card_univ, ← Finset.expect_eq_sum_div_card]
    cases z b
    · simp only [Bool.false_eq_true, ↓reduceIte, Finset.expect_sub_distrib,
        Finset.expect_const Finset.univ_nonempty, expect_uniform_forrPhi_sq, pU]
    · simp only [↓reduceIte, expect_uniform_forrPhi_sq, pU]
  let Good : Set (Fin K → Bool) :=
    {z | (K : ℝ) * (3 / 16 * forrEps m ^ 4) ≤ ∑ b : Fin K, if z b then (1 : ℝ) else 0}
  have hexp_eq :
      Finset.univ.expect (fun x : BitString N => forrMultiBlockAcceptProb hN x) =
        ((PMF.pi fun _ : Fin K => bernU).toOuterMeasure Good).toReal := by
    rw [← hmarg, PMF.toOuterMeasure_bind_apply, tsum_fintype,
      ENNReal.toReal_sum fun _ _ => ENNReal.mul_ne_top (PMF.apply_ne_top _ _)
        (pmf_toOuterMeasure_ne_top _ _)]
    simp_rw [ENNReal.toReal_mul, PMF.uniformOfFintype_apply, ENNReal.toReal_inv,
      ENNReal.toReal_natCast]
    rw [Finset.expect_eq_sum_div_card, div_eq_inv_mul, Finset.mul_sum, Finset.card_univ]
    rfl
  rw [hexp_eq]
  have hhoeff := PMF.pi_sum_ge_mean_add_card_mul (fun _ : Fin K => bernU)
    (fun _ b => if b then (1 : ℝ) else 0)
    (fun _ b _ => by cases b <;> simp) (γ := forrEps m ^ 4 / 16) (by positivity)
  have hmean :
      ∑ a : Bool, (bernU a).toReal * (if a then (1 : ℝ) else 0) = pU := by
    rw [Fintype.sum_bool]
    simp [bernU, ENNReal.toReal_ofReal hpU_nn]
  have hsub : Good ⊆ {z : Fin K → Bool |
      (∑ _b : Fin K, ∑ a : Bool, (bernU a).toReal * (if a then (1 : ℝ) else 0)) +
        (K : ℝ) * (forrEps m ^ 4 / 16) ≤
      ∑ b : Fin K, if z b then (1 : ℝ) else 0} := by
    intro z hz
    simp only [Good, Set.mem_ofPred_eq] at hz ⊢
    simp only [hmean, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    have hK_nn : (0 : ℝ) ≤ (K : ℝ) := Nat.cast_nonneg K
    nlinarith
  have htail_le :
      ((PMF.pi fun _ : Fin K => bernU).toOuterMeasure Good).toReal ≤
        Real.exp (-2 * (K : ℝ) * (forrEps m ^ 4 / 16) ^ 2) := by
    rw [Fintype.card_fin] at hhoeff
    exact (ENNReal.toReal_mono (pmf_toOuterMeasure_ne_top _ _)
      ((PMF.pi fun _ : Fin K => bernU).toOuterMeasure.mono hsub)).trans hhoeff
  exact htail_le.trans (forr_hoeffding_exp_le hN)

/-- All-zero oracle rejection bound: `forrMultiBlockAcceptProb hN 0 ≤ 1 / (2 * N^2)`. -/
theorem forrMultiBlockAcceptProb_zero_le {N : ℕ} (hN : 2 ^ forrMinLogN ≤ N) :
    forrMultiBlockAcceptProb hN (fun _ => false) ≤ 1 / (2 * (N : ℝ) ^ 2) := by
  let L := Nat.log 2 N
  let K := forrNumBlocks L
  let m := forrBlockDim L
  obtain ⟨hL, hm42, hmL⟩ : forrMinLogN ≤ L ∧ 42 ≤ m ∧ m ≤ L := forrDim_setup hN
  have hblock0 (b : Fin K) : forrBlockAcceptProb hN (fun _ => false) b = 1 / (2 : ℝ) ^ m := by
    unfold forrBlockAcceptProb extractForrBlock
    exact forrPhi_zero_sq m
  -- Identical to the uniform proof because `forrBlockAcceptProb hN 0 b = 1 / 2^m = pU`!
  let pU : ℝ := 1 / (2 : ℝ) ^ m
  have hpU_le : pU ≤ forrEps m ^ 4 / 8 := inv_two_pow_le_forrEps_pow_four_div_eight hm42
  have hpU_nn : 0 ≤ pU := by dsimp only [pU]; positivity
  have hpU_le1 : pU ≤ 1 := by
    dsimp only [pU]; rw [div_le_one (by positivity)]; exact one_le_pow₀ (by norm_num)
  let bernU : PMF Bool := PMF.ofFintype (fun b => ENNReal.ofReal (if b then pU else 1 - pU)) (by
    rw [Fintype.sum_bool, ite_eq_left rfl, ite_eq_right Bool.false_ne_true,
      ← ENNReal.ofReal_add hpU_nn (by linarith)]
    simp)
  have hpmf_eq : forrMultiBlockOutcomePMF hN (fun _ => false) =
      PMF.pi (fun _ : Fin K => bernU) := by
    ext z
    simp only [forrMultiBlockOutcomePMF, PMF.pi_apply, PMF.ofFintype_apply, hblock0, bernU, pU]
    rfl
  unfold forrMultiBlockAcceptProb
  rw [hpmf_eq]
  have hhoeff := PMF.pi_sum_ge_mean_add_card_mul (fun _ : Fin K => bernU)
    (fun _ b => if b then (1 : ℝ) else 0)
    (fun _ b _ => by cases b <;> simp) (γ := forrEps m ^ 4 / 16) (by positivity)
  have hmean :
      ∑ a : Bool, (bernU a).toReal * (if a then (1 : ℝ) else 0) = pU := by
    rw [Fintype.sum_bool]; simp [bernU, ENNReal.toReal_ofReal hpU_nn]
  have hsub : {z : Fin K → Bool | (K : ℝ) * (3 / 16 * forrEps m ^ 4) ≤
      ∑ b : Fin K, if z b then (1 : ℝ) else 0} ⊆
      {z : Fin K → Bool |
        (∑ _b : Fin K, ∑ a : Bool, (bernU a).toReal * (if a then (1 : ℝ) else 0)) +
          (K : ℝ) * (forrEps m ^ 4 / 16) ≤
        ∑ b : Fin K, if z b then (1 : ℝ) else 0} := by
    intro z hz
    simp only [Set.mem_ofPred_eq] at hz ⊢
    simp only [hmean, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    have hK_nn : (0 : ℝ) ≤ (K : ℝ) := Nat.cast_nonneg K
    nlinarith
  have htail_le :
      ((PMF.pi fun _ : Fin K => bernU).toOuterMeasure
        {z | (K : ℝ) * (3 / 16 * forrEps m ^ 4) ≤
          ∑ b : Fin K, if z b then (1 : ℝ) else 0}).toReal ≤
        Real.exp (-2 * (K : ℝ) * (forrEps m ^ 4 / 16) ^ 2) := by
    rw [Fintype.card_fin] at hhoeff
    exact (ENNReal.toReal_mono (pmf_toOuterMeasure_ne_top _ _)
      ((PMF.pi fun _ : Fin K => bernU).toOuterMeasure.mono hsub)).trans hhoeff
  exact htail_le.trans (forr_hoeffding_exp_le hN)

/-- **Lemma `lem:forr`** (`main.tex:234-245`, Raz–Tal 2022 Theorem 1.2):
for every `N ≥ 2 ^ 200`, `forrDist hN` over `BitString N` satisfies:
1. The explicit `2 * forrNumBlocks (Nat.log 2 N) ≤ 2 ^ 51 * (Nat.log 2 N + 2) ^ 9`-query quantum
   algorithm distinguishes `forrDist hN` from uniform with advantage `≥ 1 - 1 / N^2`
   (and rejects the all-zero oracle with probability `≥ 1 - 1 / (2 * N^2)`).
2. For every quasipolynomial-size constant-depth circuit `C : Circuit Unbounded.signature N 1`
   with `C.size ≤ 2 ^ (Nat.log 2 N + 2) ^ c` and `C.depth ≤ d`,
   `|Pr_{x ~ forrDist}[C(x) = 1] - Pr_{y ~ U_N}[C(y) = 1]| ≤ P_{c, d}(log₂ N) / √N`. -/
theorem lem_forr {N : ℕ} (hN : 2 ^ forrMinLogN ≤ N) :
    (2 * forrNumBlocks (Nat.log 2 N) ≤ 2 ^ 51 * (Nat.log 2 N + 2) ^ 9) ∧
    (1 - 1 / (N : ℝ) ^ 2 ≤
      |∑ x : BitString N, (forrDist hN x).toReal * forrMultiBlockAcceptProb hN x -
        Finset.univ.expect (fun x : BitString N => forrMultiBlockAcceptProb hN x)|) ∧
    (forrMultiBlockAcceptProb hN (fun _ => false) ≤ 1 / (2 * (N : ℝ) ^ 2)) ∧
    (∀ (C : Circuit Unbounded.signature N 1),
      let L := Nat.log 2 N
      let s := max 2 (Nat.log 2 ((C.size + 2) * N + 1) + 2)
      let L₂ : ℝ := 8 * ((16 * s + 1 : ℝ) ^ (2 * (C.depth + 1))) * ((s : ℝ) ^ 2 + 1)
      |∑ x : BitString N, (forrDist hN x).toReal *
          (if (C.eval Unbounded.interpretation x) 0 then 1 else 0) -
        Finset.univ.expect (fun x : BitString N =>
          if (C.eval Unbounded.interpretation x) 0 then (1 : ℝ) else 0)| ≤
        ((2 : ℝ) ^ 77 * ((L : ℝ) + 2) ^ 14 * L₂) / Real.sqrt (N : ℝ)) := by
  let L := Nat.log 2 N
  let K := forrNumBlocks L
  let m := forrBlockDim L
  obtain ⟨hL, hm42, _⟩ : forrMinLogN ≤ L ∧ 42 ≤ m ∧ m ≤ L := forrDim_setup hN
  have hdim := forrBlockDim_ge_42 hL
  have hKb := forrNumBlocks_bounds L
  refine ⟨by have h := hKb.2; dsimp only [L] at h; omega, ?_,
    forrMultiBlockAcceptProb_zero_le hN, ?_⟩
  · have hD := expect_forrDist_forrMultiBlockAcceptProb_ge hN
    have hU := expect_uniform_forrMultiBlockAcceptProb_le hN
    have h1 : 1 - 1 / (N : ℝ) ^ 2 ≤
        (∑ x : BitString N, (forrDist hN x).toReal * forrMultiBlockAcceptProb hN x) -
          Finset.univ.expect (fun x : BitString N => forrMultiBlockAcceptProb hN x) := by
      have : 1 / (2 * (N : ℝ) ^ 2) + 1 / (2 * (N : ℝ) ^ 2) = 1 / (N : ℝ) ^ 2 := by ring
      linarith
    exact h1.trans (le_abs_self _)
  · intro C
    dsimp only
    let s := max 2 (Nat.log 2 ((C.size + 2) * N + 1) + 2)
    let L₂ : ℝ := 8 * ((16 * s + 1 : ℝ) ^ (2 * (C.depth + 1))) * ((s : ℝ) ^ 2 + 1)
    have hbase := abs_expect_forrDist_circuit_sub_uniform_le hN C
    refine hbase.trans ?_
    clear hbase
    have hN_pos : 0 < N := forrN_pos hN
    have hN_lt : (N : ℝ) < (2 : ℝ) ^ (L + 1) := by
      have : N < 2 ^ (L + 1) := Nat.lt_pow_succ_log_self one_lt_two N; exact_mod_cast this
    have h2L_eq : (2 : ℝ) ^ L = 2 * (K : ℝ) * (2 : ℝ) ^ m := by
      have hnat : 2 ^ L = 2 * K * 2 ^ m := by
        dsimp only [K, forrNumBlocks]
        rw [mul_comm 2 _, ← pow_succ, ← pow_add, hdim.2]
      exact_mod_cast hnat
    have hsqrt_N : Real.sqrt (N : ℝ) ≤ 2 * Real.sqrt (K : ℝ) * Real.sqrt ((2 : ℝ) ^ m) := by
      have h1 : (N : ℝ) ≤ 4 * (K : ℝ) * (2 : ℝ) ^ m := by
        have h2 : (2 : ℝ) ^ (L + 1) = 2 * (2 : ℝ) ^ L := by rw [pow_succ']
        linarith
      calc Real.sqrt (N : ℝ) ≤ Real.sqrt (4 * (K : ℝ) * (2 : ℝ) ^ m) := Real.sqrt_le_sqrt h1
        _ = Real.sqrt 4 * Real.sqrt (K : ℝ) * Real.sqrt ((2 : ℝ) ^ m) := by
            rw [Real.sqrt_mul (by positivity), Real.sqrt_mul (by positivity)]
        _ = 2 * Real.sqrt (K : ℝ) * Real.sqrt ((2 : ℝ) ^ m) := by
            rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
    have hinv_m : 1 / Real.sqrt ((2 : ℝ) ^ m) ≤ 2 * Real.sqrt (K : ℝ) / Real.sqrt (N : ℝ) := by
      have hsqrtN_pos : (0 : ℝ) < Real.sqrt (N : ℝ) := Real.sqrt_pos.mpr (Nat.cast_pos.mpr hN_pos)
      rw [div_le_div_iff₀ (by positivity) hsqrtN_pos, one_mul]
      linarith
    have hK_le : (K : ℝ) ≤ (2 : ℝ) ^ 50 * ((L : ℝ) + 2) ^ 9 := by exact_mod_cast hKb.2
    have hsqrtK_le : Real.sqrt (K : ℝ) ≤ (2 : ℝ) ^ 25 * ((L : ℝ) + 2) ^ 5 := by
      rw [Real.sqrt_le_iff]
      refine ⟨by positivity, ?_⟩
      have hL2_ge1 : (1 : ℝ) ≤ (L : ℝ) + 2 := by
        have : (0 : ℝ) ≤ (L : ℝ) := Nat.cast_nonneg L; linarith
      calc (K : ℝ) ≤ (2 : ℝ) ^ 50 * ((L : ℝ) + 2) ^ 9 := hK_le
        _ ≤ (2 : ℝ) ^ 50 * ((L : ℝ) + 2) ^ 10 := by
            refine mul_le_mul_of_nonneg_left ?_ (by positivity)
            rw [pow_succ]
            exact le_mul_of_one_le_right (by positivity) hL2_ge1
        _ = ((2 : ℝ) ^ 25 * ((L : ℝ) + 2) ^ 5) ^ 2 := by ring
    have hL2_ge : (1 : ℝ) ≤ L₂ := by
      dsimp only [L₂]
      have h1 : (1 : ℝ) ≤ (16 * (s : ℝ) + 1) ^ (2 * (C.depth + 1)) :=
        one_le_pow₀ (by have : (0 : ℝ) ≤ (s : ℝ) := Nat.cast_nonneg s; linarith)
      have h2 : (1 : ℝ) ≤ (s : ℝ) ^ 2 + 1 := by linarith [sq_nonneg (s : ℝ)]
      have h12 : (1 : ℝ) ≤ (16 * (s : ℝ) + 1) ^ (2 * (C.depth + 1)) * ((s : ℝ) ^ 2 + 1) :=
        one_le_mul_of_one_le_of_one_le h1 h2
      linarith
    have hKsqrt : (K : ℝ) * (2 * Real.sqrt (K : ℝ)) ≤ (2 : ℝ) ^ 76 * ((L : ℝ) + 2) ^ 14 := by
      calc (K : ℝ) * (2 * Real.sqrt (K : ℝ))
          ≤ ((2 : ℝ) ^ 50 * ((L : ℝ) + 2) ^ 9) * (2 * ((2 : ℝ) ^ 25 * ((L : ℝ) + 2) ^ 5)) :=
            mul_le_mul hK_le (by linarith) (by positivity) (by positivity)
        _ = (2 : ℝ) ^ 76 * ((L : ℝ) + 2) ^ 14 := by ring
    have h128_le : 128 / (2 : ℝ) ^ m ≤ 1 / Real.sqrt ((2 : ℝ) ^ m) := by
      have hsq_ge : (128 : ℝ) ≤ Real.sqrt ((2 : ℝ) ^ m) := by
        rw [Real.le_sqrt (by norm_num) (by positivity)]
        have hpow14 : 128 ^ 2 ≤ 2 ^ m := by
          have : 2 ^ 14 ≤ 2 ^ m := Nat.pow_le_pow_right (by omega) (by omega)
          have h128 : (128 : ℕ) ^ 2 = 2 ^ 14 := by norm_num
          omega
        exact_mod_cast hpow14
      have hmul : (128 : ℝ) * Real.sqrt ((2 : ℝ) ^ m) ≤ (2 : ℝ) ^ m := by
        calc (128 : ℝ) * Real.sqrt ((2 : ℝ) ^ m)
            ≤ Real.sqrt ((2 : ℝ) ^ m) * Real.sqrt ((2 : ℝ) ^ m) :=
              mul_le_mul_of_nonneg_right hsq_ge (by positivity)
          _ = (2 : ℝ) ^ m := Real.mul_self_sqrt (by positivity)
      rw [div_le_div_iff₀ (by positivity) (by positivity), one_mul]
      exact hmul
    have h4eps_small : 4 * forrEps m ^ 2 ≤ 1 := by
      rw [forrEps_eq_inv]
      have hmR : (42 : ℝ) ≤ (m : ℝ) := by exact_mod_cast hdim.1
      rw [div_pow, one_pow, mul_one_div, div_le_one (by positivity)]
      have h16m : (2 : ℝ) ≤ 16 * (m : ℝ) := by linarith
      have hsq := pow_le_pow_left₀ (by norm_num) h16m 2
      linarith
    have htight :
        4 * forrEps m ^ 2 / Real.sqrt ((2 : ℝ) ^ m) * L₂ + 128 / (2 : ℝ) ^ m ≤
          2 * (2 * Real.sqrt (K : ℝ) / Real.sqrt (N : ℝ)) * L₂ := by
      have h1 : 4 * forrEps m ^ 2 / Real.sqrt ((2 : ℝ) ^ m) * L₂ ≤
          (1 / Real.sqrt ((2 : ℝ) ^ m)) * L₂ :=
        mul_le_mul_of_nonneg_right (div_le_div_of_nonneg_right h4eps_small (by positivity))
          (by positivity)
      have h2 : 128 / (2 : ℝ) ^ m ≤ (1 / Real.sqrt ((2 : ℝ) ^ m)) * L₂ :=
        h128_le.trans (le_mul_of_one_le_right (by positivity) hL2_ge)
      have h3 : 2 * (1 / Real.sqrt ((2 : ℝ) ^ m)) * L₂ ≤
          2 * (2 * Real.sqrt (K : ℝ) / Real.sqrt (N : ℝ)) * L₂ :=
        mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hinv_m (by norm_num)) (by positivity)
      linarith
    calc (K : ℝ) * (4 * forrEps m ^ 2 / Real.sqrt ((2 : ℝ) ^ m) * L₂ + 128 / (2 : ℝ) ^ m)
        ≤ (K : ℝ) * (2 * (2 * Real.sqrt (K : ℝ) / Real.sqrt (N : ℝ)) * L₂) :=
          mul_le_mul_of_nonneg_left htight (Nat.cast_nonneg K)
      _ = (2 * ((K : ℝ) * (2 * Real.sqrt (K : ℝ)))) * L₂ / Real.sqrt (N : ℝ) := by ring
      _ ≤ (2 * ((2 : ℝ) ^ 76 * ((L : ℝ) + 2) ^ 14)) * L₂ / Real.sqrt (N : ℝ) :=
          div_le_div_of_nonneg_right
            (mul_le_mul_of_nonneg_right (by linarith) (by positivity)) (by positivity)
      _ = ((2 : ℝ) ^ 77 * ((L : ℝ) + 2) ^ 14 * L₂) / Real.sqrt (N : ℝ) := by ring

end Papers.arxiv_2411_00946
