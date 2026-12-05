module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Thai Bui, Hoa T. Vu, "Massively Parallel
   Maximum Coverage Revisited", arXiv:2411.11277, https://arxiv.org/abs/2411.11277. Original
   paper copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2411_11277.Defs
public import Papers.arxiv_2411_11277.MWU
public import Papers.arxiv_2411_11277.Rounding
public import CslibFrontier.Probability.Product
import Mathlib.Analysis.SpecialFunctions.Exp
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.Complex.ExponentialBounds
import CslibFrontier.Probability.PMF.Event
import CslibFrontier.Probability.PMF.Expect
import CslibFrontier.Probability.PMF.ToReal
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp

/-!
# Batched MPC Implementation of Randomized Rounding

This file implements the constructive batched randomized MPC protocol for Lemma 1
(`lem:rounding`, `main.tex:216-225, 534-543`) on `m` machines under `WithinStrictBandwidth`.

## Main definitions

* `encodeBatchMasks`, `decodeBatchMask`, `batchContribVec`, `sliceCoverage`, `bestBatchUpdate`,
  `bestSetsUpdate`: bitstring packing and parallel coverage evaluation for `G` candidate subsets.
* `roundCarrierLen`, `encodeRoundCarrier`, `decodeRoundCarrier`: persistent carrier
  `(S_u, bestMask, bestCov)` carried across rounding batches.
* `roundingBatchSteps`, `roundingBatchBandwidth`: generic `2 * Nat.clog 2 m + 3`-round parallel
  batch using uniform coins on `Fin D` and a state-dependent count extractor `extractCounts`.
* `roundingBatchSize`, `roundingNumBatches`, `roundingDiscretizationDenom`, `roundingHPProtocol`:
  high-probability batched MPC rounding protocol for Lemma 1 Part 2.

## Main results

* `roundingBatchSteps_spec`: exact output distribution and `WithinStrictBandwidth` bound for a
  single parallel rounding batch (reused directly in end-to-end Theorem 1 composition).
* `lem_rounding_hp`: sharp repair of Lemma 1 Part 2 under `(optCoverage S r : ℝ) ≤ C₀ * L`,
  running in `O((C₀ d / ε) · log m)` rounds with `O((n + m) log m)` strict symmetric bandwidth.
-/

public section

namespace Papers.arxiv_2411_11277

open scoped BigOperators ENNReal
open Cslib.Probability.PMF

/-! ### Bitwise-OR Converge-Cast and Batch Coverage Encoding -/

/-- Bitvector monoid under componentwise Boolean OR, used to run `convergeCastSteps` for parallel
coverage evaluation across `G` candidate solutions simultaneously. -/
private structure BitOrVec (L : ℕ) where
  val : Fin L → Bool

private local instance instZeroBitOrVec (L : ℕ) : Zero (BitOrVec L) where
  zero := ⟨fun _ ↦ false⟩

private local instance instAddBitOrVec (L : ℕ) : Add (BitOrVec L) where
  add a b := ⟨fun i ↦ a.val i || b.val i⟩

private local instance instAddCommMonoidBitOrVec (L : ℕ) : AddCommMonoid (BitOrVec L) where
  nsmul := nsmulRec
  zero_add a := by cases a; rfl
  add_zero a := by
    cases a with | mk f =>
    change BitOrVec.mk _ = BitOrVec.mk _
    congr 1; funext i; exact Bool.or_false (f i)
  add_assoc a b c := by
    cases a with | mk fa =>
    cases b with | mk fb =>
    cases c with | mk fc =>
    change BitOrVec.mk _ = BitOrVec.mk _
    congr 1; funext i; exact Bool.or_assoc (fa i) (fb i) (fc i)
  add_comm a b := by
    cases a with | mk fa =>
    cases b with | mk fb =>
    change BitOrVec.mk _ = BitOrVec.mk _
    congr 1; funext i; exact Bool.or_comm (fa i) (fb i)

private theorem zipWith_or_ofFn {L : ℕ} (a b : BitOrVec L) :
    List.zipWith (· || ·) (List.ofFn a.val) (List.ofFn b.val) = List.ofFn (a + b).val := by
  apply List.ext_getElem
  · simp
  · intro i hi _
    simp [HAdd.hAdd, Add.add]

private theorem sum_bitOrVec_eq_true {M L : ℕ} (s : Finset (Fin M)) (f : Fin M → BitOrVec L)
    (i : Fin L) :
    (∑ u ∈ s, f u).val i = true ↔ ∃ u ∈ s, (f u).val i = true := by
  classical
  induction s using Finset.induction with
  | empty =>
    simp [OfNat.ofNat, Zero.zero]
  | insert a s ha ih =>
    rw [Finset.sum_insert ha]
    change ((f a).val i || (∑ u ∈ s, f u).val i) = true ↔ _
    rw [Bool.or_eq_true, ih]
    simp

/-- Pack `G` candidate subsets `I_0, ..., I_{G-1} ⊆ Fin m` into `G * m` bits. -/
@[expose] def encodeBatchMasks {m : ℕ} (G : ℕ) (Is : Fin G → Finset (Fin m)) : List Bool :=
  (List.finRange G).flatMap (fun g ↦ encodeFinset (Is g))

/-- Exact length of `encodeBatchMasks`. -/
@[simp] theorem length_encodeBatchMasks {m : ℕ} (G : ℕ) (Is : Fin G → Finset (Fin m)) :
    (encodeBatchMasks G Is).length = G * m := by
  unfold encodeBatchMasks
  rw [List.length_flatMap]
  have hmap :
      ((List.finRange G).map (fun g ↦ (encodeFinset (Is g)).length)) = List.replicate G m := by
    apply List.ext_getElem
    · simp
    · intro i hi _; simp
  rw [hmap, List.sum_replicate, smul_eq_mul]

/-- Extract the `g`-th candidate mask (`m` bits) from `encodeBatchMasks`. -/
@[expose] def decodeBatchMask (m : ℕ) (bits : List Bool) (g : ℕ) : Finset (Fin m) :=
  decodeFinset m ((bits.drop (g * m)).take m)

/-- Exact slice extraction for `encodeBatchMasks`. -/
private theorem slice_encodeBatchMasks {m G : ℕ} (Is : Fin G → Finset (Fin m)) (g : Fin G) :
    ((encodeBatchMasks G Is).drop (g.val * m)).take m = encodeFinset (Is g) := by
  unfold encodeBatchMasks
  have hsplit : List.finRange G =
      (List.finRange G).take g.val ++ [g] ++ (List.finRange G).drop (g.val + 1) := by
    have h1 := (List.take_append_drop g.val (List.finRange G)).symm
    have hlt : g.val < (List.finRange G).length := by simp
    have h2 : (List.finRange G).drop g.val = g :: (List.finRange G).drop (g.val + 1) := by
      rw [List.drop_eq_getElem_cons hlt]; simp
    rw [h2] at h1
    simpa [List.append_assoc] using h1
  have hpre_len :
      (((List.finRange G).take g.val).flatMap (fun g' ↦ encodeFinset (Is g'))).length =
        g.val * m := by
    rw [List.length_flatMap]
    have hmap :
        (((List.finRange G).take g.val).map (fun g' ↦ (encodeFinset (Is g')).length)) =
          List.replicate g.val m := by
      apply List.ext_getElem
      · simp
      · intro i hi _; simp
    rw [hmap, List.sum_replicate, smul_eq_mul]
  rw [hsplit, List.flatMap_append, List.flatMap_append, List.flatMap_singleton,
    List.append_assoc, List.drop_left' hpre_len, List.take_left' (length_encodeFinset (Is g))]

/-- Exact round-trip decoding of the `g`-th slice of `encodeBatchMasks`. -/
theorem decodeBatchMask_encodeBatchMasks {m G : ℕ} (Is : Fin G → Finset (Fin m)) (g : Fin G) :
    decodeBatchMask m (encodeBatchMasks G Is) g.val = Is g := by
  unfold decodeBatchMask
  rw [slice_encodeBatchMasks Is g, decodeFinset_encodeFinset]

/-- Bitvector of length `G * n` contributed by machine `u` holding `setU`:
entry `g * n + i` is `true` iff `u ∈ Is g ∧ i ∈ setU`. -/
@[expose] def batchContribVec {n m : ℕ} (G : ℕ) (u : Fin m) (setU : Finset (Fin n))
    (masksBits : List Bool) : List Bool :=
  List.ofFn fun idx : Fin (G * n) ↦
    if hn : 0 < n then
      decide (u ∈ decodeBatchMask m masksBits (idx.val / n) ∧
        ⟨idx.val % n, Nat.mod_lt _ hn⟩ ∈ setU)
    else false

/-- Exact length of `batchContribVec`. -/
@[simp] theorem length_batchContribVec {n m : ℕ} (G : ℕ) (u : Fin m) (setU : Finset (Fin n))
    (masksBits : List Bool) :
    (batchContribVec G u setU masksBits).length = G * n := by
  simp [batchContribVec]

/-- Count the `true` bits in slice `g` (length `n`) of a `(G * n)`-bit union vector. -/
@[expose] def sliceCoverage (n : ℕ) (unionBits : List Bool) (g : ℕ) : ℕ :=
  ((unionBits.drop (g * n)).take n).count true

/-- Exact match between `sliceCoverage` on the bitwise-OR aggregate of `batchContribVec`
and `coverage S (Is g)`. -/
private theorem sliceCoverage_union_eq {n m G : ℕ} (S : Fin m → Finset (Fin n))
    (Is : Fin G → Finset (Fin m)) (g : Fin G) :
    let vecs : Fin m → BitOrVec (G * n) := fun u ↦
      ⟨fun idx ↦
        if hn : 0 < n then
          decide (u ∈ Is ⟨idx.val / n, Nat.div_lt_of_lt_mul (by linarith [idx.isLt])⟩ ∧
            ⟨idx.val % n, Nat.mod_lt _ hn⟩ ∈ S u)
        else false⟩
    sliceCoverage n (List.ofFn (∑ u : Fin m, vecs u).val) g.val = coverage S (Is g) := by
  intro vecs
  by_cases hn : n = 0
  · subst hn
    have h0 : coverage S (Is g) = 0 := by
      rw [coverage_eq_card_covered]
      exact Finset.card_eq_zero.mpr (Finset.eq_empty_of_isEmpty _)
    simp [sliceCoverage, h0]
  · have hn_pos : 0 < n := Nat.pos_of_ne_zero hn
    unfold sliceCoverage; rw [coverage_eq_card_covered]
    have hslice :
        ((List.ofFn (∑ u : Fin m, vecs u).val).drop (g.val * n)).take n =
          List.ofFn (fun i : Fin n ↦ decide (i ∈ covered S (Is g))) := by
      apply List.ext_getElem
      · simp only [List.length_take, List.length_drop, List.length_ofFn]
        have hle : g.val * n + n ≤ G * n := by
          have : g.val + 1 ≤ G := g.isLt
          nlinarith
        omega
      · intro i hi hi'
        have hi_lt : i < n := by simp only [List.length_ofFn] at hi'; exact hi'
        have hidx_lt : g.val * n + i < G * n := by
          have : g.val + 1 ≤ G := g.isLt
          nlinarith
        simp only [List.getElem_take, List.getElem_drop, List.getElem_ofFn]
        apply Bool.eq_iff_iff.mpr
        rw [sum_bitOrVec_eq_true Finset.univ vecs ⟨g.val * n + i, hidx_lt⟩]
        simp only [vecs, hn_pos, ↓reduceDIte, Finset.mem_univ, true_and, decide_eq_true_eq,
          mem_covered_iff]
        have hdiv : (g.val * n + i) / n = g.val := by
          rw [mul_comm g.val n, Nat.mul_add_div hn_pos, Nat.div_eq_of_lt hi_lt, add_zero]
        have hmod : (g.val * n + i) % n = i := by
          rw [mul_comm g.val n, Nat.mul_add_mod, Nat.mod_eq_of_lt hi_lt]
        have hfin : (⟨(g.val * n + i) % n, Nat.mod_lt _ hn_pos⟩ : Fin n) = ⟨i, hi_lt⟩ :=
          Fin.ext hmod
        simp only [hdiv, hfin]
    rw [hslice]
    have hcount_map : ∀ (l : List (Fin n)) (p : Fin n → Bool),
        (l.map p).count true = (l.filter p).length := by
      intro l p
      induction l with
      | nil => simp
      | cons a rest ih =>
        cases hp : p a <;> simp [hp, ih]
    have hcount : ∀ (s : Finset (Fin n)),
        (List.ofFn (fun i : Fin n ↦ decide (i ∈ s))).count true = s.card := by
      intro s
      have h2 :
          (List.ofFn (fun i : Fin n ↦ decide (i ∈ s))).count true =
            (Finset.univ.filter (fun i : Fin n ↦ i ∈ s)).card := by
        rw [List.ofFn_eq_map, hcount_map]
        have hnodup :
            ((List.finRange n).filter (fun i : Fin n ↦ decide (i ∈ s))).Nodup :=
          (List.nodup_finRange n).filter _
        rw [← List.toFinset_card_of_nodup hnodup]
        congr 1
        ext i
        simp
      rw [h2]
      congr 1
      ext i
      simp
    exact hcount (covered S (Is g))

/-- Update `(bestMask, bestCov)` by scanning `g = 0, ..., G - 1` from `masksBits` and
`unionBits`. -/
@[expose] def bestBatchUpdate (n m G : ℕ) (curMask : List Bool) (curCov : ℕ)
    (masksBits unionBits : List Bool) : List Bool × ℕ :=
  (List.finRange G).foldl
    (fun acc g ↦
      let c := sliceCoverage n unionBits g.val
      if acc.2 < c then ((masksBits.drop (g.val * m)).take m, c) else acc)
    (curMask, curCov)

/-- Functional specification of `bestBatchUpdate`: matches folding over
`Is : Fin G → Finset (Fin m)` by exact `coverage S (Is g)`. -/
@[expose] def bestSetsUpdate {n m G : ℕ} (S : Fin m → Finset (Fin n))
    (curI : Finset (Fin m)) (Is : Fin G → Finset (Fin m)) : Finset (Fin m) :=
  (List.finRange G).foldl
    (fun acc g ↦ if coverage S acc < coverage S (Is g) then Is g else acc)
    curI

/-- `bestSetsUpdate` preserves `card ≤ r` and dominates every candidate in the batch. -/
theorem bestSetsUpdate_spec {n m r G : ℕ} (S : Fin m → Finset (Fin n))
    {curI : Finset (Fin m)} (hcur : curI.card ≤ r)
    {Is : Fin G → Finset (Fin m)} (hIs : ∀ g, (Is g).card ≤ r) :
    (bestSetsUpdate S curI Is).card ≤ r ∧
    coverage S curI ≤ coverage S (bestSetsUpdate S curI Is) ∧
    ∀ g : Fin G, coverage S (Is g) ≤ coverage S (bestSetsUpdate S curI Is) := by
  have hfold : ∀ (l : List (Fin G)) (acc : Finset (Fin m)), acc.card ≤ r →
      let res := l.foldl (fun a g ↦ if coverage S a < coverage S (Is g) then Is g else a) acc
      res.card ≤ r ∧ coverage S acc ≤ coverage S res ∧
        ∀ g ∈ l, coverage S (Is g) ≤ coverage S res := by
    intro l
    induction l with
    | nil => intro acc hacc; exact ⟨hacc, le_rfl, fun _ h ↦ by simp at h⟩
    | cons g rest ih =>
      intro acc hacc
      simp only [List.foldl_cons]
      let acc' := if coverage S acc < coverage S (Is g) then Is g else acc
      have hacc'_card : acc'.card ≤ r := by
        dsimp only [acc']; split_ifs
        · exact hIs g
        · exact hacc
      have hacc'_ge_acc : coverage S acc ≤ coverage S acc' := by
        dsimp only [acc']; split_ifs with h
        · exact h.le
        · exact le_rfl
      have hacc'_ge_g : coverage S (Is g) ≤ coverage S acc' := by
        dsimp only [acc']; split_ifs with h
        · exact le_rfl
        · omega
      obtain ⟨h1, h2, h3⟩ := ih acc' hacc'_card
      refine ⟨h1, hacc'_ge_acc.trans h2, fun g' hg' ↦ ?_⟩
      rcases List.mem_cons.mp hg' with rfl | hmem
      · exact hacc'_ge_g.trans h2
      · exact h3 g' hmem
  obtain ⟨h1, h2, h3⟩ := hfold (List.finRange G) curI hcur
  exact ⟨h1, h2, fun g ↦ h3 g (List.mem_finRange g)⟩

/-- Bit length of the persistent rounding carrier `(S_u, bestMask, bestCov)` stored on each
machine across batches. -/
@[expose] def roundCarrierLen (n m : ℕ) : ℕ :=
  n + m + (Nat.clog 2 (n + 1) + 1)

/-- Encode `(S_u, bestI, bestCov)` into `roundCarrierLen n m` bits. -/
@[expose] def encodeRoundCarrier {n m : ℕ} (setU : Finset (Fin n)) (bestI : Finset (Fin m))
    (bestCov : ℕ) : List Bool :=
  encodeFinset setU ++ encodeFinset bestI ++ encodeNat (Nat.clog 2 (n + 1) + 1) bestCov

/-- Exact length of `encodeRoundCarrier`. -/
@[simp] theorem length_encodeRoundCarrier {n m : ℕ} (setU : Finset (Fin n))
    (bestI : Finset (Fin m)) (bestCov : ℕ) :
    (encodeRoundCarrier setU bestI bestCov).length = roundCarrierLen n m := by
  simp only [encodeRoundCarrier, roundCarrierLen, List.length_append, length_encodeFinset,
    length_encodeNat]

/-- Decode `(setU, bestMask, bestCov)` from `encodeRoundCarrier`. -/
@[expose] def decodeRoundCarrier (n m : ℕ) (bits : List Bool) :
    Finset (Fin n) × List Bool × ℕ :=
  (decodeFinset n (bits.take n),
    (bits.drop n).take m,
    decodeNat (bits.drop (n + m)))

/-- Exact round-trip decoding of `encodeRoundCarrier`. -/
theorem decodeRoundCarrier_encodeRoundCarrier {n m : ℕ} {setU : Finset (Fin n)}
    {bestI : Finset (Fin m)} {bestCov : ℕ} (hcov : bestCov ≤ n) :
    decodeRoundCarrier n m (encodeRoundCarrier setU bestI bestCov) =
      (setU, encodeFinset bestI, bestCov) := by
  unfold decodeRoundCarrier encodeRoundCarrier
  have h1 := length_encodeFinset setU
  have h2 := length_encodeFinset bestI
  have hlt : bestCov < 2 ^ (Nat.clog 2 (n + 1) + 1) := by
    have ha : n + 1 ≤ 2 ^ Nat.clog 2 (n + 1) := Nat.le_pow_clog (by decide) (n + 1)
    have hb : 2 ^ Nat.clog 2 (n + 1) ≤ 2 ^ (Nat.clog 2 (n + 1) + 1) :=
      Nat.pow_le_pow_right (by decide) (Nat.le_succ _)
    omega
  simp only [List.append_assoc]
  rw [List.take_left' h1, List.drop_left' h1, List.take_left' h2]
  have hdrop : (encodeFinset setU ++ (encodeFinset bestI ++
      encodeNat (Nat.clog 2 (n + 1) + 1) bestCov)).drop (n + m) =
      encodeNat (Nat.clog 2 (n + 1) + 1) bestCov := by
    rw [← List.append_assoc, List.drop_left' (by simp [h1, h2])]
  rw [hdrop, decodeFinset_encodeFinset, decodeNat_encodeNat hlt]

/-! ### Constructive Batched Rounding Protocol (`main.tex:224-225, 534-543`) -/

/-- One parallel rounding batch of `G` trials using uniform coins on `Fin D` and a state-dependent
count extractor `extractCounts : List Bool → Fin m → ℕ` evaluated on machine `0`'s persistent
`carLen`-bit carrier. Executes in `2 * Nat.clog 2 m + 3` rounds:
1. Local randomized sampling on machine `0` (`1` round, `0` traffic).
2. Binary-tree broadcast of `G` masks (`Nat.clog 2 m` rounds, `G * m` bits).
3. Local contribution vector computation (`1` round, `0` traffic).
4. Binary-tree bitwise-OR converge-cast of `G` coverage vectors (`Nat.clog 2 m` rounds, `G * n`
   bits).
5. Local best-solution update on machine `0` (`1` round, `0` traffic). -/
@[expose] noncomputable def roundingBatchSteps (n m r G D carLen : ℕ) (hD : 0 < D)
    (extractSet : List Bool → Finset (Fin n))
    (extractCounts : List Bool → Fin m → ℕ)
    (extractBest : List Bool → List Bool × ℕ)
    (updateBest : List Bool → List Bool → ℕ → List Bool) : List (MPCRound m) :=
  have : Nonempty (Fin D) := ⟨⟨0, hD⟩⟩
  let batchDist : PMF (Fin G → Fin r → Fin D) :=
    pi (fun _ : Fin G ↦ pi (fun _ : Fin r ↦ uniformOfFintype (Fin D)))
  let rSample : MPCRound m :=
    { Coin := fun _ ↦ Fin G → Fin r → Fin D
      coinDist := fun _ ↦ batchDist
      send := fun _ _ _ _ ↦ []
      update := fun v mem c _ ↦
        if v.val = 0 then
          let counts := extractCounts mem
          let Is : Fin G → Finset (Fin m) := fun g ↦
            selectedSets (fun t ↦ discreteDraw D counts (c g t))
          mem ++ encodeBatchMasks G Is
        else mem }
  let rBcast := carryStateSteps carLen (broadcastTreeSteps m)
  let rContrib := localComputeRound m fun u mem ↦
    let car := mem.take carLen
    let masks := mem.drop carLen
    mem ++ batchContribVec G u (extractSet car) masks
  let rAgg := carryStateSteps (carLen + G * m) (convergeCastSteps m (List.zipWith (· || ·)))
  let rMerge := localComputeRound m fun v mem ↦
    let car := mem.take carLen
    if v.val = 0 then
      let masks := (mem.drop carLen).take (G * m)
      let unions := mem.drop (carLen + G * m)
      let cur := extractBest car
      let nxt := bestBatchUpdate n m G cur.1 cur.2 masks unions
      updateBest car nxt.1 nxt.2
    else car
  [rSample] ++ rBcast ++ [rContrib] ++ rAgg ++ [rMerge]

/-- Exact round count of one rounding batch: `2 * Nat.clog 2 m + 3`. -/
@[simp] theorem length_roundingBatchSteps (n m r G D carLen : ℕ) (hD : 0 < D)
    (extractSet : List Bool → Finset (Fin n))
    (extractCounts : List Bool → Fin m → ℕ)
    (extractBest : List Bool → List Bool × ℕ)
    (updateBest : List Bool → List Bool → ℕ → List Bool) :
    (roundingBatchSteps n m r G D carLen hD extractSet extractCounts extractBest
      updateBest).length = 2 * Nat.clog 2 m + 3 := by
  simp only [roundingBatchSteps, List.length_append, List.length_singleton,
    length_carryStateSteps, length_broadcastTreeSteps, length_convergeCastSteps]
  omega

/-- Strict symmetric bandwidth bound for one rounding batch. -/
@[expose] def roundingBatchBandwidth (carLen n m G : ℕ) : ℕ :=
  carLen + G * m + G * n

/-- Exact distribution and strict bandwidth specification for one `roundingBatchSteps` batch. -/
theorem roundingBatchSteps_spec {n m r G D carLen : ℕ} (hm : 0 < m) (hD : 0 < D)
    (S : Fin m → Finset (Fin n))
    (extractSet : List Bool → Finset (Fin n))
    (extractCounts : List Bool → Fin m → ℕ)
    (extractBest : List Bool → List Bool × ℕ)
    (updateBest : List Bool → List Bool → ℕ → List Bool)
    (mem₀ : Fin m → List Bool) (curI : Finset (Fin m))
    (hlen₀ : ∀ u, (mem₀ u).length = carLen)
    (hset : ∀ u, extractSet (mem₀ u) = S u)
    (hbest₀ : extractBest (mem₀ ⟨0, hm⟩) = (encodeFinset curI, coverage S curI))
    (hupd_len : ∀ mask cov, mask.length = m → cov ≤ n →
      (updateBest (mem₀ ⟨0, hm⟩) mask cov).length = carLen) :
    have : Nonempty (Fin D) := ⟨⟨0, hD⟩⟩
    let counts := extractCounts (mem₀ ⟨0, hm⟩)
    let batchDist : PMF (Fin G → Fin r → Fin D) :=
      pi (fun _ : Fin G ↦ pi (fun _ : Fin r ↦ uniformOfFintype (Fin D)))
    let nextMem : (Fin G → Fin r → Fin D) → Fin m → List Bool := fun draw v ↦
      if v.val = 0 then
        let Is : Fin G → Finset (Fin m) := fun g ↦
          selectedSets (fun t ↦ discreteDraw D counts (draw g t))
        let bestI := bestSetsUpdate S curI Is
        updateBest (mem₀ ⟨0, hm⟩) (encodeFinset bestI) (coverage S bestI)
      else mem₀ v
    runSteps (roundingBatchSteps n m r G D carLen hD extractSet extractCounts extractBest
      updateBest) mem₀ = batchDist.map nextMem ∧
    WithinStrictBandwidth (roundingBatchBandwidth carLen n m G)
      (roundingBatchSteps n m r G D carLen hD extractSet extractCounts extractBest updateBest)
      mem₀ := by
  intro _ counts batchDist nextMem
  have : Nonempty (Fin D) := ⟨⟨0, hD⟩⟩
  let B := roundingBatchBandwidth carLen n m G
  let rSample : MPCRound m :=
    { Coin := fun _ ↦ Fin G → Fin r → Fin D
      coinDist := fun _ ↦ batchDist
      send := fun _ _ _ _ ↦ []
      update := fun v mem c _ ↦
        if v.val = 0 then
          let cs := extractCounts mem
          let Is : Fin G → Finset (Fin m) := fun g ↦
            selectedSets (fun t ↦ discreteDraw D cs (c g t))
          mem ++ encodeBatchMasks G Is
        else mem }
  let rBcast := carryStateSteps carLen (broadcastTreeSteps m)
  let rContrib := localComputeRound m fun u mem ↦
    let car := mem.take carLen
    let masks := mem.drop carLen
    mem ++ batchContribVec G u (extractSet car) masks
  let rAgg := carryStateSteps (carLen + G * m) (convergeCastSteps m (List.zipWith (· || ·)))
  let rMerge := localComputeRound m fun v mem ↦
    let car := mem.take carLen
    if v.val = 0 then
      let masks := (mem.drop carLen).take (G * m)
      let unions := mem.drop (carLen + G * m)
      let cur := extractBest car
      let nxt := bestBatchUpdate n m G cur.1 cur.2 masks unions
      updateBest car nxt.1 nxt.2
    else car
  let IsOf : (Fin G → Fin r → Fin D) → Fin G → Finset (Fin m) := fun draw g ↦
    selectedSets (fun t ↦ discreteDraw D counts (draw g t))
  let mem1 : (Fin G → Fin r → Fin D) → Fin m → List Bool := fun draw v ↦
    if v.val = 0 then mem₀ v ++ encodeBatchMasks G (IsOf draw) else mem₀ v
  have hstep1 : rSample.step mem₀ = batchDist.map mem1 := by
    rw [MPCRound.step_eq_map]
    change (pi (fun _ : Fin m ↦ batchDist)).map (fun c v ↦
      if v.val = 0 then
        mem₀ v ++ encodeBatchMasks G (fun g ↦
          selectedSets (fun t ↦ discreteDraw D (extractCounts (mem₀ v)) (c v g t)))
      else mem₀ v) = batchDist.map mem1
    have heq : (fun c : Fin m → Fin G → Fin r → Fin D ↦ fun v : Fin m ↦
        if v.val = 0 then
          mem₀ v ++ encodeBatchMasks G (fun g ↦
            selectedSets (fun t ↦ discreteDraw D (extractCounts (mem₀ v)) (c v g t)))
        else mem₀ v) = mem1 ∘ (fun c ↦ c ⟨0, hm⟩) := by
      funext c v
      dsimp only [Function.comp_apply, mem1, IsOf, counts]
      by_cases hv : v.val = 0
      · have hv0 : v = ⟨0, hm⟩ := Fin.ext hv
        subst hv0
        simp
      · simp [hv]
    rw [heq, ← PMF.map_comp]
    have heval : (pi (fun _ : Fin m ↦ batchDist)).map (fun c ↦ c ⟨0, hm⟩) = batchDist :=
      pi_map_eval (fun _ : Fin m ↦ batchDist) ⟨0, hm⟩
    exact congrArg (PMF.map mem1) heval
  have hbw1 : WithinStrictBandwidth B [rSample] mem₀ := by
    refine ⟨fun u ↦ by rw [hlen₀ u]; unfold B roundingBatchBandwidth; omega,
      fun c _ ↦ ⟨fun _ ↦ by simp [rSample], fun _ ↦ by simp [rSample], fun v ↦ ?_⟩⟩
    rw [MPCRound.nextMem_apply]; simp only [rSample]
    split_ifs
    · simp only [List.length_append, hlen₀ v, length_encodeBatchMasks, B, roundingBatchBandwidth]
      omega
    · rw [hlen₀ v]; unfold B roundingBatchBandwidth; omega
  have htail : ∀ draw : Fin G → Fin r → Fin D,
      runSteps (rBcast ++ [rContrib] ++ rAgg ++ [rMerge]) (mem1 draw) = PMF.pure (nextMem draw) ∧
      WithinStrictBandwidth B (rBcast ++ [rContrib] ++ rAgg ++ [rMerge]) (mem1 draw) := by
    intro draw
    let masks := encodeBatchMasks G (IsOf draw)
    have hmasks_len : masks.length = G * m := length_encodeBatchMasks G (IsOf draw)
    let scr1 : Fin m → List Bool := fun v ↦ if v.val = 0 then masks else []
    have hmem1_eq : mem1 draw = fun v ↦ mem₀ v ++ scr1 v := by
      funext v; dsimp only [mem1, scr1]; split_ifs <;> simp [masks]
    obtain ⟨hbcast_run, hbcast_bw⟩ := broadcastTreeSteps_spec hm masks scr1
      (by simp [scr1]) (fun u ↦ by
        dsimp only [scr1]
        split_ifs
        · rw [hmasks_len]
        · exact Nat.zero_le _)
    let mem2 : Fin m → List Bool := fun v ↦ mem₀ v ++ masks
    have hrun2 : runSteps rBcast (mem1 draw) = PMF.pure mem2 := by
      rw [hmem1_eq, runSteps_carryStateSteps _ mem₀ scr1 hlen₀, hbcast_run]
      simp [PMF.map, PMF.pure_bind, Function.comp_apply, mem2]
    have hbw2 : WithinStrictBandwidth B rBcast (mem1 draw) := by
      rw [hmem1_eq]
      have hbw_raw : WithinStrictBandwidth (carLen + G * m) rBcast (fun v ↦ mem₀ v ++ scr1 v) :=
        withinStrictBandwidth_carryStateSteps _ mem₀ scr1 hlen₀ hbcast_bw
      exact withinStrictBandwidth_mono (by unfold B roundingBatchBandwidth; omega) hbw_raw
    let vecs : Fin m → BitOrVec (G * n) := fun u ↦
      ⟨fun idx ↦
        if hn : 0 < n then
          decide (u ∈ IsOf draw ⟨idx.val / n, Nat.div_lt_of_lt_mul (by linarith [idx.isLt])⟩ ∧
            ⟨idx.val % n, Nat.mod_lt _ hn⟩ ∈ S u)
        else false⟩
    have hcontrib_eq : ∀ u : Fin m,
        batchContribVec G u (S u) masks = List.ofFn (vecs u).val := by
      intro u
      unfold batchContribVec
      congr 1; funext idx
      by_cases hn : 0 < n
      · simp only [hn, ↓reduceDIte, vecs]
        have hlt : idx.val / n < G := Nat.div_lt_of_lt_mul (by linarith [idx.isLt])
        have hdec := decodeBatchMask_encodeBatchMasks (IsOf draw) ⟨idx.val / n, hlt⟩
        simp only [masks]
        rw [hdec]
      · simp [hn, vecs]
    let mem3 : Fin m → List Bool := fun u ↦ (mem₀ u ++ masks) ++ List.ofFn (vecs u).val
    have hrun3 : runSteps [rContrib] mem2 = PMF.pure mem3 := by
      rw [runSteps_cons, step_localComputeRound, PMF.pure_bind, runSteps_nil]
      congr 1; funext u
      simp only [mem2, List.take_left' (hlen₀ u), List.drop_left' (hlen₀ u), hset u,
        hcontrib_eq u, mem3]
    have hbw3 : WithinStrictBandwidth B [rContrib] mem2 := by
      refine withinStrictBandwidth_localComputeRound _ mem2 ?_ ?_
      · intro u
        simp only [mem2, List.length_append, hlen₀ u, hmasks_len, B, roundingBatchBandwidth]
        omega
      · intro u
        simp only [mem2, List.take_left' (hlen₀ u), List.drop_left' (hlen₀ u), List.length_append,
          hlen₀ u, hmasks_len, length_batchContribVec, B, roundingBatchBandwidth]
        omega
    obtain ⟨aggOut, hagg_run, hagg_root, hagg_bw⟩ :=
      convergeCastSteps_spec (B := G * n) hm (fun v : BitOrVec (G * n) ↦ List.ofFn v.val)
        (List.zipWith (· || ·)) vecs zipWith_or_ofFn (fun _ ↦ by simp)
    let mem4 : Fin m → List Bool := fun u ↦ (mem₀ u ++ masks) ++ aggOut u
    have hcar2_len : ∀ u, (mem₀ u ++ masks).length = carLen + G * m := fun u ↦ by
      rw [List.length_append, hlen₀ u, hmasks_len]
    have hrun4 : runSteps rAgg mem3 = PMF.pure mem4 := by
      change runSteps (carryStateSteps (carLen + G * m) _)
        (fun u ↦ (mem₀ u ++ masks) ++ List.ofFn (vecs u).val) = _
      rw [runSteps_carryStateSteps _ (fun u ↦ mem₀ u ++ masks)
        (fun u ↦ List.ofFn (vecs u).val) hcar2_len, hagg_run]
      simp [PMF.map, PMF.pure_bind, Function.comp_apply, mem4]
    have hbw4 : WithinStrictBandwidth B rAgg mem3 := by
      change WithinStrictBandwidth B (carryStateSteps (carLen + G * m) _)
        (fun u ↦ (mem₀ u ++ masks) ++ List.ofFn (vecs u).val)
      exact withinStrictBandwidth_carryStateSteps _ (fun u ↦ mem₀ u ++ masks)
        (fun u ↦ List.ofFn (vecs u).val) hcar2_len hagg_bw
    have hbest_eq :
        bestBatchUpdate n m G (encodeFinset curI) (coverage S curI) masks (aggOut ⟨0, hm⟩) =
          (encodeFinset (bestSetsUpdate S curI (IsOf draw)),
            coverage S (bestSetsUpdate S curI (IsOf draw))) := by
      rw [hagg_root]
      unfold bestBatchUpdate bestSetsUpdate
      have hfold : ∀ (l : List (Fin G)) (accI : Finset (Fin m)),
          l.foldl
            (fun acc g ↦
              let c := sliceCoverage n (List.ofFn (∑ u : Fin m, vecs u).val) g.val
              if acc.2 < c then ((masks.drop (g.val * m)).take m, c) else acc)
            (encodeFinset accI, coverage S accI) =
          (encodeFinset (l.foldl (fun a g ↦
              if coverage S a < coverage S (IsOf draw g) then IsOf draw g else a) accI),
            coverage S (l.foldl (fun a g ↦
              if coverage S a < coverage S (IsOf draw g) then IsOf draw g else a) accI)) := by
        intro l
        induction l with
        | nil => intro _; rfl
        | cons g rest ih =>
          intro accI
          simp only [List.foldl_cons]
          have hcov_g : sliceCoverage n (List.ofFn (∑ u : Fin m, vecs u).val) g.val =
              coverage S (IsOf draw g) := sliceCoverage_union_eq S (IsOf draw) g
          have hslice_g : (masks.drop (g.val * m)).take m = encodeFinset (IsOf draw g) :=
            slice_encodeBatchMasks (IsOf draw) g
          rw [hcov_g, hslice_g]
          split_ifs
          · exact ih (IsOf draw g)
          · exact ih accI
      exact hfold (List.finRange G) curI
    have hrun5 : runSteps [rMerge] mem4 = PMF.pure (nextMem draw) := by
      rw [runSteps_cons, step_localComputeRound, PMF.pure_bind, runSteps_nil]
      congr 1; funext v
      have htake_car : (mem4 v).take carLen = mem₀ v := by
        simp only [mem4, List.append_assoc, List.take_left' (hlen₀ v)]
      by_cases hv : v.val = 0
      · have hv0 : v = ⟨0, hm⟩ := Fin.ext hv
        subst hv0
        have hdrop_car : (mem4 ⟨0, hm⟩).drop carLen = masks ++ aggOut ⟨0, hm⟩ := by
          simp only [mem4, List.append_assoc, List.drop_left' (hlen₀ ⟨0, hm⟩)]
        have hdrop_all : (mem4 ⟨0, hm⟩).drop (carLen + G * m) = aggOut ⟨0, hm⟩ := by
          simp only [mem4, List.drop_left' (hcar2_len ⟨0, hm⟩)]
        simp only [htake_car, hdrop_car, hdrop_all, List.take_left' hmasks_len, hbest₀,
          hbest_eq, ↓reduceIte, nextMem, IsOf]
      · simp only [htake_car, hv, ↓reduceIte, nextMem]
    have hbw5 : WithinStrictBandwidth B [rMerge] mem4 := by
      refine withinStrictBandwidth_localComputeRound _ mem4 ?_ ?_
      · intro u
        have hagg_len : (aggOut u).length ≤ G * n := by
          have hmem_supp : aggOut ∈ (runSteps (convergeCastSteps m (List.zipWith (· || ·)))
              (fun u ↦ List.ofFn (vecs u).val)).support := by
            rw [hagg_run, PMF.support_pure]; exact Set.mem_singleton _
          exact final_length_le_of_withinStrictBandwidth hagg_bw hmem_supp u
        simp only [mem4, List.length_append, hlen₀ u, hmasks_len, B, roundingBatchBandwidth]
        omega
      · intro v
        have htake_car : (mem4 v).take carLen = mem₀ v := by
          simp only [mem4, List.append_assoc, List.take_left' (hlen₀ v)]
        by_cases hv : v.val = 0
        · have hv0 : v = ⟨0, hm⟩ := Fin.ext hv
          subst hv0
          have hdrop_car : (mem4 ⟨0, hm⟩).drop carLen = masks ++ aggOut ⟨0, hm⟩ := by
            simp only [mem4, List.append_assoc, List.drop_left' (hlen₀ ⟨0, hm⟩)]
          have hdrop_all : (mem4 ⟨0, hm⟩).drop (carLen + G * m) = aggOut ⟨0, hm⟩ := by
            simp only [mem4, List.drop_left' (hcar2_len ⟨0, hm⟩)]
          simp only [htake_car, hdrop_car, hdrop_all, List.take_left' hmasks_len, hbest₀,
            hbest_eq, ↓reduceIte]
          rw [hupd_len _ _ (length_encodeFinset _) (coverage_le_n S _)]
          unfold B roundingBatchBandwidth; omega
        · simp only [htake_car, hv, ↓reduceIte, hlen₀ v, B, roundingBatchBandwidth]; omega
    have hsupp : ∀ {x y : Fin m → List Bool}, y ∈ (PMF.pure x).support → y = x := by
      intro x y hy; rwa [PMF.support_pure, Set.mem_singleton_iff] at hy
    refine ⟨?_, ?_⟩
    · rw [runSteps_append, runSteps_append, runSteps_append, hrun2, PMF.pure_bind,
        hrun3, PMF.pure_bind, hrun4, PMF.pure_bind, hrun5]
    · refine withinStrictBandwidth_append (withinStrictBandwidth_append
        (withinStrictBandwidth_append hbw2 ?_) ?_) ?_
      · intro m2 hm2
        have hm2' := hsupp (hrun2 ▸ hm2); subst hm2'; exact hbw3
      · intro m3 hm3
        rw [runSteps_append, hrun2, PMF.pure_bind, hrun3] at hm3
        have hm3' := hsupp hm3; subst hm3'; exact hbw4
      · intro m4 hm4
        rw [runSteps_append, runSteps_append, hrun2, PMF.pure_bind, hrun3, PMF.pure_bind, hrun4]
          at hm4
        have hm4' := hsupp hm4; subst hm4'; exact hbw5
  have hsteps_eq :
      roundingBatchSteps n m r G D carLen hD extractSet extractCounts extractBest updateBest =
        [rSample] ++ (rBcast ++ [rContrib] ++ rAgg ++ [rMerge]) := by
    change ([rSample] ++ rBcast ++ [rContrib] ++ rAgg ++ [rMerge]) = _
    simp only [List.append_assoc]
  have hrun1 : runSteps [rSample] mem₀ = batchDist.map mem1 := by
    rw [runSteps_cons, hstep1, show runSteps [] = PMF.pure from funext runSteps_nil, PMF.bind_pure]
  rw [hsteps_eq]
  refine ⟨?_, ?_⟩
  · rw [runSteps_append, hrun1, PMF.bind_map]
    have hfun : (fun draw ↦ runSteps (rBcast ++ [rContrib] ++ rAgg ++ [rMerge]) (mem1 draw)) =
        fun draw ↦ PMF.pure (nextMem draw) := funext fun draw ↦ (htail draw).1
    change batchDist.bind (fun draw ↦
      runSteps (rBcast ++ [rContrib] ++ rAgg ++ [rMerge]) (mem1 draw)) = _
    rw [hfun]
    rfl
  · refine withinStrictBandwidth_append hbw1 fun m1 hm1 ↦ ?_
    rw [hrun1, PMF.mem_support_map_iff] at hm1
    obtain ⟨draw, _, rfl⟩ := hm1
    exact (htail draw).2

/-- Batch size `G = Nat.clog 2 (m + 2) + 1 = O(log m)` for high-probability rounding. -/
@[expose] def roundingBatchSize (m : ℕ) : ℕ :=
  Nat.clog 2 (m + 2) + 1

/-- Number of sequential batches `B_cnt = max 1 ⌈8 * C₀ * d / ε⌉ = O(C₀ d / ε)`. -/
@[expose] noncomputable def roundingNumBatches (C₀ ε : ℝ) (d : ℕ) : ℕ :=
  max 1 (Nat.ceil (8 * C₀ * (d : ℝ) / ε))

/-- Denominator `D` used to discretize fractional weights `y` so total rounding loss is
`≤ ε * L / 4`. -/
@[expose] noncomputable def roundingDiscretizationDenom (n m r : ℕ) (L ε : ℝ) : ℕ :=
  max 1 (Nat.ceil (4 * (n : ℝ) * (r : ℝ) * (m : ℝ) / (ε * L)))

/-- Concatenate `b` copies of a step list `batch` (appending on the right). -/
private def repeatSteps {m : ℕ} (batch : List (MPCRound m)) : ℕ → List (MPCRound m)
  | 0 => []
  | b + 1 => repeatSteps batch b ++ batch

private theorem length_repeatSteps {m : ℕ} (batch : List (MPCRound m)) (b : ℕ) :
    (repeatSteps batch b).length = b * batch.length := by
  induction b with
  | zero => simp [repeatSteps]
  | succ b ih =>
    simp only [repeatSteps, List.length_append, ih]
    ring

private theorem repeatSteps_succ {m : ℕ} (batch : List (MPCRound m)) (b : ℕ) :
    repeatSteps batch (b + 1) = repeatSteps batch b ++ batch := rfl

/-- Constructive batched randomized MPC protocol for Lemma 1 Part 2 (`lem:rounding`,
`main.tex:224-225, 534-543`): runs `roundingNumBatches C₀ ε d = O(C₀ d / ε)` sequential batches of
`roundingBatchSize m = O(log m)` parallel trials using uniform random bits and bitwise-OR
converge-cast. -/
noncomputable def roundingHPProtocol (n m r : ℕ) (y : Fin m → ℝ) (L C₀ ε : ℝ) (d : ℕ) :
    MPCProtocol m (fun _ ↦ Finset (Fin n)) (fun _ ↦ Finset (Fin m)) :=
  let G := roundingBatchSize m
  let B_cnt := roundingNumBatches C₀ ε d
  let D := roundingDiscretizationDenom n m r L ε
  let hD : 0 < D := Nat.lt_of_lt_of_le Nat.one_pos (le_max_left _ _)
  let carLen := roundCarrierLen n m
  let counts := discretizeCounts D r y
  let batch := roundingBatchSteps n m r G D carLen hD
    (fun car ↦ (decodeRoundCarrier n m car).1)
    (fun _ ↦ counts)
    (fun car ↦ let dec := decodeRoundCarrier n m car; (dec.2.1, dec.2.2))
    (fun car mask cov ↦ encodeFinset (decodeRoundCarrier n m car).1 ++ mask ++
      encodeNat (Nat.clog 2 (n + 1) + 1) cov)
  { init := fun _ setJ ↦ encodeRoundCarrier setJ (∅ : Finset (Fin m)) 0
    steps := repeatSteps batch B_cnt
    output := fun _ mem ↦ decodeFinset m (decodeRoundCarrier n m mem).2.1 }

/-- Helper lemma: `Real.log m ≤ Nat.clog 2 (m + 2) + 1` for all `m ≥ 1`. -/
theorem log_le_roundingBatchSize {m : ℕ} (hm : 0 < m) :
    Real.log (m : ℝ) ≤ (roundingBatchSize m : ℝ) := by
  have hm_pos : (0 : ℝ) < (m : ℝ) := Nat.cast_pos.mpr hm
  have hpow : (m : ℝ) ≤ (2 : ℝ) ^ (roundingBatchSize m) := by
    have h1 : m + 2 ≤ 2 ^ Nat.clog 2 (m + 2) := Nat.le_pow_clog (by decide) (m + 2)
    have h2 : 2 ^ Nat.clog 2 (m + 2) ≤ 2 ^ roundingBatchSize m :=
      Nat.pow_le_pow_right (by decide) (Nat.le_succ _)
    exact_mod_cast (show m ≤ 2 ^ roundingBatchSize m by omega)
  have hlog2 : Real.log 2 ≤ 1 := by
    have hlt := Real.log_two_lt_d9
    linarith
  calc
    Real.log (m : ℝ) ≤ Real.log ((2 : ℝ) ^ (roundingBatchSize m)) :=
      Real.log_le_log hm_pos hpow
    _ = (roundingBatchSize m : ℝ) * Real.log 2 := Real.log_pow 2 _
    _ ≤ (roundingBatchSize m : ℝ) * 1 :=
      mul_le_mul_of_nonneg_left hlog2 (Nat.cast_nonneg _)
    _ = (roundingBatchSize m : ℝ) := mul_one _

/-- Pushforward identity for `PMF.toOuterMeasure`. -/
private theorem toOuterMeasure_map_eq {α β : Type*} (p : PMF α) (f : α → β) (s : Set β) :
    (p.map f).toOuterMeasure s = p.toOuterMeasure (f ⁻¹' s) := by
  rw [toOuterMeasure_eq_tsum_mul_indicator, toOuterMeasure_eq_tsum_mul_indicator, tsum_map_mul]
  refine tsum_congr fun a ↦ ?_
  by_cases h : f a ∈ s <;> simp [Set.indicator, h]

/-- Lemma 1 Part 2 (Sharp Repair, `lem:rounding`, `main.tex:224-225, 534-543`):
under `(optCoverage S r : ℝ) ≤ C₀ * L`, the constructive batched MPC protocol `roundingHPProtocol`
runs in `roundingNumBatches C₀ ε d * (2 * Nat.clog 2 m + 3) = O((C₀ d / ε) · log m)` rounds,
satisfies `WithinStrictBandwidth` with `roundCarrierLen n m + G * m + G * n = O((n + m) log m)`
bits per machine per round, always outputs a subset of size `≤ r` on machine `0`, and achieves
`coverage S I ≥ (1 - e⁻¹ - ε) * L` with probability at least `1 - ((m : ℝ) ^ d)⁻¹`. -/
theorem lem_rounding_hp {n m r : ℕ} (hm : 0 < m) (S : Fin m → Finset (Fin n))
    {x : Fin n → ℝ} {y : Fin m → ℝ} {L C₀ ε : ℝ} (d : ℕ)
    (hr : 0 < r)
    (hxL : L ≤ ∑ i : Fin n, x i)
    (hcov : ∀ i : Fin n, x i ≤ ∑ j ∈ Finset.univ.filter (fun j ↦ i ∈ S j), y j)
    (hySum : ∑ j : Fin m, y j ≤ (r : ℝ))
    (hbox : InUnitBox x y)
    (hL_pos : 0 < L) (hC₀_pos : 0 < C₀) (hε_pos : 0 < ε) (hε_le : ε ≤ C₀)
    (hopt_le : (optCoverage S r : ℝ) ≤ C₀ * L) :
    let G := roundingBatchSize m
    let B_cnt := roundingNumBatches C₀ ε d
    let proto := roundingHPProtocol n m r y L C₀ ε d
    proto.rounds = B_cnt * (2 * Nat.clog 2 m + 3) ∧
    proto.WithinStrictBandwidth (roundingBatchBandwidth (roundCarrierLen n m) n m G) S ∧
    (∀ out ∈ (proto.run S).support, (out ⟨0, hm⟩).card ≤ r) ∧
    1 - ((m : ℝ) ^ d)⁻¹ ≤
      ((proto.run S).toOuterMeasure
        {out | (1 - Real.exp (-1) - ε) * L ≤ (coverage S (out ⟨0, hm⟩) : ℝ)}).toReal := by
  intro G B_cnt proto
  let D := roundingDiscretizationDenom n m r L ε
  have hD : 0 < D := Nat.lt_of_lt_of_le Nat.one_pos (le_max_left _ _)
  have : Nonempty (Fin D) := ⟨⟨0, hD⟩⟩
  let carLen := roundCarrierLen n m
  let counts := discretizeCounts D r y
  let batch := roundingBatchSteps n m r G D carLen hD
    (fun car ↦ (decodeRoundCarrier n m car).1)
    (fun _ ↦ counts)
    (fun car ↦ let dec := decodeRoundCarrier n m car; (dec.2.1, dec.2.2))
    (fun car mask cov ↦ encodeFinset (decodeRoundCarrier n m car).1 ++ mask ++
      encodeNat (Nat.clog 2 (n + 1) + 1) cov)
  let batchDist : PMF (Fin G → Fin r → Fin D) :=
    pi (fun _ : Fin G ↦ pi (fun _ : Fin r ↦ uniformOfFintype (Fin D)))
  let IsOf : (Fin G → Fin r → Fin D) → Fin G → Finset (Fin m) := fun draw g ↦
    selectedSets (fun t ↦ discreteDraw D counts (draw g t))
  let foldBatches : ∀ b : ℕ, (Fin b → Fin G → Fin r → Fin D) → Finset (Fin m) := fun b draws ↦
    (List.finRange b).foldl (fun acc j ↦ bestSetsUpdate S acc (IsOf (draws j))) ∅
  let memOf : Finset (Fin m) → Fin m → List Bool := fun curI v ↦
    if v.val = 0 then encodeRoundCarrier (S v) curI (coverage S curI)
    else encodeRoundCarrier (S v) (∅ : Finset (Fin m)) 0
  have hfold_spec : ∀ b (draws : Fin b → Fin G → Fin r → Fin D),
      (foldBatches b draws).card ≤ r ∧
      ∀ j : Fin b, ∀ g : Fin G,
        coverage S (IsOf (draws j) g) ≤ coverage S (foldBatches b draws) := by
    intro b draws
    have haux : ∀ (l : List (Fin b)) (acc : Finset (Fin m)), acc.card ≤ r →
        let res := l.foldl (fun a j ↦ bestSetsUpdate S a (IsOf (draws j))) acc
        res.card ≤ r ∧ coverage S acc ≤ coverage S res ∧
          ∀ j ∈ l, ∀ g : Fin G, coverage S (IsOf (draws j) g) ≤ coverage S res := by
      intro l
      induction l with
      | nil => intro acc hacc; exact ⟨hacc, le_rfl, fun _ h ↦ by simp at h⟩
      | cons j rest ih =>
        intro acc hacc
        simp only [List.foldl_cons]
        obtain ⟨h1, h2, h3⟩ := bestSetsUpdate_spec S hacc
          (fun g ↦ card_selectedSets_le (fun t ↦ discreteDraw D counts (draws j g t)))
        obtain ⟨r1, r2, r3⟩ := ih _ h1
        refine ⟨r1, h2.trans r2, fun j' hj' g ↦ ?_⟩
        rcases List.mem_cons.mp hj' with rfl | hmem
        · exact (h3 g).trans r2
        · exact r3 j' hmem g
    obtain ⟨h1, _, h3⟩ := haux (List.finRange b) ∅ (by simp)
    exact ⟨h1, fun j g ↦ h3 j (List.mem_finRange j) g⟩
  have hrun_batches : ∀ b : ℕ,
      runSteps (repeatSteps batch b) (fun u ↦ encodeRoundCarrier (S u) (∅ : Finset (Fin m)) 0) =
        (pi (fun _ : Fin b ↦ batchDist)).map (fun draws ↦ memOf (foldBatches b draws)) ∧
      WithinStrictBandwidth (roundingBatchBandwidth carLen n m G) (repeatSteps batch b)
        (fun u ↦ encodeRoundCarrier (S u) (∅ : Finset (Fin m)) 0) := by
    intro b
    induction b with
    | zero =>
      have h0 : memOf (foldBatches 0 Fin.elim0) =
          fun u ↦ encodeRoundCarrier (S u) (∅ : Finset (Fin m)) 0 := by
        funext u
        simp only [memOf, foldBatches, List.finRange_zero, List.foldl_nil]
        split_ifs <;> simp [coverage_empty]
      have hpi0 : pi (fun _ : Fin 0 ↦ batchDist) = PMF.pure Fin.elim0 := by
        ext f
        rw [pi_apply, PMF.pure_apply]
        have hf : f = Fin.elim0 := funext fun i ↦ Fin.elim0 i
        subst hf; simp
      refine ⟨?_, ?_⟩
      · rw [show repeatSteps batch 0 = [] from rfl, runSteps_nil, hpi0]
        simp only [PMF.map, PMF.pure_bind, Function.comp_apply, h0]
      · rw [show repeatSteps batch 0 = [] from rfl]
        intro u
        simp only [length_encodeRoundCarrier, carLen, roundingBatchBandwidth]
        omega
    | succ b ih =>
      obtain ⟨ih_run, ih_bw⟩ := ih
      have hone : ∀ curI : Finset (Fin m),
          runSteps batch (memOf curI) =
            batchDist.map (fun draw ↦ memOf (bestSetsUpdate S curI (IsOf draw))) ∧
          WithinStrictBandwidth (roundingBatchBandwidth carLen n m G) batch (memOf curI) := by
        intro curI
        have hlen : ∀ u, (memOf curI u).length = carLen := fun u ↦ by
          dsimp only [memOf]; split_ifs <;> simp [carLen]
        have hset : ∀ u, (decodeRoundCarrier n m (memOf curI u)).1 = S u := fun u ↦ by
          dsimp only [memOf]
          split_ifs
          · rw [decodeRoundCarrier_encodeRoundCarrier (coverage_le_n S curI)]
          · rw [decodeRoundCarrier_encodeRoundCarrier (Nat.zero_le n)]
        have hbest :
            (let dec := decodeRoundCarrier n m (memOf curI ⟨0, hm⟩); (dec.2.1, dec.2.2)) =
              (encodeFinset curI, coverage S curI) := by
          dsimp only [memOf]
          simp only [↓reduceIte, decodeRoundCarrier_encodeRoundCarrier (coverage_le_n S curI)]
        have hupd : ∀ mask cov, mask.length = m → cov ≤ n →
            (encodeFinset (decodeRoundCarrier n m (memOf curI ⟨0, hm⟩)).1 ++ mask ++
              encodeNat (Nat.clog 2 (n + 1) + 1) cov).length = carLen := by
          intro mask cov hml _
          simp only [List.length_append, length_encodeFinset, hml, length_encodeNat, carLen,
            roundCarrierLen]
        obtain ⟨hr1, hb1⟩ := roundingBatchSteps_spec hm hD S
          (fun car ↦ (decodeRoundCarrier n m car).1) (fun _ ↦ counts)
          (fun car ↦ let dec := decodeRoundCarrier n m car; (dec.2.1, dec.2.2))
          (fun car mask cov ↦ encodeFinset (decodeRoundCarrier n m car).1 ++ mask ++
            encodeNat (Nat.clog 2 (n + 1) + 1) cov)
          (memOf curI) curI hlen hset hbest hupd
        refine ⟨?_, hb1⟩
        rw [hr1]
        congr 1; funext draw v
        dsimp only [memOf]
        by_cases hv : v.val = 0
        · have hv0 : v = ⟨0, hm⟩ := Fin.ext hv
          subst hv0
          simp only [↓reduceIte]
          rw [decodeRoundCarrier_encodeRoundCarrier (coverage_le_n S curI)]
          rfl
        · simp [hv]
      rw [repeatSteps_succ]
      refine ⟨?_, ?_⟩
      · rw [runSteps_append, ih_run, PMF.bind_map]
        have hfn : (fun draws ↦ runSteps batch (memOf (foldBatches b draws))) =
            fun draws ↦ batchDist.map (fun draw ↦
              memOf (bestSetsUpdate S (foldBatches b draws) (IsOf draw))) :=
          funext fun draws ↦ (hone (foldBatches b draws)).1
        change (pi (fun _ : Fin b ↦ batchDist)).bind
          (fun draws ↦ runSteps batch (memOf (foldBatches b draws))) = _
        rw [hfn]
        let e : (Fin b → Fin G → Fin r → Fin D) × (Fin G → Fin r → Fin D) ≃
            (Fin (b + 1) → Fin G → Fin r → Fin D) :=
          { toFun := fun p ↦ Fin.snoc p.1 p.2
            invFun := fun f ↦ (Fin.init f, f (Fin.last b))
            left_inv := fun ⟨a, x⟩ ↦ by simp [Fin.init_snoc, Fin.snoc_last]
            right_inv := fun f ↦ Fin.snoc_init_self f }
        have hpi_snoc :
            (pi (fun _ : Fin b ↦ batchDist)).bind (fun draws ↦
              batchDist.map (fun draw ↦ Fin.snoc draws draw)) =
            pi (fun _ : Fin (b + 1) ↦ batchDist) := by
          ext f
          have h1 : ((pi (fun _ : Fin b ↦ batchDist)).bind (fun draws ↦
              batchDist.map (fun draw ↦ (draws, draw)))).map e f =
              pi (fun _ : Fin (b + 1) ↦ batchDist) f := by
            rw [map_equiv_apply, bind_map_prodMk_apply]
            have h1' : (pi (fun _ : Fin b ↦ batchDist)) (e.symm f).1 =
                ∏ i : Fin b, batchDist (f i.castSucc) := by rw [pi_apply]; rfl
            have h2' : (pi (fun _ : Fin (b + 1) ↦ batchDist)) f =
                (∏ i : Fin b, batchDist (f i.castSucc)) * batchDist (f (Fin.last b)) := by
              rw [pi_apply, Fin.prod_univ_castSucc]
            rw [h1', h2']
            rfl
          simpa [PMF.map_bind, PMF.map_comp, Function.comp_def, e] using h1
        have hfold_snoc : ∀ (draws : Fin b → Fin G → Fin r → Fin D)
            (draw : Fin G → Fin r → Fin D),
            foldBatches (b + 1) (Fin.snoc draws draw) =
              bestSetsUpdate S (foldBatches b draws) (IsOf draw) := by
          intro draws draw
          unfold foldBatches
          have hrange : List.finRange (b + 1) =
              (List.finRange b).map Fin.castSucc ++ [Fin.last b] := by
            apply List.ext_getElem
            · simp
            · intro i hi _
              by_cases hib : i < b
              · rw [List.getElem_append_left (by simp; omega)]
                simp [Fin.castSucc]
              · have hi_eq : i = b := by simp at hi; omega
                rw [List.getElem_append_right (by simp; omega)]
                simp [hi_eq, Fin.last]
          rw [hrange, List.foldl_append, List.foldl_cons, List.foldl_nil, List.foldl_map]
          simp [Fin.snoc_castSucc, Fin.snoc_last]
        rw [← hpi_snoc, PMF.map_bind]
        congr 1; funext draws
        rw [PMF.map_comp]
        congr 1; funext draw
        simp [Function.comp_apply, hfold_snoc]
      · refine withinStrictBandwidth_append ih_bw fun m' hm' ↦ ?_
        rw [ih_run, PMF.mem_support_map_iff] at hm'
        obtain ⟨draws, _, rfl⟩ := hm'
        exact (hone (foldBatches b draws)).2
  obtain ⟨hrun_all, hbw_all⟩ := hrun_batches B_cnt
  obtain ⟨hsum_c, hboxHat, hcovHat, hsumY, hsumX⟩ :=
    discretizeCounts_spec S hr hD hxL hcov hySum hbox
  let yHat : Fin m → ℝ := fun j ↦ (counts j : ℝ) * (r : ℝ) / (D : ℝ)
  let LHat : ℝ := L - (n : ℝ) * (r : ℝ) * (m : ℝ) / (D : ℝ)
  have hloss : (n : ℝ) * (r : ℝ) * (m : ℝ) / (D : ℝ) ≤ ε * L / 4 := by
    have hD_ge : 4 * (n : ℝ) * (r : ℝ) * (m : ℝ) / (ε * L) ≤ (D : ℝ) := by
      have h1 : Nat.ceil (4 * (n : ℝ) * (r : ℝ) * (m : ℝ) / (ε * L)) ≤ D := le_max_right _ _
      exact (Nat.le_ceil _).trans (by exact_mod_cast h1)
    have hD_pos : (0 : ℝ) < (D : ℝ) := Nat.cast_pos.mpr hD
    have hεL : 0 < ε * L := mul_pos hε_pos hL_pos
    rw [div_le_iff₀ hD_pos]
    have hmul := mul_le_mul_of_nonneg_left hD_ge hεL.le
    rw [mul_div_cancel₀ _ hεL.ne'] at hmul
    linarith
  have hrun_proto :
      proto.run S =
        (pi (fun _ : Fin B_cnt ↦ batchDist)).map (fun draws ↦
          fun v : Fin m ↦ if v.val = 0 then foldBatches B_cnt draws else ∅) := by
    rw [MPCProtocol.run_eq_map]; dsimp only [proto, roundingHPProtocol]
    rw [hrun_all, PMF.map_comp]
    congr 1; funext draws v
    dsimp only [Function.comp_apply, memOf]
    split_ifs
    · rw [decodeRoundCarrier_encodeRoundCarrier (coverage_le_n S _), decodeFinset_encodeFinset]
    · rw [decodeRoundCarrier_encodeRoundCarrier (Nat.zero_le n), decodeFinset_encodeFinset]
  refine ⟨?_, hbw_all, ?_, ?_⟩
  · rw [MPCProtocol.rounds_eq_length]; dsimp only [proto, roundingHPProtocol]
    rw [length_repeatSteps, length_roundingBatchSteps]
  · intro out hout
    rw [hrun_proto, PMF.mem_support_map_iff] at hout
    obtain ⟨draws, _, rfl⟩ := hout
    simpa using (hfold_spec B_cnt draws).1
  · by_cases hε_big : 1 - Real.exp (-1) ≤ ε
    · have hall : ((proto.run S).toOuterMeasure
          {out | (1 - Real.exp (-1) - ε) * L ≤ (coverage S (out ⟨0, hm⟩) : ℝ)}).toReal = 1 := by
        have hsub : {out : Fin m → Finset (Fin m) |
            (1 - Real.exp (-1) - ε) * L ≤ (coverage S (out ⟨0, hm⟩) : ℝ)} = Set.univ := by
          ext out
          simp only [Set.mem_ofPred_eq, Set.mem_univ, iff_true]
          have h1 : (1 - Real.exp (-1) - ε) * L ≤ 0 :=
            mul_nonpos_of_nonpos_of_nonneg (by linarith) hL_pos.le
          exact h1.trans (Nat.cast_nonneg _)
        rw [hsub]
        have hadd := toOuterMeasure_toReal_add_compl (proto.run S) Set.univ
        rw [Set.compl_univ] at hadd
        have hempty : ((proto.run S).toOuterMeasure ∅).toReal = 0 := by simp
        linarith
      rw [hall]
      have hinv : 0 ≤ ((m : ℝ) ^ d)⁻¹ := by positivity
      linarith
    · push Not at hε_big
      have hε_lt1 : ε < 1 := by
        have : 0 < Real.exp (-1 : ℝ) := Real.exp_pos _
        linarith
      have hLHat_pos : 0 < LHat := by
        simp only [LHat]; nlinarith
      have hLHat_ge : (3 / 4 : ℝ) * L ≤ LHat := by
        simp only [LHat]; nlinarith
      have hC1_pos : 0 < 2 * C₀ := by linarith
      have hoptHat : (optCoverage S r : ℝ) ≤ (2 * C₀) * LHat := by nlinarith
      have hε2_pos : 0 < ε / 2 := by linarith
      have hε2_le : ε / 2 ≤ 2 * C₀ := by linarith
      have hthresh : (1 - Real.exp (-1) - ε) * L ≤ (1 - Real.exp (-1) - ε / 2) * LHat := by
        have h1 : 0 ≤ 1 - Real.exp (-1) - ε / 2 := by linarith
        have h2 : 1 - Real.exp (-1) - ε / 2 ≤ 1 := by
          have : 0 < Real.exp (-1 : ℝ) := Real.exp_pos _
          linarith
        have hloss_nn : 0 ≤ (n : ℝ) * (r : ℝ) * (m : ℝ) / (D : ℝ) := by positivity
        simp only [LHat]
        nlinarith
      let μHat := roundingTrialPMF yHat r (fun j ↦ (hboxHat.2 j).1) hsumY hr
      let eIdx : Fin (B_cnt * G) ≃ Fin B_cnt × Fin G := finProdFinEquiv.symm
      have hmap_trial :
          (pi (fun _ : Fin r ↦ uniformOfFintype (Fin D))).map
            (fun u t ↦ discreteDraw D counts (u t)) = μHat := by
        rw [← pi_map (f := fun (_ : Fin r) (x : Fin D) ↦ discreteDraw D counts x)]
        dsimp only [μHat]
        rw [roundingTrialPMF_eq_pi]
        congr 1; funext _
        exact map_uniform_discreteDraw counts hr hD hsum_c
      have hmap_all :
          (pi (fun _ : Fin B_cnt ↦ batchDist)).map
            (fun draws (idx : Fin (B_cnt * G)) (t : Fin r) ↦
              discreteDraw D counts (draws (eIdx idx).1 (eIdx idx).2 t)) =
          pi (fun _ : Fin (B_cnt * G) ↦ μHat) := by
        have hflat :
            (pi (fun _ : Fin B_cnt ↦ pi (fun _ : Fin G ↦
              pi (fun _ : Fin r ↦ uniformOfFintype (Fin D))))).map
              (fun draws (idx : Fin (B_cnt * G)) ↦ draws (eIdx idx).1 (eIdx idx).2) =
            pi (fun _ : Fin (B_cnt * G) ↦ pi (fun _ : Fin r ↦ uniformOfFintype (Fin D))) := by
          let eF : (Fin B_cnt → Fin G → Fin r → Fin D) ≃ (Fin (B_cnt * G) → Fin r → Fin D) :=
            { toFun := fun f idx ↦ f (eIdx idx).1 (eIdx idx).2
              invFun := fun g b g' ↦ g (eIdx.symm (b, g'))
              left_inv := fun f ↦ by funext b g'; simp
              right_inv := fun g ↦ by funext idx; simp }
          ext u
          change ((pi (fun _ : Fin B_cnt ↦ pi (fun _ : Fin G ↦
            pi (fun _ : Fin r ↦ uniformOfFintype (Fin D))))).map eF) u = _
          rw [map_equiv_apply, pi_apply, pi_apply]
          simp_rw [pi_apply]
          rw [← Fintype.prod_prod_type']
          exact Fintype.prod_equiv eIdx.symm _ _ (fun p ↦ by simp [eF])
        have hcomp :
            (pi (fun _ : Fin B_cnt ↦ batchDist)).map
              (fun draws (idx : Fin (B_cnt * G)) (t : Fin r) ↦
                discreteDraw D counts (draws (eIdx idx).1 (eIdx idx).2 t)) =
            ((pi (fun _ : Fin B_cnt ↦ batchDist)).map
              (fun draws (idx : Fin (B_cnt * G)) ↦ draws (eIdx idx).1 (eIdx idx).2)).map
              (fun u idx t ↦ discreteDraw D counts (u idx t)) := by
          rw [PMF.map_comp]; rfl
        rw [hcomp, hflat,
          ← pi_map (f := fun (_ : Fin (B_cnt * G)) (u : Fin r → Fin D) (t : Fin r) ↦
            discreteDraw D counts (u t))]
        simp_rw [hmap_trial]
      let succSet : Set (Fin m → Finset (Fin m)) :=
        {out | (1 - Real.exp (-1) - ε) * L ≤ (coverage S (out ⟨0, hm⟩) : ℝ)}
      have haddR := toOuterMeasure_toReal_add_compl (proto.run S) succSet
      have hfail_bound :
          ((proto.run S).toOuterMeasure succSetᶜ).toReal ≤ ((m : ℝ) ^ d)⁻¹ := by
        let failAll : Set (Fin (B_cnt * G) → Fin r → Option (Fin m)) :=
          {Ω | ∀ idx : Fin (B_cnt * G),
            (coverage S (selectedSets (Ω idx)) : ℝ) < (1 - Real.exp (-1) - ε / 2) * LHat}
        let phi : (Fin B_cnt → Fin G → Fin r → Fin D) → Fin m → Finset (Fin m) :=
          fun draws v ↦ if v.val = 0 then foldBatches B_cnt draws else ∅
        let psi : (Fin B_cnt → Fin G → Fin r → Fin D) → Fin (B_cnt * G) → Fin r → Option (Fin m) :=
          fun draws idx t ↦ discreteDraw D counts (draws (eIdx idx).1 (eIdx idx).2 t)
        have hsub_fail : phi ⁻¹' succSetᶜ ⊆ psi ⁻¹' failAll := by
          intro draws hdraws idx
          simp only [Set.mem_preimage, Set.mem_compl_iff, succSet, Set.mem_ofPred_eq, not_le,
            phi, ↓reduceIte] at hdraws
          have hle_best : coverage S (selectedSets (psi draws idx)) ≤
              coverage S (foldBatches B_cnt draws) :=
            (hfold_spec B_cnt draws).2 (eIdx idx).1 (eIdx idx).2
          have hle_R : (coverage S (selectedSets (psi draws idx)) : ℝ) ≤
              (coverage S (foldBatches B_cnt draws) : ℝ) := by exact_mod_cast hle_best
          linarith
        have hle1 : ((proto.run S).toOuterMeasure succSetᶜ).toReal ≤
            ((pi (fun _ : Fin (B_cnt * G) ↦ μHat)).toOuterMeasure failAll).toReal := by
          rw [hrun_proto, toOuterMeasure_map_eq, ← hmap_all, toOuterMeasure_map_eq]
          exact toOuterMeasure_toReal_mono _ hsub_fail
        have hle2 := lem_rounding_hp_prob S (B_cnt * G) hr hsumX hcovHat hsumY hboxHat
          hLHat_pos hC1_pos hε2_pos hε2_le hoptHat
        have hexp_le : Real.exp (-(((B_cnt * G : ℕ) : ℝ) * (ε / 2) / (2 * (2 * C₀)))) ≤
            ((m : ℝ) ^ d)⁻¹ := by
          have hm_pos : (0 : ℝ) < (m : ℝ) := Nat.cast_pos.mpr hm
          have hB_ge : 8 * C₀ * (d : ℝ) / ε ≤ (B_cnt : ℝ) := by
            have h1 : Nat.ceil (8 * C₀ * (d : ℝ) / ε) ≤ B_cnt := le_max_right _ _
            exact (Nat.le_ceil _).trans (by exact_mod_cast h1)
          have hG_ge : Real.log (m : ℝ) ≤ (G : ℝ) := log_le_roundingBatchSize hm
          have hprod_ge : (d : ℝ) * Real.log (m : ℝ) ≤
              ((B_cnt * G : ℕ) : ℝ) * (ε / 2) / (2 * (2 * C₀)) := by
            rw [Nat.cast_mul]
            have h1 : (d : ℝ) * (G : ℝ) ≤
                (B_cnt : ℝ) * (G : ℝ) * (ε / 2) / (2 * (2 * C₀)) := by
              have hmul := mul_le_mul_of_nonneg_right hB_ge
                (by positivity : (0 : ℝ) ≤ (G : ℝ) * (ε / 2) / (2 * (2 * C₀)))
              have hsimp : (8 * C₀ * (d : ℝ) / ε) * ((G : ℝ) * (ε / 2) / (2 * (2 * C₀))) =
                  (d : ℝ) * (G : ℝ) := by
                field_simp [hε_pos.ne', hC₀_pos.ne']; ring
              have hassoc : (B_cnt : ℝ) * ((G : ℝ) * (ε / 2) / (2 * (2 * C₀))) =
                  (B_cnt : ℝ) * (G : ℝ) * (ε / 2) / (2 * (2 * C₀)) := by ring
              linarith
            have h2 : (d : ℝ) * Real.log (m : ℝ) ≤ (d : ℝ) * (G : ℝ) :=
              mul_le_mul_of_nonneg_left hG_ge (Nat.cast_nonneg d)
            linarith
          calc
            Real.exp (-(((B_cnt * G : ℕ) : ℝ) * (ε / 2) / (2 * (2 * C₀))))
                ≤ Real.exp (-((d : ℝ) * Real.log (m : ℝ))) :=
                  Real.exp_le_exp.mpr (neg_le_neg hprod_ge)
            _ = ((m : ℝ) ^ d)⁻¹ := by
                  rw [Real.exp_neg, Real.exp_nat_mul, Real.exp_log hm_pos]
        exact hle1.trans (hle2.trans hexp_le)
      linarith


/-! ### Semantic Bandwidth API for `roundCarrierLen` and `roundingBatchBandwidth` -/

/-- Formula for `roundCarrierLen`. -/
theorem roundCarrierLen_eq (n m : ℕ) :
    roundCarrierLen n m = n + m + (Nat.clog 2 (n + 1) + 1) := rfl

/-- `carLen` is bounded above by `roundingBatchBandwidth`. -/
theorem carLen_le_roundingBatchBandwidth (carLen n m G : ℕ) :
    carLen ≤ roundingBatchBandwidth carLen n m G := by
  unfold roundingBatchBandwidth
  omega

/-- `roundingBatchBandwidth` is monotone in `carLen` and `n`. -/
theorem roundingBatchBandwidth_mono {car₁ car₂ n₁ n₂ m G : ℕ} (hc : car₁ ≤ car₂) (hn : n₁ ≤ n₂) :
    roundingBatchBandwidth car₁ n₁ m G ≤ roundingBatchBandwidth car₂ n₂ m G := by
  unfold roundingBatchBandwidth
  have hGn := Nat.mul_le_mul_left G hn
  omega

/-- `roundCarrierLen` is monotone in `n`. -/
theorem roundCarrierLen_mono_n {n₁ n₂ m : ℕ} (hn : n₁ ≤ n₂) :
    roundCarrierLen n₁ m ≤ roundCarrierLen n₂ m := by
  unfold roundCarrierLen
  have hcl := Nat.clog_mono_right 2 (show n₁ + 1 ≤ n₂ + 1 by omega)
  omega

end Papers.arxiv_2411_11277

end
