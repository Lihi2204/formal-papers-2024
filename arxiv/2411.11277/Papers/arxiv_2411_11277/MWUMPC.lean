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
public import Papers.arxiv_2411_11277.PrefixCoverage
public import Papers.arxiv_2411_11277.Oracle
public import Papers.arxiv_2411_11277.MWU
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Constructive Bitstring MPC Protocol for Algorithm 2 (Lemma 5)

This module formalizes Lemma 5 (`main.tex:421-446`) of Bui and Vu (`arXiv:2411.11277`), giving a
constructive bitstring MPC protocol `mwuProtocol` implementing Algorithm 2 (`alg:mwu`) in
`T * (3 * Nat.clog 2 m + 4) = O(1/ε² · log N · log m)` rounds under `WithinStrictBandwidth` with
`O(N log N)` bits per machine per round.

## Main definitions

- `MWUInput`, `MWUBits`, `mwuBits`, `mwuStateLen`, `encodeMWUMem`, `decodeMWUMem`: Fixed-width
  bitstring encoding of per-iteration MWU state.
- `mwuIterSteps`, `repeatSteps`, `mwuProtocol`, `mwuBandwidth`: Constructive MPC implementation
  of Algorithm 2 and its strict symmetric bandwidth budget.

## Main results

- `lem_mwu_mpc`: Exact round count, strict symmetric bandwidth bound (`O(N log N)` bits), and
  functional equivalence to `mwuOutput` (Lemma 5, `main.tex:421-446`).
-/

public section

namespace Papers.arxiv_2411_11277

open scoped BigOperators
open Cslib.Probability.PMF

/-! ### Constructive Bitstring MPC Protocol for Algorithm 2 (Lemma 5, `main.tex:421-446`) -/

/-- Local input to Algorithm 2 on machine `j : Fin m` (`main.tex:427`): its set `S_j` and the
element frequency vector `f` (precomputed via `frequencyProtocol`). -/
@[ext] structure MWUInput (n : ℕ) where
  /-- Local set `S_j ⊆ Fin n`. -/
  setJ : Finset (Fin n)
  /-- Global element frequency vector `f : Fin n → ℕ`. -/
  freqs : Fin n → ℕ

/-- Bit-width bundle for the constructive MPC implementation of Algorithm 2 (`main.tex:425-445`). -/
@[ext] structure MWUBits where
  /-- Width for element frequencies `f_i` (`Nat.clog 2 (m + 1) + 1`). -/
  fB : ℕ
  /-- Width for signed cumulative errors `eCum_i` (`Nat.clog 2 ((m + 1) * T + 1) + 2`). -/
  eB : ℕ
  /-- Width for cumulative counts `xSum_i, zSum_j` (`Nat.clog 2 (T + 1) + 1`). -/
  tB : ℕ
  /-- Width for truncated oracle numerators `pHatNat`, `qHatNat`, `rhsNat`. -/
  wB : ℕ

/-- Canonical bit widths for Algorithm 2 at parameters `(m, N, T)`. -/
@[expose] def mwuBits (m N T : ℕ) : MWUBits where
  fB := Nat.clog 2 (m + 1) + 1
  eB := Nat.clog 2 ((m + 1) * T + 1) + 2
  tB := Nat.clog 2 (T + 1) + 1
  wB := truncBits N + 9 * (Nat.clog 2 N + 1) + 1

/-- Total fixed bit length of a machine's per-iteration state in `mwuProtocol`. -/
@[expose] def mwuStateLen (n m : ℕ) (bs : MWUBits) : ℕ :=
  n + n * bs.fB + 1 + n * (bs.eB + 1) + n * bs.tB + m * bs.tB

/-- Encode `(setJ, freqs, st)` into a fixed-length bitstring of length `mwuStateLen n m bs`. -/
@[expose] def encodeMWUMem {n m : ℕ} (bs : MWUBits) (setJ : Finset (Fin n)) (freqs : Fin n → ℕ)
    (st : MWUState n m) : List Bool :=
  encodeFinset setJ ++ encodeNatVec bs.fB freqs ++ [st.alive] ++
    encodeIntVec bs.eB st.eCum ++ encodeNatVec bs.tB st.xSum ++ encodeNatVec bs.tB st.zSum

/-- Exact length of `encodeMWUMem`. -/
@[simp] theorem length_encodeMWUMem {n m : ℕ} (bs : MWUBits) (setJ : Finset (Fin n))
    (freqs : Fin n → ℕ) (st : MWUState n m) :
    (encodeMWUMem bs setJ freqs st).length = mwuStateLen n m bs := by
  simp only [encodeMWUMem, mwuStateLen, List.length_append, length_encodeFinset,
    length_encodeNatVec, List.length_singleton, length_encodeIntVec]

/-- Decode `(setJ, freqs, st)` from a bitstring produced by `encodeMWUMem`. -/
@[expose] def decodeMWUMem (n m : ℕ) (bs : MWUBits) (bits : List Bool) :
    Finset (Fin n) × (Fin n → ℕ) × MWUState n m :=
  let sBits := bits.take n
  let r1 := bits.drop n
  let fBits := r1.take (n * bs.fB)
  let r2 := r1.drop (n * bs.fB)
  let alive := r2.headD false
  let r3 := r2.drop 1
  let eBits := r3.take (n * (bs.eB + 1))
  let r4 := r3.drop (n * (bs.eB + 1))
  let xBits := r4.take (n * bs.tB)
  let zBits := r4.drop (n * bs.tB)
  (decodeFinset n sBits, decodeNatVec n bs.fB fBits,
    { alive := alive
      eCum := decodeIntVec n bs.eB eBits
      xSum := decodeNatVec n bs.tB xBits
      zSum := decodeNatVec m bs.tB zBits })

/-- Exact round-trip decoding of `encodeMWUMem` under width bounds. -/
theorem decodeMWUMem_encodeMWUMem {n m : ℕ} {bs : MWUBits} {setJ : Finset (Fin n)}
    {freqs : Fin n → ℕ} {st : MWUState n m}
    (hf : ∀ i, freqs i < 2 ^ bs.fB)
    (he : ∀ i, (st.eCum i).natAbs < 2 ^ bs.eB)
    (hx : ∀ i, st.xSum i < 2 ^ bs.tB) (hz : ∀ j, st.zSum j < 2 ^ bs.tB) :
    decodeMWUMem n m bs (encodeMWUMem bs setJ freqs st) = (setJ, freqs, st) := by
  unfold decodeMWUMem encodeMWUMem
  have h1 : (encodeFinset setJ).length = n := length_encodeFinset setJ
  have h2 : (encodeNatVec bs.fB freqs).length = n * bs.fB := length_encodeNatVec bs.fB freqs
  have h3 : (encodeIntVec bs.eB st.eCum).length = n * (bs.eB + 1) :=
    length_encodeIntVec bs.eB st.eCum
  have h4 : (encodeNatVec bs.tB st.xSum).length = n * bs.tB := length_encodeNatVec bs.tB st.xSum
  simp only [List.append_assoc, List.cons_append, List.nil_append]
  rw [List.take_left' h1, List.drop_left' h1,
    List.take_left' h2, List.drop_left' h2,
    List.headD_cons, List.drop_succ_cons, List.drop_zero,
    List.take_left' h3, List.drop_left' h3,
    List.take_left' h4, List.drop_left' h4,
    decodeFinset_encodeFinset, decodeNatVec_encodeNatVec hf,
    decodeIntVec_encodeIntVec he, decodeNatVec_encodeNatVec hx,
    decodeNatVec_encodeNatVec hz]

/-- Local truncated element coefficient `pHatNat` computed purely from `(freqs, w)`. -/
@[expose] noncomputable def pHatNatOfFreq {n : ℕ} (freqs : Fin n → ℕ) (w : Fin n → ℝ) (b : ℕ)
    (i : Fin n) : ℕ :=
  truncNat b (w i / (freqs i : ℝ))

/-- Local oracle evaluation on machine `0` from `(freqs, eCum, qVec)`. -/
@[expose] noncomputable def mwuLocalOracle (n m k L N : ℕ) (ε : ℝ) (freqs : Fin n → ℕ)
    (eCum : Fin n → ℤ) (qVec : Fin m → ℕ) : Option (Finset (Fin n) × Finset (Fin m)) :=
  let b := truncBits N
  let w := mwuWeightOfFreq freqs ε eCum
  let pVec := pHatNatOfFreq freqs w b
  let X := bottomKIndices pVec L
  let Z := bottomKIndices qVec (m - k)
  let lhsNat := ∑ i ∈ X, pVec i + ∑ j ∈ Z, qVec j
  let rhsNat := Nat.floor ((∑ i : Fin n, w i) * (2 : ℝ) ^ b)
  if lhsNat ≤ rhsNat then some (X, Z) else none

/-- Round 1 of each MWU iteration: every machine `u` sends `qHatNat_u` (`wB` bits) to machine `0`;
machine `0` solves the oracle and appends `encodeOracleOut out` (`1 + n + m` bits) to its local
state. -/
@[expose] noncomputable def mwuOracleGatherRound (n m k L N : ℕ) (ε : ℝ) (bs : MWUBits) :
    MPCRound m :=
  MPCRound.det
    (fun _ mem v ↦
      if v.val = 0 then
        let dec := decodeMWUMem n m bs mem
        let setJ := dec.1
        let freqs := dec.2.1
        let st := dec.2.2
        let w := mwuWeightOfFreq freqs ε st.eCum
        let qVal := ∑ i ∈ setJ, pHatNatOfFreq freqs w (truncBits N) i
        if st.alive then encodeNat bs.wB qVal else List.replicate bs.wB false
      else [])
    (fun v mem inbox ↦
      if v.val = 0 then
        let dec := decodeMWUMem n m bs mem
        let freqs := dec.2.1
        let st := dec.2.2
        let qVec : Fin m → ℕ := fun u ↦ decodeNat (inbox u)
        let outBits :=
          if st.alive then
            encodeOracleOut (mwuLocalOracle n m k L N ε freqs st.eCum qVec)
          else
            List.replicate (1 + n + m) false
        mem ++ outBits
      else
        mem ++ List.replicate (1 + n + m) false)

/-- Local round preparing `Y_u` for the converge-cast sum `W = ∑_u Y_u` (`main.tex:396-399`). -/
@[expose] noncomputable def mwuPrepareYRound (n m : ℕ) (bs : MWUBits) : MPCRound m :=
  localComputeRound m fun u mem ↦
    let stLen := mwuStateLen n m bs
    let stBits := mem.take stLen
    let outBits := mem.drop stLen
    let dec := decodeMWUMem n m bs stBits
    let setJ := dec.1
    let st := dec.2.2
    let yVec : Fin n → ℕ :=
      if st.alive then
        match decodeOracleOut n m outBits with
        | some (_, Z) => fun i ↦ if u ∈ Z ∧ i ∈ setJ then 1 else 0
        | none => fun _ ↦ 0
      else fun _ ↦ 0
    stBits ++ outBits ++ encodeNatVec bs.fB yVec

/-- Local round on machine `0` computing updated `(alive', eCum')` from `(st, out, W)`
(`main.tex:400-404`). -/
@[expose] noncomputable def mwuComputeECumRound (n m : ℕ) (bs : MWUBits) : MPCRound m :=
  localComputeRound m fun v mem ↦
    let stLen := mwuStateLen n m bs
    let outLen := 1 + n + m
    let prefixBits := mem.take (stLen + outLen)
    if v.val = 0 then
      let stBits := mem.take stLen
      let outBits := (mem.drop stLen).take outLen
      let wBits := mem.drop (stLen + outLen)
      let dec := decodeMWUMem n m bs stBits
      let freqs := dec.2.1
      let st := dec.2.2
      let W := decodeNatVec n bs.fB wBits
      let upd : Bool × (Fin n → ℤ) :=
        if !st.alive then (false, st.eCum)
        else
          match decodeOracleOut n m outBits with
          | none => (false, st.eCum)
          | some (X, _) =>
            (true, fun i ↦
              st.eCum i + ((freqs i : ℤ) - (if i ∈ X then 1 else 0) - (W i : ℤ)))
      prefixBits ++ (upd.1 :: encodeIntVec bs.eB upd.2)
    else
      prefixBits ++ List.replicate (1 + n * (bs.eB + 1)) false

/-- Local round updating every machine's `MWUState` after broadcasting `(alive', eCum')`
(`main.tex:405-410`). -/
@[expose] noncomputable def mwuUpdateStateRound (n m : ℕ) (bs : MWUBits) : MPCRound m :=
  localComputeRound m fun _ mem ↦
    let stLen := mwuStateLen n m bs
    let outLen := 1 + n + m
    let stBits := mem.take stLen
    let outBits := (mem.drop stLen).take outLen
    let updBits := mem.drop (stLen + outLen)
    let dec := decodeMWUMem n m bs stBits
    let setJ := dec.1
    let freqs := dec.2.1
    let st := dec.2.2
    let alive' := updBits.headD false
    let eCum' := decodeIntVec n bs.eB (updBits.drop 1)
    let st' : MWUState n m :=
      if !st.alive then st
      else
        match decodeOracleOut n m outBits with
        | none => { st with alive := false }
        | some (X, Z) =>
          { alive := alive'
            eCum := eCum'
            xSum := fun i ↦ st.xSum i + if i ∈ X then 1 else 0
            zSum := fun j ↦ st.zSum j + if j ∈ Z then 1 else 0 }
    encodeMWUMem bs setJ freqs st'

/-- Coordinate-wise natural-number vector addition for `convergeCastSteps`. -/
@[expose] def addNatVecCombine (n w : ℕ) : List Bool → List Bool → List Bool :=
  fun a b ↦ encodeNatVec w (fun i ↦ decodeNatVec n w a i + decodeNatVec n w b i)

/-- One complete MPC iteration of Algorithm 2 (`3 * Nat.clog 2 m + 4` rounds). -/
@[expose] noncomputable def mwuIterSteps (n m k L N : ℕ) (ε : ℝ) (bs : MWUBits) :
    List (MPCRound m) :=
  let stLen := mwuStateLen n m bs
  let outLen := 1 + n + m
  [mwuOracleGatherRound n m k L N ε bs] ++
  carryStateSteps stLen (broadcastTreeSteps m) ++
  [mwuPrepareYRound n m bs] ++
  carryStateSteps (stLen + outLen) (convergeCastSteps m (addNatVecCombine n bs.fB)) ++
  [mwuComputeECumRound n m bs] ++
  carryStateSteps (stLen + outLen) (broadcastTreeSteps m) ++
  [mwuUpdateStateRound n m bs]

/-- Exact round count of one MWU iteration. -/
@[simp] theorem length_mwuIterSteps (n m k L N : ℕ) (ε : ℝ) (bs : MWUBits) :
    (mwuIterSteps n m k L N ε bs).length = 3 * Nat.clog 2 m + 4 := by
  simp only [mwuIterSteps, List.length_append, List.length_singleton, length_carryStateSteps,
    length_broadcastTreeSteps, length_convergeCastSteps]
  omega

/-- Repeat a fixed list of rounds `T` times. -/
@[expose] def repeatSteps {m : ℕ} (steps : List (MPCRound m)) : ℕ → List (MPCRound m)
  | 0 => []
  | t + 1 => repeatSteps steps t ++ steps

/-- Exact round count of `repeatSteps`. -/
@[simp] theorem length_repeatSteps {m : ℕ} (steps : List (MPCRound m)) (T : ℕ) :
    (repeatSteps steps T).length = T * steps.length := by
  induction T with
  | zero => simp [repeatSteps]
  | succ t ih => simp [repeatSteps, ih, Nat.succ_mul]

/-- Constructive bitstring MPC protocol implementing Algorithm 2 (`alg:mwu`, `main.tex:389-446`). -/
@[expose] noncomputable def mwuProtocol (n m k L N T : ℕ) (ε : ℝ) :
    MPCProtocol m (fun _ ↦ MWUInput n) (fun _ ↦ Option ((Fin n → ℝ) × (Fin m → ℝ))) :=
  let bs := mwuBits m N T
  { init := fun _ inp ↦ encodeMWUMem bs inp.setJ inp.freqs (mwuInitState n m)
    steps := repeatSteps (mwuIterSteps n m k L N ε bs) T
    output := fun _ mem ↦
      let st := (decodeMWUMem n m bs mem).2.2
      if st.alive then
        some (fun i ↦ (st.xSum i : ℝ) / (T : ℝ), fun j ↦ (st.zSum j : ℝ) / (T : ℝ))
      else none }

/-- Strict bandwidth budget of `mwuProtocol` per machine per round (`O(N log N)` bits). -/
@[expose] def mwuBandwidth (n m N T : ℕ) : ℕ :=
  let bs := mwuBits m N T
  let stLen := mwuStateLen n m bs
  let outLen := 1 + n + m
  stLen + max (m * bs.wB) (outLen + max (n * bs.fB) (1 + n * (bs.eB + 1)))

/-- Helper: `mwuBits` width inequalities for all steps `t ≤ T`. -/
private theorem mwuBits_valid {n m N k L T : ℕ} (S : Fin m → Finset (Fin n)) (hcov : AllCovered S)
    (hN : 2 ≤ N) (hn : n ≤ N) (hmN : m ≤ N) (hk : k ≤ m) (hL : L ≤ n)
    {ε : ℝ} (hε_pos : 0 < ε) (hε_le : ε ≤ 1 / 4) (hε_inv : 1 / ε < (N : ℝ) / 10)
    (hT : T ≤ mwuT N ε) {t : ℕ} (ht : t ≤ T) :
    let bs := mwuBits m N T
    let st := mwuIter S k L N ε t
    (∀ i, freq S i < 2 ^ bs.fB) ∧
    (∀ i, (st.eCum i).natAbs < 2 ^ bs.eB) ∧
    (∀ i, st.xSum i < 2 ^ bs.tB) ∧
    (∀ j, st.zSum j < 2 ^ bs.tB) ∧
    (st.alive = true →
      ∀ j, qHatNat S (mwuWeight S ε st.eCum) (truncBits N) j < 2 ^ bs.wB) := by
  intro bs st
  have hf_lt : ∀ i, freq S i < 2 ^ bs.fB := by
    intro i
    have h1 : freq S i ≤ m := freq_le_m S i
    have h2 : m + 1 ≤ 2 ^ Nat.clog 2 (m + 1) := Nat.le_pow_clog (by decide) (m + 1)
    have h3 : 2 ^ Nat.clog 2 (m + 1) ≤ 2 ^ bs.fB :=
      Nat.pow_le_pow_right (by decide) (Nat.le_succ _)
    omega
  have he_lt : ∀ i, (st.eCum i).natAbs < 2 ^ bs.eB := by
    intro i
    have habs := mwuIter_eCum_abs_le S k L N ε t i
    have hnat : (st.eCum i).natAbs ≤ (m + 1) * t := by
      have h1 : ((st.eCum i).natAbs : ℤ) = |st.eCum i| := (Int.abs_eq_natAbs _).symm
      have h2 : ((st.eCum i).natAbs : ℤ) ≤ (((m + 1) * t : ℕ) : ℤ) := by linarith
      exact_mod_cast h2
    have hleT : (m + 1) * t ≤ (m + 1) * T := Nat.mul_le_mul_left (m + 1) ht
    have h1 : (m + 1) * T + 1 ≤ 2 ^ Nat.clog 2 ((m + 1) * T + 1) :=
      Nat.le_pow_clog (by decide) ((m + 1) * T + 1)
    have h2 : 2 ^ Nat.clog 2 ((m + 1) * T + 1) ≤ 2 ^ bs.eB :=
      Nat.pow_le_pow_right (by decide) (by simp only [bs, mwuBits]; omega)
    omega
  obtain ⟨hx_le, hz_le, _⟩ := mwuIter_sums_spec S hN hn hmN hk hL ε t
  have hx_lt : ∀ i, st.xSum i < 2 ^ bs.tB := by
    intro i
    have h1 : T + 1 ≤ 2 ^ Nat.clog 2 (T + 1) := Nat.le_pow_clog (by decide) (T + 1)
    have h2 : 2 ^ Nat.clog 2 (T + 1) ≤ 2 ^ bs.tB :=
      Nat.pow_le_pow_right (by decide) (Nat.le_succ _)
    have h3 : st.xSum i ≤ t := hx_le i
    omega
  have hz_lt : ∀ j, st.zSum j < 2 ^ bs.tB := by
    intro j
    have h1 : T + 1 ≤ 2 ^ Nat.clog 2 (T + 1) := Nat.le_pow_clog (by decide) (T + 1)
    have h2 : 2 ^ Nat.clog 2 (T + 1) ≤ 2 ^ bs.tB :=
      Nat.pow_le_pow_right (by decide) (Nat.le_succ _)
    have h3 : st.zSum j ≤ t := hz_le j
    omega
  refine ⟨hf_lt, he_lt, hx_lt, hz_lt, ?_⟩
  intro halive j
  have hw_ub : ∀ i, mwuWeight S ε st.eCum i ≤ (N : ℝ) ^ 8 := fun i ↦
    mwu_weight_poly_bound S hcov hN hn hmN hk hL hε_pos hε_le hε_inv (ht.trans hT) halive i
  have hob := oracle_bit_bounds (C := 8) S hcov hN hn
    (fun i ↦ (mwuWeight_pos S ε st.eCum i).le) hw_ub
  exact hob.2.1 j

/-- Helper: `addNatVecCombine` satisfies the exact additive monoid homomorphism on `Fin (2^w)`. -/
private theorem addNatVecCombine_hom {n w : ℕ}
    (a b : Fin n → Fin (2 ^ w)) :
    addNatVecCombine n w (encodeNatVec w (fun i ↦ (a i).val))
        (encodeNatVec w (fun i ↦ (b i).val)) =
      encodeNatVec w (fun i ↦ ((a + b) i).val) := by
  unfold addNatVecCombine
  rw [decodeNatVec_encodeNatVec (fun i ↦ (a i).isLt),
    decodeNatVec_encodeNatVec (fun i ↦ (b i).isLt)]
  refine encodeNatVec_congr fun i ↦ ?_
  simpa [Fin.val_add] using encodeNat_mod w ((a i).val + (b i).val)

/-- Single-iteration correctness and strict bandwidth bound of `mwuIterSteps`. -/
private theorem mwuIterSteps_spec {n m N k L T : ℕ} (hm : 0 < m)
    (S : Fin m → Finset (Fin n)) (hcov : AllCovered S)
    (hN : 2 ≤ N) (hn : n ≤ N) (hmN : m ≤ N) (hk : k ≤ m) (hL : L ≤ n)
    {ε : ℝ} (hε_pos : 0 < ε) (hε_le : ε ≤ 1 / 4) (hε_inv : 1 / ε < (N : ℝ) / 10)
    (hT : T ≤ mwuT N ε) {t : ℕ} (ht : t + 1 ≤ T) :
    let bs := mwuBits m N T
    let st := mwuIter S k L N ε t
    let st' := mwuIter S k L N ε (t + 1)
    let mem0 : Fin m → List Bool := fun u ↦ encodeMWUMem bs (S u) (freq S) st
    let memF : Fin m → List Bool := fun u ↦ encodeMWUMem bs (S u) (freq S) st'
    runSteps (mwuIterSteps n m k L N ε bs) mem0 = PMF.pure memF ∧
    WithinStrictBandwidth (mwuBandwidth n m N T) (mwuIterSteps n m k L N ε bs) mem0 := by
  intro bs st st' mem0 memF
  let stLen := mwuStateLen n m bs
  let outLen := 1 + n + m
  let B := mwuBandwidth n m N T
  have hB_def : B = stLen + max (m * bs.wB) (outLen + max (n * bs.fB) (1 + n * (bs.eB + 1))) := rfl
  obtain ⟨hf_lt, he_lt, hx_lt, hz_lt, hq_lt⟩ :=
    mwuBits_valid S hcov hN hn hmN hk hL hε_pos hε_le hε_inv hT (Nat.le_of_succ_le ht)
  obtain ⟨_, he'_lt, hx'_lt, hz'_lt, _⟩ :=
    mwuBits_valid S hcov hN hn hmN hk hL hε_pos hε_le hε_inv hT ht
  have hdec0 : ∀ u, decodeMWUMem n m bs (mem0 u) = (S u, freq S, st) := fun u ↦
    decodeMWUMem_encodeMWUMem hf_lt he_lt hx_lt hz_lt
  have hlen0 : ∀ u, (mem0 u).length = stLen := fun u ↦ length_encodeMWUMem bs (S u) (freq S) st
  -- Step 1: mwuOracleGatherRound
  let outOpt := oracleEval S k L N (mwuWeight S ε st.eCum)
  let outBits := if st.alive then encodeOracleOut outOpt else List.replicate outLen false
  have houtLen : outBits.length = outLen := by
    dsimp only [outBits]
    split_ifs <;> simp [outLen]
  let mem1 : Fin m → List Bool := fun v ↦
    mem0 v ++ (if v.val = 0 then outBits else List.replicate outLen false)
  have hstep1 : (mwuOracleGatherRound n m k L N ε bs).step mem0 = PMF.pure mem1 := by
    unfold mwuOracleGatherRound
    rw [MPCRound.step_det]
    congr 1
    funext v
    by_cases hv : v.val = 0
    · simp only [hv, ↓reduceIte, hdec0, mem1]
      congr 1
      by_cases hal : st.alive
      · simp only [hal, ↓reduceIte, outBits]
        congr 1
        have hqvec : (fun u : Fin m ↦
            decodeNat (encodeNat bs.wB (∑ i ∈ S u, pHatNatOfFreq (freq S)
              (mwuWeightOfFreq (freq S) ε st.eCum) (truncBits N) i))) =
            qHatNat S (mwuWeight S ε st.eCum) (truncBits N) := by
          funext u
          have hqeq : (∑ i ∈ S u, pHatNatOfFreq (freq S)
              (mwuWeightOfFreq (freq S) ε st.eCum) (truncBits N) i) =
              qHatNat S (mwuWeight S ε st.eCum) (truncBits N) u := rfl
          rw [hqeq, decodeNat_encodeNat (hq_lt hal u)]
        rw [hqvec]
        dsimp only [mwuLocalOracle, outOpt]
        rw [oracleEval_eq_ite]
        rfl
      · have halF : st.alive = false := Bool.eq_false_iff.mpr hal
        simp [halF, outBits, outLen]
    · simp only [hv, ↓reduceIte, mem1, outLen]
  have hbw1 : WithinStrictBandwidth B [mwuOracleGatherRound n m k L N ε bs] mem0 := by
    unfold mwuOracleGatherRound
    refine withinStrictBandwidth_det_singleton _ _ mem0 ?_ ?_ ?_ ?_
    · intro u; rw [hlen0 u]; omega
    · intro u
      have hterm : ∀ v : Fin m,
          (if v.val = 0 then
            let dec := decodeMWUMem n m bs (mem0 u)
            if dec.2.2.alive then
              encodeNat bs.wB (∑ i ∈ dec.1,
                pHatNatOfFreq dec.2.1 (mwuWeightOfFreq dec.2.1 ε dec.2.2.eCum) (truncBits N) i)
            else List.replicate bs.wB false
          else []).length = if v.val = 0 then bs.wB else 0 := by
        intro v
        simp only [hdec0 u]
        split_ifs <;> simp
      simp_rw [hterm]
      let z0 : Fin m := ⟨0, hm⟩
      have h0 : ∑ v : Fin m, (if v.val = 0 then bs.wB else 0) = bs.wB := by
        rw [Finset.sum_eq_single z0]
        · simp [z0]
        · intro v _ hne; have : v.val ≠ 0 := fun h ↦ hne (Fin.ext h); simp [this]
        · intro h; exact absurd (Finset.mem_univ z0) h
      rw [h0]
      have h1m : bs.wB ≤ m * bs.wB := Nat.le_mul_of_pos_left bs.wB hm
      have hmax : bs.wB ≤ max (m * bs.wB) (outLen + max (n * bs.fB) (1 + n * (bs.eB + 1))) :=
        h1m.trans (le_max_left _ _)
      omega
    · intro v
      by_cases hv : v.val = 0
      · have hterm : ∀ u : Fin m,
            (if v.val = 0 then
              let dec := decodeMWUMem n m bs (mem0 u)
              if dec.2.2.alive then
                encodeNat bs.wB (∑ i ∈ dec.1,
                  pHatNatOfFreq dec.2.1 (mwuWeightOfFreq dec.2.1 ε dec.2.2.eCum) (truncBits N) i)
              else List.replicate bs.wB false
            else []).length = bs.wB := by
          intro u
          simp only [hv, ↓reduceIte, hdec0 u]
          split_ifs <;> simp
        simp_rw [hterm]
        rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul]
        have hmax : m * bs.wB ≤ max (m * bs.wB) (outLen + max (n * bs.fB) (1 + n * (bs.eB + 1))) :=
          le_max_left _ _
        omega
      · simp [hv]
    · intro v
      have hfun : (fun w ↦ (if w.val = 0 then
          let dec := decodeMWUMem n m bs (mem0 w)
          let qVec : Fin m → ℕ := fun u ↦ decodeNat (if w.val = 0 then
            let d := decodeMWUMem n m bs (mem0 u)
            if d.2.2.alive then
              encodeNat bs.wB (∑ i ∈ d.1,
                pHatNatOfFreq d.2.1 (mwuWeightOfFreq d.2.1 ε d.2.2.eCum) (truncBits N) i)
            else List.replicate bs.wB false else [])
          mem0 w ++ (if dec.2.2.alive then
            encodeOracleOut (mwuLocalOracle n m k L N ε dec.2.1 dec.2.2.eCum qVec)
            else List.replicate (1 + n + m) false)
        else mem0 w ++ List.replicate (1 + n + m) false)) = mem1 := by
        have h := hstep1
        unfold mwuOracleGatherRound at h
        rw [MPCRound.step_det] at h
        exact pmf_pure_inj h
      have hv' := congrFun hfun v
      dsimp only at hv'
      rw [hv']
      have hlen1 : (mem1 v).length = stLen + outLen := by
        simp only [mem1, List.length_append, hlen0 v]
        split_ifs <;> simp [houtLen]
      have hmax : outLen ≤ max (m * bs.wB) (outLen + max (n * bs.fB) (1 + n * (bs.eB + 1))) :=
        le_trans (Nat.le_add_right _ _) (le_max_right _ _)
      rw [hlen1]; omega
  -- Step 2: broadcast outBits while carrying mem0
  let scr1 : Fin m → List Bool := fun v ↦ if v.val = 0 then outBits else List.replicate outLen false
  have hscr1_len : ∀ u, (scr1 u).length ≤ B - stLen := by
    intro u
    have hle : outLen ≤ B - stLen := by
      have : outLen ≤ max (m * bs.wB) (outLen + max (n * bs.fB) (1 + n * (bs.eB + 1))) :=
        le_trans (Nat.le_add_right _ _) (le_max_right _ _)
      omega
    dsimp only [scr1]; split_ifs <;> simp [houtLen, hle]
  obtain ⟨hrun2_scr, hbw2_scr⟩ := broadcastTreeSteps_spec hm outBits scr1 (by simp [scr1]) hscr1_len
  let mem2 : Fin m → List Bool := fun u ↦ mem0 u ++ outBits
  have hrun2 : runSteps (carryStateSteps stLen (broadcastTreeSteps m)) mem1 = PMF.pure mem2 := by
    change runSteps (carryStateSteps stLen (broadcastTreeSteps m)) (fun u ↦ mem0 u ++ scr1 u) = _
    rw [runSteps_carryStateSteps _ mem0 scr1 hlen0, hrun2_scr]
    simp [PMF.map, PMF.pure_bind, Function.comp_apply, mem2]
  have hbw2 : WithinStrictBandwidth B (carryStateSteps stLen (broadcastTreeSteps m)) mem1 := by
    have hB_eq : stLen + (B - stLen) = B := by omega
    rw [← hB_eq]
    exact withinStrictBandwidth_carryStateSteps _ mem0 scr1 hlen0 hbw2_scr
  -- Step 3: mwuPrepareYRound
  let yFun : Fin m → Fin n → ℕ := fun u i ↦
    if st.alive then
      match outOpt with
      | some (_, Z) => if u ∈ Z ∧ i ∈ S u then 1 else 0
      | none => 0
    else 0
  let mem3 : Fin m → List Bool := fun u ↦ mem2 u ++ encodeNatVec bs.fB (yFun u)
  have hstep3 : (mwuPrepareYRound n m bs).step mem2 = PMF.pure mem3 := by
    unfold mwuPrepareYRound
    rw [step_localComputeRound]
    congr 1
    funext u
    simp only [mem2, mem3]
    rw [List.take_left' (hlen0 u), List.drop_left' (hlen0 u), hdec0 u]
    congr 1
    congr 1
    funext i
    dsimp only [yFun]
    by_cases hal : st.alive
    · simp only [hal, ↓reduceIte, outBits, decodeOracleOut_encodeOracleOut]
      cases outOpt <;> rfl
    · simp [hal]
  have hbw3 : WithinStrictBandwidth B [mwuPrepareYRound n m bs] mem2 := by
    unfold mwuPrepareYRound
    refine withinStrictBandwidth_localComputeRound _ mem2 ?_ ?_
    · intro u
      have : (mem2 u).length = stLen + outLen := by simp [mem2, hlen0 u, houtLen]
      rw [this]
      have hmax : outLen ≤ max (m * bs.wB) (outLen + max (n * bs.fB) (1 + n * (bs.eB + 1))) :=
        le_trans (Nat.le_add_right _ _) (le_max_right _ _)
      omega
    · intro u
      have hlen3 : (mem3 u).length = stLen + outLen + n * bs.fB := by
        simp only [mem3, mem2, List.length_append, hlen0 u, houtLen, length_encodeNatVec]
      have hmax : outLen + n * bs.fB ≤
          max (m * bs.wB) (outLen + max (n * bs.fB) (1 + n * (bs.eB + 1))) :=
        le_trans (Nat.add_le_add_left (le_max_left _ _) outLen) (le_max_right _ _)
      have hle : (mem3 u).length ≤ B := by omega
      have h3' := hstep3
      unfold mwuPrepareYRound at h3'
      rw [step_localComputeRound] at h3'
      have heq := congrFun (pmf_pure_inj h3') u
      rw [heq]
      exact hle
  -- Step 4: convergeCastSteps summing yFun into W on machine 0
  have hpos2f : 0 < 2 ^ bs.fB := Nat.two_pow_pos bs.fB
  have hnz2f : NeZero (2 ^ bs.fB) := ⟨ne_of_gt hpos2f⟩
  let encF : (Fin n → Fin (2 ^ bs.fB)) → List Bool := fun v ↦ encodeNatVec bs.fB (fun i ↦ (v i).val)
  have h1lt : 1 < 2 ^ bs.fB := by
    have h1 : m + 1 ≤ 2 ^ Nat.clog 2 (m + 1) := Nat.le_pow_clog (by decide) (m + 1)
    have h2 : 2 ^ Nat.clog 2 (m + 1) ≤ 2 ^ bs.fB :=
      Nat.pow_le_pow_right (by decide) (Nat.le_succ _)
    omega
  let vals : Fin m → (Fin n → Fin (2 ^ bs.fB)) := fun u i ↦
    ⟨yFun u i, by
      dsimp only [yFun]
      split_ifs
      · cases outOpt with
        | none => exact hpos2f
        | some p => dsimp only; split_ifs <;> omega
      · exact hpos2f⟩
  have hcomb : ∀ a b : Fin n → Fin (2 ^ bs.fB),
      addNatVecCombine n bs.fB (encF a) (encF b) = encF (a + b) :=
    fun a b ↦ addNatVecCombine_hom a b
  have hscr3_eq : (fun u ↦ encodeNatVec bs.fB (yFun u)) = fun u ↦ encF (vals u) := by
    funext u; rfl
  obtain ⟨scr4, hrun4_scr, hscr4_0, hbw4_scr⟩ :=
    convergeCastSteps_spec (B := n * bs.fB) hm encF (addNatVecCombine n bs.fB) vals hcomb
      (fun a ↦ by simp [encF])
  have hlen2 : ∀ u, (mem2 u).length = stLen + outLen := fun u ↦ by simp [mem2, hlen0 u, houtLen]
  let mem4 : Fin m → List Bool := fun u ↦ mem2 u ++ scr4 u
  have hrun4 :
      runSteps (carryStateSteps (stLen + outLen) (convergeCastSteps m (addNatVecCombine n bs.fB)))
        mem3 = PMF.pure mem4 := by
    change runSteps (carryStateSteps (stLen + outLen) _) (fun u ↦ mem2 u ++ encF (vals u)) = _
    rw [runSteps_carryStateSteps _ mem2 (fun u ↦ encF (vals u)) hlen2, hrun4_scr]
    simp [PMF.map, PMF.pure_bind, Function.comp_apply, mem4]
  have hbw4 : WithinStrictBandwidth B
      (carryStateSteps (stLen + outLen) (convergeCastSteps m (addNatVecCombine n bs.fB))) mem3 := by
    have hle : stLen + outLen + n * bs.fB ≤ B := by
      have hmax : outLen + n * bs.fB ≤
          max (m * bs.wB) (outLen + max (n * bs.fB) (1 + n * (bs.eB + 1))) :=
        le_trans (Nat.add_le_add_left (le_max_left _ _) outLen) (le_max_right _ _)
      omega
    exact withinStrictBandwidth_mono hle
      (withinStrictBandwidth_carryStateSteps _ mem2 (fun u ↦ encF (vals u)) hlen2 hbw4_scr)
  -- Identify W at machine 0
  have hW0 : decodeNatVec n bs.fB (scr4 ⟨0, hm⟩) = fun i ↦ ∑ u : Fin m, yFun u i := by
    rw [hscr4_0]
    simp only [encF]
    rw [decodeNatVec_encodeNatVec (fun i ↦ ((∑ u : Fin m, vals u) i).isLt)]
    funext i
    have hval : (∑ u : Fin m, vals u i).val = (∑ u : Fin m, (vals u i).val) % 2 ^ bs.fB := by
      have : ∀ s : Finset (Fin m),
          (∑ u ∈ s, vals u i).val = (∑ u ∈ s, (vals u i).val) % 2 ^ bs.fB := by
        intro s; classical
        induction s using Finset.induction with
        | empty => simp
        | insert a s ha ih =>
          rw [Finset.sum_insert ha, Finset.sum_insert ha, Fin.val_add, ih, Nat.add_mod_mod]
      exact this Finset.univ
    rw [Finset.sum_apply, hval]
    have hsum_le : ∑ u : Fin m, (vals u i).val ≤ m := by
      calc
        ∑ u : Fin m, (vals u i).val ≤ ∑ _u : Fin m, 1 := by
          refine Finset.sum_le_sum fun u _ ↦ ?_
          dsimp only [vals, yFun]
          split_ifs
          · cases outOpt with
            | none => exact Nat.zero_le 1
            | some p => dsimp only; split_ifs <;> omega
          · exact Nat.zero_le 1
        _ = m := by simp
    have hm_lt : m < 2 ^ bs.fB := by
      have h1 : m + 1 ≤ 2 ^ Nat.clog 2 (m + 1) := Nat.le_pow_clog (by decide) (m + 1)
      have h2 : 2 ^ Nat.clog 2 (m + 1) ≤ 2 ^ bs.fB :=
        Nat.pow_le_pow_right (by decide) (Nat.le_succ _)
      omega
    exact Nat.mod_eq_of_lt (lt_of_le_of_lt hsum_le hm_lt)
  -- Step 5: mwuComputeECumRound
  let updBits : List Bool := st'.alive :: encodeIntVec bs.eB st'.eCum
  have hupdLen : updBits.length = 1 + n * (bs.eB + 1) := by
    simp only [updBits, List.length_cons, length_encodeIntVec]; omega
  let scr5 : Fin m → List Bool := fun v ↦
    if v.val = 0 then updBits else List.replicate (1 + n * (bs.eB + 1)) false
  let mem5 : Fin m → List Bool := fun v ↦ mem2 v ++ scr5 v
  have hstep5 : (mwuComputeECumRound n m bs).step mem4 = PMF.pure mem5 := by
    unfold mwuComputeECumRound
    rw [step_localComputeRound]
    congr 1
    funext v
    simp only [mem4, mem5, scr5]
    rw [List.take_left' (hlen2 v)]
    by_cases hv : v.val = 0
    · simp only [hv, ↓reduceIte]
      have hv0 : v = ⟨0, hm⟩ := Fin.ext hv
      rw [List.drop_left' (hlen2 v), hv0, hW0]
      have htake_st : (mem2 ⟨0, hm⟩ ++ scr4 ⟨0, hm⟩).take stLen = mem0 ⟨0, hm⟩ := by
        simp only [mem2, List.append_assoc]
        exact List.take_left' (hlen0 ⟨0, hm⟩)
      have hdrop_out : ((mem2 ⟨0, hm⟩ ++ scr4 ⟨0, hm⟩).drop stLen).take outLen = outBits := by
        simp only [mem2, List.append_assoc]
        rw [List.drop_left' (hlen0 ⟨0, hm⟩), List.take_left' houtLen]
      rw [htake_st, hdrop_out, hdec0 ⟨0, hm⟩]
      congr 1
      change _ = (mwuStep S k L N ε st).alive :: encodeIntVec bs.eB (mwuStep S k L N ε st).eCum
      by_cases hal : st.alive
      · simp only [hal, Bool.not_true, Bool.false_eq_true, ↓reduceIte, outBits,
          decodeOracleOut_encodeOracleOut]
        cases hor : outOpt with
        | none =>
          have hnone : oracleEval S k L N (mwuWeight S ε st.eCum) = none := hor
          rw [mwuStep_of_none S k L N ε st hal hnone]
        | some p =>
          rcases p with ⟨X, Z⟩
          have hsome : oracleEval S k L N (mwuWeight S ε st.eCum) = some (X, Z) := hor
          rw [mwuStep_of_some S k L N ε st hal hsome]
          dsimp only
          congr 2
          funext i
          have hW_eq : ∑ u : Fin m, yFun u i = (Z.filter (fun j ↦ i ∈ S j)).card := by
            simp only [yFun, hal, ↓reduceIte, hor]
            rw [Finset.sum_boole, Nat.cast_id]
            congr 1; ext j
            simp [and_comm]
          rw [hW_eq]
      · have halF : st.alive = false := Bool.eq_false_iff.mpr hal
        rw [mwuStep_of_not_alive S k L N ε st halF]
        simp only [halF, Bool.not_false, ↓reduceIte]
    · simp only [hv, ↓reduceIte]
  have hscr4_len : ∀ u, (scr4 u).length ≤ n * bs.fB :=
    final_length_le_of_withinStrictBandwidth hbw4_scr (by rw [hrun4_scr]; simp)
  have hbw5 : WithinStrictBandwidth B [mwuComputeECumRound n m bs] mem4 := by
    unfold mwuComputeECumRound
    refine withinStrictBandwidth_localComputeRound _ mem4 ?_ ?_
    · intro u
      have hle : (mem4 u).length ≤ stLen + outLen + n * bs.fB := by
        simp only [mem4, List.length_append, hlen2 u]
        exact Nat.add_le_add_left (hscr4_len u) _
      have hmax : outLen + n * bs.fB ≤
          max (m * bs.wB) (outLen + max (n * bs.fB) (1 + n * (bs.eB + 1))) :=
        le_trans (Nat.add_le_add_left (le_max_left _ _) outLen) (le_max_right _ _)
      omega
    · intro u
      have hlen5 : (mem5 u).length = stLen + outLen + (1 + n * (bs.eB + 1)) := by
        simp only [mem5, scr5, List.length_append, hlen2 u]
        split_ifs <;> simp [hupdLen]
      have hmax : outLen + (1 + n * (bs.eB + 1)) ≤
          max (m * bs.wB) (outLen + max (n * bs.fB) (1 + n * (bs.eB + 1))) :=
        le_trans (Nat.add_le_add_left (le_max_right _ _) outLen) (le_max_right _ _)
      have hle : (mem5 u).length ≤ B := by omega
      have h5' := hstep5
      unfold mwuComputeECumRound at h5'
      rw [step_localComputeRound] at h5'
      have heq := congrFun (pmf_pure_inj h5') u
      rw [heq]; exact hle
  -- Step 6: broadcast updBits while carrying mem2
  have hscr5_len : ∀ u, (scr5 u).length ≤ 1 + n * (bs.eB + 1) := fun u ↦ by
    dsimp only [scr5]; split_ifs <;> simp [hupdLen]
  obtain ⟨hrun6_scr, hbw6_scr⟩ :=
    broadcastTreeSteps_spec hm updBits scr5 (by simp [scr5]) hscr5_len
  let mem6 : Fin m → List Bool := fun u ↦ mem2 u ++ updBits
  have hrun6 : runSteps (carryStateSteps (stLen + outLen) (broadcastTreeSteps m)) mem5 =
      PMF.pure mem6 := by
    change runSteps (carryStateSteps (stLen + outLen) _) (fun u ↦ mem2 u ++ scr5 u) = _
    rw [runSteps_carryStateSteps _ mem2 scr5 hlen2, hrun6_scr]
    simp [PMF.map, PMF.pure_bind, Function.comp_apply, mem6]
  have hbw6 : WithinStrictBandwidth B
      (carryStateSteps (stLen + outLen) (broadcastTreeSteps m)) mem5 := by
    have hle : stLen + outLen + (1 + n * (bs.eB + 1)) ≤ B := by
      have hmax : outLen + (1 + n * (bs.eB + 1)) ≤
          max (m * bs.wB) (outLen + max (n * bs.fB) (1 + n * (bs.eB + 1))) :=
        le_trans (Nat.add_le_add_left (le_max_right _ _) outLen) (le_max_right _ _)
      omega
    exact withinStrictBandwidth_mono hle
      (withinStrictBandwidth_carryStateSteps _ mem2 scr5 hlen2 hbw6_scr)
  -- Step 7: mwuUpdateStateRound
  have hstep7 : (mwuUpdateStateRound n m bs).step mem6 = PMF.pure memF := by
    unfold mwuUpdateStateRound
    rw [step_localComputeRound]
    congr 1
    funext u
    have htake_st : (mem6 u).take stLen = mem0 u := by
      simp only [mem6, mem2, List.append_assoc]
      exact List.take_left' (hlen0 u)
    have hdrop_out : ((mem6 u).drop stLen).take outLen = outBits := by
      simp only [mem6, mem2, List.append_assoc]
      rw [List.drop_left' (hlen0 u), List.take_left' houtLen]
    have hdrop_upd : (mem6 u).drop (stLen + outLen) = updBits := by
      simp only [mem6]
      exact List.drop_left' (hlen2 u)
    have he'_lt' : ∀ i, (st'.eCum i).natAbs < 2 ^ bs.eB := he'_lt
    dsimp only
    rw [htake_st, hdrop_out, hdrop_upd, hdec0 u]
    simp only [updBits, List.headD_cons, List.drop_succ_cons, List.drop_zero,
      decodeIntVec_encodeIntVec he'_lt']
    congr 1
    change _ = mwuStep S k L N ε st
    by_cases hal : st.alive
    · simp only [hal, Bool.not_true, Bool.false_eq_true, ↓reduceIte, outBits,
        decodeOracleOut_encodeOracleOut]
      cases hor : outOpt with
      | none =>
        have hnone : oracleEval S k L N (mwuWeight S ε st.eCum) = none := hor
        rw [mwuStep_of_none S k L N ε st hal hnone]
      | some p =>
        rcases p with ⟨X, Z⟩
        have hsome : oracleEval S k L N (mwuWeight S ε st.eCum) = some (X, Z) := hor
        have hst'_eq : st' = MWUState.mk true
            (fun i ↦ st.eCum i + ((freq S i : ℤ) - (if i ∈ X then 1 else 0) -
              ((Z.filter (fun j ↦ i ∈ S j)).card : ℤ)))
            (fun i ↦ st.xSum i + if i ∈ X then 1 else 0)
            (fun j ↦ st.zSum j + if j ∈ Z then 1 else 0) :=
          mwuStep_of_some S k L N ε st hal hsome
        rw [mwuStep_of_some S k L N ε st hal hsome, hst'_eq]
    · have halF : st.alive = false := Bool.eq_false_iff.mpr hal
      rw [mwuStep_of_not_alive S k L N ε st halF]
      simp only [halF, Bool.not_false, ↓reduceIte]
  have hbw7 : WithinStrictBandwidth B [mwuUpdateStateRound n m bs] mem6 := by
    unfold mwuUpdateStateRound
    refine withinStrictBandwidth_localComputeRound _ mem6 ?_ ?_
    · intro u
      have hlen6 : (mem6 u).length = stLen + outLen + (1 + n * (bs.eB + 1)) := by
        simp [mem6, hlen2 u, hupdLen]
      have hmax : outLen + (1 + n * (bs.eB + 1)) ≤
          max (m * bs.wB) (outLen + max (n * bs.fB) (1 + n * (bs.eB + 1))) :=
        le_trans (Nat.add_le_add_left (le_max_right _ _) outLen) (le_max_right _ _)
      omega
    · intro u
      have h7' := hstep7
      unfold mwuUpdateStateRound at h7'
      rw [step_localComputeRound] at h7'
      have heq := congrFun (pmf_pure_inj h7') u
      rw [heq]
      have hlenF : (memF u).length = stLen := length_encodeMWUMem bs (S u) (freq S) st'
      omega
  -- Chain all 7 sub-phases
  have hrun1 : runSteps [mwuOracleGatherRound n m k L N ε bs] mem0 = PMF.pure mem1 := by
    rw [runSteps_cons, hstep1, PMF.pure_bind, runSteps_nil]
  have hrun3 : runSteps [mwuPrepareYRound n m bs] mem2 = PMF.pure mem3 := by
    rw [runSteps_cons, hstep3, PMF.pure_bind, runSteps_nil]
  have hrun5 : runSteps [mwuComputeECumRound n m bs] mem4 = PMF.pure mem5 := by
    rw [runSteps_cons, hstep5, PMF.pure_bind, runSteps_nil]
  have hrun7 : runSteps [mwuUpdateStateRound n m bs] mem6 = PMF.pure memF := by
    rw [runSteps_cons, hstep7, PMF.pure_bind, runSteps_nil]
  have hsupp_eq : ∀ {x y : Fin m → List Bool}, y ∈ (PMF.pure x).support → y = x := by
    intro x y hy; rwa [PMF.support_pure, Set.mem_singleton_iff] at hy
  refine ⟨?_, ?_⟩
  · unfold mwuIterSteps
    rw [runSteps_append, runSteps_append, runSteps_append, runSteps_append, runSteps_append,
      runSteps_append, hrun1, PMF.pure_bind, hrun2, PMF.pure_bind, hrun3, PMF.pure_bind,
      hrun4, PMF.pure_bind, hrun5, PMF.pure_bind, hrun6, PMF.pure_bind, hrun7]
  · unfold mwuIterSteps
    have hbw12 : WithinStrictBandwidth B
        ([mwuOracleGatherRound n m k L N ε bs] ++
          carryStateSteps stLen (broadcastTreeSteps m)) mem0 :=
      withinStrictBandwidth_append hbw1 fun m' hm' ↦ by
        have hmeq : m' = mem1 := hsupp_eq (by rwa [hrun1] at hm')
        subst hmeq; exact hbw2
    have hrun12 : runSteps ([mwuOracleGatherRound n m k L N ε bs] ++
        carryStateSteps stLen (broadcastTreeSteps m)) mem0 = PMF.pure mem2 := by
      rw [runSteps_append, hrun1, PMF.pure_bind, hrun2]
    have hbw123 : WithinStrictBandwidth B
        ([mwuOracleGatherRound n m k L N ε bs] ++
          carryStateSteps stLen (broadcastTreeSteps m) ++ [mwuPrepareYRound n m bs]) mem0 :=
      withinStrictBandwidth_append hbw12 fun m' hm' ↦ by
        have hmeq : m' = mem2 := hsupp_eq (by rwa [hrun12] at hm')
        subst hmeq; exact hbw3
    have hrun123 : runSteps ([mwuOracleGatherRound n m k L N ε bs] ++
        carryStateSteps stLen (broadcastTreeSteps m) ++ [mwuPrepareYRound n m bs]) mem0 =
        PMF.pure mem3 := by
      rw [runSteps_append, hrun12, PMF.pure_bind, hrun3]
    have hbw1234 : WithinStrictBandwidth B
        ([mwuOracleGatherRound n m k L N ε bs] ++
          carryStateSteps stLen (broadcastTreeSteps m) ++ [mwuPrepareYRound n m bs] ++
          carryStateSteps (stLen + outLen)
            (convergeCastSteps m (addNatVecCombine n bs.fB))) mem0 :=
      withinStrictBandwidth_append hbw123 fun m' hm' ↦ by
        have hmeq : m' = mem3 := hsupp_eq (by rwa [hrun123] at hm')
        subst hmeq; exact hbw4
    have hrun1234 : runSteps ([mwuOracleGatherRound n m k L N ε bs] ++
        carryStateSteps stLen (broadcastTreeSteps m) ++ [mwuPrepareYRound n m bs] ++
        carryStateSteps (stLen + outLen)
          (convergeCastSteps m (addNatVecCombine n bs.fB))) mem0 = PMF.pure mem4 := by
      rw [runSteps_append, hrun123, PMF.pure_bind, hrun4]
    have hbw12345 : WithinStrictBandwidth B
        ([mwuOracleGatherRound n m k L N ε bs] ++
          carryStateSteps stLen (broadcastTreeSteps m) ++ [mwuPrepareYRound n m bs] ++
          carryStateSteps (stLen + outLen) (convergeCastSteps m (addNatVecCombine n bs.fB)) ++
          [mwuComputeECumRound n m bs]) mem0 :=
      withinStrictBandwidth_append hbw1234 fun m' hm' ↦ by
        have hmeq : m' = mem4 := hsupp_eq (by rwa [hrun1234] at hm')
        subst hmeq; exact hbw5
    have hrun12345 : runSteps ([mwuOracleGatherRound n m k L N ε bs] ++
        carryStateSteps stLen (broadcastTreeSteps m) ++ [mwuPrepareYRound n m bs] ++
        carryStateSteps (stLen + outLen) (convergeCastSteps m (addNatVecCombine n bs.fB)) ++
        [mwuComputeECumRound n m bs]) mem0 = PMF.pure mem5 := by
      rw [runSteps_append, hrun1234, PMF.pure_bind, hrun5]
    have hbw123456 : WithinStrictBandwidth B
        ([mwuOracleGatherRound n m k L N ε bs] ++
          carryStateSteps stLen (broadcastTreeSteps m) ++ [mwuPrepareYRound n m bs] ++
          carryStateSteps (stLen + outLen) (convergeCastSteps m (addNatVecCombine n bs.fB)) ++
          [mwuComputeECumRound n m bs] ++
          carryStateSteps (stLen + outLen) (broadcastTreeSteps m)) mem0 :=
      withinStrictBandwidth_append hbw12345 fun m' hm' ↦ by
        have hmeq : m' = mem5 := hsupp_eq (by rwa [hrun12345] at hm')
        subst hmeq; exact hbw6
    have hrun123456 : runSteps ([mwuOracleGatherRound n m k L N ε bs] ++
        carryStateSteps stLen (broadcastTreeSteps m) ++ [mwuPrepareYRound n m bs] ++
        carryStateSteps (stLen + outLen) (convergeCastSteps m (addNatVecCombine n bs.fB)) ++
        [mwuComputeECumRound n m bs] ++
        carryStateSteps (stLen + outLen) (broadcastTreeSteps m)) mem0 = PMF.pure mem6 := by
      rw [runSteps_append, hrun12345, PMF.pure_bind, hrun6]
    exact withinStrictBandwidth_append hbw123456 fun m' hm' ↦ by
      have hmeq : m' = mem6 := hsupp_eq (by rwa [hrun123456] at hm')
      subst hmeq; exact hbw7

/-- Exact multi-iteration `runSteps` and strict bandwidth invariant of `mwuProtocol`. -/
theorem mwuProtocol_runSteps {n m N k L : ℕ} (hm : 0 < m)
    (S : Fin m → Finset (Fin n)) (hcov : AllCovered S)
    (hN : 2 ≤ N) (hn : n ≤ N) (hmN : m ≤ N) (hk : k ≤ m) (hL : L ≤ n)
    {ε : ℝ} (hε_pos : 0 < ε) (hε_le : ε ≤ 1 / 4) (hε_inv : 1 / ε < (N : ℝ) / 10)
    {t : ℕ} (ht : t ≤ mwuT N ε) :
    let T := mwuT N ε
    let bs := mwuBits m N T
    runSteps (repeatSteps (mwuIterSteps n m k L N ε bs) t)
      (fun u ↦ encodeMWUMem bs (S u) (freq S) (mwuInitState n m)) =
      PMF.pure (fun u ↦ encodeMWUMem bs (S u) (freq S) (mwuIter S k L N ε t)) := by
  intro T bs
  induction t with
  | zero =>
    simp [repeatSteps, mwuIter_zero]
  | succ t ih =>
    have hrun_t := ih (Nat.le_of_succ_le ht)
    obtain ⟨hrun_step, _⟩ :=
      mwuIterSteps_spec hm S hcov hN hn hmN hk hL hε_pos hε_le hε_inv le_rfl ht
    simp only [repeatSteps, runSteps_append, hrun_t, PMF.pure_bind]
    exact hrun_step

/-- Lemma 5 (`main.tex:421-446`): `mwuProtocol` faithfully implements Algorithm 2 in
`T * (3 * Nat.clog 2 m + 4) = O(1/ε² · log N · log m)` rounds under `WithinStrictBandwidth`
with `mwuBandwidth n m N T = O(N log N)` bits per machine per round. -/
theorem lem_mwu_mpc {n m N k L : ℕ} (hm : 0 < m)
    (S : Fin m → Finset (Fin n)) (hcov : AllCovered S)
    (hN : 2 ≤ N) (hn : n ≤ N) (hmN : m ≤ N) (hk : k ≤ m) (hL : L ≤ n)
    {ε : ℝ} (hε_pos : 0 < ε) (hε_le : ε ≤ 1 / 4) (hε_inv : 1 / ε < (N : ℝ) / 10) :
    let T := mwuT N ε
    let proto := mwuProtocol n m k L N T ε
    let inp : Fin m → MWUInput n := fun j ↦ ⟨S j, freq S⟩
    proto.rounds = T * (3 * Nat.clog 2 m + 4) ∧
    proto.WithinStrictBandwidth (mwuBandwidth n m N T) inp ∧
    proto.run inp = PMF.pure (fun _ ↦ mwuOutput S k L N ε T) := by
  intro T proto inp
  let bs := mwuBits m N T
  have hiter : ∀ t ≤ T,
      runSteps (repeatSteps (mwuIterSteps n m k L N ε bs) t)
        (fun u ↦ encodeMWUMem bs (S u) (freq S) (mwuInitState n m)) =
        PMF.pure (fun u ↦ encodeMWUMem bs (S u) (freq S) (mwuIter S k L N ε t)) ∧
      WithinStrictBandwidth (mwuBandwidth n m N T)
        (repeatSteps (mwuIterSteps n m k L N ε bs) t)
        (fun u ↦ encodeMWUMem bs (S u) (freq S) (mwuInitState n m)) := by
    intro t
    induction t with
    | zero =>
      intro _
      refine ⟨by simp [repeatSteps, mwuIter_zero], fun u ↦ ?_⟩
      change (encodeMWUMem bs (S u) (freq S) (mwuInitState n m)).length ≤ mwuBandwidth n m N T
      rw [length_encodeMWUMem]
      unfold mwuBandwidth
      exact Nat.le_add_right _ _
    | succ t ih =>
      intro ht
      obtain ⟨hrun_t, hbw_t⟩ := ih (Nat.le_of_succ_le ht)
      obtain ⟨hrun_step, hbw_step⟩ :=
        mwuIterSteps_spec hm S hcov hN hn hmN hk hL hε_pos hε_le hε_inv le_rfl ht
      refine ⟨?_, ?_⟩
      · simp only [repeatSteps, runSteps_append, hrun_t, PMF.pure_bind]
        exact hrun_step
      · simp only [repeatSteps]
        refine withinStrictBandwidth_append hbw_t ?_
        intro m' hm'
        rw [hrun_t, PMF.support_pure, Set.mem_singleton_iff] at hm'
        subst hm'
        exact hbw_step
  obtain ⟨hrunT, hbwT⟩ := hiter T le_rfl
  obtain ⟨hf_lt, he_lt, hx_lt, hz_lt, _⟩ :=
    mwuBits_valid S hcov hN hn hmN hk hL hε_pos hε_le hε_inv le_rfl le_rfl
  refine ⟨?_, ?_, ?_⟩
  · rw [MPCProtocol.rounds_eq_length]; simp [proto, mwuProtocol]
  · exact hbwT
  · rw [MPCProtocol.run_eq_map]; dsimp only [proto, mwuProtocol]
    rw [hrunT]
    simp only [PMF.map, PMF.pure_bind, Function.comp_apply]
    congr 1
    funext u
    rw [decodeMWUMem_encodeMWUMem hf_lt he_lt hx_lt hz_lt]
    rfl


/-! ### Determinism and Monotonicity API for `repeatSteps` and `mwuIterSteps` -/

/-- `repeatSteps` preserves round-by-round determinism (`Subsingleton` coin types). -/
theorem repeatSteps_det {m : ℕ} {steps : List (MPCRound m)}
    (hdet : ∀ r ∈ steps, ∀ u, Subsingleton (r.Coin u)) (T : ℕ) :
    ∀ r ∈ repeatSteps steps T, ∀ u, Subsingleton (r.Coin u) := by
  induction T with
  | zero => intro r hr; simp [repeatSteps] at hr
  | succ t ih =>
    intro r hr u
    simp only [repeatSteps, List.mem_append] at hr
    rcases hr with h1 | h2
    · exact ih r h1 u
    · exact hdet r h2 u

/-- Every round of `mwuIterSteps` is structurally deterministic (`Subsingleton` coin type). -/
theorem mwuIterSteps_det (n m k L N : ℕ) (ε : ℝ) (bs : MWUBits) :
    ∀ r ∈ mwuIterSteps n m k L N ε bs, ∀ u, Subsingleton (r.Coin u) := by
  intro r hr u
  unfold mwuIterSteps at hr
  simp only [List.mem_append, List.mem_singleton] at hr
  rcases hr with (((((rfl | hbc1) | rfl) | hcc) | rfl) | hbc2) | rfl
  · exact MPCRound.det_subsingleton _ _ u
  · exact carryStateSteps_det _ (broadcastTreeSteps_det m) r hbc1 u
  · exact localComputeRound_det _ u
  · exact carryStateSteps_det _ (convergeCastSteps_det m _) r hcc u
  · exact localComputeRound_det _ u
  · exact carryStateSteps_det _ (broadcastTreeSteps_det m) r hbc2 u
  · exact localComputeRound_det _ u

/-- Bit width `eB` of `mwuBits m N T` is at least `Nat.clog 2 ((m + 1) * T + 1)`. -/
theorem mwuBits_eB_ge (m N T : ℕ) :
    Nat.clog 2 ((m + 1) * T + 1) ≤ (mwuBits m N T).eB := by
  simp only [mwuBits]; omega

/-- Encoded MWU memory length is bounded by `mwuBandwidth`. -/
theorem length_encodeMWUMem_le_mwuBandwidth {n m N T : ℕ} (s : Finset (Fin n))
    (freqs : Fin n → ℕ) (st : MWUState n m) :
    (encodeMWUMem (mwuBits m N T) s freqs st).length ≤ mwuBandwidth n m N T := by
  simp only [length_encodeMWUMem, mwuBandwidth]
  exact Nat.le_add_right _ _

/-- `mwuBandwidth` is monotone in universe size `n`. -/
theorem mwuBandwidth_mono_n {n₁ n₂ m N T : ℕ} (hn : n₁ ≤ n₂) :
    mwuBandwidth n₁ m N T ≤ mwuBandwidth n₂ m N T := by
  unfold mwuBandwidth mwuStateLen
  dsimp only
  have h1 := Nat.mul_le_mul_right (mwuBits m N T).fB hn
  have h2 := Nat.mul_le_mul_right ((mwuBits m N T).eB + 1) hn
  have h3 := Nat.mul_le_mul_right (mwuBits m N T).tB hn
  have hm1 : max (n₁ * (mwuBits m N T).fB) (1 + n₁ * ((mwuBits m N T).eB + 1)) ≤
      max (n₂ * (mwuBits m N T).fB) (1 + n₂ * ((mwuBits m N T).eB + 1)) :=
    max_le_max h1 (by omega)
  have hm2 : max (m * (mwuBits m N T).wB)
        (1 + n₁ + m + max (n₁ * (mwuBits m N T).fB) (1 + n₁ * ((mwuBits m N T).eB + 1))) ≤
      max (m * (mwuBits m N T).wB)
        (1 + n₂ + m + max (n₂ * (mwuBits m N T).fB) (1 + n₂ * ((mwuBits m N T).eB + 1))) :=
    max_le_max le_rfl (by omega)
  omega

end Papers.arxiv_2411_11277

end
