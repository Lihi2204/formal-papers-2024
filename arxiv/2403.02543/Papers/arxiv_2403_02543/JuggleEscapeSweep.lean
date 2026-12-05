module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Scott Aaronson, Sabee Grewal, Vishnu Iyer,
   Simon C. Marshall, Ronak Ramachandran, "PDQMA = DQMA = NEXP: QMA With Hidden Variables and
   Non-collapsing Measurements", arXiv:2403.02543, https://arxiv.org/abs/2403.02543. Original
   paper copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import CslibFrontier.Computability.Machines.Turing.MultiTape.PolyTime
public import Papers.arxiv_2403_02543.Juggle

import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.BitString
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.List
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.Binary
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.BinaryDiv
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.Order.BigOperators.GroupWithZero.Finset
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.List.GetD
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Phase-Agnostic Escape Sweep and Conflict-Decay Bound

Formalizes the full `(d, kPhase) ∈ Fin xLen × Fin 8` escape sweep `escapeSweep` over
`hashEscapeStep` subrounds and proves the exponential conflict-decay bound
`dqma_yConflict_stay_prob_le` used in `NEXP ⊆ DQMA`.

## Main definitions

* `Papers.arxiv_2403_02543.escapeSweep`: full `(d, kPhase) ∈ Fin xLen × Fin 8` sweep of
  `hashEscapeStep` subrounds.
* `Papers.arxiv_2403_02543.escapeSweepOffset`: exact checkpoint offset of subround `j` inside
  `escapeSweep`.

## Main results

* `Papers.arxiv_2403_02543.stateAt_escapeSweep_prefix`,
  `Papers.arxiv_2403_02543.stateAt_escapeSweep_self`: self-inverse restoration at every subround
  boundary.
* `Papers.arxiv_2403_02543.computableInPolyTime_escapeSweep`: polynomial-time uniform synthesis.
* `Papers.arxiv_2403_02543.dqma_yConflict_stay_prob_le`: exponential decay of the probability that
  a hidden variable remains at a suboptimal `y`-value across `K` repetitions of `escapeSweep`.
-/

public section

namespace Papers.arxiv_2403_02543

open Cslib Cslib.Quantum Cslib.Quantum.GateCode Cslib.BitString
open Turing.MultiTapeTM ComputableInPolyTime Matrix Finset Real
open scoped BigOperators

/-- Full phase-agnostic escape sweep enumerating all `8 * xLen` pairs
`(d, kPhase) ∈ Fin xLen × Fin 8` on `[xStart, xStart + xLen)` with hash output width `xLen + 1`. -/
@[expose] def escapeSweep (hashGen : List Bool → List GateCode)
    (xStart xLen ancStart : ℕ) : List DQPGate :=
  ((List.range (8 * xLen)).map fun idx =>
    hashEscapeStep hashGen xStart xLen (xLen + 1) ancStart (idx / 8) (idx % 8)).flatten

/-- Start offset of subround `j` (`0 ≤ j ≤ 8 * xLen`) inside `escapeSweep`. -/
@[expose] def escapeSweepOffset (hashGen : List Bool → List GateCode)
    (xStart xLen ancStart j : ℕ) : ℕ :=
  ((List.range j).map fun idx =>
    (hashEscapeStep hashGen xStart xLen (xLen + 1) ancStart (idx / 8) (idx % 8)).length).sum

theorem escapeSweepOffset_eq (hashGen : List Bool → List GateCode)
    (xStart xLen ancStart j : ℕ) :
    escapeSweepOffset hashGen xStart xLen ancStart j =
      ((List.range j).map fun idx =>
        (hashEscapeStep hashGen xStart xLen (xLen + 1) ancStart (idx / 8) (idx % 8)).length).sum :=
  rfl

theorem escapeSweepOffset_zero (hashGen : List Bool → List GateCode) (xStart xLen ancStart : ℕ) :
    escapeSweepOffset hashGen xStart xLen ancStart 0 = 0 := rfl

theorem escapeSweepOffset_succ (hashGen : List Bool → List GateCode)
    (xStart xLen ancStart j : ℕ) :
    escapeSweepOffset hashGen xStart xLen ancStart (j + 1) =
      escapeSweepOffset hashGen xStart xLen ancStart j +
        (hashEscapeStep hashGen xStart xLen (xLen + 1) ancStart (j / 8) (j % 8)).length := by
  simp [escapeSweepOffset, List.range_succ]

theorem escapeSweepOffset_end (hashGen : List Bool → List GateCode) (xStart xLen ancStart : ℕ) :
    escapeSweepOffset hashGen xStart xLen ancStart (8 * xLen) =
      (escapeSweep hashGen xStart xLen ancStart).length := by
  simp [escapeSweepOffset, escapeSweep, List.length_flatten, Function.comp_def]

theorem wellFormed_escapeSweep {hashOutStart : ℕ → ℕ} {hashGen : List Bool → List GateCode}
    (hOS_ge : ∀ n, hashInLen n + n + 1 ≤ hashOutStart n)
    (hcls : ∀ x W, hashOutStart x.length + x.length ≤ W → IsClassical W (hashGen x))
    {m xStart xLen ancStart : ℕ}
    (hdisj : xStart + xLen ≤ ancStart)
    (hanc : ancStart + (hashOutStart (xLen + (xLen + 1)) + (xLen + (xLen + 1))) ≤ m) :
    ∀ g ∈ escapeSweep hashGen xStart xLen ancStart, g.WellFormed m := by
  intro g hg
  simp only [escapeSweep, List.mem_flatten, List.mem_map, List.mem_range] at hg
  obtain ⟨_, ⟨idx, hidx, rfl⟩, hgm⟩ := hg
  exact wellFormed_hashEscapeStep hOS_ge hcls (by omega : idx / 8 < xLen) hdisj hanc g hgm

theorem isMatrixBlock_escapeSweep_of_invariant {hashOutStart : ℕ → ℕ}
    {hashGen : List Bool → List GateCode}
    (hOS_ge : ∀ n, hashInLen n + n + 1 ≤ hashOutStart n)
    (hcls : ∀ x W, hashOutStart x.length + x.length ≤ W → IsClassical W (hashGen x))
    {m xStart xLen ancStart : ℕ}
    (hdisj : xStart + xLen ≤ ancStart)
    (hanc : ancStart + (hashOutStart (xLen + (xLen + 1)) + (xLen + (xLen + 1))) ≤ m)
    {B : Set (Fin (2 ^ m))}
    (hB : ∀ (t : Fin m), ((xStart ≤ t.val ∧ t.val < xStart + xLen) ∨ ancStart ≤ t.val) →
      ∀ z : Fin m → Bool, BitString.equivFin m z ∈ B ↔
        BitString.equivFin m (Function.update z t (!z t)) ∈ B) :
    ∀ g ∈ escapeSweep hashGen xStart xLen ancStart,
      IsMatrixBlock (g.unitary m : Matrix (Fin (2 ^ m)) (Fin (2 ^ m)) ℂ) B := by
  intro g hg
  simp only [escapeSweep, List.mem_flatten, List.mem_map, List.mem_range] at hg
  obtain ⟨_, ⟨idx, hidx, rfl⟩, hgm⟩ := hg
  have hd_lt : idx / 8 < xLen := by omega
  refine isMatrixBlock_hashStep_of_invariant hOS_ge hcls hdisj hanc hB
    (wellFormed_escapeSubround (by omega)) (fun g' hg' => ?_) g hgm
  rw [escapeSubround_eq] at hg'
  simp only [List.mem_append, List.mem_replicate, List.mem_cons, List.not_mem_nil,
    or_false, List.mem_reverse] at hg'
  rcases hg' with ((((h1 | ⟨_, rfl⟩) | (rfl | rfl)) | ⟨_, rfl⟩) | h5)
  · obtain ⟨j, hj, rfl⟩ := List.mem_map.mp h1
    have := List.mem_range.mp hj; rw [DQPGate.targetWire_hadamard]; omega
  · rw [DQPGate.targetWire_phaseT]; omega
  · rw [DQPGate.targetWire_hadamard]; omega
  · rw [DQPGate.targetWire_hadamard]; omega
  · rw [DQPGate.targetWire_phaseT]; omega
  · obtain ⟨j, hj, rfl⟩ := List.mem_map.mp h5
    have := List.mem_range.mp hj; rw [DQPGate.targetWire_hadamard]; omega

private theorem stateAt_flatten_self {m : ℕ} (ls : List (List DQPGate))
    (hself : ∀ l ∈ ls, ∀ φ : Qubits m, stateAt m l φ l.length = φ) (ψ : Qubits m) :
    stateAt m ls.flatten ψ ls.flatten.length = ψ := by
  induction ls generalizing ψ with
  | nil => simp [stateAt_zero]
  | cons l ls ih =>
    simp only [List.flatten_cons, List.length_append]
    rw [stateAt_append_right, hself l List.mem_cons_self ψ]
    exact ih (fun l' hl' => hself l' (List.mem_cons_of_mem _ hl')) ψ

theorem stateAt_escapeSweep_prefix {hashOutStart : ℕ → ℕ} {hashGen : List Bool → List GateCode}
    (hOS_ge : ∀ n, hashInLen n + n + 1 ≤ hashOutStart n)
    (hcls : ∀ x W, hashOutStart x.length + x.length ≤ W → IsClassical W (hashGen x))
    {m xStart xLen ancStart j : ℕ} (hj : j ≤ 8 * xLen)
    (hdisj : xStart + xLen ≤ ancStart)
    (hanc : ancStart + (hashOutStart (xLen + (xLen + 1)) + (xLen + (xLen + 1))) ≤ m)
    (ψ : Qubits m) :
    stateAt m (escapeSweep hashGen xStart xLen ancStart) ψ
      (escapeSweepOffset hashGen xStart xLen ancStart j) = ψ := by
  let f (idx : ℕ) : List DQPGate :=
    hashEscapeStep hashGen xStart xLen (xLen + 1) ancStart (idx / 8) (idx % 8)
  have hsplit : escapeSweep hashGen xStart xLen ancStart =
      ((List.range j).map f).flatten ++
        (((List.range (8 * xLen)).drop j).map f).flatten := by
    dsimp only [escapeSweep]
    rw [← List.flatten_append, ← List.map_append]
    have hr : List.range (8 * xLen) = List.range j ++ (List.range (8 * xLen)).drop j := by
      have htake : (List.range (8 * xLen)).take j = List.range j := by
        apply List.ext_getElem (by simp [hj])
        intro i hi _; simp
      rw [← htake, List.take_append_drop]
    rw [← hr]
  have hlen_pre : ((List.range j).map f).flatten.length =
      escapeSweepOffset hashGen xStart xLen ancStart j := by
    simp [escapeSweepOffset, List.length_flatten, Function.comp_def, f]
  rw [hsplit, ← hlen_pre, stateAt_append_left m _ _ ψ le_rfl]
  refine stateAt_flatten_self _ (fun l hl φ => ?_) ψ
  obtain ⟨idx, hidx, rfl⟩ := List.mem_map.mp hl
  have hidx' : idx < j := List.mem_range.mp hidx
  exact stateAt_hashEscapeStep_self hOS_ge hcls (by omega) (by omega) hdisj hanc φ

theorem stateAt_escapeSweep_self {hashOutStart : ℕ → ℕ} {hashGen : List Bool → List GateCode}
    (hOS_ge : ∀ n, hashInLen n + n + 1 ≤ hashOutStart n)
    (hcls : ∀ x W, hashOutStart x.length + x.length ≤ W → IsClassical W (hashGen x))
    {m xStart xLen ancStart : ℕ}
    (hdisj : xStart + xLen ≤ ancStart)
    (hanc : ancStart + (hashOutStart (xLen + (xLen + 1)) + (xLen + (xLen + 1))) ≤ m)
    (ψ : Qubits m) :
    stateAt m (escapeSweep hashGen xStart xLen ancStart) ψ
      (escapeSweep hashGen xStart xLen ancStart).length = ψ := by
  rw [← escapeSweepOffset_end]
  exact stateAt_escapeSweep_prefix hOS_ge hcls le_rfl hdisj hanc ψ

theorem getElem_escapeSweep_subround (hashGen : List Bool → List GateCode)
    (xStart xLen ancStart : ℕ) {idx s : ℕ} (hidx : idx < 8 * xLen)
    (hs : s < (hashEscapeStep hashGen xStart xLen (xLen + 1) ancStart (idx / 8) (idx % 8)).length) :
    let off := escapeSweepOffset hashGen xStart xLen ancStart idx
    ∃ hlt : off + s < (escapeSweep hashGen xStart xLen ancStart).length,
      (escapeSweep hashGen xStart xLen ancStart)[off + s]'hlt =
        (hashEscapeStep hashGen xStart xLen (xLen + 1) ancStart (idx / 8) (idx % 8))[s]'hs := by
  intro off
  let f (i : ℕ) : List DQPGate :=
    hashEscapeStep hashGen xStart xLen (xLen + 1) ancStart (i / 8) (i % 8)
  have hsplit : escapeSweep hashGen xStart xLen ancStart =
      ((List.range idx).map f).flatten ++ (f idx ++ (((List.range (8 * xLen)).drop (idx +
        1)).map f).flatten) := by
    dsimp only [escapeSweep]
    rw [← List.flatten_cons, ← List.flatten_append, ← List.map_cons, ← List.map_append]
    have hr : List.range (8 * xLen) =
        List.range idx ++ (idx :: (List.range (8 * xLen)).drop (idx + 1)) := by
      have h1 : (List.range (8 * xLen)).take idx = List.range idx := by
        apply List.ext_getElem (by simp; omega); intro i hi _; simp
      have h2 : (List.range (8 * xLen)).drop idx =
          idx :: (List.range (8 * xLen)).drop (idx + 1) := by
        rw [List.drop_eq_getElem_cons (by simp [hidx])]; simp
      rw [← h1, ← h2, List.take_append_drop]
    rw [← hr]
  have hlen_pre : ((List.range idx).map f).flatten.length = off := by
    simp [off, escapeSweepOffset, List.length_flatten, Function.comp_def, f]
  have hf_eq : (f idx).length =
      (hashEscapeStep hashGen xStart xLen (xLen + 1) ancStart (idx / 8) (idx % 8)).length := rfl
  have hlt : off + s < (escapeSweep hashGen xStart xLen ancStart).length := by
    rw [hsplit, List.length_append, List.length_append, hlen_pre, hf_eq]; omega
  refine ⟨hlt, ?_⟩
  have h1 : (((List.range idx).map f).flatten ++
      (f idx ++ (((List.range (8 * xLen)).drop (idx + 1)).map f).flatten))[off + s]'(by
        rw [← hsplit]; exact hlt) = (f idx)[s]'hs := by
    rw [List.getElem_append_right (by omega), List.getElem_append_left (by rw [hf_eq]; omega)]
    congr 1; omega
  simpa only [hsplit] using h1

theorem computableInPolyTime_escapeSweep {hashGen : List Bool → List GateCode}
    (hgen_pt : ComputableInPolyTime hashGen encBits (encList encGateCode)) :
    ComputableInPolyTime
      (fun p : (ℕ × ℕ) × ℕ => escapeSweep hashGen p.1.1 p.1.2 p.2)
      (encPair (encPair encUnary encUnary) encUnary) (encList encDQPGate) := by
  let encIn := encPair (encPair encUnary encUnary) encUnary
  have h1 := fst (encPair encUnary encUnary) encUnary
  have hxStart := (fst encUnary encUnary).comp h1
  have hxLen := (snd encUnary encUnary).comp h1
  have hanc := snd (encPair encUnary encUnary) encUnary
  have hcnt := unary_mul' (const 8) hxLen
  have hstep : ComputableInPolyTime
      (fun q : ((ℕ × ℕ) × ℕ) × ℕ =>
        hashEscapeStep hashGen q.1.1.1 q.1.1.2 (q.1.1.2 + 1) q.1.2 (q.2 / 8) (q.2 % 8))
      (encPair encIn encUnary) (encList encDQPGate) := by
    have hq := fst encIn encUnary
    have hidx := snd encIn encUnary
    have hxs := hxStart.comp hq
    have hxl := hxLen.comp hq
    have ha := hanc.comp hq
    have hk := unary_add' hxl (const 1)
    have hdiv := binary_to_unary_bounded (binary_div' (unary_to_binary.comp hidx) (const 8))
      hidx (fun q => Nat.div_le_self q.2 8)
    have hmod := binary_to_unary_bounded (binary_mod' (unary_to_binary.comp hidx) (const 8))
      (const 8) (fun q => (Nat.mod_lt q.2 (by norm_num)).le)
    exact ((computableInPolyTime_hashEscapeStep hgen_pt).comp
      (((hxs.prod hxl).prod (hk.prod ha)).prod (hdiv.prod hmod))).of_enc_eq fun _ => rfl
  exact ((ComputableInPolyTime.flatten encDQPGate).comp
    (mapWithInput (range.comp hcnt) hstep)).of_enc_eq fun _ => rfl

/-- **Conflict-Escape Exponential Decay Bound**:
if a circuit `gs` executes `K` consecutive copies of `escapeSweep hashGen xStart xLen ancStart`
starting at step `t₀` from state `ψa` (with zero ancillas `≥ ancStart` on `supp(ψa)`), and
`x ≠ y` lie in a gate-invariant block `B`, agree outside `[xStart, xStart + xLen)`, and satisfy
`0 < ‖ψa(x)‖² ≤ ‖ψa(y)‖²`, then the total probability of all hidden-variable histories `h` that sit
at `x` at step `t₀` AND never change their `[xStart, xStart + xLen)` slice across any subround
checkpoint of all `K` sweeps is at most `‖ψa(x)‖² * (1 - 1 / (6400 · xLen · 2^{xLen})) ^ K`. -/
theorem dqma_yConflict_stay_prob_le {T : HiddenVariableTheory}
    (hM : MarginalizationAxiom T) (hI : IndifferenceAxiom T)
    {hashOutStart : ℕ → ℕ} {hashGen : List Bool → List GateCode}
    (hOS_ge : ∀ n, hashInLen n + n + 1 ≤ hashOutStart n)
    (hcls : ∀ x W, hashOutStart x.length + x.length ≤ W → IsClassical W (hashGen x))
    (htgt : ∀ x c, c ∈ hashGen x → hashInLen x.length ≤ target c)
    (hsem : ∀ (xLen k W : ℕ),
      let n := xLen + k
      hashOutStart n + n ≤ W →
      ∀ (X : Fin W → Bool),
      (∀ p, hashInLen n ≤ p → p < hashOutStart n → readBit X p = false) →
      (∀ p, xLen ≤ p → p < n → readBit X p = false) →
      let xBits := (List.range xLen).map (readBit X)
      let seedBits := (List.range (6 * gfHalfDeg n)).map fun j => readBit X (n + j)
      ∀ p, readBit (classicalRun (hashGen (hashParamBits xLen k)) X) p =
        if hashOutStart n ≤ p ∧ p < hashOutStart n + k then
          readBit X p ^^
            (gfHash3Bits (gfHalfDeg n) k seedBits xBits).getD (p - hashOutStart n) false
        else readBit X p)
    (m xStart xLen ancStart K t₀ : ℕ)
    (hdisj : xStart + xLen ≤ ancStart)
    (hanc : ancStart + (hashOutStart (xLen + (xLen + 1)) + (xLen + (xLen + 1))) ≤ m)
    (gs : List DQPGate) {ψ₀ : Qubits m} (hψ₀ : ‖ψ₀‖ = 1)
    (hslice_sweep : ∀ (j : ℕ), j < K → ∀ (s : ℕ)
      (hs : s < (escapeSweep hashGen xStart xLen ancStart).length),
      ∃ hlt : t₀ + j * (escapeSweep hashGen xStart xLen ancStart).length + s < gs.length,
        gs[t₀ + j * (escapeSweep hashGen xStart xLen ancStart).length + s]'hlt =
          (escapeSweep hashGen xStart xLen ancStart)[s]'hs)
    (B : Set (Fin (2 ^ m)))
    (hB : ∀ (t : Fin m), ((xStart ≤ t.val ∧ t.val < xStart + xLen) ∨ ancStart ≤ t.val) →
      ∀ z : Fin m → Bool, BitString.equivFin m z ∈ B ↔
        BitString.equivFin m (Function.update z t (!z t)) ∈ B)
    (hzero_anc : ∀ z : Fin m → Bool, (stateAt m gs ψ₀ t₀).ofLp z ≠ 0 →
      ∀ j : Fin m, ancStart ≤ j.val → z j = false)
    (x y : Fin m → Bool) (hxy : x ≠ y)
    (hxB : BitString.equivFin m x ∈ B) (hyB : BitString.equivFin m y ∈ B)
    (hagree : ∀ i : Fin m, (i.val < xStart ∨ xStart + xLen ≤ i.val) → x i = y i)
    (hx_pos : 0 < ‖(stateAt m gs ψ₀ t₀).ofLp x‖ ^ 2)
    (hxy_le : ‖(stateAt m gs ψ₀ t₀).ofLp x‖ ^ 2 ≤ ‖(stateAt m gs ψ₀ t₀).ofLp y‖ ^ 2) :
    let swLen := (escapeSweep hashGen xStart xLen ancStart).length
    let hxl : xStart + xLen ≤ m := by omega
    (∑ h ∈ (Finset.univ.filter fun h : Fin (gs.length + 1) → Fin (2 ^ m) =>
        (∃ ht0 : t₀ < gs.length + 1, h ⟨t₀, ht0⟩ = BitString.equivFin m x) ∧
        ∀ (j : Fin K) (idx : Fin (8 * xLen + 1)),
          let t := t₀ + j.val * swLen + escapeSweepOffset hashGen xStart xLen ancStart idx.val
          ∀ ht : t < gs.length + 1,
            sliceBits xStart xLen hxl ((BitString.equivFin m).symm (h ⟨t, ht⟩)) =
              sliceBits xStart xLen hxl x),
        hiddenVariableHistoryProb T m gs ψ₀ h) ≤
      ‖(stateAt m gs ψ₀ t₀).ofLp x‖ ^ 2 *
        (1 - 1 / (6400 * (xLen : ℝ) * (2 ^ xLen : ℝ))) ^ K := by
  intro swLen hxl
  set ψa := stateAt m gs ψ₀ t₀
  set ix := BitString.equivFin m x
  set iy := BitString.equivFin m y
  have hixy : ix ≠ iy := fun h => hxy ((BitString.equivFin m).injective h)
  obtain ⟨d, kPhase, hesc⟩ := hvTrans_hashEscapeStep_pair_ge hM hI hOS_ge hcls htgt hsem
    m xStart xLen ancStart hdisj hanc B hB ψa hzero_anc x y hxy hxB hyB hagree hx_pos hxy_le
  set idxGood := d.val * 8 + kPhase.val
  have hidxGood_lt : idxGood < 8 * xLen := by have := d.isLt; have := kPhase.isLt; omega
  have hdiv_good : idxGood / 8 = d.val := by have := kPhase.isLt; omega
  have hmod_good : idxGood % 8 = kPhase.val := by have := kPhase.isLt; omega
  set offGood := escapeSweepOffset hashGen xStart xLen ancStart idxGood
  set stepGood := hashEscapeStep hashGen xStart xLen (xLen + 1) ancStart d.val kPhase.val
  have hoff_next : escapeSweepOffset hashGen xStart xLen ancStart (idxGood + 1) =
      offGood + stepGood.length := by
    rw [escapeSweepOffset_succ, hdiv_good, hmod_good]
  have hoff_le : offGood + stepGood.length ≤ swLen := by
    dsimp only [swLen]
    rw [← hoff_next, ← escapeSweepOffset_end]
    have hmono : ∀ a b, a ≤ b →
        escapeSweepOffset hashGen xStart xLen ancStart a ≤
          escapeSweepOffset hashGen xStart xLen ancStart b := by
      intro a b hab
      induction hab with
      | refl => exact le_rfl
      | @step k _ ih => rw [escapeSweepOffset_succ]; omega
    exact hmono (idxGood + 1) (8 * xLen) (by omega)
  have hstepGood_pos : 0 < stepGood.length := by
    dsimp only [stepGood]; rw [hashEscapeStep_eq]; dsimp only
    simp only [List.length_append, length_escapeSubround _ _ _ (by omega : kPhase.val ≤ 8)]
    omega
  cases K with
  | zero =>
    rw [pow_zero, mul_one]
    by_cases ht0 : t₀ ≤ gs.length
    · have hsub :
          (Finset.univ.filter fun h : Fin (gs.length + 1) → Fin (2 ^ m) =>
            (∃ ht0 : t₀ < gs.length + 1, h ⟨t₀, ht0⟩ = ix) ∧
            ∀ (j : Fin 0) (idx : Fin (8 * xLen + 1)),
              let t := t₀ + j.val * swLen + escapeSweepOffset hashGen xStart xLen ancStart idx.val
              ∀ ht : t < gs.length + 1,
                sliceBits xStart xLen hxl ((BitString.equivFin m).symm (h ⟨t, ht⟩)) =
                  sliceBits xStart xLen hxl x) ⊆
          Finset.univ.filter fun h : Fin (gs.length + 1) → Fin (2 ^ m) =>
            h ⟨t₀, by omega⟩ = ix := by
        intro h hh; obtain ⟨⟨_, hx0⟩, _⟩ := (Finset.mem_filter.mp hh).2
        exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hx0⟩
      calc _ ≤ ∑ h ∈ (Finset.univ.filter fun h : Fin (gs.length + 1) → Fin (2 ^ m) =>
              h ⟨t₀, by omega⟩ = ix), hiddenVariableHistoryProb T m gs ψ₀ h :=
            Finset.sum_le_sum_of_subset_of_nonneg hsub fun h _ _ =>
              hiddenVariableHistoryProb_nonneg T m gs hψ₀ h
        _ = ‖ψa.ofLp x‖ ^ 2 := by
            have hev := sum_hiddenVariableHistoryProb_checkpoint_event hM m gs hψ₀
              (R := 0) (fun _ => t₀) (fun _ _ _ => le_rfl) ht0 (fun v => v 0 = ix)
            have hfeq : (Finset.univ.filter fun v : Fin 1 → Fin (2 ^ m) => v 0 = ix) =
                {fun _ => ix} := by
              ext v; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton]
              exact ⟨fun h => funext fun r => by rw [Fin.eq_zero r, h], fun h => by rw [h]⟩
            rw [hfeq, Finset.sum_singleton] at hev
            simpa [checkpointProb_eq, ψa, ix] using hev
    · have hemp :
          (Finset.univ.filter fun h : Fin (gs.length + 1) → Fin (2 ^ m) =>
            (∃ ht0 : t₀ < gs.length + 1, h ⟨t₀, ht0⟩ = ix) ∧
            ∀ (j : Fin 0) (idx : Fin (8 * xLen + 1)),
              let t := t₀ + j.val * swLen + escapeSweepOffset hashGen xStart xLen ancStart idx.val
              ∀ ht : t < gs.length + 1,
                sliceBits xStart xLen hxl ((BitString.equivFin m).symm (h ⟨t, ht⟩)) =
                  sliceBits xStart xLen hxl x) = ∅ := by
        ext h; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.notMem_empty,
          iff_false, not_and]; intro ⟨hlt, _⟩; omega
      rw [hemp, Finset.sum_empty]; exact sq_nonneg _
  | succ K' =>
    have hsw_pos : 0 < swLen := lt_of_lt_of_le hstepGood_pos (by omega)
    have htotal_le : t₀ + (K' + 1) * swLen ≤ gs.length := by
      obtain ⟨hlt, _⟩ := hslice_sweep K' (Nat.lt_succ_self K') (swLen - 1) (by omega)
      change t₀ + K' * swLen + (swLen - 1) < gs.length at hlt
      have : (K' + 1) * swLen = K' * swLen + swLen := by rw [Nat.succ_mul]
      omega
    have hst_sweep (j : ℕ) (hj : j ≤ K' + 1) : stateAt m gs ψ₀ (t₀ + j * swLen) = ψa := by
      induction j with
      | zero => simp [ψa]
      | succ j ih =>
        have hstep_sl : ∀ s ≤ swLen,
            stateAt m gs ψ₀ (t₀ + j * swLen + s) =
              stateAt m (escapeSweep hashGen xStart xLen ancStart) ψa s := by
          intro s hs; induction s with
          | zero => simp only [add_zero, stateAt_zero]; exact ih (by omega)
          | succ s ihs =>
            rw [show t₀ + j * swLen + (s + 1) = (t₀ + j * swLen + s) + 1 by omega]
            obtain ⟨hlt, hgt⟩ := hslice_sweep j (by omega) s (by omega)
            change t₀ + j * swLen + s < gs.length at hlt
            change gs[t₀ + j * swLen + s]'hlt =
              (escapeSweep hashGen xStart xLen ancStart)[s]'(by omega) at hgt
            have hs_sw : s < (escapeSweep hashGen xStart xLen ancStart).length := by omega
            simp only [stateAt_succ, List.getElem?_eq_getElem hlt, List.getElem?_eq_getElem hs_sw,
              ihs (by omega), hgt]
        rw [show t₀ + (j + 1) * swLen = t₀ + j * swLen + swLen by rw [Nat.succ_mul]; omega,
          hstep_sl swLen le_rfl]
        exact stateAt_escapeSweep_self hOS_ge hcls hdisj hanc ψa
    have hst_good (j : ℕ) (hj : j < K' + 1) :
        stateAt m gs ψ₀ (t₀ + j * swLen + offGood) = ψa := by
      have hstep_sl : ∀ s ≤ offGood,
          stateAt m gs ψ₀ (t₀ + j * swLen + s) =
            stateAt m (escapeSweep hashGen xStart xLen ancStart) ψa s := by
        intro s hs; induction s with
        | zero => simp only [add_zero, stateAt_zero]; exact hst_sweep j (by omega)
        | succ s ihs =>
          rw [show t₀ + j * swLen + (s + 1) = (t₀ + j * swLen + s) + 1 by omega]
          obtain ⟨hlt, hgt⟩ := hslice_sweep j hj s (by omega)
          change t₀ + j * swLen + s < gs.length at hlt
          change gs[t₀ + j * swLen + s]'hlt =
            (escapeSweep hashGen xStart xLen ancStart)[s]'(by omega) at hgt
          have hs_sw : s < (escapeSweep hashGen xStart xLen ancStart).length := by omega
          simp only [stateAt_succ, List.getElem?_eq_getElem hlt, List.getElem?_eq_getElem hs_sw,
            ihs (by omega), hgt]
      rw [hstep_sl offGood le_rfl]
      exact stateAt_escapeSweep_prefix hOS_ge hcls (by omega) hdisj hanc ψa
    have hst_good_end (j : ℕ) (hj : j < K' + 1) :
        stateAt m gs ψ₀ (t₀ + j * swLen + (offGood + stepGood.length)) = ψa := by
      have hstep_sl : ∀ s ≤ offGood + stepGood.length,
          stateAt m gs ψ₀ (t₀ + j * swLen + s) =
            stateAt m (escapeSweep hashGen xStart xLen ancStart) ψa s := by
        intro s hs; induction s with
        | zero => simp only [add_zero, stateAt_zero]; exact hst_sweep j (by omega)
        | succ s ihs =>
          rw [show t₀ + j * swLen + (s + 1) = (t₀ + j * swLen + s) + 1 by omega]
          obtain ⟨hlt, hgt⟩ := hslice_sweep j hj s (by omega)
          change t₀ + j * swLen + s < gs.length at hlt
          change gs[t₀ + j * swLen + s]'hlt =
            (escapeSweep hashGen xStart xLen ancStart)[s]'(by omega) at hgt
          have hs_sw : s < (escapeSweep hashGen xStart xLen ancStart).length := by omega
          simp only [stateAt_succ, List.getElem?_eq_getElem hlt, List.getElem?_eq_getElem hs_sw,
            ihs (by omega), hgt]
      rw [hstep_sl (offGood + stepGood.length) le_rfl, ← hoff_next]
      exact stateAt_escapeSweep_prefix hOS_ge hcls (by omega) hdisj hanc ψa
    let ts : Fin (2 * (K' + 1) + 1) → ℕ := fun r =>
      if r.val = 0 then t₀
      else if r.val % 2 = 1 then t₀ + ((r.val - 1) / 2) * swLen + offGood
      else t₀ + ((r.val - 1) / 2) * swLen + (offGood + stepGood.length)
    have hts_mono : Monotone ts := by
      intro r₁ r₂ hr
      have hstep1 : ∀ k (hk : k < 2 * (K' + 1)), ts ⟨k, by omega⟩ ≤ ts ⟨k + 1, by omega⟩ := by
        intro k hk
        dsimp only [ts]
        cases k with
        | zero => simp
        | succ k =>
          have hne1 : k + 1 ≠ 0 := by omega
          have hne2 : k + 1 + 1 ≠ 0 := by omega
          rw [ite_eq_right_of_eq_false _ _ (eq_false hne1),
            ite_eq_right_of_eq_false _ _ (eq_false hne2)]
          by_cases hodd : (k + 1) % 2 = 1
          · have hev : ¬ ((k + 1 + 1) % 2 = 1) := by omega
            rw [ite_eq_left_of_eq_true _ _ (eq_true hodd),
              ite_eq_right_of_eq_false _ _ (eq_false hev)]
            have hdiv : (k + 1 + 1 - 1) / 2 = (k + 1 - 1) / 2 := by omega
            rw [hdiv]; omega
          · have hodd2 : (k + 1 + 1) % 2 = 1 := by omega
            rw [ite_eq_right_of_eq_false _ _ (eq_false hodd),
              ite_eq_left_of_eq_true _ _ (eq_true hodd2)]
            have hdiv : (k + 1 + 1 - 1) / 2 = (k + 1 - 1) / 2 + 1 := by omega
            rw [hdiv, Nat.succ_mul]; omega
      have hgen : ∀ a b (hb : b ≤ 2 * (K' + 1)) (hab : a ≤ b),
          ts ⟨a, by omega⟩ ≤ ts ⟨b, by omega⟩ := by
        intro a b hb hab
        induction hab with
        | refl => exact le_rfl
        | @step c _ ih => exact (ih (by omega)).trans (hstep1 c (by omega))
      exact hgen r₁.val r₂.val (Nat.lt_succ_iff.mp r₂.isLt) hr
    have hts_le : ts (Fin.last (2 * (K' + 1))) ≤ gs.length := by
      dsimp only [ts, Fin.last]
      have hne : 2 * (K' + 1) ≠ 0 := by omega
      have hev : ¬ ((2 * (K' + 1)) % 2 = 1) := by omega
      rw [ite_eq_right_of_eq_false _ _ (eq_false hne), ite_eq_right_of_eq_false _ _ (eq_false hev)]
      have hdiv : (2 * (K' + 1) - 1) / 2 = K' := by omega
      rw [hdiv]
      have : (K' + 1) * swLen = K' * swLen + swLen := by rw [Nat.succ_mul]
      omega
    let Bext : Set (Fin (2 ^ m)) :=
      {i | ∀ w : Fin m, (w.val < xStart ∨ (xStart + xLen ≤ w.val ∧ w.val < ancStart)) →
        (BitString.equivFin m).symm i w = x w}
    have hBext_blk : ∀ (a k : ℕ), t₀ ≤ a → a + k ≤ t₀ + (K' + 1) * swLen →
        IsMatrixBlock (hvTrans T m gs ψ₀ a k) Bext := by
      intro a k ha hak
      refine isMatrixBlock_hvTrans hI m gs hψ₀ (by omega) fun s hs => ?_
      set rel := a + s - t₀
      have hrel_lt : rel < (K' + 1) * swLen := by omega
      have hj_lt : rel / swLen < K' + 1 := (Nat.div_lt_iff_lt_mul hsw_pos).mpr hrel_lt
      have hs_lt : rel % swLen < swLen := Nat.mod_lt rel hsw_pos
      obtain ⟨hlt, hgt⟩ := hslice_sweep (rel / swLen) hj_lt (rel % swLen) hs_lt
      have hidx_eq : a + s = t₀ + (rel / swLen) * swLen + rel % swLen := by
        have hdm := Nat.div_add_mod rel swLen; rw [mul_comm] at hdm; omega
      have hg_eq : gs[a + s]'(by omega) =
          (escapeSweep hashGen xStart xLen ancStart)[rel % swLen]'hs_lt := by
        convert hgt using 2
      rw [hg_eq]
      refine isMatrixBlock_escapeSweep_of_invariant hOS_ge hcls hdisj hanc (B := Bext)
        (fun t ht z => ?_) _ (List.getElem_mem hs_lt)
      simp only [Bext, Set.mem_ofPred_eq, Equiv.symm_apply_apply]
      refine forall_congr' fun w => imp_congr_right fun hw => ?_
      have hne : w ≠ t := Fin.ne_of_val_ne (by omega)
      rw [Function.update_of_ne hne]
    let P_ev (v : Fin (2 * (K' + 1) + 1) → Fin (2 ^ m)) : Prop :=
      v 0 = ix ∧ ∀ r : Fin (2 * (K' + 1) + 1),
        sliceBits xStart xLen hxl ((BitString.equivFin m).symm (v r)) =
          sliceBits xStart xLen hxl x
    have hsub_ev :
        (∑ h ∈ (Finset.univ.filter fun h : Fin (gs.length + 1) → Fin (2 ^ m) =>
            (∃ ht0 : t₀ < gs.length + 1, h ⟨t₀, ht0⟩ = ix) ∧
            ∀ (j : Fin (K' + 1)) (idx : Fin (8 * xLen + 1)),
              let t := t₀ + j.val * swLen + escapeSweepOffset hashGen xStart xLen ancStart idx.val
              ∀ ht : t < gs.length + 1,
                sliceBits xStart xLen hxl ((BitString.equivFin m).symm (h ⟨t, ht⟩)) =
                  sliceBits xStart xLen hxl x),
            hiddenVariableHistoryProb T m gs ψ₀ h) ≤
        ∑ h ∈ (Finset.univ.filter fun h : Fin (gs.length + 1) → Fin (2 ^ m) =>
            P_ev fun r => h ⟨ts r, by have := hts_mono (Fin.le_last r); omega⟩),
            hiddenVariableHistoryProb T m gs ψ₀ h := by
      refine Finset.sum_le_sum_of_subset_of_nonneg (fun h hh => ?_) fun h _ _ =>
        hiddenVariableHistoryProb_nonneg T m gs hψ₀ h
      obtain ⟨⟨_, hx0⟩, hall⟩ := (Finset.mem_filter.mp hh).2
      refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, hx0, fun r => ?_⟩
      by_cases hr0 : r.val = 0
      · dsimp only
        have hreq : (⟨ts r, by have := hts_mono (Fin.le_last r); omega⟩ : Fin (gs.length + 1)) =
            ⟨t₀, by omega⟩ :=
          Fin.ext (by dsimp only [ts]; rw [ite_eq_left_of_eq_true _ _ (eq_true hr0)])
        rw [hreq, hx0]; simp [ix]
      · by_cases hodd : r.val % 2 = 1
        · dsimp only
          let j : Fin (K' + 1) := ⟨(r.val - 1) / 2, by have := r.isLt; omega⟩
          let idx : Fin (8 * xLen + 1) := ⟨idxGood, by omega⟩
          have hts_eq : ts r = t₀ + j.val * swLen +
              escapeSweepOffset hashGen xStart xLen ancStart idx.val := by
            dsimp only [ts, j, idx]
            rw [ite_eq_right_of_eq_false _ _ (eq_false hr0),
              ite_eq_left_of_eq_true _ _ (eq_true hodd)]
          have h1 := hall j idx (by rw [← hts_eq]; have := hts_mono (Fin.le_last r); omega)
          have hidx_fin : (⟨ts r, by have := hts_mono (Fin.le_last r); omega⟩ :
              Fin (gs.length + 1)) =
              ⟨t₀ + j.val * swLen + escapeSweepOffset hashGen xStart xLen ancStart idx.val,
                by rw [← hts_eq]; have := hts_mono (Fin.le_last r); omega⟩ :=
            Fin.ext hts_eq
          rw [hidx_fin]; exact h1
        · dsimp only
          let j : Fin (K' + 1) := ⟨(r.val - 1) / 2, by have := r.isLt; omega⟩
          let idx : Fin (8 * xLen + 1) := ⟨idxGood + 1, by omega⟩
          have hts_eq : ts r = t₀ + j.val * swLen +
              escapeSweepOffset hashGen xStart xLen ancStart idx.val := by
            dsimp only [ts, j, idx]
            rw [ite_eq_right_of_eq_false _ _ (eq_false hr0),
              ite_eq_right_of_eq_false _ _ (eq_false hodd), hoff_next]
          have h1 := hall j idx (by rw [← hts_eq]; have := hts_mono (Fin.le_last r); omega)
          have hidx_fin : (⟨ts r, by have := hts_mono (Fin.le_last r); omega⟩ :
              Fin (gs.length + 1)) =
              ⟨t₀ + j.val * swLen + escapeSweepOffset hashGen xStart xLen ancStart idx.val,
                by rw [← hts_eq]; have := hts_mono (Fin.le_last r); omega⟩ :=
            Fin.ext hts_eq
          rw [hidx_fin]; exact h1
    refine le_trans hsub_ev ?_
    rw [sum_hiddenVariableHistoryProb_checkpoint_event hM m gs hψ₀ ts hts_mono hts_le P_ev]
    have hconst_only :
        (∑ v ∈ Finset.univ.filter P_ev, checkpointProb T m gs ψ₀ ts v) =
          checkpointProb T m gs ψ₀ ts (fun _ => ix) := by
      have hmem_const : (fun _ : Fin (2 * (K' + 1) + 1) => ix) ∈ Finset.univ.filter P_ev :=
        Finset.mem_filter.mpr ⟨Finset.mem_univ _, rfl, fun _ => by simp [ix]⟩
      rw [Finset.sum_eq_single (fun _ => ix)]
      · intro v hv hne
        by_contra hnz
        have hpos : 0 < checkpointProb T m gs ψ₀ ts v :=
          lt_of_le_of_ne (checkpointProb_nonneg T m gs hψ₀ ts v) (Ne.symm hnz)
        obtain ⟨hv0, hv_slice⟩ := (Finset.mem_filter.mp hv).2
        apply hne; funext r
        have hv_ext : ∀ k (hk : k ≤ 2 * (K' + 1)), v ⟨k, by omega⟩ ∈ Bext := by
          intro k; induction k with
          | zero => intro _; rw [show (⟨0, by omega⟩ : Fin _) =
            0 from rfl, hv0]; intro w _; simp [ix]
          | succ k ihk =>
            intro hk
            have hk_in := ihk (by omega)
            by_contra hnot_in
            let r₀ : Fin (2 * (K' + 1)) := ⟨k, by omega⟩
            have ht0_le : t₀ ≤ ts r₀.castSucc := hts_mono (Fin.zero_le _)
            have hle_end : ts r₀.castSucc + (ts r₀.succ - ts r₀.castSucc) ≤
                t₀ + (K' + 1) * swLen := by
              have hms : ts r₀.castSucc ≤ ts r₀.succ :=
                hts_mono (Fin.le_iff_val_le_val.mpr (by dsimp [r₀]; omega))
              have hle_last : ts r₀.succ ≤ ts (Fin.last (2 * (K' + 1))) := hts_mono (Fin.le_last _)
              have hlast_le : ts (Fin.last (2 * (K' + 1))) ≤ t₀ + (K' + 1) * swLen := by
                dsimp only [ts, Fin.last]
                rw [ite_eq_right_of_eq_false _ _ (eq_false (by omega)),
                  ite_eq_right_of_eq_false _ _ (eq_false (by omega))]
                have : (2 * (K' + 1) - 1) / 2 = K' := by omega
                rw [this, Nat.succ_mul]; omega
              omega
            have h0 := hBext_blk (ts r₀.castSucc) (ts r₀.succ - ts r₀.castSucc) ht0_le hle_end
              (v r₀.castSucc) (v r₀.succ) (Or.inl ⟨hk_in, hnot_in⟩)
            have hcp0 : checkpointProb T m gs ψ₀ ts v = 0 := by
              rw [checkpointProb_eq, Finset.prod_eq_zero (Finset.mem_univ r₀) h0, mul_zero]
            linarith
        have hr_ext := hv_ext r.val (Nat.lt_succ_iff.mp r.isLt)
        have hr_supp := checkpointProb_pos_mem_supp hM m gs hψ₀ ts hts_mono hts_le v hpos r
        have hst_r : stateAt m gs ψ₀ (ts r) = ψa := by
          by_cases hr0 : r.val = 0
          · dsimp only [ts]; rw [ite_eq_left_of_eq_true _ _ (eq_true hr0)]
          · by_cases hodd : r.val % 2 = 1
            · dsimp only [ts]
              rw [ite_eq_right_of_eq_false _ _ (eq_false hr0),
                ite_eq_left_of_eq_true _ _ (eq_true hodd)]
              exact hst_good ((r.val - 1) / 2) (by have := r.isLt; omega)
            · dsimp only [ts]
              rw [ite_eq_right_of_eq_false _ _ (eq_false hr0),
                ite_eq_right_of_eq_false _ _ (eq_false hodd)]
              exact hst_good_end ((r.val - 1) / 2) (by have := r.isLt; omega)
        rw [hst_r] at hr_supp
        have hr_ne : ψa.ofLp ((BitString.equivFin m).symm (v r)) ≠ 0 := fun h0 => by
          rw [h0, norm_zero, zero_pow two_ne_zero] at hr_supp; exact lt_irrefl 0 hr_supp
        have hx_ne : ψa.ofLp x ≠ 0 := fun h0 => by
          rw [h0, norm_zero, zero_pow two_ne_zero] at hx_pos; exact lt_irrefl 0 hx_pos
        apply (BitString.equivFin m).symm.injective
        funext w
        simp only [ix, Equiv.symm_apply_apply]
        by_cases hw1 : xStart ≤ w.val ∧ w.val < xStart + xLen
        · have hs := congrFun (hv_slice r) ⟨w.val - xStart, by omega⟩
          have hwe : (⟨xStart + (w.val - xStart), by omega⟩ : Fin m) = w :=
            Fin.ext (by dsimp; omega)
          simpa [sliceBits_apply, hwe] using hs
        · by_cases hw2 : ancStart ≤ w.val
          · rw [hzero_anc _ hr_ne w hw2, hzero_anc x hx_ne w hw2]
          · exact hr_ext w (by omega)
      · intro h; exact absurd hmem_const h
    rw [hconst_only, checkpointProb_eq]
    have hts0 : ts 0 = t₀ := rfl
    rw [hts0]
    simp only [ix, Equiv.symm_apply_apply]
    refine mul_le_mul_of_nonneg_left ?_ (sq_nonneg _)
    let δ := 1 / (6400 * (xLen : ℝ) * (2 ^ xLen : ℝ))
    have hpair_prod :
        (∏ r : Fin (2 * (K' + 1)),
          hvTrans T m gs ψ₀ (ts r.castSucc) (ts r.succ - ts r.castSucc) ix ix) =
        ∏ j : Fin (K' + 1),
          (hvTrans T m gs ψ₀ (ts ⟨2 * j.val, by omega⟩)
              (ts ⟨2 * j.val + 1, by omega⟩ - ts ⟨2 * j.val, by omega⟩) ix ix *
           hvTrans T m gs ψ₀ (ts ⟨2 * j.val + 1, by omega⟩)
              (ts ⟨2 * j.val + 2, by omega⟩ - ts ⟨2 * j.val + 1, by omega⟩) ix ix) := by
      let e : Fin (2 * (K' + 1)) ≃ Fin (K' + 1) × Fin 2 :=
        { toFun := fun r => (⟨r.val / 2, by omega⟩, ⟨r.val % 2, Nat.mod_lt _ (by norm_num)⟩)
          invFun := fun p => ⟨2 * p.1.val + p.2.val, by have := p.1.isLt; have := p.2.isLt; omega⟩
          left_inv := fun r => Fin.ext (by dsimp; omega)
          right_inv := fun ⟨a, b⟩ => Prod.ext (Fin.ext (by dsimp; have := b.isLt; omega))
            (Fin.ext (by dsimp; have := b.isLt; omega)) }
      rw [Fintype.prod_equiv e _ (fun p =>
        hvTrans T m gs ψ₀ (ts ⟨2 * p.1.val + p.2.val, by omega⟩)
          (ts ⟨2 * p.1.val + p.2.val + 1, by omega⟩ -
            ts ⟨2 * p.1.val + p.2.val, by omega⟩) ix ix)
        (fun r => by
          dsimp only [e, Equiv.coe_fn_mk]
          have h1 : (⟨2 * (r.val / 2) + r.val % 2, by omega⟩ : Fin (2 * (K' + 1) + 1)) =
              r.castSucc := Fin.ext (by dsimp; omega)
          have h2 : (⟨2 * (r.val / 2) + r.val % 2 + 1, by omega⟩ : Fin (2 * (K' + 1) + 1)) =
              r.succ := Fin.ext (by dsimp; omega)
          rw [h1, h2])]
      rw [Fintype.prod_prod_type]
      refine Finset.prod_congr rfl fun j _ => ?_
      rw [Fin.prod_univ_two]; rfl
    rw [hpair_prod]
    calc (∏ j : Fin (K' + 1),
          (hvTrans T m gs ψ₀ (ts ⟨2 * j.val, by omega⟩)
              (ts ⟨2 * j.val + 1, by omega⟩ - ts ⟨2 * j.val, by omega⟩) ix ix *
           hvTrans T m gs ψ₀ (ts ⟨2 * j.val + 1, by omega⟩)
              (ts ⟨2 * j.val + 2, by omega⟩ - ts ⟨2 * j.val + 1, by omega⟩) ix ix))
        ≤ ∏ _j : Fin (K' + 1), (1 - δ) := by
          refine Finset.prod_le_prod₀ (fun j _ => mul_nonneg
            ((isRowStochastic_hvTrans T m gs hψ₀ _ _).1 _ _)
            ((isRowStochastic_hvTrans T m gs hψ₀ _ _).1 _ _)) fun j _ => ?_
          have hfirst_le : hvTrans T m gs ψ₀ (ts ⟨2 * j.val, by omega⟩)
              (ts ⟨2 * j.val + 1, by omega⟩ - ts ⟨2 * j.val, by omega⟩) ix ix ≤ 1 := by
            have hst := isRowStochastic_hvTrans T m gs hψ₀ (ts ⟨2 * j.val, by omega⟩)
              (ts ⟨2 * j.val + 1, by omega⟩ - ts ⟨2 * j.val, by omega⟩)
            rw [← hst.2 ix]
            exact Finset.single_le_sum (fun k _ => hst.1 ix k) (Finset.mem_univ ix)
          have hsecond_le : hvTrans T m gs ψ₀ (ts ⟨2 * j.val + 1, by omega⟩)
              (ts ⟨2 * j.val + 2, by omega⟩ - ts ⟨2 * j.val + 1, by omega⟩) ix ix ≤ 1 - δ := by
            have ht1 : ts ⟨2 * j.val + 1, by omega⟩ = t₀ + j.val * swLen + offGood := by
              dsimp only [ts]
              rw [ite_eq_right_of_eq_false _ _ (eq_false (by omega)),
                ite_eq_left_of_eq_true _ _ (eq_true (by omega))]
              have : (2 * j.val + 1 - 1) / 2 = j.val := by omega
              rw [this]
            have ht2 : ts ⟨2 * j.val + 2, by omega⟩ =
                t₀ + j.val * swLen + (offGood + stepGood.length) := by
              dsimp only [ts]
              rw [ite_eq_right_of_eq_false _ _ (eq_false (by omega)),
                ite_eq_right_of_eq_false _ _ (eq_false (by omega))]
              have : (2 * j.val + 2 - 1) / 2 = j.val := by omega
              rw [this]
            rw [ht1, ht2, show t₀ + j.val * swLen + (offGood + stepGood.length) -
                (t₀ + j.val * swLen + offGood) = stepGood.length by omega]
            have hsub_slice : ∀ s : ℕ, (hs : s < stepGood.length) →
                ∃ hlt : t₀ + j.val * swLen + offGood + s < gs.length,
                  gs[t₀ + j.val * swLen + offGood + s]'hlt = stepGood[s]'hs := by
              intro s hs
              have hsw_sub := getElem_escapeSweep_subround hashGen xStart xLen ancStart
                hidxGood_lt (by simpa [hdiv_good, hmod_good] using hs)
              obtain ⟨hlt1, hgt1⟩ := hsw_sub
              obtain ⟨hlt2, hgt2⟩ := hslice_sweep j.val j.isLt (offGood + s) hlt1
              change t₀ + j.val * swLen + (offGood + s) < gs.length at hlt2
              change gs[t₀ + j.val * swLen + (offGood + s)]'hlt2 =
                (escapeSweep hashGen xStart xLen ancStart)[offGood + s]'hlt1 at hgt2
              refine ⟨by omega, ?_⟩
              have h2 : gs[t₀ + j.val * swLen + offGood + s]'(by omega) =
                  (escapeSweep hashGen xStart xLen ancStart)[offGood + s]'hlt1 := by
                convert hgt2 using 2; omega
              rw [h2, hgt1]
              congr 1; simp [stepGood, hdiv_good, hmod_good]
            have hge := hesc gs ψ₀ hψ₀ (t₀ + j.val * swLen + offGood) (hst_good j.val j.isLt)
              hsub_slice
            have hst := isRowStochastic_hvTrans T m gs hψ₀ (t₀ + j.val * swLen + offGood)
              stepGood.length
            have hpair_le : hvTrans T m gs ψ₀ (t₀ + j.val * swLen + offGood) stepGood.length ix ix +
                hvTrans T m gs ψ₀ (t₀ + j.val * swLen + offGood) stepGood.length ix iy ≤ 1 := by
              rw [← hst.2 ix, ← Finset.sum_pair hixy]
              exact Finset.sum_le_univ_sum_of_nonneg fun k => hst.1 ix k
            linarith
          have hsecond_nn : 0 ≤ hvTrans T m gs ψ₀ (ts ⟨2 * j.val + 1, by omega⟩)
              (ts ⟨2 * j.val + 2, by omega⟩ - ts ⟨2 * j.val + 1, by omega⟩) ix ix :=
            (isRowStochastic_hvTrans T m gs hψ₀ _ _).1 _ _
          nlinarith
      _ = (1 - δ) ^ (K' + 1) := by simp

end Papers.arxiv_2403_02543
