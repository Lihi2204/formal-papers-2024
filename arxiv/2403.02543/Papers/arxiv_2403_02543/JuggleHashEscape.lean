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

public import CslibFrontier.Computability.Circuit.Quantum.Classical
public import CslibFrontier.Computability.Circuit.Quantum.Code
public import CslibFrontier.Computability.Machines.Turing.MultiTape.PolyTime
public import Papers.arxiv_2403_02543.JuggleHash

import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.List
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.Binary
import CslibFrontier.Computability.Machines.Turing.MultiTape.Internal.PolyTimePrimitives
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.List.GetD
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Papers.arxiv_2403_02543.PDQMASimCore

/-!
# Phase-Agnostic Hash Escape Bound and Juggle Circuit Polynomial-Time Certificates

Proves the phase-agnostic hash-assisted escape lower bound `hvTrans_hashEscapeStep_pair_ge`
(`≥ 1 / (6400 · xLen · 2^{xLen})` via pigeonhole over `Fin xLen × Fin 8`) and certifies
polynomial-time computability of `hadamardSeq`, `hadamardRound`, `escapeSubround`, `hashFwdCodes`,
`hashJuggleStep`, and `hashEscapeStep`.

## Main results

* `Papers.arxiv_2403_02543.hvTrans_hashEscapeStep_pair_ge`: phase-agnostic escape lower bound.
* `Papers.arxiv_2403_02543.computableInPolyTime_hashJuggleStep`,
  `Papers.arxiv_2403_02543.computableInPolyTime_hashEscapeStep`: polynomial-time certificates.
-/

public section

namespace Papers.arxiv_2403_02543

open Cslib Cslib.Quantum Cslib.Quantum.GateCode Cslib.BitString Cslib.Probability
open Turing.MultiTapeTM ComputableInPolyTime Matrix Finset Real
open scoped BigOperators

/-- **Phase-Agnostic Hash-Assisted Escape Lower Bound (`≥ 1 / (6400 · xLen · 2^{xLen})`)**:
for any `x ≠ y` in an invariant block `B` agreeing outside `[xStart, xStart + xLen)` with
`0 < ‖ψ_a(x)‖² ≤ ‖ψ_a(y)‖²` (arbitrary complex amplitudes!), taking hash output width `k = xLen + 1`
yields a pair `(d, kPhase) ∈ Fin xLen × Fin 8` whose `hashEscapeStep` transitions `x → y` with
probability at least `1 / (6400 · xLen · 2^{xLen})`. -/
theorem hvTrans_hashEscapeStep_pair_ge {T : HiddenVariableTheory}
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
    (m xStart xLen ancStart : ℕ)
    (hdisj : xStart + xLen ≤ ancStart)
    (hanc : ancStart + (hashOutStart (xLen + (xLen + 1)) + (xLen + (xLen + 1))) ≤ m)
    (B : Set (Fin (2 ^ m)))
    (hB : ∀ (t : Fin m), ((xStart ≤ t.val ∧ t.val < xStart + xLen) ∨ ancStart ≤ t.val) →
      ∀ z : Fin m → Bool, BitString.equivFin m z ∈ B ↔
        BitString.equivFin m (Function.update z t (!z t)) ∈ B)
    (ψa : Qubits m)
    (hzero_anc : ∀ z : Fin m → Bool, ψa.ofLp z ≠ 0 →
      ∀ j : Fin m, ancStart ≤ j.val → z j = false)
    (x y : Fin m → Bool) (hxy : x ≠ y)
    (hxB : BitString.equivFin m x ∈ B) (hyB : BitString.equivFin m y ∈ B)
    (hagree : ∀ i : Fin m, (i.val < xStart ∨ xStart + xLen ≤ i.val) → x i = y i)
    (hx_pos : 0 < ‖ψa.ofLp x‖ ^ 2) (hxy_le : ‖ψa.ofLp x‖ ^ 2 ≤ ‖ψa.ofLp y‖ ^ 2) :
    ∃ (d : Fin xLen) (kPhase : Fin 8),
      ∀ (gs : List DQPGate) (ψ₀ : Qubits m) (_hψ₀ : ‖ψ₀‖ = 1) (a : ℕ),
        stateAt m gs ψ₀ a = ψa →
        (∀ s : ℕ, (hs : s < (hashEscapeStep hashGen xStart xLen (xLen + 1) ancStart
            d.val kPhase.val).length) →
          ∃ hlt : a + s < gs.length,
            gs[a + s]'hlt = (hashEscapeStep hashGen xStart xLen (xLen + 1) ancStart
              d.val kPhase.val)[s]'hs) →
        (1 / (6400 * (xLen : ℝ) * (2 ^ xLen : ℝ))) ≤
          hvTrans T m gs ψ₀ a (hashEscapeStep hashGen xStart xLen (xLen + 1) ancStart
            d.val kPhase.val).length (BitString.equivFin m x) (BitString.equivFin m y) := by
  classical
  let k := xLen + 1
  let n := xLen + k
  set r := gfRank (xLen + k)
  have ⟨hr_eq, hr_le, _⟩ := gfHalfDeg_spec (xLen + k)
  have hr_def : r = gfRank (xLen + k) := rfl
  rw [← hr_def] at hr_eq
  rw [hr_eq] at hr_le
  have h3wise : IsKWiseIndependentHash 3 (gfHash3 r xLen k) :=
    isKWiseIndependentHash_gfHash3 r xLen k (by omega) (by omega)
  have hxl : xStart + xLen ≤ m := by omega
  let S_B : Finset (Fin m → Bool) :=
    Finset.univ.filter fun z => BitString.equivFin m z ∈ B ∧ ψa.ofLp z ≠ 0
  let SX : Finset (Fin xLen → Bool) := S_B.image (sliceBits xStart xLen hxl)
  have hx_ne : ψa.ofLp x ≠ 0 := fun h0 => by
    rw [h0, norm_zero, zero_pow two_ne_zero] at hx_pos; exact lt_irrefl 0 hx_pos
  have hy_pos : 0 < ‖ψa.ofLp y‖ ^ 2 := lt_of_lt_of_le hx_pos hxy_le
  have hy_ne : ψa.ofLp y ≠ 0 := fun h0 => by
    rw [h0, norm_zero, zero_pow two_ne_zero] at hy_pos; exact lt_irrefl 0 hy_pos
  have hx_SX : sliceBits xStart xLen hxl x ∈ SX :=
    Finset.mem_image.mpr ⟨x, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hxB, hx_ne⟩, rfl⟩
  have hy_SX : sliceBits xStart xLen hxl y ∈ SX :=
    Finset.mem_image.mpr ⟨y, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hyB, hy_ne⟩, rfl⟩
  have hxy_slice : sliceBits xStart xLen hxl x ≠ sliceBits xStart xLen hxl y := fun h => by
    apply hxy; funext i
    by_cases hi : xStart ≤ i.val ∧ i.val < xStart + xLen
    · have hi' := congrFun h ⟨i.val - xStart, by omega⟩
      have hie : (⟨xStart + (i.val - xStart), by omega⟩ : Fin m) = i := Fin.ext (by dsimp; omega)
      simpa [sliceBits_apply, hie] using hi'
    · exact hagree i (by omega)
  have hxLen_pos : 0 < xLen := by
    by_contra h0; push Not at h0
    have hz : xLen = 0 := by omega
    subst hz; exact hxy_slice (funext fun i => i.elim0)
  have hSX_card : SX.card ≤ 2 ^ xLen := by
    calc SX.card ≤ Fintype.card (Fin xLen → Bool) := Finset.card_le_univ SX
      _ = 2 ^ xLen := by simp
  let GoodS : Finset (Fin (6 * 3 ^ r) → Bool) :=
    Finset.univ.filter fun s =>
      gfHash3 r xLen k s (sliceBits xStart xLen hxl x) =
        gfHash3 r xLen k s (sliceBits xStart xLen hxl y) ∧
      ∀ w ∈ SX, w ≠ sliceBits xStart xLen hxl x → w ≠ sliceBits xStart xLen hxl y →
        gfHash3 r xLen k s w ≠ gfHash3 r xLen k s (sliceBits xStart xLen hxl x)
  have hGoodS_dens : (1 / (4 * (2 ^ xLen : ℝ))) ≤ (GoodS.card : ℝ) / (2 : ℝ) ^ (6 * 3 ^ r) := by
    have hcol := unique_pair_collision_threeWise h3wise (by simp) SX hx_SX hy_SX hxy_slice
    have hcardR : Fintype.card (Fin k → Bool) = 2 * 2 ^ xLen := by
      simp [k, pow_succ']
    have hcardI : Fintype.card (Fin (6 * 3 ^ r) → Bool) = 2 ^ (6 * 3 ^ r) := by simp
    rw [hcardR] at hcol
    have hcol' : (1 / ((2 * 2 ^ xLen : ℕ) : ℝ)) *
          (1 - ((SX.card - 2 : ℕ) : ℝ) / ((2 * 2 ^ xLen : ℕ) : ℝ)) ≤
        (GoodS.card : ℝ) / (2 : ℝ) ^ (6 * 3 ^ r) := by
      refine hcol.trans_eq ?_
      simp only [dens, NNRat.cast_div, NNRat.cast_natCast, hcardI]
      congr 1
      · congr 1; congr 1; ext s; simp [GoodS]
      · simp only [Nat.cast_pow, Nat.cast_ofNat]
    have h2x_pos : (0 : ℝ) < (2 ^ xLen : ℝ) := by positivity
    have hSX_le : ((SX.card - 2 : ℕ) : ℝ) ≤ (2 ^ xLen : ℝ) := by
      have : SX.card - 2 ≤ 2 ^ xLen := by omega
      exact_mod_cast this
    have h2 : (1 / 2 : ℝ) ≤ 1 - ((SX.card - 2 : ℕ) : ℝ) / ((2 * 2 ^ xLen : ℕ) : ℝ) := by
      push_cast
      have : ((SX.card - 2 : ℕ) : ℝ) / (2 * (2 ^ xLen : ℝ)) ≤ 1 / 2 := by
        rw [div_le_div_iff₀ (by positivity) (by norm_num)]; linarith
      linarith
    have hprod : (1 / (4 * (2 ^ xLen : ℝ))) ≤
        (1 / ((2 * 2 ^ xLen : ℕ) : ℝ)) *
          (1 - ((SX.card - 2 : ℕ) : ℝ) / ((2 * 2 ^ xLen : ℕ) : ℝ)) := by
      push_cast
      have h1 : (1 / (4 * (2 ^ xLen : ℝ))) = (1 / (2 * (2 ^ xLen : ℝ))) * (1 / 2) := by ring
      rw [h1]
      exact mul_le_mul_of_nonneg_left (by push_cast at h2; exact h2) (by positivity)
    exact hprod.trans hcol'
  -- For each isolating seed `s ∈ GoodS`, pick its escape pair `(d_s, k_s) : Fin xLen × Fin 8`.
  have hseed_esc (s : Fin (6 * 3 ^ r) → Bool) (hs : s ∈ GoodS) :
      ∃ p : Fin xLen × Fin 8,
        ∀ (gs : List DQPGate) (ψ₀ : Qubits m) (_hψ₀ : ‖ψ₀‖ = 1) (a : ℕ),
          stateAt m gs ψ₀ a = ψa →
          (∀ j : ℕ, (hj : j <
              (hashEscapeStep hashGen xStart xLen k ancStart p.1.val p.2.val).length) →
            ∃ hlt : a + j < gs.length,
              gs[a + j]'hlt =
                (hashEscapeStep hashGen xStart xLen k ancStart p.1.val p.2.val)[j]'hj) →
          let seedStart := ancStart + k
          let seedLen := 6 * gfHalfDeg n
          let fwdCodes := hashFwdCodes hashGen xStart xLen k ancStart
          let a_mid := a + seedLen + fwdCodes.length
          let s' : Fin seedLen → Bool := fun j => s ⟨j.val, by
            have hj := j.isLt; dsimp only [seedLen, n] at hj; omega⟩
          let hseed : seedStart + seedLen ≤ m := by
            have := hOS_ge (xLen + (xLen + 1)); rw [hashInLen_eq] at this
            dsimp only [seedStart, seedLen, n, k]; omega
          let xs := classicalRun fwdCodes (patchBits seedStart seedLen hseed x s')
          let ys := classicalRun fwdCodes (patchBits seedStart seedLen hseed y s')
          (1 / 200 : ℝ) ≤ hvTrans T m gs ψ₀ a_mid (2 * p.1.val + 10)
            (BitString.equivFin m xs) (BitString.equivFin m ys) := by
    have hs_iso := (Finset.mem_filter.mp hs).2
    have hblk := hashStep_isolated_seed_block hOS_ge hcls htgt hsem hdisj hanc hB ψa hzero_anc
      x y hxy hxB hyB hagree hx_ne hy_ne hr_eq s ⟨hs_iso.1, fun z hzB hz_ne h1 h2 =>
        hs_iso.2 _ (Finset.mem_image.mpr ⟨z, Finset.mem_filter.mpr
          ⟨Finset.mem_univ _, hzB, hz_ne⟩, rfl⟩) h1 h2⟩
    dsimp only at hblk
    obtain ⟨d, kPhase, hesc⟩ := hvTrans_escapeSubround_pair_ge hM hI m xStart xLen hxl
      _ hblk.2.2.2.2.1 _ _ hblk.1 hblk.2.1 hblk.2.2.1 hblk.2.2.2.1 _ hblk.2.2.2.2.2.1
      (by rw [hblk.2.2.2.2.2.2.1, norm_mul, mul_pow, Complex.norm_real,
        Real.norm_of_nonneg (by positivity)]; positivity)
      (by rw [hblk.2.2.2.2.2.2.1, hblk.2.2.2.2.2.2.2, norm_mul, norm_mul, mul_pow, mul_pow]
          exact mul_le_mul_of_nonneg_left hxy_le (sq_nonneg _))
    refine ⟨(d, kPhase), fun gs ψ₀ hψ₀ a hψa hslice => ?_⟩
    dsimp only at hslice
    let seedStart := ancStart + k
    let seedLen := 6 * gfHalfDeg (xLen + k)
    let fwdCodes := hashFwdCodes hashGen xStart xLen k ancStart
    let a_mid := a + seedLen + fwdCodes.length
    have hL1 : (hadamardSeq seedStart seedLen).length = seedLen := length_hadamardSeq _ _
    have hL2 : (codesToDQPGates fwdCodes).length = fwdCodes.length := by simp [codesToDQPGates_eq]
    have hL3 : (escapeSubround xStart d.val kPhase.val).length = 2 * d.val + 10 :=
      length_escapeSubround _ _ _ (by omega)
    have hL4 : (codesToDQPGates fwdCodes.reverse).length = fwdCodes.length := by
      simp [codesToDQPGates_eq]
    have hL5 : (hadamardSeq seedStart seedLen).reverse.length = seedLen := by
      simp [length_hadamardSeq]
    have hL12 : (hadamardSeq seedStart seedLen ++ codesToDQPGates fwdCodes).length =
        seedLen + fwdCodes.length := by rw [List.length_append, hL1, hL2]
    have hL123 : (hadamardSeq seedStart seedLen ++ codesToDQPGates fwdCodes ++
        escapeSubround xStart d.val kPhase.val).length =
        seedLen + fwdCodes.length + (2 * d.val + 10) := by
      rw [List.length_append, hL12, hL3]
    have hL1234 : (hadamardSeq seedStart seedLen ++ codesToDQPGates fwdCodes ++
        escapeSubround xStart d.val kPhase.val ++ codesToDQPGates fwdCodes.reverse).length =
        seedLen + fwdCodes.length + (2 * d.val + 10) + fwdCodes.length := by
      rw [List.length_append, hL123, hL4]
    have hstep_len : (hashEscapeStep hashGen xStart xLen k ancStart d.val kPhase.val).length =
        seedLen + fwdCodes.length + (2 * d.val + 10) + fwdCodes.length + seedLen := by
      rw [hashEscapeStep_eq]; dsimp only; rw [List.length_append, hL1234, hL5]
    have hst_amid : stateAt m gs ψ₀ a_mid =
        stateAt m (codesToDQPGates fwdCodes)
          (stateAt m (hadamardSeq seedStart seedLen) ψa seedLen) fwdCodes.length := by
      have hst_sl : ∀ t ≤ (hashEscapeStep hashGen xStart xLen k ancStart d.val kPhase.val).length,
          stateAt m gs ψ₀ (a + t) =
            stateAt m (hashEscapeStep hashGen xStart xLen k ancStart d.val kPhase.val) ψa t := by
        intro t ht; induction t with
        | zero => exact hψa
        | succ t ih =>
          rw [show a + (t + 1) = (a + t) + 1 by omega]
          obtain ⟨hlt, hgt⟩ := hslice t (by omega)
          have htl : t < (hashEscapeStep hashGen xStart xLen k ancStart d.val kPhase.val).length :=
            by omega
          simp only [stateAt_succ, List.getElem?_eq_getElem hlt,
            List.getElem?_eq_getElem htl, ih (by omega), hgt]
      rw [show a_mid = a + (seedLen + fwdCodes.length) by dsimp only [a_mid]; omega,
        hst_sl (seedLen + fwdCodes.length) (by rw [hstep_len]; omega)]
      rw [hashEscapeStep_eq]; dsimp only
      rw [stateAt_append_left m _ _ ψa (by rw [hL1234]; omega),
        stateAt_append_left m _ _ ψa (by rw [hL123]; omega),
        stateAt_append_left m _ _ ψa (by rw [hL12]),
        show seedLen + fwdCodes.length = (hadamardSeq seedStart seedLen).length + fwdCodes.length
          by rw [hL1], stateAt_append_right, hL1]
    have hmid_slice : ∀ j : ℕ, (hj : j < 2 * d.val + 10) →
        ∃ hlt : a_mid + j < gs.length, gs[a_mid + j]'hlt =
          (escapeSubround xStart d.val kPhase.val)[j]'(by
            rw [length_escapeSubround _ _ _ (by omega)]; exact hj) := by
      intro j hj
      obtain ⟨hlt, hgj⟩ := hslice (seedLen + fwdCodes.length + j) (by rw [hstep_len]; omega)
      refine ⟨by dsimp only [a_mid]; omega, ?_⟩
      have hidx_eq : a_mid + j = a + (seedLen + fwdCodes.length + j) := by dsimp only [a_mid]; omega
      have hge' : gs[a_mid + j]'(by dsimp only [a_mid]; omega) =
          (hashEscapeStep hashGen xStart xLen k ancStart d.val kPhase.val)[
            seedLen + fwdCodes.length + j]'(by rw [hstep_len]; omega) := by
        simp only [hidx_eq]; exact hgj
      rw [hge']; simp only [hashEscapeStep_eq]
      rw [List.getElem_append_left (by rw [hL1234]; omega),
        List.getElem_append_left (by rw [hL123]; omega),
        List.getElem_append_right (by rw [hL12]; omega)]
      have hsub : seedLen + fwdCodes.length + j -
          (hadamardSeq seedStart seedLen ++ codesToDQPGates fwdCodes).length = j := by
        rw [hL12]; omega
      have hfin : (⟨seedLen + fwdCodes.length + j -
          (hadamardSeq seedStart seedLen ++ codesToDQPGates fwdCodes).length,
          by rw [hsub, hL3]; exact hj⟩ : Fin (escapeSubround xStart d.val kPhase.val).length) =
          ⟨j, by rw [hL3]; exact hj⟩ := Fin.ext hsub
      exact congrArg (fun idx : Fin (escapeSubround xStart d.val kPhase.val).length =>
        (escapeSubround xStart d.val kPhase.val)[idx.val]'idx.isLt) hfin
    exact hesc gs ψ₀ hψ₀ a_mid hst_amid hmid_slice
  -- Pigeonhole over `Fin xLen × Fin 8` to obtain a single `(d, kPhase)` covering `≥ |GoodS| / (8
  -- xLen)`.
  let pick : (Fin (6 * 3 ^ r) → Bool) → Fin xLen × Fin 8 := fun s =>
    if hs : s ∈ GoodS then (hseed_esc s hs).choose else (⟨0, hxLen_pos⟩, 0)
  have hpig : ∃ p : Fin xLen × Fin 8,
      GoodS.card ≤ (8 * xLen) * (GoodS.filter fun s => pick s = p).card := by
    by_contra hall; push Not at hall
    have hsum_lt : ∑ p : Fin xLen × Fin 8, (8 * xLen) * (GoodS.filter fun s => pick s = p).card <
        ∑ _p : Fin xLen × Fin 8, GoodS.card := by
      refine Finset.sum_lt_sum_of_nonempty ?_ fun p _ => hall p
      exact ⟨(⟨0, hxLen_pos⟩, 0), Finset.mem_univ _⟩
    rw [← Finset.mul_sum, Finset.sum_const, Finset.card_univ, Fintype.card_prod, Fintype.card_fin,
      Fintype.card_fin, nsmul_eq_mul] at hsum_lt
    have hpart : ∑ p : Fin xLen × Fin 8, (GoodS.filter fun s => pick s = p).card = GoodS.card := by
      rw [← Finset.card_biUnion (fun p₁ _ p₂ _ hne => Finset.disjoint_left.mpr fun s h1 h2 =>
        hne ((Finset.mem_filter.mp h1).2.symm.trans (Finset.mem_filter.mp h2).2))]
      congr 1; ext s; simp
    rw [hpart] at hsum_lt
    have heq : 8 * xLen * GoodS.card = xLen * 8 * GoodS.card := by ring
    rw [heq] at hsum_lt; exact lt_irrefl _ hsum_lt
  obtain ⟨⟨d, kPhase⟩, hcard_sub⟩ := hpig
  refine ⟨d, kPhase, fun gs ψ₀ hψ₀ a hψa hslice => ?_⟩
  let GoodS' := GoodS.filter fun s => pick s = (d, kPhase)
  have hfive := hvTrans_fiveSeg_ge_sum_seeds hM hI hOS_ge hcls htgt
    m xStart xLen k ancStart hdisj hanc (escapeSubround xStart d.val kPhase.val)
    (fun φ => by
      rw [length_escapeSubround _ _ _ (by omega)]
      exact stateAt_escapeSubround_self (by omega) (by omega) φ)
    gs hψ₀ hslice (by rw [hψa]; exact hzero_anc) x y (by rw [hψa]; exact hx_pos)
    (by rw [hψa]; exact hy_pos) r hr_eq GoodS' (1 / 200) ?_
  · have hdens' : (1 / (32 * (xLen : ℝ) * (2 ^ xLen : ℝ))) ≤
        (GoodS'.card : ℝ) / (2 : ℝ) ^ (6 * 3 ^ r) := by
      have hcast : (GoodS.card : ℝ) ≤ (8 * (xLen : ℝ)) * (GoodS'.card : ℝ) := by
        exact_mod_cast hcard_sub
      have h1 : ((GoodS.card : ℝ) / (2 : ℝ) ^ (6 * 3 ^ r)) / (8 * (xLen : ℝ)) ≤
          (GoodS'.card : ℝ) / (2 : ℝ) ^ (6 * 3 ^ r) := by
        rw [div_le_iff₀ (by positivity : (0 : ℝ) < 8 * (xLen : ℝ))]
        rw [div_mul_eq_mul_div, div_le_div_iff_of_pos_right (by positivity)]
        linarith
      calc (1 / (32 * (xLen : ℝ) * (2 ^ xLen : ℝ)))
          = (1 / (4 * (2 ^ xLen : ℝ))) / (8 * (xLen : ℝ)) := by field_simp; ring
        _ ≤ ((GoodS.card : ℝ) / (2 : ℝ) ^ (6 * 3 ^ r)) / (8 * (xLen : ℝ)) :=
            div_le_div_of_nonneg_right hGoodS_dens (by positivity)
        _ ≤ _ := h1
    calc (1 / (6400 * (xLen : ℝ) * (2 ^ xLen : ℝ)))
        = (1 / (32 * (xLen : ℝ) * (2 ^ xLen : ℝ))) * (1 / 200) := by ring
      _ ≤ ((GoodS'.card : ℝ) / (2 : ℝ) ^ (6 * 3 ^ r)) * (1 / 200) :=
          mul_le_mul_of_nonneg_right hdens' (by norm_num)
      _ ≤ _ := hfive
  · intro s hs'
    obtain ⟨hs, hpick⟩ := Finset.mem_filter.mp hs'
    dsimp only [pick] at hpick
    rw [dite_eq_left hs] at hpick
    have hspec := (hseed_esc s hs).choose_spec
    rw [hpick] at hspec
    rw [length_escapeSubround _ _ _ (by omega)]
    exact hspec gs ψ₀ hψ₀ a hψa hslice

/-! ### Part 4: Polynomial-Time Certificates for `hashJuggleStep` and `hashEscapeStep` -/

theorem computableInPolyTime_hadamardSeq :
    ComputableInPolyTime (fun p : ℕ × ℕ => hadamardSeq p.1 p.2)
      (encPair encUnary encUnary) (encList encDQPGate) := by
  let encIn := encPair encUnary encUnary
  have hs := fst encUnary encUnary
  have hd := snd encUnary encUnary
  have hgate : ComputableInPolyTime
      (fun q : (ℕ × ℕ) × ℕ => encDQPGateAux (.hadamard (q.1.1 + q.2)))
      (encPair encIn encUnary)
      (encPair encUnary (encPair encUnary (encPair encUnary encUnary))) := by
    have hp := fst encIn encUnary
    have hj := snd encIn encUnary
    exact (const 3).prod ((unary_add' (hs.comp hp) hj).prod ((const 0).prod (const 0)))
  exact (mapWithInput (range.comp hd) (hgate.of_enc_eq fun _ => rfl)).of_enc_eq fun _ => rfl

theorem computableInPolyTime_hadamardRound :
    ComputableInPolyTime (fun p : ℕ × ℕ => hadamardRound p.1 p.2)
      (encPair encUnary encUnary) (encList encDQPGate) :=
  (listAppend encDQPGate).comp
    (computableInPolyTime_hadamardSeq.prod
      ((listReverse encDQPGate).comp computableInPolyTime_hadamardSeq))

theorem computableInPolyTime_escapeSubround :
    ComputableInPolyTime (fun p : (ℕ × ℕ) × ℕ => escapeSubround p.1.1 p.1.2 p.2)
      (encPair (encPair encUnary encUnary) encUnary) (encList encDQPGate) := by
  let encIn := encPair (encPair encUnary encUnary) encUnary
  have h1 := fst (encPair encUnary encUnary) encUnary
  have hk := snd (encPair encUnary encUnary) encUnary
  have hs := (fst encUnary encUnary).comp h1
  have hd := (snd encUnary encUnary).comp h1
  have hsd := unary_add' hs hd
  have hfwd := computableInPolyTime_hadamardSeq.comp h1
  have hrev := (listReverse encDQPGate).comp hfwd
  have hTgate : ComputableInPolyTime (fun p : (ℕ × ℕ) × ℕ => DQPGate.phaseT (p.1.1 + p.1.2))
      encIn encDQPGate :=
    ((const 4).prod (hsd.prod ((const 0).prod (const 0)))).of_enc_eq fun _ => rfl
  have hHgate : ComputableInPolyTime (fun p : (ℕ × ℕ) × ℕ => DQPGate.hadamard (p.1.1 + p.1.2))
      encIn encDQPGate :=
    ((const 3).prod (hsd.prod ((const 0).prod (const 0)))).of_enc_eq fun _ => rfl
  have hTk := ComputableInPolyTime.replicate hk hTgate
  have hT8k := ComputableInPolyTime.replicate (unary_sub' (const 8) hk) hTgate
  have hHH : ComputableInPolyTime
      (fun p : (ℕ × ℕ) × ℕ => [DQPGate.hadamard (p.1.1 + p.1.2), DQPGate.hadamard (p.1.1 + p.1.2)])
      encIn (encList encDQPGate) :=
    (ComputableInPolyTime.cons encDQPGate).comp
      (hHgate.prod ((ComputableInPolyTime.cons encDQPGate).comp (hHgate.prod (const []))))
  have happ {f₁ f₂ : ((ℕ × ℕ) × ℕ) → List DQPGate}
      (h₁ : ComputableInPolyTime f₁ encIn (encList encDQPGate))
      (h₂ : ComputableInPolyTime f₂ encIn (encList encDQPGate)) :
      ComputableInPolyTime (fun a => f₁ a ++ f₂ a) encIn (encList encDQPGate) :=
    (listAppend encDQPGate).comp (h₁.prod h₂)
  exact (happ (happ (happ (happ hfwd hTk) hHH) hT8k) hrev).of_enc_eq fun _ => rfl

theorem computableInPolyTime_hashFwdCodes {hashGen : List Bool → List GateCode}
    (hgen_pt : ComputableInPolyTime hashGen encBits (encList encGateCode)) :
    ComputableInPolyTime (fun p : (ℕ × ℕ) × (ℕ × ℕ) => hashFwdCodes hashGen p.1.1 p.1.2 p.2.1 p.2.2)
      (encPair (encPair encUnary encUnary) (encPair encUnary encUnary)) (encList encGateCode) := by
  let encIn := encPair (encPair encUnary encUnary) (encPair encUnary encUnary)
  have h1 := fst (encPair encUnary encUnary) (encPair encUnary encUnary)
  have h2 := snd (encPair encUnary encUnary) (encPair encUnary encUnary)
  have hxStart := (fst encUnary encUnary).comp h1
  have hxLen := (snd encUnary encUnary).comp h1
  have hk := (fst encUnary encUnary).comp h2
  have hanc := (snd encUnary encUnary).comp h2
  have hraw := hgen_pt.comp (computableInPolyTime_hashParamBits.comp (hxLen.prod hk))
  have hmapW : ComputableInPolyTime
      (fun q : ((ℕ × ℕ) × (ℕ × ℕ)) × ℕ => hashWireMap q.1.1.1 q.1.1.2 q.1.2.2 q.2)
      (encPair encIn encUnary) encUnary := by
    have hq1 := fst encIn encUnary
    have hp := snd encIn encUnary
    have hlt := binary_lt' (unary_to_binary.comp hp) (unary_to_binary.comp (hxLen.comp hq1))
    exact (hlt.ite' (unary_add' (hxStart.comp hq1) hp)
      (unary_add' (hanc.comp hq1) (unary_sub' hp (hxLen.comp hq1)))).of_enc_eq fun q =>
        congrArg encUnary <| by
          dsimp only [Function.comp_apply]; rw [hashWireMap_eq]
          simp only [decide_eq_true_eq]
  have hremap : ComputableInPolyTime
      (fun q : ((ℕ × ℕ) × (ℕ × ℕ)) × GateCode =>
        remapGateCode (hashWireMap q.1.1.1 q.1.1.2 q.1.2.2) q.2)
      (encPair encIn encGateCode) encGateCode := by
    have hq1 := fst encIn encGateCode
    have hg := snd encIn encGateCode
    have hb := (fst encBool (encPair encUnary (encList encUnary))).comp hg
    have ht := (fst encUnary (encList encUnary)).comp
      ((snd encBool (encPair encUnary (encList encUnary))).comp hg)
    have hcs := (snd encUnary (encList encUnary)).comp
      ((snd encBool (encPair encUnary (encList encUnary))).comp hg)
    have ht' := hmapW.comp (hq1.prod ht)
    have hcs' := mapWithInput (f := fun q w => hashWireMap q.1.1.1 q.1.1.2 q.1.2.2 w) hcs
      ((hmapW.comp ((hq1.comp (fst (encPair encIn encGateCode) encUnary)).prod
        (snd (encPair encIn encGateCode) encUnary))).of_enc_eq fun _ => rfl)
    exact (hb.prod (ht'.prod hcs')).of_enc_eq fun _ => rfl
  exact (mapWithInput hraw hremap).of_enc_eq fun _ => rfl

theorem computableInPolyTime_hashJuggleStep {hashGen : List Bool → List GateCode}
    (hgen_pt : ComputableInPolyTime hashGen encBits (encList encGateCode)) :
    ComputableInPolyTime
      (fun p : (ℕ × ℕ) × (ℕ × ℕ) => hashJuggleStep hashGen p.1.1 p.1.2 p.2.1 p.2.2)
      (encPair (encPair encUnary encUnary) (encPair encUnary encUnary)) (encList encDQPGate) := by
  let encIn := encPair (encPair encUnary encUnary) (encPair encUnary encUnary)
  have h1 := fst (encPair encUnary encUnary) (encPair encUnary encUnary)
  have h2 := snd (encPair encUnary encUnary) (encPair encUnary encUnary)
  have hxLen := (snd encUnary encUnary).comp h1
  have hk := (fst encUnary encUnary).comp h2
  have hanc := (snd encUnary encUnary).comp h2
  have hseedStart := unary_add' hanc hk
  have hseedLen := unary_mul' (const 6) (computableInPolyTime_gfHalfDeg.comp (unary_add' hxLen hk))
  have hH := computableInPolyTime_hadamardSeq.comp (hseedStart.prod hseedLen)
  have hHrev := (listReverse encDQPGate).comp hH
  have hfwdC := computableInPolyTime_hashFwdCodes hgen_pt
  have hfwd := computableInPolyTime_codesToDQPGates hfwdC
  have hrev := computableInPolyTime_codesToDQPGates ((listReverse encGateCode).comp hfwdC)
  have hmid := computableInPolyTime_hadamardRound.comp h1
  have happ {f₁ f₂ : ((ℕ × ℕ) × (ℕ × ℕ)) → List DQPGate}
      (h₁ : ComputableInPolyTime f₁ encIn (encList encDQPGate))
      (h₂ : ComputableInPolyTime f₂ encIn (encList encDQPGate)) :
      ComputableInPolyTime (fun a => f₁ a ++ f₂ a) encIn (encList encDQPGate) :=
    (listAppend encDQPGate).comp (h₁.prod h₂)
  exact (happ (happ (happ (happ hH hfwd) hmid) hrev) hHrev).of_enc_eq fun _ => rfl

theorem computableInPolyTime_hashEscapeStep {hashGen : List Bool → List GateCode}
    (hgen_pt : ComputableInPolyTime hashGen encBits (encList encGateCode)) :
    ComputableInPolyTime
      (fun p : ((ℕ × ℕ) × (ℕ × ℕ)) × (ℕ × ℕ) =>
        hashEscapeStep hashGen p.1.1.1 p.1.1.2 p.1.2.1 p.1.2.2 p.2.1 p.2.2)
      (encPair (encPair (encPair encUnary encUnary) (encPair encUnary encUnary))
        (encPair encUnary encUnary)) (encList encDQPGate) := by
  let encA := encPair (encPair encUnary encUnary) (encPair encUnary encUnary)
  let encIn := encPair encA (encPair encUnary encUnary)
  have hp1 := fst encA (encPair encUnary encUnary)
  have hp2 := snd encA (encPair encUnary encUnary)
  have h1 := (fst (encPair encUnary encUnary) (encPair encUnary encUnary)).comp hp1
  have h2 := (snd (encPair encUnary encUnary) (encPair encUnary encUnary)).comp hp1
  have hxStart := (fst encUnary encUnary).comp h1
  have hxLen := (snd encUnary encUnary).comp h1
  have hk := (fst encUnary encUnary).comp h2
  have hanc := (snd encUnary encUnary).comp h2
  have hd := (fst encUnary encUnary).comp hp2
  have hkP := (snd encUnary encUnary).comp hp2
  have hseedStart := unary_add' hanc hk
  have hseedLen := unary_mul' (const 6) (computableInPolyTime_gfHalfDeg.comp (unary_add' hxLen hk))
  have hH := computableInPolyTime_hadamardSeq.comp (hseedStart.prod hseedLen)
  have hHrev := (listReverse encDQPGate).comp hH
  have hfwdC := (computableInPolyTime_hashFwdCodes hgen_pt).comp hp1
  have hfwd := computableInPolyTime_codesToDQPGates hfwdC
  have hrev := computableInPolyTime_codesToDQPGates ((listReverse encGateCode).comp hfwdC)
  have hmid := computableInPolyTime_escapeSubround.comp ((hxStart.prod hd).prod hkP)
  have happ {f₁ f₂ : (((ℕ × ℕ) × (ℕ × ℕ)) × (ℕ × ℕ)) → List DQPGate}
      (h₁ : ComputableInPolyTime f₁ encIn (encList encDQPGate))
      (h₂ : ComputableInPolyTime f₂ encIn (encList encDQPGate)) :
      ComputableInPolyTime (fun a => f₁ a ++ f₂ a) encIn (encList encDQPGate) :=
    (listAppend encDQPGate).comp (h₁.prod h₂)
  exact (happ (happ (happ (happ hH hfwd) hmid) hrev) hHrev).of_enc_eq fun _ => rfl

end Papers.arxiv_2403_02543
