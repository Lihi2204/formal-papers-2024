module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Justin Yirka, "Even quantum advice is
   unlikely to solve PP", arXiv:2403.09994 (v2), https://arxiv.org/abs/2403.09994, DOI:
   https://doi.org/10.4086/toc.2025.v021a007. Original paper copyright (c) 2024 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2403_09994.EvalPermHelpers

import CslibFrontier.Computability.Circuit.Quantum.Controlled
import CslibFrontier.Computability.Complexity.Classes.QMA.Amplification
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.BitString
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.List
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.Binary
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Uniform Binary-Search Permanent Evaluation Subroutine (`EvalPerm`)

Constructs the polynomial-time uniform Hadamard–Toffoli subroutine `exists_evalPermSubroutine`
evaluating `NatPermanent A % p` via `bT(n)` MSB-to-LSB binary search queries to an amplified
`BQP/qpoly` verifier for `fixedPermGELang`, proved strictly under standard Lean axioms (`propext`,
`Classical.choice`, `Quot.sound`).
-/

public section

namespace Papers.arxiv_2403_09994

open Cslib Cslib.Complexity Cslib.Quantum Cslib.Quantum.GateCode Finset
open PaperLib PaperLib.Computability PaperLib.Computability.Complexity
  PaperLib.Computability.Quantum
open _root_.Turing.MultiTapeTM
  (ComputableInPolyTime encBits encBool encList encNat encPair encUnary)

/-- **Existence of the uniform `EvalPerm` quantum subroutine**: given a `BQP/qpoly` verifier
`(U, ψ)` deciding `fixedPermGELang` and polynomial-time unary parameter sequences
`(N, bP, bT, eAmp)` with `1 ≤ N n` and `1 ≤ bP n`, there exists a polynomial-time uniform
Hadamard–Toffoli circuit family `(W_eval, advLen, inBase, outBase, gs_eval)` with
`advBase = L_q n` and honest unit advice `Ψ_honest n : Qubits (advLen n)` such that:
1. `gs_eval n` never modifies the input register `inBase n .. inBase n + inLen n - 1` (acting
   block-diagonally on each basis input `xIn : Fin (inLen n) → Bool`);
2. on `Ψ_honest n` and any valid `(p, A)` (`0 < p < 2 ^ bP n`, `A` an `N n × N n` matrix with
   entries `< 2 ^ bP n` and `NatPermanent A < 2 ^ bT n`), the probability that `out_reg` differs
   from `BitString.lowBits (bP n) (NatPermanent A % p)` is at most
   `2 * (bT n : ℝ) * Real.sqrt (((2 : ℝ) ^ eAmp n)⁻¹)`. -/
theorem exists_evalPermSubroutine
    (U : UniformVerifierFamily) (ψ : ∀ m : ℕ, Qubits (U.witnessLength m))
    (hψ_unit : ∀ m, ‖ψ m‖ = 1)
    (hU_dec : ∀ w : List Bool,
      (w ∈ fixedPermGELang → 2 / 3 ≤ U.acceptProb w (ψ w.length)) ∧
      (w ∉ fixedPermGELang → U.acceptProb w (ψ w.length) ≤ 1 / 3))
    {N bP bT eAmp : ℕ → ℕ}
    (hN : ComputableInPolyTime N encUnary encUnary)
    (hbP : ComputableInPolyTime bP encUnary encUnary)
    (hbT : ComputableInPolyTime bT encUnary encUnary)
    (heAmp : ComputableInPolyTime eAmp encUnary encUnary) :
    ∃ (W_eval advBase advLen inBase outBase : ℕ → ℕ)
      (gs_eval : ℕ → List GateCode)
      (Ψ_honest : ∀ n, Qubits (advLen n))
      (hbounds : ∀ n, advBase n + advLen n ≤ inBase n ∧
        inBase n + (bP n + N n * N n * bP n) ≤ outBase n ∧
        outBase n + bP n ≤ W_eval n),
      ComputableInPolyTime W_eval encUnary encUnary ∧
      ComputableInPolyTime advBase encUnary encUnary ∧
      ComputableInPolyTime advLen encUnary encUnary ∧
      ComputableInPolyTime inBase encUnary encUnary ∧
      ComputableInPolyTime outBase encUnary encUnary ∧
      ComputableInPolyTime gs_eval encUnary (encList encGateCode) ∧
      (∀ n, ∀ g ∈ gs_eval n, WellFormed (W_eval n) g) ∧
      (∀ n, ‖Ψ_honest n‖ = 1) ∧
      -- Block-diagonality on the input register `inBase .. inBase + inLen - 1`:
      (∀ (n : ℕ) (g : GateCode), g ∈ gs_eval n →
        ∀ i : Fin (bP n + N n * N n * bP n), target g ≠ inBase n + i.val) ∧
      -- Honest-advice accuracy bound:
      ∀ (n : ℕ) (p : ℕ) (A : List (List ℕ)),
        0 < p → p < 2 ^ bP n → A.length = N n →
        (∀ i < N n, (A.getD i []).length = N n) →
        (∀ i < N n, ∀ j < N n, (A.getD i []).getD j 0 < 2 ^ bP n) →
        NatPermanent A < 2 ^ bT n →
        let inLen := bP n + N n * N n * bP n
        let eAdv : Fin (advLen n) ↪ Fin (W_eval n) :=
          blockEmb (advBase n) (by have := hbounds n; omega)
        let inBits : List Bool := encModMat (N n) (bP n) p A
        let bg : Fin (W_eval n) → Bool := fun w ↦
          if inBase n ≤ w.val ∧ w.val < inBase n + inLen then
            inBits.getD (w.val - inBase n) false
          else false
        let outTrue := BitString.lowBits (bP n) (NatPermanent A % p)
        measureProb
          (Circuit.eval (Circuit.ofCodes (W_eval n) (gs_eval n))
            (embedState eAdv bg (Ψ_honest n)))
          (univ.filter fun y : Fin (W_eval n) → Bool ↦
            ¬ ∀ j : Fin (bP n),
              y ⟨outBase n + j.val, by have := j.2; have := hbounds n; omega⟩ =
                outTrue.getD j.val false) ≤
          2 * (bT n : ℝ) * Real.sqrt (((2 : ℝ) ^ eAmp n)⁻¹) := by
  -- 1. Uniform amplified query parameters at instance size `n`.
  let inLen (n : ℕ) : ℕ := bP n + N n * N n * bP n
  let L_q (n : ℕ) : ℕ :=
    2 * (encPair encUnary (encPair encUnary encUnary) (N n, (bP n, bT n))).length + 1 +
      (N n * (N n * bP n) + bT n)
  let R_amp (n : ℕ) : ℕ := 6 * eAmp n
  let advLen (n : ℕ) : ℕ := 2 * R_amp n * U.witnessLength (L_q n)
  let W_base (n : ℕ) : ℕ := U.width (L_q n) + advLen n
  let W_amp (n : ℕ) : ℕ := Amplify.width (W_base n) (2 * R_amp n) (R_amp n)
  let gs_amp (n : ℕ) : List GateCode :=
    QMAAmplify.codes (L_q n) (U.witnessLength (L_q n)) (W_base n) (R_amp n) (U.gates (L_q n))
  have add_poly {f g : ℕ → ℕ}
      (hf : ComputableInPolyTime f encUnary encUnary)
      (hg : ComputableInPolyTime g encUnary encUnary) :
      ComputableInPolyTime (fun n ↦ f n + g n) encUnary encUnary :=
    ComputableInPolyTime.unary_add.comp (hf.prod hg)
  have mul_poly {f g : ℕ → ℕ}
      (hf : ComputableInPolyTime f encUnary encUnary)
      (hg : ComputableInPolyTime g encUnary encUnary) :
      ComputableInPolyTime (fun n ↦ f n * g n) encUnary encUnary :=
    ComputableInPolyTime.unary_mul.comp (hf.prod hg)
  have hinLen_poly : ComputableInPolyTime inLen encUnary encUnary :=
    add_poly hbP (mul_poly (mul_poly hN hN) hbP)
  have hLq_poly : ComputableInPolyTime L_q encUnary encUnary := by
    have hhdr : ComputableInPolyTime
        (fun n ↦ (encPair encUnary (encPair encUnary encUnary) (N n, (bP n, bT n))).length)
        encUnary encUnary := by
      have hpair := hN.prod (hbP.prod hbT)
      have henc := (ComputableInPolyTime.of_eq
        (f := encPair encUnary (encPair encUnary encUnary)) (encOut := encBits)
        fun _ ↦ rfl).comp hpair
      exact ComputableInPolyTime.length_bits.comp henc
    exact add_poly (add_poly (mul_poly (.const 2) hhdr) (.const 1))
      (add_poly (mul_poly hN (mul_poly hN hbP)) hbT)
  have hR_poly : ComputableInPolyTime R_amp encUnary encUnary := mul_poly (.const 6) heAmp
  have hadvLen_poly : ComputableInPolyTime advLen encUnary encUnary :=
    mul_poly (mul_poly (.const 2) hR_poly) (U.computableInPolyTime_witnessLength.comp hLq_poly)
  have hWbase_poly : ComputableInPolyTime W_base encUnary encUnary :=
    add_poly (U.computableInPolyTime_width.comp hLq_poly) hadvLen_poly
  have hWamp_poly : ComputableInPolyTime W_amp encUnary encUnary := by
    have hAmpW_fn {f g h : ℕ → ℕ}
        (hf : ComputableInPolyTime f encUnary encUnary)
        (hg : ComputableInPolyTime g encUnary encUnary)
        (hh : ComputableInPolyTime h encUnary encUnary) :
        ComputableInPolyTime (fun n ↦ Amplify.width (f n) (g n) (h n)) encUnary encUnary := by
      simp only [Amplify.width, Amplify.base]; fun_prop
    exact hAmpW_fn hWbase_poly (mul_poly (.const 2) hR_poly) hR_poly
  have hgsAmp_poly : ComputableInPolyTime gs_amp encUnary (encList encGateCode) := by
    have hwit := U.computableInPolyTime_witnessLength.comp hLq_poly
    have hgsU := U.computableInPolyTime_gates.comp hLq_poly
    exact QMAAmplify.computableInPolyTime_codes hLq_poly hwit hWbase_poly hR_poly hgsU
  -- 2. Compile `buildQuery(n, s)` and `reduceModP(n)` via `exists_cleanReversibleFamily`.
  let qFun (p : (ℕ × ℕ) × List Bool) : List Bool :=
    let n := p.1.1
    let s := p.1.2
    let inBits := p.2.take (inLen n)
    let ansBits := p.2.drop (inLen n)
    let A := (decModMat (N n) (bP n) inBits).2
    let T := msbPrefixVal s (bT n) ansBits + 2 ^ (bT n - 1 - s)
    encFixedPermQuery (N n) (bP n) (bT n) A T
  have hqFun_poly :
      ComputableInPolyTime qFun (encPair (encPair encUnary encUnary) encBits) encBits := by
    let encIn := encPair (encPair encUnary encUnary) encBits
    have hn : ComputableInPolyTime (fun p : (ℕ × ℕ) × List Bool ↦ p.1.1) encIn encUnary :=
      (ComputableInPolyTime.fst (encPair encUnary encUnary) encBits).fst'
    have hs : ComputableInPolyTime (fun p : (ℕ × ℕ) × List Bool ↦ p.1.2) encIn encUnary :=
      (ComputableInPolyTime.fst (encPair encUnary encUnary) encBits).snd'
    have hbs : ComputableInPolyTime (fun p : (ℕ × ℕ) × List Bool ↦ p.2) encIn encBits :=
      ComputableInPolyTime.snd (encPair encUnary encUnary) encBits
    have hNn := hN.comp hn
    have hbPn := hbP.comp hn
    have hbTn := hbT.comp hn
    have hinLen_n := hinLen_poly.comp hn
    have hinBits := ComputableInPolyTime.bitsTakeWithInput hbs hinLen_n
    have hansBits := ComputableInPolyTime.bitsDropWithInput hbs hinLen_n
    have hA := (computableInPolyTime_decModMat hNn hbPn hinBits).snd'
    have hpref := computableInPolyTime_msbPrefixVal hs hbTn hansBits
    have hpow := ComputableInPolyTime.binary_two_pow.comp
      (ComputableInPolyTime.unary_sub.comp
        ((ComputableInPolyTime.unary_sub.comp (hbTn.prod (.const 1))).prod hs))
    have hT := ComputableInPolyTime.binary_add' hpref hpow
    exact computableInPolyTime_encFixedPermQuery hNn hbPn hbTn hA hT
  obtain ⟨outStartQ, revWQ, revGsQ, houtStartQ_poly, hrevWQ_poly, hrevGsQ_poly, hQ_bounds,
      hQ_cl, hQ_tgt, hQ_sem⟩ :=
    exists_cleanReversibleFamily (α := ℕ × ℕ) (enc := encPair encUnary encUnary)
      (nIn := fun p ↦ inLen p.1 + bT p.1) (nOut := fun p ↦ L_q p.1) (F := qFun)
      (ComputableInPolyTime.unary_add.comp
        ((hinLen_poly.comp (.fst encUnary encUnary)).prod (hbT.comp (.fst encUnary encUnary))))
      (hLq_poly.comp (.fst encUnary encUnary)) hqFun_poly
  let modFun (p : ℕ × List Bool) : List Bool :=
    let n := p.1
    let inBits := p.2.take (inLen n)
    let ansBits := p.2.drop (inLen n)
    let modP := (decModMat (N n) (bP n) inBits).1
    let V := msbToNat (bT n) ansBits
    BitString.lowBits (bP n) (V % modP)
  have hmodFun_poly : ComputableInPolyTime modFun (encPair encUnary encBits) encBits := by
    let encIn := encPair encUnary encBits
    have hn : ComputableInPolyTime (fun p : ℕ × List Bool ↦ p.1) encIn encUnary :=
      ComputableInPolyTime.fst encUnary encBits
    have hbs : ComputableInPolyTime (fun p : ℕ × List Bool ↦ p.2) encIn encBits :=
      ComputableInPolyTime.snd encUnary encBits
    have hNn := hN.comp hn
    have hbPn := hbP.comp hn
    have hbTn := hbT.comp hn
    have hinLen_n := hinLen_poly.comp hn
    have hinBits := ComputableInPolyTime.bitsTakeWithInput hbs hinLen_n
    have hansBits := ComputableInPolyTime.bitsDropWithInput hbs hinLen_n
    have hmodP := (computableInPolyTime_decModMat hNn hbPn hinBits).fst'
    have hV : ComputableInPolyTime
        (fun p : ℕ × List Bool ↦ msbToNat (bT p.1) (p.2.drop (inLen p.1))) encIn encNat := by
      convert computableInPolyTime_msbPrefixVal hbTn hbTn hansBits using 1
      funext p; exact msbToNat_eq (bT p.1) (p.2.drop (inLen p.1))
    have hrem : ComputableInPolyTime
        (fun p : ℕ × List Bool ↦
          msbToNat (bT p.1) (p.2.drop (inLen p.1)) %
            (decModMat (N p.1) (bP p.1) (p.2.take (inLen p.1))).1) encIn encNat :=
      ComputableInPolyTime.binary_mod.comp (hV.prod hmodP)
    exact ComputableInPolyTime.bitsLow hbPn hrem
  obtain ⟨outStartM, revWM, revGsM, houtStartM_poly, hrevWM_poly, hrevGsM_poly, hM_bounds,
      hM_cl, hM_tgt, hM_sem⟩ :=
    exists_cleanReversibleFamily (α := ℕ) (enc := encUnary)
      (nIn := fun n ↦ inLen n + bT n) (nOut := bP) (F := modFun)
      (add_poly hinLen_poly hbT) hbP hmodFun_poly
  -- 3. Uniform wire layout for `EvalPerm` at parameter `n`.
  let ansBase (n : ℕ) : ℕ := W_amp n
  let inBase (n : ℕ) : ℕ := ansBase n + bT n
  let outBase (n : ℕ) : ℕ := inBase n + inLen n
  let scrBase (n : ℕ) : ℕ := outBase n + bP n
  let maxScrQ (n : ℕ) : ℕ := ((List.range (bT n)).map fun s ↦ outStartQ (n, s)).sum
  let W_eval (n : ℕ) : ℕ := scrBase n + maxScrQ n + outStartM n + 1
  -- Wire relabelings for `buildQuery(n, s)` and `reduceModP(n)`.
  let mapQ (n s w : ℕ) : ℕ :=
    if w < inLen n then inBase n + w
    else if w < inLen n + bT n then ansBase n + (w - inLen n)
    else if w < outStartQ (n, s) then scrBase n + (w - (inLen n + bT n))
    else w - outStartQ (n, s)
  let mapM (n w : ℕ) : ℕ :=
    if w < inLen n then inBase n + w
    else if w < inLen n + bT n then ansBase n + (w - inLen n)
    else if w < outStartM n then scrBase n + (w - (inLen n + bT n))
    else outBase n + (w - outStartM n)
  let stepCodes (n s : ℕ) : List GateCode :=
    let qGs := (revGsQ (n, s)).map (relabelGate (mapQ n s))
    qGs ++ recordAndUncomputeCodes 0 (ansBase n + s) (gs_amp n) ++ qGs.reverse
  let gs_eval (n : ℕ) : List GateCode :=
    ((List.range (bT n)).flatMap (stepCodes n)) ++ (revGsM n).map (relabelGate (mapM n))
  let Ψ_honest (n : ℕ) : Qubits (advLen n) :=
    tensorPowerQubits (2 * R_amp n) (U.witnessLength (L_q n)) (ψ (L_q n))
  -- 4. Elementary width & well-formedness facts.
  have hLq_add_adv_le (n : ℕ) : L_q n + advLen n ≤ W_amp n := by
    have hle := U.le_width (L_q n)
    exact QMAAmplify.witBlock_le (W := W_base n) (by dsimp [W_base, advLen]; omega)
  have hWamp_pos (n : ℕ) : 0 < W_amp n :=
    QMAAmplify.lt_width_of_lt (Nat.lt_of_lt_of_le (U.width_pos (L_q n)) (Nat.le_add_right _ _))
  have hgsAmp_wf (n : ℕ) : ∀ g ∈ gs_amp n, WellFormed (W_amp n) g := by
    intro g hg
    have hw := U.width_pos (L_q n)
    have hle := U.le_width (L_q n)
    have hwit := U.add_witnessLength_le (L_q n)
    have hmono : ∀ g, WellFormed (U.width (L_q n)) g → WellFormed (W_base n) g := by
      rintro ⟨_ | _, t, cs⟩ hg
      · exact ⟨hg.1, hg.2.1, fun i hi ↦ (hg.2.2 i hi).trans_le (Nat.le_add_right _ _)⟩
      · exact ⟨hg.1.trans_le (Nat.le_add_right _ _), hg.2⟩
    dsimp only [gs_amp] at hg
    rw [QMAAmplify.codes_eq] at hg
    rcases List.mem_append.mp hg with hg | hg
    · rcases List.mem_append.mp hg with hg | hg
      · exact (QMAAmplify.isClassical_moveCodes (by dsimp [W_base, advLen]; omega) g hg).2
      · exact (Amplify.isClassical_copyCodes (t := R_amp n) (by dsimp [W_base, advLen]; omega)
          (by dsimp [W_base]; omega) g hg).2
    rcases List.mem_append.mp hg with hg | hg
    · obtain ⟨j, hj, hg⟩ := List.mem_flatMap.mp hg
      obtain ⟨g', hg', rfl⟩ := List.mem_map.mp hg
      have := Amplify.block_le_width (w := W_base n) (k := 2 * R_amp n) (t := R_amp n)
        (List.mem_range.mp hj)
      exact (hmono g' (U.wellFormed (L_q n) g' hg')).shift (by omega)
    · exact (Amplify.isClassical_counter_swap (w := W_base n) (k := 2 * R_amp n) (t := R_amp n)
        (by dsimp [W_base]; omega) g hg).2
  have houtStartQ_le (n s : ℕ) (hs : s < bT n) : outStartQ (n, s) ≤ maxScrQ n := by
    dsimp only [maxScrQ]
    exact List.le_sum_of_mem (List.mem_map.mpr ⟨s, List.mem_range.mpr hs, rfl⟩)
  have hmapQ_lt (n s : ℕ) (hs : s < bT n) (w : ℕ) (hw : w < revWQ (n, s)) :
      mapQ n s w < W_eval n := by
    have hb := hQ_bounds (n, s); dsimp only at hb
    have hle := houtStartQ_le n s hs
    have hLq_le := hLq_add_adv_le n
    dsimp only [mapQ, W_eval, scrBase, outBase, inBase, ansBase]
    split_ifs <;> omega
  have hmapQ_inj (n s : ℕ) (hs : s < bT n) (w₁ : ℕ) (hw₁ : w₁ < revWQ (n, s))
      (w₂ : ℕ) (hw₂ : w₂ < revWQ (n, s)) (heq : mapQ n s w₁ = mapQ n s w₂) : w₁ = w₂ := by
    have hb := hQ_bounds (n, s); dsimp only at hb
    have hle := houtStartQ_le n s hs
    have hLq_le := hLq_add_adv_le n
    dsimp only [mapQ, scrBase, outBase, inBase, ansBase] at heq
    split_ifs at heq <;> omega
  have hmapM_lt (n w : ℕ) (hw : w < revWM n) : mapM n w < W_eval n := by
    have hb := hM_bounds n
    dsimp only [mapM, W_eval, scrBase, outBase, inBase, ansBase]
    split_ifs <;> omega
  have hmapM_inj (n w₁ : ℕ) (hw₁ : w₁ < revWM n) (w₂ : ℕ) (hw₂ : w₂ < revWM n)
      (heq : mapM n w₁ = mapM n w₂) : w₁ = w₂ := by
    have hb := hM_bounds n
    dsimp only [mapM, scrBase, outBase, inBase, ansBase] at heq
    split_ifs at heq <;> omega
  -- 5. Polytime certificates for `W_eval`, `gs_eval`, etc.
  have hmaxScrQ_poly : ComputableInPolyTime maxScrQ encUnary encUnary := by
    have hflat : ComputableInPolyTime
        (fun n ↦ (List.range (bT n)).flatMap fun s ↦ encUnary (outStartQ (n, s)))
        encUnary encBits :=
      ComputableInPolyTime.flatMapToBitsWithInput (ComputableInPolyTime.range.comp hbT)
        ((ComputableInPolyTime.of_eq (f := encUnary) (encOut := encBits) fun _ ↦ rfl).comp
          houtStartQ_poly)
    convert ComputableInPolyTime.length_bits.comp hflat using 1
    funext n
    change maxScrQ n = ((List.range (bT n)).flatMap fun s ↦ encUnary (outStartQ (n, s))).length
    dsimp only [maxScrQ]
    rw [List.length_flatMap]
    congr 1
    refine List.map_congr_left fun s _ ↦ ?_
    exact (List.length_replicate (n := outStartQ (n, s)) (a := true)).symm
  have hWeval_poly : ComputableInPolyTime W_eval encUnary encUnary :=
    add_poly (add_poly (add_poly (add_poly (add_poly (add_poly hWamp_poly hbT) hinLen_poly) hbP)
      hmaxScrQ_poly) houtStartM_poly) (.const 1)
  have hmapQ_poly : ComputableInPolyTime
      (fun r : (ℕ × ℕ) × ℕ ↦ mapQ r.1.1 r.1.2 r.2)
      (encPair (encPair encUnary encUnary) encUnary) encUnary := by
    let encP := encPair encUnary encUnary
    let encR := encPair encP encUnary
    have hadd {f g : (ℕ × ℕ) × ℕ → ℕ} (hf : ComputableInPolyTime f encR encUnary)
        (hg : ComputableInPolyTime g encR encUnary) :=
      ComputableInPolyTime.unary_add.comp (hf.prod hg)
    have hsub {f g : (ℕ × ℕ) × ℕ → ℕ} (hf : ComputableInPolyTime f encR encUnary)
        (hg : ComputableInPolyTime g encR encUnary) :=
      ComputableInPolyTime.unary_sub.comp (hf.prod hg)
    have hlt {f g : (ℕ × ℕ) × ℕ → ℕ} (hf : ComputableInPolyTime f encR encUnary)
        (hg : ComputableInPolyTime g encR encUnary) :=
      ComputableInPolyTime.unary_lt.comp (hf.prod hg)
    have hw : ComputableInPolyTime (fun r : (ℕ × ℕ) × ℕ ↦ r.2) encR encUnary :=
      ComputableInPolyTime.snd encP encUnary
    have hin := hinLen_poly.comp ((ComputableInPolyTime.fst encP encUnary).fst')
    have hbT' := hbT.comp ((ComputableInPolyTime.fst encP encUnary).fst')
    have hamp := hWamp_poly.comp ((ComputableInPolyTime.fst encP encUnary).fst')
    have hbP' := hbP.comp ((ComputableInPolyTime.fst encP encUnary).fst')
    have hos := houtStartQ_poly.comp (ComputableInPolyTime.fst encP encUnary)
    have hinB := hadd hamp hbT'
    have hscrB := hadd (hadd hinB hin) hbP'
    convert (hlt hw hin).ite' (hadd hinB hw)
      ((hlt hw (hadd hin hbT')).ite' (hadd hamp (hsub hw hin))
        ((hlt hw hos).ite' (hadd hscrB (hsub hw (hadd hin hbT'))) (hsub hw hos))) using 1
    funext r; simp [mapQ, scrBase, outBase, inBase, ansBase]
  have hmapM_poly : ComputableInPolyTime
      (fun r : ℕ × ℕ ↦ mapM r.1 r.2) (encPair encUnary encUnary) encUnary := by
    let encR := encPair encUnary encUnary
    have hadd {f g : ℕ × ℕ → ℕ} (hf : ComputableInPolyTime f encR encUnary)
        (hg : ComputableInPolyTime g encR encUnary) :=
      ComputableInPolyTime.unary_add.comp (hf.prod hg)
    have hsub {f g : ℕ × ℕ → ℕ} (hf : ComputableInPolyTime f encR encUnary)
        (hg : ComputableInPolyTime g encR encUnary) :=
      ComputableInPolyTime.unary_sub.comp (hf.prod hg)
    have hlt {f g : ℕ × ℕ → ℕ} (hf : ComputableInPolyTime f encR encUnary)
        (hg : ComputableInPolyTime g encR encUnary) :=
      ComputableInPolyTime.unary_lt.comp (hf.prod hg)
    have hw : ComputableInPolyTime (fun r : ℕ × ℕ ↦ r.2) encR encUnary :=
      ComputableInPolyTime.snd encUnary encUnary
    have hin := hinLen_poly.comp (ComputableInPolyTime.fst encUnary encUnary)
    have hbT' := hbT.comp (ComputableInPolyTime.fst encUnary encUnary)
    have hamp := hWamp_poly.comp (ComputableInPolyTime.fst encUnary encUnary)
    have hbP' := hbP.comp (ComputableInPolyTime.fst encUnary encUnary)
    have hos := houtStartM_poly.comp (ComputableInPolyTime.fst encUnary encUnary)
    have hinB := hadd hamp hbT'
    have houtB := hadd hinB hin
    have hscrB := hadd houtB hbP'
    convert (hlt hw hin).ite' (hadd hinB hw)
      ((hlt hw (hadd hin hbT')).ite' (hadd hamp (hsub hw hin))
        ((hlt hw hos).ite' (hadd hscrB (hsub hw (hadd hin hbT'))) (hadd houtB (hsub hw hos))))
      using 1
    funext r; simp [mapM, scrBase, outBase, inBase, ansBase]
  have hstep_poly : ComputableInPolyTime (fun p : ℕ × ℕ ↦ stepCodes p.1 p.2)
      (encPair encUnary encUnary) (encList encGateCode) := by
    have hqGs : ComputableInPolyTime
        (fun p : ℕ × ℕ ↦ (revGsQ p).map (relabelGate (mapQ p.1 p.2)))
        (encPair encUnary encUnary) (encList encGateCode) :=
      ComputableInPolyTime.mapWithInput hrevGsQ_poly
        (computableInPolyTime_relabelGate (f := fun (p : ℕ × ℕ) (w : ℕ) ↦ mapQ p.1 p.2 w)
          hmapQ_poly)
    have hrec : ComputableInPolyTime
        (fun p : ℕ × ℕ ↦ recordAndUncomputeCodes 0 (ansBase p.1 + p.2) (gs_amp p.1))
        (encPair encUnary encUnary) (encList encGateCode) :=
      computableInPolyTime_recordAndUncomputeCodes (.const 0)
        (ComputableInPolyTime.unary_add.comp
          ((hWamp_poly.comp (.fst encUnary encUnary)).prod (.snd encUnary encUnary)))
        (hgsAmp_poly.comp (ComputableInPolyTime.fst encUnary encUnary))
    exact (ComputableInPolyTime.listAppend encGateCode).comp
      (((ComputableInPolyTime.listAppend encGateCode).comp (hqGs.prod hrec)).prod
        ((ComputableInPolyTime.listReverse encGateCode).comp hqGs))
  have hgsEval_poly : ComputableInPolyTime gs_eval encUnary (encList encGateCode) := by
    have hloop : ComputableInPolyTime
        (fun n ↦ (List.range (bT n)).flatMap (stepCodes n)) encUnary (encList encGateCode) :=
      ComputableInPolyTime.flatMapWithInput (ComputableInPolyTime.range.comp hbT) hstep_poly
    have hmod : ComputableInPolyTime (fun n ↦ (revGsM n).map (relabelGate (mapM n)))
        encUnary (encList encGateCode) :=
      ComputableInPolyTime.mapWithInput hrevGsM_poly (computableInPolyTime_relabelGate hmapM_poly)
    exact (ComputableInPolyTime.listAppend encGateCode).comp (hloop.prod hmod)
  -- 6. Well-formedness and target avoidance of `gs_eval n`.
  have hstep_wf (n s : ℕ) (hs : s < bT n) :
      ∀ g ∈ stepCodes n s, WellFormed (W_eval n) g := by
    intro g hg
    simp only [stepCodes, List.mem_append, List.mem_reverse] at hg
    rcases hg with (hg | hg) | hg
    · obtain ⟨g₀, hg₀, rfl⟩ := List.mem_map.mp hg
      exact wellFormed_relabelGate (hmapQ_lt n s hs) (hmapQ_inj n s hs) (hQ_cl (n, s) g₀ hg₀).2
    · exact wellFormed_recordAndUncomputeCodes (Wsub := W_amp n) (Wtot := W_eval n)
        (by dsimp [W_eval, scrBase, outBase, inBase, ansBase]; omega) (hWamp_pos n)
        (by dsimp [ansBase]; omega) (by dsimp [W_eval, scrBase, outBase, inBase, ansBase]; omega)
        (hgsAmp_wf n) g hg
    · obtain ⟨g₀, hg₀, rfl⟩ := List.mem_map.mp hg
      exact wellFormed_relabelGate (hmapQ_lt n s hs) (hmapQ_inj n s hs) (hQ_cl (n, s) g₀ hg₀).2
  have hgsEval_wf (n : ℕ) : ∀ g ∈ gs_eval n, WellFormed (W_eval n) g := by
    intro g hg
    rcases List.mem_append.mp hg with hloop | hmod
    · obtain ⟨s, hs, hg⟩ := List.mem_flatMap.mp hloop
      exact hstep_wf n s (List.mem_range.mp hs) g hg
    · obtain ⟨g₀, hg₀, rfl⟩ := List.mem_map.mp hmod
      exact wellFormed_relabelGate (hmapM_lt n) (hmapM_inj n) (hM_cl n g₀ hg₀).2
  have hwf_tgt {W : ℕ} {g : GateCode} (hg : WellFormed W g) : target g < W := by
    rcases g with ⟨_ | _, t, cs⟩
    · exact hg.2.2 t (List.mem_cons_self ..)
    · exact hg.1
  have hnot_touch_in : ∀ (n : ℕ) (g : GateCode), g ∈ gs_eval n →
      ∀ i : Fin (inLen n), target g ≠ inBase n + i.val := by
    intro n g hg i
    have hq_tgt_ne (s : ℕ) (hs : s < bT n) (g₀ : GateCode) (hg₀ : g₀ ∈ revGsQ (n, s)) :
        target (relabelGate (mapQ n s) g₀) ≠ inBase n + i.val := by
      have hge := hQ_tgt (n, s) g₀ hg₀; dsimp only at hge
      have hlt : target g₀ < revWQ (n, s) := hwf_tgt (hQ_cl (n, s) g₀ hg₀).2
      have hb := hQ_bounds (n, s); dsimp only at hb
      have hLq_le := hLq_add_adv_le n
      rw [relabelGate_target]
      dsimp only [mapQ, scrBase, outBase, inBase, ansBase]
      split_ifs <;> omega
    rcases List.mem_append.mp hg with hloop | hmod
    · obtain ⟨s, hs, hg⟩ := List.mem_flatMap.mp hloop
      have hs_lt : s < bT n := List.mem_range.mp hs
      simp only [stepCodes, List.mem_append, List.mem_reverse] at hg
      rcases hg with (hg | hg) | hg
      · obtain ⟨g₀, hg₀, rfl⟩ := List.mem_map.mp hg
        exact hq_tgt_ne s hs_lt g₀ hg₀
      · rcases mem_recordAndUncomputeCodes.mp hg with hg | rfl
        · have ht : target g < W_amp n := hwf_tgt (hgsAmp_wf n g hg)
          dsimp [inBase, ansBase]; omega
        · dsimp [inBase, ansBase]; omega
      · obtain ⟨g₀, hg₀, rfl⟩ := List.mem_map.mp hg
        exact hq_tgt_ne s hs_lt g₀ hg₀
    · obtain ⟨g₀, hg₀, rfl⟩ := List.mem_map.mp hmod
      have hge := hM_tgt n g₀ hg₀
      have hlt : target g₀ < revWM n := hwf_tgt (hM_cl n g₀ hg₀).2
      have hb := hM_bounds n
      rw [relabelGate_target]
      dsimp only [mapM, scrBase, outBase, inBase, ansBase]
      split_ifs <;> omega
  -- 7. Export all fields and prove honest-advice accuracy via sequential gentle telescoping!
  refine ⟨W_eval, L_q, advLen, inBase, outBase, gs_eval, Ψ_honest,
    fun n ↦ ⟨(hLq_add_adv_le n).trans (by dsimp [inBase, ansBase]; omega),
      by dsimp [outBase, inLen]; omega,
      by dsimp [W_eval, scrBase, outBase]; omega⟩,
    hWeval_poly, hLq_poly, hadvLen_poly,
    add_poly hWamp_poly hbT,
    add_poly (add_poly hWamp_poly hbT) hinLen_poly,
    hgsEval_poly,
    hgsEval_wf,
    fun n ↦ norm_tensorPowerQubits (hψ_unit (L_q n)),
    hnot_touch_in,
    fun n p A hp_pos hp_lt hA_len hA_rows hA_lt hV_lt ↦ ?_⟩
  -- Proof of honest-advice accuracy for fixed `(n, p, A)`.
  intro inLen' eAdv inBits bg outTrue
  have hinLen_eq : inLen' = inLen n := rfl
  let V := NatPermanent A
  let bStar := msbBits (bT n) V
  have hbStar_len : bStar.length = bT n := length_msbBits (bT n) V
  have hWamp_le_eval : 0 + W_amp n ≤ W_eval n := by
    dsimp [W_eval, scrBase, outBase, inBase, ansBase]; omega
  let embAmp : Fin (W_amp n) ↪ Fin (W_eval n) := blockEmb 0 hWamp_le_eval
  let bgAt (s : ℕ) : Fin (W_eval n) → Bool := fun w ↦
    if inBase n ≤ w.val ∧ w.val < inBase n + inLen n then inBits.getD (w.val - inBase n) false
    else if ansBase n ≤ w.val ∧ w.val < ansBase n + s then bStar.getD (w.val - ansBase n) false
    else false
  have hbg0 : bgAt 0 = bg := by
    funext w; dsimp only [bgAt, bg, inLen']
    split_ifs <;> first | rfl | omega
  let Φ₀ : Qubits (W_amp n) :=
    embedState (blockEmb (L_q n) (hLq_add_adv_le n)) (fun _ ↦ false) (Ψ_honest n)
  have hΦ₀_unit : ‖Φ₀‖ = 1 := by
    rw [LinearIsometry.norm_map]; exact norm_tensorPowerQubits (hψ_unit (L_q n))
  have hinit_eq : embedState eAdv bg (Ψ_honest n) = embedState embAmp (bgAt 0) Φ₀ := by
    rw [hbg0]
    dsimp only [Φ₀]
    rw [← sum_smul_ket (Ψ_honest n)]
    simp only [map_sum, map_smul, embedState_ket]
    refine sum_congr rfl fun z _ ↦
      congrArg (fun f : Fin (W_eval n) → Bool ↦ (Ψ_honest n).ofLp z • ket f) (funext fun q ↦ ?_)
    by_cases hq_adv : L_q n ≤ q.val ∧ q.val < L_q n + advLen n
    · have h1 : q = eAdv ⟨q.val - L_q n, by omega⟩ := Fin.ext (by simp [eAdv]; omega)
      have h2 : q = embAmp ⟨q.val, lt_of_lt_of_le hq_adv.2 (hLq_add_adv_le n)⟩ :=
        Fin.ext (by simp [embAmp])
      have h3 : (⟨q.val, lt_of_lt_of_le hq_adv.2 (hLq_add_adv_le n)⟩ : Fin (W_amp n)) =
          blockEmb (L_q n) (hLq_add_adv_le n) ⟨q.val - L_q n, by omega⟩ :=
        Fin.ext (by simp; omega)
      conv_lhs => rw [h1, glue_apply_emb]
      conv_rhs => rw [h2, glue_apply_emb, h3, glue_apply_emb]
    · rw [glue_of_not eAdv _ _ (fun j hj ↦ by
        have := j.2; have := congrArg Fin.val hj; simp [eAdv] at this; omega)]
      by_cases hq_amp : q.val < W_amp n
      · have h2 : q = embAmp ⟨q.val, hq_amp⟩ := Fin.ext (by simp [embAmp])
        conv_rhs => rw [h2, glue_apply_emb]
        rw [glue_of_not (blockEmb (L_q n) (hLq_add_adv_le n)) _ _ (fun j hj ↦ by
          have := j.2; have := congrArg Fin.val hj; simp at this; omega)]
        dsimp [bg, inBase, ansBase]
        simp [show ¬ (W_amp n + bT n ≤ q.val ∧ q.val < W_amp n + bT n + inLen') by omega]
      · rw [glue_of_not embAmp _ _ (fun j hj ↦ by
          have := j.2; have := congrArg Fin.val hj; simp [embAmp] at this; omega)]
  -- Step-`s` query string `q_s`, classical flip `X_s`, and uncomputed step operator `N_s`.
  let T_s (s : ℕ) : ℕ := msbPrefixVal s (bT n) bStar + 2 ^ (bT n - 1 - s)
  let q_s (s : ℕ) : List Bool := encFixedPermQuery (N n) (bP n) (bT n) A (T_s s)
  have hqs_len (s : ℕ) : (q_s s).length = L_q n := length_encFixedPermQuery (N n) (bP n) (bT n) A _
  have hqs_cl (s : ℕ) : IsClassical (W_amp n) (xorInputCodes (q_s s)) :=
    isClassical_xorInputCodes (by
      rw [hqs_len s]; exact (hLq_add_adv_le n).trans' (Nat.le_add_right _ _))
  let X_s (s : ℕ) : Qubits (W_amp n) ≃ₗᵢ[ℂ] Qubits (W_amp n) :=
    Circuit.eval (Circuit.ofCodes (W_amp n) (xorInputCodes (q_s s)))
  let U_amp : Qubits (W_amp n) ≃ₗᵢ[ℂ] Qubits (W_amp n) :=
    Circuit.eval (Circuit.ofCodes (W_amp n) (gs_amp n))
  let N_s (s : ℕ) : Qubits (W_amp n) →ₗ[ℂ] Qubits (W_amp n) :=
    uncomputeProj ((X_s s).trans U_amp)
      (fun y : Fin (W_amp n) → Bool ↦ y ⟨0, hWamp_pos n⟩ = bStar.getD s false)
  -- Helper: `qGs_s` on `embedState embAmp bg' Φ` (whenever `bg'` agrees with `inBits` on `inBase`,
  -- `bStar` on `ansBase .. ansBase + s - 1`, and `false` on `scrBase ..`) acts as `X_s s`!
  have hqGs_eval (s : ℕ) (hs : s < bT n) (bg' : Fin (W_eval n) → Bool)
      (hbg_in : ∀ i (hi : i < inLen n), bg' ⟨inBase n + i, by
          dsimp [W_eval, scrBase, outBase]; omega⟩ = inBits.getD i false)
      (hbg_ans : ∀ u (hu : u < s), bg' ⟨ansBase n + u, by
          dsimp [W_eval, scrBase, outBase, inBase]; omega⟩ = bStar.getD u false)
      (hbg_scr : ∀ w, scrBase n ≤ w → (hw : w < W_eval n) → bg' ⟨w, hw⟩ = false)
      (Φ : Qubits (W_amp n)) :
      Circuit.eval (Circuit.ofCodes (W_eval n) ((revGsQ (n, s)).map (relabelGate (mapQ n s))))
          (embedState embAmp bg' Φ) =
        embedState embAmp bg' (X_s s Φ) := by
    let eQ : Fin (revWQ (n, s)) ↪ Fin (W_eval n) :=
      ⟨fun i ↦ ⟨mapQ n s i.val, hmapQ_lt n s hs i.val i.2⟩,
       fun a b hab ↦ Fin.ext (hmapQ_inj n s hs a.val a.2 b.val b.2 (congrArg Fin.val hab))⟩
    have heQ_apply (i : Fin (revWQ (n, s))) : (eQ i).val = mapQ n s i.val := rfl
    have hcl_rel : IsClassical (W_eval n) ((revGsQ (n, s)).map (relabelGate (mapQ n s))) :=
      isClassical_map_relabelGate (hmapQ_lt n s hs) (hmapQ_inj n s hs) (hQ_cl (n, s))
    rw [← sum_smul_ket Φ]
    simp only [map_sum, map_smul, embedState_ket, Circuit.eval_ofCodes_ket hcl_rel,
      X_s, Circuit.eval_ofCodes_ket (hqs_cl s)]
    refine sum_congr rfl fun z _ ↦
      congrArg (fun f : Fin (W_eval n) → Bool ↦ Φ.ofLp z • ket f) ?_
    set Y := glue embAmp z bg'
    have hY_split : Y = glue eQ (fun i ↦ Y (eQ i)) Y := by
      funext w
      by_cases hex : ∃ i, eQ i = w
      · obtain ⟨i, rfl⟩ := hex; rw [glue_apply_emb]
      · push Not at hex; rw [glue_of_not eQ _ _ hex]
    conv_lhs => rw [hY_split]
    rw [classicalRun_map_relabelGate eQ (fun i ↦ rfl) (hQ_cl (n, s))]
    have hX_scr : ∀ w, inLen n + bT n ≤ w → w < outStartQ (n, s) →
        readBit (fun i : Fin (revWQ (n, s)) ↦ Y (eQ i)) w = false := by
      intro w h1 h2
      have hwb := (hQ_bounds (n, s)).2; dsimp only at hwb
      rw [readBit_of_lt _ (by omega)]
      have heQ_val : (eQ ⟨w, by omega⟩).val = scrBase n + (w - (inLen n + bT n)) := by
        rw [heQ_apply]; dsimp only [mapQ]; split_ifs <;> omega
      have hnot_amp : ∀ j : Fin (W_amp n), embAmp j ≠ eQ ⟨w, by omega⟩ := by
        intro j hj; have := j.2; have := congrArg Fin.val hj
        rw [heQ_val] at this; dsimp [embAmp, scrBase, outBase, inBase, ansBase] at this; omega
      dsimp only [Y]
      rw [glue_of_not embAmp _ _ hnot_amp]
      have hEq : eQ ⟨w, by omega⟩ = ⟨scrBase n + (w - (inLen n + bT n)), by
          have := houtStartQ_le n s hs; dsimp [W_eval, scrBase, outBase, inBase, ansBase]; omega⟩ :=
        Fin.ext heQ_val
      rw [hEq]; exact hbg_scr _ (by omega) _
    have hsem := hQ_sem (n, s) (fun i : Fin (revWQ (n, s)) ↦ Y (eQ i)) hX_scr
    -- Show `qFun ((n, s), xs) = q_s s`!
    let xs : List Bool := List.ofFn fun i : Fin (inLen n + bT n) ↦
      readBit (fun j : Fin (revWQ (n, s)) ↦ Y (eQ j)) i.val
    have hxs_take : xs.take (inLen n) = inBits := by
      have hinLen_bits : inBits.length = inLen n := length_encModMat (N n) (bP n) p A
      apply List.ext_getElem (by simp [xs, hinLen_bits])
      intro i hi1 hi2
      have hi : i < inLen n := by simpa only [hinLen_bits] using hi2
      simp only [xs, List.getElem_take, List.getElem_ofFn]
      have hltQ : i < revWQ (n, s) := by have hb := hQ_bounds (n, s); dsimp only at hb; omega
      rw [readBit_of_lt _ hltQ]
      have heQ_val : (eQ ⟨i, hltQ⟩).val = inBase n + i := by
        rw [heQ_apply]; dsimp only [mapQ]; simp [hi]
      have hnot_amp : ∀ j : Fin (W_amp n), embAmp j ≠ eQ ⟨i, hltQ⟩ := by
        intro j hj; have := j.2; have := congrArg Fin.val hj
        rw [heQ_val] at this; dsimp [embAmp, inBase, ansBase] at this; omega
      dsimp only [Y]
      rw [glue_of_not embAmp _ _ hnot_amp]
      have hEq : eQ ⟨i, hltQ⟩ = ⟨inBase n + i, by dsimp [W_eval, scrBase, outBase]; omega⟩ :=
        Fin.ext heQ_val
      rw [hEq, hbg_in i hi, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hi2,
        Option.getD_some]
    have hpref_eq : msbPrefixVal s (bT n) (xs.drop (inLen n)) = msbPrefixVal s (bT n) bStar := by
      refine msbPrefixVal_congr fun u hu_lt ↦ ?_
      have hlen_xs : xs.length = inLen n + bT n := by simp [xs]
      rw [List.getD_eq_getElem?_getD, List.getElem?_drop,
        List.getElem?_eq_getElem (by omega), Option.getD_some]
      simp only [xs, List.getElem_ofFn]
      have hltQ : inLen n + u < revWQ (n, s) := by
        have hb := hQ_bounds (n, s); dsimp only at hb; omega
      rw [readBit_of_lt _ hltQ]
      have heQ_val : (eQ ⟨inLen n + u, hltQ⟩).val = ansBase n + u := by
        rw [heQ_apply]; dsimp only [mapQ]
        rw [ite_eq_right (by omega), ite_eq_left (by omega)]
        omega
      have hnot_amp : ∀ j : Fin (W_amp n), embAmp j ≠ eQ ⟨inLen n + u, hltQ⟩ := by
        intro j hj; have := j.2; have := congrArg Fin.val hj
        rw [heQ_val] at this; dsimp [embAmp, ansBase] at this; omega
      dsimp only [Y]
      rw [glue_of_not embAmp _ _ hnot_amp]
      have hEq : eQ ⟨inLen n + u, hltQ⟩ =
          ⟨ansBase n + u, by dsimp [W_eval, scrBase, outBase, inBase]; omega⟩ := Fin.ext heQ_val
      rw [hEq, hbg_ans u hu_lt]
    have hqFun_eq : qFun ((n, s), xs) = q_s s := by
      dsimp only [qFun, q_s, T_s]
      rw [hxs_take, hpref_eq, decModMat_encModMat hp_lt hA_len hA_rows hA_lt]
    refine funext_readBit fun c ↦ ?_
    by_cases hc_q : c < L_q n
    · have hc_eval : c < W_eval n := by have := hLq_add_adv_le n; have := hWamp_le_eval; omega
      have hc_amp : c < W_amp n :=
        lt_of_lt_of_le hc_q ((hLq_add_adv_le n).trans' (Nat.le_add_right _ _))
      have hidx_lt : outStartQ (n, s) + c < revWQ (n, s) := by
        have hb := hQ_bounds (n, s); dsimp only at hb; omega
      have heQ_c : eQ ⟨outStartQ (n, s) + c, hidx_lt⟩ = ⟨c, hc_eval⟩ := by
        ext; rw [heQ_apply]; dsimp only [mapQ]
        have hb := (hQ_bounds (n, s)).1; dsimp only at hb
        rw [ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right (by omega)]; omega
      have heAmp_c : embAmp ⟨c, hc_amp⟩ = ⟨c, hc_eval⟩ := Fin.ext (by simp [embAmp])
      rw [readBit_of_lt _ hc_eval, readBit_of_lt _ hc_eval, ← heQ_c, glue_apply_emb,
        ← readBit_fin (classicalRun (revGsQ (n, s)) (fun i ↦ Y (eQ i)))
          ⟨outStartQ (n, s) + c, hidx_lt⟩, hsem (outStartQ (n, s) + c)]
      have hcond : outStartQ (n, s) ≤ outStartQ (n, s) + c ∧
          outStartQ (n, s) + c < outStartQ (n, s) + L_q n := ⟨by omega, by omega⟩
      rw [ite_eq_left hcond, Nat.add_sub_cancel_left]
      conv_rhs => rw [heQ_c]
      change (readBit (fun i : Fin (revWQ (n, s)) ↦ Y (eQ i)) (outStartQ (n, s) + c) ^^
          (qFun ((n, s), xs)).getD c false) =
        glue embAmp (classicalRun (xorInputCodes (q_s s)) z) bg' ⟨c, hc_eval⟩
      have hqs_le_amp : (q_s s).length ≤ W_amp n := by
        rw [hqs_len s]; exact (hLq_add_adv_le n).trans' (Nat.le_add_right _ _)
      rw [readBit_of_lt _ hidx_lt, heQ_c, ← heAmp_c, glue_apply_emb,
        show Y (embAmp ⟨c, hc_amp⟩) = z ⟨c, hc_amp⟩ from glue_apply_emb embAmp z bg' ⟨c, hc_amp⟩,
        hqFun_eq, ← readBit_fin (classicalRun (xorInputCodes (q_s s)) z) ⟨c, hc_amp⟩,
        readBit_classicalRun_xorInputCodes hqs_le_amp z c,
        readBit_of_lt _ hc_amp]
      simp [hc_q, hqs_len s]
    · by_cases hc_eval : c < W_eval n
      · rw [readBit_of_lt _ hc_eval, readBit_of_lt _ hc_eval]
        have hLHS_eq : glue eQ (classicalRun (revGsQ (n, s)) (fun i ↦ Y (eQ i))) Y ⟨c, hc_eval⟩ =
            Y ⟨c, hc_eval⟩ := by
          by_cases hex : ∃ i : Fin (revWQ (n, s)), eQ i = ⟨c, hc_eval⟩
          · obtain ⟨i, hi⟩ := hex
            rw [← hi, glue_apply_emb,
              ← readBit_fin (classicalRun (revGsQ (n, s)) (fun i ↦ Y (eQ i))) i, hsem i.val]
            have hnot_out : ¬ (outStartQ (n, s) ≤ i.val ∧ i.val < outStartQ (n, s) + L_q n) := by
              intro h
              have hval := congrArg Fin.val hi
              rw [heQ_apply] at hval; dsimp only [mapQ] at hval
              have hb := (hQ_bounds (n, s)).1; dsimp only at hb
              rw [ite_eq_right (by omega), ite_eq_right (by omega),
                ite_eq_right (by omega)] at hval
              omega
            rw [ite_eq_right hnot_out, readBit_of_lt _ i.2]
          · push Not at hex; rw [glue_of_not eQ _ _ hex]
        rw [hLHS_eq]
        by_cases hc_amp : c < W_amp n
        · have heAmp_c : embAmp ⟨c, hc_amp⟩ = ⟨c, hc_eval⟩ := Fin.ext (by simp [embAmp])
          have hqs_le_amp : (q_s s).length ≤ W_amp n := by
            rw [hqs_len s]; exact (hLq_add_adv_le n).trans' (Nat.le_add_right _ _)
          dsimp only [Y]
          rw [← heAmp_c, glue_apply_emb, glue_apply_emb,
            ← readBit_fin (classicalRun (xorInputCodes (q_s s)) z) ⟨c, hc_amp⟩,
            readBit_classicalRun_xorInputCodes hqs_le_amp z c,
            readBit_of_lt _ hc_amp, hqs_len s, ite_eq_right hc_q, Bool.xor_false]
        · have hnot_amp : ∀ j : Fin (W_amp n), embAmp j ≠ ⟨c, hc_eval⟩ := by
            intro j hj; have := j.2; have := congrArg Fin.val hj; simp [embAmp] at this; omega
          dsimp only [Y]; rw [glue_of_not embAmp _ _ hnot_amp, glue_of_not embAmp _ _ hnot_amp]
      · rw [readBit_of_le _ (not_lt.mp hc_eval), readBit_of_le _ (not_lt.mp hc_eval)]
  -- Also `qGs_s.reverse` acts as `(X_s s).symm` on the same subspace!
  have hqGs_rev_eval (s : ℕ) (hs : s < bT n) (bg' : Fin (W_eval n) → Bool)
      (hbg_in : ∀ i (hi : i < inLen n), bg' ⟨inBase n + i, by
          dsimp [W_eval, scrBase, outBase]; omega⟩ = inBits.getD i false)
      (hbg_ans : ∀ u (hu : u < s), bg' ⟨ansBase n + u, by
          dsimp [W_eval, scrBase, outBase, inBase]; omega⟩ = bStar.getD u false)
      (hbg_scr : ∀ w, scrBase n ≤ w → (hw : w < W_eval n) → bg' ⟨w, hw⟩ = false)
      (Φ : Qubits (W_amp n)) :
      Circuit.eval (Circuit.ofCodes (W_eval n)
          ((revGsQ (n, s)).map (relabelGate (mapQ n s))).reverse) (embedState embAmp bg' Φ) =
        embedState embAmp bg' ((X_s s).symm Φ) := by
    have hwf_q : ∀ g ∈ (revGsQ (n, s)).map (relabelGate (mapQ n s)), WellFormed (W_eval n) g := by
      intro g hg; obtain ⟨g₀, hg₀, rfl⟩ := List.mem_map.mp hg
      exact wellFormed_relabelGate (hmapQ_lt n s hs) (hmapQ_inj n s hs) (hQ_cl (n, s) g₀ hg₀).2
    have hfwd := hqGs_eval s hs bg' hbg_in hbg_ans hbg_scr ((X_s s).symm Φ)
    rw [LinearIsometryEquiv.apply_symm_apply] at hfwd
    rw [← hfwd, Circuit.eval_ofCodes_reverse hwf_q]
  -- Prefix projector onto `ans[0 .. s - 1] = bStar[0 .. s - 1]`.
  let projAns (s : ℕ) (hs : s ≤ bT n) : Qubits (W_eval n) →ₗ[ℂ] Qubits (W_eval n) :=
    projOutcomes fun y : Fin (W_eval n) → Bool ↦
      ∀ u : Fin s, y ⟨ansBase n + u.val, by
        have := u.2; dsimp [W_eval, scrBase, outBase, inBase]; omega⟩ = bStar.getD u.val false
  -- Step induction: `projAns s` applied after steps `0 .. s - 1` equals
  -- `embedState embAmp (bgAt s) (applySeq (N_s 0 .. N_s (s-1)) Φ₀)`!
  have hloop_proj : ∀ (s : ℕ) (hs : s ≤ bT n),
      projAns s hs (Circuit.eval (Circuit.ofCodes (W_eval n) ((List.range s).flatMap (stepCodes n)))
          (embedState embAmp (bgAt 0) Φ₀)) =
        embedState embAmp (bgAt s) (applySeq ((List.range s).map N_s) Φ₀) := by
    intro s hs; induction s with
    | zero =>
      simp only [List.range_zero, List.flatMap_nil, List.map_nil, applySeq_nil,
        Circuit.ofCodes_nil, Circuit.eval_nil]
      ext y; simp [projAns, projOutcomes_apply]
    | succ s ih =>
      have hs_lt : s < bT n := by omega
      have hs_le : s ≤ bT n := by omega
      rw [List.range_succ, List.flatMap_append, List.flatMap_singleton, Circuit.ofCodes_append,
        Quantum.Circuit.eval_append, List.map_append, List.map_singleton, applySeq_append,
        applySeq_cons, applySeq_nil]
      -- Notice `stepCodes n s` NEVER writes to `ansBase n + u` for `u < s`!
      have hcomm_prev :
          projAns (s + 1) hs (Circuit.eval (Circuit.ofCodes (W_eval n) (stepCodes n s))
              (Circuit.eval (Circuit.ofCodes (W_eval n) ((List.range s).flatMap (stepCodes n)))
                (embedState embAmp (bgAt 0) Φ₀))) =
            projOutcomes (fun y : Fin (W_eval n) → Bool ↦
                y ⟨ansBase n + s, by dsimp [W_eval, scrBase, outBase, inBase]; omega⟩ =
                  bStar.getD s false)
              (Circuit.eval (Circuit.ofCodes (W_eval n) (stepCodes n s))
                (projAns s hs_le (Circuit.eval (Circuit.ofCodes (W_eval n)
                  ((List.range s).flatMap (stepCodes n))) (embedState embAmp (bgAt 0) Φ₀)))) := by
        have hstep_comm :
            ∀ v : Qubits (W_eval n),
              projAns s hs_le (Circuit.eval (Circuit.ofCodes (W_eval n) (stepCodes n s)) v) =
                Circuit.eval (Circuit.ofCodes (W_eval n) (stepCodes n s)) (projAns s hs_le v) := by
          intro v
          refine projOutcomes_eval_ofCodes_comm (hstep_wf n s hs_lt) (fun g hg y b ht ↦ ?_) v
          have ht_ne : ∀ u : Fin s, target g ≠ ansBase n + u.val := by
            intro u
            simp only [stepCodes, List.mem_append, List.mem_reverse] at hg
            rcases hg with (hg | hg) | hg
            · obtain ⟨g₀, hg₀, rfl⟩ := List.mem_map.mp hg
              have hge := hQ_tgt (n, s) g₀ hg₀; dsimp only at hge
              have hlt : target g₀ < revWQ (n, s) := hwf_tgt (hQ_cl (n, s) g₀ hg₀).2
              have hb := hQ_bounds (n, s); dsimp only at hb
              have hLq_le := hLq_add_adv_le n
              rw [relabelGate_target]
              dsimp only [mapQ, scrBase, outBase, inBase, ansBase]
              split_ifs <;> omega
            · rcases mem_recordAndUncomputeCodes.mp hg with hg | rfl
              · have ht' : target g < W_amp n := hwf_tgt (hgsAmp_wf n g hg)
                dsimp [ansBase]; omega
              · have := u.2; rw [target_mk]; omega
            · obtain ⟨g₀, hg₀, rfl⟩ := List.mem_map.mp hg
              have hge := hQ_tgt (n, s) g₀ hg₀; dsimp only at hge
              have hlt : target g₀ < revWQ (n, s) := hwf_tgt (hQ_cl (n, s) g₀ hg₀).2
              have hb := hQ_bounds (n, s); dsimp only at hb
              have hLq_le := hLq_add_adv_le n
              rw [relabelGate_target]
              dsimp only [mapQ, scrBase, outBase, inBase, ansBase]
              split_ifs <;> omega
          refine forall_congr' fun u ↦ ?_
          have hne : (⟨ansBase n + u.val, by
              have := u.2; dsimp [W_eval, scrBase, outBase, inBase]; omega⟩ : Fin (W_eval n)) ≠
              ⟨target g, ht⟩ :=
            Fin.ne_of_val_ne (ht_ne u).symm
          simp [Function.update_of_ne hne]
        rw [← hstep_comm]
        ext y
        simp only [projAns, projOutcomes_apply]
        by_cases h1 : y ⟨ansBase n + s, by dsimp [W_eval, scrBase, outBase, inBase]; omega⟩ =
            bStar.getD s false
        · by_cases h2 : ∀ u : Fin s, y ⟨ansBase n + u.val, by
              have := u.2; dsimp [W_eval, scrBase, outBase, inBase]; omega⟩ = bStar.getD u.val false
          · have h12 : ∀ u : Fin (s + 1), y ⟨ansBase n + u.val, by
                have := u.2; dsimp [W_eval, scrBase, outBase, inBase]; omega⟩ =
                bStar.getD u.val false := by
              intro u
              rcases Nat.lt_or_eq_of_le (Nat.le_of_lt_succ u.2) with hlt | heq
              · exact h2 ⟨u.val, hlt⟩
              · simpa [heq] using h1
            rw [ite_eq_left h12, ite_eq_left h1, ite_eq_left h2]
          · have hnot : ¬ ∀ u : Fin (s + 1), y ⟨ansBase n + u.val, by
                have := u.2; dsimp [W_eval, scrBase, outBase, inBase]; omega⟩ =
                bStar.getD u.val false := fun h ↦ h2 fun u ↦ h ⟨u.val, by omega⟩
            rw [ite_eq_right hnot, ite_eq_left h1, ite_eq_right h2]
        · have hnot : ¬ ∀ u : Fin (s + 1), y ⟨ansBase n + u.val, by
              have := u.2; dsimp [W_eval, scrBase, outBase, inBase]; omega⟩ =
              bStar.getD u.val false := fun h ↦ h1 (h ⟨s, Nat.lt_succ_self s⟩)
          rw [ite_eq_right hnot, ite_eq_right h1]
      rw [hcomm_prev, ih (by omega)]
      set Ψs := applySeq ((List.range s).map N_s) Φ₀
      -- Evaluate `stepCodes n s` on `embedState embAmp (bgAt s) Ψs`!
      dsimp only [stepCodes]
      rw [Circuit.ofCodes_append, Circuit.ofCodes_append, Quantum.Circuit.eval_append,
        Quantum.Circuit.eval_append]
      have hbgS_in : ∀ i (hi : i < inLen n),
          bgAt s ⟨inBase n + i, by dsimp [W_eval, scrBase, outBase]; omega⟩ = inBits.getD i false :=
        fun i hi ↦ by dsimp [bgAt]; simp [hi]
      have hbgS_ans : ∀ u (hu : u < s),
          bgAt s ⟨ansBase n + u, by dsimp [W_eval, scrBase, outBase, inBase]; omega⟩ =
            bStar.getD u false := fun u hu ↦ by
        dsimp [bgAt, inBase, ansBase]
        rw [ite_eq_right (by omega), ite_eq_left (by omega)]
        simp
      have hbgS_scr : ∀ w, scrBase n ≤ w → (hw : w < W_eval n) → bgAt s ⟨w, hw⟩ = false := by
        intro w hw1 hw2; dsimp [bgAt, scrBase, outBase, inBase, ansBase] at *
        rw [ite_eq_right (by omega), ite_eq_right (by omega)]
      rw [hqGs_eval s hs_lt (bgAt s) hbgS_in hbgS_ans hbgS_scr Ψs]
      have hrec0 : bgAt s ⟨ansBase n + s, by dsimp [W_eval, scrBase, outBase, inBase]; omega⟩ =
          false := by
        dsimp [bgAt, inBase, ansBase]; rw [ite_eq_right (by omega), ite_eq_right (by omega)]
      rw [eval_recordAndUncomputeCodes (Wsub := W_amp n) (Wtot := W_eval n) hWamp_le_eval
        (hWamp_pos n) (by dsimp [ansBase]; omega)
        (by dsimp [W_eval, scrBase, outBase, inBase, ansBase]; omega) (hgsAmp_wf n) (bgAt s) hrec0]
      let bgT := Function.update (bgAt s)
        ⟨ansBase n + s, by dsimp [W_eval, scrBase, outBase, inBase]; omega⟩ true
      have hbgT_in : ∀ i (hi : i < inLen n),
          bgT ⟨inBase n + i, by dsimp [W_eval, scrBase, outBase]; omega⟩ = inBits.getD i false :=
        fun i hi ↦ by
          dsimp [bgT]
          rw [Function.update_of_ne (Fin.ne_of_val_ne (by dsimp [inBase, ansBase]; omega))]
          exact hbgS_in i hi
      have hbgT_ans : ∀ u (hu : u < s),
          bgT ⟨ansBase n + u, by dsimp [W_eval, scrBase, outBase, inBase]; omega⟩ =
            bStar.getD u false := fun u hu ↦ by
        dsimp [bgT]
        rw [Function.update_of_ne (Fin.ne_of_val_ne (by dsimp; omega))]
        exact hbgS_ans u hu
      have hbgT_scr : ∀ w, scrBase n ≤ w → (hw : w < W_eval n) → bgT ⟨w, hw⟩ = false := by
        intro w hw1 hw2; dsimp [bgT]
        rw [Function.update_of_ne (Fin.ne_of_val_ne (by
          dsimp [scrBase, outBase, inBase, ansBase] at *; omega))]
        exact hbgS_scr w hw1 hw2
      rw [map_add,
        hqGs_rev_eval s hs_lt bgT hbgT_in hbgT_ans hbgT_scr,
        hqGs_rev_eval s hs_lt (bgAt s) hbgS_in hbgS_ans hbgS_scr, map_add]
      have hproj_bg (bg' : Fin (W_eval n) → Bool) (v : Qubits (W_amp n)) :
          projOutcomes (fun y : Fin (W_eval n) → Bool ↦
              y ⟨ansBase n + s, by dsimp [W_eval, scrBase, outBase, inBase]; omega⟩ =
                bStar.getD s false) (embedState embAmp bg' v) =
            if bg' ⟨ansBase n + s, by dsimp [W_eval, scrBase, outBase, inBase]; omega⟩ =
                bStar.getD s false
            then embedState embAmp bg' v else 0 := by
        have hoff : ∀ j : Fin (W_amp n), embAmp j ≠
            ⟨ansBase n + s, by dsimp [W_eval, scrBase, outBase, inBase]; omega⟩ := by
          intro j hj; have := j.2; have := congrArg Fin.val hj
          simp [embAmp, ansBase] at this; omega
        ext y
        by_cases hb : bg' ⟨ansBase n + s, by dsimp [W_eval, scrBase, outBase, inBase]; omega⟩ =
            bStar.getD s false
        · rw [ite_eq_left hb, projOutcomes_apply, embedState_apply]
          by_cases ha : AgreeOff embAmp y bg'
          · rw [ite_eq_left ha, ite_eq_left (by rw [ha _ hoff]; exact hb)]
          · simp [ha]
        · rw [ite_eq_right hb, projOutcomes_apply, embedState_apply]
          by_cases ha : AgreeOff embAmp y bg'
          · rw [ite_eq_left ha, ite_eq_right (by rw [ha _ hoff]; exact hb)]; rfl
          · simp [ha]
      rw [hproj_bg bgT, hproj_bg (bgAt s)]
      have hbgT_val : bgT ⟨ansBase n + s, by dsimp [W_eval, scrBase, outBase, inBase]; omega⟩ =
          true := by simp [bgT]
      have hbgS_eq_succ (hb : bStar.getD s false = true) : bgT = bgAt (s + 1) := by
        funext w; dsimp only [bgT, bgAt]
        by_cases hw : w = ⟨ansBase n + s, by dsimp [W_eval, scrBase, outBase, inBase]; omega⟩
        · subst hw; simp only [Function.update_self]
          rw [ite_eq_right (by dsimp [inBase, ansBase]; omega),
            ite_eq_left (by omega), Nat.add_sub_cancel_left, hb]
        · rw [Function.update_of_ne hw]
          have hne : w.val ≠ ansBase n + s := fun h ↦ hw (Fin.ext h)
          have hiff : (ansBase n ≤ w.val ∧ w.val < ansBase n + s) ↔
              (ansBase n ≤ w.val ∧ w.val < ansBase n + (s + 1)) := by omega
          by_cases h1 : inBase n ≤ w.val ∧ w.val < inBase n + inLen n
          · rw [ite_eq_left h1, ite_eq_left h1]
          · rw [ite_eq_right h1, ite_eq_right h1]; exact if_congr hiff rfl rfl
      have hbgF_eq_succ (hb : bStar.getD s false = false) : bgAt s = bgAt (s + 1) := by
        funext w; dsimp only [bgAt]
        by_cases hw : w.val = ansBase n + s
        · have hni : ¬ (inBase n ≤ w.val ∧ w.val < inBase n + inLen n) := by
            dsimp [inBase, ansBase] at hw ⊢; omega
          rw [ite_eq_right hni, ite_eq_right hni, ite_eq_right (by omega), ite_eq_left (by omega),
            show w.val - ansBase n = s by omega, hb]
        · have hiff : (ansBase n ≤ w.val ∧ w.val < ansBase n + s) ↔
              (ansBase n ≤ w.val ∧ w.val < ansBase n + (s + 1)) := by omega
          by_cases h1 : inBase n ≤ w.val ∧ w.val < inBase n + inLen n
          · rw [ite_eq_left h1, ite_eq_left h1]
          · rw [ite_eq_right h1, ite_eq_right h1]; exact if_congr hiff rfl rfl
      cases hb : bStar.getD s false
      · rw [hbgT_val, hrec0, hbgF_eq_succ hb]
        simp only [Bool.true_eq_false, ↓reduceIte, zero_add]
        rw [show N_s s = uncomputeProj ((X_s s).trans U_amp)
          (fun y : Fin (W_amp n) → Bool ↦ y ⟨0, hWamp_pos n⟩ = false) by dsimp only [N_s]; rw [hb],
          uncomputeProj_trans]
      · rw [hbgT_val, hrec0, hbgS_eq_succ hb]
        simp only [Bool.false_eq_true, ↓reduceIte, add_zero]
        rw [show N_s s = uncomputeProj ((X_s s).trans U_amp)
          (fun y : Fin (W_amp n) → Bool ↦ y ⟨0, hWamp_pos n⟩ = true) by dsimp only [N_s]; rw [hb],
          uncomputeProj_trans]
  -- Now apply `reduceModPRelabeled n` to `embedState embAmp (bgAt (bT n)) Ψ_final`!
  let bgFinal : Fin (W_eval n) → Bool := fun w ↦
    if outBase n ≤ w.val ∧ w.val < outBase n + bP n then outTrue.getD (w.val - outBase n) false
    else bgAt (bT n) w
  have hmod_eval (Φ : Qubits (W_amp n)) :
      Circuit.eval (Circuit.ofCodes (W_eval n) ((revGsM n).map (relabelGate (mapM n))))
          (embedState embAmp (bgAt (bT n)) Φ) =
        embedState embAmp bgFinal Φ := by
    let eM : Fin (revWM n) ↪ Fin (W_eval n) :=
      ⟨fun i ↦ ⟨mapM n i.val, hmapM_lt n i.val i.2⟩,
       fun a b hab ↦ Fin.ext (hmapM_inj n a.val a.2 b.val b.2 (congrArg Fin.val hab))⟩
    have heM_apply (i : Fin (revWM n)) : (eM i).val = mapM n i.val := rfl
    have hcl_rel : IsClassical (W_eval n) ((revGsM n).map (relabelGate (mapM n))) :=
      isClassical_map_relabelGate (hmapM_lt n) (hmapM_inj n) (hM_cl n)
    rw [← sum_smul_ket Φ]
    simp only [map_sum, map_smul, embedState_ket, Circuit.eval_ofCodes_ket hcl_rel]
    refine sum_congr rfl fun z _ ↦
      congrArg (fun f : Fin (W_eval n) → Bool ↦ Φ.ofLp z • ket f) ?_
    set Y := glue embAmp z (bgAt (bT n))
    have hY_split : Y = glue eM (fun i ↦ Y (eM i)) Y := by
      funext w
      by_cases hex : ∃ i, eM i = w
      · obtain ⟨i, rfl⟩ := hex; rw [glue_apply_emb]
      · push Not at hex; rw [glue_of_not eM _ _ hex]
    conv_lhs => rw [hY_split]
    rw [classicalRun_map_relabelGate eM (fun i ↦ rfl) (hM_cl n)]
    have hX_scr : ∀ w, inLen n + bT n ≤ w → w < outStartM n →
        readBit (fun i : Fin (revWM n) ↦ Y (eM i)) w = false := by
      intro w h1 h2
      have hwb := (hM_bounds n).2
      rw [readBit_of_lt _ (by omega)]
      have heM_val : (eM ⟨w, by omega⟩).val = scrBase n + (w - (inLen n + bT n)) := by
        rw [heM_apply]; dsimp only [mapM]; split_ifs <;> omega
      have hnot_amp : ∀ j : Fin (W_amp n), embAmp j ≠ eM ⟨w, by omega⟩ := by
        intro j hj; have := j.2; have := congrArg Fin.val hj
        rw [heM_val] at this; dsimp [embAmp, scrBase, outBase, inBase, ansBase] at this; omega
      dsimp only [Y]; rw [glue_of_not embAmp _ _ hnot_amp]
      dsimp [bgAt, scrBase, outBase, inBase, ansBase] at *
      rw [heM_val]; rw [ite_eq_right (by omega), ite_eq_right (by omega)]
    have hsem := hM_sem n (fun i : Fin (revWM n) ↦ Y (eM i)) hX_scr
    let xs : List Bool := List.ofFn fun i : Fin (inLen n + bT n) ↦
      readBit (fun j : Fin (revWM n) ↦ Y (eM j)) i.val
    have hxs_take : xs.take (inLen n) = inBits := by
      have hinLen_bits : inBits.length = inLen n := length_encModMat (N n) (bP n) p A
      apply List.ext_getElem (by simp [xs, hinLen_bits])
      intro i hi1 hi2
      have hi : i < inLen n := by simpa only [hinLen_bits] using hi2
      simp only [xs, List.getElem_take, List.getElem_ofFn]
      have hltM : i < revWM n := by have := hM_bounds n; omega
      rw [readBit_of_lt _ hltM]
      have heM_val : (eM ⟨i, hltM⟩).val = inBase n + i := by
        rw [heM_apply]; dsimp only [mapM]; simp [hi]
      have hnot_amp : ∀ j : Fin (W_amp n), embAmp j ≠ eM ⟨i, hltM⟩ := by
        intro j hj; have := j.2; have := congrArg Fin.val hj
        rw [heM_val] at this; dsimp [embAmp, inBase, ansBase] at this; omega
      dsimp only [Y]; rw [glue_of_not embAmp _ _ hnot_amp]
      dsimp [bgAt]; rw [heM_val, ite_eq_left (by omega), Nat.add_sub_cancel_left]
      simp [List.getD_eq_getElem?_getD, hi2]
    have hxs_drop : xs.drop (inLen n) = bStar := by
      apply List.ext_getElem (by simp [xs, hbStar_len])
      intro u hu1 hu2
      have hu : u < bT n := by simpa only [hbStar_len] using hu2
      simp only [xs, List.getElem_drop, List.getElem_ofFn]
      have hltM : inLen n + u < revWM n := by have := hM_bounds n; omega
      rw [readBit_of_lt _ hltM]
      have heM_val : (eM ⟨inLen n + u, hltM⟩).val = ansBase n + u := by
        rw [heM_apply]; dsimp only [mapM]
        rw [ite_eq_right (by omega), ite_eq_left (by omega)]; omega
      have hnot_amp : ∀ j : Fin (W_amp n), embAmp j ≠ eM ⟨inLen n + u, hltM⟩ := by
        intro j hj; have := j.2; have := congrArg Fin.val hj
        rw [heM_val] at this; dsimp [embAmp, ansBase] at this; omega
      dsimp only [Y]; rw [glue_of_not embAmp _ _ hnot_amp]
      dsimp [bgAt]; rw [heM_val]
      rw [ite_eq_right (by dsimp [inBase, ansBase]; omega), ite_eq_left (by omega),
        Nat.add_sub_cancel_left]
      simp [List.getD_eq_getElem?_getD, hu2]
    have hmodFun_eq : modFun (n, xs) = outTrue := by
      dsimp only [modFun, outTrue]
      rw [hxs_take, hxs_drop, decModMat_encModMat hp_lt hA_len hA_rows hA_lt,
        msbToNat_msbBits hV_lt]
    refine funext_readBit fun c ↦ ?_
    by_cases hc_out : outBase n ≤ c ∧ c < outBase n + bP n
    · have hc_eval : c < W_eval n := by dsimp [W_eval, scrBase]; omega
      have hidx_lt : outStartM n + (c - outBase n) < revWM n := by have := hM_bounds n; omega
      have heM_c : eM ⟨outStartM n + (c - outBase n), hidx_lt⟩ = ⟨c, hc_eval⟩ := by
        ext; rw [heM_apply]; dsimp only [mapM]
        have := (hM_bounds n).1
        rw [ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right (by omega)]; omega
      rw [readBit_of_lt _ hc_eval, readBit_of_lt _ hc_eval, ← heM_c, glue_apply_emb,
        ← readBit_fin (classicalRun (revGsM n) (fun i ↦ Y (eM i)))
          ⟨outStartM n + (c - outBase n), hidx_lt⟩,
        hsem (outStartM n + (c - outBase n))]
      rw [ite_eq_left (by omega), Nat.add_sub_cancel_left]
      conv_rhs => rw [heM_c]
      change (readBit (fun i : Fin (revWM n) ↦ Y (eM i)) (outStartM n + (c - outBase n)) ^^
          (modFun (n, xs)).getD (c - outBase n) false) = glue embAmp z bgFinal ⟨c, hc_eval⟩
      have hnot_amp : ∀ j : Fin (W_amp n), embAmp j ≠ ⟨c, hc_eval⟩ := by
        intro j hj; have := j.2; have := congrArg Fin.val hj
        dsimp [embAmp, outBase, inBase, ansBase] at this hc_out; omega
      rw [readBit_of_lt _ hidx_lt, heM_c, glue_of_not embAmp _ _ hnot_amp, hmodFun_eq]
      dsimp only [Y, bgFinal]
      rw [glue_of_not embAmp _ _ hnot_amp]
      simp only [hc_out, and_self, ↓reduceIte]
      have hbg_zero : bgAt (bT n) ⟨c, hc_eval⟩ = false := by
        dsimp [bgAt, outBase, inBase, ansBase] at *
        rw [ite_eq_right (by omega), ite_eq_right (by omega)]
      rw [hbg_zero, Bool.false_xor]
    · by_cases hc_eval : c < W_eval n
      · rw [readBit_of_lt _ hc_eval, readBit_of_lt _ hc_eval]
        have hLHS_eq : glue eM (classicalRun (revGsM n) (fun i ↦ Y (eM i))) Y ⟨c, hc_eval⟩ =
            Y ⟨c, hc_eval⟩ := by
          by_cases hex : ∃ i : Fin (revWM n), eM i = ⟨c, hc_eval⟩
          · obtain ⟨i, hi⟩ := hex
            rw [← hi, glue_apply_emb,
              ← readBit_fin (classicalRun (revGsM n) (fun i ↦ Y (eM i))) i, hsem i.val]
            have hnot_out : ¬ (outStartM n ≤ i.val ∧ i.val < outStartM n + bP n) := by
              intro h
              have hval := congrArg Fin.val hi
              rw [heM_apply] at hval; dsimp only [mapM] at hval
              have := (hM_bounds n).1
              rw [ite_eq_right (by omega), ite_eq_right (by omega),
                ite_eq_right (by omega)] at hval
              omega
            rw [ite_eq_right hnot_out, readBit_of_lt _ i.2]
          · push Not at hex; rw [glue_of_not eM _ _ hex]
        rw [hLHS_eq]
        by_cases hc_amp : c < W_amp n
        · have heAmp_c : embAmp ⟨c, hc_amp⟩ = ⟨c, hc_eval⟩ := Fin.ext (by simp [embAmp])
          dsimp only [Y]; rw [← heAmp_c, glue_apply_emb, glue_apply_emb]
        · have hnot_amp : ∀ j : Fin (W_amp n), embAmp j ≠ ⟨c, hc_eval⟩ := by
            intro j hj; have := j.2; have := congrArg Fin.val hj; simp [embAmp] at this; omega
          dsimp only [Y, bgFinal]
          rw [glue_of_not embAmp _ _ hnot_amp, glue_of_not embAmp _ _ hnot_amp, ite_eq_right hc_out]
      · rw [readBit_of_le _ (not_lt.mp hc_eval), readBit_of_le _ (not_lt.mp hc_eval)]
  -- Also `reduceModPRelabeled n` commutes with `projAns (bT n) le_rfl`!
  have hmod_comm :
      ∀ v : Qubits (W_eval n),
        projAns (bT n) le_rfl
            (Circuit.eval (Circuit.ofCodes (W_eval n) ((revGsM n).map (relabelGate (mapM n)))) v) =
          Circuit.eval (Circuit.ofCodes (W_eval n) ((revGsM n).map (relabelGate (mapM n))))
            (projAns (bT n) le_rfl v) := by
    intro v
    have hwf_m : ∀ g ∈ (revGsM n).map (relabelGate (mapM n)), WellFormed (W_eval n) g := by
      intro g hg; obtain ⟨g₀, hg₀, rfl⟩ := List.mem_map.mp hg
      exact wellFormed_relabelGate (hmapM_lt n) (hmapM_inj n) (hM_cl n g₀ hg₀).2
    refine projOutcomes_eval_ofCodes_comm hwf_m (fun g hg y b ht ↦ ?_) v
    obtain ⟨g₀, hg₀, rfl⟩ := List.mem_map.mp hg
    have hge := hM_tgt n g₀ hg₀
    have hlt : target g₀ < revWM n := hwf_tgt (hM_cl n g₀ hg₀).2
    have hb := hM_bounds n
    refine forall_congr' fun u ↦ ?_
    have ht_ne : target (relabelGate (mapM n) g₀) ≠ ansBase n + u.val := by
      rw [relabelGate_target]; dsimp only [mapM, scrBase, outBase, inBase, ansBase]
      have := u.2; split_ifs <;> omega
    have hne : (⟨ansBase n + u.val, by
        have := u.2; dsimp [W_eval, scrBase, outBase, inBase]; omega⟩ : Fin (W_eval n)) ≠
        ⟨target (relabelGate (mapM n) g₀), ht⟩ :=
      Fin.ne_of_val_ne ht_ne.symm
    rw [Function.update_of_ne hne]
  -- Bound each step displacement `‖N_s s Φ₀ - Φ₀‖ ≤ √((2 ^ eAmp n)⁻¹)`!
  have hdisp (s : ℕ) (hs : s < bT n) :
      ‖N_s s Φ₀ - Φ₀‖ ≤ Real.sqrt (((2 : ℝ) ^ eAmp n)⁻¹) := by
    have hsq : ‖N_s s Φ₀ - Φ₀‖ ^ 2 ≤ ((2 : ℝ) ^ eAmp n)⁻¹ := by
      rw [norm_uncomputeProj_sub_sq]
      -- Compute `X_s s Φ₀ = embedState _ (inputState (W_amp n) (q_s s)) (Ψ_honest n)`!
      have hXΦ : X_s s Φ₀ =
          embedState (blockEmb (L_q n) (hLq_add_adv_le n))
            (inputState (W_amp n) (q_s s)) (Ψ_honest n) := by
        dsimp only [Φ₀, X_s]
        rw [← sum_smul_ket (Ψ_honest n)]
        simp only [map_sum, map_smul, embedState_ket, Circuit.eval_ofCodes_ket (hqs_cl s)]
        refine sum_congr rfl fun z _ ↦
          congrArg (fun f : Fin (W_amp n) → Bool ↦ (Ψ_honest n).ofLp z • ket f) ?_
        refine funext_readBit fun c ↦ ?_
        rw [readBit_classicalRun_xorInputCodes
          (by rw [hqs_len s]; exact (hLq_add_adv_le n).trans' (Nat.le_add_right _ _))]
        by_cases hc : c < L_q n
        · have hnot_adv :
              ∀ j : Fin (advLen n), (blockEmb (L_q n) (hLq_add_adv_le n) j).val ≠ c := by
            intro j; simp; omega
          rw [readBit_glue_of_forall_ne _ _ _ hnot_adv, readBit_glue_of_forall_ne _ _ _ hnot_adv,
            readBit_of_lt _ (lt_of_lt_of_le hc ((hLq_add_adv_le n).trans' (Nat.le_add_right _ _))),
            readBit_of_lt _ (lt_of_lt_of_le hc ((hLq_add_adv_le n).trans' (Nat.le_add_right _ _))),
            hqs_len s, ite_eq_left hc, Bool.false_xor]
          rfl
        · rw [hqs_len s, ite_eq_right hc, Bool.xor_false]
          by_cases hc_amp : c < W_amp n
          · by_cases hc_adv : L_q n ≤ c ∧ c < L_q n + advLen n
            · have he : (⟨c, hc_amp⟩ : Fin (W_amp n)) =
                  blockEmb (L_q n) (hLq_add_adv_le n) ⟨c - L_q n, by omega⟩ :=
                Fin.ext (by simp; omega)
              rw [readBit_of_lt _ hc_amp, readBit_of_lt _ hc_amp, he, glue_apply_emb,
                glue_apply_emb]
            · have hnot_adv : ∀ j : Fin (advLen n),
                  (blockEmb (L_q n) (hLq_add_adv_le n) j).val ≠ c := by
                intro j; have := j.2; simp; omega
              rw [readBit_glue_of_forall_ne _ _ _ hnot_adv,
                readBit_glue_of_forall_ne _ _ _ hnot_adv,
                readBit_of_lt _ hc_amp, readBit_inputState_of_le (by rw [hqs_len s]; omega)]
          · rw [readBit_of_le _ (not_lt.mp hc_amp), readBit_of_le _ (not_lt.mp hc_amp)]
      change measureProb (U_amp (X_s s Φ₀))
          (univ.filter fun y : Fin (W_amp n) → Bool ↦ ¬ y ⟨0, hWamp_pos n⟩ = bStar.getD s false) ≤ _
      rw [hXΦ]
      have hmem_iff : q_s s ∈ fixedPermGELang ↔ bStar.getD s false = true := by
        have hstep := msbBits_step hV_lt hs
        have hdec := decFixedPermQuery_encFixedPermQuery (bT := bT n) hA_len hA_rows hA_lt (by
          have hrem : msbPrefixVal s (bT n) bStar + 2 ^ (bT n - 1 - s) < 2 ^ bT n := by
            have hle_V : msbPrefixVal s (bT n) bStar ≤ V := by
              have hinv : ∀ k ≤ bT n, msbPrefixVal k (bT n) bStar ≤ V := by
                intro k hk; induction k with
                | zero => simp [msbPrefixVal_zero]
                | succ k ih =>
                  rw [msbPrefixVal_succ, msbBits_step hV_lt (by omega)]
                  split_ifs with h
                  · exact of_decide_eq_true h
                  · simpa using ih (by omega)
              exact hinv s hs.le
            -- Upper bound `msbPrefixVal s (bT n) bStar + 2 ^ (bT n - s) ≤ 2 ^ bT n`:
            have hbound : msbPrefixVal s (bT n) bStar + 2 ^ (bT n - s) ≤ 2 ^ bT n := by
              clear * - hs
              induction s with
              | zero => simp [msbPrefixVal_zero]
              | succ k ih =>
                have hk := ih (by omega)
                rw [msbPrefixVal_succ]
                have hpow : 2 ^ (bT n - k) = 2 ^ (bT n - (k + 1)) + 2 ^ (bT n - (k + 1)) := by
                  rw [show bT n - k = (bT n - (k + 1)) + 1 by omega, pow_succ]; ring
                rw [hpow] at hk
                rw [show bT n - 1 - k = bT n - (k + 1) by omega]
                have he0 : 0 ≤ 2 ^ (bT n - (k + 1)) := Nat.zero_le _
                split_ifs <;> linarith
            have hpow_lt : 2 ^ (bT n - 1 - s) < 2 ^ (bT n - s) :=
              Nat.pow_lt_pow_right (by norm_num) (by omega)
            omega
          exact hrem)
        rw [mem_fixedPermGELang_iff]
        dsimp only [q_s]
        rw [hdec]
        dsimp only [bStar, T_s] at hstep ⊢
        rw [hstep, decide_eq_true_iff]
      have hU_len : ∀ (m : ℕ) (w : List Bool), w.length = m →
          (w ∈ fixedPermGELang → 2 / 3 ≤ measureProb
            (Circuit.eval (Circuit.ofCodes (U.width m) (U.gates m))
              (embedState (blockEmb m (U.add_witnessLength_le m))
                (inputState (U.width m) w) (ψ m))) (accepting (U.width m))) ∧
          (w ∉ fixedPermGELang → measureProb
            (Circuit.eval (Circuit.ofCodes (U.width m) (U.gates m))
              (embedState (blockEmb m (U.add_witnessLength_le m))
                (inputState (U.width m) w) (ψ m))) (accepting (U.width m)) ≤ 1 / 3) := by
        intro m w hw; subst hw; exact hU_dec w
      have hU_in := hU_len (L_q n) (q_s s) (hqs_len s)
      have hLq_adv_base : L_q n + 2 * R_amp n * U.witnessLength (L_q n) ≤ W_base n := by
        have := U.le_width (L_q n); dsimp [W_base, advLen]; omega
      cases hb : bStar.getD s false
      · have hnot : q_s s ∉ fixedPermGELang := by rw [hmem_iff, hb]; decide
        have hle := hU_in.2 hnot
        have hamp_le := measureProb_qmaAmplify_tensorPower_le
          (U.add_witnessLength_le (L_q n)) (Nat.le_add_right _ _) hLq_adv_base
          (U.width_pos (L_q n)) (U.wellFormed (L_q n)) (hqs_len s) (hψ_unit (L_q n)) hle
        have hset : (univ.filter fun y : Fin (W_amp n) → Bool ↦ ¬ y ⟨0, hWamp_pos n⟩ = false) =
            accepting (W_amp n) := by
          ext y; simp [mem_accepting (hWamp_pos n)]
        rw [hset]
        exact hamp_le.trans (eight_ninths_pow_six_mul_le (eAmp n))
      · have hmem : q_s s ∈ fixedPermGELang := by rw [hmem_iff, hb]
        have hge := hU_in.1 hmem
        have hamp_ge :
            1 - ((8 : ℝ) / 9) ^ R_amp n ≤
              measureProb
                (U_amp (embedState (blockEmb (L_q n) (hLq_add_adv_le n))
                  (inputState (W_amp n) (q_s s)) (Ψ_honest n)))
                (accepting (W_amp n)) :=
          measureProb_qmaAmplify_tensorPower_ge
            (U.add_witnessLength_le (L_q n)) (Nat.le_add_right _ _) hLq_adv_base
            (U.width_pos (L_q n)) (U.wellFormed (L_q n)) (hqs_len s) (hψ_unit (L_q n)) hge
        have hset : (univ.filter fun y : Fin (W_amp n) → Bool ↦ ¬ y ⟨0, hWamp_pos n⟩ = true) =
            (accepting (W_amp n))ᶜ := by
          ext y; simp [mem_accepting (hWamp_pos n)]
        rw [hset, measureProb_compl]
        have hnorm1 : ‖U_amp (embedState (blockEmb (L_q n) (hLq_add_adv_le n))
            (inputState (W_amp n) (q_s s)) (Ψ_honest n))‖ = 1 := by
          rw [LinearIsometryEquiv.norm_map, LinearIsometry.norm_map]
          exact norm_tensorPowerQubits (hψ_unit (L_q n))
        rw [hnorm1, one_pow]
        have h89 := eight_ninths_pow_six_mul_le (eAmp n)
        linarith
    exact Real.le_sqrt_of_sq_le hsq
  -- Assemble the final error bound via `one_sub_two_mul_le_norm_sq_applySeq`!
  set Ψ_out := Circuit.eval (Circuit.ofCodes (W_eval n) (gs_eval n))
    (embedState eAdv bg (Ψ_honest n))
  have hΨ_out_unit : ‖Ψ_out‖ = 1 := by
    rw [LinearIsometryEquiv.norm_map, LinearIsometry.norm_map]
    exact norm_tensorPowerQubits (hψ_unit (L_q n))
  have hgood_ge :
      ‖applySeq ((List.range (bT n)).map N_s) Φ₀‖ ^ 2 ≤
        measureProb Ψ_out (univ.filter fun y : Fin (W_eval n) → Bool ↦
          ∀ j : Fin (bP n), y ⟨outBase n + j.val, by
            dsimp [W_eval, scrBase]; omega⟩ = outTrue.getD j.val false) := by
    have hproj_final :
        projAns (bT n) le_rfl Ψ_out =
          embedState embAmp bgFinal (applySeq ((List.range (bT n)).map N_s) Φ₀) := by
      dsimp only [Ψ_out, gs_eval]
      rw [hinit_eq, Circuit.ofCodes_append, Quantum.Circuit.eval_append, hmod_comm,
        hloop_proj (bT n) le_rfl, hmod_eval]
    have hnorm_proj :
        ‖applySeq ((List.range (bT n)).map N_s) Φ₀‖ ^ 2 = ‖projAns (bT n) le_rfl Ψ_out‖ ^ 2 := by
      rw [hproj_final, LinearIsometry.norm_map]
    rw [hnorm_proj, norm_projOutcomes_sq]
    -- Every basis string `y` with `projAns (bT n) le_rfl Ψ_out ≠ 0` has `out_reg = outTrue`!
    have hsupp : ∀ y : Fin (W_eval n) → Bool,
        (∀ u : Fin (bT n), y ⟨ansBase n + u.val, by
            have := u.2; dsimp [W_eval, scrBase, outBase, inBase]; omega⟩ =
          bStar.getD u.val false) →
        Ψ_out.ofLp y ≠ 0 →
        ∀ j : Fin (bP n), y ⟨outBase n + j.val, by dsimp [W_eval, scrBase]; omega⟩ =
          outTrue.getD j.val false := by
      intro y hy_ans hy_ne j
      have hpy_ne : (projAns (bT n) le_rfl Ψ_out).ofLp y ≠ 0 := by
        simpa [projAns, projOutcomes_apply, hy_ans] using hy_ne
      rw [hproj_final, embedState_apply] at hpy_ne
      have ha : AgreeOff embAmp y bgFinal := by
        by_contra hnot; exact hpy_ne (by simp [hnot])
      have hoff : ∀ i : Fin (W_amp n), embAmp i ≠
          ⟨outBase n + j.val, by dsimp [W_eval, scrBase]; omega⟩ := by
        intro i hi; have := i.2; have := congrArg Fin.val hi
        dsimp [embAmp, outBase, inBase, ansBase] at this; omega
      rw [ha _ hoff]
      dsimp only [bgFinal]
      rw [ite_eq_left (by omega), Nat.add_sub_cancel_left]
    simp only [measureProb]
    let S₁ : Finset (Fin (W_eval n) → Bool) := univ.filter fun y ↦
      ∀ u : Fin (bT n), y ⟨ansBase n + u.val, by
        have := u.2; dsimp [W_eval, scrBase, outBase, inBase]; omega⟩ = bStar.getD u.val false
    let S₂ : Finset (Fin (W_eval n) → Bool) := univ.filter fun y ↦
      ∀ j : Fin (bP n), y ⟨outBase n + j.val, by dsimp [W_eval, scrBase]; omega⟩ =
        outTrue.getD j.val false
    change ∑ y ∈ S₁, ‖Ψ_out.ofLp y‖ ^ 2 ≤ ∑ y ∈ S₂, ‖Ψ_out.ofLp y‖ ^ 2
    calc
      ∑ y ∈ S₁, ‖Ψ_out.ofLp y‖ ^ 2
        = ∑ y ∈ S₁ ∩ S₂, ‖Ψ_out.ofLp y‖ ^ 2 := by
            refine (Finset.sum_subset Finset.inter_subset_left fun y hy hnot ↦ ?_).symm
            by_contra hne
            have hy_ne : Ψ_out.ofLp y ≠ 0 := fun h0 ↦ hne (by simp [h0])
            exact hnot (mem_inter.mpr ⟨hy, mem_filter.mpr
              ⟨mem_univ _, hsupp y (mem_filter.mp hy).2 hy_ne⟩⟩)
      _ ≤ ∑ y ∈ S₂, ‖Ψ_out.ofLp y‖ ^ 2 :=
            Finset.sum_le_sum_of_subset_of_nonneg Finset.inter_subset_right fun _ _ _ ↦ sq_nonneg _
  have hseq_lb :
      1 - 2 * (bT n : ℝ) * Real.sqrt (((2 : ℝ) ^ eAmp n)⁻¹) ≤
        ‖applySeq ((List.range (bT n)).map N_s) Φ₀‖ ^ 2 := by
    have h1 := one_sub_two_mul_le_norm_sq_applySeq ((List.range (bT n)).map N_s)
      (fun M hM w ↦ by
        obtain ⟨s, -, rfl⟩ := List.mem_map.mp hM
        exact norm_uncomputeProj_le _ _ w)
      hΦ₀_unit
    have hsum_le : (((List.range (bT n)).map N_s).map fun M ↦ ‖M Φ₀ - Φ₀‖).sum ≤
        (bT n : ℝ) * Real.sqrt (((2 : ℝ) ^ eAmp n)⁻¹) := by
      rw [List.map_map]
      have hgen : ∀ m ≤ bT n,
          ((List.range m).map fun s ↦ ‖N_s s Φ₀ - Φ₀‖).sum ≤
            (m : ℝ) * Real.sqrt (((2 : ℝ) ^ eAmp n)⁻¹) := by
        intro m hm; induction m with
        | zero => simp
        | succ m ih =>
          rw [List.range_succ, List.map_append, List.map_singleton, List.sum_append,
            List.sum_singleton]
          have h1' := ih (by omega)
          have h2' := hdisp m (by omega)
          push_cast; linarith
      exact hgen (bT n) le_rfl
    linarith
  have hcompl_eq :
      (univ.filter fun y : Fin (W_eval n) → Bool ↦
        ¬ ∀ j : Fin (bP n), y ⟨outBase n + j.val, by
          dsimp [W_eval, scrBase]; omega⟩ = outTrue.getD j.val false) =
      (univ.filter fun y : Fin (W_eval n) → Bool ↦
        ∀ j : Fin (bP n), y ⟨outBase n + j.val, by
          dsimp [W_eval, scrBase]; omega⟩ = outTrue.getD j.val false)ᶜ := by
    ext y; simp
  rw [hcompl_eq, measureProb_compl, hΨ_out_unit, one_pow]
  linarith

end Papers.arxiv_2403_09994
