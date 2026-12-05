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

public import Papers.arxiv_2402_13324.KretschmerOracleHadamard

import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.BitString
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.List
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.Div
import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Length
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.MeasureTheory.OuterMeasure.BorelCantelli

/-!
# Kretschmer Oracle Collapse `PromiseBQP^O = PromiseQMA^O`

Proves the `PromiseBQP^O = PromiseQMA^O` half of Theorem `thm:kre21` (`main.tex:345-353`):
for almost every `Ψ ~ kretschmerMeasure` and the stratified classical oracle
`C = kretschmerClassicalOracle`, every problem in `PromiseQMA^{O(C, Ψ)}` is decided in
`PromiseBQP^{O(C, Ψ)}` uniformly across all input types `α` and binary encodings `enc`.

## Main results

* `ae_promiseBQP_eq_promiseQMA_kretschmerOracle`: almost surely under `kretschmerMeasure`,
  `PromiseBQPOracle (kretschmerOracle kretschmerClassicalOracle Ψ) enc =
    PromiseQMAOracle (kretschmerOracle kretschmerClassicalOracle Ψ) enc`
  for all types `α : Type` and encodings `enc : α ↪ List Bool`.
-/

public section

namespace Papers.arxiv_2402_13324

open Cslib.Quantum Turing.MultiTapeTM MeasureTheory ProbabilityTheory Finset
open scoped BigOperators NNReal

/-! ### Tomography parameters and polynomial-time schedule -/

private def cutTarget (V : QPTAlgorithm) (n : ℕ) : ℕ :=
  20000000 * ((V.steps n + 1) * (V.steps n + 1)) * (n + 1)

private def cutLevel (V : QPTAlgorithm) (n : ℕ) : ℕ :=
  natLog2PlusOne (cutTarget V n)

private def cutDim (V : QPTAlgorithm) (n : ℕ) : ℕ :=
  2 ^ cutLevel V n

private def tomoCoords (V : QPTAlgorithm) (n : ℕ) : ℕ :=
  tomographyNumCoords (cutLevel V n)

private def tomoReps (V : QPTAlgorithm) (n : ℕ) : ℕ :=
  let s := 1000 * (V.steps n + 1) * cutDim V n
  (tomoCoords V n + 4) * (s * s)

private def tomoTotal (V : QPTAlgorithm) (n : ℕ) : ℕ :=
  tomoCoords V n * tomoReps V n

private def tomoQueryLenBound (V : QPTAlgorithm) (n : ℕ) : ℕ :=
  6 * cutLevel V n + 7

private def tomoOutLenBound (vCode : ℕ) (V : QPTAlgorithm) (n : ℕ) : ℕ :=
  let M := cutLevel V n
  let R := tomoReps V n
  let K := tomoCoords V n
  8 * vCode + 4 * n + 4 * M + 2 * R + 2 * K * (2 * R + 1) + V.width n + 20

private theorem cutTarget_ge_1024 (V : QPTAlgorithm) (n : ℕ) :
    1024 ≤ cutTarget V n := by
  unfold cutTarget
  have h1 : 1 ≤ (V.steps n + 1) * (V.steps n + 1) :=
    Nat.mul_pos (Nat.succ_pos _) (Nat.succ_pos _)
  have h2 : 1 ≤ n + 1 := Nat.succ_pos n
  have h3 : 1 ≤ ((V.steps n + 1) * (V.steps n + 1)) * (n + 1) := Nat.mul_pos h1 h2
  nlinarith

private theorem cutTarget_ge_main (V : QPTAlgorithm) (n : ℕ) :
    20000000 * (V.steps n + 1) ^ 2 * (n + 1) ≤ cutTarget V n := by
  simp [cutTarget, sq]

private theorem cutDim_gt_target (V : QPTAlgorithm) (n : ℕ) :
    cutTarget V n < cutDim V n :=
  lt_two_pow_natLog2PlusOne (by have := cutTarget_ge_1024 V n; omega)

private theorem cutDim_le_two_target (V : QPTAlgorithm) (n : ℕ) :
    cutDim V n ≤ 2 * cutTarget V n :=
  two_pow_natLog2PlusOne_le (by have := cutTarget_ge_1024 V n; omega)

private theorem cutDim_pos (V : QPTAlgorithm) (n : ℕ) : 0 < cutDim V n := by
  have h1 := cutTarget_ge_1024 V n
  have h2 := cutDim_gt_target V n
  omega

private theorem tomoReps_pos (V : QPTAlgorithm) (n : ℕ) : 0 < tomoReps V n := by
  unfold tomoReps
  have hD := cutDim_pos V n
  positivity

private theorem computableInPolyTime_cutTarget (V : QPTAlgorithm) :
    ComputableInPolyTime (cutTarget V) encUnary encUnary := by
  have hst1 : ComputableInPolyTime (fun n => V.steps n + 1) encUnary encUnary :=
    ComputableInPolyTime.unary_add.comp
      (V.computableInPolyTime_steps.prod (ComputableInPolyTime.const 1))
  have hsq : ComputableInPolyTime (fun n => (V.steps n + 1) * (V.steps n + 1)) encUnary encUnary :=
    ComputableInPolyTime.unary_mul.comp (hst1.prod hst1)
  have h20 : ComputableInPolyTime (fun n => 20000000 * ((V.steps n + 1) * (V.steps n + 1)))
      encUnary encUnary :=
    ComputableInPolyTime.unary_mul.comp ((ComputableInPolyTime.const 20000000).prod hsq)
  have hn1 : ComputableInPolyTime (fun n => n + 1) encUnary encUnary :=
    ComputableInPolyTime.unary_add.comp
      ((ComputableInPolyTime.id' (encIn := encUnary)).prod (ComputableInPolyTime.const 1))
  exact ComputableInPolyTime.unary_mul.comp (h20.prod hn1)

private theorem computableInPolyTime_cutLevel (V : QPTAlgorithm) :
    ComputableInPolyTime (cutLevel V) encUnary encUnary :=
  computableInPolyTime_natLog2PlusOne.comp (computableInPolyTime_cutTarget V)

private theorem computableInPolyTime_cutDim (V : QPTAlgorithm) :
    ComputableInPolyTime (cutDim V) encUnary encUnary := by
  refine computableInPolyTime_twoPow_of_polyBounded (computableInPolyTime_cutLevel V) ?_
  obtain ⟨p, hp, hbd⟩ := (computableInPolyTime_cutTarget V).polyBounded_length
  have hu : ∀ k : ℕ, (encUnary k).length = k := fun _ => List.length_replicate
  refine ⟨fun m => 2 * p m, ?_, fun n => ?_⟩
  · rw [Cslib.polynomiallyBounded_iff_le] at hp ⊢
    rcases hp with ⟨c, d, hcd⟩
    refine ⟨2 * c, d, fun m => ?_⟩
    rw [mul_assoc]
    exact Nat.mul_le_mul_left 2 (hcd m)
  · have hle := hbd n
    dsimp only at hle ⊢
    rw [hu] at hle
    exact (cutDim_le_two_target V n).trans (Nat.mul_le_mul_left 2 hle)

private theorem computableInPolyTime_tomoCoords (V : QPTAlgorithm) :
    ComputableInPolyTime (tomoCoords V) encUnary encUnary := by
  have hM := computableInPolyTime_cutLevel V
  have hD := computableInPolyTime_cutDim V
  have h : ComputableInPolyTime (fun n => 2 * cutLevel V n * cutDim V n * cutDim V n)
      encUnary encUnary := by fun_prop
  refine h.of_enc_eq fun n => ?_
  congr 1
  unfold tomoCoords cutDim
  rw [tomographyNumCoords_eq]

private theorem computableInPolyTime_tomoReps (V : QPTAlgorithm) :
    ComputableInPolyTime (tomoReps V) encUnary encUnary := by
  have := V.computableInPolyTime_steps
  have := computableInPolyTime_cutDim V
  have := computableInPolyTime_tomoCoords V
  unfold tomoReps; dsimp only; fun_prop

private theorem computableInPolyTime_tomoTotal (V : QPTAlgorithm) :
    ComputableInPolyTime (tomoTotal V) encUnary encUnary := by
  have := computableInPolyTime_tomoCoords V
  have := computableInPolyTime_tomoReps V
  unfold tomoTotal; fun_prop

private theorem computableInPolyTime_tomoQueryLenBound (V : QPTAlgorithm) :
    ComputableInPolyTime (tomoQueryLenBound V) encUnary encUnary := by
  have := computableInPolyTime_cutLevel V
  unfold tomoQueryLenBound; fun_prop

private theorem computableInPolyTime_tomoOutLenBound (vCode : ℕ) (V : QPTAlgorithm) :
    ComputableInPolyTime (tomoOutLenBound vCode V) encUnary encUnary := by
  have := computableInPolyTime_cutLevel V
  have := computableInPolyTime_tomoReps V
  have := computableInPolyTime_tomoCoords V
  have := V.computableInPolyTime_width
  unfold tomoOutLenBound; dsimp only; fun_prop

/-! ### Tomography query generator, postprocessor, and finite lookup table -/

private def tomoMkQuery (V : QPTAlgorithm) (p : List Bool × List Bool) : List Bool :=
  let n := p.1.length
  let D := cutDim V n
  let R := tomoReps V n
  let t := p.2.length
  let j := t / R
  let isImag := decide (j - 2 * (j / 2) = 1)
  let q1 := j / 2
  let zIdx := q1 - D * (q1 / D)
  let q2 := q1 / D
  let kIdx := q2 - D * (q2 / D)
  let lam := q2 / D
  encHadamardQuery ((natToBits lam kIdx, natToBits lam zIdx), isImag)

private theorem computableInPolyTime_tomoMkQuery (V : QPTAlgorithm) :
    ComputableInPolyTime (tomoMkQuery V) (encPair encBits encBits) encBits := by
  unfold tomoMkQuery
  dsimp only
  let E := encPair encBits encBits
  have hn : ComputableInPolyTime (fun p : List Bool × List Bool => p.1.length) E encUnary := by
    fun_prop
  have hD : ComputableInPolyTime (fun p : List Bool × List Bool => cutDim V p.1.length)
      E encUnary := (computableInPolyTime_cutDim V).comp hn
  have hR : ComputableInPolyTime (fun p : List Bool × List Bool => tomoReps V p.1.length)
      E encUnary := (computableInPolyTime_tomoReps V).comp hn
  have hj : ComputableInPolyTime
      (fun p : List Bool × List Bool => p.2.length / tomoReps V p.1.length) E encUnary := by
    fun_prop
  have hj2 : ComputableInPolyTime
      (fun p : List Bool × List Bool => p.2.length / tomoReps V p.1.length / 2) E encUnary :=
    (ComputableInPolyTime.unary_div_const 2).comp hj
  have hrem : ComputableInPolyTime
      (fun p : List Bool × List Bool =>
        p.2.length / tomoReps V p.1.length - 2 * (p.2.length / tomoReps V p.1.length / 2))
      E encUnary := by fun_prop
  have hisImag := ComputableInPolyTime.decide_eq' hrem (ComputableInPolyTime.const 1)
  have hq2 : ComputableInPolyTime
      (fun p : List Bool × List Bool =>
        p.2.length / tomoReps V p.1.length / 2 / cutDim V p.1.length) E encUnary := by fun_prop
  have hzIdx : ComputableInPolyTime
      (fun p : List Bool × List Bool =>
        p.2.length / tomoReps V p.1.length / 2 -
          cutDim V p.1.length * (p.2.length / tomoReps V p.1.length / 2 / cutDim V p.1.length))
      E encUnary := by fun_prop
  have hlam : ComputableInPolyTime
      (fun p : List Bool × List Bool =>
        p.2.length / tomoReps V p.1.length / 2 / cutDim V p.1.length / cutDim V p.1.length)
      E encUnary := by fun_prop
  have hkIdx : ComputableInPolyTime
      (fun p : List Bool × List Bool =>
        p.2.length / tomoReps V p.1.length / 2 / cutDim V p.1.length -
          cutDim V p.1.length *
            (p.2.length / tomoReps V p.1.length / 2 / cutDim V p.1.length / cutDim V p.1.length))
      E encUnary := by fun_prop
  have henc : ComputableInPolyTime (fun q : HadamardQuery => encHadamardQuery q)
      (encPair (encPair encBits encBits) encBool) encBits :=
    ComputableInPolyTime.of_eq (encIn := encPair (encPair encBits encBits) encBool)
      (encOut := encBits) (f := encHadamardQuery) encHadamardQuery_eq
  exact henc.comp
    (((computableInPolyTime_natToBits.comp (hlam.prod hkIdx)).prod
      (computableInPolyTime_natToBits.comp (hlam.prod hzIdx))).prod hisImag)

private theorem length_tomoMkQuery_le (V : QPTAlgorithm) (x bs : List Bool)
    (h : bs.length < tomoTotal V x.length) :
    (tomoMkQuery V (x, bs)).length ≤ tomoQueryLenBound V x.length := by
  unfold tomoMkQuery tomoQueryLenBound
  dsimp only
  set n := x.length
  set M := cutLevel V n
  set D := cutDim V n
  set R := tomoReps V n
  have hDpos : 0 < D := cutDim_pos V n
  have hRpos : 0 < R := tomoReps_pos V n
  have hj_lt : bs.length / R < 2 * M * D * D := by
    have htot : tomoTotal V n = 2 * M * D * D * R := by
      unfold tomoTotal tomoCoords
      rw [tomographyNumCoords_eq]
      rfl
    rw [htot] at h
    exact Nat.div_lt_of_lt_mul (by linarith)
  have hq1_lt : bs.length / R / 2 < M * D * D := by
    have : 2 * (M * D * D) = 2 * M * D * D := by ring
    omega
  have hq2_lt : bs.length / R / 2 / D < M * D :=
    Nat.div_lt_of_lt_mul (by linarith)
  have hlam_lt : bs.length / R / 2 / D / D < M :=
    Nat.div_lt_of_lt_mul (by linarith)
  rw [encHadamardQuery_eq, length_encPair]
  dsimp only
  rw [length_encPair]
  dsimp only
  simp only [encBits_apply, length_natToBits]
  have hblen : (encBool (decide (bs.length / R - 2 * (bs.length / R / 2) = 1))).length = 1 := by
    cases decide (bs.length / R - 2 * (bs.length / R / 2) = 1) <;> rfl
  rw [hblen]
  omega

private theorem tomoMkQuery_eq_of_coordIdx (V : QPTAlgorithm) (x bs : List Bool)
    {lam : ℕ} (hlam : lam < cutLevel V x.length) (k z : Fin lam → Bool) (isImag : Bool)
    {r : ℕ} (hr : r < tomoReps V x.length)
    (hlen : bs.length = tomographyCoordIdx (cutLevel V x.length) lam k z isImag *
      tomoReps V x.length + r) :
    tomoMkQuery V (x, bs) = encHadamardQuery ((List.ofFn k, List.ofFn z), isImag) := by
  unfold tomoMkQuery
  dsimp only
  set n := x.length
  set M := cutLevel V n
  set D := cutDim V n
  set R := tomoReps V n
  have hDpos : 0 < D := cutDim_pos V n
  have hRpos : 0 < R := tomoReps_pos V n
  have hk_lt : bitsToNat (List.ofFn k) < D := by
    have h1 := bitsToNat_lt_two_pow (List.ofFn k)
    rw [List.length_ofFn] at h1
    exact lt_of_lt_of_le h1 (Nat.pow_le_pow_right (by norm_num) hlam.le)
  have hz_lt : bitsToNat (List.ofFn z) < D := by
    have h1 := bitsToNat_lt_two_pow (List.ofFn z)
    rw [List.length_ofFn] at h1
    exact lt_of_lt_of_le h1 (Nat.pow_le_pow_right (by norm_num) hlam.le)
  set j := tomographyCoordIdx M lam k z isImag
  have hj_eq : bs.length / R = j := by
    rw [hlen, Nat.add_comm (j * R) r, Nat.add_mul_div_right r j hRpos,
      Nat.div_eq_of_lt hr, Nat.zero_add]
  have hj_def : j = (((lam * D + bitsToNat (List.ofFn k)) * D +
      bitsToNat (List.ofFn z)) * 2) + if isImag then 1 else 0 :=
    tomographyCoordIdx_eq M lam k z isImag
  have hq1_eq : j / 2 = (lam * D + bitsToNat (List.ofFn k)) * D + bitsToNat (List.ofFn z) := by
    rw [hj_def]; cases isImag <;> simp; omega
  have hisImag_eq : decide (j - 2 * (j / 2) = 1) = isImag := by
    rw [hq1_eq, hj_def]; cases isImag
    · simp; omega
    · simp; omega
  have hq2_eq : j / 2 / D = lam * D + bitsToNat (List.ofFn k) := by
    rw [hq1_eq, Nat.add_comm ((lam * D + bitsToNat (List.ofFn k)) * D),
      Nat.add_mul_div_right _ _ hDpos, Nat.div_eq_of_lt hz_lt, Nat.zero_add]
  have hzIdx_eq : j / 2 - D * (j / 2 / D) = bitsToNat (List.ofFn z) := by
    rw [hq2_eq, hq1_eq]
    have : D * (lam * D + bitsToNat (List.ofFn k)) = (lam * D + bitsToNat (List.ofFn k)) * D :=
      Nat.mul_comm _ _
    omega
  have hlam_eq : j / 2 / D / D = lam := by
    rw [hq2_eq, Nat.add_comm (lam * D), Nat.add_mul_div_right _ _ hDpos,
      Nat.div_eq_of_lt hk_lt, Nat.zero_add]
  have hkIdx_eq : j / 2 / D - D * (j / 2 / D / D) = bitsToNat (List.ofFn k) := by
    rw [hlam_eq, hq2_eq]
    have : D * lam = lam * D := Nat.mul_comm _ _
    omega
  rw [hj_eq, hisImag_eq, hzIdx_eq, hkIdx_eq, hlam_eq]
  have hkb : natToBits lam (bitsToNat (List.ofFn k)) = List.ofFn k := by
    simpa [List.length_ofFn] using natToBits_bitsToNat (List.ofFn k)
  have hzb : natToBits lam (bitsToNat (List.ofFn z)) = List.ofFn z := by
    simpa [List.length_ofFn] using natToBits_bitsToNat (List.ofFn z)
  rw [hkb, hzb]

private def tomoCounts (V : QPTAlgorithm) (x bs : List Bool) : List ℕ :=
  let n := x.length
  let R := tomoReps V n
  let K := tomoCoords V n
  (List.range K).map fun j => ((bs.drop (j * R)).take R).count true

private def tomoPost (vCode : ℕ) (V : QPTAlgorithm) (p : List Bool × List Bool) : List Bool :=
  let x := p.1
  let bs := p.2
  let n := x.length
  let M := cutLevel V n
  let R := tomoReps V n
  let counts := tomoCounts V x bs
  let pad := List.replicate (V.width n) false
  encKretschmerQuery (((vCode, x), (M, R)), (counts, pad))

private theorem computableInPolyTime_tomoPost (vCode : ℕ) (V : QPTAlgorithm) :
    ComputableInPolyTime (tomoPost vCode V) (encPair encBits encBits) encBits := by
  unfold tomoPost tomoCounts
  dsimp only
  have hx : ComputableInPolyTime (fun p : List Bool × List Bool => p.1)
      (encPair encBits encBits) encBits := ComputableInPolyTime.fst _ _
  have hn : ComputableInPolyTime (fun p : List Bool × List Bool => p.1.length)
      (encPair encBits encBits) encUnary := by fun_prop
  have hM : ComputableInPolyTime (fun p : List Bool × List Bool => cutLevel V p.1.length)
      (encPair encBits encBits) encUnary := (computableInPolyTime_cutLevel V).comp hn
  have hR : ComputableInPolyTime (fun p : List Bool × List Bool => tomoReps V p.1.length)
      (encPair encBits encBits) encUnary := (computableInPolyTime_tomoReps V).comp hn
  have hK : ComputableInPolyTime (fun p : List Bool × List Bool => tomoCoords V p.1.length)
      (encPair encBits encBits) encUnary := (computableInPolyTime_tomoCoords V).comp hn
  have hW : ComputableInPolyTime (fun p : List Bool × List Bool => V.width p.1.length)
      (encPair encBits encBits) encUnary := V.computableInPolyTime_width.comp hn
  have hcounts : ComputableInPolyTime
      (fun p : List Bool × List Bool =>
        (List.range (tomoCoords V p.1.length)).map fun j =>
          ((p.2.drop (j * tomoReps V p.1.length)).take (tomoReps V p.1.length)).count true)
      (encPair encBits encBits) (encList encUnary) := by
    refine ComputableInPolyTime.mapWithInput (ComputableInPolyTime.range.comp hK) ?_
    have hR' : ComputableInPolyTime
        (fun s : (List Bool × List Bool) × ℕ => tomoReps V s.1.1.length)
        (encPair (encPair encBits encBits) encUnary) encUnary :=
      hR.comp (ComputableInPolyTime.fst _ _)
    have hslice : ComputableInPolyTime
        (fun s : (List Bool × List Bool) × ℕ =>
          (s.1.2.drop (s.2 * tomoReps V s.1.1.length)).take (tomoReps V s.1.1.length))
        (encPair (encPair encBits encBits) encUnary) encBits := by fun_prop
    exact ComputableInPolyTime.bitsCountWithInput hslice (ComputableInPolyTime.const true)
  have henc := ComputableInPolyTime.of_eq
    (encIn := encPair (encPair (encPair encUnary encBits) (encPair encUnary encUnary))
      (encPair (encList encUnary) encBits))
    (encOut := encBits) (f := encKretschmerQuery) encKretschmerQuery_eq
  exact henc.comp
    ((((ComputableInPolyTime.const (encIn := encPair encBits encBits) (encOut := encUnary)
        vCode).prod hx).prod (hM.prod hR)).prod
      (hcounts.prod ((ComputableInPolyTime.bitsReplicate false).comp hW)))

private theorem length_tomoPost_le (vCode : ℕ) (V : QPTAlgorithm) (x bs : List Bool) :
    (tomoPost vCode V (x, bs)).length ≤ tomoOutLenBound vCode V x.length := by
  unfold tomoPost tomoOutLenBound
  dsimp only
  set n := x.length
  set M := cutLevel V n
  set R := tomoReps V n
  set K := tomoCoords V n
  set counts := tomoCounts V x bs
  have hcounts_len : (encList encUnary counts).length ≤ K * (2 * R + 1) := by
    rw [length_encList]
    have hmap_le : ∀ (l : List ℕ), (∀ a ∈ l, a ≤ R) →
        (l.map fun a => 2 * (encUnary a).length + 1).sum ≤ l.length * (2 * R + 1) := by
      intro l hl
      induction l with
      | nil => simp
      | cons a rest ih =>
        simp only [List.map_cons, List.sum_cons, List.length_cons]
        have ha : a ≤ R := hl a (List.mem_cons_self ..)
        have hlen : (encUnary a).length = a := List.length_replicate
        have hrest := ih fun b hb => hl b (List.mem_cons_of_mem _ hb)
        have hmul : (rest.length + 1) * (2 * R + 1) = rest.length * (2 * R + 1) + (2 * R + 1) :=
          Nat.succ_mul _ _
        rw [hlen, hmul]
        omega
    have hall : ∀ a ∈ counts, a ≤ R := by
      intro a ha
      simp only [counts, tomoCounts, List.mem_map, List.mem_range] at ha
      rcases ha with ⟨j, _, rfl⟩
      exact (List.count_le_length).trans (List.length_take_le _ _)
    have hlen_c : counts.length = K := by simp [counts, tomoCounts, K, n]
    simpa [hlen_c] using hmap_le counts hall
  rw [encKretschmerQuery_eq, length_encPair]
  dsimp only
  rw [length_encPair, length_encPair, length_encPair, length_encPair]
  dsimp only
  have hu : ∀ k : ℕ, (encUnary k).length = k := fun _ => List.length_replicate
  have hmul2 : 2 * (K * (2 * R + 1)) = 2 * K * (2 * R + 1) := by ring
  simp only [hu, encBits_apply, List.length_replicate]
  omega

private theorem width_le_length_tomoPost (vCode : ℕ) (V : QPTAlgorithm) (x bs : List Bool) :
    V.width x.length ≤ (tomoPost vCode V (x, bs)).length := by
  unfold tomoPost; dsimp only
  rw [encKretschmerQuery_eq, length_encPair]; dsimp only
  have h2 : (encPair (encList encUnary) encBits
        (tomoCounts V x bs, List.replicate (V.width x.length) false)).length =
      2 * (encList encUnary (tomoCounts V x bs)).length + 1 +
        (encBits (List.replicate (V.width x.length) false)).length := length_encPair _
  rw [h2]; dsimp only [encBits_apply]; rw [List.length_replicate]; omega

private def tomoAlg (vCode : ℕ) (V : QPTAlgorithm) : QPTAlgorithm :=
  adaptiveBitLoop hadamardTestAlg (tomoTotal V) (tomoQueryLenBound V)
    (tomoMkQuery V) (tomoPost vCode V)
    (computableInPolyTime_tomoTotal V)
    (computableInPolyTime_tomoQueryLenBound V)
    (computableInPolyTime_tomoMkQuery V)
    (computableInPolyTime_tomoPost vCode V)

private def allBitsOfLen : ℕ → List (List Bool)
  | 0 => [[]]
  | n + 1 => (allBitsOfLen n).map (false :: ·) ++ (allBitsOfLen n).map (true :: ·)

private theorem mem_allBitsOfLen : ∀ l : List Bool, l ∈ allBitsOfLen l.length
  | [] => by simp [allBitsOfLen]
  | false :: rest => by
    simp only [List.length_cons, allBitsOfLen, List.mem_append, List.mem_map]
    left; exact ⟨rest, mem_allBitsOfLen rest, rfl⟩
  | true :: rest => by
    simp only [List.length_cons, allBitsOfLen, List.mem_append, List.mem_map]
    right; exact ⟨rest, mem_allBitsOfLen rest, rfl⟩

private def kretschmerBQPDecider (vCode : ℕ) (V : QPTAlgorithm) (N₀ : ℕ)
    (badTable : List (List Bool)) : QPTAlgorithm :=
  seqTwoCalls (tomoAlg vCode V) classicalOracleReader
    id (tomoOutLenBound vCode V) id Prod.snd
    (fun p =>
      if p.1.length < N₀ then [badTable.any (fun w => decide (p.1 = w))]
      else p.2.2)
    ComputableInPolyTime.id'
    (computableInPolyTime_tomoOutLenBound vCode V)
    ComputableInPolyTime.id'
    (ComputableInPolyTime.snd _ _)
    (by
      let E := encPair encBits (encPair encBits encBits)
      have hx : ComputableInPolyTime (fun p : List Bool × List Bool × List Bool => p.1)
          E encBits := ComputableInPolyTime.fst _ _
      have hout₂ : ComputableInPolyTime (fun p : List Bool × List Bool × List Bool => p.2.2)
          E encBits := (ComputableInPolyTime.snd _ _).comp (ComputableInPolyTime.snd _ _)
      have hcond := ComputableInPolyTime.unary_lt.comp ((by fun_prop : ComputableInPolyTime
        (fun p : List Bool × List Bool × List Bool => p.1.length) E encUnary).prod
        (ComputableInPolyTime.const N₀))
      have hany := ComputableInPolyTime.anyConst badTable fun w _ =>
        ComputableInPolyTime.decide_eq' hx (ComputableInPolyTime.const w)
      exact ComputableInPolyTime.ite_decide hcond
        ((ComputableInPolyTime.of_finite fun b : Bool => [b]).comp hany) hout₂)

/-! ### Tomography accuracy and tail-average stability -/

private theorem abs_tailAvgMaxAccept_sub_le (C : List Bool → Bool) (V : QPTAlgorithm)
    (x : List Bool) (M : ℕ) {Φ₁ Φ₂ : StateSpace}
    (hΦ₁ : ∀ p ∈ lowIdxFinset M (V.width x.length), ‖Φ₁ p‖ = 1)
    (hΦ₂ : ∀ p ∈ lowIdxFinset M (V.width x.length), ‖Φ₂ p‖ = 1)
    {Δ : ℝ} (hΔ : 0 ≤ Δ)
    (hdist : ∀ p ∈ lowIdxFinset M (V.width x.length), ‖Φ₁ p - Φ₂ p‖ ≤ Δ) :
    |tailAvgMaxAccept C V x M Φ₁ - tailAvgMaxAccept C V x M Φ₂| ≤
      6 * (V.steps x.length : ℝ) * Δ := by
  let μ := Measure.pi fun p : highIdxFinset M (V.width x.length) => haarStateMeasure p.1.1
  let f₁ : ((p : highIdxFinset M (V.width x.length)) → Qubits p.1.1) → ℝ := fun Ψ_high =>
    maxAcceptProb V (kretschmerOracle C (mergeStateSpace M (V.width x.length) Φ₁ Ψ_high)) x
  let f₂ : ((p : highIdxFinset M (V.width x.length)) → Qubits p.1.1) → ℝ := fun Ψ_high =>
    maxAcceptProb V (kretschmerOracle C (mergeStateSpace M (V.width x.length) Φ₂ Ψ_high)) x
  have hf₁_meas : Measurable f₁ :=
    (measurable_maxAcceptProb_kretschmerOracle V C x).comp (measurable_mergeStateSpace M _ Φ₁)
  have hf₂_meas : Measurable f₂ :=
    (measurable_maxAcceptProb_kretschmerOracle V C x).comp (measurable_mergeStateSpace M _ Φ₂)
  have hf₁_int : Integrable f₁ μ :=
    Integrable.of_bound hf₁_meas.aestronglyMeasurable 1 (Filter.Eventually.of_forall fun _ => by
      rw [Real.norm_eq_abs, abs_of_nonneg (maxAcceptProb_nonneg _ _ _)]
      exact maxAcceptProb_le_one _ _ _)
  have hf₂_int : Integrable f₂ μ :=
    Integrable.of_bound hf₂_meas.aestronglyMeasurable 1 (Filter.Eventually.of_forall fun _ => by
      rw [Real.norm_eq_abs, abs_of_nonneg (maxAcceptProb_nonneg _ _ _)]
      exact maxAcceptProb_le_one _ _ _)
  have hae_norm : ∀ᵐ Ψ_high ∂μ, ∀ q : highIdxFinset M (V.width x.length), ‖Ψ_high q‖ = 1 := by
    rw [ae_all_iff]
    intro q
    have hmp := MeasureTheory.measurePreserving_eval
      (fun p : highIdxFinset M (V.width x.length) => haarStateMeasure p.1.1) q
    exact hmp.quasiMeasurePreserving.ae (ae_norm_eq_one_haarStateMeasure q.1.1)
  have hpt : ∀ᵐ Ψ_high ∂μ, |f₁ Ψ_high - f₂ Ψ_high| ≤ 6 * (V.steps x.length : ℝ) * Δ := by
    filter_upwards [hae_norm] with Ψ_high hnorm
    refine abs_maxAcceptProb_sub_le V _ _ x fun ψ hψ => ?_
    refine abs_acceptProb_kretschmerOracle_sub_le V C x hψ ?_ ?_ hΔ ?_
    · intro p hp
      rw [mergeStateSpace_apply]
      by_cases hlt : p.1 < M
      · simp only [hlt, ↓reduceIte]
        exact hΦ₁ p (mem_lowIdxFinset.mpr ⟨hlt, mem_activeIdxFinset.mp hp⟩)
      · have hhi : p ∈ highIdxFinset M (V.width x.length) :=
          mem_highIdxFinset.mpr ⟨by omega, mem_activeIdxFinset.mp hp⟩
        simp only [hlt, ↓reduceIte, hhi, ↓reduceDIte]
        exact hnorm ⟨p, hhi⟩
    · intro p hp
      rw [mergeStateSpace_apply]
      by_cases hlt : p.1 < M
      · simp only [hlt, ↓reduceIte]
        exact hΦ₂ p (mem_lowIdxFinset.mpr ⟨hlt, mem_activeIdxFinset.mp hp⟩)
      · have hhi : p ∈ highIdxFinset M (V.width x.length) :=
          mem_highIdxFinset.mpr ⟨by omega, mem_activeIdxFinset.mp hp⟩
        simp only [hlt, ↓reduceIte, hhi, ↓reduceDIte]
        exact hnorm ⟨p, hhi⟩
    · intro p hp
      rw [mergeStateSpace_apply, mergeStateSpace_apply]
      by_cases hlt : p.1 < M
      · simp only [hlt, ↓reduceIte]
        exact hdist p (mem_lowIdxFinset.mpr ⟨hlt, mem_activeIdxFinset.mp hp⟩)
      · simp only [hlt, ↓reduceIte, sub_self, norm_zero]
        exact hΔ
  rw [tailAvgMaxAccept_eq, tailAvgMaxAccept_eq]
  calc |∫ Ψ_high, f₁ Ψ_high ∂μ - ∫ Ψ_high, f₂ Ψ_high ∂μ|
      = |∫ Ψ_high, (f₁ Ψ_high - f₂ Ψ_high) ∂μ| := by rw [← integral_sub hf₁_int hf₂_int]
    _ ≤ ∫ Ψ_high, |f₁ Ψ_high - f₂ Ψ_high| ∂μ := abs_integral_le_integral_abs
    _ ≤ ∫ _Ψ_high, (6 * (V.steps x.length : ℝ) * Δ) ∂μ :=
        integral_mono_ae (hf₁_int.sub hf₂_int).abs (integrable_const _) hpt
    _ = 6 * (V.steps x.length : ℝ) * Δ := by simp [μ]

private theorem approxState_sub_le_of_good_counts (V : QPTAlgorithm) (Ψ : StateSpace)
    (x bs : List Bool) (hΨ : ∀ p : StateIdx, ‖Ψ p‖ = 1)
    {lam : ℕ} (hlam : lam < cutLevel V x.length) (k : Fin lam → Bool)
    (hgood : ∀ (z : Fin lam → Bool) (isImag : Bool),
      let j := tomographyCoordIdx (cutLevel V x.length) lam k z isImag
      let R := tomoReps V x.length
      let p := (1 + if isImag then ((Ψ ⟨lam, k⟩).ofLp z).im else ((Ψ ⟨lam, k⟩).ofLp z).re) / 2
      let ε := 1 / (1000 * ((V.steps x.length + 1 : ℕ) : ℝ) * (cutDim V x.length : ℝ))
      (R : ℝ) * (p - ε) < (((bs.drop (j * R)).take R).count true : ℝ) ∧
        (((bs.drop (j * R)).take R).count true : ℝ) < (R : ℝ) * (p + ε)) :
    ‖approxState (cutLevel V x.length) (tomoReps V x.length) (tomoCounts V x bs) lam k -
        Ψ ⟨lam, k⟩‖ ≤
      6 / (1000 * ((V.steps x.length + 1 : ℕ) : ℝ)) := by
  set n := x.length
  set M := cutLevel V n
  set D := cutDim V n
  set R := tomoReps V n
  set T := V.steps n
  set ε : ℝ := 1 / (1000 * ((T + 1 : ℕ) : ℝ) * (D : ℝ))
  have hDpos : (0 : ℝ) < (D : ℝ) := by exact_mod_cast cutDim_pos V n
  have hDge1 : (1 : ℝ) ≤ (D : ℝ) := by
    have := cutDim_pos V n
    exact_mod_cast this
  have hRpos : (0 : ℝ) < (R : ℝ) := by exact_mod_cast tomoReps_pos V n
  have hTpos : (0 : ℝ) < ((T + 1 : ℕ) : ℝ) := by positivity
  have hεpos : 0 < ε := by positivity
  have hgetD : ∀ (z : Fin lam → Bool) (isImag : Bool),
      (tomoCounts V x bs).getD (tomographyCoordIdx M lam k z isImag) 0 =
        ((bs.drop (tomographyCoordIdx M lam k z isImag * R)).take R).count true := by
    intro z isImag
    have hlt : tomographyCoordIdx M lam k z isImag < (tomoCounts V x bs).length := by
      simpa [tomoCounts, tomoCoords, M, n] using tomographyCoordIdx_lt hlam k z isImag
    rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hlt]
    simp [tomoCounts, R, n]
  have hcoord_sq : ∀ z : Fin lam → Bool,
      ‖(approxRawState M R (tomoCounts V x bs) lam k).ofLp z - (Ψ ⟨lam, k⟩).ofLp z‖ ^ 2 ≤
        8 * ε ^ 2 := fun z => by
    have hre := hgood z false
    have him := hgood z true
    dsimp only at hre him
    simp only [Bool.false_eq_true, ↓reduceIte] at hre
    simp only [↓reduceIte] at him
    rw [approxRawState_ofLp, hgetD z false, hgetD z true]
    set cRe : ℝ := (((bs.drop (tomographyCoordIdx M lam k z false * R)).take R).count true : ℝ)
    set cIm : ℝ := (((bs.drop (tomographyCoordIdx M lam k z true * R)).take R).count true : ℝ)
    set a : ℝ := ((Ψ ⟨lam, k⟩).ofLp z).re
    set b : ℝ := ((Ψ ⟨lam, k⟩).ofLp z).im
    have ha_diff : |(2 * cRe - (R : ℝ)) / (R : ℝ) - a| ≤ 2 * ε := by
      have h1 : (2 * cRe - (R : ℝ)) / (R : ℝ) - a =
          (2 * cRe - (R : ℝ) * (1 + a)) / (R : ℝ) := by field_simp [hRpos.ne']; ring
      rw [h1, abs_div, abs_of_pos hRpos, div_le_iff₀ hRpos, abs_le]
      constructor <;> linarith [hre.1, hre.2]
    have hb_diff : |(2 * cIm - (R : ℝ)) / (R : ℝ) - b| ≤ 2 * ε := by
      have h1 : (2 * cIm - (R : ℝ)) / (R : ℝ) - b =
          (2 * cIm - (R : ℝ) * (1 + b)) / (R : ℝ) := by field_simp [hRpos.ne']; ring
      rw [h1, abs_div, abs_of_pos hRpos, div_le_iff₀ hRpos, abs_le]
      constructor <;> linarith [him.1, him.2]
    rw [Complex.sq_norm, Complex.normSq_apply]
    simp only [Complex.sub_re, Complex.add_re, Complex.ofReal_re, Complex.mul_re,
      Complex.I_re, mul_zero, Complex.ofReal_im, Complex.I_im, mul_one, sub_self, add_zero,
      Complex.sub_im, Complex.add_im, Complex.mul_im, zero_add]
    have hsq1 : ((2 * cRe - (R : ℝ)) / (R : ℝ) - a) ^ 2 ≤ (2 * ε) ^ 2 := by
      rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) ha_diff 2
    have hsq2 : ((2 * cIm - (R : ℝ)) / (R : ℝ) - b) ^ 2 ≤ (2 * ε) ^ 2 := by
      rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) hb_diff 2
    nlinarith
  have hraw_le : ‖approxRawState M R (tomoCounts V x bs) lam k - Ψ ⟨lam, k⟩‖ ≤
      3 * (D : ℝ) * ε := by
    have hsq : ‖approxRawState M R (tomoCounts V x bs) lam k - Ψ ⟨lam, k⟩‖ ^ 2 ≤
        (3 * (D : ℝ) * ε) ^ 2 := by
      rw [EuclideanSpace.norm_sq_eq]
      calc ∑ z : Fin lam → Bool,
              ‖(approxRawState M R (tomoCounts V x bs) lam k - Ψ ⟨lam, k⟩).ofLp z‖ ^ 2
          ≤ ∑ _z : Fin lam → Bool, 8 * ε ^ 2 :=
            Finset.sum_le_sum fun z _ => by
              simpa [WithLp.ofLp_sub, Pi.sub_apply] using hcoord_sq z
        _ = (2 ^ lam : ℝ) * (8 * ε ^ 2) := by
            rw [Finset.sum_const, Finset.card_univ, Fintype.card_fun, Fintype.card_bool,
              Fintype.card_fin, nsmul_eq_mul]
            push_cast
            rfl
        _ ≤ (D : ℝ) * (8 * ε ^ 2) := by
            have hle : (2 ^ lam : ℝ) ≤ (D : ℝ) := by
              exact_mod_cast Nat.pow_le_pow_right (by norm_num) hlam.le
            exact mul_le_mul_of_nonneg_right hle (by positivity)
        _ ≤ (3 * (D : ℝ) * ε) ^ 2 := by nlinarith [sq_nonneg ε]
    nlinarith [norm_nonneg (approxRawState M R (tomoCounts V x bs) lam k - Ψ ⟨lam, k⟩),
      show 0 ≤ 3 * (D : ℝ) * ε by positivity]
  have h3De_eq : 3 * (D : ℝ) * ε = 3 / (1000 * ((T + 1 : ℕ) : ℝ)) := by
    dsimp only [ε]
    field_simp [hDpos.ne', hTpos.ne']
  have hlt1 : ‖approxRawState M R (tomoCounts V x bs) lam k - Ψ ⟨lam, k⟩‖ < 1 := by
    have hT1 : (1 : ℝ) ≤ ((T + 1 : ℕ) : ℝ) := by exact_mod_cast Nat.succ_pos T
    have hbd : 3 / (1000 * ((T + 1 : ℕ) : ℝ)) < 1 := by
      rw [div_lt_one (by positivity)]
      linarith
    linarith
  rw [approxState_eq]
  have hnorm : ‖normalizeQubits lam (approxRawState M R (tomoCounts V x bs) lam k) -
      Ψ ⟨lam, k⟩‖ ≤ 2 * ‖approxRawState M R (tomoCounts V x bs) lam k - Ψ ⟨lam, k⟩‖ :=
    norm_normalizeQubits_sub_unit_le (hΨ ⟨lam, k⟩) hlt1
  have h6 : 2 * (3 / (1000 * ((T + 1 : ℕ) : ℝ))) = 6 / (1000 * ((T + 1 : ℕ) : ℝ)) := by ring
  linarith

private theorem pmf_indicator_ne_top {α : Type*} (μ : PMF α) (P : α → Prop) :
    (∑' a, μ a * (@ite ENNReal (P a) (Classical.propDecidable _) 1 0)) ≠ ⊤ :=
  ne_top_of_le_ne_top ENNReal.one_ne_top <| by
    calc _ ≤ ∑' a, μ a * 1 :=
          tsum_le_tsum fun a => mul_le_mul' le_rfl (by by_cases h : P a <;> simp [h])
      _ = 1 := by simp [PMF.tsum_coe]

private theorem pmf_indicator_add_compl {α : Type*} (μ : PMF α) (P : α → Prop) :
    (∑' a, μ a * (@ite ENNReal (P a) (Classical.propDecidable _) 1 0)).toReal +
      (∑' a, μ a * (@ite ENNReal (¬ P a) (Classical.propDecidable _) 1 0)).toReal = 1 := by
  have hsum : (∑' a, μ a * (@ite ENNReal (P a) (Classical.propDecidable _) 1 0)) +
      (∑' a, μ a * (@ite ENNReal (¬ P a) (Classical.propDecidable _) 1 0)) = 1 := by
    rw [← tsum_add]
    have hpt : ∀ a, μ a * (@ite ENNReal (P a) (Classical.propDecidable _) 1 0) +
        μ a * (@ite ENNReal (¬ P a) (Classical.propDecidable _) 1 0) = μ a := fun a => by
      by_cases h : P a <;> simp [h]
    simp_rw [hpt]
    exact PMF.tsum_coe μ
  rw [← ENNReal.toReal_add (pmf_indicator_ne_top μ P) (pmf_indicator_ne_top μ (fun a => ¬ P a)),
    hsum, ENNReal.toReal_one]

private theorem tomo_good_prob_ge (V : QPTAlgorithm) (C : List Bool → Bool) (Ψ : StateSpace)
    (hΨ : ∀ p : StateIdx, ‖Ψ p‖ = 1) (x : List Bool) :
    let O := kretschmerOracle C Ψ
    let R := tomoReps V x.length
    let stepPMF : List Bool → PMF Bool :=
      fun bs => (hadamardTestAlg.classicalOutputPMF O (tomoMkQuery V (x, bs))).map (·.headD false)
    let isGood : List Bool → Prop := fun bs =>
      ∀ (lam : ℕ), lam < cutLevel V x.length → ∀ (k : Fin lam → Bool),
        ‖approxState (cutLevel V x.length) R (tomoCounts V x bs) lam k - Ψ ⟨lam, k⟩‖ ≤
          6 / (1000 * ((V.steps x.length + 1 : ℕ) : ℝ))
    (2 / 3 : ℝ) ≤
      (∑' bs, iteratedBitPMF stepPMF (tomoTotal V x.length) bs *
        (@ite ENNReal (isGood bs) (Classical.propDecidable _) 1 0)).toReal := by
  intro O R stepPMF isGood
  set n := x.length
  set K := tomoCoords V n
  set M := cutLevel V n
  set D := cutDim V n
  set T := V.steps n
  set ε : ℝ := 1 / (1000 * ((T + 1 : ℕ) : ℝ) * (D : ℝ))
  have hRpos : 0 < R := tomoReps_pos V n
  have hDpos : (0 : ℝ) < (D : ℝ) := by exact_mod_cast cutDim_pos V n
  have hTpos : (0 : ℝ) < ((T + 1 : ℕ) : ℝ) := by positivity
  have hεnn : 0 ≤ ε := by positivity
  let step₀ : ℕ → PMF Bool := fun t =>
    (hadamardTestAlg.classicalOutputPMF O (tomoMkQuery V (x, List.replicate t false))).map
      (·.headD false)
  have hstep_eq : stepPMF = fun bs => step₀ bs.length := by
    funext bs
    dsimp only [stepPMF, step₀]
    have hq : tomoMkQuery V (x, bs) = tomoMkQuery V (x, List.replicate bs.length false) := by
      unfold tomoMkQuery
      simp only [List.length_replicate]
    rw [hq]
  let p : Fin K → ℝ := fun j => (step₀ (j.val * R) true).toReal
  have hp_const : ∀ (j : Fin K) (r : ℕ), r < R → (step₀ (j.val * R + r) true).toReal = p j := by
    intro j r hr
    dsimp only [p, step₀]
    have hq : tomoMkQuery V (x, List.replicate (j.val * R + r) false) =
        tomoMkQuery V (x, List.replicate (j.val * R) false) := by
      unfold tomoMkQuery
      simp only [List.length_replicate]
      have hdiv1 : (j.val * R + r) / R = j.val := by
        rw [Nat.add_comm (j.val * R) r, Nat.add_mul_div_right r j.val hRpos,
          Nat.div_eq_of_lt hr, Nat.zero_add]
      have hdiv2 : (j.val * R) / R = j.val := Nat.mul_div_cancel j.val hRpos
      rw [hdiv1, hdiv2]
    rw [hq]
  have hp_had : ∀ {lam : ℕ} (hlam : lam < M) (k z : Fin lam → Bool) (isImag : Bool),
      p ⟨tomographyCoordIdx M lam k z isImag, tomographyCoordIdx_lt hlam k z isImag⟩ =
        (1 + if isImag then ((Ψ ⟨lam, k⟩).ofLp z).im else ((Ψ ⟨lam, k⟩).ofLp z).re) / 2 := by
    intro lam hlam k z isImag
    dsimp only [p, step₀]
    have hq := tomoMkQuery_eq_of_coordIdx V x
      (List.replicate (tomographyCoordIdx M lam k z isImag * R) false)
      hlam k z isImag hRpos (by simp [M, R, n])
    rw [hq, QPTAlgorithm.classicalOutputPMF_eq,
      ← hadamardTestAlg.acceptProb_eq_outputPMF_headD O _ (ket fun _ => false) (norm_ket _),
      ← QPTAlgorithm.classicalAcceptProb_eq]
    exact classicalAcceptProb_hadamardTestAlg C Ψ k z isImag (hΨ ⟨lam, k⟩)
  let badPred : List Bool → Prop := fun bs =>
    ∃ j : Fin K,
      (R : ℝ) * (p j + ε) ≤ (((bs.drop (j.val * R)).take R).count true : ℝ) ∨
        (((bs.drop (j.val * R)).take R).count true : ℝ) ≤ (R : ℝ) * (p j - ε)
  have hbad_le : (∑' bs, iteratedBitPMF stepPMF (K * R) bs *
        (@ite ENNReal (badPred bs) (Classical.propDecidable _) 1 0)).toReal ≤ 1 / 3 := by
    rw [hstep_eq]
    have hhoeff := iteratedBitPMF_nonadaptive_block_bound step₀ K R p hp_const hεnn
    have hRe2 : (R : ℝ) * ε ^ 2 = ((K + 4 : ℕ) : ℝ) := by
      have hR_def : (R : ℝ) = ((K + 4 : ℕ) : ℝ) * (1000 * ((T + 1 : ℕ) : ℝ) * (D : ℝ)) ^ 2 := by
        dsimp only [R, tomoReps, K, T, D]
        push_cast
        ring
      rw [hR_def]
      dsimp only [ε]
      have hden : 1000 * ((T + 1 : ℕ) : ℝ) * (D : ℝ) ≠ 0 := by positivity
      field_simp [hden]
    have hexp_le : 2 * (K : ℝ) * Real.exp (-2 * (R : ℝ) * ε ^ 2) ≤ 1 / 3 := by
      have hrew : -2 * (R : ℝ) * ε ^ 2 = -(2 * (K : ℝ) + 8) := by
        have : (R : ℝ) * ε ^ 2 = (K : ℝ) + 4 := by simpa using hRe2
        linarith
      rw [hrew, Real.exp_neg]
      have hpos : 0 < Real.exp (2 * (K : ℝ) + 8) := Real.exp_pos _
      rw [← div_eq_mul_inv, div_le_iff₀ hpos]
      have h1 : 2 * (K : ℝ) ≤ Real.exp (2 * (K : ℝ)) := by
        linarith [Real.add_one_le_exp (2 * (K : ℝ))]
      have h2 : (9 : ℝ) ≤ Real.exp 8 := by linarith [Real.add_one_le_exp (8 : ℝ)]
      have h3 : Real.exp (2 * (K : ℝ) + 8) = Real.exp (2 * (K : ℝ)) * Real.exp 8 :=
        Real.exp_add _ _
      have hKnn : (0 : ℝ) ≤ (K : ℝ) := Nat.cast_nonneg K
      nlinarith
    have hcongr : (∑' bs, iteratedBitPMF (fun l => step₀ l.length) (K * R) bs *
          (@ite ENNReal (badPred bs) (Classical.propDecidable _) 1 0)) =
        ∑' bs, iteratedBitPMF (fun l => step₀ l.length) (K * R) bs *
          (if badPred bs then 1 else 0) := by
      refine tsum_congr fun bs => ?_
      by_cases h : badPred bs <;> simp [h]
    rw [hcongr]
    exact hhoeff.trans hexp_le
  have hnot_bad_imp : ∀ bs : List Bool, ¬ badPred bs → isGood bs := by
    intro bs hnb lam hlam k
    refine approxState_sub_le_of_good_counts V Ψ x bs hΨ hlam k fun z isImag => ?_
    set j : Fin K := ⟨tomographyCoordIdx M lam k z isImag, tomographyCoordIdx_lt hlam k z isImag⟩
    have hj : ¬ ((R : ℝ) * (p j + ε) ≤ (((bs.drop (j.val * R)).take R).count true : ℝ) ∨
        (((bs.drop (j.val * R)).take R).count true : ℝ) ≤ (R : ℝ) * (p j - ε)) :=
      fun h => hnb ⟨j, h⟩
    rw [not_or, not_le, not_le] at hj
    have hpj := hp_had hlam k z isImag
    exact ⟨by dsimp only [j] at hj; rw [← hpj]; exact hj.2,
      by dsimp only [j] at hj; rw [← hpj]; exact hj.1⟩
  let μ := iteratedBitPMF stepPMF (K * R)
  have hreal_sum := pmf_indicator_add_compl μ badPred
  have hmono :
      (∑' bs, μ bs * (@ite ENNReal (¬ badPred bs) (Classical.propDecidable _) 1 0)).toReal ≤
        (∑' bs, μ bs * (@ite ENNReal (isGood bs) (Classical.propDecidable _) 1 0)).toReal := by
    refine ENNReal.toReal_mono (pmf_indicator_ne_top μ isGood) (tsum_le_tsum fun bs => ?_)
    by_cases h : badPred bs
    · simp [h]
    · simp [h, hnot_bad_imp bs h]
  have htot : tomoTotal V x.length = K * R := rfl
  rw [htot]
  linarith

/-! ### High-level Haar concentration and Borel–Cantelli almost-sure convergence -/

private theorem highIdx_norm_tail_le {M W : ℕ} (hD : 1024 < 2 ^ M) :
    (∑ p : highIdxFinset M W, Real.exp (-(2 ^ p.1.1 : ℝ) / 8)) ≤
      2 * Real.exp (-(2 ^ M : ℝ) / 16) := by
  set D : ℕ := 2 ^ M
  have hsub : highIdxFinset M W ⊆
      (Finset.Ico M (W + 1)).sigma fun m => (Finset.univ : Finset (Fin m → Bool)) := by
    intro p hp
    rw [mem_highIdxFinset] at hp
    simp only [Finset.mem_sigma, Finset.mem_Ico, Finset.mem_univ, and_true]
    exact ⟨hp.1, by omega⟩
  have h1 : (∑ p : highIdxFinset M W, Real.exp (-(2 ^ p.1.1 : ℝ) / 8)) ≤
      ∑ m ∈ Finset.Ico M (W + 1), (2 ^ m : ℝ) * Real.exp (-(2 ^ m : ℝ) / 8) := by
    calc (∑ p : highIdxFinset M W, Real.exp (-(2 ^ p.1.1 : ℝ) / 8))
        = ∑ p ∈ highIdxFinset M W, Real.exp (-(2 ^ p.1 : ℝ) / 8) :=
          Finset.sum_attach (highIdxFinset M W) (fun p => Real.exp (-(2 ^ p.1 : ℝ) / 8))
      _ ≤ ∑ p ∈ (Finset.Ico M (W + 1)).sigma fun m => (Finset.univ : Finset (Fin m → Bool)),
            Real.exp (-(2 ^ p.1 : ℝ) / 8) :=
          Finset.sum_le_sum_of_subset_of_nonneg hsub fun _ _ _ => (Real.exp_pos _).le
      _ = ∑ m ∈ Finset.Ico M (W + 1),
            ∑ _k : Fin m → Bool, Real.exp (-(2 ^ m : ℝ) / 8) := Finset.sum_sigma _ _ _
      _ = ∑ m ∈ Finset.Ico M (W + 1), (2 ^ m : ℝ) * Real.exp (-(2 ^ m : ℝ) / 8) := by
          refine Finset.sum_congr rfl fun m _ => ?_
          rw [Finset.sum_const, Finset.card_univ, Fintype.card_fun, Fintype.card_bool,
            Fintype.card_fin, nsmul_eq_mul]
          push_cast
          rfl
  have hterm : ∀ m, M ≤ m →
      (2 ^ m : ℝ) * Real.exp (-(2 ^ m : ℝ) / 8) ≤ Real.exp (-(2 ^ m : ℝ) / 16) := fun m hm => by
    set x : ℝ := (2 ^ m : ℝ)
    have hx : (1024 : ℝ) ≤ x := by
      have hle : D ≤ 2 ^ m := Nat.pow_le_pow_right (by norm_num) hm
      have h1024 : 1024 ≤ 2 ^ m := by omega
      change (1024 : ℝ) ≤ (2 ^ m : ℝ)
      exact_mod_cast h1024
    have hexp_ge : x ≤ Real.exp (x / 16) := by
      have hsq := pow_le_pow_left₀ (by linarith : (0 : ℝ) ≤ x / 32 + 1)
        (Real.add_one_le_exp (x / 32)) 2
      have h2 : (Real.exp (x / 32)) ^ 2 = Real.exp (x / 16) := by
        rw [← Real.exp_nat_mul]; congr 1; ring
      rw [h2] at hsq
      nlinarith
    have hsplit : Real.exp (-x / 8) = Real.exp (-x / 16) * Real.exp (-x / 16) := by
      rw [← Real.exp_add]; congr 1; ring
    rw [hsplit, show -x / 16 = -(x / 16) by ring, Real.exp_neg, ← mul_assoc]
    have hpos : 0 < Real.exp (x / 16) := Real.exp_pos _
    have hmul : x * (Real.exp (x / 16))⁻¹ ≤ 1 := by
      rw [← div_eq_mul_inv, div_le_one hpos]; exact hexp_ge
    nlinarith [inv_pos.mpr hpos]
  have hshift : ∀ j : ℕ, D + 16 * j ≤ 2 ^ (M + j) := fun j => by
    induction j with
    | zero => simp [D]
    | succ j ih =>
      rw [← Nat.add_assoc, pow_succ]
      omega
  have h2 : (∑ m ∈ Finset.Ico M (W + 1), (2 ^ m : ℝ) * Real.exp (-(2 ^ m : ℝ) / 8)) ≤
      ∑ m ∈ Finset.Ico M (W + 1), Real.exp (-(2 ^ m : ℝ) / 16) :=
    Finset.sum_le_sum fun m hm => hterm m (Finset.mem_Ico.mp hm).1
  have h3 : (∑ m ∈ Finset.Ico M (W + 1), Real.exp (-(2 ^ m : ℝ) / 16)) ≤
      2 * Real.exp (-(D : ℝ) / 16) := by
    by_cases hMW : M ≤ W + 1
    · set N := W + 1 - M
      have hIco : Finset.Ico M (W + 1) = (Finset.range N).map (addLeftEmbedding M) := by
        ext m
        simp only [Finset.mem_Ico, Finset.mem_map, Finset.mem_range, addLeftEmbedding_apply]
        constructor
        · intro ⟨h1, h2⟩; exact ⟨m - M, by omega, by omega⟩
        · rintro ⟨j, hj, rfl⟩; omega
      rw [hIco, Finset.sum_map]
      have hterm_j : ∀ j : ℕ, Real.exp (-(2 ^ (M + j) : ℝ) / 16) ≤
          Real.exp (-(D : ℝ) / 16) * (1 / 2 : ℝ) ^ j := fun j => by
        have hle : (D : ℝ) + 16 * (j : ℝ) ≤ (2 ^ (M + j) : ℝ) := by
          exact_mod_cast hshift j
        have hexp1 : Real.exp (-(2 ^ (M + j) : ℝ) / 16) ≤
            Real.exp (-(D : ℝ) / 16 - (j : ℝ)) :=
          Real.exp_le_exp.mpr (by linarith)
        have hhalf : Real.exp (-1 : ℝ) ≤ 1 / 2 := by
          rw [Real.exp_neg, one_div]
          exact inv_anti₀ (by norm_num) (by linarith [Real.add_one_le_exp (1 : ℝ)])
        have hpow : Real.exp (-(j : ℝ)) ≤ (1 / 2 : ℝ) ^ j := by
          have : -(j : ℝ) = (j : ℕ) * (-1 : ℝ) := by ring
          rw [this, Real.exp_nat_mul]
          exact pow_le_pow_left₀ (Real.exp_pos _).le hhalf j
        calc Real.exp (-(2 ^ (M + j) : ℝ) / 16)
            ≤ Real.exp (-(D : ℝ) / 16 - (j : ℝ)) := hexp1
          _ = Real.exp (-(D : ℝ) / 16) * Real.exp (-(j : ℝ)) := by
              rw [sub_eq_add_neg, Real.exp_add]
          _ ≤ Real.exp (-(D : ℝ) / 16) * (1 / 2 : ℝ) ^ j :=
              mul_le_mul_of_nonneg_left hpow (Real.exp_pos _).le
      have hgeom : ∑ j ∈ Finset.range N, (1 / 2 : ℝ) ^ j ≤ 2 := by
        rw [geom_sum_eq (by norm_num : (1 / 2 : ℝ) ≠ 1)]
        have hnn : (0 : ℝ) ≤ (1 / 2 : ℝ) ^ N := by positivity
        have heq : ((1 / 2 : ℝ) ^ N - 1) / (1 / 2 - 1) = 2 - 2 * (1 / 2 : ℝ) ^ N := by ring
        linarith
      calc ∑ j ∈ Finset.range N, Real.exp (-(2 ^ (M + j) : ℝ) / 16)
          ≤ ∑ j ∈ Finset.range N, Real.exp (-(D : ℝ) / 16) * (1 / 2 : ℝ) ^ j :=
            Finset.sum_le_sum fun j _ => hterm_j j
        _ = Real.exp (-(D : ℝ) / 16) * ∑ j ∈ Finset.range N, (1 / 2 : ℝ) ^ j := by
            rw [← Finset.mul_sum]
        _ ≤ Real.exp (-(D : ℝ) / 16) * 2 :=
            mul_le_mul_of_nonneg_left hgeom (Real.exp_pos _).le
        _ = 2 * Real.exp (-(D : ℝ) / 16) := mul_comm _ _
    · have hempty : Finset.Ico M (W + 1) = ∅ := Finset.Ico_eq_empty (by omega)
      rw [hempty, Finset.sum_empty]
      positivity
  have hDcast : (D : ℝ) = (2 ^ M : ℝ) := by simp [D]
  rw [← hDcast]
  exact h1.trans (h2.trans h3)

private theorem kretschmer_high_tail_prob_le (C : List Bool → Bool) (V : QPTAlgorithm)
    (x : List Bool) :
    kretschmerMeasure {Ψ : StateSpace |
        (1 / 12 : ℝ) ≤
          |maxAcceptProb V (kretschmerOracle C Ψ) x -
            tailAvgMaxAccept C V x (cutLevel V x.length) Ψ|} ≤
      ENNReal.ofReal (4 * Real.exp (-2 * ((x.length + 1 : ℕ) : ℝ))) := by
  set n := x.length
  set M := cutLevel V n
  set D := cutDim V n
  set W := V.width n
  set T := V.steps n
  have hD1024 : 1024 < D := lt_of_le_of_lt (cutTarget_ge_1024 V n) (cutDim_gt_target V n)
  have hDmain : 20000000 * (T + 1) ^ 2 * (n + 1) ≤ D :=
    (cutTarget_ge_main V n).trans (cutDim_gt_target V n).le
  have hDpos : 1 ≤ D := by omega
  let A := activeIdxFinset W
  let pHi : A → Prop := fun q => M ≤ q.1.1
  let eHi : {q : A // pHi q} ≃ highIdxFinset M W :=
    { toFun := fun q => ⟨q.1.1, mem_highIdxFinset.mpr ⟨q.2, mem_activeIdxFinset.mp q.1.2⟩⟩
      invFun := fun q => ⟨⟨q.1, mem_activeIdxFinset.mpr (mem_highIdxFinset.mp q.2).2⟩,
        (mem_highIdxFinset.mp q.2).1⟩
      left_inv := fun ⟨⟨_, _⟩, _⟩ => rfl
      right_inv := fun ⟨_, _⟩ => rfl }
  let rebuild :
      ((q : {q : A // pHi q}) → Qubits q.1.1.1) × ((q : {q : A // ¬ pHi q}) → Qubits q.1.1.1) →
      StateSpace := fun pr p =>
    if hA : p ∈ A then
      if hM : M ≤ p.1 then pr.1 ⟨⟨p, hA⟩, hM⟩ else pr.2 ⟨⟨p, hA⟩, hM⟩
    else zeroKet p.1
  have hrebuild_meas : Measurable rebuild := by
    refine measurable_pi_iff.mpr fun p => ?_
    unfold rebuild
    by_cases hA : p ∈ A
    · by_cases hM : M ≤ p.1
      · simp only [hA, hM, ↓reduceDIte]
        exact (measurable_pi_apply _).comp measurable_fst
      · simp only [hA, hM, ↓reduceDIte]
        exact (measurable_pi_apply _).comp measurable_snd
    · simp only [hA, ↓reduceDIte]
      exact measurable_const
  let μA : Measure ((q : A) → Qubits q.1.1) :=
    Measure.pi fun q : A => haarStateMeasure q.1.1
  let μHiSub : Measure ((q : {q : A // pHi q}) → Qubits q.1.1.1) :=
    Measure.pi fun q : {q : A // pHi q} => haarStateMeasure q.1.1.1
  let μLoSub : Measure ((q : {q : A // ¬ pHi q}) → Qubits q.1.1.1) :=
    Measure.pi fun q : {q : A // ¬ pHi q} => haarStateMeasure q.1.1.1
  let μHi : Measure ((q : highIdxFinset M W) → Qubits q.1.1) :=
    Measure.pi fun q : highIdxFinset M W => haarStateMeasure q.1.1
  have hmp_res : MeasurePreserving A.restrict kretschmerMeasure μA :=
    ⟨Finset.measurable_restrict A, by
      rw [kretschmerMeasure_eq]
      exact Measure.infinitePi_map_restrict
        (μ := fun q : StateIdx => haarStateMeasure q.1) (I := A)⟩
  have hmp_split : MeasurePreserving
      (MeasurableEquiv.piEquivPiSubtypeProd (fun q : A => Qubits q.1.1) pHi)
      μA (μHiSub.prod μLoSub) :=
    MeasureTheory.measurePreserving_piEquivPiSubtypeProd
      (fun q : A => haarStateMeasure q.1.1) pHi
  let toPair : StateSpace →
      ((q : {q : A // pHi q}) → Qubits q.1.1.1) × ((q : {q : A // ¬ pHi q}) → Qubits q.1.1.1) :=
    (MeasurableEquiv.piEquivPiSubtypeProd (fun q : A => Qubits q.1.1) pHi) ∘ A.restrict
  have hmp_pair : MeasurePreserving toPair kretschmerMeasure (μHiSub.prod μLoSub) :=
    hmp_split.comp hmp_res
  let diffFn : StateSpace → ℝ := fun Ψ =>
    |maxAcceptProb V (kretschmerOracle C Ψ) x - tailAvgMaxAccept C V x M Ψ|
  have hdiff_congr : ∀ Ψ : StateSpace, diffFn Ψ = diffFn (rebuild (toPair Ψ)) := fun Ψ => by
    have hact : ∀ p ∈ activeIdxFinset W, Ψ p = rebuild (toPair Ψ) p := fun p hp => by
      dsimp only [rebuild, toPair, Function.comp_apply]
      have hpA : p ∈ A := hp
      by_cases hM : M ≤ p.1
      · simp only [dite_eq_left hpA, dite_eq_left hM]; rfl
      · simp only [dite_eq_left hpA, dite_eq_right hM]; rfl
    have hmax_eq : maxAcceptProb V (kretschmerOracle C Ψ) x =
        maxAcceptProb V (kretschmerOracle C (rebuild (toPair Ψ))) x :=
      maxAcceptProb_congr_oracle V x fun k hk => kretschmerOracle_congr_state C hk hact
    have htail_eq : tailAvgMaxAccept C V x M Ψ = tailAvgMaxAccept C V x M (rebuild (toPair Ψ)) := by
      rw [tailAvgMaxAccept_eq, tailAvgMaxAccept_eq]
      refine integral_congr_ae (Filter.Eventually.of_forall fun Ψ_high => ?_)
      refine maxAcceptProb_congr_oracle V x fun k hk => kretschmerOracle_congr_state C hk ?_
      intro p hp
      rw [mergeStateSpace_apply, mergeStateSpace_apply]
      by_cases hlt : p.1 < M
      · simp only [hlt, ↓reduceIte]; exact hact p hp
      · simp only [hlt, ↓reduceIte]
    simp only [diffFn, hmax_eq, htail_eq]
  have htail_meas : Measurable (fun Ψ : StateSpace => tailAvgMaxAccept C V x M Ψ) := by
    let g : StateSpace → ((p : highIdxFinset M W) → Qubits p.1.1) → ℝ := fun Ψ Ψ_high =>
      maxAcceptProb V (kretschmerOracle C (mergeStateSpace M W Ψ Ψ_high)) x
    have hprod_meas : Measurable (Function.uncurry g) := by
      refine (measurable_maxAcceptProb_kretschmerOracle V C x).comp ?_
      refine measurable_pi_iff.mpr fun p => ?_
      simp_rw [mergeStateSpace_apply]
      by_cases h1 : p.1 < M
      · simp only [h1, ↓reduceIte]
        exact (measurable_pi_apply p).comp measurable_fst
      · by_cases h2 : p ∈ highIdxFinset M W
        · simp only [h1, ↓reduceIte, h2, ↓reduceDIte]
          exact (measurable_pi_apply (⟨p, h2⟩ : highIdxFinset M W)).comp measurable_snd
        · simp only [h1, ↓reduceIte, h2, ↓reduceDIte]
          exact measurable_const
    have hfun : (fun Ψ : StateSpace => tailAvgMaxAccept C V x M Ψ) =
        fun Ψ => ∫ Ψ_high, g Ψ Ψ_high ∂μHi :=
      funext fun Ψ => tailAvgMaxAccept_eq C V x M Ψ
    rw [hfun]
    exact hprod_meas.stronglyMeasurable.integral_prod_right.measurable
  have hdiff_meas : Measurable diffFn :=
    continuous_abs.measurable.comp
      ((measurable_maxAcceptProb_kretschmerOracle V C x).sub htail_meas)
  let S : Set (((q : {q : A // pHi q}) → Qubits q.1.1.1) ×
      ((q : {q : A // ¬ pHi q}) → Qubits q.1.1.1)) :=
    {pr | (1 / 12 : ℝ) ≤ diffFn (rebuild pr)}
  have hS_meas : MeasurableSet S :=
    measurableSet_le measurable_const (hdiff_meas.comp hrebuild_meas)
  have hpre_eq : {Ψ : StateSpace | (1 / 12 : ℝ) ≤ diffFn Ψ} = toPair ⁻¹' S := by
    ext Ψ
    simp only [Set.mem_ofPred_eq, Set.mem_preimage, S]
    rw [hdiff_congr Ψ]
  rw [show {Ψ : StateSpace | (1 / 12 : ℝ) ≤
        |maxAcceptProb V (kretschmerOracle C Ψ) x - tailAvgMaxAccept C V x M Ψ|} =
      toPair ⁻¹' S from hpre_eq,
    ← Measure.map_apply hmp_pair.measurable hS_meas, hmp_pair.map_eq,
    Measure.prod_apply_symm hS_meas]
  have hlo_unit : ∀ᵐ Ψ_lo ∂μLoSub, ∀ q : {q : A // ¬ pHi q}, ‖Ψ_lo q‖ = 1 := by
    rw [ae_all_iff]
    intro q
    exact (MeasureTheory.measurePreserving_eval
      (fun r : {q : A // ¬ pHi q} => haarStateMeasure r.1.1.1) q).quasiMeasurePreserving.ae
      (ae_norm_eq_one_haarStateMeasure q.1.1.1)
  have hslice_le : ∀ᵐ Ψ_lo ∂μLoSub,
      μHiSub {Ψ_hi | (Ψ_hi, Ψ_lo) ∈ S} ≤
        ENNReal.ofReal (4 * Real.exp (-2 * ((n + 1 : ℕ) : ℝ))) := by
    filter_upwards [hlo_unit] with Ψ_lo hlo
    let Φ_lo : StateSpace := fun p =>
      if hA : p ∈ A then
        if hM : M ≤ p.1 then zeroKet p.1 else Ψ_lo ⟨⟨p, hA⟩, hM⟩
      else zeroKet p.1
    let F : ((q : highIdxFinset M W) → Qubits q.1.1) → ℝ := fun Ψ_hi =>
      maxAcceptProb V (kretschmerOracle C (mergeStateSpace M W Φ_lo Ψ_hi)) x
    have hF_meas : Measurable F :=
      (measurable_maxAcceptProb_kretschmerOracle V C x).comp (measurable_mergeStateSpace M W Φ_lo)
    have hF_bd : ∀ Ψ_hi, (∀ q, ‖Ψ_hi q‖ = 1) → |F Ψ_hi| ≤ 1 := fun Ψ_hi _ => by
      rw [abs_of_nonneg (maxAcceptProb_nonneg _ _ _)]
      exact maxAcceptProb_le_one _ _ _
    have hF_lip : ∀ Ψ₁ Ψ₂, (∀ q, ‖Ψ₁ q‖ = 1) → (∀ q, ‖Ψ₂ q‖ = 1) →
        |F Ψ₁ - F Ψ₂| ≤ (6 * (T : ℝ) + 1) * prodSphereDist Ψ₁ Ψ₂ := fun Ψ₁ Ψ₂ h1 h2 => by
      have hdist_le := abs_maxAcceptProb_sub_le V
        (kretschmerOracle C (mergeStateSpace M W Φ_lo Ψ₁))
        (kretschmerOracle C (mergeStateSpace M W Φ_lo Ψ₂)) x fun ψ hψ =>
        abs_acceptProb_kretschmerOracle_sub_le V C x hψ
          (fun p hp => by
            rw [mergeStateSpace_apply]
            by_cases hlt : p.1 < M
            · have hpA : p ∈ A := hp
              have hnotM : ¬ M ≤ p.1 := by omega
              simp only [hlt, ↓reduceIte, Φ_lo, dite_eq_left hpA, dite_eq_right hnotM]
              exact hlo ⟨⟨p, hpA⟩, hnotM⟩
            · have hhi : p ∈ highIdxFinset M W :=
                mem_highIdxFinset.mpr ⟨by omega, mem_activeIdxFinset.mp hp⟩
              simp only [hlt, ↓reduceIte, dite_eq_left hhi]
              exact h1 ⟨p, hhi⟩)
          (fun p hp => by
            rw [mergeStateSpace_apply]
            by_cases hlt : p.1 < M
            · have hpA : p ∈ A := hp
              have hnotM : ¬ M ≤ p.1 := by omega
              simp only [hlt, ↓reduceIte, Φ_lo, dite_eq_left hpA, dite_eq_right hnotM]
              exact hlo ⟨⟨p, hpA⟩, hnotM⟩
            · have hhi : p ∈ highIdxFinset M W :=
                mem_highIdxFinset.mpr ⟨by omega, mem_activeIdxFinset.mp hp⟩
              simp only [hlt, ↓reduceIte, dite_eq_left hhi]
              exact h2 ⟨p, hhi⟩)
          (prodSphereDist_nonneg Ψ₁ Ψ₂)
          (fun p hp => by
            rw [mergeStateSpace_apply, mergeStateSpace_apply]
            by_cases hlt : p.1 < M
            · simp only [hlt, ↓reduceIte, sub_self, norm_zero]
              exact prodSphereDist_nonneg Ψ₁ Ψ₂
            · have hhi : p ∈ highIdxFinset M W :=
                mem_highIdxFinset.mpr ⟨by omega, mem_activeIdxFinset.mp hp⟩
              simp only [hlt, ↓reduceIte, dite_eq_left hhi]
              exact norm_sub_le_prodSphereDist Ψ₁ Ψ₂ ⟨p, hhi⟩)
      nlinarith [prodSphereDist_nonneg Ψ₁ Ψ₂]
    have hDcast : (D : ℝ) = (2 ^ M : ℝ) := by simp [D, cutDim, M]
    have htail_bd : (∑ q : highIdxFinset M W, Real.exp (-(2 ^ q.1.1 : ℝ) / 8)) ≤
        2 * Real.exp (-(D : ℝ) / 16) := by
      rw [hDcast]
      exact highIdx_norm_tail_le (M := M) (W := W) hD1024
    have hD16_ge : (1024 : ℝ) ≤ (D : ℝ) := by exact_mod_cast hD1024.le
    have hexp16_ge : (96 : ℝ) ≤ Real.exp ((D : ℝ) / 16) := by
      have hsq := pow_le_pow_left₀ (by linarith : (0 : ℝ) ≤ (D : ℝ) / 32 + 1)
        (Real.add_one_le_exp ((D : ℝ) / 32)) 2
      have h2 : (Real.exp ((D : ℝ) / 32)) ^ 2 = Real.exp ((D : ℝ) / 16) := by
        rw [← Real.exp_nat_mul]; congr 1; ring
      rw [h2] at hsq
      nlinarith
    have htail_small :
        2 * (1 : ℝ) * (∑ q : highIdxFinset M W, Real.exp (-(2 ^ q.1.1 : ℝ) / 8)) ≤
          (1 / 12 : ℝ) / 2 := by
      have hinv : Real.exp (-(D : ℝ) / 16) ≤ 1 / 96 := by
        rw [show -(D : ℝ) / 16 = -((D : ℝ) / 16) by ring, Real.exp_neg, one_div]
        exact inv_anti₀ (by norm_num) hexp16_ge
      linarith
    have hconc := product_sphere_lipschitz_concentration
      (A := highIdxFinset M W) (dim := fun q => q.1.1) (d_min := D) hDpos
      (fun q => Nat.pow_le_pow_right (by norm_num) (mem_highIdxFinset.mp q.2).1)
      hF_meas (B := 1) (L := 6 * (T : ℝ) + 1) (r := 1 / 12)
      zero_le_one (by positivity) (by norm_num) hF_bd hF_lip htail_small
    have hbound_exp :
        (∑ q : highIdxFinset M W, Real.exp (-(2 ^ q.1.1 : ℝ) / 8)) +
          2 * Real.exp (-(D : ℝ) * (1 / 12 : ℝ) ^ 2 / (128 * (6 * (T : ℝ) + 1) ^ 2)) ≤
        4 * Real.exp (-2 * ((n + 1 : ℕ) : ℝ)) := by
      have hDmainR : 20000000 * ((T : ℝ) + 1) ^ 2 * ((n + 1 : ℕ) : ℝ) ≤ (D : ℝ) := by
        exact_mod_cast hDmain
      have he1 : Real.exp (-(D : ℝ) / 16) ≤ Real.exp (-2 * ((n + 1 : ℕ) : ℝ)) := by
        refine Real.exp_le_exp.mpr ?_
        have hT1 : (1 : ℝ) ≤ ((T : ℝ) + 1) ^ 2 := by nlinarith [Nat.cast_nonneg (α := ℝ) T]
        have hn1 : (0 : ℝ) ≤ ((n + 1 : ℕ) : ℝ) := Nat.cast_nonneg _
        nlinarith
      have he2 : Real.exp (-(D : ℝ) * (1 / 12 : ℝ) ^ 2 / (128 * (6 * (T : ℝ) + 1) ^ 2)) ≤
          Real.exp (-2 * ((n + 1 : ℕ) : ℝ)) := by
        refine Real.exp_le_exp.mpr ?_
        have hden : 0 < 128 * (6 * (T : ℝ) + 1) ^ 2 := by positivity
        rw [div_le_iff₀ hden]
        have hTnn : (0 : ℝ) ≤ (T : ℝ) := Nat.cast_nonneg T
        have h6 : (6 * (T : ℝ) + 1) ^ 2 ≤ 36 * ((T : ℝ) + 1) ^ 2 := by nlinarith
        have hn1 : (0 : ℝ) ≤ ((n + 1 : ℕ) : ℝ) := Nat.cast_nonneg _
        nlinarith
      linarith
    -- Map `μHiSub` onto `μHi` via `eHi`.
    let castHi : ((q : {q : A // pHi q}) → Qubits q.1.1.1) →
        ((q : highIdxFinset M W) → Qubits q.1.1) :=
      fun Ψ_hi q => Ψ_hi (eHi.symm q)
    have hcast_meas : Measurable castHi :=
      measurable_pi_iff.mpr fun q => measurable_pi_apply (eHi.symm q)
    have hmp_cast : MeasurePreserving castHi μHiSub μHi := by
      refine ⟨hcast_meas, ?_⟩
      symm
      refine Measure.pi_eq fun s hs => ?_
      rw [Measure.map_apply hcast_meas (MeasurableSet.univ_pi hs)]
      have hpre : castHi ⁻¹' Set.univ.pi s =
          Set.univ.pi fun q : {q : A // pHi q} => s (eHi q) := by
        ext Ψ_hi
        simp only [Set.mem_preimage, Set.mem_pi, Set.mem_univ, true_implies, castHi]
        constructor
        · intro h q; exact h (eHi q)
        · intro h q; exact h (eHi.symm q)
      rw [hpre, Measure.pi_pi]
      exact Fintype.prod_equiv eHi
        (fun q => haarStateMeasure q.1.1.1 (s (eHi q)))
        (fun q => haarStateMeasure q.1.1 (s q))
        (fun _ => rfl)
    have hpre_slice : {Ψ_hi | (Ψ_hi, Ψ_lo) ∈ S} =
        castHi ⁻¹' {Ψ_hi | (1 / 12 : ℝ) ≤ |F Ψ_hi - ∫ Φ, F Φ ∂μHi|} := by
      ext Ψ_hi
      simp only [Set.mem_ofPred_eq, Set.mem_preimage, S, diffFn, F]
      have h1 : maxAcceptProb V (kretschmerOracle C (rebuild (Ψ_hi, Ψ_lo))) x =
          maxAcceptProb V (kretschmerOracle C (mergeStateSpace M W Φ_lo (castHi Ψ_hi))) x := by
        refine maxAcceptProb_congr_oracle V x fun k hk => kretschmerOracle_congr_state C hk ?_
        intro p hp
        rw [mergeStateSpace_apply]
        have hpA : p ∈ A := hp
        by_cases hlt : p.1 < M
        · have hnot : ¬ M ≤ p.1 := by omega
          simp only [rebuild, Φ_lo, hlt, ↓reduceIte, dite_eq_left hpA, dite_eq_right hnot]
        · have hM : M ≤ p.1 := by omega
          have hhi : p ∈ highIdxFinset M W := mem_highIdxFinset.mpr ⟨hM, mem_activeIdxFinset.mp hp⟩
          simp only [rebuild, castHi, eHi, hlt, ↓reduceIte, dite_eq_left hpA, dite_eq_left hM,
            dite_eq_left hhi]
          rfl
      have h2 : tailAvgMaxAccept C V x M (rebuild (Ψ_hi, Ψ_lo)) = ∫ Φ, F Φ ∂μHi := by
        rw [tailAvgMaxAccept_eq]
        refine integral_congr_ae (Filter.Eventually.of_forall fun Φ => ?_)
        refine maxAcceptProb_congr_oracle V x fun k hk => kretschmerOracle_congr_state C hk ?_
        intro p hp
        rw [mergeStateSpace_apply, mergeStateSpace_apply]
        have hpA : p ∈ A := hp
        by_cases hlt : p.1 < M
        · have hnot : ¬ M ≤ p.1 := by omega
          simp only [rebuild, Φ_lo, hlt, ↓reduceIte, dite_eq_left hpA, dite_eq_right hnot]
        · simp only [hlt, ↓reduceIte]
          rfl
      rw [h1, h2]
    have hevt_meas : MeasurableSet {Ψ_hi | (1 / 12 : ℝ) ≤ |F Ψ_hi - ∫ Φ, F Φ ∂μHi|} :=
      measurableSet_le measurable_const
        (continuous_abs.measurable.comp (hF_meas.sub measurable_const))
    rw [hpre_slice, ← Measure.map_apply hcast_meas hevt_meas, hmp_cast.map_eq]
    have hreal_le : μHi.real {Ψ_hi | (1 / 12 : ℝ) ≤ |F Ψ_hi - ∫ Φ, F Φ ∂μHi|} ≤
        4 * Real.exp (-2 * ((n + 1 : ℕ) : ℝ)) :=
      hconc.trans hbound_exp
    have hne : μHi {Ψ_hi | (1 / 12 : ℝ) ≤ |F Ψ_hi - ∫ Φ, F Φ ∂μHi|} ≠ ⊤ :=
      measure_ne_top _ _
    rw [← ENNReal.ofReal_toReal hne]
    exact ENNReal.ofReal_le_ofReal hreal_le
  calc ∫⁻ Ψ_lo, μHiSub {Ψ_hi | (Ψ_hi, Ψ_lo) ∈ S} ∂μLoSub
      ≤ ∫⁻ _Ψ_lo, ENNReal.ofReal (4 * Real.exp (-2 * ((n + 1 : ℕ) : ℝ))) ∂μLoSub :=
        lintegral_mono_ae hslice_le
    _ = ENNReal.ofReal (4 * Real.exp (-2 * ((n + 1 : ℕ) : ℝ))) := by
        rw [lintegral_const, measure_univ, mul_one]

private theorem ae_eventually_tailAvg_close (C : List Bool → Bool) (V : QPTAlgorithm) :
    ∀ᵐ Ψ ∂kretschmerMeasure, ∃ N₀ : ℕ, ∀ x : List Bool, N₀ ≤ x.length →
      |maxAcceptProb V (kretschmerOracle C Ψ) x -
        tailAvgMaxAccept C V x (cutLevel V x.length) Ψ| < 1 / 12 := by
  let E : ℕ → Set StateSpace := fun n =>
    ⋃ x : Fin n → Bool,
      {Ψ : StateSpace | (1 / 12 : ℝ) ≤
        |maxAcceptProb V (kretschmerOracle C Ψ) (List.ofFn x) -
          tailAvgMaxAccept C V (List.ofFn x) (cutLevel V n) Ψ|}
  have hE_le : ∀ n : ℕ, kretschmerMeasure (E n) ≤ ENNReal.ofReal ((1 / 2 : ℝ) ^ n) := fun n => by
    have hunion : kretschmerMeasure (E n) ≤
        ∑ x : Fin n → Bool,
          kretschmerMeasure
            {Ψ : StateSpace | (1 / 12 : ℝ) ≤
              |maxAcceptProb V (kretschmerOracle C Ψ) (List.ofFn x) -
                tailAvgMaxAccept C V (List.ofFn x) (cutLevel V n) Ψ|} :=
      measure_iUnion_fintype_le kretschmerMeasure _
    have hterm : ∀ x : Fin n → Bool,
        kretschmerMeasure
          {Ψ : StateSpace | (1 / 12 : ℝ) ≤
            |maxAcceptProb V (kretschmerOracle C Ψ) (List.ofFn x) -
              tailAvgMaxAccept C V (List.ofFn x) (cutLevel V n) Ψ|} ≤
        ENNReal.ofReal (4 * Real.exp (-2 * ((n + 1 : ℕ) : ℝ))) := fun x => by
      simpa [List.length_ofFn] using kretschmer_high_tail_prob_le C V (List.ofFn x)
    have hsum_le : (∑ _x : Fin n → Bool,
          ENNReal.ofReal (4 * Real.exp (-2 * ((n + 1 : ℕ) : ℝ)))) ≤
        ENNReal.ofReal ((1 / 2 : ℝ) ^ n) := by
      rw [Finset.sum_const, Finset.card_univ, Fintype.card_fun, Fintype.card_bool,
        Fintype.card_fin, nsmul_eq_mul, ← ENNReal.ofReal_natCast,
        ← ENNReal.ofReal_mul (Nat.cast_nonneg _)]
      refine ENNReal.ofReal_le_ofReal ?_
      rw [Nat.cast_pow, Nat.cast_ofNat]
      have h2exp : (2 : ℝ) ≤ Real.exp 1 := by linarith [Real.add_one_le_exp (1 : ℝ)]
      have hpow : (2 : ℝ) ^ (2 * (n + 1)) ≤ Real.exp (2 * ((n + 1 : ℕ) : ℝ)) := by
        have h1 : (2 : ℝ) ^ (2 * (n + 1)) ≤ (Real.exp 1) ^ (2 * (n + 1)) :=
          pow_le_pow_left₀ (by norm_num) h2exp _
        rw [← Real.exp_nat_mul] at h1
        simpa [Nat.cast_mul] using h1
      have hpos : 0 < Real.exp (2 * ((n + 1 : ℕ) : ℝ)) := Real.exp_pos _
      have hlhs : (2 : ℝ) ^ n * (4 * Real.exp (-2 * ((n + 1 : ℕ) : ℝ))) =
          ((2 : ℝ) ^ n * 4) / Real.exp (2 * ((n + 1 : ℕ) : ℝ)) := by
        rw [show -2 * ((n + 1 : ℕ) : ℝ) = -(2 * ((n + 1 : ℕ) : ℝ)) by ring, Real.exp_neg]
        ring
      rw [hlhs, div_le_iff₀ hpos]
      have hmul : (1 / 2 : ℝ) ^ n * (2 : ℝ) ^ (2 * (n + 1)) = (2 : ℝ) ^ n * 4 := by
        calc (1 / 2 : ℝ) ^ n * (2 : ℝ) ^ (2 * (n + 1))
            = ((1 / 2 : ℝ) * 2) ^ n * ((2 : ℝ) ^ n * 4) := by
              rw [mul_pow, show 2 * (n + 1) = n + (n + 2) by omega, pow_add, pow_add]; ring
          _ = (2 : ℝ) ^ n * 4 := by norm_num
      calc (2 : ℝ) ^ n * 4 = (1 / 2 : ℝ) ^ n * (2 : ℝ) ^ (2 * (n + 1)) := hmul.symm
        _ ≤ (1 / 2 : ℝ) ^ n * Real.exp (2 * ((n + 1 : ℕ) : ℝ)) :=
            mul_le_mul_of_nonneg_left hpow (by positivity)
    exact hunion.trans ((Finset.sum_le_sum fun x _ => hterm x).trans hsum_le)
  have htsum_ne : (∑' n : ℕ, kretschmerMeasure (E n)) ≠ ⊤ := by
    refine ne_top_of_le_ne_top ?_ (tsum_le_tsum hE_le)
    rw [← ENNReal.ofReal_tsum_of_nonneg (fun n => by positivity) summable_geometric_two]
    exact ENNReal.ofReal_ne_top
  filter_upwards [MeasureTheory.ae_eventually_notMem htsum_ne] with Ψ hΨ
  rw [Filter.eventually_atTop] at hΨ
  obtain ⟨N₀, hN₀⟩ := hΨ
  refine ⟨N₀, fun x hx => ?_⟩
  have hnot := hN₀ x.length hx
  simp only [E, Set.mem_iUnion, Set.mem_ofPred_eq, not_exists, not_le] at hnot
  have hfn := hnot (fun i : Fin x.length => x[i.val])
  have hx_eq : List.ofFn (fun i : Fin x.length => x[i.val]) = x := by
    apply List.ext_getElem (by simp)
    intro i hi₁ hi₂
    simp
  rwa [hx_eq] at hfn

/-! ### Main theorem: `PromiseBQP^O = PromiseQMA^O` almost surely -/

/-- Almost surely under `kretschmerMeasure`, the Kretschmer oracle
`O = kretschmerOracle kretschmerClassicalOracle Ψ` collapses `PromiseQMA^O` to `PromiseBQP^O`
uniformly over all input types `α` and encodings `enc`. -/
theorem ae_promiseBQP_eq_promiseQMA_kretschmerOracle :
    ∀ᵐ Ψ ∂kretschmerMeasure, ∀ {α : Type} (enc : α ↪ List Bool),
      PromiseBQPOracle (kretschmerOracle kretschmerClassicalOracle Ψ) enc =
        PromiseQMAOracle (kretschmerOracle kretschmerClassicalOracle Ψ) enc := by
  let C := kretschmerClassicalOracle
  have hall_close : ∀ᵐ Ψ ∂kretschmerMeasure, ∀ V : QPTAlgorithm,
      ∃ N₀ : ℕ, ∀ x : List Bool, N₀ ≤ x.length →
        |maxAcceptProb V (kretschmerOracle C Ψ) x -
          tailAvgMaxAccept C V x (cutLevel V x.length) Ψ| < 1 / 12 := by
    rw [ae_all_iff]
    exact fun V => ae_eventually_tailAvg_close C V
  filter_upwards [ae_norm_eq_one_kretschmerMeasure, hall_close] with Ψ hΨ hclose
  intro α enc
  refine Set.Subset.antisymm (promiseBQPOracle_subset_promiseQMAOracle _ enc) ?_
  intro Q hQ
  rw [mem_promiseQMAOracle_iff] at hQ
  rw [mem_promiseBQPOracle_iff]
  rcases hQ with ⟨V, hV⟩
  obtain ⟨vCode, hvCode⟩ := surjective_decodeQPT V
  obtain ⟨N₀, hN₀⟩ := hclose V
  let O := kretschmerOracle C Ψ
  let badTable : List (List Bool) :=
    ((List.range N₀).flatMap allBitsOfLen).filter fun w =>
      @decide ((1 / 2 : ℝ) ≤ maxAcceptProb V O w) (Classical.propDecidable _)
  let B := kretschmerBQPDecider vCode V N₀ badTable
  refine ⟨B, fun n => seqTwoCalls_qWidth _ _ _ _ _ _ _ _ _ _ _ _ n, fun a => ?_⟩
  let x := enc a
  have hB_pmf : B.classicalOutputPMF O x =
      ((tomoAlg vCode V).classicalOutputPMF O x).bind fun out₁ =>
        (classicalOracleReader.classicalOutputPMF O out₁).map fun out₂ =>
          if x.length < N₀ then [badTable.any (fun w => decide (x = w))] else out₂ := by
    refine classicalOutputPMF_seqTwoCalls (tomoAlg vCode V) classicalOracleReader
      id (tomoOutLenBound vCode V) id Prod.snd _ _ _ _ _ _ O x le_rfl ?_
    intro out₁ hout₁
    have htomo_pmf : (tomoAlg vCode V).classicalOutputPMF O x =
        (iteratedBitPMF
          (fun bs => (hadamardTestAlg.classicalOutputPMF O (tomoMkQuery V (x, bs))).map
            (·.headD false))
          (tomoTotal V x.length)).map (fun bs => tomoPost vCode V (x, bs)) :=
      classicalOutputPMF_adaptiveBitLoop hadamardTestAlg (tomoTotal V) (tomoQueryLenBound V)
        (tomoMkQuery V) (tomoPost vCode V) _ _ _ _ O x
        (fun bs hbs => length_tomoMkQuery_le V x bs hbs)
    dsimp only [id] at hout₁
    rw [htomo_pmf, PMF.mem_support_map_iff] at hout₁
    rcases hout₁ with ⟨bs, _, rfl⟩
    exact length_tomoPost_le vCode V x bs
  by_cases hlt : x.length < N₀
  · have hdet : B.classicalOutputPMF O x =
        PMF.pure [badTable.any (fun w => decide (x = w))] := by
      rw [hB_pmf]
      have hconst : ∀ out₁,
          (classicalOracleReader.classicalOutputPMF O out₁).map (fun out₂ =>
            if x.length < N₀ then [badTable.any (fun w => decide (x = w))] else out₂) =
          PMF.pure [badTable.any (fun w => decide (x = w))] := fun out₁ => by
        simp only [hlt, ↓reduceIte]
        exact PMF.map_const _ _
      simp_rw [hconst]
      exact PMF.bind_const _ _
    have hacc : B.classicalAcceptProb O x =
        if badTable.any (fun w => decide (x = w)) = true then 1 else 0 := by
      rw [QPTAlgorithm.classicalAcceptProb_eq,
        B.acceptProb_eq_outputPMF_headD O x (ket fun _ => false) (norm_ket _),
        ← QPTAlgorithm.classicalOutputPMF_eq, hdet, PMF.map, PMF.pure_bind]
      simp only [Function.comp_apply, List.headD_cons, PMF.pure_apply]
      cases badTable.any (fun w => decide (x = w)) <;> simp
    have hany_iff : badTable.any (fun w => decide (x = w)) = true ↔
        (1 / 2 : ℝ) ≤ maxAcceptProb V O x := by
      simp only [List.any_eq_true, decide_eq_true_eq, badTable, List.mem_filter,
        List.mem_flatMap, List.mem_range]
      constructor
      · rintro ⟨w, ⟨_, hw⟩, rfl⟩
        exact hw
      · intro hge
        exact ⟨x, ⟨⟨x.length, hlt, mem_allBitsOfLen x⟩, hge⟩, rfl⟩
    constructor
    · intro ha
      obtain ⟨ψ, hψ, haccV⟩ := (hV a).1 ha
      have hge : (1 / 2 : ℝ) ≤ maxAcceptProb V O x := by
        have h1 := acceptProb_le_maxAcceptProb V O x hψ
        linarith
      rw [hacc, ite_eq_left (hany_iff.mpr hge)]
      norm_num
    · intro ha
      have hle : maxAcceptProb V O x ≤ 1 / 3 :=
        maxAcceptProb_le V O x fun ψ hψ => (hV a).2 ha ψ hψ
      have hnot : ¬ (badTable.any (fun w => decide (x = w)) = true) := fun h => by
        linarith [hany_iff.mp h]
      rw [hacc, ite_eq_right hnot]
      norm_num
  · have hgeN : N₀ ≤ x.length := Nat.le_of_not_lt hlt
    have hclose_x := hN₀ x hgeN
    let stepPMF : List Bool → PMF Bool :=
      fun bs => (hadamardTestAlg.classicalOutputPMF O (tomoMkQuery V (x, bs))).map (·.headD false)
    let μ := iteratedBitPMF stepPMF (tomoTotal V x.length)
    have htomo_pmf : (tomoAlg vCode V).classicalOutputPMF O x =
        μ.map (fun bs => tomoPost vCode V (x, bs)) :=
      classicalOutputPMF_adaptiveBitLoop hadamardTestAlg (tomoTotal V) (tomoQueryLenBound V)
        (tomoMkQuery V) (tomoPost vCode V) _ _ _ _ O x
        (fun bs hbs => length_tomoMkQuery_le V x bs hbs)
    have hB_map : B.classicalOutputPMF O x = μ.map fun bs => [C (tomoPost vCode V (x, bs))] := by
      rw [hB_pmf, htomo_pmf, PMF.bind_map]
      have hstep : ∀ bs,
          (classicalOracleReader.classicalOutputPMF O (tomoPost vCode V (x, bs))).map (fun out₂ =>
            if x.length < N₀ then [badTable.any (fun w => decide (x = w))] else out₂) =
          PMF.pure [C (tomoPost vCode V (x, bs))] := fun bs => by
        simp only [hlt, ↓reduceIte]
        change (classicalOracleReader.classicalOutputPMF (kretschmerOracle C Ψ)
          (tomoPost vCode V (x, bs))).map id = _
        rw [PMF.map_id, classicalOutputPMF_classicalOracleReader C Ψ]
      exact congrArg (PMF.bind μ) (funext hstep)
    have hB_acc : B.classicalAcceptProb O x =
        (∑' bs, μ bs * (if C (tomoPost vCode V (x, bs)) = true then 1 else 0)).toReal := by
      rw [QPTAlgorithm.classicalAcceptProb_eq,
        B.acceptProb_eq_outputPMF_headD O x (ket fun _ => false) (norm_ket _),
        ← QPTAlgorithm.classicalOutputPMF_eq, hB_map, PMF.map_comp, PMF.map_apply]
      congr 1
      refine tsum_congr fun bs => ?_
      simp only [Function.comp_apply, List.headD_cons]
      by_cases hC : C (tomoPost vCode V (x, bs)) = true <;> simp [hC]
    have hC_spec : ∀ bs : List Bool,
        C (tomoPost vCode V (x, bs)) =
          @decide
            ((1 / 2 : ℝ) ≤
              tailAvgMaxAccept C V x (cutLevel V x.length)
                (fun p => approxState (cutLevel V x.length) (tomoReps V x.length)
                  (tomoCounts V x bs) p.1 p.2))
            (Classical.propDecidable _) := fun bs => by
      have hpad : (decodeQPT vCode).width x.length ≤ (tomoPost vCode V (x, bs)).length := by
        rw [hvCode]; exact width_le_length_tomoPost vCode V x bs
      simpa [C, tomoPost, hvCode] using kretschmerClassicalOracle_spec vCode x
        (cutLevel V x.length) (tomoReps V x.length) (tomoCounts V x bs)
        (List.replicate (V.width x.length) false) hpad
    let isGood : List Bool → Prop := fun bs =>
      ∀ (lam : ℕ), lam < cutLevel V x.length → ∀ (k : Fin lam → Bool),
        ‖approxState (cutLevel V x.length) (tomoReps V x.length) (tomoCounts V x bs) lam k -
            Ψ ⟨lam, k⟩‖ ≤
          6 / (1000 * ((V.steps x.length + 1 : ℕ) : ℝ))
    have hgood_prob : (2 / 3 : ℝ) ≤
        (∑' bs, μ bs * (@ite ENNReal (isGood bs) (Classical.propDecidable _) 1 0)).toReal :=
      tomo_good_prob_ge V C Ψ hΨ x
    have hgood_close : ∀ bs, isGood bs →
        |tailAvgMaxAccept C V x (cutLevel V x.length)
            (fun p => approxState (cutLevel V x.length) (tomoReps V x.length)
              (tomoCounts V x bs) p.1 p.2) -
          tailAvgMaxAccept C V x (cutLevel V x.length) Ψ| < 1 / 12 := fun bs hbs => by
      have hlip := abs_tailAvgMaxAccept_sub_le C V x (cutLevel V x.length)
        (fun p _ => norm_approxState _ _ _ p.1 p.2)
        (fun p _ => hΨ p)
        (by positivity : (0 : ℝ) ≤ 6 / (1000 * ((V.steps x.length + 1 : ℕ) : ℝ)))
        (fun p hp => hbs p.1 (mem_lowIdxFinset.mp hp).1 p.2)
      have hlt12 : 6 * (V.steps x.length : ℝ) *
          (6 / (1000 * ((V.steps x.length + 1 : ℕ) : ℝ))) < 1 / 12 := by
        have hTnn : (0 : ℝ) ≤ (V.steps x.length : ℝ) := Nat.cast_nonneg _
        have hden : (0 : ℝ) < 1000 * ((V.steps x.length + 1 : ℕ) : ℝ) := by positivity
        rw [← mul_div_assoc, div_lt_iff₀ hden]
        push_cast
        linarith
      exact lt_of_le_of_lt hlip hlt12
    have hne_acc : (∑' bs, μ bs * (if C (tomoPost vCode V (x, bs)) = true then 1 else 0)) ≠ ⊤ :=
      ne_top_of_le_ne_top ENNReal.one_ne_top <| by
        calc _ ≤ ∑' bs, μ bs * 1 :=
              tsum_le_tsum fun bs => mul_le_mul' le_rfl (by split_ifs <;> simp)
          _ = 1 := by simp [PMF.tsum_coe]
    constructor
    · intro ha
      obtain ⟨ψ, hψ, haccV⟩ := (hV a).1 ha
      have hmax_ge : (2 / 3 : ℝ) ≤ maxAcceptProb V O x :=
        haccV.trans (acceptProb_le_maxAcceptProb V O x hψ)
      have himp : ∀ bs, isGood bs → C (tomoPost vCode V (x, bs)) = true := fun bs hbs => by
        rw [hC_spec bs, decide_eq_true_iff]
        have h1 := (abs_sub_lt_iff.mp hclose_x).1
        have h2 := (abs_sub_lt_iff.mp (hgood_close bs hbs)).2
        linarith
      rw [hB_acc]
      refine hgood_prob.trans (ENNReal.toReal_mono hne_acc (tsum_le_tsum fun bs => ?_))
      by_cases hg : isGood bs
      · simp [hg, himp bs hg]
      · simp [hg]
    · intro ha
      have hmax_le : maxAcceptProb V O x ≤ 1 / 3 :=
        maxAcceptProb_le V O x fun ψ hψ => (hV a).2 ha ψ hψ
      have himp : ∀ bs, isGood bs → C (tomoPost vCode V (x, bs)) = false := fun bs hbs => by
        rw [hC_spec bs, decide_eq_false_iff_not]
        have h1 := (abs_sub_lt_iff.mp hclose_x).2
        have h2 := (abs_sub_lt_iff.mp (hgood_close bs hbs)).1
        linarith
      have hreal1 := pmf_indicator_add_compl μ isGood
      have hle_ng :
          (∑' bs, μ bs * (if C (tomoPost vCode V (x, bs)) = true then 1 else 0)).toReal ≤
            (∑' bs, μ bs *
              (@ite ENNReal (¬ isGood bs) (Classical.propDecidable _) 1 0)).toReal := by
        refine ENNReal.toReal_mono (pmf_indicator_ne_top μ (fun bs => ¬ isGood bs))
          (tsum_le_tsum fun bs => ?_)
        by_cases hg : isGood bs
        · simp [hg, himp bs hg]
        · by_cases hC : C (tomoPost vCode V (x, bs)) = true <;> simp [hg, hC]
      rw [hB_acc]
      linarith

end Papers.arxiv_2402_13324
