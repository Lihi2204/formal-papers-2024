module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Shuichi Hirahara, Zhenjian Lu, Mikito
   Nanashima, "Optimal Coding for Randomized Kolmogorov Complexity and Its Applications",
   arXiv:2409.12744, https://arxiv.org/abs/2409.12744. Original paper copyright (c) 2024 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2409_12744.NextBitPredictor
public import CslibFrontier.Computability.Probabilistic.Adaptive
public import CslibFrontier.Computability.Probabilistic.PPT.Capture
public import CslibFrontier.Computability.Probabilistic.PPT.Composition
public import CslibFrontier.Computability.Probabilistic.UniformNat
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.BitString
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.BitString.BinaryWord
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.List
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.Binary
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.BinaryDiv
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.BinaryOrder
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Plain
import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Pair.Projections
import CslibFrontier.Foundations.Data.BitString.List.Binary
import CslibFrontier.Probability.PMF.Bind
import CslibFrontier.Probability.PMF.Map
import CslibFrontier.Probability.PMF.ToReal

/-!
# Arithmetic Coding Meta-Theorem and Next-Bits-Predictable Coding Theorems

This module formalizes the remainder of Section 3.1 and all of Section 3.2.2 of
Hirahara–Lu–Nanashima (`sec_codingthm.tex`):

* Certified uniform strict PPT arithmetic encoder `arithEnc` and decoder `arithDec`
  (`sec_codingthm.tex:128-159`), built over the exact-integer arithmetic engine of
  `NextBitPredictor.lean` with power-of-two advice sampling (`ProbComp.sampleBinaryNat`),
  constant-size encoded light-list lookup (`findInEncodedLight`), and a worst-case length cap
  `≤ ℓ(n) + 1`.
* **`lemma_arithmeticEncoding`** (`lemma: arithmetic encoding`, `sec_codingthm.tex:163`),
  providing both the `(Enc, Dec)` scheme and the universal-TM program encoder via
  `BinaryParamBridge.exists_condRandRunFor_of_binaryParam_ppt`.
* **`thm_nbpToCoding`** (`thm: nbp to coding`, `sec_codingthm.tex:47`).
* **`thm_optAvgCodingApprox`** (`t:opt-avg-coding-approx`, `sec_codingthm.tex:333`).
* **`thm_almostOptWstCoding`** (`t:almost-opt-wst-coding`, `sec_codingthm.tex:362`), together
  with its `(Enc, Dec)` randomized compression form used in Section 3.2.3 (`UniformHMS.lean`).
-/

public section

namespace Papers.arxiv_2409_12744

open Cslib Cslib.Kolmogorov Cslib.Kolmogorov.DescriptionMethod Cslib.Probability
  Cslib.Probability.PMF Cslib.BitString Turing.MultiTapeTM
open scoped BigOperators ENNReal NNReal

/-! ### Section 1: Constant-size polytime lookup in encoded light lists -/

/-- One scanning step over an encoded list `encList (encPair encNat encBool) light`: extracts the
head framed element, checks whether its binary key equals `target`, and otherwise advances via
`dropFrame`. -/
@[expose] def findInEncodedLightStep (target : ℕ) (st : List Bool × Option Bool) :
    List Bool × Option Bool :=
  match st.2 with
  | some b => (st.1, some b)
  | none =>
    if st.1.isEmpty then (st.1, none)
    else
      let elem := unframe st.1
      let rem := dropFrame st.1
      let key := BitString.binaryValue (unframe elem).reverse
      let val := (dropFrame elem).headD false
      if key == target then (rem, some val) else (rem, none)

/-- Scan an encoded `List (ℕ × Bool)` bit string for the first entry with key `target`. -/
@[expose] def findInEncodedLight (lightBits : List Bool) (target : ℕ) : Option Bool :=
  ((findInEncodedLightStep target)^[lightBits.length] (lightBits, none)).2

private theorem length_dropFrame_le : ∀ w : List Bool, (dropFrame w).length ≤ w.length
  | [] | [true] => by simp [dropFrame]
  | false :: _ => by simp [dropFrame]
  | true :: _ :: w => by
    have := length_dropFrame_le w
    simp only [dropFrame, List.length_cons]
    omega

private theorem findInEncodedLightStep_fst_length_le (target : ℕ) (st : List Bool × Option Bool) :
    (findInEncodedLightStep target st).1.length ≤ st.1.length := by
  unfold findInEncodedLightStep
  cases st.2 with
  | some _ => exact le_rfl
  | none =>
    dsimp only
    split_ifs
    · exact le_rfl
    · exact length_dropFrame_le st.1
    · exact length_dropFrame_le st.1

private theorem findInEncodedLightStep_some (target : ℕ) (rem : List Bool) (b : Bool) (m : ℕ) :
    ((findInEncodedLightStep target)^[m] (rem, some b)).2 = some b := by
  induction m with
  | zero => rfl
  | succ m ih =>
    rw [Function.iterate_succ_apply]
    exact ih

private theorem findInEncodedLight_encList_aux (target : ℕ) (light : List (ℕ × Bool)) :
    ∀ m : ℕ, (encList (encPair encNat encBool) light).length ≤ m →
      ((findInEncodedLightStep target)^[m]
        (encList (encPair encNat encBool) light, none)).2 =
      (light.find? (fun p => p.1 == target)).map Prod.snd := by
  induction light with
  | nil =>
    intro m _
    induction m with
    | zero => rfl
    | succ m ih =>
      rw [Function.iterate_succ_apply]
      simpa [findInEncodedLightStep, encList_nil] using ih
  | cons p rest ih =>
    intro m hm
    rcases p with ⟨j, b⟩
    have hcons : encList (encPair encNat encBool) ((j, b) :: rest) =
        frame (frame j.bits ++ [b]) ++ encList (encPair encNat encBool) rest := by
      simp [encList_cons, encPair_apply, encNat_apply, encBool_apply]
    have hlen_pos : 0 < (frame (frame j.bits ++ [b])).length := by
      simp [length_frame]
    have hm_pos : 1 ≤ m := by
      rw [hcons, List.length_append] at hm
      omega
    obtain ⟨m', rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : m ≠ 0)
    rw [Function.iterate_succ_apply]
    have hnonempty : (encList (encPair encNat encBool) ((j, b) :: rest)).isEmpty = false := by
      rw [hcons]
      cases hf : frame (frame j.bits ++ [b]) with
      | nil => simp [hf] at hlen_pos
      | cons _ _ => rfl
    have hunf : unframe (encList (encPair encNat encBool) ((j, b) :: rest)) =
        frame j.bits ++ [b] := by
      rw [hcons, unframe_frame_append]
    have hdrop : dropFrame (encList (encPair encNat encBool) ((j, b) :: rest)) =
        encList (encPair encNat encBool) rest := by
      rw [hcons, dropFrame_frame_append]
    have hkey : BitString.binaryValue (unframe (frame j.bits ++ [b])).reverse = j := by
      rw [unframe_frame_append, BitString.binaryValue_reverse_bits]
    have hval : (dropFrame (frame j.bits ++ [b])).headD false = b := by
      rw [dropFrame_frame_append]; rfl
    have hstep : findInEncodedLightStep target
        (encList (encPair encNat encBool) ((j, b) :: rest), none) =
        if j == target then (encList (encPair encNat encBool) rest, some b)
        else (encList (encPair encNat encBool) rest, none) := by
      simp only [findInEncodedLightStep, hnonempty, Bool.false_eq_true, ↓reduceIte,
        hunf, hdrop, hkey, hval]
    rw [hstep]
    by_cases heq : (j == target) = true
    · simp only [heq, ↓reduceIte, List.find?_cons, Option.map_some]
      exact findInEncodedLightStep_some target _ b m'
    · have hfalse : (j == target) = false := Bool.eq_false_iff.mpr heq
      simp only [hfalse, Bool.false_eq_true, ↓reduceIte, List.find?_cons]
      apply ih m'
      rw [hcons, List.length_append] at hm
      omega

/-- Exact specification of `findInEncodedLight` on `encList (encPair encNat encBool) light`. -/
theorem findInEncodedLight_encList (light : List (ℕ × Bool)) (target : ℕ) :
    findInEncodedLight (encList (encPair encNat encBool) light) target =
      (light.find? (fun p => p.1 == target)).map Prod.snd :=
  findInEncodedLight_encList_aux target light _ le_rfl

/-- `findInEncodedLight` is computable in polynomial time. -/
theorem computableInPolyTime_findInEncodedLight :
    ComputableInPolyTime (fun p : List Bool × ℕ => findInEncodedLight p.1 p.2)
      (encPair encBits encNat) (encOption encBool) := by
  let encSt := encPair encBits (encOption encBool)
  have hstep : ComputableInPolyTime
      (fun p : ℕ × (List Bool × Option Bool) => findInEncodedLightStep p.1 p.2)
      (encPair encNat encSt) encSt := by
    have htar : ComputableInPolyTime (fun p : ℕ × (List Bool × Option Bool) => p.1)
        (encPair encNat encSt) encNat := ComputableInPolyTime.fst encNat encSt
    have hst : ComputableInPolyTime (fun p : ℕ × (List Bool × Option Bool) => p.2)
        (encPair encNat encSt) encSt := ComputableInPolyTime.snd encNat encSt
    have hrem0 : ComputableInPolyTime (fun p : ℕ × (List Bool × Option Bool) => p.2.1)
        (encPair encNat encSt) encBits := (ComputableInPolyTime.fst encBits _).comp hst
    have hopt : ComputableInPolyTime (fun p : ℕ × (List Bool × Option Bool) => p.2.2)
        (encPair encNat encSt) (encOption encBool) :=
      (ComputableInPolyTime.snd encBits _).comp hst
    have helem : ComputableInPolyTime (fun p : ℕ × (List Bool × Option Bool) => unframe p.2.1)
        (encPair encNat encSt) encBits := ComputableInPolyTime.unframe.comp hrem0
    have hrem : ComputableInPolyTime (fun p : ℕ × (List Bool × Option Bool) => dropFrame p.2.1)
        (encPair encNat encSt) encBits := ComputableInPolyTime.dropFrame.comp hrem0
    have hkey : ComputableInPolyTime
        (fun p : ℕ × (List Bool × Option Bool) =>
          BitString.binaryValue (unframe (unframe p.2.1)).reverse)
        (encPair encNat encSt) encNat :=
      ComputableInPolyTime.bitsBinaryValue.comp
        (ComputableInPolyTime.bitsReverse.comp (ComputableInPolyTime.unframe.comp helem))
    have hval : ComputableInPolyTime
        (fun p : ℕ × (List Bool × Option Bool) => (dropFrame (unframe p.2.1)).headD false)
        (encPair encNat encSt) encBool :=
      (ComputableInPolyTime.headD (encA := encBool) (encL := encBits) false).comp
        (ComputableInPolyTime.dropFrame.comp helem)
    have hsome : ComputableInPolyTime
        (fun p : ℕ × (List Bool × Option Bool) => (dropFrame p.2.1,
          some ((dropFrame (unframe p.2.1)).headD false)))
        (encPair encNat encSt) encSt :=
      hrem.prod ((ComputableInPolyTime.optionSome encBool).comp hval)
    have hnone : ComputableInPolyTime
        (fun p : ℕ × (List Bool × Option Bool) => (dropFrame p.2.1, (none : Option Bool)))
        (encPair encNat encSt) encSt :=
      hrem.prod (ComputableInPolyTime.const (none : Option Bool))
    have hbranch : ComputableInPolyTime
        (fun p : ℕ × (List Bool × Option Bool) =>
          if (BitString.binaryValue (unframe (unframe p.2.1)).reverse == p.1) then
            (dropFrame p.2.1, some ((dropFrame (unframe p.2.1)).headD false))
          else (dropFrame p.2.1, none))
        (encPair encNat encSt) encSt :=
      ComputableInPolyTime.ite'
        (ComputableInPolyTime.beq hkey htar) hsome hnone
    have hnotEmpty : ComputableInPolyTime
        (fun p : ℕ × (List Bool × Option Bool) =>
          if p.2.1.isEmpty then (p.2.1, (none : Option Bool))
          else if (BitString.binaryValue (unframe (unframe p.2.1)).reverse == p.1) then
            (dropFrame p.2.1, some ((dropFrame (unframe p.2.1)).headD false))
          else (dropFrame p.2.1, none))
        (encPair encNat encSt) encSt :=
      ComputableInPolyTime.ite'
        (ComputableInPolyTime.bitsIsEmpty.comp hrem0)
        (hrem0.prod (ComputableInPolyTime.const (none : Option Bool)))
        hbranch
    have hfull : ComputableInPolyTime
        (fun p : ℕ × (List Bool × Option Bool) =>
          if p.2.2.isSome then p.2
          else if p.2.1.isEmpty then (p.2.1, none)
          else if (BitString.binaryValue (unframe (unframe p.2.1)).reverse == p.1) then
            (dropFrame p.2.1, some ((dropFrame (unframe p.2.1)).headD false))
          else (dropFrame p.2.1, none))
        (encPair encNat encSt) encSt :=
      ComputableInPolyTime.ite'
        (ComputableInPolyTime.optionIsSome hopt) hst hnotEmpty
    exact hfull.of_enc_eq fun ⟨t, ⟨rem, o⟩⟩ => by
      cases o <;> simp [findInEncodedLightStep]
  have hloop := ComputableInPolyTime.iterateWith_spec
    (encIn := encPair encBits encNat) (encPar := encNat) (encState := encSt)
    (par := Prod.snd)
    (count := fun p => p.1.length)
    (init := fun p => (p.1, (none : Option Bool)))
    (step := findInEncodedLightStep)
    (ComputableInPolyTime.snd encBits encNat)
    (ComputableInPolyTime.length_bits.comp (ComputableInPolyTime.fst encBits encNat))
    ((ComputableInPolyTime.fst encBits encNat).prod
      (ComputableInPolyTime.const (none : Option Bool)))
    hstep
    (fun p _ st => st.1.length ≤ p.1.length)
    (fun _ => le_rfl)
    (fun p _ st _ hst => (findInEncodedLightStep_fst_length_le p.2 st).trans hst)
    (size := fun p => (encPair encBits encNat p).length + 4)
    (PolyBounded.self.add (.const 4))
    (fun p _ st _ hst => by
      have hopt_len : (encOption encBool st.2).length ≤ 2 := by
        cases st.2 <;> simp [encOption, encBool_apply]
      have hfst_le : 2 * p.1.length + 1 ≤ (encPair encBits encNat p).length := by
        simp [encPair_apply, length_frame]
      simp only [encSt, length_encPair, encBits_apply]
      omega)
  exact (ComputableInPolyTime.snd encBits (encOption encBool)).comp hloop.1

/-! ### Section 2: High-probability deterministic tracking of `OracleComp.iterate` -/

theorem mul_ge_add_sub_one {a b : ℝ} (ha : a ≤ 1) (hb : b ≤ 1) :
    a + b - 1 ≤ a * b := by
  have h : 0 ≤ (1 - a) * (1 - b) := mul_nonneg (by linarith) (by linarith)
  nlinarith

/-- If every step of a probabilistic loop matches `detStep` along the deterministic trajectory
with probability at least `1 - ε`, then `m` iterations reach `detStep^[m] init` with probability
at least `1 - m * ε`. -/
theorem eval_iterate_det_ge {State : Type} (step : State → ProbComp State)
    (detStep : State → State) (init : State) (m : ℕ) (ε : ℝ) (_hε : 0 ≤ ε)
    (hstep : ∀ r < m,
      1 - ε ≤ ((ProbComp.eval (step (detStep^[r] init))) (detStep^[r + 1] init)).toReal) :
    1 - (m : ℝ) * ε ≤
      ((ProbComp.eval (OracleComp.iterate m step init)) (detStep^[m] init)).toReal := by
  induction m with
  | zero =>
    simp [OracleComp.iterate]
  | succ m ih =>
    have hih := ih fun r hr => hstep r (Nat.lt_succ_of_lt hr)
    have hcur := hstep m (Nat.lt_succ_self m)
    have hle_enn :
        (ProbComp.eval (OracleComp.iterate m step init) (detStep^[m] init)) *
          (ProbComp.eval (step (detStep^[m] init)) (detStep^[m + 1] init)) ≤
        ProbComp.eval (OracleComp.iterate (m + 1) step init) (detStep^[m + 1] init) := by
      rw [OracleComp.iterate_succ, ProbComp.eval_bind, PMF.bind_apply]
      exact le_tsum (fun s => (ProbComp.eval (OracleComp.iterate m step init) s) *
        (ProbComp.eval (step s) (detStep^[m + 1] init))) (detStep^[m] init)
    have hle_real :
        (ProbComp.eval (OracleComp.iterate m step init) (detStep^[m] init)).toReal *
          (ProbComp.eval (step (detStep^[m] init)) (detStep^[m + 1] init)).toReal ≤
        (ProbComp.eval (OracleComp.iterate (m + 1) step init) (detStep^[m + 1] init)).toReal := by
      rw [← ENNReal.toReal_mul]
      exact ENNReal.toReal_mono (PMF.apply_ne_top _ _) hle_enn
    have h1 := PMF.toReal_apply_le_one (ProbComp.eval (OracleComp.iterate m step init))
      (detStep^[m] init)
    have h2 := PMF.toReal_apply_le_one (ProbComp.eval (step (detStep^[m] init)))
      (detStep^[m + 1] init)
    have hmul := mul_ge_add_sub_one h1 h2
    push_cast
    linarith

/-! ### Section 3: Exact-integer arithmetic encoder and decoder parameters -/

/-- Effective length `L(n) = max (ℓ n) 1 ≥ 1`. -/
@[expose] def arithL (ℓ : ℕ → ℕ) (n : ℕ) : ℕ := max (ℓ n) 1

/-- Modified error parameter `q'(n) = 6 * max (ℓ n) 1 * q(n) + 2`. -/
@[expose] def arithQ' (ℓ q : ℕ → ℕ) (n : ℕ) : ℕ := 6 * arithL ℓ n * q n + 2

/-- Rounding grid size `G(n) = 4 * q'(n)^2`. -/
@[expose] def arithG (ℓ q : ℕ → ℕ) (n : ℕ) : ℕ := 4 * (arithQ' ℓ q n) ^ 2

/-- Bit-width `w(n) = (2 * L(n) * q'(n)).size` for power-of-two advice sampling. -/
@[expose] def arithW (ℓ q : ℕ → ℕ) (n : ℕ) : ℕ := (2 * arithL ℓ n * arithQ' ℓ q n).size

/-- Power-of-two advice range `M(n) = 2 ^ w(n)`, satisfying
`2 * L(n) * q'(n) < M(n) ≤ 4 * L(n) * q'(n)`. -/
@[expose] def arithM (ℓ q : ℕ → ℕ) (n : ℕ) : ℕ := 2 ^ arithW ℓ q n

/-- Required predictor accuracy parameter `q_P(n) = 64 * L(n) * q'(n)^3`. -/
@[expose] def arithQP (ℓ q : ℕ → ℕ) (n : ℕ) : ℕ := 64 * arithL ℓ n * (arithQ' ℓ q n) ^ 3

theorem arithL_pos (ℓ : ℕ → ℕ) (n : ℕ) : 0 < arithL ℓ n := by
  unfold arithL; omega

theorem le_arithL (ℓ : ℕ → ℕ) (n : ℕ) : ℓ n ≤ arithL ℓ n :=
  le_max_left _ _

theorem arithQ'_ge_two (ℓ q : ℕ → ℕ) (n : ℕ) : 2 ≤ arithQ' ℓ q n := by
  unfold arithQ'; omega

theorem arithG_pos (ℓ q : ℕ → ℕ) (n : ℕ) : 0 < arithG ℓ q n := by
  have h := arithQ'_ge_two ℓ q n
  unfold arithG; positivity

theorem arithM_bounds (ℓ q : ℕ → ℕ) (n : ℕ) :
    2 * arithL ℓ n * arithQ' ℓ q n < arithM ℓ q n ∧
    arithM ℓ q n ≤ 4 * arithL ℓ n * arithQ' ℓ q n := by
  have hpos : 0 < 2 * arithL ℓ n * arithQ' ℓ q n := by
    have hL := arithL_pos ℓ n
    have hq := arithQ'_ge_two ℓ q n
    positivity
  have hsz : 0 < (2 * arithL ℓ n * arithQ' ℓ q n).size := Nat.size_pos.mpr hpos
  constructor
  · exact Nat.lt_size_self _
  · have hle : 2 ^ ((2 * arithL ℓ n * arithQ' ℓ q n).size - 1) ≤
        2 * arithL ℓ n * arithQ' ℓ q n :=
      Nat.lt_size.mp (Nat.sub_lt hsz Nat.zero_lt_one)
    have hpow : arithM ℓ q n = 2 * 2 ^ ((2 * arithL ℓ n * arithQ' ℓ q n).size - 1) := by
      unfold arithM arithW
      conv_lhs => rw [show (2 * arithL ℓ n * arithQ' ℓ q n).size =
        ((2 * arithL ℓ n * arithQ' ℓ q n).size - 1) + 1 by omega]
      rw [pow_succ']
    have hle2 := Nat.mul_le_mul_left 2 hle
    rw [hpow]
    exact hle2.trans (by nlinarith)

theorem four_mul_arithG_mul_arithM_le (ℓ q : ℕ → ℕ) (n : ℕ) :
    4 * arithG ℓ q n * arithM ℓ q n ≤ arithQP ℓ q n := by
  have hM := (arithM_bounds ℓ q n).2
  unfold arithG arithQP
  nlinarith

private theorem computableInPolyTime_arithParams {ℓ q : ℕ → ℕ}
    (hℓ : ComputableInPolyTime ℓ encUnary encUnary)
    (hq : ComputableInPolyTime q encUnary encUnary) :
    ComputableInPolyTime (arithL ℓ) encUnary encUnary ∧
    ComputableInPolyTime (arithQ' ℓ q) encUnary encUnary ∧
    ComputableInPolyTime (arithG ℓ q) encUnary encNat ∧
    ComputableInPolyTime (arithW ℓ q) encUnary encUnary ∧
    ComputableInPolyTime (arithM ℓ q) encUnary encNat := by
  have hL : ComputableInPolyTime (arithL ℓ) encUnary encUnary := by
    unfold arithL
    exact ((ComputableInPolyTime.unary_le' hℓ (.const 1)).ite_decide
      (ComputableInPolyTime.const 1) hℓ).of_enc_eq fun n => by
        simp only [Nat.max_def]
  have hQ' : ComputableInPolyTime (arithQ' ℓ q) encUnary encUnary := by
    unfold arithQ'
    exact ComputableInPolyTime.unary_add'
      (ComputableInPolyTime.unary_mul'
        (ComputableInPolyTime.unary_mul' (ComputableInPolyTime.const 6) hL) hq)
      (ComputableInPolyTime.const 2)
  have hQ'_bin : ComputableInPolyTime (arithQ' ℓ q) encUnary encNat :=
    ComputableInPolyTime.unary_to_binary.comp hQ'
  have hG : ComputableInPolyTime (arithG ℓ q) encUnary encNat := by
    unfold arithG
    exact (ComputableInPolyTime.binary_mul' (ComputableInPolyTime.const 4)
      (ComputableInPolyTime.binary_mul' hQ'_bin hQ'_bin)).of_enc_eq fun n => by
        simp [sq]
  have hW : ComputableInPolyTime (arithW ℓ q) encUnary encUnary := by
    unfold arithW
    exact ComputableInPolyTime.binary_size.comp (ComputableInPolyTime.unary_to_binary.comp
      (ComputableInPolyTime.unary_mul'
        (ComputableInPolyTime.unary_mul' (ComputableInPolyTime.const 2) hL) hQ'))
  have hM : ComputableInPolyTime (arithM ℓ q) encUnary encNat :=
    ComputableInPolyTime.binary_two_pow.comp hW
  exact ⟨hL, hQ', hG, hW, hM⟩

/-! ### Section 4: Certified PPT arithmetic encoder `arithEnc` and decoder `arithDec` -/

/-- Codeword serialization for a final encoder state `st` and advice `α`, with unconditional
worst-case length cap `≤ ℓ n + 1` via fallback `false :: x.drop k₀`. -/
@[expose] def arithSerialize (ℓ : ℕ → ℕ) (x : List Bool) (n k α : ℕ)
    (st : ArithEncState) : List Bool :=
  let k₀ := min k (ℓ n)
  let numLt := st.1.2
  let numEq := st.2.1
  let den := st.2.2.1
  let light := st.2.2.2
  let L_v := arithCodewordLen numEq den
  if L_v ≤ ℓ n then
    let vVal := arithMidpointVal numLt numEq den L_v
    let vBits := BitString.binaryWord L_v vVal
    let mainCw := true :: encPair encNat
      (encPair encNat (encPair (encList (encPair encNat encBool)) encBits))
      (α, (k₀, (light, vBits)))
    if mainCw.length ≤ ℓ n + 1 then mainCw else false :: x.drop k₀
  else
    false :: x.drop k₀

/-- Single randomized step of `arithEnc` given `(x, n, α)`. -/
@[expose] noncomputable def arithEncRandStep (ℓ q : ℕ → ℕ)
    (P : (List Bool × Bool) × ℕ → ProbComp (ℕ × ℕ))
    (x : List Bool) (n α : ℕ) (st : ArithEncState) : ProbComp ArithEncState :=
  (fun v =>
    let N0 := roundToGrid (arithG ℓ q n) (arithM ℓ q n) α v.1 v.2
    arithEncStep (arithG ℓ q n) (arithQ' ℓ q n) (x.getD st.1.1 false) N0 st) <$>
    P ((x.take st.1.1, false), n)

/-- Randomized arithmetic encoder `Enc_q` (`sec_codingthm.tex:128`): takes `((x, n), k)` and
outputs a codeword of length unconditionally at most `ℓ(n) + 1`. -/
@[expose] noncomputable def arithEnc (ℓ q : ℕ → ℕ)
    (P : (List Bool × Bool) × ℕ → ProbComp (ℕ × ℕ)) :
    (List Bool × ℕ) × ℕ → ProbComp (List Bool) := fun p => do
  let x := p.1.1
  let n := p.1.2
  let k := p.2
  let k₀ := min k (ℓ n)
  let α ← ProbComp.sampleBinaryNat (arithW ℓ q n)
  let st ← OracleComp.iterate (ℓ n - k₀) (arithEncRandStep ℓ q P x n α)
    ((k₀, 0), (1, (1, [])))
  pure (arithSerialize ℓ x n k α st)

/-- Single randomized step of `arithDec` given `(n, α, lightBits, vVal, powV)`. -/
@[expose] noncomputable def arithDecRandStep (ℓ q : ℕ → ℕ)
    (P : (List Bool × Bool) × ℕ → ProbComp (ℕ × ℕ))
    (n α : ℕ) (lightBits : List Bool) (vVal powV : ℕ) (st : ArithDecState) :
    ProbComp ArithDecState :=
  let idx := st.1.1
  let numLt := st.1.2
  let numEq := st.2.1
  let den := st.2.2.1
  let acc := st.2.2.2
  match findInEncodedLight lightBits idx with
  | some b => pure ((idx + 1, numLt), (numEq, (den, acc ++ [b])))
  | none =>
    (fun v =>
      let G := arithG ℓ q n
      let N0 := roundToGrid G (arithM ℓ q n) α v.1 v.2
      if (numLt * G + numEq * N0) * powV ≤ vVal * (den * G) then
        ((idx + 1, numLt * G + numEq * N0), (numEq * (G - N0), (den * G, acc ++ [true])))
      else
        ((idx + 1, numLt * G), (numEq * N0, (den * G, acc ++ [false])))) <$>
      P ((acc, false), n)

/-- Randomized arithmetic decoder `Dec_q` (`sec_codingthm.tex:145`): takes `((n, cw), y)` (exact
binary-parameter bridge shape) and outputs the recovered suffix `x_{[k:ℓ(n)]}`. -/
@[expose] noncomputable def arithDec (ℓ q : ℕ → ℕ)
    (P : (List Bool × Bool) × ℕ → ProbComp (ℕ × ℕ)) :
    (ℕ × List Bool) × List Bool → ProbComp (List Bool) := fun p =>
  let n := p.1.1
  let cw := p.1.2
  let y := p.2
  if cw.headD false == false then
    pure cw.tail
  else
    let rest := cw.tail
    let α := BitString.binaryValue (unframe rest).reverse
    let k₀ := min (BitString.binaryValue (unframe (dropFrame rest)).reverse) (ℓ n)
    let lightBits := unframe (dropFrame (dropFrame rest))
    let vBits := dropFrame (dropFrame (dropFrame rest))
    let L_v := min vBits.length (ℓ n)
    let vVal := BitString.binaryValue (vBits.take L_v)
    let powV := 2 ^ L_v
    (fun st => st.2.2.2.drop k₀) <$>
      OracleComp.iterate (ℓ n - k₀) (arithDecRandStep ℓ q P n α lightBits vVal powV)
        ((k₀, 0), (1, (1, y)))

theorem arithL_eq (ℓ : ℕ → ℕ) (n : ℕ) : arithL ℓ n = max (ℓ n) 1 := rfl

theorem arithQ'_eq (ℓ q : ℕ → ℕ) (n : ℕ) : arithQ' ℓ q n = 6 * arithL ℓ n * q n + 2 := rfl

theorem arithG_eq (ℓ q : ℕ → ℕ) (n : ℕ) : arithG ℓ q n = 4 * (arithQ' ℓ q n) ^ 2 := rfl

theorem arithQP_eq (ℓ q : ℕ → ℕ) (n : ℕ) :
    arithQP ℓ q n = 64 * arithL ℓ n * (arithQ' ℓ q n) ^ 3 := rfl

theorem arithSerialize_eq (ℓ : ℕ → ℕ) (x : List Bool) (n k α : ℕ) (st : ArithEncState) :
    arithSerialize ℓ x n k α st =
      let k₀ := min k (ℓ n)
      let numLt := st.1.2
      let numEq := st.2.1
      let den := st.2.2.1
      let light := st.2.2.2
      let L_v := arithCodewordLen numEq den
      if L_v ≤ ℓ n then
        let vVal := arithMidpointVal numLt numEq den L_v
        let vBits := BitString.binaryWord L_v vVal
        let mainCw := true :: encPair encNat
          (encPair encNat (encPair (encList (encPair encNat encBool)) encBits))
          (α, (k₀, (light, vBits)))
        if mainCw.length ≤ ℓ n + 1 then mainCw else false :: x.drop k₀
      else false :: x.drop k₀ := rfl

theorem arithEncRandStep_eq (ℓ q : ℕ → ℕ)
    (P : (List Bool × Bool) × ℕ → ProbComp (ℕ × ℕ))
    (x : List Bool) (n α : ℕ) (st : ArithEncState) :
    arithEncRandStep ℓ q P x n α st =
      ((fun v =>
        let N0 := roundToGrid (arithG ℓ q n) (arithM ℓ q n) α v.1 v.2
        arithEncStep (arithG ℓ q n) (arithQ' ℓ q n) (x.getD st.1.1 false) N0 st) <$>
        P ((x.take st.1.1, false), n)) := rfl

theorem arithEnc_eq (ℓ q : ℕ → ℕ)
    (P : (List Bool × Bool) × ℕ → ProbComp (ℕ × ℕ)) (p : (List Bool × ℕ) × ℕ) :
    arithEnc ℓ q P p = (do
      let k₀ := min p.2 (ℓ p.1.2)
      let α ← ProbComp.sampleBinaryNat (arithW ℓ q p.1.2)
      let st ← OracleComp.iterate (ℓ p.1.2 - k₀) (arithEncRandStep ℓ q P p.1.1 p.1.2 α)
        ((k₀, 0), (1, (1, [])))
      pure (arithSerialize ℓ p.1.1 p.1.2 p.2 α st)) := rfl

theorem arithDecRandStep_eq (ℓ q : ℕ → ℕ)
    (P : (List Bool × Bool) × ℕ → ProbComp (ℕ × ℕ))
    (n α : ℕ) (lightBits : List Bool) (vVal powV : ℕ) (st : ArithDecState) :
    arithDecRandStep ℓ q P n α lightBits vVal powV st =
      let idx := st.1.1
      let numLt := st.1.2
      let numEq := st.2.1
      let den := st.2.2.1
      let acc := st.2.2.2
      match findInEncodedLight lightBits idx with
      | some b => pure ((idx + 1, numLt), (numEq, (den, acc ++ [b])))
      | none =>
        (fun v =>
          let G := arithG ℓ q n
          let N0 := roundToGrid G (arithM ℓ q n) α v.1 v.2
          if (numLt * G + numEq * N0) * powV ≤ vVal * (den * G) then
            ((idx + 1, numLt * G + numEq * N0), (numEq * (G - N0), (den * G, acc ++ [true])))
          else
            ((idx + 1, numLt * G), (numEq * N0, (den * G, acc ++ [false])))) <$>
          P ((acc, false), n) := rfl

theorem arithDec_eq (ℓ q : ℕ → ℕ)
    (P : (List Bool × Bool) × ℕ → ProbComp (ℕ × ℕ)) (p : (ℕ × List Bool) × List Bool) :
    arithDec ℓ q P p =
      let n := p.1.1
      let cw := p.1.2
      let y := p.2
      if cw.headD false == false then pure cw.tail
      else
        let rest := cw.tail
        let α := BitString.binaryValue (unframe rest).reverse
        let k₀ := min (BitString.binaryValue (unframe (dropFrame rest)).reverse) (ℓ n)
        let lightBits := unframe (dropFrame (dropFrame rest))
        let vBits := dropFrame (dropFrame (dropFrame rest))
        let L_v := min vBits.length (ℓ n)
        let vVal := BitString.binaryValue (vBits.take L_v)
        let powV := 2 ^ L_v
        (fun st => st.2.2.2.drop k₀) <$>
          OracleComp.iterate (ℓ n - k₀) (arithDecRandStep ℓ q P n α lightBits vVal powV)
            ((k₀, 0), (1, (1, y))) := rfl

private abbrev encArithEncState : ArithEncState ↪ List Bool :=
  encPair (encPair encNat encNat)
    (encPair encNat (encPair encNat (encList (encPair encNat encBool))))

private abbrev encArithDecState : ArithDecState ↪ List Bool :=
  encPair (encPair encNat encNat) (encPair encNat (encPair encNat encBits))

private lemma length_encNat_pow_le (G i : ℕ) :
    (encNat (G ^ i)).length ≤ i * G.size + 1 := by
  cases i with
  | zero =>
    simp [encNat_apply]
  | succ i =>
    by_cases hG : G = 0
    · subst hG; simp [encNat_apply]
    · have hlt : G ^ (i + 1) < 2 ^ ((i + 1) * G.size) := by
        have h1 : G < 2 ^ G.size := Nat.lt_size_self G
        calc G ^ (i + 1) < (2 ^ G.size) ^ (i + 1) :=
              Nat.pow_lt_pow_left h1 (Nat.succ_ne_zero i)
          _ = 2 ^ ((i + 1) * G.size) := by rw [← pow_mul, Nat.mul_comm]
      have hsz_le : (G ^ (i + 1)).size ≤ (i + 1) * G.size := Nat.size_le.mpr hlt
      simpa only [encNat_apply, Nat.size_eq_bits_len] using hsz_le.trans (Nat.le_succ _)

private lemma length_encNat_le_of_le {a b : ℕ} (hab : a ≤ b) :
    (encNat a).length ≤ (encNat b).length := by
  simpa only [encNat_apply, Nat.size_eq_bits_len] using Nat.size_le_size hab

theorem length_encList_natBool_le (light : List (ℕ × Bool)) (B : ℕ)
    (hB : ∀ p ∈ light, p.1 ≤ B) :
    (encList (encPair encNat encBool) light).length ≤
      light.length * (4 * B.size + 5) := by
  induction light with
  | nil => simp [encList_nil]
  | cons p rest ih =>
    have hp : p.1 ≤ B := hB p (List.mem_cons_self ..)
    have hrest : ∀ q ∈ rest, q.1 ≤ B := fun q hq => hB q (List.mem_cons_of_mem _ hq)
    have hplen : (encNat p.1).length ≤ B.size := by
      simpa only [encNat_apply, Nat.size_eq_bits_len] using Nat.size_le_size hp
    have hhead : (frame (encPair encNat encBool p)).length ≤ 4 * B.size + 5 := by
      simp only [encPair_apply, encBool_apply, length_frame, List.length_append,
        List.length_singleton]
      omega
    rw [encList_cons, List.length_append, List.length_cons]
    have hih := ih hrest
    nlinarith

private theorem computableInPolyTime_arithSerialize {ℓ : ℕ → ℕ}
    (hℓ : ComputableInPolyTime ℓ encUnary encUnary) :
    ComputableInPolyTime
      (fun pair : (((List Bool × ℕ) × ℕ) × ℕ) × ArithEncState =>
        arithSerialize ℓ pair.1.1.1.1 pair.1.1.1.2 pair.1.1.2 pair.1.2 pair.2)
      (encPair (encPair (encPair (encPair encBits encUnary) encUnary) encNat) encArithEncState)
      encBits := by
  let encIn := encPair (encPair encBits encUnary) encUnary
  let encOuter := encPair encIn encNat
  let encLoopPair := encPair encOuter encArithEncState
  have hL1 : ComputableInPolyTime
      (fun p : (((List Bool × ℕ) × ℕ) × ℕ) × ArithEncState => p.1)
      encLoopPair encOuter := ComputableInPolyTime.fst encOuter encArithEncState
  have hL2 : ComputableInPolyTime
      (fun p : (((List Bool × ℕ) × ℕ) × ℕ) × ArithEncState => p.2)
      encLoopPair encArithEncState := ComputableInPolyTime.snd encOuter encArithEncState
  have hOut1 : ComputableInPolyTime
      (fun p : (((List Bool × ℕ) × ℕ) × ℕ) × ArithEncState => p.1.1)
      encLoopPair encIn := (ComputableInPolyTime.fst encIn encNat).comp hL1
  have hIn1 : ComputableInPolyTime
      (fun p : (((List Bool × ℕ) × ℕ) × ℕ) × ArithEncState => p.1.1.1)
      encLoopPair (encPair encBits encUnary) :=
    (ComputableInPolyTime.fst (encPair encBits encUnary) encUnary).comp hOut1
  have hxS : ComputableInPolyTime
      (fun p : (((List Bool × ℕ) × ℕ) × ℕ) × ArithEncState => p.1.1.1.1)
      encLoopPair encBits := (ComputableInPolyTime.fst encBits encUnary).comp hIn1
  have hnS : ComputableInPolyTime
      (fun p : (((List Bool × ℕ) × ℕ) × ℕ) × ArithEncState => p.1.1.1.2)
      encLoopPair encUnary := (ComputableInPolyTime.snd encBits encUnary).comp hIn1
  have hkS : ComputableInPolyTime
      (fun p : (((List Bool × ℕ) × ℕ) × ℕ) × ArithEncState => p.1.1.2)
      encLoopPair encUnary :=
    (ComputableInPolyTime.snd (encPair encBits encUnary) encUnary).comp hOut1
  have hαS : ComputableInPolyTime
      (fun p : (((List Bool × ℕ) × ℕ) × ℕ) × ArithEncState => p.1.2)
      encLoopPair encNat := (ComputableInPolyTime.snd encIn encNat).comp hL1
  have hℓS : ComputableInPolyTime
      (fun p : (((List Bool × ℕ) × ℕ) × ℕ) × ArithEncState => ℓ p.1.1.1.2)
      encLoopPair encUnary := hℓ.comp hnS
  have hk0S : ComputableInPolyTime
      (fun p : (((List Bool × ℕ) × ℕ) × ℕ) × ArithEncState => min p.1.1.2 (ℓ p.1.1.1.2))
      encLoopPair encUnary :=
    ((ComputableInPolyTime.unary_le' hkS hℓS).ite_decide hkS hℓS).of_enc_eq fun p => by
      simp only [Nat.min_def]
  have hnumLtS : ComputableInPolyTime
      (fun p : (((List Bool × ℕ) × ℕ) × ℕ) × ArithEncState => p.2.1.2)
      encLoopPair encNat :=
    (ComputableInPolyTime.snd encNat encNat).comp ((ComputableInPolyTime.fst _ _).comp hL2)
  have hnumEqS : ComputableInPolyTime
      (fun p : (((List Bool × ℕ) × ℕ) × ℕ) × ArithEncState => p.2.2.1)
      encLoopPair encNat :=
    (ComputableInPolyTime.fst encNat _).comp ((ComputableInPolyTime.snd _ _).comp hL2)
  have hdenS : ComputableInPolyTime
      (fun p : (((List Bool × ℕ) × ℕ) × ℕ) × ArithEncState => p.2.2.2.1)
      encLoopPair encNat :=
    (ComputableInPolyTime.fst encNat _).comp
      ((ComputableInPolyTime.snd encNat _).comp ((ComputableInPolyTime.snd _ _).comp hL2))
  have hlightS : ComputableInPolyTime
      (fun p : (((List Bool × ℕ) × ℕ) × ℕ) × ArithEncState => p.2.2.2.2)
      encLoopPair (encList (encPair encNat encBool)) :=
    (ComputableInPolyTime.snd encNat _).comp
      ((ComputableInPolyTime.snd encNat _).comp ((ComputableInPolyTime.snd _ _).comp hL2))
  have hLv : ComputableInPolyTime
      (fun p : (((List Bool × ℕ) × ℕ) × ℕ) × ArithEncState =>
        arithCodewordLen p.2.2.1 p.2.2.2.1)
      encLoopPair encUnary := by
    simp only [arithCodewordLen_eq]
    exact ComputableInPolyTime.unary_add'
      (ComputableInPolyTime.binary_size.comp (ComputableInPolyTime.binary_div' hdenS hnumEqS))
      (ComputableInPolyTime.const 1)
  have hLvCap : ComputableInPolyTime
      (fun p : (((List Bool × ℕ) × ℕ) × ℕ) × ArithEncState =>
        min (arithCodewordLen p.2.2.1 p.2.2.2.1) (ℓ p.1.1.1.2))
      encLoopPair encUnary :=
    ((ComputableInPolyTime.unary_le' hLv hℓS).ite_decide hLv hℓS).of_enc_eq fun p => by
      simp only [Nat.min_def]
  have hvVal : ComputableInPolyTime
      (fun p : (((List Bool × ℕ) × ℕ) × ℕ) × ArithEncState =>
        arithMidpointVal p.2.1.2 p.2.2.1 p.2.2.2.1
          (min (arithCodewordLen p.2.2.1 p.2.2.2.1) (ℓ p.1.1.1.2)))
      encLoopPair encNat := by
    simp only [arithMidpointVal_eq]
    exact ComputableInPolyTime.binary_div'
      (ComputableInPolyTime.binary_mul'
        (ComputableInPolyTime.binary_add'
          (ComputableInPolyTime.binary_mul' (ComputableInPolyTime.const 2) hnumLtS) hnumEqS)
        (ComputableInPolyTime.binary_two_pow.comp hLvCap))
      (ComputableInPolyTime.binary_mul' (ComputableInPolyTime.const 2) hdenS)
  have hvBits : ComputableInPolyTime
      (fun p : (((List Bool × ℕ) × ℕ) × ℕ) × ArithEncState =>
        BitString.binaryWord
          (min (arithCodewordLen p.2.2.1 p.2.2.2.1) (ℓ p.1.1.1.2))
          (arithMidpointVal p.2.1.2 p.2.2.1 p.2.2.2.1
            (min (arithCodewordLen p.2.2.1 p.2.2.2.1) (ℓ p.1.1.1.2))))
      encLoopPair encBits :=
    Cslib.Complexity.binaryWord_polyTime hLvCap hvVal
  have hpayload : ComputableInPolyTime
      (fun p : (((List Bool × ℕ) × ℕ) × ℕ) × ArithEncState =>
        encPair encNat (encPair encNat (encPair (encList (encPair encNat encBool)) encBits))
          (p.1.2, (min p.1.1.2 (ℓ p.1.1.1.2), (p.2.2.2.2,
            BitString.binaryWord
              (min (arithCodewordLen p.2.2.1 p.2.2.2.1) (ℓ p.1.1.1.2))
              (arithMidpointVal p.2.1.2 p.2.2.1 p.2.2.2.1
                (min (arithCodewordLen p.2.2.1 p.2.2.2.1) (ℓ p.1.1.1.2)))))))
      encLoopPair encBits :=
    (hαS.prod ((ComputableInPolyTime.unary_to_binary.comp hk0S).prod
      (hlightS.prod hvBits))).of_enc_eq fun _ => rfl
  have hmainCw : ComputableInPolyTime
      (fun p : (((List Bool × ℕ) × ℕ) × ℕ) × ArithEncState =>
        true :: encPair encNat (encPair encNat
            (encPair (encList (encPair encNat encBool)) encBits))
          (p.1.2, (min p.1.1.2 (ℓ p.1.1.1.2), (p.2.2.2.2,
            BitString.binaryWord
              (min (arithCodewordLen p.2.2.1 p.2.2.2.1) (ℓ p.1.1.1.2))
              (arithMidpointVal p.2.1.2 p.2.2.1 p.2.2.2.1
                (min (arithCodewordLen p.2.2.1 p.2.2.2.1) (ℓ p.1.1.1.2)))))))
      encLoopPair encBits :=
    ComputableInPolyTime.bitsCons (ComputableInPolyTime.const true) hpayload
  have hfallback : ComputableInPolyTime
      (fun p : (((List Bool × ℕ) × ℕ) × ℕ) × ArithEncState =>
        false :: p.1.1.1.1.drop (min p.1.1.2 (ℓ p.1.1.1.2)))
      encLoopPair encBits :=
    ComputableInPolyTime.bitsCons (ComputableInPolyTime.const false)
      (ComputableInPolyTime.bitsDropWithInput hxS hk0S)
  have hlenOk : ComputableInPolyTime
      (fun p : (((List Bool × ℕ) × ℕ) × ℕ) × ArithEncState =>
        decide ((true :: encPair encNat
          (encPair encNat (encPair (encList (encPair encNat encBool)) encBits))
          (p.1.2, (min p.1.1.2 (ℓ p.1.1.1.2), (p.2.2.2.2,
            BitString.binaryWord
              (min (arithCodewordLen p.2.2.1 p.2.2.2.1) (ℓ p.1.1.1.2))
              (arithMidpointVal p.2.1.2 p.2.2.1 p.2.2.2.1
                (min (arithCodewordLen p.2.2.1 p.2.2.2.1) (ℓ p.1.1.1.2))))))).length ≤
          ℓ p.1.1.1.2 + 1))
      encLoopPair encBool :=
    ComputableInPolyTime.unary_le'
      (ComputableInPolyTime.length_bits.comp hmainCw)
      (ComputableInPolyTime.unary_add' hℓS (ComputableInPolyTime.const 1))
  have hLvOk : ComputableInPolyTime
      (fun p : (((List Bool × ℕ) × ℕ) × ℕ) × ArithEncState =>
        decide (arithCodewordLen p.2.2.1 p.2.2.2.1 ≤ ℓ p.1.1.1.2))
      encLoopPair encBool :=
    ComputableInPolyTime.unary_le' hLv hℓS
  exact (hLvOk.ite_decide (hlenOk.ite_decide hmainCw hfallback) hfallback).of_enc_eq fun p => by
    dsimp only [arithSerialize]
    by_cases h1 : arithCodewordLen p.2.2.1 p.2.2.2.1 ≤ ℓ p.1.1.1.2
    · simp [h1]
    · simp [h1]

private def arithEncMap (ℓ q : ℕ → ℕ)
    (pair : (((List Bool × ℕ) × ℕ) × ℕ) × ArithEncState) (v : ℕ × ℕ) : ArithEncState :=
  arithEncStep (arithG ℓ q pair.1.1.1.2) (arithQ' ℓ q pair.1.1.1.2)
    (pair.1.1.1.1.getD pair.2.1.1 false)
    (roundToGrid (arithG ℓ q pair.1.1.1.2) (arithM ℓ q pair.1.1.1.2) pair.1.2 v.1 v.2)
    pair.2

private theorem computableInPolyTime_arithEncMap {ℓ q : ℕ → ℕ}
    (hQ' : ComputableInPolyTime (arithQ' ℓ q) encUnary encUnary)
    (hG : ComputableInPolyTime (arithG ℓ q) encUnary encNat)
    (hM : ComputableInPolyTime (arithM ℓ q) encUnary encNat) :
    ComputableInPolyTime
      (fun z : (((((List Bool × ℕ) × ℕ) × ℕ) × ArithEncState)) × (ℕ × ℕ) =>
        arithEncMap ℓ q z.1 z.2)
      (encPair (encPair (encPair (encPair (encPair encBits encUnary) encUnary) encNat)
        encArithEncState) (encPair encNat encNat))
      encArithEncState := by
  let encIn := encPair (encPair encBits encUnary) encUnary
  let encOuter := encPair encIn encNat
  let encLoopPair := encPair encOuter encArithEncState
  let encCB := encPair encLoopPair (encPair encNat encNat)
  have hC1 := ComputableInPolyTime.fst encLoopPair (encPair encNat encNat)
  have hC2 := ComputableInPolyTime.snd encLoopPair (encPair encNat encNat)
  have hL1 := (ComputableInPolyTime.fst encOuter encArithEncState).comp hC1
  have hstC := (ComputableInPolyTime.snd encOuter encArithEncState).comp hC1
  have hOut1 := (ComputableInPolyTime.fst encIn encNat).comp hL1
  have hIn1 := (ComputableInPolyTime.fst (encPair encBits encUnary) encUnary).comp hOut1
  have hxC := (ComputableInPolyTime.fst encBits encUnary).comp hIn1
  have hnC := (ComputableInPolyTime.snd encBits encUnary).comp hIn1
  have hαC := (ComputableInPolyTime.snd encIn encNat).comp hL1
  have hidxC := (ComputableInPolyTime.fst encNat encNat).comp
    ((ComputableInPolyTime.fst _ _).comp hstC)
  have hnumLtC := (ComputableInPolyTime.snd encNat encNat).comp
    ((ComputableInPolyTime.fst _ _).comp hstC)
  have hnumEqC := (ComputableInPolyTime.fst encNat _).comp
    ((ComputableInPolyTime.snd _ _).comp hstC)
  have hdenC := (ComputableInPolyTime.fst encNat _).comp
    ((ComputableInPolyTime.snd encNat _).comp ((ComputableInPolyTime.snd _ _).comp hstC))
  have hlightC := (ComputableInPolyTime.snd encNat _).comp
    ((ComputableInPolyTime.snd encNat _).comp ((ComputableInPolyTime.snd _ _).comp hstC))
  have hGC := hG.comp hnC
  have hMC := hM.comp hnC
  have hQ'C := ComputableInPolyTime.unary_to_binary.comp (hQ'.comp hnC)
  have hv1 := (ComputableInPolyTime.fst encNat encNat).comp hC2
  have hv2 := (ComputableInPolyTime.snd encNat encNat).comp hC2
  have hN0 := computableInPolyTime_roundToGrid hGC hMC hαC hv1 hv2
  have hbC : ComputableInPolyTime
      (fun z : ((((List Bool × ℕ) × ℕ) × ℕ) × ArithEncState) × (ℕ × ℕ) =>
        z.1.1.1.1.1.getD z.1.2.1.1 false)
      encCB encBool := by
    have hlt_len := ComputableInPolyTime.binary_lt' hidxC
      (ComputableInPolyTime.unary_to_binary.comp (ComputableInPolyTime.length_bits.comp hxC))
    have hidxMin : ComputableInPolyTime
        (fun z : ((((List Bool × ℕ) × ℕ) × ℕ) × ArithEncState) × (ℕ × ℕ) =>
          min z.1.2.1.1 z.1.1.1.1.1.length)
        encCB encUnary :=
      (ComputableInPolyTime.binary_min_unary'
        (ComputableInPolyTime.length_bits.comp hxC) hidxC).of_enc_eq fun z =>
          congrArg encUnary (Nat.min_comm _ _)
    exact (hlt_len.ite'
      (ComputableInPolyTime.bitsGetDWithInput hxC hidxMin false)
      (ComputableInPolyTime.const false)).of_enc_eq fun z => by
        simp only [encBool_apply]
        by_cases h : z.1.2.1.1 < z.1.1.1.1.1.length
        · simp [h, Nat.min_eq_left h.le]
        · simp [h, List.getD_eq_getElem?_getD]
  have hNb := hbC.ite' (ComputableInPolyTime.binary_sub' hGC hN0) hN0
  have hcondLight := ComputableInPolyTime.binary_le'
    (ComputableInPolyTime.binary_mul' hNb hQ'C)
    (ComputableInPolyTime.binary_mul' (ComputableInPolyTime.const 2) hGC)
  have hidx1 := ComputableInPolyTime.binary_add' hidxC (ComputableInPolyTime.const 1)
  have hbranchLight := (hidx1.prod hnumLtC).prod
    (hnumEqC.prod (hdenC.prod (ComputableInPolyTime.cons' (hidxC.prod hbC) hlightC)))
  have hbranchTrue := (hidx1.prod (ComputableInPolyTime.binary_add'
    (ComputableInPolyTime.binary_mul' hnumLtC hGC)
    (ComputableInPolyTime.binary_mul' hnumEqC hN0))).prod
    ((ComputableInPolyTime.binary_mul' hnumEqC (ComputableInPolyTime.binary_sub' hGC hN0)).prod
      ((ComputableInPolyTime.binary_mul' hdenC hGC).prod hlightC))
  have hbranchFalse := (hidx1.prod (ComputableInPolyTime.binary_mul' hnumLtC hGC)).prod
    ((ComputableInPolyTime.binary_mul' hnumEqC hN0).prod
      ((ComputableInPolyTime.binary_mul' hdenC hGC).prod hlightC))
  exact (hcondLight.ite' hbranchLight (hbC.ite' hbranchTrue hbranchFalse)).of_enc_eq fun z => by
    dsimp only [arithEncMap]
    rw [arithEncStep_eq]
    dsimp only
    by_cases h1 : (if z.1.1.1.1.1.getD z.1.2.1.1 false then
        arithG ℓ q z.1.1.1.1.2 -
          roundToGrid (arithG ℓ q z.1.1.1.1.2) (arithM ℓ q z.1.1.1.1.2) z.1.1.2 z.2.1 z.2.2
      else roundToGrid (arithG ℓ q z.1.1.1.1.2) (arithM ℓ q z.1.1.1.1.2) z.1.1.2 z.2.1 z.2.2) *
        arithQ' ℓ q z.1.1.1.1.2 ≤ 2 * arithG ℓ q z.1.1.1.1.2
    · simp
    · cases hb : z.1.1.1.1.1.getD z.1.2.1.1 false <;> simp

private theorem isPPTOn_arithEncRandStep {ℓ q : ℕ → ℕ}
    (hQ' : ComputableInPolyTime (arithQ' ℓ q) encUnary encUnary)
    (hG : ComputableInPolyTime (arithG ℓ q) encUnary encNat)
    (hM : ComputableInPolyTime (arithM ℓ q) encUnary encNat)
    {P : (List Bool × Bool) × ℕ → ProbComp (ℕ × ℕ)}
    (hP : IsPPTOn (encPair (encPair encBits encBool) encUnary) (encPair encNat encNat) P) :
    IsPPTOn
      (encPair (encPair (encPair (encPair encBits encUnary) encUnary) encNat) encArithEncState)
      encArithEncState
      (fun pair => arithEncRandStep ℓ q P pair.1.1.1.1 pair.1.1.1.2 pair.1.2 pair.2) := by
  let encIn := encPair (encPair encBits encUnary) encUnary
  let encOuter := encPair encIn encNat
  let encLoopPair := encPair encOuter encArithEncState
  have hL1 := ComputableInPolyTime.fst encOuter encArithEncState
  have hL2 := ComputableInPolyTime.snd encOuter encArithEncState
  have hidx := (ComputableInPolyTime.fst encNat encNat).comp
    ((ComputableInPolyTime.fst _ _).comp hL2)
  have hIn1 := (ComputableInPolyTime.fst (encPair encBits encUnary) encUnary).comp
    ((ComputableInPolyTime.fst encIn encNat).comp hL1)
  have hxL : ComputableInPolyTime
      (fun pair : (((List Bool × ℕ) × ℕ) × ℕ) × ArithEncState => pair.1.1.1.1)
      encLoopPair encBits := (ComputableInPolyTime.fst encBits encUnary).comp hIn1
  have hnL : ComputableInPolyTime
      (fun pair : (((List Bool × ℕ) × ℕ) × ℕ) × ArithEncState => pair.1.1.1.2)
      encLoopPair encUnary := (ComputableInPolyTime.snd encBits encUnary).comp hIn1
  have hidxU : ComputableInPolyTime
      (fun pair : (((List Bool × ℕ) × ℕ) × ℕ) × ArithEncState =>
        min pair.2.1.1 pair.1.1.1.1.length)
      encLoopPair encUnary :=
    (ComputableInPolyTime.binary_min_unary'
      (ComputableInPolyTime.length_bits.comp hxL) hidx).of_enc_eq fun pair =>
        congrArg encUnary (Nat.min_comm _ _)
  have hpref : ComputableInPolyTime
      (fun pair : (((List Bool × ℕ) × ℕ) × ℕ) × ArithEncState =>
        pair.1.1.1.1.take pair.2.1.1)
      encLoopPair encBits :=
    (ComputableInPolyTime.bitsTakeWithInput hxL hidxU).of_enc_eq fun pair => by
      simp only [encBits_apply]
      rcases le_total pair.2.1.1 pair.1.1.1.1.length with h | h
      · rw [Nat.min_eq_left h]
      · rw [Nat.min_eq_right h, List.take_of_length_le h, List.take_length]
  have hPcall := hP.preprocess
    (prepare := fun pair : (((List Bool × ℕ) × ℕ) × ℕ) × ArithEncState =>
      ((pair.1.1.1.1.take pair.2.1.1, false), pair.1.1.1.2))
    ((hpref.prod (ComputableInPolyTime.const false)).prod hnL)
  have hstep := hPcall.map_with (f := arithEncMap ℓ q)
    (computableInPolyTime_arithEncMap hQ' hG hM)
  exact hstep.congr fun pair => by
    dsimp only [arithEncRandStep, arithEncMap]
    rfl

/-- `arithEnc` is uniformly strict PPT. -/
theorem isPPTOn_arithEnc {ℓ q : ℕ → ℕ}
    (hℓ : ComputableInPolyTime ℓ encUnary encUnary)
    (hq : ComputableInPolyTime q encUnary encUnary)
    {P : (List Bool × Bool) × ℕ → ProbComp (ℕ × ℕ)}
    (hP : IsPPTOn (encPair (encPair encBits encBool) encUnary) (encPair encNat encNat) P) :
    IsPPTOn (encPair (encPair encBits encUnary) encUnary) encBits (arithEnc ℓ q P) := by
  obtain ⟨hL, hQ', hG, hW, hM⟩ := computableInPolyTime_arithParams hℓ hq
  let encIn := encPair (encPair encBits encUnary) encUnary
  let encOuter := encPair encIn encNat
  have hn_in : ComputableInPolyTime (fun p : (List Bool × ℕ) × ℕ => p.1.2) encIn encUnary :=
    (ComputableInPolyTime.snd encBits encUnary).comp (ComputableInPolyTime.fst _ encUnary)
  have hk_in : ComputableInPolyTime (fun p : (List Bool × ℕ) × ℕ => p.2) encIn encUnary :=
    ComputableInPolyTime.snd _ encUnary
  have hsampleα : IsPPTOn encIn encNat
      (fun p => ProbComp.sampleBinaryNat (arithW ℓ q p.1.2)) :=
    ComputableInPolyTime.sampleBinaryNat (hW.comp hn_in)
  have hout := ComputableInPolyTime.fst encIn encNat
  have hn_out : ComputableInPolyTime (fun q : ((List Bool × ℕ) × ℕ) × ℕ => q.1.1.2)
      encOuter encUnary := hn_in.comp hout
  have hk_out : ComputableInPolyTime (fun q : ((List Bool × ℕ) × ℕ) × ℕ => q.1.2)
      encOuter encUnary := hk_in.comp hout
  have hℓ_out : ComputableInPolyTime (fun q : ((List Bool × ℕ) × ℕ) × ℕ => ℓ q.1.1.2)
      encOuter encUnary := hℓ.comp hn_out
  have hk0_out : ComputableInPolyTime (fun q : ((List Bool × ℕ) × ℕ) × ℕ => min q.1.2 (ℓ q.1.1.2))
      encOuter encUnary :=
    ((ComputableInPolyTime.unary_le' hk_out hℓ_out).ite_decide hk_out hℓ_out).of_enc_eq
      fun q => by simp only [Nat.min_def]
  have hcount : ComputableInPolyTime
      (fun q : ((List Bool × ℕ) × ℕ) × ℕ => ℓ q.1.1.2 - min q.1.2 (ℓ q.1.1.2))
      encOuter encUnary :=
    ComputableInPolyTime.unary_sub.comp (hℓ_out.prod hk0_out)
  have hinit : ComputableInPolyTime
      (fun q : ((List Bool × ℕ) × ℕ) × ℕ =>
        (((min q.1.2 (ℓ q.1.1.2), 0), (1, (1, ([] : List (ℕ × Bool))))) : ArithEncState))
      encOuter encArithEncState :=
    ((ComputableInPolyTime.unary_to_binary.comp hk0_out).prod (ComputableInPolyTime.const 0)).prod
      ((ComputableInPolyTime.const 1).prod
        ((ComputableInPolyTime.const 1).prod (ComputableInPolyTime.const [])))
  have hstep_ppt := isPPTOn_arithEncRandStep hQ' hG hM hP
  let inv : (((List Bool × ℕ) × ℕ) × ℕ) → ℕ → ArithEncState → Prop := fun a i st =>
    let G := arithG ℓ q a.1.1.2
    let k₀ := min a.1.2 (ℓ a.1.1.2)
    st.1.1 = k₀ + i ∧
    st.1.2 + st.2.1 ≤ st.2.2.1 ∧
    st.2.2.1 ≤ G ^ i ∧
    st.2.2.2.length ≤ i ∧
    ∀ p ∈ st.2.2.2, p.1 ≤ k₀ + i
  have hinv_base : ∀ a, inv a 0 ((min a.1.2 (ℓ a.1.1.2), 0), (1, (1, []))) := by
    intro a; simp [inv]
  have hinv_pres : ∀ a i st, i < ℓ a.1.1.2 - min a.1.2 (ℓ a.1.1.2) → inv a i st →
      ∀ next ∈ (ProbComp.eval (arithEncRandStep ℓ q P a.1.1.1 a.1.1.2 a.2 st)).support,
        inv a (i + 1) next := by
    intro a i st _ ⟨hidx, hsum, hden, hllen, hmem⟩ next hnext
    simp only [arithEncRandStep, ProbComp.eval_map, PMF.mem_support_map_iff] at hnext
    rcases hnext with ⟨v, _, rfl⟩
    set G := arithG ℓ q a.1.1.2
    set N0 := roundToGrid G (arithM ℓ q a.1.1.2) a.2 v.1 v.2
    have hN0 : N0 ≤ G := roundToGrid_le _ _ _ _ _
    have hG_pos : 0 < G := arithG_pos ℓ q a.1.1.2
    rw [arithEncStep_eq]
    dsimp only [inv] at hidx hsum hden hllen hmem ⊢
    cases hb : a.1.1.1.getD st.1.1 false <;> simp only [Bool.false_eq_true, ↓reduceIte]
    · split_ifs with hlight
      · dsimp only
        refine ⟨by omega, hsum, ?_, by simp; omega, ?_⟩
        · calc st.2.2.1 ≤ G ^ i := hden
            _ ≤ G ^ i * G := Nat.le_mul_of_pos_right _ hG_pos
            _ = G ^ (i + 1) := by rw [pow_succ]
        · intro p hp
          rcases List.mem_cons.mp hp with rfl | hp'
          · omega
          · have := hmem p hp'; omega
      · dsimp only
        refine ⟨by omega, ?_, ?_, by omega, fun p hp => by have := hmem p hp; omega⟩
        · calc st.1.2 * G + st.2.1 * N0 ≤ st.1.2 * G + st.2.1 * G :=
                Nat.add_le_add_left (Nat.mul_le_mul_left _ hN0) _
            _ = (st.1.2 + st.2.1) * G := by ring
            _ ≤ st.2.2.1 * G := Nat.mul_le_mul_right G hsum
        · rw [pow_succ]; exact Nat.mul_le_mul_right G hden
    · split_ifs with hlight
      · dsimp only
        refine ⟨by omega, hsum, ?_, by simp; omega, ?_⟩
        · calc st.2.2.1 ≤ G ^ i := hden
            _ ≤ G ^ i * G := Nat.le_mul_of_pos_right _ hG_pos
            _ = G ^ (i + 1) := by rw [pow_succ]
        · intro p hp
          rcases List.mem_cons.mp hp with rfl | hp'
          · omega
          · have := hmem p hp'; omega
      · dsimp only
        refine ⟨by omega, ?_, ?_, by omega, fun p hp => by have := hmem p hp; omega⟩
        · have hsub : st.2.1 * N0 + st.2.1 * (G - N0) = st.2.1 * G := by
            rw [← Nat.mul_add, Nat.add_sub_of_le hN0]
          calc st.1.2 * G + st.2.1 * N0 + st.2.1 * (G - N0)
              = (st.1.2 + st.2.1) * G := by rw [add_assoc, hsub, ← Nat.add_mul]
            _ ≤ st.2.2.1 * G := Nat.mul_le_mul_right G hsum
        · rw [pow_succ]; exact Nat.mul_le_mul_right G hden
  have hℓ_pb : PolyBounded (fun a : ((List Bool × ℕ) × ℕ) × ℕ => (encOuter a).length)
      (fun a => ℓ a.1.1.2) := hℓ_out.polyBounded
  have hGsz_pb : PolyBounded (fun a : ((List Bool × ℕ) × ℕ) × ℕ => (encOuter a).length)
      (fun a => (arithG ℓ q a.1.1.2).size) :=
    (ComputableInPolyTime.binary_size.comp (hG.comp hn_out)).polyBounded
  let sz : (((List Bool × ℕ) × ℕ) × ℕ) → ℕ := fun a =>
    100 * (ℓ a.1.1.2 + 1) * ((arithG ℓ q a.1.1.2).size + ℓ a.1.1.2 + 2) + 50
  have hsz_pb : PolyBounded (fun a : ((List Bool × ℕ) × ℕ) × ℕ => (encOuter a).length) sz :=
    ((PolyBounded.const 100).mul (hℓ_pb.add (.const 1)) |>.mul
      (hGsz_pb.add hℓ_pb |>.add (.const 2))).add (.const 50)
  have hloop := (IsPPTOn.iterateWith_spec (input := encOuter) (stateEncoding := encArithEncState)
    hcount hinit hstep_ppt inv hinv_base hinv_pres hsz_pb fun a i st hi ⟨hidx, hsum, hden, hllen,
      hmem⟩ => by
      have hi_le : i ≤ ℓ a.1.1.2 := by omega
      have hidx_le : st.1.1 ≤ ℓ a.1.1.2 := by omega
      have hidx_len : (encNat st.1.1).length ≤ ℓ a.1.1.2 := by
        simpa only [encNat_apply, Nat.size_eq_bits_len] using
          (Nat.size_le_size hidx_le).trans (Nat.size_le_self _)
      have hGpow : (encNat (arithG ℓ q a.1.1.2 ^ i)).length ≤
          ℓ a.1.1.2 * (arithG ℓ q a.1.1.2).size + 1 :=
        (length_encNat_pow_le _ _).trans (Nat.add_le_add_right (Nat.mul_le_mul_right _ hi_le) 1)
      have hden_len : (encNat st.2.2.1).length ≤ ℓ a.1.1.2 * (arithG ℓ q a.1.1.2).size + 1 :=
        (length_encNat_le_of_le hden).trans hGpow
      have hlt_len : (encNat st.1.2).length ≤ ℓ a.1.1.2 * (arithG ℓ q a.1.1.2).size + 1 :=
        (length_encNat_le_of_le (by omega : st.1.2 ≤ st.2.2.1)).trans hden_len
      have heq_len : (encNat st.2.1).length ≤ ℓ a.1.1.2 * (arithG ℓ q a.1.1.2).size + 1 :=
        (length_encNat_le_of_le (by omega : st.2.1 ≤ st.2.2.1)).trans hden_len
      have hlist_len : (encList (encPair encNat encBool) st.2.2.2).length ≤
          ℓ a.1.1.2 * (4 * (ℓ a.1.1.2).size + 5) :=
        (length_encList_natBool_le st.2.2.2 (ℓ a.1.1.2) (fun r hr => by
          have := hmem r hr; omega)).trans
          (Nat.mul_le_mul_right _ (hllen.trans hi_le))
      have hlsz : (ℓ a.1.1.2).size ≤ ℓ a.1.1.2 := Nat.size_le_self _
      have hlist_len' : (encList (encPair encNat encBool) st.2.2.2).length ≤
          4 * ℓ a.1.1.2 ^ 2 + 5 * ℓ a.1.1.2 := by
        calc (encList (encPair encNat encBool) st.2.2.2).length
            ≤ ℓ a.1.1.2 * (4 * (ℓ a.1.1.2).size + 5) := hlist_len
          _ ≤ ℓ a.1.1.2 * (4 * ℓ a.1.1.2 + 5) := Nat.mul_le_mul_left _ (by omega)
          _ = 4 * ℓ a.1.1.2 ^ 2 + 5 * ℓ a.1.1.2 := by ring
      simp only [encArithEncState, length_encPair, sz]
      nlinarith).1
  have hbody' := hloop.map_with (f := fun a st => arithSerialize ℓ a.1.1.1 a.1.1.2 a.1.2 a.2 st)
    (computableInPolyTime_arithSerialize hℓ)
  have hfull := hsampleα.bind_with
    (second := fun p α => (fun st => arithSerialize ℓ p.1.1 p.1.2 p.2 α st) <$>
      OracleComp.iterate (ℓ p.1.2 - min p.2 (ℓ p.1.2))
        (arithEncRandStep ℓ q P p.1.1 p.1.2 α) ((min p.2 (ℓ p.1.2), 0), (1, (1, []))))
    hbody'
  exact hfull.congr fun p => by simp only [arithEnc, bind_pure_comp]

private def arithDecNoneStep (ℓ q : ℕ → ℕ)
    (pair : ((ℕ × (ℕ × List Bool)) × (ℕ × ℕ)) × ArithDecState) (v : ℕ × ℕ) : ArithDecState :=
  let G := arithG ℓ q pair.1.1.1
  let N0 := roundToGrid G (arithM ℓ q pair.1.1.1) pair.1.1.2.1 v.1 v.2
  if (pair.2.1.2 * G + pair.2.2.1 * N0) * pair.1.2.2 ≤
      pair.1.2.1 * (pair.2.2.2.1 * G) then
    ((pair.2.1.1 + 1, pair.2.1.2 * G + pair.2.2.1 * N0),
      (pair.2.2.1 * (G - N0), (pair.2.2.2.1 * G, pair.2.2.2.2 ++ [true])))
  else
    ((pair.2.1.1 + 1, pair.2.1.2 * G),
      (pair.2.2.1 * N0, (pair.2.2.2.1 * G, pair.2.2.2.2 ++ [false])))

private theorem computableInPolyTime_arithDecNoneMap {ℓ q : ℕ → ℕ}
    (hG : ComputableInPolyTime (arithG ℓ q) encUnary encNat)
    (hM : ComputableInPolyTime (arithM ℓ q) encUnary encNat) :
    ComputableInPolyTime
      (fun z : (((ℕ × (ℕ × List Bool)) × (ℕ × ℕ)) × ArithDecState) × (ℕ × ℕ) =>
        arithDecNoneStep ℓ q z.1 z.2)
      (encPair
        (encPair (encPair (encPair encUnary (encPair encNat encBits)) (encPair encNat encNat))
          encArithDecState)
        (encPair encNat encNat))
      encArithDecState := by
  let encParam := encPair (encPair encUnary (encPair encNat encBits)) (encPair encNat encNat)
  let encStepIn := encPair encParam encArithDecState
  let encCB := encPair encStepIn (encPair encNat encNat)
  have hC1 := ComputableInPolyTime.fst encStepIn (encPair encNat encNat)
  have hC2 := ComputableInPolyTime.snd encStepIn (encPair encNat encNat)
  have hP0 := (ComputableInPolyTime.fst encParam encArithDecState).comp hC1
  have hL2 := (ComputableInPolyTime.snd encParam encArithDecState).comp hC1
  have hnC : ComputableInPolyTime
      (fun z : (((ℕ × (ℕ × List Bool)) × (ℕ × ℕ)) × ArithDecState) × (ℕ × ℕ) => z.1.1.1.1)
      encCB encUnary :=
    (ComputableInPolyTime.fst encUnary (encPair encNat encBits)).comp
      ((ComputableInPolyTime.fst (encPair encUnary (encPair encNat encBits))
        (encPair encNat encNat)).comp hP0)
  have hαC : ComputableInPolyTime
      (fun z : (((ℕ × (ℕ × List Bool)) × (ℕ × ℕ)) × ArithDecState) × (ℕ × ℕ) => z.1.1.1.2.1)
      encCB encNat :=
    (ComputableInPolyTime.fst encNat encBits).comp
      ((ComputableInPolyTime.snd encUnary (encPair encNat encBits)).comp
        ((ComputableInPolyTime.fst (encPair encUnary (encPair encNat encBits))
          (encPair encNat encNat)).comp hP0))
  have hvValC : ComputableInPolyTime
      (fun z : (((ℕ × (ℕ × List Bool)) × (ℕ × ℕ)) × ArithDecState) × (ℕ × ℕ) => z.1.1.2.1)
      encCB encNat :=
    (ComputableInPolyTime.fst encNat encNat).comp
      ((ComputableInPolyTime.snd (encPair encUnary (encPair encNat encBits))
        (encPair encNat encNat)).comp hP0)
  have hpowVC : ComputableInPolyTime
      (fun z : (((ℕ × (ℕ × List Bool)) × (ℕ × ℕ)) × ArithDecState) × (ℕ × ℕ) => z.1.1.2.2)
      encCB encNat :=
    (ComputableInPolyTime.snd encNat encNat).comp
      ((ComputableInPolyTime.snd (encPair encUnary (encPair encNat encBits))
        (encPair encNat encNat)).comp hP0)
  have hidxC := (ComputableInPolyTime.fst encNat encNat).comp
    ((ComputableInPolyTime.fst _ _).comp hL2)
  have hidx1C := ComputableInPolyTime.binary_add' hidxC (ComputableInPolyTime.const 1)
  have hnumLtC := (ComputableInPolyTime.snd encNat encNat).comp
    ((ComputableInPolyTime.fst _ _).comp hL2)
  have hnumEqC := (ComputableInPolyTime.fst encNat _).comp
    ((ComputableInPolyTime.snd _ _).comp hL2)
  have hdenC := (ComputableInPolyTime.fst encNat _).comp
    ((ComputableInPolyTime.snd encNat _).comp ((ComputableInPolyTime.snd _ _).comp hL2))
  have haccC := (ComputableInPolyTime.snd encNat _).comp
    ((ComputableInPolyTime.snd encNat _).comp ((ComputableInPolyTime.snd _ _).comp hL2))
  have hGC := hG.comp hnC
  have hMC := hM.comp hnC
  have hN0 := computableInPolyTime_roundToGrid hGC hMC hαC
    ((ComputableInPolyTime.fst encNat encNat).comp hC2)
    ((ComputableInPolyTime.snd encNat encNat).comp hC2)
  have hmid := ComputableInPolyTime.binary_add'
    (ComputableInPolyTime.binary_mul' hnumLtC hGC)
    (ComputableInPolyTime.binary_mul' hnumEqC hN0)
  have hdenG := ComputableInPolyTime.binary_mul' hdenC hGC
  have hcmp := ComputableInPolyTime.binary_le'
    (ComputableInPolyTime.binary_mul' hmid hpowVC)
    (ComputableInPolyTime.binary_mul' hvValC hdenG)
  have hT := (hidx1C.prod hmid).prod
    ((ComputableInPolyTime.binary_mul' hnumEqC
        (ComputableInPolyTime.binary_sub' hGC hN0)).prod
      (hdenG.prod
        (ComputableInPolyTime.bitsAppend haccC (ComputableInPolyTime.const [true]))))
  have hF := (hidx1C.prod (ComputableInPolyTime.binary_mul' hnumLtC hGC)).prod
    ((ComputableInPolyTime.binary_mul' hnumEqC hN0).prod
      (hdenG.prod
        (ComputableInPolyTime.bitsAppend haccC (ComputableInPolyTime.const [false]))))
  exact (hcmp.ite_decide hT hF).of_enc_eq fun _ => rfl

private theorem isPPTOn_arithDecRandStep {ℓ q : ℕ → ℕ}
    (hG : ComputableInPolyTime (arithG ℓ q) encUnary encNat)
    (hM : ComputableInPolyTime (arithM ℓ q) encUnary encNat)
    {P : (List Bool × Bool) × ℕ → ProbComp (ℕ × ℕ)}
    (hP : IsPPTOn (encPair (encPair encBits encBool) encUnary) (encPair encNat encNat) P) :
    IsPPTOn
      (encPair (encPair (encPair encUnary (encPair encNat encBits)) (encPair encNat encNat))
        encArithDecState)
      encArithDecState
      (fun pair =>
        arithDecRandStep ℓ q P
          pair.1.1.1 pair.1.1.2.1 pair.1.1.2.2 pair.1.2.1 pair.1.2.2 pair.2) := by
  let encParam := encPair (encPair encUnary (encPair encNat encBits)) (encPair encNat encNat)
  let encStepIn := encPair encParam encArithDecState
  have hP0 := ComputableInPolyTime.fst encParam encArithDecState
  have hL2 := ComputableInPolyTime.snd encParam encArithDecState
  have hn := (ComputableInPolyTime.fst encUnary (encPair encNat encBits)).comp
    ((ComputableInPolyTime.fst (encPair encUnary (encPair encNat encBits))
      (encPair encNat encNat)).comp hP0)
  have hlight := (ComputableInPolyTime.snd encNat encBits).comp
    ((ComputableInPolyTime.snd encUnary (encPair encNat encBits)).comp
      ((ComputableInPolyTime.fst (encPair encUnary (encPair encNat encBits))
        (encPair encNat encNat)).comp hP0))
  have hidx := (ComputableInPolyTime.fst encNat encNat).comp
    ((ComputableInPolyTime.fst _ _).comp hL2)
  have hnumLt := (ComputableInPolyTime.snd encNat encNat).comp
    ((ComputableInPolyTime.fst _ _).comp hL2)
  have hnumEq := (ComputableInPolyTime.fst encNat _).comp
    ((ComputableInPolyTime.snd _ _).comp hL2)
  have hden := (ComputableInPolyTime.fst encNat _).comp
    ((ComputableInPolyTime.snd encNat _).comp ((ComputableInPolyTime.snd _ _).comp hL2))
  have hacc := (ComputableInPolyTime.snd encNat _).comp
    ((ComputableInPolyTime.snd encNat _).comp ((ComputableInPolyTime.snd _ _).comp hL2))
  have hlookup : ComputableInPolyTime
      (fun pair : ((ℕ × (ℕ × List Bool)) × (ℕ × ℕ)) × ArithDecState =>
        findInEncodedLight pair.1.1.2.2 pair.2.1.1)
      encStepIn (encOption encBool) :=
    computableInPolyTime_findInEncodedLight.comp (hlight.prod hidx)
  have hidx1 := ComputableInPolyTime.binary_add' hidx (ComputableInPolyTime.const 1)
  have hbit := ComputableInPolyTime.optionGetDWithInput hlookup (ComputableInPolyTime.const false)
  have hsomeBranch :=
    ((hidx1.prod hnumLt).prod (hnumEq.prod (hden.prod
      (ComputableInPolyTime.bitsAppend hacc
        (ComputableInPolyTime.bitsCons hbit (ComputableInPolyTime.const [])))))).isPPTOn
  have hPcall :=
    hP.preprocess (prepare := fun pair : ((ℕ × (ℕ × List Bool)) × (ℕ × ℕ)) × ArithDecState =>
      ((pair.2.2.2.2, false), pair.1.1.1))
      ((hacc.prod (ComputableInPolyTime.const false)).prod hn)
  have hnoneBranch := hPcall.map_with (f := arithDecNoneStep ℓ q)
    (computableInPolyTime_arithDecNoneMap hG hM)
  have hcond := IsPPTOn.cond (ComputableInPolyTime.optionIsSome hlookup) hsomeBranch hnoneBranch
  refine hcond.congr fun pair => ?_
  dsimp only [arithDecRandStep, arithDecNoneStep]
  cases h : findInEncodedLight pair.1.1.2.2 pair.2.1.1 with
  | some b => simp only [Option.isSome_some, ↓reduceIte, Option.getD_some]; rfl
  | none => simp only [Option.isSome_none, Bool.false_eq_true, ↓reduceIte]; rfl

private def arithDecAlpha (cw : List Bool) : ℕ :=
  BitString.binaryValue (unframe cw.tail).reverse

private def arithDecK0 (ℓ : ℕ → ℕ) (n : ℕ) (cw : List Bool) : ℕ :=
  min (BitString.binaryValue (unframe (dropFrame cw.tail)).reverse) (ℓ n)

private def arithDecLight (cw : List Bool) : List Bool :=
  unframe (dropFrame (dropFrame cw.tail))

private def arithDecVVal (ℓ : ℕ → ℕ) (n : ℕ) (cw : List Bool) : ℕ :=
  let vBits := dropFrame (dropFrame (dropFrame cw.tail))
  BitString.binaryValue (vBits.take (min vBits.length (ℓ n)))

private def arithDecPowV (ℓ : ℕ → ℕ) (n : ℕ) (cw : List Bool) : ℕ :=
  2 ^ min (dropFrame (dropFrame (dropFrame cw.tail))).length (ℓ n)

private theorem computableInPolyTime_arithDecUnpack {ℓ : ℕ → ℕ}
    (hℓ : ComputableInPolyTime ℓ encUnary encUnary) :
    let encIn := encPair (encPair encUnary encBits) encBits
    ComputableInPolyTime (fun p : (ℕ × List Bool) × List Bool => arithDecAlpha p.1.2) encIn encNat ∧
    ComputableInPolyTime (fun p : (ℕ × List Bool) × List Bool => arithDecK0 ℓ p.1.1 p.1.2)
      encIn encUnary ∧
    ComputableInPolyTime (fun p : (ℕ × List Bool) × List Bool => arithDecLight p.1.2)
      encIn encBits ∧
    ComputableInPolyTime (fun p : (ℕ × List Bool) × List Bool => arithDecVVal ℓ p.1.1 p.1.2)
      encIn encNat ∧
    ComputableInPolyTime (fun p : (ℕ × List Bool) × List Bool => arithDecPowV ℓ p.1.1 p.1.2)
      encIn encNat := by
  let encIn := encPair (encPair encUnary encBits) encBits
  have hn_in : ComputableInPolyTime (fun p : (ℕ × List Bool) × List Bool => p.1.1) encIn encUnary :=
    (ComputableInPolyTime.fst encUnary encBits).comp (ComputableInPolyTime.fst _ encBits)
  have hcw_in : ComputableInPolyTime (fun p : (ℕ × List Bool) × List Bool => p.1.2) encIn encBits :=
    (ComputableInPolyTime.snd encUnary encBits).comp (ComputableInPolyTime.fst _ encBits)
  have hℓ_in : ComputableInPolyTime (fun p : (ℕ × List Bool) × List Bool => ℓ p.1.1)
      encIn encUnary := hℓ.comp hn_in
  have htail_in : ComputableInPolyTime (fun p : (ℕ × List Bool) × List Bool => p.1.2.tail)
      encIn encBits :=
    (ComputableInPolyTime.tail (encA := encBool) (encL := encBits)).comp hcw_in
  have hα_in : ComputableInPolyTime
      (fun p : (ℕ × List Bool) × List Bool => arithDecAlpha p.1.2) encIn encNat :=
    ComputableInPolyTime.bitsBinaryValue.comp
      (ComputableInPolyTime.bitsReverse.comp (ComputableInPolyTime.unframe.comp htail_in))
  have hk_raw : ComputableInPolyTime
      (fun p : (ℕ × List Bool) × List Bool =>
        BitString.binaryValue (unframe (dropFrame p.1.2.tail)).reverse) encIn encNat :=
    ComputableInPolyTime.bitsBinaryValue.comp
      (ComputableInPolyTime.bitsReverse.comp
        (ComputableInPolyTime.unframe.comp (ComputableInPolyTime.dropFrame.comp htail_in)))
  have hk0_in : ComputableInPolyTime
      (fun p : (ℕ × List Bool) × List Bool => arithDecK0 ℓ p.1.1 p.1.2) encIn encUnary :=
    (ComputableInPolyTime.binary_min_unary' hℓ_in hk_raw).of_enc_eq fun p =>
      congrArg encUnary (Nat.min_comm _ _)
  have hlight_in : ComputableInPolyTime
      (fun p : (ℕ × List Bool) × List Bool => arithDecLight p.1.2) encIn encBits :=
    ComputableInPolyTime.unframe.comp
      (ComputableInPolyTime.dropFrame.comp (ComputableInPolyTime.dropFrame.comp htail_in))
  have hvBits_in : ComputableInPolyTime
      (fun p : (ℕ × List Bool) × List Bool => dropFrame (dropFrame (dropFrame p.1.2.tail)))
      encIn encBits :=
    ComputableInPolyTime.dropFrame.comp
      (ComputableInPolyTime.dropFrame.comp (ComputableInPolyTime.dropFrame.comp htail_in))
  have hLv_in : ComputableInPolyTime
      (fun p : (ℕ × List Bool) × List Bool =>
        min (dropFrame (dropFrame (dropFrame p.1.2.tail))).length (ℓ p.1.1))
      encIn encUnary :=
    ((ComputableInPolyTime.unary_le'
      (ComputableInPolyTime.length_bits.comp hvBits_in) hℓ_in).ite_decide
      (ComputableInPolyTime.length_bits.comp hvBits_in) hℓ_in).of_enc_eq fun p => by
      simp only [Function.comp_apply, Nat.min_def]
  have hvVal_in : ComputableInPolyTime
      (fun p : (ℕ × List Bool) × List Bool => arithDecVVal ℓ p.1.1 p.1.2) encIn encNat :=
    ComputableInPolyTime.bitsBinaryValue.comp
      (ComputableInPolyTime.bitsTakeWithInput hvBits_in hLv_in)
  have hpowV_in : ComputableInPolyTime
      (fun p : (ℕ × List Bool) × List Bool => arithDecPowV ℓ p.1.1 p.1.2) encIn encNat :=
    ComputableInPolyTime.binary_two_pow.comp hLv_in
  exact ⟨hα_in, hk0_in, hlight_in, hvVal_in, hpowV_in⟩

/-- `arithDec` is uniformly strict PPT. -/
theorem isPPTOn_arithDec {ℓ q : ℕ → ℕ}
    (hℓ : ComputableInPolyTime ℓ encUnary encUnary)
    (hq : ComputableInPolyTime q encUnary encUnary)
    {P : (List Bool × Bool) × ℕ → ProbComp (ℕ × ℕ)}
    (hP : IsPPTOn (encPair (encPair encBits encBool) encUnary) (encPair encNat encNat) P) :
    IsPPTOn (encPair (encPair encUnary encBits) encBits) encBits (arithDec ℓ q P) := by
  obtain ⟨_, _, hG, _, hM⟩ := computableInPolyTime_arithParams hℓ hq
  obtain ⟨hα_in, hk0_in, hlightBits_in, hvVal_in, hpowV_in⟩ :=
    computableInPolyTime_arithDecUnpack hℓ
  let encIn := encPair (encPair encUnary encBits) encBits
  have hn_in : ComputableInPolyTime (fun p : (ℕ × List Bool) × List Bool => p.1.1) encIn encUnary :=
    (ComputableInPolyTime.fst encUnary encBits).comp (ComputableInPolyTime.fst _ encBits)
  have hcw_in : ComputableInPolyTime (fun p : (ℕ × List Bool) × List Bool => p.1.2) encIn encBits :=
    (ComputableInPolyTime.snd encUnary encBits).comp (ComputableInPolyTime.fst _ encBits)
  have hy_in : ComputableInPolyTime (fun p : (ℕ × List Bool) × List Bool => p.2) encIn encBits :=
    ComputableInPolyTime.snd _ encBits
  have hℓ_in : ComputableInPolyTime (fun p : (ℕ × List Bool) × List Bool => ℓ p.1.1)
      encIn encUnary := hℓ.comp hn_in
  have htail_in : ComputableInPolyTime (fun p : (ℕ × List Bool) × List Bool => p.1.2.tail)
      encIn encBits :=
    (ComputableInPolyTime.tail (encA := encBool) (encL := encBits)).comp hcw_in
  have hhead_false : ComputableInPolyTime
      (fun p : (ℕ × List Bool) × List Bool => p.1.2.headD false == false) encIn encBool :=
    ComputableInPolyTime.beq
      ((ComputableInPolyTime.headD (encA := encBool) (encL := encBits) false).comp hcw_in)
      (ComputableInPolyTime.const false)
  have hcount : ComputableInPolyTime
      (fun p : (ℕ × List Bool) × List Bool => ℓ p.1.1 - arithDecK0 ℓ p.1.1 p.1.2)
      encIn encUnary :=
    ComputableInPolyTime.unary_sub.comp (hℓ_in.prod hk0_in)
  have hinit : ComputableInPolyTime
      (fun p : (ℕ × List Bool) × List Bool =>
        (((arithDecK0 ℓ p.1.1 p.1.2, 0), (1, (1, p.2))) : ArithDecState))
      encIn encArithDecState :=
    ((ComputableInPolyTime.unary_to_binary.comp hk0_in).prod (ComputableInPolyTime.const 0)).prod
      ((ComputableInPolyTime.const 1).prod ((ComputableInPolyTime.const 1).prod hy_in))
  let encParam := encPair
    (encPair (encPair encUnary (encPair encNat encBits)) (encPair encNat encNat))
    encArithDecState
  let encLoopPair := encPair encIn encArithDecState
  have hL1 : ComputableInPolyTime
      (fun pair : ((ℕ × List Bool) × List Bool) × ArithDecState => pair.1)
      encLoopPair encIn := ComputableInPolyTime.fst encIn encArithDecState
  have hL2 : ComputableInPolyTime
      (fun pair : ((ℕ × List Bool) × List Bool) × ArithDecState => pair.2)
      encLoopPair encArithDecState := ComputableInPolyTime.snd encIn encArithDecState
  have hprep : ComputableInPolyTime
      (fun pair : ((ℕ × List Bool) × List Bool) × ArithDecState =>
        (((pair.1.1.1, (arithDecAlpha pair.1.1.2, arithDecLight pair.1.1.2)),
          (arithDecVVal ℓ pair.1.1.1 pair.1.1.2, arithDecPowV ℓ pair.1.1.1 pair.1.1.2)),
          pair.2))
      encLoopPair encParam :=
    (((((hn_in.comp hL1).prod ((hα_in.comp hL1).prod (hlightBits_in.comp hL1))).prod
      ((hvVal_in.comp hL1).prod (hpowV_in.comp hL1))).prod hL2)).of_enc_eq fun _ => rfl
  have hstep_ppt : IsPPTOn encLoopPair encArithDecState
      (fun pair =>
        arithDecRandStep ℓ q P pair.1.1.1 (arithDecAlpha pair.1.1.2)
          (arithDecLight pair.1.1.2) (arithDecVVal ℓ pair.1.1.1 pair.1.1.2)
          (arithDecPowV ℓ pair.1.1.1 pair.1.1.2) pair.2) :=
    ((isPPTOn_arithDecRandStep hG hM hP).preprocess hprep).congr fun _ => rfl
  let decInv : ((ℕ × List Bool) × List Bool) → ℕ → ArithDecState → Prop := fun a i st =>
    st.1.1 = arithDecK0 ℓ a.1.1 a.1.2 + i ∧
    st.1.2 + st.2.1 ≤ st.2.2.1 ∧
    st.2.2.1 ≤ arithG ℓ q a.1.1 ^ i ∧
    st.2.2.2.length ≤ a.2.length + i
  have hdec_base : ∀ a, decInv a 0 ((arithDecK0 ℓ a.1.1 a.1.2, 0), (1, (1, a.2))) :=
    fun a => by simp [decInv]
  have hdec_pres : ∀ a i st,
      i < ℓ a.1.1 - arithDecK0 ℓ a.1.1 a.1.2 → decInv a i st →
      ∀ next ∈ (ProbComp.eval (arithDecRandStep ℓ q P a.1.1 (arithDecAlpha a.1.2)
        (arithDecLight a.1.2) (arithDecVVal ℓ a.1.1 a.1.2)
        (arithDecPowV ℓ a.1.1 a.1.2) st)).support,
        decInv a (i + 1) next := by
    intro a i st _ ⟨hidx, hsum, hden, halen⟩ next hnext
    dsimp only [arithDecRandStep] at hnext
    cases h : findInEncodedLight (arithDecLight a.1.2) st.1.1 with
    | some b =>
      simp only [h, ProbComp.eval_pure, PMF.mem_support_pure_iff] at hnext
      subst hnext
      dsimp only [decInv] at hidx hsum hden halen ⊢
      refine ⟨by omega, hsum, ?_, by simp; omega⟩
      calc st.2.2.1 ≤ arithG ℓ q a.1.1 ^ i := hden
        _ ≤ arithG ℓ q a.1.1 ^ i * arithG ℓ q a.1.1 :=
            Nat.le_mul_of_pos_right _ (arithG_pos ℓ q a.1.1)
        _ = arithG ℓ q a.1.1 ^ (i + 1) := by rw [pow_succ]
    | none =>
      simp only [h, ProbComp.eval_map, PMF.mem_support_map_iff] at hnext
      rcases hnext with ⟨v, _, rfl⟩
      set G := arithG ℓ q a.1.1
      set N0 := roundToGrid G (arithM ℓ q a.1.1) (arithDecAlpha a.1.2) v.1 v.2
      have hN0 : N0 ≤ G := roundToGrid_le _ _ _ _ _
      dsimp only [decInv] at hidx hsum hden halen ⊢
      split_ifs
      · dsimp only
        refine ⟨by omega, ?_, ?_, by simp; omega⟩
        · have hsub : st.2.1 * N0 + st.2.1 * (G - N0) = st.2.1 * G := by
            rw [← Nat.mul_add, Nat.add_sub_of_le hN0]
          calc st.1.2 * G + st.2.1 * N0 + st.2.1 * (G - N0)
              = (st.1.2 + st.2.1) * G := by rw [add_assoc, hsub, ← Nat.add_mul]
            _ ≤ st.2.2.1 * G := Nat.mul_le_mul_right G hsum
        · rw [pow_succ]; exact Nat.mul_le_mul_right G hden
      · dsimp only
        refine ⟨by omega, ?_, ?_, by simp; omega⟩
        · calc st.1.2 * G + st.2.1 * N0 ≤ st.1.2 * G + st.2.1 * G :=
                Nat.add_le_add_left (Nat.mul_le_mul_left _ hN0) _
            _ = (st.1.2 + st.2.1) * G := by ring
            _ ≤ st.2.2.1 * G := Nat.mul_le_mul_right G hsum
        · rw [pow_succ]; exact Nat.mul_le_mul_right G hden
  have hGsz_pb : PolyBounded (fun a : (ℕ × List Bool) × List Bool => (encIn a).length)
      (fun a => (arithG ℓ q a.1.1).size) :=
    (ComputableInPolyTime.binary_size.comp (hG.comp hn_in)).polyBounded
  let sz : ((ℕ × List Bool) × List Bool) → ℕ := fun a =>
    100 * (ℓ a.1.1 + 1) * ((arithG ℓ q a.1.1).size + 2) + 2 * a.2.length + 50
  have hsz_pb : PolyBounded (fun a : (ℕ × List Bool) × List Bool => (encIn a).length) sz :=
    (((PolyBounded.const 100).mul (hℓ_in.polyBounded.add (.const 1)) |>.mul
      (hGsz_pb.add (.const 2))).add
      ((PolyBounded.const 2).mul (ComputableInPolyTime.length_bits.comp hy_in).polyBounded)).add
      (.const 50)
  have hloop := (IsPPTOn.iterateWith_spec (input := encIn) (stateEncoding := encArithDecState)
    hcount hinit hstep_ppt decInv hdec_base hdec_pres hsz_pb fun a i st hi ⟨hidx, hsum, hden,
      halen⟩ => by
      have hk0_le : arithDecK0 ℓ a.1.1 a.1.2 ≤ ℓ a.1.1 := Nat.min_le_right _ _
      have hi_le : i ≤ ℓ a.1.1 := by omega
      have hidx_le : st.1.1 ≤ ℓ a.1.1 := by omega
      have hidx_len : (encNat st.1.1).length ≤ ℓ a.1.1 := by
        simpa only [encNat_apply, Nat.size_eq_bits_len] using
          (Nat.size_le_size hidx_le).trans (Nat.size_le_self _)
      have hGpow : (encNat (arithG ℓ q a.1.1 ^ i)).length ≤
          ℓ a.1.1 * (arithG ℓ q a.1.1).size + 1 :=
        (length_encNat_pow_le _ _).trans (Nat.add_le_add_right (Nat.mul_le_mul_right _ hi_le) 1)
      have hden_len : (encNat st.2.2.1).length ≤ ℓ a.1.1 * (arithG ℓ q a.1.1).size + 1 :=
        (length_encNat_le_of_le hden).trans hGpow
      have hlt_len : (encNat st.1.2).length ≤ ℓ a.1.1 * (arithG ℓ q a.1.1).size + 1 :=
        (length_encNat_le_of_le (by omega : st.1.2 ≤ st.2.2.1)).trans hden_len
      have heq_len : (encNat st.2.1).length ≤ ℓ a.1.1 * (arithG ℓ q a.1.1).size + 1 :=
        (length_encNat_le_of_le (by omega : st.2.1 ≤ st.2.2.1)).trans hden_len
      simp only [encArithDecState, length_encPair, encBits_apply, sz]
      nlinarith).1
  have hacc_map : ComputableInPolyTime
      (fun pair : ((ℕ × List Bool) × List Bool) × ArithDecState => pair.2.2.2.2)
      encLoopPair encBits :=
    ((ComputableInPolyTime.snd encNat encBits).comp
      ((ComputableInPolyTime.snd encNat (encPair encNat encBits)).comp
        ((ComputableInPolyTime.snd (encPair encNat encNat)
          (encPair encNat (encPair encNat encBits))).comp hL2))).of_enc_eq fun _ => rfl
  have hk0_map : ComputableInPolyTime
      (fun pair : ((ℕ × List Bool) × List Bool) × ArithDecState =>
        arithDecK0 ℓ pair.1.1.1 pair.1.1.2)
      encLoopPair encUnary := hk0_in.comp hL1
  have hf_map : ComputableInPolyTime
      (fun pair : ((ℕ × List Bool) × List Bool) × ArithDecState =>
        pair.2.2.2.2.drop (arithDecK0 ℓ pair.1.1.1 pair.1.1.2))
      encLoopPair encBits :=
    (ComputableInPolyTime.bitsDropWithInput hacc_map hk0_map).of_enc_eq fun _ => rfl
  have hmain := hloop.map_with
    (f := fun p st => st.2.2.2.drop (arithDecK0 ℓ p.1.1 p.1.2))
    (hf_map.of_enc_eq fun _ => rfl)
  exact (IsPPTOn.cond hhead_false htail_in.isPPTOn hmain).congr fun _ => rfl

/-! ### Section 5: Worst-case codeword cap and good-advice probabilistic analysis -/

/-- Every codeword emitted by `arithEnc` has length at most `ℓ n + 1`. -/
theorem arithEnc_support_length_le (ℓ q : ℕ → ℕ)
    (P : (List Bool × Bool) × ℕ → ProbComp (ℕ × ℕ)) (x : List Bool) (n k : ℕ)
    (hx : x.length = ℓ n) {cw : List Bool}
    (hcw : cw ∈ (ProbComp.eval (arithEnc ℓ q P ((x, n), k))).support) :
    cw.length ≤ ℓ n + 1 := by
  simp only [arithEnc, ProbComp.eval_bind, ProbComp.eval_pure, PMF.mem_support_bind_iff,
    PMF.mem_support_pure_iff] at hcw
  rcases hcw with ⟨α, _, st, _, rfl⟩
  unfold arithSerialize
  dsimp only
  split_ifs with h1 h2
  · exact h2
  · simp [hx]
  · simp [hx]


end Papers.arxiv_2409_12744
