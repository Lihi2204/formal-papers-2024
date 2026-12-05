module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Joon Soo Yoo, Mi Yeon Hong, Ji Won Heo,
   Kang Hoon Lee, Ji Won Yoon, "Fast Private Location-based Information Retrieval Over the
   Torus", arXiv:2407.19871, https://arxiv.org/abs/2407.19871. Original paper copyright (c) 2024
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2407_19871.FixedPoint
public import Papers.arxiv_2407_19871.TFHECircuit

import Mathlib.Data.Fin.VecNotation
import Mathlib.Tactic.FinCases

/-!
# Homomorphic Comparison Circuits (`HomCompS` and `HomCompLE`)

Formalizes Section 4.2 and Algorithm 2 (`alg:homcomps`, `main.tex:277-315`) of `arXiv:2407.19871`:
the less-than comparison circuit `HomCompS` (MSB sign-flip followed by iterative `HomXNOR` +
`HomMUX` over bits `i = 0, ..., l - 1`) and the greater-than-or-equal circuit
`HomCompLE = HomNOT ∘ HomCompS` (`main.tex:314`).

## Main definitions

* `homCompStepCircuit`: single loop step `t₁ ← XNOR(aᵢ, bᵢ); t₀ ← MUX(t₁, t₀, bᵢ)`
  (`main.tex:296-298`).
* `unsignedCompSCircuit`: iterative unsigned `<` circuit over `l` bits (`main.tex:287,293-302`).
* `msbFlipCircuit`, `msbFlipPairCircuit`: noise-free MSB negation on operands
  (`main.tex:289-291`).
* `homCompSCircuit`: full Algorithm 2 (`HomCompS`, `alg:homcomps`, `main.tex:281-306`).
* `homCompLECircuit`: negated comparison `HomCompLE = HomNOT ∘ HomCompS` (`main.tex:314`).

## Main results

* `eval_unsignedCompSCircuit_bool`, `eval_unsignedCompSCircuit_eq_false`,
  `eval_unsignedCompSCircuit_msdp`: unsigned correctness and explicit MSDP characterization
  mirroring `main.tex:308-313`.
* `eval_homCompSCircuit_bool`, `eval_homCompSCircuit_fixedPoint`: signed two's-complement and
  fixed-point `<` correctness of Algorithm 2 (`main.tex:285,308-314`).
* `eval_homCompLECircuit_bool`, `eval_homCompLECircuit_fixedPoint`: `HomCompLE` evaluates
  `x₁ ≥ x₂` (`main.tex:314`).
* `circuitBootCost_homCompSCircuit`, `circuitBootCost_homCompLECircuit`: exact `3 * l`
  bootstrapped gate evaluations (`main.tex:522`).
* `homCompS_hom_decrypt`, `homCompLE_hom_decrypt`: end-to-end homomorphic TLWE correctness
  over `UnitAddCircle`.
-/

public section

namespace Papers.arxiv_2407_19871

/-- Single loop iteration of Algorithm 2 (`main.tex:296-298`):
on inputs `(t₀, a, b)`, computes `t₁ = XNOR(a, b)` and outputs `MUX(t₁, t₀, b)`. -/
def homCompStepCircuit : Cslib.Circuits.Circuit tfheSignature 3 1 :=
  muxCircuit.comp
    ((xnorCircuit.mapInputs (![1, 2] : Fin 2 → Fin 3)).append
      (Cslib.Circuits.Circuit.wiring tfheSignature (![0, 2] : Fin 2 → Fin 3)))

/-- Plaintext Boolean evaluation of `homCompStepCircuit` (`main.tex:296-298,308`). -/
@[simp]
theorem eval_homCompStepCircuit_bool (t₀ a b : Bool) (j : Fin 1) :
    homCompStepCircuit.eval tfheBoolInterp ![t₀, a, b] j =
      if !(xor a b) then t₀ else b := by
  have hvec :
      Fin.append
        (xnorCircuit.eval tfheBoolInterp (![t₀, a, b] ∘ (![1, 2] : Fin 2 → Fin 3)))
        (![t₀, a, b] ∘ (![0, 2] : Fin 2 → Fin 3)) =
      ![!(xor a b), t₀, b] := by
    funext i
    fin_cases i
    · simp [Fin.append, Fin.addCases]
    · simp [Fin.append, Fin.addCases]
    · simp [Fin.append, Fin.addCases]
  simp only [homCompStepCircuit, Cslib.Circuits.Circuit.eval_comp,
    Cslib.Circuits.Circuit.eval_append, Cslib.Circuits.Circuit.eval_mapInputs,
    Cslib.Circuits.Circuit.eval_wiring]
  rw [hvec, eval_muxCircuit_bool]
  rfl

/-- Bootstrapped gate cost of one `HomCompS` loop step is `1 (XNOR) + 2 (MUX) = 3`
(`main.tex:522`). -/
@[simp]
theorem circuitBootCost_homCompStepCircuit :
    circuitBootCost homCompStepCircuit = 3 := by
  simp [homCompStepCircuit]

/-- Weighted bootstrapping depth of one `HomCompS` loop step is at most `3`. -/
theorem depthWith_homCompStepCircuit_le :
    homCompStepCircuit.depthWith opBootCost ≤ 3 := by
  have hcomp := Cslib.Circuits.Circuit.depthWith_comp_le opBootCost muxCircuit
    ((xnorCircuit.mapInputs (![1, 2] : Fin 2 → Fin 3)).append
      (Cslib.Circuits.Circuit.wiring tfheSignature (![0, 2] : Fin 2 → Fin 3)))
  have happ := Cslib.Circuits.Circuit.depthWith_append_le opBootCost
    (xnorCircuit.mapInputs (![1, 2] : Fin 2 → Fin 3))
    (Cslib.Circuits.Circuit.wiring tfheSignature (![0, 2] : Fin 2 → Fin 3))
  rw [depthWith_mapInputs, depthWith_xnorCircuit, opBootCost_xnor,
    Cslib.Circuits.Circuit.depthWith_wiring] at happ
  rw [depthWith_muxCircuit, opBootCost_mux] at hcomp
  change (muxCircuit.comp
    ((xnorCircuit.mapInputs (![1, 2] : Fin 2 → Fin 3)).append
      (Cslib.Circuits.Circuit.wiring tfheSignature (![0, 2] : Fin 2 → Fin 3)))).depthWith
        opBootCost ≤ 3
  omega

/-- Input wire selection routing the low `l` bits of `(x, y)` inside `Fin ((l + 1) + (l + 1))`. -/
def lowBitPairMap (l : ℕ) : Fin (l + l) → Fin ((l + 1) + (l + 1)) :=
  Fin.append (fun i ↦ Fin.castAdd (l + 1) i.castSucc)
    (fun i ↦ Fin.natAdd (l + 1) i.castSucc)

/-- Composing `Fin.append x y` with `lowBitPairMap l` yields `Fin.append (Fin.init x) (Fin.init y)`.
-/
theorem append_comp_lowBitPairMap {U : Type*} {l : ℕ} (x y : Fin (l + 1) → U) :
    Fin.append x y ∘ lowBitPairMap l = Fin.append (Fin.init x) (Fin.init y) := by
  funext i
  refine Fin.addCases (fun j ↦ ?_) (fun j ↦ ?_) i
  · simp [lowBitPairMap, Fin.append_left, Fin.init]
  · simp only [Function.comp_apply, lowBitPairMap, Fin.append_right, Fin.init]

/-- Wire selection extracting the top bits `(x_l, y_l)` from `Fin.append x y`. -/
def topBitPairMap (l : ℕ) : Fin 2 → Fin ((l + 1) + (l + 1)) :=
  ![Fin.castAdd (l + 1) (Fin.last l), Fin.natAdd (l + 1) (Fin.last l)]

@[simp]
theorem topBitPairMap_zero (l : ℕ) :
    topBitPairMap l 0 = Fin.castAdd (l + 1) (Fin.last l) := by
  rfl

@[simp]
theorem topBitPairMap_one (l : ℕ) :
    topBitPairMap l 1 = Fin.natAdd (l + 1) (Fin.last l) := by
  rfl

/-- Iterative unsigned `<` comparison circuit over `l` bits (Algorithm 2 lines 1 and 4–7,
`main.tex:287,293-302`). -/
def unsignedCompSCircuit : (l : ℕ) → Cslib.Circuits.Circuit tfheSignature (l + l) 1
  | 0 => (constCircuit false).mapInputs Fin.elim0
  | l + 1 =>
    let prev := (unsignedCompSCircuit l).mapInputs (lowBitPairMap l)
    let top := Cslib.Circuits.Circuit.wiring tfheSignature (topBitPairMap l)
    homCompStepCircuit.comp (prev.append top)

/-- Exact bootstrapped gate count of `unsignedCompSCircuit l` is `3 * l` (`main.tex:522`). -/
theorem circuitBootCost_unsignedCompSCircuit (l : ℕ) :
    circuitBootCost (unsignedCompSCircuit l) = 3 * l := by
  induction l with
  | zero => simp [unsignedCompSCircuit]
  | succ l ih =>
    simp only [unsignedCompSCircuit, circuitBootCost_comp, circuitBootCost_append,
      circuitBootCost_mapInputs, circuitBootCost_wiring, circuitBootCost_homCompStepCircuit, ih]
    omega

/-- Weighted bootstrapping depth of `unsignedCompSCircuit l` is at most `3 * l`. -/
theorem depthWith_unsignedCompSCircuit_le (l : ℕ) :
    (unsignedCompSCircuit l).depthWith opBootCost ≤ 3 * l := by
  induction l with
  | zero =>
    simp [unsignedCompSCircuit, depthWith_mapInputs]
  | succ l ih =>
    have hcomp := Cslib.Circuits.Circuit.depthWith_comp_le opBootCost homCompStepCircuit
      (((unsignedCompSCircuit l).mapInputs (lowBitPairMap l)).append
        (Cslib.Circuits.Circuit.wiring tfheSignature (topBitPairMap l)))
    have happ := Cslib.Circuits.Circuit.depthWith_append_le opBootCost
      ((unsignedCompSCircuit l).mapInputs (lowBitPairMap l))
      (Cslib.Circuits.Circuit.wiring tfheSignature (topBitPairMap l))
    rw [depthWith_mapInputs, Cslib.Circuits.Circuit.depthWith_wiring] at happ
    have hstep := depthWith_homCompStepCircuit_le
    change (homCompStepCircuit.comp
      (((unsignedCompSCircuit l).mapInputs (lowBitPairMap l)).append
        (Cslib.Circuits.Circuit.wiring tfheSignature (topBitPairMap l)))).depthWith
          opBootCost ≤ 3 * (l + 1)
    omega

/-- Recursive evaluation step for `unsignedCompSCircuit (l + 1)`. -/
theorem eval_unsignedCompSCircuit_succ {l : ℕ} (x y : Cslib.BitString (l + 1)) (j : Fin 1) :
    (unsignedCompSCircuit (l + 1)).eval tfheBoolInterp (Fin.append x y) j =
      if !(xor (x (Fin.last l)) (y (Fin.last l))) then
        (unsignedCompSCircuit l).eval tfheBoolInterp (Fin.append (Fin.init x) (Fin.init y)) 0
      else
        y (Fin.last l) := by
  have hvec : Fin.append
      ((unsignedCompSCircuit l).eval tfheBoolInterp (Fin.append (Fin.init x) (Fin.init y)))
      (Fin.append x y ∘ topBitPairMap l) =
      ![(unsignedCompSCircuit l).eval tfheBoolInterp (Fin.append (Fin.init x) (Fin.init y)) 0,
        x (Fin.last l), y (Fin.last l)] := by
    funext i
    fin_cases i
    · rfl
    · change (Fin.append x y) (Fin.castAdd (l + 1) (Fin.last l)) = x (Fin.last l)
      exact Fin.append_left x y (Fin.last l)
    · change (Fin.append x y) (Fin.natAdd (l + 1) (Fin.last l)) = y (Fin.last l)
      exact Fin.append_right x y (Fin.last l)
  simp only [unsignedCompSCircuit, Cslib.Circuits.Circuit.eval_comp,
    Cslib.Circuits.Circuit.eval_append, Cslib.Circuits.Circuit.eval_mapInputs,
    Cslib.Circuits.Circuit.eval_wiring, append_comp_lowBitPairMap]
  rw [hvec, eval_homCompStepCircuit_bool]

/-- Unsigned correctness of `unsignedCompSCircuit l` (`main.tex:308-313`):
evaluates to `decide (unsignedVal x < unsignedVal y)`. -/
theorem eval_unsignedCompSCircuit_bool {l : ℕ} (x y : Cslib.BitString l) (j : Fin 1) :
    (unsignedCompSCircuit l).eval tfheBoolInterp (Fin.append x y) j =
      decide (unsignedVal x < unsignedVal y) := by
  have hj : j = 0 := Subsingleton.elim j 0
  subst hj
  induction l with
  | zero =>
    have hx : unsignedVal x = 0 := Nat.lt_one_iff.mp (unsignedVal_lt x)
    have hy : unsignedVal y = 0 := Nat.lt_one_iff.mp (unsignedVal_lt y)
    simp [unsignedCompSCircuit, hx, hy]
  | succ l ih =>
    rw [eval_unsignedCompSCircuit_succ, ih]
    have hx := unsignedVal_succ x
    have hy := unsignedVal_succ y
    have hxlt : unsignedVal (Fin.init x) < 2 ^ l := unsignedVal_lt _
    have hylt : unsignedVal (Fin.init y) < 2 ^ l := unsignedVal_lt _
    rw [hx, hy]
    cases x (Fin.last l) <;> cases y (Fin.last l)
    · simp
    · simp only [Bool.false_xor, Bool.not_true, Bool.false_eq_true, ↓reduceIte,
        Bool.toNat_false, Bool.toNat_true, zero_mul, one_mul, add_zero]
      symm; rw [decide_eq_true_iff]; omega
    · simp only [Bool.xor_false, Bool.not_true, Bool.false_eq_true, ↓reduceIte,
        Bool.toNat_true, Bool.toNat_false, one_mul, zero_mul, add_zero]
      symm; rw [decide_eq_false_iff_not]; omega
    · simp

/-- Equal-input case of the paper's correctness proof (`main.tex:310`): when `x = y`, the initial
value `false` propagates unchanged to the output. -/
theorem eval_unsignedCompSCircuit_eq_false {l : ℕ} (x : Cslib.BitString l) (j : Fin 1) :
    (unsignedCompSCircuit l).eval tfheBoolInterp (Fin.append x x) j = false := by
  rw [eval_unsignedCompSCircuit_bool]
  simp

/-- Most Significant Differing Position (MSDP) characterization (`main.tex:312`):
if `k` is the highest bit index where `x` and `y` differ, `unsignedCompSCircuit` outputs `y k`. -/
theorem eval_unsignedCompSCircuit_msdp {l : ℕ} (x y : Cslib.BitString l) (k : Fin l)
    (hne : x k ≠ y k) (hhigh : ∀ j : Fin l, k < j → x j = y j) (o : Fin 1) :
    (unsignedCompSCircuit l).eval tfheBoolInterp (Fin.append x y) o = y k := by
  have ho : o = 0 := Subsingleton.elim o 0
  subst ho
  induction l with
  | zero => exact k.elim0
  | succ l ih =>
    rw [eval_unsignedCompSCircuit_succ]
    cases k using Fin.lastCases with
    | last =>
      cases hx : x (Fin.last l) <;> cases hy : y (Fin.last l)
      · exact absurd (hx.trans hy.symm) hne
      · simp
      · simp
      · exact absurd (hx.trans hy.symm) hne
    | cast k' =>
      have htop : x (Fin.last l) = y (Fin.last l) := hhigh (Fin.last l) k'.isLt
      simp only [htop, Bool.xor_self, Bool.not_false, ↓reduceIte]
      exact ih (Fin.init x) (Fin.init y) k' hne
        (fun j hj ↦ hhigh j.castSucc hj)

/-- Noise-free 1-gate circuit flipping the MSB of a single `l`-bit operand (`alg:homcomps`
lines 2–3, `main.tex:289-291`). -/
def msbFlipCircuit {l : ℕ} (hl : 1 ≤ l) :
    Cslib.Circuits.Circuit tfheSignature l l :=
  ((Cslib.Circuits.Circuit.wiring tfheSignature id).append
    (notCircuit.mapInputs (fun _ ↦ ⟨l - 1, by omega⟩))).comapOutputs
    (fun i ↦ if i.val = l - 1 then Fin.natAdd l 0 else Fin.castAdd 1 i)

/-- `msbFlipCircuit` evaluates to `flipMsb x`. -/
theorem eval_msbFlipCircuit_bool {l : ℕ} (hl : 1 ≤ l) (x : Cslib.BitString l) :
    (msbFlipCircuit hl).eval tfheBoolInterp x = flipMsb x := by
  funext i
  simp only [msbFlipCircuit, Cslib.Circuits.Circuit.eval_comapOutputs, Function.comp_apply,
    Cslib.Circuits.Circuit.eval_append, Cslib.Circuits.Circuit.eval_mapInputs,
    Cslib.Circuits.Circuit.eval_wiring, Function.comp_id, flipMsb_apply]
  by_cases hi : i.val = l - 1
  · have hidx : (⟨l - 1, by omega⟩ : Fin l) = i := by ext; exact hi.symm
    simp only [hi, ↓reduceIte, Fin.append_right, eval_notCircuit_bool, Function.comp_apply, hidx]
  · simp [hi]

/-- `msbFlipCircuit` requires zero bootstrappings (`HomNOT` is noise-free). -/
@[simp]
theorem circuitBootCost_msbFlipCircuit {l : ℕ} (hl : 1 ≤ l) :
    circuitBootCost (msbFlipCircuit hl) = 0 := by
  simp [msbFlipCircuit]

/-- `msbFlipCircuit` has zero bootstrapping depth. -/
@[simp]
theorem depthWith_msbFlipCircuit {l : ℕ} (hl : 1 ≤ l) :
    (msbFlipCircuit hl).depthWith opBootCost = 0 := by
  have h1 := depthWith_comapOutputs_le opBootCost
    (fun i : Fin l ↦ if i.val = l - 1 then Fin.natAdd l 0 else Fin.castAdd 1 i)
    ((Cslib.Circuits.Circuit.wiring tfheSignature (id : Fin l → Fin l)).append
      (notCircuit.mapInputs (fun _ ↦ ⟨l - 1, by omega⟩)))
  have h2 := Cslib.Circuits.Circuit.depthWith_append_le opBootCost
    (Cslib.Circuits.Circuit.wiring tfheSignature (id : Fin l → Fin l))
    (notCircuit.mapInputs (fun _ ↦ ⟨l - 1, by omega⟩))
  have hid : (Cslib.Circuits.Circuit.wiring tfheSignature (id : Fin l → Fin l)).depthWith
      opBootCost = 0 :=
    Cslib.Circuits.Circuit.depthWith_wiring (σ := tfheSignature) opBootCost (id : Fin l → Fin l)
  rw [hid, depthWith_mapInputs, depthWith_notCircuit, opBootCost_not] at h2
  have hle : (msbFlipCircuit hl).depthWith opBootCost ≤ 0 := by
    change (((Cslib.Circuits.Circuit.wiring tfheSignature (id : Fin l → Fin l)).append
      (notCircuit.mapInputs (fun _ ↦ ⟨l - 1, by omega⟩))).comapOutputs
      (fun i : Fin l ↦ if i.val = l - 1 then Fin.natAdd l 0 else Fin.castAdd 1 i)).depthWith
        opBootCost ≤ 0
    omega
  exact Nat.le_zero.mp hle

/-- Noise-free 2-gate circuit flipping the MSB of both `l`-bit operands (`alg:homcomps` lines 2–3,
`main.tex:289-291`). -/
def msbFlipPairCircuit {l : ℕ} (hl : 1 ≤ l) :
    Cslib.Circuits.Circuit tfheSignature (l + l) (l + l) :=
  ((msbFlipCircuit hl).mapInputs (Fin.castAdd l)).append
    ((msbFlipCircuit hl).mapInputs (Fin.natAdd l))

/-- `msbFlipPairCircuit` evaluates to `Fin.append (flipMsb x) (flipMsb y)`. -/
theorem eval_msbFlipPairCircuit_bool {l : ℕ} (hl : 1 ≤ l) (x y : Cslib.BitString l) :
    (msbFlipPairCircuit hl).eval tfheBoolInterp (Fin.append x y) =
      Fin.append (flipMsb x) (flipMsb y) := by
  simp [msbFlipPairCircuit, Fin.append_comp_castAdd, Fin.append_comp_natAdd,
    eval_msbFlipCircuit_bool]

/-- `msbFlipPairCircuit` requires zero bootstrappings. -/
@[simp]
theorem circuitBootCost_msbFlipPairCircuit {l : ℕ} (hl : 1 ≤ l) :
    circuitBootCost (msbFlipPairCircuit hl) = 0 := by
  simp [msbFlipPairCircuit]

/-- `msbFlipPairCircuit` has zero bootstrapping depth. -/
@[simp]
theorem depthWith_msbFlipPairCircuit {l : ℕ} (hl : 1 ≤ l) :
    (msbFlipPairCircuit hl).depthWith opBootCost = 0 := by
  have happ := Cslib.Circuits.Circuit.depthWith_append_le opBootCost
    ((msbFlipCircuit hl).mapInputs (Fin.castAdd l))
    ((msbFlipCircuit hl).mapInputs (Fin.natAdd l))
  rw [depthWith_mapInputs, depthWith_mapInputs, depthWith_msbFlipCircuit] at happ
  have hle : (msbFlipPairCircuit hl).depthWith opBootCost ≤ 0 := by
    change (((msbFlipCircuit hl).mapInputs (Fin.castAdd l)).append
      ((msbFlipCircuit hl).mapInputs (Fin.natAdd l))).depthWith opBootCost ≤ 0
    omega
  exact Nat.le_zero.mp hle

/-- Algorithm 2 (`HomCompS`, `alg:homcomps`, `main.tex:281-306`): full signed `<` comparison
circuit over `l`-bit two's-complement operands (`1 ≤ l`). -/
def homCompSCircuit {l : ℕ} (hl : 1 ≤ l) :
    Cslib.Circuits.Circuit tfheSignature (l + l) 1 :=
  (unsignedCompSCircuit l).comp (msbFlipPairCircuit hl)

/-- Plaintext correctness of Algorithm 2 (`alg:homcomps`, `main.tex:285,308-314`):
`HomCompS(x₁, x₂)` outputs `true` iff `signedVal x₁ < signedVal x₂`. -/
theorem eval_homCompSCircuit_bool {l : ℕ} (hl : 1 ≤ l) (x₁ x₂ : Cslib.BitString l) (j : Fin 1) :
    (homCompSCircuit hl).eval tfheBoolInterp (Fin.append x₁ x₂) j =
      decide (signedVal x₁ < signedVal x₂) := by
  simp only [homCompSCircuit, Cslib.Circuits.Circuit.eval_comp, eval_msbFlipPairCircuit_bool,
    eval_unsignedCompSCircuit_bool, signedVal_lt_iff_unsignedVal_flipMsb_lt hl]

/-- Fixed-point correctness of Algorithm 2 (`main.tex:273,285`): `HomCompS(x₁, x₂)` outputs `true`
iff `fixedPointVal fracBits x₁ < fixedPointVal fracBits x₂`. -/
theorem eval_homCompSCircuit_fixedPoint (fracBits : ℕ) {l : ℕ} (hl : 1 ≤ l)
    (x₁ x₂ : Cslib.BitString l) (j : Fin 1) :
    (homCompSCircuit hl).eval tfheBoolInterp (Fin.append x₁ x₂) j =
      decide (fixedPointVal fracBits x₁ < fixedPointVal fracBits x₂) := by
  rw [eval_homCompSCircuit_bool, decide_eq_decide]
  exact (fixedPointVal_lt_iff fracBits x₁ x₂).symm

/-- Exact bootstrapped gate count of Algorithm 2 (`HomCompS`) is `3 * l` (`main.tex:522`). -/
@[simp]
theorem circuitBootCost_homCompSCircuit {l : ℕ} (hl : 1 ≤ l) :
    circuitBootCost (homCompSCircuit hl) = 3 * l := by
  simp [homCompSCircuit, circuitBootCost_unsignedCompSCircuit]

/-- Weighted bootstrapping depth of Algorithm 2 (`HomCompS`) is at most `3 * l`. -/
theorem depthWith_homCompSCircuit_le {l : ℕ} (hl : 1 ≤ l) :
    (homCompSCircuit hl).depthWith opBootCost ≤ 3 * l := by
  have hcomp := Cslib.Circuits.Circuit.depthWith_comp_le opBootCost
    (unsignedCompSCircuit l) (msbFlipPairCircuit hl)
  rw [depthWith_msbFlipPairCircuit, add_zero] at hcomp
  exact hcomp.trans (depthWith_unsignedCompSCircuit_le l)

private theorem encrypts_append {n p q : ℕ} {K : Cslib.BitString n} {B : ℝ}
    {m₁ : Cslib.BitString p} {m₂ : Cslib.BitString q}
    {c₁ : Fin p → TLWESample n} {c₂ : Fin q → TLWESample n}
    (hc₁ : ∀ i, Encrypts K (m₁ i) B (c₁ i))
    (hc₂ : ∀ j, Encrypts K (m₂ j) B (c₂ j)) :
    ∀ k : Fin (p + q), Encrypts K (Fin.append m₁ m₂ k) B (Fin.append c₁ c₂ k) := by
  intro k
  refine Fin.addCases (fun i ↦ ?_) (fun j ↦ ?_) k
  · simpa [Fin.append] using hc₁ i
  · simpa [Fin.append] using hc₂ j

/-- End-to-end homomorphic correctness of Algorithm 2 (`HomCompS`) over `UnitAddCircle`
(`alg:homcomps`, `main.tex:281-314`). -/
theorem homCompS_hom_encrypts {n l : ℕ} (hl : 1 ≤ l) {K : Cslib.BitString n}
    (boot : GateBootstrap n K) (x₁ x₂ : Cslib.BitString l)
    (c₁ c₂ : Fin l → TLWESample n)
    (hc₁ : ∀ i, Encrypts K (x₁ i) (1 / 16) (c₁ i))
    (hc₂ : ∀ i, Encrypts K (x₂ i) (1 / 16) (c₂ i)) :
    Encrypts K (decide (signedVal x₁ < signedVal x₂)) (1 / 16)
      ((homCompSCircuit hl).eval (tfheHomInterp boot) (Fin.append c₁ c₂) 0) := by
  simpa [eval_homCompSCircuit_bool] using
    eval_tfheHomInterp_encrypts boot (homCompSCircuit hl) (Fin.append x₁ x₂)
      (Fin.append c₁ c₂) (encrypts_append hc₁ hc₂) 0

/-- Decryption corollary for homomorphic `HomCompS`. -/
theorem homCompS_hom_decrypt {n l : ℕ} (hl : 1 ≤ l) {K : Cslib.BitString n}
    (boot : GateBootstrap n K) (x₁ x₂ : Cslib.BitString l)
    (c₁ c₂ : Fin l → TLWESample n)
    (hc₁ : ∀ i, Encrypts K (x₁ i) (1 / 16) (c₁ i))
    (hc₂ : ∀ i, Encrypts K (x₂ i) (1 / 16) (c₂ i)) :
    decrypt K ((homCompSCircuit hl).eval (tfheHomInterp boot) (Fin.append c₁ c₂) 0) =
      decide (signedVal x₁ < signedVal x₂) :=
  decrypt_eq_of_encrypts_sixteenth (homCompS_hom_encrypts hl boot x₁ x₂ c₁ c₂ hc₁ hc₂)

/-- `HomCompLE` (`main.tex:314`): negates the output of `HomCompS`, evaluating `¬(x₁ < x₂)`, i.e.
`x₁ ≥ x₂`. -/
def homCompLECircuit {l : ℕ} (hl : 1 ≤ l) :
    Cslib.Circuits.Circuit tfheSignature (l + l) 1 :=
  notCircuit.comp (homCompSCircuit hl)

/-- Plaintext evaluation of `HomCompLE` (`main.tex:314`): `HomCompLE(x₁, x₂)` outputs `true` iff
`signedVal x₂ ≤ signedVal x₁` (i.e. `x₁ ≥ x₂`). -/
theorem eval_homCompLECircuit_bool {l : ℕ} (hl : 1 ≤ l) (x₁ x₂ : Cslib.BitString l) (j : Fin 1) :
    (homCompLECircuit hl).eval tfheBoolInterp (Fin.append x₁ x₂) j =
      decide (signedVal x₂ ≤ signedVal x₁) := by
  simp only [homCompLECircuit, Cslib.Circuits.Circuit.eval_comp, eval_notCircuit_bool,
    eval_homCompSCircuit_bool]
  by_cases h : signedVal x₁ < signedVal x₂
  · have hle : ¬ signedVal x₂ ≤ signedVal x₁ := not_le.mpr h
    simp [h, hle]
  · have hle : signedVal x₂ ≤ signedVal x₁ := not_lt.mp h
    simp [h, hle]

/-- Fixed-point evaluation of `HomCompLE` (`main.tex:314`). -/
theorem eval_homCompLECircuit_fixedPoint (fracBits : ℕ) {l : ℕ} (hl : 1 ≤ l)
    (x₁ x₂ : Cslib.BitString l) (j : Fin 1) :
    (homCompLECircuit hl).eval tfheBoolInterp (Fin.append x₁ x₂) j =
      decide (fixedPointVal fracBits x₂ ≤ fixedPointVal fracBits x₁) := by
  rw [eval_homCompLECircuit_bool, decide_eq_decide]
  exact (fixedPointVal_le_iff fracBits x₂ x₁).symm

/-- Exact bootstrapped gate count of `HomCompLE` is `3 * l` (`HomNOT` is noise-free). -/
@[simp]
theorem circuitBootCost_homCompLECircuit {l : ℕ} (hl : 1 ≤ l) :
    circuitBootCost (homCompLECircuit hl) = 3 * l := by
  simp [homCompLECircuit]

/-- Weighted bootstrapping depth of `HomCompLE` is at most `3 * l`. -/
theorem depthWith_homCompLECircuit_le {l : ℕ} (hl : 1 ≤ l) :
    (homCompLECircuit hl).depthWith opBootCost ≤ 3 * l := by
  have hcomp := Cslib.Circuits.Circuit.depthWith_comp_le opBootCost
    notCircuit (homCompSCircuit hl)
  rw [depthWith_notCircuit, opBootCost_not, zero_add] at hcomp
  exact hcomp.trans (depthWith_homCompSCircuit_le hl)

/-- End-to-end homomorphic correctness of `HomCompLE` over `UnitAddCircle` (`main.tex:314`). -/
theorem homCompLE_hom_encrypts {n l : ℕ} (hl : 1 ≤ l) {K : Cslib.BitString n}
    (boot : GateBootstrap n K) (x₁ x₂ : Cslib.BitString l)
    (c₁ c₂ : Fin l → TLWESample n)
    (hc₁ : ∀ i, Encrypts K (x₁ i) (1 / 16) (c₁ i))
    (hc₂ : ∀ i, Encrypts K (x₂ i) (1 / 16) (c₂ i)) :
    Encrypts K (decide (signedVal x₂ ≤ signedVal x₁)) (1 / 16)
      ((homCompLECircuit hl).eval (tfheHomInterp boot) (Fin.append c₁ c₂) 0) := by
  simpa [eval_homCompLECircuit_bool] using
    eval_tfheHomInterp_encrypts boot (homCompLECircuit hl) (Fin.append x₁ x₂)
      (Fin.append c₁ c₂) (encrypts_append hc₁ hc₂) 0

/-- Decryption corollary for homomorphic `HomCompLE`. -/
theorem homCompLE_hom_decrypt {n l : ℕ} (hl : 1 ≤ l) {K : Cslib.BitString n}
    (boot : GateBootstrap n K) (x₁ x₂ : Cslib.BitString l)
    (c₁ c₂ : Fin l → TLWESample n)
    (hc₁ : ∀ i, Encrypts K (x₁ i) (1 / 16) (c₁ i))
    (hc₂ : ∀ i, Encrypts K (x₂ i) (1 / 16) (c₂ i)) :
    decrypt K ((homCompLECircuit hl).eval (tfheHomInterp boot) (Fin.append c₁ c₂) 0) =
      decide (signedVal x₂ ≤ signedVal x₁) :=
  decrypt_eq_of_encrypts_sixteenth (homCompLE_hom_encrypts hl boot x₁ x₂ c₁ c₂ hc₁ hc₂)

end Papers.arxiv_2407_19871
