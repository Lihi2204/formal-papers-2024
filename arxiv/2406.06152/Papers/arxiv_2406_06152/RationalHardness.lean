module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Kristóf Bérczi, Lydia Mirabel
   Mendoza-Cadena, "On the Complexity of Inverse Bivariate Multi-unit Assignment Valuation
   Problems", arXiv:2406.06152, https://arxiv.org/abs/2406.06152. Original paper copyright (c)
   2024 the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2406_06152.HardnessPolyTime
public import PaperLib.Computability.Complexity.PolynomialTime.CslibBridge
public import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.IntBinary
public import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Nat
public import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Rat
public import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Structure

import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Int.Binary
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.List
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.Binary
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Rat
import CslibFrontier.Tactic.PolyTime

/-!
# Rational-Table Complexity of `Determine-Weight` and `Determine-Opt-Weight` (`arXiv:2406.06152`)

Extends the Section 3.2 hardness formalization (`Hardness.lean` and `HardnessPolyTime.lean`) from
integer-valued tables to arbitrary rational-valued tables $g : T_\Phi \to \mathbb{Q}$
(`DetermineWeightRatInstance`, `DetermineOptWeightRatInstance`), with unconditional multi-tape /
multi-stack polynomial-time reductions under standard Lean axioms:

- **Rational `Determine-Weight` carrier and fractional non-vacuity**: `DetermineWeightRatInstance`,
  `determineWeightRatLanguage`, `yesWitnessDetermineWeightRat`, `noWitnessDetermineWeightRat`.
- **Unary and binary rational encodings**: `encodeUnaryDetermineWeightRat`,
  `encodeBinaryDetermineWeightRat`, `computableInPolyTime_unaryToBinary_determineWeightRat`.
- **Strong $\mathrm{NP}$-hardness via `Determine-Weight` reduction**:
  `determineWeightToRat`, `determineWeightToRat_mem_iff`,
  `computableInPolyTime_determineWeightToRat`, `determineWeightRatLanguage_isStronglyNPHard`.
- **Strong $\mathrm{NP}$-hardness of rational `Determine-Opt-Weight` (Corollary 3.4)**:
  `DetermineOptWeightRatInstance`, `determineOptWeightRatL1Language`,
  `determineOptWeightRatLinfLanguage`, `determineWeightRatToOptWeight`,
  `determineOptWeightRatL1Language_isStronglyNPHard`,
  `determineOptWeightRatLinfLanguage_isStronglyNPHard`.
-/

public section

namespace Papers.arxiv_2406_06152

open Computability

/-! ### Part 1: Rational `Determine-Weight` Carrier and Non-Vacuity Witnesses -/

/-- Rational-table instance of `Determine-Weight`: total supply $\Phi$, positive integer agent
supplies $\varphi : [n] \to \mathbb{Z}_{>0}$, and rational function table
$f : T_\Phi \to \mathbb{Q}$ indexed by `triIdx`. -/
@[ext]
structure DetermineWeightRatInstance where
  /-- Total supply $\Phi$. -/
  totalSupply : ℕ
  /-- List of agent supplies $\varphi(0), \dots, \varphi(n - 1)$. -/
  supplies : List ℕ
  /-- Rational function values on $T_\Phi$ indexed by `triIdx`. -/
  val : List ℚ
  deriving DecidableEq, Repr

namespace DetermineWeightRatInstance

/-- Function $f : \mathbb{Z}^2 \to \mathbb{R}$ decoded from the rational table `I.val`. -/
def valFn (I : DetermineWeightRatInstance) (x : ℤ × ℤ) : ℝ :=
  if 0 ≤ x.1 ∧ 0 ≤ x.2 then
    (I.val.getD (triIdx x.1.toNat x.2.toNat) 0 : ℝ)
  else 0

lemma valFn_nat (I : DetermineWeightRatInstance) (x₁ x₂ : ℕ) :
    I.valFn (x₁, x₂) = (I.val.getD (triIdx x₁ x₂) 0 : ℝ) := by
  simp [valFn]

/-- Well-formedness of a `DetermineWeightRatInstance`: $\Phi > 0$, strictly positive supplies
summing to $\Phi$, and rational table length matching $|T_\Phi|$. -/
def IsWellFormed (I : DetermineWeightRatInstance) : Prop :=
  0 < I.totalSupply ∧
  (∀ a ∈ I.supplies, 0 < a) ∧
  I.supplies.sum = I.totalSupply ∧
  I.val.length = triGridSize I.totalSupply

lemma isWellFormed_def (I : DetermineWeightRatInstance) :
    I.IsWellFormed =
      (0 < I.totalSupply ∧
        (∀ a ∈ I.supplies, 0 < a) ∧
        I.supplies.sum = I.totalSupply ∧
        I.val.length = triGridSize I.totalSupply) := by rfl

/-- Construct the `AssignmentRep` determined by `I.supplies` and weight vector `w`. -/
def mkRep (I : DetermineWeightRatInstance) (hpos : ∀ a ∈ I.supplies, 0 < a)
    (w : Fin I.supplies.length → ℝ × ℝ) : AssignmentRep where
  numAgents := I.supplies.length
  weights := w
  supply := fun i ↦ I.supplies[i.1]
  supply_pos := fun i ↦ hpos _ (List.getElem_mem i.2)

lemma mkRep_totalSupply (I : DetermineWeightRatInstance) (hpos : ∀ a ∈ I.supplies, 0 < a)
    (w : Fin I.supplies.length → ℝ × ℝ) :
    (I.mkRep hpos w).totalSupply = I.supplies.sum := by
  rw [AssignmentRep.totalSupply_def]
  change (∑ i : Fin I.supplies.length, I.supplies[i.1]) = I.supplies.sum
  have hfun : (∑ i : Fin I.supplies.length, I.supplies[i.1]) =
      ∑ i : Fin I.supplies.length, I.supplies.getD i.1 0 :=
    Finset.sum_congr rfl fun i _ ↦ by simp [List.getD_eq_getElem?_getD]
  rw [hfun, Fin.sum_univ_eq_sum_range (fun k ↦ I.supplies.getD k 0)]
  clear hpos w hfun
  induction I.supplies with
  | nil => simp
  | cons a l ih =>
    rw [List.length_cons, Finset.sum_range_succ', List.sum_cons, List.getD_cons_zero]
    simp only [List.getD_cons_succ, ih]; omega

lemma mkRep_setTypeIndex_maximizerFinset (I : DetermineWeightRatInstance)
    (hpos : ∀ a ∈ I.supplies, 0 < a) (w : Fin I.supplies.length → ℝ × ℝ) (p : ℝ × ℝ) :
    setTypeIndex (maximizerFinset ((I.mkRep hpos w).totalSupply : ℤ)
      (I.mkRep hpos w).valuation p) =
      ∑ i : Fin I.supplies.length, if p = w i then (I.supplies[i.1] : ℤ) else 0 :=
  (I.mkRep hpos w).setTypeIndex_maximizerFinset p

/-- Existence of a weight function $w : V \times \{1, 2\} \to \mathbb{R}$ such that
$(G, w, \varphi)$ represents `I.valFn` on $T_\Phi$. -/
def HasWeightRep (I : DetermineWeightRatInstance) : Prop :=
  ∃ (hpos : ∀ a ∈ I.supplies, 0 < a) (w : Fin I.supplies.length → ℝ × ℝ),
    ∀ x ∈ triangleGrid (I.totalSupply : ℤ), I.valFn x = (I.mkRep hpos w).valuation x

lemma hasWeightRep_def (I : DetermineWeightRatInstance) :
    I.HasWeightRep =
      (∃ (hpos : ∀ a ∈ I.supplies, 0 < a) (w : Fin I.supplies.length → ℝ × ℝ),
        ∀ x ∈ triangleGrid (I.totalSupply : ℤ), I.valFn x = (I.mkRep hpos w).valuation x) := by rfl

end DetermineWeightRatInstance

/-- Decision language for rational-table `Determine-Weight`. -/
def determineWeightRatLanguage : Set DetermineWeightRatInstance :=
  {I | I.IsWellFormed ∧ I.HasWeightRep}

@[simp] lemma mem_determineWeightRatLanguage_iff {I : DetermineWeightRatInstance} :
    I ∈ determineWeightRatLanguage ↔ I.IsWellFormed ∧ I.HasWeightRep := by rfl

/-- Every Yes-instance of rational `Determine-Weight` defines a bivariate multi-unit assignment
valuation. -/
theorem isAssignmentValuation_of_mem_determineWeightRatLanguage
    {I : DetermineWeightRatInstance} (h : I ∈ determineWeightRatLanguage) :
    IsAssignmentValuation (I.totalSupply : ℤ) I.valFn := by
  obtain ⟨hwf, hpos, w, hval⟩ := h
  rw [isAssignmentValuation_def]
  have hwf' := (DetermineWeightRatInstance.isWellFormed_def I).mp hwf
  refine ⟨I.mkRep hpos w, ?_, hval⟩
  rw [I.mkRep_totalSupply hpos w, hwf'.2.2.1]

/-- Concrete strictly-fractional Yes-instance of rational `Determine-Weight` with $\Phi = 1$,
$\varphi = [1]$, $f(0, 0) = 0$, $f(0, 1) = 1/3$, and $f(1, 0) = 1/2$. -/
def yesWitnessDetermineWeightRat : DetermineWeightRatInstance :=
  ⟨1, [1], [0, 1 / 3, 1 / 2]⟩

/-- Concrete well-formed fractional No-instance of rational `Determine-Weight` with $\Phi = 1$,
$\varphi = [1]$, $f(0, 0) = 1/2 \neq 0$. -/
def noWitnessDetermineWeightRat : DetermineWeightRatInstance :=
  ⟨1, [1], [1 / 2, 0, 0]⟩

theorem yesWitnessDetermineWeightRat_mem :
    yesWitnessDetermineWeightRat ∈ determineWeightRatLanguage := by
  have hpos : ∀ a ∈ yesWitnessDetermineWeightRat.supplies, 0 < a := by decide
  have hwf : yesWitnessDetermineWeightRat.IsWellFormed := by
    rw [DetermineWeightRatInstance.isWellFormed_def]
    refine ⟨by decide, hpos, by decide, by simp [yesWitnessDetermineWeightRat, triGridSize_def]⟩
  rw [mem_determineWeightRatLanguage_iff, DetermineWeightRatInstance.hasWeightRep_def]
  refine ⟨hwf, hpos, fun _ ↦ ((1 : ℝ) / 2, (1 : ℝ) / 3), fun ⟨a, b⟩ hx ↦ ?_⟩
  let R := yesWitnessDetermineWeightRat.mkRep hpos (fun _ ↦ ((1 : ℝ) / 2, (1 : ℝ) / 3))
  have hna : R.numAgents = 1 := rfl
  let i0 : Fin R.numAgents := ⟨0, by omega⟩
  have hsumZ : ∀ f : Fin R.numAgents → ℤ, (∑ i : Fin R.numAgents, f i) = f i0 := fun f ↦
    Finset.sum_eq_single i0 (fun j _ hj ↦
      absurd (Fin.ext (by have := lt_of_lt_of_eq j.isLt hna; omega)) hj)
      (fun h ↦ absurd (Finset.mem_univ _) h)
  have hsumR : ∀ f : Fin R.numAgents → ℝ, (∑ i : Fin R.numAgents, f i) = f i0 := fun f ↦
    Finset.sum_eq_single i0 (fun j _ hj ↦
      absurd (Fin.ext (by have := lt_of_lt_of_eq j.isLt hna; omega)) hj)
      (fun h ↦ absurd (Finset.mem_univ _) h)
  have htot : R.totalSupply = 1 := by
    rw [DetermineWeightRatInstance.mkRep_totalSupply]; rfl
  rw [mem_triangleGrid_iff] at hx
  have htot1 : yesWitnessDetermineWeightRat.totalSupply = 1 := rfl
  rw [htot1] at hx
  have hcases : (a = 0 ∧ b = 0) ∨ (a = 1 ∧ b = 0) ∨ (a = 0 ∧ b = 1) := by omega
  rcases hcases with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
  · rw [show ((0 : ℤ), (0 : ℤ)) = (((0 : ℕ) : ℤ), ((0 : ℕ) : ℤ)) from rfl,
      DetermineWeightRatInstance.valFn_nat,
      show (((0 : ℕ) : ℤ), ((0 : ℕ) : ℤ)) = (0, 0) from rfl,
      AssignmentRep.valuation_zero, triIdx_def]
    simp [yesWitnessDetermineWeightRat]
  · have hm : ((1 : ℤ), (0 : ℤ)) ∈ triangleGrid (R.totalSupply : ℤ) := by
      rw [htot, mem_triangleGrid_iff]; omega
    have hfeas : R.IsFeasibleAlloc (1, 0) (fun _ ↦ (1, 0)) := by
      rw [AssignmentRep.isFeasibleAlloc_def]
      refine ⟨by rw [hsumZ]; rfl, by rw [hsumZ]; rfl, fun i ↦ ?_⟩
      have hi : i.1 = 0 := by have := lt_of_lt_of_eq i.isLt hna; omega
      change 1 + 0 ≤ yesWitnessDetermineWeightRat.supplies[i.1]
      simp [hi, yesWitnessDetermineWeightRat]
    have hge : (1 : ℝ) / 2 ≤ R.valuation (1, 0) := by
      have hle := R.allocWeight_le_valuation hfeas
      rw [AssignmentRep.allocWeight_def, hsumR] at hle
      simpa [R, DetermineWeightRatInstance.mkRep] using hle
    have hle : R.valuation (1, 0) ≤ 1 / 2 := by
      obtain ⟨y, hyfeas, hyval⟩ := R.exists_optimal_alloc hm
      rw [AssignmentRep.isFeasibleAlloc_def, hsumZ, hsumZ] at hyfeas
      have hy1 : (y i0).1 = 1 := by omega
      have hy2 : (y i0).2 = 0 := by omega
      rw [← hyval, AssignmentRep.allocWeight_def, hsumR, hy1, hy2]
      simp [R, DetermineWeightRatInstance.mkRep]
    have hval : R.valuation (1, 0) = 1 / 2 := le_antisymm hle hge
    rw [hval, show ((1 : ℤ), (0 : ℤ)) = (((1 : ℕ) : ℤ), ((0 : ℕ) : ℤ)) from rfl,
      DetermineWeightRatInstance.valFn_nat, triIdx_def]
    simp [yesWitnessDetermineWeightRat]
  · have hm : ((0 : ℤ), (1 : ℤ)) ∈ triangleGrid (R.totalSupply : ℤ) := by
      rw [htot, mem_triangleGrid_iff]; omega
    have hfeas : R.IsFeasibleAlloc (0, 1) (fun _ ↦ (0, 1)) := by
      rw [AssignmentRep.isFeasibleAlloc_def]
      refine ⟨by rw [hsumZ]; rfl, by rw [hsumZ]; rfl, fun i ↦ ?_⟩
      have hi : i.1 = 0 := by have := lt_of_lt_of_eq i.isLt hna; omega
      change 0 + 1 ≤ yesWitnessDetermineWeightRat.supplies[i.1]
      simp [hi, yesWitnessDetermineWeightRat]
    have hge : (1 : ℝ) / 3 ≤ R.valuation (0, 1) := by
      have hle := R.allocWeight_le_valuation hfeas
      rw [AssignmentRep.allocWeight_def, hsumR] at hle
      simpa [R, DetermineWeightRatInstance.mkRep] using hle
    have hle : R.valuation (0, 1) ≤ 1 / 3 := by
      obtain ⟨y, hyfeas, hyval⟩ := R.exists_optimal_alloc hm
      rw [AssignmentRep.isFeasibleAlloc_def, hsumZ, hsumZ] at hyfeas
      have hy1 : (y i0).1 = 0 := by omega
      have hy2 : (y i0).2 = 1 := by omega
      rw [← hyval, AssignmentRep.allocWeight_def, hsumR, hy1, hy2]
      simp [R, DetermineWeightRatInstance.mkRep]
    have hval : R.valuation (0, 1) = 1 / 3 := le_antisymm hle hge
    rw [hval, show ((0 : ℤ), (1 : ℤ)) = (((0 : ℕ) : ℤ), ((1 : ℕ) : ℤ)) from rfl,
      DetermineWeightRatInstance.valFn_nat, triIdx_def]
    simp [yesWitnessDetermineWeightRat]

theorem noWitnessDetermineWeightRat_not_mem :
    noWitnessDetermineWeightRat ∉ determineWeightRatLanguage := by
  rw [mem_determineWeightRatLanguage_iff, DetermineWeightRatInstance.hasWeightRep_def]
  rintro ⟨_, _, _, hval⟩
  have hmem0 : ((0 : ℤ), (0 : ℤ)) ∈
      triangleGrid (noWitnessDetermineWeightRat.totalSupply : ℤ) := by
    rw [mem_triangleGrid_iff]
    have htot : noWitnessDetermineWeightRat.totalSupply = 1 := rfl
    omega
  have h0 := hval (0, 0) hmem0
  rw [AssignmentRep.valuation_zero,
    show ((0 : ℤ), (0 : ℤ)) = (((0 : ℕ) : ℤ), ((0 : ℕ) : ℤ)) from rfl,
    DetermineWeightRatInstance.valFn_nat, triIdx_def] at h0
  simp [noWitnessDetermineWeightRat] at h0

/-! ### Part 2: Binary and Unary Rational Encodings -/

open Turing.MultiTapeTM

/-- Unary encoding of a rational number as `(sign, |num|, den)`. -/
def encRatUnary : ℚ ↪ List Bool where
  toFun q := encPair encBool (encPair encUnary encUnary)
    (decide (q.num < 0), q.num.natAbs, q.den)
  inj' a b h := by
    have hp := (encPair encBool (encPair encUnary encUnary)).injective h
    have hs : decide (a.num < 0) = decide (b.num < 0) := congrArg Prod.fst hp
    have hm : a.num.natAbs = b.num.natAbs := congrArg (Prod.fst ∘ Prod.snd) hp
    have hd : a.den = b.den := congrArg (Prod.snd ∘ Prod.snd) hp
    have hnum : a.num = b.num := by
      have habs : (a.num.natAbs : ℤ) = (b.num.natAbs : ℤ) := congrArg Nat.cast hm
      by_cases ha_neg : a.num < 0 <;> by_cases hb_neg : b.num < 0
      · have h1 := abs_of_neg ha_neg
        have h2 := abs_of_neg hb_neg
        rw [← Int.natCast_natAbs] at h1 h2
        omega
      · simp [ha_neg, hb_neg] at hs
      · simp [ha_neg, hb_neg] at hs
      · have h1 := abs_of_nonneg (not_lt.mp ha_neg)
        have h2 := abs_of_nonneg (not_lt.mp hb_neg)
        rw [← Int.natCast_natAbs] at h1 h2
        omega
    exact Rat.ext hnum hd

/-- Binary multi-tape structure encoding of `DetermineWeightRatInstance`. -/
enc_structure encBinaryDWR : DetermineWeightRatInstance where
  totalSupply : encNat, supplies : (encList encNat), val : (encList encRat)

/-- Unary multi-tape structure encoding of `DetermineWeightRatInstance`. -/
enc_structure encUnaryDWR : DetermineWeightRatInstance where
  totalSupply : encUnary, supplies : (encList encUnary), val : (encList encRatUnary)

/-- Compact binary encoding of `DetermineWeightRatInstance` with binary integers and rationals. -/
def encodeBinaryDetermineWeightRat (I : DetermineWeightRatInstance) : List Bool :=
  encBinaryDWR I

lemma encodeBinaryDetermineWeightRat_def (I : DetermineWeightRatInstance) :
    encodeBinaryDetermineWeightRat I = encBinaryDWR I := by rfl

/-- Prefix-free unary encoding of `DetermineWeightRatInstance` with unary supply, unary agent
supplies, and unary-encoded rational numerator magnitudes and denominators. -/
def encodeUnaryDetermineWeightRat (I : DetermineWeightRatInstance) : List Bool :=
  encUnaryDWR I

lemma encodeUnaryDetermineWeightRat_def (I : DetermineWeightRatInstance) :
    encodeUnaryDetermineWeightRat I = encUnaryDWR I := by rfl

theorem encodeBinaryDetermineWeightRat_injective :
    Function.Injective encodeBinaryDetermineWeightRat :=
  encBinaryDWR.injective

theorem encodeUnaryDetermineWeightRat_injective :
    Function.Injective encodeUnaryDetermineWeightRat :=
  encUnaryDWR.injective

instance instHasCslibBinaryDWR :
    PaperLib.Computability.HasCslibEncoding encodeBinaryDetermineWeightRat encBinaryDWR :=
  PaperLib.Computability.HasCslibEncoding.of_eq fun _ ↦ rfl

instance instHasCslibUnaryDWR :
    PaperLib.Computability.HasCslibEncoding encodeUnaryDetermineWeightRat encUnaryDWR :=
  PaperLib.Computability.HasCslibEncoding.of_eq fun _ ↦ rfl

section PolyTimeHelpers

open ComputableInPolyTime

@[fun_prop]
lemma poly_ratUnary_to_ratBinary :
    ComputableInPolyTime (fun q : ℚ ↦ q) encRatUnary encRat := by
  have heq : (fun q : ℚ ↦ q) = fun q ↦
      Rat.divInt (if decide (q.num < 0) then -(q.num.natAbs : ℤ) else (q.num.natAbs : ℤ))
        (q.den : ℤ) := by
    funext q
    have hnum : (if decide (q.num < 0) then -(q.num.natAbs : ℤ) else (q.num.natAbs : ℤ)) =
        q.num := by
      rw [Int.natCast_natAbs]
      by_cases h : q.num < 0
      · simp [h, abs_of_neg h]
      · simp [h, abs_of_nonneg (not_lt.mp h)]
    rw [hnum, Rat.divInt_eq_div, Int.cast_natCast, Rat.num_div_den]
  rw [heq]
  have hdec : ComputableInPolyTime (fun q : ℚ ↦ (decide (q.num < 0), q.num.natAbs, q.den))
      encRatUnary (encPair encBool (encPair encUnary encUnary)) :=
    of_eq fun _ ↦ rfl
  have hsign : ComputableInPolyTime (fun q : ℚ ↦ decide (q.num < 0)) encRatUnary encBool :=
    (fst encBool (encPair encUnary encUnary)).comp hdec
  have hnumAbs : ComputableInPolyTime (fun q : ℚ ↦ q.num.natAbs) encRatUnary encNat :=
    unary_to_binary.comp ((fst encUnary encUnary).comp
      ((snd encBool (encPair encUnary encUnary)).comp hdec))
  have hden : ComputableInPolyTime (fun q : ℚ ↦ q.den) encRatUnary encUnary :=
    (snd encUnary encUnary).comp ((snd encBool (encPair encUnary encUnary)).comp hdec)
  have hnumInt : ComputableInPolyTime
      (fun q : ℚ ↦ if decide (q.num < 0) then -(q.num.natAbs : ℤ) else (q.num.natAbs : ℤ))
      encRatUnary encIntBin :=
    intBin_signMagnitude' hsign hnumAbs
  have hdenInt : ComputableInPolyTime (fun q : ℚ ↦ (q.den : ℤ)) encRatUnary encIntBin :=
    intBin_natCast_unary.comp hden
  exact rat_divInt' hnumInt hdenInt

/-- Polynomial-time unary-to-binary conversion for `DetermineWeightRatInstance`. -/
theorem computableInPolyTime_unaryToBinary_determineWeightRat :
    _root_.Computability.ComputableInPolyTime encodeUnaryDetermineWeightRat
      encodeBinaryDetermineWeightRat id := by
  refine PaperLib.Computability.computableInPolyTime_of_cslib ?_
  have hs : ComputableInPolyTime (fun I : DetermineWeightRatInstance ↦ I.supplies)
      encUnaryDWR (encList encNat) := by
    have hmap : ComputableInPolyTime
        (fun I : DetermineWeightRatInstance ↦ I.supplies.map fun x : ℕ ↦ x)
        encUnaryDWR (encList encNat) :=
      mapWithInput (by fun_prop) (unary_to_binary.comp (snd encUnaryDWR encUnary))
    simpa only [List.map_id'] using hmap
  have hv : ComputableInPolyTime (fun I : DetermineWeightRatInstance ↦ I.val)
      encUnaryDWR (encList encRat) := by
    have hmap : ComputableInPolyTime
        (fun I : DetermineWeightRatInstance ↦ I.val.map fun q : ℚ ↦ q)
        encUnaryDWR (encList encRat) :=
      mapWithInput (by fun_prop) (poly_ratUnary_to_ratBinary.comp (snd encUnaryDWR encRatUnary))
    simpa only [List.map_id'] using hmap
  have htot : ComputableInPolyTime (fun I : DetermineWeightRatInstance ↦ I.totalSupply)
      encUnaryDWR encNat :=
    unary_to_binary.comp (by fun_prop)
  exact encBinaryDWR_mk_polyTime htot hs hv

end PolyTimeHelpers

/-! ### Part 3: Many-One Reduction from Integer-Table `Determine-Weight` -/

/-- Exact reduction from integer-table `DetermineWeightInstance` to rational-table
`DetermineWeightRatInstance`. When `valPos` and `valNeg` have mismatched lengths (so the input is
not well-formed), the output table is empty to preserve non-membership. -/
def determineWeightToRat (I : DetermineWeightInstance) : DetermineWeightRatInstance where
  totalSupply := I.totalSupply
  supplies := I.supplies
  val := if I.valPos.length = I.valNeg.length then
    (List.range I.valPos.length).map fun i ↦
      ((I.valPos.getD i 0 : ℤ) - (I.valNeg.getD i 0 : ℤ) : ℚ)
  else []

lemma determineWeightToRat_def (I : DetermineWeightInstance) :
    determineWeightToRat I =
      ⟨I.totalSupply, I.supplies,
        if I.valPos.length = I.valNeg.length then
          (List.range I.valPos.length).map fun i ↦
            ((I.valPos.getD i 0 : ℤ) - (I.valNeg.getD i 0 : ℤ) : ℚ)
        else []⟩ := by rfl

private lemma mkRep_valuation_eq (I : DetermineWeightInstance) (hpos : ∀ a ∈ I.supplies, 0 < a)
    (hsum : I.supplies.sum = I.totalSupply) (hΦ : 0 < I.totalSupply)
    (w : Fin I.supplies.length → ℝ × ℝ) {x : ℤ × ℤ} (hx : x ∈ triangleGrid (I.totalSupply : ℤ)) :
    (I.mkRep hpos w).valuation x = ((determineWeightToRat I).mkRep hpos w).valuation x := by
  let R₁ := I.mkRep hpos w
  let R₂ := (determineWeightToRat I).mkRep hpos w
  have h1 : (R₁.totalSupply : ℤ) = (I.totalSupply : ℤ) := by
    exact_mod_cast (I.mkRep_totalSupply hpos w).trans hsum
  have h2 : (R₂.totalSupply : ℤ) = (I.totalSupply : ℤ) := by
    exact_mod_cast ((determineWeightToRat I).mkRep_totalSupply hpos w).trans hsum
  refine eq_on_triangleGrid_of_setTypeIndex_eq (Nat.cast_pos.mpr hΦ)
    (h1 ▸ R₁.isMNaturalConcave_valuation) (h2 ▸ R₂.isMNaturalConcave_valuation)
    R₁.valuation_zero R₂.valuation_zero (fun q ↦ ?_) x hx
  conv_lhs => rw [← h1, I.mkRep_setTypeIndex_maximizerFinset hpos w q]
  conv_rhs => rw [← h2, (determineWeightToRat I).mkRep_setTypeIndex_maximizerFinset hpos w q]
  rfl

/-- Exact many-one reduction equivalence `determineWeightToRat I ∈ determineWeightRatLanguage ↔
I ∈ determineWeightLanguage`. -/
theorem determineWeightToRat_mem_iff (I : DetermineWeightInstance) :
    determineWeightToRat I ∈ determineWeightRatLanguage ↔ I ∈ determineWeightLanguage := by
  rw [mem_determineWeightRatLanguage_iff, mem_determineWeightLanguage_iff,
    DetermineWeightRatInstance.isWellFormed_def, DetermineWeightRatInstance.hasWeightRep_def,
    DetermineWeightInstance.isWellFormed_def, DetermineWeightInstance.hasWeightRep_def]
  constructor
  · intro ⟨hwf, hpos, w, hval⟩
    have hlen_eq : I.valPos.length = I.valNeg.length := by
      by_contra hne
      have hlen0 := hwf.2.2.2
      simp only [determineWeightToRat, ite_eq_right_iff.mpr fun h ↦ absurd h hne,
        List.length_nil] at hlen0
      have hpos_grid := lt_triGridSize I.totalSupply
      omega
    have hlen1 : I.valPos.length = triGridSize I.totalSupply := by
      have hlen := hwf.2.2.2
      simp only [determineWeightToRat, ite_eq_left_iff.mpr fun h ↦ absurd hlen_eq h,
        List.length_map, List.length_range] at hlen
      exact hlen
    have hwfI : 0 < I.totalSupply ∧ (∀ a ∈ I.supplies, 0 < a) ∧
        I.supplies.sum = I.totalSupply ∧
        I.valPos.length = triGridSize I.totalSupply ∧
        I.valNeg.length = triGridSize I.totalSupply :=
      ⟨hwf.1, hwf.2.1, hwf.2.2.1, hlen1, by omega⟩
    refine ⟨hwfI, hpos, w, fun x hx ↦ ?_⟩
    have hx' := hx
    rw [mem_triangleGrid_iff] at hx'
    have hidx : triIdx x.1.toNat x.2.toNat < I.valPos.length := by
      rw [hlen1]
      exact triIdx_lt_triGridSize (by omega)
    have hx_eq : x = (((x.1.toNat : ℕ) : ℤ), ((x.2.toNat : ℕ) : ℤ)) :=
      Prod.ext (Int.toNat_of_nonneg hx'.1).symm (Int.toNat_of_nonneg hx'.2.1).symm
    have hfn : I.valFn x = (determineWeightToRat I).valFn x := by
      rw [hx_eq, DetermineWeightInstance.valFn_nat, DetermineWeightRatInstance.valFn_nat]
      simp only [determineWeightToRat, ite_eq_left_iff.mpr fun h ↦ absurd hlen_eq h,
        List.getD_eq_getElem?_getD, List.getElem?_map, List.getElem?_range hidx, Option.map_some,
        Option.getD_some]
      push_cast; rfl
    rw [hfn, mkRep_valuation_eq I hpos hwf.2.2.1 hwf.1 w hx]
    exact hval x hx
  · intro ⟨hwf, hpos, w, hval⟩
    have hlen_eq : I.valPos.length = I.valNeg.length := by
      rw [hwf.2.2.2.1, hwf.2.2.2.2]
    have hwfR : 0 < (determineWeightToRat I).totalSupply ∧
        (∀ a ∈ (determineWeightToRat I).supplies, 0 < a) ∧
        (determineWeightToRat I).supplies.sum = (determineWeightToRat I).totalSupply ∧
        (determineWeightToRat I).val.length =
          triGridSize (determineWeightToRat I).totalSupply := by
      refine ⟨hwf.1, hwf.2.1, hwf.2.2.1, ?_⟩
      change (if I.valPos.length = I.valNeg.length then
        (List.range I.valPos.length).map _ else []).length = triGridSize I.totalSupply
      rw [ite_eq_left_iff.mpr fun h ↦ absurd hlen_eq h, List.length_map, List.length_range,
        hwf.2.2.2.1]
    refine ⟨hwfR, hpos, w, fun x hx ↦ ?_⟩
    have hx' : 0 ≤ x.1 ∧ 0 ≤ x.2 ∧ x.1 + x.2 ≤ (I.totalSupply : ℤ) := by
      rw [mem_triangleGrid_iff] at hx
      exact hx
    have hidx : triIdx x.1.toNat x.2.toNat < I.valPos.length := by
      rw [hwf.2.2.2.1]
      exact triIdx_lt_triGridSize (by omega)
    have hx_eq : x = (((x.1.toNat : ℕ) : ℤ), ((x.2.toNat : ℕ) : ℤ)) :=
      Prod.ext (Int.toNat_of_nonneg hx'.1).symm (Int.toNat_of_nonneg hx'.2.1).symm
    have hfn : (determineWeightToRat I).valFn x = I.valFn x := by
      rw [hx_eq, DetermineWeightInstance.valFn_nat, DetermineWeightRatInstance.valFn_nat]
      simp only [determineWeightToRat, ite_eq_left_iff.mpr fun h ↦ absurd hlen_eq h,
        List.getD_eq_getElem?_getD, List.getElem?_map, List.getElem?_range hidx, Option.map_some,
        Option.getD_some]
      push_cast; rfl
    rw [hfn, ← mkRep_valuation_eq I hpos hwf.2.2.1 hwf.1 w hx]
    exact hval x hx

private def parseDWRFromNatList (L : List ℕ) : DetermineWeightRatInstance :=
  let totalSupply := L.getD 0 0
  let n := L.getD 1 0
  let m := L.getD 2 0
  let rest := L.drop 3
  let supplies := rest.take n
  let valPos := (rest.drop n).take m
  let valNeg := (rest.drop n).drop m
  ⟨totalSupply, supplies,
    if valPos.length = valNeg.length then
      (List.range valPos.length).map fun i ↦
        ((valPos.getD i 0 : ℤ) - (valNeg.getD i 0 : ℤ) : ℚ)
    else []⟩

private lemma parseDWRFromNatList_toNatList (I : DetermineWeightInstance) :
    parseDWRFromNatList I.toNatList = determineWeightToRat I := by
  have hdrop3 : I.toNatList.drop 3 = I.supplies ++ I.valPos ++ I.valNeg := by
    rw [DetermineWeightInstance.toNatList_def]; simp
  have hn : I.toNatList.getD 1 0 = I.supplies.length := by
    rw [DetermineWeightInstance.toNatList_def]; rfl
  have hm : I.toNatList.getD 2 0 = I.valPos.length := by
    rw [DetermineWeightInstance.toNatList_def]; rfl
  have htot : I.toNatList.getD 0 0 = I.totalSupply := by
    rw [DetermineWeightInstance.toNatList_def]; rfl
  have hsup : (I.toNatList.drop 3).take I.supplies.length = I.supplies := by
    rw [hdrop3, List.append_assoc, List.take_left]
  have hrest_drop : (I.toNatList.drop 3).drop I.supplies.length = I.valPos ++ I.valNeg := by
    rw [hdrop3, List.append_assoc, List.drop_left]
  have hvp : ((I.toNatList.drop 3).drop I.supplies.length).take I.valPos.length = I.valPos := by
    rw [hrest_drop, List.take_left]
  have hvn : ((I.toNatList.drop 3).drop I.supplies.length).drop I.valPos.length = I.valNeg := by
    rw [hrest_drop, List.drop_left]
  simp only [parseDWRFromNatList, determineWeightToRat, htot, hn, hm, hsup, hvp, hvn]

private lemma length_encodeUnaryNatList_to_encList :
    ∀ xs : List ℕ, _root_.Computability.encodeUnaryNatList xs =
      xs.flatMap fun d ↦ List.replicate d true ++ [false] :=
  fun _ ↦ rfl

private instance instHasCslibUnaryNatList :
    PaperLib.Computability.HasCslibEncoding _root_.Computability.encodeUnaryNatList
      (encList encUnary) :=
  PaperLib.Computability.HasCslibEncoding.of_unaryTokenList length_encodeUnaryNatList_to_encList

private def mkIntSubRat (p : ℕ × ℕ) : ℚ :=
  ((p.1 : ℤ) - (p.2 : ℤ) : ℚ)

private lemma encRatUnary_mkIntSubRat (a b : ℕ) :
    encRatUnary (mkIntSubRat (a, b)) =
      encPair encBool (encPair encUnary encUnary)
        (decide (a < b), if a < b then b - a else a - b, 1) := by
  simp only [encRatUnary, mkIntSubRat]
  refine congrArg (encPair encBool (encPair encUnary encUnary)) ?_
  have hnum : (((a : ℤ) - (b : ℤ) : ℚ)).num = (a : ℤ) - (b : ℤ) := by
    rw [← Int.cast_sub]; exact Rat.num_intCast _
  have hden : (((a : ℤ) - (b : ℤ) : ℚ)).den = 1 := by
    rw [← Int.cast_sub]; exact Rat.den_intCast _
  rw [hnum, hden]
  refine Prod.ext ?_ (Prod.ext ?_ rfl)
  · rw [Bool.eq_iff_iff, decide_eq_true_eq, decide_eq_true_eq]; omega
  · have hcast : (((a : ℤ) - (b : ℤ)).natAbs : ℤ) =
        ((if a < b then b - a else a - b : ℕ) : ℤ) := by
      split_ifs with h
      · rw [Int.natCast_natAbs, abs_of_neg (by omega)]; omega
      · rw [Int.natCast_natAbs, abs_of_nonneg (by omega)]; omega
    exact Int.ofNat.inj hcast

section ReductionPolyTime

open ComputableInPolyTime

private lemma poly_mkIntSubRat :
    ComputableInPolyTime mkIntSubRat (encPair encUnary encUnary) encRatUnary := by
  have hpair : ComputableInPolyTime
      (fun p : ℕ × ℕ ↦ (decide (p.1 < p.2), if p.1 < p.2 then p.2 - p.1 else p.1 - p.2, 1))
      (encPair encUnary encUnary) (encPair encBool (encPair encUnary encUnary)) := by
    fun_prop
  exact hpair.of_enc_eq fun p ↦ by rw [← encRatUnary_mkIntSubRat p.1 p.2]

/-- The reduction `determineWeightToRat` is computable in polynomial time under
`(encodeUnaryDetermineWeight, encodeUnaryDetermineWeightRat)`. -/
theorem computableInPolyTime_determineWeightToRat :
    _root_.Computability.ComputableInPolyTime encodeUnaryDetermineWeight
      encodeUnaryDetermineWeightRat determineWeightToRat := by
  have hparse : _root_.Computability.ComputableInPolyTime
      _root_.Computability.encodeUnaryNatList encodeUnaryDetermineWeightRat
      parseDWRFromNatList := by
    refine PaperLib.Computability.computableInPolyTime_of_cslib ?_
    have htot : ComputableInPolyTime (fun L : List ℕ ↦ L.getD 0 0) (encList encUnary) encUnary :=
      by fun_prop
    have hrest : ComputableInPolyTime (fun L : List ℕ ↦ L.drop 3) (encList encUnary)
        (encList encUnary) := by fun_prop
    have hn : ComputableInPolyTime (fun L : List ℕ ↦ L.getD 1 0) (encList encUnary) encUnary :=
      by fun_prop
    have hm : ComputableInPolyTime (fun L : List ℕ ↦ L.getD 2 0) (encList encUnary) encUnary :=
      by fun_prop
    have hsup : ComputableInPolyTime (fun L : List ℕ ↦ (L.drop 3).take (L.getD 1 0))
        (encList encUnary) (encList encUnary) := by fun_prop
    have hvp : ComputableInPolyTime
        (fun L : List ℕ ↦ ((L.drop 3).drop (L.getD 1 0)).take (L.getD 2 0))
        (encList encUnary) (encList encUnary) := by fun_prop
    have hvn : ComputableInPolyTime
        (fun L : List ℕ ↦ ((L.drop 3).drop (L.getD 1 0)).drop (L.getD 2 0))
        (encList encUnary) (encList encUnary) := by fun_prop
    have hvplen : ComputableInPolyTime
        (fun L : List ℕ ↦ (((L.drop 3).drop (L.getD 1 0)).take (L.getD 2 0)).length)
        (encList encUnary) encUnary := (length_list encUnary).comp hvp
    have hvnlen : ComputableInPolyTime
        (fun L : List ℕ ↦ (((L.drop 3).drop (L.getD 1 0)).drop (L.getD 2 0)).length)
        (encList encUnary) encUnary := (length_list encUnary).comp hvn
    have hcond : ComputableInPolyTime
        (fun L : List ℕ ↦ decide (
          (((L.drop 3).drop (L.getD 1 0)).take (L.getD 2 0)).length =
          (((L.drop 3).drop (L.getD 1 0)).drop (L.getD 2 0)).length))
        (encList encUnary) encBool := by
      have heq : (fun L : List ℕ ↦ decide (
          (((L.drop 3).drop (L.getD 1 0)).take (L.getD 2 0)).length =
          (((L.drop 3).drop (L.getD 1 0)).drop (L.getD 2 0)).length)) =
          fun L ↦ ((((L.drop 3).drop (L.getD 1 0)).take (L.getD 2 0)).length ==
            (((L.drop 3).drop (L.getD 1 0)).drop (L.getD 2 0)).length) := by
        funext L; rw [Bool.eq_iff_iff, decide_eq_true_eq, beq_iff_eq]
      rw [heq]
      exact unary_beq hvplen hvnlen
    have hmap : ComputableInPolyTime
        (fun L : List ℕ ↦
          (List.range (((L.drop 3).drop (L.getD 1 0)).take (L.getD 2 0)).length).map fun i ↦
            mkIntSubRat ((((L.drop 3).drop (L.getD 1 0)).take (L.getD 2 0)).getD i 0,
              (((L.drop 3).drop (L.getD 1 0)).drop (L.getD 2 0)).getD i 0))
        (encList encUnary) (encList encRatUnary) := by
      have hbody : ComputableInPolyTime (fun z : List ℕ × ℕ ↦
          mkIntSubRat ((((z.1.drop 3).drop (z.1.getD 1 0)).take (z.1.getD 2 0)).getD z.2 0,
            (((z.1.drop 3).drop (z.1.getD 1 0)).drop (z.1.getD 2 0)).getD z.2 0))
          (encPair (encList encUnary) encUnary) encRatUnary := by
        have h1 : ComputableInPolyTime (fun z : List ℕ × ℕ ↦
            (((z.1.drop 3).drop (z.1.getD 1 0)).take (z.1.getD 2 0)).getD z.2 0)
            (encPair (encList encUnary) encUnary) encUnary :=
          listGetDWithInput (hvp.comp (fst (encList encUnary) encUnary))
            (snd (encList encUnary) encUnary) 0
        have h2 : ComputableInPolyTime (fun z : List ℕ × ℕ ↦
            (((z.1.drop 3).drop (z.1.getD 1 0)).drop (z.1.getD 2 0)).getD z.2 0)
            (encPair (encList encUnary) encUnary) encUnary :=
          listGetDWithInput (hvn.comp (fst (encList encUnary) encUnary))
            (snd (encList encUnary) encUnary) 0
        exact poly_mkIntSubRat.comp (h1.prod h2)
      exact mapWithInput (by fun_prop) hbody
    have hval : ComputableInPolyTime (fun L : List ℕ ↦
        if (((L.drop 3).drop (L.getD 1 0)).take (L.getD 2 0)).length =
            (((L.drop 3).drop (L.getD 1 0)).drop (L.getD 2 0)).length then
          (List.range (((L.drop 3).drop (L.getD 1 0)).take (L.getD 2 0)).length).map fun i ↦
            (((((L.drop 3).drop (L.getD 1 0)).take (L.getD 2 0)).getD i 0 : ℤ) -
              ((((L.drop 3).drop (L.getD 1 0)).drop (L.getD 2 0)).getD i 0 : ℤ) : ℚ)
        else []) (encList encUnary) (encList encRatUnary) := by
      have heq : (fun L : List ℕ ↦
          if (((L.drop 3).drop (L.getD 1 0)).take (L.getD 2 0)).length =
              (((L.drop 3).drop (L.getD 1 0)).drop (L.getD 2 0)).length then
            (List.range (((L.drop 3).drop (L.getD 1 0)).take (L.getD 2 0)).length).map fun i ↦
              (((((L.drop 3).drop (L.getD 1 0)).take (L.getD 2 0)).getD i 0 : ℤ) -
                ((((L.drop 3).drop (L.getD 1 0)).drop (L.getD 2 0)).getD i 0 : ℤ) : ℚ)
          else []) = fun L ↦
          if decide ((((L.drop 3).drop (L.getD 1 0)).take (L.getD 2 0)).length =
              (((L.drop 3).drop (L.getD 1 0)).drop (L.getD 2 0)).length) then
            (List.range (((L.drop 3).drop (L.getD 1 0)).take (L.getD 2 0)).length).map fun i ↦
              mkIntSubRat ((((L.drop 3).drop (L.getD 1 0)).take (L.getD 2 0)).getD i 0,
                (((L.drop 3).drop (L.getD 1 0)).drop (L.getD 2 0)).getD i 0)
          else [] := by
        funext L; simp [mkIntSubRat]
      rw [heq]
      exact ComputableInPolyTime.ite hcond hmap (by fun_prop)
    have hparseEq : parseDWRFromNatList = fun L ↦
        ⟨L.getD 0 0, (L.drop 3).take (L.getD 1 0),
          if (((L.drop 3).drop (L.getD 1 0)).take (L.getD 2 0)).length =
              (((L.drop 3).drop (L.getD 1 0)).drop (L.getD 2 0)).length then
            (List.range (((L.drop 3).drop (L.getD 1 0)).take (L.getD 2 0)).length).map fun i ↦
              (((((L.drop 3).drop (L.getD 1 0)).take (L.getD 2 0)).getD i 0 : ℤ) -
                ((((L.drop 3).drop (L.getD 1 0)).drop (L.getD 2 0)).getD i 0 : ℤ) : ℚ)
          else []⟩ := by
      funext L; rfl
    rw [hparseEq]
    exact encUnaryDWR_mk_polyTime htot hsup hval
  exact PaperLib.Computability.computableInPolyTime_reencode_along hparse
    DetermineWeightInstance.toNatList encodeUnaryDetermineWeight_def fun I ↦ by
      rw [parseDWRFromNatList_toNatList]

end ReductionPolyTime

/-- Polynomial-time many-one reduction from `determineWeightLanguage` to
`determineWeightRatLanguage` in unary encoding. -/
theorem polyTimeManyOneReducible_determineWeight_determineWeightRat :
    PolyTimeManyOneReducible encodeUnaryDetermineWeight encodeUnaryDetermineWeightRat
      determineWeightLanguage determineWeightRatLanguage :=
  polyTimeManyOneReducible_iff.mpr ⟨determineWeightToRat, computableInPolyTime_determineWeightToRat,
    fun I ↦ (determineWeightToRat_mem_iff I).symm⟩

/-- `determineWeightRatLanguage` is strongly $\mathrm{NP}$-hard under
`encodeUnaryDetermineWeightRat`. -/
theorem determineWeightRatLanguage_isStronglyNPHard :
    IsStronglyNPHard encodeUnaryDetermineWeightRat determineWeightRatLanguage :=
  IsStronglyNPHard.of_threeSAT_reducible
    ((polyTimeManyOneReducible_threeSAT_threePartition.trans
        polyTimeManyOneReducible_threePartition_determineWeight).trans
      polyTimeManyOneReducible_determineWeight_determineWeightRat)

/-! ### Part 4: Rational `Determine-Opt-Weight` and Strong $\mathrm{NP}$-Hardness (Corollary 3.4) -/

/-- Rational-table decision version of `Determine-Opt-Weight`: a rational base instance
`base : DetermineWeightRatInstance` together with a rational distance threshold `threshold : ℚ`. -/
@[ext]
structure DetermineOptWeightRatInstance where
  /-- Underlying rational function table and supply instance. -/
  base : DetermineWeightRatInstance
  /-- Rational upper bound on the approximation distance $\|f - g\|$. -/
  threshold : ℚ
  deriving DecidableEq, Repr

private enc_structure encBinaryDOWR : DetermineOptWeightRatInstance where
  base : encBinaryDWR, threshold : encRat

private enc_structure encUnaryDOWR : DetermineOptWeightRatInstance where
  base : encUnaryDWR, threshold : encRatUnary

/-- Compact binary encoding of `DetermineOptWeightRatInstance`. -/
def encodeBinaryDetermineOptWeightRat (I : DetermineOptWeightRatInstance) : List Bool :=
  encBinaryDOWR I

/-- Prefix-free unary encoding of `DetermineOptWeightRatInstance`. -/
def encodeUnaryDetermineOptWeightRat (I : DetermineOptWeightRatInstance) : List Bool :=
  encUnaryDOWR I

theorem encodeBinaryDetermineOptWeightRat_injective :
    Function.Injective encodeBinaryDetermineOptWeightRat :=
  encBinaryDOWR.injective

theorem encodeUnaryDetermineOptWeightRat_injective :
    Function.Injective encodeUnaryDetermineOptWeightRat :=
  encUnaryDOWR.injective

private instance instHasCslibBinaryDOWR :
    PaperLib.Computability.HasCslibEncoding encodeBinaryDetermineOptWeightRat encBinaryDOWR :=
  PaperLib.Computability.HasCslibEncoding.of_eq fun _ ↦ rfl

private instance instHasCslibUnaryDOWR :
    PaperLib.Computability.HasCslibEncoding encodeUnaryDetermineOptWeightRat encUnaryDOWR :=
  PaperLib.Computability.HasCslibEncoding.of_eq fun _ ↦ rfl

/-- Polynomial-time unary-to-binary conversion for `DetermineOptWeightRatInstance`. -/
theorem computableInPolyTime_unaryToBinary_determineOptWeightRat :
    _root_.Computability.ComputableInPolyTime encodeUnaryDetermineOptWeightRat
      encodeBinaryDetermineOptWeightRat id := by
  refine PaperLib.Computability.computableInPolyTime_of_cslib ?_
  have hbase : Turing.MultiTapeTM.ComputableInPolyTime
      (fun I : DetermineOptWeightRatInstance ↦ I.base) encUnaryDOWR encBinaryDWR := by
    have hcomp : Turing.MultiTapeTM.ComputableInPolyTime
        (fun I : DetermineWeightRatInstance ↦ I) encUnaryDWR encBinaryDWR := by
      have hs : Turing.MultiTapeTM.ComputableInPolyTime
          (fun I : DetermineWeightRatInstance ↦ I.supplies) encUnaryDWR (encList encNat) := by
        have hmap : Turing.MultiTapeTM.ComputableInPolyTime
            (fun I : DetermineWeightRatInstance ↦ I.supplies.map fun x : ℕ ↦ x)
            encUnaryDWR (encList encNat) :=
          Turing.MultiTapeTM.ComputableInPolyTime.mapWithInput (by fun_prop)
            (Turing.MultiTapeTM.ComputableInPolyTime.unary_to_binary.comp
              (Turing.MultiTapeTM.ComputableInPolyTime.snd encUnaryDWR encUnary))
        simpa only [List.map_id'] using hmap
      have hv : Turing.MultiTapeTM.ComputableInPolyTime
          (fun I : DetermineWeightRatInstance ↦ I.val) encUnaryDWR (encList encRat) := by
        have hmap : Turing.MultiTapeTM.ComputableInPolyTime
            (fun I : DetermineWeightRatInstance ↦ I.val.map fun q : ℚ ↦ q)
            encUnaryDWR (encList encRat) :=
          Turing.MultiTapeTM.ComputableInPolyTime.mapWithInput (by fun_prop)
            (poly_ratUnary_to_ratBinary.comp
              (Turing.MultiTapeTM.ComputableInPolyTime.snd encUnaryDWR encRatUnary))
        simpa only [List.map_id'] using hmap
      have htot : Turing.MultiTapeTM.ComputableInPolyTime
          (fun I : DetermineWeightRatInstance ↦ I.totalSupply) encUnaryDWR encNat :=
        Turing.MultiTapeTM.ComputableInPolyTime.unary_to_binary.comp (by fun_prop)
      exact encBinaryDWR_mk_polyTime htot hs hv
    exact hcomp.comp (by fun_prop)
  have hthr : Turing.MultiTapeTM.ComputableInPolyTime
      (fun I : DetermineOptWeightRatInstance ↦ I.threshold) encUnaryDOWR encRat :=
    poly_ratUnary_to_ratBinary.comp (by fun_prop)
  exact encBinaryDOWR_mk_polyTime hbase hthr

/-- Decision language for rational-table `Determine-Opt-Weight` under the $\ell_1$-norm. -/
def determineOptWeightRatL1Language : Set DetermineOptWeightRatInstance :=
  {I | I.base.IsWellFormed ∧
    ∃ (hpos : ∀ a ∈ I.base.supplies, 0 < a) (w : Fin I.base.supplies.length → ℝ × ℝ),
      l1Dist (I.base.totalSupply : ℤ) (I.base.mkRep hpos w).valuation I.base.valFn ≤
        (I.threshold : ℝ)}

@[simp] lemma mem_determineOptWeightRatL1Language_iff {I : DetermineOptWeightRatInstance} :
    I ∈ determineOptWeightRatL1Language ↔
      I.base.IsWellFormed ∧
        ∃ (hpos : ∀ a ∈ I.base.supplies, 0 < a) (w : Fin I.base.supplies.length → ℝ × ℝ),
          l1Dist (I.base.totalSupply : ℤ) (I.base.mkRep hpos w).valuation I.base.valFn ≤
            (I.threshold : ℝ) := by rfl

/-- Decision language for rational-table `Determine-Opt-Weight` under the $\ell_\infty$-norm. -/
def determineOptWeightRatLinfLanguage : Set DetermineOptWeightRatInstance :=
  {I | I.base.IsWellFormed ∧
    ∃ (hpos : ∀ a ∈ I.base.supplies, 0 < a) (w : Fin I.base.supplies.length → ℝ × ℝ),
      linfDist (I.base.totalSupply : ℤ) (I.base.mkRep hpos w).valuation I.base.valFn ≤
        (I.threshold : ℝ)}

@[simp] lemma mem_determineOptWeightRatLinfLanguage_iff {I : DetermineOptWeightRatInstance} :
    I ∈ determineOptWeightRatLinfLanguage ↔
      I.base.IsWellFormed ∧
        ∃ (hpos : ∀ a ∈ I.base.supplies, 0 < a) (w : Fin I.base.supplies.length → ℝ × ℝ),
          linfDist (I.base.totalSupply : ℤ) (I.base.mkRep hpos w).valuation I.base.valFn ≤
            (I.threshold : ℝ) := by rfl

/-- Zero-threshold reduction from rational `Determine-Weight` to rational `Determine-Opt-Weight`.
-/
def determineWeightRatToOptWeight (I : DetermineWeightRatInstance) :
    DetermineOptWeightRatInstance :=
  ⟨I, 0⟩

lemma determineWeightRatToOptWeight_def (I : DetermineWeightRatInstance) :
    determineWeightRatToOptWeight I = ⟨I, 0⟩ := by rfl

/-- Exact reduction equivalence for rational `Determine-Opt-Weight` under the $\ell_1$-norm. -/
theorem determineWeightRatToOptWeight_mem_L1_iff (I : DetermineWeightRatInstance) :
    determineWeightRatToOptWeight I ∈ determineOptWeightRatL1Language ↔
      I ∈ determineWeightRatLanguage := by
  simp only [mem_determineOptWeightRatL1Language_iff, determineWeightRatToOptWeight_def,
    mem_determineWeightRatLanguage_iff, DetermineWeightRatInstance.hasWeightRep_def,
    Rat.cast_zero]
  constructor
  · rintro ⟨hwf, hpos, w, hle⟩
    have h0 : l1Dist (I.totalSupply : ℤ) (I.mkRep hpos w).valuation I.valFn = 0 :=
      le_antisymm hle (l1Dist_nonneg _ _ _)
    rw [l1Dist_eq_zero_iff] at h0
    exact ⟨hwf, hpos, w, fun x hx ↦ (h0 x hx).symm⟩
  · rintro ⟨hwf, hpos, w, heq⟩
    refine ⟨hwf, hpos, w, ?_⟩
    have h0 : l1Dist (I.totalSupply : ℤ) (I.mkRep hpos w).valuation I.valFn = 0 :=
      (l1Dist_eq_zero_iff _ _ _).mpr fun x hx ↦ (heq x hx).symm
    rw [h0]

/-- Exact reduction equivalence for rational `Determine-Opt-Weight` under the $\ell_\infty$-norm. -/
theorem determineWeightRatToOptWeight_mem_Linf_iff (I : DetermineWeightRatInstance) :
    determineWeightRatToOptWeight I ∈ determineOptWeightRatLinfLanguage ↔
      I ∈ determineWeightRatLanguage := by
  simp only [mem_determineOptWeightRatLinfLanguage_iff, determineWeightRatToOptWeight_def,
    mem_determineWeightRatLanguage_iff, DetermineWeightRatInstance.hasWeightRep_def,
    Rat.cast_zero]
  constructor
  · rintro ⟨hwf, hpos, w, hle⟩
    have h0 : linfDist (I.totalSupply : ℤ) (I.mkRep hpos w).valuation I.valFn = 0 :=
      le_antisymm hle (linfDist_nonneg _ _ _)
    rw [linfDist_eq_zero_iff (Int.natCast_nonneg _)] at h0
    exact ⟨hwf, hpos, w, fun x hx ↦ (h0 x hx).symm⟩
  · rintro ⟨hwf, hpos, w, heq⟩
    refine ⟨hwf, hpos, w, ?_⟩
    have h0 : linfDist (I.totalSupply : ℤ) (I.mkRep hpos w).valuation I.valFn = 0 :=
      (linfDist_eq_zero_iff (Int.natCast_nonneg _) _ _).mpr fun x hx ↦ (heq x hx).symm
    rw [h0]

/-- The zero-threshold reduction `determineWeightRatToOptWeight` is computable in polynomial time
under `(encodeUnaryDetermineWeightRat, encodeUnaryDetermineOptWeightRat)`. -/
theorem computableInPolyTime_determineWeightRatToOptWeight :
    _root_.Computability.ComputableInPolyTime encodeUnaryDetermineWeightRat
      encodeUnaryDetermineOptWeightRat determineWeightRatToOptWeight := by
  refine PaperLib.Computability.computableInPolyTime_of_cslib ?_
  exact encUnaryDOWR_mk_polyTime
    (Turing.MultiTapeTM.ComputableInPolyTime.id' (encIn := encUnaryDWR))
    (Turing.MultiTapeTM.ComputableInPolyTime.const (0 : ℚ) (encOut := encRatUnary))

/-- **Corollary 3.4 (rational-table $\ell_1$-norm)**: `determineOptWeightRatL1Language` is
strongly $\mathrm{NP}$-hard under `encodeUnaryDetermineOptWeightRat`. -/
theorem determineOptWeightRatL1Language_isStronglyNPHard :
    IsStronglyNPHard encodeUnaryDetermineOptWeightRat determineOptWeightRatL1Language :=
  IsStronglyNPHard.of_threeSAT_reducible
    (((polyTimeManyOneReducible_threeSAT_threePartition.trans
        polyTimeManyOneReducible_threePartition_determineWeight).trans
      polyTimeManyOneReducible_determineWeight_determineWeightRat).trans
      (polyTimeManyOneReducible_iff.mpr
        ⟨determineWeightRatToOptWeight, computableInPolyTime_determineWeightRatToOptWeight,
          fun I ↦ (determineWeightRatToOptWeight_mem_L1_iff I).symm⟩))

/-- **Corollary 3.4 (rational-table $\ell_\infty$-norm)**: `determineOptWeightRatLinfLanguage` is
strongly $\mathrm{NP}$-hard under `encodeUnaryDetermineOptWeightRat`. -/
theorem determineOptWeightRatLinfLanguage_isStronglyNPHard :
    IsStronglyNPHard encodeUnaryDetermineOptWeightRat determineOptWeightRatLinfLanguage :=
  IsStronglyNPHard.of_threeSAT_reducible
    (((polyTimeManyOneReducible_threeSAT_threePartition.trans
        polyTimeManyOneReducible_threePartition_determineWeight).trans
      polyTimeManyOneReducible_determineWeight_determineWeightRat).trans
      (polyTimeManyOneReducible_iff.mpr
        ⟨determineWeightRatToOptWeight, computableInPolyTime_determineWeightRatToOptWeight,
          fun I ↦ (determineWeightRatToOptWeight_mem_Linf_iff I).symm⟩))

end Papers.arxiv_2406_06152
