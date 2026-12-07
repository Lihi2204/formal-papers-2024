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

public import Papers.arxiv_2406_06152.RationalHardness

import Papers.arxiv_2406_06152.LPPolyTime
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Fold
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Int.Binary
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.List
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.Binary
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Rat
import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.List.Size
import CslibFrontier.Tactic.PolyTime

/-!
# Binary $\mathrm{NP}$ Membership & Strong $\mathrm{NP}$-Completeness of Rational `Determine-Weight`

Proves unconditional $\mathrm{NP}$ membership (`determineWeightRatLanguage_inNP_binary`,
`determineWeightRatLanguage_inNP_unary`) and strong $\mathrm{NP}$-completeness (Theorem 3.3,
`determineWeightRatLanguage_isStronglyNPComplete`) for rational-table `Determine-Weight`
(`DetermineWeightRatInstance`) via lower-triangle slope certificates verified in polynomial time on
multi-tape Turing machines under standard Lean axioms.
-/

public section

namespace Papers.arxiv_2406_06152

open Computability
open Turing.MultiTapeTM

private def parseUnaryStep (st : List ℕ × ℕ) (b : Bool) : List ℕ × ℕ :=
  if b then (st.1, st.2 + 1) else (st.1 ++ [st.2], 0)

private def parseUnaryTokens (wBits : List Bool) : List ℕ :=
  (wBits.foldl parseUnaryStep ([], 0)).1

private lemma length_encList_encUnary (l : List ℕ) :
    (encList encUnary l).length = 2 * l.sum + l.length := by
  induction l with
  | nil => simp
  | cons a l ih =>
    rw [encList_cons, List.length_append, length_frame, encUnary_apply, List.length_replicate,
      List.sum_cons, List.length_cons, ih]
    omega

private lemma foldl_parseUnaryStep_inv (bs : List Bool) (acc : List ℕ × ℕ) :
    let r := bs.foldl parseUnaryStep acc
    r.1.sum + r.1.length + r.2 = acc.1.sum + acc.1.length + acc.2 + bs.length := by
  induction bs generalizing acc with
  | nil => simp
  | cons b bs ih =>
    dsimp only
    rw [List.foldl_cons, ih (parseUnaryStep acc b)]
    cases b <;> simp [parseUnaryStep] <;> omega

private lemma foldl_parseUnaryStep_replicate (d : ℕ) (acc : List ℕ) (k : ℕ) :
    (List.replicate d true).foldl parseUnaryStep (acc, k) = (acc, k + d) := by
  induction d generalizing k with
  | zero => simp
  | succ d ih =>
    rw [List.replicate_succ, List.foldl_cons]
    simp only [parseUnaryStep, ↓reduceIte]
    rw [ih (k + 1)]
    ring_nf

private lemma parseUnaryTokens_flatMap (wList : List ℕ) :
    parseUnaryTokens (wList.flatMap fun d ↦ List.replicate d true ++ [false]) = wList := by
  have h : ∀ (l : List ℕ) (acc : List ℕ),
      (l.flatMap fun d ↦ List.replicate d true ++ [false]).foldl parseUnaryStep (acc, 0) =
        (acc ++ l, 0) := by
    intro l
    induction l with
    | nil => intro acc; simp
    | cons d l ih =>
      intro acc
      simp only [List.flatMap_cons, List.foldl_append, foldl_parseUnaryStep_replicate, zero_add,
        List.foldl_cons, List.foldl_nil, parseUnaryStep, Bool.false_eq_true, ↓reduceIte]
      rw [ih (acc ++ [d]), List.append_assoc, List.singleton_append]
  rw [parseUnaryTokens, h wList []]
  simp

private lemma length_encodeBinaryDetermineWeightRat_ge (I : DetermineWeightRatInstance) :
    4 * I.val.length ≤ (encodeBinaryDetermineWeightRat I).length ∧
    I.supplies.length ≤ (encodeBinaryDetermineWeightRat I).length := by
  have hval_le : (encList encRat I.val).length ≤ (encodeBinaryDetermineWeightRat I).length := by
    rw [encodeBinaryDetermineWeightRat_def, encBinaryDWR_apply]
    exact le_trans (length_le_encPair_right (encList encNat) (encList encRat) (I.supplies, I.val))
      (length_le_encPair_right encNat (encPair (encList encNat) (encList encRat))
        (I.totalSupply, (I.supplies, I.val)))
  have hsup_le : (encList encNat I.supplies).length ≤
      (encodeBinaryDetermineWeightRat I).length := by
    rw [encodeBinaryDetermineWeightRat_def, encBinaryDWR_apply]
    exact le_trans (length_le_encPair_left (encList encNat) (encList encRat) (I.supplies, I.val))
      (length_le_encPair_right encNat (encPair (encList encNat) (encList encRat))
        (I.totalSupply, (I.supplies, I.val)))
  have hval4 : ∀ l : List ℚ, 4 * l.length ≤ (encList encRat l).length := by
    intro l
    induction l with
    | nil => simp
    | cons q qs ih =>
      rw [encList_cons, List.length_append, length_frame, List.length_cons]
      have hq := four_le_length_encRat q
      omega
  have hsup1 : ∀ l : List ℕ, l.length ≤ (encList encNat l).length := by
    intro l
    induction l with
    | nil => simp
    | cons a as ih =>
      rw [encList_cons, List.length_append, length_frame, List.length_cons]
      omega
  exact ⟨(hval4 I.val).trans hval_le, (hsup1 I.supplies).trans hsup_le⟩

private def dwrQ (I : DetermineWeightRatInstance) (x y : ℕ) : ℚ :=
  I.val.getD (triIdx x y) 0

private def dwrSumLe (I : DetermineWeightRatInstance) (u₁ v₁ u₂ v₂ u₃ v₃ u₄ v₄ : ℕ) : Bool :=
  decide (dwrQ I u₁ v₁ + dwrQ I u₂ v₂ ≤ dwrQ I u₃ v₃ + dwrQ I u₄ v₄)

private def dwrDiffEq (I : DetermineWeightRatInstance) (u₁ v₁ u₂ v₂ u₃ v₃ u₄ v₄ : ℕ) : Bool :=
  decide (dwrQ I u₁ v₁ - dwrQ I u₂ v₂ = dwrQ I u₃ v₃ - dwrQ I u₄ v₄)

private def dwrLocalIneqAt (I : DetermineWeightRatInstance) (k h : ℕ) : Bool :=
  dwrSumLe I k h (k + 1) (h + 1) (k + 1) h k (h + 1) &&
  dwrSumLe I k (h + 1) (k + 2) h (k + 1) (h + 1) (k + 1) h &&
  dwrSumLe I (k + 1) h k (h + 2) (k + 1) (h + 1) k (h + 1)

private def dwrLowerEqLower (I : DetermineWeightRatInstance) (a₁ b₁ a₂ b₂ : ℕ) : Bool :=
  dwrDiffEq I (a₁ + 1) b₁ a₁ b₁ (a₂ + 1) b₂ a₂ b₂ &&
  dwrDiffEq I a₁ (b₁ + 1) a₁ b₁ a₂ (b₂ + 1) a₂ b₂

private def dwrUpperEqLower (I : DetermineWeightRatInstance) (a₁ b₁ a₂ b₂ : ℕ) : Bool :=
  dwrDiffEq I (a₁ + 1) (b₁ + 1) a₁ (b₁ + 1) (a₂ + 1) b₂ a₂ b₂ &&
  dwrDiffEq I (a₁ + 1) (b₁ + 1) (a₁ + 1) b₁ a₂ (b₂ + 1) a₂ b₂

private def dwRatVerify (I : DetermineWeightRatInstance) (wBits : List Bool) : Bool :=
  let Φ := min I.val.length I.totalSupply
  let n := I.supplies.length
  let m := I.val.length
  let tokens := parseUnaryTokens wBits
  let cWF :=
    decide (0 < Φ) &&
    decide (m = triGridSize Φ) &&
    (I.supplies.all fun a ↦ decide (0 < a)) &&
    decide (I.supplies.sum = I.totalSupply)
  let cValZero := decide (dwrQ I 0 0 = 0)
  let cLocal :=
    if decide (Φ < 2) then true
    else (gridPairs (Φ - 2)).all fun kh ↦ dwrLocalIneqAt I kh.1 kh.2
  let cWit :=
    (List.range n).all fun i ↦
      decide (tokens.getD (2 * i) 0 + tokens.getD (2 * i + 1) 0 + 1 ≤ Φ)
  let cLowerMatch :=
    (gridPairs (Φ - 1)).all fun ab ↦
      let lowerCnt := ((gridPairs (Φ - 1)).filter fun s ↦
        dwrLowerEqLower I s.1 s.2 ab.1 ab.2).length
      let upperCnt :=
        if decide (Φ < 2) then 0
        else ((gridPairs (Φ - 2)).filter fun s ↦
          dwrUpperEqLower I s.1 s.2 ab.1 ab.2).length
      let supSum := ((List.range n).map fun i ↦
        if dwrLowerEqLower I (tokens.getD (2 * i) 0) (tokens.getD (2 * i + 1) 0) ab.1 ab.2 then
          I.supplies.getD i 0
        else 0).sum
      decide (lowerCnt = upperCnt + supSum)
  let cUpperCover :=
    if decide (Φ < 2) then true
    else (gridPairs (Φ - 2)).all fun ab ↦
      (gridPairs (Φ - 1)).any fun cd ↦ dwrUpperEqLower I ab.1 ab.2 cd.1 cd.2
  ((((cWF && cValZero) && cLocal) && cWit) && cLowerMatch) && cUpperCover

section VerifyPolyTime

open ComputableInPolyTime

attribute [local fun_prop] poly_triGridSize poly_triIdx poly_gridPairs

@[local fun_prop]
private lemma poly_allWithInput {α γ : Type} {encA : α ↪ List Bool} {encIn : γ ↪ List Bool}
    {test : γ → α → Bool} {list : γ → List α}
    (hlist : ComputableInPolyTime list encIn (encList encA))
    (htest : ComputableInPolyTime (fun p : γ × α ↦ test p.1 p.2)
      (encPair encIn encA) encBool) :
    ComputableInPolyTime (fun x ↦ (list x).all (test x)) encIn encBool :=
  allWith htest id' hlist

@[local fun_prop]
private lemma poly_binaryEq {α : Type} {encIn : α ↪ List Bool} {left right : α → ℕ}
    (hleft : ComputableInPolyTime left encIn encNat)
    (hright : ComputableInPolyTime right encIn encNat) :
    ComputableInPolyTime (fun a ↦ decide (left a = right a)) encIn encBool := by
  have heq : (fun a ↦ decide (left a = right a)) =
      fun a ↦ !(decide (left a < right a)) && !(decide (right a < left a)) := by
    funext a
    cases h : decide (left a = right a)
    · simp_all; omega
    · simp_all
  rw [heq]
  fun_prop

@[local fun_prop]
private lemma poly_parseUnaryStep :
    ComputableInPolyTime (fun p : (List ℕ × ℕ) × Bool ↦ parseUnaryStep p.1 p.2)
      (encPair (encPair (encList encUnary) encUnary) encBool)
      (encPair (encList encUnary) encUnary) := by
  unfold parseUnaryStep
  fun_prop

private lemma poly_parseUnaryTokens_id :
    ComputableInPolyTime parseUnaryTokens encBits (encList encUnary) := by
  have hB : PolyBounded (fun w : List Bool ↦ (encBits w).length) (fun w ↦ 4 * w.length + 1) :=
    PolyBounded.of_forall_le 4 1 fun w ↦ by simp only [encBits_apply, pow_one]; omega
  have hfold : ComputableInPolyTime (fun w : List Bool ↦ w.foldl parseUnaryStep ([], 0))
      encBits (encPair (encList encUnary) encUnary) := by
    refine foldl' (encA := encBool) (encL := encBits)
      (encB := encPair (encList encUnary) encUnary)
      (hlist := id') (hinit := by fun_prop) (hstep := poly_parseUnaryStep) hB fun w i hi ↦ ?_
    have hinv := foldl_parseUnaryStep_inv (w.take i) ([], 0)
    dsimp only at hinv
    rw [List.sum_nil, List.length_nil, zero_add, add_zero, zero_add, List.length_take] at hinv
    rw [length_encPair, length_encList_encUnary, encUnary_apply, List.length_replicate]
    omega
  exact (fst (encList encUnary) encUnary).comp hfold

@[local fun_prop]
private lemma poly_parseUnaryTokens {α : Type} {encIn : α ↪ List Bool} {w : α → List Bool}
    (hw : ComputableInPolyTime w encIn encBits) :
    ComputableInPolyTime (fun x ↦ parseUnaryTokens (w x)) encIn (encList encUnary) :=
  poly_parseUnaryTokens_id.comp hw

@[local fun_prop]
private lemma poly_dwrValLength {α : Type} {encIn : α ↪ List Bool}
    {fI : α → DetermineWeightRatInstance}
    (hfI : ComputableInPolyTime fI encIn encBinaryDWR) :
    ComputableInPolyTime (fun a ↦ (fI a).val.length) encIn encUnary :=
  (length_list encRat).comp (by fun_prop)

@[local fun_prop]
private lemma poly_dwrSuppliesLength {α : Type} {encIn : α ↪ List Bool}
    {fI : α → DetermineWeightRatInstance}
    (hfI : ComputableInPolyTime fI encIn encBinaryDWR) :
    ComputableInPolyTime (fun a ↦ (fI a).supplies.length) encIn encUnary :=
  (length_list encNat).comp (by fun_prop)

@[local fun_prop]
private lemma poly_dwrPhi {α : Type} {encIn : α ↪ List Bool}
    {fI : α → DetermineWeightRatInstance}
    (hfI : ComputableInPolyTime fI encIn encBinaryDWR) :
    ComputableInPolyTime (fun a ↦ min (fI a).val.length (fI a).totalSupply) encIn encUnary :=
  binary_min_unary' (poly_dwrValLength hfI) (by fun_prop)

@[local fun_prop]
private lemma poly_dwrQ {α : Type} {encIn : α ↪ List Bool}
    {fI : α → DetermineWeightRatInstance} {x y : α → ℕ}
    (hfI : ComputableInPolyTime fI encIn encBinaryDWR)
    (hx : ComputableInPolyTime x encIn encUnary)
    (hy : ComputableInPolyTime y encIn encUnary) :
    ComputableInPolyTime (fun a ↦ dwrQ (fI a) (x a) (y a)) encIn encRat := by
  unfold dwrQ
  fun_prop

@[local fun_prop]
private lemma poly_dwrSumLe {α : Type} {encIn : α ↪ List Bool}
    {fI : α → DetermineWeightRatInstance} {u₁ v₁ u₂ v₂ u₃ v₃ u₄ v₄ : α → ℕ}
    (hfI : ComputableInPolyTime fI encIn encBinaryDWR)
    (h1 : ComputableInPolyTime u₁ encIn encUnary) (h2 : ComputableInPolyTime v₁ encIn encUnary)
    (h3 : ComputableInPolyTime u₂ encIn encUnary) (h4 : ComputableInPolyTime v₂ encIn encUnary)
    (h5 : ComputableInPolyTime u₃ encIn encUnary) (h6 : ComputableInPolyTime v₃ encIn encUnary)
    (h7 : ComputableInPolyTime u₄ encIn encUnary) (h8 : ComputableInPolyTime v₄ encIn encUnary) :
    ComputableInPolyTime (fun a ↦ dwrSumLe (fI a) (u₁ a) (v₁ a) (u₂ a) (v₂ a)
      (u₃ a) (v₃ a) (u₄ a) (v₄ a)) encIn encBool := by
  unfold dwrSumLe
  fun_prop

@[local fun_prop]
private lemma poly_dwrDiffEq {α : Type} {encIn : α ↪ List Bool}
    {fI : α → DetermineWeightRatInstance} {u₁ v₁ u₂ v₂ u₃ v₃ u₄ v₄ : α → ℕ}
    (hfI : ComputableInPolyTime fI encIn encBinaryDWR)
    (h1 : ComputableInPolyTime u₁ encIn encUnary) (h2 : ComputableInPolyTime v₁ encIn encUnary)
    (h3 : ComputableInPolyTime u₂ encIn encUnary) (h4 : ComputableInPolyTime v₂ encIn encUnary)
    (h5 : ComputableInPolyTime u₃ encIn encUnary) (h6 : ComputableInPolyTime v₃ encIn encUnary)
    (h7 : ComputableInPolyTime u₄ encIn encUnary) (h8 : ComputableInPolyTime v₄ encIn encUnary) :
    ComputableInPolyTime (fun a ↦ dwrDiffEq (fI a) (u₁ a) (v₁ a) (u₂ a) (v₂ a)
      (u₃ a) (v₃ a) (u₄ a) (v₄ a)) encIn encBool := by
  unfold dwrDiffEq
  fun_prop

@[local fun_prop]
private lemma poly_dwrLocalIneqAt {α : Type} {encIn : α ↪ List Bool}
    {fI : α → DetermineWeightRatInstance} {k h : α → ℕ}
    (hfI : ComputableInPolyTime fI encIn encBinaryDWR)
    (hk : ComputableInPolyTime k encIn encUnary)
    (hh : ComputableInPolyTime h encIn encUnary) :
    ComputableInPolyTime (fun a ↦ dwrLocalIneqAt (fI a) (k a) (h a)) encIn encBool := by
  unfold dwrLocalIneqAt
  fun_prop

@[local fun_prop]
private lemma poly_dwrLowerEqLower {α : Type} {encIn : α ↪ List Bool}
    {fI : α → DetermineWeightRatInstance} {a₁ b₁ a₂ b₂ : α → ℕ}
    (hfI : ComputableInPolyTime fI encIn encBinaryDWR)
    (h1 : ComputableInPolyTime a₁ encIn encUnary) (h2 : ComputableInPolyTime b₁ encIn encUnary)
    (h3 : ComputableInPolyTime a₂ encIn encUnary) (h4 : ComputableInPolyTime b₂ encIn encUnary) :
    ComputableInPolyTime (fun a ↦ dwrLowerEqLower (fI a) (a₁ a) (b₁ a) (a₂ a) (b₂ a))
      encIn encBool := by
  unfold dwrLowerEqLower
  fun_prop

@[local fun_prop]
private lemma poly_dwrUpperEqLower {α : Type} {encIn : α ↪ List Bool}
    {fI : α → DetermineWeightRatInstance} {a₁ b₁ a₂ b₂ : α → ℕ}
    (hfI : ComputableInPolyTime fI encIn encBinaryDWR)
    (h1 : ComputableInPolyTime a₁ encIn encUnary) (h2 : ComputableInPolyTime b₁ encIn encUnary)
    (h3 : ComputableInPolyTime a₂ encIn encUnary) (h4 : ComputableInPolyTime b₂ encIn encUnary) :
    ComputableInPolyTime (fun a ↦ dwrUpperEqLower (fI a) (a₁ a) (b₁ a) (a₂ a) (b₂ a))
      encIn encBool := by
  unfold dwrUpperEqLower
  fun_prop

private lemma dwRatVerify_poly_multiTape :
    ComputableInPolyTime (fun p : DetermineWeightRatInstance × List Bool ↦ dwRatVerify p.1 p.2)
      (encPair encBinaryDWR encBits) encBool := by
  have hPhi : ComputableInPolyTime
      (fun p : DetermineWeightRatInstance × List Bool ↦ min p.1.val.length p.1.totalSupply)
      (encPair encBinaryDWR encBits) encUnary := by fun_prop
  have hm : ComputableInPolyTime
      (fun p : DetermineWeightRatInstance × List Bool ↦ p.1.val.length)
      (encPair encBinaryDWR encBits) encUnary := by fun_prop
  have hn : ComputableInPolyTime
      (fun p : DetermineWeightRatInstance × List Bool ↦ p.1.supplies.length)
      (encPair encBinaryDWR encBits) encUnary := by fun_prop
  have htok : ComputableInPolyTime
      (fun p : DetermineWeightRatInstance × List Bool ↦ parseUnaryTokens p.2)
      (encPair encBinaryDWR encBits) (encList encUnary) := by fun_prop
  have hcWF : ComputableInPolyTime (fun p : DetermineWeightRatInstance × List Bool ↦
      decide (0 < min p.1.val.length p.1.totalSupply) &&
      decide (p.1.val.length = triGridSize (min p.1.val.length p.1.totalSupply)) &&
      (p.1.supplies.all fun a ↦ decide (0 < a)) &&
      decide (p.1.supplies.sum = p.1.totalSupply))
      (encPair encBinaryDWR encBits) encBool := by
    have h1 : ComputableInPolyTime (fun p : DetermineWeightRatInstance × List Bool ↦
        decide (0 < min p.1.val.length p.1.totalSupply))
        (encPair encBinaryDWR encBits) encBool := unary_lt' (by fun_prop) hPhi
    have h2 : ComputableInPolyTime (fun p : DetermineWeightRatInstance × List Bool ↦
        decide (p.1.val.length = triGridSize (min p.1.val.length p.1.totalSupply)))
        (encPair encBinaryDWR encBits) encBool := by
      have heq : (fun p : DetermineWeightRatInstance × List Bool ↦
          decide (p.1.val.length = triGridSize (min p.1.val.length p.1.totalSupply))) =
          fun p ↦ (p.1.val.length == triGridSize (min p.1.val.length p.1.totalSupply)) := by
        funext p; rw [Bool.eq_iff_iff, decide_eq_true_eq, beq_iff_eq]
      rw [heq]
      exact unary_beq hm (poly_triGridSize hPhi)
    have hsup : ComputableInPolyTime (fun p : DetermineWeightRatInstance × List Bool ↦
        p.1.supplies) (encPair encBinaryDWR encBits) (encList encNat) := by fun_prop
    have hlt0 : ComputableInPolyTime (fun p : (DetermineWeightRatInstance × List Bool) × ℕ ↦
        decide (0 < p.2)) (encPair (encPair encBinaryDWR encBits) encNat) encBool :=
      binary_lt' (by fun_prop) (by fun_prop)
    have h3 : ComputableInPolyTime (fun p : DetermineWeightRatInstance × List Bool ↦
        p.1.supplies.all fun a ↦ decide (0 < a))
        (encPair encBinaryDWR encBits) encBool :=
      poly_allWithInput hsup hlt0
    have hsum_sup : ComputableInPolyTime (fun p : DetermineWeightRatInstance × List Bool ↦
        p.1.supplies.sum) (encPair encBinaryDWR encBits) encNat :=
      binary_sum.comp hsup
    have htot : ComputableInPolyTime (fun p : DetermineWeightRatInstance × List Bool ↦
        p.1.totalSupply) (encPair encBinaryDWR encBits) encNat := by fun_prop
    have h4 : ComputableInPolyTime (fun p : DetermineWeightRatInstance × List Bool ↦
        decide (p.1.supplies.sum = p.1.totalSupply))
        (encPair encBinaryDWR encBits) encBool :=
      poly_binaryEq hsum_sup htot
    exact bool_and.comp ((bool_and.comp ((bool_and.comp (h1.prod h2)).prod h3)).prod h4)
  have hcValZero : ComputableInPolyTime (fun p : DetermineWeightRatInstance × List Bool ↦
      decide (dwrQ p.1 0 0 = 0)) (encPair encBinaryDWR encBits) encBool := by fun_prop
  have hcLocal : ComputableInPolyTime (fun p : DetermineWeightRatInstance × List Bool ↦
      if decide (min p.1.val.length p.1.totalSupply < 2) then true
      else (gridPairs (min p.1.val.length p.1.totalSupply - 2)).all fun kh ↦
        dwrLocalIneqAt p.1 kh.1 kh.2) (encPair encBinaryDWR encBits) encBool := by
    have h2 : ComputableInPolyTime (fun _ : DetermineWeightRatInstance × List Bool ↦ (2 : ℕ))
        (encPair encBinaryDWR encBits) encUnary := by fun_prop
    have hcond : ComputableInPolyTime (fun p : DetermineWeightRatInstance × List Bool ↦
        decide (min p.1.val.length p.1.totalSupply < 2))
        (encPair encBinaryDWR encBits) encBool := unary_lt' hPhi h2
    have hgp := poly_gridPairs (unary_sub' hPhi h2)
    have htest : ComputableInPolyTime
        (fun z : (DetermineWeightRatInstance × List Bool) × (ℕ × ℕ) ↦
          dwrLocalIneqAt z.1.1 z.2.1 z.2.2)
        (encPair (encPair encBinaryDWR encBits) (encPair encUnary encUnary)) encBool := by fun_prop
    have hall := poly_allWithInput
        (test := fun (p : DetermineWeightRatInstance × List Bool) (kh : ℕ × ℕ) ↦
          dwrLocalIneqAt p.1 kh.1 kh.2)
        hgp htest
    exact ite hcond (by fun_prop) hall
  have hcWit : ComputableInPolyTime (fun p : DetermineWeightRatInstance × List Bool ↦
      (List.range p.1.supplies.length).all fun i ↦
        decide ((parseUnaryTokens p.2).getD (2 * i) 0 +
          (parseUnaryTokens p.2).getD (2 * i + 1) 0 + 1 ≤
            min p.1.val.length p.1.totalSupply))
      (encPair encBinaryDWR encBits) encBool := by
    have hrange : ComputableInPolyTime (fun p : DetermineWeightRatInstance × List Bool ↦
        List.range p.1.supplies.length) (encPair encBinaryDWR encBits) (encList encUnary) := by
      fun_prop
    have htest : ComputableInPolyTime (fun z : (DetermineWeightRatInstance × List Bool) × ℕ ↦
        decide ((parseUnaryTokens z.1.2).getD (2 * z.2) 0 +
          (parseUnaryTokens z.1.2).getD (2 * z.2 + 1) 0 + 1 ≤
            min z.1.1.val.length z.1.1.totalSupply))
        (encPair (encPair encBinaryDWR encBits) encUnary) encBool := by
      have hPhi' : ComputableInPolyTime (fun z : (DetermineWeightRatInstance × List Bool) × ℕ ↦
          min z.1.1.val.length z.1.1.totalSupply)
          (encPair (encPair encBinaryDWR encBits) encUnary) encUnary :=
        hPhi.comp (fst (encPair encBinaryDWR encBits) encUnary)
      fun_prop
    exact poly_allWithInput hrange htest
  have hcLowerMatch : ComputableInPolyTime (fun p : DetermineWeightRatInstance × List Bool ↦
      (gridPairs (min p.1.val.length p.1.totalSupply - 1)).all fun ab ↦
        decide (((gridPairs (min p.1.val.length p.1.totalSupply - 1)).filter fun s ↦
            dwrLowerEqLower p.1 s.1 s.2 ab.1 ab.2).length =
          (if decide (min p.1.val.length p.1.totalSupply < 2) then 0
           else ((gridPairs (min p.1.val.length p.1.totalSupply - 2)).filter fun s ↦
             dwrUpperEqLower p.1 s.1 s.2 ab.1 ab.2).length) +
          ((List.range p.1.supplies.length).map fun i ↦
            if dwrLowerEqLower p.1 ((parseUnaryTokens p.2).getD (2 * i) 0)
                ((parseUnaryTokens p.2).getD (2 * i + 1) 0) ab.1 ab.2 then
              p.1.supplies.getD i 0
            else 0).sum))
      (encPair encBinaryDWR encBits) encBool := by
    have h1c : ComputableInPolyTime (fun _ : DetermineWeightRatInstance × List Bool ↦ (1 : ℕ))
        (encPair encBinaryDWR encBits) encUnary := by fun_prop
    have hgp1 := poly_gridPairs (unary_sub' hPhi h1c)
    have hbody : ComputableInPolyTime
        (fun z : (DetermineWeightRatInstance × List Bool) × (ℕ × ℕ) ↦
          decide (((gridPairs (min z.1.1.val.length z.1.1.totalSupply - 1)).filter fun s ↦
              dwrLowerEqLower z.1.1 s.1 s.2 z.2.1 z.2.2).length =
            (if decide (min z.1.1.val.length z.1.1.totalSupply < 2) then 0
             else ((gridPairs (min z.1.1.val.length z.1.1.totalSupply - 2)).filter fun s ↦
               dwrUpperEqLower z.1.1 s.1 s.2 z.2.1 z.2.2).length) +
            ((List.range z.1.1.supplies.length).map fun i ↦
              if dwrLowerEqLower z.1.1 ((parseUnaryTokens z.1.2).getD (2 * i) 0)
                  ((parseUnaryTokens z.1.2).getD (2 * i + 1) 0) z.2.1 z.2.2 then
                z.1.1.supplies.getD i 0
              else 0).sum))
        (encPair (encPair encBinaryDWR encBits) (encPair encUnary encUnary)) encBool := by
      have hPhiZ : ComputableInPolyTime
          (fun z : (DetermineWeightRatInstance × List Bool) × (ℕ × ℕ) ↦
            min z.1.1.val.length z.1.1.totalSupply)
          (encPair (encPair encBinaryDWR encBits) (encPair encUnary encUnary)) encUnary :=
        hPhi.comp (fst (encPair encBinaryDWR encBits) (encPair encUnary encUnary))
      have h1z : ComputableInPolyTime
          (fun _ : (DetermineWeightRatInstance × List Bool) × (ℕ × ℕ) ↦ (1 : ℕ))
          (encPair (encPair encBinaryDWR encBits) (encPair encUnary encUnary)) encUnary := by
        fun_prop
      have h2z : ComputableInPolyTime
          (fun _ : (DetermineWeightRatInstance × List Bool) × (ℕ × ℕ) ↦ (2 : ℕ))
          (encPair (encPair encBinaryDWR encBits) (encPair encUnary encUnary)) encUnary := by
        fun_prop
      have hlow : ComputableInPolyTime
          (fun z : (DetermineWeightRatInstance × List Bool) × (ℕ × ℕ) ↦
            ((gridPairs (min z.1.1.val.length z.1.1.totalSupply - 1)).filter fun s ↦
              dwrLowerEqLower z.1.1 s.1 s.2 z.2.1 z.2.2).length)
          (encPair (encPair encBinaryDWR encBits) (encPair encUnary encUnary)) encUnary := by
        have hgpz := poly_gridPairs (unary_sub' hPhiZ h1z)
        have hpred : ComputableInPolyTime
            (fun w : ((DetermineWeightRatInstance × List Bool) × (ℕ × ℕ)) × (ℕ × ℕ) ↦
              dwrLowerEqLower w.1.1.1 w.2.1 w.2.2 w.1.2.1 w.1.2.2)
            (encPair (encPair (encPair encBinaryDWR encBits) (encPair encUnary encUnary))
              (encPair encUnary encUnary)) encBool := by fun_prop
        have hfilt := filterWithInput
            (test := fun (z : (DetermineWeightRatInstance × List Bool) × (ℕ × ℕ)) (s : ℕ × ℕ) ↦
              dwrLowerEqLower z.1.1 s.1 s.2 z.2.1 z.2.2)
            hgpz hpred
        exact (length_list (encPair encUnary encUnary)).comp hfilt
      have hupp : ComputableInPolyTime
          (fun z : (DetermineWeightRatInstance × List Bool) × (ℕ × ℕ) ↦
            if decide (min z.1.1.val.length z.1.1.totalSupply < 2) then 0
            else ((gridPairs (min z.1.1.val.length z.1.1.totalSupply - 2)).filter fun s ↦
              dwrUpperEqLower z.1.1 s.1 s.2 z.2.1 z.2.2).length)
          (encPair (encPair encBinaryDWR encBits) (encPair encUnary encUnary)) encUnary := by
        have hcond : ComputableInPolyTime
            (fun z : (DetermineWeightRatInstance × List Bool) × (ℕ × ℕ) ↦
              decide (min z.1.1.val.length z.1.1.totalSupply < 2))
            (encPair (encPair encBinaryDWR encBits) (encPair encUnary encUnary)) encBool :=
          unary_lt' hPhiZ h2z
        have hgpz := poly_gridPairs (unary_sub' hPhiZ h2z)
        have hpred : ComputableInPolyTime
            (fun w : ((DetermineWeightRatInstance × List Bool) × (ℕ × ℕ)) × (ℕ × ℕ) ↦
              dwrUpperEqLower w.1.1.1 w.2.1 w.2.2 w.1.2.1 w.1.2.2)
            (encPair (encPair (encPair encBinaryDWR encBits) (encPair encUnary encUnary))
              (encPair encUnary encUnary)) encBool := by fun_prop
        have hfilt := filterWithInput
            (test := fun (z : (DetermineWeightRatInstance × List Bool) × (ℕ × ℕ)) (s : ℕ × ℕ) ↦
              dwrUpperEqLower z.1.1 s.1 s.2 z.2.1 z.2.2)
            hgpz hpred
        have hlen := (length_list (encPair encUnary encUnary)).comp hfilt
        have h0z : ComputableInPolyTime
            (fun _ : (DetermineWeightRatInstance × List Bool) × (ℕ × ℕ) ↦ (0 : ℕ))
            (encPair (encPair encBinaryDWR encBits) (encPair encUnary encUnary)) encUnary := by
          fun_prop
        exact ite hcond h0z hlen
      have hsum : ComputableInPolyTime
          (fun z : (DetermineWeightRatInstance × List Bool) × (ℕ × ℕ) ↦
            ((List.range z.1.1.supplies.length).map fun i ↦
              if dwrLowerEqLower z.1.1 ((parseUnaryTokens z.1.2).getD (2 * i) 0)
                  ((parseUnaryTokens z.1.2).getD (2 * i + 1) 0) z.2.1 z.2.2 then
                z.1.1.supplies.getD i 0
              else 0).sum)
          (encPair (encPair encBinaryDWR encBits) (encPair encUnary encUnary)) encNat := by
        have hmap : ComputableInPolyTime
            (fun z : (DetermineWeightRatInstance × List Bool) × (ℕ × ℕ) ↦
              (List.range z.1.1.supplies.length).map fun i ↦
                if dwrLowerEqLower z.1.1 ((parseUnaryTokens z.1.2).getD (2 * i) 0)
                    ((parseUnaryTokens z.1.2).getD (2 * i + 1) 0) z.2.1 z.2.2 then
                  z.1.1.supplies.getD i 0
                else 0)
            (encPair (encPair encBinaryDWR encBits) (encPair encUnary encUnary))
            (encList encNat) := by
          have hrange : ComputableInPolyTime
              (fun z : (DetermineWeightRatInstance × List Bool) × (ℕ × ℕ) ↦
                List.range z.1.1.supplies.length)
              (encPair (encPair encBinaryDWR encBits) (encPair encUnary encUnary))
              (encList encUnary) := by fun_prop
          have hel : ComputableInPolyTime
              (fun w : ((DetermineWeightRatInstance × List Bool) × (ℕ × ℕ)) × ℕ ↦
                if dwrLowerEqLower w.1.1.1 ((parseUnaryTokens w.1.1.2).getD (2 * w.2) 0)
                    ((parseUnaryTokens w.1.1.2).getD (2 * w.2 + 1) 0) w.1.2.1 w.1.2.2 then
                  w.1.1.1.supplies.getD w.2 0
                else 0)
              (encPair (encPair (encPair encBinaryDWR encBits) (encPair encUnary encUnary))
                encUnary)
              encNat := by
            have hcond : ComputableInPolyTime
                (fun w : ((DetermineWeightRatInstance × List Bool) × (ℕ × ℕ)) × ℕ ↦
                  dwrLowerEqLower w.1.1.1 ((parseUnaryTokens w.1.1.2).getD (2 * w.2) 0)
                    ((parseUnaryTokens w.1.1.2).getD (2 * w.2 + 1) 0) w.1.2.1 w.1.2.2)
                (encPair (encPair (encPair encBinaryDWR encBits) (encPair encUnary encUnary))
                  encUnary) encBool := by fun_prop
            have hget : ComputableInPolyTime
                (fun w : ((DetermineWeightRatInstance × List Bool) × (ℕ × ℕ)) × ℕ ↦
                  w.1.1.1.supplies.getD w.2 0)
                (encPair (encPair (encPair encBinaryDWR encBits) (encPair encUnary encUnary))
                  encUnary) encNat := by fun_prop
            have h0w : ComputableInPolyTime
                (fun _ : ((DetermineWeightRatInstance × List Bool) × (ℕ × ℕ)) × ℕ ↦ (0 : ℕ))
                (encPair (encPair (encPair encBinaryDWR encBits) (encPair encUnary encUnary))
                  encUnary) encNat := by fun_prop
            exact ite hcond hget h0w
          exact mapWithInput hrange hel
        exact binary_sum.comp hmap
      exact poly_binaryEq (unary_to_binary.comp hlow)
        (binary_add' (unary_to_binary.comp hupp) hsum)
    exact poly_allWithInput hgp1 hbody
  have hcUpperCover : ComputableInPolyTime (fun p : DetermineWeightRatInstance × List Bool ↦
      if decide (min p.1.val.length p.1.totalSupply < 2) then true
      else (gridPairs (min p.1.val.length p.1.totalSupply - 2)).all fun ab ↦
        (gridPairs (min p.1.val.length p.1.totalSupply - 1)).any fun cd ↦
          dwrUpperEqLower p.1 ab.1 ab.2 cd.1 cd.2)
      (encPair encBinaryDWR encBits) encBool := by
    have h2 : ComputableInPolyTime (fun _ : DetermineWeightRatInstance × List Bool ↦ (2 : ℕ))
        (encPair encBinaryDWR encBits) encUnary := by fun_prop
    have hcond : ComputableInPolyTime (fun p : DetermineWeightRatInstance × List Bool ↦
        decide (min p.1.val.length p.1.totalSupply < 2))
        (encPair encBinaryDWR encBits) encBool := unary_lt' hPhi h2
    have hgp2 := poly_gridPairs (unary_sub' hPhi h2)
    have hbody : ComputableInPolyTime
        (fun z : (DetermineWeightRatInstance × List Bool) × (ℕ × ℕ) ↦
          (gridPairs (min z.1.1.val.length z.1.1.totalSupply - 1)).any fun cd ↦
            dwrUpperEqLower z.1.1 z.2.1 z.2.2 cd.1 cd.2)
        (encPair (encPair encBinaryDWR encBits) (encPair encUnary encUnary)) encBool := by
      have hPhiZ : ComputableInPolyTime
          (fun z : (DetermineWeightRatInstance × List Bool) × (ℕ × ℕ) ↦
            min z.1.1.val.length z.1.1.totalSupply)
          (encPair (encPair encBinaryDWR encBits) (encPair encUnary encUnary)) encUnary :=
        hPhi.comp (fst (encPair encBinaryDWR encBits) (encPair encUnary encUnary))
      have h1z : ComputableInPolyTime
          (fun _ : (DetermineWeightRatInstance × List Bool) × (ℕ × ℕ) ↦ (1 : ℕ))
          (encPair (encPair encBinaryDWR encBits) (encPair encUnary encUnary)) encUnary := by
        fun_prop
      have hgp1z := poly_gridPairs (unary_sub' hPhiZ h1z)
      have hpred : ComputableInPolyTime
          (fun w : ((DetermineWeightRatInstance × List Bool) × (ℕ × ℕ)) × (ℕ × ℕ) ↦
            dwrUpperEqLower w.1.1.1 w.1.2.1 w.1.2.2 w.2.1 w.2.2)
          (encPair (encPair (encPair encBinaryDWR encBits) (encPair encUnary encUnary))
            (encPair encUnary encUnary)) encBool := by fun_prop
      exact anyWithInput hgp1z hpred
    exact ite hcond (by fun_prop) (poly_allWithInput hgp2 hbody)
  exact bool_and.comp ((bool_and.comp ((bool_and.comp ((bool_and.comp
    ((bool_and.comp (hcWF.prod hcValZero)).prod hcLocal)).prod hcWit)).prod
    hcLowerMatch)).prod hcUpperCover)

private lemma dwRatVerify_poly :
    _root_.Computability.ComputableInPolyTime
      (encodeProdList encodeBinaryDetermineWeightRat (id : List Bool → List Bool))
      encodeBool (fun p ↦ dwRatVerify p.1 p.2) :=
  PaperLib.Computability.computableInPolyTime_of_cslib dwRatVerify_poly_multiTape

end VerifyPolyTime

private lemma dwrSumLe_iff (I : DetermineWeightRatInstance)
    {u₁ v₁ u₂ v₂ u₃ v₃ u₄ v₄ : ℕ} :
    dwrSumLe I u₁ v₁ u₂ v₂ u₃ v₃ u₄ v₄ = true ↔
      I.valFn (u₁, v₁) + I.valFn (u₂, v₂) ≤ I.valFn (u₃, v₃) + I.valFn (u₄, v₄) := by
  rw [dwrSumLe, decide_eq_true_eq]
  simp only [DetermineWeightRatInstance.valFn_nat, dwrQ]
  exact_mod_cast Iff.rfl

private lemma dwrDiffEq_iff (I : DetermineWeightRatInstance)
    {u₁ v₁ u₂ v₂ u₃ v₃ u₄ v₄ : ℕ} :
    dwrDiffEq I u₁ v₁ u₂ v₂ u₃ v₃ u₄ v₄ = true ↔
      I.valFn (u₁, v₁) - I.valFn (u₂, v₂) = I.valFn (u₃, v₃) - I.valFn (u₄, v₄) := by
  rw [dwrDiffEq, decide_eq_true_eq]
  simp only [DetermineWeightRatInstance.valFn_nat, dwrQ]
  exact_mod_cast Iff.rfl

private lemma dwrLowerEqLower_iff (I : DetermineWeightRatInstance) {a₁ b₁ a₂ b₂ : ℕ} :
    dwrLowerEqLower I a₁ b₁ a₂ b₂ = true ↔
      lowerTriSlope I.valFn (a₁ : ℤ) (b₁ : ℤ) = lowerTriSlope I.valFn (a₂ : ℤ) (b₂ : ℤ) := by
  simp only [dwrLowerEqLower, Bool.and_eq_true, dwrDiffEq_iff]
  rw [lowerTriSlope_def, lowerTriSlope_def, delta1_def, delta2_def, delta1_def, delta2_def,
    Prod.ext_iff]
  push_cast; rfl

private lemma dwrUpperEqLower_iff (I : DetermineWeightRatInstance) {a₁ b₁ a₂ b₂ : ℕ} :
    dwrUpperEqLower I a₁ b₁ a₂ b₂ = true ↔
      upperTriSlope I.valFn (a₁ : ℤ) (b₁ : ℤ) = lowerTriSlope I.valFn (a₂ : ℤ) (b₂ : ℤ) := by
  simp only [dwrUpperEqLower, Bool.and_eq_true, dwrDiffEq_iff]
  rw [upperTriSlope_def, lowerTriSlope_def, delta1_def, delta2_def, delta1_def, delta2_def,
    Prod.ext_iff]
  push_cast; rfl

private lemma card_filter_triangleGrid_eq_length_filter_gridPairs (m : ℕ)
    (P : ℤ × ℤ → Prop) [DecidablePred P] :
    ((triangleGrid (m : ℤ)).filter P).card =
      ((gridPairs m).filter fun p ↦ decide (P ((p.1 : ℤ), (p.2 : ℤ)))).length := by
  have hsum := sum_triangleGrid_eq_sum_gridPairs m (fun x ↦ if P x then (1 : ℕ) else 0)
  rw [← Finset.card_filter] at hsum
  rw [hsum]
  clear hsum
  induction gridPairs m with
  | nil => simp
  | cons p ps ih =>
    simp only [List.map_cons, List.sum_cons, List.filter_cons]
    by_cases hp : P ((p.1 : ℤ), (p.2 : ℤ))
    · simp [hp, ih]; omega
    · simp [hp, ih]

private lemma dwr_countLower_eq (I : DetermineWeightRatInstance) (hΦ : 0 < I.totalSupply)
    {q : ℝ × ℝ} {a₀ b₀ : ℕ} (hq : lowerTriSlope I.valFn (a₀ : ℤ) (b₀ : ℤ) = q) :
    ((gridPairs (I.totalSupply - 1)).filter fun s ↦
      dwrLowerEqLower I s.1 s.2 a₀ b₀).length =
    ((triangleGrid ((I.totalSupply : ℤ) - 1)).filter fun x ↦
      lowerTriSlope I.valFn x.1 x.2 = q).card := by
  have hm : ((I.totalSupply - 1 : ℕ) : ℤ) = (I.totalSupply : ℤ) - 1 := by omega
  rw [← hm, card_filter_triangleGrid_eq_length_filter_gridPairs]
  congr 1
  refine List.filter_congr fun p _ ↦ ?_
  rw [Bool.eq_iff_iff]
  simp only [decide_eq_true_eq, dwrLowerEqLower_iff, hq]

private lemma dwr_countUpper_eq (I : DetermineWeightRatInstance)
    {q : ℝ × ℝ} {a₀ b₀ : ℕ} (hq : lowerTriSlope I.valFn (a₀ : ℤ) (b₀ : ℤ) = q) :
    (if I.totalSupply < 2 then 0
     else ((gridPairs (I.totalSupply - 2)).filter fun s ↦
       dwrUpperEqLower I s.1 s.2 a₀ b₀).length) =
    ((triangleGrid ((I.totalSupply : ℤ) - 2)).filter fun x ↦
      upperTriSlope I.valFn x.1 x.2 = q).card := by
  by_cases hlt : I.totalSupply < 2
  · have hemp : triangleGrid ((I.totalSupply : ℤ) - 2) = ∅ := by
      ext ⟨x, y⟩; simp only [Finset.notMem_empty, iff_false, mem_triangleGrid_iff]; omega
    simp [hlt, hemp]
  · have hm : ((I.totalSupply - 2 : ℕ) : ℤ) = (I.totalSupply : ℤ) - 2 := by omega
    simp only [hlt, ↓reduceIte]
    rw [← hm, card_filter_triangleGrid_eq_length_filter_gridPairs]
    congr 1
    refine List.filter_congr fun p _ ↦ ?_
    rw [Bool.eq_iff_iff]
    simp only [decide_eq_true_eq, dwrUpperEqLower_iff, hq]

private lemma dwr_sumSupplyMatch_eq (I : DetermineWeightRatInstance) (tokens : List ℕ)
    (w : Fin I.supplies.length → ℝ × ℝ)
    (hslope : ∀ i : Fin I.supplies.length,
      lowerTriSlope I.valFn (tokens.getD (2 * i.1) 0 : ℤ)
        (tokens.getD (2 * i.1 + 1) 0 : ℤ) = w i)
    {a₀ b₀ : ℕ} {q : ℝ × ℝ} (hq : lowerTriSlope I.valFn (a₀ : ℤ) (b₀ : ℤ) = q) :
    ((List.range I.supplies.length).map fun i ↦
      if dwrLowerEqLower I (tokens.getD (2 * i) 0) (tokens.getD (2 * i + 1) 0) a₀ b₀ then
        I.supplies.getD i 0
      else 0).sum =
    ∑ i : Fin I.supplies.length, if q = w i then I.supplies[i.1] else 0 := by
  have hsum : ∀ n (hn : n ≤ I.supplies.length),
      ((List.range n).map fun i ↦
        if dwrLowerEqLower I (tokens.getD (2 * i) 0) (tokens.getD (2 * i + 1) 0) a₀ b₀ then
          I.supplies.getD i 0
        else 0).sum =
      ∑ i ∈ Finset.range n,
        if hi : i < I.supplies.length then
          if q = w ⟨i, hi⟩ then I.supplies[i]'hi else 0
        else 0 := by
    intro n hn
    induction n with
    | zero => simp
    | succ n ih =>
      have hn_lt : n < I.supplies.length := by omega
      rw [List.range_succ, List.map_append, List.map_singleton, List.sum_append, List.sum_singleton,
        Finset.sum_range_succ, ih (by omega)]
      simp only [hn_lt, ↓reduceDIte]
      congr 1
      have hget : I.supplies.getD n 0 = I.supplies[n]'hn_lt :=
        List.getD_eq_getElem _ _ hn_lt
      by_cases hc : dwrLowerEqLower I (tokens.getD (2 * n) 0)
          (tokens.getD (2 * n + 1) 0) a₀ b₀ = true
      · have hqw : q = w ⟨n, hn_lt⟩ := by
          rw [← hq, ← hslope ⟨n, hn_lt⟩]
          exact ((dwrLowerEqLower_iff I).mp hc).symm
        simp only [hc, ↓reduceIte, hget, hqw]
      · have hne : q ≠ w ⟨n, hn_lt⟩ := by
          intro hqw
          rw [← hq, ← hslope ⟨n, hn_lt⟩] at hqw
          exact hc ((dwrLowerEqLower_iff I).mpr hqw.symm)
        simp only [hc, Bool.false_eq_true, ↓reduceIte, hne]
  rw [hsum I.supplies.length le_rfl, ← Fin.sum_univ_eq_sum_range]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  simp

private lemma witness_tokens_getD (n : ℕ) (a b : Fin n → ℕ) :
    let wList := (List.range n).flatMap fun i ↦ if hi : i < n then [a ⟨i, hi⟩, b ⟨i, hi⟩] else []
    wList.length = 2 * n ∧
    wList.sum = ∑ i : Fin n, (a i + b i) ∧
    (∀ i : Fin n, wList.getD (2 * i.1) 0 = a i ∧ wList.getD (2 * i.1 + 1) 0 = b i) := by
  have hrec : ∀ k (hk : k ≤ n),
      let wL := (List.range k).flatMap fun i ↦ if hi : i < n then [a ⟨i, hi⟩, b ⟨i, hi⟩] else []
      wL.length = 2 * k ∧
      wL.sum = ∑ i ∈ Finset.range k,
        (if hi : i < n then a ⟨i, hi⟩ + b ⟨i, hi⟩ else 0) ∧
      (∀ i < k, ∀ (hi : i < n), wL.getD (2 * i) 0 = a ⟨i, hi⟩ ∧
        wL.getD (2 * i + 1) 0 = b ⟨i, hi⟩) := by
    intro k hk
    induction k with
    | zero => simp
    | succ k ih =>
      obtain ⟨hl, hs, hg⟩ := ih (by omega)
      have hlt : k < n := by omega
      simp only [List.range_succ, List.flatMap_append, List.flatMap_cons, List.flatMap_nil,
        List.append_nil, hlt, ↓reduceDIte]
      refine ⟨by rw [List.length_append, hl]; simp; omega, ?_, ?_⟩
      · rw [List.sum_append, hs, Finset.sum_range_succ]
        simp [hlt]
      · intro i hi hni
        rcases Nat.lt_succ_iff_lt_or_eq.mp hi with hi' | hik
        · have hget1 : 2 * i < ((List.range k).flatMap fun j ↦
              if hj : j < n then [a ⟨j, hj⟩, b ⟨j, hj⟩] else []).length := by rw [hl]; omega
          have hget2 : 2 * i + 1 < ((List.range k).flatMap fun j ↦
              if hj : j < n then [a ⟨j, hj⟩, b ⟨j, hj⟩] else []).length := by rw [hl]; omega
          have ⟨hg1, hg2⟩ := hg i hi' hni
          rw [List.getD_eq_getElem _ _ (by rw [List.length_append]; omega),
            List.getElem_append_left hget1,
            List.getD_eq_getElem _ _ (by rw [List.length_append]; omega),
            List.getElem_append_left hget2]
          rw [List.getD_eq_getElem _ _ hget1] at hg1
          rw [List.getD_eq_getElem _ _ hget2] at hg2
          exact ⟨hg1, hg2⟩
        · subst hik
          have hge1 : ((List.range i).flatMap fun j ↦
              if hj : j < n then [a ⟨j, hj⟩, b ⟨j, hj⟩] else []).length ≤ 2 * i := by
            rw [hl]
          have hge2 : ((List.range i).flatMap fun j ↦
              if hj : j < n then [a ⟨j, hj⟩, b ⟨j, hj⟩] else []).length ≤ 2 * i + 1 := by
            rw [hl]; omega
          rw [List.getD_eq_getElem _ _ (by rw [List.length_append, hl, List.length_cons,
                List.length_cons, List.length_nil]; omega),
            List.getElem_append_right hge1,
            List.getD_eq_getElem _ _ (by rw [List.length_append, hl, List.length_cons,
                List.length_cons, List.length_nil]; omega),
            List.getElem_append_right hge2]
          have hsub1 : 2 * i - ((List.range i).flatMap fun j ↦
              if hj : j < n then [a ⟨j, hj⟩, b ⟨j, hj⟩] else []).length = 0 := by
            rw [hl]; omega
          have hsub2 : 2 * i + 1 - ((List.range i).flatMap fun j ↦
              if hj : j < n then [a ⟨j, hj⟩, b ⟨j, hj⟩] else []).length = 1 := by
            rw [hl]; omega
          simp only [hsub1, hsub2, List.getElem_cons_zero, List.getElem_cons_succ, and_self]
  obtain ⟨hl, hs, hg⟩ := hrec n le_rfl
  refine ⟨hl, ?_, fun i ↦ hg i.1 i.2 i.2⟩
  rw [hs, ← Fin.sum_univ_eq_sum_range]
  simp

private lemma dwRatVerify_complete (I : DetermineWeightRatInstance)
    (hmem : I ∈ determineWeightRatLanguage) :
    ∃ wBits : List Bool,
      wBits.length ≤ (Polynomial.X ^ 2 : Polynomial ℕ).eval
        (encodeBinaryDetermineWeightRat I).length ∧
      dwRatVerify I wBits = true := by
  rw [mem_determineWeightRatLanguage_iff, DetermineWeightRatInstance.hasWeightRep_def] at hmem
  obtain ⟨hwf, hpos, w, hval_eq⟩ := hmem
  have hwf' := (DetermineWeightRatInstance.isWellFormed_def I).mp hwf
  have hΦpos : 0 < I.totalSupply := hwf'.1
  have hΦposZ : (0 : ℤ) < (I.totalSupply : ℤ) := Nat.cast_pos.mpr hΦpos
  have hΦ_eq : min I.val.length I.totalSupply = I.totalSupply := by
    have h1 := lt_triGridSize I.totalSupply
    rw [← hwf'.2.2.2] at h1
    exact min_eq_right h1.le
  let R := I.mkRep hpos w
  have hRtot : R.totalSupply = I.totalSupply := by
    rw [I.mkRep_totalSupply hpos w]; exact hwf'.2.2.1
  have hRtotZ : (R.totalSupply : ℤ) = (I.totalSupply : ℤ) := by exact_mod_cast hRtot
  have hf_mc : IsMNaturalConcave (I.totalSupply : ℤ) I.valFn :=
    isMNaturalConcave_congr (hRtotZ ▸ R.isMNaturalConcave_valuation)
      fun x hx ↦ (hval_eq x hx).symm
  have hloc : SatisfiesLocalMNaturalIneq (I.totalSupply : ℤ) I.valFn :=
    (isMNaturalConcave_iff_satisfiesLocalMNaturalIneq _ _).mp hf_mc
  have hf0 : I.valFn (0, 0) = 0 := by
    rw [hval_eq (0, 0) (mem_triangleGrid_iff.mpr ⟨le_rfl, le_rfl, by omega⟩), R.valuation_zero]
  have htype_all : ∀ q : ℝ × ℝ,
      (((triangleGrid ((I.totalSupply : ℤ) - 1)).filter fun x ↦
          lowerTriSlope I.valFn x.1 x.2 = q).card : ℤ) -
      (((triangleGrid ((I.totalSupply : ℤ) - 2)).filter fun x ↦
          upperTriSlope I.valFn x.1 x.2 = q).card : ℤ) =
      ∑ i : Fin I.supplies.length, if q = w i then (I.supplies[i.1] : ℤ) else 0 := fun q ↦ by
    have hm_eq : maximizerFinset (I.totalSupply : ℤ) I.valFn q =
        maximizerFinset (R.totalSupply : ℤ) R.valuation q := by
      rw [hRtotZ]; exact maximizerFinset_congr hval_eq q
    have hconv : IsMNaturalConvexSet2D
        ((maximizerFinset (I.totalSupply : ℤ) I.valFn q : Finset (ℤ × ℤ)) : Set (ℤ × ℤ)) :=
      (coe_maximizerFinset _ _ _).symm ▸ hf_mc.isMNaturalConvexSet2D_maximizerSet q
    rw [← lowerTriAnchors_maximizerFinset_eq hf_mc q,
      ← upperTriAnchors_maximizerFinset_eq hf_mc q,
      card_lowerTriAnchors_sub_upperTriAnchors_eq_setTypeIndex
        (maximizerFinset_nonempty hΦposZ.le I.valFn q) hconv,
      hm_eq]
    exact I.mkRep_setTypeIndex_maximizerFinset hpos w q
  have hex_anchor : ∀ i : Fin I.supplies.length,
      ∃ a b : ℕ, a + b + 1 ≤ I.totalSupply ∧
        lowerTriSlope I.valFn (a : ℤ) (b : ℤ) = w i := fun i ↦ by
    have ht := htype_all (w i)
    have hsum_pos : (0 : ℤ) <
        ∑ j : Fin I.supplies.length, if w i = w j then (I.supplies[j.1] : ℤ) else 0 := by
      have h1 : (I.supplies[i.1] : ℤ) ≤
          ∑ j : Fin I.supplies.length, if w i = w j then (I.supplies[j.1] : ℤ) else 0 := by
        simpa using Finset.single_le_sum
          (f := fun j : Fin I.supplies.length ↦ if w i = w j then (I.supplies[j.1] : ℤ) else 0)
          (fun j _ ↦ by split_ifs <;> positivity) (Finset.mem_univ i)
      have hi_pos : (0 : ℤ) < (I.supplies[i.1] : ℤ) :=
        Nat.cast_pos.mpr (hwf'.2.1 _ (List.getElem_mem i.2))
      omega
    have hcard_pos : 0 < ((triangleGrid ((I.totalSupply : ℤ) - 1)).filter fun x ↦
        lowerTriSlope I.valFn x.1 x.2 = w i).card := by omega
    obtain ⟨⟨x₁, x₂⟩, hx⟩ := Finset.card_pos.mp hcard_pos
    rw [Finset.mem_filter, mem_triangleGrid_iff] at hx
    refine ⟨x₁.toNat, x₂.toNat, by omega, ?_⟩
    rw [Int.toNat_of_nonneg hx.1.1, Int.toNat_of_nonneg hx.1.2.1]
    exact hx.2
  choose a b hab hslope_w using hex_anchor
  let wList : List ℕ := (List.range I.supplies.length).flatMap fun i ↦
    if hi : i < I.supplies.length then [a ⟨i, hi⟩, b ⟨i, hi⟩] else []
  let wBits : List Bool := wList.flatMap fun d ↦ List.replicate d true ++ [false]
  obtain ⟨hwLen, hwSum, hwGet⟩ := witness_tokens_getD I.supplies.length a b
  have htokens : parseUnaryTokens wBits = wList := parseUnaryTokens_flatMap wList
  have hw_len : wBits.length ≤ (Polynomial.X ^ 2 : Polynomial ℕ).eval
      (encodeBinaryDetermineWeightRat I).length := by
    have ⟨hval4, hsup1⟩ := length_encodeBinaryDetermineWeightRat_ge I
    have hlt_grid : I.totalSupply + 1 ≤ I.val.length := by
      have := lt_triGridSize I.totalSupply; rw [← hwf'.2.2.2] at this; omega
    have hflat_len : ∀ l : List ℕ,
        (l.flatMap fun d ↦ List.replicate d true ++ [false]).length = l.length + l.sum := by
      intro l
      induction l with
      | nil => simp
      | cons d ds ih =>
        simp only [List.flatMap_cons, List.length_append, List.length_replicate,
          List.length_cons, List.length_nil, List.sum_cons, ih]
        omega
    have hwBits_len : wBits.length = wList.length + wList.sum := hflat_len wList
    have hsum_le : wList.sum ≤ I.supplies.length * (I.totalSupply - 1) := by
      rw [hwSum]
      calc ∑ i : Fin I.supplies.length, (a i + b i)
          ≤ ∑ _i : Fin I.supplies.length, (I.totalSupply - 1) :=
            Finset.sum_le_sum fun i _ ↦ by have := hab i; omega
        _ = I.supplies.length * (I.totalSupply - 1) := by simp
    simp only [Polynomial.eval_pow, Polynomial.eval_X]
    have hbound : 2 * I.supplies.length + I.supplies.length * (I.totalSupply - 1) ≤
        I.supplies.length * (I.totalSupply + 1) := by
      have : 2 + (I.totalSupply - 1) = I.totalSupply + 1 := by omega
      nlinarith
    have hlen1 : I.supplies.length ≤ (encodeBinaryDetermineWeightRat I).length := hsup1
    have hlen2 : I.totalSupply + 1 ≤ (encodeBinaryDetermineWeightRat I).length := by omega
    calc wBits.length
        = wList.length + wList.sum := hwBits_len
      _ ≤ 2 * I.supplies.length + I.supplies.length * (I.totalSupply - 1) := by
          rw [hwLen]; omega
      _ ≤ I.supplies.length * (I.totalSupply + 1) := hbound
      _ ≤ (encodeBinaryDetermineWeightRat I).length *
          (encodeBinaryDetermineWeightRat I).length := Nat.mul_le_mul hlen1 hlen2
      _ = (encodeBinaryDetermineWeightRat I).length ^ 2 := (sq _).symm
  refine ⟨wBits, hw_len, ?_⟩
  simp only [dwRatVerify, hΦ_eq, htokens, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true,
    List.mem_range]
  refine ⟨⟨⟨⟨⟨⟨⟨⟨hΦpos, hwf'.2.2.2⟩, hwf'.2.1⟩, hwf'.2.2.1⟩, ?_⟩, ?_⟩, fun i hi ↦ ?_⟩,
    fun ab hab_gp ↦ ?_⟩, ?_⟩
  · have h0 := I.valFn_nat 0 0
    simp only [Nat.cast_zero, hf0] at h0
    simp only [dwrQ]
    exact_mod_cast h0.symm
  · by_cases hlt : I.totalSupply < 2
    · simp [hlt]
    · simp only [hlt, ↓reduceIte, List.all_eq_true]
      intro kh hkh
      have hkhs : kh.1 + kh.2 ≤ I.totalSupply - 2 := mem_gridPairs_iff.mp hkh
      rw [satisfiesLocalMNaturalIneq_def] at hloc
      have hloc_kh := hloc (kh.1 : ℤ) (kh.2 : ℤ) (Nat.cast_nonneg _) (Nat.cast_nonneg _)
        (by omega)
      simp only [dwrLocalIneqAt, Bool.and_eq_true]
      refine ⟨⟨dwrSumLe_iff I |>.mpr ?_, dwrSumLe_iff I |>.mpr ?_⟩, dwrSumLe_iff I |>.mpr ?_⟩
      · exact_mod_cast hloc_kh.1
      · exact_mod_cast hloc_kh.2.1
      · exact_mod_cast hloc_kh.2.2
  · rw [(hwGet ⟨i, hi⟩).1, (hwGet ⟨i, hi⟩).2]; exact hab ⟨i, hi⟩
  · rw [dwr_countLower_eq I hΦpos rfl, dwr_countUpper_eq I rfl,
      dwr_sumSupplyMatch_eq I wList w (fun i ↦ by
        rw [(hwGet i).1, (hwGet i).2]; exact hslope_w i) rfl]
    have ht := htype_all (lowerTriSlope I.valFn (ab.1 : ℤ) (ab.2 : ℤ))
    have hS_cast : ((∑ i : Fin I.supplies.length,
        if lowerTriSlope I.valFn (ab.1 : ℤ) (ab.2 : ℤ) = w i then I.supplies[i.1] else 0 : ℕ) : ℤ) =
        ∑ i : Fin I.supplies.length,
          if lowerTriSlope I.valFn (ab.1 : ℤ) (ab.2 : ℤ) = w i then
            (I.supplies[i.1] : ℤ)
          else 0 := by
      push_cast; refine Finset.sum_congr rfl fun i _ ↦ by split_ifs <;> simp
    omega
  · by_cases hlt : I.totalSupply < 2
    · simp [hlt]
    · simp only [hlt, ↓reduceIte, List.all_eq_true, List.any_eq_true]
      intro ab hab_gp
      have hlt0 : ab.1 + ab.2 ≤ I.totalSupply - 2 := mem_gridPairs_iff.mp hab_gp
      let q := upperTriSlope I.valFn (ab.1 : ℤ) (ab.2 : ℤ)
      have hU_pos : 1 ≤ ((triangleGrid ((I.totalSupply : ℤ) - 2)).filter fun x ↦
          upperTriSlope I.valFn x.1 x.2 = q).card := by
        refine Finset.card_pos.mpr ⟨((ab.1 : ℤ), (ab.2 : ℤ)), ?_⟩
        simp only [Finset.mem_filter, mem_triangleGrid_iff, q]
        exact ⟨⟨Nat.cast_nonneg _, Nat.cast_nonneg _, by omega⟩, trivial⟩
      have hsum_nn : (0 : ℤ) ≤
          ∑ i : Fin I.supplies.length, if q = w i then (I.supplies[i.1] : ℤ) else 0 :=
        Finset.sum_nonneg fun i _ ↦ by split_ifs <;> positivity
      have ht := htype_all q
      have hL_pos : 0 < ((triangleGrid ((I.totalSupply : ℤ) - 1)).filter fun x ↦
          lowerTriSlope I.valFn x.1 x.2 = q).card := by omega
      obtain ⟨⟨x₁, x₂⟩, hx⟩ := Finset.card_pos.mp hL_pos
      rw [Finset.mem_filter, mem_triangleGrid_iff] at hx
      refine ⟨(x₁.toNat, x₂.toNat), mem_gridPairs_iff.mpr (by omega), ?_⟩
      refine (dwrUpperEqLower_iff I).mpr ?_
      rw [Int.toNat_of_nonneg hx.1.1, Int.toNat_of_nonneg hx.1.2.1]
      exact hx.2.symm

private lemma dwRatVerify_sound (I : DetermineWeightRatInstance) (wBits : List Bool)
    (hVw : dwRatVerify I wBits = true) : I ∈ determineWeightRatLanguage := by
  simp only [dwRatVerify, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true,
    List.mem_range] at hVw
  obtain ⟨⟨⟨⟨⟨⟨⟨⟨hPhi_pos, hValLen⟩, hSupPos⟩, hSupSum⟩, hValZero⟩, hLocal⟩, hWit⟩,
    hLowerMatch⟩, hUpperCover⟩ := hVw
  have hPhi_eq : min I.val.length I.totalSupply = I.totalSupply := by
    have h1 := lt_triGridSize (min I.val.length I.totalSupply)
    rw [← hValLen] at h1
    exact min_eq_right (le_of_not_gt fun hlt ↦ by rw [min_eq_left hlt.le] at h1; omega)
  simp only [hPhi_eq] at hPhi_pos hValLen hLocal hWit hLowerMatch hUpperCover
  have hwf : I.IsWellFormed :=
    (DetermineWeightRatInstance.isWellFormed_def I).mpr ⟨hPhi_pos, hSupPos, hSupSum, hValLen⟩
  have hPhi_posZ : (0 : ℤ) < (I.totalSupply : ℤ) := Nat.cast_pos.mpr hPhi_pos
  have hf0 : I.valFn (0, 0) = 0 := by
    have hq : dwrQ I 0 0 = 0 := hValZero
    rw [dwrQ] at hq
    have h0 := I.valFn_nat 0 0
    simp only [Nat.cast_zero] at h0
    rw [h0, hq, Rat.cast_zero]
  have hloc : SatisfiesLocalMNaturalIneq (I.totalSupply : ℤ) I.valFn := by
    rw [satisfiesLocalMNaturalIneq_def]
    intro k h hk hh hkh
    have hnot : ¬ I.totalSupply < 2 := by omega
    simp only [hnot, ↓reduceIte, List.all_eq_true] at hLocal
    have hlocN := hLocal (k.toNat, h.toNat) (mem_gridPairs_iff.mpr (by omega))
    simp only [dwrLocalIneqAt, Bool.and_eq_true] at hlocN
    have h1 := (dwrSumLe_iff I).mp hlocN.1.1
    have h2 := (dwrSumLe_iff I).mp hlocN.1.2
    have h3 := (dwrSumLe_iff I).mp hlocN.2
    have hkeq : (k.toNat : ℤ) = k := Int.toNat_of_nonneg hk
    have hheq : (h.toNat : ℤ) = h := Int.toNat_of_nonneg hh
    refine ⟨?_, ?_, ?_⟩
    · simpa [hkeq, hheq] using h1
    · simpa [hkeq, hheq] using h2
    · simpa [hkeq, hheq] using h3
  have hf_mc : IsMNaturalConcave (I.totalSupply : ℤ) I.valFn :=
    (isMNaturalConcave_iff_satisfiesLocalMNaturalIneq _ _).mpr hloc
  let tokens := parseUnaryTokens wBits
  let aW : Fin I.supplies.length → ℕ := fun i ↦ tokens.getD (2 * i.1) 0
  let bW : Fin I.supplies.length → ℕ := fun i ↦ tokens.getD (2 * i.1 + 1) 0
  have habW : ∀ i : Fin I.supplies.length, aW i + bW i + 1 ≤ I.totalSupply := fun i ↦ hWit i.1 i.2
  let w : Fin I.supplies.length → ℝ × ℝ := fun i ↦
    lowerTriSlope I.valFn (aW i : ℤ) (bW i : ℤ)
  let R := I.mkRep hSupPos w
  have hRtot : R.totalSupply = I.totalSupply := by
    rw [I.mkRep_totalSupply hSupPos w]; exact hSupSum
  have hRtotZ : (R.totalSupply : ℤ) = (I.totalSupply : ℤ) := by exact_mod_cast hRtot
  have hR_mc : IsMNaturalConcave (I.totalSupply : ℤ) R.valuation :=
    hRtotZ ▸ R.isMNaturalConcave_valuation
  have htype_eq : ∀ q : ℝ × ℝ,
      setTypeIndex (maximizerFinset (I.totalSupply : ℤ) I.valFn q) =
      setTypeIndex (maximizerFinset (I.totalSupply : ℤ) R.valuation q) := fun q ↦ by
    have hconv : IsMNaturalConvexSet2D
        ((maximizerFinset (I.totalSupply : ℤ) I.valFn q : Finset (ℤ × ℤ)) : Set (ℤ × ℤ)) :=
      (coe_maximizerFinset _ _ _).symm ▸ hf_mc.isMNaturalConvexSet2D_maximizerSet q
    have hRtype := I.mkRep_setTypeIndex_maximizerFinset hSupPos w q
    rw [hRtotZ] at hRtype
    rw [← card_lowerTriAnchors_sub_upperTriAnchors_eq_setTypeIndex
      (maximizerFinset_nonempty hPhi_posZ.le I.valFn q) hconv,
      lowerTriAnchors_maximizerFinset_eq hf_mc q,
      upperTriAnchors_maximizerFinset_eq hf_mc q, hRtype]
    by_cases hLne : ((triangleGrid ((I.totalSupply : ℤ) - 1)).filter fun x ↦
        lowerTriSlope I.valFn x.1 x.2 = q).Nonempty
    · obtain ⟨⟨x₁, x₂⟩, hx⟩ := hLne
      rw [Finset.mem_filter, mem_triangleGrid_iff] at hx
      set a₀ := x₁.toNat
      set b₀ := x₂.toNat
      have hq_eq : lowerTriSlope I.valFn (a₀ : ℤ) (b₀ : ℤ) = q := by
        rw [Int.toNat_of_nonneg hx.1.1, Int.toNat_of_nonneg hx.1.2.1]; exact hx.2
      have hmatch := hLowerMatch (a₀, b₀) (mem_gridPairs_iff.mpr (by omega))
      dsimp only at hmatch
      rw [dwr_countLower_eq I hPhi_pos hq_eq, dwr_countUpper_eq I hq_eq,
        dwr_sumSupplyMatch_eq I tokens w (fun _ ↦ rfl) hq_eq] at hmatch
      have hS_cast : ((∑ i : Fin I.supplies.length,
          if q = w i then I.supplies[i.1] else 0 : ℕ) : ℤ) =
          ∑ i : Fin I.supplies.length, if q = w i then (I.supplies[i.1] : ℤ) else 0 := by
        push_cast; refine Finset.sum_congr rfl fun i _ ↦ by split_ifs <;> simp
      omega
    · have hL_emp : ((triangleGrid ((I.totalSupply : ℤ) - 1)).filter fun x ↦
          lowerTriSlope I.valFn x.1 x.2 = q) = ∅ :=
        Finset.not_nonempty_iff_eq_empty.mp hLne
      have hU_emp : ((triangleGrid ((I.totalSupply : ℤ) - 2)).filter fun x ↦
          upperTriSlope I.valFn x.1 x.2 = q) = ∅ := by
        refine Finset.eq_empty_iff_forall_notMem.mpr fun ⟨x₁, x₂⟩ hx ↦ ?_
        rw [Finset.mem_filter, mem_triangleGrid_iff] at hx
        have hnot : ¬ I.totalSupply < 2 := by omega
        simp only [hnot, ↓reduceIte, List.all_eq_true, List.any_eq_true] at hUpperCover
        obtain ⟨cd, hcd_gp, hcd_eq⟩ := hUpperCover (x₁.toNat, x₂.toNat)
          (mem_gridPairs_iff.mpr (by omega))
        have hslope := (dwrUpperEqLower_iff I).mp hcd_eq
        have hq_u : upperTriSlope I.valFn (x₁.toNat : ℤ) (x₂.toNat : ℤ) = q := by
          rw [Int.toNat_of_nonneg hx.1.1, Int.toNat_of_nonneg hx.1.2.1]; exact hx.2
        have hcd_le := mem_gridPairs_iff.mp hcd_gp
        have hmem : ((cd.1 : ℤ), (cd.2 : ℤ)) ∈
            (triangleGrid ((I.totalSupply : ℤ) - 1)).filter fun x ↦
              lowerTriSlope I.valFn x.1 x.2 = q := by
          simp only [Finset.mem_filter, mem_triangleGrid_iff]
          exact ⟨⟨Nat.cast_nonneg _, Nat.cast_nonneg _, by omega⟩, hslope.symm.trans hq_u⟩
        exact hLne ⟨_, hmem⟩
      have hS_zero : (∑ i : Fin I.supplies.length,
          if q = w i then (I.supplies[i.1] : ℤ) else 0) = 0 := by
        refine Finset.sum_eq_zero fun i _ ↦ ite_eq_right_iff.mpr fun hqw ↦ ?_
        have hmem : ((aW i : ℤ), (bW i : ℤ)) ∈
            (triangleGrid ((I.totalSupply : ℤ) - 1)).filter fun x ↦
              lowerTriSlope I.valFn x.1 x.2 = q := by
          have := habW i
          simp only [Finset.mem_filter, mem_triangleGrid_iff]
          exact ⟨⟨Nat.cast_nonneg _, Nat.cast_nonneg _, by omega⟩, hqw.symm⟩
        exact absurd ⟨_, hmem⟩ hLne
      rw [hL_emp, hU_emp, hS_zero]; simp
  rw [mem_determineWeightRatLanguage_iff, DetermineWeightRatInstance.hasWeightRep_def]
  exact ⟨hwf, hSupPos, w,
    eq_on_triangleGrid_of_setTypeIndex_eq hPhi_posZ hf_mc hR_mc hf0 R.valuation_zero htype_eq⟩

/-- `determineWeightRatLanguage` belongs unconditionally to `InNP encodeBinaryDetermineWeightRat`.
-/
theorem determineWeightRatLanguage_inNP_binary :
    InNP encodeBinaryDetermineWeightRat determineWeightRatLanguage :=
  inNP_iff.mpr
    ⟨Polynomial.X ^ 2, fun p ↦ dwRatVerify p.1 p.2, dwRatVerify_poly, fun I ↦
      ⟨dwRatVerify_complete I, fun ⟨wBits, _, hVw⟩ ↦ dwRatVerify_sound I wBits hVw⟩⟩

/-- `determineWeightRatLanguage` belongs unconditionally to `InNP encodeUnaryDetermineWeightRat`.
-/
theorem determineWeightRatLanguage_inNP_unary :
    InNP encodeUnaryDetermineWeightRat determineWeightRatLanguage :=
  InNP.of_manyOneReducible
    (polyTimeManyOneReducible_iff.mpr
      ⟨id, computableInPolyTime_unaryToBinary_determineWeightRat, fun _ ↦ Iff.rfl⟩)
    determineWeightRatLanguage_inNP_binary

/-- **Theorem 3.3 (rational-table strong $\mathrm{NP}$-completeness)**: `determineWeightRatLanguage`
is strongly $\mathrm{NP}$-complete relative to
`(encodeBinaryDetermineWeightRat, encodeUnaryDetermineWeightRat)`. -/
theorem determineWeightRatLanguage_isStronglyNPComplete :
    IsStronglyNPComplete encodeBinaryDetermineWeightRat encodeUnaryDetermineWeightRat
      determineWeightRatLanguage :=
  IsStronglyNPComplete.of_threeSAT_reducible determineWeightRatLanguage_inNP_binary
    ((polyTimeManyOneReducible_threeSAT_threePartition.trans
        polyTimeManyOneReducible_threePartition_determineWeight).trans
      polyTimeManyOneReducible_determineWeight_determineWeightRat)

/-- `determineWeightRatLanguage` is $\mathrm{NP}$-complete under the unary encoding
`encodeUnaryDetermineWeightRat`. -/
theorem determineWeightRatLanguage_isNPComplete_unary :
    IsNPComplete encodeUnaryDetermineWeightRat determineWeightRatLanguage :=
  determineWeightRatLanguage_isStronglyNPComplete.isNPComplete_unary
    computableInPolyTime_unaryToBinary_determineWeightRat

/-- `determineWeightRatLanguage` is $\mathrm{NP}$-complete under the binary encoding
`encodeBinaryDetermineWeightRat`. -/
theorem determineWeightRatLanguage_isNPComplete_binary :
    IsNPComplete encodeBinaryDetermineWeightRat determineWeightRatLanguage :=
  determineWeightRatLanguage_isStronglyNPComplete.isNPComplete_binary
    computableInPolyTime_unaryToBinary_determineWeightRat
    ((polyTimeManyOneReducible_threeSAT_threePartition.trans
        polyTimeManyOneReducible_threePartition_determineWeight).trans
      polyTimeManyOneReducible_determineWeight_determineWeightRat)

end Papers.arxiv_2406_06152
