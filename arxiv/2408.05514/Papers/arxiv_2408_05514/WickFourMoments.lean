module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Siyao Wang and Miles E. Lopes, "Testing
   Elliptical Models in High Dimensions", arXiv:2408.05514, https://arxiv.org/abs/2408.05514.
   Original paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements
   and proofs translated and formalized in Lean 4; no endorsement by the original authors is
   implied. See README.md.
-/

public import Papers.arxiv_2408_05514.Background

import PaperLib.Analysis.Matrix.HadamardProduct
import Mathlib.Algebra.Polynomial.Derivative
import Mathlib.Probability.Distributions.Gaussian.Fernique
import TauCeti.MeasureTheory.Constructions.Pi
import TauCeti.Probability.Distributions.Gaussian.Moments

/-!
# Four-Index Correlation Sums and Gaussian Wick Moment Tables

Formalizes the 20 equivalence-class four-index correlation sums (`eqn:sidef`, `table:coefficient`),
their deterministic and asymptotic bounds (`lem:neglibileterms`, `eqn:case1`, `eqn:case2`), the
one-step Gaussian Stein recurrence on `stdGaussian`, and the exact Wick coefficient identities for
four-coordinate mixed Gaussian moments (`table:coefficient`, `table:coefficientofthreeterms`).

## Main declarations

* `corrSixProd`, `tableOneRep`, `corrSumS`, `corrSumS_zero`, `corrSumS_seventeen`: four-index
  correlation product sums and exact evaluations at indices `0` and `17`.
* `abs_corrSumS_case1_le`, `abs_corrSumS_case2_le`, `abs_corrSumS_case2_le_rpow`,
  `tendsto_corrSumS_case1`, `exists_bound_corrSumS_case2`: finite-sample and asymptotic correlation
  sum bounds (`lem:neglibileterms`).
* `gaussCoordSum`, `integrable_gaussCoordProd_stdGaussian`,
  `integral_prod_inner_pow_stdGaussian_eq`, `wickClassCoeffs`: four-coordinate Gaussian mixed
  moment sums, Stein recurrence, and equivalence-class Wick coefficients.
* `gaussCoordSum_4444`, `gaussCoordSum_4442`, `gaussCoordSum_4422`, `gaussCoordSum_4222`,
  `gaussCoordSum_2222`, `gaussCoordSum_4440`, `gaussCoordSum_4420`, `gaussCoordSum_4220`,
  `gaussCoordSum_2220`: exact expansions for all nine exponent tuples in `table:coefficient` and
  `table:coefficientofthreeterms`.

## Source correspondence

Formalizes equations `eqn:sidef`, `eqn:case1`, `eqn:case2`, correlation tables `table:coefficient`
and `table:coefficientofthreeterms`, and Appendix B lemma `lem:neglibileterms` of
`JASA_resubmit.tex`.

## Formalization Notes

None in this module.
-/

public section

open Filter Matrix MeasureTheory ProbabilityTheory Real Set
open scoped InnerProductSpace MatrixOrder NNReal Polynomial Topology

namespace Papers.arxiv_2408_05514

/-! ### 1. Combinatorial Exponent Representatives and Wick Recurrence -/

private structure Exp6 where
  (e0 e1 e2 e3 e4 e5 : ℕ)
  deriving DecidableEq

private def Exp6.toFin6 (e : Exp6) : Fin 6 → ℕ := ![e.e0, e.e1, e.e2, e.e3, e.e4, e.e5]

private def repExp6Nat : ℕ → Exp6
  | 0 => ⟨0, 0, 0, 0, 0, 0⟩ | 1 => ⟨1, 1, 0, 0, 1, 1⟩ | 2 => ⟨1, 1, 0, 1, 0, 0⟩
  | 3 => ⟨2, 0, 0, 0, 0, 0⟩ | 4 => ⟨2, 0, 0, 0, 0, 2⟩ | 5 => ⟨2, 1, 1, 0, 0, 1⟩
  | 6 => ⟨2, 1, 1, 1, 1, 0⟩ | 7 => ⟨2, 1, 1, 1, 1, 2⟩ | 8 => ⟨2, 2, 0, 0, 0, 0⟩
  | 9 => ⟨2, 2, 0, 0, 2, 0⟩ | 10 => ⟨2, 2, 0, 0, 2, 2⟩ | 11 => ⟨2, 2, 0, 1, 1, 1⟩
  | 12 => ⟨2, 2, 0, 2, 0, 0⟩ | 13 => ⟨3, 1, 0, 0, 1, 1⟩ | 14 => ⟨3, 1, 0, 0, 1, 3⟩
  | 15 => ⟨3, 1, 0, 1, 0, 0⟩ | 16 => ⟨3, 1, 0, 1, 0, 2⟩ | 17 => ⟨4, 0, 0, 0, 0, 0⟩
  | 18 => ⟨4, 0, 0, 0, 0, 2⟩ | _ => ⟨4, 0, 0, 0, 0, 4⟩

/-- Canonical lexicographically largest exponent representatives for the 20 four-index correlation
equivalence classes (0-indexed `0..19`). -/
def tableOneRep (idx : Fin 20) : Fin 6 → ℕ :=
  match idx.1 with
  | 0 => ![0, 0, 0, 0, 0, 0] | 1 => ![1, 1, 0, 0, 1, 1] | 2 => ![1, 1, 0, 1, 0, 0]
  | 3 => ![2, 0, 0, 0, 0, 0] | 4 => ![2, 0, 0, 0, 0, 2] | 5 => ![2, 1, 1, 0, 0, 1]
  | 6 => ![2, 1, 1, 1, 1, 0] | 7 => ![2, 1, 1, 1, 1, 2] | 8 => ![2, 2, 0, 0, 0, 0]
  | 9 => ![2, 2, 0, 0, 2, 0] | 10 => ![2, 2, 0, 0, 2, 2] | 11 => ![2, 2, 0, 1, 1, 1]
  | 12 => ![2, 2, 0, 2, 0, 0] | 13 => ![3, 1, 0, 0, 1, 1] | 14 => ![3, 1, 0, 0, 1, 3]
  | 15 => ![3, 1, 0, 1, 0, 0] | 16 => ![3, 1, 0, 1, 0, 2] | 17 => ![4, 0, 0, 0, 0, 0]
  | 18 => ![4, 0, 0, 0, 0, 2] | _ => ![4, 0, 0, 0, 0, 4]

theorem tableOneRep_def (idx : Fin 20) :
    tableOneRep idx = match idx.1 with
      | 0 => ![0, 0, 0, 0, 0, 0] | 1 => ![1, 1, 0, 0, 1, 1] | 2 => ![1, 1, 0, 1, 0, 0]
      | 3 => ![2, 0, 0, 0, 0, 0] | 4 => ![2, 0, 0, 0, 0, 2] | 5 => ![2, 1, 1, 0, 0, 1]
      | 6 => ![2, 1, 1, 1, 1, 0] | 7 => ![2, 1, 1, 1, 1, 2] | 8 => ![2, 2, 0, 0, 0, 0]
      | 9 => ![2, 2, 0, 0, 2, 0] | 10 => ![2, 2, 0, 0, 2, 2] | 11 => ![2, 2, 0, 1, 1, 1]
      | 12 => ![2, 2, 0, 2, 0, 0] | 13 => ![3, 1, 0, 0, 1, 1] | 14 => ![3, 1, 0, 0, 1, 3]
      | 15 => ![3, 1, 0, 1, 0, 0] | 16 => ![3, 1, 0, 1, 0, 2] | 17 => ![4, 0, 0, 0, 0, 0]
      | 18 => ![4, 0, 0, 0, 0, 2] | _ => ![4, 0, 0, 0, 0, 4] := by rfl

private lemma tableOneRep_eq_toFin6 (idx : Fin 20) :
    tableOneRep idx = (repExp6Nat idx.1).toFin6 := by fin_cases idx <;> rfl

private def Exp6.cmp (a b : Exp6) : Ordering :=
  (compare a.e0 b.e0).then <| (compare a.e1 b.e1).then <| (compare a.e2 b.e2).then <|
    (compare a.e3 b.e3).then <| (compare a.e4 b.e4).then (compare a.e5 b.e5)

private lemma Exp6.eq_of_cmp_eq {a b : Exp6} (h : a.cmp b = .eq) : a = b := by
  have hthen {o₁ o₂ : Ordering} : o₁.then o₂ = .eq ↔ o₁ = .eq ∧ o₂ = .eq := by
    cases o₁ <;> simp [Ordering.then]
  cases a; cases b; simp only [Exp6.cmp, hthen, Nat.compare_eq_eq] at h
  rcases h with ⟨h0, h1, h2, h3, h4, h5⟩; subst h0 h1 h2 h3 h4 h5; rfl

private def Exp6.inc (e : Exp6) : ℕ → Exp6
  | 0 => ⟨e.e0 + 1, e.e1, e.e2, e.e3, e.e4, e.e5⟩ | 1 => ⟨e.e0, e.e1 + 1, e.e2, e.e3, e.e4, e.e5⟩
  | 2 => ⟨e.e0, e.e1, e.e2 + 1, e.e3, e.e4, e.e5⟩ | 3 => ⟨e.e0, e.e1, e.e2, e.e3 + 1, e.e4, e.e5⟩
  | 4 => ⟨e.e0, e.e1, e.e2, e.e3, e.e4 + 1, e.e5⟩ | _ => ⟨e.e0, e.e1, e.e2, e.e3, e.e4, e.e5 + 1⟩

private def mergeExpAux (e₁ : Exp6) (c₁ : ℕ) (t₁ : List (Exp6 × ℕ))
    (merge_t₁ : List (Exp6 × ℕ) → List (Exp6 × ℕ)) (l₂ : List (Exp6 × ℕ)) : List (Exp6 × ℕ) :=
  List.rec ((e₁, c₁) :: t₁) (fun hd₂ t₂ ih ↦ match e₁.cmp hd₂.1 with
    | .lt => (e₁, c₁) :: merge_t₁ (hd₂ :: t₂)
    | .gt => hd₂ :: ih
    | .eq => (e₁, c₁ + hd₂.2) :: merge_t₁ t₂) l₂
private def mergeExpList (l₁ l₂ : List (Exp6 × ℕ)) : List (Exp6 × ℕ) :=
  List.rec (fun l₂ ↦ l₂) (fun hd₁ t₁ ih l₂ ↦ mergeExpAux hd₁.1 hd₁.2 t₁ ih l₂) l₁ l₂

private def mapScaleExp (m : ℕ) (l : List (Exp6 × ℕ)) : List (Exp6 × ℕ) :=
  List.rec [] (fun ec _ ih ↦ (ec.1, m * ec.2) :: ih) l
private def scaleExpList (m : ℕ) (l : List (Exp6 × ℕ)) : List (Exp6 × ℕ) :=
  if m == 0 then [] else mapScaleExp m l
private def mapScaleShiftExp (m pos : ℕ) (l : List (Exp6 × ℕ)) : List (Exp6 × ℕ) :=
  List.rec [] (fun ec _ ih ↦ (ec.1.inc pos, m * ec.2) :: ih) l
private def scaleShiftExpList (m pos : ℕ) (l : List (Exp6 × ℕ)) : List (Exp6 × ℕ) :=
  if m == 0 then [] else mapScaleShiftExp m pos l

private structure Exp4 where (k0 k1 k2 k3 : ℕ)
private def Exp4.get (k : Exp4) : ℕ → ℕ
  | 0 => k.k0 | 1 => k.k1 | 2 => k.k2 | _ => k.k3
private def Exp4.dec (k : Exp4) (a d : ℕ) : Exp4 := match a with
  | 0 => ⟨k.k0 - d, k.k1, k.k2, k.k3⟩ | 1 => ⟨k.k0, k.k1 - d, k.k2, k.k3⟩
  | 2 => ⟨k.k0, k.k1, k.k2 - d, k.k3⟩ | _ => ⟨k.k0, k.k1, k.k2, k.k3 - d⟩
private def firstPosNat (k : Exp4) : Option ℕ :=
  if 1 ≤ k.k0 then some 0 else if 1 ≤ k.k1 then some 1
  else if 1 ≤ k.k2 then some 2 else if 1 ≤ k.k3 then some 3 else none
private def edgePosNat (a c : ℕ) : ℕ := match a, c with
  | 0, 1 | 1, 0 => 0 | 0, 2 | 2, 0 => 1 | 0, 3 | 3, 0 => 2
  | 1, 2 | 2, 1 => 3 | 1, 3 | 3, 1 => 4 | _, _ => 5
private def other3Nat : ℕ → List ℕ
  | 0 => [1, 2, 3] | 1 => [0, 2, 3] | 2 => [0, 1, 3] | _ => [0, 1, 2]

private def wickOffDiag (prev : Exp4 → List (Exp6 × ℕ)) (k : Exp4) (a : ℕ)
    (cs : List ℕ) : List (Exp6 × ℕ) :=
  List.rec [] (fun c _ ih ↦ mergeExpList (scaleShiftExpList (k.get c) (edgePosNat a c)
    (prev ((k.dec a 1).dec c 1))) ih) cs
private def wickStep (prev : Exp4 → List (Exp6 × ℕ)) (k : Exp4) : List (Exp6 × ℕ) :=
  match firstPosNat k with
  | none => []
  | some a => mergeExpList (scaleExpList (k.get a - 1) (prev (k.dec a 2)))
      (wickOffDiag prev k a (other3Nat a))
private def wickRawAux (s : ℕ) (k : Exp4) : List (Exp6 × ℕ) :=
  Nat.rec (fun k ↦ match k with | ⟨0, 0, 0, 0⟩ => [(⟨0, 0, 0, 0, 0, 0⟩, 1)] | _ => [])
    (fun _ ih k ↦ wickStep ih k) s k
private def wickRaw (k₁ k₂ k₃ k₄ : ℕ) : List (Exp6 × ℕ) :=
  wickRawAux ((k₁ + k₂ + k₃ + k₄) / 2) ⟨k₁, k₂, k₃, k₄⟩

private def swapExp6Nat : ℕ → Exp6 → Exp6
  | 0, e => ⟨e.e0, e.e3, e.e4, e.e1, e.e2, e.e5⟩ | 1, e => ⟨e.e1, e.e0, e.e2, e.e3, e.e5, e.e4⟩
  | _, e => ⟨e.e0, e.e2, e.e1, e.e4, e.e3, e.e5⟩
private def applySwaps (ws : List ℕ) (e : Exp6) : Exp6 :=
  List.rec (fun e ↦ e) (fun s _ ih e ↦ ih (swapExp6Nat s e)) ws e
private def s4Words : List (List ℕ) :=
  [[], [0], [1], [2], [0, 1], [0, 2], [1, 0], [1, 2], [2, 1], [0, 1, 0], [0, 1, 2], [0, 2, 1],
   [1, 0, 2], [1, 2, 1], [2, 1, 0], [0, 1, 0, 2], [0, 1, 2, 1], [0, 2, 1, 0], [1, 0, 2, 1],
   [1, 2, 1, 0], [0, 1, 0, 2, 1], [0, 1, 2, 1, 0], [1, 0, 2, 1, 0], [0, 1, 0, 2, 1, 0]]
private def canonExp6Aux (e best : Exp6) (ws : List (List ℕ)) : Exp6 :=
  List.rec (fun best ↦ best) (fun w _ ih best ↦ match (applySwaps w e).cmp best with
    | .lt => ih best
    | _ => ih (applySwaps w e)) ws best
private def canonExp6 (e : Exp6) : Exp6 := canonExp6Aux e e s4Words
private def fin20Nats : List ℕ :=
  [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19]
private def findRepNatAux (e : Exp6) (is : List ℕ) : Option ℕ :=
  List.rec none (fun i _ ih ↦ if e == repExp6Nat i then some i else ih) is
private def findRepNat (e : Exp6) : Option ℕ := findRepNatAux e fin20Nats
private def allCanonInTableOne (l : List (Exp6 × ℕ)) : Bool :=
  List.rec true (fun ec _ ih ↦
    (match findRepNat (canonExp6 ec.1) with | some i => decide (i < 20) | none => false) && ih) l
private def addAt (n c : ℕ) (xs : List ℕ) : List ℕ :=
  Nat.rec (fun xs ↦ List.rec [] (fun x xs _ ↦ (x + c) :: xs) xs)
    (fun _ ih xs ↦ List.rec [] (fun x xs _ ↦ x :: ih xs) xs) n xs
private def foldBucketStep (acc : List ℕ) (ec : Exp6 × ℕ) : List ℕ :=
  match findRepNat (canonExp6 ec.1) with | some i => addAt i ec.2 acc | none => acc
private def foldBucket (l : List (Exp6 × ℕ)) (acc : List ℕ) : List ℕ :=
  List.rec (fun acc ↦ acc) (fun ec _ ih acc ↦ ih (foldBucketStep acc ec)) l acc
private def zeros20 : List ℕ := [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]
private def wickCountsList (k₁ k₂ k₃ k₄ : ℕ) : List ℕ :=
  foldBucket (wickRaw k₁ k₂ k₃ k₄) zeros20

/-- Equivalence-class Wick pairing count for four-coordinate Gaussian mixed moments of orders
`(k₁, k₂, k₃, k₄)` at class `idx : Fin 20`. -/
def wickClassCoeffs (k₁ k₂ k₃ k₄ : ℕ) (idx : Fin 20) : ℕ :=
  (wickCountsList k₁ k₂ k₃ k₄).getD idx.1 0

private lemma wickCountsList_4444 : wickCountsList 4 4 4 4 =
    [81, 62208, 20736, 3888, 15552, 248832, 248832, 248832, 31104, 124416,
     62208, 497664, 20736, 165888, 55296, 41472, 165888, 1296, 10368, 1728] := by rfl
private lemma wickCountsList_4442 : wickCountsList 4 4 4 2 =
    [27, 10368, 4320, 972, 2592, 31104, 20736, 0, 5184, 10368,
     0, 20736, 1728, 13824, 0, 5184, 6912, 216, 864, 0] := by rfl
private lemma wickCountsList_4422 : wickCountsList 4 4 2 2 =
    [9, 1728, 864, 234, 432, 3456, 1152, 0, 720, 576, 0, 0, 0, 768, 0, 384, 0, 24, 48, 0] := by rfl
private lemma wickCountsList_4222 : wickCountsList 4 2 2 2 =
    [3, 288, 168, 54, 72, 288, 0, 0, 72, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0] := by rfl
private lemma wickCountsList_2222 : wickCountsList 2 2 2 2 =
    [1, 48, 32, 12, 12, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0] := by rfl
private lemma wickCountsList_4440 : wickCountsList 4 4 4 0 =
    [27, 0, 1728, 648, 0, 0, 0, 0, 2592, 0, 0, 0, 1728, 0, 0, 3456, 0, 216, 0, 0] := by rfl
private lemma wickCountsList_4420 : wickCountsList 4 4 2 0 =
    [9, 0, 288, 144, 0, 0, 0, 0, 288, 0, 0, 0, 0, 0, 0, 192, 0, 24, 0, 0] := by rfl
private lemma wickCountsList_4220 : wickCountsList 4 2 2 0 =
    [3, 0, 48, 30, 0, 0, 0, 0, 24, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0] := by rfl
private lemma wickCountsList_2220 : wickCountsList 2 2 2 0 =
    [1, 0, 8, 6, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0] := by rfl

/-- Exact 20-class Wick coefficient vector for `(4, 4, 4, 4)`. -/
theorem wickClassCoeffs_4444 : wickClassCoeffs 4 4 4 4 =
    ![81, 62208, 20736, 3888, 15552, 248832, 248832, 248832, 31104, 124416,
      62208, 497664, 20736, 165888, 55296, 41472, 165888, 1296, 10368, 1728] := by
  funext idx; rw [wickClassCoeffs, wickCountsList_4444]; fin_cases idx <;> rfl
/-- Exact 20-class Wick coefficient vector for `(4, 4, 4, 2)`. -/
theorem wickClassCoeffs_4442 : wickClassCoeffs 4 4 4 2 =
    ![27, 10368, 4320, 972, 2592, 31104, 20736, 0, 5184, 10368,
      0, 20736, 1728, 13824, 0, 5184, 6912, 216, 864, 0] := by
  funext idx; rw [wickClassCoeffs, wickCountsList_4442]; fin_cases idx <;> rfl
/-- Exact 20-class Wick coefficient vector for `(4, 4, 2, 2)`. -/
theorem wickClassCoeffs_4422 : wickClassCoeffs 4 4 2 2 =
    ![9, 1728, 864, 234, 432, 3456, 1152, 0, 720, 576, 0, 0, 0, 768, 0, 384, 0, 24, 48, 0] := by
  funext idx; rw [wickClassCoeffs, wickCountsList_4422]; fin_cases idx <;> rfl
/-- Exact 20-class Wick coefficient vector for `(4, 2, 2, 2)`. -/
theorem wickClassCoeffs_4222 : wickClassCoeffs 4 2 2 2 =
    ![3, 288, 168, 54, 72, 288, 0, 0, 72, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0] := by
  funext idx; rw [wickClassCoeffs, wickCountsList_4222]; fin_cases idx <;> rfl
/-- Exact 20-class Wick coefficient vector for `(2, 2, 2, 2)`. -/
theorem wickClassCoeffs_2222 : wickClassCoeffs 2 2 2 2 =
    ![1, 48, 32, 12, 12, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0] := by
  funext idx; rw [wickClassCoeffs, wickCountsList_2222]; fin_cases idx <;> rfl
/-- Exact 20-class Wick coefficient vector for `(4, 4, 4, 0)`. -/
theorem wickClassCoeffs_4440 : wickClassCoeffs 4 4 4 0 =
    ![27, 0, 1728, 648, 0, 0, 0, 0, 2592, 0, 0, 0, 1728, 0, 0, 3456, 0, 216, 0, 0] := by
  funext idx; rw [wickClassCoeffs, wickCountsList_4440]; fin_cases idx <;> rfl
/-- Exact 20-class Wick coefficient vector for `(4, 4, 2, 0)`. -/
theorem wickClassCoeffs_4420 : wickClassCoeffs 4 4 2 0 =
    ![9, 0, 288, 144, 0, 0, 0, 0, 288, 0, 0, 0, 0, 0, 0, 192, 0, 24, 0, 0] := by
  funext idx; rw [wickClassCoeffs, wickCountsList_4420]; fin_cases idx <;> rfl
/-- Exact 20-class Wick coefficient vector for `(4, 2, 2, 0)`. -/
theorem wickClassCoeffs_4220 : wickClassCoeffs 4 2 2 0 =
    ![3, 0, 48, 30, 0, 0, 0, 0, 24, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0] := by
  funext idx; rw [wickClassCoeffs, wickCountsList_4220]; fin_cases idx <;> rfl
/-- Exact 20-class Wick coefficient vector for `(2, 2, 2, 0)`. -/
theorem wickClassCoeffs_2220 : wickClassCoeffs 2 2 2 0 =
    ![1, 0, 8, 6, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0] := by
  funext idx; rw [wickClassCoeffs, wickCountsList_2220]; fin_cases idx <;> rfl

noncomputable section

/-! ### 2. Four-Index Correlation Sums and Exact Evaluations -/

/-- Four-index correlation product sum over `Fin p` for a six-edge exponent vector. -/
def corrSixProd {p : ℕ} (R : Matrix (Fin p) (Fin p) ℝ) (e : Fin 6 → ℕ) : ℝ :=
  ∑ j₁ : Fin p, ∑ j₂ : Fin p, ∑ j₃ : Fin p, ∑ j₄ : Fin p,
    R j₁ j₂ ^ e 0 * R j₁ j₃ ^ e 1 * R j₁ j₄ ^ e 2 *
      R j₂ j₃ ^ e 3 * R j₂ j₄ ^ e 4 * R j₃ j₄ ^ e 5
theorem corrSixProd_def {p : ℕ} (R : Matrix (Fin p) (Fin p) ℝ) (e : Fin 6 → ℕ) :
    corrSixProd R e = ∑ j₁ : Fin p, ∑ j₂ : Fin p, ∑ j₃ : Fin p, ∑ j₄ : Fin p,
      R j₁ j₂ ^ e 0 * R j₁ j₃ ^ e 1 * R j₁ j₄ ^ e 2 *
         R j₂ j₃ ^ e 3 * R j₂ j₄ ^ e 4 * R j₃ j₄ ^ e 5 := by rfl

/-- Four-index correlation sum at canonical representative `idx : Fin 20`. -/
def corrSumS {p : ℕ} (R : Matrix (Fin p) (Fin p) ℝ) (idx : Fin 20) : ℝ :=
  corrSixProd R (tableOneRep idx)
theorem corrSumS_def {p : ℕ} (R : Matrix (Fin p) (Fin p) ℝ) (idx : Fin 20) :
    corrSumS R idx = corrSixProd R (tableOneRep idx) := by rfl
@[simp, grind =] theorem corrSumS_apply {p : ℕ} (R : Matrix (Fin p) (Fin p) ℝ) (idx : Fin 20) :
    corrSumS R idx = corrSixProd R (tableOneRep idx) := by rfl
private lemma corrSumS_eq_rep {p : ℕ} (R : Matrix (Fin p) (Fin p) ℝ) (idx : Fin 20) :
    corrSumS R idx = ∑ j₁ : Fin p, ∑ j₂ : Fin p, ∑ j₃ : Fin p, ∑ j₄ : Fin p,
      R j₁ j₂ ^ (repExp6Nat idx.1).e0 * R j₁ j₃ ^ (repExp6Nat idx.1).e1 *
        R j₁ j₄ ^ (repExp6Nat idx.1).e2 * R j₂ j₃ ^ (repExp6Nat idx.1).e3 *
        R j₂ j₄ ^ (repExp6Nat idx.1).e4 * R j₃ j₄ ^ (repExp6Nat idx.1).e5 := by
  rw [corrSumS_def, tableOneRep_eq_toFin6, corrSixProd_def]; rfl
private lemma corrSumS_of_rep {p : ℕ} (R : Matrix (Fin p) (Fin p) ℝ) (idx : Fin 20)
    (e0 e1 e2 e3 e4 e5 : ℕ) (h : repExp6Nat idx.1 = ⟨e0, e1, e2, e3, e4, e5⟩) :
    corrSumS R idx = ∑ j₁ : Fin p, ∑ j₂ : Fin p, ∑ j₃ : Fin p, ∑ j₄ : Fin p,
      R j₁ j₂ ^ e0 * R j₁ j₃ ^ e1 * R j₁ j₄ ^ e2 *
        R j₂ j₃ ^ e3 * R j₂ j₄ ^ e4 * R j₃ j₄ ^ e5 := by
  rw [corrSumS_eq_rep, h]

/-- Exact evaluation `corrSumS R 0 = p ^ 4` at exponent representative `![0, 0, 0, 0, 0, 0]`. -/
theorem corrSumS_zero {p : ℕ} (R : Matrix (Fin p) (Fin p) ℝ) :
    corrSumS R 0 = (p : ℝ) ^ 4 := by
  rw [corrSumS_of_rep R 0 0 0 0 0 0 0 rfl]
  simp only [pow_zero, mul_one, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  ring
/-- Exact evaluation `corrSumS R 17 = p ^ 2 * matEntryL4Pow R` at `![4, 0, 0, 0, 0, 0]`. -/
theorem corrSumS_seventeen {p : ℕ} (R : Matrix (Fin p) (Fin p) ℝ) :
    corrSumS R 17 = (p : ℝ) ^ 2 * matEntryL4Pow R := by
  rw [corrSumS_of_rep R 17 4 0 0 0 0 0 rfl, matEntryL4Pow_def]
  simp only [pow_zero, mul_one, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  simp_rw [← Finset.mul_sum]; ring

/-! ### 3. Deterministic and Asymptotic Correlation Sum Bounds (`lem:neglibileterms`) -/

private lemma card_mul_hadamard_cube_le {p : ℕ} (S : Matrix (Fin p) (Fin p) ℝ) :
    (p : ℝ) * (√(matEntryL4Pow (corrMatrix S)) * matEntryL4Pow (corrMatrix S)) ≤
      √(p : ℝ) * matEntryL4Pow (corrMatrix S) ^ 2 := by
  set L := matEntryL4Pow (corrMatrix S)
  have hL_nn : 0 ≤ L := matEntryL4Pow_nonneg _
  have hp_le : √(p : ℝ) ≤ √L := Real.sqrt_le_sqrt (card_le_matEntryL4Pow_corrMatrix S)
  calc (p : ℝ) * (√L * L)
      = √(p : ℝ) * (√(p : ℝ) * √L) * L := by
        nth_rw 1 [← Real.mul_self_sqrt (Nat.cast_nonneg p)]; ring
    _ ≤ √(p : ℝ) * (√L * √L) * L := by gcongr
    _ = √(p : ℝ) * L ^ 2 := by rw [Real.mul_self_sqrt hL_nn]; ring
private lemma l2_mul_l4_le {p : ℕ} (S : Matrix (Fin p) (Fin p) ℝ) :
    matEntryL2Sq (corrMatrix S) * matEntryL4Pow (corrMatrix S) ≤
      √(p : ℝ) * matEntryL4Pow (corrMatrix S) ^ 2 :=
  (mul_le_mul_of_nonneg_right (matEntryL2Sq_corrMatrix_le_sqrt_mul_l4Pow S)
    (matEntryL4Pow_nonneg _)).trans_eq (by ring)

private lemma trace_mul_three_eq {p : ℕ} (A B C : Matrix (Fin p) (Fin p) ℝ) :
    (A * B * C).trace = ∑ j₁ : Fin p, ∑ j₂ : Fin p, ∑ j₃ : Fin p,
      A j₁ j₂ * B j₂ j₃ * C j₃ j₁ := by
  simp only [Matrix.trace, Matrix.diag_apply, Matrix.mul_apply, Finset.sum_mul]
  exact Finset.sum_congr rfl fun _ _ ↦ Finset.sum_comm
private lemma trace_mul_four_eq {p : ℕ} (A B C D : Matrix (Fin p) (Fin p) ℝ) :
    ((A * B) * (C * D)).trace = ∑ j₁ : Fin p, ∑ j₂ : Fin p, ∑ j₃ : Fin p, ∑ j₄ : Fin p,
      A j₁ j₂ * D j₃ j₁ * B j₂ j₄ * C j₄ j₃ := by
  simp only [Matrix.trace, Matrix.diag_apply, Matrix.mul_apply]
  refine Finset.sum_congr rfl fun j₁ _ ↦ ?_
  simp_rw [Finset.sum_mul, Finset.mul_sum]; rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun j₂ _ ↦ ?_; rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun j₃ _ ↦ Finset.sum_congr rfl fun j₄ _ ↦ by ring
private lemma ones_quad_cube_eq {p : ℕ} (A : Matrix (Fin p) (Fin p) ℝ) :
    ((fun _ : Fin p ↦ (1 : ℝ)) ⬝ᵥ ((A ^ 3) *ᵥ fun _ ↦ (1 : ℝ))) =
      ∑ j₁ : Fin p, ∑ j₂ : Fin p, ∑ j₃ : Fin p, ∑ j₄ : Fin p,
        A j₁ j₂ * A j₂ j₃ * A j₃ j₄ := by
  rw [show A ^ 3 = A * A * A by rw [pow_succ, pow_two]]
  simp only [dotProduct, mulVec, one_mul, mul_one, Matrix.mul_apply]
  refine Finset.sum_congr rfl fun j₁ _ ↦ ?_; simp_rw [Finset.sum_mul]; rw [Finset.sum_comm]
  conv_lhs => arg 2; ext j₃; rw [Finset.sum_comm]
  rw [Finset.sum_comm]

private lemma abs_corrSumS_le_sum_abs {p : ℕ} (R : Matrix (Fin p) (Fin p) ℝ) (idx : Fin 20) :
    |corrSumS R idx| ≤ ∑ j₁ : Fin p, ∑ j₂ : Fin p, ∑ j₃ : Fin p, ∑ j₄ : Fin p,
      |R j₁ j₂| ^ (repExp6Nat idx.1).e0 * |R j₁ j₃| ^ (repExp6Nat idx.1).e1 *
        |R j₁ j₄| ^ (repExp6Nat idx.1).e2 * |R j₂ j₃| ^ (repExp6Nat idx.1).e3 *
        |R j₂ j₄| ^ (repExp6Nat idx.1).e4 * |R j₃ j₄| ^ (repExp6Nat idx.1).e5 := by
  rw [corrSumS_eq_rep]
  refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun j₁ _ ↦
    (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun j₂ _ ↦
      (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun j₃ _ ↦
        (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun j₄ _ ↦ ?_))))
  simp only [abs_mul, abs_pow, le_rfl]
private lemma abs_corrSumS_le_of_rep {p : ℕ} (R : Matrix (Fin p) (Fin p) ℝ) (idx : Fin 20)
    (e0 e1 e2 e3 e4 e5 : ℕ) (h : repExp6Nat idx.1 = ⟨e0, e1, e2, e3, e4, e5⟩) :
    |corrSumS R idx| ≤ ∑ j₁ : Fin p, ∑ j₂ : Fin p, ∑ j₃ : Fin p, ∑ j₄ : Fin p,
      |R j₁ j₂| ^ e0 * |R j₁ j₃| ^ e1 * |R j₁ j₄| ^ e2 *
        |R j₂ j₃| ^ e3 * |R j₂ j₄| ^ e4 * |R j₃ j₄| ^ e5 := by
  simpa only [h] using abs_corrSumS_le_sum_abs R idx
private lemma pow_le_one_of_abs_le_one {x : ℝ} (hx : |x| ≤ 1) (n : ℕ) : |x| ^ n ≤ 1 :=
  (pow_le_pow_left₀ (abs_nonneg x) hx n).trans_eq (one_pow n)

/-- Deterministic finite-`p` upper bound `|corrSumS R idx| ≤ p ^ (1 / 2) * ‖R‖₄⁸` for the ten
negligible four-index correlation sums (`idx ∈ {6, 7, 9, 10, 11, 12, 14, 16, 18, 19}`). -/
theorem abs_corrSumS_case1_le {p : ℕ} (hp : 0 < p) {S : Matrix (Fin p) (Fin p) ℝ}
    (hS : S.PosSemidef) (hdiag : ∀ j, 0 < S j j) {idx : Fin 20}
    (hidx : idx ∈ ({6, 7, 9, 10, 11, 12, 14, 16, 18, 19} : Finset (Fin 20))) :
    |corrSumS (corrMatrix S) idx| ≤ (p : ℝ) ^ (1 / 2 : ℝ) * matEntryL4Pow (corrMatrix S) ^ 2 := by
  set R := corrMatrix S
  have hR_psd : R.PosSemidef := corrMatrix_posSemidef hS hdiag
  have hR_symm : R.IsSymm := hR_psd.isHermitian.isSymm
  have hR_diag : ∀ j, R j j = 1 := corrMatrix_diag_of_pos hdiag
  have hR_abs : ∀ j k, |R j k| ≤ 1 := abs_corrMatrix_le_one hS hdiag
  have hp1 : (1 : ℝ) ≤ p := Nat.one_le_cast.mpr hp
  rw [← Real.sqrt_eq_rpow]
  have hA3_ones : ((fun _ : Fin p ↦ (1 : ℝ)) ⬝ᵥ (((R ⊙ R) ^ 3) *ᵥ fun _ ↦ (1 : ℝ))) ≤
      √(p : ℝ) * matEntryL4Pow R ^ 2 :=
    (ones_dotProduct_mulVec_le_card_mul_trace ((hR_psd.hadamard hR_psd).pow 3)).trans
      ((mul_le_mul_of_nonneg_left (trace_hadamard_sq_cube_le hR_psd) (Nat.cast_nonneg p)).trans
        (card_mul_hadamard_cube_le S))
  have hS10 : (∑ j₁ : Fin p, ∑ j₂ : Fin p, ∑ j₃ : Fin p, ∑ j₄ : Fin p,
      R j₁ j₂ ^ 2 * R j₁ j₃ ^ 2 * R j₂ j₄ ^ 2) ≤ √(p : ℝ) * matEntryL4Pow R ^ 2 := by
    suffices h : (∑ j₁ : Fin p, ∑ j₂ : Fin p, ∑ j₃ : Fin p, ∑ j₄ : Fin p,
        R j₁ j₂ ^ 2 * R j₁ j₃ ^ 2 * R j₂ j₄ ^ 2) =
        ((fun _ : Fin p ↦ (1 : ℝ)) ⬝ᵥ (((R ⊙ R) ^ 3) *ᵥ fun _ ↦ (1 : ℝ))) from h ▸ hA3_ones
    conv_lhs => arg 2; ext j₁; rw [Finset.sum_comm]
    rw [Finset.sum_comm, ones_quad_cube_eq]
    exact Finset.sum_congr rfl fun j₃ _ ↦ Finset.sum_congr rfl fun j₁ _ ↦
      Finset.sum_congr rfl fun j₂ _ ↦ Finset.sum_congr rfl fun j₄ _ ↦ by
        simp only [Matrix.hadamard_apply]; rw [hR_symm.apply j₁ j₃]; ring
  have hS13 : (∑ j₁ : Fin p, ∑ j₂ : Fin p, ∑ j₃ : Fin p, ∑ j₄ : Fin p,
      R j₁ j₂ ^ 2 * R j₁ j₃ ^ 2 * R j₂ j₃ ^ 2) ≤ √(p : ℝ) * matEntryL4Pow R ^ 2 := by
    have heq : (∑ j₁ : Fin p, ∑ j₂ : Fin p, ∑ j₃ : Fin p, ∑ j₄ : Fin p,
        R j₁ j₂ ^ 2 * R j₁ j₃ ^ 2 * R j₂ j₃ ^ 2) = (p : ℝ) * ((R ⊙ R) ^ 3).trace := by
      rw [show (R ⊙ R) ^ 3 = (R ⊙ R) * (R ⊙ R) * (R ⊙ R) by rw [pow_succ, pow_two],
        trace_mul_three_eq]
      simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
        Matrix.hadamard_apply]
      simp_rw [← Finset.mul_sum]; congr 1
      exact Finset.sum_congr rfl fun j₁ _ ↦ Finset.sum_congr rfl fun j₂ _ ↦
        Finset.sum_congr rfl fun j₃ _ ↦ by rw [hR_symm.apply j₃ j₁]; ring
    exact heq ▸ (mul_le_mul_of_nonneg_left (trace_hadamard_sq_cube_le hR_psd)
      (Nat.cast_nonneg p)).trans (card_mul_hadamard_cube_le S)
  have h78 : (∑ j₁ : Fin p, ∑ j₂ : Fin p, ∑ j₃ : Fin p, ∑ j₄ : Fin p,
      |R j₁ j₂| ^ 2 * |R j₁ j₃| * |R j₁ j₄| * |R j₂ j₃| * |R j₂ j₄|) ≤
        √(p : ℝ) * matEntryL4Pow R ^ 2 := by
    have hpt (j₁ j₂ j₃ j₄ : Fin p) :
        |R j₁ j₂| ^ 2 * |R j₁ j₃| * |R j₁ j₄| * |R j₂ j₃| * |R j₂ j₄| ≤
          (1 / 4 : ℝ) * (R j₁ j₂ ^ 2 * R j₁ j₃ ^ 2 * R j₂ j₃ ^ 2 +
            R j₁ j₂ ^ 2 * R j₁ j₃ ^ 2 * R j₂ j₄ ^ 2 + R j₁ j₂ ^ 2 * R j₁ j₄ ^ 2 * R j₂ j₃ ^ 2 +
            R j₁ j₂ ^ 2 * R j₁ j₄ ^ 2 * R j₂ j₄ ^ 2) := by
      have ha : 2 * (|R j₁ j₃| * |R j₁ j₄|) ≤ R j₁ j₃ ^ 2 + R j₁ j₄ ^ 2 := by
        nlinarith [sq_nonneg (|R j₁ j₃| - |R j₁ j₄|), sq_abs (R j₁ j₃), sq_abs (R j₁ j₄)]
      have hb : 2 * (|R j₂ j₃| * |R j₂ j₄|) ≤ R j₂ j₃ ^ 2 + R j₂ j₄ ^ 2 := by
        nlinarith [sq_nonneg (|R j₂ j₃| - |R j₂ j₄|), sq_abs (R j₂ j₃), sq_abs (R j₂ j₄)]
      rw [sq_abs]
      have hm := mul_le_mul_of_nonneg_left (mul_le_mul ha hb (by positivity) (by positivity))
        (sq_nonneg (R j₁ j₂))
      linarith
    have h14 (f : Fin p → Fin p → Fin p → Fin p → ℝ) :
        (∑ j₁, ∑ j₂, ∑ j₃, ∑ j₄, (1 / 4 : ℝ) * f j₁ j₂ j₃ j₄) =
          (1 / 4 : ℝ) * ∑ j₁, ∑ j₂, ∑ j₃, ∑ j₄, f j₁ j₂ j₃ j₄ := by simp_rw [Finset.mul_sum]
    have hswap34 (g : Fin p → Fin p → Fin p → Fin p → ℝ) :
        (∑ j₁, ∑ j₂, ∑ j₃, ∑ j₄, g j₁ j₂ j₄ j₃) = ∑ j₁, ∑ j₂, ∑ j₃, ∑ j₄, g j₁ j₂ j₃ j₄ :=
      Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦ Finset.sum_comm
    calc (∑ j₁ : Fin p, ∑ j₂ : Fin p, ∑ j₃ : Fin p, ∑ j₄ : Fin p,
          |R j₁ j₂| ^ 2 * |R j₁ j₃| * |R j₁ j₄| * |R j₂ j₃| * |R j₂ j₄|)
        ≤ ∑ j₁ : Fin p, ∑ j₂ : Fin p, ∑ j₃ : Fin p, ∑ j₄ : Fin p,
            (1 / 4 : ℝ) * (R j₁ j₂ ^ 2 * R j₁ j₃ ^ 2 * R j₂ j₃ ^ 2 +
              R j₁ j₂ ^ 2 * R j₁ j₃ ^ 2 * R j₂ j₄ ^ 2 + R j₁ j₂ ^ 2 * R j₁ j₄ ^ 2 * R j₂ j₃ ^ 2 +
              R j₁ j₂ ^ 2 * R j₁ j₄ ^ 2 * R j₂ j₄ ^ 2) :=
          Finset.sum_le_sum fun _ _ ↦ Finset.sum_le_sum fun _ _ ↦
            Finset.sum_le_sum fun _ _ ↦ Finset.sum_le_sum fun _ _ ↦ hpt _ _ _ _
      _ = (1 / 4 : ℝ) * (2 * (∑ j₁, ∑ j₂, ∑ j₃, ∑ j₄, R j₁ j₂ ^ 2 * R j₁ j₃ ^ 2 * R j₂ j₃ ^ 2) +
            2 * (∑ j₁, ∑ j₂, ∑ j₃, ∑ j₄, R j₁ j₂ ^ 2 * R j₁ j₃ ^ 2 * R j₂ j₄ ^ 2)) := by
          rw [h14]; simp only [Finset.sum_add_distrib]
          rw [hswap34 (fun j₁ j₂ j₃ j₄ ↦ R j₁ j₂ ^ 2 * R j₁ j₃ ^ 2 * R j₂ j₄ ^ 2),
            hswap34 (fun j₁ j₂ j₃ _ ↦ R j₁ j₂ ^ 2 * R j₁ j₃ ^ 2 * R j₂ j₃ ^ 2)]; ring
      _ ≤ √(p : ℝ) * matEntryL4Pow R ^ 2 := by linarith
  fin_cases hidx
  · exact (abs_corrSumS_le_of_rep R 6 2 1 1 1 1 0 rfl).trans
      (by simpa only [pow_zero, pow_one, mul_one] using h78)
  · refine (abs_corrSumS_le_of_rep R 7 2 1 1 1 1 2 rfl).trans (le_trans ?_ h78)
    simp only [pow_one]
    exact Finset.sum_le_sum fun j₁ _ ↦ Finset.sum_le_sum fun j₂ _ ↦
      Finset.sum_le_sum fun j₃ _ ↦ Finset.sum_le_sum fun j₄ _ ↦
        mul_le_of_le_one_right (by positivity) (pow_le_one_of_abs_le_one (hR_abs j₃ j₄) 2)
  · rw [corrSumS_of_rep R 9 2 2 0 0 2 0 rfl]; simp only [pow_zero, mul_one]
    rw [abs_of_nonneg (Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦
      Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ by positivity)]
    exact hS10
  · have heq : corrSumS R 10 = ((R ⊙ R) ^ 4).trace := by
      rw [corrSumS_of_rep R 10 2 2 0 0 2 2 rfl,
        show (R ⊙ R) ^ 4 = ((R ⊙ R) * (R ⊙ R)) * ((R ⊙ R) * (R ⊙ R)) by
          rw [show (4 : ℕ) = 2 + 2 by rfl, pow_add, pow_two], trace_mul_four_eq]
      simp only [pow_zero, mul_one, Matrix.hadamard_apply]
      exact Finset.sum_congr rfl fun j₁ _ ↦ Finset.sum_congr rfl fun j₂ _ ↦
        Finset.sum_congr rfl fun j₃ _ ↦ Finset.sum_congr rfl fun j₄ _ ↦ by
          rw [hR_symm.apply j₃ j₁, hR_symm.apply j₄ j₃]; ring
    rw [heq, abs_of_nonneg ((hR_psd.hadamard hR_psd).pow 4).trace_nonneg]
    exact (trace_hadamard_sq_four_le hR_psd).trans ((one_mul _).symm.trans_le
      (mul_le_mul_of_nonneg_right (Real.one_le_sqrt.mpr hp1) (sq_nonneg _)))
  · have heq : corrSumS R 11 = ((R ⊙ R) * (R ⊙ (R * R)) * (R ⊙ R)).trace := by
      rw [corrSumS_of_rep R 11 2 2 0 1 1 1 rfl, trace_mul_three_eq]
      simp only [pow_zero, pow_one, mul_one, Matrix.hadamard_apply, Matrix.mul_apply]
      refine Finset.sum_congr rfl fun j₁ _ ↦ Finset.sum_congr rfl fun j₂ _ ↦
        Finset.sum_congr rfl fun j₃ _ ↦ ?_
      simp_rw [Finset.mul_sum, Finset.sum_mul]
      exact Finset.sum_congr rfl fun j₄ _ ↦ by rw [hR_symm.apply j₃ j₁, hR_symm.apply j₄ j₃]; ring
    rw [heq]
    exact (abs_trace_hadamard_sq_mul_hadamard_mul_self_le hR_psd hR_diag).trans
      ((mul_comm _ _).trans_le (l2_mul_l4_le S))
  · rw [corrSumS_of_rep R 12 2 2 0 2 0 0 rfl]; simp only [pow_zero, mul_one]
    rw [abs_of_nonneg (Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦
      Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ by positivity)]
    exact hS13
  · let C : Matrix (Fin p) (Fin p) ℝ := Matrix.of fun j k ↦ R j k ^ 3
    let M : Matrix (Fin p) (Fin p) ℝ := C * R
    have heq : corrSumS R 14 = (M * M).trace := by
      rw [corrSumS_of_rep R 14 3 1 0 0 1 3 rfl, show M * M = (C * R) * (C * R) from rfl,
        trace_mul_four_eq]
      dsimp only [C]; simp only [pow_zero, pow_one, mul_one, Matrix.of_apply]
      exact Finset.sum_congr rfl fun j₁ _ ↦ Finset.sum_congr rfl fun j₂ _ ↦
        Finset.sum_congr rfl fun j₃ _ ↦ Finset.sum_congr rfl fun j₄ _ ↦ by
          rw [hR_symm.apply j₃ j₁, hR_symm.apply j₄ j₃]
    have htr_le : |(M * M).trace| ≤ matEntryL2Sq M := by
      have htr : (M * M).trace = ∑ jk : Fin p × Fin p, M jk.1 jk.2 * M jk.2 jk.1 := by
        rw [Matrix.trace, Fintype.sum_prod_type]; rfl
      have hcs := Finset.sum_mul_sq_le_sq_mul_sq (Finset.univ : Finset (Fin p × Fin p))
        (fun jk ↦ M jk.1 jk.2) (fun jk ↦ M jk.2 jk.1)
      have hm1 : (∑ jk : Fin p × Fin p, M jk.1 jk.2 ^ 2) = matEntryL2Sq M := by
        rw [matEntryL2Sq_def, ← Fintype.sum_prod_type']
      have hm2 : (∑ jk : Fin p × Fin p, M jk.2 jk.1 ^ 2) = matEntryL2Sq M := by
        rw [matEntryL2Sq_def, Fintype.sum_prod_type_right]
      rw [hm1, hm2, ← sq] at hcs; rw [htr, ← Real.sqrt_sq_eq_abs]
      exact (Real.sqrt_le_sqrt hcs).trans_eq (Real.sqrt_sq (matEntryL2Sq_nonneg M))
    have hM_le : matEntryL2Sq M ≤ matEntryL2Sq C * matEntryL2Sq R := by
      rw [matEntryL2Sq_def, matEntryL2Sq_def, matEntryL2Sq_def]
      calc (∑ j : Fin p, ∑ k : Fin p, M j k ^ 2)
          ≤ ∑ j : Fin p, ∑ k : Fin p, (∑ l : Fin p, C j l ^ 2) * (∑ l : Fin p, R l k ^ 2) :=
            Finset.sum_le_sum fun j _ ↦ Finset.sum_le_sum fun k _ ↦ by
              simpa only [M, Matrix.mul_apply] using
                Finset.sum_mul_sq_le_sq_mul_sq Finset.univ (fun l ↦ C j l) (fun l ↦ R l k)
        _ = (∑ j : Fin p, ∑ l : Fin p, C j l ^ 2) * (∑ k : Fin p, ∑ l : Fin p, R k l ^ 2) := by
            simp_rw [← Finset.mul_sum, ← Finset.sum_mul]; congr 1
            exact Finset.sum_congr rfl fun k _ ↦ Finset.sum_congr rfl fun l _ ↦ by
              rw [hR_symm.apply l k]
    have hC_le : matEntryL2Sq C ≤ matEntryL4Pow R := by
      rw [matEntryL2Sq_def, matEntryL4Pow_def]
      refine Finset.sum_le_sum fun j _ ↦ Finset.sum_le_sum fun k _ ↦ ?_
      have h6 : C j k ^ 2 = |R j k| ^ 2 * R j k ^ 4 := by
        simp only [C, Matrix.of_apply, sq_abs]; ring
      exact h6 ▸ mul_le_of_le_one_left (by positivity) (pow_le_one_of_abs_le_one (hR_abs j k) 2)
    rw [heq]; exact htr_le.trans (hM_le.trans ((mul_le_mul_of_nonneg_right hC_le
      (matEntryL2Sq_nonneg R)).trans ((mul_comm _ _).trans_le (l2_mul_l4_le S))))
  · refine (abs_corrSumS_le_of_rep R 16 3 1 0 1 0 2 rfl).trans ?_
    simp only [pow_zero, pow_one, mul_one, sq_abs]
    have hpt (j₁ j₂ j₃ j₄ : Fin p) :
        |R j₁ j₂| ^ 3 * |R j₁ j₃| * |R j₂ j₃| * R j₃ j₄ ^ 2 ≤
          (1 / 2 : ℝ) * ((R ⊙ R) j₂ j₁ * (R ⊙ R) j₁ j₃ * (R ⊙ R) j₃ j₄ +
            (R ⊙ R) j₁ j₂ * (R ⊙ R) j₂ j₃ * (R ⊙ R) j₃ j₄) := by
      simp only [Matrix.hadamard_apply, ← sq, hR_symm.apply j₁ j₂]
      have h1 : |R j₁ j₂| ^ 3 ≤ R j₁ j₂ ^ 2 := by
        rw [pow_succ', sq_abs]; exact mul_le_of_le_one_left (sq_nonneg _) (hR_abs j₁ j₂)
      have h2 : 2 * (|R j₁ j₃| * |R j₂ j₃|) ≤ R j₁ j₃ ^ 2 + R j₂ j₃ ^ 2 := by
        nlinarith [sq_nonneg (|R j₁ j₃| - |R j₂ j₃|), sq_abs (R j₁ j₃), sq_abs (R j₂ j₃)]
      have hm := mul_le_mul_of_nonneg_right (mul_le_mul h1 h2 (by positivity) (sq_nonneg _))
        (sq_nonneg (R j₃ j₄))
      linarith
    have h12 (f : Fin p → Fin p → Fin p → Fin p → ℝ) :
        (∑ j₁, ∑ j₂, ∑ j₃, ∑ j₄, (1 / 2 : ℝ) * f j₁ j₂ j₃ j₄) =
          (1 / 2 : ℝ) * ∑ j₁, ∑ j₂, ∑ j₃, ∑ j₄, f j₁ j₂ j₃ j₄ := by simp_rw [Finset.mul_sum]
    calc (∑ j₁ : Fin p, ∑ j₂ : Fin p, ∑ j₃ : Fin p, ∑ j₄ : Fin p,
          |R j₁ j₂| ^ 3 * |R j₁ j₃| * |R j₂ j₃| * R j₃ j₄ ^ 2)
        ≤ ∑ j₁ : Fin p, ∑ j₂ : Fin p, ∑ j₃ : Fin p, ∑ j₄ : Fin p,
            (1 / 2 : ℝ) * ((R ⊙ R) j₂ j₁ * (R ⊙ R) j₁ j₃ * (R ⊙ R) j₃ j₄ +
              (R ⊙ R) j₁ j₂ * (R ⊙ R) j₂ j₃ * (R ⊙ R) j₃ j₄) :=
          Finset.sum_le_sum fun _ _ ↦ Finset.sum_le_sum fun _ _ ↦
            Finset.sum_le_sum fun _ _ ↦ Finset.sum_le_sum fun _ _ ↦ hpt _ _ _ _
      _ = (1 / 2 : ℝ) * (((fun _ : Fin p ↦ (1 : ℝ)) ⬝ᵥ (((R ⊙ R) ^ 3) *ᵥ fun _ ↦ (1 : ℝ))) +
            ((fun _ : Fin p ↦ (1 : ℝ)) ⬝ᵥ (((R ⊙ R) ^ 3) *ᵥ fun _ ↦ (1 : ℝ)))) := by
          rw [h12]; simp only [Finset.sum_add_distrib, ones_quad_cube_eq]
          congr 2; exact Finset.sum_comm
      _ ≤ √(p : ℝ) * matEntryL4Pow R ^ 2 := by linarith
  · have heq : corrSumS R 18 = matEntryL4Pow R * matEntryL2Sq R := by
      rw [corrSumS_of_rep R 18 4 0 0 0 0 2 rfl, matEntryL4Pow_def, matEntryL2Sq_def]
      simp only [pow_zero, mul_one]; simp_rw [← Finset.mul_sum, ← Finset.sum_mul]
    rw [heq, abs_of_nonneg (mul_nonneg (matEntryL4Pow_nonneg R) (matEntryL2Sq_nonneg R)), mul_comm]
    exact l2_mul_l4_le S
  · have heq : corrSumS R 19 = matEntryL4Pow R ^ 2 := by
      rw [corrSumS_of_rep R 19 4 0 0 0 0 4 rfl, matEntryL4Pow_def, sq]
      simp only [pow_zero, mul_one]; simp_rw [← Finset.mul_sum, ← Finset.sum_mul]
    rw [heq, abs_of_nonneg (sq_nonneg _)]
    exact (one_mul _).symm.trans_le
      (mul_le_mul_of_nonneg_right (Real.one_le_sqrt.mpr hp1) (sq_nonneg _))

private lemma card_sq_mul_l2_le {p : ℕ} (S : Matrix (Fin p) (Fin p) ℝ) :
    (p : ℝ) ^ 2 * matEntryL2Sq (corrMatrix S) ≤
      (p : ℝ) ^ (3 / 2 : ℝ) * matEntryL4Pow (corrMatrix S) ^ 2 := by
  set R := corrMatrix S; set L := matEntryL4Pow R
  have hp_nn : (0 : ℝ) ≤ p := Nat.cast_nonneg p
  have hL_nn : 0 ≤ L := matEntryL4Pow_nonneg R
  have hp_le : (p : ℝ) ≤ L := card_le_matEntryL4Pow_corrMatrix S
  have hsp_le : √(p : ℝ) ≤ √L := Real.sqrt_le_sqrt hp_le
  have hl2 : matEntryL2Sq R ≤ (p : ℝ) * √L := by
    have hsq := Real.le_sqrt_of_sq_le (matEntryL2Sq_sq_le_card_sq_mul_matEntryL4Pow R)
    rwa [Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq hp_nn] at hsq
  rw [show (3 / 2 : ℝ) = 1 + 1 / 2 by norm_num, Real.rpow_add' hp_nn (by norm_num),
    Real.rpow_one, ← Real.sqrt_eq_rpow]
  calc (p : ℝ) ^ 2 * matEntryL2Sq R
      ≤ (p : ℝ) ^ 2 * ((p : ℝ) * √L) := mul_le_mul_of_nonneg_left hl2 (sq_nonneg _)
    _ = ((p : ℝ) * √(p : ℝ)) * ((p : ℝ) * √(p : ℝ)) * √L := by
        nth_rw 2 [← Real.mul_self_sqrt hp_nn]; ring
    _ ≤ ((p : ℝ) * √(p : ℝ)) * (L * √L) * √L := by gcongr
    _ = (p : ℝ) * √(p : ℝ) * L ^ 2 := by
        rw [show ((p : ℝ) * √(p : ℝ)) * (L * √L) * √L =
          (p : ℝ) * √(p : ℝ) * L * (√L * √L) by ring, Real.mul_self_sqrt hL_nn]; ring
private lemma abs_corrSumS_le_card_sq_mul_l2 {p : ℕ} {R : Matrix (Fin p) (Fin p) ℝ}
    (habs : ∀ j k, |R j k| ≤ 1) {idx : Fin 20} (he : 2 ≤ (repExp6Nat idx.1).e0) :
    |corrSumS R idx| ≤ (p : ℝ) ^ 2 * matEntryL2Sq R := by
  refine (abs_corrSumS_le_sum_abs R idx).trans ?_
  calc (∑ j₁ : Fin p, ∑ j₂ : Fin p, ∑ j₃ : Fin p, ∑ j₄ : Fin p,
        |R j₁ j₂| ^ (repExp6Nat idx.1).e0 * |R j₁ j₃| ^ (repExp6Nat idx.1).e1 *
          |R j₁ j₄| ^ (repExp6Nat idx.1).e2 * |R j₂ j₃| ^ (repExp6Nat idx.1).e3 *
          |R j₂ j₄| ^ (repExp6Nat idx.1).e4 * |R j₃ j₄| ^ (repExp6Nat idx.1).e5)
      ≤ ∑ j₁ : Fin p, ∑ j₂ : Fin p, ∑ _j₃ : Fin p, ∑ _j₄ : Fin p, R j₁ j₂ ^ 2 := by
        refine Finset.sum_le_sum fun j₁ _ ↦ Finset.sum_le_sum fun j₂ _ ↦
          Finset.sum_le_sum fun j₃ _ ↦ Finset.sum_le_sum fun j₄ _ ↦ ?_
        obtain ⟨d, hd⟩ := Nat.exists_eq_add_of_le he
        have h0 : |R j₁ j₂| ^ (repExp6Nat idx.1).e0 ≤ R j₁ j₂ ^ 2 := by
          rw [hd, pow_add, sq_abs]
          exact mul_le_of_le_one_right (sq_nonneg _) (pow_le_one_of_abs_le_one (habs j₁ j₂) d)
        have hrest : |R j₁ j₃| ^ (repExp6Nat idx.1).e1 * |R j₁ j₄| ^ (repExp6Nat idx.1).e2 *
            |R j₂ j₃| ^ (repExp6Nat idx.1).e3 * |R j₂ j₄| ^ (repExp6Nat idx.1).e4 *
            |R j₃ j₄| ^ (repExp6Nat idx.1).e5 ≤ 1 := by
          have p1 := pow_le_one_of_abs_le_one (habs j₁ j₃) (repExp6Nat idx.1).e1
          have p2 := pow_le_one_of_abs_le_one (habs j₁ j₄) (repExp6Nat idx.1).e2
          have p3 := pow_le_one_of_abs_le_one (habs j₂ j₃) (repExp6Nat idx.1).e3
          have p4 := pow_le_one_of_abs_le_one (habs j₂ j₄) (repExp6Nat idx.1).e4
          have p5 := pow_le_one_of_abs_le_one (habs j₃ j₄) (repExp6Nat idx.1).e5
          exact (by gcongr : _ ≤ (1 : ℝ) * 1 * 1 * 1 * 1).trans_eq (by norm_num)
        exact (by ring : _ = |R j₁ j₂| ^ (repExp6Nat idx.1).e0 * _).trans_le
          ((mul_le_mul h0 hrest (by positivity) (sq_nonneg _)).trans_eq (mul_one _))
    _ = (p : ℝ) ^ 2 * matEntryL2Sq R := by
        rw [matEntryL2Sq_def]; simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin,
          nsmul_eq_mul]; simp_rw [← Finset.mul_sum]; ring

/-- Deterministic finite-`p` upper bound `|corrSumS R idx| ≤ p ^ (3 / 2) * ‖R‖₄⁸` for the eight
moderate four-index correlation sums (`idx ∈ {1, 2, 3, 4, 5, 8, 13, 15}`). -/
theorem abs_corrSumS_case2_le {p : ℕ} (hp : 0 < p) {S : Matrix (Fin p) (Fin p) ℝ}
    (hS : S.PosSemidef) (hdiag : ∀ j, 0 < S j j) {idx : Fin 20}
    (hidx : idx ∈ ({1, 2, 3, 4, 5, 8, 13, 15} : Finset (Fin 20))) :
    |corrSumS (corrMatrix S) idx| ≤ (p : ℝ) ^ (3 / 2 : ℝ) * matEntryL4Pow (corrMatrix S) ^ 2 := by
  set R := corrMatrix S
  have hR_psd : R.PosSemidef := corrMatrix_posSemidef hS hdiag
  have hR_symm : R.IsSymm := hR_psd.isHermitian.isSymm
  have hR_abs : ∀ j k, |R j k| ≤ 1 := abs_corrMatrix_le_one hS hdiag
  have hp1 : (1 : ℝ) ≤ p := Nat.one_le_cast.mpr hp
  have hp_nn : (0 : ℝ) ≤ p := Nat.cast_nonneg p
  have hrpow : (p : ℝ) ^ (3 / 2 : ℝ) = (p : ℝ) * √(p : ℝ) := by
    rw [show (3 / 2 : ℝ) = 1 + 1 / 2 by norm_num, Real.rpow_add' hp_nn (by norm_num),
      Real.rpow_one, Real.sqrt_eq_rpow]
  fin_cases hidx
  · have heq : corrSumS R 1 = nu R 4 := by
      rw [corrSumS_of_rep R 1 1 1 0 0 1 1 rfl, nu_def, show R ^ 4 = (R * R) * (R * R) by
        rw [show (4 : ℕ) = 2 + 2 by rfl, pow_add, pow_two], trace_mul_four_eq]
      simp only [pow_zero, pow_one, mul_one]
      exact Finset.sum_congr rfl fun j₁ _ ↦ Finset.sum_congr rfl fun j₂ _ ↦
        Finset.sum_congr rfl fun j₃ _ ↦ Finset.sum_congr rfl fun j₄ _ ↦ by
          rw [hR_symm.apply j₃ j₁, hR_symm.apply j₄ j₃]
    rw [heq, abs_of_nonneg (nu_nonneg hR_psd 4), hrpow]
    have hl2_sq : matEntryL2Sq R ^ 2 ≤ (p : ℝ) * matEntryL4Pow R ^ 2 :=
      (pow_le_pow_left₀ (matEntryL2Sq_nonneg R)
        (matEntryL2Sq_corrMatrix_le_sqrt_mul_l4Pow S) 2).trans_eq
        (by rw [mul_pow, Real.sq_sqrt hp_nn])
    calc nu R 4 ≤ nu R 2 ^ 2 := nu_four_le_nu_two_sq hR_psd
      _ = matEntryL2Sq R ^ 2 := by rw [nu_two_eq_matEntryL2Sq hR_symm]
      _ ≤ (p : ℝ) * 1 * matEntryL4Pow R ^ 2 := by linarith
      _ ≤ (p : ℝ) * √(p : ℝ) * matEntryL4Pow R ^ 2 := by gcongr; exact Real.one_le_sqrt.mpr hp1
  · have heq : corrSumS R 2 = (p : ℝ) * nu R 3 := by
      rw [corrSumS_of_rep R 2 1 1 0 1 0 0 rfl, nu_def, show R ^ 3 = R * R * R by
        rw [pow_succ, pow_two], trace_mul_three_eq]
      simp only [pow_zero, pow_one, mul_one, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
        nsmul_eq_mul]
      simp_rw [← Finset.mul_sum]; congr 1
      exact Finset.sum_congr rfl fun j₁ _ ↦ Finset.sum_congr rfl fun j₂ _ ↦
        Finset.sum_congr rfl fun j₃ _ ↦ by rw [hR_symm.apply j₃ j₁]; ring
    rw [heq, abs_of_nonneg (mul_nonneg hp_nn (nu_nonneg hR_psd 3)), hrpow]
    set L2 := matEntryL2Sq R; set L4 := matEntryL4Pow R
    have hl2 : L2 ≤ √(p : ℝ) * L4 := matEntryL2Sq_corrMatrix_le_sqrt_mul_l4Pow S
    have hsp_L4 : √(p : ℝ) ≤ L4 :=
      (le_mul_of_one_le_right (Real.sqrt_nonneg _) (Real.one_le_sqrt.mpr hp1)).trans
        ((Real.mul_self_sqrt hp_nn).trans_le (card_le_matEntryL4Pow_corrMatrix S))
    have hl2_le_sq : L2 ≤ L4 ^ 2 :=
      hl2.trans ((mul_le_mul_of_nonneg_right hsp_L4 (matEntryL4Pow_nonneg R)).trans_eq (sq L4).symm)
    have hl2_sq : L2 ^ 2 ≤ (p : ℝ) * L4 ^ 2 :=
      (pow_le_pow_left₀ (matEntryL2Sq_nonneg R) hl2 2).trans_eq
        (by rw [mul_pow, Real.sq_sqrt hp_nn])
    have hsq_bd : ((p : ℝ) * (√L2 * L2)) ^ 2 ≤ ((p : ℝ) * √(p : ℝ) * L4 ^ 2) ^ 2 := by
      calc ((p : ℝ) * (√L2 * L2)) ^ 2
          = (p : ℝ) ^ 2 * (L2 ^ 2 * L2) := by
            rw [mul_pow, mul_pow, Real.sq_sqrt (matEntryL2Sq_nonneg R)]; ring
        _ ≤ (p : ℝ) ^ 2 * (((p : ℝ) * L4 ^ 2) * L4 ^ 2) :=
            mul_le_mul_of_nonneg_left
              (mul_le_mul hl2_sq hl2_le_sq (matEntryL2Sq_nonneg R) (by positivity)) (sq_nonneg _)
        _ = ((p : ℝ) * √(p : ℝ) * L4 ^ 2) ^ 2 := by rw [mul_pow, mul_pow, Real.sq_sqrt hp_nn]; ring
    have hnu3 : nu R 3 ≤ √L2 * L2 := by
      simpa only [nu_two_eq_matEntryL2Sq hR_symm] using nu_three_le_sqrt_nu_two_mul_nu_two hR_psd
    exact (mul_le_mul_of_nonneg_left hnu3 hp_nn).trans
      ((abs_le_of_sq_le_sq' hsq_bd (by positivity)).2)
  all_goals exact (abs_corrSumS_le_card_sq_mul_l2 hR_abs (by decide)).trans (card_sq_mul_l2_le S)

/-- Weakened exponent corollary `|corrSumS R idx| ≤ p ^ (13 / 8) * ‖R‖₄⁸` for the eight moderate
four-index correlation sums. -/
theorem abs_corrSumS_case2_le_rpow {p : ℕ} (hp : 0 < p) {S : Matrix (Fin p) (Fin p) ℝ}
    (hS : S.PosSemidef) (hdiag : ∀ j, 0 < S j j) {idx : Fin 20}
    (hidx : idx ∈ ({1, 2, 3, 4, 5, 8, 13, 15} : Finset (Fin 20))) :
    |corrSumS (corrMatrix S) idx| ≤ (p : ℝ) ^ (13 / 8 : ℝ) * matEntryL4Pow (corrMatrix S) ^ 2 :=
  (abs_corrSumS_case2_le hp hS hdiag hidx).trans <|
    mul_le_mul_of_nonneg_right
      (Real.rpow_le_rpow_of_exponent_le (Nat.one_le_cast.mpr hp) (by norm_num)) (sq_nonneg _)

/-- Asymptotic `o(p ‖R‖₄⁸)` bound for the ten negligible correlation sums under the elliptical null
array. -/
theorem tendsto_corrSumS_case1 {n p : ℕ → ℕ} {Ω : ℕ → Type*} [∀ k, MeasurableSpace (Ω k)]
    {P : ∀ k, Measure (Ω k)} {S : ∀ k, Matrix (Fin (p k)) (Fin (p k)) ℝ}
    {u : ∀ k, Fin (n k) → Ω k → Metric.sphere (0 : EuclideanSpace ℝ (Fin (p k))) 1}
    {ξ : ∀ k, Fin (n k) → Ω k → ℝ} {τ : ℝ} (h : IsEllipticalNullArray n p P S u ξ τ)
    {idx : Fin 20} (hidx : idx ∈ ({6, 7, 9, 10, 11, 12, 14, 16, 18, 19} : Finset (Fin 20))) :
    Tendsto (fun k ↦ corrSumS (corrMatrix (S k)) idx /
      ((p k : ℝ) * matEntryL4Pow (corrMatrix (S k)) ^ 2)) atTop (𝓝 0) := by
  obtain ⟨c₁, hc₁, _, _, hp_asymp⟩ := h.p_asymp_n
  have hp_tendsto : Tendsto (fun k ↦ (p k : ℝ)) atTop atTop :=
    tendsto_atTop_mono' atTop (hp_asymp.mono fun _ hk ↦ hk.1)
      (Tendsto.const_mul_atTop hc₁ (tendsto_natCast_atTop_atTop.comp h.n_tendsto))
  refine squeeze_zero_norm (fun k ↦ ?_)
    (tendsto_inv_atTop_zero.comp (Real.tendsto_sqrt_atTop.comp hp_tendsto))
  set L := matEntryL4Pow (corrMatrix (S k))
  have hp_pos : (0 : ℝ) < p k := Nat.cast_pos.mpr (h.p_pos k)
  have hL_pos : 0 < L := lt_of_lt_of_le hp_pos (card_le_matEntryL4Pow_corrMatrix (S k))
  rw [Real.norm_eq_abs, abs_div, abs_of_pos (mul_pos hp_pos (sq_pos_of_pos hL_pos))]
  calc |corrSumS (corrMatrix (S k)) idx| / ((p k : ℝ) * L ^ 2)
      ≤ ((p k : ℝ) ^ (1 / 2 : ℝ) * L ^ 2) / ((p k : ℝ) * L ^ 2) :=
        div_le_div_of_nonneg_right
          (abs_corrSumS_case1_le (h.p_pos k) (h.sigma_posSemidef k) (h.sigma_diag_pos k) hidx)
          (by positivity)
    _ = (√(p k : ℝ))⁻¹ := by
        rw [← Real.sqrt_eq_rpow, mul_div_mul_right _ _ (pow_ne_zero 2 hL_pos.ne')]
        nth_rw 2 [← Real.mul_self_sqrt hp_pos.le]
        rw [div_mul_eq_div_mul_one_div, div_self (Real.sqrt_pos.mpr hp_pos).ne', one_mul, one_div]

/-- Asymptotic `O(p ^ (13 / 8) ‖R‖₄⁸)` bound for the eight moderate correlation sums under the
elliptical null array. -/
theorem exists_bound_corrSumS_case2 {n p : ℕ → ℕ} {Ω : ℕ → Type*} [∀ k, MeasurableSpace (Ω k)]
    {P : ∀ k, Measure (Ω k)} {S : ∀ k, Matrix (Fin (p k)) (Fin (p k)) ℝ}
    {u : ∀ k, Fin (n k) → Ω k → Metric.sphere (0 : EuclideanSpace ℝ (Fin (p k))) 1}
    {ξ : ∀ k, Fin (n k) → Ω k → ℝ} {τ : ℝ} (h : IsEllipticalNullArray n p P S u ξ τ)
    {idx : Fin 20} (hidx : idx ∈ ({1, 2, 3, 4, 5, 8, 13, 15} : Finset (Fin 20))) :
    ∃ C : ℝ, 0 < C ∧ ∀ᶠ k in atTop, |corrSumS (corrMatrix (S k)) idx| ≤
      C * ((p k : ℝ) ^ (13 / 8 : ℝ) * matEntryL4Pow (corrMatrix (S k)) ^ 2) :=
  ⟨1, one_pos, Filter.Eventually.of_forall fun k ↦ by
    rw [one_mul]
    exact abs_corrSumS_case2_le_rpow (h.p_pos k) (h.sigma_posSemidef k) (h.sigma_diag_pos k) hidx⟩

/-! ### 4. Gaussian Stein Recurrence and Four-Coordinate Wick Identities -/

/-- Four-index sum of Gaussian mixed coordinate moments
`∑_{j₁, j₂, j₃, j₄} E[(S^{1/2} z)_{j₁}^{k₁} (S^{1/2} z)_{j₂}^{k₂}
  (S^{1/2} z)_{j₃}^{k₃} (S^{1/2} z)_{j₄}^{k₄}]` for `z ~ N(0, I_p)`. -/
def gaussCoordSum {p : ℕ} (S : Matrix (Fin p) (Fin p) ℝ) (k₁ k₂ k₃ k₄ : ℕ) : ℝ :=
  ∑ j₁ : Fin p, ∑ j₂ : Fin p, ∑ j₃ : Fin p, ∑ j₄ : Fin p,
    ∫ z : EuclideanSpace ℝ (Fin p),
      ((CFC.sqrt S).toEuclideanLin z j₁) ^ k₁ * ((CFC.sqrt S).toEuclideanLin z j₂) ^ k₂ *
        ((CFC.sqrt S).toEuclideanLin z j₃) ^ k₃ * ((CFC.sqrt S).toEuclideanLin z j₄) ^ k₄
      ∂stdGaussian (EuclideanSpace ℝ (Fin p))

theorem gaussCoordSum_def {p : ℕ} (S : Matrix (Fin p) (Fin p) ℝ) (k₁ k₂ k₃ k₄ : ℕ) :
    gaussCoordSum S k₁ k₂ k₃ k₄ = ∑ j₁ : Fin p, ∑ j₂ : Fin p, ∑ j₃ : Fin p, ∑ j₄ : Fin p,
      ∫ z : EuclideanSpace ℝ (Fin p),
        ((CFC.sqrt S).toEuclideanLin z j₁) ^ k₁ * ((CFC.sqrt S).toEuclideanLin z j₂) ^ k₂ *
          ((CFC.sqrt S).toEuclideanLin z j₃) ^ k₃ * ((CFC.sqrt S).toEuclideanLin z j₄) ^ k₄
        ∂stdGaussian (EuclideanSpace ℝ (Fin p)) := by rfl

private lemma integrable_eval_gaussianReal (P : ℝ[X]) :
    Integrable (fun x : ℝ ↦ P.eval x) (gaussianReal 0 1) := by
  induction P using Polynomial.induction_on' with
  | add p q hp hq =>
    exact (hp.add hq).congr (Filter.Eventually.of_forall fun _ ↦ Polynomial.eval_add.symm)
  | monomial n a =>
    have hn : Integrable (fun x : ℝ ↦ x ^ n) (gaussianReal 0 1) := by
      by_cases h0 : n = 0
      · simp [h0]
      · exact ((IsGaussian.memLp_id (gaussianReal (0 : ℝ) 1) n
          (ENNReal.natCast_ne_top n)).integrable_norm_pow h0).mono' (by fun_prop)
          (Filter.Eventually.of_forall fun _ ↦ by simp)
    exact (hn.const_mul a).congr (Filter.Eventually.of_forall fun _ ↦ Polynomial.eval_monomial.symm)
private lemma integral_pow_succ_gaussianReal (n : ℕ) :
    ∫ x : ℝ, x ^ (n + 1) ∂gaussianReal 0 1 =
      (n : ℝ) * ∫ x : ℝ, x ^ (n - 1) ∂gaussianReal 0 1 := by
  have hodd (m : ℕ) : ∫ x : ℝ, x ^ (2 * m + 1) ∂gaussianReal 0 1 = 0 := by
    simpa [ProbabilityTheory.centralMoment, integral_id_gaussianReal] using
      TauCeti.Probability.centralMoment_id_two_mul_add_one_gaussianReal 0 1 m
  rcases Nat.even_or_odd n with ⟨m, rfl⟩ | ⟨m, rfl⟩
  · rw [show m + m + 1 = 2 * m + 1 by omega, hodd m]
    rcases m with _ | m' <;>
      [simp; rw [show m' + 1 + (m' + 1) - 1 = 2 * m' + 1 by omega, hodd m', mul_zero]]
  · have hev1 : ∫ x : ℝ, x ^ (2 * (m + 1)) ∂gaussianReal 0 1 =
        (Nat.doubleFactorial (2 * (m + 1) - 1) : ℝ) := by
      simpa using TauCeti.Probability.integral_sub_pow_two_mul_gaussianReal 0 1 (m + 1)
    have hev0 : ∫ x : ℝ, x ^ (2 * m) ∂gaussianReal 0 1 =
        (Nat.doubleFactorial (2 * m - 1) : ℝ) := by
      simpa using TauCeti.Probability.integral_sub_pow_two_mul_gaussianReal 0 1 m
    rw [show 2 * m + 1 + 1 = 2 * (m + 1) by omega, show 2 * m + 1 - 1 = 2 * m by omega,
      hev1, hev0, show 2 * (m + 1) - 1 = 2 * m + 1 by omega, Nat.doubleFactorial_add_one]
    push_cast; ring
private lemma integral_mul_eval_gaussianReal (P : ℝ[X]) :
    ∫ x : ℝ, x * P.eval x ∂gaussianReal 0 1 =
      ∫ x : ℝ, P.derivative.eval x ∂gaussianReal 0 1 := by
  induction P using Polynomial.induction_on' with
  | add p q hp hq =>
    have hip : Integrable (fun x : ℝ ↦ x * p.eval x) (gaussianReal 0 1) :=
      (integrable_eval_gaussianReal (Polynomial.X * p)).congr
        (Filter.Eventually.of_forall fun _ ↦ by simp)
    have hiq : Integrable (fun x : ℝ ↦ x * q.eval x) (gaussianReal 0 1) :=
      (integrable_eval_gaussianReal (Polynomial.X * q)).congr
        (Filter.Eventually.of_forall fun _ ↦ by simp)
    simp_rw [Polynomial.eval_add, mul_add, Polynomial.derivative_add, Polynomial.eval_add]
    rw [integral_add hip hiq, integral_add (integrable_eval_gaussianReal _)
      (integrable_eval_gaussianReal _), hp, hq]
  | monomial n a =>
    simp_rw [Polynomial.eval_monomial, Polynomial.derivative_monomial, Polynomial.eval_monomial]
    rw [show (fun x : ℝ ↦ x * (a * x ^ n)) = fun x ↦ a * x ^ (n + 1) from
      funext fun x ↦ by rw [pow_succ]; ring, integral_const_mul, integral_const_mul,
      integral_pow_succ_gaussianReal, mul_assoc]
private lemma integrable_prod_inner_pow_stdGaussian {p : ℕ}
    (v : Fin 4 → EuclideanSpace ℝ (Fin p)) (k : Fin 4 → ℕ) :
    Integrable (fun z : EuclideanSpace ℝ (Fin p) ↦ ∏ b : Fin 4, ⟪v b, z⟫_ℝ ^ k b)
      (stdGaussian (EuclideanSpace ℝ (Fin p))) := by
  let E := EuclideanSpace ℝ (Fin p); let D : ℕ := ∑ b : Fin 4, k b
  have hnorm_int : Integrable (fun z : E ↦ ‖z‖ ^ D) (stdGaussian E) := by
    by_cases hD : D = 0 <;> [simp [hD]; exact (IsGaussian.memLp_id (stdGaussian E) D
      (ENNReal.natCast_ne_top D)).integrable_norm_pow hD]
  refine (hnorm_int.const_mul (∏ b : Fin 4, ‖v b‖ ^ k b)).mono'
    (Continuous.aestronglyMeasurable (by fun_prop)) (Filter.Eventually.of_forall fun z ↦ ?_)
  rw [Real.norm_eq_abs, Finset.abs_prod]
  calc (∏ b : Fin 4, |⟪v b, z⟫_ℝ ^ k b|)
      ≤ ∏ b : Fin 4, (‖v b‖ * ‖z‖) ^ k b :=
        Finset.prod_le_prod₀ (fun _ _ ↦ abs_nonneg _) fun b _ ↦ by
          rw [abs_pow]; exact pow_le_pow_left₀ (abs_nonneg _) (abs_real_inner_le_norm (v b) z) (k b)
    _ = (∏ b : Fin 4, ‖v b‖ ^ k b) * ‖z‖ ^ D := by
        simp_rw [mul_pow, Finset.prod_mul_distrib, Finset.prod_pow_eq_pow_sum, D]

/-- Four-coordinate Gaussian mixed monomials are integrable under `stdGaussian`. -/
theorem integrable_gaussCoordProd_stdGaussian {p : ℕ} (S : Matrix (Fin p) (Fin p) ℝ)
    (j₁ j₂ j₃ j₄ : Fin p) (k₁ k₂ k₃ k₄ : ℕ) :
    Integrable (fun z : EuclideanSpace ℝ (Fin p) ↦
      ((CFC.sqrt S).toEuclideanLin z j₁) ^ k₁ * ((CFC.sqrt S).toEuclideanLin z j₂) ^ k₂ *
        ((CFC.sqrt S).toEuclideanLin z j₃) ^ k₃ * ((CFC.sqrt S).toEuclideanLin z j₄) ^ k₄)
      (stdGaussian (EuclideanSpace ℝ (Fin p))) := by
  let v : Fin 4 → EuclideanSpace ℝ (Fin p) := fun b ↦
    ((CFC.sqrt S)ᵀ).toEuclideanLin (EuclideanSpace.single (![j₁, j₂, j₃, j₄] b) 1)
  have hcoord (b : Fin 4) (z : EuclideanSpace ℝ (Fin p)) :
      ⟪v b, z⟫_ℝ = (CFC.sqrt S).toEuclideanLin z (![j₁, j₂, j₃, j₄] b) := by
    dsimp only [v]; rw [← Matrix.conjTranspose_eq_transpose_of_trivial,
      Matrix.toEuclideanLin_conjTranspose_eq_adjoint, LinearMap.adjoint_inner_left]
    simp [EuclideanSpace.inner_single_left, Matrix.toEuclideanLin, Matrix.toLpLin_apply]
  refine (integrable_prod_inner_pow_stdGaussian v ![k₁, k₂, k₃, k₄]).congr
    (Filter.Eventually.of_forall fun z ↦ ?_)
  simp [Fin.prod_univ_four, hcoord, mul_assoc]
private lemma derivative_finset_prod {α : Type*} [DecidableEq α] (s : Finset α) (F : α → ℝ[X]) :
    (∏ c ∈ s, F c).derivative = ∑ c ∈ s, (F c).derivative * ∏ d ∈ s.erase c, F d := by
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a s' ha ih =>
    rw [Finset.prod_insert ha, Polynomial.derivative_mul, ih, Finset.sum_insert ha,
      Finset.erase_insert ha, Finset.mul_sum]
    congr 1; refine Finset.sum_congr rfl fun c hc ↦ ?_
    rw [Finset.erase_insert_of_ne (fun h : a = c ↦ ha (h ▸ hc)),
      Finset.prod_insert (fun h ↦ ha (Finset.mem_of_mem_erase h))]; ring

/-- One-step Gaussian Stein recurrence on `stdGaussian (EuclideanSpace ℝ (Fin p))` for four
vectors `v : Fin 4 → EuclideanSpace ℝ (Fin p)` and exponent `1 ≤ k a`. -/
theorem integral_prod_inner_pow_stdGaussian_eq {p : ℕ}
    (v : Fin 4 → EuclideanSpace ℝ (Fin p)) (k : Fin 4 → ℕ) (a : Fin 4) (hka : 1 ≤ k a) :
    ∫ z : EuclideanSpace ℝ (Fin p), (∏ b : Fin 4, ⟪v b, z⟫_ℝ ^ k b)
        ∂stdGaussian (EuclideanSpace ℝ (Fin p)) =
      ((k a - 1 : ℕ) : ℝ) * ⟪v a, v a⟫_ℝ *
        ∫ z : EuclideanSpace ℝ (Fin p),
          (∏ b : Fin 4, ⟪v b, z⟫_ℝ ^ (if b = a then k a - 2 else k b))
          ∂stdGaussian (EuclideanSpace ℝ (Fin p)) +
      ∑ c ∈ Finset.univ.erase a, (k c : ℝ) * ⟪v a, v c⟫_ℝ *
        ∫ z : EuclideanSpace ℝ (Fin p),
          (∏ b : Fin 4, ⟪v b, z⟫_ℝ ^ (if b = a then k a - 1 else if b = c then k c - 1 else k b))
          ∂stdGaussian (EuclideanSpace ℝ (Fin p)) := by
  by_cases hva : v a = 0
  · have hlhs : (fun z : EuclideanSpace ℝ (Fin p) ↦ ∏ b : Fin 4, ⟪v b, z⟫_ℝ ^ k b) = 0 :=
      funext fun _ ↦ Finset.prod_eq_zero (Finset.mem_univ a)
        (by rw [hva, inner_zero_left, zero_pow (by omega)])
    rw [hlhs]; simp [hva]
  · have hp : 0 < p := Nat.pos_of_ne_zero fun hp0 ↦ by subst hp0; exact hva (Subsingleton.elim _ _)
    obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hp.ne'
    let E := EuclideanSpace ℝ (Fin (m + 1))
    have hnorm_pos : 0 < ‖v a‖ := norm_pos_iff.mpr hva
    let u₀ : E := ‖v a‖⁻¹ • v a
    have hu₀_norm : ‖u₀‖ = 1 := by
      rw [norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hnorm_pos),
        inv_mul_cancel₀ hnorm_pos.ne']
    have hon : Orthonormal ℝ (({0} : Set (Fin (m + 1))).domRestrict fun _ ↦ u₀) := by
      rw [orthonormal_iff_ite]; rintro ⟨i, hi⟩ ⟨j, hj⟩
      have hij : i = j := (Set.mem_singleton_iff.mp hi).trans (Set.mem_singleton_iff.mp hj).symm
      subst hij; simp [hu₀_norm]
    obtain ⟨b, hb0⟩ := hon.exists_orthonormalBasis_extension_of_card_eq
      (ι := Fin (m + 1)) (by simp [E])
    have hb_zero : b 0 = u₀ := hb0 0 (Set.mem_singleton 0)
    have hva_eq : v a = ‖v a‖ • b 0 := by
      rw [hb_zero]; dsimp only [u₀]; rw [smul_smul, mul_inv_cancel₀ hnorm_pos.ne', one_smul]
    let ν_m := Measure.pi (fun _ : Fin m ↦ gaussianReal (0 : ℝ) 1)
    let ψ : ℝ × (Fin m → ℝ) → E := (fun c : Fin (m + 1) → ℝ ↦ ∑ i : Fin (m + 1), c i • b i) ∘
      (MeasurableEquiv.piFinSuccAbove (fun _ : Fin (m + 1) ↦ ℝ) 0).symm
    have hmp_pi : MeasurePreserving
        (MeasurableEquiv.piFinSuccAbove (fun _ : Fin (m + 1) ↦ ℝ) 0).symm
        ((gaussianReal (0 : ℝ) 1).prod ν_m) (Measure.pi fun _ : Fin (m + 1) ↦ gaussianReal 0 1) :=
      (measurePreserving_piFinSuccAbove (fun _ : Fin (m + 1) ↦ gaussianReal (0 : ℝ) 1) 0).symm
    have hmp_b : MeasurePreserving (fun c : Fin (m + 1) → ℝ ↦ ∑ i : Fin (m + 1), c i • b i)
        (Measure.pi fun _ : Fin (m + 1) ↦ gaussianReal 0 1) (stdGaussian E) :=
      ⟨by fun_prop, (stdGaussian_eq_map_pi_orthonormalBasis b).symm⟩
    have hmp : MeasurePreserving ψ ((gaussianReal (0 : ℝ) 1).prod ν_m) (stdGaussian E) :=
      hmp_b.comp hmp_pi
    let k₀ : Fin 4 → ℕ := fun d ↦ if d = a then k a - 2 else k d
    let k₁ : Fin 4 → Fin 4 → ℕ :=
      fun c d ↦ if d = a then k a - 1 else if d = c then k c - 1 else k d
    let s : Finset (Fin 4) := Finset.univ.erase a
    let Φ_L : E → ℝ := fun z ↦ ∏ d : Fin 4, ⟪v d, z⟫_ℝ ^ k d
    let Φ_R : E → ℝ := fun z ↦
      ((k a - 1 : ℕ) : ℝ) * ⟪v a, v a⟫_ℝ * (∏ d : Fin 4, ⟪v d, z⟫_ℝ ^ k₀ d) +
      ∑ c ∈ s, (k c : ℝ) * ⟪v a, v c⟫_ℝ * (∏ d : Fin 4, ⟪v d, z⟫_ℝ ^ k₁ c d)
    have hint_L : Integrable Φ_L (stdGaussian E) := integrable_prod_inner_pow_stdGaussian v k
    have hint_R0 : Integrable (fun z : E ↦ ((k a - 1 : ℕ) : ℝ) * ⟪v a, v a⟫_ℝ *
        (∏ d : Fin 4, ⟪v d, z⟫_ℝ ^ k₀ d)) (stdGaussian E) :=
      (integrable_prod_inner_pow_stdGaussian v k₀).const_mul _
    have hint_Rc : ∀ c ∈ s, Integrable (fun z : E ↦
        (k c : ℝ) * ⟪v a, v c⟫_ℝ * (∏ d : Fin 4, ⟪v d, z⟫_ℝ ^ k₁ c d)) (stdGaussian E) :=
      fun c _ ↦ (integrable_prod_inner_pow_stdGaussian v (k₁ c)).const_mul _
    have hint_R : Integrable Φ_R (stdGaussian E) :=
      hint_R0.add (MeasureTheory.integrable_finsetSum s hint_Rc)
    have hrhs_split : ∫ z : E, Φ_R z ∂stdGaussian E =
        ((k a - 1 : ℕ) : ℝ) * ⟪v a, v a⟫_ℝ *
          ∫ z : E, (∏ d : Fin 4, ⟪v d, z⟫_ℝ ^ k₀ d) ∂stdGaussian E +
        ∑ c ∈ s, (k c : ℝ) * ⟪v a, v c⟫_ℝ *
          ∫ z : E, (∏ d : Fin 4, ⟪v d, z⟫_ℝ ^ k₁ c d) ∂stdGaussian E := by
      dsimp only [Φ_R]
      rw [integral_add hint_R0 (MeasureTheory.integrable_finsetSum s hint_Rc), integral_const_mul,
        MeasureTheory.integral_finsetSum s hint_Rc]
      exact congrArg _ (Finset.sum_congr rfl fun c _ ↦ integral_const_mul _ _)
    have hpull (Φ : E → ℝ) (hΦ : Integrable Φ (stdGaussian E)) : ∫ z : E, Φ z ∂stdGaussian E =
        ∫ w : Fin m → ℝ, (∫ x : ℝ, Φ (ψ (x, w)) ∂gaussianReal 0 1) ∂ν_m := by
      rw [← hmp.map_eq] at hΦ ⊢
      have hcomp : Integrable (fun q : ℝ × (Fin m → ℝ) ↦ Φ (ψ q))
          ((gaussianReal (0 : ℝ) 1).prod ν_m) :=
        (integrable_map_measure hΦ.aestronglyMeasurable hmp.measurable.aemeasurable).mp hΦ
      rw [integral_map hmp.measurable.aemeasurable hΦ.aestronglyMeasurable,
        integral_prod_symm _ hcomp]
    change _ = _ + ∑ c ∈ s, _
    rw [← hrhs_split, hpull Φ_L hint_L, hpull Φ_R hint_R]; congr 1; ext w
    let u_w : E := ∑ j : Fin m, w j • b j.succ
    have hψ_eq (x : ℝ) : ψ (x, w) = x • b 0 + u_w := by
      dsimp only [ψ, u_w, Function.comp_apply]
      rw [MeasurableEquiv.piFinSuccAbove_symm_apply, Fin.insertNthEquiv_apply, Fin.sum_univ_succ,
        Fin.insertNth_apply_same]; rfl
    have hb0_uw : ⟪b 0, u_w⟫_ℝ = 0 := by
      rw [inner_sum]; exact Finset.sum_eq_zero fun j _ ↦ by
        rw [inner_smul_right, b.orthonormal.2 (Fin.succ_ne_zero j).symm, mul_zero]
    let L_poly : Fin 4 → ℝ[X] := fun d ↦
      Polynomial.C ⟪v d, b 0⟫_ℝ * Polynomial.X + Polynomial.C ⟪v d, u_w⟫_ℝ
    have heval_L (d : Fin 4) (x : ℝ) : (L_poly d).eval x = ⟪v d, ψ (x, w)⟫_ℝ := by
      rw [hψ_eq, inner_add_right, inner_smul_right]
      simp only [L_poly, Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_C,
        Polynomial.eval_X]; ring
    have hderiv_L (d : Fin 4) : (L_poly d).derivative = Polynomial.C ⟪v d, b 0⟫_ℝ := by
      simp [L_poly]
    have hva_b0 : ⟪v a, b 0⟫_ℝ = ‖v a‖ := by
      conv_lhs => rw [hva_eq]
      rw [inner_smul_left, RCLike.conj_to_real, real_inner_self_eq_norm_sq,
        b.orthonormal.1 0, one_pow, mul_one]
    have hva_ψ (x : ℝ) : ⟪v a, ψ (x, w)⟫_ℝ = ‖v a‖ * x := by
      rw [← heval_L a x]; dsimp only [L_poly]
      have hva_uw : ⟪v a, u_w⟫_ℝ = 0 := by
        rw [hva_eq, inner_smul_left, RCLike.conj_to_real, hb0_uw, mul_zero]
      simp [hva_b0, hva_uw]
    have hvc_b0 (d : Fin 4) : ‖v a‖ * ⟪v d, b 0⟫_ℝ = ⟪v a, v d⟫_ℝ := by
      rw [hb_zero]; dsimp only [u₀]
      rw [inner_smul_right, real_inner_comm (v d) (v a), ← mul_assoc,
        mul_inv_cancel₀ hnorm_pos.ne', one_mul]
    have heval_prod (t : Finset (Fin 4)) (x : ℝ) :
        (∏ c ∈ t, L_poly c ^ k c).eval x = ∏ c ∈ t, ⟪v c, ψ (x, w)⟫_ℝ ^ k c := by
      rw [Polynomial.eval_prod]
      exact Finset.prod_congr rfl fun c _ ↦ by rw [Polynomial.eval_pow, heval_L]
    let P_w : ℝ[X] := L_poly a ^ (k a - 1) * ∏ c ∈ s, L_poly c ^ k c
    have hpt_L (x : ℝ) : Φ_L (ψ (x, w)) = ‖v a‖ * (x * P_w.eval x) := by
      dsimp only [Φ_L, P_w]
      rw [← Finset.mul_prod_erase Finset.univ (fun d ↦ ⟪v d, ψ (x, w)⟫_ℝ ^ k d)
        (Finset.mem_univ a), Polynomial.eval_mul, Polynomial.eval_pow, heval_L a x, heval_prod s x]
      calc ⟪v a, ψ (x, w)⟫_ℝ ^ k a * ∏ c ∈ s, ⟪v c, ψ (x, w)⟫_ℝ ^ k c
          = (⟪v a, ψ (x, w)⟫_ℝ * ⟪v a, ψ (x, w)⟫_ℝ ^ (k a - 1)) *
              ∏ c ∈ s, ⟪v c, ψ (x, w)⟫_ℝ ^ k c := by rw [← pow_succ', Nat.sub_add_cancel hka]
        _ = ‖v a‖ * (x * (⟪v a, ψ (x, w)⟫_ℝ ^ (k a - 1) *
              ∏ c ∈ s, ⟪v c, ψ (x, w)⟫_ℝ ^ k c)) := by nth_rw 1 [hva_ψ x]; ring
    have hpt_R (x : ℝ) : Φ_R (ψ (x, w)) = ‖v a‖ * P_w.derivative.eval x := by
      dsimp only [Φ_R, P_w]
      rw [Polynomial.derivative_mul, Polynomial.derivative_pow (L_poly a) (k a - 1), hderiv_L a,
        derivative_finset_prod s (fun c ↦ L_poly c ^ k c), Polynomial.eval_add,
        Polynomial.eval_mul, Polynomial.eval_mul, Polynomial.eval_mul, Polynomial.eval_C,
        Polynomial.eval_pow, Polynomial.eval_C, heval_L a x, heval_prod s x,
        Polynomial.eval_mul, Polynomial.eval_pow, heval_L a x, Nat.sub_sub, mul_add]
      have hsum_eval : (∑ c ∈ s, (L_poly c ^ k c).derivative *
          ∏ d ∈ s.erase c, L_poly d ^ k d).eval x =
          ∑ c ∈ s, ((L_poly c ^ k c).derivative * ∏ d ∈ s.erase c, L_poly d ^ k d).eval x := by
        simpa only [Polynomial.coe_evalRingHom] using map_sum (Polynomial.evalRingHom x) _ s
      rw [hsum_eval, Finset.mul_sum, Finset.mul_sum]; congr 1
      · have hprod_k0 : ∏ d : Fin 4, ⟪v d, ψ (x, w)⟫_ℝ ^ k₀ d =
            ⟪v a, ψ (x, w)⟫_ℝ ^ (k a - 2) * ∏ c ∈ s, ⟪v c, ψ (x, w)⟫_ℝ ^ k c := by
          rw [← Finset.mul_prod_erase Finset.univ (fun d ↦ ⟪v d, ψ (x, w)⟫_ℝ ^ k₀ d)
            (Finset.mem_univ a)]
          simp only [k₀, ↓reduceIte]; congr 1
          exact Finset.prod_congr rfl fun c hc ↦ by
            rw [ite_eq_right_iff.mpr fun h ↦ (Finset.ne_of_mem_erase hc h).elim]
        rw [hprod_k0, ← hvc_b0 a]; ring
      · refine Finset.sum_congr rfl fun c hc ↦ ?_
        have hca : c ≠ a := Finset.ne_of_mem_erase hc
        rw [Polynomial.derivative_pow (L_poly c) (k c), hderiv_L c, Polynomial.eval_mul,
          Polynomial.eval_mul, Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_pow,
          Polynomial.eval_C, heval_L c x, heval_prod (s.erase c) x]
        have hprod_k1 : ∏ d : Fin 4, ⟪v d, ψ (x, w)⟫_ℝ ^ k₁ c d =
            ⟪v a, ψ (x, w)⟫_ℝ ^ (k a - 1) *
              (⟪v c, ψ (x, w)⟫_ℝ ^ (k c - 1) * ∏ d ∈ s.erase c, ⟪v d, ψ (x, w)⟫_ℝ ^ k d) := by
          rw [← Finset.mul_prod_erase Finset.univ (fun d ↦ ⟪v d, ψ (x, w)⟫_ℝ ^ k₁ c d)
            (Finset.mem_univ a)]
          simp only [k₁, ↓reduceIte]; congr 1
          rw [← Finset.mul_prod_erase s (fun d ↦ ⟪v d, ψ (x, w)⟫_ℝ ^
            (if d = a then k a - 1 else if d = c then k c - 1 else k d)) hc,
            ite_eq_right_iff.mpr fun h ↦ (hca h).elim]
          simp only [↓reduceIte]; exact congrArg _ (Finset.prod_congr rfl fun d hd ↦ by
            simp [Finset.ne_of_mem_erase (Finset.mem_of_mem_erase hd), Finset.ne_of_mem_erase hd])
        rw [hprod_k1, ← hvc_b0 c]; ring
    simp_rw [hpt_L, hpt_R]
    rw [integral_const_mul, integral_const_mul, integral_mul_eval_gaussianReal]

/-! ### 5. Connecting `gaussCoordSum` to `wickClassCoeffs` -/

private def sixMonomial {p : ℕ} (S : Matrix (Fin p) (Fin p) ℝ) (j : Fin 4 → Fin p)
    (e : Exp6) : ℝ :=
  S (j 0) (j 1) ^ e.e0 * S (j 0) (j 2) ^ e.e1 * S (j 0) (j 3) ^ e.e2 *
    S (j 1) (j 2) ^ e.e3 * S (j 1) (j 3) ^ e.e4 * S (j 2) (j 3) ^ e.e5

private def evalExpList (f : Exp6 → ℝ) : List (Exp6 × ℕ) → ℝ
  | [] => 0
  | (e, c) :: t => (c : ℝ) * f e + evalExpList f t

private lemma evalExpList_merge (f : Exp6 → ℝ) (l₁ l₂ : List (Exp6 × ℕ)) :
    evalExpList f (mergeExpList l₁ l₂) = evalExpList f l₁ + evalExpList f l₂ := by
  induction l₁ generalizing l₂ with
  | nil => dsimp only [mergeExpList]; simp [evalExpList]
  | cons hd₁ tl₁ ih₁ =>
    rcases hd₁ with ⟨e₁, c₁⟩
    rw [show mergeExpList ((e₁, c₁) :: tl₁) l₂ =
      mergeExpAux e₁ c₁ tl₁ (mergeExpList tl₁) l₂ from rfl]
    induction l₂ with
    | nil =>
      rw [show mergeExpAux e₁ c₁ tl₁ (mergeExpList tl₁) [] = (e₁, c₁) :: tl₁ from rfl]
      simp [evalExpList]
    | cons hd₂ tl₂ ih₂ =>
      rcases hd₂ with ⟨e₂, c₂⟩
      rw [show mergeExpAux e₁ c₁ tl₁ (mergeExpList tl₁) ((e₂, c₂) :: tl₂) =
        (match e₁.cmp e₂ with
          | .lt => (e₁, c₁) :: mergeExpList tl₁ ((e₂, c₂) :: tl₂)
          | .gt => (e₂, c₂) :: mergeExpAux e₁ c₁ tl₁ (mergeExpList tl₁) tl₂
          | .eq => (e₁, c₁ + c₂) :: mergeExpList tl₁ tl₂) from rfl]
      rcases hcmp : e₁.cmp e₂ with _ | _ | _
      · simp only [evalExpList, ih₁]; ring
      · rw [Exp6.eq_of_cmp_eq hcmp]; simp only [evalExpList, ih₁, Nat.cast_add]; ring
      · simp only [evalExpList, ih₂]; ring
private lemma evalExpList_scale (f : Exp6 → ℝ) (m : ℕ) (l : List (Exp6 × ℕ)) :
    evalExpList f (scaleExpList m l) = (m : ℝ) * evalExpList f l := by
  by_cases hm : m = 0
  · subst hm; simp [scaleExpList, evalExpList]
  · simp only [scaleExpList, beq_iff_eq, hm, ↓reduceIte]
    induction l with
    | nil => dsimp only [mapScaleExp]; simp [evalExpList]
    | cons hd tl ih =>
      rcases hd with ⟨e, c⟩
      rw [show mapScaleExp m ((e, c) :: tl) = (e, m * c) :: mapScaleExp m tl from rfl]
      simp only [evalExpList, ih, Nat.cast_mul]; ring
private lemma evalExpList_scaleShift {p : ℕ} {S : Matrix (Fin p) (Fin p) ℝ} (hS : S.IsSymm)
    (j : Fin 4 → Fin p) (m : ℕ) {a c : Fin 4} (hca : c ≠ a) (l : List (Exp6 × ℕ)) :
    evalExpList (sixMonomial S j) (scaleShiftExpList m (edgePosNat a.1 c.1) l) =
      (m : ℝ) * S (j a) (j c) * evalExpList (sixMonomial S j) l := by
  have hinc (e : Exp6) :
      sixMonomial S j (e.inc (edgePosNat a.1 c.1)) = S (j a) (j c) * sixMonomial S j e := by
    fin_cases a <;> fin_cases c <;> simp at hca <;>
      simp only [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk, Fin.isValue, edgePosNat, Exp6.inc,
        sixMonomial, pow_succ, hS.apply (j 0) (j 1), hS.apply (j 0) (j 2), hS.apply (j 0) (j 3),
        hS.apply (j 1) (j 2), hS.apply (j 1) (j 3), hS.apply (j 2) (j 3)] <;> ring
  by_cases hm : m = 0
  · subst hm; simp [scaleShiftExpList, evalExpList]
  · simp only [scaleShiftExpList, beq_iff_eq, hm, ↓reduceIte]
    induction l with
    | nil => dsimp only [mapScaleShiftExp]; simp [evalExpList]
    | cons hd tl ih =>
      rcases hd with ⟨e, d⟩
      rw [show mapScaleShiftExp m (edgePosNat a.1 c.1) ((e, d) :: tl) =
        (e.inc (edgePosNat a.1 c.1), m * d) :: mapScaleShiftExp m (edgePosNat a.1 c.1) tl from rfl]
      simp only [evalExpList, ih, hinc, Nat.cast_mul]; ring
private lemma integral_coord_prod_eq_wickRawAux {p : ℕ} {S : Matrix (Fin p) (Fin p) ℝ}
    (hS : S.PosSemidef) (hdiag : ∀ j, S j j = 1) (j : Fin 4 → Fin p) :
    ∀ (s : ℕ) (k : Exp4), k.k0 + k.k1 + k.k2 + k.k3 = 2 * s →
      ∫ z : EuclideanSpace ℝ (Fin p),
        (∏ b : Fin 4, ((CFC.sqrt S).toEuclideanLin z (j b)) ^ k.get b.1)
        ∂stdGaussian (EuclideanSpace ℝ (Fin p)) =
        evalExpList (sixMonomial S j) (wickRawAux s k) := by
  have hsqrt_symm : (CFC.sqrt S).IsSymm :=
    (Matrix.LE.le.posSemidef (CFC.sqrt_nonneg S)).isHermitian.isSymm
  have hS_symm : S.IsSymm := hS.isHermitian.isSymm
  let v : Fin 4 → EuclideanSpace ℝ (Fin p) :=
    fun b ↦ (CFC.sqrt S).toEuclideanLin (EuclideanSpace.single (j b) 1)
  have hvz (b : Fin 4) (z : EuclideanSpace ℝ (Fin p)) :
      ⟪v b, z⟫_ℝ = (CFC.sqrt S).toEuclideanLin z (j b) := by
    dsimp only [v]
    have htr : CFC.sqrt S = (CFC.sqrt S)ᴴ := by
      rw [Matrix.conjTranspose_eq_transpose_of_trivial, hsqrt_symm.eq]
    conv_lhs =>
      rw [htr, Matrix.toEuclideanLin_conjTranspose_eq_adjoint, LinearMap.adjoint_inner_left]
    simp [EuclideanSpace.inner_single_left, Matrix.toEuclideanLin, Matrix.toLpLin_apply]
  have hvv (b c : Fin 4) : ⟪v b, v c⟫_ℝ = S (j b) (j c) := by
    rw [hvz b (v c)]; dsimp only [v]
    simp only [Matrix.toEuclideanLin, Matrix.toLpLin_apply, WithLp.ofLp_toLp,
      Matrix.mulVec_mulVec, CFC.sqrt_mul_sqrt_self S hS.nonneg]
    simp [EuclideanSpace.single]
  intro s; induction s with
  | zero =>
    rintro ⟨k0, k1, k2, k3⟩ hk; dsimp at hk
    obtain ⟨rfl, rfl, rfl, rfl⟩ : k0 = 0 ∧ k1 = 0 ∧ k2 = 0 ∧ k3 = 0 := by omega
    have h1 (z : EuclideanSpace ℝ (Fin p)) :
        (∏ b : Fin 4, ((CFC.sqrt S).toEuclideanLin z (j b)) ^ (Exp4.mk 0 0 0 0).get b.1) = 1 :=
      Finset.prod_eq_one fun b _ ↦ by fin_cases b <;> rfl
    simp_rw [h1]; simp [wickRawAux, evalExpList, sixMonomial]
  | succ s ih =>
    rintro (k : Exp4) hk; simp_rw [← hvz]
    have hfp : ∃ a : Fin 4, firstPosNat k = some a.1 ∧ 1 ≤ k.get a.1 := by
      rcases k with ⟨k0, k1, k2, k3⟩; dsimp at hk
      by_cases h0 : 1 ≤ k0
      · exact ⟨0, by simp [firstPosNat, h0], h0⟩
      · by_cases h1 : 1 ≤ k1
        · exact ⟨1, by simp [firstPosNat, h0, h1], h1⟩
        · by_cases h2 : 1 ≤ k2
          · exact ⟨2, by simp [firstPosNat, h0, h1, h2], h2⟩
          · have h3 : 1 ≤ k3 := by omega
            exact ⟨3, by simp [firstPosNat, h0, h1, h2, h3], h3⟩
    obtain ⟨a, hfa, hka⟩ := hfp
    rw [integral_prod_inner_pow_stdGaussian_eq v (fun b ↦ k.get b.1) a hka,
      show wickRawAux (s + 1) k = wickStep (wickRawAux s) k from rfl, wickStep, hfa,
      evalExpList_merge]
    congr 1
    · rw [evalExpList_scale, hvv a a, hdiag (j a), mul_one]
      by_cases h2 : 2 ≤ k.get a.1
      · have hdec_eq (b : Fin 4) : (k.dec a.1 2).get b.1 =
            if b = a then k.get a.1 - 2 else k.get b.1 := by
          rcases k with ⟨_, _, _, _⟩; fin_cases a <;> fin_cases b <;> rfl
        have hsum : (k.dec a.1 2).k0 + (k.dec a.1 2).k1 + (k.dec a.1 2).k2 +
            (k.dec a.1 2).k3 = 2 * s := by
          rcases k with ⟨_, _, _, _⟩; fin_cases a <;> simp [Exp4.get, Exp4.dec] at hk h2 ⊢ <;> omega
        simp_rw [← hdec_eq, hvz]; rw [ih (k.dec a.1 2) hsum]
      · rw [show k.get a.1 - 1 = 0 by omega]; simp
    · have hoff (c : Fin 4) (hca : c ≠ a) :
          (k.get c.1 : ℝ) * ⟪v a, v c⟫_ℝ *
            (∫ z : EuclideanSpace ℝ (Fin p),
              (∏ b : Fin 4, ⟪v b, z⟫_ℝ ^ (if b = a then k.get a.1 - 1
                else if b = c then k.get c.1 - 1 else k.get b.1))
              ∂stdGaussian (EuclideanSpace ℝ (Fin p))) =
          evalExpList (sixMonomial S j) (scaleShiftExpList (k.get c.1) (edgePosNat a.1 c.1)
            (wickRawAux s ((k.dec a.1 1).dec c.1 1))) := by
        rw [evalExpList_scaleShift hS_symm j (k.get c.1) hca, hvv a c]
        by_cases hkc : 1 ≤ k.get c.1
        · have hdec2 (b : Fin 4) : ((k.dec a.1 1).dec c.1 1).get b.1 =
              if b = a then k.get a.1 - 1 else if b = c then k.get c.1 - 1 else k.get b.1 := by
            rcases k with ⟨_, _, _, _⟩; fin_cases a <;> fin_cases c <;> fin_cases b <;>
              simp at hca ⊢ <;> rfl
          have hsum : ((k.dec a.1 1).dec c.1 1).k0 + ((k.dec a.1 1).dec c.1 1).k1 +
              ((k.dec a.1 1).dec c.1 1).k2 + ((k.dec a.1 1).dec c.1 1).k3 = 2 * s := by
            rcases k with ⟨_, _, _, _⟩
            fin_cases a <;> fin_cases c <;> simp [Exp4.get, Exp4.dec] at hk hca hka hkc ⊢ <;> omega
          simp_rw [← hdec2, hvz]; rw [ih _ hsum]
        · rw [show k.get c.1 = 0 by omega]; simp
      have hsum3 (x y z : Fin 4) (hxy : x ∉ ({y, z} : Finset (Fin 4))) (hyz : y ≠ z)
          (hs : Finset.univ.erase a = {x, y, z}) (ho : other3Nat a.1 = [x.1, y.1, z.1])
          (hx : x ≠ a) (hy : y ≠ a) (hz : z ≠ a) :
          (∑ c ∈ Finset.univ.erase a, (k.get c.1 : ℝ) * ⟪v a, v c⟫_ℝ *
            ∫ w, (∏ b : Fin 4, ⟪v b, w⟫_ℝ ^ (if b = a then k.get a.1 - 1
              else if b = c then k.get c.1 - 1 else k.get b.1))
              ∂stdGaussian (EuclideanSpace ℝ (Fin p))) =
          evalExpList (sixMonomial S j) (wickOffDiag (wickRawAux s) k a.1 (other3Nat a.1)) := by
        rw [hs, ho, Finset.sum_insert hxy, Finset.sum_insert (Finset.notMem_singleton.mpr hyz),
          Finset.sum_singleton, hoff x hx, hoff y hy, hoff z hz]
        dsimp only [wickOffDiag]; simp only [evalExpList_merge, evalExpList, add_zero]
      fin_cases a <;> simp only [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk, Fin.isValue] at hsum3 ⊢
      · exact hsum3 1 2 3 (by decide) (by decide) (by decide) (by decide)
          (by decide) (by decide) (by decide)
      · exact hsum3 0 2 3 (by decide) (by decide) (by decide) (by decide)
          (by decide) (by decide) (by decide)
      · exact hsum3 0 1 3 (by decide) (by decide) (by decide) (by decide)
          (by decide) (by decide) (by decide)
      · exact hsum3 0 1 2 (by decide) (by decide) (by decide) (by decide)
          (by decide) (by decide) (by decide)
private lemma sum4_evalExpList_sixMonomial {p : ℕ} (S : Matrix (Fin p) (Fin p) ℝ)
    (l : List (Exp6 × ℕ)) :
    (∑ j₁ : Fin p, ∑ j₂ : Fin p, ∑ j₃ : Fin p, ∑ j₄ : Fin p,
        evalExpList (sixMonomial S ![j₁, j₂, j₃, j₄]) l) =
      evalExpList (fun e ↦ corrSixProd S e.toFin6) l := by
  induction l with
  | nil => simp [evalExpList]
  | cons hd tl ih =>
    rcases hd with ⟨e, c⟩; simp only [evalExpList, Finset.sum_add_distrib, ih, corrSixProd_def]
    dsimp only [Exp6.toFin6, sixMonomial]; simp only [Matrix.cons_val_zero, Matrix.cons_val_one]
    simp_rw [← Finset.mul_sum]; rfl
private lemma corrSixProd_canonExp6 {p : ℕ} {R : Matrix (Fin p) (Fin p) ℝ} (hR : R.IsSymm)
    (e : Exp6) : corrSixProd R (canonExp6 e).toFin6 = corrSixProd R e.toFin6 := by
  have hto (x : Exp6) : corrSixProd R x.toFin6 = ∑ j₁ : Fin p, ∑ j₂ : Fin p, ∑ j₃ : Fin p,
      ∑ j₄ : Fin p, R j₁ j₂ ^ x.e0 * R j₁ j₃ ^ x.e1 * R j₁ j₄ ^ x.e2 *
        R j₂ j₃ ^ x.e3 * R j₂ j₄ ^ x.e4 * R j₃ j₄ ^ x.e5 := rfl
  have hswap (s : ℕ) (x : Exp6) :
      corrSixProd R (swapExp6Nat s x).toFin6 = corrSixProd R x.toFin6 := by
    cases s with
    | zero =>
      rw [hto, hto, Finset.sum_comm]
      exact Finset.sum_congr rfl fun j₁ _ ↦ Finset.sum_congr rfl fun j₂ _ ↦
        Finset.sum_congr rfl fun j₃ _ ↦ Finset.sum_congr rfl fun j₄ _ ↦ by
          dsimp only [swapExp6Nat]; rw [hR.apply j₂ j₁]; ring
    | succ s => cases s with
      | zero =>
        rw [hto, hto]; refine Finset.sum_congr rfl fun j₁ _ ↦ ?_; rw [Finset.sum_comm]
        exact Finset.sum_congr rfl fun j₂ _ ↦ Finset.sum_congr rfl fun j₃ _ ↦
          Finset.sum_congr rfl fun j₄ _ ↦ by dsimp only [swapExp6Nat]; rw [hR.apply j₃ j₂]; ring
      | succ s' =>
        rw [hto, hto]; refine Finset.sum_congr rfl fun j₁ _ ↦ Finset.sum_congr rfl fun j₂ _ ↦ ?_
        rw [Finset.sum_comm]; exact Finset.sum_congr rfl fun j₃ _ ↦ Finset.sum_congr rfl fun j₄ _ ↦
          by rw [show swapExp6Nat (s' + 2) x = ⟨x.e0, x.e2, x.e1, x.e4, x.e3, x.e5⟩ from rfl,
            hR.apply j₄ j₃]; ring
  have happly (w : List ℕ) (x : Exp6) :
      corrSixProd R (applySwaps w x).toFin6 = corrSixProd R x.toFin6 := by
    induction w generalizing x with
    | nil => rfl
    | cons s ws ih =>
      rw [show applySwaps (s :: ws) x = applySwaps ws (swapExp6Nat s x) from rfl, ih, hswap]
  suffices ∀ (ws : List (List ℕ)) (best : Exp6),
      corrSixProd R best.toFin6 = corrSixProd R e.toFin6 →
      corrSixProd R (canonExp6Aux e best ws).toFin6 = corrSixProd R e.toFin6 from
    this s4Words e rfl
  intro ws; induction ws with
  | nil => intro _ hbest; exact hbest
  | cons w ws ih =>
    intro best hbest; dsimp only [canonExp6Aux]
    rcases (applySwaps w e).cmp best <;>
      [exact ih best hbest; exact ih _ (happly w e); exact ih _ (happly w e)]
private lemma eq_rep_of_findRepNatAux {e : Exp6} {is : List ℕ} {i : ℕ}
    (h : findRepNatAux e is = some i) : e = repExp6Nat i := by
  induction is with
  | nil => dsimp only [findRepNatAux] at h; cases h
  | cons a tl ih =>
    dsimp only [findRepNatAux] at h; split_ifs at h with heq
    · cases h; exact beq_iff_eq.mp heq
    · exact ih h
private lemma getD_addAt (i j c : ℕ) (xs : List ℕ) (hi : i < xs.length) :
    (addAt i c xs).getD j 0 = xs.getD j 0 + if j = i then c else 0 := by
  induction i generalizing j xs with
  | zero => rcases xs with _ | ⟨x, xs⟩ <;> [simp at hi; (dsimp only [addAt]; cases j <;> simp)]
  | succ n ih =>
    rcases xs with _ | ⟨x, xs⟩ <;> [simp at hi; (dsimp only [addAt]; cases j with
      | zero => simp
      | succ m =>
        simp only [List.getD_cons_succ, Nat.succ_inj]
        exact ih m xs (Nat.lt_of_succ_lt_succ hi))]
private lemma length_addAt (i c : ℕ) (xs : List ℕ) : (addAt i c xs).length = xs.length := by
  induction i generalizing xs with
  | zero => rcases xs with _ | ⟨_, _⟩ <;> rfl
  | succ n ih => rcases xs with _ | ⟨_, xs⟩ <;> [rfl; exact congrArg Nat.succ (ih xs)]
private lemma foldBucket_sum_eq {p : ℕ} {R : Matrix (Fin p) (Fin p) ℝ} (hR : R.IsSymm)
    (l : List (Exp6 × ℕ)) (hl : allCanonInTableOne l = true)
    (acc : List ℕ) (hacc : acc.length = 20) :
    (∑ idx : Fin 20, ((foldBucket l acc).getD idx.1 0 : ℝ) * corrSumS R idx) =
      (∑ idx : Fin 20, (acc.getD idx.1 0 : ℝ) * corrSumS R idx) +
        evalExpList (fun e ↦ corrSixProd R e.toFin6) l := by
  induction l generalizing acc with
  | nil => dsimp only [foldBucket]; simp [evalExpList]
  | cons hd tl ih =>
    rcases hd with ⟨e, c⟩
    rw [show allCanonInTableOne ((e, c) :: tl) =
      ((match findRepNat (canonExp6 e) with | some i => decide (i < 20) | none => false) &&
        allCanonInTableOne tl) from rfl, Bool.and_eq_true] at hl
    rcases hfind : findRepNat (canonExp6 e) with _ | i₀
    · simp [hfind] at hl
    · have hi₀ : i₀ < 20 := of_decide_eq_true (by simpa [hfind] using hl.1)
      let idx₀ : Fin 20 := ⟨i₀, hi₀⟩
      have hstep : foldBucket ((e, c) :: tl) acc = foldBucket tl (addAt i₀ c acc) := by
        change foldBucket tl (foldBucketStep acc (e, c)) = _
        dsimp only [foldBucketStep]; rw [hfind]
      rw [hstep, ih hl.2 _ ((length_addAt _ _ _).trans hacc)]
      have hterm (idx : Fin 20) : ((addAt i₀ c acc).getD idx.1 0 : ℝ) * corrSumS R idx =
          (acc.getD idx.1 0 : ℝ) * corrSumS R idx +
            (if idx = idx₀ then (c : ℝ) * corrSumS R idx₀ else 0) := by
        rw [getD_addAt i₀ idx.1 c acc (hacc ▸ hi₀), Nat.cast_add, add_mul]; congr 1
        by_cases h : idx = idx₀
        · subst h; simp [idx₀]
        · have hv : idx.1 ≠ i₀ := fun hv ↦ h (Fin.ext hv)
          simp [h, hv]
      have hsum_add : (∑ idx : Fin 20, ((addAt i₀ c acc).getD idx.1 0 : ℝ) * corrSumS R idx) =
          (∑ idx : Fin 20, (acc.getD idx.1 0 : ℝ) * corrSumS R idx) +
            (c : ℝ) * corrSumS R idx₀ := by
        simp_rw [hterm, Finset.sum_add_distrib, Finset.sum_ite_eq']
        simp only [Finset.mem_univ, ↓reduceIte]
      have hcanon : corrSixProd R e.toFin6 = corrSumS R idx₀ := by
        rw [← corrSixProd_canonExp6 hR e, eq_rep_of_findRepNatAux hfind, corrSumS_def,
          tableOneRep_eq_toFin6]
      rw [hsum_add, evalExpList, hcanon, add_assoc]

/-- For unit-diagonal matrices, `corrMatrix S = S`. -/
theorem corrMatrix_eq_self_of_diag_eq_one {p : ℕ} {S : Matrix (Fin p) (Fin p) ℝ}
    (hdiag : ∀ j, S j j = 1) : corrMatrix S = S := by
  ext j k; simp [corrMatrix_apply, hdiag]

private lemma gaussCoordSum_eq_wickClassCoeffs {p : ℕ} {S : Matrix (Fin p) (Fin p) ℝ}
    (hS : S.PosSemidef) (hdiag : ∀ j, S j j = 1) {k₁ k₂ k₃ k₄ s : ℕ}
    (hs2 : k₁ + k₂ + k₃ + k₄ = 2 * s)
    (hall : allCanonInTableOne (wickRaw k₁ k₂ k₃ k₄) = true) :
    gaussCoordSum S k₁ k₂ k₃ k₄ =
      ∑ idx : Fin 20, (wickClassCoeffs k₁ k₂ k₃ k₄ idx : ℝ) * corrSumS (corrMatrix S) idx := by
  have hraw : wickRaw k₁ k₂ k₃ k₄ = wickRawAux s ⟨k₁, k₂, k₃, k₄⟩ := by
    rw [wickRaw, hs2, Nat.mul_div_right s (by omega)]
  rw [gaussCoordSum_def]
  have hpt : (∑ j₁ : Fin p, ∑ j₂ : Fin p, ∑ j₃ : Fin p, ∑ j₄ : Fin p,
      ∫ z : EuclideanSpace ℝ (Fin p),
        ((CFC.sqrt S).toEuclideanLin z j₁) ^ k₁ * ((CFC.sqrt S).toEuclideanLin z j₂) ^ k₂ *
          ((CFC.sqrt S).toEuclideanLin z j₃) ^ k₃ * ((CFC.sqrt S).toEuclideanLin z j₄) ^ k₄
        ∂stdGaussian (EuclideanSpace ℝ (Fin p))) =
      ∑ j₁ : Fin p, ∑ j₂ : Fin p, ∑ j₃ : Fin p, ∑ j₄ : Fin p,
        evalExpList (sixMonomial S ![j₁, j₂, j₃, j₄]) (wickRaw k₁ k₂ k₃ k₄) :=
    Finset.sum_congr rfl fun j₁ _ ↦ Finset.sum_congr rfl fun j₂ _ ↦
      Finset.sum_congr rfl fun j₃ _ ↦ Finset.sum_congr rfl fun j₄ _ ↦ by
        rw [hraw, ← integral_coord_prod_eq_wickRawAux hS hdiag ![j₁, j₂, j₃, j₄] s
          ⟨k₁, k₂, k₃, k₄⟩ hs2]
        refine integral_congr_ae (Filter.Eventually.of_forall fun z ↦ ?_)
        simp only [Fin.prod_univ_four]; dsimp [Exp4.get]; ring
  rw [hpt, sum4_evalExpList_sixMonomial, corrMatrix_eq_self_of_diag_eq_one hdiag]
  have hfold := foldBucket_sum_eq hS.isHermitian.isSymm (wickRaw k₁ k₂ k₃ k₄) hall zeros20 rfl
  have hzero : (∑ idx : Fin 20, (zeros20.getD idx.1 0 : ℝ) * corrSumS S idx) = 0 :=
    Finset.sum_eq_zero fun idx _ ↦ by
      rw [show zeros20.getD idx.1 0 = 0 by fin_cases idx <;> rfl]; simp
  rw [hzero, zero_add] at hfold; exact hfold.symm

/-- Exact 20-class expansion of `gaussCoordSum S 4 4 4 4`. -/
theorem gaussCoordSum_4444 {p : ℕ} {S : Matrix (Fin p) (Fin p) ℝ} (hS : S.PosSemidef)
    (hdiag : ∀ j, S j j = 1) : gaussCoordSum S 4 4 4 4 =
      ∑ idx : Fin 20, (wickClassCoeffs 4 4 4 4 idx : ℝ) * corrSumS (corrMatrix S) idx :=
  gaussCoordSum_eq_wickClassCoeffs hS hdiag (s := 8) rfl (by rfl)
/-- Exact 20-class expansion of `gaussCoordSum S 4 4 4 2`. -/
theorem gaussCoordSum_4442 {p : ℕ} {S : Matrix (Fin p) (Fin p) ℝ} (hS : S.PosSemidef)
    (hdiag : ∀ j, S j j = 1) : gaussCoordSum S 4 4 4 2 =
      ∑ idx : Fin 20, (wickClassCoeffs 4 4 4 2 idx : ℝ) * corrSumS (corrMatrix S) idx :=
  gaussCoordSum_eq_wickClassCoeffs hS hdiag (s := 7) rfl (by rfl)
/-- Exact 20-class expansion of `gaussCoordSum S 4 4 2 2`. -/
theorem gaussCoordSum_4422 {p : ℕ} {S : Matrix (Fin p) (Fin p) ℝ} (hS : S.PosSemidef)
    (hdiag : ∀ j, S j j = 1) : gaussCoordSum S 4 4 2 2 =
      ∑ idx : Fin 20, (wickClassCoeffs 4 4 2 2 idx : ℝ) * corrSumS (corrMatrix S) idx :=
  gaussCoordSum_eq_wickClassCoeffs hS hdiag (s := 6) rfl (by rfl)
/-- Exact 20-class expansion of `gaussCoordSum S 4 2 2 2`. -/
theorem gaussCoordSum_4222 {p : ℕ} {S : Matrix (Fin p) (Fin p) ℝ} (hS : S.PosSemidef)
    (hdiag : ∀ j, S j j = 1) : gaussCoordSum S 4 2 2 2 =
      ∑ idx : Fin 20, (wickClassCoeffs 4 2 2 2 idx : ℝ) * corrSumS (corrMatrix S) idx :=
  gaussCoordSum_eq_wickClassCoeffs hS hdiag (s := 5) rfl (by rfl)
/-- Exact 20-class expansion of `gaussCoordSum S 2 2 2 2`. -/
theorem gaussCoordSum_2222 {p : ℕ} {S : Matrix (Fin p) (Fin p) ℝ} (hS : S.PosSemidef)
    (hdiag : ∀ j, S j j = 1) : gaussCoordSum S 2 2 2 2 =
      ∑ idx : Fin 20, (wickClassCoeffs 2 2 2 2 idx : ℝ) * corrSumS (corrMatrix S) idx :=
  gaussCoordSum_eq_wickClassCoeffs hS hdiag (s := 4) rfl (by rfl)
/-- Exact 20-class expansion of `gaussCoordSum S 4 4 4 0`. -/
theorem gaussCoordSum_4440 {p : ℕ} {S : Matrix (Fin p) (Fin p) ℝ} (hS : S.PosSemidef)
    (hdiag : ∀ j, S j j = 1) : gaussCoordSum S 4 4 4 0 =
      ∑ idx : Fin 20, (wickClassCoeffs 4 4 4 0 idx : ℝ) * corrSumS (corrMatrix S) idx :=
  gaussCoordSum_eq_wickClassCoeffs hS hdiag (s := 6) rfl (by rfl)
/-- Exact 20-class expansion of `gaussCoordSum S 4 4 2 0`. -/
theorem gaussCoordSum_4420 {p : ℕ} {S : Matrix (Fin p) (Fin p) ℝ} (hS : S.PosSemidef)
    (hdiag : ∀ j, S j j = 1) : gaussCoordSum S 4 4 2 0 =
      ∑ idx : Fin 20, (wickClassCoeffs 4 4 2 0 idx : ℝ) * corrSumS (corrMatrix S) idx :=
  gaussCoordSum_eq_wickClassCoeffs hS hdiag (s := 5) rfl (by rfl)
/-- Exact 20-class expansion of `gaussCoordSum S 4 2 2 0`. -/
theorem gaussCoordSum_4220 {p : ℕ} {S : Matrix (Fin p) (Fin p) ℝ} (hS : S.PosSemidef)
    (hdiag : ∀ j, S j j = 1) : gaussCoordSum S 4 2 2 0 =
      ∑ idx : Fin 20, (wickClassCoeffs 4 2 2 0 idx : ℝ) * corrSumS (corrMatrix S) idx :=
  gaussCoordSum_eq_wickClassCoeffs hS hdiag (s := 4) rfl (by rfl)
/-- Exact 20-class expansion of `gaussCoordSum S 2 2 2 0`. -/
theorem gaussCoordSum_2220 {p : ℕ} {S : Matrix (Fin p) (Fin p) ℝ} (hS : S.PosSemidef)
    (hdiag : ∀ j, S j j = 1) : gaussCoordSum S 2 2 2 0 =
      ∑ idx : Fin 20, (wickClassCoeffs 2 2 2 0 idx : ℝ) * corrSumS (corrMatrix S) idx :=
  gaussCoordSum_eq_wickClassCoeffs hS hdiag (s := 3) rfl (by rfl)

end

end Papers.arxiv_2408_05514
