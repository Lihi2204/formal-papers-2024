module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jean-Marc Sac-Épée, "Small degree Salem
   numbers with trace -3", arXiv:2404.03288, https://arxiv.org/abs/2404.03288. Original paper
   copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.NumberTheory.AlgebraicIntegers.TotallyPositive

import Mathlib.Analysis.Calculus.Deriv.Polynomial
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.SpecialFunctions.Log.Deriv

/-!
# Certified Flammang Auxiliary Functions for Table 1

Mechanical interval-certificate verification for Smyth–Flammang auxiliary functions
$f(x) = x - \sum_{j < k} c_j \log |P_j(x)|$, yielding unconditional witnesses of
`Polynomial.FlammangAuxFunctionHypothesis` for the Table 1 parameters
`(d, T, B) ∈ {(17, 31, 6.69), (18, 33, 7.11), (19, 35, 7.50), (20, 37, 7.86)}`
under standard Lean axioms.
-/

public section

namespace Papers.arxiv_2404_03288

open Polynomial

/-- Helper for Taylor-shifting a rational polynomial list by `x₀`:
represents `prev + (X + x₀) * p`. -/
@[expose] def addLinearShiftAux (prev x0 : ℚ) : List ℚ → List ℚ
  | [] => [prev]
  | a :: as => (x0 * a + prev) :: addLinearShiftAux a x0 as

/-- Helper for one Horner step `c + (X + x₀) * p` of rational Taylor shifting. -/
@[expose] def polyShiftCons (c x0 : ℚ) : List ℚ → List ℚ
  | [] => [c]
  | a :: as => (c + x0 * a) :: addLinearShiftAux a x0 as

/-- Lowest-to-highest rational coefficients of `(intListToPoly q).comp (C x₀ + X)`. -/
@[expose] def shiftPolyQ : List ℤ → ℚ → List ℚ
  | [], _ => []
  | c :: cs, x0 => polyShiftCons (c : ℚ) x0 (shiftPolyQ cs x0)

/-- Local first-derivative bound $\sum_{i \ge 1} |b_i| h^{i-1}$ on `[-h, h]` for shifted
coefficients `b`. -/
@[expose] def taylorL1Q (b : List ℚ) (hw : ℚ) : ℚ :=
  (b.drop 1).zipIdx 1 |>.foldl (fun acc p ↦ acc + |p.1| * hw ^ (p.2 - 1)) 0

/-- Local second-derivative bound $\sum_{i \ge 2} i (i - 1) |b_i| h^{i-2}$ on `[-h, h]` for
shifted coefficients `b`. -/
@[expose] def taylorL2Q (b : List ℚ) (hw : ℚ) : ℚ :=
  (b.drop 2).zipIdx 2 |>.foldl
    (fun acc p ↦ acc + (p.2 : ℚ) * ((p.2 : ℚ) - 1) * |p.1| * hw ^ (p.2 - 2)) 0

/-- Degree-9 Taylor polynomial for $\exp(z)$ around `0`. -/
@[expose] def taylorExp10 (z : ℚ) : ℚ :=
  1 + z + z ^ 2 / 2 + z ^ 3 / 6 + z ^ 4 / 24 + z ^ 5 / 120 +
    z ^ 6 / 720 + z ^ 7 / 5040 + z ^ 8 / 40320 + z ^ 9 / 362880

/-- Verified rational lower bound on $\exp(z)$ for `|z| ≤ 1`. -/
@[expose] def expLo10 (z : ℚ) : ℚ :=
  taylorExp10 z - |z| ^ 10 * (11 / (3628800 * 10 : ℚ))

/-- Computable check that `(n, z, lo)` certifies `Real.log (u : ℝ) ≤ (n : ℝ) * (z : ℝ)`. -/
@[expose] def logUpperOk (u : ℚ) (nzl : ℕ × ℚ × ℚ) : Bool :=
  let n := nzl.1
  let z := nzl.2.1
  let lo := nzl.2.2
  decide (0 < n) && decide (0 < u) && decide (|z| ≤ 1) && decide (0 < lo) &&
    decide (lo ≤ expLo10 z) && decide (u ≤ lo ^ n)

/-- Interval certificate on `[u, v]` for `auxLogFun`, storing endpoints, expansion point `x0`, and
rational log upper-bound triples `(n, z, lo)` for each polynomial. -/
structure AuxIntervalCert where
  /-- Left endpoint of the interval. -/
  u : ℚ
  /-- Right endpoint of the interval. -/
  v : ℚ
  /-- Taylor expansion point inside `[u, v]`. -/
  x0 : ℚ
  /-- Rational log upper-bound triples `(n, z, lo)` for each polynomial. -/
  logs : List (ℕ × ℚ × ℚ)

/-- Check that a list of intervals partitions `[0, B]` seamlessly. -/
@[expose] def partitionCovers (certs : List AuxIntervalCert) (B : ℚ) : Bool :=
  match certs with
  | [] => false
  | c0 :: _ =>
    decide (c0.u == 0) &&
    (certs.zip certs.tail).all (fun p ↦ decide (p.1.v == p.2.u)) &&
    (certs.getLast?.map AuxIntervalCert.v == some B)

/-- Computable check that `s` bounds `P'(B + t) / P(B + t)` uniformly on `[0, ∞)` via positive
shifted Taylor coefficients `b` of `P(B + t)`. -/
@[expose] def tailSlopeOk (b : List ℚ) (s : ℚ) : Bool :=
  (b.length > 0) &&
  b.all (fun bi ↦ decide (0 < bi)) &&
  ((b.zipIdx 0).all fun p ↦
    let i := p.2
    let bi := p.1
    let bi1 := b.getD (i + 1) 0
    decide (0 ≤ s * bi - ((i : ℚ) + 1) * bi1))

/-- Aggregate `(logSum, slope, errSum)` over all polynomials on an interval `[u, v]` centered at
`x0` with half-width `hw`, together with a `Bool` checking all `logUpperOk` bounds. -/
@[expose] def intervalAggregate (polys : List (List ℤ)) (weights : List ℚ)
    (logs : List (ℕ × ℚ × ℚ)) (x0 hw : ℚ) : Bool × ℚ × ℚ × ℚ :=
  ((polys.zip weights).zip logs).foldl (fun acc item ↦
    let q := item.1.1
    let w := item.1.2
    let nzl := item.2
    let sh := shiftPolyQ q x0
    let ev0 := sh.getD 0 0
    let dev0 := sh.getD 1 0
    let l1 := taylorL1Q sh hw
    let pMin := |ev0| - hw * l1
    if 0 < pMin then
      let l2 := taylorL2Q sh hw
      let ok := logUpperOk |ev0| nzl
      (acc.1 && ok,
       acc.2.1 + w * ((nzl.1 : ℚ) * nzl.2.1),
       acc.2.2.1 + w * (dev0 / ev0),
       acc.2.2.2 + w * (l2 / (2 * pMin)) * hw ^ 2)
    else
      let ok := logUpperOk (|ev0| + hw * l1) nzl
      (acc.1 && ok,
       acc.2.1 + w * ((nzl.1 : ℚ) * nzl.2.1),
       acc.2.2.1,
       acc.2.2.2)) (true, 0, 0, 0)

/-- Master computable verifier for an `auxLogFun` lower bound `m` on `(0, ∞)` and strict bound
`T < (d - 1) * m + auxLogFun P c x` for `x ≥ B`. -/
@[expose] def auxCertOk (d : ℕ) (m T B : ℚ) (polys : List (List ℤ))
    (weights : List ℚ) (tailLogs : List (ℕ × ℚ × ℚ)) (tailSlopes : List ℚ)
    (certs : List AuxIntervalCert) : Bool :=
  let k := polys.length
  decide (0 < k) &&
  (weights.length == k) &&
  (tailLogs.length == k) &&
  (tailSlopes.length == k) &&
  weights.all (fun w ↦ decide (0 ≤ w)) &&
  polys.all (fun q ↦ decide (0 < q.length) && decide (q.getLastD 0 ≠ 0) &&
    decide (q.length - 1 < d)) &&
  (((polys.zip tailLogs).zip tailSlopes).all fun item ↦
    let sh := shiftPolyQ item.1.1 B
    let evB := sh.getD 0 0
    tailSlopeOk sh item.2 && logUpperOk |evB| item.1.2) &&
  (let slopeB := (weights.zip tailSlopes).foldl (fun acc ws ↦ acc + ws.1 * ws.2) (0 : ℚ)
   let logSumB := (weights.zip tailLogs).foldl
     (fun acc wnzl ↦ acc + wnzl.1 * ((wnzl.2.1 : ℚ) * wnzl.2.2.1)) (0 : ℚ)
   decide (slopeB ≤ 1) &&
   decide (m ≤ B - logSumB) &&
   decide (T < ((d : ℚ) - 1) * m + (B - logSumB))) &&
  partitionCovers certs B &&
  certs.all fun ic ↦
    decide (0 ≤ ic.u) && decide (ic.u < ic.v) &&
    decide (ic.u ≤ ic.x0) && decide (ic.x0 ≤ ic.v) &&
    (ic.logs.length == k) &&
    let hw := max (ic.v - ic.x0) (ic.x0 - ic.u)
    let agg := intervalAggregate polys weights ic.logs ic.x0 hw
    agg.1 &&
    decide (m ≤ ic.u - agg.2.1 - agg.2.2.1 * (ic.u - ic.x0) - agg.2.2.2) &&
    decide (m ≤ ic.v - agg.2.1 - agg.2.2.1 * (ic.v - ic.x0) - agg.2.2.2)

/-- Definitional equation for `addLinearShiftAux` on the empty list. -/
theorem addLinearShiftAux_nil (prev x0 : ℚ) : addLinearShiftAux prev x0 [] = [prev] := by rfl

/-- Definitional equation for `addLinearShiftAux` on a nonempty list. -/
theorem addLinearShiftAux_cons (prev x0 a : ℚ) (as : List ℚ) :
    addLinearShiftAux prev x0 (a :: as) = (x0 * a + prev) :: addLinearShiftAux a x0 as := by rfl

/-- Definitional equation for `polyShiftCons` on the empty list. -/
theorem polyShiftCons_nil (c x0 : ℚ) : polyShiftCons c x0 [] = [c] := by rfl

/-- Definitional equation for `polyShiftCons` on a nonempty list. -/
theorem polyShiftCons_cons (c x0 a : ℚ) (as : List ℚ) :
    polyShiftCons c x0 (a :: as) = (c + x0 * a) :: addLinearShiftAux a x0 as := by rfl

/-- Definitional equation for `shiftPolyQ` on the empty list. -/
theorem shiftPolyQ_nil (x0 : ℚ) : shiftPolyQ [] x0 = [] := by rfl

/-- Definitional equation for `shiftPolyQ` on a nonempty list. -/
theorem shiftPolyQ_cons (c : ℤ) (cs : List ℤ) (x0 : ℚ) :
    shiftPolyQ (c :: cs) x0 = polyShiftCons (c : ℚ) x0 (shiftPolyQ cs x0) := by rfl

/-- Definitional expansion of `taylorL1Q`. -/
theorem taylorL1Q_def (b : List ℚ) (hw : ℚ) :
    taylorL1Q b hw =
      ((b.drop 1).zipIdx 1).foldl (fun acc p ↦ acc + |p.1| * hw ^ (p.2 - 1)) 0 := by rfl

/-- Definitional expansion of `taylorL2Q`. -/
theorem taylorL2Q_def (b : List ℚ) (hw : ℚ) :
    taylorL2Q b hw =
      ((b.drop 2).zipIdx 2).foldl
        (fun acc p ↦ acc + (p.2 : ℚ) * ((p.2 : ℚ) - 1) * |p.1| * hw ^ (p.2 - 2)) 0 := by rfl

/-- Definitional expansion of `taylorExp10`. -/
theorem taylorExp10_def (z : ℚ) :
    taylorExp10 z =
      1 + z + z ^ 2 / 2 + z ^ 3 / 6 + z ^ 4 / 24 + z ^ 5 / 120 +
        z ^ 6 / 720 + z ^ 7 / 5040 + z ^ 8 / 40320 + z ^ 9 / 362880 := by rfl

/-- Definitional expansion of `expLo10`. -/
theorem expLo10_def (z : ℚ) :
    expLo10 z = taylorExp10 z - |z| ^ 10 * (11 / (3628800 * 10 : ℚ)) := by rfl

/-- Definitional expansion of `logUpperOk`. -/
theorem logUpperOk_def (u : ℚ) (nzl : ℕ × ℚ × ℚ) :
    logUpperOk u nzl =
      let n := nzl.1
      let z := nzl.2.1
      let lo := nzl.2.2
      decide (0 < n) && decide (0 < u) && decide (|z| ≤ 1) && decide (0 < lo) &&
        decide (lo ≤ expLo10 z) && decide (u ≤ lo ^ n) := by rfl

/-- Definitional equation for `partitionCovers` on the empty list. -/
theorem partitionCovers_nil (B : ℚ) : partitionCovers [] B = false := by rfl

/-- Definitional equation for `partitionCovers` on a nonempty list. -/
theorem partitionCovers_cons (c0 : AuxIntervalCert) (cs : List AuxIntervalCert) (B : ℚ) :
    partitionCovers (c0 :: cs) B =
      (decide (c0.u == 0) &&
       ((c0 :: cs).zip cs).all (fun p ↦ decide (p.1.v == p.2.u)) &&
       ((c0 :: cs).getLast?.map AuxIntervalCert.v == some B)) := by rfl

/-- Definitional expansion of `tailSlopeOk`. -/
theorem tailSlopeOk_def (b : List ℚ) (s : ℚ) :
    tailSlopeOk b s =
      ((b.length > 0) &&
       b.all (fun bi ↦ decide (0 < bi)) &&
       ((b.zipIdx 0).all fun p ↦
         let i := p.2
         let bi := p.1
         let bi1 := b.getD (i + 1) 0
         decide (0 ≤ s * bi - ((i : ℚ) + 1) * bi1))) := by rfl

/-- Definitional expansion of `auxCertOk`. -/
theorem auxCertOk_def (d : ℕ) (m T B : ℚ) (polys : List (List ℤ))
    (weights : List ℚ) (tailLogs : List (ℕ × ℚ × ℚ)) (tailSlopes : List ℚ)
    (certs : List AuxIntervalCert) :
    auxCertOk d m T B polys weights tailLogs tailSlopes certs =
      let k := polys.length
      decide (0 < k) &&
      (weights.length == k) &&
      (tailLogs.length == k) &&
      (tailSlopes.length == k) &&
      weights.all (fun w ↦ decide (0 ≤ w)) &&
      polys.all (fun q ↦ decide (0 < q.length) && decide (q.getLastD 0 ≠ 0) &&
        decide (q.length - 1 < d)) &&
      (((polys.zip tailLogs).zip tailSlopes).all fun item ↦
        let sh := shiftPolyQ item.1.1 B
        let evB := sh.getD 0 0
        tailSlopeOk sh item.2 && logUpperOk |evB| item.1.2) &&
      (let slopeB := (weights.zip tailSlopes).foldl (fun acc ws ↦ acc + ws.1 * ws.2) (0 : ℚ)
       let logSumB := (weights.zip tailLogs).foldl
         (fun acc wnzl ↦ acc + wnzl.1 * ((wnzl.2.1 : ℚ) * wnzl.2.2.1)) (0 : ℚ)
       decide (slopeB ≤ 1) &&
       decide (m ≤ B - logSumB) &&
       decide (T < ((d : ℚ) - 1) * m + (B - logSumB))) &&
      partitionCovers certs B &&
      certs.all fun ic ↦
        decide (0 ≤ ic.u) && decide (ic.u < ic.v) &&
        decide (ic.u ≤ ic.x0) && decide (ic.x0 ≤ ic.v) &&
        (ic.logs.length == k) &&
        let hw := max (ic.v - ic.x0) (ic.x0 - ic.u)
        let agg := intervalAggregate polys weights ic.logs ic.x0 hw
        agg.1 &&
        decide (m ≤ ic.u - agg.2.1 - agg.2.2.1 * (ic.u - ic.x0) - agg.2.2.2) &&
        decide (m ≤ ic.v - agg.2.1 - agg.2.2.1 * (ic.v - ic.x0) - agg.2.2.2) := by rfl

end Papers.arxiv_2404_03288

end

public section

namespace Papers.arxiv_2404_03288

open Polynomial Real

section SoundnessLemmas

private noncomputable def listQToRealPoly : List ℚ → ℝ[X]
  | [] => 0
  | a :: as => C (a : ℝ) + X * listQToRealPoly as

private lemma intListToPoly_top_ne_zero {q : List ℤ}
    (hq_last : q.getLastD 0 ≠ 0) (hq_pos : 0 < q.length) :
    intListToPoly q ≠ 0 ∧ (intListToPoly q).natDegree = q.length - 1 := by
  have hne : q ≠ [] := List.ne_nil_of_length_pos hq_pos
  have hlast_eq : q[q.length - 1] = q.getLastD 0 := by
    cases q using List.reverseRecOn with
    | nil => contradiction
    | append_singleton l a => simp
  have hcoeff_top : (intListToPoly q).coeff (q.length - 1) = q.getLastD 0 := by
    rw [coeff_intListToPoly, List.getElem?_eq_getElem (by omega), hlast_eq]; rfl
  have hP0 : intListToPoly q ≠ 0 := fun h0 ↦ by
    rw [h0, coeff_zero] at hcoeff_top; exact hq_last hcoeff_top.symm
  have hdeg_le : (intListToPoly q).natDegree ≤ q.length - 1 :=
    natDegree_le_iff_coeff_eq_zero.mpr fun k hk ↦ by
      rw [coeff_intListToPoly, List.getElem?_eq_none (by omega)]; rfl
  have hdeg_ge : q.length - 1 ≤ (intListToPoly q).natDegree :=
    le_natDegree_of_ne_zero (by rw [hcoeff_top]; exact hq_last)
  exact ⟨hP0, le_antisymm hdeg_le hdeg_ge⟩

private lemma listQToRealPoly_coeff (l : List ℚ) (i : ℕ) :
    (listQToRealPoly l).coeff i = (l.getD i 0 : ℝ) := by
  induction l generalizing i with
  | nil => simp [listQToRealPoly]
  | cons a as ih =>
    cases i with
    | zero => simp [listQToRealPoly]
    | succ k =>
      simp only [listQToRealPoly, coeff_add, coeff_C_succ, zero_add, coeff_X_mul, ih]
      rfl

private lemma listQToRealPoly_natDegree_lt {l : List ℚ} (hl : 0 < l.length) :
    (listQToRealPoly l).natDegree < l.length := by
  have hle : (listQToRealPoly l).natDegree ≤ l.length - 1 :=
    natDegree_le_iff_coeff_eq_zero.mpr fun k hk ↦ by
      rw [listQToRealPoly_coeff, List.getD_eq_getElem?_getD, List.getElem?_eq_none (by omega)]
      simp
  omega

private lemma listQToRealPoly_addLinearShiftAux (prev x0 : ℚ) (l : List ℚ) :
    listQToRealPoly (addLinearShiftAux prev x0 l) =
      C (prev : ℝ) + (C (x0 : ℝ) + X) * listQToRealPoly l := by
  induction l generalizing prev with
  | nil =>
    simp only [addLinearShiftAux, listQToRealPoly, mul_zero, add_zero]
  | cons a as ih =>
    simp only [addLinearShiftAux, listQToRealPoly, ih a]
    push_cast
    simp only [map_add, map_mul]
    ring

private lemma listQToRealPoly_polyShiftCons (c x0 : ℚ) (l : List ℚ) :
    listQToRealPoly (polyShiftCons c x0 l) =
      C (c : ℝ) + (C (x0 : ℝ) + X) * listQToRealPoly l := by
  cases l with
  | nil =>
    simp only [polyShiftCons, listQToRealPoly, mul_zero, add_zero]
  | cons a as =>
    simp only [polyShiftCons, listQToRealPoly, listQToRealPoly_addLinearShiftAux]
    push_cast
    simp only [map_add, map_mul]
    ring

private lemma listQToRealPoly_shiftPolyQ (q : List ℤ) (x0 : ℚ) :
    listQToRealPoly (shiftPolyQ q x0) =
      ((intListToPoly q).map (algebraMap ℤ ℝ)).comp (C (x0 : ℝ) + X) := by
  induction q with
  | nil => simp [shiftPolyQ, listQToRealPoly, intListToPoly]
  | cons c cs ih =>
    change listQToRealPoly (polyShiftCons (c : ℚ) x0 (shiftPolyQ cs x0)) =
      ((C c + X * intListToPoly cs).map (algebraMap ℤ ℝ)).comp (C (x0 : ℝ) + X)
    rw [listQToRealPoly_polyShiftCons, ih]
    simp only [Polynomial.map_add, Polynomial.map_C, Polynomial.map_mul, Polynomial.map_X,
      add_comp, C_comp, mul_comp, X_comp]
    simp

private lemma shiftPolyQ_length (q : List ℤ) (x0 : ℚ) : (shiftPolyQ q x0).length = q.length := by
  have h1 : ∀ (p x : ℚ) (l : List ℚ), (addLinearShiftAux p x l).length = l.length + 1 := by
    intro p x l
    induction l generalizing p with
    | nil => simp [addLinearShiftAux]
    | cons a as ih => simp [addLinearShiftAux, ih a]
  have h2 : ∀ (c x : ℚ) (l : List ℚ), (polyShiftCons c x l).length = l.length + 1 := by
    intro c x l
    cases l with
    | nil => simp [polyShiftCons]
    | cons a as => simp [polyShiftCons, h1 a x as]
  induction q with
  | nil => simp [shiftPolyQ]
  | cons c cs ih => simp [shiftPolyQ, h2, ih]

private lemma shiftPolyQ_eval (q : List ℤ) (x0 : ℚ) (x : ℝ) :
    ((intListToPoly q).map (algebraMap ℤ ℝ)).eval x =
      (listQToRealPoly (shiftPolyQ q x0)).eval (x - (x0 : ℝ)) := by
  rw [listQToRealPoly_shiftPolyQ, eval_comp]
  simp only [eval_add, eval_C, eval_X]
  congr 1; ring

private lemma shiftPolyQ_deriv_eval (q : List ℤ) (x0 : ℚ) (x : ℝ) :
    ((intListToPoly q).map (algebraMap ℤ ℝ)).derivative.eval x =
      (listQToRealPoly (shiftPolyQ q x0)).derivative.eval (x - (x0 : ℝ)) := by
  have hcomp : ((listQToRealPoly (shiftPolyQ q x0)).comp (X - C (x0 : ℝ))) =
      (intListToPoly q).map (algebraMap ℤ ℝ) := by
    rw [listQToRealPoly_shiftPolyQ, comp_assoc]
    have hlin : (C (x0 : ℝ) + X).comp (X - C (x0 : ℝ)) = X := by
      simp only [add_comp, C_comp, X_comp]; ring
    rw [hlin, comp_X]
  have hder : ((intListToPoly q).map (algebraMap ℤ ℝ)).derivative =
      (X - C (x0 : ℝ)).derivative *
        ((listQToRealPoly (shiftPolyQ q x0)).derivative.comp (X - C (x0 : ℝ))) := by
    conv_lhs => rw [← hcomp, derivative_comp]
  rw [hder, derivative_sub, derivative_X, derivative_C, sub_zero, one_mul, eval_comp]
  simp only [eval_sub, eval_X, eval_C]

private lemma shiftPolyQ_deriv2_eval (q : List ℤ) (x0 : ℚ) (x : ℝ) :
    ((intListToPoly q).map (algebraMap ℤ ℝ)).derivative.derivative.eval x =
      (listQToRealPoly (shiftPolyQ q x0)).derivative.derivative.eval (x - (x0 : ℝ)) := by
  have hcomp : ((listQToRealPoly (shiftPolyQ q x0)).comp (X - C (x0 : ℝ))) =
      (intListToPoly q).map (algebraMap ℤ ℝ) := by
    rw [listQToRealPoly_shiftPolyQ, comp_assoc]
    have hlin : (C (x0 : ℝ) + X).comp (X - C (x0 : ℝ)) = X := by
      simp only [add_comp, C_comp, X_comp]; ring
    rw [hlin, comp_X]
  have hder1 : ((intListToPoly q).map (algebraMap ℤ ℝ)).derivative =
      (listQToRealPoly (shiftPolyQ q x0)).derivative.comp (X - C (x0 : ℝ)) := by
    conv_lhs => rw [← hcomp, derivative_comp]
    simp
  have hder2 : ((intListToPoly q).map (algebraMap ℤ ℝ)).derivative.derivative =
      (X - C (x0 : ℝ)).derivative *
        ((listQToRealPoly (shiftPolyQ q x0)).derivative.derivative.comp (X - C (x0 : ℝ))) := by
    rw [hder1, derivative_comp]
  rw [hder2, derivative_sub, derivative_X, derivative_C, sub_zero, one_mul, eval_comp]
  simp only [eval_sub, eval_X, eval_C]

private lemma listQToRealPoly_eval_zero (b : List ℚ) :
    (listQToRealPoly b).eval 0 = (b.getD 0 0 : ℝ) := by
  cases b with
  | nil => simp [listQToRealPoly]
  | cons a as => simp [listQToRealPoly]

private lemma listQToRealPoly_deriv_eval_zero (b : List ℚ) :
    (listQToRealPoly b).derivative.eval 0 = (b.getD 1 0 : ℝ) := by
  cases b with
  | nil => simp [listQToRealPoly]
  | cons a as =>
    cases as with
    | nil => simp [listQToRealPoly]
    | cons a1 as1 =>
      simp only [listQToRealPoly, derivative_add, derivative_C, derivative_mul, derivative_X,
        zero_add, one_mul, eval_add, eval_mul, eval_X, zero_mul, add_zero, eval_C]
      rfl

private lemma taylorL1Q_foldl_eq (l : List ℚ) (k : ℕ) (hw acc : ℚ) :
    (((l.zipIdx k).foldl (fun a p ↦ a + |p.1| * hw ^ (p.2 - 1)) acc : ℚ) : ℝ) =
      (acc : ℝ) + ∑ i ∈ Finset.range l.length,
        |(l.getD i 0 : ℝ)| * (hw : ℝ) ^ (k + i - 1) := by
  induction l generalizing k acc with
  | nil => simp
  | cons c cs ih =>
    simp only [List.zipIdx_cons, List.foldl_cons, List.length_cons, Finset.sum_range_succ']
    rw [ih (k + 1) (acc + |c| * hw ^ (k - 1))]
    push_cast
    have hsum : ∑ i ∈ Finset.range cs.length, |(cs.getD i 0 : ℝ)| * (hw : ℝ) ^ (k + 1 + i - 1) =
        ∑ i ∈ Finset.range cs.length,
          |((c :: cs).getD (i + 1) 0 : ℝ)| * (hw : ℝ) ^ (k + (i + 1) - 1) := by
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      have hk : k + 1 + i = k + (i + 1) := by omega
      rw [hk]; rfl
    rw [hsum]
    have hc : ((c :: cs).getD 0 0 : ℝ) = (c : ℝ) := rfl
    rw [hc]
    simp only [add_zero]
    ring

private lemma taylorL2Q_foldl_eq (l : List ℚ) (k : ℕ) (hw acc : ℚ) :
    (((l.zipIdx k).foldl
      (fun a p ↦ a + (p.2 : ℚ) * ((p.2 : ℚ) - 1) * |p.1| * hw ^ (p.2 - 2)) acc : ℚ) : ℝ) =
      (acc : ℝ) + ∑ i ∈ Finset.range l.length,
        ((k + i : ℕ) : ℝ) * (((k + i : ℕ) : ℝ) - 1) * |(l.getD i 0 : ℝ)| *
          (hw : ℝ) ^ (k + i - 2) := by
  induction l generalizing k acc with
  | nil => simp
  | cons c cs ih =>
    simp only [List.zipIdx_cons, List.foldl_cons, List.length_cons, Finset.sum_range_succ']
    rw [ih (k + 1) (acc + (k : ℚ) * ((k : ℚ) - 1) * |c| * hw ^ (k - 2))]
    push_cast
    have hsum : ∑ i ∈ Finset.range cs.length,
        ((k + 1 + i : ℕ) : ℝ) * (((k + 1 + i : ℕ) : ℝ) - 1) *
          |(cs.getD i 0 : ℝ)| * (hw : ℝ) ^ (k + 1 + i - 2) =
        ∑ i ∈ Finset.range cs.length,
          ((k + (i + 1) : ℕ) : ℝ) * (((k + (i + 1) : ℕ) : ℝ) - 1) *
            |((c :: cs).getD (i + 1) 0 : ℝ)| * (hw : ℝ) ^ (k + (i + 1) - 2) := by
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      have hk : k + 1 + i = k + (i + 1) := by omega
      rw [hk]; rfl
    push_cast at hsum
    rw [hsum]
    have hc : ((c :: cs).getD 0 0 : ℝ) = (c : ℝ) := rfl
    rw [hc]
    simp only [add_zero]
    change (acc : ℝ) + (k : ℝ) * ((k : ℝ) - 1) * |(c : ℝ)| * (hw : ℝ) ^ (k - 2) +
        ∑ i ∈ Finset.range cs.length,
          ((k : ℝ) + ((i : ℝ) + 1)) * ((k : ℝ) + ((i : ℝ) + 1) - 1) *
            |((c :: cs).getD (i + 1) 0 : ℝ)| * (hw : ℝ) ^ (k + (i + 1) - 2) =
      (acc : ℝ) + (∑ i ∈ Finset.range cs.length,
          ((k : ℝ) + ((i : ℝ) + 1)) * ((k : ℝ) + ((i : ℝ) + 1) - 1) *
            |((c :: cs).getD (i + 1) 0 : ℝ)| * (hw : ℝ) ^ (k + (i + 1) - 2) +
        (k : ℝ) * ((k : ℝ) - 1) * |(c : ℝ)| * (hw : ℝ) ^ (k - 2))
    ring

private lemma abs_listQToRealPoly_eval_sub_zero_le (b : List ℚ) {hwQ : ℚ} {t : ℝ}
    (ht : |t| ≤ (hwQ : ℝ)) :
    |(listQToRealPoly b).eval t - (listQToRealPoly b).eval 0| ≤
      (hwQ : ℝ) * (taylorL1Q b hwQ : ℝ) := by
  have hsub : (listQToRealPoly b).eval t - (listQToRealPoly b).eval 0 =
      ∑ i ∈ Finset.range (b.drop 1).length, ((b.drop 1).getD i 0 : ℝ) * t ^ (i + 1) := by
    cases b with
    | nil => simp [listQToRealPoly]
    | cons a as =>
      rw [listQToRealPoly_eval_zero]
      change (C (a : ℝ) + X * listQToRealPoly as).eval t - ((a :: as).getD 0 0 : ℝ) = _
      simp only [eval_add, eval_C, eval_mul, eval_X, List.drop_succ_cons, List.drop_zero]
      have ha_eq : ((a :: as).getD 0 0 : ℝ) = (a : ℝ) := rfl
      rw [ha_eq, add_sub_cancel_left]
      have hev : (listQToRealPoly as).eval t =
          ∑ i ∈ Finset.range as.length, (as.getD i 0 : ℝ) * t ^ i := by
        cases as with
        | nil => simp [listQToRealPoly]
        | cons a1 as1 =>
          rw [eval_eq_sum_range]
          have hlt : (listQToRealPoly (a1 :: as1)).natDegree < (a1 :: as1).length :=
            listQToRealPoly_natDegree_lt (by simp)
          calc ∑ i ∈ Finset.range ((listQToRealPoly (a1 :: as1)).natDegree + 1),
                (listQToRealPoly (a1 :: as1)).coeff i * t ^ i
              = ∑ i ∈ Finset.range (a1 :: as1).length,
                  (listQToRealPoly (a1 :: as1)).coeff i * t ^ i := by
                refine Finset.sum_subset (Finset.range_mono (by omega)) fun i _ hi ↦ ?_
                have hgt : (listQToRealPoly (a1 :: as1)).natDegree < i := by
                  simp only [Finset.mem_range, not_lt] at hi; omega
                rw [coeff_eq_zero_of_natDegree_lt hgt, zero_mul]
            _ = ∑ i ∈ Finset.range (a1 :: as1).length,
                  ((a1 :: as1).getD i 0 : ℝ) * t ^ i := by
                refine Finset.sum_congr rfl fun i _ ↦ ?_
                rw [listQToRealPoly_coeff]
      rw [hev, Finset.mul_sum]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [pow_succ']; ring
  rw [hsub]
  unfold taylorL1Q
  rw [taylorL1Q_foldl_eq (b.drop 1) 1 hwQ 0, Rat.cast_zero, zero_add]
  calc |∑ i ∈ Finset.range (b.drop 1).length, ((b.drop 1).getD i 0 : ℝ) * t ^ (i + 1)|
      ≤ ∑ i ∈ Finset.range (b.drop 1).length, |((b.drop 1).getD i 0 : ℝ) * t ^ (i + 1)| :=
        Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ i ∈ Finset.range (b.drop 1).length,
          (hwQ : ℝ) * (|((b.drop 1).getD i 0 : ℝ)| * (hwQ : ℝ) ^ (1 + i - 1)) := by
        refine Finset.sum_le_sum fun i _ ↦ ?_
        rw [abs_mul, abs_pow]
        have hpow : |t| ^ (i + 1) ≤ (hwQ : ℝ) * (hwQ : ℝ) ^ (1 + i - 1) := by
          have hk : 1 + i - 1 = i := by omega
          rw [hk, ← pow_succ']
          exact pow_le_pow_left₀ (abs_nonneg t) ht (i + 1)
        calc |((b.drop 1).getD i 0 : ℝ)| * |t| ^ (i + 1)
            ≤ |((b.drop 1).getD i 0 : ℝ)| * ((hwQ : ℝ) * (hwQ : ℝ) ^ (1 + i - 1)) := by gcongr
          _ = (hwQ : ℝ) * (|((b.drop 1).getD i 0 : ℝ)| * (hwQ : ℝ) ^ (1 + i - 1)) := by ring
    _ = (hwQ : ℝ) * ∑ i ∈ Finset.range (b.drop 1).length,
          |((b.drop 1).getD i 0 : ℝ)| * (hwQ : ℝ) ^ (1 + i - 1) := by
        rw [← Finset.mul_sum]

private lemma abs_listQToRealPoly_deriv2_eval_le (b : List ℚ) {hwQ : ℚ} {t : ℝ}
    (ht : |t| ≤ (hwQ : ℝ)) :
    |(listQToRealPoly b).derivative.derivative.eval t| ≤ (taylorL2Q b hwQ : ℝ) := by
  have hev : (listQToRealPoly b).derivative.derivative.eval t =
      ∑ i ∈ Finset.range (b.drop 2).length,
        ((2 + i : ℕ) : ℝ) * (((2 + i : ℕ) : ℝ) - 1) * ((b.drop 2).getD i 0 : ℝ) * t ^ i := by
    have hcoeff_der2 : ∀ (P : ℝ[X]), P.derivative.derivative =
        ∑ j ∈ Finset.range (P.natDegree + 1),
          C (P.coeff j * (j : ℝ) * ((j : ℝ) - 1)) * X ^ (j - 2) := by
      intro P
      have hsum : P = ∑ j ∈ Finset.range (P.natDegree + 1), C (P.coeff j) * X ^ j :=
        P.as_sum_range_C_mul_X_pow
      conv_lhs => rw [hsum]
      simp only [derivative_sum, derivative_C_mul_X_pow]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      rcases j with _ | _ | k
      · simp
      · simp
      · simp only [Nat.add_sub_cancel]
        congr 2
        push_cast
        ring
    rw [hcoeff_der2, ← coe_evalRingHom, map_sum]
    simp only [coe_evalRingHom, eval_mul, eval_C, eval_pow, eval_X]
    cases b with
    | nil => simp [listQToRealPoly]
    | cons a0 tl =>
      cases tl with
      | nil => simp [listQToRealPoly]
      | cons a1 as =>
        have hlt : (listQToRealPoly (a0 :: a1 :: as)).natDegree < (a0 :: a1 :: as).length :=
          listQToRealPoly_natDegree_lt (by simp)
        have hext : ∑ j ∈ Finset.range ((listQToRealPoly (a0 :: a1 :: as)).natDegree + 1),
            (listQToRealPoly (a0 :: a1 :: as)).coeff j * (j : ℝ) * ((j : ℝ) - 1) *
              t ^ (j - 2) =
            ∑ j ∈ Finset.range (a0 :: a1 :: as).length,
              (listQToRealPoly (a0 :: a1 :: as)).coeff j * (j : ℝ) * ((j : ℝ) - 1) *
                t ^ (j - 2) := by
          refine Finset.sum_subset (Finset.range_mono (by omega)) fun j _ hj ↦ ?_
          have hgt : (listQToRealPoly (a0 :: a1 :: as)).natDegree < j := by
            simp only [Finset.mem_range, not_lt] at hj; omega
          rw [coeff_eq_zero_of_natDegree_lt hgt, zero_mul, zero_mul, zero_mul]
        rw [hext]
        simp only [List.length_cons, Finset.sum_range_succ', Nat.cast_succ, Nat.cast_zero,
          zero_add, sub_self, zero_mul, mul_zero, add_zero]
        simp only [List.drop_succ_cons, List.drop_zero]
        refine Finset.sum_congr rfl fun i _ ↦ ?_
        rw [listQToRealPoly_coeff]
        have hget : ((a0 :: a1 :: as).getD (i + 1 + 1) 0 : ℝ) = (as.getD i 0 : ℝ) := rfl
        have hsub2 : i + 1 + 1 - 2 = i := by omega
        have hk : ((2 + i : ℕ) : ℝ) = ((i + 1 + 1 : ℕ) : ℝ) := by push_cast; ring
        rw [hget, hsub2, hk]
        push_cast
        ring
  rw [hev]
  unfold taylorL2Q
  rw [taylorL2Q_foldl_eq (b.drop 2) 2 hwQ 0, Rat.cast_zero, zero_add]
  calc |∑ i ∈ Finset.range (b.drop 2).length,
        ((2 + i : ℕ) : ℝ) * (((2 + i : ℕ) : ℝ) - 1) * ((b.drop 2).getD i 0 : ℝ) * t ^ i|
      ≤ ∑ i ∈ Finset.range (b.drop 2).length,
          |((2 + i : ℕ) : ℝ) * (((2 + i : ℕ) : ℝ) - 1) * ((b.drop 2).getD i 0 : ℝ) * t ^ i| :=
        Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ i ∈ Finset.range (b.drop 2).length,
          ((2 + i : ℕ) : ℝ) * (((2 + i : ℕ) : ℝ) - 1) *
            |((b.drop 2).getD i 0 : ℝ)| * (hwQ : ℝ) ^ (2 + i - 2) := by
        refine Finset.sum_le_sum fun i _ ↦ ?_
        have hk : 2 + i - 2 = i := by omega
        have h2i_nn : (0 : ℝ) ≤ ((2 + i : ℕ) : ℝ) * (((2 + i : ℕ) : ℝ) - 1) := by
          have h1 : (1 : ℝ) ≤ ((2 + i : ℕ) : ℝ) := by exact_mod_cast (by omega : 1 ≤ 2 + i)
          have h2 : (0 : ℝ) ≤ ((2 + i : ℕ) : ℝ) - 1 := by linarith
          positivity
        rw [hk, abs_mul, abs_mul, abs_pow, abs_of_nonneg h2i_nn]
        have hpow : |t| ^ i ≤ (hwQ : ℝ) ^ i := pow_le_pow_left₀ (abs_nonneg t) ht i
        calc ((2 + i : ℕ) : ℝ) * (((2 + i : ℕ) : ℝ) - 1) *
              |((b.drop 2).getD i 0 : ℝ)| * |t| ^ i
            ≤ ((2 + i : ℕ) : ℝ) * (((2 + i : ℕ) : ℝ) - 1) *
                |((b.drop 2).getD i 0 : ℝ)| * (hwQ : ℝ) ^ i := by
              exact mul_le_mul_of_nonneg_left hpow (by positivity)
          _ = ((2 + i : ℕ) : ℝ) * (((2 + i : ℕ) : ℝ) - 1) *
                |((b.drop 2).getD i 0 : ℝ)| * (hwQ : ℝ) ^ i := rfl

private lemma expLo10_le_exp {z : ℚ} (hz : |z| ≤ 1) : (expLo10 z : ℝ) ≤ Real.exp z := by
  have hzR : |(z : ℝ)| ≤ 1 := by exact_mod_cast hz
  have hb := Real.exp_bound hzR (by omega : 0 < 10)
  have hsum : (∑ m ∈ Finset.range 10, (z : ℝ) ^ m / ↑m.factorial) = (taylorExp10 z : ℝ) := by
    simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, zero_add, taylorExp10]
    push_cast; norm_num [Nat.factorial]
  rw [hsum, abs_sub_le_iff] at hb
  have herr : (|z| ^ 10 * (11 / (3628800 * 10 : ℚ)) : ℝ) =
      |(z : ℝ)| ^ 10 * ((10 : ℕ).succ / (↑(10 : ℕ).factorial * ↑(10 : ℕ))) := by
    push_cast; norm_num [Nat.factorial]
  unfold expLo10
  push_cast
  linarith [hb.2]

private lemma logUpperOk_sound {u : ℚ} {nzl : ℕ × ℚ × ℚ} (hok : logUpperOk u nzl = true) :
    Real.log (u : ℝ) ≤ (nzl.1 : ℝ) * (nzl.2.1 : ℝ) := by
  unfold logUpperOk at hok
  simp only [Bool.and_eq_true, decide_eq_true_eq] at hok
  rcases hok with ⟨⟨⟨⟨⟨_hn, hu⟩, hz⟩, hlo⟩, h1⟩, h2⟩
  have huR : (0 : ℝ) < u := by exact_mod_cast hu
  have hloR : (0 : ℝ) < nzl.2.2 := by exact_mod_cast hlo
  have hle1 : (nzl.2.2 : ℝ) ≤ Real.exp nzl.2.1 :=
    le_trans (by exact_mod_cast h1) (expLo10_le_exp hz)
  have hleN : (u : ℝ) ≤ Real.exp ((nzl.1 : ℝ) * (nzl.2.1 : ℝ)) := by
    calc (u : ℝ) ≤ (nzl.2.2 : ℝ) ^ nzl.1 := by exact_mod_cast h2
      _ ≤ (Real.exp (nzl.2.1 : ℝ)) ^ nzl.1 := by gcongr
      _ = Real.exp ((nzl.1 : ℝ) * (nzl.2.1 : ℝ)) := (Real.exp_nat_mul (nzl.2.1 : ℝ) nzl.1).symm
  exact (Real.log_le_iff_le_exp huR).mpr hleN

private lemma log_abs_eval_taylor2 {P : ℝ[X]} {u v x₀ x pMin L2 hw : ℝ}
    (_huv : u < v) (hx₀ : x₀ ∈ Set.Icc u v) (hx : x ∈ Set.Icc u v)
    (hpMin : 0 < pMin) (hP_min : ∀ y ∈ Set.Icc u v, pMin ≤ |P.eval y|)
    (hL2 : 0 ≤ L2) (hP_d2 : ∀ y ∈ Set.Icc u v, |P.derivative.derivative.eval y| ≤ L2)
    (hhw : |x - x₀| ≤ hw) :
    Real.log |P.eval x| ≤ Real.log |P.eval x₀| +
      (P.derivative.eval x₀ / P.eval x₀) * (x - x₀) + (L2 / (2 * pMin)) * hw ^ 2 := by
  let M : ℝ := L2 / pMin
  have hM : 0 ≤ M := div_nonneg hL2 hpMin.le
  let φ : ℝ → ℝ := fun y ↦ P.derivative.eval y / P.eval y - M * y
  have hPy_ne : ∀ y ∈ Set.Icc u v, P.eval y ≠ 0 := fun y hy h0 ↦ by
    have h := hP_min y hy
    rw [h0, abs_zero] at h
    linarith
  have hφ_deriv_at : ∀ y ∈ Set.Icc u v,
      HasDerivAt φ ((P.derivative.derivative.eval y * P.eval y - (P.derivative.eval y) ^ 2) /
        (P.eval y) ^ 2 - M) y := fun y hy ↦ by
    have hq := (Polynomial.hasDerivAt P.derivative y).div (Polynomial.hasDerivAt P y)
      (hPy_ne y hy)
    have hm : HasDerivAt (fun z ↦ M * z) M y := by simpa using (hasDerivAt_id y).const_mul M
    convert hq.sub hm using 1
    ring
  have hφ_cont : ContinuousOn φ (Set.Icc u v) := fun y hy ↦
    (hφ_deriv_at y hy).continuousAt.continuousWithinAt
  have hφ_diff : DifferentiableOn ℝ φ (interior (Set.Icc u v)) := fun y hy ↦
    (hφ_deriv_at y (interior_subset hy)).differentiableAt.differentiableWithinAt
  have hφ_nonpos : ∀ y ∈ interior (Set.Icc u v), deriv φ y ≤ 0 := fun y hy ↦ by
    have hy' := interior_subset hy
    rw [(hφ_deriv_at y hy').deriv]
    have hne := hPy_ne y hy'
    have hpow_pos : 0 < (P.eval y) ^ 2 := sq_pos_of_ne_zero hne
    have hstep1 : (P.derivative.derivative.eval y * P.eval y - (P.derivative.eval y) ^ 2) /
        (P.eval y) ^ 2 ≤ P.derivative.derivative.eval y / P.eval y := by
      have hdiff_eq : (P.derivative.derivative.eval y * P.eval y - (P.derivative.eval y) ^ 2) /
          (P.eval y) ^ 2 = P.derivative.derivative.eval y / P.eval y -
          (P.derivative.eval y / P.eval y) ^ 2 := by
        field_simp [hne]
      rw [hdiff_eq]
      linarith [sq_nonneg (P.derivative.eval y / P.eval y)]
    have hstep2 : P.derivative.derivative.eval y / P.eval y ≤ M := by
      calc P.derivative.derivative.eval y / P.eval y
          ≤ |P.derivative.derivative.eval y / P.eval y| := le_abs_self _
        _ = |P.derivative.derivative.eval y| / |P.eval y| := abs_div _ _
        _ ≤ L2 / pMin := div_le_div₀ hL2 (hP_d2 y hy') hpMin (hP_min y hy')
    linarith
  have hφ_anti : AntitoneOn φ (Set.Icc u v) :=
    antitoneOn_of_deriv_nonpos (convex_Icc u v) hφ_cont hφ_diff hφ_nonpos
  let ψ : ℝ → ℝ := fun y ↦ Real.log |P.eval y| -
    (Real.log |P.eval x₀| + (P.derivative.eval x₀ / P.eval x₀) * (y - x₀) +
      (M / 2) * (y - x₀) ^ 2)
  have hψ_deriv_at : ∀ y ∈ Set.Icc u v, HasDerivAt ψ (φ y - φ x₀) y := fun y hy ↦ by
    have hlog : HasDerivAt (fun z ↦ Real.log |P.eval z|) (P.derivative.eval y / P.eval y) y := by
      have hfun : (fun z ↦ Real.log |P.eval z|) = fun z ↦ Real.log (P.eval z) :=
        funext fun z ↦ Real.log_abs _
      rw [hfun]
      exact (Polynomial.hasDerivAt P y).log (hPy_ne y hy)
    have hlin : HasDerivAt (fun z ↦ Real.log |P.eval x₀| +
        (P.derivative.eval x₀ / P.eval x₀) * (z - x₀) + (M / 2) * (z - x₀) ^ 2)
        (P.derivative.eval x₀ / P.eval x₀ + M * (y - x₀)) y := by
      have h1 : HasDerivAt (fun z ↦ z - x₀) 1 y := (hasDerivAt_id y).sub_const x₀
      have h2 : HasDerivAt (fun z ↦ (P.derivative.eval x₀ / P.eval x₀) * (z - x₀))
          ((P.derivative.eval x₀ / P.eval x₀) * 1) y :=
        h1.const_mul (P.derivative.eval x₀ / P.eval x₀)
      have h3 : HasDerivAt (fun z ↦ (z - x₀) ^ 2) (2 * (y - x₀) ^ (2 - 1) * 1) y := h1.pow 2
      have h4 : HasDerivAt (fun z ↦ (M / 2) * (z - x₀) ^ 2)
          ((M / 2) * (2 * (y - x₀) ^ (2 - 1) * 1)) y := h3.const_mul (M / 2)
      have htot := (hasDerivAt_const y (Real.log |P.eval x₀|)).add h2 |>.add h4
      convert htot using 1
      ring
    have hsub := hlog.sub hlin
    convert hsub using 1
    dsimp only [φ]
    ring
  have hψ_x0 : ψ x₀ = 0 := by simp [ψ]
  have hψ_le : ψ x ≤ 0 := by
    rcases le_or_gt x₀ x with hx_ge | hx_lt
    · have hcont : ContinuousOn ψ (Set.Icc x₀ v) := fun y hy ↦
        (hψ_deriv_at y ⟨hx₀.1.trans hy.1, hy.2⟩).continuousAt.continuousWithinAt
      have hdiff : DifferentiableOn ℝ ψ (interior (Set.Icc x₀ v)) := fun y hy ↦
        (hψ_deriv_at y ⟨hx₀.1.trans (interior_subset hy).1,
          (interior_subset hy).2⟩).differentiableAt.differentiableWithinAt
      have hderiv : ∀ y ∈ interior (Set.Icc x₀ v), deriv ψ y ≤ 0 := fun y hy ↦ by
        have hy' := interior_subset hy
        have hy_uv : y ∈ Set.Icc u v := ⟨hx₀.1.trans hy'.1, hy'.2⟩
        rw [(hψ_deriv_at y hy_uv).deriv]
        have hanti := hφ_anti hx₀ hy_uv hy'.1
        linarith
      have hanti_ψ := antitoneOn_of_deriv_nonpos (convex_Icc x₀ v) hcont hdiff hderiv
      have := hanti_ψ ⟨le_rfl, hx₀.2⟩ ⟨hx_ge, hx.2⟩ hx_ge
      linarith [hψ_x0]
    · have hcont : ContinuousOn ψ (Set.Icc u x₀) := fun y hy ↦
        (hψ_deriv_at y ⟨hy.1, hy.2.trans hx₀.2⟩).continuousAt.continuousWithinAt
      have hdiff : DifferentiableOn ℝ ψ (interior (Set.Icc u x₀)) := fun y hy ↦
        (hψ_deriv_at y ⟨(interior_subset hy).1,
          (interior_subset hy).2.trans hx₀.2⟩).differentiableAt.differentiableWithinAt
      have hderiv : ∀ y ∈ interior (Set.Icc u x₀), 0 ≤ deriv ψ y := fun y hy ↦ by
        have hy' := interior_subset hy
        have hy_uv : y ∈ Set.Icc u v := ⟨hy'.1, hy'.2.trans hx₀.2⟩
        rw [(hψ_deriv_at y hy_uv).deriv]
        have hanti := hφ_anti hy_uv hx₀ hy'.2
        linarith
      have hmono_ψ := monotoneOn_of_deriv_nonneg (convex_Icc u x₀) hcont hdiff hderiv
      have := hmono_ψ ⟨hx.1, hx_lt.le⟩ ⟨hx₀.1, le_rfl⟩ hx_lt.le
      linarith [hψ_x0]
  have hsq : (x - x₀) ^ 2 ≤ hw ^ 2 := by
    rw [← sq_abs (x - x₀)]
    exact pow_le_pow_left₀ (abs_nonneg _) hhw 2
  have hmul_sq : (M / 2) * (x - x₀) ^ 2 ≤ (L2 / (2 * pMin)) * hw ^ 2 := by
    have hMeq : M / 2 = L2 / (2 * pMin) := by dsimp only [M]; ring
    rw [hMeq]
    exact mul_le_mul_of_nonneg_left hsq (by positivity)
  have hle_ψ : Real.log |P.eval x| ≤ Real.log |P.eval x₀| +
      (P.derivative.eval x₀ / P.eval x₀) * (x - x₀) + (M / 2) * (x - x₀) ^ 2 := by
    dsimp only [ψ] at hψ_le; linarith
  linarith [hhw]

private lemma partitionCovers_mem_aux (l : List AuxIntervalCert) (a : ℚ) (x : ℝ)
    (hlnk : ∀ p ∈ l.zip l.tail, p.1.v = p.2.u)
    (cFirst cLast : AuxIntervalCert)
    (hhd : l.head? = some cFirst) (hlst : l.getLast? = some cLast)
    (hua : cFirst.u = a) (hax : (a : ℝ) ≤ x) (hxb : x ≤ (cLast.v : ℝ)) :
    ∃ ic ∈ l, (ic.u : ℝ) ≤ x ∧ x ≤ (ic.v : ℝ) := by
  induction l generalizing a cFirst with
  | nil => simp at hhd
  | cons hd tl ih =>
    simp only [List.head?_cons, Option.some.injEq] at hhd
    subst cFirst
    cases tl with
    | nil =>
      simp only [List.getLast?_singleton, Option.some.injEq] at hlst
      subst cLast
      exact ⟨hd, List.mem_cons_self, by simpa [hua] using hax, hxb⟩
    | cons hd2 tl2 =>
      have hmem_zip : (hd, hd2) ∈ (hd :: hd2 :: tl2).zip (hd :: hd2 :: tl2).tail := by
        simp [List.zip_cons_cons]
      have hlink_hd : hd.v = hd2.u := hlnk _ hmem_zip
      rcases le_or_gt x (hd.v : ℝ) with hle | hgt
      · exact ⟨hd, List.mem_cons_self, by simpa [hua] using hax, hle⟩
      · have hlnk_tl : ∀ p ∈ (hd2 :: tl2).zip (hd2 :: tl2).tail, p.1.v = p.2.u :=
          fun p hp ↦ hlnk p (by simpa [List.zip_cons_cons] using Or.inr hp)
        have hlst_tl : (hd2 :: tl2).getLast? = some cLast := by simpa using hlst
        obtain ⟨ic, hic_mem, hic⟩ :=
          ih hd.v hlnk_tl hd2 rfl hlst_tl hlink_hd.symm hgt.le
        exact ⟨ic, List.mem_cons_of_mem _ hic_mem, hic⟩

private lemma partitionCovers_mem {certs : List AuxIntervalCert} {B : ℚ}
    (hcov : partitionCovers certs B = true) {x : ℝ} (hx0 : 0 ≤ x) (hxB : x ≤ (B : ℝ)) :
    ∃ ic ∈ certs, (ic.u : ℝ) ≤ x ∧ x ≤ (ic.v : ℝ) := by
  cases certs with
  | nil => simp [partitionCovers] at hcov
  | cons c0 cs =>
    unfold partitionCovers at hcov
    simp only [Bool.and_eq_true, beq_iff_eq, List.all_eq_true, Option.map_eq_some_iff] at hcov
    rcases hcov with ⟨⟨hu0, hlink⟩, ⟨cLast, hcLast_mem, hcLast_v⟩⟩
    exact partitionCovers_mem_aux (c0 :: cs) 0 x (fun p hp ↦ by simpa using hlink p hp)
      c0 cLast rfl hcLast_mem (by simpa using hu0) (by simpa using hx0)
      (by simpa [hcLast_v] using hxB)

private lemma affine_min_on_Icc {a b m x₀ x A B E : ℝ} (hxu : a ≤ x) (hxv : x ≤ b) (hab : a < b)
    (ha : m ≤ a - A - B * (a - x₀) - E) (hb : m ≤ b - A - B * (b - x₀) - E) :
    m ≤ x - A - B * (x - x₀) - E := by
  have hden : 0 < b - a := sub_pos.mpr hab
  have ht1 : 0 ≤ (b - x) / (b - a) := div_nonneg (sub_nonneg.mpr hxv) hden.le
  have ht2 : 0 ≤ (x - a) / (b - a) := div_nonneg (sub_nonneg.mpr hxu) hden.le
  have hconv := add_le_add (mul_le_mul_of_nonneg_left ha ht1) (mul_le_mul_of_nonneg_left hb ht2)
  have hlin : (b - x) / (b - a) * (a - A - B * (a - x₀) - E) +
      (x - a) / (b - a) * (b - A - B * (b - x₀) - E) = x - A - B * (x - x₀) - E := by
    field_simp [hden.ne']; ring
  have hlhs : (b - x) / (b - a) * m + (x - a) / (b - a) * m = m := by
    field_simp [hden.ne']; ring
  linarith [hconv, hlhs.symm, hlin]

private lemma taylorL2Q_nonneg (b : List ℚ) {hw : ℚ} (hhw : 0 ≤ hw) : 0 ≤ (taylorL2Q b hw : ℝ) := by
  unfold taylorL2Q
  rw [taylorL2Q_foldl_eq (b.drop 2) 2 hw 0, Rat.cast_zero, zero_add]
  refine Finset.sum_nonneg fun i _ ↦ ?_
  have h1 : (0 : ℝ) ≤ ((2 + i : ℕ) : ℝ) := Nat.cast_nonneg _
  have h2 : (0 : ℝ) ≤ ((2 + i : ℕ) : ℝ) - 1 := by
    have : (1 : ℝ) ≤ ((2 + i : ℕ) : ℝ) := by exact_mod_cast (by omega : 1 ≤ 2 + i)
    linarith
  have hhwR : (0 : ℝ) ≤ (hw : ℝ) := by exact_mod_cast hhw
  positivity

private lemma listQToRealPoly_deriv_coeff (l : List ℚ) (i : ℕ) :
    (listQToRealPoly l).derivative.coeff i = ((i + 1 : ℕ) : ℝ) * (l.getD (i + 1) 0 : ℝ) := by
  rw [coeff_derivative, listQToRealPoly_coeff]
  push_cast
  ring

private lemma eval_nonneg_of_coeff_nonneg {R : ℝ[X]} (hR : ∀ i, 0 ≤ R.coeff i)
    {t : ℝ} (ht : 0 ≤ t) : 0 ≤ R.eval t := by
  rw [eval_eq_sum_range]
  exact Finset.sum_nonneg fun i _ ↦ mul_nonneg (hR i) (pow_nonneg ht i)

private lemma tailSlopeOk_sound {q : List ℤ} {B s : ℚ}
    (hok : tailSlopeOk (shiftPolyQ q B) s = true) :
    let P := (intListToPoly q).map (algebraMap ℤ ℝ)
    ∀ y ≥ (B : ℝ), 0 < P.eval y ∧ P.derivative.eval y / P.eval y ≤ (s : ℝ) := by
  set sh := shiftPolyQ q B
  unfold tailSlopeOk at hok
  simp only [Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true] at hok
  rcases hok with ⟨⟨hlen_pos, hpos_all⟩, hslopes⟩
  have hlen : 0 < sh.length := by simpa using hlen_pos
  have h0_pos : (0 : ℝ) < (sh.getD 0 0 : ℝ) := by
    rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hlen]
    exact_mod_cast hpos_all sh[0] (List.getElem_mem hlen)
  have hsh_nn : ∀ i : ℕ, (0 : ℝ) ≤ (sh.getD i 0 : ℝ) := fun i ↦ by
    by_cases hi : i < sh.length
    · rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hi]
      exact (by exact_mod_cast hpos_all sh[i] (List.getElem_mem hi) : (0 : ℝ) < _).le
    · rw [List.getD_eq_getElem?_getD, List.getElem?_eq_none (by omega)]
      simp
  intro P y hyB
  set t := y - (B : ℝ)
  have ht : 0 ≤ t := sub_nonneg.mpr hyB
  let S := listQToRealPoly sh
  have hS_ge : (sh.getD 0 0 : ℝ) ≤ S.eval t := by
    have hdiff : ∀ i : ℕ, 0 ≤ (S - C (sh.getD 0 0 : ℝ)).coeff i := fun i ↦ by
      rw [coeff_sub, listQToRealPoly_coeff]
      cases i with
      | zero => simp
      | succ k =>
        simp only [coeff_C_succ, sub_zero]
        simpa [List.getD_eq_getElem?_getD] using hsh_nn (k + 1)
    have h := eval_nonneg_of_coeff_nonneg hdiff ht
    simp only [eval_sub, eval_C, sub_nonneg] at h
    exact h
  have hPy_pos : 0 < P.eval y := by
    have hev : P.eval y = S.eval t := shiftPolyQ_eval q B y
    rw [hev]
    exact h0_pos.trans_le hS_ge
  refine ⟨hPy_pos, ?_⟩
  have hlin : ∀ i : ℕ, 0 ≤ (C (s : ℝ) * S - S.derivative).coeff i := fun i ↦ by
    rw [coeff_sub, coeff_C_mul, listQToRealPoly_coeff, listQToRealPoly_deriv_coeff]
    by_cases hi : i < sh.length
    · have hmem : (sh[i], i) ∈ sh.zipIdx 0 := by
        rw [List.mem_iff_getElem]
        refine ⟨i, by rw [List.length_zipIdx]; exact hi, ?_⟩
        simp [List.getElem_zipIdx]
      have hsi := hslopes _ hmem
      dsimp only at hsi
      have hget : sh.getD i 0 = sh[i] := by
        rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hi]; rfl
      rw [hget]
      have hsiR : (0 : ℝ) ≤ (s : ℝ) * (sh[i] : ℝ) -
          ((i : ℝ) + 1) * (sh.getD (i + 1) 0 : ℝ) := by exact_mod_cast hsi
      push_cast
      linarith
    · have h1 : sh.getD i 0 = 0 := by
        rw [List.getD_eq_getElem?_getD, List.getElem?_eq_none (by omega)]; rfl
      have h2 : sh.getD (i + 1) 0 = 0 := by
        rw [List.getD_eq_getElem?_getD, List.getElem?_eq_none (by omega)]; rfl
      rw [h1, h2]
      simp
  have hS_der : 0 ≤ (C (s : ℝ) * S - S.derivative).eval t := eval_nonneg_of_coeff_nonneg hlin ht
  simp only [eval_sub, eval_mul, eval_C, sub_nonneg] at hS_der
  have hevP : P.eval y = S.eval t := shiftPolyQ_eval q B y
  have hderP : P.derivative.eval y = S.derivative.eval t := shiftPolyQ_deriv_eval q B y
  rw [hevP, hderP]
  exact (div_le_iff₀ (hevP ▸ hPy_pos)).mpr hS_der

private lemma intervalAggregate_foldl_step (polys : List (List ℤ)) (weights : List ℚ)
    (logs : List (ℕ × ℚ × ℚ)) (x0 hw : ℚ) {u v x : ℝ}
    (hwl : weights.length = polys.length) (hll : logs.length = polys.length)
    (huv : u < v) (hx₀ : (x0 : ℝ) ∈ Set.Icc u v) (hx : x ∈ Set.Icc u v)
    (hhw_bound : ∀ y ∈ Set.Icc u v, |y - (x0 : ℝ)| ≤ (hw : ℝ)) (hhw_nn : 0 ≤ hw)
    (hne : ∀ j : Fin polys.length, aeval x (intListToPoly polys[j.val]) ≠ 0)
    (hw_nn : ∀ w ∈ weights, 0 ≤ w) :
    let agg := intervalAggregate polys weights logs x0 hw
    agg.1 = true →
      ∑ j : Fin polys.length, (weights[j.val]'(by omega) : ℝ) *
          Real.log |aeval x (intListToPoly polys[j.val])| ≤
        (agg.2.1 : ℝ) + (agg.2.2.1 : ℝ) * (x - (x0 : ℝ)) + (agg.2.2.2 : ℝ) := by
  have aux : ∀ (ps : List (List ℤ)) (ws : List ℚ) (ls : List (ℕ × ℚ × ℚ))
      (hlw : ws.length = ps.length) (hll' : ls.length = ps.length)
      (hne' : ∀ j : Fin ps.length, aeval x (intListToPoly ps[j.val]) ≠ 0)
      (hws_nn : ∀ w ∈ ws, 0 ≤ w)
      (accB : Bool) (accL accS accE : ℚ),
      let res := ((ps.zip ws).zip ls).foldl (fun acc item ↦
        let q := item.1.1
        let w := item.1.2
        let nzl := item.2
        let sh := shiftPolyQ q x0
        let ev0 := sh.getD 0 0
        let dev0 := sh.getD 1 0
        let l1 := taylorL1Q sh hw
        let pMin := |ev0| - hw * l1
        if 0 < pMin then
          let l2 := taylorL2Q sh hw
          let ok := logUpperOk |ev0| nzl
          (acc.1 && ok,
           acc.2.1 + w * ((nzl.1 : ℚ) * nzl.2.1),
           acc.2.2.1 + w * (dev0 / ev0),
           acc.2.2.2 + w * (l2 / (2 * pMin)) * hw ^ 2)
        else
          let ok := logUpperOk (|ev0| + hw * l1) nzl
          (acc.1 && ok,
           acc.2.1 + w * ((nzl.1 : ℚ) * nzl.2.1),
           acc.2.2.1,
           acc.2.2.2)) (accB, accL, accS, accE)
      res.1 = true →
        (accB = true ∧
          (accL : ℝ) + (accS : ℝ) * (x - (x0 : ℝ)) + (accE : ℝ) +
          ∑ j : Fin ps.length, (ws[j.val]'(by omega) : ℝ) *
            Real.log |aeval x (intListToPoly ps[j.val])| ≤
          (res.2.1 : ℝ) + (res.2.2.1 : ℝ) * (x - (x0 : ℝ)) + (res.2.2.2 : ℝ)) := by
    intro ps
    induction ps with
    | nil =>
      intro ws ls hlw hll' _ _ accB accL accS accE res hres
      cases ws with
      | nil =>
        cases ls with
        | nil =>
          simp only [res, List.zip_nil_left, List.foldl_nil, List.length_nil,
            Finset.univ_eq_empty, Finset.sum_empty, add_zero] at hres ⊢
          exact ⟨hres, le_rfl⟩
        | cons _ _ => simp at hll'
      | cons _ _ => simp at hlw
    | cons q qt ih =>
      intro ws ls hlw hll' hne' hws_nn accB accL accS accE res hres
      cases ws with
      | nil => simp at hlw
      | cons w wt =>
        cases ls with
        | nil => simp at hll'
        | cons nzl lt =>
          simp only [List.length_cons] at hlw hll'
          dsimp only [res] at hres ⊢
          simp only [List.zip_cons_cons, List.foldl_cons] at hres ⊢
          set sh := shiftPolyQ q x0
          set ev0 := sh.getD 0 0
          set dev0 := sh.getD 1 0
          set l1 := taylorL1Q sh hw
          set pMin := |ev0| - hw * l1
          have hw_ge0 : (0 : ℝ) ≤ (w : ℝ) := by exact_mod_cast hws_nn w List.mem_cons_self
          have hwt_nn : ∀ w' ∈ wt, 0 ≤ w' := fun w' hw' ↦ hws_nn w' (List.mem_cons_of_mem _ hw')
          have hne_tl : ∀ j : Fin qt.length, aeval x (intListToPoly qt[j.val]) ≠ 0 :=
            fun j ↦ hne' j.succ
          have hq_ne : aeval x (intListToPoly q) ≠ 0 := hne' 0
          have hhwR : (0 : ℝ) ≤ (hw : ℝ) := by exact_mod_cast hhw_nn
          let P : ℝ[X] := (intListToPoly q).map (algebraMap ℤ ℝ)
          let S : ℝ[X] := listQToRealPoly sh
          have hev_eq : ∀ y : ℝ, P.eval y = S.eval (y - (x0 : ℝ)) :=
            fun y ↦ shiftPolyQ_eval q x0 y
          have hev0_eq : P.eval (x0 : ℝ) = (ev0 : ℝ) := by
            rw [hev_eq (x0 : ℝ), sub_self, listQToRealPoly_eval_zero]
          have hdev0_eq : P.derivative.eval (x0 : ℝ) = (dev0 : ℝ) := by
            rw [shiftPolyQ_deriv_eval q x0 (x0 : ℝ), sub_self, listQToRealPoly_deriv_eval_zero]
          have hP_lip : ∀ y ∈ Set.Icc u v, |P.eval y - P.eval (x0 : ℝ)| ≤
              (hw : ℝ) * (l1 : ℝ) := fun y hy ↦ by
            rw [hev_eq y, hev0_eq, ← listQToRealPoly_eval_zero sh]
            exact abs_listQToRealPoly_eval_sub_zero_le sh (hhw_bound y hy)
          have haeval_P : aeval x (intListToPoly q) = P.eval x := by
            rw [aeval_def, ← eval_map]
          have hwwt_len : (w :: wt).length = (q :: qt).length := by simp [hlw]
          have hsum_succ :
              ∑ j : Fin (q :: qt).length,
                ((w :: wt)[j.val]'(by rw [hwwt_len]; exact j.isLt) : ℝ) *
                  Real.log |aeval x (intListToPoly (q :: qt)[j.val])| =
              (w : ℝ) * Real.log |aeval x (intListToPoly q)| +
                ∑ j : Fin qt.length, (wt[j.val]'(by omega) : ℝ) *
                  Real.log |aeval x (intListToPoly qt[j.val])| := by
            change (∑ j : Fin (qt.length + 1),
              ((w :: wt)[j.val]'(by simp [hlw]; omega) : ℝ) *
                Real.log |aeval x (intListToPoly (q :: qt)[j.val])|) = _
            rw [Fin.sum_univ_succ]; rfl
          by_cases hp : 0 < pMin
          · simp only [hp, ↓reduceIte] at hres ⊢
            set l2 := taylorL2Q sh hw
            obtain ⟨hacc_ok, hih_le⟩ :=
              ih wt lt (by omega) (by omega) hne_tl hwt_nn
                (accB && logUpperOk |ev0| nzl)
                (accL + w * ((nzl.1 : ℚ) * nzl.2.1))
                (accS + w * (dev0 / ev0))
                (accE + w * (l2 / (2 * pMin)) * hw ^ 2) hres
            simp only [Bool.and_eq_true] at hacc_ok
            refine ⟨hacc_ok.1, ?_⟩
            have hlog0 := logUpperOk_sound hacc_ok.2
            rw [Rat.cast_abs, ← hev0_eq] at hlog0
            have hpMinR : (0 : ℝ) < (pMin : ℝ) := by exact_mod_cast hp
            have hP_min : ∀ y ∈ Set.Icc u v, (pMin : ℝ) ≤ |P.eval y| := fun y hy ↦ by
              have htri : |P.eval (x0 : ℝ)| - |P.eval y| ≤ |P.eval y - P.eval (x0 : ℝ)| := by
                have := abs_sub_abs_le_abs_sub (P.eval (x0 : ℝ)) (P.eval y)
                rwa [abs_sub_comm] at this
              have h1 := hP_lip y hy
              have hpm : (pMin : ℝ) = |(ev0 : ℝ)| - (hw : ℝ) * (l1 : ℝ) := by
                dsimp only [pMin]; push_cast; rfl
              rw [hev0_eq] at htri h1
              linarith
            have hL2_nn : 0 ≤ (l2 : ℝ) := taylorL2Q_nonneg sh hhw_nn
            have hP_d2 : ∀ y ∈ Set.Icc u v, |P.derivative.derivative.eval y| ≤ (l2 : ℝ) :=
              fun y hy ↦ by
                rw [shiftPolyQ_deriv2_eval q x0 y]
                exact abs_listQToRealPoly_deriv2_eval_le sh (hhw_bound y hy)
            have htay := log_abs_eval_taylor2 huv hx₀ hx hpMinR hP_min hL2_nn hP_d2
              (hhw_bound x hx)
            rw [hev0_eq, hdev0_eq] at htay
            have hlog_x : Real.log |aeval x (intListToPoly q)| ≤
                (nzl.1 : ℝ) * (nzl.2.1 : ℝ) + ((dev0 : ℝ) / (ev0 : ℝ)) * (x - (x0 : ℝ)) +
                  ((l2 : ℝ) / (2 * (pMin : ℝ))) * (hw : ℝ) ^ 2 := by
              rw [haeval_P]
              rw [hev0_eq] at hlog0
              linarith
            have hwlog : (w : ℝ) * Real.log |aeval x (intListToPoly q)| ≤
                (w : ℝ) * ((nzl.1 : ℝ) * (nzl.2.1 : ℝ)) +
                  (w : ℝ) * ((dev0 : ℝ) / (ev0 : ℝ)) * (x - (x0 : ℝ)) +
                  (w : ℝ) * ((l2 : ℝ) / (2 * (pMin : ℝ))) * (hw : ℝ) ^ 2 := by
              have hm := mul_le_mul_of_nonneg_left hlog_x hw_ge0
              linarith
            push_cast at hih_le
            rw [hsum_succ]
            linarith
          · simp only [hp, ↓reduceIte] at hres ⊢
            obtain ⟨hacc_ok, hih_le⟩ :=
              ih wt lt (by omega) (by omega) hne_tl hwt_nn
                (accB && logUpperOk (|ev0| + hw * l1) nzl)
                (accL + w * ((nzl.1 : ℚ) * nzl.2.1)) accS accE hres
            simp only [Bool.and_eq_true] at hacc_ok
            refine ⟨hacc_ok.1, ?_⟩
            have hlog_hi := logUpperOk_sound hacc_ok.2
            have hPx_le : |P.eval x| ≤ ((|ev0| + hw * l1 : ℚ) : ℝ) := by
              have htri : |P.eval x| ≤ |P.eval (x0 : ℝ)| + |P.eval x - P.eval (x0 : ℝ)| := by
                calc |P.eval x| = |P.eval (x0 : ℝ) + (P.eval x - P.eval (x0 : ℝ))| := by ring_nf
                  _ ≤ |P.eval (x0 : ℝ)| + |P.eval x - P.eval (x0 : ℝ)| := abs_add_le _ _
              have h1 := hP_lip x hx
              rw [hev0_eq] at htri h1
              push_cast
              linarith
            have hPx_pos : 0 < |aeval x (intListToPoly q)| := abs_pos.mpr hq_ne
            have hlog_x : Real.log |aeval x (intListToPoly q)| ≤ (nzl.1 : ℝ) * (nzl.2.1 : ℝ) := by
              rw [haeval_P] at hPx_pos ⊢
              exact (Real.log_le_log hPx_pos hPx_le).trans hlog_hi
            have hwlog : (w : ℝ) * Real.log |aeval x (intListToPoly q)| ≤
                (w : ℝ) * ((nzl.1 : ℝ) * (nzl.2.1 : ℝ)) :=
              mul_le_mul_of_nonneg_left hlog_x hw_ge0
            push_cast at hih_le
            rw [hsum_succ]
            linarith
  intro agg hagg
  exact (aux polys weights logs hwl hll hne hw_nn true 0 0 0 hagg).2.trans_eq' (by simp)

private lemma foldl_zip_tailLogs_eq_q (weights : List ℚ) (tailLogs : List (ℕ × ℚ × ℚ))
    (hlen : weights.length = tailLogs.length) :
    (weights.zip tailLogs).foldl (fun acc wnzl ↦ acc + wnzl.1 * ((wnzl.2.1 : ℚ) * wnzl.2.2.1)) 0 =
      ∑ j : Fin weights.length, weights[j.val] *
        (((tailLogs[j.val]'(by omega)).1 : ℚ) * (tailLogs[j.val]'(by omega)).2.1) := by
  have aux : ∀ (ws : List ℚ) (ls : List (ℕ × ℚ × ℚ)) (hl : ws.length = ls.length) (acc : ℚ),
      (ws.zip ls).foldl (fun a wnzl ↦ a + wnzl.1 * ((wnzl.2.1 : ℚ) * wnzl.2.2.1)) acc =
        acc + ∑ j : Fin ws.length, ws[j.val] *
          (((ls[j.val]'(by omega)).1 : ℚ) * (ls[j.val]'(by omega)).2.1) := by
    intro ws
    induction ws with
    | nil =>
      intro ls hl acc
      cases ls <;> simp_all
    | cons w wt ih =>
      intro ls hl acc
      cases ls with
      | nil => simp at hl
      | cons l lt =>
        simp only [List.length_cons] at hl ⊢
        simp only [List.zip_cons_cons, List.foldl_cons, Fin.sum_univ_succ]
        rw [ih lt (by omega) (acc + w * ((l.1 : ℚ) * l.2.1))]
        change acc + w * ((l.1 : ℚ) * l.2.1) +
            ∑ j : Fin wt.length, wt[j.val] *
              (((lt[j.val]'(by omega)).1 : ℚ) * (lt[j.val]'(by omega)).2.1) =
          acc + (w * ((l.1 : ℚ) * l.2.1) +
            ∑ i : Fin wt.length, wt[i.val] *
              (((lt[i.val]'(by omega)).1 : ℚ) * (lt[i.val]'(by omega)).2.1))
        ring
  simpa using aux weights tailLogs hlen 0

private lemma foldl_zip_tailSlopes_eq_q (weights tailSlopes : List ℚ)
    (hlen : weights.length = tailSlopes.length) :
    (weights.zip tailSlopes).foldl (fun acc ws ↦ acc + ws.1 * ws.2) 0 =
      ∑ j : Fin weights.length, weights[j.val] * (tailSlopes[j.val]'(by omega)) := by
  have aux : ∀ (ws ss : List ℚ) (hl : ws.length = ss.length) (acc : ℚ),
      (ws.zip ss).foldl (fun a p ↦ a + p.1 * p.2) acc =
        acc + ∑ j : Fin ws.length, ws[j.val] * (ss[j.val]'(by omega)) := by
    intro ws
    induction ws with
    | nil =>
      intro ss hl acc
      cases ss <;> simp_all
    | cons w wt ih =>
      intro ss hl acc
      cases ss with
      | nil => simp at hl
      | cons s st =>
        simp only [List.length_cons] at hl ⊢
        simp only [List.zip_cons_cons, List.foldl_cons, Fin.sum_univ_succ]
        rw [ih st (by omega) (acc + w * s)]
        change acc + w * s +
            ∑ j : Fin wt.length, wt[j.val] * (st[j.val]'(by omega)) =
          acc + (w * s + ∑ i : Fin wt.length, wt[i.val] * (st[i.val]'(by omega)))
        ring
  simpa using aux weights tailSlopes hlen 0

private lemma auxCertOk_ge_B {B : ℚ}
    {polys : List (List ℤ)} {weights : List ℚ}
    {tailLogs : List (ℕ × ℚ × ℚ)} {tailSlopes : List ℚ}
    (hwl : weights.length = polys.length) (htll : tailLogs.length = polys.length)
    (htsl : tailSlopes.length = polys.length)
    (hc_nn : ∀ j : Fin polys.length, 0 ≤ (weights[j.val]'(by omega) : ℝ))
    (htail_ok : (((polys.zip tailLogs).zip tailSlopes).all fun item ↦
      let sh := shiftPolyQ item.1.1 B
      let evB := sh.getD 0 0
      tailSlopeOk sh item.2 && logUpperOk |evB| item.1.2) = true)
    (hslopeB : decide ((weights.zip tailSlopes).foldl (fun acc ws ↦ acc + ws.1 * ws.2) 0 ≤ 1) =
      true) :
    let P : Fin polys.length → ℤ[X] := fun j ↦ intListToPoly polys[j.val]
    let c : Fin polys.length → ℝ := fun j ↦ (weights[j.val]'(by omega) : ℝ)
    let logSumB : ℚ := (weights.zip tailLogs).foldl
      (fun acc wnzl ↦ acc + wnzl.1 * ((wnzl.2.1 : ℚ) * wnzl.2.2.1)) 0
    ∀ x ≥ (B : ℝ), (B : ℝ) - (logSumB : ℝ) ≤ auxLogFun P c x := by
  intro P c logSumB x hxB
  simp only [List.all_eq_true, Bool.and_eq_true] at htail_ok
  simp only [decide_eq_true_eq] at hslopeB
  let PR : Fin polys.length → ℝ[X] := fun j ↦ (P j).map (algebraMap ℤ ℝ)
  have htail_j : ∀ j : Fin polys.length,
      (∀ y ≥ (B : ℝ), 0 < (PR j).eval y ∧
        (PR j).derivative.eval y / (PR j).eval y ≤ ((tailSlopes[j.val]'(by omega)) : ℝ)) ∧
      Real.log |(PR j).eval (B : ℝ)| ≤
        ((tailLogs[j.val]'(by omega)).1 : ℝ) * ((tailLogs[j.val]'(by omega)).2.1 : ℝ) := by
    intro j
    have hlen_zip : ((polys.zip tailLogs).zip tailSlopes).length = polys.length := by
      simp [List.length_zip, htll, htsl]
    have hmem := List.getElem_mem (show j.val < ((polys.zip tailLogs).zip tailSlopes).length by
      omega)
    have hitem := htail_ok _ hmem
    simp only [List.getElem_zip] at hitem
    have hslope := tailSlopeOk_sound hitem.1
    have hlog := logUpperOk_sound hitem.2
    rw [Rat.cast_abs] at hlog
    have hevB : (PR j).eval (B : ℝ) = ((shiftPolyQ polys[j.val] B).getD 0 0 : ℝ) := by
      rw [shiftPolyQ_eval polys[j.val] B (B : ℝ), sub_self, listQToRealPoly_eval_zero]
    rw [← hevB] at hlog
    exact ⟨hslope, hlog⟩
  let F : ℝ → ℝ := fun y ↦ y - ∑ j : Fin polys.length, c j * Real.log |(PR j).eval y|
  have hF_deriv : ∀ y ∈ Set.Ici (B : ℝ),
      HasDerivAt F (1 - ∑ j : Fin polys.length,
        c j * ((PR j).derivative.eval y / (PR j).eval y)) y := fun y hy ↦ by
    have hsum : HasDerivAt (fun z ↦ ∑ j : Fin polys.length, c j * Real.log |(PR j).eval z|)
        (∑ j : Fin polys.length, c j * ((PR j).derivative.eval y / (PR j).eval y)) y := by
      refine HasDerivAt.fun_sum fun j _ ↦ ?_
      have hne_y : (PR j).eval y ≠ 0 := ((htail_j j).1 y hy).1.ne'
      have hlog : HasDerivAt (fun z ↦ Real.log |(PR j).eval z|)
          ((PR j).derivative.eval y / (PR j).eval y) y := by
        have hfun : (fun z ↦ Real.log |(PR j).eval z|) = fun z ↦ Real.log ((PR j).eval z) :=
          funext fun z ↦ Real.log_abs _
        rw [hfun]
        exact (Polynomial.hasDerivAt (PR j) y).log hne_y
      exact hlog.const_mul (c j)
    exact (hasDerivAt_id y).sub hsum
  have hF_cont : ContinuousOn F (Set.Ici (B : ℝ)) := fun y hy ↦
    (hF_deriv y hy).continuousAt.continuousWithinAt
  have hF_diff : DifferentiableOn ℝ F (interior (Set.Ici (B : ℝ))) := fun y hy ↦
    (hF_deriv y (interior_subset hy)).differentiableAt.differentiableWithinAt
  have hslopeB_sum : ∑ j : Fin polys.length, c j * ((tailSlopes[j.val]'(by omega)) : ℝ) ≤ 1 := by
    have hq := foldl_zip_tailSlopes_eq_q weights tailSlopes (by omega)
    have hR : (((weights.zip tailSlopes).foldl (fun acc ws ↦ acc + ws.1 * ws.2) 0 : ℚ) : ℝ) ≤
        1 := by
      exact_mod_cast hslopeB
    rw [hq, Rat.cast_sum] at hR
    have hsum_eq : ∑ j : Fin polys.length, c j * ((tailSlopes[j.val]'(by omega)) : ℝ) =
        ∑ j : Fin weights.length, ((weights[j.val] * tailSlopes[j.val] : ℚ) : ℝ) := by
      rw [← Fin.sum_congr' (fun j : Fin polys.length ↦
        c j * ((tailSlopes[j.val]'(by omega)) : ℝ)) hwl]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      push_cast; rfl
    linarith
  have hF_nonneg : ∀ y ∈ interior (Set.Ici (B : ℝ)), 0 ≤ deriv F y := fun y hy ↦ by
    have hy' := interior_subset hy
    rw [(hF_deriv y hy').deriv]
    have hle : ∑ j : Fin polys.length, c j * ((PR j).derivative.eval y / (PR j).eval y) ≤
        ∑ j : Fin polys.length, c j * ((tailSlopes[j.val]'(by omega)) : ℝ) :=
      Finset.sum_le_sum fun j _ ↦ mul_le_mul_of_nonneg_left ((htail_j j).1 y hy').2 (hc_nn j)
    linarith
  have hF_mono : MonotoneOn F (Set.Ici (B : ℝ)) :=
    monotoneOn_of_deriv_nonneg (convex_Ici (B : ℝ)) hF_cont hF_diff hF_nonneg
  have hFB_le : F (B : ℝ) ≤ F x := hF_mono le_rfl hxB hxB
  have hlogB_sum : ∑ j : Fin polys.length, c j * Real.log |(PR j).eval (B : ℝ)| ≤
      (logSumB : ℝ) := by
    have hq := foldl_zip_tailLogs_eq_q weights tailLogs (by omega)
    have hsum1 : ∑ j : Fin polys.length, c j * Real.log |(PR j).eval (B : ℝ)| ≤
        ∑ j : Fin polys.length, c j *
          (((tailLogs[j.val]'(by omega)).1 : ℝ) * ((tailLogs[j.val]'(by omega)).2.1 : ℝ)) :=
      Finset.sum_le_sum fun j _ ↦ mul_le_mul_of_nonneg_left (htail_j j).2 (hc_nn j)
    refine hsum1.trans_eq ?_
    dsimp only [logSumB]
    rw [hq, Rat.cast_sum,
      ← Fin.sum_congr' (fun j ↦ c j *
        (((tailLogs[j.val]'(by omega)).1 : ℝ) * ((tailLogs[j.val]'(by omega)).2.1 : ℝ))) hwl]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    push_cast; rfl
  have haux_eq : auxLogFun P c x = F x := by
    rw [auxLogFun_apply]
    dsimp only [F, PR]
    congr 1
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [aeval_def, ← eval_map]
  rw [haux_eq]
  have hFB_ge : (B : ℝ) - (logSumB : ℝ) ≤ F (B : ℝ) := by
    dsimp only [F]
    linarith
  exact hFB_ge.trans hFB_le

/-- Master soundness theorem: if `auxCertOk d m T B polys weights tailLogs tailSlopes certs = true`,
then `Polynomial.FlammangAuxFunctionHypothesis d T B` holds unconditionally. -/
theorem auxCertOk_sound {d : ℕ} {m T B : ℚ} {polys : List (List ℤ)}
    {weights : List ℚ} {tailLogs : List (ℕ × ℚ × ℚ)} {tailSlopes : List ℚ}
    {certs : List AuxIntervalCert}
    (hok : auxCertOk d m T B polys weights tailLogs tailSlopes certs = true) :
    FlammangAuxFunctionHypothesis d (T : ℝ) (B : ℝ) := by
  unfold auxCertOk at hok
  dsimp only at hok
  simp only [Bool.and_eq_true] at hok
  rcases hok with ⟨⟨⟨⟨⟨⟨⟨⟨⟨hk_pos, hw_len⟩, htl_len⟩, hts_len⟩, hw_nn⟩, hpolys⟩,
    htail_ok⟩, ⟨⟨hslopeB, hm_B⟩, hTB⟩⟩, hcov⟩, hcerts⟩
  set k := polys.length
  have hk0 : 0 < k := by simpa using hk_pos
  have hwl : weights.length = k := by simpa using hw_len
  have htll : tailLogs.length = k := by simpa using htl_len
  have htsl : tailSlopes.length = k := by simpa using hts_len
  let P : Fin k → ℤ[X] := fun j ↦ intListToPoly polys[j.val]
  let c : Fin k → ℝ := fun j ↦ (weights[j.val]'(by omega) : ℝ)
  have hP_prop : ∀ j : Fin k, P j ≠ 0 ∧ (P j).natDegree < d := fun j ↦ by
    simp only [List.all_eq_true, Bool.and_eq_true, decide_eq_true_eq] at hpolys
    have hps := hpolys polys[j.val] (List.getElem_mem j.isLt)
    obtain ⟨hP0, hPdeg⟩ := intListToPoly_top_ne_zero hps.1.2 hps.1.1
    exact ⟨hP0, by change (intListToPoly polys[j.val]).natDegree < d; rw [hPdeg]; exact hps.2⟩
  have hw_nn_all : ∀ w ∈ weights, 0 ≤ w := by
    simp only [List.all_eq_true, decide_eq_true_eq] at hw_nn
    exact hw_nn
  have hc_nn : ∀ j : Fin k, 0 ≤ c j := fun j ↦ by
    change (0 : ℝ) ≤ (weights[j.val]'(by omega) : ℝ)
    exact_mod_cast hw_nn_all weights[j.val] (List.getElem_mem (by omega))
  set logSumB : ℚ := (weights.zip tailLogs).foldl
    (fun acc wnzl ↦ acc + wnzl.1 * ((wnzl.2.1 : ℚ) * wnzl.2.2.1)) 0
  have hge_B : ∀ x ≥ (B : ℝ), (B : ℝ) - (logSumB : ℝ) ≤ auxLogFun P c x :=
    auxCertOk_ge_B hwl htll htsl hc_nn htail_ok hslopeB
  have hm_bound : ∀ x > 0, (∀ j : Fin k, aeval x (P j) ≠ 0) → (m : ℝ) ≤ auxLogFun P c x := by
    intro x hx_pos hne
    rcases le_or_gt x (B : ℝ) with hxB | hxB
    · obtain ⟨ic, hic_mem, hxu, hxv⟩ := partitionCovers_mem hcov hx_pos.le hxB
      simp only [List.all_eq_true] at hcerts
      have hic := hcerts ic hic_mem
      simp only [Bool.and_eq_true, decide_eq_true_eq] at hic
      rcases hic with ⟨⟨⟨⟨⟨_hu0, huv⟩, hux0⟩, hx0v⟩, hlogs_len⟩, ⟨⟨hagg_ok, hEndU⟩, hEndV⟩⟩
      have huvR : (ic.u : ℝ) < (ic.v : ℝ) := by exact_mod_cast huv
      have hux0R : (ic.u : ℝ) ≤ (ic.x0 : ℝ) := by exact_mod_cast hux0
      have hx0vR : (ic.x0 : ℝ) ≤ (ic.v : ℝ) := by exact_mod_cast hx0v
      set hw := max (ic.v - ic.x0) (ic.x0 - ic.u)
      have hhw_nn : 0 ≤ hw := le_trans (sub_nonneg.mpr hux0) (le_max_right _ _)
      have hhw_bound : ∀ y ∈ Set.Icc (ic.u : ℝ) (ic.v : ℝ), |y - (ic.x0 : ℝ)| ≤ (hw : ℝ) := by
        intro y hy
        rw [abs_sub_le_iff]
        have h1 : (ic.v : ℝ) - (ic.x0 : ℝ) ≤ (hw : ℝ) := by exact_mod_cast le_max_left _ _
        have h2 : (ic.x0 : ℝ) - (ic.u : ℝ) ≤ (hw : ℝ) := by exact_mod_cast le_max_right _ _
        exact ⟨by linarith [hy.2], by linarith [hy.1]⟩
      have hlogs_len' : ic.logs.length = k := by simpa using hlogs_len
      have hagg := intervalAggregate_foldl_step polys weights ic.logs ic.x0 hw hwl hlogs_len'
        huvR ⟨hux0R, hx0vR⟩ ⟨hxu, hxv⟩ hhw_bound hhw_nn hne hw_nn_all hagg_ok
      set agg := intervalAggregate polys weights ic.logs ic.x0 hw
      have hEndUR : (m : ℝ) ≤ (ic.u : ℝ) - (agg.2.1 : ℝ) -
          (agg.2.2.1 : ℝ) * ((ic.u : ℝ) - (ic.x0 : ℝ)) - (agg.2.2.2 : ℝ) := by
        exact_mod_cast hEndU
      have hEndVR : (m : ℝ) ≤ (ic.v : ℝ) - (agg.2.1 : ℝ) -
          (agg.2.2.1 : ℝ) * ((ic.v : ℝ) - (ic.x0 : ℝ)) - (agg.2.2.2 : ℝ) := by
        exact_mod_cast hEndV
      have haff := affine_min_on_Icc hxu hxv huvR hEndUR hEndVR
      rw [auxLogFun_apply]
      linarith
    · have hm_BR : (m : ℝ) ≤ (B : ℝ) - (logSumB : ℝ) := by
        exact_mod_cast (by simpa using hm_B : m ≤ B - logSumB)
      exact hm_BR.trans (hge_B x hxB.le)
  have hB_bound : ∀ x ≥ (B : ℝ), (∀ j : Fin k, aeval x (P j) ≠ 0) →
      (T : ℝ) < ((d : ℝ) - 1) * (m : ℝ) + auxLogFun P c x := by
    intro x hxB _hne
    have hTBR : (T : ℝ) < ((d : ℝ) - 1) * (m : ℝ) + ((B : ℝ) - (logSumB : ℝ)) := by
      exact_mod_cast (by simpa using hTB : T < ((d : ℚ) - 1) * m + (B - logSumB))
    exact hTBR.trans_le (add_le_add_right (hge_B x hxB) _)
  exact (flammangAuxFunctionHypothesis_iff d (T : ℝ) (B : ℝ)).mpr
    ⟨k, P, c, m, hk0, hP_prop, hc_nn, hm_bound, hB_bound⟩

end SoundnessLemmas

end Papers.arxiv_2404_03288

end
