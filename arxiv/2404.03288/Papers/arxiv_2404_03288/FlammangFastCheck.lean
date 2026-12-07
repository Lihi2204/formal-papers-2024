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
public import Papers.arxiv_2404_03288.FlammangFastDefs

import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Papers.arxiv_2404_03288.FlammangBound

/-!
# Soundness Bridge for the Fast Flammang Certificate Verifier

Proves `auxCertOkZ_sound`, bridging the kernel-reducible integer-pair verifier in
`Papers/arxiv_2404_03288/FlammangFastDefs.lean` to `auxCertOk_sound` in
`Papers/arxiv_2404_03288/FlammangBound.lean`.
-/

public section

namespace Papers.arxiv_2404_03288

/-- Interpret a `QVal` pair `(n, d)` as the rational number `(n : ℚ) / d`. -/
@[expose] def qToRat (a : QVal) : ℚ := (a.1 : ℚ) / (a.2 : ℚ)

/-- Definitional expansion of `qToRat`. -/
theorem qToRat_def (a : QVal) : qToRat a = (a.1 : ℚ) / (a.2 : ℚ) := by rfl

section BridgeLemmas

private def nzlToRat (nzl : ℕ × QVal × QVal) : ℕ × ℚ × ℚ :=
  (nzl.1, qToRat nzl.2.1, qToRat nzl.2.2)

private def certZToRat (c : CertZ) : AuxIntervalCert :=
  ⟨qToRat c.u, qToRat c.v, qToRat c.x0, c.logs.map nzlToRat⟩

private lemma qPos_iff {a : QVal} : qPos a = true ↔ 0 < a.2 := by
  simp only [qPos_def, decide_eq_true_eq]

private lemma qNorm_pos {n : ℤ} {d : ℕ} : 0 < (qNorm n d).2 := by
  rw [qNorm_def]
  split_ifs with hd
  · decide
  · have hd0 : 0 < d := Nat.pos_of_ne_zero (by simpa using hd)
    exact Nat.div_pos (Nat.gcd_le_right _ hd0) (Nat.gcd_pos_of_pos_right _ hd0)

private lemma qToRat_qNorm {n : ℤ} {d : ℕ} (hd : 0 < d) :
    qToRat (qNorm n d) = (n : ℚ) / (d : ℚ) := by
  rw [qNorm_def, qToRat_def]
  have hd0 : (d == 0) = false := beq_false_of_ne hd.ne'
  simp only [hd0, Bool.false_eq_true, ↓reduceIte]
  set g := Nat.gcd n.natAbs d
  have hg_pos : 0 < g := Nat.gcd_pos_of_pos_right _ hd
  have hg_dvd_d : g ∣ d := Nat.gcd_dvd_right _ _
  have hg_dvd_n : (g : ℤ) ∣ n := Int.natCast_dvd.mpr (Nat.gcd_dvd_left _ _)
  have hd_eq : (d : ℚ) = (g : ℚ) * ((d / g : ℕ) : ℚ) := by
    exact_mod_cast (Nat.mul_div_cancel' hg_dvd_d).symm
  have hn_eq : (n : ℚ) = (g : ℚ) * ((n / (g : ℤ) : ℤ) : ℚ) := by
    exact_mod_cast (Int.mul_ediv_cancel' hg_dvd_n).symm
  have hgQ : (g : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr hg_pos.ne'
  have hdQ : ((d / g : ℕ) : ℚ) ≠ 0 :=
    Nat.cast_ne_zero.mpr (Nat.div_pos (Nat.gcd_le_right _ hd) hg_pos).ne'
  conv_rhs => rw [hn_eq, hd_eq]
  field_simp

private lemma qToRat_qZero : qToRat qZero = 0 := by
  simp only [qToRat_def, qZero_def, Int.cast_zero, Nat.cast_one, div_one]

private lemma qZero_pos : 0 < qZero.2 := by
  simp only [qZero_def, Nat.zero_lt_one]

private lemma qAddN_pos {a b : QVal} (ha : 0 < a.2) (_hb : 0 < b.2) : 0 < (qAddN a b).2 := by
  rw [qAddN_def]
  split_ifs
  · exact ha
  · exact qNorm_pos

private lemma qToRat_qAddN {a b : QVal} (ha : 0 < a.2) (hb : 0 < b.2) :
    qToRat (qAddN a b) = qToRat a + qToRat b := by
  rw [qAddN_def]
  split_ifs with h
  · have h' : a.2 = b.2 := by simpa using h
    simp [qToRat_def, h', add_div]
  · rw [qToRat_qNorm (Nat.mul_pos ha hb)]
    have haQ : (a.2 : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr ha.ne'
    have hbQ : (b.2 : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr hb.ne'
    simp only [qToRat_def]
    push_cast
    field_simp

private lemma qSubN_pos {a b : QVal} (ha : 0 < a.2) (_hb : 0 < b.2) : 0 < (qSubN a b).2 := by
  rw [qSubN_def]
  split_ifs
  · exact ha
  · exact qNorm_pos

private lemma qToRat_qSubN {a b : QVal} (ha : 0 < a.2) (hb : 0 < b.2) :
    qToRat (qSubN a b) = qToRat a - qToRat b := by
  rw [qSubN_def]
  split_ifs with h
  · have h' : a.2 = b.2 := by simpa using h
    simp [qToRat_def, h', sub_div]
  · rw [qToRat_qNorm (Nat.mul_pos ha hb)]
    have haQ : (a.2 : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr ha.ne'
    have hbQ : (b.2 : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr hb.ne'
    simp only [qToRat_def]
    push_cast
    field_simp

private lemma qMulN_pos {a b : QVal} : 0 < (qMulN a b).2 := qNorm_pos

private lemma qToRat_qMulN {a b : QVal} (ha : 0 < a.2) (hb : 0 < b.2) :
    qToRat (qMulN a b) = qToRat a * qToRat b := by
  rw [qMulN_def]
  rw [qToRat_qNorm (Nat.mul_pos ha hb)]
  simp only [qToRat_def]
  push_cast
  ring

private lemma qDivN_pos {a b : QVal} : 0 < (qDivN a b).2 := by
  rw [qDivN_def]
  split_ifs
  · decide
  · exact qNorm_pos
  · exact qNorm_pos

private lemma qToRat_qDivN {a b : QVal} (ha : 0 < a.2) (hb : 0 < b.2) (hb1 : b.1 ≠ 0) :
    qToRat (qDivN a b) = qToRat a / qToRat b := by
  rw [qDivN_def]
  have hb0 : (b.1 == 0) = false := beq_false_of_ne hb1
  simp only [hb0, Bool.false_eq_true, ↓reduceIte]
  have haQ : (a.2 : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr ha.ne'
  have hbQ : (b.2 : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr hb.ne'
  have hbn : (b.1 : ℚ) ≠ 0 := Int.cast_ne_zero.mpr hb1
  have habs_pos : 0 < b.1.natAbs := Int.natAbs_pos.mpr hb1
  split_ifs with hneg
  · rw [qToRat_qNorm (Nat.mul_pos ha habs_pos)]
    have hb_eq : (b.1.natAbs : ℚ) = -(b.1 : ℚ) := by
      rw [← Int.cast_natCast, Int.natCast_natAbs, Int.cast_abs, abs_of_neg (Int.cast_lt.mpr hneg)]
    simp only [qToRat_def]
    push_cast
    rw [hb_eq]
    field_simp
  · rw [qToRat_qNorm (Nat.mul_pos ha habs_pos)]
    have hb_eq : (b.1.natAbs : ℚ) = (b.1 : ℚ) := by
      rw [← Int.cast_natCast, Int.natCast_natAbs, Int.cast_abs,
        abs_of_nonneg (by exact_mod_cast (not_lt.mp hneg))]
    simp only [qToRat_def]
    push_cast
    rw [hb_eq]
    field_simp

private lemma qEq_iff {a b : QVal} (ha : 0 < a.2) (hb : 0 < b.2) :
    qEq a b = true ↔ qToRat a = qToRat b := by
  simp only [qEq_def, qToRat_def]
  have haQ : (a.2 : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr ha.ne'
  have hbQ : (b.2 : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr hb.ne'
  simp only [decide_eq_true_eq, beq_iff_eq, div_eq_div_iff haQ hbQ]
  exact_mod_cast Iff.rfl

private lemma qLe_iff {a b : QVal} (ha : 0 < a.2) (hb : 0 < b.2) :
    qLe a b = true ↔ qToRat a ≤ qToRat b := by
  simp only [qLe_def, qToRat_def]
  have haQ : (0 : ℚ) < (a.2 : ℚ) := Nat.cast_pos.mpr ha
  have hbQ : (0 : ℚ) < (b.2 : ℚ) := Nat.cast_pos.mpr hb
  simp only [decide_eq_true_eq, div_le_div_iff₀ haQ hbQ]
  exact_mod_cast Iff.rfl

private lemma qLt_iff {a b : QVal} (ha : 0 < a.2) (hb : 0 < b.2) :
    qLt a b = true ↔ qToRat a < qToRat b := by
  simp only [qLt_def, qToRat_def]
  have haQ : (0 : ℚ) < (a.2 : ℚ) := Nat.cast_pos.mpr ha
  have hbQ : (0 : ℚ) < (b.2 : ℚ) := Nat.cast_pos.mpr hb
  simp only [decide_eq_true_eq, div_lt_div_iff₀ haQ hbQ]
  exact_mod_cast Iff.rfl

private lemma qMax_pos {a b : QVal} (ha : 0 < a.2) (hb : 0 < b.2) : 0 < (qMax a b).2 := by
  rw [qMax_def]
  split_ifs <;> assumption

private lemma qToRat_qMax {a b : QVal} (ha : 0 < a.2) (hb : 0 < b.2) :
    qToRat (qMax a b) = max (qToRat a) (qToRat b) := by
  rw [qMax_def]
  split_ifs with h
  · exact (max_eq_right ((qLe_iff ha hb).mp h)).symm
  · have hlt : qToRat b < qToRat a := not_le.mp (fun hle ↦ h ((qLe_iff ha hb).mpr hle))
    exact (max_eq_left hlt.le).symm

private def scaleList (q qPow : ℚ) : ℕ → List ℤ → List ℚ
  | _, [] => []
  | i, b :: bs => ((b : ℚ) * q ^ i / qPow) :: scaleList q qPow (i + 1) bs

private lemma addLinearShiftAux_scaleList (q r2 : ℚ) (hq : q ≠ 0) (hr : r2 ≠ 0)
    (p prev : ℤ) (k : ℕ) (as : List ℤ) :
    addLinearShiftAux ((prev : ℚ) * q ^ k / r2) ((p : ℚ) / q) (scaleList q r2 (k + 1) as) =
      scaleList q (r2 * q) (k + 1) (addLinInt prev p as) := by
  induction as generalizing prev k with
  | nil =>
    simp only [scaleList, addLinearShiftAux_nil, addLinInt_nil]
    congr 1
    rw [pow_succ]
    field_simp
  | cons a as ih =>
    simp only [scaleList, addLinearShiftAux_cons, addLinInt_cons]
    congr 1
    · push_cast
      rw [pow_succ]
      field_simp
    · exact ih a (k + 1)

private lemma shiftPolyQ_eq_scaleList (cs : List ℤ) (p q : ℤ) (hq : q ≠ 0) :
    let sh := shiftPolyIntAux cs p q
    sh.2 ≠ 0 ∧ (0 < q → 0 < sh.2) ∧
    shiftPolyQ cs ((p : ℚ) / (q : ℚ)) = scaleList (q : ℚ) (sh.2 : ℚ) 0 sh.1 := by
  induction cs with
  | nil =>
    simp [shiftPolyIntAux_nil, shiftPolyQ_nil, scaleList]
  | cons c cs ih =>
    cases cs with
    | nil =>
      simp [shiftPolyIntAux_singleton, shiftPolyQ_cons, shiftPolyQ_nil,
        polyShiftCons_nil, scaleList]
    | cons d ds =>
      obtain ⟨hr2_ne, hr2_pos, hih⟩ := ih
      set r := shiftPolyIntAux (d :: ds) p q
      have hqPow_ne : r.2 * q ≠ 0 := mul_ne_zero hr2_ne hq
      have hqPow_pos : 0 < q → 0 < r.2 * q := fun hqp ↦ mul_pos (hr2_pos hqp) hqp
      refine ⟨hqPow_ne, hqPow_pos, ?_⟩
      rw [shiftPolyIntAux_cons_cons, shiftPolyQ_cons]
      dsimp only
      rw [hih]
      have hqQ : (q : ℚ) ≠ 0 := Int.cast_ne_zero.mpr hq
      have hrQ : (r.2 : ℚ) ≠ 0 := Int.cast_ne_zero.mpr hr2_ne
      cases hr1 : r.1 with
      | nil =>
        simp [polyShiftCons_nil, polyShiftConsInt_nil, scaleList]
        dsimp only [r] at hrQ ⊢
        field_simp
      | cons a as =>
        simp only [scaleList, polyShiftCons_cons, polyShiftConsInt_cons]
        congr 1
        · push_cast
          dsimp only [r] at hrQ ⊢
          field_simp
        · simpa [pow_zero] using addLinearShiftAux_scaleList (q : ℚ) (r.2 : ℚ) hqQ hrQ p a 0 as

private lemma scaleList_length (q qPow : ℚ) (k : ℕ) (l : List ℤ) :
    (scaleList q qPow k l).length = l.length := by
  induction l generalizing k <;> simp [scaleList, *]

private lemma scaleList_getD (q qPow : ℚ) (k i : ℕ) (l : List ℤ) :
    (scaleList q qPow k l).getD i 0 = ((l.getD i 0 : ℚ) * q ^ (k + i) / qPow) := by
  induction l generalizing k i with
  | nil => simp [scaleList]
  | cons a as ih =>
    cases i with
    | zero => simp [scaleList]
    | succ j =>
      simp only [scaleList, List.getD_cons_succ, ih (k + 1) j]
      congr 2
      ring_nf

private lemma scaleList_drop (q qPow : ℚ) (k m : ℕ) (l : List ℤ) :
    (scaleList q qPow k l).drop m = scaleList q qPow (k + m) (l.drop m) := by
  induction m generalizing k l with
  | zero => simp
  | succ m ih =>
    cases l with
    | nil => simp [scaleList]
    | cons a as =>
      simp only [scaleList, List.drop_succ_cons, ih (k + 1) as]
      congr 1
      omega

private lemma taylorL1Int_foldr_eq (l : List ℤ) (uN uD : ℕ) (huD : 0 < uD) :
    let res := l.foldr (fun bi acc ↦ (bi.natAbs * acc.2 + uN * acc.1, acc.2 * uD)) (0, 1)
    0 < res.2 ∧
    ((uN : ℚ) * (res.1 : ℚ) / (res.2 : ℚ)) =
      ∑ i : Fin l.length, |(l[i.val] : ℚ)| * ((uN : ℚ) / (uD : ℚ)) ^ (i.val + 1) := by
  induction l with
  | nil => simp
  | cons x xs ih =>
    obtain ⟨hpos, hsum⟩ := ih
    set res' := xs.foldr (fun bi acc ↦ (bi.natAbs * acc.2 + uN * acc.1, acc.2 * uD)) (0, 1)
    have hpos' : 0 < res'.2 * uD := Nat.mul_pos hpos huD
    refine ⟨hpos', ?_⟩
    simp only [List.foldr_cons, List.length_cons, Fin.sum_univ_succ, Fin.val_zero, Fin.val_succ,
      List.getElem_cons_zero, List.getElem_cons_succ, zero_add, pow_one]
    have h_abs : (x.natAbs : ℚ) = |(x : ℚ)| := by
      rw [← Int.cast_natCast, Int.natCast_natAbs, Int.cast_abs]
    have hr2 : (res'.2 : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr hpos.ne'
    have huDQ : (uD : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr huD.ne'
    have hsum' :
        ((uN : ℚ) / (uD : ℚ)) * ((uN : ℚ) * (res'.1 : ℚ) / (res'.2 : ℚ)) =
        ∑ i : Fin xs.length, |(xs[i.val] : ℚ)| * ((uN : ℚ) / (uD : ℚ)) ^ (i.val + 1 + 1) := by
      rw [hsum, Finset.mul_sum]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [pow_succ']
      ring
    change (uN : ℚ) * ((x.natAbs * res'.2 + uN * res'.1 : ℕ) : ℚ) / ((res'.2 * uD : ℕ) : ℚ) = _
    rw [← hsum']
    push_cast
    rw [h_abs]
    field_simp

private lemma taylorL2Int_foldr_eq (l : List ℤ) (k uN uD : ℕ) (huD : 0 < uD) :
    let res := (l.zipIdx k).foldr
      (fun p acc ↦ (p.1.natAbs * p.2 * (p.2 - 1) * acc.2 + uN * acc.1, acc.2 * uD)) (0, 1)
    0 < res.2 ∧
    (((uN : ℚ) ^ 2 / (uD : ℚ)) * (res.1 : ℚ) / (res.2 : ℚ)) =
      ∑ i : Fin l.length, ((k + i.val : ℕ) : ℚ) * (((k + i.val : ℕ) : ℚ) - 1) *
        |(l[i.val] : ℚ)| * ((uN : ℚ) / (uD : ℚ)) ^ (i.val + 2) := by
  induction l generalizing k with
  | nil => simp
  | cons x xs ih =>
    obtain ⟨hpos, hsum⟩ := ih (k + 1)
    set res' := (xs.zipIdx (k + 1)).foldr
      (fun p acc ↦ (p.1.natAbs * p.2 * (p.2 - 1) * acc.2 + uN * acc.1, acc.2 * uD)) (0, 1)
    have hpos' : 0 < res'.2 * uD := Nat.mul_pos hpos huD
    refine ⟨hpos', ?_⟩
    simp only [List.zipIdx_cons, List.foldr_cons, List.length_cons, Fin.sum_univ_succ,
      Fin.val_zero, Fin.val_succ, List.getElem_cons_zero, List.getElem_cons_succ, add_zero]
    have h_abs : (x.natAbs : ℚ) = |(x : ℚ)| := by
      rw [← Int.cast_natCast, Int.natCast_natAbs, Int.cast_abs]
    have hk_sub : ((k - 1 : ℕ) : ℚ) = if k = 0 then 0 else (k : ℚ) - 1 := by
      cases k with
      | zero => simp
      | succ m => simp [Nat.cast_add]
    have hk_prod : (k : ℚ) * ((k - 1 : ℕ) : ℚ) = (k : ℚ) * ((k : ℚ) - 1) := by
      rw [hk_sub]
      split_ifs with hk0 <;> simp [hk0]
    have hr2 : (res'.2 : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr hpos.ne'
    have huDQ : (uD : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr huD.ne'
    have hsum' :
        ((uN : ℚ) / (uD : ℚ)) *
          (((uN : ℚ) ^ 2 / (uD : ℚ)) * (res'.1 : ℚ) / (res'.2 : ℚ)) =
        ∑ i : Fin xs.length, ((k + (i.val + 1) : ℕ) : ℚ) *
          (((k + (i.val + 1) : ℕ) : ℚ) - 1) * |(xs[i.val] : ℚ)| *
            ((uN : ℚ) / (uD : ℚ)) ^ (i.val + 1 + 2) := by
      rw [hsum, Finset.mul_sum]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      have hidx : k + (i.val + 1) = k + 1 + i.val := by omega
      rw [hidx]
      have hpow : ((uN : ℚ) / (uD : ℚ)) ^ (i.val + 1 + 2) =
          ((uN : ℚ) / (uD : ℚ)) * ((uN : ℚ) / (uD : ℚ)) ^ (i.val + 2) := by
        rw [show i.val + 1 + 2 = (i.val + 2) + 1 by omega, pow_succ']
      rw [hpow]
      ring
    change ((uN : ℚ) ^ 2 / (uD : ℚ)) *
        ((x.natAbs * k * (k - 1) * res'.2 + uN * res'.1 : ℕ) : ℚ) / ((res'.2 * uD : ℕ) : ℚ) = _
    rw [← hsum']
    push_cast
    rw [h_abs, mul_assoc |(x : ℚ)| (k : ℚ), hk_prod]
    field_simp

private lemma taylorL1Q_foldl_eq_sum (l : List ℚ) (k : ℕ) (hw acc : ℚ) :
    (l.zipIdx k).foldl (fun a p ↦ a + |p.1| * hw ^ (p.2 - 1)) acc =
      acc + ∑ i : Fin l.length, |l[i.val]| * hw ^ (k + i.val - 1) := by
  induction l generalizing k acc with
  | nil => simp
  | cons a as ih =>
    simp only [List.zipIdx_cons, List.foldl_cons, List.length_cons, Fin.sum_univ_succ,
      Fin.val_zero, Fin.val_succ, List.getElem_cons_zero, List.getElem_cons_succ, add_zero]
    rw [ih (k + 1) (acc + |a| * hw ^ (k - 1))]
    have h_eq : ∑ i : Fin as.length, |as[i.val]| * hw ^ (k + 1 + i.val - 1) =
        ∑ i : Fin as.length, |as[i.val]| * hw ^ (k + (i.val + 1) - 1) := by
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      congr 2; omega
    rw [h_eq]
    ring

private lemma taylorL2Q_foldl_eq_sum (l : List ℚ) (k : ℕ) (hw acc : ℚ) :
    (l.zipIdx k).foldl (fun a p ↦ a + (p.2 : ℚ) * ((p.2 : ℚ) - 1) * |p.1| * hw ^ (p.2 - 2)) acc =
      acc + ∑ i : Fin l.length, ((k + i.val : ℕ) : ℚ) * (((k + i.val : ℕ) : ℚ) - 1) *
        |l[i.val]| * hw ^ (k + i.val - 2) := by
  induction l generalizing k acc with
  | nil => simp
  | cons a as ih =>
    simp only [List.zipIdx_cons, List.foldl_cons, List.length_cons, Fin.sum_univ_succ,
      Fin.val_zero, Fin.val_succ, List.getElem_cons_zero, List.getElem_cons_succ, add_zero]
    rw [ih (k + 1) (acc + (k : ℚ) * ((k : ℚ) - 1) * |a| * hw ^ (k - 2))]
    have h_eq : ∑ i : Fin as.length, ((k + 1 + i.val : ℕ) : ℚ) *
          (((k + 1 + i.val : ℕ) : ℚ) - 1) * |as[i.val]| * hw ^ (k + 1 + i.val - 2) =
        ∑ i : Fin as.length, ((k + (i.val + 1) : ℕ) : ℚ) *
          (((k + (i.val + 1) : ℕ) : ℚ) - 1) * |as[i.val]| * hw ^ (k + (i.val + 1) - 2) := by
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      have hidx : k + 1 + i.val = k + (i.val + 1) := by omega
      rw [hidx]
    rw [h_eq]
    ring

private lemma hw_mul_taylorL1Q_eq (b : List ℤ) (q qn : ℤ) (hw : QVal)
    (hq : 0 < q) (hqn : 0 < qn) (hhw1 : 0 ≤ hw.1) (hhw2 : 0 < hw.2) :
    let uN := q.natAbs * hw.1.natAbs
    let uD := hw.2
    let l1 := taylorL1Int b uN uD
    qToRat hw * taylorL1Q (scaleList (q : ℚ) (qn : ℚ) 0 b) (qToRat hw) =
      ((uN : ℚ) * (l1.1 : ℚ)) / ((qn : ℚ) * (l1.2 : ℚ)) := by
  intro uN uD l1
  have hl1 := taylorL1Int_foldr_eq (b.drop 1) uN uD hhw2
  have hu_eq : (uN : ℚ) / (uD : ℚ) = (q : ℚ) * qToRat hw := by
    have hq_abs : (q.natAbs : ℚ) = (q : ℚ) := by
      rw [← Int.cast_natCast, Int.natCast_natAbs, Int.cast_abs,
        abs_of_nonneg (by exact_mod_cast hq.le)]
    have hw_abs : (hw.1.natAbs : ℚ) = (hw.1 : ℚ) := by
      rw [← Int.cast_natCast, Int.natCast_natAbs, Int.cast_abs,
        abs_of_nonneg (by exact_mod_cast hhw1)]
    simp only [uN, uD, qToRat]
    push_cast
    rw [hq_abs, hw_abs]
    ring
  rw [taylorL1Q_def]
  rw [scaleList_drop, zero_add, taylorL1Q_foldl_eq_sum, zero_add]
  have hlen : (scaleList (q : ℚ) (qn : ℚ) 1 (b.drop 1)).length = (b.drop 1).length :=
    scaleList_length _ _ _ _
  have hsum_eq :
      qToRat hw * ∑ i : Fin (scaleList (q : ℚ) (qn : ℚ) 1 (b.drop 1)).length,
        |(scaleList (q : ℚ) (qn : ℚ) 1 (b.drop 1))[i.val]| * (qToRat hw) ^ (1 + i.val - 1) =
      (1 / (qn : ℚ)) * ∑ i : Fin (b.drop 1).length,
        |((b.drop 1)[i.val] : ℚ)| * ((q : ℚ) * qToRat hw) ^ (i.val + 1) := by
    rw [Finset.mul_sum, Finset.mul_sum]
    rw [← Fin.sum_congr' (fun i : Fin (b.drop 1).length ↦
      (1 / (qn : ℚ)) * (|((b.drop 1)[i.val] : ℚ)| * ((q : ℚ) * qToRat hw) ^ (i.val + 1))) hlen]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    simp only [Fin.val_cast]
    have hget : (scaleList (q : ℚ) (qn : ℚ) 1 (b.drop 1))[i.val] =
        (((b.drop 1)[i.val]'(by omega) : ℚ) * (q : ℚ) ^ (1 + i.val) / (qn : ℚ)) := by
      have h1 := scaleList_getD (q : ℚ) (qn : ℚ) 1 i.val (b.drop 1)
      have hL : (scaleList (q : ℚ) (qn : ℚ) 1 (b.drop 1)).getD i.val 0 =
          (scaleList (q : ℚ) (qn : ℚ) 1 (b.drop 1))[i.val] := by
        rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem i.isLt]; rfl
      have hR : (b.drop 1).getD i.val 0 = (b.drop 1)[i.val]'(by omega) := by
        rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (by omega)]; rfl
      rw [← hL, ← hR]
      exact h1
    rw [hget]
    have hq_nn : (0 : ℚ) ≤ (q : ℚ) := by exact_mod_cast hq.le
    have hqn_pos : (0 : ℚ) < (qn : ℚ) := by exact_mod_cast hqn
    rw [abs_div, abs_mul, abs_pow, abs_of_nonneg hq_nn, abs_of_pos hqn_pos,
      show 1 + i.val - 1 = i.val by omega, show 1 + i.val = i.val + 1 by omega, mul_pow]
    rw [pow_succ' (qToRat hw)]
    ring
  rw [hsum_eq, ← hu_eq, ← hl1.2]
  have hl1_eq : (b.drop 1).foldr (fun bi acc ↦ (bi.natAbs * acc.2 + uN * acc.1, acc.2 * uD))
      (0, 1) = l1 := rfl
  rw [hl1_eq]
  ring

private lemma taylorL2Q_mul_hw2_eq (b : List ℤ) (q qn : ℤ) (hw : QVal)
    (hq : 0 < q) (hqn : 0 < qn) (hhw1 : 0 ≤ hw.1) (hhw2 : 0 < hw.2) :
    let uN := q.natAbs * hw.1.natAbs
    let uD := hw.2
    let l2 := taylorL2Int b uN uD
    taylorL2Q (scaleList (q : ℚ) (qn : ℚ) 0 b) (qToRat hw) * (qToRat hw) ^ 2 =
      ((uN : ℚ) ^ 2 * (l2.1 : ℚ)) / ((qn : ℚ) * (uD : ℚ) * (l2.2 : ℚ)) := by
  intro uN uD l2
  have hl2 := taylorL2Int_foldr_eq (b.drop 2) 2 uN uD hhw2
  have hu_eq : (uN : ℚ) / (uD : ℚ) = (q : ℚ) * qToRat hw := by
    have hq_abs : (q.natAbs : ℚ) = (q : ℚ) := by
      rw [← Int.cast_natCast, Int.natCast_natAbs, Int.cast_abs,
        abs_of_nonneg (by exact_mod_cast hq.le)]
    have hw_abs : (hw.1.natAbs : ℚ) = (hw.1 : ℚ) := by
      rw [← Int.cast_natCast, Int.natCast_natAbs, Int.cast_abs,
        abs_of_nonneg (by exact_mod_cast hhw1)]
    simp only [uN, uD, qToRat]
    push_cast
    rw [hq_abs, hw_abs]
    ring
  rw [taylorL2Q_def]
  rw [scaleList_drop, zero_add, taylorL2Q_foldl_eq_sum, zero_add]
  have hlen : (scaleList (q : ℚ) (qn : ℚ) 2 (b.drop 2)).length = (b.drop 2).length :=
    scaleList_length _ _ _ _
  have hsum_eq :
      (∑ i : Fin (scaleList (q : ℚ) (qn : ℚ) 2 (b.drop 2)).length,
        ((2 + i.val : ℕ) : ℚ) * (((2 + i.val : ℕ) : ℚ) - 1) *
          |(scaleList (q : ℚ) (qn : ℚ) 2 (b.drop 2))[i.val]| *
            (qToRat hw) ^ (2 + i.val - 2)) * (qToRat hw) ^ 2 =
      (1 / (qn : ℚ)) * ∑ i : Fin (b.drop 2).length,
        ((2 + i.val : ℕ) : ℚ) * (((2 + i.val : ℕ) : ℚ) - 1) *
          |((b.drop 2)[i.val] : ℚ)| * ((q : ℚ) * qToRat hw) ^ (i.val + 2) := by
    rw [Finset.sum_mul, Finset.mul_sum]
    rw [← Fin.sum_congr' (fun i : Fin (b.drop 2).length ↦
      (1 / (qn : ℚ)) * (((2 + i.val : ℕ) : ℚ) * (((2 + i.val : ℕ) : ℚ) - 1) *
        |((b.drop 2)[i.val] : ℚ)| * ((q : ℚ) * qToRat hw) ^ (i.val + 2))) hlen]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    simp only [Fin.val_cast]
    have hget : (scaleList (q : ℚ) (qn : ℚ) 2 (b.drop 2))[i.val] =
        (((b.drop 2)[i.val]'(by omega) : ℚ) * (q : ℚ) ^ (2 + i.val) / (qn : ℚ)) := by
      have h1 := scaleList_getD (q : ℚ) (qn : ℚ) 2 i.val (b.drop 2)
      have hL : (scaleList (q : ℚ) (qn : ℚ) 2 (b.drop 2)).getD i.val 0 =
          (scaleList (q : ℚ) (qn : ℚ) 2 (b.drop 2))[i.val] := by
        rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem i.isLt]; rfl
      have hR : (b.drop 2).getD i.val 0 = (b.drop 2)[i.val]'(by omega) := by
        rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (by omega)]; rfl
      rw [← hL, ← hR]
      exact h1
    rw [hget]
    have hq_nn : (0 : ℚ) ≤ (q : ℚ) := by exact_mod_cast hq.le
    have hqn_pos : (0 : ℚ) < (qn : ℚ) := by exact_mod_cast hqn
    rw [abs_div, abs_mul, abs_pow, abs_of_nonneg hq_nn, abs_of_pos hqn_pos,
      show 2 + i.val - 2 = i.val by omega, show 2 + i.val = i.val + 2 by omega, mul_pow]
    rw [show (qToRat hw) ^ (i.val + 2) = (qToRat hw) ^ i.val * (qToRat hw) ^ 2 by rw [pow_add]]
    ring
  rw [hsum_eq, ← hu_eq, ← hl2.2]
  have hl2_eq : ((b.drop 2).zipIdx 2).foldr
      (fun p acc ↦ (p.1.natAbs * p.2 * (p.2 - 1) * acc.2 + uN * acc.1, acc.2 * uD)) (0, 1) =
      l2 := rfl
  rw [hl2_eq]
  ring

private lemma logUpperOkZ_sound {u : QVal} {nzl : ℕ × QVal × QVal}
    (hok : logUpperOkZ u nzl = true) :
    logUpperOk (qToRat u) (nzlToRat nzl) = true := by
  rw [logUpperOkZ_def] at hok; dsimp only at hok
  simp only [Bool.and_eq_true, decide_eq_true_eq] at hok
  rcases hok with ⟨⟨⟨⟨⟨⟨⟨⟨hn, hu1⟩, hu2⟩, hz2⟩, haa⟩, hlo1⟩, hlo2⟩, hle⟩, hpow⟩
  rw [logUpperOk_def]; dsimp only [nzlToRat]; simp only [qToRat_def]
  simp only [Bool.and_eq_true, decide_eq_true_eq]
  have hu_pos : 0 < (u.1 : ℚ) / (u.2 : ℚ) :=
    div_pos (Int.cast_pos.mpr hu1) (Nat.cast_pos.mpr hu2)
  have hlo_pos : 0 < (nzl.2.2.1 : ℚ) / (nzl.2.2.2 : ℚ) :=
    div_pos (Int.cast_pos.mpr hlo1) (Nat.cast_pos.mpr hlo2)
  have hz_abs : |((nzl.2.1.1 : ℚ) / (nzl.2.1.2 : ℚ))| ≤ 1 := by
    have hz2Q : (0 : ℚ) < (nzl.2.1.2 : ℚ) := Nat.cast_pos.mpr hz2
    rw [abs_div, abs_of_pos hz2Q, div_le_one hz2Q, ← Int.cast_abs]
    have haa' : |nzl.2.1.1| ≤ (nzl.2.1.2 : ℤ) := by
      simpa [Int.natAbs_abs] using haa
    exact_mod_cast haa'
  have hlo_le : (nzl.2.2.1 : ℚ) / (nzl.2.2.2 : ℚ) ≤
      expLo10 ((nzl.2.1.1 : ℚ) / (nzl.2.1.2 : ℚ)) := by
    rw [expLo10_def, taylorExp10_def]
    have hbQ : (0 : ℚ) < (nzl.2.1.2 : ℚ) := Nat.cast_pos.mpr hz2
    have hlo2Q : (0 : ℚ) < (nzl.2.2.2 : ℚ) := Nat.cast_pos.mpr hlo2
    rw [div_le_iff₀ hlo2Q]
    have hleQ : (nzl.2.2.1 : ℚ) * (36288000 * (nzl.2.1.2 : ℚ) ^ 10) ≤
        (nzl.2.2.2 : ℚ) * (
          36288000 * (nzl.2.1.2 : ℚ) ^ 10 + 36288000 * (nzl.2.1.1 : ℚ) * (nzl.2.1.2 : ℚ) ^ 9 +
          18144000 * (nzl.2.1.1 : ℚ) ^ 2 * (nzl.2.1.2 : ℚ) ^ 8 +
          6048000 * (nzl.2.1.1 : ℚ) ^ 3 * (nzl.2.1.2 : ℚ) ^ 7 +
          1512000 * (nzl.2.1.1 : ℚ) ^ 4 * (nzl.2.1.2 : ℚ) ^ 6 +
          302400 * (nzl.2.1.1 : ℚ) ^ 5 * (nzl.2.1.2 : ℚ) ^ 5 +
          50400 * (nzl.2.1.1 : ℚ) ^ 6 * (nzl.2.1.2 : ℚ) ^ 4 +
          7200 * (nzl.2.1.1 : ℚ) ^ 7 * (nzl.2.1.2 : ℚ) ^ 3 +
          900 * (nzl.2.1.1 : ℚ) ^ 8 * (nzl.2.1.2 : ℚ) ^ 2 +
          100 * (nzl.2.1.1 : ℚ) ^ 9 * (nzl.2.1.2 : ℚ) -
          11 * |(nzl.2.1.1 : ℚ)| ^ 10) := by
      have hle' := (Int.cast_le (R := ℚ)).mpr hle
      push_cast at hle'
      ring_nf at hle' ⊢
      linarith
    have hid :
        (36288000 * (nzl.2.1.2 : ℚ) ^ 10) *
          (1 + (nzl.2.1.1 : ℚ) / (nzl.2.1.2 : ℚ) +
            ((nzl.2.1.1 : ℚ) / (nzl.2.1.2 : ℚ)) ^ 2 / 2 +
            ((nzl.2.1.1 : ℚ) / (nzl.2.1.2 : ℚ)) ^ 3 / 6 +
            ((nzl.2.1.1 : ℚ) / (nzl.2.1.2 : ℚ)) ^ 4 / 24 +
            ((nzl.2.1.1 : ℚ) / (nzl.2.1.2 : ℚ)) ^ 5 / 120 +
            ((nzl.2.1.1 : ℚ) / (nzl.2.1.2 : ℚ)) ^ 6 / 720 +
            ((nzl.2.1.1 : ℚ) / (nzl.2.1.2 : ℚ)) ^ 7 / 5040 +
            ((nzl.2.1.1 : ℚ) / (nzl.2.1.2 : ℚ)) ^ 8 / 40320 +
            ((nzl.2.1.1 : ℚ) / (nzl.2.1.2 : ℚ)) ^ 9 / 362880 -
            |(nzl.2.1.1 : ℚ) / (nzl.2.1.2 : ℚ)| ^ 10 * (11 / (3628800 * 10 : ℚ))) =
        36288000 * (nzl.2.1.2 : ℚ) ^ 10 + 36288000 * (nzl.2.1.1 : ℚ) * (nzl.2.1.2 : ℚ) ^ 9 +
        18144000 * (nzl.2.1.1 : ℚ) ^ 2 * (nzl.2.1.2 : ℚ) ^ 8 +
        6048000 * (nzl.2.1.1 : ℚ) ^ 3 * (nzl.2.1.2 : ℚ) ^ 7 +
        1512000 * (nzl.2.1.1 : ℚ) ^ 4 * (nzl.2.1.2 : ℚ) ^ 6 +
        302400 * (nzl.2.1.1 : ℚ) ^ 5 * (nzl.2.1.2 : ℚ) ^ 5 +
        50400 * (nzl.2.1.1 : ℚ) ^ 6 * (nzl.2.1.2 : ℚ) ^ 4 +
        7200 * (nzl.2.1.1 : ℚ) ^ 7 * (nzl.2.1.2 : ℚ) ^ 3 +
        900 * (nzl.2.1.1 : ℚ) ^ 8 * (nzl.2.1.2 : ℚ) ^ 2 +
        100 * (nzl.2.1.1 : ℚ) ^ 9 * (nzl.2.1.2 : ℚ) -
        11 * |(nzl.2.1.1 : ℚ)| ^ 10 := by
      rw [abs_div, abs_of_pos hbQ]
      field_simp
      ring
    have hb10 : (0 : ℚ) < 36288000 * (nzl.2.1.2 : ℚ) ^ 10 := by positivity
    rw [← hid] at hleQ
    have hle'' :
        (nzl.2.2.1 : ℚ) * (36288000 * (nzl.2.1.2 : ℚ) ^ 10) ≤
        (1 + (nzl.2.1.1 : ℚ) / (nzl.2.1.2 : ℚ) +
            ((nzl.2.1.1 : ℚ) / (nzl.2.1.2 : ℚ)) ^ 2 / 2 +
            ((nzl.2.1.1 : ℚ) / (nzl.2.1.2 : ℚ)) ^ 3 / 6 +
            ((nzl.2.1.1 : ℚ) / (nzl.2.1.2 : ℚ)) ^ 4 / 24 +
            ((nzl.2.1.1 : ℚ) / (nzl.2.1.2 : ℚ)) ^ 5 / 120 +
            ((nzl.2.1.1 : ℚ) / (nzl.2.1.2 : ℚ)) ^ 6 / 720 +
            ((nzl.2.1.1 : ℚ) / (nzl.2.1.2 : ℚ)) ^ 7 / 5040 +
            ((nzl.2.1.1 : ℚ) / (nzl.2.1.2 : ℚ)) ^ 8 / 40320 +
            ((nzl.2.1.1 : ℚ) / (nzl.2.1.2 : ℚ)) ^ 9 / 362880 -
            |(nzl.2.1.1 : ℚ) / (nzl.2.1.2 : ℚ)| ^ 10 * (11 / (3628800 * 10 : ℚ))) *
          (nzl.2.2.2 : ℚ) * (36288000 * (nzl.2.1.2 : ℚ) ^ 10) := by
      nlinarith
    exact le_of_mul_le_mul_right hle'' hb10
  have hu_pow : (u.1 : ℚ) / (u.2 : ℚ) ≤ ((nzl.2.2.1 : ℚ) / (nzl.2.2.2 : ℚ)) ^ nzl.1 := by
    have hu2Q : (0 : ℚ) < (u.2 : ℚ) := Nat.cast_pos.mpr hu2
    have hlo2nQ : (0 : ℚ) < ((nzl.2.2.2 : ℚ) ^ nzl.1) := pow_pos (Nat.cast_pos.mpr hlo2) _
    rw [div_pow, div_le_div_iff₀ hu2Q hlo2nQ]
    have hpow' := (Int.cast_le (R := ℚ)).mpr hpow
    push_cast at hpow'
    linarith [hpow']
  exact ⟨⟨⟨⟨⟨hn, hu_pos⟩, hz_abs⟩, hlo_pos⟩, hlo_le⟩, hu_pow⟩

private lemma tailSlopeOkZ_sound {q : List ℤ} {B s : QVal} (hB : 0 < B.2)
    (hok : tailSlopeOkZ (shiftPolyIntAux q B.1 (B.2 : ℤ)).1 (B.2 : ℤ) s = true) :
    tailSlopeOk (shiftPolyQ q (qToRat B)) (qToRat s) = true := by
  have hsh := shiftPolyQ_eq_scaleList q B.1 (B.2 : ℤ) (Int.natCast_pos.mpr hB).ne'
  rcases hsh with ⟨_, hqn_pos, hsh_eq⟩
  have hqn : 0 < (shiftPolyIntAux q B.1 (B.2 : ℤ)).2 := hqn_pos (Int.natCast_pos.mpr hB)
  set sh := shiftPolyIntAux q B.1 (B.2 : ℤ)
  rw [tailSlopeOkZ_def] at hok; dsimp only at hok
  simp only [Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true] at hok
  rcases hok with ⟨⟨⟨hs2, hlen_pos⟩, hall_pos⟩, hslopes⟩
  rw [tailSlopeOk_def]; dsimp only
  simp only [Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true, gt_iff_lt]
  have hsh_rw : shiftPolyQ q (qToRat B) = scaleList (B.2 : ℚ) (sh.2 : ℚ) 0 sh.1 := hsh_eq
  rw [hsh_rw, scaleList_length]
  have hBQ : (0 : ℚ) < (B.2 : ℚ) := Nat.cast_pos.mpr hB
  have hqnQ : (0 : ℚ) < (sh.2 : ℚ) := Int.cast_pos.mpr hqn
  have hsQ : (0 : ℚ) < (s.2 : ℚ) := Nat.cast_pos.mpr hs2
  refine ⟨⟨hlen_pos, ?_⟩, ?_⟩
  · intro bi hbi
    rw [List.mem_iff_getElem] at hbi
    obtain ⟨i, hi, rfl⟩ := hbi
    have hget : (scaleList (B.2 : ℚ) (sh.2 : ℚ) 0 sh.1)[i] =
        ((sh.1[i]'(by simpa [scaleList_length] using hi) : ℚ) * (B.2 : ℚ) ^ i / (sh.2 : ℚ)) := by
      have h1 := scaleList_getD (B.2 : ℚ) (sh.2 : ℚ) 0 i sh.1
      have hL : (scaleList (B.2 : ℚ) (sh.2 : ℚ) 0 sh.1).getD i 0 =
          (scaleList (B.2 : ℚ) (sh.2 : ℚ) 0 sh.1)[i] := by
        rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hi]; rfl
      have hR : sh.1.getD i 0 = sh.1[i]'(by simpa [scaleList_length] using hi) := by
        rw [List.getD_eq_getElem?_getD,
          List.getElem?_eq_getElem (by simpa [scaleList_length] using hi)]; rfl
      rw [← hL, ← hR]
      simpa using h1
    rw [hget]
    have hbi_pos : (0 : ℚ) < (sh.1[i]'(by simpa [scaleList_length] using hi) : ℚ) := by
      exact_mod_cast hall_pos _ (List.getElem_mem _)
    positivity
  · intro p hp
    rw [List.mem_iff_getElem] at hp
    obtain ⟨i, hi, hp_eq⟩ := hp
    rw [List.length_zipIdx, scaleList_length] at hi
    simp only [List.getElem_zipIdx, zero_add] at hp_eq
    subst hp_eq
    have hmem_z : (sh.1[i], i) ∈ sh.1.zipIdx 0 := by
      rw [List.mem_iff_getElem]
      exact ⟨i, by rw [List.length_zipIdx]; exact hi, by simp [List.getElem_zipIdx]⟩
    have hsi := hslopes _ hmem_z
    dsimp only at hsi
    have hsiQ : (0 : ℚ) ≤ (s.1 : ℚ) * (sh.1[i] : ℚ) -
        ((i : ℚ) + 1) * (s.2 : ℚ) * (B.2 : ℚ) * (sh.1.getD (i + 1) 0 : ℚ) := by
      exact_mod_cast hsi
    have hb0 : (scaleList (B.2 : ℚ) (sh.2 : ℚ) 0 sh.1)[i]'(by rw [scaleList_length]; exact hi) =
        ((sh.1[i] : ℚ) * (B.2 : ℚ) ^ i / (sh.2 : ℚ)) := by
      have h1 := scaleList_getD (B.2 : ℚ) (sh.2 : ℚ) 0 i sh.1
      have hL : (scaleList (B.2 : ℚ) (sh.2 : ℚ) 0 sh.1).getD i 0 =
          (scaleList (B.2 : ℚ) (sh.2 : ℚ) 0 sh.1)[i]'(by rw [scaleList_length]; exact hi) := by
        rw [List.getD_eq_getElem?_getD,
          List.getElem?_eq_getElem (by rw [scaleList_length]; exact hi)]; rfl
      have hR : sh.1.getD i 0 = sh.1[i] := by
        rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hi]; rfl
      rw [← hL, ← hR]
      simpa using h1
    have hb1 : (scaleList (B.2 : ℚ) (sh.2 : ℚ) 0 sh.1).getD (i + 1) 0 =
        ((sh.1.getD (i + 1) 0 : ℚ) * (B.2 : ℚ) ^ (i + 1) / (sh.2 : ℚ)) := by
      simpa using scaleList_getD (B.2 : ℚ) (sh.2 : ℚ) 0 (i + 1) sh.1
    rw [hb0, hb1]
    have hgoal :
        qToRat s * ((sh.1[i] : ℚ) * (B.2 : ℚ) ^ i / (sh.2 : ℚ)) -
          ((i : ℚ) + 1) * ((sh.1.getD (i + 1) 0 : ℚ) * (B.2 : ℚ) ^ (i + 1) / (sh.2 : ℚ)) =
        ((B.2 : ℚ) ^ i / ((s.2 : ℚ) * (sh.2 : ℚ))) *
          ((s.1 : ℚ) * (sh.1[i] : ℚ) -
            ((i : ℚ) + 1) * (s.2 : ℚ) * (B.2 : ℚ) * (sh.1.getD (i + 1) 0 : ℚ)) := by
      simp only [qToRat]
      rw [pow_succ]
      field_simp
    rw [hgoal]
    positivity

private lemma foldl_and_first {α β γ δ : Type _} (l : List α)
    (step : Bool × β × γ × δ → α → Bool × β × γ × δ)
    (hstep : ∀ acc x, ∃ g, (step acc x).1 = (acc.1 && g))
    (b0 : Bool) (b1 : β) (b2 : γ) (b3 : δ)
    (h : (l.foldl step (b0, b1, b2, b3)).1 = true) : b0 = true := by
  induction l generalizing b0 b1 b2 b3 with
  | nil => exact h
  | cons a as ih =>
    simp only [List.foldl_cons] at h
    rcases hstep_eq : step (b0, b1, b2, b3) a with ⟨b', b1', b2', b3'⟩
    rw [hstep_eq] at h
    have hb' := ih b' b1' b2' b3' h
    obtain ⟨g, hg⟩ := hstep (b0, b1, b2, b3) a
    rw [hstep_eq] at hg
    have h_eq : b' = (b0 && g) := hg
    rw [h_eq, Bool.and_eq_true] at hb'
    exact hb'.1

private lemma intervalAggZ_eq_q (polys : List (List ℤ)) (weights : List QVal)
    (logs : List (ℕ × QVal × QVal)) (x0 hw : QVal)
    (hx0 : 0 < x0.2) (hhw1 : 0 ≤ hw.1) (hhw2 : 0 < hw.2)
    (hws : ∀ w ∈ weights, 0 < w.2) :
    let aggZ := intervalAggZ polys weights logs x0 hw
    let aggQ := intervalAggregate polys (weights.map qToRat) (logs.map nzlToRat)
      (qToRat x0) (qToRat hw)
    0 < aggZ.2.1.2 ∧ 0 < aggZ.2.2.1.2 ∧ 0 < aggZ.2.2.2.2 ∧
    (aggZ.1 = true →
      aggQ.1 = true ∧
      qToRat aggZ.2.1 = aggQ.2.1 ∧
      qToRat aggZ.2.2.1 = aggQ.2.2.1 ∧
      qToRat aggZ.2.2.2 = aggQ.2.2.2) := by
  let uN := x0.2 * hw.1.natAbs
  let uD := hw.2
  let stepZ : Bool × QVal × QVal × QVal →
      (List ℤ × QVal) × (ℕ × QVal × QVal) → Bool × QVal × QVal × QVal := fun acc item ↦
    let q := item.1.1; let w := item.1.2; let nzl := item.2
    let sh := shiftPolyIntAux q x0.1 (x0.2 : ℤ)
    let qn := sh.2.natAbs
    let ev0Z := sh.1.getD 0 0
    let dev0Z := sh.1.getD 1 0
    let l1 := taylorL1Int sh.1 uN uD
    let absEv0N := (ev0Z.natAbs : ℤ)
    let hwL1N := (uN : ℤ) * (l1.1 : ℤ)
    let pMinN := absEv0N * (l1.2 : ℤ) - hwL1N
    let pMinD := qn * l1.2
    if 0 < pMinN then
      let l2 := taylorL2Int sh.1 uN uD
      let ok := logUpperOkZ (absEv0N, qn) nzl
      let slopeTerm := qDivN (dev0Z * (x0.2 : ℤ), 1) (ev0Z, 1)
      let errNum : ℤ := ((uN * uN * l2.1 * l1.2 : ℕ) : ℤ)
      let errDen : ℕ := 2 * pMinN.natAbs * uD * l2.2
      (acc.1 && ok,
       qAddN acc.2.1 (qMulN w (nzl.2.1.1 * (nzl.1 : ℤ), nzl.2.1.2)),
       qAddN acc.2.2.1 (qMulN w slopeTerm),
       qAddN acc.2.2.2 (qMulN w (qNorm errNum errDen)))
    else
      let ok := logUpperOkZ (absEv0N * (l1.2 : ℤ) + hwL1N, pMinD) nzl
      (acc.1 && ok,
       qAddN acc.2.1 (qMulN w (nzl.2.1.1 * (nzl.1 : ℤ), nzl.2.1.2)),
       acc.2.2.1,
       acc.2.2.2)
  have hstepZ : ∀ acc item, ∃ g, (stepZ acc item).1 = (acc.1 && g) := by
    intro acc item
    dsimp only [stepZ]
    split_ifs <;> exact ⟨_, rfl⟩
  let stepQ : Bool × ℚ × ℚ × ℚ → (List ℤ × ℚ) × (ℕ × ℚ × ℚ) → Bool × ℚ × ℚ × ℚ :=
    fun acc item ↦
      let q := item.1.1; let w := item.1.2; let nzl := item.2
      let sh := shiftPolyQ q (qToRat x0)
      let ev0 := sh.getD 0 0
      let dev0 := sh.getD 1 0
      let l1 := taylorL1Q sh (qToRat hw)
      let pMin := |ev0| - (qToRat hw) * l1
      if 0 < pMin then
        let l2 := taylorL2Q sh (qToRat hw)
        let ok := logUpperOk |ev0| nzl
        (acc.1 && ok,
         acc.2.1 + w * ((nzl.1 : ℚ) * nzl.2.1),
         acc.2.2.1 + w * (dev0 / ev0),
         acc.2.2.2 + w * (l2 / (2 * pMin)) * (qToRat hw) ^ 2)
      else
        let ok := logUpperOk (|ev0| + (qToRat hw) * l1) nzl
        (acc.1 && ok,
         acc.2.1 + w * ((nzl.1 : ℚ) * nzl.2.1),
         acc.2.2.1,
         acc.2.2.2)
  have aux : ∀ (ps : List (List ℤ)) (ws : List QVal) (ls : List (ℕ × QVal × QVal))
      (hws' : ∀ w ∈ ws, 0 < w.2)
      (accB : Bool) (accL accS accE : QVal)
      (hL2 : 0 < accL.2) (hS2 : 0 < accS.2) (hE2 : 0 < accE.2),
      let resZ := ((ps.zip ws).zip ls).foldl stepZ (accB, accL, accS, accE)
      let resQ := ((ps.zip (ws.map qToRat)).zip (ls.map nzlToRat)).foldl stepQ
        (accB, qToRat accL, qToRat accS, qToRat accE)
      0 < resZ.2.1.2 ∧ 0 < resZ.2.2.1.2 ∧ 0 < resZ.2.2.2.2 ∧
      (resZ.1 = true →
        resQ.1 = true ∧
        qToRat resZ.2.1 = resQ.2.1 ∧
        qToRat resZ.2.2.1 = resQ.2.2.1 ∧
        qToRat resZ.2.2.2 = resQ.2.2.2) := by
    intro ps
    induction ps with
    | nil =>
      intro ws ls _ accB accL accS accE hL2 hS2 hE2
      simp [hL2, hS2, hE2]
    | cons q qt ih =>
      intro ws ls hws' accB accL accS accE hL2 hS2 hE2
      cases ws with
      | nil => simp [hL2, hS2, hE2]
      | cons w wt =>
        cases ls with
        | nil => simp [hL2, hS2, hE2]
        | cons nzl lt =>
          change let resZ := (((qt.zip wt).zip lt).foldl stepZ (stepZ (accB, accL, accS, accE)
              ((q, w), nzl)));
            let resQ := (((qt.zip (wt.map qToRat)).zip (lt.map nzlToRat)).foldl stepQ
              (stepQ (accB, qToRat accL, qToRat accS, qToRat accE)
                ((q, qToRat w), nzlToRat nzl)));
            0 < resZ.2.1.2 ∧ 0 < resZ.2.2.1.2 ∧ 0 < resZ.2.2.2.2 ∧
            (resZ.1 = true → resQ.1 = true ∧ qToRat resZ.2.1 = resQ.2.1 ∧
              qToRat resZ.2.2.1 = resQ.2.2.1 ∧ qToRat resZ.2.2.2 = resQ.2.2.2)
          have hw2 : 0 < w.2 := hws' w List.mem_cons_self
          have hwt2 : ∀ w' ∈ wt, 0 < w'.2 := fun w' hw' ↦ hws' w' (List.mem_cons_of_mem _ hw')
          have hsh := shiftPolyQ_eq_scaleList q x0.1 (x0.2 : ℤ) (Int.natCast_pos.mpr hx0).ne'
          rcases hsh with ⟨_, hqn_pos, hsh_eq⟩
          have hqn : 0 < (shiftPolyIntAux q x0.1 (x0.2 : ℤ)).2 :=
            hqn_pos (Int.natCast_pos.mpr hx0)
          set shI := shiftPolyIntAux q x0.1 (x0.2 : ℤ)
          set qn := shI.2.natAbs
          have hqn_eq : (qn : ℤ) = shI.2 := Int.natAbs_of_nonneg hqn.le
          have hqn_posN : 0 < qn := by omega
          have hqn_q : (qn : ℚ) = (shI.2 : ℚ) := by exact_mod_cast hqn_eq
          have hsh_eq'' : shiftPolyQ q (qToRat x0) =
              scaleList (x0.2 : ℚ) (shI.2 : ℚ) 0 shI.1 := by
            simpa [qToRat] using hsh_eq
          have hev0_eq : (shiftPolyQ q (qToRat x0)).getD 0 0 =
              ((shI.1.getD 0 0 : ℚ) / (qn : ℚ)) := by
            rw [hsh_eq'', scaleList_getD]
            simp [hqn_q]
          have hdev0_eq : (shiftPolyQ q (qToRat x0)).getD 1 0 =
              ((shI.1.getD 1 0 : ℚ) * (x0.2 : ℚ) / (qn : ℚ)) := by
            rw [hsh_eq'', scaleList_getD]
            simp [hqn_q]
          have hhwl1 := hw_mul_taylorL1Q_eq shI.1 (x0.2 : ℤ) shI.2 hw
            (Int.natCast_pos.mpr hx0) hqn hhw1 hhw2
          dsimp only at hhwl1
          have hsh_eq''' : shiftPolyQ q (qToRat x0) =
              scaleList ((x0.2 : ℤ) : ℚ) (shI.2 : ℚ) 0 shI.1 := hsh_eq''
          rw [← hsh_eq'''] at hhwl1
          set l1 := taylorL1Int shI.1 uN uD
          have hl1_pos : 0 < l1.2 :=
            (taylorL1Int_foldr_eq (shI.1.drop 1) uN uD hhw2).1
          have hhwl1' : qToRat hw * taylorL1Q (shiftPolyQ q (qToRat x0)) (qToRat hw) =
              ((uN : ℚ) * (l1.1 : ℚ)) / ((qn : ℚ) * (l1.2 : ℚ)) := by
            rw [hhwl1]
            have h1 : (x0.2 : ℤ).natAbs = x0.2 := Int.natAbs_natCast x0.2
            have h2 : (shI.2 : ℚ) = (qn : ℚ) := by exact_mod_cast hqn_eq.symm
            simp only [l1, uN, uD, taylorL1Int_def, h1, h2]
          set pMinN := (shI.1.getD 0 0).natAbs * (l1.2 : ℤ) - (uN : ℤ) * (l1.1 : ℤ)
          have hpMinD_pos : 0 < qn * l1.2 := Nat.mul_pos hqn_posN hl1_pos
          have habs_int0 : |(shI.1.getD 0 0 : ℚ)| = ((shI.1.getD 0 0).natAbs : ℚ) := by
            rw [← Int.cast_natCast, Int.natCast_natAbs, Int.cast_abs]
          have hpMin_eq : |((shiftPolyQ q (qToRat x0)).getD 0 0)| -
              qToRat hw * taylorL1Q (shiftPolyQ q (qToRat x0)) (qToRat hw) =
              (pMinN : ℚ) / ((qn * l1.2 : ℕ) : ℚ) := by
            rw [hev0_eq, hhwl1', abs_div]
            have hqnQ : (0 : ℚ) < (qn : ℚ) := Nat.cast_pos.mpr hqn_posN
            have hl1Q : (0 : ℚ) < (l1.2 : ℚ) := Nat.cast_pos.mpr hl1_pos
            rw [abs_of_pos hqnQ, habs_int0]
            dsimp only [pMinN]
            push_cast
            field_simp
            rw [habs_int0]
            ring
          have hp_pos_iff : 0 < pMinN ↔
              0 < |((shiftPolyQ q (qToRat x0)).getD 0 0)| -
                qToRat hw * taylorL1Q (shiftPolyQ q (qToRat x0)) (qToRat hw) := by
            rw [hpMin_eq, div_pos_iff_of_pos_right (Nat.cast_pos.mpr hpMinD_pos)]
            exact_mod_cast Iff.rfl
          have habs_ev0_eq : |(shiftPolyQ q (qToRat x0)).getD 0 0| =
              qToRat (((shI.1.getD 0 0).natAbs : ℤ), qn) := by
            have hqn_abs : |(qn : ℚ)| = (qn : ℚ) := abs_of_pos (Nat.cast_pos.mpr hqn_posN)
            rw [hev0_eq, abs_div, hqn_abs, habs_int0]
            rfl
          by_cases hp : 0 < pMinN
          · have hpQ : 0 < |((shiftPolyQ q (qToRat x0)).getD 0 0)| -
                qToRat hw * taylorL1Q (shiftPolyQ q (qToRat x0)) (qToRat hw) :=
              hp_pos_iff.mp hp
            have hstepZ_if : stepZ (accB, accL, accS, accE) ((q, w), nzl) =
                (accB && logUpperOkZ (((shI.1.getD 0 0).natAbs : ℤ), qn) nzl,
                 qAddN accL (qMulN w (nzl.2.1.1 * (nzl.1 : ℤ), nzl.2.1.2)),
                 qAddN accS (qMulN w (qDivN (shI.1.getD 1 0 * (x0.2 : ℤ), 1)
                   (shI.1.getD 0 0, 1))),
                 qAddN accE (qMulN w (qNorm ((uN * uN *
                   (taylorL2Int shI.1 uN uD).1 * l1.2 : ℕ) : ℤ)
                   (2 * pMinN.natAbs * uD * (taylorL2Int shI.1 uN uD).2)))) := by
              dsimp only [stepZ]
              split_ifs with hcond
              · rfl
              · exact absurd hp hcond
            have hstepQ_if : stepQ (accB, qToRat accL, qToRat accS, qToRat accE)
                  ((q, qToRat w), nzlToRat nzl) =
                (accB && logUpperOk |((shiftPolyQ q (qToRat x0)).getD 0 0)| (nzlToRat nzl),
                 qToRat accL + qToRat w * ((nzlToRat nzl).1 * (nzlToRat nzl).2.1),
                 qToRat accS + qToRat w * ((shiftPolyQ q (qToRat x0)).getD 1 0 /
                   (shiftPolyQ q (qToRat x0)).getD 0 0),
                 qToRat accE + qToRat w * (taylorL2Q (shiftPolyQ q (qToRat x0)) (qToRat hw) /
                   (2 * (|(shiftPolyQ q (qToRat x0)).getD 0 0| -
                     qToRat hw * taylorL1Q (shiftPolyQ q (qToRat x0)) (qToRat hw)))) *
                   (qToRat hw) ^ 2) := by
              dsimp only [stepQ]
              split_ifs
              rfl
            rw [hstepZ_if, hstepQ_if]
            set okZ := logUpperOkZ (((shI.1.getD 0 0).natAbs : ℤ), qn) nzl
            set l2 := taylorL2Int shI.1 uN uD
            have hl2_pos : 0 < l2.2 := (taylorL2Int_foldr_eq (shI.1.drop 2) 2 uN uD hhw2).1
            set newL := qAddN accL (qMulN w (nzl.2.1.1 * (nzl.1 : ℤ), nzl.2.1.2))
            set newS := qAddN accS (qMulN w (qDivN (shI.1.getD 1 0 * (x0.2 : ℤ), 1)
              (shI.1.getD 0 0, 1)))
            set newE := qAddN accE (qMulN w (qNorm ((uN * uN *
              l2.1 * l1.2 : ℕ) : ℤ) (2 * pMinN.natAbs * uD * l2.2)))
            have hnewL2 : 0 < newL.2 := qAddN_pos hL2 qMulN_pos
            have hnewS2 : 0 < newS.2 := qAddN_pos hS2 qMulN_pos
            have hnewE2 : 0 < newE.2 := qAddN_pos hE2 qMulN_pos
            have hstep := ih wt lt hwt2 (accB && okZ) newL newS newE hnewL2 hnewS2 hnewE2
            refine ⟨hstep.1, hstep.2.1, hstep.2.2.1, fun hresZ ↦ ?_⟩
            have hres_all := hstep.2.2.2 hresZ
            have hboth : accB = true ∧ okZ = true :=
              Bool.and_eq_true _ _ |>.mp (foldl_and_first ((qt.zip wt).zip lt) stepZ hstepZ
                (accB && okZ) newL newS newE hresZ)
            have hokQ : logUpperOk |((shiftPolyQ q (qToRat x0)).getD 0 0)| (nzlToRat nzl) =
                true := by
              rw [habs_ev0_eq]
              exact logUpperOkZ_sound hboth.2
            have hz2 : 0 < nzl.2.1.2 := by
              have h := hboth.2
              dsimp only [okZ] at h; rw [logUpperOkZ_def] at h; dsimp only at h
              simp only [Bool.and_eq_true, decide_eq_true_eq] at h
              exact h.1.1.1.1.1.2
            have hev0_ne : shI.1.getD 0 0 ≠ 0 := by
              intro h0
              have h0' : (shI.1.getD 0 0).natAbs = 0 := by rw [h0]; rfl
              dsimp only [pMinN] at hp
              rw [h0'] at hp
              have : (0 : ℤ) ≤ (uN : ℤ) * (l1.1 : ℤ) := by positivity
              omega
            have hL_eq : qToRat newL =
                qToRat accL + qToRat w * ((nzlToRat nzl).1 * (nzlToRat nzl).2.1) := by
              have hl2' : 0 < (nzl.2.1.1 * (nzl.1 : ℤ), nzl.2.1.2).2 := hz2
              dsimp only [newL]
              rw [qToRat_qAddN hL2 qMulN_pos, qToRat_qMulN hw2 hl2']
              simp only [nzlToRat, qToRat]
              push_cast
              ring
            have hS_eq : qToRat newS =
                qToRat accS + qToRat w * ((shiftPolyQ q (qToRat x0)).getD 1 0 /
                  (shiftPolyQ q (qToRat x0)).getD 0 0) := by
              dsimp only [newS]
              rw [qToRat_qAddN hS2 qMulN_pos, qToRat_qMulN hw2 qDivN_pos,
                qToRat_qDivN Nat.zero_lt_one Nat.zero_lt_one hev0_ne, hev0_eq, hdev0_eq]
              simp only [qToRat]
              have hqnQ : (qn : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr hqn_posN.ne'
              push_cast
              field_simp
            have hE_eq : qToRat newE =
                qToRat accE + qToRat w * (taylorL2Q (shiftPolyQ q (qToRat x0)) (qToRat hw) /
                  (2 * (|(shiftPolyQ q (qToRat x0)).getD 0 0| -
                    qToRat hw * taylorL1Q (shiftPolyQ q (qToRat x0)) (qToRat hw)))) *
                  (qToRat hw) ^ 2 := by
              have hl2_eq := taylorL2Q_mul_hw2_eq shI.1 (x0.2 : ℤ) shI.2 hw
                (Int.natCast_pos.mpr hx0) hqn hhw1 hhw2
              dsimp only at hl2_eq
              rw [← hsh_eq'''] at hl2_eq
              have h1 : (x0.2 : ℤ).natAbs = x0.2 := Int.natAbs_natCast x0.2
              have h2 : (shI.2 : ℚ) = (qn : ℚ) := by exact_mod_cast hqn_eq.symm
              have hl2_eq' : taylorL2Q (shiftPolyQ q (qToRat x0)) (qToRat hw) * (qToRat hw) ^ 2 =
                  ((uN : ℚ) ^ 2 * (l2.1 : ℚ)) / ((qn : ℚ) * (uD : ℚ) * (l2.2 : ℚ)) := by
                simpa only [l2, uN, uD, h1, h2] using hl2_eq
              have hden_pos : 0 < 2 * pMinN.natAbs * uD * l2.2 := by
                have hp_nat : 0 < pMinN.natAbs := Int.natAbs_pos.mpr hp.ne'
                positivity
              dsimp only [newE]
              rw [qToRat_qAddN hE2 qMulN_pos, qToRat_qMulN hw2 qNorm_pos,
                qToRat_qNorm hden_pos, hpMin_eq]
              have hp_nat_eq : (pMinN.natAbs : ℚ) = (pMinN : ℚ) := by
                rw [← Int.cast_natCast, Int.natCast_natAbs, Int.cast_abs,
                  abs_of_nonneg (by exact_mod_cast hp.le)]
              have hdiv_rw :
                  taylorL2Q (shiftPolyQ q (qToRat x0)) (qToRat hw) /
                      (2 * ((pMinN : ℚ) / ((qn * l1.2 : ℕ) : ℚ))) * (qToRat hw) ^ 2 =
                  (taylorL2Q (shiftPolyQ q (qToRat x0)) (qToRat hw) * (qToRat hw) ^ 2) /
                      (2 * ((pMinN : ℚ) / ((qn * l1.2 : ℕ) : ℚ))) := by
                ring
              rw [mul_assoc (qToRat w), hdiv_rw, hl2_eq']
              push_cast
              rw [hp_nat_eq]
              have hqnQ : (qn : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr hqn_posN.ne'
              have hl1Q : (l1.2 : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr hl1_pos.ne'
              have hl2Q : (l2.2 : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr hl2_pos.ne'
              have hw2Q : (hw.2 : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr hhw2.ne'
              have hpQ : (pMinN : ℚ) ≠ 0 := Int.cast_ne_zero.mpr hp.ne'
              field_simp
            rw [← hL_eq, ← hS_eq, ← hE_eq, hboth.1, hboth.2, hokQ]
            rw [hboth.1, hboth.2] at hres_all
            simpa only [Bool.true_and] using hres_all
          · have hpQ : ¬ (0 < |((shiftPolyQ q (qToRat x0)).getD 0 0)| -
                qToRat hw * taylorL1Q (shiftPolyQ q (qToRat x0)) (qToRat hw)) := by
              rwa [← hp_pos_iff]
            have hstepZ_if : stepZ (accB, accL, accS, accE) ((q, w), nzl) =
                (accB && logUpperOkZ ((shI.1.getD 0 0).natAbs * (l1.2 : ℤ) +
                  (uN : ℤ) * (l1.1 : ℤ), qn * l1.2) nzl,
                 qAddN accL (qMulN w (nzl.2.1.1 * (nzl.1 : ℤ), nzl.2.1.2)),
                 accS, accE) := by
              dsimp only [stepZ]
              split_ifs with hcond
              · exact absurd hcond hp
              · rfl
            have hstepQ_if : stepQ (accB, qToRat accL, qToRat accS, qToRat accE)
                  ((q, qToRat w), nzlToRat nzl) =
                (accB && logUpperOk (|((shiftPolyQ q (qToRat x0)).getD 0 0)| +
                  qToRat hw * taylorL1Q (shiftPolyQ q (qToRat x0)) (qToRat hw)) (nzlToRat nzl),
                 qToRat accL + qToRat w * ((nzlToRat nzl).1 * (nzlToRat nzl).2.1),
                 qToRat accS, qToRat accE) := by
              dsimp only [stepQ]
              split_ifs
              rfl
            rw [hstepZ_if, hstepQ_if]
            set okZ := logUpperOkZ ((shI.1.getD 0 0).natAbs * (l1.2 : ℤ) +
              (uN : ℤ) * (l1.1 : ℤ), qn * l1.2) nzl
            set newL := qAddN accL (qMulN w (nzl.2.1.1 * (nzl.1 : ℤ), nzl.2.1.2))
            have hnewL2 : 0 < newL.2 := qAddN_pos hL2 qMulN_pos
            have hstep := ih wt lt hwt2 (accB && okZ) newL accS accE hnewL2 hS2 hE2
            refine ⟨hstep.1, hstep.2.1, hstep.2.2.1, fun hresZ ↦ ?_⟩
            have hres_all := hstep.2.2.2 hresZ
            have hboth : accB = true ∧ okZ = true :=
              Bool.and_eq_true _ _ |>.mp (foldl_and_first ((qt.zip wt).zip lt) stepZ hstepZ
                (accB && okZ) newL accS accE hresZ)
            have hsum_abs_eq : |((shiftPolyQ q (qToRat x0)).getD 0 0)| +
                qToRat hw * taylorL1Q (shiftPolyQ q (qToRat x0)) (qToRat hw) =
                qToRat ((shI.1.getD 0 0).natAbs * (l1.2 : ℤ) +
                  (uN : ℤ) * (l1.1 : ℤ), qn * l1.2) := by
              rw [hev0_eq, hhwl1', abs_div]
              have hqnQ : (0 : ℚ) < (qn : ℚ) := Nat.cast_pos.mpr hqn_posN
              have hl1Q : (0 : ℚ) < (l1.2 : ℚ) := Nat.cast_pos.mpr hl1_pos
              rw [abs_of_pos hqnQ, habs_int0]
              simp only [qToRat]
              push_cast
              field_simp
              rw [habs_int0]
              ring
            have hokQ : logUpperOk (|((shiftPolyQ q (qToRat x0)).getD 0 0)| +
                qToRat hw * taylorL1Q (shiftPolyQ q (qToRat x0)) (qToRat hw)) (nzlToRat nzl) =
                true := by
              rw [hsum_abs_eq]
              exact logUpperOkZ_sound hboth.2
            have hz2 : 0 < nzl.2.1.2 := by
              have h := hboth.2
              dsimp only [okZ] at h; rw [logUpperOkZ_def] at h; dsimp only at h
              simp only [Bool.and_eq_true, decide_eq_true_eq] at h
              exact h.1.1.1.1.1.2
            have hL_eq : qToRat newL =
                qToRat accL + qToRat w * ((nzlToRat nzl).1 * (nzlToRat nzl).2.1) := by
              have hl2' : 0 < (nzl.2.1.1 * (nzl.1 : ℤ), nzl.2.1.2).2 := hz2
              dsimp only [newL]
              rw [qToRat_qAddN hL2 qMulN_pos, qToRat_qMulN hw2 hl2']
              simp only [nzlToRat, qToRat]
              push_cast
              ring
            rw [← hL_eq, hboth.1, hboth.2, hokQ]
            rw [hboth.1, hboth.2] at hres_all
            simpa only [Bool.true_and] using hres_all
  have h_res := aux polys weights logs hws true qZero qZero qZero qZero_pos qZero_pos qZero_pos
  change let aggZ := ((polys.zip weights).zip logs).foldl stepZ (true, qZero, qZero, qZero);
    let aggQ := ((polys.zip (weights.map qToRat)).zip (logs.map nzlToRat)).foldl stepQ
      (true, 0, 0, 0);
    0 < aggZ.2.1.2 ∧ 0 < aggZ.2.2.1.2 ∧ 0 < aggZ.2.2.2.2 ∧
      (aggZ.1 = true → aggQ.1 = true ∧ qToRat aggZ.2.1 = aggQ.2.1 ∧
        qToRat aggZ.2.2.1 = aggQ.2.2.1 ∧ qToRat aggZ.2.2.2 = aggQ.2.2.2)
  rwa [qToRat_qZero] at h_res

private lemma partitionCovers_flatten {chunks : List (List CertZ)} {B : QVal}
    (hlink : chunksLinkOk chunks B = true)
    (hch : ∀ ch ∈ chunks, chunkChainOk ch = true ∧
      ch.all (fun ic ↦ qPos ic.u && qPos ic.v) = true) :
    partitionCovers (chunks.flatten.map certZToRat) (qToRat B) = true := by
  have hchain_all : ∀ ch ∈ chunks,
      ch ≠ [] ∧
      (∀ ic ∈ ch, 0 < ic.u.2 ∧ 0 < ic.v.2) ∧
      ∀ p ∈ ch.zip ch.tail, qToRat p.1.v = qToRat p.2.u := by
    intro ch hmem
    obtain ⟨hc, hp⟩ := hch ch hmem
    simp only [List.all_eq_true, Bool.and_eq_true, qPos_iff] at hp
    have hne : ch ≠ [] := by
      intro h0
      subst h0
      rw [chunkChainOk_nil] at hc
      exact absurd hc (by decide)
    refine ⟨hne, hp, fun p hpm ↦ ?_⟩
    cases hch_eq : ch with
    | nil => exact absurd hch_eq hne
    | cons c0 ct =>
      rw [hch_eq] at hc hpm
      rw [chunkChainOk_cons] at hc
      simp only [List.all_eq_true] at hc
      have hzip := hc p hpm
      have hp1 : p.1 ∈ ch := by
        rw [hch_eq]
        exact List.of_mem_zip hpm |>.1
      have hp2 : p.2 ∈ ch := by
        rw [hch_eq]
        exact List.mem_of_mem_tail (List.of_mem_zip hpm).2
      exact (qEq_iff (hp _ hp1).2 (hp _ hp2).1).mp hzip
  have hzip_append : ∀ {α : Type _} (l1 l2 : List α) (h1 : l1 ≠ []) (h2 : l2 ≠ []),
      ∃ a b, l1.getLast? = some a ∧ l2.head? = some b ∧
        (l1 ++ l2).zip (l1 ++ l2).tail = l1.zip l1.tail ++ [(a, b)] ++ l2.zip l2.tail := by
    intro α l1 l2 h1 h2
    induction l1 with
    | nil => exact absurd rfl h1
    | cons x xs ih =>
      cases xs with
      | nil =>
        cases l2 with
        | nil => exact absurd rfl h2
        | cons y ys => exact ⟨x, y, rfl, rfl, by simp⟩
      | cons z zs =>
        obtain ⟨a, b, ha, hb, hrest⟩ := ih (by simp)
        refine ⟨a, b, ?_, hb, ?_⟩
        · simpa using ha
        · simp only [List.cons_append, List.tail_cons, List.zip_cons_cons] at hrest ⊢
          rw [hrest]
  have hflatten_ne : chunks.flatten ≠ [] := by
    cases hcs : chunks with
    | nil => simp [hcs, chunksLinkOk_nil] at hlink
    | cons ch0 cht =>
      obtain ⟨hne0, _, _⟩ := hchain_all ch0 (by rw [hcs]; exact List.mem_cons_self)
      intro h0
      rw [List.flatten_cons, List.append_eq_nil_iff] at h0
      exact hne0 h0.1
  have hhd_lst_flat : ∀ (cs : List (List CertZ)),
      (∀ ch ∈ cs, ch ≠ []) → cs ≠ [] →
      (cs.flatten).head? = cs.head?.bind List.head? ∧
      (cs.flatten).getLast? = cs.getLast?.bind List.getLast? := by
    intro cs hne_cs hcs_ne
    induction cs with
    | nil => exact absurd rfl hcs_ne
    | cons ch0 cht ih =>
      cases cht with
      | nil => simp
      | cons ch1 cht' =>
        obtain ⟨hhd_t, hlst_t⟩ := ih (fun c hc ↦ hne_cs c (List.mem_cons_of_mem _ hc)) (by simp)
        have hne0 := hne_cs ch0 List.mem_cons_self
        have hne1 := hne_cs ch1 (List.mem_cons_of_mem _ List.mem_cons_self)
        have hflat_ne : (ch1 :: cht').flatten ≠ [] := by
          intro h0
          rw [List.flatten_cons, List.append_eq_nil_iff] at h0
          exact hne1 h0.1
        refine ⟨?_, ?_⟩
        · cases ch0 with
          | nil => exact absurd rfl hne0
          | cons a as => simp
        · rw [List.flatten_cons, List.getLast?_append_of_ne_nil _ hflat_ne, hlst_t]
          simp
  have hzip_flat : ∀ (cs : List (List CertZ)),
      (∀ ch ∈ cs, ch ≠ [] ∧ (∀ ic ∈ ch, 0 < ic.u.2 ∧ 0 < ic.v.2) ∧
        ∀ p ∈ ch.zip ch.tail, qToRat p.1.v = qToRat p.2.u) →
      (∀ p ∈ cs.zip cs.tail, match p.1.getLast?, p.2.head? with
        | some c1, some c2 => qEq c1.v c2.u = true
        | _, _ => False) →
      ∀ p ∈ cs.flatten.zip cs.flatten.tail, qToRat p.1.v = qToRat p.2.u := by
    intro cs hcs_ok hlinks
    induction cs with
    | nil => simp
    | cons ch0 cht ih =>
      cases cht with
      | nil =>
        simpa using (hcs_ok ch0 List.mem_cons_self).2.2
      | cons ch1 cht' =>
        have h0 := hcs_ok ch0 List.mem_cons_self
        have h1 := hcs_ok ch1 (List.mem_cons_of_mem _ List.mem_cons_self)
        have hne_t : (ch1 :: cht').flatten ≠ [] := by
          intro hnil
          rw [List.flatten_cons, List.append_eq_nil_iff] at hnil
          exact h1.1 hnil.1
        obtain ⟨a, b, ha, hb, hzip_eq⟩ := hzip_append ch0 (ch1 :: cht').flatten h0.1 hne_t
        intro p hp
        rw [List.flatten_cons, hzip_eq] at hp
        simp only [List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at hp
        rcases hp with (hp0 | rfl) | hpt
        · exact h0.2.2 p hp0
        · have hlnk0 := hlinks (ch0, ch1) (by simp)
          rw [ha] at hlnk0
          have hb1 : ch1.head? = some b := by
            have hhd1 := (hhd_lst_flat (ch1 :: cht')
              (fun c hc ↦ (hcs_ok c (List.mem_cons_of_mem _ hc)).1) (by simp)).1
            rw [hhd1] at hb
            simpa using hb
          rw [hb1] at hlnk0
          have ha_pos := h0.2.1 a (List.mem_of_getLast? ha)
          have hb_pos := h1.2.1 b (List.mem_of_head? hb1)
          exact (qEq_iff ha_pos.2 hb_pos.1).mp hlnk0
        · exact ih (fun c hc ↦ hcs_ok c (List.mem_cons_of_mem _ hc))
            (fun q hq ↦ hlinks q (List.mem_cons_of_mem _ hq)) p hpt
  cases hcs : chunks with
  | nil => simp [hcs, chunksLinkOk_nil] at hlink
  | cons ch0 cht =>
    rw [hcs, chunksLinkOk_cons] at hlink
    have hhd_lst := hhd_lst_flat chunks (fun c hc ↦ (hchain_all c hc).1) (by simp [hcs])
    cases hhd0 : ch0.head? with
    | none => simp [hhd0] at hlink
    | some cFirst =>
      cases hlst0 : (ch0 :: cht).getLast?.bind List.getLast? with
      | none =>
        rw [hhd0, hlst0] at hlink
        simp at hlink
      | some cLast =>
        have hlink' := hlink
        rw [hhd0, hlst0] at hlink'
        simp only [Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq, qPos_iff,
          List.all_eq_true] at hlink'
        rcases hlink' with ⟨⟨⟨⟨⟨hcF0, hcF2⟩, hcL2⟩, hB2⟩, hlast_eq⟩, hlinks⟩
        have hlinks' : ∀ p ∈ chunks.zip chunks.tail, match p.1.getLast?, p.2.head? with
            | some c1, some c2 => qEq c1.v c2.u = true
            | _, _ => False := by
          intro p hp
          rw [hcs] at hp
          have hpm := hlinks p hp
          cases hp1 : p.1.getLast? with
          | none => simp [hp1] at hpm
          | some c1 =>
            cases hp2 : p.2.head? with
            | none => simp [hp1, hp2] at hpm
            | some c2 => simp only [hp1, hp2] at hpm ⊢; exact hpm
        have hzip_ok := hzip_flat chunks hchain_all hlinks'
        have hflat_hd : chunks.flatten.head? = some cFirst := by
          rw [hhd_lst.1, hcs]
          simpa using hhd0
        have hflat_lst : chunks.flatten.getLast? = some cLast := by
          rw [hhd_lst.2, hcs]
          exact hlst0
        cases hfl : chunks.flatten with
        | nil => exact absurd hfl hflatten_ne
        | cons x0 xs =>
          have hx0_eq : x0 = cFirst := by
            rw [hfl] at hflat_hd; simpa using hflat_hd
          subst hx0_eq
          rw [← hcs, hfl, List.map_cons, partitionCovers_cons]
          simp only [Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq, List.all_eq_true]
          refine ⟨⟨?_, ?_⟩, ?_⟩
          · simp [certZToRat, qToRat, hcF0]
          · intro p hp
            have hp' : ∃ p' ∈ (x0 :: xs).zip xs,
                (certZToRat p'.1, certZToRat p'.2) = p := by
              rw [← List.map_cons] at hp
              rw [List.zip_map] at hp
              exact List.mem_map.mp hp
            obtain ⟨⟨a, b⟩, hab, rfl⟩ := hp'
            have hab' : (a, b) ∈ chunks.flatten.zip chunks.flatten.tail := by
              simpa [hfl] using hab
            exact hzip_ok (a, b) hab'
          · have hmap_lst : ((x0 :: xs).map certZToRat).getLast? = some (certZToRat cLast) := by
              rw [List.getLast?_map, ← hfl, hflat_lst]
              rfl
            rw [← List.map_cons, hmap_lst]
            simp only [Option.map_some, Option.some.injEq]
            dsimp only [certZToRat]
            exact (qEq_iff hcL2 hB2).mp hlast_eq

private lemma foldl_tailSlopes_eq_q (ws ss : List QVal)
    (hws : ∀ w ∈ ws, 0 < w.2) (hss : ∀ s ∈ ss, 0 < s.2) :
    let resZ := (ws.zip ss).foldl (fun acc x ↦ qAddN acc (qMulN x.1 x.2)) qZero
    0 < resZ.2 ∧
    qToRat resZ = ((ws.map qToRat).zip (ss.map qToRat)).foldl
      (fun acc x ↦ acc + x.1 * x.2) 0 := by
  have aux : ∀ (ws' ss' : List QVal) (hws' : ∀ w ∈ ws', 0 < w.2)
      (hss' : ∀ s ∈ ss', 0 < s.2) (acc : QVal) (hacc : 0 < acc.2),
      let rZ := (ws'.zip ss').foldl (fun a x ↦ qAddN a (qMulN x.1 x.2)) acc
      0 < rZ.2 ∧ qToRat rZ = ((ws'.map qToRat).zip (ss'.map qToRat)).foldl
        (fun a x ↦ a + x.1 * x.2) (qToRat acc) := by
    intro ws'
    induction ws' with
    | nil => intro ss' _ _ acc hacc; simp [hacc]
    | cons w wt ih =>
      intro ss' hws' hss' acc hacc
      cases ss' with
      | nil => simp [hacc]
      | cons s st =>
        simp only [List.map_cons, List.zip_cons_cons, List.foldl_cons]
        have hw2 := hws' w List.mem_cons_self
        have hs2 := hss' s List.mem_cons_self
        have hnew2 : 0 < (qAddN acc (qMulN w s)).2 := qAddN_pos hacc qMulN_pos
        have hnew_q : qToRat (qAddN acc (qMulN w s)) = qToRat acc + qToRat w * qToRat s := by
          rw [qToRat_qAddN hacc qMulN_pos, qToRat_qMulN hw2 hs2]
        simpa only [hnew_q] using ih st (fun x hx ↦ hws' x (List.mem_cons_of_mem _ hx))
          (fun x hx ↦ hss' x (List.mem_cons_of_mem _ hx)) (qAddN acc (qMulN w s)) hnew2
  simpa [qToRat_qZero] using aux ws ss hws hss qZero qZero_pos

private lemma foldl_tailLogs_eq_q (ws : List QVal) (ls : List (ℕ × QVal × QVal))
    (hws : ∀ w ∈ ws, 0 < w.2) (hls : ∀ l ∈ ls, 0 < l.2.1.2) :
    let resZ := (ws.zip ls).foldl
      (fun acc x ↦ qAddN acc (qMulN x.1 (x.2.2.1.1 * (x.2.1 : ℤ), x.2.2.1.2))) qZero
    0 < resZ.2 ∧
    qToRat resZ = ((ws.map qToRat).zip (ls.map nzlToRat)).foldl
      (fun acc x ↦ acc + x.1 * ((x.2.1 : ℚ) * x.2.2.1)) 0 := by
  have aux : ∀ (ws' : List QVal) (ls' : List (ℕ × QVal × QVal))
      (hws' : ∀ w ∈ ws', 0 < w.2) (hls' : ∀ l ∈ ls', 0 < l.2.1.2)
      (acc : QVal) (hacc : 0 < acc.2),
      let rZ := (ws'.zip ls').foldl
        (fun a x ↦ qAddN a (qMulN x.1 (x.2.2.1.1 * (x.2.1 : ℤ), x.2.2.1.2))) acc
      0 < rZ.2 ∧ qToRat rZ = ((ws'.map qToRat).zip (ls'.map nzlToRat)).foldl
        (fun a x ↦ a + x.1 * ((x.2.1 : ℚ) * x.2.2.1)) (qToRat acc) := by
    intro ws'
    induction ws' with
    | nil => intro ls' _ _ acc hacc; simp [hacc]
    | cons w wt ih =>
      intro ls' hws' hls' acc hacc
      cases ls' with
      | nil => simp [hacc]
      | cons l lt =>
        simp only [List.map_cons, List.zip_cons_cons, List.foldl_cons]
        have hw2 := hws' w List.mem_cons_self
        have hl2 : 0 < (l.2.1.1 * (l.1 : ℤ), l.2.1.2).2 := hls' l List.mem_cons_self
        have hnew2 : 0 < (qAddN acc (qMulN w (l.2.1.1 * (l.1 : ℤ), l.2.1.2))).2 :=
          qAddN_pos hacc qMulN_pos
        have hnew_q : qToRat (qAddN acc (qMulN w (l.2.1.1 * (l.1 : ℤ), l.2.1.2))) =
            qToRat acc + qToRat w * ((l.1 : ℚ) * qToRat l.2.1) := by
          rw [qToRat_qAddN hacc qMulN_pos, qToRat_qMulN hw2 hl2]
          simp only [qToRat]
          push_cast
          ring
        simpa only [nzlToRat, hnew_q] using
          ih lt (fun x hx ↦ hws' x (List.mem_cons_of_mem _ hx))
            (fun x hx ↦ hls' x (List.mem_cons_of_mem _ hx))
            (qAddN acc (qMulN w (l.2.1.1 * (l.1 : ℤ), l.2.1.2))) hnew2
  simpa [qToRat_qZero] using aux ws ls hws hls qZero qZero_pos

end BridgeLemmas

/-- Soundness of the integer-cleared chunked verifier: if the header check, chunk-linking check,
and every chunk's interval check return `true`, then `FlammangAuxFunctionHypothesis` holds. -/
theorem auxCertOkZ_sound {d : ℕ} {m T B : QVal} {polys : List (List ℤ)}
    {weights : List QVal} {tailLogs : List (ℕ × QVal × QVal)} {tailSlopes : List QVal}
    {chunks : List (List CertZ)}
    (hhdr : auxHeaderOkZ d m T B polys weights tailLogs tailSlopes = true)
    (hlink : chunksLinkOk chunks B = true)
    (hchunks : ∀ ch ∈ chunks,
      ch.all (intervalOkZ polys weights m) = true ∧ chunkChainOk ch = true) :
    Polynomial.FlammangAuxFunctionHypothesis d ((qToRat T : ℚ) : ℝ) ((qToRat B : ℚ) : ℝ) := by
  rw [auxHeaderOkZ_def] at hhdr; dsimp only at hhdr
  simp only [Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq, qPos_iff,
    List.all_eq_true] at hhdr
  rcases hhdr with ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨hm2, hT2⟩, hB2⟩, _⟩, hk_pos⟩, hw_len⟩, htl_len⟩, hts_len⟩,
    hw_ok⟩, hpolys⟩, htail_ok⟩, ⟨⟨hslopeB, hmB⟩, hTB⟩⟩
  have hws_pos : ∀ w ∈ weights, 0 < w.2 := fun w hw ↦ (hw_ok w hw).1
  have hts_pos : ∀ s ∈ tailSlopes, 0 < s.2 := fun s hs ↦ by
    rw [List.mem_iff_getElem] at hs
    obtain ⟨i, hi, rfl⟩ := hs
    have hi_zip : i < ((polys.zip tailLogs).zip tailSlopes).length := by
      simp [List.length_zip, htl_len, hts_len]; omega
    have hitem := htail_ok _ (List.getElem_mem hi_zip)
    simp only [List.getElem_zip] at hitem
    rw [tailSlopeOkZ_def] at hitem; dsimp only at hitem
    simp only [Bool.and_eq_true, decide_eq_true_eq] at hitem
    exact hitem.1.1.1.1
  have htl_pos : ∀ l ∈ tailLogs, 0 < l.2.1.2 := fun l hl ↦ by
    rw [List.mem_iff_getElem] at hl
    obtain ⟨i, hi, rfl⟩ := hl
    have hi_zip : i < ((polys.zip tailLogs).zip tailSlopes).length := by
      simp [List.length_zip, htl_len, hts_len]; omega
    have hitem := htail_ok _ (List.getElem_mem hi_zip)
    simp only [List.getElem_zip] at hitem
    rw [logUpperOkZ_def] at hitem; dsimp only at hitem
    simp only [Bool.and_eq_true, decide_eq_true_eq] at hitem
    exact hitem.2.1.1.1.1.1.2
  have hch_cov : ∀ ch ∈ chunks, chunkChainOk ch = true ∧
      ch.all (fun ic ↦ qPos ic.u && qPos ic.v) = true := fun ch hch ↦ by
    obtain ⟨hi, hc⟩ := hchunks ch hch
    refine ⟨hc, ?_⟩
    simp only [List.all_eq_true, Bool.and_eq_true] at hi ⊢
    intro ic hic
    have hi' := hi ic hic
    rw [intervalOkZ_def] at hi'; dsimp only at hi'
    simp only [Bool.and_eq_true] at hi'
    exact ⟨hi'.1.1.1.1.1.1.1.1, hi'.1.1.1.1.1.1.1.2⟩
  have hcov := partitionCovers_flatten hlink hch_cov
  have haux : auxCertOk d (qToRat m) (qToRat T) (qToRat B) polys (weights.map qToRat)
      (tailLogs.map nzlToRat) (tailSlopes.map qToRat)
      (chunks.flatten.map certZToRat) = true := by
    rw [auxCertOk_def]; dsimp only
    simp only [Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq, List.length_map,
      List.all_eq_true]
    refine ⟨⟨⟨⟨⟨⟨⟨⟨⟨hk_pos, hw_len⟩, htl_len⟩, hts_len⟩, ?_⟩, hpolys⟩, ?_⟩, ⟨⟨?_, ?_⟩, ?_⟩⟩,
      hcov⟩, ?_⟩
    · intro w hw
      rw [List.mem_map] at hw
      obtain ⟨w0, hw0, rfl⟩ := hw
      have hw0' := hw_ok w0 hw0
      exact div_nonneg (by exact_mod_cast hw0'.2) (Nat.cast_nonneg w0.2)
    · intro item hitem
      rw [List.mem_iff_getElem] at hitem
      obtain ⟨i, hi, rfl⟩ := hitem
      simp only [List.length_zip, List.length_map] at hi
      have hi_z : i < ((polys.zip tailLogs).zip tailSlopes).length := by
        simp [List.length_zip, htl_len, hts_len]; omega
      have hitem_z := htail_ok _ (List.getElem_mem hi_z)
      simp only [List.getElem_zip] at hitem_z
      have hslope_z := hitem_z.1
      have hlog_z := hitem_z.2
      simp only [List.getElem_zip, List.getElem_map]
      refine ⟨tailSlopeOkZ_sound hB2 hslope_z, ?_⟩
      have hsh := shiftPolyQ_eq_scaleList polys[i] B.1 (B.2 : ℤ) (Int.natCast_pos.mpr hB2).ne'
      rcases hsh with ⟨_, hqn_pos, hsh_eq⟩
      have hqn := hqn_pos (Int.natCast_pos.mpr hB2)
      set shI := shiftPolyIntAux polys[i] B.1 (B.2 : ℤ)
      have hqn_q : (shI.2 : ℚ) = (shI.2.natAbs : ℚ) := by
        rw [← Int.cast_natCast, Int.natCast_natAbs, Int.cast_abs,
          abs_of_pos (Int.cast_pos.mpr hqn)]
      have hsh_eq' : shiftPolyQ polys[i] ((B.1 : ℚ) / (B.2 : ℚ)) =
          scaleList ((B.2 : ℤ) : ℚ) (shI.2 : ℚ) 0 shI.1 := by simpa using hsh_eq
      have hevB_abs : |(shiftPolyQ polys[i] (qToRat B)).getD 0 0| =
          qToRat ((shI.1.getD 0 0).natAbs, shI.2.natAbs) := by
        change |(shiftPolyQ polys[i] ((B.1 : ℚ) / (B.2 : ℚ))).getD 0 0| = _
        rw [hsh_eq', scaleList_getD]
        simp only [add_zero, pow_zero, mul_one, qToRat, abs_div,
          abs_of_pos (Int.cast_pos.mpr hqn)]
        rw [← hqn_q]
        congr 1
        simp [Int.cast_abs]
      rw [hevB_abs]
      exact logUpperOkZ_sound hlog_z
    · have hf := foldl_tailSlopes_eq_q weights tailSlopes hws_pos hts_pos
      rw [← hf.2]
      simpa [qToRat] using (qLe_iff hf.1 Nat.zero_lt_one).mp hslopeB
    · have hf := foldl_tailLogs_eq_q weights tailLogs hws_pos htl_pos
      rw [← hf.2, ← qToRat_qSubN hB2 hf.1]
      exact (qLe_iff hm2 (qSubN_pos hB2 hf.1)).mp hmB
    · have hf := foldl_tailLogs_eq_q weights tailLogs hws_pos htl_pos
      rw [← hf.2, ← qToRat_qSubN hB2 hf.1]
      have hmul_pos : 0 < (qMulN (((d : ℤ) - 1), 1) m).2 := qMulN_pos
      have hadd_pos : 0 < (qAddN (qMulN (((d : ℤ) - 1), 1) m)
          (qSubN B ((weights.zip tailLogs).foldl
            (fun acc wnzl ↦ qAddN acc (qMulN wnzl.1 (wnzl.2.2.1.1 * (wnzl.2.1 : ℤ),
              wnzl.2.2.1.2))) qZero))).2 :=
        qAddN_pos hmul_pos (qSubN_pos hB2 hf.1)
      have hrhs := (qLt_iff hT2 hadd_pos).mp hTB
      rw [qToRat_qAddN hmul_pos (qSubN_pos hB2 hf.1),
        qToRat_qMulN Nat.zero_lt_one hm2] at hrhs
      simpa [qToRat] using hrhs
    · intro ic_r hic_r
      rw [List.mem_map] at hic_r
      obtain ⟨ic, hic_flat, rfl⟩ := hic_r
      rw [List.mem_flatten] at hic_flat
      obtain ⟨ch, hch_mem, hic_mem⟩ := hic_flat
      have hi := (hchunks ch hch_mem).1
      simp only [List.all_eq_true] at hi
      have hok := hi ic hic_mem
      rw [intervalOkZ_def] at hok; dsimp only at hok
      simp only [Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq, qPos_iff] at hok
      rcases hok with ⟨⟨⟨⟨⟨⟨⟨⟨hu2, hv2⟩, hx02⟩, hu0⟩, huv⟩, hux0⟩, hx0v⟩, hlogs_len⟩,
        ⟨⟨hagg_ok, hEndU⟩, hEndV⟩⟩
      have hu_nn : 0 ≤ qToRat ic.u := div_nonneg (by exact_mod_cast hu0) (Nat.cast_nonneg _)
      have huv_q : qToRat ic.u < qToRat ic.v := (qLt_iff hu2 hv2).mp huv
      have hux0_q : qToRat ic.u ≤ qToRat ic.x0 := (qLe_iff hu2 hx02).mp hux0
      have hx0v_q : qToRat ic.x0 ≤ qToRat ic.v := (qLe_iff hx02 hv2).mp hx0v
      set hwZ := qMax (qSubN ic.v ic.x0) (qSubN ic.x0 ic.u)
      have hhw2 : 0 < hwZ.2 := qMax_pos (qSubN_pos hv2 hx02) (qSubN_pos hx02 hu2)
      have hhw_eq : qToRat hwZ = max (qToRat ic.v - qToRat ic.x0)
          (qToRat ic.x0 - qToRat ic.u) := by
        rw [qToRat_qMax (qSubN_pos hv2 hx02) (qSubN_pos hx02 hu2),
          qToRat_qSubN hv2 hx02, qToRat_qSubN hx02 hu2]
      have hhw1 : 0 ≤ hwZ.1 := by
        have hhw_nn : 0 ≤ qToRat hwZ := by
          rw [hhw_eq]; exact le_trans (sub_nonneg.mpr hux0_q) (le_max_right _ _)
        dsimp only [qToRat] at hhw_nn
        have hhw2Q : (0 : ℚ) < (hwZ.2 : ℚ) := Nat.cast_pos.mpr hhw2
        have hhw1Q : (0 : ℚ) ≤ (hwZ.1 : ℚ) := by
          rw [← div_mul_cancel₀ (hwZ.1 : ℚ) hhw2Q.ne']; exact mul_nonneg hhw_nn hhw2Q.le
        exact_mod_cast hhw1Q
      have hagg := intervalAggZ_eq_q polys weights ic.logs ic.x0 hwZ hx02 hhw1 hhw2 hws_pos
      rcases hagg with ⟨hL2, hS2, hE2, hagg_fn⟩
      obtain ⟨haggQ_ok, haggL, haggS, haggE⟩ := hagg_fn hagg_ok
      set aggZ := intervalAggZ polys weights ic.logs ic.x0 hwZ
      have hU2 : 0 < (qSubN (qSubN (qSubN ic.u aggZ.2.1)
          (qMulN aggZ.2.2.1 (qSubN ic.u ic.x0))) aggZ.2.2.2).2 :=
        qSubN_pos (qSubN_pos (qSubN_pos hu2 hL2) qMulN_pos) hE2
      have hV2 : 0 < (qSubN (qSubN (qSubN ic.v aggZ.2.1)
          (qMulN aggZ.2.2.1 (qSubN ic.v ic.x0))) aggZ.2.2.2).2 :=
        qSubN_pos (qSubN_pos (qSubN_pos hv2 hL2) qMulN_pos) hE2
      have hEndU_q := (qLe_iff hm2 hU2).mp hEndU
      have hEndV_q := (qLe_iff hm2 hV2).mp hEndV
      rw [qToRat_qSubN (qSubN_pos (qSubN_pos hu2 hL2) qMulN_pos) hE2,
        qToRat_qSubN (qSubN_pos hu2 hL2) qMulN_pos, qToRat_qSubN hu2 hL2,
        qToRat_qMulN hS2 (qSubN_pos hu2 hx02), qToRat_qSubN hu2 hx02] at hEndU_q
      rw [qToRat_qSubN (qSubN_pos (qSubN_pos hv2 hL2) qMulN_pos) hE2,
        qToRat_qSubN (qSubN_pos hv2 hL2) qMulN_pos, qToRat_qSubN hv2 hL2,
        qToRat_qMulN hS2 (qSubN_pos hv2 hx02), qToRat_qSubN hv2 hx02] at hEndV_q
      dsimp only [certZToRat]
      refine ⟨⟨⟨⟨⟨hu_nn, huv_q⟩, hux0_q⟩, hx0v_q⟩, by simpa using hlogs_len⟩, ⟨⟨?_, ?_⟩, ?_⟩⟩
      · simpa only [← hhw_eq] using haggQ_ok
      · simpa only [← hhw_eq, haggL, haggS, haggE] using hEndU_q
      · simpa only [← hhw_eq, haggL, haggS, haggE] using hEndV_q
  exact auxCertOk_sound haux

end Papers.arxiv_2404_03288

end
