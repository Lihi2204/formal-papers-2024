module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Vahagn Aslanyan, "Complex solutions of
   polynomial equations on the unit circle", arXiv:2409.12867, https://arxiv.org/abs/2409.12867v1.
   Original paper copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2409_12867.GeneralRCFSentenceDefs
public import Papers.arxiv_2409_12867.BirationalWitness

import TauCeti.ModelTheory.Order

/-!
# Realization Lemmas for General `RCF` Witness Subformulas (`arXiv:2409.12867v1`, Prop. 3.3)

This module proves semantic realization equivalences over `ℝ` for the terms and bounded formulas
defined in `Papers.arxiv_2409_12867.GeneralRCFSentenceDefs`.
-/

public section

namespace Papers.arxiv_2409_12867

open AlgebraicGeometry FirstOrder FirstOrder.Language FirstOrder.OrderedRing FirstOrder.Ring Set

section GeneralRealizationHelpers

private lemma finLastEquiv_X_last' (d : ℕ) :
    finLastEquiv d ℂ (MvPolynomial.X (Fin.last d)) = Polynomial.X := by
  rw [← finLastEquiv_symm_X d ℂ, AlgEquiv.apply_symm_apply]

private lemma finLastEquiv_X_castSucc' (d : ℕ) (i : Fin d) :
    finLastEquiv d ℂ (MvPolynomial.X i.castSucc) = Polynomial.C (MvPolynomial.X i) := by
  have h : (MvPolynomial.X i.castSucc : MvPolynomial (Fin (d + 1)) ℂ) =
      MvPolynomial.rename Fin.castSucc (MvPolynomial.X i) := by simp
  rw [h, ← finLastEquiv_symm_C, AlgEquiv.apply_symm_apply]

/-- Local `FirstOrder.Ring.CompatibleRing` structure on `ℝ`. -/
local instance instCompatibleRingReal' : CompatibleRing ℝ := compatibleRingOfRing ℝ
/-- Local `Language.order.Structure` structure on `ℝ`. -/
local instance instOrderStructureReal' : Language.order.Structure ℝ := Language.orderStructure ℝ

lemma rRealize_var {k : ℕ} (xs : Fin k → ℝ) (i : Fin k) :
    (rVarTerm i).realize (Sum.elim Empty.elim xs) = xs i := by
  rw [rVarTerm_def]; rfl

lemma rRealize_zero {k : ℕ} (xs : Fin k → ℝ) :
    (rZeroTerm (k := k)).realize (Sum.elim Empty.elim xs) = 0 := by
  rw [rZeroTerm_def, Term.realize_func]
  rw [show (inlR : Language.ring →ᴸ lOring) = LHom.sumInl from rfl]
  have hvec : (fun i : Fin 0 ↦ Term.realize (Sum.elim Empty.elim xs)
      ((![] : Fin 0 → lOring.Term (Empty ⊕ Fin k)) i)) = ![] := funext fun i ↦ i.elim0
  rw [hvec, LHom.map_onFunction]
  exact CompatibleRing.funMap_zero _

lemma rRealize_one {k : ℕ} (xs : Fin k → ℝ) :
    (rOneTerm (k := k)).realize (Sum.elim Empty.elim xs) = 1 := by
  rw [rOneTerm_def, Term.realize_func]
  rw [show (inlR : Language.ring →ᴸ lOring) = LHom.sumInl from rfl]
  have hvec : (fun i : Fin 0 ↦ Term.realize (Sum.elim Empty.elim xs)
      ((![] : Fin 0 → lOring.Term (Empty ⊕ Fin k)) i)) = ![] := funext fun i ↦ i.elim0
  rw [hvec, LHom.map_onFunction]
  exact CompatibleRing.funMap_one _

lemma rRealize_neg {k : ℕ} (xs : Fin k → ℝ) (t : lOring.Term (Empty ⊕ Fin k)) :
    (rNegTerm t).realize (Sum.elim Empty.elim xs) = -(t.realize (Sum.elim Empty.elim xs)) := by
  rw [rNegTerm_def, Term.realize_func]
  rw [show (inlR : Language.ring →ᴸ lOring) = LHom.sumInl from rfl]
  have hvec : (fun i : Fin 1 ↦ Term.realize (Sum.elim Empty.elim xs) (![t] i)) =
      ![Term.realize (Sum.elim Empty.elim xs) t] := by ext i; fin_cases i; rfl
  rw [hvec, LHom.map_onFunction]
  exact CompatibleRing.funMap_neg _

lemma rRealize_add {k : ℕ} (xs : Fin k → ℝ) (t₁ t₂ : lOring.Term (Empty ⊕ Fin k)) :
    (rAddTerm t₁ t₂).realize (Sum.elim Empty.elim xs) =
      t₁.realize (Sum.elim Empty.elim xs) + t₂.realize (Sum.elim Empty.elim xs) := by
  rw [rAddTerm_def, Term.realize_func]
  rw [show (inlR : Language.ring →ᴸ lOring) = LHom.sumInl from rfl]
  have hvec : (fun i : Fin 2 ↦ Term.realize (Sum.elim Empty.elim xs) (![t₁, t₂] i)) =
      ![Term.realize (Sum.elim Empty.elim xs) t₁,
        Term.realize (Sum.elim Empty.elim xs) t₂] := by ext i; fin_cases i <;> rfl
  rw [hvec, LHom.map_onFunction]
  exact CompatibleRing.funMap_add _

lemma rRealize_mul {k : ℕ} (xs : Fin k → ℝ) (t₁ t₂ : lOring.Term (Empty ⊕ Fin k)) :
    (rMulTerm t₁ t₂).realize (Sum.elim Empty.elim xs) =
      t₁.realize (Sum.elim Empty.elim xs) * t₂.realize (Sum.elim Empty.elim xs) := by
  rw [rMulTerm_def, Term.realize_func]
  rw [show (inlR : Language.ring →ᴸ lOring) = LHom.sumInl from rfl]
  have hvec : (fun i : Fin 2 ↦ Term.realize (Sum.elim Empty.elim xs) (![t₁, t₂] i)) =
      ![Term.realize (Sum.elim Empty.elim xs) t₁,
        Term.realize (Sum.elim Empty.elim xs) t₂] := by ext i; fin_cases i <;> rfl
  rw [hvec, LHom.map_onFunction]
  exact CompatibleRing.funMap_mul _

lemma rRealize_posNat {k : ℕ} (xs : Fin k → ℝ) (d : ℕ) :
    (rPosNatTerm (k := k) d).realize (Sum.elim Empty.elim xs) = ((d + 1 : ℕ) : ℝ) := by
  induction d with
  | zero => rw [rPosNatTerm_zero, rRealize_one]; simp
  | succ d ih => rw [rPosNatTerm_succ, rRealize_add, rRealize_one, ih]; push_cast; ring

lemma rRealize_nat {k : ℕ} (xs : Fin k → ℝ) (d : ℕ) :
    (rNatTerm (k := k) d).realize (Sum.elim Empty.elim xs) = (d : ℝ) := by
  induction d with
  | zero => rw [rNatTerm_zero, rRealize_zero]; simp
  | succ d ih => rw [rNatTerm_succ, rRealize_add, rRealize_one, ih]; push_cast; ring

lemma rRealize_int {k : ℕ} (xs : Fin k → ℝ) (z : ℤ) :
    (rIntTerm (k := k) z).realize (Sum.elim Empty.elim xs) = (z : ℝ) := by
  cases z with
  | ofNat n => rw [rIntTerm_ofNat, rRealize_nat]; simp
  | negSucc n => rw [rIntTerm_negSucc, rRealize_neg, rRealize_nat]; push_cast; ring

lemma rRealize_lt {k : ℕ} (xs : Fin k → ℝ) (t₁ t₂ : lOring.Term (Empty ⊕ Fin k)) :
    (rLtFormula t₁ t₂).Realize Empty.elim xs ↔
      t₁.realize (Sum.elim Empty.elim xs) < t₂.realize (Sum.elim Empty.elim xs) := by
  rw [rLtFormula_def, BoundedFormula.realize_inf, BoundedFormula.realize_not,
    BoundedFormula.realize_bdEqual]
  have hle : (rLeFormula t₁ t₂).Realize Empty.elim xs ↔
      t₁.realize (Sum.elim Empty.elim xs) ≤ t₂.realize (Sum.elim Empty.elim xs) := by
    rw [rLeFormula_def]
    dsimp only [BoundedFormula.Realize]
    have hvec : (fun i : Fin 2 ↦ Term.realize (Sum.elim Empty.elim xs) (![t₁, t₂] i)) =
        ![Term.realize (Sum.elim Empty.elim xs) t₁,
          Term.realize (Sum.elim Empty.elim xs) t₂] := by ext i; fin_cases i <;> rfl
    rw [hvec, show inrO.onRelation (leSymb : Language.order.Relations 2) =
      (leSymb : lOring.Relations 2) from rfl]
    exact relMap_leSymb (L := lOring) (M := ℝ) _
  rw [hle, lt_iff_le_and_ne]

/-- Interpret a pair of real `lOring` terms as a complex number. -/
noncomputable def realizeCpx {k : ℕ} (xs : Fin k → ℝ)
    (p : lOring.Term (Empty ⊕ Fin k) × lOring.Term (Empty ⊕ Fin k)) : ℂ :=
  ⟨p.1.realize (Sum.elim Empty.elim xs), p.2.realize (Sum.elim Empty.elim xs)⟩

lemma realizeCpx_def {k : ℕ} (xs : Fin k → ℝ)
    (p : lOring.Term (Empty ⊕ Fin k) × lOring.Term (Empty ⊕ Fin k)) :
    realizeCpx xs p =
      ⟨p.1.realize (Sum.elim Empty.elim xs), p.2.realize (Sum.elim Empty.elim xs)⟩ := by
  rfl

/-- Extract an `n`-tuple of complex numbers starting at real coordinate index `offset`. -/
def tupleAt {k : ℕ} (xs : Fin k → ℝ) (n offset : ℕ) (hoff : offset + 2 * n ≤ k) :
    Fin n → ℂ :=
  fun j ↦ ⟨xs ⟨offset + 2 * j.1, by omega⟩, xs ⟨offset + 2 * j.1 + 1, by omega⟩⟩

lemma tupleAt_def {k : ℕ} (xs : Fin k → ℝ) (n offset : ℕ) (hoff : offset + 2 * n ≤ k) :
    tupleAt xs n offset hoff =
      fun j ↦ ⟨xs ⟨offset + 2 * j.1, by omega⟩, xs ⟨offset + 2 * j.1 + 1, by omega⟩⟩ := by
  rfl

lemma realizeCpx_cpxMul {k : ℕ} (xs : Fin k → ℝ)
    (p q : lOring.Term (Empty ⊕ Fin k) × lOring.Term (Empty ⊕ Fin k)) :
    realizeCpx xs (cpxMulTerm p q) = realizeCpx xs p * realizeCpx xs q := by
  apply Complex.ext
  · simp [realizeCpx, cpxMulTerm_def, rRealize_add, rRealize_mul, rRealize_neg, Complex.mul_re,
      sub_eq_add_neg]
  · simp [realizeCpx, cpxMulTerm_def, rRealize_add, rRealize_mul, Complex.mul_im]

lemma realizeCpx_cpxPow {k : ℕ} (xs : Fin k → ℝ)
    (p : lOring.Term (Empty ⊕ Fin k) × lOring.Term (Empty ⊕ Fin k)) (e : ℕ) :
    realizeCpx xs (cpxPowTerm p e) = (realizeCpx xs p) ^ e := by
  induction e with
  | zero =>
    rw [cpxPowTerm_zero]
    apply Complex.ext <;> simp [realizeCpx, rRealize_one, rRealize_zero]
  | succ e ih => rw [cpxPowTerm_succ, realizeCpx_cpxMul, ih, pow_succ]

lemma realizeCpx_monomial {k : ℕ} (xs : Fin k → ℝ) (n offset : ℕ)
    (hoff : offset + 2 * n ≤ k) (exps : List ℕ) :
    realizeCpx xs (monomialCpxTerm n offset hoff exps) =
      evalMonomial (tupleAt xs n offset hoff) exps := by
  have haux : ∀ (l : List ℕ) (j : ℕ)
      (q : lOring.Term (Empty ⊕ Fin k) × lOring.Term (Empty ⊕ Fin k)),
      realizeCpx xs
        (l.foldl
          (fun (st : ℕ × (lOring.Term (Empty ⊕ Fin k) × lOring.Term (Empty ⊕ Fin k))) e ↦
            (st.1 + 1, cpxMulTerm st.2 (if hj : st.1 < n then cpxPowTerm
              (rVarTerm ⟨offset + 2 * st.1, by omega⟩,
               rVarTerm ⟨offset + 2 * st.1 + 1, by omega⟩) e
              else (rOneTerm, rZeroTerm)))) (j, q)).2 =
        (l.foldl (fun (st : ℕ × ℂ) e ↦
            (st.1 + 1, st.2 * (if hj : st.1 < n then (tupleAt xs n offset hoff ⟨st.1, hj⟩) ^ e
              else 1))) (j, realizeCpx xs q)).2 := by
    intro l
    induction l with
    | nil => intro _ _; rfl
    | cons e es ih =>
      intro j q
      simp only [List.foldl_cons]
      rw [ih (j + 1)]
      congr 2
      rw [realizeCpx_cpxMul]
      congr 1
      split_ifs with hj
      · rw [realizeCpx_cpxPow]
        simp [realizeCpx, tupleAt, rRealize_var]
      · apply Complex.ext <;> simp [realizeCpx, rRealize_one, rRealize_zero]
  have hone : realizeCpx xs (rOneTerm, rZeroTerm) = 1 := by
    apply Complex.ext <;> simp [realizeCpx, rRealize_one, rRealize_zero]
  rw [monomialCpxTerm_def, evalMonomial_def]
  simpa [hone] using haux exps 0 (rOneTerm, rZeroTerm)

lemma realize_polyCleared {k : ℕ} (xs : Fin k → ℝ) (n offset : ℕ)
    (hoff : offset + 2 * n ≤ k) (p : QIPoly) :
    let cl := polyClearedTerm n offset hoff p
    0 < cl.2.realize (Sum.elim Empty.elim xs) ∧
      realizeCpx xs cl.1 =
        ((cl.2.realize (Sum.elim Empty.elim xs) : ℝ) : ℂ) *
          evalQIPoly (tupleAt xs n offset hoff) p := by
  have haux : ∀ (l : QIPoly)
      (acc : (lOring.Term (Empty ⊕ Fin k) × lOring.Term (Empty ⊕ Fin k)) ×
        lOring.Term (Empty ⊕ Fin k)) (S : ℂ),
      0 < acc.2.realize (Sum.elim Empty.elim xs) →
      realizeCpx xs acc.1 = ((acc.2.realize (Sum.elim Empty.elim xs) : ℝ) : ℂ) * S →
      let res := l.foldl (fun acc m ↦
          let dab := rMulTerm (rPosNatTerm m.2.1.2) (rPosNatTerm m.2.2.2)
          let cre := rMulTerm (rIntTerm m.2.1.1) (rPosNatTerm m.2.2.2)
          let cim := rMulTerm (rIntTerm m.2.2.1) (rPosNatTerm m.2.1.2)
          let cm := cpxMulTerm (cre, cim) (monomialCpxTerm n offset hoff m.1)
          ((rAddTerm (rMulTerm dab acc.1.1) (rMulTerm acc.2 cm.1),
            rAddTerm (rMulTerm dab acc.1.2) (rMulTerm acc.2 cm.2)),
           rMulTerm dab acc.2)) acc
      0 < res.2.realize (Sum.elim Empty.elim xs) ∧
        realizeCpx xs res.1 = ((res.2.realize (Sum.elim Empty.elim xs) : ℝ) : ℂ) *
          l.foldl (fun s m ↦ s + evalQICoeff m.2 * evalMonomial (tupleAt xs n offset hoff) m.1)
            S := by
    intro l
    induction l with
    | nil => intro acc S hpos heq; exact ⟨hpos, heq⟩
    | cons m ms ih =>
      intro acc S hpos heq
      simp only [List.foldl_cons]
      let da := m.2.1.2; let db := m.2.2.2
      have hda_pos : (0 : ℝ) < ((da + 1 : ℕ) : ℝ) := by positivity
      have hdb_pos : (0 : ℝ) < ((db + 1 : ℕ) : ℝ) := by positivity
      refine ih _ _ (by simp only [rRealize_mul, rRealize_posNat]; positivity) ?_
      have hcm : realizeCpx xs (cpxMulTerm
          (rMulTerm (rIntTerm m.2.1.1) (rPosNatTerm db),
           rMulTerm (rIntTerm m.2.2.1) (rPosNatTerm da))
          (monomialCpxTerm n offset hoff m.1)) =
          (((da + 1 : ℕ) : ℂ) * ((db + 1 : ℕ) : ℂ)) *
            (evalQICoeff m.2 * evalMonomial (tupleAt xs n offset hoff) m.1) := by
        rw [realizeCpx_cpxMul, realizeCpx_monomial]
        have hc : realizeCpx xs (rMulTerm (rIntTerm m.2.1.1) (rPosNatTerm db),
            rMulTerm (rIntTerm m.2.2.1) (rPosNatTerm da)) =
            (((da + 1 : ℕ) : ℂ) * ((db + 1 : ℕ) : ℂ)) * evalQICoeff m.2 := by
          have hda_ne : ((da + 1 : ℕ) : ℂ) ≠ 0 := Nat.cast_ne_zero.2 (Nat.succ_ne_zero da)
          have hdb_ne : ((db + 1 : ℕ) : ℂ) ≠ 0 := Nat.cast_ne_zero.2 (Nat.succ_ne_zero db)
          have hlhs : realizeCpx xs (rMulTerm (rIntTerm m.2.1.1) (rPosNatTerm db),
              rMulTerm (rIntTerm m.2.2.1) (rPosNatTerm da)) =
              (m.2.1.1 : ℂ) * ((db + 1 : ℕ) : ℂ) +
                (m.2.2.1 : ℂ) * ((da + 1 : ℕ) : ℂ) * Complex.I := by
            apply Complex.ext <;> simp [realizeCpx, rRealize_mul, rRealize_int, rRealize_posNat]
          rw [hlhs, evalQICoeff_def]
          change _ = (((da + 1 : ℕ) : ℂ) * ((db + 1 : ℕ) : ℂ)) *
            (((m.2.1.1 : ℂ) / ((da + 1 : ℕ) : ℂ)) +
              ((m.2.2.1 : ℂ) / ((db + 1 : ℕ) : ℂ)) * Complex.I)
          field_simp [hda_ne, hdb_ne]
        rw [hc, mul_assoc]
      have hlin : ∀ (u v : lOring.Term (Empty ⊕ Fin k) × lOring.Term (Empty ⊕ Fin k))
          (c₁ c₂ : lOring.Term (Empty ⊕ Fin k)),
          realizeCpx xs (rAddTerm (rMulTerm c₁ u.1) (rMulTerm c₂ v.1),
            rAddTerm (rMulTerm c₁ u.2) (rMulTerm c₂ v.2)) =
            ((c₁.realize (Sum.elim Empty.elim xs) : ℝ) : ℂ) * realizeCpx xs u +
              ((c₂.realize (Sum.elim Empty.elim xs) : ℝ) : ℂ) * realizeCpx xs v := by
        intro u v c₁ c₂
        apply Complex.ext <;> simp [realizeCpx, rRealize_add, rRealize_mul]
      rw [hlin, heq, hcm]
      simp only [rRealize_mul, rRealize_posNat, Complex.ofReal_mul, Complex.ofReal_natCast]
      ring
  have h0_pos : (0 : ℝ) < (rOneTerm (k := k)).realize (Sum.elim Empty.elim xs) := by
    rw [rRealize_one]; exact one_pos
  have h0_eq : realizeCpx xs (rZeroTerm, rZeroTerm) =
      (((rOneTerm (k := k)).realize (Sum.elim Empty.elim xs) : ℝ) : ℂ) * 0 := by
    apply Complex.ext <;> simp [realizeCpx, rRealize_zero]
  rw [polyClearedTerm_def, evalQIPoly_def]
  exact haux p ((rZeroTerm, rZeroTerm), rOneTerm) 0 h0_pos h0_eq

lemma realize_varietyFormula {k : ℕ} (xs : Fin k → ℝ) (n offset : ℕ)
    (hoff : offset + 2 * n ≤ k) (P : List QIPoly) :
    (varietyFormula n offset hoff P).Realize Empty.elim xs ↔
      tupleAt xs n offset hoff ∈ varietyOfQISystem n P := by
  have hsingle : ∀ p : QIPoly,
      let cl := polyClearedTerm n offset hoff p
      ((cl.1.1 =' rZeroTerm) ⊓ (cl.1.2 =' rZeroTerm)).Realize Empty.elim xs ↔
        evalQIPoly (tupleAt xs n offset hoff) p = 0 := fun p ↦ by
    obtain ⟨hpos, heq⟩ := realize_polyCleared xs n offset hoff p
    simp only [BoundedFormula.realize_inf, BoundedFormula.realize_bdEqual, rRealize_zero]
    have hc0 : realizeCpx xs (polyClearedTerm n offset hoff p).1 = 0 ↔
        ((polyClearedTerm n offset hoff p).1.1.realize (Sum.elim Empty.elim xs) = 0 ∧
         (polyClearedTerm n offset hoff p).1.2.realize (Sum.elim Empty.elim xs) = 0) := by
      simp [Complex.ext_iff, realizeCpx]
    rw [← hc0, heq, mul_eq_zero]
    have hne : (((polyClearedTerm n offset hoff p).2.realize (Sum.elim Empty.elim xs) : ℝ) : ℂ) ≠
        0 := Complex.ofReal_ne_zero.2 hpos.ne'
    exact ⟨fun h ↦ h.resolve_left hne, fun h ↦ Or.inr h⟩
  have haux : ∀ (L : List QIPoly) (φ₀ : lOring.BoundedFormula Empty k),
      (L.foldl (fun φ p ↦ let cl := polyClearedTerm n offset hoff p
          φ ⊓ ((cl.1.1 =' rZeroTerm) ⊓ (cl.1.2 =' rZeroTerm))) φ₀).Realize Empty.elim xs ↔
        φ₀.Realize Empty.elim xs ∧ ∀ p ∈ L, evalQIPoly (tupleAt xs n offset hoff) p = 0 := by
    intro L; induction L with
    | nil => intro φ₀; simp
    | cons p ps ih =>
      intro φ₀
      simp only [List.foldl_cons, ih, BoundedFormula.realize_inf, hsingle p, List.mem_cons,
        forall_eq_or_imp, and_assoc]
  rw [varietyFormula_def, varietyOfQISystem_def]
  simpa using haux P ⊤

lemma realize_unitTorusFormula {k : ℕ} (xs : Fin k → ℝ) (offset m : ℕ)
    (hm : offset + 2 * m ≤ k) :
    (unitTorusFormula offset m hm).Realize Empty.elim xs ↔
      tupleAt xs m offset hm ∈ unitTorus m := by
  induction m with
  | zero =>
    rw [unitTorusFormula_zero]
    simp [mem_unitTorus_iff]
  | succ m ih =>
    rw [unitTorusFormula_succ, BoundedFormula.realize_inf, ih (by omega),
      BoundedFormula.realize_bdEqual, rRealize_add, rRealize_mul, rRealize_mul, rRealize_var,
      rRealize_var, rRealize_one, mem_unitTorus_iff, mem_unitTorus_iff]
    constructor
    · rintro ⟨hinit, hlast⟩ j
      refine Fin.lastCases ?_ (fun i ↦ hinit i) j
      rw [mem_unitCircle_iff, Complex.norm_def]
      have hns : Complex.normSq (tupleAt xs (m + 1) offset hm (Fin.last m)) = 1 := by
        simpa [tupleAt, Complex.normSq_apply] using hlast
      rw [hns, Real.sqrt_one]
    · intro hall
      refine ⟨fun i ↦ hall i.castSucc, ?_⟩
      have hns := Complex.normSq_eq_norm_sq (tupleAt xs (m + 1) offset hm (Fin.last m))
      rw [mem_unitCircle_iff.1 (hall (Fin.last m)), one_pow, Complex.normSq_apply] at hns
      simpa [tupleAt] using hns

/-- Append an `m`-tuple onto a `k`-tuple of coordinates. -/
def finAppend {α : Type*} {k : ℕ} (xs : Fin k → α) :
    ∀ {m : ℕ}, (Fin m → α) → (Fin (k + m) → α)
  | 0, _ => xs
  | m + 1, ys => Fin.snoc (finAppend xs (Fin.init ys)) (ys (Fin.last m))

lemma finAppend_left {α : Type*} {k : ℕ} (xs : Fin k → α) :
    ∀ {m : ℕ} (ys : Fin m → α) (i : Fin k), finAppend xs ys ⟨i.1, by omega⟩ = xs i
  | 0, _, _ => rfl
  | m + 1, ys, i => by
    have heq : (⟨i.1, by omega⟩ : Fin (k + m + 1)) = Fin.castSucc ⟨i.1, by omega⟩ := rfl
    rw [finAppend, heq, Fin.snoc_castSucc]
    exact finAppend_left xs (Fin.init ys) i

lemma finAppend_right {α : Type*} {k : ℕ} (xs : Fin k → α) :
    ∀ {m : ℕ} (ys : Fin m → α) (j : Fin m), finAppend xs ys ⟨k + j.1, by omega⟩ = ys j
  | 0, _, j => j.elim0
  | m + 1, ys, j => by
    refine Fin.lastCases ?_ (fun i ↦ ?_) j
    · have hl : (⟨k + (Fin.last m).1, by omega⟩ : Fin (k + (m + 1))) = Fin.last (k + m) :=
        Fin.ext (by simp)
      rw [finAppend, hl]
      exact Fin.snoc_last (α := fun _ ↦ α) _ _
    · have hc : (⟨k + i.castSucc.1, by omega⟩ : Fin (k + (m + 1))) =
          Fin.castSucc ⟨k + i.1, by have := i.2; change _ < k + m; omega⟩ := Fin.ext (by simp)
      rw [finAppend, hc]
      exact (Fin.snoc_castSucc (α := fun _ ↦ α) _ _ _).trans (finAppend_right xs (Fin.init ys) i)

lemma realize_iterEx_iff {k : ℕ} (xs : Fin k → ℝ) :
    ∀ {m : ℕ} (φ : lOring.BoundedFormula Empty (k + m)),
      (iterEx (k := k) (m := m) φ).Realize Empty.elim xs ↔
        ∃ ys : Fin m → ℝ, φ.Realize Empty.elim (finAppend xs ys)
  | 0, φ => by rw [iterEx_zero]; exact ⟨fun h ↦ ⟨Fin.elim0, h⟩, fun ⟨_, h⟩ ↦ h⟩
  | m + 1, φ => by
    rw [iterEx_succ, realize_iterEx_iff xs φ.ex]
    simp only [BoundedFormula.realize_ex]
    constructor
    · rintro ⟨ys₀, a, h⟩
      refine ⟨Fin.snoc ys₀ a, ?_⟩
      simpa [finAppend, Fin.init_snoc, Fin.snoc_last] using h
    · rintro ⟨ys, h⟩
      exact ⟨Fin.init ys, ys (Fin.last m), h⟩

lemma realize_iterAll_iff {k : ℕ} (xs : Fin k → ℝ) :
    ∀ {m : ℕ} (φ : lOring.BoundedFormula Empty (k + m)),
      (iterAll (k := k) (m := m) φ).Realize Empty.elim xs ↔
        ∀ ys : Fin m → ℝ, φ.Realize Empty.elim (finAppend xs ys)
  | 0, φ => by rw [iterAll_zero]; exact ⟨fun h _ ↦ h, fun h ↦ h Fin.elim0⟩
  | m + 1, φ => by
    rw [iterAll_succ, realize_iterAll_iff xs φ.all]
    simp only [BoundedFormula.realize_all]
    constructor
    · intro hall ys; exact hall (Fin.init ys) (ys (Fin.last m))
    · intro hall ys₀ a
      simpa [finAppend, Fin.init_snoc, Fin.snoc_last] using hall (Fin.snoc ys₀ a)

lemma realize_iterEx0_iff :
    ∀ {m : ℕ} (φ : lOring.BoundedFormula Empty m),
      (ℝ ⊨ iterEx0 φ) ↔ ∃ xs : Fin m → ℝ, φ.Realize Empty.elim xs
  | 0, φ => by
    rw [iterEx0_zero]
    dsimp only [Sentence.Realize, Formula.Realize]
    exact ⟨fun h ↦ ⟨Fin.elim0, by convert h⟩, fun ⟨_, h⟩ ↦ by convert h⟩
  | m + 1, φ => by
    rw [iterEx0_succ, realize_iterEx0_iff φ.ex]
    simp only [BoundedFormula.realize_ex]
    exact ⟨fun ⟨xs, a, h⟩ ↦ ⟨Fin.snoc xs a, h⟩,
      fun ⟨ys, h⟩ ↦ ⟨Fin.init ys, ys (Fin.last m), by rwa [Fin.snoc_init_self]⟩⟩

/-- Interleave real and imaginary parts of a complex vector into `Fin (2 * m) → ℝ`. -/
def cpxToRealVec {m : ℕ} (z : Fin m → ℂ) (r : Fin (2 * m)) : ℝ :=
  if r.1 % 2 = 0 then (z ⟨r.1 / 2, by omega⟩).re else (z ⟨r.1 / 2, by omega⟩).im

lemma cpxToRealVec_def {m : ℕ} (z : Fin m → ℂ) (r : Fin (2 * m)) :
    cpxToRealVec z r =
      if r.1 % 2 = 0 then (z ⟨r.1 / 2, by omega⟩).re else (z ⟨r.1 / 2, by omega⟩).im := by
  rfl

lemma tupleAt_cpxToRealVec {m : ℕ} (z : Fin m → ℂ) :
    tupleAt (cpxToRealVec z) m 0 (by omega) = z := by
  ext j
  have h0 : (2 * j.1) % 2 = 0 := by omega
  have h1 : (2 * j.1 + 1) % 2 = 1 := by omega
  have hd0 : (2 * j.1) / 2 = j.1 := by omega
  have hd1 : (2 * j.1 + 1) / 2 = j.1 := by omega
  apply Complex.ext
  · simp [tupleAt_def, cpxToRealVec_def, h0, hd0]
  · simp [tupleAt_def, cpxToRealVec_def, h1, hd1]

lemma tupleAt_finAppend_left {k m : ℕ} (xs : Fin k → ℝ) (ys : Fin m → ℝ)
    (v off : ℕ) (hv : off + 2 * v ≤ k) :
    tupleAt (finAppend xs ys) v off (by omega) = tupleAt xs v off hv := by
  ext j
  simp only [tupleAt]
  congr 1
  · exact finAppend_left xs ys ⟨off + 2 * j.1, by have := j.2; omega⟩
  · exact finAppend_left xs ys ⟨off + 2 * j.1 + 1, by have := j.2; omega⟩

lemma tupleAt_finAppend_right {k m : ℕ} (xs : Fin k → ℝ) (ys : Fin m → ℝ)
    (v off : ℕ) (hv : off + 2 * v ≤ m) :
    tupleAt (finAppend xs ys) v (k + off) (by omega) = tupleAt ys v off hv := by
  ext j
  simp only [tupleAt]
  congr 1
  · convert finAppend_right xs ys ⟨off + 2 * j.1, by have := j.2; omega⟩ using 2
    ext; simp [Nat.add_assoc]
  · convert finAppend_right xs ys ⟨off + 2 * j.1 + 1, by have := j.2; omega⟩ using 2
    ext; simp [Nat.add_assoc]

/-! ### Semantic Realization of General Witness Subformulas -/

lemma realize_cpxZero {k : ℕ} (xs : Fin k → ℝ)
    (p : lOring.Term (Empty ⊕ Fin k) × lOring.Term (Empty ⊕ Fin k)) :
    (cpxZeroFormula p).Realize Empty.elim xs ↔ realizeCpx xs p = 0 := by
  simp [cpxZeroFormula_def, BoundedFormula.realize_inf, BoundedFormula.realize_bdEqual,
    rRealize_zero, Complex.ext_iff, realizeCpx]

lemma realize_cpxEq {k : ℕ} (xs : Fin k → ℝ)
    (p q : lOring.Term (Empty ⊕ Fin k) × lOring.Term (Empty ⊕ Fin k)) :
    (cpxEqFormula p q).Realize Empty.elim xs ↔ realizeCpx xs p = realizeCpx xs q := by
  simp [cpxEqFormula_def, BoundedFormula.realize_inf, BoundedFormula.realize_bdEqual,
    Complex.ext_iff, realizeCpx]

lemma realizeCpx_evalCpxPolyTerm {k : ℕ} (xs : Fin k → ℝ) (v coeffOffset varOffset : ℕ)
    (exps : List (List ℕ)) (hc : coeffOffset + 2 * exps.length ≤ k)
    (hv : varOffset + 2 * v ≤ k) :
    realizeCpx xs (evalCpxPolyTerm v coeffOffset varOffset exps hc hv) =
      MvPolynomial.eval (tupleAt xs v varOffset hv)
        (mvPolyOfCoeffs v exps (tupleAt xs exps.length coeffOffset hc)) := by
  have haux : ∀ (l : List (List ℕ)) (idx : ℕ)
      (acc : lOring.Term (Empty ⊕ Fin k) × lOring.Term (Empty ⊕ Fin k)),
      realizeCpx xs
        (l.foldl (fun (st : ℕ × (lOring.Term (Empty ⊕ Fin k) × lOring.Term (Empty ⊕ Fin k))) e ↦
          if hst : st.1 < exps.length then
            let c : lOring.Term (Empty ⊕ Fin k) × lOring.Term (Empty ⊕ Fin k) :=
              (rVarTerm ⟨coeffOffset + 2 * st.1, by omega⟩,
               rVarTerm ⟨coeffOffset + 2 * st.1 + 1, by omega⟩)
            let cm := cpxMulTerm c (monomialCpxTerm v varOffset hv e)
            (st.1 + 1, (rAddTerm st.2.1 cm.1, rAddTerm st.2.2 cm.2))
          else (st.1 + 1, st.2)) (idx, acc)).2 =
        realizeCpx xs acc +
          (l.foldl (fun (st : ℕ × ℂ) e ↦
            if hst : st.1 < exps.length then
              (st.1 + 1, st.2 + tupleAt xs exps.length coeffOffset hc ⟨st.1, hst⟩ *
                evalMonomial (tupleAt xs v varOffset hv) e)
            else (st.1 + 1, st.2)) (idx, 0)).2 := by
    intro l
    induction l with
    | nil => intro idx acc; simp
    | cons e es ih =>
      intro idx acc
      simp only [List.foldl_cons]
      split_ifs with hst
      · rw [ih (idx + 1)]
        have hlin : realizeCpx xs
            (rAddTerm acc.1 (cpxMulTerm (rVarTerm ⟨coeffOffset + 2 * idx, by omega⟩,
              rVarTerm ⟨coeffOffset + 2 * idx + 1, by omega⟩)
              (monomialCpxTerm v varOffset hv e)).1,
             rAddTerm acc.2 (cpxMulTerm (rVarTerm ⟨coeffOffset + 2 * idx, by omega⟩,
              rVarTerm ⟨coeffOffset + 2 * idx + 1, by omega⟩)
              (monomialCpxTerm v varOffset hv e)).2) =
            realizeCpx xs acc +
              realizeCpx xs (cpxMulTerm (rVarTerm ⟨coeffOffset + 2 * idx, by omega⟩,
                rVarTerm ⟨coeffOffset + 2 * idx + 1, by omega⟩)
                (monomialCpxTerm v varOffset hv e)) := by
          apply Complex.ext <;> simp [realizeCpx, rRealize_add]
        rw [hlin, realizeCpx_cpxMul, realizeCpx_monomial]
        have hc_eq : realizeCpx xs
            (rVarTerm ⟨coeffOffset + 2 * idx, by omega⟩,
             rVarTerm ⟨coeffOffset + 2 * idx + 1, by omega⟩) =
            tupleAt xs exps.length coeffOffset hc ⟨idx, hst⟩ := by
          simp [realizeCpx, tupleAt, rRealize_var]
        rw [hc_eq, zero_add]
        have hshift : ∀ (j : ℕ) (S₀ : ℂ),
            (es.foldl (fun (st : ℕ × ℂ) e' ↦
              if h : st.1 < exps.length then
                (st.1 + 1, st.2 + tupleAt xs exps.length coeffOffset hc ⟨st.1, h⟩ *
                  evalMonomial (tupleAt xs v varOffset hv) e')
              else (st.1 + 1, st.2)) (j, S₀)).2 =
              S₀ + (es.foldl (fun (st : ℕ × ℂ) e' ↦
                if h : st.1 < exps.length then
                  (st.1 + 1, st.2 + tupleAt xs exps.length coeffOffset hc ⟨st.1, h⟩ *
                    evalMonomial (tupleAt xs v varOffset hv) e')
                else (st.1 + 1, st.2)) (j, 0)).2 := by
          clear ih hlin hc_eq hst acc e idx
          induction es with
          | nil => intro j S₀; simp
          | cons e' es' ih' =>
            intro j S₀
            simp only [List.foldl_cons]
            split_ifs
            · rw [ih' (j + 1) (S₀ + _), ih' (j + 1) (0 + _), zero_add]; ring
            · exact ih' (j + 1) S₀
        rw [hshift (idx + 1) (tupleAt xs exps.length coeffOffset hc ⟨idx, hst⟩ *
          evalMonomial (tupleAt xs v varOffset hv) e)]
        ring
      · rw [ih (idx + 1)]
  have hzero : realizeCpx xs (rZeroTerm (k := k), rZeroTerm) = 0 := by
    apply Complex.ext <;> simp [realizeCpx, rRealize_zero]
  have hfold_sum : ∀ (l : List (List ℕ)) (idx : ℕ) (hlen : idx + l.length = exps.length),
      (∀ t : Fin l.length, exps[idx + t.1]'(by have := t.2; omega) = l[t.1]) →
      (l.foldl (fun (st : ℕ × ℂ) e ↦
        if hst : st.1 < exps.length then
          (st.1 + 1, st.2 + tupleAt xs exps.length coeffOffset hc ⟨st.1, hst⟩ *
            evalMonomial (tupleAt xs v varOffset hv) e)
        else (st.1 + 1, st.2)) (idx, 0)).2 =
        ∑ t : Fin l.length, tupleAt xs exps.length coeffOffset hc ⟨idx + t.1, by
            have := t.2; omega⟩ *
          evalMonomial (tupleAt xs v varOffset hv) l[t.1] := by
    intro l
    induction l with
    | nil => intro _ _ _; simp
    | cons e es ih =>
      intro idx hlen heq
      simp only [List.foldl_cons]
      have hidx : idx < exps.length := by simp at hlen; omega
      simp only [hidx, ↓reduceDIte, zero_add]
      have hshift : ∀ (j : ℕ) (S₀ : ℂ),
          (es.foldl (fun (st : ℕ × ℂ) e' ↦
            if hst : st.1 < exps.length then
              (st.1 + 1, st.2 + tupleAt xs exps.length coeffOffset hc ⟨st.1, hst⟩ *
                evalMonomial (tupleAt xs v varOffset hv) e')
            else (st.1 + 1, st.2)) (j, S₀)).2 =
            S₀ + (es.foldl (fun (st : ℕ × ℂ) e' ↦
              if hst : st.1 < exps.length then
                (st.1 + 1, st.2 + tupleAt xs exps.length coeffOffset hc ⟨st.1, hst⟩ *
                  evalMonomial (tupleAt xs v varOffset hv) e')
              else (st.1 + 1, st.2)) (j, 0)).2 := by
        clear hidx ih hlen heq idx
        induction es with
        | nil => intro j S₀; simp
        | cons e' es' ih' =>
          intro j S₀; simp only [List.foldl_cons]; split_ifs
          · rw [ih' (j + 1) (S₀ + _), ih' (j + 1) (0 + _), zero_add]; ring
          · exact ih' (j + 1) S₀
      have hfin : (∑ t : Fin (e :: es).length,
          tupleAt xs exps.length coeffOffset hc ⟨idx + t.1, by have := t.2; omega⟩ *
            evalMonomial (tupleAt xs v varOffset hv) (e :: es)[t.1]) =
          tupleAt xs exps.length coeffOffset hc ⟨idx, hidx⟩ *
            evalMonomial (tupleAt xs v varOffset hv) e +
          ∑ t : Fin es.length,
            tupleAt xs exps.length coeffOffset hc ⟨idx + (t.1 + 1), by
              have := t.2; simp at hlen; omega⟩ *
              evalMonomial (tupleAt xs v varOffset hv) es[t.1] :=
        Fin.sum_univ_succ (fun t : Fin (e :: es).length ↦
          tupleAt xs exps.length coeffOffset hc ⟨idx + t.1, by have := t.2; omega⟩ *
            evalMonomial (tupleAt xs v varOffset hv) (e :: es)[t.1])
      rw [hshift (idx + 1), ih (idx + 1) (by simp at hlen; omega) (fun t ↦ by
        simpa [Nat.add_assoc, Nat.add_comm 1 t.1] using heq ⟨t.1 + 1, by simp⟩), hfin]
      congr 1
      refine Finset.sum_congr rfl fun t _ ↦ ?_
      congr 2; exact Fin.ext (by dsimp; omega)
  have h1 := haux exps 0 (rZeroTerm, rZeroTerm)
  rw [hzero, zero_add] at h1
  rw [evalCpxPolyTerm_def, h1, hfold_sum exps 0 (by simp) (fun _ ↦ by simp)]
  rw [mvPolyOfCoeffs_def, map_sum]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [map_mul, MvPolynomial.eval_C, eval_mvPolyOfMonomial]
  simp

lemma realizeCpx_evalLeadTerm {k : ℕ} (xs : Fin k → ℝ) (d D m coeffOff varOff : ℕ)
    (hc : coeffOff + 2 * (expsBoxTU d D m).length ≤ k) (hv : varOff + 2 * d ≤ k) :
    realizeCpx xs (evalLeadTerm d coeffOff varOff m (expsBoxTU d D m) hc hv) =
      MvPolynomial.eval (tupleAt xs d varOff hv)
        ((finLastEquiv d ℂ (mvPolyOfCoeffs (d + 1) (expsBoxTU d D m)
          (tupleAt xs (expsBoxTU d D m).length coeffOff hc))).coeff m) := by
  let exps := expsBoxTU d D m
  have haux : ∀ (l : List (List ℕ)) (idx : ℕ)
      (acc : lOring.Term (Empty ⊕ Fin k) × lOring.Term (Empty ⊕ Fin k)),
      realizeCpx xs
        (l.foldl (fun (st : ℕ × (lOring.Term (Empty ⊕ Fin k) × lOring.Term (Empty ⊕ Fin k))) e ↦
          if hst : st.1 < exps.length then
            if e.getD d 0 = m then
              let c : lOring.Term (Empty ⊕ Fin k) × lOring.Term (Empty ⊕ Fin k) :=
                (rVarTerm ⟨coeffOff + 2 * st.1, by dsimp [exps] at hst; omega⟩,
                 rVarTerm ⟨coeffOff + 2 * st.1 + 1, by dsimp [exps] at hst; omega⟩)
              let cm := cpxMulTerm c (monomialCpxTerm d varOff hv (e.take d))
              (st.1 + 1, (rAddTerm st.2.1 cm.1, rAddTerm st.2.2 cm.2))
            else (st.1 + 1, st.2)
          else (st.1 + 1, st.2)) (idx, acc)).2 =
        realizeCpx xs acc +
          (l.foldl (fun (st : ℕ × ℂ) e ↦
            if hst : st.1 < exps.length then
              if e.getD d 0 = m then
                (st.1 + 1, st.2 + tupleAt xs exps.length coeffOff hc ⟨st.1, hst⟩ *
                  evalMonomial (tupleAt xs d varOff hv) (e.take d))
              else (st.1 + 1, st.2)
            else (st.1 + 1, st.2)) (idx, 0)).2 := by
    intro l
    induction l with
    | nil => intro idx acc; simp
    | cons e es ih =>
      intro idx acc
      simp only [List.foldl_cons]
      split_ifs with hst hm
      · rw [ih (idx + 1)]
        have hlin : realizeCpx xs
            (rAddTerm acc.1 (cpxMulTerm
              (rVarTerm ⟨coeffOff + 2 * idx, by dsimp [exps] at hst; omega⟩,
               rVarTerm ⟨coeffOff + 2 * idx + 1, by dsimp [exps] at hst; omega⟩)
              (monomialCpxTerm d varOff hv (e.take d))).1,
             rAddTerm acc.2 (cpxMulTerm
              (rVarTerm ⟨coeffOff + 2 * idx, by dsimp [exps] at hst; omega⟩,
               rVarTerm ⟨coeffOff + 2 * idx + 1, by dsimp [exps] at hst; omega⟩)
              (monomialCpxTerm d varOff hv (e.take d))).2) =
            realizeCpx xs acc +
              realizeCpx xs (cpxMulTerm
                (rVarTerm ⟨coeffOff + 2 * idx, by dsimp [exps] at hst; omega⟩,
                 rVarTerm ⟨coeffOff + 2 * idx + 1, by dsimp [exps] at hst; omega⟩)
                (monomialCpxTerm d varOff hv (e.take d))) := by
          apply Complex.ext <;> simp [realizeCpx, rRealize_add]
        rw [hlin, realizeCpx_cpxMul, realizeCpx_monomial]
        have hc_eq : realizeCpx xs
            (rVarTerm ⟨coeffOff + 2 * idx, by dsimp [exps] at hst; omega⟩,
             rVarTerm ⟨coeffOff + 2 * idx + 1, by dsimp [exps] at hst; omega⟩) =
            tupleAt xs exps.length coeffOff hc ⟨idx, hst⟩ := by
          simp [realizeCpx, tupleAt, rRealize_var]
        rw [hc_eq, zero_add]
        have hshift : ∀ (j : ℕ) (S₀ : ℂ),
            (es.foldl (fun (st : ℕ × ℂ) e' ↦
              if h : st.1 < exps.length then
                if e'.getD d 0 = m then
                  (st.1 + 1, st.2 + tupleAt xs exps.length coeffOff hc ⟨st.1, h⟩ *
                    evalMonomial (tupleAt xs d varOff hv) (e'.take d))
                else (st.1 + 1, st.2)
              else (st.1 + 1, st.2)) (j, S₀)).2 =
              S₀ + (es.foldl (fun (st : ℕ × ℂ) e' ↦
                if h : st.1 < exps.length then
                  if e'.getD d 0 = m then
                    (st.1 + 1, st.2 + tupleAt xs exps.length coeffOff hc ⟨st.1, h⟩ *
                      evalMonomial (tupleAt xs d varOff hv) (e'.take d))
                  else (st.1 + 1, st.2)
                else (st.1 + 1, st.2)) (j, 0)).2 := by
          clear ih hlin hc_eq hst hm acc e idx
          induction es with
          | nil => intro j S₀; simp
          | cons e' es' ih' =>
            intro j S₀; simp only [List.foldl_cons]; split_ifs
            · rw [ih' (j + 1) (S₀ + _), ih' (j + 1) (0 + _), zero_add]; ring
            · exact ih' (j + 1) S₀
            · exact ih' (j + 1) S₀
        rw [hshift (idx + 1) (tupleAt xs exps.length coeffOff hc ⟨idx, hst⟩ *
          evalMonomial (tupleAt xs d varOff hv) (e.take d))]
        ring
      · exact ih (idx + 1) acc
      · exact ih (idx + 1) acc
  have hfold_sum : ∀ (l : List (List ℕ)) (idx : ℕ) (hlen : idx + l.length = exps.length),
      (l.foldl (fun (st : ℕ × ℂ) e ↦
        if hst : st.1 < exps.length then
          if e.getD d 0 = m then
            (st.1 + 1, st.2 + tupleAt xs exps.length coeffOff hc ⟨st.1, hst⟩ *
              evalMonomial (tupleAt xs d varOff hv) (e.take d))
          else (st.1 + 1, st.2)
        else (st.1 + 1, st.2)) (idx, 0)).2 =
        ∑ t : Fin l.length, if l[t.1].getD d 0 = m then
          tupleAt xs exps.length coeffOff hc ⟨idx + t.1, by have := t.2; omega⟩ *
            evalMonomial (tupleAt xs d varOff hv) (l[t.1].take d) else 0 := by
    intro l
    induction l with
    | nil => intro _ _; simp
    | cons e es ih =>
      intro idx hlen
      simp only [List.foldl_cons]
      have hidx : idx < exps.length := by simp at hlen; omega
      simp only [hidx, ↓reduceDIte]
      have hshift : ∀ (j : ℕ) (S₀ : ℂ),
          (es.foldl (fun (st : ℕ × ℂ) e' ↦
            if hst : st.1 < exps.length then
              if e'.getD d 0 = m then
                (st.1 + 1, st.2 + tupleAt xs exps.length coeffOff hc ⟨st.1, hst⟩ *
                  evalMonomial (tupleAt xs d varOff hv) (e'.take d))
              else (st.1 + 1, st.2)
            else (st.1 + 1, st.2)) (j, S₀)).2 =
            S₀ + (es.foldl (fun (st : ℕ × ℂ) e' ↦
              if hst : st.1 < exps.length then
                if e'.getD d 0 = m then
                  (st.1 + 1, st.2 + tupleAt xs exps.length coeffOff hc ⟨st.1, hst⟩ *
                    evalMonomial (tupleAt xs d varOff hv) (e'.take d))
                else (st.1 + 1, st.2)
              else (st.1 + 1, st.2)) (j, 0)).2 := by
        clear hidx ih hlen idx
        induction es with
        | nil => intro j S₀; simp
        | cons e' es' ih' =>
          intro j S₀; simp only [List.foldl_cons]; split_ifs
          · rw [ih' (j + 1) (S₀ + _), ih' (j + 1) (0 + _), zero_add]; ring
          · exact ih' (j + 1) S₀
          · exact ih' (j + 1) S₀
      have hfin :
          (∑ t : Fin (e :: es).length,
            if (e :: es)[t.1].getD d 0 = m then
              tupleAt xs exps.length coeffOff hc ⟨idx + t.1, by have := t.2; omega⟩ *
                evalMonomial (tupleAt xs d varOff hv) ((e :: es)[t.1].take d)
            else 0) =
          (if e.getD d 0 = m then
            tupleAt xs exps.length coeffOff hc ⟨idx, hidx⟩ *
              evalMonomial (tupleAt xs d varOff hv) (e.take d)
          else 0) +
            ∑ t : Fin es.length,
              if es[t.1].getD d 0 = m then
                tupleAt xs exps.length coeffOff hc
                    ⟨idx + (t.1 + 1), by have := t.2; simp at hlen; omega⟩ *
                  evalMonomial (tupleAt xs d varOff hv) (es[t.1].take d)
              else 0 :=
        Fin.sum_univ_succ (fun t : Fin (e :: es).length ↦
          if (e :: es)[t.1].getD d 0 = m then
            tupleAt xs exps.length coeffOff hc ⟨idx + t.1, by have := t.2; omega⟩ *
              evalMonomial (tupleAt xs d varOff hv) ((e :: es)[t.1].take d)
          else 0)
      rw [hfin]
      split_ifs with hm
      · rw [zero_add, hshift (idx + 1), ih (idx + 1) (by simp at hlen; omega)]
        congr 1; refine Finset.sum_congr rfl fun t _ ↦ ?_
        split_ifs
        · congr 2; exact Fin.ext (by dsimp; omega)
        · rfl
      · rw [ih (idx + 1) (by simp at hlen; omega), zero_add]
        refine Finset.sum_congr rfl fun t _ ↦ ?_
        split_ifs
        · congr 2; exact Fin.ext (by dsimp; omega)
        · rfl
  have hzero : realizeCpx xs (rZeroTerm (k := k), rZeroTerm) = 0 := by
    apply Complex.ext <;> simp [realizeCpx, rRealize_zero]
  have h1 := haux exps 0 (rZeroTerm, rZeroTerm)
  rw [hzero, zero_add] at h1
  rw [evalLeadTerm_def, h1, hfold_sum exps 0 (by simp)]
  rw [mvPolyOfCoeffs_def, map_sum, ← Polynomial.lcoeff_apply (R := MvPolynomial (Fin d) ℂ),
    map_sum, map_sum]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [Polynomial.lcoeff_apply]
  have hbd := expsBoxTU_length_and_bound d D m exps[j.1] (List.getElem_mem j.2)
  have hC : finLastEquiv d ℂ (MvPolynomial.C (tupleAt xs exps.length coeffOff hc j)) =
      Polynomial.C (MvPolynomial.C (tupleAt xs exps.length coeffOff hc j)) := by
    have h : (MvPolynomial.C (tupleAt xs exps.length coeffOff hc j) :
          MvPolynomial (Fin (d + 1)) ℂ) =
        MvPolynomial.rename (Fin.castSucc (n := d))
          (MvPolynomial.C (tupleAt xs exps.length coeffOff hc j)) :=
      (MvPolynomial.rename_C (Fin.castSucc (n := d)) _).symm
    rw [h, ← finLastEquiv_symm_C, AlgEquiv.apply_symm_apply]
  have hmon : finLastEquiv d ℂ
      (MvPolynomial.C (tupleAt xs exps.length coeffOff hc j) * mvPolyOfMonomial (d + 1) exps[j.1]) =
      Polynomial.C (MvPolynomial.C (tupleAt xs exps.length coeffOff hc j) *
        mvPolyOfMonomial d (exps[j.1].take d)) *
        Polynomial.X ^ (exps[j.1].getD d 0) := by
    rw [mvPolyOfMonomial_eq_monomial, mvPolyOfMonomial_eq_monomial, MvPolynomial.monomial_eq,
      MvPolynomial.monomial_eq, map_one, one_mul, map_one, one_mul,
      Finsupp.prod_fintype _ _ (by simp), Fin.prod_univ_castSucc,
      Finsupp.prod_fintype _ _ (by simp)]
    simp only [toFinsupp_apply, map_mul, map_prod, map_pow,
      finLastEquiv_X_last', finLastEquiv_X_castSucc']
    rw [hC, ← mul_assoc]
    congr 1
    simp only [← map_pow, ← map_prod, ← map_mul]
    congr 2
    refine Finset.prod_congr rfl fun i _ ↦ ?_
    have hi : i.1 < exps[j.1].length := by omega
    have hi2 : i.1 < (exps[j.1].take d).length := by simp [hbd.1]
    simp [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hi, List.getElem?_eq_getElem hi2]
  rw [hmon, Polynomial.coeff_C_mul_X_pow]
  simp only [List.getD_eq_getElem?_getD, eq_comm (a := m)]
  split_ifs with ha
  · simp [eval_mvPolyOfMonomial]
  · simp

lemma realize_isConstCpxPolyFormula {k : ℕ} (xs : Fin k → ℝ) (v coeffOff : ℕ)
    (exps : List (List ℕ)) (hc : coeffOff + 2 * exps.length ≤ k)
    (hnodup : exps.Nodup) (hlen : ∀ e ∈ exps, e.length = v) :
    (isConstCpxPolyFormula v coeffOff exps hc).Realize Empty.elim xs ↔
      ∃ c₀ : ℂ, mvPolyOfCoeffs v exps (tupleAt xs exps.length coeffOff hc) = MvPolynomial.C c₀ := by
  have haux : ∀ (l : List (List ℕ)) (idx : ℕ) (φ : lOring.BoundedFormula Empty k),
      (l.foldl (fun (st : ℕ × lOring.BoundedFormula Empty k) e ↦
        if hst : st.1 < exps.length then
          if e = List.replicate v 0 then (st.1 + 1, st.2)
          else
            let cz := (rVarTerm ⟨coeffOff + 2 * st.1, by omega⟩ =' rZeroTerm) ⊓
              (rVarTerm ⟨coeffOff + 2 * st.1 + 1, by omega⟩ =' rZeroTerm)
            (st.1 + 1, st.2 ⊓ cz)
        else (st.1 + 1, st.2)) (idx, φ)).2.Realize Empty.elim xs ↔
        φ.Realize Empty.elim xs ∧ ∀ t : Fin l.length, ∀ hlt : idx + t.1 < exps.length,
          l[t.1] ≠ List.replicate v 0 →
          tupleAt xs exps.length coeffOff hc ⟨idx + t.1, hlt⟩ = 0 := by
    intro l
    induction l with
    | nil => intro _ _; simp
    | cons e es ih =>
      intro idx φ
      simp only [List.foldl_cons]
      split_ifs with hst he
      · rw [ih (idx + 1) φ]
        constructor
        · rintro ⟨hφ, hall⟩; refine ⟨hφ, fun t ↦ ?_⟩
          refine Fin.cases (fun _ ht0 ↦ absurd he (by simpa using ht0)) (fun t' hlt ht' ↦ ?_) t
          simp only [Fin.val_succ] at hlt
          simpa [Nat.add_assoc, Nat.add_comm 1 t'.1] using
            hall t' (by have := t'.2; omega) (by simpa using ht')
        · rintro ⟨hφ, hall⟩; refine ⟨hφ, fun t hlt ht ↦ ?_⟩
          simpa [Nat.add_assoc, Nat.add_comm 1 t.1] using
            hall ⟨t.1 + 1, by simp⟩ (by have := t.2; simp at *; omega) (by simpa using ht)
      · rw [ih (idx + 1)]
        have hcz : ((rVarTerm (k := k) ⟨coeffOff + 2 * idx, by omega⟩ =' rZeroTerm) ⊓
            (rVarTerm (k := k) ⟨coeffOff + 2 * idx + 1, by omega⟩ =' rZeroTerm)).Realize
              Empty.elim xs ↔
            tupleAt xs exps.length coeffOff hc ⟨idx, hst⟩ = 0 := by
          simp [BoundedFormula.realize_inf, BoundedFormula.realize_bdEqual, rRealize_var,
            rRealize_zero, Complex.ext_iff, tupleAt]
        rw [BoundedFormula.realize_inf, hcz]
        constructor
        · rintro ⟨⟨hφ, h0⟩, hall⟩; refine ⟨hφ, fun t ↦ ?_⟩
          refine Fin.cases (fun _ _ ↦ h0) (fun t' hlt ht' ↦ ?_) t
          simp only [Fin.val_succ] at hlt
          simpa [Nat.add_assoc, Nat.add_comm 1 t'.1] using
            hall t' (by have := t'.2; omega) (by simpa using ht')
        · rintro ⟨hφ, hall⟩; refine ⟨⟨hφ, hall ⟨0, by simp⟩ hst (by simpa using he)⟩,
            fun t hlt ht ↦ ?_⟩
          simpa [Nat.add_assoc, Nat.add_comm 1 t.1] using
            hall ⟨t.1 + 1, by simp⟩ (by have := t.2; simp at *; omega) (by simpa using ht)
      · rw [ih (idx + 1)]
        constructor
        · rintro ⟨hφ, _⟩; exact ⟨hφ, fun _ hlt _ ↦ by omega⟩
        · rintro ⟨hφ, _⟩; exact ⟨hφ, fun _ hlt _ ↦ by omega⟩
  have h1 := haux exps 0 ⊤
  simp only [BoundedFormula.realize_top, true_and, zero_add] at h1
  rw [isConstCpxPolyFormula_def, h1]
  constructor
  · intro hall
    let c := tupleAt xs exps.length coeffOff hc
    let c₀ : ℂ := ∑ j : Fin exps.length, if exps[j.1] = List.replicate v 0 then c j else 0
    refine ⟨c₀, ?_⟩
    rw [mvPolyOfCoeffs_def]
    dsimp [c₀]
    rw [map_sum]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    by_cases he : exps[j.1] = List.replicate v 0
    · simp only [he, ↓reduceIte]
      rw [mvPolyOfMonomial_eq_monomial]
      have h0 : toFinsupp v (List.replicate v 0) = 0 := by
        ext i; simp [toFinsupp_apply, List.getD_eq_getElem?_getD]
      rw [h0]; simp only [MvPolynomial.monomial_zero', map_one, mul_one, c]
    · simp only [he, ↓reduceIte]
      rw [hall j j.2 he, map_zero, zero_mul]
  · rintro ⟨c₀, hC⟩ j _ hne
    have hcoeff := coeff_mvPolyOfCoeffs hnodup hlen (tupleAt xs exps.length coeffOff hc) j
    have h0ne : toFinsupp v exps[j.1] ≠ 0 := fun h0 ↦ by
      apply hne
      apply toFinsupp_inj (hlen _ (List.getElem_mem j.2)) (by simp)
      ext i
      have hi := congrFun (congrArg DFunLike.coe h0) i
      simpa [toFinsupp_apply, List.getD_eq_getElem?_getD] using hi
    rw [hC, MvPolynomial.coeff_C] at hcoeff
    simp only [h0ne.symm, ↓reduceIte] at hcoeff
    exact hcoeff.symm

lemma realize_sumSqRatDiffTerm {k : ℕ} (xs : Fin k → ℝ) (n d zOff hOff gBaseOff tuOff : ℕ)
    (expsT expsTU : List (List ℕ)) (hz : zOff + 2 * n ≤ k) (hh : hOff + 2 * expsT.length ≤ k)
    (hg : gBaseOff + 2 * n * expsTU.length ≤ k) (htu : tuOff + 2 * (d + 1) ≤ k) :
    (sumSqRatDiffTerm n d zOff hOff gBaseOff tuOff expsT expsTU hz hh hg htu).realize
        (Sum.elim Empty.elim xs) =
      ∑ j : Fin n, Complex.normSq
        (MvPolynomial.eval (tupleAt xs d tuOff (by omega))
          (mvPolyOfCoeffs d expsT (tupleAt xs expsT.length hOff hh)) *
          tupleAt xs n zOff hz j -
        MvPolynomial.eval (tupleAt xs (d + 1) tuOff htu)
          (mvPolyOfCoeffs (d + 1) expsTU (fun t ↦
            tupleAt xs (n * expsTU.length) gBaseOff (by nlinarith) ⟨j.1 * expsTU.length + t.1, by
              have := t.2; nlinarith [j.2]⟩))) := by
  let hP := mvPolyOfCoeffs d expsT (tupleAt xs expsT.length hOff hh)
  let gP : Fin n → MvPolynomial (Fin (d + 1)) ℂ := fun j ↦
    mvPolyOfCoeffs (d + 1) expsTU (fun t ↦
      tupleAt xs (n * expsTU.length) gBaseOff (by nlinarith) ⟨j.1 * expsTU.length + t.1, by
        have := t.2; nlinarith [j.2]⟩)
  have haux : ∀ (m : ℕ) (hm : m ≤ n) (acc : lOring.Term (Empty ⊕ Fin k)),
      ((List.range m).foldl (fun acc j ↦
        if hj : j < n then
          let zj := (rVarTerm ⟨zOff + 2 * j, by omega⟩, rVarTerm ⟨zOff + 2 * j + 1, by omega⟩)
          let hT := evalCpxPolyTerm (k := k) d hOff tuOff expsT hh (by omega)
          let gj := evalCpxPolyTerm (k := k) (d + 1) (gBaseOff + 2 * j * expsTU.length) tuOff
            expsTU (by
              have hmul : (2 * j + 2) * expsTU.length ≤ (2 * n) * expsTU.length :=
                Nat.mul_le_mul_right _ (by omega)
              nlinarith) htu
          let hz_j := cpxMulTerm hT zj
          let diffRe := rAddTerm hz_j.1 (rNegTerm gj.1)
          let diffIm := rAddTerm hz_j.2 (rNegTerm gj.2)
          rAddTerm acc (rAddTerm (rMulTerm diffRe diffRe) (rMulTerm diffIm diffIm))
        else acc) acc).realize (Sum.elim Empty.elim xs) =
        acc.realize (Sum.elim Empty.elim xs) +
          ∑ j : Fin m, Complex.normSq
            (MvPolynomial.eval (tupleAt xs d tuOff (by omega)) hP *
              tupleAt xs n zOff hz ⟨j.1, lt_of_lt_of_le j.2 hm⟩ -
            MvPolynomial.eval (tupleAt xs (d + 1) tuOff htu)
              (gP ⟨j.1, lt_of_lt_of_le j.2 hm⟩)) := by
    intro m
    induction m with
    | zero => intro _ acc; simp
    | succ m ih =>
      intro hm acc
      rw [List.range_succ, List.foldl_append, List.foldl_cons, List.foldl_nil]
      have hmn : m < n := hm
      simp only [hmn, ↓reduceDIte]
      rw [rRealize_add, ih (Nat.le_of_lt hmn)]
      rw [rRealize_add, rRealize_mul, rRealize_mul, rRealize_add, rRealize_add,
        rRealize_neg, rRealize_neg, Fin.sum_univ_castSucc]
      have hdiff : ∀ (a b : ℂ), (a.re + -b.re) * (a.re + -b.re) +
          (a.im + -b.im) * (a.im + -b.im) = Complex.normSq (a - b) := fun a b ↦ by
        simp [Complex.normSq_apply, sub_eq_add_neg]
      have hhT := realizeCpx_evalCpxPolyTerm xs d hOff tuOff expsT hh (by omega)
      have hgj_bound : gBaseOff + 2 * m * expsTU.length + 2 * expsTU.length ≤ k := by
        have hmul : (2 * m + 2) * expsTU.length ≤ (2 * n) * expsTU.length :=
          Nat.mul_le_mul_right _ (by omega)
        nlinarith
      have hgj := realizeCpx_evalCpxPolyTerm xs (d + 1) (gBaseOff + 2 * m * expsTU.length) tuOff
        expsTU hgj_bound htu
      have hg_eq : MvPolynomial.eval (tupleAt xs (d + 1) tuOff htu) (gP ⟨m, hmn⟩) =
          realizeCpx xs (evalCpxPolyTerm (k := k) (d + 1) (gBaseOff + 2 * m * expsTU.length)
            tuOff expsTU hgj_bound htu) := by
        rw [hgj]
        congr 1; dsimp [gP]; congr 1; funext t
        simp only [tupleAt]
        congr 1 <;> congr 1 <;> ext <;> dsimp <;> ring
      have hmul_eq : MvPolynomial.eval (tupleAt xs d tuOff (by omega)) hP *
            tupleAt xs n zOff hz ⟨m, hmn⟩ =
          realizeCpx xs (cpxMulTerm
            (evalCpxPolyTerm (k := k) d hOff tuOff expsT hh (by omega))
            (rVarTerm ⟨zOff + 2 * m, by omega⟩, rVarTerm ⟨zOff + 2 * m + 1, by omega⟩)) := by
        rw [realizeCpx_cpxMul, hhT]
        congr 1; apply Complex.ext <;> simp [realizeCpx, rRealize_var, tupleAt]
      let lhsTerm := evalCpxPolyTerm (k := k) d hOff tuOff expsT hh (by omega)
      let zTerm := (rVarTerm (k := k) ⟨zOff + 2 * m, by omega⟩,
        rVarTerm (k := k) ⟨zOff + 2 * m + 1, by omega⟩)
      let rhsTerm := evalCpxPolyTerm (k := k) (d + 1) (gBaseOff + 2 * m * expsTU.length)
        tuOff expsTU hgj_bound htu
      have hdiff' : ((cpxMulTerm lhsTerm zTerm).1.realize (Sum.elim Empty.elim xs) +
            -(rhsTerm.1.realize (Sum.elim Empty.elim xs))) *
          ((cpxMulTerm lhsTerm zTerm).1.realize (Sum.elim Empty.elim xs) +
            -(rhsTerm.1.realize (Sum.elim Empty.elim xs))) +
          ((cpxMulTerm lhsTerm zTerm).2.realize (Sum.elim Empty.elim xs) +
            -(rhsTerm.2.realize (Sum.elim Empty.elim xs))) *
          ((cpxMulTerm lhsTerm zTerm).2.realize (Sum.elim Empty.elim xs) +
            -(rhsTerm.2.realize (Sum.elim Empty.elim xs))) =
          Complex.normSq (MvPolynomial.eval (tupleAt xs d tuOff (by omega)) hP *
            tupleAt xs n zOff hz ⟨m, hmn⟩ -
            MvPolynomial.eval (tupleAt xs (d + 1) tuOff htu) (gP ⟨m, hmn⟩)) := by
        rw [hmul_eq, hg_eq]
        exact hdiff (realizeCpx xs (cpxMulTerm lhsTerm zTerm)) (realizeCpx xs rhsTerm)
      rw [hdiff']
      simp only [Fin.val_castSucc, Fin.val_last]
      ring
  have h1 := haux n le_rfl rZeroTerm
  rw [rRealize_zero, zero_add] at h1
  rw [sumSqRatDiffTerm_def]
  exact h1

lemma realize_memClosureCFormula {k : ℕ} (xs : Fin k → ℝ) (n coeffOff zOff : ℕ)
    (s : List ℕ × ℕ × ℕ) (hc : coeffOff + compVarCount n s ≤ k) (hz : zOff + 2 * n ≤ k) :
    let d := s.1.length
    let expsT := expsBox d s.2.1
    let expsTU := expsBoxTU d s.2.1 s.2.2
    let ltu := expsTU.length
    let lt := expsT.length
    let hOff := coeffOff + 2 * ltu
    let gBaseOff := hOff + 2 * lt
    let F := mvPolyOfCoeffs (d + 1) expsTU (tupleAt xs ltu coeffOff (by
      have htmp := compVarCount_def n s ▸ hc
      dsimp only at htmp
      dsimp only [d, expsT, expsTU, ltu, lt]
      omega))
    let h := mvPolyOfCoeffs d expsT (tupleAt xs lt hOff (by
      have htmp := compVarCount_def n s ▸ hc
      dsimp only at htmp
      dsimp only [d, expsT, expsTU, ltu, lt, hOff]
      omega))
    let g : Fin n → MvPolynomial (Fin (d + 1)) ℂ := fun j ↦
      mvPolyOfCoeffs (d + 1) expsTU (fun t ↦
        tupleAt xs (n * ltu) gBaseOff (by
          have htmp := compVarCount_def n s ▸ hc
          dsimp only at htmp
          dsimp only [d, expsT, expsTU, ltu, lt, gBaseOff, hOff]
          nlinarith)
          ⟨j.1 * ltu + t.1, by have := t.2; nlinarith [j.2]⟩)
    (memClosureCFormula n coeffOff zOff s hc hz).Realize Empty.elim xs ↔
      tupleAt xs n zOff hz ∈ closure (rationalImage F h g) := by
  intro d expsT expsTU ltu lt hOff gBaseOff F h g
  have hc' : coeffOff + (2 * ltu + 2 * lt + 2 * n * ltu) ≤ k := by
    have htmp := compVarCount_def n s ▸ hc
    dsimp only at htmp
    exact htmp
  rw [memClosureCFormula_def]
  dsimp only
  rw [realize_iterAll_iff]
  simp only [BoundedFormula.realize_imp, rRealize_lt, rRealize_zero, rRealize_var,
    realize_iterEx_iff, BoundedFormula.realize_inf, BoundedFormula.realize_not,
    realize_cpxZero]
  have h1 :
      (∀ ε : ℝ, 0 < ε → ∃ (T : Fin d → ℂ) (U : ℂ),
        MvPolynomial.eval (Fin.snoc T U) F = 0 ∧
        MvPolynomial.eval T h ≠ 0 ∧
        ∑ j : Fin n, Complex.normSq (MvPolynomial.eval T h * tupleAt xs n zOff hz j -
          MvPolynomial.eval (Fin.snoc T U) (g j)) < ε * Complex.normSq (MvPolynomial.eval T h)) ↔
        tupleAt xs n zOff hz ∈ closure (rationalImage F h g) := by
    refine ⟨fun H ↦ Metric.mem_closure_iff.2 fun δ hδ ↦ ?_, fun hcl ε hε ↦ ?_⟩
    · obtain ⟨T, U, hF0, hh0, hlt⟩ := H (δ ^ 2 / (n + 1 : ℝ)) (by positivity)
      let w : Fin n → ℂ := fun j ↦ MvPolynomial.eval (Fin.snoc T U) (g j) / MvPolynomial.eval T h
      refine ⟨w, (mem_rationalImage_iff F h g w).2 ⟨T, U, hF0, hh0, fun j ↦
        mul_div_cancel₀ _ hh0⟩, ?_⟩
      rw [dist_pi_lt_iff hδ]
      intro j
      rw [Complex.dist_eq]
      have hj_le : Complex.normSq (tupleAt xs n zOff hz j - w j) ≤
          ∑ j' : Fin n, Complex.normSq (tupleAt xs n zOff hz j' - w j') :=
        Finset.single_le_sum (fun j' _ ↦ Complex.normSq_nonneg (tupleAt xs n zOff hz j' - w j'))
          (Finset.mem_univ j)
      have hsum_eq : (∑ j' : Fin n, Complex.normSq (tupleAt xs n zOff hz j' - w j')) *
          Complex.normSq (MvPolynomial.eval T h) =
          ∑ j' : Fin n, Complex.normSq (MvPolynomial.eval T h * tupleAt xs n zOff hz j' -
            MvPolynomial.eval (Fin.snoc T U) (g j')) := by
        rw [Finset.sum_mul]
        refine Finset.sum_congr rfl fun j' _ ↦ ?_
        rw [← Complex.normSq_mul]
        congr 1; dsimp only [w]; rw [sub_mul, div_mul_cancel₀ _ hh0, mul_comm]
      have hh_pos : 0 < Complex.normSq (MvPolynomial.eval T h) := Complex.normSq_pos.2 hh0
      have hlt' : ∑ j' : Fin n, Complex.normSq (tupleAt xs n zOff hz j' - w j') < δ ^ 2 := by
        rw [← mul_lt_mul_iff_left₀ hh_pos, hsum_eq]
        refine hlt.trans_le ?_
        refine mul_le_mul_of_nonneg_right ?_ hh_pos.le
        exact div_le_self (by positivity) (by norm_num)
      have hj_lt : ‖tupleAt xs n zOff hz j - w j‖ ^ 2 < δ ^ 2 := by
        rw [← Complex.normSq_eq_norm_sq]
        exact hj_le.trans_lt hlt'
      nlinarith [norm_nonneg (tupleAt xs n zOff hz j - w j)]
    · obtain ⟨w, hw, hdist⟩ :=
        Metric.mem_closure_iff.1 hcl (Real.sqrt (ε / (n + 1 : ℝ))) (by positivity)
      rw [mem_rationalImage_iff] at hw
      obtain ⟨T, U, hF0, hh0, hwg⟩ := hw
      refine ⟨T, U, hF0, hh0, ?_⟩
      have hterm_lt : ∀ j : Fin n,
          Complex.normSq (MvPolynomial.eval T h * tupleAt xs n zOff hz j -
            MvPolynomial.eval (Fin.snoc T U) (g j)) <
            (ε / (n + 1 : ℝ)) * Complex.normSq (MvPolynomial.eval T h) := fun j ↦ by
        rw [← hwg j, ← mul_sub, Complex.normSq_mul,
          mul_comm (Complex.normSq (MvPolynomial.eval T h))]
        refine mul_lt_mul_of_pos_right ?_ (Complex.normSq_pos.2 hh0)
        have hj := (dist_pi_lt_iff (by positivity)).1 hdist j
        rw [Complex.dist_eq] at hj
        have hj2 := sq_lt_sq' (by linarith [norm_nonneg (tupleAt xs n zOff hz j - w j)]) hj
        rw [← Complex.normSq_eq_norm_sq, Real.sq_sqrt (by positivity)] at hj2
        exact hj2
      have hsum_le : ∑ j : Fin n, Complex.normSq (MvPolynomial.eval T h * tupleAt xs n zOff hz j -
          MvPolynomial.eval (Fin.snoc T U) (g j)) ≤
          (n : ℝ) * ((ε / (n + 1 : ℝ)) * Complex.normSq (MvPolynomial.eval T h)) := by
        refine (Finset.sum_le_sum fun j _ ↦ (hterm_lt j).le).trans ?_
        simp
      refine hsum_le.trans_lt ?_
      have hn_lt : (n : ℝ) * (ε / (n + 1 : ℝ)) < ε := by
        rw [mul_div_assoc', div_lt_iff₀ (by positivity)]
        linarith
      simpa [mul_assoc] using mul_lt_mul_of_pos_right hn_lt (Complex.normSq_pos.2 hh0)
  refine Iff.trans ?_ h1
  constructor
  · intro H ε hε
    let epsV : Fin 1 → ℝ := fun _ ↦ ε
    obtain ⟨ys', ⟨hF0, hh0⟩, hlt⟩ := H epsV (by
      have hk0 : (⟨k, by omega⟩ : Fin (k + 1)) = ⟨k + (⟨0, by omega⟩ : Fin 1).1, by omega⟩ := rfl
      rw [hk0, finAppend_right]; exact hε)
    let TU := tupleAt ys' (d + 1) 0 (by dsimp only [d]; omega)
    refine ⟨Fin.init TU, TU (Fin.last d), ?_, ?_, ?_⟩
    · have hsn : Fin.snoc (Fin.init TU) (TU (Fin.last d)) = TU := Fin.snoc_init_self TU
      rw [hsn]
      have hF_eq := realizeCpx_evalCpxPolyTerm (finAppend (finAppend xs epsV) ys') (d + 1)
        coeffOff (k + 1) expsTU (by dsimp only [d, expsT, expsTU, ltu, lt] at hc' ⊢; omega)
        le_rfl
      have htu : tupleAt (finAppend (finAppend xs epsV) ys') (d + 1) (k + 1)
          le_rfl = TU := by
        simpa using tupleAt_finAppend_right (finAppend xs epsV) ys' (d + 1) 0
          (by dsimp only [d]; omega)
      have hcoeff : tupleAt (finAppend (finAppend xs epsV) ys') ltu coeffOff
          (by dsimp only [d, expsT, expsTU, ltu, lt] at hc' ⊢; omega) =
          tupleAt xs ltu coeffOff (by dsimp only [d, expsT, expsTU, ltu, lt] at hc' ⊢; omega) := by
        rw [tupleAt_finAppend_left _ _ _ _
            (by dsimp only [d, expsT, expsTU, ltu, lt] at hc' ⊢; omega),
          tupleAt_finAppend_left _ _ _ _
            (by dsimp only [d, expsT, expsTU, ltu, lt] at hc' ⊢; omega)]
      change (MvPolynomial.eval TU) (mvPolyOfCoeffs (d + 1) expsTU
        (tupleAt xs ltu coeffOff (by dsimp only [d, expsT, expsTU, ltu, lt] at hc' ⊢; omega))) = 0
      rw [← htu, ← hcoeff, ← hF_eq]; exact hF0
    · have hh_eq := realizeCpx_evalCpxPolyTerm (finAppend (finAppend xs epsV) ys') d
        hOff (k + 1) expsT (by dsimp only [d, expsT, expsTU, ltu, lt, hOff] at hc' ⊢; omega)
        (by dsimp only [d]; omega)
      have htu : tupleAt (finAppend (finAppend xs epsV) ys') d (k + 1)
          (by dsimp only [d]; omega) = Fin.init TU := by
        ext i
        have hr := congrFun (tupleAt_finAppend_right (finAppend xs epsV) ys' (d + 1) 0
          (by dsimp only [d]; omega)) i.castSucc
        simpa [TU, tupleAt, Fin.init_def] using hr
      have hcoeff : tupleAt (finAppend (finAppend xs epsV) ys') lt hOff
          (by dsimp only [d, expsT, expsTU, ltu, lt, hOff] at hc' ⊢; omega) =
          tupleAt xs lt hOff (by dsimp only [d, expsT, expsTU, ltu, lt, hOff] at hc' ⊢; omega) := by
        rw [tupleAt_finAppend_left _ _ _ _
            (by dsimp only [d, expsT, expsTU, ltu, lt, hOff] at hc' ⊢; omega),
          tupleAt_finAppend_left _ _ _ _
            (by dsimp only [d, expsT, expsTU, ltu, lt, hOff] at hc' ⊢; omega)]
      change MvPolynomial.eval (Fin.init TU) (mvPolyOfCoeffs d expsT
        (tupleAt xs lt hOff (by dsimp only [d, expsT, expsTU, ltu, lt, hOff] at hc' ⊢; omega))) ≠ 0
      rw [← htu, ← hcoeff, ← hh_eq]; exact hh0
    · have hsum := realize_sumSqRatDiffTerm (finAppend (finAppend xs epsV) ys')
        n d zOff hOff gBaseOff (k + 1) expsT expsTU (by omega)
        (by dsimp only [d, expsT, expsTU, ltu, lt, hOff] at hc' ⊢; omega)
        (by dsimp only [d, expsT, expsTU, ltu, lt, hOff, gBaseOff] at hc' ⊢; nlinarith)
        le_rfl
      have hsn : Fin.snoc (Fin.init TU) (TU (Fin.last d)) = TU := Fin.snoc_init_self TU
      have htu1 : tupleAt (finAppend (finAppend xs epsV) ys') d (k + 1)
          (by dsimp only [d]; omega) = Fin.init TU := by
        ext i
        have hr := congrFun (tupleAt_finAppend_right (finAppend xs epsV) ys' (d + 1) 0
          (by dsimp only [d]; omega)) i.castSucc
        simpa [TU, tupleAt, Fin.init_def] using hr
      have htu2 : tupleAt (finAppend (finAppend xs epsV) ys') (d + 1) (k + 1)
          le_rfl = TU := by
        simpa using tupleAt_finAppend_right (finAppend xs epsV) ys' (d + 1) 0
          (by dsimp only [d]; omega)
      have hz_eq : tupleAt (finAppend (finAppend xs epsV) ys') n zOff (by omega) =
          tupleAt xs n zOff hz := by
        rw [tupleAt_finAppend_left _ _ _ _ (by omega), tupleAt_finAppend_left _ _ _ _ hz]
      have hc1 : tupleAt (finAppend (finAppend xs epsV) ys') lt hOff
          (by dsimp only [d, expsT, expsTU, ltu, lt, hOff] at hc' ⊢; omega) =
          tupleAt xs lt hOff
            (by dsimp only [d, expsT, expsTU, ltu, lt, hOff] at hc' ⊢; omega) := by
        rw [tupleAt_finAppend_left _ _ _ _
            (by dsimp only [d, expsT, expsTU, ltu, lt, hOff] at hc' ⊢; omega),
          tupleAt_finAppend_left _ _ _ _
            (by dsimp only [d, expsT, expsTU, ltu, lt, hOff] at hc' ⊢; omega)]
      have hc2 : tupleAt (finAppend (finAppend xs epsV) ys') (n * ltu) gBaseOff
          (by dsimp only [d, expsT, expsTU, ltu, lt, hOff, gBaseOff] at hc' ⊢; nlinarith) =
          tupleAt xs (n * ltu) gBaseOff
            (by dsimp only [d, expsT, expsTU, ltu, lt, hOff, gBaseOff] at hc' ⊢; nlinarith) := by
        rw [tupleAt_finAppend_left _ _ _ _
            (by dsimp only [d, expsT, expsTU, ltu, lt, hOff, gBaseOff] at hc' ⊢; nlinarith),
          tupleAt_finAppend_left _ _ _ _
            (by dsimp only [d, expsT, expsTU, ltu, lt, hOff, gBaseOff] at hc' ⊢; nlinarith)]
      dsimp only [d, expsT, expsTU, ltu, lt, hOff, gBaseOff] at hsum htu1 htu2 hz_eq hc1 hc2 hsn ⊢
      rw [hsum, htu1, htu2, hz_eq, hc1, hc2] at hlt
      rw [hsn]
      have heps : (rVarTerm (k := k + 1 + 2 * (d + 1)) ⟨k, by omega⟩).realize
          (Sum.elim Empty.elim (finAppend (finAppend xs epsV) ys')) = ε := by
        have hk0 : (⟨k, by omega⟩ : Fin (k + 1)) =
            ⟨k + (⟨0, by omega⟩ : Fin 1).1, by omega⟩ := rfl
        rw [rRealize_var, finAppend_left (finAppend xs epsV) ys' ⟨k, by omega⟩, hk0,
          finAppend_right]
      have hh_eq := realizeCpx_evalCpxPolyTerm (finAppend (finAppend xs epsV) ys') d
        hOff (k + 1) expsT (by dsimp only [d, expsT, expsTU, ltu, lt, hOff] at hc' ⊢; omega)
        (by dsimp only [d]; omega)
      let hTerm := evalCpxPolyTerm (k := k + 1 + 2 * (d + 1)) d hOff (k + 1) expsT
        (by dsimp only [d, expsT, expsTU, ltu, lt, hOff] at hc' ⊢; omega)
        (by dsimp only [d]; omega)
      have hnsq : (rAddTerm (rMulTerm hTerm.1 hTerm.1) (rMulTerm hTerm.2 hTerm.2)).realize
          (Sum.elim Empty.elim (finAppend (finAppend xs epsV) ys')) =
          Complex.normSq (MvPolynomial.eval (Fin.init TU) h) := by
        have hh_eval : realizeCpx (finAppend (finAppend xs epsV) ys') hTerm =
            MvPolynomial.eval (Fin.init TU) h := by
          rw [hh_eq, htu1, hc1]
        rw [rRealize_add, rRealize_mul, rRealize_mul, ← hh_eval]
        simp [realizeCpx, Complex.normSq_apply]
      rw [rRealize_mul, heps, hnsq] at hlt
      exact hlt
  · intro H ys hys
    have hε : 0 < ys ⟨0, by omega⟩ := by
      have hk0 : (⟨k, by omega⟩ : Fin (k + 1)) = ⟨k + (⟨0, by omega⟩ : Fin 1).1, by omega⟩ := rfl
      rw [hk0, finAppend_right] at hys
      exact hys
    obtain ⟨T, U, hF0, hh0, hlt⟩ := H (ys ⟨0, by omega⟩) hε
    refine ⟨cpxToRealVec (Fin.snoc T U), ⟨?_, ?_⟩, ?_⟩
    · have hF_eq := realizeCpx_evalCpxPolyTerm
        (finAppend (finAppend xs ys) (cpxToRealVec (Fin.snoc T U))) (d + 1)
        coeffOff (k + 1) expsTU (by dsimp only [d, expsT, expsTU, ltu, lt] at hc' ⊢; omega)
        (by omega)
      have htu : tupleAt (finAppend (finAppend xs ys) (cpxToRealVec (Fin.snoc T U)))
          (d + 1) (k + 1) (by omega) = Fin.snoc T U := by
        simpa using (tupleAt_finAppend_right (finAppend xs ys)
          (cpxToRealVec (Fin.snoc T U)) (d + 1) 0 (by omega)).trans
          (tupleAt_cpxToRealVec (Fin.snoc T U))
      have hc1 : tupleAt (finAppend (finAppend xs ys) (cpxToRealVec (Fin.snoc T U)))
          ltu coeffOff (by dsimp only [d, expsT, expsTU, ltu, lt] at hc' ⊢; omega) =
          tupleAt xs ltu coeffOff (by dsimp only [d, expsT, expsTU, ltu, lt] at hc' ⊢; omega) := by
        rw [tupleAt_finAppend_left _ _ _ _
            (by dsimp only [d, expsT, expsTU, ltu, lt] at hc' ⊢; omega),
          tupleAt_finAppend_left _ _ _ _
            (by dsimp only [d, expsT, expsTU, ltu, lt] at hc' ⊢; omega)]
      dsimp only [d, expsTU, ltu] at hF_eq htu hc1 ⊢
      rw [hF_eq, htu, hc1]; exact hF0
    · have hh_eq := realizeCpx_evalCpxPolyTerm
        (finAppend (finAppend xs ys) (cpxToRealVec (Fin.snoc T U))) d
        hOff (k + 1) expsT (by dsimp only [d, expsT, expsTU, ltu, lt, hOff] at hc' ⊢; omega)
        (by omega)
      have htu : tupleAt (finAppend (finAppend xs ys) (cpxToRealVec (Fin.snoc T U)))
          d (k + 1) (by omega) = T := by
        ext i
        have hr := congrFun ((tupleAt_finAppend_right (finAppend xs ys)
          (cpxToRealVec (Fin.snoc T U)) (d + 1) 0 (by omega)).trans
          (tupleAt_cpxToRealVec (Fin.snoc T U))) i.castSucc
        simpa [tupleAt, Fin.snoc_castSucc] using hr
      have hc1 : tupleAt (finAppend (finAppend xs ys) (cpxToRealVec (Fin.snoc T U)))
          lt hOff (by dsimp only [d, expsT, expsTU, ltu, lt, hOff] at hc' ⊢; omega) =
          tupleAt xs lt hOff (by dsimp only [d, expsT, expsTU, ltu, lt, hOff] at hc' ⊢; omega) := by
        rw [tupleAt_finAppend_left _ _ _ _
            (by dsimp only [d, expsT, expsTU, ltu, lt, hOff] at hc' ⊢; omega),
          tupleAt_finAppend_left _ _ _ _
            (by dsimp only [d, expsT, expsTU, ltu, lt, hOff] at hc' ⊢; omega)]
      dsimp only [d, expsT, expsTU, ltu, lt, hOff] at hh_eq htu hc1 ⊢
      rw [hh_eq, htu, hc1]; exact hh0
    · have hsum := realize_sumSqRatDiffTerm
        (finAppend (finAppend xs ys) (cpxToRealVec (Fin.snoc T U)))
        n d zOff hOff gBaseOff (k + 1) expsT expsTU (by omega)
        (by dsimp only [d, expsT, expsTU, ltu, lt, hOff] at hc' ⊢; omega)
        (by dsimp only [d, expsT, expsTU, ltu, lt, hOff, gBaseOff] at hc' ⊢; nlinarith)
        (by omega)
      have htu1 : tupleAt (finAppend (finAppend xs ys) (cpxToRealVec (Fin.snoc T U)))
          d (k + 1) (by omega) = T := by
        ext i
        have hr := congrFun ((tupleAt_finAppend_right (finAppend xs ys)
          (cpxToRealVec (Fin.snoc T U)) (d + 1) 0 (by omega)).trans
          (tupleAt_cpxToRealVec (Fin.snoc T U))) i.castSucc
        simpa [tupleAt, Fin.snoc_castSucc] using hr
      have htu2 : tupleAt (finAppend (finAppend xs ys) (cpxToRealVec (Fin.snoc T U)))
          (d + 1) (k + 1) (by omega) = Fin.snoc T U := by
        simpa using (tupleAt_finAppend_right (finAppend xs ys)
          (cpxToRealVec (Fin.snoc T U)) (d + 1) 0 (by omega)).trans
          (tupleAt_cpxToRealVec (Fin.snoc T U))
      have hz_eq : tupleAt (finAppend (finAppend xs ys) (cpxToRealVec (Fin.snoc T U)))
          n zOff (by omega) = tupleAt xs n zOff hz := by
        rw [tupleAt_finAppend_left _ _ _ _ (by omega), tupleAt_finAppend_left _ _ _ _ hz]
      have hc1 : tupleAt (finAppend (finAppend xs ys) (cpxToRealVec (Fin.snoc T U)))
          lt hOff (by dsimp only [d, expsT, expsTU, ltu, lt, hOff] at hc' ⊢; omega) =
          tupleAt xs lt hOff
            (by dsimp only [d, expsT, expsTU, ltu, lt, hOff] at hc' ⊢; omega) := by
        rw [tupleAt_finAppend_left _ _ _ _
            (by dsimp only [d, expsT, expsTU, ltu, lt, hOff] at hc' ⊢; omega),
          tupleAt_finAppend_left _ _ _ _
            (by dsimp only [d, expsT, expsTU, ltu, lt, hOff] at hc' ⊢; omega)]
      have hc2 : tupleAt (finAppend (finAppend xs ys) (cpxToRealVec (Fin.snoc T U)))
          (n * ltu) gBaseOff
            (by dsimp only [d, expsT, expsTU, ltu, lt, hOff, gBaseOff] at hc' ⊢; nlinarith) =
          tupleAt xs (n * ltu) gBaseOff
            (by dsimp only [d, expsT, expsTU, ltu, lt, hOff, gBaseOff] at hc' ⊢; nlinarith) := by
        rw [tupleAt_finAppend_left _ _ _ _
            (by dsimp only [d, expsT, expsTU, ltu, lt, hOff, gBaseOff] at hc' ⊢; nlinarith),
          tupleAt_finAppend_left _ _ _ _
            (by dsimp only [d, expsT, expsTU, ltu, lt, hOff, gBaseOff] at hc' ⊢; nlinarith)]
      have heps : (rVarTerm (k := k + 1 + 2 * (d + 1)) ⟨k, by omega⟩).realize
          (Sum.elim Empty.elim (finAppend (finAppend xs ys) (cpxToRealVec (Fin.snoc T U)))) =
          ys ⟨0, by omega⟩ := by
        have hk0 : (⟨k, by omega⟩ : Fin (k + 1)) =
            ⟨k + (⟨0, by omega⟩ : Fin 1).1, by omega⟩ := rfl
        rw [rRealize_var, finAppend_left (finAppend xs ys) _ ⟨k, by omega⟩, hk0,
          finAppend_right xs ys ⟨0, by omega⟩]
      have hh_eq := realizeCpx_evalCpxPolyTerm
        (finAppend (finAppend xs ys) (cpxToRealVec (Fin.snoc T U))) d
        hOff (k + 1) expsT (by dsimp only [d, expsT, expsTU, ltu, lt, hOff] at hc' ⊢; omega)
        (by omega)
      let hTerm := evalCpxPolyTerm (k := k + 1 + 2 * (d + 1)) d hOff (k + 1) expsT
        (by dsimp only [d, expsT, expsTU, ltu, lt, hOff] at hc' ⊢; omega)
        (by omega)
      have hnsq : (rAddTerm (rMulTerm hTerm.1 hTerm.1) (rMulTerm hTerm.2 hTerm.2)).realize
          (Sum.elim Empty.elim (finAppend (finAppend xs ys) (cpxToRealVec (Fin.snoc T U)))) =
          Complex.normSq (MvPolynomial.eval T h) := by
        have hh_eval : realizeCpx (finAppend (finAppend xs ys) (cpxToRealVec (Fin.snoc T U)))
            hTerm = MvPolynomial.eval T h := by
          rw [hh_eq, htu1, hc1]
        rw [rRealize_add, rRealize_mul, rRealize_mul, ← hh_eval]
        simp [realizeCpx, Complex.normSq_apply]
      dsimp only [d, expsT, expsTU, ltu, lt, hOff, gBaseOff] at hsum htu1 htu2 hz_eq hc1 hc2 hnsq ⊢
      rw [hsum, htu1, htu2, hz_eq, hc1, hc2, rRealize_mul, heps, hnsq]
      exact hlt

lemma realize_sumSqCoordProjTerm {k : ℕ} (xs : Fin k → ℝ) (n xOff zOff : ℕ)
    (coords : List ℕ) (hx : xOff + 2 * n ≤ k) (hz : zOff + 2 * coords.length ≤ k)
    (hc : ∀ c ∈ coords, c < n) :
    (sumSqCoordProjTerm n coords.length xOff zOff hx hz coords).realize
        (Sum.elim Empty.elim xs) =
      ∑ i : Fin coords.length,
        Complex.normSq (tupleAt xs coords.length zOff hz i -
          tupleAt xs n xOff hx ⟨coords[i.1], hc _ (List.getElem_mem i.2)⟩) := by
  have haux : ∀ (l : List ℕ) (j : ℕ) (acc : lOring.Term (Empty ⊕ Fin k)),
      (∀ c ∈ l, c < n) →
      (l.foldl (fun (st : ℕ × lOring.Term (Empty ⊕ Fin k)) c ↦
        if h : st.1 < coords.length ∧ c < n then
          let dx := rAddTerm (rVarTerm ⟨zOff + 2 * st.1, by omega⟩)
            (rNegTerm (rVarTerm ⟨xOff + 2 * c, by omega⟩))
          let dy := rAddTerm (rVarTerm ⟨zOff + 2 * st.1 + 1, by omega⟩)
            (rNegTerm (rVarTerm ⟨xOff + 2 * c + 1, by omega⟩))
          (st.1 + 1, rAddTerm st.2 (rAddTerm (rMulTerm dx dx) (rMulTerm dy dy)))
        else (st.1 + 1, st.2)) (j, acc)).2.realize (Sum.elim Empty.elim xs) =
        acc.realize (Sum.elim Empty.elim xs) +
          (l.foldl (fun (st : ℕ × ℝ) c ↦
            if h : st.1 < coords.length ∧ c < n then
              (st.1 + 1, st.2 + Complex.normSq (tupleAt xs coords.length zOff hz ⟨st.1, h.1⟩ -
                tupleAt xs n xOff hx ⟨c, h.2⟩))
            else (st.1 + 1, st.2)) (j, 0)).2 := by
    intro l
    induction l with
    | nil => intro _ _ _; simp
    | cons c cs ih =>
      intro j acc hcl
      simp only [List.foldl_cons]
      have hcn : c < n := hcl c List.mem_cons_self
      have hcs : ∀ c' ∈ cs, c' < n := fun c' hc' ↦ hcl c' (List.mem_cons_of_mem c hc')
      split_ifs with h
      · rw [ih (j + 1) _ hcs, rRealize_add, rRealize_add, rRealize_mul,
          rRealize_mul, rRealize_add, rRealize_add, rRealize_neg, rRealize_neg,
          rRealize_var, rRealize_var, rRealize_var, rRealize_var]
        have hnorm : (xs ⟨zOff + 2 * j, by omega⟩ + -xs ⟨xOff + 2 * c, by omega⟩) *
              (xs ⟨zOff + 2 * j, by omega⟩ + -xs ⟨xOff + 2 * c, by omega⟩) +
            (xs ⟨zOff + 2 * j + 1, by omega⟩ + -xs ⟨xOff + 2 * c + 1, by omega⟩) *
              (xs ⟨zOff + 2 * j + 1, by omega⟩ + -xs ⟨xOff + 2 * c + 1, by omega⟩) =
            Complex.normSq (tupleAt xs coords.length zOff hz ⟨j, h.1⟩ -
              tupleAt xs n xOff hx ⟨c, hcn⟩) := by
          simp [Complex.normSq_apply, sub_eq_add_neg, tupleAt]
        rw [hnorm, zero_add]
        have hshift : ∀ (j₀ : ℕ) (S₀ : ℝ),
            (cs.foldl (fun (st : ℕ × ℝ) c' ↦
              if h' : st.1 < coords.length ∧ c' < n then
                (st.1 + 1, st.2 + Complex.normSq (tupleAt xs coords.length zOff hz ⟨st.1, h'.1⟩ -
                  tupleAt xs n xOff hx ⟨c', h'.2⟩))
              else (st.1 + 1, st.2)) (j₀, S₀)).2 =
              S₀ + (cs.foldl (fun (st : ℕ × ℝ) c' ↦
                if h' : st.1 < coords.length ∧ c' < n then
                  (st.1 + 1, st.2 + Complex.normSq (tupleAt xs coords.length zOff hz ⟨st.1, h'.1⟩ -
                    tupleAt xs n xOff hx ⟨c', h'.2⟩))
                else (st.1 + 1, st.2)) (j₀, 0)).2 := by
          clear h ih hcl hnorm j hcs hcn
          induction cs with
          | nil => intro j₀ S₀; simp
          | cons c' cs' ih' =>
            intro j₀ S₀; simp only [List.foldl_cons]; split_ifs
            · rw [ih' (j₀ + 1) (S₀ + _), ih' (j₀ + 1) (0 + _), zero_add]; ring
            · exact ih' (j₀ + 1) S₀
        rw [hshift (j + 1) (Complex.normSq _)]
        ring
      · exact ih (j + 1) acc hcs
  have hfold_sum : ∀ (l : List ℕ) (j : ℕ) (hjl : j + l.length ≤ coords.length)
      (hlc : ∀ c ∈ l, c < n),
      (l.foldl (fun (st : ℕ × ℝ) c ↦
        if h : st.1 < coords.length ∧ c < n then
          (st.1 + 1, st.2 + Complex.normSq (tupleAt xs coords.length zOff hz ⟨st.1, h.1⟩ -
            tupleAt xs n xOff hx ⟨c, h.2⟩))
        else (st.1 + 1, st.2)) (j, 0)).2 =
        ∑ t : Fin l.length,
          Complex.normSq (tupleAt xs coords.length zOff hz ⟨j + t.1, by have := t.2; omega⟩ -
            tupleAt xs n xOff hx ⟨l[t.1], hlc _ (List.getElem_mem t.2)⟩) := by
    intro l
    induction l with
    | nil => intro _ _ _; simp
    | cons c cs ih =>
      intro j hjl hlc
      simp only [List.foldl_cons]
      have hjc : j < coords.length := by simp at hjl; omega
      have hcn : c < n := hlc c List.mem_cons_self
      have hcs : ∀ c' ∈ cs, c' < n := fun c' hc' ↦ hlc c' (List.mem_cons_of_mem c hc')
      simp only [hjc, hcn, and_self, ↓reduceDIte, zero_add]
      have hshift : ∀ (j₀ : ℕ) (S₀ : ℝ),
          (cs.foldl (fun (st : ℕ × ℝ) c' ↦
            if h' : st.1 < coords.length ∧ c' < n then
              (st.1 + 1, st.2 + Complex.normSq (tupleAt xs coords.length zOff hz ⟨st.1, h'.1⟩ -
                tupleAt xs n xOff hx ⟨c', h'.2⟩))
            else (st.1 + 1, st.2)) (j₀, S₀)).2 =
            S₀ + (cs.foldl (fun (st : ℕ × ℝ) c' ↦
              if h' : st.1 < coords.length ∧ c' < n then
                (st.1 + 1, st.2 + Complex.normSq (tupleAt xs coords.length zOff hz ⟨st.1, h'.1⟩ -
                  tupleAt xs n xOff hx ⟨c', h'.2⟩))
              else (st.1 + 1, st.2)) (j₀, 0)).2 := by
        clear ih hjl hlc hjc hcn j hcs
        induction cs with
        | nil => intro j₀ S₀; simp
        | cons c' cs' ih' =>
          intro j₀ S₀; simp only [List.foldl_cons]; split_ifs
          · rw [ih' (j₀ + 1) (S₀ + _), ih' (j₀ + 1) (0 + _), zero_add]; ring
          · exact ih' (j₀ + 1) S₀
      have hfin :
          (∑ t : Fin (c :: cs).length,
            Complex.normSq (tupleAt xs coords.length zOff hz ⟨j + t.1, by have := t.2; omega⟩ -
              tupleAt xs n xOff hx ⟨(c :: cs)[t.1], hlc _ (List.getElem_mem t.2)⟩)) =
          Complex.normSq (tupleAt xs coords.length zOff hz ⟨j, hjc⟩ -
            tupleAt xs n xOff hx ⟨c, hcn⟩) +
            ∑ t : Fin cs.length,
              Complex.normSq
                (tupleAt xs coords.length zOff hz
                    ⟨j + (t.1 + 1), by have := t.2; simp at hjl; omega⟩ -
                  tupleAt xs n xOff hx ⟨cs[t.1], hcs _ (List.getElem_mem t.2)⟩) :=
        Fin.sum_univ_succ (fun t : Fin (c :: cs).length ↦
          Complex.normSq (tupleAt xs coords.length zOff hz ⟨j + t.1, by have := t.2; omega⟩ -
            tupleAt xs n xOff hx ⟨(c :: cs)[t.1], hlc _ (List.getElem_mem t.2)⟩))
      rw [hshift (j + 1) (Complex.normSq _), ih (j + 1) (by simp at hjl; omega) hcs, hfin]
      congr 1; refine Finset.sum_congr rfl fun t _ ↦ ?_
      have hidx : (⟨j + 1 + t.1, by have := t.2; simp at hjl; omega⟩ : Fin coords.length) =
          ⟨j + (t.1 + 1), by have := t.2; simp at hjl; omega⟩ := Fin.ext (by dsimp; omega)
      simp only [hidx]
  have h1 := haux coords 0 rZeroTerm hc
  rw [rRealize_zero, zero_add, hfold_sum coords 0 (by simp) hc] at h1
  simp only [Nat.zero_add, Fin.eta] at h1
  rw [sumSqCoordProjTerm_def]
  exact h1

lemma realize_projEqCoordProjFormula {k : ℕ} (xs : Fin k → ℝ) (n yOff zOff : ℕ)
    (coords : List ℕ) (hy : yOff + 2 * n ≤ k) (hz : zOff + 2 * coords.length ≤ k)
    (hc : ∀ c ∈ coords, c < n) :
    (projEqCoordProjFormula n coords.length yOff zOff hy hz coords).Realize Empty.elim xs ↔
      ∀ i : Fin coords.length,
        tupleAt xs n yOff hy ⟨coords[i.1], hc _ (List.getElem_mem i.2)⟩ =
          tupleAt xs coords.length zOff hz i := by
  have haux : ∀ (l : List ℕ) (j : ℕ) (φ : lOring.BoundedFormula Empty k)
      (hjl : j + l.length ≤ coords.length), (∀ c ∈ l, c < n) →
      ((l.foldl (fun (st : ℕ × lOring.BoundedFormula Empty k) c ↦
        if h : st.1 < coords.length ∧ c < n then
          let eqRe := rVarTerm ⟨yOff + 2 * c, by omega⟩ =' rVarTerm ⟨zOff + 2 * st.1, by omega⟩
          let eqIm :=
            rVarTerm ⟨yOff + 2 * c + 1, by omega⟩ =' rVarTerm ⟨zOff + 2 * st.1 + 1, by omega⟩
          (st.1 + 1, st.2 ⊓ (eqRe ⊓ eqIm))
        else (st.1 + 1, st.2)) (j, φ)).2.Realize Empty.elim xs ↔
        φ.Realize Empty.elim xs ∧ ∀ (t : Fin l.length) (hc' : l[t.1] < n),
          tupleAt xs n yOff hy ⟨l[t.1], hc'⟩ =
            tupleAt xs coords.length zOff hz ⟨j + t.1, by have := t.2; omega⟩) := by
    intro l
    induction l with
    | nil => intro j φ _ _; simp
    | cons c cs ih =>
      intro j φ hjl hlc
      simp only [List.foldl_cons]
      have hj : j < coords.length := by simp at hjl; omega
      have hcn : c < n := hlc c List.mem_cons_self
      have hcs : ∀ c' ∈ cs, c' < n := fun c' hc' ↦ hlc c' (List.mem_cons_of_mem c hc')
      simp only [hj, hcn, and_self, ↓reduceDIte]
      rw [ih (j + 1) _ (by simp at hjl; omega) hcs]
      have heq_c : ((rVarTerm (k := k) ⟨yOff + 2 * c, by omega⟩ ='
            rVarTerm ⟨zOff + 2 * j, by omega⟩) ⊓
          (rVarTerm (k := k) ⟨yOff + 2 * c + 1, by omega⟩ ='
            rVarTerm ⟨zOff + 2 * j + 1, by omega⟩)).Realize Empty.elim xs ↔
          tupleAt xs n yOff hy ⟨c, hcn⟩ = tupleAt xs coords.length zOff hz ⟨j, hj⟩ := by
        simp [BoundedFormula.realize_inf, BoundedFormula.realize_bdEqual, rRealize_var,
          Complex.ext_iff, tupleAt]
      rw [BoundedFormula.realize_inf, heq_c]
      constructor
      · rintro ⟨⟨hφ, hc0⟩, hrest⟩
        refine ⟨hφ, fun t ↦ ?_⟩
        refine Fin.cases (fun _ ↦ hc0) (fun t' ht' ↦ ?_) t
        have := hrest t' (by simpa using ht')
        simpa [Nat.add_assoc, Nat.add_comm 1 t'.1] using this
      · rintro ⟨hφ, hall⟩
        refine ⟨⟨hφ, hall ⟨0, by simp⟩ hcn⟩, fun t ht ↦ ?_⟩
        have := hall ⟨t.1 + 1, by simp⟩ (by simpa using ht)
        simpa [Nat.add_assoc, Nat.add_comm 1 t.1] using this
  have h1 := haux coords 0 ⊤ (by simp) hc
  simp only [BoundedFormula.realize_top, true_and, zero_add] at h1
  rw [projEqCoordProjFormula_def]
  exact h1.trans ⟨fun H i ↦ H i _, fun H i hc' ↦ H i⟩
end GeneralRealizationHelpers

end Papers.arxiv_2409_12867

end
