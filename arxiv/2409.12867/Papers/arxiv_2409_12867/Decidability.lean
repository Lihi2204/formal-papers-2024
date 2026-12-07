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

public import Mathlib.Computability.RE
public import Papers.arxiv_2409_12867.GeneralRCFSentenceDefs
public import Papers.arxiv_2409_12867.RCFSentence

import Mathlib.Computability.Primrec.List
import Papers.arxiv_2409_12867.GeneralRCFEncode
import Papers.arxiv_2409_12867.GeneralRCFSentence

/-!
# Decidability of Zariski Density on the Unit Torus (`arXiv:2409.12867v1`, Proposition 3.3)

This module proves primitive recursiveness of the Gödel encodings of `zariskiDenseRCFSentence`,
`zariskiDenseRCFSentenceCoordFree`, and `zariskiDenseRCFSentenceComponents`, and applies Tarski's
decidability theorem (`FirstOrder.OrderedRing.computablePred_realize_real_of_computable_encode`) to
obtain `ComputablePred` and total computable Boolean decision procedures (`Computable dec`) for
Zariski density of `V ∩ 𝕊₁^n` in `V` over `ℚ(i)`-presentations under standard Lean axioms,
culminating in the unrestricted general decision procedure
`exists_computable_decider_zariskiDenseIn` (`rePred_negWitness`, `rePred_posWitness`, and
`computablePred_zariskiDenseIn`).
-/

public section

namespace Papers.arxiv_2409_12867

open FirstOrder FirstOrder.Language FirstOrder.OrderedRing FirstOrder.Ring

section EffectiveRCFDecision

private def varC (j : ℕ) : ℕ := varCode (2 * j + 1)

private def zeroC : ℕ :=
  funcCode 0 (ComputableLanguage.encodeFunc (inlR.onFunction FirstOrder.Ring.zeroFunc))
    (Encodable.encode ([] : List ℕ))

private def oneC : ℕ :=
  funcCode 0 (ComputableLanguage.encodeFunc (inlR.onFunction FirstOrder.Ring.oneFunc))
    (Encodable.encode ([] : List ℕ))

private def negC (c : ℕ) : ℕ :=
  funcCode 1 (ComputableLanguage.encodeFunc (inlR.onFunction FirstOrder.Ring.negFunc))
    (Encodable.encode [c])

private def addC (c₁ c₂ : ℕ) : ℕ :=
  funcCode 2 (ComputableLanguage.encodeFunc (inlR.onFunction FirstOrder.Ring.addFunc))
    (Encodable.encode [c₁, c₂])

private def mulC (c₁ c₂ : ℕ) : ℕ :=
  funcCode 2 (ComputableLanguage.encodeFunc (inlR.onFunction FirstOrder.Ring.mulFunc))
    (Encodable.encode [c₁, c₂])

private def leC (c₁ c₂ : ℕ) : ℕ :=
  relCode 2 (ComputableLanguage.encodeRel (inrO.onRelation (leSymb : Language.order.Relations 2)))
    (Encodable.encode [c₁, c₂])

private def ltC (c₁ c₂ : ℕ) : ℕ :=
  andCode (leC c₁ c₂) (negCode (equalCode c₁ c₂))

private def posNatC : ℕ → ℕ
  | 0 => oneC
  | d + 1 => addC (posNatC d) oneC

private def natC : ℕ → ℕ
  | 0 => zeroC
  | d + 1 => addC (natC d) oneC

private def intC : ℤ → ℕ
  | Int.ofNat n => natC n
  | Int.negSucc n => negC (natC (n + 1))

private def cpxMulC (p q : ℕ × ℕ) : ℕ × ℕ :=
  (addC (mulC p.1 q.1) (negC (mulC p.2 q.2)),
   addC (mulC p.1 q.2) (mulC p.2 q.1))

private def cpxPowC (p : ℕ × ℕ) : ℕ → ℕ × ℕ
  | 0 => (oneC, zeroC)
  | e + 1 => cpxMulC (cpxPowC p e) p

private def monomialCpxC (n offset : ℕ) (exps : List ℕ) : ℕ × ℕ :=
  (exps.foldl
    (fun (st : ℕ × (ℕ × ℕ)) e ↦
      (st.1 + 1,
       cpxMulC st.2
         (if st.1 < n then cpxPowC (varC (offset + 2 * st.1), varC (offset + 2 * st.1 + 1)) e
          else (oneC, zeroC))))
    (0, (oneC, zeroC))).2

private def polyClearedC (n offset : ℕ) (p : QIPoly) : (ℕ × ℕ) × ℕ :=
  p.foldl
    (fun acc m ↦
      let dab := mulC (posNatC m.2.1.2) (posNatC m.2.2.2)
      let cre := mulC (intC m.2.1.1) (posNatC m.2.2.2)
      let cim := mulC (intC m.2.2.1) (posNatC m.2.1.2)
      let mon := monomialCpxC n offset m.1
      let cm := cpxMulC (cre, cim) mon
      ((addC (mulC dab acc.1.1) (mulC acc.2 cm.1),
        addC (mulC dab acc.1.2) (mulC acc.2 cm.2)),
       mulC dab acc.2))
    ((zeroC, zeroC), oneC)

private def varietyFormulaC (n offset : ℕ) (P : List QIPoly) : ℕ :=
  P.foldl
    (fun φ p ↦
      let cl := polyClearedC n offset p
      andCode φ (andCode (equalCode cl.1.1 zeroC) (equalCode cl.1.2 zeroC)))
    topCode

private def unitTorusFormulaC (offset : ℕ) : ℕ → ℕ
  | 0 => topCode
  | m + 1 =>
    let vx := varC (offset + 2 * m)
    let vy := varC (offset + 2 * m + 1)
    andCode (unitTorusFormulaC offset m)
      (equalCode (addC (mulC vx vx) (mulC vy vy)) oneC)

private def sumSqCoordsC (n d : ℕ) (coords : List ℕ) : ℕ :=
  (coords.foldl
    (fun (st : ℕ × ℕ) c ↦
      if st.1 < d ∧ c < n then
        let dx := addC (varC (2 * n + 1 + 2 * st.1)) (negC (varC (2 * c)))
        let dy := addC (varC (2 * n + 1 + 2 * st.1 + 1)) (negC (varC (2 * c + 1)))
        (st.1 + 1, addC st.2 (addC (mulC dx dx) (mulC dy dy)))
      else (st.1 + 1, st.2))
    (0, zeroC)).2

private def projEqFormulaC (n d : ℕ) (coords : List ℕ) : ℕ :=
  (coords.foldl
    (fun (st : ℕ × ℕ) c ↦
      if st.1 < d ∧ c < n then
        let eqRe := equalCode (varC (2 * n + 1 + 2 * d + 2 * c)) (varC (2 * n + 1 + 2 * st.1))
        let eqIm :=
          equalCode (varC (2 * n + 1 + 2 * d + 2 * c + 1)) (varC (2 * n + 1 + 2 * st.1 + 1))
        (st.1 + 1, andCode st.2 (andCode eqRe eqIm))
      else (st.1 + 1, st.2))
    (0, topCode)).2

private def iterExC : ℕ → ℕ → ℕ
  | 0, c => c
  | m + 1, c => iterExC m (exCode c)

private def iterAllC : ℕ → ℕ → ℕ
  | 0, c => c
  | m + 1, c => iterAllC m (allCode c)

private def sentenceCoordsC (n : ℕ) (coords : List ℕ) (P : List QIPoly) : ℕ :=
  let d := coords.length
  let x₀_V := varietyFormulaC n 0 P
  let x₀_T := unitTorusFormulaC 0 n
  let eps_pos := ltC zeroC (varC (2 * n))
  let z_T := unitTorusFormulaC (2 * n + 1) d
  let dist_lt := ltC (sumSqCoordsC n d coords) (varC (2 * n))
  let y_V := varietyFormulaC n (2 * n + 1 + 2 * d) P
  let y_T := unitTorusFormulaC (2 * n + 1 + 2 * d) n
  let y_proj := projEqFormulaC n d coords
  let ex_y := iterExC (2 * n) (andCode (andCode y_V y_T) y_proj)
  let all_z := iterAllC (2 * d) (impCode (andCode z_T dist_lt) ex_y)
  iterExC (2 * n + 1) (andCode (andCode (andCode x₀_V x₀_T) eps_pos) all_z)

/-! #### Exact Gödel-Code Matching Lemmas -/

private lemma encode_rVarTerm {k : ℕ} (i : Fin k) :
    encodeTerm (rVarTerm i) = varC i.1 := by
  rw [rVarTerm_def, encodeTerm_var, varC]
  simp [Encodable.encode, Encodable.encodeSum, Encodable.encodeSubtype]

private lemma encode_rZeroTerm {k : ℕ} : encodeTerm (rZeroTerm (k := k)) = zeroC := by
  rw [rZeroTerm_def, encodeTerm_func, List.ofFn_zero, zeroC]

private lemma encode_rOneTerm {k : ℕ} : encodeTerm (rOneTerm (k := k)) = oneC := by
  rw [rOneTerm_def, encodeTerm_func, List.ofFn_zero, oneC]

private lemma encode_rNegTerm {k : ℕ} (t : lOring.Term (Empty ⊕ Fin k)) :
    encodeTerm (rNegTerm t) = negC (encodeTerm t) := by
  rw [rNegTerm_def, encodeTerm_func, negC]; simp

private lemma encode_rAddTerm {k : ℕ} (t₁ t₂ : lOring.Term (Empty ⊕ Fin k)) :
    encodeTerm (rAddTerm t₁ t₂) = addC (encodeTerm t₁) (encodeTerm t₂) := by
  rw [rAddTerm_def, encodeTerm_func, addC]; simp

private lemma encode_rMulTerm {k : ℕ} (t₁ t₂ : lOring.Term (Empty ⊕ Fin k)) :
    encodeTerm (rMulTerm t₁ t₂) = mulC (encodeTerm t₁) (encodeTerm t₂) := by
  rw [rMulTerm_def, encodeTerm_func, mulC]; simp

private lemma encode_rPosNatTerm {k : ℕ} (d : ℕ) :
    encodeTerm (rPosNatTerm (k := k) d) = posNatC d := by
  induction d with
  | zero => rw [rPosNatTerm_zero, posNatC, encode_rOneTerm]
  | succ d ih => simp [rPosNatTerm_succ, posNatC, encode_rAddTerm, encode_rOneTerm, ih]

private lemma encode_rNatTerm {k : ℕ} (d : ℕ) :
    encodeTerm (rNatTerm (k := k) d) = natC d := by
  induction d with
  | zero => rw [rNatTerm_zero, natC, encode_rZeroTerm]
  | succ d ih => simp [rNatTerm_succ, natC, encode_rAddTerm, encode_rOneTerm, ih]

private lemma encode_rIntTerm {k : ℕ} (z : ℤ) :
    encodeTerm (rIntTerm (k := k) z) = intC z := by
  cases z with
  | ofNat n => rw [rIntTerm_ofNat, intC, encode_rNatTerm]
  | negSucc n => rw [rIntTerm_negSucc, intC, encode_rNegTerm, encode_rNatTerm]

private lemma encode_rLtFormula {k : ℕ} (t₁ t₂ : lOring.Term (Empty ⊕ Fin k)) :
    encodeBoundedFormula (rLtFormula t₁ t₂) = ltC (encodeTerm t₁) (encodeTerm t₂) := by
  rw [rLtFormula_def, encodeBoundedFormula_inf, encodeBoundedFormula_not,
    encodeBoundedFormula_bdEqual, rLeFormula_def, encodeBoundedFormula_rel, ltC, leC]
  simp

private lemma encode_cpxMul {k : ℕ}
    (p q : lOring.Term (Empty ⊕ Fin k) × lOring.Term (Empty ⊕ Fin k)) :
    (encodeTerm (cpxMulTerm p q).1, encodeTerm (cpxMulTerm p q).2) =
      cpxMulC (encodeTerm p.1, encodeTerm p.2) (encodeTerm q.1, encodeTerm q.2) := by
  simp [cpxMulTerm_def, cpxMulC, encode_rAddTerm, encode_rMulTerm, encode_rNegTerm]

private lemma encode_cpxPow {k : ℕ}
    (p : lOring.Term (Empty ⊕ Fin k) × lOring.Term (Empty ⊕ Fin k)) (e : ℕ) :
    (encodeTerm (cpxPowTerm p e).1, encodeTerm (cpxPowTerm p e).2) =
      cpxPowC (encodeTerm p.1, encodeTerm p.2) e := by
  induction e with
  | zero => simp [cpxPowTerm_zero, cpxPowC, encode_rOneTerm, encode_rZeroTerm]
  | succ e ih => rw [cpxPowTerm_succ, cpxPowC, encode_cpxMul, ih]

private lemma encode_monomialCpx {k : ℕ} (n offset : ℕ) (hoff : offset + 2 * n ≤ k)
    (exps : List ℕ) :
    (encodeTerm (monomialCpxTerm n offset hoff exps).1,
     encodeTerm (monomialCpxTerm n offset hoff exps).2) = monomialCpxC n offset exps := by
  have haux : ∀ (l : List ℕ) (j : ℕ)
      (q : lOring.Term (Empty ⊕ Fin k) × lOring.Term (Empty ⊕ Fin k)),
      let r := l.foldl
        (fun (st : ℕ × (lOring.Term (Empty ⊕ Fin k) × lOring.Term (Empty ⊕ Fin k))) e ↦
          (st.1 + 1,
           cpxMulTerm st.2
             (if hj : st.1 < n then
                cpxPowTerm
                  (rVarTerm ⟨offset + 2 * st.1, by omega⟩,
                   rVarTerm ⟨offset + 2 * st.1 + 1, by omega⟩) e
              else (rOneTerm, rZeroTerm))))
        (j, q)
      (encodeTerm r.2.1, encodeTerm r.2.2) =
        (l.foldl
          (fun (st : ℕ × (ℕ × ℕ)) e ↦
            (st.1 + 1,
             cpxMulC st.2
               (if st.1 < n then
                  cpxPowC (varC (offset + 2 * st.1), varC (offset + 2 * st.1 + 1)) e
                else (oneC, zeroC))))
          (j, (encodeTerm q.1, encodeTerm q.2))).2 := by
    intro l
    induction l with
    | nil => intro _ _; rfl
    | cons e es ih =>
      intro j q
      simp only [List.foldl_cons]
      rw [ih (j + 1), encode_cpxMul]
      congr 3
      split_ifs with hj
      · rw [encode_cpxPow, encode_rVarTerm, encode_rVarTerm]
      · simp [encode_rOneTerm, encode_rZeroTerm]
  simpa [monomialCpxTerm_def, monomialCpxC, encode_rOneTerm, encode_rZeroTerm] using
    haux exps 0 (rOneTerm, rZeroTerm)

private lemma encode_polyCleared {k : ℕ} (n offset : ℕ) (hoff : offset + 2 * n ≤ k)
    (p : QIPoly) :
    let cl := polyClearedTerm n offset hoff p
    ((encodeTerm cl.1.1, encodeTerm cl.1.2), encodeTerm cl.2) = polyClearedC n offset p := by
  have haux : ∀ (l : QIPoly)
      (acc : (lOring.Term (Empty ⊕ Fin k) × lOring.Term (Empty ⊕ Fin k)) ×
        lOring.Term (Empty ⊕ Fin k)),
      let res := l.foldl
        (fun acc m ↦
          let dab := rMulTerm (rPosNatTerm m.2.1.2) (rPosNatTerm m.2.2.2)
          let cre := rMulTerm (rIntTerm m.2.1.1) (rPosNatTerm m.2.2.2)
          let cim := rMulTerm (rIntTerm m.2.2.1) (rPosNatTerm m.2.1.2)
          let mon := monomialCpxTerm n offset hoff m.1
          let cm := cpxMulTerm (cre, cim) mon
          ((rAddTerm (rMulTerm dab acc.1.1) (rMulTerm acc.2 cm.1),
            rAddTerm (rMulTerm dab acc.1.2) (rMulTerm acc.2 cm.2)),
           rMulTerm dab acc.2)) acc
      ((encodeTerm res.1.1, encodeTerm res.1.2), encodeTerm res.2) =
        l.foldl
          (fun accC m ↦
            let dab := mulC (posNatC m.2.1.2) (posNatC m.2.2.2)
            let cre := mulC (intC m.2.1.1) (posNatC m.2.2.2)
            let cim := mulC (intC m.2.2.1) (posNatC m.2.1.2)
            let mon := monomialCpxC n offset m.1
            let cm := cpxMulC (cre, cim) mon
            ((addC (mulC dab accC.1.1) (mulC accC.2 cm.1),
              addC (mulC dab accC.1.2) (mulC accC.2 cm.2)),
             mulC dab accC.2))
          ((encodeTerm acc.1.1, encodeTerm acc.1.2), encodeTerm acc.2) := by
    intro l
    induction l with
    | nil => intro _; rfl
    | cons m ms ih =>
      intro acc
      simp only [List.foldl_cons]
      rw [ih]
      have hcm := encode_cpxMul
        (rMulTerm (rIntTerm (k := k) m.2.1.1) (rPosNatTerm m.2.2.2),
         rMulTerm (rIntTerm (k := k) m.2.2.1) (rPosNatTerm m.2.1.2))
        (monomialCpxTerm n offset hoff m.1)
      have hc1 : encodeTerm
          (cpxMulTerm
            (rMulTerm (rIntTerm (k := k) m.2.1.1) (rPosNatTerm m.2.2.2),
             rMulTerm (rIntTerm (k := k) m.2.2.1) (rPosNatTerm m.2.1.2))
            (monomialCpxTerm n offset hoff m.1)).1 =
          (cpxMulC
            (mulC (intC m.2.1.1) (posNatC m.2.2.2), mulC (intC m.2.2.1) (posNatC m.2.1.2))
            (monomialCpxC n offset m.1)).1 := by
        have h := congrArg Prod.fst hcm
        simpa [encode_rMulTerm, encode_rIntTerm, encode_rPosNatTerm, encode_monomialCpx] using h
      have hc2 : encodeTerm
          (cpxMulTerm
            (rMulTerm (rIntTerm (k := k) m.2.1.1) (rPosNatTerm m.2.2.2),
             rMulTerm (rIntTerm (k := k) m.2.2.1) (rPosNatTerm m.2.1.2))
            (monomialCpxTerm n offset hoff m.1)).2 =
          (cpxMulC
            (mulC (intC m.2.1.1) (posNatC m.2.2.2), mulC (intC m.2.2.1) (posNatC m.2.1.2))
            (monomialCpxC n offset m.1)).2 := by
        have h := congrArg Prod.snd hcm
        simpa [encode_rMulTerm, encode_rIntTerm, encode_rPosNatTerm, encode_monomialCpx] using h
      simp only [encode_rAddTerm, encode_rMulTerm, encode_rPosNatTerm, hc1, hc2]
  simpa [polyClearedTerm_def, polyClearedC, encode_rZeroTerm, encode_rOneTerm] using
    haux p ((rZeroTerm, rZeroTerm), rOneTerm)

private lemma encode_varietyFormula {k : ℕ} (n offset : ℕ) (hoff : offset + 2 * n ≤ k)
    (P : List QIPoly) :
    encodeBoundedFormula (varietyFormula n offset hoff P) = varietyFormulaC n offset P := by
  have haux : ∀ (L : List QIPoly) (φ₀ : lOring.BoundedFormula Empty k),
      encodeBoundedFormula
        (L.foldl
          (fun φ p ↦
            let cl := polyClearedTerm n offset hoff p
            φ ⊓ ((cl.1.1 =' rZeroTerm) ⊓ (cl.1.2 =' rZeroTerm))) φ₀) =
        L.foldl
          (fun φC p ↦
            let cl := polyClearedC n offset p
            andCode φC (andCode (equalCode cl.1.1 zeroC) (equalCode cl.1.2 zeroC)))
          (encodeBoundedFormula φ₀) := by
    intro L
    induction L with
    | nil => intro _; rfl
    | cons p ps ih =>
      intro φ₀
      simp only [List.foldl_cons]
      rw [ih]
      have hp := encode_polyCleared n offset hoff p
      have hp1 : encodeTerm (polyClearedTerm n offset hoff p).1.1 =
          (polyClearedC n offset p).1.1 := congrArg (fun x ↦ x.1.1) hp
      have hp2 : encodeTerm (polyClearedTerm n offset hoff p).1.2 =
          (polyClearedC n offset p).1.2 := congrArg (fun x ↦ x.1.2) hp
      simp [encodeBoundedFormula_inf, encodeBoundedFormula_bdEqual, encode_rZeroTerm, hp1, hp2]
  simpa [varietyFormula_def, varietyFormulaC, encodeBoundedFormula_top] using haux P ⊤

private lemma encode_unitTorusFormula {k : ℕ} (offset m : ℕ) (hm : offset + 2 * m ≤ k) :
    encodeBoundedFormula (unitTorusFormula offset m hm) = unitTorusFormulaC offset m := by
  induction m with
  | zero => rw [unitTorusFormula_zero, unitTorusFormulaC, encodeBoundedFormula_top]
  | succ m ih =>
    simp [unitTorusFormula_succ, unitTorusFormulaC, encodeBoundedFormula_inf,
      encodeBoundedFormula_bdEqual, encode_rAddTerm, encode_rMulTerm, encode_rVarTerm,
      encode_rOneTerm, ih (by omega)]

private lemma encode_sumSqCoordsTerm {k : ℕ} (n d : ℕ) (hk : 2 * n + 1 + 2 * d ≤ k)
    (coords : List ℕ) :
    encodeTerm (sumSqCoordsTerm n d hk coords) = sumSqCoordsC n d coords := by
  have haux : ∀ (cs : List ℕ) (idx : ℕ) (acc : lOring.Term (Empty ⊕ Fin k)),
      encodeTerm
        (cs.foldl
          (fun (st : ℕ × lOring.Term (Empty ⊕ Fin k)) c ↦
            if h : st.1 < d ∧ c < n then
              let dx := rAddTerm (rVarTerm ⟨2 * n + 1 + 2 * st.1, by omega⟩)
                (rNegTerm (rVarTerm ⟨2 * c, by omega⟩))
              let dy := rAddTerm (rVarTerm ⟨2 * n + 1 + 2 * st.1 + 1, by omega⟩)
                (rNegTerm (rVarTerm ⟨2 * c + 1, by omega⟩))
              (st.1 + 1, rAddTerm st.2 (rAddTerm (rMulTerm dx dx) (rMulTerm dy dy)))
            else (st.1 + 1, st.2))
          (idx, acc)).2 =
        (cs.foldl
          (fun (st : ℕ × ℕ) c ↦
            if st.1 < d ∧ c < n then
              let dx := addC (varC (2 * n + 1 + 2 * st.1)) (negC (varC (2 * c)))
              let dy := addC (varC (2 * n + 1 + 2 * st.1 + 1)) (negC (varC (2 * c + 1)))
              (st.1 + 1, addC st.2 (addC (mulC dx dx) (mulC dy dy)))
            else (st.1 + 1, st.2))
          (idx, encodeTerm acc)).2 := by
    intro cs
    induction cs with
    | nil => intro _ _; rfl
    | cons c cs' ih =>
      intro idx acc
      simp only [List.foldl_cons]
      split_ifs with h
      · rw [ih (idx + 1)]
        simp [encode_rAddTerm, encode_rMulTerm, encode_rNegTerm, encode_rVarTerm]
      · exact ih (idx + 1) acc
  simpa [sumSqCoordsTerm_def, sumSqCoordsC, encode_rZeroTerm] using haux coords 0 rZeroTerm

private lemma encode_projEqFormula {k : ℕ} (n d : ℕ) (hk : 2 * n + 1 + 2 * d + 2 * n ≤ k)
    (coords : List ℕ) :
    encodeBoundedFormula (projEqFormula n d hk coords) = projEqFormulaC n d coords := by
  have haux : ∀ (cs : List ℕ) (idx : ℕ) (φ₀ : lOring.BoundedFormula Empty k),
      encodeBoundedFormula
        (cs.foldl
          (fun (st : ℕ × lOring.BoundedFormula Empty k) c ↦
            if h : st.1 < d ∧ c < n then
              let eqRe := rVarTerm ⟨2 * n + 1 + 2 * d + 2 * c, by omega⟩ ='
                rVarTerm ⟨2 * n + 1 + 2 * st.1, by omega⟩
              let eqIm := rVarTerm ⟨2 * n + 1 + 2 * d + 2 * c + 1, by omega⟩ ='
                rVarTerm ⟨2 * n + 1 + 2 * st.1 + 1, by omega⟩
              (st.1 + 1, st.2 ⊓ (eqRe ⊓ eqIm))
            else (st.1 + 1, st.2))
          (idx, φ₀)).2 =
        (cs.foldl
          (fun (st : ℕ × ℕ) c ↦
            if st.1 < d ∧ c < n then
              let eqRe := equalCode (varC (2 * n + 1 + 2 * d + 2 * c)) (varC (2 * n + 1 + 2 * st.1))
              let eqIm := equalCode (varC (2 * n + 1 + 2 * d + 2 * c + 1))
                (varC (2 * n + 1 + 2 * st.1 + 1))
              (st.1 + 1, andCode st.2 (andCode eqRe eqIm))
            else (st.1 + 1, st.2))
          (idx, encodeBoundedFormula φ₀)).2 := by
    intro cs
    induction cs with
    | nil => intro _ _; rfl
    | cons c cs' ih =>
      intro idx φ₀
      simp only [List.foldl_cons]
      split_ifs with h
      · rw [ih (idx + 1)]
        simp [encodeBoundedFormula_inf, encodeBoundedFormula_bdEqual, encode_rVarTerm]
      · exact ih (idx + 1) φ₀
  simpa [projEqFormula_def, projEqFormulaC, encodeBoundedFormula_top] using haux coords 0 ⊤

private lemma encode_iterEx {k : ℕ} :
    ∀ {m : ℕ} (φ : lOring.BoundedFormula Empty (k + m)),
      encodeBoundedFormula (iterEx (k := k) (m := m) φ) = iterExC m (encodeBoundedFormula φ)
  | 0, φ => by rw [iterEx_zero, iterExC]
  | m + 1, φ => by rw [iterEx_succ, encode_iterEx φ.ex, encodeBoundedFormula_ex, iterExC]

private lemma encode_iterAll {k : ℕ} :
    ∀ {m : ℕ} (φ : lOring.BoundedFormula Empty (k + m)),
      encodeBoundedFormula (iterAll (k := k) (m := m) φ) = iterAllC m (encodeBoundedFormula φ)
  | 0, φ => by rw [iterAll_zero, iterAllC]
  | m + 1, φ => by rw [iterAll_succ, encode_iterAll φ.all, encodeBoundedFormula_all, iterAllC]

private lemma encode_iterEx0 :
    ∀ {m : ℕ} (φ : lOring.BoundedFormula Empty m),
      encodeSentence (iterEx0 φ) = iterExC m (encodeBoundedFormula φ)
  | 0, φ => by rw [iterEx0_zero, iterExC, encodeSentence_def, encodeFormula_def]
  | m + 1, φ => by rw [iterEx0_succ, encode_iterEx0 φ.ex, encodeBoundedFormula_ex, iterExC]

private lemma encode_zariskiDenseRCFSentenceCoords (n : ℕ) (coords : List ℕ) (P : List QIPoly) :
    encodeSentence (zariskiDenseRCFSentenceCoords n coords P) = sentenceCoordsC n coords P := by
  rw [zariskiDenseRCFSentenceCoords_def, sentenceCoordsC]
  dsimp only []
  rw [encode_iterEx0]
  simp only [encodeBoundedFormula_inf, encodeBoundedFormula_imp, encode_iterAll, encode_iterEx,
    encode_varietyFormula, encode_unitTorusFormula, encode_rLtFormula, encode_rZeroTerm,
    encode_rVarTerm, encode_sumSqCoordsTerm, encode_projEqFormula]

/-! #### `Primrec` Proofs for Gödel Encodings -/

private lemma primrec_varC : Primrec varC := primrec_varCode.comp Primrec.nat_double_succ

private lemma primrec_negC : Primrec negC :=
  primrec_funcCode.comp
    ((Primrec.const
      (1, ComputableLanguage.encodeFunc (inlR.onFunction FirstOrder.Ring.negFunc))).pair
      (Primrec.encode.comp (Primrec.list_cons.comp Primrec.id (Primrec.const []))))

private lemma primrec₂_addC : Primrec₂ addC :=
  (primrec_funcCode.comp
    ((Primrec.const
      (2, ComputableLanguage.encodeFunc (inlR.onFunction FirstOrder.Ring.addFunc))).pair
      (Primrec.encode.comp
        (Primrec.list_cons.comp Primrec.fst
          (Primrec.list_cons.comp Primrec.snd (Primrec.const [])))))).to₂

private lemma primrec₂_mulC : Primrec₂ mulC :=
  (primrec_funcCode.comp
    ((Primrec.const
      (2, ComputableLanguage.encodeFunc (inlR.onFunction FirstOrder.Ring.mulFunc))).pair
      (Primrec.encode.comp
        (Primrec.list_cons.comp Primrec.fst
          (Primrec.list_cons.comp Primrec.snd (Primrec.const [])))))).to₂

private lemma primrec₂_leC : Primrec₂ leC :=
  (primrec_relCode.comp
    ((Primrec.const
      (2, ComputableLanguage.encodeRel
        (inrO.onRelation (leSymb : Language.order.Relations 2)))).pair
      (Primrec.encode.comp
        (Primrec.list_cons.comp Primrec.fst
          (Primrec.list_cons.comp Primrec.snd (Primrec.const [])))))).to₂

private lemma primrec₂_ltC : Primrec₂ ltC :=
  primrec₂_andCode.comp primrec₂_leC (primrec_negCode.comp primrec₂_equalCode)

private lemma primrec_posNatC : Primrec posNatC := by
  have hrec : Primrec (Nat.rec (motive := fun _ ↦ ℕ) oneC (fun _ ih ↦ addC ih oneC)) :=
    Primrec.nat_rec₁ oneC (primrec₂_addC.comp Primrec.snd (Primrec.const oneC)).to₂
  refine hrec.of_eq fun n ↦ ?_
  induction n with
  | zero => rfl
  | succ n ih => simp [posNatC, ← ih]

private lemma primrec_natC : Primrec natC := by
  have hrec : Primrec (Nat.rec (motive := fun _ ↦ ℕ) zeroC (fun _ ih ↦ addC ih oneC)) :=
    Primrec.nat_rec₁ zeroC (primrec₂_addC.comp Primrec.snd (Primrec.const oneC)).to₂
  refine hrec.of_eq fun n ↦ ?_
  induction n with
  | zero => rfl
  | succ n ih => simp [natC, ← ih]

private lemma primrec_intC : Primrec intC := by
  rw [Primrec.ofNat_iff]
  have hfn : Primrec fun n : ℕ ↦
      cond n.bodd (negC (natC (n.div2 + 1))) (natC n.div2) :=
    Primrec.cond Primrec.nat_bodd
      (primrec_negC.comp (primrec_natC.comp (Primrec.succ.comp Primrec.nat_div2)))
      (primrec_natC.comp Primrec.nat_div2)
  refine hfn.of_eq fun n ↦ ?_
  change _ = intC (Equiv.intEquivNat.symm n)
  simp only [Equiv.intEquivNat]
  cases hb : n.bodd <;> dsimp [Equiv.intEquivNatSumNat] <;> simp [hb, intC]

private lemma primrec₂_cpxMulC : Primrec₂ cpxMulC := by
  have h1 : Primrec fun x : (ℕ × ℕ) × (ℕ × ℕ) ↦
      addC (mulC x.1.1 x.2.1) (negC (mulC x.1.2 x.2.2)) :=
    primrec₂_addC.comp
      (primrec₂_mulC.comp (Primrec.fst.comp Primrec.fst) (Primrec.fst.comp Primrec.snd))
      (primrec_negC.comp
        (primrec₂_mulC.comp (Primrec.snd.comp Primrec.fst) (Primrec.snd.comp Primrec.snd)))
  have h2 : Primrec fun x : (ℕ × ℕ) × (ℕ × ℕ) ↦
      addC (mulC x.1.1 x.2.2) (mulC x.1.2 x.2.1) :=
    primrec₂_addC.comp
      (primrec₂_mulC.comp (Primrec.fst.comp Primrec.fst) (Primrec.snd.comp Primrec.snd))
      (primrec₂_mulC.comp (Primrec.snd.comp Primrec.fst) (Primrec.fst.comp Primrec.snd))
  exact (h1.pair h2).to₂

private lemma primrec₂_cpxPowC : Primrec₂ cpxPowC := by
  have hrec : Primrec₂ fun (p : ℕ × ℕ) (e : ℕ) ↦
      e.rec (motive := fun _ ↦ ℕ × ℕ) (oneC, zeroC) (fun _ ih ↦ cpxMulC ih p) :=
    Primrec.nat_rec (Primrec.const (oneC, zeroC))
      (primrec₂_cpxMulC.comp (Primrec.snd.comp Primrec.snd) Primrec.fst).to₂
  refine hrec.of_eq fun p e ↦ ?_
  induction e with
  | zero => rfl
  | succ e ih => simp [cpxPowC, ← ih]

private lemma primrec_monomialCpxC :
    Primrec fun x : (ℕ × ℕ) × List ℕ ↦ monomialCpxC x.1.1 x.1.2 x.2 := by
  let step : ((ℕ × ℕ) × List ℕ) → ((ℕ × (ℕ × ℕ)) × ℕ) → ℕ × (ℕ × ℕ) :=
    fun x se ↦
      (se.1.1 + 1,
       cpxMulC se.1.2
         (if se.1.1 < x.1.1 then
            cpxPowC (varC (x.1.2 + 2 * se.1.1), varC (x.1.2 + 2 * se.1.1 + 1)) se.2
          else (oneC, zeroC)))
  have hj : Primrec fun p : ((ℕ × ℕ) × List ℕ) × ((ℕ × (ℕ × ℕ)) × ℕ) ↦ p.2.1.1 :=
    Primrec.fst.comp (Primrec.fst.comp Primrec.snd)
  have hn : Primrec fun p : ((ℕ × ℕ) × List ℕ) × ((ℕ × (ℕ × ℕ)) × ℕ) ↦ p.1.1.1 :=
    Primrec.fst.comp (Primrec.fst.comp Primrec.fst)
  have hoff : Primrec fun p : ((ℕ × ℕ) × List ℕ) × ((ℕ × (ℕ × ℕ)) × ℕ) ↦ p.1.1.2 :=
    Primrec.snd.comp (Primrec.fst.comp Primrec.fst)
  have he : Primrec fun p : ((ℕ × ℕ) × List ℕ) × ((ℕ × (ℕ × ℕ)) × ℕ) ↦ p.2.2 :=
    Primrec.snd.comp Primrec.snd
  have hacc : Primrec fun p : ((ℕ × ℕ) × List ℕ) × ((ℕ × (ℕ × ℕ)) × ℕ) ↦ p.2.1.2 :=
    Primrec.snd.comp (Primrec.fst.comp Primrec.snd)
  have hidx0 := Primrec.nat_add.comp hoff (Primrec.nat_mul.comp (Primrec.const 2) hj)
  have hpow := primrec₂_cpxPowC.comp
    ((primrec_varC.comp hidx0).pair (primrec_varC.comp (Primrec.succ.comp hidx0))) he
  have hite := Primrec.ite (Primrec.nat_lt.comp hj hn) hpow (Primrec.const (oneC, zeroC))
  have hstep : Primrec₂ step :=
    ((Primrec.succ.comp hj).pair (primrec₂_cpxMulC.comp hacc hite)).to₂
  exact Primrec.snd.comp
    (Primrec.list_foldl Primrec.snd (Primrec.const (0, (oneC, zeroC))) hstep)

private lemma primrec_coeffTerms :
    Primrec fun c : QICoeff ↦
      (mulC (posNatC c.1.2) (posNatC c.2.2),
       (mulC (intC c.1.1) (posNatC c.2.2), mulC (intC c.2.1) (posNatC c.1.2))) := by
  have ha : Primrec fun c : QICoeff ↦ c.1.1 := Primrec.fst.comp Primrec.fst
  have hda : Primrec fun c : QICoeff ↦ c.1.2 := Primrec.snd.comp Primrec.fst
  have hb : Primrec fun c : QICoeff ↦ c.2.1 := Primrec.fst.comp Primrec.snd
  have hdb : Primrec fun c : QICoeff ↦ c.2.2 := Primrec.snd.comp Primrec.snd
  have hdab := primrec₂_mulC.comp (primrec_posNatC.comp hda) (primrec_posNatC.comp hdb)
  have hcre := primrec₂_mulC.comp (primrec_intC.comp ha) (primrec_posNatC.comp hdb)
  have hcim := primrec₂_mulC.comp (primrec_intC.comp hb) (primrec_posNatC.comp hda)
  exact hdab.pair (hcre.pair hcim)

private lemma primrec_polyClearedStep :
    Primrec fun u : (ℕ × ℕ) × (((ℕ × ℕ) × ℕ) × QIMonomial) ↦
      let dab := mulC (posNatC u.2.2.2.1.2) (posNatC u.2.2.2.2.2)
      let cre := mulC (intC u.2.2.2.1.1) (posNatC u.2.2.2.2.2)
      let cim := mulC (intC u.2.2.2.2.1) (posNatC u.2.2.2.1.2)
      let mon := monomialCpxC u.1.1 u.1.2 u.2.2.1
      let cm := cpxMulC (cre, cim) mon
      ((addC (mulC dab u.2.1.1.1) (mulC u.2.1.2 cm.1),
        addC (mulC dab u.2.1.1.2) (mulC u.2.1.2 cm.2)),
       mulC dab u.2.1.2) := by
  let U := (ℕ × ℕ) × (((ℕ × ℕ) × ℕ) × QIMonomial)
  have hu1 : Primrec fun u : U ↦ u.1 := Primrec.fst
  have hm : Primrec fun u : U ↦ u.2.2 := Primrec.snd.comp Primrec.snd
  have hacc : Primrec fun u : U ↦ u.2.1 := Primrec.fst.comp Primrec.snd
  have hct := primrec_coeffTerms.comp (Primrec.snd.comp hm)
  have hdab := Primrec.fst.comp hct
  have hmon := primrec_monomialCpxC.comp (hu1.pair (Primrec.fst.comp hm))
  have hcm := primrec₂_cpxMulC.comp (Primrec.snd.comp hct) hmon
  have hdenAcc := Primrec.snd.comp hacc
  have hreNew := primrec₂_addC.comp
    (primrec₂_mulC.comp hdab (Primrec.fst.comp (Primrec.fst.comp hacc)))
    (primrec₂_mulC.comp hdenAcc (Primrec.fst.comp hcm))
  have himNew := primrec₂_addC.comp
    (primrec₂_mulC.comp hdab (Primrec.snd.comp (Primrec.fst.comp hacc)))
    (primrec₂_mulC.comp hdenAcc (Primrec.snd.comp hcm))
  exact (hreNew.pair himNew).pair (primrec₂_mulC.comp hdab hdenAcc)

private lemma primrec_polyClearedC :
    Primrec fun x : (ℕ × ℕ) × QIPoly ↦ polyClearedC x.1.1 x.1.2 x.2 := by
  have hstep : Primrec₂ fun (x : (ℕ × ℕ) × QIPoly) (am : ((ℕ × ℕ) × ℕ) × QIMonomial) ↦
      let dab := mulC (posNatC am.2.2.1.2) (posNatC am.2.2.2.2)
      let cre := mulC (intC am.2.2.1.1) (posNatC am.2.2.2.2)
      let cim := mulC (intC am.2.2.2.1) (posNatC am.2.2.1.2)
      let mon := monomialCpxC x.1.1 x.1.2 am.2.1
      let cm := cpxMulC (cre, cim) mon
      ((addC (mulC dab am.1.1.1) (mulC am.1.2 cm.1),
        addC (mulC dab am.1.1.2) (mulC am.1.2 cm.2)),
       mulC dab am.1.2) :=
    (primrec_polyClearedStep.comp ((Primrec.fst.comp Primrec.fst).pair Primrec.snd)).to₂
  exact (Primrec.list_foldl Primrec.snd (Primrec.const ((zeroC, zeroC), oneC)) hstep).of_eq
    fun _ ↦ rfl

private lemma primrec_polyZeroEqC :
    Primrec fun x : (ℕ × ℕ) × QIPoly ↦
      let cl := polyClearedC x.1.1 x.1.2 x.2
      andCode (equalCode cl.1.1 zeroC) (equalCode cl.1.2 zeroC) := by
  have heq1 := primrec₂_equalCode.comp
    (Primrec.fst.comp (Primrec.fst.comp primrec_polyClearedC)) (Primrec.const zeroC)
  have heq2 := primrec₂_equalCode.comp
    (Primrec.snd.comp (Primrec.fst.comp primrec_polyClearedC)) (Primrec.const zeroC)
  exact primrec₂_andCode.comp heq1 heq2

private lemma primrec_varietyFormulaC :
    Primrec fun x : (ℕ × ℕ) × List QIPoly ↦ varietyFormulaC x.1.1 x.1.2 x.2 := by
  have hstep : Primrec₂ fun (x : (ℕ × ℕ) × List QIPoly) (φp : ℕ × QIPoly) ↦
      let cl := polyClearedC x.1.1 x.1.2 φp.2
      andCode φp.1 (andCode (equalCode cl.1.1 zeroC) (equalCode cl.1.2 zeroC)) :=
    (primrec₂_andCode.comp (Primrec.fst.comp Primrec.snd)
      (primrec_polyZeroEqC.comp
        ((Primrec.fst.comp Primrec.fst).pair (Primrec.snd.comp Primrec.snd)))).to₂
  exact (Primrec.list_foldl Primrec.snd (Primrec.const topCode) hstep).of_eq fun _ ↦ rfl

private lemma primrec₂_unitTorusFormulaC : Primrec₂ unitTorusFormulaC := by
  have hrec : Primrec₂ fun (off m : ℕ) ↦
      m.rec (motive := fun _ ↦ ℕ) topCode
        (fun i ih ↦
          let vx := varC (off + 2 * i)
          let vy := varC (off + 2 * i + 1)
          andCode ih (equalCode (addC (mulC vx vx) (mulC vy vy)) oneC)) := by
    have hidx := Primrec.nat_add.comp (α := ℕ × (ℕ × ℕ)) Primrec.fst
      (Primrec.nat_mul.comp (Primrec.const 2) (Primrec.fst.comp Primrec.snd))
    have hvx := primrec_varC.comp hidx
    have hvy := primrec_varC.comp (Primrec.succ.comp hidx)
    have hsq := primrec₂_addC.comp (primrec₂_mulC.comp hvx hvx) (primrec₂_mulC.comp hvy hvy)
    exact Primrec.nat_rec (Primrec.const topCode)
      (primrec₂_andCode.comp (Primrec.snd.comp Primrec.snd)
        (primrec₂_equalCode.comp hsq (Primrec.const oneC))).to₂
  refine hrec.of_eq fun off m ↦ ?_
  induction m with
  | zero => rfl
  | succ m ih => simp [unitTorusFormulaC, ← ih]

private lemma primrec_sumSqCoordsC :
    Primrec fun x : (ℕ × ℕ) × List ℕ ↦ sumSqCoordsC x.1.1 x.1.2 x.2 := by
  let step : ((ℕ × ℕ) × List ℕ) → ((ℕ × ℕ) × ℕ) → ℕ × ℕ :=
    fun x sc ↦
      if sc.1.1 < x.1.2 ∧ sc.2 < x.1.1 then
        let dx := addC (varC (2 * x.1.1 + 1 + 2 * sc.1.1)) (negC (varC (2 * sc.2)))
        let dy := addC (varC (2 * x.1.1 + 1 + 2 * sc.1.1 + 1)) (negC (varC (2 * sc.2 + 1)))
        (sc.1.1 + 1, addC sc.1.2 (addC (mulC dx dx) (mulC dy dy)))
      else (sc.1.1 + 1, sc.1.2)
  have hn := Primrec.fst.comp (α := ((ℕ × ℕ) × List ℕ) × ((ℕ × ℕ) × ℕ))
    (Primrec.fst.comp Primrec.fst)
  have hd := Primrec.snd.comp (α := ((ℕ × ℕ) × List ℕ) × ((ℕ × ℕ) × ℕ))
    (Primrec.fst.comp Primrec.fst)
  have hi := Primrec.fst.comp (α := ((ℕ × ℕ) × List ℕ) × ((ℕ × ℕ) × ℕ))
    (Primrec.fst.comp Primrec.snd)
  have hacc := Primrec.snd.comp (α := ((ℕ × ℕ) × List ℕ) × ((ℕ × ℕ) × ℕ))
    (Primrec.fst.comp Primrec.snd)
  have hc := Primrec.snd.comp (α := ((ℕ × ℕ) × List ℕ) × ((ℕ × ℕ) × ℕ)) Primrec.snd
  have hcond := (Primrec.nat_lt.comp hi hd).and (Primrec.nat_lt.comp hc hn)
  have hzi := Primrec.nat_add.comp
    (Primrec.succ.comp (Primrec.nat_mul.comp (Primrec.const 2) hn))
    (Primrec.nat_mul.comp (Primrec.const 2) hi)
  have hxc := Primrec.nat_mul.comp (Primrec.const 2) hc
  have hdx := primrec₂_addC.comp (primrec_varC.comp hzi) (primrec_negC.comp (primrec_varC.comp hxc))
  have hdy := primrec₂_addC.comp (primrec_varC.comp (Primrec.succ.comp hzi))
    (primrec_negC.comp (primrec_varC.comp (Primrec.succ.comp hxc)))
  have hthen := primrec₂_addC.comp hacc
    (primrec₂_addC.comp (primrec₂_mulC.comp hdx hdx) (primrec₂_mulC.comp hdy hdy))
  have hstep : Primrec₂ step :=
    (Primrec.ite hcond ((Primrec.succ.comp hi).pair hthen)
      ((Primrec.succ.comp hi).pair hacc)).to₂
  exact Primrec.snd.comp (Primrec.list_foldl Primrec.snd (Primrec.const (0, zeroC)) hstep)

private lemma primrec_projEqFormulaC :
    Primrec fun x : (ℕ × ℕ) × List ℕ ↦ projEqFormulaC x.1.1 x.1.2 x.2 := by
  let step : ((ℕ × ℕ) × List ℕ) → ((ℕ × ℕ) × ℕ) → ℕ × ℕ :=
    fun x sc ↦
      if sc.1.1 < x.1.2 ∧ sc.2 < x.1.1 then
        let eqRe :=
          equalCode (varC (2 * x.1.1 + 1 + 2 * x.1.2 + 2 * sc.2))
            (varC (2 * x.1.1 + 1 + 2 * sc.1.1))
        let eqIm :=
          equalCode (varC (2 * x.1.1 + 1 + 2 * x.1.2 + 2 * sc.2 + 1))
            (varC (2 * x.1.1 + 1 + 2 * sc.1.1 + 1))
        (sc.1.1 + 1, andCode sc.1.2 (andCode eqRe eqIm))
      else (sc.1.1 + 1, sc.1.2)
  have hn := Primrec.fst.comp (α := ((ℕ × ℕ) × List ℕ) × ((ℕ × ℕ) × ℕ))
    (Primrec.fst.comp Primrec.fst)
  have hd := Primrec.snd.comp (α := ((ℕ × ℕ) × List ℕ) × ((ℕ × ℕ) × ℕ))
    (Primrec.fst.comp Primrec.fst)
  have hi := Primrec.fst.comp (α := ((ℕ × ℕ) × List ℕ) × ((ℕ × ℕ) × ℕ))
    (Primrec.fst.comp Primrec.snd)
  have hacc := Primrec.snd.comp (α := ((ℕ × ℕ) × List ℕ) × ((ℕ × ℕ) × ℕ))
    (Primrec.fst.comp Primrec.snd)
  have hc := Primrec.snd.comp (α := ((ℕ × ℕ) × List ℕ) × ((ℕ × ℕ) × ℕ)) Primrec.snd
  have hcond := (Primrec.nat_lt.comp hi hd).and (Primrec.nat_lt.comp hc hn)
  have hbase := Primrec.succ.comp (Primrec.nat_mul.comp (Primrec.const 2) hn)
  have hyc := Primrec.nat_add.comp
    (Primrec.nat_add.comp hbase (Primrec.nat_mul.comp (Primrec.const 2) hd))
    (Primrec.nat_mul.comp (Primrec.const 2) hc)
  have hzi := Primrec.nat_add.comp hbase (Primrec.nat_mul.comp (Primrec.const 2) hi)
  have heqRe := primrec₂_equalCode.comp (primrec_varC.comp hyc) (primrec_varC.comp hzi)
  have heqIm := primrec₂_equalCode.comp
    (primrec_varC.comp (Primrec.succ.comp hyc)) (primrec_varC.comp (Primrec.succ.comp hzi))
  have hthen := primrec₂_andCode.comp hacc (primrec₂_andCode.comp heqRe heqIm)
  have hstep : Primrec₂ step :=
    (Primrec.ite hcond ((Primrec.succ.comp hi).pair hthen)
      ((Primrec.succ.comp hi).pair hacc)).to₂
  exact Primrec.snd.comp (Primrec.list_foldl Primrec.snd (Primrec.const (0, topCode)) hstep)

private lemma primrec₂_iterExC : Primrec₂ iterExC := by
  have haux : ∀ m c, iterExC m c = exCode^[m] c := by
    intro m
    induction m with
    | zero => intro _; rfl
    | succ m ih => intro c; rw [iterExC, ih, Function.iterate_succ_apply]
  have hiter : Primrec₂ fun (m c : ℕ) ↦ exCode^[m] c :=
    (Primrec.nat_iterate Primrec.fst Primrec.snd (primrec_exCode.comp Primrec.snd).to₂).to₂
  exact hiter.of_eq fun m c ↦ (haux m c).symm

private lemma primrec₂_iterAllC : Primrec₂ iterAllC := by
  have haux : ∀ m c, iterAllC m c = allCode^[m] c := by
    intro m
    induction m with
    | zero => intro _; rfl
    | succ m ih => intro c; rw [iterAllC, ih, Function.iterate_succ_apply]
  have hiter : Primrec₂ fun (m c : ℕ) ↦ allCode^[m] c :=
    (Primrec.nat_iterate Primrec.fst Primrec.snd (primrec_allCode.comp Primrec.snd).to₂).to₂
  exact hiter.of_eq fun m c ↦ (haux m c).symm

private lemma primrec_sentenceCoordsC :
    Primrec fun x : ℕ × List ℕ × List QIPoly ↦ sentenceCoordsC x.1 x.2.1 x.2.2 := by
  have hn := Primrec.fst (α := ℕ) (β := List ℕ × List QIPoly)
  have hcoords := Primrec.fst.comp (Primrec.snd (α := ℕ) (β := List ℕ × List QIPoly))
  have hP := Primrec.snd.comp (Primrec.snd (α := ℕ) (β := List ℕ × List QIPoly))
  have hd := Primrec.list_length.comp hcoords
  have h2n := Primrec.nat_mul.comp (Primrec.const 2) hn
  have h2d := Primrec.nat_mul.comp (Primrec.const 2) hd
  have h2n1 := Primrec.succ.comp h2n
  have hoff_y := Primrec.nat_add.comp h2n1 h2d
  have hx0V := primrec_varietyFormulaC.comp ((hn.pair (Primrec.const 0)).pair hP)
  have hx0T := primrec₂_unitTorusFormulaC.comp (Primrec.const 0) hn
  have heps := primrec₂_ltC.comp (Primrec.const zeroC) (primrec_varC.comp h2n)
  have hzT := primrec₂_unitTorusFormulaC.comp h2n1 hd
  have hdist := primrec₂_ltC.comp
    (primrec_sumSqCoordsC.comp ((hn.pair hd).pair hcoords)) (primrec_varC.comp h2n)
  have hyV := primrec_varietyFormulaC.comp ((hn.pair hoff_y).pair hP)
  have hyT := primrec₂_unitTorusFormulaC.comp hoff_y hn
  have hyproj := primrec_projEqFormulaC.comp ((hn.pair hd).pair hcoords)
  have hexy := primrec₂_iterExC.comp h2n
    (primrec₂_andCode.comp (primrec₂_andCode.comp hyV hyT) hyproj)
  have hallz := primrec₂_iterAllC.comp h2d
    (primrec₂_impCode.comp (primrec₂_andCode.comp hzT hdist) hexy)
  exact primrec₂_iterExC.comp h2n1
    (primrec₂_andCode.comp (primrec₂_andCode.comp (primrec₂_andCode.comp hx0V hx0T) heps) hallz)

/-- Primitive recursiveness of `encodeSentence (zariskiDenseRCFSentenceCoords ...)`. -/
theorem primrec_encode_zariskiDenseRCFSentenceCoords :
    Primrec fun x : ℕ × List ℕ × List QIPoly ↦
      encodeSentence (zariskiDenseRCFSentenceCoords x.1 x.2.1 x.2.2) :=
  primrec_sentenceCoordsC.of_eq fun x ↦
    (encode_zariskiDenseRCFSentenceCoords x.1 x.2.1 x.2.2).symm

/-- Primitive recursiveness of `encodeSentence (zariskiDenseRCFSentence n d P)`. -/
theorem primrec_encode_zariskiDenseRCFSentence :
    Primrec fun x : ℕ × ℕ × List QIPoly ↦
      encodeSentence (zariskiDenseRCFSentence x.1 x.2.1 x.2.2) :=
  (primrec_encode_zariskiDenseRCFSentenceCoords.comp
    (Primrec.fst.pair
      ((Primrec.list_range.comp (Primrec.fst.comp Primrec.snd)).pair
        (Primrec.snd.comp Primrec.snd)))).of_eq fun x ↦ by
    rw [← zariskiDenseRCFSentence_def]

private lemma primrec_powersetRange : Primrec powersetRange := by
  have hstep : Primrec₂ fun (m : ℕ) (ih : List (List ℕ)) ↦
      ih ++ ih.map (fun l ↦ l ++ [m]) :=
    (Primrec.list_append.comp Primrec.snd
      (Primrec.list_map Primrec.snd
        (Primrec.list_concat.comp Primrec.snd (Primrec.fst.comp Primrec.fst)).to₂)).to₂
  have hrec := Primrec.nat_rec₁ [ [] ] hstep
  refine hrec.of_eq fun m ↦ ?_
  induction m with
  | zero => exact powersetRange_zero.symm
  | succ m ih => simp [powersetRange_succ, ← ih]

/-- Primitive recursiveness of `encodeSentence (zariskiDenseRCFSentenceCoordFree n d P)`. -/
theorem primrec_encode_zariskiDenseRCFSentenceCoordFree :
    Primrec fun x : ℕ × ℕ × List QIPoly ↦
      encodeSentence (zariskiDenseRCFSentenceCoordFree x.1 x.2.1 x.2.2) := by
  have hR : PrimrecRel (fun (l : List ℕ) (d : ℕ) ↦ l.length = d) :=
    Primrec.eq.comp (Primrec.list_length.comp Primrec.fst) Primrec.snd
  have hsublists : Primrec fun x : ℕ × ℕ × List QIPoly ↦
      (powersetRange x.1).filter (fun l ↦ decide (l.length = x.2.1)) :=
    hR.listFilter.comp (primrec_powersetRange.comp Primrec.fst)
      (Primrec.fst.comp Primrec.snd)
  let stepC : (ℕ × ℕ × List QIPoly) → (ℕ × List ℕ) → ℕ :=
    fun x σc ↦ orCode σc.1 (sentenceCoordsC x.1 σc.2 x.2.2)
  have hstepC : Primrec₂ stepC :=
    (primrec₂_orCode.comp (Primrec.fst.comp Primrec.snd)
      (primrec_sentenceCoordsC.comp
        ((Primrec.fst.comp Primrec.fst).pair
          ((Primrec.snd.comp Primrec.snd).pair
            (Primrec.snd.comp (Primrec.snd.comp Primrec.fst)))))).to₂
  have hfn := Primrec.list_foldl hsublists (Primrec.const falsumCode) hstepC
  refine hfn.of_eq fun x ↦ ?_
  have haux : ∀ (L : List (List ℕ)) (σ₀ : lOring.Sentence),
      encodeSentence (L.foldl (fun σ coords ↦ σ ⊔ zariskiDenseRCFSentenceCoords x.1 coords x.2.2)
        σ₀) =
      L.foldl (fun σC coords ↦ orCode σC (sentenceCoordsC x.1 coords x.2.2))
        (encodeSentence σ₀) := by
    intro L
    induction L with
    | nil => intro _; rfl
    | cons c cs ih =>
      intro σ₀
      simp only [List.foldl_cons]
      rw [ih]
      congr 1
      rw [encodeSentence_def, encodeFormula_def, encodeBoundedFormula_sup,
        ← encodeFormula_def, ← encodeSentence_def,
        ← encodeFormula_def, ← encodeSentence_def,
        encode_zariskiDenseRCFSentenceCoords]
  rw [zariskiDenseRCFSentenceCoordFree_def]
  exact (haux _ ⊥).symm

/-- Primitive recursiveness of `encodeSentence (zariskiDenseRCFSentenceComponents n comps)`. -/
theorem primrec_encode_zariskiDenseRCFSentenceComponents :
    Primrec fun x : ℕ × List (List QIPoly × ℕ) ↦
      encodeSentence (zariskiDenseRCFSentenceComponents x.1 x.2) := by
  let stepC : (ℕ × List (List QIPoly × ℕ)) → (ℕ × (List QIPoly × ℕ)) → ℕ :=
    fun x σc ↦
      andCode σc.1 (encodeSentence (zariskiDenseRCFSentenceCoordFree x.1 σc.2.2 σc.2.1))
  have hstepC : Primrec₂ stepC :=
    (primrec₂_andCode.comp (Primrec.fst.comp Primrec.snd)
      (primrec_encode_zariskiDenseRCFSentenceCoordFree.comp
        ((Primrec.fst.comp Primrec.fst).pair
          ((Primrec.snd.comp (Primrec.snd.comp Primrec.snd)).pair
            (Primrec.fst.comp (Primrec.snd.comp Primrec.snd)))))).to₂
  have hfn := Primrec.list_foldl Primrec.snd (Primrec.const topCode) hstepC
  refine hfn.of_eq fun x ↦ ?_
  have haux : ∀ (L : List (List QIPoly × ℕ)) (σ₀ : lOring.Sentence),
      encodeSentence (L.foldl (fun σ c ↦ σ ⊓ zariskiDenseRCFSentenceCoordFree x.1 c.2 c.1) σ₀) =
      L.foldl (fun σC c ↦
        andCode σC (encodeSentence (zariskiDenseRCFSentenceCoordFree x.1 c.2 c.1)))
        (encodeSentence σ₀) := by
    intro L
    induction L with
    | nil => intro _; rfl
    | cons c cs ih =>
      intro σ₀
      simp only [List.foldl_cons]
      rw [ih]
      congr 1
  rw [zariskiDenseRCFSentenceComponents_def]
  exact (haux _ ⊤).symm

/-- **Decidability (`ComputablePred`) of `zariskiDenseRCFSentence`** (`tori.tex:545-556`,
Proposition 3.3 formula `(3.1)`): first-order truth in `ℝ` of `zariskiDenseRCFSentence n d P` is a
computable predicate on `(n, d, P) : ℕ × ℕ × List QIPoly`. -/
theorem computablePred_zariskiDenseRCFSentence :
    let _ := compatibleRingOfRing ℝ
    let _ := Language.orderStructure ℝ
    ComputablePred fun x : ℕ × ℕ × List QIPoly ↦
      ℝ ⊨ zariskiDenseRCFSentence x.1 x.2.1 x.2.2 := by
  intro _ _
  exact computablePred_realize_real_of_computable_encode
    primrec_encode_zariskiDenseRCFSentence.to_comp

/-- **Decidability (`ComputablePred`) of `zariskiDenseRCFSentenceCoordFree`**: coordinate-free
first-order truth in `ℝ` of `zariskiDenseRCFSentenceCoordFree n d P` is a computable predicate on
`(n, d, P) : ℕ × ℕ × List QIPoly`. -/
theorem computablePred_zariskiDenseRCFSentenceCoordFree :
    let _ := compatibleRingOfRing ℝ
    let _ := Language.orderStructure ℝ
    ComputablePred fun x : ℕ × ℕ × List QIPoly ↦
      ℝ ⊨ zariskiDenseRCFSentenceCoordFree x.1 x.2.1 x.2.2 := by
  intro _ _
  exact computablePred_realize_real_of_computable_encode
    primrec_encode_zariskiDenseRCFSentenceCoordFree.to_comp

/-- **Decidability (`ComputablePred`) of `zariskiDenseRCFSentenceComponents`**: component-wise
first-order truth in `ℝ` of `zariskiDenseRCFSentenceComponents n comps` is a computable predicate
on `(n, comps) : ℕ × List (List QIPoly × ℕ)`. -/
theorem computablePred_zariskiDenseRCFSentenceComponents :
    let _ := compatibleRingOfRing ℝ
    let _ := Language.orderStructure ℝ
    ComputablePred fun x : ℕ × List (List QIPoly × ℕ) ↦
      ℝ ⊨ zariskiDenseRCFSentenceComponents x.1 x.2 := by
  intro _ _
  exact computablePred_realize_real_of_computable_encode
    primrec_encode_zariskiDenseRCFSentenceComponents.to_comp

/-- **Proposition 3.3 Decision Procedure for Irreducible `ℚ(i)`-Varieties (`tori.tex:545-556`)**:
there exists a total computable Boolean decision procedure `dec : ℕ × ℕ × List QIPoly → Bool` such
that for every `(n, d, P)` cutting out an irreducible variety `V = varietyOfQISystem n P ⊆ ℂ^n` of
complex dimension `d`, `dec (n, d, P) = true` if and only if `V ∩ 𝕊₁^n` is Zariski dense in `V`. -/
theorem exists_computable_decider_zariskiDenseIn_irreducible :
    ∃ dec : ℕ × ℕ × List QIPoly → Bool,
      Computable dec ∧
      ∀ (n d : ℕ) (P : List QIPoly),
        IsIrreducibleVariety (varietyOfQISystem n P) →
        complexDim (varietyOfQISystem n P) = (d : WithBot ℕ∞) →
        (dec (n, d, P) = true ↔
          ZariskiDenseIn (varietyOfQISystem n P ∩ unitTorus n) (varietyOfQISystem n P)) := by
  let _ := compatibleRingOfRing ℝ
  let _ := Language.orderStructure ℝ
  obtain ⟨dec, hcomp, heq⟩ :=
    ComputablePred.computable_iff.1 computablePred_zariskiDenseRCFSentenceCoordFree
  refine ⟨dec, hcomp, fun n d P hirr hdim ↦ ?_⟩
  have h1 : (ℝ ⊨ zariskiDenseRCFSentenceCoordFree n d P) ↔ (dec (n, d, P) = true) :=
    Eq.to_iff (congrFun heq (n, d, P))
  exact h1.symm.trans (real_realize_zariskiDenseRCFSentenceCoordFree_iff hirr hdim)

/-- **Repaired Proposition 3.3 Decision Procedure for Reducible `ℚ(i)`-Varieties**: there exists a
total computable Boolean decision procedure `dec : ℕ × List (List QIPoly × ℕ) → Bool` deciding
whether `V ∩ 𝕊₁^n` is Zariski dense in any algebraic variety `V ⊆ ℂ^n` presented via its
irredundant irreducible `ℚ(i)`-components `comps`. -/
theorem exists_computable_decider_zariskiDenseIn_components :
    ∃ dec : ℕ × List (List QIPoly × ℕ) → Bool,
      Computable dec ∧
      ∀ (n : ℕ) (V : Set (Fin n → ℂ)) (comps : List (List QIPoly × ℕ)),
        (∀ c ∈ comps, IsIrreducibleVariety (varietyOfQISystem n c.1)) →
        (∀ c ∈ comps, complexDim (varietyOfQISystem n c.1) = (c.2 : WithBot ℕ∞)) →
        IsAntichain (· ⊆ ·) {W | ∃ c ∈ comps, varietyOfQISystem n c.1 = W} →
        V = (⋃ c ∈ comps, varietyOfQISystem n c.1) →
        (dec (n, comps) = true ↔ ZariskiDenseIn (V ∩ unitTorus n) V) := by
  let _ := compatibleRingOfRing ℝ
  let _ := Language.orderStructure ℝ
  obtain ⟨dec, hcomp, heq⟩ :=
    ComputablePred.computable_iff.1 computablePred_zariskiDenseRCFSentenceComponents
  refine ⟨dec, hcomp, fun n V comps hirr hdim hanti hV ↦ ?_⟩
  have h1 : (ℝ ⊨ zariskiDenseRCFSentenceComponents n comps) ↔ (dec (n, comps) = true) :=
    Eq.to_iff (congrFun heq (n, comps))
  exact h1.symm.trans (real_realize_zariskiDenseRCFSentenceComponents_iff hirr hdim hanti hV)

private lemma rePred_exists_of_computablePred {α β : Type*} [Primcodable α] [Primcodable β]
    {P : α → β → Prop} (hP : ComputablePred fun p : α × β ↦ P p.1 p.2) :
    REPred fun a ↦ ∃ b : β, P a b := by
  obtain ⟨f, hf, hfeq⟩ := ComputablePred.computable_iff.1 hP
  let g : α → ℕ → Bool := fun a k ↦
    Option.casesOn (Encodable.decode (α := β) k) false fun b ↦ f (a, b)
  have hg_raw : Computable₂ (fun p : α × ℕ ↦ fun b : β ↦ f (p.1, b)) :=
    hf.comp ((Computable.fst.comp Computable.fst).pair Computable.snd)
  have hg : Computable₂ g :=
    (Computable.option_casesOn (Computable.decode.comp Computable.snd)
      (Computable.const false) hg_raw).to₂
  refine (Partrec.dom_re (Partrec.rfind hg.partrec₂)).of_eq fun a ↦ ?_
  rw [Nat.rfind_dom]
  constructor
  · rintro ⟨k, hk, _⟩
    have hgk : g a k = true := by simpa using hk
    rcases hdec : Encodable.decode (α := β) k with _ | b
    · simp [g, hdec] at hgk
    · have hfb : f (a, b) = true := by simpa [g, hdec] using hgk
      exact ⟨b, (Eq.to_iff (congrFun hfeq (a, b))).2 (by simpa using hfb)⟩
  · rintro ⟨b, hab⟩
    refine ⟨Encodable.encode b, ?_, fun _ ↦ trivial⟩
    have hfb : f (a, b) = true := by simpa using (Eq.to_iff (congrFun hfeq (a, b))).1 hab
    simpa [g, Encodable.encodek] using hfb

/-- Recursively enumerable non-density witness search for arbitrary `ℚ(i)`-polynomial systems
`P ⊆ ℚ(i)[z_0, ..., z_{n-1}]`. -/
theorem rePred_negWitness :
    let _ := compatibleRingOfRing ℝ
    let _ := Language.orderStructure ℝ
    REPred fun x : ℕ × List QIPoly ↦
      ∃ D : ℕ, ℝ ⊨ negWitnessSentence x.1 x.2 (expsBox x.1 D) := by
  intro _ _
  exact rePred_exists_of_computablePred
    (computablePred_realize_real_of_computable_encode primrec_encode_negWitnessSentence.to_comp)

/-- Recursively enumerable density witness search (via birational hypersurface components) for
arbitrary `ℚ(i)`-polynomial systems `P ⊆ ℚ(i)[z_0, ..., z_{n-1}]`. -/
theorem rePred_posWitness :
    let _ := compatibleRingOfRing ℝ
    let _ := Language.orderStructure ℝ
    REPred fun x : ℕ × List QIPoly ↦
      ∃ specs : List (List ℕ × ℕ × ℕ), ℝ ⊨ posWitnessSentence x.1 x.2 specs := by
  intro _ _
  exact rePred_exists_of_computablePred
    (computablePred_realize_real_of_computable_encode primrec_encode_posWitnessSentence.to_comp)

/-- **Unrestricted Decidability (`ComputablePred`) for Proposition 3.3 (`tori.tex:545-547`)**:
Zariski density of `V ∩ 𝕊₁^n` in `V = varietyOfQISystem n P` is a computable predicate of
`(n, P) : ℕ × List QIPoly`, without any pre-supplied dimension, irreducibility, or component
decomposition hypotheses. -/
theorem computablePred_zariskiDenseIn :
    ComputablePred fun x : ℕ × List QIPoly ↦
      ZariskiDenseIn (varietyOfQISystem x.1 x.2 ∩ unitTorus x.1)
        (varietyOfQISystem x.1 x.2) := by
  let _ := compatibleRingOfRing ℝ
  let _ := Language.orderStructure ℝ
  refine ComputablePred.computable_iff_re_compl_re'.2 ⟨?_, ?_⟩
  · exact rePred_posWitness.of_eq fun x ↦ (exists_posWitnessSentence_iff x.1 x.2).symm
  · exact rePred_negWitness.of_eq fun x ↦ (exists_negWitnessSentence_iff x.1 x.2).symm

/-- **Proposition 3.3 Unrestricted Algorithmic Decision Procedure (`tori.tex:545-547`)**:
there exists a total computable Boolean algorithm `dec : ℕ × List QIPoly → Bool` taking only the
ambient dimension `n` and finite `ℚ(i)`-polynomial system `P` (without pre-supplied dimension,
irreducibility, or component decomposition witnesses) and deciding whether `V ∩ 𝕊₁^n` is
Zariski dense in `V = varietyOfQISystem n P ⊆ ℂ^n`. -/
theorem exists_computable_decider_zariskiDenseIn :
    ∃ dec : ℕ × List QIPoly → Bool,
      Computable dec ∧
      ∀ (n : ℕ) (P : List QIPoly),
        (dec (n, P) = true ↔
          ZariskiDenseIn (varietyOfQISystem n P ∩ unitTorus n) (varietyOfQISystem n P)) := by
  obtain ⟨dec, hcomp, heq⟩ := ComputablePred.computable_iff.1 computablePred_zariskiDenseIn
  exact ⟨dec, hcomp, fun n P ↦ (Eq.to_iff (congrFun heq (n, P))).symm⟩

end EffectiveRCFDecision

end Papers.arxiv_2409_12867

end
