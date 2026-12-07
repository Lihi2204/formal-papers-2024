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

import Mathlib.Computability.Primrec.List

/-!
# Primitive-Recursive Base Gödel Encodings for General `RCF` Witnesses (`arXiv:2409.12867v1`)

This module establishes the foundational `lOring` Gödel-code constructors and `Primrec` lemmas
for the terms and subformulas (`evalCpxPolyC`, `evalLeadC`, `memClosureCC`, `unitTorusFormulaC`,
and `gVarietyFormulaC`) used in `GeneralRCFEncode.lean`.
-/

public section

namespace Papers.arxiv_2409_12867

open FirstOrder FirstOrder.Language FirstOrder.OrderedRing FirstOrder.Ring

section GeneralGödelEncodings

/-! #### Basic `lOring` Gödel-Code Constructors and `Primrec` Lemmas -/

/-- Gödel code of bound variable `&j`. -/
def gVarC (j : ℕ) : ℕ := varCode (2 * j + 1)

/-- Gödel code of ring constant `0`. -/
def gZeroC : ℕ :=
  funcCode 0 (ComputableLanguage.encodeFunc (inlR.onFunction FirstOrder.Ring.zeroFunc))
    (Encodable.encode ([] : List ℕ))

/-- Gödel code of ring constant `1`. -/
def gOneC : ℕ :=
  funcCode 0 (ComputableLanguage.encodeFunc (inlR.onFunction FirstOrder.Ring.oneFunc))
    (Encodable.encode ([] : List ℕ))

/-- Gödel code of unary negation `-c`. -/
def gNegC (c : ℕ) : ℕ :=
  funcCode 1 (ComputableLanguage.encodeFunc (inlR.onFunction FirstOrder.Ring.negFunc))
    (Encodable.encode [c])

/-- Gödel code of binary addition `c₁ + c₂`. -/
def gAddC (c₁ c₂ : ℕ) : ℕ :=
  funcCode 2 (ComputableLanguage.encodeFunc (inlR.onFunction FirstOrder.Ring.addFunc))
    (Encodable.encode [c₁, c₂])

/-- Gödel code of binary multiplication `c₁ * c₂`. -/
def gMulC (c₁ c₂ : ℕ) : ℕ :=
  funcCode 2 (ComputableLanguage.encodeFunc (inlR.onFunction FirstOrder.Ring.mulFunc))
    (Encodable.encode [c₁, c₂])

/-- Gödel code of order atomic formula `c₁ ≤ c₂`. -/
def gLeC (c₁ c₂ : ℕ) : ℕ :=
  relCode 2 (ComputableLanguage.encodeRel (inrO.onRelation (leSymb : Language.order.Relations 2)))
    (Encodable.encode [c₁, c₂])

/-- Gödel code of strict inequality formula `c₁ < c₂`. -/
def gLtC (c₁ c₂ : ℕ) : ℕ :=
  andCode (gLeC c₁ c₂) (negCode (equalCode c₁ c₂))

/-- Gödel code of positive natural numeral `d + 1`. -/
def gPosNatC : ℕ → ℕ
  | 0 => gOneC
  | d + 1 => gAddC (gPosNatC d) gOneC

/-- Gödel code of natural numeral `d`. -/
def gNatC : ℕ → ℕ
  | 0 => gZeroC
  | d + 1 => gAddC (gNatC d) gOneC

/-- Gödel code of integer numeral `z`. -/
def gIntC : ℤ → ℕ
  | Int.ofNat n => gNatC n
  | Int.negSucc n => gNegC (gNatC (n + 1))

/-- Gödel code pair for complex multiplication `p * q`. -/
def gCpxMulC (p q : ℕ × ℕ) : ℕ × ℕ :=
  (gAddC (gMulC p.1 q.1) (gNegC (gMulC p.2 q.2)),
   gAddC (gMulC p.1 q.2) (gMulC p.2 q.1))

/-- Gödel code pair for complex power `p ^ e`. -/
def gCpxPowC (p : ℕ × ℕ) : ℕ → ℕ × ℕ
  | 0 => (gOneC, gZeroC)
  | e + 1 => gCpxMulC (gCpxPowC p e) p

/-- Gödel code pair for complex monomial evaluation over `n` variables at `offset`. -/
def gMonomialCpxC (n offset : ℕ) (exps : List ℕ) : ℕ × ℕ :=
  (exps.foldl
    (fun (st : ℕ × (ℕ × ℕ)) e ↦
      (st.1 + 1,
       gCpxMulC st.2
         (if st.1 < n then gCpxPowC (gVarC (offset + 2 * st.1), gVarC (offset + 2 * st.1 + 1)) e
          else (gOneC, gZeroC))))
    (0, (gOneC, gZeroC))).2

/-- Gödel code triple for cleared-denominator complex evaluation of a `QIPoly`. -/
def gPolyClearedC (n offset : ℕ) (p : QIPoly) : (ℕ × ℕ) × ℕ :=
  p.foldl
    (fun acc m ↦
      let dab := gMulC (gPosNatC m.2.1.2) (gPosNatC m.2.2.2)
      let cre := gMulC (gIntC m.2.1.1) (gPosNatC m.2.2.2)
      let cim := gMulC (gIntC m.2.2.1) (gPosNatC m.2.1.2)
      let mon := gMonomialCpxC n offset m.1
      let cm := gCpxMulC (cre, cim) mon
      ((gAddC (gMulC dab acc.1.1) (gMulC acc.2 cm.1),
        gAddC (gMulC dab acc.1.2) (gMulC acc.2 cm.2)),
       gMulC dab acc.2))
    ((gZeroC, gZeroC), gOneC)

/-- Gödel code for the vanishing formula of a list of `QIPoly` equations. -/
def gVarietyFormulaC (n offset : ℕ) (P : List QIPoly) : ℕ :=
  P.foldl
    (fun φ p ↦
      let cl := gPolyClearedC n offset p
      andCode φ (andCode (equalCode cl.1.1 gZeroC) (equalCode cl.1.2 gZeroC)))
    topCode

/-- Gödel code for the unit-torus membership formula `|z_j|^2 = 1` for `m` coordinates. -/
def gUnitTorusFormulaC (offset : ℕ) : ℕ → ℕ
  | 0 => topCode
  | m + 1 =>
    let vx := gVarC (offset + 2 * m)
    let vy := gVarC (offset + 2 * m + 1)
    andCode (gUnitTorusFormulaC offset m)
      (equalCode (gAddC (gMulC vx vx) (gMulC vy vy)) gOneC)

/-- Gödel code for `m` nested existential quantifiers over formula code `c`. -/
def gIterExC : ℕ → ℕ → ℕ
  | 0, c => c
  | m + 1, c => gIterExC m (exCode c)

/-- Gödel code for `m` nested universal quantifiers over formula code `c`. -/
def gIterAllC : ℕ → ℕ → ℕ
  | 0, c => c
  | m + 1, c => gIterAllC m (allCode c)

lemma gEncode_rVarTerm {k : ℕ} (i : Fin k) :
    encodeTerm (rVarTerm i) = gVarC i.1 := by
  rw [rVarTerm_def, encodeTerm_var, gVarC]
  simp [Encodable.encode, Encodable.encodeSum, Encodable.encodeSubtype]

lemma gEncode_rZeroTerm {k : ℕ} : encodeTerm (rZeroTerm (k := k)) = gZeroC := by
  rw [rZeroTerm_def, encodeTerm_func, List.ofFn_zero, gZeroC]

lemma gEncode_rOneTerm {k : ℕ} : encodeTerm (rOneTerm (k := k)) = gOneC := by
  rw [rOneTerm_def, encodeTerm_func, List.ofFn_zero, gOneC]

lemma gEncode_rNegTerm {k : ℕ} (t : lOring.Term (Empty ⊕ Fin k)) :
    encodeTerm (rNegTerm t) = gNegC (encodeTerm t) := by
  rw [rNegTerm_def, encodeTerm_func, gNegC]; simp

lemma gEncode_rAddTerm {k : ℕ} (t₁ t₂ : lOring.Term (Empty ⊕ Fin k)) :
    encodeTerm (rAddTerm t₁ t₂) = gAddC (encodeTerm t₁) (encodeTerm t₂) := by
  rw [rAddTerm_def, encodeTerm_func, gAddC]; simp

lemma gEncode_rMulTerm {k : ℕ} (t₁ t₂ : lOring.Term (Empty ⊕ Fin k)) :
    encodeTerm (rMulTerm t₁ t₂) = gMulC (encodeTerm t₁) (encodeTerm t₂) := by
  rw [rMulTerm_def, encodeTerm_func, gMulC]; simp

lemma gEncode_rPosNatTerm {k : ℕ} (d : ℕ) :
    encodeTerm (rPosNatTerm (k := k) d) = gPosNatC d := by
  induction d with
  | zero => rw [rPosNatTerm_zero, gPosNatC, gEncode_rOneTerm]
  | succ d ih => simp [rPosNatTerm_succ, gPosNatC, gEncode_rAddTerm, gEncode_rOneTerm, ih]

lemma gEncode_rNatTerm {k : ℕ} (d : ℕ) :
    encodeTerm (rNatTerm (k := k) d) = gNatC d := by
  induction d with
  | zero => rw [rNatTerm_zero, gNatC, gEncode_rZeroTerm]
  | succ d ih => simp [rNatTerm_succ, gNatC, gEncode_rAddTerm, gEncode_rOneTerm, ih]

lemma gEncode_rIntTerm {k : ℕ} (z : ℤ) :
    encodeTerm (rIntTerm (k := k) z) = gIntC z := by
  cases z with
  | ofNat n => rw [rIntTerm_ofNat, gIntC, gEncode_rNatTerm]
  | negSucc n => rw [rIntTerm_negSucc, gIntC, gEncode_rNegTerm, gEncode_rNatTerm]

lemma gEncode_rLtFormula {k : ℕ} (t₁ t₂ : lOring.Term (Empty ⊕ Fin k)) :
    encodeBoundedFormula (rLtFormula t₁ t₂) = gLtC (encodeTerm t₁) (encodeTerm t₂) := by
  rw [rLtFormula_def, encodeBoundedFormula_inf, encodeBoundedFormula_not,
    encodeBoundedFormula_bdEqual, rLeFormula_def, encodeBoundedFormula_rel, gLtC, gLeC]
  simp

lemma gEncode_cpxMul {k : ℕ}
    (p q : lOring.Term (Empty ⊕ Fin k) × lOring.Term (Empty ⊕ Fin k)) :
    (encodeTerm (cpxMulTerm p q).1, encodeTerm (cpxMulTerm p q).2) =
      gCpxMulC (encodeTerm p.1, encodeTerm p.2) (encodeTerm q.1, encodeTerm q.2) := by
  simp [cpxMulTerm_def, gCpxMulC, gEncode_rAddTerm, gEncode_rMulTerm, gEncode_rNegTerm]

lemma gEncode_cpxPow {k : ℕ}
    (p : lOring.Term (Empty ⊕ Fin k) × lOring.Term (Empty ⊕ Fin k)) (e : ℕ) :
    (encodeTerm (cpxPowTerm p e).1, encodeTerm (cpxPowTerm p e).2) =
      gCpxPowC (encodeTerm p.1, encodeTerm p.2) e := by
  induction e with
  | zero => simp [cpxPowTerm_zero, gCpxPowC, gEncode_rOneTerm, gEncode_rZeroTerm]
  | succ e ih => rw [cpxPowTerm_succ, gCpxPowC, gEncode_cpxMul, ih]

lemma gEncode_monomialCpx {k : ℕ} (n offset : ℕ) (hoff : offset + 2 * n ≤ k)
    (exps : List ℕ) :
    (encodeTerm (monomialCpxTerm n offset hoff exps).1,
     encodeTerm (monomialCpxTerm n offset hoff exps).2) = gMonomialCpxC n offset exps := by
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
             gCpxMulC st.2
               (if st.1 < n then
                  gCpxPowC (gVarC (offset + 2 * st.1), gVarC (offset + 2 * st.1 + 1)) e
                else (gOneC, gZeroC))))
          (j, (encodeTerm q.1, encodeTerm q.2))).2 := by
    intro l
    induction l with
    | nil => intro _ _; rfl
    | cons e es ih =>
      intro j q
      simp only [List.foldl_cons]
      rw [ih (j + 1), gEncode_cpxMul]
      congr 3
      split_ifs with hj
      · rw [gEncode_cpxPow, gEncode_rVarTerm, gEncode_rVarTerm]
      · simp [gEncode_rOneTerm, gEncode_rZeroTerm]
  simpa [monomialCpxTerm_def, gMonomialCpxC, gEncode_rOneTerm, gEncode_rZeroTerm] using
    haux exps 0 (rOneTerm, rZeroTerm)

lemma gEncode_polyCleared {k : ℕ} (n offset : ℕ) (hoff : offset + 2 * n ≤ k)
    (p : QIPoly) :
    let cl := polyClearedTerm n offset hoff p
    ((encodeTerm cl.1.1, encodeTerm cl.1.2), encodeTerm cl.2) = gPolyClearedC n offset p := by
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
            let dab := gMulC (gPosNatC m.2.1.2) (gPosNatC m.2.2.2)
            let cre := gMulC (gIntC m.2.1.1) (gPosNatC m.2.2.2)
            let cim := gMulC (gIntC m.2.2.1) (gPosNatC m.2.1.2)
            let mon := gMonomialCpxC n offset m.1
            let cm := gCpxMulC (cre, cim) mon
            ((gAddC (gMulC dab accC.1.1) (gMulC accC.2 cm.1),
              gAddC (gMulC dab accC.1.2) (gMulC accC.2 cm.2)),
             gMulC dab accC.2))
          ((encodeTerm acc.1.1, encodeTerm acc.1.2), encodeTerm acc.2) := by
    intro l
    induction l with
    | nil => intro _; rfl
    | cons m ms ih =>
      intro acc
      simp only [List.foldl_cons]
      rw [ih]
      have hcm := gEncode_cpxMul
        (rMulTerm (rIntTerm (k := k) m.2.1.1) (rPosNatTerm m.2.2.2),
         rMulTerm (rIntTerm (k := k) m.2.2.1) (rPosNatTerm m.2.1.2))
        (monomialCpxTerm n offset hoff m.1)
      have hc1 : encodeTerm
          (cpxMulTerm
            (rMulTerm (rIntTerm (k := k) m.2.1.1) (rPosNatTerm m.2.2.2),
             rMulTerm (rIntTerm (k := k) m.2.2.1) (rPosNatTerm m.2.1.2))
            (monomialCpxTerm n offset hoff m.1)).1 =
          (gCpxMulC
            (gMulC (gIntC m.2.1.1) (gPosNatC m.2.2.2), gMulC (gIntC m.2.2.1) (gPosNatC m.2.1.2))
            (gMonomialCpxC n offset m.1)).1 := by
        have h := congrArg Prod.fst hcm
        simpa [gEncode_rMulTerm, gEncode_rIntTerm, gEncode_rPosNatTerm, gEncode_monomialCpx] using h
      have hc2 : encodeTerm
          (cpxMulTerm
            (rMulTerm (rIntTerm (k := k) m.2.1.1) (rPosNatTerm m.2.2.2),
             rMulTerm (rIntTerm (k := k) m.2.2.1) (rPosNatTerm m.2.1.2))
            (monomialCpxTerm n offset hoff m.1)).2 =
          (gCpxMulC
            (gMulC (gIntC m.2.1.1) (gPosNatC m.2.2.2), gMulC (gIntC m.2.2.1) (gPosNatC m.2.1.2))
            (gMonomialCpxC n offset m.1)).2 := by
        have h := congrArg Prod.snd hcm
        simpa [gEncode_rMulTerm, gEncode_rIntTerm, gEncode_rPosNatTerm, gEncode_monomialCpx] using h
      simp only [gEncode_rAddTerm, gEncode_rMulTerm, gEncode_rPosNatTerm, hc1, hc2]
  simpa [polyClearedTerm_def, gPolyClearedC, gEncode_rZeroTerm, gEncode_rOneTerm] using
    haux p ((rZeroTerm, rZeroTerm), rOneTerm)

lemma gEncode_varietyFormula {k : ℕ} (n offset : ℕ) (hoff : offset + 2 * n ≤ k)
    (P : List QIPoly) :
    encodeBoundedFormula (varietyFormula n offset hoff P) = gVarietyFormulaC n offset P := by
  have haux : ∀ (L : List QIPoly) (φ₀ : lOring.BoundedFormula Empty k),
      encodeBoundedFormula
        (L.foldl
          (fun φ p ↦
            let cl := polyClearedTerm n offset hoff p
            φ ⊓ ((cl.1.1 =' rZeroTerm) ⊓ (cl.1.2 =' rZeroTerm))) φ₀) =
        L.foldl
          (fun φC p ↦
            let cl := gPolyClearedC n offset p
            andCode φC (andCode (equalCode cl.1.1 gZeroC) (equalCode cl.1.2 gZeroC)))
          (encodeBoundedFormula φ₀) := by
    intro L
    induction L with
    | nil => intro _; rfl
    | cons p ps ih =>
      intro φ₀
      simp only [List.foldl_cons]
      rw [ih]
      have hp := gEncode_polyCleared n offset hoff p
      have hp1 : encodeTerm (polyClearedTerm n offset hoff p).1.1 =
          (gPolyClearedC n offset p).1.1 := congrArg (fun x ↦ x.1.1) hp
      have hp2 : encodeTerm (polyClearedTerm n offset hoff p).1.2 =
          (gPolyClearedC n offset p).1.2 := congrArg (fun x ↦ x.1.2) hp
      simp [encodeBoundedFormula_inf, encodeBoundedFormula_bdEqual, gEncode_rZeroTerm, hp1, hp2]
  simpa [varietyFormula_def, gVarietyFormulaC, encodeBoundedFormula_top] using haux P ⊤

lemma gEncode_unitTorusFormula {k : ℕ} (offset m : ℕ) (hm : offset + 2 * m ≤ k) :
    encodeBoundedFormula (unitTorusFormula offset m hm) = gUnitTorusFormulaC offset m := by
  induction m with
  | zero => rw [unitTorusFormula_zero, gUnitTorusFormulaC, encodeBoundedFormula_top]
  | succ m ih =>
    simp [unitTorusFormula_succ, gUnitTorusFormulaC, encodeBoundedFormula_inf,
      encodeBoundedFormula_bdEqual, gEncode_rAddTerm, gEncode_rMulTerm, gEncode_rVarTerm,
      gEncode_rOneTerm, ih (by omega)]

lemma gEncode_iterEx {k : ℕ} :
    ∀ {m : ℕ} (φ : lOring.BoundedFormula Empty (k + m)),
      encodeBoundedFormula (iterEx (k := k) (m := m) φ) = gIterExC m (encodeBoundedFormula φ)
  | 0, φ => by rw [iterEx_zero, gIterExC]
  | m + 1, φ => by rw [iterEx_succ, gEncode_iterEx φ.ex, encodeBoundedFormula_ex, gIterExC]

lemma gEncode_iterAll {k : ℕ} :
    ∀ {m : ℕ} (φ : lOring.BoundedFormula Empty (k + m)),
      encodeBoundedFormula (iterAll (k := k) (m := m) φ) = gIterAllC m (encodeBoundedFormula φ)
  | 0, φ => by rw [iterAll_zero, gIterAllC]
  | m + 1, φ => by rw [iterAll_succ, gEncode_iterAll φ.all, encodeBoundedFormula_all, gIterAllC]

lemma gEncode_iterEx0 :
    ∀ {m : ℕ} (φ : lOring.BoundedFormula Empty m),
      encodeSentence (iterEx0 φ) = gIterExC m (encodeBoundedFormula φ)
  | 0, φ => by rw [iterEx0_zero, gIterExC, encodeSentence_def, encodeFormula_def]
  | m + 1, φ => by rw [iterEx0_succ, gEncode_iterEx0 φ.ex, encodeBoundedFormula_ex, gIterExC]

lemma gPrimrec_varC : Primrec gVarC := primrec_varCode.comp Primrec.nat_double_succ

lemma gPrimrec_negC : Primrec gNegC :=
  primrec_funcCode.comp
    ((Primrec.const
      (1, ComputableLanguage.encodeFunc (inlR.onFunction FirstOrder.Ring.negFunc))).pair
      (Primrec.encode.comp (Primrec.list_cons.comp Primrec.id (Primrec.const []))))

lemma gPrimrec₂_addC : Primrec₂ gAddC :=
  (primrec_funcCode.comp
    ((Primrec.const
      (2, ComputableLanguage.encodeFunc (inlR.onFunction FirstOrder.Ring.addFunc))).pair
      (Primrec.encode.comp
        (Primrec.list_cons.comp Primrec.fst
          (Primrec.list_cons.comp Primrec.snd (Primrec.const [])))))).to₂

lemma gPrimrec₂_mulC : Primrec₂ gMulC :=
  (primrec_funcCode.comp
    ((Primrec.const
      (2, ComputableLanguage.encodeFunc (inlR.onFunction FirstOrder.Ring.mulFunc))).pair
      (Primrec.encode.comp
        (Primrec.list_cons.comp Primrec.fst
          (Primrec.list_cons.comp Primrec.snd (Primrec.const [])))))).to₂

lemma gPrimrec₂_leC : Primrec₂ gLeC :=
  (primrec_relCode.comp
    ((Primrec.const
      (2, ComputableLanguage.encodeRel
        (inrO.onRelation (leSymb : Language.order.Relations 2)))).pair
      (Primrec.encode.comp
        (Primrec.list_cons.comp Primrec.fst
          (Primrec.list_cons.comp Primrec.snd (Primrec.const [])))))).to₂

lemma gPrimrec₂_ltC : Primrec₂ gLtC :=
  primrec₂_andCode.comp gPrimrec₂_leC (primrec_negCode.comp primrec₂_equalCode)

lemma gPrimrec_posNatC : Primrec gPosNatC := by
  have hrec : Primrec (Nat.rec (motive := fun _ ↦ ℕ) gOneC (fun _ ih ↦ gAddC ih gOneC)) :=
    Primrec.nat_rec₁ gOneC (gPrimrec₂_addC.comp Primrec.snd (Primrec.const gOneC)).to₂
  refine hrec.of_eq fun n ↦ ?_
  induction n with
  | zero => rfl
  | succ n ih => simp [gPosNatC, ← ih]

lemma gPrimrec_natC : Primrec gNatC := by
  have hrec : Primrec (Nat.rec (motive := fun _ ↦ ℕ) gZeroC (fun _ ih ↦ gAddC ih gOneC)) :=
    Primrec.nat_rec₁ gZeroC (gPrimrec₂_addC.comp Primrec.snd (Primrec.const gOneC)).to₂
  refine hrec.of_eq fun n ↦ ?_
  induction n with
  | zero => rfl
  | succ n ih => simp [gNatC, ← ih]

lemma gPrimrec_intC : Primrec gIntC := by
  rw [Primrec.ofNat_iff]
  have hfn : Primrec fun n : ℕ ↦
      cond n.bodd (gNegC (gNatC (n.div2 + 1))) (gNatC n.div2) :=
    Primrec.cond Primrec.nat_bodd
      (gPrimrec_negC.comp (gPrimrec_natC.comp (Primrec.succ.comp Primrec.nat_div2)))
      (gPrimrec_natC.comp Primrec.nat_div2)
  refine hfn.of_eq fun n ↦ ?_
  change _ = gIntC (Equiv.intEquivNat.symm n)
  simp only [Equiv.intEquivNat]
  cases hb : n.bodd <;> dsimp [Equiv.intEquivNatSumNat] <;> simp [hb, gIntC]

lemma gPrimrec₂_cpxMulC : Primrec₂ gCpxMulC := by
  have h1 : Primrec fun x : (ℕ × ℕ) × (ℕ × ℕ) ↦
      gAddC (gMulC x.1.1 x.2.1) (gNegC (gMulC x.1.2 x.2.2)) :=
    gPrimrec₂_addC.comp
      (gPrimrec₂_mulC.comp (Primrec.fst.comp Primrec.fst) (Primrec.fst.comp Primrec.snd))
      (gPrimrec_negC.comp
        (gPrimrec₂_mulC.comp (Primrec.snd.comp Primrec.fst) (Primrec.snd.comp Primrec.snd)))
  have h2 : Primrec fun x : (ℕ × ℕ) × (ℕ × ℕ) ↦
      gAddC (gMulC x.1.1 x.2.2) (gMulC x.1.2 x.2.1) :=
    gPrimrec₂_addC.comp
      (gPrimrec₂_mulC.comp (Primrec.fst.comp Primrec.fst) (Primrec.snd.comp Primrec.snd))
      (gPrimrec₂_mulC.comp (Primrec.snd.comp Primrec.fst) (Primrec.fst.comp Primrec.snd))
  exact (h1.pair h2).to₂

lemma gPrimrec₂_cpxPowC : Primrec₂ gCpxPowC := by
  have hrec : Primrec₂ fun (p : ℕ × ℕ) (e : ℕ) ↦
      e.rec (motive := fun _ ↦ ℕ × ℕ) (gOneC, gZeroC) (fun _ ih ↦ gCpxMulC ih p) :=
    Primrec.nat_rec (Primrec.const (gOneC, gZeroC))
      (gPrimrec₂_cpxMulC.comp (Primrec.snd.comp Primrec.snd) Primrec.fst).to₂
  refine hrec.of_eq fun p e ↦ ?_
  induction e with
  | zero => rfl
  | succ e ih => simp [gCpxPowC, ← ih]

lemma gPrimrec_monomialCpxC :
    Primrec fun x : (ℕ × ℕ) × List ℕ ↦ gMonomialCpxC x.1.1 x.1.2 x.2 := by
  let step : ((ℕ × ℕ) × List ℕ) → ((ℕ × (ℕ × ℕ)) × ℕ) → ℕ × (ℕ × ℕ) :=
    fun x se ↦
      (se.1.1 + 1,
       gCpxMulC se.1.2
         (if se.1.1 < x.1.1 then
            gCpxPowC (gVarC (x.1.2 + 2 * se.1.1), gVarC (x.1.2 + 2 * se.1.1 + 1)) se.2
          else (gOneC, gZeroC)))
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
  have hpow := gPrimrec₂_cpxPowC.comp
    ((gPrimrec_varC.comp hidx0).pair (gPrimrec_varC.comp (Primrec.succ.comp hidx0))) he
  have hite := Primrec.ite (Primrec.nat_lt.comp hj hn) hpow (Primrec.const (gOneC, gZeroC))
  have hstep : Primrec₂ step :=
    ((Primrec.succ.comp hj).pair (gPrimrec₂_cpxMulC.comp hacc hite)).to₂
  exact Primrec.snd.comp
    (Primrec.list_foldl Primrec.snd (Primrec.const (0, (gOneC, gZeroC))) hstep)

lemma gPrimrec_coeffTerms :
    Primrec fun c : QICoeff ↦
      (gMulC (gPosNatC c.1.2) (gPosNatC c.2.2),
       (gMulC (gIntC c.1.1) (gPosNatC c.2.2), gMulC (gIntC c.2.1) (gPosNatC c.1.2))) := by
  have ha : Primrec fun c : QICoeff ↦ c.1.1 := Primrec.fst.comp Primrec.fst
  have hda : Primrec fun c : QICoeff ↦ c.1.2 := Primrec.snd.comp Primrec.fst
  have hb : Primrec fun c : QICoeff ↦ c.2.1 := Primrec.fst.comp Primrec.snd
  have hdb : Primrec fun c : QICoeff ↦ c.2.2 := Primrec.snd.comp Primrec.snd
  have hdab := gPrimrec₂_mulC.comp (gPrimrec_posNatC.comp hda) (gPrimrec_posNatC.comp hdb)
  have hcre := gPrimrec₂_mulC.comp (gPrimrec_intC.comp ha) (gPrimrec_posNatC.comp hdb)
  have hcim := gPrimrec₂_mulC.comp (gPrimrec_intC.comp hb) (gPrimrec_posNatC.comp hda)
  exact hdab.pair (hcre.pair hcim)

lemma gPrimrec_polyClearedStep :
    Primrec fun u : (ℕ × ℕ) × (((ℕ × ℕ) × ℕ) × QIMonomial) ↦
      let dab := gMulC (gPosNatC u.2.2.2.1.2) (gPosNatC u.2.2.2.2.2)
      let cre := gMulC (gIntC u.2.2.2.1.1) (gPosNatC u.2.2.2.2.2)
      let cim := gMulC (gIntC u.2.2.2.2.1) (gPosNatC u.2.2.2.1.2)
      let mon := gMonomialCpxC u.1.1 u.1.2 u.2.2.1
      let cm := gCpxMulC (cre, cim) mon
      ((gAddC (gMulC dab u.2.1.1.1) (gMulC u.2.1.2 cm.1),
        gAddC (gMulC dab u.2.1.1.2) (gMulC u.2.1.2 cm.2)),
       gMulC dab u.2.1.2) := by
  let U := (ℕ × ℕ) × (((ℕ × ℕ) × ℕ) × QIMonomial)
  have hu1 : Primrec fun u : U ↦ u.1 := Primrec.fst
  have hm : Primrec fun u : U ↦ u.2.2 := Primrec.snd.comp Primrec.snd
  have hacc : Primrec fun u : U ↦ u.2.1 := Primrec.fst.comp Primrec.snd
  have hct := gPrimrec_coeffTerms.comp (Primrec.snd.comp hm)
  have hdab := Primrec.fst.comp hct
  have hmon := gPrimrec_monomialCpxC.comp (hu1.pair (Primrec.fst.comp hm))
  have hcm := gPrimrec₂_cpxMulC.comp (Primrec.snd.comp hct) hmon
  have hdenAcc := Primrec.snd.comp hacc
  have hreNew := gPrimrec₂_addC.comp
    (gPrimrec₂_mulC.comp hdab (Primrec.fst.comp (Primrec.fst.comp hacc)))
    (gPrimrec₂_mulC.comp hdenAcc (Primrec.fst.comp hcm))
  have himNew := gPrimrec₂_addC.comp
    (gPrimrec₂_mulC.comp hdab (Primrec.snd.comp (Primrec.fst.comp hacc)))
    (gPrimrec₂_mulC.comp hdenAcc (Primrec.snd.comp hcm))
  exact (hreNew.pair himNew).pair (gPrimrec₂_mulC.comp hdab hdenAcc)

lemma gPrimrec_polyClearedC :
    Primrec fun x : (ℕ × ℕ) × QIPoly ↦ gPolyClearedC x.1.1 x.1.2 x.2 := by
  have hstep : Primrec₂ fun (x : (ℕ × ℕ) × QIPoly) (am : ((ℕ × ℕ) × ℕ) × QIMonomial) ↦
      let dab := gMulC (gPosNatC am.2.2.1.2) (gPosNatC am.2.2.2.2)
      let cre := gMulC (gIntC am.2.2.1.1) (gPosNatC am.2.2.2.2)
      let cim := gMulC (gIntC am.2.2.2.1) (gPosNatC am.2.2.1.2)
      let mon := gMonomialCpxC x.1.1 x.1.2 am.2.1
      let cm := gCpxMulC (cre, cim) mon
      ((gAddC (gMulC dab am.1.1.1) (gMulC am.1.2 cm.1),
        gAddC (gMulC dab am.1.1.2) (gMulC am.1.2 cm.2)),
       gMulC dab am.1.2) :=
    (gPrimrec_polyClearedStep.comp ((Primrec.fst.comp Primrec.fst).pair Primrec.snd)).to₂
  exact (Primrec.list_foldl Primrec.snd (Primrec.const ((gZeroC, gZeroC), gOneC)) hstep).of_eq
    fun _ ↦ rfl

lemma gPrimrec_varietyFormulaC :
    Primrec fun x : (ℕ × ℕ) × List QIPoly ↦ gVarietyFormulaC x.1.1 x.1.2 x.2 := by
  have hzero : Primrec fun x : (ℕ × ℕ) × QIPoly ↦
      let cl := gPolyClearedC x.1.1 x.1.2 x.2
      andCode (equalCode cl.1.1 gZeroC) (equalCode cl.1.2 gZeroC) := by
    have heq1 := primrec₂_equalCode.comp
      (Primrec.fst.comp (Primrec.fst.comp gPrimrec_polyClearedC)) (Primrec.const gZeroC)
    have heq2 := primrec₂_equalCode.comp
      (Primrec.snd.comp (Primrec.fst.comp gPrimrec_polyClearedC)) (Primrec.const gZeroC)
    exact primrec₂_andCode.comp heq1 heq2
  have hstep : Primrec₂ fun (x : (ℕ × ℕ) × List QIPoly) (φp : ℕ × QIPoly) ↦
      let cl := gPolyClearedC x.1.1 x.1.2 φp.2
      andCode φp.1 (andCode (equalCode cl.1.1 gZeroC) (equalCode cl.1.2 gZeroC)) :=
    (primrec₂_andCode.comp (Primrec.fst.comp Primrec.snd)
      (hzero.comp ((Primrec.fst.comp Primrec.fst).pair (Primrec.snd.comp Primrec.snd)))).to₂
  exact (Primrec.list_foldl Primrec.snd (Primrec.const topCode) hstep).of_eq fun _ ↦ rfl

lemma gPrimrec₂_unitTorusFormulaC : Primrec₂ gUnitTorusFormulaC := by
  have hrec : Primrec₂ fun (off m : ℕ) ↦
      m.rec (motive := fun _ ↦ ℕ) topCode
        (fun i ih ↦
          let vx := gVarC (off + 2 * i)
          let vy := gVarC (off + 2 * i + 1)
          andCode ih (equalCode (gAddC (gMulC vx vx) (gMulC vy vy)) gOneC)) := by
    have hidx := Primrec.nat_add.comp (α := ℕ × (ℕ × ℕ)) Primrec.fst
      (Primrec.nat_mul.comp (Primrec.const 2) (Primrec.fst.comp Primrec.snd))
    have hvx := gPrimrec_varC.comp hidx
    have hvy := gPrimrec_varC.comp (Primrec.succ.comp hidx)
    have hsq := gPrimrec₂_addC.comp (gPrimrec₂_mulC.comp hvx hvx) (gPrimrec₂_mulC.comp hvy hvy)
    exact Primrec.nat_rec (Primrec.const topCode)
      (primrec₂_andCode.comp (Primrec.snd.comp Primrec.snd)
        (primrec₂_equalCode.comp hsq (Primrec.const gOneC))).to₂
  refine hrec.of_eq fun off m ↦ ?_
  induction m with
  | zero => rfl
  | succ m ih => simp [gUnitTorusFormulaC, ← ih]

lemma gPrimrec₂_iterExC : Primrec₂ gIterExC := by
  have haux : ∀ m c, gIterExC m c = exCode^[m] c := fun m ↦ by
    induction m with
    | zero => intro _; rfl
    | succ m ih => intro c; rw [gIterExC, ih, Function.iterate_succ_apply]
  have hiter : Primrec₂ fun (m c : ℕ) ↦ exCode^[m] c :=
    (Primrec.nat_iterate Primrec.fst Primrec.snd (primrec_exCode.comp Primrec.snd).to₂).to₂
  exact hiter.of_eq fun m c ↦ (haux m c).symm

lemma gPrimrec₂_iterAllC : Primrec₂ gIterAllC := by
  have haux : ∀ m c, gIterAllC m c = allCode^[m] c := fun m ↦ by
    induction m with
    | zero => intro _; rfl
    | succ m ih => intro c; rw [gIterAllC, ih, Function.iterate_succ_apply]
  have hiter : Primrec₂ fun (m c : ℕ) ↦ allCode^[m] c :=
    (Primrec.nat_iterate Primrec.fst Primrec.snd (primrec_allCode.comp Primrec.snd).to₂).to₂
  exact hiter.of_eq fun m c ↦ (haux m c).symm

/-! #### Box Constructors and General Witness Sentence Encodings -/

/-- `expsBox` is primitive recursive in `(v, D)`. -/
theorem primrec₂_expsBox : Primrec₂ expsBox := by
  have hrec : Primrec₂ fun (D v : ℕ) ↦
      v.rec (motive := fun _ ↦ List (List ℕ)) [ [] ]
        (fun _ ih ↦ (List.range (D + 1)).flatMap fun d ↦ ih.map fun tl ↦ d :: tl) := by
    have hstep : Primrec fun u : ℕ × (ℕ × List (List ℕ)) ↦
        (List.range (u.1 + 1)).flatMap fun d ↦ u.2.2.map fun tl ↦ d :: tl :=
      Primrec.list_flatMap (Primrec.list_range.comp (Primrec.succ.comp Primrec.fst))
        (Primrec.list_map (Primrec.snd.comp (Primrec.snd.comp Primrec.fst))
          (Primrec.list_cons.comp (Primrec.snd.comp Primrec.fst) Primrec.snd).to₂).to₂
    exact Primrec.nat_rec (Primrec.const [ [] ]) hstep.to₂
  refine (hrec.comp Primrec.snd Primrec.fst).to₂.of_eq fun v D ↦ ?_
  induction v with
  | zero => exact (expsBox_zero D).symm
  | succ v ih => simp [expsBox_succ, ← ih]

/-- `expsBoxTU` is primitive recursive in `(d, D, m)`. -/
theorem primrec_expsBoxTU :
    Primrec fun x : ℕ × ℕ × ℕ ↦ expsBoxTU x.1 x.2.1 x.2.2 := by
  have hfn : Primrec fun x : ℕ × ℕ × ℕ ↦
      (expsBox x.1 x.2.1).flatMap fun t ↦ (List.range (x.2.2 + 1)).map fun k ↦ t ++ [k] :=
    Primrec.list_flatMap
      (primrec₂_expsBox.comp Primrec.fst (Primrec.fst.comp Primrec.snd))
      (Primrec.list_map (Primrec.list_range.comp (Primrec.succ.comp (Primrec.snd.comp
        (Primrec.snd.comp Primrec.fst))))
        (Primrec.list_concat.comp (Primrec.snd.comp Primrec.fst) Primrec.snd).to₂).to₂
  exact hfn.of_eq fun x ↦ (expsBoxTU_def x.1 x.2.1 x.2.2).symm

lemma primrec₂_replicateNat :
    Primrec₂ (List.replicate : ℕ → ℕ → List ℕ) := by
  have hrec : Primrec₂ fun (a n : ℕ) ↦
      n.rec (motive := fun _ ↦ List ℕ) ([] : List ℕ) (fun _ ih ↦ a :: ih) :=
    Primrec.nat_rec (Primrec.const [])
      (Primrec.list_cons.comp Primrec.fst (Primrec.snd.comp Primrec.snd)).to₂
  refine (hrec.comp Primrec.snd Primrec.fst).to₂.of_eq fun n a ↦ ?_
  induction n with
  | zero => rfl
  | succ n ih => simp [List.replicate_succ, ← ih]

/-- Gödel code pair for evaluating a parameterized complex polynomial over `exps`. -/
def evalCpxPolyC (v coeffOffset varOffset : ℕ) (exps : List (List ℕ)) : ℕ × ℕ :=
  (exps.foldl
    (fun (st : ℕ × (ℕ × ℕ)) e ↦
      if st.1 < exps.length then
        let c := (gVarC (coeffOffset + 2 * st.1), gVarC (coeffOffset + 2 * st.1 + 1))
        let mon := gMonomialCpxC v varOffset e
        let cm := gCpxMulC c mon
        (st.1 + 1, (gAddC st.2.1 cm.1, gAddC st.2.2 cm.2))
      else (st.1 + 1, st.2))
    (0, (gZeroC, gZeroC))).2

lemma encode_evalCpxPolyTerm {k : ℕ} (v coeffOffset varOffset : ℕ)
    (exps : List (List ℕ)) (hc : coeffOffset + 2 * exps.length ≤ k)
    (hv : varOffset + 2 * v ≤ k) :
    let t := evalCpxPolyTerm v coeffOffset varOffset exps hc hv
    (encodeTerm t.1, encodeTerm t.2) = evalCpxPolyC v coeffOffset varOffset exps := by
  have haux : ∀ (l : List (List ℕ)) (idx : ℕ)
      (acc : lOring.Term (Empty ⊕ Fin k) × lOring.Term (Empty ⊕ Fin k)),
      let res := l.foldl
        (fun (st : ℕ × (lOring.Term (Empty ⊕ Fin k) × lOring.Term (Empty ⊕ Fin k))) e ↦
          if hst : st.1 < exps.length then
            let c : lOring.Term (Empty ⊕ Fin k) × lOring.Term (Empty ⊕ Fin k) :=
              (rVarTerm ⟨coeffOffset + 2 * st.1, by omega⟩,
               rVarTerm ⟨coeffOffset + 2 * st.1 + 1, by omega⟩)
            let mon := monomialCpxTerm v varOffset hv e
            let cm := cpxMulTerm c mon
            (st.1 + 1, (rAddTerm st.2.1 cm.1, rAddTerm st.2.2 cm.2))
          else (st.1 + 1, st.2))
        (idx, acc)
      (encodeTerm res.2.1, encodeTerm res.2.2) =
        (l.foldl
          (fun (st : ℕ × (ℕ × ℕ)) e ↦
            if st.1 < exps.length then
              let c := (gVarC (coeffOffset + 2 * st.1), gVarC (coeffOffset + 2 * st.1 + 1))
              let mon := gMonomialCpxC v varOffset e
              let cm := gCpxMulC c mon
              (st.1 + 1, (gAddC st.2.1 cm.1, gAddC st.2.2 cm.2))
            else (st.1 + 1, st.2))
          (idx, (encodeTerm acc.1, encodeTerm acc.2))).2 := by
    intro l
    induction l with
    | nil => intro _ _; rfl
    | cons e es ih =>
      intro idx acc
      simp only [List.foldl_cons]
      split_ifs with hst
      · rw [ih (idx + 1)]
        have hcm := gEncode_cpxMul
          (rVarTerm (k := k) ⟨coeffOffset + 2 * idx, by omega⟩,
           rVarTerm ⟨coeffOffset + 2 * idx + 1, by omega⟩)
          (monomialCpxTerm v varOffset hv e)
        have hc1 : encodeTerm (cpxMulTerm
            (rVarTerm (k := k) ⟨coeffOffset + 2 * idx, by omega⟩,
             rVarTerm ⟨coeffOffset + 2 * idx + 1, by omega⟩)
            (monomialCpxTerm v varOffset hv e)).1 =
            (gCpxMulC (gVarC (coeffOffset + 2 * idx), gVarC (coeffOffset + 2 * idx + 1))
              (gMonomialCpxC v varOffset e)).1 := by
          simpa [gEncode_rVarTerm, gEncode_monomialCpx] using congrArg Prod.fst hcm
        have hc2 : encodeTerm (cpxMulTerm
            (rVarTerm (k := k) ⟨coeffOffset + 2 * idx, by omega⟩,
             rVarTerm ⟨coeffOffset + 2 * idx + 1, by omega⟩)
            (monomialCpxTerm v varOffset hv e)).2 =
            (gCpxMulC (gVarC (coeffOffset + 2 * idx), gVarC (coeffOffset + 2 * idx + 1))
              (gMonomialCpxC v varOffset e)).2 := by
          simpa [gEncode_rVarTerm, gEncode_monomialCpx] using congrArg Prod.snd hcm
        simp only [gEncode_rAddTerm, hc1, hc2]
      · exact ih (idx + 1) acc
  simpa [evalCpxPolyTerm_def, evalCpxPolyC, gEncode_rZeroTerm] using
    haux exps 0 (rZeroTerm, rZeroTerm)

private lemma primrec_coeffIdxPair {U S : Type*} [Primcodable U] [Primcodable S]
    {fco : U → ℕ} {fidx : S → ℕ} (hfco : Primrec fco) (hfidx : Primrec fidx) :
    Primrec fun p : U × (S × List ℕ) ↦ fco p.1 + 2 * fidx p.2.1 :=
  Primrec.nat_add.comp (hfco.comp Primrec.fst)
    (Primrec.nat_mul.comp (Primrec.const 2) (hfidx.comp (Primrec.fst.comp Primrec.snd)))

private lemma primrec_foldIdx {U A B : Type*} [Primcodable U] [Primcodable A] [Primcodable B] :
    Primrec fun p : U × ((ℕ × A) × B) ↦ p.2.1.1 :=
  Primrec.fst.comp (Primrec.fst.comp Primrec.snd)

private lemma primrec_foldAcc {U A B C : Type*}
    [Primcodable U] [Primcodable A] [Primcodable B] [Primcodable C] :
    Primrec fun p : U × ((A × B) × C) ↦ p.2.1.2 :=
  Primrec.snd.comp (Primrec.fst.comp Primrec.snd)

private lemma primrec_foldElem {U S C : Type*} [Primcodable U] [Primcodable S] [Primcodable C] :
    Primrec fun p : U × (S × C) ↦ p.2.2 :=
  Primrec.snd.comp Primrec.snd

lemma primrec_evalCpxPolyC :
    Primrec fun x : (ℕ × ℕ × ℕ) × List (List ℕ) ↦ evalCpxPolyC x.1.1 x.1.2.1 x.1.2.2 x.2 := by
  let U := (ℕ × ℕ × ℕ) × List (List ℕ)
  let S := ℕ × (ℕ × ℕ)
  have hstep : Primrec₂ fun (x : U) (se : S × List ℕ) ↦
      if se.1.1 < x.2.length then
        let c := (gVarC (x.1.2.1 + 2 * se.1.1), gVarC (x.1.2.1 + 2 * se.1.1 + 1))
        let mon := gMonomialCpxC x.1.1 x.1.2.2 se.2
        let cm := gCpxMulC c mon
        (se.1.1 + 1, (gAddC se.1.2.1 cm.1, gAddC se.1.2.2 cm.2))
      else (se.1.1 + 1, se.1.2) := by
    have hv := Primrec.fst.comp (α := U × (S × List ℕ)) (Primrec.fst.comp Primrec.fst)
    have hvo := Primrec.snd.comp (α := U × (S × List ℕ))
      (Primrec.snd.comp (Primrec.fst.comp Primrec.fst))
    have hcidx := primrec_coeffIdxPair
      (fco := fun x : U ↦ x.1.2.1) (fidx := fun s : S ↦ s.1)
      (Primrec.fst.comp (Primrec.snd.comp Primrec.fst)) Primrec.fst
    have hc := (gPrimrec_varC.comp hcidx).pair (gPrimrec_varC.comp (Primrec.succ.comp hcidx))
    have hmon := gPrimrec_monomialCpxC.comp
      ((hv.pair hvo).pair (primrec_foldElem (U := U) (S := S) (C := List ℕ)))
    have hcm := gPrimrec₂_cpxMulC.comp hc hmon
    have hacc : Primrec fun p : U × (S × List ℕ) ↦ p.2.1.2 := primrec_foldAcc
    have hidx : Primrec fun p : U × (S × List ℕ) ↦ p.2.1.1 := primrec_foldIdx
    have hthen := (Primrec.succ.comp hidx).pair
      ((gPrimrec₂_addC.comp (Primrec.fst.comp hacc) (Primrec.fst.comp hcm)).pair
        (gPrimrec₂_addC.comp (Primrec.snd.comp hacc) (Primrec.snd.comp hcm)))
    have helse := (Primrec.succ.comp hidx).pair hacc
    exact (Primrec.ite
      (Primrec.nat_lt.comp hidx (Primrec.list_length.comp (Primrec.snd.comp Primrec.fst)))
      hthen helse).to₂
  exact Primrec.snd.comp
    (Primrec.list_foldl Primrec.snd (Primrec.const (0, (gZeroC, gZeroC))) hstep)

/-- Gödel code pair for the leading-degree coefficient polynomial in the `d`-th variable. -/
def evalLeadC (d coeffOffset varOffset m : ℕ) (exps : List (List ℕ)) : ℕ × ℕ :=
  (exps.foldl
    (fun (st : ℕ × (ℕ × ℕ)) e ↦
      if st.1 < exps.length then
        if e.getD d 0 = m then
          let c := (gVarC (coeffOffset + 2 * st.1), gVarC (coeffOffset + 2 * st.1 + 1))
          let mon := gMonomialCpxC d varOffset (e.take d)
          let cm := gCpxMulC c mon
          (st.1 + 1, (gAddC st.2.1 cm.1, gAddC st.2.2 cm.2))
        else (st.1 + 1, st.2)
      else (st.1 + 1, st.2))
    (0, (gZeroC, gZeroC))).2

lemma encode_evalLeadTerm {k : ℕ} (d coeffOffset varOffset m : ℕ)
    (exps : List (List ℕ)) (hc : coeffOffset + 2 * exps.length ≤ k)
    (hv : varOffset + 2 * d ≤ k) :
    let t := evalLeadTerm d coeffOffset varOffset m exps hc hv
    (encodeTerm t.1, encodeTerm t.2) = evalLeadC d coeffOffset varOffset m exps := by
  have haux : ∀ (l : List (List ℕ)) (idx : ℕ)
      (acc : lOring.Term (Empty ⊕ Fin k) × lOring.Term (Empty ⊕ Fin k)),
      let res := l.foldl
        (fun (st : ℕ × (lOring.Term (Empty ⊕ Fin k) × lOring.Term (Empty ⊕ Fin k))) e ↦
          if hst : st.1 < exps.length then
            if e.getD d 0 = m then
              let c : lOring.Term (Empty ⊕ Fin k) × lOring.Term (Empty ⊕ Fin k) :=
                (rVarTerm ⟨coeffOffset + 2 * st.1, by omega⟩,
                 rVarTerm ⟨coeffOffset + 2 * st.1 + 1, by omega⟩)
              let mon := monomialCpxTerm d varOffset hv (e.take d)
              let cm := cpxMulTerm c mon
              (st.1 + 1, (rAddTerm st.2.1 cm.1, rAddTerm st.2.2 cm.2))
            else (st.1 + 1, st.2)
          else (st.1 + 1, st.2))
        (idx, acc)
      (encodeTerm res.2.1, encodeTerm res.2.2) =
        (l.foldl
          (fun (st : ℕ × (ℕ × ℕ)) e ↦
            if st.1 < exps.length then
              if e.getD d 0 = m then
                let c := (gVarC (coeffOffset + 2 * st.1), gVarC (coeffOffset + 2 * st.1 + 1))
                let mon := gMonomialCpxC d varOffset (e.take d)
                let cm := gCpxMulC c mon
                (st.1 + 1, (gAddC st.2.1 cm.1, gAddC st.2.2 cm.2))
              else (st.1 + 1, st.2)
            else (st.1 + 1, st.2))
          (idx, (encodeTerm acc.1, encodeTerm acc.2))).2 := by
    intro l
    induction l with
    | nil => intro _ _; rfl
    | cons e es ih =>
      intro idx acc
      simp only [List.foldl_cons]
      split_ifs with hst hm
      · rw [ih (idx + 1)]
        have hcm := gEncode_cpxMul
          (rVarTerm (k := k) ⟨coeffOffset + 2 * idx, by omega⟩,
           rVarTerm ⟨coeffOffset + 2 * idx + 1, by omega⟩)
          (monomialCpxTerm d varOffset hv (e.take d))
        have hc1 : encodeTerm (cpxMulTerm
            (rVarTerm (k := k) ⟨coeffOffset + 2 * idx, by omega⟩,
             rVarTerm ⟨coeffOffset + 2 * idx + 1, by omega⟩)
            (monomialCpxTerm d varOffset hv (e.take d))).1 =
            (gCpxMulC (gVarC (coeffOffset + 2 * idx), gVarC (coeffOffset + 2 * idx + 1))
              (gMonomialCpxC d varOffset (e.take d))).1 := by
          simpa [gEncode_rVarTerm, gEncode_monomialCpx] using congrArg Prod.fst hcm
        have hc2 : encodeTerm (cpxMulTerm
            (rVarTerm (k := k) ⟨coeffOffset + 2 * idx, by omega⟩,
             rVarTerm ⟨coeffOffset + 2 * idx + 1, by omega⟩)
            (monomialCpxTerm d varOffset hv (e.take d))).2 =
            (gCpxMulC (gVarC (coeffOffset + 2 * idx), gVarC (coeffOffset + 2 * idx + 1))
              (gMonomialCpxC d varOffset (e.take d))).2 := by
          simpa [gEncode_rVarTerm, gEncode_monomialCpx] using congrArg Prod.snd hcm
        simp only [gEncode_rAddTerm, hc1, hc2]
      · exact ih (idx + 1) acc
      · exact ih (idx + 1) acc
  simpa [evalLeadTerm_def, evalLeadC, gEncode_rZeroTerm] using
    haux exps 0 (rZeroTerm, rZeroTerm)

lemma primrec_evalLeadC :
    Primrec fun x : (ℕ × ℕ × ℕ × ℕ) × List (List ℕ) ↦
      evalLeadC x.1.1 x.1.2.1 x.1.2.2.1 x.1.2.2.2 x.2 := by
  let U := (ℕ × ℕ × ℕ × ℕ) × List (List ℕ)
  let S := ℕ × (ℕ × ℕ)
  have hstep : Primrec₂ fun (x : U) (se : S × List ℕ) ↦
      if se.1.1 < x.2.length then
        if se.2.getD x.1.1 0 = x.1.2.2.2 then
          let c := (gVarC (x.1.2.1 + 2 * se.1.1), gVarC (x.1.2.1 + 2 * se.1.1 + 1))
          let mon := gMonomialCpxC x.1.1 x.1.2.2.1 (se.2.take x.1.1)
          let cm := gCpxMulC c mon
          (se.1.1 + 1, (gAddC se.1.2.1 cm.1, gAddC se.1.2.2 cm.2))
        else (se.1.1 + 1, se.1.2)
      else (se.1.1 + 1, se.1.2) := by
    have hd := Primrec.fst.comp (α := U × (S × List ℕ)) (Primrec.fst.comp Primrec.fst)
    have hvo := Primrec.fst.comp (α := U × (S × List ℕ))
      (Primrec.snd.comp (Primrec.snd.comp (Primrec.fst.comp Primrec.fst)))
    have hm := Primrec.snd.comp (α := U × (S × List ℕ))
      (Primrec.snd.comp (Primrec.snd.comp (Primrec.fst.comp Primrec.fst)))
    have hexps := Primrec.snd.comp (α := U × (S × List ℕ)) Primrec.fst
    have hidx : Primrec fun p : U × (S × List ℕ) ↦ p.2.1.1 := primrec_foldIdx
    have hacc : Primrec fun p : U × (S × List ℕ) ↦ p.2.1.2 := primrec_foldAcc
    have he : Primrec fun p : U × (S × List ℕ) ↦ p.2.2 := primrec_foldElem
    have hcidx := primrec_coeffIdxPair
      (fco := fun x : U ↦ x.1.2.1) (fidx := fun s : S ↦ s.1)
      (Primrec.fst.comp (Primrec.snd.comp Primrec.fst)) Primrec.fst
    have hc := (gPrimrec_varC.comp hcidx).pair (gPrimrec_varC.comp (Primrec.succ.comp hcidx))
    have htake := Primrec.list_take.comp hd he
    have hmon := gPrimrec_monomialCpxC.comp ((hd.pair hvo).pair htake)
    have hcm := gPrimrec₂_cpxMulC.comp hc hmon
    have hthen1 := (Primrec.succ.comp hidx).pair
      ((gPrimrec₂_addC.comp (Primrec.fst.comp hacc) (Primrec.fst.comp hcm)).pair
        (gPrimrec₂_addC.comp (Primrec.snd.comp hacc) (Primrec.snd.comp hcm)))
    have helse := (Primrec.succ.comp hidx).pair hacc
    have hgetD := (Primrec.list_getD (0 : ℕ)).comp he hd
    have hinner := Primrec.ite (Primrec.eq.comp hgetD hm) hthen1 helse
    exact (Primrec.ite (Primrec.nat_lt.comp hidx (Primrec.list_length.comp hexps))
      hinner helse).to₂
  exact Primrec.snd.comp
    (Primrec.list_foldl Primrec.snd (Primrec.const (0, (gZeroC, gZeroC))) hstep)

/-- Gödel code asserting all non-constant complex coefficients vanish. -/
def isConstCpxPolyC (v coeffOffset : ℕ) (exps : List (List ℕ)) : ℕ :=
  (exps.foldl
    (fun (st : ℕ × ℕ) e ↦
      if st.1 < exps.length then
        if e = List.replicate v 0 then (st.1 + 1, st.2)
        else
          let cz :=
            andCode (equalCode (gVarC (coeffOffset + 2 * st.1)) gZeroC)
              (equalCode (gVarC (coeffOffset + 2 * st.1 + 1)) gZeroC)
          (st.1 + 1, andCode st.2 cz)
      else (st.1 + 1, st.2))
    (0, topCode)).2

lemma encode_isConstCpxPolyFormula {k : ℕ} (v coeffOffset : ℕ)
    (exps : List (List ℕ)) (hc : coeffOffset + 2 * exps.length ≤ k) :
    encodeBoundedFormula (isConstCpxPolyFormula v coeffOffset exps hc) =
      isConstCpxPolyC v coeffOffset exps := by
  have haux : ∀ (l : List (List ℕ)) (idx : ℕ) (φ : lOring.BoundedFormula Empty k),
      encodeBoundedFormula (l.foldl
        (fun (st : ℕ × lOring.BoundedFormula Empty k) e ↦
          if hst : st.1 < exps.length then
            if e = List.replicate v 0 then (st.1 + 1, st.2)
            else
              let cz :=
                (rVarTerm ⟨coeffOffset + 2 * st.1, by omega⟩ =' rZeroTerm) ⊓
                (rVarTerm ⟨coeffOffset + 2 * st.1 + 1, by omega⟩ =' rZeroTerm)
              (st.1 + 1, st.2 ⊓ cz)
          else (st.1 + 1, st.2))
        (idx, φ)).2 =
        (l.foldl
          (fun (st : ℕ × ℕ) e ↦
            if st.1 < exps.length then
              if e = List.replicate v 0 then (st.1 + 1, st.2)
              else
                let cz :=
                  andCode (equalCode (gVarC (coeffOffset + 2 * st.1)) gZeroC)
                    (equalCode (gVarC (coeffOffset + 2 * st.1 + 1)) gZeroC)
                (st.1 + 1, andCode st.2 cz)
            else (st.1 + 1, st.2))
          (idx, encodeBoundedFormula φ)).2 := by
    intro l
    induction l with
    | nil => intro _ _; rfl
    | cons e es ih =>
      intro idx φ
      simp only [List.foldl_cons]
      split_ifs with hst he
      · exact ih (idx + 1) φ
      · rw [ih (idx + 1)]
        simp [encodeBoundedFormula_inf, encodeBoundedFormula_bdEqual,
          gEncode_rVarTerm, gEncode_rZeroTerm]
      · exact ih (idx + 1) φ
  simpa [isConstCpxPolyFormula_def, isConstCpxPolyC, encodeBoundedFormula_top] using haux exps 0 ⊤

lemma primrec_isConstCpxPolyC :
    Primrec fun x : (ℕ × ℕ) × List (List ℕ) ↦ isConstCpxPolyC x.1.1 x.1.2 x.2 := by
  let U := (ℕ × ℕ) × List (List ℕ)
  let S := ℕ × ℕ
  have hstep : Primrec₂ fun (x : U) (se : S × List ℕ) ↦
      if se.1.1 < x.2.length then
        if se.2 = List.replicate x.1.1 0 then (se.1.1 + 1, se.1.2)
        else
          let cz :=
            andCode (equalCode (gVarC (x.1.2 + 2 * se.1.1)) gZeroC)
              (equalCode (gVarC (x.1.2 + 2 * se.1.1 + 1)) gZeroC)
          (se.1.1 + 1, andCode se.1.2 cz)
      else (se.1.1 + 1, se.1.2) := by
    have hv := Primrec.fst.comp (α := U × (S × List ℕ)) (Primrec.fst.comp Primrec.fst)
    have hexps := Primrec.snd.comp (α := U × (S × List ℕ)) Primrec.fst
    have hidx : Primrec fun p : U × (S × List ℕ) ↦ p.2.1.1 := primrec_foldIdx
    have hacc : Primrec fun p : U × (S × List ℕ) ↦ p.2.1.2 := primrec_foldAcc
    have he : Primrec fun p : U × (S × List ℕ) ↦ p.2.2 := primrec_foldElem
    have hcidx := primrec_coeffIdxPair
      (fco := fun x : U ↦ x.1.2) (fidx := fun s : S ↦ s.1)
      (Primrec.snd.comp Primrec.fst) Primrec.fst
    have hcz := primrec₂_andCode.comp
      (primrec₂_equalCode.comp (gPrimrec_varC.comp hcidx) (Primrec.const gZeroC))
      (primrec₂_equalCode.comp (gPrimrec_varC.comp (Primrec.succ.comp hcidx))
        (Primrec.const gZeroC))
    have helse := (Primrec.succ.comp hidx).pair hacc
    have hrep := primrec₂_replicateNat.comp hv (Primrec.const 0)
    have hinner := Primrec.ite (Primrec.eq.comp he hrep) helse
      ((Primrec.succ.comp hidx).pair (primrec₂_andCode.comp hacc hcz))
    exact (Primrec.ite (Primrec.nat_lt.comp hidx (Primrec.list_length.comp hexps))
      hinner helse).to₂
  exact Primrec.snd.comp (Primrec.list_foldl Primrec.snd (Primrec.const (0, topCode)) hstep)

/-- Gödel code asserting complex pair `p` equals zero. -/
def cpxZeroC (p : ℕ × ℕ) : ℕ :=
  andCode (equalCode p.1 gZeroC) (equalCode p.2 gZeroC)

/-- Gödel code asserting complex pairs `p` and `q` are equal. -/
def cpxEqC (p q : ℕ × ℕ) : ℕ :=
  andCode (equalCode p.1 q.1) (equalCode p.2 q.2)

lemma encode_cpxZeroFormula {k : ℕ}
    (p : lOring.Term (Empty ⊕ Fin k) × lOring.Term (Empty ⊕ Fin k)) :
    encodeBoundedFormula (cpxZeroFormula p) = cpxZeroC (encodeTerm p.1, encodeTerm p.2) := by
  simp [cpxZeroFormula_def, cpxZeroC, encodeBoundedFormula_inf, encodeBoundedFormula_bdEqual,
    gEncode_rZeroTerm]

lemma encode_cpxEqFormula {k : ℕ}
    (p q : lOring.Term (Empty ⊕ Fin k) × lOring.Term (Empty ⊕ Fin k)) :
    encodeBoundedFormula (cpxEqFormula p q) =
      cpxEqC (encodeTerm p.1, encodeTerm p.2) (encodeTerm q.1, encodeTerm q.2) := by
  simp [cpxEqFormula_def, cpxEqC, encodeBoundedFormula_inf, encodeBoundedFormula_bdEqual]

lemma primrec_cpxZeroC : Primrec cpxZeroC :=
  primrec₂_andCode.comp
    (primrec₂_equalCode.comp Primrec.fst (Primrec.const gZeroC))
    (primrec₂_equalCode.comp Primrec.snd (Primrec.const gZeroC))

lemma primrec₂_cpxEqC : Primrec₂ cpxEqC :=
  (primrec₂_andCode.comp
    (primrec₂_equalCode.comp (Primrec.fst.comp Primrec.fst) (Primrec.fst.comp Primrec.snd))
    (primrec₂_equalCode.comp (Primrec.snd.comp Primrec.fst) (Primrec.snd.comp Primrec.snd))).to₂


end GeneralGödelEncodings

end Papers.arxiv_2409_12867

end
