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
import Papers.arxiv_2409_12867.GeneralRCFEncodeBase
import Mathlib.Computability.Primrec.List

/-!
# Primitive-Recursive Gödel Encodings for General `RCF` Witnesses (`arXiv:2409.12867v1`, Prop. 3.3)

This module establishes exact Gödel-code recurrences and `Primrec` proofs for
`negWitnessSentence` and `posWitnessSentence` (from `GeneralRCFSentenceDefs.lean`), enabling the
unrestricted Tarski `RCF` dovetailing decision procedure in `Decidability.lean` under standard
Lean axioms.
-/

public section

namespace Papers.arxiv_2409_12867

open FirstOrder FirstOrder.Language FirstOrder.OrderedRing FirstOrder.Ring

section GeneralGödelEncodings

private def negWitnessSentenceC (n : ℕ) (P : List QIPoly) (exps : List (List ℕ)) : ℕ :=
  let m := exps.length
  let k₀ := 2 * m
  let qTerm := evalCpxPolyC n 0 k₀ exps
  let z_V := gVarietyFormulaC n k₀ P
  let z_T := gUnitTorusFormulaC k₀ n
  let van_on_torus := gIterAllC (2 * n) (impCode (andCode z_V z_T) (cpxZeroC qTerm))
  let nonvan_on_V := gIterExC (2 * n) (andCode z_V (negCode (cpxZeroC qTerm)))
  gIterExC k₀ (andCode van_on_torus nonvan_on_V)

private lemma encode_negWitnessSentence (n : ℕ) (P : List QIPoly) (exps : List (List ℕ)) :
    encodeSentence (negWitnessSentence n P exps) = negWitnessSentenceC n P exps := by
  rw [negWitnessSentence_def, negWitnessSentenceC]
  dsimp only []
  rw [gEncode_iterEx0, encodeBoundedFormula_inf, gEncode_iterAll, gEncode_iterEx,
    encodeBoundedFormula_imp, encodeBoundedFormula_inf, encodeBoundedFormula_inf,
    encodeBoundedFormula_not, encode_cpxZeroFormula,
    gEncode_varietyFormula, gEncode_unitTorusFormula]
  have hq := encode_evalCpxPolyTerm (k := 2 * exps.length + 2 * n) n 0 (2 * exps.length) exps
    (by omega) (by omega)
  dsimp only at hq
  rw [hq]

/-- Primitive recursiveness of
`encodeSentence (negWitnessSentence x.1.1 x.1.2 (expsBox x.1.1 x.2))`. -/
theorem primrec_encode_negWitnessSentence :
    Primrec fun x : (ℕ × List QIPoly) × ℕ ↦
      encodeSentence (negWitnessSentence x.1.1 x.1.2 (expsBox x.1.1 x.2)) := by
  have hbox : Primrec fun x : (ℕ × List QIPoly) × ℕ ↦ expsBox x.1.1 x.2 :=
    primrec₂_expsBox.comp (Primrec.fst.comp Primrec.fst) Primrec.snd
  have hn : Primrec fun x : (ℕ × List QIPoly) × ℕ ↦ x.1.1 := Primrec.fst.comp Primrec.fst
  have hP : Primrec fun x : (ℕ × List QIPoly) × ℕ ↦ x.1.2 := Primrec.snd.comp Primrec.fst
  have hk0 : Primrec fun x : (ℕ × List QIPoly) × ℕ ↦ 2 * (expsBox x.1.1 x.2).length :=
    Primrec.nat_mul.comp (Primrec.const 2) (Primrec.list_length.comp hbox)
  have h2n := Primrec.nat_mul.comp (Primrec.const 2) hn
  have hq := primrec_evalCpxPolyC.comp ((hn.pair ((Primrec.const 0).pair hk0)).pair hbox)
  have hzV := gPrimrec_varietyFormulaC.comp ((hn.pair hk0).pair hP)
  have hzT := gPrimrec₂_unitTorusFormulaC.comp hk0 hn
  have hvan := gPrimrec₂_iterAllC.comp h2n
    (primrec₂_impCode.comp (primrec₂_andCode.comp hzV hzT) (primrec_cpxZeroC.comp hq))
  have hnon := gPrimrec₂_iterExC.comp h2n
    (primrec₂_andCode.comp hzV (primrec_negCode.comp (primrec_cpxZeroC.comp hq)))
  have hfn := gPrimrec₂_iterExC.comp hk0 (primrec₂_andCode.comp hvan hnon)
  exact hfn.of_eq fun x ↦ (encode_negWitnessSentence x.1.1 x.1.2 (expsBox x.1.1 x.2)).symm

private lemma primrec₂_compVarCount : Primrec₂ compVarCount := by
  have hd : Primrec fun x : ℕ × (List ℕ × ℕ × ℕ) ↦ x.2.1.length :=
    Primrec.list_length.comp (Primrec.fst.comp Primrec.snd)
  have hD : Primrec fun x : ℕ × (List ℕ × ℕ × ℕ) ↦ x.2.2.1 :=
    Primrec.fst.comp (Primrec.snd.comp Primrec.snd)
  have hm : Primrec fun x : ℕ × (List ℕ × ℕ × ℕ) ↦ x.2.2.2 :=
    Primrec.snd.comp (Primrec.snd.comp Primrec.snd)
  have hlt := Primrec.list_length.comp (primrec₂_expsBox.comp hd hD)
  have hltu := Primrec.list_length.comp (primrec_expsBoxTU.comp (hd.pair (hD.pair hm)))
  have h1 := Primrec.nat_mul.comp (Primrec.const 2) hltu
  have h2 := Primrec.nat_mul.comp (Primrec.const 2) hlt
  have h3 := Primrec.nat_mul.comp (Primrec.nat_mul.comp (Primrec.const 2) Primrec.fst) hltu
  exact (Primrec.nat_add.comp (Primrec.nat_add.comp h1 h2) h3).to₂.of_eq fun n s ↦
    (compVarCount_def n s).symm

private lemma primrec₂_validCompSpecBool : Primrec₂ validCompSpecBool := by
  have hc_lt : Primrec₂ fun (n c : ℕ) ↦ decide (c < n) :=
    (Primrec.nat_lt.comp Primrec.snd Primrec.fst).decide.to₂
  have hall : Primrec fun x : ℕ × (List ℕ × ℕ × ℕ) ↦
      x.2.1.all (fun c ↦ decide (c < x.1)) :=
    Primrec.list_all (Primrec.fst.comp Primrec.snd)
      (hc_lt.comp (Primrec.fst.comp Primrec.fst) Primrec.snd).to₂
  have hnodupBool : Primrec fun l : List ℕ ↦ decide l.Nodup := by
    have hstep : Primrec₂ fun (_ : List ℕ) (q : ℕ × List ℕ × Bool) ↦
        q.2.2 && !(q.2.1.any fun b ↦ decide (q.1 = b)) := by
      have ha : Primrec fun p : List ℕ × (ℕ × List ℕ × Bool) ↦ p.2.1 :=
        Primrec.fst.comp Primrec.snd
      have hxs : Primrec fun p : List ℕ × (ℕ × List ℕ × Bool) ↦ p.2.2.1 :=
        Primrec.fst.comp (Primrec.snd.comp Primrec.snd)
      have hih : Primrec fun p : List ℕ × (ℕ × List ℕ × Bool) ↦ p.2.2.2 :=
        Primrec.snd.comp (Primrec.snd.comp Primrec.snd)
      have hany : Primrec fun p : List ℕ × (ℕ × List ℕ × Bool) ↦
          p.2.2.1.any fun b ↦ decide (p.2.1 = b) :=
        Primrec.list_any hxs
          ((Primrec.eq.comp (ha.comp Primrec.fst) Primrec.snd).decide).to₂
      exact (Primrec.and.comp hih (Primrec.not.comp hany)).to₂
    have hrec := Primrec.list_rec (Primrec.id (α := List ℕ)) (Primrec.const true) hstep
    refine hrec.of_eq fun l ↦ ?_
    induction l with
    | nil => rfl
    | cons a xs ih =>
      have hmem : (xs.any fun c ↦ decide (a = c)) = decide (a ∈ xs) := by
        apply Bool.eq_iff_iff.2
        simp only [List.any_eq_true, decide_eq_true_eq]
        exact ⟨fun ⟨c, hc, hac⟩ ↦ hac ▸ hc, fun ha ↦ ⟨a, ha, rfl⟩⟩
      refine Eq.trans (congrArg (· && !(xs.any fun c ↦ decide (a = c))) ih) ?_
      rw [hmem]
      apply Bool.eq_iff_iff.2
      simp only [Bool.and_eq_true, Bool.not_eq_true', decide_eq_true_eq, decide_eq_false_iff_not,
        List.nodup_cons]
      tauto
  have hnodup : Primrec fun x : ℕ × (List ℕ × ℕ × ℕ) ↦ decide x.2.1.Nodup :=
    hnodupBool.comp (Primrec.fst.comp Primrec.snd)
  have hm1 : Primrec fun x : ℕ × (List ℕ × ℕ × ℕ) ↦ decide (1 ≤ x.2.2.2) :=
    (Primrec.nat_le.comp (Primrec.const 1) (Primrec.snd.comp (Primrec.snd.comp Primrec.snd))).decide
  have hm2 : Primrec fun x : ℕ × (List ℕ × ℕ × ℕ) ↦ decide (x.2.2.2 ≤ x.2.2.1) :=
    (Primrec.nat_le.comp (Primrec.snd.comp (Primrec.snd.comp Primrec.snd))
      (Primrec.fst.comp (Primrec.snd.comp Primrec.snd))).decide
  exact ((Primrec.and.comp (Primrec.and.comp (Primrec.and.comp hnodup hall) hm1) hm2).to₂).of_eq
    fun n s ↦ by simp [validCompSpecBool_def]

private def sumSqRatDiffStepC (n d zOff hOff gBaseOff tuOff : ℕ)
    (expsT expsTU : List (List ℕ)) (acc j : ℕ) : ℕ :=
  if j < n then
    let zj := (gVarC (zOff + 2 * j), gVarC (zOff + 2 * j + 1))
    let hT := evalCpxPolyC d hOff tuOff expsT
    let gj := evalCpxPolyC (d + 1) (gBaseOff + 2 * j * expsTU.length) tuOff expsTU
    let hz_j := gCpxMulC hT zj
    let diffRe := gAddC hz_j.1 (gNegC gj.1)
    let diffIm := gAddC hz_j.2 (gNegC gj.2)
    gAddC acc (gAddC (gMulC diffRe diffRe) (gMulC diffIm diffIm))
  else acc

private def sumSqRatDiffC (n d zOff hOff gBaseOff tuOff : ℕ)
    (expsT expsTU : List (List ℕ)) : ℕ :=
  (List.range n).foldl (sumSqRatDiffStepC n d zOff hOff gBaseOff tuOff expsT expsTU) gZeroC

private lemma encode_sumSqRatDiffTerm {k : ℕ} (n d zOff hOff gBaseOff tuOff : ℕ)
    (expsT expsTU : List (List ℕ))
    (hz : zOff + 2 * n ≤ k) (hh : hOff + 2 * expsT.length ≤ k)
    (hg : gBaseOff + 2 * n * expsTU.length ≤ k) (htu : tuOff + 2 * (d + 1) ≤ k) :
    encodeTerm (sumSqRatDiffTerm (k := k) n d zOff hOff gBaseOff tuOff expsT expsTU hz hh hg htu) =
      sumSqRatDiffC n d zOff hOff gBaseOff tuOff expsT expsTU := by
  have haux : ∀ (l : List ℕ) (acc : lOring.Term (Empty ⊕ Fin k)),
      encodeTerm (l.foldl (fun acc j ↦
        if hj : j < n then
          let zj : lOring.Term (Empty ⊕ Fin k) × lOring.Term (Empty ⊕ Fin k) :=
            (rVarTerm ⟨zOff + 2 * j, by omega⟩, rVarTerm ⟨zOff + 2 * j + 1, by omega⟩)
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
        else acc) acc) =
      l.foldl (sumSqRatDiffStepC n d zOff hOff gBaseOff tuOff expsT expsTU) (encodeTerm acc) := by
    intro l
    induction l with
    | nil => intro _; rfl
    | cons j js ih =>
      intro acc
      simp only [List.foldl_cons]
      split_ifs with hj
      · rw [ih]
        congr 1
        unfold sumSqRatDiffStepC
        simp only [hj, ↓reduceIte]
        have hhT := encode_evalCpxPolyTerm (k := k) d hOff tuOff expsT hh (by omega)
        have hgj := encode_evalCpxPolyTerm (k := k) (d + 1) (gBaseOff + 2 * j * expsTU.length)
          tuOff expsTU (by
            have hmul : (2 * j + 2) * expsTU.length ≤ (2 * n) * expsTU.length :=
              Nat.mul_le_mul_right _ (by omega)
            nlinarith) htu
        dsimp only at hhT hgj
        have hz_c := gEncode_cpxMul
          (evalCpxPolyTerm (k := k) d hOff tuOff expsT hh (by omega))
          (rVarTerm ⟨zOff + 2 * j, by omega⟩, rVarTerm ⟨zOff + 2 * j + 1, by omega⟩)
        have h1 : encodeTerm (cpxMulTerm
            (evalCpxPolyTerm (k := k) d hOff tuOff expsT hh (by omega))
            (rVarTerm ⟨zOff + 2 * j, by omega⟩, rVarTerm ⟨zOff + 2 * j + 1, by omega⟩)).1 =
            (gCpxMulC (evalCpxPolyC d hOff tuOff expsT)
              (gVarC (zOff + 2 * j), gVarC (zOff + 2 * j + 1))).1 := by
          simpa [hhT, gEncode_rVarTerm] using congrArg Prod.fst hz_c
        have h2 : encodeTerm (cpxMulTerm
            (evalCpxPolyTerm (k := k) d hOff tuOff expsT hh (by omega))
            (rVarTerm ⟨zOff + 2 * j, by omega⟩, rVarTerm ⟨zOff + 2 * j + 1, by omega⟩)).2 =
            (gCpxMulC (evalCpxPolyC d hOff tuOff expsT)
              (gVarC (zOff + 2 * j), gVarC (zOff + 2 * j + 1))).2 := by
          simpa [hhT, gEncode_rVarTerm] using congrArg Prod.snd hz_c
        have hg1 : encodeTerm (evalCpxPolyTerm (k := k) (d + 1)
            (gBaseOff + 2 * j * expsTU.length) tuOff expsTU _ htu).1 =
            (evalCpxPolyC (d + 1) (gBaseOff + 2 * j * expsTU.length) tuOff expsTU).1 :=
          congrArg Prod.fst hgj
        have hg2 : encodeTerm (evalCpxPolyTerm (k := k) (d + 1)
            (gBaseOff + 2 * j * expsTU.length) tuOff expsTU _ htu).2 =
            (evalCpxPolyC (d + 1) (gBaseOff + 2 * j * expsTU.length) tuOff expsTU).2 :=
          congrArg Prod.snd hgj
        simp only [gEncode_rAddTerm, gEncode_rMulTerm, gEncode_rNegTerm, h1, h2, hg1, hg2]
      · rw [ih]
        congr 1
        unfold sumSqRatDiffStepC
        simp only [hj, ↓reduceIte]
  simpa [sumSqRatDiffTerm_def, sumSqRatDiffC, gEncode_rZeroTerm] using
    haux (List.range n) rZeroTerm

private lemma primrec₂_sumSqRatDiffStepC :
    Primrec₂ fun (x : (ℕ × ℕ × ℕ × ℕ × ℕ × ℕ) × (List (List ℕ) × List (List ℕ)))
        (aj : ℕ × ℕ) ↦
      sumSqRatDiffStepC x.1.1 x.1.2.1 x.1.2.2.1 x.1.2.2.2.1 x.1.2.2.2.2.1 x.1.2.2.2.2.2
        x.2.1 x.2.2 aj.1 aj.2 := by
  let U := (ℕ × ℕ × ℕ × ℕ × ℕ × ℕ) × (List (List ℕ) × List (List ℕ))
  have hn : Primrec fun p : U × (ℕ × ℕ) ↦ p.1.1.1 := Primrec.fst.comp (Primrec.fst.comp Primrec.fst)
  have hd : Primrec fun p : U × (ℕ × ℕ) ↦ p.1.1.2.1 :=
    Primrec.fst.comp (Primrec.snd.comp (Primrec.fst.comp Primrec.fst))
  have hz : Primrec fun p : U × (ℕ × ℕ) ↦ p.1.1.2.2.1 :=
    Primrec.fst.comp (Primrec.snd.comp (Primrec.snd.comp (Primrec.fst.comp Primrec.fst)))
  have hh : Primrec fun p : U × (ℕ × ℕ) ↦ p.1.1.2.2.2.1 :=
    Primrec.fst.comp (Primrec.snd.comp (Primrec.snd.comp
      (Primrec.snd.comp (Primrec.fst.comp Primrec.fst))))
  have hg : Primrec fun p : U × (ℕ × ℕ) ↦ p.1.1.2.2.2.2.1 :=
    Primrec.fst.comp (Primrec.snd.comp (Primrec.snd.comp (Primrec.snd.comp
      (Primrec.snd.comp (Primrec.fst.comp Primrec.fst)))))
  have htu : Primrec fun p : U × (ℕ × ℕ) ↦ p.1.1.2.2.2.2.2 :=
    Primrec.snd.comp (Primrec.snd.comp (Primrec.snd.comp (Primrec.snd.comp
      (Primrec.snd.comp (Primrec.fst.comp Primrec.fst)))))
  have heT : Primrec fun p : U × (ℕ × ℕ) ↦ p.1.2.1 :=
    Primrec.fst.comp (Primrec.snd.comp Primrec.fst)
  have heTU : Primrec fun p : U × (ℕ × ℕ) ↦ p.1.2.2 :=
    Primrec.snd.comp (Primrec.snd.comp Primrec.fst)
  have hacc : Primrec fun p : U × (ℕ × ℕ) ↦ p.2.1 := Primrec.fst.comp Primrec.snd
  have hj : Primrec fun p : U × (ℕ × ℕ) ↦ p.2.2 := Primrec.snd.comp Primrec.snd
  have hzidx := Primrec.nat_add.comp hz (Primrec.nat_mul.comp (Primrec.const 2) hj)
  have hzj := (gPrimrec_varC.comp hzidx).pair (gPrimrec_varC.comp (Primrec.succ.comp hzidx))
  have hhT := primrec_evalCpxPolyC.comp ((hd.pair (hh.pair htu)).pair heT)
  have hgOff := Primrec.nat_add.comp hg
    (Primrec.nat_mul.comp (Primrec.nat_mul.comp (Primrec.const 2) hj)
      (Primrec.list_length.comp heTU))
  have hgj := primrec_evalCpxPolyC.comp (((Primrec.succ.comp hd).pair (hgOff.pair htu)).pair heTU)
  have hhzj := gPrimrec₂_cpxMulC.comp hhT hzj
  have hdRe :=
    gPrimrec₂_addC.comp (Primrec.fst.comp hhzj) (gPrimrec_negC.comp (Primrec.fst.comp hgj))
  have hdIm :=
    gPrimrec₂_addC.comp (Primrec.snd.comp hhzj) (gPrimrec_negC.comp (Primrec.snd.comp hgj))
  have hterm := gPrimrec₂_addC.comp hacc
    (gPrimrec₂_addC.comp (gPrimrec₂_mulC.comp hdRe hdRe) (gPrimrec₂_mulC.comp hdIm hdIm))
  exact (Primrec.ite (Primrec.nat_lt.comp hj hn) hterm hacc).to₂

private lemma primrec_sumSqRatDiffC :
    Primrec fun x : (ℕ × ℕ × ℕ × ℕ × ℕ × ℕ) × (List (List ℕ) × List (List ℕ)) ↦
      sumSqRatDiffC x.1.1 x.1.2.1 x.1.2.2.1 x.1.2.2.2.1 x.1.2.2.2.2.1 x.1.2.2.2.2.2
        x.2.1 x.2.2 := by
  have hfn := Primrec.list_foldl
    (Primrec.list_range.comp (Primrec.fst.comp Primrec.fst))
    (Primrec.const gZeroC) primrec₂_sumSqRatDiffStepC
  exact hfn.of_eq fun x ↦ by unfold sumSqRatDiffC; rfl

private def memClosureCC (k n coeffOff zOff : ℕ) (s : List ℕ × ℕ × ℕ) : ℕ :=
  let d := s.1.length
  let expsT := expsBox d s.2.1
  let expsTU := expsBoxTU d s.2.1 s.2.2
  let ltu := expsTU.length
  let lt := expsT.length
  let FOff := coeffOff
  let hOff := coeffOff + 2 * ltu
  let gBaseOff := hOff + 2 * lt
  let k₁ := k + 1
  let epsPos := gLtC gZeroC (gVarC k)
  let FTerm := evalCpxPolyC (d + 1) FOff k₁ expsTU
  let hTerm := evalCpxPolyC d hOff k₁ expsT
  let hNormSq := gAddC (gMulC hTerm.1 hTerm.1) (gMulC hTerm.2 hTerm.2)
  let sumSq := sumSqRatDiffC n d zOff hOff gBaseOff k₁ expsT expsTU
  let distLt := gLtC sumSq (gMulC (gVarC k) hNormSq)
  let exTU := gIterExC (2 * (d + 1))
    (andCode (andCode (cpxZeroC FTerm) (negCode (cpxZeroC hTerm))) distLt)
  gIterAllC 1 (impCode epsPos exTU)

private lemma encode_memClosureCFormula {k : ℕ} (n coeffOff zOff : ℕ) (s : List ℕ × ℕ × ℕ)
    (hc : coeffOff + compVarCount n s ≤ k) (hz : zOff + 2 * n ≤ k) :
    encodeBoundedFormula (memClosureCFormula (k := k) n coeffOff zOff s hc hz) =
      memClosureCC k n coeffOff zOff s := by
  rw [memClosureCFormula_def]
  unfold memClosureCC
  dsimp only []
  have hF := encode_evalCpxPolyTerm (k := k + 1 + 2 * (s.1.length + 1))
    (s.1.length + 1) coeffOff (k + 1) (expsBoxTU s.1.length s.2.1 s.2.2)
    (by
      have hc' : coeffOff + (2 * (expsBoxTU s.1.length s.2.1 s.2.2).length +
          2 * (expsBox s.1.length s.2.1).length +
          2 * n * (expsBoxTU s.1.length s.2.1 s.2.2).length) ≤ k := by
        simpa only [compVarCount_def] using hc
      omega) (by omega)
  have hh := encode_evalCpxPolyTerm (k := k + 1 + 2 * (s.1.length + 1))
    s.1.length (coeffOff + 2 * (expsBoxTU s.1.length s.2.1 s.2.2).length) (k + 1)
    (expsBox s.1.length s.2.1)
    (by
      have hc' : coeffOff + (2 * (expsBoxTU s.1.length s.2.1 s.2.2).length +
          2 * (expsBox s.1.length s.2.1).length +
          2 * n * (expsBoxTU s.1.length s.2.1 s.2.2).length) ≤ k := by
        simpa only [compVarCount_def] using hc
      omega) (by omega)
  dsimp only at hF hh
  have hs := encode_sumSqRatDiffTerm (k := k + 1 + 2 * (s.1.length + 1))
    n s.1.length zOff (coeffOff + 2 * (expsBoxTU s.1.length s.2.1 s.2.2).length)
    (coeffOff + 2 * (expsBoxTU s.1.length s.2.1 s.2.2).length +
      2 * (expsBox s.1.length s.2.1).length)
    (k + 1) (expsBox s.1.length s.2.1) (expsBoxTU s.1.length s.2.1 s.2.2)
    (by omega) (by
      have hc' : coeffOff + (2 * (expsBoxTU s.1.length s.2.1 s.2.2).length +
          2 * (expsBox s.1.length s.2.1).length +
          2 * n * (expsBoxTU s.1.length s.2.1 s.2.2).length) ≤ k := by
        simpa only [compVarCount_def] using hc
      omega)
    (by
      have hc' : coeffOff + (2 * (expsBoxTU s.1.length s.2.1 s.2.2).length +
          2 * (expsBox s.1.length s.2.1).length +
          2 * n * (expsBoxTU s.1.length s.2.1 s.2.2).length) ≤ k := by
        simpa only [compVarCount_def] using hc
      omega) (by omega)
  rw [gEncode_iterAll, encodeBoundedFormula_imp, gEncode_rLtFormula, gEncode_rZeroTerm,
    gEncode_rVarTerm, gEncode_iterEx, encodeBoundedFormula_inf, encodeBoundedFormula_inf,
    encodeBoundedFormula_not, encode_cpxZeroFormula, encode_cpxZeroFormula, hF, hh,
    gEncode_rLtFormula, hs, gEncode_rMulTerm, gEncode_rAddTerm, gEncode_rMulTerm, gEncode_rMulTerm,
    gEncode_rVarTerm]
  have hh1 : encodeTerm (evalCpxPolyTerm (k := k + 1 + 2 * (s.1.length + 1)) s.1.length
      (coeffOff + 2 * (expsBoxTU s.1.length s.2.1 s.2.2).length) (k + 1)
      (expsBox s.1.length s.2.1) _ _).1 =
      (evalCpxPolyC s.1.length (coeffOff + 2 * (expsBoxTU s.1.length s.2.1 s.2.2).length)
        (k + 1) (expsBox s.1.length s.2.1)).1 := congrArg Prod.fst hh
  have hh2 : encodeTerm (evalCpxPolyTerm (k := k + 1 + 2 * (s.1.length + 1)) s.1.length
      (coeffOff + 2 * (expsBoxTU s.1.length s.2.1 s.2.2).length) (k + 1)
      (expsBox s.1.length s.2.1) _ _).2 =
      (evalCpxPolyC s.1.length (coeffOff + 2 * (expsBoxTU s.1.length s.2.1 s.2.2).length)
        (k + 1) (expsBox s.1.length s.2.1)).2 := congrArg Prod.snd hh
  simp only [hh1, hh2]

private lemma primrec_memClosureCC :
    Primrec fun x : (ℕ × ℕ × ℕ × ℕ) × (List ℕ × ℕ × ℕ) ↦
      memClosureCC x.1.1 x.1.2.1 x.1.2.2.1 x.1.2.2.2 x.2 := by
  let U := (ℕ × ℕ × ℕ × ℕ) × (List ℕ × ℕ × ℕ)
  have hk : Primrec fun x : U ↦ x.1.1 := Primrec.fst.comp Primrec.fst
  have hn : Primrec fun x : U ↦ x.1.2.1 := Primrec.fst.comp (Primrec.snd.comp Primrec.fst)
  have hcOff : Primrec fun x : U ↦ x.1.2.2.1 :=
    Primrec.fst.comp (Primrec.snd.comp (Primrec.snd.comp Primrec.fst))
  have hzOff : Primrec fun x : U ↦ x.1.2.2.2 :=
    Primrec.snd.comp (Primrec.snd.comp (Primrec.snd.comp Primrec.fst))
  have hd : Primrec fun x : U ↦ x.2.1.length :=
    Primrec.list_length.comp (Primrec.fst.comp Primrec.snd)
  have hD : Primrec fun x : U ↦ x.2.2.1 := Primrec.fst.comp (Primrec.snd.comp Primrec.snd)
  have hm : Primrec fun x : U ↦ x.2.2.2 := Primrec.snd.comp (Primrec.snd.comp Primrec.snd)
  have heT := primrec₂_expsBox.comp hd hD
  have heTU := primrec_expsBoxTU.comp (hd.pair (hD.pair hm))
  have hhOff := Primrec.nat_add.comp hcOff (Primrec.nat_mul.comp (Primrec.const 2)
    (Primrec.list_length.comp heTU))
  have hgBase := Primrec.nat_add.comp hhOff (Primrec.nat_mul.comp (Primrec.const 2)
    (Primrec.list_length.comp heT))
  have hk1 := Primrec.succ.comp hk
  have hepsPos := gPrimrec₂_ltC.comp (Primrec.const gZeroC) (gPrimrec_varC.comp hk)
  have hFT := primrec_evalCpxPolyC.comp (((Primrec.succ.comp hd).pair (hcOff.pair hk1)).pair heTU)
  have hhT := primrec_evalCpxPolyC.comp ((hd.pair (hhOff.pair hk1)).pair heT)
  have hhNorm := gPrimrec₂_addC.comp
    (gPrimrec₂_mulC.comp (Primrec.fst.comp hhT) (Primrec.fst.comp hhT))
    (gPrimrec₂_mulC.comp (Primrec.snd.comp hhT) (Primrec.snd.comp hhT))
  have hsum := primrec_sumSqRatDiffC.comp
    ((hn.pair (hd.pair (hzOff.pair (hhOff.pair (hgBase.pair hk1))))).pair (heT.pair heTU))
  have hdist := gPrimrec₂_ltC.comp hsum (gPrimrec₂_mulC.comp (gPrimrec_varC.comp hk) hhNorm)
  have hexTU := gPrimrec₂_iterExC.comp
    (Primrec.nat_mul.comp (Primrec.const 2) (Primrec.succ.comp hd))
    (primrec₂_andCode.comp (primrec₂_andCode.comp (primrec_cpxZeroC.comp hFT)
      (primrec_negCode.comp (primrec_cpxZeroC.comp hhT))) hdist)
  exact gPrimrec₂_iterAllC.comp (Primrec.const 1) (primrec₂_impCode.comp hepsPos hexTU)

private def sumSqCoordProjC (n d xOff zOff : ℕ) (coords : List ℕ) : ℕ :=
  (coords.foldl
    (fun (st : ℕ × ℕ) c ↦
      if st.1 < d ∧ c < n then
        let dx := gAddC (gVarC (zOff + 2 * st.1)) (gNegC (gVarC (xOff + 2 * c)))
        let dy := gAddC (gVarC (zOff + 2 * st.1 + 1)) (gNegC (gVarC (xOff + 2 * c + 1)))
        (st.1 + 1, gAddC st.2 (gAddC (gMulC dx dx) (gMulC dy dy)))
      else (st.1 + 1, st.2))
    (0, gZeroC)).2

private lemma encode_sumSqCoordProjTerm {k : ℕ} (n d xOff zOff : ℕ)
    (hx : xOff + 2 * n ≤ k) (hz : zOff + 2 * d ≤ k) (coords : List ℕ) :
    encodeTerm (sumSqCoordProjTerm n d xOff zOff hx hz coords) =
      sumSqCoordProjC n d xOff zOff coords := by
  have haux : ∀ (l : List ℕ) (j : ℕ) (acc : lOring.Term (Empty ⊕ Fin k)),
      encodeTerm (l.foldl (fun (st : ℕ × lOring.Term (Empty ⊕ Fin k)) c ↦
        if h : st.1 < d ∧ c < n then
          let dx := rAddTerm (rVarTerm ⟨zOff + 2 * st.1, by omega⟩)
            (rNegTerm (rVarTerm ⟨xOff + 2 * c, by omega⟩))
          let dy := rAddTerm (rVarTerm ⟨zOff + 2 * st.1 + 1, by omega⟩)
            (rNegTerm (rVarTerm ⟨xOff + 2 * c + 1, by omega⟩))
          (st.1 + 1, rAddTerm st.2 (rAddTerm (rMulTerm dx dx) (rMulTerm dy dy)))
        else (st.1 + 1, st.2)) (j, acc)).2 =
      (l.foldl (fun (st : ℕ × ℕ) c ↦
        if st.1 < d ∧ c < n then
          let dx := gAddC (gVarC (zOff + 2 * st.1)) (gNegC (gVarC (xOff + 2 * c)))
          let dy := gAddC (gVarC (zOff + 2 * st.1 + 1)) (gNegC (gVarC (xOff + 2 * c + 1)))
          (st.1 + 1, gAddC st.2 (gAddC (gMulC dx dx) (gMulC dy dy)))
        else (st.1 + 1, st.2)) (j, encodeTerm acc)).2 := by
    intro l
    induction l with
    | nil => intro _ _; rfl
    | cons c cs ih =>
      intro j acc
      simp only [List.foldl_cons]
      split_ifs with h
      · rw [ih (j + 1)]
        simp only [gEncode_rAddTerm, gEncode_rMulTerm, gEncode_rNegTerm, gEncode_rVarTerm]
      · exact ih (j + 1) acc
  simpa [sumSqCoordProjTerm_def, sumSqCoordProjC, gEncode_rZeroTerm] using haux coords 0 rZeroTerm

private lemma primrec_sumSqCoordProjC :
    Primrec fun x : (ℕ × ℕ × ℕ × ℕ) × List ℕ ↦
      sumSqCoordProjC x.1.1 x.1.2.1 x.1.2.2.1 x.1.2.2.2 x.2 := by
  let U := (ℕ × ℕ × ℕ × ℕ) × List ℕ
  let S := ℕ × ℕ
  have hn : Primrec fun p : U × (S × ℕ) ↦ p.1.1.1 := Primrec.fst.comp (Primrec.fst.comp Primrec.fst)
  have hd : Primrec fun p : U × (S × ℕ) ↦ p.1.1.2.1 :=
    Primrec.fst.comp (Primrec.snd.comp (Primrec.fst.comp Primrec.fst))
  have hx : Primrec fun p : U × (S × ℕ) ↦ p.1.1.2.2.1 :=
    Primrec.fst.comp (Primrec.snd.comp (Primrec.snd.comp (Primrec.fst.comp Primrec.fst)))
  have hz : Primrec fun p : U × (S × ℕ) ↦ p.1.1.2.2.2 :=
    Primrec.snd.comp (Primrec.snd.comp (Primrec.snd.comp (Primrec.fst.comp Primrec.fst)))
  have hj : Primrec fun p : U × (S × ℕ) ↦ p.2.1.1 := Primrec.fst.comp (Primrec.fst.comp Primrec.snd)
  have hacc : Primrec fun p : U × (S × ℕ) ↦ p.2.1.2 :=
    Primrec.snd.comp (Primrec.fst.comp Primrec.snd)
  have hc : Primrec fun p : U × (S × ℕ) ↦ p.2.2 := Primrec.snd.comp Primrec.snd
  have hzidx := Primrec.nat_add.comp hz (Primrec.nat_mul.comp (Primrec.const 2) hj)
  have hxidx := Primrec.nat_add.comp hx (Primrec.nat_mul.comp (Primrec.const 2) hc)
  have hdx := gPrimrec₂_addC.comp (gPrimrec_varC.comp hzidx)
    (gPrimrec_negC.comp (gPrimrec_varC.comp hxidx))
  have hdy := gPrimrec₂_addC.comp (gPrimrec_varC.comp (Primrec.succ.comp hzidx))
    (gPrimrec_negC.comp (gPrimrec_varC.comp (Primrec.succ.comp hxidx)))
  have hthen := gPrimrec₂_addC.comp hacc
    (gPrimrec₂_addC.comp (gPrimrec₂_mulC.comp hdx hdx) (gPrimrec₂_mulC.comp hdy hdy))
  have hcond := (Primrec.nat_lt.comp hj hd).and (Primrec.nat_lt.comp hc hn)
  have hstep : Primrec₂ fun (x : U) (sc : S × ℕ) ↦
      if sc.1.1 < x.1.2.1 ∧ sc.2 < x.1.1 then
        let dx := gAddC (gVarC (x.1.2.2.2 + 2 * sc.1.1)) (gNegC (gVarC (x.1.2.2.1 + 2 * sc.2)))
        let dy := gAddC (gVarC (x.1.2.2.2 + 2 * sc.1.1 + 1))
          (gNegC (gVarC (x.1.2.2.1 + 2 * sc.2 + 1)))
        (sc.1.1 + 1, gAddC sc.1.2 (gAddC (gMulC dx dx) (gMulC dy dy)))
      else (sc.1.1 + 1, sc.1.2) :=
    (Primrec.ite hcond ((Primrec.succ.comp hj).pair hthen) ((Primrec.succ.comp hj).pair hacc)).to₂
  exact Primrec.snd.comp (Primrec.list_foldl Primrec.snd (Primrec.const (0, gZeroC)) hstep)

private def projEqCoordProjC (n d yOff zOff : ℕ) (coords : List ℕ) : ℕ :=
  (coords.foldl
    (fun (st : ℕ × ℕ) c ↦
      if st.1 < d ∧ c < n then
        let eqRe := equalCode (gVarC (yOff + 2 * c)) (gVarC (zOff + 2 * st.1))
        let eqIm := equalCode (gVarC (yOff + 2 * c + 1)) (gVarC (zOff + 2 * st.1 + 1))
        (st.1 + 1, andCode st.2 (andCode eqRe eqIm))
      else (st.1 + 1, st.2))
    (0, topCode)).2

private lemma encode_projEqCoordProjFormula {k : ℕ} (n d yOff zOff : ℕ)
    (hy : yOff + 2 * n ≤ k) (hz : zOff + 2 * d ≤ k) (coords : List ℕ) :
    encodeBoundedFormula (projEqCoordProjFormula n d yOff zOff hy hz coords) =
      projEqCoordProjC n d yOff zOff coords := by
  have haux : ∀ (l : List ℕ) (j : ℕ) (φ : lOring.BoundedFormula Empty k),
      encodeBoundedFormula (l.foldl (fun (st : ℕ × lOring.BoundedFormula Empty k) c ↦
        if h : st.1 < d ∧ c < n then
          let eqRe := rVarTerm ⟨yOff + 2 * c, by omega⟩ =' rVarTerm ⟨zOff + 2 * st.1, by omega⟩
          let eqIm :=
            rVarTerm ⟨yOff + 2 * c + 1, by omega⟩ =' rVarTerm ⟨zOff + 2 * st.1 + 1, by omega⟩
          (st.1 + 1, st.2 ⊓ (eqRe ⊓ eqIm))
        else (st.1 + 1, st.2)) (j, φ)).2 =
      (l.foldl (fun (st : ℕ × ℕ) c ↦
        if st.1 < d ∧ c < n then
          let eqRe := equalCode (gVarC (yOff + 2 * c)) (gVarC (zOff + 2 * st.1))
          let eqIm := equalCode (gVarC (yOff + 2 * c + 1)) (gVarC (zOff + 2 * st.1 + 1))
          (st.1 + 1, andCode st.2 (andCode eqRe eqIm))
        else (st.1 + 1, st.2)) (j, encodeBoundedFormula φ)).2 := by
    intro l
    induction l with
    | nil => intro _ _; rfl
    | cons c cs ih =>
      intro j φ
      simp only [List.foldl_cons]
      split_ifs with h
      · rw [ih (j + 1)]
        simp only [encodeBoundedFormula_inf, encodeBoundedFormula_bdEqual, gEncode_rVarTerm]
      · exact ih (j + 1) φ
  simpa [projEqCoordProjFormula_def, projEqCoordProjC, encodeBoundedFormula_top] using
    haux coords 0 ⊤

private lemma primrec_projEqCoordProjC :
    Primrec fun x : (ℕ × ℕ × ℕ × ℕ) × List ℕ ↦
      projEqCoordProjC x.1.1 x.1.2.1 x.1.2.2.1 x.1.2.2.2 x.2 := by
  let U := (ℕ × ℕ × ℕ × ℕ) × List ℕ
  let S := ℕ × ℕ
  have hn : Primrec fun p : U × (S × ℕ) ↦ p.1.1.1 := Primrec.fst.comp (Primrec.fst.comp Primrec.fst)
  have hd : Primrec fun p : U × (S × ℕ) ↦ p.1.1.2.1 :=
    Primrec.fst.comp (Primrec.snd.comp (Primrec.fst.comp Primrec.fst))
  have hy : Primrec fun p : U × (S × ℕ) ↦ p.1.1.2.2.1 :=
    Primrec.fst.comp (Primrec.snd.comp (Primrec.snd.comp (Primrec.fst.comp Primrec.fst)))
  have hz : Primrec fun p : U × (S × ℕ) ↦ p.1.1.2.2.2 :=
    Primrec.snd.comp (Primrec.snd.comp (Primrec.snd.comp (Primrec.fst.comp Primrec.fst)))
  have hj : Primrec fun p : U × (S × ℕ) ↦ p.2.1.1 := Primrec.fst.comp (Primrec.fst.comp Primrec.snd)
  have hacc : Primrec fun p : U × (S × ℕ) ↦ p.2.1.2 :=
    Primrec.snd.comp (Primrec.fst.comp Primrec.snd)
  have hc : Primrec fun p : U × (S × ℕ) ↦ p.2.2 := Primrec.snd.comp Primrec.snd
  have hyidx := Primrec.nat_add.comp hy (Primrec.nat_mul.comp (Primrec.const 2) hc)
  have hzidx := Primrec.nat_add.comp hz (Primrec.nat_mul.comp (Primrec.const 2) hj)
  have heqRe := primrec₂_equalCode.comp (gPrimrec_varC.comp hyidx) (gPrimrec_varC.comp hzidx)
  have heqIm := primrec₂_equalCode.comp (gPrimrec_varC.comp (Primrec.succ.comp hyidx))
    (gPrimrec_varC.comp (Primrec.succ.comp hzidx))
  have hthen := primrec₂_andCode.comp hacc (primrec₂_andCode.comp heqRe heqIm)
  have hcond := (Primrec.nat_lt.comp hj hd).and (Primrec.nat_lt.comp hc hn)
  have hstep : Primrec₂ fun (x : U) (sc : S × ℕ) ↦
      if sc.1.1 < x.1.2.1 ∧ sc.2 < x.1.1 then
        let eqRe := equalCode (gVarC (x.1.2.2.1 + 2 * sc.2)) (gVarC (x.1.2.2.2 + 2 * sc.1.1))
        let eqIm := equalCode (gVarC (x.1.2.2.1 + 2 * sc.2 + 1))
          (gVarC (x.1.2.2.2 + 2 * sc.1.1 + 1))
        (sc.1.1 + 1, andCode sc.1.2 (andCode eqRe eqIm))
      else (sc.1.1 + 1, sc.1.2) :=
    (Primrec.ite hcond ((Primrec.succ.comp hj).pair hthen) ((Primrec.succ.comp hj).pair hacc)).to₂
  exact Primrec.snd.comp (Primrec.list_foldl Primrec.snd (Primrec.const (0, topCode)) hstep)

private def compValidCoreC (k coeffOff : ℕ) (s : List ℕ × ℕ × ℕ) : ℕ :=
  let d := s.1.length
  let D := s.2.1
  let m := s.2.2
  let expsT := expsBox d D
  let expsTU := expsBoxTU d D m
  let ltu := expsTU.length
  let FOff := coeffOff
  let hOff := coeffOff + 2 * ltu
  let hTerm_T := evalCpxPolyC d hOff k expsT
  let hNonzero := gIterExC (2 * d) (negCode (cpxZeroC hTerm_T))
  let leadTerm_T := evalLeadC d FOff k m expsTU
  let leadNonzero := gIterAllC (2 * d)
    (impCode (negCode (cpxZeroC hTerm_T)) (negCode (cpxZeroC leadTerm_T)))
  let k_AB := k + (2 * ltu + 2 * ltu)
  let FTerm_AB := evalCpxPolyC (d + 1) FOff k_AB expsTU
  let ATerm_AB := evalCpxPolyC (d + 1) k k_AB expsTU
  let BTerm_AB := evalCpxPolyC (d + 1) (k + 2 * ltu) k_AB expsTU
  let allTU_eq := gIterAllC (2 * (d + 1)) (cpxEqC FTerm_AB (gCpxMulC ATerm_AB BTerm_AB))
  let isConstA := isConstCpxPolyC (d + 1) k expsTU
  let isConstB := isConstCpxPolyC (d + 1) (k + 2 * ltu) expsTU
  let F_irred := gIterAllC (2 * ltu + 2 * ltu) (impCode allTU_eq (orCode isConstA isConstB))
  andCode (andCode hNonzero leadNonzero) F_irred

private def compValidCoordStepC (k n coeffOff : ℕ) (s : List ℕ × ℕ × ℕ)
    (st : ℕ × ℕ) (c : ℕ) : ℕ × ℕ :=
  let d := s.1.length
  let expsT := expsBox d s.2.1
  let expsTU := expsBoxTU d s.2.1 s.2.2
  let ltu := expsTU.length
  let hOff := coeffOff + 2 * ltu
  let gBaseOff := hOff + 2 * expsT.length
  let hTerm_TU := evalCpxPolyC d hOff k expsT
  if st.1 < d ∧ c < n then
    let gcTerm := evalCpxPolyC (d + 1) (gBaseOff + 2 * c * ltu) k expsTU
    let Ti := (gVarC (k + 2 * st.1), gVarC (k + 2 * st.1 + 1))
    let eqAll := gIterAllC (2 * (d + 1)) (cpxEqC gcTerm (gCpxMulC hTerm_TU Ti))
    (st.1 + 1, andCode st.2 eqAll)
  else (st.1 + 1, st.2)

private def compValidCoordC (k n coeffOff : ℕ) (s : List ℕ × ℕ × ℕ) : ℕ :=
  (s.1.foldl (compValidCoordStepC k n coeffOff s) (0, topCode)).2

private def compValidSubsetStepC (k n coeffOff : ℕ) (s : List ℕ × ℕ × ℕ)
    (φ j : ℕ) : ℕ :=
  let d := s.1.length
  let expsT := expsBox d s.2.1
  let expsTU := expsBoxTU d s.2.1 s.2.2
  let ltu := expsTU.length
  let hOff := coeffOff + 2 * ltu
  let gBaseOff := hOff + 2 * expsT.length
  let k_TU := k + 2 * (d + 1)
  let hTerm_TUZ := evalCpxPolyC d hOff k expsT
  if j < n then
    let zj := (gVarC (k_TU + 2 * j), gVarC (k_TU + 2 * j + 1))
    let gj := evalCpxPolyC (d + 1) (gBaseOff + 2 * j * ltu) k expsTU
    andCode φ (cpxEqC (gCpxMulC hTerm_TUZ zj) gj)
  else φ

private def compValidSubsetC (k n : ℕ) (P : List QIPoly) (coeffOff : ℕ)
    (s : List ℕ × ℕ × ℕ) : ℕ :=
  let d := s.1.length
  let expsT := expsBox d s.2.1
  let expsTU := expsBoxTU d s.2.1 s.2.2
  let hOff := coeffOff + 2 * expsTU.length
  let k_TU := k + 2 * (d + 1)
  let FTerm_TU := evalCpxPolyC (d + 1) coeffOff k expsTU
  let hTerm_TU := evalCpxPolyC d hOff k expsT
  let z_in_V := gVarietyFormulaC n k_TU P
  let z_eq_g := (List.range n).foldl (compValidSubsetStepC k n coeffOff s) topCode
  let ex_z_in_V := gIterExC (2 * n) (andCode z_in_V z_eq_g)
  gIterAllC (2 * (d + 1))
    (impCode (andCode (cpxZeroC FTerm_TU) (negCode (cpxZeroC hTerm_TU))) ex_z_in_V)

private def compValidLocalC (k n coeffOff : ℕ) (s : List ℕ × ℕ × ℕ) : ℕ :=
  let d := s.1.length
  let k_x := k + (2 * n + 1)
  let k_xz := k_x + 2 * d
  let k_xzy := k_xz + 2 * n
  let x₀_W := memClosureCC k_x n coeffOff k s
  let x₀_T := gUnitTorusFormulaC k n
  let deltaPos := gLtC gZeroC (gVarC (k + 2 * n))
  let z_T := gUnitTorusFormulaC k_x d
  let distLt := gLtC (sumSqCoordProjC n d k k_x s.1) (gVarC (k + 2 * n))
  let y_W := memClosureCC k_xzy n coeffOff k_xz s
  let y_T := gUnitTorusFormulaC k_xz n
  let y_proj := projEqCoordProjC n d k_xz k_x s.1
  let ex_y := gIterExC (2 * n) (andCode (andCode y_W y_T) y_proj)
  let all_z := gIterAllC (2 * d) (impCode (andCode z_T distLt) ex_y)
  gIterExC (2 * n + 1) (andCode (andCode (andCode x₀_W x₀_T) deltaPos) all_z)

private def compValidC (k n : ℕ) (P : List QIPoly) (coeffOff : ℕ) (s : List ℕ × ℕ × ℕ) : ℕ :=
  andCode (andCode (andCode (compValidCoreC k coeffOff s)
    (compValidCoordC k n coeffOff s)) (compValidSubsetC k n P coeffOff s))
    (compValidLocalC k n coeffOff s)

private lemma encode_compValidFormula {k : ℕ} (n : ℕ) (P : List QIPoly) (coeffOff : ℕ)
    (s : List ℕ × ℕ × ℕ) (hc : coeffOff + compVarCount n s ≤ k) :
    encodeBoundedFormula (compValidFormula (k := k) n P coeffOff s hc) =
      compValidC k n P coeffOff s := by
  let d := s.1.length; let D := s.2.1; let m := s.2.2
  let expsT := expsBox d D; let expsTU := expsBoxTU d D m
  let ltu := expsTU.length; let lt := expsT.length
  let hOff := coeffOff + 2 * ltu; let gBaseOff := hOff + 2 * lt
  have hc' : coeffOff + (2 * ltu + 2 * lt + 2 * n * ltu) ≤ k := by
    simpa only [compVarCount_def] using hc
  have hh_T := encode_evalCpxPolyTerm (k := k + 2 * d) d hOff k expsT
    (by dsimp [hOff]; omega) (by omega)
  have hl_T := encode_evalLeadTerm (k := k + 2 * d) d coeffOff k m expsTU
    (by omega) (by omega)
  let k_AB := k + (2 * ltu + 2 * ltu)
  have hFAB := encode_evalCpxPolyTerm (k := k_AB + 2 * (d + 1)) (d + 1) coeffOff k_AB expsTU
    (by dsimp [k_AB]; omega) (by omega)
  have hAAB := encode_evalCpxPolyTerm (k := k_AB + 2 * (d + 1)) (d + 1) k k_AB expsTU
    (by dsimp [k_AB]; omega) (by omega)
  have hBAB := encode_evalCpxPolyTerm (k := k_AB + 2 * (d + 1)) (d + 1) (k + 2 * ltu) k_AB expsTU
    (by dsimp [k_AB]; omega) (by omega)
  have hcA := encode_isConstCpxPolyFormula (k := k_AB) (d + 1) k expsTU (by dsimp [k_AB]; omega)
  have hcB := encode_isConstCpxPolyFormula (k := k_AB) (d + 1) (k + 2 * ltu) expsTU
    (by dsimp [k_AB]; omega)
  let k_TU := k + 2 * (d + 1)
  have hh_TU := encode_evalCpxPolyTerm (k := k_TU) d hOff k expsT (by dsimp [hOff, k_TU]; omega)
    (by dsimp [k_TU]; omega)
  have hF_TU := encode_evalCpxPolyTerm (k := k_TU) (d + 1) coeffOff k expsTU
    (by dsimp [k_TU]; omega) (by dsimp [k_TU]; omega)
  have hh_TUZ := encode_evalCpxPolyTerm (k := k_TU + 2 * n) d hOff k expsT
    (by dsimp [hOff, k_TU]; omega) (by dsimp [k_TU]; omega)
  dsimp only at hh_T hl_T hFAB hAAB hBAB hcA hcB hh_TU hF_TU hh_TUZ
  have hgCoord : ∀ (l : List ℕ) (j : ℕ) (φ : lOring.BoundedFormula Empty k),
      encodeBoundedFormula (l.foldl (fun (st : ℕ × lOring.BoundedFormula Empty k) c ↦
        if hst : st.1 < d ∧ c < n then
          let gcTerm := evalCpxPolyTerm (k := k_TU) (d + 1) (gBaseOff + 2 * c * ltu) k expsTU
            (by
              have hmul : (2 * c + 2) * ltu ≤ (2 * n) * ltu := Nat.mul_le_mul_right _ (by omega)
              dsimp [gBaseOff, hOff, k_TU]; nlinarith) (by dsimp [k_TU]; omega)
          let Ti : lOring.Term (Empty ⊕ Fin k_TU) × lOring.Term (Empty ⊕ Fin k_TU) :=
            (rVarTerm ⟨k + 2 * st.1, by omega⟩, rVarTerm ⟨k + 2 * st.1 + 1, by omega⟩)
          let hTerm_TU := evalCpxPolyTerm (k := k_TU) d hOff k expsT
            (by dsimp [hOff, k_TU]; omega) (by dsimp [k_TU]; omega)
          let eqAll := iterAll (k := k) (m := 2 * (d + 1))
            (cpxEqFormula gcTerm (cpxMulTerm hTerm_TU Ti))
          (st.1 + 1, st.2 ⊓ eqAll)
        else (st.1 + 1, st.2)) (j, φ)).2 =
      (l.foldl (compValidCoordStepC k n coeffOff s) (j, encodeBoundedFormula φ)).2 := by
    intro l
    induction l with
    | nil => intro _ _; rfl
    | cons c cs ih =>
      intro j φ
      simp only [List.foldl_cons]
      split_ifs with hst
      · rw [ih (j + 1)]
        have hgc := encode_evalCpxPolyTerm (k := k_TU) (d + 1) (gBaseOff + 2 * c * ltu) k expsTU
          (by
            have hmul : (2 * c + 2) * ltu ≤ (2 * n) * ltu := Nat.mul_le_mul_right _ (by omega)
            dsimp [gBaseOff, hOff, k_TU]; nlinarith) (by dsimp [k_TU]; omega)
        dsimp only at hgc
        have hcm := gEncode_cpxMul
          (evalCpxPolyTerm (k := k_TU) d hOff k expsT (by dsimp [hOff, k_TU]; omega)
            (by dsimp [k_TU]; omega))
          (rVarTerm (k := k_TU) ⟨k + 2 * j, by dsimp [k_TU]; omega⟩,
           rVarTerm ⟨k + 2 * j + 1, by dsimp [k_TU]; omega⟩)
        rw [hh_TU, gEncode_rVarTerm, gEncode_rVarTerm] at hcm
        have hstep : compValidCoordStepC k n coeffOff s (j, encodeBoundedFormula φ) c =
            (j + 1, andCode (encodeBoundedFormula φ)
              (gIterAllC (2 * (d + 1)) (cpxEqC
                (evalCpxPolyC (d + 1) (gBaseOff + 2 * c * ltu) k expsTU)
                (gCpxMulC (evalCpxPolyC d hOff k expsT)
                  (gVarC (k + 2 * j), gVarC (k + 2 * j + 1)))))) := by
          unfold compValidCoordStepC
          dsimp only [d, D, m, expsT, expsTU, ltu, lt, hOff, gBaseOff, k_TU] at hst ⊢
          split_ifs; rfl
        rw [hstep, encodeBoundedFormula_inf, gEncode_iterAll, encode_cpxEqFormula, hgc, hcm]
      · have hstep : compValidCoordStepC k n coeffOff s (j, encodeBoundedFormula φ) c =
            (j + 1, encodeBoundedFormula φ) := by
          unfold compValidCoordStepC
          dsimp only [d, D, m, expsT, expsTU, ltu, lt, hOff, gBaseOff, k_TU] at hst ⊢
          split_ifs; rfl
        rw [hstep, ih (j + 1) φ]
  have hzEq : ∀ (l : List ℕ) (φ : lOring.BoundedFormula Empty (k_TU + 2 * n)),
      encodeBoundedFormula (l.foldl (fun (φ : lOring.BoundedFormula Empty (k_TU + 2 * n)) j ↦
        if hj : j < n then
          let zj : lOring.Term (Empty ⊕ Fin (k_TU + 2 * n)) ×
              lOring.Term (Empty ⊕ Fin (k_TU + 2 * n)) :=
            (rVarTerm ⟨k_TU + 2 * j, by omega⟩, rVarTerm ⟨k_TU + 2 * j + 1, by omega⟩)
          let gj := evalCpxPolyTerm (k := k_TU + 2 * n) (d + 1) (gBaseOff + 2 * j * ltu) k expsTU
            (by
              have hmul : (2 * j + 2) * ltu ≤ (2 * n) * ltu := Nat.mul_le_mul_right _ (by omega)
              dsimp [gBaseOff, hOff, k_TU]; nlinarith) (by dsimp [k_TU]; omega)
          let hTerm_TUZ := evalCpxPolyTerm (k := k_TU + 2 * n) d hOff k expsT
            (by dsimp [hOff, k_TU]; omega) (by dsimp [k_TU]; omega)
          φ ⊓ cpxEqFormula (cpxMulTerm hTerm_TUZ zj) gj
        else φ) φ) =
      l.foldl (compValidSubsetStepC k n coeffOff s) (encodeBoundedFormula φ) := by
    intro l
    induction l with
    | nil => intro _; rfl
    | cons j js ih =>
      intro φ
      simp only [List.foldl_cons]
      split_ifs with hj
      · rw [ih]
        have hgj := encode_evalCpxPolyTerm (k := k_TU + 2 * n) (d + 1)
          (gBaseOff + 2 * j * ltu) k expsTU
          (by
            have hmul : (2 * j + 2) * ltu ≤ (2 * n) * ltu := Nat.mul_le_mul_right _ (by omega)
            dsimp [gBaseOff, hOff, k_TU]; nlinarith) (by dsimp [k_TU]; omega)
        dsimp only at hgj
        have hcm := gEncode_cpxMul
          (evalCpxPolyTerm (k := k_TU + 2 * n) d hOff k expsT
            (by dsimp [hOff, k_TU]; omega) (by dsimp [k_TU]; omega))
          (rVarTerm (k := k_TU + 2 * n) ⟨k_TU + 2 * j, by omega⟩,
           rVarTerm (k := k_TU + 2 * n) ⟨k_TU + 2 * j + 1, by omega⟩)
        rw [hh_TUZ, gEncode_rVarTerm, gEncode_rVarTerm] at hcm
        have hstep : compValidSubsetStepC k n coeffOff s (encodeBoundedFormula φ) j =
            andCode (encodeBoundedFormula φ)
              (cpxEqC (gCpxMulC (evalCpxPolyC d hOff k expsT)
                (gVarC (k_TU + 2 * j), gVarC (k_TU + 2 * j + 1)))
                (evalCpxPolyC (d + 1) (gBaseOff + 2 * j * ltu) k expsTU)) := by
          unfold compValidSubsetStepC
          dsimp only [d, D, m, expsT, expsTU, ltu, lt, hOff, gBaseOff, k_TU]
          split_ifs; rfl
        rw [hstep, encodeBoundedFormula_inf, encode_cpxEqFormula, hcm, hgj]
      · have hstep : compValidSubsetStepC k n coeffOff s (encodeBoundedFormula φ) j =
            encodeBoundedFormula φ := by
          unfold compValidSubsetStepC
          dsimp only [d, D, m, expsT, expsTU, ltu, lt, hOff, gBaseOff, k_TU]
          split_ifs; rfl
        rw [hstep, ih φ]
  have hmc1 := encode_memClosureCFormula (k := k + (2 * n + 1)) n coeffOff k s (by omega) (by omega)
  have hmc2 := encode_memClosureCFormula (k := k + (2 * n + 1) + 2 * d + 2 * n)
    n coeffOff (k + (2 * n + 1) + 2 * d) s (by omega) (by omega)
  have hABm := gEncode_cpxMul
    (evalCpxPolyTerm (k := k_AB + 2 * (d + 1)) (d + 1) k k_AB expsTU
      (by dsimp [k_AB]; omega) (by omega))
    (evalCpxPolyTerm (k := k_AB + 2 * (d + 1)) (d + 1) (k + 2 * ltu) k_AB expsTU
      (by dsimp [k_AB]; omega) (by omega))
  rw [hAAB, hBAB] at hABm
  rw [compValidFormula_def]
  unfold compValidC
  rw [encodeBoundedFormula_inf, encodeBoundedFormula_inf, encodeBoundedFormula_inf]
  refine congrArg₂ andCode (congrArg₂ andCode (congrArg₂ andCode ?_ ?_) ?_) ?_
  · unfold compValidCoreC
    rw [encodeBoundedFormula_inf, encodeBoundedFormula_inf]
    refine congrArg₂ andCode (congrArg₂ andCode ?_ ?_) ?_
    · rw [gEncode_iterEx, encodeBoundedFormula_not, encode_cpxZeroFormula, hh_T]
    · rw [gEncode_iterAll, encodeBoundedFormula_imp, encodeBoundedFormula_not,
        encodeBoundedFormula_not, encode_cpxZeroFormula, encode_cpxZeroFormula, hh_T, hl_T]
    · rw [gEncode_iterAll, encodeBoundedFormula_imp, gEncode_iterAll, encode_cpxEqFormula,
        hFAB, hABm, encodeBoundedFormula_sup, hcA, hcB]
  · unfold compValidCoordC
    simpa [encodeBoundedFormula_top] using hgCoord s.1 0 ⊤
  · unfold compValidSubsetC
    rw [gEncode_iterAll, encodeBoundedFormula_imp, encodeBoundedFormula_inf,
      encodeBoundedFormula_not, encode_cpxZeroFormula, encode_cpxZeroFormula, hF_TU, hh_TU,
      gEncode_iterEx, encodeBoundedFormula_inf, gEncode_varietyFormula]
    refine congrArg (gIterAllC _) (congrArg (impCode _)
      (congrArg (gIterExC _) (congrArg (andCode _) ?_)))
    simpa [encodeBoundedFormula_top] using hzEq (List.range n) ⊤
  · unfold compValidLocalC
    rw [gEncode_iterEx, encodeBoundedFormula_inf, encodeBoundedFormula_inf,
      encodeBoundedFormula_inf, hmc1, gEncode_unitTorusFormula, gEncode_rLtFormula,
      gEncode_rZeroTerm, gEncode_rVarTerm, gEncode_iterAll, encodeBoundedFormula_imp,
      encodeBoundedFormula_inf, gEncode_unitTorusFormula, gEncode_rLtFormula,
      encode_sumSqCoordProjTerm, gEncode_rVarTerm, gEncode_iterEx, encodeBoundedFormula_inf,
      encodeBoundedFormula_inf, hmc2, gEncode_unitTorusFormula, encode_projEqCoordProjFormula]

private lemma primrec_compValidCoreC :
    Primrec fun x : ℕ × ℕ × (List ℕ × ℕ × ℕ) ↦ compValidCoreC x.1 x.2.1 x.2.2 := by
  let U := ℕ × ℕ × (List ℕ × ℕ × ℕ)
  have hk : Primrec fun x : U ↦ x.1 := Primrec.fst
  have hcOff : Primrec fun x : U ↦ x.2.1 := Primrec.fst.comp Primrec.snd
  have hs : Primrec fun x : U ↦ x.2.2 := Primrec.snd.comp Primrec.snd
  have hd : Primrec fun x : U ↦ x.2.2.1.length := Primrec.list_length.comp (Primrec.fst.comp hs)
  have hD : Primrec fun x : U ↦ x.2.2.2.1 := Primrec.fst.comp (Primrec.snd.comp hs)
  have hm : Primrec fun x : U ↦ x.2.2.2.2 := Primrec.snd.comp (Primrec.snd.comp hs)
  have heT := primrec₂_expsBox.comp hd hD
  have heTU := primrec_expsBoxTU.comp (hd.pair (hD.pair hm))
  have h2ltu := Primrec.nat_mul.comp (Primrec.const 2) (Primrec.list_length.comp heTU)
  have hhOff := Primrec.nat_add.comp hcOff h2ltu
  have h2d := Primrec.nat_mul.comp (Primrec.const 2) hd
  have h2d1 := Primrec.nat_mul.comp (Primrec.const 2) (Primrec.succ.comp hd)
  have hhT := primrec_evalCpxPolyC.comp ((hd.pair (hhOff.pair hk)).pair heT)
  have hhNz := gPrimrec₂_iterExC.comp h2d (primrec_negCode.comp (primrec_cpxZeroC.comp hhT))
  have hlT := primrec_evalLeadC.comp ((hd.pair (hcOff.pair (hk.pair hm))).pair heTU)
  have hlNz := gPrimrec₂_iterAllC.comp h2d
    (primrec₂_impCode.comp (primrec_negCode.comp (primrec_cpxZeroC.comp hhT))
      (primrec_negCode.comp (primrec_cpxZeroC.comp hlT)))
  have h4ltu := Primrec.nat_add.comp h2ltu h2ltu
  have hkAB := Primrec.nat_add.comp hk h4ltu
  have hFAB := primrec_evalCpxPolyC.comp (((Primrec.succ.comp hd).pair (hcOff.pair hkAB)).pair heTU)
  have hAAB := primrec_evalCpxPolyC.comp (((Primrec.succ.comp hd).pair (hk.pair hkAB)).pair heTU)
  have hk2ltu := Primrec.nat_add.comp hk h2ltu
  have hBAB :=
    primrec_evalCpxPolyC.comp (((Primrec.succ.comp hd).pair (hk2ltu.pair hkAB)).pair heTU)
  have hallTU := gPrimrec₂_iterAllC.comp h2d1
    (primrec₂_cpxEqC.comp hFAB (gPrimrec₂_cpxMulC.comp hAAB hBAB))
  have hisA := primrec_isConstCpxPolyC.comp (((Primrec.succ.comp hd).pair hk).pair heTU)
  have hisB := primrec_isConstCpxPolyC.comp (((Primrec.succ.comp hd).pair hk2ltu).pair heTU)
  have hFirred := gPrimrec₂_iterAllC.comp h4ltu
    (primrec₂_impCode.comp hallTU (primrec₂_orCode.comp hisA hisB))
  exact primrec₂_andCode.comp (primrec₂_andCode.comp hhNz hlNz) hFirred

private lemma primrec₂_compValidCoordStepC :
    Primrec₂ fun (x : ℕ × ℕ × ℕ × (List ℕ × ℕ × ℕ)) (sc : (ℕ × ℕ) × ℕ) ↦
      compValidCoordStepC x.1 x.2.1 x.2.2.1 x.2.2.2 sc.1 sc.2 := by
  let U := ℕ × ℕ × ℕ × (List ℕ × ℕ × ℕ)
  have hk : Primrec fun p : U × ((ℕ × ℕ) × ℕ) ↦ p.1.1 := Primrec.fst.comp Primrec.fst
  have hn : Primrec fun p : U × ((ℕ × ℕ) × ℕ) ↦ p.1.2.1 :=
    Primrec.fst.comp (Primrec.snd.comp Primrec.fst)
  have hcOff : Primrec fun p : U × ((ℕ × ℕ) × ℕ) ↦ p.1.2.2.1 :=
    Primrec.fst.comp (Primrec.snd.comp (Primrec.snd.comp Primrec.fst))
  have hs : Primrec fun p : U × ((ℕ × ℕ) × ℕ) ↦ p.1.2.2.2 :=
    Primrec.snd.comp (Primrec.snd.comp (Primrec.snd.comp Primrec.fst))
  have hd : Primrec fun p : U × ((ℕ × ℕ) × ℕ) ↦ p.1.2.2.2.1.length :=
    Primrec.list_length.comp (Primrec.fst.comp hs)
  have hD := Primrec.fst.comp (Primrec.snd.comp hs)
  have hm := Primrec.snd.comp (Primrec.snd.comp hs)
  have heT := primrec₂_expsBox.comp hd hD
  have heTU := primrec_expsBoxTU.comp (hd.pair (hD.pair hm))
  have hltu := Primrec.list_length.comp heTU
  have hhOff := Primrec.nat_add.comp hcOff (Primrec.nat_mul.comp (Primrec.const 2) hltu)
  have hgBase := Primrec.nat_add.comp hhOff
    (Primrec.nat_mul.comp (Primrec.const 2) (Primrec.list_length.comp heT))
  have hi : Primrec fun p : U × ((ℕ × ℕ) × ℕ) ↦ p.2.1.1 :=
    Primrec.fst.comp (Primrec.fst.comp Primrec.snd)
  have hacc : Primrec fun p : U × ((ℕ × ℕ) × ℕ) ↦ p.2.1.2 :=
    Primrec.snd.comp (Primrec.fst.comp Primrec.snd)
  have hc : Primrec fun p : U × ((ℕ × ℕ) × ℕ) ↦ p.2.2 := Primrec.snd.comp Primrec.snd
  have hgcOff := Primrec.nat_add.comp hgBase
    (Primrec.nat_mul.comp (Primrec.nat_mul.comp (Primrec.const 2) hc) hltu)
  have hgc := primrec_evalCpxPolyC.comp (((Primrec.succ.comp hd).pair (hgcOff.pair hk)).pair heTU)
  have hhT := primrec_evalCpxPolyC.comp ((hd.pair (hhOff.pair hk)).pair heT)
  have htiIdx := Primrec.nat_add.comp hk (Primrec.nat_mul.comp (Primrec.const 2) hi)
  have hTi := (gPrimrec_varC.comp htiIdx).pair (gPrimrec_varC.comp (Primrec.succ.comp htiIdx))
  have heqAll :=
    gPrimrec₂_iterAllC.comp (Primrec.nat_mul.comp (Primrec.const 2) (Primrec.succ.comp hd))
      (primrec₂_cpxEqC.comp hgc (gPrimrec₂_cpxMulC.comp hhT hTi))
  have hcond := (Primrec.nat_lt.comp hi hd).and (Primrec.nat_lt.comp hc hn)
  have hfn := (Primrec.ite hcond ((Primrec.succ.comp hi).pair (primrec₂_andCode.comp hacc heqAll))
    ((Primrec.succ.comp hi).pair hacc)).to₂
  exact hfn.of_eq fun x sc ↦ by unfold compValidCoordStepC; rfl

private lemma primrec_compValidCoordC :
    Primrec fun x : ℕ × ℕ × ℕ × (List ℕ × ℕ × ℕ) ↦
      compValidCoordC x.1 x.2.1 x.2.2.1 x.2.2.2 := by
  have hfn := Primrec.snd.comp (Primrec.list_foldl
    (Primrec.fst.comp (Primrec.snd.comp (Primrec.snd.comp Primrec.snd)))
    (Primrec.const (0, topCode)) primrec₂_compValidCoordStepC)
  exact hfn.of_eq fun x ↦ by unfold compValidCoordC; rfl

private lemma primrec₂_compValidSubsetStepC :
    Primrec₂ fun (x : ℕ × ℕ × ℕ × (List ℕ × ℕ × ℕ)) (φj : ℕ × ℕ) ↦
      compValidSubsetStepC x.1 x.2.1 x.2.2.1 x.2.2.2 φj.1 φj.2 := by
  let U := ℕ × ℕ × ℕ × (List ℕ × ℕ × ℕ)
  have hk : Primrec fun p : U × (ℕ × ℕ) ↦ p.1.1 := Primrec.fst.comp Primrec.fst
  have hn : Primrec fun p : U × (ℕ × ℕ) ↦ p.1.2.1 :=
    Primrec.fst.comp (Primrec.snd.comp Primrec.fst)
  have hcOff : Primrec fun p : U × (ℕ × ℕ) ↦ p.1.2.2.1 :=
    Primrec.fst.comp (Primrec.snd.comp (Primrec.snd.comp Primrec.fst))
  have hs : Primrec fun p : U × (ℕ × ℕ) ↦ p.1.2.2.2 :=
    Primrec.snd.comp (Primrec.snd.comp (Primrec.snd.comp Primrec.fst))
  have hd := Primrec.list_length.comp (Primrec.fst.comp hs)
  have hD := Primrec.fst.comp (Primrec.snd.comp hs)
  have hm := Primrec.snd.comp (Primrec.snd.comp hs)
  have heT := primrec₂_expsBox.comp hd hD
  have heTU := primrec_expsBoxTU.comp (hd.pair (hD.pair hm))
  have hltu := Primrec.list_length.comp heTU
  have hhOff := Primrec.nat_add.comp hcOff (Primrec.nat_mul.comp (Primrec.const 2) hltu)
  have hgBase := Primrec.nat_add.comp hhOff
    (Primrec.nat_mul.comp (Primrec.const 2) (Primrec.list_length.comp heT))
  have hkTU := Primrec.nat_add.comp hk
    (Primrec.nat_mul.comp (Primrec.const 2) (Primrec.succ.comp hd))
  have hφ : Primrec fun p : U × (ℕ × ℕ) ↦ p.2.1 := Primrec.fst.comp Primrec.snd
  have hj : Primrec fun p : U × (ℕ × ℕ) ↦ p.2.2 := Primrec.snd.comp Primrec.snd
  have hgjOff := Primrec.nat_add.comp hgBase
    (Primrec.nat_mul.comp (Primrec.nat_mul.comp (Primrec.const 2) hj) hltu)
  have hgj := primrec_evalCpxPolyC.comp (((Primrec.succ.comp hd).pair (hgjOff.pair hk)).pair heTU)
  have hhT := primrec_evalCpxPolyC.comp ((hd.pair (hhOff.pair hk)).pair heT)
  have hzjIdx := Primrec.nat_add.comp hkTU (Primrec.nat_mul.comp (Primrec.const 2) hj)
  have hzj := (gPrimrec_varC.comp hzjIdx).pair (gPrimrec_varC.comp (Primrec.succ.comp hzjIdx))
  have hthen := primrec₂_andCode.comp hφ (primrec₂_cpxEqC.comp (gPrimrec₂_cpxMulC.comp hhT hzj) hgj)
  exact (Primrec.ite (Primrec.nat_lt.comp hj hn) hthen hφ).to₂

private lemma primrec_compValidSubsetC :
    Primrec fun x : (ℕ × ℕ) × (List QIPoly × (ℕ × (List ℕ × ℕ × ℕ))) ↦
      compValidSubsetC x.1.1 x.1.2 x.2.1 x.2.2.1 x.2.2.2 := by
  let U := (ℕ × ℕ) × (List QIPoly × (ℕ × (List ℕ × ℕ × ℕ)))
  have hk : Primrec fun x : U ↦ x.1.1 := Primrec.fst.comp Primrec.fst
  have hn : Primrec fun x : U ↦ x.1.2 := Primrec.snd.comp Primrec.fst
  have hP : Primrec fun x : U ↦ x.2.1 := Primrec.fst.comp Primrec.snd
  have hcOff : Primrec fun x : U ↦ x.2.2.1 := Primrec.fst.comp (Primrec.snd.comp Primrec.snd)
  have hs : Primrec fun x : U ↦ x.2.2.2 := Primrec.snd.comp (Primrec.snd.comp Primrec.snd)
  have hd := Primrec.list_length.comp (Primrec.fst.comp hs)
  have hD := Primrec.fst.comp (Primrec.snd.comp hs)
  have hm := Primrec.snd.comp (Primrec.snd.comp hs)
  have heT := primrec₂_expsBox.comp hd hD
  have heTU := primrec_expsBoxTU.comp (hd.pair (hD.pair hm))
  have hhOff := Primrec.nat_add.comp hcOff
    (Primrec.nat_mul.comp (Primrec.const 2) (Primrec.list_length.comp heTU))
  have h2d1 := Primrec.nat_mul.comp (Primrec.const 2) (Primrec.succ.comp hd)
  have hkTU := Primrec.nat_add.comp hk h2d1
  have hFTU := primrec_evalCpxPolyC.comp (((Primrec.succ.comp hd).pair (hcOff.pair hk)).pair heTU)
  have hhT := primrec_evalCpxPolyC.comp ((hd.pair (hhOff.pair hk)).pair heT)
  have hzInV := gPrimrec_varietyFormulaC.comp ((hn.pair hkTU).pair hP)
  have hzEqG := Primrec.list_foldl (Primrec.list_range.comp hn) (Primrec.const topCode)
    (primrec₂_compValidSubsetStepC.comp ((hk.pair (hn.pair (hcOff.pair hs))).comp Primrec.fst)
      Primrec.snd).to₂
  exact gPrimrec₂_iterAllC.comp h2d1
    (primrec₂_impCode.comp (primrec₂_andCode.comp (primrec_cpxZeroC.comp hFTU)
      (primrec_negCode.comp (primrec_cpxZeroC.comp hhT)))
      (gPrimrec₂_iterExC.comp (Primrec.nat_mul.comp (Primrec.const 2) hn)
        (primrec₂_andCode.comp hzInV hzEqG)))

private lemma primrec_compValidLocalC :
    Primrec fun x : ℕ × ℕ × ℕ × (List ℕ × ℕ × ℕ) ↦
      compValidLocalC x.1 x.2.1 x.2.2.1 x.2.2.2 := by
  let U := ℕ × ℕ × ℕ × (List ℕ × ℕ × ℕ)
  have hk : Primrec fun x : U ↦ x.1 := Primrec.fst
  have hn : Primrec fun x : U ↦ x.2.1 := Primrec.fst.comp Primrec.snd
  have hcOff : Primrec fun x : U ↦ x.2.2.1 := Primrec.fst.comp (Primrec.snd.comp Primrec.snd)
  have hs : Primrec fun x : U ↦ x.2.2.2 := Primrec.snd.comp (Primrec.snd.comp Primrec.snd)
  have hcoords := Primrec.fst.comp hs
  have hd := Primrec.list_length.comp hcoords
  have h2d := Primrec.nat_mul.comp (Primrec.const 2) hd
  have h2n := Primrec.nat_mul.comp (Primrec.const 2) hn
  have h2n1 := Primrec.succ.comp h2n
  have hkx := Primrec.nat_add.comp hk h2n1
  have hkxz := Primrec.nat_add.comp hkx h2d
  have hkxzy := Primrec.nat_add.comp hkxz h2n
  have hx0W := primrec_memClosureCC.comp ((hkx.pair (hn.pair (hcOff.pair hk))).pair hs)
  have hx0T := gPrimrec₂_unitTorusFormulaC.comp hk hn
  have hdel := gPrimrec₂_ltC.comp (Primrec.const gZeroC)
    (gPrimrec_varC.comp (Primrec.nat_add.comp hk h2n))
  have hzT := gPrimrec₂_unitTorusFormulaC.comp hkx hd
  have hdist := gPrimrec₂_ltC.comp
    (primrec_sumSqCoordProjC.comp ((hn.pair (hd.pair (hk.pair hkx))).pair hcoords))
    (gPrimrec_varC.comp (Primrec.nat_add.comp hk h2n))
  have hyW := primrec_memClosureCC.comp ((hkxzy.pair (hn.pair (hcOff.pair hkxz))).pair hs)
  have hyT := gPrimrec₂_unitTorusFormulaC.comp hkxz hn
  have hyp := primrec_projEqCoordProjC.comp ((hn.pair (hd.pair (hkxz.pair hkx))).pair hcoords)
  have hexy :=
    gPrimrec₂_iterExC.comp h2n (primrec₂_andCode.comp (primrec₂_andCode.comp hyW hyT) hyp)
  have hallz := gPrimrec₂_iterAllC.comp h2d
    (primrec₂_impCode.comp (primrec₂_andCode.comp hzT hdist) hexy)
  exact gPrimrec₂_iterExC.comp h2n1
    (primrec₂_andCode.comp (primrec₂_andCode.comp (primrec₂_andCode.comp hx0W hx0T) hdel) hallz)

private lemma primrec_compValidC :
    Primrec fun x : (ℕ × ℕ) × (List QIPoly × (ℕ × (List ℕ × ℕ × ℕ))) ↦
      compValidC x.1.1 x.1.2 x.2.1 x.2.2.1 x.2.2.2 := by
  let U := (ℕ × ℕ) × (List QIPoly × (ℕ × (List ℕ × ℕ × ℕ)))
  have hk : Primrec fun x : U ↦ x.1.1 := Primrec.fst.comp Primrec.fst
  have hn : Primrec fun x : U ↦ x.1.2 := Primrec.snd.comp Primrec.fst
  have hcOff : Primrec fun x : U ↦ x.2.2.1 := Primrec.fst.comp (Primrec.snd.comp Primrec.snd)
  have hs : Primrec fun x : U ↦ x.2.2.2 := Primrec.snd.comp (Primrec.snd.comp Primrec.snd)
  have hcore := primrec_compValidCoreC.comp (hk.pair (hcOff.pair hs))
  have hcoord := primrec_compValidCoordC.comp (hk.pair (hn.pair (hcOff.pair hs)))
  have hsubV := primrec_compValidSubsetC
  have hloc := primrec_compValidLocalC.comp (hk.pair (hn.pair (hcOff.pair hs)))
  exact primrec₂_andCode.comp
    (primrec₂_andCode.comp (primrec₂_andCode.comp hcore hcoord) hsubV) hloc

private lemma primrec₂_totalCompVars : Primrec₂ totalCompVars :=
  (Primrec.list_sum
    (Primrec.list_map Primrec.snd
      (primrec₂_compVarCount.comp (Primrec.fst.comp Primrec.fst) Primrec.snd).to₂)).to₂.of_eq
    fun n specs ↦ (totalCompVars_def n specs).symm

private def posWitnessBodyC (n : ℕ) (P : List QIPoly) (specs : List (List ℕ × ℕ × ℕ)) : ℕ :=
  let K := totalCompVars n specs
  let validAll := (specs.foldl
    (fun (st : ℕ × ℕ) s ↦
      if st.1 + compVarCount n s ≤ K then
        (st.1 + compVarCount n s, andCode st.2 (compValidC K n P st.1 s))
      else (st.1 + compVarCount n s, st.2))
    (0, topCode)).2
  let k_z := K + 2 * n
  let z_V := gVarietyFormulaC n K P
  let z_cov := (specs.foldl
    (fun (st : ℕ × ℕ) s ↦
      if st.1 + compVarCount n s ≤ k_z then
        (st.1 + compVarCount n s, orCode st.2 (memClosureCC k_z n st.1 K s))
      else (st.1 + compVarCount n s, st.2))
    (0, falsumCode)).2
  let coverAll := gIterAllC (2 * n) (impCode z_V z_cov)
  andCode validAll coverAll

private lemma encode_posWitnessBody (n : ℕ) (P : List QIPoly) (specs : List (List ℕ × ℕ × ℕ)) :
    encodeBoundedFormula (posWitnessBody n P specs) = posWitnessBodyC n P specs := by
  let K := totalCompVars n specs
  let k_z := K + 2 * n
  have hval : ∀ (L : List (List ℕ × ℕ × ℕ)) (off : ℕ) (φ : lOring.BoundedFormula Empty K),
      encodeBoundedFormula (L.foldl (fun (st : ℕ × lOring.BoundedFormula Empty K) s ↦
        if hst : st.1 + compVarCount n s ≤ K then
          (st.1 + compVarCount n s, st.2 ⊓ compValidFormula (k := K) n P st.1 s hst)
        else (st.1 + compVarCount n s, st.2)) (off, φ)).2 =
      (L.foldl (fun (st : ℕ × ℕ) s ↦
        if st.1 + compVarCount n s ≤ K then
          (st.1 + compVarCount n s, andCode st.2 (compValidC K n P st.1 s))
        else (st.1 + compVarCount n s, st.2)) (off, encodeBoundedFormula φ)).2 := by
    intro L
    induction L with
    | nil => intro _ _; rfl
    | cons s ss ih =>
      intro off φ
      simp only [List.foldl_cons]
      split_ifs with hst
      · rw [ih (off + compVarCount n s)]
        rw [encodeBoundedFormula_inf, encode_compValidFormula]
      · exact ih (off + compVarCount n s) φ
  have hcov : ∀ (L : List (List ℕ × ℕ × ℕ)) (off : ℕ) (φ : lOring.BoundedFormula Empty k_z),
      encodeBoundedFormula (L.foldl (fun (st : ℕ × lOring.BoundedFormula Empty k_z) s ↦
        if hst : st.1 + compVarCount n s ≤ k_z then
          (st.1 + compVarCount n s,
            st.2 ⊔ memClosureCFormula (k := k_z) n st.1 K s hst (by omega))
        else (st.1 + compVarCount n s, st.2)) (off, φ)).2 =
      (L.foldl (fun (st : ℕ × ℕ) s ↦
        if st.1 + compVarCount n s ≤ k_z then
          (st.1 + compVarCount n s, orCode st.2 (memClosureCC k_z n st.1 K s))
        else (st.1 + compVarCount n s, st.2)) (off, encodeBoundedFormula φ)).2 := by
    intro L
    induction L with
    | nil => intro _ _; rfl
    | cons s ss ih =>
      intro off φ
      simp only [List.foldl_cons]
      split_ifs with hst
      · rw [ih (off + compVarCount n s)]
        rw [encodeBoundedFormula_sup, encode_memClosureCFormula]
      · exact ih (off + compVarCount n s) φ
  rw [posWitnessBody_def]
  unfold posWitnessBodyC
  dsimp only []
  rw [encodeBoundedFormula_inf, gEncode_iterAll, encodeBoundedFormula_imp,
    gEncode_varietyFormula]
  congr 1
  · simpa [encodeBoundedFormula_top] using hval specs 0 ⊤
  · congr 2; simpa [encodeBoundedFormula_bot] using hcov specs 0 ⊥

private lemma primrec_posWitnessBodyC :
    Primrec fun x : (ℕ × List QIPoly) × List (List ℕ × ℕ × ℕ) ↦
      posWitnessBodyC x.1.1 x.1.2 x.2 := by
  let U := (ℕ × List QIPoly) × List (List ℕ × ℕ × ℕ)
  have hn : Primrec fun x : U ↦ x.1.1 := Primrec.fst.comp Primrec.fst
  have hP : Primrec fun x : U ↦ x.1.2 := Primrec.snd.comp Primrec.fst
  have hspecs : Primrec fun x : U ↦ x.2 := Primrec.snd
  have hK := primrec₂_totalCompVars.comp hn hspecs
  have hkz := Primrec.nat_add.comp hK (Primrec.nat_mul.comp (Primrec.const 2) hn)
  have hval : Primrec fun x : U ↦
      (x.2.foldl (fun (st : ℕ × ℕ) s ↦
        if st.1 + compVarCount x.1.1 s ≤ totalCompVars x.1.1 x.2 then
          (st.1 + compVarCount x.1.1 s,
            andCode st.2 (compValidC (totalCompVars x.1.1 x.2) x.1.1 x.1.2 st.1 s))
        else (st.1 + compVarCount x.1.1 s, st.2)) (0, topCode)).2 := by
    have hoff := Primrec.fst.comp (α := U × ((ℕ × ℕ) × (List ℕ × ℕ × ℕ)))
      (Primrec.fst.comp Primrec.snd)
    have hacc := Primrec.snd.comp (α := U × ((ℕ × ℕ) × (List ℕ × ℕ × ℕ)))
      (Primrec.fst.comp Primrec.snd)
    have hs := Primrec.snd.comp (α := U × ((ℕ × ℕ) × (List ℕ × ℕ × ℕ))) Primrec.snd
    have hcv := primrec₂_compVarCount.comp (hn.comp Primrec.fst) hs
    have hnxt := Primrec.nat_add.comp hoff hcv
    have hcvf := primrec_compValidC.comp
      (((hK.comp Primrec.fst).pair (hn.comp Primrec.fst)).pair
        ((hP.comp Primrec.fst).pair (hoff.pair hs)))
    have hstep : Primrec₂ fun (x : U) (st : (ℕ × ℕ) × (List ℕ × ℕ × ℕ)) ↦
        if st.1.1 + compVarCount x.1.1 st.2 ≤ totalCompVars x.1.1 x.2 then
          (st.1.1 + compVarCount x.1.1 st.2,
            andCode st.1.2 (compValidC (totalCompVars x.1.1 x.2) x.1.1 x.1.2 st.1.1 st.2))
        else (st.1.1 + compVarCount x.1.1 st.2, st.1.2) :=
      (Primrec.ite (Primrec.nat_le.comp hnxt (hK.comp Primrec.fst))
        (hnxt.pair (primrec₂_andCode.comp hacc hcvf)) (hnxt.pair hacc)).to₂
    exact Primrec.snd.comp (Primrec.list_foldl hspecs (Primrec.const (0, topCode)) hstep)
  have hcov : Primrec fun x : U ↦
      (x.2.foldl (fun (st : ℕ × ℕ) s ↦
        if st.1 + compVarCount x.1.1 s ≤ totalCompVars x.1.1 x.2 + 2 * x.1.1 then
          (st.1 + compVarCount x.1.1 s,
            orCode st.2
              (memClosureCC (totalCompVars x.1.1 x.2 + 2 * x.1.1) x.1.1 st.1
                (totalCompVars x.1.1 x.2) s))
        else (st.1 + compVarCount x.1.1 s, st.2)) (0, falsumCode)).2 := by
    have hoff := Primrec.fst.comp (α := U × ((ℕ × ℕ) × (List ℕ × ℕ × ℕ)))
      (Primrec.fst.comp Primrec.snd)
    have hacc := Primrec.snd.comp (α := U × ((ℕ × ℕ) × (List ℕ × ℕ × ℕ)))
      (Primrec.fst.comp Primrec.snd)
    have hs := Primrec.snd.comp (α := U × ((ℕ × ℕ) × (List ℕ × ℕ × ℕ))) Primrec.snd
    have hcv := primrec₂_compVarCount.comp (hn.comp Primrec.fst) hs
    have hnxt := Primrec.nat_add.comp hoff hcv
    have hmc := primrec_memClosureCC.comp
      (((hkz.comp Primrec.fst).pair ((hn.comp Primrec.fst).pair
        (hoff.pair (hK.comp Primrec.fst)))).pair hs)
    have hstep : Primrec₂ fun (x : U) (st : (ℕ × ℕ) × (List ℕ × ℕ × ℕ)) ↦
        if st.1.1 + compVarCount x.1.1 st.2 ≤ totalCompVars x.1.1 x.2 + 2 * x.1.1 then
          (st.1.1 + compVarCount x.1.1 st.2,
            orCode st.1.2
              (memClosureCC (totalCompVars x.1.1 x.2 + 2 * x.1.1) x.1.1 st.1.1
                (totalCompVars x.1.1 x.2) st.2))
        else (st.1.1 + compVarCount x.1.1 st.2, st.1.2) :=
      (Primrec.ite (Primrec.nat_le.comp hnxt (hkz.comp Primrec.fst))
        (hnxt.pair (primrec₂_orCode.comp hacc hmc)) (hnxt.pair hacc)).to₂
    exact Primrec.snd.comp (Primrec.list_foldl hspecs (Primrec.const (0, falsumCode)) hstep)
  have hzV := gPrimrec_varietyFormulaC.comp ((hn.pair hK).pair hP)
  have hall := gPrimrec₂_iterAllC.comp (Primrec.nat_mul.comp (Primrec.const 2) hn)
    (primrec₂_impCode.comp hzV hcov)
  exact primrec₂_andCode.comp hval hall

private def posWitnessSentenceC (n : ℕ) (P : List QIPoly)
    (specs : List (List ℕ × ℕ × ℕ)) : ℕ :=
  if specs.all (validCompSpecBool n) then
    gIterExC (totalCompVars n specs) (posWitnessBodyC n P specs)
  else falsumCode

private lemma encode_posWitnessSentence (n : ℕ) (P : List QIPoly)
    (specs : List (List ℕ × ℕ × ℕ)) :
    encodeSentence (posWitnessSentence n P specs) = posWitnessSentenceC n P specs := by
  rw [posWitnessSentence_def]
  unfold posWitnessSentenceC
  split_ifs with h
  · rw [gEncode_iterEx0, encode_posWitnessBody]
  · rw [encodeSentence_def, encodeFormula_def, encodeBoundedFormula_bot]

/-- Primitive recursiveness of `encodeSentence (posWitnessSentence x.1.1 x.1.2 x.2)`. -/
theorem primrec_encode_posWitnessSentence :
    Primrec fun x : (ℕ × List QIPoly) × List (List ℕ × ℕ × ℕ) ↦
      encodeSentence (posWitnessSentence x.1.1 x.1.2 x.2) := by
  have hvalid : Primrec fun x : (ℕ × List QIPoly) × List (List ℕ × ℕ × ℕ) ↦
      x.2.all (validCompSpecBool x.1.1) :=
    Primrec.list_all Primrec.snd
      (primrec₂_validCompSpecBool.comp
        (Primrec.fst.comp (Primrec.fst.comp Primrec.fst)) Primrec.snd).to₂
  have hfn : Primrec fun x : (ℕ × List QIPoly) × List (List ℕ × ℕ × ℕ) ↦
      posWitnessSentenceC x.1.1 x.1.2 x.2 :=
    Primrec.ite (Primrec.eq.comp hvalid (Primrec.const true))
      (gPrimrec₂_iterExC.comp
        (primrec₂_totalCompVars.comp (Primrec.fst.comp Primrec.fst) Primrec.snd)
        primrec_posWitnessBodyC)
      (Primrec.const falsumCode)
  exact hfn.of_eq fun x ↦ by
    simpa [posWitnessSentenceC] using (encode_posWitnessSentence x.1.1 x.1.2 x.2).symm

end GeneralGödelEncodings

end Papers.arxiv_2409_12867

end
