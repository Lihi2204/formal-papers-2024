module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Wen Zhang, Aurojit Panda, Mooly Sagiv,
   Scott Shenker, "A Decidable Case of Query Determinacy: Project-Select Views",
   arXiv:2411.08874v1, https://arxiv.org/abs/2411.08874v1. Original paper copyright (c) 2024 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import «Papers».arxiv_2411_08874.ProblemCoding
public import CslibFrontier.Foundations.Computability.ComputablePred
public import CslibFrontier.Logics.FirstOrder.Trakhtenbrot.Sentence
import CslibFrontier.Logics.FirstOrder.EhrenfeuchtFraisse.Monadic

/-!
# Decidability of Project-Select View Determinacy (Corollary 2 of `arXiv:2411.08874`)

This module proves Corollary 2 (`main.tex`, lines 245–249) and the
two concrete consequences discussed immediately after it (lines 251–254):

1. **Primitive recursive reduction (`primrec_detSentence`)**: the syntactic translation
   `PSDetProblem.detSentence : PSDetProblem L → L.Sentence` is primitive recursive (hence
   computable) for any first-order language `L` with primcodable function and relation symbols
   (with primitive recursive arity projections).
2. **Corollary 2 (`computablePred_determinesInTheory`, `computablePred_finiteDeterminesInTheory`,
   `computablePred_determinesInModel`, `computablePred_determinesInModel_of_isComplete`)**:
   if validity in a first-order theory `T` (or truth in a structure `M`) is Turing-decidable
   (`ComputablePred`), then project-select view / PSJ query determinacy (both unrestricted and
   finite) is Turing-decidable (`ComputablePred`).
3. **Quantifier-free satisfiability reduction (`computablePred_determinesInTheory_of_qfSat`,
   lines 253–254)**: when all selection predicates are quantifier-free, decidability of
   quantifier-free satisfiability in `T` already implies decidability of query determinacy.
4. **Pure-equality and monadic decidability (`computablePred_determinesInTheory_empty`,
   `computablePred_determinesInTheory_monadic`, line 251)**: over pure equality
   (`FirstOrder.Language.empty`, Bradley & Manna §9) — and more generally any finite monadic
   relational language — query determinacy is unconditionally Turing-decidable (`ComputablePred`),
   proved by combining our reduction with `CslibFrontier`'s monadic finite-model theorem
   (`Cslib.Logic.FO.Monadic.exists_fin_realize`) and monadic finite-validity decision theorem
   (`FirstOrder.Language.Sentence.computablePred_finValid_of_monadic`).

## Main results

* `Papers.«arxiv-2411.08874».primrec_detSentence`
* `Papers.«arxiv-2411.08874».computablePred_determinesInTheory`
* `Papers.«arxiv-2411.08874».computablePred_finiteDeterminesInTheory`
* `Papers.«arxiv-2411.08874».computablePred_determinesInModel`
* `Papers.«arxiv-2411.08874».computablePred_determinesInModel_of_isComplete`
* `Papers.«arxiv-2411.08874».computablePred_determinesInTheory_of_qfSat`
* `Papers.«arxiv-2411.08874».computablePred_determinesInTheory_monadic`
* `Papers.«arxiv-2411.08874».computablePred_determinesInTheory_empty`
-/

public section

namespace Papers.arxiv_2411_08874

open FirstOrder FirstOrder.Language Encodable

/-! ### Code-level translation for `detSentence` and proof of `Primrec` -/

section DetSentencePrimrec

variable {L : FirstOrder.Language.{0, 0}}

/-- Raw index remapping matching `updateColIndex` at relation `i` with offset `off`, arity `a`,
and total column count `total`. -/
@[expose]
def rawUpdateCol (total off a k : ℕ) : ℕ :=
  if off ≤ k ∧ k < off + a then total + (k - off) else k

/-- Code-level translation of `detSentenceFor` on a raw specification `s : PSDetSpec L` at
relation index `i : ℕ`. -/
def detSentenceForCode [Encodable (Σ l, L.Functions l)] [Encodable (Σ l, L.Relations l)]
    (s : PSDetSpec L) (i : ℕ) : ℕ :=
  let total := s.arities.sum
  let a := (s.arities[i]?).getD 0
  let off := colOffset s.arities i
  let vs := (s.views[i]?).getD []
  let psiCode :=
    codeInf (relabelBFCode (total + a) (rawUpdateCol total off a) (codeBF s.query.pred))
      (codeBigConj (s.query.proj.map fun p ↦
        let k := colOffset s.arities p.1 + p.2
        codeBoundVarEq (rawUpdateCol total off a k) k))
  let branches := vs.map fun v ↦
    let phiCode :=
      codeInf (relabelBFCode (total + a) (fun c ↦ total + c) (codeBF v.pred))
        (codeBigConj (v.proj.map fun c ↦ codeBoundVarEq (total + c) (off + c)))
    codeInf (relabelBFCode total (fun c ↦ off + c) (codeBF v.pred))
      (codeAllN a (codeImp phiCode psiCode))
  codeAllN total (codeImp (relabelBFCode total id (codeBF s.query.pred)) (codeBigDisj branches))

/-- Code-level translation of `detSentence` on a raw specification `s : PSDetSpec L`. -/
def detSentenceCode [Encodable (Σ l, L.Functions l)] [Encodable (Σ l, L.Relations l)]
    (s : PSDetSpec L) : ℕ :=
  codeBigConj ((List.range s.arities.length).map (detSentenceForCode s))

/-- `detSentenceForCode` agrees exactly with `codeBF (inst.detSentenceFor i)`. -/
theorem codeBF_detSentenceFor [Encodable (Σ l, L.Functions l)] [Encodable (Σ l, L.Relations l)]
    (inst : PSDetProblem L) (i : Fin inst.arities.length) :
    codeBF (inst.detSentenceFor i) = detSentenceForCode inst.toPSDetSpec i.1 := by
  unfold PSDetProblem.detSentenceFor detSentenceForCode
  have ha : (inst.arities[i.1]?).getD 0 = inst.arities[i] := by
    rw [List.getElem?_eq_getElem i.2, Option.getD_some, Fin.getElem_fin]
  have hvs : (inst.views[i.1]?).getD [] = inst.viewsAt i := by
    have hlen := ((PSDetSpec.isWellFormed_iff _).1 inst.wf).1
    rw [List.getElem?_eq_getElem (by omega), Option.getD_some]
    rfl
  rw [ha, hvs, codeBF_alls, codeBF_imp,
    codeBF_relabelToBound id id (fun _ ↦ rfl), codeBF_bigDisj]
  congr 2
  apply congrArg codeBigDisj
  rw [List.map_map, List.map_attach_eq_pmap]
  apply List.ext_getElem (by simp)
  intro j h1 h2
  simp only [List.getElem_pmap, List.getElem_map, Function.comp_apply]
  let v := (inst.viewsAt i)[j]'(by simpa using h2)
  have hv : v ∈ inst.viewsAt i := List.getElem_mem (by simpa using h2)
  change codeBF (inst.viewBranch i v hv) = _
  unfold PSDetProblem.viewBranch PSDetProblem.phiFormula PSDetProblem.psiFormula
  rw [codeBF_inf, codeBF_allN, codeBF_imp, codeBF_inf, codeBF_inf,
    codeBF_relabelToBound (colIndex inst.arities i) (fun c ↦ colOffset inst.arities i.1 + c)
      (fun c ↦ (colIndex_val inst.arities i c).symm),
    codeBF_relabelToBound (Fin.natAdd inst.arities.sum) (fun c ↦ inst.arities.sum + c)
      (fun _ ↦ rfl),
    codeBF_relabelToBound (updateColIndex inst.arities i)
      (rawUpdateCol inst.arities.sum (colOffset inst.arities i.1) inst.arities[i])
      (fun k ↦ by
        unfold updateColIndex rawUpdateCol
        split_ifs <;> simp),
    codeBF_bigConj, codeBF_bigConj]
  have hphi_list :
      ((v.proj.attach.map fun ⟨c, hc⟩ ↦
        let cf : Fin inst.arities[i] := ⟨c, inst.view_proj_lt i hv hc⟩
        boundVarEq (L := L) (Fin.natAdd inst.arities.sum cf)
          (Fin.castAdd inst.arities[i] (colIndex inst.arities i cf))).map codeBF) =
      v.proj.map (fun c ↦
        codeBoundVarEq (inst.arities.sum + c) (colOffset inst.arities i.1 + c)) := by
    rw [List.map_map]
    apply List.ext_getElem (by simp)
    intro idx h1' h2'
    simp only [List.getElem_map, List.getElem_attach, Function.comp_apply, codeBF_boundVarEq,
      Fin.val_natAdd, Fin.val_castAdd, colIndex_val]
  have hpsi_list :
      ((inst.query.proj.attach.map fun ⟨p, hp⟩ ↦
        let hlt := inst.query_proj_lt hp
        let k := colIndex inst.arities ⟨p.1, hlt.1⟩ ⟨p.2, hlt.2⟩
        boundVarEq (L := L) (updateColIndex inst.arities i k)
          (Fin.castAdd inst.arities[i] k)).map codeBF) =
      inst.query.proj.map (fun p ↦
        let k := colOffset inst.arities p.1 + p.2
        codeBoundVarEq
          (rawUpdateCol inst.arities.sum (colOffset inst.arities i.1) inst.arities[i] k) k) := by
    rw [List.map_map]
    apply List.ext_getElem (by simp)
    intro idx h1' h2'
    simp only [List.getElem_map, List.getElem_attach, Function.comp_apply, codeBF_boundVarEq,
      Fin.val_castAdd, colIndex_val]
    congr 1
    unfold updateColIndex rawUpdateCol
    simp only [colIndex_val]
    split_ifs <;> simp
  rw [hphi_list, hpsi_list]

/-- `detSentenceCode` agrees exactly with `codeBF inst.detSentence`. -/
theorem codeBF_detSentence [Encodable (Σ l, L.Functions l)] [Encodable (Σ l, L.Relations l)]
    (inst : PSDetProblem L) :
    codeBF inst.detSentence = detSentenceCode inst.toPSDetSpec := by
  unfold PSDetProblem.detSentence detSentenceCode
  rw [codeBF_bigConj, List.map_map]
  congr 1
  apply List.ext_getElem (by simp)
  intro idx h1 h2
  simp only [List.getElem_map, List.getElem_finRange, Fin.cast_mk, List.getElem_range,
    Function.comp_apply]
  exact codeBF_detSentenceFor inst ⟨idx, by simpa using h2⟩

/-- `rawUpdateCol` is primitive recursive in `(total, off, a)` and `k`. -/
private theorem primrec_rawUpdateCol :
    Primrec₂ (fun (p : (ℕ × ℕ) × ℕ) (k : ℕ) ↦ rawUpdateCol p.1.1 p.1.2 p.2 k) := by
  have htotal : Primrec (fun x : ((ℕ × ℕ) × ℕ) × ℕ ↦ x.1.1.1) :=
    Primrec.fst.comp (Primrec.fst.comp Primrec.fst)
  have hoff : Primrec (fun x : ((ℕ × ℕ) × ℕ) × ℕ ↦ x.1.1.2) :=
    Primrec.snd.comp (Primrec.fst.comp Primrec.fst)
  have ha : Primrec (fun x : ((ℕ × ℕ) × ℕ) × ℕ ↦ x.1.2) :=
    Primrec.snd.comp Primrec.fst
  have hk : Primrec (fun x : ((ℕ × ℕ) × ℕ) × ℕ ↦ x.2) := Primrec.snd
  have hcond : PrimrecPred (fun x : ((ℕ × ℕ) × ℕ) × ℕ ↦
      x.1.1.2 ≤ x.2 ∧ x.2 < x.1.1.2 + x.1.2) :=
    PrimrecPred.and (Primrec.nat_le.comp hoff hk)
      (Primrec.nat_lt.comp hk (Primrec.nat_add.comp hoff ha))
  exact Primrec.ite hcond
    (Primrec.nat_add.comp htotal (Primrec.nat_sub.comp hk hoff)) hk

/-- `colOffset` is primitive recursive. -/
private theorem primrec_colOffset : Primrec₂ colOffset :=
  Primrec.list_sum (Primrec.list_take.comp Primrec.snd Primrec.fst)

variable (L)

/-- `detSentenceCode` is primitive recursive on `PSDetSpec L`. -/
theorem primrec_detSentenceCode [Primcodable (Σ l, L.Functions l)]
    [Primcodable (Σ l, L.Relations l)]
    (hf : Primrec (Sigma.fst : (Σ l, L.Functions l) → ℕ))
    (hr : Primrec (Sigma.fst : (Σ l, L.Relations l) → ℕ)) :
    let _ : Primcodable (PSDetSpec L) := primcodablePSDetSpec L hf hr
    Primrec (detSentenceCode (L := L)) := by
  let _ : Primcodable (L.Formula ℕ) := primcodableBoundedFormula L hf hr
  let _ : Primcodable (PSViewSpec L) := primcodablePSViewSpec L hf hr
  let _ : Primcodable (PSJQuerySpec L) := primcodablePSJQuerySpec L hf hr
  let _ : Primcodable (PSDetSpec L) := primcodablePSDetSpec L hf hr
  have harities : Primrec (fun s : PSDetSpec L ↦ s.arities) := primrec_psDetSpec_arities L hf hr
  have hviews : Primrec (fun s : PSDetSpec L ↦ s.views) := primrec_psDetSpec_views L hf hr
  have hquery : Primrec (fun s : PSDetSpec L ↦ s.query) := primrec_psDetSpec_query L hf hr
  have hvproj : Primrec (fun v : PSViewSpec L ↦ v.proj) := primrec_psViewSpec_proj L hf hr
  have hvpred : Primrec (fun v : PSViewSpec L ↦ codeBF v.pred) :=
    primrec_psViewSpec_codePred L hf hr
  have hqproj : Primrec (fun q : PSJQuerySpec L ↦ q.proj) := primrec_psJQuerySpec_proj L hf hr
  have hqpred : Primrec (fun q : PSJQuerySpec L ↦ codeBF q.pred) :=
    primrec_psJQuerySpec_codePred L hf hr
  -- Prove `Primrec₂ detSentenceForCode`.
  have hfor : Primrec₂ (detSentenceForCode (L := L)) := by
    have htotal : Primrec (fun x : PSDetSpec L × ℕ ↦ x.1.arities.sum) :=
      Primrec.list_sum (harities.comp Primrec.fst)
    have ha : Primrec (fun x : PSDetSpec L × ℕ ↦ (x.1.arities[x.2]?).getD 0) :=
      Primrec.option_getD.comp
        (Primrec.list_getElem?.comp (harities.comp Primrec.fst) Primrec.snd) (Primrec.const 0)
    have hoff : Primrec (fun x : PSDetSpec L × ℕ ↦ colOffset x.1.arities x.2) :=
      primrec_colOffset.comp (harities.comp Primrec.fst) Primrec.snd
    have hvs : Primrec (fun x : PSDetSpec L × ℕ ↦ (x.1.views[x.2]?).getD []) :=
      Primrec.option_getD.comp
        (Primrec.list_getElem?.comp (hviews.comp Primrec.fst) Primrec.snd) (Primrec.const [])
    have hparam : Primrec (fun x : PSDetSpec L × ℕ ↦
        ((x.1.arities.sum, colOffset x.1.arities x.2), (x.1.arities[x.2]?).getD 0)) :=
      Primrec.pair (Primrec.pair htotal hoff) ha
    have hrelabel_upd := primrec_relabelBFCode (Primrec.nat_add.comp htotal ha)
      (primrec_rawUpdateCol.comp (hparam.comp Primrec.fst) Primrec.snd).to₂
    have hpsi : Primrec (fun x : PSDetSpec L × ℕ ↦
        let total := x.1.arities.sum
        let a := (x.1.arities[x.2]?).getD 0
        let off := colOffset x.1.arities x.2
        codeInf (relabelBFCode (total + a) (rawUpdateCol total off a) (codeBF x.1.query.pred))
          (codeBigConj (x.1.query.proj.map fun p ↦
            let k := colOffset x.1.arities p.1 + p.2
            codeBoundVarEq (rawUpdateCol total off a k) k))) := by
      have hpart1 := hrelabel_upd.comp Primrec.id (hqpred.comp (hquery.comp Primrec.fst))
      have hpart2 : Primrec (fun x : PSDetSpec L × ℕ ↦
          codeBigConj (x.1.query.proj.map fun p ↦
            let k := colOffset x.1.arities p.1 + p.2
            codeBoundVarEq (rawUpdateCol x.1.arities.sum (colOffset x.1.arities x.2)
              ((x.1.arities[x.2]?).getD 0) k) k)) := by
        refine primrec_codeBigConj.comp
          (Primrec.list_map (hqproj.comp (hquery.comp Primrec.fst)) ?_)
        have hk : Primrec (fun y : (PSDetSpec L × ℕ) × (ℕ × ℕ) ↦
            colOffset y.1.1.arities y.2.1 + y.2.2) :=
          Primrec.nat_add.comp
            (primrec_colOffset.comp (harities.comp (Primrec.fst.comp Primrec.fst))
              (Primrec.fst.comp Primrec.snd))
            (Primrec.snd.comp Primrec.snd)
        exact primrec_codeBoundVarEq.comp
          (primrec_rawUpdateCol.comp (hparam.comp Primrec.fst) hk) hk
      exact primrec_codeInf.comp hpart1 hpart2
    have hrelabel_natAdd := primrec_relabelBFCode (Primrec.nat_add.comp htotal ha)
      (Primrec.nat_add.comp (htotal.comp Primrec.fst) Primrec.snd).to₂
    have hrelabel_off := primrec_relabelBFCode htotal
      (Primrec.nat_add.comp (hoff.comp Primrec.fst) Primrec.snd).to₂
    have hrelabel_id := primrec_relabelBFCode htotal Primrec₂.right
    have hbranches : Primrec (fun x : PSDetSpec L × ℕ ↦
        let total := x.1.arities.sum
        let a := (x.1.arities[x.2]?).getD 0
        let off := colOffset x.1.arities x.2
        let psiCode :=
          codeInf (relabelBFCode (total + a) (rawUpdateCol total off a) (codeBF x.1.query.pred))
            (codeBigConj (x.1.query.proj.map fun p ↦
              let k := colOffset x.1.arities p.1 + p.2
              codeBoundVarEq (rawUpdateCol total off a k) k))
        ((x.1.views[x.2]?).getD []).map fun v ↦
          let phiCode :=
            codeInf (relabelBFCode (total + a) (fun c ↦ total + c) (codeBF v.pred))
              (codeBigConj (v.proj.map fun c ↦ codeBoundVarEq (total + c) (off + c)))
          codeInf (relabelBFCode total (fun c ↦ off + c) (codeBF v.pred))
            (codeAllN a (codeImp phiCode psiCode))) := by
      refine Primrec.list_map hvs ?_
      have hphi : Primrec (fun y : (PSDetSpec L × ℕ) × PSViewSpec L ↦
          codeInf (relabelBFCode (y.1.1.arities.sum + (y.1.1.arities[y.1.2]?).getD 0)
              (fun c ↦ y.1.1.arities.sum + c) (codeBF y.2.pred))
            (codeBigConj (y.2.proj.map fun c ↦
              codeBoundVarEq (y.1.1.arities.sum + c) (colOffset y.1.1.arities y.1.2 + c)))) := by
        have hp1 := hrelabel_natAdd.comp Primrec.fst (hvpred.comp Primrec.snd)
        have hp2 : Primrec (fun y : (PSDetSpec L × ℕ) × PSViewSpec L ↦
            codeBigConj (y.2.proj.map fun c ↦
              codeBoundVarEq (y.1.1.arities.sum + c) (colOffset y.1.1.arities y.1.2 + c))) :=
          primrec_codeBigConj.comp (Primrec.list_map (hvproj.comp Primrec.snd)
            (primrec_codeBoundVarEq.comp
              (Primrec.nat_add.comp (htotal.comp (Primrec.fst.comp Primrec.fst)) Primrec.snd)
              (Primrec.nat_add.comp (hoff.comp (Primrec.fst.comp Primrec.fst)) Primrec.snd)))
        exact primrec_codeInf.comp hp1 hp2
      exact primrec_codeInf.comp
        (hrelabel_off.comp Primrec.fst (hvpred.comp Primrec.snd))
        (primrec_codeAllN.comp (ha.comp Primrec.fst)
          (primrec_codeImp.comp hphi (hpsi.comp Primrec.fst)))
    exact primrec_codeAllN.comp htotal
      (primrec_codeImp.comp
        (hrelabel_id.comp Primrec.id (hqpred.comp (hquery.comp Primrec.fst)))
        (primrec_codeBigDisj.comp hbranches))
  exact primrec_codeBigConj.comp
    (Primrec.list_map (Primrec.list_range.comp (Primrec.list_length.comp harities)) hfor)

/-- **Primitive recursive reduction (Section 3)**: constructing the determinacy sentence
`inst.detSentence : L.Sentence` from a well-formed `inst : PSDetProblem L` is primitive
recursive under `primcodablePSDetProblem` and `primcodableBoundedFormula`. -/
theorem primrec_detSentence [Primcodable (Σ l, L.Functions l)] [Primcodable (Σ l, L.Relations l)]
    (hf : Primrec (Sigma.fst : (Σ l, L.Functions l) → ℕ))
    (hr : Primrec (Sigma.fst : (Σ l, L.Relations l) → ℕ)) :
    @Primrec (PSDetProblem L) L.Sentence
      (primcodablePSDetProblem L hf hr) (primcodableBoundedFormula L hf hr)
      PSDetProblem.detSentence := by
  let _ : Primcodable (PSDetSpec L) := primcodablePSDetSpec L hf hr
  let _ : Primcodable (PSDetProblem L) := primcodablePSDetProblem L hf hr
  let _ : Primcodable L.Sentence := primcodableBoundedFormula L hf hr
  rw [← Primrec.encode_iff]
  have htoSpec : Primrec (fun inst : PSDetProblem L ↦ inst.toPSDetSpec) :=
    primrec_psDetProblem_toPSDetSpec L hf hr
  exact ((primrec_detSentenceCode L hf hr).comp htoSpec).of_eq fun inst ↦ by
    rw [encode_eq_codeBF L hf hr, codeBF_detSentence]

end DetSentencePrimrec

/-! ### Corollary 2: Decidability of project-select view determinacy -/

section Corollary2

variable (L : FirstOrder.Language.{0, 0})
  [Primcodable (Σ l, L.Functions l)] [Primcodable (Σ l, L.Relations l)]

/-- **Corollary 2** of `arXiv:2411.08874` (theory-level Turing decidability):
for project-select views and a project-select-join query without self-joins, if all selection
predicates lie in a first-order theory `T` for which validity (`T ⊨ᵇ φ`) is decidable
(`ComputablePred`), then query determinacy over `T` is decidable (`ComputablePred`). -/
theorem computablePred_determinesInTheory
    (hf : Primrec (Sigma.fst : (Σ l, L.Functions l) → ℕ))
    (hr : Primrec (Sigma.fst : (Σ l, L.Relations l) → ℕ))
    (T : L.Theory)
    (hvalid : @ComputablePred L.Sentence (primcodableBoundedFormula L hf hr) (fun φ ↦ T ⊨ᵇ φ)) :
    @ComputablePred (PSDetProblem L) (primcodablePSDetProblem L hf hr)
      (fun inst ↦ inst.DeterminesInTheory T) := by
  let _ : Primcodable L.Sentence := primcodableBoundedFormula L hf hr
  let _ : Primcodable (PSDetProblem L) := primcodablePSDetProblem L hf hr
  exact (ComputablePred.comp hvalid (primrec_detSentence L hf hr).to_comp).of_eq fun inst ↦
    (inst.determinesInTheory_iff_models_detSentence T).symm

/-- **Corollary 2 (finite determinacy)**: if validity in `T` is decidable, then finite query
determinacy over `T` is also decidable (`ComputablePred`). -/
theorem computablePred_finiteDeterminesInTheory
    (hf : Primrec (Sigma.fst : (Σ l, L.Functions l) → ℕ))
    (hr : Primrec (Sigma.fst : (Σ l, L.Relations l) → ℕ))
    (T : L.Theory)
    (hvalid : @ComputablePred L.Sentence (primcodableBoundedFormula L hf hr) (fun φ ↦ T ⊨ᵇ φ)) :
    @ComputablePred (PSDetProblem L) (primcodablePSDetProblem L hf hr)
      (fun inst ↦ inst.FiniteDeterminesInTheory T) := by
  let _ : Primcodable L.Sentence := primcodableBoundedFormula L hf hr
  let _ : Primcodable (PSDetProblem L) := primcodablePSDetProblem L hf hr
  exact (ComputablePred.comp hvalid (primrec_detSentence L hf hr).to_comp).of_eq fun inst ↦
    (inst.finiteDeterminesInTheory_iff_models_detSentence T).symm

/-- **Corollary 2 (fixed-model variant)**: if truth of `L`-sentences in a fixed `L`-structure `M`
is decidable (`ComputablePred`), then query determinacy over `M` is decidable. -/
theorem computablePred_determinesInModel
    (hf : Primrec (Sigma.fst : (Σ l, L.Functions l) → ℕ))
    (hr : Primrec (Sigma.fst : (Σ l, L.Relations l) → ℕ))
    (M : Type*) [L.Structure M]
    (hvalid : @ComputablePred L.Sentence (primcodableBoundedFormula L hf hr) (fun φ ↦ M ⊨ φ)) :
    @ComputablePred (PSDetProblem L) (primcodablePSDetProblem L hf hr)
      (fun inst ↦ inst.DeterminesInModel M) := by
  let _ : Primcodable L.Sentence := primcodableBoundedFormula L hf hr
  let _ : Primcodable (PSDetProblem L) := primcodablePSDetProblem L hf hr
  exact (ComputablePred.comp hvalid (primrec_detSentence L hf hr).to_comp).of_eq fun inst ↦
    inst.determinesInModel_iff_realize_detSentence.symm

/-- **Corollary 2 (complete-theory / standard-model variant)**: for any nonempty model `M` of a
complete first-order theory `T` whose validity is decidable (e.g. Presburger arithmetic or real
closed fields), query determinacy over `M` is decidable. -/
theorem computablePred_determinesInModel_of_isComplete
    (hf : Primrec (Sigma.fst : (Σ l, L.Functions l) → ℕ))
    (hr : Primrec (Sigma.fst : (Σ l, L.Relations l) → ℕ))
    {T : L.Theory} (hT : T.IsComplete)
    (M : Type*) [L.Structure M] [M ⊨ T] [Nonempty M]
    (hvalid : @ComputablePred L.Sentence (primcodableBoundedFormula L hf hr) (fun φ ↦ T ⊨ᵇ φ)) :
    @ComputablePred (PSDetProblem L) (primcodablePSDetProblem L hf hr)
      (fun inst ↦ inst.DeterminesInModel M) := by
  let _ : Primcodable L.Sentence := primcodableBoundedFormula L hf hr
  let _ : Primcodable (PSDetProblem L) := primcodablePSDetProblem L hf hr
  exact (ComputablePred.comp hvalid (primrec_detSentence L hf hr).to_comp).of_eq fun inst ↦
    (inst.determinesInModel_iff_models_detSentence_of_isComplete hT M).symm

end Corollary2

/-! ### Quantifier-free satisfiability decidability (`main.tex`, lines 253–254) -/

section QuantifierFreeDecidability

variable {L : FirstOrder.Language.{0, 0}} {α : Type}

/-- Code-level existential quantifier matching `codeBF φ.ex`. -/
@[expose]
def codeEx (c : ℕ) : ℕ := codeNot (codeAll (codeNot c))

/-- Code-level `k`-fold existential quantification matching `codeBF φ.exs`. -/
@[expose]
def codeExN (k c : ℕ) : ℕ := Nat.rec c (fun _ acc ↦ codeEx acc) k

theorem codeBF_exs [Encodable α] [Encodable (Σ l, L.Functions l)]
    [Encodable (Σ l, L.Relations l)] :
    ∀ {n : ℕ} (φ : L.BoundedFormula α n),
      codeBF φ.exs = codeExN n (codeBF φ)
  | 0, _ => rfl
  | k + 1, φ => by
    rw [BoundedFormula.exs, codeBF_exs φ.ex]
    change codeExN k (codeEx (codeBF φ)) = codeEx (codeExN k (codeBF φ))
    generalize codeBF φ = c
    clear φ
    induction k with
    | zero => rfl
    | succ j ih => exact congrArg codeEx ih

theorem primrec_codeEx : Primrec codeEx :=
  primrec_codeNot.comp (primrec_codeAll.comp primrec_codeNot)

theorem primrec_codeExN : Primrec₂ codeExN :=
  (Primrec.nat_rec Primrec.id (primrec_codeEx.comp (Primrec.snd.comp Primrec.snd)).to₂).comp
    Primrec.snd Primrec.fst

/-- Code-level checker for `BoundedFormula.IsQF` (no `.all` nodes anywhere in the formula). -/
def bfCodeIsQF (c : ℕ) : Bool :=
  if hc : c = 0 then true
  else
    let q := (c - 1) / 4
    have hq_lt : q < c := by dsimp only [q]; omega
    if c % 4 = 1 then true
    else if c % 4 = 2 then true
    else if c % 4 = 3 then
      have h1_lt : q.unpair.1 < c := lt_of_le_of_lt
        (by simpa only [Nat.pair_unpair] using Nat.left_le_pair q.unpair.1 q.unpair.2) hq_lt
      have h2_lt : q.unpair.2 < c := lt_of_le_of_lt
        (by simpa only [Nat.pair_unpair] using Nat.right_le_pair q.unpair.1 q.unpair.2) hq_lt
      bfCodeIsQF q.unpair.1 && bfCodeIsQF q.unpair.2
    else
      false
termination_by c

/-- `bfCodeIsQF` agrees with `BoundedFormula.IsQF` on `codeBF φ`. -/
theorem bfCodeIsQF_codeBF [Encodable α] [Encodable (Σ l, L.Functions l)]
    [Encodable (Σ l, L.Relations l)] {n : ℕ} (φ : L.BoundedFormula α n) :
    bfCodeIsQF (codeBF φ) = true ↔ φ.IsQF := by
  induction φ with
  | falsum =>
    rw [codeBF, bfCodeIsQF]
    simp [BoundedFormula.IsQF.falsum]
  | equal t₁ t₂ =>
    rw [codeBF, bfCodeIsQF]
    have hne : 4 * Nat.pair (codeTerm t₁) (codeTerm t₂) + 1 ≠ 0 := by omega
    have hm1 : (4 * Nat.pair (codeTerm t₁) (codeTerm t₂) + 1) % 4 = 1 := by omega
    simp only [hne, ↓reduceDIte, hm1, ↓reduceIte, true_iff]
    exact (BoundedFormula.IsAtomic.equal t₁ t₂).isQF
  | @rel _ ar R ts =>
    rw [codeBF, bfCodeIsQF]
    have hne : 4 * Nat.pair (Encodable.encode (⟨ar, R⟩ : Σ l, L.Relations l))
        (Encodable.encode (List.ofFn fun i : Fin ar ↦ codeTerm (ts i))) + 2 ≠ 0 := by omega
    have hm2 : (4 * Nat.pair (Encodable.encode (⟨ar, R⟩ : Σ l, L.Relations l))
        (Encodable.encode (List.ofFn fun i : Fin ar ↦ codeTerm (ts i))) + 2) % 4 = 2 := by omega
    have h21 : (2 : ℕ) ≠ 1 := by decide
    simp only [hne, ↓reduceDIte, hm2, h21, ↓reduceIte, true_iff]
    exact (BoundedFormula.IsAtomic.rel R ts).isQF
  | imp φ₁ φ₂ ih₁ ih₂ =>
    rw [codeBF, bfCodeIsQF]
    have hne : 4 * Nat.pair (codeBF φ₁) (codeBF φ₂) + 3 ≠ 0 := by omega
    have hm3 : (4 * Nat.pair (codeBF φ₁) (codeBF φ₂) + 3) % 4 = 3 := by omega
    have h31 : (3 : ℕ) ≠ 1 := by decide
    have h32 : (3 : ℕ) ≠ 2 := by decide
    have hdiv : (4 * Nat.pair (codeBF φ₁) (codeBF φ₂) + 3 - 1) / 4 =
        Nat.pair (codeBF φ₁) (codeBF φ₂) := by omega
    simp only [hne, ↓reduceDIte, hm3, h31, h32, ↓reduceIte, hdiv, Nat.unpair_pair,
      Bool.and_eq_true, ih₁, ih₂]
    constructor
    · exact fun ⟨h1, h2⟩ ↦ BoundedFormula.IsQF.imp h1 h2
    · intro h
      cases h with
      | of_isAtomic hat => cases hat
      | imp h1 h2 => exact ⟨h1, h2⟩
  | all φ _ =>
    rw [codeBF, bfCodeIsQF]
    have hne : 4 * codeBF φ + 4 ≠ 0 := by omega
    have hm1 : (4 * codeBF φ + 4) % 4 ≠ 1 := by omega
    have hm2 : (4 * codeBF φ + 4) % 4 ≠ 2 := by omega
    have hm3 : (4 * codeBF φ + 4) % 4 ≠ 3 := by omega
    simp only [hne, ↓reduceDIte, hm1, hm2, hm3, ↓reduceIte, Bool.false_eq_true, false_iff]
    exact BoundedFormula.not_all_isQF φ

/-- `bfCodeIsQF` is primitive recursive. -/
theorem primrec_bfCodeIsQF : Primrec bfCodeIsQF := by
  let step : Unit → List Bool → Option Bool := fun _ prev ↦
    let c := prev.length
    if c = 0 then some true
    else
      let q := (c - 1) / 4
      if c % 4 = 1 then some true
      else if c % 4 = 2 then some true
      else if c % 4 = 3 then
        some ((prev[q.unpair.1]?).getD false && (prev[q.unpair.2]?).getD false)
      else some false
  have hstep : Primrec₂ step := by
    have hc : Primrec (fun x : Unit × List Bool ↦ x.2.length) :=
      Primrec.list_length.comp Primrec.snd
    have hq : Primrec (fun x : Unit × List Bool ↦ (x.2.length - 1) / 4) :=
      Primrec.nat_div.comp (Primrec.nat_sub.comp hc (Primrec.const 1)) (Primrec.const 4)
    have hc4 : Primrec (fun x : Unit × List Bool ↦ x.2.length % 4) :=
      Primrec.nat_mod.comp hc (Primrec.const 4)
    have hq1 : Primrec (fun x : Unit × List Bool ↦ ((x.2.length - 1) / 4).unpair.1) :=
      Primrec.fst.comp (Primrec.unpair.comp hq)
    have hq2 : Primrec (fun x : Unit × List Bool ↦ ((x.2.length - 1) / 4).unpair.2) :=
      Primrec.snd.comp (Primrec.unpair.comp hq)
    refine Primrec.ite (Primrec.eq.comp hc (Primrec.const 0)) (Primrec.const (some true)) ?_
    refine Primrec.ite (Primrec.eq.comp hc4 (Primrec.const 1)) (Primrec.const (some true)) ?_
    refine Primrec.ite (Primrec.eq.comp hc4 (Primrec.const 2)) (Primrec.const (some true)) ?_
    refine Primrec.ite (Primrec.eq.comp hc4 (Primrec.const 3))
      (Primrec.option_some.comp (primrec_bool_and.comp
        (Primrec.option_getD.comp (Primrec.list_getElem?.comp Primrec.snd hq1)
          (Primrec.const false))
        (Primrec.option_getD.comp (Primrec.list_getElem?.comp Primrec.snd hq2)
          (Primrec.const false))))
      (Primrec.const (some false))
  have h2 := Primrec.nat_strong_rec (fun (_ : Unit) c ↦ bfCodeIsQF c) hstep fun _ c ↦ by
    dsimp only [step]
    rw [List.length_map, List.length_range, bfCodeIsQF]
    dsimp only
    by_cases hc0 : c = 0
    · simp only [hc0, ↓reduceIte, ↓reduceDIte]
    · simp only [hc0, ↓reduceIte, ↓reduceDIte]
      by_cases hc1 : c % 4 = 1
      · simp only [hc1, ↓reduceIte]
      · simp only [hc1, ↓reduceIte]
        by_cases hc2 : c % 4 = 2
        · simp only [hc2, ↓reduceIte]
        · simp only [hc2, ↓reduceIte]
          by_cases hc3 : c % 4 = 3
          · simp only [hc3, ↓reduceIte]
            have hq_lt : (c - 1) / 4 < c := by omega
            have h1 : ((c - 1) / 4).unpair.1 < c := lt_of_le_of_lt
              (by simpa only [Nat.pair_unpair] using
                Nat.left_le_pair ((c - 1) / 4).unpair.1 ((c - 1) / 4).unpair.2) hq_lt
            have h2 : ((c - 1) / 4).unpair.2 < c := lt_of_le_of_lt
              (by simpa only [Nat.pair_unpair] using
                Nat.right_le_pair ((c - 1) / 4).unpair.1 ((c - 1) / 4).unpair.2) hq_lt
            have hl1 : ((c - 1) / 4).unpair.1 <
                ((List.range c).map (fun x ↦ bfCodeIsQF x)).length := by simp [h1]
            have hl2 : ((c - 1) / 4).unpair.2 <
                ((List.range c).map (fun x ↦ bfCodeIsQF x)).length := by simp [h2]
            simp only [List.getElem?_eq_getElem hl1, List.getElem?_eq_getElem hl2,
              Option.getD_some, List.getElem_map, List.getElem_range]
          · simp only [hc3, ↓reduceIte]
  exact h2.comp (Primrec.const ()) Primrec.id

/-- Raw index remapping matching `negUpdateColIndex`. -/
@[expose]
def rawNegUpdateCol (total off a j k : ℕ) : ℕ :=
  if off ≤ k ∧ k < off + a then total + j * a + (k - off) else k

/-- Code-level translation of `negDetSentence inst i` on a raw specification `s : PSDetSpec L`. -/
def negDetSentenceCode [Encodable (Σ l, L.Functions l)] [Encodable (Σ l, L.Relations l)]
    (s : PSDetSpec L) (i : ℕ) : ℕ :=
  let total := s.arities.sum
  let a := (s.arities[i]?).getD 0
  let off := colOffset s.arities i
  let vs := (s.views[i]?).getD []
  let ni := vs.length
  let ctx := total + ni * a
  let matCode :=
    codeInf (relabelBFCode ctx id (codeBF s.query.pred))
      (codeBigConj ((List.range ni).map fun j ↦
        let v := (vs[j]?).getD ⟨[], ⊥⟩
        let rep := fun c ↦ total + j * a + c
        let upd := rawNegUpdateCol total off a j
        let phiJ :=
          codeInf (relabelBFCode ctx rep (codeBF v.pred))
            (codeBigConj (v.proj.map fun c ↦ codeBoundVarEq (rep c) (off + c)))
        let psiJ :=
          codeInf (relabelBFCode ctx upd (codeBF s.query.pred))
            (codeBigConj (s.query.proj.map fun p ↦
              let k := colOffset s.arities p.1 + p.2
              codeBoundVarEq (upd k) k))
        codeImp (relabelBFCode ctx (fun c ↦ off + c) (codeBF v.pred))
          (codeInf phiJ (codeNot psiJ))))
  codeExN ctx matCode

/-- `negDetSentenceCode` agrees exactly with `codeBF (inst.negDetSentence i)`. -/
theorem codeBF_negDetSentence [Encodable (Σ l, L.Functions l)] [Encodable (Σ l, L.Relations l)]
    (inst : PSDetProblem L) (i : Fin inst.arities.length) :
    codeBF (inst.negDetSentence i) = negDetSentenceCode inst.toPSDetSpec i.1 := by
  unfold PSDetProblem.negDetSentence PSDetProblem.negDetMatrix negDetSentenceCode
  have ha : (inst.arities[i.1]?).getD 0 = inst.arities[i] := by
    rw [List.getElem?_eq_getElem i.2, Option.getD_some, Fin.getElem_fin]
  have hvs : (inst.views[i.1]?).getD [] = inst.viewsAt i := by
    have hlen := ((PSDetSpec.isWellFormed_iff _).1 inst.wf).1
    rw [List.getElem?_eq_getElem (by omega), Option.getD_some]
    rfl
  rw [ha, hvs, codeBF_exs, codeBF_inf,
    codeBF_relabelToBound (Fin.castAdd (inst.viewCount i * inst.arities[i])) id (fun _ ↦ rfl),
    codeBF_bigConj]
  change codeExN (inst.arities.sum + inst.viewCount i * inst.arities[i])
    (codeInf _ (codeBigConj _)) = _
  congr 3
  rw [List.map_map]
  apply List.ext_getElem (by simp [PSDetProblem.viewCount])
  intro idx h1 h2
  have hj_lt : idx < inst.viewCount i := by simpa [PSDetProblem.viewCount] using h2
  let jf : Fin (inst.viewCount i) := ⟨idx, hj_lt⟩
  let v := (inst.viewsAt i)[jf]
  have hv : v ∈ inst.viewsAt i := List.getElem_mem jf.2
  simp only [List.getElem_map, List.getElem_finRange, Fin.cast_mk, List.getElem_range,
    Function.comp_apply]
  have hv_get : ((inst.viewsAt i)[idx]?).getD ⟨[], ⊥⟩ = v := by
    rw [List.getElem?_eq_getElem hj_lt, Option.getD_some]
    rfl
  rw [hv_get, codeBF_imp, codeBF_inf, codeBF_not, codeBF_inf, codeBF_inf,
    codeBF_relabelToBound (Fin.castAdd (inst.viewCount i * inst.arities[i]) ∘
      colIndex inst.arities i) (fun c ↦ colOffset inst.arities i.1 + c)
      (fun c ↦ by simp only [Function.comp_apply, Fin.val_castAdd, colIndex_val]),
    codeBF_relabelToBound (inst.negRepColIndex i jf)
      (fun c ↦ inst.arities.sum + idx * inst.arities[i] + c) (fun _ ↦ rfl),
    codeBF_relabelToBound (inst.negUpdateColIndex i jf)
      (rawNegUpdateCol inst.arities.sum (colOffset inst.arities i.1) inst.arities[i] idx)
      (fun k ↦ by
        unfold PSDetProblem.negUpdateColIndex rawNegUpdateCol
        split_ifs <;> simp [PSDetProblem.negRepColIndex, jf]),
    codeBF_bigConj, codeBF_bigConj]
  have hphi_list :
      ((v.proj.attach.map fun ⟨c, hc⟩ ↦
        let cf : Fin inst.arities[i] := ⟨c, inst.view_proj_lt i hv hc⟩
        boundVarEq (L := L) (inst.negRepColIndex i jf cf)
          (Fin.castAdd (inst.viewCount i * inst.arities[i])
            (colIndex inst.arities i cf))).map codeBF) =
      v.proj.map (fun c ↦
        codeBoundVarEq (inst.arities.sum + idx * inst.arities[i] + c)
          (colOffset inst.arities i.1 + c)) := by
    rw [List.map_map]
    apply List.ext_getElem (by simp)
    intro k h1' h2'
    simp only [List.getElem_map, List.getElem_attach, Function.comp_apply, codeBF_boundVarEq,
      Fin.val_castAdd, colIndex_val, PSDetProblem.negRepColIndex, jf]
  have hpsi_list :
      ((inst.query.proj.attach.map fun ⟨p, hp⟩ ↦
        let hlt := inst.query_proj_lt hp
        let k := colIndex inst.arities ⟨p.1, hlt.1⟩ ⟨p.2, hlt.2⟩
        boundVarEq (L := L) (inst.negUpdateColIndex i jf k)
          (Fin.castAdd (inst.viewCount i * inst.arities[i]) k)).map codeBF) =
      inst.query.proj.map (fun p ↦
        let k := colOffset inst.arities p.1 + p.2
        codeBoundVarEq (rawNegUpdateCol inst.arities.sum (colOffset inst.arities i.1)
          inst.arities[i] idx k) k) := by
    rw [List.map_map]
    apply List.ext_getElem (by simp)
    intro k h1' h2'
    simp only [List.getElem_map, List.getElem_attach, Function.comp_apply, codeBF_boundVarEq,
      Fin.val_castAdd, colIndex_val]
    congr 1
    unfold PSDetProblem.negUpdateColIndex rawNegUpdateCol
    simp only [colIndex_val]
    split_ifs <;> simp [PSDetProblem.negRepColIndex, jf]
  exact congrArg₂ codeImp rfl
    (congrArg₂ codeInf
      (congrArg₂ codeInf rfl (congrArg codeBigConj hphi_list))
      (congrArg codeNot (congrArg₂ codeInf rfl (congrArg codeBigConj hpsi_list))))

/-- `rawNegUpdateCol` is primitive recursive. -/
private theorem primrec_rawNegUpdateCol :
    Primrec₂ (fun (p : ((ℕ × ℕ) × ℕ) × ℕ) (k : ℕ) ↦
      rawNegUpdateCol p.1.1.1 p.1.1.2 p.1.2 p.2 k) := by
  have htotal : Primrec (fun x : (((ℕ × ℕ) × ℕ) × ℕ) × ℕ ↦ x.1.1.1.1) :=
    Primrec.fst.comp (Primrec.fst.comp (Primrec.fst.comp Primrec.fst))
  have hoff : Primrec (fun x : (((ℕ × ℕ) × ℕ) × ℕ) × ℕ ↦ x.1.1.1.2) :=
    Primrec.snd.comp (Primrec.fst.comp (Primrec.fst.comp Primrec.fst))
  have ha : Primrec (fun x : (((ℕ × ℕ) × ℕ) × ℕ) × ℕ ↦ x.1.1.2) :=
    Primrec.snd.comp (Primrec.fst.comp Primrec.fst)
  have hj : Primrec (fun x : (((ℕ × ℕ) × ℕ) × ℕ) × ℕ ↦ x.1.2) :=
    Primrec.snd.comp Primrec.fst
  have hk : Primrec (fun x : (((ℕ × ℕ) × ℕ) × ℕ) × ℕ ↦ x.2) := Primrec.snd
  have hcond : PrimrecPred (fun x : (((ℕ × ℕ) × ℕ) × ℕ) × ℕ ↦
      x.1.1.1.2 ≤ x.2 ∧ x.2 < x.1.1.1.2 + x.1.1.2) :=
    PrimrecPred.and (Primrec.nat_le.comp hoff hk)
      (Primrec.nat_lt.comp hk (Primrec.nat_add.comp hoff ha))
  exact Primrec.ite hcond
    (Primrec.nat_add.comp (Primrec.nat_add.comp htotal (Primrec.nat_mul.comp hj ha))
      (Primrec.nat_sub.comp hk hoff)) hk

variable (L)

/-- `negDetSentenceCode` is primitive recursive in `(s, i)`. -/
theorem primrec_negDetSentenceCode [Primcodable (Σ l, L.Functions l)]
    [Primcodable (Σ l, L.Relations l)]
    (hf : Primrec (Sigma.fst : (Σ l, L.Functions l) → ℕ))
    (hr : Primrec (Sigma.fst : (Σ l, L.Relations l) → ℕ)) :
    let _ : Primcodable (PSDetSpec L) := primcodablePSDetSpec L hf hr
    Primrec₂ (negDetSentenceCode (L := L)) := by
  let _ : Primcodable (L.Formula ℕ) := primcodableBoundedFormula L hf hr
  let _ : Primcodable (PSViewSpec L) := primcodablePSViewSpec L hf hr
  let _ : Primcodable (PSJQuerySpec L) := primcodablePSJQuerySpec L hf hr
  let _ : Primcodable (PSDetSpec L) := primcodablePSDetSpec L hf hr
  have harities : Primrec (fun s : PSDetSpec L ↦ s.arities) := primrec_psDetSpec_arities L hf hr
  have hviews : Primrec (fun s : PSDetSpec L ↦ s.views) := primrec_psDetSpec_views L hf hr
  have hquery : Primrec (fun s : PSDetSpec L ↦ s.query) := primrec_psDetSpec_query L hf hr
  have hvproj : Primrec (fun v : PSViewSpec L ↦ v.proj) := primrec_psViewSpec_proj L hf hr
  have hvpred : Primrec (fun v : PSViewSpec L ↦ codeBF v.pred) :=
    primrec_psViewSpec_codePred L hf hr
  have hqproj : Primrec (fun q : PSJQuerySpec L ↦ q.proj) := primrec_psJQuerySpec_proj L hf hr
  have hqpred : Primrec (fun q : PSJQuerySpec L ↦ codeBF q.pred) :=
    primrec_psJQuerySpec_codePred L hf hr
  have htotal : Primrec (fun x : PSDetSpec L × ℕ ↦ x.1.arities.sum) :=
    Primrec.list_sum (harities.comp Primrec.fst)
  have ha : Primrec (fun x : PSDetSpec L × ℕ ↦ (x.1.arities[x.2]?).getD 0) :=
    Primrec.option_getD.comp
      (Primrec.list_getElem?.comp (harities.comp Primrec.fst) Primrec.snd) (Primrec.const 0)
  have hoff : Primrec (fun x : PSDetSpec L × ℕ ↦ colOffset x.1.arities x.2) :=
    primrec_colOffset.comp (harities.comp Primrec.fst) Primrec.snd
  have hvs : Primrec (fun x : PSDetSpec L × ℕ ↦ (x.1.views[x.2]?).getD []) :=
    Primrec.option_getD.comp
      (Primrec.list_getElem?.comp (hviews.comp Primrec.fst) Primrec.snd) (Primrec.const [])
  have hni : Primrec (fun x : PSDetSpec L × ℕ ↦ ((x.1.views[x.2]?).getD []).length) :=
    Primrec.list_length.comp hvs
  have hctx : Primrec (fun x : PSDetSpec L × ℕ ↦
      x.1.arities.sum + ((x.1.views[x.2]?).getD []).length * (x.1.arities[x.2]?).getD 0) :=
    Primrec.nat_add.comp htotal (Primrec.nat_mul.comp hni ha)
  have hrelabel_id := primrec_relabelBFCode hctx Primrec₂.right
  have hconjList : Primrec (fun x : PSDetSpec L × ℕ ↦
      let total := x.1.arities.sum
      let a := (x.1.arities[x.2]?).getD 0
      let off := colOffset x.1.arities x.2
      let vs := (x.1.views[x.2]?).getD []
      let ctx := total + vs.length * a
      (List.range vs.length).map fun j ↦
        let v := (vs[j]?).getD ⟨[], ⊥⟩
        let rep := fun c ↦ total + j * a + c
        let upd := rawNegUpdateCol total off a j
        let phiJ :=
          codeInf (relabelBFCode ctx rep (codeBF v.pred))
            (codeBigConj (v.proj.map fun c ↦ codeBoundVarEq (rep c) (off + c)))
        let psiJ :=
          codeInf (relabelBFCode ctx upd (codeBF x.1.query.pred))
            (codeBigConj (x.1.query.proj.map fun p ↦
              let k := colOffset x.1.arities p.1 + p.2
              codeBoundVarEq (upd k) k))
        codeImp (relabelBFCode ctx (fun c ↦ off + c) (codeBF v.pred))
          (codeInf phiJ (codeNot psiJ))) := by
    refine Primrec.list_map (Primrec.list_range.comp hni) ?_
    have hvj : Primrec (fun y : (PSDetSpec L × ℕ) × ℕ ↦
        ((y.1.1.views[y.1.2]?).getD [])[y.2]?.getD ⟨[], ⊥⟩) :=
      Primrec.option_getD.comp
        (Primrec.list_getElem?.comp (hvs.comp Primrec.fst) Primrec.snd)
        (Primrec.const (⟨[], ⊥⟩ : PSViewSpec L))
    have hctx' : Primrec (fun y : (PSDetSpec L × ℕ) × ℕ ↦
        y.1.1.arities.sum +
          ((y.1.1.views[y.1.2]?).getD []).length * (y.1.1.arities[y.1.2]?).getD 0) :=
      hctx.comp Primrec.fst
    have htotal' : Primrec (fun y : (PSDetSpec L × ℕ) × ℕ ↦ y.1.1.arities.sum) :=
      htotal.comp Primrec.fst
    have ha' : Primrec (fun y : (PSDetSpec L × ℕ) × ℕ ↦ (y.1.1.arities[y.1.2]?).getD 0) :=
      ha.comp Primrec.fst
    have hoff' : Primrec (fun y : (PSDetSpec L × ℕ) × ℕ ↦ colOffset y.1.1.arities y.1.2) :=
      hoff.comp Primrec.fst
    have hbase : Primrec (fun y : (PSDetSpec L × ℕ) × ℕ ↦
        y.1.1.arities.sum + y.2 * (y.1.1.arities[y.1.2]?).getD 0) :=
      Primrec.nat_add.comp htotal' (Primrec.nat_mul.comp Primrec.snd ha')
    have hparam4 : Primrec (fun y : (PSDetSpec L × ℕ) × ℕ ↦
        (((y.1.1.arities.sum, colOffset y.1.1.arities y.1.2),
          (y.1.1.arities[y.1.2]?).getD 0), y.2)) :=
      Primrec.pair (Primrec.pair (Primrec.pair htotal' hoff') ha') Primrec.snd
    have hrelabel_rep := primrec_relabelBFCode hctx'
      (Primrec.nat_add.comp (hbase.comp Primrec.fst) Primrec.snd).to₂
    have hrelabel_upd := primrec_relabelBFCode hctx'
      (primrec_rawNegUpdateCol.comp (hparam4.comp Primrec.fst) Primrec.snd).to₂
    have hrelabel_off := primrec_relabelBFCode hctx'
      (Primrec.nat_add.comp (hoff'.comp Primrec.fst) Primrec.snd).to₂
    have hphiJ : Primrec (fun y : (PSDetSpec L × ℕ) × ℕ ↦
        let v := ((y.1.1.views[y.1.2]?).getD [])[y.2]?.getD ⟨[], ⊥⟩
        let base := y.1.1.arities.sum + y.2 * (y.1.1.arities[y.1.2]?).getD 0
        let off := colOffset y.1.1.arities y.1.2
        let ctx := y.1.1.arities.sum +
          ((y.1.1.views[y.1.2]?).getD []).length * (y.1.1.arities[y.1.2]?).getD 0
        codeInf (relabelBFCode ctx (fun c ↦ base + c) (codeBF v.pred))
          (codeBigConj (v.proj.map fun c ↦ codeBoundVarEq (base + c) (off + c)))) :=
      primrec_codeInf.comp
        (hrelabel_rep.comp Primrec.id (hvpred.comp hvj))
        (primrec_codeBigConj.comp (Primrec.list_map (hvproj.comp hvj)
          (primrec_codeBoundVarEq.comp
            (Primrec.nat_add.comp (hbase.comp Primrec.fst) Primrec.snd)
            (Primrec.nat_add.comp (hoff'.comp Primrec.fst) Primrec.snd))))
    have hpsiJ : Primrec (fun y : (PSDetSpec L × ℕ) × ℕ ↦
        let total := y.1.1.arities.sum
        let a := (y.1.1.arities[y.1.2]?).getD 0
        let off := colOffset y.1.1.arities y.1.2
        let ctx := total + ((y.1.1.views[y.1.2]?).getD []).length * a
        codeInf (relabelBFCode ctx (rawNegUpdateCol total off a y.2) (codeBF y.1.1.query.pred))
          (codeBigConj (y.1.1.query.proj.map fun p ↦
            let k := colOffset y.1.1.arities p.1 + p.2
            codeBoundVarEq (rawNegUpdateCol total off a y.2 k) k))) := by
      have hp1 := hrelabel_upd.comp Primrec.id
        (hqpred.comp (hquery.comp (Primrec.fst.comp Primrec.fst)))
      have hp2 : Primrec (fun y : (PSDetSpec L × ℕ) × ℕ ↦
          codeBigConj (y.1.1.query.proj.map fun p ↦
            let k := colOffset y.1.1.arities p.1 + p.2
            codeBoundVarEq (rawNegUpdateCol y.1.1.arities.sum (colOffset y.1.1.arities y.1.2)
              ((y.1.1.arities[y.1.2]?).getD 0) y.2 k) k)) := by
        refine primrec_codeBigConj.comp
          (Primrec.list_map (hqproj.comp (hquery.comp (Primrec.fst.comp Primrec.fst))) ?_)
        have hk : Primrec (fun z : ((PSDetSpec L × ℕ) × ℕ) × (ℕ × ℕ) ↦
            colOffset z.1.1.1.arities z.2.1 + z.2.2) :=
          Primrec.nat_add.comp
            (primrec_colOffset.comp
              (harities.comp (Primrec.fst.comp (Primrec.fst.comp Primrec.fst)))
              (Primrec.fst.comp Primrec.snd))
            (Primrec.snd.comp Primrec.snd)
        exact primrec_codeBoundVarEq.comp
          (primrec_rawNegUpdateCol.comp (hparam4.comp Primrec.fst) hk) hk
      exact primrec_codeInf.comp hp1 hp2
    exact primrec_codeImp.comp
      (hrelabel_off.comp Primrec.id (hvpred.comp hvj))
      (primrec_codeInf.comp hphiJ (primrec_codeNot.comp hpsiJ))
  exact primrec_codeExN.comp hctx
    (primrec_codeInf.comp
      (hrelabel_id.comp Primrec.id (hqpred.comp (hquery.comp Primrec.fst)))
      (primrec_codeBigConj.comp hconjList))

/-- `PSDetProblem.IsQF` is decidable. -/
instance instDecidablePSDetProblemIsQF [Encodable (Σ l, L.Functions l)]
    [Encodable (Σ l, L.Relations l)] (inst : PSDetProblem L) :
    Decidable inst.IsQF := by
  have hiff : inst.IsQF ↔
      bfCodeIsQF (codeBF inst.query.pred) = true ∧
      ∀ (i : Fin inst.arities.length) (v : PSViewSpec L),
        v ∈ inst.viewsAt i → bfCodeIsQF (codeBF v.pred) = true := by
    simp only [PSDetProblem.isQF_iff, bfCodeIsQF_codeBF]
  exact decidable_of_iff _ hiff.symm

/-- `PSDetProblem.IsQF` is primitive recursive. -/
theorem primrecPred_isQF [Primcodable (Σ l, L.Functions l)] [Primcodable (Σ l, L.Relations l)]
    (hf : Primrec (Sigma.fst : (Σ l, L.Functions l) → ℕ))
    (hr : Primrec (Sigma.fst : (Σ l, L.Relations l) → ℕ)) :
    @PrimrecPred (PSDetProblem L) (primcodablePSDetProblem L hf hr) PSDetProblem.IsQF := by
  let _ : Primcodable (L.Formula ℕ) := primcodableBoundedFormula L hf hr
  let _ : Primcodable (PSViewSpec L) := primcodablePSViewSpec L hf hr
  let _ : Primcodable (PSJQuerySpec L) := primcodablePSJQuerySpec L hf hr
  let _ : Primcodable (PSDetSpec L) := primcodablePSDetSpec L hf hr
  let _ : Primcodable (PSDetProblem L) := primcodablePSDetProblem L hf hr
  have htoSpec : Primrec (fun inst : PSDetProblem L ↦ inst.toPSDetSpec) :=
    primrec_psDetProblem_toPSDetSpec L hf hr
  have hviews : Primrec (fun inst : PSDetProblem L ↦ inst.views) :=
    (primrec_psDetSpec_views L hf hr).comp htoSpec
  have hqpred : Primrec (fun inst : PSDetProblem L ↦ codeBF inst.query.pred) :=
    (primrec_psJQuerySpec_codePred L hf hr).comp ((primrec_psDetSpec_query L hf hr).comp htoSpec)
  have hvpred : Primrec (fun v : PSViewSpec L ↦ codeBF v.pred) :=
    primrec_psViewSpec_codePred L hf hr
  have hcheck : Primrec (fun inst : PSDetProblem L ↦
      bfCodeIsQF (codeBF inst.query.pred) &&
      inst.views.all fun vs ↦ vs.all fun v ↦ bfCodeIsQF (codeBF v.pred)) :=
    primrec_bool_and.comp (primrec_bfCodeIsQF.comp hqpred)
      (Primrec.list_all hviews
        (Primrec.list_all Primrec.snd (primrec_bfCodeIsQF.comp (hvpred.comp Primrec.snd))))
  refine PrimrecPred.of_eq (Primrec.eq.comp hcheck (Primrec.const true)) fun inst ↦ ?_
  simp only [Bool.and_eq_true, List.all_eq_true, bfCodeIsQF_codeBF, PSDetProblem.isQF_iff]
  refine and_congr_right fun _ ↦ ?_
  have hlen := ((PSDetSpec.isWellFormed_iff _).1 inst.wf).1
  constructor
  · intro hall i v hv
    exact hall (inst.viewsAt i) (List.getElem_mem (by omega)) v hv
  · intro hall vs hvs v hv
    obtain ⟨idx, hidx, rfl⟩ := List.getElem_of_mem hvs
    exact hall ⟨idx, by omega⟩ v hv

/-- `Primcodable` coding for quantifier-free determinacy problem instances. -/
@[instance_reducible]
def primcodableQFPSDetProblem [Primcodable (Σ l, L.Functions l)]
    [Primcodable (Σ l, L.Relations l)]
    (hf : Primrec (Sigma.fst : (Σ l, L.Functions l) → ℕ))
    (hr : Primrec (Sigma.fst : (Σ l, L.Relations l) → ℕ)) :
    Primcodable { inst : PSDetProblem L // inst.IsQF } :=
  let _ : Primcodable (PSDetProblem L) := primcodablePSDetProblem L hf hr
  Primcodable.subtype (primrecPred_isQF L hf hr)

/-- **Quantifier-free satisfiability decidability** (`main.tex`, lines 253–254):
when all selection predicates are quantifier-free (`inst.IsQF`), checking determinacy over a
first-order theory `T` reduces to checking satisfiability of quantifier-free formulas (their
existential closures). Hence if quantifier-free satisfiability in `T` is decidable
(`ComputablePred`), then query determinacy on quantifier-free instances is decidable. -/
theorem computablePred_determinesInTheory_of_qfSat
    [Primcodable (Σ l, L.Functions l)] [Primcodable (Σ l, L.Relations l)]
    (hf : Primrec (Sigma.fst : (Σ l, L.Functions l) → ℕ))
    (hr : Primrec (Sigma.fst : (Σ l, L.Relations l) → ℕ))
    (T : L.Theory)
    (qfSat : L.Sentence → Prop)
    (hqfSat_comp : @ComputablePred L.Sentence (primcodableBoundedFormula L hf hr) qfSat)
    (hqfSat_spec : ∀ {n : ℕ} (φ : L.BoundedFormula Empty n), φ.IsQF →
      (qfSat φ.exs ↔ (T ∪ {φ.exs}).IsSatisfiable)) :
    @ComputablePred { inst : PSDetProblem L // inst.IsQF }
      (primcodableQFPSDetProblem L hf hr)
      (fun inst ↦ inst.1.DeterminesInTheory T) := by
  let _ : Primcodable L.Sentence := primcodableBoundedFormula L hf hr
  let _ : Primcodable (PSDetSpec L) := primcodablePSDetSpec L hf hr
  let _ : Primcodable (PSDetProblem L) := primcodablePSDetProblem L hf hr
  let _ : Primcodable { inst : PSDetProblem L // inst.IsQF } := primcodableQFPSDetProblem L hf hr
  have htoSpec : Primrec (fun inst : { inst : PSDetProblem L // inst.IsQF } ↦
      inst.1.toPSDetSpec) :=
    (primrec_psDetProblem_toPSDetSpec L hf hr).comp
      (@Primrec.subtype_val (PSDetProblem L) (primcodablePSDetProblem L hf hr) _ _
        (primrecPred_isQF L hf hr))
  have hlen : Primrec (fun inst : { inst : PSDetProblem L // inst.IsQF } ↦
      inst.1.arities.length) :=
    Primrec.list_length.comp ((primrec_psDetSpec_arities L hf hr).comp htoSpec)
  have hneg : Primrec₂ (fun (inst : { inst : PSDetProblem L // inst.IsQF }) (i : ℕ) ↦
      if hi : i < inst.1.arities.length then inst.1.negDetSentence ⟨i, hi⟩
      else (⊥ : L.Sentence)) := by
    rw [← Primrec₂.encode_iff]
    have hcode := Primrec.ite
      (Primrec.nat_lt.comp Primrec.snd (hlen.comp Primrec.fst))
      ((primrec_negDetSentenceCode L hf hr).comp (htoSpec.comp Primrec.fst) Primrec.snd)
      (Primrec.const 0)
    refine hcode.of_eq fun ⟨inst, i⟩ ↦ ?_
    dsimp only
    split_ifs with hi
    · rw [encode_eq_codeBF L hf hr, codeBF_negDetSentence]
    · rw [encode_eq_codeBF L hf hr]; rfl
  have hstep : ComputablePred (Function.uncurry fun (inst : { inst : PSDetProblem L // inst.IsQF })
      (i : ℕ) ↦ ¬ qfSat (if hi : i < inst.1.arities.length then
        inst.1.negDetSentence ⟨i, hi⟩ else ⊥)) :=
    (ComputablePred.comp hqfSat_comp hneg.to_comp).not
  have hall := ComputablePred.forall_lt hstep hlen.to_comp
  refine hall.of_eq fun inst ↦ ?_
  rw [inst.1.determinesInTheory_iff_forall_not_satisfiable_negDet T]
  constructor
  · intro h i
    have hi := h i.1 i.2
    simp only [i.2, ↓reduceDIte, Fin.eta, PSDetProblem.negDetSentence] at hi ⊢
    rwa [hqfSat_spec (inst.1.negDetMatrix i) (inst.1.isQF_negDetMatrix inst.2 i)] at hi
  · intro h i hi
    simp only [hi, ↓reduceDIte, PSDetProblem.negDetSentence]
    rw [hqfSat_spec (inst.1.negDetMatrix ⟨i, hi⟩) (inst.1.isQF_negDetMatrix inst.2 ⟨i, hi⟩)]
    exact h ⟨i, hi⟩

end QuantifierFreeDecidability

/-! ### Unconditional decidability for monadic relational languages and pure equality -/

section MonadicAndPureEquality

/-- Finite-model property for validity in any finite monadic relational language `L`:
unrestricted validity `(∅ : L.Theory) ⊨ᵇ φ` coincides with finite validity `Sentence.FinValid φ`,
via `CslibFrontier`'s Ehrenfeucht–Fraïssé monadic small-model theorem. -/
theorem models_empty_iff_finValid_of_monadic {L : FirstOrder.Language.{0, 0}} [L.IsRelational]
    [Finite (L.Relations 1)] (hmon : ∀ l, 2 ≤ l → IsEmpty (L.Relations l)) (φ : L.Sentence) :
    ((∅ : L.Theory) ⊨ᵇ φ) ↔ Sentence.FinValid φ := by
  constructor
  · intro hvalid M _ _ _
    have _ : M ⊨ (∅ : L.Theory) := (Theory.model_iff (∅ : L.Theory)).2 fun _ h ↦ h.elim
    exact hvalid.realize_sentence M
  · intro hfv
    rw [Theory.models_sentence_iff]
    intro M
    by_contra hnot
    have hneg : M ⊨ φ.not := (Sentence.realize_not M).2 hnot
    obtain ⟨n, _, hS, hreal⟩ := Cslib.Logic.FO.Monadic.exists_fin_realize hmon hneg
    exact (Sentence.realize_not (Fin (n + 1))).1 hreal (hfv (Fin (n + 1)))

/-- Validity in the empty theory `(∅ : L.Theory)` of any finite monadic relational language `L`
is Turing-decidable (`ComputablePred`) under `primcodableBoundedFormula`. -/
theorem computablePred_models_empty_of_monadic (L : FirstOrder.Language.{0, 0}) [L.IsRelational]
    [Primcodable (Σ l, L.Functions l)] [Primcodable (Σ l, L.Relations l)]
    [Finite (Σ l, L.Relations l)]
    (hmon : ∀ l, 2 ≤ l → IsEmpty (L.Relations l)) :
    let hf : Primrec (Sigma.fst : (Σ l, L.Functions l) → ℕ) := Primrec.dom_finite _
    let hr : Primrec (Sigma.fst : (Σ l, L.Relations l) → ℕ) := Primrec.dom_finite _
    @ComputablePred L.Sentence (primcodableBoundedFormula L hf hr)
      (fun φ ↦ (∅ : L.Theory) ⊨ᵇ φ) := by
  have _ : Finite (L.Relations 1) :=
    Finite.of_injective (fun R : L.Relations 1 ↦ (⟨1, R⟩ : Σ l, L.Relations l))
      fun _ _ h ↦ eq_of_heq (Sigma.mk.inj_iff.1 h).2
  have hf : Primrec (Sigma.fst : (Σ l, L.Functions l) → ℕ) := Primrec.dom_finite _
  have hr : Primrec (Sigma.fst : (Σ l, L.Relations l) → ℕ) := Primrec.dom_finite _
  have hraw_valid : @ComputablePred L.Sentence
      (BoundedFormula.primcodableRaw (L := L) (α := Empty) (n := 0)) Sentence.FinValid := by
    let _ : Primcodable L.Sentence := BoundedFormula.primcodableRaw (L := L) (α := Empty) (n := 0)
    exact Sentence.computablePred_finValid_of_monadic hmon
  have hid : @Computable L.Sentence L.Sentence
      (primcodableBoundedFormula L hf hr)
      (BoundedFormula.primcodableRaw (L := L) (α := Empty) (n := 0)) id :=
    @Primrec.to_comp L.Sentence L.Sentence (primcodableBoundedFormula L hf hr)
      (BoundedFormula.primcodableRaw (L := L) (α := Empty) (n := 0)) id
      (primrec_id_to_rawCoding L hf hr)
  let _ : Primcodable L.Sentence := primcodableBoundedFormula L hf hr
  have hfin : ComputablePred (Sentence.FinValid (L := L)) :=
    @ComputablePred.comp L.Sentence L.Sentence
      (primcodableBoundedFormula L hf hr)
      (BoundedFormula.primcodableRaw (L := L) (α := Empty) (n := 0))
      Sentence.FinValid id hraw_valid hid
  exact hfin.of_eq fun φ ↦ (models_empty_iff_finValid_of_monadic hmon φ).symm

/-- **Unconditional decidability for finite monadic relational languages**: for any finite monadic
relational language `L`, project-select view / PSJ query determinacy over `∅ : L.Theory` is
unconditionally Turing-decidable (`ComputablePred`). -/
theorem computablePred_determinesInTheory_monadic (L : FirstOrder.Language.{0, 0}) [L.IsRelational]
    [Primcodable (Σ l, L.Functions l)] [Primcodable (Σ l, L.Relations l)]
    [Finite (Σ l, L.Relations l)]
    (hmon : ∀ l, 2 ≤ l → IsEmpty (L.Relations l)) :
    let hf : Primrec (Sigma.fst : (Σ l, L.Functions l) → ℕ) := Primrec.dom_finite _
    let hr : Primrec (Sigma.fst : (Σ l, L.Relations l) → ℕ) := Primrec.dom_finite _
    @ComputablePred (PSDetProblem L) (primcodablePSDetProblem L hf hr)
      (fun inst ↦ inst.DeterminesInTheory ∅) := by
  have hf : Primrec (Sigma.fst : (Σ l, L.Functions l) → ℕ) := Primrec.dom_finite _
  have hr : Primrec (Sigma.fst : (Σ l, L.Relations l) → ℕ) := Primrec.dom_finite _
  exact computablePred_determinesInTheory L hf hr ∅ (computablePred_models_empty_of_monadic L hmon)

/-- `Primcodable` instance for the empty sigma type `Σ l, FirstOrder.Language.empty.Functions l`. -/
@[instance_reducible]
def primcodableEmptyFunc :
    Primcodable (Σ l, FirstOrder.Language.empty.Functions l) :=
  Primcodable.ofEquiv Empty
    ⟨fun s ↦ Empty.elim s.2, Empty.elim, fun s ↦ Empty.elim s.2, fun e ↦ Empty.elim e⟩

/-- `Primcodable` instance for the empty sigma type `Σ l, FirstOrder.Language.empty.Relations l`. -/
@[instance_reducible]
def primcodableEmptyRel :
    Primcodable (Σ l, FirstOrder.Language.empty.Relations l) :=
  Primcodable.ofEquiv Empty
    ⟨fun s ↦ Empty.elim s.2, Empty.elim, fun s ↦ Empty.elim s.2, fun e ↦ Empty.elim e⟩

/-- **Concrete example (`main.tex`, line 251; Bradley & Manna §9)**:
for project-select views and a project-select-join query without self-joins whose selection
predicates consist of equalities over variables and propositional connectives (more generally, any
first-order formulas in the pure-equality language `FirstOrder.Language.empty`), query determinacy
is unconditionally Turing-decidable (`ComputablePred`). -/
theorem computablePred_determinesInTheory_empty :
    let _ : Primcodable (Σ l, FirstOrder.Language.empty.Functions l) := primcodableEmptyFunc
    let _ : Primcodable (Σ l, FirstOrder.Language.empty.Relations l) := primcodableEmptyRel
    let hf : Primrec (Sigma.fst : (Σ l, FirstOrder.Language.empty.Functions l) → ℕ) :=
      Primrec.dom_finite _
    let hr : Primrec (Sigma.fst : (Σ l, FirstOrder.Language.empty.Relations l) → ℕ) :=
      Primrec.dom_finite _
    @ComputablePred (PSDetProblem FirstOrder.Language.empty)
      (primcodablePSDetProblem FirstOrder.Language.empty hf hr)
      (fun inst ↦ inst.DeterminesInTheory ∅) := by
  let _ : Primcodable (Σ l, FirstOrder.Language.empty.Functions l) := primcodableEmptyFunc
  let _ : Primcodable (Σ l, FirstOrder.Language.empty.Relations l) := primcodableEmptyRel
  have _ : Finite (Σ l, FirstOrder.Language.empty.Relations l) :=
    Finite.of_equiv Empty
      ⟨Empty.elim, fun s ↦ Empty.elim s.2, fun e ↦ Empty.elim e, fun s ↦ Empty.elim s.2⟩
  exact computablePred_determinesInTheory_monadic FirstOrder.Language.empty
    fun _ _ ↦ inferInstance

end MonadicAndPureEquality

end Papers.arxiv_2411_08874
