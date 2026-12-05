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

public import «Papers».arxiv_2411_08874.SyntaxCoding
public import «Papers».arxiv_2411_08874.QuantifierFree
public import CslibFrontier.Logics.FirstOrder.Raw.BoundedFormula

/-!
# Primitive Recursive Coding of Determinacy Instances and Raw-Coding Bridge

This module builds `Primcodable` codings for `PSViewSpec L`, `PSJQuerySpec L`, `PSDetSpec L`,
and well-formed `PSDetProblem L` instances, code-level formula combinators and capture-free
relabeling (`relabelTermCode`, `relabelBFCode`), and a primitive recursive bridge
(`primrec_id_to_rawCoding`) from `primcodableBoundedFormula` to `CslibFrontier`'s
`FirstOrder.Language.BoundedFormula.RawCoding` on finite relational languages.

## Main definitions

* `Papers.«arxiv-2411.08874».primcodablePSViewSpec`, `primcodablePSJQuerySpec`,
  `primcodablePSDetSpec`, `primcodablePSDetProblem`
* `Papers.«arxiv-2411.08874».relabelTermCode`, `relabelBFCode`
* `Papers.«arxiv-2411.08874».codeBFToRaw`

## Main results

* `Papers.«arxiv-2411.08874».primrecPred_isWellFormed`
* `Papers.«arxiv-2411.08874».primrec_relabelBFCode`
* `Papers.«arxiv-2411.08874».primrec_id_to_rawCoding`
-/

public section

namespace Papers.arxiv_2411_08874

open FirstOrder FirstOrder.Language Encodable

/-! ### Code-level `FormulaVarsLt` checker and `Primcodable` for `PSDetProblem L` -/

section SpecCoding

variable {L : FirstOrder.Language.{0, 0}}

/-- Boolean checker on term codes verifying that every free variable `k : ℕ` is `< n`. -/
def termCodeVarsLt (n : ℕ) : ℕ → Bool
  | 0 => false
  | k + 1 =>
    let p := k.unpair
    if p.1 = 0 then
      if p.2 % 2 = 1 then decide (p.2 / 2 < n) else true
    else
      match hxs : Encodable.decode₂ (List ℕ) p.2 with
      | some xs =>
        xs.attach.all fun ⟨x, hx⟩ ↦
          have hlt : x < k + 1 := by
            have h1 := lt_of_mem_decode₂_list hxs hx
            have h2 : p.2 ≤ k := by
              simpa only [p, Nat.pair_unpair] using Nat.right_le_pair p.1 p.2
            omega
          termCodeVarsLt n x
      | none => false
termination_by m => m

/-- `termCodeVarsLt` matches `TermVarsLt` on `codeTerm t`. -/
theorem termCodeVarsLt_codeTerm [Encodable (Σ l, L.Functions l)] {n l : ℕ}
    (t : L.Term (ℕ ⊕ Fin l)) :
    termCodeVarsLt n (codeTerm t) = true ↔ TermVarsLt n t := by
  induction t with
  | var v =>
    rcases v with k | j
    · unfold codeTerm
      rw [termCodeVarsLt]
      have hmod : (2 * k + 1) % 2 = 1 := by omega
      have hdiv : (2 * k + 1) / 2 = k := by omega
      simp only [Nat.unpair_pair, ↓reduceIte, codeVar, Encodable.encode_nat, hmod, hdiv,
        decide_eq_true_eq, TermVarsLt]
    · unfold codeTerm
      rw [termCodeVarsLt]
      have hmod : (2 * j.1) % 2 ≠ 1 := by omega
      simp only [Nat.unpair_pair, ↓reduceIte, codeVar, hmod, TermVarsLt]
  | @func ar f ts ih =>
    unfold codeTerm
    rw [termCodeVarsLt]
    simp only [Nat.unpair_pair, Nat.succ_ne_zero, ↓reduceIte, TermVarsLt]
    split
    · rename_i xs hxs
      rw [Nat.unpair_pair, Encodable.encodek₂] at hxs
      cases hxs
      simp only [List.all_eq_true, List.mem_attach, true_implies, Subtype.forall, List.mem_ofFn,
        forall_exists_index, forall_apply_eq_imp_iff]
      exact ⟨fun h i ↦ (ih i).1 (h i), fun h i ↦ (ih i).2 (h i)⟩
    · rename_i hnone
      rw [Nat.unpair_pair, Encodable.encodek₂] at hnone
      cases hnone

/-- `termCodeVarsLt` is primitive recursive. -/
theorem primrec_termCodeVarsLt : Primrec₂ termCodeVarsLt := by
  let step : ℕ → List Bool → Option Bool := fun n prev ↦
    if prev.length = 0 then some false
    else
      let p := (prev.length - 1).unpair
      if p.1 = 0 then
        some (if p.2 % 2 = 1 then decide (p.2 / 2 < n) else true)
      else
        Option.casesOn (motive := fun _ ↦ Option Bool) (Encodable.decode₂ (List ℕ) p.2)
          (some false) fun xs ↦ some (xs.all fun x ↦ (prev[x]?).getD false)
  have hstep : Primrec₂ step := by
    have hlen : Primrec (fun x : ℕ × List Bool ↦ x.2.length) :=
      Primrec.list_length.comp Primrec.snd
    have hunp : Primrec (fun x : ℕ × List Bool ↦ (x.2.length - 1).unpair) :=
      Primrec.unpair.comp (Primrec.nat_sub.comp hlen (Primrec.const 1))
    have hp1 : Primrec (fun x : ℕ × List Bool ↦ (x.2.length - 1).unpair.1) :=
      Primrec.fst.comp hunp
    have hp2 : Primrec (fun x : ℕ × List Bool ↦ (x.2.length - 1).unpair.2) :=
      Primrec.snd.comp hunp
    have hvar : Primrec (fun x : ℕ × List Bool ↦
        some (if (x.2.length - 1).unpair.2 % 2 = 1 then
          decide ((x.2.length - 1).unpair.2 / 2 < x.1) else true)) :=
      Primrec.option_some.comp
        (Primrec.ite (Primrec.eq.comp (Primrec.nat_mod.comp hp2 (Primrec.const 2))
            (Primrec.const 1))
          ((Primrec.ite (Primrec.nat_lt.comp (Primrec.nat_div.comp hp2 (Primrec.const 2))
              Primrec.fst) (Primrec.const true) (Primrec.const false)).of_eq fun x ↦ by
            by_cases h : (x.2.length - 1).unpair.2 / 2 < x.1 <;> simp [h])
          (Primrec.const true))
    have hfunc : Primrec (fun x : ℕ × List Bool ↦
        Option.casesOn (motive := fun _ ↦ Option Bool)
          (Encodable.decode₂ (List ℕ) (x.2.length - 1).unpair.2) (some false) fun xs ↦
          some (xs.all fun y ↦ (x.2[y]?).getD false)) :=
      Primrec.option_casesOn (Primrec.decode₂.comp hp2) (Primrec.const (some false))
        (Primrec.option_some.comp
          (Primrec.list_all Primrec.snd
            (Primrec.option_getD.comp
              (Primrec.list_getElem?.comp (Primrec.snd.comp (Primrec.fst.comp Primrec.fst))
                Primrec.snd)
              (Primrec.const false))))
    exact Primrec.ite (Primrec.eq.comp hlen (Primrec.const 0)) (Primrec.const (some false))
      (Primrec.ite (Primrec.eq.comp hp1 (Primrec.const 0)) hvar hfunc)
  refine Primrec.nat_strong_rec termCodeVarsLt hstep fun n m ↦ ?_
  dsimp only [step]
  rw [List.length_map, List.length_range]
  cases m with
  | zero => simp [termCodeVarsLt]
  | succ k =>
    simp only [Nat.add_eq_zero_iff, one_ne_zero, and_false, ↓reduceIte, Nat.add_sub_cancel]
    rw [termCodeVarsLt]
    dsimp only
    by_cases hp0 : k.unpair.1 = 0
    · simp only [hp0, ↓reduceIte]
    · simp only [hp0, ↓reduceIte]
      split
      · rename_i xs hxs
        rw [hxs]
        simp only [Option.some.injEq]
        apply Bool.eq_iff_iff.2
        simp only [List.all_eq_true, List.mem_attach, true_implies, Subtype.forall]
        constructor
        · intro h x hx
          have hlt : x < k + 1 := by
            have h1 := lt_of_mem_decode₂_list hxs hx
            have h2 : k.unpair.2 ≤ k := by
              simpa only [Nat.pair_unpair] using Nat.right_le_pair k.unpair.1 k.unpair.2
            omega
          have hb := h x hx
          rwa [List.getElem?_eq_getElem (by simp [hlt]), Option.getD_some,
            List.getElem_map, List.getElem_range] at hb
        · intro h x hx
          have hlt : x < k + 1 := by
            have h1 := lt_of_mem_decode₂_list hxs hx
            have h2 : k.unpair.2 ≤ k := by
              simpa only [Nat.pair_unpair] using Nat.right_le_pair k.unpair.1 k.unpair.2
            omega
          rw [List.getElem?_eq_getElem (by simp [hlt]), Option.getD_some,
            List.getElem_map, List.getElem_range]
          exact h x hx
      · rename_i hnone
        rw [hnone]

/-- Boolean checker on formula codes verifying that every free variable `k : ℕ` is `< n`. -/
def bfCodeVarsLt (n m : ℕ) : Bool :=
  if hm : m = 0 then true
  else
    let q := (m - 1) / 4
    have hq_lt : q < m := by dsimp only [q]; omega
    if m % 4 = 1 then
      termCodeVarsLt n q.unpair.1 && termCodeVarsLt n q.unpair.2
    else if m % 4 = 2 then
      match Encodable.decode₂ (List ℕ) q.unpair.2 with
      | some xs => xs.all (termCodeVarsLt n)
      | none => false
    else if m % 4 = 3 then
      have h1_lt : q.unpair.1 < m := lt_of_le_of_lt
        (by simpa only [Nat.pair_unpair] using Nat.left_le_pair q.unpair.1 q.unpair.2) hq_lt
      have h2_lt : q.unpair.2 < m := lt_of_le_of_lt
        (by simpa only [Nat.pair_unpair] using Nat.right_le_pair q.unpair.1 q.unpair.2) hq_lt
      bfCodeVarsLt n q.unpair.1 && bfCodeVarsLt n q.unpair.2
    else
      bfCodeVarsLt n q
termination_by m

private theorem code_tag1 (a : ℕ) :
    4 * a + 1 ≠ 0 ∧ (4 * a + 1) % 4 = 1 ∧ (4 * a + 1 - 1) / 4 = a := by omega

private theorem code_tag2 (a : ℕ) :
    4 * a + 2 ≠ 0 ∧ (4 * a + 2) % 4 = 2 ∧ (4 * a + 2 - 1) / 4 = a := by omega

private theorem code_tag3 (a : ℕ) :
    4 * a + 3 ≠ 0 ∧ (4 * a + 3) % 4 = 3 ∧ (4 * a + 3 - 1) / 4 = a := by omega

private theorem code_tag4 (a : ℕ) :
    4 * a + 4 ≠ 0 ∧ (4 * a + 4) % 4 ≠ 1 ∧ (4 * a + 4) % 4 ≠ 2 ∧
      (4 * a + 4) % 4 ≠ 3 ∧ (4 * a + 4 - 1) / 4 = a := by omega

/-- `bfCodeVarsLt` matches `FormulaVarsLt` on `codeBF φ`. -/
theorem bfCodeVarsLt_codeBF [Encodable (Σ l, L.Functions l)] [Encodable (Σ l, L.Relations l)]
    {n l : ℕ} (φ : L.BoundedFormula ℕ l) :
    bfCodeVarsLt n (codeBF φ) = true ↔ FormulaVarsLt n φ := by
  induction φ with
  | falsum => rw [codeBF, bfCodeVarsLt]; simp [FormulaVarsLt]
  | equal t₁ t₂ =>
    rw [codeBF, bfCodeVarsLt]
    obtain ⟨hne, hm1, hdiv⟩ := code_tag1 (Nat.pair (codeTerm t₁) (codeTerm t₂))
    simp only [hne, ↓reduceDIte, hm1, ↓reduceIte, hdiv, Nat.unpair_pair, Bool.and_eq_true,
      termCodeVarsLt_codeTerm, FormulaVarsLt]
  | @rel _ ar R ts =>
    rw [codeBF, bfCodeVarsLt]
    obtain ⟨hne, hm2, hdiv⟩ := code_tag2
      (Nat.pair (Encodable.encode (⟨ar, R⟩ : Σ l, L.Relations l))
        (Encodable.encode (List.ofFn fun i : Fin ar ↦ codeTerm (ts i))))
    have h21 : (2 : ℕ) ≠ 1 := by decide
    simp only [hne, ↓reduceDIte, hm2, h21, ↓reduceIte, hdiv, Nat.unpair_pair, Encodable.encodek₂,
      List.all_eq_true, List.mem_ofFn, forall_exists_index, forall_apply_eq_imp_iff,
      termCodeVarsLt_codeTerm, FormulaVarsLt]
  | imp φ₁ φ₂ ih₁ ih₂ =>
    rw [codeBF, bfCodeVarsLt]
    obtain ⟨hne, hm3, hdiv⟩ := code_tag3 (Nat.pair (codeBF φ₁) (codeBF φ₂))
    have h31 : (3 : ℕ) ≠ 1 := by decide
    have h32 : (3 : ℕ) ≠ 2 := by decide
    simp only [hne, ↓reduceDIte, hm3, h31, h32, ↓reduceIte, hdiv, Nat.unpair_pair,
      Bool.and_eq_true, ih₁, ih₂, FormulaVarsLt]
  | all φ ih =>
    rw [codeBF, bfCodeVarsLt]
    obtain ⟨hne, hm1, hm2, hm3, hdiv⟩ := code_tag4 (codeBF φ)
    simp only [hne, ↓reduceDIte, hm1, hm2, hm3, ↓reduceIte, hdiv, ih, FormulaVarsLt]

/-- `bfCodeVarsLt` is primitive recursive. -/
theorem primrec_bfCodeVarsLt : Primrec₂ bfCodeVarsLt := by
  let step : ℕ → List Bool → Option Bool := fun n prev ↦
    let m := prev.length
    if m = 0 then some true
    else
      let q := (m - 1) / 4
      if m % 4 = 1 then
        some (termCodeVarsLt n q.unpair.1 && termCodeVarsLt n q.unpair.2)
      else if m % 4 = 2 then
        Option.casesOn (motive := fun _ ↦ Option Bool) (Encodable.decode₂ (List ℕ) q.unpair.2)
          (some false) fun xs ↦ some (xs.all (termCodeVarsLt n))
      else if m % 4 = 3 then
        some ((prev[q.unpair.1]?).getD false && (prev[q.unpair.2]?).getD false)
      else
        some ((prev[q]?).getD false)
  have hstep : Primrec₂ step := by
    have hm : Primrec (fun x : ℕ × List Bool ↦ x.2.length) :=
      Primrec.list_length.comp Primrec.snd
    have hq : Primrec (fun x : ℕ × List Bool ↦ (x.2.length - 1) / 4) :=
      Primrec.nat_div.comp (Primrec.nat_sub.comp hm (Primrec.const 1)) (Primrec.const 4)
    have hm4 : Primrec (fun x : ℕ × List Bool ↦ x.2.length % 4) :=
      Primrec.nat_mod.comp hm (Primrec.const 4)
    have hq1 : Primrec (fun x : ℕ × List Bool ↦ ((x.2.length - 1) / 4).unpair.1) :=
      Primrec.fst.comp (Primrec.unpair.comp hq)
    have hq2 : Primrec (fun x : ℕ × List Bool ↦ ((x.2.length - 1) / 4).unpair.2) :=
      Primrec.snd.comp (Primrec.unpair.comp hq)
    have hrel : Primrec (fun x : ℕ × List Bool ↦
        Option.casesOn (motive := fun _ ↦ Option Bool)
          (Encodable.decode₂ (List ℕ) ((x.2.length - 1) / 4).unpair.2)
          (some false) fun xs ↦ some (xs.all (termCodeVarsLt x.1))) :=
      Primrec.option_casesOn (Primrec.decode₂.comp hq2) (Primrec.const (some false))
        (Primrec.option_some.comp
          (Primrec.list_all Primrec.snd
            (primrec_termCodeVarsLt.comp (Primrec.fst.comp (Primrec.fst.comp Primrec.fst))
              Primrec.snd)))
    refine Primrec.ite (Primrec.eq.comp hm (Primrec.const 0)) (Primrec.const (some true)) ?_
    refine Primrec.ite (Primrec.eq.comp hm4 (Primrec.const 1))
      (Primrec.option_some.comp (primrec_bool_and.comp
        (primrec_termCodeVarsLt.comp Primrec.fst hq1)
        (primrec_termCodeVarsLt.comp Primrec.fst hq2))) ?_
    refine Primrec.ite (Primrec.eq.comp hm4 (Primrec.const 2)) hrel ?_
    refine Primrec.ite (Primrec.eq.comp hm4 (Primrec.const 3))
      (Primrec.option_some.comp (primrec_bool_and.comp
        (Primrec.option_getD.comp (Primrec.list_getElem?.comp Primrec.snd hq1)
          (Primrec.const false))
        (Primrec.option_getD.comp (Primrec.list_getElem?.comp Primrec.snd hq2)
          (Primrec.const false)))) ?_
    exact Primrec.option_some.comp
      (Primrec.option_getD.comp (Primrec.list_getElem?.comp Primrec.snd hq) (Primrec.const false))
  refine Primrec.nat_strong_rec bfCodeVarsLt hstep fun n m ↦ ?_
  dsimp only [step]
  rw [List.length_map, List.length_range, bfCodeVarsLt]
  dsimp only
  by_cases hm0 : m = 0
  · simp only [hm0, ↓reduceIte, ↓reduceDIte]
  · simp only [hm0, ↓reduceIte, ↓reduceDIte]
    by_cases hm1 : m % 4 = 1
    · simp only [hm1, ↓reduceIte]
    · simp only [hm1, ↓reduceIte]
      by_cases hm2 : m % 4 = 2
      · simp only [hm2, ↓reduceIte]
        cases Encodable.decode₂ (List ℕ) ((m - 1) / 4).unpair.2 <;> rfl
      · simp only [hm2, ↓reduceIte]
        by_cases hm3 : m % 4 = 3
        · simp only [hm3, ↓reduceIte]
          have hq_lt : (m - 1) / 4 < m := by omega
          have h1 : ((m - 1) / 4).unpair.1 < m := lt_of_le_of_lt
            (by simpa only [Nat.pair_unpair] using
              Nat.left_le_pair ((m - 1) / 4).unpair.1 ((m - 1) / 4).unpair.2) hq_lt
          have h2 : ((m - 1) / 4).unpair.2 < m := lt_of_le_of_lt
            (by simpa only [Nat.pair_unpair] using
              Nat.right_le_pair ((m - 1) / 4).unpair.1 ((m - 1) / 4).unpair.2) hq_lt
          have hl1 : ((m - 1) / 4).unpair.1 < ((List.range m).map (bfCodeVarsLt n)).length := by
            simp [h1]
          have hl2 : ((m - 1) / 4).unpair.2 < ((List.range m).map (bfCodeVarsLt n)).length := by
            simp [h2]
          simp only [List.getElem?_eq_getElem hl1, List.getElem?_eq_getElem hl2,
            Option.getD_some, List.getElem_map, List.getElem_range]
        · simp only [hm3, ↓reduceIte]
          have hq_lt : (m - 1) / 4 < m := by omega
          have hlq : (m - 1) / 4 < ((List.range m).map (bfCodeVarsLt n)).length := by
            simp [hq_lt]
          simp only [List.getElem?_eq_getElem hlq, Option.getD_some,
            List.getElem_map, List.getElem_range]

/-- Equivalence between `PSViewSpec L` and `List ℕ × L.Formula ℕ`. -/
def psViewSpecEquiv (L : FirstOrder.Language.{0, 0}) :
    PSViewSpec L ≃ List ℕ × L.Formula ℕ where
  toFun v := (v.proj, v.pred)
  invFun p := ⟨p.1, p.2⟩
  left_inv _ := rfl
  right_inv _ := rfl

/-- Equivalence between `PSJQuerySpec L` and `List (ℕ × ℕ) × L.Formula ℕ`. -/
def psJQuerySpecEquiv (L : FirstOrder.Language.{0, 0}) :
    PSJQuerySpec L ≃ List (ℕ × ℕ) × L.Formula ℕ where
  toFun q := (q.proj, q.pred)
  invFun p := ⟨p.1, p.2⟩
  left_inv _ := rfl
  right_inv _ := rfl

/-- Equivalence between `PSDetSpec L` and its tuple of fields. -/
def psDetSpecEquiv (L : FirstOrder.Language.{0, 0}) :
    PSDetSpec L ≃ List ℕ × List (List (PSViewSpec L)) × PSJQuerySpec L where
  toFun s := (s.arities, s.views, s.query)
  invFun p := ⟨p.1, p.2.1, p.2.2⟩
  left_inv _ := rfl
  right_inv _ := rfl

/-- Equivalence between `PSDetProblem L` and the well-formed subtype of `PSDetSpec L`. -/
def psDetProblemEquiv (L : FirstOrder.Language.{0, 0}) :
    PSDetProblem L ≃ { s : PSDetSpec L // s.IsWellFormed } where
  toFun inst := ⟨inst.toPSDetSpec, inst.wf⟩
  invFun s := ⟨s.1, s.2⟩
  left_inv _ := rfl
  right_inv _ := rfl

/-- `PSDetSpec.IsWellFormed` is decidable. -/
instance instDecidableIsWellFormed (s : PSDetSpec L) : Decidable s.IsWellFormed :=
  decidable_of_iff _ s.isWellFormed_iff.symm

variable (L)

/-- `Primcodable` coding for `PSViewSpec L`. -/
@[instance_reducible]
def primcodablePSViewSpec [Primcodable (Σ l, L.Functions l)] [Primcodable (Σ l, L.Relations l)]
    (hf : Primrec (Sigma.fst : (Σ l, L.Functions l) → ℕ))
    (hr : Primrec (Sigma.fst : (Σ l, L.Relations l) → ℕ)) :
    Primcodable (PSViewSpec L) :=
  let _ : Primcodable (L.Formula ℕ) := primcodableBoundedFormula L hf hr
  Primcodable.ofEquiv (List ℕ × L.Formula ℕ) (psViewSpecEquiv L)

/-- `Primcodable` coding for `PSJQuerySpec L`. -/
@[instance_reducible]
def primcodablePSJQuerySpec [Primcodable (Σ l, L.Functions l)] [Primcodable (Σ l, L.Relations l)]
    (hf : Primrec (Sigma.fst : (Σ l, L.Functions l) → ℕ))
    (hr : Primrec (Sigma.fst : (Σ l, L.Relations l) → ℕ)) :
    Primcodable (PSJQuerySpec L) :=
  let _ : Primcodable (L.Formula ℕ) := primcodableBoundedFormula L hf hr
  Primcodable.ofEquiv (List (ℕ × ℕ) × L.Formula ℕ) (psJQuerySpecEquiv L)

/-- `Primcodable` coding for `PSDetSpec L`. -/
@[instance_reducible]
def primcodablePSDetSpec [Primcodable (Σ l, L.Functions l)] [Primcodable (Σ l, L.Relations l)]
    (hf : Primrec (Sigma.fst : (Σ l, L.Functions l) → ℕ))
    (hr : Primrec (Sigma.fst : (Σ l, L.Relations l) → ℕ)) :
    Primcodable (PSDetSpec L) :=
  let _ : Primcodable (PSViewSpec L) := primcodablePSViewSpec L hf hr
  let _ : Primcodable (PSJQuerySpec L) := primcodablePSJQuerySpec L hf hr
  Primcodable.ofEquiv (List ℕ × List (List (PSViewSpec L)) × PSJQuerySpec L) (psDetSpecEquiv L)

/-- `PSDetSpec.IsWellFormed` is primitive recursive. -/
theorem primrecPred_isWellFormed [Primcodable (Σ l, L.Functions l)]
    [Primcodable (Σ l, L.Relations l)]
    (hf : Primrec (Sigma.fst : (Σ l, L.Functions l) → ℕ))
    (hr : Primrec (Sigma.fst : (Σ l, L.Relations l) → ℕ)) :
    let _ : Primcodable (PSDetSpec L) := primcodablePSDetSpec L hf hr
    PrimrecPred (PSDetSpec.IsWellFormed (L := L)) := by
  let _ : Primcodable (L.Formula ℕ) := primcodableBoundedFormula L hf hr
  let _ : Primcodable (PSViewSpec L) := primcodablePSViewSpec L hf hr
  let _ : Primcodable (PSJQuerySpec L) := primcodablePSJQuerySpec L hf hr
  let _ : Primcodable (PSDetSpec L) := primcodablePSDetSpec L hf hr
  have harities : Primrec (fun s : PSDetSpec L ↦ s.arities) :=
    Primrec.fst.comp (Primrec.of_equiv (e := psDetSpecEquiv L))
  have hviews : Primrec (fun s : PSDetSpec L ↦ s.views) :=
    Primrec.fst.comp (Primrec.snd.comp (Primrec.of_equiv (e := psDetSpecEquiv L)))
  have hquery : Primrec (fun s : PSDetSpec L ↦ s.query) :=
    Primrec.snd.comp (Primrec.snd.comp (Primrec.of_equiv (e := psDetSpecEquiv L)))
  have hvproj : Primrec (fun v : PSViewSpec L ↦ v.proj) :=
    Primrec.fst.comp (Primrec.of_equiv (e := psViewSpecEquiv L))
  have hvpred : Primrec (fun v : PSViewSpec L ↦ v.pred) :=
    Primrec.snd.comp (Primrec.of_equiv (e := psViewSpecEquiv L))
  have hqproj : Primrec (fun q : PSJQuerySpec L ↦ q.proj) :=
    Primrec.fst.comp (Primrec.of_equiv (e := psJQuerySpecEquiv L))
  have hqpred : Primrec (fun q : PSJQuerySpec L ↦ q.pred) :=
    Primrec.snd.comp (Primrec.of_equiv (e := psJQuerySpecEquiv L))
  -- Check each conjunct as a `Primrec` boolean.
  have hc1 : Primrec (fun s : PSDetSpec L ↦ decide (s.views.length = s.arities.length)) :=
    (Primrec.beq.comp (Primrec.list_length.comp hviews)
      (Primrec.list_length.comp harities)).of_eq fun s ↦ by
      by_cases h : s.views.length = s.arities.length <;> simp [h]
  have hvOk : Primrec₂ (fun (a : ℕ) (v : PSViewSpec L) ↦
      (v.proj.all fun c ↦ decide (c < a)) && bfCodeVarsLt a (Encodable.encode v.pred)) := by
    have h1 : Primrec₂ (fun (a : ℕ) (v : PSViewSpec L) ↦ v.proj.all fun c ↦ decide (c < a)) :=
      Primrec.list_all (hvproj.comp Primrec.snd)
        ((Primrec.ite (Primrec.nat_lt.comp Primrec.snd (Primrec.fst.comp Primrec.fst))
          (Primrec.const true) (Primrec.const false)).of_eq fun x ↦ by
            by_cases h : x.2 < x.1.1 <;> simp [h])
    have h2 : Primrec₂ (fun (a : ℕ) (v : PSViewSpec L) ↦
        bfCodeVarsLt a (Encodable.encode v.pred)) :=
      primrec_bfCodeVarsLt.comp Primrec.fst (Primrec.encode.comp (hvpred.comp Primrec.snd))
    exact primrec_bool_and.comp h1 h2
  have hc2 : Primrec (fun s : PSDetSpec L ↦
      (List.range s.arities.length).all fun i ↦
        let a := (s.arities[i]?).getD 0
        ((s.views[i]?).getD []).all (fun v ↦
          (v.proj.all fun c ↦ decide (c < a)) && bfCodeVarsLt a (Encodable.encode v.pred))) := by
    refine Primrec.list_all (Primrec.list_range.comp (Primrec.list_length.comp harities)) ?_
    have ha : Primrec (fun x : PSDetSpec L × ℕ ↦ (x.1.arities[x.2]?).getD 0) :=
      Primrec.option_getD.comp
        (Primrec.list_getElem?.comp (harities.comp Primrec.fst) Primrec.snd) (Primrec.const 0)
    have hvi : Primrec (fun x : PSDetSpec L × ℕ ↦ (x.1.views[x.2]?).getD []) :=
      Primrec.option_getD.comp
        (Primrec.list_getElem?.comp (hviews.comp Primrec.fst) Primrec.snd) (Primrec.const [])
    exact Primrec.list_all hvi (hvOk.comp (ha.comp Primrec.fst) Primrec.snd)
  have hc3 : Primrec (fun s : PSDetSpec L ↦
      s.query.proj.all fun p ↦
        decide (p.1 < s.arities.length) && decide (p.2 < (s.arities[p.1]?).getD 0)) := by
    refine Primrec.list_all (hqproj.comp hquery) ?_
    have h1 : Primrec (fun x : PSDetSpec L × (ℕ × ℕ) ↦ decide (x.2.1 < x.1.arities.length)) :=
      (Primrec.ite (Primrec.nat_lt.comp (Primrec.fst.comp Primrec.snd)
          (Primrec.list_length.comp (harities.comp Primrec.fst)))
        (Primrec.const true) (Primrec.const false)).of_eq fun x ↦ by
          by_cases h : x.2.1 < x.1.arities.length <;> simp [h]
    have ha : Primrec (fun x : PSDetSpec L × (ℕ × ℕ) ↦ (x.1.arities[x.2.1]?).getD 0) :=
      Primrec.option_getD.comp
        (Primrec.list_getElem?.comp (harities.comp Primrec.fst) (Primrec.fst.comp Primrec.snd))
        (Primrec.const 0)
    have h2 : Primrec (fun x : PSDetSpec L × (ℕ × ℕ) ↦
        decide (x.2.2 < (x.1.arities[x.2.1]?).getD 0)) :=
      (Primrec.ite (Primrec.nat_lt.comp (Primrec.snd.comp Primrec.snd) ha)
        (Primrec.const true) (Primrec.const false)).of_eq fun x ↦ by
          by_cases h : x.2.2 < (x.1.arities[x.2.1]?).getD 0 <;> simp [h]
    exact primrec_bool_and.comp h1 h2
  have hc4 : Primrec (fun s : PSDetSpec L ↦
      bfCodeVarsLt s.arities.sum (Encodable.encode s.query.pred)) :=
    primrec_bfCodeVarsLt.comp (Primrec.list_sum harities)
      (Primrec.encode.comp (hqpred.comp hquery))
  have hall : Primrec (fun s : PSDetSpec L ↦
      ((decide (s.views.length = s.arities.length) &&
        (List.range s.arities.length).all fun i ↦
          let a := (s.arities[i]?).getD 0
          ((s.views[i]?).getD []).all fun v ↦
            (v.proj.all fun c ↦ decide (c < a)) && bfCodeVarsLt a (Encodable.encode v.pred)) &&
        s.query.proj.all fun p ↦
          decide (p.1 < s.arities.length) && decide (p.2 < (s.arities[p.1]?).getD 0)) &&
        bfCodeVarsLt s.arities.sum (Encodable.encode s.query.pred)) :=
    primrec_bool_and.comp (primrec_bool_and.comp (primrec_bool_and.comp hc1 hc2) hc3) hc4
  refine PrimrecPred.of_eq (Primrec.eq.comp hall (Primrec.const true)) fun s ↦ ?_
  simp only [Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true, List.mem_range,
    PSDetSpec.isWellFormed_iff]
  have hcode : ∀ φ : L.Formula ℕ, Encodable.encode φ = codeBF φ := encode_eq_codeBF L hf hr
  simp only [hcode, bfCodeVarsLt_codeBF]
  constructor
  · rintro ⟨⟨⟨h1, h2⟩, h3⟩, h4⟩
    refine ⟨h1, ?_, ?_, h4⟩
    · intro i hi v hv
      have hi' := h2 i.1 i.2
      rw [List.getElem?_eq_getElem i.2, List.getElem?_eq_getElem hi,
        Option.getD_some, Option.getD_some] at hi'
      exact hi' v hv
    · intro p hp
      obtain ⟨h1p, h2p⟩ := h3 p hp
      rw [List.getElem?_eq_getElem h1p, Option.getD_some] at h2p
      exact ⟨h1p, h2p⟩
  · rintro ⟨h1, h2, h3, h4⟩
    refine ⟨⟨⟨h1, ?_⟩, ?_⟩, h4⟩
    · intro i hi
      rw [List.getElem?_eq_getElem hi, List.getElem?_eq_getElem (by omega),
        Option.getD_some, Option.getD_some]
      intro v hv
      exact h2 ⟨i, hi⟩ (by omega) v hv
    · intro p hp
      obtain ⟨h1p, h2p⟩ := h3 p hp
      refine ⟨h1p, ?_⟩
      rwa [List.getElem?_eq_getElem h1p, Option.getD_some]

/-- `Primcodable` coding for well-formed problem instances `PSDetProblem L`. -/
@[instance_reducible]
def primcodablePSDetProblem [Primcodable (Σ l, L.Functions l)] [Primcodable (Σ l, L.Relations l)]
    (hf : Primrec (Sigma.fst : (Σ l, L.Functions l) → ℕ))
    (hr : Primrec (Sigma.fst : (Σ l, L.Relations l) → ℕ)) :
    Primcodable (PSDetProblem L) :=
  let _ : Primcodable (PSDetSpec L) := primcodablePSDetSpec L hf hr
  let _ : Primcodable { s : PSDetSpec L // s.IsWellFormed } :=
    Primcodable.subtype (primrecPred_isWellFormed L hf hr)
  Primcodable.ofEquiv { s : PSDetSpec L // s.IsWellFormed } (psDetProblemEquiv L)

/-- Projection `PSViewSpec.proj` is primitive recursive under `primcodablePSViewSpec`. -/
theorem primrec_psViewSpec_proj [Primcodable (Σ l, L.Functions l)]
    [Primcodable (Σ l, L.Relations l)]
    (hf : Primrec (Sigma.fst : (Σ l, L.Functions l) → ℕ))
    (hr : Primrec (Sigma.fst : (Σ l, L.Relations l) → ℕ)) :
    @Primrec (PSViewSpec L) (List ℕ) (primcodablePSViewSpec L hf hr) _ PSViewSpec.proj := by
  let _ : Primcodable (L.Formula ℕ) := primcodableBoundedFormula L hf hr
  let _ : Primcodable (PSViewSpec L) := primcodablePSViewSpec L hf hr
  exact Primrec.fst.comp (Primrec.of_equiv (e := psViewSpecEquiv L))

/-- Projection `fun v ↦ codeBF v.pred` is primitive recursive under `primcodablePSViewSpec`. -/
theorem primrec_psViewSpec_codePred [Primcodable (Σ l, L.Functions l)]
    [Primcodable (Σ l, L.Relations l)]
    (hf : Primrec (Sigma.fst : (Σ l, L.Functions l) → ℕ))
    (hr : Primrec (Sigma.fst : (Σ l, L.Relations l) → ℕ)) :
    @Primrec (PSViewSpec L) ℕ (primcodablePSViewSpec L hf hr) _ (fun v ↦ codeBF v.pred) := by
  let _ : Primcodable (L.Formula ℕ) := primcodableBoundedFormula L hf hr
  let _ : Primcodable (PSViewSpec L) := primcodablePSViewSpec L hf hr
  exact (Primrec.encode.comp (Primrec.snd.comp (Primrec.of_equiv (e := psViewSpecEquiv L)))).of_eq
    fun v ↦ encode_eq_codeBF L hf hr v.pred

/-- Projection `PSJQuerySpec.proj` is primitive recursive under `primcodablePSJQuerySpec`. -/
theorem primrec_psJQuerySpec_proj [Primcodable (Σ l, L.Functions l)]
    [Primcodable (Σ l, L.Relations l)]
    (hf : Primrec (Sigma.fst : (Σ l, L.Functions l) → ℕ))
    (hr : Primrec (Sigma.fst : (Σ l, L.Relations l) → ℕ)) :
    @Primrec (PSJQuerySpec L) (List (ℕ × ℕ)) (primcodablePSJQuerySpec L hf hr) _
      PSJQuerySpec.proj := by
  let _ : Primcodable (L.Formula ℕ) := primcodableBoundedFormula L hf hr
  let _ : Primcodable (PSJQuerySpec L) := primcodablePSJQuerySpec L hf hr
  exact Primrec.fst.comp (Primrec.of_equiv (e := psJQuerySpecEquiv L))

/-- Projection `fun q ↦ codeBF q.pred` is primitive recursive under `primcodablePSJQuerySpec`. -/
theorem primrec_psJQuerySpec_codePred [Primcodable (Σ l, L.Functions l)]
    [Primcodable (Σ l, L.Relations l)]
    (hf : Primrec (Sigma.fst : (Σ l, L.Functions l) → ℕ))
    (hr : Primrec (Sigma.fst : (Σ l, L.Relations l) → ℕ)) :
    @Primrec (PSJQuerySpec L) ℕ (primcodablePSJQuerySpec L hf hr) _ (fun q ↦ codeBF q.pred) := by
  let _ : Primcodable (L.Formula ℕ) := primcodableBoundedFormula L hf hr
  let _ : Primcodable (PSJQuerySpec L) := primcodablePSJQuerySpec L hf hr
  exact (Primrec.encode.comp (Primrec.snd.comp (Primrec.of_equiv (e := psJQuerySpecEquiv L)))).of_eq
    fun q ↦ encode_eq_codeBF L hf hr q.pred

/-- Projection `PSDetSpec.arities` is primitive recursive under `primcodablePSDetSpec`. -/
theorem primrec_psDetSpec_arities [Primcodable (Σ l, L.Functions l)]
    [Primcodable (Σ l, L.Relations l)]
    (hf : Primrec (Sigma.fst : (Σ l, L.Functions l) → ℕ))
    (hr : Primrec (Sigma.fst : (Σ l, L.Relations l) → ℕ)) :
    @Primrec (PSDetSpec L) (List ℕ) (primcodablePSDetSpec L hf hr) _ PSDetSpec.arities := by
  let _ : Primcodable (PSViewSpec L) := primcodablePSViewSpec L hf hr
  let _ : Primcodable (PSJQuerySpec L) := primcodablePSJQuerySpec L hf hr
  let _ : Primcodable (PSDetSpec L) := primcodablePSDetSpec L hf hr
  exact Primrec.fst.comp (Primrec.of_equiv (e := psDetSpecEquiv L))

/-- Projection `PSDetSpec.views` is primitive recursive under `primcodablePSDetSpec`. -/
theorem primrec_psDetSpec_views [Primcodable (Σ l, L.Functions l)]
    [Primcodable (Σ l, L.Relations l)]
    (hf : Primrec (Sigma.fst : (Σ l, L.Functions l) → ℕ))
    (hr : Primrec (Sigma.fst : (Σ l, L.Relations l) → ℕ)) :
    let _ : Primcodable (PSViewSpec L) := primcodablePSViewSpec L hf hr
    @Primrec (PSDetSpec L) (List (List (PSViewSpec L))) (primcodablePSDetSpec L hf hr) _
      PSDetSpec.views := by
  let _ : Primcodable (PSViewSpec L) := primcodablePSViewSpec L hf hr
  let _ : Primcodable (PSJQuerySpec L) := primcodablePSJQuerySpec L hf hr
  let _ : Primcodable (PSDetSpec L) := primcodablePSDetSpec L hf hr
  exact Primrec.fst.comp (Primrec.snd.comp (Primrec.of_equiv (e := psDetSpecEquiv L)))

/-- Projection `PSDetSpec.query` is primitive recursive under `primcodablePSDetSpec`. -/
theorem primrec_psDetSpec_query [Primcodable (Σ l, L.Functions l)]
    [Primcodable (Σ l, L.Relations l)]
    (hf : Primrec (Sigma.fst : (Σ l, L.Functions l) → ℕ))
    (hr : Primrec (Sigma.fst : (Σ l, L.Relations l) → ℕ)) :
    @Primrec (PSDetSpec L) (PSJQuerySpec L) (primcodablePSDetSpec L hf hr)
      (primcodablePSJQuerySpec L hf hr) PSDetSpec.query := by
  let _ : Primcodable (PSViewSpec L) := primcodablePSViewSpec L hf hr
  let _ : Primcodable (PSJQuerySpec L) := primcodablePSJQuerySpec L hf hr
  let _ : Primcodable (PSDetSpec L) := primcodablePSDetSpec L hf hr
  exact Primrec.snd.comp (Primrec.snd.comp (Primrec.of_equiv (e := psDetSpecEquiv L)))

/-- Forgetful map `PSDetProblem.toPSDetSpec` is primitive recursive under `primcodablePSDetProblem`.
-/
theorem primrec_psDetProblem_toPSDetSpec [Primcodable (Σ l, L.Functions l)]
    [Primcodable (Σ l, L.Relations l)]
    (hf : Primrec (Sigma.fst : (Σ l, L.Functions l) → ℕ))
    (hr : Primrec (Sigma.fst : (Σ l, L.Relations l) → ℕ)) :
    @Primrec (PSDetProblem L) (PSDetSpec L) (primcodablePSDetProblem L hf hr)
      (primcodablePSDetSpec L hf hr) PSDetProblem.toPSDetSpec := by
  let _ : Primcodable (PSDetSpec L) := primcodablePSDetSpec L hf hr
  let _ : Primcodable { s : PSDetSpec L // s.IsWellFormed } :=
    Primcodable.subtype (primrecPred_isWellFormed L hf hr)
  let _ : Primcodable (PSDetProblem L) := primcodablePSDetProblem L hf hr
  exact Primrec.subtype_val.comp (Primrec.of_equiv (e := psDetProblemEquiv L))

end SpecCoding

/-! ### Code-level formula combinators and relabeling -/

section CodeCombinators

variable {L : FirstOrder.Language.{0, 0}} {α : Type}

/-- Code-level implication matching `codeBF (φ.imp ψ)`. -/
@[expose]
def codeImp (c₁ c₂ : ℕ) : ℕ := 4 * Nat.pair c₁ c₂ + 3

/-- Code-level negation matching `codeBF φ.not`. -/
@[expose]
def codeNot (c : ℕ) : ℕ := codeImp c 0

/-- Code-level truth matching `codeBF ⊤`. -/
@[expose]
def codeTop : ℕ := codeImp 0 0

/-- Code-level disjunction matching `codeBF (φ ⊔ ψ)`. -/
@[expose]
def codeSup (c₁ c₂ : ℕ) : ℕ := codeImp (codeNot c₁) c₂

/-- Code-level conjunction matching `codeBF (φ ⊓ ψ)`. -/
@[expose]
def codeInf (c₁ c₂ : ℕ) : ℕ := codeNot (codeImp c₁ (codeNot c₂))

/-- Code-level universal quantifier matching `codeBF φ.all`. -/
@[expose]
def codeAll (c : ℕ) : ℕ := 4 * c + 4

/-- Code-level `k`-fold universal quantification matching `codeBF (allN k φ)` and
`codeBF φ.alls`. -/
@[expose]
def codeAllN (k c : ℕ) : ℕ := Nat.rec c (fun _ acc ↦ codeAll acc) k

/-- Code-level bound-variable equality matching `codeBF (boundVarEq a b)`. -/
@[expose]
def codeBoundVarEq (a b : ℕ) : ℕ :=
  4 * Nat.pair (Nat.pair 0 (2 * a) + 1) (Nat.pair 0 (2 * b) + 1) + 1

/-- Code-level finite conjunction matching `codeBF (bigConj fs)`. -/
@[expose]
def codeBigConj (cs : List ℕ) : ℕ := cs.foldr codeInf codeTop

/-- Code-level finite disjunction matching `codeBF (bigDisj fs)`. -/
@[expose]
def codeBigDisj (cs : List ℕ) : ℕ := cs.foldr codeSup 0

theorem codeBF_imp [Encodable α] [Encodable (Σ l, L.Functions l)]
    [Encodable (Σ l, L.Relations l)] {n : ℕ} (φ ψ : L.BoundedFormula α n) :
    codeBF (φ.imp ψ) = codeImp (codeBF φ) (codeBF ψ) := by rfl

theorem codeBF_not [Encodable α] [Encodable (Σ l, L.Functions l)]
    [Encodable (Σ l, L.Relations l)] {n : ℕ} (φ : L.BoundedFormula α n) :
    codeBF φ.not = codeNot (codeBF φ) := by rfl

theorem codeBF_top [Encodable α] [Encodable (Σ l, L.Functions l)]
    [Encodable (Σ l, L.Relations l)] {n : ℕ} :
    codeBF (⊤ : L.BoundedFormula α n) = codeTop := by rfl

theorem codeBF_sup [Encodable α] [Encodable (Σ l, L.Functions l)]
    [Encodable (Σ l, L.Relations l)] {n : ℕ} (φ ψ : L.BoundedFormula α n) :
    codeBF (φ ⊔ ψ) = codeSup (codeBF φ) (codeBF ψ) := by rfl

theorem codeBF_inf [Encodable α] [Encodable (Σ l, L.Functions l)]
    [Encodable (Σ l, L.Relations l)] {n : ℕ} (φ ψ : L.BoundedFormula α n) :
    codeBF (φ ⊓ ψ) = codeInf (codeBF φ) (codeBF ψ) := by rfl

theorem codeBF_allN [Encodable α] [Encodable (Σ l, L.Functions l)]
    [Encodable (Σ l, L.Relations l)] :
    ∀ (k : ℕ) {m : ℕ} (φ : L.BoundedFormula α (m + k)),
      codeBF (allN k φ) = codeAllN k (codeBF φ)
  | 0, _, _ => rfl
  | k + 1, _, φ => by
    rw [allN, codeBF_allN k φ.all]
    change codeAllN k (codeAll (codeBF φ)) = codeAll (codeAllN k (codeBF φ))
    generalize codeBF φ = c
    clear φ
    induction k with
    | zero => rfl
    | succ j ih => exact congrArg codeAll ih

theorem codeBF_alls [Encodable α] [Encodable (Σ l, L.Functions l)]
    [Encodable (Σ l, L.Relations l)] :
    ∀ {n : ℕ} (φ : L.BoundedFormula α n),
      codeBF φ.alls = codeAllN n (codeBF φ)
  | 0, _ => rfl
  | k + 1, φ => by
    rw [BoundedFormula.alls, codeBF_alls φ.all]
    change codeAllN k (codeAll (codeBF φ)) = codeAll (codeAllN k (codeBF φ))
    generalize codeBF φ = c
    clear φ
    induction k with
    | zero => rfl
    | succ j ih => exact congrArg codeAll ih

theorem codeBF_boundVarEq [Encodable (Σ l, L.Functions l)]
    [Encodable (Σ l, L.Relations l)] {n : ℕ} (a b : Fin n) :
    codeBF (boundVarEq (L := L) a b) = codeBoundVarEq a.1 b.1 := by rfl

theorem codeBF_bigConj [Encodable α] [Encodable (Σ l, L.Functions l)]
    [Encodable (Σ l, L.Relations l)] {n : ℕ} (fs : List (L.BoundedFormula α n)) :
    codeBF (bigConj fs) = codeBigConj (fs.map codeBF) := by
  induction fs with
  | nil => rfl
  | cons φ fs ih =>
    simp only [bigConj, List.foldr_cons, codeBF_inf, List.map_cons, codeBigConj] at ih ⊢
    rw [ih]

theorem codeBF_bigDisj [Encodable α] [Encodable (Σ l, L.Functions l)]
    [Encodable (Σ l, L.Relations l)] {n : ℕ} (fs : List (L.BoundedFormula α n)) :
    codeBF (bigDisj fs) = codeBigDisj (fs.map codeBF) := by
  induction fs with
  | nil => rfl
  | cons φ fs ih =>
    simp only [bigDisj, List.foldr_cons, codeBF_sup, List.map_cons, codeBigDisj] at ih ⊢
    rw [ih]

theorem primrec_codeImp : Primrec₂ codeImp :=
  Primrec.nat_add.comp (Primrec.nat_mul.comp (Primrec.const 4) Primrec₂.natPair) (Primrec.const 3)

theorem primrec_codeNot : Primrec codeNot :=
  primrec_codeImp.comp Primrec.id (Primrec.const 0)

theorem primrec_codeSup : Primrec₂ codeSup :=
  primrec_codeImp.comp (primrec_codeNot.comp Primrec.fst) Primrec.snd

theorem primrec_codeInf : Primrec₂ codeInf :=
  primrec_codeNot.comp (primrec_codeImp.comp Primrec.fst (primrec_codeNot.comp Primrec.snd))

theorem primrec_codeAll : Primrec codeAll :=
  Primrec.nat_add.comp (Primrec.nat_mul.comp (Primrec.const 4) Primrec.id) (Primrec.const 4)

theorem primrec_codeAllN : Primrec₂ codeAllN :=
  (Primrec.nat_rec Primrec.id (primrec_codeAll.comp (Primrec.snd.comp Primrec.snd)).to₂).comp
    Primrec.snd Primrec.fst

private theorem primrec_two_mul : Primrec (fun n : ℕ ↦ 2 * n) :=
  Primrec.nat_mul.comp (Primrec.const 2) Primrec.id

theorem primrec_codeBoundVarEq : Primrec₂ codeBoundVarEq :=
  Primrec.nat_add.comp
    (Primrec.nat_mul.comp (Primrec.const 4)
      (Primrec₂.natPair.comp
        (Primrec.succ.comp (Primrec₂.natPair.comp (Primrec.const 0)
          (primrec_two_mul.comp Primrec.fst)))
        (Primrec.succ.comp (Primrec₂.natPair.comp (Primrec.const 0)
          (primrec_two_mul.comp Primrec.snd)))))
    (Primrec.const 1)

theorem primrec_codeBigConj : Primrec codeBigConj :=
  Primrec.list_foldr Primrec.id (Primrec.const codeTop)
    (primrec_codeInf.comp (Primrec.fst.comp Primrec.snd) (Primrec.snd.comp Primrec.snd)).to₂

theorem primrec_codeBigDisj : Primrec codeBigDisj :=
  Primrec.list_foldr Primrec.id (Primrec.const 0)
    (primrec_codeSup.comp (Primrec.fst.comp Primrec.snd) (Primrec.snd.comp Primrec.snd)).to₂

/-- Code-level term relabeling corresponding to `relabelTermToBound`. -/
def relabelTermCode (m : ℕ) (g : ℕ → ℕ) : ℕ → ℕ
  | 0 => 0
  | k + 1 =>
    let p := k.unpair
    if p.1 = 0 then
      if p.2 % 2 = 1 then
        Nat.pair 0 (2 * g (p.2 / 2)) + 1
      else
        Nat.pair 0 (2 * (m + p.2 / 2)) + 1
    else
      match hxs : Encodable.decode₂ (List ℕ) p.2 with
      | some xs =>
        Nat.pair p.1 (Encodable.encode (xs.attach.map fun ⟨x, hx⟩ ↦
          have hlt : x < k + 1 := by
            have h1 := lt_of_mem_decode₂_list hxs hx
            have h2 : p.2 ≤ k := by
              simpa only [p, Nat.pair_unpair] using Nat.right_le_pair p.1 p.2
            omega
          relabelTermCode m g x)) + 1
      | none => 0
termination_by c => c

/-- `relabelTermCode` matches `codeTerm (relabelTermToBound f t h)`. -/
theorem codeTerm_relabelTermToBound [Encodable (Σ l, L.Functions l)] {n m l : ℕ}
    (f : Fin n → Fin m) (g : ℕ → ℕ) (hg : ∀ k : Fin n, g k.1 = (f k).1)
    (t : L.Term (ℕ ⊕ Fin l)) (h : TermVarsLt n t) :
    codeTerm (relabelTermToBound f t h) = relabelTermCode m g (codeTerm t) := by
  induction t with
  | var v =>
    rcases v with k | j
    · unfold relabelTermToBound codeTerm
      rw [relabelTermCode]
      have hmod : (2 * k + 1) % 2 = 1 := by omega
      have hdiv : (2 * k + 1) / 2 = k := by omega
      simp only [Nat.unpair_pair, ↓reduceIte, codeVar, Encodable.encode_nat, hmod, hdiv,
        Fin.val_castAdd, hg ⟨k, h⟩]
    · unfold relabelTermToBound codeTerm
      rw [relabelTermCode]
      have hmod : (2 * j.1) % 2 ≠ 1 := by omega
      have hdiv : (2 * j.1) / 2 = j.1 := by omega
      simp only [Nat.unpair_pair, ↓reduceIte, codeVar, hmod, hdiv, Fin.val_natAdd]
  | @func ar fn ts ih =>
    unfold relabelTermToBound codeTerm
    rw [relabelTermCode]
    simp only [Nat.unpair_pair, Nat.succ_ne_zero, ↓reduceIte]
    split
    · rename_i xs hxs
      rw [Nat.unpair_pair, Encodable.encodek₂] at hxs
      cases hxs
      congr 2
      apply congrArg Encodable.encode
      apply List.ext_getElem (by simp)
      intro idx h1 h2
      simp only [List.getElem_ofFn, List.getElem_map, List.getElem_attach]
      exact ih ⟨idx, by simpa using h1⟩ (h ⟨idx, by simpa using h1⟩)
    · rename_i hnone
      rw [Nat.unpair_pair, Encodable.encodek₂] at hnone
      cases hnone

/-- `relabelTermCode` is primitive recursive in parameters `a : β` and term code `c : ℕ`. -/
theorem primrec_relabelTermCode {β : Type*} [Primcodable β]
    {m : β → ℕ} {g : β → ℕ → ℕ} (hm : Primrec m) (hg : Primrec₂ g) :
    Primrec₂ (fun a c ↦ relabelTermCode (m a) (g a) c) := by
  let step : β → List ℕ → Option ℕ := fun a prev ↦
    if prev.length = 0 then some 0
    else
      let p := (prev.length - 1).unpair
      if p.1 = 0 then
        some (if p.2 % 2 = 1 then
          Nat.pair 0 (2 * g a (p.2 / 2)) + 1
        else
          Nat.pair 0 (2 * (m a + p.2 / 2)) + 1)
      else
        Option.casesOn (motive := fun _ ↦ Option ℕ) (Encodable.decode₂ (List ℕ) p.2)
          (some 0) fun xs ↦
          some (Nat.pair p.1 (Encodable.encode (xs.map fun x ↦ (prev[x]?).getD 0)) + 1)
  have hstep : Primrec₂ step := by
    have hlen : Primrec (fun x : β × List ℕ ↦ x.2.length) :=
      Primrec.list_length.comp Primrec.snd
    have hunp : Primrec (fun x : β × List ℕ ↦ (x.2.length - 1).unpair) :=
      Primrec.unpair.comp (Primrec.nat_sub.comp hlen (Primrec.const 1))
    have hp1 : Primrec (fun x : β × List ℕ ↦ (x.2.length - 1).unpair.1) :=
      Primrec.fst.comp hunp
    have hp2 : Primrec (fun x : β × List ℕ ↦ (x.2.length - 1).unpair.2) :=
      Primrec.snd.comp hunp
    have hvar : Primrec (fun x : β × List ℕ ↦
        some (if (x.2.length - 1).unpair.2 % 2 = 1 then
          Nat.pair 0 (2 * g x.1 ((x.2.length - 1).unpair.2 / 2)) + 1
        else
          Nat.pair 0 (2 * (m x.1 + (x.2.length - 1).unpair.2 / 2)) + 1)) :=
      Primrec.option_some.comp
        (Primrec.ite (Primrec.eq.comp (Primrec.nat_mod.comp hp2 (Primrec.const 2))
            (Primrec.const 1))
          (Primrec.succ.comp (Primrec₂.natPair.comp (Primrec.const 0)
            (primrec_two_mul.comp (hg.comp Primrec.fst
              (Primrec.nat_div.comp hp2 (Primrec.const 2))))))
          (Primrec.succ.comp (Primrec₂.natPair.comp (Primrec.const 0)
            (primrec_two_mul.comp (Primrec.nat_add.comp (hm.comp Primrec.fst)
              (Primrec.nat_div.comp hp2 (Primrec.const 2)))))))
    have hfunc : Primrec (fun x : β × List ℕ ↦
        Option.casesOn (motive := fun _ ↦ Option ℕ)
          (Encodable.decode₂ (List ℕ) (x.2.length - 1).unpair.2) (some 0) fun xs ↦
          some (Nat.pair (x.2.length - 1).unpair.1
            (Encodable.encode (xs.map fun y ↦ (x.2[y]?).getD 0)) + 1)) :=
      Primrec.option_casesOn (Primrec.decode₂.comp hp2) (Primrec.const (some 0))
        (Primrec.option_some.comp (Primrec.succ.comp
          (Primrec₂.natPair.comp (hp1.comp Primrec.fst)
            (Primrec.encode.comp
              (Primrec.list_map Primrec.snd
                (Primrec.option_getD.comp
                  (Primrec.list_getElem?.comp (Primrec.snd.comp (Primrec.fst.comp Primrec.fst))
                    Primrec.snd)
                  (Primrec.const 0)))))))
    exact Primrec.ite (Primrec.eq.comp hlen (Primrec.const 0)) (Primrec.const (some 0))
      (Primrec.ite (Primrec.eq.comp hp1 (Primrec.const 0)) hvar hfunc)
  refine Primrec.nat_strong_rec (fun a c ↦ relabelTermCode (m a) (g a) c) hstep fun a c ↦ ?_
  dsimp only [step]
  rw [List.length_map, List.length_range]
  cases c with
  | zero => simp [relabelTermCode]
  | succ k =>
    simp only [Nat.add_eq_zero_iff, one_ne_zero, and_false, ↓reduceIte, Nat.add_sub_cancel]
    rw [relabelTermCode]
    dsimp only
    by_cases hp0 : k.unpair.1 = 0
    · simp only [hp0, ↓reduceIte]
    · simp only [hp0, ↓reduceIte]
      split
      · rename_i xs hxs
        rw [hxs]
        simp only [Option.some.injEq]
        congr 3
        apply List.ext_getElem (by simp)
        intro idx h1 h2
        simp only [List.getElem_map, List.getElem_attach]
        have hidx : idx < xs.length := by simpa only [List.length_map] using h1
        have hlt : xs[idx] < k + 1 := by
          have h1' := lt_of_mem_decode₂_list hxs (List.getElem_mem hidx)
          have h2' : k.unpair.2 ≤ k := by
            simpa only [Nat.pair_unpair] using Nat.right_le_pair k.unpair.1 k.unpair.2
          omega
        have hlx : xs[idx] < ((List.range (k + 1)).map (relabelTermCode (m a) (g a))).length := by
          simp [hlt]
        simp only [List.getElem?_eq_getElem hlx, Option.getD_some,
          List.getElem_map, List.getElem_range]
      · rename_i hnone
        rw [hnone]

/-- Code-level formula relabeling corresponding to `relabelToBound`. -/
def relabelBFCode (m : ℕ) (g : ℕ → ℕ) (c : ℕ) : ℕ :=
  if hc : c = 0 then 0
  else
    let q := (c - 1) / 4
    have hq_lt : q < c := by dsimp only [q]; omega
    if c % 4 = 1 then
      4 * Nat.pair (relabelTermCode m g q.unpair.1) (relabelTermCode m g q.unpair.2) + 1
    else if c % 4 = 2 then
      match Encodable.decode₂ (List ℕ) q.unpair.2 with
      | some xs => 4 * Nat.pair q.unpair.1 (Encodable.encode (xs.map (relabelTermCode m g))) + 2
      | none => 0
    else if c % 4 = 3 then
      have h1_lt : q.unpair.1 < c := lt_of_le_of_lt
        (by simpa only [Nat.pair_unpair] using Nat.left_le_pair q.unpair.1 q.unpair.2) hq_lt
      have h2_lt : q.unpair.2 < c := lt_of_le_of_lt
        (by simpa only [Nat.pair_unpair] using Nat.right_le_pair q.unpair.1 q.unpair.2) hq_lt
      4 * Nat.pair (relabelBFCode m g q.unpair.1) (relabelBFCode m g q.unpair.2) + 3
    else
      4 * relabelBFCode m g q + 4
termination_by c

/-- `relabelBFCode` matches `codeBF (relabelToBound f φ h)`. -/
theorem codeBF_relabelToBound [Encodable (Σ l, L.Functions l)] [Encodable (Σ l, L.Relations l)]
    {n m l : ℕ} (f : Fin n → Fin m) (g : ℕ → ℕ) (hg : ∀ k : Fin n, g k.1 = (f k).1)
    (φ : L.BoundedFormula ℕ l) (h : FormulaVarsLt n φ) :
    codeBF (relabelToBound f φ h) = relabelBFCode m g (codeBF φ) := by
  induction φ with
  | falsum => rw [relabelToBound, codeBF, codeBF, relabelBFCode]; simp
  | equal t₁ t₂ =>
    rw [relabelToBound, codeBF, codeBF, relabelBFCode]
    obtain ⟨hne, hm1, hdiv⟩ := code_tag1 (Nat.pair (codeTerm t₁) (codeTerm t₂))
    simp only [hne, ↓reduceDIte, hm1, ↓reduceIte, hdiv, Nat.unpair_pair,
      codeTerm_relabelTermToBound f g hg t₁ h.1, codeTerm_relabelTermToBound f g hg t₂ h.2]
  | @rel _ ar R ts =>
    rw [relabelToBound, codeBF, codeBF, relabelBFCode]
    obtain ⟨hne, hm2, hdiv⟩ := code_tag2
      (Nat.pair (Encodable.encode (⟨ar, R⟩ : Σ l, L.Relations l))
        (Encodable.encode (List.ofFn fun i : Fin ar ↦ codeTerm (ts i))))
    have h21 : (2 : ℕ) ≠ 1 := by decide
    simp only [hne, ↓reduceDIte, hm2, h21, ↓reduceIte, hdiv, Nat.unpair_pair, Encodable.encodek₂]
    congr 3
    apply congrArg Encodable.encode
    apply List.ext_getElem (by simp)
    intro idx h1 h2
    simp only [List.getElem_ofFn, List.getElem_map]
    exact codeTerm_relabelTermToBound f g hg (ts ⟨idx, by simpa using h1⟩)
      (h ⟨idx, by simpa using h1⟩)
  | imp φ₁ φ₂ ih₁ ih₂ =>
    rw [relabelToBound, codeBF, codeBF, relabelBFCode]
    obtain ⟨hne, hm3, hdiv⟩ := code_tag3 (Nat.pair (codeBF φ₁) (codeBF φ₂))
    have h31 : (3 : ℕ) ≠ 1 := by decide
    have h32 : (3 : ℕ) ≠ 2 := by decide
    simp only [hne, ↓reduceDIte, hm3, h31, h32, ↓reduceIte, hdiv, Nat.unpair_pair,
      ih₁ h.1, ih₂ h.2]
  | all φ ih =>
    rw [relabelToBound, codeBF, codeBF, relabelBFCode]
    obtain ⟨hne, hm1, hm2, hm3, hdiv⟩ := code_tag4 (codeBF φ)
    simp only [hne, ↓reduceDIte, hm1, hm2, hm3, ↓reduceIte, hdiv, ih h]

/-- `relabelBFCode` is primitive recursive in parameters `a : β` and formula code `c : ℕ`. -/
theorem primrec_relabelBFCode {β : Type*} [Primcodable β]
    {m : β → ℕ} {g : β → ℕ → ℕ} (hm : Primrec m) (hg : Primrec₂ g) :
    Primrec₂ (fun a c ↦ relabelBFCode (m a) (g a) c) := by
  have hterm := primrec_relabelTermCode hm hg
  let step : β → List ℕ → Option ℕ := fun a prev ↦
    let c := prev.length
    if c = 0 then some 0
    else
      let q := (c - 1) / 4
      if c % 4 = 1 then
        some (4 * Nat.pair (relabelTermCode (m a) (g a) q.unpair.1)
          (relabelTermCode (m a) (g a) q.unpair.2) + 1)
      else if c % 4 = 2 then
        Option.casesOn (motive := fun _ ↦ Option ℕ) (Encodable.decode₂ (List ℕ) q.unpair.2)
          (some 0) fun xs ↦
          some (4 * Nat.pair q.unpair.1
            (Encodable.encode (xs.map (relabelTermCode (m a) (g a)))) + 2)
      else if c % 4 = 3 then
        some (4 * Nat.pair ((prev[q.unpair.1]?).getD 0) ((prev[q.unpair.2]?).getD 0) + 3)
      else
        some (4 * (prev[q]?).getD 0 + 4)
  have hstep : Primrec₂ step := by
    have hc : Primrec (fun x : β × List ℕ ↦ x.2.length) :=
      Primrec.list_length.comp Primrec.snd
    have hq : Primrec (fun x : β × List ℕ ↦ (x.2.length - 1) / 4) :=
      Primrec.nat_div.comp (Primrec.nat_sub.comp hc (Primrec.const 1)) (Primrec.const 4)
    have hc4 : Primrec (fun x : β × List ℕ ↦ x.2.length % 4) :=
      Primrec.nat_mod.comp hc (Primrec.const 4)
    have hq1 : Primrec (fun x : β × List ℕ ↦ ((x.2.length - 1) / 4).unpair.1) :=
      Primrec.fst.comp (Primrec.unpair.comp hq)
    have hq2 : Primrec (fun x : β × List ℕ ↦ ((x.2.length - 1) / 4).unpair.2) :=
      Primrec.snd.comp (Primrec.unpair.comp hq)
    have hrel : Primrec (fun x : β × List ℕ ↦
        Option.casesOn (motive := fun _ ↦ Option ℕ)
          (Encodable.decode₂ (List ℕ) ((x.2.length - 1) / 4).unpair.2) (some 0) fun xs ↦
          some (4 * Nat.pair ((x.2.length - 1) / 4).unpair.1
            (Encodable.encode (xs.map (relabelTermCode (m x.1) (g x.1)))) + 2)) :=
      Primrec.option_casesOn (Primrec.decode₂.comp hq2) (Primrec.const (some 0))
        (Primrec.option_some.comp (Primrec.nat_add.comp
          (Primrec.nat_mul.comp (Primrec.const 4)
            (Primrec₂.natPair.comp (hq1.comp Primrec.fst)
              (Primrec.encode.comp (Primrec.list_map Primrec.snd
                (hterm.comp (Primrec.fst.comp (Primrec.fst.comp Primrec.fst)) Primrec.snd)))))
          (Primrec.const 2)))
    refine Primrec.ite (Primrec.eq.comp hc (Primrec.const 0)) (Primrec.const (some 0)) ?_
    refine Primrec.ite (Primrec.eq.comp hc4 (Primrec.const 1))
      (Primrec.option_some.comp (Primrec.nat_add.comp
        (Primrec.nat_mul.comp (Primrec.const 4)
          (Primrec₂.natPair.comp (hterm.comp Primrec.fst hq1) (hterm.comp Primrec.fst hq2)))
        (Primrec.const 1))) ?_
    refine Primrec.ite (Primrec.eq.comp hc4 (Primrec.const 2)) hrel ?_
    refine Primrec.ite (Primrec.eq.comp hc4 (Primrec.const 3))
      (Primrec.option_some.comp (Primrec.nat_add.comp
        (Primrec.nat_mul.comp (Primrec.const 4)
          (Primrec₂.natPair.comp
            (Primrec.option_getD.comp (Primrec.list_getElem?.comp Primrec.snd hq1)
              (Primrec.const 0))
            (Primrec.option_getD.comp (Primrec.list_getElem?.comp Primrec.snd hq2)
              (Primrec.const 0))))
        (Primrec.const 3))) ?_
    exact Primrec.option_some.comp (Primrec.nat_add.comp
      (Primrec.nat_mul.comp (Primrec.const 4)
        (Primrec.option_getD.comp (Primrec.list_getElem?.comp Primrec.snd hq) (Primrec.const 0)))
      (Primrec.const 4))
  refine Primrec.nat_strong_rec (fun a c ↦ relabelBFCode (m a) (g a) c) hstep fun a c ↦ ?_
  dsimp only [step]
  rw [List.length_map, List.length_range, relabelBFCode]
  dsimp only
  by_cases hc0 : c = 0
  · simp only [hc0, ↓reduceIte, ↓reduceDIte]
  · simp only [hc0, ↓reduceIte, ↓reduceDIte]
    by_cases hc1 : c % 4 = 1
    · simp only [hc1, ↓reduceIte]
    · simp only [hc1, ↓reduceIte]
      by_cases hc2 : c % 4 = 2
      · simp only [hc2, ↓reduceIte]
        cases Encodable.decode₂ (List ℕ) ((c - 1) / 4).unpair.2 <;> rfl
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
              ((List.range c).map (relabelBFCode (m a) (g a))).length := by simp [h1]
          have hl2 : ((c - 1) / 4).unpair.2 <
              ((List.range c).map (relabelBFCode (m a) (g a))).length := by simp [h2]
          simp only [List.getElem?_eq_getElem hl1, List.getElem?_eq_getElem hl2,
            Option.getD_some, List.getElem_map, List.getElem_range]
        · simp only [hc3, ↓reduceIte]
          have hq_lt : (c - 1) / 4 < c := by omega
          have hlq : (c - 1) / 4 <
              ((List.range c).map (relabelBFCode (m a) (g a))).length := by simp [hq_lt]
          simp only [List.getElem?_eq_getElem hlq, Option.getD_some,
            List.getElem_map, List.getElem_range]

end CodeCombinators

/-! ### Bridge to `CslibFrontier`'s `BoundedFormula.RawCoding` on relational languages -/

section RawCodingBridge

open Cslib.Logic.FO

/-- Translate a `(depth, codeBF)` pair for a relational language sentence/bounded formula directly
to `Cslib.Logic.FO.RawFormula`. -/
def codeBFToRaw (p : ℕ × ℕ) : RawFormula :=
  let n := p.1
  let m := p.2
  if hm : m = 0 then .falsum
  else
    let q := (m - 1) / 4
    have hq_lt : q < m := by dsimp only [q]; omega
    if m % 4 = 1 then
      .equal ((q.unpair.1 - 1).unpair.2) ((q.unpair.2 - 1).unpair.2)
    else if m % 4 = 2 then
      match Encodable.decode₂ (List ℕ) q.unpair.2 with
      | some xs => .rel q.unpair.1 (xs.map fun x ↦ (x - 1).unpair.2)
      | none => .falsum
    else if m % 4 = 3 then
      have h1_lt : q.unpair.1 < m := lt_of_le_of_lt
        (by simpa only [Nat.pair_unpair] using Nat.left_le_pair q.unpair.1 q.unpair.2) hq_lt
      have h2_lt : q.unpair.2 < m := lt_of_le_of_lt
        (by simpa only [Nat.pair_unpair] using Nat.right_le_pair q.unpair.1 q.unpair.2) hq_lt
      .imp (codeBFToRaw (n, q.unpair.1)) (codeBFToRaw (n, q.unpair.2))
    else
      .all (2 * n) (codeBFToRaw (n + 1, q))
termination_by p.2

/-- In a relational language, every term is a variable, so `(codeTerm t - 1).unpair.2 = rawTerm t`.
-/
private theorem unpair_codeTerm_eq_rawTerm {L : FirstOrder.Language.{0, 0}} [L.IsRelational]
    [Encodable (Σ l, L.Functions l)] {n : ℕ} (t : L.Term (Empty ⊕ Fin n)) :
    (codeTerm t - 1).unpair.2 = BoundedFormula.rawTerm t := by
  cases t with
  | var v =>
    rcases v with e | i
    · exact e.elim
    · simp only [codeTerm, Nat.add_sub_cancel, Nat.unpair_pair, codeVar,
        BoundedFormula.rawTerm_var, BoundedFormula.rawVar_inr]
  | func f _ => exact IsEmpty.elim inferInstance f

/-- On any relational language, `codeBFToRaw (n, codeBF φ) = φ.toRaw`. -/
theorem codeBFToRaw_codeBF {L : FirstOrder.Language.{0, 0}} [L.IsRelational]
    [Encodable (Σ l, L.Functions l)] [Encodable (Σ l, L.Relations l)] :
    ∀ {n : ℕ} (φ : L.BoundedFormula Empty n),
      codeBFToRaw (n, codeBF φ) = φ.toRaw
  | n, .falsum => by rw [codeBF, codeBFToRaw]; simp [BoundedFormula.toRaw_falsum]
  | n, .equal t₁ t₂ => by
    rw [codeBF, codeBFToRaw]
    obtain ⟨hne, hm1, hdiv⟩ := code_tag1 (Nat.pair (codeTerm t₁) (codeTerm t₂))
    simp only [hne, ↓reduceDIte, hm1, ↓reduceIte, hdiv, Nat.unpair_pair,
      unpair_codeTerm_eq_rawTerm, BoundedFormula.toRaw_equal]
  | n, @BoundedFormula.rel _ _ _ l R ts => by
    rw [codeBF, codeBFToRaw]
    obtain ⟨hne, hm2, hdiv⟩ := code_tag2
      (Nat.pair (Encodable.encode (⟨l, R⟩ : Σ l, L.Relations l))
        (Encodable.encode (List.ofFn fun i : Fin l ↦ codeTerm (ts i))))
    have h21 : (2 : ℕ) ≠ 1 := by decide
    simp only [hne, ↓reduceDIte, hm2, h21, ↓reduceIte, hdiv, Nat.unpair_pair, Encodable.encodek₂,
      BoundedFormula.toRaw_rel, List.map_ofFn]
    congr 1
    apply List.ext_getElem (by simp)
    intro idx h1 h2
    simp only [List.getElem_ofFn, Function.comp_apply, unpair_codeTerm_eq_rawTerm]
  | n, .imp φ₁ φ₂ => by
    rw [codeBF, codeBFToRaw]
    obtain ⟨hne, hm3, hdiv⟩ := code_tag3 (Nat.pair (codeBF φ₁) (codeBF φ₂))
    have h31 : (3 : ℕ) ≠ 1 := by decide
    have h32 : (3 : ℕ) ≠ 2 := by decide
    simp only [hne, ↓reduceDIte, hm3, h31, h32, ↓reduceIte, hdiv, Nat.unpair_pair,
      codeBFToRaw_codeBF φ₁, codeBFToRaw_codeBF φ₂, BoundedFormula.toRaw_imp]
  | n, .all φ => by
    rw [codeBF, codeBFToRaw]
    obtain ⟨hne, hm1, hm2, hm3, hdiv⟩ := code_tag4 (codeBF φ)
    simp only [hne, ↓reduceDIte, hm1, hm2, hm3, ↓reduceIte, hdiv, codeBFToRaw_codeBF φ,
      BoundedFormula.toRaw_all]

/-- `codeBFToRaw` is primitive recursive. -/
theorem primrec_codeBFToRaw : Primrec codeBFToRaw := by
  let step : ℕ × ℕ → List RawFormula → Option RawFormula := fun p res ↦
    let n := p.1
    let m := p.2
    if m = 0 then some .falsum
    else
      let q := (m - 1) / 4
      if m % 4 = 1 then
        some (.equal ((q.unpair.1 - 1).unpair.2) ((q.unpair.2 - 1).unpair.2))
      else if m % 4 = 2 then
        Option.casesOn (motive := fun _ ↦ Option RawFormula)
          (Encodable.decode₂ (List ℕ) q.unpair.2) (some .falsum) fun xs ↦
          some (.rel q.unpair.1 (xs.map fun x ↦ (x - 1).unpair.2))
      else if m % 4 = 3 then
        some (.imp ((res[0]?).getD .falsum) ((res[1]?).getD .falsum))
      else
        some (.all (2 * n) ((res[0]?).getD .falsum))
  have hq : Primrec (fun p : ℕ × ℕ ↦ (p.2 - 1) / 4) :=
    Primrec.nat_div.comp (Primrec.nat_sub.comp Primrec.snd (Primrec.const 1)) (Primrec.const 4)
  have hm4 : Primrec (fun p : ℕ × ℕ ↦ p.2 % 4) :=
    Primrec.nat_mod.comp Primrec.snd (Primrec.const 4)
  have hq1 : Primrec (fun p : ℕ × ℕ ↦ ((p.2 - 1) / 4).unpair.1) :=
    Primrec.fst.comp (Primrec.unpair.comp hq)
  have hq2 : Primrec (fun p : ℕ × ℕ ↦ ((p.2 - 1) / 4).unpair.2) :=
    Primrec.snd.comp (Primrec.unpair.comp hq)
  have hunp2 : Primrec (fun x : ℕ ↦ (x - 1).unpair.2) :=
    Primrec.snd.comp (Primrec.unpair.comp (Primrec.nat_sub.comp Primrec.id (Primrec.const 1)))
  have hstep : Primrec₂ step := by
    have hp1 : Primrec (fun x : (ℕ × ℕ) × List RawFormula ↦ x.1.1) :=
      Primrec.fst.comp Primrec.fst
    have hp2 : Primrec (fun x : (ℕ × ℕ) × List RawFormula ↦ x.1.2) :=
      Primrec.snd.comp Primrec.fst
    have hm4' : Primrec (fun x : (ℕ × ℕ) × List RawFormula ↦ x.1.2 % 4) :=
      hm4.comp Primrec.fst
    have hq1' : Primrec (fun x : (ℕ × ℕ) × List RawFormula ↦ ((x.1.2 - 1) / 4).unpair.1) :=
      hq1.comp Primrec.fst
    have hq2' : Primrec (fun x : (ℕ × ℕ) × List RawFormula ↦ ((x.1.2 - 1) / 4).unpair.2) :=
      hq2.comp Primrec.fst
    have hrel : Primrec (fun x : (ℕ × ℕ) × List RawFormula ↦
        Option.casesOn (motive := fun _ ↦ Option RawFormula)
          (Encodable.decode₂ (List ℕ) ((x.1.2 - 1) / 4).unpair.2)
          (some RawFormula.falsum) fun xs ↦
            some (.rel ((x.1.2 - 1) / 4).unpair.1 (xs.map fun y ↦ (y - 1).unpair.2))) :=
      Primrec.option_casesOn (Primrec.decode₂.comp hq2')
        (Primrec.const (some RawFormula.falsum))
        (Primrec.option_some.comp (RawFormula.primrec_rel (hq1'.comp Primrec.fst)
          (Primrec.list_map Primrec.snd (hunp2.comp Primrec.snd).to₂)))
    refine Primrec.ite (Primrec.eq.comp hp2 (Primrec.const 0))
      (Primrec.const (some RawFormula.falsum)) ?_
    refine Primrec.ite (Primrec.eq.comp hm4' (Primrec.const 1))
      (Primrec.option_some.comp (RawFormula.primrec_equal (hunp2.comp hq1') (hunp2.comp hq2'))) ?_
    refine Primrec.ite (Primrec.eq.comp hm4' (Primrec.const 2)) hrel ?_
    refine Primrec.ite (Primrec.eq.comp hm4' (Primrec.const 3))
      (Primrec.option_some.comp (RawFormula.primrec_imp
        (Primrec.option_getD.comp
          (Primrec.list_getElem?.comp Primrec.snd (Primrec.const 0))
          (Primrec.const RawFormula.falsum))
        (Primrec.option_getD.comp
          (Primrec.list_getElem?.comp Primrec.snd (Primrec.const 1))
          (Primrec.const RawFormula.falsum)))) ?_
    exact Primrec.option_some.comp (RawFormula.primrec_all (primrec_two_mul.comp hp1)
      (Primrec.option_getD.comp
        (Primrec.list_getElem?.comp Primrec.snd (Primrec.const 0))
        (Primrec.const RawFormula.falsum)))
  refine Primrec.nat_omega_rec' codeBFToRaw Primrec.snd primrec_validBFChildren hstep ?_ ?_
  · intro ⟨n, m⟩ p' hp'
    unfold validBFChildren at hp'
    dsimp only at hp'
    split_ifs at hp' with hm0 hm1 hm2 hm3
    · cases hp'
    · cases hp'
    · cases hp'
    · simp only [List.mem_cons, List.not_mem_nil, or_false] at hp'
      have hq_lt : (m - 1) / 4 < m := by omega
      rcases hp' with rfl | rfl
      · have hle : ((m - 1) / 4).unpair.1 ≤ (m - 1) / 4 := by
          simpa only [Nat.pair_unpair] using
            Nat.left_le_pair ((m - 1) / 4).unpair.1 ((m - 1) / 4).unpair.2
        exact lt_of_le_of_lt hle hq_lt
      · have hle : ((m - 1) / 4).unpair.2 ≤ (m - 1) / 4 := by
          simpa only [Nat.pair_unpair] using
            Nat.right_le_pair ((m - 1) / 4).unpair.1 ((m - 1) / 4).unpair.2
        exact lt_of_le_of_lt hle hq_lt
    · simp only [List.mem_cons, List.not_mem_nil, or_false] at hp'
      subst hp'
      dsimp only
      omega
  · intro ⟨n, m⟩
    dsimp only [step]
    unfold validBFChildren
    dsimp only
    rw [codeBFToRaw]
    dsimp only
    by_cases hm0 : m = 0
    · simp only [hm0, ↓reduceIte, ↓reduceDIte]
    · simp only [hm0, ↓reduceIte, ↓reduceDIte]
      by_cases hm1 : m % 4 = 1
      · simp only [hm1, ↓reduceIte]
      · simp only [hm1, ↓reduceIte]
        by_cases hm2 : m % 4 = 2
        · simp only [hm2, ↓reduceIte]
          cases Encodable.decode₂ (List ℕ) ((m - 1) / 4).unpair.2 <;> rfl
        · simp only [hm2, ↓reduceIte]
          by_cases hm3 : m % 4 = 3
          · simp only [hm3, ↓reduceIte, List.map_cons, List.map_nil, List.getElem?_cons_zero,
              List.getElem?_cons_succ, Option.getD_some]
          · simp only [hm3, ↓reduceIte, List.map_cons, List.map_nil, List.getElem?_cons_zero,
              Option.getD_some]

/-- For any finite relational language `L`, the identity map from `primcodableBoundedFormula` to
`CslibFrontier`'s `BoundedFormula.primcodableRaw` on `L.Sentence` is primitive recursive. -/
theorem primrec_id_to_rawCoding (L : FirstOrder.Language.{0, 0}) [L.IsRelational]
    [hpf : Primcodable (Σ l, L.Functions l)] [Primcodable (Σ l, L.Relations l)]
    [Finite (Σ l, L.Relations l)]
    (hf : Primrec (Sigma.fst : (Σ l, L.Functions l) → ℕ))
    (hr : Primrec (Sigma.fst : (Σ l, L.Relations l) → ℕ)) :
    @Primrec L.Sentence L.Sentence
      (primcodableBoundedFormula L hf hr)
      (BoundedFormula.primcodableRaw (L := L) (α := Empty) (n := 0))
      id := by
  let _ : Primcodable L.Sentence := primcodableBoundedFormula L hf hr
  have hraw : Primrec (fun φ : L.Sentence ↦ φ.toRaw) :=
    (primrec_codeBFToRaw.comp (Primrec.pair (Primrec.const 0) Primrec.encode)).of_eq fun φ ↦ by
      rw [encode_eq_codeBF L hf hr φ]
      exact @codeBFToRaw_codeBF L _ hpf.toEncodable _ 0 φ
  exact (@BoundedFormula.primrec_iff_primrec_toRaw L Empty 0 _ _ _ _ L.Sentence
    (primcodableBoundedFormula L hf hr) id).2 hraw

end RawCodingBridge

end Papers.arxiv_2411_08874
