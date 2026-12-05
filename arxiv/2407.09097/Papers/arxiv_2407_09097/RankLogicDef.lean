module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Moritz Lichter, Benedikt Pago, "Limitations
   of Affine Integer Relaxations for Solving Constraint Satisfaction Problems",
   arXiv:2407.09097, https://arxiv.org/abs/2407.09097. Original paper copyright (c) 2026 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2407_09097.RankLogic
import Mathlib.FieldTheory.Finite.Basic
import Mathlib.Tactic.FinCases

/-!
# `FPR_P`-Definability of Linear Systems, `CSP(ℤ_q^[r])`, and `OR_T[ℤ_2^[3], ℤ_3^[3]]`

This module establishes:
- `fprDefinable_linearSystemClass`: `LinearSystemClass q` is definable in `FPR_P` for prime `q ∈ P`.
- `fprDefinable_cosetCSP_zmod`: `CSP(ℤ_q^[r])` is definable in `FPR_P` via Lemma 2.5.
- `fprDefinable_orTractable` and `fprDefinable_orTractable_Z2_Z3`: order-free `FPR_P`-definability
  of the tractable homomorphism OR-construction (`CSP(OR_T[ℤ_2^[3], ℤ_3^[3]])` in `FPR_{2, 3}`).
-/

public section

namespace Papers.arxiv_2407_09097

open FirstOrder Language Structure Finset CategoryTheory
open Cslib.Logic Cslib.Logic.FO

/-! ### `FPR_P`-Definability of Linear Equation Systems and `CSP(ℤ_q^[r])` -/

/-- FO formula asserting that a `(LinEqLang q)`-structure satisfies `IsWellFormedLinEq q`. -/
private noncomputable def linEqWellFormedFormula (q : ℕ) [NeZero q] :
    (LinEqLang q).Sentence :=
  let uniqRhs : (LinEqLang q).Formula (Empty ⊕ Fin 1) :=
    (Relations.formula (L := LinEqLang q) LinEqRel.eq (fun _ ↦ Term.var (.inr 0))) ⟹
      (Formula.iSup fun b : ZMod q ↦
        Relations.formula (L := LinEqLang q) (LinEqRel.rhs b) (fun _ ↦ Term.var (.inr 0)) ⊓
        Formula.iInf fun b' : ZMod q ↦
          let _ : Decidable (b' = b) := Classical.dec _
          if b' = b then ⊤
          else ∼(Relations.formula (L := LinEqLang q) (LinEqRel.rhs b')
            (fun _ ↦ Term.var (.inr 0))))
  let uniqCoeff : (LinEqLang q).Formula (Empty ⊕ Fin 2) :=
    Formula.iInf fun c₁ : ZMod q ↦ Formula.iInf fun c₂ : ZMod q ↦
      let _ : Decidable (c₁ = c₂) := Classical.dec _
      if c₁ = c₂ then ⊤
      else ∼(Relations.formula (L := LinEqLang q) (LinEqRel.coeff c₁)
            ![Term.var (.inr 0), Term.var (.inr 1)] ⊓
        Relations.formula (L := LinEqLang q) (LinEqRel.coeff c₂)
            ![Term.var (.inr 0), Term.var (.inr 1)])
  Formula.iAlls (Fin 1) uniqRhs ⊓ Formula.iAlls (Fin 2) uniqCoeff

private theorem realize_linEqWellFormedFormula (q : ℕ) [NeZero q] (M : Type*)
    [(LinEqLang q).Structure M] :
    M ⊨ linEqWellFormedFormula q ↔ IsWellFormedLinEq q M := by
  classical
  simp only [Sentence.Realize, linEqWellFormedFormula, Formula.realize_inf, Formula.realize_iAlls,
    Formula.realize_imp, Formula.realize_iSup, Formula.realize_iInf, isWellFormedLinEq_iff]
  simp only [Relations.formula, Formula.Realize, BoundedFormula.realize_rel,
    Term.realize_relabel, Term.realize_var, Function.comp_apply, Sum.elim_inl, Sum.elim_inr]
  refine and_congr ?_ ?_
  · constructor
    · intro h e he
      have h1 := h (fun _ ↦ e) (by convert he using 1; funext i; fin_cases i; rfl)
      obtain ⟨b, hb, hbu⟩ := h1
      refine ⟨b, by convert hb using 1; funext i; fin_cases i; rfl, fun b' hb' ↦ ?_⟩
      by_contra hne
      have h2 := hbu b'
      simp only [hne, ↓reduceIte, BoundedFormula.realize_not, BoundedFormula.realize_rel,
        Term.realize_relabel, Term.realize_var, Function.comp_apply, Sum.elim_inl,
        Sum.elim_inr] at h2
      exact h2 (by convert hb' using 1; funext i; fin_cases i; rfl)
    · intro h t he
      obtain ⟨b, hb, hbu⟩ := h (t 0) (by convert he using 1; funext i; fin_cases i; rfl)
      refine ⟨b, by convert hb using 1; funext i; fin_cases i; rfl, fun b' ↦ ?_⟩
      split_ifs with hbb
      · exact BoundedFormula.realize_top.mpr trivial
      · simp only [BoundedFormula.realize_not, BoundedFormula.realize_rel, Term.realize_relabel,
          Term.realize_var, Function.comp_apply, Sum.elim_inl, Sum.elim_inr]
        intro hb'
        exact hbb (hbu b' (by convert hb' using 1; funext i; fin_cases i; rfl))
  · constructor
    · intro h e x c₁ c₂ h1 h2
      by_contra hne
      have h3 := h ![e, x] c₁ c₂
      simp only [hne, ↓reduceIte, BoundedFormula.realize_not, BoundedFormula.realize_inf,
        BoundedFormula.realize_rel, Term.realize_relabel] at h3
      exact h3 ⟨by convert h1 using 1; funext i; fin_cases i <;> rfl,
        by convert h2 using 1; funext i; fin_cases i <;> rfl⟩
    · intro h t c₁ c₂
      split_ifs with hcc
      · exact BoundedFormula.realize_top.mpr trivial
      · simp only [BoundedFormula.realize_not, BoundedFormula.realize_inf,
          BoundedFormula.realize_rel, Term.realize_relabel]
        rintro ⟨h1, h2⟩
        exact hcc (h (t 0) (t 1) c₁ c₂
          (by convert h1 using 1; funext i; fin_cases i <;> rfl)
          (by convert h2 using 1; funext i; fin_cases i <;> rfl))

/-- For any prime `q ∈ P`, solvability of linear equation systems over `ZMod q`
(`LinearSystemClass q`) is definable in `FPR_P`. -/
theorem fprDefinable_linearSystemClass (q : ℕ) [Fact q.Prime] {P : Set ℕ} (hq : q ∈ P) :
    FPRDefinable P (LinearSystemClass q) := by
  classical
  have hp : q.Prime := Fact.out
  let _ : NeZero q := ⟨hp.ne_zero⟩
  let nontrivF : (LinEqLang q).Sentence :=
    ∃' (∃' (∼(Term.bdEqual (Term.var (.inr 0)) (Term.var (.inr 1)))))
  let x0 : (LinEqLang q).Term (Empty ⊕ Fin 1) := Term.var (Sum.inr 0)
  let subsingBody : (LinEqLang q).Formula (Empty ⊕ Fin 1) :=
    Relations.formula (L := LinEqLang q) LinEqRel.eq ![x0] ⟹
      (Formula.iSup fun v : ZMod q ↦
        (Relations.formula (L := LinEqLang q) LinEqRel.var ![x0] ⊓
          Formula.iSup fun b : ZMod q ↦
            Relations.formula (L := LinEqLang q) (LinEqRel.rhs b) ![x0] ⊓
            ((Formula.iSup fun c : ZMod q ↦
                let _ : Decidable (c * v = b) := Classical.dec _
                if c * v = b then
                  Relations.formula (L := LinEqLang q) (LinEqRel.coeff c) ![x0, x0]
                else ⊥) ⊔
              ((let _ : Decidable (b = 0) := Classical.dec _
                if b = 0 then ⊤ else ⊥) ⊓
                Formula.iInf fun c : ZMod q ↦
                  ∼(Relations.formula (L := LinEqLang q) (LinEqRel.coeff c) ![x0, x0])))) ⊔
        (∼(Relations.formula (L := LinEqLang q) LinEqRel.var ![x0]) ⊓
          Relations.formula (L := LinEqLang q) (LinEqRel.rhs 0) ![x0]))
  let subsingSolvF : (LinEqLang q).Sentence := Formula.iAlls (Fin 1) subsingBody
  let dims : Fin 2 → ℕ × ℕ := fun i ↦ if i = 0 then (1, 1) else (1, 2)
  let slotF : ∀ s : Fin (2 * q),
      FPRFormula (LinEqLang q) P []
        (Empty ⊕ Fin
          ((dims ⟨s.1 / q, Nat.div_lt_of_lt_mul (mul_comm 2 q ▸ s.2)⟩).1 +
           (dims ⟨s.1 / q, Nat.div_lt_of_lt_mul (mul_comm 2 q ▸ s.2)⟩).2)) := fun s ↦
    let c : ZMod q := ((s.1 % q : ℕ) : ZMod q)
    let i : Fin 2 := ⟨s.1 / q, Nat.div_lt_of_lt_mul (mul_comm 2 q ▸ s.2)⟩
    if hi : i = 0 then
      let v0 : (LinEqLang q).Term (Empty ⊕ Fin ((dims i).1 + (dims i).2)) :=
        Term.var (.inr ⟨0, by rw [hi]; decide⟩)
      let v1 : (LinEqLang q).Term (Empty ⊕ Fin ((dims i).1 + (dims i).2)) :=
        Term.var (.inr ⟨1, by rw [hi]; decide⟩)
      if c = 0 then .ofFO ⊥
      else .ofFO (Relations.formula (L := LinEqLang q) LinEqRel.eq ![v0] ⊓
        Relations.formula (L := LinEqLang q) LinEqRel.var ![v1] ⊓
        Relations.formula (L := LinEqLang q) (LinEqRel.coeff c) ![v0, v1])
    else
      have hi1 : i = 1 :=
        Fin.ext (by have := i.2; have h0 : i.1 ≠ 0 := fun h ↦ hi (Fin.ext h); omega)
      let v0 : (LinEqLang q).Term (Empty ⊕ Fin ((dims i).1 + (dims i).2)) :=
        Term.var (.inr ⟨0, by rw [hi1]; decide⟩)
      let v1 : (LinEqLang q).Term (Empty ⊕ Fin ((dims i).1 + (dims i).2)) :=
        Term.var (.inr ⟨1, by rw [hi1]; decide⟩)
      let v2 : (LinEqLang q).Term (Empty ⊕ Fin ((dims i).1 + (dims i).2)) :=
        Term.var (.inr ⟨2, by rw [hi1]; decide⟩)
      if c = 0 then .ofFO ⊥
      else .ofFO
        ((Term.equal v1 v2 ⊓
          Relations.formula (L := LinEqLang q) LinEqRel.eq ![v0] ⊓
          Relations.formula (L := LinEqLang q) LinEqRel.var ![v1] ⊓
          Relations.formula (L := LinEqLang q) (LinEqRel.coeff c) ![v0, v1]) ⊔
        (∼(Term.equal v1 v2) ⊓
          Relations.formula (L := LinEqLang q) LinEqRel.eq ![v0] ⊓
          Relations.formula (L := LinEqLang q) (LinEqRel.rhs c) ![v0]))
  let rankEqF : FPRSentence (LinEqLang q) P :=
    .op (.rankPred q hq hp 2 dims (fun r ↦ r 0 = r 1)) slotF Fin.elim0
  let φ : FPRSentence (LinEqLang q) P :=
    .conj (.ofFO (linEqWellFormedFormula q))
      (.disj (.conj (.ofFO nontrivF) rankEqF)
        (.conj (.neg (.ofFO nontrivF)) (.ofFO subsingSolvF)))
  refine fprDefinable_iff.mpr ⟨φ, fun M _ ↦ ?_⟩
  let _ : Fintype M := Fintype.ofFinite M
  simp only [mem_linearSystemClass_iff, linearSystemSolvable_iff, fprSentence_realize_iff,
    φ, Operator.Formula.realize_conj, Operator.Formula.realize_disj, Operator.Formula.realize_neg,
    Operator.Formula.realize_ofFO]
  have hdef : (Empty.elim : Empty → M) = default := funext fun e ↦ e.elim
  have hwf_iff : Formula.Realize (linEqWellFormedFormula q) (Empty.elim : Empty → M) ↔
      IsWellFormedLinEq q M := by
    rw [hdef]; exact realize_linEqWellFormedFormula q M
  rw [hwf_iff]
  have hnt : M ⊨ nontrivF ↔ Nontrivial M := by
    simp only [nontrivF, Sentence.Realize, Formula.Realize, BoundedFormula.realize_ex,
      BoundedFormula.realize_not, BoundedFormula.realize_bdEqual, Term.realize_var,
      Sum.elim_inr, Fin.snoc, nontrivial_iff]
    constructor
    · rintro ⟨x, y, hne⟩; exact ⟨x, y, hne⟩
    · rintro ⟨x, y, hne⟩; exact ⟨x, y, hne⟩
  have hwf_congr : IsWellFormedLinEq q M →
      ((∃ v : M → ZMod q, (linEqMat q M).mulVec v = linEqRhsVec q M) ↔
        (M ⊨ nontrivF ∧
          Operator.Formula.Realize (fprInterp P (M : Type)) rankEqF Operator.RelEnv.empty
            Empty.elim) ∨
        (¬ M ⊨ nontrivF ∧ M ⊨ subsingSolvF)) := by
    intro hwf
    rw [isWellFormedLinEq_iff] at hwf
    by_cases hN : Nontrivial M
    · have hntT : M ⊨ nontrivF := hnt.mpr hN
      simp only [hntT, true_and, not_true_eq_false, false_and, or_false]
      rw [exists_mulVec_eq_iff_rank_eq]
      simp only [rankEqF, Operator.Formula.Realize, fprInterp_rankPred]
      let e01 : (Fin (dims 0).1 → M) ≃ M := Equiv.funUnique (Fin 1) M
      let e02 : (Fin (dims 0).2 → M) ≃ M := Equiv.funUnique (Fin 1) M
      let e11 : (Fin (dims 1).1 → M) ≃ M := Equiv.funUnique (Fin 1) M
      let e12 : (Fin (dims 1).2 → M) ≃ M × M := finTwoArrowEquiv M
      let slotRel : ∀ s : Fin (2 * q),
          Operator.BodyValue
            { relations := [],
              vars := (dims ⟨s.1 / q, Nat.div_lt_of_lt_mul (mul_comm 2 q ▸ s.2)⟩).1 +
                      (dims ⟨s.1 / q, Nat.div_lt_of_lt_mul (mul_comm 2 q ▸ s.2)⟩).2 } (M : Type) :=
        fun s δ xs ↦ (slotF s).Realize (fprInterp P (M : Type))
          (Operator.RelEnv.append δ Operator.RelEnv.empty) (Sum.elim Empty.elim xs)
      have hfin_sum : ∀ (m : ℕ) [NeZero m] (f : ZMod m → ZMod m),
          (∑ c : Fin m, f (c.1 : ZMod m)) = ∑ c : ZMod m, f c := fun m _ f ↦ by
        cases m with
        | zero => exact absurd rfl (NeZero.ne 0)
        | succ m' =>
          change (∑ c : ZMod (m' + 1), f (c.val : ZMod (m' + 1))) = ∑ c : ZMod (m' + 1), f c
          exact Finset.sum_congr rfl fun c _ ↦ congrArg f (ZMod.natCast_zmod_val c)
      have hmat0 : (fprSlotMatrix hp dims slotRel 0).rank = (linEqMat q M).rank := by
        have h0 : ∀ (x : Fin 1 → M) (y : Fin 1 → M),
            fprSlotMatrix hp dims slotRel 0 x y = linEqMat q M (x 0) (y 0) := fun x y ↦ by
          refine (fprSlotMatrix_apply hp dims slotRel 0 x y).trans ?_
          rw [linEqMat_apply]
          trans ∑ c : Fin q,
              if RelMap (L := LinEqLang q) LinEqRel.eq ![x 0] ∧
                 RelMap (L := LinEqLang q) LinEqRel.var ![y 0] ∧
                 RelMap (L := LinEqLang q) (LinEqRel.coeff (c.1 : ZMod q)) ![x 0, y 0] then
                (c.1 : ZMod q) else 0
          · refine Finset.sum_congr rfl fun c _ ↦ ?_
            have hs : 0 * q + c.1 < 2 * q := by have := c.2; omega
            have hmod : (0 * q + c.1) % q = c.1 := by rw [zero_mul, zero_add, Nat.mod_eq_of_lt c.2]
            have hdiv : (0 * q + c.1) / q = 0 := by rw [zero_mul, zero_add, Nat.div_eq_of_lt c.2]
            by_cases hc0 : ((c.1 : ℕ) : ZMod q) = 0
            · simp [hc0]
            · refine if_congr ?_ rfl rfl
              have hi0 : (⟨(0 * q + c.1) / q, Nat.div_lt_of_lt_mul (mul_comm 2 q ▸ hs)⟩ :
                  Fin 2) = 0 := Fin.ext hdiv
              dsimp only [slotRel, slotF]
              simp only [Fin.val_zero, hmod, hi0, hc0, ↓reduceDIte, ↓reduceIte]
              rw [Operator.Formula.realize_ofFO]
              simp only [Formula.realize_inf]
              simp only [Relations.formula, Formula.Realize, BoundedFormula.realize_rel,
                Term.realize_relabel]
              have ha0 : Fin.append x y (0 : Fin (1 + 1)) = x 0 := Fin.append_left x y 0
              have ha1 : Fin.append x y (1 : Fin (1 + 1)) = y 0 := Fin.append_right x y 0
              constructor
              · intro h1
                refine ⟨?_, ?_, ?_⟩
                · convert h1.1.1 using 1; funext i; fin_cases i; simp [ha0]
                · convert h1.1.2 using 1; funext i; fin_cases i; simp [ha1]
                · convert h1.2 using 1; funext i; fin_cases i <;> simp [ha0, ha1]
              · intro h2
                refine ⟨⟨?_, ?_⟩, ?_⟩
                · convert h2.1 using 1; funext i; fin_cases i; simp [ha0]
                · convert h2.2.1 using 1; funext i; fin_cases i; simp [ha1]
                · convert h2.2.2 using 1; funext i; fin_cases i <;> simp [ha0, ha1]
          · rw [hfin_sum q (fun c : ZMod q ↦
                if RelMap (L := LinEqLang q) LinEqRel.eq ![x 0] ∧
                   RelMap (L := LinEqLang q) LinEqRel.var ![y 0] ∧
                   RelMap (L := LinEqLang q) (LinEqRel.coeff c) ![x 0, y 0] then c else 0)]
            by_cases hev : RelMap (L := LinEqLang q) LinEqRel.eq ![x 0] ∧
                RelMap (L := LinEqLang q) LinEqRel.var ![y 0]
            · simp only [hev.1, hev.2, true_and, ↓reduceIte]
            · simp only [hev, ↓reduceIte]
              refine Finset.sum_eq_zero fun c _ ↦ ?_
              have : ¬ (RelMap (L := LinEqLang q) LinEqRel.eq ![x 0] ∧
                  RelMap (L := LinEqLang q) LinEqRel.var ![y 0] ∧
                  RelMap (L := LinEqLang q) (LinEqRel.coeff c) ![x 0, y 0]) :=
                fun h ↦ hev ⟨h.1, h.2.1⟩
              simp [this]
        have hsub : fprSlotMatrix hp dims slotRel 0 = (linEqMat q M).submatrix e01 e02 :=
          Matrix.ext fun x y ↦ h0 x y
        exact (congrArg Matrix.rank hsub).trans (Matrix.rank_submatrix (linEqMat q M) e01 e02)
      have hmat1 : (fprSlotMatrix hp dims slotRel 1).rank = (linEqAugMat q M).rank := by
        have h1 : ∀ (x : Fin 1 → M) (y : Fin 2 → M),
            fprSlotMatrix hp dims slotRel 1 x y = linEqAugMat q M (x 0) (y 0, y 1) := fun x y ↦ by
          refine (fprSlotMatrix_apply hp dims slotRel 1 x y).trans ?_
          rw [linEqAugMat_apply, linEqMat_apply, linEqRhsVec_apply]
          trans ∑ c : Fin q,
              if (y 0 = y 1 ∧ RelMap (L := LinEqLang q) LinEqRel.eq ![x 0] ∧
                  RelMap (L := LinEqLang q) LinEqRel.var ![y 0] ∧
                  RelMap (L := LinEqLang q) (LinEqRel.coeff (c.1 : ZMod q)) ![x 0, y 0]) ∨
                 (y 0 ≠ y 1 ∧ RelMap (L := LinEqLang q) LinEqRel.eq ![x 0] ∧
                  RelMap (L := LinEqLang q) (LinEqRel.rhs (c.1 : ZMod q)) ![x 0]) then
                (c.1 : ZMod q) else 0
          · refine Finset.sum_congr rfl fun c _ ↦ ?_
            have hs : 1 * q + c.1 < 2 * q := by have := c.2; omega
            have hmod : (1 * q + c.1) % q = c.1 := by
              rw [one_mul, Nat.add_mod_left, Nat.mod_eq_of_lt c.2]
            have hdiv : (1 * q + c.1) / q = 1 :=
              Nat.div_eq_of_lt_le (by omega) (by have := c.2; omega)
            by_cases hc0 : ((c.1 : ℕ) : ZMod q) = 0
            · simp [hc0]
            · refine if_congr ?_ rfl rfl
              have hi1 : (⟨(1 * q + c.1) / q, Nat.div_lt_of_lt_mul (mul_comm 2 q ▸ hs)⟩ :
                  Fin 2) ≠ 0 := by
                intro h0; have h0' := congrArg Fin.val h0
                dsimp at h0'; rw [hdiv] at h0'; exact absurd h0' one_ne_zero
              dsimp only [slotRel, slotF]
              simp only [Fin.val_one, hmod, hi1, hc0, ↓reduceDIte, ↓reduceIte]
              rw [Operator.Formula.realize_ofFO]
              simp only [Formula.realize_sup, Formula.realize_inf, Formula.realize_not]
              simp only [Relations.formula, Term.equal, Formula.Realize, BoundedFormula.realize_rel,
                BoundedFormula.realize_bdEqual, Term.realize_relabel]
              have ha0 : Fin.append x y (0 : Fin (1 + 2)) = x 0 := Fin.append_left x y 0
              have ha1 : Fin.append x y (1 : Fin (1 + 2)) = y 0 := Fin.append_right x y 0
              have ha2 : Fin.append x y (⟨2, by decide⟩ : Fin (1 + 2)) = y 1 :=
                Fin.append_right x y 1
              constructor
              · intro h1
                rcases h1 with ⟨⟨⟨heq, hE⟩, hV⟩, hC⟩ | ⟨⟨hne, hE⟩, hR⟩
                · left
                  refine ⟨?_, ?_, ?_, ?_⟩
                  · simpa [ha1, ha2] using heq
                  · convert hE using 1; funext i; fin_cases i; simp [ha0]
                  · convert hV using 1; funext i; fin_cases i; simp [ha1]
                  · convert hC using 1; funext i; fin_cases i <;> simp [ha0, ha1]
                · right
                  refine ⟨?_, ?_, ?_⟩
                  · simpa [ha1, ha2] using hne
                  · convert hE using 1; funext i; fin_cases i; simp [ha0]
                  · convert hR using 1; funext i; fin_cases i; simp [ha0]
              · intro h2
                rcases h2 with ⟨heq, hE, hV, hC⟩ | ⟨hne, hE, hR⟩
                · left
                  refine ⟨⟨⟨?_, ?_⟩, ?_⟩, ?_⟩
                  · simpa [ha1, ha2] using heq
                  · convert hE using 1; funext i; fin_cases i; simp [ha0]
                  · convert hV using 1; funext i; fin_cases i; simp [ha1]
                  · convert hC using 1; funext i; fin_cases i <;> simp [ha0, ha1]
                · right
                  refine ⟨⟨?_, ?_⟩, ?_⟩
                  · simpa [ha1, ha2] using hne
                  · convert hE using 1; funext i; fin_cases i; simp [ha0]
                  · convert hR using 1; funext i; fin_cases i; simp [ha0]
          · rw [hfin_sum q (fun c : ZMod q ↦
                if (y 0 = y 1 ∧ RelMap (L := LinEqLang q) LinEqRel.eq ![x 0] ∧
                    RelMap (L := LinEqLang q) LinEqRel.var ![y 0] ∧
                    RelMap (L := LinEqLang q) (LinEqRel.coeff c) ![x 0, y 0]) ∨
                   (y 0 ≠ y 1 ∧ RelMap (L := LinEqLang q) LinEqRel.eq ![x 0] ∧
                    RelMap (L := LinEqLang q) (LinEqRel.rhs c) ![x 0]) then c else 0)]
            dsimp only
            by_cases hy01 : y 0 = y 1
            · simp only [hy01, true_and, ne_eq, not_true_eq_false, false_and, or_false, ↓reduceIte]
              by_cases hev : RelMap (L := LinEqLang q) LinEqRel.eq ![x 0] ∧
                  RelMap (L := LinEqLang q) LinEqRel.var ![y 1]
              · simp only [hev.1, hev.2, true_and, ↓reduceIte]
              · simp only [hev, ↓reduceIte]
                refine Finset.sum_eq_zero fun c _ ↦ ?_
                have : ¬ (RelMap (L := LinEqLang q) LinEqRel.eq ![x 0] ∧
                    RelMap (L := LinEqLang q) LinEqRel.var ![y 1] ∧
                    RelMap (L := LinEqLang q) (LinEqRel.coeff c) ![x 0, y 1]) :=
                  fun h ↦ hev ⟨h.1, h.2.1⟩
                simp [this]
            · simp only [hy01, false_and, ne_eq, not_false_eq_true, true_and, false_or, ↓reduceIte]
              by_cases hE : RelMap (L := LinEqLang q) LinEqRel.eq ![x 0]
              · simp only [hE, true_and, ↓reduceIte]
              · simp only [hE, false_and, ↓reduceIte, Finset.sum_const_zero]
        have hsub : fprSlotMatrix hp dims slotRel 1 = (linEqAugMat q M).submatrix e11 e12 :=
          Matrix.ext fun x y ↦ h1 x y
        exact (congrArg Matrix.rank hsub).trans (Matrix.rank_submatrix (linEqAugMat q M) e11 e12)
      rw [hmat0, hmat1]
    · have hSub : Subsingleton M := not_nontrivial_iff_subsingleton.mp hN
      have hntF : ¬ M ⊨ nontrivF := fun h ↦ hN (hnt.mp h)
      simp only [hntF, false_and, not_false_eq_true, true_and, false_or]
      simp only [subsingSolvF, subsingBody, x0, Sentence.Realize, Formula.realize_iAlls,
        Formula.realize_imp, Formula.realize_iSup, Formula.realize_iInf,
        Formula.realize_sup, Formula.realize_inf, Formula.realize_not]
      simp only [Relations.formula, Formula.Realize, BoundedFormula.realize_rel,
        Term.realize_relabel]
      have hrel1 : ∀ (R : (LinEqLang q).Relations 1) (f : Fin 1 → M),
          RelMap (L := LinEqLang q) R
            (fun i ↦ (![Term.var (L := LinEqLang q) (Sum.inr (0 : Fin 1))] i).realize
              (Sum.elim (fun a : Empty ⊕ Fin 1 ↦ Sum.elim (default : Empty → M) f a)
                (default : Fin 0 → M) ∘ Sum.inl)) ↔
            RelMap (L := LinEqLang q) R ![f 0] := fun R f ↦ by
        apply Iff.of_eq; congr 1; funext i; fin_cases i; simp
      have hrel2 : ∀ (R : (LinEqLang q).Relations 2) (f : Fin 1 → M),
          RelMap (L := LinEqLang q) R
            (fun i ↦ (![Term.var (L := LinEqLang q) (Sum.inr (0 : Fin 1)),
                Term.var (L := LinEqLang q) (Sum.inr (0 : Fin 1))] i).realize
              (Sum.elim (fun a : Empty ⊕ Fin 1 ↦ Sum.elim (default : Empty → M) f a)
                (default : Fin 0 → M) ∘ Sum.inl)) ↔
            RelMap (L := LinEqLang q) R ![f 0, f 0] := fun R f ↦ by
        apply Iff.of_eq; congr 1; funext i; fin_cases i <;> simp
      simp only [hrel1, hrel2]
      constructor
      · rintro ⟨v, hv⟩ t hx
        have hx' : RelMap (L := LinEqLang q) LinEqRel.eq ![t 0] := hx
        have hvx := congrFun hv (t 0)
        simp only [Matrix.mulVec, dotProduct] at hvx
        rw [Finset.sum_eq_single (t 0)] at hvx
        · refine ⟨v (t 0), ?_⟩
          by_cases hvar : RelMap (L := LinEqLang q) LinEqRel.var ![t 0]
          · left
            refine ⟨hvar, ?_⟩
            obtain ⟨b, hb, hbu⟩ := hwf.1 (t 0) hx'
            have hrhs : linEqRhsVec q M (t 0) = b := by
              rw [linEqRhsVec_apply]
              simp only [hx', ↓reduceIte]
              rw [Finset.sum_eq_single b]
              · simp [hb]
              · intro b' _ hne
                have hn : ¬ RelMap (L := LinEqLang q) (LinEqRel.rhs b') ![t 0] :=
                  fun h' ↦ hne (hbu b' h')
                simp [hn]
              · intro h; exact absurd (Finset.mem_univ b) h
            refine ⟨b, hb, ?_⟩
            by_cases hexC : ∃ c : ZMod q,
                RelMap (L := LinEqLang q) (LinEqRel.coeff c) ![t 0, t 0]
            · obtain ⟨c, hc⟩ := hexC
              have hmat : linEqMat q M (t 0) (t 0) = c := by
                rw [linEqMat_apply]
                simp only [hx', hvar, and_self, ↓reduceIte]
                rw [Finset.sum_eq_single c]
                · simp [hc]
                · intro c' _ hne
                  have hn : ¬ RelMap (L := LinEqLang q) (LinEqRel.coeff c') ![t 0, t 0] :=
                    fun h' ↦ hne (hwf.2 (t 0) (t 0) c' c h' hc)
                  simp [hn]
                · intro h; exact absurd (Finset.mem_univ c) h
              rw [hmat, hrhs] at hvx
              left
              refine ⟨c, ?_⟩
              simp only [hvx, ↓reduceIte, BoundedFormula.realize_rel, Term.realize_relabel, hrel2]
              exact hc
            · push Not at hexC
              have hmat : linEqMat q M (t 0) (t 0) = 0 := by
                rw [linEqMat_apply]
                simp only [hx', hvar, and_self, ↓reduceIte]
                exact Finset.sum_eq_zero fun c _ ↦ by simp [hexC c]
              rw [hmat, zero_mul, hrhs] at hvx
              right
              refine ⟨by simp [hvx.symm], fun c hcc ↦ hexC c hcc⟩
          · right
            refine ⟨hvar, ?_⟩
            have hmat : linEqMat q M (t 0) (t 0) = 0 := by rw [linEqMat_apply]; simp [hvar]
            obtain ⟨b, hb, hbu⟩ := hwf.1 (t 0) hx'
            have hrhs : linEqRhsVec q M (t 0) = b := by
              rw [linEqRhsVec_apply]
              simp only [hx', ↓reduceIte]
              rw [Finset.sum_eq_single b]
              · simp [hb]
              · intro b' _ hne
                have hn : ¬ RelMap (L := LinEqLang q) (LinEqRel.rhs b') ![t 0] :=
                  fun h' ↦ hne (hbu b' h')
                simp [hn]
              · intro h; exact absurd (Finset.mem_univ b) h
            rw [hmat, zero_mul, hrhs] at hvx
            subst hvx
            exact hb
        · intro y _ hy; exact absurd (Subsingleton.elim y (t 0)) hy
        · intro h; exact absurd (Finset.mem_univ (t 0)) h
      · intro h
        by_cases hne : Nonempty M
        · obtain ⟨x₀⟩ := hne
          by_cases hx0 : RelMap (L := LinEqLang q) LinEqRel.eq ![x₀]
          · obtain ⟨v₀, hv₀⟩ := h (fun _ ↦ x₀) hx0
            refine ⟨fun _ ↦ v₀, funext fun x ↦ ?_⟩
            obtain rfl : x = x₀ := Subsingleton.elim x x₀
            simp only [Matrix.mulVec, dotProduct]
            rw [Finset.sum_eq_single x]
            · rcases hv₀ with ⟨hvar, b, hb, hc | ⟨hb0, hnoC⟩⟩ | ⟨hnotvar, hb0⟩
              · have hvar' : RelMap (L := LinEqLang q) LinEqRel.var ![x] := hvar
                have hb' : RelMap (L := LinEqLang q) (LinEqRel.rhs b) ![x] := hb
                obtain ⟨b₁, hb₁, hbu⟩ := hwf.1 x hx0
                have hbb : b = b₁ := hbu b hb'
                have hrhs : linEqRhsVec q M x = b := by
                  rw [linEqRhsVec_apply]; simp only [hx0, ↓reduceIte]
                  rw [Finset.sum_eq_single b]
                  · simp [hb']
                  · intro b' _ hneb
                    have hn : ¬ RelMap (L := LinEqLang q) (LinEqRel.rhs b') ![x] :=
                      fun h' ↦ hneb ((hbu b' h').trans hbb.symm)
                    simp [hn]
                  · intro h; exact absurd (Finset.mem_univ b) h
                obtain ⟨c, hc⟩ := hc
                split_ifs at hc with hcv
                · simp only [BoundedFormula.realize_rel, Term.realize_relabel, hrel2] at hc
                  have hc' : RelMap (L := LinEqLang q) (LinEqRel.coeff c) ![x, x] := hc
                  have hmat : linEqMat q M x x = c := by
                    rw [linEqMat_apply]; simp only [hx0, hvar', and_self, ↓reduceIte]
                    rw [Finset.sum_eq_single c]
                    · simp [hc']
                    · intro c' _ hnec
                      have hn : ¬ RelMap (L := LinEqLang q) (LinEqRel.coeff c') ![x, x] :=
                        fun h' ↦ hnec (hwf.2 x x c' c h' hc')
                      simp [hn]
                    · intro h; exact absurd (Finset.mem_univ c) h
                  rw [hmat, hrhs, hcv]
                · exact False.elim hc
              · have hvar' : RelMap (L := LinEqLang q) LinEqRel.var ![x] := hvar
                have hb' : RelMap (L := LinEqLang q) (LinEqRel.rhs b) ![x] := hb
                split_ifs at hb0 with hbe0
                · subst hbe0
                  obtain ⟨b₁, hb₁, hbu⟩ := hwf.1 x hx0
                  have hbb : 0 = b₁ := hbu 0 hb'
                  have hrhs : linEqRhsVec q M x = 0 := by
                    rw [linEqRhsVec_apply]; simp only [hx0, ↓reduceIte]
                    rw [Finset.sum_eq_single 0]
                    · simp [hb']
                    · intro b' _ hneb
                      have hn : ¬ RelMap (L := LinEqLang q) (LinEqRel.rhs b') ![x] :=
                        fun h' ↦ hneb ((hbu b' h').trans hbb.symm)
                      simp [hn]
                    · intro h; exact absurd (Finset.mem_univ 0) h
                  have hmat : linEqMat q M x x = 0 := by
                    rw [linEqMat_apply]; simp only [hx0, hvar', and_self, ↓reduceIte]
                    refine Finset.sum_eq_zero fun c _ ↦ ?_
                    have hn : ¬ RelMap (L := LinEqLang q) (LinEqRel.coeff c) ![x, x] :=
                      fun h' ↦ hnoC c h'
                    simp [hn]
                  rw [hmat, zero_mul, hrhs]
                · exact False.elim hb0
              · have hnotvar' : ¬ RelMap (L := LinEqLang q) LinEqRel.var ![x] := hnotvar
                have hb' : RelMap (L := LinEqLang q) (LinEqRel.rhs 0) ![x] := hb0
                obtain ⟨b₁, hb₁, hbu⟩ := hwf.1 x hx0
                have hbb : 0 = b₁ := hbu 0 hb'
                have hrhs : linEqRhsVec q M x = 0 := by
                  rw [linEqRhsVec_apply]; simp only [hx0, ↓reduceIte]
                  rw [Finset.sum_eq_single 0]
                  · simp [hb']
                  · intro b' _ hneb
                    have hn : ¬ RelMap (L := LinEqLang q) (LinEqRel.rhs b') ![x] :=
                      fun h' ↦ hneb ((hbu b' h').trans hbb.symm)
                    simp [hn]
                  · intro h; exact absurd (Finset.mem_univ 0) h
                have hmat : linEqMat q M x x = 0 := by rw [linEqMat_apply]; simp [hnotvar']
                rw [hmat, zero_mul, hrhs]
            · intro y _ hy; exact absurd (Subsingleton.elim y x) hy
            · intro h; exact absurd (Finset.mem_univ x) h
          · refine ⟨0, funext fun x ↦ ?_⟩
            obtain rfl : x = x₀ := Subsingleton.elim x x₀
            have hrhs : linEqRhsVec q M x = 0 := by rw [linEqRhsVec_apply]; simp [hx0]
            simp [hrhs]
        · refine ⟨0, funext fun x ↦ False.elim (hne ⟨x⟩)⟩
  have hnt_eq : Formula.Realize nontrivF (Empty.elim : Empty → M) ↔ M ⊨ nontrivF := by
    rw [hdef]; rfl
  have hsub_eq : Formula.Realize subsingSolvF (Empty.elim : Empty → M) ↔ M ⊨ subsingSolvF := by
    rw [hdef]; rfl
  rw [hnt_eq, hsub_eq]
  constructor
  · rintro ⟨_, hwf, hsol⟩
    exact ⟨hwf, (hwf_congr hwf).mp hsol⟩
  · rintro ⟨hwf, hsol⟩
    exact ⟨inferInstance, hwf, (hwf_congr hwf).mpr hsol⟩

/-- `FPR_P`-definability pulls back along any order-free first-order reduction
(`Cslib.Logic.FO.Reduces`). -/
theorem FPRDefinable.of_foReduces {L L' : Language.{0, 0}} [L'.IsRelational] {P : Set ℕ}
    {K : Set (Bundled.{0} L.Structure)} {K' : Set (Bundled.{0} L'.Structure)}
    (hred : Reduces K K') (hK' : FPRDefinable P K') : FPRDefinable P K := by
  obtain ⟨ι, hfin, I, hI⟩ := hred
  let _ : Fintype ι := Fintype.ofFinite ι
  let e : Fin (Fintype.card ι) ≃ ι := (Fintype.equivFin ι).symm
  let J : FPRInterpretation L L' P (Fintype.card ι) Empty :=
    { domain := .ofFO (I.domain.relabel fun i ↦ Sum.inr (e.symm i))
      rel := fun R ↦ .ofFO ((I.rel R).relabel fun p ↦ Sum.inr (p.1, e.symm p.2)) }
  refine hK'.of_fprInterpretation J (fun M _ ↦ ?_)
  rw [hI M]
  have hiso : (I.Model M) ≃[L'] (J.Model M Empty.elim) :=
    { toFun := fun x ↦ ⟨fun j ↦ x.1 (e j), by
        have hdom := x.2
        simp only [J, Operator.Formula.realize_ofFO, Formula.realize_relabel]
        have heq :
            (Sum.elim Empty.elim fun j ↦ x.1 (e j)) ∘ (fun i ↦ Sum.inr (e.symm i)) = x.1 := by
          funext i; simp
        rwa [heq]⟩
      invFun := fun y ↦ ⟨fun i ↦ y.1 (e.symm i), by
        have hdom := y.2
        simp only [J, Operator.Formula.realize_ofFO, Formula.realize_relabel] at hdom
        have heq : (Sum.elim Empty.elim y.1) ∘ (fun i ↦ Sum.inr (e.symm i)) =
            fun i ↦ y.1 (e.symm i) := by
          funext i; rfl
        rwa [heq] at hdom⟩
      left_inv := fun x ↦ Subtype.ext (funext fun i ↦ by simp)
      right_inv := fun y ↦ Subtype.ext (funext fun j ↦ by simp)
      map_fun' := fun fn ↦ isEmptyElim fn
      map_rel' := fun {n} R xs ↦ by
        change (Operator.Formula.ofFO ((I.rel R).relabel fun p ↦ Sum.inr (p.1, e.symm p.2))).Realize
            (fprInterp P M) Operator.RelEnv.empty
            (Sum.elim Empty.elim fun q : Fin n × Fin (Fintype.card ι) ↦ (xs q.1).1 (e q.2)) ↔
          (I.rel R).Realize (fun p : Fin n × ι ↦ (xs p.1).1 p.2)
        rw [Operator.Formula.realize_ofFO, Formula.realize_relabel]
        have heq : (Sum.elim Empty.elim fun q : Fin n × Fin (Fintype.card ι) ↦ (xs q.1).1 (e q.2)) ∘
            (fun p : Fin n × ι ↦ Sum.inr (p.1, e.symm p.2)) = fun p ↦ (xs p.1).1 p.2 := by
          funext p; simp
        rw [heq] }
  exact hK'.isoClosed hiso

/-- For every prime `q ∈ P` and arity `r`, `CSP(ℤ_q^[r])` is definable in `FPR_P`. -/
theorem fprDefinable_cosetCSP_zmod (q : ℕ) [Fact q.Prime] (r : ℕ) {P : Set ℕ} (hq : q ∈ P) :
    let _ : (CosetLang (Multiplicative (ZMod q)) r).Structure (Multiplicative (ZMod q)) :=
      cosetTemplate (Multiplicative (ZMod q)) r
    FPRDefinable P
      (CSPClass (CosetLang (Multiplicative (ZMod q)) r) (Multiplicative (ZMod q))) := by
  dsimp only
  let _ : (CosetLang (Multiplicative (ZMod q)) r).Structure (Multiplicative (ZMod q)) :=
    cosetTemplate (Multiplicative (ZMod q)) r
  exact (fprDefinable_linearSystemClass q hq).of_foReduces (lem_ZpcosetsAreEquations q r)

/-! ### Order-Free `FPR_P`-Definability of the Tractable Homomorphism OR-Construction -/

/-- FO formula defining `IsLeftVert` in an `orLang L₁ L₂`-structure (when `L₁` has finitely many
relation symbols). -/
private noncomputable def isLeftVertFO (L₁ L₂ : Language.{0, 0})
    [Finite (Σ r, L₁.Relations r)] : (orLang L₁ L₂).Formula (Fin 1) :=
  let _ : Fintype (Σ r, L₁.Relations r) := Fintype.ofFinite _
  let fromRels : (orLang L₁ L₂).Formula (Fin 1) :=
    Formula.iSup fun R : Σ r, L₁.Relations r ↦
      Formula.iSup fun j : Fin R.1 ↦
        Formula.iExs (Fin R.1)
          (Relations.formula (L := orLang L₁ L₂) (OrRel.left R.2) (fun i ↦ Term.var (.inr i)) ⊓
            Term.equal (Term.var (.inr j)) (Term.var (.inl 0)))
  let fromSep : (orLang L₁ L₂).Formula (Fin 1) :=
    Formula.iExs (Fin 1)
      (Relations.formula (L := orLang L₁ L₂) (OrRel.sep : (orLang L₁ L₂).Relations 2)
        ![Term.var (.inl 0), Term.var (.inr 0)])
  fromRels ⊔ fromSep

private theorem realize_isLeftVertFO {L₁ L₂ : Language.{0, 0}}
    [Finite (Σ r, L₁.Relations r)] {C : Type*} [(orLang L₁ L₂).Structure C] (v : Fin 1 → C) :
    (isLeftVertFO L₁ L₂).Realize v ↔ IsLeftVert (L₁ := L₁) (L₂ := L₂) C (v 0) := by
  simp only [isLeftVertFO, Formula.realize_sup, Formula.realize_iSup, Formula.realize_iExs,
    Formula.realize_inf, Formula.realize_equal, isLeftVert_iff]
  simp only [Relations.formula, Relations.boundedFormula, Formula.Realize, BoundedFormula.Realize,
    Term.realize_relabel, Term.realize_var, Function.comp_apply, Sum.elim_inl, Sum.elim_inr]
  refine or_congr ?_ ?_
  · constructor
    · rintro ⟨⟨r, R₁⟩, j, t, ht, hj⟩
      exact ⟨r, R₁, t, ht, j, hj⟩
    · rintro ⟨r, R₁, t, ht, j, hj⟩
      exact ⟨⟨r, R₁⟩, j, t, ht, hj⟩
  · constructor
    · rintro ⟨w, hw⟩; refine ⟨w 0, ?_⟩; convert hw using 1; funext i; fin_cases i <;> rfl
    · rintro ⟨w, hw⟩; refine ⟨fun _ ↦ w, ?_⟩; convert hw using 1; funext i; fin_cases i <;> rfl

/-- FO formula defining `IsRightVert` in an `orLang L₁ L₂`-structure. -/
private noncomputable def isRightVertFO (L₁ L₂ : Language.{0, 0})
    [Finite (Σ r, L₂.Relations r)] : (orLang L₁ L₂).Formula (Fin 1) :=
  let _ : Fintype (Σ r, L₂.Relations r) := Fintype.ofFinite _
  let fromRels : (orLang L₁ L₂).Formula (Fin 1) :=
    Formula.iSup fun R : Σ r, L₂.Relations r ↦
      Formula.iSup fun j : Fin R.1 ↦
        Formula.iExs (Fin R.1)
          (Relations.formula (L := orLang L₁ L₂) (OrRel.right R.2) (fun i ↦ Term.var (.inr i)) ⊓
            Term.equal (Term.var (.inr j)) (Term.var (.inl 0)))
  let fromSep : (orLang L₁ L₂).Formula (Fin 1) :=
    Formula.iExs (Fin 1)
      (Relations.formula (L := orLang L₁ L₂) (OrRel.sep : (orLang L₁ L₂).Relations 2)
        ![Term.var (.inr 0), Term.var (.inl 0)])
  fromRels ⊔ fromSep

private theorem realize_isRightVertFO {L₁ L₂ : Language.{0, 0}}
    [Finite (Σ r, L₂.Relations r)] {C : Type*} [(orLang L₁ L₂).Structure C] (v : Fin 1 → C) :
    (isRightVertFO L₁ L₂).Realize v ↔ IsRightVert (L₁ := L₁) (L₂ := L₂) C (v 0) := by
  simp only [isRightVertFO, Formula.realize_sup, Formula.realize_iSup, Formula.realize_iExs,
    Formula.realize_inf, Formula.realize_equal, isRightVert_iff]
  simp only [Relations.formula, Relations.boundedFormula, Formula.Realize, BoundedFormula.Realize,
    Term.realize_relabel, Term.realize_var, Function.comp_apply, Sum.elim_inl, Sum.elim_inr]
  refine or_congr ?_ ?_
  · constructor
    · rintro ⟨⟨r, R₂⟩, j, t, ht, hj⟩; exact ⟨r, R₂, t, ht, j, hj⟩
    · rintro ⟨r, R₂, t, ht, j, hj⟩; exact ⟨⟨r, R₂⟩, j, t, ht, hj⟩
  · constructor
    · rintro ⟨w, hw⟩; refine ⟨w 0, ?_⟩; convert hw using 1; funext i; fin_cases i <;> rfl
    · rintro ⟨w, hw⟩; refine ⟨fun _ ↦ w, ?_⟩; convert hw using 1; funext i; fin_cases i <;> rfl

/-- FO formula defining `orAdj` in an `orLang L₁ L₂`-structure. -/
private noncomputable def orAdjFO (L₁ L₂ : Language.{0, 0})
    [Finite (Σ r, L₁.Relations r)] [Finite (Σ r, L₂.Relations r)] :
    (orLang L₁ L₂).Formula (Fin 2) :=
  let _ : Fintype (Σ r, L₁.Relations r) := Fintype.ofFinite _
  let _ : Fintype (Σ r, L₂.Relations r) := Fintype.ofFinite _
  let fromL₁ : (orLang L₁ L₂).Formula (Fin 2) :=
    Formula.iSup fun R : Σ r, L₁.Relations r ↦
      Formula.iSup fun i : Fin R.1 ↦ Formula.iSup fun j : Fin R.1 ↦
        Formula.iExs (Fin R.1)
          (Relations.formula (L := orLang L₁ L₂) (OrRel.left R.2) (fun m ↦ Term.var (.inr m)) ⊓
            Term.equal (Term.var (.inr i)) (Term.var (.inl 0)) ⊓
            Term.equal (Term.var (.inr j)) (Term.var (.inl 1)))
  let fromL₂ : (orLang L₁ L₂).Formula (Fin 2) :=
    Formula.iSup fun R : Σ r, L₂.Relations r ↦
      Formula.iSup fun i : Fin R.1 ↦ Formula.iSup fun j : Fin R.1 ↦
        Formula.iExs (Fin R.1)
          (Relations.formula (L := orLang L₁ L₂) (OrRel.right R.2) (fun m ↦ Term.var (.inr m)) ⊓
            Term.equal (Term.var (.inr i)) (Term.var (.inl 0)) ⊓
            Term.equal (Term.var (.inr j)) (Term.var (.inl 1)))
  let sep1 : (orLang L₁ L₂).Formula (Fin 2) :=
    Relations.formula (L := orLang L₁ L₂) (OrRel.sep : (orLang L₁ L₂).Relations 2)
      ![Term.var 0, Term.var 1]
  let sep2 : (orLang L₁ L₂).Formula (Fin 2) :=
    Relations.formula (L := orLang L₁ L₂) (OrRel.sep : (orLang L₁ L₂).Relations 2)
      ![Term.var 1, Term.var 0]
  fromL₁ ⊔ (fromL₂ ⊔ (sep1 ⊔ sep2))

private theorem realize_orAdjFO {L₁ L₂ : Language.{0, 0}}
    [Finite (Σ r, L₁.Relations r)] [Finite (Σ r, L₂.Relations r)]
    {C : Type*} [(orLang L₁ L₂).Structure C] (v : Fin 2 → C) :
    (orAdjFO L₁ L₂).Realize v ↔ orAdj (L₁ := L₁) (L₂ := L₂) C (v 0) (v 1) := by
  simp only [orAdjFO, Formula.realize_sup, Formula.realize_iSup, Formula.realize_iExs,
    Formula.realize_inf, Formula.realize_equal, orAdj_iff]
  simp only [Relations.formula, Relations.boundedFormula, Formula.Realize, BoundedFormula.Realize,
    Term.realize_relabel, Term.realize_var, Function.comp_apply, Sum.elim_inl, Sum.elim_inr]
  refine or_congr ?_ (or_congr ?_ (or_congr ?_ ?_))
  · constructor
    · rintro ⟨⟨r, R₁⟩, i, j, t, ⟨ht, hi⟩, hj⟩; exact ⟨r, R₁, t, ht, ⟨i, hi⟩, ⟨j, hj⟩⟩
    · rintro ⟨r, R₁, t, ht, ⟨i, hi⟩, ⟨j, hj⟩⟩; exact ⟨⟨r, R₁⟩, i, j, t, ⟨ht, hi⟩, hj⟩
  · constructor
    · rintro ⟨⟨r, R₂⟩, i, j, t, ⟨ht, hi⟩, hj⟩; exact ⟨r, R₂, t, ht, ⟨i, hi⟩, ⟨j, hj⟩⟩
    · rintro ⟨r, R₂, t, ht, ⟨i, hi⟩, ⟨j, hj⟩⟩; exact ⟨⟨r, R₂⟩, i, j, t, ⟨ht, hi⟩, hj⟩
  · constructor <;> (intro h; convert h using 1; funext i; fin_cases i <;> rfl)
  · constructor <;> (intro h; convert h using 1; funext i; fin_cases i <;> rfl)

/-- `FPR_P` formula (using a single binary `ifp`) defining `orConn` in finite `orLang L₁ L₂`
structures. -/
private noncomputable def orConnFPR (L₁ L₂ : Language.{0, 0}) (P : Set ℕ)
    [Finite (Σ r, L₁.Relations r)] [Finite (Σ r, L₂.Relations r)] :
    FPRFormula (orLang L₁ L₂) P [] (Fin 2) :=
  .op (.ifp 2)
    (fun _ ↦
      .disj
        (.ofFO (Term.equal (Term.var (.inr 0)) (Term.var (.inr 1))))
        (.ex (.conj
          (.rel .here ![Term.var (some (.inr 0)), Term.var none])
          (.ofFO ((orAdjFO L₁ L₂).relabel ![none, some (.inr 1)])))))
    ![Term.var 0, Term.var 1]

private theorem realize_orConnFPR {L₁ L₂ : Language.{0, 0}} {P : Set ℕ}
    [Finite (Σ r, L₁.Relations r)] [Finite (Σ r, L₂.Relations r)]
    {C : Type*} [(orLang L₁ L₂).Structure C] [Finite C] (v : Fin 2 → C) :
    (orConnFPR L₁ L₂ P).Realize (fprInterp P C) Operator.RelEnv.empty v ↔
      orConn (L₁ := L₁) (L₂ := L₂) C (v 0) (v 1) := by
  simp only [orConnFPR, Operator.Formula.Realize, fprInterp_ifp]
  let step : Set (Fin 2 → C) → Set (Fin 2 → C) := fun R ↦
    {xs | xs 0 = xs 1 ∨ ∃ z : C, ![xs 0, z] ∈ R ∧ orAdj (L₁ := L₁) (L₂ := L₂) C z (xs 1)}
  have hstep_eq : (fun R ↦ {xs : Fin 2 → C |
      (Operator.Formula.disj
        (.ofFO (Term.equal (Term.var (.inr 0)) (Term.var (.inr 1))))
        (.ex (.conj
          (.rel .here ![Term.var (some (.inr 0)), Term.var none])
          (.ofFO ((orAdjFO L₁ L₂).relabel ![none, some (.inr 1)]))))).Realize
        (fprInterp P C)
        (Operator.RelEnv.append
          (Operator.RelEnv.cons R Operator.RelEnv.empty) Operator.RelEnv.empty)
        (Sum.elim v xs)}) = step := by
    funext R; ext xs
    simp only [Set.mem_ofPred_eq, Operator.Formula.realize_disj, Operator.Formula.realize_ofFO,
      Operator.Formula.realize_ex, Operator.Formula.realize_conj, Operator.Formula.realize_rel,
      step]
    refine or_congr ?_ (exists_congr fun z ↦ and_congr ?_ ?_)
    · simp only [Formula.realize_equal, Term.realize_var, Sum.elim_inr]
    · have h1 :
          (fun i : Fin 2 ↦
            ((![Term.var (some (.inr 0)), Term.var none] :
              Fin 2 → (orLang L₁ L₂).Term (Option (Fin 2 ⊕ Fin 2))) i).realize
              (Option.elim · z (Sum.elim v xs))) = ![xs 0, z] := by
        funext i; fin_cases i <;> rfl
      rw [h1]; rfl
    · rw [Formula.realize_relabel, realize_orAdjFO]; rfl
  rw [hstep_eq]
  have hargs :
      (fun i : Fin 2 ↦
        ((![Term.var 0, Term.var 1] : Fin 2 → (orLang L₁ L₂).Term (Fin 2)) i).realize v) = v := by
    funext i; fin_cases i <;> rfl
  rw [hargs]
  constructor
  · intro h
    have hsub :
        ifpFixedPoint step ⊆ {xs : Fin 2 → C | orConn (L₁ := L₁) (L₂ := L₂) C (xs 0) (xs 1)} := by
      refine ifpFixedPoint_subset (fun R₁ R₂ hR xs hx ↦ ?_) (fun xs hx ↦ ?_)
      · rcases hx with heq | ⟨z, hz, hadj⟩
        · exact Or.inl heq
        · exact Or.inr ⟨z, hR hz, hadj⟩
      · change orConn (L₁ := L₁) (L₂ := L₂) C (xs 0) (xs 1)
        rw [orConn_iff]
        rcases hx with heq | ⟨z, hz, hadj⟩
        · rw [heq]
        · exact ((orConn_iff C (xs 0) z).mp hz).tail hadj
    exact hsub h
  · intro hconn
    rw [orConn_iff] at hconn
    have hcl := step_subset_ifpFixedPoint (k := 2) step
    have hgen : ∀ a b : C, Relation.ReflTransGen (orAdj (L₁ := L₁) (L₂ := L₂) C) a b →
        ![a, b] ∈ ifpFixedPoint step := by
      intro a b hab
      induction hab with
      | refl => exact hcl (Or.inl rfl)
      | tail _ hadj ih => exact hcl (Or.inr ⟨_, ih, hadj⟩)
    have hv : ![v 0, v 1] = v := by funext i; fin_cases i <;> rfl
    rw [← hv]
    exact hgen (v 0) (v 1) hconn

/-- **Order-free `FPR_P`-definability of `CSP(OR_T[A₁, A₂])`** (combining Corollary 3.12 with
`orTractable_inCSP_iff_components`): if `CSP(A₁)` and `CSP(A₂)` are `FPR_P`-definable over finite
relational languages `L₁, L₂` without `0`-ary relations, then `CSP(OR_T[A₁, A₂])` is
`FPR_P`-definable. -/
theorem fprDefinable_orTractable {L₁ L₂ : Language.{0, 0}} {P : Set ℕ}
    [L₁.IsRelational] [L₂.IsRelational]
    [IsEmpty (L₁.Relations 0)] [IsEmpty (L₂.Relations 0)]
    [Finite (Σ r, L₁.Relations r)] [Finite (Σ r, L₂.Relations r)]
    (A₁ A₂ : Type) [L₁.Structure A₁] [L₂.Structure A₂]
    (h₁ : FPRDefinable P (CSPClass L₁ A₁))
    (h₂ : FPRDefinable P (CSPClass L₂ A₂)) :
    let _ : (orLang L₁ L₂).Structure (OrElem A₁ A₂) := orTractableStruct
    FPRDefinable P (CSPClass (orLang L₁ L₂) (OrElem A₁ A₂)) := by
  dsimp only
  let _ : (orLang L₁ L₂).Structure (OrElem A₁ A₂) := orTractableStruct
  obtain ⟨φ₁, hφ₁⟩ := fprDefinable_iff.mp h₁
  obtain ⟨φ₂, hφ₂⟩ := fprDefinable_iff.mp h₂
  let I₁ : FPRInterpretation (orLang L₁ L₂) L₁ P 1 Unit :=
    { domain := .conj
        ((orConnFPR L₁ L₂ P).relabel ![Sum.inl (), Sum.inr 0])
        (.ofFO ((isLeftVertFO L₁ L₂).relabel fun _ ↦ Sum.inr 0))
      rel := fun R₁ ↦
        .ofFO (Relations.formula (L := orLang L₁ L₂) (OrRel.left R₁)
          (fun i ↦ Term.var (Sum.inr (i, 0)))) }
  let I₂ : FPRInterpretation (orLang L₁ L₂) L₂ P 1 Unit :=
    { domain := .conj
        ((orConnFPR L₁ L₂ P).relabel ![Sum.inl (), Sum.inr 0])
        (.ofFO ((isRightVertFO L₁ L₂).relabel fun _ ↦ Sum.inr 0))
      rel := fun R₂ ↦
        .ofFO (Relations.formula (L := orLang L₁ L₂) (OrRel.right R₂)
          (fun i ↦ Term.var (Sum.inr (i, 0)))) }
  let ψ₁ : FPRFormula (orLang L₁ L₂) P [] Unit :=
    (fprPullback I₁ φ₁).relabel fun
      | .inl () => ()
      | .inr (e, _) => Empty.elim e
  let ψ₂ : FPRFormula (orLang L₁ L₂) P [] Unit :=
    (fprPullback I₂ φ₂).relabel fun
      | .inl () => ()
      | .inr (e, _) => Empty.elim e
  let disjF : FPRSentence (orLang L₁ L₂) P :=
    .all (.neg (.conj
      (.ofFO ((isLeftVertFO L₁ L₂).relabel fun _ ↦ none))
      (.ofFO ((isRightVertFO L₁ L₂).relabel fun _ ↦ none))))
  let compF : FPRSentence (orLang L₁ L₂) P :=
    .all (.disj (ψ₁.relabel fun _ ↦ none) (ψ₂.relabel fun _ ↦ none))
  refine fprDefinable_iff.mpr ⟨.conj disjF compF, fun C _ ↦ ?_⟩
  simp only [mem_cspClass_iff, orTractable_inCSP_iff_components,
    fprSentence_realize_iff, Operator.Formula.realize_conj, disjF, compF,
    Operator.Formula.realize_all, Operator.Formula.realize_neg, Operator.Formula.realize_disj,
    Operator.Formula.realize_ofFO, Operator.Formula.realize_relabel, Formula.realize_relabel]
  refine and_congr (forall_congr' fun v ↦ not_congr (and_congr ?_ ?_)) (forall_congr' fun v ↦ ?_)
  · exact (realize_isLeftVertFO (L₁ := L₁) (L₂ := L₂) (C := C) (fun _ ↦ v)).symm
  · exact (realize_isRightVertFO (L₁ := L₁) (L₂ := L₂) (C := C) (fun _ ↦ v)).symm
  · refine or_congr ?_ ?_
    · have hreal : ψ₁.Realize (fprInterp P C) Operator.RelEnv.empty (fun _ ↦ v) ↔
          φ₁.Realize (I₁.Model C (fun _ ↦ v)) := by
        simp only [ψ₁, Operator.Formula.realize_relabel, fprSentence_realize_iff]
        have h := realize_fprPullback I₁ (fun _ ↦ v) φ₁ Operator.RelEnv.empty
          Operator.RelEnv.empty (fun r ↦ nomatch r) Empty.elim
        have heq : (fun _ : Unit ↦ v) ∘ (fun | .inl () => () | .inr (e, _) => Empty.elim e) =
            Sum.elim (fun _ ↦ v) fun q : Empty × Fin 1 ↦
              (Empty.elim q.1 : I₁.Model C (fun _ ↦ v)).1 q.2 := by
          funext u; rcases u with ⟨⟩ | ⟨e, _⟩
          · rfl
          · exact e.elim
        rw [heq]; exact h
      have heq1 : (Option.elim · v Empty.elim : Option Empty → C) ∘ (fun _ : Unit ↦ none) =
          (fun _ ↦ v) := rfl
      have hfin1 : Finite (I₁.Model C (fun _ ↦ v)) :=
        instFiniteFPRInterpretationModel I₁ C (fun _ ↦ v)
      have hφ₁' : InCSP L₁ A₁ (I₁.Model C (fun _ ↦ v)) ↔ φ₁.Realize (I₁.Model C (fun _ ↦ v)) := by
        have h := @hφ₁ ⟨I₁.Model C (fun _ ↦ v), inferInstance⟩ hfin1
        rw [mem_cspClass_iff] at h
        exact h
      rw [heq1, hreal, ← hφ₁']
      let _ := orLeftSubStruct (L₁ := L₁) (L₂ := L₂)
        {u : C | orConn (L₁ := L₁) (L₂ := L₂) C v u ∧ IsLeftVert (L₁ := L₁) (L₂ := L₂) C u}
      have hiso : {u : C // orConn (L₁ := L₁) (L₂ := L₂) C v u ∧
          IsLeftVert (L₁ := L₁) (L₂ := L₂) C u} ≃[L₁] (I₁.Model C (fun _ ↦ v)) :=
        { toFun := fun u ↦ ⟨fun _ ↦ u.1, by
            simp only [I₁, Operator.Formula.realize_conj, Operator.Formula.realize_relabel,
              Operator.Formula.realize_ofFO, Formula.realize_relabel, realize_orConnFPR,
              realize_isLeftVertFO]
            exact u.2⟩
          invFun := fun x ↦ ⟨x.1 0, by
            have hx := x.2
            simp only [I₁, Operator.Formula.realize_conj, Operator.Formula.realize_relabel,
              Operator.Formula.realize_ofFO, Formula.realize_relabel, realize_orConnFPR,
              realize_isLeftVertFO] at hx
            exact hx⟩
          left_inv := fun u ↦ Subtype.ext rfl
          right_inv := fun x ↦ Subtype.ext (funext fun j ↦ by fin_cases j; rfl)
          map_fun' := fun fn ↦ isEmptyElim fn
          map_rel' := fun _ _ ↦ Iff.rfl }
      exact ⟨InCSP.of_equiv hiso.symm, InCSP.of_equiv hiso⟩
    · have hreal : ψ₂.Realize (fprInterp P C) Operator.RelEnv.empty (fun _ ↦ v) ↔
          φ₂.Realize (I₂.Model C (fun _ ↦ v)) := by
        simp only [ψ₂, Operator.Formula.realize_relabel, fprSentence_realize_iff]
        have h := realize_fprPullback I₂ (fun _ ↦ v) φ₂ Operator.RelEnv.empty
          Operator.RelEnv.empty (fun r ↦ nomatch r) Empty.elim
        have heq : (fun _ : Unit ↦ v) ∘ (fun | .inl () => () | .inr (e, _) => Empty.elim e) =
            Sum.elim (fun _ ↦ v) fun q : Empty × Fin 1 ↦
              (Empty.elim q.1 : I₂.Model C (fun _ ↦ v)).1 q.2 := by
          funext u; rcases u with ⟨⟩ | ⟨e, _⟩
          · rfl
          · exact e.elim
        rw [heq]; exact h
      have heq2 : (Option.elim · v Empty.elim : Option Empty → C) ∘ (fun _ : Unit ↦ none) =
          (fun _ ↦ v) := rfl
      have hfin2 : Finite (I₂.Model C (fun _ ↦ v)) :=
        instFiniteFPRInterpretationModel I₂ C (fun _ ↦ v)
      have hφ₂' : InCSP L₂ A₂ (I₂.Model C (fun _ ↦ v)) ↔ φ₂.Realize (I₂.Model C (fun _ ↦ v)) := by
        have h := @hφ₂ ⟨I₂.Model C (fun _ ↦ v), inferInstance⟩ hfin2
        rw [mem_cspClass_iff] at h
        exact h
      rw [heq2, hreal, ← hφ₂']
      let _ := orRightSubStruct (L₁ := L₁) (L₂ := L₂)
        {u : C | orConn (L₁ := L₁) (L₂ := L₂) C v u ∧ IsRightVert (L₁ := L₁) (L₂ := L₂) C u}
      have hiso : {u : C // orConn (L₁ := L₁) (L₂ := L₂) C v u ∧
          IsRightVert (L₁ := L₁) (L₂ := L₂) C u} ≃[L₂] (I₂.Model C (fun _ ↦ v)) :=
        { toFun := fun u ↦ ⟨fun _ ↦ u.1, by
            simp only [I₂, Operator.Formula.realize_conj, Operator.Formula.realize_relabel,
              Operator.Formula.realize_ofFO, Formula.realize_relabel, realize_orConnFPR,
              realize_isRightVertFO]
            exact u.2⟩
          invFun := fun x ↦ ⟨x.1 0, by
            have hx := x.2
            simp only [I₂, Operator.Formula.realize_conj, Operator.Formula.realize_relabel,
              Operator.Formula.realize_ofFO, Formula.realize_relabel, realize_orConnFPR,
              realize_isRightVertFO] at hx
            exact hx⟩
          left_inv := fun u ↦ Subtype.ext rfl
          right_inv := fun x ↦ Subtype.ext (funext fun j ↦ by fin_cases j; rfl)
          map_fun' := fun fn ↦ isEmptyElim fn
          map_rel' := fun _ _ ↦ Iff.rfl }
      exact ⟨InCSP.of_equiv hiso.symm, InCSP.of_equiv hiso⟩

/-- Concrete instance: `CSP(OR_T[ℤ_2^[3], ℤ_3^[3]])` is definable in `FPR_{2, 3}`. -/
theorem fprDefinable_orTractable_Z2_Z3 :
    let _ : (CosetLang (Multiplicative (ZMod 2)) 3).Structure (Multiplicative (ZMod 2)) :=
      cosetTemplate (Multiplicative (ZMod 2)) 3
    let _ : (CosetLang (Multiplicative (ZMod 3)) 3).Structure (Multiplicative (ZMod 3)) :=
      cosetTemplate (Multiplicative (ZMod 3)) 3
    let _ : (orLang (CosetLang (Multiplicative (ZMod 2)) 3)
        (CosetLang (Multiplicative (ZMod 3)) 3)).Structure
        (OrElem (Multiplicative (ZMod 2)) (Multiplicative (ZMod 3))) := orTractableStruct
    FPRDefinable ({2, 3} : Set ℕ)
      (CSPClass (orLang (CosetLang (Multiplicative (ZMod 2)) 3)
          (CosetLang (Multiplicative (ZMod 3)) 3))
        (OrElem (Multiplicative (ZMod 2)) (Multiplicative (ZMod 3)))) := by
  dsimp only
  let _ : (CosetLang (Multiplicative (ZMod 2)) 3).Structure (Multiplicative (ZMod 2)) :=
    cosetTemplate (Multiplicative (ZMod 2)) 3
  let _ : (CosetLang (Multiplicative (ZMod 3)) 3).Structure (Multiplicative (ZMod 3)) :=
    cosetTemplate (Multiplicative (ZMod 3)) 3
  let _ : (orLang (CosetLang (Multiplicative (ZMod 2)) 3)
      (CosetLang (Multiplicative (ZMod 3)) 3)).Structure
      (OrElem (Multiplicative (ZMod 2)) (Multiplicative (ZMod 3))) := orTractableStruct
  have hfin2 : Finite (Σ r, (CosetLang (Multiplicative (ZMod 2)) 3).Relations r) := by
    classical
    let f : (Σ r, (CosetLang (Multiplicative (ZMod 2)) 3).Relations r) →
        (Σ r : Fin 4, Set (Fin r.1 → Multiplicative (ZMod 2))) :=
      fun ⟨r, R⟩ ↦ ⟨⟨r, Nat.lt_succ_of_le R.2.2.1⟩, R.1⟩
    exact Finite.of_injective f fun ⟨r₁, R₁⟩ ⟨r₂, R₂⟩ h ↦ by
      have hr : r₁ = r₂ := congrArg (fun s ↦ s.1.1) h
      subst hr
      exact Sigma.ext rfl (heq_of_eq (Subtype.ext (eq_of_heq (Sigma.mk.inj_iff.mp h).2)))
  have hfin3 : Finite (Σ r, (CosetLang (Multiplicative (ZMod 3)) 3).Relations r) := by
    classical
    let f : (Σ r, (CosetLang (Multiplicative (ZMod 3)) 3).Relations r) →
        (Σ r : Fin 4, Set (Fin r.1 → Multiplicative (ZMod 3))) :=
      fun ⟨r, R⟩ ↦ ⟨⟨r, Nat.lt_succ_of_le R.2.2.1⟩, R.1⟩
    exact Finite.of_injective f fun ⟨r₁, R₁⟩ ⟨r₂, R₂⟩ h ↦ by
      have hr : r₁ = r₂ := congrArg (fun s ↦ s.1.1) h
      subst hr
      exact Sigma.ext rfl (heq_of_eq (Subtype.ext (eq_of_heq (Sigma.mk.inj_iff.mp h).2)))
  have h02 : IsEmpty ((CosetLang (Multiplicative (ZMod 2)) 3).Relations 0) :=
    ⟨fun R ↦ absurd R.2.1 (by omega)⟩
  have h03 : IsEmpty ((CosetLang (Multiplicative (ZMod 3)) 3).Relations 0) :=
    ⟨fun R ↦ absurd R.2.1 (by omega)⟩
  exact fprDefinable_orTractable (Multiplicative (ZMod 2)) (Multiplicative (ZMod 3))
    (fprDefinable_cosetCSP_zmod 2 3 (by simp))
    (fprDefinable_cosetCSP_zmod 3 3 (by simp))

end Papers.arxiv_2407_09097
