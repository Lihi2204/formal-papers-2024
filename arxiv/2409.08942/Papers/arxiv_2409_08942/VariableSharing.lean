module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Shawn Standefer, Shay Allen Logan, Thomas
   Macaulay Ferguson, "Topics, Non-Uniform Substitutions, and Variable Sharing",
   arXiv:2409.08942v1, https://arxiv.org/abs/2409.08942v1, DOI:
   https://doi.org/10.1017/s1755020325100725. Original paper copyright (c) 2025 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2409_08942.CLV

/-!
# Polarity Assignments, Variable Sharing, and Lericone-Relevant Logics

Strict containment $\mathbf{BM} \subsetneq \mathbf{CLV}$ (`bmLogic_subset_clvLogic`,
`bmLogic_ssubset_clvLogic`) and refutation of contraction and mingle in $\mathbf{CLV}$
(`not_mem_clvLogic_contraction`, `not_mem_clvLogic_mingle`), positive, negative, and separating
polarity assignments (`posAssign`, `negAssign`, `sepAssign`), Belnap's variable-sharing property
and lericone variable sharing for $\mathbf{CLV}$ and $\mathbf{BM}$ (`hasVariableSharing_clvLogic`,
`exists_shared_lrn_of_imp_mem_clvLogic`, `bmProvable_exists_shared_lrn_of_imp`), and Standefer's
structural classification of lericone-relevant and lericone-hyperformal logics
(`HasLericoneVariableSharing`, `IsLericoneRelevantLogic`, `IsRelevantLericoneHyperformalLogic`,
`isLericoneRelevantLogic_of_hyperformal_sublogic_classicalLogic`) under standard Lean axioms.

## Main declarations

- `Papers.arxiv_2409_08942.bmLogic_subset_clvLogic`,
  `Papers.arxiv_2409_08942.imp_or_imp_mem_clvLogic`,
  `Papers.arxiv_2409_08942.bmLogic_ssubset_clvLogic`,
  `Papers.arxiv_2409_08942.not_mem_clvLogic_contraction`,
  `Papers.arxiv_2409_08942.not_mem_clvLogic_mingle`.
- `Papers.arxiv_2409_08942.posAssign`, `Papers.arxiv_2409_08942.negAssign`,
  `Papers.arxiv_2409_08942.posAssign_eval_snocC`,
  `Papers.arxiv_2409_08942.negAssign_eval_snocC`,
  `Papers.arxiv_2409_08942.sepAssign`,
  `Papers.arxiv_2409_08942.sepAssign_eval_impLeft`,
  `Papers.arxiv_2409_08942.sepAssign_eval_impRight`.
- `Papers.arxiv_2409_08942.hasVariableSharing_clvLogic`,
  `Papers.arxiv_2409_08942.exists_shared_lrn_of_imp_mem_clvLogic`,
  `Papers.arxiv_2409_08942.bmProvable_exists_shared_lrn_of_imp`,
  `Papers.arxiv_2409_08942.isRelevantLogic_clvLogic`.
- `Papers.arxiv_2409_08942.HasLericoneVariableSharing`,
  `Papers.arxiv_2409_08942.IsLericoneRelevantLogic`,
  `Papers.arxiv_2409_08942.IsRelevantLericoneHyperformalLogic`,
  `Papers.arxiv_2409_08942.isLericoneRelevantLogic_of_hyperformal_sublogic_classicalLogic`,
  `Papers.arxiv_2409_08942.isLericoneRelevantLogic_clvLogic`,
  `Papers.arxiv_2409_08942.isLericoneRelevantLogic_bmLogic`.

## Source correspondence

Formalizes Corollary 3, Section 3.2 relevant-logic predicates, and Section
4.2 of Shawn Standefer, Shay Allen Logan, and Thomas Macaulay
Ferguson, *Topics, Non-Uniform Substitutions, and Variable Sharing* (`arXiv:2409.08942v1`,
`main.tex`):

- Corollary 3 (, `main.tex` lines 388–393, 766) & Section 3.2 (`main.tex`
  lines 433–441): `bmProvable_exists_shared_lrn_of_imp`, `HasLericoneVariableSharing`,
  `IsLericoneRelevantLogic`, `IsRelevantLericoneHyperformalLogic`,
  `isLericoneRelevantLogic_of_hyperformal_sublogic_classicalLogic`,
  `isLericoneRelevantLogic_clvLogic`, `isLericoneRelevantLogic_bmLogic`.
- Section 4.2 (`main.tex` lines 611–769), Definition 18, Lemmas 11–13, Theorem 4, & Corollary 5:
  `bmLogic_subset_clvLogic`, `imp_or_imp_mem_clvLogic`, `bmLogic_ssubset_clvLogic`,
  `not_mem_clvLogic_contraction`, `not_mem_clvLogic_mingle`, `posAssign`, `negAssign`,
  `posAssign_eval_snocC`, `negAssign_eval_snocC`, `sepAssign`, `sepAssign_eval_impLeft`,
  `sepAssign_eval_impRight`, `hasVariableSharing_clvLogic`,
  `exists_shared_lrn_of_imp_mem_clvLogic`, `isRelevantLogic_clvLogic`.

## Formalization Notes

None.
-/

@[expose] public section

universe u

namespace Papers.arxiv_2409_08942

open RelevantLogic RelevantLogic.RelevantFormula

/-! ### Strict Containment `BM ⊂ CLV`, Fallacy Refutations, and Polarity Assignments -/

section RelevantAndVariableSharing

variable {α : Type u}

/-- Every theorem of $\mathbf{BM}$ is classically lericone valid: `bmLogic α ⊆ clvLogic α`. -/
theorem bmLogic_subset_clvLogic : bmLogic α ⊆ clvLogic α := by
  rw [← lrcnClosure_classicalLogic_eq_clvLogic]
  exact subset_lrcnClosure_of_isLericoneSubstClosed bmLogic_subset_classicalLogic
    isLericoneSubstClosed_bmLogic

/-- The prelinearity disjunction $(p \to q) \lor (q \to r)$ belongs to `clvLogic α`. -/
theorem imp_or_imp_mem_clvLogic (p q r : α) :
    ((var p).imp (var q)).or ((var q).imp (var r)) ∈ clvLogic α := by
  rw [mem_clvLogic_iff, isClassicallyLericoneValid_iff_eval]; intro f
  simp only [LericoneAssign.eval_or, LericoneAssign.eval_imp_eps, LericoneAssign.eval_var]
  cases f .c p <;> cases f .c q <;> cases f .c r <;> rfl

/-- Over any nontrivial variable carrier `α`, $\mathbf{BM} \subsetneq \mathbf{CLV}$. -/
theorem bmLogic_ssubset_clvLogic [Nontrivial α] : bmLogic α ⊂ clvLogic α := by
  obtain ⟨p, q, hpq⟩ := exists_pair_ne α
  refine Set.ssubset_iff_subset_ne.mpr ⟨bmLogic_subset_clvLogic, fun heq ↦ ?_⟩
  exact not_bProvable_imp_or_imp hpq hpq.symm
    (bmLogic_subset_bLogic (heq.symm ▸ imp_or_imp_mem_clvLogic p q p))

/-- Contraction $(p \to (p \to q)) \to (p \to q)$ does not belong to `clvLogic α`. -/
theorem not_mem_clvLogic_contraction (p q : α) :
    (((var p).imp ((var p).imp (var q))).imp ((var p).imp (var q))) ∉ clvLogic α := by
  intro hmem
  let f : LericoneAssign α := fun x _ ↦ decide (x = .l .c)
  have hf := isClassicallyLericoneValid_iff_eval.mp hmem f
  rw [LericoneAssign.eval_imp_eps, LericoneAssign.eval_imp_of_ne_eps f (by rintro ⟨⟩),
    LericoneAssign.eval_imp_of_ne_eps f (by rintro ⟨⟩),
    LericoneAssign.eval_imp_of_ne_eps f (by rintro ⟨⟩)] at hf
  simp only [LericoneAssign.eval_var] at hf; simp [f] at hf

/-- Mingle $p \to (p \to p)$ does not belong to `clvLogic α`. -/
theorem not_mem_clvLogic_mingle (p : α) :
    ((var p).imp ((var p).imp (var p))) ∉ clvLogic α := by
  intro hmem
  let f : LericoneAssign α := fun x _ ↦ decide (x = .c ∨ x = .l .c)
  have hf := isClassicallyLericoneValid_iff_eval.mp hmem f
  rw [LericoneAssign.eval_imp_eps, LericoneAssign.eval_imp_of_ne_eps f (by rintro ⟨⟩)] at hf
  simp only [LericoneAssign.eval_var] at hf; simp [f] at hf

/-- Positive polarity assignment $f^+_A$ for occurrences in `A.imp C`. -/
noncomputable def posAssign (A C : RelevantFormula α) : LericoneAssign α := fun y p ↦ by
  classical
  exact decide (∃ (x : Lrn) (occ : SubformulaOcc (.imp A C) (.var p)),
    y = x.snocC ∧ x.IsPositive ∧ lrcn occ = x.snocC)

lemma posAssign_def (A C : RelevantFormula α) (y : LericoneSeq) (p : α) :
    posAssign A C y p =
      let _ := Classical.propDecidable
      decide (∃ (x : Lrn) (occ : SubformulaOcc (.imp A C) (.var p)),
        y = x.snocC ∧ x.IsPositive ∧ lrcn occ = x.snocC) := rfl

/-- Negative polarity assignment $f^-_A$ for occurrences in `C.imp A`. -/
noncomputable def negAssign (A C : RelevantFormula α) : LericoneAssign α := fun y p ↦ by
  classical
  exact !decide (∃ (x : Lrn) (occ : SubformulaOcc (.imp C A) (.var p)),
    y = x.snocC ∧ x.IsPositive ∧ lrcn occ = x.snocC)

lemma negAssign_def (A C : RelevantFormula α) (y : LericoneSeq) (p : α) :
    negAssign A C y p =
      let _ := Classical.propDecidable
      !decide (∃ (x : Lrn) (occ : SubformulaOcc (.imp C A) (.var p)),
        y = x.snocC ∧ x.IsPositive ∧ lrcn occ = x.snocC) := rfl

private lemma isPos_eq_true_iff_isPositive {x : Lrn} : x.isPos = true ↔ x.IsPositive :=
  decide_eq_true_iff

private lemma polarity_eval_snocC {f : LericoneAssign α} {A B C : RelevantFormula α} (sgn : Bool)
    (hvar : ∀ {p : α} (occ : SubformulaOcc A (.var p)) {x : Lrn},
      lrcn (SubformulaOcc.impLeft (φ₂ := C) occ) = x.snocC → f x.snocC p = (x.isPos == sgn))
    (occ : SubformulaOcc A B) {x : Lrn}
    (hlrcn : lrcn (SubformulaOcc.impLeft (φ₂ := C) occ) = x.snocC) :
    f.eval x.snocC B = (x.isPos == sgn) := by
  induction B generalizing x with
  | var _ => exact hvar occ hlrcn
  | and B₁ B₂ ih₁ ih₂ =>
    have h₁ : lrcn (SubformulaOcc.impLeft (φ₂ := C) (occ.trans (.andLeft .here))) = x.snocC := by
      simpa [← SubformulaOcc.impLeft_trans] using hlrcn
    have h₂ : lrcn (SubformulaOcc.impLeft (φ₂ := C) (occ.trans (.andRight .here))) = x.snocC := by
      simpa [← SubformulaOcc.impLeft_trans] using hlrcn
    simp [ih₁ (occ.trans (.andLeft .here)) h₁, ih₂ (occ.trans (.andRight .here)) h₂]
  | or B₁ B₂ ih₁ ih₂ =>
    have h₁ : lrcn (SubformulaOcc.impLeft (φ₂ := C) (occ.trans (.orLeft .here))) = x.snocC := by
      simpa [← SubformulaOcc.impLeft_trans] using hlrcn
    have h₂ : lrcn (SubformulaOcc.impLeft (φ₂ := C) (occ.trans (.orRight .here))) = x.snocC := by
      simpa [← SubformulaOcc.impLeft_trans] using hlrcn
    simp [ih₁ (occ.trans (.orLeft .here)) h₁, ih₂ (occ.trans (.orRight .here)) h₂]
  | neg B₁ ih =>
    have h₁ : lrcn (SubformulaOcc.impLeft (φ₂ := C) (occ.trans (.negSub .here))) =
        (Lrn.n x).snocC := by
      rw [← SubformulaOcc.impLeft_trans, lrcn_trans, hlrcn]; rfl
    rw [LericoneAssign.eval_neg, show LericoneSeq.n x.snocC = (Lrn.n x).snocC from rfl,
      ih (occ.trans (.negSub .here)) h₁, Lrn.isPos_n]
    cases x.isPos <;> cases sgn <;> rfl
  | imp B₁ B₂ ih₁ ih₂ =>
    have hL : lrcn (SubformulaOcc.impLeft (φ₂ := C) (occ.trans (.impLeft .here))) =
        (Lrn.l x).snocC := by
      rw [← SubformulaOcc.impLeft_trans, lrcn_trans, hlrcn]
      exact lrcnFrom_impLeft_of_ne_eps (Lrn.snocC_ne_eps x) .here
    have hR : lrcn (SubformulaOcc.impLeft (φ₂ := C) (occ.trans (.impRight .here))) =
        (Lrn.r x).snocC := by
      rw [← SubformulaOcc.impLeft_trans, lrcn_trans, hlrcn]
      exact lrcnFrom_impRight_of_ne_eps (Lrn.snocC_ne_eps x) .here
    rw [LericoneAssign.eval_imp_snocC, ih₁ (occ.trans (.impLeft .here)) hL,
      ih₂ (occ.trans (.impRight .here)) hR, Lrn.isPos_l, Lrn.isPos_r]
    cases x.isPos <;> cases sgn <;> rfl

/-- For `occ : SubformulaOcc A B` with `lrcn (SubformulaOcc.impLeft occ) = x.snocC`,
`(posAssign A C).eval x.snocC B = x.isPos`. -/
theorem posAssign_eval_snocC {A B : RelevantFormula α} (C : RelevantFormula α)
    (occ : SubformulaOcc A B) {x : Lrn}
    (hlrcn : lrcn (SubformulaOcc.impLeft (φ₂ := C) occ) = x.snocC) :
    (posAssign A C).eval x.snocC B = x.isPos := by
  simpa using polarity_eval_snocC (f := posAssign A C) true (fun {p} o {y} hy ↦ by
    classical
    rw [posAssign_def]
    by_cases hpos : y.isPos = true
    · rw [hpos, show (true == true) = true from rfl, decide_eq_true_eq]
      exact ⟨y, .impLeft o, rfl, isPos_eq_true_iff_isPositive.mp hpos, hy⟩
    · simp only [Bool.not_eq_true] at hpos
      rw [hpos, show (false == true) = false from rfl, decide_eq_false_iff_not]
      rintro ⟨y', _, hy', hy'pos, -⟩
      rcases Lrn.snocC_injective hy' with rfl
      rw [isPos_eq_true_iff_isPositive.mpr hy'pos] at hpos; cases hpos) occ hlrcn

/-- For `occ : SubformulaOcc A B` with `lrcn (SubformulaOcc.impLeft occ) = x.snocC`,
`(negAssign A C).eval x.snocC B = !x.isPos`. -/
theorem negAssign_eval_snocC {A B : RelevantFormula α} (C : RelevantFormula α)
    (occ : SubformulaOcc A B) {x : Lrn}
    (hlrcn : lrcn (SubformulaOcc.impLeft (φ₂ := C) occ) = x.snocC) :
    (negAssign A C).eval x.snocC B = !x.isPos := by
  simpa using polarity_eval_snocC (f := negAssign A C) false (fun {p} o {y} hy ↦ by
    classical
    rw [negAssign_def]
    have hyR : lrcn (SubformulaOcc.impRight (φ₁ := C) o) = y.snocC := by simpa using hy
    by_cases hpos : y.isPos = true
    · rw [hpos, show (true == false) = false from rfl, Bool.not_eq_false', decide_eq_true_eq]
      exact ⟨y, .impRight o, rfl, isPos_eq_true_iff_isPositive.mp hpos, hyR⟩
    · simp only [Bool.not_eq_true] at hpos
      rw [hpos, show (false == false) = true from rfl, Bool.not_eq_true', decide_eq_false_iff_not]
      rintro ⟨y', _, hy', hy'pos, -⟩
      rcases Lrn.snocC_injective hy' with rfl
      rw [isPos_eq_true_iff_isPositive.mpr hy'pos] at hpos; cases hpos) occ hlrcn

/-- Separating assignment $h$ combining `posAssign A B` on atomic occurrences in `A` and
`negAssign B A` on atomic occurrences in `B`, defaulting to `true` elsewhere. -/
noncomputable def sepAssign (A B : RelevantFormula α) : LericoneAssign α := fun x p ↦ by
  classical
  exact
    if ∃ occ : SubformulaOcc A (.var p), lrcn (SubformulaOcc.impLeft (φ₂ := B) occ) = x then
      posAssign A B x p
    else if ∃ occ : SubformulaOcc B (.var p), lrcn (SubformulaOcc.impRight (φ₁ := A) occ) = x then
      negAssign B A x p
    else true

lemma sepAssign_def (A B : RelevantFormula α) (x : LericoneSeq) (p : α) :
    sepAssign A B x p =
      let _ := Classical.propDecidable
      if ∃ occ : SubformulaOcc A (.var p), lrcn (SubformulaOcc.impLeft (φ₂ := B) occ) = x then
        posAssign A B x p
      else if ∃ occ : SubformulaOcc B (.var p), lrcn (SubformulaOcc.impRight (φ₁ := A) occ) = x then
        negAssign B A x p
      else true := rfl

/-- `sepAssign A B` agrees with `posAssign A B` on every subformula occurrence
`occA : SubformulaOcc A D` at `lrcn (SubformulaOcc.impLeft occA)`. -/
theorem sepAssign_eval_impLeft {A D : RelevantFormula α} (B : RelevantFormula α)
    (occA : SubformulaOcc A D) :
    (sepAssign A B).eval (lrcn (SubformulaOcc.impLeft (φ₂ := B) occA)) D =
      (posAssign A B).eval (lrcn (SubformulaOcc.impLeft (φ₂ := B) occA)) D := by
  refine LericoneAssign.eval_congr fun {p} occD ↦ ?_
  classical
  have hex : ∃ occ : SubformulaOcc A (.var p),
      lrcn (SubformulaOcc.impLeft (φ₂ := B) occ) =
        lrcnFrom (lrcn (SubformulaOcc.impLeft (φ₂ := B) occA)) occD :=
    ⟨occA.trans occD, by rw [← SubformulaOcc.impLeft_trans, lrcn_trans]⟩
  rw [sepAssign_def]; simp only [hex, ↓reduceIte]

/-- When `A` and `B` share no atoms, `sepAssign A B` agrees with `negAssign B A` on every
subformula occurrence `occB : SubformulaOcc B D` at `lrcn (SubformulaOcc.impRight occB)`. -/
theorem sepAssign_eval_impRight {A B D : RelevantFormula α}
    (hdisj : Disjoint A.varSet B.varSet) (occB : SubformulaOcc B D) :
    (sepAssign A B).eval (lrcn (SubformulaOcc.impRight (φ₁ := A) occB)) D =
      (negAssign B A).eval (lrcn (SubformulaOcc.impRight (φ₁ := A) occB)) D := by
  refine LericoneAssign.eval_congr fun {p} occD ↦ ?_
  classical
  have hnoA : ¬ ∃ occ : SubformulaOcc A (.var p),
      lrcn (SubformulaOcc.impLeft (φ₂ := B) occ) =
        lrcnFrom (lrcn (SubformulaOcc.impRight (φ₁ := A) occB)) occD := by
    rintro ⟨occA', -⟩
    exact Set.disjoint_left.mp hdisj occA'.mem_varSet (occB.trans occD).mem_varSet
  have hexB : ∃ occ : SubformulaOcc B (.var p),
      lrcn (SubformulaOcc.impRight (φ₁ := A) occ) =
        lrcnFrom (lrcn (SubformulaOcc.impRight (φ₁ := A) occB)) occD :=
    ⟨occB.trans occD, by rw [← SubformulaOcc.impRight_trans, lrcn_trans]⟩
  rw [sepAssign_def]; simp only [hnoA, hexB, ↓reduceIte]

/-! ### Variable Sharing and Structural Classification of Lericone-Relevant Logics -/

/-- `clvLogic α` enjoys Belnap's variable-sharing property. -/
theorem hasVariableSharing_clvLogic : HasVariableSharing (clvLogic α) := by
  rw [hasVariableSharing_iff]; intro A B himp
  rw [← Set.not_disjoint_iff_nonempty_inter]; intro hdisj
  have hA : (sepAssign A B).eval .c A = true := by
    have h₁ := sepAssign_eval_impLeft B (SubformulaOcc.here (φ := A))
    have h₂ := posAssign_eval_snocC B (SubformulaOcc.here (φ := A)) (x := .eps) rfl
    simpa using h₁.trans h₂
  have hB : (sepAssign A B).eval .c B = false := by
    have h₁ := sepAssign_eval_impRight hdisj (SubformulaOcc.here (φ := B))
    have h₂ := negAssign_eval_snocC A (SubformulaOcc.here (φ := B)) (x := .eps) rfl
    simpa using h₁.trans h₂
  have heval := isClassicallyLericoneValid_iff_eval.mp himp (sepAssign A B)
  rw [LericoneAssign.eval_imp_eps, hA, hB] at heval; cases heval

/-- If $A \to B \in \mathbf{CLV}$, then $A$ and $B$ share an atom $p$ with identical lericone
sequence $\overline{x}c$ in $A \to B$. -/
theorem exists_shared_lrn_of_imp_mem_clvLogic {A B : RelevantFormula α}
    (h : .imp A B ∈ clvLogic α) :
    ∃ (p : α) (x : Lrn) (occA : SubformulaOcc A (.var p)) (occB : SubformulaOcc B (.var p)),
      lrcn (SubformulaOcc.impLeft (φ₂ := B) occA) = x.snocC ∧
      lrcn (SubformulaOcc.impRight (φ₁ := A) occB) = x.snocC := by
  have hu : .imp (univAtomicSubst.apply .c A) (univAtomicSubst.apply .c B) ∈
      clvLogic (LericoneSeq × α) := h.apply_eps univAtomicSubst
  obtain ⟨p, x, occA, occB, hl, hr, -, -⟩ :=
    LericoneSubst.exists_shared_lrn_of_isAtomicInjective univAtomicSubst_isAtomicInjective
      (hasVariableSharing_clvLogic hu)
  exact ⟨p, x, occA, occB, hl, hr⟩

/-- If $A \to B$ is provable in $\mathbf{BM}$, then $A$ and $B$ share an atom $p$ occurring under
the identical $\mathsf{LRN}$ sequence $\overline{x}$ in both $A$ and $B$. -/
theorem bmProvable_exists_shared_lrn_of_imp {A B : RelevantFormula α}
    (h : BMProvable (.imp A B)) :
    ∃ (p : α) (x : Lrn) (occA : SubformulaOcc A (.var p)) (occB : SubformulaOcc B (.var p)),
      lrcn (SubformulaOcc.impLeft (φ₂ := B) occA) = x.snocC ∧
      lrcn (SubformulaOcc.impRight (φ₁ := A) occB) = x.snocC :=
  exists_shared_lrn_of_imp_mem_clvLogic (bmLogic_subset_clvLogic h)

/-- `clvLogic α` is closed under plain uniform substitutions. -/
theorem isPlainSubstClosed_clvLogic : IsPlainSubstClosed (clvLogic α) :=
  isLericoneSubstClosed_clvLogic.isPlainSubstClosed

/-- `clvLogic α` is closed under modus ponens. -/
theorem isClosedModusPonens_clvLogic : IsClosedModusPonens (clvLogic α) := by
  rw [← lrcnClosure_classicalLogic_eq_clvLogic, isClosedModusPonens_iff]
  intro A B hA hAB σ
  have h₁ : σ.apply .eps A ∈ classicalLogic α := hA σ
  have h₂ : σ.cTransform.apply .eps (A.imp B) ∈ classicalLogic α := hAB σ.cTransform
  rw [LericoneSubst.apply_imp_eps, show (.c : LericoneSeq) = Lrn.eps.snocC from rfl,
    LericoneSubst.apply_cTransform_snocC, LericoneSubst.apply_cTransform_snocC,
    Lrn.cTransform_eps] at h₂
  exact isClosedModusPonens_classicalLogic h₁ h₂

/-- `clvLogic α` is closed under adjunction. -/
theorem isClosedAdjunction_clvLogic : IsClosedAdjunction (clvLogic α) := by
  rw [isClosedAdjunction_iff]; intro A B hA hB
  rw [mem_clvLogic_iff, isClassicallyLericoneValid_iff_eval] at hA hB ⊢
  intro f; simp [hA f, hB f]

/-- `clvLogic α` is a proto-relevant logic. -/
theorem isProtoRelevantLogic_clvLogic : IsProtoRelevantLogic (clvLogic α) :=
  ⟨isPlainSubstClosed_clvLogic, hasVariableSharing_clvLogic⟩

/-- `clvLogic α` is a relevant logic. -/
theorem isRelevantLogic_clvLogic : IsRelevantLogic (clvLogic α) :=
  ⟨isProtoRelevantLogic_clvLogic, isClosedModusPonens_clvLogic, isClosedAdjunction_clvLogic⟩

/-- Lericone variable-sharing property requiring every valid conditional $A \to B \in L$ to share
an atom at matching lericone sequence $\overline{x}c$. -/
def HasLericoneVariableSharing (L : Set (RelevantFormula α)) : Prop :=
  ∀ ⦃A B : RelevantFormula α⦄, RelevantFormula.imp A B ∈ L →
    ∃ (p : α) (x : Lrn) (occA : SubformulaOcc A (.var p)) (occB : SubformulaOcc B (.var p)),
      lrcn (SubformulaOcc.impLeft (φ₂ := B) occA) = x.snocC ∧
      lrcn (SubformulaOcc.impRight (φ₁ := A) occB) = x.snocC

lemma hasLericoneVariableSharing_def (L : Set (RelevantFormula α)) :
    HasLericoneVariableSharing L =
      ∀ ⦃A B : RelevantFormula α⦄, RelevantFormula.imp A B ∈ L →
        ∃ (p : α) (x : Lrn) (occA : SubformulaOcc A (.var p)) (occB : SubformulaOcc B (.var p)),
          lrcn (SubformulaOcc.impLeft (φ₂ := B) occA) = x.snocC ∧
          lrcn (SubformulaOcc.impRight (φ₁ := A) occB) = x.snocC := rfl

@[simp, grind =] theorem hasLericoneVariableSharing_iff {L : Set (RelevantFormula α)} :
    HasLericoneVariableSharing L ↔
      ∀ ⦃A B : RelevantFormula α⦄, RelevantFormula.imp A B ∈ L →
        ∃ (p : α) (x : Lrn) (occA : SubformulaOcc A (.var p)) (occB : SubformulaOcc B (.var p)),
          lrcn (SubformulaOcc.impLeft (φ₂ := B) occA) = x.snocC ∧
          lrcn (SubformulaOcc.impRight (φ₁ := A) occB) = x.snocC := Iff.rfl

/-- Lericone variable sharing implies ordinary Belnap variable sharing. -/
theorem HasLericoneVariableSharing.hasVariableSharing {L : Set (RelevantFormula α)}
    (h : HasLericoneVariableSharing L) : HasVariableSharing L :=
  hasVariableSharing_iff.mpr fun _ _ himp ↦
    let ⟨p, _, occA, occB, _, _⟩ := h himp
    ⟨p, occA.mem_varSet, occB.mem_varSet⟩

/-- Lericone-relevant logic predicate combining plain substitution closure, lericone variable
sharing, modus ponens closure, and adjunction closure. -/
def IsLericoneRelevantLogic (L : Set (RelevantFormula α)) : Prop :=
  IsPlainSubstClosed L ∧ HasLericoneVariableSharing L ∧
    IsClosedModusPonens L ∧ IsClosedAdjunction L

lemma isLericoneRelevantLogic_def (L : Set (RelevantFormula α)) :
    IsLericoneRelevantLogic L =
      (IsPlainSubstClosed L ∧ HasLericoneVariableSharing L ∧
        IsClosedModusPonens L ∧ IsClosedAdjunction L) := rfl

@[simp, grind =] theorem isLericoneRelevantLogic_iff {L : Set (RelevantFormula α)} :
    IsLericoneRelevantLogic L ↔
      IsPlainSubstClosed L ∧ HasLericoneVariableSharing L ∧
        IsClosedModusPonens L ∧ IsClosedAdjunction L := Iff.rfl

theorem IsLericoneRelevantLogic.isRelevantLogic {L : Set (RelevantFormula α)}
    (h : IsLericoneRelevantLogic L) : IsRelevantLogic L :=
  ⟨⟨h.1, h.2.1.hasVariableSharing⟩, h.2.2.1, h.2.2.2⟩

/-- Relevant lericone-hyperformal logic predicate combining full lericone substitution closure,
Belnap variable sharing, modus ponens closure, and adjunction closure. -/
def IsRelevantLericoneHyperformalLogic (L : Set (RelevantFormula α)) : Prop :=
  IsLericoneSubstClosed L ∧ HasVariableSharing L ∧
    IsClosedModusPonens L ∧ IsClosedAdjunction L

lemma isRelevantLericoneHyperformalLogic_def (L : Set (RelevantFormula α)) :
    IsRelevantLericoneHyperformalLogic L =
      (IsLericoneSubstClosed L ∧ HasVariableSharing L ∧
        IsClosedModusPonens L ∧ IsClosedAdjunction L) := rfl

@[simp, grind =] theorem isRelevantLericoneHyperformalLogic_iff {L : Set (RelevantFormula α)} :
    IsRelevantLericoneHyperformalLogic L ↔
      IsLericoneSubstClosed L ∧ HasVariableSharing L ∧
        IsClosedModusPonens L ∧ IsClosedAdjunction L := Iff.rfl

theorem IsRelevantLericoneHyperformalLogic.isRelevantLogic {L : Set (RelevantFormula α)}
    (h : IsRelevantLericoneHyperformalLogic L) : IsRelevantLogic L :=
  ⟨⟨h.1.isPlainSubstClosed, h.2.1⟩, h.2.2.1, h.2.2.2⟩

/-- Every relevant lericone-hyperformal sublogic of `classicalLogic α` is a lericone-relevant
logic. -/
theorem isLericoneRelevantLogic_of_hyperformal_sublogic_classicalLogic
    {L : Set (RelevantFormula α)} (hL : IsRelevantLericoneHyperformalLogic L)
    (hsub : L ⊆ classicalLogic α) : IsLericoneRelevantLogic L := by
  have hclv : L ⊆ clvLogic α := by
    rw [← lrcnClosure_classicalLogic_eq_clvLogic]
    exact subset_lrcnClosure_of_isLericoneSubstClosed hsub hL.1
  exact ⟨hL.1.isPlainSubstClosed, fun _ _ himp ↦ exists_shared_lrn_of_imp_mem_clvLogic (hclv himp),
    hL.2.2.1, hL.2.2.2⟩

/-- `clvLogic α` is a lericone-relevant logic. -/
theorem isLericoneRelevantLogic_clvLogic : IsLericoneRelevantLogic (clvLogic α) :=
  isLericoneRelevantLogic_of_hyperformal_sublogic_classicalLogic
    ⟨isLericoneSubstClosed_clvLogic, hasVariableSharing_clvLogic,
      isClosedModusPonens_clvLogic, isClosedAdjunction_clvLogic⟩
    clvLogic_subset_classicalLogic

/-- `bmLogic α` is a lericone-relevant logic. -/
theorem isLericoneRelevantLogic_bmLogic : IsLericoneRelevantLogic (bmLogic α) :=
  ⟨isPlainSubstClosed_bmLogic, fun _ _ h ↦ bmProvable_exists_shared_lrn_of_imp h,
    isClosedModusPonens_bmLogic, isClosedAdjunction_bmLogic⟩

end RelevantAndVariableSharing

end Papers.arxiv_2409_08942
