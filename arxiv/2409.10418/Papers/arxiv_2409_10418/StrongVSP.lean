module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Shay Allen Logan, Blane Worley,
   "Hyperformalism for Bunched Natural Deduction Systems", arXiv:2409.10418,
   https://arxiv.org/abs/2409.10418, DOI: https://doi.org/10.1007/s10992-025-09802-w. Original
   paper copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Logic.NonClassical.DeMorganMonoid
public import Papers.arxiv_2409_10418.Logics

/-!
# Variable Sharing, Depth-Sharing, and Strong Variable Sharing for Relevant Logics

Matrix-evaluation proofs of Belnap's variable-sharing theorem for $\mathbf{hR}$ (via Belnap's
eight-element De Morgan monoid $M_0$) and Brady's depth-sharing theorem for $\mathbf{hDR}$ (via
Brady's $\mathbb{Z}$-graded depth matrix over $M_0$), together with the characteristic-formula map
$\mathsf{cf}$, the fusion-eliminating translation $\tau : \mathcal{L} \to \mathcal{L}^-$, the
embedding of bunched natural deduction $\mathbf{R}$ into $\mathbf{hR}$, and the resulting strong
variable-sharing property for $\mathbf{R}$.

## Main declarations

* `Papers.arxiv_2409_10418.FormulaMinus.evalM0`, `Papers.arxiv_2409_10418.HR.one_le_evalM0`,
  `Papers.arxiv_2409_10418.FormulaMinus.evalM0_mem_subalgZero`,
  `Papers.arxiv_2409_10418.FormulaMinus.evalM0_mem_subalgOne`,
  `Papers.arxiv_2409_10418.belnap_sharesVar_of_hr_imp`: algebraic evaluation of $\mathcal{L}^-$ in
  `BelnapM0`, soundness of $\mathbf{hR}$, subalgebra preservation on `subalgZero` and `subalgOne`,
  and Belnap's variable-sharing property for $\mathbf{hR}$.
* `Papers.arxiv_2409_10418.FormulaMinus.evalBrady`,
  `Papers.arxiv_2409_10418.HDR.isDesignated_evalBrady`,
  `Papers.arxiv_2409_10418.FormulaMinus.seq_evalBrady_mem_subalgZero`,
  `Papers.arxiv_2409_10418.FormulaMinus.seq_evalBrady_mem_subalgOne`,
  `Papers.arxiv_2409_10418.brady_depthSharesVar_of_hdr_imp`: depth-graded matrix evaluation in
  `BradyDepthMatrix BelnapM0`, soundness of $\mathbf{hDR}$, depth-indexed subalgebra preservation,
  and Brady's depth-sharing property for $\mathbf{hDR}$.
* `Papers.arxiv_2409_10418.Bunch.cf`, `Papers.arxiv_2409_10418.bProves_cf`,
  `Papers.arxiv_2409_10418.rProves_cf`, `Papers.arxiv_2409_10418.bProves_fill_cf`,
  `Papers.arxiv_2409_10418.rProves_fill_cf`: Read's characteristic formula of a bunch and
  natural-deduction replacement properties in $\mathbf{B}$ and $\mathbf{R}$.
* `Papers.arxiv_2409_10418.Formula.tau`, `Papers.arxiv_2409_10418.Bunch.tau`,
  `Papers.arxiv_2409_10418.rProves_tau_formula`,
  `Papers.arxiv_2409_10418.rProves_to_tau_formula`,
  `Papers.arxiv_2409_10418.rProves_bunch_to_tau`,
  `Papers.arxiv_2409_10418.rProves_fill_tau`: translation $\tau$ from $\mathcal{L}$ and
  $\mathcal{B}$ into $\mathcal{L}^-$ and provable equivalence with original formulas and bunches in
  $\mathbf{R}$.
* `Papers.arxiv_2409_10418.hr_tau_fill_imp`,
  `Papers.arxiv_2409_10418.hr_tau_fill_atomic_imp`,
  `Papers.arxiv_2409_10418.hr_tau_imp_of_rProves`,
  `Papers.arxiv_2409_10418.sharesVar_of_rProves`: monotonicity of $\tau$ across one-hole bunch
  contexts in $\mathbf{hR}$, translation of $\mathbf{R}$-provable consecutions into
  $\mathbf{hR}$, and the strong variable-sharing property for $\mathbf{R}$.

## Source correspondence

* `main4.tex`, Section 2 (`lines 310–325`):
  `\label{th:belnap}` (`FormulaMinus.evalM0`, `HR.one_le_evalM0`,
  `FormulaMinus.evalM0_mem_subalgZero`, `FormulaMinus.evalM0_mem_subalgOne`,
  `belnap_sharesVar_of_hr_imp`), Brady's depth-sharing theorem (`FormulaMinus.evalBrady`,
  `HDR.isDesignated_evalBrady`, `FormulaMinus.seq_evalBrady_mem_subalgZero`,
  `FormulaMinus.seq_evalBrady_mem_subalgOne`, `brady_depthSharesVar_of_hdr_imp`), and
  `\label{th:strongervsp}` (`sharesVar_of_rProves`).
* `main4.tex`, Appendix A (`lines 803–960`):
  characteristic formula (`lines 805–816`: `Bunch.cf`, `Bunch.occursVar_cf`, `bProves_cf`,
  `rProves_cf`, `bProves_fill_cf`, `rProves_fill_cf`), translation $\tau$ (`lines 818–858`:
  `Formula.tau`, `Bunch.tau`, `Formula.occursVar_tau`, `Bunch.occursVar_tau`,
  `rProves_tau_formula`, `rProves_to_tau_formula`), `\label{lem:translationsobeynl}`
  (`rProves_bunch_to_tau`, `rProves_fill_tau`), `\label{substitution}` (`hr_tau_fill_imp`,
  `hr_tau_fill_atomic_imp`), `\label{lem:r_to_hr}` (`hr_tau_imp_of_rProves`), and
  `\label{th:strongervsp}` (`sharesVar_of_rProves`).

## Formalization notes

In Appendix A, line 907 of `main4.tex`, the final display of the semicolon case writes
$Y(\mathsf{cf}(X_1 ; X_2)) \vdash_{\mathbf{R}} C$ as an obvious clerical slip for
$Y(\tau(X_1 ; X_2)) \vdash_{\mathbf{R}} C$, matching Lemma `\label{lem:translationsobeynl}`
(line 864) proved in `rProves_fill_tau`.
-/

@[expose] public section

namespace Papers.arxiv_2409_10418

/-! ### Belnap's Matrix $M_0$ Evaluation and Variable Sharing for $\mathbf{hR}$ -/

namespace FormulaMinus

/-- Algebraic evaluation of a fusion-free formula $A \in \mathcal{L}^-$ in Belnap's eight-element
De Morgan monoid `BelnapM0` under an atomic valuation `v`. -/
def evalM0 (v : Atom → BelnapM0) : FormulaMinus → BelnapM0
  | .atom p => v p
  | .neg A => DeMorganMonoid.dneg (A.evalM0 v)
  | .conj A B => A.evalM0 v ⊓ B.evalM0 v
  | .disj A B => A.evalM0 v ⊔ B.evalM0 v
  | .imp A B => A.evalM0 v ⇨ B.evalM0 v

theorem evalM0_def (v : Atom → BelnapM0) (A : FormulaMinus) :
    A.evalM0 v = match A with
      | .atom p => v p
      | .neg B => DeMorganMonoid.dneg (B.evalM0 v)
      | .conj B C => B.evalM0 v ⊓ C.evalM0 v
      | .disj B C => B.evalM0 v ⊔ C.evalM0 v
      | .imp B C => B.evalM0 v ⇨ C.evalM0 v := by cases A <;> rfl

section
variable (v : Atom → BelnapM0) (p : Atom) (A B : FormulaMinus)
@[simp, grind =] theorem evalM0_atom : (atom p).evalM0 v = v p := rfl
@[simp, grind =] theorem evalM0_neg : (neg A).evalM0 v = DeMorganMonoid.dneg (A.evalM0 v) := rfl
@[simp, grind =] theorem evalM0_conj : (conj A B).evalM0 v = A.evalM0 v ⊓ B.evalM0 v := rfl
@[simp, grind =] theorem evalM0_disj : (disj A B).evalM0 v = A.evalM0 v ⊔ B.evalM0 v := rfl
@[simp, grind =] theorem evalM0_imp : (imp A B).evalM0 v = A.evalM0 v ⇨ B.evalM0 v := rfl
end

/-- If every atom occurring in `A` evaluates inside Belnap's two-element subalgebra
`BelnapM0.subalgZero = {-0, +0}`, then `A.evalM0 v` lies in `BelnapM0.subalgZero`. -/
theorem evalM0_mem_subalgZero {A : FormulaMinus} {v : Atom → BelnapM0}
    (hv : ∀ p : Atom, A.OccursVar p → v p ∈ BelnapM0.subalgZero) :
    A.evalM0 v ∈ BelnapM0.subalgZero := by
  induction A with
  | atom q => exact hv q ((occursVar_atom q q).mpr rfl)
  | neg A ih =>
    exact BelnapM0.dneg_mem_subalgZero (ih fun p hp ↦ hv p ((occursVar_neg p A).mpr hp))
  | conj A B ihA ihB =>
    exact BelnapM0.inf_mem_subalgZero
      (ihA fun p hp ↦ hv p ((occursVar_conj p A B).mpr (Or.inl hp)))
      (ihB fun p hp ↦ hv p ((occursVar_conj p A B).mpr (Or.inr hp)))
  | disj A B ihA ihB =>
    exact BelnapM0.sup_mem_subalgZero
      (ihA fun p hp ↦ hv p ((occursVar_disj p A B).mpr (Or.inl hp)))
      (ihB fun p hp ↦ hv p ((occursVar_disj p A B).mpr (Or.inr hp)))
  | imp A B ihA ihB =>
    exact BelnapM0.himp_mem_subalgZero
      (ihA fun p hp ↦ hv p ((occursVar_imp p A B).mpr (Or.inl hp)))
      (ihB fun p hp ↦ hv p ((occursVar_imp p A B).mpr (Or.inr hp)))

/-- If every atom occurring in `B` evaluates inside Belnap's two-element subalgebra
`BelnapM0.subalgOne = {-1, +1}`, then `B.evalM0 v` lies in `BelnapM0.subalgOne`. -/
theorem evalM0_mem_subalgOne {B : FormulaMinus} {v : Atom → BelnapM0}
    (hv : ∀ p : Atom, B.OccursVar p → v p ∈ BelnapM0.subalgOne) :
    B.evalM0 v ∈ BelnapM0.subalgOne := by
  induction B with
  | atom q => exact hv q ((occursVar_atom q q).mpr rfl)
  | neg A ih =>
    exact BelnapM0.dneg_mem_subalgOne (ih fun p hp ↦ hv p ((occursVar_neg p A).mpr hp))
  | conj A B ihA ihB =>
    exact BelnapM0.inf_mem_subalgOne
      (ihA fun p hp ↦ hv p ((occursVar_conj p A B).mpr (Or.inl hp)))
      (ihB fun p hp ↦ hv p ((occursVar_conj p A B).mpr (Or.inr hp)))
  | disj A B ihA ihB =>
    exact BelnapM0.sup_mem_subalgOne
      (ihA fun p hp ↦ hv p ((occursVar_disj p A B).mpr (Or.inl hp)))
      (ihB fun p hp ↦ hv p ((occursVar_disj p A B).mpr (Or.inr hp)))
  | imp A B ihA ihB =>
    exact BelnapM0.himp_mem_subalgOne
      (ihA fun p hp ↦ hv p ((occursVar_imp p A B).mpr (Or.inl hp)))
      (ihB fun p hp ↦ hv p ((occursVar_imp p A B).mpr (Or.inr hp)))

end FormulaMinus

/-- Soundness of the basic relevant Hilbert calculus $\mathbf{hB}$ in `BelnapM0`. -/
theorem HB.one_le_evalM0 {A : FormulaMinus} (h : HB A) (v : Atom → BelnapM0) :
    (1 : BelnapM0) ≤ A.evalM0 v := by
  induction h with
  | a1 B => exact DeMorganMonoid.one_le_himp_self _
  | a2 B C => exact DeMorganMonoid.one_le_inf_himp_left _ _
  | a3 B C => exact DeMorganMonoid.one_le_inf_himp_right _ _
  | a4 B C D => exact DeMorganMonoid.one_le_inf_himp_himp_inf _ _ _
  | a5 B C => exact DeMorganMonoid.one_le_himp_sup_left _ _
  | a6 B C => exact DeMorganMonoid.one_le_himp_sup_right _ _
  | a7 B C D => exact DeMorganMonoid.one_le_inf_himp_sup_himp _ _ _
  | a8 B C D => exact DeMorganMonoid.one_le_inf_sup_distrib _ _ _
  | a9 B => exact DeMorganMonoid.one_le_dneg_dneg_himp _
  | r1 _ _ ih₁ ih₂ => exact DeMorganMonoid.one_le_inf ih₁ ih₂
  | r2 _ _ ih₁ ih₂ => exact DeMorganMonoid.modus_ponens ih₁ ih₂
  | r3 _ ih => exact DeMorganMonoid.contrapos_rule ih
  | r4 _ _ ih₁ ih₂ => exact DeMorganMonoid.affixing_rule ih₁ ih₂

/-- Soundness of $\mathbf{hDR}^-$ in `BelnapM0`. -/
theorem HDRMinus.one_le_evalM0 {A : FormulaMinus} (h : HDRMinus A) (v : Atom → BelnapM0) :
    (1 : BelnapM0) ≤ A.evalM0 v := by
  induction h with
  | ofHB hB => exact hB.one_le_evalM0 v
  | axContrapose B C => exact DeMorganMonoid.one_le_contrapos _ _
  | r1 _ _ ih₁ ih₂ => exact DeMorganMonoid.one_le_inf ih₁ ih₂
  | r2 _ _ ih₁ ih₂ => exact DeMorganMonoid.modus_ponens ih₁ ih₂
  | r3 _ ih => exact DeMorganMonoid.contrapos_rule ih
  | r4 _ _ ih₁ ih₂ => exact DeMorganMonoid.affixing_rule ih₁ ih₂
  | r5 _ ih => exact DeMorganMonoid.dneg_himp_dneg_rule ih

/-- Soundness of $\mathbf{hDR}$ in `BelnapM0`. -/
theorem HDR.one_le_evalM0 {A : FormulaMinus} (h : HDR A) (v : Atom → BelnapM0) :
    (1 : BelnapM0) ≤ A.evalM0 v := by
  induction h with
  | ofHDRMinus hDR => exact hDR.one_le_evalM0 v
  | axConjTrans B C D => exact DeMorganMonoid.one_le_conjunctive_syllogism _ _ _
  | axExcludedMiddle B => exact DeMorganMonoid.one_le_sup_dneg _
  | r1 _ _ ih₁ ih₂ => exact DeMorganMonoid.one_le_inf ih₁ ih₂
  | r2 _ _ ih₁ ih₂ => exact DeMorganMonoid.modus_ponens ih₁ ih₂
  | r3 _ ih => exact DeMorganMonoid.contrapos_rule ih
  | r4 _ _ ih₁ ih₂ => exact DeMorganMonoid.affixing_rule ih₁ ih₂
  | r5 _ ih => exact DeMorganMonoid.dneg_himp_dneg_rule ih
  | r8 _ _ ih₁ ih₂ => exact DeMorganMonoid.disj_modus_ponens BelnapM0.one_le_sup_iff ih₁ ih₂
  | r9 _ ih => exact DeMorganMonoid.disj_dneg_himp_dneg BelnapM0.one_le_sup_iff ih
  | r10 _ _ ih₁ ih₂ => exact DeMorganMonoid.disj_affixing BelnapM0.one_le_sup_iff ih₁ ih₂

/-- Soundness of the relevant Hilbert system $\mathbf{hR}$ in Belnap's eight-element matrix
`BelnapM0`: every $\mathbf{hR}$-theorem evaluates into the prime designated cone `{x | 1 ≤ x}`. -/
theorem HR.one_le_evalM0 {A : FormulaMinus} (h : HR A) (v : Atom → BelnapM0) :
    (1 : BelnapM0) ≤ A.evalM0 v := by
  induction h with
  | ofHDR hDR => exact hDR.one_le_evalM0 v
  | a11 B C D => exact DeMorganMonoid.one_le_suffixing _ _ _
  | a12 B C D => exact DeMorganMonoid.one_le_prefixing _ _ _
  | a13 B C => exact DeMorganMonoid.one_le_contraction _ _
  | a14 B C => exact DeMorganMonoid.one_le_assertion _ _
  | r1 _ _ ih₁ ih₂ => exact DeMorganMonoid.one_le_inf ih₁ ih₂
  | r2 _ _ ih₁ ih₂ => exact DeMorganMonoid.modus_ponens ih₁ ih₂
  | r3 _ ih => exact DeMorganMonoid.contrapos_rule ih
  | r4 _ _ ih₁ ih₂ => exact DeMorganMonoid.affixing_rule ih₁ ih₂
  | r5 _ ih => exact DeMorganMonoid.dneg_himp_dneg_rule ih
  | r8 _ _ ih₁ ih₂ => exact DeMorganMonoid.disj_modus_ponens BelnapM0.one_le_sup_iff ih₁ ih₂
  | r9 _ ih => exact DeMorganMonoid.disj_dneg_himp_dneg BelnapM0.one_le_sup_iff ih
  | r10 _ _ ih₁ ih₂ => exact DeMorganMonoid.disj_affixing BelnapM0.one_le_sup_iff ih₁ ih₂

/-- Belnap's variable-sharing property for $\mathbf{hR}$: if $A \to B$ is provable in
$\mathbf{hR}$, then $A$ and $B$ share a propositional variable. -/
theorem belnap_sharesVar_of_hr_imp {A B : FormulaMinus} (h : HR (.imp A B)) :
    A.SharesVar B := by
  classical
  by_contra hNotShare
  let v : Atom → BelnapM0 := fun p ↦
    if A.OccursVar p then BelnapM0.posZero else BelnapM0.posOne
  have hA : A.evalM0 v ∈ BelnapM0.subalgZero :=
    FormulaMinus.evalM0_mem_subalgZero fun p hp ↦ by
      dsimp only [v]
      rw [ite_eq_left hp]
      exact BelnapM0.posZero_mem_subalgZero
  have hB : B.evalM0 v ∈ BelnapM0.subalgOne :=
    FormulaMinus.evalM0_mem_subalgOne fun p hp ↦ by
      have hpA : ¬ A.OccursVar p := fun hAp ↦
        hNotShare ((FormulaMinus.sharesVar_def A B).mpr ⟨p, hAp, hp⟩)
      dsimp only [v]
      rw [ite_eq_right hpA]
      exact BelnapM0.posOne_mem_subalgOne
  exact BelnapM0.not_one_le_himp_of_mem_subalgZero_of_mem_subalgOne hA hB (h.one_le_evalM0 v)

/-! ### Brady's Depth Matrix Evaluation and Depth-Sharing for $\mathbf{hDR}$ -/

namespace FormulaMinus

/-- Evaluation of a fusion-free formula $A \in \mathcal{L}^-$ in Brady's $\mathbb{Z}$-graded depth
matrix `BradyDepthMatrix BelnapM0` under an atomic valuation `v`. -/
noncomputable def evalBrady (v : Atom → BradyDepthMatrix BelnapM0) :
    FormulaMinus → BradyDepthMatrix BelnapM0
  | .atom p => v p
  | .neg A => BradyDepthMatrix.neg (A.evalBrady v)
  | .conj A B => BradyDepthMatrix.conj (A.evalBrady v) (B.evalBrady v)
  | .disj A B => BradyDepthMatrix.disj (A.evalBrady v) (B.evalBrady v)
  | .imp A B => BradyDepthMatrix.imp (A.evalBrady v) (B.evalBrady v)

theorem evalBrady_def (v : Atom → BradyDepthMatrix BelnapM0) (A : FormulaMinus) :
    A.evalBrady v = match A with
      | .atom p => v p
      | .neg B => BradyDepthMatrix.neg (B.evalBrady v)
      | .conj B C => BradyDepthMatrix.conj (B.evalBrady v) (C.evalBrady v)
      | .disj B C => BradyDepthMatrix.disj (B.evalBrady v) (C.evalBrady v)
      | .imp B C => BradyDepthMatrix.imp (B.evalBrady v) (C.evalBrady v) := by cases A <;> rfl

section
variable (v : Atom → BradyDepthMatrix BelnapM0) (p : Atom) (A B : FormulaMinus)
@[simp, grind =] theorem evalBrady_atom : (atom p).evalBrady v = v p := rfl
@[simp, grind =] theorem evalBrady_neg :
    (neg A).evalBrady v = BradyDepthMatrix.neg (A.evalBrady v) := rfl
@[simp, grind =] theorem evalBrady_conj :
    (conj A B).evalBrady v = BradyDepthMatrix.conj (A.evalBrady v) (B.evalBrady v) := rfl
@[simp, grind =] theorem evalBrady_disj :
    (disj A B).evalBrady v = BradyDepthMatrix.disj (A.evalBrady v) (B.evalBrady v) := rfl
@[simp, grind =] theorem evalBrady_imp :
    (imp A B).evalBrady v = BradyDepthMatrix.imp (A.evalBrady v) (B.evalBrady v) := rfl
end

private lemma occursAtDepth_atom_self (p : Atom) :
    FormulaMinus.OccursAtDepth (.atom p) 0 (.atom p) :=
  (occursAtDepth_iff (.atom p) 0 (.atom p)).mpr (.root _)

private lemma occursAtDepth_neg_step {C A : FormulaMinus} {c : ℤ}
    (h : FormulaMinus.OccursAtDepth C c A) : FormulaMinus.OccursAtDepth C c (.neg A) := by
  rw [occursAtDepth_iff] at h ⊢
  rw [toFormula_neg]
  simpa using h.trans (Papers.arxiv_2409_10418.OccursAtDepth.neg (.root _))

private lemma occursAtDepth_conj_left {C A B : FormulaMinus} {c : ℤ}
    (h : FormulaMinus.OccursAtDepth C c A) : FormulaMinus.OccursAtDepth C c (.conj A B) := by
  rw [occursAtDepth_iff] at h ⊢
  rw [toFormula_conj]
  simpa using h.trans (Papers.arxiv_2409_10418.OccursAtDepth.conjLeft (.root _))

private lemma occursAtDepth_conj_right {C A B : FormulaMinus} {c : ℤ}
    (h : FormulaMinus.OccursAtDepth C c B) : FormulaMinus.OccursAtDepth C c (.conj A B) := by
  rw [occursAtDepth_iff] at h ⊢
  rw [toFormula_conj]
  simpa using h.trans (Papers.arxiv_2409_10418.OccursAtDepth.conjRight (.root _))

private lemma occursAtDepth_disj_left {C A B : FormulaMinus} {c : ℤ}
    (h : FormulaMinus.OccursAtDepth C c A) : FormulaMinus.OccursAtDepth C c (.disj A B) := by
  rw [occursAtDepth_iff] at h ⊢
  rw [toFormula_disj]
  simpa using h.trans (Papers.arxiv_2409_10418.OccursAtDepth.disjLeft (.root _))

private lemma occursAtDepth_disj_right {C A B : FormulaMinus} {c : ℤ}
    (h : FormulaMinus.OccursAtDepth C c B) : FormulaMinus.OccursAtDepth C c (.disj A B) := by
  rw [occursAtDepth_iff] at h ⊢
  rw [toFormula_disj]
  simpa using h.trans (Papers.arxiv_2409_10418.OccursAtDepth.disjRight (.root _))

private lemma occursAtDepth_imp_left {C A B : FormulaMinus} {c : ℤ}
    (h : FormulaMinus.OccursAtDepth C c A) : FormulaMinus.OccursAtDepth C (c + 1) (.imp A B) := by
  rw [occursAtDepth_iff] at h ⊢
  rw [toFormula_imp]
  have h' := h.trans (Papers.arxiv_2409_10418.OccursAtDepth.impLeft
    (.root (.atomic (.imp A.toFormula B.toFormula))))
  rwa [show (0 : ℤ) + 1 + c = c + 1 by omega] at h'

private lemma occursAtDepth_imp_right {C A B : FormulaMinus} {c : ℤ}
    (h : FormulaMinus.OccursAtDepth C c B) : FormulaMinus.OccursAtDepth C (c + 1) (.imp A B) := by
  rw [occursAtDepth_iff] at h ⊢
  rw [toFormula_imp]
  have h' := h.trans (Papers.arxiv_2409_10418.OccursAtDepth.impRight
    (.root (.atomic (.imp A.toFormula B.toFormula))))
  rwa [show (0 : ℤ) + 1 + c = c + 1 by omega] at h'

/-- Depth-indexed subalgebra preservation for `BelnapM0.subalgZero`: if every atom `p` occurring at
depth `c` in `F` has `(v p).seq (n + c) ∈ BelnapM0.subalgZero`, then `(F.evalBrady v).seq n` lies
in `BelnapM0.subalgZero`. -/
theorem seq_evalBrady_mem_subalgZero {F : FormulaMinus} {v : Atom → BradyDepthMatrix BelnapM0}
    (n : ℤ)
    (hv : ∀ (p : Atom) (c : ℤ),
      FormulaMinus.OccursAtDepth (.atom p) c F → (v p).seq (n + c) ∈ BelnapM0.subalgZero) :
    (F.evalBrady v).seq n ∈ BelnapM0.subalgZero := by
  induction F generalizing n with
  | atom q => simpa using hv q 0 (occursAtDepth_atom_self q)
  | neg A ih =>
    rw [evalBrady_neg, BradyDepthMatrix.seq_neg]
    exact BelnapM0.dneg_mem_subalgZero (ih n fun p c hp ↦ hv p c (occursAtDepth_neg_step hp))
  | conj A B ihA ihB =>
    rw [evalBrady_conj, BradyDepthMatrix.seq_conj]
    exact BelnapM0.inf_mem_subalgZero
      (ihA n fun p c hp ↦ hv p c (occursAtDepth_conj_left hp))
      (ihB n fun p c hp ↦ hv p c (occursAtDepth_conj_right hp))
  | disj A B ihA ihB =>
    rw [evalBrady_disj, BradyDepthMatrix.seq_disj]
    exact BelnapM0.sup_mem_subalgZero
      (ihA n fun p c hp ↦ hv p c (occursAtDepth_disj_left hp))
      (ihB n fun p c hp ↦ hv p c (occursAtDepth_disj_right hp))
  | imp A B ihA ihB =>
    rw [evalBrady_imp, BradyDepthMatrix.seq_imp]
    refine BelnapM0.himp_mem_subalgZero (ihA (n + 1) fun p c hp ↦ ?_)
      (ihB (n + 1) fun p c hp ↦ ?_)
    · rw [show n + 1 + c = n + (c + 1) by omega]
      exact hv p (c + 1) (occursAtDepth_imp_left hp)
    · rw [show n + 1 + c = n + (c + 1) by omega]
      exact hv p (c + 1) (occursAtDepth_imp_right hp)

/-- Depth-indexed subalgebra preservation for `BelnapM0.subalgOne`: if every atom `p` occurring at
depth `c` in `F` has `(v p).seq (n + c) ∈ BelnapM0.subalgOne`, then `(F.evalBrady v).seq n` lies in
`BelnapM0.subalgOne`. -/
theorem seq_evalBrady_mem_subalgOne {F : FormulaMinus} {v : Atom → BradyDepthMatrix BelnapM0}
    (n : ℤ)
    (hv : ∀ (p : Atom) (c : ℤ),
      FormulaMinus.OccursAtDepth (.atom p) c F → (v p).seq (n + c) ∈ BelnapM0.subalgOne) :
    (F.evalBrady v).seq n ∈ BelnapM0.subalgOne := by
  induction F generalizing n with
  | atom q => simpa using hv q 0 (occursAtDepth_atom_self q)
  | neg A ih =>
    rw [evalBrady_neg, BradyDepthMatrix.seq_neg]
    exact BelnapM0.dneg_mem_subalgOne (ih n fun p c hp ↦ hv p c (occursAtDepth_neg_step hp))
  | conj A B ihA ihB =>
    rw [evalBrady_conj, BradyDepthMatrix.seq_conj]
    exact BelnapM0.inf_mem_subalgOne
      (ihA n fun p c hp ↦ hv p c (occursAtDepth_conj_left hp))
      (ihB n fun p c hp ↦ hv p c (occursAtDepth_conj_right hp))
  | disj A B ihA ihB =>
    rw [evalBrady_disj, BradyDepthMatrix.seq_disj]
    exact BelnapM0.sup_mem_subalgOne
      (ihA n fun p c hp ↦ hv p c (occursAtDepth_disj_left hp))
      (ihB n fun p c hp ↦ hv p c (occursAtDepth_disj_right hp))
  | imp A B ihA ihB =>
    rw [evalBrady_imp, BradyDepthMatrix.seq_imp]
    refine BelnapM0.himp_mem_subalgOne (ihA (n + 1) fun p c hp ↦ ?_)
      (ihB (n + 1) fun p c hp ↦ ?_)
    · rw [show n + 1 + c = n + (c + 1) by omega]
      exact hv p (c + 1) (occursAtDepth_imp_left hp)
    · rw [show n + 1 + c = n + (c + 1) by omega]
      exact hv p (c + 1) (occursAtDepth_imp_right hp)

end FormulaMinus

/-- Soundness of $\mathbf{hB}$ in `BradyDepthMatrix BelnapM0`. -/
theorem HB.isDesignated_evalBrady {A : FormulaMinus} (h : HB A)
    (v : Atom → BradyDepthMatrix BelnapM0) : (A.evalBrady v).IsDesignated := by
  induction h with
  | a1 B => exact BradyDepthMatrix.isDesignated_imp_self _
  | a2 B C => exact BradyDepthMatrix.isDesignated_conj_imp_left _ _
  | a3 B C => exact BradyDepthMatrix.isDesignated_conj_imp_right _ _
  | a4 B C D => exact BradyDepthMatrix.isDesignated_conj_imp_imp_conj _ _ _
  | a5 B C => exact BradyDepthMatrix.isDesignated_imp_disj_left _ _
  | a6 B C => exact BradyDepthMatrix.isDesignated_imp_disj_right _ _
  | a7 B C D => exact BradyDepthMatrix.isDesignated_conj_imp_disj_imp _ _ _
  | a8 B C D => exact BradyDepthMatrix.isDesignated_distrib _ _ _
  | a9 B => exact BradyDepthMatrix.isDesignated_neg_neg_imp _
  | r1 _ _ ih₁ ih₂ => exact BradyDepthMatrix.adjunction ih₁ ih₂
  | r2 _ _ ih₁ ih₂ => exact BradyDepthMatrix.modus_ponens ih₁ ih₂
  | r3 _ ih => exact BradyDepthMatrix.contrapos_rule ih
  | r4 _ _ ih₁ ih₂ => exact BradyDepthMatrix.affixing_rule ih₁ ih₂

/-- Soundness of $\mathbf{hDR}^-$ in `BradyDepthMatrix BelnapM0`. -/
theorem HDRMinus.isDesignated_evalBrady {A : FormulaMinus} (h : HDRMinus A)
    (v : Atom → BradyDepthMatrix BelnapM0) : (A.evalBrady v).IsDesignated := by
  induction h with
  | ofHB hB => exact hB.isDesignated_evalBrady v
  | axContrapose B C => exact BradyDepthMatrix.isDesignated_contrapos _ _
  | r1 _ _ ih₁ ih₂ => exact BradyDepthMatrix.adjunction ih₁ ih₂
  | r2 _ _ ih₁ ih₂ => exact BradyDepthMatrix.modus_ponens ih₁ ih₂
  | r3 _ ih => exact BradyDepthMatrix.contrapos_rule ih
  | r4 _ _ ih₁ ih₂ => exact BradyDepthMatrix.affixing_rule ih₁ ih₂
  | r5 _ ih => exact BradyDepthMatrix.specialized_assertion ih

/-- Soundness of the depth-relevant Hilbert system $\mathbf{hDR}$ in `BradyDepthMatrix BelnapM0`:
every $\mathbf{hDR}$-theorem evaluates to a designated element under every valuation. -/
theorem HDR.isDesignated_evalBrady {A : FormulaMinus} (h : HDR A)
    (v : Atom → BradyDepthMatrix BelnapM0) : (A.evalBrady v).IsDesignated := by
  induction h with
  | ofHDRMinus hDR => exact hDR.isDesignated_evalBrady v
  | axConjTrans B C D => exact BradyDepthMatrix.isDesignated_conjunctive_syllogism _ _ _
  | axExcludedMiddle B => exact BradyDepthMatrix.isDesignated_excluded_middle _
  | r1 _ _ ih₁ ih₂ => exact BradyDepthMatrix.adjunction ih₁ ih₂
  | r2 _ _ ih₁ ih₂ => exact BradyDepthMatrix.modus_ponens ih₁ ih₂
  | r3 _ ih => exact BradyDepthMatrix.contrapos_rule ih
  | r4 _ _ ih₁ ih₂ => exact BradyDepthMatrix.affixing_rule ih₁ ih₂
  | r5 _ ih => exact BradyDepthMatrix.specialized_assertion ih
  | r8 _ _ ih₁ ih₂ => exact BradyDepthMatrix.disj_modus_ponens ih₁ ih₂
  | r9 _ ih => exact BradyDepthMatrix.disj_specialized_assertion ih
  | r10 _ _ ih₁ ih₂ => exact BradyDepthMatrix.disj_affixing ih₁ ih₂

/-- Brady's depth-sharing property for $\mathbf{hDR}$: if $A \to B$ is provable in $\mathbf{hDR}$,
then some propositional variable occurs at the same integer depth in both $A$ and $B$. -/
theorem brady_depthSharesVar_of_hdr_imp {A B : FormulaMinus} (h : HDR (.imp A B)) :
    A.DepthSharesVar B := by
  classical
  by_contra hNotDepthShare
  let v : Atom → BradyDepthMatrix BelnapM0 := fun p ↦
    ⟨true, fun k ↦
      if FormulaMinus.OccursAtDepth (.atom p) k A then BelnapM0.posZero else BelnapM0.posOne⟩
  have hA : (A.evalBrady v).seq 0 ∈ BelnapM0.subalgZero :=
    FormulaMinus.seq_evalBrady_mem_subalgZero 0 fun p c hp ↦ by
      dsimp only [v]
      rw [zero_add, ite_eq_left hp]
      exact BelnapM0.posZero_mem_subalgZero
  have hB : (B.evalBrady v).seq 0 ∈ BelnapM0.subalgOne :=
    FormulaMinus.seq_evalBrady_mem_subalgOne 0 fun p c hp ↦ by
      have hpA : ¬ FormulaMinus.OccursAtDepth (.atom p) c A := fun hAp ↦
        hNotDepthShare ((FormulaMinus.depthSharesVar_def A B).mpr ⟨p, c, hAp, hp⟩)
      dsimp only [v]
      rw [zero_add, ite_eq_right hpA]
      exact BelnapM0.posOne_mem_subalgOne
  have hDes : ((FormulaMinus.imp A B).evalBrady v).IsDesignated := h.isDesignated_evalBrady v
  rw [FormulaMinus.evalBrady_imp, BradyDepthMatrix.isDesignated_imp_iff] at hDes
  exact BelnapM0.not_le_of_mem_subalgZero_of_mem_subalgOne hA hB (hDes.2 0)

/-! ### Characteristic Formula $\mathsf{cf}$ and Read's Replacement Properties -/

/-- Characteristic formula $\mathsf{cf}(X) \in \mathcal{L}$ of a bunch $X \in \mathcal{B}$, mapping
comma to extensional conjunction $\land$ and semicolon to intensional fusion $\circ$. -/
def Bunch.cf : Bunch → Formula
  | .atomic A => A
  | .comma X Y => .conj X.cf Y.cf
  | .semi X Y => .fusion X.cf Y.cf

namespace Bunch

theorem cf_def (X : Bunch) :
    X.cf = match X with
      | .atomic A => A
      | .comma Y₁ Y₂ => .conj Y₁.cf Y₂.cf
      | .semi Y₁ Y₂ => .fusion Y₁.cf Y₂.cf := by cases X <;> rfl

@[simp, grind =] theorem cf_atomic (A : Formula) : (atomic A).cf = A := rfl
@[simp, grind =] theorem cf_comma (X Y : Bunch) : (comma X Y).cf = .conj X.cf Y.cf := rfl
@[simp, grind =] theorem cf_semi (X Y : Bunch) : (semi X Y).cf = .fusion X.cf Y.cf := rfl

/-- A propositional variable occurs in the characteristic formula `X.cf` if and only if it occurs
in the bunch `X`. -/
@[simp, grind =] theorem occursVar_cf (p : Atom) (X : Bunch) :
    X.cf.OccursVar p ↔ X.OccursVar p := by
  induction X with
  | atomic A => rw [cf_atomic, occursVar_atomic]
  | comma X Y ihX ihY => rw [cf_comma, Formula.occursVar_conj, occursVar_comma, ihX, ihY]
  | semi X Y ihX ihY => rw [cf_semi, Formula.occursVar_fusion, occursVar_semi, ihX, ihY]

end Bunch

/-- Every bunch $X$ proves its characteristic formula $\mathsf{cf}(X)$ in $\mathbf{B}$. -/
theorem bProves_cf (X : Bunch) : BProves ⟨X, X.cf⟩ := by
  induction X with
  | atomic A => exact .id A
  | comma X Y ihX ihY => exact .conjI ihX ihY
  | semi X Y ihX ihY => exact .fusionI ihX ihY

/-- Every bunch $X$ proves its characteristic formula $\mathsf{cf}(X)$ in $\mathbf{R}$. -/
theorem rProves_cf (X : Bunch) : RProves ⟨X, X.cf⟩ := (bProves_cf X).toRProves

/-- Replacing a subbunch `X` inside a context `Y` by its characteristic formula `X.cf` preserves
provability in $\mathbf{B}$. -/
theorem bProves_fill_cf {Y : BunchCtx} {X : Bunch} {A : Formula}
    (h : BProves ⟨Y.fill X, A⟩) : BProves ⟨Y.fill (.atomic X.cf), A⟩ := by
  induction X generalizing Y with
  | atomic B => exact h
  | comma X₁ X₂ ih₁ ih₂ =>
    have h₁ : BProves ⟨(Y.comp (.commaLeft .hole X₂)).fill (.atomic X₁.cf), A⟩ :=
      ih₁ (by simpa only [BunchCtx.fill_comp, BunchCtx.fill_commaLeft, BunchCtx.fill_hole] using h)
    have h₂ : BProves ⟨(Y.comp (.commaRight (.atomic X₁.cf) .hole)).fill (.atomic X₂.cf), A⟩ :=
      ih₂ (by simpa only [BunchCtx.fill_comp, BunchCtx.fill_commaLeft, BunchCtx.fill_commaRight,
        BunchCtx.fill_hole] using h₁)
    rw [BunchCtx.fill_comp, BunchCtx.fill_commaRight, BunchCtx.fill_hole] at h₂
    exact .conjE (.id (.conj X₁.cf X₂.cf)) h₂
  | semi X₁ X₂ ih₁ ih₂ =>
    have h₁ : BProves ⟨(Y.comp (.semiLeft .hole X₂)).fill (.atomic X₁.cf), A⟩ :=
      ih₁ (by simpa only [BunchCtx.fill_comp, BunchCtx.fill_semiLeft, BunchCtx.fill_hole] using h)
    have h₂ : BProves ⟨(Y.comp (.semiRight (.atomic X₁.cf) .hole)).fill (.atomic X₂.cf), A⟩ :=
      ih₂ (by simpa only [BunchCtx.fill_comp, BunchCtx.fill_semiLeft, BunchCtx.fill_semiRight,
        BunchCtx.fill_hole] using h₁)
    rw [BunchCtx.fill_comp, BunchCtx.fill_semiRight, BunchCtx.fill_hole] at h₂
    exact .fusionE (.id (.fusion X₁.cf X₂.cf)) h₂

/-- Replacing a subbunch `X` inside a context `Y` by its characteristic formula `X.cf` preserves
provability in $\mathbf{R}$. -/
theorem rProves_fill_cf {Y : BunchCtx} {X : Bunch} {A : Formula}
    (h : RProves ⟨Y.fill X, A⟩) : RProves ⟨Y.fill (.atomic X.cf), A⟩ := by
  induction X generalizing Y with
  | atomic B => exact h
  | comma X₁ X₂ ih₁ ih₂ =>
    have h₁ : RProves ⟨(Y.comp (.commaLeft .hole X₂)).fill (.atomic X₁.cf), A⟩ :=
      ih₁ (by simpa only [BunchCtx.fill_comp, BunchCtx.fill_commaLeft, BunchCtx.fill_hole] using h)
    have h₂ : RProves ⟨(Y.comp (.commaRight (.atomic X₁.cf) .hole)).fill (.atomic X₂.cf), A⟩ :=
      ih₂ (by simpa only [BunchCtx.fill_comp, BunchCtx.fill_commaLeft, BunchCtx.fill_commaRight,
        BunchCtx.fill_hole] using h₁)
    rw [BunchCtx.fill_comp, BunchCtx.fill_commaRight, BunchCtx.fill_hole] at h₂
    exact .conjE (.id (.conj X₁.cf X₂.cf)) h₂
  | semi X₁ X₂ ih₁ ih₂ =>
    have h₁ : RProves ⟨(Y.comp (.semiLeft .hole X₂)).fill (.atomic X₁.cf), A⟩ :=
      ih₁ (by simpa only [BunchCtx.fill_comp, BunchCtx.fill_semiLeft, BunchCtx.fill_hole] using h)
    have h₂ : RProves ⟨(Y.comp (.semiRight (.atomic X₁.cf) .hole)).fill (.atomic X₂.cf), A⟩ :=
      ih₂ (by simpa only [BunchCtx.fill_comp, BunchCtx.fill_semiLeft, BunchCtx.fill_semiRight,
        BunchCtx.fill_hole] using h₁)
    rw [BunchCtx.fill_comp, BunchCtx.fill_semiRight, BunchCtx.fill_hole] at h₂
    exact .fusionE (.id (.fusion X₁.cf X₂.cf)) h₂

/-! ### Fusion-Eliminating Translation $\tau$ and Equivalence in $\mathbf{R}$ -/

/-- Translation $\tau : \mathcal{L} \to \mathcal{L}^-$ replacing each fusion $A \circ B$ by
$\neg(\tau(A) \to \neg\tau(B))$. -/
def Formula.tau : Formula → FormulaMinus
  | .atom p => .atom p
  | .conj A B => .conj A.tau B.tau
  | .disj A B => .disj A.tau B.tau
  | .neg A => .neg A.tau
  | .imp A B => .imp A.tau B.tau
  | .fusion A B => .neg (.imp A.tau (.neg B.tau))

namespace Formula

theorem tau_def (A : Formula) :
    A.tau = match A with
      | .atom p => .atom p
      | .conj B C => .conj B.tau C.tau
      | .disj B C => .disj B.tau C.tau
      | .neg B => .neg B.tau
      | .imp B C => .imp B.tau C.tau
      | .fusion B C => .neg (.imp B.tau (.neg C.tau)) := by cases A <;> rfl

section
variable (p : Atom) (A B : Formula)
@[simp, grind =] theorem tau_atom : (atom p).tau = .atom p := rfl
@[simp, grind =] theorem tau_conj : (conj A B).tau = .conj A.tau B.tau := rfl
@[simp, grind =] theorem tau_disj : (disj A B).tau = .disj A.tau B.tau := rfl
@[simp, grind =] theorem tau_neg : (neg A).tau = .neg A.tau := rfl
@[simp, grind =] theorem tau_imp : (imp A B).tau = .imp A.tau B.tau := rfl
@[simp, grind =] theorem tau_fusion : (fusion A B).tau = .neg (.imp A.tau (.neg B.tau)) := rfl
end

/-- Translation `Formula.tau` preserves the set of occurring propositional variables. -/
@[simp, grind =] theorem occursVar_tau (p : Atom) (A : Formula) :
    A.tau.OccursVar p ↔ A.OccursVar p := by
  induction A with
  | atom q => rfl
  | neg A ih => rw [tau_neg, FormulaMinus.occursVar_neg, occursVar_neg, ih]
  | conj A B ihA ihB =>
    rw [tau_conj, FormulaMinus.occursVar_conj, occursVar_conj, ihA, ihB]
  | disj A B ihA ihB =>
    rw [tau_disj, FormulaMinus.occursVar_disj, occursVar_disj, ihA, ihB]
  | imp A B ihA ihB =>
    rw [tau_imp, FormulaMinus.occursVar_imp, occursVar_imp, ihA, ihB]
  | fusion A B ihA ihB =>
    rw [tau_fusion, FormulaMinus.occursVar_neg, FormulaMinus.occursVar_imp,
      FormulaMinus.occursVar_neg, occursVar_fusion, ihA, ihB]

end Formula

/-- Translation $\tau : \mathcal{B} \to \mathcal{L}^-$ on bunches, defined by
$\tau(X) = \tau(\mathsf{cf}(X))$. -/
def Bunch.tau (X : Bunch) : FormulaMinus := X.cf.tau

namespace Bunch

theorem tau_def (X : Bunch) : X.tau = X.cf.tau := rfl

@[simp, grind =] theorem tau_atomic (A : Formula) : (atomic A).tau = A.tau := rfl
@[simp, grind =] theorem tau_comma (X Y : Bunch) : (comma X Y).tau = .conj X.tau Y.tau := rfl
@[simp, grind =] theorem tau_semi (X Y : Bunch) :
    (semi X Y).tau = .neg (.imp X.tau (.neg Y.tau)) := rfl

/-- Translation `Bunch.tau` preserves the set of occurring propositional variables. -/
@[simp, grind =] theorem occursVar_tau (p : Atom) (X : Bunch) :
    X.tau.OccursVar p ↔ X.OccursVar p := by
  rw [tau_def, Formula.occursVar_tau, occursVar_cf]

end Bunch

private lemma RProves.doubleNegI {X : Bunch} {C : Formula} (h : RProves ⟨X, C⟩) :
    RProves ⟨X, .neg (.neg C)⟩ := .negI h (.id (.neg C))

private lemma RProves.neg_anti {A₁ A₂ : Formula} (h : RProves ⟨.atomic A₂, A₁⟩) :
    RProves ⟨.atomic (.neg A₁), .neg A₂⟩ :=
  .negI (.id (.neg A₁)) h.doubleNegI

private lemma RProves.conj_mono {A₁ A₂ B₁ B₂ : Formula}
    (hA : RProves ⟨.atomic A₁, A₂⟩) (hB : RProves ⟨.atomic B₁, B₂⟩) :
    RProves ⟨.atomic (.conj A₁ B₁), .conj A₂ B₂⟩ :=
  .conjE (Y := .hole) (.id (.conj A₁ B₁)) (.conjI hA hB)

private lemma RProves.disj_mono {A₁ A₂ B₁ B₂ : Formula}
    (hA : RProves ⟨.atomic A₁, A₂⟩) (hB : RProves ⟨.atomic B₁, B₂⟩) :
    RProves ⟨.atomic (.disj A₁ B₁), .disj A₂ B₂⟩ :=
  .disjE (Y := .hole) (.id (.disj A₁ B₁)) (.disjI1 hA) (.disjI2 hB)

private lemma RProves.imp_congr {A₁ A₂ B₁ B₂ : Formula}
    (hA : RProves ⟨.atomic A₂, A₁⟩) (hB : RProves ⟨.atomic B₁, B₂⟩) :
    RProves ⟨.atomic (.imp A₁ B₁), .imp A₂ B₂⟩ :=
  .impI (.cut (Y := .hole) (.impE (.id (.imp A₁ B₁)) hA) hB)

private lemma RProves.fusion_mono {A₁ A₂ B₁ B₂ : Formula}
    (hA : RProves ⟨.atomic A₁, A₂⟩) (hB : RProves ⟨.atomic B₁, B₂⟩) :
    RProves ⟨.atomic (.fusion A₁ B₁), .fusion A₂ B₂⟩ :=
  .fusionE (Y := .hole) (.id (.fusion A₁ B₁)) (.fusionI hA hB)

private lemma rProves_neg_imp_neg_to_fusion (A B : Formula) :
    RProves ⟨.atomic (.neg (.imp A (.neg B))), .fusion A B⟩ := by
  have h1 : RProves ⟨.semi (.atomic A) (.atomic B), .neg (.neg (.fusion A B))⟩ :=
    (RProves.fusionI (.id A) (.id B)).doubleNegI
  have h2 : RProves ⟨.semi (.atomic A) (.atomic (.neg (.fusion A B))), .neg B⟩ :=
    .negI2 h1 (.id (.neg (.fusion A B)))
  have h3 : RProves ⟨.semi (.atomic (.neg (.fusion A B))) (.atomic A), .neg B⟩ :=
    .c (W := .hole) h2
  have h4 : RProves ⟨.atomic (.neg (.fusion A B)), .imp A (.neg B)⟩ := .impI h3
  exact .negE (.negI (.id (.neg (.imp A (.neg B)))) h4.doubleNegI)

private lemma rProves_fusion_to_neg_imp_neg (A B : Formula) :
    RProves ⟨.atomic (.fusion A B), .neg (.imp A (.neg B))⟩ := by
  have h1 : RProves ⟨.semi (.atomic (.imp A (.neg B))) (.atomic A), .neg B⟩ :=
    .impE (.id (.imp A (.neg B))) (.id A)
  have h2 : RProves ⟨.semi (.atomic A) (.atomic (.imp A (.neg B))), .neg B⟩ :=
    .c (W := .hole) h1
  have h3 : RProves ⟨.semi (.atomic A) (.atomic B), .neg (.imp A (.neg B))⟩ :=
    .negI2 h2 (.id B)
  exact .fusionE (Y := .hole) (.id (.fusion A B)) h3

private lemma rProves_tau_both (A : Formula) :
    RProves ⟨.atomic A.tau.toFormula, A⟩ ∧ RProves ⟨.atomic A, A.tau.toFormula⟩ := by
  induction A with
  | atom p => exact ⟨.id (.atom p), .id (.atom p)⟩
  | neg A ih =>
    rw [Formula.tau_neg, FormulaMinus.toFormula_neg]
    exact ⟨RProves.neg_anti ih.2, RProves.neg_anti ih.1⟩
  | conj A B ihA ihB =>
    rw [Formula.tau_conj, FormulaMinus.toFormula_conj]
    exact ⟨RProves.conj_mono ihA.1 ihB.1, RProves.conj_mono ihA.2 ihB.2⟩
  | disj A B ihA ihB =>
    rw [Formula.tau_disj, FormulaMinus.toFormula_disj]
    exact ⟨RProves.disj_mono ihA.1 ihB.1, RProves.disj_mono ihA.2 ihB.2⟩
  | imp A B ihA ihB =>
    rw [Formula.tau_imp, FormulaMinus.toFormula_imp]
    exact ⟨RProves.imp_congr ihA.2 ihB.1, RProves.imp_congr ihA.1 ihB.2⟩
  | fusion A B ihA ihB =>
    rw [Formula.tau_fusion, FormulaMinus.toFormula_neg, FormulaMinus.toFormula_imp,
      FormulaMinus.toFormula_neg]
    refine ⟨.cut (Y := .hole) (rProves_neg_imp_neg_to_fusion A.tau.toFormula B.tau.toFormula)
      (RProves.fusion_mono ihA.1 ihB.1),
      .cut (Y := .hole) (RProves.fusion_mono ihA.2 ihB.2)
        (rProves_fusion_to_neg_imp_neg A.tau.toFormula B.tau.toFormula)⟩

/-- Every formula $A \in \mathcal{L}$ is deducible from its fusion-free translation $\tau(A)$ in
the bunched natural deduction system $\mathbf{R}$. -/
theorem rProves_tau_formula (A : Formula) : RProves ⟨.atomic A.tau.toFormula, A⟩ :=
  (rProves_tau_both A).1

/-- Every formula $A \in \mathcal{L}$ entails its fusion-free translation $\tau(A)$ in the bunched
natural deduction system $\mathbf{R}$. -/
theorem rProves_to_tau_formula (A : Formula) : RProves ⟨.atomic A, A.tau.toFormula⟩ :=
  (rProves_tau_both A).2

/-- Every bunch $X \in \mathcal{B}$ proves its fusion-free translation $\tau(X)$ in $\mathbf{R}$. -/
theorem rProves_bunch_to_tau (X : Bunch) : RProves ⟨X, X.tau.toFormula⟩ := by
  rw [Bunch.tau_def]
  exact .cut (Y := .hole) (rProves_cf X) (rProves_to_tau_formula X.cf)

/-- Replacing a subbunch `X` inside a one-hole bunch context `Y` by its fusion-free translation
`X.tau` preserves provability in $\mathbf{R}$. -/
theorem rProves_fill_tau {Y : BunchCtx} {X : Bunch} {A : Formula}
    (h : RProves ⟨Y.fill X, A⟩) : RProves ⟨Y.fill (.atomic X.tau.toFormula), A⟩ := by
  rw [Bunch.tau_def]
  exact .cut (rProves_tau_formula X.cf) (rProves_fill_cf h)

/-! ### Context Monotonicity, Embedding $\mathbf{R} \to \mathbf{hR}$, and Strong VSP -/

/-- Monotonicity of `Bunch.tau` across a one-hole bunch context `Y` in $\mathbf{hR}$: if
$\tau(W) \to \tau(Z)$ is provable in $\mathbf{hR}$, then $\tau(Y(W)) \to \tau(Y(Z))$ is provable in
$\mathbf{hR}$. -/
theorem hr_tau_fill_imp {W Z : Bunch} (Y : BunchCtx) (h : HR (.imp W.tau Z.tau)) :
    HR (.imp (Y.fill W).tau (Y.fill Z).tau) := by
  induction Y with
  | hole => exact h
  | commaLeft C U ih => exact HR.conj_imp_conj_right ih U.tau
  | commaRight U C ih => exact HR.conj_imp_conj_left ih U.tau
  | semiLeft C U ih => exact HR.neg_imp_neg_right ih U.tau
  | semiRight U C ih => exact HR.neg_imp_neg_left ih U.tau

/-- Formula-level specialization of `hr_tau_fill_imp`: if $\tau(A) \to \tau(Z)$ is provable in
$\mathbf{hR}$, then $\tau(Y(A)) \to \tau(Y(Z))$ is provable in $\mathbf{hR}$. -/
theorem hr_tau_fill_atomic_imp {A : Formula} {Z : Bunch} (Y : BunchCtx)
    (h : HR (.imp A.tau Z.tau)) : HR (.imp (Y.fill (.atomic A)).tau (Y.fill Z).tau) :=
  hr_tau_fill_imp (W := .atomic A) Y h

namespace HR

private lemma a5 (A B : FormulaMinus) : HR (.imp A (.disj A B)) := (HB.a5 A B).toHDRMinus.toHDR.toHR
private lemma a6 (A B : FormulaMinus) : HR (.imp B (.disj A B)) := (HB.a6 A B).toHDRMinus.toHDR.toHR
private lemma a7 (A B C : FormulaMinus) :
    HR (.imp (.conj (.imp A C) (.imp B C)) (.imp (.disj A B) C)) :=
  (HB.a7 A B C).toHDRMinus.toHDR.toHR
private lemma a8 (A B C : FormulaMinus) :
    HR (.imp (.conj A (.disj B C)) (.disj (.conj A B) (.conj A C))) :=
  (HB.a8 A B C).toHDRMinus.toHDR.toHR

private lemma conj_intro {X A B : FormulaMinus}
    (hA : HR (.imp X A)) (hB : HR (.imp X B)) : HR (.imp X (.conj A B)) :=
  r2 (a4 X A B) (r1 hA hB)

private lemma disj_elim {A B C : FormulaMinus}
    (hA : HR (.imp A C)) (hB : HR (.imp B C)) : HR (.imp (.disj A B) C) :=
  r2 (a7 A B C) (r1 hA hB)

private lemma disj_mono {A₁ A₂ B₁ B₂ : FormulaMinus}
    (hA : HR (.imp A₁ A₂)) (hB : HR (.imp B₁ B₂)) : HR (.imp (.disj A₁ B₁) (.disj A₂ B₂)) :=
  disj_elim (imp_trans hA (a5 A₂ B₂)) (imp_trans hB (a6 A₂ B₂))

private lemma conj_comm (A B : FormulaMinus) : HR (.imp (.conj A B) (.conj B A)) :=
  conj_intro (a3 A B) (a2 A B)

private lemma contrapose_imp {A B : FormulaMinus} (h : HR (.imp A B)) :
    HR (.imp (.neg B) (.neg A)) :=
  r3 (imp_trans h (doubleNeg_intro B))

private lemma axContrapose_imp (A B : FormulaMinus) :
    HR (.imp (.imp A B) (.imp (.neg B) (.neg A))) :=
  imp_trans (r2 (a12 B (.neg (.neg B)) A) (doubleNeg_intro B)) (axContrapose A (.neg B))

private lemma axPermutation (A B C : FormulaMinus) :
    HR (.imp (.imp A (.imp B C)) (.imp B (.imp A C))) :=
  permutation (imp_trans (a14 B C) (permutation (a11 A (.imp B C) C)))

private lemma imp_of_fusion_imp {X A B : FormulaMinus}
    (h : HR (.imp (.neg (.imp X (.neg A))) B)) : HR (.imp X (.imp A B)) :=
  contrapose2 (permutation (contrapose1 h))

private lemma fusion_imp_of_imp {X A B : FormulaMinus}
    (h : HR (.imp X (.imp A B))) : HR (.imp (.neg (.imp X (.neg A))) B) :=
  imp_trans (contrapose_imp (permutation (imp_trans h (axContrapose_imp A B)))) (a9 B)

private lemma fusion_comm (A B : FormulaMinus) :
    HR (.imp (.neg (.imp A (.neg B))) (.neg (.imp B (.neg A)))) :=
  contrapose_imp (axContrapose B A)

private lemma fusion_assoc (X Y Z : FormulaMinus) :
    HR (.imp (.neg (.imp (.neg (.imp X (.neg Y))) (.neg Z)))
      (.neg (.imp X (.neg (.neg (.imp Y (.neg Z))))))) := by
  let U := FormulaMinus.neg (.imp Y (.neg Z))
  let W := FormulaMinus.neg (.imp X (.neg U))
  have hXU : HR (.imp U (.imp X W)) := permutation (imp_of_fusion_imp (a1 W))
  have hYZXW : HR (.imp Y (.imp Z (.imp X W))) := imp_of_fusion_imp hXU
  have hYXZW : HR (.imp Y (.imp X (.imp Z W))) := imp_trans hYZXW (axPermutation Z X W)
  exact fusion_imp_of_imp (fusion_imp_of_imp (permutation hYXZW))

private lemma fusion_disj_right (P Q R : FormulaMinus) :
    HR (.imp (.neg (.imp (.disj P Q) (.neg R)))
      (.disj (.neg (.imp P (.neg R))) (.neg (.imp Q (.neg R))))) := by
  let D := FormulaMinus.disj (.neg (.imp P (.neg R))) (.neg (.imp Q (.neg R)))
  have hP : HR (.imp (.neg D) (.imp P (.neg R))) :=
    imp_trans (contrapose_imp (a5 (.neg (.imp P (.neg R))) (.neg (.imp Q (.neg R)))))
      (a9 (.imp P (.neg R)))
  have hQ : HR (.imp (.neg D) (.imp Q (.neg R))) :=
    imp_trans (contrapose_imp (a6 (.neg (.imp P (.neg R))) (.neg (.imp Q (.neg R)))))
      (a9 (.imp Q (.neg R)))
  have hPQ : HR (.imp (.neg D) (.imp (.disj P Q) (.neg R))) :=
    imp_trans (conj_intro hP hQ) (a7 P Q (.neg R))
  exact imp_trans (contrapose_imp hPQ) (a9 D)

private lemma fusion_disj_left (R P Q : FormulaMinus) :
    HR (.imp (.neg (.imp R (.neg (.disj P Q))))
      (.disj (.neg (.imp R (.neg P))) (.neg (.imp R (.neg Q))))) :=
  imp_trans (fusion_comm R (.disj P Q))
    (imp_trans (fusion_disj_right P Q R) (disj_mono (fusion_comm P R) (fusion_comm Q R)))

private lemma conj_disj_right (P Q R : FormulaMinus) :
    HR (.imp (.conj (.disj P Q) R) (.disj (.conj P R) (.conj Q R))) :=
  imp_trans (conj_comm (.disj P Q) R)
    (imp_trans (a8 R P Q) (disj_mono (conj_comm R P) (conj_comm R Q)))

end HR

private lemma hr_tau_fill_disj (Y : BunchCtx) (A B : Formula) :
    HR (.imp (Y.fill (.atomic (.disj A B))).tau
      (.disj (Y.fill (.atomic A)).tau (Y.fill (.atomic B)).tau)) := by
  induction Y with
  | hole => exact HR.a1 (.disj A.tau B.tau)
  | commaLeft C Z ih =>
    exact HR.imp_trans (HR.conj_imp_conj_right ih Z.tau)
      (HR.conj_disj_right (C.fill (.atomic A)).tau (C.fill (.atomic B)).tau Z.tau)
  | commaRight Z C ih =>
    exact HR.imp_trans (HR.conj_imp_conj_left ih Z.tau)
      (HR.a8 Z.tau (C.fill (.atomic A)).tau (C.fill (.atomic B)).tau)
  | semiLeft C Z ih =>
    exact HR.imp_trans (HR.neg_imp_neg_right ih Z.tau)
      (HR.fusion_disj_right (C.fill (.atomic A)).tau (C.fill (.atomic B)).tau Z.tau)
  | semiRight Z C ih =>
    exact HR.imp_trans (HR.neg_imp_neg_left ih Z.tau)
      (HR.fusion_disj_left Z.tau (C.fill (.atomic A)).tau (C.fill (.atomic B)).tau)

private lemma hr_tau_of_rProves_consecution {c : Consecution} (h : RProves c) :
    HR (.imp c.antecedent.tau c.succedent.tau) := by
  induction h with
  | id A => exact HR.a1 A.tau
  | impI _ ih => exact HR.imp_of_fusion_imp ih
  | impE _ _ ih₁ ih₂ =>
    exact HR.fusion_imp_of_imp (HR.permutation (HR.imp_trans ih₂ (HR.permutation ih₁)))
  | @disjI1 _ A B _ ih => exact HR.imp_trans ih (HR.a5 A.tau B.tau)
  | @disjI2 _ A B _ ih => exact HR.imp_trans ih (HR.a6 A.tau B.tau)
  | @disjE X Y A B C _ _ _ ih₁ ih₂ ih₃ =>
    exact HR.imp_trans (hr_tau_fill_imp (W := X) (Z := .atomic (.disj A B)) Y ih₁)
      (HR.imp_trans (hr_tau_fill_disj Y A B) (HR.disj_elim ih₂ ih₃))
  | @conjI X Y A B _ _ ih₁ ih₂ =>
    exact HR.conj_intro (HR.imp_trans (HR.a2 X.tau Y.tau) ih₁)
      (HR.imp_trans (HR.a3 X.tau Y.tau) ih₂)
  | @conjE X Y A B _ _ _ ih₁ ih₂ =>
    exact HR.imp_trans (hr_tau_fill_imp (W := X) (Z := .comma (.atomic A) (.atomic B)) Y ih₁) ih₂
  | @fusionI X Y A B _ _ ih₁ ih₂ =>
    exact HR.imp_trans (HR.neg_imp_neg_right ih₁ Y.tau) (HR.neg_imp_neg_left ih₂ A.tau)
  | @fusionE X Y A B _ _ _ ih₁ ih₂ =>
    exact HR.imp_trans (hr_tau_fill_imp (W := X) (Z := .semi (.atomic A) (.atomic B)) Y ih₁) ih₂
  | @negI _ A B _ _ ih₁ ih₂ => exact HR.imp_trans ih₁ (HR.r3 ih₂)
  | @negI2 X Y A B _ _ ih₁ ih₂ =>
    have h₁ : HR (.imp X.tau (.imp B.tau (.neg A.tau))) :=
      HR.imp_trans (HR.imp_of_fusion_imp ih₁) (HR.axContrapose A.tau B.tau)
    exact HR.fusion_imp_of_imp (HR.permutation (HR.imp_trans ih₂ (HR.permutation h₁)))
  | @negE _ A _ ih => exact HR.imp_trans ih (HR.a9 A.tau)
  | @cut X Y A _ _ _ ih₁ ih₂ =>
    exact HR.imp_trans (hr_tau_fill_imp (W := X) (Z := .atomic A) Y ih₁) ih₂
  | @eB W X Y Z _ _ ih =>
    have hassoc : HR (.imp (.conj (.conj X.tau Y.tau) Z.tau) (.conj X.tau (.conj Y.tau Z.tau))) :=
      HR.conj_intro (HR.imp_trans (HR.a2 _ _) (HR.a2 _ _))
        (HR.conj_intro (HR.imp_trans (HR.a2 _ _) (HR.a3 _ _)) (HR.a3 _ _))
    exact HR.imp_trans (hr_tau_fill_imp (W := .comma (.comma X Y) Z)
      (Z := .comma X (.comma Y Z)) W hassoc) ih
  | @eC W X Y _ _ ih =>
    exact HR.imp_trans
      (hr_tau_fill_imp (W := .comma Y X) (Z := .comma X Y) W (HR.conj_comm Y.tau X.tau)) ih
  | @eW W X _ _ ih =>
    exact HR.imp_trans
      (hr_tau_fill_imp (W := X) (Z := .comma X X) W (HR.conj_intro (HR.a1 X.tau) (HR.a1 X.tau))) ih
  | @eK W X Y _ _ ih =>
    exact HR.imp_trans (hr_tau_fill_imp (W := .comma X Y) (Z := X) W (HR.a2 X.tau Y.tau)) ih
  | @b W X Y Z _ _ ih =>
    exact HR.imp_trans (hr_tau_fill_imp (W := .semi (.semi X Y) Z)
      (Z := .semi X (.semi Y Z)) W (HR.fusion_assoc X.tau Y.tau Z.tau)) ih
  | @c W X Y _ _ ih =>
    exact HR.imp_trans
      (hr_tau_fill_imp (W := .semi Y X) (Z := .semi X Y) W (HR.fusion_comm Y.tau X.tau)) ih
  | @w W X _ _ ih =>
    exact HR.imp_trans
      (hr_tau_fill_imp (W := X) (Z := .semi X X) W (HR.imp_neg_imp_neg_self X.tau)) ih

/-- Embedding of the bunched natural deduction system $\mathbf{R}$ into the Hilbert system
$\mathbf{hR}$ via $\tau$: if $X \vdash_{\mathbf{R}} A$, then $\tau(X) \to \tau(A)$ is a theorem of
$\mathbf{hR}$. -/
theorem hr_tau_imp_of_rProves {X : Bunch} {A : Formula} (h : RProves ⟨X, A⟩) :
    HR (.imp X.tau A.tau) :=
  hr_tau_of_rProves_consecution h

/-- Strong variable-sharing property for $\mathbf{R}$: if $X \vdash_{\mathbf{R}} A$, then the
antecedent bunch $X$ and the succedent formula $A$ share a propositional variable. -/
theorem sharesVar_of_rProves {X : Bunch} {A : Formula} (h : RProves ⟨X, A⟩) :
    X.SharesVar (.atomic A) := by
  obtain ⟨p, hpX, hpA⟩ :=
    (FormulaMinus.sharesVar_def X.tau A.tau).mp
      (belnap_sharesVar_of_hr_imp (hr_tau_imp_of_rProves h))
  rw [Bunch.occursVar_tau] at hpX
  rw [Formula.occursVar_tau, ← Bunch.occursVar_atomic] at hpA
  exact (Bunch.sharesVar_def X (.atomic A)).mpr ⟨p, hpX, hpA⟩

end Papers.arxiv_2409_10418
