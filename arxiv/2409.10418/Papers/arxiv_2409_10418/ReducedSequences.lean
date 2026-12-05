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

public import PaperLib.Logic.ProofTheory.Rewriting

/-!
# Reduced Sequences, Confluence, and Cancellation for Bunched Relevance Logic

This module formalizes the sequence algebra $\mathsf{seq}$, reduced sequences $\mathsf{rseq}$,
canonical reduction $\mathsf{red}$, and extended alphabet $\mathsf{seq}^*$ from Section 4 and
Appendix B of Shay Allen Logan and Blaine Worley, *Hyperformalism for Bunched Natural Deduction
Systems* (`arXiv:2409.10418`).

## Main declarations

* `Papers.arxiv_2409_10418.SeqSym`, `Papers.arxiv_2409_10418.Seq`,
  `Papers.arxiv_2409_10418.epsSeq`, `Papers.arxiv_2409_10418.ImmediateRed`,
  `Papers.arxiv_2409_10418.isTerminating_immediateRed`: alphabet $\{l, r, \lambda, \rho, n\}$,
  sequences $\mathsf{seq}$, single-step reduction $\rightsquigarrow'$, context closure, strict
  length decrease, and strong normalization.
* `Papers.arxiv_2409_10418.IsReduced`, `Papers.arxiv_2409_10418.isReducedBool`,
  `Papers.arxiv_2409_10418.RSeq`, `Papers.arxiv_2409_10418.epsRSeq`,
  `Papers.arxiv_2409_10418.ReducesTo`: reduced sequences $\mathsf{rseq}$, Boolean decision
  procedure and `DecidablePred` instance, and multi-step reduction $\rightsquigarrow$.
* `Papers.arxiv_2409_10418.not_exists_strict_immediateRed_diamond`,
  `Papers.arxiv_2409_10418.one_step_reflGen_diamond`,
  `Papers.arxiv_2409_10418.isLocallyConfluent_immediateRed`,
  `Papers.arxiv_2409_10418.isConfluent_immediateRed`,
  `Papers.arxiv_2409_10418.reducesTo_unique_of_isReduced`: counterexample to strict single-step
  diamond closure on $l\lambda r$, sharp reflexive one-step diamond property, confluence, and
  uniqueness of normal forms.
* `Papers.arxiv_2409_10418.redSeq`, `Papers.arxiv_2409_10418.red`,
  `Papers.arxiv_2409_10418.reducesTo_redSeq`,
  `Papers.arxiv_2409_10418.reducesTo_and_isReduced_iff_eq_redSeq`,
  `Papers.arxiv_2409_10418.redSeq_append_redSeq`: computable canonical reduction $\mathsf{red}$
  bridged to `Relation.IsTerminating.normalForm`, and concatenation compatibility.
* `Papers.arxiv_2409_10418.redSeq_append_eq_iff_of_isReduced`,
  `Papers.arxiv_2409_10418.red_append_eq_iff`,
  `Papers.arxiv_2409_10418.redSeq_append_congr_left`,
  `Papers.arxiv_2409_10418.redSeq_eq_of_redSeq_append_eq`: cancellation on $\mathsf{rseq}$ via
  reduced group words over $\{a, a^{-1}, b, b^{-1}, s\}$ ($s^2 = 1$), and suffix-replacement
  invariance.
* `Papers.arxiv_2409_10418.SeqStarSym`, `Papers.arxiv_2409_10418.SeqStar`,
  `Papers.arxiv_2409_10418.epsSeqStar`, `Papers.arxiv_2409_10418.SeqStarSym.toSeq`,
  `Papers.arxiv_2409_10418.isReduced_toSeq`, `Papers.arxiv_2409_10418.SeqStarSym.toRSeq`:
  extended alphabet $\{l, r, \lambda, \rho, n, \varepsilon\}$ and sequences $\mathsf{seq}^*$.

## Source correspondence

* `main4.tex` (Section 4, lines 522–533):
  `Papers.arxiv_2409_10418.SeqSym`, `Papers.arxiv_2409_10418.Seq`,
  `Papers.arxiv_2409_10418.epsSeq`, `Papers.arxiv_2409_10418.ImmediateRed`,
  `Papers.arxiv_2409_10418.IsReduced`, `Papers.arxiv_2409_10418.isReducedBool`,
  `Papers.arxiv_2409_10418.RSeq`, `Papers.arxiv_2409_10418.epsRSeq`,
  `Papers.arxiv_2409_10418.ReducesTo`,
  `Papers.arxiv_2409_10418.not_transGen_immediateRed_of_isReduced`.
* `main4.tex` (Appendix B):
  `Papers.arxiv_2409_10418.not_exists_strict_immediateRed_diamond`,
  `Papers.arxiv_2409_10418.one_step_reflGen_diamond`.
* `main4.tex` (Section 4 & Appendix B):
  `Papers.arxiv_2409_10418.isLocallyConfluent_immediateRed`,
  `Papers.arxiv_2409_10418.isConfluent_immediateRed`,
  `Papers.arxiv_2409_10418.reducesTo_unique_of_isReduced`, `Papers.arxiv_2409_10418.redSeq`,
  `Papers.arxiv_2409_10418.red`, `Papers.arxiv_2409_10418.reducesTo_redSeq`,
  `Papers.arxiv_2409_10418.reducesTo_and_isReduced_iff_eq_redSeq`,
  `Papers.arxiv_2409_10418.normalForm_immediateRed_eq_redSeq`.
* `main4.tex` (Section 4):
  `Papers.arxiv_2409_10418.redSeq_append_redSeq`, `Papers.arxiv_2409_10418.red_append_red`.
* `main4.tex` (Section 4 & Appendix B):
  `Papers.arxiv_2409_10418.redSeq_append_eq_iff_of_isReduced`,
  `Papers.arxiv_2409_10418.red_append_eq_iff`,
  `Papers.arxiv_2409_10418.redSeq_append_eq_iff_left_of_isReduced`,
  `Papers.arxiv_2409_10418.red_append_eq_iff_left`.
* `main4.tex` (Section 4 & Appendix B):
  `Papers.arxiv_2409_10418.redSeq_append_congr_left`,
  `Papers.arxiv_2409_10418.redSeq_eq_of_redSeq_append_eq`,
  `Papers.arxiv_2409_10418.red_append_congr_left`.
* `main4.tex` (Section 4, lines 767–770):
  `Papers.arxiv_2409_10418.SeqStarSym`, `Papers.arxiv_2409_10418.SeqStar`,
  `Papers.arxiv_2409_10418.epsSeqStar`, `Papers.arxiv_2409_10418.SeqStarSym.toSeq`,
  `Papers.arxiv_2409_10418.isReduced_toSeq`, `Papers.arxiv_2409_10418.SeqStarSym.toRSeq`.

## Formalization notes

* **Section 4, Multi-step reduction (`main4.tex`, line 532)**: The
  prose writes $\overline{x} \rightsquigarrow' \overline{z_1} \rightsquigarrow' \dots
  \rightsquigarrow' \overline{z_n} \rightsquigarrow' \overline{y}$ with $n \ge 0$, which if read as
  strict transitive closure (`Relation.TransGen ImmediateRed`, $\ge 1$ steps) admits no target from
  any already-reduced sequence (`not_transGen_immediateRed_of_isReduced`). Throughout lines 538,
  648 ($r\varepsilon \rightsquigarrow r$ and $\overline{x}\lambda \rightsquigarrow
  \overline{x}\lambda$), and 654 ($\mathsf{red}(l) = l$), $\rightsquigarrow$ is the reflexive
  transitive closure `Relation.ReflTransGen ImmediateRed` (`ReducesTo`, $\ge 0$ steps).
* **Appendix B, Lemma `\label{lemma:one_step}` (`main4.tex`, lines
  965–987)**: The stated conclusion asks for a strict single-step common reduct $\overline{w_3}$
  satisfying $\overline{w_1} \rightsquigarrow' \overline{w_3}$ and
  $\overline{w_2} \rightsquigarrow' \overline{w_3}$. Because $\rightsquigarrow'$ strictly decreases
  length, it is irreflexive; for $\overline{x} = l\lambda r$, $\overline{w_1} = \rho r$, and
  $\overline{w_2} = l$, the sequence $l$ is already reduced, refuting existence of $\overline{w_3}$
  (`Papers.arxiv_2409_10418.not_exists_strict_immediateRed_diamond`). Replacing
  $\rightsquigarrow'$ in the conclusion by `Relation.ReflGen ImmediateRed` matches the authors' case
  analysis setting $\overline{w_3} = \overline{w_2}$
  (`Papers.arxiv_2409_10418.one_step_reflGen_diamond`), yielding confluence and Theorem
  `\label{th:red_unique}` unconditionally in Lean under standard Lean axioms.
-/

@[expose] public section

namespace Papers.arxiv_2409_10418

/-! ### 1. Alphabet, Immediate Reduction, Reduced Sequences, and Multi-Step Reduction -/

/-- Alphabet $\{l, r, \lambda, \rho, n\}$ indexing intensional connectives and bunched structural
positions. -/
inductive SeqSym : Type
  | l | r | lam | rho | n
  deriving DecidableEq, Repr

/-- Finite sequences $\mathsf{seq}$ over the five-symbol alphabet `SeqSym`. -/
abbrev Seq : Type := List SeqSym

/-- The empty sequence $\varepsilon \in \mathsf{seq}$. -/
def epsSeq : Seq := []

/-- Definitional unfolding of `epsSeq`. -/
theorem epsSeq_def : epsSeq = [] := rfl

@[simp, grind =] theorem epsSeq_eq_nil : epsSeq = [] := rfl

/-- Single-step sequence reduction $\overline{u} \rightsquigarrow' \overline{v}$, generated by
contextual application of the five rewrite rules $l\lambda \to \rho$, $r\lambda \to \varepsilon$,
$\lambda r \to \varepsilon$, $\rho r \to l$, and $nn \to \varepsilon$. -/
inductive ImmediateRed : Seq → Seq → Prop
  | l_lam (x y : Seq) : ImmediateRed (x ++ [.l, .lam] ++ y) (x ++ [.rho] ++ y)
  | r_lam (x y : Seq) : ImmediateRed (x ++ [.r, .lam] ++ y) (x ++ y)
  | lam_r (x y : Seq) : ImmediateRed (x ++ [.lam, .r] ++ y) (x ++ y)
  | rho_r (x y : Seq) : ImmediateRed (x ++ [.rho, .r] ++ y) (x ++ [.l] ++ y)
  | n_n (x y : Seq) : ImmediateRed (x ++ [.n, .n] ++ y) (x ++ y)

/-- Single-step reduction is preserved under left concatenation. -/
theorem ImmediateRed.append_left (z : Seq) {u v : Seq} (h : ImmediateRed u v) :
    ImmediateRed (z ++ u) (z ++ v) := by
  cases h with
  | l_lam x y => simpa [List.append_assoc] using ImmediateRed.l_lam (z ++ x) y
  | r_lam x y => simpa [List.append_assoc] using ImmediateRed.r_lam (z ++ x) y
  | lam_r x y => simpa [List.append_assoc] using ImmediateRed.lam_r (z ++ x) y
  | rho_r x y => simpa [List.append_assoc] using ImmediateRed.rho_r (z ++ x) y
  | n_n x y => simpa [List.append_assoc] using ImmediateRed.n_n (z ++ x) y

/-- Single-step reduction is preserved under right concatenation. -/
theorem ImmediateRed.append_right (z : Seq) {u v : Seq} (h : ImmediateRed u v) :
    ImmediateRed (u ++ z) (v ++ z) := by
  cases h with
  | l_lam x y => simpa [List.append_assoc] using ImmediateRed.l_lam x (y ++ z)
  | r_lam x y => simpa [List.append_assoc] using ImmediateRed.r_lam x (y ++ z)
  | lam_r x y => simpa [List.append_assoc] using ImmediateRed.lam_r x (y ++ z)
  | rho_r x y => simpa [List.append_assoc] using ImmediateRed.rho_r x (y ++ z)
  | n_n x y => simpa [List.append_assoc] using ImmediateRed.n_n x (y ++ z)

/-- Single-step reduction is preserved under prepending a single symbol. -/
theorem ImmediateRed.cons (c : SeqSym) {u v : Seq} (h : ImmediateRed u v) :
    ImmediateRed (c :: u) (c :: v) :=
  h.append_left [c]

/-- Every single-step reduction strictly decreases sequence length. -/
theorem ImmediateRed.length_lt {x y : Seq} (h : ImmediateRed x y) : y.length < x.length := by
  cases h with
  | l_lam _ _ | r_lam _ _ | lam_r _ _ | rho_r _ _ | n_n _ _ =>
      simp only [List.length_append, List.length_cons, List.length_nil]
      omega

private theorem ImmediateRed.two_le_length {u v : Seq} (h : ImmediateRed u v) : 2 ≤ u.length := by
  cases h with
  | l_lam _ _ | r_lam _ _ | lam_r _ _ | rho_r _ _ | n_n _ _ =>
      simp only [List.length_append, List.length_cons, List.length_nil]
      omega

/-- Single-step reduction `ImmediateRed` is terminating (strongly normalizing). -/
theorem isTerminating_immediateRed : Relation.IsTerminating ImmediateRed := by
  rw [Relation.isTerminating_iff]
  exact Subrelation.wf (r := InvImage (· < ·) List.length)
    (fun h ↦ h.length_lt) (InvImage.wf List.length wellFounded_lt)

private inductive HeadRed : Seq → Seq → Prop
  | l_lam (y : Seq) : HeadRed (.l :: .lam :: y) (.rho :: y)
  | r_lam (y : Seq) : HeadRed (.r :: .lam :: y) y
  | lam_r (y : Seq) : HeadRed (.lam :: .r :: y) y
  | rho_r (y : Seq) : HeadRed (.rho :: .r :: y) (.l :: y)
  | n_n (y : Seq) : HeadRed (.n :: .n :: y) y

private theorem HeadRed.to_immediateRed {u v : Seq} (h : HeadRed u v) : ImmediateRed u v := by
  cases h with
  | l_lam y => exact ImmediateRed.l_lam [] y
  | r_lam => exact ImmediateRed.r_lam [] v
  | lam_r => exact ImmediateRed.lam_r [] v
  | rho_r y => exact ImmediateRed.rho_r [] y
  | n_n => exact ImmediateRed.n_n [] v

private theorem HeadRed.det {u v₁ v₂ : Seq} (h₁ : HeadRed u v₁) (h₂ : HeadRed u v₂) :
    v₁ = v₂ := by
  cases h₁ with
  | l_lam _ => cases h₂ with | l_lam _ => rfl
  | r_lam _ => cases h₂ with | r_lam _ => rfl
  | lam_r _ => cases h₂ with | lam_r _ => rfl
  | rho_r _ => cases h₂ with | rho_r _ => rfl
  | n_n _ => cases h₂ with | n_n _ => rfl

private theorem immediateRed_iff_headRed_or_cons {u v : Seq} :
    ImmediateRed u v ↔
      HeadRed u v ∨ ∃ c u' v', u = c :: u' ∧ v = c :: v' ∧ ImmediateRed u' v' := by
  refine ⟨fun h ↦ ?_, ?_⟩
  · cases h with
    | l_lam x y => cases x with
      | nil => exact .inl (.l_lam y) | cons c x' => exact .inr ⟨c, _, _, rfl, rfl, .l_lam x' y⟩
    | r_lam x y => cases x with
      | nil => exact .inl (.r_lam y) | cons c x' => exact .inr ⟨c, _, _, rfl, rfl, .r_lam x' y⟩
    | lam_r x y => cases x with
      | nil => exact .inl (.lam_r y) | cons c x' => exact .inr ⟨c, _, _, rfl, rfl, .lam_r x' y⟩
    | rho_r x y => cases x with
      | nil => exact .inl (.rho_r y) | cons c x' => exact .inr ⟨c, _, _, rfl, rfl, .rho_r x' y⟩
    | n_n x y => cases x with
      | nil => exact .inl (.n_n y) | cons c x' => exact .inr ⟨c, _, _, rfl, rfl, .n_n x' y⟩
  · rintro (h | ⟨c, _, _, rfl, rfl, h⟩)
    exacts [h.to_immediateRed, h.cons c]

/-- A sequence is reduced (`s ∈ rseq`) if it is in normal form with respect to `ImmediateRed`. -/
def IsReduced (s : Seq) : Prop := Relation.IsNormalForm ImmediateRed s

/-- Definitional unfolding of `IsReduced`. -/
theorem isReduced_def (s : Seq) : IsReduced s = Relation.IsNormalForm ImmediateRed s := rfl

/-- Characterization of `IsReduced` as absence of single-step reductions. -/
theorem isReduced_iff {s : Seq} : IsReduced s ↔ ∀ t, ¬ ImmediateRed s t :=
  Relation.isNormalForm_iff

/-- Boolean check identifying the five redex pairs $l\lambda$, $r\lambda$, $\lambda r$, $\rho r$,
and $nn$. -/
def isRedexPair : SeqSym → SeqSym → Bool
  | .l, .lam | .r, .lam | .lam, .r | .rho, .r | .n, .n => true
  | _, _ => false

private theorem exists_headRed_iff_isRedexPair (a b : SeqSym) (t : Seq) :
    (∃ v, HeadRed (a :: b :: t) v) ↔ isRedexPair a b = true := by
  constructor
  · rintro ⟨_, hv⟩
    cases hv <;> rfl
  · intro h
    match a, b with
    | .l, .lam => exact ⟨.rho :: t, .l_lam t⟩
    | .r, .lam => exact ⟨t, .r_lam t⟩
    | .lam, .r => exact ⟨t, .lam_r t⟩
    | .rho, .r => exact ⟨.l :: t, .rho_r t⟩
    | .n, .n => exact ⟨t, .n_n t⟩
    | .l, .l | .l, .r | .l, .rho | .l, .n
    | .r, .l | .r, .r | .r, .rho | .r, .n
    | .lam, .l | .lam, .lam | .lam, .rho | .lam, .n
    | .rho, .l | .rho, .lam | .rho, .rho | .rho, .n
    | .n, .l | .n, .r | .n, .lam | .n, .rho => nomatch h

/-- Computable Boolean check deciding whether a sequence contains none of the five forbidden
adjacent pairs $l\lambda$, $r\lambda$, $\lambda r$, $\rho r$, and $nn$. -/
def isReducedBool : Seq → Bool
  | [] | [_] => true
  | a :: b :: t => !isRedexPair a b && isReducedBool (b :: t)

@[simp, grind =] theorem isReducedBool_nil : isReducedBool [] = true := rfl
@[simp, grind =] theorem isReducedBool_singleton (c : SeqSym) : isReducedBool [c] = true := rfl
@[simp, grind =] theorem isReducedBool_cons_cons (a b : SeqSym) (t : Seq) :
    isReducedBool (a :: b :: t) = (!isRedexPair a b && isReducedBool (b :: t)) := rfl

/-- Equivalence between `IsReduced` and the computable Boolean check `isReducedBool`. -/
theorem isReduced_iff_isReducedBool {s : Seq} : IsReduced s ↔ isReducedBool s = true := by
  induction s with
  | nil =>
    refine ⟨fun _ ↦ rfl, fun _ ↦ isReduced_iff.mpr fun _ ht ↦ ?_⟩
    have hlen := ht.two_le_length
    simp at hlen
  | cons a s ih =>
    cases s with
    | nil =>
      refine ⟨fun _ ↦ rfl, fun _ ↦ isReduced_iff.mpr fun _ ht ↦ ?_⟩
      have hlen := ht.two_le_length
      simp at hlen
    | cons b t =>
      rw [isReducedBool_cons_cons, Bool.and_eq_true, Bool.not_eq_true', ← ih]
      simp only [isReduced_iff]
      refine ⟨fun h ↦ ⟨?_, fun v hv ↦ h (a :: v) (hv.cons a)⟩, ?_⟩
      · by_contra hpair
        rw [Bool.not_eq_false] at hpair
        rcases (exists_headRed_iff_isRedexPair a b t).mpr hpair with ⟨v, hv⟩
        exact h v hv.to_immediateRed
      · rintro ⟨hpair, htail⟩ v hv
        rcases immediateRed_iff_headRed_or_cons.mp hv with hhead | ⟨_, _, v', hcons, _, hu'⟩
        · have htrue := (exists_headRed_iff_isRedexPair a b t).mp ⟨v, hhead⟩
          rw [hpair] at htrue
          exact Bool.false_ne_true htrue
        · cases hcons
          exact htail v' hu'

/-- Computable `DecidablePred` instance for `IsReduced`. -/
instance instDecidablePredIsReduced : DecidablePred IsReduced :=
  fun s ↦ decidable_of_iff (isReducedBool s = true) isReduced_iff_isReducedBool.symm

@[simp, grind .] theorem isReduced_nil : IsReduced [] := isReduced_iff_isReducedBool.mpr rfl
@[simp, grind .] theorem isReduced_singleton (c : SeqSym) : IsReduced [c] :=
  isReduced_iff_isReducedBool.mpr rfl

@[simp, grind =] theorem isReduced_cons_cons {a b : SeqSym} {t : Seq} :
    IsReduced (a :: b :: t) ↔ isRedexPair a b = false ∧ IsReduced (b :: t) := by
  rw [isReduced_iff_isReducedBool, isReduced_iff_isReducedBool, isReducedBool_cons_cons,
    Bool.and_eq_true, Bool.not_eq_true']

/-- Any prefix of a reduced sequence is reduced. -/
theorem IsReduced.of_append_left {u v : Seq} (h : IsReduced (u ++ v)) : IsReduced u :=
  isReduced_iff.mpr fun u' hu' ↦ isReduced_iff.mp h (u' ++ v) (hu'.append_right v)

/-- Any suffix of a reduced sequence is reduced. -/
theorem IsReduced.of_append_right {u v : Seq} (h : IsReduced (u ++ v)) : IsReduced v :=
  isReduced_iff.mpr fun v' hv' ↦ isReduced_iff.mp h (u ++ v') (hv'.append_left u)

/-- Removing the head symbol of a reduced sequence yields a reduced sequence. -/
theorem IsReduced.tail {c : SeqSym} {s : Seq} (h : IsReduced (c :: s)) : IsReduced s :=
  IsReduced.of_append_right (u := [c]) h

/-- The type $\mathsf{rseq}$ of reduced sequences over `SeqSym`. -/
abbrev RSeq : Type := {s : Seq // IsReduced s}

/-- The empty reduced sequence $\varepsilon \in \mathsf{rseq}$. -/
def epsRSeq : RSeq := ⟨[], isReduced_nil⟩

/-- Definitional unfolding of `epsRSeq`. -/
theorem epsRSeq_def : epsRSeq = ⟨[], isReduced_nil⟩ := rfl

@[simp, grind =] theorem coe_epsRSeq : (epsRSeq : Seq) = [] := rfl

/-- Embedding of a single alphabet symbol `c : SeqSym` as a one-element reduced sequence. -/
def SeqSym.toRSeq (c : SeqSym) : RSeq := ⟨[c], isReduced_singleton c⟩

@[simp, grind =] theorem SeqSym.coe_toRSeq (c : SeqSym) : (c.toRSeq : Seq) = [c] := rfl

/-- Multi-step sequence reduction $\overline{x} \rightsquigarrow \overline{y}$, defined as the
reflexive-transitive closure of `ImmediateRed`. -/
def ReducesTo : Seq → Seq → Prop := Relation.ReflTransGen ImmediateRed

/-- Definitional identification of `ReducesTo` with `Relation.ReflTransGen ImmediateRed`. -/
theorem reducesTo_def : ReducesTo = Relation.ReflTransGen ImmediateRed := rfl

@[simp] theorem reducesTo_refl (x : Seq) : ReducesTo x x := Relation.ReflTransGen.refl

/-- `Std.Refl` instance for `ReducesTo`. -/
instance instReflReducesTo : Std.Refl ReducesTo := ⟨reducesTo_refl⟩

/-- A single-step reduction `ImmediateRed x y` yields `ReducesTo x y`. -/
theorem ReducesTo.single {x y : Seq} (h : ImmediateRed x y) : ReducesTo x y :=
  Relation.ReflTransGen.single h

/-- Transitivity of multi-step sequence reduction. -/
theorem ReducesTo.trans {x y z : Seq} (h₁ : ReducesTo x y) (h₂ : ReducesTo y z) :
    ReducesTo x z := Relation.ReflTransGen.trans h₁ h₂

/-- Multi-step reduction is preserved under left concatenation. -/
theorem ReducesTo.append_left (z : Seq) {x y : Seq} (h : ReducesTo x y) :
    ReducesTo (z ++ x) (z ++ y) := by
  induction h with
  | refl => exact .refl
  | tail _ hstep ih => exact Relation.ReflTransGen.tail ih (hstep.append_left z)

/-- Multi-step reduction is preserved under right concatenation. -/
theorem ReducesTo.append_right (z : Seq) {x y : Seq} (h : ReducesTo x y) :
    ReducesTo (x ++ z) (y ++ z) := by
  induction h with
  | refl => exact .refl
  | tail _ hstep ih => exact Relation.ReflTransGen.tail ih (hstep.append_right z)

/-- Multi-step reduction is compatible with concatenation in both arguments. -/
theorem ReducesTo.append {x₁ y₁ x₂ y₂ : Seq} (h₁ : ReducesTo x₁ y₁) (h₂ : ReducesTo x₂ y₂) :
    ReducesTo (x₁ ++ x₂) (y₁ ++ y₂) :=
  (h₁.append_right x₂).trans (h₂.append_left y₁)

/-- Multi-step reduction is preserved under prepending a single symbol. -/
theorem ReducesTo.cons (c : SeqSym) {x y : Seq} (h : ReducesTo x y) :
    ReducesTo (c :: x) (c :: y) :=
  h.append_left [c]

/-- A reduced sequence reduces only to itself under `ReducesTo`. -/
theorem ReducesTo.eq_of_isReduced {x y : Seq} (hx : IsReduced x) (h : ReducesTo x y) : x = y :=
  Relation.eq_of_isNormalForm_of_reflTransGen hx h

/-- Under strict transitive closure (`Relation.TransGen ImmediateRed`, $\ge 1$ steps), an already
reduced sequence admits no reducts at all, explaining why $\rightsquigarrow$ (`ReducesTo`) must be
the reflexive-transitive closure `Relation.ReflTransGen ImmediateRed` ($\ge 0$ steps). -/
theorem not_transGen_immediateRed_of_isReduced {x y : Seq} (hx : IsReduced x) :
    ¬ Relation.TransGen ImmediateRed x y := by
  intro h
  rcases Relation.TransGen.head'_iff.mp h with ⟨z, hxz, _⟩
  exact isReduced_iff.mp hx z hxz

/-! ### 2. One-Step Diamond Repair, Confluence, Uniqueness, and Computable Reduction -/

/-- Counterexample showing that strict single-step diamond closure fails for `ImmediateRed`:
$l\lambda r$ steps in one step both to $\rho r$ and to $l$, yet $l$ is already reduced so no $w_3$
satisfies both $\rho r \rightsquigarrow' w_3$ and $l \rightsquigarrow' w_3$. -/
theorem not_exists_strict_immediateRed_diamond :
    ImmediateRed [.l, .lam, .r] [.rho, .r] ∧
      ImmediateRed [.l, .lam, .r] [.l] ∧
      ¬ ∃ w₃, ImmediateRed [.rho, .r] w₃ ∧ ImmediateRed [.l] w₃ := by
  refine ⟨.l_lam [] [.r], .lam_r [.l] [], ?_⟩
  rintro ⟨w₃, _, hl⟩
  exact isReduced_iff.mp (isReduced_singleton .l) w₃ hl

private theorem headRed_tail_diamond {c : SeqSym} {u w₁ v : Seq}
    (hhead : HeadRed (c :: u) w₁) (htail : ImmediateRed u v) :
    ∃ w₃, Relation.ReflGen ImmediateRed w₁ w₃ ∧ Relation.ReflGen ImmediateRed (c :: v) w₃ := by
  rcases immediateRed_iff_headRed_or_cons.mp htail with hhead₂ | ⟨_, _, t', rfl, rfl, ht⟩
  · cases hhead with
    | l_lam _ =>
        cases hhead₂ with
        | lam_r _ => exact ⟨.l :: _, .single (.rho_r [] _), .refl⟩
    | r_lam _ =>
        cases hhead₂ with
        | lam_r _ => exact ⟨.r :: _, .refl, .refl⟩
    | lam_r _ =>
        cases hhead₂ with
        | r_lam _ => exact ⟨.lam :: _, .refl, .refl⟩
    | rho_r _ =>
        cases hhead₂ with
        | r_lam _ => exact ⟨.rho :: _, .single (.l_lam [] _), .refl⟩
    | n_n _ =>
        cases hhead₂ with
        | n_n _ => exact ⟨.n :: _, .refl, .refl⟩
  · cases hhead with
    | l_lam _ => exact ⟨.rho :: t', .single (ht.cons .rho), .single (.l_lam [] t')⟩
    | r_lam _ => exact ⟨t', .single ht, .single (.r_lam [] t')⟩
    | lam_r _ => exact ⟨t', .single ht, .single (.lam_r [] t')⟩
    | rho_r _ => exact ⟨.l :: t', .single (ht.cons .l), .single (.rho_r [] t')⟩
    | n_n _ => exact ⟨t', .single ht, .single (.n_n [] t')⟩

private theorem reflGen_cons (c : SeqSym) {u v : Seq} (h : Relation.ReflGen ImmediateRed u v) :
    Relation.ReflGen ImmediateRed (c :: u) (c :: v) := by
  cases h with
  | refl => exact .refl
  | single hs => exact .single (hs.cons c)

/-- Repaired one-step diamond property for `ImmediateRed`: any two single-step reducts `w₁` and
`w₂` of `x` join in at most one step (`Relation.ReflGen ImmediateRed`). -/
theorem one_step_reflGen_diamond {x w₁ w₂ : Seq}
    (h₁ : ImmediateRed x w₁) (h₂ : ImmediateRed x w₂) :
    ∃ w₃, Relation.ReflGen ImmediateRed w₁ w₃ ∧ Relation.ReflGen ImmediateRed w₂ w₃ := by
  induction x generalizing w₁ w₂ with
  | nil =>
    have hlen := h₁.two_le_length
    simp at hlen
  | cons c u ih =>
    rcases immediateRed_iff_headRed_or_cons.mp h₁ with hhead₁ | ⟨_, _, v₁, hcons₁, rfl, hu₁⟩
    · rcases immediateRed_iff_headRed_or_cons.mp h₂ with hhead₂ | ⟨_, _, v₂, hcons₂, rfl, hu₂⟩
      · cases hhead₁.det hhead₂
        exact ⟨w₁, .refl, .refl⟩
      · cases hcons₂
        exact headRed_tail_diamond hhead₁ hu₂
    · cases hcons₁
      rcases immediateRed_iff_headRed_or_cons.mp h₂ with hhead₂ | ⟨_, _, v₂, hcons₂, rfl, hu₂⟩
      · rcases headRed_tail_diamond hhead₂ hu₁ with ⟨w₃, ha, hb⟩
        exact ⟨w₃, hb, ha⟩
      · cases hcons₂
        rcases ih hu₁ hu₂ with ⟨w₃, ha, hb⟩
        exact ⟨c :: w₃, reflGen_cons c ha, reflGen_cons c hb⟩

/-- Single-step sequence reduction `ImmediateRed` is locally confluent. -/
theorem isLocallyConfluent_immediateRed : Relation.IsLocallyConfluent ImmediateRed := by
  rw [Relation.isLocallyConfluent_iff]
  intro x w₁ w₂ h₁ h₂
  rcases one_step_reflGen_diamond h₁ h₂ with ⟨w₃, hw₁, hw₂⟩
  exact ⟨w₃, hw₁.to_reflTransGen, hw₂.to_reflTransGen⟩

/-- Single-step sequence reduction `ImmediateRed` is globally confluent. -/
theorem isConfluent_immediateRed : Relation.IsConfluent ImmediateRed :=
  Relation.isConfluent_of_isTerminating_of_isLocallyConfluent
    isTerminating_immediateRed isLocallyConfluent_immediateRed

/-- Uniqueness of reduced forms: if a sequence `x` reduces to two reduced sequences `y` and `z`,
then `y = z`. -/
theorem reducesTo_unique_of_isReduced {x y z : Seq}
    (hxy : ReducesTo x y) (hy : IsReduced y) (hxz : ReducesTo x z) (hz : IsReduced z) :
    y = z :=
  Relation.normalForm_unique_of_isConfluent isConfluent_immediateRed ⟨hxy, hy⟩ ⟨hxz, hz⟩

/-- Prepend a single symbol `c` to an already-reduced sequence, performing at most one head
reduction step. -/
def redCons : SeqSym → Seq → Seq
  | .l, .lam :: t => .rho :: t
  | .r, .lam :: t | .lam, .r :: t | .n, .n :: t => t
  | .rho, .r :: t => .l :: t
  | c, s => c :: s

private theorem reducesTo_redCons (c : SeqSym) (s : Seq) :
    ReducesTo (c :: s) (redCons c s) := by
  match c, s with
  | .l, .lam :: t => exact .single (.l_lam [] t)
  | .r, .lam :: t => exact .single (.r_lam [] t)
  | .lam, .r :: t => exact .single (.lam_r [] t)
  | .rho, .r :: t => exact .single (.rho_r [] t)
  | .n, .n :: t => exact .single (.n_n [] t)
  | .l, [] | .r, [] | .lam, [] | .rho, [] | .n, [] => exact .refl
  | .l, .l :: _ | .l, .r :: _ | .l, .rho :: _ | .l, .n :: _
  | .r, .l :: _ | .r, .r :: _ | .r, .rho :: _ | .r, .n :: _
  | .lam, .l :: _ | .lam, .lam :: _ | .lam, .rho :: _ | .lam, .n :: _
  | .rho, .l :: _ | .rho, .lam :: _ | .rho, .rho :: _ | .rho, .n :: _
  | .n, .l :: _ | .n, .r :: _ | .n, .lam :: _ | .n, .rho :: _ => exact .refl

private theorem isReduced_redCons {c : SeqSym} {s : Seq} (hs : IsReduced s) :
    IsReduced (redCons c s) := by
  cases s with
  | nil =>
      cases c <;> exact isReduced_singleton _
  | cons d t =>
      cases t with
      | nil =>
          match c, d with
          | .l, .l | .l, .r | .l, .lam | .l, .rho | .l, .n
          | .r, .l | .r, .r | .r, .lam | .r, .rho | .r, .n
          | .lam, .l | .lam, .r | .lam, .lam | .lam, .rho | .lam, .n
          | .rho, .l | .rho, .r | .rho, .lam | .rho, .rho | .rho, .n
          | .n, .l | .n, .r | .n, .lam | .n, .rho | .n, .n => decide
      | cons e u =>
          rcases isReduced_cons_cons.mp hs with ⟨hde, heu⟩
          match c, d with
          | .l, .lam =>
              cases e with
              | r => nomatch hde
              | l | lam | rho | n => exact isReduced_cons_cons.mpr ⟨rfl, heu⟩
          | .r, .lam | .lam, .r | .n, .n =>
              exact heu
          | .rho, .r =>
              cases e with
              | lam => nomatch hde
              | l | r | rho | n => exact isReduced_cons_cons.mpr ⟨rfl, heu⟩
          | .l, .l | .l, .r | .l, .rho | .l, .n
          | .r, .l | .r, .r | .r, .rho | .r, .n
          | .lam, .l | .lam, .lam | .lam, .rho | .lam, .n
          | .rho, .l | .rho, .lam | .rho, .rho | .rho, .n
          | .n, .l | .n, .r | .n, .lam | .n, .rho =>
              exact isReduced_cons_cons.mpr ⟨rfl, hs⟩

/-- Computable canonical normal-form reduction on `Seq`. -/
def redSeq : Seq → Seq
  | [] => []
  | c :: s => redCons c (redSeq s)

/-- For every sequence `x`, `redSeq x` is reduced. -/
theorem isReduced_redSeq (x : Seq) : IsReduced (redSeq x) := by
  induction x with | nil => exact isReduced_nil | cons _ _ ih => exact isReduced_redCons ih

/-- Every sequence `x` reduces to `redSeq x` under `ReducesTo`. -/
theorem reducesTo_redSeq (x : Seq) : ReducesTo x (redSeq x) := by
  induction x with
  | nil => exact .refl
  | cons c s ih => exact (ih.cons c).trans (reducesTo_redCons c (redSeq s))

/-- `redSeq x` is a normal form of `x` with respect to `ImmediateRed`. -/
theorem hasNormalForm_redSeq (x : Seq) : Relation.HasNormalForm ImmediateRed x (redSeq x) :=
  Relation.hasNormalForm_iff.mpr ⟨reducesTo_redSeq x, isReduced_redSeq x⟩

/-- A sequence `y` is a reduced reduct of `x` if and only if `y = redSeq x`. -/
theorem reducesTo_and_isReduced_iff_eq_redSeq {x y : Seq} :
    (ReducesTo x y ∧ IsReduced y) ↔ y = redSeq x :=
  ⟨fun ⟨hxy, hy⟩ ↦ reducesTo_unique_of_isReduced hxy hy (reducesTo_redSeq x) (isReduced_redSeq x),
    fun h ↦ h ▸ ⟨reducesTo_redSeq x, isReduced_redSeq x⟩⟩

/-- Compatibility between `isTerminating_immediateRed.normalForm` and `redSeq`. -/
theorem normalForm_immediateRed_eq_redSeq (x : Seq) :
    isTerminating_immediateRed.normalForm x = redSeq x :=
  reducesTo_and_isReduced_iff_eq_redSeq.mp
    (Relation.hasNormalForm_iff.mp (isTerminating_immediateRed.hasNormalForm_normalForm x))

/-- If `x` is already reduced, `redSeq x = x`. -/
theorem redSeq_eq_self {x : Seq} (hx : IsReduced x) : redSeq x = x :=
  (reducesTo_and_isReduced_iff_eq_redSeq.mp ⟨.refl, hx⟩).symm

/-- Multi-step reduction preserves `redSeq`. -/
theorem redSeq_eq_of_reducesTo {x y : Seq} (h : ReducesTo x y) : redSeq x = redSeq y :=
  (reducesTo_and_isReduced_iff_eq_redSeq.mp
    ⟨h.trans (reducesTo_redSeq y), isReduced_redSeq y⟩).symm

/-- Single-step reduction preserves `redSeq`. -/
theorem redSeq_eq_of_immediateRed {x y : Seq} (h : ImmediateRed x y) : redSeq x = redSeq y :=
  redSeq_eq_of_reducesTo (.single h)

@[simp, grind =] theorem redSeq_nil : redSeq [] = [] := rfl
@[simp, grind =] theorem redSeq_singleton (c : SeqSym) : redSeq [c] = [c] := by cases c <;> rfl
@[simp, grind =] theorem redSeq_l_lam_cons (s : Seq) :
    redSeq (.l :: .lam :: s) = redSeq (.rho :: s) := redSeq_eq_of_immediateRed (.l_lam [] s)
@[simp, grind =] theorem redSeq_r_lam_cons (s : Seq) :
    redSeq (.r :: .lam :: s) = redSeq s := redSeq_eq_of_immediateRed (.r_lam [] s)
@[simp, grind =] theorem redSeq_lam_r_cons (s : Seq) :
    redSeq (.lam :: .r :: s) = redSeq s := redSeq_eq_of_immediateRed (.lam_r [] s)
@[simp, grind =] theorem redSeq_rho_r_cons (s : Seq) :
    redSeq (.rho :: .r :: s) = redSeq (.l :: s) := redSeq_eq_of_immediateRed (.rho_r [] s)
@[simp, grind =] theorem redSeq_n_n_cons (s : Seq) :
    redSeq (.n :: .n :: s) = redSeq s := redSeq_eq_of_immediateRed (.n_n [] s)

/-- Concrete evaluation $\mathsf{red}(l\lambda) = \rho$. -/
theorem redSeq_l_lam : redSeq [.l, .lam] = [.rho] := rfl
/-- Concrete evaluation $\mathsf{red}(r\lambda) = \varepsilon$. -/
theorem redSeq_r_lam : redSeq [.r, .lam] = [] := rfl
/-- Concrete evaluation $\mathsf{red}(\lambda r) = \varepsilon$. -/
theorem redSeq_lam_r : redSeq [.lam, .r] = [] := rfl
/-- Concrete evaluation $\mathsf{red}(\rho r) = l$. -/
theorem redSeq_rho_r : redSeq [.rho, .r] = [.l] := rfl
/-- Concrete evaluation $\mathsf{red}(nn) = \varepsilon$. -/
theorem redSeq_n_n : redSeq [.n, .n] = [] := rfl

@[simp, grind =] theorem redSeq_redSeq (x : Seq) : redSeq (redSeq x) = redSeq x :=
  redSeq_eq_self (isReduced_redSeq x)
@[simp, grind =] theorem redSeq_coe (x : RSeq) : redSeq x.val = x.val := redSeq_eq_self x.2

/-- Computable canonical reduction $\mathsf{red} : \mathsf{seq} \to \mathsf{rseq}$ sending each
sequence to its unique reduced normal form. -/
def red (x : Seq) : RSeq := ⟨redSeq x, isReduced_redSeq x⟩

/-- Definitional unfolding of `red`. -/
theorem red_def (x : Seq) : red x = ⟨redSeq x, isReduced_redSeq x⟩ := rfl

@[simp, grind =] theorem coe_red (x : Seq) : (red x : Seq) = redSeq x := rfl
@[simp, grind =] theorem red_nil : red [] = epsRSeq := rfl
@[simp, grind =] theorem red_singleton (c : SeqSym) : red [c] = c.toRSeq :=
  Subtype.ext (redSeq_singleton c)
@[simp, grind =] theorem red_redSeq (x : Seq) : red (redSeq x) = red x :=
  Subtype.ext (redSeq_redSeq x)
@[simp, grind =] theorem red_coe (x : RSeq) : red x.val = x := Subtype.ext (redSeq_coe x)

/-- A sequence `x` reduces to a reduced sequence `y : RSeq` if and only if `red x = y`. -/
theorem reducesTo_iff_red_eq (x : Seq) (y : RSeq) : ReducesTo x y.val ↔ red x = y :=
  ⟨fun h ↦ Subtype.ext (reducesTo_and_isReduced_iff_eq_redSeq.mp ⟨h, y.2⟩).symm,
    fun h ↦ h ▸ reducesTo_redSeq x⟩

@[simp, grind =] theorem redSeq_append_left (z w : Seq) :
    redSeq (redSeq z ++ w) = redSeq (z ++ w) :=
  (redSeq_eq_of_reducesTo ((reducesTo_redSeq z).append_right w)).symm

@[simp, grind =] theorem redSeq_append_right (z w : Seq) :
    redSeq (z ++ redSeq w) = redSeq (z ++ w) :=
  (redSeq_eq_of_reducesTo ((reducesTo_redSeq w).append_left z)).symm

/-- Concatenation compatibility for `redSeq`:
$\mathsf{red}(\overline{zw}) =
\mathsf{red}(\mathsf{red}(\overline{z})\mathsf{red}(\overline{w}))$. -/
theorem redSeq_append_redSeq (z w : Seq) : redSeq (z ++ w) = redSeq (redSeq z ++ redSeq w) :=
  redSeq_eq_of_reducesTo ((reducesTo_redSeq z).append (reducesTo_redSeq w))

@[simp, grind =] theorem red_append_left (z w : Seq) : red (redSeq z ++ w) = red (z ++ w) :=
  Subtype.ext (redSeq_append_left z w)
@[simp, grind =] theorem red_append_right (z w : Seq) : red (z ++ redSeq w) = red (z ++ w) :=
  Subtype.ext (redSeq_append_right z w)

/-- Concatenation compatibility for `red` on `RSeq`:
$\mathsf{red}(\overline{zw}) =
\mathsf{red}(\mathsf{red}(\overline{z})\mathsf{red}(\overline{w}))$. -/
theorem red_append_red (z w : Seq) : red (z ++ w) = red ((red z).val ++ (red w).val) :=
  Subtype.ext (redSeq_append_redSeq z w)

/-! ### 3. Group-Word Embedding, Cancellation on Reduced Sequences, and Replacement -/

private inductive GroupGen : Type | a | aInv | b | bInv | s deriving DecidableEq

private def GroupGen.inv : GroupGen → GroupGen
  | .a => .aInv | .aInv => .a | .b => .bInv | .bInv => .b | .s => .s

private theorem GroupGen.inv_inv (g : GroupGen) : g.inv.inv = g := by cases g <;> rfl

private def gcons (g : GroupGen) : List GroupGen → List GroupGen
  | [] => [g] | h :: t => if g.inv = h then t else g :: h :: t

private def IsGroupReduced : List GroupGen → Prop
  | [] | [_] => True | g :: h :: t => g.inv ≠ h ∧ IsGroupReduced (h :: t)

private theorem IsGroupReduced.tail {g : GroupGen} {w : List GroupGen}
    (hw : IsGroupReduced (g :: w)) : IsGroupReduced w := by
  cases w with | nil => trivial | cons _ _ => exact hw.2

private theorem isGroupReduced_gcons {g : GroupGen} {w : List GroupGen}
    (hw : IsGroupReduced w) : IsGroupReduced (gcons g w) := by
  cases w with
  | nil => trivial
  | cons _ _ =>
    dsimp [gcons]
    split_ifs with hgh
    · exact hw.tail
    · exact ⟨hgh, hw⟩

private theorem gcons_gcons_inv {g : GroupGen} {w : List GroupGen}
    (hw : IsGroupReduced w) : gcons g (gcons g.inv w) = w := by
  cases w with
  | nil => simp [gcons]
  | cons h t =>
    dsimp [gcons]
    rw [g.inv_inv]
    split_ifs with hgh
    · subst hgh
      cases t with
      | nil => rfl
      | cons _ _ =>
        dsimp [gcons]
        simp only [hw.1, ↓reduceIte]
    · dsimp [gcons]
      simp only [↓reduceIte]

private def gred : List GroupGen → List GroupGen
  | [] => [] | g :: t => gcons g (gred t)

private theorem isGroupReduced_gred (w : List GroupGen) : IsGroupReduced (gred w) := by
  induction w with | nil => trivial | cons _ _ ih => exact isGroupReduced_gcons ih

private theorem gred_eq_self {w : List GroupGen} (hw : IsGroupReduced w) : gred w = w := by
  induction w with
  | nil => rfl
  | cons g t ih => cases t with
    | nil => rfl
    | cons h u =>
      change gcons g (gred (h :: u)) = g :: h :: u
      rw [ih hw.2]
      dsimp [gcons]
      simp only [hw.1, ↓reduceIte]

private theorem gred_gcons_append (g : GroupGen) (u v : List GroupGen) :
    gred (gcons g u ++ v) = gcons g (gred (u ++ v)) := by
  cases u with
  | nil => rfl
  | cons h t =>
    dsimp [gcons]
    split_ifs with hgh
    · subst hgh
      exact (gcons_gcons_inv (isGroupReduced_gred (t ++ v))).symm
    · rfl

private theorem gred_append_left (u v : List GroupGen) : gred (gred u ++ v) = gred (u ++ v) := by
  induction u with
  | nil => rfl
  | cons _ _ ih =>
    rw [gred, gred_gcons_append, ih]
    rfl

private theorem gred_append_right (u v : List GroupGen) : gred (u ++ gred v) = gred (u ++ v) := by
  induction u with
  | nil => exact gred_eq_self (isGroupReduced_gred v)
  | cons _ _ ih =>
    dsimp [gred]
    rw [ih]

private def gmul (u v : List GroupGen) : List GroupGen := gred (u ++ v)

private theorem gmul_assoc (u v w : List GroupGen) :
    gmul (gmul u v) w = gmul u (gmul v w) := by
  dsimp [gmul]
  rw [gred_append_left, List.append_assoc, ← gred_append_right]

private def ginv : List GroupGen → List GroupGen
  | [] => [] | g :: t => ginv t ++ [g.inv]

private theorem gmul_ginv_right (u : List GroupGen) : gmul u (ginv u) = [] := by
  induction u with
  | nil => rfl
  | cons g t ih =>
    change gred (t ++ ginv t) = [] at ih
    dsimp [gmul, ginv, gred]
    rw [← List.append_assoc, ← gred_append_left, ih]
    simp [gred, gcons]

private theorem gmul_ginv_left (u : List GroupGen) : gmul (ginv u) u = [] := by
  induction u with
  | nil => rfl
  | cons g t ih =>
    dsimp [gmul, ginv]
    rw [List.append_assoc, ← gred_append_right]
    have hstep : gred ([g.inv] ++ (g :: t)) = gred t := by
      dsimp [gred]
      simpa [g.inv_inv] using gcons_gcons_inv (g := g.inv) (isGroupReduced_gred t)
    rw [hstep, gred_append_right]
    exact ih

private theorem gmul_nil_right {u : List GroupGen} (hu : IsGroupReduced u) : gmul u [] = u := by
  dsimp [gmul]
  rw [List.append_nil]
  exact gred_eq_self hu

private theorem gmul_nil_left {u : List GroupGen} (hu : IsGroupReduced u) : gmul [] u = u :=
  gred_eq_self hu

private def symToGroup : SeqSym → List GroupGen
  | .l => [.a] | .r => [.b] | .lam => [.bInv] | .rho => [.a, .bInv] | .n => [.s]

private def rawGroupWord : Seq → List GroupGen
  | [] => [] | c :: s => symToGroup c ++ rawGroupWord s

private theorem rawGroupWord_append (u v : Seq) :
    rawGroupWord (u ++ v) = rawGroupWord u ++ rawGroupWord v := by
  induction u with
  | nil => rfl
  | cons _ _ ih =>
    dsimp [rawGroupWord]
    rw [ih, List.append_assoc]

private def toGroupWord (s : Seq) : List GroupGen := gred (rawGroupWord s)

private theorem toGroupWord_append (u v : Seq) :
    toGroupWord (u ++ v) = gmul (toGroupWord u) (toGroupWord v) := by
  dsimp [toGroupWord, gmul]
  rw [gred_append_left, gred_append_right, rawGroupWord_append]

private theorem gred_rawGroupWord_mid (x a b y : Seq)
    (hab : gred (rawGroupWord a) = gred (rawGroupWord b)) :
    toGroupWord (x ++ a ++ y) = toGroupWord (x ++ b ++ y) := by
  simp only [toGroupWord, rawGroupWord_append, List.append_assoc]
  rw [← gred_append_right (rawGroupWord x), ← gred_append_left (rawGroupWord a), hab,
    gred_append_left, gred_append_right]

private theorem toGroupWord_eq_of_immediateRed {u v : Seq} (h : ImmediateRed u v) :
    toGroupWord u = toGroupWord v := by
  cases h with
  | l_lam x y => exact gred_rawGroupWord_mid x [.l, .lam] [.rho] y rfl
  | r_lam x y => simpa using gred_rawGroupWord_mid x [.r, .lam] [] y rfl
  | lam_r x y => simpa using gred_rawGroupWord_mid x [.lam, .r] [] y rfl
  | rho_r x y => exact gred_rawGroupWord_mid x [.rho, .r] [.l] y rfl
  | n_n x y => simpa using gred_rawGroupWord_mid x [.n, .n] [] y rfl

private theorem toGroupWord_eq_of_reducesTo {u v : Seq} (h : ReducesTo u v) :
    toGroupWord u = toGroupWord v := by
  induction h with
  | refl => rfl
  | tail _ hstep ih => exact ih.trans (toGroupWord_eq_of_immediateRed hstep)

private theorem toGroupWord_redSeq (u : Seq) : toGroupWord (redSeq u) = toGroupWord u :=
  (toGroupWord_eq_of_reducesTo (reducesTo_redSeq u)).symm

private theorem isGroupReduced_rawGroupWord {x : Seq} (hx : IsReduced x) :
    IsGroupReduced (rawGroupWord x) := by
  induction x with
  | nil => trivial
  | cons c s ih => cases s with
    | nil => cases c <;> simp [rawGroupWord, symToGroup, IsGroupReduced, GroupGen.inv]
    | cons d t =>
      rcases isReduced_cons_cons.mp hx with ⟨hpair, hdt⟩
      have ih_dt := ih hdt
      match c, d with
      | .l, .lam | .r, .lam | .lam, .r | .rho, .r | .n, .n => nomatch hpair
      | .l, .l | .l, .r | .l, .rho | .l, .n
      | .r, .l | .r, .r | .r, .rho | .r, .n
      | .lam, .l | .lam, .lam | .lam, .rho | .lam, .n
      | .rho, .l | .rho, .lam | .rho, .rho | .rho, .n
      | .n, .l | .n, .r | .n, .lam | .n, .rho =>
          simp_all [rawGroupWord, symToGroup, IsGroupReduced, GroupGen.inv]

private theorem toGroupWord_eq_rawGroupWord {x : Seq} (hx : IsReduced x) :
    toGroupWord x = rawGroupWord x := gred_eq_self (isGroupReduced_rawGroupWord hx)

private def decodeGroupWord : List GroupGen → Seq
  | [] => []
  | .a :: .bInv :: t => .rho :: decodeGroupWord t
  | .a :: t => .l :: decodeGroupWord t
  | .aInv :: t => decodeGroupWord t
  | .b :: t => .r :: decodeGroupWord t
  | .bInv :: t => .lam :: decodeGroupWord t
  | .s :: t => .n :: decodeGroupWord t

private theorem decodeGroupWord_rawGroupWord {x : Seq} (hx : IsReduced x) :
    decodeGroupWord (rawGroupWord x) = x := by
  induction x with
  | nil => rfl
  | cons c s ih => cases s with
    | nil => cases c <;> rfl
    | cons d t =>
      rcases isReduced_cons_cons.mp hx with ⟨hpair, hdt⟩
      have ih_dt := ih hdt
      match c, d with
      | .l, .lam | .r, .lam | .lam, .r | .rho, .r | .n, .n => nomatch hpair
      | .l, .l | .l, .r | .l, .rho | .l, .n
      | .r, .l | .r, .r | .r, .rho | .r, .n
      | .lam, .l | .lam, .lam | .lam, .rho | .lam, .n
      | .rho, .l | .rho, .lam | .rho, .rho | .rho, .n
      | .n, .l | .n, .r | .n, .lam | .n, .rho =>
          simp_all [rawGroupWord, symToGroup, decodeGroupWord]

private theorem rawGroupWord_mul_eq {a b : Seq} (ha : IsReduced a) (hb : IsReduced b) :
    gmul (rawGroupWord a) (rawGroupWord b) = toGroupWord (redSeq (a ++ b)) := by
  rw [← toGroupWord_eq_rawGroupWord ha, ← toGroupWord_eq_rawGroupWord hb,
    ← toGroupWord_append, toGroupWord_redSeq]

private theorem eq_of_rawGroupWord_eq {x y : Seq} (hx : IsReduced x) (hy : IsReduced y)
    (h : rawGroupWord x = rawGroupWord y) : x = y := by
  rw [← decodeGroupWord_rawGroupWord hx, h, decodeGroupWord_rawGroupWord hy]

/-- Right cancellation on reduced sequences: for reduced sequences `x`, `y`, and `w`,
`redSeq (x ++ w) = redSeq (y ++ w)` if and only if `x = y`. -/
theorem redSeq_append_eq_iff_of_isReduced {x y w : Seq}
    (hx : IsReduced x) (hy : IsReduced y) (hw : IsReduced w) :
    redSeq (x ++ w) = redSeq (y ++ w) ↔ x = y := by
  refine ⟨fun h ↦ eq_of_rawGroupWord_eq hx hy ?_, fun h ↦ h ▸ rfl⟩
  have hgw : gmul (rawGroupWord x) (rawGroupWord w) = gmul (rawGroupWord y) (rawGroupWord w) := by
    rw [rawGroupWord_mul_eq hx hw, h, ← rawGroupWord_mul_eq hy hw]
  calc
    rawGroupWord x = gmul (gmul (rawGroupWord x) (rawGroupWord w)) (ginv (rawGroupWord w)) := by
      rw [gmul_assoc, gmul_ginv_right, gmul_nil_right (isGroupReduced_rawGroupWord hx)]
    _ = gmul (gmul (rawGroupWord y) (rawGroupWord w)) (ginv (rawGroupWord w)) := by rw [hgw]
    _ = rawGroupWord y := by
      rw [gmul_assoc, gmul_ginv_right, gmul_nil_right (isGroupReduced_rawGroupWord hy)]

/-- Right cancellation on `RSeq`: for `x, y, w : RSeq`,
`red (x.val ++ w.val) = red (y.val ++ w.val) ↔ x = y`. -/
theorem red_append_eq_iff (x y w : RSeq) :
    red (x.val ++ w.val) = red (y.val ++ w.val) ↔ x = y := by
  rw [Subtype.ext_iff, Subtype.ext_iff, coe_red, coe_red]
  exact redSeq_append_eq_iff_of_isReduced x.2 y.2 w.2

/-- Left cancellation on reduced sequences: for reduced sequences `w`, `x`, and `y`,
`redSeq (w ++ x) = redSeq (w ++ y)` if and only if `x = y`. -/
theorem redSeq_append_eq_iff_left_of_isReduced {w x y : Seq}
    (hw : IsReduced w) (hx : IsReduced x) (hy : IsReduced y) :
    redSeq (w ++ x) = redSeq (w ++ y) ↔ x = y := by
  refine ⟨fun h ↦ eq_of_rawGroupWord_eq hx hy ?_, fun h ↦ h ▸ rfl⟩
  have hgw : gmul (rawGroupWord w) (rawGroupWord x) = gmul (rawGroupWord w) (rawGroupWord y) := by
    rw [rawGroupWord_mul_eq hw hx, h, ← rawGroupWord_mul_eq hw hy]
  calc
    rawGroupWord x = gmul (ginv (rawGroupWord w)) (gmul (rawGroupWord w) (rawGroupWord x)) := by
      rw [← gmul_assoc, gmul_ginv_left, gmul_nil_left (isGroupReduced_rawGroupWord hx)]
    _ = gmul (ginv (rawGroupWord w)) (gmul (rawGroupWord w) (rawGroupWord y)) := by rw [hgw]
    _ = rawGroupWord y := by
      rw [← gmul_assoc, gmul_ginv_left, gmul_nil_left (isGroupReduced_rawGroupWord hy)]

/-- Left cancellation on `RSeq`: for `w, x, y : RSeq`,
`red (w.val ++ x.val) = red (w.val ++ y.val) ↔ x = y`. -/
theorem red_append_eq_iff_left (w x y : RSeq) :
    red (w.val ++ x.val) = red (w.val ++ y.val) ↔ x = y := by
  rw [Subtype.ext_iff, Subtype.ext_iff, coe_red, coe_red]
  exact redSeq_append_eq_iff_left_of_isReduced w.2 x.2 y.2

/-- Suffix-replacement invariance for `redSeq`: if `redSeq (z₁ ++ w) = redSeq (z₂ ++ w)`, then
`redSeq (z₁ ++ y) = redSeq (z₂ ++ y)` for every sequence `y`. -/
theorem redSeq_append_congr_left {z₁ z₂ w : Seq}
    (h : redSeq (z₁ ++ w) = redSeq (z₂ ++ w)) (y : Seq) :
    redSeq (z₁ ++ y) = redSeq (z₂ ++ y) := by
  have hred : redSeq (redSeq z₁ ++ redSeq w) = redSeq (redSeq z₂ ++ redSeq w) := by
    rw [← redSeq_append_redSeq, ← redSeq_append_redSeq, h]
  have hz : redSeq z₁ = redSeq z₂ :=
    (redSeq_append_eq_iff_of_isReduced
      (isReduced_redSeq z₁) (isReduced_redSeq z₂) (isReduced_redSeq w)).mp hred
  rw [redSeq_append_redSeq z₁ y, hz, ← redSeq_append_redSeq z₂ y]

/-- Right cancellation up to `redSeq` on arbitrary sequences: if
`redSeq (z₁ ++ w) = redSeq (z₂ ++ w)`, then `redSeq z₁ = redSeq z₂`. -/
theorem redSeq_eq_of_redSeq_append_eq {z₁ z₂ w : Seq}
    (h : redSeq (z₁ ++ w) = redSeq (z₂ ++ w)) : redSeq z₁ = redSeq z₂ := by
  simpa using redSeq_append_congr_left h []

/-- Suffix-replacement invariance for `red` on `RSeq`: if `red (z₁ ++ w) = red (z₂ ++ w)`, then
`red (z₁ ++ y) = red (z₂ ++ y)` for every sequence `y`. -/
theorem red_append_congr_left {z₁ z₂ w : Seq}
    (h : red (z₁ ++ w) = red (z₂ ++ w)) (y : Seq) : red (z₁ ++ y) = red (z₂ ++ y) :=
  Subtype.ext (redSeq_append_congr_left (congrArg Subtype.val h) y)

/-! ### 4. Extended Alphabet $\mathsf{seq}^*$ -/

/-- Extended alphabet $\{l, r, \lambda, \rho, n, \varepsilon\}$ including an explicit empty-step
symbol `eps` for iterated sequence-shift operators. -/
inductive SeqStarSym : Type
  | l | r | lam | rho | n | eps
  deriving DecidableEq, Repr

/-- Finite sequences $\mathsf{seq}^*$ over the extended alphabet `SeqStarSym`. -/
abbrev SeqStar : Type := List SeqStarSym

/-- The empty extended sequence $\varepsilon^* \in \mathsf{seq}^*$. -/
def epsSeqStar : SeqStar := []

/-- Definitional unfolding of `epsSeqStar`. -/
theorem epsSeqStar_def : epsSeqStar = [] := rfl

@[simp, grind =] theorem epsSeqStar_eq_nil : epsSeqStar = [] := rfl

/-- Interpretation of an extended symbol `c : SeqStarSym` as a sequence in `Seq`, sending `.eps`
to `[]` and each symbol in $\{l, r, \lambda, \rho, n\}$ to its singleton list. -/
def SeqStarSym.toSeq : SeqStarSym → Seq
  | .l => [.l] | .r => [.r] | .lam => [.lam] | .rho => [.rho] | .n => [.n] | .eps => []

@[simp, grind =] theorem SeqStarSym.toSeq_l : SeqStarSym.l.toSeq = [.l] := rfl
@[simp, grind =] theorem SeqStarSym.toSeq_r : SeqStarSym.r.toSeq = [.r] := rfl
@[simp, grind =] theorem SeqStarSym.toSeq_lam : SeqStarSym.lam.toSeq = [.lam] := rfl
@[simp, grind =] theorem SeqStarSym.toSeq_rho : SeqStarSym.rho.toSeq = [.rho] := rfl
@[simp, grind =] theorem SeqStarSym.toSeq_n : SeqStarSym.n.toSeq = [.n] := rfl
@[simp, grind =] theorem SeqStarSym.toSeq_eps : SeqStarSym.eps.toSeq = [] := rfl

/-- Every extended symbol `c : SeqStarSym` maps to a reduced sequence under `SeqStarSym.toSeq`. -/
@[simp, grind .] theorem isReduced_toSeq (c : SeqStarSym) : IsReduced c.toSeq := by
  cases c <;> simp

/-- Interpretation of an extended symbol `c : SeqStarSym` directly in `RSeq`. -/
def SeqStarSym.toRSeq (c : SeqStarSym) : RSeq := ⟨c.toSeq, isReduced_toSeq c⟩

/-- Definitional unfolding of `SeqStarSym.toRSeq`. -/
theorem SeqStarSym.toRSeq_def (c : SeqStarSym) : c.toRSeq = ⟨c.toSeq, isReduced_toSeq c⟩ := rfl

@[simp, grind =] theorem SeqStarSym.coe_toRSeq (c : SeqStarSym) : (c.toRSeq : Seq) = c.toSeq := rfl
@[simp, grind =] theorem SeqStarSym.toRSeq_eps : SeqStarSym.eps.toRSeq = epsRSeq := rfl

end Papers.arxiv_2409_10418
