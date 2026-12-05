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

public import Papers.arxiv_2409_08942.Defs

/-!
# Faithful Equivalence, Canonical Faithful Reducts, and Sequence Polarity

Double-negation faithful equivalence (`FaithfulStep`, `FaithfulEquiv`, `instSetoidLericoneSeq`,
`LericoneQuot`, `Lrn.FaithfulEquiv`, `instSetoidLrn`, `LrnQuot`), canonical faithful reducts
(`LericoneSeq.faithfulReduct`, `Lrn.faithfulReduct`) characterizing faithful equivalence by
syntactic equality of reducts (`faithfulEquiv_iff_faithfulReduct_eq`), and $c$-free lericone
polarity (`Polarity`, `Lrn.polarity`, `Lrn.isPos`, `Lrn.IsPositive`, `Lrn.IsNegative`) with
double-negation and faithful-equivalence invariance (`Lrn.polarity_append_n_n`,
`Lrn.FaithfulEquiv.polarity_eq`) under standard Lean axioms.

## Main declarations

- `Papers.arxiv_2409_08942.FaithfulStep`, `Papers.arxiv_2409_08942.FaithfulEquiv`,
  `Papers.arxiv_2409_08942.instSetoidLericoneSeq`, `Papers.arxiv_2409_08942.LericoneQuot`.
- `Papers.arxiv_2409_08942.LericoneSeq.hasNN`,
  `Papers.arxiv_2409_08942.LericoneSeq.faithfulReduct`,
  `Papers.arxiv_2409_08942.faithfulEquiv_iff_faithfulReduct_eq`,
  `Papers.arxiv_2409_08942.instDecidableRelFaithfulEquiv`.
- `Papers.arxiv_2409_08942.Lrn.FaithfulEquiv`,
  `Papers.arxiv_2409_08942.Lrn.faithfulReduct`,
  `Papers.arxiv_2409_08942.instSetoidLrn`,
  `Papers.arxiv_2409_08942.LrnQuot`,
  `Papers.arxiv_2409_08942.Lrn.FaithfulEquiv.append_right`.
- `Papers.arxiv_2409_08942.Polarity`, `Papers.arxiv_2409_08942.Lrn.polarity`,
  `Papers.arxiv_2409_08942.Lrn.isPos`, `Papers.arxiv_2409_08942.Lrn.IsPositive`,
  `Papers.arxiv_2409_08942.Lrn.IsNegative`, `Papers.arxiv_2409_08942.Lrn.polarity_append_n_n`,
  `Papers.arxiv_2409_08942.Lrn.FaithfulEquiv.polarity_eq`.

## Source correspondence

Formalizes faithful equivalence, canonical reducts, and sequence polarity from Shawn Standefer,
Shay Allen Logan, and Thomas Macaulay Ferguson, *Topics, Non-Uniform Substitutions, and Variable
Sharing* (`arXiv:2409.08942v1`, `main.tex`):

- Definition 10 (`main.tex` lines 401–403): `FaithfulStep`, `FaithfulEquiv`,
  `instSetoidLericoneSeq`, `LericoneQuot`, `Lrn.FaithfulEquiv`, `instSetoidLrn`, `LrnQuot`.
- Definition 17 & Lemma 22 (`main.tex` lines 618–627, 908–910): `Polarity`, `Lrn.polarity`,
  `Lrn.isPos`, `Lrn.IsPositive`, `Lrn.IsNegative`, `Lrn.polarity_append_n_n`,
  `Lrn.isPositive_append_n_n_iff`, `Lrn.isNegative_append_n_n_iff`,
  `Lrn.FaithfulEquiv.polarity_eq`.
- Definition 28 & Lemma 25 (, `main.tex` lines 1106–1114):
  `LericoneSeq.faithfulReduct`, `faithfulEquiv_iff_faithfulReduct_eq`, `Lrn.faithfulReduct`,
  `Lrn.faithfulEquiv_iff_faithfulReduct_eq`.

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2409_08942

open RelevantLogic RelevantLogic.RelevantFormula

/-! ### Faithful Equivalence (`~`) and Canonical Faithful Reducts (`ρ`) -/

/-- One-step double-negation reduction $\sim'$ on $\mathsf{LRCN}$, relating every pair of the form
$\langle \overline{x}nn\overline{y}, \overline{x}\overline{y} \rangle$. -/
inductive FaithfulStep : LericoneSeq → LericoneSeq → Prop
  /-- Elide an adjacent negation pair $nn$ between prefix `x : Lrn` and suffix `y`. -/
  | intro (x : Lrn) (y : LericoneSeq) : FaithfulStep (x.prepend (.n (.n y))) (x.prepend y)

namespace FaithfulStep

theorem head (y : LericoneSeq) : FaithfulStep (.n (.n y)) y := FaithfulStep.intro .eps y

theorem l {s t : LericoneSeq} (h : FaithfulStep s t) : FaithfulStep (.l s) (.l t) := by
  rcases h with ⟨x, y⟩; exact FaithfulStep.intro (.l x) y

theorem r {s t : LericoneSeq} (h : FaithfulStep s t) : FaithfulStep (.r s) (.r t) := by
  rcases h with ⟨x, y⟩; exact FaithfulStep.intro (.r x) y

theorem n {s t : LericoneSeq} (h : FaithfulStep s t) : FaithfulStep (.n s) (.n t) := by
  rcases h with ⟨x, y⟩; exact FaithfulStep.intro (.n x) y

end FaithfulStep

/-- Faithful equivalence relation $\sim$ on $\mathsf{LRCN}$ (`Relation.EqvGen FaithfulStep`). -/
def FaithfulEquiv (x y : LericoneSeq) : Prop := Relation.EqvGen FaithfulStep x y

lemma faithfulEquiv_def (x y : LericoneSeq) :
    FaithfulEquiv x y = Relation.EqvGen FaithfulStep x y := rfl

namespace FaithfulEquiv

@[refl] theorem refl (x : LericoneSeq) : FaithfulEquiv x x := Relation.EqvGen.refl x

@[symm] theorem symm {x y : LericoneSeq} (h : FaithfulEquiv x y) : FaithfulEquiv y x :=
  Relation.EqvGen.symm _ _ h

@[trans] theorem trans {x y z : LericoneSeq}
    (h₁ : FaithfulEquiv x y) (h₂ : FaithfulEquiv y z) : FaithfulEquiv x z :=
  Relation.EqvGen.trans _ _ _ h₁ h₂

theorem of_step {x y : LericoneSeq} (h : FaithfulStep x y) : FaithfulEquiv x y :=
  Relation.EqvGen.rel _ _ h

theorem n_n (y : LericoneSeq) : FaithfulEquiv (.n (.n y)) y := of_step (.head y)

theorem l {x y : LericoneSeq} (h : FaithfulEquiv x y) : FaithfulEquiv (.l x) (.l y) := by
  induction h with
  | rel _ _ hs => exact of_step hs.l
  | refl _ => exact .refl _
  | symm _ _ _ ih => exact ih.symm
  | trans _ _ _ _ _ ih₁ ih₂ => exact ih₁.trans ih₂

theorem r {x y : LericoneSeq} (h : FaithfulEquiv x y) : FaithfulEquiv (.r x) (.r y) := by
  induction h with
  | rel _ _ hs => exact of_step hs.r
  | refl _ => exact .refl _
  | symm _ _ _ ih => exact ih.symm
  | trans _ _ _ _ _ ih₁ ih₂ => exact ih₁.trans ih₂

theorem n {x y : LericoneSeq} (h : FaithfulEquiv x y) : FaithfulEquiv (.n x) (.n y) := by
  induction h with
  | rel _ _ hs => exact of_step hs.n
  | refl _ => exact .refl _
  | symm _ _ _ ih => exact ih.symm
  | trans _ _ _ _ _ ih₁ ih₂ => exact ih₁.trans ih₂

theorem prepend (z : Lrn) {x y : LericoneSeq} (h : FaithfulEquiv x y) :
    FaithfulEquiv (z.prepend x) (z.prepend y) := by
  induction z with
  | eps => exact h
  | l _ ih => exact ih.l
  | r _ ih => exact ih.r
  | n _ ih => exact ih.n

theorem isCFree_eq {x y : LericoneSeq} (h : FaithfulEquiv x y) : x.isCFree = y.isCFree := by
  induction h with
  | rel _ _ hs => rcases hs with ⟨_, _⟩; simp
  | refl _ => rfl
  | symm _ _ _ ih => exact ih.symm
  | trans _ _ _ _ _ ih₁ ih₂ => exact ih₁.trans ih₂

end FaithfulEquiv

/-- Setoid on `LericoneSeq` modulo $\sim$. -/
instance instSetoidLericoneSeq : Setoid LericoneSeq where
  r := FaithfulEquiv
  iseqv := ⟨FaithfulEquiv.refl, FaithfulEquiv.symm, FaithfulEquiv.trans⟩

/-- Quotient $\underline{\mathsf{LRCN}}$ of lericone sequences modulo $\sim$. -/
def LericoneQuot : Type := Quotient instSetoidLericoneSeq

namespace LericoneSeq

/-- Boolean test detecting whether a lericone sequence contains at least one adjacent `nn` pair. -/
def hasNN : LericoneSeq → Bool
  | .eps | .c => false
  | .l s | .r s => s.hasNN
  | .n (.n _) => true
  | .n s => s.hasNN

@[simp, grind =] theorem hasNN_eps : eps.hasNN = false := rfl
@[simp, grind =] theorem hasNN_c : c.hasNN = false := rfl
@[simp, grind =] theorem hasNN_l (s : LericoneSeq) : (l s).hasNN = s.hasNN := rfl
@[simp, grind =] theorem hasNN_r (s : LericoneSeq) : (r s).hasNN = s.hasNN := rfl
@[simp, grind =] theorem hasNN_n_eps : (n .eps).hasNN = false := rfl
@[simp, grind =] theorem hasNN_n_c : (n .c).hasNN = false := rfl
@[simp, grind =] theorem hasNN_n_l (s : LericoneSeq) : (n (l s)).hasNN = s.hasNN := rfl
@[simp, grind =] theorem hasNN_n_r (s : LericoneSeq) : (n (r s)).hasNN = s.hasNN := rfl
@[simp, grind =] theorem hasNN_n_n (s : LericoneSeq) : (n (n s)).hasNN = true := rfl

private lemma hasNN_prepend_n_n :
    ∀ (x : Lrn) (y : LericoneSeq), (x.prepend (.n (.n y))).hasNN = true
  | .eps, _ | .n .eps, _ | .n (.n _), _ => rfl
  | .l x, y | .r x, y | .n (.l x), y | .n (.r x), y => hasNN_prepend_n_n x y

/-- `s.hasNN = true` if and only if `s` decomposes as $\overline{x}nn\overline{y}$. -/
theorem hasNN_eq_true_iff {s : LericoneSeq} :
    s.hasNN = true ↔ ∃ (x : Lrn) (y : LericoneSeq), s = x.prepend (.n (.n y)) := by
  refine ⟨?_, fun ⟨x, y, h⟩ ↦ h ▸ hasNN_prepend_n_n x y⟩
  induction s with
  | eps | c => simp
  | l _ ih => intro h; obtain ⟨x, y, hxy⟩ := ih h; exact ⟨.l x, y, congrArg l hxy⟩
  | r _ ih => intro h; obtain ⟨x, y, hxy⟩ := ih h; exact ⟨.r x, y, congrArg r hxy⟩
  | n t ih =>
    cases t with
    | n u => intro _; exact ⟨.eps, u, rfl⟩
    | eps | c => rintro ⟨⟩
    | l _ | r _ => intro h; obtain ⟨x, y, hxy⟩ := ih h; exact ⟨.n x, y, congrArg n hxy⟩

/-- Canonical faithful reduct $\rho(\overline{x})$ recursively eliminating all adjacent `nn`
pairs. -/
def faithfulReduct : LericoneSeq → LericoneSeq
  | .eps => .eps
  | .c => .c
  | .l s => .l s.faithfulReduct
  | .r s => .r s.faithfulReduct
  | .n s =>
    match s.faithfulReduct with
    | .n u => u
    | u => .n u

@[simp, grind =] theorem faithfulReduct_eps : eps.faithfulReduct = .eps := rfl
@[simp, grind =] theorem faithfulReduct_c : c.faithfulReduct = .c := rfl
@[simp, grind =] theorem faithfulReduct_l (s : LericoneSeq) :
    (l s).faithfulReduct = .l s.faithfulReduct := rfl
@[simp, grind =] theorem faithfulReduct_r (s : LericoneSeq) :
    (r s).faithfulReduct = .r s.faithfulReduct := rfl
theorem faithfulReduct_n (s : LericoneSeq) :
    (n s).faithfulReduct = match s.faithfulReduct with | .n u => u | u => .n u := rfl

@[simp, grind =] theorem hasNN_faithfulReduct (s : LericoneSeq) :
    s.faithfulReduct.hasNN = false := by
  induction s with
  | eps | c => rfl
  | l _ ih | r _ ih => exact ih
  | n t ih =>
    rw [faithfulReduct_n]
    cases ht : t.faithfulReduct with
    | eps | c | l _ | r _ => rw [ht] at ih; exact ih
    | n u =>
      rw [ht] at ih
      cases u with
      | eps | c => rfl
      | l _ | r _ => exact ih
      | n _ => cases ih

/-- If `s` contains no occurrences of `nn`, then $\rho(s) = s$. -/
theorem faithfulReduct_eq_self_of_hasNN_eq_false {s : LericoneSeq} (h : s.hasNN = false) :
    s.faithfulReduct = s := by
  induction s with
  | eps | c => rfl
  | l _ ih => exact congrArg l (ih h)
  | r _ ih => exact congrArg r (ih h)
  | n t ih =>
    cases t with
    | eps | c => rfl
    | l _ | r _ => simp only [hasNN_n_l, hasNN_n_r] at h; rw [faithfulReduct_n, ih h]
    | n _ => simp at h

@[simp, grind =] theorem faithfulReduct_faithfulReduct (s : LericoneSeq) :
    s.faithfulReduct.faithfulReduct = s.faithfulReduct :=
  faithfulReduct_eq_self_of_hasNN_eq_false (hasNN_faithfulReduct s)

@[simp, grind =] theorem faithfulReduct_n_n (y : LericoneSeq) :
    (n (n y)).faithfulReduct = y.faithfulReduct := by
  have hno := hasNN_faithfulReduct y
  rw [faithfulReduct_n, faithfulReduct_n]
  cases hy : y.faithfulReduct with
  | eps | c | l _ | r _ => rfl
  | n u =>
    rw [hy] at hno
    cases u with
    | eps | c | l _ | r _ => rfl
    | n _ => simp at hno

/-- Cancellation equation $\rho(\overline{x}nn\overline{y}) = \rho(\overline{x}\overline{y})$. -/
@[simp, grind =] theorem faithfulReduct_prepend_n_n (x : Lrn) (y : LericoneSeq) :
    (x.prepend (.n (.n y))).faithfulReduct = (x.prepend y).faithfulReduct := by
  induction x with
  | eps => exact faithfulReduct_n_n y
  | l _ ih => exact congrArg l ih
  | r _ ih => exact congrArg r ih
  | n _ ih => rw [Lrn.n_prepend, Lrn.n_prepend, faithfulReduct_n, faithfulReduct_n, ih]

/-- Every lericone sequence is faithfully equivalent to its canonical reduct. -/
theorem faithfulEquiv_faithfulReduct (s : LericoneSeq) : FaithfulEquiv s s.faithfulReduct := by
  induction s with
  | eps | c => exact .refl _
  | l _ ih => exact ih.l
  | r _ ih => exact ih.r
  | n t ih =>
    rw [faithfulReduct_n]
    cases ht : t.faithfulReduct with
    | eps | c | l _ | r _ => rw [ht] at ih; exact ih.n
    | n u => rw [ht] at ih; exact ih.n.trans (.n_n u)

@[simp, grind =] theorem isCFree_faithfulReduct (s : LericoneSeq) :
    s.faithfulReduct.isCFree = s.isCFree := (faithfulEquiv_faithfulReduct s).symm.isCFree_eq

end LericoneSeq

/-- Two lericone sequences satisfy $\overline{x} \sim \overline{y}$ if and only if
$\rho(\overline{x}) = \rho(\overline{y})$. -/
theorem faithfulEquiv_iff_faithfulReduct_eq {x y : LericoneSeq} :
    FaithfulEquiv x y ↔ x.faithfulReduct = y.faithfulReduct := by
  refine ⟨fun h ↦ ?_, fun h ↦ (x.faithfulEquiv_faithfulReduct.trans (h ▸ .refl _)).trans
    y.faithfulEquiv_faithfulReduct.symm⟩
  induction h with
  | rel _ _ hs => rcases hs with ⟨u, v⟩; exact LericoneSeq.faithfulReduct_prepend_n_n u v
  | refl _ => rfl
  | symm _ _ _ ih => exact ih.symm
  | trans _ _ _ _ _ ih₁ ih₂ => exact ih₁.trans ih₂

/-- Decidability of `FaithfulEquiv` via canonical faithful reducts. -/
instance instDecidableRelFaithfulEquiv : DecidableRel FaithfulEquiv :=
  fun _ _ ↦ decidable_of_iff' _ faithfulEquiv_iff_faithfulReduct_eq

namespace Lrn

/-- Faithful equivalence relation $\sim$ restricted to $\mathsf{LRN}$. -/
def FaithfulEquiv (x y : Lrn) : Prop :=
  Papers.arxiv_2409_08942.FaithfulEquiv x.toLericoneSeq y.toLericoneSeq

@[simp, grind =] theorem faithfulEquiv_iff_toLericoneSeq {x y : Lrn} :
    x.FaithfulEquiv y ↔
      Papers.arxiv_2409_08942.FaithfulEquiv x.toLericoneSeq y.toLericoneSeq := Iff.rfl

/-- Canonical faithful reduct $\rho(\overline{x}) \in \mathsf{LRN}$ of a $c$-free sequence. -/
def faithfulReduct : Lrn → Lrn
  | .eps => .eps
  | .l x => .l x.faithfulReduct
  | .r x => .r x.faithfulReduct
  | .n x =>
    match x.faithfulReduct with
    | .n u => u
    | u => .n u

@[simp, grind =] theorem faithfulReduct_eps : eps.faithfulReduct = .eps := rfl
@[simp, grind =] theorem faithfulReduct_l (x : Lrn) :
    (l x).faithfulReduct = .l x.faithfulReduct := rfl
@[simp, grind =] theorem faithfulReduct_r (x : Lrn) :
    (r x).faithfulReduct = .r x.faithfulReduct := rfl
theorem faithfulReduct_n (x : Lrn) :
    (n x).faithfulReduct = match x.faithfulReduct with | .n u => u | u => .n u := rfl

@[simp, grind =] theorem toLericoneSeq_faithfulReduct (x : Lrn) :
    x.faithfulReduct.toLericoneSeq = x.toLericoneSeq.faithfulReduct := by
  induction x with
  | eps => rfl
  | l _ ih | r _ ih => simp [ih]
  | n y ih =>
    rw [faithfulReduct_n, toLericoneSeq_n, LericoneSeq.faithfulReduct_n, ← ih]
    cases y.faithfulReduct <;> rfl

@[simp, grind =] theorem snocC_faithfulReduct (x : Lrn) :
    x.faithfulReduct.snocC = x.snocC.faithfulReduct := by
  induction x with
  | eps => rfl
  | l _ ih | r _ ih => simp [ih]
  | n y ih =>
    rw [faithfulReduct_n, snocC_n, LericoneSeq.faithfulReduct_n, ← ih]
    cases y.faithfulReduct <;> rfl

@[simp, grind =] theorem faithfulReduct_faithfulReduct (x : Lrn) :
    x.faithfulReduct.faithfulReduct = x.faithfulReduct := by
  apply toLericoneSeq_injective
  rw [toLericoneSeq_faithfulReduct, toLericoneSeq_faithfulReduct,
    LericoneSeq.faithfulReduct_faithfulReduct]

theorem faithfulEquiv_iff_faithfulReduct_eq {x y : Lrn} :
    x.FaithfulEquiv y ↔ x.faithfulReduct = y.faithfulReduct := by
  rw [faithfulEquiv_iff_toLericoneSeq,
    Papers.arxiv_2409_08942.faithfulEquiv_iff_faithfulReduct_eq,
    ← toLericoneSeq_faithfulReduct, ← toLericoneSeq_faithfulReduct, toLericoneSeq_inj]

theorem faithfulEquiv_iff_snocC {x y : Lrn} :
    x.FaithfulEquiv y ↔ Papers.arxiv_2409_08942.FaithfulEquiv x.snocC y.snocC := by
  rw [faithfulEquiv_iff_faithfulReduct_eq,
    Papers.arxiv_2409_08942.faithfulEquiv_iff_faithfulReduct_eq,
    ← snocC_faithfulReduct, ← snocC_faithfulReduct, snocC_inj]

@[simp, grind =] theorem faithfulEquiv_snocC_iff {x y : Lrn} :
    Papers.arxiv_2409_08942.FaithfulEquiv x.snocC y.snocC ↔ x.FaithfulEquiv y :=
  faithfulEquiv_iff_snocC.symm

theorem faithfulEquiv_faithfulReduct (x : Lrn) : x.FaithfulEquiv x.faithfulReduct :=
  faithfulEquiv_iff_faithfulReduct_eq.mpr x.faithfulReduct_faithfulReduct.symm

theorem FaithfulEquiv.refl (x : Lrn) : x.FaithfulEquiv x :=
  Papers.arxiv_2409_08942.FaithfulEquiv.refl _

theorem FaithfulEquiv.symm {x y : Lrn} (h : x.FaithfulEquiv y) : y.FaithfulEquiv x :=
  Papers.arxiv_2409_08942.FaithfulEquiv.symm h

theorem FaithfulEquiv.trans {x y z : Lrn}
    (h₁ : x.FaithfulEquiv y) (h₂ : y.FaithfulEquiv z) : x.FaithfulEquiv z :=
  Papers.arxiv_2409_08942.FaithfulEquiv.trans h₁ h₂

private lemma faithfulEquiv_faithfulReduct_append (x y : Lrn) :
    (x ++ y).FaithfulEquiv (x.faithfulReduct ++ y) := by
  rw [faithfulEquiv_iff_toLericoneSeq]
  induction x with
  | eps => exact .refl _
  | l _ ih => exact ih.l
  | r _ ih => exact ih.r
  | n z ih =>
    rw [faithfulReduct_n, n_append, toLericoneSeq_n]
    cases hz : z.faithfulReduct with
    | eps | l _ | r _ => rw [hz] at ih; exact ih.n
    | n _ => rw [hz, n_append, toLericoneSeq_n] at ih; exact ih.n.trans (.n_n _)

/-- Right concatenation in `Lrn` preserves `Lrn.FaithfulEquiv`. -/
theorem FaithfulEquiv.append_right {x₁ x₂ : Lrn} (h : x₁.FaithfulEquiv x₂) (y : Lrn) :
    (x₁ ++ y).FaithfulEquiv (x₂ ++ y) := by
  rw [faithfulEquiv_iff_faithfulReduct_eq] at h
  exact (faithfulEquiv_faithfulReduct_append x₁ y).trans
    (h ▸ (faithfulEquiv_faithfulReduct_append x₂ y).symm)

/-- Decidability of `Lrn.FaithfulEquiv`. -/
instance instDecidableRelFaithfulEquiv : DecidableRel FaithfulEquiv :=
  fun _ _ ↦ decidable_of_iff' _ faithfulEquiv_iff_faithfulReduct_eq

end Lrn

/-- Setoid on `Lrn` induced by `Lrn.FaithfulEquiv`. -/
instance instSetoidLrn : Setoid Lrn where
  r := Lrn.FaithfulEquiv
  iseqv := ⟨Lrn.FaithfulEquiv.refl, Lrn.FaithfulEquiv.symm, Lrn.FaithfulEquiv.trans⟩

/-- Quotient $\underline{\mathsf{LRN}}$ of $c$-free sequences modulo $\sim$. -/
def LrnQuot : Type := Quotient instSetoidLrn

/-! ### Polarity on `Lrn` and Double-Negation Invariance -/

/-- Polarity (`pos` or `neg`) of a $c$-free lericone sequence in $\mathsf{LRN}$. -/
inductive Polarity : Type
  /-- Positive polarity. -/
  | pos : Polarity
  /-- Negative polarity. -/
  | neg : Polarity
  deriving DecidableEq

namespace Polarity

/-- `Polarity` is inhabited by `pos`. -/
instance instInhabited : Inhabited Polarity := ⟨.pos⟩

/-- Reverses polarity (`pos` $\leftrightarrow$ `neg`). -/
def flip : Polarity → Polarity
  | .pos => .neg
  | .neg => .pos

@[simp, grind =] theorem flip_pos : flip .pos = .neg := rfl
@[simp, grind =] theorem flip_neg : flip .neg = .pos := rfl
@[simp, grind =] theorem flip_flip (p : Polarity) : p.flip.flip = p := by cases p <;> rfl

end Polarity

namespace Lrn

/-- Polarity of $\overline{x} \in \mathsf{LRN}$: $\varepsilon$ is positive, $n$ and $l$ flip
polarity, and $r$ preserves polarity. -/
def polarity : Lrn → Polarity
  | .eps => .pos
  | .n y => y.polarity.flip
  | .l y => y.polarity.flip
  | .r y => y.polarity

@[simp, grind =] theorem polarity_eps : eps.polarity = .pos := rfl
@[simp, grind =] theorem polarity_n (y : Lrn) : (n y).polarity = y.polarity.flip := rfl
@[simp, grind =] theorem polarity_l (y : Lrn) : (l y).polarity = y.polarity.flip := rfl
@[simp, grind =] theorem polarity_r (y : Lrn) : (r y).polarity = y.polarity := rfl

/-- Boolean positivity predicate on $\mathsf{LRN}$ (`true` when positive). -/
def isPos (x : Lrn) : Bool := decide (x.polarity = .pos)

@[simp, grind =] theorem isPos_eps : eps.isPos = true := rfl

@[simp, grind =] theorem isPos_n (y : Lrn) : (n y).isPos = !y.isPos := by
  cases hy : y.polarity <;> simp [isPos, hy]

@[simp, grind =] theorem isPos_l (y : Lrn) : (l y).isPos = !y.isPos := by
  cases hy : y.polarity <;> simp [isPos, hy]

@[simp, grind =] theorem isPos_r (y : Lrn) : (r y).isPos = y.isPos := by
  cases hy : y.polarity <;> simp [isPos, hy]

/-- Proposition that $\overline{x} \in \mathsf{LRN}$ has positive polarity. -/
def IsPositive (x : Lrn) : Prop := x.polarity = .pos

/-- Proposition that $\overline{x} \in \mathsf{LRN}$ has negative polarity. -/
def IsNegative (x : Lrn) : Prop := x.polarity = .neg

@[simp, grind =] theorem isPositive_iff {x : Lrn} : x.IsPositive ↔ x.polarity = .pos := Iff.rfl
@[simp, grind =] theorem isNegative_iff {x : Lrn} : x.IsNegative ↔ x.polarity = .neg := Iff.rfl

/-- Double-negation polarity invariance: $\overline{x}nn\overline{y}$ and
$\overline{x}\overline{y}$ have identical polarity. -/
@[simp, grind =] theorem polarity_append_n_n (x y : Lrn) :
    (x ++ n (n y)).polarity = (x ++ y).polarity := by
  induction x with
  | eps => simp only [eps_append, polarity_n]; exact Polarity.flip_flip y.polarity
  | l _ ih | r _ ih | n _ ih => simp [ih]

@[simp, grind =] theorem isPos_append_n_n (x y : Lrn) :
    (x ++ n (n y)).isPos = (x ++ y).isPos := by simp [isPos]

theorem isPositive_append_n_n_iff (x y : Lrn) :
    (x ++ n (n y)).IsPositive ↔ (x ++ y).IsPositive := by simp [isPositive_iff]

theorem isNegative_append_n_n_iff (x y : Lrn) :
    (x ++ n (n y)).IsNegative ↔ (x ++ y).IsNegative := by simp [isNegative_iff]

@[simp, grind =] theorem polarity_faithfulReduct (x : Lrn) :
    x.faithfulReduct.polarity = x.polarity := by
  induction x with
  | eps => rfl
  | l _ ih | r _ ih => simp [ih]
  | n y ih =>
    rw [faithfulReduct_n, polarity_n]
    cases hy : y.faithfulReduct with
    | eps | l _ | r _ => rw [hy] at ih; simp [← ih]
    | n _ => rw [hy, polarity_n] at ih; rw [← ih, Polarity.flip_flip]

@[simp, grind =] theorem isPos_faithfulReduct (x : Lrn) : x.faithfulReduct.isPos = x.isPos := by
  simp [isPos]

/-- Faithful equivalence on $\mathsf{LRN}$ preserves polarity. -/
theorem FaithfulEquiv.polarity_eq {x y : Lrn} (h : x.FaithfulEquiv y) :
    x.polarity = y.polarity := by
  rw [faithfulEquiv_iff_faithfulReduct_eq] at h
  rw [← polarity_faithfulReduct x, h, polarity_faithfulReduct y]

theorem FaithfulEquiv.isPos_eq {x y : Lrn} (h : x.FaithfulEquiv y) : x.isPos = y.isPos := by
  simp [isPos, h.polarity_eq]

end Lrn

end Papers.arxiv_2409_08942
