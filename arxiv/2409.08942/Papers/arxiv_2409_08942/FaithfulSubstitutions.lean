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

public import Papers.arxiv_2409_08942.Substitutions
public import Papers.arxiv_2409_08942.FaithfulLericones

/-!
# Canonical Faithful Normalization and Faithful Lericone Substitutions

Canonical normalization $\tilde{t} : \mathsf{LRCN} \to \mathsf{LRCN}$ (`LericoneSeq.faithfulNorm`)
and its step equations on negation and implication prefixes (`faithfulNorm_eq_eps_iff`,
`faithfulNorm_n_faithfulNorm`, `faithfulNorm_l_of_ne_eps`, `faithfulNorm_r_of_ne_eps`), faithful
lericone substitutions (`LericoneSubst.IsFaithful`) and their atomic $\tilde{t}$-invariance
characterization (`LericoneSubst.isFaithful_iff_eq_faithfulNorm`), faithfulness-preserving
$c$-transforms and sequence shifts (`LericoneSubst.faithfulCTransform`,
`LericoneSubst.faithfulShift`), atomic faithful injective substitutions modulo $\tilde{t}$
(`LericoneSubst.IsAtomicFaithfulInjective`), incompatibility of literal `IsAtomicInjective` with
`IsFaithful` (`not_isAtomicInjective_and_isFaithful`), and the canonical witnesses
`univFaithfulSubst` and `faithfulGodelSubst` under standard Lean axioms.

## Main declarations

- `LericoneSeq.faithfulNorm`, `LericoneSeq.faithfulNorm_eq_eps_iff`,
  `LericoneSeq.faithfulNorm_n_faithfulNorm`, `LericoneSeq.faithfulNorm_l_of_ne_eps`,
  `LericoneSeq.faithfulNorm_r_of_ne_eps`.
- `LericoneSubst.IsFaithful`, `LericoneSubst.isFaithful_iff_eq_faithfulNorm`,
  `LericoneSubst.faithfulCTransform`, `LericoneSubst.faithfulShift`.
- `LericoneSubst.IsAtomicFaithfulInjective`, `not_isAtomicInjective_and_isFaithful`,
  `univFaithfulSubst`, `univFaithfulSubst_isAtomicFaithfulInjective`, `faithfulGodelSubst`,
  `faithfulGodelSubst_isAtomicFaithfulInjective`.

## Source correspondence

Formalizes Section 3.1 (`main.tex` lines 397–424) faithful substitutions, transforms, shifts, and
atomic faithful skeleton witnesses of Shawn Standefer, Shay Allen Logan, and Thomas Macaulay
Ferguson, *Topics, Non-Uniform Substitutions, and Variable Sharing* (`arXiv:2409.08942v1`,
`main.tex`):

- Definition 10 (`main.tex` lines 401–403) & faithful substitution transforms/shifts (`main.tex`
  lines 345–369, 412–419): `LericoneSeq.faithfulNorm`, `LericoneSubst.IsFaithful`,
  `LericoneSubst.isFaithful_iff_eq_faithfulNorm`, `LericoneSubst.faithfulCTransform`,
  `LericoneSubst.faithfulShift`.
- Definition 22 (`main.tex` lines 888–890) & Corollary 4 (, `main.tex` lines
  422–424) witnesses: `LericoneSubst.IsAtomicFaithfulInjective`,
  `not_isAtomicInjective_and_isFaithful`, `univFaithfulSubst`, `faithfulGodelSubst`,
  `exists_shared_lrn_of_univFaithfulSubst`, `exists_shared_lrn_of_faithfulGodelSubst`.

## Formalization Notes

- Definition 22 (`main.tex` lines 888–890) writes "an atomic injective and faithful lericone
  substitution", whereas literal injectivity on $\mathsf{LRCN} \times \mathsf{At}$ is incompatible
  with faithfulness over any nonempty variable carrier since $\varepsilon \sim nn$ forces
  $\sigma(\varepsilon, p) = \sigma(nn, p)$ (`not_isAtomicInjective_and_isFaithful`). Injectivity on
  canonical $\tilde{t}$-normal forms (`LericoneSubst.IsAtomicFaithfulInjective`) captures the exact
  intended notion, inhabited by `univFaithfulSubst` and `faithfulGodelSubst`.
-/

@[expose] public section

universe u v

namespace Papers.arxiv_2409_08942

open RelevantLogic RelevantLogic.RelevantFormula

/-! ### Canonical Faithful Normalization (`faithfulNorm`) and Step Lemmas -/

namespace LericoneSeq

/-- Extends `Lrn.cTransform` to `LericoneSeq` by fixing sequences ending in `c`. -/
def cTransformAll : LericoneSeq → LericoneSeq
  | .eps => .eps
  | .c => .c
  | .l s => if s = .eps then .c else .l s.cTransformAll
  | .r s => if s = .eps then .c else .r s.cTransformAll
  | .n s => .n s.cTransformAll

private lemma cTransformAll_toLericoneSeq (x : Lrn) :
    x.toLericoneSeq.cTransformAll = x.cTransform := by
  induction x with
  | eps => rfl
  | l _ ih => simp [cTransformAll, Lrn.cTransform_l, ih]
  | r _ ih => simp [cTransformAll, Lrn.cTransform_r, ih]
  | n _ ih => simp [cTransformAll, Lrn.cTransform_n, ih]

private lemma cTransformAll_snocC (x : Lrn) : x.snocC.cTransformAll = x.snocC := by
  induction x <;> simp [cTransformAll, *]

private lemma cTransformAll_eq_eps_iff {s : LericoneSeq} : s.cTransformAll = .eps ↔ s = .eps := by
  cases s with
  | eps | c | n _ => simp [cTransformAll]
  | l _ | r _ => simp only [cTransformAll]; split_ifs <;> simp

private lemma cTransformAll_cTransformAll (s : LericoneSeq) :
    s.cTransformAll.cTransformAll = s.cTransformAll := by
  induction s with
  | eps | c => rfl
  | n _ ih => simp [cTransformAll, ih]
  | l t ih | r t ih =>
    by_cases ht : t = .eps
    · subst ht; rfl
    · have hne : t.cTransformAll ≠ .eps := mt cTransformAll_eq_eps_iff.mp ht
      simp [cTransformAll, ht, hne, ih]

private lemma hasNN_cTransformAll_of_eq_false {s : LericoneSeq} (hs : s.hasNN = false) :
    s.cTransformAll.hasNN = false := by
  induction s with
  | eps | c => rfl
  | l t ih | r t ih =>
    by_cases ht : t = .eps
    · subst ht; rfl
    · simp only [hasNN_l, hasNN_r] at hs; simp [cTransformAll, ht, ih hs]
  | n t ih =>
    cases t with
    | eps | c => rfl
    | n _ => simp at hs
    | l u | r u =>
      simp only [hasNN_n_l, hasNN_n_r] at hs
      by_cases hu : u = .eps
      · subst hu; rfl
      · have ihu := ih hs; simp only [cTransformAll, hu, ↓reduceIte] at ihu ⊢; exact ihu

/-- Canonical normalization $\tilde{t} : \mathsf{LRCN} \to \mathsf{LRCN}$ governing faithful
lericone substitutions: $\tilde{t}(\overline{x}c) = \rho(\overline{x})c$ and
$\tilde{t}(\overline{x}) = t(\rho(\overline{x}))$ on $\mathsf{LRN}$. -/
def faithfulNorm (z : LericoneSeq) : LericoneSeq := z.faithfulReduct.cTransformAll
lemma faithfulNorm_def (z : LericoneSeq) : z.faithfulNorm = z.faithfulReduct.cTransformAll := rfl
@[simp, grind =] theorem faithfulNorm_eps : eps.faithfulNorm = .eps := rfl
@[simp, grind =] theorem faithfulNorm_c : c.faithfulNorm = .c := rfl

@[simp, grind =] theorem faithfulNorm_snocC (x : Lrn) :
    x.snocC.faithfulNorm = x.faithfulReduct.snocC := by
  rw [faithfulNorm, ← Lrn.snocC_faithfulReduct, cTransformAll_snocC]

@[simp, grind =] theorem faithfulNorm_toLericoneSeq (x : Lrn) :
    x.toLericoneSeq.faithfulNorm = x.faithfulReduct.cTransform := by
  rw [faithfulNorm, ← Lrn.toLericoneSeq_faithfulReduct, cTransformAll_toLericoneSeq]

@[simp, grind =] theorem faithfulNorm_faithfulNorm (z : LericoneSeq) :
    z.faithfulNorm.faithfulNorm = z.faithfulNorm := by
  rw [faithfulNorm, faithfulNorm, faithfulReduct_eq_self_of_hasNN_eq_false
    (hasNN_cTransformAll_of_eq_false z.hasNN_faithfulReduct), cTransformAll_cTransformAll]

theorem faithfulNorm_eq_of_faithfulEquiv {z₁ z₂ : LericoneSeq} (h : FaithfulEquiv z₁ z₂) :
    z₁.faithfulNorm = z₂.faithfulNorm := by
  rw [faithfulNorm, faithfulNorm, faithfulEquiv_iff_faithfulReduct_eq.mp h]

/-- `z.faithfulNorm = .eps` holds if and only if `FaithfulEquiv z .eps`. -/
theorem faithfulNorm_eq_eps_iff {z : LericoneSeq} :
    z.faithfulNorm = .eps ↔ FaithfulEquiv z .eps := by
  rw [faithfulNorm, cTransformAll_eq_eps_iff, faithfulEquiv_iff_faithfulReduct_eq,
    faithfulReduct_eps]

/-- Normalizing under negation commutes with inner normalization:
$\tilde{t}(n\,\tilde{t}(\overline{z})) = \tilde{t}(n\overline{z})$. -/
theorem faithfulNorm_n_faithfulNorm (z : LericoneSeq) :
    (LericoneSeq.n z.faithfulNorm).faithfulNorm = (LericoneSeq.n z).faithfulNorm := by
  have hcno : z.faithfulReduct.cTransformAll.hasNN = false :=
    hasNN_cTransformAll_of_eq_false z.hasNN_faithfulReduct
  simp only [faithfulNorm]
  rw [faithfulReduct_n, faithfulReduct_n, faithfulReduct_eq_self_of_hasNN_eq_false hcno]
  cases z.faithfulReduct with
  | eps | c => rfl
  | l t | r t =>
    by_cases ht : t = .eps
    · subst ht; rfl
    · have hne : t.cTransformAll ≠ .eps := mt cTransformAll_eq_eps_iff.mp ht
      simp [cTransformAll, ht, hne, cTransformAll_cTransformAll]
  | n t => exact cTransformAll_cTransformAll t

/-- When `z.faithfulNorm ≠ .eps`, left-prefixing commutes with `faithfulNorm`. -/
theorem faithfulNorm_l_of_ne_eps {z : LericoneSeq} (hz : z.faithfulNorm ≠ .eps) :
    (LericoneSeq.l z).faithfulNorm = .l z.faithfulNorm := by
  have hne : z.faithfulReduct ≠ .eps := fun h ↦ hz (by simp [faithfulNorm, h, cTransformAll])
  simp [faithfulNorm, cTransformAll, hne]

/-- When `z.faithfulNorm ≠ .eps`, right-prefixing commutes with `faithfulNorm`. -/
theorem faithfulNorm_r_of_ne_eps {z : LericoneSeq} (hz : z.faithfulNorm ≠ .eps) :
    (LericoneSeq.r z).faithfulNorm = .r z.faithfulNorm := by
  have hne : z.faithfulReduct ≠ .eps := fun h ↦ hz (by simp [faithfulNorm, h, cTransformAll])
  simp [faithfulNorm, cTransformAll, hne]

end LericoneSeq

/-! ### Faithful Lericone Substitutions, Transforms, Shifts, and Faithful Injectivity -/

namespace LericoneSubst

section FaithfulSubst

variable {α : Type u} {β : Type v}

/-- A lericone substitution $\sigma$ is *faithful* when $\sigma(\overline{x}, A) =
\sigma(\overline{y}, A)$ for all formulas $A$ whenever $\overline{x} \sim \overline{y}$. -/
def IsFaithful (σ : LericoneSubst α β) : Prop :=
  ∀ ⦃x y : LericoneSeq⦄, FaithfulEquiv x y → ∀ φ : RelevantFormula α, σ.apply x φ = σ.apply y φ

lemma isFaithful_def (σ : LericoneSubst α β) :
    σ.IsFaithful = ∀ ⦃x y : LericoneSeq⦄, FaithfulEquiv x y →
      ∀ φ : RelevantFormula α, σ.apply x φ = σ.apply y φ := rfl

@[simp, grind =] theorem isFaithful_iff {σ : LericoneSubst α β} :
    σ.IsFaithful ↔ ∀ ⦃x y : LericoneSeq⦄, FaithfulEquiv x y →
      ∀ φ : RelevantFormula α, σ.apply x φ = σ.apply y φ := Iff.rfl

theorem IsFaithful.apply_eq {σ : LericoneSubst α β} (hσ : σ.IsFaithful)
    {x y : LericoneSeq} (hxy : FaithfulEquiv x y) (φ : RelevantFormula α) :
    σ.apply x φ = σ.apply y φ := hσ hxy φ

theorem IsFaithful.var_eq {σ : LericoneSubst α β} (hσ : σ.IsFaithful)
    {x y : LericoneSeq} (hxy : FaithfulEquiv x y) (a : α) : σ x a = σ y a := hσ hxy (.var a)

/-- Every plain substitution is a faithful lericone substitution. -/
theorem isFaithful_ofPlain (σ₀ : α → RelevantFormula β) : (ofPlain σ₀).IsFaithful :=
  fun _ _ _ _ ↦ by simp

private lemma prepend_ne_eps_of_ne_eps (w : Lrn) {s : LericoneSeq} (hs : s ≠ .eps) :
    w.prepend s ≠ .eps := by
  cases w with
  | eps => exact hs
  | l _ | r _ | n _ => rintro ⟨⟩

private lemma apply_prepend_l_n_n_eq_snocC_of_isFaithful {σ : LericoneSubst α β}
    (hσ : σ.IsFaithful) (w : Lrn) (φ : RelevantFormula α) :
    σ.apply (w.prepend (.l (.n (.n .eps)))) φ = σ.apply w.snocC φ ∧
    σ.apply (w.prepend (.r (.n (.n .eps)))) φ = σ.apply w.snocC φ := by
  induction w generalizing φ with
  | eps =>
    have h := hσ (FaithfulEquiv.n_n .eps) (.imp φ φ)
    rw [apply_imp_of_ne_eps σ (by rintro ⟨⟩), apply_imp_eps, RelevantFormula.imp.injEq] at h
    exact ⟨h.1, h.2⟩
  | n _ ih =>
    obtain ⟨ihl, ihr⟩ := ih (.neg φ)
    simp only [apply_neg, RelevantFormula.neg.injEq] at ihl ihr
    exact ⟨ihl, ihr⟩
  | l w ih =>
    obtain ⟨ihl, ihr⟩ := ih (.imp φ φ)
    rw [apply_imp_of_ne_eps σ (prepend_ne_eps_of_ne_eps w (by rintro ⟨⟩)), apply_imp_snocC,
      RelevantFormula.imp.injEq] at ihl
    rw [apply_imp_of_ne_eps σ (prepend_ne_eps_of_ne_eps w (by rintro ⟨⟩)), apply_imp_snocC,
      RelevantFormula.imp.injEq] at ihr
    exact ⟨ihl.1, ihr.1⟩
  | r w ih =>
    obtain ⟨ihl, ihr⟩ := ih (.imp φ φ)
    rw [apply_imp_of_ne_eps σ (prepend_ne_eps_of_ne_eps w (by rintro ⟨⟩)), apply_imp_snocC,
      RelevantFormula.imp.injEq] at ihl
    rw [apply_imp_of_ne_eps σ (prepend_ne_eps_of_ne_eps w (by rintro ⟨⟩)), apply_imp_snocC,
      RelevantFormula.imp.injEq] at ihr
    exact ⟨ihl.2, ihr.2⟩

private lemma apply_prepend_cTransform_eq_toLericoneSeq {σ : LericoneSubst α β} (hσ : σ.IsFaithful)
    (u w : Lrn) (φ : RelevantFormula α) :
    σ.apply (w.prepend u.cTransform) φ = σ.apply (w.prepend u.toLericoneSeq) φ := by
  induction u generalizing w with
  | eps => rfl
  | l v ih =>
    by_cases hv : v = .eps
    · subst hv
      rw [show (Lrn.l .eps).cTransform = .c from rfl, Lrn.prepend_c, Lrn.toLericoneSeq_l,
        Lrn.toLericoneSeq_eps]
      exact (apply_prepend_l_n_n_eq_snocC_of_isFaithful hσ w φ).1.symm.trans
        (hσ (FaithfulEquiv.prepend w (FaithfulEquiv.n_n .eps).l) φ)
    · have hih := ih (w ++ .l .eps); rw [← Lrn.prepend_prepend, ← Lrn.prepend_prepend] at hih
      rw [Lrn.cTransform_l, Lrn.toLericoneSeq_l]; simp only [hv, ↓reduceIte]; exact hih
  | r v ih =>
    by_cases hv : v = .eps
    · subst hv
      rw [show (Lrn.r .eps).cTransform = .c from rfl, Lrn.prepend_c, Lrn.toLericoneSeq_r,
        Lrn.toLericoneSeq_eps]
      exact (apply_prepend_l_n_n_eq_snocC_of_isFaithful hσ w φ).2.symm.trans
        (hσ (FaithfulEquiv.prepend w (FaithfulEquiv.n_n .eps).r) φ)
    · have hih := ih (w ++ .r .eps); rw [← Lrn.prepend_prepend, ← Lrn.prepend_prepend] at hih
      rw [Lrn.cTransform_r, Lrn.toLericoneSeq_r]; simp only [hv, ↓reduceIte]; exact hih
  | n _ ih =>
    have hih := ih (w ++ .n .eps); rw [← Lrn.prepend_prepend, ← Lrn.prepend_prepend] at hih
    exact hih

/-- For any faithful substitution `σ` and `u : Lrn`, `σ u.cTransform a = σ u.toLericoneSeq a`. -/
theorem IsFaithful.cTransform_eq_toLericoneSeq {σ : LericoneSubst α β} (hσ : σ.IsFaithful)
    (u : Lrn) (a : α) : σ u.cTransform a = σ u.toLericoneSeq a :=
  apply_prepend_cTransform_eq_toLericoneSeq hσ u .eps (.var a)

private lemma apply_eq_of_ne_eps_of_faithfulNorm {σ : LericoneSubst α β}
    (hnorm : ∀ z a, σ z a = σ z.faithfulNorm a)
    {x y : LericoneSeq} (hx : x ≠ .eps) (hy : y ≠ .eps) (hxy : FaithfulEquiv x y)
    (φ : RelevantFormula α) : σ.apply x φ = σ.apply y φ := by
  induction φ generalizing x y with
  | var a =>
    rw [apply_var, apply_var, hnorm x a, hnorm y a,
      LericoneSeq.faithfulNorm_eq_of_faithfulEquiv hxy]
  | and _ _ ih₁ ih₂ => exact congrArg₂ RelevantFormula.and (ih₁ hx hy hxy) (ih₂ hx hy hxy)
  | or _ _ ih₁ ih₂ => exact congrArg₂ RelevantFormula.or (ih₁ hx hy hxy) (ih₂ hx hy hxy)
  | neg _ ih => exact congrArg RelevantFormula.neg (ih (by rintro ⟨⟩) (by rintro ⟨⟩) hxy.n)
  | imp _ _ ih₁ ih₂ =>
    rw [apply_imp_of_ne_eps σ hx, apply_imp_of_ne_eps σ hy]
    exact congrArg₂ RelevantFormula.imp
      (ih₁ (by rintro ⟨⟩) (by rintro ⟨⟩) hxy.l) (ih₂ (by rintro ⟨⟩) (by rintro ⟨⟩) hxy.r)

private lemma hasNN_append_lr_eq_false {v : Lrn} (hv : v.toLericoneSeq.hasNN = false) :
    (v ++ .l .eps).toLericoneSeq.hasNN = false ∧ (v ++ .r .eps).toLericoneSeq.hasNN = false := by
  induction v with
  | eps => exact ⟨rfl, rfl⟩
  | l _ ih | r _ ih => exact ih hv
  | n v' ih =>
    cases v' with
    | eps => exact ⟨rfl, rfl⟩
    | n _ => simp at hv
    | l _ | r _ => exact ih hv

private lemma faithfulNorm_prepend_lr_of_eq_eps {s : LericoneSeq} (hs : FaithfulEquiv s .eps)
    (w : Lrn) :
    (w.prepend (.l s)).faithfulNorm = w.faithfulReduct.snocC ∧
    (w.prepend (.r s)).faithfulNorm = w.faithfulReduct.snocC := by
  have hno := LericoneSeq.hasNN_faithfulReduct w.toLericoneSeq
  rw [← Lrn.toLericoneSeq_faithfulReduct] at hno
  obtain ⟨hnol, hnor⟩ := hasNN_append_lr_eq_false hno
  have hl : FaithfulEquiv (w.prepend (.l s)) (w.faithfulReduct ++ .l .eps).toLericoneSeq := by
    refine (FaithfulEquiv.prepend w hs.l).trans ?_
    have ha := w.faithfulEquiv_faithfulReduct.append_right (.l .eps)
    rw [Lrn.faithfulEquiv_iff_toLericoneSeq, ← Lrn.prepend_toLericoneSeq] at ha
    simpa [Lrn.prepend_eps] using ha
  have hr : FaithfulEquiv (w.prepend (.r s)) (w.faithfulReduct ++ .r .eps).toLericoneSeq := by
    refine (FaithfulEquiv.prepend w hs.r).trans ?_
    have ha := w.faithfulEquiv_faithfulReduct.append_right (.r .eps)
    rw [Lrn.faithfulEquiv_iff_toLericoneSeq, ← Lrn.prepend_toLericoneSeq] at ha
    simpa [Lrn.prepend_eps] using ha
  refine ⟨?_, ?_⟩
  · rw [LericoneSeq.faithfulNorm_eq_of_faithfulEquiv hl, LericoneSeq.faithfulNorm,
      LericoneSeq.faithfulReduct_eq_self_of_hasNN_eq_false hnol,
      LericoneSeq.cTransformAll_toLericoneSeq, Lrn.cTransform_append_l]
  · rw [LericoneSeq.faithfulNorm_eq_of_faithfulEquiv hr, LericoneSeq.faithfulNorm,
      LericoneSeq.faithfulReduct_eq_self_of_hasNN_eq_false hnor,
      LericoneSeq.cTransformAll_toLericoneSeq, Lrn.cTransform_append_r]

/-- Atomic characterization of faithful lericone substitutions: $\sigma$ is faithful if and only if
$\sigma(\overline{z}, a) = \sigma(\tilde{t}(\overline{z}), a)$ for all $\overline{z}$ and $a$. -/
theorem isFaithful_iff_eq_faithfulNorm {σ : LericoneSubst α β} :
    σ.IsFaithful ↔ ∀ (z : LericoneSeq) (a : α), σ z a = σ z.faithfulNorm a := by
  refine ⟨fun hσ z a ↦ ?_, fun hnorm x y hxy φ ↦ ?_⟩
  · rcases LericoneSeq.eq_toLericoneSeq_or_eq_snocC z with ⟨x, rfl⟩ | ⟨x, rfl⟩
    · rw [LericoneSeq.faithfulNorm_toLericoneSeq, hσ.cTransform_eq_toLericoneSeq]
      exact hσ.var_eq x.faithfulEquiv_faithfulReduct a
    · rw [LericoneSeq.faithfulNorm_snocC]
      exact hσ.var_eq (Lrn.faithfulEquiv_iff_snocC.mp x.faithfulEquiv_faithfulReduct) a
  · have epsCase : ∀ {s : LericoneSeq}, FaithfulEquiv s .eps →
        ∀ ψ : RelevantFormula α, σ.apply s ψ = σ.apply .eps ψ := by
      intro s hs ψ
      by_cases hse : s = .eps
      · subst hse; rfl
      · induction ψ with
        | var a =>
          rw [apply_var, apply_var, hnorm s a, hnorm .eps a,
            LericoneSeq.faithfulNorm_eq_of_faithfulEquiv hs]
        | and _ _ ih₁ ih₂ => exact congrArg₂ RelevantFormula.and ih₁ ih₂
        | or _ _ ih₁ ih₂ => exact congrArg₂ RelevantFormula.or ih₁ ih₂
        | neg B _ =>
          exact congrArg RelevantFormula.neg
            (apply_eq_of_ne_eps_of_faithfulNorm hnorm (by rintro ⟨⟩) (by rintro ⟨⟩) hs.n B)
        | imp B C _ _ =>
          rw [apply_imp_of_ne_eps σ hse, apply_imp_eps]
          have hsub : ∀ (w : Lrn) (D : RelevantFormula α),
              σ.apply (w.prepend (.l s)) D = σ.apply w.snocC D ∧
              σ.apply (w.prepend (.r s)) D = σ.apply w.snocC D := by
            intro w D; induction D generalizing w with
            | var a =>
              obtain ⟨hl, hr⟩ := faithfulNorm_prepend_lr_of_eq_eps hs w
              exact ⟨by rw [apply_var, apply_var, hnorm (w.prepend (.l s)) a, hnorm w.snocC a, hl,
                  LericoneSeq.faithfulNorm_snocC],
                by rw [apply_var, apply_var, hnorm (w.prepend (.r s)) a, hnorm w.snocC a, hr,
                  LericoneSeq.faithfulNorm_snocC]⟩
            | and _ _ ih₁ ih₂ =>
              exact ⟨congrArg₂ RelevantFormula.and (ih₁ w).1 (ih₂ w).1,
                congrArg₂ RelevantFormula.and (ih₁ w).2 (ih₂ w).2⟩
            | or _ _ ih₁ ih₂ =>
              exact ⟨congrArg₂ RelevantFormula.or (ih₁ w).1 (ih₂ w).1,
                congrArg₂ RelevantFormula.or (ih₁ w).2 (ih₂ w).2⟩
            | neg _ ihE =>
              exact ⟨congrArg RelevantFormula.neg (ihE (.n w)).1,
                congrArg RelevantFormula.neg (ihE (.n w)).2⟩
            | imp _ _ ih₁ ih₂ =>
              rw [apply_imp_of_ne_eps σ (prepend_ne_eps_of_ne_eps w (by rintro ⟨⟩)),
                apply_imp_of_ne_eps σ (prepend_ne_eps_of_ne_eps w (by rintro ⟨⟩)), apply_imp_snocC]
              exact ⟨congrArg₂ RelevantFormula.imp (ih₁ (.l w)).1 (ih₂ (.r w)).1,
                congrArg₂ RelevantFormula.imp (ih₁ (.l w)).2 (ih₂ (.r w)).2⟩
          exact congrArg₂ RelevantFormula.imp (hsub .eps B).1 (hsub .eps C).2
    by_cases hx : x = .eps
    · subst hx; exact (epsCase hxy.symm φ).symm
    · by_cases hy : y = .eps
      · subst hy; exact epsCase hxy φ
      · exact apply_eq_of_ne_eps_of_faithfulNorm hnorm hx hy hxy φ

/-- Polymorphic faithfulness-preserving $c$-transform on `LericoneSubst α β`. -/
def faithfulCTransform (σ : LericoneSubst α β) : LericoneSubst α β :=
  fun z a ↦ if z.faithfulNorm.isCFree then σ .eps a else σ z.faithfulNorm.toLrn.cTransform a

/-- `faithfulCTransform` is always faithful. -/
theorem isFaithful_faithfulCTransform (σ : LericoneSubst α β) :
    σ.faithfulCTransform.IsFaithful :=
  isFaithful_iff_eq_faithfulNorm.mpr fun z a ↦ by
    simp [faithfulCTransform, LericoneSeq.faithfulNorm_faithfulNorm]

/-- When `σ` is faithful, `σ.faithfulCTransform` evaluates at `x.snocC` to
`σ.apply x.cTransform`. -/
theorem IsFaithful.apply_faithfulCTransform_snocC {σ : LericoneSubst α β} (hσ : σ.IsFaithful)
    (x : Lrn) (φ : RelevantFormula α) :
    σ.faithfulCTransform.apply x.snocC φ = σ.apply x.cTransform φ := by
  refine apply_snocC_eq_apply_cTransform (fun u a ↦ ?_) x φ
  simp only [faithfulCTransform, LericoneSeq.faithfulNorm_snocC, Lrn.isCFree_snocC,
    Bool.false_eq_true, ↓reduceIte, LericoneSeq.toLrn_snocC, hσ.cTransform_eq_toLericoneSeq]
  exact hσ.var_eq u.faithfulEquiv_faithfulReduct.symm a

/-- Polymorphic faithfulness-preserving sequence shift $\sigma^{\overline{y}}$ on
`LericoneSubst α β`. -/
def faithfulShift (σ : LericoneSubst α β) (y : Lrn) : LericoneSubst α β :=
  fun z a ↦ if z.faithfulNorm.isCFree then σ .eps a else σ (z.faithfulNorm.toLrn ++ y).snocC a

/-- `faithfulShift` is always faithful. -/
theorem isFaithful_faithfulShift (σ : LericoneSubst α β) (y : Lrn) :
    (σ.faithfulShift y).IsFaithful :=
  isFaithful_iff_eq_faithfulNorm.mpr fun z a ↦ by
    simp [faithfulShift, LericoneSeq.faithfulNorm_faithfulNorm]

/-- When `σ` is faithful, `σ.faithfulShift y` evaluates at `x.snocC` to
`σ.apply (x ++ y).snocC`. -/
theorem IsFaithful.apply_faithfulShift_snocC {σ : LericoneSubst α β} (hσ : σ.IsFaithful)
    (y x : Lrn) (φ : RelevantFormula α) :
    (σ.faithfulShift y).apply x.snocC φ = σ.apply (x ++ y).snocC φ := by
  refine apply_snocC_eq_apply_append_snocC y (fun u a ↦ ?_) x φ
  simp only [faithfulShift, LericoneSeq.faithfulNorm_snocC, Lrn.isCFree_snocC,
    Bool.false_eq_true, ↓reduceIte, LericoneSeq.toLrn_snocC]
  exact hσ.var_eq
    (Lrn.faithfulEquiv_iff_snocC.mp (u.faithfulEquiv_faithfulReduct.symm.append_right y)) a

/-- A lericone substitution is *atomic faithful injective* when it is atomic, faithful, and
injective modulo canonical normalization `LericoneSeq.faithfulNorm` in the sequence argument. -/
def IsAtomicFaithfulInjective (σ : LericoneSubst α β) : Prop :=
  σ.IsAtomic ∧ σ.IsFaithful ∧
    ∀ ⦃x y : LericoneSeq⦄ ⦃a b : α⦄,
      σ x a = σ y b → x.faithfulNorm = y.faithfulNorm ∧ a = b
lemma isAtomicFaithfulInjective_def (σ : LericoneSubst α β) :
    σ.IsAtomicFaithfulInjective =
      (σ.IsAtomic ∧ σ.IsFaithful ∧
        ∀ ⦃x y : LericoneSeq⦄ ⦃a b : α⦄,
          σ x a = σ y b → x.faithfulNorm = y.faithfulNorm ∧ a = b) := rfl
@[simp, grind =] theorem isAtomicFaithfulInjective_iff {σ : LericoneSubst α β} :
    σ.IsAtomicFaithfulInjective ↔
      σ.IsAtomic ∧ σ.IsFaithful ∧
        ∀ ⦃x y : LericoneSeq⦄ ⦃a b : α⦄,
          σ x a = σ y b → x.faithfulNorm = y.faithfulNorm ∧ a = b := Iff.rfl
theorem IsAtomicFaithfulInjective.isAtomic {σ : LericoneSubst α β}
    (h : σ.IsAtomicFaithfulInjective) : σ.IsAtomic := h.1
theorem IsAtomicFaithfulInjective.isFaithful {σ : LericoneSubst α β}
    (h : σ.IsAtomicFaithfulInjective) : σ.IsFaithful := h.2.1
theorem IsAtomicFaithfulInjective.eq_iff {σ : LericoneSubst α β}
    (h : σ.IsAtomicFaithfulInjective) {x y : LericoneSeq} {a b : α} :
    σ x a = σ y b ↔ x.faithfulNorm = y.faithfulNorm ∧ a = b := by
  refine ⟨fun heq ↦ h.2.2 heq, ?_⟩
  rintro ⟨hxy, rfl⟩
  have hnorm := isFaithful_iff_eq_faithfulNorm.mp h.isFaithful
  rw [hnorm x a, hnorm y a, hxy]

/-- General faithful variable-sharing bridge for atomic substitutions separating inequivalent
terminal-$c$ inputs. -/
theorem exists_shared_lrn_of_faithful_atomic {σ : LericoneSubst α β} (hσ : σ.IsAtomic)
    (hinj : ∀ {x₁ x₂ : Lrn} {a₁ a₂ : α},
      σ x₁.snocC a₁ = σ x₂.snocC a₂ → x₁.FaithfulEquiv x₂ ∧ a₁ = a₂)
    {A B : RelevantFormula α} (hshare : ((σ.apply .c A).varSet ∩ (σ.apply .c B).varSet).Nonempty) :
    ∃ (a : α) (x : Lrn) (occA : SubformulaOcc A (.var a)) (occB : SubformulaOcc B (.var a)),
      FaithfulEquiv (lrcn (SubformulaOcc.impLeft (φ₂ := B) occA)) x.snocC ∧
      FaithfulEquiv (lrcn (SubformulaOcc.impRight (φ₁ := A) occB)) x.snocC ∧
      (lrn occA).FaithfulEquiv (lrn occB) := by
  obtain ⟨_, hbA, hbB⟩ := hshare
  obtain ⟨a₁, occA, hA⟩ := (mem_varSet_apply_iff_of_isAtomic hσ).mp hbA
  obtain ⟨_, occB, hB⟩ := (mem_varSet_apply_iff_of_isAtomic hσ).mp hbB
  have heq := hA.trans hB.symm; simp only [lrcnFrom_c] at heq
  obtain ⟨hlrn, rfl⟩ := hinj heq
  exact ⟨a₁, lrn occA, occA, occB, by simp [FaithfulEquiv.refl],
    by simpa using (Lrn.faithfulEquiv_iff_snocC.mp hlrn).symm, hlrn⟩

end FaithfulSubst
end LericoneSubst

/-- Over any nonempty variable carrier `α`, no lericone substitution is simultaneously literally
atomic injective (`IsAtomicInjective`) and faithful (`IsFaithful`). -/
theorem not_isAtomicInjective_and_isFaithful {α : Type u} {β : Type v} [Nonempty α]
    (σ : LericoneSubst α β) : ¬ (σ.IsAtomicInjective ∧ σ.IsFaithful) := by
  rintro ⟨hinj, hfaith⟩
  let ⟨a⟩ := ‹Nonempty α›
  have heq : σ .eps a = σ (.n (.n .eps)) a := hfaith.var_eq (FaithfulEquiv.n_n .eps).symm a
  have hseq : (.eps : LericoneSeq) = .n (.n .eps) := (hinj.eq_iff.mp heq).1
  cases hseq

/-- Universal atomic faithful lericone substitution `(z, a) ↦ .var (z.faithfulNorm, a)`. -/
def univFaithfulSubst {α : Type u} : LericoneSubst α (LericoneSeq × α) :=
  LericoneSubst.ofAtomic fun z a ↦ (z.faithfulNorm, a)
@[simp, grind =] theorem univFaithfulSubst_apply {α : Type u} (z : LericoneSeq) (a : α) :
    univFaithfulSubst z a = .var (z.faithfulNorm, a) := rfl
/-- `univFaithfulSubst` is atomic. -/
theorem univFaithfulSubst_isAtomic {α : Type u} : (univFaithfulSubst (α := α)).IsAtomic :=
  LericoneSubst.isAtomic_ofAtomic _
/-- `univFaithfulSubst` is faithful. -/
theorem univFaithfulSubst_isFaithful {α : Type u} : (univFaithfulSubst (α := α)).IsFaithful :=
  LericoneSubst.isFaithful_iff_eq_faithfulNorm.mpr fun z a ↦ by
    simp [univFaithfulSubst, LericoneSeq.faithfulNorm_faithfulNorm]
/-- `univFaithfulSubst` is atomic faithful injective over every variable carrier `α`. -/
theorem univFaithfulSubst_isAtomicFaithfulInjective {α : Type u} :
    (univFaithfulSubst (α := α)).IsAtomicFaithfulInjective :=
  ⟨univFaithfulSubst_isAtomic, univFaithfulSubst_isFaithful,
    fun _ _ _ _ h ↦ Prod.mk.inj (RelevantFormula.var.inj h)⟩

@[grind =] theorem univFaithfulSubst_snocC_eq_iff {α : Type u} {x₁ x₂ : Lrn} {a₁ a₂ : α} :
    univFaithfulSubst x₁.snocC a₁ = univFaithfulSubst x₂.snocC a₂ ↔
      x₁.FaithfulEquiv x₂ ∧ a₁ = a₂ := by
  rw [Lrn.faithfulEquiv_iff_faithfulReduct_eq, ← Lrn.snocC_inj, Lrn.snocC_faithfulReduct,
    Lrn.snocC_faithfulReduct]; simp [univFaithfulSubst]

/-- Variable-sharing bridge for `univFaithfulSubst` at `.c`. -/
theorem exists_shared_lrn_of_univFaithfulSubst {α : Type u} {A B : RelevantFormula α}
    (hshare : ((univFaithfulSubst.apply .c A).varSet ∩
      (univFaithfulSubst.apply .c B).varSet).Nonempty) :
    ∃ (a : α) (x : Lrn) (occA : SubformulaOcc A (.var a)) (occB : SubformulaOcc B (.var a)),
      FaithfulEquiv (lrcn (SubformulaOcc.impLeft (φ₂ := B) occA)) x.snocC ∧
      FaithfulEquiv (lrcn (SubformulaOcc.impRight (φ₁ := A) occB)) x.snocC ∧
      (lrn occA).FaithfulEquiv (lrn occB) :=
  LericoneSubst.exists_shared_lrn_of_faithful_atomic univFaithfulSubst_isAtomic
    (fun h ↦ univFaithfulSubst_snocC_eq_iff.mp h) hshare

/-- Concrete Gödel-coded atomic faithful lericone substitution on `RelevantFormula ℕ`. -/
noncomputable def faithfulGodelSubst : LericoneSubst ℕ ℕ := fun z i ↦ godelSubst z.faithfulNorm i
@[simp, grind =] theorem faithfulGodelSubst_apply (z : LericoneSeq) (i : ℕ) :
    faithfulGodelSubst z i = godelSubst z.faithfulNorm i := rfl
/-- `faithfulGodelSubst` is atomic. -/
theorem faithfulGodelSubst_isAtomic : faithfulGodelSubst.IsAtomic :=
  fun z i ↦ ⟨2 ^ i * z.faithfulNorm.godelCode, rfl⟩
/-- `faithfulGodelSubst` is faithful. -/
theorem faithfulGodelSubst_isFaithful : faithfulGodelSubst.IsFaithful :=
  LericoneSubst.isFaithful_iff_eq_faithfulNorm.mpr fun z i ↦ by
    simp [faithfulGodelSubst, LericoneSeq.faithfulNorm_faithfulNorm]
/-- `faithfulGodelSubst` is atomic faithful injective on `RelevantFormula ℕ`. -/
theorem faithfulGodelSubst_isAtomicFaithfulInjective :
    faithfulGodelSubst.IsAtomicFaithfulInjective :=
  ⟨faithfulGodelSubst_isAtomic, faithfulGodelSubst_isFaithful, fun _ _ _ _ h ↦
    godelSubst_isAtomicInjective.eq_iff.mp h⟩

@[grind =] theorem faithfulGodelSubst_snocC_eq_iff {x₁ x₂ : Lrn} {i₁ i₂ : ℕ} :
    faithfulGodelSubst x₁.snocC i₁ = faithfulGodelSubst x₂.snocC i₂ ↔
      x₁.FaithfulEquiv x₂ ∧ i₁ = i₂ := by
  rw [faithfulGodelSubst_apply, faithfulGodelSubst_apply, godelSubst_isAtomicInjective.eq_iff,
    LericoneSeq.faithfulNorm_snocC, LericoneSeq.faithfulNorm_snocC, Lrn.snocC_inj,
    Lrn.faithfulEquiv_iff_faithfulReduct_eq]

/-- Variable-sharing bridge for `faithfulGodelSubst` at `.c`. -/
theorem exists_shared_lrn_of_faithfulGodelSubst {A B : RelevantFormula ℕ}
    (hshare : ((faithfulGodelSubst.apply .c A).varSet ∩
      (faithfulGodelSubst.apply .c B).varSet).Nonempty) :
    ∃ (i : ℕ) (x : Lrn) (occA : SubformulaOcc A (.var i)) (occB : SubformulaOcc B (.var i)),
      FaithfulEquiv (lrcn (SubformulaOcc.impLeft (φ₂ := B) occA)) x.snocC ∧
      FaithfulEquiv (lrcn (SubformulaOcc.impRight (φ₁ := A) occB)) x.snocC ∧
      (lrn occA).FaithfulEquiv (lrn occB) :=
  LericoneSubst.exists_shared_lrn_of_faithful_atomic faithfulGodelSubst_isAtomic
    (fun h ↦ faithfulGodelSubst_snocC_eq_iff.mp h) hshare

end Papers.arxiv_2409_08942
