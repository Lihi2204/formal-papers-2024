module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Cristian Cobeli, Alexandru Zaharescu, "On
   the trajectories of a particle in a translation invariant involutive field",
   arXiv:2403.14894, https://arxiv.org/abs/2403.14894. Original paper copyright (c) 2024 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.Logic.Function.Basic

import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Operators, Diagonal Translation Invariance, and General Involutions

This module defines the parameterized affine operators $F', F''$, their specializations
$K', K''$ and $L', L''$, the unit lattice step operators $M', M'', M''', M^{iv}$, and diagonal
translation invariance, and proves the characterization of involutivity and diagonal translation
invariance from `TrajectoriesArXiv.tex` (`arXiv:2403.14894`).

## Main declarations

- `Papers.arxiv_2403_14894.fOp1`, `Papers.arxiv_2403_14894.fOp2`:
  the parameterized two-fold operators $F'(x,y) = (\alpha x + \beta y + 1, y)$ and
  $F''(x,y) = (x, \beta x + \alpha y + 1)$.
- `Papers.arxiv_2403_14894.kOp1`, `Papers.arxiv_2403_14894.kOp2`,
  `Papers.arxiv_2403_14894.lOp1`, `Papers.arxiv_2403_14894.lOp2`,
  `Papers.arxiv_2403_14894.mOp1`, `Papers.arxiv_2403_14894.mOp2`,
  `Papers.arxiv_2403_14894.mOp3`, `Papers.arxiv_2403_14894.mOp4`:
  the specialized generators of the $K$-, $L$-, and $M$-systems.
- `Papers.arxiv_2403_14894.diagTrans`, `Papers.arxiv_2403_14894.IsDiagTransInvariant`:
  diagonal lattice translations $(x, y) \mapsto (x + h, y + h)$ and invariance under them.
- `Papers.arxiv_2403_14894.lemmaInvolutionsGeneral_involution`,
  `Papers.arxiv_2403_14894.lemmaInvolutionsGeneral_transInvariant`,
  `Papers.arxiv_2403_14894.lemmaInvolutionsGeneral_both`:
  characterizations of involutivity and diagonal translation invariance for $F', F''$.

## Source correspondence

* `TrajectoriesArXiv.tex` (`arXiv:2403.14894`):
  * `\label{eqF}`: `fOp1`, `fOp2`.
  * `\label{eqK}`: `kOp1`, `kOp2`, `kOp1_involutive`, `kOp2_involutive`,
    `not_isDiagTransInvariant_kOp1`, `not_isDiagTransInvariant_kOp2`.
  * `\label{eqL}`: `lOp1`, `lOp2`, `lOp1_involutive`, `lOp2_involutive`,
    `isDiagTransInvariant_lOp1`, `isDiagTransInvariant_lOp2`.
  * `\label{eqM}`: `mOp1`, `mOp2`, `mOp3`, `mOp4`, `isDiagTransInvariant_mOp1`,
    `isDiagTransInvariant_mOp2`, `isDiagTransInvariant_mOp3`, `isDiagTransInvariant_mOp4`,
    `mOp1_comp_mOp2`, `mOp2_comp_mOp1`, `mOp3_comp_mOp4`, `mOp4_comp_mOp3`.
  * `\label{LemmaInvolutionsGeneral}`: `lemmaInvolutionsGeneral_involution`,
    `lemmaInvolutionsGeneral_transInvariant`, `lemmaInvolutionsGeneral_both`.

## Formalization notes

* In the proof of `\label{LemmaInvolutionsGeneral}` (`TrajectoriesArXiv.tex:725-727`), the $+1$
  constant term is dropped when expanding $F'(F'(x, y))$; the stated equivalences remain true as
  written because the identity disjunct $F' = F'' = \mathrm{id}$ is vacuous (`fOp1_ne_id`,
  `fOp2_ne_id`). See `Errata.lean` and `README.md` (`## Formalization Notes`).
-/

@[expose] public section

namespace Papers.arxiv_2403_14894

section Operators

/-- First parameterized two-fold operator $F'(x, y) = (\alpha x + \beta y + 1, y)$. -/
def fOp1 (α β : ℤ) (p : ℤ × ℤ) : ℤ × ℤ :=
  (α * p.1 + β * p.2 + 1, p.2)

/-- Second parameterized two-fold operator $F''(x, y) = (x, \beta x + \alpha y + 1)$. -/
def fOp2 (α β : ℤ) (p : ℤ × ℤ) : ℤ × ℤ :=
  (p.1, β * p.1 + α * p.2 + 1)

/-- Defining formula for `fOp1`. -/
theorem fOp1_def (α β : ℤ) (p : ℤ × ℤ) :
    fOp1 α β p = (α * p.1 + β * p.2 + 1, p.2) := rfl

/-- Defining formula for `fOp2`. -/
theorem fOp2_def (α β : ℤ) (p : ℤ × ℤ) :
    fOp2 α β p = (p.1, β * p.1 + α * p.2 + 1) := rfl

@[simp, grind =]
theorem fOp1_apply (α β x y : ℤ) : fOp1 α β (x, y) = (α * x + β * y + 1, y) := rfl

@[simp, grind =]
theorem fOp2_apply (α β x y : ℤ) : fOp2 α β (x, y) = (x, β * x + α * y + 1) := rfl

@[simp, grind =]
theorem fOp1_fst (α β : ℤ) (p : ℤ × ℤ) : (fOp1 α β p).1 = α * p.1 + β * p.2 + 1 := rfl

@[simp, grind =]
theorem fOp1_snd (α β : ℤ) (p : ℤ × ℤ) : (fOp1 α β p).2 = p.2 := rfl

@[simp, grind =]
theorem fOp2_fst (α β : ℤ) (p : ℤ × ℤ) : (fOp2 α β p).1 = p.1 := rfl

@[simp, grind =]
theorem fOp2_snd (α β : ℤ) (p : ℤ × ℤ) : (fOp2 α β p).2 = β * p.1 + α * p.2 + 1 := rfl

/-- First $K$-operator $K'(x, y) = (-x + y + 1, y)$, obtained at $(\alpha, \beta) = (-1, 1)$. -/
def kOp1 : ℤ × ℤ → ℤ × ℤ := fOp1 (-1) 1

/-- Second $K$-operator $K''(x, y) = (x, x - y + 1)$, obtained at $(\alpha, \beta) = (-1, 1)$. -/
def kOp2 : ℤ × ℤ → ℤ × ℤ := fOp2 (-1) 1

/-- Defining formula for `kOp1` in terms of `fOp1`. -/
theorem kOp1_def (p : ℤ × ℤ) : kOp1 p = fOp1 (-1) 1 p := rfl

/-- Defining formula for `kOp2` in terms of `fOp2`. -/
theorem kOp2_def (p : ℤ × ℤ) : kOp2 p = fOp2 (-1) 1 p := rfl

/-- Function equality `kOp1 = fOp1 (-1) 1`. -/
theorem kOp1_eq_fOp1 : kOp1 = fOp1 (-1) 1 := rfl

/-- Function equality `kOp2 = fOp2 (-1) 1`. -/
theorem kOp2_eq_fOp2 : kOp2 = fOp2 (-1) 1 := rfl

@[simp, grind =]
theorem kOp1_apply (x y : ℤ) : kOp1 (x, y) = (-x + y + 1, y) := by
  rw [kOp1_def, fOp1_apply]
  exact Prod.ext (by ring) rfl

@[simp, grind =]
theorem kOp2_apply (x y : ℤ) : kOp2 (x, y) = (x, x - y + 1) := by
  rw [kOp2_def, fOp2_apply]
  exact Prod.ext rfl (by ring)

@[simp, grind =]
theorem kOp1_fst (p : ℤ × ℤ) : (kOp1 p).1 = -p.1 + p.2 + 1 := by
  rw [kOp1_def, fOp1_fst]
  ring

@[simp, grind =]
theorem kOp1_snd (p : ℤ × ℤ) : (kOp1 p).2 = p.2 := rfl

@[simp, grind =]
theorem kOp2_fst (p : ℤ × ℤ) : (kOp2 p).1 = p.1 := rfl

@[simp, grind =]
theorem kOp2_snd (p : ℤ × ℤ) : (kOp2 p).2 = p.1 - p.2 + 1 := by
  rw [kOp2_def, fOp2_snd]
  ring

/-- First $L$-operator $L'(x, y) = (-x + 2y + 1, y)$, obtained at $(\alpha, \beta) = (-1, 2)$. -/
def lOp1 : ℤ × ℤ → ℤ × ℤ := fOp1 (-1) 2

/-- Second $L$-operator $L''(x, y) = (x, 2x - y + 1)$, obtained at $(\alpha, \beta) = (-1, 2)$. -/
def lOp2 : ℤ × ℤ → ℤ × ℤ := fOp2 (-1) 2

/-- Defining formula for `lOp1` in terms of `fOp1`. -/
theorem lOp1_def (p : ℤ × ℤ) : lOp1 p = fOp1 (-1) 2 p := rfl

/-- Defining formula for `lOp2` in terms of `fOp2`. -/
theorem lOp2_def (p : ℤ × ℤ) : lOp2 p = fOp2 (-1) 2 p := rfl

/-- Function equality `lOp1 = fOp1 (-1) 2`. -/
theorem lOp1_eq_fOp1 : lOp1 = fOp1 (-1) 2 := rfl

/-- Function equality `lOp2 = fOp2 (-1) 2`. -/
theorem lOp2_eq_fOp2 : lOp2 = fOp2 (-1) 2 := rfl

@[simp, grind =]
theorem lOp1_apply (x y : ℤ) : lOp1 (x, y) = (-x + 2 * y + 1, y) := by
  rw [lOp1_def, fOp1_apply]
  exact Prod.ext (by ring) rfl

@[simp, grind =]
theorem lOp2_apply (x y : ℤ) : lOp2 (x, y) = (x, 2 * x - y + 1) := by
  rw [lOp2_def, fOp2_apply]
  exact Prod.ext rfl (by ring)

@[simp, grind =]
theorem lOp1_fst (p : ℤ × ℤ) : (lOp1 p).1 = -p.1 + 2 * p.2 + 1 := by
  rw [lOp1_def, fOp1_fst]
  ring

@[simp, grind =]
theorem lOp1_snd (p : ℤ × ℤ) : (lOp1 p).2 = p.2 := rfl

@[simp, grind =]
theorem lOp2_fst (p : ℤ × ℤ) : (lOp2 p).1 = p.1 := rfl

@[simp, grind =]
theorem lOp2_snd (p : ℤ × ℤ) : (lOp2 p).2 = 2 * p.1 - p.2 + 1 := by
  rw [lOp2_def, fOp2_snd]
  ring

/-- Rightward unit lattice step $M'(x, y) = (x + 1, y)$. -/
def mOp1 (p : ℤ × ℤ) : ℤ × ℤ := (p.1 + 1, p.2)

/-- Leftward unit lattice step $M''(x, y) = (x - 1, y)$. -/
def mOp2 (p : ℤ × ℤ) : ℤ × ℤ := (p.1 - 1, p.2)

/-- Upward unit lattice step $M'''(x, y) = (x, y + 1)$. -/
def mOp3 (p : ℤ × ℤ) : ℤ × ℤ := (p.1, p.2 + 1)

/-- Downward unit lattice step $M^{iv}(x, y) = (x, y - 1)$. -/
def mOp4 (p : ℤ × ℤ) : ℤ × ℤ := (p.1, p.2 - 1)

/-- Defining formula for `mOp1`. -/
theorem mOp1_def (p : ℤ × ℤ) : mOp1 p = (p.1 + 1, p.2) := rfl

/-- Defining formula for `mOp2`. -/
theorem mOp2_def (p : ℤ × ℤ) : mOp2 p = (p.1 - 1, p.2) := rfl

/-- Defining formula for `mOp3`. -/
theorem mOp3_def (p : ℤ × ℤ) : mOp3 p = (p.1, p.2 + 1) := rfl

/-- Defining formula for `mOp4`. -/
theorem mOp4_def (p : ℤ × ℤ) : mOp4 p = (p.1, p.2 - 1) := rfl

@[simp, grind =]
theorem mOp1_apply (x y : ℤ) : mOp1 (x, y) = (x + 1, y) := rfl

@[simp, grind =]
theorem mOp2_apply (x y : ℤ) : mOp2 (x, y) = (x - 1, y) := rfl

@[simp, grind =]
theorem mOp3_apply (x y : ℤ) : mOp3 (x, y) = (x, y + 1) := rfl

@[simp, grind =]
theorem mOp4_apply (x y : ℤ) : mOp4 (x, y) = (x, y - 1) := rfl

@[simp, grind =]
theorem mOp1_fst (p : ℤ × ℤ) : (mOp1 p).1 = p.1 + 1 := rfl

@[simp, grind =]
theorem mOp1_snd (p : ℤ × ℤ) : (mOp1 p).2 = p.2 := rfl

@[simp, grind =]
theorem mOp2_fst (p : ℤ × ℤ) : (mOp2 p).1 = p.1 - 1 := rfl

@[simp, grind =]
theorem mOp2_snd (p : ℤ × ℤ) : (mOp2 p).2 = p.2 := rfl

@[simp, grind =]
theorem mOp3_fst (p : ℤ × ℤ) : (mOp3 p).1 = p.1 := rfl

@[simp, grind =]
theorem mOp3_snd (p : ℤ × ℤ) : (mOp3 p).2 = p.2 + 1 := rfl

@[simp, grind =]
theorem mOp4_fst (p : ℤ × ℤ) : (mOp4 p).1 = p.1 := rfl

@[simp, grind =]
theorem mOp4_snd (p : ℤ × ℤ) : (mOp4 p).2 = p.2 - 1 := rfl

end Operators

section DiagTranslation

/-- Diagonal lattice translation $(x, y) \mapsto (x + h, y + h)$ by $h \in \mathbb{Z}$. -/
def diagTrans (h : ℤ) (p : ℤ × ℤ) : ℤ × ℤ := (p.1 + h, p.2 + h)

/-- Defining formula for `diagTrans`. -/
theorem diagTrans_def (h : ℤ) (p : ℤ × ℤ) : diagTrans h p = (p.1 + h, p.2 + h) := rfl

@[simp, grind =]
theorem diagTrans_apply (h x y : ℤ) : diagTrans h (x, y) = (x + h, y + h) := rfl

@[simp, grind =]
theorem diagTrans_fst (h : ℤ) (p : ℤ × ℤ) : (diagTrans h p).1 = p.1 + h := rfl

@[simp, grind =]
theorem diagTrans_snd (h : ℤ) (p : ℤ × ℤ) : (diagTrans h p).2 = p.2 + h := rfl

@[simp, grind =]
theorem diagTrans_zero (p : ℤ × ℤ) : diagTrans 0 p = p := by
  ext <;> simp

@[simp, grind =]
theorem diagTrans_diagTrans (h₁ h₂ : ℤ) (p : ℤ × ℤ) :
    diagTrans h₁ (diagTrans h₂ p) = diagTrans (h₁ + h₂) p := by
  ext <;> simp <;> ring

/-- Cancellation of opposite diagonal translations. -/
theorem diagTrans_neg_cancel (h : ℤ) (p : ℤ × ℤ) : diagTrans (-h) (diagTrans h p) = p := by
  simp

/-- Diagonal translation `diagTrans h` is injective on $\mathbb{Z} \times \mathbb{Z}$. -/
theorem diagTrans_injective (h : ℤ) : Function.Injective (diagTrans h) := by
  intro p q hpq
  have h1 := congrArg Prod.fst hpq
  have h2 := congrArg Prod.snd hpq
  simp only [diagTrans_fst, diagTrans_snd] at h1 h2
  ext <;> omega

/-- Diagonal translation `diagTrans h` is surjective on $\mathbb{Z} \times \mathbb{Z}$. -/
theorem diagTrans_surjective (h : ℤ) : Function.Surjective (diagTrans h) :=
  fun q ↦ ⟨diagTrans (-h) q, by simp⟩

/-- Invariance of an operator $f : \mathbb{Z}^2 \to \mathbb{Z}^2$ under diagonal translations
$(x, y) \mapsto (x + h, y + h)$. -/
def IsDiagTransInvariant (f : ℤ × ℤ → ℤ × ℤ) : Prop :=
  ∀ p h, f (diagTrans h p) = diagTrans h (f p)

/-- Unfolding characterization for `IsDiagTransInvariant`. -/
theorem isDiagTransInvariant_def (f : ℤ × ℤ → ℤ × ℤ) :
    IsDiagTransInvariant f ↔ ∀ p h, f (diagTrans h p) = diagTrans h (f p) := Iff.rfl

/-- Application form of diagonal translation invariance. -/
theorem IsDiagTransInvariant.apply {f : ℤ × ℤ → ℤ × ℤ} (hf : IsDiagTransInvariant f)
    (h : ℤ) (p : ℤ × ℤ) : f (diagTrans h p) = diagTrans h (f p) :=
  hf p h

/-- The identity map is diagonally translation invariant. -/
theorem isDiagTransInvariant_id : IsDiagTransInvariant id :=
  fun _ _ ↦ rfl

/-- Diagonal translation invariance is preserved under composition. -/
theorem IsDiagTransInvariant.comp {f g : ℤ × ℤ → ℤ × ℤ} (hf : IsDiagTransInvariant f)
    (hg : IsDiagTransInvariant g) : IsDiagTransInvariant (f ∘ g) :=
  fun p h ↦ by simp [hg.apply, hf.apply]

end DiagTranslation

section GeneralInvolutions

/-- For all integers `α` and `β`, `fOp1 α β` is not the identity map. -/
theorem fOp1_ne_id (α β : ℤ) : fOp1 α β ≠ id := by
  intro h
  have h0 := congrArg (fun f ↦ (f (0, 0)).1) h
  simp [fOp1_def] at h0

/-- For all integers `α` and `β`, `fOp2 α β` is not the identity map. -/
theorem fOp2_ne_id (α β : ℤ) : fOp2 α β ≠ id := by
  intro h
  have h0 := congrArg (fun f ↦ (f (0, 0)).2) h
  simp [fOp2_def] at h0

/-- Exact parameter characterization of involutivity for `fOp1 α β`: `α = -1`. -/
theorem fOp1_involutive_iff_eq_neg_one (α β : ℤ) :
    Function.Involutive (fOp1 α β) ↔ α = -1 := by
  constructor
  · intro h
    have h0 := congrArg Prod.fst (h (0, 0))
    simp only [fOp1_apply] at h0
    linarith
  · rintro rfl ⟨x, y⟩
    exact Prod.ext (by simp; ring) rfl

/-- Exact parameter characterization of involutivity for `fOp2 α β`: `α = -1`. -/
theorem fOp2_involutive_iff_eq_neg_one (α β : ℤ) :
    Function.Involutive (fOp2 α β) ↔ α = -1 := by
  constructor
  · intro h
    have h0 := congrArg Prod.snd (h (0, 0))
    simp only [fOp2_apply] at h0
    linarith
  · rintro rfl ⟨x, y⟩
    exact Prod.ext rfl (by simp; ring)

/-- Involutivity characterization for `fOp1 α β`. -/
theorem fOp1_involutive_iff (α β : ℤ) :
    Function.Involutive (fOp1 α β) ↔ (α = -1 ∨ fOp1 α β = id) := by
  rw [fOp1_involutive_iff_eq_neg_one]
  exact ⟨Or.inl, fun h ↦ h.elim id (fun hid ↦ absurd hid (fOp1_ne_id α β))⟩

/-- Involutivity characterization for `fOp2 α β`. -/
theorem fOp2_involutive_iff (α β : ℤ) :
    Function.Involutive (fOp2 α β) ↔ (α = -1 ∨ fOp2 α β = id) := by
  rw [fOp2_involutive_iff_eq_neg_one]
  exact ⟨Or.inl, fun h ↦ h.elim id (fun hid ↦ absurd hid (fOp2_ne_id α β))⟩

/-- Characterization of when `fOp1 α β` and `fOp2 α β` are simultaneously involutions. -/
theorem lemmaInvolutionsGeneral_involution (α β : ℤ) :
    (Function.Involutive (fOp1 α β) ∧ Function.Involutive (fOp2 α β)) ↔
      (α = -1 ∨ (fOp1 α β = id ∧ fOp2 α β = id)) := by
  rw [fOp1_involutive_iff_eq_neg_one, fOp2_involutive_iff_eq_neg_one]
  constructor
  · rintro ⟨h1, _⟩
    exact Or.inl h1
  · rintro (rfl | ⟨h1, _⟩)
    · exact ⟨rfl, rfl⟩
    · exact absurd h1 (fOp1_ne_id α β)

/-- `fOp1 α β` is diagonally translation invariant if and only if `α + β = 1`. -/
theorem fOp1_transInvariant_iff (α β : ℤ) :
    IsDiagTransInvariant (fOp1 α β) ↔ α + β = 1 := by
  constructor
  · intro h
    have h0 := congrArg Prod.fst (h (0, 0) 1)
    simp only [diagTrans_apply, fOp1_apply] at h0
    linarith
  · intro h ⟨x, y⟩ t
    refine Prod.ext ?_ rfl
    simp only [diagTrans_apply, fOp1_apply]
    have ht : (α + β) * t = t := by rw [h, one_mul]
    linarith

/-- `fOp2 α β` is diagonally translation invariant if and only if `α + β = 1`. -/
theorem fOp2_transInvariant_iff (α β : ℤ) :
    IsDiagTransInvariant (fOp2 α β) ↔ α + β = 1 := by
  constructor
  · intro h
    have h0 := congrArg Prod.snd (h (0, 0) 1)
    simp only [diagTrans_apply, fOp2_apply] at h0
    linarith
  · intro h ⟨x, y⟩ t
    refine Prod.ext rfl ?_
    simp only [diagTrans_apply, fOp2_apply]
    have ht : (α + β) * t = t := by rw [h, one_mul]
    linarith

/-- `fOp1 α β` and `fOp2 α β` are diagonally translation invariant if and only if `α + β = 1`. -/
theorem lemmaInvolutionsGeneral_transInvariant (α β : ℤ) :
    (IsDiagTransInvariant (fOp1 α β) ∧ IsDiagTransInvariant (fOp2 α β)) ↔ α + β = 1 := by
  rw [fOp1_transInvariant_iff, fOp2_transInvariant_iff, and_self]

/-- `fOp1 α β` and `fOp2 α β` are both involutions and diagonally translation invariant if and
only if `(α, β) = (-1, 2)` or both operators equal the identity. -/
theorem lemmaInvolutionsGeneral_both (α β : ℤ) :
    (Function.Involutive (fOp1 α β) ∧ Function.Involutive (fOp2 α β) ∧
      IsDiagTransInvariant (fOp1 α β) ∧ IsDiagTransInvariant (fOp2 α β)) ↔
      ((α = -1 ∧ β = 2) ∨ (fOp1 α β = id ∧ fOp2 α β = id)) := by
  rw [fOp1_involutive_iff_eq_neg_one, fOp2_involutive_iff_eq_neg_one,
    fOp1_transInvariant_iff, fOp2_transInvariant_iff]
  constructor
  · rintro ⟨rfl, _, hsum, _⟩
    exact Or.inl ⟨rfl, by linarith⟩
  · rintro (⟨rfl, rfl⟩ | ⟨h1, _⟩)
    · exact ⟨rfl, rfl, by norm_num, by norm_num⟩
    · exact absurd h1 (fOp1_ne_id α β)

end GeneralInvolutions

section SpecialOperators

/-- `kOp1` is an involution on $\mathbb{Z} \times \mathbb{Z}$. -/
theorem kOp1_involutive : Function.Involutive kOp1 := by
  rw [kOp1_eq_fOp1, fOp1_involutive_iff_eq_neg_one]

/-- `kOp2` is an involution on $\mathbb{Z} \times \mathbb{Z}$. -/
theorem kOp2_involutive : Function.Involutive kOp2 := by
  rw [kOp2_eq_fOp2, fOp2_involutive_iff_eq_neg_one]

@[simp, grind =]
theorem kOp1_kOp1 (p : ℤ × ℤ) : kOp1 (kOp1 p) = p :=
  kOp1_involutive p

@[simp, grind =]
theorem kOp2_kOp2 (p : ℤ × ℤ) : kOp2 (kOp2 p) = p :=
  kOp2_involutive p

/-- `kOp1` is not diagonally translation invariant. -/
theorem not_isDiagTransInvariant_kOp1 : ¬ IsDiagTransInvariant kOp1 := by
  rw [kOp1_eq_fOp1, fOp1_transInvariant_iff]
  norm_num

/-- `kOp2` is not diagonally translation invariant. -/
theorem not_isDiagTransInvariant_kOp2 : ¬ IsDiagTransInvariant kOp2 := by
  rw [kOp2_eq_fOp2, fOp2_transInvariant_iff]
  norm_num

/-- `lOp1` is an involution on $\mathbb{Z} \times \mathbb{Z}$. -/
theorem lOp1_involutive : Function.Involutive lOp1 := by
  rw [lOp1_eq_fOp1, fOp1_involutive_iff_eq_neg_one]

/-- `lOp2` is an involution on $\mathbb{Z} \times \mathbb{Z}$. -/
theorem lOp2_involutive : Function.Involutive lOp2 := by
  rw [lOp2_eq_fOp2, fOp2_involutive_iff_eq_neg_one]

@[simp, grind =]
theorem lOp1_lOp1 (p : ℤ × ℤ) : lOp1 (lOp1 p) = p :=
  lOp1_involutive p

@[simp, grind =]
theorem lOp2_lOp2 (p : ℤ × ℤ) : lOp2 (lOp2 p) = p :=
  lOp2_involutive p

/-- `lOp1` is diagonally translation invariant. -/
theorem isDiagTransInvariant_lOp1 : IsDiagTransInvariant lOp1 := by
  rw [lOp1_eq_fOp1, fOp1_transInvariant_iff]
  norm_num

/-- `lOp2` is diagonally translation invariant. -/
theorem isDiagTransInvariant_lOp2 : IsDiagTransInvariant lOp2 := by
  rw [lOp2_eq_fOp2, fOp2_transInvariant_iff]
  norm_num

@[simp, grind =]
theorem lOp1_diagTrans (h : ℤ) (p : ℤ × ℤ) :
    lOp1 (diagTrans h p) = diagTrans h (lOp1 p) :=
  isDiagTransInvariant_lOp1.apply h p

@[simp, grind =]
theorem lOp2_diagTrans (h : ℤ) (p : ℤ × ℤ) :
    lOp2 (diagTrans h p) = diagTrans h (lOp2 p) :=
  isDiagTransInvariant_lOp2.apply h p

/-- `mOp1` is diagonally translation invariant. -/
theorem isDiagTransInvariant_mOp1 : IsDiagTransInvariant mOp1 := by
  intro ⟨x, y⟩ h
  exact Prod.ext (by simp; ring) rfl

/-- `mOp2` is diagonally translation invariant. -/
theorem isDiagTransInvariant_mOp2 : IsDiagTransInvariant mOp2 := by
  intro ⟨x, y⟩ h
  exact Prod.ext (by simp; ring) rfl

/-- `mOp3` is diagonally translation invariant. -/
theorem isDiagTransInvariant_mOp3 : IsDiagTransInvariant mOp3 := by
  intro ⟨x, y⟩ h
  exact Prod.ext rfl (by simp; ring)

/-- `mOp4` is diagonally translation invariant. -/
theorem isDiagTransInvariant_mOp4 : IsDiagTransInvariant mOp4 := by
  intro ⟨x, y⟩ h
  exact Prod.ext rfl (by simp; ring)

@[simp, grind =]
theorem mOp1_diagTrans (h : ℤ) (p : ℤ × ℤ) :
    mOp1 (diagTrans h p) = diagTrans h (mOp1 p) :=
  isDiagTransInvariant_mOp1.apply h p

@[simp, grind =]
theorem mOp2_diagTrans (h : ℤ) (p : ℤ × ℤ) :
    mOp2 (diagTrans h p) = diagTrans h (mOp2 p) :=
  isDiagTransInvariant_mOp2.apply h p

@[simp, grind =]
theorem mOp3_diagTrans (h : ℤ) (p : ℤ × ℤ) :
    mOp3 (diagTrans h p) = diagTrans h (mOp3 p) :=
  isDiagTransInvariant_mOp3.apply h p

@[simp, grind =]
theorem mOp4_diagTrans (h : ℤ) (p : ℤ × ℤ) :
    mOp4 (diagTrans h p) = diagTrans h (mOp4 p) :=
  isDiagTransInvariant_mOp4.apply h p

@[simp, grind =]
theorem mOp1_mOp2 (p : ℤ × ℤ) : mOp1 (mOp2 p) = p := by
  ext <;> simp

@[simp, grind =]
theorem mOp2_mOp1 (p : ℤ × ℤ) : mOp2 (mOp1 p) = p := by
  ext <;> simp

@[simp, grind =]
theorem mOp3_mOp4 (p : ℤ × ℤ) : mOp3 (mOp4 p) = p := by
  ext <;> simp

@[simp, grind =]
theorem mOp4_mOp3 (p : ℤ × ℤ) : mOp4 (mOp3 p) = p := by
  ext <;> simp

/-- `mOp1` and `mOp2` are inverses (`mOp1 ∘ mOp2 = id`). -/
theorem mOp1_comp_mOp2 : mOp1 ∘ mOp2 = id :=
  funext mOp1_mOp2

/-- `mOp2` and `mOp1` are inverses (`mOp2 ∘ mOp1 = id`). -/
theorem mOp2_comp_mOp1 : mOp2 ∘ mOp1 = id :=
  funext mOp2_mOp1

/-- `mOp3` and `mOp4` are inverses (`mOp3 ∘ mOp4 = id`). -/
theorem mOp3_comp_mOp4 : mOp3 ∘ mOp4 = id :=
  funext mOp3_mOp4

/-- `mOp4` and `mOp3` are inverses (`mOp4 ∘ mOp3 = id`). -/
theorem mOp4_comp_mOp3 : mOp4 ∘ mOp3 = id :=
  funext mOp4_mOp3

end SpecialOperators

end Papers.arxiv_2403_14894
