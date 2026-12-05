module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ivan Kaygorodov, Yury Volkov,
   "Degenerations of noncommutative Heisenberg algebras", arXiv:2406.07557,
   https://arxiv.org/abs/2406.07557, DOI: https://doi.org/10.1080/00927872.2023.2202752. Public
   domain dedication under CC0 1.0 (https://creativecommons.org/publicdomain/zero/1.0/),
   provided without warranties (see
   https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications: formalized in
   Lean 4; no endorsement by the original authors is implied. See
   Papers/arxiv_2406_07557/README.md.
-/

public import Mathlib.Algebra.Polynomial.RingDivision
public import Mathlib.Analysis.Complex.Basic
public import Mathlib.LinearAlgebra.Matrix.Determinant.Basic

/-!
# Canonical Complex Parameter Domains and Matrix-Pencil Polynomial Invariants

This module formalizes the canonical complex parameter sets $\mathbb{C}_{|\cdot| \le 1}$ and
$\mathbb{C}_{\ge 0}$, their inversion and total-order uniqueness lemmas, the quadratic
matrix-pencil polynomial factor $(1 - \gamma X)(\gamma - X)$, and the congruence-covariant
matrix-pencil determinant $\det(M - X M^T)$ from Ivan Kaygorodov and Yury Volkov,
*Degenerations of noncommutative Heisenberg algebras*, Communications in Algebra (2023)
(`arXiv:2406.07557v1`).

## Main declarations

* `Papers.arxiv_2406_07557.inClosedUnitHalfDisk`,
  `Papers.arxiv_2406_07557.inRightHalfPlane`: the canonical complex parameter domains
  $\mathbb{C}_{|\cdot| \le 1}$ and $\mathbb{C}_{\ge 0}$, together with inversion dichotomy,
  total antisymmetric ordering, and boundary uniqueness lemmas.
* `Papers.arxiv_2406_07557.pencilQuadFactor`,
  `Papers.arxiv_2406_07557.rootMultiplicity_pencilQuadFactor_of_inClosedUnitHalfDisk`,
  `Papers.arxiv_2406_07557.multiset_eq_of_pencilQuadFactor_mul_eq`,
  `Papers.arxiv_2406_07557.eq_of_pencilQuadFactor_mul_eq_of_inRightHalfPlane`: quadratic
  matrix-pencil factors and parameter uniqueness on $\mathbb{C}_{|\cdot| \le 1}$.
* `Papers.arxiv_2406_07557.matrixPencilPoly`,
  `Papers.arxiv_2406_07557.matrixPencilPoly_congr`: congruence-covariant polynomial determinant
  $\det(M - X M^T)$.

## Source correspondence

* `main.tex`, lines 377–388 (canonical parameter domains
  $\mathbb{C}_{|\cdot| \le 1}$ and $\mathbb{C}_{\ge 0}$) and lines 263–391 (matrix congruence
  classification invariants).
-/

@[expose] public section

namespace Papers.arxiv_2406_07557

open scoped ComplexConjugate Matrix

/-! ### Canonical Complex Parameter Domains -/

/-- The half-closed complex unit disk
$\mathbb{C}_{|\cdot| \le 1} = \{z \in \mathbb{C} : |z| < 1\} \cup
\{z \in \mathbb{C} : |z| = 1 \text{ and } \mathrm{Im}(z) \ge 0\}$, selecting a unique representative
from each $\{z, z^{-1}\}$ orbit on $\mathbb{C}^\times$. -/
def inClosedUnitHalfDisk (z : ℂ) : Prop := ‖z‖ < 1 ∨ (‖z‖ = 1 ∧ 0 ≤ z.im)

lemma inClosedUnitHalfDisk_def (z : ℂ) :
    inClosedUnitHalfDisk z = (‖z‖ < 1 ∨ (‖z‖ = 1 ∧ 0 ≤ z.im)) := rfl

@[simp, grind =] lemma inClosedUnitHalfDisk_iff (z : ℂ) :
    inClosedUnitHalfDisk z ↔ ‖z‖ < 1 ∨ (‖z‖ = 1 ∧ 0 ≤ z.im) := Iff.rfl

/-- The half-closed complex right half-plane
$\mathbb{C}_{\ge 0} = \{z \in \mathbb{C} : \mathrm{Re}(z) > 0\} \cup
\{z \in \mathbb{C} : \mathrm{Re}(z) = 0 \text{ and } \mathrm{Im}(z) \ge 0\}$, inducing a total
antisymmetric order on $\mathbb{C}$ via $w \preceq z \iff z - w \in \mathbb{C}_{\ge 0}$. -/
def inRightHalfPlane (z : ℂ) : Prop := 0 < z.re ∨ (z.re = 0 ∧ 0 ≤ z.im)

lemma inRightHalfPlane_def (z : ℂ) :
    inRightHalfPlane z = (0 < z.re ∨ (z.re = 0 ∧ 0 ≤ z.im)) := rfl

@[simp, grind =] lemma inRightHalfPlane_iff (z : ℂ) :
    inRightHalfPlane z ↔ 0 < z.re ∨ (z.re = 0 ∧ 0 ≤ z.im) := Iff.rfl

/-- Zero lies in $\mathbb{C}_{|\cdot| \le 1}$. -/
theorem inClosedUnitHalfDisk_zero : inClosedUnitHalfDisk 0 := by simp
/-- One lies in $\mathbb{C}_{|\cdot| \le 1}$. -/
theorem inClosedUnitHalfDisk_one : inClosedUnitHalfDisk 1 := by simp
/-- Minus one lies in $\mathbb{C}_{|\cdot| \le 1}$. -/
theorem inClosedUnitHalfDisk_neg_one : inClosedUnitHalfDisk (-1) := by simp
/-- The imaginary unit $i$ lies in $\mathbb{C}_{|\cdot| \le 1}$. -/
theorem inClosedUnitHalfDisk_I : inClosedUnitHalfDisk Complex.I := by simp
/-- Negative imaginary unit $-i$ does not lie in $\mathbb{C}_{|\cdot| \le 1}$. -/
theorem not_inClosedUnitHalfDisk_neg_I : ¬ inClosedUnitHalfDisk (-Complex.I) := by simp

/-- Zero lies in $\mathbb{C}_{\ge 0}$. -/
theorem inRightHalfPlane_zero : inRightHalfPlane 0 := by simp
/-- One lies in $\mathbb{C}_{\ge 0}$. -/
theorem inRightHalfPlane_one : inRightHalfPlane 1 := by simp
/-- Minus one does not lie in $\mathbb{C}_{\ge 0}$. -/
theorem not_inRightHalfPlane_neg_one : ¬ inRightHalfPlane (-1) := by simp
/-- The imaginary unit $i$ lies in $\mathbb{C}_{\ge 0}$. -/
theorem inRightHalfPlane_I : inRightHalfPlane Complex.I := by simp
/-- Negative imaginary unit $-i$ does not lie in $\mathbb{C}_{\ge 0}$. -/
theorem not_inRightHalfPlane_neg_I : ¬ inRightHalfPlane (-Complex.I) := by simp

/-- A real number $r$ viewed in $\mathbb{C}$ belongs to $\mathbb{C}_{|\cdot| \le 1}$ if and only if
$-1 \le r \le 1$. -/
theorem ofReal_mem_inClosedUnitHalfDisk_iff (r : ℝ) :
    inClosedUnitHalfDisk (r : ℂ) ↔ -1 ≤ r ∧ r ≤ 1 := by
  rw [inClosedUnitHalfDisk_iff, Complex.norm_real, Real.norm_eq_abs, Complex.ofReal_im]
  constructor
  · rintro (hlt | ⟨heq, -⟩)
    · exact abs_le.mp (le_of_lt hlt)
    · exact abs_le.mp (le_of_eq heq)
  · intro ⟨hlo, hhi⟩
    rcases lt_or_eq_of_le (abs_le.mpr ⟨hlo, hhi⟩) with hlt | heq
    · exact Or.inl hlt
    · exact Or.inr ⟨heq, le_rfl⟩

/-- A real number $r$ viewed in $\mathbb{C}$ belongs to $\mathbb{C}_{\ge 0}$ if and only if
$0 \le r$. -/
theorem ofReal_mem_inRightHalfPlane_iff (r : ℝ) : inRightHalfPlane (r : ℂ) ↔ 0 ≤ r := by
  rw [inRightHalfPlane_iff, Complex.ofReal_re, Complex.ofReal_im]
  constructor
  · rintro (hpos | ⟨rfl, -⟩)
    · exact le_of_lt hpos
    · exact le_rfl
  · intro hr
    rcases lt_or_eq_of_le hr with hlt | heq
    · exact Or.inl hlt
    · exact Or.inr ⟨heq.symm, le_rfl⟩

/-- Every element of $\mathbb{C}_{|\cdot| \le 1}$ has norm at most $1$. -/
theorem norm_le_one_of_inClosedUnitHalfDisk {z : ℂ} (h : inClosedUnitHalfDisk z) : ‖z‖ ≤ 1 := by
  rcases h with hlt | ⟨heq, -⟩
  · exact le_of_lt hlt
  · exact le_of_eq heq

/-- Every element of $\mathbb{C}_{\ge 0}$ has nonnegative real part. -/
theorem re_nonneg_of_inRightHalfPlane {z : ℂ} (h : inRightHalfPlane z) : 0 ≤ z.re := by
  rcases h with hpos | ⟨hzero, -⟩
  · exact le_of_lt hpos
  · exact le_of_eq hzero.symm

/-- For every nonzero complex number $z$, at least one of $z$ and $z^{-1}$ lies in
$\mathbb{C}_{|\cdot| \le 1}$. -/
theorem inClosedUnitHalfDisk_or_inv {z : ℂ} (hz : z ≠ 0) :
    inClosedUnitHalfDisk z ∨ inClosedUnitHalfDisk z⁻¹ := by
  have hprod : ‖z‖ * ‖z⁻¹‖ = 1 := by rw [← norm_mul, mul_inv_cancel₀ hz, norm_one]
  rcases lt_trichotomy ‖z‖ 1 with hlt | heq | hgt
  · exact Or.inl (Or.inl hlt)
  · rcases le_or_gt 0 z.im with him | him
    · exact Or.inl (Or.inr ⟨heq, him⟩)
    · right; right
      refine ⟨by nlinarith, ?_⟩
      rw [Complex.inv_eq_conj heq, Complex.conj_im]; linarith
  · right; left; nlinarith [norm_nonneg z⁻¹]

/-- If $z, w \in \mathbb{C}_{|\cdot| \le 1}$ satisfy $z w = 1$, then $w = z$ and
$z \in \{1, -1\}$. -/
theorem eq_of_inClosedUnitHalfDisk_of_mul_eq_one {z w : ℂ}
    (hz : inClosedUnitHalfDisk z) (hw : inClosedUnitHalfDisk w) (hmul : z * w = 1) :
    w = z ∧ (z = 1 ∨ z = -1) := by
  have hnz : ‖z‖ ≤ 1 := norm_le_one_of_inClosedUnitHalfDisk hz
  have hnw : ‖w‖ ≤ 1 := norm_le_one_of_inClosedUnitHalfDisk hw
  have hprod : ‖z‖ * ‖w‖ = 1 := by rw [← norm_mul, hmul, norm_one]
  have hnorm_z : ‖z‖ = 1 := by nlinarith [norm_nonneg z, norm_nonneg w]
  have hnorm_w : ‖w‖ = 1 := by nlinarith [norm_nonneg z, norm_nonneg w]
  have hzim_nonneg : 0 ≤ z.im := by
    rcases hz with hlt | ⟨-, him⟩
    · linarith
    · exact him
  have hwim_nonneg : 0 ≤ w.im := by
    rcases hw with hlt | ⟨-, him⟩
    · linarith
    · exact him
  have hw_eq_conj : w = conj z :=
    (eq_inv_of_mul_eq_one_right hmul).trans (Complex.inv_eq_conj hnorm_z)
  have hzim : z.im = 0 := by
    have hwim : w.im = -z.im := by rw [hw_eq_conj, Complex.conj_im]
    linarith
  have hzre_sq : z.re ^ 2 = 1 := by
    have hsq := Complex.sq_norm_sub_sq_im z; rw [hnorm_z, hzim] at hsq; linarith
  have hz_cases : z = 1 ∨ z = -1 := by
    rcases sq_eq_one_iff.mp hzre_sq with hre | hre
    · exact Or.inl (Complex.ext (by simpa using hre) (by simpa using hzim))
    · exact Or.inr (Complex.ext (by simpa using hre) (by simpa using hzim))
  refine ⟨?_, hz_cases⟩
  rcases hz_cases with rfl | rfl
  · simpa using hmul
  · linear_combination -hmul

/-- If a nonzero complex number $z$ and its inverse $z^{-1}$ both lie in
$\mathbb{C}_{|\cdot| \le 1}$, then $z = 1$ or $z = -1$. -/
theorem eq_one_or_neg_one_of_inClosedUnitHalfDisk_and_inv {z : ℂ}
    (hz0 : z ≠ 0) (hz : inClosedUnitHalfDisk z) (hzi : inClosedUnitHalfDisk z⁻¹) :
    z = 1 ∨ z = -1 :=
  (eq_of_inClosedUnitHalfDisk_of_mul_eq_one hz hzi (mul_inv_cancel₀ hz0)).2

/-- If $z, w \in \mathbb{C}_{|\cdot| \le 1}$ with $z \neq 0$ and $w \in \{z, z^{-1}\}$, then
$w = z$. -/
theorem eq_of_inClosedUnitHalfDisk_of_eq_or_eq_inv {z w : ℂ}
    (hz0 : z ≠ 0) (hz : inClosedUnitHalfDisk z) (hw : inClosedUnitHalfDisk w)
    (hwz : w = z ∨ w = z⁻¹) : w = z := by
  rcases hwz with rfl | rfl
  · rfl
  · exact (eq_of_inClosedUnitHalfDisk_of_mul_eq_one hz hw (mul_inv_cancel₀ hz0)).1

/-- For any two complex numbers $z$ and $w$, either $z - w \in \mathbb{C}_{\ge 0}$ or
$w - z \in \mathbb{C}_{\ge 0}$. -/
theorem inRightHalfPlane_sub_total (z w : ℂ) :
    inRightHalfPlane (z - w) ∨ inRightHalfPlane (w - z) := by
  rcases lt_trichotomy w.re z.re with hlt | heq | hgt
  · exact Or.inl (Or.inl (by simp [hlt]))
  · rcases le_or_gt w.im z.im with him | him
    · exact Or.inl (Or.inr ⟨by simp [heq], by simp [him]⟩)
    · exact Or.inr (Or.inr ⟨by simp [heq], by simp [le_of_lt him]⟩)
  · exact Or.inr (Or.inl (by simp [hgt]))

/-- Antisymmetry of the order induced by $\mathbb{C}_{\ge 0}$: if both $z - w$ and $w - z$ lie in
$\mathbb{C}_{\ge 0}$, then $z = w$. -/
theorem eq_of_inRightHalfPlane_sub_and_symm {z w : ℂ}
    (h1 : inRightHalfPlane (z - w)) (h2 : inRightHalfPlane (w - z)) : z = w := by
  have hre1 : 0 ≤ (z - w).re := re_nonneg_of_inRightHalfPlane h1
  have hre2 : 0 ≤ (w - z).re := re_nonneg_of_inRightHalfPlane h2
  simp only [Complex.sub_re] at hre1 hre2
  have hre : z.re = w.re := by linarith
  have him1 : 0 ≤ z.im - w.im := by
    rcases h1 with hpos | ⟨-, him⟩
    · simp only [Complex.sub_re] at hpos; linarith
    · simpa [Complex.sub_im] using him
  have him2 : 0 ≤ w.im - z.im := by
    rcases h2 with hpos | ⟨-, him⟩
    · simp only [Complex.sub_re] at hpos; linarith
    · simpa [Complex.sub_im] using him
  exact Complex.ext hre (by linarith)

/-- For distinct parameters $\lambda, \mu \in \mathbb{C}_{|\cdot| \le 1}$, the quantity
$1 - \lambda \mu$ is nonzero. -/
theorem one_sub_mul_ne_zero_of_inClosedUnitHalfDisk {lam mu : ℂ}
    (hlam : inClosedUnitHalfDisk lam) (hmu : inClosedUnitHalfDisk mu) (hne : mu ≠ lam) :
    1 - lam * mu ≠ 0 := by
  intro hzero
  exact hne (eq_of_inClosedUnitHalfDisk_of_mul_eq_one hlam hmu (sub_eq_zero.mp hzero).symm).1

/-- If $\mu \in \mathbb{C}_{|\cdot| \le 1}$ satisfies $-1 - \mu \in \mathbb{C}_{\ge 0}$, then
$\mu = -1$. -/
theorem eq_neg_one_of_neg_one_sub_inRightHalfPlane {mu : ℂ}
    (hmu : inClosedUnitHalfDisk mu) (hord : inRightHalfPlane (-1 - mu)) : mu = -1 := by
  have hnorm : ‖mu‖ ≤ 1 := norm_le_one_of_inClosedUnitHalfDisk hmu
  have hre_ge : -1 ≤ mu.re := (abs_le.mp ((Complex.abs_re_le_norm mu).trans hnorm)).1
  have hre_le : mu.re ≤ -1 := by
    have hnonneg := re_nonneg_of_inRightHalfPlane hord
    simp only [Complex.sub_re, Complex.neg_re, Complex.one_re] at hnonneg; linarith
  have hre : mu.re = -1 := le_antisymm hre_le hre_ge
  have him : mu.im = 0 := by
    have hsq := Complex.sq_norm_sub_sq_re mu
    have hnorm_sq : ‖mu‖ ^ 2 ≤ 1 := by nlinarith [norm_nonneg mu]
    rw [hre] at hsq; nlinarith [sq_nonneg mu.im]
  exact Complex.ext (by simpa using hre) (by simpa using him)

/-- If $\lambda \in \mathbb{C}_{|\cdot| \le 1}$ satisfies $\lambda - 1 \in \mathbb{C}_{\ge 0}$,
then $\lambda = 1$. -/
theorem eq_one_of_sub_one_inRightHalfPlane {lam : ℂ}
    (hlam : inClosedUnitHalfDisk lam) (hord : inRightHalfPlane (lam - 1)) : lam = 1 := by
  have hnorm : ‖lam‖ ≤ 1 := norm_le_one_of_inClosedUnitHalfDisk hlam
  have hre_le : lam.re ≤ 1 := (abs_le.mp ((Complex.abs_re_le_norm lam).trans hnorm)).2
  have hre_ge : 1 ≤ lam.re := by
    have hnonneg := re_nonneg_of_inRightHalfPlane hord
    simp only [Complex.sub_re, Complex.one_re] at hnonneg; linarith
  have hre : lam.re = 1 := le_antisymm hre_le hre_ge
  have him : lam.im = 0 := by
    have hsq := Complex.sq_norm_sub_sq_re lam
    have hnorm_sq : ‖lam‖ ^ 2 ≤ 1 := by nlinarith [norm_nonneg lam]
    rw [hre] at hsq; nlinarith [sq_nonneg lam.im]
  exact Complex.ext (by simpa using hre) (by simpa using him)

/-! ### Quadratic Matrix-Pencil Factor and Congruence-Covariant Pencil Determinant -/

/-- The quadratic (or linear at $\gamma = 0$) pencil factor
$(1 - \gamma X)(\gamma - X) \in \mathbb{C}[X]$ arising from the $2 \times 2$ pencil block
$\begin{pmatrix} 0 & 1 - \gamma X \\ \gamma - X & 0 \end{pmatrix}$. -/
noncomputable def pencilQuadFactor (γ : ℂ) : Polynomial ℂ :=
  (1 - Polynomial.C γ * Polynomial.X) * (Polynomial.C γ - Polynomial.X)

lemma pencilQuadFactor_def (γ : ℂ) :
    pencilQuadFactor γ =
      (1 - Polynomial.C γ * Polynomial.X) * (Polynomial.C γ - Polynomial.X) := rfl

@[simp, grind =] lemma eval_pencilQuadFactor (γ z : ℂ) :
    (pencilQuadFactor γ).eval z = (1 - γ * z) * (γ - z) := by simp [pencilQuadFactor_def]

/-- For every $\gamma \in \mathbb{C}$, the polynomial `pencilQuadFactor γ` is nonzero. -/
theorem pencilQuadFactor_ne_zero (γ : ℂ) : pencilQuadFactor γ ≠ 0 := by
  rcases eq_or_ne γ 0 with rfl | hγ
  · intro hzero; have hev := congr_arg (Polynomial.eval 1) hzero; simp at hev
  · intro hzero
    have hev := congr_arg (Polynomial.eval 0) hzero
    rw [eval_pencilQuadFactor, Polynomial.eval_zero] at hev; simp [hγ] at hev

/-- For $z, \gamma \in \mathbb{C}_{|\cdot| \le 1}$, $z$ is a root of `pencilQuadFactor γ` if and
only if $z = \gamma$. -/
theorem isRoot_pencilQuadFactor_iff_of_inClosedUnitHalfDisk {z γ : ℂ}
    (hz : inClosedUnitHalfDisk z) (hγ : inClosedUnitHalfDisk γ) :
    (pencilQuadFactor γ).IsRoot z ↔ z = γ := by
  rw [Polynomial.IsRoot.def, eval_pencilQuadFactor, mul_eq_zero]
  constructor
  · rintro (hmul | hsub)
    · exact (eq_of_inClosedUnitHalfDisk_of_mul_eq_one hγ hz (sub_eq_zero.mp hmul).symm).1
    · exact (sub_eq_zero.mp hsub).symm
  · rintro rfl; exact Or.inr (sub_self z)

/-- Root multiplicity of `pencilQuadFactor γ` at $z$ when both $z$ and $\gamma$ lie in
$\mathbb{C}_{|\cdot| \le 1}$. -/
theorem rootMultiplicity_pencilQuadFactor_of_inClosedUnitHalfDisk {z γ : ℂ}
    (hz : inClosedUnitHalfDisk z) (hγ : inClosedUnitHalfDisk γ) :
    (pencilQuadFactor γ).rootMultiplicity z =
      if z = γ then (if γ = 1 ∨ γ = -1 then 2 else 1) else 0 := by
  have hfac2 :
      Polynomial.C γ - Polynomial.X = Polynomial.C (-1 : ℂ) * (Polynomial.X - Polynomial.C γ) := by
    ext n; simp
  have hrm2 : (Polynomial.C γ - Polynomial.X).rootMultiplicity z = if z = γ then 1 else 0 := by
    rw [hfac2, Polynomial.rootMultiplicity_C_mul (by norm_num : (-1 : ℂ) ≠ 0),
      Polynomial.rootMultiplicity_X_sub_C]
  rcases eq_or_ne γ 0 with rfl | hγ0
  · have hp0 : pencilQuadFactor 0 = Polynomial.C (0 : ℂ) - Polynomial.X := by
      simp [pencilQuadFactor_def]
    rw [hp0, hrm2]
    split_ifs with hz0 hpm
    · exfalso; rcases hpm with h1 | hm1
      · norm_num at h1
      · norm_num at hm1
    · rfl
    · rfl
  · have hfac1 :
        1 - Polynomial.C γ * Polynomial.X =
          Polynomial.C (-γ) * (Polynomial.X - Polynomial.C γ⁻¹) := by
      have hmul : Polynomial.C γ * Polynomial.C γ⁻¹ = (1 : Polynomial ℂ) := by
        rw [← map_mul, mul_inv_cancel₀ hγ0, map_one]
      rw [map_neg]; linear_combination -hmul
    have hrm1 :
        (1 - Polynomial.C γ * Polynomial.X).rootMultiplicity z = if z = γ⁻¹ then 1 else 0 := by
      rw [hfac1, Polynomial.rootMultiplicity_C_mul (neg_ne_zero.mpr hγ0),
        Polynomial.rootMultiplicity_X_sub_C]
    rw [pencilQuadFactor_def, Polynomial.rootMultiplicity_mul (pencilQuadFactor_ne_zero γ),
      hrm1, hrm2]
    by_cases hzg : z = γ
    · subst hzg
      by_cases hpm : z = 1 ∨ z = -1
      · have hinv : z = z⁻¹ := by rcases hpm with rfl | rfl <;> norm_num
        simp [hpm, ← hinv]
      · have hinv : z ≠ z⁻¹ := fun heq ↦
          hpm (eq_one_or_neg_one_of_inClosedUnitHalfDisk_and_inv hγ0 hz (heq ▸ hz))
        simp [hpm, hinv]
    · have hinv : z ≠ γ⁻¹ := by
        intro heq
        have hpm := eq_one_or_neg_one_of_inClosedUnitHalfDisk_and_inv hγ0 hγ (heq ▸ hz)
        apply hzg; rcases hpm with rfl | rfl <;> simpa using heq
      simp [hzg, hinv]

/-- Multiset uniqueness of canonical parameters from equality of quadratic matrix-pencil products
up to a nonzero scalar multiple. -/
theorem multiset_eq_of_pencilQuadFactor_mul_eq {α β τ₁ τ₂ c : ℂ}
    (hα : inClosedUnitHalfDisk α) (hβ : inClosedUnitHalfDisk β)
    (hτ₁ : inClosedUnitHalfDisk τ₁) (hτ₂ : inClosedUnitHalfDisk τ₂) (hc : c ≠ 0)
    (heq : pencilQuadFactor τ₁ * pencilQuadFactor τ₂ =
      Polynomial.C c * (pencilQuadFactor α * pencilQuadFactor β)) :
    (τ₁ = α ∧ τ₂ = β) ∨ (τ₁ = β ∧ τ₂ = α) := by
  have heval : ∀ z : ℂ,
      (pencilQuadFactor τ₁).eval z * (pencilQuadFactor τ₂).eval z = 0 ↔
        (pencilQuadFactor α).eval z * (pencilQuadFactor β).eval z = 0 := by
    intro z
    have hz_eq :
        (pencilQuadFactor τ₁).eval z * (pencilQuadFactor τ₂).eval z =
          c * ((pencilQuadFactor α).eval z * (pencilQuadFactor β).eval z) := by
      simpa [Polynomial.eval_mul, Polynomial.eval_C] using congr_arg (Polynomial.eval z) heq
    rw [hz_eq]
    exact ⟨fun h ↦ (mul_eq_zero.mp h).resolve_left hc, fun h ↦ mul_eq_zero_of_right c h⟩
  have hmem : ∀ {z : ℂ}, inClosedUnitHalfDisk z → (z = τ₁ ∨ z = τ₂ ↔ z = α ∨ z = β) := by
    intro z hz
    rw [← isRoot_pencilQuadFactor_iff_of_inClosedUnitHalfDisk hz hτ₁,
      ← isRoot_pencilQuadFactor_iff_of_inClosedUnitHalfDisk hz hτ₂,
      ← isRoot_pencilQuadFactor_iff_of_inClosedUnitHalfDisk hz hα,
      ← isRoot_pencilQuadFactor_iff_of_inClosedUnitHalfDisk hz hβ,
      Polynomial.IsRoot.def, Polynomial.IsRoot.def, Polynomial.IsRoot.def, Polynomial.IsRoot.def,
      ← mul_eq_zero, ← mul_eq_zero]
    exact heval z
  have hτ₁_mem : τ₁ = α ∨ τ₁ = β := (hmem hτ₁).mp (Or.inl rfl)
  have hτ₂_mem : τ₂ = α ∨ τ₂ = β := (hmem hτ₂).mp (Or.inr rfl)
  have hα_mem : α = τ₁ ∨ α = τ₂ := (hmem hα).mpr (Or.inl rfl)
  have hβ_mem : β = τ₁ ∨ β = τ₂ := (hmem hβ).mpr (Or.inr rfl)
  by_cases h1 : τ₁ = α
  · left; refine ⟨h1, ?_⟩; by_contra h2
    rcases hβ_mem with hβ1 | hβ2
    · rcases hτ₂_mem with hτ₂a | hτ₂b
      · exact h2 (hτ₂a.trans (h1.symm.trans hβ1.symm))
      · exact h2 hτ₂b
    · exact h2 hβ2.symm
  · exact Or.inr ⟨hτ₁_mem.resolve_left h1, (hα_mem.resolve_left (Ne.symm h1)).symm⟩

/-- Ordered uniqueness of canonical parameters on $\mathbb{C}_{|\cdot| \le 1}$ with
$\alpha - \beta \in \mathbb{C}_{\ge 0}$ and $\tau_1 - \tau_2 \in \mathbb{C}_{\ge 0}$. -/
theorem eq_of_pencilQuadFactor_mul_eq_of_inRightHalfPlane {α β τ₁ τ₂ c : ℂ}
    (hα : inClosedUnitHalfDisk α) (hβ : inClosedUnitHalfDisk β)
    (hτ₁ : inClosedUnitHalfDisk τ₁) (hτ₂ : inClosedUnitHalfDisk τ₂)
    (hord_αβ : inRightHalfPlane (α - β)) (hord_τ : inRightHalfPlane (τ₁ - τ₂)) (hc : c ≠ 0)
    (heq : pencilQuadFactor τ₁ * pencilQuadFactor τ₂ =
      Polynomial.C c * (pencilQuadFactor α * pencilQuadFactor β)) :
    τ₁ = α ∧ τ₂ = β := by
  rcases multiset_eq_of_pencilQuadFactor_mul_eq hα hβ hτ₁ hτ₂ hc heq with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
  · exact ⟨rfl, rfl⟩
  · have hτ : τ₁ = τ₂ := eq_of_inRightHalfPlane_sub_and_symm hord_τ hord_αβ
    exact ⟨hτ, hτ.symm⟩

/-- The congruence-covariant pencil determinant $\det(M - X M^T) \in \mathbb{C}[X]$ of a square
complex matrix $M$. -/
noncomputable def matrixPencilPoly {n : Type*} [Fintype n] [DecidableEq n]
    (M : Matrix n n ℂ) : Polynomial ℂ :=
  (M.map (Polynomial.C : ℂ →+* Polynomial ℂ) -
    (Polynomial.X : Polynomial ℂ) • Mᵀ.map (Polynomial.C : ℂ →+* Polynomial ℂ)).det

lemma matrixPencilPoly_def {n : Type*} [Fintype n] [DecidableEq n] (M : Matrix n n ℂ) :
    matrixPencilPoly M =
      (M.map (Polynomial.C : ℂ →+* Polynomial ℂ) -
        (Polynomial.X : Polynomial ℂ) • Mᵀ.map (Polynomial.C : ℂ →+* Polynomial ℂ)).det := rfl

/-- Under matrix congruence $M \mapsto P M P^T$, `matrixPencilPoly` scales by $(\det P)^2$. -/
theorem matrixPencilPoly_congr {n : Type*} [Fintype n] [DecidableEq n] (P M : Matrix n n ℂ) :
    matrixPencilPoly (P * M * Pᵀ) = Polynomial.C (P.det ^ 2) * matrixPencilPoly M := by
  let φ : ℂ →+* Polynomial ℂ := Polynomial.C
  have hT : (P * M * Pᵀ)ᵀ = P * Mᵀ * Pᵀ := by
    rw [Matrix.transpose_mul, Matrix.transpose_mul, Matrix.transpose_transpose, ← Matrix.mul_assoc]
  have h1 : (P * M * Pᵀ).map φ = P.map φ * M.map φ * Pᵀ.map φ := by
    rw [Matrix.map_mul, Matrix.map_mul]
  have h2 : (P * M * Pᵀ)ᵀ.map φ = P.map φ * Mᵀ.map φ * Pᵀ.map φ := by
    rw [hT, Matrix.map_mul, Matrix.map_mul]
  have hsmul : (Polynomial.X : Polynomial ℂ) • (P.map φ * Mᵀ.map φ * Pᵀ.map φ) =
      P.map φ * ((Polynomial.X : Polynomial ℂ) • Mᵀ.map φ) * Pᵀ.map φ := by
    rw [← Matrix.smul_mul, ← Matrix.mul_smul]
  have hmat :
      (P * M * Pᵀ).map φ - (Polynomial.X : Polynomial ℂ) • (P * M * Pᵀ)ᵀ.map φ =
        P.map φ * (M.map φ - (Polynomial.X : Polynomial ℂ) • Mᵀ.map φ) * Pᵀ.map φ := by
    rw [h1, h2, hsmul, ← sub_mul, ← mul_sub]
  have hdetP : (P.map φ).det = φ P.det := (RingHom.map_det φ P).symm
  have hdetPT : (Pᵀ.map φ).det = φ P.det := by
    rw [← Matrix.det_transpose P]; exact (RingHom.map_det φ Pᵀ).symm
  rw [matrixPencilPoly_def, matrixPencilPoly_def,
    show (Polynomial.C : ℂ →+* Polynomial ℂ) = φ from rfl,
    hmat, Matrix.det_mul, Matrix.det_mul, hdetP, hdetPT]
  simp only [φ, sq, map_mul]
  ring

end Papers.arxiv_2406_07557
