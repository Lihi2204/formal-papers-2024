module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Petr Blaschke, "Coval description of the
   boundary of a numerical range and the secondary values of a matrix", arXiv:2410.03744 (v3),
   https://arxiv.org/abs/2410.03744. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2410_03744.Defs
public import Mathlib.Algebra.MvPolynomial.Basic
public import Mathlib.LinearAlgebra.AffineSpace.FiniteDimensional

import Mathlib.Algebra.MvPolynomial.Funext
import Mathlib.Algebra.MvPolynomial.Monad
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.Tactic.FinCases

/-!
# Ovals and the Principle of Triangulation

Formalization of Section 2 ("Ovals") of Petr Blaschke's *Coval description of the boundary of a
numerical range and the secondary values of a matrix* (`arXiv:2410.03744v3`).

## Main declarations

- `Papers.arxiv_2410_03744.IsOval`, `Papers.arxiv_2410_03744.IsAlgebraicOval`:
  oval descriptions of plane curves via relations among Euclidean distances `ovalDist z (a j)` to
  poles `a₀, …, a_{m-1} ∈ ℂ`.
- `Papers.arxiv_2410_03744.cartesian_re_eq_ovalDist`,
  `Papers.arxiv_2410_03744.cartesian_im_eq_ovalDist`,
  `Papers.arxiv_2410_03744.algebraicOval_fourPoles`:
  Cartesian coordinate recovery from the four poles `1, -1, i, -i` and four-pole ovalization of
  every planar algebraic curve.
- `Papers.arxiv_2410_03744.triangDet_eq_zero`:
  the $5 \times 5$ triangulation determinant identity.
- `Papers.arxiv_2410_03744.ovalDist_sq_affine_of_not_collinear`:
  for non-collinear $a, b, c \in \mathbb{C}$, any squared pole distance $r(d)^2$ is an affine
  combination of $r(a)^2, r(b)^2, r(c)^2$.
- `Papers.arxiv_2410_03744.algebraicOval_of_mvPolynomial`:
  every planar algebraic curve $P(x, y) = 0$ ($P \neq 0$) admits a non-trivial three-pole oval
  representation $f(r(a), r(b), r(c)) = 0$ for any non-collinear $a, b, c$.
- `Papers.arxiv_2410_03744.A0_matrix`, `Papers.arxiv_2410_03744.A0_eigenvalues_collinear`,
  `Papers.arxiv_2410_03744.example_L373_disproof`,
  `Papers.arxiv_2410_03744.example_L373_exact_identity`:
  collinearity of the eigenvalues of $A_0$, disproof of the paper's coordinate formulas, and the
  exact identities with the omitted $-|z|^2/6$ and $-|z|^2/3$ terms.

## Source correspondence

- `covalnumrange3rev.tex` §2 (`arXiv:2410.03744v3`): Definitions (L285–290), Examples (L296–321),
  Remark `\label{Cartesiantooval}` (L323–329), Lemma `\label{triangp}` (L331–346),
  Corollary `\label{C1}` (L350–352), Example $A_0$ (L356–376).

## Formalization Notes

- In Example (L356–376), the eigenvalues $a = 1 + i$, $b = 5 - i$, $c = -1 + 2i$ of $A_0$ are
  collinear ($b + 2c - 3a = 0$), so the coordinate formulas in L373 omit $-|z|^2/6$ and
  $-|z|^2/3$ (`example_L373_disproof`, `example_L373_exact_identity`). See
  `README.md#formalization-notes`.
-/

public section

noncomputable section

namespace Papers.arxiv_2410_03744

open Complex Matrix

/-! ### Ovals and Elementary Conic Examples -/

/-- A plane set `S ⊆ ℂ` has an `m`-pole oval description with poles `a : Fin m → ℂ` and defining
relation `f : (Fin m → ℝ) → ℝ` on `U ⊆ (Fin m → ℝ)` if every `z ∈ S` has distance tuple in `U`
satisfying `f (r(a₀), …, r(a_{m-1})) = 0`. -/
def IsOval (S : Set ℂ) {m : ℕ} (a : Fin m → ℂ) (U : Set (Fin m → ℝ))
    (f : (Fin m → ℝ) → ℝ) : Prop :=
  ∀ z ∈ S, (fun j ↦ ovalDist z (a j)) ∈ U ∧ f (fun j ↦ ovalDist z (a j)) = 0

theorem isOval_def (S : Set ℂ) {m : ℕ} (a : Fin m → ℂ) (U : Set (Fin m → ℝ))
    (f : (Fin m → ℝ) → ℝ) :
    IsOval S a U f = (∀ z ∈ S, (fun j ↦ ovalDist z (a j)) ∈ U ∧ f (fun j ↦ ovalDist z (a j)) = 0) :=
  by rfl

@[simp]
theorem isOval_iff {S : Set ℂ} {m : ℕ} {a : Fin m → ℂ} {U : Set (Fin m → ℝ)}
    {f : (Fin m → ℝ) → ℝ} :
    IsOval S a U f ↔ ∀ z ∈ S, (fun j ↦ ovalDist z (a j)) ∈ U ∧ f (fun j ↦ ovalDist z (a j)) = 0 :=
  by rfl

/-- An algebraic `m`-pole oval description using a nonzero multivariate polynomial
`f : MvPolynomial (Fin m) ℝ`. -/
def IsAlgebraicOval (S : Set ℂ) {m : ℕ} (a : Fin m → ℂ) (f : MvPolynomial (Fin m) ℝ) : Prop :=
  f ≠ 0 ∧ ∀ z ∈ S, MvPolynomial.eval (fun j ↦ ovalDist z (a j)) f = 0

theorem isAlgebraicOval_def (S : Set ℂ) {m : ℕ} (a : Fin m → ℂ) (f : MvPolynomial (Fin m) ℝ) :
    IsAlgebraicOval S a f = (f ≠ 0 ∧ ∀ z ∈ S, MvPolynomial.eval (fun j ↦ ovalDist z (a j)) f = 0) :=
  by rfl

@[simp]
theorem isAlgebraicOval_iff {S : Set ℂ} {m : ℕ} {a : Fin m → ℂ} {f : MvPolynomial (Fin m) ℝ} :
    IsAlgebraicOval S a f ↔ f ≠ 0 ∧ ∀ z ∈ S, MvPolynomial.eval (fun j ↦ ovalDist z (a j)) f = 0 :=
  by rfl

/-- Example (L308–321): if the distance to a circle centered at `0` of radius `R` is `α` times
the distance to a circle centered at `a` of radius `R_a`, outside both circles (`r ≥ R`,
`r(a) ≥ R_a`), the locus satisfies the Cartesian oval `r - α r(a) = R - α R_a`. -/
theorem constant_ratio_to_circles_eq_cartesian_oval {z a : ℂ} {R R_a α : ℝ}
    (hz0 : R ≤ ovalDist z 0) (hza : R_a ≤ ovalDist z a) (hden : ovalDist z a - R_a ≠ 0)
    (hratio : |ovalDist z 0 - R| / |ovalDist z a - R_a| = α) :
    ovalDist z 0 - α * ovalDist z a = R - α * R_a := by
  have h1 : |ovalDist z 0 - R| = ovalDist z 0 - R := abs_of_nonneg (sub_nonneg.mpr hz0)
  have h2 : |ovalDist z a - R_a| = ovalDist z a - R_a := abs_of_nonneg (sub_nonneg.mpr hza)
  rw [h1, h2, div_eq_iff hden] at hratio
  linarith

/-! ### Cartesian Coordinates via Four Poles and Triangulation -/

/-- Equation (`Cartesiantooval`): $x = \frac{r(-1)^2 - r(1)^2}{4}$. -/
theorem cartesian_re_eq_ovalDist (z : ℂ) :
    z.re = (ovalDist z (-1) ^ 2 - ovalDist z 1 ^ 2) / 4 := by
  rw [ovalDist_sq, ovalDist_sq]
  simp only [neg_re, one_re, neg_im, one_im]
  ring

/-- Equation (`Cartesiantooval`): $y = \frac{r(-i)^2 - r(i)^2}{4}$. -/
theorem cartesian_im_eq_ovalDist (z : ℂ) :
    z.im = (ovalDist z (-Complex.I) ^ 2 - ovalDist z Complex.I ^ 2) / 4 := by
  rw [ovalDist_sq, ovalDist_sq]
  simp only [neg_re, I_re, neg_im, I_im]
  ring

/-- Remark (`Cartesiantooval`): every nonzero planar polynomial curve `P(x, y) = 0` has a
four-pole algebraic oval description with poles `![-1, 1, -I, I]`. -/
theorem algebraicOval_fourPoles (P : MvPolynomial (Fin 2) ℝ) (hP : P ≠ 0) :
    ∃ f : MvPolynomial (Fin 4) ℝ, f ≠ 0 ∧
      ∀ z : ℂ, MvPolynomial.eval (fun j ↦ ovalDist z (![-1, 1, -Complex.I, Complex.I] j)) f =
        MvPolynomial.eval ![z.re, z.im] P := by
  let Lx : MvPolynomial (Fin 4) ℝ :=
    MvPolynomial.C (1 / 4 : ℝ) * (MvPolynomial.X 0 ^ 2 - MvPolynomial.X 1 ^ 2)
  let Ly : MvPolynomial (Fin 4) ℝ :=
    MvPolynomial.C (1 / 4 : ℝ) * (MvPolynomial.X 2 ^ 2 - MvPolynomial.X 3 ^ 2)
  let f : MvPolynomial (Fin 4) ℝ := MvPolynomial.bind₁ ![Lx, Ly] P
  have heval : ∀ z : ℂ,
      MvPolynomial.eval (fun j ↦ ovalDist z (![-1, 1, -Complex.I, Complex.I] j)) f =
        MvPolynomial.eval ![z.re, z.im] P := by
    intro z
    change MvPolynomial.eval₂Hom (RingHom.id ℝ) _ (MvPolynomial.bind₁ ![Lx, Ly] P) =
      MvPolynomial.eval₂Hom (RingHom.id ℝ) ![z.re, z.im] P
    rw [MvPolynomial.eval₂Hom_bind₁]
    refine congrArg (fun g ↦ MvPolynomial.eval₂Hom (RingHom.id ℝ) g P) ?_
    ext k
    fin_cases k
    · change MvPolynomial.eval (fun j ↦ ovalDist z (![-1, 1, -Complex.I, Complex.I] j)) Lx = z.re
      dsimp only [Lx]
      simp only [map_mul, map_sub, map_pow, MvPolynomial.eval_C, MvPolynomial.eval_X]
      rw [cartesian_re_eq_ovalDist z]; dsimp; ring
    · change MvPolynomial.eval (fun j ↦ ovalDist z (![-1, 1, -Complex.I, Complex.I] j)) Ly = z.im
      dsimp only [Ly]
      simp only [map_mul, map_sub, map_pow, MvPolynomial.eval_C, MvPolynomial.eval_X]
      rw [cartesian_im_eq_ovalDist z]; dsimp; ring
  refine ⟨f, ?_, heval⟩
  intro hf0
  apply hP
  apply MvPolynomial.funext
  intro u
  let z : ℂ := ⟨u 0, u 1⟩
  have hz : ![z.re, z.im] = u := by
    ext k; fin_cases k <;> rfl
  simp [← hz, ← heval z, hf0]

/-- Two-dimensional determinant characterizing collinearity of `a, b, c ∈ ℂ`. -/
def tripleAreaDet (a b c : ℂ) : ℝ :=
  (b.re - a.re) * (c.im - a.im) - (c.re - a.re) * (b.im - a.im)

theorem tripleAreaDet_def (a b c : ℂ) :
    tripleAreaDet a b c = (b.re - a.re) * (c.im - a.im) - (c.re - a.re) * (b.im - a.im) :=
  by rfl

/-- Three complex numbers `a, b, c` are collinear over `ℝ` iff `tripleAreaDet a b c = 0`. -/
theorem collinear_complex_iff_tripleAreaDet_eq_zero (a b c : ℂ) :
    Collinear ℝ ({a, b, c} : Set ℂ) ↔ tripleAreaDet a b c = 0 := by
  rw [collinear_iff_of_mem (s := ({a, b, c} : Set ℂ)) (p₀ := a) (by simp)]
  constructor
  · rintro ⟨v, hv⟩
    obtain ⟨r₁, hr₁⟩ := hv b (by simp)
    obtain ⟨r₂, hr₂⟩ := hv c (by simp)
    have hre1 : b.re - a.re = r₁ * v.re := by
      have := congrArg Complex.re hr₁
      simp only [vadd_eq_add, Complex.add_re, Complex.real_smul, Complex.mul_re,
        Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero] at this
      linarith
    have him1 : b.im - a.im = r₁ * v.im := by
      have := congrArg Complex.im hr₁
      simp only [vadd_eq_add, Complex.add_im, Complex.real_smul, Complex.mul_im,
        Complex.ofReal_re, Complex.ofReal_im, zero_mul, add_zero] at this
      linarith
    have hre2 : c.re - a.re = r₂ * v.re := by
      have := congrArg Complex.re hr₂
      simp only [vadd_eq_add, Complex.add_re, Complex.real_smul, Complex.mul_re,
        Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero] at this
      linarith
    have him2 : c.im - a.im = r₂ * v.im := by
      have := congrArg Complex.im hr₂
      simp only [vadd_eq_add, Complex.add_im, Complex.real_smul, Complex.mul_im,
        Complex.ofReal_re, Complex.ofReal_im, zero_mul, add_zero] at this
      linarith
    rw [tripleAreaDet_def, hre1, him1, hre2, him2]
    ring
  · intro hdet
    rw [tripleAreaDet_def] at hdet
    by_cases hba : b = a
    · refine ⟨c - a, fun p hp ↦ ?_⟩
      rcases hp with hpa | hpb | hpc
      · exact ⟨0, by simp [hpa]⟩
      · exact ⟨0, by simp [hpb, hba]⟩
      · have hpc' : p = c := by simpa using hpc
        exact ⟨1, by simp [hpc']⟩
    · refine ⟨b - a, fun p hp ↦ ?_⟩
      rcases hp with hpa | hpb | hpc
      · exact ⟨0, by simp [hpa]⟩
      · exact ⟨1, by simp [hpb]⟩
      · have hpc' : p = c := by simpa using hpc
        rw [hpc']
        have hv0 : b.re - a.re ≠ 0 ∨ b.im - a.im ≠ 0 := by
          by_contra h
          push Not at h
          apply hba
          exact Complex.ext (by linarith [h.1]) (by linarith [h.2])
        rcases hv0 with hre | him
        · refine ⟨(c.re - a.re) / (b.re - a.re), Complex.ext ?_ ?_⟩
          · simp only [vadd_eq_add, Complex.add_re, Complex.real_smul, Complex.mul_re,
              Complex.ofReal_re, Complex.ofReal_im, Complex.sub_re, zero_mul, sub_zero]
            field_simp [hre]
            ring
          · simp only [vadd_eq_add, Complex.add_im, Complex.real_smul, Complex.mul_im,
              Complex.ofReal_re, Complex.ofReal_im, Complex.sub_im, zero_mul, add_zero]
            field_simp [hre]
            linarith
        · refine ⟨(c.im - a.im) / (b.im - a.im), Complex.ext ?_ ?_⟩
          · simp only [vadd_eq_add, Complex.add_re, Complex.real_smul, Complex.mul_re,
              Complex.ofReal_re, Complex.ofReal_im, Complex.sub_re, zero_mul, sub_zero]
            field_simp [him]
            linarith
          · simp only [vadd_eq_add, Complex.add_im, Complex.real_smul, Complex.mul_im,
              Complex.ofReal_re, Complex.ofReal_im, Complex.sub_im, zero_mul, add_zero]
            field_simp [him]
            ring

/-- The $5 \times 5$ matrix of squared distances and pole coordinates in Lemma (`triangp`). -/
def triangMatrix (z a b c d : ℂ) : Matrix (Fin 5) (Fin 5) ℝ :=
  ![![ovalDist z a ^ 2, ovalDist z b ^ 2, ovalDist z c ^ 2, ovalDist z d ^ 2, 1],
    ![1, 1, 1, 1, 0],
    ![a.re, b.re, c.re, d.re, 0],
    ![a.im, b.im, c.im, d.im, 0],
    ![‖a‖ ^ 2, ‖b‖ ^ 2, ‖c‖ ^ 2, ‖d‖ ^ 2, 1]]

theorem triangMatrix_def (z a b c d : ℂ) :
    triangMatrix z a b c d =
      ![![ovalDist z a ^ 2, ovalDist z b ^ 2, ovalDist z c ^ 2, ovalDist z d ^ 2, 1],
        ![1, 1, 1, 1, 0],
        ![a.re, b.re, c.re, d.re, 0],
        ![a.im, b.im, c.im, d.im, 0],
        ![‖a‖ ^ 2, ‖b‖ ^ 2, ‖c‖ ^ 2, ‖d‖ ^ 2, 1]] := by rfl

/-- Lemma (`triangp`, Principle of Triangulation): the $5 \times 5$ triangulation determinant
vanishes identically for all `z, a, b, c, d : ℂ`. -/
theorem triangDet_eq_zero (z a b c d : ℂ) : (triangMatrix z a b c d).det = 0 := by
  let M := triangMatrix z a b c d
  have hrow0 : M 0 =
      ‖z‖ ^ 2 • M 1 - (2 * z.re) • M 2 - (2 * z.im) • M 3 + M 4 := by
    ext j
    have hnorm : ∀ w : ℂ, ‖w‖ ^ 2 = w.re ^ 2 + w.im ^ 2 := by
      intro w
      rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply]
      ring
    fin_cases j <;> simp [M, triangMatrix_def, ovalDist_sq, hnorm] <;> ring
  have hdep : ¬ LinearIndependent ℝ M := by
    intro hli
    have heq :
        ((1 : ℝ) • M 0 + (-(‖z‖ ^ 2)) • M 1 + (2 * z.re) • M 2 +
          (2 * z.im) • M 3 + (-1 : ℝ) • M 4) = 0 := by
      rw [hrow0]
      ext j
      simp only [Pi.add_apply, Pi.sub_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply]
      ring
    have hsum : (∑ i : Fin 5, ![1, -(‖z‖ ^ 2), 2 * z.re, 2 * z.im, -1] i • M i) = 0 := by
      rw [Fin.sum_univ_five]
      simpa [add_assoc] using heq
    have hcoeff0 := Fintype.linearIndependent_iff.mp hli ![1, -(‖z‖ ^ 2), 2 * z.re, 2 * z.im, -1]
      hsum 0
    norm_num at hcoeff0
  exact Matrix.det_eq_zero_of_not_linearIndependent_rows hdep

/-- Explicit Cartesian coordinates `(z.re, z.im)` expressed as affine combinations of
`ovalDist z a ^ 2, ovalDist z b ^ 2, ovalDist z c ^ 2` when `a, b, c` are not collinear. -/
theorem re_im_eq_affine_ovalDist_sq {a b c : ℂ} (hnc : ¬ Collinear ℝ ({a, b, c} : Set ℂ))
    (z : ℂ) :
    let Δ := tripleAreaDet a b c
    let ua := ovalDist z a ^ 2 - ‖a‖ ^ 2
    let ub := ovalDist z b ^ 2 - ‖b‖ ^ 2
    let uc := ovalDist z c ^ 2 - ‖c‖ ^ 2
    z.re = ((c.im - a.im) * (ua - ub) - (b.im - a.im) * (ua - uc)) / (2 * Δ) ∧
    z.im = (-(c.re - a.re) * (ua - ub) + (b.re - a.re) * (ua - uc)) / (2 * Δ) := by
  intro Δ ua ub uc
  have hΔ : Δ ≠ 0 := by
    simpa [Δ, collinear_complex_iff_tripleAreaDet_eq_zero a b c] using hnc
  have hnorm : ∀ w : ℂ, ‖w‖ ^ 2 = w.re ^ 2 + w.im ^ 2 := fun w ↦ by
    rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply]; ring
  have hua : ua = (z.re ^ 2 + z.im ^ 2) - 2 * a.re * z.re - 2 * a.im * z.im := by
    simp only [ua, ovalDist_sq, hnorm a]; ring
  have hub : ub = (z.re ^ 2 + z.im ^ 2) - 2 * b.re * z.re - 2 * b.im * z.im := by
    simp only [ub, ovalDist_sq, hnorm b]; ring
  have huc : uc = (z.re ^ 2 + z.im ^ 2) - 2 * c.re * z.re - 2 * c.im * z.im := by
    simp only [uc, ovalDist_sq, hnorm c]; ring
  have hΔdef : Δ = (b.re - a.re) * (c.im - a.im) - (c.re - a.re) * (b.im - a.im) :=
    tripleAreaDet_def a b c
  constructor
  · rw [hua, hub, huc]
    field_simp [hΔ]
    rw [hΔdef]
    ring
  · rw [hua, hub, huc]
    field_simp [hΔ]
    rw [hΔdef]
    ring

/-- Explicit triangulation identity (Lemma `triangp`): when `a, b, c` are not collinear, any
squared distance `ovalDist z d ^ 2` is an affine combination of `ovalDist z a ^ 2`,
`ovalDist z b ^ 2`, and `ovalDist z c ^ 2`. -/
theorem ovalDist_sq_affine_of_not_collinear {a b c : ℂ}
    (hnc : ¬ Collinear ℝ ({a, b, c} : Set ℂ)) (d : ℂ) :
    ∃ α β γ δ : ℝ, α + β + γ = 1 ∧
      ∀ z : ℂ, ovalDist z d ^ 2 =
        α * ovalDist z a ^ 2 + β * ovalDist z b ^ 2 + γ * ovalDist z c ^ 2 + δ := by
  let Δ := tripleAreaDet a b c
  have hΔ : Δ ≠ 0 := by
    simpa [Δ, collinear_complex_iff_tripleAreaDet_eq_zero a b c] using hnc
  let wB := ((d.re - a.re) * (c.im - a.im) - (d.im - a.im) * (c.re - a.re)) / Δ
  let wC := (-(d.re - a.re) * (b.im - a.im) + (d.im - a.im) * (b.re - a.re)) / Δ
  let wA := 1 - wB - wC
  let δ := ‖d‖ ^ 2 - wA * ‖a‖ ^ 2 - wB * ‖b‖ ^ 2 - wC * ‖c‖ ^ 2
  refine ⟨wA, wB, wC, δ, by ring, fun z ↦ ?_⟩
  obtain ⟨hre, him⟩ := re_im_eq_affine_ovalDist_sq hnc z
  have hnorm : ∀ w : ℂ, ‖w‖ ^ 2 = w.re ^ 2 + w.im ^ 2 := fun w ↦ by
    rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply]; ring
  have hd_eq : ovalDist z d ^ 2 =
      ovalDist z a ^ 2 - ‖a‖ ^ 2 + ‖d‖ ^ 2 -
        2 * (d.re - a.re) * z.re - 2 * (d.im - a.im) * z.im := by
    rw [ovalDist_sq, ovalDist_sq, hnorm a, hnorm d]
    ring
  rw [hd_eq, hre, him]
  dsimp only [wA, wB, wC, δ, Δ]
  rw [tripleAreaDet_def]
  have hΔ' : (b.re - a.re) * (c.im - a.im) - (c.re - a.re) * (b.im - a.im) ≠ 0 := by
    simpa [Δ, tripleAreaDet_def] using hΔ
  field_simp [hΔ']
  ring

/-- Corollary (`C1`): every planar algebraic curve defined by a nonzero polynomial
`P : MvPolynomial (Fin 2) ℝ` admits a three-pole algebraic oval representation
`f(r(a), r(b), r(c)) = 0` for any non-collinear `a, b, c ∈ ℂ`. -/
theorem algebraicOval_of_mvPolynomial (P : MvPolynomial (Fin 2) ℝ) (hP : P ≠ 0)
    {a b c : ℂ} (hnc : ¬ Collinear ℝ ({a, b, c} : Set ℂ)) :
    ∃ f : MvPolynomial (Fin 3) ℝ, f ≠ 0 ∧
      ∀ z : ℂ, MvPolynomial.eval (fun j ↦ ovalDist z (![a, b, c] j)) f =
        MvPolynomial.eval ![z.re, z.im] P := by
  let Δ := tripleAreaDet a b c
  have hΔ : Δ ≠ 0 := by
    simpa [Δ, collinear_complex_iff_tripleAreaDet_eq_zero a b c] using hnc
  let Ua : MvPolynomial (Fin 3) ℝ := MvPolynomial.X 0 ^ 2 - MvPolynomial.C (‖a‖ ^ 2)
  let Ub : MvPolynomial (Fin 3) ℝ := MvPolynomial.X 1 ^ 2 - MvPolynomial.C (‖b‖ ^ 2)
  let Uc : MvPolynomial (Fin 3) ℝ := MvPolynomial.X 2 ^ 2 - MvPolynomial.C (‖c‖ ^ 2)
  let Lx : MvPolynomial (Fin 3) ℝ :=
    MvPolynomial.C (1 / (2 * Δ)) *
      (MvPolynomial.C (c.im - a.im) * (Ua - Ub) - MvPolynomial.C (b.im - a.im) * (Ua - Uc))
  let Ly : MvPolynomial (Fin 3) ℝ :=
    MvPolynomial.C (1 / (2 * Δ)) *
      (MvPolynomial.C (-(c.re - a.re)) * (Ua - Ub) + MvPolynomial.C (b.re - a.re) * (Ua - Uc))
  let f : MvPolynomial (Fin 3) ℝ := MvPolynomial.bind₁ ![Lx, Ly] P
  have heval : ∀ z : ℂ,
      MvPolynomial.eval (fun j ↦ ovalDist z (![a, b, c] j)) f =
        MvPolynomial.eval ![z.re, z.im] P := by
    intro z
    change MvPolynomial.eval₂Hom (RingHom.id ℝ) _ (MvPolynomial.bind₁ ![Lx, Ly] P) =
      MvPolynomial.eval₂Hom (RingHom.id ℝ) ![z.re, z.im] P
    rw [MvPolynomial.eval₂Hom_bind₁]
    refine congrArg (fun g ↦ MvPolynomial.eval₂Hom (RingHom.id ℝ) g P) ?_
    obtain ⟨hre, him⟩ := re_im_eq_affine_ovalDist_sq hnc z
    ext k
    fin_cases k
    · change MvPolynomial.eval (fun j ↦ ovalDist z (![a, b, c] j)) Lx = z.re
      dsimp only [Lx, Ua, Ub, Uc]
      simp only [map_mul, map_sub, map_pow, MvPolynomial.eval_C, MvPolynomial.eval_X]
      rw [hre]; dsimp [Δ]; ring
    · change MvPolynomial.eval (fun j ↦ ovalDist z (![a, b, c] j)) Ly = z.im
      dsimp only [Ly, Ua, Ub, Uc]
      simp only [map_mul, map_add, map_sub, map_pow, MvPolynomial.eval_C, MvPolynomial.eval_X]
      rw [him]; dsimp [Δ]; ring
  refine ⟨f, ?_, heval⟩
  intro hf0
  apply hP
  apply MvPolynomial.funext
  intro u
  let z : ℂ := ⟨u 0, u 1⟩
  have hz : ![z.re, z.im] = u := by
    ext k; fin_cases k <;> rfl
  simp [← hz, ← heval z, hf0]

/-! ### Example `A₀` and Triangulation Correction (L356–376) -/

/-- The upper-triangular $3 \times 3$ matrix $A_0$ from the introduction and Section 2. -/
def A0_matrix : Matrix (Fin 3) (Fin 3) ℂ :=
  !![1 + Complex.I, 2 + Complex.I, 1;
     0, 5 - Complex.I, 3 + Complex.I;
     0, 0, -1 + 2 * Complex.I]

theorem A0_matrix_def :
    A0_matrix =
      !![1 + Complex.I, 2 + Complex.I, 1;
         0, 5 - Complex.I, 3 + Complex.I;
         0, 0, -1 + 2 * Complex.I] := by rfl

/-- The three eigenvalues of `A0_matrix` are `1 + i`, `5 - i`, and `-1 + 2i`, and they are
collinear (all lying on `Re z + 2 Im z = 3`), so Lemma `triangp` cannot express `(x, y)` from
these three poles alone. -/
theorem A0_eigenvalues_collinear :
    Collinear ℝ ({1 + Complex.I, 5 - Complex.I, -1 + 2 * Complex.I} : Set ℂ) := by
  rw [collinear_complex_iff_tripleAreaDet_eq_zero, tripleAreaDet_def]
  simp only [add_re, one_re, I_re, add_zero, sub_re, I_im, mul_re,
    add_im, sub_im, neg_re, neg_im, one_im, mul_im]
  norm_num

/-- Exact identities satisfied by the combinations in Example (L373), showing the omitted
`- ‖z‖^2 / 6` and `- ‖z‖^2 / 3` terms. -/
theorem example_L373_exact_identity (z : ℂ) :
    let a : ℂ := 1 + Complex.I
    let b : ℂ := 5 - Complex.I
    let c : ℂ := -1 + 2 * Complex.I
    (13 * ovalDist z c ^ 2 - ovalDist z b ^ 2 - 27 * ovalDist z a ^ 2 + 15) / 90 =
      z.re - ‖z‖ ^ 2 / 6 ∧
    (ovalDist z b ^ 2 - 9 * ovalDist z a ^ 2 - 4 * ovalDist z c ^ 2 + 12) / 36 =
      z.im - ‖z‖ ^ 2 / 3 := by
  intro a b c
  have hnorm : ‖z‖ ^ 2 = z.re ^ 2 + z.im ^ 2 := by
    rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply]; ring
  rw [ovalDist_sq, ovalDist_sq, ovalDist_sq, hnorm]
  simp only [a, b, c, add_re, sub_re, neg_re, one_re, I_re, mul_re, add_im, sub_im, neg_im,
    one_im, I_im, mul_im]
  norm_num
  constructor <;> ring

/-- Disproof of the literal coordinate formulas stated in Example (L373) for `z = 1`. -/
theorem example_L373_disproof :
    let a : ℂ := 1 + Complex.I
    let b : ℂ := 5 - Complex.I
    let c : ℂ := -1 + 2 * Complex.I
    ∃ z : ℂ,
      (13 * ovalDist z c ^ 2 - ovalDist z b ^ 2 - 27 * ovalDist z a ^ 2 + 15) / 90 ≠ z.re ∧
      (ovalDist z b ^ 2 - 9 * ovalDist z a ^ 2 - 4 * ovalDist z c ^ 2 + 12) / 36 ≠ z.im := by
  refine ⟨1, ?_⟩
  obtain ⟨hx, hy⟩ := example_L373_exact_identity 1
  rw [hx, hy]
  simp

end Papers.arxiv_2410_03744
