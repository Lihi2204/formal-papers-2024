module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Yuma Furuta, "On the classification of
   duality defects in $c=2$ compact boson CFTs with a discrete group orbifold", arXiv:2412.01319
   (v1), https://arxiv.org/abs/2412.01319, DOI: https://doi.org/10.1007/JHEP06(2025)219.
   Original paper copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Algebra.Polynomial.AlgebraMap
public import Mathlib.Algebra.Polynomial.Degree.Defs
public import Papers.arxiv_2412_01319.Defs
public import Papers.arxiv_2412_01319.QuadraticEquations

import Mathlib.Algebra.Polynomial.Div
import Mathlib.Analysis.RCLike.Lemmas
import TauCeti.Analysis.Complex.UpperHalfPlane.MoebiusAction

/-!
# Quadratic Equation Characterizations of Duality Defects

This module formalizes the reduction of $c=2$ compact boson shift-orbifold self-duality across all
four T-duality types $(m, i) \in (\mathbb{Z}/2\mathbb{Z})^2$ to pairs of integer two-variable
quadratic equations accompanied by four matrix-entry integrality conditions, following Yuma
Furuta, *On the classification of duality defects in $c=2$ compact boson CFTs with a discrete
group orbifold* (`arXiv:2412.01319v1`, Section 3.2).

## Main declarations

* `Papers.arxiv_2412_01319.lemma_3_1`, `Papers.arxiv_2412_01319.lemma_3_1_natDegree`,
  `Papers.arxiv_2412_01319.sq_sub_two_re_mul_add_norm_sq`,
  `Papers.arxiv_2412_01319.real_quad_eq_zero_imp`,
  `Papers.arxiv_2412_01319.real_quad_eq_zero_iff`: conjugate-root factorization of degree-$2$
  real polynomials at non-real roots and real-coefficient quadratic root-coefficient equivalence.
* `Papers.arxiv_2412_01319.mkSL2Z`, `Papers.arxiv_2412_01319.coe_sl2z_smul`,
  `Papers.arxiv_2412_01319.sl2z_denom_ne_zero`: explicit $2 \times 2$ integer matrix constructor
  for $\mathrm{SL}(2, \mathbb{Z})$ and complex fractional-linear action formulas on $\mathbb{H}$.
* `Papers.arxiv_2412_01319.thm_3_1_eq_3_18_iff`,
  `Papers.arxiv_2412_01319.thm_3_1_matrix_reconstruction`,
  `Papers.arxiv_2412_01319.thm_3_1`: quadratic characterization of type-$(0, 0)$ self-duality
  and explicit $\mathrm{SL}(2, \mathbb{Z})$ matrix reconstruction.
* `Papers.arxiv_2412_01319.trivial_orbifold_solution`,
  `Papers.arxiv_2412_01319.unit_norm_s_duality_solution`: trivial-orbifold identity check and
  unit-norm S-duality solution.
* `Papers.arxiv_2412_01319.exists_real_linear_rel`,
  `Papers.arxiv_2412_01319.exists_int_linear_rel_of_imag_quad`: real and imaginary-quadratic
  linear relations $p\tau = q\rho + t$ between $\tau, \rho \in \mathbb{H}$.
* `Papers.arxiv_2412_01319.thm_3_2_eq_3_34_iff`, `Papers.arxiv_2412_01319.thm_3_2`,
  `Papers.arxiv_2412_01319.thm_3_3`, `Papers.arxiv_2412_01319.thm_3_4`: quadratic
  characterizations of self-duality for types $(1, 0)$, $(0, 1)$, and $(1, 1)$.

## Source correspondence

* `Furuta2411.tex:462-469, 542-595` (Lemma 3.2 `\label{lem:3.1}` and quadratic root relations):
  `lemma_3_1`, `lemma_3_1_natDegree`, `sq_sub_two_re_mul_add_norm_sq`, `real_quad_eq_zero_imp`,
  `real_quad_eq_zero_iff`.
* `Furuta2411.tex:473-607` (Theorem 3.3 `\label{thm:3.1}` and Equations (3.23), (3.25)–(3.27)):
  `thm_3_1_eq_3_18_iff`, `thm_3_1_matrix_reconstruction`, `thm_3_1`.
* `Furuta2411.tex:612-622` (Equation (3.35) consistency checks): `trivial_orbifold_solution`,
  `unit_norm_s_duality_solution`.
* `Furuta2411.tex:626-635` (Equations (3.36)–(3.37)): `exists_real_linear_rel`,
  `exists_int_linear_rel_of_imag_quad`.
* `Furuta2411.tex:647-724` (Theorem 3.4 `\label{thm:3.2}`, Equation (3.39) `\label{eq:3.34}`):
  `thm_3_2_eq_3_34_iff`, `thm_3_2`.
* `Furuta2411.tex:727-768` (Theorem 3.5 `\label{thm:3.3}`): `coe_J_smul_eq_sub_two_re`, `thm_3_3`.
* `Furuta2411.tex:771-813` (Theorem 3.6 `\label{thm:3.4}`): `coe_J_smul_of_linear_rel`, `thm_3_4`.

## Formalization Notes

* Equation (3.27) (`\label{eq:3.26}`, `Furuta2411.tex:504`) writes $\beta' = z_0$ instead of
  $\beta' = z'_0$; `thm_3_1_matrix_reconstruction` reconstructs $g'_{01}$ from `z0PrimeType00`.
* Equations (3.49) (`\label{eq:3.44}`, `Furuta2411.tex:758-765`) and (3.54) (`\label{eq:3.49}`,
  `Furuta2411.tex:803-810`) contain substitution discrepancies in $(z_0, w_0, z'_0, w'_0)$;
  `thm_3_3` and `thm_3_4` prove the exact equivalences using `z0Type01`–`w0PrimeType01` and
  `z0Type11`–`w0PrimeType11` from `QuadraticEquations.lean`.
-/

public section

namespace Papers.arxiv_2412_01319

open Complex Matrix UpperHalfPlane
open scoped MatrixGroups Matrix.SpecialLinearGroup Polynomial UpperHalfPlane

/-! ### Conjugate Roots and Real Quadratic Polynomials -/

/-- A degree-$2$ real polynomial $f \in \mathbb{R}[X]$ vanishing at $z \in \mathbb{C}$ with
$\mathrm{Im}\,z \neq 0$ also vanishes at $\bar{z}$ and factors over $\mathbb{C}$ as
$C (X - z)(X - \bar{z})$ for a real constant $C \in \mathbb{R}$. -/
theorem lemma_3_1 (f : ℝ[X]) (hdeg : f.degree = 2) (z : ℂ) (hz : z.im ≠ 0)
    (hroot : Polynomial.aeval z f = 0) :
    Polynomial.aeval (starRingEnd ℂ z) f = 0 ∧
      ∃ C : ℝ, Polynomial.map (algebraMap ℝ ℂ) f =
        Polynomial.C (C : ℂ) * (Polynomial.X - Polynomial.C z) *
          (Polynomial.X - Polynomial.C (starRingEnd ℂ z)) := by
  have hconj : Polynomial.aeval (starRingEnd ℂ z) f = 0 := by
    rw [Polynomial.aeval_conj, hroot, map_zero]
  refine ⟨hconj, ?_⟩
  let F : ℂ[X] := Polynomial.map (algebraMap ℝ ℂ) f
  have hinj : Function.Injective (algebraMap ℝ ℂ) := Complex.ofReal_injective
  have hFdeg : F.degree = 2 := by simpa [F, Polynomial.degree_map_eq_of_injective hinj] using hdeg
  have hFnat : F.natDegree = 2 := Polynomial.natDegree_eq_of_degree_eq_some hFdeg
  have hFne : F ≠ 0 := by intro h0; simp [h0] at hFdeg
  obtain ⟨q, hq⟩ := Polynomial.dvd_iff_isRoot.mpr
    (show F.IsRoot z by rw [Polynomial.IsRoot.def, Polynomial.eval_map_algebraMap]; exact hroot)
  have hsub_ne : starRingEnd ℂ z - z ≠ 0 := by
    intro hsub; have him := congr_arg Complex.im (sub_eq_zero.mp hsub); simp at him
    exact hz (by linarith)
  have hroot_q : q.IsRoot (starRingEnd ℂ z) := by
    rw [Polynomial.IsRoot.def]
    have hev : F.eval (starRingEnd ℂ z) = (starRingEnd ℂ z - z) * q.eval (starRingEnd ℂ z) := by
      simp [hq]
    rw [Polynomial.eval_map_algebraMap, hconj] at hev
    exact (mul_eq_zero.mp hev.symm).resolve_left hsub_ne
  obtain ⟨r, hr⟩ := Polynomial.dvd_iff_isRoot.mpr hroot_q
  let Q : ℂ[X] :=
    (Polynomial.X - Polynomial.C z) * (Polynomial.X - Polynomial.C (starRingEnd ℂ z))
  have hFQr : F = Q * r := by simp only [Q, hq, hr, mul_assoc]
  have hr_ne : r ≠ 0 := by intro hr0; apply hFne; simp [hFQr, hr0]
  have hQmonic : Q.Monic :=
    (Polynomial.monic_X_sub_C z).mul (Polynomial.monic_X_sub_C (starRingEnd ℂ z))
  have hQnat : Q.natDegree = 2 := by
    rw [(Polynomial.monic_X_sub_C z).natDegree_mul (Polynomial.monic_X_sub_C _),
      Polynomial.natDegree_X_sub_C, Polynomial.natDegree_X_sub_C]
  have hr_nat : r.natDegree = 0 := by
    have hsum : F.natDegree = Q.natDegree + r.natDegree := by
      rw [hFQr, Polynomial.natDegree_mul hQmonic.ne_zero hr_ne]
    omega
  have hr_eq : r = Polynomial.C (r.coeff 0) := Polynomial.eq_C_of_natDegree_eq_zero hr_nat
  have hFQc : F = Polynomial.C (r.coeff 0) * Q := hFQr.trans (by rw [← hr_eq, mul_comm])
  have hQ2 : Q.coeff 2 = 1 := by
    rw [← hQnat, ← Polynomial.leadingCoeff]; exact hQmonic.leadingCoeff
  have hlead : r.coeff 0 = (f.coeff 2 : ℂ) := by
    have hc := congr_arg (fun p : ℂ[X] ↦ p.coeff 2) hFQc
    simp only [F, Polynomial.coeff_map, Complex.coe_algebraMap, Polynomial.coeff_C_mul, hQ2,
      mul_one] at hc
    exact hc.symm
  refine ⟨f.coeff 2, ?_⟩
  rw [show Polynomial.map (algebraMap ℝ ℂ) f = Polynomial.C (f.coeff 2 : ℂ) * Q by
    rw [← hlead, ← hFQc]]
  simp only [Q, mul_assoc]

/-- Variant of `lemma_3_1` phrased in terms of `Polynomial.natDegree = 2`. -/
theorem lemma_3_1_natDegree (f : ℝ[X]) (hdeg : f.natDegree = 2) (z : ℂ) (hz : z.im ≠ 0)
    (hroot : Polynomial.aeval z f = 0) :
    Polynomial.aeval (starRingEnd ℂ z) f = 0 ∧
      ∃ C : ℝ, Polynomial.map (algebraMap ℝ ℂ) f =
        Polynomial.C (C : ℂ) * (Polynomial.X - Polynomial.C z) *
          (Polynomial.X - Polynomial.C (starRingEnd ℂ z)) := by
  have hf0 : f ≠ 0 := by intro h0; simp [h0] at hdeg
  exact lemma_3_1 f (by rw [Polynomial.degree_eq_natDegree hf0, hdeg]; rfl) z hz hroot

private theorem add_conj_eq_two_re (z : ℂ) : z + starRingEnd ℂ z = (2 * z.re : ℂ) := by
  apply Complex.ext <;> simp [two_mul]

private theorem mul_conj_eq_norm_sq (z : ℂ) : z * starRingEnd ℂ z = (‖z‖ ^ 2 : ℂ) := by
  rw [Complex.mul_conj, Complex.normSq_eq_norm_sq]; push_cast; rfl

/-- Every complex number $z \in \mathbb{C}$ satisfies the monic real-coefficient quadratic
identity $z^2 - 2(\mathrm{Re}\,z)z + |z|^2 = 0$. -/
theorem sq_sub_two_re_mul_add_norm_sq (z : ℂ) :
    z ^ 2 - (2 * z.re : ℂ) * z + (‖z‖ ^ 2 : ℂ) = 0 := by
  rw [← add_conj_eq_two_re z, ← mul_conj_eq_norm_sq z]; ring

/-- If $a z^2 + b z + c = 0$ with $a, b, c \in \mathbb{R}$ and $\mathrm{Im}\,z \neq 0$, then
$b = -2 a\,\mathrm{Re}\,z$ and $c = a |z|^2$. -/
theorem real_quad_eq_zero_imp {a b c : ℝ} {z : ℂ} (hz : z.im ≠ 0)
    (h : (a : ℂ) * z ^ 2 + (b : ℂ) * z + (c : ℂ) = 0) :
    b = -2 * a * z.re ∧ c = a * ‖z‖ ^ 2 := by
  by_cases ha : a = 0
  · subst ha
    simp only [Complex.ofReal_zero, zero_mul, zero_add] at h
    have him : b * z.im = 0 := by simpa using congr_arg Complex.im h
    have hb : b = 0 := (mul_eq_zero.mp him).resolve_right hz
    subst hb
    simp only [Complex.ofReal_zero, zero_mul, zero_add, Complex.ofReal_eq_zero] at h
    exact ⟨by simp, by simpa using h⟩
  · let f : ℝ[X] := Polynomial.C a * Polynomial.X ^ 2 + Polynomial.C b * Polynomial.X +
      Polynomial.C c
    have hdeg : f.natDegree = 2 := by
      apply le_antisymm
      · refine Polynomial.natDegree_le_iff_coeff_eq_zero.mpr fun n hn ↦ ?_
        rcases n with _ | _ | _ | n <;> try omega
        simp [f]
      · refine Polynomial.le_natDegree_of_ne_zero ?_
        simpa [f, Polynomial.coeff_add] using ha
    obtain ⟨_, C₀, hfac⟩ := lemma_3_1_natDegree f hdeg z hz (by simpa [f] using h)
    have hev : ∀ w : ℂ, (a : ℂ) * w ^ 2 + (b : ℂ) * w + (c : ℂ) =
        (C₀ : ℂ) * (w ^ 2 - (2 * z.re : ℂ) * w + (‖z‖ ^ 2 : ℂ)) := by
      intro w
      have hw := congr_arg (Polynomial.eval w) hfac
      rw [Polynomial.eval_map_algebraMap] at hw
      simp only [f, map_add, map_mul, map_pow, Polynomial.aeval_C, Polynomial.aeval_X,
        Complex.coe_algebraMap, Polynomial.eval_mul, Polynomial.eval_sub, Polynomial.eval_X,
        Polynomial.eval_C] at hw
      have hprod : (w - z) * (w - starRingEnd ℂ z) =
          w ^ 2 - (2 * z.re : ℂ) * w + (‖z‖ ^ 2 : ℂ) := by
        rw [← add_conj_eq_two_re z, ← mul_conj_eq_norm_sq z]; ring
      rwa [mul_assoc, hprod] at hw
    have hev0 : c = C₀ * ‖z‖ ^ 2 :=
      Complex.ofReal_injective (by push_cast; linear_combination hev 0)
    have hev1 : a + b + c = C₀ * (1 - 2 * z.re + ‖z‖ ^ 2) :=
      Complex.ofReal_injective (by push_cast; linear_combination hev 1)
    have hev_neg1 : a - b + c = C₀ * (1 + 2 * z.re + ‖z‖ ^ 2) :=
      Complex.ofReal_injective (by push_cast; linear_combination hev (-1))
    have hC₀ : C₀ = a := by linarith
    subst hC₀
    exact ⟨by linarith, hev0⟩

/-- Equivalence characterizing roots $z \in \mathbb{C}$ with $\mathrm{Im}\,z \neq 0$ of a
real-coefficient quadratic polynomial $a z^2 + b z + c = 0$. -/
theorem real_quad_eq_zero_iff {a b c : ℝ} {z : ℂ} (hz : z.im ≠ 0) :
    (a : ℂ) * z ^ 2 + (b : ℂ) * z + (c : ℂ) = 0 ↔ b = -2 * a * z.re ∧ c = a * ‖z‖ ^ 2 := by
  refine ⟨real_quad_eq_zero_imp hz, ?_⟩
  rintro ⟨rfl, rfl⟩
  calc
    (a : ℂ) * z ^ 2 + ((-2 * a * z.re : ℝ) : ℂ) * z + ((a * ‖z‖ ^ 2 : ℝ) : ℂ)
      = (a : ℂ) * (z ^ 2 - (2 * z.re : ℂ) * z + (‖z‖ ^ 2 : ℂ)) := by push_cast; ring
    _ = 0 := by rw [sq_sub_two_re_mul_add_norm_sq, mul_zero]

/-! ### Explicit $\mathrm{SL}(2, \mathbb{Z})$ Constructor and Möbius Action -/

/-- Explicit constructor for $\begin{pmatrix} x & z \\ y & w \end{pmatrix} \in
\mathrm{SL}(2, \mathbb{Z})$ from integer entries satisfying $x w - z y = 1$. -/
def mkSL2Z (x z y w : ℤ) (hdet : x * w - z * y = 1) : SL(2, ℤ) :=
  ⟨Matrix.of fun i j : Fin 2 ↦
    match i, j with
    | 0, 0 => x
    | 0, 1 => z
    | 1, 0 => y
    | 1, 1 => w, by
    rw [Matrix.det_fin_two]; exact hdet⟩

/-- Top-left entry of `mkSL2Z`. -/
@[simp]
theorem mkSL2Z_zero_zero (x z y w : ℤ) (hdet : x * w - z * y = 1) :
    mkSL2Z x z y w hdet 0 0 = x := by rfl

/-- Top-right entry of `mkSL2Z`. -/
@[simp]
theorem mkSL2Z_zero_one (x z y w : ℤ) (hdet : x * w - z * y = 1) :
    mkSL2Z x z y w hdet 0 1 = z := by rfl

/-- Bottom-left entry of `mkSL2Z`. -/
@[simp]
theorem mkSL2Z_one_zero (x z y w : ℤ) (hdet : x * w - z * y = 1) :
    mkSL2Z x z y w hdet 1 0 = y := by rfl

/-- Bottom-right entry of `mkSL2Z`. -/
@[simp]
theorem mkSL2Z_one_one (x z y w : ℤ) (hdet : x * w - z * y = 1) :
    mkSL2Z x z y w hdet 1 1 = w := by rfl

/-- Nonvanishing of the Möbius denominator $\gamma z + \delta$ for any $g \in
\mathrm{SL}(2, \mathbb{Z})$ and $z \in \mathbb{H}$. -/
theorem sl2z_denom_ne_zero (g : SL(2, ℤ)) (z : ℍ) :
    (g 1 0 : ℂ) * (z : ℂ) + (g 1 1 : ℂ) ≠ 0 := by
  intro h0
  have him : (g 1 0 : ℝ) * z.im = 0 := by simpa using congr_arg Complex.im h0
  have hg10 : g 1 0 = 0 := by exact_mod_cast (mul_eq_zero.mp him).resolve_right z.im_ne_zero
  have hg11 : g 1 1 = 0 := by
    rw [hg10] at h0; exact_mod_cast (by simpa using h0 : (g 1 1 : ℂ) = 0)
  have hdet := g.prop
  rw [Matrix.det_fin_two] at hdet
  change g 0 0 * g 1 1 - g 0 1 * g 1 0 = 1 at hdet
  rw [hg10, hg11] at hdet
  norm_num at hdet

/-- Fractional-linear formula for the Möbius action of $g \in \mathrm{SL}(2, \mathbb{Z})$ on
$z \in \mathbb{H}$. -/
theorem coe_sl2z_smul (g : SL(2, ℤ)) (z : ℍ) :
    ((g • z : ℍ) : ℂ) =
      ((g 0 0 : ℂ) * (z : ℂ) + (g 0 1 : ℂ)) / ((g 1 0 : ℂ) * (z : ℂ) + (g 1 1 : ℂ)) := by
  simp [UpperHalfPlane.coe_specialLinearGroup_apply]

/-! ### Shared Single-Component Fractional-Linear Reduction -/

private theorem linear_rel_re_im {p q t : ℝ} {u v : ℍ}
    (hrel : (p : ℂ) * (u : ℂ) = (q : ℂ) * (v : ℂ) + (t : ℂ)) :
    p * u.re = q * v.re + t ∧ p * u.im = q * v.im :=
  ⟨by simpa using congr_arg Complex.re hrel, by simpa using congr_arg Complex.im hrel⟩

private theorem linear_rel_norm_sq {p q t : ℝ} {u v : ℍ}
    (hrel : (p : ℂ) * (u : ℂ) = (q : ℂ) * (v : ℂ) + (t : ℂ)) :
    p ^ 2 * ‖(u : ℂ)‖ ^ 2 = q ^ 2 * ‖(v : ℂ)‖ ^ 2 + 2 * q * t * v.re + t ^ 2 := by
  obtain ⟨hre, him⟩ := linear_rel_re_im hrel
  have hu : ‖(u : ℂ)‖ ^ 2 = u.re ^ 2 + u.im ^ 2 := by
    rw [Complex.sq_norm, Complex.normSq_apply]; simp [sq]
  have hv : ‖(v : ℂ)‖ ^ 2 = v.re ^ 2 + v.im ^ 2 := by
    rw [Complex.sq_norm, Complex.normSq_apply]; simp [sq]
  rw [hu, hv]
  calc
    p ^ 2 * (u.re ^ 2 + u.im ^ 2) = (p * u.re) ^ 2 + (p * u.im) ^ 2 := by ring
    _ = (q * v.re + t) ^ 2 + (q * v.im) ^ 2 := by rw [hre, him]
    _ = q ^ 2 * (v.re ^ 2 + v.im ^ 2) + 2 * q * t * v.re + t ^ 2 := by ring

private theorem frac_linear_eq_scale_iff {r p q t : ℝ} (hr : r ≠ 0) (hp : p ≠ 0) (hq : q ≠ 0)
    {u v : ℍ} (hrel : (p : ℂ) * (u : ℂ) = (q : ℂ) * (v : ℂ) + (t : ℂ))
    {x z y w : ℝ} (hden : (y : ℂ) * (v : ℂ) + (w : ℂ) ≠ 0) :
    ((x : ℂ) * (v : ℂ) + (z : ℂ)) / ((y : ℂ) * (v : ℂ) + (w : ℂ)) = (r : ℂ) * (u : ℂ) ↔
      z = (t / q) * x - (p * r / q) * ‖(u : ℂ)‖ ^ 2 * y ∧
      w = -(2 * v.re + t / q) * y + (p / (q * r)) * x := by
  have hpC : (p : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hp
  have hnorm := linear_rel_norm_sq hrel
  rw [div_eq_iff hden, eq_comm]
  have hmul_p :
      (r : ℂ) * (u : ℂ) * ((y : ℂ) * (v : ℂ) + (w : ℂ)) = (x : ℂ) * (v : ℂ) + (z : ℂ) ↔
        ((r * q * y : ℝ) : ℂ) * (v : ℂ) ^ 2 +
          ((r * q * w + r * t * y - p * x : ℝ) : ℂ) * (v : ℂ) +
          ((r * t * w - p * z : ℝ) : ℂ) = 0 := by
    have hsub : (p : ℂ) * ((r : ℂ) * (u : ℂ) * ((y : ℂ) * (v : ℂ) + (w : ℂ))) =
        (r : ℂ) * ((q : ℂ) * (v : ℂ) + (t : ℂ)) * ((y : ℂ) * (v : ℂ) + (w : ℂ)) := by
      calc
        (p : ℂ) * ((r : ℂ) * (u : ℂ) * ((y : ℂ) * (v : ℂ) + (w : ℂ)))
          = (r : ℂ) * ((p : ℂ) * (u : ℂ)) * ((y : ℂ) * (v : ℂ) + (w : ℂ)) := by ring
        _ = (r : ℂ) * ((q : ℂ) * (v : ℂ) + (t : ℂ)) * ((y : ℂ) * (v : ℂ) + (w : ℂ)) := by
          rw [hrel]
    refine ⟨fun h ↦ ?_, fun h ↦ mul_left_cancel₀ hpC ?_⟩
    · have hp_eq := congr_arg ((p : ℂ) * ·) h
      rw [hsub] at hp_eq; push_cast; linear_combination hp_eq
    · push_cast at h; rw [hsub]; linear_combination h
  rw [hmul_p, real_quad_eq_zero_iff v.im_ne_zero, UpperHalfPlane.coe_re]
  have hw_iff :
      r * q * w + r * t * y - p * x = -2 * (r * q * y) * v.re ↔
        w = -(2 * v.re + t / q) * y + (p / (q * r)) * x := by
    field_simp [hr, hq]; constructor <;> intro h <;> linarith
  rw [hw_iff]
  refine ⟨?_, ?_⟩
  · rintro ⟨hw, hz⟩
    refine ⟨?_, hw⟩
    apply mul_left_cancel₀ (mul_ne_zero hp hq)
    calc
      p * q * z = q * (r * t * w - r * q * y * ‖(v : ℂ)‖ ^ 2) := by linear_combination -q * hz
      _ = p * t * x - r * (q ^ 2 * ‖(v : ℂ)‖ ^ 2 + 2 * q * t * v.re + t ^ 2) * y := by
        rw [hw]; field_simp [hr, hq]; ring
      _ = p * t * x - r * (p ^ 2 * ‖(u : ℂ)‖ ^ 2) * y := by rw [← hnorm]
      _ = p * q * ((t / q) * x - (p * r / q) * ‖(u : ℂ)‖ ^ 2 * y) := by field_simp [hq]
  · rintro ⟨hz, hw⟩
    refine ⟨hw, mul_left_cancel₀ hq ?_⟩
    calc
      q * (r * t * w - p * z)
        = r * (p ^ 2 * ‖(u : ℂ)‖ ^ 2 - 2 * q * t * v.re - t ^ 2) * y := by
          rw [hw, hz]; field_simp [hr, hq]; ring
      _ = q * (r * q * y * ‖(v : ℂ)‖ ^ 2) := by rw [hnorm]; ring

private theorem sl2z_smul_eq_scale_iff {r p q t : ℝ} (hr : r ≠ 0) (hp : p ≠ 0) (hq : q ≠ 0)
    {u v : ℍ} (hrel : (p : ℂ) * (u : ℂ) = (q : ℂ) * (v : ℂ) + (t : ℂ)) (g : SL(2, ℤ)) :
    ((g • v : ℍ) : ℂ) = (r : ℂ) * (u : ℂ) ↔
      (g 0 1 : ℝ) = (t / q) * (g 0 0 : ℝ) - (p * r / q) * ‖(u : ℂ)‖ ^ 2 * (g 1 0 : ℝ) ∧
      (g 1 1 : ℝ) = -(2 * v.re + t / q) * (g 1 0 : ℝ) + (p / (q * r)) * (g 0 0 : ℝ) := by
  have hden : ((g 1 0 : ℝ) : ℂ) * (v : ℂ) + ((g 1 1 : ℝ) : ℂ) ≠ 0 := by
    simpa using sl2z_denom_ne_zero g v
  rw [coe_sl2z_smul]
  have hlhs : ((g 0 0 : ℂ) * (v : ℂ) + (g 0 1 : ℂ)) / ((g 1 0 : ℂ) * (v : ℂ) + (g 1 1 : ℂ)) =
      (((g 0 0 : ℝ) : ℂ) * (v : ℂ) + ((g 0 1 : ℝ) : ℂ)) /
        (((g 1 0 : ℝ) : ℂ) * (v : ℂ) + ((g 1 1 : ℝ) : ℂ)) := by push_cast; rfl
  rw [hlhs]; exact frac_linear_eq_scale_iff hr hp hq hrel hden

private theorem det_eq_one_iff_quadEq {p q t : ℝ} (hq : q ≠ 0) (A B : ℝ) (hA : A ≠ 0) (hB : B ≠ 0)
    {u v : ℍ} (hrel : (p : ℂ) * (u : ℂ) = (q : ℂ) * (v : ℂ) + (t : ℂ)) (x z y w : ℤ)
    (hz : (z : ℝ) = (t / q) * (x : ℝ) - (p * A / (q * B)) * ‖(u : ℂ)‖ ^ 2 * (y : ℝ))
    (hw : (w : ℝ) = -(2 * v.re + t / q) * (y : ℝ) + (p * B / (q * A)) * (x : ℝ)) :
    x * w - z * y = 1 ↔
      p * B ^ 2 * (x : ℝ) ^ 2 - 2 * p * (A * B) * u.re * (x : ℝ) * (y : ℝ) +
        p * A ^ 2 * ‖(u : ℂ)‖ ^ 2 * (y : ℝ) ^ 2 = q * (A * B) := by
  obtain ⟨hre, _⟩ := linear_rel_re_im hrel
  have hcast : (x * w - z * y = 1) ↔ ((x : ℝ) * (w : ℝ) - (z : ℝ) * (y : ℝ) = 1) := by
    exact_mod_cast Iff.rfl
  rw [hcast, hz, hw]
  refine ⟨fun h ↦ ?_, fun h ↦ ?_⟩
  · have h1 := congr_arg (q * A * B * ·) h; field_simp [hq, hA, hB] at h1
    linear_combination h1 - 2 * A * B * (x : ℝ) * (y : ℝ) * hre
  · field_simp [hq, hA, hB]; linear_combination h + 2 * A * B * (x : ℝ) * (y : ℝ) * hre

private theorem single_comp_iff {p q t : ℝ} (hp : p ≠ 0) (hq : q ≠ 0) (A B : ℝ)
    (hA : 0 < A) (hB : 0 < B) {u v : ℍ} (hrel : (p : ℂ) * (u : ℂ) = (q : ℂ) * (v : ℂ) + (t : ℂ))
    {Q : ℤ → ℤ → Prop} {Z W : ℤ → ℤ → ℝ}
    (hQ : ∀ x y : ℤ, (p * B ^ 2 * (x : ℝ) ^ 2 - 2 * p * (A * B) * u.re * (x : ℝ) * (y : ℝ) +
      p * A ^ 2 * ‖(u : ℂ)‖ ^ 2 * (y : ℝ) ^ 2 = q * (A * B)) ↔ Q x y)
    (hZ : ∀ x y : ℤ, (t / q) * (x : ℝ) - (p * A / (q * B)) * ‖(u : ℂ)‖ ^ 2 * (y : ℝ) = Z x y)
    (hW : ∀ x y : ℤ, -(2 * v.re + t / q) * (y : ℝ) + (p * B / (q * A)) * (x : ℝ) = W x y) :
    (∃ g : SL(2, ℤ), ((A / B : ℝ) : ℂ) * (u : ℂ) = ((g • v : ℍ) : ℂ)) ↔
      ∃ x y : ℤ, Q x y ∧ IsIntReal (Z x y) ∧ IsIntReal (W x y) := by
  have hAne : A ≠ 0 := hA.ne'
  have hBne : B ≠ 0 := hB.ne'
  have hr : A / B ≠ 0 := div_ne_zero hAne hBne
  have hr1 : p * (A / B) / q = p * A / (q * B) := by ring
  have hr2 : p / (q * (A / B)) = p * B / (q * A) := by field_simp [hAne, hBne, hq]
  constructor
  · rintro ⟨g, hg⟩
    obtain ⟨hz, hw⟩ := (sl2z_smul_eq_scale_iff hr hp hq hrel g).mp hg.symm
    rw [hr1] at hz; rw [hr2] at hw
    have hdet : g 0 0 * g 1 1 - g 0 1 * g 1 0 = 1 := by
      have h := g.prop; rwa [Matrix.det_fin_two] at h
    exact ⟨g 0 0, g 1 0, (hQ _ _).mp ((det_eq_one_iff_quadEq hq A B hAne hBne hrel
      (g 0 0) (g 0 1) (g 1 0) (g 1 1) hz hw).mp hdet),
      (isIntReal_iff _).mpr ⟨g 0 1, hz.trans (hZ _ _)⟩,
      (isIntReal_iff _).mpr ⟨g 1 1, hw.trans (hW _ _)⟩⟩
  · rintro ⟨x, y, hquad, hz_int, hw_int⟩
    obtain ⟨z, hz⟩ := (isIntReal_iff _).mp hz_int
    obtain ⟨w, hw⟩ := (isIntReal_iff _).mp hw_int
    have hz' := hz.trans (hZ x y).symm; have hw' := hw.trans (hW x y).symm
    have hdet : x * w - z * y = 1 :=
      (det_eq_one_iff_quadEq hq A B hAne hBne hrel x z y w hz' hw').mpr ((hQ x y).mpr hquad)
    refine ⟨mkSL2Z x z y w hdet, ((sl2z_smul_eq_scale_iff hr hp hq hrel _).mpr ?_).symm⟩
    simp [hr1, hr2, hz', hw']

private theorem pair_exists_iff {P₁ P₂ : SL(2, ℤ) → Prop} {Q₁ Z₁ W₁ Q₂ Z₂ W₂ : ℤ → ℤ → Prop}
    (h₁ : (∃ g, P₁ g) ↔ ∃ x y, Q₁ x y ∧ Z₁ x y ∧ W₁ x y)
    (h₂ : (∃ g, P₂ g) ↔ ∃ x' y', Q₂ x' y' ∧ Z₂ x' y' ∧ W₂ x' y') :
    (∃ g₁ g₂, P₁ g₁ ∧ P₂ g₂) ↔
      ∃ x₀ y₀ x'₀ y'₀, Q₁ x₀ y₀ ∧ Q₂ x'₀ y'₀ ∧ Z₁ x₀ y₀ ∧ W₁ x₀ y₀ ∧ Z₂ x'₀ y'₀ ∧ W₂ x'₀ y'₀ := by
  have hsplit : (∃ g₁ g₂, P₁ g₁ ∧ P₂ g₂) ↔ (∃ g₁, P₁ g₁) ∧ (∃ g₂, P₂ g₂) :=
    ⟨fun ⟨g₁, g₂, h1, h2⟩ ↦ ⟨⟨g₁, h1⟩, ⟨g₂, h2⟩⟩, fun ⟨⟨g₁, h1⟩, ⟨g₂, h2⟩⟩ ↦ ⟨g₁, g₂, h1, h2⟩⟩
  rw [hsplit, h₁, h₂]
  exact ⟨fun ⟨⟨x, y, q1, z1, w1⟩, ⟨x', y', q2, z2, w2⟩⟩ ↦ ⟨x, y, x', y', q1, q2, z1, w1, z2, w2⟩,
    fun ⟨x, y, x', y', q1, q2, z1, w1, z2, w2⟩ ↦ ⟨⟨x, y, q1, z1, w1⟩, ⟨x', y', q2, z2, w2⟩⟩⟩

/-! ### Type $(0, 0)$ Quadratic Characterization and Matrix Reconstruction -/

/-- Equivalence between type-$(0, 0)$ moduli self-duality and the pair of complex
fractional-linear equations in $\tau$ and $\rho$. -/
theorem thm_3_1_eq_3_18_iff (N₁ N₂ W₁ W₂ : ℕ)
    (hN₁ : 0 < N₁) (hN₂ : 0 < N₂) (hW₁ : 0 < W₁) (hW₂ : 0 < W₂) (τ ρ : ℍ) :
    IsSelfDualModuli 0 0 N₁ N₂ W₁ W₂ hN₁ hN₂ hW₁ hW₂ (τ, ρ) ↔
      ∃ g g' : SL(2, ℤ),
        (((N₁ * W₂ : ℝ) / (N₂ * W₁ : ℝ) : ℝ) : ℂ) * (τ : ℂ) =
          ((g 0 0 : ℂ) * (τ : ℂ) + (g 0 1 : ℂ)) / ((g 1 0 : ℂ) * (τ : ℂ) + (g 1 1 : ℂ)) ∧
        (((W₁ * W₂ : ℝ) / (N₁ * N₂ : ℝ) : ℝ) : ℂ) * (ρ : ℂ) =
          ((g' 0 0 : ℂ) * (ρ : ℂ) + (g' 0 1 : ℂ)) / ((g' 1 0 : ℂ) * (ρ : ℂ) + (g' 1 1 : ℂ)) := by
  simp only [isSelfDualModuli_iff, tDualityModuli_apply, applyZ2Moduli_zero_zero, Prod.ext_iff,
    UpperHalfPlane.ext_iff, coe_orbifoldModuli_fst, coe_orbifoldModuli_snd, coe_sl2z_smul]

private theorem reconstruct_type00_single (A B : ℝ) (hA : A ≠ 0) (hB : B ≠ 0) (u : ℍ)
    (x₀ y₀ : ℤ) {Z W : ℝ}
    (hq : B ^ 2 * (x₀ : ℝ) ^ 2 - 2 * (A * B) * u.re * (x₀ : ℝ) * (y₀ : ℝ) +
      A ^ 2 * ‖(u : ℂ)‖ ^ 2 * (y₀ : ℝ) ^ 2 = A * B)
    (hz₀ : IsIntReal Z) (hw₀ : IsIntReal W) (hZ : Z = -(A / B) * ‖(u : ℂ)‖ ^ 2 * (y₀ : ℝ))
    (hW : W = -2 * u.re * (y₀ : ℝ) + (B / A) * (x₀ : ℝ)) :
    ∃ g : SL(2, ℤ), ((A / B : ℝ) : ℂ) * (u : ℂ) = ((g • u : ℍ) : ℂ) ∧
      (g 0 0 : ℝ) = x₀ ∧ (g 0 1 : ℝ) = Z ∧ (g 1 0 : ℝ) = y₀ ∧ (g 1 1 : ℝ) = W := by
  obtain ⟨z, hz⟩ := (isIntReal_iff _).mp hz₀; obtain ⟨w, hw⟩ := (isIntReal_iff _).mp hw₀
  have hrel : ((1 : ℝ) : ℂ) * (u : ℂ) = ((1 : ℝ) : ℂ) * (u : ℂ) + ((0 : ℝ) : ℂ) := by simp
  have hz_std : (z : ℝ) = ((0 : ℝ) / 1) * (x₀ : ℝ) -
      (1 * A / (1 * B)) * ‖(u : ℂ)‖ ^ 2 * (y₀ : ℝ) := by rw [hz, hZ]; ring
  have hw_std : (w : ℝ) = -(2 * u.re + (0 : ℝ) / 1) * (y₀ : ℝ) +
      (1 * B / (1 * A)) * (x₀ : ℝ) := by rw [hw, hW]; ring
  have hdet : x₀ * w - z * y₀ = 1 :=
    (det_eq_one_iff_quadEq one_ne_zero A B hA hB hrel x₀ z y₀ w hz_std hw_std).mpr (by linarith)
  refine ⟨mkSL2Z x₀ z y₀ w hdet,
    ((sl2z_smul_eq_scale_iff (div_ne_zero hA hB) one_ne_zero one_ne_zero hrel _).mpr ?_).symm,
    rfl, hz, rfl, hw⟩
  simp only [mkSL2Z_zero_zero, mkSL2Z_zero_one, mkSL2Z_one_zero, mkSL2Z_one_one, hz, hw, hZ, hW]
  constructor <;> field_simp [hA, hB] <;> ring

/-- Explicit $\mathrm{SL}(2, \mathbb{Z}) \times \mathrm{SL}(2, \mathbb{Z})$ matrix reconstruction
for a type-$(0, 0)$ integer quadratic solution $(x_0, y_0, x'_0, y'_0)$ satisfying the four
integrality conditions. -/
theorem thm_3_1_matrix_reconstruction (N₁ N₂ W₁ W₂ : ℕ)
    (hN₁ : 0 < N₁) (hN₂ : 0 < N₂) (hW₁ : 0 < W₁) (hW₂ : 0 < W₂) (τ ρ : ℍ) (x₀ y₀ x'₀ y'₀ : ℤ)
    (hqτ : quadEqTau00 N₁ N₂ W₁ W₂ τ x₀ y₀) (hqρ : quadEqRho00 N₁ N₂ W₁ W₂ ρ x'₀ y'₀)
    (hz₀ : IsIntReal (z0Type00 N₁ N₂ W₁ W₂ τ y₀))
    (hw₀ : IsIntReal (w0Type00 N₁ N₂ W₁ W₂ τ x₀ y₀))
    (hz'₀ : IsIntReal (z0PrimeType00 N₁ N₂ W₁ W₂ ρ y'₀))
    (hw'₀ : IsIntReal (w0PrimeType00 N₁ N₂ W₁ W₂ ρ x'₀ y'₀)) :
    ∃ g g' : SL(2, ℤ),
      orbifoldModuli N₁ N₂ W₁ W₂ hN₁ hN₂ hW₁ hW₂ (τ, ρ) = tDualityModuli 0 0 g g' (τ, ρ) ∧
      (g 0 0 : ℝ) = x₀ ∧ (g 0 1 : ℝ) = z0Type00 N₁ N₂ W₁ W₂ τ y₀ ∧
      (g 1 0 : ℝ) = y₀ ∧ (g 1 1 : ℝ) = w0Type00 N₁ N₂ W₁ W₂ τ x₀ y₀ ∧
      (g' 0 0 : ℝ) = x'₀ ∧ (g' 0 1 : ℝ) = z0PrimeType00 N₁ N₂ W₁ W₂ ρ y'₀ ∧
      (g' 1 0 : ℝ) = y'₀ ∧ (g' 1 1 : ℝ) = w0PrimeType00 N₁ N₂ W₁ W₂ ρ x'₀ y'₀ := by
  rw [quadEqTau00_iff, UpperHalfPlane.coe_re] at hqτ
  rw [quadEqRho00_iff, UpperHalfPlane.coe_re] at hqρ
  obtain ⟨g, hg, hg00, hg01, hg10, hg11⟩ :=
    reconstruct_type00_single (N₁ * W₂ : ℝ) (N₂ * W₁ : ℝ) (by positivity) (by positivity) τ x₀ y₀
      (by linear_combination hqτ) hz₀ hw₀ (z0Type00_apply _ _ _ _ _ _)
      (by rw [w0Type00_apply, UpperHalfPlane.coe_re])
  obtain ⟨g', hg', hg'00, hg'01, hg'10, hg'11⟩ :=
    reconstruct_type00_single (W₁ * W₂ : ℝ) (N₁ * N₂ : ℝ) (by positivity) (by positivity) ρ
      x'₀ y'₀ (by linear_combination hqρ) hz'₀ hw'₀ (z0PrimeType00_apply _ _ _ _ _ _)
      (by rw [w0PrimeType00_apply, UpperHalfPlane.coe_re])
  refine ⟨g, g', ?_, hg00, hg01, hg10, hg11, hg'00, hg'01, hg'10, hg'11⟩
  simp only [tDualityModuli_apply, applyZ2Moduli_zero_zero, Prod.ext_iff, UpperHalfPlane.ext_iff,
    coe_orbifoldModuli_fst, coe_orbifoldModuli_snd]
  exact ⟨hg, hg'⟩

/-- Quadratic equation characterization of type-$(0, 0)$ self-duality for $(\tau, \rho) \in
\mathbb{H}^2$. -/
theorem thm_3_1 (N₁ N₂ W₁ W₂ : ℕ)
    (hN₁ : 0 < N₁) (hN₂ : 0 < N₂) (hW₁ : 0 < W₁) (hW₂ : 0 < W₂) (τ ρ : ℍ) :
    IsSelfDualModuli 0 0 N₁ N₂ W₁ W₂ hN₁ hN₂ hW₁ hW₂ (τ, ρ) ↔
      ∃ x₀ y₀ x'₀ y'₀ : ℤ,
        quadEqTau00 N₁ N₂ W₁ W₂ τ x₀ y₀ ∧
        quadEqRho00 N₁ N₂ W₁ W₂ ρ x'₀ y'₀ ∧
        IsIntReal (z0Type00 N₁ N₂ W₁ W₂ τ y₀) ∧
        IsIntReal (w0Type00 N₁ N₂ W₁ W₂ τ x₀ y₀) ∧
        IsIntReal (z0PrimeType00 N₁ N₂ W₁ W₂ ρ y'₀) ∧
        IsIntReal (w0PrimeType00 N₁ N₂ W₁ W₂ ρ x'₀ y'₀) := by
  have hrelτ : ((1 : ℝ) : ℂ) * (τ : ℂ) = ((1 : ℝ) : ℂ) * (τ : ℂ) + ((0 : ℝ) : ℂ) := by simp
  have hrelρ : ((1 : ℝ) : ℂ) * (ρ : ℂ) = ((1 : ℝ) : ℂ) * (ρ : ℂ) + ((0 : ℝ) : ℂ) := by simp
  simp only [isSelfDualModuli_iff, tDualityModuli_apply, applyZ2Moduli_zero_zero, Prod.ext_iff,
    UpperHalfPlane.ext_iff, coe_orbifoldModuli_fst, coe_orbifoldModuli_snd]
  refine pair_exists_iff
    (single_comp_iff one_ne_zero one_ne_zero (N₁ * W₂ : ℝ) (N₂ * W₁ : ℝ)
      (by positivity) (by positivity) hrelτ ?_ ?_ ?_)
    (single_comp_iff one_ne_zero one_ne_zero (W₁ * W₂ : ℝ) (N₁ * N₂ : ℝ)
      (by positivity) (by positivity) hrelρ ?_ ?_ ?_)
  · intro x y; rw [quadEqTau00_iff, UpperHalfPlane.coe_re]
    exact ⟨fun h ↦ by linear_combination h, fun h ↦ by linear_combination h⟩
  · intro x y; rw [z0Type00_apply]; ring
  · intro x y; rw [w0Type00_apply, UpperHalfPlane.coe_re]; ring
  · intro x' y'; rw [quadEqRho00_iff, UpperHalfPlane.coe_re]
    exact ⟨fun h ↦ by linear_combination h, fun h ↦ by linear_combination h⟩
  · intro x' y'; rw [z0PrimeType00_apply]; ring
  · intro x' y'; rw [w0PrimeType00_apply, UpperHalfPlane.coe_re]; ring

/-! ### Trivial Orbifold Check and Unit-Norm S-Duality Solution -/

/-- Under the trivial orbifold $N_1 = N_2 = W_1 = W_2 = 1$, $(x_0, y_0, x'_0, y'_0) =
(1, 0, 1, 0)$ solves both quadratic equations for every $(\tau, \rho) \in \mathbb{H}^2$ with
$(z_0, w_0, z'_0, w'_0) = (0, 1, 0, 1)$, reconstructing the identity pair $(1, 1) \in
\mathrm{SL}(2, \mathbb{Z})^2$. -/
theorem trivial_orbifold_solution (τ ρ : ℍ) :
    quadEqTau00 1 1 1 1 τ 1 0 ∧
    quadEqRho00 1 1 1 1 ρ 1 0 ∧
    z0Type00 1 1 1 1 τ 0 = 0 ∧
    w0Type00 1 1 1 1 τ 1 0 = 1 ∧
    z0PrimeType00 1 1 1 1 ρ 0 = 0 ∧
    w0PrimeType00 1 1 1 1 ρ 1 0 = 1 ∧
    mkSL2Z 1 0 0 1 (by norm_num) = (1 : SL(2, ℤ)) ∧
    orbifoldModuli 1 1 1 1 Nat.one_pos Nat.one_pos Nat.one_pos Nat.one_pos (τ, ρ) =
      tDualityModuli 0 0 1 1 (τ, ρ) := by
  refine ⟨by simp [quadEqTau00_iff], by simp [quadEqRho00_iff], by simp [z0Type00_apply],
    by simp [w0Type00_apply], by simp [z0PrimeType00_apply], by simp [w0PrimeType00_apply],
    ?_, ?_⟩
  · ext i j; fin_cases i <;> fin_cases j <;> rfl
  · simp [Prod.ext_iff, UpperHalfPlane.ext_iff]

/-- When $|\tau| = 1$ and $N_1 = N_2 = W_1 = W_2 = 1$, $(x_0, y_0) = (0, 1)$ satisfies the
$\tau$-quadratic equation with $z_0 = -1$ and $w_0 = -2\,\mathrm{Re}\,\tau$, and when
$\mathrm{Re}\,\tau = 0$ one has $\tau = i$ and the reconstructed matrix is $S \in
\mathrm{SL}(2, \mathbb{Z})$. -/
theorem unit_norm_s_duality_solution (τ : ℍ) (hτ : ‖(τ : ℂ)‖ = 1) :
    quadEqTau00 1 1 1 1 τ 0 1 ∧
    z0Type00 1 1 1 1 τ 1 = -1 ∧
    (IsIntReal (w0Type00 1 1 1 1 τ 0 1) ↔ IsIntReal (2 * τ.re)) ∧
    (τ.re = 0 →
      τ = UpperHalfPlane.I ∧
      w0Type00 1 1 1 1 τ 0 1 = 0 ∧
      mkSL2Z 0 (-1) 1 0 (by norm_num) = ModularGroup.S) := by
  refine ⟨by simp [quadEqTau00_iff, hτ], by simp [z0Type00_apply, hτ], ?_, ?_⟩
  · have hrew : w0Type00 1 1 1 1 τ 0 1 = -(2 * τ.re) := by
      rw [w0Type00_apply, UpperHalfPlane.coe_re]; norm_num
    rw [hrew]
    exact ⟨fun h ↦ by simpa using h.neg, fun h ↦ h.neg⟩
  · intro hre
    have him_sq : τ.im ^ 2 = 1 := by
      have hsq : ‖(τ : ℂ)‖ ^ 2 = τ.re ^ 2 + τ.im ^ 2 := by
        rw [Complex.sq_norm, Complex.normSq_apply]; simp [sq]
      rw [hτ, hre] at hsq; linarith
    have him : τ.im = 1 := by nlinarith [τ.im_pos]
    refine ⟨?_, by simp [w0Type00_apply, hre], ?_⟩
    · ext; apply Complex.ext <;> simp [hre, him]
    · ext i j; fin_cases i <;> fin_cases j <;> rfl

/-! ### Real and Imaginary-Quadratic Linear Relations Between $(\tau, \rho)$ -/

/-- Any two upper-half-plane moduli $\tau, \rho \in \mathbb{H}$ satisfy $p\tau = \rho + t$ for
real parameters $p > 0$ and $t \in \mathbb{R}$. -/
theorem exists_real_linear_rel (τ ρ : ℍ) :
    ∃ p t : ℝ, 0 < p ∧ (p : ℂ) * (τ : ℂ) = (ρ : ℂ) + (t : ℂ) := by
  refine ⟨ρ.im / τ.im, (ρ.im / τ.im) * τ.re - ρ.re, div_pos ρ.im_pos τ.im_pos, ?_⟩
  apply Complex.ext
  · simp
  · simp [div_mul_cancel₀ _ τ.im_ne_zero]

/-- If $\tau, \rho \in \mathbb{H}$ both lie in an imaginary quadratic field
$\mathbb{Q}(\sqrt{D})$ with $D < 0$, then there exist integers $p > 0$, $q > 0$, and
$t \in \mathbb{Z}$ such that $p\tau = q\rho + t$. -/
theorem exists_int_linear_rel_of_imag_quad (τ ρ : ℍ) (D : ℤ) (hD : D < 0)
    (r₁ s₁ r₂ s₂ : ℚ)
    (hτ : (τ : ℂ) = (r₁ : ℂ) + (s₁ : ℂ) * (Real.sqrt ((-D : ℤ) : ℝ) : ℂ) * Complex.I)
    (hρ : (ρ : ℂ) = (r₂ : ℂ) + (s₂ : ℂ) * (Real.sqrt ((-D : ℤ) : ℝ) : ℂ) * Complex.I) :
    ∃ p q t : ℤ, 0 < p ∧ 0 < q ∧
      ((p : ℤ) : ℂ) * (τ : ℂ) = ((q : ℤ) : ℂ) * (ρ : ℂ) + ((t : ℤ) : ℂ) := by
  have hsqrt_pos : 0 < Real.sqrt ((-D : ℤ) : ℝ) :=
    Real.sqrt_pos.mpr (by exact_mod_cast neg_pos.mpr hD)
  have hs₁_pos : 0 < s₁ := by
    have him := congr_arg Complex.im hτ
    simp only [UpperHalfPlane.coe_im, Complex.add_im, Complex.ratCast_im, Complex.mul_im,
      Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, Complex.ratCast_re, Complex.I_re,
      Complex.I_im, mul_zero, add_zero, sub_zero, mul_one, zero_add] at him
    exact_mod_cast pos_of_mul_pos_left (him ▸ τ.im_pos) hsqrt_pos.le
  have hs₂_pos : 0 < s₂ := by
    have him := congr_arg Complex.im hρ
    simp only [UpperHalfPlane.coe_im, Complex.add_im, Complex.ratCast_im, Complex.mul_im,
      Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, Complex.ratCast_re, Complex.I_re,
      Complex.I_im, mul_zero, add_zero, sub_zero, mul_one, zero_add] at him
    exact_mod_cast pos_of_mul_pos_left (him ▸ ρ.im_pos) hsqrt_pos.le
  let tℚ : ℚ := s₂ * r₁ - s₁ * r₂
  let p : ℤ := s₂.num * (s₁.den : ℤ) * (tℚ.den : ℤ)
  let q : ℤ := s₁.num * (s₂.den : ℤ) * (tℚ.den : ℤ)
  let t : ℤ := tℚ.num * (s₂.den : ℤ) * (s₁.den : ℤ)
  have hp_pos : 0 < p :=
    mul_pos (mul_pos (Rat.num_pos.mpr hs₂_pos) (Nat.cast_pos.mpr s₁.den_pos))
      (Nat.cast_pos.mpr tℚ.den_pos)
  have hq_pos : 0 < q :=
    mul_pos (mul_pos (Rat.num_pos.mpr hs₁_pos) (Nat.cast_pos.mpr s₂.den_pos))
      (Nat.cast_pos.mpr tℚ.den_pos)
  let M : ℚ := (s₂.den : ℚ) * (s₁.den : ℚ) * (tℚ.den : ℚ)
  have hpQ : (p : ℚ) = s₂ * M := by
    simp only [p, M, Int.cast_mul, Int.cast_natCast]
    linear_combination (s₁.den : ℚ) * (tℚ.den : ℚ) * (Rat.mul_den_eq_num s₂).symm
  have hqQ : (q : ℚ) = s₁ * M := by
    simp only [q, M, Int.cast_mul, Int.cast_natCast]
    linear_combination (s₂.den : ℚ) * (tℚ.den : ℚ) * (Rat.mul_den_eq_num s₁).symm
  have htQ : (t : ℚ) = tℚ * M := by
    simp only [t, M, Int.cast_mul, Int.cast_natCast]
    linear_combination (s₂.den : ℚ) * (s₁.den : ℚ) * (Rat.mul_den_eq_num tℚ).symm
  have h_im_eq : ((p : ℚ) : ℂ) * (s₁ : ℂ) = ((q : ℚ) : ℂ) * (s₂ : ℂ) := by
    exact_mod_cast (show (p : ℚ) * s₁ = (q : ℚ) * s₂ by rw [hpQ, hqQ]; ring)
  have h_re_eq : ((p : ℚ) : ℂ) * (r₁ : ℂ) = ((q : ℚ) : ℂ) * (r₂ : ℂ) + ((t : ℚ) : ℂ) := by
    exact_mod_cast
      (show (p : ℚ) * r₁ = (q : ℚ) * r₂ + (t : ℚ) by simp only [hpQ, hqQ, htQ, tℚ]; ring)
  refine ⟨p, q, t, hp_pos, hq_pos, ?_⟩
  rw [hτ, hρ, show ((p : ℤ) : ℂ) = ((p : ℚ) : ℂ) by simp,
    show ((q : ℤ) : ℂ) = ((q : ℚ) : ℂ) by simp, show ((t : ℤ) : ℂ) = ((t : ℚ) : ℂ) by simp]
  linear_combination h_re_eq + (Real.sqrt ((-D : ℤ) : ℝ) : ℂ) * Complex.I * h_im_eq

/-! ### Type $(1, 0)$ Quadratic Characterization -/

/-- Equivalence between type-$(1, 0)$ moduli self-duality and the $(p, q, t)$-substituted
fractional-linear equations under $p\tau = q\rho + t$. -/
theorem thm_3_2_eq_3_34_iff (p q t : ℝ) (hp : p ≠ 0) (hq : q ≠ 0)
    (N₁ N₂ W₁ W₂ : ℕ) (hN₁ : 0 < N₁) (hN₂ : 0 < N₂) (hW₁ : 0 < W₁) (hW₂ : 0 < W₂)
    (τ ρ : ℍ) (hrel : (p : ℂ) * (τ : ℂ) = (q : ℂ) * (ρ : ℂ) + (t : ℂ)) :
    IsSelfDualModuli 1 0 N₁ N₂ W₁ W₂ hN₁ hN₂ hW₁ hW₂ (τ, ρ) ↔
      ∃ g g' : SL(2, ℤ),
        (((N₁ * W₂ : ℝ) / (p * (N₂ * W₁ : ℝ)) : ℝ) : ℂ) * ((q : ℂ) * (ρ : ℂ) + (t : ℂ)) =
          ((g 0 0 : ℂ) * (ρ : ℂ) + (g 0 1 : ℂ)) / ((g 1 0 : ℂ) * (ρ : ℂ) + (g 1 1 : ℂ)) ∧
        (((W₁ * W₂ : ℝ) / (q * (N₁ * N₂ : ℝ)) : ℝ) : ℂ) * ((p : ℂ) * (τ : ℂ) - (t : ℂ)) =
          ((g' 0 0 : ℂ) * (τ : ℂ) + (g' 0 1 : ℂ)) / ((g' 1 0 : ℂ) * (τ : ℂ) + (g' 1 1 : ℂ)) := by
  have hpC : (p : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hp
  have hqC : (q : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hq
  have hlhs₁ :
      (((N₁ * W₂ : ℝ) / (N₂ * W₁ : ℝ) : ℝ) : ℂ) * (τ : ℂ) =
        (((N₁ * W₂ : ℝ) / (p * (N₂ * W₁ : ℝ)) : ℝ) : ℂ) * ((q : ℂ) * (ρ : ℂ) + (t : ℂ)) := by
    rw [← hrel]; push_cast; field_simp [hpC]
  have hrel' : (q : ℂ) * (ρ : ℂ) = (p : ℂ) * (τ : ℂ) - (t : ℂ) := eq_sub_of_add_eq hrel.symm
  have hlhs₂ :
      (((W₁ * W₂ : ℝ) / (N₁ * N₂ : ℝ) : ℝ) : ℂ) * (ρ : ℂ) =
        (((W₁ * W₂ : ℝ) / (q * (N₁ * N₂ : ℝ)) : ℝ) : ℂ) * ((p : ℂ) * (τ : ℂ) - (t : ℂ)) := by
    rw [← hrel']; push_cast; field_simp [hqC]
  simp only [isSelfDualModuli_iff, tDualityModuli_apply, applyZ2Moduli_one_zero, mirrorModuli_fst,
    mirrorModuli_snd, Prod.ext_iff, UpperHalfPlane.ext_iff, coe_orbifoldModuli_fst,
    coe_orbifoldModuli_snd, coe_sl2z_smul, hlhs₁, hlhs₂]

/-- Quadratic equation characterization of type-$(1, 0)$ self-duality for $(\tau, \rho) \in
\mathbb{H}^2$ satisfying $p\tau = q\rho + t$ with $p \neq 0$ and $q \neq 0$. -/
theorem thm_3_2 (p q t : ℝ) (hp : p ≠ 0) (hq : q ≠ 0)
    (N₁ N₂ W₁ W₂ : ℕ) (hN₁ : 0 < N₁) (hN₂ : 0 < N₂) (hW₁ : 0 < W₁) (hW₂ : 0 < W₂)
    (τ ρ : ℍ) (hrel : (p : ℂ) * (τ : ℂ) = (q : ℂ) * (ρ : ℂ) + (t : ℂ)) :
    IsSelfDualModuli 1 0 N₁ N₂ W₁ W₂ hN₁ hN₂ hW₁ hW₂ (τ, ρ) ↔
      ∃ x₀ y₀ x'₀ y'₀ : ℤ,
        quadEqTauScaled p q N₁ N₂ W₁ W₂ τ x₀ y₀ ∧
        quadEqRhoScaled p q N₁ N₂ W₁ W₂ ρ x'₀ y'₀ ∧
        IsIntReal (z0Type10 p q t N₁ N₂ W₁ W₂ τ x₀ y₀) ∧
        IsIntReal (w0Type10 p q t N₁ N₂ W₁ W₂ ρ x₀ y₀) ∧
        IsIntReal (z0PrimeType10 p q t N₁ N₂ W₁ W₂ ρ x'₀ y'₀) ∧
        IsIntReal (w0PrimeType10 p q t N₁ N₂ W₁ W₂ τ x'₀ y'₀) := by
  have hrel' : (q : ℂ) * (ρ : ℂ) = (p : ℂ) * (τ : ℂ) + ((-t : ℝ) : ℂ) := by
    push_cast; linear_combination -hrel
  simp only [isSelfDualModuli_iff, tDualityModuli_apply, applyZ2Moduli_one_zero, mirrorModuli_fst,
    mirrorModuli_snd, Prod.ext_iff, UpperHalfPlane.ext_iff, coe_orbifoldModuli_fst,
    coe_orbifoldModuli_snd]
  refine pair_exists_iff
    (single_comp_iff hp hq (N₁ * W₂ : ℝ) (N₂ * W₁ : ℝ) (by positivity) (by positivity) hrel
      ?_ ?_ ?_)
    (single_comp_iff hq hp (W₁ * W₂ : ℝ) (N₁ * N₂ : ℝ) (by positivity) (by positivity) hrel'
      ?_ ?_ ?_)
  · intro x y; rw [quadEqTauScaled_iff, UpperHalfPlane.coe_re]
    exact ⟨fun h ↦ by linear_combination h, fun h ↦ by linear_combination h⟩
  · intro x y; rw [z0Type10_apply]
  · intro x y; rw [w0Type10_apply, UpperHalfPlane.coe_re]
  · intro x' y'; rw [quadEqRhoScaled_iff, UpperHalfPlane.coe_re]
    exact ⟨fun h ↦ by linear_combination h, fun h ↦ by linear_combination h⟩
  · intro x' y'; rw [z0PrimeType10_apply]; ring
  · intro x' y'; rw [w0PrimeType10_apply, UpperHalfPlane.coe_re]; ring

/-! ### Type $(0, 1)$ and Type $(1, 1)$ Quadratic Characterizations -/

/-- Spacetime inversion $J \cdot \tau = -\bar{\tau}$ shifts $\tau \in \mathbb{H}$ horizontally by
$-2\,\mathrm{Re}\,\tau$. -/
theorem coe_J_smul_eq_sub_two_re (τ : ℍ) :
    ((UpperHalfPlane.J • τ : ℍ) : ℂ) = (τ : ℂ) - (2 * τ.re : ℂ) := by
  rw [UpperHalfPlane.coe_J_smul]
  apply Complex.ext <;> simp [two_mul]

/-- Quadratic equation characterization of type-$(0, 1)$ self-duality for $(\tau, \rho) \in
\mathbb{H}^2$. -/
theorem thm_3_3 (N₁ N₂ W₁ W₂ : ℕ)
    (hN₁ : 0 < N₁) (hN₂ : 0 < N₂) (hW₁ : 0 < W₁) (hW₂ : 0 < W₂) (τ ρ : ℍ) :
    IsSelfDualModuli 0 1 N₁ N₂ W₁ W₂ hN₁ hN₂ hW₁ hW₂ (τ, ρ) ↔
      ∃ x₀ y₀ x'₀ y'₀ : ℤ,
        quadEqTau00 N₁ N₂ W₁ W₂ τ x₀ y₀ ∧
        quadEqRho00 N₁ N₂ W₁ W₂ ρ x'₀ y'₀ ∧
        IsIntReal (z0Type01 N₁ N₂ W₁ W₂ τ x₀ y₀) ∧
        IsIntReal (w0Type01 N₁ N₂ W₁ W₂ x₀) ∧
        IsIntReal (z0PrimeType01 N₁ N₂ W₁ W₂ ρ x'₀ y'₀) ∧
        IsIntReal (w0PrimeType01 N₁ N₂ W₁ W₂ x'₀) := by
  have hrelτ :
      ((1 : ℝ) : ℂ) * (τ : ℂ) =
        ((1 : ℝ) : ℂ) * ((UpperHalfPlane.J • τ : ℍ) : ℂ) + ((2 * τ.re : ℝ) : ℂ) := by
    rw [coe_J_smul_eq_sub_two_re]; push_cast; ring
  have hrelρ :
      ((1 : ℝ) : ℂ) * (ρ : ℂ) =
        ((1 : ℝ) : ℂ) * ((UpperHalfPlane.J • ρ : ℍ) : ℂ) + ((2 * ρ.re : ℝ) : ℂ) := by
    rw [coe_J_smul_eq_sub_two_re]; push_cast; ring
  simp only [isSelfDualModuli_iff, tDualityModuli_apply, applyZ2Moduli_zero_one, invertModuli_fst,
    invertModuli_snd, Prod.ext_iff, UpperHalfPlane.ext_iff, coe_orbifoldModuli_fst,
    coe_orbifoldModuli_snd]
  refine pair_exists_iff
    (single_comp_iff one_ne_zero one_ne_zero (N₁ * W₂ : ℝ) (N₂ * W₁ : ℝ)
      (by positivity) (by positivity) hrelτ ?_ ?_ ?_)
    (single_comp_iff one_ne_zero one_ne_zero (W₁ * W₂ : ℝ) (N₁ * N₂ : ℝ)
      (by positivity) (by positivity) hrelρ ?_ ?_ ?_)
  · intro x y; rw [quadEqTau00_iff, UpperHalfPlane.coe_re]
    exact ⟨fun h ↦ by linear_combination h, fun h ↦ by linear_combination h⟩
  · intro x y; rw [z0Type01_apply, UpperHalfPlane.coe_re]; ring
  · intro x y; rw [w0Type01_apply, UpperHalfPlane.J_smul_re]; ring
  · intro x' y'; rw [quadEqRho00_iff, UpperHalfPlane.coe_re]
    exact ⟨fun h ↦ by linear_combination h, fun h ↦ by linear_combination h⟩
  · intro x' y'; rw [z0PrimeType01_apply, UpperHalfPlane.coe_re]; ring
  · intro x' y'; rw [w0PrimeType01_apply, UpperHalfPlane.J_smul_re]; ring

/-- Under the real linear relation $p\tau = q\rho + t$ ($p, q \neq 0$), the inverted moduli
$(-\bar{\tau}, -\bar{\rho})$ are affine-linearly expressed in terms of $(\rho, \tau)$ with shifted
translations. -/
theorem coe_J_smul_of_linear_rel {p q t : ℝ} (hp : p ≠ 0) (hq : q ≠ 0) {τ ρ : ℍ}
    (hrel : (p : ℂ) * (τ : ℂ) = (q : ℂ) * (ρ : ℂ) + (t : ℂ)) :
    ((UpperHalfPlane.J • τ : ℍ) : ℂ) =
        ((q : ℂ) * (ρ : ℂ) - (t : ℂ) - (2 * q * ρ.re : ℂ)) / (p : ℂ) ∧
      ((UpperHalfPlane.J • ρ : ℍ) : ℂ) =
        ((p : ℂ) * (τ : ℂ) + (t : ℂ) - (2 * p * τ.re : ℂ)) / (q : ℂ) := by
  obtain ⟨hre, _⟩ := linear_rel_re_im hrel
  have hpC : (p : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hp
  have hqC : (q : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hq
  have hreC : (p : ℂ) * (τ.re : ℂ) = (q : ℂ) * (ρ.re : ℂ) + (t : ℂ) := by exact_mod_cast hre
  rw [coe_J_smul_eq_sub_two_re, coe_J_smul_eq_sub_two_re]
  exact ⟨(eq_div_iff hpC).mpr (by linear_combination hrel - 2 * hreC),
    (eq_div_iff hqC).mpr (by linear_combination -hrel + 2 * hreC)⟩

/-- Quadratic equation characterization of type-$(1, 1)$ self-duality for $(\tau, \rho) \in
\mathbb{H}^2$ satisfying $p\tau = q\rho + t$ with $p \neq 0$ and $q \neq 0$. -/
theorem thm_3_4 (p q t : ℝ) (hp : p ≠ 0) (hq : q ≠ 0)
    (N₁ N₂ W₁ W₂ : ℕ) (hN₁ : 0 < N₁) (hN₂ : 0 < N₂) (hW₁ : 0 < W₁) (hW₂ : 0 < W₂)
    (τ ρ : ℍ) (hrel : (p : ℂ) * (τ : ℂ) = (q : ℂ) * (ρ : ℂ) + (t : ℂ)) :
    IsSelfDualModuli 1 1 N₁ N₂ W₁ W₂ hN₁ hN₂ hW₁ hW₂ (τ, ρ) ↔
      ∃ x₀ y₀ x'₀ y'₀ : ℤ,
        quadEqTauScaled p q N₁ N₂ W₁ W₂ τ x₀ y₀ ∧
        quadEqRhoScaled p q N₁ N₂ W₁ W₂ ρ x'₀ y'₀ ∧
        IsIntReal (z0Type11 p q t N₁ N₂ W₁ W₂ τ ρ x₀ y₀) ∧
        IsIntReal (w0Type11 p q t N₁ N₂ W₁ W₂ x₀ y₀) ∧
        IsIntReal (z0PrimeType11 p q t N₁ N₂ W₁ W₂ τ ρ x'₀ y'₀) ∧
        IsIntReal (w0PrimeType11 p q t N₁ N₂ W₁ W₂ x'₀ y'₀) := by
  have hrel₁ :
      (p : ℂ) * (τ : ℂ) =
        (q : ℂ) * ((UpperHalfPlane.J • ρ : ℍ) : ℂ) + ((t + 2 * q * ρ.re : ℝ) : ℂ) := by
    rw [coe_J_smul_eq_sub_two_re]; push_cast; linear_combination hrel
  have hrel₂ :
      (q : ℂ) * (ρ : ℂ) =
        (p : ℂ) * ((UpperHalfPlane.J • τ : ℍ) : ℂ) + ((2 * p * τ.re - t : ℝ) : ℂ) := by
    rw [coe_J_smul_eq_sub_two_re]; push_cast; linear_combination -hrel
  simp only [isSelfDualModuli_iff, tDualityModuli_apply, applyZ2Moduli_one_one, mirrorModuli_fst,
    mirrorModuli_snd, invertModuli_fst, invertModuli_snd, Prod.ext_iff, UpperHalfPlane.ext_iff,
    coe_orbifoldModuli_fst, coe_orbifoldModuli_snd]
  refine pair_exists_iff
    (single_comp_iff hp hq (N₁ * W₂ : ℝ) (N₂ * W₁ : ℝ) (by positivity) (by positivity) hrel₁
      ?_ ?_ ?_)
    (single_comp_iff hq hp (W₁ * W₂ : ℝ) (N₁ * N₂ : ℝ) (by positivity) (by positivity) hrel₂
      ?_ ?_ ?_)
  · intro x y; rw [quadEqTauScaled_iff, UpperHalfPlane.coe_re]
    exact ⟨fun h ↦ by linear_combination h, fun h ↦ by linear_combination h⟩
  · intro x y; rw [z0Type11_apply, UpperHalfPlane.coe_re]; field_simp [hq]; ring
  · intro x y; rw [w0Type11_apply, UpperHalfPlane.J_smul_re]; field_simp [hq]; ring
  · intro x' y'; rw [quadEqRhoScaled_iff, UpperHalfPlane.coe_re]
    exact ⟨fun h ↦ by linear_combination h, fun h ↦ by linear_combination h⟩
  · intro x' y'; rw [z0PrimeType11_apply, UpperHalfPlane.coe_re]; field_simp [hp]
  · intro x' y'; rw [w0PrimeType11_apply, UpperHalfPlane.J_smul_re]; field_simp [hp]; ring

end Papers.arxiv_2412_01319

end
