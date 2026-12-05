module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
S. Akansha, "Exploring Chebyshev Polynomial Approximations: Error Estimates for Functions of
Bounded Variation", arXiv:2404.18723 (v1), https://arxiv.org/abs/2404.18723. Original paper
copyright (c) 2024 S. Akansha, licensed under Creative Commons Attribution 4.0 International
(CC BY 4.0, https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
Section 5 of https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
statements and proofs translated and formalized in Lean 4; no endorsement by the original author
is implied. See README.md. -/

public import PaperLib.NumericalAnalysis.Approximation.ChebyshevQuadrature.Aliasing

import Mathlib.MeasureTheory.Function.L2Space

/-!
# Section 2: Preliminaries — Chebyshev Series, Gauss–Chebyshev Quadrature, and Aliasing Lemmas

This module formalizes Section 2 (`Preliminaries`) of S. Akansha, *Exploring Chebyshev Polynomial
Approximations: Error Estimates for Functions of Bounded Variation* (`arXiv:2404.18723v1`), under
standard Lean axioms:

* **Subsection 2.1 (Chebyshev series expansion on $[-1, 1]$)**: the inverse-cosine representation
  $T_j(t) = \cos(j \arccos t)$ on $[-1, 1]$, the three-case weighted orthogonality integral with
  weight $\omega(s) = (1 - s^2)^{-1/2}$, the weighted $L^2_\omega$ norms $\|T_j\|_\omega$, the
  pointwise Chebyshev series expansion, and the algebraic integral formulas for the Chebyshev
  coefficients $c_j$.
* **Subsection 2.1.1 (Gauss–Chebyshev quadrature formula)**: the $1$-indexed Chebyshev quadrature
  points $t_l = \cos\bigl(\frac{(2l - 1)\pi}{2n}\bigr)$ ($1 \le l \le n$), their bridge to
  $0$-indexed `gaussChebyshevNode`, the vanishing of $T_n(t_l)$, exactness of the $n$-point
  Gauss–Chebyshev quadrature rule for polynomials of degree at most $2n - 1$, and the $1$-indexed
  quadrature-approximated Chebyshev coefficient formulas $c_{k, n}$.
* **Subsection 2.2 (Notations and aliasing lemmas on $[a, b]$)**: bijectivity of the affine map
  $\mathsf{G} : [-1, 1] \to [a, b]$ with inverse $\mathsf{G}^{-1}$, the trigonometric change of
  variables for interval Chebyshev coefficients, the Fox–Parker Gauss–Chebyshev coefficient
  aliasing identity, the unweighted $L^1([a, b])$ partial-sum aliasing estimate, and bounded-
  variation counterexamples witnessing the necessity of continuity at the quadrature nodes.

## Main declarations

* `Papers.«arxiv-2404.18723».eval_T_eq_cos_mul_arccos`
* `Papers.«arxiv-2404.18723».integral_inv_sqrt_mul_eval_T_mul_eval_T`
* `Papers.«arxiv-2404.18723».integral_eval_T_sq_measureT`,
  `Papers.«arxiv-2404.18723».sqrt_integral_eval_T_sq_measureT`
* `Papers.«arxiv-2404.18723».hasSum_chebyshevSeries_Icc`,
  `Papers.«arxiv-2404.18723».chebyshevCosCoeff_eq_intervalIntegral_inv_sqrt`,
  `Papers.«arxiv-2404.18723».chebyshevCosCoeff_zero_div_two_eq_div_norm_sq`,
  `Papers.«arxiv-2404.18723».chebyshevCosCoeff_eq_div_norm_sq_of_ne_zero`
* `Papers.«arxiv-2404.18723».chebyshevQuadPoint`,
  `Papers.«arxiv-2404.18723».chebyshevQuadPoint_def`,
  `Papers.«arxiv-2404.18723».chebyshevQuadPoint_mem_Icc`,
  `Papers.«arxiv-2404.18723».chebyshevQuadPoint_val_succ`,
  `Papers.«arxiv-2404.18723».sum_Icc_chebyshevQuadPoint_eq_sum_gaussChebyshevNode`,
  `Papers.«arxiv-2404.18723».eval_T_chebyshevQuadPoint_eq_zero`
* `Papers.«arxiv-2404.18723».integral_inv_sqrt_mul_eval_eq_sum_chebyshevQuadPoint`,
  `Papers.«arxiv-2404.18723».gaussChebyshevApproxCoeff_eq_sum_chebyshevQuadPoint`,
  `Papers.«arxiv-2404.18723».intervalGaussChebyshevCoeff_eq_sum_chebyshevQuadPoint`
* `Papers.«arxiv-2404.18723».invOn_affineInv_affineMap_Icc`,
  `Papers.«arxiv-2404.18723».bijOn_affineMap_Icc`,
  `Papers.«arxiv-2404.18723».intervalChebyshevCoeff_eq_intervalIntegral_div_sqrt`,
  `Papers.«arxiv-2404.18723».intervalIntegral_div_sqrt_eq_integral_cos`
* `Papers.«arxiv-2404.18723».hasSum_ident_chebyshevApproxAccur`,
  `Papers.«arxiv-2404.18723».ident_chebyshevApproxAccur`,
  `Papers.«arxiv-2404.18723».ident_chebyshevApproxAccur_of_summable`
* `Papers.«arxiv-2404.18723».eLpNorm_chebyshevPartialSum_sub_approx_le_interval`,
  `Papers.«arxiv-2404.18723».integral_chebyshevPartialSum_sub_approx_le_interval`,
  `Papers.«arxiv-2404.18723».eLpNorm_chebyshevPartialSum_sub_approx_le_interval_of_summable`,
  `Papers.«arxiv-2404.18723».integral_chebyshevPartialSum_sub_approx_le_interval_of_summable`
* `Papers.«arxiv-2404.18723».exists_bv_counterexample_ident_chebyshevApproxAccur`,
  `Papers.«arxiv-2404.18723».exists_l1_counterexample_estimate_chebyshevCoeff`

## Source correspondence

`errestimates.tex` (`arXiv:2404.18723v1`, Section 2, lines 224–329):
* Subsection 2.1 (`\label{prelsec:chebyshevseries}`):
  - `\label{eq:chePoly}` (lines 227–230): `eval_T_eq_cos_mul_arccos`.
  - Weighted orthogonality on $[-1, 1]$ (lines 232–236):
    `integral_inv_sqrt_mul_eval_T_mul_eval_T`.
  - `\label{eq:CheExp}` (lines 239–245): `hasSum_chebyshevSeries_Icc`,
    `chebyshevCosCoeff_zero_div_two_eq_div_norm_sq`,
    `chebyshevCosCoeff_eq_div_norm_sq_of_ne_zero`.
  - `\label{eq:Orthogonality}` (lines 247–252): `integral_eval_T_sq_measureT`,
    `sqrt_integral_eval_T_sq_measureT`.
  - `\label{eq:Checoff}` (lines 254–256): `chebyshevCosCoeff_eq_intervalIntegral_inv_sqrt`.
* Subsection 2.1.1 (`\label{prelsec:gaussquad}`):
  - `\label{eq:ChePts}` and Chebyshev roots (lines 276–279): `chebyshevQuadPoint`,
    `chebyshevQuadPoint_def`, `chebyshevQuadPoint_mem_Icc`, `chebyshevQuadPoint_val_succ`,
    `sum_Icc_chebyshevQuadPoint_eq_sum_gaussChebyshevNode`, `eval_T_chebyshevQuadPoint_eq_zero`.
  - `\label{eq:quadformula}` (lines 273–275):
    `integral_inv_sqrt_mul_eval_eq_sum_chebyshevQuadPoint`.
  - `\label{eq:approxcoeff}` (lines 281–284):
    `gaussChebyshevApproxCoeff_eq_sum_chebyshevQuadPoint`,
    `intervalGaussChebyshevCoeff_eq_sum_chebyshevQuadPoint`.
* Subsection 2.2 (`Notations` and Lemmas 2.1–2.2, lines 287–329):
  - Affine bijection $\mathsf{G} : [-1, 1] \to [a, b]$ (lines 291–292):
    `invOn_affineInv_affineMap_Icc`, `bijOn_affineMap_Icc` (for `Polynomial.Chebyshev.affineMap`
    and `Polynomial.Chebyshev.affineInv`).
  - `\label{eq:c_jcostheta}` (lines 294–299):
    `intervalChebyshevCoeff_eq_intervalIntegral_div_sqrt`,
    `intervalIntegral_div_sqrt_eq_integral_cos` (with
    `Polynomial.Chebyshev.intervalChebyshevCoeff_eq_integral_cos`).
  - `\label{nthPartialSum.eq}` and `\label{CCoeff.Approx.eq}` (lines 301–308):
    `Polynomial.Chebyshev.chebyshevPartialSum` and
    `Polynomial.Chebyshev.chebyshevApproxPartialSum`.
  - Lemma 2.1 (`\label{Ident.ChebApproxAccur.lemma}`, lines 316–320):
    `hasSum_ident_chebyshevApproxAccur`, `ident_chebyshevApproxAccur`,
    `ident_chebyshevApproxAccur_of_summable`, and counterexample
    `exists_bv_counterexample_ident_chebyshevApproxAccur`.
  - Lemma 2.2 (`\label{Estimate.ChebCoeff.lem}`, lines 322–326):
    `eLpNorm_chebyshevPartialSum_sub_approx_le_interval`,
    `integral_chebyshevPartialSum_sub_approx_le_interval`,
    `eLpNorm_chebyshevPartialSum_sub_approx_le_interval_of_summable`,
    `integral_chebyshevPartialSum_sub_approx_le_interval_of_summable`, and counterexample
    `exists_l1_counterexample_estimate_chebyshevCoeff`.
-/

public section

open Filter MeasureTheory Polynomial.Chebyshev Set Topology
open scoped Polynomial Real ENNReal

namespace Papers.arxiv_2404_18723

/-! ### Subsection 2.1: Chebyshev series expansion and orthogonality on `[-1, 1]` -/

/-- Inverse-cosine representation of the first-kind Chebyshev polynomial on $[-1, 1]$: for every
$t \in [-1, 1]$ and $j \in \mathbb{N}$, $T_j(t) = \cos(j \arccos t)$. -/
theorem eval_T_eq_cos_mul_arccos {t : ℝ} (ht : t ∈ Set.Icc (-1 : ℝ) 1) (j : ℕ) :
    (T ℝ j).eval t = Real.cos ((j : ℝ) * Real.arccos t) := by
  conv_lhs => rw [← Real.cos_arccos ht.1 ht.2]
  rw [T_real_cos, Int.cast_natCast]

/-- Three-case weighted orthogonality relation for first-kind Chebyshev polynomials on $[-1, 1]$
against $\omega(s) = (1 - s^2)^{-1/2}$: the integral equals $0$ when $p \ne q$, $\pi$ when
$p = q = 0$, and $\pi / 2$ when $p = q \ne 0$. -/
theorem integral_inv_sqrt_mul_eval_T_mul_eval_T (p q : ℕ) :
    ∫ s in (-1 : ℝ)..1, (Real.sqrt (1 - s ^ 2))⁻¹ * (T ℝ p).eval s * (T ℝ q).eval s =
      if p ≠ q then 0 else if p = 0 then Real.pi else Real.pi / 2 := by
  have hint_eq :
      (∫ s in (-1 : ℝ)..1, (Real.sqrt (1 - s ^ 2))⁻¹ * (T ℝ p).eval s * (T ℝ q).eval s) =
        ∫ s, (T ℝ p).eval s * (T ℝ q).eval s ∂measureT := by
    rw [integral_measureT]
    refine intervalIntegral.integral_congr fun s _ ↦ ?_
    rw [Real.sqrt_inv]
    ring
  rw [hint_eq]
  by_cases hpq : p ≠ q
  · simp [hpq, integral_eval_T_real_mul_eval_T_real_measureT_of_ne hpq]
  · push Not at hpq
    subst hpq
    by_cases hp0 : p = 0
    · subst hp0
      simpa using integral_eval_T_real_mul_self_measureT_zero
    · simp [hp0, integral_T_real_mul_self_measureT_of_ne_zero hp0]

/-- Weighted $L^2_\omega$ squared norm of $T_j$ with respect to `measureT`:
$\int T_j(s)^2\,\mathrm{d}\mu_T(s)$ equals $\pi$ if $j = 0$ and $\pi / 2$ if $j \ne 0$. -/
theorem integral_eval_T_sq_measureT (j : ℕ) :
    ∫ s, ((T ℝ j).eval s) ^ 2 ∂measureT = if j = 0 then Real.pi else Real.pi / 2 := by
  simp_rw [sq]
  by_cases hj0 : j = 0
  · subst hj0
    simpa using integral_eval_T_real_mul_self_measureT_zero
  · simp [hj0, integral_T_real_mul_self_measureT_of_ne_zero hj0]

/-- Weighted $L^2_\omega$ norm of $T_j$ with respect to `measureT`:
$\bigl(\int T_j(s)^2\,\mathrm{d}\mu_T(s)\bigr)^{1/2}$ equals $\sqrt{\pi}$ for $j = 0$ and
$\sqrt{\pi / 2}$ for $j \ne 0$. -/
theorem sqrt_integral_eval_T_sq_measureT (j : ℕ) :
    Real.sqrt (∫ s, ((T ℝ j).eval s) ^ 2 ∂measureT) =
      if j = 0 then Real.sqrt Real.pi else Real.sqrt (Real.pi / 2) := by
  rw [integral_eval_T_sq_measureT]
  split_ifs <;> rfl

/-- Pointwise Chebyshev series expansion on $[-1, 1]$: if $f$ is continuous on $[-1, 1]$ and its
Chebyshev cosine coefficients are absolutely summable, then for every $t \in [-1, 1]$,
$c_0 / 2 + \sum_{j=1}^\infty c_j T_j(t) = f(t)$. -/
theorem hasSum_chebyshevSeries_Icc {f : ℝ → ℝ} (hf : ContinuousOn f (Set.Icc (-1) 1))
    (hsum : Summable (fun j : ℕ ↦ |chebyshevCosCoeff f j|))
    {t : ℝ} (ht : t ∈ Set.Icc (-1 : ℝ) 1) :
    HasSum (fun j : ℕ ↦
      if j = 0 then chebyshevCosCoeff f 0 / 2
      else chebyshevCosCoeff f j * (T ℝ j).eval t) (f t) := by
  have hsum' : Summable (fun j : ℕ ↦ |intervalChebyshevCoeff (-1) 1 f j|) := by
    simpa only [intervalChebyshevCoeff_neg_one_one] using hsum
  simpa only [intervalChebyshevCoeff_neg_one_one, affineInv_neg_one_one] using
    hasSum_intervalChebyshevSeries (by norm_num : (-1 : ℝ) < 1) hf hsum' ht

/-- Algebraic interval-integral formula for the Chebyshev coefficients on $[-1, 1]$:
$c_j(f) = \frac{2}{\pi} \int_{-1}^1 f(s) T_j(s) (1 - s^2)^{-1/2}\,\mathrm{d}s$. -/
theorem chebyshevCosCoeff_eq_intervalIntegral_inv_sqrt (f : ℝ → ℝ) (j : ℕ) :
    chebyshevCosCoeff f j =
      (2 / Real.pi) *
        ∫ s in (-1 : ℝ)..1, f s * (T ℝ j).eval s * (Real.sqrt (1 - s ^ 2))⁻¹ := by
  rw [← intervalChebyshevCoeff_neg_one_one, intervalChebyshevCoeff_eq_intervalIntegral]
  congr 1
  refine intervalIntegral.integral_congr fun s _ ↦ ?_
  rw [affineMap_neg_one_one, Real.sqrt_inv]

/-- Orthogonal-projection ratio for the zeroth Chebyshev term on $[-1, 1]$:
$c_0(f) / 2 = \langle f, T_0 \rangle_\omega / \|T_0\|_\omega^2$. -/
theorem chebyshevCosCoeff_zero_div_two_eq_div_norm_sq (f : ℝ → ℝ) :
    chebyshevCosCoeff f 0 / 2 =
      (∫ s in (-1 : ℝ)..1, (Real.sqrt (1 - s ^ 2))⁻¹ * f s * (T ℝ 0).eval s) /
        (∫ s, ((T ℝ 0).eval s) ^ 2 ∂measureT) := by
  have hT0 : (T ℝ 0) = T ℝ ((0 : ℕ) : ℤ) := by simp
  rw [chebyshevCosCoeff_eq_intervalIntegral_inv_sqrt, hT0, integral_eval_T_sq_measureT 0]
  simp only [↓reduceIte]
  have hint_eq :
      (∫ s in (-1 : ℝ)..1, f s * (T ℝ ((0 : ℕ) : ℤ)).eval s * (Real.sqrt (1 - s ^ 2))⁻¹) =
        ∫ s in (-1 : ℝ)..1, (Real.sqrt (1 - s ^ 2))⁻¹ * f s * (T ℝ ((0 : ℕ) : ℤ)).eval s :=
    intervalIntegral.integral_congr fun s _ ↦ by ring
  rw [hint_eq]
  field_simp [Real.pi_ne_zero]

/-- Orthogonal-projection ratio for higher Chebyshev coefficients on $[-1, 1]$: for every
$j \ne 0$, $c_j(f) = \langle f, T_j \rangle_\omega / \|T_j\|_\omega^2$. -/
theorem chebyshevCosCoeff_eq_div_norm_sq_of_ne_zero (f : ℝ → ℝ) {j : ℕ} (hj : j ≠ 0) :
    chebyshevCosCoeff f j =
      (∫ s in (-1 : ℝ)..1, (Real.sqrt (1 - s ^ 2))⁻¹ * f s * (T ℝ j).eval s) /
        (∫ s, ((T ℝ j).eval s) ^ 2 ∂measureT) := by
  rw [chebyshevCosCoeff_eq_intervalIntegral_inv_sqrt, integral_eval_T_sq_measureT]
  simp only [hj, ↓reduceIte]
  have hint_eq :
      (∫ s in (-1 : ℝ)..1, f s * (T ℝ j).eval s * (Real.sqrt (1 - s ^ 2))⁻¹) =
        ∫ s in (-1 : ℝ)..1, (Real.sqrt (1 - s ^ 2))⁻¹ * f s * (T ℝ j).eval s :=
    intervalIntegral.integral_congr fun s _ ↦ by ring
  rw [hint_eq]
  field_simp [Real.pi_ne_zero]

/-! ### Subsection 2.1.1: Gauss–Chebyshev quadrature points and exactness -/

/-- The $1$-indexed Chebyshev quadrature point
$t_l = \cos\bigl(\frac{(2l - 1)\pi}{2n}\bigr)$ for $n, l \in \mathbb{N}$. -/
noncomputable def chebyshevQuadPoint (n l : ℕ) : ℝ :=
  Real.cos (((2 * (l : ℝ) - 1) * Real.pi) / (2 * (n : ℝ)))

/-- Definitional formula for `Polynomial.Chebyshev.chebyshevQuadPoint`. -/
theorem chebyshevQuadPoint_def (n l : ℕ) :
    chebyshevQuadPoint n l = Real.cos (((2 * (l : ℝ) - 1) * Real.pi) / (2 * (n : ℝ))) := by
  rfl

/-- Every Chebyshev quadrature point `chebyshevQuadPoint n l` lies in $[-1, 1]$. -/
theorem chebyshevQuadPoint_mem_Icc (n l : ℕ) :
    chebyshevQuadPoint n l ∈ Set.Icc (-1 : ℝ) 1 :=
  ⟨Real.neg_one_le_cos _, Real.cos_le_one _⟩

/-- Index-shift compatibility identifying the $1$-indexed `chebyshevQuadPoint n (l.1 + 1)` with the
$0$-indexed `gaussChebyshevNode n l` for `l : Fin n`. -/
@[simp, grind =]
theorem chebyshevQuadPoint_val_succ (n : ℕ) (l : Fin n) :
    chebyshevQuadPoint n (l.1 + 1) = gaussChebyshevNode n l := by
  rw [chebyshevQuadPoint_def, gaussChebyshevNode_def]
  congr 1
  push_cast
  ring

/-- Reindexing identity equating a $1$-indexed sum over `l ∈ Finset.Icc 1 n` at
`chebyshevQuadPoint n l` with the `Fin n` sum at `gaussChebyshevNode n l`. -/
theorem sum_Icc_chebyshevQuadPoint_eq_sum_gaussChebyshevNode (n : ℕ) (g : ℝ → ℝ) :
    ∑ l ∈ Finset.Icc 1 n, g (chebyshevQuadPoint n l) =
      ∑ l : Fin n, g (gaussChebyshevNode n l) := by
  symm
  refine Finset.sum_bij (fun (l : Fin n) _ ↦ l.1 + 1)
    (fun l _ ↦ Finset.mem_Icc.mpr ⟨by omega, by have := l.2; omega⟩)
    (fun l₁ _ l₂ _ h ↦ Fin.ext (by omega))
    (fun m hm ↦ ⟨⟨m - 1, by obtain ⟨h1, h2⟩ := Finset.mem_Icc.mp hm; omega⟩,
      Finset.mem_univ _, by obtain ⟨h1, _⟩ := Finset.mem_Icc.mp hm; dsimp only; omega⟩)
    (fun l _ ↦ by rw [chebyshevQuadPoint_val_succ])

/-- For $n \ge 1$, the $n$ Chebyshev quadrature points `chebyshevQuadPoint n l` ($1 \le l \le n$)
are roots of the degree-$n$ first-kind Chebyshev polynomial $T_n$. -/
theorem eval_T_chebyshevQuadPoint_eq_zero {n : ℕ} (hn : 1 ≤ n) :
    ∀ l ∈ Finset.Icc 1 n, (T ℝ n).eval (chebyshevQuadPoint n l) = 0 := by
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
  intro l hl
  have hl_bounds := Finset.mem_Icc.mp hl
  let j : Fin (m + 1) := ⟨l - 1, by omega⟩
  have hlj : l = j.1 + 1 := by
    dsimp only [j]
    omega
  rw [hlj, chebyshevQuadPoint_val_succ, gaussChebyshevNode_succ, Int.natCast_add, Int.natCast_one]
  exact eval_T_chebyshevZeroNode m j

/-- Exactness of the $n$-point Gauss–Chebyshev quadrature rule on $[-1, 1]$: for every $n \ge 1$
and every polynomial $P \in \mathbb{R}[X]$ with $\deg(P) \le 2n - 1$,
$\int_{-1}^1 (1 - s^2)^{-1/2} P(s)\,\mathrm{d}s = \frac{\pi}{n} \sum_{l=1}^n P(t_l)$. -/
theorem integral_inv_sqrt_mul_eval_eq_sum_chebyshevQuadPoint {n : ℕ} (hn : 1 ≤ n)
    {P : ℝ[X]} (hP : P.natDegree ≤ 2 * n - 1) :
    ∫ s in (-1 : ℝ)..1, (Real.sqrt (1 - s ^ 2))⁻¹ * P.eval s =
      (Real.pi / (n : ℝ)) * ∑ l ∈ Finset.Icc 1 n, P.eval (chebyshevQuadPoint n l) := by
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
  have hdeg : P.natDegree ≤ 2 * m + 1 := by omega
  have hint_eq :
      (∫ s in (-1 : ℝ)..1, (Real.sqrt (1 - s ^ 2))⁻¹ * P.eval s) =
        ∫ s, P.eval s ∂measureT := by
    rw [integral_measureT]
    refine intervalIntegral.integral_congr fun s _ ↦ ?_
    rw [Real.sqrt_inv, mul_comm]
  rw [hint_eq, sum_Icc_chebyshevQuadPoint_eq_sum_gaussChebyshevNode (m + 1) (fun x ↦ P.eval x)]
  simp_rw [gaussChebyshevNode_succ]
  rw [Nat.cast_add, Nat.cast_one]
  exact integral_eval_eq_sum_chebyshevZeroNode m hdeg

/-- Expression of the $n$-point Gauss–Chebyshev approximate coefficient on $[-1, 1]$ as a
$1$-indexed sum over `chebyshevQuadPoint n l` ($1 \le l \le n$). -/
theorem gaussChebyshevApproxCoeff_eq_sum_chebyshevQuadPoint (n : ℕ) (f : ℝ → ℝ) (k : ℕ) :
    gaussChebyshevApproxCoeff n f k =
      (2 / (n : ℝ)) *
        ∑ l ∈ Finset.Icc 1 n,
          f (chebyshevQuadPoint n l) * (T ℝ k).eval (chebyshevQuadPoint n l) := by
  rw [gaussChebyshevApproxCoeff_def,
    ← sum_Icc_chebyshevQuadPoint_eq_sum_gaussChebyshevNode n
      (fun t ↦ f t * (T ℝ k).eval t)]

/-- Expression of the interval Gauss–Chebyshev approximate coefficient $c_{k, n}(f)$ on $[a, b]$ as
a $1$-indexed sum over `chebyshevQuadPoint n l` ($1 \le l \le n$). -/
theorem intervalGaussChebyshevCoeff_eq_sum_chebyshevQuadPoint (a b : ℝ) (n : ℕ)
    (f : ℝ → ℝ) (k : ℕ) :
    intervalGaussChebyshevCoeff a b n f k =
      (2 / (n : ℝ)) *
        ∑ l ∈ Finset.Icc 1 n,
          f (affineMap a b (chebyshevQuadPoint n l)) *
            (T ℝ k).eval (chebyshevQuadPoint n l) := by
  rw [intervalGaussChebyshevCoeff_def, gaussChebyshevApproxCoeff_eq_sum_chebyshevQuadPoint]

/-! ### Subsection 2.2: Affine interval bijection, integral change of variables, and aliasing -/

/-- Whenever $a \ne b$, `affineInv a b` and `affineMap a b` are two-sided inverses between
$[-1, 1]$ and $[a, b]$. -/
theorem invOn_affineInv_affineMap_Icc {a b : ℝ} (hab : a ≠ b) :
    Set.InvOn (affineInv a b) (affineMap a b) (Set.Icc (-1) 1) (Set.Icc a b) :=
  ⟨fun t _ ↦ affineInv_affineMap hab t, fun x _ ↦ affineMap_affineInv hab x⟩

/-- For $a < b$, `affineMap a b` is a bijection from $[-1, 1]$ onto $[a, b]$ with inverse
`affineInv a b`. -/
theorem bijOn_affineMap_Icc {a b : ℝ} (hab : a < b) :
    Set.BijOn (affineMap a b) (Set.Icc (-1) 1) (Set.Icc a b) :=
  (invOn_affineInv_affineMap_Icc hab.ne).bijOn
    (fun _ ht ↦ affineMap_mem_Icc hab.le ht)
    (fun _ hx ↦ affineInv_mem_Icc hab hx)

/-- Algebraic quotient-integral formula for the interval Chebyshev coefficient $c_j(f)$ on
$[a, b]$: $c_j(f) = \frac{2}{\pi} \int_{-1}^1 \frac{f(\mathsf{G}(t)) T_j(t)}{\sqrt{1 - t^2}}\,
\mathrm{d}t$. -/
theorem intervalChebyshevCoeff_eq_intervalIntegral_div_sqrt (a b : ℝ) (f : ℝ → ℝ) (j : ℕ) :
    intervalChebyshevCoeff a b f j =
      (2 / Real.pi) *
        ∫ t in (-1 : ℝ)..1, (f (affineMap a b t) * (T ℝ j).eval t) / Real.sqrt (1 - t ^ 2) := by
  rw [intervalChebyshevCoeff_eq_intervalIntegral]
  congr 1
  refine intervalIntegral.integral_congr fun t _ ↦ ?_
  rw [Real.sqrt_inv, div_eq_mul_inv]

/-- Change-of-variables identity $t = \cos \theta$ equating the algebraic Chebyshev integral on
$[-1, 1]$ to the trigonometric cosine integral on $[0, \pi]$ for any function on $[a, b]$. -/
theorem intervalIntegral_div_sqrt_eq_integral_cos (a b : ℝ) (f : ℝ → ℝ) (j : ℕ) :
    (2 / Real.pi) *
        (∫ t in (-1 : ℝ)..1, (f (affineMap a b t) * (T ℝ j).eval t) / Real.sqrt (1 - t ^ 2)) =
      (2 / Real.pi) *
        ∫ θ in (0 : ℝ)..Real.pi, f (affineMap a b (Real.cos θ)) * Real.cos ((j : ℝ) * θ) := by
  rw [← intervalChebyshevCoeff_eq_intervalIntegral_div_sqrt, intervalChebyshevCoeff_eq_integral_cos]

/-- Gauss–Chebyshev coefficient aliasing identity in `HasSum` form: for $a \le b$, $n \ge 1$,
$k < 2n$, and $f$ continuous on $[a, b]$ with summable aliased coefficient pairs
$|c_{2(j+1)n - k} + c_{2(j+1)n + k}|$, the alternating series
$\sum_{j=0}^\infty (-1)^{j+1} (c_{2(j+1)n - k} + c_{2(j+1)n + k})$ converges to $c_{k, n} - c_k$. -/
theorem hasSum_ident_chebyshevApproxAccur {a b : ℝ} (hab : a ≤ b) {n k : ℕ}
    (hn : 1 ≤ n) (hk : k < 2 * n) {f : ℝ → ℝ} (hf : ContinuousOn f (Set.Icc a b))
    (hsum : Summable (fun j : ℕ ↦
      |intervalChebyshevCoeff a b f (2 * (j + 1) * n - k) +
        intervalChebyshevCoeff a b f (2 * (j + 1) * n + k)|)) :
    HasSum (fun j : ℕ ↦
      (-1 : ℝ) ^ (j + 1) *
        (intervalChebyshevCoeff a b f (2 * (j + 1) * n - k) +
          intervalChebyshevCoeff a b f (2 * (j + 1) * n + k)))
      (intervalGaussChebyshevCoeff a b n f k - intervalChebyshevCoeff a b f k) :=
  hasSum_intervalGaussChebyshevCoeff_sub hab hn hk hf hsum

/-- Gauss–Chebyshev coefficient aliasing identity (`tsum` form): for $a \le b$, $n \ge 1$,
$k < 2n$, and $f$ continuous on $[a, b]$ with summable aliased coefficient pairs,
$c_{k, n} - c_k = \sum_{j=0}^\infty (-1)^{j+1} (c_{2(j+1)n - k} + c_{2(j+1)n + k})$. -/
theorem ident_chebyshevApproxAccur {a b : ℝ} (hab : a ≤ b) {n k : ℕ}
    (hn : 1 ≤ n) (hk : k < 2 * n) {f : ℝ → ℝ} (hf : ContinuousOn f (Set.Icc a b))
    (hsum : Summable (fun j : ℕ ↦
      |intervalChebyshevCoeff a b f (2 * (j + 1) * n - k) +
        intervalChebyshevCoeff a b f (2 * (j + 1) * n + k)|)) :
    intervalGaussChebyshevCoeff a b n f k - intervalChebyshevCoeff a b f k =
      ∑' j : ℕ, (-1 : ℝ) ^ (j + 1) *
        (intervalChebyshevCoeff a b f (2 * (j + 1) * n - k) +
          intervalChebyshevCoeff a b f (2 * (j + 1) * n + k)) :=
  intervalGaussChebyshevCoeff_sub_eq_tsum hab hn hk hf hsum

/-- Gauss–Chebyshev coefficient aliasing identity under full absolute summability
$\sum_{m=0}^\infty |c_m| < \infty$ for $f$ continuous on $[a, b]$ ($a \le b$, $n \ge 1$,
$k < 2n$). -/
theorem ident_chebyshevApproxAccur_of_summable {a b : ℝ} (hab : a ≤ b) {n k : ℕ}
    (hn : 1 ≤ n) (hk : k < 2 * n) {f : ℝ → ℝ} (hf : ContinuousOn f (Set.Icc a b))
    (hsum : Summable (fun m : ℕ ↦ |intervalChebyshevCoeff a b f m|)) :
    intervalGaussChebyshevCoeff a b n f k - intervalChebyshevCoeff a b f k =
      ∑' j : ℕ, (-1 : ℝ) ^ (j + 1) *
        (intervalChebyshevCoeff a b f (2 * (j + 1) * n - k) +
          intervalChebyshevCoeff a b f (2 * (j + 1) * n + k)) :=
  intervalGaussChebyshevCoeff_sub_eq_tsum_of_summable hab hn hk hf hsum

/-- Unweighted $L^1([a, b])$ bound (`eLpNorm` form) between the exact degree-$d$ Chebyshev partial
sum $C_d[f]$ and the $n$-node quadrature-approximated partial sum $C_{d, n}[f]$: for $a \le b$,
$n \ge 1$, $d < 2n$, and $f$ continuous on $[a, b]$ with summable aliased coefficient blocks,
$\|C_d[f] - C_{d, n}[f]\|_{L^1([a, b])} \le
(b - a) \sum_{j=0}^\infty \sum_{i = 2(j+1)n - d}^{2(j+1)n + d} |c_i|$. -/
theorem eLpNorm_chebyshevPartialSum_sub_approx_le_interval {a b : ℝ} (hab : a ≤ b)
    {n d : ℕ} (hn : 1 ≤ n) (hd : d < 2 * n) {f : ℝ → ℝ}
    (hf : ContinuousOn f (Set.Icc a b))
    (hsum : Summable (fun j : ℕ ↦
      ∑ i ∈ Finset.Icc (2 * (j + 1) * n - d) (2 * (j + 1) * n + d),
        |intervalChebyshevCoeff a b f i|)) :
    (MeasureTheory.eLpNorm
      (fun x ↦ chebyshevPartialSum a b f d x - chebyshevApproxPartialSum a b n f d x) 1
      (MeasureTheory.volume.restrict (Set.Icc a b))).toReal ≤
      (b - a) * ∑' j : ℕ,
        ∑ i ∈ Finset.Icc (2 * (j + 1) * n - d) (2 * (j + 1) * n + d),
          |intervalChebyshevCoeff a b f i| :=
  toReal_eLpNorm_chebyshevPartialSum_sub_approx_le hab hn hd hf hsum

/-- Interval-integral companion to `eLpNorm_chebyshevPartialSum_sub_approx_le_interval`: for
$a \le b$, $n \ge 1$, $d < 2n$, and $f$ continuous on $[a, b]$ with summable aliased blocks,
$\int_a^b |C_d[f](x) - C_{d, n}[f](x)|\,\mathrm{d}x \le
(b - a) \sum_{j=0}^\infty \sum_{i = 2(j+1)n - d}^{2(j+1)n + d} |c_i|$. -/
theorem integral_chebyshevPartialSum_sub_approx_le_interval {a b : ℝ} (hab : a ≤ b)
    {n d : ℕ} (hn : 1 ≤ n) (hd : d < 2 * n) {f : ℝ → ℝ}
    (hf : ContinuousOn f (Set.Icc a b))
    (hsum : Summable (fun j : ℕ ↦
      ∑ i ∈ Finset.Icc (2 * (j + 1) * n - d) (2 * (j + 1) * n + d),
        |intervalChebyshevCoeff a b f i|)) :
    ∫ x in a..b, |chebyshevPartialSum a b f d x - chebyshevApproxPartialSum a b n f d x| ≤
      (b - a) * ∑' j : ℕ,
        ∑ i ∈ Finset.Icc (2 * (j + 1) * n - d) (2 * (j + 1) * n + d),
          |intervalChebyshevCoeff a b f i| :=
  integral_abs_chebyshevPartialSum_sub_approx_le hab hn hd hf hsum

private lemma sum_Icc_sub_add_le_sum_range {c : ℕ → ℝ} (hc_nn : ∀ i, 0 ≤ c i) :
    ∀ {M d : ℕ}, d ≤ M →
      ∑ i ∈ Finset.Icc (M - d) (M + d), c i ≤
        ∑ k ∈ Finset.range (d + 1), (c (M - k) + c (M + k))
  | M, 0, _ => by
      simp only [Nat.sub_zero, add_zero, Finset.Icc_self, Finset.sum_singleton, zero_add,
        Finset.sum_range_one]
      linarith [hc_nn M]
  | M, d + 1, hd => by
      have hset : Finset.Icc (M - (d + 1)) (M + (d + 1)) =
          insert (M - (d + 1)) (insert (M + (d + 1)) (Finset.Icc (M - d) (M + d))) := by
        ext x
        simp only [Finset.mem_Icc, Finset.mem_insert]
        omega
      have hnot1 : M - (d + 1) ∉ insert (M + (d + 1)) (Finset.Icc (M - d) (M + d)) := by
        simp only [Finset.mem_insert, Finset.mem_Icc]
        omega
      have hnot2 : M + (d + 1) ∉ Finset.Icc (M - d) (M + d) := by
        simp only [Finset.mem_Icc]
        omega
      rw [hset, Finset.sum_insert hnot1, Finset.sum_insert hnot2,
        Finset.sum_range_succ _ (d + 1)]
      linarith [sum_Icc_sub_add_le_sum_range hc_nn (M := M) (d := d) (by omega)]

private lemma summable_block_intervalChebyshevCoeff_of_summable (a b : ℝ) {n d : ℕ}
    (hn : 1 ≤ n) (hd : d < 2 * n) {f : ℝ → ℝ}
    (hsum : Summable (fun m : ℕ ↦ |intervalChebyshevCoeff a b f m|)) :
    Summable (fun j : ℕ ↦
      ∑ i ∈ Finset.Icc (2 * (j + 1) * n - d) (2 * (j + 1) * n + d),
        |intervalChebyshevCoeff a b f i|) := by
  let c : ℕ → ℝ := fun i ↦ |intervalChebyshevCoeff a b f i|
  have hc_nn : ∀ i, 0 ≤ c i := fun _ ↦ abs_nonneg _
  have hmaj_sum : Summable (fun j : ℕ ↦
      ∑ k ∈ Finset.range (d + 1),
        (c (2 * (j + 1) * n - k) + c (2 * (j + 1) * n + k))) := by
    refine summable_sum fun k hk ↦ ?_
    have hkd : k ≤ d := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
    have hinj_sub : Function.Injective (fun j : ℕ ↦ 2 * (j + 1) * n - k) := fun j₁ j₂ h ↦ by
      dsimp only at h
      have h1 : k ≤ 2 * (j₁ + 1) * n := by nlinarith
      have h2 : k ≤ 2 * (j₂ + 1) * n := by nlinarith
      have heq : 2 * (j₁ + 1) * n = 2 * (j₂ + 1) * n := by omega
      nlinarith
    have hinj_add : Function.Injective (fun j : ℕ ↦ 2 * (j + 1) * n + k) := fun _ _ h ↦ by
      dsimp only at h
      nlinarith
    exact (hsum.comp_injective hinj_sub).add (hsum.comp_injective hinj_add)
  exact Summable.of_nonneg_of_le (fun _ ↦ Finset.sum_nonneg fun i _ ↦ hc_nn i)
    (fun j ↦ sum_Icc_sub_add_le_sum_range hc_nn (by nlinarith)) hmaj_sum

/-- Corollary of `eLpNorm_chebyshevPartialSum_sub_approx_le_interval` under full absolute
summability $\sum_{m=0}^\infty |c_m| < \infty$ for $f$ continuous on $[a, b]$ ($a \le b$,
$n \ge 1$, $d < 2n$). -/
theorem eLpNorm_chebyshevPartialSum_sub_approx_le_interval_of_summable {a b : ℝ} (hab : a ≤ b)
    {n d : ℕ} (hn : 1 ≤ n) (hd : d < 2 * n) {f : ℝ → ℝ}
    (hf : ContinuousOn f (Set.Icc a b))
    (hsum : Summable (fun m : ℕ ↦ |intervalChebyshevCoeff a b f m|)) :
    (MeasureTheory.eLpNorm
      (fun x ↦ chebyshevPartialSum a b f d x - chebyshevApproxPartialSum a b n f d x) 1
      (MeasureTheory.volume.restrict (Set.Icc a b))).toReal ≤
      (b - a) * ∑' j : ℕ,
        ∑ i ∈ Finset.Icc (2 * (j + 1) * n - d) (2 * (j + 1) * n + d),
          |intervalChebyshevCoeff a b f i| :=
  eLpNorm_chebyshevPartialSum_sub_approx_le_interval hab hn hd hf
    (summable_block_intervalChebyshevCoeff_of_summable a b hn hd hsum)

/-- Interval-integral companion to
`eLpNorm_chebyshevPartialSum_sub_approx_le_interval_of_summable` under full absolute summability
$\sum_{m=0}^\infty |c_m| < \infty$. -/
theorem integral_chebyshevPartialSum_sub_approx_le_interval_of_summable {a b : ℝ} (hab : a ≤ b)
    {n d : ℕ} (hn : 1 ≤ n) (hd : d < 2 * n) {f : ℝ → ℝ}
    (hf : ContinuousOn f (Set.Icc a b))
    (hsum : Summable (fun m : ℕ ↦ |intervalChebyshevCoeff a b f m|)) :
    ∫ x in a..b, |chebyshevPartialSum a b f d x - chebyshevApproxPartialSum a b n f d x| ≤
      (b - a) * ∑' j : ℕ,
        ∑ i ∈ Finset.Icc (2 * (j + 1) * n - d) (2 * (j + 1) * n + d),
          |intervalChebyshevCoeff a b f i| :=
  integral_chebyshevPartialSum_sub_approx_le_interval hab hn hd hf
    (summable_block_intervalChebyshevCoeff_of_summable a b hn hd hsum)

/-! ### Bounded-variation discontinuity counterexamples at quadrature nodes -/

private lemma memLp_rightContSign_measureT :
    MeasureTheory.MemLp (fun t ↦ rightContSign (affineMap (-1) 1 t)) 2 measureT := by
  have haesm : AEStronglyMeasurable (fun t ↦ rightContSign (affineMap (-1) 1 t)) measureT := by
    have hfun : (fun t : ℝ ↦ rightContSign (affineMap (-1) 1 t)) =
        fun t : ℝ ↦ if t < 0 then (-1 : ℝ) else 1 :=
      _root_.funext fun t ↦ by rw [affineMap_neg_one_one, rightContSign_def]
    rw [hfun]
    exact (Measurable.ite measurableSet_Iio measurable_const measurable_const).aestronglyMeasurable
  rw [MeasureTheory.memLp_two_iff_integrable_sq haesm]
  have hsq : (fun t : ℝ ↦ rightContSign (affineMap (-1) 1 t) ^ 2) = fun _ : ℝ ↦ (1 : ℝ) :=
    _root_.funext fun t ↦ by
      rw [affineMap_neg_one_one, rightContSign_def]
      split_ifs <;> norm_num
  rw [hsq]
  exact integrable_measureT continuousOn_const

private lemma chebyshevCosCoeff_rightContSign_two_mul (j : ℕ) :
    chebyshevCosCoeff rightContSign (2 * j) = 0 := by
  rw [← intervalChebyshevCoeff_neg_one_one]
  exact intervalChebyshevCoeff_rightContSign_two_mul j

/-- Counterexample showing that continuity at the quadrature nodes cannot be omitted from the
Gauss–Chebyshev coefficient aliasing identity: there exists a function $f : \mathbb{R} \to
\mathbb{R}$ of bounded variation on $[-1, 1]$ that belongs to $L^1([-1, 1]) \cap L^2_\omega$, is
everywhere right-continuous, and has summable aliased pairs at $n = 1, k = 0$, yet satisfies
$c_{0, 1} - c_0 \ne \sum_{j=0}^\infty (-1)^{j+1} (c_{2(j+1)} + c_{2(j+1)})$. -/
theorem exists_bv_counterexample_ident_chebyshevApproxAccur :
    ∃ f : ℝ → ℝ,
      BoundedVariationOn f (Set.Icc (-1) 1) ∧
      IntegrableOn f (Set.Icc (-1) 1) volume ∧
      MeasureTheory.MemLp (fun t ↦ f (affineMap (-1) 1 t)) 2 measureT ∧
      (∀ t, ContinuousWithinAt f (Set.Ici t) t) ∧
      Summable (fun j : ℕ ↦
        |intervalChebyshevCoeff (-1) 1 f (2 * (j + 1) * 1 - 0) +
          intervalChebyshevCoeff (-1) 1 f (2 * (j + 1) * 1 + 0)|) ∧
      intervalGaussChebyshevCoeff (-1) 1 1 f 0 - intervalChebyshevCoeff (-1) 1 f 0 ≠
        ∑' j : ℕ, (-1 : ℝ) ^ (j + 1) *
          (intervalChebyshevCoeff (-1) 1 f (2 * (j + 1) * 1 - 0) +
            intervalChebyshevCoeff (-1) 1 f (2 * (j + 1) * 1 + 0)) := by
  refine ⟨rightContSign, boundedVariationOn_rightContSign, integrableOn_rightContSign,
    memLp_rightContSign_measureT, continuousWithinAt_rightContSign_Ici, ?_, ?_⟩
  · have hzero : (fun j : ℕ ↦
        |intervalChebyshevCoeff (-1) 1 rightContSign (2 * (j + 1) * 1 - 0) +
          intervalChebyshevCoeff (-1) 1 rightContSign (2 * (j + 1) * 1 + 0)|) =
        fun _ : ℕ ↦ (0 : ℝ) :=
      _root_.funext fun j ↦ by
        simp [chebyshevCosCoeff_rightContSign_two_mul (j + 1)]
    rw [hzero]
    exact summable_zero
  · have hc0 : intervalChebyshevCoeff (-1) 1 rightContSign 0 = 0 := by
      simpa using intervalChebyshevCoeff_rightContSign_two_mul 0
    have htsum : (∑' j : ℕ, (-1 : ℝ) ^ (j + 1) *
        (intervalChebyshevCoeff (-1) 1 rightContSign (2 * (j + 1) * 1 - 0) +
          intervalChebyshevCoeff (-1) 1 rightContSign (2 * (j + 1) * 1 + 0))) = 0 := by
      simp [chebyshevCosCoeff_rightContSign_two_mul]
    rw [intervalGaussChebyshevCoeff_rightContSign_one_zero, hc0, htsum]
    norm_num

/-- Counterexample showing that continuity at the quadrature nodes cannot be omitted from the
unweighted $L^1([a, b])$ partial-sum aliasing bound: there exists a function $f : \mathbb{R} \to
\mathbb{R}$ of bounded variation on $[-1, 1]$ that belongs to $L^1([-1, 1]) \cap L^2_\omega$, is
everywhere right-continuous, and has summable aliased coefficient blocks at $n = 1, d = 0$, yet
violates $\|C_0[f] - C_{0, 1}[f]\|_{L^1([-1, 1])} \le
(1 - (-1)) \sum_{j=0}^\infty \sum_{i = 2(j+1)}^{2(j+1)} |c_i|$. -/
theorem exists_l1_counterexample_estimate_chebyshevCoeff :
    ∃ f : ℝ → ℝ,
      BoundedVariationOn f (Set.Icc (-1) 1) ∧
      IntegrableOn f (Set.Icc (-1) 1) volume ∧
      MeasureTheory.MemLp (fun t ↦ f (affineMap (-1) 1 t)) 2 measureT ∧
      (∀ t, ContinuousWithinAt f (Set.Ici t) t) ∧
      Summable (fun j : ℕ ↦
        ∑ i ∈ Finset.Icc (2 * (j + 1) * 1 - 0) (2 * (j + 1) * 1 + 0),
          |intervalChebyshevCoeff (-1) 1 f i|) ∧
      ¬ ((MeasureTheory.eLpNorm
        (fun x ↦ chebyshevPartialSum (-1) 1 f 0 x - chebyshevApproxPartialSum (-1) 1 1 f 0 x) 1
        (MeasureTheory.volume.restrict (Set.Icc (-1) 1))).toReal ≤
        ((1 : ℝ) - (-1)) * ∑' j : ℕ,
          ∑ i ∈ Finset.Icc (2 * (j + 1) * 1 - 0) (2 * (j + 1) * 1 + 0),
            |intervalChebyshevCoeff (-1) 1 f i|) := by
  refine ⟨rightContSign, boundedVariationOn_rightContSign, integrableOn_rightContSign,
    memLp_rightContSign_measureT, continuousWithinAt_rightContSign_Ici, ?_, ?_⟩
  · have hzero : (fun j : ℕ ↦
        ∑ i ∈ Finset.Icc (2 * (j + 1) * 1 - 0) (2 * (j + 1) * 1 + 0),
          |intervalChebyshevCoeff (-1) 1 rightContSign i|) = fun _ : ℕ ↦ (0 : ℝ) :=
      _root_.funext fun j ↦ by
        simp [chebyshevCosCoeff_rightContSign_two_mul (j + 1)]
    rw [hzero]
    exact summable_zero
  · have hcont : Continuous
        (fun x ↦ chebyshevPartialSum (-1) 1 rightContSign 0 x -
          chebyshevApproxPartialSum (-1) 1 1 rightContSign 0 x) :=
      (continuous_chebyshevPartialSum (-1) 1 rightContSign 0).sub
        (continuous_chebyshevApproxPartialSum (-1) 1 1 rightContSign 0)
    have hint : IntegrableOn
        (fun x ↦ chebyshevPartialSum (-1) 1 rightContSign 0 x -
          chebyshevApproxPartialSum (-1) 1 1 rightContSign 0 x) (Set.Icc (-1) 1) volume :=
      hcont.continuousOn.integrableOn_Icc
    have hlhs : (MeasureTheory.eLpNorm
        (fun x ↦ chebyshevPartialSum (-1) 1 rightContSign 0 x -
          chebyshevApproxPartialSum (-1) 1 1 rightContSign 0 x) 1
        (MeasureTheory.volume.restrict (Set.Icc (-1) 1))).toReal = 2 := by
      rw [eLpNorm_one_eq_lintegral_eNorm hint.aestronglyMeasurable,
        ← integral_norm_eq_lintegral_eNorm hint.aestronglyMeasurable]
      simp_rw [Real.norm_eq_abs]
      rw [MeasureTheory.integral_Icc_eq_integral_Ioc,
        ← intervalIntegral.integral_of_le (by norm_num : (-1 : ℝ) ≤ 1)]
      exact integral_abs_chebyshevPartialSum_sub_approx_rightContSign
    have hrhs : (∑' j : ℕ,
        ∑ i ∈ Finset.Icc (2 * (j + 1) * 1 - 0) (2 * (j + 1) * 1 + 0),
          |intervalChebyshevCoeff (-1) 1 rightContSign i|) = 0 := by
      simp [chebyshevCosCoeff_rightContSign_two_mul]
    rw [hlhs, hrhs]
    norm_num

end Papers.arxiv_2404_18723

end
