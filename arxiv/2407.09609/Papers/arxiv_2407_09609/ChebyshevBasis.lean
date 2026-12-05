module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Juan José Rodríguez-Aldavero, Paula
   García-Molina, Luca Tagliacozzo, Juan José García-Ripoll, "Approximation and composition of
   functions in quantized tensor trains via orthogonal polynomial expansions", arXiv:2407.09609
   (v3), https://arxiv.org/abs/2407.09609v3, DOI: https://doi.org/10.1016/j.laa.2026.08.022.
   Original paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Analysis.OrthogonalPolynomials.ChebyshevBasis
public import PaperLib.Analysis.SpecialFunctions.ChebyshevIntegral
public import PaperLib.NumericalAnalysis.Approximation.BernsteinEllipse
public import PaperLib.NumericalAnalysis.Approximation.ChebyshevL2

/-!
# Orthogonal Polynomial Bases, Chebyshev Interpolation, and Clenshaw's Recurrence

This module formalizes Section III (`\label{sec:3_orthogonal}`: Section III.A
`\label{sec:3_orthogonal-theory}`, Section III.B `\label{sec:3-orthogonal-qtt}`, Algorithm 1
`\label{alg:clenshaw}`) and Appendix B of
`arXiv:2407.09609v3`:

1. **Continuous Chebyshev orthogonality, recurrence, projection, and rescaling**: continuous
   orthogonality against `measureT` and $\omega(x) = 1 / \sqrt{1 - x^2}$, leading coefficient
   $2^{k-1}$ for $k \ge 1$ (with elementary non-monicity check `not_monic_T_two`), three-term
   recurrence, continuous projection `chebyshevProjection`, and affine interval rescalings
   (`intervalAffineTo`, `intervalAffineFrom`, contrasted with `paperAffineMap`).
2. **Discrete Chebyshev--Gauss orthogonality and DCT interpolation**: discrete orthogonality at
   `chebyshevZeroNode n`, DCT coefficient operator `chebyshevGaussDCTCoeff` and interpolant
   `chebyshevGaussDCTInterpolant`, exact identity between `chebyshevGaussDCTInterpolant` and
   `chebyshevZeroProjector`, node-halving quadrature convention check
   (`paperHalvedFirstNodeCoeff_const_one_counterexample`), and multivariate tensor-product
   expansion `mvChebyshevSeries`.
3. **Chebyshev Clenshaw backward recurrence**: backward recurrence `clenshawY` and evaluation
   functional `clenshawEval` over any commutative ring $R$, exact identity
   `clenshawEval d c x = ∑ k ∈ Finset.range (d + 1), c k * (T R k).eval x`, and checks
   contrasting shifted initialization and loop-index conventions
   (`paperClenshawDroppedTopTerm_counterexample`, `alg1TypoStep_counterexample`).
4. **General three-term orthogonal polynomial Clenshaw recurrence**: general recurrence
   `threeTermPoly`, backward Clenshaw state
   `threeTermClenshawAux` / `threeTermClenshawY` and evaluation `threeTermClenshawEval`, exact
   identity
   `threeTermClenshawEval_eq_sum`, and specialization to Chebyshev polynomials
   (`threeTermPoly_chebyshev`, `threeTermClenshawEval_chebyshev`).

## Main declarations

* `Papers.arxiv_2407_09609.leadingCoeff_T_nat`, `Papers.arxiv_2407_09609.not_monic_T_two`,
  `Papers.arxiv_2407_09609.integral_eval_T_mul_eval_T_measureT`,
  `Papers.arxiv_2407_09609.integral_eval_T_mul_eval_T_div_sqrt`,
  `Papers.arxiv_2407_09609.eval_T_add_two_ring`,
  `Papers.arxiv_2407_09609.chebyshevProjCoeff`, `Papers.arxiv_2407_09609.chebyshevProjection`.
* `Papers.arxiv_2407_09609.paperAffineMap`, `Papers.arxiv_2407_09609.intervalAffineTo`,
  `Papers.arxiv_2407_09609.intervalAffineFrom`.
* `Papers.arxiv_2407_09609.sum_eval_T_mul_eval_T_chebyshevZeroNode`,
  `Papers.arxiv_2407_09609.chebyshevGaussDCTCoeff`,
  `Papers.arxiv_2407_09609.chebyshevGaussDCTInterpolant`,
  `Papers.arxiv_2407_09609.chebyshevGaussDCTInterpolant_eq_chebyshevZeroProjector`,
  `Papers.arxiv_2407_09609.paperHalvedFirstNodeCoeff_const_one_counterexample`,
  `Papers.arxiv_2407_09609.mvChebyshevSeries`, `Papers.arxiv_2407_09609.card_mvChebyshevIndex`.
* `Papers.arxiv_2407_09609.clenshawY`, `Papers.arxiv_2407_09609.clenshawEval`,
  `Papers.arxiv_2407_09609.clenshawEval_eq_sum_eval_T`,
  `Papers.arxiv_2407_09609.paperClenshawDroppedTopTerm_counterexample`,
  `Papers.arxiv_2407_09609.alg1TypoStep_counterexample`.
* `Papers.arxiv_2407_09609.threeTermPoly`, `Papers.arxiv_2407_09609.threeTermPoly_chebyshev`,
  `Papers.arxiv_2407_09609.threeTermClenshawAux`,
  `Papers.arxiv_2407_09609.threeTermClenshawY`,
  `Papers.arxiv_2407_09609.threeTermClenshawY_gt`,
  `Papers.arxiv_2407_09609.threeTermClenshawY_rec`,
  `Papers.arxiv_2407_09609.threeTermClenshawY_self`,
  `Papers.arxiv_2407_09609.threeTermClenshawEval`,
  `Papers.arxiv_2407_09609.threeTermClenshawEval_eq_sum`,
  `Papers.arxiv_2407_09609.threeTermClenshawEval_chebyshev`.

## Source correspondence

Corresponds to `main.tex` (`arXiv:2407.09609v3`):
* Section III and Section III.A:
  `\label{eq:truncated_expansion}` and the Chebyshev basis instantiation (continuous and
  discrete orthogonality, projection, DCT interpolation, and convention checks):
  `leadingCoeff_T_nat`, `not_monic_T_two`, `integral_eval_T_mul_eval_T_measureT`,
  `integral_eval_T_mul_eval_T_div_sqrt`, `eval_T_add_two_ring`, `chebyshevProjCoeff`,
  `chebyshevProjection`, `sum_eval_T_mul_eval_T_chebyshevZeroNode`, `chebyshevGaussDCTCoeff`,
  `chebyshevGaussDCTInterpolant`, `chebyshevGaussDCTInterpolant_eq_chebyshevZeroProjector`,
  `paperHalvedFirstNodeCoeff`, `paperHalvedFirstNodeCoeff_const_one_counterexample`.
* `\label{eq:polynomial_multivariate}` (Chebyshev specialization): `mvChebyshevSeries`,
  `card_mvChebyshevIndex`.
* `\label{eq:polynomial_recurrence}`: `threeTermPoly`, `threeTermPoly_chebyshev`,
  `eval_T_add_two_ring`.
* Section III.B, `\label{eq:affine}`: `intervalAffineTo`,
  `intervalAffineFrom`, contrasted with auxiliary `paperAffineMap`.
* Section III.B Algorithm 1 and Appendix B: `threeTermClenshawAux`, `threeTermClenshawY`,
  `threeTermClenshawY_gt`, `threeTermClenshawY_rec`, `threeTermClenshawY_self`,
  `threeTermClenshawEval`, `threeTermClenshawEval_eq_sum`, `threeTermClenshawEval_chebyshev`,
  and Chebyshev specializations `clenshawAux`, `clenshawY`, `clenshawEval`,
  `clenshawEval_eq_sum_eval_T` (contrasted with `paperClenshawEval`,
  `paperClenshawDroppedTopTerm_counterexample`, `alg1TypoEval`, `alg1TypoStep_counterexample`).
-/

public section

namespace Papers.arxiv_2407_09609

open Filter MeasureTheory Set Topology Polynomial Polynomial.Chebyshev
open scoped Polynomial Real ENNReal

/-! ### 1. Continuous orthogonality, leading coefficient, recurrence, projection, and rescaling -/

section ContinuousBasis

/-- For $k \ge 1$, the first-kind Chebyshev polynomial $T_k \in \mathbb{R}[X]$ has leading
coefficient $2^{k - 1}$. -/
theorem leadingCoeff_T_nat {k : ℕ} (hk : 1 ≤ k) :
    (T ℝ k).leadingCoeff = (2 : ℝ) ^ ((k : ℤ) - 1) := by
  rw [Polynomial.Chebyshev.leadingCoeff_T ℝ (k : ℤ), Int.natAbs_natCast,
    ← zpow_natCast, Nat.cast_sub hk, Nat.cast_one]

/-- Elementary non-monicity check for $T_2(x) = 2x^2 - 1$, which has leading coefficient
$2 \ne 1$. -/
theorem not_monic_T_two : ¬ (T ℝ 2).Monic := by
  rw [Polynomial.Monic, Polynomial.Chebyshev.leadingCoeff_T ℝ 2]
  norm_num

/-- Continuous orthogonality of first-kind Chebyshev polynomials with respect to `measureT`. -/
theorem integral_eval_T_mul_eval_T_measureT (k l : ℕ) :
    ∫ x, (T ℝ k).eval x * (T ℝ l).eval x ∂Polynomial.Chebyshev.measureT =
      if k = l then (Real.pi / 2) * (1 + if k = 0 then 1 else 0) else 0 := by
  by_cases hkl : k = l
  · subst hkl
    by_cases hk0 : k = 0
    · subst hk0
      simp only [Nat.cast_zero, ↓reduceIte, integral_eval_T_real_mul_self_measureT_zero]
      ring
    · simp only [hk0, ↓reduceIte, add_zero, mul_one]
      exact integral_T_real_mul_self_measureT_of_ne_zero hk0
  · simp only [hkl, ↓reduceIte]
    exact integral_eval_T_real_mul_eval_T_real_measureT_of_ne hkl

/-- Continuous orthogonality of first-kind Chebyshev polynomials on $[-1, 1]$ with weight
$\omega(x) = 1 / \sqrt{1 - x^2}$. -/
theorem integral_eval_T_mul_eval_T_div_sqrt (k l : ℕ) :
    ∫ x in (-1 : ℝ)..1, ((T ℝ k).eval x * (T ℝ l).eval x) / Real.sqrt (1 - x ^ 2) =
      if k = l then (Real.pi / 2) * (1 + if k = 0 then 1 else 0) else 0 := by
  have hfun :
      (fun x : ℝ ↦ ((T ℝ k).eval x * (T ℝ l).eval x) / Real.sqrt (1 - x ^ 2)) =
        fun x : ℝ ↦ ((T ℝ k).eval x * (T ℝ l).eval x) * Real.sqrt (1 - x ^ 2)⁻¹ := by
    ext x; rw [div_eq_mul_inv, Real.sqrt_inv]
  rw [hfun, ← integral_measureT, integral_eval_T_mul_eval_T_measureT]

/-- Pointwise three-term recurrence $T_{k+2}(x) = 2x T_{k+1}(x) - T_k(x)$ over any `CommRing`. -/
theorem eval_T_add_two_ring {R : Type*} [CommRing R] (k : ℕ) (x : R) :
    (T R (k + 2 : ℕ)).eval x = 2 * x * (T R (k + 1 : ℕ)).eval x - (T R (k : ℕ)).eval x := by
  have h := congr_arg (Polynomial.eval x) (T_add_two R (k : ℤ))
  have hcast2 : ((k : ℤ) + 2) = ((k + 2 : ℕ) : ℤ) := by push_cast; rfl
  have hcast1 : ((k : ℤ) + 1) = ((k + 1 : ℕ) : ℤ) := by push_cast; rfl
  rw [hcast2, hcast1] at h
  simp only [Polynomial.eval_sub, Polynomial.eval_mul, Polynomial.eval_X,
    Polynomial.eval_ofNat] at h
  exact h

/-- Real specialization of `eval_T_add_two_ring`. -/
theorem eval_T_add_two_nat (k : ℕ) (x : ℝ) :
    (T ℝ (k + 2 : ℕ)).eval x = 2 * x * (T ℝ (k + 1 : ℕ)).eval x - (T ℝ (k : ℕ)).eval x :=
  eval_T_add_two_ring k x

/-- Continuous Chebyshev projection coefficient
$a_k = \frac{2 - \delta_{k,0}}{\pi} \int_{-1}^1 \frac{f(x) T_k(x)}{\sqrt{1 - x^2}}\,\mathrm{d}x$. -/
noncomputable def chebyshevProjCoeff (f : ℝ → ℝ) (k : ℕ) : ℝ :=
  ((2 - if k = 0 then (1 : ℝ) else 0) / Real.pi) *
    ∫ x in (-1 : ℝ)..1, (f x * (T ℝ k).eval x) / Real.sqrt (1 - x ^ 2)

theorem chebyshevProjCoeff_def (f : ℝ → ℝ) (k : ℕ) :
    chebyshevProjCoeff f k =
      ((2 - if k = 0 then (1 : ℝ) else 0) / Real.pi) *
        ∫ x in (-1 : ℝ)..1, (f x * (T ℝ k).eval x) / Real.sqrt (1 - x ^ 2) := by rfl

/-- Order-$d$ Chebyshev partial-sum projection $f_d(x) = \sum_{k=0}^d a_k T_k(x)$. -/
noncomputable def chebyshevProjection (f : ℝ → ℝ) (d : ℕ) (x : ℝ) : ℝ :=
  ∑ k ∈ Finset.range (d + 1), chebyshevProjCoeff f k * (T ℝ k).eval x

theorem chebyshevProjection_def (f : ℝ → ℝ) (d : ℕ) (x : ℝ) :
    chebyshevProjection f d x =
      ∑ k ∈ Finset.range (d + 1), chebyshevProjCoeff f k * (T ℝ k).eval x := by rfl

/-- Orthogonality extraction of `chebyshevProjCoeff` from a finite Chebyshev expansion. -/
theorem chebyshevProjCoeff_chebyshevSum (d : ℕ) (a : ℕ → ℝ) (k : ℕ) :
    chebyshevProjCoeff (fun x ↦ ∑ m ∈ Finset.range (d + 1), a m * (T ℝ m).eval x) k =
      if k ≤ d then a k else 0 := by
  let c : ℕ → ℝ := fun m ↦ if m = 0 then 2 * a 0 else a m
  have hsum : ∀ x ∈ Set.Ioo (-1 : ℝ) 1,
      (∑ m ∈ Finset.range (d + 1), a m * (T ℝ m).eval x) =
        c 0 / 2 + ∑ m ∈ Finset.Icc 1 d, c m * (T ℝ m).eval x := fun x _ ↦ by
    rw [Finset.sum_range_eq_add_Ico _ (Nat.succ_pos d)]
    have hIco : Finset.Ico 1 (d + 1) = Finset.Icc 1 d := rfl
    rw [hIco]
    simp only [Nat.cast_zero, T_zero, Polynomial.eval_one, mul_one, c, ↓reduceIte]
    congr 1
    · ring
    · refine Finset.sum_congr rfl fun m hm ↦ ?_
      have hm0 : m ≠ 0 := by have := (Finset.mem_Icc.mp hm).1; omega
      simp [hm0]
  have hint := integral_eval_T_div_sqrt_mul_chebyshevSum (N := d) (c := c) hsum k
  have hcongr :
      (∫ x in (-1 : ℝ)..1,
          ((∑ m ∈ Finset.range (d + 1), a m * (T ℝ m).eval x) * (T ℝ k).eval x) /
            Real.sqrt (1 - x ^ 2)) =
        ∫ x in (-1 : ℝ)..1,
          (T ℝ k).eval x / Real.sqrt (1 - x ^ 2) *
            (∑ m ∈ Finset.range (d + 1), a m * (T ℝ m).eval x) :=
    intervalIntegral.integral_congr fun _ _ ↦ by ring
  rw [chebyshevProjCoeff_def, hcongr]
  by_cases hk0 : k = 0
  · subst hk0
    have h0 :
        ((2 - if (0 : ℕ) = 0 then (1 : ℝ) else 0) / Real.pi) *
            ∫ x in (-1 : ℝ)..1,
              (T ℝ (0 : ℕ)).eval x / Real.sqrt (1 - x ^ 2) *
                (∑ m ∈ Finset.range (d + 1), a m * (T ℝ m).eval x) =
          (1 / 2 : ℝ) *
            ((2 / Real.pi) *
              ∫ x in (-1 : ℝ)..1,
                (T ℝ (0 : ℕ)).eval x / Real.sqrt (1 - x ^ 2) *
                  (∑ m ∈ Finset.range (d + 1), a m * (T ℝ m).eval x)) := by
      simp only [↓reduceIte]; ring
    rw [h0, hint]; simp only [Nat.zero_le, ↓reduceIte, c]; ring
  · simp only [hk0, ↓reduceIte, sub_zero]; rw [hint]
    split_ifs with hkd
    · simp [c, hk0]
    · rfl

/-- Exact recovery of finite Chebyshev sums of degree at most $d$ by `chebyshevProjection`. -/
@[simp]
theorem chebyshevProjection_chebyshevSum (d : ℕ) (a : ℕ → ℝ) (x : ℝ) :
    chebyshevProjection (fun y ↦ ∑ m ∈ Finset.range (d + 1), a m * (T ℝ m).eval y) d x =
      ∑ k ∈ Finset.range (d + 1), a k * (T ℝ k).eval x := by
  rw [chebyshevProjection_def]
  refine Finset.sum_congr rfl fun k hk ↦ ?_
  have hkd : k ≤ d := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
  rw [chebyshevProjCoeff_chebyshevSum, ite_eq_left_iff.mpr fun h ↦ absurd hkd h]

/-- Auxiliary orientation-reversing affine map $u = \frac{a - b}{2} x + \frac{a + b}{2}$,
contrasted with `intervalAffineTo` and `intervalAffineFrom` (`\label{eq:affine}` in `v3`). -/
noncomputable def paperAffineMap (a b x : ℝ) : ℝ :=
  ((a - b) / 2) * x + (a + b) / 2

theorem paperAffineMap_def (a b x : ℝ) :
    paperAffineMap a b x = ((a - b) / 2) * x + (a + b) / 2 := by rfl

@[simp, grind =]
theorem paperAffineMap_neg_one (a b : ℝ) : paperAffineMap a b (-1) = b := by
  rw [paperAffineMap_def]; ring

@[simp, grind =]
theorem paperAffineMap_one (a b : ℝ) : paperAffineMap a b 1 = a := by
  rw [paperAffineMap_def]; ring

/-- For $a < b$, `paperAffineMap a b x` lies in $[a, b]$ if and only if $x \in [-1, 1]$. -/
theorem paperAffineMap_mem_Icc_iff {a b x : ℝ} (hab : a < b) :
    paperAffineMap a b x ∈ Set.Icc a b ↔ x ∈ Set.Icc (-1 : ℝ) 1 := by
  rw [paperAffineMap_def, Set.mem_Icc, Set.mem_Icc]
  constructor <;> (rintro ⟨h1, h2⟩; constructor <;> nlinarith)

/-- Orientation-preserving affine map $u = \frac{b - a}{2} x + \frac{a + b}{2}$ from $[-1, 1]$
onto $[a, b]$ (`\label{eq:affine}` in `v3`, mapping $[-1, 1] \to [a, b]$). -/
noncomputable def intervalAffineTo (a b x : ℝ) : ℝ :=
  ((b - a) / 2) * x + (a + b) / 2

theorem intervalAffineTo_def (a b x : ℝ) :
    intervalAffineTo a b x = ((b - a) / 2) * x + (a + b) / 2 := by rfl

@[simp, grind =]
theorem intervalAffineTo_neg_one (a b : ℝ) : intervalAffineTo a b (-1) = a := by
  rw [intervalAffineTo_def]; ring

@[simp, grind =]
theorem intervalAffineTo_one (a b : ℝ) : intervalAffineTo a b 1 = b := by
  rw [intervalAffineTo_def]; ring

/-- Inverse affine map $x = \frac{2u - (a + b)}{b - a}$ from $[a, b]$ onto $[-1, 1]$
(`\label{eq:affine}` in `v3`, mapping $[a, b] \to [-1, 1]$). -/
noncomputable def intervalAffineFrom (a b u : ℝ) : ℝ :=
  (2 * u - (a + b)) / (b - a)

theorem intervalAffineFrom_def (a b u : ℝ) :
    intervalAffineFrom a b u = (2 * u - (a + b)) / (b - a) := by rfl

@[simp, grind =]
theorem intervalAffineFrom_intervalAffineTo {a b : ℝ} (hab : a ≠ b) (x : ℝ) :
    intervalAffineFrom a b (intervalAffineTo a b x) = x := by
  have hba : b - a ≠ 0 := sub_ne_zero.mpr hab.symm
  rw [intervalAffineFrom_def, intervalAffineTo_def]; field_simp [hba]; ring

@[simp, grind =]
theorem intervalAffineTo_intervalAffineFrom {a b : ℝ} (hab : a ≠ b) (u : ℝ) :
    intervalAffineTo a b (intervalAffineFrom a b u) = u := by
  have hba : b - a ≠ 0 := sub_ne_zero.mpr hab.symm
  rw [intervalAffineTo_def, intervalAffineFrom_def]; field_simp [hba]; ring

theorem intervalAffineTo_mem_Icc_iff {a b x : ℝ} (hab : a < b) :
    intervalAffineTo a b x ∈ Set.Icc a b ↔ x ∈ Set.Icc (-1 : ℝ) 1 := by
  rw [intervalAffineTo_def, Set.mem_Icc, Set.mem_Icc]
  constructor <;> (rintro ⟨h1, h2⟩; constructor <;> nlinarith)

theorem intervalAffineFrom_mem_Icc_iff {a b u : ℝ} (hab : a < b) :
    intervalAffineFrom a b u ∈ Set.Icc (-1 : ℝ) 1 ↔ u ∈ Set.Icc a b := by
  rw [← intervalAffineTo_mem_Icc_iff hab, intervalAffineTo_intervalAffineFrom hab.ne]

end ContinuousBasis

/-! ### 2. Discrete Chebyshev--Gauss orthogonality, DCT interpolant, and multivariate series -/

section DiscreteOrthogonality

/-- Discrete orthogonality of $T_k$ and $T_l$ ($k, l \le n$) at the $(n + 1)$ Chebyshev--Gauss
zero nodes `chebyshevZeroNode n`. -/
theorem sum_eval_T_mul_eval_T_chebyshevZeroNode (n : ℕ) {k l : ℕ} (hk : k ≤ n) (hl : l ≤ n) :
    ∑ i : Fin (n + 1),
        (T ℝ k).eval (chebyshevZeroNode n i) * (T ℝ l).eval (chebyshevZeroNode n i) =
      if k = l then (if k = 0 then (n + 1 : ℝ) else (n + 1 : ℝ) / 2) else 0 := by
  have hprod :
      (∑ i : Fin (n + 1),
          (T ℝ k).eval (chebyshevZeroNode n i) * (T ℝ l).eval (chebyshevZeroNode n i)) =
        (1 / 2 : ℝ) *
          ((∑ i : Fin (n + 1), (T ℝ ((k + l : ℕ) : ℤ)).eval (chebyshevZeroNode n i)) +
            ∑ i : Fin (n + 1),
              (T ℝ (Int.natAbs ((k : ℤ) - l))).eval (chebyshevZeroNode n i)) := by
    simp_rw [eval_T_mul_eval_T_nat_real, ← Int.natCast_add]
    rw [← Finset.mul_sum, Finset.sum_add_distrib]
  rw [hprod, sum_eval_T_chebyshevZeroNode n (by omega), sum_eval_T_chebyshevZeroNode n (by omega)]
  by_cases hkl : k = l
  · subst hkl
    simp only [sub_self, Int.natAbs_zero, ↓reduceIte]
    by_cases hk0 : k = 0
    · subst hk0; simp only [add_zero, ↓reduceIte]; ring
    · have h2k : k + k ≠ 0 := by omega
      simp only [h2k, hk0, ↓reduceIte]; ring
  · have hadd_ne : k + l ≠ 0 := by omega
    have hsub_ne : Int.natAbs ((k : ℤ) - l) ≠ 0 := by omega
    simp only [hkl, hadd_ne, hsub_ne, ↓reduceIte]; ring

/-- DCT Chebyshev--Gauss interpolation coefficient
$c_k = \frac{2 - \delta_{k,0}}{n + 1} \sum_{i=0}^n f(r_i) T_k(r_i)$. -/
noncomputable def chebyshevGaussDCTCoeff (n : ℕ) (f : ℝ → ℝ) (k : ℕ) : ℝ :=
  ((if k = 0 then (1 : ℝ) else 2) / (n + 1 : ℝ)) *
    ∑ i : Fin (n + 1), f (chebyshevZeroNode n i) * (T ℝ k).eval (chebyshevZeroNode n i)

theorem chebyshevGaussDCTCoeff_def (n : ℕ) (f : ℝ → ℝ) (k : ℕ) :
    chebyshevGaussDCTCoeff n f k =
      ((if k = 0 then (1 : ℝ) else 2) / (n + 1 : ℝ)) *
        ∑ i : Fin (n + 1), f (chebyshevZeroNode n i) * (T ℝ k).eval (chebyshevZeroNode n i) := by
  rfl

/-- Degree-$n$ Chebyshev--Gauss DCT interpolant $p_n(x) = \sum_{k=0}^n c_k T_k(x)$. -/
noncomputable def chebyshevGaussDCTInterpolant (n : ℕ) (f : ℝ → ℝ) (x : ℝ) : ℝ :=
  ∑ k ∈ Finset.range (n + 1), chebyshevGaussDCTCoeff n f k * (T ℝ k).eval x

theorem chebyshevGaussDCTInterpolant_def (n : ℕ) (f : ℝ → ℝ) (x : ℝ) :
    chebyshevGaussDCTInterpolant n f x =
      ∑ k ∈ Finset.range (n + 1), chebyshevGaussDCTCoeff n f k * (T ℝ k).eval x := by rfl

/-- Exact DCT coefficient extraction from any degree-$\le n$ Chebyshev sum. -/
@[simp]
theorem chebyshevGaussDCTCoeff_chebyshevSum (n : ℕ) (c : ℕ → ℝ) {k : ℕ} (hk : k ≤ n) :
    chebyshevGaussDCTCoeff n (fun x ↦ ∑ m ∈ Finset.range (n + 1), c m * (T ℝ m).eval x) k =
      c k := by
  rw [chebyshevGaussDCTCoeff_def]
  have hswap :
      (∑ i : Fin (n + 1),
          (∑ m ∈ Finset.range (n + 1), c m * (T ℝ m).eval (chebyshevZeroNode n i)) *
            (T ℝ k).eval (chebyshevZeroNode n i)) =
        ∑ m ∈ Finset.range (n + 1),
          c m * ∑ i : Fin (n + 1),
            (T ℝ m).eval (chebyshevZeroNode n i) * (T ℝ k).eval (chebyshevZeroNode n i) := by
    simp_rw [Finset.sum_mul]; rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun m _ ↦ ?_
    rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun _ _ ↦ by ring
  rw [hswap]
  have hterm :
      ∀ m ∈ Finset.range (n + 1),
        c m * (∑ i : Fin (n + 1),
            (T ℝ m).eval (chebyshevZeroNode n i) * (T ℝ k).eval (chebyshevZeroNode n i)) =
          if m = k then c k * (if k = 0 then (n + 1 : ℝ) else (n + 1 : ℝ) / 2) else 0 := by
    intro m hm
    rw [sum_eval_T_mul_eval_T_chebyshevZeroNode n
      (Nat.lt_succ_iff.mp (Finset.mem_range.mp hm)) hk]
    by_cases hmk : m = k
    · subst hmk; simp
    · simp [hmk]
  rw [Finset.sum_congr rfl hterm, Finset.sum_ite_eq',
    ite_eq_left_iff.mpr fun h ↦ absurd (Finset.mem_range.mpr (Nat.lt_succ_of_le hk)) h]
  have hn_ne : (n + 1 : ℝ) ≠ 0 := by positivity
  by_cases hk0 : k = 0 <;> (simp only [hk0, ↓reduceIte]; field_simp [hn_ne])

/-- Exact polynomial reproduction by `chebyshevGaussDCTInterpolant`. -/
@[simp]
theorem chebyshevGaussDCTInterpolant_chebyshevSum (n : ℕ) (c : ℕ → ℝ) (x : ℝ) :
    chebyshevGaussDCTInterpolant n
        (fun y ↦ ∑ m ∈ Finset.range (n + 1), c m * (T ℝ m).eval y) x =
      ∑ k ∈ Finset.range (n + 1), c k * (T ℝ k).eval x := by
  rw [chebyshevGaussDCTInterpolant_def]
  refine Finset.sum_congr rfl fun k hk ↦ ?_
  rw [chebyshevGaussDCTCoeff_chebyshevSum n c (Nat.lt_succ_iff.mp (Finset.mem_range.mp hk))]

/-- On $[-1, 1]$, the DCT interpolant `chebyshevGaussDCTInterpolant n f` coincides with the
nodal Lagrange interpolant `chebyshevZeroProjector n`. -/
theorem chebyshevGaussDCTInterpolant_eq_chebyshevZeroProjector (n : ℕ) (f : ℝ → ℝ)
    (hf : ContinuousOn f (Set.Icc (-1) 1)) (x : Set.Icc (-1 : ℝ) 1) :
    chebyshevGaussDCTInterpolant n f x.1 =
      chebyshevZeroProjector n
        ⟨fun y ↦ f y.1, hf.comp_continuous continuous_subtype_val fun y ↦ y.2⟩ x := by
  let hab : (-1 : ℝ) < 1 := by norm_num
  let Q : ℝ[X] := affineChebyshevInterpolant (-1) 1 hab n (fun j ↦ f (chebyshevZeroNode n j))
  have hQ_deg : Q ∈ Polynomial.degreeLE ℝ n :=
    Polynomial.mem_degreeLE.mpr
      (Polynomial.degree_le_of_natDegree_le (natDegree_affineChebyshevInterpolant_le _ _ hab n _))
  have hnode_eq : ∀ j : Fin (n + 1), affineChebyshevZeroNode (-1) 1 n j = chebyshevZeroNode n j :=
    fun j ↦ by rw [affineChebyshevZeroNode_def]; ring
  have hQ_eval : ∀ j : Fin (n + 1), Q.eval (chebyshevZeroNode n j) = f (chebyshevZeroNode n j) :=
    fun j ↦ by
      have hj := eval_affineChebyshevZeroNode (-1) 1 hab n (fun i ↦ f (chebyshevZeroNode n i)) j
      rwa [hnode_eq j] at hj
  have hcoeff : ∀ k : ℕ, chebyshevGaussDCTCoeff n f k = chebyshevGaussDCTCoeff n Q.eval k := by
    intro k
    rw [chebyshevGaussDCTCoeff_def, chebyshevGaussDCTCoeff_def]
    congr 1
    exact Finset.sum_congr rfl fun j _ ↦ by rw [hQ_eval j]
  have hDCT_Q : chebyshevGaussDCTInterpolant n f x.1 = chebyshevGaussDCTInterpolant n Q.eval x.1 :=
    Finset.sum_congr rfl fun k _ ↦ by rw [hcoeff k]
  let c : ℕ → ℝ := fun m ↦ if hm : m < n + 1 then chebyshevReprCoeff n Q hQ_deg ⟨m, hm⟩ else 0
  have hQ_sum : ∀ y : ℝ, Q.eval y = ∑ m ∈ Finset.range (n + 1), c m * (T ℝ m).eval y := fun y ↦ by
    have hrepr := congr_arg (fun p : Polynomial.degreeLE ℝ n ↦ Polynomial.evalRingHom y (p : ℝ[X]))
      ((chebyshevBasisDegreeLE ℝ n).sum_repr ⟨Q, hQ_deg⟩).symm
    rw [Submodule.coe_sum, map_sum] at hrepr
    simp only [Polynomial.coe_evalRingHom, SetLike.val_smul, coe_chebyshevBasisDegreeLE_apply,
      Polynomial.eval_smul, smul_eq_mul] at hrepr
    rw [hrepr, ← Fin.sum_univ_eq_sum_range]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    simp only [c, i.2, ↓reduceDIte, chebyshevReprCoeff_def]
  rw [hDCT_Q, show Q.eval = fun y ↦ ∑ m ∈ Finset.range (n + 1), c m * (T ℝ m).eval y from
      funext hQ_sum, chebyshevGaussDCTInterpolant_chebyshevSum, ← hQ_sum x.1]
  let f_cont : C(Set.Icc (-1 : ℝ) 1, ℝ) :=
    ⟨fun y ↦ f y.1, hf.comp_continuous continuous_subtype_val fun y ↦ y.2⟩
  have hproj_Q : chebyshevZeroProjector n (Q.toContinuousMapOn (Set.Icc (-1) 1)) =
      Q.toContinuousMapOn (Set.Icc (-1) 1) :=
    chebyshevZeroProjector_toContinuousMapOn n hQ_deg
  have hproj_eq : chebyshevZeroProjector n f_cont =
      chebyshevZeroProjector n (Q.toContinuousMapOn (Set.Icc (-1) 1)) := by
    rw [chebyshevZeroProjector_def]
    ext z
    simp only [Lagrange.nodalProjector_apply]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    simp [f_cont, hQ_eval j]
  rw [hproj_eq, hproj_Q]
  rfl

/-- Auxiliary quadrature-convention formula that halves the $i = 0$ node weight in the
Chebyshev--Gauss DCT sum, contrasted with halving the $k = 0$ mode (`chebyshevGaussDCTCoeff`). -/
noncomputable def paperHalvedFirstNodeCoeff (n : ℕ) (f : ℝ → ℝ) (k : ℕ) : ℝ :=
  (2 / (n + 1 : ℝ)) *
    ∑ i : Fin (n + 1),
      (if i.1 = 0 then (1 / 2 : ℝ) else 1) *
        f (chebyshevZeroNode n i) * (T ℝ k).eval (chebyshevZeroNode n i)

theorem paperHalvedFirstNodeCoeff_def (n : ℕ) (f : ℝ → ℝ) (k : ℕ) :
    paperHalvedFirstNodeCoeff n f k =
      (2 / (n + 1 : ℝ)) *
        ∑ i : Fin (n + 1),
          (if i.1 = 0 then (1 / 2 : ℝ) else 1) *
            f (chebyshevZeroNode n i) * (T ℝ k).eval (chebyshevZeroNode n i) := by rfl

/-- Quadrature-convention check showing halving the $i = 0$ node fails on $f(x) = 1$ with
$n = 1$ (yielding $c_0 = 3 / 2 \ne 1$ and nodal value $7 / 4 \ne 1$), whereas halving the
$k = 0$ mode (`chebyshevGaussDCTCoeff`) is exact. -/
theorem paperHalvedFirstNodeCoeff_const_one_counterexample :
    paperHalvedFirstNodeCoeff 1 (fun _ ↦ 1) 0 = 3 / 2 ∧
      paperHalvedFirstNodeCoeff 1 (fun _ ↦ 1) 0 ≠ 1 ∧
      (∑ k ∈ Finset.range 2,
          paperHalvedFirstNodeCoeff 1 (fun _ ↦ 1) k * (T ℝ k).eval (chebyshevZeroNode 1 1)) =
        7 / 4 ∧
      (∑ k ∈ Finset.range 2,
          paperHalvedFirstNodeCoeff 1 (fun _ ↦ 1) k * (T ℝ k).eval (chebyshevZeroNode 1 1)) ≠
        1 ∧
      chebyshevGaussDCTCoeff 1 (fun _ ↦ 1) 0 = 1 := by
  have h0 : paperHalvedFirstNodeCoeff 1 (fun _ ↦ 1) 0 = 3 / 2 := by
    rw [paperHalvedFirstNodeCoeff_def, Fin.sum_univ_two]
    simp only [Fin.val_zero, ↓reduceIte, mul_one, Nat.cast_zero, T_zero, Polynomial.eval_one,
      Fin.val_one, one_ne_zero, Nat.cast_one]; norm_num
  have hc0 : chebyshevGaussDCTCoeff 1 (fun _ ↦ 1) 0 = 1 := by
    rw [chebyshevGaussDCTCoeff_def, Fin.sum_univ_two]
    simp only [↓reduceIte, Nat.cast_one, Nat.cast_zero, T_zero, Polynomial.eval_one, mul_one]
    norm_num
  have hr0 : chebyshevZeroNode 1 0 = Real.sqrt 2 / 2 := by
    rw [chebyshevZeroNode_def]
    simp only [Fin.val_zero, Nat.cast_zero, mul_zero, zero_add, one_mul, Nat.cast_one]
    rw [show Real.pi / (2 * ((1 : ℝ) + 1)) = Real.pi / 4 by ring, Real.cos_pi_div_four]
  have hr1 : chebyshevZeroNode 1 1 = -(Real.sqrt 2 / 2) := by
    rw [chebyshevZeroNode_def]; simp only [Fin.val_one, Nat.cast_one]
    rw [show ((2 * (1 : ℝ) + 1) * Real.pi) / (2 * (1 + 1)) = Real.pi - Real.pi / 4 by ring,
      Real.cos_pi_sub, Real.cos_pi_div_four]
  have h1 : paperHalvedFirstNodeCoeff 1 (fun _ ↦ 1) 1 = -(Real.sqrt 2 / 4) := by
    rw [paperHalvedFirstNodeCoeff_def, Fin.sum_univ_two]
    simp only [Fin.val_zero, ↓reduceIte, mul_one, Nat.cast_one, T_one, Polynomial.eval_X,
      Fin.val_one, one_ne_zero, hr0, hr1]; ring
  have heval :
      (∑ k ∈ Finset.range 2,
          paperHalvedFirstNodeCoeff 1 (fun _ ↦ 1) k * (T ℝ k).eval (chebyshevZeroNode 1 1)) =
        7 / 4 := by
    rw [Finset.sum_range_succ, Finset.sum_range_one]
    simp only [Nat.cast_zero, T_zero, Polynomial.eval_one, mul_one, Nat.cast_one, T_one,
      Polynomial.eval_X, h0, h1, hr1]
    nlinarith [Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)]
  exact ⟨h0, by linarith, heval, by linarith, hc0⟩

/-- Multivariate tensor-product Chebyshev expansion of coordinatewise order $d$ in $m$ variables
(Chebyshev specialization of `\label{eq:polynomial_multivariate}` in `v3`). -/
noncomputable def mvChebyshevSeries {m : ℕ} (d : ℕ) (c : (Fin m → Fin (d + 1)) → ℝ)
    (x : Fin m → ℝ) : ℝ :=
  ∑ k : Fin m → Fin (d + 1), c k * ∏ j : Fin m, (T ℝ (k j : ℕ)).eval (x j)

theorem mvChebyshevSeries_def {m : ℕ} (d : ℕ) (c : (Fin m → Fin (d + 1)) → ℝ) (x : Fin m → ℝ) :
    mvChebyshevSeries d c x =
      ∑ k : Fin m → Fin (d + 1), c k * ∏ j : Fin m, (T ℝ (k j : ℕ)).eval (x j) := by rfl

/-- The coefficient tensor of `mvChebyshevSeries` has $(d + 1)^m$ entries. -/
theorem card_mvChebyshevIndex (m d : ℕ) :
    Fintype.card (Fin m → Fin (d + 1)) = (d + 1) ^ m := by simp

end DiscreteOrthogonality

/-! ### 3. Clenshaw's backward recurrence for Chebyshev polynomials and convention checks -/

section ClenshawRecurrence

/-- Descending state pair $(y_{d + 1 - m}, y_{d + 2 - m})$ for Clenshaw's backward recurrence. -/
def clenshawAux {R : Type*} [CommRing R] (d : ℕ) (c : ℕ → R) (x : R) : ℕ → R × R
  | 0 => (0, 0)
  | m + 1 =>
    let p := clenshawAux d c x m
    (c (d - m) - p.2 + 2 * x * p.1, p.1)

@[simp, grind =]
theorem clenshawAux_snd {R : Type*} [CommRing R] (d : ℕ) (c : ℕ → R) (x : R) (m : ℕ) :
    (clenshawAux d c x m).2 = (clenshawAux d c x (m - 1)).1 := by cases m <;> rfl

/-- Intermediate quantity $y_k$ of Clenshaw's backward recurrence ($y_k = 0$ for $k > d$, and
$y_k = c_k - y_{k+2} + 2 x y_{k+1}$ for $0 \le k \le d$). -/
def clenshawY {R : Type*} [CommRing R] (d : ℕ) (c : ℕ → R) (x : R) (k : ℕ) : R :=
  (clenshawAux d c x (d + 1 - k)).1

theorem clenshawY_def {R : Type*} [CommRing R] (d : ℕ) (c : ℕ → R) (x : R) (k : ℕ) :
    clenshawY d c x k = (clenshawAux d c x (d + 1 - k)).1 := by rfl

@[simp, grind =]
theorem clenshawY_gt {R : Type*} [CommRing R] (d : ℕ) (c : ℕ → R) (x : R) {k : ℕ} (hk : d < k) :
    clenshawY d c x k = 0 := by
  rw [clenshawY_def, Nat.sub_eq_zero_of_le (by omega)]; rfl

/-- Clenshaw's three-term backward recurrence relation for $k \le d$. -/
theorem clenshawY_rec {R : Type*} [CommRing R] (d : ℕ) (c : ℕ → R) (x : R) {k : ℕ} (hk : k ≤ d) :
    clenshawY d c x k = c k - clenshawY d c x (k + 2) + 2 * x * clenshawY d c x (k + 1) := by
  have hsub : d + 1 - k = (d - k) + 1 := by omega
  rw [clenshawY_def, hsub, clenshawAux, clenshawAux_snd,
    show d - (d - k) = k by omega, show d - k - 1 = d + 1 - (k + 2) by omega,
    show d - k = d + 1 - (k + 1) by omega]; rfl

@[simp, grind =]
theorem clenshawY_self {R : Type*} [CommRing R] (d : ℕ) (c : ℕ → R) (x : R) :
    clenshawY d c x d = c d := by
  rw [clenshawY_rec d c x le_rfl, clenshawY_gt d c x (by omega : d < d + 2),
    clenshawY_gt d c x (by omega : d < d + 1)]; ring

/-- Clenshaw's evaluation functional $y_0 - x y_1$. -/
def clenshawEval {R : Type*} [CommRing R] (d : ℕ) (c : ℕ → R) (x : R) : R :=
  clenshawY d c x 0 - x * clenshawY d c x 1

theorem clenshawEval_def {R : Type*} [CommRing R] (d : ℕ) (c : ℕ → R) (x : R) :
    clenshawEval d c x = clenshawY d c x 0 - x * clenshawY d c x 1 := by rfl

private lemma sum_Ico_eval_T_eq_clenshawY_aux {R : Type*} [CommRing R] (d : ℕ) (c : ℕ → R) (x : R) :
    ∀ (j m : ℕ), m ≤ d + 1 → d + 1 - m = j →
      ∑ k ∈ Finset.Ico m (d + 1), c k * (T R k).eval x =
        clenshawY d c x m * (T R m).eval x +
          clenshawY d c x (m + 1) * ((T R (m + 1 : ℕ)).eval x - 2 * x * (T R m).eval x)
  | 0, m, hm, hj => by
    have hm_eq : m = d + 1 := by omega
    subst hm_eq; simp
  | j + 1, m, hm, hj => by
    have hmd : m ≤ d := by omega
    have hih := sum_Ico_eval_T_eq_clenshawY_aux d c x j (m + 1) (by omega) (by omega)
    rw [Finset.sum_eq_sum_Ico_succ_bot (by omega : m < d + 1), hih]
    have hrecY := clenshawY_rec d c x hmd
    have hc_eq :
        c m = clenshawY d c x m + clenshawY d c x (m + 2) - 2 * x * clenshawY d c x (m + 1) := by
      linear_combination -hrecY
    rw [hc_eq, eval_T_add_two_ring m x]; ring

/-- Tail invariant for Clenshaw's backward recurrence. -/
theorem sum_Ico_eval_T_eq_clenshawY {R : Type*} [CommRing R] (d : ℕ) (c : ℕ → R) (x : R)
    {m : ℕ} (hm : m ≤ d + 1) :
    ∑ k ∈ Finset.Ico m (d + 1), c k * (T R k).eval x =
      clenshawY d c x m * (T R m).eval x +
        clenshawY d c x (m + 1) * ((T R (m + 1 : ℕ)).eval x - 2 * x * (T R m).eval x) :=
  sum_Ico_eval_T_eq_clenshawY_aux d c x (d + 1 - m) m hm rfl

/-- **Clenshaw's Chebyshev evaluation theorem**: `clenshawEval d c x` equals the order-$d$
Chebyshev partial sum $\sum_{k=0}^d c_k T_k(x)$ over any commutative ring $R$. -/
theorem clenshawEval_eq_sum_eval_T {R : Type*} [CommRing R] (d : ℕ) (c : ℕ → R) (x : R) :
    clenshawEval d c x = ∑ k ∈ Finset.range (d + 1), c k * (T R k).eval x := by
  have h0 := sum_Ico_eval_T_eq_clenshawY d c x (Nat.zero_le (d + 1))
  rw [Nat.Ico_zero_eq_range] at h0
  simp only [Nat.cast_zero, T_zero, Polynomial.eval_one, mul_one, zero_add, Nat.cast_one, T_one,
    Polynomial.eval_X] at h0
  rw [clenshawEval_def, h0]; ring

/-- Auxiliary shifted-initialization Clenshaw evaluation setting $y_{d+1} = y_d = 0$,
contrasted with the standard initialization $\mathbf{Y}_{d+2} = \mathbf{Y}_{d+1} = 0$ in
Algorithm 1 (`\label{alg:clenshaw}`, line 229) and Appendix B (`\label{eq:qtt_clenshaw}`,
line 473). -/
def paperClenshawEval {R : Type*} [CommRing R] (d : ℕ) (c : ℕ → R) (x : R) : R :=
  if d = 0 then 0 else clenshawEval (d - 1) c x

theorem paperClenshawEval_def {R : Type*} [CommRing R] (d : ℕ) (c : ℕ → R) (x : R) :
    paperClenshawEval d c x = if d = 0 then 0 else clenshawEval (d - 1) c x := by rfl

/-- Initializing $y_{d+1} = y_d = 0$ evaluates $\sum_{k=0}^{d-1} c_k T_k(x)$, omitting
$c_d T_d(x)$. -/
theorem paperClenshawEval_eq_sum_range {R : Type*} [CommRing R] (d : ℕ) (c : ℕ → R) (x : R) :
    paperClenshawEval d c x = ∑ k ∈ Finset.range d, c k * (T R k).eval x := by
  rw [paperClenshawEval_def]
  rcases eq_or_ne d 0 with rfl | hd0
  · simp
  · rw [ite_eq_right_iff.mpr fun h ↦ absurd h hd0, clenshawEval_eq_sum_eval_T,
      Nat.sub_add_cancel (Nat.one_le_iff_ne_zero.mpr hd0)]

/-- Boundary-initialization check showing that $y_{d+1} = y_d = 0$ drops the top-degree term
$c_d T_d(x)$ (here $c_1 T_1(1) = 1$), whereas initializing $\mathbf{Y}_{d+2} = \mathbf{Y}_{d+1} = 0$
(`clenshawEval`, Algorithm 1 line 229, Appendix B line 473) retains it. -/
theorem paperClenshawDroppedTopTerm_counterexample :
    let c : ℕ → ℝ := fun k ↦ if k = 1 then 1 else 0
    paperClenshawEval 1 c 1 = 0 ∧
      clenshawEval 1 c 1 = 1 ∧
      (∑ k ∈ Finset.range 2, c k * (T ℝ k).eval 1) = 1 ∧
      paperClenshawEval 1 c 1 ≠ ∑ k ∈ Finset.range 2, c k * (T ℝ k).eval 1 := by
  dsimp only
  have h1 : paperClenshawEval 1 (fun k ↦ if k = 1 then (1 : ℝ) else 0) 1 = 0 := by
    rw [paperClenshawEval_eq_sum_range, Finset.sum_range_one]; simp
  have hsum : (∑ k ∈ Finset.range 2, (if k = 1 then (1 : ℝ) else 0) * (T ℝ k).eval 1) = 1 := by
    rw [Finset.sum_range_succ, Finset.sum_range_one]; simp
  have h2 : clenshawEval 1 (fun k ↦ if k = 1 then (1 : ℝ) else 0) 1 = 1 := by
    rw [clenshawEval_eq_sum_eval_T, hsum]
  exact ⟨h1, h2, hsum, by linarith⟩

/-- Auxiliary descending state for the loop update `c_k - y_{k+1} + 2 x y_{k+1}` subtracting
$y_{k+1}$ instead of $y_{k+2}$, contrasted with Algorithm 1 (line 233) and Appendix B (line 475),
which subtract $\gamma_{k+1} \mathbf{Y}_{k+2}$. -/
def alg1TypoAux {R : Type*} [CommRing R] (d : ℕ) (c : ℕ → R) (x : R) : ℕ → R
  | 0 => 0
  | m + 1 =>
    let yNext := alg1TypoAux d c x m
    c (d - m) - yNext + 2 * x * yNext

/-- Intermediate value produced by the auxiliary loop update subtracting $y_{k+1}$ instead of
$y_{k+2}$ (contrasted with Algorithm 1 line 233 and Appendix B line 475). -/
def alg1TypoY {R : Type*} [CommRing R] (d : ℕ) (c : ℕ → R) (x : R) (k : ℕ) : R :=
  alg1TypoAux d c x (d + 1 - k)

/-- Return value produced by the auxiliary loop update subtracting $y_{k+1}$ instead of $y_{k+2}$
(contrasted with Algorithm 1 line 233 and Appendix B line 475). -/
def alg1TypoEval {R : Type*} [CommRing R] (d : ℕ) (c : ℕ → R) (x : R) : R :=
  alg1TypoY d c x 0 - x * alg1TypoY d c x 1

theorem alg1TypoEval_def {R : Type*} [CommRing R] (d : ℕ) (c : ℕ → R) (x : R) :
    alg1TypoEval d c x = alg1TypoY d c x 0 - x * alg1TypoY d c x 1 := by rfl

/-- Step-index check showing that subtracting $y_{k+1}$ instead of $y_{k+2}$ fails on
$T_2(0) = -1$ (returning $1$), whereas `clenshawEval` (Algorithm 1 line 233 and Appendix B
`\label{eq:qtt_clenshaw}` line 474) subtracts $\gamma_{k+1} \mathbf{Y}_{k+2}$. -/
theorem alg1TypoStep_counterexample :
    let c : ℕ → ℝ := fun k ↦ if k = 2 then 1 else 0
    alg1TypoEval 2 c 0 = 1 ∧
      clenshawEval 2 c 0 = -1 ∧
      (T ℝ 2).eval 0 = -1 ∧
      alg1TypoEval 2 c 0 ≠ (T ℝ 2).eval 0 := by
  dsimp only
  have hT2 : (T ℝ 2).eval (0 : ℝ) = -1 := by rw [T_two]; simp
  have htypo : alg1TypoEval 2 (fun k ↦ if k = 2 then (1 : ℝ) else 0) 0 = 1 := by
    simp [alg1TypoEval, alg1TypoY, alg1TypoAux]
  have hclen : clenshawEval 2 (fun k ↦ if k = 2 then (1 : ℝ) else 0) 0 = -1 := by
    rw [clenshawEval_eq_sum_eval_T, Finset.sum_range_succ, Finset.sum_range_succ,
      Finset.sum_range_one]
    simp [hT2]
  exact ⟨htypo, hclen, hT2, by linarith⟩

end ClenshawRecurrence

/-! ### 4. General three-term orthogonal polynomial recurrence and Clenshaw evaluation -/

section GeneralThreeTermClenshaw

/-- Orthogonal polynomial family $\{P_k(x)\}_{k \ge 0}$ defined by $P_0(x) = 1$,
$P_1(x) = \kappa x + \mu$, and
$P_{k+2}(x) = (\alpha_{k+1} x + \beta_{k+1}) P_{k+1}(x) - \gamma_{k+1} P_k(x)$
(`arXiv:2407.09609v3` Section III.A `\label{eq:polynomial_recurrence}`, lines 179--186). -/
def threeTermPoly {R : Type*} [CommRing R] (α β γ : ℕ → R) (κ μ x : R) : ℕ → R
  | 0 => 1
  | 1 => κ * x + μ
  | k + 2 =>
    (α (k + 1) * x + β (k + 1)) * threeTermPoly α β γ κ μ x (k + 1) -
      γ (k + 1) * threeTermPoly α β γ κ μ x k

@[simp, grind =]
theorem threeTermPoly_zero {R : Type*} [CommRing R] (α β γ : ℕ → R) (κ μ x : R) :
    threeTermPoly α β γ κ μ x 0 = 1 := by rfl

@[simp, grind =]
theorem threeTermPoly_one {R : Type*} [CommRing R] (α β γ : ℕ → R) (κ μ x : R) :
    threeTermPoly α β γ κ μ x 1 = κ * x + μ := by rfl

theorem threeTermPoly_add_two {R : Type*} [CommRing R] (α β γ : ℕ → R) (κ μ x : R) (k : ℕ) :
    threeTermPoly α β γ κ μ x (k + 2) =
      (α (k + 1) * x + β (k + 1)) * threeTermPoly α β γ κ μ x (k + 1) -
        γ (k + 1) * threeTermPoly α β γ κ μ x k := by rfl

/-- Specialization of `threeTermPoly` to first-kind Chebyshev polynomials with $\alpha_k = 2$,
$\beta_k = 0$, $\gamma_k = 1$, $\kappa = 1$, and $\mu = 0$ (`v3` line 186). -/
theorem threeTermPoly_chebyshev {R : Type*} [CommRing R] (x : R) :
    ∀ k : ℕ, threeTermPoly (fun _ ↦ 2) (fun _ ↦ 0) (fun _ ↦ 1) 1 0 x k = (T R k).eval x
  | 0 => by simp only [threeTermPoly_zero, Nat.cast_zero, T_zero, Polynomial.eval_one]
  | 1 => by simp only [threeTermPoly_one, Nat.cast_one, T_one, Polynomial.eval_X]; ring
  | k + 2 => by
    rw [threeTermPoly_add_two, threeTermPoly_chebyshev x (k + 1), threeTermPoly_chebyshev x k,
      eval_T_add_two_ring]
    ring

/-- Descending state pair $(y_{d + 1 - m}, y_{d + 2 - m})$ for the general three-term Clenshaw
backward recurrence (`v3` Algorithm 1 `\label{alg:clenshaw}` lines 229--239 and Appendix B
`\label{eq:qtt_clenshaw}` lines 473--479), initialized at $y_{d+2} = y_{d+1} = 0$. -/
def threeTermClenshawAux {R : Type*} [CommRing R]
    (α β γ : ℕ → R) (d : ℕ) (c : ℕ → R) (x : R) : ℕ → R × R
  | 0 => (0, 0)
  | m + 1 =>
    let p := threeTermClenshawAux α β γ d c x m
    (c (d - m) + (α (d - m) * x + β (d - m)) * p.1 - γ (d - m + 1) * p.2, p.1)

@[simp, grind =]
theorem threeTermClenshawAux_snd {R : Type*} [CommRing R]
    (α β γ : ℕ → R) (d : ℕ) (c : ℕ → R) (x : R) (m : ℕ) :
    (threeTermClenshawAux α β γ d c x m).2 = (threeTermClenshawAux α β γ d c x (m - 1)).1 := by
  cases m <;> rfl

/-- Intermediate quantity $y_k$ of the general three-term Clenshaw backward recurrence
($y_k = 0$ for $k > d$, and $y_k = c_k + (\alpha_k x + \beta_k) y_{k+1} - \gamma_{k+1} y_{k+2}$
for $1 \le k \le d$). -/
def threeTermClenshawY {R : Type*} [CommRing R]
    (α β γ : ℕ → R) (d : ℕ) (c : ℕ → R) (x : R) (k : ℕ) : R :=
  (threeTermClenshawAux α β γ d c x (d + 1 - k)).1

theorem threeTermClenshawY_def {R : Type*} [CommRing R]
    (α β γ : ℕ → R) (d : ℕ) (c : ℕ → R) (x : R) (k : ℕ) :
    threeTermClenshawY α β γ d c x k = (threeTermClenshawAux α β γ d c x (d + 1 - k)).1 := by
  rfl

@[simp, grind =]
theorem threeTermClenshawY_gt {R : Type*} [CommRing R]
    (α β γ : ℕ → R) (d : ℕ) (c : ℕ → R) (x : R) {k : ℕ} (hk : d < k) :
    threeTermClenshawY α β γ d c x k = 0 := by
  rw [threeTermClenshawY_def, Nat.sub_eq_zero_of_le (by omega)]; rfl

/-- Three-term backward recurrence relation for `threeTermClenshawY` ($k \le d$). -/
theorem threeTermClenshawY_rec {R : Type*} [CommRing R]
    (α β γ : ℕ → R) (d : ℕ) (c : ℕ → R) (x : R) {k : ℕ} (hk : k ≤ d) :
    threeTermClenshawY α β γ d c x k =
      c k + (α k * x + β k) * threeTermClenshawY α β γ d c x (k + 1) -
        γ (k + 1) * threeTermClenshawY α β γ d c x (k + 2) := by
  have hsub : d + 1 - k = (d - k) + 1 := by omega
  rw [threeTermClenshawY_def, hsub, threeTermClenshawAux, threeTermClenshawAux_snd,
    show d - (d - k) = k by omega, show d - k - 1 = d + 1 - (k + 2) by omega,
    show d - k = d + 1 - (k + 1) by omega]
  rfl

@[simp, grind =]
theorem threeTermClenshawY_self {R : Type*} [CommRing R]
    (α β γ : ℕ → R) (d : ℕ) (c : ℕ → R) (x : R) :
    threeTermClenshawY α β γ d c x d = c d := by
  rw [threeTermClenshawY_rec α β γ d c x le_rfl,
    threeTermClenshawY_gt α β γ d c x (by omega : d < d + 2),
    threeTermClenshawY_gt α β γ d c x (by omega : d < d + 1)]
  ring

/-- General three-term Clenshaw evaluation $c_0 + (\kappa x + \mu) y_1 - \gamma_1 y_2$
(`v3` Algorithm 1 line 238 `\label{alg:clenshaw}` and Appendix B line 479). -/
def threeTermClenshawEval {R : Type*} [CommRing R]
    (α β γ : ℕ → R) (κ μ : R) (d : ℕ) (c : ℕ → R) (x : R) : R :=
  c 0 + (κ * x + μ) * threeTermClenshawY α β γ d c x 1 -
    γ 1 * threeTermClenshawY α β γ d c x 2

theorem threeTermClenshawEval_def {R : Type*} [CommRing R]
    (α β γ : ℕ → R) (κ μ : R) (d : ℕ) (c : ℕ → R) (x : R) :
    threeTermClenshawEval α β γ κ μ d c x =
      c 0 + (κ * x + μ) * threeTermClenshawY α β γ d c x 1 -
        γ 1 * threeTermClenshawY α β γ d c x 2 := by
  rfl

private lemma sum_Ico_threeTermPoly_eq_clenshawY_aux {R : Type*} [CommRing R]
    (α β γ : ℕ → R) (κ μ : R) (d : ℕ) (c : ℕ → R) (x : R) :
    ∀ (j m : ℕ), 1 ≤ m → m ≤ d + 1 → d + 1 - m = j →
      ∑ k ∈ Finset.Ico m (d + 1), c k * threeTermPoly α β γ κ μ x k =
        threeTermClenshawY α β γ d c x m * threeTermPoly α β γ κ μ x m +
          threeTermClenshawY α β γ d c x (m + 1) *
            (threeTermPoly α β γ κ μ x (m + 1) -
              (α m * x + β m) * threeTermPoly α β γ κ μ x m)
  | 0, m, _, hm, hj => by
    have hm_eq : m = d + 1 := by omega
    subst hm_eq
    simp
  | j + 1, m, hm1, hm, hj => by
    have hmd : m ≤ d := by omega
    have hih := sum_Ico_threeTermPoly_eq_clenshawY_aux α β γ κ μ d c x j (m + 1)
      (by omega) (by omega) (by omega)
    rw [Finset.sum_eq_sum_Ico_succ_bot (by omega : m < d + 1), hih]
    have hrecY := threeTermClenshawY_rec α β γ d c x hmd
    have hc_eq :
        c m = threeTermClenshawY α β γ d c x m -
          (α m * x + β m) * threeTermClenshawY α β γ d c x (m + 1) +
          γ (m + 1) * threeTermClenshawY α β γ d c x (m + 2) := by
      linear_combination -hrecY
    obtain ⟨m', rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : m ≠ 0)
    have hP :
        threeTermPoly α β γ κ μ x (m' + 1 + 1 + 1) =
          (α (m' + 1 + 1) * x + β (m' + 1 + 1)) * threeTermPoly α β γ κ μ x (m' + 1 + 1) -
            γ (m' + 1 + 1) * threeTermPoly α β γ κ μ x (m' + 1) :=
      threeTermPoly_add_two α β γ κ μ x (m' + 1)
    rw [hc_eq, hP]
    ring

/-- **General three-term Clenshaw evaluation theorem**: `threeTermClenshawEval` computes the
truncated orthogonal polynomial expansion $\sum_{k=0}^d c_k P_k(x)$ over any commutative ring
$R$ (`v3` `\label{eq:truncated_expansion}`). -/
theorem threeTermClenshawEval_eq_sum {R : Type*} [CommRing R]
    (α β γ : ℕ → R) (κ μ : R) (d : ℕ) (c : ℕ → R) (x : R) :
    threeTermClenshawEval α β γ κ μ d c x =
      ∑ k ∈ Finset.range (d + 1), c k * threeTermPoly α β γ κ μ x k := by
  have h1 := sum_Ico_threeTermPoly_eq_clenshawY_aux α β γ κ μ d c x d 1
    le_rfl (by omega) (by omega)
  have hP2 :
      threeTermPoly α β γ κ μ x 2 =
        (α 1 * x + β 1) * threeTermPoly α β γ κ μ x 1 - γ 1 * threeTermPoly α β γ κ μ x 0 :=
    threeTermPoly_add_two α β γ κ μ x 0
  rw [hP2, threeTermPoly_one, threeTermPoly_zero] at h1
  rw [Finset.sum_range_eq_add_Ico _ (Nat.succ_pos d), h1, threeTermPoly_zero,
    threeTermClenshawEval_def, show (1 + 1 : ℕ) = 2 from rfl]
  ring

/-- Specialization of `threeTermClenshawEval` to Chebyshev parameters $\alpha_k = 2$,
$\beta_k = 0$, $\gamma_k = 1$, $\kappa = 1$, $\mu = 0$ recovers `clenshawEval`. -/
theorem threeTermClenshawEval_chebyshev {R : Type*} [CommRing R] (d : ℕ) (c : ℕ → R) (x : R) :
    threeTermClenshawEval (fun _ ↦ 2) (fun _ ↦ 0) (fun _ ↦ 1) 1 0 d c x = clenshawEval d c x := by
  rw [threeTermClenshawEval_eq_sum, clenshawEval_eq_sum_eval_T]
  exact Finset.sum_congr rfl fun k _ ↦ by rw [threeTermPoly_chebyshev]

end GeneralThreeTermClenshaw

end Papers.arxiv_2407_09609

end
