module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: David Conlon, Jakob Führer, "Non-spherical
   sets versus lines in Euclidean Ramsey theory", arXiv:2406.07718,
   https://arxiv.org/abs/2406.07718v1, DOI: https://doi.org/10.4153/S0008439525101082. Original
   paper copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.NumberTheory.Discrepancy.PeriodicDiscrepancy
public import PaperLib.NumberTheory.Equidistribution.QuadraticWeyl
public import Papers.arxiv_2406_07718.Construction

/-!
# Uniform Discrepancy of Quadratic Line Sequences on the Torus

This module formalizes the equidistribution and discrepancy estimates for scaled quadratic norm
sequences along unit-step progressions on lines in Euclidean space from Section 2.3 of David Conlon
and Jakob Führer, *Non-spherical sets versus lines in Euclidean Ramsey theory*
(`arXiv:2406.07718`), establishing $(\beta, \gamma)$-uniform $o(m)$ decay of the associated Weyl
exponential sums and uniform box-hitting in $[0, 1/p)^r$ via the multidimensional
Erdős–Turán–Koksma inequality.

## Main declarations

* `Papers.arxiv_2406_07718.quadNormSeq`, `Papers.arxiv_2406_07718.lineTorusSeq`,
  `Papers.arxiv_2406_07718.sum_intCast_mul_lineTorusSeq`,
  `Papers.arxiv_2406_07718.stdExp_sum_intCast_mul_fract_eq`: quadratic progression sequence
  $y_j = j^2 + \beta j + \gamma$, scaled torus sequence $z_j = (a_1 y_j / p, \dots, a_r y_j / p)$,
  quadratic expansion of $\langle h, z_j \rangle$, and fractional-part invariance of
  $e(\langle h, z_j \rangle)$.
* `Papers.arxiv_2406_07718.seqExtremeDiscrepancy_fract_lineTorusSeq_le_etk`,
  `Papers.arxiv_2406_07718.seqPeriodicDiscrepancy_fract_lineTorusSeq_le_etk`: normalized
  multidimensional Erdős–Turán–Koksma upper bounds for extreme and periodic sequence discrepancies
  of `lineTorusSeq`.
* `Papers.arxiv_2406_07718.bddAbove_range_norm_sum_stdExp_quadratic_eval`,
  `Papers.arxiv_2406_07718.isLittleO_iSup_norm_sum_stdExp_quadratic_eval`: boundedness guard and
  $(b, c)$-uniform $o(m)$ Weyl bound for $a X^2 + b X + c \in \mathbb{R}[X]$ with irrational $a$.
* `Papers.arxiv_2406_07718.isLittleO_iSup_norm_sum_stdExp_lineTorusSeq`,
  `Papers.arxiv_2406_07718.tendsto_iSup_norm_avg_stdExp_lineTorusSeq`,
  `Papers.arxiv_2406_07718.isLittleO_norm_sum_stdExp_lineTorusSeq`: $(\beta, \gamma)$-uniform
  and pointwise Weyl decay for $\langle h, z_j \rangle$ when `a` is `ℚ`-linearly independent with
  `1` outside its `ℚ`-span (and `..._of_irrational` variants).
* `Papers.arxiv_2406_07718.exists_forall_seqExtremeDiscrepancy_lineTorusSeq_lt`,
  `Papers.arxiv_2406_07718.exists_seqExtremeDiscrepancy_lineTorusSeq_lt`: uniform threshold
  $m_0 \ge 1$ (independent of $\beta, \gamma \in \mathbb{R}$) above which both extreme and periodic
  sequence discrepancies are strictly below $1 / p^r$ and $\{z_j\}_{j=1}^m$ meets $[0, 1/p)^r$.

## Source correspondence

* `main.tex` (`arXiv:2406.07718`), Section 2.3 (lines 202–278):
  - Lines 204–207, 239 (setup and inner-product expansion): `quadNormSeq`, `quadNormSeq_def`,
    `quadNormSeq_zero`, `quadNormSeq_one`, `lineTorusSeq`, `lineTorusSeq_def`,
    `lineTorusSeq_apply`, `sum_intCast_mul_lineTorusSeq`, `stdExp_sum_intCast_mul_fract_eq`.
  - `\label{ETK}` (lines 220–224): `seqExtremeDiscrepancy_fract_lineTorusSeq_le_etk`,
    `seqPeriodicDiscrepancy_fract_lineTorusSeq_le_etk`.
  - `\label{Weyl}` (lines 228–237): `bddAbove_range_norm_sum_stdExp_quadratic_eval`,
    `isLittleO_iSup_norm_sum_stdExp_quadratic_eval`.
  - `\label{cor}` (lines 239–244): `bddAbove_range_norm_sum_stdExp_lineTorusSeq`,
    `bddAbove_range_norm_avg_stdExp_lineTorusSeq`, `irrational_sum_intCast_mul_div_of_irrational`,
    `isLittleO_iSup_norm_sum_stdExp_lineTorusSeq_of_irrational`,
    `tendsto_iSup_norm_avg_stdExp_lineTorusSeq_of_irrational`,
    `isLittleO_iSup_norm_sum_stdExp_lineTorusSeq`,
    `tendsto_iSup_norm_avg_stdExp_lineTorusSeq`, `isLittleO_norm_sum_stdExp_lineTorusSeq`.
  - `\label{disc}` (lines 212–215 and proof lines 273–277):
    `exists_forall_seqExtremeDiscrepancy_lineTorusSeq_lt_of_irrational`,
    `exists_forall_seqExtremeDiscrepancy_lineTorusSeq_lt`,
    `exists_seqExtremeDiscrepancy_lineTorusSeq_lt`.

## Formalization Notes

None.
-/

public section

open scoped BigOperators

namespace Papers.arxiv_2406_07718

/-! ### 1. Quadratic Norm Sequence and Scaled Torus Sequence -/

/-- Squared Euclidean norm sequence $y_j = j^2 + \beta j + \gamma$ along a unit-step progression
on a line in Euclidean space. -/
noncomputable def quadNormSeq (β γ : ℝ) (j : ℕ) : ℝ :=
  (j : ℝ) ^ 2 + β * (j : ℝ) + γ

theorem quadNormSeq_def (β γ : ℝ) (j : ℕ) :
    quadNormSeq β γ j = (j : ℝ) ^ 2 + β * (j : ℝ) + γ := by
  rfl

@[simp, grind =] theorem quadNormSeq_zero (β γ : ℝ) :
    quadNormSeq β γ 0 = γ := by
  simp [quadNormSeq_def]

@[simp, grind =] theorem quadNormSeq_one (β γ : ℝ) :
    quadNormSeq β γ 1 = 1 + β + γ := by
  simp [quadNormSeq_def]

/-- Scaled torus sequence $z_j = (a_1 y_j / p, \dots, a_r y_j / p) \in \mathbb{R}^r$ associated to
real coefficients $a : \mathrm{Fin}\,r \to \mathbb{R}$, modulus $p \in \mathbb{N}$, and line
parameters $\beta, \gamma \in \mathbb{R}$. -/
noncomputable def lineTorusSeq {r : ℕ} (a : Fin r → ℝ) (p : ℕ) (β γ : ℝ) (j : ℕ) : Fin r → ℝ :=
  fun k ↦ a k * quadNormSeq β γ j / (p : ℝ)

theorem lineTorusSeq_def {r : ℕ} (a : Fin r → ℝ) (p : ℕ) (β γ : ℝ) (j : ℕ) :
    lineTorusSeq a p β γ j = fun k ↦ a k * quadNormSeq β γ j / (p : ℝ) := by
  rfl

@[simp, grind =] theorem lineTorusSeq_apply {r : ℕ} (a : Fin r → ℝ) (p : ℕ) (β γ : ℝ) (j : ℕ)
    (k : Fin r) :
    lineTorusSeq a p β γ j k = a k * quadNormSeq β γ j / (p : ℝ) := by
  rfl

/-- Quadratic expansion of the integer-frequency inner product
$\sum_{k=1}^r h_k z_{j,k}$ in powers of $j$, with leading coefficient
$\sum_{k=1}^r h_k (a_k / p)$, linear coefficient $\bigl(\sum_{k=1}^r h_k (a_k / p)\bigr)\beta$,
and constant term $\bigl(\sum_{k=1}^r h_k (a_k / p)\bigr)\gamma$. -/
theorem sum_intCast_mul_lineTorusSeq {r : ℕ} (a : Fin r → ℝ) (p : ℕ) (β γ : ℝ)
    (h : Fin r → ℤ) (j : ℕ) :
    (∑ k : Fin r, (h k : ℝ) * lineTorusSeq a p β γ j k) =
      (∑ k : Fin r, (h k : ℝ) * (a k / (p : ℝ))) * (j : ℝ) ^ 2 +
        ((∑ k : Fin r, (h k : ℝ) * (a k / (p : ℝ))) * β) * (j : ℝ) +
        (∑ k : Fin r, (h k : ℝ) * (a k / (p : ℝ))) * γ := by
  simp only [lineTorusSeq_apply, quadNormSeq_def, Finset.sum_mul]
  rw [← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  ring

/-- For every integer frequency vector `h : Fin r → ℤ` and real vector `z : Fin r → ℝ`, replacing
each coordinate of `z` by its fractional part `Int.fract (z k) ∈ [0, 1)` leaves the complex
exponential `CircleMethod.stdExp (∑ k, h k * z k)` unchanged. -/
theorem stdExp_sum_intCast_mul_fract_eq {r : ℕ} (h : Fin r → ℤ) (z : Fin r → ℝ) :
    CircleMethod.stdExp (∑ k : Fin r, (h k : ℝ) * Int.fract (z k)) =
      CircleMethod.stdExp (∑ k : Fin r, (h k : ℝ) * z k) := by
  have hdiff : (∑ k : Fin r, (h k : ℝ) * Int.fract (z k)) =
      (∑ k : Fin r, (h k : ℝ) * z k) + ((∑ k : Fin r, -(h k * ⌊z k⌋) : ℤ) : ℝ) := by
    push_cast
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    simp only [Int.fract]
    ring
  rw [hdiff, CircleMethod.stdExp_add_intCast]

/-! ### 2. Multidimensional Erdős–Turán–Koksma Bounds on `lineTorusSeq` -/

/-- Normalized multidimensional Erdős–Turán–Koksma upper bound for the extreme sequence
discrepancy of the fractional parts of `lineTorusSeq a p β γ` for $m \ge 1$ and $N \ge 1$. -/
theorem seqExtremeDiscrepancy_fract_lineTorusSeq_le_etk {r m N : ℕ} (hm : 1 ≤ m) (hN : 1 ≤ N)
    (a : Fin r → ℝ) (p : ℕ) (β γ : ℝ) :
    NumberTheory.Discrepancy.seqExtremeDiscrepancy
        (fun j k ↦ Int.fract (lineTorusSeq a p β γ j k)) m ≤
      NumberTheory.Discrepancy.erdosTuranConst r *
        (1 / (N : ℝ) +
          ∑ h ∈ NumberTheory.Discrepancy.erdosTuranFreqFinset r N,
            (1 / (NumberTheory.Discrepancy.erdosTuranWeight h : ℝ)) *
              ‖(1 / (m : ℝ) : ℂ) *
                ∑ j ∈ Finset.Icc 1 m,
                  CircleMethod.stdExp (∑ k : Fin r, (h k : ℝ) * lineTorusSeq a p β γ j k)‖) :=
  NumberTheory.Discrepancy.seqExtremeDiscrepancy_fract_le_erdos_turan_koksma hm hN
    (lineTorusSeq a p β γ)

/-- Normalized multidimensional Erdős–Turán–Koksma upper bound for the periodic sequence
discrepancy of the fractional parts of `lineTorusSeq a p β γ` for $m \ge 1$ and $N \ge 1$. -/
theorem seqPeriodicDiscrepancy_fract_lineTorusSeq_le_etk {r m N : ℕ} (hm : 1 ≤ m) (hN : 1 ≤ N)
    (a : Fin r → ℝ) (p : ℕ) (β γ : ℝ) :
    NumberTheory.Discrepancy.seqPeriodicDiscrepancy
        (fun j k ↦ Int.fract (lineTorusSeq a p β γ j k)) m ≤
      NumberTheory.Discrepancy.erdosTuranConst r *
        (1 / (N : ℝ) +
          ∑ h ∈ NumberTheory.Discrepancy.erdosTuranFreqFinset r N,
            (1 / (NumberTheory.Discrepancy.erdosTuranWeight h : ℝ)) *
              ‖(1 / (m : ℝ) : ℂ) *
                ∑ j ∈ Finset.Icc 1 m,
                  CircleMethod.stdExp (∑ k : Fin r, (h k : ℝ) * lineTorusSeq a p β γ j k)‖) :=
  NumberTheory.Discrepancy.seqPeriodicDiscrepancy_fract_le_erdos_turan_koksma hm hN
    (lineTorusSeq a p β γ)

/-! ### 3. Uniform Quadratic Weyl Estimate for Polynomial Evaluations -/

private lemma quadratic_poly_eval_eq (a b c x : ℝ) :
    (Polynomial.C a * Polynomial.X ^ 2 + Polynomial.C b * Polynomial.X +
        Polynomial.C c).eval x = a * x ^ 2 + b * x + c := by
  simp only [Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_pow, Polynomial.eval_C,
    Polynomial.eval_X]

/-- Boundedness above over $(b, c) \in \mathbb{R}^2$ of the norms of quadratic Weyl polynomial sums
$\sum_{j=1}^m e(P(j))$ for $P(X) = a X^2 + b X + c \in \mathbb{R}[X]$. -/
theorem bddAbove_range_norm_sum_stdExp_quadratic_eval (a : ℝ) (m : ℕ) :
    BddAbove (Set.range fun bc : ℝ × ℝ ↦
      ‖∑ j ∈ Finset.Icc 1 m, CircleMethod.stdExp
        ((Polynomial.C a * Polynomial.X ^ 2 + Polynomial.C bc.1 * Polynomial.X +
          Polynomial.C bc.2).eval (j : ℝ))‖) := by
  simp_rw [quadratic_poly_eval_eq]
  exact Real.bddAbove_range_norm_sum_stdExp_quadratic a m

/-- Uniform quadratic Weyl estimate for polynomial evaluations: if $a \in \mathbb{R}$ is
irrational, then $\sup_{(b, c) \in \mathbb{R}^2} \bigl\|\sum_{j=1}^m e(P_{a, b, c}(j))\bigr\|$ is
$o(m)$ as $m \to \infty$, where $P_{a, b, c}(X) = a X^2 + b X + c \in \mathbb{R}[X]$. -/
theorem isLittleO_iSup_norm_sum_stdExp_quadratic_eval {a : ℝ} (ha : Irrational a) :
    (fun m : ℕ ↦ ⨆ bc : ℝ × ℝ,
      ‖∑ j ∈ Finset.Icc 1 m, CircleMethod.stdExp
        ((Polynomial.C a * Polynomial.X ^ 2 + Polynomial.C bc.1 * Polynomial.X +
          Polynomial.C bc.2).eval (j : ℝ))‖) =o[Filter.atTop] (fun m : ℕ ↦ (m : ℝ)) := by
  simp_rw [quadratic_poly_eval_eq]
  exact Real.isLittleO_iSup_norm_sum_stdExp_quadratic ha

/-! ### 4. Uniform Weyl Estimates for `lineTorusSeq` Inner Products -/

/-- Boundedness above over $(\beta, \gamma) \in \mathbb{R}^2$ of the unnormalized Weyl exponential
sum norms $\bigl\|\sum_{j=1}^m e(\langle h, z_j \rangle)\bigr\|$ for `lineTorusSeq`. -/
theorem bddAbove_range_norm_sum_stdExp_lineTorusSeq {r : ℕ} (a : Fin r → ℝ) (p : ℕ)
    (h : Fin r → ℤ) (m : ℕ) :
    BddAbove (Set.range fun bg : ℝ × ℝ ↦
      ‖∑ j ∈ Finset.Icc 1 m,
        CircleMethod.stdExp (∑ k : Fin r, (h k : ℝ) * lineTorusSeq a p bg.1 bg.2 j k)‖) := by
  refine ⟨m, ?_⟩
  rintro _ ⟨bg, rfl⟩
  simp_rw [sum_intCast_mul_lineTorusSeq]
  exact Real.norm_sum_stdExp_quadratic_le _ _ _ m

/-- Boundedness above over $(\beta, \gamma) \in \mathbb{R}^2$ of the normalized Weyl exponential
average norms $\bigl\|\frac{1}{m} \sum_{j=1}^m e(\langle h, z_j \rangle)\bigr\|$ for
`lineTorusSeq`. -/
theorem bddAbove_range_norm_avg_stdExp_lineTorusSeq {r : ℕ} (a : Fin r → ℝ) (p : ℕ)
    (h : Fin r → ℤ) (m : ℕ) :
    BddAbove (Set.range fun bg : ℝ × ℝ ↦
      ‖(1 / (m : ℝ) : ℂ) * ∑ j ∈ Finset.Icc 1 m,
        CircleMethod.stdExp (∑ k : Fin r, (h k : ℝ) * lineTorusSeq a p bg.1 bg.2 j k)‖) := by
  refine ⟨1, ?_⟩
  rintro _ ⟨bg, rfl⟩
  rw [Complex.ofReal_natCast, one_div]
  simp_rw [sum_intCast_mul_lineTorusSeq]
  exact Real.norm_avg_stdExp_quadratic_le_one _ _ _ m

/-- Dividing each coordinate $a_k$ by a positive natural number $p \ge 1$ preserves irrationality
of the integer linear combination $\sum_{k=1}^r h_k a_k$. -/
theorem irrational_sum_intCast_mul_div_of_irrational {r p : ℕ} {a : Fin r → ℝ} {h : Fin r → ℤ}
    (hp : 1 ≤ p) (ha : Irrational (∑ k : Fin r, (h k : ℝ) * a k)) :
    Irrational (∑ k : Fin r, (h k : ℝ) * (a k / (p : ℝ))) := by
  let q : ℚ := (p : ℚ)⁻¹
  have hq : q ≠ 0 := inv_ne_zero (Nat.cast_ne_zero.mpr (by omega))
  have heq : (q : ℝ) * (∑ k : Fin r, (h k : ℝ) * a k) =
      ∑ k : Fin r, (h k : ℝ) * (a k / (p : ℝ)) := by
    dsimp only [q]
    rw [Rat.cast_inv, Rat.cast_natCast, Finset.mul_sum]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    ring
  exact heq ▸ ha.ratCast_mul hq

private lemma iSup_norm_sum_stdExp_lineTorusSeq_eq {r p : ℕ} {a : Fin r → ℝ} {h : Fin r → ℤ}
    (hα0 : (∑ k : Fin r, (h k : ℝ) * (a k / (p : ℝ))) ≠ 0) (m : ℕ) :
    (⨆ bg : ℝ × ℝ,
      ‖∑ j ∈ Finset.Icc 1 m,
        CircleMethod.stdExp (∑ k : Fin r, (h k : ℝ) * lineTorusSeq a p bg.1 bg.2 j k)‖) =
      ⨆ bc : ℝ × ℝ,
        ‖∑ j ∈ Finset.Icc 1 m,
          CircleMethod.stdExp
            ((∑ k : Fin r, (h k : ℝ) * (a k / (p : ℝ))) * (j : ℝ) ^ 2 +
              bc.1 * (j : ℝ) + bc.2)‖ := by
  set α : ℝ := ∑ k : Fin r, (h k : ℝ) * (a k / (p : ℝ)) with hα_def
  refine le_antisymm ?_ ?_
  · refine ciSup_le fun bg ↦ ?_
    simp_rw [sum_intCast_mul_lineTorusSeq]
    exact Real.norm_sum_stdExp_quadratic_le_iSup α (α * bg.1) (α * bg.2) m
  · refine ciSup_le fun bc ↦ ?_
    refine le_trans ?_ (le_ciSup (bddAbove_range_norm_sum_stdExp_lineTorusSeq a p h m)
      (bc.1 / α, bc.2 / α))
    refine le_of_eq (congrArg Norm.norm (Finset.sum_congr rfl fun j _ ↦ congrArg _ ?_))
    rw [sum_intCast_mul_lineTorusSeq, ← hα_def, mul_div_cancel₀ _ hα0, mul_div_cancel₀ _ hα0]

private lemma iSup_norm_avg_stdExp_lineTorusSeq_eq {r p : ℕ} {a : Fin r → ℝ} {h : Fin r → ℤ}
    (hα0 : (∑ k : Fin r, (h k : ℝ) * (a k / (p : ℝ))) ≠ 0) (m : ℕ) :
    (⨆ bg : ℝ × ℝ,
      ‖(1 / (m : ℝ) : ℂ) * ∑ j ∈ Finset.Icc 1 m,
        CircleMethod.stdExp (∑ k : Fin r, (h k : ℝ) * lineTorusSeq a p bg.1 bg.2 j k)‖) =
      ⨆ bc : ℝ × ℝ,
        ‖(m : ℂ)⁻¹ * ∑ j ∈ Finset.Icc 1 m,
          CircleMethod.stdExp
            ((∑ k : Fin r, (h k : ℝ) * (a k / (p : ℝ))) * (j : ℝ) ^ 2 +
              bc.1 * (j : ℝ) + bc.2)‖ := by
  set α : ℝ := ∑ k : Fin r, (h k : ℝ) * (a k / (p : ℝ)) with hα_def
  refine le_antisymm ?_ ?_
  · refine ciSup_le fun bg ↦ ?_
    rw [Complex.ofReal_natCast, one_div]
    simp_rw [sum_intCast_mul_lineTorusSeq]
    exact Real.norm_avg_stdExp_quadratic_le_iSup α (α * bg.1) (α * bg.2) m
  · refine ciSup_le fun bc ↦ ?_
    refine le_trans ?_ (le_ciSup (bddAbove_range_norm_avg_stdExp_lineTorusSeq a p h m)
      (bc.1 / α, bc.2 / α))
    rw [Complex.ofReal_natCast, one_div]
    refine le_of_eq (congrArg (fun z ↦ ‖(m : ℂ)⁻¹ * z‖)
      (Finset.sum_congr rfl fun j _ ↦ congrArg _ ?_))
    rw [sum_intCast_mul_lineTorusSeq, ← hα_def, mul_div_cancel₀ _ hα0, mul_div_cancel₀ _ hα0]

/-- Uniform $o(m)$ Weyl estimate for `lineTorusSeq` from irrationality of $\sum_{k=1}^r h_k a_k$
for $p \ge 1$. -/
theorem isLittleO_iSup_norm_sum_stdExp_lineTorusSeq_of_irrational {r p : ℕ} {a : Fin r → ℝ}
    {h : Fin r → ℤ} (hp : 1 ≤ p) (ha : Irrational (∑ k : Fin r, (h k : ℝ) * a k)) :
    (fun m : ℕ ↦ ⨆ bg : ℝ × ℝ,
      ‖∑ j ∈ Finset.Icc 1 m,
        CircleMethod.stdExp (∑ k : Fin r, (h k : ℝ) * lineTorusSeq a p bg.1 bg.2 j k)‖)
      =o[Filter.atTop] (fun m : ℕ ↦ (m : ℝ)) := by
  have hα : Irrational (∑ k : Fin r, (h k : ℝ) * (a k / (p : ℝ))) :=
    irrational_sum_intCast_mul_div_of_irrational hp ha
  simp_rw [iSup_norm_sum_stdExp_lineTorusSeq_eq hα.ne_zero]
  exact Real.isLittleO_iSup_norm_sum_stdExp_quadratic hα

/-- Uniform convergence to $0$ of the $(\beta, \gamma)$-supremum of normalized Weyl averages for
`lineTorusSeq` from irrationality of $\sum_{k=1}^r h_k a_k$ for $p \ge 1$. -/
theorem tendsto_iSup_norm_avg_stdExp_lineTorusSeq_of_irrational {r p : ℕ} {a : Fin r → ℝ}
    {h : Fin r → ℤ} (hp : 1 ≤ p) (ha : Irrational (∑ k : Fin r, (h k : ℝ) * a k)) :
    Filter.Tendsto
      (fun m : ℕ ↦ ⨆ bg : ℝ × ℝ,
        ‖(1 / (m : ℝ) : ℂ) * ∑ j ∈ Finset.Icc 1 m,
          CircleMethod.stdExp (∑ k : Fin r, (h k : ℝ) * lineTorusSeq a p bg.1 bg.2 j k)‖)
      Filter.atTop (nhds 0) := by
  have hα : Irrational (∑ k : Fin r, (h k : ℝ) * (a k / (p : ℝ))) :=
    irrational_sum_intCast_mul_div_of_irrational hp ha
  simp_rw [iSup_norm_avg_stdExp_lineTorusSeq_eq hα.ne_zero]
  exact Real.tendsto_iSup_norm_avg_stdExp_quadratic hα

/-- Uniform $o(m)$ Weyl estimate for `lineTorusSeq`: if $p \ge 1$, `a : Fin r → ℝ` is `ℚ`-linearly
independent with `1` outside its `ℚ`-span, and $h \ne 0$, then the $(\beta, \gamma)$-supremum of
$\bigl\|\sum_{j=1}^m e(\langle h, z_j \rangle)\bigr\|$ is $o(m)$ as $m \to \infty$. -/
theorem isLittleO_iSup_norm_sum_stdExp_lineTorusSeq {r p : ℕ} {a : Fin r → ℝ} {h : Fin r → ℤ}
    (hp : 1 ≤ p) (hli : LinearIndependent ℚ a) (h1 : (1 : ℝ) ∉ Submodule.span ℚ (Set.range a))
    (hh : h ≠ 0) :
    (fun m : ℕ ↦ ⨆ bg : ℝ × ℝ,
      ‖∑ j ∈ Finset.Icc 1 m,
        CircleMethod.stdExp (∑ k : Fin r, (h k : ℝ) * lineTorusSeq a p bg.1 bg.2 j k)‖)
      =o[Filter.atTop] (fun m : ℕ ↦ (m : ℝ)) :=
  isLittleO_iSup_norm_sum_stdExp_lineTorusSeq_of_irrational hp
    (irrational_sum_intCast_mul_of_linearIndependent hli h1 hh)

/-- Uniform convergence to $0$ of the $(\beta, \gamma)$-supremum of normalized Weyl averages
$\bigl\|\frac{1}{m} \sum_{j=1}^m e(\langle h, z_j \rangle)\bigr\|$ for `lineTorusSeq` when
$p \ge 1$, `a` is `ℚ`-linearly independent with `1` outside its `ℚ`-span, and $h \ne 0$. -/
theorem tendsto_iSup_norm_avg_stdExp_lineTorusSeq {r p : ℕ} {a : Fin r → ℝ} {h : Fin r → ℤ}
    (hp : 1 ≤ p) (hli : LinearIndependent ℚ a) (h1 : (1 : ℝ) ∉ Submodule.span ℚ (Set.range a))
    (hh : h ≠ 0) :
    Filter.Tendsto
      (fun m : ℕ ↦ ⨆ bg : ℝ × ℝ,
        ‖(1 / (m : ℝ) : ℂ) * ∑ j ∈ Finset.Icc 1 m,
          CircleMethod.stdExp (∑ k : Fin r, (h k : ℝ) * lineTorusSeq a p bg.1 bg.2 j k)‖)
      Filter.atTop (nhds 0) :=
  tendsto_iSup_norm_avg_stdExp_lineTorusSeq_of_irrational hp
    (irrational_sum_intCast_mul_of_linearIndependent hli h1 hh)

/-- Pointwise $o(m)$ Weyl estimate for `lineTorusSeq` at fixed line parameters
$\beta, \gamma \in \mathbb{R}$ when $p \ge 1$, `a` is `ℚ`-linearly independent with `1` outside its
`ℚ`-span, and $h \ne 0$. -/
theorem isLittleO_norm_sum_stdExp_lineTorusSeq {r p : ℕ} {a : Fin r → ℝ} {h : Fin r → ℤ}
    (hp : 1 ≤ p) (hli : LinearIndependent ℚ a) (h1 : (1 : ℝ) ∉ Submodule.span ℚ (Set.range a))
    (hh : h ≠ 0) (β γ : ℝ) :
    (fun m : ℕ ↦ ‖∑ j ∈ Finset.Icc 1 m,
      CircleMethod.stdExp (∑ k : Fin r, (h k : ℝ) * lineTorusSeq a p β γ j k)‖)
      =o[Filter.atTop] (fun m : ℕ ↦ (m : ℝ)) := by
  refine Asymptotics.IsBigO.trans_isLittleO ?_
    (isLittleO_iSup_norm_sum_stdExp_lineTorusSeq hp hli h1 hh)
  refine Asymptotics.IsBigO.of_bound 1 (Filter.Eventually.of_forall fun m ↦ ?_)
  have hle := le_ciSup (bddAbove_range_norm_sum_stdExp_lineTorusSeq a p h m) (β, γ)
  rw [one_mul, Real.norm_of_nonneg (norm_nonneg _),
    Real.norm_of_nonneg ((norm_nonneg _).trans hle)]
  exact hle

/-! ### 5. Uniform Discrepancy Bound `< 1 / p^r` and Box-Hitting in `[0, 1/p)^r` -/

/-- If $p \ge 1$ and every nonzero integer vector has irrational inner product with $a$, there
exists a threshold $m_0 \ge 1$ (independent of $\beta$ and $\gamma$) such that for every
$m \ge m_0$ and all $\beta, \gamma \in \mathbb{R}$, both the extreme and periodic sequence
discrepancies of the fractional parts of `lineTorusSeq a p β γ` are strictly smaller than
$1 / p^r$, and some term $j \in \{1, \dots, m\}$ lands in $[0, 1/p)^r$. -/
theorem exists_forall_seqExtremeDiscrepancy_lineTorusSeq_lt_of_irrational {r p : ℕ}
    {a : Fin r → ℝ} (hp : 1 ≤ p)
    (hairr : ∀ h : Fin r → ℤ, h ≠ 0 → Irrational (∑ k : Fin r, (h k : ℝ) * a k)) :
    ∃ m₀ : ℕ, 1 ≤ m₀ ∧ ∀ m : ℕ, m₀ ≤ m → ∀ β γ : ℝ,
      NumberTheory.Discrepancy.seqExtremeDiscrepancy
          (fun j k ↦ Int.fract (lineTorusSeq a p β γ j k)) m < 1 / (p : ℝ) ^ r ∧
        NumberTheory.Discrepancy.seqPeriodicDiscrepancy
          (fun j k ↦ Int.fract (lineTorusSeq a p β γ j k)) m < 1 / (p : ℝ) ^ r ∧
        ∃ j ∈ Finset.Icc 1 m,
          (fun k : Fin r ↦ Int.fract (lineTorusSeq a p β γ j k)) ∈
            NumberTheory.Discrepancy.axisBox 0 (fun _ : Fin r ↦ 1 / (p : ℝ)) := by
  have hp_pos : (0 : ℝ) < (p : ℝ) := Nat.cast_pos.mpr hp
  have hpr_pos : (0 : ℝ) < (p : ℝ) ^ r := pow_pos hp_pos r
  have hC_pos : (0 : ℝ) < NumberTheory.Discrepancy.erdosTuranConst r :=
    NumberTheory.Discrepancy.erdosTuranConst_pos r
  obtain ⟨N, hN_gt⟩ :=
    exists_nat_gt (2 * NumberTheory.Discrepancy.erdosTuranConst r * (p : ℝ) ^ r)
  have hN1 : 1 ≤ N := Nat.one_le_iff_ne_zero.mpr fun h0 ↦ by
    subst h0
    rw [Nat.cast_zero] at hN_gt
    linarith [mul_pos (mul_pos zero_lt_two hC_pos) hpr_pos]
  have hN_pos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr hN1
  have hN_term :
      NumberTheory.Discrepancy.erdosTuranConst r * (1 / (N : ℝ)) < 1 / (2 * (p : ℝ) ^ r) := by
    rw [mul_one_div, div_lt_div_iff₀ hN_pos (mul_pos zero_lt_two hpr_pos)]
    linarith
  set S : ℕ → ℝ := fun m ↦
    NumberTheory.Discrepancy.erdosTuranConst r *
      ∑ h ∈ NumberTheory.Discrepancy.erdosTuranFreqFinset r N,
        (1 / (NumberTheory.Discrepancy.erdosTuranWeight h : ℝ)) *
          (⨆ bg : ℝ × ℝ,
            ‖(1 / (m : ℝ) : ℂ) * ∑ j ∈ Finset.Icc 1 m,
              CircleMethod.stdExp (∑ k : Fin r, (h k : ℝ) * lineTorusSeq a p bg.1 bg.2 j k)‖)
  have hS_lim : Filter.Tendsto S Filter.atTop (nhds 0) := by
    suffices hsum : Filter.Tendsto
        (fun m : ℕ ↦ ∑ h ∈ NumberTheory.Discrepancy.erdosTuranFreqFinset r N,
          (1 / (NumberTheory.Discrepancy.erdosTuranWeight h : ℝ)) *
            (⨆ bg : ℝ × ℝ,
              ‖(1 / (m : ℝ) : ℂ) * ∑ j ∈ Finset.Icc 1 m,
                CircleMethod.stdExp (∑ k : Fin r, (h k : ℝ) * lineTorusSeq a p bg.1 bg.2 j k)‖))
        Filter.atTop (nhds 0) by
      simpa only [mul_zero] using hsum.const_mul (NumberTheory.Discrepancy.erdosTuranConst r)
    rw [show (0 : ℝ) =
        ∑ _ ∈ NumberTheory.Discrepancy.erdosTuranFreqFinset r N, (0 : ℝ) by simp]
    refine tendsto_finsetSum _ fun h hh ↦ ?_
    have hh_ne : h ≠ 0 := (NumberTheory.Discrepancy.mem_erdosTuranFreqFinset.mp hh).1
    simpa only [mul_zero] using
      (tendsto_iSup_norm_avg_stdExp_lineTorusSeq_of_irrational hp (hairr h hh_ne)).const_mul
        (1 / (NumberTheory.Discrepancy.erdosTuranWeight h : ℝ))
  have hhalf_pos : (0 : ℝ) < 1 / (2 * (p : ℝ) ^ r) :=
    div_pos one_pos (mul_pos zero_lt_two hpr_pos)
  obtain ⟨M, hM⟩ := Filter.eventually_atTop.mp ((tendsto_order.mp hS_lim).2 _ hhalf_pos)
  refine ⟨max M 1, le_max_right M 1, fun m hm β γ ↦ ?_⟩
  have hm1 : 1 ≤ m := le_of_max_le_right hm
  have hSm : S m < 1 / (2 * (p : ℝ) ^ r) := hM m (le_of_max_le_left hm)
  have hper_le_etk := seqPeriodicDiscrepancy_fract_lineTorusSeq_le_etk hm1 hN1 a p β γ
  have hetk_le :
      NumberTheory.Discrepancy.erdosTuranConst r *
        (1 / (N : ℝ) +
          ∑ h ∈ NumberTheory.Discrepancy.erdosTuranFreqFinset r N,
            (1 / (NumberTheory.Discrepancy.erdosTuranWeight h : ℝ)) *
              ‖(1 / (m : ℝ) : ℂ) *
                ∑ j ∈ Finset.Icc 1 m,
                  CircleMethod.stdExp (∑ k : Fin r, (h k : ℝ) * lineTorusSeq a p β γ j k)‖) ≤
      NumberTheory.Discrepancy.erdosTuranConst r * (1 / (N : ℝ)) + S m := by
    dsimp only [S]
    rw [mul_add]
    refine add_le_add le_rfl (mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun h _ ↦ ?_) hC_pos.le)
    exact mul_le_mul_of_nonneg_left
      (le_ciSup (bddAbove_range_norm_avg_stdExp_lineTorusSeq a p h m) (β, γ))
      (div_nonneg zero_le_one (Nat.cast_nonneg _))
  have hper_lt :
      NumberTheory.Discrepancy.seqPeriodicDiscrepancy
        (fun j k ↦ Int.fract (lineTorusSeq a p β γ j k)) m < 1 / (p : ℝ) ^ r := by
    calc NumberTheory.Discrepancy.seqPeriodicDiscrepancy
          (fun j k ↦ Int.fract (lineTorusSeq a p β γ j k)) m
      _ ≤ NumberTheory.Discrepancy.erdosTuranConst r * (1 / (N : ℝ)) + S m :=
        hper_le_etk.trans hetk_le
      _ < 1 / (2 * (p : ℝ) ^ r) + 1 / (2 * (p : ℝ) ^ r) := add_lt_add hN_term hSm
      _ = 1 / (p : ℝ) ^ r := by ring
  have hext_lt :
      NumberTheory.Discrepancy.seqExtremeDiscrepancy
        (fun j k ↦ Int.fract (lineTorusSeq a p β γ j k)) m < 1 / (p : ℝ) ^ r :=
    (NumberTheory.Discrepancy.seqExtremeDiscrepancy_le_periodic _ m).trans_lt hper_lt
  refine ⟨hext_lt, hper_lt, ?_⟩
  refine NumberTheory.Discrepancy.exists_mem_Icc_fract_mem_axisBox_of_seqExtremeDiscrepancy_lt
    hm1 (lineTorusSeq a p β γ) (fun _ ↦ le_rfl) (fun _ ↦ by positivity)
    (fun _ ↦ (div_le_one hp_pos).mpr (by exact_mod_cast hp)) ?_
  simpa only [Pi.zero_apply, sub_zero, Finset.prod_const, Finset.card_univ, Fintype.card_fin,
    one_div_pow] using hext_lt

/-- If $p \ge 1$ and `a : Fin r → ℝ` is `ℚ`-linearly independent with `1` outside its `ℚ`-span,
there exists a threshold $m_0 \ge 1$ (independent of $\beta$ and $\gamma$) such that for every
$m \ge m_0$ and all $\beta, \gamma \in \mathbb{R}$, both the extreme and periodic sequence
discrepancies of the fractional parts of `lineTorusSeq a p β γ` are strictly smaller than
$1 / p^r$, and some term $j \in \{1, \dots, m\}$ lands in $[0, 1/p)^r$. -/
theorem exists_forall_seqExtremeDiscrepancy_lineTorusSeq_lt {r p : ℕ} {a : Fin r → ℝ}
    (hp : 1 ≤ p) (hli : LinearIndependent ℚ a) (h1 : (1 : ℝ) ∉ Submodule.span ℚ (Set.range a)) :
    ∃ m₀ : ℕ, 1 ≤ m₀ ∧ ∀ m : ℕ, m₀ ≤ m → ∀ β γ : ℝ,
      NumberTheory.Discrepancy.seqExtremeDiscrepancy
          (fun j k ↦ Int.fract (lineTorusSeq a p β γ j k)) m < 1 / (p : ℝ) ^ r ∧
        NumberTheory.Discrepancy.seqPeriodicDiscrepancy
          (fun j k ↦ Int.fract (lineTorusSeq a p β γ j k)) m < 1 / (p : ℝ) ^ r ∧
        ∃ j ∈ Finset.Icc 1 m,
          (fun k : Fin r ↦ Int.fract (lineTorusSeq a p β γ j k)) ∈
            NumberTheory.Discrepancy.axisBox 0 (fun _ : Fin r ↦ 1 / (p : ℝ)) :=
  exists_forall_seqExtremeDiscrepancy_lineTorusSeq_lt_of_irrational hp
    fun _ hh ↦ irrational_sum_intCast_mul_of_linearIndependent hli h1 hh

/-- Existence of a progression length $m \ge 1$ (independent of $\beta$ and $\gamma$) such that for
all $\beta, \gamma \in \mathbb{R}$, both the extreme and periodic sequence discrepancies of the
fractional parts of `lineTorusSeq a p β γ` are strictly smaller than $1 / p^r$, and some term
$j \in \{1, \dots, m\}$ lands in $[0, 1/p)^r$. -/
theorem exists_seqExtremeDiscrepancy_lineTorusSeq_lt {r p : ℕ} {a : Fin r → ℝ}
    (hp : 1 ≤ p) (hli : LinearIndependent ℚ a) (h1 : (1 : ℝ) ∉ Submodule.span ℚ (Set.range a)) :
    ∃ m : ℕ, 1 ≤ m ∧ ∀ β γ : ℝ,
      NumberTheory.Discrepancy.seqExtremeDiscrepancy
          (fun j k ↦ Int.fract (lineTorusSeq a p β γ j k)) m < 1 / (p : ℝ) ^ r ∧
        NumberTheory.Discrepancy.seqPeriodicDiscrepancy
          (fun j k ↦ Int.fract (lineTorusSeq a p β γ j k)) m < 1 / (p : ℝ) ^ r ∧
        ∃ j ∈ Finset.Icc 1 m,
          (fun k : Fin r ↦ Int.fract (lineTorusSeq a p β γ j k)) ∈
            NumberTheory.Discrepancy.axisBox 0 (fun _ : Fin r ↦ 1 / (p : ℝ)) := by
  obtain ⟨m₀, hm₀, h⟩ := exists_forall_seqExtremeDiscrepancy_lineTorusSeq_lt hp hli h1
  exact ⟨m₀, hm₀, h m₀ le_rfl⟩

private lemma exists_forall_seqExtremeDiscrepancy_lineTorusSeq_sqrt_two_lt :
    ∃ m₀ : ℕ, 1 ≤ m₀ ∧ ∀ m : ℕ, m₀ ≤ m → ∀ β γ : ℝ,
      NumberTheory.Discrepancy.seqExtremeDiscrepancy
          (fun j k ↦ Int.fract (lineTorusSeq (fun _ : Fin 1 ↦ √2) 2 β γ j k)) m <
        1 / (2 : ℝ) ^ 1 ∧
        NumberTheory.Discrepancy.seqPeriodicDiscrepancy
          (fun j k ↦ Int.fract (lineTorusSeq (fun _ : Fin 1 ↦ √2) 2 β γ j k)) m <
        1 / (2 : ℝ) ^ 1 ∧
        ∃ j ∈ Finset.Icc 1 m,
          (fun k : Fin 1 ↦ Int.fract (lineTorusSeq (fun _ : Fin 1 ↦ √2) 2 β γ j k)) ∈
            NumberTheory.Discrepancy.axisBox 0 (fun _ : Fin 1 ↦ 1 / (2 : ℝ)) := by
  refine exists_forall_seqExtremeDiscrepancy_lineTorusSeq_lt_of_irrational (by omega) fun h hh ↦ ?_
  have h0 : h 0 ≠ 0 := fun hzero ↦ hh (funext fun k ↦ Subsingleton.elim k 0 ▸ hzero)
  rw [Fin.sum_univ_one]
  exact irrational_sqrt_two.intCast_mul h0

end Papers.arxiv_2406_07718
