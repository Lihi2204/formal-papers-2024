module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: K. Marimuthu, A. Jeeva, Nasir Ali,
   "Mittag-Leffler Poisson Distribution Series and Their Application to Univalent Functions",
   arXiv:2408.01466 (v1), https://arxiv.org/abs/2408.01466. Original paper copyright (c) 2024
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2408_01466.CoefficientCriteria

/-!
# Inclusion and Integral Operator Theorems for Mittag-Leffler Poisson Series

Formalizes Sections 2 and 3 of `arXiv:2408.01466v1`:

- **Series identities & class memberships** (`hasSum_linear_mlPoisson_tail`,
  `hasSum_quadratic_mlPoisson_tail`, `mlPoissonSeriesF_isInClassA`, `mlPoissonSeriesP_isInClassH`,
  `mlPoissonSeriesP_isInClassA`, `mlPoissonIntegralH_eq_add_tsum`,
  `mlPoissonIntegralG_eq_sub_tsum`).
- **Theorem 2.1** (`theorem_2_1`): Necessary and sufficient Mittag-Leffler inequality for
  $\mathcal{P}(p, u, v) \in \mathcal{S}(\delta, \eta, \tau)$ ($p, u \ge 1$, $v > 2$).
- **Theorem 2.2** (`theorem_2_2_repaired`, `counterexample_theorem_2_2_printed`): Repaired necessary
  and sufficient Mittag-Leffler inequality for
  $\mathcal{P}(p, u, v) \in \mathcal{R}(\delta, \eta, \tau)$ ($p, u \ge 1$, $v > 2$) and explicit
  counterexample to the duplicate $1/u^2$ factor in `main.tex:315-317`.
- **Theorem 2.3** (`theorem_2_3`): Sufficient Mittag-Leffler inequality for
  $\mathcal{F}(p, u, v) \in \mathcal{K}(\eta, \delta)$ ($p, u \ge 1$, $v > 2$).
- **Theorem 2.4** (`theorem_2_4_repaired`, `counterexample_theorem_2_4_printed`): Repaired
  sufficient Mittag-Leffler inequality for $\mathcal{F}(p, u, v) \in \mathcal{R}(\eta, \delta)$
  ($p, u \ge 1$, $v > 2$) and explicit counterexample to the duplicate $1/u^2$ factor in
  `main.tex:381-383`.
- **Theorems 3.1 & 3.2** (`theorem_3_1`, `theorem_3_2`): Necessary and sufficient condition for
  $\mathcal{G}(p, u, v) \in \mathcal{R}(\delta, \eta, \tau)$ and sufficient condition for
  $\mathcal{H}(p, u, v) \in \mathcal{R}(\eta, \delta)$ ($p, u \ge 1$, $v > 1$).

## Main declarations

- `theorem_2_1`, `theorem_2_2_repaired`, `counterexample_theorem_2_2_printed`, `theorem_2_3`,
  `theorem_2_4_repaired`, `counterexample_theorem_2_4_printed`: Main results of Section 2.
- `theorem_3_1`, `theorem_3_2`: Main integral operator results of Section 3.

## Source correspondence

* `main.tex` (`arXiv:2408.01466v1`):
  - Theorem 2.1 (`main.tex:235-244`): `theorem_2_1`.
  - Theorem 2.2 (`main.tex:312-320`): `theorem_2_2_repaired`, `counterexample_theorem_2_2_printed`.
  - Theorem 2.3 (`main.tex:367-376`): `theorem_2_3`.
  - Theorem 2.4 (`main.tex:378-387`): `theorem_2_4_repaired`, `counterexample_theorem_2_4_printed`.
  - Theorem 3.1 (`main.tex:395-399`): `theorem_3_1`.
  - Theorem 3.2 (`main.tex:421-426`): `theorem_3_2`.

## Formalization Notes

- In `main.tex:312` (Theorem 2.2) and `main.tex:395` (Theorem 3.1), the target class is printed as
  $\mathcal{R}(\delta, \eta, v)$ instead of $\mathcal{R}(\delta, \eta, \tau)$.
- In `main.tex:315-317` (Theorem 2.2) and `main.tex:381-383` (Theorem 2.4), factoring $1/u^2$ out of
  each summand left a duplicate $1/u^2$ prefactor outside the bracket. For $p = 1, u = 2, v = 3,
  \eta = 0$, the printed inequality holds at $\delta = 1, \tau = 1/16$ (Theorem 2.2) and
  $\delta = 1/19$ (Theorem 2.4), whereas $\mathcal{P}(1, 2, 3) \notin \mathcal{R}(1, 0, 1/16)$
  and $\mathcal{F}(1, 2, 3) \notin \mathcal{R}(0, 1/19)$ (`counterexample_theorem_2_2_printed`,
  `counterexample_theorem_2_4_printed`).
-/

public section

open Filter MeasureTheory Metric Set Topology
open scoped Real Topology

namespace Papers.arxiv_2408_01466

/-! ### Mittag-Leffler Tail Summation Identities -/

private lemma gamma_eq_sub_one_mul {x : ℝ} (hx : 1 < x) :
    Real.Gamma x = (x - 1) * Real.Gamma (x - 1) := by
  have hx0 : x - 1 ≠ 0 := by linarith
  have h := Real.Gamma_add_one hx0
  rwa [sub_add_cancel] at h

private lemma gamma_eq_sub_one_mul_sub_two_mul {x : ℝ} (hx : 2 < x) :
    Real.Gamma x = (x - 1) * (x - 2) * Real.Gamma (x - 2) := by
  rw [gamma_eq_sub_one_mul (by linarith), gamma_eq_sub_one_mul (by linarith), sub_sub,
    one_add_one_eq_two]
  ring

private lemma hasSum_mittagLeffler_tail {u w : ℝ} (hu : 0 < u) (p : ℝ) :
    HasSum (fun n : ℕ ↦ p ^ (n + 1) / Real.Gamma (u * ((n + 1 : ℕ) : ℝ) + w))
      (Real.mittagLeffler u w p - (Real.Gamma w)⁻¹) := by
  have h := (hasSum_nat_add_iff' 1 (f := fun m : ℕ ↦ p ^ m / Real.Gamma (u * (m : ℝ) + w))).mpr
    (Real.hasSum_mittagLeffler hu w p)
  simpa [Finset.sum_range_one] using h

private lemma hasSum_mul_sub_one_div_gamma {u v : ℝ} (hu : 0 < u) (hv : 1 < v) (p : ℝ) :
    HasSum (fun n : ℕ ↦
        (u * ((n + 1 : ℕ) : ℝ) + v - 1) * p ^ (n + 1) /
          Real.Gamma (u * ((n + 1 : ℕ) : ℝ) + v))
      (Real.mittagLeffler u (v - 1) p - (Real.Gamma (v - 1))⁻¹) := by
  refine (hasSum_mittagLeffler_tail hu (w := v - 1) p).congr_fun fun n ↦ ?_
  have hx : 1 < u * ((n + 1 : ℕ) : ℝ) + v := by
    have : 0 ≤ u * ((n + 1 : ℕ) : ℝ) := by positivity
    linarith
  have hne : u * ((n + 1 : ℕ) : ℝ) + v - 1 ≠ 0 := by linarith
  rw [gamma_eq_sub_one_mul hx]
  have hsub : u * ((n + 1 : ℕ) : ℝ) + v - 1 = u * ((n + 1 : ℕ) : ℝ) + (v - 1) := by ring
  rw [hsub]
  field_simp [hne]

private lemma hasSum_mul_sub_one_sub_two_div_gamma {u v : ℝ} (hu : 0 < u) (hv : 2 < v) (p : ℝ) :
    HasSum (fun n : ℕ ↦
        (u * ((n + 1 : ℕ) : ℝ) + v - 1) * (u * ((n + 1 : ℕ) : ℝ) + v - 2) * p ^ (n + 1) /
          Real.Gamma (u * ((n + 1 : ℕ) : ℝ) + v))
      (Real.mittagLeffler u (v - 2) p - (Real.Gamma (v - 2))⁻¹) := by
  refine (hasSum_mittagLeffler_tail hu (w := v - 2) p).congr_fun fun n ↦ ?_
  have hx : 2 < u * ((n + 1 : ℕ) : ℝ) + v := by
    have : 0 ≤ u * ((n + 1 : ℕ) : ℝ) := by positivity
    linarith
  have hne1 : u * ((n + 1 : ℕ) : ℝ) + v - 1 ≠ 0 := by linarith
  have hne2 : u * ((n + 1 : ℕ) : ℝ) + v - 2 ≠ 0 := by linarith
  rw [gamma_eq_sub_one_mul_sub_two_mul hx]
  have hsub : u * ((n + 1 : ℕ) : ℝ) + v - 2 = u * ((n + 1 : ℕ) : ℝ) + (v - 2) := by ring
  rw [hsub]
  field_simp [hne1, hne2]

/-- Linear Mittag-Leffler tail identity for $\sum_{n=0}^\infty \frac{(A(n+1)+B)p^{n+1}}
{\Gamma(u(n+1)+v)}$ when $u > 0$ and $v > 1$. -/
theorem hasSum_linear_mlPoisson_tail {u v : ℝ} (hu : 0 < u) (hv : 1 < v) (p A B : ℝ) :
    HasSum (fun n : ℕ ↦
        (A * ((n + 1 : ℕ) : ℝ) + B) * p ^ (n + 1) / Real.Gamma (u * ((n + 1 : ℕ) : ℝ) + v))
      ((A / u) * (Real.mittagLeffler u (v - 1) p - (Real.Gamma (v - 1))⁻¹) +
        ((A * (1 - v)) / u + B) * (Real.mittagLeffler u v p - (Real.Gamma v)⁻¹)) := by
  have h1 := (hasSum_mul_sub_one_div_gamma hu hv p).mul_left (A / u)
  have h0 := (hasSum_mittagLeffler_tail hu (w := v) p).mul_left ((A * (1 - v)) / u + B)
  refine (h1.add h0).congr_fun fun n ↦ ?_
  have hu0 : u ≠ 0 := hu.ne'
  field_simp [hu0]
  ring

/-- Quadratic Mittag-Leffler tail identity for $\sum_{n=0}^\infty \frac{(A(n+1)^2+B(n+1)+C)p^{n+1}}
{\Gamma(u(n+1)+v)}$ when $u > 0$ and $v > 2$. -/
theorem hasSum_quadratic_mlPoisson_tail {u v : ℝ} (hu : 0 < u) (hv : 2 < v) (p A B C : ℝ) :
    HasSum (fun n : ℕ ↦
        (A * ((n + 1 : ℕ) : ℝ) ^ 2 + B * ((n + 1 : ℕ) : ℝ) + C) * p ^ (n + 1) /
          Real.Gamma (u * ((n + 1 : ℕ) : ℝ) + v))
      ((A / u ^ 2) * (Real.mittagLeffler u (v - 2) p - (Real.Gamma (v - 2))⁻¹) +
        ((A * (3 - 2 * v)) / u ^ 2 + B / u) *
          (Real.mittagLeffler u (v - 1) p - (Real.Gamma (v - 1))⁻¹) +
        ((A * (1 - v) ^ 2) / u ^ 2 + (B * (1 - v)) / u + C) *
          (Real.mittagLeffler u v p - (Real.Gamma v)⁻¹)) := by
  have h2 := (hasSum_mul_sub_one_sub_two_div_gamma hu hv p).mul_left (A / u ^ 2)
  have h1 := (hasSum_mul_sub_one_div_gamma hu (by linarith) p).mul_left
    ((A * (3 - 2 * v)) / u ^ 2 + B / u)
  have h0 := (hasSum_mittagLeffler_tail hu (w := v) p).mul_left
    ((A * (1 - v) ^ 2) / u ^ 2 + (B * (1 - v)) / u + C)
  refine ((h2.add h1).add h0).congr_fun fun n ↦ ?_
  have hu0 : u ≠ 0 := hu.ne'
  field_simp [hu0]
  ring

/-! ### Series Convergence and Membership in $\mathcal{A}$ and $\mathcal{H}$ -/

private lemma summable_norm_mlPoisson_term {p u v : ℝ} (hp : 0 ≤ p) (hu : 0 < u) (hv : 0 < v)
    (z : ℂ) :
    Summable fun n : ℕ ↦ ‖(mlPoissonPMF p u v (n + 1) : ℂ) * z ^ (n + 2)‖ := by
  have hbase : Summable fun m : ℕ ↦
      (p * ‖z‖) ^ m / ‖Complex.Gamma ((u : ℂ) * (m : ℂ) + (v : ℂ))‖ := by
    have hα : 0 < ((u : ℂ)).re := by simpa using hu
    simpa using Complex.summable_pow_div_norm_Gamma hα (v : ℂ) (mul_nonneg hp (norm_nonneg z))
  have hshift := (summable_nat_add_iff 1).mpr hbase
  have hml_pos : 0 < Real.mittagLeffler u v p := Real.mittagLeffler_pos hu hv hp
  refine (hshift.mul_left ((Real.mittagLeffler u v p)⁻¹ * ‖z‖)).congr fun n ↦ ?_
  have harg_pos : 0 < u * ((n + 1 : ℕ) : ℝ) + v := by positivity
  have hG_norm : ‖Complex.Gamma ((u : ℂ) * ((n + 1 : ℕ) : ℂ) + (v : ℂ))‖ =
      Real.Gamma (u * ((n + 1 : ℕ) : ℝ) + v) := by
    have hc : ((u : ℂ) * ((n + 1 : ℕ) : ℂ) + (v : ℂ)) =
        ((u * ((n + 1 : ℕ) : ℝ) + v : ℝ) : ℂ) := by push_cast; rfl
    rw [hc, Complex.Gamma_ofReal, Complex.norm_real,
      Real.norm_of_nonneg (Real.Gamma_pos_of_pos harg_pos).le]
  rw [norm_mul, norm_pow, Complex.norm_real,
    Real.norm_of_nonneg (mlPoissonPMF_nonneg hp hu hv (n + 1)), mlPoissonPMF_def,
    hG_norm, mul_pow, pow_succ]
  field_simp [hml_pos.ne', (Real.Gamma_pos_of_pos harg_pos).ne']
  ring

/-- Taylor series expansion of `mlPoissonSeriesF p u v` on the unit disc. -/
theorem hasSum_mlPoissonSeriesF_sub {p u v : ℝ} (hp : 0 ≤ p) (hu : 0 < u) (hv : 0 < v)
    (z : ℂ) :
    HasSum (fun n : ℕ ↦ (mlPoissonCoeff p u v (n + 2) : ℂ) * z ^ (n + 2))
      (mlPoissonSeriesF p u v z - z) := by
  have hsum : Summable fun n : ℕ ↦ (mlPoissonPMF p u v (n + 1) : ℂ) * z ^ (n + 2) :=
    (summable_norm_mlPoisson_term hp hu hv z).of_norm
  have heq : mlPoissonSeriesF p u v z - z =
      ∑' n : ℕ, (mlPoissonPMF p u v (n + 1) : ℂ) * z ^ (n + 2) := by
    rw [mlPoissonSeriesF_def]; ring
  rw [heq]
  exact hsum.hasSum.congr_fun fun n ↦ by rw [mlPoissonCoeff_add_two]

/-- For $p \ge 0$ and $u, v > 0$, $\mathcal{F}(p, u, v)$ belongs to $\mathcal{A}$. -/
theorem mlPoissonSeriesF_isInClassA {p u v : ℝ} (hp : 0 ≤ p) (hu : 0 < u) (hv : 0 < v) :
    IsInClassA (mlPoissonSeriesF p u v) := by
  have hsub : ∀ z ∈ Metric.ball (0 : ℂ) 1,
      HasSum (fun n : ℕ ↦ ((-mlPoissonCoeff p u v (n + 2) : ℝ) : ℂ) * z ^ (n + 2))
        (z - mlPoissonSeriesF p u v z) := fun z _ ↦ by
    have h := (hasSum_mlPoissonSeriesF_sub hp hu hv z).neg
    have hsum_eq : -(mlPoissonSeriesF p u v z - z) = z - mlPoissonSeriesF p u v z := by ring
    rw [hsum_eq] at h
    exact h.congr_fun fun n ↦ by push_cast; ring
  exact (hasSum_sub_one_mul_of_hasSum_sub
    (c := fun m : ℕ ↦ ((-mlPoissonCoeff p u v m : ℝ) : ℂ)) hsub).1

/-- For $p \ge 0$ and $u, v > 0$, $\mathcal{P}(p, u, v)$ belongs to $\mathcal{H}$. -/
theorem mlPoissonSeriesP_isInClassH {p u v : ℝ} (hp : 0 ≤ p) (hu : 0 < u) (hv : 0 < v) :
    IsInClassH (mlPoissonSeriesP p u v) (mlPoissonCoeff p u v) := by
  refine ⟨mlPoissonCoeff_nonneg hp hu hv, fun z _ ↦ ?_⟩
  have h := hasSum_mlPoissonSeriesF_sub hp hu hv z
  have hsub : mlPoissonSeriesF p u v z - z = z - mlPoissonSeriesP p u v z := by
    rw [mlPoissonSeriesP_def]; ring
  rwa [hsub] at h

/-- For $p \ge 0$ and $u, v > 0$, $\mathcal{P}(p, u, v)$ belongs to $\mathcal{A}$. -/
theorem mlPoissonSeriesP_isInClassA {p u v : ℝ} (hp : 0 ≤ p) (hu : 0 < u) (hv : 0 < v) :
    IsInClassA (mlPoissonSeriesP p u v) :=
  (mlPoissonSeriesP_isInClassH hp hu hv).isInClassA

/-! ### Series Expansions of the Integral Operators $\mathcal{G}$ and $\mathcal{H}$ -/

private lemma dslope_mlPoissonSeriesF_eq {p u v : ℝ} (hp : 0 ≤ p) (hu : 0 < u) (hv : 0 < v)
    (w : ℂ) :
    dslope (mlPoissonSeriesF p u v) 0 w =
      1 + ∑' n : ℕ, (mlPoissonPMF p u v (n + 1) : ℂ) * w ^ (n + 1) := by
  obtain ⟨_, hf0, hdf0⟩ := isInClassA_iff.mp (mlPoissonSeriesF_isInClassA hp hu hv)
  by_cases hw : w = 0
  · subst hw
    rw [dslope_same, hdf0]
    simp
  · rw [dslope_of_ne _ hw, slope_def_field, hf0, sub_zero, sub_zero]
    have hsum : Summable fun n : ℕ ↦ (mlPoissonPMF p u v (n + 1) : ℂ) * w ^ (n + 1) := by
      have h1 := (summable_norm_mlPoisson_term hp hu hv w).mul_left ‖w‖⁻¹
      refine (h1.congr fun n ↦ ?_).of_norm
      rw [norm_mul, norm_pow, norm_mul, norm_pow, pow_succ']
      field_simp [(norm_pos_iff.mpr hw).ne']
    have hts : mlPoissonSeriesF p u v w =
        w * (1 + ∑' n : ℕ, (mlPoissonPMF p u v (n + 1) : ℂ) * w ^ (n + 1)) := by
      rw [mlPoissonSeriesF_def, mul_add, mul_one, ← tsum_mul_left]
      refine congrArg (w + ·) (congrArg (tsum (α := ℂ) (β := ℕ)) (funext fun n ↦ ?_))
      rw [pow_succ']; ring
    rw [hts]
    field_simp [hw]

private lemma continuousOn_dslope_mlPoissonSeriesF_mul {p u v : ℝ} (hp : 0 ≤ p) (hu : 0 < u)
    (hv : 0 < v) {z : ℂ} (hz : z ∈ Metric.ball (0 : ℂ) 1) :
    ContinuousOn (fun t : ℝ ↦ dslope (mlPoissonSeriesF p u v) 0 ((t : ℂ) * z) * z)
      (Set.uIcc 0 1) := by
  have hsum1 : Summable fun n : ℕ ↦ mlPoissonPMF p u v (n + 1) := by
    refine (summable_norm_mlPoisson_term hp hu hv 1).congr fun n ↦ ?_
    simp [Complex.norm_real, Real.norm_of_nonneg (mlPoissonPMF_nonneg hp hu hv (n + 1))]
  have hcont_tsum : ContinuousOn
      (fun t : ℝ ↦ ∑' n : ℕ, (mlPoissonPMF p u v (n + 1) : ℂ) * ((t : ℂ) * z) ^ (n + 1))
      (Set.Icc 0 1) := by
    refine continuousOn_tsum (fun n ↦ (continuous_const.mul
      ((Complex.continuous_ofReal.mul continuous_const).pow (n + 1))).continuousOn)
      hsum1 fun n t ht ↦ ?_
    rw [norm_mul, Complex.norm_real,
      Real.norm_of_nonneg (mlPoissonPMF_nonneg hp hu hv (n + 1)), norm_pow, norm_mul,
      Complex.norm_real, Real.norm_of_nonneg ht.1]
    rw [Metric.mem_ball, dist_zero_right] at hz
    have htz_le : t * ‖z‖ ≤ 1 := by nlinarith [ht.1, ht.2, norm_nonneg z]
    exact mul_le_of_le_one_right (mlPoissonPMF_nonneg hp hu hv _)
      (pow_le_one₀ (mul_nonneg ht.1 (norm_nonneg z)) htz_le)
  have heq : (fun t : ℝ ↦ dslope (mlPoissonSeriesF p u v) 0 ((t : ℂ) * z) * z) =
      fun t : ℝ ↦ (1 + ∑' n : ℕ, (mlPoissonPMF p u v (n + 1) : ℂ) *
        ((t : ℂ) * z) ^ (n + 1)) * z :=
    funext fun t ↦ by rw [dslope_mlPoissonSeriesF_eq hp hu hv]
  rw [heq, Set.uIcc_of_le zero_le_one]
  exact (continuousOn_const.add hcont_tsum).mul continuousOn_const

/-- Power series expansion of
$\mathcal{H}(p, u, v)(z) = \int_0^z \frac{\mathcal{F}(p,u,v)(t)}{t}\,dt$
on `Metric.ball (0 : ℂ) 1`. -/
theorem mlPoissonIntegralH_eq_add_tsum {p u v : ℝ} (hp : 0 ≤ p) (hu : 0 < u) (hv : 0 < v)
    {z : ℂ} (hz : z ∈ Metric.ball (0 : ℂ) 1) :
    mlPoissonIntegralH p u v z =
      z + ∑' n : ℕ, ((mlPoissonPMF p u v (n + 1) / ((n + 2 : ℕ) : ℝ) : ℝ) : ℂ) * z ^ (n + 2) := by
  let μ : Measure ℝ := volume.restrict (Set.Ioc (0 : ℝ) 1)
  let F : ℕ → ℝ → ℂ := fun n t ↦
    ((mlPoissonPMF p u v (n + 1) : ℂ) * z ^ (n + 2)) * (t : ℂ) ^ (n + 1)
  let bound : ℕ → ℝ → ℝ := fun n _ ↦ mlPoissonPMF p u v (n + 1) * ‖z‖ ^ (n + 2)
  have hsum_b : Summable fun n : ℕ ↦ mlPoissonPMF p u v (n + 1) * ‖z‖ ^ (n + 2) := by
    refine (summable_norm_mlPoisson_term hp hu hv z).congr fun n ↦ ?_
    rw [norm_mul, Complex.norm_real,
      Real.norm_of_nonneg (mlPoissonPMF_nonneg hp hu hv (n + 1)), norm_pow]
  have hF_meas : ∀ n : ℕ, AEStronglyMeasurable (F n) μ := fun n ↦
    (continuous_const.mul (Complex.continuous_ofReal.pow (n + 1))).aestronglyMeasurable
  have h_bound : ∀ n : ℕ, ∀ᵐ t ∂μ, ‖F n t‖ ≤ bound n t := fun n ↦ by
    filter_upwards [ae_restrict_mem measurableSet_Ioc] with t ht
    dsimp only [F, bound]
    rw [norm_mul, norm_mul, Complex.norm_real,
      Real.norm_of_nonneg (mlPoissonPMF_nonneg hp hu hv (n + 1)), norm_pow, norm_pow,
      Complex.norm_real, Real.norm_of_nonneg ht.1.le]
    exact mul_le_of_le_one_right (mul_nonneg (mlPoissonPMF_nonneg hp hu hv _)
      (pow_nonneg (norm_nonneg z) _)) (pow_le_one₀ ht.1.le ht.2)
  have h_lim : ∀ᵐ t ∂μ,
      HasSum (fun n : ℕ ↦ F n t) (dslope (mlPoissonSeriesF p u v) 0 ((t : ℂ) * z) * z - z) := by
    filter_upwards [ae_restrict_mem measurableSet_Ioc] with t ht
    have hsum_t : Summable fun n : ℕ ↦ F n t :=
      Summable.of_norm_bounded hsum_b fun n ↦ by
        dsimp only [F]
        rw [norm_mul, norm_mul, Complex.norm_real,
          Real.norm_of_nonneg (mlPoissonPMF_nonneg hp hu hv (n + 1)), norm_pow, norm_pow,
          Complex.norm_real, Real.norm_of_nonneg ht.1.le]
        exact mul_le_of_le_one_right (mul_nonneg (mlPoissonPMF_nonneg hp hu hv _)
          (pow_nonneg (norm_nonneg z) _)) (pow_le_one₀ ht.1.le ht.2)
    have heq : dslope (mlPoissonSeriesF p u v) 0 ((t : ℂ) * z) * z - z = ∑' n : ℕ, F n t := by
      rw [dslope_mlPoissonSeriesF_eq hp hu hv ((t : ℂ) * z), add_mul, one_mul, add_sub_cancel_left,
        ← tsum_mul_right]
      congr 1; ext n; dsimp only [F]; rw [mul_pow, pow_succ']; ring
    rw [heq]
    exact hsum_t.hasSum
  have hdom := MeasureTheory.hasSum_integral_of_dominated_convergence bound hF_meas h_bound
    (ae_of_all _ fun _ ↦ hsum_b)
    (integrableOn_const (C := ∑' n : ℕ, mlPoissonPMF p u v (n + 1) * ‖z‖ ^ (n + 2))
      (hs := measure_Ioc_lt_top.ne)) h_lim
  have hint_z : (∫ _t : ℝ in (0 : ℝ)..1, z) = z := by simp
  have hint_sub : (∫ t : ℝ in (0 : ℝ)..1,
      (dslope (mlPoissonSeriesF p u v) 0 ((t : ℂ) * z) * z - z)) =
      mlPoissonIntegralH p u v z - z := by
    rw [mlPoissonIntegralH_def,
      intervalIntegral.integral_sub
        (continuousOn_dslope_mlPoissonSeriesF_mul hp hu hv hz).intervalIntegrable
        (continuous_const.intervalIntegrable _ _), hint_z]
  have hint_term : ∀ n : ℕ, (∫ t : ℝ in Set.Ioc (0 : ℝ) 1, F n t) =
      ((mlPoissonPMF p u v (n + 1) / ((n + 2 : ℕ) : ℝ) : ℝ) : ℂ) * z ^ (n + 2) := fun n ↦ by
    rw [← intervalIntegral.integral_of_le zero_le_one]
    dsimp only [F]
    rw [intervalIntegral.integral_const_mul]
    have hp_eq : (fun t : ℝ ↦ (t : ℂ) ^ (n + 1)) = fun t : ℝ ↦ ((t ^ (n + 1) : ℝ) : ℂ) :=
      funext fun t ↦ by push_cast; rfl
    rw [hp_eq, intervalIntegral.integral_ofReal, integral_pow]
    simp only [one_pow, Nat.cast_add, Nat.cast_ofNat]
    push_cast
    ring
  dsimp only [μ] at hdom
  rw [← intervalIntegral.integral_of_le zero_le_one, hint_sub] at hdom
  have hts := hdom.tsum_eq
  simp_rw [hint_term] at hts
  linear_combination -hts

/-- Power series expansion of
$\mathcal{G}(p, u, v)(z) = \int_0^z \frac{\mathcal{P}(p,u,v)(t)}{t}\,dt$
on `Metric.ball (0 : ℂ) 1`. -/
theorem mlPoissonIntegralG_eq_sub_tsum {p u v : ℝ} (hp : 0 ≤ p) (hu : 0 < u) (hv : 0 < v)
    {z : ℂ} (hz : z ∈ Metric.ball (0 : ℂ) 1) :
    mlPoissonIntegralG p u v z =
      z - ∑' n : ℕ, ((mlPoissonPMF p u v (n + 1) / ((n + 2 : ℕ) : ℝ) : ℝ) : ℂ) * z ^ (n + 2) := by
  obtain ⟨_, hf0, hdf0⟩ := isInClassA_iff.mp (mlPoissonSeriesF_isInClassA hp hu hv)
  obtain ⟨-, hp0', hdp0⟩ := isInClassA_iff.mp (mlPoissonSeriesP_isInClassA hp hu hv)
  have hdslope : ∀ t : ℝ, dslope (mlPoissonSeriesP p u v) 0 ((t : ℂ) * z) * z =
      2 * z - dslope (mlPoissonSeriesF p u v) 0 ((t : ℂ) * z) * z := fun t ↦ by
    by_cases htz : (t : ℂ) * z = 0
    · rw [htz, dslope_same, dslope_same, hdp0, hdf0]; ring
    · have ht0 : (t : ℂ) ≠ 0 := left_ne_zero_of_mul htz
      rw [dslope_of_ne _ htz, dslope_of_ne _ htz, slope_def_field, slope_def_field,
        hp0', hf0, sub_zero, sub_zero, mlPoissonSeriesP_def]
      field_simp [htz, ht0]
      ring
  rw [mlPoissonIntegralG_def]
  simp_rw [hdslope]
  rw [intervalIntegral.integral_sub (continuous_const.intervalIntegrable _ _)
    (continuousOn_dslope_mlPoissonSeriesF_mul hp hu hv hz).intervalIntegrable]
  simp only [intervalIntegral.integral_const, sub_zero, one_smul]
  change 2 * z - mlPoissonIntegralH p u v z = _
  rw [mlPoissonIntegralH_eq_add_tsum hp hu hv hz]
  ring

/-! ### Section 2: Main Theorems 2.1, 2.2, 2.3, and 2.4 -/

/-- **Theorem 2.1** (`main.tex:235-244`): Let $p, u \ge 1$ and $v > 2$. Then
$\mathcal{P}(p, u, v) \in \mathcal{S}(\delta, \eta, \tau)$ if and only if
$$\frac{1}{u^2 E_{u,v}(p)}\Big[\eta\big(E_{u,v-2}(p) - (\Gamma(v-2))^{-1}\big)
  + \big((3-2v)\eta + u(1+\eta\tau|\delta|)\big)\big(E_{u,v-1}(p) - (\Gamma(v-1))^{-1}\big)
  + \big(\eta(1-v)^2 + u(1+\eta\tau|\delta|)(1-v) + u^2\tau|\delta|\big)
    \big(E_{u,v}(p) - (\Gamma(v))^{-1}\big)\Big] \le \tau|\delta|.$$ -/
theorem theorem_2_1 {δ : ℂ} {η τ p u v : ℝ}
    (hδ : δ ≠ 0) (hτ0 : 0 < τ) (hτ1 : τ ≤ 1) (hη0 : 0 ≤ η) (hη1 : η ≤ 1)
    (hp : 1 ≤ p) (hu : 1 ≤ u) (hv : 2 < v) :
    IsClassS δ η τ (mlPoissonSeriesP p u v) ↔
      (1 / (u ^ 2 * Real.mittagLeffler u v p)) *
        (η * (Real.mittagLeffler u (v - 2) p - (Real.Gamma (v - 2))⁻¹) +
          ((3 - 2 * v) * η + u * (1 + η * τ * ‖δ‖)) *
            (Real.mittagLeffler u (v - 1) p - (Real.Gamma (v - 1))⁻¹) +
          (η * (1 - v) ^ 2 + u * (1 + η * τ * ‖δ‖) * (1 - v) + u ^ 2 * τ * ‖δ‖) *
            (Real.mittagLeffler u v p - (Real.Gamma v)⁻¹)) ≤ τ * ‖δ‖ := by
  have hp0 : 0 ≤ p := by linarith
  have hu0 : 0 < u := by linarith
  have hv0 : 0 < v := by linarith
  have hml : 0 < Real.mittagLeffler u v p := Real.mittagLeffler_pos hu0 hv0 hp0
  have hquad := (hasSum_quadratic_mlPoisson_tail hu0 hv p η (η * τ * ‖δ‖ + 1) (τ * ‖δ‖)).mul_left
    (Real.mittagLeffler u v p)⁻¹
  have hcongr : (fun n : ℕ ↦
      (η * ((n + 1 : ℕ) : ℝ) + 1) *
        (((n + 2 : ℕ) : ℝ) + τ * ‖δ‖ - 1) * mlPoissonCoeff p u v (n + 2)) =
      fun n : ℕ ↦ (Real.mittagLeffler u v p)⁻¹ *
        ((η * ((n + 1 : ℕ) : ℝ) ^ 2 + (η * τ * ‖δ‖ + 1) * ((n + 1 : ℕ) : ℝ) + τ * ‖δ‖) *
          p ^ (n + 1) / Real.Gamma (u * ((n + 1 : ℕ) : ℝ) + v)) := by
    ext n
    rw [mlPoissonCoeff_add_two, mlPoissonPMF_def]
    push_cast
    field_simp [hml.ne']
    ring
  rw [isClassS_iff_tsum_le hδ hτ0 hτ1 hη0 hη1 (mlPoissonSeriesP_isInClassH hp0 hu0 hv0), hcongr]
  refine ⟨fun ⟨_, hle⟩ ↦ ?_, fun hle ↦ ⟨hquad.summable, ?_⟩⟩
  · rw [hquad.tsum_eq] at hle
    convert hle using 1
    field_simp [hu0.ne', hml.ne']
    ring
  · rw [hquad.tsum_eq]
    convert hle using 1
    field_simp [hu0.ne', hml.ne']
    ring

/-- **Theorem 2.2** (repaired, `main.tex:312-320`): Let $p, u \ge 1$ and $v > 2$. Then
$\mathcal{P}(p, u, v) \in \mathcal{R}(\delta, \eta, \tau)$ if and only if
$$\frac{1}{u^2 E_{u,v}(p)}\Big[\eta\big(E_{u,v-2}(p) - (\Gamma(v-2))^{-1}\big)
  + \big(\eta(3-2v) + u(\eta+1)\big)\big(E_{u,v-1}(p) - (\Gamma(v-1))^{-1}\big)
  + \big(\eta(1-v)^2 + u(\eta+1)(1-v) + u^2\big)
    \big(E_{u,v}(p) - (\Gamma(v))^{-1}\big)\Big] \le \tau|\delta|.$$ -/
theorem theorem_2_2_repaired {δ : ℂ} {η τ p u v : ℝ}
    (hδ : δ ≠ 0) (hτ0 : 0 < τ) (hτ1 : τ ≤ 1) (hη0 : 0 ≤ η) (hη1 : η ≤ 1)
    (hp : 1 ≤ p) (hu : 1 ≤ u) (hv : 2 < v) :
    IsClassR δ η τ (mlPoissonSeriesP p u v) ↔
      (1 / (u ^ 2 * Real.mittagLeffler u v p)) *
        (η * (Real.mittagLeffler u (v - 2) p - (Real.Gamma (v - 2))⁻¹) +
          (η * (3 - 2 * v) + u * (η + 1)) *
            (Real.mittagLeffler u (v - 1) p - (Real.Gamma (v - 1))⁻¹) +
          (η * (1 - v) ^ 2 + u * (η + 1) * (1 - v) + u ^ 2) *
            (Real.mittagLeffler u v p - (Real.Gamma v)⁻¹)) ≤ τ * ‖δ‖ := by
  have hp0 : 0 ≤ p := by linarith
  have hu0 : 0 < u := by linarith
  have hv0 : 0 < v := by linarith
  have hml : 0 < Real.mittagLeffler u v p := Real.mittagLeffler_pos hu0 hv0 hp0
  have hquad := (hasSum_quadratic_mlPoisson_tail hu0 hv p η (η + 1) 1).mul_left
    (Real.mittagLeffler u v p)⁻¹
  have hcongr : (fun n : ℕ ↦
      ((n + 2 : ℕ) : ℝ) * (η * ((n + 1 : ℕ) : ℝ) + 1) * mlPoissonCoeff p u v (n + 2)) =
      fun n : ℕ ↦ (Real.mittagLeffler u v p)⁻¹ *
        ((η * ((n + 1 : ℕ) : ℝ) ^ 2 + (η + 1) * ((n + 1 : ℕ) : ℝ) + 1) *
          p ^ (n + 1) / Real.Gamma (u * ((n + 1 : ℕ) : ℝ) + v)) := by
    ext n
    rw [mlPoissonCoeff_add_two, mlPoissonPMF_def]
    push_cast
    field_simp [hml.ne']
    ring
  rw [isClassR_iff_tsum_le hδ hτ0 hτ1 hη0 hη1 (mlPoissonSeriesP_isInClassH hp0 hu0 hv0), hcongr]
  refine ⟨fun ⟨_, hle⟩ ↦ ?_, fun hle ↦ ⟨hquad.summable, ?_⟩⟩
  · rw [hquad.tsum_eq] at hle
    convert hle using 1
    field_simp [hu0.ne', hml.ne']
  · rw [hquad.tsum_eq]
    convert hle using 1
    field_simp [hu0.ne', hml.ne']

/-- **Theorem 2.3** (`main.tex:367-376`): Let $p, u \ge 1$ and $v > 2$. A sufficient condition for
$\mathcal{F}(p, u, v) \in \mathcal{K}(\eta, \delta)$ is
$$\frac{2}{E_{u,v}(p)}\Big[\frac{\eta}{u^2}\big(E_{u,v-2}(p) - (\Gamma(v-2))^{-1}\big)
  + \Big(\frac{\eta(3-2v)}{u^2} + \frac{1+\eta|\delta|}{u}\Big)
    \big(E_{u,v-1}(p) - (\Gamma(v-1))^{-1}\big)
  + \Big(\frac{\eta(1-v)^2}{u^2} + \frac{(1+\eta|\delta|)(1-v)}{u} + |\delta|\Big)
    \big(E_{u,v}(p) - (\Gamma(v))^{-1}\big)\Big] \le 2|\delta|.$$ -/
theorem theorem_2_3 {δ : ℂ} {η p u v : ℝ}
    (hδ : δ ≠ 0) (hη0 : 0 ≤ η) (hη1 : η ≤ 1) (hp : 1 ≤ p) (hu : 1 ≤ u) (hv : 2 < v)
    (hle : (2 / Real.mittagLeffler u v p) *
      ((η / u ^ 2) * (Real.mittagLeffler u (v - 2) p - (Real.Gamma (v - 2))⁻¹) +
        ((η * (3 - 2 * v)) / u ^ 2 + (1 + η * ‖δ‖) / u) *
          (Real.mittagLeffler u (v - 1) p - (Real.Gamma (v - 1))⁻¹) +
        ((η * (1 - v) ^ 2) / u ^ 2 + ((1 + η * ‖δ‖) * (1 - v)) / u + ‖δ‖) *
          (Real.mittagLeffler u v p - (Real.Gamma v)⁻¹)) ≤ 2 * ‖δ‖) :
    IsClassK η δ (mlPoissonSeriesF p u v) := by
  have hp0 : 0 ≤ p := by linarith
  have hu0 : 0 < u := by linarith
  have hv0 : 0 < v := by linarith
  have hml : 0 < Real.mittagLeffler u v p := Real.mittagLeffler_pos hu0 hv0 hp0
  have hquad :=
    (hasSum_quadratic_mlPoisson_tail hu0 hv p (2 * η) (2 * (η * ‖δ‖ + 1)) (2 * ‖δ‖)).mul_left
      (Real.mittagLeffler u v p)⁻¹
  let w : ℕ → ℝ := fun n ↦
    (η * ((n + 1 : ℕ) : ℝ) + 1) *
      (((n + 1 : ℕ) : ℝ) + ‖2 * δ + ((n + 1 : ℕ) : ℂ)‖) * mlPoissonCoeff p u v (n + 2)
  let W : ℕ → ℝ := fun n ↦
    (Real.mittagLeffler u v p)⁻¹ *
      (((2 * η) * ((n + 1 : ℕ) : ℝ) ^ 2 + (2 * (η * ‖δ‖ + 1)) * ((n + 1 : ℕ) : ℝ) + 2 * ‖δ‖) *
        p ^ (n + 1) / Real.Gamma (u * ((n + 1 : ℕ) : ℝ) + v))
  have hw0 : ∀ n : ℕ, 0 ≤ w n := fun n ↦
    mul_nonneg (mul_nonneg (by positivity) (by positivity))
      (mlPoissonCoeff_nonneg hp0 hu0 hv0 (n + 2))
  have hw_le_W : ∀ n : ℕ, w n ≤ W n := fun n ↦ by
    have htri : ((n + 1 : ℕ) : ℝ) + ‖2 * δ + ((n + 1 : ℕ) : ℂ)‖ ≤
        2 * ‖δ‖ + 2 * ((n + 1 : ℕ) : ℝ) := by
      have h1 := norm_add_le (2 * δ) ((n + 1 : ℕ) : ℂ)
      rw [norm_mul, Complex.norm_ofNat, Complex.norm_natCast] at h1
      linarith
    have hW_eq : W n = (η * ((n + 1 : ℕ) : ℝ) + 1) *
        (2 * ‖δ‖ + 2 * ((n + 1 : ℕ) : ℝ)) * mlPoissonCoeff p u v (n + 2) := by
      dsimp only [W]
      rw [mlPoissonCoeff_add_two, mlPoissonPMF_def]
      field_simp [hml.ne']
      ring
    rw [hW_eq]
    dsimp only [w]
    exact mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left htri (by positivity))
      (mlPoissonCoeff_nonneg hp0 hu0 hv0 (n + 2))
  have hsum_w : Summable w := Summable.of_nonneg_of_le hw0 hw_le_W hquad.summable
  have hle_w : (∑' n : ℕ, w n) ≤ 2 * ‖δ‖ := by
    refine (Summable.tsum_le_tsum hw_le_W hsum_w hquad.summable).trans ?_
    rw [hquad.tsum_eq]
    convert hle using 1
    field_simp [hu0.ne', hml.ne']
    ring
  exact isClassK_of_hasSum_tsum_le hδ hη0 hη1 (mlPoissonCoeff_nonneg hp0 hu0 hv0)
    (fun z _ ↦ hasSum_mlPoissonSeriesF_sub hp0 hu0 hv0 z) hsum_w hle_w

/-- **Theorem 2.4** (repaired, `main.tex:378-387`): Let $p, u \ge 1$ and $v > 2$. A sufficient
condition for $\mathcal{F}(p, u, v) \in \mathcal{R}(\eta, \delta)$ is
$$\frac{1}{u^2 E_{u,v}(p)}\Big[\eta\big(E_{u,v-2}(p) - (\Gamma(v-2))^{-1}\big)
  + \big(\eta(3-2v) + u(\eta+1)\big)\big(E_{u,v-1}(p) - (\Gamma(v-1))^{-1}\big)
  + \big(\eta(1-v)^2 + u(\eta+1)(1-v) + u^2\big)
    \big(E_{u,v}(p) - (\Gamma(v))^{-1}\big)\Big] \le |\delta|.$$ -/
theorem theorem_2_4_repaired {δ : ℂ} {η p u v : ℝ}
    (hδ : δ ≠ 0) (hη0 : 0 ≤ η) (hη1 : η ≤ 1) (hp : 1 ≤ p) (hu : 1 ≤ u) (hv : 2 < v)
    (hle : (1 / (u ^ 2 * Real.mittagLeffler u v p)) *
      (η * (Real.mittagLeffler u (v - 2) p - (Real.Gamma (v - 2))⁻¹) +
        (η * (3 - 2 * v) + u * (η + 1)) *
          (Real.mittagLeffler u (v - 1) p - (Real.Gamma (v - 1))⁻¹) +
        (η * (1 - v) ^ 2 + u * (η + 1) * (1 - v) + u ^ 2) *
          (Real.mittagLeffler u v p - (Real.Gamma v)⁻¹)) ≤ ‖δ‖) :
    IsClassREta η δ (mlPoissonSeriesF p u v) := by
  have hp0 : 0 ≤ p := by linarith
  have hu0 : 0 < u := by linarith
  have hv0 : 0 < v := by linarith
  have hml : 0 < Real.mittagLeffler u v p := Real.mittagLeffler_pos hu0 hv0 hp0
  have hquad := (hasSum_quadratic_mlPoisson_tail hu0 hv p η (η + 1) 1).mul_left
    (Real.mittagLeffler u v p)⁻¹
  have hcongr : (fun n : ℕ ↦
      ((n + 2 : ℕ) : ℝ) * (η * ((n + 1 : ℕ) : ℝ) + 1) * mlPoissonCoeff p u v (n + 2)) =
      fun n : ℕ ↦ (Real.mittagLeffler u v p)⁻¹ *
        ((η * ((n + 1 : ℕ) : ℝ) ^ 2 + (η + 1) * ((n + 1 : ℕ) : ℝ) + 1) *
          p ^ (n + 1) / Real.Gamma (u * ((n + 1 : ℕ) : ℝ) + v)) := by
    ext n
    rw [mlPoissonCoeff_add_two, mlPoissonPMF_def]
    push_cast
    field_simp [hml.ne']
    ring
  have hsum : Summable fun n : ℕ ↦
      ((n + 2 : ℕ) : ℝ) * (η * ((n + 1 : ℕ) : ℝ) + 1) * mlPoissonCoeff p u v (n + 2) := by
    rw [hcongr]; exact hquad.summable
  have hle' : (∑' n : ℕ,
      ((n + 2 : ℕ) : ℝ) * (η * ((n + 1 : ℕ) : ℝ) + 1) * mlPoissonCoeff p u v (n + 2)) ≤ ‖δ‖ := by
    rw [hcongr, hquad.tsum_eq]
    convert hle using 1
    field_simp [hu0.ne', hml.ne']
  exact isClassREta_of_hasSum_tsum_le hδ hη0 hη1 (mlPoissonCoeff_nonneg hp0 hu0 hv0)
    (fun z _ ↦ hasSum_mlPoissonSeriesF_sub hp0 hu0 hv0 z) hsum hle'

/-! ### Explicit Counterexamples to Printed Theorems 2.2 and 2.4 -/

private lemma two_mul_add_two_factorial_ge (n : ℕ) : 2 * 4 ^ n ≤ (2 * n + 2).factorial := by
  induction n with
  | zero => decide
  | succ k ih =>
    have h1 : (2 * (k + 1) + 2).factorial =
        (2 * k + 4) * (2 * k + 3) * (2 * k + 2).factorial := by
      have : 2 * (k + 1) + 2 = (2 * k + 3) + 1 := by omega
      rw [this, Nat.factorial_succ, Nat.factorial_succ]
      ring
    have hstep : 4 ≤ (2 * k + 4) * (2 * k + 3) := by nlinarith
    calc 2 * 4 ^ (k + 1) = 4 * (2 * 4 ^ k) := by ring
      _ ≤ ((2 * k + 4) * (2 * k + 3)) * (2 * k + 2).factorial := Nat.mul_le_mul hstep ih
      _ = (2 * (k + 1) + 2).factorial := h1.symm

private lemma two_mul_add_three_factorial_ge (n : ℕ) : 6 * 4 ^ n ≤ (2 * n + 3).factorial := by
  induction n with
  | zero => decide
  | succ k ih =>
    have h1 : (2 * (k + 1) + 3).factorial =
        (2 * k + 5) * (2 * k + 4) * (2 * k + 3).factorial := by
      have : 2 * (k + 1) + 3 = (2 * k + 4) + 1 := by omega
      rw [this, Nat.factorial_succ, Nat.factorial_succ]
      ring
    have hstep : 4 ≤ (2 * k + 5) * (2 * k + 4) := by nlinarith
    calc 6 * 4 ^ (k + 1) = 4 * (6 * 4 ^ k) := by ring
      _ ≤ ((2 * k + 5) * (2 * k + 4)) * (2 * k + 3).factorial := Nat.mul_le_mul hstep ih
      _ = (2 * (k + 1) + 3).factorial := h1.symm

private lemma mittagLeffler_two_three_one_bounds :
    (13 / 24 : ℝ) ≤ Real.mittagLeffler 2 3 1 ∧ Real.mittagLeffler 2 3 1 ≤ 2 / 3 := by
  have hsum := Real.hasSum_mittagLeffler (by norm_num : (0 : ℝ) < 2) 3 1
  have hterm : ∀ n : ℕ, (1 : ℝ) ^ n / Real.Gamma (2 * (n : ℝ) + 3) =
      1 / ((2 * n + 2).factorial : ℝ) := fun n ↦ by
    have harg : 2 * (n : ℝ) + 3 = (((2 * n + 2) + 1 : ℕ) : ℝ) := by push_cast; ring
    rw [one_pow, harg, Nat.cast_add_one, Real.Gamma_nat_eq_factorial]
  have hgeom : HasSum (fun n : ℕ ↦ (1 / 2 : ℝ) * (1 / 4 : ℝ) ^ n) (2 / 3) := by
    have h := (hasSum_geometric_of_lt_one (by norm_num) (by norm_num : (1 / 4 : ℝ) < 1)).mul_left
      (1 / 2 : ℝ)
    convert h using 1
    norm_num
  refine ⟨?_, ?_⟩
  · have hpart := hsum.summable.sum_le_tsum (Finset.range 2) fun n _ ↦ by
      rw [hterm n]; positivity
    rw [Finset.sum_range_succ, Finset.sum_range_one, hterm 0, hterm 1, hsum.tsum_eq] at hpart
    norm_num at hpart
    exact hpart
  · rw [← hsum.tsum_eq, ← hgeom.tsum_eq]
    refine Summable.tsum_le_tsum (fun n ↦ ?_) hsum.summable hgeom.summable
    rw [hterm n]
    have hfac : (2 * 4 ^ n : ℝ) ≤ ((2 * n + 2).factorial : ℝ) := by
      exact_mod_cast two_mul_add_two_factorial_ge n
    have h4 : (4 : ℝ) ^ n ≠ 0 := by positivity
    have hpow4 : (1 / 4 : ℝ) ^ n = (4 ^ n : ℝ)⁻¹ := by rw [one_div, inv_pow]
    have hrew : (1 / 2 : ℝ) * (1 / 4 : ℝ) ^ n = 1 / (2 * (4 : ℝ) ^ n) := by
      rw [hpow4]; field_simp [h4]
    rw [hrew]
    exact one_div_le_one_div_of_le (by positivity) hfac

private lemma mittagLeffler_two_two_one_sub_one_le :
    Real.mittagLeffler 2 2 1 - (Real.Gamma 2)⁻¹ ≤ 2 / 9 := by
  have hsum := hasSum_mittagLeffler_tail (by norm_num : (0 : ℝ) < 2) (w := 2) 1
  have hterm : ∀ n : ℕ, (1 : ℝ) ^ (n + 1) / Real.Gamma (2 * ((n + 1 : ℕ) : ℝ) + 2) =
      1 / ((2 * n + 3).factorial : ℝ) := fun n ↦ by
    have harg : 2 * ((n + 1 : ℕ) : ℝ) + 2 = (((2 * n + 3) + 1 : ℕ) : ℝ) := by push_cast; ring
    rw [one_pow, harg, Nat.cast_add_one, Real.Gamma_nat_eq_factorial]
  have hgeom : HasSum (fun n : ℕ ↦ (1 / 6 : ℝ) * (1 / 4 : ℝ) ^ n) (2 / 9) := by
    have h := (hasSum_geometric_of_lt_one (by norm_num) (by norm_num : (1 / 4 : ℝ) < 1)).mul_left
      (1 / 6 : ℝ)
    convert h using 1
    norm_num
  rw [← hsum.tsum_eq, ← hgeom.tsum_eq]
  refine Summable.tsum_le_tsum (fun n ↦ ?_) hsum.summable hgeom.summable
  rw [hterm n]
  have hfac : (6 * 4 ^ n : ℝ) ≤ ((2 * n + 3).factorial : ℝ) := by
    exact_mod_cast two_mul_add_three_factorial_ge n
  have h4 : (4 : ℝ) ^ n ≠ 0 := by positivity
  have hpow4 : (1 / 4 : ℝ) ^ n = (4 ^ n : ℝ)⁻¹ := by rw [one_div, inv_pow]
  have hrew : (1 / 6 : ℝ) * (1 / 4 : ℝ) ^ n = 1 / (6 * (4 : ℝ) ^ n) := by
    rw [hpow4]; field_simp [h4]
  rw [hrew]
  exact one_div_le_one_div_of_le (by positivity) hfac

/-- **Counterexample to printed Theorem 2.2 (`main.tex:315-317`)**: At $p = 1$, $u = 2$, $v = 3$,
$\eta = 0$, $\delta = 1$, and $\tau = 1/16$, the printed inequality holds while
$\mathcal{P}(1, 2, 3) \notin \mathcal{R}(1, 0, 1/16)$. -/
theorem counterexample_theorem_2_2_printed :
    let p : ℝ := 1
    let u : ℝ := 2
    let v : ℝ := 3
    let η : ℝ := 0
    let δ : ℂ := 1
    let τ : ℝ := 1 / 16
    (1 / (u ^ 2 * Real.mittagLeffler u v p)) *
      ((η / u ^ 2) * (Real.mittagLeffler u (v - 2) p - (Real.Gamma (v - 2))⁻¹) +
        ((η * (3 - 2 * v) + u * (η + 1)) / u ^ 2) *
          (Real.mittagLeffler u (v - 1) p - (Real.Gamma (v - 1))⁻¹) +
        ((η * (1 - v) ^ 2) / u ^ 2 + ((η + 1) * (1 - v)) / u + 1) *
          (Real.mittagLeffler u v p - (Real.Gamma v)⁻¹)) ≤ τ * ‖δ‖ ∧
    ¬ IsClassR δ η τ (mlPoissonSeriesP p u v) := by
  dsimp only
  obtain ⟨hml_lo, hml_hi⟩ := mittagLeffler_two_three_one_bounds
  have hml22 := mittagLeffler_two_two_one_sub_one_le
  have hml22_pos : 0 ≤ Real.mittagLeffler 2 2 1 - (Real.Gamma 2)⁻¹ := by
    have hsum := hasSum_mittagLeffler_tail (by norm_num : (0 : ℝ) < 2) (w := 2) 1
    rw [← hsum.tsum_eq]
    exact tsum_nonneg fun n ↦ by
      have : 0 < Real.Gamma (2 * ((n + 1 : ℕ) : ℝ) + 2) := Real.Gamma_pos_of_pos (by positivity)
      positivity
  refine ⟨?_, fun hR ↦ ?_⟩
  · have hlhs : (1 / ((2 : ℝ) ^ 2 * Real.mittagLeffler 2 3 1)) *
        ((0 / (2 : ℝ) ^ 2) * (Real.mittagLeffler 2 (3 - 2) 1 - (Real.Gamma (3 - 2))⁻¹) +
          ((0 * (3 - 2 * 3) + 2 * (0 + 1)) / (2 : ℝ) ^ 2) *
            (Real.mittagLeffler 2 (3 - 1) 1 - (Real.Gamma (3 - 1))⁻¹) +
          ((0 * (1 - 3) ^ 2) / (2 : ℝ) ^ 2 + ((0 + 1) * (1 - 3)) / 2 + 1) *
            (Real.mittagLeffler 2 3 1 - (Real.Gamma 3)⁻¹)) =
        (Real.mittagLeffler 2 2 1 - (Real.Gamma 2)⁻¹) / (8 * Real.mittagLeffler 2 3 1) := by
      norm_num; ring
    rw [hlhs, norm_one, mul_one, div_le_iff₀ (by linarith)]
    linarith
  · rw [isClassR_iff_tsum_le one_ne_zero (by norm_num) (by norm_num) le_rfl zero_le_one
      (mlPoissonSeriesP_isInClassH zero_le_one (by norm_num) (by norm_num))] at hR
    obtain ⟨hsum, hle⟩ := hR
    have h0 := hsum.le_tsum 0 fun n _ ↦ by
      have := mlPoissonCoeff_nonneg zero_le_one (by norm_num : (0 : ℝ) < 2)
        (by norm_num : (0 : ℝ) < 3) (n + 2)
      positivity
    rw [mlPoissonCoeff_add_two, mlPoissonPMF_def] at h0
    have hG4 : Real.Gamma (2 * ((0 + 1 : ℕ) : ℝ) + 3) = 24 := by
      have : 2 * ((0 + 1 : ℕ) : ℝ) + 3 = ((4 + 1 : ℕ) : ℝ) := by norm_num
      rw [this, Nat.cast_add_one, Real.Gamma_nat_eq_factorial]
      norm_num
    rw [hG4] at h0
    norm_num at h0 hle
    have hml_pos : 0 < Real.mittagLeffler 2 3 1 := by linarith
    have h1 : 2 * (1 / 24 * (Real.mittagLeffler 2 3 1)⁻¹) ≤ 1 / 16 := le_trans h0 hle
    have hmul : (1 / 12 : ℝ) ≤ (1 / 16) * Real.mittagLeffler 2 3 1 := by
      calc (1 / 12 : ℝ) = (2 * (1 / 24 * (Real.mittagLeffler 2 3 1)⁻¹)) *
            Real.mittagLeffler 2 3 1 := by field_simp [hml_pos.ne']; norm_num
        _ ≤ (1 / 16) * Real.mittagLeffler 2 3 1 :=
            mul_le_mul_of_nonneg_right h1 hml_pos.le
    linarith

/-- **Counterexample to printed Theorem 2.4 (`main.tex:381-383`)**: At $p = 1$, $u = 2$, $v = 3$,
$\eta = 0$, and $\delta = 1/19$, the printed inequality holds while
$\mathcal{F}(1, 2, 3) \notin \mathcal{R}(0, 1/19)$ (witnessed at $z = -1/2 \in \mathbb{E}$). -/
theorem counterexample_theorem_2_4_printed :
    let p : ℝ := 1
    let u : ℝ := 2
    let v : ℝ := 3
    let η : ℝ := 0
    let δ : ℂ := 1 / 19
    (1 / (u ^ 2 * Real.mittagLeffler u v p)) *
      ((η / u ^ 2) * (Real.mittagLeffler u (v - 2) p - (Real.Gamma (v - 2))⁻¹) +
        ((η * (3 - 2 * v) + u * (η + 1)) / u ^ 2) *
          (Real.mittagLeffler u (v - 1) p - (Real.Gamma (v - 1))⁻¹) +
        ((η * (1 - v) ^ 2) / u ^ 2 + ((η + 1) * (1 - v)) / u + 1) *
          (Real.mittagLeffler u v p - (Real.Gamma v)⁻¹)) ≤ ‖δ‖ ∧
    ¬ IsClassREta η δ (mlPoissonSeriesF p u v) := by
  dsimp only
  obtain ⟨hml_lo, hml_hi⟩ := mittagLeffler_two_three_one_bounds
  have hml22 := mittagLeffler_two_two_one_sub_one_le
  have hml22_pos : 0 ≤ Real.mittagLeffler 2 2 1 - (Real.Gamma 2)⁻¹ := by
    have hsum := hasSum_mittagLeffler_tail (by norm_num : (0 : ℝ) < 2) (w := 2) 1
    rw [← hsum.tsum_eq]
    exact tsum_nonneg fun n ↦ by
      have : 0 < Real.Gamma (2 * ((n + 1 : ℕ) : ℝ) + 2) := Real.Gamma_pos_of_pos (by positivity)
      positivity
  have hδ_norm : ‖(1 / 19 : ℂ)‖ = 1 / 19 := by
    rw [one_div, norm_inv]
    norm_num
  refine ⟨?_, fun hR ↦ ?_⟩
  · have hlhs : (1 / ((2 : ℝ) ^ 2 * Real.mittagLeffler 2 3 1)) *
        ((0 / (2 : ℝ) ^ 2) * (Real.mittagLeffler 2 (3 - 2) 1 - (Real.Gamma (3 - 2))⁻¹) +
          ((0 * (3 - 2 * 3) + 2 * (0 + 1)) / (2 : ℝ) ^ 2) *
            (Real.mittagLeffler 2 (3 - 1) 1 - (Real.Gamma (3 - 1))⁻¹) +
          ((0 * (1 - 3) ^ 2) / (2 : ℝ) ^ 2 + ((0 + 1) * (1 - 3)) / 2 + 1) *
            (Real.mittagLeffler 2 3 1 - (Real.Gamma 3)⁻¹)) =
        (Real.mittagLeffler 2 2 1 - (Real.Gamma 2)⁻¹) / (8 * Real.mittagLeffler 2 3 1) := by
      norm_num; ring
    rw [hlhs, hδ_norm, div_le_iff₀ (by linarith)]
    linarith
  · obtain ⟨-, -, -, -, hre⟩ := isClassREta_def.mp hR
    have hz : ((-1 / 2 : ℝ) : ℂ) ∈ puncturedUnitDisc := by
      rw [mem_puncturedUnitDisc_iff, Complex.norm_real, Real.norm_eq_abs]; norm_num
    have hpos := hre _ hz
    simp only [Complex.ofReal_zero, zero_mul, add_zero] at hpos
    have hsub : ∀ z ∈ Metric.ball (0 : ℂ) 1,
        HasSum (fun n : ℕ ↦ ((-mlPoissonCoeff 1 2 3 (n + 2) : ℝ) : ℂ) * z ^ (n + 2))
          (z - mlPoissonSeriesF 1 2 3 z) := fun z _ ↦ by
      have h := (hasSum_mlPoissonSeriesF_sub (by norm_num : (0 : ℝ) ≤ 1)
        (by norm_num : (0 : ℝ) < 2) (by norm_num : (0 : ℝ) < 3) z).neg
      have hsum_eq : -(mlPoissonSeriesF 1 2 3 z - z) = z - mlPoissonSeriesF 1 2 3 z := by ring
      rw [hsum_eq] at h
      exact h.congr_fun fun n ↦ by push_cast; ring
    obtain ⟨-, hdf, -⟩ := hasSum_sub_one_mul_of_hasSum_sub
      (c := fun m : ℕ ↦ ((-mlPoissonCoeff 1 2 3 m : ℝ) : ℂ)) hsub
    have hzb : ((-1 / 2 : ℝ) : ℂ) ∈ Metric.ball (0 : ℂ) 1 :=
      (mem_ball_and_ne_zero_of_mem_puncturedUnitDisc hz).1
    have hd_r : HasSum (fun n : ℕ ↦
        ((n + 2 : ℕ) : ℝ) * mlPoissonCoeff 1 2 3 (n + 2) * (-1 / 2 : ℝ) ^ (n + 1))
        ((deriv (mlPoissonSeriesF 1 2 3) ((-1 / 2 : ℝ) : ℂ)).re - 1) := by
      have h1 := Complex.reCLM.hasSum ((hdf _ hzb).neg)
      have hre_eq : Complex.reCLM (-(1 - deriv (mlPoissonSeriesF 1 2 3) ((-1 / 2 : ℝ) : ℂ))) =
          (deriv (mlPoissonSeriesF 1 2 3) ((-1 / 2 : ℝ) : ℂ)).re - 1 := by
        change (-(1 - deriv (mlPoissonSeriesF 1 2 3) ((-1 / 2 : ℝ) : ℂ))).re = _
        simp
      rw [hre_eq] at h1
      refine h1.congr_fun fun n ↦ ?_
      rw [← Complex.ofReal_natCast, ← Complex.ofReal_pow, ← Complex.ofReal_mul,
        ← Complex.ofReal_mul, ← Complex.ofReal_neg, Complex.reCLM_apply, Complex.ofReal_re]
      ring
    have hsplit0 := (hasSum_nat_add_iff' 3 (f := fun n : ℕ ↦
      ((n + 2 : ℕ) : ℝ) * mlPoissonCoeff 1 2 3 (n + 2) * (-1 / 2 : ℝ) ^ (n + 1))).mpr hd_r
    have hsplit : HasSum (fun k : ℕ ↦
        ((k + 5 : ℕ) : ℝ) * mlPoissonCoeff 1 2 3 (k + 5) * (-1 / 2 : ℝ) ^ (k + 4))
        ((deriv (mlPoissonSeriesF 1 2 3) ((-1 / 2 : ℝ) : ℂ)).re - 1 -
          ∑ i ∈ Finset.range 3,
            ((i + 2 : ℕ) : ℝ) * mlPoissonCoeff 1 2 3 (i + 2) * (-1 / 2 : ℝ) ^ (i + 1)) := by
      refine hsplit0.congr_fun fun k ↦ ?_
      have hk5 : k + 3 + 2 = k + 5 := by omega
      have hk4 : k + 3 + 1 = k + 4 := by omega
      rw [hk5, hk4]
    have htail_le : (∑' k : ℕ, ((k + 5 : ℕ) : ℝ) * mlPoissonCoeff 1 2 3 (k + 5) *
        (-1 / 2 : ℝ) ^ (k + 4)) ≤ (1 / 10000) / Real.mittagLeffler 2 3 1 := by
      have hgeom : HasSum (fun k : ℕ ↦ ((1 / 13824 : ℝ) / Real.mittagLeffler 2 3 1) *
          (1 / 4 : ℝ) ^ k) ((1 / 10368) / Real.mittagLeffler 2 3 1) := by
        have h :=
          (hasSum_geometric_of_lt_one (by norm_num) (by norm_num : (1 / 4 : ℝ) < 1)).mul_left
            ((1 / 13824 : ℝ) / Real.mittagLeffler 2 3 1)
        convert h using 1
        ring
      refine (Summable.tsum_le_tsum (fun k ↦ ?_) hsplit.summable hgeom.summable).trans ?_
      · have hc_eq : mlPoissonCoeff 1 2 3 (k + 5) =
            1 / (Real.mittagLeffler 2 3 1 * ((2 * k + 10).factorial : ℝ)) := by
          have : k + 5 = (k + 3) + 2 := by omega
          rw [this, mlPoissonCoeff_add_two, mlPoissonPMF_def]
          have harg : 2 * (((k + 3) + 1 : ℕ) : ℝ) + 3 = (((2 * k + 10) + 1 : ℕ) : ℝ) := by
            push_cast; ring
          rw [one_pow, harg, Nat.cast_add_one, Real.Gamma_nat_eq_factorial]
        rw [hc_eq]
        have hbound1 : ((k + 5 : ℕ) : ℝ) * (1 / (Real.mittagLeffler 2 3 1 *
            ((2 * k + 10).factorial : ℝ))) * (-1 / 2 : ℝ) ^ (k + 4) ≤
            ((k + 5 : ℕ) : ℝ) * (1 / (Real.mittagLeffler 2 3 1 *
            ((2 * k + 10).factorial : ℝ))) * (1 / 2 : ℝ) ^ (k + 4) := by
          refine mul_le_mul_of_nonneg_left ?_ (by positivity)
          calc (-1 / 2 : ℝ) ^ (k + 4) ≤ |(-1 / 2 : ℝ) ^ (k + 4)| := le_abs_self _
            _ = |(-1 / 2 : ℝ)| ^ (k + 4) := abs_pow _ _
            _ = (1 / 2 : ℝ) ^ (k + 4) := by norm_num
        refine hbound1.trans ?_
        have hfac_step : (4320 * 4 ^ k : ℝ) ≤ ((2 * k + 10).factorial : ℝ) := by
          have hnat : 4320 * 4 ^ k ≤ (2 * k + 10).factorial := by
            have h1 : (2 * k + 6).factorial =
                (2 * k + 6) * (2 * k + 5) * (2 * k + 4) * (2 * k + 3).factorial := by
              rw [show 2 * k + 6 = (2 * k + 5) + 1 by omega, Nat.factorial_succ,
                show 2 * k + 5 = (2 * k + 4) + 1 by omega, Nat.factorial_succ,
                show 2 * k + 4 = (2 * k + 3) + 1 by omega, Nat.factorial_succ]
              ring
            have h2 := two_mul_add_three_factorial_ge k
            have ha : 6 ≤ 2 * k + 6 := by omega
            have hb : 5 ≤ 2 * k + 5 := by omega
            have hc : 4 ≤ 2 * k + 4 := by omega
            have hstep : 120 ≤ (2 * k + 6) * (2 * k + 5) * (2 * k + 4) :=
              Nat.mul_le_mul (Nat.mul_le_mul ha hb) hc
            have h6 : 720 * 4 ^ k ≤ (2 * k + 6).factorial := by
              rw [h1]
              calc 720 * 4 ^ k = 120 * (6 * 4 ^ k) := by ring
                _ ≤ 120 * (2 * k + 3).factorial := Nat.mul_le_mul_left 120 h2
                _ ≤ ((2 * k + 6) * (2 * k + 5) * (2 * k + 4)) * (2 * k + 3).factorial :=
                    Nat.mul_le_mul_right _ hstep
            have h7 : 4320 * 4 ^ k ≤ (2 * k + 7).factorial := by
              rw [show 2 * k + 7 = (2 * k + 6) + 1 by omega, Nat.factorial_succ]
              calc 4320 * 4 ^ k = 6 * (720 * 4 ^ k) := by ring
                _ ≤ (2 * k + 6 + 1) * (2 * k + 6).factorial :=
                    Nat.mul_le_mul (by omega) h6
            exact h7.trans (Nat.factorial_le (by omega))
          exact_mod_cast hnat
        have hk_le : ((k + 5 : ℕ) : ℝ) * (1 / 2 : ℝ) ^ (k + 4) ≤ 5 / 16 := by
          have hind : ∀ m : ℕ, ((m + 5 : ℕ) : ℝ) ≤ 5 * (2 : ℝ) ^ m := fun m ↦ by
            induction m with
            | zero => norm_num
            | succ r ihr =>
              push_cast at ihr ⊢
              rw [pow_succ]
              nlinarith [one_le_pow₀ (by norm_num : (1 : ℝ) ≤ 2) (n := r)]
          have h2 : (2 : ℝ) ^ (k + 4) = 16 * (2 : ℝ) ^ k := by ring
          have h2k : (2 : ℝ) ^ k ≠ 0 := by positivity
          calc ((k + 5 : ℕ) : ℝ) * (1 / 2 : ℝ) ^ (k + 4)
              = ((k + 5 : ℕ) : ℝ) / (2 : ℝ) ^ (k + 4) := by rw [one_div, inv_pow, div_eq_mul_inv]
            _ ≤ (5 * (2 : ℝ) ^ k) / (16 * (2 : ℝ) ^ k) := by
                rw [h2]; exact div_le_div_of_nonneg_right (hind k) (by positivity)
            _ = 5 / 16 := by field_simp [h2k]
        calc ((k + 5 : ℕ) : ℝ) * (1 / (Real.mittagLeffler 2 3 1 *
              ((2 * k + 10).factorial : ℝ))) * (1 / 2 : ℝ) ^ (k + 4)
            = (((k + 5 : ℕ) : ℝ) * (1 / 2 : ℝ) ^ (k + 4)) /
                (Real.mittagLeffler 2 3 1 * ((2 * k + 10).factorial : ℝ)) := by ring
          _ ≤ (5 / 16) / (Real.mittagLeffler 2 3 1 * (4320 * 4 ^ k)) := by
              gcongr
          _ = ((1 / 13824 : ℝ) / Real.mittagLeffler 2 3 1) * (1 / 4 : ℝ) ^ k := by
              have h4 : (4 : ℝ) ^ k ≠ 0 := by positivity
              have : (1 / 4 : ℝ) ^ k = (4 ^ k : ℝ)⁻¹ := by rw [one_div, inv_pow]
              rw [this]
              field_simp [h4, (by linarith : Real.mittagLeffler 2 3 1 ≠ 0)]
              norm_num
      · rw [hgeom.tsum_eq]
        gcongr
        norm_num
    have h_init : (∑ i ∈ Finset.range 3,
        ((i + 2 : ℕ) : ℝ) * mlPoissonCoeff 1 2 3 (i + 2) * (-1 / 2 : ℝ) ^ (i + 1)) =
        -(3277 / 80640) / Real.mittagLeffler 2 3 1 := by
      simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add]
      rw [mlPoissonCoeff_add_two, mlPoissonCoeff_add_two, mlPoissonCoeff_add_two,
        mlPoissonPMF_def, mlPoissonPMF_def, mlPoissonPMF_def]
      have hG4 : Real.Gamma (2 * ((0 + 1 : ℕ) : ℝ) + 3) = 24 := by
        have : 2 * ((0 + 1 : ℕ) : ℝ) + 3 = ((4 + 1 : ℕ) : ℝ) := by norm_num
        rw [this, Nat.cast_add_one, Real.Gamma_nat_eq_factorial]; norm_num
      have hG6 : Real.Gamma (2 * ((1 + 1 : ℕ) : ℝ) + 3) = 720 := by
        have : 2 * ((1 + 1 : ℕ) : ℝ) + 3 = ((6 + 1 : ℕ) : ℝ) := by norm_num
        rw [this, Nat.cast_add_one, Real.Gamma_nat_eq_factorial]; norm_num
      have hG8 : Real.Gamma (2 * ((2 + 1 : ℕ) : ℝ) + 3) = 40320 := by
        have : 2 * ((2 + 1 : ℕ) : ℝ) + 3 = ((8 + 1 : ℕ) : ℝ) := by norm_num
        rw [this, Nat.cast_add_one, Real.Gamma_nat_eq_factorial]; norm_num
      rw [hG4, hG6, hG8]
      norm_num
      ring
    have hsum_val : (deriv (mlPoissonSeriesF 1 2 3) ((-1 / 2 : ℝ) : ℂ)).re - 1 =
        (∑' k : ℕ, ((k + 5 : ℕ) : ℝ) * mlPoissonCoeff 1 2 3 (k + 5) * (-1 / 2 : ℝ) ^ (k + 4)) +
          (-(3277 / 80640) / Real.mittagLeffler 2 3 1) := by
      linarith [hsplit.tsum_eq, h_init]
    have hinv : ((1 / 19 : ℂ))⁻¹ = 19 := by norm_num
    rw [hinv, Complex.add_re, Complex.one_re, Complex.mul_re, Complex.re_ofNat, Complex.im_ofNat,
      zero_mul, sub_zero, Complex.sub_re, Complex.one_re] at hpos
    have hml_pos : 0 < Real.mittagLeffler 2 3 1 := by linarith
    have hder_le : (deriv (mlPoissonSeriesF 1 2 3) ((-1 / 2 : ℝ) : ℂ)).re - 1 ≤
        -(1 / 25) / Real.mittagLeffler 2 3 1 := by
      calc (deriv (mlPoissonSeriesF 1 2 3) ((-1 / 2 : ℝ) : ℂ)).re - 1
          ≤ (1 / 10000) / Real.mittagLeffler 2 3 1 +
              (-(3277 / 80640) / Real.mittagLeffler 2 3 1) := by linarith
        _ ≤ -(1 / 25) / Real.mittagLeffler 2 3 1 := by
            rw [← add_div]
            exact div_le_div_of_nonneg_right (by norm_num) hml_pos.le
    have hmul : 0 < Real.mittagLeffler 2 3 1 - 19 / 25 := by
      have h1 : 0 < 1 + 19 * (-(1 / 25) / Real.mittagLeffler 2 3 1) := by linarith
      calc 0 < (1 + 19 * (-(1 / 25) / Real.mittagLeffler 2 3 1)) * Real.mittagLeffler 2 3 1 :=
            mul_pos h1 hml_pos
        _ = Real.mittagLeffler 2 3 1 - 19 / 25 := by field_simp [hml_pos.ne']; ring
    linarith

/-! ### Section 3: Integral Operator Theorems 3.1 and 3.2 -/

/-- **Theorem 3.1** (`main.tex:395-399`): Let $p, u \ge 1$ and $v > 1$. Then
$\mathcal{G}(p, u, v) \in \mathcal{R}(\delta, \eta, \tau)$ if and only if
$$\frac{1}{u E_{u,v}(p)}\Big[\eta\big(E_{u,v-1}(p) - (\Gamma(v-1))^{-1}\big)
  + \big((1-v)\eta + u\big)\big(E_{u,v}(p) - (\Gamma(v))^{-1}\big)\Big] \le \tau|\delta|.$$ -/
theorem theorem_3_1 {δ : ℂ} {η τ p u v : ℝ}
    (hδ : δ ≠ 0) (hτ0 : 0 < τ) (hτ1 : τ ≤ 1) (hη0 : 0 ≤ η) (hη1 : η ≤ 1)
    (hp : 1 ≤ p) (hu : 1 ≤ u) (hv : 1 < v) :
    IsClassR δ η τ (mlPoissonIntegralG p u v) ↔
      (1 / (u * Real.mittagLeffler u v p)) *
        (η * (Real.mittagLeffler u (v - 1) p - (Real.Gamma (v - 1))⁻¹) +
          ((1 - v) * η + u) * (Real.mittagLeffler u v p - (Real.Gamma v)⁻¹)) ≤ τ * ‖δ‖ := by
  have hp0 : 0 ≤ p := by linarith
  have hu0 : 0 < u := by linarith
  have hv0 : 0 < v := by linarith
  have hml : 0 < Real.mittagLeffler u v p := Real.mittagLeffler_pos hu0 hv0 hp0
  let a : ℕ → ℝ := fun s ↦ mlPoissonCoeff p u v s / (s : ℝ)
  have hGH : IsInClassH (mlPoissonIntegralG p u v) a := by
    refine ⟨fun s ↦ div_nonneg (mlPoissonCoeff_nonneg hp0 hu0 hv0 s) (Nat.cast_nonneg s),
      fun z hz ↦ ?_⟩
    rw [mlPoissonIntegralG_eq_sub_tsum hp0 hu0 hv0 hz, sub_sub_cancel]
    have hsum_norm : Summable fun n : ℕ ↦
        ‖((mlPoissonPMF p u v (n + 1) / ((n + 2 : ℕ) : ℝ) : ℝ) : ℂ) * z ^ (n + 2)‖ := by
      refine Summable.of_nonneg_of_le (fun _ ↦ norm_nonneg _) (fun n ↦ ?_)
        (summable_norm_mlPoisson_term hp0 hu0 hv0 z)
      rw [norm_mul, norm_mul, Complex.norm_real, Complex.norm_real,
        Real.norm_of_nonneg (div_nonneg (mlPoissonPMF_nonneg hp0 hu0 hv0 _) (Nat.cast_nonneg _)),
        Real.norm_of_nonneg (mlPoissonPMF_nonneg hp0 hu0 hv0 _)]
      have hdiv_le : mlPoissonPMF p u v (n + 1) / ((n + 2 : ℕ) : ℝ) ≤ mlPoissonPMF p u v (n + 1) :=
        div_le_self (mlPoissonPMF_nonneg hp0 hu0 hv0 _) (by exact_mod_cast (by omega : 1 ≤ n + 2))
      exact mul_le_mul_of_nonneg_right hdiv_le (norm_nonneg _)
    exact hsum_norm.of_norm.hasSum.congr_fun fun n ↦ by
      dsimp only [a]; rw [mlPoissonCoeff_add_two]
  have hlin := (hasSum_linear_mlPoisson_tail hu0 hv p η 1).mul_left (Real.mittagLeffler u v p)⁻¹
  have hcongr : (fun n : ℕ ↦ ((n + 2 : ℕ) : ℝ) * (η * ((n + 1 : ℕ) : ℝ) + 1) * a (n + 2)) =
      fun n : ℕ ↦ (Real.mittagLeffler u v p)⁻¹ *
        ((η * ((n + 1 : ℕ) : ℝ) + 1) * p ^ (n + 1) / Real.Gamma (u * ((n + 1 : ℕ) : ℝ) + v)) := by
    ext n
    dsimp only [a]
    rw [mlPoissonCoeff_add_two, mlPoissonPMF_def]
    have hn2 : ((n + 2 : ℕ) : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
    field_simp [hn2, hml.ne']
  rw [isClassR_iff_tsum_le hδ hτ0 hτ1 hη0 hη1 hGH, hcongr]
  refine ⟨fun ⟨_, hle⟩ ↦ ?_, fun hle ↦ ⟨hlin.summable, ?_⟩⟩
  · rw [hlin.tsum_eq] at hle
    convert hle using 1
    field_simp [hu0.ne', hml.ne']
  · rw [hlin.tsum_eq]
    convert hle using 1
    field_simp [hu0.ne', hml.ne']

/-- **Theorem 3.2** (`main.tex:421-426`): Let $p, u \ge 1$ and $v > 1$. Then
$\mathcal{H}(p, u, v) \in \mathcal{R}(\eta, \delta)$ if
$$\frac{1}{u E_{u,v}(p)}\Big[\big((1-v)\eta + u\big)\big(E_{u,v}(p) - (\Gamma(v))^{-1}\big)
  + \eta\big(E_{u,v-1}(p) - (\Gamma(v-1))^{-1}\big)\Big] \le |\delta|.$$ -/
theorem theorem_3_2 {δ : ℂ} {η p u v : ℝ}
    (hδ : δ ≠ 0) (hη0 : 0 ≤ η) (hη1 : η ≤ 1) (hp : 1 ≤ p) (hu : 1 ≤ u) (hv : 1 < v)
    (hle : (1 / (u * Real.mittagLeffler u v p)) *
      (((1 - v) * η + u) * (Real.mittagLeffler u v p - (Real.Gamma v)⁻¹) +
        η * (Real.mittagLeffler u (v - 1) p - (Real.Gamma (v - 1))⁻¹)) ≤ ‖δ‖) :
    IsClassREta η δ (mlPoissonIntegralH p u v) := by
  have hp0 : 0 ≤ p := by linarith
  have hu0 : 0 < u := by linarith
  have hv0 : 0 < v := by linarith
  have hml : 0 < Real.mittagLeffler u v p := Real.mittagLeffler_pos hu0 hv0 hp0
  let a : ℕ → ℝ := fun s ↦ mlPoissonCoeff p u v s / (s : ℝ)
  have ha0 : ∀ s : ℕ, 0 ≤ a s := fun s ↦
    div_nonneg (mlPoissonCoeff_nonneg hp0 hu0 hv0 s) (Nat.cast_nonneg s)
  have hsum_f : ∀ z ∈ Metric.ball (0 : ℂ) 1,
      HasSum (fun n : ℕ ↦ (a (n + 2) : ℂ) * z ^ (n + 2)) (mlPoissonIntegralH p u v z - z) := by
    intro z hz
    rw [mlPoissonIntegralH_eq_add_tsum hp0 hu0 hv0 hz, add_sub_cancel_left]
    have hsum_norm : Summable fun n : ℕ ↦
        ‖((mlPoissonPMF p u v (n + 1) / ((n + 2 : ℕ) : ℝ) : ℝ) : ℂ) * z ^ (n + 2)‖ := by
      refine Summable.of_nonneg_of_le (fun _ ↦ norm_nonneg _) (fun n ↦ ?_)
        (summable_norm_mlPoisson_term hp0 hu0 hv0 z)
      rw [norm_mul, norm_mul, Complex.norm_real, Complex.norm_real,
        Real.norm_of_nonneg (div_nonneg (mlPoissonPMF_nonneg hp0 hu0 hv0 _) (Nat.cast_nonneg _)),
        Real.norm_of_nonneg (mlPoissonPMF_nonneg hp0 hu0 hv0 _)]
      have hdiv_le : mlPoissonPMF p u v (n + 1) / ((n + 2 : ℕ) : ℝ) ≤ mlPoissonPMF p u v (n + 1) :=
        div_le_self (mlPoissonPMF_nonneg hp0 hu0 hv0 _) (by exact_mod_cast (by omega : 1 ≤ n + 2))
      exact mul_le_mul_of_nonneg_right hdiv_le (norm_nonneg _)
    exact hsum_norm.of_norm.hasSum.congr_fun fun n ↦ by
      dsimp only [a]; rw [mlPoissonCoeff_add_two]
  have hlin := (hasSum_linear_mlPoisson_tail hu0 hv p η 1).mul_left (Real.mittagLeffler u v p)⁻¹
  have hcongr : (fun n : ℕ ↦ ((n + 2 : ℕ) : ℝ) * (η * ((n + 1 : ℕ) : ℝ) + 1) * a (n + 2)) =
      fun n : ℕ ↦ (Real.mittagLeffler u v p)⁻¹ *
        ((η * ((n + 1 : ℕ) : ℝ) + 1) * p ^ (n + 1) / Real.Gamma (u * ((n + 1 : ℕ) : ℝ) + v)) := by
    ext n
    dsimp only [a]
    rw [mlPoissonCoeff_add_two, mlPoissonPMF_def]
    have hn2 : ((n + 2 : ℕ) : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
    field_simp [hn2, hml.ne']
  have hsum : Summable fun n : ℕ ↦ ((n + 2 : ℕ) : ℝ) * (η * ((n + 1 : ℕ) : ℝ) + 1) * a (n + 2) := by
    rw [hcongr]; exact hlin.summable
  have hle' : (∑' n : ℕ, ((n + 2 : ℕ) : ℝ) * (η * ((n + 1 : ℕ) : ℝ) + 1) * a (n + 2)) ≤ ‖δ‖ := by
    rw [hcongr, hlin.tsum_eq]
    convert hle using 1
    field_simp [hu0.ne', hml.ne']
    ring
  exact isClassREta_of_hasSum_tsum_le hδ hη0 hη1 ha0 hsum_f hsum hle'

end Papers.arxiv_2408_01466
