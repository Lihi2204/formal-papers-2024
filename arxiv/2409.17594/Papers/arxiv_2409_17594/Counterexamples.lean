module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jaspreet Kaur, Meenu Goyal, Khursheed J.
   Ansari, "Fractional $\alpha$-Bernstein-Kantorovich operators of order $\beta$: A new
   construction and approximation results", arXiv:2409.17594, https://arxiv.org/abs/2409.17594.
   Original paper copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2409_17594.AffineAndConvergence
public import PaperLib.NumericalAnalysis.PeetreKFunctional.BivariateModulus

/-!
# Formal Verification of Source Statement Discrepancies (`arXiv:2409.17594v1`)

Records formal counterexamples on canonical operator and modulus-of-continuity carriers for five
printed statement discrepancies in `arXiv:2409.17594v1` (Kaur, Goyal, and Ansari), corresponding to
Items 1–5 in `Papers/arxiv_2409_17594/README.md` (`## Formalization Notes`):

1. **Section 1, Eq. (1.1) (`main.tex:42-43`) and Definition 1 (`main.tex:71`)**:
   - The duplicated $(n + 1)$ prefactor in front of $\int_0^1$ on `main.tex:43` gives $2 \ne 1$ on
     the constant function $1$ at $n = 1$ (`bernsteinKantorovichOp_literal_prefactor_fails_one`),
     and the printed integrand $t^{\beta - 1} e^{t - 1}$ on `main.tex:71` is non-integrable on
     $(0, \infty)$ at $\beta = 1$ (`gamma_literal_exp_sub_one_not_integrable`).
2. **Section 2, Eq. (2.1) and `main.tex:300-302` (`affineScaleFactor`)**:
   - Solving condition (2) on `main.tex:300` uniquely yields `affineScaleFactor`
     (`affineScaleFactor_iff_moment_eq2`), whereas $\frac{k(n + 1)(\beta + 1)}{n(k \beta + 1)}$ on
     `main.tex:302` fails condition (2) (`literal_affineScaleFactor_fails_moment_eq2`).
   - At $k = n$ ($n \ge 1$, $\beta \in (0, 1]$), $a_{n, n} \frac{n + t}{n + 1} > 1$ for
     $t \in (\frac{1}{\beta + 1}, 1]$ (`affineScaledArg_gt_one_at_top_cell`), motivating domain
     $C([0, 2], \mathbb{R})$ in `affineFracKantorovichOp`.
3. **Section 2, Lemma 1(3) (`main.tex:317`) and Section 3, Lemma 2 (`main.tex:351-354`)**:
   - At degree $1$, $b_{1, 0}^\alpha(x) = 1 - x$ and $b_{1, 1}^\alpha(x) = x$ are independent of
     $\alpha$, so the second-moment formulas containing $n + 2(1 - \alpha)$ require $n \ge 2$ and
     $m \ge 2$ when $\alpha \ne 1$ (`alphaBernsteinOp_sq_counterexample_deg_one`,
     `affineFracKantorovichOp_sq_counterexample_deg_one`,
     `bivariateFracKantorovichOp_coordX_sq_counterexample_deg_one`,
     `bivariateFracKantorovichOp_coordY_sq_counterexample_deg_one`).
4. **Section 3, Theorem 3 (`main.tex:374`) and Theorem 4 (`main.tex:406`)**:
   - Passing unrooted $\delta_{n, \alpha_1, \beta_1}^2(x)$ and $\delta_{m, \alpha_2, \beta_2}^2(y)$
     into $\omega, \omega^1, \omega^2$ fails for $f = e_{10}$ at $(0, 0)$ with $n = m = 10$
     (`theorem3_literal_unrooted_false`, `theorem4_literal_unrooted_false`).
5. **Section 3, Definition 6 & Theorem 6 (`main.tex:461-470`)**:
   - The multiplicative Lipschitz class $|f(t, s) - f(x, y)| \le M |t - x|^{\gamma_1}
     |s - y|^{\gamma_2}$ excludes non-constant functions such as $e_{10}$ when $\gamma_1, \gamma_2 >
     0$ (`not_isBivariateLipschitz_bivariateCoordX`), and the multiplicative right-hand side fails
     on the additive Lipschitz class (`additiveLipschitz_multiplicative_bound_false`).
-/

@[expose] public section

namespace Papers.arxiv_2409_17594

open MeasureTheory Set
open scoped unitInterval

/-! ### Item 1: Section 1 Eq. (1.1) Prefactor and Gamma Integrand Discrepancies -/

section SectionOneCounterexamples

/-- Counterexample for Section 1, Eq. (1.1) (`main.tex:43`): multiplying the normalized cell
integral $\int_0^1 f(\frac{k + t}{n + 1})\,dt$ by an extra $(n + 1)$ prefactor yields $2 \ne 1$ on
$f = 1$ at $n = 1$ for every $x \in [0, 1]$, whereas `bernsteinKantorovichOp 1 1 x = 1`. -/
theorem bernsteinKantorovichOp_literal_prefactor_fails_one (x : unitInterval) :
    ((1 : ℝ) + 1) * ∑ k ∈ Finset.range (1 + 1),
        (bernsteinPolynomial ℝ 1 k).eval (x : ℝ) *
          (∫ t in (0 : ℝ)..1, (1 : C(unitInterval, ℝ)) (kantorovichCellPt 1 k t)) = 2 ∧
      bernsteinKantorovichOp 1 1 x = 1 ∧
      (2 : ℝ) ≠ 1 := by
  have h1 : bernsteinKantorovichOp 1 1 x = 1 := by
    rw [← fracAlphaBernsteinKantorovichOp_one_one, fracAlphaBernsteinKantorovichOp_one]
    rfl
  refine ⟨?_, h1, by norm_num⟩
  have h2 := congr_arg (fun r : ℝ ↦ ((1 : ℝ) + 1) * r) h1
  rw [bernsteinKantorovichOp_apply] at h2
  linarith

/-- Counterexample for Section 1, Definition 1 (`main.tex:71`): at $\beta = 1$, the printed
integrand $t^{\beta - 1} e^{t - 1}$ is not integrable on $(0, \infty)$ and its Bochner integral is
$0 \ne 1 = \Gamma(1)$. -/
theorem gamma_literal_exp_sub_one_not_integrable :
    ¬ IntegrableOn (fun t : ℝ ↦ t ^ ((1 : ℝ) - 1) * Real.exp (t - 1)) (Ioi 0) volume ∧
      (∫ t in Ioi (0 : ℝ), t ^ ((1 : ℝ) - 1) * Real.exp (t - 1)) = 0 ∧
      (0 : ℝ) ≠ Real.Gamma 1 := by
  have hnot : ¬ IntegrableOn (fun t : ℝ ↦ t ^ ((1 : ℝ) - 1) * Real.exp (t - 1)) (Ioi 0) volume := by
    intro hint
    have hsub : Ici (1 : ℝ) ⊆ Ioi (0 : ℝ) := fun t ht ↦ lt_of_lt_of_le one_pos ht
    have hint1 : IntegrableOn (fun t : ℝ ↦ t ^ ((1 : ℝ) - 1) * Real.exp (t - 1)) (Ici 1) volume :=
      hint.mono_set hsub
    have hconst : IntegrableOn (fun _ : ℝ ↦ (1 : ℝ)) (Ici (1 : ℝ)) volume := by
      refine hint1.mono' aestronglyMeasurable_const ?_
      filter_upwards [ae_restrict_mem measurableSet_Ici] with t ht
      simp only [sub_self, Real.rpow_zero, one_mul, Real.norm_eq_abs, abs_one]
      exact Real.one_le_exp (sub_nonneg.mpr ht)
    have hiff := (integrableOn_const_iff (by simp : ‖(1 : ℝ)‖ₑ ≠ ⊤)).mp hconst
    simp [Real.volume_Ici] at hiff
  refine ⟨hnot, MeasureTheory.integral_undef hnot, ?_⟩
  rw [Real.Gamma_one]
  norm_num

end SectionOneCounterexamples

/-! ### Item 2: Section 2 Scaling Factor $a_{n, k}$ and Sampled Domain $[0, 2]$ -/

section AffineScalingCounterexamples

private lemma affineScaleFactor_eq (n k : ℕ) (β : ℝ) :
    affineScaleFactor n k β =
      if n = 0 then 0
      else ((k : ℝ) * ((n : ℝ) + 1) * (β + 1)) /
        ((n : ℝ) * ((k : ℝ) * (β + 1) + 1)) := rfl

private lemma affineScaleFactor_of_ne_zero {n : ℕ} (hn : n ≠ 0) (k : ℕ) (β : ℝ) :
    affineScaleFactor n k β =
      ((k : ℝ) * ((n : ℝ) + 1) * (β + 1)) / ((n : ℝ) * ((k : ℝ) * (β + 1) + 1)) := by
  rw [affineScaleFactor_eq, ite_eq_right_iff.mpr fun h ↦ (hn h).elim]

private lemma fracKernel_scaled_cell_moment_one {β : ℝ} (hβ : 0 < β) (n k : ℕ) (c : ℝ) :
    Real.Gamma (β + 1) / Real.Gamma β *
        (∫ t in (0 : ℝ)..1,
          (1 - t) ^ (β - 1) * (c * (((k : ℝ) + t) / ((n : ℝ) + 1)))) =
      c * ((k : ℝ) * (β + 1) + 1) / (((n : ℝ) + 1) * (β + 1)) := by
  have hn1 : ((n : ℝ) + 1) ≠ 0 := by positivity
  have hb1 : β + 1 ≠ 0 := by linarith
  have i0 : IntervalIntegrable (fun t : ℝ ↦ (1 - t) ^ (β - 1)) volume 0 1 := by
    simpa only [mul_one] using
      intervalIntegrable_one_sub_rpow_mul hβ (g := fun _ ↦ 1) continuousOn_const
  have i1 : IntervalIntegrable (fun t : ℝ ↦ (1 - t) ^ (β - 1) * t) volume 0 1 :=
    intervalIntegrable_one_sub_rpow_mul hβ (g := fun t ↦ t) continuousOn_id
  have hsplit : (fun t : ℝ ↦ (1 - t) ^ (β - 1) * (c * (((k : ℝ) + t) / ((n : ℝ) + 1)))) =
      fun t ↦ (c * (k : ℝ) / ((n : ℝ) + 1)) * (1 - t) ^ (β - 1) +
        (c / ((n : ℝ) + 1)) * ((1 - t) ^ (β - 1) * t) := by
    ext t; ring
  rw [hsplit, intervalIntegral.integral_add (i0.const_mul _) (i1.const_mul _),
    intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul]
  have m0 := fracKernel_moment_zero hβ
  have m1 := fracKernel_moment_one hβ
  have hlin : Real.Gamma (β + 1) / Real.Gamma β *
        (c * (k : ℝ) / ((n : ℝ) + 1) * (∫ t in (0 : ℝ)..1, (1 - t) ^ (β - 1)) +
          c / ((n : ℝ) + 1) * (∫ t in (0 : ℝ)..1, (1 - t) ^ (β - 1) * t)) =
      c * (k : ℝ) / ((n : ℝ) + 1) * 1 + c / ((n : ℝ) + 1) * (1 / (β + 1)) := by
    linear_combination (c * (k : ℝ) / ((n : ℝ) + 1)) * m0 + (c / ((n : ℝ) + 1)) * m1
  rw [hlin]; field_simp [hn1, hb1]

/-- For every $n \ge 1$, $k \in \mathbb{N}$, and $\beta > 0$, `affineScaleFactor n k β`
($a_{n, k} = \frac{k(n + 1)(\beta + 1)}{n[k(\beta + 1) + 1]}$) satisfies the defining cell-moment
identity (2) in Section 2, L300 of `arXiv:2409.17594v1`. -/
theorem affineScaleFactor_satisfies_moment_eq2 {n : ℕ} (hn : 1 ≤ n) (k : ℕ) {β : ℝ} (hβ : 0 < β) :
    Real.Gamma (β + 1) / Real.Gamma β *
        (∫ t in (0 : ℝ)..1,
          (1 - t) ^ (β - 1) * (affineScaleFactor n k β * (((k : ℝ) + t) / ((n : ℝ) + 1)))) =
      (k : ℝ) / (n : ℝ) := by
  rw [fracKernel_scaled_cell_moment_one hβ n k (affineScaleFactor n k β),
    affineScaleFactor_of_ne_zero (by omega : n ≠ 0)]
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr hn
  have hn1_pos : (0 : ℝ) < (n : ℝ) + 1 := by positivity
  have hb1_pos : (0 : ℝ) < β + 1 := by linarith
  have hk_pos : 0 < (k : ℝ) * (β + 1) + 1 := by positivity
  field_simp [hn_pos.ne', hn1_pos.ne', hb1_pos.ne', hk_pos.ne']

/-- Exact uniqueness equivalence (`main.tex:300-302`): for $n \ge 1$, $k \in \mathbb{N}$,
$\beta > 0$, and $a \in \mathbb{R}$, $a$ satisfies condition (2) on `main.tex:300` if and only if
$a = \text{affineScaleFactor } n\ k\ \beta$. -/
theorem affineScaleFactor_iff_moment_eq2 {n : ℕ} (hn : 1 ≤ n) (k : ℕ) {β : ℝ} (hβ : 0 < β)
    (a : ℝ) :
    Real.Gamma (β + 1) / Real.Gamma β *
        (∫ t in (0 : ℝ)..1,
          (1 - t) ^ (β - 1) * (a * (((k : ℝ) + t) / ((n : ℝ) + 1)))) =
      (k : ℝ) / (n : ℝ) ↔ a = affineScaleFactor n k β := by
  refine ⟨fun h ↦ ?_, fun h ↦ h ▸ affineScaleFactor_satisfies_moment_eq2 hn k hβ⟩
  rw [fracKernel_scaled_cell_moment_one hβ n k a] at h
  rw [affineScaleFactor_of_ne_zero (by omega : n ≠ 0)]
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr hn
  have hn1_pos : (0 : ℝ) < (n : ℝ) + 1 := by positivity
  have hb1_pos : (0 : ℝ) < β + 1 := by linarith
  have hk_pos : 0 < (k : ℝ) * (β + 1) + 1 := by positivity
  have hlin : a * ((k : ℝ) * (β + 1) + 1) * (n : ℝ) =
      (k : ℝ) * (((n : ℝ) + 1) * (β + 1)) := by
    have h' := (div_eq_div_iff (mul_pos hn1_pos hb1_pos).ne' hn_pos.ne').mp h
    linarith
  rw [eq_div_iff (mul_pos hn_pos hk_pos).ne']
  linarith

/-- At $n = 0$ in $0$-based `ℕ` (outside $n \in \mathbb{N} = \{1, 2, \dots\}$ on `main.tex:44`),
$A_{0, 1}^1(e_1; 1) = 0 \ne 1$, confirming that `1 ≤ n` is necessary in `affineFracKantorovichOp_id`
and `affineFracKantorovichOp_affine`. -/
theorem affineFracKantorovichOp_id_zero_ne_id :
    affineFracKantorovichOp 0 1 1 zero_le_one le_rfl one_pos
        (ContinuousMap.restrict (Icc (0 : ℝ) 2) (.id ℝ)) 1 = 0 ∧
      (0 : ℝ) ≠ (1 : unitInterval) := by
  refine ⟨?_, by norm_num⟩
  have hf_eq : ContinuousMap.restrict (Icc (0 : ℝ) 2) (.id ℝ) =
      ⟨fun u ↦ id (u : ℝ),
        continuousOn_id.comp_continuous continuous_subtype_val Subtype.prop⟩ := by
    ext u; rfl
  rw [hf_eq, affineFracKantorovichOp_apply_ext 0 1 1 zero_le_one le_rfl one_pos id
    continuousOn_id 1, Finset.sum_range_one]
  simp [affineScaleFactor_eq]

/-- Counterexample for Section 2, L300–302 (`arXiv:2409.17594v1`): at $n = 1$, $k = 1$, and
$\beta = 1$, the printed formula
$a_{n, k}^{\mathrm{lit}} = \frac{k(n + 1)(\beta + 1)}{n(k\beta + 1)}$ on L302 equals $2$ and gives
cell first moment $\frac{3}{2} \ne 1 = \frac{k}{n}$ in equation (2) on L300, whereas
`affineScaleFactor 1 1 1 = 4 / 3` satisfies equation (2). -/
theorem literal_affineScaleFactor_fails_moment_eq2 :
    let aLit : ℝ := ((1 : ℝ) * ((1 : ℝ) + 1) * (1 + 1)) / ((1 : ℝ) * ((1 : ℝ) * 1 + 1))
    aLit = 2 ∧
      Real.Gamma ((1 : ℝ) + 1) / Real.Gamma 1 *
          (∫ t in (0 : ℝ)..1,
            (1 - t) ^ ((1 : ℝ) - 1) * (aLit * (((1 : ℝ) + t) / ((1 : ℝ) + 1)))) = 3 / 2 ∧
      (3 / 2 : ℝ) ≠ (1 : ℝ) / 1 ∧
      affineScaleFactor 1 1 1 = 4 / 3 ∧
      Real.Gamma ((1 : ℝ) + 1) / Real.Gamma 1 *
          (∫ t in (0 : ℝ)..1,
            (1 - t) ^ ((1 : ℝ) - 1) *
              (affineScaleFactor 1 1 1 * (((1 : ℝ) + t) / ((1 : ℝ) + 1)))) = (1 : ℝ) / 1 := by
  let aLit : ℝ := ((1 : ℝ) * ((1 : ℝ) + 1) * (1 + 1)) / ((1 : ℝ) * ((1 : ℝ) * 1 + 1))
  refine ⟨by norm_num [aLit], ?_, by norm_num, by rw [affineScaleFactor_eq]; norm_num,
    by simpa using affineScaleFactor_satisfies_moment_eq2 le_rfl 1 one_pos⟩
  have hm := fracKernel_scaled_cell_moment_one one_pos 1 1 aLit
  norm_num [aLit] at hm ⊢
  exact hm

/-- Domain-exit property for Section 2, Eq. (2.1) (`arXiv:2409.17594v1`): for every $n \ge 1$,
$\beta \in (0, 1]$, and $t \in (\frac{1}{\beta + 1}, 1]$, the top-cell ($k = n$) scaled evaluation
point satisfies $1 < a_{n, n}(\beta) \frac{n + t}{n + 1}$, exiting $[0, 1]$. -/
theorem affineScaledArg_gt_one_at_top_cell {n : ℕ} (hn : 1 ≤ n) {β : ℝ}
    (hβ : β ∈ Ioc (0 : ℝ) 1) {t : ℝ} (ht : t ∈ Ioc (1 / (β + 1)) 1) :
    1 < affineScaleFactor n n β * (((n : ℝ) + t) / ((n : ℝ) + 1)) := by
  rw [affineScaleFactor_of_ne_zero (by omega : n ≠ 0)]
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr hn
  have hn1_pos : (0 : ℝ) < (n : ℝ) + 1 := by positivity
  have hb1_pos : (0 : ℝ) < β + 1 := by linarith [hβ.1]
  have hden_pos : 0 < (n : ℝ) * (β + 1) + 1 := by positivity
  have hsimp :
      ((n : ℝ) * ((n : ℝ) + 1) * (β + 1)) / ((n : ℝ) * ((n : ℝ) * (β + 1) + 1)) *
          (((n : ℝ) + t) / ((n : ℝ) + 1)) =
        ((β + 1) * ((n : ℝ) + t)) / ((n : ℝ) * (β + 1) + 1) := by
    field_simp [hn_pos.ne', hn1_pos.ne', hden_pos.ne']
  rw [hsimp, lt_div_iff₀ hden_pos]
  have htb : 1 < t * (β + 1) := (div_lt_iff₀ hb1_pos).mp ht.1
  linarith

/-- Explicit numerical witness at $n = 1$, $k = 1$, $\beta = 1$, and $t = 3 / 4 \in [0, 1]$:
`affineScaleFactor 1 1 1 * ((1 + 3 / 4) / (1 + 1)) = 7 / 6 > 1`, outside `unitInterval`. -/
theorem affineScaledArg_top_cell_witness :
    affineScaleFactor 1 1 1 * (((1 : ℝ) + 3 / 4) / ((1 : ℝ) + 1)) = 7 / 6 ∧
      (1 : ℝ) < 7 / 6 ∧
      affineScaleFactor 1 1 1 * (((1 : ℝ) + 3 / 4) / ((1 : ℝ) + 1)) ∉ unitInterval := by
  have hval : affineScaleFactor 1 1 1 * (((1 : ℝ) + 3 / 4) / ((1 : ℝ) + 1)) = 7 / 6 := by
    rw [affineScaleFactor_eq]; norm_num
  refine ⟨hval, by norm_num, fun hmem ↦ ?_⟩
  rw [hval] at hmem
  linarith [hmem.2]

end AffineScalingCounterexamples

/-! ### Item 3: Degree-$1$ Second-Moment Discrepancy When $\alpha \ne 1$ -/

section DegreeOneSecondMomentCounterexamples

private lemma fracKernel_scaled_cell_moment_two {β : ℝ} (hβ : 0 < β) (n k : ℕ) (c : ℝ) :
    Real.Gamma (β + 1) / Real.Gamma β *
        (∫ t in (0 : ℝ)..1,
          (1 - t) ^ (β - 1) * (c * (((k : ℝ) + t) / ((n : ℝ) + 1))) ^ 2) =
      c ^ 2 / ((n : ℝ) + 1) ^ 2 *
        ((k : ℝ) ^ 2 + 2 * (k : ℝ) / (β + 1) + 2 / ((β + 1) * (β + 2))) := by
  have hn1 : ((n : ℝ) + 1) ≠ 0 := by positivity
  have hb1 : β + 1 ≠ 0 := by linarith
  have hb2 : β + 2 ≠ 0 := by linarith
  have i0 : IntervalIntegrable (fun t : ℝ ↦ (1 - t) ^ (β - 1)) volume 0 1 := by
    simpa only [mul_one] using
      intervalIntegrable_one_sub_rpow_mul hβ (g := fun _ ↦ 1) continuousOn_const
  have i1 : IntervalIntegrable (fun t : ℝ ↦ (1 - t) ^ (β - 1) * t) volume 0 1 :=
    intervalIntegrable_one_sub_rpow_mul hβ (g := fun t ↦ t) continuousOn_id
  have i2 : IntervalIntegrable (fun t : ℝ ↦ (1 - t) ^ (β - 1) * t ^ 2) volume 0 1 :=
    intervalIntegrable_one_sub_rpow_mul hβ (g := fun t ↦ t ^ 2) (continuousOn_id.pow 2)
  have hsplit :
      (fun t : ℝ ↦ (1 - t) ^ (β - 1) * (c * (((k : ℝ) + t) / ((n : ℝ) + 1))) ^ 2) =
        fun t ↦
          ((c ^ 2 * (k : ℝ) ^ 2 / ((n : ℝ) + 1) ^ 2) * (1 - t) ^ (β - 1) +
            (2 * c ^ 2 * (k : ℝ) / ((n : ℝ) + 1) ^ 2) * ((1 - t) ^ (β - 1) * t)) +
          (c ^ 2 / ((n : ℝ) + 1) ^ 2) * ((1 - t) ^ (β - 1) * t ^ 2) := by
    ext t; rw [mul_pow, div_pow]; ring
  rw [hsplit, intervalIntegral.integral_add ((i0.const_mul _).add (i1.const_mul _))
    (i2.const_mul _), intervalIntegral.integral_add (i0.const_mul _) (i1.const_mul _),
    intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul,
    intervalIntegral.integral_const_mul]
  have m0 := fracKernel_moment_zero hβ
  have m1 := fracKernel_moment_one hβ
  have m2 := fracKernel_moment_two hβ
  have hlin : Real.Gamma (β + 1) / Real.Gamma β *
        ((c ^ 2 * (k : ℝ) ^ 2 / ((n : ℝ) + 1) ^ 2 * ∫ t in (0 : ℝ)..1, (1 - t) ^ (β - 1)) +
          (2 * c ^ 2 * (k : ℝ) / ((n : ℝ) + 1) ^ 2 * ∫ t in (0 : ℝ)..1, (1 - t) ^ (β - 1) * t) +
          (c ^ 2 / ((n : ℝ) + 1) ^ 2 * ∫ t in (0 : ℝ)..1, (1 - t) ^ (β - 1) * t ^ 2)) =
      c ^ 2 * (k : ℝ) ^ 2 / ((n : ℝ) + 1) ^ 2 * 1 +
        2 * c ^ 2 * (k : ℝ) / ((n : ℝ) + 1) ^ 2 * (1 / (β + 1)) +
        c ^ 2 / ((n : ℝ) + 1) ^ 2 * (2 / ((β + 1) * (β + 2))) := by
    linear_combination (c ^ 2 * (k : ℝ) ^ 2 / ((n : ℝ) + 1) ^ 2) * m0 +
      (2 * c ^ 2 * (k : ℝ) / ((n : ℝ) + 1) ^ 2) * m1 + (c ^ 2 / ((n : ℝ) + 1) ^ 2) * m2
  rw [hlin]; field_simp [hn1, hb1, hb2]

private lemma fracKernel_unscaled_cell_moment_two {β : ℝ} (hβ : 0 < β) (n k : ℕ) :
    Real.Gamma (β + 1) / Real.Gamma β *
        (∫ t in (0 : ℝ)..1, (1 - t) ^ (β - 1) * (((k : ℝ) + t) / ((n : ℝ) + 1)) ^ 2) =
      1 / ((n : ℝ) + 1) ^ 2 *
        ((k : ℝ) ^ 2 + 2 * (k : ℝ) / (β + 1) + 2 / ((β + 1) * (β + 2))) := by
  simpa only [one_mul, one_pow] using fracKernel_scaled_cell_moment_two hβ n k 1

/-- At degree $n = 1$, $T_{1, \alpha}(e_2; x) = x$ for every $\alpha \in [0, 1]$ and
$x \in [0, 1]$ because $b_{1, 0}^\alpha(x) = 1 - x$ and $b_{1, 1}^\alpha(x) = x$
(`arXiv:2409.17594v1`, Section 1, L58). -/
theorem alphaBernsteinOp_sq_deg_one_eq_id (α : ℝ) (hα0 : 0 ≤ α) (hα1 : α ≤ 1)
    (x : unitInterval) :
    alphaBernsteinOp 1 α hα0 hα1 (ContinuousMap.restrict unitInterval (.id ℝ) ^ 2) x = x := by
  have hf_eq : ContinuousMap.restrict unitInterval (.id ℝ) ^ 2 =
      ⟨fun u ↦ (u : ℝ) ^ 2,
        (continuousOn_id.pow 2).comp_continuous continuous_subtype_val Subtype.prop⟩ := by
    ext u; rfl
  rw [hf_eq, alphaBernsteinOp_apply_ext le_rfl α hα0 hα1 (fun u ↦ u ^ 2)
    (continuousOn_id.pow 2) x, Finset.sum_range_succ, Finset.sum_range_one,
    (alphaBernsteinBasis_one_deg α x).1, (alphaBernsteinBasis_one_deg α x).2]
  ring

/-- Counterexample showing that the $n \ge 2$ second-moment expression
$x^2 + \frac{n + 2(1 - \alpha)}{n^2} x(1 - x)$ for $T_{n, \alpha}(e_2; x)$ does not hold at
$n = 1$, $\alpha = 0$, $x = 1 / 2$: the actual operator value is $1 / 2$, whereas the $n \ge 2$
formula evaluates to $1 \ne 1 / 2$. -/
theorem alphaBernsteinOp_sq_counterexample_deg_one :
    let x : unitInterval := ⟨1 / 2, ⟨by norm_num, by norm_num⟩⟩
    alphaBernsteinOp 1 0 le_rfl zero_le_one
        (ContinuousMap.restrict unitInterval (.id ℝ) ^ 2) x = 1 / 2 ∧
      (x : ℝ) ^ 2 + ((1 : ℝ) + 2 * (1 - 0)) / (1 : ℝ) ^ 2 * (x : ℝ) * (1 - (x : ℝ)) = 1 ∧
      (1 / 2 : ℝ) ≠ 1 := by
  refine ⟨alphaBernsteinOp_sq_deg_one_eq_id 0 le_rfl zero_le_one
    ⟨1 / 2, ⟨by norm_num, by norm_num⟩⟩, by norm_num, by norm_num⟩

/-- Counterexample for Section 2, Lemma 1(3) (`\label{lemma1}`, L317, `arXiv:2409.17594v1`) at
degree $n = 1$, $\alpha = 0$, $\beta = 1$, and $x = 1 / 2$: $A_{1, 0}^1(e_2; 1 / 2) = 14 / 27$,
whereas the formula printed on L317 evaluates to $55 / 54 \ne 14 / 27$. -/
theorem affineFracKantorovichOp_sq_counterexample_deg_one :
    let x : unitInterval := ⟨1 / 2, ⟨by norm_num, by norm_num⟩⟩
    let μ₁ : C(unitInterval, ℝ) :=
      ⟨fun u ↦ (u : ℝ) ^ 2 / ((1 : ℝ) * (u : ℝ) * (1 + 1) + 1) ^ 2,
        Continuous.div (by fun_prop) (by fun_prop) fun u ↦ pow_ne_zero 2 (by linarith [u.2.1])⟩
    affineFracKantorovichOp 1 0 1 le_rfl zero_le_one one_pos
        (ContinuousMap.restrict (Icc (0 : ℝ) 2) (.id ℝ) ^ 2) x = 14 / 27 ∧
      (x : ℝ) ^ 2 + ((1 : ℝ) + 2 * (1 - 0)) / (1 : ℝ) ^ 2 * (x : ℝ) * (1 - (x : ℝ)) +
          (1 : ℝ) / (2 + 1) * alphaBernsteinOp 1 0 le_rfl zero_le_one μ₁ x = 55 / 54 ∧
      (14 / 27 : ℝ) ≠ 55 / 54 := by
  let x : unitInterval := ⟨1 / 2, ⟨by norm_num, by norm_num⟩⟩
  refine ⟨?_, ?_, by norm_num⟩
  · have hf_eq : ContinuousMap.restrict (Icc (0 : ℝ) 2) (.id ℝ) ^ 2 =
        ⟨fun u ↦ (u : ℝ) ^ 2,
          (continuousOn_id.pow 2).comp_continuous continuous_subtype_val Subtype.prop⟩ := by
      ext u; rfl
    rw [hf_eq, affineFracKantorovichOp_apply_ext 1 0 1 le_rfl zero_le_one one_pos
      (fun u ↦ u ^ 2) (continuousOn_id.pow 2) x, Finset.sum_range_succ, Finset.sum_range_one,
      fracKernel_scaled_cell_moment_two one_pos 1 0 (affineScaleFactor 1 0 1),
      fracKernel_scaled_cell_moment_two one_pos 1 1 (affineScaleFactor 1 1 1),
      (alphaBernsteinBasis_one_deg 0 x).1, (alphaBernsteinBasis_one_deg 0 x).2,
      affineScaleFactor_eq, affineScaleFactor_eq]
    norm_num [x]
  · rw [alphaBernsteinOp_apply, Finset.sum_range_succ, Finset.sum_range_one,
      (alphaBernsteinBasis_one_deg 0 x).1, (alphaBernsteinBasis_one_deg 0 x).2]
    change (x : ℝ) ^ 2 + ((1 : ℝ) + 2 * (1 - 0)) / (1 : ℝ) ^ 2 * (x : ℝ) * (1 - (x : ℝ)) +
        (1 : ℝ) / (2 + 1) *
          ((1 - (x : ℝ)) *
              ((sampleNode 1 0 : ℝ) ^ 2 / ((1 : ℝ) * (sampleNode 1 0 : ℝ) * (1 + 1) + 1) ^ 2) +
            (x : ℝ) *
              ((sampleNode 1 1 : ℝ) ^ 2 / ((1 : ℝ) * (sampleNode 1 1 : ℝ) * (1 + 1) + 1) ^ 2)) =
      55 / 54
    rw [coe_sampleNode le_rfl (by omega : 0 ≤ 1), coe_sampleNode le_rfl le_rfl]
    norm_num [x]

/-- Counterexample for Section 3, Lemma 2(4) (`\label{lemma3}`, L351–352, `arXiv:2409.17594v1`) at
degrees $n = 1, m = 1$, parameters $\alpha_1 = 0, \alpha_2 = 0 \in [0, 1]$ and
$\beta_1 = 1, \beta_2 = 1 \in (0, 1]$, and $p = (1 / 2, 1 / 2) \in I^2$:
$K_{1, 1, 0, 0}^{1, 1}(e_{20}; 1 / 2, 1 / 2) = 1 / 3$, whereas the expression printed on
L351–352 evaluates to $11 / 24 \ne 1 / 3$. -/
theorem bivariateFracKantorovichOp_coordX_sq_counterexample_deg_one :
    let x : unitInterval := ⟨1 / 2, ⟨by norm_num, by norm_num⟩⟩
    let p : unitInterval × unitInterval := (x, x)
    bivariateFracKantorovichOp 1 1 0 0 1 1 le_rfl zero_le_one le_rfl zero_le_one
        one_pos one_pos (bivariateCoordX ^ 2) p = 1 / 3 ∧
      (1 : ℝ) ^ 2 / ((1 : ℝ) + 1) ^ 2 *
          ((p.1 : ℝ) ^ 2 +
            ((1 : ℝ) + 2 * (1 - 0)) / (1 : ℝ) ^ 2 * (p.1 : ℝ) * (1 - (p.1 : ℝ))) +
        2 * (1 : ℝ) * (p.1 : ℝ) / ((1 + 1) * ((1 : ℝ) + 1) ^ 2) +
        2 / (((1 : ℝ) + 1) ^ 2 * (2 + 1) * (1 + 1)) = 11 / 24 ∧
      (1 / 3 : ℝ) ≠ 11 / 24 := by
  let x : unitInterval := ⟨1 / 2, ⟨by norm_num, by norm_num⟩⟩
  let p : unitInterval × unitInterval := (x, x)
  refine ⟨?_, by norm_num [p, x], by norm_num⟩
  have htensor : (bivariateCoordX ^ 2 : C(unitInterval × unitInterval, ℝ)) =
      ⟨fun q ↦ (ContinuousMap.restrict unitInterval (.id ℝ) ^ 2) q.1 *
        (1 : C(unitInterval, ℝ)) q.2, by fun_prop⟩ := by
    ext q; change (q.1 : ℝ) ^ 2 = (q.1 : ℝ) ^ 2 * 1; ring
  rw [htensor, bivariateFracKantorovichOp_tensor, fracAlphaBernsteinKantorovichOp_one,
    ContinuousMap.one_apply, mul_one]
  have hf_eq : ContinuousMap.restrict unitInterval (.id ℝ) ^ 2 =
      ⟨fun u ↦ (u : ℝ) ^ 2,
        (continuousOn_id.pow 2).comp_continuous continuous_subtype_val Subtype.prop⟩ := by
    ext u; rfl
  rw [hf_eq, fracAlphaBernsteinKantorovichOp_apply_ext 1 0 1 le_rfl zero_le_one one_pos
    (fun u ↦ u ^ 2) (continuousOn_id.pow 2) p.1, Finset.sum_range_succ, Finset.sum_range_one,
    fracKernel_unscaled_cell_moment_two one_pos 1 0,
    fracKernel_unscaled_cell_moment_two one_pos 1 1,
    (alphaBernsteinBasis_one_deg 0 p.1).1, (alphaBernsteinBasis_one_deg 0 p.1).2]
  norm_num [p, x]

/-- Counterexample for Section 3, Lemma 2(5) (`\label{lemma3}`, `main.tex:353-354`) at degrees
$n = 1, m = 1$, parameters $\alpha_1 = 0, \alpha_2 = 0 \in [0, 1]$ and
$\beta_1 = 1, \beta_2 = 1 \in (0, 1]$, and $p = (1 / 2, 1 / 2) \in I^2$:
$K_{1, 1, 0, 0}^{1, 1}(e_{02}; 1 / 2, 1 / 2) = 1 / 3$, whereas the expression printed on
`main.tex:353-354` evaluates to $11 / 24 \ne 1 / 3$. -/
theorem bivariateFracKantorovichOp_coordY_sq_counterexample_deg_one :
    let y : unitInterval := ⟨1 / 2, ⟨by norm_num, by norm_num⟩⟩
    let p : unitInterval × unitInterval := (y, y)
    bivariateFracKantorovichOp 1 1 0 0 1 1 le_rfl zero_le_one le_rfl zero_le_one
        one_pos one_pos (bivariateCoordY ^ 2) p = 1 / 3 ∧
      (1 : ℝ) ^ 2 / ((1 : ℝ) + 1) ^ 2 *
          ((p.2 : ℝ) ^ 2 +
            ((1 : ℝ) + 2 * (1 - 0)) / (1 : ℝ) ^ 2 * (p.2 : ℝ) * (1 - (p.2 : ℝ))) +
        2 * (1 : ℝ) * (p.2 : ℝ) / ((1 + 1) * ((1 : ℝ) + 1) ^ 2) +
        2 / (((1 : ℝ) + 1) ^ 2 * (2 + 1) * (1 + 1)) = 11 / 24 ∧
      (1 / 3 : ℝ) ≠ 11 / 24 := by
  let y : unitInterval := ⟨1 / 2, ⟨by norm_num, by norm_num⟩⟩
  let p : unitInterval × unitInterval := (y, y)
  refine ⟨?_, by norm_num [p, y], by norm_num⟩
  rw [bivariateFracKantorovichOp_coordY_sq_deg_one]
  norm_num [p, y]

end DegreeOneSecondMomentCounterexamples

/-! ### Item 4: Unrooted $\delta^2$ Arguments in Section 3, Theorems 3 and 4 -/

section BivariateModulusUnrootedCounterexamples

/-- Exact approximation error $|K_{10, 10, 1, 1}^{1, 1}(e_{10}; 0, 0) - e_{10}(0, 0)| = 1 / 22$ on
the first coordinate function $e_{10}(t, s) = t$ at $(0, 0) \in I^2$. -/
theorem bivariateFracKantorovichOp_coordX_ten_zero :
    |bivariateFracKantorovichOp 10 10 1 1 1 1 zero_le_one le_rfl zero_le_one le_rfl
        one_pos one_pos bivariateCoordX (0, 0) - bivariateCoordX (0, 0)| = 1 / 22 := by
  rw [bivariateFracKantorovichOp_coordX, bivariateCoordX_apply]
  norm_num

/-- Exact second central moments $\delta_{10, 1, 1}^2(0) = 1 / 363$ in both variables at
$n = m = 10$, $\alpha_1 = \alpha_2 = 1$, $\beta_1 = \beta_2 = 1$, and $(x, y) = (0, 0)$. -/
theorem bivariateDeltaSq_ten_one_one_zero :
    bivariateDeltaSqX 10 1 1 zero_le_one le_rfl one_pos 0 = 1 / 363 ∧
      bivariateDeltaSqY 10 1 1 zero_le_one le_rfl one_pos 0 = 1 / 363 := by
  have h : (fracAlphaBernsteinKantorovichOp 10 1 1 zero_le_one le_rfl one_pos).centralMoment 2
      (0 : unitInterval) = 1 / 363 := by
    rw [fracAlphaBernsteinKantorovichOp_centralMoment_two (by omega : 2 ≤ 10)]
    norm_num
  exact ⟨(bivariateDeltaSqX_def 10 1 1 zero_le_one le_rfl one_pos 0).trans h,
    (bivariateDeltaSqY_def 10 1 1 zero_le_one le_rfl one_pos 0).trans h⟩

/-- Complete and partial modulus bounds for $e_{10}(t, s) = t$ (`bivariateCoordX`): for all
$\delta_1 \ge 0$ and $\delta_2 \in \mathbb{R}$, $\omega(e_{10}; \delta_1, \delta_2) \le \delta_1$,
$\omega^1(e_{10}; \delta_1) \le \delta_1$, and $\omega^2(e_{10}; \delta_2) = 0$. -/
theorem bivariateCoordX_moduli_bounds {δ₁ : ℝ} (hδ₁ : 0 ≤ δ₁) (δ₂ : ℝ) :
    bivariateCoordX.bivariateCompleteModulus δ₁ δ₂ ≤ δ₁ ∧
      bivariateCoordX.partialModulusFst δ₁ ≤ δ₁ ∧
      bivariateCoordX.partialModulusSnd δ₂ = 0 := by
  refine ⟨?_, ?_, ?_⟩
  · rw [ContinuousMap.bivariateCompleteModulus_def]
    refine csSup_le ⟨0, Set.mem_union_left _ rfl⟩ fun r hr ↦ ?_
    rcases hr with rfl | ⟨p, q, hp1, _, rfl⟩
    · exact hδ₁
    · simpa [bivariateCoordX_apply] using hp1
  · rw [ContinuousMap.partialModulusFst_def]
    refine csSup_le ⟨0, Set.mem_union_left _ rfl⟩ fun r hr ↦ ?_
    rcases hr with rfl | ⟨x₁, x₂, _, hx, rfl⟩
    · exact hδ₁
    · simpa [bivariateCoordX_apply] using hx
  · refine le_antisymm ?_ (bivariateCoordX.partialModulusSnd_nonneg δ₂)
    rw [ContinuousMap.partialModulusSnd_def]
    refine csSup_le ⟨0, Set.mem_union_left _ rfl⟩ fun r hr ↦ ?_
    rcases hr with rfl | ⟨x, _, _, _, rfl⟩
    · exact le_rfl
    · simp [bivariateCoordX_apply]

/-- Counterexample to the literal unrooted statement of Section 3, Theorem 3 (`\label{complete}`,
L374, `arXiv:2409.17594v1`): for $f = e_{10} \in C(I^2, \mathbb{R})$, $(x, y) = (0, 0) \in I^2$,
$n = m = 10 \ge 2$, $\alpha_1 = \alpha_2 = 1 \in [0, 1]$, and $\beta_1 = \beta_2 = 1 \in (0, 1]$,
$4\,\omega(e_{10}; \delta_{10, 1, 1}^2(0), \delta_{10, 1, 1}^2(0)) \le 4 / 363 < 1 / 22$. -/
theorem theorem3_literal_unrooted_false :
    4 * bivariateCoordX.bivariateCompleteModulus
        (bivariateDeltaSqX 10 1 1 zero_le_one le_rfl one_pos 0)
        (bivariateDeltaSqY 10 1 1 zero_le_one le_rfl one_pos 0) <
      |bivariateFracKantorovichOp 10 10 1 1 1 1 zero_le_one le_rfl zero_le_one le_rfl
          one_pos one_pos bivariateCoordX (0, 0) - bivariateCoordX (0, 0)| := by
  obtain ⟨hδx, hδy⟩ := bivariateDeltaSq_ten_one_one_zero
  rw [hδx, hδy, bivariateFracKantorovichOp_coordX_ten_zero]
  have hmod := (bivariateCoordX_moduli_bounds (δ₁ := 1 / 363) (by norm_num) (1 / 363)).1
  linarith

/-- Counterexample to the literal unrooted statement of Section 3, Theorem 4 (`\label{partial}`,
L406, `arXiv:2409.17594v1`): for $f = e_{10} \in C(I^2, \mathbb{R})$, $(x, y) = (0, 0) \in I^2$,
$n = m = 10 \ge 2$, $\alpha_1 = \alpha_2 = 1 \in [0, 1]$, and $\beta_1 = \beta_2 = 1 \in (0, 1]$,
$2(\omega^1(e_{10}; \delta_{10, 1, 1}^2(0)) + \omega^2(e_{10}; \delta_{10, 1, 1}^2(0))) \le
2 / 363 < 1 / 22$. -/
theorem theorem4_literal_unrooted_false :
    2 * (bivariateCoordX.partialModulusFst
          (bivariateDeltaSqX 10 1 1 zero_le_one le_rfl one_pos 0) +
        bivariateCoordX.partialModulusSnd
          (bivariateDeltaSqY 10 1 1 zero_le_one le_rfl one_pos 0)) <
      |bivariateFracKantorovichOp 10 10 1 1 1 1 zero_le_one le_rfl zero_le_one le_rfl
          one_pos one_pos bivariateCoordX (0, 0) - bivariateCoordX (0, 0)| := by
  obtain ⟨hδx, hδy⟩ := bivariateDeltaSq_ten_one_one_zero
  rw [hδx, hδy, bivariateFracKantorovichOp_coordX_ten_zero]
  obtain ⟨_, hfst, hsnd⟩ := bivariateCoordX_moduli_bounds (δ₁ := 1 / 363) (by norm_num) (1 / 363)
  linarith

end BivariateModulusUnrootedCounterexamples

/-! ### Item 5: Multiplicative vs. Additive Bivariate Lipschitz Class (`main.tex:461-470`) -/

section BivariateLipschitzCounterexamples

/-- For any $M, \gamma_1 \in \mathbb{R}$ and $\gamma_2 > 0$, the non-constant coordinate projection
$e_{10}(t, s) = t$ fails the multiplicative condition `IsBivariateLipschitz M γ₁ γ₂` of Definition 6
(`main.tex:461-465`). -/
theorem not_isBivariateLipschitz_bivariateCoordX (M γ₁ : ℝ) {γ₂ : ℝ} (hγ₂ : 0 < γ₂) :
    ¬ IsBivariateLipschitz M γ₁ γ₂ bivariateCoordX := by
  intro hf
  have h := hf (1, 0) (0, 0)
  have h10 : |bivariateCoordX (1, 0) - bivariateCoordX (0, 0)| = 1 := by
    rw [bivariateCoordX_apply, bivariateCoordX_apply]
    norm_num
  have hrhs : M * |((1 : unitInterval) : ℝ) - ((0 : unitInterval) : ℝ)| ^ γ₁ *
      |((0 : unitInterval) : ℝ) - ((0 : unitInterval) : ℝ)| ^ γ₂ = 0 := by
    rw [sub_self, abs_zero, Real.zero_rpow hγ₂.ne', mul_zero]
  rw [h10, hrhs] at h
  linarith

/-- Counterexample showing that for the additive Lipschitz class `IsAdditiveBivariateLipschitz` on
$I^2$, the multiplicative right-hand side $M [\delta_n^2(x)]^{\gamma_1 / 2}
[\delta_m^2(y)]^{\gamma_2 / 2}$ of Theorem 6 (`main.tex:468`) fails for $f = e_{10}$ with $M = 1$,
$\gamma_1 = \gamma_2 = 1$, $n = m = 10$, $\alpha_1 = \alpha_2 = \beta_1 = \beta_2 = 1$, and
$(x, y) = (0, 0)$: $\frac{1}{363} < \frac{1}{22}$. -/
theorem additiveLipschitz_multiplicative_bound_false :
    IsAdditiveBivariateLipschitz 1 1 1 bivariateCoordX ∧
      1 * (bivariateDeltaSqX 10 1 1 zero_le_one le_rfl one_pos 0) ^ ((1 : ℝ) / 2) *
          (bivariateDeltaSqY 10 1 1 zero_le_one le_rfl one_pos 0) ^ ((1 : ℝ) / 2) <
        |bivariateFracKantorovichOp 10 10 1 1 1 1 zero_le_one le_rfl zero_le_one le_rfl
            one_pos one_pos bivariateCoordX (0, 0) - bivariateCoordX (0, 0)| := by
  refine ⟨isAdditiveBivariateLipschitz_bivariateCoordX le_rfl 1, ?_⟩
  obtain ⟨hδx, hδy⟩ := bivariateDeltaSq_ten_one_one_zero
  rw [hδx, hδy, bivariateFracKantorovichOp_coordX_ten_zero, one_mul,
    ← Real.rpow_add (by norm_num : (0 : ℝ) < 1 / 363)]
  norm_num

end BivariateLipschitzCounterexamples

end Papers.arxiv_2409_17594
