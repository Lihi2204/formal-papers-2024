module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Saori Morimoto, Makoto Katori, Tomoyuki
   Shirai, "Generalized Eigenspaces and Pseudospectra of Nonnormal and Defective Matrix-Valued
   Dynamical Systems", arXiv:2411.06472 (v1), https://arxiv.org/abs/2411.06472. Original paper
   copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
public import Papers.arxiv_2411_06472.Eigenvalues
public import Papers.arxiv_2411_06472.Model
public import Papers.arxiv_2411_06472.OutlierAsymptotics

import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.SpecialFunctions.Complex.Arg
import Mathlib.Analysis.SpecialFunctions.Complex.LogDeriv
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Arctan
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Topology.MetricSpace.Contracting
import Mathlib.Topology.Order.IntermediateValue

/-!
# Non-Outlier Circular Eigenvalue Asymptotics

Circular asymptotic spectral analysis for the rank-1 perturbed nilpotent Toeplitz dynamical system
$S^{(b)}(t, \delta J) = S^{t+1} + b S^{t+2} + \delta J$:
1. Exact algebraic polynomial identity when $p_1(t) = p_2(t)$ and convergence of the $p_1(t)$
   non-outlier nonzero eigenvalues to the punctured $(p_1(t)+1)$-st roots of unity on the circle
   of radius $1 + b$ for any $b > -1$ when $p_1(t) = p_2(t) \to \infty$ under the sharp
   interior-root exclusion condition $|\beta_k| \le \theta \alpha_k$ ($0 \le \theta < 1$)
   (Proposition 2.4).
2. Sharp $b = 0$ remainder-ratio corollary ($n_k - p_1(t_k)(t_k + 1) \ge c (t_k + 1)$ with
   $c > 1/2$) without divisibility assumptions.
3. Three compiling counterexamples to literal Proposition 2.4 (`thm:ev3`): one in the constant
   $p_1(t) = p_2(t) = 3$ regime, and two IVT families with $p_1(t) = p_2(t) \to \infty$ crossing
   the $\beta > \alpha$ interior-root boundary (non-divisible $b = 0$, and divisible $b = 10$).

## Main declarations

- `eigenPoly_mul_one_sub_sq_eq`: exact identity for $(1 - w)^2 P_{n, t, b, \delta}((1 + b) w)$
  when $p_1(t) = p_2(t)$.
- `proposition_nonoutlier_circle_config`, `proposition_nonoutlier_circle_config_b_zero`:
  sharp repaired Proposition 2.4 (`thm:ev3`) for general $b > -1$ and for $b = 0$.
- `counterexample_prop_ev3_constant_p1`, `counterexample_prop_ev3_nondiv_interior`,
  `counterexample_prop_ev3_div_b_large`: counterexamples to literal Proposition 2.4 in the
  constant-$p_1(t)$ regime and in the $p_1(t) = p_2(t) \to \infty$ regime with $\beta > \alpha$.

## Source correspondence

- `arXiv:2411.06472v1` (`MKS_KIAS_2024_e3a_submit.tex`), Section 2:
  - Proposition 2.4 (`thm:ev3`): `eigenPoly_mul_one_sub_sq_eq`,
    `proposition_nonoutlier_circle_config`, `proposition_nonoutlier_circle_config_b_zero`,
    `counterexample_prop_ev3_constant_p1`, `counterexample_prop_ev3_nondiv_interior`,
    `counterexample_prop_ev3_div_b_large`.
-/

public section

namespace Papers.arxiv_2411_06472

open BigOperators Filter Topology

/-! ### Proposition 2.4: Non-Outlier Circular Configuration -/

private lemma one_sub_sq_mul_weighted_sum (m : ℕ) (γ w : ℂ) :
    (1 - w) ^ 2 * ∑ k ∈ Finset.range (m + 1), (1 - ((m - k : ℕ) : ℂ) * γ) * w ^ k =
      (1 - (m : ℂ) * γ) + (((m + 1 : ℕ) : ℂ) * γ - 1) * w -
        ((1 - w) + γ) * w ^ (m + 1) := by
  induction m with
  | zero => simp; ring
  | succ m ih =>
    have hgeom : (1 - w) * ∑ k ∈ Finset.range (m + 1), w ^ k = 1 - w ^ (m + 1) := by
      rw [Finset.mul_sum, Finset.sum_congr rfl fun k _ ↦
        (show (1 - w) * w ^ k = w ^ k - w ^ (k + 1) by rw [pow_succ]; ring),
        Finset.sum_range_sub' (fun k ↦ w ^ k) (m + 1), pow_zero]
    have hsplit : ∑ k ∈ Finset.range (m + 2), (1 - ((m + 1 - k : ℕ) : ℂ) * γ) * w ^ k =
        (∑ k ∈ Finset.range (m + 1), (1 - ((m - k : ℕ) : ℂ) * γ) * w ^ k) -
          γ * (∑ k ∈ Finset.range (m + 1), w ^ k) + w ^ (m + 1) := by
      rw [Finset.sum_range_succ, Nat.sub_self, Nat.cast_zero, zero_mul, sub_zero, one_mul,
        Finset.mul_sum, ← Finset.sum_sub_distrib]
      congr 1; refine Finset.sum_congr rfl fun k hk ↦ ?_
      have hkle : k ≤ m := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
      rw [show m + 1 - k = (m - k) + 1 by omega, Nat.cast_add, Nat.cast_one]; ring
    rw [hsplit, mul_add, mul_sub, ih,
      show (1 - w) ^ 2 * (γ * ∑ k ∈ Finset.range (m + 1), w ^ k) =
        γ * (1 - w) * ((1 - w) * ∑ k ∈ Finset.range (m + 1), w ^ k) by ring,
      hgeom, pow_succ w (m + 1)]
    push_cast; ring

/-- Exact polynomial identity when $p_1(t) = p_2(t)$ and $1 + b \ne 0$: multiplying
$P_{n, t, b, \delta}((1 + b) w) / (1 + b)^{p_1(t) + 1}$ by $\eta (1 - w)^2$ yields
$w^{p_1(t) + 1} (\eta (1 - w)^2 + (1 - w) + \gamma) - (\alpha + \beta w)$. -/
theorem eigenPoly_mul_one_sub_sq_eq {n t : ℕ} (hn : 2 ≤ n) (hp : p1 n t = p2 n t)
    {b δ : ℂ} (hb : 1 + b ≠ 0) (hδ : δ ≠ 0) (w : ℂ) :
    let η := (1 + b) / ((n : ℂ) * δ)
    let γ := gammaParam n t b
    let α := 1 - (p1 n t : ℂ) * γ
    let β := ((p1 n t + 1 : ℕ) : ℂ) * γ - 1
    η * (1 - w) ^ 2 * ((eigenPoly n t b δ).eval ((1 + b) * w) / (1 + b) ^ (p1 n t + 1)) =
      w ^ (p1 n t + 1) * (η * (1 - w) ^ 2 + (1 - w) + γ) - (α + β * w) := by
  intro η γ α β
  have hn0 : (n : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hrep := (eigenEqPolyRepaired_eq_eigenPoly_div (n := n) (t := t) (by omega) hb δ
    ((1 + b) * w)).symm
  have hcorr : eigenEqCorrection n t b ((1 + b) * w) = 0 := by
    rw [eigenEqCorrection_def]; split_ifs with h
    · exfalso; have := h.1; have := hp; omega
    · rfl
  rw [hrep, eigenEqPolyRepaired_def, hcorr, mul_zero, sub_zero, mul_div_cancel_left₀ w hb]
  have hηmul : η * ((n : ℂ) * δ / (1 + b)) = 1 := by simp only [η]; field_simp [hb, hn0, hδ]
  have hsum_eq :
      ∑ k ∈ Finset.range (p1 n t + 1),
        (1 - ((p1 n t - k : ℕ) : ℂ) *
          (((t + 1 : ℕ) : ℂ) / (n : ℂ) + b / ((1 + b) * (n : ℂ)))) * w ^ k =
      ∑ k ∈ Finset.range (p1 n t + 1), (1 - ((p1 n t - k : ℕ) : ℂ) * γ) * w ^ k := by
    simp only [γ, gammaParam_def]
  rw [hsum_eq]
  calc η * (1 - w) ^ 2 * (w ^ (p1 n t + 1) - ((n : ℂ) * δ / (1 + b)) *
        ∑ k ∈ Finset.range (p1 n t + 1), (1 - ((p1 n t - k : ℕ) : ℂ) * γ) * w ^ k)
      = η * (1 - w) ^ 2 * w ^ (p1 n t + 1) - (η * ((n : ℂ) * δ / (1 + b))) *
          ((1 - w) ^ 2 * ∑ k ∈ Finset.range (p1 n t + 1),
            (1 - ((p1 n t - k : ℕ) : ℂ) * γ) * w ^ k) := by ring
    _ = η * (1 - w) ^ 2 * w ^ (p1 n t + 1) - (α + β * w - ((1 - w) + γ) * w ^ (p1 n t + 1)) := by
        rw [hηmul, one_mul, one_sub_sq_mul_weighted_sum]
    _ = w ^ (p1 n t + 1) * (η * (1 - w) ^ 2 + (1 - w) + γ) - (α + β * w) := by ring

private lemma abs_arg_le_arctan_of_im_le {z : ℂ} {r : ℝ} (hre : 0 < z.re)
    (him : |z.im| ≤ r * z.re) : |z.arg| ≤ Real.arctan r := by
  have hlt : |z.arg| < Real.pi / 2 := Complex.abs_arg_lt_pi_div_two_iff.mpr (Or.inl hre)
  have harg : z.arg = Real.arctan (z.im / z.re) := by
    rw [← Complex.tan_arg, Real.arctan_tan (abs_lt.mp hlt).1 (abs_lt.mp hlt).2]
  have hdiv : |z.im / z.re| ≤ r := by
    rw [abs_div, abs_of_pos hre, div_le_iff₀ hre]; exact him
  rw [harg, abs_le]
  exact ⟨by rw [← Real.arctan_neg]; exact Real.arctan_mono (abs_le.mp hdiv).1,
    Real.arctan_mono (abs_le.mp hdiv).2⟩

private lemma norm_one_sub_exp_ge {M : ℕ} (hM : 40 ≤ M) {u : ℂ}
    (hre_lo : -(1 / 20 : ℝ) ≤ u.re) (him_lo : Real.pi / (M : ℝ) ≤ u.im)
    (him_hi : u.im ≤ 2 * Real.pi - Real.pi / (M : ℝ)) :
    14 / (5 * (M : ℝ)) ≤ ‖1 - Complex.exp u‖ := by
  have hMpos : (0 : ℝ) < (M : ℝ) := Nat.cast_pos.mpr (by omega)
  have hM40 : (40 : ℝ) ≤ (M : ℝ) := by exact_mod_cast hM
  set α : ℝ := Real.pi / (2 * (M : ℝ))
  have hα_pos : 0 < α := by positivity
  have hα_le : α ≤ 1 / 20 := by
    simp only [α]; rw [div_le_div_iff₀ (by positivity) (by norm_num)]; linarith [Real.pi_le_four]
  have hα_pi2 : α ≤ Real.pi / 2 := by
    simp only [α]; rw [div_le_div_iff₀ (by positivity) (by norm_num)]; nlinarith [Real.pi_pos]
  have hsin_α_le : Real.sin α ≤ Real.sin (u.im / 2) := by
    have hα_eq : Real.pi / (M : ℝ) / 2 = α := by simp only [α]; ring
    by_cases hy : u.im / 2 ≤ Real.pi / 2
    · exact Real.strictMonoOn_sin.monotoneOn ⟨by linarith [Real.pi_pos], hα_pi2⟩
        ⟨by linarith [Real.pi_pos], hy⟩ (by linarith)
    · rw [← Real.sin_pi_sub (u.im / 2)]
      exact Real.strictMonoOn_sin.monotoneOn ⟨by linarith [Real.pi_pos], hα_pi2⟩
        ⟨by linarith [Real.pi_pos], by linarith⟩ (by linarith)
  have hsin_lo : 297 / (200 * (M : ℝ)) ≤ Real.sin (u.im / 2) := by
    have hcube := Real.sin_gt_sub_cube hα_pos
    have hα3 : α ^ 3 / 6 ≤ α / 100 := by
      have hα2 : α ^ 2 / 6 ≤ 1 / 100 := by nlinarith
      have : α ^ 3 / 6 = α * (α ^ 2 / 6) := by ring
      nlinarith
    have hpi3 : 297 / (200 * (M : ℝ)) ≤ 99 / 100 * α := by
      simp only [α]
      rw [show 99 / 100 * (Real.pi / (2 * (M : ℝ))) = 99 * Real.pi / (200 * (M : ℝ)) by ring,
        div_le_div_iff_of_pos_right (by positivity)]
      linarith [Real.pi_gt_three]
    linarith
  have hexp_lo : (39 / 40 : ℝ) ≤ Real.exp (u.re / 2) := by
    linarith [Real.add_one_le_exp (-(1 / 40 : ℝ)),
      Real.exp_le_exp.mpr (by linarith : -(1 / 40 : ℝ) ≤ u.re / 2)]
  have hsq : (2 * Real.exp (u.re / 2) * Real.sin (u.im / 2)) ^ 2 ≤ ‖1 - Complex.exp u‖ ^ 2 := by
    rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply]
    simp only [Complex.sub_re, Complex.sub_im, Complex.one_re, Complex.one_im,
      Complex.exp_re, Complex.exp_im, zero_sub]
    have hcos : Real.cos u.im = 1 - 2 * Real.sin (u.im / 2) ^ 2 := by
      have h := Real.cos_two_mul (u.im / 2)
      rw [mul_div_cancel₀ u.im two_ne_zero] at h
      linarith [Real.sin_sq_add_cos_sq (u.im / 2)]
    have hexp2 : Real.exp (u.re / 2) ^ 2 = Real.exp u.re := by rw [sq, ← Real.exp_add, add_halves]
    have hsc := Real.cos_sq_add_sin_sq u.im
    have hcomb : (1 - Real.exp u.re * Real.cos u.im) * (1 - Real.exp u.re * Real.cos u.im) +
        -(Real.exp u.re * Real.sin u.im) * -(Real.exp u.re * Real.sin u.im) =
        (1 - Real.exp u.re) ^ 2 + 4 * Real.exp u.re * Real.sin (u.im / 2) ^ 2 := by
      calc _ = 1 - 2 * Real.exp u.re * Real.cos u.im +
              Real.exp u.re ^ 2 * (Real.cos u.im ^ 2 + Real.sin u.im ^ 2) := by ring
        _ = 1 - 2 * Real.exp u.re * (1 - 2 * Real.sin (u.im / 2) ^ 2) +
              Real.exp u.re ^ 2 * 1 := by rw [hsc, hcos]
        _ = _ := by ring
    have h4 : (2 * Real.exp (u.re / 2) * Real.sin (u.im / 2)) ^ 2 =
        4 * Real.exp u.re * Real.sin (u.im / 2) ^ 2 := by
      calc _ = 4 * Real.exp (u.re / 2) ^ 2 * Real.sin (u.im / 2) ^ 2 := by ring
        _ = _ := by rw [hexp2]
    rw [hcomb, h4]; nlinarith [sq_nonneg (1 - Real.exp u.re)]
  have hprod_ge : 14 / (5 * (M : ℝ)) ≤ 2 * Real.exp (u.re / 2) * Real.sin (u.im / 2) := by
    have h1 := mul_le_mul hexp_lo hsin_lo (by positivity) (Real.exp_nonneg _)
    have h2 : 14 / (5 * (M : ℝ)) ≤ 2 * (39 / 40) * (297 / (200 * (M : ℝ))) := by
      rw [show 2 * (39 / 40 : ℝ) * (297 / (200 * (M : ℝ))) = 11583 / (4000 * (M : ℝ)) by ring,
        div_le_div_iff₀ (by positivity) (by positivity)]
      linarith
    linarith
  have hprod_nn : 0 ≤ 2 * Real.exp (u.re / 2) * Real.sin (u.im / 2) :=
    le_trans (by positivity) hprod_ge
  nlinarith [norm_nonneg (1 - Complex.exp u)]

private lemma norm_le_norm_add_ofReal {z : ℂ} {γ : ℝ} (hre : 0 ≤ z.re) (hγ : 0 ≤ γ) :
    ‖z‖ ≤ ‖z + (γ : ℂ)‖ := by
  have hsq : ‖z‖ ^ 2 ≤ ‖z + (γ : ℂ)‖ ^ 2 := by
    rw [← Complex.normSq_eq_norm_sq, ← Complex.normSq_eq_norm_sq,
      Complex.normSq_apply, Complex.normSq_apply]
    simp only [Complex.add_re, Complex.add_im, Complex.ofReal_re, Complex.ofReal_im, add_zero]
    nlinarith
  nlinarith [norm_nonneg z, norm_nonneg (z + (γ : ℂ))]

private def circleBox (M : ℕ) (A θ : ℝ) : Set ℂ :=
  {u : ℂ | -(2 * Real.log (M : ℝ) / (M : ℝ)) ≤ u.re ∧ u.re ≤ 0 ∧
    θ - A / (M : ℝ) ≤ u.im ∧ u.im ≤ θ + A / (M : ℝ)}

private def circleDen (γ η : ℝ) (w : ℂ) : ℂ :=
  (η : ℂ) * (1 - w) ^ 2 + (1 - w) + (γ : ℂ)

private noncomputable def circleMap (M : ℕ) (α β γ η θ : ℝ) (u : ℂ) : ℂ :=
  (θ : ℂ) * Complex.I + (1 / (M : ℂ)) *
    (Complex.log ((α : ℂ) + (β : ℂ) * Complex.exp u) -
      Complex.log (circleDen γ η (Complex.exp u)))

private lemma circleBox_convex (M : ℕ) (A θ : ℝ) : Convex ℝ (circleBox M A θ) := by
  intro x hx y hy p q hp hq hpq
  rcases hx with ⟨hx1, hx2, hx3, hx4⟩
  rcases hy with ⟨hy1, hy2, hy3, hy4⟩
  have h1 := mul_le_mul_of_nonneg_left hx1 hp; have h2 := mul_le_mul_of_nonneg_left hy1 hq
  have h3 := mul_le_mul_of_nonneg_left hx3 hp; have h4 := mul_le_mul_of_nonneg_left hy3 hq
  have h5 := mul_le_mul_of_nonneg_left hx4 hp; have h6 := mul_le_mul_of_nonneg_left hy4 hq
  have hc1 : p * -(2 * Real.log (M : ℝ) / (M : ℝ)) + q * -(2 * Real.log (M : ℝ) / (M : ℝ)) =
      -(2 * Real.log (M : ℝ) / (M : ℝ)) := by rw [← add_mul, hpq, one_mul]
  have hc3 : p * (θ - A / (M : ℝ)) + q * (θ - A / (M : ℝ)) = θ - A / (M : ℝ) := by
    rw [← add_mul, hpq, one_mul]
  have hc4 : p * (θ + A / (M : ℝ)) + q * (θ + A / (M : ℝ)) = θ + A / (M : ℝ) := by
    rw [← add_mul, hpq, one_mul]
  refine ⟨?_, ?_, ?_, ?_⟩ <;>
    simp only [Complex.add_re, Complex.add_im, Complex.real_smul, Complex.mul_re, Complex.mul_im,
      Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero, add_zero] <;>
    nlinarith

private lemma circleBox_isClosed (M : ℕ) (A θ : ℝ) : IsClosed (circleBox M A θ) := by
  have hEq : circleBox M A θ =
      Complex.re ⁻¹' Set.Icc (-(2 * Real.log (M : ℝ) / (M : ℝ))) 0 ∩
      Complex.im ⁻¹' Set.Icc (θ - A / (M : ℝ)) (θ + A / (M : ℝ)) := by
    ext u
    simp only [circleBox, Set.mem_inter_iff, Set.mem_preimage, Set.mem_Icc, Set.mem_ofPred_eq]
    tauto
  rw [hEq]
  exact (isClosed_Icc.preimage Complex.continuous_re).inter
    (isClosed_Icc.preimage Complex.continuous_im)

private lemma circleBox_estimates {M : ℕ} (hM40 : 40 ≤ M)
    (hMlog : 2 * Real.log (M : ℝ) / (M : ℝ) ≤ 1 / 20)
    {θ_bd A α β γ η θ : ℝ} (hθ0 : 0 ≤ θ_bd) (hθ1 : θ_bd < 1) (hA_lt : A < Real.pi)
    (hαβ : α + β = γ) (hβα : |β| ≤ θ_bd * α) (hβ_lo : -(1 / 10 : ℝ) ≤ β)
    (hγ_lo : 9 / (10 * (M : ℝ)) ≤ γ) (hγ_hi : γ ≤ 6 / (5 * (M : ℝ)))
    (hη_nn : 0 ≤ η) (hη : 4 * η ≤ 1 / (20 * (M : ℝ)))
    (hθ_lo : 2 * Real.pi / (M : ℝ) ≤ θ) (hθ_hi : θ ≤ 2 * Real.pi - 2 * Real.pi / (M : ℝ))
    {u : ℂ} (hu : u ∈ circleBox M A θ) :
    (1 - θ_bd) * α ≤ ((α : ℂ) + (β : ℂ) * Complex.exp u).re ∧
    ‖(α : ℂ) + (β : ℂ) * Complex.exp u‖ ≤ γ + 1 / 10 * ‖1 - Complex.exp u‖ ∧
    |((α : ℂ) + (β : ℂ) * Complex.exp u).arg| ≤ Real.arctan (θ_bd / (1 - θ_bd)) ∧
    17 / (20 * (M : ℝ)) ≤ (circleDen γ η (Complex.exp u)).re ∧
    14 / (5 * (M : ℝ)) ≤ ‖1 - Complex.exp u‖ ∧
    ‖1 - Complex.exp u‖ - 1 / (20 * (M : ℝ)) ≤ ‖circleDen γ η (Complex.exp u)‖ ∧
    ‖circleDen γ η (Complex.exp u)‖ ≤ 3 := by
  have hMpos : (0 : ℝ) < (M : ℝ) := Nat.cast_pos.mpr (by omega)
  have hM40r : (40 : ℝ) ≤ (M : ℝ) := by exact_mod_cast hM40
  have hγpos : 0 < γ := lt_of_lt_of_le (by positivity) hγ_lo
  have hαpos : 0 < α := by
    have h1 : γ ≤ (1 + θ_bd) * α := by linarith [(abs_le.mp hβα).2]
    nlinarith
  have hexp1 : ‖Complex.exp u‖ ≤ 1 := by
    rw [Complex.norm_exp]; exact Real.exp_le_one_iff.mpr hu.2.1
  have h1w : ‖1 - Complex.exp u‖ ≤ 2 :=
    (norm_sub_le 1 _).trans (by rw [norm_one]; linarith)
  have hηw : ‖(η : ℂ) * (1 - Complex.exp u) ^ 2‖ ≤ 1 / (20 * (M : ℝ)) := by
    rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg hη_nn, norm_pow]
    have hsq : ‖1 - Complex.exp u‖ ^ 2 ≤ 4 := by nlinarith [norm_nonneg (1 - Complex.exp u)]
    nlinarith
  have hβnorm : ‖(β : ℂ) * Complex.exp u‖ ≤ |β| := by
    rw [norm_mul, Complex.norm_real, Real.norm_eq_abs]
    exact mul_le_of_le_one_right (abs_nonneg β) hexp1
  have hβre : |((β : ℂ) * Complex.exp u).re| ≤ θ_bd * α :=
    (Complex.abs_re_le_norm _).trans (hβnorm.trans hβα)
  have hβim : |((β : ℂ) * Complex.exp u).im| ≤ θ_bd * α :=
    (Complex.abs_im_le_norm _).trans (hβnorm.trans hβα)
  have hnum_re : (1 - θ_bd) * α ≤ ((α : ℂ) + (β : ℂ) * Complex.exp u).re := by
    simp only [Complex.add_re, Complex.ofReal_re]; linarith [(abs_le.mp hβre).1]
  have hnum_im : |((α : ℂ) + (β : ℂ) * Complex.exp u).im| ≤
      θ_bd / (1 - θ_bd) * ((α : ℂ) + (β : ℂ) * Complex.exp u).re := by
    simp only [Complex.add_im, Complex.ofReal_im, zero_add]
    have hmul : θ_bd * α = θ_bd / (1 - θ_bd) * ((1 - θ_bd) * α) := by
      field_simp [show (1 : ℝ) - θ_bd ≠ 0 by linarith]
    have hle := mul_le_mul_of_nonneg_left hnum_re (show 0 ≤ θ_bd / (1 - θ_bd) by positivity)
    linarith
  have hnum_norm : ‖(α : ℂ) + (β : ℂ) * Complex.exp u‖ ≤ γ + 1 / 10 * ‖1 - Complex.exp u‖ := by
    by_cases hβ0 : 0 ≤ β
    · have h1 := (norm_add_le (α : ℂ) ((β : ℂ) * Complex.exp u)).trans
        (add_le_add le_rfl hβnorm)
      rw [Complex.norm_real, Real.norm_of_nonneg hαpos.le, abs_of_nonneg hβ0] at h1
      linarith [norm_nonneg (1 - Complex.exp u)]
    · have hβabs : |β| ≤ 1 / 10 := by rw [abs_of_neg (not_le.mp hβ0)]; linarith
      have hid : (α : ℂ) + (β : ℂ) * Complex.exp u =
          (γ : ℂ) - (β : ℂ) * (1 - Complex.exp u) := by
        rw [← hαβ]; push_cast; ring
      rw [hid]
      have h1 := norm_sub_le (γ : ℂ) ((β : ℂ) * (1 - Complex.exp u))
      rw [Complex.norm_real, Real.norm_of_nonneg hγpos.le, norm_mul, Complex.norm_real,
        Real.norm_eq_abs] at h1
      nlinarith [norm_nonneg (1 - Complex.exp u)]
  have h1re : 0 ≤ (1 - Complex.exp u).re := by
    simp only [Complex.sub_re, Complex.one_re]; linarith [Complex.re_le_norm (Complex.exp u)]
  have hD_re : 17 / (20 * (M : ℝ)) ≤ (circleDen γ η (Complex.exp u)).re := by
    have hηre := (abs_le.mp ((Complex.abs_re_le_norm _).trans hηw)).1
    have h17 : 9 / (10 * (M : ℝ)) - 1 / (20 * (M : ℝ)) = 17 / (20 * (M : ℝ)) := by ring
    simp only [circleDen, Complex.add_re, Complex.ofReal_re]; linarith
  have h1w_lo : 14 / (5 * (M : ℝ)) ≤ ‖1 - Complex.exp u‖ := by
    have hA_div : A / (M : ℝ) ≤ Real.pi / (M : ℝ) :=
      div_le_div_of_nonneg_right hA_lt.le hMpos.le
    have h2pi : 2 * Real.pi / (M : ℝ) - Real.pi / (M : ℝ) = Real.pi / (M : ℝ) := by ring
    exact norm_one_sub_exp_ge hM40 (u := u) (by linarith [hu.1, hMlog])
      (by linarith [hu.2.2.1, hθ_lo, hA_div, h2pi])
      (by linarith [hu.2.2.2, hθ_hi, hA_div, h2pi])
  have hD_lo : ‖1 - Complex.exp u‖ - 1 / (20 * (M : ℝ)) ≤ ‖circleDen γ η (Complex.exp u)‖ := by
    have hge := norm_le_norm_add_ofReal h1re hγpos.le
    have htri := norm_sub_norm_le ((1 - Complex.exp u) + (γ : ℂ))
      (-((η : ℂ) * (1 - Complex.exp u) ^ 2))
    rw [sub_neg_eq_add, norm_neg,
      show (1 - Complex.exp u) + (γ : ℂ) + (η : ℂ) * (1 - Complex.exp u) ^ 2 =
        circleDen γ η (Complex.exp u) by simp only [circleDen]; ring] at htri
    linarith
  have hD_hi : ‖circleDen γ η (Complex.exp u)‖ ≤ 3 := by
    have h1 := (norm_add_le ((η : ℂ) * (1 - Complex.exp u) ^ 2 + (1 - Complex.exp u))
      (γ : ℂ)).trans (add_le_add (norm_add_le _ _) le_rfl)
    simp only [circleDen]
    rw [Complex.norm_real, Real.norm_of_nonneg hγpos.le] at h1
    have hM6 : 6 / (5 * (M : ℝ)) ≤ 1 / 20 := by
      rw [div_le_div_iff₀ (by positivity) (by norm_num)]; linarith
    have hM20 : 1 / (20 * (M : ℝ)) ≤ 1 / 800 := by
      rw [div_le_div_iff₀ (by positivity) (by norm_num)]; linarith
    linarith
  exact ⟨hnum_re, hnum_norm, abs_arg_le_arctan_of_im_le (by nlinarith) hnum_im,
    hD_re, h1w_lo, hD_lo, hD_hi⟩

private lemma circleBox_mapsTo {M : ℕ} (hM40 : 40 ≤ M)
    (hMlog : 2 * Real.log (M : ℝ) / (M : ℝ) ≤ 1 / 20)
    {θ_bd A α β γ η θ : ℝ} (hθ0 : 0 ≤ θ_bd) (hθ1 : θ_bd < 1)
    (hA_eq : A = Real.arctan (θ_bd / (1 - θ_bd)) + Real.pi / 2)
    (hM_lo : 10 * (1 + θ_bd) / (3 * (1 - θ_bd)) ≤ (M : ℝ))
    (hαβ : α + β = γ) (hβα : |β| ≤ θ_bd * α) (hβ_lo : -(1 / 10 : ℝ) ≤ β)
    (hγ_lo : 9 / (10 * (M : ℝ)) ≤ γ) (hγ_hi : γ ≤ 6 / (5 * (M : ℝ)))
    (hη_nn : 0 ≤ η) (hη : 4 * η ≤ 1 / (20 * (M : ℝ)))
    (hθ_lo : 2 * Real.pi / (M : ℝ) ≤ θ) (hθ_hi : θ ≤ 2 * Real.pi - 2 * Real.pi / (M : ℝ)) :
    Set.MapsTo (circleMap M α β γ η θ) (circleBox M A θ) (circleBox M A θ) := by
  have hMpos : (0 : ℝ) < (M : ℝ) := Nat.cast_pos.mpr (by omega)
  have hA_lt : A < Real.pi := by
    rw [hA_eq]; linarith [Real.arctan_lt_pi_div_two (θ_bd / (1 - θ_bd))]
  intro u hu
  obtain ⟨hnum_re, hnum_norm, hnum_arg, hD_re, h1w_lo, hD_lo, hD_hi⟩ :=
    circleBox_estimates hM40 hMlog hθ0 hθ1 hA_lt hαβ hβα hβ_lo hγ_lo hγ_hi hη_nn hη
      hθ_lo hθ_hi hu
  have hα_lo : 9 / (10 * (1 + θ_bd) * (M : ℝ)) ≤ α := by
    have h1 : γ ≤ (1 + θ_bd) * α := by linarith [(abs_le.mp hβα).2]
    rw [div_le_iff₀ (by positivity)]
    nlinarith [div_le_iff₀ (show (0 : ℝ) < 10 * (M : ℝ) by positivity) |>.mp hγ_lo]
  have hnum_lo : 9 * (1 - θ_bd) / (10 * (1 + θ_bd) * (M : ℝ)) ≤
      ‖(α : ℂ) + (β : ℂ) * Complex.exp u‖ :=
    le_trans (by
      calc 9 * (1 - θ_bd) / (10 * (1 + θ_bd) * (M : ℝ))
          = (1 - θ_bd) * (9 / (10 * (1 + θ_bd) * (M : ℝ))) := by ring
        _ ≤ (1 - θ_bd) * α := mul_le_mul_of_nonneg_left hα_lo (by linarith))
      (hnum_re.trans (Complex.re_le_norm _))
  have hnum_pos : 0 < ‖(α : ℂ) + (β : ℂ) * Complex.exp u‖ :=
    lt_of_lt_of_le (by positivity) hnum_lo
  have hD_pos : 0 < ‖circleDen γ η (Complex.exp u)‖ := by
    have h55 : 14 / (5 * (M : ℝ)) - 1 / (20 * (M : ℝ)) = 11 / (4 * (M : ℝ)) := by ring
    exact lt_of_lt_of_le (by positivity) (by linarith : 11 / (4 * (M : ℝ)) ≤ _)
  have hFre : (circleMap M α β γ η θ u).re =
      (Real.log ‖(α : ℂ) + (β : ℂ) * Complex.exp u‖ -
        Real.log ‖circleDen γ η (Complex.exp u)‖) / (M : ℝ) := by
    simp only [circleMap, one_div, Complex.add_re, Complex.mul_re, Complex.ofReal_re,
      Complex.ofReal_im, Complex.I_re, Complex.I_im, mul_zero, mul_one, sub_self, zero_add,
      Complex.inv_re, Complex.inv_im, Complex.normSq_apply, Complex.sub_re, Complex.log_re,
      neg_zero, zero_div, zero_mul, sub_zero, add_zero, Complex.natCast_re, Complex.natCast_im]
    field_simp [hMpos.ne']
  have hFim : (circleMap M α β γ η θ u).im =
      θ + (((α : ℂ) + (β : ℂ) * Complex.exp u).arg -
        (circleDen γ η (Complex.exp u)).arg) / (M : ℝ) := by
    simp only [circleMap, one_div, Complex.add_im, Complex.mul_im, Complex.ofReal_re,
      Complex.ofReal_im, Complex.I_re, Complex.I_im, mul_zero, mul_one, add_zero,
      Complex.inv_re, Complex.inv_im, Complex.normSq_apply, Complex.sub_im, Complex.log_im,
      neg_zero, zero_div, zero_mul, Complex.natCast_re, Complex.natCast_im]
    field_simp [hMpos.ne']
  have hD_arg : |(circleDen γ η (Complex.exp u)).arg| < Real.pi / 2 :=
    Complex.abs_arg_lt_pi_div_two_iff.mpr (Or.inl (lt_of_lt_of_le (by positivity) hD_re))
  have habs_arg :
      |((α : ℂ) + (β : ℂ) * Complex.exp u).arg - (circleDen γ η (Complex.exp u)).arg| ≤ A :=
    (abs_sub _ _).trans (by rw [hA_eq]; linarith)
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [hFre, ← neg_div, div_le_div_iff_of_pos_right hMpos,
      ← Real.log_div hnum_pos.ne' hD_pos.ne']
    have hM2 : ((M : ℝ) ^ (2 : ℕ))⁻¹ ≤ ‖(α : ℂ) + (β : ℂ) * Complex.exp u‖ /
        ‖circleDen γ η (Complex.exp u)‖ := by
      rw [le_div_iff₀ hD_pos, inv_mul_le_iff₀ (by positivity)]
      have hM_mul : 10 * (1 + θ_bd) ≤ (M : ℝ) * (3 * (1 - θ_bd)) :=
        (div_le_iff₀ (show (0 : ℝ) < 3 * (1 - θ_bd) by positivity)).mp hM_lo
      calc ‖circleDen γ η (Complex.exp u)‖ ≤ 3 := hD_hi
        _ ≤ 9 * (1 - θ_bd) / (10 * (1 + θ_bd) * (M : ℝ)) * (M : ℝ) ^ 2 := by
            rw [div_mul_eq_mul_div, le_div_iff₀ (by positivity)]; nlinarith
        _ ≤ ‖(α : ℂ) + (β : ℂ) * Complex.exp u‖ * (M : ℝ) ^ 2 :=
            mul_le_mul_of_nonneg_right hnum_lo (by positivity)
        _ = (M : ℝ) ^ 2 * ‖(α : ℂ) + (β : ℂ) * Complex.exp u‖ := mul_comm _ _
    have hlog := Real.log_le_log (by positivity) hM2
    rw [Real.log_inv, Real.log_pow] at hlog; push_cast at hlog; linarith
  · rw [hFre, div_nonpos_iff]
    refine Or.inr ⟨sub_nonpos.mpr (Real.log_le_log hnum_pos ?_), hMpos.le⟩
    have hgap : 6 / (5 * (M : ℝ)) + 1 / (20 * (M : ℝ)) ≤ 9 / 10 * (14 / (5 * (M : ℝ))) := by
      rw [show 6 / (5 * (M : ℝ)) + 1 / (20 * (M : ℝ)) = 25 / (20 * (M : ℝ)) by ring,
        show 9 / 10 * (14 / (5 * (M : ℝ))) = 126 / (50 * (M : ℝ)) by ring,
        div_le_div_iff₀ (by positivity) (by positivity)]
      linarith
    linarith
  · rw [hFim]
    have h1 := (div_le_div_iff_of_pos_right hMpos).mpr (abs_le.mp habs_arg).1
    linarith [show -A / (M : ℝ) = -(A / (M : ℝ)) by ring]
  · rw [hFim]
    have h1 := (div_le_div_iff_of_pos_right hMpos).mpr (abs_le.mp habs_arg).2
    linarith

private lemma circleBox_deriv_bound {M : ℕ} (hM40 : 40 ≤ M)
    (hMlog : 2 * Real.log (M : ℝ) / (M : ℝ) ≤ 1 / 20)
    {θ_bd A α β γ η θ : ℝ} (hθ0 : 0 ≤ θ_bd) (hθ1 : θ_bd < 1) (hA_lt : A < Real.pi)
    (hM_der : 6 * θ_bd / (1 - θ_bd) ≤ (M : ℝ))
    (hαβ : α + β = γ) (hβα : |β| ≤ θ_bd * α) (hβ_lo : -(1 / 10 : ℝ) ≤ β)
    (hγ_lo : 9 / (10 * (M : ℝ)) ≤ γ) (hγ_hi : γ ≤ 6 / (5 * (M : ℝ)))
    (hη_nn : 0 ≤ η) (hη : 4 * η ≤ 1 / (20 * (M : ℝ)))
    (hθ_lo : 2 * Real.pi / (M : ℝ) ≤ θ) (hθ_hi : θ ≤ 2 * Real.pi - 2 * Real.pi / (M : ℝ)) :
    let F' : ℂ → ℂ := fun u ↦ (1 / (M : ℂ)) *
      ((β : ℂ) * Complex.exp u / ((α : ℂ) + (β : ℂ) * Complex.exp u) -
        (-(1 + 2 * (η : ℂ) * (1 - Complex.exp u)) * Complex.exp u) /
          circleDen γ η (Complex.exp u))
    ∀ u ∈ circleBox M A θ,
      HasDerivWithinAt (circleMap M α β γ η θ) (F' u) (circleBox M A θ) u ∧
      ‖F' u‖ ≤ (2 / 3 : ℝ) := by
  intro F' u hu
  have hMpos : (0 : ℝ) < (M : ℝ) := Nat.cast_pos.mpr (by omega)
  have hM40r : (40 : ℝ) ≤ (M : ℝ) := by exact_mod_cast hM40
  have hγpos : 0 < γ := lt_of_lt_of_le (by positivity) hγ_lo
  have hαpos : 0 < α := by
    have h1 : γ ≤ (1 + θ_bd) * α := by linarith [(abs_le.mp hβα).2]
    nlinarith
  obtain ⟨hnum_re, _, _, hD_re, h1w_lo, hD_lo, _⟩ :=
    circleBox_estimates hM40 hMlog hθ0 hθ1 hA_lt hαβ hβα hβ_lo hγ_lo hγ_hi hη_nn hη
      hθ_lo hθ_hi hu
  refine ⟨?_, ?_⟩
  · have hexp := Complex.hasDerivAt_exp u
    have hd1 : HasDerivAt (fun v ↦ (α : ℂ) + (β : ℂ) * Complex.exp v)
        ((β : ℂ) * Complex.exp u) u := (hexp.const_mul (β : ℂ)).const_add (α : ℂ)
    have hd_1m : HasDerivAt (fun v ↦ 1 - Complex.exp v) (-Complex.exp u) u := hexp.const_sub 1
    have hd_sq : HasDerivAt (fun v ↦ (1 - Complex.exp v) ^ 2)
        ((-Complex.exp u) * (1 - Complex.exp u) + (1 - Complex.exp u) * (-Complex.exp u)) u :=
      (hd_1m.mul hd_1m).congr_of_eventuallyEq (Filter.Eventually.of_forall fun v ↦ sq _)
    have hd_D : HasDerivAt (fun v ↦ circleDen γ η (Complex.exp v))
        (-(1 + 2 * (η : ℂ) * (1 - Complex.exp u)) * Complex.exp u) u := by
      have hD' : HasDerivAt
          (fun v ↦ (η : ℂ) * (1 - Complex.exp v) ^ 2 + (1 - Complex.exp v) + (γ : ℂ))
          ((η : ℂ) * ((-Complex.exp u) * (1 - Complex.exp u) +
            (1 - Complex.exp u) * (-Complex.exp u)) + (-Complex.exp u)) u :=
        ((hd_sq.const_mul (η : ℂ)).add hd_1m).add_const (γ : ℂ)
      exact hD'.congr_deriv (by ring)
    have hdF : HasDerivAt (circleMap M α β γ η θ) (F' u) u := by
      change HasDerivAt (fun v ↦ (θ : ℂ) * Complex.I + (1 / (M : ℂ)) *
        (Complex.log ((α : ℂ) + (β : ℂ) * Complex.exp v) -
          Complex.log (circleDen γ η (Complex.exp v)))) _ u
      exact (((hd1.clog (Complex.mem_slitPlane_iff.mpr (Or.inl (by nlinarith)))).sub
        (hd_D.clog (Complex.mem_slitPlane_iff.mpr
          (Or.inl (lt_of_lt_of_le (by positivity) hD_re))))).const_mul (1 / (M : ℂ))).const_add
        ((θ : ℂ) * Complex.I)
    exact hdF.hasDerivWithinAt
  · have hexp1 : ‖Complex.exp u‖ ≤ 1 := by
      rw [Complex.norm_exp]; exact Real.exp_le_one_iff.mpr hu.2.1
    have h1w : ‖1 - Complex.exp u‖ ≤ 2 := (norm_sub_le 1 _).trans (by rw [norm_one]; linarith)
    have hterm1 : ‖(β : ℂ) * Complex.exp u / ((α : ℂ) + (β : ℂ) * Complex.exp u)‖ ≤
        θ_bd / (1 - θ_bd) := by
      rw [norm_div, norm_mul, Complex.norm_real, Real.norm_eq_abs,
        div_le_iff₀ (lt_of_lt_of_le (by nlinarith) (Complex.re_le_norm _))]
      have hle1 : |β| * ‖Complex.exp u‖ ≤ θ_bd * α :=
        (mul_le_of_le_one_right (abs_nonneg β) hexp1).trans hβα
      have hmul : θ_bd * α = θ_bd / (1 - θ_bd) * ((1 - θ_bd) * α) := by
        field_simp [show (1 : ℝ) - θ_bd ≠ 0 by linarith]
      have hle2 := mul_le_mul_of_nonneg_left
        (hnum_re.trans (Complex.re_le_norm _)) (show 0 ≤ θ_bd / (1 - θ_bd) by positivity)
      linarith
    have hD_ge : 11 / (4 * (M : ℝ)) ≤ ‖circleDen γ η (Complex.exp u)‖ := by
      have h55 : 14 / (5 * (M : ℝ)) - 1 / (20 * (M : ℝ)) = 11 / (4 * (M : ℝ)) := by ring
      linarith
    have hterm2 : ‖(-(1 + 2 * (η : ℂ) * (1 - Complex.exp u)) * Complex.exp u) /
        circleDen γ η (Complex.exp u)‖ ≤ (21 / 55) * (M : ℝ) := by
      rw [norm_div, norm_mul, norm_neg]
      have hη4 : 4 * η ≤ 1 / 800 := hη.trans ((div_le_div_iff₀ (by positivity) (by norm_num)).mpr
        (by linarith))
      have hnum : ‖1 + 2 * (η : ℂ) * (1 - Complex.exp u)‖ * ‖Complex.exp u‖ ≤ 21 / 20 := by
        have h1 : ‖1 + 2 * (η : ℂ) * (1 - Complex.exp u)‖ ≤ 1 + 4 * η :=
          (norm_add_le _ _).trans (by
            rw [norm_one, norm_mul, norm_mul, Complex.norm_ofNat, Complex.norm_real,
              Real.norm_of_nonneg hη_nn]; nlinarith)
        nlinarith [norm_nonneg (1 + 2 * (η : ℂ) * (1 - Complex.exp u))]
      exact (div_le_div₀ (by norm_num) hnum (by positivity) hD_ge).trans_eq (by
        field_simp [hMpos.ne']; ring)
    simp only [F', one_div, norm_mul, norm_inv, Complex.norm_natCast]
    have hM_term1 : (M : ℝ)⁻¹ * (θ_bd / (1 - θ_bd)) ≤ 1 / 6 := by
      rw [inv_mul_eq_div, div_le_iff₀ hMpos]
      have h1 : 6 * θ_bd / (1 - θ_bd) = 6 * (θ_bd / (1 - θ_bd)) := by ring
      linarith
    calc (M : ℝ)⁻¹ * ‖_ - _‖
        ≤ (M : ℝ)⁻¹ * (θ_bd / (1 - θ_bd) + (21 / 55) * (M : ℝ)) :=
          mul_le_mul_of_nonneg_left ((norm_sub_le _ _).trans (add_le_add hterm1 hterm2))
            (by positivity)
      _ = (M : ℝ)⁻¹ * (θ_bd / (1 - θ_bd)) + 21 / 55 := by field_simp [hMpos.ne']
      _ ≤ 2 / 3 := by linarith

private lemma circleBox_fixedPoint {M : ℕ} (hM40 : 40 ≤ M)
    (hMlog : 2 * Real.log (M : ℝ) / (M : ℝ) ≤ 1 / 20)
    {θ_bd A α β γ η θ : ℝ} (hθ0 : 0 ≤ θ_bd) (hθ1 : θ_bd < 1)
    (hA_eq : A = Real.arctan (θ_bd / (1 - θ_bd)) + Real.pi / 2)
    (hM_lo : 10 * (1 + θ_bd) / (3 * (1 - θ_bd)) ≤ (M : ℝ))
    (hM_der : 6 * θ_bd / (1 - θ_bd) ≤ (M : ℝ))
    (hαβ : α + β = γ) (hβα : |β| ≤ θ_bd * α) (hβ_lo : -(1 / 10 : ℝ) ≤ β)
    (hγ_lo : 9 / (10 * (M : ℝ)) ≤ γ) (hγ_hi : γ ≤ 6 / (5 * (M : ℝ)))
    (hη_nn : 0 ≤ η) (hη : 4 * η ≤ 1 / (20 * (M : ℝ)))
    (hθ_lo : 2 * Real.pi / (M : ℝ) ≤ θ) (hθ_hi : θ ≤ 2 * Real.pi - 2 * Real.pi / (M : ℝ)) :
    ∃ u ∈ circleBox M A θ,
      circleMap M α β γ η θ u = u ∧
      (α : ℂ) + (β : ℂ) * Complex.exp u ≠ 0 ∧ circleDen γ η (Complex.exp u) ≠ 0 := by
  have hMpos : (0 : ℝ) < (M : ℝ) := Nat.cast_pos.mpr (by omega)
  have hM40r : (40 : ℝ) ≤ (M : ℝ) := by exact_mod_cast hM40
  have hA_lt : A < Real.pi := by
    rw [hA_eq]; linarith [Real.arctan_lt_pi_div_two (θ_bd / (1 - θ_bd))]
  have hA_nn : 0 ≤ A := by
    have h0 : 0 ≤ Real.arctan (θ_bd / (1 - θ_bd)) := by
      rw [← Real.arctan_zero]; exact Real.arctan_mono (by positivity)
    rw [hA_eq]; linarith [Real.pi_pos]
  have hγpos : 0 < γ := lt_of_lt_of_le (by positivity) hγ_lo
  have hαpos : 0 < α := by
    have h1 : γ ≤ (1 + θ_bd) * α := by linarith [(abs_le.mp hβα).2]
    nlinarith
  have hMaps := circleBox_mapsTo hM40 hMlog hθ0 hθ1 hA_eq hM_lo hαβ hβα hβ_lo hγ_lo hγ_hi hη_nn hη
    hθ_lo hθ_hi
  have hDb := circleBox_deriv_bound hM40 hMlog hθ0 hθ1 hA_lt hM_der hαβ hβα hβ_lo hγ_lo hγ_hi
    hη_nn hη hθ_lo hθ_hi
  have hContr : ContractingWith (2 / 3 : NNReal)
      (hMaps.restrict (circleMap M α β γ η θ) (circleBox M A θ) (circleBox M A θ)) :=
    ⟨by norm_num, LipschitzWith.of_dist_le_mul fun x y ↦ by
      simp only [Subtype.dist_eq, dist_eq_norm, NNReal.coe_div, NNReal.coe_ofNat]
      exact (circleBox_convex M A θ).norm_image_sub_le_of_norm_hasDerivWithin_le
        (fun u hu ↦ (hDb u hu).1) (fun u hu ↦ (hDb u hu).2) y.2 x.2⟩
  have hlog_nn : 0 ≤ Real.log (M : ℝ) := Real.log_nonneg (by linarith)
  have hinit : (θ : ℂ) * Complex.I ∈ circleBox M A θ := by
    simp only [circleBox, Set.mem_ofPred_eq, Complex.mul_re, Complex.mul_im, Complex.ofReal_re,
      Complex.ofReal_im, Complex.I_re, Complex.I_im, mul_zero, mul_one, sub_self, add_zero]
    exact ⟨neg_nonpos.mpr (by positivity), le_rfl,
      by linarith [show 0 ≤ A / (M : ℝ) by positivity],
      by linarith [show 0 ≤ A / (M : ℝ) by positivity]⟩
  obtain ⟨u, huS, huFix, _, _⟩ := hContr.exists_fixedPoint' (circleBox_isClosed M A θ).isComplete
    hMaps hinit (edist_ne_top _ _)
  obtain ⟨hnum_re, _, _, hD_re, _, _, _⟩ :=
    circleBox_estimates hM40 hMlog hθ0 hθ1 hA_lt hαβ hβα hβ_lo hγ_lo hγ_hi hη_nn hη
      hθ_lo hθ_hi huS
  have h17pos : (0 : ℝ) < 17 / (20 * (M : ℝ)) := by positivity
  exact ⟨u, huS, huFix,
    fun h0 ↦ by have hre := congrArg Complex.re h0; rw [Complex.zero_re] at hre; nlinarith,
    fun h0 ↦ by have hre := congrArg Complex.re h0; rw [Complex.zero_re] at hre; linarith⟩

private lemma exists_circle_roots_of_params {m : ℕ} (hM40 : 40 ≤ m + 1)
    (hMlog : 2 * Real.log ((m + 1 : ℕ) : ℝ) / ((m + 1 : ℕ) : ℝ) ≤ 1 / 20)
    {θ_bd α β γ η : ℝ} (hθ0 : 0 ≤ θ_bd) (hθ1 : θ_bd < 1)
    (hM_lo : 10 * (1 + θ_bd) / (3 * (1 - θ_bd)) ≤ ((m + 1 : ℕ) : ℝ))
    (hM_der : 6 * θ_bd / (1 - θ_bd) ≤ ((m + 1 : ℕ) : ℝ))
    (hαβ : α + β = γ) (hβα : |β| ≤ θ_bd * α) (hβ_lo : -(1 / 10 : ℝ) ≤ β)
    (hγ_lo : 9 / (10 * ((m + 1 : ℕ) : ℝ)) ≤ γ) (hγ_hi : γ ≤ 6 / (5 * ((m + 1 : ℕ) : ℝ)))
    (hη_nn : 0 ≤ η) (hη : 4 * η ≤ 1 / (20 * ((m + 1 : ℕ) : ℝ))) :
    ∃ w : Fin m → ℂ, Function.Injective w ∧ ∀ ℓ : Fin m,
      w ℓ ≠ 0 ∧ w ℓ ≠ 1 ∧ ‖w ℓ‖ ≤ 1 ∧
      (w ℓ) ^ (m + 1) * ((η : ℂ) * (1 - w ℓ) ^ 2 + (1 - w ℓ) + (γ : ℂ)) =
        (α : ℂ) + (β : ℂ) * w ℓ ∧
      ‖w ℓ - Complex.exp (2 * Real.pi * Complex.I * ((ℓ.1 + 1 : ℕ) : ℂ) / ((m + 1 : ℕ) : ℂ))‖ ≤
        (2 * Real.log ((m + 1 : ℕ) : ℝ) + Real.pi) / ((m + 1 : ℕ) : ℝ) := by
  set M := m + 1
  set A := Real.arctan (θ_bd / (1 - θ_bd)) + Real.pi / 2
  have hMpos : (0 : ℝ) < (M : ℝ) := Nat.cast_pos.mpr (by omega)
  have hMne : (M : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hA_lt : A < Real.pi := by
    simp only [A]; linarith [Real.arctan_lt_pi_div_two (θ_bd / (1 - θ_bd))]
  let θ : Fin m → ℝ := fun ℓ ↦ 2 * Real.pi * ((ℓ.1 + 1 : ℕ) : ℝ) / (M : ℝ)
  have hθ_bd : ∀ ℓ : Fin m, 2 * Real.pi / (M : ℝ) ≤ θ ℓ ∧
      θ ℓ ≤ 2 * Real.pi - 2 * Real.pi / (M : ℝ) := fun ℓ ↦ by
    have h1 : (1 : ℝ) ≤ ((ℓ.1 + 1 : ℕ) : ℝ) := by exact_mod_cast Nat.succ_pos ℓ.1
    have h2 : ((ℓ.1 + 1 : ℕ) : ℝ) ≤ (M : ℝ) - 1 := by
      have : ((ℓ.1 + 1 : ℕ) : ℝ) ≤ (m : ℝ) := by exact_mod_cast (ℓ.2 : ℓ.1 + 1 ≤ m)
      have hMc : (M : ℝ) = (m : ℝ) + 1 := by simp only [M]; push_cast; ring
      linarith
    refine ⟨by simp only [θ]; rw [div_le_div_iff_of_pos_right hMpos]; nlinarith [Real.pi_pos], ?_⟩
    simp only [θ]
    have hle := (div_le_div_iff_of_pos_right hMpos).mpr
      (mul_le_mul_of_nonneg_left h2 (show 0 ≤ 2 * Real.pi by positivity))
    exact hle.trans_eq (by field_simp [hMpos.ne'])
  have hpt : ∀ ℓ : Fin m, ∃ u ∈ circleBox M A (θ ℓ),
      circleMap M α β γ η (θ ℓ) u = u ∧
      (α : ℂ) + (β : ℂ) * Complex.exp u ≠ 0 ∧
      circleDen γ η (Complex.exp u) ≠ 0 :=
    fun ℓ ↦ circleBox_fixedPoint hM40 hMlog hθ0 hθ1 rfl hM_lo hM_der hαβ hβα hβ_lo hγ_lo hγ_hi
      hη_nn hη (hθ_bd ℓ).1 (hθ_bd ℓ).2
  choose u huS huFix hnum_ne hD_ne using hpt
  have hgap_pos : 0 < (Real.pi - A) / (M : ℝ) := div_pos (by linarith) hMpos
  have him_strict : ∀ ℓ : Fin m, 0 < (u ℓ).im ∧ (u ℓ).im < 2 * Real.pi := fun ℓ ↦ by
    have hA_div : A / (M : ℝ) < Real.pi / (M : ℝ) :=
      div_lt_div_of_pos_right hA_lt hMpos
    have hpiM : 0 < Real.pi / (M : ℝ) := div_pos Real.pi_pos hMpos
    have h2pi : 2 * Real.pi / (M : ℝ) - Real.pi / (M : ℝ) = Real.pi / (M : ℝ) := by ring
    exact ⟨by linarith [(huS ℓ).2.2.1, (hθ_bd ℓ).1],
      by linarith [(huS ℓ).2.2.2, (hθ_bd ℓ).2]⟩
  have hinj : Function.Injective (fun ℓ ↦ Complex.exp (u ℓ)) := by
    intro ℓ₁ ℓ₂ hEq
    rcases Complex.exp_eq_exp_iff_exists_int.mp hEq with ⟨k, hk⟩
    have him : (u ℓ₁).im = (u ℓ₂).im + (k : ℝ) * (2 * Real.pi) := by
      simpa [Complex.add_im, Complex.mul_im] using congrArg Complex.im hk
    have hk0 : k = 0 := by
      by_contra hkne
      rcases lt_or_gt_of_ne hkne with hlt | hgt
      · have : (k : ℝ) ≤ -1 := by exact_mod_cast Int.le_sub_one_of_lt hlt
        nlinarith [(him_strict ℓ₁).1, (him_strict ℓ₂).2, Real.pi_pos]
      · have : (1 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hgt
        nlinarith [(him_strict ℓ₁).2, (him_strict ℓ₂).1, Real.pi_pos]
    rw [hk0, Int.cast_zero, zero_mul, add_zero] at him
    have hcontra : ∀ a c : Fin m, (u a).im = (u c).im → a.1 < c.1 → False := by
      intro a c himac hlt
      have hstep : 2 * Real.pi / (M : ℝ) ≤ θ c - θ a := by
        simp only [θ, ← sub_div]; rw [div_le_div_iff_of_pos_right hMpos]
        have h1 : ((a.1 + 1 : ℕ) : ℝ) + 1 ≤ ((c.1 + 1 : ℕ) : ℝ) := by
          exact_mod_cast (by omega : a.1 + 2 ≤ c.1 + 1)
        nlinarith [Real.pi_pos]
      have hgap : 2 * Real.pi / (M : ℝ) - A / (M : ℝ) - A / (M : ℝ) =
          2 * ((Real.pi - A) / (M : ℝ)) := by ring
      linarith [(huS a).2.2.2, (huS c).2.2.1]
    by_contra hne
    rcases Nat.lt_or_gt_of_ne (Fin.val_ne_of_ne hne) with hlt | hlt
    · exact hcontra ℓ₁ ℓ₂ him hlt
    · exact hcontra ℓ₂ ℓ₁ him.symm hlt
  refine ⟨fun ℓ ↦ Complex.exp (u ℓ), hinj, fun ℓ ↦ ?_⟩
  have hne1 : Complex.exp (u ℓ) ≠ 1 := fun h1 ↦ by
    rw [← Complex.exp_zero, Complex.exp_eq_exp_iff_exists_int] at h1
    rcases h1 with ⟨k, hk⟩
    have him : (u ℓ).im = (k : ℝ) * (2 * Real.pi) := by
      simpa [Complex.mul_im] using congrArg Complex.im hk
    rcases lt_trichotomy k 0 with hlt | rfl | hgt
    · have : (k : ℝ) ≤ -1 := by exact_mod_cast Int.le_sub_one_of_lt hlt
      nlinarith [(him_strict ℓ).1, Real.pi_pos]
    · simp at him; linarith [(him_strict ℓ).1]
    · have : (1 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hgt
      nlinarith [(him_strict ℓ).2, Real.pi_pos]
  have heq : (Complex.exp (u ℓ)) ^ M *
      ((η : ℂ) * (1 - Complex.exp (u ℓ)) ^ 2 + (1 - Complex.exp (u ℓ)) + (γ : ℂ)) =
      (α : ℂ) + (β : ℂ) * Complex.exp (u ℓ) := by
    have hmul := congrArg ((M : ℂ) * ·) (huFix ℓ).symm
    simp only [circleMap] at hmul
    rw [mul_add, one_div, mul_inv_cancel_left₀ hMne] at hmul
    have hfix : (M : ℂ) * u ℓ = ((ℓ.1 + 1 : ℕ) : ℂ) * (2 * Real.pi * Complex.I) +
        (Complex.log ((α : ℂ) + (β : ℂ) * Complex.exp (u ℓ)) -
          Complex.log (circleDen γ η (Complex.exp (u ℓ)))) := by
      convert hmul using 2; simp only [θ]; push_cast; field_simp [hMne]
    have hexp := congrArg Complex.exp hfix
    rw [Complex.exp_nat_mul, Complex.exp_add, Complex.exp_nat_mul_two_pi_mul_I, one_mul,
      Complex.exp_sub, Complex.exp_log (hnum_ne ℓ), Complex.exp_log (hD_ne ℓ)] at hexp
    have hres : (Complex.exp (u ℓ)) ^ M * circleDen γ η (Complex.exp (u ℓ)) =
        (α : ℂ) + (β : ℂ) * Complex.exp (u ℓ) := by
      rw [hexp, div_mul_cancel₀ _ (hD_ne ℓ)]
    simpa only [circleDen] using hres
  have hclose : ‖Complex.exp (u ℓ) -
      Complex.exp (2 * Real.pi * Complex.I * ((ℓ.1 + 1 : ℕ) : ℂ) / ((M : ℕ) : ℂ))‖ ≤
      (2 * Real.log (M : ℝ) + Real.pi) / (M : ℝ) := by
    rw [show 2 * Real.pi * Complex.I * ((ℓ.1 + 1 : ℕ) : ℂ) / ((M : ℕ) : ℂ) =
      (θ ℓ : ℂ) * Complex.I by simp only [θ]; push_cast; ring]
    let H : Set ℂ := {v : ℂ | v.re ≤ 0}
    have hH : Convex ℝ H := fun x hx y hy p q hp hq _ ↦ by
      simp only [H, Set.mem_ofPred_eq, Complex.add_re, Complex.real_smul, Complex.mul_re,
        Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero] at hx hy ⊢; nlinarith
    have hmv := hH.norm_image_sub_le_of_norm_hasDerivWithin_le
      (f := Complex.exp) (f' := Complex.exp) (x := (θ ℓ : ℂ) * Complex.I) (y := u ℓ)
      (fun v _ ↦ (Complex.hasDerivAt_exp v).hasDerivWithinAt)
      (fun v hv ↦ by rw [Complex.norm_exp]; exact Real.exp_le_one_iff.mpr hv)
      (by simp [H, Complex.mul_re]) (huS ℓ).2.1
    have hM40r : (40 : ℝ) ≤ (M : ℝ) := by exact_mod_cast hM40
    have hlog_nn : 0 ≤ Real.log (M : ℝ) := Real.log_nonneg (by linarith)
    have hlog_div_nn : 0 ≤ 2 * Real.log (M : ℝ) / (M : ℝ) := by positivity
    have hre : |(u ℓ - (θ ℓ : ℂ) * Complex.I).re| ≤ 2 * Real.log (M : ℝ) / (M : ℝ) := by
      simp only [Complex.sub_re, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im,
        Complex.I_re, Complex.I_im, mul_zero, mul_one, sub_self, sub_zero, abs_le]
      exact ⟨(huS ℓ).1, by linarith [(huS ℓ).2.1]⟩
    have him : |(u ℓ - (θ ℓ : ℂ) * Complex.I).im| ≤ Real.pi / (M : ℝ) := by
      simp only [Complex.sub_im, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im,
        Complex.I_re, Complex.I_im, mul_zero, mul_one, add_zero, abs_le]
      have hA_div : A / (M : ℝ) ≤ Real.pi / (M : ℝ) :=
        div_le_div_of_nonneg_right hA_lt.le hMpos.le
      exact ⟨by linarith [(huS ℓ).2.2.1], by linarith [(huS ℓ).2.2.2]⟩
    have hle := (Complex.norm_le_abs_re_add_abs_im _).trans (add_le_add hre him)
    linarith [show 2 * Real.log (M : ℝ) / (M : ℝ) + Real.pi / (M : ℝ) =
      (2 * Real.log (M : ℝ) + Real.pi) / (M : ℝ) by ring]
  exact ⟨Complex.exp_ne_zero _, hne1,
    by rw [Complex.norm_exp]; exact Real.exp_le_one_iff.mpr (huS ℓ).2.1, heq, hclose⟩

private lemma two_log_div_le {M : ℕ} (hM : 1 ≤ M) :
    2 * Real.log (M : ℝ) / (M : ℝ) ≤ 4 / Real.sqrt (M : ℝ) := by
  have hMpos : (0 : ℝ) < (M : ℝ) := Nat.cast_pos.mpr hM
  have hspos : 0 < Real.sqrt (M : ℝ) := Real.sqrt_pos.mpr hMpos
  have hsq : Real.sqrt (M : ℝ) * Real.sqrt (M : ℝ) = (M : ℝ) := Real.mul_self_sqrt hMpos.le
  have hlog : Real.log (M : ℝ) ≤ 2 * Real.sqrt (M : ℝ) := by
    calc Real.log (M : ℝ) = Real.log (Real.sqrt (M : ℝ) * Real.sqrt (M : ℝ)) := by rw [hsq]
      _ = Real.log (Real.sqrt (M : ℝ)) + Real.log (Real.sqrt (M : ℝ)) :=
        Real.log_mul hspos.ne' hspos.ne'
      _ ≤ 2 * Real.sqrt (M : ℝ) := by linarith [Real.log_le_sub_one_of_pos hspos]
  rw [div_le_div_iff₀ hMpos hspos]
  calc 2 * Real.log (M : ℝ) * Real.sqrt (M : ℝ)
      ≤ 2 * (2 * Real.sqrt (M : ℝ)) * Real.sqrt (M : ℝ) :=
        mul_le_mul_of_nonneg_right (by linarith) hspos.le
    _ = 4 * (M : ℝ) := by linarith

/-- **Repaired Proposition 2.4 (`thm:ev3`)**: Fix any $b > -1$ and $\delta > 0$. Along any
sequence $(n_k, t_k)$ with $2 \le n_k$, $t_k \le n_k - 2$, eventually $p_1(n_k, t_k) =
p_2(n_k, t_k)$, $p_1(n_k, t_k) \to \infty$, and the sharp interior-root exclusion condition
$|\beta_k| \le \theta \alpha_k$ for some $0 \le \theta < 1$, eventually
$\delta > 4\{(1 + b)(t_k + 1) + b\} / n_k^2$ and there exist $p_1(n_k, t_k)$ pairwise distinct
nonzero eigenvalues of $S^{(b)}(t_k, \delta J)$ within radius $1 + b$ converging uniformly to the
punctured $(p_1(n_k, t_k) + 1)$-st roots of unity on the circle of radius $1 + b$. -/
theorem proposition_nonoutlier_circle_config {b δ : ℝ} (hb : -1 < b) (hδ : 0 < δ)
    {n t : ℕ → ℕ} (hn : ∀ k, 2 ≤ n k) (ht : ∀ k, t k ≤ n k - 2)
    (hp : ∀ᶠ k in Filter.atTop, p1 (n k) (t k) = p2 (n k) (t k))
    (hp1 : Filter.Tendsto (fun k ↦ p1 (n k) (t k)) Filter.atTop Filter.atTop)
    (hno_int : ∃ θ : ℝ, 0 ≤ θ ∧ θ < 1 ∧ ∀ᶠ k in Filter.atTop,
      |((p1 (n k) (t k) + 1 : ℕ) : ℝ) *
          (((t k + 1 : ℕ) : ℝ) / (n k : ℝ) + b / ((1 + b) * (n k : ℝ))) - 1| ≤
        θ * (1 - (p1 (n k) (t k) : ℝ) *
          (((t k + 1 : ℕ) : ℝ) / (n k : ℝ) + b / ((1 + b) * (n k : ℝ))))) :
    (∀ᶠ k in Filter.atTop,
      4 * ((1 + b) * ((t k + 1 : ℕ) : ℝ) + b) / ((n k : ℝ) ^ 2) < δ) ∧
    ∀ ε > 0, ∀ᶠ k in Filter.atTop,
      ∃ z : Fin (p1 (n k) (t k)) → ℂ, Function.Injective z ∧
        ∀ ℓ : Fin (p1 (n k) (t k)),
          z ℓ ≠ 0 ∧ z ℓ ∈ spectrum ℂ (dynMat (n k) (t k) (b : ℂ) (δ : ℂ)) ∧
          ‖z ℓ‖ ≤ 1 + b ∧
          ‖z ℓ - ((1 + b : ℝ) : ℂ) *
            Complex.exp (2 * Real.pi * Complex.I * ((ℓ.1 + 1 : ℕ) : ℂ) /
              ((p1 (n k) (t k) + 1 : ℕ) : ℂ))‖ < ε := by
  have h1bpos : (0 : ℝ) < 1 + b := by linarith
  have h1bC : (1 : ℂ) + (b : ℂ) ≠ 0 := by exact_mod_cast h1bpos.ne'
  have hδC : (δ : ℂ) ≠ 0 := by exact_mod_cast hδ.ne'
  have hineq : ∀ᶠ k in Filter.atTop,
      4 * ((1 + b) * ((t k + 1 : ℕ) : ℝ) + b) / ((n k : ℝ) ^ 2) < δ := by
    filter_upwards [hp1.eventually_ge_atTop (Nat.ceil (4 * (1 + b + |b|) / δ) + 1)] with k hk
    have hnk2 : 2 ≤ n k := hn k
    have hm1 : (1 : ℝ) ≤ (p1 (n k) (t k) : ℝ) := by exact_mod_cast p1_pos hnk2 (ht k)
    have ht1 : (1 : ℝ) ≤ ((t k + 1 : ℕ) : ℝ) := by exact_mod_cast Nat.succ_pos (t k)
    have hnpos : (0 : ℝ) < (n k : ℝ) := Nat.cast_pos.mpr (by omega)
    have hmul_le : ((t k + 1 : ℕ) : ℝ) * (p1 (n k) (t k) : ℝ) ≤ (n k : ℝ) := by
      have hnat : (t k + 1) * p1 (n k) (t k) ≤ n k :=
        (p1_mul_le (n k) (t k)).trans (Nat.sub_le _ _)
      exact_mod_cast hnat
    have hm_gt : 4 * (1 + b + |b|) / δ < (p1 (n k) (t k) : ℝ) := by
      have h1 : 4 * (1 + b + |b|) / δ ≤ (Nat.ceil (4 * (1 + b + |b|) / δ) : ℝ) := Nat.le_ceil _
      have h2 : (Nat.ceil (4 * (1 + b + |b|) / δ) : ℝ) + 1 ≤ (p1 (n k) (t k) : ℝ) := by
        exact_mod_cast hk
      linarith
    rw [div_lt_iff₀ (by positivity)]
    have hden : 4 * (1 + b + |b|) < δ * (p1 (n k) (t k) : ℝ) := by
      have := (div_lt_iff₀ hδ).mp hm_gt; linarith
    have hnum : 4 * ((1 + b) * ((t k + 1 : ℕ) : ℝ) + b) ≤
        4 * (1 + b + |b|) * ((t k + 1 : ℕ) : ℝ) := by
      have hb_le : b ≤ |b| * ((t k + 1 : ℕ) : ℝ) :=
        (le_abs_self b).trans (le_mul_of_one_le_right (abs_nonneg b) ht1)
      linarith
    have h1 : 4 * (1 + b + |b|) * ((t k + 1 : ℕ) : ℝ) <
        δ * ((t k + 1 : ℕ) : ℝ) * (p1 (n k) (t k) : ℝ) := by
      have := mul_lt_mul_of_pos_right hden (by linarith : 0 < ((t k + 1 : ℕ) : ℝ))
      linarith
    have hprod : 1 ≤ ((t k + 1 : ℕ) : ℝ) * (p1 (n k) (t k) : ℝ) := by nlinarith
    have h2 : ((t k + 1 : ℕ) : ℝ) * (p1 (n k) (t k) : ℝ) ≤ (n k : ℝ) ^ 2 := by nlinarith
    nlinarith
  refine ⟨hineq, fun ε hε ↦ ?_⟩
  rcases hno_int with ⟨θ_bd, hθ0, hθ1, hbeta⟩
  let M₀ : ℕ :=
    max (max 6400 (Nat.ceil (10 * |b| / (1 + b)) + 1))
      (max (max (Nat.ceil (80 * (1 + b) / δ) + 1)
          (Nat.ceil (10 * (1 + θ_bd) / (3 * (1 - θ_bd))) + 1))
        (max (Nat.ceil (6 * θ_bd / (1 - θ_bd)) + 1) (Nat.ceil ((1 + b) * 8 / ε) ^ 2 + 1)))
  filter_upwards [hp, hp1.eventually_ge_atTop M₀, hbeta] with k hpk hmk hβα
  set m := p1 (n k) (t k); set M := m + 1
  have hnk2 : 2 ≤ n k := hn k
  have hm1_nat : 1 ≤ m := p1_pos hnk2 (ht k)
  have hm_ge : M₀ ≤ m := hmk
  have hM_ge : M₀ ≤ M := by omega
  have hMpos : (0 : ℝ) < (M : ℝ) := Nat.cast_pos.mpr (by omega)
  have hmpos : (0 : ℝ) < (m : ℝ) := Nat.cast_pos.mpr hm1_nat
  have hnpos : (0 : ℝ) < (n k : ℝ) := Nat.cast_pos.mpr (by omega)
  have ht1pos : (0 : ℝ) < ((t k + 1 : ℕ) : ℝ) := Nat.cast_pos.mpr (Nat.succ_pos _)
  have hm6400 : (6400 : ℝ) ≤ (m : ℝ) := by
    exact_mod_cast ((le_max_left _ _).trans ((le_max_left _ _).trans hm_ge))
  have hMcast : (M : ℝ) = (m : ℝ) + 1 := by simp only [M]; push_cast; ring
  have hM6400 : (6400 : ℝ) ≤ (M : ℝ) := by linarith
  have hm_mul_lt_n : (t k + 1) * m < n k := by
    have : (t k + 1) * m ≤ n k - 1 := p1_mul_le (n k) (t k)
    omega
  have hn_le_M_mul : n k ≤ (t k + 1) * M := le_mul_p1_add_one (by omega)
  have hM_le_t1 : M ≤ t k + 1 := by
    have h2 : (t k + 2) * p2 (n k) (t k) ≤ n k - 1 := by
      rw [p2_def, mul_comm]; exact Nat.div_mul_le_self (n k - 1) (t k + 2)
    rw [← hpk] at h2
    have h1 : (t k + 1) * M = (t k + 1) * m + (t k + 1) := by simp only [M]; ring
    have h3 : (t k + 2) * m = (t k + 1) * m + m := by ring
    omega
  have hmM_lt_n : (m : ℝ) * (M : ℝ) < (n k : ℝ) := by
    have hnat : m * M < n k := by
      calc m * M ≤ m * (t k + 1) := Nat.mul_le_mul_left m hM_le_t1
        _ = (t k + 1) * m := mul_comm _ _
        _ < n k := hm_mul_lt_n
    exact_mod_cast hnat
  have hB_le : 10 * |b| / (1 + b) ≤ (m : ℝ) := by
    have h1 : Nat.ceil (10 * |b| / (1 + b)) + 1 ≤ m :=
      (le_max_right _ _).trans ((le_max_left _ _).trans hm_ge)
    have h2 : (Nat.ceil (10 * |b| / (1 + b)) : ℝ) ≤ (m : ℝ) := by
      exact_mod_cast (by omega : _ ≤ m)
    exact (Nat.le_ceil _).trans h2
  have hb_err : |b / ((1 + b) * (n k : ℝ))| ≤ 1 / (10 * (M : ℝ)) := by
    rw [abs_div, abs_mul, abs_of_pos h1bpos, abs_of_pos hnpos,
      div_le_div_iff₀ (by positivity) (by positivity)]
    have h1 : 10 * |b| ≤ (m : ℝ) * (1 + b) := (div_le_iff₀ h1bpos).mp hB_le
    nlinarith [mul_le_mul_of_nonneg_right h1 hMpos.le]
  have htn_lo : 1 / (M : ℝ) ≤ ((t k + 1 : ℕ) : ℝ) / (n k : ℝ) := by
    rw [div_le_div_iff₀ hMpos hnpos, one_mul]
    exact_mod_cast hn_le_M_mul
  have htn_hi : ((t k + 1 : ℕ) : ℝ) / (n k : ℝ) ≤ 11 / (10 * (M : ℝ)) := by
    have h1 : ((t k + 1 : ℕ) : ℝ) / (n k : ℝ) ≤ 1 / (m : ℝ) := by
      rw [div_le_div_iff₀ hnpos hmpos, one_mul]
      exact_mod_cast hm_mul_lt_n.le
    have h2 : 1 / (m : ℝ) ≤ 11 / (10 * (M : ℝ)) := by
      rw [div_le_div_iff₀ hmpos (by positivity)]; linarith
    exact h1.trans h2
  set γr : ℝ := ((t k + 1 : ℕ) : ℝ) / (n k : ℝ) + b / ((1 + b) * (n k : ℝ))
  set αr : ℝ := 1 - (m : ℝ) * γr
  set βr : ℝ := (M : ℝ) * γr - 1
  set ηr : ℝ := (1 + b) / ((n k : ℝ) * δ)
  have hαβ : αr + βr = γr := by simp only [αr, βr]; rw [hMcast]; ring
  have hγ_lo : 9 / (10 * (M : ℝ)) ≤ γr := by
    have h1 := (abs_le.mp hb_err).1
    have h2 : 1 / (M : ℝ) - 1 / (10 * (M : ℝ)) = 9 / (10 * (M : ℝ)) := by ring
    simp only [γr]; linarith
  have hγ_hi : γr ≤ 6 / (5 * (M : ℝ)) := by
    have h1 := (abs_le.mp hb_err).2
    have h2 : 11 / (10 * (M : ℝ)) + 1 / (10 * (M : ℝ)) = 6 / (5 * (M : ℝ)) := by ring
    simp only [γr]; linarith
  have hβ_lo : -(1 / 10 : ℝ) ≤ βr := by
    have h1 : 1 ≤ (M : ℝ) * (((t k + 1 : ℕ) : ℝ) / (n k : ℝ)) := by
      have := mul_le_mul_of_nonneg_left htn_lo hMpos.le
      rwa [mul_one_div_cancel hMpos.ne'] at this
    have h2 : -(1 / 10 : ℝ) ≤ (M : ℝ) * (b / ((1 + b) * (n k : ℝ))) := by
      have := mul_le_mul_of_nonneg_left (abs_le.mp hb_err).1 hMpos.le
      have h3 : (M : ℝ) * -(1 / (10 * (M : ℝ))) = -(1 / 10 : ℝ) := by field_simp [hMpos.ne']
      linarith
    simp only [βr, γr, mul_add]; linarith
  have hMlog : 2 * Real.log (M : ℝ) / (M : ℝ) ≤ 1 / 20 := by
    have hsq : (80 : ℝ) ≤ Real.sqrt (M : ℝ) := by
      rw [← Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 80)]; exact Real.sqrt_le_sqrt (by linarith)
    exact (two_log_div_le (by omega)).trans ((div_le_iff₀ (by linarith)).mpr (by linarith))
  have hη : 4 * ηr ≤ 1 / (20 * (M : ℝ)) := by
    have h1 : 80 * (1 + b) / δ ≤ (m : ℝ) := by
      have hnat : Nat.ceil (80 * (1 + b) / δ) + 1 ≤ m :=
        (le_max_left _ _).trans ((le_max_left _ _).trans ((le_max_right _ _).trans hm_ge))
      exact (Nat.le_ceil _).trans (by exact_mod_cast (by omega : _ ≤ m))
    simp only [ηr]; rw [mul_div_assoc', div_le_div_iff₀ (by positivity) (by positivity)]
    have h2 : 80 * (1 + b) ≤ δ * (m : ℝ) := by have := (div_le_iff₀ hδ).mp h1; linarith
    nlinarith [mul_le_mul_of_nonneg_right h2 hMpos.le]
  have hM_lo : 10 * (1 + θ_bd) / (3 * (1 - θ_bd)) ≤ (M : ℝ) := by
    have hnat : Nat.ceil (10 * (1 + θ_bd) / (3 * (1 - θ_bd))) + 1 ≤ M :=
      (le_max_right _ _).trans ((le_max_left _ _).trans ((le_max_right _ _).trans hM_ge))
    exact (Nat.le_ceil _).trans (by exact_mod_cast (by omega : _ ≤ M))
  have hM_der : 6 * θ_bd / (1 - θ_bd) ≤ (M : ℝ) := by
    have hnat : Nat.ceil (6 * θ_bd / (1 - θ_bd)) + 1 ≤ M :=
      (le_max_left _ _).trans ((le_max_right _ _).trans ((le_max_right _ _).trans hM_ge))
    exact (Nat.le_ceil _).trans (by exact_mod_cast (by omega : _ ≤ M))
  obtain ⟨w, hinj_w, hw⟩ := exists_circle_roots_of_params (by omega) hMlog hθ0 hθ1 hM_lo hM_der
    hαβ hβα hβ_lo hγ_lo hγ_hi (by positivity) hη
  refine ⟨fun ℓ ↦ ((1 + b : ℝ) : ℂ) * w ℓ,
    fun _ _ hEq ↦ hinj_w (mul_left_cancel₀ (by exact_mod_cast h1bpos.ne') hEq), fun ℓ ↦ ?_⟩
  obtain ⟨hw0, hw1, hwnorm, hweq, hwclose⟩ := hw ℓ
  have hz0 : ((1 + b : ℝ) : ℂ) * w ℓ ≠ 0 := mul_ne_zero (by exact_mod_cast h1bpos.ne') hw0
  have hroot : (eigenPoly (n k) (t k) (b : ℂ) (δ : ℂ)).IsRoot (((1 + b : ℝ) : ℂ) * w ℓ) := by
    have hid := eigenPoly_mul_one_sub_sq_eq (hn k) hpk h1bC hδC (w ℓ)
    dsimp only at hid
    have hγC : gammaParam (n k) (t k) (b : ℂ) = (γr : ℂ) := by
      rw [gammaParam_def]; simp [γr]
    have hηC : (1 + (b : ℂ)) / ((n k : ℂ) * (δ : ℂ)) = (ηr : ℂ) := by simp [ηr]
    have hαC : 1 - (p1 (n k) (t k) : ℂ) * (γr : ℂ) = (αr : ℂ) := by simp [αr, m]
    have hβC : ((p1 (n k) (t k) + 1 : ℕ) : ℂ) * (γr : ℂ) - 1 = (βr : ℂ) := by simp [βr, M, m]
    rw [hηC, hγC, hαC, hβC, sub_eq_zero.mpr hweq] at hid
    have hηne : (ηr : ℂ) ≠ 0 := by exact_mod_cast (show 0 < ηr by positivity).ne'
    have h1wne : (1 - w ℓ) ^ 2 ≠ 0 := pow_ne_zero 2 (sub_ne_zero.mpr hw1.symm)
    have hev := (div_eq_zero_iff.mp ((mul_eq_zero.mp hid).resolve_left
      (mul_ne_zero hηne h1wne))).resolve_right (pow_ne_zero M h1bC)
    simpa only [Polynomial.IsRoot, Complex.ofReal_add, Complex.ofReal_one] using hev
  have hnorm : ‖((1 + b : ℝ) : ℂ) * w ℓ‖ ≤ 1 + b := by
    rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg h1bpos.le]
    exact mul_le_of_le_one_right h1bpos.le hwnorm
  have hlt : ‖((1 + b : ℝ) : ℂ) * w ℓ - ((1 + b : ℝ) : ℂ) *
      Complex.exp (2 * Real.pi * Complex.I * ((ℓ.1 + 1 : ℕ) : ℂ) / ((M : ℕ) : ℂ))‖ < ε := by
    rw [← mul_sub, norm_mul, Complex.norm_real, Real.norm_of_nonneg h1bpos.le]
    have hsqrt : (1 + b) * 8 / ε < Real.sqrt (M : ℝ) := by
      have hnat : Nat.ceil ((1 + b) * 8 / ε) ^ 2 + 1 ≤ M :=
        (le_max_right _ _).trans ((le_max_right _ _).trans ((le_max_right _ _).trans hM_ge))
      have h2 : ((Nat.ceil ((1 + b) * 8 / ε) : ℝ)) ^ 2 < (M : ℝ) := by
        have : ((Nat.ceil ((1 + b) * 8 / ε) : ℝ)) ^ 2 + 1 ≤ (M : ℝ) := by exact_mod_cast hnat
        linarith
      exact (Nat.le_ceil _).trans_lt (by
        rw [← Real.sqrt_sq (Nat.cast_nonneg _)]; exact Real.sqrt_lt_sqrt (by positivity) h2)
    have hsq : Real.sqrt (M : ℝ) * Real.sqrt (M : ℝ) = (M : ℝ) := Real.mul_self_sqrt hMpos.le
    have hpi_div : Real.pi / (M : ℝ) ≤ 4 / Real.sqrt (M : ℝ) := by
      have h1 : (1 : ℝ) ≤ Real.sqrt (M : ℝ) := by
        rw [← Real.sqrt_one]; exact Real.sqrt_le_sqrt (by linarith)
      rw [div_le_div_iff₀ hMpos (Real.sqrt_pos.mpr hMpos)]
      have hmul := mul_le_mul Real.pi_le_four h1 zero_le_one (by positivity)
      nlinarith
    have hnum : (2 * Real.log (M : ℝ) + Real.pi) / (M : ℝ) ≤ 8 / Real.sqrt (M : ℝ) := by
      rw [add_div]
      linarith [two_log_div_le (M := M) (by omega),
        show (8 : ℝ) / Real.sqrt (M : ℝ) = 4 / Real.sqrt (M : ℝ) + 4 / Real.sqrt (M : ℝ) by ring]
    calc (1 + b) * ‖w ℓ - _‖
        ≤ (1 + b) * (8 / Real.sqrt (M : ℝ)) :=
          mul_le_mul_of_nonneg_left (hwclose.trans hnum) h1bpos.le
      _ = (1 + b) * 8 / Real.sqrt (M : ℝ) := by ring
      _ < ε := (div_lt_iff₀ (Real.sqrt_pos.mpr hMpos)).mpr
          (by have := (div_lt_iff₀ hε).mp hsqrt; linarith)
  exact ⟨hz0, (mem_spectrum_dynMat_iff_of_ne_zero (by omega) (b : ℂ) (δ : ℂ) hz0).mpr hroot,
    hnorm, hlt⟩

/-- **Repaired Proposition 2.4 (`thm:ev3`) for $b = 0$**: Without any divisibility hypothesis,
if $p_1(n_k, t_k) = p_2(n_k, t_k) \to \infty$ and the positive remainder
$r_k = n_k - p_1(n_k, t_k) (t_k + 1) \in [1, t_k + 1]$ satisfies $r_k \ge c (t_k + 1)$ eventually
for some $c > 1/2$, then $|\beta_k| \le \max(0, (1 - c)/c) \alpha_k$ holds and the $p_1(n_k, t_k)$
non-outlier eigenvalues converge uniformly to the punctured roots of unity on the unit circle. -/
theorem proposition_nonoutlier_circle_config_b_zero {δ : ℝ} (hδ : 0 < δ)
    {n t : ℕ → ℕ} (hn : ∀ k, 2 ≤ n k) (ht : ∀ k, t k ≤ n k - 2)
    (hp : ∀ᶠ k in Filter.atTop, p1 (n k) (t k) = p2 (n k) (t k))
    (hp1 : Filter.Tendsto (fun k ↦ p1 (n k) (t k)) Filter.atTop Filter.atTop)
    (hrem : ∃ c : ℝ, (1 / 2 : ℝ) < c ∧ ∀ᶠ k in Filter.atTop,
      c * ((t k + 1 : ℕ) : ℝ) ≤
        ((n k - p1 (n k) (t k) * (t k + 1) : ℕ) : ℝ)) :
    ∀ ε > 0, ∀ᶠ k in Filter.atTop,
      ∃ z : Fin (p1 (n k) (t k)) → ℂ, Function.Injective z ∧
        ∀ ℓ : Fin (p1 (n k) (t k)),
          z ℓ ≠ 0 ∧ z ℓ ∈ spectrum ℂ (dynMat (n k) (t k) 0 (δ : ℂ)) ∧
          ‖z ℓ‖ ≤ 1 ∧
          ‖z ℓ - Complex.exp (2 * Real.pi * Complex.I * ((ℓ.1 + 1 : ℕ) : ℂ) /
            ((p1 (n k) (t k) + 1 : ℕ) : ℂ))‖ < ε := by
  rcases hrem with ⟨c, hc, hrem_ev⟩
  have hcpos : 0 < c := by linarith
  have hno_int : ∃ θ : ℝ, 0 ≤ θ ∧ θ < 1 ∧ ∀ᶠ k in Filter.atTop,
      |((p1 (n k) (t k) + 1 : ℕ) : ℝ) *
          (((t k + 1 : ℕ) : ℝ) / (n k : ℝ) + (0 : ℝ) / ((1 + 0) * (n k : ℝ))) - 1| ≤
        θ * (1 - (p1 (n k) (t k) : ℝ) *
          (((t k + 1 : ℕ) : ℝ) / (n k : ℝ) + (0 : ℝ) / ((1 + 0) * (n k : ℝ)))) := by
    refine ⟨max 0 ((1 - c) / c), le_max_left _ _, max_lt zero_lt_one ?_, ?_⟩
    · rw [div_lt_one hcpos]; linarith
    · filter_upwards [hrem_ev] with k hck
      set m := p1 (n k) (t k)
      have hnk2 : 2 ≤ n k := hn k
      have hnpos : (0 : ℝ) < (n k : ℝ) := Nat.cast_pos.mpr (by omega)
      have hle_n : m * (t k + 1) ≤ n k := by
        have : (t k + 1) * m ≤ n k - 1 := p1_mul_le (n k) (t k)
        rw [mul_comm] at this; omega
      have hn_le : n k ≤ (m + 1) * (t k + 1) := by
        rw [mul_comm]; exact le_mul_p1_add_one (by omega)
      set r : ℝ := ((n k - m * (t k + 1) : ℕ) : ℝ)
      have hr_eq : r = (n k : ℝ) - (m : ℝ) * ((t k + 1 : ℕ) : ℝ) := by
        simp only [r]; rw [Nat.cast_sub hle_n]; push_cast; ring
      have hr_nn : 0 ≤ r := Nat.cast_nonneg _
      have hr_le : r ≤ ((t k + 1 : ℕ) : ℝ) := by
        have hnat : n k - m * (t k + 1) ≤ t k + 1 := by
          have : (m + 1) * (t k + 1) = m * (t k + 1) + (t k + 1) := by ring
          omega
        simp only [r]; exact_mod_cast hnat
      have hα_eq : 1 - (m : ℝ) *
          (((t k + 1 : ℕ) : ℝ) / (n k : ℝ) + (0 : ℝ) / ((1 + 0) * (n k : ℝ))) =
          r / (n k : ℝ) := by
        rw [zero_div, add_zero, hr_eq]; field_simp [hnpos.ne']
      have hβ_eq : ((m + 1 : ℕ) : ℝ) *
          (((t k + 1 : ℕ) : ℝ) / (n k : ℝ) + (0 : ℝ) / ((1 + 0) * (n k : ℝ))) - 1 =
          (((t k + 1 : ℕ) : ℝ) - r) / (n k : ℝ) := by
        rw [zero_div, add_zero, hr_eq]; push_cast; field_simp [hnpos.ne']; ring
      rw [hα_eq, hβ_eq, abs_of_nonneg (div_nonneg (by linarith) hnpos.le), mul_div_assoc',
        div_le_div_iff_of_pos_right hnpos]
      have hcr : ((t k + 1 : ℕ) : ℝ) - r ≤ (1 - c) / c * r := by
        rw [div_mul_eq_mul_div, le_div_iff₀ hcpos]; nlinarith
      exact hcr.trans (mul_le_mul_of_nonneg_right (le_max_right _ _) hr_nn)
  intro ε hε
  filter_upwards [(proposition_nonoutlier_circle_config (by norm_num : (-1 : ℝ) < 0)
    hδ hn ht hp hp1 hno_int).2 ε hε] with k ⟨z, hinj, hz⟩
  refine ⟨z, hinj, fun ℓ ↦ ?_⟩
  simpa using hz ℓ

/-! ### Counterexample to Literal Proposition 2.4 in the Constant-$p_1(t)$ Regime -/

/-- Counterexample to literal Proposition 2.4 (`thm:ev3`): for $b = 0$, $\delta = 1$, and every
$m \ge 10$, setting $n = 4 m$ and $t = m - 1$ satisfies $2 \le n$, $t \le n - 2$,
$p_1(t) = p_2(t) = 3$, and $\delta > 4\{(1 + b)(t + 1) + b\} / n^2$, yet every root $z$ of
$P_{n, t, 0, 1}$ with $|z| \le 2$ satisfies $|z| < 33/40 = 0.825$ and never approaches the unit
circle $|z| = 1$ as $n = 4 m \to \infty$. -/
theorem counterexample_prop_ev3_constant_p1 {m : ℕ} (hm : 10 ≤ m) :
    let n := 4 * m
    let t := m - 1
    2 ≤ n ∧ t ≤ n - 2 ∧ p1 n t = 3 ∧ p2 n t = 3 ∧
      (4 : ℝ) * ((1 + 0) * ((t + 1 : ℕ) : ℝ) + 0) / ((n : ℝ) ^ 2) < 1 ∧
      ∀ z : ℂ, (eigenPoly n t 0 1).IsRoot z → ‖z‖ ≤ 2 → ‖z‖ < 33 / 40 := by
  intro n t
  have hp1 : p1 n t = 3 := by
    rw [p1_def, show t + 1 = m by omega]; exact Nat.div_eq_of_lt_le (by omega) (by omega)
  have hp2 : p2 n t = 3 := by
    rw [p2_def, show t + 2 = m + 1 by omega]; exact Nat.div_eq_of_lt_le (by omega) (by omega)
  have hm10 : (10 : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm
  have hineq : (4 : ℝ) * ((1 + 0) * ((t + 1 : ℕ) : ℝ) + 0) / ((n : ℝ) ^ 2) < 1 := by
    rw [show ((t + 1 : ℕ) : ℝ) = (m : ℝ) by exact_mod_cast (by omega : t + 1 = m),
      show (n : ℝ) = 4 * (m : ℝ) by exact_mod_cast (rfl : n = 4 * m), div_lt_one (by positivity)]
    nlinarith
  refine ⟨by omega, by omega, hp1, hp2, hineq, fun z hz hz2 ↦ ?_⟩
  have heval : (eigenPoly n t 0 1).eval z =
      z ^ 4 - (m : ℂ) * (4 * z ^ 3 + 3 * z ^ 2 + 2 * z + 1) := by
    rw [eigenPoly_eval_b_zero (by omega) 1 z, hp1]
    simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add]
    have ht1 : ((t + 1 : ℕ) : ℂ) = (m : ℂ) := by exact_mod_cast (by omega : t + 1 = m)
    have hn4 : (n : ℂ) = 4 * (m : ℂ) := by exact_mod_cast (rfl : n = 4 * m)
    have hm0 : (m : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
    rw [ht1, hn4]; field_simp [hm0]; ring
  have hz_eq : z ^ 4 = (m : ℂ) * (4 * z ^ 3 + 3 * z ^ 2 + 2 * z + 1) :=
    sub_eq_zero.mp (heval ▸ hz)
  by_contra hlt
  have hge : (33 / 40 : ℝ) ≤ ‖z‖ := le_of_not_gt hlt
  set w : ℂ := (4 / 3 : ℂ) * z; set r : ℝ := ‖w‖
  have hr_eq : r = 4 / 3 * ‖z‖ := by simp only [r, w, norm_mul, norm_div, Complex.norm_ofNat]
  have hr_lo : (11 / 10 : ℝ) ≤ r := by linarith
  have hr_hi : r ≤ 8 / 3 := by linarith
  have hfac : 16 * (1 - w) * (4 * z ^ 3 + 3 * z ^ 2 + 2 * z + 1) =
      -27 * w ^ 4 + 3 * w ^ 2 + 8 * w + 16 := by simp only [w]; ring
  have hnorm_rhs : 27 * r ^ 4 - 3 * r ^ 2 - 8 * r - 16 ≤
      ‖-27 * w ^ 4 + 3 * w ^ 2 + 8 * w + 16‖ := by
    rw [show -27 * w ^ 4 + 3 * w ^ 2 + 8 * w + 16 =
      -(27 * w ^ 4 - (3 * w ^ 2 + 8 * w + 16)) by ring, norm_neg]
    have htri := norm_sub_norm_le (27 * w ^ 4) (3 * w ^ 2 + 8 * w + 16)
    have h1 : ‖27 * w ^ 4‖ = 27 * r ^ 4 := by
      simp only [norm_mul, Complex.norm_ofNat, norm_pow, r]
    have h2 : ‖3 * w ^ 2 + 8 * w + 16‖ ≤ 3 * r ^ 2 + 8 * r + 16 := by
      refine (norm_add_le _ _).trans (add_le_add (norm_add_le _ _) le_rfl) |>.trans ?_
      simp only [norm_mul, Complex.norm_ofNat, norm_pow, r]; linarith
    linarith
  have hpoly_ge : 7 * r ^ 4 ≤ 27 * r ^ 4 - 3 * r ^ 2 - 8 * r - 16 := by
    set s : ℝ := r - 11 / 10
    have hs : 0 ≤ s := by simp only [s]; linarith
    rw [show r = s + 11 / 10 by simp only [s]; ring]
    have hexp : 27 * (s + 11 / 10) ^ 4 - 3 * (s + 11 / 10) ^ 2 - 8 * (s + 11 / 10) - 16 -
        7 * (s + 11 / 10) ^ 4 =
        20 * s ^ 4 + 88 * s ^ 3 + 1422 / 10 * s ^ 2 + 9188 / 100 * s + 852 / 1000 := by ring
    linarith [show 0 ≤ 20 * s ^ 4 + 88 * s ^ 3 + 1422 / 10 * s ^ 2 + 9188 / 100 * s +
      852 / 1000 by positivity]
  have hlhs_le : ‖16 * (1 - w) * (4 * z ^ 3 + 3 * z ^ 2 + 2 * z + 1)‖ ≤
      16 * (1 + r) * ‖4 * z ^ 3 + 3 * z ^ 2 + 2 * z + 1‖ := by
    rw [norm_mul, norm_mul, Complex.norm_ofNat]
    have h1w : ‖1 - w‖ ≤ 1 + r := (norm_sub_le 1 w).trans (by rw [norm_one])
    nlinarith [norm_nonneg (4 * z ^ 3 + 3 * z ^ 2 + 2 * z + 1)]
  have hqz_norm : (m : ℝ) * ‖4 * z ^ 3 + 3 * z ^ 2 + 2 * z + 1‖ = (3 / 4) ^ 4 * r ^ 4 := by
    have h1 := congrArg norm hz_eq
    simp only [norm_pow, norm_mul, Complex.norm_natCast] at h1
    rw [← h1, show ‖z‖ = 3 / 4 * r by linarith, mul_pow]
  have h1 : (m : ℝ) * (7 * r ^ 4) ≤ 16 * (1 + r) * ((3 / 4) ^ 4 * r ^ 4) := by
    have hlow : 7 * r ^ 4 ≤ 16 * (1 + r) * ‖4 * z ^ 3 + 3 * z ^ 2 + 2 * z + 1‖ := by
      rw [← hfac] at hnorm_rhs; linarith
    have hmul := mul_le_mul_of_nonneg_left hlow (by linarith : (0 : ℝ) ≤ (m : ℝ))
    rw [show (m : ℝ) * (16 * (1 + r) * ‖4 * z ^ 3 + 3 * z ^ 2 + 2 * z + 1‖) =
      16 * (1 + r) * ((m : ℝ) * ‖4 * z ^ 3 + 3 * z ^ 2 + 2 * z + 1‖) by ring, hqz_norm] at hmul
    exact hmul
  have hr4pos : 0 < r ^ 4 := by positivity
  have h2 : 70 * r ^ 4 ≤ (m : ℝ) * (7 * r ^ 4) := by nlinarith
  have h3 : 16 * (1 + r) * ((3 / 4) ^ 4 * r ^ 4) ≤ 20 * r ^ 4 := by
    have : 16 * (1 + r) * (3 / 4 : ℝ) ^ 4 ≤ 20 := by nlinarith
    nlinarith
  linarith

/-! ### IVT Counterexamples to Literal Proposition 2.4 with $p_1(t) = p_2(t) \to \infty$ -/

private noncomputable def realCircPoly (n t : ℕ) (b δ w : ℝ) : ℝ :=
  let η := (1 + b) / ((n : ℝ) * δ)
  let γ := ((t + 1 : ℕ) : ℝ) / (n : ℝ) + b / ((1 + b) * (n : ℝ))
  let α := 1 - (p1 n t : ℝ) * γ
  let β := ((p1 n t + 1 : ℕ) : ℝ) * γ - 1
  w ^ (p1 n t + 1) * (η * (1 - w) ^ 2 + (1 - w) + γ) - (α + β * w)

private lemma exists_neg_real_spectrum_of_realCircPoly {n t : ℕ} (hn : 2 ≤ n)
    (hp : p1 n t = p2 n t) {b δ a : ℝ} (hb : -1 < b) (hδ : 0 < δ) (ha : a < 0)
    (hQ0 : realCircPoly n t b δ 0 < 0) (hQa : 0 < realCircPoly n t b δ a) :
    ∃ x : ℝ, (1 + b) * a < x ∧ x < 0 ∧
      (x : ℂ) ∈ spectrum ℂ (dynMat n t (b : ℂ) (δ : ℂ)) ∧ ‖(x : ℂ)‖ < -(1 + b) * a := by
  have h1bpos : (0 : ℝ) < 1 + b := by linarith
  have hnpos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (by omega)
  set ηr : ℝ := (1 + b) / ((n : ℝ) * δ)
  set γr : ℝ := ((t + 1 : ℕ) : ℝ) / (n : ℝ) + b / ((1 + b) * (n : ℝ))
  set αr : ℝ := 1 - (p1 n t : ℝ) * γr
  set βr : ℝ := ((p1 n t + 1 : ℕ) : ℝ) * γr - 1
  have hQcont : Continuous (realCircPoly n t b δ) := by
    have h1 : Continuous fun w : ℝ ↦ w ^ (p1 n t + 1) := continuous_pow (p1 n t + 1)
    have h2 : Continuous fun w : ℝ ↦ 1 - w := continuous_const.sub continuous_id
    have h3 : Continuous fun w : ℝ ↦ ηr * (1 - w) ^ 2 + (1 - w) + γr :=
      ((continuous_const.mul (h2.pow 2)).add h2).add continuous_const
    have h4 : Continuous fun w : ℝ ↦ αr + βr * w :=
      continuous_const.add (continuous_const.mul continuous_id)
    exact (h1.mul h3).sub h4
  obtain ⟨w, hwIcc, hwQ⟩ :=
    intermediate_value_Icc' ha.le hQcont.continuousOn ⟨hQ0.le, hQa.le⟩
  have hwa : a < w := lt_of_le_of_ne hwIcc.1 fun hEq ↦ by rw [← hEq] at hwQ; linarith
  have hw0 : w < 0 := lt_of_le_of_ne hwIcc.2 fun hEq ↦ by rw [hEq] at hwQ; linarith
  refine ⟨(1 + b) * w, by nlinarith, by nlinarith, ?_, ?_⟩
  · have hx0 : (((1 + b) * w : ℝ) : ℂ) ≠ 0 := by
      exact_mod_cast (show (1 + b) * w ≠ 0 by nlinarith)
    have h1bC : (1 : ℂ) + (b : ℂ) ≠ 0 := by exact_mod_cast h1bpos.ne'
    have hδC : (δ : ℂ) ≠ 0 := by exact_mod_cast hδ.ne'
    have hid := eigenPoly_mul_one_sub_sq_eq hn hp h1bC hδC (w : ℂ)
    dsimp only at hid
    have hγC : gammaParam n t (b : ℂ) = (γr : ℂ) := by rw [gammaParam_def]; simp [γr]
    have hηC : (1 + (b : ℂ)) / ((n : ℂ) * (δ : ℂ)) = (ηr : ℂ) := by simp [ηr]
    have hαC : 1 - (p1 n t : ℂ) * (γr : ℂ) = (αr : ℂ) := by simp [αr]
    have hβC : ((p1 n t + 1 : ℕ) : ℂ) * (γr : ℂ) - 1 = (βr : ℂ) := by simp [βr]
    have hQC : (w : ℂ) ^ (p1 n t + 1) *
        ((ηr : ℂ) * (1 - (w : ℂ)) ^ 2 + (1 - (w : ℂ)) + (γr : ℂ)) -
        ((αr : ℂ) + (βr : ℂ) * (w : ℂ)) = 0 := by
      have hcast : ((realCircPoly n t b δ w : ℝ) : ℂ) = 0 := by rw [hwQ, Complex.ofReal_zero]
      simpa only [realCircPoly, ηr, γr, αr, βr, Complex.ofReal_sub, Complex.ofReal_mul,
        Complex.ofReal_add, Complex.ofReal_pow, Complex.ofReal_one] using hcast
    rw [hηC, hγC, hαC, hβC, hQC] at hid
    have hηne : (ηr : ℂ) ≠ 0 := by exact_mod_cast (show 0 < ηr by positivity).ne'
    have h1wne : (1 - (w : ℂ)) ^ 2 ≠ 0 := pow_ne_zero 2 (by
      exact_mod_cast (show (1 : ℝ) - w ≠ 0 by linarith))
    have hev := (div_eq_zero_iff.mp ((mul_eq_zero.mp hid).resolve_left
      (mul_ne_zero hηne h1wne))).resolve_right (pow_ne_zero (p1 n t + 1) h1bC)
    have hroot : (eigenPoly n t (b : ℂ) (δ : ℂ)).IsRoot (((1 + b) * w : ℝ) : ℂ) := by
      simpa only [Polynomial.IsRoot, Complex.ofReal_mul, Complex.ofReal_add,
        Complex.ofReal_one] using hev
    exact (mem_spectrum_dynMat_iff_of_ne_zero (by omega) (b : ℂ) (δ : ℂ) hx0).mpr hroot
  · rw [Complex.norm_real, Real.norm_eq_abs, abs_of_neg (by nlinarith)]
    nlinarith

/-- Counterexample to literal Proposition 2.4 (`thm:ev3`) with $p_1(t) = p_2(t) = k \to \infty$
and $b = 0$: for every $k \ge 6$, $t = k^2$, and $n = k (k^2 + 2) + 1$, all literal hypotheses
hold ($2 \le n$, $t \le n - 2$, $p_1 = p_2 = k$, and $4 (t + 1) / n^2 < 1$), yet $\beta > \alpha$
forces a real negative interior eigenvalue $x \in (-2/k, 0)$ converging to $0$ rather than to the
unit circle. -/
theorem counterexample_prop_ev3_nondiv_interior {k : ℕ} (hk : 6 ≤ k) :
    let t := k ^ 2
    let n := k * (k ^ 2 + 2) + 1
    2 ≤ n ∧ t ≤ n - 2 ∧ p1 n t = k ∧ p2 n t = k ∧
      (4 : ℝ) * ((1 + 0) * ((t + 1 : ℕ) : ℝ) + 0) / ((n : ℝ) ^ 2) < 1 ∧
      ∃ x : ℝ, -(2 / (k : ℝ)) < x ∧ x < 0 ∧
        (x : ℂ) ∈ spectrum ℂ (dynMat n t 0 1) ∧ ‖(x : ℂ)‖ < 2 / (k : ℝ) := by
  intro t n
  have hn2 : 2 ≤ n := by simp only [n]; nlinarith
  have ht_le : t ≤ n - 2 := by
    have h1 : k ^ 2 + 2 ≤ k * (k ^ 2 + 2) + 1 := by nlinarith
    simp only [t, n]; omega
  have hnm1 : n - 1 = k * (k ^ 2 + 2) := Nat.add_sub_cancel _ 1
  have hp1 : p1 n t = k := by
    rw [p1_def, hnm1]
    exact Nat.div_eq_of_lt_le (by simp only [t]; nlinarith) (by simp only [t]; nlinarith)
  have hp2 : p2 n t = k := by
    rw [p2_def, hnm1]
    exact Nat.div_eq_of_lt_le (by simp only [t]; nlinarith) (by simp only [t]; nlinarith)
  have hk6 : (6 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk
  have hkpos : (0 : ℝ) < (k : ℝ) := by linarith
  have hk2 : (36 : ℝ) ≤ (k : ℝ) ^ 2 := by nlinarith
  have hk3 : (216 : ℝ) ≤ (k : ℝ) ^ 3 := by nlinarith
  have hnr : (n : ℝ) = (k : ℝ) ^ 3 + 2 * (k : ℝ) + 1 := by
    have : n = k ^ 3 + 2 * k + 1 := by simp only [n]; ring
    exact_mod_cast this
  have htr : ((t + 1 : ℕ) : ℝ) = (k : ℝ) ^ 2 + 1 := by simp only [t]; push_cast; ring
  have hnpos : (0 : ℝ) < (n : ℝ) := by rw [hnr]; positivity
  have hineq : (4 : ℝ) * ((1 + 0) * ((t + 1 : ℕ) : ℝ) + 0) / ((n : ℝ) ^ 2) < 1 := by
    rw [div_lt_one (by positivity), hnr, htr]
    have hge : (k : ℝ) ^ 3 ≤ (k : ℝ) ^ 3 + 2 * (k : ℝ) + 1 := by linarith
    have hsq : (k : ℝ) ^ 3 * (k : ℝ) ^ 3 ≤ ((k : ℝ) ^ 3 + 2 * (k : ℝ) + 1) ^ 2 := by nlinarith
    have h4 : 4 * ((k : ℝ) ^ 2 + 1) < (k : ℝ) ^ 3 * (k : ℝ) ^ 3 := by nlinarith
    linarith
  refine ⟨hn2, ht_le, hp1, hp2, hineq, ?_⟩
  set γr : ℝ := ((t + 1 : ℕ) : ℝ) / (n : ℝ) + (0 : ℝ) / ((1 + 0) * (n : ℝ))
  have hγ_eq : γr = ((k : ℝ) ^ 2 + 1) / (n : ℝ) := by simp only [γr, zero_div, add_zero, htr]
  have hα_eq : 1 - (p1 n t : ℝ) * γr = ((k : ℝ) + 1) / (n : ℝ) := by
    rw [hp1, hγ_eq]; field_simp [hnpos.ne']; rw [hnr]; ring
  have hβ_eq : ((p1 n t + 1 : ℕ) : ℝ) * γr - 1 = (k : ℝ) * ((k : ℝ) - 1) / (n : ℝ) := by
    rw [hp1, hγ_eq]; push_cast; field_simp [hnpos.ne']; rw [hnr]; ring
  set a : ℝ := -(2 / (k : ℝ))
  have ha_neg : a < 0 := by simp only [a]; exact neg_lt_zero.mpr (by positivity)
  have hQ0 : realCircPoly n t 0 1 0 < 0 := by
    simp only [realCircPoly, zero_pow (Nat.succ_ne_zero _), zero_mul, mul_zero, zero_sub]
    rw [add_zero]
    change -(1 - (p1 n t : ℝ) * γr) < 0
    rw [hα_eq]; exact neg_lt_zero.mpr (by positivity)
  have hQa : 0 < realCircPoly n t 0 1 a := by
    change 0 < a ^ (p1 n t + 1) * (((1 + 0) / ((n : ℝ) * 1)) * (1 - a) ^ 2 + (1 - a) + γr) -
      ((1 - (p1 n t : ℝ) * γr) + (((p1 n t + 1 : ℕ) : ℝ) * γr - 1) * a)
    rw [hα_eq, hβ_eq]
    have hlin : -(((k : ℝ) + 1) / (n : ℝ) + (k : ℝ) * ((k : ℝ) - 1) / (n : ℝ) * a) =
        ((k : ℝ) - 3) / (n : ℝ) := by
      simp only [a]; field_simp [hnpos.ne', hkpos.ne']; ring
    have hfac_nn : 0 ≤ (1 + 0) / ((n : ℝ) * 1) * (1 - a) ^ 2 + (1 - a) + γr := by
      have : 0 ≤ 1 - a := by linarith
      have : 0 ≤ γr := by rw [hγ_eq]; positivity
      positivity
    have hfac_le : (1 + 0) / ((n : ℝ) * 1) * (1 - a) ^ 2 + (1 - a) + γr ≤ 2 := by
      have ha1 : 1 - a ≤ 4 / 3 := by
        simp only [a]
        have : 2 / (k : ℝ) ≤ 1 / 3 := by rw [div_le_div_iff₀ hkpos (by norm_num)]; linarith
        linarith
      have hsq1 : (1 - a) ^ 2 ≤ 2 := by nlinarith
      have hη1 : (1 + 0) / ((n : ℝ) * 1) ≤ 1 / 100 := by
        rw [div_le_div_iff₀ (by positivity) (by norm_num), hnr]; linarith
      have hγ1 : γr ≤ 1 / 5 := by
        rw [hγ_eq, hnr, div_le_div_iff₀ (by positivity) (by norm_num)]; nlinarith
      nlinarith
    have hpow_le : |a ^ (p1 n t + 1)| ≤ 64 / (k : ℝ) ^ 6 := by
      rw [hp1, abs_pow, show |a| = 2 / (k : ℝ) by
        simp only [a, abs_neg, abs_of_pos (show (0 : ℝ) < 2 / (k : ℝ) by positivity)]]
      have hle1 : 2 / (k : ℝ) ≤ 1 := (div_le_one hkpos).mpr (by linarith)
      have hpow6 : (2 / (k : ℝ)) ^ (k + 1) ≤ (2 / (k : ℝ)) ^ 6 :=
        pow_le_pow_of_le_one (by positivity) hle1 (by omega)
      have heq6 : (2 / (k : ℝ)) ^ 6 = 64 / (k : ℝ) ^ 6 := by rw [div_pow]; norm_num
      linarith
    have hterm_le : |a ^ (p1 n t + 1) *
        ((1 + 0) / ((n : ℝ) * 1) * (1 - a) ^ 2 + (1 - a) + γr)| ≤ 128 / (k : ℝ) ^ 6 := by
      rw [abs_mul, abs_of_nonneg hfac_nn]
      exact (mul_le_mul hpow_le hfac_le hfac_nn (by positivity)).trans_eq (by ring)
    have hcmp : 128 / (k : ℝ) ^ 6 < ((k : ℝ) - 3) / (n : ℝ) := by
      rw [div_lt_div_iff₀ (by positivity) hnpos, hnr]
      have h2k : (k : ℝ) ^ 3 + 2 * (k : ℝ) + 1 ≤ 2 * (k : ℝ) ^ 3 := by nlinarith
      have hk6_ge : 216 * (k : ℝ) ^ 3 ≤ (k : ℝ) ^ 6 := by
        rw [show (k : ℝ) ^ 6 = (k : ℝ) ^ 3 * (k : ℝ) ^ 3 by ring]
        exact mul_le_mul_of_nonneg_right hk3 (by positivity)
      calc 128 * ((k : ℝ) ^ 3 + 2 * (k : ℝ) + 1) ≤ 256 * (k : ℝ) ^ 3 := by linarith
        _ < 3 * (216 * (k : ℝ) ^ 3) := by linarith
        _ ≤ 3 * (k : ℝ) ^ 6 := by linarith
        _ ≤ ((k : ℝ) - 3) * (k : ℝ) ^ 6 :=
            mul_le_mul_of_nonneg_right (by linarith) (by positivity)
    linarith [(abs_le.mp hterm_le).1]
  obtain ⟨x, hxlo, hx0, hxspec, hxnorm⟩ := exists_neg_real_spectrum_of_realCircPoly hn2
    (by rw [hp1, hp2]) (by norm_num : (-1 : ℝ) < 0) zero_lt_one ha_neg hQ0 hQa
  refine ⟨x, by simpa [a] using hxlo, hx0, by simpa using hxspec, by simpa [a] using hxnorm⟩

private lemma mul_sq_lt_three_pow {m : ℕ} (hm : 11 ≤ m) : 66 * m ^ 2 < 3 ^ m := by
  induction m, hm using Nat.le_induction with
  | base => norm_num
  | succ m hm ih =>
    have hstep : 66 * (m + 1) ^ 2 < 3 * (66 * m ^ 2) := by nlinarith
    calc 66 * (m + 1) ^ 2 < 3 * (66 * m ^ 2) := hstep
      _ < 3 * 3 ^ m := Nat.mul_lt_mul_of_pos_left ih (by norm_num)
      _ = 3 ^ (m + 1) := by rw [pow_succ']

/-- Counterexample to literal Proposition 2.4 (`thm:ev3`) with $p_1(t) = p_2(t) = k \to \infty$,
exact divisibility $(t + 1) \mid n$, and $b = 10$: for every $k \ge 10$, $t = k$, and
$n = (k + 1)^2$, all literal hypotheses and $(t + 1) \mid n$ hold, yet $\beta > \alpha$ forces a
real negative interior eigenvalue $x \in (-11/3, 0)$ bounded strictly inside $|x| < (1 + b)/3$
rather than approaching the circle of radius $1 + b = 11$. -/
theorem counterexample_prop_ev3_div_b_large {k : ℕ} (hk : 10 ≤ k) :
    let t := k
    let n := (k + 1) ^ 2
    2 ≤ n ∧ t ≤ n - 2 ∧ t + 1 ∣ n ∧ p1 n t = k ∧ p2 n t = k ∧
      (4 : ℝ) * ((1 + 10) * ((t + 1 : ℕ) : ℝ) + 10) / ((n : ℝ) ^ 2) < 1 ∧
      ∃ x : ℝ, -(11 / 3 : ℝ) < x ∧ x < 0 ∧
        (x : ℂ) ∈ spectrum ℂ (dynMat n t 10 1) ∧ ‖(x : ℂ)‖ < 11 / 3 := by
  intro t n
  have hn2 : 2 ≤ n := by simp only [n]; nlinarith
  have ht_le : t ≤ n - 2 := by
    have h1 : k + 2 ≤ (k + 1) ^ 2 := by nlinarith
    simp only [t, n]; omega
  have hdvd : t + 1 ∣ n := ⟨k + 1, by simp only [n, t]; ring⟩
  have hnm1 : n - 1 = k ^ 2 + 2 * k := by
    have : n = (k ^ 2 + 2 * k) + 1 := by simp only [n]; ring
    omega
  have hp1 : p1 n t = k := by
    rw [p1_def, hnm1]
    exact Nat.div_eq_of_lt_le (by simp only [t]; nlinarith) (by simp only [t]; nlinarith)
  have hp2 : p2 n t = k := by
    rw [p2_def, hnm1]
    exact Nat.div_eq_of_lt_le (by simp only [t]; nlinarith) (by simp only [t]; nlinarith)
  have hk10 : (10 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk
  have hk1pos : (0 : ℝ) < (k : ℝ) + 1 := by linarith
  have hnr : (n : ℝ) = ((k : ℝ) + 1) ^ 2 := by simp only [n]; push_cast; ring
  have htr : ((t + 1 : ℕ) : ℝ) = (k : ℝ) + 1 := by simp only [t]; push_cast; ring
  have hnpos : (0 : ℝ) < (n : ℝ) := by rw [hnr]; positivity
  have h121 : (121 : ℝ) ≤ ((k : ℝ) + 1) ^ 2 := by nlinarith
  have hineq : (4 : ℝ) * ((1 + 10) * ((t + 1 : ℕ) : ℝ) + 10) / ((n : ℝ) ^ 2) < 1 := by
    rw [div_lt_one (by positivity), hnr, htr]; nlinarith
  refine ⟨hn2, ht_le, hdvd, hp1, hp2, hineq, ?_⟩
  set γr : ℝ := ((t + 1 : ℕ) : ℝ) / (n : ℝ) + (10 : ℝ) / ((1 + 10) * (n : ℝ))
  have hα_eq : 1 - (p1 n t : ℝ) * γr = ((k : ℝ) + 11) / (11 * ((k : ℝ) + 1) ^ 2) := by
    simp only [γr]; rw [hp1, htr, hnr]; field_simp [hk1pos.ne']; ring
  have hβ_eq : ((p1 n t + 1 : ℕ) : ℝ) * γr - 1 =
      10 * ((k : ℝ) + 1) / (11 * ((k : ℝ) + 1) ^ 2) := by
    simp only [γr]; rw [hp1, htr, hnr]; field_simp [hk1pos.ne']; ring
  set a : ℝ := -(1 / 3 : ℝ)
  have ha_neg : a < 0 := by simp only [a]; norm_num
  have hQ0 : realCircPoly n t 10 1 0 < 0 := by
    simp only [realCircPoly, zero_pow (Nat.succ_ne_zero _), zero_mul, mul_zero, add_zero,
      zero_sub]
    change -(1 - (p1 n t : ℝ) * γr) < 0
    rw [hα_eq]; exact neg_lt_zero.mpr (by positivity)
  have hQa : 0 < realCircPoly n t 10 1 a := by
    change 0 < a ^ (p1 n t + 1) * (((1 + 10) / ((n : ℝ) * 1)) * (1 - a) ^ 2 + (1 - a) + γr) -
      ((1 - (p1 n t : ℝ) * γr) + (((p1 n t + 1 : ℕ) : ℝ) * γr - 1) * a)
    rw [hα_eq, hβ_eq]
    have hlin : -(((k : ℝ) + 11) / (11 * ((k : ℝ) + 1) ^ 2) +
        10 * ((k : ℝ) + 1) / (11 * ((k : ℝ) + 1) ^ 2) * a) =
        (7 * (k : ℝ) - 23) / (33 * ((k : ℝ) + 1) ^ 2) := by
      simp only [a]; field_simp [hk1pos.ne']; ring
    have hfac_nn : 0 ≤ (1 + 10) / ((n : ℝ) * 1) * (1 - a) ^ 2 + (1 - a) + γr := by
      have : 0 ≤ 1 - a := by simp only [a]; norm_num
      have : 0 ≤ γr := by simp only [γr]; positivity
      positivity
    have hfac_le : (1 + 10) / ((n : ℝ) * 1) * (1 - a) ^ 2 + (1 - a) + γr ≤ 2 := by
      have h1a : 1 - a = 4 / 3 := by simp only [a]; norm_num
      have hη1 : (1 + 10) / ((n : ℝ) * 1) ≤ 1 / 11 := by
        rw [hnr, div_le_div_iff₀ (by positivity) (by norm_num)]; linarith
      have hγ1 : ((t + 1 : ℕ) : ℝ) / (n : ℝ) ≤ 1 / 11 := by
        rw [htr, hnr, div_le_div_iff₀ (by positivity) (by norm_num)]; nlinarith
      have hγ2 : (10 : ℝ) / ((1 + 10) * (n : ℝ)) ≤ 1 / 100 := by
        rw [hnr, div_le_div_iff₀ (by positivity) (by norm_num)]; linarith
      simp only [γr]; rw [h1a]; linarith
    have h3pow : 66 * ((k : ℝ) + 1) ^ 2 < (3 : ℝ) ^ (k + 1) := by
      have hnat : 66 * (k + 1) ^ 2 < 3 ^ (k + 1) := mul_sq_lt_three_pow (by omega)
      exact_mod_cast hnat
    have hpow_eq : |a ^ (p1 n t + 1)| = 1 / (3 : ℝ) ^ (k + 1) := by
      rw [hp1, abs_pow, show |a| = 1 / 3 by simp only [a]; norm_num, div_pow, one_pow]
    have hterm_le : |a ^ (p1 n t + 1) *
        ((1 + 10) / ((n : ℝ) * 1) * (1 - a) ^ 2 + (1 - a) + γr)| ≤ 2 / (3 : ℝ) ^ (k + 1) := by
      rw [abs_mul, abs_of_nonneg hfac_nn, hpow_eq]
      exact (mul_le_mul_of_nonneg_left hfac_le (by positivity)).trans_eq (by ring)
    have hcmp : 2 / (3 : ℝ) ^ (k + 1) < (7 * (k : ℝ) - 23) / (33 * ((k : ℝ) + 1) ^ 2) := by
      rw [div_lt_div_iff₀ (by positivity) (by positivity)]; nlinarith
    linarith [(abs_le.mp hterm_le).1]
  obtain ⟨x, hxlo, hx0, hxspec, hxnorm⟩ := exists_neg_real_spectrum_of_realCircPoly hn2
    (by rw [hp1, hp2]) (by norm_num : (-1 : ℝ) < 10) zero_lt_one ha_neg hQ0 hQa
  refine ⟨x, by norm_num [a] at hxlo; linarith, hx0, by simpa using hxspec, ?_⟩
  rw [Complex.norm_real, Real.norm_eq_abs]; norm_num [a] at hxnorm; linarith

end Papers.arxiv_2411_06472
