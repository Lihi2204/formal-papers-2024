module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Sultan Aitzhan, David M. Ambrose, "Local
   well-posedness of the Benjamin-Ono equation with spatially quasiperiodic data",
   arXiv:2412.12457, https://arxiv.org/abs/2412.12457. Original paper copyright (c) 2024 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md. -/

public import Papers.arxiv_2412_12457.HsCauchyEstimates

/-!
# Cauchy-Like Bounds and `linearCauchyBound` Refutation

This module completes Section 3.4 of Aitzhan–Ambrose (`arXiv:2412.12457v1`):

1. Corollary `\label{CauchyLikeBound}` (`L1426–1482`): deterministic and compact-uniform bounds for
   `\eqref{nonlinearCauchyBound}` in $H^{s - 1 - \gamma_1}_{qp}$ ($\gamma_1 > 0$,
   $s - 1 - \gamma_1 > N / 2$) and the repaired `\eqref{linearCauchyBound}` in
   $H^{s - 2 - \gamma_2}_{qp}$ ($\gamma_2 \ge 0$), together with direct approximation bounds against
   `boNonlinear` and `boLinear` used in Section 4 (`\eqref{nonlinearSolBound}` and repaired
   `\eqref{linearSolBound}`).
2. Explicit refutation of the printed $H^{s - 2\gamma_2}_{qp}$ norm in `\eqref{linearCauchyBound}`
   (`L1435`, `L1475`) and `\eqref{linearSolBound}` (`L1639`): for $N = 2$, $s = 3$, $\alpha = (1,
   \sqrt{2})$, and every $\gamma_2 \in (0, 1 / 2]$, the initial datum
   $\hat{u}_0(\pm(j, 0)) = j^{-4}$ satisfies $u_0 \in H^3_{qp}$, while along
   $\delta = n^{(s-2)/s - \varepsilon}$ the differences
   $\chi_n H u_{xx} - \chi_m H v_{xx}$ and truncated terms $\chi_n H u^\delta_{xx}$ grow
   unboundedly in $H^{s - 2\gamma_2}_{qp}$ at $t = 0$.

## Source correspondence

Formalizes Section 3.4 Corollary `\label{CauchyLikeBound}` (`\eqref{nonlinearCauchyBound}`,
`\eqref{linearCauchyBound}`, `L1426–1482`) and Section 4 limit-comparison bounds
(`\eqref{nonlinearSolBound}`, repaired `\eqref{linearSolBound}`, `L1634–1641`) of Aitzhan–Ambrose,
`arXiv:2412.12457v1` (2024-12-16). Proposition `\label{HsContData}` is formalized in
`WellPosedness.lean`.

## Formalization Notes

In Corollary `\label{CauchyLikeBound}` (`\eqref{linearCauchyBound}`, `L1435`), its proof (`L1475`),
and Section 4 (`\eqref{linearSolBound}`, `L1639`), the linear term difference is written in
$H^{s - 2\gamma_2}_{qp}$ instead of $H^{s - 2 - \gamma_2}_{qp}$.
`exists_counterexample_linearCauchyBound`, `exists_counterexample_linearCauchyBound_half`, and
`exists_counterexample_linearSolBound` refute the printed $H^{s - 2\gamma_2}_{qp}$ statements for
every $\gamma_2 \in (0, 1 / 2]$ on $N = 2$, $s = 3$, $\alpha = (1, \sqrt{2})$.
-/

public section

open Filter Metric Set
open scoped InnerProductSpace Topology

noncomputable section

namespace Papers.arxiv_2412_12457

/-! ### Single-Cutoff Tail Estimate -/

section TailEstimate

variable {N : ℕ}

/-- Tail bound for a single frequency truncation error in `QPSobolev`: for $s_1 \le s_2$,
$n > 0$, and $v \in H^{s_2}_{qp}$,
$\|\chi_n v - v\|_{H^{s_1}_{qp}} \le (|\alpha| / n)^{s_2 - s_1} \|v\|_{H^{s_2}_{qp}}$. -/
theorem norm_chiTrunc_castLE_sub_le (α : Fin N → ℝ) {s₁ s₂ n : ℝ} (h : s₁ ≤ s₂) (hn : 0 < n)
    (v : QPSobolev N s₂) :
    ‖QPSobolev.chiTrunc α n (QPSobolev.castLE h v) - QPSobolev.castLE h v‖ ≤
      (freqNorm α / n) ^ (s₂ - s₁) * ‖v‖ := by
  have hl : 0 ≤ s₂ - s₁ := sub_nonneg.mpr h
  have hC_nn : 0 ≤ freqNorm α / n := div_nonneg (freqNorm_nonneg α) hn.le
  have hCl_nn : 0 ≤ (freqNorm α / n) ^ (s₂ - s₁) := Real.rpow_nonneg hC_nn _
  have hsq : ‖QPSobolev.chiTrunc α n (QPSobolev.castLE h v) - QPSobolev.castLE h v‖ ^ 2 ≤
      ((freqNorm α / n) ^ (s₂ - s₁) * ‖v‖) ^ 2 := by
    rw [QPSobolev.norm_sq_eq, mul_pow, QPSobolev.norm_sq_eq, ← tsum_mul_left]
    refine Summable.tsum_le_tsum (fun k ↦ ?_)
      (QPSobolev.chiTrunc α n (QPSobolev.castLE h v) - QPSobolev.castLE h v).summable_sq
      (v.summable_sq.mul_left (((freqNorm α / n) ^ (s₂ - s₁)) ^ 2))
    simp only [QPSobolev.sub_coeff, QPSobolev.chiTrunc_coeff, QPSobolev.castLE_coeff]
    by_cases hkn : |freqDot α k| < n
    · simp only [ite_eq_left hkn, sub_self, norm_zero, ne_eq, OfNat.ofNat_ne_zero,
        not_false_eq_true, zero_pow, mul_zero]
      positivity [jpBracket_rpow_pos k (2 * s₁), jpBracket_rpow_pos k (2 * s₂)]
    · simp only [ite_eq_right hkn, zero_sub, norm_neg]
      have hmin : n ≤ |freqDot α k| := not_lt.mp hkn
      have hcs : n ≤ freqNorm α * jpBracket k :=
        hmin.trans ((abs_freqDot_le α k).trans
          (mul_le_mul_of_nonneg_left (latticeNorm_le_jpBracket k) (freqNorm_nonneg α)))
      have hone : 1 ≤ (freqNorm α / n) * jpBracket k := by
        have hmul := mul_le_mul_of_nonneg_left hcs (inv_nonneg.mpr hn.le)
        rw [inv_mul_cancel₀ hn.ne'] at hmul
        exact hmul.trans_eq (by ring)
      have hrpow : 1 ≤ (freqNorm α / n) ^ (s₂ - s₁) * jpBracket k ^ (s₂ - s₁) := by
        rw [← Real.mul_rpow hC_nn (jpBracket_pos k).le]
        exact Real.one_le_rpow hone hl
      have hpow2 : 1 ≤ ((freqNorm α / n) ^ (s₂ - s₁)) ^ 2 * (jpBracket k ^ (s₂ - s₁)) ^ 2 := by
        rw [← mul_pow]; nlinarith
      have hjp_eq : jpBracket k ^ (2 * s₁) * (jpBracket k ^ (s₂ - s₁)) ^ 2 =
          jpBracket k ^ (2 * s₂) := by
        rw [jpBracket_rpow_two_mul, ← mul_pow, ← Real.rpow_add (jpBracket_pos k), add_sub_cancel,
          jpBracket_rpow_two_mul]
      calc jpBracket k ^ (2 * s₁) * ‖v.coeff k‖ ^ 2
          = 1 * (jpBracket k ^ (2 * s₁) * ‖v.coeff k‖ ^ 2) := (one_mul _).symm
        _ ≤ (((freqNorm α / n) ^ (s₂ - s₁)) ^ 2 * (jpBracket k ^ (s₂ - s₁)) ^ 2) *
              (jpBracket k ^ (2 * s₁) * ‖v.coeff k‖ ^ 2) :=
            mul_le_mul_of_nonneg_right hpow2
              (mul_nonneg (jpBracket_rpow_pos k (2 * s₁)).le (sq_nonneg _))
        _ = ((freqNorm α / n) ^ (s₂ - s₁)) ^ 2 *
              ((jpBracket k ^ (2 * s₁) * (jpBracket k ^ (s₂ - s₁)) ^ 2) * ‖v.coeff k‖ ^ 2) := by
            ring
        _ = ((freqNorm α / n) ^ (s₂ - s₁)) ^ 2 * (jpBracket k ^ (2 * s₂) * ‖v.coeff k‖ ^ 2) := by
            rw [hjp_eq]
  exact nonneg_le_nonneg_of_sq_le_sq (mul_nonneg hCl_nn (norm_nonneg v))
    (by simpa [sq] using hsq)

end TailEstimate

/-! ### Corollary `\label{CauchyLikeBound}` -/

section CauchyLikeBoundSection

variable {N : ℕ}

private lemma max_inv_rpow_le_gamma {n m a b : ℝ} (hn : 1 ≤ n) (hm : 1 ≤ m)
    (hba : a ≤ b) :
    max (1 / n) (1 / m) ^ b ≤ max (1 / n) (1 / m) ^ a := by
  have hpos : 0 < max (1 / n) (1 / m) :=
    lt_of_lt_of_le (one_div_pos.mpr (lt_of_lt_of_le zero_lt_one hn)) (le_max_left _ _)
  have hle1 : max (1 / n) (1 / m) ≤ 1 :=
    max_le ((div_le_one (lt_of_lt_of_le zero_lt_one hn)).mpr hn)
      ((div_le_one (lt_of_lt_of_le zero_lt_one hm)).mpr hm)
  exact Real.rpow_le_rpow_of_exponent_ge hpos hle1 hba

/-- Deterministic constant for the nonlinear Cauchy-like bound (`\eqref{nonlinearCauchyBound}`) in
$H^{s - 1 - \gamma_1}_{qp}$. -/
def nonlinCauchyLikeConst (N : ℕ) (s γ₁ : ℝ) (α : Fin N → ℝ) (B : ℝ) : ℝ :=
  2 * algebraConst N (s - 1 - γ₁) * freqNorm α * B +
    (algebraConst N (s - 1 - γ₁) * freqNorm α ^ (1 + γ₁) +
      algebraConst N (s - 1 - γ₁) * freqNorm α ^ (2 + γ₁) +
      algebraConst N (s - 1) * freqNorm α ^ (1 + γ₁)) * B ^ 2

lemma nonlinCauchyLikeConst_def (N : ℕ) (s γ₁ : ℝ) (α : Fin N → ℝ) (B : ℝ) :
    nonlinCauchyLikeConst N s γ₁ α B =
      2 * algebraConst N (s - 1 - γ₁) * freqNorm α * B +
        (algebraConst N (s - 1 - γ₁) * freqNorm α ^ (1 + γ₁) +
          algebraConst N (s - 1 - γ₁) * freqNorm α ^ (2 + γ₁) +
          algebraConst N (s - 1) * freqNorm α ^ (1 + γ₁)) * B ^ 2 := by rfl

lemma nonlinCauchyLikeConst_nonneg {N : ℕ} {s γ₁ : ℝ} {α : Fin N → ℝ} {B : ℝ}
    (hB : 0 ≤ B) : 0 ≤ nonlinCauchyLikeConst N s γ₁ α B := by
  rw [nonlinCauchyLikeConst_def]
  have ha1 := algebraConst_nonneg N (s - 1 - γ₁)
  have ha2 := algebraConst_nonneg N (s - 1)
  have hf := freqNorm_nonneg α
  have hr1 : 0 ≤ freqNorm α ^ (1 + γ₁) := Real.rpow_nonneg hf _
  have hr2 : 0 ≤ freqNorm α ^ (2 + γ₁) := Real.rpow_nonneg hf _
  positivity

private lemma castLE_chiDerivOp_eq_chiTrunc {s₁ s₂ : ℝ} (h : s₁ ≤ s₂ - 1) (α : Fin N → ℝ)
    (n : ℝ) (u : QPSobolev N s₂) :
    QPSobolev.castLE (h.trans (sub_le_self s₂ zero_le_one)) (QPSobolev.chiDerivOp α n u) =
      QPSobolev.chiTrunc α n (QPSobolev.castLE h (QPSobolev.derivOp α u)) := by
  ext k
  simp only [QPSobolev.castLE_coeff, QPSobolev.chiDerivOp_coeff, QPSobolev.chiTrunc_coeff,
    QPSobolev.derivOp_coeff]

/-- Deterministic nonlinear Cauchy-like difference bound (`\eqref{nonlinearCauchyBound}`): for
$s > N/2 + 1$, $\gamma_1 > 0$ with $s - 1 - \gamma_1 > N/2$, cutoffs $n, m \ge 1$, and
$\|u\|_{H^s_{qp}}, \|v\|_{H^s_{qp}} \le B$,
$\|\chi_n[(\chi_n u)(\chi_n u_x)] - \chi_m[(\chi_m v)(\chi_m v_x)]\|_{H^{s - 1 - \gamma_1}_{qp}}
\le C (\|u - v\|_{H^s_{qp}} + \max(1/n, 1/m)^{\gamma_1})$. -/
theorem norm_regBONonlinear_sub_castLE_le {s γ₁ : ℝ} (hs : (N : ℝ) / 2 + 1 < s)
    (hγ₁_pos : 0 < γ₁) (hγ₁_alg : (N : ℝ) / 2 < s - 1 - γ₁) (α : Fin N → ℝ)
    {n m B : ℝ} (hn : 1 ≤ n) (hm : 1 ≤ m) {u v : QPSobolev N s}
    (hu : ‖u‖ ≤ B) (hv : ‖v‖ ≤ B) :
    ‖QPSobolev.castLE (by linarith : s - 1 - γ₁ ≤ s)
        (regBONonlinear (lt_trans (lt_add_one _) hs) α n u -
          regBONonlinear (lt_trans (lt_add_one _) hs) α m v)‖ ≤
      nonlinCauchyLikeConst N s γ₁ α B * (‖u - v‖ + max (1 / n) (1 / m) ^ γ₁) := by
  have hs_alg : (N : ℝ) / 2 < s := lt_trans (lt_add_one _) hs
  have hs_sub1 : (N : ℝ) / 2 < s - 1 := lt_sub_iff_add_lt.mpr hs
  have hn0 : 0 < n := lt_of_lt_of_le zero_lt_one hn
  have hm0 : 0 < m := lt_of_lt_of_le zero_lt_one hm
  have hB : 0 ≤ B := (norm_nonneg u).trans hu
  have ha : 0 ≤ freqNorm α := freqNorm_nonneg α
  have hle : s - 1 - γ₁ ≤ s := by linarith
  have hle' : s - 1 - γ₁ ≤ s - 1 := by linarith
  have hc1 := algebraConst_nonneg N (s - 1 - γ₁)
  have hc2 := algebraConst_nonneg N (s - 1)
  let μ : ℝ := max (1 / n) (1 / m)
  have hμ_nn : 0 ≤ μ := le_trans (by positivity) (le_max_left _ _)
  have hdecomp := regBONonlinear_sub_decomp hs_alg α n m u v
  rw [hdecomp, map_add, map_add, map_add, map_add]
  -- Term I
  let t1 := QPSobolev.chiTrunc α m
    (QPSobolev.algebraMul hs_alg (QPSobolev.chiTrunc α m v) (QPSobolev.chiDerivOp α m (u - v)))
  have ht1 : ‖QPSobolev.castLE hle t1‖ ≤
      algebraConst N (s - 1 - γ₁) * freqNorm α * B * ‖u - v‖ := by
    have heq : QPSobolev.castLE hle t1 = QPSobolev.chiTrunc α m
        (QPSobolev.algebraMul hγ₁_alg (QPSobolev.castLE hle (QPSobolev.chiTrunc α m v))
          (QPSobolev.castLE hle (QPSobolev.chiDerivOp α m (u - v)))) := by
      ext k; simp [t1]
    have hdv : ‖QPSobolev.castLE hle (QPSobolev.chiDerivOp α m (u - v))‖ ≤
        freqNorm α * ‖u - v‖ := by
      have hc : QPSobolev.castLE hle (QPSobolev.chiDerivOp α m (u - v)) =
          QPSobolev.chiTrunc α m (QPSobolev.castLE hle' (QPSobolev.derivOp α (u - v))) := by
        ext k
        simp only [QPSobolev.castLE_coeff, QPSobolev.chiDerivOp_coeff,
          QPSobolev.chiTrunc_coeff, QPSobolev.derivOp_coeff]
      rw [hc]
      exact (QPSobolev.norm_chiTrunc_le α m _).trans
        ((QPSobolev.norm_castLE_le hle' _).trans (QPSobolev.norm_derivOp_le α (u - v)))
    rw [heq]
    refine (QPSobolev.norm_chiTrunc_le α m _).trans
      ((QPSobolev.norm_algebraMul_le hγ₁_alg _ _).trans ?_)
    have hv' : ‖QPSobolev.castLE hle (QPSobolev.chiTrunc α m v)‖ ≤ B :=
      (QPSobolev.norm_castLE_le hle _).trans ((QPSobolev.norm_chiTrunc_le α m v).trans hv)
    calc algebraConst N (s - 1 - γ₁) * ‖QPSobolev.castLE hle (QPSobolev.chiTrunc α m v)‖ *
          ‖QPSobolev.castLE hle (QPSobolev.chiDerivOp α m (u - v))‖
        ≤ algebraConst N (s - 1 - γ₁) * B * (freqNorm α * ‖u - v‖) :=
          mul_le_mul (mul_le_mul_of_nonneg_left hv' hc1) hdv (norm_nonneg _)
            (mul_nonneg hc1 hB)
      _ = algebraConst N (s - 1 - γ₁) * freqNorm α * B * ‖u - v‖ := by ring
  -- Term II
  let t2 := QPSobolev.chiTrunc α m
    (QPSobolev.algebraMul hs_alg (QPSobolev.chiTrunc α m (u - v)) (QPSobolev.chiDerivOp α m u))
  have ht2 : ‖QPSobolev.castLE hle t2‖ ≤
      algebraConst N (s - 1 - γ₁) * freqNorm α * B * ‖u - v‖ := by
    have heq : QPSobolev.castLE hle t2 = QPSobolev.chiTrunc α m
        (QPSobolev.algebraMul hγ₁_alg (QPSobolev.castLE hle (QPSobolev.chiTrunc α m (u - v)))
          (QPSobolev.castLE hle (QPSobolev.chiDerivOp α m u))) := by
      ext k; simp [t2]
    have hdu : ‖QPSobolev.castLE hle (QPSobolev.chiDerivOp α m u)‖ ≤ freqNorm α * B := by
      have hc : QPSobolev.castLE hle (QPSobolev.chiDerivOp α m u) =
          QPSobolev.chiTrunc α m (QPSobolev.castLE hle' (QPSobolev.derivOp α u)) := by
        ext k
        simp only [QPSobolev.castLE_coeff, QPSobolev.chiDerivOp_coeff,
          QPSobolev.chiTrunc_coeff, QPSobolev.derivOp_coeff]
      rw [hc]
      exact (QPSobolev.norm_chiTrunc_le α m _).trans
        ((QPSobolev.norm_castLE_le hle' _).trans
          ((QPSobolev.norm_derivOp_le α u).trans (mul_le_mul_of_nonneg_left hu ha)))
    rw [heq]
    refine (QPSobolev.norm_chiTrunc_le α m _).trans
      ((QPSobolev.norm_algebraMul_le hγ₁_alg _ _).trans ?_)
    have hw' : ‖QPSobolev.castLE hle (QPSobolev.chiTrunc α m (u - v))‖ ≤ ‖u - v‖ :=
      (QPSobolev.norm_castLE_le hle _).trans (QPSobolev.norm_chiTrunc_le α m (u - v))
    calc algebraConst N (s - 1 - γ₁) * ‖QPSobolev.castLE hle (QPSobolev.chiTrunc α m (u - v))‖ *
          ‖QPSobolev.castLE hle (QPSobolev.chiDerivOp α m u)‖
        ≤ algebraConst N (s - 1 - γ₁) * ‖u - v‖ * (freqNorm α * B) :=
          mul_le_mul (mul_le_mul_of_nonneg_left hw' hc1) hdu (norm_nonneg _)
            (mul_nonneg hc1 (norm_nonneg _))
      _ = algebraConst N (s - 1 - γ₁) * freqNorm α * B * ‖u - v‖ := by ring
  -- Term III
  let t3 := QPSobolev.chiTrunc α m (QPSobolev.algebraMul hs_alg (QPSobolev.chiTrunc α m u)
    (QPSobolev.chiDerivOp α n u - QPSobolev.chiDerivOp α m u))
  have ht3 : ‖QPSobolev.castLE hle t3‖ ≤
      algebraConst N (s - 1 - γ₁) * freqNorm α ^ (1 + γ₁) * B ^ 2 * μ ^ γ₁ := by
    have heq : QPSobolev.castLE hle t3 = QPSobolev.chiTrunc α m
        (QPSobolev.algebraMul hγ₁_alg (QPSobolev.castLE hle (QPSobolev.chiTrunc α m u))
          (QPSobolev.castLE hle (QPSobolev.chiDerivOp α n u - QPSobolev.chiDerivOp α m u))) := by
      ext k; simp [t3]
    have hsub_eq : QPSobolev.castLE hle
          (QPSobolev.chiDerivOp α n u - QPSobolev.chiDerivOp α m u) =
        QPSobolev.chiTrunc α n (QPSobolev.castLE hle' (QPSobolev.derivOp α u)) -
          QPSobolev.chiTrunc α m (QPSobolev.castLE hle' (QPSobolev.derivOp α u)) := by
      ext k
      simp only [QPSobolev.castLE_coeff, QPSobolev.sub_coeff, QPSobolev.chiDerivOp_coeff,
        QPSobolev.chiTrunc_coeff, QPSobolev.derivOp_coeff]
    have hsub_bd : ‖QPSobolev.castLE hle
          (QPSobolev.chiDerivOp α n u - QPSobolev.chiDerivOp α m u)‖ ≤
        freqNorm α ^ γ₁ * μ ^ γ₁ * (freqNorm α * B) := by
      rw [hsub_eq]
      refine (QPSobolev.norm_chiTrunc_sub_castLE_le_norm α hle' hn0 hm0
        (QPSobolev.derivOp α u)).trans ?_
      rw [show (s - 1) - (s - 1 - γ₁) = γ₁ by ring, Real.mul_rpow ha hμ_nn]
      exact mul_le_mul_of_nonneg_left
        ((QPSobolev.norm_derivOp_le α u).trans (mul_le_mul_of_nonneg_left hu ha))
        (mul_nonneg (Real.rpow_nonneg ha _) (Real.rpow_nonneg hμ_nn _))
    have hu' : ‖QPSobolev.castLE hle (QPSobolev.chiTrunc α m u)‖ ≤ B :=
      (QPSobolev.norm_castLE_le hle _).trans ((QPSobolev.norm_chiTrunc_le α m u).trans hu)
    rw [heq]
    refine (QPSobolev.norm_chiTrunc_le α m _).trans
      ((QPSobolev.norm_algebraMul_le hγ₁_alg _ _).trans ?_)
    have hexp : freqNorm α ^ γ₁ * freqNorm α = freqNorm α ^ (1 + γ₁) := by
      rcases eq_or_lt_of_le ha with ha0 | ha_pos
      · rw [← ha0, Real.zero_rpow hγ₁_pos.ne', zero_mul, Real.zero_rpow (by linarith)]
      · rw [add_comm, Real.rpow_add ha_pos, Real.rpow_one]
    calc algebraConst N (s - 1 - γ₁) * ‖QPSobolev.castLE hle (QPSobolev.chiTrunc α m u)‖ *
          ‖QPSobolev.castLE hle (QPSobolev.chiDerivOp α n u - QPSobolev.chiDerivOp α m u)‖
        ≤ algebraConst N (s - 1 - γ₁) * B * (freqNorm α ^ γ₁ * μ ^ γ₁ * (freqNorm α * B)) :=
          mul_le_mul (mul_le_mul_of_nonneg_left hu' hc1) hsub_bd (norm_nonneg _)
            (mul_nonneg hc1 hB)
      _ = algebraConst N (s - 1 - γ₁) * (freqNorm α ^ γ₁ * freqNorm α) * B ^ 2 * μ ^ γ₁ := by
          ring
      _ = algebraConst N (s - 1 - γ₁) * freqNorm α ^ (1 + γ₁) * B ^ 2 * μ ^ γ₁ := by
          rw [hexp]
  -- Term IV
  let t4 := QPSobolev.chiTrunc α m (QPSobolev.algebraMul hs_alg
    (QPSobolev.chiTrunc α n u - QPSobolev.chiTrunc α m u) (QPSobolev.chiDerivOp α n u))
  have ht4 : ‖QPSobolev.castLE hle t4‖ ≤
      algebraConst N (s - 1 - γ₁) * freqNorm α ^ (2 + γ₁) * B ^ 2 * μ ^ γ₁ := by
    have heq : QPSobolev.castLE hle t4 = QPSobolev.chiTrunc α m
        (QPSobolev.algebraMul hγ₁_alg
          (QPSobolev.chiTrunc α n (QPSobolev.castLE hle u) -
            QPSobolev.chiTrunc α m (QPSobolev.castLE hle u))
          (QPSobolev.castLE hle (QPSobolev.chiDerivOp α n u))) := by
      ext k; simp [t4]
    have hsub_bd : ‖QPSobolev.chiTrunc α n (QPSobolev.castLE hle u) -
          QPSobolev.chiTrunc α m (QPSobolev.castLE hle u)‖ ≤
        freqNorm α ^ (1 + γ₁) * μ ^ γ₁ * B := by
      refine (QPSobolev.norm_chiTrunc_sub_castLE_le_norm α hle hn0 hm0 u).trans ?_
      rw [show s - (s - 1 - γ₁) = 1 + γ₁ by ring, Real.mul_rpow ha hμ_nn]
      have hμ_ge := max_inv_rpow_le_gamma hn hm (by linarith : γ₁ ≤ 1 + γ₁)
      exact mul_le_mul
        (mul_le_mul_of_nonneg_left hμ_ge (Real.rpow_nonneg ha _)) hu (norm_nonneg _)
        (mul_nonneg (Real.rpow_nonneg ha _) (Real.rpow_nonneg hμ_nn _))
    have hdu : ‖QPSobolev.castLE hle (QPSobolev.chiDerivOp α n u)‖ ≤ freqNorm α * B := by
      have hc : QPSobolev.castLE hle (QPSobolev.chiDerivOp α n u) =
          QPSobolev.chiTrunc α n (QPSobolev.castLE hle' (QPSobolev.derivOp α u)) := by
        ext k
        simp only [QPSobolev.castLE_coeff, QPSobolev.chiDerivOp_coeff,
          QPSobolev.chiTrunc_coeff, QPSobolev.derivOp_coeff]
      rw [hc]
      exact (QPSobolev.norm_chiTrunc_le α n _).trans
        ((QPSobolev.norm_castLE_le hle' _).trans
          ((QPSobolev.norm_derivOp_le α u).trans (mul_le_mul_of_nonneg_left hu ha)))
    have hexp : freqNorm α ^ (1 + γ₁) * freqNorm α = freqNorm α ^ (2 + γ₁) := by
      rcases eq_or_lt_of_le ha with ha0 | ha_pos
      · rw [← ha0, Real.zero_rpow (by linarith), zero_mul, Real.zero_rpow (by linarith)]
      · calc freqNorm α ^ (1 + γ₁) * freqNorm α
            = freqNorm α ^ (1 + γ₁) * freqNorm α ^ (1 : ℝ) := by rw [Real.rpow_one]
          _ = freqNorm α ^ ((1 + γ₁) + 1) := (Real.rpow_add ha_pos _ _).symm
          _ = freqNorm α ^ (2 + γ₁) := by congr 1; ring
    rw [heq]
    refine (QPSobolev.norm_chiTrunc_le α m _).trans
      ((QPSobolev.norm_algebraMul_le hγ₁_alg _ _).trans ?_)
    calc algebraConst N (s - 1 - γ₁) *
          ‖QPSobolev.chiTrunc α n (QPSobolev.castLE hle u) -
            QPSobolev.chiTrunc α m (QPSobolev.castLE hle u)‖ *
          ‖QPSobolev.castLE hle (QPSobolev.chiDerivOp α n u)‖
        ≤ algebraConst N (s - 1 - γ₁) * (freqNorm α ^ (1 + γ₁) * μ ^ γ₁ * B) *
            (freqNorm α * B) :=
          mul_le_mul (mul_le_mul_of_nonneg_left hsub_bd hc1) hdu (norm_nonneg _)
            (mul_nonneg hc1 (mul_nonneg (mul_nonneg (Real.rpow_nonneg ha _)
              (Real.rpow_nonneg hμ_nn _)) hB))
      _ = algebraConst N (s - 1 - γ₁) * (freqNorm α ^ (1 + γ₁) * freqNorm α) *
            B ^ 2 * μ ^ γ₁ := by ring
      _ = algebraConst N (s - 1 - γ₁) * freqNorm α ^ (2 + γ₁) * B ^ 2 * μ ^ γ₁ := by
          rw [hexp]
  -- Term V
  let P_s := QPSobolev.algebraMul hs_alg (QPSobolev.chiTrunc α n u) (QPSobolev.chiDerivOp α n u)
  let t5 := QPSobolev.chiTrunc α n P_s - QPSobolev.chiTrunc α m P_s
  have ht5 : ‖QPSobolev.castLE hle t5‖ ≤
      algebraConst N (s - 1) * freqNorm α ^ (1 + γ₁) * B ^ 2 * μ ^ γ₁ := by
    let P₁ : QPSobolev N (s - 1) := QPSobolev.castLE (sub_le_self s zero_le_one) P_s
    have hP₁_eq : P₁ = QPSobolev.algebraMul hs_sub1
        (QPSobolev.castLE (sub_le_self s zero_le_one) (QPSobolev.chiTrunc α n u))
        (QPSobolev.chiTrunc α n (QPSobolev.derivOp α u)) := by
      dsimp only [P₁, P_s]
      rw [QPSobolev.castLE_algebraMul hs_sub1 hs_alg, QPSobolev.castLE_chiDerivOp_eq]
    have hP₁_bd : ‖P₁‖ ≤ algebraConst N (s - 1) * B * (freqNorm α * B) := by
      rw [hP₁_eq]
      exact (QPSobolev.norm_algebraMul_le hs_sub1 _ _).trans
        (mul_le_mul
          (mul_le_mul_of_nonneg_left
            ((QPSobolev.norm_castLE_le _ _).trans ((QPSobolev.norm_chiTrunc_le α n u).trans hu))
            hc2)
          ((QPSobolev.norm_chiTrunc_le α n _).trans
            ((QPSobolev.norm_derivOp_le α u).trans (mul_le_mul_of_nonneg_left hu ha)))
          (norm_nonneg _) (mul_nonneg hc2 hB))
    have ht5_eq : QPSobolev.castLE hle t5 =
        QPSobolev.chiTrunc α n (QPSobolev.castLE hle' P₁) -
          QPSobolev.chiTrunc α m (QPSobolev.castLE hle' P₁) := by
      ext k; simp [t5, P₁]
    have hexp : freqNorm α ^ γ₁ * freqNorm α = freqNorm α ^ (1 + γ₁) := by
      rcases eq_or_lt_of_le ha with ha0 | ha_pos
      · rw [← ha0, Real.zero_rpow hγ₁_pos.ne', zero_mul, Real.zero_rpow (by linarith)]
      · rw [add_comm, Real.rpow_add ha_pos, Real.rpow_one]
    rw [ht5_eq]
    refine (QPSobolev.norm_chiTrunc_sub_castLE_le_norm α hle' hn0 hm0 P₁).trans ?_
    rw [show (s - 1) - (s - 1 - γ₁) = γ₁ by ring, Real.mul_rpow ha hμ_nn]
    calc (freqNorm α ^ γ₁ * μ ^ γ₁) * ‖P₁‖
        ≤ (freqNorm α ^ γ₁ * μ ^ γ₁) * (algebraConst N (s - 1) * B * (freqNorm α * B)) :=
          mul_le_mul_of_nonneg_left hP₁_bd
            (mul_nonneg (Real.rpow_nonneg ha _) (Real.rpow_nonneg hμ_nn _))
      _ = algebraConst N (s - 1) * (freqNorm α ^ γ₁ * freqNorm α) * B ^ 2 * μ ^ γ₁ := by ring
      _ = algebraConst N (s - 1) * freqNorm α ^ (1 + γ₁) * B ^ 2 * μ ^ γ₁ := by rw [hexp]
  have hnorm_sum := (norm_add_le _ _).trans (add_le_add
    ((norm_add_le _ _).trans (add_le_add ((norm_add_le _ _).trans
      (add_le_add ((norm_add_le _ _).trans (add_le_add ht1 ht2)) ht3)) ht4)) ht5)
  let A : ℝ := 2 * algebraConst N (s - 1 - γ₁) * freqNorm α * B
  let D : ℝ := (algebraConst N (s - 1 - γ₁) * freqNorm α ^ (1 + γ₁) +
    algebraConst N (s - 1 - γ₁) * freqNorm α ^ (2 + γ₁) +
    algebraConst N (s - 1) * freqNorm α ^ (1 + γ₁)) * B ^ 2
  have hA : 0 ≤ A := by positivity
  have hD : 0 ≤ D := by
    have hr1 : 0 ≤ freqNorm α ^ (1 + γ₁) := Real.rpow_nonneg ha _
    have hr2 : 0 ≤ freqNorm α ^ (2 + γ₁) := Real.rpow_nonneg ha _
    positivity
  have hAD_eq : A + D = nonlinCauchyLikeConst N s γ₁ α B := by
    rw [nonlinCauchyLikeConst_def]
  calc ‖QPSobolev.castLE hle t1 + QPSobolev.castLE hle t2 + QPSobolev.castLE hle t3 +
          QPSobolev.castLE hle t4 + QPSobolev.castLE hle t5‖
      ≤ A * ‖u - v‖ + D * μ ^ γ₁ := hnorm_sum.trans_eq (by dsimp [A, D]; ring)
    _ ≤ (A + D) * ‖u - v‖ + (A + D) * μ ^ γ₁ :=
        add_le_add
          (mul_le_mul_of_nonneg_right (le_add_of_nonneg_right hD) (norm_nonneg _))
          (mul_le_mul_of_nonneg_right (le_add_of_nonneg_left hA) (Real.rpow_nonneg hμ_nn _))
    _ = nonlinCauchyLikeConst N s γ₁ α B * (‖u - v‖ + μ ^ γ₁) := by
        rw [← hAD_eq]; ring

/-- Deterministic constant for the repaired linear Cauchy-like bound
(`\eqref{linearCauchyBound}`) in $H^{s - 2 - \gamma_2}_{qp}$. -/
def linCauchyLikeConst (N : ℕ) (γ₂ : ℝ) (α : Fin N → ℝ) (B : ℝ) : ℝ :=
  max (freqNorm α ^ 2) (freqNorm α ^ (2 + γ₂) * B)

lemma linCauchyLikeConst_def (N : ℕ) (γ₂ : ℝ) (α : Fin N → ℝ) (B : ℝ) :
    linCauchyLikeConst N γ₂ α B = max (freqNorm α ^ 2) (freqNorm α ^ (2 + γ₂) * B) := by rfl

lemma linCauchyLikeConst_nonneg {N : ℕ} {γ₂ : ℝ} {α : Fin N → ℝ} {B : ℝ} :
    0 ≤ linCauchyLikeConst N γ₂ α B :=
  le_trans (sq_nonneg _) (le_max_left _ _)

/-- Repaired deterministic linear Cauchy-like difference bound (`\eqref{linearCauchyBound}`): for
$\gamma_2 \ge 0$, $n, m > 0$, and $\|u\|_{H^s_{qp}} \le B$,
$\|\chi_n H u_{xx} - \chi_m H v_{xx}\|_{H^{s - 2 - \gamma_2}_{qp}} \le
|\alpha|^2 \|u - v\|_{H^s_{qp}} + |\alpha|^{2 + \gamma_2} B \max(1/n, 1/m)^{\gamma_2} \le
C (\|u - v\|_{H^s_{qp}} + \max(1/n, 1/m)^{\gamma_2})$. -/
theorem norm_chiHilbertDeriv2Op_sub_castLE_le {s γ₂ : ℝ} (hγ₂ : 0 ≤ γ₂) (α : Fin N → ℝ)
    {n m B : ℝ} (hn0 : 0 < n) (hm0 : 0 < m) {u v : QPSobolev N s} (hu : ‖u‖ ≤ B) :
    ‖QPSobolev.castLE (by linarith : s - 2 - γ₂ ≤ s)
        (QPSobolev.chiHilbertDeriv2Op α n u - QPSobolev.chiHilbertDeriv2Op α m v)‖ ≤
      linCauchyLikeConst N γ₂ α B * (‖u - v‖ + max (1 / n) (1 / m) ^ γ₂) := by
  have hB : 0 ≤ B := (norm_nonneg u).trans hu
  have ha : 0 ≤ freqNorm α := freqNorm_nonneg α
  have hle : s - 2 - γ₂ ≤ s := by linarith
  have hle' : s - 2 - γ₂ ≤ s - 2 := by linarith
  have hdecomp := chiHilbertDeriv2Op_sub_decomp α n m u v
  have hcast := congrArg (QPSobolev.castLE hle') hdecomp
  have hL_eq : QPSobolev.castLE hle'
      (QPSobolev.castLE (by linarith : s - 2 ≤ s)
        (QPSobolev.chiHilbertDeriv2Op α n u - QPSobolev.chiHilbertDeriv2Op α m v)) =
      QPSobolev.castLE hle
        (QPSobolev.chiHilbertDeriv2Op α n u - QPSobolev.chiHilbertDeriv2Op α m v) := by
    ext k; simp
  rw [hL_eq, map_add] at hcast
  rw [hcast]
  have h1 : ‖QPSobolev.castLE hle' (QPSobolev.castLE (by linarith : s - 2 ≤ s)
        (QPSobolev.chiHilbertDeriv2Op α m (u - v)))‖ ≤ freqNorm α ^ 2 * ‖u - v‖ := by
    have heq : QPSobolev.castLE hle' (QPSobolev.castLE (by linarith : s - 2 ≤ s)
          (QPSobolev.chiHilbertDeriv2Op α m (u - v))) =
        QPSobolev.chiTrunc α m (QPSobolev.castLE hle' (boLinear α (u - v))) := by
      ext k
      have hi2 : (Complex.I * (freqDot α k : ℂ)) ^ 2 = -((freqDot α k : ℂ) ^ 2) := by
        rw [mul_pow, Complex.I_sq]; ring
      rw [QPSobolev.castLE_coeff, QPSobolev.castLE_coeff, QPSobolev.chiTrunc_coeff,
        QPSobolev.castLE_coeff, boLinear_def]
      simp only [QPSobolev.chiHilbertDeriv2Op_coeff, QPSobolev.hilbertTransform_coeff,
        QPSobolev.deriv2Op_coeff, QPSobolev.sub_coeff, hi2]
      split_ifs <;> ring
    have hbo_sub : ‖boLinear α (u - v)‖ ≤ freqNorm α ^ 2 * ‖u - v‖ := by
      rw [boLinear_def]
      exact (QPSobolev.norm_hilbertTransform_le α _).trans (QPSobolev.norm_deriv2Op_le α (u - v))
    rw [heq]
    exact (QPSobolev.norm_chiTrunc_le α m _).trans
      ((QPSobolev.norm_castLE_le hle' _).trans hbo_sub)
  have hμ_nn : 0 ≤ max (1 / n) (1 / m) := le_trans (by positivity) (le_max_left _ _)
  have h2 : ‖QPSobolev.castLE hle'
        (QPSobolev.chiTrunc α n (boLinear α u) - QPSobolev.chiTrunc α m (boLinear α u))‖ ≤
      freqNorm α ^ (2 + γ₂) * B * max (1 / n) (1 / m) ^ γ₂ := by
    have heq : QPSobolev.castLE hle'
          (QPSobolev.chiTrunc α n (boLinear α u) - QPSobolev.chiTrunc α m (boLinear α u)) =
        QPSobolev.chiTrunc α n (QPSobolev.castLE hle' (boLinear α u)) -
          QPSobolev.chiTrunc α m (QPSobolev.castLE hle' (boLinear α u)) := by
      ext k; simp
    rw [heq]
    refine (QPSobolev.norm_chiTrunc_sub_castLE_le_norm α hle' hn0 hm0 (boLinear α u)).trans ?_
    rw [show (s - 2) - (s - 2 - γ₂) = γ₂ by ring, Real.mul_rpow ha hμ_nn]
    have hbo : ‖boLinear α u‖ ≤ freqNorm α ^ 2 * B := by
      rw [boLinear_def]
      exact (QPSobolev.norm_hilbertTransform_le α _).trans
        ((QPSobolev.norm_deriv2Op_le α u).trans (mul_le_mul_of_nonneg_left hu (sq_nonneg _)))
    have hexp : freqNorm α ^ γ₂ * freqNorm α ^ 2 = freqNorm α ^ (2 + γ₂) := by
      rcases eq_or_lt_of_le ha with ha0 | ha_pos
      · have h2g : 2 + γ₂ ≠ 0 := by linarith
        rw [← ha0, zero_pow (by norm_num), mul_zero, Real.zero_rpow h2g]
      · rw [← Real.rpow_two (freqNorm α), ← Real.rpow_add ha_pos]; ring_nf
    calc (freqNorm α ^ γ₂ * max (1 / n) (1 / m) ^ γ₂) * ‖boLinear α u‖
        ≤ (freqNorm α ^ γ₂ * max (1 / n) (1 / m) ^ γ₂) * (freqNorm α ^ 2 * B) :=
          mul_le_mul_of_nonneg_left hbo
            (mul_nonneg (Real.rpow_nonneg ha _) (Real.rpow_nonneg hμ_nn _))
      _ = (freqNorm α ^ γ₂ * freqNorm α ^ 2) * B * max (1 / n) (1 / m) ^ γ₂ := by ring
      _ = freqNorm α ^ (2 + γ₂) * B * max (1 / n) (1 / m) ^ γ₂ := by rw [hexp]
  have h1' : freqNorm α ^ 2 * ‖u - v‖ ≤ linCauchyLikeConst N γ₂ α B * ‖u - v‖ :=
    mul_le_mul_of_nonneg_right (le_max_left _ _) (norm_nonneg _)
  have h2' : freqNorm α ^ (2 + γ₂) * B * max (1 / n) (1 / m) ^ γ₂ ≤
      linCauchyLikeConst N γ₂ α B * max (1 / n) (1 / m) ^ γ₂ :=
    mul_le_mul_of_nonneg_right (le_max_right _ _) (Real.rpow_nonneg hμ_nn _)
  exact (norm_add_le _ _).trans ((add_le_add (h1.trans h1') (h2.trans h2')).trans_eq (by ring))

/-- Compact-uniform nonlinear Cauchy-like bound (Corollary `\label{CauchyLikeBound}`,
`\eqref{nonlinearCauchyBound}`, `L1426–1439`): under the assumptions of Proposition
`\label{HsCauchyEstimate}` on a compact set $\mathcal{K} \subseteq H^s_{qp}$ and $\gamma_1 > 0$
with $s - 1 - \gamma_1 > N / 2$,
$\|\chi_n[(\chi_n u)(\chi_n u_x)] - \chi_m[(\chi_m v)(\chi_m v_x)]\|_{H^{s - 1 - \gamma_1}_{qp}}
\to 0$ uniformly on $[0, T]$ and over $u_0 \in \mathcal{K}$ as $\delta_1, n \to \infty$. -/
theorem uniform_regBONonlinear_sub_cauchyLike {s γ₁ : ℝ} (hN : 2 ≤ N)
    (hs : (N : ℝ) / 2 + 1 < s) (hγ₁_pos : 0 < γ₁) (hγ₁_alg : (N : ℝ) / 2 < s - 1 - γ₁)
    (α : Fin N → ℝ) {K : Set (QPSobolev N s)} (hK : IsCompact K) {T B ε η : ℝ}
    (hT : 0 ≤ T) (hε_low : (2 / 3 : ℝ) * ((s - 2) / s) < ε) (hε_high : ε < (s - 2) / s)
    (hη : 0 < η) :
    ∃ M > (1 : ℝ), ∀ (δ₁ δ₂ n m : ℝ), M ≤ δ₁ → δ₁ ≤ δ₂ → 1 ≤ n → n ≤ m →
      δ₁ ≤ n ^ ((s - 2) / s - ε) → ∀ u₀ ∈ K, ∀ (u v : ℝ → QPSobolev N s),
        IsRegBOSolution (lt_trans (lt_add_one _) hs) α n (QPSobolev.dataReg δ₁ u₀) T u →
        IsRegBOSolution (lt_trans (lt_add_one _) hs) α m (QPSobolev.dataReg δ₂ u₀) T v →
        (∀ t ∈ Icc 0 T, ‖u t‖ ≤ B ∧ ‖v t‖ ≤ B) →
        ∀ t ∈ Icc 0 T,
          ‖QPSobolev.castLE (by linarith : s - 1 - γ₁ ≤ s)
            (regBONonlinear (lt_trans (lt_add_one _) hs) α n (u t) -
              regBONonlinear (lt_trans (lt_add_one _) hs) α m (v t))‖ < η := by
  let B' : ℝ := max B 0
  have hB' : 0 ≤ B' := le_max_right B 0
  let C : ℝ := nonlinCauchyLikeConst N s γ₁ α B' + 1
  have hC0 : 0 ≤ nonlinCauchyLikeConst N s γ₁ α B' := nonlinCauchyLikeConst_nonneg hB'
  have hC : 0 < C := by dsimp [C]; linarith
  obtain ⟨M₀, hM₀_gt1, hM₀⟩ := tendsto_uniform_regBOSolution_isCompact hN hs α hK hT
    hε_low hε_high (div_pos hη (mul_pos zero_lt_two hC))
  have hs_two : 2 < s := by
    have : (2 : ℝ) ≤ N := by exact_mod_cast hN
    linarith
  have hθ : 0 < (s - 2) / s - ε := sub_pos.mpr hε_high
  let θ : ℝ := (s - 2) / s - ε
  let M_n : ℝ := (2 * C / η) ^ (θ / γ₁)
  let M : ℝ := max (M₀ + 1) (M_n + 1)
  refine ⟨M, lt_of_lt_of_le hM₀_gt1 ((by linarith : M₀ ≤ M₀ + 1).trans (le_max_left _ _)), ?_⟩
  intro δ₁ δ₂ n m hMδ₁ hδ hn hnm hscale u₀ hu₀ u v hu hv hbdd t ht
  have hB : 0 ≤ B := (norm_nonneg (u t)).trans (hbdd t ht).1
  have hB'_eq : B' = B := max_eq_left hB
  have hM₀δ₁ : M₀ ≤ δ₁ := ((by linarith : M₀ ≤ M₀ + 1).trans (le_max_left _ _)).trans hMδ₁
  have hδ₁0 : 0 < δ₁ := (zero_lt_one.trans hM₀_gt1).trans_le hM₀δ₁
  have hn0 : 0 < n := lt_of_lt_of_le zero_lt_one hn
  have hm : 1 ≤ m := hn.trans hnm
  have hw_lt : ‖u t - v t‖ < η / (2 * C) :=
    hM₀ δ₁ δ₂ n m hM₀δ₁ hδ hn hnm hscale u₀ hu₀ u v hu hv hbdd t ht
  have hmax_eq : max (1 / n) (1 / m) = 1 / n := max_eq_left (one_div_le_one_div_of_le hn0 hnm)
  have hn_pow : 2 * C / η ≤ n ^ γ₁ := by
    have hMn_le : M_n ≤ δ₁ := ((by linarith : M_n ≤ M_n + 1).trans (le_max_right _ _)).trans hMδ₁
    have hγθ : 0 ≤ γ₁ / θ := div_nonneg hγ₁_pos.le hθ.le
    calc 2 * C / η = ((2 * C / η) ^ (θ / γ₁)) ^ (γ₁ / θ) := by
          rw [← Real.rpow_mul (by positivity),
            show (θ / γ₁) * (γ₁ / θ) = 1 by rw [div_mul_div_cancel₀ hγ₁_pos.ne', div_self hθ.ne'],
            Real.rpow_one]
      _ ≤ δ₁ ^ (γ₁ / θ) := Real.rpow_le_rpow (by positivity) hMn_le hγθ
      _ ≤ (n ^ θ) ^ (γ₁ / θ) := Real.rpow_le_rpow hδ₁0.le hscale hγθ
      _ = n ^ γ₁ := by rw [← Real.rpow_mul hn0.le, mul_div_cancel₀ _ hθ.ne']
  have hmax_pow : max (1 / n) (1 / m) ^ γ₁ ≤ η / (2 * C) := by
    rw [hmax_eq, one_div, Real.inv_rpow hn0.le, ← one_div]
    calc 1 / n ^ γ₁ ≤ 1 / (2 * C / η) := one_div_le_one_div_of_le (by positivity) hn_pow
      _ = η / (2 * C) := by field_simp
  have hdet := norm_regBONonlinear_sub_castLE_le hs hγ₁_pos hγ₁_alg α hn hm
    (hbdd t ht).1 (hbdd t ht).2
  have hC_ge : nonlinCauchyLikeConst N s γ₁ α B ≤ C := by
    dsimp [C]; rw [hB'_eq]; linarith
  have hsum_nn : 0 ≤ ‖u t - v t‖ + max (1 / n) (1 / m) ^ γ₁ :=
    add_nonneg (norm_nonneg _) (Real.rpow_nonneg (le_trans (by positivity) (le_max_left _ _)) _)
  calc ‖QPSobolev.castLE (by linarith : s - 1 - γ₁ ≤ s)
        (regBONonlinear (lt_trans (lt_add_one _) hs) α n (u t) -
          regBONonlinear (lt_trans (lt_add_one _) hs) α m (v t))‖
      ≤ nonlinCauchyLikeConst N s γ₁ α B * (‖u t - v t‖ + max (1 / n) (1 / m) ^ γ₁) := hdet
    _ ≤ C * (‖u t - v t‖ + max (1 / n) (1 / m) ^ γ₁) := mul_le_mul_of_nonneg_right hC_ge hsum_nn
    _ < C * (η / (2 * C) + η / (2 * C)) :=
        mul_lt_mul_of_pos_left (add_lt_add_of_lt_of_le hw_lt hmax_pow) hC
    _ = η := by field_simp [hC.ne']; ring

/-- Compact-uniform repaired linear Cauchy-like bound (Corollary `\label{CauchyLikeBound}`,
repaired `\eqref{linearCauchyBound}` in $H^{s - 2 - \gamma_2}_{qp}$): under the assumptions of
Proposition `\label{HsCauchyEstimate}` on a compact set $\mathcal{K} \subseteq H^s_{qp}$ and
$\gamma_2 > 0$,
$\|\chi_n H u_{xx} - \chi_m H v_{xx}\|_{H^{s - 2 - \gamma_2}_{qp}} \to 0$ uniformly on $[0, T]$
and over $u_0 \in \mathcal{K}$ as $\delta_1, n \to \infty$. -/
theorem uniform_chiHilbertDeriv2Op_sub_cauchyLike {s γ₂ : ℝ} (hN : 2 ≤ N)
    (hs : (N : ℝ) / 2 + 1 < s) (hγ₂_pos : 0 < γ₂) (α : Fin N → ℝ)
    {K : Set (QPSobolev N s)} (hK : IsCompact K) {T B ε η : ℝ} (hT : 0 ≤ T)
    (hε_low : (2 / 3 : ℝ) * ((s - 2) / s) < ε) (hε_high : ε < (s - 2) / s) (hη : 0 < η) :
    ∃ M > (1 : ℝ), ∀ (δ₁ δ₂ n m : ℝ), M ≤ δ₁ → δ₁ ≤ δ₂ → 1 ≤ n → n ≤ m →
      δ₁ ≤ n ^ ((s - 2) / s - ε) → ∀ u₀ ∈ K, ∀ (u v : ℝ → QPSobolev N s),
        IsRegBOSolution (lt_trans (lt_add_one _) hs) α n (QPSobolev.dataReg δ₁ u₀) T u →
        IsRegBOSolution (lt_trans (lt_add_one _) hs) α m (QPSobolev.dataReg δ₂ u₀) T v →
        (∀ t ∈ Icc 0 T, ‖u t‖ ≤ B ∧ ‖v t‖ ≤ B) →
        ∀ t ∈ Icc 0 T,
          ‖QPSobolev.castLE (by linarith : s - 2 - γ₂ ≤ s)
            (QPSobolev.chiHilbertDeriv2Op α n (u t) -
              QPSobolev.chiHilbertDeriv2Op α m (v t))‖ < η := by
  let B' : ℝ := max B 0
  let C : ℝ := linCauchyLikeConst N γ₂ α B' + 1
  have hC0 : 0 ≤ linCauchyLikeConst N γ₂ α B' := linCauchyLikeConst_nonneg
  have hC : 0 < C := by dsimp [C]; linarith
  obtain ⟨M₀, hM₀_gt1, hM₀⟩ := tendsto_uniform_regBOSolution_isCompact hN hs α hK hT
    hε_low hε_high (div_pos hη (mul_pos zero_lt_two hC))
  have hθ : 0 < (s - 2) / s - ε := sub_pos.mpr hε_high
  let θ : ℝ := (s - 2) / s - ε
  let M_n : ℝ := (2 * C / η) ^ (θ / γ₂)
  let M : ℝ := max (M₀ + 1) (M_n + 1)
  refine ⟨M, lt_of_lt_of_le hM₀_gt1 ((by linarith : M₀ ≤ M₀ + 1).trans (le_max_left _ _)), ?_⟩
  intro δ₁ δ₂ n m hMδ₁ hδ hn hnm hscale u₀ hu₀ u v hu hv hbdd t ht
  have hB : 0 ≤ B := (norm_nonneg (u t)).trans (hbdd t ht).1
  have hB'_eq : B' = B := max_eq_left hB
  have hM₀δ₁ : M₀ ≤ δ₁ := ((by linarith : M₀ ≤ M₀ + 1).trans (le_max_left _ _)).trans hMδ₁
  have hδ₁0 : 0 < δ₁ := (zero_lt_one.trans hM₀_gt1).trans_le hM₀δ₁
  have hn0 : 0 < n := lt_of_lt_of_le zero_lt_one hn
  have hm0 : 0 < m := lt_of_lt_of_le hn0 hnm
  have hw_lt : ‖u t - v t‖ < η / (2 * C) :=
    hM₀ δ₁ δ₂ n m hM₀δ₁ hδ hn hnm hscale u₀ hu₀ u v hu hv hbdd t ht
  have hmax_eq : max (1 / n) (1 / m) = 1 / n := max_eq_left (one_div_le_one_div_of_le hn0 hnm)
  have hn_pow : 2 * C / η ≤ n ^ γ₂ := by
    have hMn_le : M_n ≤ δ₁ := ((by linarith : M_n ≤ M_n + 1).trans (le_max_right _ _)).trans hMδ₁
    have hγθ : 0 ≤ γ₂ / θ := div_nonneg hγ₂_pos.le hθ.le
    calc 2 * C / η = ((2 * C / η) ^ (θ / γ₂)) ^ (γ₂ / θ) := by
          rw [← Real.rpow_mul (by positivity),
            show (θ / γ₂) * (γ₂ / θ) = 1 by rw [div_mul_div_cancel₀ hγ₂_pos.ne', div_self hθ.ne'],
            Real.rpow_one]
      _ ≤ δ₁ ^ (γ₂ / θ) := Real.rpow_le_rpow (by positivity) hMn_le hγθ
      _ ≤ (n ^ θ) ^ (γ₂ / θ) := Real.rpow_le_rpow hδ₁0.le hscale hγθ
      _ = n ^ γ₂ := by rw [← Real.rpow_mul hn0.le, mul_div_cancel₀ _ hθ.ne']
  have hmax_pow : max (1 / n) (1 / m) ^ γ₂ ≤ η / (2 * C) := by
    rw [hmax_eq, one_div, Real.inv_rpow hn0.le, ← one_div]
    calc 1 / n ^ γ₂ ≤ 1 / (2 * C / η) := one_div_le_one_div_of_le (by positivity) hn_pow
      _ = η / (2 * C) := by field_simp
  have hdet := norm_chiHilbertDeriv2Op_sub_castLE_le hγ₂_pos.le α hn0 hm0
    (u := u t) (v := v t) (hbdd t ht).1
  have hC_ge : linCauchyLikeConst N γ₂ α B ≤ C := by
    dsimp [C]; rw [hB'_eq]; linarith
  have hsum_nn : 0 ≤ ‖u t - v t‖ + max (1 / n) (1 / m) ^ γ₂ :=
    add_nonneg (norm_nonneg _) (Real.rpow_nonneg (le_trans (by positivity) (le_max_left _ _)) _)
  calc ‖QPSobolev.castLE (by linarith : s - 2 - γ₂ ≤ s)
        (QPSobolev.chiHilbertDeriv2Op α n (u t) - QPSobolev.chiHilbertDeriv2Op α m (v t))‖
      ≤ linCauchyLikeConst N γ₂ α B * (‖u t - v t‖ + max (1 / n) (1 / m) ^ γ₂) := hdet
    _ ≤ C * (‖u t - v t‖ + max (1 / n) (1 / m) ^ γ₂) := mul_le_mul_of_nonneg_right hC_ge hsum_nn
    _ < C * (η / (2 * C) + η / (2 * C)) :=
        mul_lt_mul_of_pos_left (add_lt_add_of_lt_of_le hw_lt hmax_pow) hC
    _ = η := by field_simp [hC.ne']; ring

/-- Direct approximation constant for comparing `regBONonlinear hs α n v` against
`boNonlinear hs α u` in $H^{s - 1 - \gamma_1}_{qp}$ (`\eqref{nonlinearSolBound}`). -/
def nonlinApproxConst (N : ℕ) (s γ₁ : ℝ) (α : Fin N → ℝ) (B : ℝ) : ℝ :=
  2 * algebraConst N (s - 1 - γ₁) * freqNorm α * B +
    (algebraConst N (s - 1 - γ₁) * freqNorm α ^ (2 + γ₁) +
      algebraConst N (s - 1 - γ₁) * freqNorm α ^ (1 + γ₁) +
      algebraConst N (s - 1) * freqNorm α ^ (1 + γ₁)) * B ^ 2

lemma nonlinApproxConst_def (N : ℕ) (s γ₁ : ℝ) (α : Fin N → ℝ) (B : ℝ) :
    nonlinApproxConst N s γ₁ α B =
      2 * algebraConst N (s - 1 - γ₁) * freqNorm α * B +
        (algebraConst N (s - 1 - γ₁) * freqNorm α ^ (2 + γ₁) +
          algebraConst N (s - 1 - γ₁) * freqNorm α ^ (1 + γ₁) +
          algebraConst N (s - 1) * freqNorm α ^ (1 + γ₁)) * B ^ 2 := by rfl

lemma nonlinApproxConst_nonneg {N : ℕ} {s γ₁ : ℝ} {α : Fin N → ℝ} {B : ℝ}
    (hB : 0 ≤ B) : 0 ≤ nonlinApproxConst N s γ₁ α B := by
  rw [nonlinApproxConst_def]
  have ha1 := algebraConst_nonneg N (s - 1 - γ₁)
  have ha2 := algebraConst_nonneg N (s - 1)
  have hf := freqNorm_nonneg α
  have hr1 : 0 ≤ freqNorm α ^ (1 + γ₁) := Real.rpow_nonneg hf _
  have hr2 : 0 ≤ freqNorm α ^ (2 + γ₁) := Real.rpow_nonneg hf _
  positivity

/-- Direct nonlinear approximation bound (`\eqref{nonlinearSolBound}`): for $s > N/2 + 1$,
$\gamma_1 > 0$ with $s - 1 - \gamma_1 > N/2$, $n \ge 1$, and
$\|v\|_{H^s_{qp}}, \|u\|_{H^s_{qp}} \le B$,
$\|\chi_n[(\chi_n v)(\chi_n v_x)] - u u_x\|_{H^{s - 1 - \gamma_1}_{qp}} \le
C (\|v - u\|_{H^s_{qp}} + n^{-\gamma_1})$. -/
theorem norm_regBONonlinear_sub_boNonlinear_le {s γ₁ : ℝ} (hs : (N : ℝ) / 2 + 1 < s)
    (hγ₁_pos : 0 < γ₁) (hγ₁_alg : (N : ℝ) / 2 < s - 1 - γ₁) (α : Fin N → ℝ)
    {n B : ℝ} (hn : 1 ≤ n) {v u : QPSobolev N s} (hv : ‖v‖ ≤ B) (hu : ‖u‖ ≤ B) :
    ‖QPSobolev.castLE (by linarith : s - 1 - γ₁ ≤ s)
          (regBONonlinear (lt_trans (lt_add_one _) hs) α n v) -
        QPSobolev.castLE (by linarith : s - 1 - γ₁ ≤ s - 1) (boNonlinear hs α u)‖ ≤
      nonlinApproxConst N s γ₁ α B * (‖v - u‖ + n ^ (-γ₁)) := by
  have hs_alg : (N : ℝ) / 2 < s := lt_trans (lt_add_one _) hs
  have hs_sub1 : (N : ℝ) / 2 < s - 1 := lt_sub_iff_add_lt.mpr hs
  have hn0 : 0 < n := lt_of_lt_of_le zero_lt_one hn
  have hB : 0 ≤ B := (norm_nonneg u).trans hu
  have ha : 0 ≤ freqNorm α := freqNorm_nonneg α
  have hle : s - 1 - γ₁ ≤ s := by linarith
  have hle' : s - 1 - γ₁ ≤ s - 1 := by linarith
  have hc1 := algebraConst_nonneg N (s - 1 - γ₁)
  have hc2 := algebraConst_nonneg N (s - 1)
  have hsplit : QPSobolev.castLE hle (regBONonlinear hs_alg α n v) -
        QPSobolev.castLE hle' (boNonlinear hs α u) =
      QPSobolev.castLE hle (regBONonlinear hs_alg α n v - regBONonlinear hs_alg α n u) +
        (QPSobolev.castLE hle (regBONonlinear hs_alg α n u) -
          QPSobolev.castLE hle' (boNonlinear hs α u)) := by
    rw [map_sub]; abel
  have hvu : ‖QPSobolev.castLE hle (regBONonlinear hs_alg α n v - regBONonlinear hs_alg α n u)‖ ≤
      2 * algebraConst N (s - 1 - γ₁) * freqNorm α * B * ‖v - u‖ := by
    have hdecomp := regBONonlinear_sub_decomp hs_alg α n n v u
    have heq : QPSobolev.castLE hle (regBONonlinear hs_alg α n v - regBONonlinear hs_alg α n u) =
        QPSobolev.chiTrunc α n (QPSobolev.algebraMul hγ₁_alg
          (QPSobolev.castLE hle (QPSobolev.chiTrunc α n u))
          (QPSobolev.castLE hle (QPSobolev.chiDerivOp α n (v - u)))) +
        QPSobolev.chiTrunc α n (QPSobolev.algebraMul hγ₁_alg
          (QPSobolev.castLE hle (QPSobolev.chiTrunc α n (v - u)))
          (QPSobolev.castLE hle (QPSobolev.chiDerivOp α n v))) := by
      rw [hdecomp]
      ext k
      simp only [QPSobolev.castLE_coeff, QPSobolev.add_coeff, QPSobolev.sub_coeff,
        QPSobolev.chiTrunc_coeff, QPSobolev.algebraMul_coeff, QPSobolev.chiDerivOp_coeff, sub_self]
      split_ifs <;> simp
    have hdv : ‖QPSobolev.castLE hle (QPSobolev.chiDerivOp α n (v - u))‖ ≤
        freqNorm α * ‖v - u‖ := by
      rw [castLE_chiDerivOp_eq_chiTrunc hle']
      exact (QPSobolev.norm_chiTrunc_le α n _).trans
        ((QPSobolev.norm_castLE_le hle' _).trans (QPSobolev.norm_derivOp_le α (v - u)))
    have hdv' : ‖QPSobolev.castLE hle (QPSobolev.chiDerivOp α n v)‖ ≤ freqNorm α * B := by
      rw [castLE_chiDerivOp_eq_chiTrunc hle']
      exact (QPSobolev.norm_chiTrunc_le α n _).trans
        ((QPSobolev.norm_castLE_le hle' _).trans
          ((QPSobolev.norm_derivOp_le α v).trans (mul_le_mul_of_nonneg_left hv ha)))
    have ht1 : ‖QPSobolev.chiTrunc α n (QPSobolev.algebraMul hγ₁_alg
          (QPSobolev.castLE hle (QPSobolev.chiTrunc α n u))
          (QPSobolev.castLE hle (QPSobolev.chiDerivOp α n (v - u))))‖ ≤
        algebraConst N (s - 1 - γ₁) * freqNorm α * B * ‖v - u‖ := by
      refine (QPSobolev.norm_chiTrunc_le α n _).trans
        ((QPSobolev.norm_algebraMul_le hγ₁_alg _ _).trans ?_)
      have hu' : ‖QPSobolev.castLE hle (QPSobolev.chiTrunc α n u)‖ ≤ B :=
        (QPSobolev.norm_castLE_le hle _).trans ((QPSobolev.norm_chiTrunc_le α n u).trans hu)
      calc algebraConst N (s - 1 - γ₁) * ‖QPSobolev.castLE hle (QPSobolev.chiTrunc α n u)‖ *
            ‖QPSobolev.castLE hle (QPSobolev.chiDerivOp α n (v - u))‖
          ≤ algebraConst N (s - 1 - γ₁) * B * (freqNorm α * ‖v - u‖) :=
            mul_le_mul (mul_le_mul_of_nonneg_left hu' hc1) hdv (norm_nonneg _)
              (mul_nonneg hc1 hB)
        _ = algebraConst N (s - 1 - γ₁) * freqNorm α * B * ‖v - u‖ := by ring
    have ht2 : ‖QPSobolev.chiTrunc α n (QPSobolev.algebraMul hγ₁_alg
          (QPSobolev.castLE hle (QPSobolev.chiTrunc α n (v - u)))
          (QPSobolev.castLE hle (QPSobolev.chiDerivOp α n v)))‖ ≤
        algebraConst N (s - 1 - γ₁) * freqNorm α * B * ‖v - u‖ := by
      refine (QPSobolev.norm_chiTrunc_le α n _).trans
        ((QPSobolev.norm_algebraMul_le hγ₁_alg _ _).trans ?_)
      have hw' : ‖QPSobolev.castLE hle (QPSobolev.chiTrunc α n (v - u))‖ ≤ ‖v - u‖ :=
        (QPSobolev.norm_castLE_le hle _).trans (QPSobolev.norm_chiTrunc_le α n (v - u))
      calc algebraConst N (s - 1 - γ₁) *
            ‖QPSobolev.castLE hle (QPSobolev.chiTrunc α n (v - u))‖ *
            ‖QPSobolev.castLE hle (QPSobolev.chiDerivOp α n v)‖
          ≤ algebraConst N (s - 1 - γ₁) * ‖v - u‖ * (freqNorm α * B) :=
            mul_le_mul (mul_le_mul_of_nonneg_left hw' hc1) hdv' (norm_nonneg _)
              (mul_nonneg hc1 (norm_nonneg _))
        _ = algebraConst N (s - 1 - γ₁) * freqNorm α * B * ‖v - u‖ := by ring
    rw [heq]
    exact (norm_add_le _ _).trans ((add_le_add ht1 ht2).trans_eq (by ring))
  have htail : ‖QPSobolev.castLE hle (regBONonlinear hs_alg α n u) -
        QPSobolev.castLE hle' (boNonlinear hs α u)‖ ≤
      (algebraConst N (s - 1 - γ₁) * freqNorm α ^ (2 + γ₁) +
        algebraConst N (s - 1 - γ₁) * freqNorm α ^ (1 + γ₁) +
        algebraConst N (s - 1) * freqNorm α ^ (1 + γ₁)) * B ^ 2 * n ^ (-γ₁) := by
    let un := QPSobolev.chiTrunc α n (QPSobolev.castLE hle u)
    let dun := QPSobolev.chiTrunc α n (QPSobolev.castLE hle' (QPSobolev.derivOp α u))
    let u0 := QPSobolev.castLE hle u
    let du0 := QPSobolev.castLE hle' (QPSobolev.derivOp α u)
    let P := boNonlinear hs α u
    have hP_def : P = QPSobolev.algebraMul hs_sub1
        (QPSobolev.castLE (sub_le_self s zero_le_one) u) (QPSobolev.derivOp α u) :=
      boNonlinear_def hs α u
    have hP_bd : ‖P‖ ≤ algebraConst N (s - 1) * freqNorm α * B ^ 2 := by
      rw [hP_def]
      refine (QPSobolev.norm_algebraMul_le hs_sub1 _ _).trans ?_
      calc algebraConst N (s - 1) * ‖QPSobolev.castLE (sub_le_self s zero_le_one) u‖ *
            ‖QPSobolev.derivOp α u‖
          ≤ algebraConst N (s - 1) * B * (freqNorm α * B) :=
            mul_le_mul (mul_le_mul_of_nonneg_left
              ((QPSobolev.norm_castLE_le _ u).trans hu) hc2)
              ((QPSobolev.norm_derivOp_le α u).trans (mul_le_mul_of_nonneg_left hu ha))
              (norm_nonneg _) (mul_nonneg hc2 hB)
        _ = algebraConst N (s - 1) * freqNorm α * B ^ 2 := by ring
    have heq_main : QPSobolev.castLE hle (regBONonlinear hs_alg α n u) - QPSobolev.castLE hle' P =
        QPSobolev.chiTrunc α n (QPSobolev.algebraMul hγ₁_alg (un - u0) dun) +
        QPSobolev.chiTrunc α n (QPSobolev.algebraMul hγ₁_alg u0 (dun - du0)) +
        (QPSobolev.chiTrunc α n (QPSobolev.castLE hle' P) - QPSobolev.castLE hle' P) := by
      have h1 : QPSobolev.castLE hle (regBONonlinear hs_alg α n u) =
          QPSobolev.chiTrunc α n (QPSobolev.algebraMul hγ₁_alg un dun) := by
        ext k
        rw [QPSobolev.castLE_coeff, regBONonlinear_def, QPSobolev.chiTrunc_coeff,
          QPSobolev.chiTrunc_coeff]
        simp [un, dun]
      have h2 : QPSobolev.castLE hle' P = QPSobolev.algebraMul hγ₁_alg u0 du0 := by
        ext k; rw [QPSobolev.castLE_coeff, hP_def]; simp [u0, du0]
      rw [h1, h2, QPSobolev.sub_algebraMul, QPSobolev.algebraMul_sub, map_sub, map_sub]
      abel
    have hn_inv_le_one : 1 / n ≤ 1 := (div_le_one hn0).mpr hn
    have hn_neg_eq : (1 / n) ^ γ₁ = n ^ (-γ₁) := by
      rw [one_div, Real.inv_rpow hn0.le, ← Real.rpow_neg hn0.le]
    have hexp1 : freqNorm α ^ (1 + γ₁) * freqNorm α = freqNorm α ^ (2 + γ₁) := by
      rcases eq_or_lt_of_le ha with ha0 | ha_pos
      · rw [← ha0, Real.zero_rpow (by linarith), zero_mul, Real.zero_rpow (by linarith)]
      · calc freqNorm α ^ (1 + γ₁) * freqNorm α
            = freqNorm α ^ (1 + γ₁) * freqNorm α ^ (1 : ℝ) := by rw [Real.rpow_one]
          _ = freqNorm α ^ ((1 + γ₁) + 1) := (Real.rpow_add ha_pos _ _).symm
          _ = freqNorm α ^ (2 + γ₁) := by congr 1; ring
    have hexp2 : freqNorm α ^ γ₁ * freqNorm α = freqNorm α ^ (1 + γ₁) := by
      rcases eq_or_lt_of_le ha with ha0 | ha_pos
      · rw [← ha0, Real.zero_rpow hγ₁_pos.ne', zero_mul, Real.zero_rpow (by linarith)]
      · rw [add_comm, Real.rpow_add ha_pos, Real.rpow_one]
    have ha1 : ‖QPSobolev.chiTrunc α n (QPSobolev.algebraMul hγ₁_alg (un - u0) dun)‖ ≤
        algebraConst N (s - 1 - γ₁) * freqNorm α ^ (2 + γ₁) * B ^ 2 * n ^ (-γ₁) := by
      have hsub : ‖un - u0‖ ≤ freqNorm α ^ (1 + γ₁) * n ^ (-γ₁) * B := by
        dsimp only [un, u0]
        refine (norm_chiTrunc_castLE_sub_le α hle hn0 u).trans ?_
        rw [show s - (s - 1 - γ₁) = 1 + γ₁ by ring, div_eq_mul_inv,
          Real.mul_rpow ha (inv_nonneg.mpr hn0.le), ← one_div]
        have hle_pow : (1 / n) ^ (1 + γ₁) ≤ n ^ (-γ₁) := by
          rw [← hn_neg_eq]
          exact Real.rpow_le_rpow_of_exponent_ge (one_div_pos.mpr hn0) hn_inv_le_one
            (by linarith)
        exact mul_le_mul (mul_le_mul_of_nonneg_left hle_pow (Real.rpow_nonneg ha _)) hu
          (norm_nonneg _) (mul_nonneg (Real.rpow_nonneg ha _) (Real.rpow_nonneg hn0.le _))
      have hdun : ‖dun‖ ≤ freqNorm α * B :=
        (QPSobolev.norm_chiTrunc_le α n _).trans
          ((QPSobolev.norm_castLE_le hle' _).trans
            ((QPSobolev.norm_derivOp_le α u).trans (mul_le_mul_of_nonneg_left hu ha)))
      refine (QPSobolev.norm_chiTrunc_le α n _).trans
        ((QPSobolev.norm_algebraMul_le hγ₁_alg _ _).trans ?_)
      calc algebraConst N (s - 1 - γ₁) * ‖un - u0‖ * ‖dun‖
          ≤ algebraConst N (s - 1 - γ₁) * (freqNorm α ^ (1 + γ₁) * n ^ (-γ₁) * B) *
              (freqNorm α * B) :=
            mul_le_mul (mul_le_mul_of_nonneg_left hsub hc1) hdun (norm_nonneg _)
              (mul_nonneg hc1 (mul_nonneg (mul_nonneg (Real.rpow_nonneg ha _)
                (Real.rpow_nonneg hn0.le _)) hB))
        _ = algebraConst N (s - 1 - γ₁) * (freqNorm α ^ (1 + γ₁) * freqNorm α) *
              B ^ 2 * n ^ (-γ₁) := by ring
        _ = algebraConst N (s - 1 - γ₁) * freqNorm α ^ (2 + γ₁) * B ^ 2 * n ^ (-γ₁) := by
            rw [hexp1]
    have ha2 : ‖QPSobolev.chiTrunc α n (QPSobolev.algebraMul hγ₁_alg u0 (dun - du0))‖ ≤
        algebraConst N (s - 1 - γ₁) * freqNorm α ^ (1 + γ₁) * B ^ 2 * n ^ (-γ₁) := by
      have hsub : ‖dun - du0‖ ≤ freqNorm α ^ γ₁ * n ^ (-γ₁) * (freqNorm α * B) := by
        refine (norm_chiTrunc_castLE_sub_le α hle' hn0 (QPSobolev.derivOp α u)).trans ?_
        rw [show (s - 1) - (s - 1 - γ₁) = γ₁ by ring, div_eq_mul_inv,
          Real.mul_rpow ha (inv_nonneg.mpr hn0.le), ← one_div, hn_neg_eq]
        exact mul_le_mul_of_nonneg_left
          ((QPSobolev.norm_derivOp_le α u).trans (mul_le_mul_of_nonneg_left hu ha))
          (mul_nonneg (Real.rpow_nonneg ha _) (Real.rpow_nonneg hn0.le _))
      have hu0_bd : ‖u0‖ ≤ B := (QPSobolev.norm_castLE_le hle u).trans hu
      refine (QPSobolev.norm_chiTrunc_le α n _).trans
        ((QPSobolev.norm_algebraMul_le hγ₁_alg _ _).trans ?_)
      calc algebraConst N (s - 1 - γ₁) * ‖u0‖ * ‖dun - du0‖
          ≤ algebraConst N (s - 1 - γ₁) * B *
              (freqNorm α ^ γ₁ * n ^ (-γ₁) * (freqNorm α * B)) :=
            mul_le_mul (mul_le_mul_of_nonneg_left hu0_bd hc1) hsub (norm_nonneg _)
              (mul_nonneg hc1 hB)
        _ = algebraConst N (s - 1 - γ₁) * (freqNorm α ^ γ₁ * freqNorm α) * B ^ 2 * n ^ (-γ₁) := by
            ring
        _ = algebraConst N (s - 1 - γ₁) * freqNorm α ^ (1 + γ₁) * B ^ 2 * n ^ (-γ₁) := by
            rw [hexp2]
    have ha3 : ‖QPSobolev.chiTrunc α n (QPSobolev.castLE hle' P) - QPSobolev.castLE hle' P‖ ≤
        algebraConst N (s - 1) * freqNorm α ^ (1 + γ₁) * B ^ 2 * n ^ (-γ₁) := by
      refine (norm_chiTrunc_castLE_sub_le α hle' hn0 P).trans ?_
      rw [show (s - 1) - (s - 1 - γ₁) = γ₁ by ring, div_eq_mul_inv,
        Real.mul_rpow ha (inv_nonneg.mpr hn0.le), ← one_div, hn_neg_eq]
      calc freqNorm α ^ γ₁ * n ^ (-γ₁) * ‖P‖
          ≤ freqNorm α ^ γ₁ * n ^ (-γ₁) * (algebraConst N (s - 1) * freqNorm α * B ^ 2) :=
            mul_le_mul_of_nonneg_left hP_bd
              (mul_nonneg (Real.rpow_nonneg ha _) (Real.rpow_nonneg hn0.le _))
        _ = algebraConst N (s - 1) * (freqNorm α ^ γ₁ * freqNorm α) * B ^ 2 * n ^ (-γ₁) := by
            ring
        _ = algebraConst N (s - 1) * freqNorm α ^ (1 + γ₁) * B ^ 2 * n ^ (-γ₁) := by rw [hexp2]
    rw [heq_main]
    exact (norm_add_le _ _).trans
      ((add_le_add ((norm_add_le _ _).trans (add_le_add ha1 ha2)) ha3).trans_eq (by ring))
  let A : ℝ := 2 * algebraConst N (s - 1 - γ₁) * freqNorm α * B
  let D : ℝ := (algebraConst N (s - 1 - γ₁) * freqNorm α ^ (2 + γ₁) +
    algebraConst N (s - 1 - γ₁) * freqNorm α ^ (1 + γ₁) +
    algebraConst N (s - 1) * freqNorm α ^ (1 + γ₁)) * B ^ 2
  have hA : 0 ≤ A := by positivity
  have hD : 0 ≤ D := by
    have hr1 : 0 ≤ freqNorm α ^ (1 + γ₁) := Real.rpow_nonneg ha _
    have hr2 : 0 ≤ freqNorm α ^ (2 + γ₁) := Real.rpow_nonneg ha _
    positivity
  have hAD_eq : A + D = nonlinApproxConst N s γ₁ α B := by
    rw [nonlinApproxConst_def]
  rw [hsplit]
  calc ‖QPSobolev.castLE hle (regBONonlinear hs_alg α n v - regBONonlinear hs_alg α n u) +
          (QPSobolev.castLE hle (regBONonlinear hs_alg α n u) -
            QPSobolev.castLE hle' (boNonlinear hs α u))‖
      ≤ ‖QPSobolev.castLE hle (regBONonlinear hs_alg α n v - regBONonlinear hs_alg α n u)‖ +
          ‖QPSobolev.castLE hle (regBONonlinear hs_alg α n u) -
            QPSobolev.castLE hle' (boNonlinear hs α u)‖ := norm_add_le _ _
    _ ≤ A * ‖v - u‖ + D * n ^ (-γ₁) := add_le_add hvu htail
    _ ≤ (A + D) * ‖v - u‖ + (A + D) * n ^ (-γ₁) :=
        add_le_add
          (mul_le_mul_of_nonneg_right (le_add_of_nonneg_right hD) (norm_nonneg _))
          (mul_le_mul_of_nonneg_right (le_add_of_nonneg_left hA) (Real.rpow_nonneg hn0.le _))
    _ = nonlinApproxConst N s γ₁ α B * (‖v - u‖ + n ^ (-γ₁)) := by
        rw [← hAD_eq]; ring

/-- Repaired direct linear approximation bound (`\eqref{linearSolBound}`): for $\gamma_2 \ge 0$,
$n > 0$, and $\|u\|_{H^s_{qp}} \le B$,
$\|\chi_n H v_{xx} - H u_{xx}\|_{H^{s - 2 - \gamma_2}_{qp}} \le
C (\|v - u\|_{H^s_{qp}} + n^{-\gamma_2})$. -/
theorem norm_chiHilbertDeriv2Op_sub_boLinear_le {s γ₂ : ℝ} (hγ₂ : 0 ≤ γ₂) (α : Fin N → ℝ)
    {n B : ℝ} (hn0 : 0 < n) {v u : QPSobolev N s} (hu : ‖u‖ ≤ B) :
    ‖QPSobolev.castLE (by linarith : s - 2 - γ₂ ≤ s) (QPSobolev.chiHilbertDeriv2Op α n v) -
        QPSobolev.castLE (by linarith : s - 2 - γ₂ ≤ s - 2) (boLinear α u)‖ ≤
      linCauchyLikeConst N γ₂ α B * (‖v - u‖ + n ^ (-γ₂)) := by
  have hB : 0 ≤ B := (norm_nonneg u).trans hu
  have ha : 0 ≤ freqNorm α := freqNorm_nonneg α
  have hle : s - 2 - γ₂ ≤ s := by linarith
  have hle' : s - 2 - γ₂ ≤ s - 2 := by linarith
  have hsplit : QPSobolev.castLE hle (QPSobolev.chiHilbertDeriv2Op α n v) -
        QPSobolev.castLE hle' (boLinear α u) =
      QPSobolev.chiTrunc α n (QPSobolev.castLE hle' (boLinear α (v - u))) +
        (QPSobolev.chiTrunc α n (QPSobolev.castLE hle' (boLinear α u)) -
          QPSobolev.castLE hle' (boLinear α u)) := by
    ext k
    have hi2 : (Complex.I * (freqDot α k : ℂ)) ^ 2 = -((freqDot α k : ℂ) ^ 2) := by
      rw [mul_pow, Complex.I_sq]; ring
    rw [QPSobolev.sub_coeff, QPSobolev.add_coeff, QPSobolev.castLE_coeff, QPSobolev.chiTrunc_coeff,
      QPSobolev.sub_coeff, QPSobolev.chiTrunc_coeff, QPSobolev.castLE_coeff,
      QPSobolev.castLE_coeff]
    simp only [boLinear_def, QPSobolev.chiHilbertDeriv2Op_coeff, QPSobolev.hilbertTransform_coeff,
      QPSobolev.deriv2Op_coeff, QPSobolev.sub_coeff, hi2]
    split_ifs <;> ring
  have h1 : ‖QPSobolev.chiTrunc α n (QPSobolev.castLE hle' (boLinear α (v - u)))‖ ≤
      freqNorm α ^ 2 * ‖v - u‖ := by
    have hbo_sub : ‖boLinear α (v - u)‖ ≤ freqNorm α ^ 2 * ‖v - u‖ := by
      rw [boLinear_def]
      exact (QPSobolev.norm_hilbertTransform_le α _).trans (QPSobolev.norm_deriv2Op_le α (v - u))
    exact (QPSobolev.norm_chiTrunc_le α n _).trans ((QPSobolev.norm_castLE_le hle' _).trans hbo_sub)
  have h2 : ‖QPSobolev.chiTrunc α n (QPSobolev.castLE hle' (boLinear α u)) -
        QPSobolev.castLE hle' (boLinear α u)‖ ≤
      freqNorm α ^ (2 + γ₂) * B * n ^ (-γ₂) := by
    refine (norm_chiTrunc_castLE_sub_le α hle' hn0 (boLinear α u)).trans ?_
    rw [show (s - 2) - (s - 2 - γ₂) = γ₂ by ring, div_eq_mul_inv,
      Real.mul_rpow ha (inv_nonneg.mpr hn0.le), Real.inv_rpow hn0.le, ← Real.rpow_neg hn0.le]
    have hbo : ‖boLinear α u‖ ≤ freqNorm α ^ 2 * B := by
      rw [boLinear_def]
      exact (QPSobolev.norm_hilbertTransform_le α _).trans
        ((QPSobolev.norm_deriv2Op_le α u).trans (mul_le_mul_of_nonneg_left hu (sq_nonneg _)))
    have hexp : freqNorm α ^ γ₂ * freqNorm α ^ 2 = freqNorm α ^ (2 + γ₂) := by
      rcases eq_or_lt_of_le ha with ha0 | ha_pos
      · have h2g : 2 + γ₂ ≠ 0 := by linarith
        rw [← ha0, zero_pow (by norm_num), mul_zero, Real.zero_rpow h2g]
      · rw [← Real.rpow_two (freqNorm α), ← Real.rpow_add ha_pos]; ring_nf
    calc freqNorm α ^ γ₂ * n ^ (-γ₂) * ‖boLinear α u‖
        ≤ freqNorm α ^ γ₂ * n ^ (-γ₂) * (freqNorm α ^ 2 * B) :=
          mul_le_mul_of_nonneg_left hbo
            (mul_nonneg (Real.rpow_nonneg ha _) (Real.rpow_nonneg hn0.le _))
      _ = (freqNorm α ^ γ₂ * freqNorm α ^ 2) * B * n ^ (-γ₂) := by ring
      _ = freqNorm α ^ (2 + γ₂) * B * n ^ (-γ₂) := by rw [hexp]
  have h1' : freqNorm α ^ 2 * ‖v - u‖ ≤ linCauchyLikeConst N γ₂ α B * ‖v - u‖ :=
    mul_le_mul_of_nonneg_right (le_max_left _ _) (norm_nonneg _)
  have h2' : freqNorm α ^ (2 + γ₂) * B * n ^ (-γ₂) ≤
      linCauchyLikeConst N γ₂ α B * n ^ (-γ₂) :=
    mul_le_mul_of_nonneg_right (le_max_right _ _) (Real.rpow_nonneg hn0.le _)
  rw [hsplit]
  exact (norm_add_le _ _).trans ((add_le_add (h1.trans h1') (h2.trans h2')).trans_eq (by ring))

end CauchyLikeBoundSection

/-! ### Explicit Refutation of Printed `\eqref{linearCauchyBound}` and `\eqref{linearSolBound}` -/

section LinearCauchyBoundCounterexample

private def axisInvFourthCoeff (k : Fin 2 → ℤ) : ℂ :=
  if k 1 = 0 ∧ k 0 ≠ 0 then ((((|k 0| : ℤ) : ℝ) ^ (-4 : ℝ) : ℝ) : ℂ) else 0

private lemma axisInvFourthCoeff_herm (k : Fin 2 → ℤ) :
    axisInvFourthCoeff (-k) = star (axisInvFourthCoeff k) := by
  simp only [axisInvFourthCoeff, Pi.neg_apply, neg_eq_zero, neg_ne_zero, abs_neg]
  split_ifs <;> simp

private lemma summable_int_inv_sq :
    Summable (fun j : ℤ ↦ if j = 0 then (0 : ℝ) else (j.natAbs : ℝ) ^ (-2 : ℝ)) := by
  have hnat : Summable (fun n : ℕ ↦ if n = 0 then (0 : ℝ) else (n : ℝ) ^ (-2 : ℝ)) := by
    have h0 := Real.summable_nat_rpow_inv.mpr (by norm_num : (1 : ℝ) < 2)
    refine Summable.of_nonneg_of_le (fun _ ↦ by split_ifs <;> positivity) (fun n ↦ ?_) h0
    split_ifs
    · positivity
    · rw [Real.rpow_neg (Nat.cast_nonneg n), Real.rpow_two, inv_eq_one_div, one_div]
  rw [summable_int_iff_summable_nat_and_neg]
  refine ⟨?_, ?_⟩ <;> refine hnat.congr fun n ↦ by simp

private lemma summable_axisInvFourth :
    Summable (fun k : Fin 2 → ℤ ↦
      jpBracket k ^ (2 * (3 : ℝ)) * ‖axisInvFourthCoeff k‖ ^ 2) := by
  let φ : (Fin 2 → ℤ) ≃ ℤ × ℤ :=
    ⟨fun k ↦ (k 0, k 1), fun p ↦ ![p.1, p.2],
      fun k ↦ by ext i; fin_cases i <;> rfl, fun p ↦ by ext <;> rfl⟩
  let G : ℤ × ℤ → ℝ := fun p ↦ if p.2 = 0 ∧ p.1 ≠ 0 then 8 * (p.1.natAbs : ℝ) ^ (-2 : ℝ) else 0
  have hG_inner : ∀ j : ℤ, Summable (fun m : ℤ ↦ G (j, m)) := fun j ↦
    summable_of_ne_finset_zero (s := {0}) fun m hm ↦ by
      simp only [Finset.mem_singleton] at hm
      simp [G, hm]
  have hG_outer : Summable (fun j : ℤ ↦ ∑' m : ℤ, G (j, m)) := by
    refine (summable_int_inv_sq.mul_left 8).congr fun j ↦ ?_
    have hts : (∑' m : ℤ, G (j, m)) = G (j, 0) :=
      tsum_eq_single 0 fun m hm ↦ by simp [G, hm]
    rw [hts]
    by_cases hj : j = 0 <;> simp [G, hj]
  have hG_prod : Summable G :=
    (summable_prod_of_nonneg fun p ↦ by dsimp [G]; split_ifs <;> positivity).mpr
      ⟨hG_inner, hG_outer⟩
  have hG_fin : Summable (fun k : Fin 2 → ℤ ↦ G (φ k)) := φ.summable_iff.mpr hG_prod
  refine Summable.of_nonneg_of_le
    (fun k ↦ mul_nonneg (jpBracket_rpow_pos k _).le (sq_nonneg _)) (fun k ↦ ?_) hG_fin
  have hG_simp : G (φ k) = if k 1 = 0 ∧ k 0 ≠ 0 then 8 * ((k 0).natAbs : ℝ) ^ (-2 : ℝ) else 0 :=
    rfl
  rw [hG_simp, axisInvFourthCoeff]
  by_cases hk : k 1 = 0 ∧ k 0 ≠ 0
  · rw [ite_eq_left hk, ite_eq_left hk]
    have hnat : (1 : ℝ) ≤ (k 0).natAbs := by
      have : 1 ≤ (k 0).natAbs := Nat.pos_of_ne_zero (Int.natAbs_ne_zero.mpr hk.2)
      exact_mod_cast this
    have hlat : latticeNormSq k = (k 0 : ℝ) ^ 2 := by
      rw [latticeNormSq_def, Fin.sum_univ_two, hk.1]; simp
    have hsq_eq : ((|k 0| : ℤ) : ℝ) = (k 0).natAbs := by
      rw [Int.abs_eq_natAbs, Int.cast_natCast]
    have hjp : jpBracket k ^ (2 * (3 : ℝ)) ≤ 8 * (k 0).natAbs ^ 6 := by
      have h1 : jpBracket k ^ (2 * (3 : ℝ)) = (1 + (k 0 : ℝ) ^ 2) ^ 3 := by
        rw [jpBracket_rpow_two_mul, ← Real.rpow_two,
          ← Real.rpow_mul (jpBracket_pos k).le, mul_comm (3 : ℝ) 2,
          Real.rpow_mul (jpBracket_pos k).le, Real.rpow_two, jpBracket_sq, hlat]
        norm_cast
      have hk0_sq : (k 0 : ℝ) ^ 2 = ((k 0).natAbs : ℝ) ^ 2 := by
        rw [← sq_abs (k 0 : ℝ), ← Int.cast_abs, hsq_eq]
      have h2 : (1 + (k 0 : ℝ) ^ 2) ^ 3 ≤ (2 * ((k 0).natAbs : ℝ) ^ 2) ^ 3 := by
        refine pow_le_pow_left₀ (by positivity) ?_ 3
        rw [hk0_sq]
        have : (1 : ℝ) ≤ ((k 0).natAbs : ℝ) ^ 2 := one_le_pow₀ hnat
        linarith
      rw [h1]; exact h2.trans_eq (by ring)
    have hc_norm : ‖((((|k 0| : ℤ) : ℝ) ^ (-4 : ℝ) : ℝ) : ℂ)‖ ^ 2 = (k 0).natAbs ^ (-8 : ℝ) := by
      rw [Complex.norm_real, Real.norm_of_nonneg (by positivity), hsq_eq, ← Real.rpow_two,
        ← Real.rpow_mul (Nat.cast_nonneg _)]
      norm_num
    rw [hc_norm]
    calc jpBracket k ^ (2 * (3 : ℝ)) * ((k 0).natAbs : ℝ) ^ (-8 : ℝ)
        ≤ (8 * ((k 0).natAbs : ℝ) ^ 6) * ((k 0).natAbs : ℝ) ^ (-8 : ℝ) :=
          mul_le_mul_of_nonneg_right hjp (Real.rpow_nonneg (Nat.cast_nonneg _) _)
      _ = 8 * (((k 0).natAbs : ℝ) ^ ((6 : ℕ) : ℝ) * ((k 0).natAbs : ℝ) ^ (-8 : ℝ)) := by
          rw [Real.rpow_natCast]; ring
      _ = 8 * ((k 0).natAbs : ℝ) ^ (-2 : ℝ) := by
          rw [← Real.rpow_add (by linarith)]; congr 2; norm_num
  · rw [ite_eq_right hk, ite_eq_right hk, norm_zero, zero_pow (by norm_num), mul_zero]

/-- Explicit initial datum $u_0 \in H^3_{qp}$ ($N = 2$) with Fourier coefficients
$\hat{u}_0(\pm(j, 0)) = j^{-4}$ for $j \ge 1$ and $0$ elsewhere, used to refute the printed
$H^{s - 2\gamma_2}_{qp}$ norm in `\eqref{linearCauchyBound}` and `\eqref{linearSolBound}`. -/
def axisInvFourthDatum : QPSobolev 2 3 where
  coeff := axisInvFourthCoeff
  hermitian := axisInvFourthCoeff_herm
  summable_sq := summable_axisInvFourth

@[simp] lemma axisInvFourthDatum_coeff (k : Fin 2 → ℤ) :
    axisInvFourthDatum.coeff k =
      if k 1 = 0 ∧ k 0 ≠ 0 then ((((|k 0| : ℤ) : ℝ) ^ (-4 : ℝ) : ℝ) : ℂ) else 0 := by rfl

private lemma latticeNorm_axis_nat (j : ℕ) : latticeNorm (![(j : ℤ), 0] : Fin 2 → ℤ) = j := by
  rw [latticeNorm_def, latticeNormSq_def, Fin.sum_univ_two]
  simp [Real.sqrt_sq (Nat.cast_nonneg j)]

private lemma abs_freqDot_sqrtTwo_axis_nat (j : ℕ) :
    |freqDot sqrtTwoFreq (![(j : ℤ), 0] : Fin 2 → ℤ)| = j := by
  rw [freqDot_def, sqrtTwoFreq_def, Fin.sum_univ_two]
  simp [abs_of_nonneg (Nat.cast_nonneg j : (0 : ℝ) ≤ j)]

private lemma defaultEps_three_eq : (3 - 2) / (3 : ℝ) - defaultEps 3 = 1 / 18 := by
  rw [defaultEps_def]; norm_num

private lemma nRegParam_three_eq (δ : ℝ) : nRegParam 3 (defaultEps 3) δ = δ ^ (18 : ℝ) := by
  rw [nRegParam_def, defaultEps_three_eq]; norm_num

private lemma axis_inj : Function.Injective (fun j : ℕ ↦ (![(j : ℤ), 0] : Fin 2 → ℤ)) := by
  intro a b hab
  have h0 := congrFun hab 0
  simp only [Matrix.cons_val_zero] at h0
  exact Int.ofNat.inj h0

private lemma mode_sq_ge_one {γ₂ : ℝ} (hγ₂_le : γ₂ ≤ 1 / 2) {j : ℕ} (hj : 1 ≤ j) :
    (1 : ℝ) ≤ jpBracket (![(j : ℤ), 0] : Fin 2 → ℤ) ^ (2 * (3 - 2 * γ₂)) *
      ‖-Complex.I * (Real.sign (freqDot sqrtTwoFreq ![(j : ℤ), 0]) : ℂ) *
        (Complex.I * (freqDot sqrtTwoFreq ![(j : ℤ), 0] : ℂ)) ^ 2 *
        (((j : ℝ) ^ (-4 : ℝ) : ℝ) : ℂ)‖ ^ 2 := by
  have hj1 : (1 : ℝ) ≤ j := by exact_mod_cast hj
  have hj0 : (0 : ℝ) < j := by linarith
  have hjp : (j : ℝ) ≤ jpBracket (![(j : ℤ), 0] : Fin 2 → ℤ) := by
    rw [← latticeNorm_axis_nat j]
    exact latticeNorm_le_jpBracket _
  have hfreq : freqDot sqrtTwoFreq (![(j : ℤ), 0] : Fin 2 → ℤ) = j := by
    rw [freqDot_def, sqrtTwoFreq_def, Fin.sum_univ_two]; simp
  have hsign : Real.sign (j : ℝ) = 1 := Real.sign_of_pos hj0
  have hcoeff : ‖-Complex.I * (Real.sign (freqDot sqrtTwoFreq ![(j : ℤ), 0]) : ℂ) *
        (Complex.I * (freqDot sqrtTwoFreq ![(j : ℤ), 0] : ℂ)) ^ 2 *
        (((j : ℝ) ^ (-4 : ℝ) : ℝ) : ℂ)‖ = (j : ℝ) ^ (-2 : ℝ) := by
    rw [hfreq, hsign, Complex.ofReal_one, mul_one]
    simp only [norm_mul, norm_neg, Complex.norm_I, one_mul, norm_pow, Complex.norm_real,
      Real.norm_of_nonneg hj0.le, Real.norm_of_nonneg (Real.rpow_nonneg hj0.le _)]
    calc (j : ℝ) ^ 2 * (j : ℝ) ^ (-4 : ℝ)
        = (j : ℝ) ^ (2 : ℝ) * (j : ℝ) ^ (-4 : ℝ) := by rw [Real.rpow_two]
      _ = (j : ℝ) ^ (-2 : ℝ) := by rw [← Real.rpow_add hj0]; norm_num
  rw [hcoeff]
  have hj_pow : (j : ℝ) ^ (2 * (3 - 2 * γ₂)) ≤
      jpBracket (![(j : ℤ), 0] : Fin 2 → ℤ) ^ (2 * (3 - 2 * γ₂)) :=
    Real.rpow_le_rpow hj0.le hjp (by linarith)
  have hrpow : (j : ℝ) ^ (2 * (3 - 2 * γ₂)) * ((j : ℝ) ^ (-2 : ℝ)) ^ 2 =
      (j : ℝ) ^ (2 - 4 * γ₂) := by
    rw [← Real.rpow_two, ← Real.rpow_mul hj0.le, ← Real.rpow_add hj0]
    congr 1; ring
  have hge1 : (1 : ℝ) ≤ (j : ℝ) ^ (2 - 4 * γ₂) := Real.one_le_rpow hj1 (by linarith)
  calc (1 : ℝ) ≤ (j : ℝ) ^ (2 - 4 * γ₂) := hge1
    _ = (j : ℝ) ^ (2 * (3 - 2 * γ₂)) * ((j : ℝ) ^ (-2 : ℝ)) ^ 2 := hrpow.symm
    _ ≤ jpBracket (![(j : ℤ), 0] : Fin 2 → ℤ) ^ (2 * (3 - 2 * γ₂)) *
          ((j : ℝ) ^ (-2 : ℝ)) ^ 2 :=
        mul_le_mul_of_nonneg_right hj_pow (sq_nonneg _)

/-- Refutation of the printed $H^{s - 2\gamma_2}_{qp}$ norm in Corollary
`\label{CauchyLikeBound}` (`\eqref{linearCauchyBound}`, `L1435` & `L1475`): for $N = 2$, $s = 3$,
$\alpha = (1, \sqrt{2})$, $u_0 = \mathrm{axisInvFourthDatum} \in H^3_{qp}$, and EVERY
$\gamma_2 \in (0, 1 / 2]$, given any $M > 1$ and $C > 0$, there exist admissible parameters
$M < \delta_1 < \delta_2$ and $1 \le n \le m$ satisfying the saturation scaling
`\eqref{cond1}`--`\eqref{cond2}` (`\delta_i = n_i^{(s-2)/s - \varepsilon}`) and uniform-bound
solutions $u = u_{n, \delta_1}$, $v = u_{m, \delta_2}$ on $[0, T]$ ($T > 0$) such that at $t = 0$,
$\|\chi_n H u_{xx}(0) - \chi_m H v_{xx}(0)\|_{H^{3 - 2\gamma_2}_{qp}} > C$. -/
theorem exists_counterexample_linearCauchyBound :
    ∃ (u₀ : QPSobolev 2 3) (T B : ℝ), 0 < T ∧ 0 ≤ B ∧
      IsNonresonant sqrtTwoFreq ∧
      (2 : ℝ) / 2 + 1 < (3 : ℝ) ∧
      defaultEps 3 ∈ Ioo ((2 / 3 : ℝ) * ((3 - 2) / 3)) ((3 - 2) / 3) ∧
      ∀ (γ₂ : ℝ) (hγ₂ : γ₂ ∈ Ioc (0 : ℝ) (1 / 2)), ∀ M > (1 : ℝ), ∀ C > (0 : ℝ),
        ∃ δ₁ δ₂ n m : ℝ, M < δ₁ ∧ δ₁ < δ₂ ∧ 1 ≤ n ∧ n ≤ m ∧
          δ₁ = n ^ ((3 - 2) / (3 : ℝ) - defaultEps 3) ∧
          δ₂ = m ^ ((3 - 2) / (3 : ℝ) - defaultEps 3) ∧
          ∃ u v : ℝ → QPSobolev 2 3,
            IsRegBOSolution (by norm_num : (2 : ℝ) / 2 < 3) sqrtTwoFreq n
              (QPSobolev.dataReg δ₁ u₀) T u ∧
            IsRegBOSolution (by norm_num : (2 : ℝ) / 2 < 3) sqrtTwoFreq m
              (QPSobolev.dataReg δ₂ u₀) T v ∧
            (∀ t ∈ Icc 0 T, ‖u t‖ ≤ B ∧ ‖v t‖ ≤ B) ∧
            C < ‖QPSobolev.castLE (by linarith [hγ₂.1] : 3 - 2 * γ₂ ≤ 3)
              (QPSobolev.chiHilbertDeriv2Op sqrtTwoFreq n (u 0) -
                QPSobolev.chiHilbertDeriv2Op sqrtTwoFreq m (v 0))‖ := by
  let u₀ : QPSobolev 2 3 := axisInvFourthDatum
  let T : ℝ := uniformExistTime 2 3 sqrtTwoFreq ‖u₀‖
  let B : ℝ := uniformHsBound 3 * ‖u₀‖
  have hT : 0 < T := uniformExistTime_pos 2 3 sqrtTwoFreq ‖u₀‖
  have hB : 0 ≤ B := mul_nonneg (uniformHsBound_pos 3).le (norm_nonneg _)
  have hs : (2 : ℝ) / 2 + 1 < (3 : ℝ) := by norm_num
  have hε : defaultEps 3 ∈ Ioo ((2 / 3 : ℝ) * ((3 - 2) / 3)) ((3 - 2) / 3) :=
    defaultEps_mem_Ioo (by norm_num)
  refine ⟨u₀, T, B, hT, hB, isNonresonant_sqrtTwoFreq, hs, hε, ?_⟩
  intro γ₂ hγ₂ M hM C hC
  let K : ℕ := max (Nat.ceil M + 2) 2
  let R : ℕ := Nat.ceil (C ^ 2) + 1
  let δ₁ : ℝ := (K : ℝ)
  let δ₂ : ℝ := ((K + R : ℕ) : ℝ)
  let n : ℝ := nRegParam 3 (defaultEps 3) δ₁
  let m : ℝ := nRegParam 3 (defaultEps 3) δ₂
  have hK2 : 2 ≤ K := le_max_right _ _
  have hM_lt_K : M < δ₁ := by
    have h1 : M ≤ (Nat.ceil M : ℝ) := Nat.le_ceil M
    have h2 : (Nat.ceil M + 2 : ℕ) ≤ K := le_max_left _ _
    have h3 : (Nat.ceil M : ℝ) + 2 ≤ δ₁ := by dsimp only [δ₁]; exact_mod_cast h2
    linarith
  have hδ₁_ge2 : (2 : ℝ) ≤ δ₁ := by dsimp only [δ₁]; exact_mod_cast hK2
  have hR_pos : 1 ≤ R := by omega
  have hδ₁₂ : δ₁ < δ₂ := by
    have : K < K + R := by omega
    dsimp only [δ₁, δ₂]; exact_mod_cast this
  have hε_lt : defaultEps 3 < (3 - 2) / (3 : ℝ) := hε.2
  have hn_ge1 : 1 ≤ n := one_le_nRegParam hε_lt (by linarith)
  have hnm : n ≤ m := nRegParam_mono hε_lt (by linarith) hδ₁₂.le
  have hsc₁ : δ₁ = n ^ ((3 - 2) / (3 : ℝ) - defaultEps 3) :=
    (nRegParam_rpow_eq hε_lt (by linarith)).symm
  have hsc₂ : δ₂ = m ^ ((3 - 2) / (3 : ℝ) - defaultEps 3) :=
    (nRegParam_rpow_eq hε_lt (by linarith)).symm
  obtain ⟨u, hu, hu_bd, _⟩ := exists_unique_isRegBOSolution_uniform hs sqrtTwoFreq n
    (QPSobolev.norm_dataReg_le δ₁ u₀)
  obtain ⟨v, hv, hv_bd, _⟩ := exists_unique_isRegBOSolution_uniform hs sqrtTwoFreq m
    (QPSobolev.norm_dataReg_le δ₂ u₀)
  have hbdd : ∀ t ∈ Icc 0 T, ‖u t‖ ≤ B ∧ ‖v t‖ ≤ B := fun t ht ↦
    ⟨(hu_bd t ht).trans (mul_le_mul_of_nonneg_left (QPSobolev.norm_dataReg_le δ₁ u₀)
        (uniformHsBound_pos 3).le),
      (hv_bd t ht).trans (mul_le_mul_of_nonneg_left (QPSobolev.norm_dataReg_le δ₂ u₀)
        (uniformHsBound_pos 3).le)⟩
  have hm_gt : δ₂ < m := by
    rw [show m = δ₂ ^ (18 : ℝ) from nRegParam_three_eq δ₂]
    calc δ₂ = δ₂ ^ (1 : ℝ) := (Real.rpow_one δ₂).symm
      _ < δ₂ ^ (18 : ℝ) := Real.rpow_lt_rpow_of_exponent_lt (by linarith) (by norm_num)
  let S : Finset ℕ := Finset.Ioc K (K + R)
  let w := QPSobolev.castLE (by linarith [hγ₂.1] : 3 - 2 * γ₂ ≤ 3)
    (QPSobolev.chiHilbertDeriv2Op sqrtTwoFreq n (u 0) -
      QPSobolev.chiHilbertDeriv2Op sqrtTwoFreq m (v 0))
  have hcard : (S.image (fun j : ℕ ↦ (![(j : ℤ), 0] : Fin 2 → ℤ))).card = R := by
    rw [Finset.card_image_of_injective S axis_inj]
    simp [S, Nat.card_Ioc]
  have hterm_ge : ∀ j ∈ S, (1 : ℝ) ≤
      jpBracket (![(j : ℤ), 0] : Fin 2 → ℤ) ^ (2 * (3 - 2 * γ₂)) *
        ‖w.coeff ![(j : ℤ), 0]‖ ^ 2 := by
    intro j hj
    rw [Finset.mem_Ioc] at hj
    have hj1 : 1 ≤ j := by omega
    have hj_gt_δ₁ : ¬ ((j : ℝ) ≤ δ₁) := by
      have : K < j := hj.1
      have : δ₁ < (j : ℝ) := by dsimp only [δ₁]; exact_mod_cast this
      linarith
    have hj_le_δ₂ : (j : ℝ) ≤ δ₂ := by dsimp only [δ₂]; exact_mod_cast hj.2
    have hj_lt_m : (j : ℝ) < m := hj_le_δ₂.trans_lt hm_gt
    have hu0_j : (u 0).coeff ![(j : ℤ), 0] = 0 := by
      rw [hu.init, QPSobolev.dataReg_coeff, latticeNorm_axis_nat j, ite_eq_right hj_gt_δ₁]
    have hv0_j : (v 0).coeff ![(j : ℤ), 0] = (((j : ℝ) ^ (-4 : ℝ) : ℝ) : ℂ) := by
      rw [hv.init, QPSobolev.dataReg_coeff, latticeNorm_axis_nat j, ite_eq_left hj_le_δ₂]
      have hjne : j ≠ 0 := by omega
      simp [u₀, hjne]
    have hw_j : w.coeff ![(j : ℤ), 0] =
        -(-Complex.I * (Real.sign (freqDot sqrtTwoFreq ![(j : ℤ), 0]) : ℂ) *
          (Complex.I * (freqDot sqrtTwoFreq ![(j : ℤ), 0] : ℂ)) ^ 2 *
          (((j : ℝ) ^ (-4 : ℝ) : ℝ) : ℂ)) := by
      simp only [w, QPSobolev.castLE_coeff, QPSobolev.sub_coeff,
        QPSobolev.chiHilbertDeriv2Op_coeff, abs_freqDot_sqrtTwo_axis_nat j, hu0_j, hv0_j,
        mul_zero, ite_self, ite_eq_left hj_lt_m, zero_sub]
    rw [hw_j, norm_neg]
    exact mode_sq_ge_one hγ₂.2 hj1
  have hsq : C ^ 2 < ‖w‖ ^ 2 := by
    rw [QPSobolev.norm_sq_eq]
    have hsum_le : ∑ k ∈ S.image (fun j : ℕ ↦ (![(j : ℤ), 0] : Fin 2 → ℤ)),
          jpBracket k ^ (2 * (3 - 2 * γ₂)) * ‖w.coeff k‖ ^ 2 ≤
        ∑' k : Fin 2 → ℤ, jpBracket k ^ (2 * (3 - 2 * γ₂)) * ‖w.coeff k‖ ^ 2 :=
      w.summable_sq.sum_le_tsum _ fun _ _ ↦ mul_nonneg (jpBracket_rpow_pos _ _).le (sq_nonneg _)
    have hR_le : (R : ℝ) ≤ ∑ k ∈ S.image (fun j : ℕ ↦ (![(j : ℤ), 0] : Fin 2 → ℤ)),
          jpBracket k ^ (2 * (3 - 2 * γ₂)) * ‖w.coeff k‖ ^ 2 := by
      rw [Finset.sum_image (fun a _ b _ hab ↦ axis_inj hab)]
      calc (R : ℝ) = ∑ j ∈ S, (1 : ℝ) := by simp [S, Nat.card_Ioc]
        _ ≤ ∑ j ∈ S, jpBracket (![(j : ℤ), 0] : Fin 2 → ℤ) ^ (2 * (3 - 2 * γ₂)) *
              ‖w.coeff ![(j : ℤ), 0]‖ ^ 2 := Finset.sum_le_sum hterm_ge
    have hCR : C ^ 2 < (R : ℝ) := by
      have : C ^ 2 ≤ (Nat.ceil (C ^ 2) : ℝ) := Nat.le_ceil _
      push_cast [R]; linarith
    exact hCR.trans_le (hR_le.trans hsum_le)
  have hw_gt : C < ‖w‖ := by nlinarith [norm_nonneg w]
  exact ⟨δ₁, δ₂, n, m, hM_lt_K, hδ₁₂, hn_ge1, hnm, hsc₁, hsc₂, u, v, hu, hv, hbdd, hw_gt⟩

private lemma norm_castLE_congr {N : ℕ} {s₁ s₁' s₂ : ℝ} (hs : s₁ = s₁')
    (h1 : s₁ ≤ s₂) (h2 : s₁' ≤ s₂) (u : QPSobolev N s₂) :
    ‖QPSobolev.castLE h1 u‖ = ‖QPSobolev.castLE h2 u‖ := by
  subst hs; rfl

/-- Specialization of `exists_counterexample_linearCauchyBound` at $\gamma_2 = 1/2$
($s - 2\gamma_2 = 2$). -/
theorem exists_counterexample_linearCauchyBound_half :
    ∃ (u₀ : QPSobolev 2 3) (T B : ℝ), 0 < T ∧ 0 ≤ B ∧
      ∀ M > (1 : ℝ), ∀ C > (0 : ℝ),
        ∃ δ₁ δ₂ n m : ℝ, M < δ₁ ∧ δ₁ < δ₂ ∧ 1 ≤ n ∧ n ≤ m ∧
          δ₁ = n ^ ((3 - 2) / (3 : ℝ) - defaultEps 3) ∧
          δ₂ = m ^ ((3 - 2) / (3 : ℝ) - defaultEps 3) ∧
          ∃ u v : ℝ → QPSobolev 2 3,
            IsRegBOSolution (by norm_num : (2 : ℝ) / 2 < 3) sqrtTwoFreq n
              (QPSobolev.dataReg δ₁ u₀) T u ∧
            IsRegBOSolution (by norm_num : (2 : ℝ) / 2 < 3) sqrtTwoFreq m
              (QPSobolev.dataReg δ₂ u₀) T v ∧
            (∀ t ∈ Icc 0 T, ‖u t‖ ≤ B ∧ ‖v t‖ ≤ B) ∧
            C < ‖QPSobolev.castLE (by norm_num : (2 : ℝ) ≤ 3)
              (QPSobolev.chiHilbertDeriv2Op sqrtTwoFreq n (u 0) -
                QPSobolev.chiHilbertDeriv2Op sqrtTwoFreq m (v 0))‖ := by
  obtain ⟨u₀, T, B, hT, hB, _, _, _, hex⟩ := exists_counterexample_linearCauchyBound
  refine ⟨u₀, T, B, hT, hB, fun M hM C hC ↦ ?_⟩
  obtain ⟨δ₁, δ₂, n, m, hM1, h12, hn, hnm, hs1, hs2, u, v, hu, hv, hbdd, hlt⟩ :=
    hex (1 / 2) ⟨by norm_num, le_rfl⟩ M hM C hC
  refine ⟨δ₁, δ₂, n, m, hM1, h12, hn, hnm, hs1, hs2, u, v, hu, hv, hbdd, ?_⟩
  exact hlt.trans_eq (norm_castLE_congr (by norm_num) _ _ _)

/-- Refutation of the Section 4 norm $H^{s - 2\gamma}_{qp}$ in `\eqref{linearSolBound}`
(`L1639`): for $N = 2$, $s = 3$, $\alpha = (1, \sqrt{2})$, $u_0 = \mathrm{axisInvFourthDatum} \in
H^3_{qp}$, and EVERY $\gamma \in (0, 1 / 2]$, the truncated linear dispersive term
$\chi_{n_\delta} H u^\delta_{xx}(0)$ fails to remain bounded in $H^{3 - 2\gamma}_{qp}$ as
$\delta \to \infty$ (hence cannot converge in $H^{3 - 2\gamma}_{qp}$). -/
theorem exists_counterexample_linearSolBound :
    ∃ (u₀ : QPSobolev 2 3) (T B : ℝ), 0 < T ∧ 0 ≤ B ∧
      ∀ (γ : ℝ) (hγ : γ ∈ Ioc (0 : ℝ) (1 / 2)), ∀ M > (1 : ℝ), ∀ C > (0 : ℝ),
        ∃ δ > M, ∃ u : ℝ → QPSobolev 2 3,
          IsRegBOSolution (by norm_num : (2 : ℝ) / 2 < 3) sqrtTwoFreq
            (nRegParam 3 (defaultEps 3) δ) (QPSobolev.dataReg δ u₀) T u ∧
          (∀ t ∈ Icc 0 T, ‖u t‖ ≤ B) ∧
          C < ‖QPSobolev.castLE (by linarith [hγ.1] : 3 - 2 * γ ≤ 3)
            (QPSobolev.chiHilbertDeriv2Op sqrtTwoFreq (nRegParam 3 (defaultEps 3) δ) (u 0))‖ := by
  let u₀ : QPSobolev 2 3 := axisInvFourthDatum
  let T : ℝ := uniformExistTime 2 3 sqrtTwoFreq ‖u₀‖
  let B : ℝ := uniformHsBound 3 * ‖u₀‖
  refine ⟨u₀, T, B, uniformExistTime_pos 2 3 sqrtTwoFreq ‖u₀‖,
    mul_nonneg (uniformHsBound_pos 3).le (norm_nonneg _), ?_⟩
  intro γ hγ M hM C hC
  let R : ℕ := Nat.ceil (C ^ 2) + 1
  let δ : ℝ := ((max (Nat.ceil M + 1) 1 + R : ℕ) : ℝ)
  let n : ℝ := nRegParam 3 (defaultEps 3) δ
  have hM_lt_δ : M < δ := by
    have h1 : M ≤ (Nat.ceil M : ℝ) := Nat.le_ceil M
    have h2 : (Nat.ceil M + 1 : ℕ) ≤ max (Nat.ceil M + 1) 1 + R := by omega
    have h3 : (Nat.ceil M : ℝ) + 1 ≤ δ := by dsimp only [δ]; exact_mod_cast h2
    linarith
  have hδ_gt2 : 2 ≤ δ := by
    have : 2 ≤ max (Nat.ceil M + 1) 1 + R := by omega
    dsimp only [δ]; exact_mod_cast this
  have hn_gt : δ < n := by
    rw [show n = δ ^ (18 : ℝ) from nRegParam_three_eq δ]
    calc δ = δ ^ (1 : ℝ) := (Real.rpow_one δ).symm
      _ < δ ^ (18 : ℝ) := Real.rpow_lt_rpow_of_exponent_lt (by linarith) (by norm_num)
  obtain ⟨u, hu, hu_bd, _⟩ := exists_unique_isRegBOSolution_uniform
    (by norm_num : (2 : ℝ) / 2 + 1 < (3 : ℝ)) sqrtTwoFreq n (QPSobolev.norm_dataReg_le δ u₀)
  have hbdd : ∀ t ∈ Icc 0 T, ‖u t‖ ≤ B := fun t ht ↦
    (hu_bd t ht).trans (mul_le_mul_of_nonneg_left (QPSobolev.norm_dataReg_le δ u₀)
      (uniformHsBound_pos 3).le)
  let S : Finset ℕ := Finset.Icc 1 R
  let w := QPSobolev.castLE (by linarith [hγ.1] : 3 - 2 * γ ≤ 3)
    (QPSobolev.chiHilbertDeriv2Op sqrtTwoFreq n (u 0))
  have hterm_ge : ∀ j ∈ S, (1 : ℝ) ≤
      jpBracket (![(j : ℤ), 0] : Fin 2 → ℤ) ^ (2 * (3 - 2 * γ)) *
        ‖w.coeff ![(j : ℤ), 0]‖ ^ 2 := by
    intro j hj
    rw [Finset.mem_Icc] at hj
    have hj_le_δ : (j : ℝ) ≤ δ := by
      have : j ≤ max (Nat.ceil M + 1) 1 + R := by omega
      dsimp only [δ]; exact_mod_cast this
    have hj_lt_n : (j : ℝ) < n := hj_le_δ.trans_lt hn_gt
    have hu0_j : (u 0).coeff ![(j : ℤ), 0] = (((j : ℝ) ^ (-4 : ℝ) : ℝ) : ℂ) := by
      rw [hu.init, QPSobolev.dataReg_coeff, latticeNorm_axis_nat j, ite_eq_left hj_le_δ]
      have hjne : j ≠ 0 := by omega
      simp [u₀, hjne]
    have hw_j : w.coeff ![(j : ℤ), 0] =
        -Complex.I * (Real.sign (freqDot sqrtTwoFreq ![(j : ℤ), 0]) : ℂ) *
          (Complex.I * (freqDot sqrtTwoFreq ![(j : ℤ), 0] : ℂ)) ^ 2 *
          (((j : ℝ) ^ (-4 : ℝ) : ℝ) : ℂ) := by
      simp only [w, QPSobolev.castLE_coeff, QPSobolev.chiHilbertDeriv2Op_coeff,
        abs_freqDot_sqrtTwo_axis_nat j, hu0_j, ite_eq_left hj_lt_n]
    rw [hw_j]
    exact mode_sq_ge_one hγ.2 hj.1
  have hsq : C ^ 2 < ‖w‖ ^ 2 := by
    rw [QPSobolev.norm_sq_eq]
    have hsum_le : ∑ k ∈ S.image (fun j : ℕ ↦ (![(j : ℤ), 0] : Fin 2 → ℤ)),
          jpBracket k ^ (2 * (3 - 2 * γ)) * ‖w.coeff k‖ ^ 2 ≤
        ∑' k : Fin 2 → ℤ, jpBracket k ^ (2 * (3 - 2 * γ)) * ‖w.coeff k‖ ^ 2 :=
      w.summable_sq.sum_le_tsum _ fun _ _ ↦ mul_nonneg (jpBracket_rpow_pos _ _).le (sq_nonneg _)
    have hR_le : (R : ℝ) ≤ ∑ k ∈ S.image (fun j : ℕ ↦ (![(j : ℤ), 0] : Fin 2 → ℤ)),
          jpBracket k ^ (2 * (3 - 2 * γ)) * ‖w.coeff k‖ ^ 2 := by
      rw [Finset.sum_image (fun a _ b _ hab ↦ axis_inj hab)]
      calc (R : ℝ) = ∑ j ∈ S, (1 : ℝ) := by simp [S, Nat.card_Icc]
        _ ≤ ∑ j ∈ S, jpBracket (![(j : ℤ), 0] : Fin 2 → ℤ) ^ (2 * (3 - 2 * γ)) *
              ‖w.coeff ![(j : ℤ), 0]‖ ^ 2 := Finset.sum_le_sum hterm_ge
    have hCR : C ^ 2 < (R : ℝ) := by
      have : C ^ 2 ≤ (Nat.ceil (C ^ 2) : ℝ) := Nat.le_ceil _
      push_cast [R]; linarith
    exact hCR.trans_le (hR_le.trans hsum_le)
  exact ⟨δ, hM_lt_δ, u, hu, hbdd, by nlinarith [norm_nonneg w]⟩

end LinearCauchyBoundCounterexample

end Papers.arxiv_2412_12457

end
