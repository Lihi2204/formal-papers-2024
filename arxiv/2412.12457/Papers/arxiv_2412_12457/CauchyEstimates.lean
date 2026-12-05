module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Sultan Aitzhan, David M. Ambrose, "Local
   well-posedness of the Benjamin-Ono equation with spatially quasiperiodic data",
   arXiv:2412.12457, https://arxiv.org/abs/2412.12457. Original paper copyright (c) 2024 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md. -/

public import Papers.arxiv_2412_12457.Equations
public import Papers.arxiv_2412_12457.RegularizedData

/-!
# Lower-Order Cauchy Estimates for Quasiperiodic Benjamin-Ono

This module formalizes the first part of Section 3.4 of Aitzhan–Ambrose (`arXiv:2412.12457v1`):
the algebraic difference decompositions (`\eqref{linearterm}`, `\eqref{nonlinearterm}`), the
baseline $L^2_{qp}$ Cauchy estimate, and the $H^{s - 1}_{qp}$
interpolation Cauchy bound (`\eqref{lowerInterp}`). High-order $H^s_{qp}$ Cauchy estimates and
Cauchy-like bounds are proved in `HsCauchyEstimates.lean`.

## Source correspondence

Formalizes Section 3.4 (`\eqref{linearterm}`, `\eqref{nonlinearterm}`,
Proposition `\label{L2CauchyEstimate}`, and `\eqref{lowerInterp}`, lines 969–1179) of
Aitzhan–Ambrose, `arXiv:2412.12457v1` (2024-12-16); note Lemma `\label{DifferenceEst}` is proved in
`RegularizedData.lean`.

## Formalization Notes

None in this module (the Section 3.4 `\label{DifferenceEst}` and `\eqref{linearCauchyBound}`
errata are formalized in `RegularizedData.lean` and `HsCauchyEstimates.lean`, respectively).
-/

public section

open Filter
open scoped InnerProductSpace Topology

noncomputable section

namespace Papers.arxiv_2412_12457

/-! ### Algebraic Difference Decompositions (`\eqref{linearterm}`, `\eqref{nonlinearterm}`) -/

section AlgebraicDecompositions

variable {N : ℕ}

/-- Linear dispersive difference identity in $H^{s - 2}_{qp}$:
$\chi_n H u_{xx} - \chi_m H v_{xx} = \chi_m H (u - v)_{xx} + (\chi_n - \chi_m) H u_{xx}$. -/
theorem chiHilbertDeriv2Op_sub_decomp {s : ℝ} (α : Fin N → ℝ) (n m : ℝ)
    (u v : QPSobolev N s) :
    QPSobolev.castLE (by linarith : s - 2 ≤ s)
        (QPSobolev.chiHilbertDeriv2Op α n u - QPSobolev.chiHilbertDeriv2Op α m v) =
      QPSobolev.castLE (by linarith : s - 2 ≤ s)
        (QPSobolev.chiHilbertDeriv2Op α m (u - v)) +
      (QPSobolev.chiTrunc α n (boLinear α u) - QPSobolev.chiTrunc α m (boLinear α u)) := by
  rw [map_sub, QPSobolev.castLE_chiHilbertDeriv2Op_eq, QPSobolev.castLE_chiHilbertDeriv2Op_eq,
    QPSobolev.castLE_chiHilbertDeriv2Op_eq, boLinear_def, map_sub, map_sub, map_sub]
  abel

/-- Compatibility of the truncated derivative difference $\chi_n \partial_x u - \chi_m \partial_x u$
with $\partial_x ((\chi_n - \chi_m) u)$ in $H^{s - 1}_{qp}$. -/
lemma castLE_chiDerivOp_sub_eq {s : ℝ} (α : Fin N → ℝ) (n m : ℝ) (u : QPSobolev N s) :
    QPSobolev.castLE (sub_le_self s zero_le_one)
        (QPSobolev.chiDerivOp α n u - QPSobolev.chiDerivOp α m u) =
      QPSobolev.derivOp α (QPSobolev.chiTrunc α n u - QPSobolev.chiTrunc α m u) := by
  rw [map_sub, map_sub, QPSobolev.derivOp_chiTrunc_eq, QPSobolev.derivOp_chiTrunc_eq]

/-- Five-term Burgers nonlinearity difference decomposition in $H^s_{qp}$ ($s > N / 2$):
$\chi_n[(\chi_n u)(\chi_n u_x)] - \chi_m[(\chi_m v)(\chi_m v_x)]$ splits into transport,
reaction, and three frequency-truncation remainder terms in $w = u - v$. -/
theorem regBONonlinear_sub_decomp {s : ℝ} (hs : (N : ℝ) / 2 < s) (α : Fin N → ℝ) (n m : ℝ)
    (u v : QPSobolev N s) :
    regBONonlinear hs α n u - regBONonlinear hs α m v =
      QPSobolev.chiTrunc α m
        (QPSobolev.algebraMul hs (QPSobolev.chiTrunc α m v)
          (QPSobolev.chiDerivOp α m (u - v))) +
      QPSobolev.chiTrunc α m
        (QPSobolev.algebraMul hs (QPSobolev.chiTrunc α m (u - v))
          (QPSobolev.chiDerivOp α m u)) +
      QPSobolev.chiTrunc α m
        (QPSobolev.algebraMul hs (QPSobolev.chiTrunc α m u)
          (QPSobolev.chiDerivOp α n u - QPSobolev.chiDerivOp α m u)) +
      QPSobolev.chiTrunc α m
        (QPSobolev.algebraMul hs
          (QPSobolev.chiTrunc α n u - QPSobolev.chiTrunc α m u)
          (QPSobolev.chiDerivOp α n u)) +
      (QPSobolev.chiTrunc α n
          (QPSobolev.algebraMul hs (QPSobolev.chiTrunc α n u)
            (QPSobolev.chiDerivOp α n u)) -
        QPSobolev.chiTrunc α m
          (QPSobolev.algebraMul hs (QPSobolev.chiTrunc α n u)
            (QPSobolev.chiDerivOp α n u))) := by
  rw [regBONonlinear_def, regBONonlinear_def, map_sub (QPSobolev.chiDerivOp α m) u v,
    map_sub (QPSobolev.chiTrunc α m) u v, QPSobolev.algebraMul_sub, QPSobolev.sub_algebraMul,
    QPSobolev.algebraMul_sub, QPSobolev.sub_algebraMul]
  simp only [map_sub]
  abel

end AlgebraicDecompositions

/-! ### Baseline $L^2_{qp}$ Cauchy Estimate -/

section L2CauchyEstimate

variable {N : ℕ}

private lemma two_lt_of_two_le_of_div_two_add_one_lt {s : ℝ} (hN : 2 ≤ N)
    (hs : (N : ℝ) / 2 + 1 < s) : 2 < s := by
  have hN2 : (2 : ℝ) ≤ (N : ℝ) := by exact_mod_cast hN
  linarith

private lemma max_inv_pos_and_le_one {n m : ℝ} (hn : 1 ≤ n) (hm : 1 ≤ m) :
    0 < max (1 / n) (1 / m) ∧ max (1 / n) (1 / m) ≤ 1 := by
  have hn0 : 0 < n := lt_of_lt_of_le zero_lt_one hn
  have hm0 : 0 < m := lt_of_lt_of_le zero_lt_one hm
  refine ⟨lt_of_lt_of_le (one_div_pos.mpr hn0) (le_max_left _ _),
    max_le ((div_le_one hn0).mpr hn) ((div_le_one hm0).mpr hm)⟩

private lemma freqNorm_mul_max_inv_rpow_le (α : Fin N → ℝ) {n m l₀ l : ℝ}
    (hn : 1 ≤ n) (hm : 1 ≤ m) (hl : l₀ ≤ l) :
    (freqNorm α * max (1 / n) (1 / m)) ^ l ≤
      freqNorm α ^ l * max (1 / n) (1 / m) ^ l₀ := by
  obtain ⟨hμ0, hμ1⟩ := max_inv_pos_and_le_one hn hm
  rw [Real.mul_rpow (freqNorm_nonneg α) hμ0.le]
  exact mul_le_mul_of_nonneg_left
    (Real.rpow_le_rpow_of_exponent_ge hμ0 hμ1 hl)
    (Real.rpow_nonneg (freqNorm_nonneg α) l)

/-- Exponential growth rate $\frac{3}{2} C_{N, s - 1} |\alpha| B$ in the $L^2_{qp}$ Cauchy
differential inequality. -/
def l2CauchyRate (N : ℕ) (s : ℝ) (α : Fin N → ℝ) (B : ℝ) : ℝ :=
  (3 / 2 : ℝ) * sobolevConst N (s - 1) * freqNorm α * B

lemma l2CauchyRate_def (N : ℕ) (s : ℝ) (α : Fin N → ℝ) (B : ℝ) :
    l2CauchyRate N s α B = (3 / 2 : ℝ) * sobolevConst N (s - 1) * freqNorm α * B := by rfl

lemma l2CauchyRate_nonneg {N : ℕ} {s : ℝ} {α : Fin N → ℝ} {B : ℝ} (hB : 0 ≤ B) :
    0 ≤ l2CauchyRate N s α B := by
  rw [l2CauchyRate_def]
  positivity [sobolevConst_nonneg N (s - 1), freqNorm_nonneg α]

/-- Truncation error prefactor in the $L^2_{qp}$ Cauchy differential inequality, depending only
on $N$, $s$, $|\alpha|$, and the uniform $H^s_{qp}$ bound $B$. -/
def l2CauchyErrConst (N : ℕ) (s : ℝ) (α : Fin N → ℝ) (B : ℝ) : ℝ :=
  freqNorm α ^ (s - 2) * freqNorm α ^ 2 * B +
    (sobolevConst N s * freqNorm α ^ (s - 1) * freqNorm α +
      sobolevConst N (s - 1) * freqNorm α ^ s * freqNorm α +
      algebraConst N (s - 1) * freqNorm α ^ (s - 1) * freqNorm α) * B ^ 2

lemma l2CauchyErrConst_def (N : ℕ) (s : ℝ) (α : Fin N → ℝ) (B : ℝ) :
    l2CauchyErrConst N s α B =
      freqNorm α ^ (s - 2) * freqNorm α ^ 2 * B +
        (sobolevConst N s * freqNorm α ^ (s - 1) * freqNorm α +
          sobolevConst N (s - 1) * freqNorm α ^ s * freqNorm α +
          algebraConst N (s - 1) * freqNorm α ^ (s - 1) * freqNorm α) * B ^ 2 := by rfl

lemma l2CauchyErrConst_nonneg {N : ℕ} {s : ℝ} {α : Fin N → ℝ} {B : ℝ} (hB : 0 ≤ B) :
    0 ≤ l2CauchyErrConst N s α B := by
  rw [l2CauchyErrConst_def]
  have hf1 : 0 ≤ freqNorm α ^ (s - 2) := Real.rpow_nonneg (freqNorm_nonneg α) _
  have hf2 : 0 ≤ freqNorm α ^ (s - 1) := Real.rpow_nonneg (freqNorm_nonneg α) _
  have hf3 : 0 ≤ freqNorm α ^ s := Real.rpow_nonneg (freqNorm_nonneg α) _
  positivity [sobolevConst_nonneg N s, sobolevConst_nonneg N (s - 1),
    algebraConst_nonneg N (s - 1), freqNorm_nonneg α]

/-- Integrated Grönwall constant in the $L^2_{qp}$ Cauchy estimate on $[0, T]$. -/
def l2CauchyConst (N : ℕ) (s : ℝ) (α : Fin N → ℝ) (B T : ℝ) : ℝ :=
  max 1 (l2CauchyErrConst N s α B * T) * Real.exp (l2CauchyRate N s α B * T)

lemma l2CauchyConst_def (N : ℕ) (s : ℝ) (α : Fin N → ℝ) (B T : ℝ) :
    l2CauchyConst N s α B T =
      max 1 (l2CauchyErrConst N s α B * T) * Real.exp (l2CauchyRate N s α B * T) := by rfl

lemma l2CauchyConst_pos (N : ℕ) (s : ℝ) (α : Fin N → ℝ) (B T : ℝ) :
    0 < l2CauchyConst N s α B T := by
  rw [l2CauchyConst_def]
  exact mul_pos (lt_of_lt_of_le zero_lt_one (le_max_left _ _)) (Real.exp_pos _)

lemma l2CauchyConst_nonneg (N : ℕ) (s : ℝ) (α : Fin N → ℝ) (B T : ℝ) :
    0 ≤ l2CauchyConst N s α B T :=
  (l2CauchyConst_pos N s α B T).le

/-- Static $L^2_{qp}$ inner-product bound for the difference of regularized Benjamin-Ono vector
fields at cutoffs $n, m \ge 1$ when $N \ge 2$ and $s > N / 2 + 1$. -/
theorem inner_toL2_sub_regBOVectorField_le {s : ℝ} (hN : 2 ≤ N) (hs : (N : ℝ) / 2 + 1 < s)
    (α : Fin N → ℝ) {n m B : ℝ} (hn : 1 ≤ n) (hm : 1 ≤ m) {u v : QPSobolev N s}
    (hu : ‖u‖ ≤ B) (hv : ‖v‖ ≤ B) :
    ⟪QPSobolev.toL2 (QPSobolev.nonneg_of_div_two_lt (lt_trans (lt_add_one _) hs)) (u - v),
      QPSobolev.toL2 (QPSobolev.nonneg_of_div_two_lt (lt_trans (lt_add_one _) hs))
        (regBOVectorField (lt_trans (lt_add_one _) hs) α n u -
          regBOVectorField (lt_trans (lt_add_one _) hs) α m v)⟫_ℝ ≤
      l2CauchyRate N s α B *
          ‖QPSobolev.toL2 (QPSobolev.nonneg_of_div_two_lt (lt_trans (lt_add_one _) hs))
            (u - v)‖ ^ 2 +
        l2CauchyErrConst N s α B * max (1 / n) (1 / m) ^ (s - 2) *
          ‖QPSobolev.toL2 (QPSobolev.nonneg_of_div_two_lt (lt_trans (lt_add_one _) hs))
            (u - v)‖ := by
  have hs_two : 2 < s := two_lt_of_two_le_of_div_two_add_one_lt hN hs
  have hB : 0 ≤ B := (norm_nonneg u).trans hu
  have hn0 : 0 < n := lt_of_lt_of_le zero_lt_one hn
  have hm0 : 0 < m := lt_of_lt_of_le zero_lt_one hm
  let hs_alg : (N : ℝ) / 2 < s := lt_trans (lt_add_one _) hs
  let hs1 : (N : ℝ) / 2 < s - 1 := lt_sub_iff_add_lt.mpr hs
  let hs0 : 0 ≤ s := QPSobolev.nonneg_of_div_two_lt hs_alg
  let w : QPSobolev N s := u - v
  let wL2 : QPSobolev N 0 := QPSobolev.toL2 hs0 w
  set μ : ℝ := max (1 / n) (1 / m)
  have hμ_pos : 0 < μ := (max_inv_pos_and_le_one hn hm).1
  -- Split into nonlinear and linear parts
  have hvfield : regBOVectorField hs_alg α n u - regBOVectorField hs_alg α m v =
      (regBONonlinear hs_alg α n u - regBONonlinear hs_alg α m v) +
        (QPSobolev.chiHilbertDeriv2Op α n u - QPSobolev.chiHilbertDeriv2Op α m v) := by
    rw [regBOVectorField_def, regBOVectorField_def]; abel
  -- Linear part
  have hlin_eq : QPSobolev.toL2 hs0
        (QPSobolev.chiHilbertDeriv2Op α n u - QPSobolev.chiHilbertDeriv2Op α m v) =
      QPSobolev.chiHilbertDeriv2Op α m wL2 +
        (QPSobolev.chiTrunc α n (QPSobolev.toL2 (by linarith : 0 ≤ s - 2) (boLinear α u)) -
          QPSobolev.chiTrunc α m (QPSobolev.toL2 (by linarith : 0 ≤ s - 2) (boLinear α u))) := by
    have hcast := congrArg (QPSobolev.castLE (by linarith : (0 : ℝ) ≤ s - 2))
      (chiHilbertDeriv2Op_sub_decomp α n m u v)
    ext k
    simpa [wL2, w, QPSobolev.toL2_coeff, QPSobolev.chiHilbertDeriv2Op_coeff,
      QPSobolev.chiTrunc_coeff] using congrArg (fun z : QPSobolev N 0 ↦ z.coeff k) hcast
  have hlin_bound : ⟪wL2, QPSobolev.toL2 hs0
        (QPSobolev.chiHilbertDeriv2Op α n u - QPSobolev.chiHilbertDeriv2Op α m v)⟫_ℝ ≤
      freqNorm α ^ (s - 2) * freqNorm α ^ 2 * B * μ ^ (s - 2) * ‖wL2‖ := by
    have hzero : ⟪wL2, QPSobolev.chiHilbertDeriv2Op α m wL2⟫_ℝ = 0 := by
      rw [real_inner_comm, QPSobolev.inner_chiHilbertDeriv2Op_self]
    rw [hlin_eq, inner_add_right, hzero, zero_add]
    have hbo_norm : ‖boLinear α u‖ ≤ freqNorm α ^ 2 * B := by
      rw [boLinear_def]
      exact (QPSobolev.norm_hilbertTransform_le α _).trans
        ((QPSobolev.norm_deriv2Op_le α u).trans
          (mul_le_mul_of_nonneg_left hu (sq_nonneg _)))
    have hdiff := (QPSobolev.norm_chiTrunc_sub_toL2_le_norm α (by linarith : 0 ≤ s - 2)
      hn0 hm0 (boLinear α u)).trans
      (mul_le_mul (freqNorm_mul_max_inv_rpow_le α hn hm le_rfl) hbo_norm
        (norm_nonneg _) (mul_nonneg (Real.rpow_nonneg (freqNorm_nonneg α) _)
          (Real.rpow_nonneg hμ_pos.le _)))
    exact (real_inner_le_norm wL2 _).trans
      ((mul_le_mul_of_nonneg_left hdiff (norm_nonneg wL2)).trans_eq (by ring))
  -- Term I (energy cancellation via integration by parts)
  let I_term := QPSobolev.chiTrunc α m
    (QPSobolev.algebraMul hs_alg (QPSobolev.chiTrunc α m v) (QPSobolev.chiDerivOp α m w))
  have hI_bound : ⟪wL2, QPSobolev.toL2 hs0 I_term⟫_ℝ ≤
      (1 / 2 : ℝ) * sobolevConst N (s - 1) * freqNorm α * B * ‖wL2‖ ^ 2 := by
    let v' : QPSobolev N (s - 1 + 1) :=
      QPSobolev.castLE (by linarith : s - 1 + 1 ≤ s) (QPSobolev.chiTrunc α m v)
    have hI_eq : QPSobolev.toL2 hs0 I_term =
        QPSobolev.chiTrunc α m (QPSobolev.l1L2Mul hs1
          (QPSobolev.castLE (by linarith : s - 1 ≤ s - 1 + 1) v')
          (QPSobolev.chiDerivOp α m wL2)) := by
      ext k; simp [I_term, v', wL2]
    rw [hI_eq, real_inner_comm]
    have habs := (le_abs_self _).trans
      (QPSobolev.abs_inner_l1L2Mul_chiDerivOp_le hs1 α m v' wL2)
    have hdv : ‖QPSobolev.derivOp α v'‖ ≤ freqNorm α * B :=
      (QPSobolev.norm_derivOp_le α v').trans (mul_le_mul_of_nonneg_left
        ((QPSobolev.norm_castLE_le _ _).trans ((QPSobolev.norm_chiTrunc_le α m v).trans hv))
        (freqNorm_nonneg α))
    refine habs.trans ?_
    exact (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left hdv (by positivity [sobolevConst_nonneg N (s - 1)]))
      (sq_nonneg _)).trans_eq (by ring)
  -- Term II
  let II_term := QPSobolev.chiTrunc α m
    (QPSobolev.algebraMul hs_alg (QPSobolev.chiTrunc α m w) (QPSobolev.chiDerivOp α m u))
  have hII_bound : ⟪wL2, QPSobolev.toL2 hs0 II_term⟫_ℝ ≤
      sobolevConst N (s - 1) * freqNorm α * B * ‖wL2‖ ^ 2 := by
    have hII_eq : QPSobolev.toL2 hs0 II_term =
        QPSobolev.chiTrunc α m (QPSobolev.l1L2Mul hs1
          (QPSobolev.chiTrunc α m (QPSobolev.derivOp α u))
          (QPSobolev.chiTrunc α m wL2)) := by
      have hcomm : QPSobolev.algebraMul hs_alg (QPSobolev.chiTrunc α m w)
            (QPSobolev.chiDerivOp α m u) =
          QPSobolev.algebraMul hs_alg (QPSobolev.chiDerivOp α m u)
            (QPSobolev.chiTrunc α m w) := QPSobolev.algebraMul_comm hs_alg _ _
      ext k
      have hk := congrArg (fun z ↦ z.coeff k) hcomm
      simp only [II_term, QPSobolev.toL2_coeff, QPSobolev.chiTrunc_coeff]
      split_ifs
      · rw [hk]; simp only [QPSobolev.algebraMul_coeff, QPSobolev.l1L2Mul_coeff]
        exact tsum_congr fun j ↦ by simp [wL2]
      · rfl
    have hdu_norm : ‖QPSobolev.chiTrunc α m (QPSobolev.derivOp α u)‖ ≤ freqNorm α * B :=
      (QPSobolev.norm_chiTrunc_le α m _).trans ((QPSobolev.norm_derivOp_le α u).trans
        (mul_le_mul_of_nonneg_left hu (freqNorm_nonneg α)))
    have hnorm : ‖QPSobolev.toL2 hs0 II_term‖ ≤
        sobolevConst N (s - 1) * (freqNorm α * B) * ‖wL2‖ := by
      rw [hII_eq]
      exact (QPSobolev.norm_chiTrunc_le α m _).trans
        ((QPSobolev.norm_l1L2Mul_le hs1 _ _).trans
          (mul_le_mul (mul_le_mul_of_nonneg_left hdu_norm (sobolevConst_nonneg N (s - 1)))
            (QPSobolev.norm_chiTrunc_le α m wL2) (norm_nonneg _)
            (mul_nonneg (sobolevConst_nonneg N (s - 1))
              (mul_nonneg (freqNorm_nonneg α) hB))))
    exact (real_inner_le_norm wL2 _).trans
      ((mul_le_mul_of_nonneg_left hnorm (norm_nonneg wL2)).trans_eq (by ring))
  -- Term III
  let III_term := QPSobolev.chiTrunc α m
    (QPSobolev.algebraMul hs_alg (QPSobolev.chiTrunc α m u)
      (QPSobolev.chiDerivOp α n u - QPSobolev.chiDerivOp α m u))
  have hIII_bound : ⟪wL2, QPSobolev.toL2 hs0 III_term⟫_ℝ ≤
      sobolevConst N s * freqNorm α ^ (s - 1) * freqNorm α * B ^ 2 *
        μ ^ (s - 2) * ‖wL2‖ := by
    have hsub_eq : QPSobolev.toL2 hs0
          (QPSobolev.chiDerivOp α n u - QPSobolev.chiDerivOp α m u) =
        QPSobolev.chiTrunc α n (QPSobolev.toL2 (by linarith : 0 ≤ s - 1) (QPSobolev.derivOp α u)) -
          QPSobolev.chiTrunc α m (QPSobolev.toL2 (by linarith : 0 ≤ s - 1)
            (QPSobolev.derivOp α u)) := by
      ext k; simp [QPSobolev.chiDerivOp_coeff, QPSobolev.chiTrunc_coeff, QPSobolev.derivOp_coeff]
    have hsub_norm : ‖QPSobolev.toL2 hs0
          (QPSobolev.chiDerivOp α n u - QPSobolev.chiDerivOp α m u)‖ ≤
        (freqNorm α ^ (s - 1) * μ ^ (s - 2)) * (freqNorm α * B) := by
      rw [hsub_eq]
      exact (QPSobolev.norm_chiTrunc_sub_toL2_le_norm α (by linarith : 0 ≤ s - 1) hn0 hm0
        (QPSobolev.derivOp α u)).trans
        (mul_le_mul (freqNorm_mul_max_inv_rpow_le α hn hm (by linarith : s - 2 ≤ s - 1))
          ((QPSobolev.norm_derivOp_le α u).trans
            (mul_le_mul_of_nonneg_left hu (freqNorm_nonneg α)))
          (norm_nonneg _)
          (mul_nonneg (Real.rpow_nonneg (freqNorm_nonneg α) _) (Real.rpow_nonneg hμ_pos.le _)))
    have hIII_norm : ‖QPSobolev.toL2 hs0 III_term‖ ≤
        sobolevConst N s * B * ((freqNorm α ^ (s - 1) * μ ^ (s - 2)) * (freqNorm α * B)) := by
      dsimp only [III_term]
      rw [QPSobolev.toL2_chiTrunc, QPSobolev.toL2_algebraMul]
      exact (QPSobolev.norm_chiTrunc_le α m _).trans
        ((QPSobolev.norm_l1L2Mul_le hs_alg _ _).trans
          (mul_le_mul (mul_le_mul_of_nonneg_left
            ((QPSobolev.norm_chiTrunc_le α m u).trans hu) (sobolevConst_nonneg N s))
            hsub_norm (norm_nonneg _) (mul_nonneg (sobolevConst_nonneg N s) hB)))
    exact (real_inner_le_norm wL2 _).trans
      ((mul_le_mul_of_nonneg_left hIII_norm (norm_nonneg wL2)).trans_eq (by ring))
  -- Term IV
  let IV_term := QPSobolev.chiTrunc α m
    (QPSobolev.algebraMul hs_alg
      (QPSobolev.chiTrunc α n u - QPSobolev.chiTrunc α m u)
      (QPSobolev.chiDerivOp α n u))
  have hIV_bound : ⟪wL2, QPSobolev.toL2 hs0 IV_term⟫_ℝ ≤
      sobolevConst N (s - 1) * freqNorm α ^ s * freqNorm α * B ^ 2 *
        μ ^ (s - 2) * ‖wL2‖ := by
    have hIV_eq : QPSobolev.toL2 hs0 IV_term =
        QPSobolev.chiTrunc α m (QPSobolev.l1L2Mul hs1
          (QPSobolev.chiTrunc α n (QPSobolev.derivOp α u))
          (QPSobolev.chiTrunc α n (QPSobolev.toL2 hs0 u) -
            QPSobolev.chiTrunc α m (QPSobolev.toL2 hs0 u))) := by
      have hcomm := QPSobolev.algebraMul_comm hs_alg
        (QPSobolev.chiTrunc α n u - QPSobolev.chiTrunc α m u) (QPSobolev.chiDerivOp α n u)
      ext k
      have hk := congrArg (fun z ↦ z.coeff k) hcomm
      simp only [IV_term, QPSobolev.toL2_coeff, QPSobolev.chiTrunc_coeff]
      split_ifs
      · rw [hk]; simp only [QPSobolev.algebraMul_coeff, QPSobolev.l1L2Mul_coeff]
        exact tsum_congr fun j ↦ by simp
      · rfl
    have hdu_norm : ‖QPSobolev.chiTrunc α n (QPSobolev.derivOp α u)‖ ≤ freqNorm α * B :=
      (QPSobolev.norm_chiTrunc_le α n _).trans ((QPSobolev.norm_derivOp_le α u).trans
        (mul_le_mul_of_nonneg_left hu (freqNorm_nonneg α)))
    have hsub_norm : ‖QPSobolev.chiTrunc α n (QPSobolev.toL2 hs0 u) -
          QPSobolev.chiTrunc α m (QPSobolev.toL2 hs0 u)‖ ≤
        (freqNorm α ^ s * μ ^ (s - 2)) * B :=
      (QPSobolev.norm_chiTrunc_sub_toL2_le_norm α hs0 hn0 hm0 u).trans
        (mul_le_mul (freqNorm_mul_max_inv_rpow_le α hn hm (by linarith : s - 2 ≤ s)) hu
          (norm_nonneg _)
          (mul_nonneg (Real.rpow_nonneg (freqNorm_nonneg α) _) (Real.rpow_nonneg hμ_pos.le _)))
    have hIV_norm : ‖QPSobolev.toL2 hs0 IV_term‖ ≤
        sobolevConst N (s - 1) * (freqNorm α * B) * ((freqNorm α ^ s * μ ^ (s - 2)) * B) := by
      rw [hIV_eq]
      exact (QPSobolev.norm_chiTrunc_le α m _).trans
        ((QPSobolev.norm_l1L2Mul_le hs1 _ _).trans
          (mul_le_mul (mul_le_mul_of_nonneg_left hdu_norm (sobolevConst_nonneg N (s - 1)))
            hsub_norm (norm_nonneg _)
            (mul_nonneg (sobolevConst_nonneg N (s - 1))
              (mul_nonneg (freqNorm_nonneg α) hB))))
    exact (real_inner_le_norm wL2 _).trans
      ((mul_le_mul_of_nonneg_left hIV_norm (norm_nonneg wL2)).trans_eq (by ring))
  -- Term V
  let P_s := QPSobolev.algebraMul hs_alg (QPSobolev.chiTrunc α n u) (QPSobolev.chiDerivOp α n u)
  let V_term := QPSobolev.chiTrunc α n P_s - QPSobolev.chiTrunc α m P_s
  have hV_bound : ⟪wL2, QPSobolev.toL2 hs0 V_term⟫_ℝ ≤
      algebraConst N (s - 1) * freqNorm α ^ (s - 1) * freqNorm α * B ^ 2 *
        μ ^ (s - 2) * ‖wL2‖ := by
    let P_s1 : QPSobolev N (s - 1) := QPSobolev.castLE (sub_le_self s zero_le_one) P_s
    have hP_s1_eq : P_s1 = QPSobolev.algebraMul hs1
        (QPSobolev.castLE (sub_le_self s zero_le_one) (QPSobolev.chiTrunc α n u))
        (QPSobolev.chiTrunc α n (QPSobolev.derivOp α u)) := by
      dsimp only [P_s1, P_s]
      rw [QPSobolev.castLE_algebraMul hs1 hs_alg, QPSobolev.castLE_chiDerivOp_eq]
    have hP_norm : ‖P_s1‖ ≤ algebraConst N (s - 1) * B * (freqNorm α * B) := by
      rw [hP_s1_eq]
      exact (QPSobolev.norm_algebraMul_le hs1 _ _).trans
        (mul_le_mul
          (mul_le_mul_of_nonneg_left
            ((QPSobolev.norm_castLE_le _ _).trans ((QPSobolev.norm_chiTrunc_le α n u).trans hu))
            (algebraConst_nonneg N (s - 1)))
          ((QPSobolev.norm_chiTrunc_le α n _).trans ((QPSobolev.norm_derivOp_le α u).trans
            (mul_le_mul_of_nonneg_left hu (freqNorm_nonneg α))))
          (norm_nonneg _)
          (mul_nonneg (algebraConst_nonneg N (s - 1)) hB))
    have hV_eq : QPSobolev.toL2 hs0 V_term =
        QPSobolev.chiTrunc α n (QPSobolev.toL2 (by linarith : 0 ≤ s - 1) P_s1) -
          QPSobolev.chiTrunc α m (QPSobolev.toL2 (by linarith : 0 ≤ s - 1) P_s1) := by
      ext k; simp [V_term, P_s1]
    have hV_norm : ‖QPSobolev.toL2 hs0 V_term‖ ≤
        (freqNorm α ^ (s - 1) * μ ^ (s - 2)) * (algebraConst N (s - 1) * B * (freqNorm α * B)) := by
      rw [hV_eq]
      exact (QPSobolev.norm_chiTrunc_sub_toL2_le_norm α (by linarith : 0 ≤ s - 1) hn0 hm0
        P_s1).trans
        (mul_le_mul (freqNorm_mul_max_inv_rpow_le α hn hm (by linarith : s - 2 ≤ s - 1))
          hP_norm (norm_nonneg _)
          (mul_nonneg (Real.rpow_nonneg (freqNorm_nonneg α) _) (Real.rpow_nonneg hμ_pos.le _)))
    exact (real_inner_le_norm wL2 _).trans
      ((mul_le_mul_of_nonneg_left hV_norm (norm_nonneg wL2)).trans_eq (by ring))
  -- Combine all six bounds
  have hnonlin_eq : regBONonlinear hs_alg α n u - regBONonlinear hs_alg α m v =
      I_term + II_term + III_term + IV_term + V_term :=
    regBONonlinear_sub_decomp hs_alg α n m u v
  change ⟪wL2, QPSobolev.toL2 hs0
    (regBOVectorField hs_alg α n u - regBOVectorField hs_alg α m v)⟫_ℝ ≤ _
  rw [hvfield, hnonlin_eq]
  simp only [map_add, inner_add_right]
  rw [l2CauchyRate_def, l2CauchyErrConst_def]
  linarith

/-- Differential $L^2_{qp}$ inner-product inequality along two regularized Benjamin-Ono solutions
on $[0, T]$ at cutoffs $n, m \ge 1$. -/
theorem inner_toL2_sub_regBOSolution_le {s : ℝ} (hN : 2 ≤ N) (hs : (N : ℝ) / 2 + 1 < s)
    (α : Fin N → ℝ) {n m T B : ℝ} (hn : 1 ≤ n) (hm : 1 ≤ m)
    {u v : ℝ → QPSobolev N s}
    (hbdd : ∀ t ∈ Set.Icc 0 T, ‖u t‖ ≤ B ∧ ‖v t‖ ≤ B) {t : ℝ} (ht : t ∈ Set.Icc 0 T) :
    ⟪QPSobolev.toL2 (QPSobolev.nonneg_of_div_two_lt (lt_trans (lt_add_one _) hs)) (u t - v t),
      QPSobolev.toL2 (QPSobolev.nonneg_of_div_two_lt (lt_trans (lt_add_one _) hs))
        (regBOVectorField (lt_trans (lt_add_one _) hs) α n (u t) -
          regBOVectorField (lt_trans (lt_add_one _) hs) α m (v t))⟫_ℝ ≤
      l2CauchyRate N s α B *
          ‖QPSobolev.toL2 (QPSobolev.nonneg_of_div_two_lt (lt_trans (lt_add_one _) hs))
            (u t - v t)‖ ^ 2 +
        l2CauchyErrConst N s α B * max (1 / n) (1 / m) ^ (s - 2) *
          ‖QPSobolev.toL2 (QPSobolev.nonneg_of_div_two_lt (lt_trans (lt_add_one _) hs))
            (u t - v t)‖ :=
  inner_toL2_sub_regBOVectorField_le hN hs α hn hm (hbdd t ht).1 (hbdd t ht).2

/-- Integrated $L^2_{qp}$ Cauchy bound on $[0, T]$ for solutions of the regularized Benjamin-Ono
equation with cutoffs $n, m \ge 1$ and arbitrary $H^s_{qp}$ initial data. -/
theorem norm_toL2_sub_regBOSolution_le {s : ℝ} (hN : 2 ≤ N) (hs : (N : ℝ) / 2 + 1 < s)
    (α : Fin N → ℝ) {n m T B : ℝ} (hn : 1 ≤ n) (hm : 1 ≤ m)
    {u_init v_init : QPSobolev N s} {u v : ℝ → QPSobolev N s}
    (hu : IsRegBOSolution (lt_trans (lt_add_one _) hs) α n u_init T u)
    (hv : IsRegBOSolution (lt_trans (lt_add_one _) hs) α m v_init T v)
    (hbdd : ∀ t ∈ Set.Icc 0 T, ‖u t‖ ≤ B ∧ ‖v t‖ ≤ B) :
    ∀ t ∈ Set.Icc 0 T,
      ‖QPSobolev.toL2 (QPSobolev.nonneg_of_div_two_lt (lt_trans (lt_add_one _) hs))
          (u t - v t)‖ ≤
        l2CauchyConst N s α B T *
          (max (1 / n) (1 / m) ^ (s - 2) +
            ‖QPSobolev.toL2 (QPSobolev.nonneg_of_div_two_lt (lt_trans (lt_add_one _) hs))
              (u_init - v_init)‖) := by
  intro t ht
  have hT0 : 0 ≤ T := ht.1.trans ht.2
  have hB : 0 ≤ B := (norm_nonneg (u t)).trans (hbdd t ht).1
  let hs_alg : (N : ℝ) / 2 < s := lt_trans (lt_add_one _) hs
  let hs0 : 0 ≤ s := QPSobolev.nonneg_of_div_two_lt hs_alg
  let L := QPSobolev.toL2 (N := N) hs0
  let f : ℝ → QPSobolev N 0 := fun τ ↦ L (u τ - v τ)
  let f' : ℝ → QPSobolev N 0 :=
    fun τ ↦ L (regBOVectorField hs_alg α n (u τ) - regBOVectorField hs_alg α m (v τ))
  have hf_deriv : ∀ τ ∈ Set.Icc 0 T, HasDerivWithinAt f (f' τ) (Set.Icc 0 T) τ := fun τ hτ ↦ by
    have hsub := (hu.hasDerivWithinAt hτ).sub (hv.hasDerivWithinAt hτ)
    exact L.hasFDerivAt.comp_hasDerivWithinAt τ hsub
  have hμ_pos : 0 < max (1 / n) (1 / m) := (max_inv_pos_and_le_one hn hm).1
  let K := l2CauchyRate N s α B
  let E := l2CauchyErrConst N s α B * max (1 / n) (1 / m) ^ (s - 2)
  have hK : 0 ≤ K := l2CauchyRate_nonneg hB
  have hE : 0 ≤ E := mul_nonneg (l2CauchyErrConst_nonneg hB) (Real.rpow_nonneg hμ_pos.le _)
  have hgron := norm_le_add_mul_exp_of_inner_le hK hE hf_deriv
    (fun τ hτ ↦ inner_toL2_sub_regBOVectorField_le hN hs α hn hm (hbdd τ hτ).1 (hbdd τ hτ).2)
    t ht
  have hf0 : f 0 = L (u_init - v_init) := by dsimp [f]; rw [hu.init, hv.init]
  rw [hf0] at hgron
  have hexp_le : Real.exp (K * t) ≤ Real.exp (K * T) :=
    Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left ht.2 hK)
  have hEt_le : E * t ≤ l2CauchyErrConst N s α B * T * max (1 / n) (1 / m) ^ (s - 2) := by
    calc E * t ≤ E * T := mul_le_mul_of_nonneg_left ht.2 hE
      _ = l2CauchyErrConst N s α B * T * max (1 / n) (1 / m) ^ (s - 2) := by dsimp [E]; ring
  have hsum_le : ‖L (u_init - v_init)‖ + E * t ≤
      max 1 (l2CauchyErrConst N s α B * T) *
        (max (1 / n) (1 / m) ^ (s - 2) + ‖L (u_init - v_init)‖) := by
    have h1 : ‖L (u_init - v_init)‖ ≤
        max 1 (l2CauchyErrConst N s α B * T) * ‖L (u_init - v_init)‖ :=
      le_mul_of_one_le_left (norm_nonneg _) (le_max_left _ _)
    have h2 : l2CauchyErrConst N s α B * T * max (1 / n) (1 / m) ^ (s - 2) ≤
        max 1 (l2CauchyErrConst N s α B * T) * max (1 / n) (1 / m) ^ (s - 2) :=
      mul_le_mul_of_nonneg_right (le_max_right _ _) (Real.rpow_nonneg hμ_pos.le _)
    linarith
  calc ‖f t‖
      ≤ (‖L (u_init - v_init)‖ + E * t) * Real.exp (K * t) := hgron
    _ ≤ (max 1 (l2CauchyErrConst N s α B * T) *
          (max (1 / n) (1 / m) ^ (s - 2) + ‖L (u_init - v_init)‖)) * Real.exp (K * T) :=
        mul_le_mul hsum_le hexp_le (Real.exp_nonneg _)
          (mul_nonneg (le_trans zero_le_one (le_max_left _ _))
            (add_nonneg (Real.rpow_nonneg hμ_pos.le _) (norm_nonneg _)))
    _ = l2CauchyConst N s α B T *
          (max (1 / n) (1 / m) ^ (s - 2) + ‖L (u_init - v_init)‖) := by
        rw [l2CauchyConst_def]; ring

/-- Specialization of `norm_toL2_sub_regBOSolution_le` to Bona–Smith regularized initial data
$(u_0)_{\delta_1}$ and $(u_0)_{\delta_2}$. -/
theorem norm_toL2_sub_regBOSolution_dataReg_le {s : ℝ} (hN : 2 ≤ N) (hs : (N : ℝ) / 2 + 1 < s)
    (α : Fin N → ℝ) {n m δ₁ δ₂ T B : ℝ} (hn : 1 ≤ n) (hm : 1 ≤ m)
    (u₀ : QPSobolev N s) {u v : ℝ → QPSobolev N s}
    (hu : IsRegBOSolution (lt_trans (lt_add_one _) hs) α n (QPSobolev.dataReg δ₁ u₀) T u)
    (hv : IsRegBOSolution (lt_trans (lt_add_one _) hs) α m (QPSobolev.dataReg δ₂ u₀) T v)
    (hbdd : ∀ t ∈ Set.Icc 0 T, ‖u t‖ ≤ B ∧ ‖v t‖ ≤ B) :
    ∀ t ∈ Set.Icc 0 T,
      ‖QPSobolev.toL2 (QPSobolev.nonneg_of_div_two_lt (lt_trans (lt_add_one _) hs))
          (u t - v t)‖ ≤
        l2CauchyConst N s α B T *
          (max (1 / n) (1 / m) ^ (s - 2) +
            ‖QPSobolev.toL2 (QPSobolev.nonneg_of_div_two_lt (lt_trans (lt_add_one _) hs))
              (QPSobolev.dataReg δ₁ u₀ - QPSobolev.dataReg δ₂ u₀)‖) :=
  norm_toL2_sub_regBOSolution_le hN hs α hn hm hu hv hbdd

end L2CauchyEstimate

/-! ### Lower-Order Interpolation Bound (`\eqref{lowerInterp}`) -/

section LowerInterpolation

variable {N : ℕ}

private lemma self_le_rpow_of_le_one {x θ : ℝ} (hx0 : 0 ≤ x) (hx1 : x ≤ 1)
    (hθ0 : 0 < θ) (hθ1 : θ ≤ 1) : x ≤ x ^ θ := by
  rcases eq_or_lt_of_le hx0 with rfl | hx_pos
  · simp [Real.zero_rpow hθ0.ne']
  · simpa [Real.rpow_one] using Real.rpow_le_rpow_of_exponent_ge hx_pos hx1 hθ1

private lemma add_rpow_le {a b θ : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b)
    (hθ0 : 0 < θ) (hθ1 : θ ≤ 1) : (a + b) ^ θ ≤ a ^ θ + b ^ θ := by
  by_cases hab0 : a + b = 0
  · have ha0 : a = 0 := by linarith
    have hb0 : b = 0 := by linarith
    subst ha0 hb0
    simp [Real.zero_rpow hθ0.ne']
  · have hab_pos : 0 < a + b := lt_of_le_of_ne (add_nonneg ha hb) (Ne.symm hab0)
    have h1 : a / (a + b) ≤ (a / (a + b)) ^ θ :=
      self_le_rpow_of_le_one (div_nonneg ha hab_pos.le)
        ((div_le_one hab_pos).mpr (le_add_of_nonneg_right hb)) hθ0 hθ1
    have h2 : b / (a + b) ≤ (b / (a + b)) ^ θ :=
      self_le_rpow_of_le_one (div_nonneg hb hab_pos.le)
        ((div_le_one hab_pos).mpr (le_add_of_nonneg_left ha)) hθ0 hθ1
    have hsum : 1 ≤ (a ^ θ + b ^ θ) / (a + b) ^ θ := by
      calc (1 : ℝ) = a / (a + b) + b / (a + b) := by field_simp [hab_pos.ne']
        _ ≤ (a / (a + b)) ^ θ + (b / (a + b)) ^ θ := add_le_add h1 h2
        _ = (a ^ θ + b ^ θ) / (a + b) ^ θ := by
            rw [Real.div_rpow ha hab_pos.le, Real.div_rpow hb hab_pos.le, add_div]
    exact (le_div_iff₀ (Real.rpow_pos_of_pos hab_pos θ)).mp hsum |>.trans_eq' (one_mul _)

/-- Constant $(2 B)^{(s - 1) / s} C_{L^2}^{1 / s}$ in the $H^{s - 1}_{qp}$ interpolation Cauchy
bound. -/
def lowerInterpConst (N : ℕ) (s : ℝ) (α : Fin N → ℝ) (B T : ℝ) : ℝ :=
  (2 * B) ^ ((s - 1) / s) * l2CauchyConst N s α B T ^ (1 / s)

lemma lowerInterpConst_def (N : ℕ) (s : ℝ) (α : Fin N → ℝ) (B T : ℝ) :
    lowerInterpConst N s α B T =
      (2 * B) ^ ((s - 1) / s) * l2CauchyConst N s α B T ^ (1 / s) := by rfl

lemma lowerInterpConst_nonneg {N : ℕ} {s : ℝ} {α : Fin N → ℝ} {B T : ℝ} (hB : 0 ≤ B) :
    0 ≤ lowerInterpConst N s α B T := by
  rw [lowerInterpConst_def]
  exact mul_nonneg (Real.rpow_nonneg (by linarith) _)
    (Real.rpow_nonneg (l2CauchyConst_nonneg N s α B T) _)

/-- Lower-order $H^{s - 1}_{qp}$ Cauchy bound via Sobolev interpolation between $H^s_{qp}$ and
$L^2_{qp}$ for regularized Benjamin-Ono solutions on $[0, T]$. -/
theorem norm_sub_one_regBOSolution_le {s : ℝ} (hN : 2 ≤ N) (hs : (N : ℝ) / 2 + 1 < s)
    (α : Fin N → ℝ) {n m T B : ℝ} (hn : 1 ≤ n) (hm : 1 ≤ m)
    {u_init v_init : QPSobolev N s} {u v : ℝ → QPSobolev N s}
    (hu : IsRegBOSolution (lt_trans (lt_add_one _) hs) α n u_init T u)
    (hv : IsRegBOSolution (lt_trans (lt_add_one _) hs) α m v_init T v)
    (hbdd : ∀ t ∈ Set.Icc 0 T, ‖u t‖ ≤ B ∧ ‖v t‖ ≤ B) :
    ∀ t ∈ Set.Icc 0 T,
      ‖QPSobolev.castLE (sub_le_self s zero_le_one) (u t - v t)‖ ≤
        lowerInterpConst N s α B T *
          (max (1 / n) (1 / m) ^ ((s - 2) / s) +
            ‖QPSobolev.toL2 (QPSobolev.nonneg_of_div_two_lt (lt_trans (lt_add_one _) hs))
              (u_init - v_init)‖ ^ (1 / s)) := by
  intro t ht
  have hs_two : 2 < s := two_lt_of_two_le_of_div_two_add_one_lt hN hs
  have hs_pos : 0 < s := by linarith
  have hB : 0 ≤ B := (norm_nonneg (u t)).trans (hbdd t ht).1
  let hs_alg : (N : ℝ) / 2 < s := lt_trans (lt_add_one _) hs
  let hs0 : 0 ≤ s := QPSobolev.nonneg_of_div_two_lt hs_alg
  let w := u t - v t
  have hw_Hs : ‖w‖ ≤ 2 * B :=
    (norm_sub_le (u t) (v t)).trans (by linarith [(hbdd t ht).1, (hbdd t ht).2])
  have hinterp := QPSobolev.norm_castLE_interpolation (by linarith : 0 ≤ s - 1)
    (sub_le_self s zero_le_one) hs_pos w
  have hexp_eq : 1 - (s - 1) / s = 1 / s := by field_simp [hs_pos.ne']; ring
  rw [hexp_eq] at hinterp
  have h1 : ‖w‖ ^ ((s - 1) / s) ≤ (2 * B) ^ ((s - 1) / s) :=
    Real.rpow_le_rpow (norm_nonneg w) hw_Hs (div_nonneg (by linarith) hs_pos.le)
  have hL2 := norm_toL2_sub_regBOSolution_le hN hs α hn hm hu hv hbdd t ht
  have hμ_pos : 0 < max (1 / n) (1 / m) := (max_inv_pos_and_le_one hn hm).1
  have hθ0 : 0 < 1 / s := one_div_pos.mpr hs_pos
  have hθ1 : 1 / s ≤ 1 := (div_le_one hs_pos).mpr (by linarith)
  have h2 : ‖QPSobolev.toL2 hs0 w‖ ^ (1 / s) ≤
      l2CauchyConst N s α B T ^ (1 / s) *
        (max (1 / n) (1 / m) ^ ((s - 2) / s) +
          ‖QPSobolev.toL2 hs0 (u_init - v_init)‖ ^ (1 / s)) := by
    calc ‖QPSobolev.toL2 hs0 w‖ ^ (1 / s)
        ≤ (l2CauchyConst N s α B T *
            (max (1 / n) (1 / m) ^ (s - 2) + ‖QPSobolev.toL2 hs0 (u_init - v_init)‖)) ^
            (1 / s) := Real.rpow_le_rpow (norm_nonneg _) hL2 hθ0.le
      _ = l2CauchyConst N s α B T ^ (1 / s) *
            (max (1 / n) (1 / m) ^ (s - 2) + ‖QPSobolev.toL2 hs0 (u_init - v_init)‖) ^
            (1 / s) := Real.mul_rpow (l2CauchyConst_nonneg N s α B T)
              (add_nonneg (Real.rpow_nonneg hμ_pos.le _) (norm_nonneg _))
      _ ≤ l2CauchyConst N s α B T ^ (1 / s) *
            ((max (1 / n) (1 / m) ^ (s - 2)) ^ (1 / s) +
              ‖QPSobolev.toL2 hs0 (u_init - v_init)‖ ^ (1 / s)) :=
            mul_le_mul_of_nonneg_left
              (add_rpow_le (Real.rpow_nonneg hμ_pos.le _) (norm_nonneg _) hθ0 hθ1)
              (Real.rpow_nonneg (l2CauchyConst_nonneg N s α B T) _)
      _ = l2CauchyConst N s α B T ^ (1 / s) *
            (max (1 / n) (1 / m) ^ ((s - 2) / s) +
              ‖QPSobolev.toL2 hs0 (u_init - v_init)‖ ^ (1 / s)) := by
            rw [← Real.rpow_mul hμ_pos.le, mul_one_div]
  exact hinterp.trans ((mul_le_mul h1 h2 (Real.rpow_nonneg (norm_nonneg _) _)
    (Real.rpow_nonneg (by linarith) _)).trans_eq (by rw [lowerInterpConst_def]; ring))

end LowerInterpolation

end Papers.arxiv_2412_12457

end
