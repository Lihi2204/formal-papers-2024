module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Sultan Aitzhan, David M. Ambrose, "Local
   well-posedness of the Benjamin-Ono equation with spatially quasiperiodic data",
   arXiv:2412.12457, https://arxiv.org/abs/2412.12457. Original paper copyright (c) 2024 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md. -/

public import Papers.arxiv_2412_12457.CauchyEstimates
public import Papers.arxiv_2412_12457.RefinedBounds

/-!
# High-Order $H^s_{qp}$ Cauchy Estimates

This module formalizes the $H^s_{qp}$ Cauchy estimate from Section
3.4 of Aitzhan–Ambrose (`arXiv:2412.12457v1`). Cauchy-like bounds,
the `\eqref{linearCauchyBound}` refutation, and continuity in initial data
are proved in `CauchyLikeBounds.lean`.

## Source correspondence

Formalizes Section 3.4 (Proposition `\label{HsCauchyEstimate}`, `\eqref{cond1}`, `\eqref{cond2}`,
lines 1182–1422) of Aitzhan–Ambrose, `arXiv:2412.12457v1` (2024-12-16).

## Formalization Notes

In Proposition `\label{HsCauchyEstimate}` (Term IV, `L1355`), the bound is written with
$\delta_2$; the actual estimate depends only on $\delta_1$ via $u = u_{n, \delta_1}$.
-/

public section

open Filter Metric Set
open scoped InnerProductSpace Topology

noncomputable section

namespace Papers.arxiv_2412_12457

/-! ### Regularization-Cutoff Scaling Parameters (`\eqref{cond1}`–`\eqref{cond2}`) -/

section ScalingParameters

/-- Canonical exponent parameter $\varepsilon(s) = \frac{5}{6} \frac{s - 2}{s}$ lying strictly
inside the admissible interval $\bigl(\frac{2}{3}\frac{s - 2}{s}, \frac{s - 2}{s}\bigr)$ for
$s > 2$. -/
def defaultEps (s : ℝ) : ℝ := (5 / 6 : ℝ) * ((s - 2) / s)

lemma defaultEps_def (s : ℝ) : defaultEps s = (5 / 6 : ℝ) * ((s - 2) / s) := by rfl

lemma defaultEps_mem_Ioo {s : ℝ} (hs : 2 < s) :
    defaultEps s ∈ Ioo ((2 / 3 : ℝ) * ((s - 2) / s)) ((s - 2) / s) := by
  have hpos : 0 < (s - 2) / s := div_pos (by linarith) (by linarith)
  rw [defaultEps_def, mem_Ioo]
  constructor <;> nlinarith

lemma defaultEps_pos {s : ℝ} (hs : 2 < s) : 0 < defaultEps s := by
  have hmem := defaultEps_mem_Ioo hs
  have hpos : 0 < (s - 2) / s := div_pos (by linarith) (by linarith)
  linarith [hmem.1]

/-- Frequency cutoff $n(s, \varepsilon, \delta) = \delta^{((s - 2) / s - \varepsilon)^{-1}}$
matching the saturation threshold $\delta = n^{(s - 2) / s - \varepsilon}$. -/
def nRegParam (s ε δ : ℝ) : ℝ := δ ^ (((s - 2) / s - ε)⁻¹)

lemma nRegParam_def (s ε δ : ℝ) : nRegParam s ε δ = δ ^ (((s - 2) / s - ε)⁻¹) := by rfl

lemma one_le_nRegParam {s ε δ : ℝ} (hε : ε < (s - 2) / s) (hδ : 1 ≤ δ) :
    1 ≤ nRegParam s ε δ := by
  rw [nRegParam_def]
  exact Real.one_le_rpow hδ (inv_nonneg.mpr (sub_nonneg.mpr hε.le))

lemma nRegParam_mono {s ε δ₁ δ₂ : ℝ} (hε : ε < (s - 2) / s) (hδ₁ : 0 ≤ δ₁) (hδ : δ₁ ≤ δ₂) :
    nRegParam s ε δ₁ ≤ nRegParam s ε δ₂ := by
  rw [nRegParam_def, nRegParam_def]
  exact Real.rpow_le_rpow hδ₁ hδ (inv_nonneg.mpr (sub_nonneg.mpr hε.le))

lemma nRegParam_rpow_eq {s ε δ : ℝ} (hε : ε < (s - 2) / s) (hδ : 0 ≤ δ) :
    nRegParam s ε δ ^ ((s - 2) / s - ε) = δ := by
  rw [nRegParam_def, ← Real.rpow_mul hδ, inv_mul_cancel₀ (sub_ne_zero.mpr hε.ne'),
    Real.rpow_one]

end ScalingParameters

/-! ### High-Order $H^s_{qp}$ Cauchy Estimate -/

section HsCauchyEstimate

variable {N : ℕ}

private lemma two_lt_of_hs {s : ℝ} (hN : 2 ≤ N) (hs : (N : ℝ) / 2 + 1 < s) : 2 < s := by
  have hN2 : (2 : ℝ) ≤ (N : ℝ) := by exact_mod_cast hN
  linarith

private lemma max_inv_eq_left {n m : ℝ} (hn : 0 < n) (hnm : n ≤ m) :
    max (1 / n) (1 / m) = 1 / n :=
  max_eq_left (one_div_le_one_div_of_le hn hnm)

private lemma norm_castLE_congr {s₁ s₁' s₂ : ℝ} (hs : s₁ = s₁') (h1 : s₁ ≤ s₂) (h2 : s₁' ≤ s₂)
    (u : QPSobolev N s₂) :
    ‖QPSobolev.castLE h1 u‖ = ‖QPSobolev.castLE h2 u‖ := by
  subst hs; rfl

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

/-- Exponential Grönwall growth rate in the $H^s_{qp}$ Cauchy differential inequality. -/
def hsCauchyRate (N : ℕ) (s : ℝ) (α : Fin N → ℝ) (B : ℝ) : ℝ :=
  (4 * fracLeibnizConst N s (s - 1) * (2 : ℝ) ^ (s / 2) +
    (1 / 2 : ℝ) * sobolevConst N (s - 1)) * freqNorm α * B

lemma hsCauchyRate_def (N : ℕ) (s : ℝ) (α : Fin N → ℝ) (B : ℝ) :
    hsCauchyRate N s α B =
      (4 * fracLeibnizConst N s (s - 1) * (2 : ℝ) ^ (s / 2) +
        (1 / 2 : ℝ) * sobolevConst N (s - 1)) * freqNorm α * B := by rfl

lemma hsCauchyRate_nonneg {N : ℕ} {s : ℝ} {α : Fin N → ℝ} {B : ℝ} (hB : 0 ≤ B) :
    0 ≤ hsCauchyRate N s α B := by
  rw [hsCauchyRate_def]
  have hf := fracLeibnizConst_nonneg N s (s - 1)
  have hs := sobolevConst_nonneg N (s - 1)
  have ha := freqNorm_nonneg α
  have h2 : 0 ≤ (2 : ℝ) ^ (s / 2) := Real.rpow_nonneg zero_le_two _
  positivity

/-- Commutator prefactor multiplying $\|w\|_{L^2_{qp}} \|D^s_x w\|_{L^2_{qp}}$ in the $H^s_{qp}$
Cauchy differential inequality. -/
def hsCauchyCommRate (N : ℕ) (s : ℝ) (α : Fin N → ℝ) (B : ℝ) : ℝ :=
  4 * fracLeibnizConst N s (s - 1) * (2 : ℝ) ^ (s / 2) * freqNorm α * B

lemma hsCauchyCommRate_def (N : ℕ) (s : ℝ) (α : Fin N → ℝ) (B : ℝ) :
    hsCauchyCommRate N s α B =
      4 * fracLeibnizConst N s (s - 1) * (2 : ℝ) ^ (s / 2) * freqNorm α * B := by rfl

lemma hsCauchyCommRate_nonneg {N : ℕ} {s : ℝ} {α : Fin N → ℝ} {B : ℝ} (hB : 0 ≤ B) :
    0 ≤ hsCauchyCommRate N s α B := by
  rw [hsCauchyCommRate_def]
  have hf := fracLeibnizConst_nonneg N s (s - 1)
  have ha := freqNorm_nonneg α
  have h2 : 0 ≤ (2 : ℝ) ^ (s / 2) := Real.rpow_nonneg zero_le_two _
  positivity

/-- Truncation error prefactor multiplying $n^{-1} \|D^s_x w\|_{L^2_{qp}}$ in the $H^s_{qp}$
Cauchy differential inequality. -/
def hsCauchyErrPrefactor (N : ℕ) (s : ℝ) (α : Fin N → ℝ) (B B₁ B₂ B₃ : ℝ) : ℝ :=
  freqNorm α ^ 3 * B₃ +
    (4 * fracLeibnizConst N s (s - 1) * B * B₁ +
      sobolevConst N (s - 1) * B * (B₁ + B₂) +
      algebraConst N (s + 1) * B₁ * B₂) * freqNorm α ^ 2

lemma hsCauchyErrPrefactor_def (N : ℕ) (s : ℝ) (α : Fin N → ℝ) (B B₁ B₂ B₃ : ℝ) :
    hsCauchyErrPrefactor N s α B B₁ B₂ B₃ =
      freqNorm α ^ 3 * B₃ +
        (4 * fracLeibnizConst N s (s - 1) * B * B₁ +
          sobolevConst N (s - 1) * B * (B₁ + B₂) +
          algebraConst N (s + 1) * B₁ * B₂) * freqNorm α ^ 2 := by rfl

lemma hsCauchyErrPrefactor_nonneg {N : ℕ} {s : ℝ} {α : Fin N → ℝ} {B B₁ B₂ B₃ : ℝ}
    (hB : 0 ≤ B) (hB₁ : 0 ≤ B₁) (hB₂ : 0 ≤ B₂) (hB₃ : 0 ≤ B₃) :
    0 ≤ hsCauchyErrPrefactor N s α B B₁ B₂ B₃ := by
  rw [hsCauchyErrPrefactor_def]
  have hf := fracLeibnizConst_nonneg N s (s - 1)
  have hs := sobolevConst_nonneg N (s - 1)
  have halg := algebraConst_nonneg N (s + 1)
  have ha := freqNorm_nonneg α
  positivity

private lemma norm_fracDerivL2_chiDerivOp_le {s : ℝ} (hs : (N : ℝ) / 2 + 1 < s)
    (α : Fin N → ℝ) (n : ℝ) {u : QPSobolev N s} {u₁ : QPSobolev N (s + 1)}
    (hu₁ : QPSobolev.castLE (by linarith : s ≤ s + 1) u₁ = u) :
    ‖QPSobolev.fracDerivL2
        (QPSobolev.nonneg_of_div_two_lt (lt_trans (lt_add_one _) hs))
        (QPSobolev.chiDerivOp α n u)‖ ≤ freqNorm α * ‖u₁‖ := by
  let hs_nn := QPSobolev.nonneg_of_div_two_lt (lt_trans (lt_add_one _) hs)
  let du₁ : QPSobolev N s := QPSobolev.castLE (by linarith : s ≤ s + 1 - 1) (QPSobolev.derivOp α u₁)
  have heq : QPSobolev.fracDerivL2 hs_nn (QPSobolev.chiDerivOp α n u) =
      QPSobolev.chiTrunc α n (QPSobolev.fracDerivL2 hs_nn du₁) := by
    ext k
    have hk := congrArg (fun z : QPSobolev N s ↦ z.coeff k) hu₁
    simp only [QPSobolev.castLE_coeff] at hk
    simp only [QPSobolev.fracDerivL2_coeff, QPSobolev.chiDerivOp_coeff, QPSobolev.chiTrunc_coeff,
      du₁, QPSobolev.castLE_coeff, QPSobolev.derivOp_coeff, ← hk]
    split_ifs <;> ring
  rw [heq]
  exact (QPSobolev.norm_chiTrunc_le α n _).trans
    ((QPSobolev.norm_fracDerivL2_le hs_nn du₁).trans
      ((QPSobolev.norm_castLE_le _ _).trans (QPSobolev.norm_derivOp_le α u₁)))

private lemma norm_comm_sub_one_mul_le {s : ℝ} (hs : (N : ℝ) / 2 + 1 < s) (α : Fin N → ℝ)
    (n : ℝ) (f g : QPSobolev N s) {Bf Bg : ℝ} (hf : ‖f‖ ≤ Bf) (hg : ‖g‖ ≤ Bg) :
    ‖QPSobolev.fracLeibnizComm_sub_one hs (QPSobolev.chiTrunc α n f)
        (QPSobolev.derivOp α (QPSobolev.chiTrunc α n g))‖ ≤
      2 * fracLeibnizConst N s (s - 1) * freqNorm α * Bf * Bg := by
  have hle := QPSobolev.norm_fracLeibnizComm_sub_one_le hs (QPSobolev.chiTrunc α n f)
    (QPSobolev.derivOp α (QPSobolev.chiTrunc α n g))
  have hf' : ‖QPSobolev.chiTrunc α n f‖ ≤ Bf := (QPSobolev.norm_chiTrunc_le α n f).trans hf
  have hg' : ‖QPSobolev.derivOp α (QPSobolev.chiTrunc α n g)‖ ≤ freqNorm α * Bg :=
    (QPSobolev.norm_derivOp_le α _).trans
      (mul_le_mul_of_nonneg_left ((QPSobolev.norm_chiTrunc_le α n g).trans hg)
        (freqNorm_nonneg α))
  have hB : 0 ≤ Bf := (norm_nonneg f).trans hf
  have hfc : 0 ≤ 2 * fracLeibnizConst N s (s - 1) :=
    mul_nonneg zero_le_two (fracLeibnizConst_nonneg N s (s - 1))
  refine hle.trans ?_
  calc 2 * fracLeibnizConst N s (s - 1) * ‖QPSobolev.chiTrunc α n f‖ *
        ‖QPSobolev.derivOp α (QPSobolev.chiTrunc α n g)‖
      ≤ 2 * fracLeibnizConst N s (s - 1) * Bf * (freqNorm α * Bg) :=
        mul_le_mul (mul_le_mul_of_nonneg_left hf' hfc) hg' (norm_nonneg _)
          (mul_nonneg hfc hB)
    _ = 2 * fracLeibnizConst N s (s - 1) * freqNorm α * Bf * Bg := by ring

/-- Static $H^s_{qp}$ inner-product differential bound for the difference of regularized
Benjamin–Ono vector fields at cutoffs $1 \le n \le m$, using higher-regularity lift bounds
$B_1, B_2, B_3$ on $u$ in $H^{s+1}_{qp}$, $H^{s+2}_{qp}$, and $H^{s+3}_{qp}$. -/
theorem inner_fracDerivL2_sub_regBOVectorField_le {s : ℝ} (hN : 2 ≤ N)
    (hs : (N : ℝ) / 2 + 1 < s) (α : Fin N → ℝ) {n m B B₁ B₂ B₃ : ℝ} (hn : 1 ≤ n)
    (hnm : n ≤ m) {u v : QPSobolev N s} (hu : ‖u‖ ≤ B) (hv : ‖v‖ ≤ B)
    {u_lift : QPSobolev N (s + 3)}
    (hu_lift : QPSobolev.castLE (by linarith : s ≤ s + 3) u_lift = u)
    (hu₁ : ‖QPSobolev.castLE (by linarith : s + 1 ≤ s + 3) u_lift‖ ≤ B₁)
    (hu₂ : ‖QPSobolev.castLE (by linarith : s + 2 ≤ s + 3) u_lift‖ ≤ B₂)
    (hu₃ : ‖u_lift‖ ≤ B₃) :
    ⟪QPSobolev.fracDerivL2 (QPSobolev.nonneg_of_div_two_lt (lt_trans (lt_add_one _) hs))
        (u - v),
      QPSobolev.fracDerivL2 (QPSobolev.nonneg_of_div_two_lt (lt_trans (lt_add_one _) hs))
        (regBOVectorField (lt_trans (lt_add_one _) hs) α n u -
          regBOVectorField (lt_trans (lt_add_one _) hs) α m v)⟫_ℝ ≤
      hsCauchyRate N s α B *
          ‖QPSobolev.fracDerivL2 (QPSobolev.nonneg_of_div_two_lt (lt_trans (lt_add_one _) hs))
            (u - v)‖ ^ 2 +
        (hsCauchyCommRate N s α B *
            ‖QPSobolev.toL2 (QPSobolev.nonneg_of_div_two_lt (lt_trans (lt_add_one _) hs))
              (u - v)‖ +
          sobolevConst N (s - 1) * freqNorm α * B₁ *
            ‖QPSobolev.castLE (sub_le_self s zero_le_one) (u - v)‖ +
          hsCauchyErrPrefactor N s α B B₁ B₂ B₃ * (1 / n)) *
        ‖QPSobolev.fracDerivL2 (QPSobolev.nonneg_of_div_two_lt (lt_trans (lt_add_one _) hs))
          (u - v)‖ := by
  have hs_two : 2 < s := two_lt_of_hs hN hs
  have hs_gt1 : 1 < s := by linarith
  have hn0 : 0 < n := lt_of_lt_of_le zero_lt_one hn
  have hm0 : 0 < m := lt_of_lt_of_le hn0 hnm
  have hmax : max (1 / n) (1 / m) = 1 / n := max_inv_eq_left hn0 hnm
  have hB : 0 ≤ B := (norm_nonneg u).trans hu
  have hB₁ : 0 ≤ B₁ := (norm_nonneg _).trans hu₁
  have hB₂ : 0 ≤ B₂ := (norm_nonneg _).trans hu₂
  have ha : 0 ≤ freqNorm α := freqNorm_nonneg α
  let hs_alg : (N : ℝ) / 2 < s := lt_trans (lt_add_one _) hs
  let hs1 : (N : ℝ) / 2 < s - 1 := lt_sub_iff_add_lt.mpr hs
  let hs_nn : 0 ≤ s := QPSobolev.nonneg_of_div_two_lt hs_alg
  let D := QPSobolev.fracDerivL2 (N := N) hs_nn
  let L := QPSobolev.toL2 (N := N) hs_nn
  let w : QPSobolev N s := u - v
  let Dw := D w
  let Lw := L w
  let Dw_m := D (QPSobolev.chiTrunc α m w)
  let u₁ := QPSobolev.castLE (by linarith : s + 1 ≤ s + 3) u_lift
  let u₂ := QPSobolev.castLE (by linarith : s + 2 ≤ s + 3) u_lift
  have hu₁_cast : QPSobolev.castLE (by linarith : s ≤ s + 1) u₁ = u := by
    rw [← hu_lift]; ext k; simp [u₁]
  have hu₂_cast : QPSobolev.castLE (by linarith : s ≤ s + 2) u₂ = u := by
    rw [← hu_lift]; ext k; simp [u₂]
  have hDw_m_le : ‖Dw_m‖ ≤ ‖Dw‖ := by
    rw [show Dw_m = QPSobolev.chiTrunc α m Dw from by ext k; simp [Dw_m, Dw, D]]
    exact QPSobolev.norm_chiTrunc_le α m Dw
  have hw_split : ‖w‖ ≤ (2 : ℝ) ^ (s / 2) * (‖Lw‖ + ‖Dw‖) :=
    QPSobolev.norm_le_toL2_add_fracDerivL2 hs_nn w
  have hvfield : regBOVectorField hs_alg α n u - regBOVectorField hs_alg α m v =
      (regBONonlinear hs_alg α n u - regBONonlinear hs_alg α m v) +
        (QPSobolev.chiHilbertDeriv2Op α n u - QPSobolev.chiHilbertDeriv2Op α m v) := by
    rw [regBOVectorField_def, regBOVectorField_def]; abel
  -- Linear term
  have hlin_bound : ⟪Dw, D (QPSobolev.chiHilbertDeriv2Op α n u -
        QPSobolev.chiHilbertDeriv2Op α m v)⟫_ℝ ≤ freqNorm α ^ 3 * B₃ * (1 / n) * ‖Dw‖ := by
    let z : QPSobolev N 1 :=
      QPSobolev.castLE (by linarith : 1 ≤ s + 3 - 2 - s)
        (QPSobolev.fracDerivOp s hs_nn (boLinear α u_lift))
    have hz_norm : ‖z‖ ≤ freqNorm α ^ 2 * B₃ := by
      calc ‖z‖ ≤ ‖QPSobolev.fracDerivOp s hs_nn (boLinear α u_lift)‖ :=
            QPSobolev.norm_castLE_le _ _
        _ ≤ ‖boLinear α u_lift‖ := QPSobolev.norm_fracDerivOp_le s hs_nn _
        _ ≤ freqNorm α ^ 2 * ‖u_lift‖ := by
            rw [boLinear_def]
            exact (QPSobolev.norm_hilbertTransform_le α _).trans
              (QPSobolev.norm_deriv2Op_le α u_lift)
        _ ≤ freqNorm α ^ 2 * B₃ := mul_le_mul_of_nonneg_left hu₃ (sq_nonneg _)
    have hlin_eq : D (QPSobolev.chiHilbertDeriv2Op α n u -
          QPSobolev.chiHilbertDeriv2Op α m v) =
        QPSobolev.chiHilbertDeriv2Op α m Dw +
          (QPSobolev.chiTrunc α n (QPSobolev.toL2 zero_le_one z) -
            QPSobolev.chiTrunc α m (QPSobolev.toL2 zero_le_one z)) := by
      ext k
      have hk := congrArg (fun q : QPSobolev N s ↦ q.coeff k) hu_lift
      simp only [QPSobolev.castLE_coeff] at hk
      simp only [map_sub, QPSobolev.fracDerivL2_coeff, QPSobolev.chiHilbertDeriv2Op_coeff,
        QPSobolev.add_coeff, QPSobolev.sub_coeff, QPSobolev.chiTrunc_coeff,
        QPSobolev.toL2_coeff, z, QPSobolev.castLE_coeff, QPSobolev.fracDerivOp_coeff,
        boLinear_def, QPSobolev.hilbertTransform_coeff, QPSobolev.deriv2Op_coeff, D, Dw, w]
      rw [hk]
      have hi2 : (Complex.I * (freqDot α k : ℂ)) ^ 2 = -((freqDot α k : ℂ) ^ 2) := by
        rw [mul_pow, Complex.I_sq]; ring
      rw [hi2]
      split_ifs <;> ring
    have hzero : ⟪Dw, QPSobolev.chiHilbertDeriv2Op α m Dw⟫_ℝ = 0 := by
      rw [real_inner_comm, QPSobolev.inner_chiHilbertDeriv2Op_self]
    rw [hlin_eq, inner_add_right, hzero, zero_add]
    have hdiff := (QPSobolev.norm_chiTrunc_sub_toL2_le_norm α zero_le_one hn0 hm0 z).trans
      (mul_le_mul_of_nonneg_left hz_norm (by rw [Real.rpow_one]; positivity))
    rw [Real.rpow_one, hmax] at hdiff
    exact (real_inner_le_norm Dw _).trans
      ((mul_le_mul_of_nonneg_left hdiff (norm_nonneg Dw)).trans_eq (by ring))
  -- Common fractional Leibniz splitting helper for inner product with D(chi_m(...))
  have hsplit_inner : ∀ (f : QPSobolev N s) (g : QPSobolev N s),
      ⟪Dw, D (QPSobolev.chiTrunc α m (QPSobolev.algebraMul hs_alg f g))⟫_ℝ =
        ⟪Dw_m, QPSobolev.fracLeibnizComm_sub_one hs f
          (QPSobolev.castLE (sub_le_self s zero_le_one) g)⟫_ℝ +
        ⟪Dw_m, QPSobolev.l1L2Mul hs1 (QPSobolev.castLE (sub_le_self s zero_le_one) f)
          (D g)⟫_ℝ := by
    intro f g
    rw [QPSobolev.fracDerivL2_chiTrunc, real_inner_comm, QPSobolev.inner_chiTrunc_left,
      real_inner_comm]
    have hDw_chi : QPSobolev.chiTrunc α m Dw = Dw_m := by ext k; simp [Dw, Dw_m, D]
    rw [hDw_chi]
    have hcomm := QPSobolev.fracLeibnizComm_eq hs_gt1 hs1 hs_alg
      (QPSobolev.castLE (by rw [sub_add_cancel, max_self]) f)
      (QPSobolev.castLE (by rw [max_self]) (QPSobolev.castLE (sub_le_self s zero_le_one) g))
      g (fun k ↦ by simp)
    have hLHS : QPSobolev.fracLeibnizComm hs_gt1 hs1
          (QPSobolev.castLE (by rw [sub_add_cancel, max_self]) f)
          (QPSobolev.castLE (by rw [max_self]) (QPSobolev.castLE (sub_le_self s zero_le_one) g)) =
        QPSobolev.fracLeibnizComm_sub_one hs f
          (QPSobolev.castLE (sub_le_self s zero_le_one) g) := by
      ext k; simp [QPSobolev.fracLeibnizComm_sub_one_coeff, QPSobolev.fracLeibnizComm_coeff]
    have hM1 : QPSobolev.algebraMul hs_alg
          (QPSobolev.castLE (le_max_left s (s - 1 + 1))
            (QPSobolev.castLE (by rw [sub_add_cancel, max_self]) f)) g =
        QPSobolev.algebraMul hs_alg f g := by ext k; simp
    have hM2 : QPSobolev.l1L2Mul hs1
          (QPSobolev.castLE (le_trans (le_add_of_nonneg_right zero_le_one)
            (le_max_right s (s - 1 + 1)))
            (QPSobolev.castLE (by rw [sub_add_cancel, max_self]) f)) (D g) =
        QPSobolev.l1L2Mul hs1 (QPSobolev.castLE (sub_le_self s zero_le_one) f) (D g) := by
      ext k; simp
    rw [hLHS, hM1, hM2] at hcomm
    have hdec : D (QPSobolev.algebraMul hs_alg f g) =
        QPSobolev.fracLeibnizComm_sub_one hs f (QPSobolev.castLE (sub_le_self s zero_le_one) g) +
          QPSobolev.l1L2Mul hs1 (QPSobolev.castLE (sub_le_self s zero_le_one) f) (D g) :=
      eq_add_of_sub_eq hcomm.symm
    change ⟪Dw_m, D (QPSobolev.algebraMul hs_alg f g)⟫_ℝ = _
    rw [hdec, inner_add_right]
  -- Term I
  let I_term := QPSobolev.chiTrunc α m
    (QPSobolev.algebraMul hs_alg (QPSobolev.chiTrunc α m v) (QPSobolev.chiDerivOp α m w))
  have hI_bound : ⟪Dw, D I_term⟫_ℝ ≤
      2 * fracLeibnizConst N s (s - 1) * freqNorm α * B * (2 : ℝ) ^ (s / 2) *
          (‖Lw‖ + ‖Dw‖) * ‖Dw‖ +
        (1 / 2 : ℝ) * sobolevConst N (s - 1) * freqNorm α * B * ‖Dw‖ ^ 2 := by
    have hsp := hsplit_inner (QPSobolev.chiTrunc α m v) (QPSobolev.chiDerivOp α m w)
    have hcast_dw : QPSobolev.castLE (sub_le_self s zero_le_one) (QPSobolev.chiDerivOp α m w) =
        QPSobolev.derivOp α (QPSobolev.chiTrunc α m w) := by
      ext k; simp only [QPSobolev.castLE_coeff, QPSobolev.chiDerivOp_coeff, QPSobolev.derivOp_coeff,
        QPSobolev.chiTrunc_coeff]; split_ifs <;> ring
    have hcomm_bd : ⟪Dw_m, QPSobolev.fracLeibnizComm_sub_one hs (QPSobolev.chiTrunc α m v)
          (QPSobolev.castLE (sub_le_self s zero_le_one) (QPSobolev.chiDerivOp α m w))⟫_ℝ ≤
        2 * fracLeibnizConst N s (s - 1) * freqNorm α * B * (2 : ℝ) ^ (s / 2) *
          (‖Lw‖ + ‖Dw‖) * ‖Dw‖ := by
      rw [hcast_dw]
      have h1 := norm_comm_sub_one_mul_le hs α m v w hv le_rfl
      have h2 : 2 * fracLeibnizConst N s (s - 1) * freqNorm α * B * ‖w‖ ≤
          2 * fracLeibnizConst N s (s - 1) * freqNorm α * B *
            ((2 : ℝ) ^ (s / 2) * (‖Lw‖ + ‖Dw‖)) :=
        mul_le_mul_of_nonneg_left hw_split
          (by positivity [fracLeibnizConst_nonneg N s (s - 1)])
      exact (real_inner_le_norm _ _).trans
        ((mul_le_mul hDw_m_le (h1.trans h2) (norm_nonneg _) (norm_nonneg _)).trans_eq (by ring))
    have hmain_bd : ⟪Dw_m, QPSobolev.l1L2Mul hs1
          (QPSobolev.castLE (sub_le_self s zero_le_one) (QPSobolev.chiTrunc α m v))
          (D (QPSobolev.chiDerivOp α m w))⟫_ℝ ≤
        (1 / 2 : ℝ) * sobolevConst N (s - 1) * freqNorm α * B * ‖Dw‖ ^ 2 := by
      let v' : QPSobolev N (s - 1 + 1) :=
        QPSobolev.castLE (by rw [sub_add_cancel]) (QPSobolev.chiTrunc α m v)
      have hibp := QPSobolev.inner_l1L2Mul_chiDerivOp_eq hs1 α m v'
        (chiTrunc_fracDerivL2_chiTrunc hs_nn α m w)
      have hcast_v : QPSobolev.castLE (by linarith : s - 1 ≤ s - 1 + 1) v' =
          QPSobolev.castLE (sub_le_self s zero_le_one) (QPSobolev.chiTrunc α m v) := by
        ext k; simp [v']
      have hD_chi : D (QPSobolev.chiDerivOp α m w) = QPSobolev.chiDerivOp α m Dw_m := by
        ext k; simp only [D, Dw_m, QPSobolev.fracDerivL2_coeff, QPSobolev.chiDerivOp_coeff,
          QPSobolev.chiTrunc_coeff]; split_ifs <;> ring
      rw [hD_chi, ← hcast_v, real_inner_comm, hibp]
      have h1 : -(1 / 2 : ℝ) * ⟪QPSobolev.l1L2Mul (by linarith : (N : ℝ) / 2 < s - 1 + 1 - 1)
            (QPSobolev.derivOp α v') Dw_m, Dw_m⟫_ℝ ≤
          (1 / 2 : ℝ) * |⟪QPSobolev.l1L2Mul (by linarith : (N : ℝ) / 2 < s - 1 + 1 - 1)
            (QPSobolev.derivOp α v') Dw_m, Dw_m⟫_ℝ| := by
        simpa [abs_mul, abs_neg] using
          le_abs_self (-(1 / 2 : ℝ) * ⟪QPSobolev.l1L2Mul (by linarith : (N : ℝ) / 2 < s - 1 + 1 - 1)
            (QPSobolev.derivOp α v') Dw_m, Dw_m⟫_ℝ)
      have hcs := abs_real_inner_le_norm
        (QPSobolev.l1L2Mul (by linarith : (N : ℝ) / 2 < s - 1 + 1 - 1)
          (QPSobolev.derivOp α v') Dw_m) Dw_m
      have hmul := QPSobolev.norm_l1L2Mul_le (by linarith : (N : ℝ) / 2 < s - 1 + 1 - 1)
        (QPSobolev.derivOp α v') Dw_m
      rw [show sobolevConst N (s - 1 + 1 - 1) = sobolevConst N (s - 1) by
        rw [add_sub_cancel_right]] at hmul
      have hdv : ‖QPSobolev.derivOp α v'‖ ≤ freqNorm α * B :=
        (QPSobolev.norm_derivOp_le α v').trans (mul_le_mul_of_nonneg_left
          ((QPSobolev.norm_castLE_le _ _).trans ((QPSobolev.norm_chiTrunc_le α m v).trans hv)) ha)
      have hstep : |⟪QPSobolev.l1L2Mul (by linarith : (N : ℝ) / 2 < s - 1 + 1 - 1)
            (QPSobolev.derivOp α v') Dw_m, Dw_m⟫_ℝ| ≤
          sobolevConst N (s - 1) * freqNorm α * B * ‖Dw‖ ^ 2 := by
        refine hcs.trans ?_
        calc ‖QPSobolev.l1L2Mul _ (QPSobolev.derivOp α v') Dw_m‖ * ‖Dw_m‖
            ≤ (sobolevConst N (s - 1) * (freqNorm α * B) * ‖Dw_m‖) * ‖Dw_m‖ :=
              mul_le_mul_of_nonneg_right (hmul.trans (mul_le_mul_of_nonneg_right
                (mul_le_mul_of_nonneg_left hdv (sobolevConst_nonneg N (s - 1))) (norm_nonneg _)))
                (norm_nonneg _)
          _ = sobolevConst N (s - 1) * freqNorm α * B * ‖Dw_m‖ ^ 2 := by ring
          _ ≤ sobolevConst N (s - 1) * freqNorm α * B * ‖Dw‖ ^ 2 :=
              mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg _) hDw_m_le 2)
                (by positivity [sobolevConst_nonneg N (s - 1)])
      exact h1.trans ((mul_le_mul_of_nonneg_left hstep (by norm_num)).trans_eq (by ring))
    change ⟪Dw, D (QPSobolev.chiTrunc α m
      (QPSobolev.algebraMul hs_alg (QPSobolev.chiTrunc α m v) (QPSobolev.chiDerivOp α m w)))⟫_ℝ ≤ _
    rw [hsp]
    exact add_le_add hcomm_bd hmain_bd
  -- Term II
  let II_term := QPSobolev.chiTrunc α m
    (QPSobolev.algebraMul hs_alg (QPSobolev.chiTrunc α m w) (QPSobolev.chiDerivOp α m u))
  have hII_bound : ⟪Dw, D II_term⟫_ℝ ≤
      2 * fracLeibnizConst N s (s - 1) * freqNorm α * B * (2 : ℝ) ^ (s / 2) *
          (‖Lw‖ + ‖Dw‖) * ‖Dw‖ +
        sobolevConst N (s - 1) * freqNorm α * B₁ *
          ‖QPSobolev.castLE (sub_le_self s zero_le_one) w‖ * ‖Dw‖ := by
    have hsp := hsplit_inner (QPSobolev.chiTrunc α m w) (QPSobolev.chiDerivOp α m u)
    have hcast_du : QPSobolev.castLE (sub_le_self s zero_le_one) (QPSobolev.chiDerivOp α m u) =
        QPSobolev.derivOp α (QPSobolev.chiTrunc α m u) := by
      ext k; simp only [QPSobolev.castLE_coeff, QPSobolev.chiDerivOp_coeff, QPSobolev.derivOp_coeff,
        QPSobolev.chiTrunc_coeff]; split_ifs <;> ring
    have hcomm_bd : ⟪Dw_m, QPSobolev.fracLeibnizComm_sub_one hs (QPSobolev.chiTrunc α m w)
          (QPSobolev.castLE (sub_le_self s zero_le_one) (QPSobolev.chiDerivOp α m u))⟫_ℝ ≤
        2 * fracLeibnizConst N s (s - 1) * freqNorm α * B * (2 : ℝ) ^ (s / 2) *
          (‖Lw‖ + ‖Dw‖) * ‖Dw‖ := by
      rw [hcast_du]
      have h1 := norm_comm_sub_one_mul_le hs α m w u le_rfl hu
      have h2 : 2 * fracLeibnizConst N s (s - 1) * freqNorm α * ‖w‖ * B ≤
          2 * fracLeibnizConst N s (s - 1) * freqNorm α * B *
            ((2 : ℝ) ^ (s / 2) * (‖Lw‖ + ‖Dw‖)) := by
        calc 2 * fracLeibnizConst N s (s - 1) * freqNorm α * ‖w‖ * B
            = 2 * fracLeibnizConst N s (s - 1) * freqNorm α * B * ‖w‖ := by ring
          _ ≤ 2 * fracLeibnizConst N s (s - 1) * freqNorm α * B *
                ((2 : ℝ) ^ (s / 2) * (‖Lw‖ + ‖Dw‖)) :=
              mul_le_mul_of_nonneg_left hw_split
                (by positivity [fracLeibnizConst_nonneg N s (s - 1)])
      exact (real_inner_le_norm _ _).trans
        ((mul_le_mul hDw_m_le (h1.trans h2) (norm_nonneg _) (norm_nonneg _)).trans_eq (by ring))
    have hmain_bd : ⟪Dw_m, QPSobolev.l1L2Mul hs1
          (QPSobolev.castLE (sub_le_self s zero_le_one) (QPSobolev.chiTrunc α m w))
          (D (QPSobolev.chiDerivOp α m u))⟫_ℝ ≤
        sobolevConst N (s - 1) * freqNorm α * B₁ *
          ‖QPSobolev.castLE (sub_le_self s zero_le_one) w‖ * ‖Dw‖ := by
      have hw_m_le : ‖QPSobolev.castLE (sub_le_self s zero_le_one) (QPSobolev.chiTrunc α m w)‖ ≤
          ‖QPSobolev.castLE (sub_le_self s zero_le_one) w‖ := by
        rw [← QPSobolev.chiTrunc_comm_castLE]
        exact QPSobolev.norm_chiTrunc_le α m _
      have hDdu : ‖D (QPSobolev.chiDerivOp α m u)‖ ≤ freqNorm α * B₁ :=
        (norm_fracDerivL2_chiDerivOp_le hs α m hu₁_cast).trans
          (mul_le_mul_of_nonneg_left hu₁ ha)
      have hmul := (QPSobolev.norm_l1L2Mul_le hs1 _ _).trans
        (mul_le_mul (mul_le_mul_of_nonneg_left hw_m_le (sobolevConst_nonneg N (s - 1)))
          hDdu (norm_nonneg _) (mul_nonneg (sobolevConst_nonneg N (s - 1)) (norm_nonneg _)))
      exact (real_inner_le_norm _ _).trans
        ((mul_le_mul hDw_m_le hmul (norm_nonneg _) (norm_nonneg _)).trans_eq (by ring))
    change ⟪Dw, D (QPSobolev.chiTrunc α m
      (QPSobolev.algebraMul hs_alg (QPSobolev.chiTrunc α m w) (QPSobolev.chiDerivOp α m u)))⟫_ℝ ≤ _
    rw [hsp]
    exact add_le_add hcomm_bd hmain_bd
  -- Term III
  let III_term := QPSobolev.chiTrunc α m
    (QPSobolev.algebraMul hs_alg (QPSobolev.chiTrunc α m u)
      (QPSobolev.chiDerivOp α n u - QPSobolev.chiDerivOp α m u))
  have hdiff_u : ‖QPSobolev.chiTrunc α n u - QPSobolev.chiTrunc α m u‖ ≤
      freqNorm α * (1 / n) * B₁ := by
    have heq : QPSobolev.chiTrunc α n u - QPSobolev.chiTrunc α m u =
        QPSobolev.chiTrunc α n (QPSobolev.castLE (by linarith : s ≤ s + 1) u₁) -
          QPSobolev.chiTrunc α m (QPSobolev.castLE (by linarith : s ≤ s + 1) u₁) := by
      rw [hu₁_cast]
    rw [heq]
    have h1 := (QPSobolev.norm_chiTrunc_sub_castLE_le_norm α (by linarith : s ≤ s + 1)
      hn0 hm0 u₁).trans_eq (by rw [add_sub_cancel_left, Real.rpow_one, hmax])
    exact h1.trans (mul_le_mul_of_nonneg_left hu₁ (by positivity))
  have hIII_bound : ⟪Dw, D III_term⟫_ℝ ≤
      (2 * fracLeibnizConst N s (s - 1) * B * B₁ + sobolevConst N (s - 1) * B * B₂) *
        freqNorm α ^ 2 * (1 / n) * ‖Dw‖ := by
    have hsp := hsplit_inner (QPSobolev.chiTrunc α m u)
      (QPSobolev.chiDerivOp α n u - QPSobolev.chiDerivOp α m u)
    have hcomm_bd : ⟪Dw_m, QPSobolev.fracLeibnizComm_sub_one hs (QPSobolev.chiTrunc α m u)
          (QPSobolev.castLE (sub_le_self s zero_le_one)
            (QPSobolev.chiDerivOp α n u - QPSobolev.chiDerivOp α m u))⟫_ℝ ≤
        2 * fracLeibnizConst N s (s - 1) * B * B₁ * freqNorm α ^ 2 * (1 / n) * ‖Dw‖ := by
      rw [castLE_chiDerivOp_sub_eq]
      have hderiv_le : ‖QPSobolev.derivOp α
            (QPSobolev.chiTrunc α n u - QPSobolev.chiTrunc α m u)‖ ≤
          freqNorm α ^ 2 * (1 / n) * B₁ :=
        (QPSobolev.norm_derivOp_le α _).trans
          ((mul_le_mul_of_nonneg_left hdiff_u ha).trans_eq (by ring))
      have hfc := QPSobolev.norm_fracLeibnizComm_sub_one_le hs (QPSobolev.chiTrunc α m u)
        (QPSobolev.derivOp α (QPSobolev.chiTrunc α n u - QPSobolev.chiTrunc α m u))
      have hfc2 : ‖QPSobolev.fracLeibnizComm_sub_one hs (QPSobolev.chiTrunc α m u)
            (QPSobolev.derivOp α (QPSobolev.chiTrunc α n u - QPSobolev.chiTrunc α m u))‖ ≤
          2 * fracLeibnizConst N s (s - 1) * B * (freqNorm α ^ 2 * (1 / n) * B₁) :=
        hfc.trans (mul_le_mul
          (mul_le_mul_of_nonneg_left ((QPSobolev.norm_chiTrunc_le α m u).trans hu)
            (mul_nonneg zero_le_two (fracLeibnizConst_nonneg N s (s - 1))))
          hderiv_le (norm_nonneg _)
          (mul_nonneg (mul_nonneg zero_le_two (fracLeibnizConst_nonneg N s (s - 1))) hB))
      exact (real_inner_le_norm _ _).trans
        ((mul_le_mul hDw_m_le hfc2 (norm_nonneg _) (norm_nonneg _)).trans_eq (by ring))
    have hmain_bd : ⟪Dw_m, QPSobolev.l1L2Mul hs1
          (QPSobolev.castLE (sub_le_self s zero_le_one) (QPSobolev.chiTrunc α m u))
          (D (QPSobolev.chiDerivOp α n u - QPSobolev.chiDerivOp α m u))⟫_ℝ ≤
        sobolevConst N (s - 1) * B * B₂ * freqNorm α ^ 2 * (1 / n) * ‖Dw‖ := by
      let z₃ : QPSobolev N 1 :=
        QPSobolev.castLE (by linarith : 1 ≤ s + 2 - 1 - s)
          (QPSobolev.fracDerivOp s hs_nn (QPSobolev.derivOp α u₂))
      have hz₃_norm : ‖z₃‖ ≤ freqNorm α * B₂ :=
        (QPSobolev.norm_castLE_le _ _).trans
          ((QPSobolev.norm_fracDerivOp_le s hs_nn _).trans
            ((QPSobolev.norm_derivOp_le α u₂).trans (mul_le_mul_of_nonneg_left hu₂ ha)))
      have hD_eq : D (QPSobolev.chiDerivOp α n u - QPSobolev.chiDerivOp α m u) =
          QPSobolev.chiTrunc α n (QPSobolev.toL2 zero_le_one z₃) -
            QPSobolev.chiTrunc α m (QPSobolev.toL2 zero_le_one z₃) := by
        ext k
        have hk := congrArg (fun q : QPSobolev N s ↦ q.coeff k) hu₂_cast
        simp only [QPSobolev.castLE_coeff] at hk
        simp only [map_sub, QPSobolev.fracDerivL2_coeff, QPSobolev.chiDerivOp_coeff,
          QPSobolev.sub_coeff, QPSobolev.chiTrunc_coeff, QPSobolev.toL2_coeff, z₃,
          QPSobolev.castLE_coeff, QPSobolev.fracDerivOp_coeff, QPSobolev.derivOp_coeff, D, ← hk]
        split_ifs <;> ring
      have hD_le : ‖D (QPSobolev.chiDerivOp α n u - QPSobolev.chiDerivOp α m u)‖ ≤
          freqNorm α * (1 / n) * (freqNorm α * B₂) := by
        rw [hD_eq]
        have h1 := QPSobolev.norm_chiTrunc_sub_toL2_le_norm α zero_le_one hn0 hm0 z₃
        rw [Real.rpow_one, hmax] at h1
        exact h1.trans (mul_le_mul_of_nonneg_left hz₃_norm (by positivity))
      have hu_m_le : ‖QPSobolev.castLE (sub_le_self s zero_le_one) (QPSobolev.chiTrunc α m u)‖ ≤
          B := (QPSobolev.norm_castLE_le _ _).trans ((QPSobolev.norm_chiTrunc_le α m u).trans hu)
      have hmul := (QPSobolev.norm_l1L2Mul_le hs1 _ _).trans
        (mul_le_mul (mul_le_mul_of_nonneg_left hu_m_le (sobolevConst_nonneg N (s - 1)))
          hD_le (norm_nonneg _) (mul_nonneg (sobolevConst_nonneg N (s - 1)) hB))
      exact (real_inner_le_norm _ _).trans
        ((mul_le_mul hDw_m_le hmul (norm_nonneg _) (norm_nonneg _)).trans_eq (by ring))
    change ⟪Dw, D III_term⟫_ℝ ≤ _
    rw [hsp]
    exact (add_le_add hcomm_bd hmain_bd).trans_eq (by ring)
  -- Term IV
  let IV_term := QPSobolev.chiTrunc α m
    (QPSobolev.algebraMul hs_alg (QPSobolev.chiTrunc α n u - QPSobolev.chiTrunc α m u)
      (QPSobolev.chiDerivOp α n u))
  have hIV_bound : ⟪Dw, D IV_term⟫_ℝ ≤
      (2 * fracLeibnizConst N s (s - 1) * B * B₁ + sobolevConst N (s - 1) * B * B₁) *
        freqNorm α ^ 2 * (1 / n) * ‖Dw‖ := by
    have hsp := hsplit_inner (QPSobolev.chiTrunc α n u - QPSobolev.chiTrunc α m u)
      (QPSobolev.chiDerivOp α n u)
    have hcast_du : QPSobolev.castLE (sub_le_self s zero_le_one) (QPSobolev.chiDerivOp α n u) =
        QPSobolev.derivOp α (QPSobolev.chiTrunc α n u) := by
      ext k; simp only [QPSobolev.castLE_coeff, QPSobolev.chiDerivOp_coeff, QPSobolev.derivOp_coeff,
        QPSobolev.chiTrunc_coeff]; split_ifs <;> ring
    have hcomm_bd : ⟪Dw_m, QPSobolev.fracLeibnizComm_sub_one hs
          (QPSobolev.chiTrunc α n u - QPSobolev.chiTrunc α m u)
          (QPSobolev.castLE (sub_le_self s zero_le_one) (QPSobolev.chiDerivOp α n u))⟫_ℝ ≤
        2 * fracLeibnizConst N s (s - 1) * B * B₁ * freqNorm α ^ 2 * (1 / n) * ‖Dw‖ := by
      rw [hcast_du]
      have hfc := QPSobolev.norm_fracLeibnizComm_sub_one_le hs
        (QPSobolev.chiTrunc α n u - QPSobolev.chiTrunc α m u)
        (QPSobolev.derivOp α (QPSobolev.chiTrunc α n u))
      have hdu_n : ‖QPSobolev.derivOp α (QPSobolev.chiTrunc α n u)‖ ≤ freqNorm α * B :=
        (QPSobolev.norm_derivOp_le α _).trans
          (mul_le_mul_of_nonneg_left ((QPSobolev.norm_chiTrunc_le α n u).trans hu) ha)
      have hfc2 : ‖QPSobolev.fracLeibnizComm_sub_one hs
            (QPSobolev.chiTrunc α n u - QPSobolev.chiTrunc α m u)
            (QPSobolev.derivOp α (QPSobolev.chiTrunc α n u))‖ ≤
          2 * fracLeibnizConst N s (s - 1) * (freqNorm α * (1 / n) * B₁) * (freqNorm α * B) :=
        hfc.trans (mul_le_mul
          (mul_le_mul_of_nonneg_left hdiff_u
            (mul_nonneg zero_le_two (fracLeibnizConst_nonneg N s (s - 1))))
          hdu_n (norm_nonneg _)
          (by positivity [fracLeibnizConst_nonneg N s (s - 1)]))
      exact (real_inner_le_norm _ _).trans
        ((mul_le_mul hDw_m_le hfc2 (norm_nonneg _) (norm_nonneg _)).trans_eq (by ring))
    have hmain_bd : ⟪Dw_m, QPSobolev.l1L2Mul hs1
          (QPSobolev.castLE (sub_le_self s zero_le_one)
            (QPSobolev.chiTrunc α n u - QPSobolev.chiTrunc α m u))
          (D (QPSobolev.chiDerivOp α n u))⟫_ℝ ≤
        sobolevConst N (s - 1) * B * B₁ * freqNorm α ^ 2 * (1 / n) * ‖Dw‖ := by
      have hcast_diff : QPSobolev.castLE (sub_le_self s zero_le_one)
            (QPSobolev.chiTrunc α n u - QPSobolev.chiTrunc α m u) =
          QPSobolev.chiTrunc α n (QPSobolev.castLE (sub_le_self s zero_le_one) u) -
            QPSobolev.chiTrunc α m (QPSobolev.castLE (sub_le_self s zero_le_one) u) := by
        rw [map_sub, QPSobolev.chiTrunc_comm_castLE, QPSobolev.chiTrunc_comm_castLE]
      have hsub_le : ‖QPSobolev.castLE (sub_le_self s zero_le_one)
            (QPSobolev.chiTrunc α n u - QPSobolev.chiTrunc α m u)‖ ≤
          freqNorm α * (1 / n) * B := by
        rw [hcast_diff]
        have h1 := QPSobolev.norm_chiTrunc_sub_castLE_le_norm α (sub_le_self s zero_le_one)
          hn0 hm0 u
        rw [show s - (s - 1) = 1 by ring, Real.rpow_one, hmax] at h1
        exact h1.trans (mul_le_mul_of_nonneg_left hu (by positivity))
      have hDdu : ‖D (QPSobolev.chiDerivOp α n u)‖ ≤ freqNorm α * B₁ :=
        (norm_fracDerivL2_chiDerivOp_le hs α n hu₁_cast).trans
          (mul_le_mul_of_nonneg_left hu₁ ha)
      have hmul := (QPSobolev.norm_l1L2Mul_le hs1 _ _).trans
        (mul_le_mul (mul_le_mul_of_nonneg_left hsub_le (sobolevConst_nonneg N (s - 1)))
          hDdu (norm_nonneg _) (by positivity [sobolevConst_nonneg N (s - 1)]))
      exact (real_inner_le_norm _ _).trans
        ((mul_le_mul hDw_m_le hmul (norm_nonneg _) (norm_nonneg _)).trans_eq (by ring))
    change ⟪Dw, D IV_term⟫_ℝ ≤ _
    rw [hsp]
    exact (add_le_add hcomm_bd hmain_bd).trans_eq (by ring)
  -- Term V
  let P_s := QPSobolev.algebraMul hs_alg (QPSobolev.chiTrunc α n u) (QPSobolev.chiDerivOp α n u)
  let V_term := QPSobolev.chiTrunc α n P_s - QPSobolev.chiTrunc α m P_s
  have hV_bound : ⟪Dw, D V_term⟫_ℝ ≤
      algebraConst N (s + 1) * B₁ * B₂ * freqNorm α ^ 2 * (1 / n) * ‖Dw‖ := by
    let chi_du : QPSobolev N (s + 1) := QPSobolev.chiTrunc α n
      (QPSobolev.castLE (by linarith : s + 1 ≤ s + 2 - 1) (QPSobolev.derivOp α u₂))
    let P_lift : QPSobolev N (s + 1) :=
      QPSobolev.algebraMul (by linarith : (N : ℝ) / 2 < s + 1)
        (QPSobolev.chiTrunc α n u₁) chi_du
    have hP_norm : ‖P_lift‖ ≤ algebraConst N (s + 1) * B₁ * (freqNorm α * B₂) := by
      have hchi_du : ‖chi_du‖ ≤ freqNorm α * B₂ :=
        (QPSobolev.norm_chiTrunc_le α n _).trans
          ((QPSobolev.norm_castLE_le _ _).trans
            ((QPSobolev.norm_derivOp_le α u₂).trans (mul_le_mul_of_nonneg_left hu₂ ha)))
      exact (QPSobolev.norm_algebraMul_le _ _ _).trans
        (mul_le_mul (mul_le_mul_of_nonneg_left ((QPSobolev.norm_chiTrunc_le α n u₁).trans hu₁)
          (algebraConst_nonneg N (s + 1))) hchi_du (norm_nonneg _)
          (mul_nonneg (algebraConst_nonneg N (s + 1)) hB₁))
    let z₅ : QPSobolev N 1 :=
      QPSobolev.castLE (by linarith : 1 ≤ s + 1 - s) (QPSobolev.fracDerivOp s hs_nn P_lift)
    have hz₅_norm : ‖z₅‖ ≤ algebraConst N (s + 1) * B₁ * (freqNorm α * B₂) :=
      (QPSobolev.norm_castLE_le _ _).trans ((QPSobolev.norm_fracDerivOp_le s hs_nn _).trans hP_norm)
    have hV_eq : D V_term =
        QPSobolev.chiTrunc α n (QPSobolev.toL2 zero_le_one z₅) -
          QPSobolev.chiTrunc α m (QPSobolev.toL2 zero_le_one z₅) := by
      have hP_cast : QPSobolev.castLE (by linarith : s ≤ s + 1) P_lift = P_s := by
        dsimp only [P_lift, P_s]
        rw [QPSobolev.castLE_algebraMul hs_alg (by linarith : (N : ℝ) / 2 < s + 1)
          (by linarith : s ≤ s + 1), ← QPSobolev.chiTrunc_comm_castLE, hu₁_cast]
        congr 1
        ext j
        have hj2 := congrArg (fun q : QPSobolev N s ↦ q.coeff j) hu₂_cast
        simp only [QPSobolev.castLE_coeff] at hj2
        simp only [QPSobolev.castLE_coeff, chi_du, QPSobolev.chiTrunc_coeff,
          QPSobolev.derivOp_coeff, QPSobolev.chiDerivOp_coeff, hj2]
      ext k
      have hk := congrArg (fun q : QPSobolev N s ↦ q.coeff k) hP_cast
      simp only [QPSobolev.castLE_coeff] at hk
      simp only [V_term, D, z₅, map_sub, QPSobolev.sub_coeff, QPSobolev.fracDerivL2_coeff,
        QPSobolev.chiTrunc_coeff, QPSobolev.toL2_coeff, QPSobolev.castLE_coeff,
        QPSobolev.fracDerivOp_coeff, hk]
      split_ifs <;> ring
    have hV_norm : ‖D V_term‖ ≤
        algebraConst N (s + 1) * B₁ * B₂ * freqNorm α ^ 2 * (1 / n) := by
      rw [hV_eq]
      have h1 := QPSobolev.norm_chiTrunc_sub_toL2_le_norm α zero_le_one hn0 hm0 z₅
      rw [Real.rpow_one, hmax] at h1
      exact h1.trans ((mul_le_mul_of_nonneg_left hz₅_norm (by positivity)).trans_eq (by ring))
    exact (real_inner_le_norm Dw _).trans
      ((mul_le_mul_of_nonneg_left hV_norm (norm_nonneg Dw)).trans_eq (by ring))
  -- Combine all six bounds
  have hnonlin_eq : regBONonlinear hs_alg α n u - regBONonlinear hs_alg α m v =
      I_term + II_term + III_term + IV_term + V_term :=
    regBONonlinear_sub_decomp hs_alg α n m u v
  change ⟪Dw, D (regBOVectorField hs_alg α n u - regBOVectorField hs_alg α m v)⟫_ℝ ≤ _
  rw [hvfield, hnonlin_eq]
  simp only [map_add, inner_add_right]
  rw [hsCauchyRate_def, hsCauchyCommRate_def, hsCauchyErrPrefactor_def]
  linarith [hlin_bound, hI_bound, hII_bound, hIII_bound, hIV_bound, hV_bound]

/-- Combined Grönwall prefactor in Proposition `\label{HsCauchyEstimate}` and Proposition
`\label{HsContData}`, depending only on $N$, $s$, $\alpha$, the uniform $H^s_{qp}$ bound $B$,
the time horizon $T$, and the initial-data radius $R_0$. -/
def hsCauchyConst (N : ℕ) (s : ℝ) (α : Fin N → ℝ) (B T R₀ : ℝ) : ℝ :=
  let M₁ := refinedBoundConst N s 1 α B T * R₀
  let M₂ := refinedBoundConst N s 2 α B T * R₀
  let M₃ := refinedBoundConst N s 3 α B T * R₀
  let C_err := hsCauchyCommRate N s α B * l2CauchyConst N s α B T +
    sobolevConst N (s - 1) * freqNorm α * M₁ * lowerInterpConst N s α B T +
    hsCauchyErrPrefactor N s α B M₁ M₂ M₃
  (2 : ℝ) ^ (s / 2) *
    (l2CauchyConst N s α B T + (1 + C_err * T) * Real.exp (hsCauchyRate N s α B * T))

lemma hsCauchyConst_def (N : ℕ) (s : ℝ) (α : Fin N → ℝ) (B T R₀ : ℝ) :
    hsCauchyConst N s α B T R₀ =
      let M₁ := refinedBoundConst N s 1 α B T * R₀
      let M₂ := refinedBoundConst N s 2 α B T * R₀
      let M₃ := refinedBoundConst N s 3 α B T * R₀
      let C_err := hsCauchyCommRate N s α B * l2CauchyConst N s α B T +
        sobolevConst N (s - 1) * freqNorm α * M₁ * lowerInterpConst N s α B T +
        hsCauchyErrPrefactor N s α B M₁ M₂ M₃
      (2 : ℝ) ^ (s / 2) *
        (l2CauchyConst N s α B T + (1 + C_err * T) * Real.exp (hsCauchyRate N s α B * T)) := by
  rfl

lemma hsCauchyConst_pos {N : ℕ} {s : ℝ} {α : Fin N → ℝ} {B T R₀ : ℝ}
    (hB : 0 ≤ B) (hT : 0 ≤ T) (hR₀ : 0 ≤ R₀) :
    0 < hsCauchyConst N s α B T R₀ := by
  rw [hsCauchyConst_def]
  have h1 := refinedBoundConst_pos (N := N) (s := s) (l := 1) (α := α) (T := T) hB
  have h2 := refinedBoundConst_pos (N := N) (s := s) (l := 2) (α := α) (T := T) hB
  have h3 := refinedBoundConst_pos (N := N) (s := s) (l := 3) (α := α) (T := T) hB
  have hM₁ : 0 ≤ refinedBoundConst N s 1 α B T * R₀ := mul_nonneg h1.le hR₀
  have hM₂ : 0 ≤ refinedBoundConst N s 2 α B T * R₀ := mul_nonneg h2.le hR₀
  have hM₃ : 0 ≤ refinedBoundConst N s 3 α B T * R₀ := mul_nonneg h3.le hR₀
  have hcomm := hsCauchyCommRate_nonneg (N := N) (s := s) (α := α) hB
  have hl2 := l2CauchyConst_pos N s α B T
  have hlow := lowerInterpConst_nonneg (N := N) (s := s) (α := α) (T := T) hB
  have herr := hsCauchyErrPrefactor_nonneg (N := N) (s := s) (α := α) hB hM₁ hM₂ hM₃
  have hs := sobolevConst_nonneg N (s - 1)
  have ha := freqNorm_nonneg α
  have hexp : 0 < Real.exp (hsCauchyRate N s α B * T) := Real.exp_pos _
  have hpow : 0 < (2 : ℝ) ^ (s / 2) := Real.rpow_pos_of_pos zero_lt_two _
  positivity

lemma hsCauchyConst_mono_R₀ {N : ℕ} {s : ℝ} {α : Fin N → ℝ} {B T R₁ R₂ : ℝ}
    (hB : 0 ≤ B) (hT : 0 ≤ T) (hR₁ : 0 ≤ R₁) (hR : R₁ ≤ R₂) :
    hsCauchyConst N s α B T R₁ ≤ hsCauchyConst N s α B T R₂ := by
  rw [hsCauchyConst_def, hsCauchyConst_def]
  have hR₂ : 0 ≤ R₂ := hR₁.trans hR
  have hc1 := (refinedBoundConst_pos (N := N) (s := s) (l := 1) (α := α) (T := T) hB).le
  have hc2 := (refinedBoundConst_pos (N := N) (s := s) (l := 2) (α := α) (T := T) hB).le
  have hc3 := (refinedBoundConst_pos (N := N) (s := s) (l := 3) (α := α) (T := T) hB).le
  have hM1 : refinedBoundConst N s 1 α B T * R₁ ≤ refinedBoundConst N s 1 α B T * R₂ :=
    mul_le_mul_of_nonneg_left hR hc1
  have hM2 : refinedBoundConst N s 2 α B T * R₁ ≤ refinedBoundConst N s 2 α B T * R₂ :=
    mul_le_mul_of_nonneg_left hR hc2
  have hM3 : refinedBoundConst N s 3 α B T * R₁ ≤ refinedBoundConst N s 3 α B T * R₂ :=
    mul_le_mul_of_nonneg_left hR hc3
  have hM12 : (refinedBoundConst N s 1 α B T * R₁) * (refinedBoundConst N s 2 α B T * R₁) ≤
      (refinedBoundConst N s 1 α B T * R₂) * (refinedBoundConst N s 2 α B T * R₂) :=
    mul_le_mul hM1 hM2 (mul_nonneg hc2 hR₁) (mul_nonneg hc1 hR₂)
  have hEP : hsCauchyErrPrefactor N s α B
        (refinedBoundConst N s 1 α B T * R₁) (refinedBoundConst N s 2 α B T * R₁)
        (refinedBoundConst N s 3 α B T * R₁) ≤
      hsCauchyErrPrefactor N s α B
        (refinedBoundConst N s 1 α B T * R₂) (refinedBoundConst N s 2 α B T * R₂)
        (refinedBoundConst N s 3 α B T * R₂) := by
    rw [hsCauchyErrPrefactor_def, hsCauchyErrPrefactor_def]
    have hf := fracLeibnizConst_nonneg N s (s - 1)
    have hsob := sobolevConst_nonneg N (s - 1)
    have halg := algebraConst_nonneg N (s + 1)
    have ha := freqNorm_nonneg α
    gcongr
  have hsob := sobolevConst_nonneg N (s - 1)
  have ha := freqNorm_nonneg α
  have hlow := lowerInterpConst_nonneg (N := N) (s := s) (α := α) (T := T) hB
  have h2 : 0 ≤ (2 : ℝ) ^ (s / 2) := Real.rpow_nonneg zero_le_two _
  have hexp : 0 ≤ Real.exp (hsCauchyRate N s α B * T) := (Real.exp_pos _).le
  have hC_err :
      hsCauchyCommRate N s α B * l2CauchyConst N s α B T +
        sobolevConst N (s - 1) * freqNorm α * (refinedBoundConst N s 1 α B T * R₁) *
          lowerInterpConst N s α B T +
        hsCauchyErrPrefactor N s α B (refinedBoundConst N s 1 α B T * R₁)
          (refinedBoundConst N s 2 α B T * R₁) (refinedBoundConst N s 3 α B T * R₁) ≤
      hsCauchyCommRate N s α B * l2CauchyConst N s α B T +
        sobolevConst N (s - 1) * freqNorm α * (refinedBoundConst N s 1 α B T * R₂) *
          lowerInterpConst N s α B T +
        hsCauchyErrPrefactor N s α B (refinedBoundConst N s 1 α B T * R₂)
          (refinedBoundConst N s 2 α B T * R₂) (refinedBoundConst N s 3 α B T * R₂) :=
    add_le_add (add_le_add le_rfl (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left hM1 (by positivity)) hlow)) hEP
  exact mul_le_mul_of_nonneg_left (add_le_add le_rfl (mul_le_mul_of_nonneg_right
    (add_le_add le_rfl (mul_le_mul_of_nonneg_right hC_err hT)) hexp)) h2

private lemma decay_exponent_pos {s : ℝ} (hs : 2 < s) {ε : ℝ}
    (hε_low : (2 / 3 : ℝ) * ((s - 2) / s) < ε) (hε_high : ε < (s - 2) / s) :
    0 < min ε (3 * ε - 2 * ((s - 2) / s)) ∧
      min ε (3 * ε - 2 * ((s - 2) / s)) ≤ s - 2 := by
  have hpos : 0 < (s - 2) / s := div_pos (by linarith) (by linarith)
  have h1 : 0 < ε := lt_trans (mul_pos (by norm_num) hpos) hε_low
  have h2 : 0 < 3 * ε - 2 * ((s - 2) / s) := by linarith
  have h3 : (s - 2) / s < s - 2 := by
    rw [div_lt_iff₀ (by linarith : 0 < s)]
    nlinarith
  exact ⟨lt_min h1 h2, (min_le_left _ _).trans (hε_high.le.trans h3.le)⟩

private lemma exists_unique_isRegBOSolution_lift_triple {s : ℝ} (hs : (N : ℝ) / 2 + 1 < s)
    (α : Fin N → ℝ) (n : ℝ) {δ : ℝ} (hδ : 1 ≤ δ) (u₀ : QPSobolev N s) {T B : ℝ} (hT : 0 ≤ T)
    {u : ℝ → QPSobolev N s}
    (hu : IsRegBOSolution (lt_trans (lt_add_one _) hs) α n (QPSobolev.dataReg δ u₀) T u)
    (hbdd : ∀ t ∈ Icc 0 T, ‖u t‖ ≤ B) :
    ∃ v₃ : ℝ → QPSobolev N (s + 3),
      (∀ t ∈ Icc 0 T, QPSobolev.castLE (by linarith : s ≤ s + 3) (v₃ t) = u t) ∧
      (∀ t ∈ Icc 0 T,
        ‖QPSobolev.castLE (by linarith : s + 1 ≤ s + 3) (v₃ t)‖ ≤
          refinedBoundConst N s 1 α B T * ‖u₀‖ * δ) ∧
      (∀ t ∈ Icc 0 T,
        ‖QPSobolev.castLE (by linarith : s + 2 ≤ s + 3) (v₃ t)‖ ≤
          refinedBoundConst N s 2 α B T * ‖u₀‖ * δ ^ 2) ∧
      (∀ t ∈ Icc 0 T,
        ‖v₃ t‖ ≤ refinedBoundConst N s 3 α B T * ‖u₀‖ * δ ^ 3) := by
  have hs_alg : (N : ℝ) / 2 < s := lt_trans (lt_add_one _) hs
  have hr1 : (N : ℝ) / 2 < s + 1 := by linarith
  have hr2 : (N : ℝ) / 2 < s + 2 := by linarith
  obtain ⟨v₁, hv₁, _, hv₁_bd⟩ := exists_isRegBOSolution_lift_of_bound hs (by norm_num : (0 : ℝ) ≤ 1)
    α n hδ u₀ hT hu hbdd
  obtain ⟨v₂, hv₂, _, hv₂_bd⟩ := exists_isRegBOSolution_lift_of_bound hs (by norm_num : (0 : ℝ) ≤ 2)
    α n hδ u₀ hT hu hbdd
  obtain ⟨v₃, hv₃, hv₃_cast, hv₃_bd⟩ := exists_isRegBOSolution_lift_of_bound hs
    (by norm_num : (0 : ℝ) ≤ 3) α n hδ u₀ hT hu hbdd
  have hv₃_eq₁ : ∀ t ∈ Icc 0 T,
      QPSobolev.castLE (by linarith : s + 1 ≤ s + 3) (v₃ t) = v₁ t := by
    have hcast := hv₃.castLE hr1 (by linarith : s + 1 ≤ s + 3)
    have hinit : QPSobolev.castLE (by linarith : s + 1 ≤ s + 3)
        (QPSobolev.dataRegLift δ (by norm_num : (0 : ℝ) ≤ 3) u₀) =
        QPSobolev.dataRegLift δ (by norm_num : (0 : ℝ) ≤ 1) u₀ := by
      ext k; simp
    rw [hinit] at hcast
    exact isRegBOSolution_unique hr1 α n hcast hv₁
  have hv₃_eq₂ : ∀ t ∈ Icc 0 T,
      QPSobolev.castLE (by linarith : s + 2 ≤ s + 3) (v₃ t) = v₂ t := by
    have hcast := hv₃.castLE hr2 (by linarith : s + 2 ≤ s + 3)
    have hinit : QPSobolev.castLE (by linarith : s + 2 ≤ s + 3)
        (QPSobolev.dataRegLift δ (by norm_num : (0 : ℝ) ≤ 3) u₀) =
        QPSobolev.dataRegLift δ (by norm_num : (0 : ℝ) ≤ 2) u₀ := by
      ext k; simp
    rw [hinit] at hcast
    exact isRegBOSolution_unique hr2 α n hcast hv₂
  refine ⟨v₃, hv₃_cast, fun t ht ↦ ?_, fun t ht ↦ ?_, fun t ht ↦ ?_⟩
  · rw [hv₃_eq₁ t ht]
    refine (hv₁_bd t ht).trans_eq ?_
    rw [Real.rpow_one]; ring
  · rw [hv₃_eq₂ t ht]
    refine (hv₂_bd t ht).trans_eq ?_
    rw [Real.rpow_two]; ring
  · refine (hv₃_bd t ht).trans_eq ?_
    rw [show (3 : ℝ) = ((3 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]; ring

/-- Core deterministic $H^s_{qp}$ Cauchy estimate for two regularized Benjamin–Ono solutions on
$[0, T]$ when the first solution starts from Bona–Smith regularized data $(u_0)_{\delta_1}$ and
the second starts from arbitrary $H^s_{qp}$ initial datum $v_{\mathrm{init}}$. -/
theorem norm_sub_regBOSolution_dataReg_left_le {s : ℝ} (hN : 2 ≤ N)
    (hs : (N : ℝ) / 2 + 1 < s) (α : Fin N → ℝ) {n m δ₁ T B ε : ℝ} (hn : 1 ≤ n)
    (hnm : n ≤ m) (hδ₁ : 1 ≤ δ₁) (hε_low : (2 / 3 : ℝ) * ((s - 2) / s) < ε)
    (hε_high : ε < (s - 2) / s) (hscale : δ₁ ≤ n ^ ((s - 2) / s - ε))
    (u₀ v_init : QPSobolev N s) {u v : ℝ → QPSobolev N s}
    (hu : IsRegBOSolution (lt_trans (lt_add_one _) hs) α n (QPSobolev.dataReg δ₁ u₀) T u)
    (hv : IsRegBOSolution (lt_trans (lt_add_one _) hs) α m v_init T v)
    (hbdd : ∀ t ∈ Icc 0 T, ‖u t‖ ≤ B ∧ ‖v t‖ ≤ B) :
    ∀ t ∈ Icc 0 T,
      ‖u t - v t‖ ≤ hsCauchyConst N s α B T ‖u₀‖ *
        (n ^ (-min ε (3 * ε - 2 * ((s - 2) / s))) +
          δ₁ * ‖QPSobolev.toL2 (QPSobolev.nonneg_of_div_two_lt (lt_trans (lt_add_one _) hs))
            (QPSobolev.dataReg δ₁ u₀ - v_init)‖ ^ (1 / s) +
          ‖QPSobolev.dataReg δ₁ u₀ - v_init‖) := by
  intro t ht
  have hT0 : 0 ≤ T := ht.1.trans ht.2
  have hB : 0 ≤ B := (norm_nonneg (u t)).trans (hbdd t ht).1
  have hs_two : 2 < s := two_lt_of_hs hN hs
  have hs_pos : 0 < s := by linarith
  have hn0 : 0 < n := lt_of_lt_of_le zero_lt_one hn
  have hm0 : 0 < m := lt_of_lt_of_le hn0 hnm
  have hm : 1 ≤ m := hn.trans hnm
  have hδ₁0 : 0 < δ₁ := lt_of_lt_of_le zero_lt_one hδ₁
  have hmax : max (1 / n) (1 / m) = 1 / n := max_inv_eq_left hn0 hnm
  obtain ⟨hr_pos, hr_le⟩ := decay_exponent_pos hs_two hε_low hε_high
  set r : ℝ := min ε (3 * ε - 2 * ((s - 2) / s))
  let hs_alg : (N : ℝ) / 2 < s := lt_trans (lt_add_one _) hs
  let hs_nn : 0 ≤ s := QPSobolev.nonneg_of_div_two_lt hs_alg
  let D := QPSobolev.fracDerivL2 (N := N) hs_nn
  let L := QPSobolev.toL2 (N := N) hs_nn
  let w₀ : QPSobolev N s := QPSobolev.dataReg δ₁ u₀ - v_init
  obtain ⟨v₃, hv₃_cast, hv₃_1, hv₃_2, hv₃_3⟩ := exists_unique_isRegBOSolution_lift_triple hs α n
    hδ₁ u₀ hT0 hu (fun τ hτ ↦ (hbdd τ hτ).1)
  have hL2 := norm_toL2_sub_regBOSolution_le hN hs α hn hm hu hv hbdd
  have hL2_inv : (1 / n) ^ (s - 2) ≤ n ^ (-r) := by
    rw [one_div, Real.inv_rpow hn0.le, ← Real.rpow_neg hn0.le]
    exact Real.rpow_le_rpow_of_exponent_le hn (by linarith)
  have hinterp_n : δ₁ * (1 / n) ^ ((s - 2) / s) ≤ n ^ (-r) := by
    have h1 : (1 / n) ^ ((s - 2) / s) = n ^ (-((s - 2) / s)) := by
      rw [one_div, Real.inv_rpow hn0.le, ← Real.rpow_neg hn0.le]
    have h2 : δ₁ * n ^ (-((s - 2) / s)) ≤ n ^ ((s - 2) / s - ε) * n ^ (-((s - 2) / s)) :=
      mul_le_mul_of_nonneg_right hscale (Real.rpow_nonneg hn0.le _)
    have h3 : n ^ ((s - 2) / s - ε) * n ^ (-((s - 2) / s)) = n ^ (-ε) := by
      rw [← Real.rpow_add hn0]; ring_nf
    have h4 : n ^ (-ε) ≤ n ^ (-r) :=
      Real.rpow_le_rpow_of_exponent_le hn (neg_le_neg (min_le_left _ _))
    rw [h1]; exact (h2.trans_eq h3).trans h4
  have hlin_n : δ₁ ^ 3 * (1 / n) ≤ n ^ (-r) := by
    have h1 : δ₁ ^ 3 ≤ (n ^ ((s - 2) / s - ε)) ^ 3 := pow_le_pow_left₀ hδ₁0.le hscale 3
    have h2 : (n ^ ((s - 2) / s - ε)) ^ 3 = n ^ (3 * ((s - 2) / s - ε)) := by
      rw [← Real.rpow_natCast, ← Real.rpow_mul hn0.le]; ring_nf
    have h3 : 1 / n = n ^ (-1 : ℝ) := by rw [one_div, Real.rpow_neg_one]
    have h4 : n ^ (3 * ((s - 2) / s - ε)) * n ^ (-1 : ℝ) =
        n ^ (3 * ((s - 2) / s - ε) + -1) := (Real.rpow_add hn0 _ _).symm
    have hexp : 3 * ((s - 2) / s - ε) + -1 ≤ -r := by
      have h2s : 0 < 2 / s := div_pos zero_lt_two hs_pos
      have hr2 : -(3 * ε - 2 * ((s - 2) / s)) ≤ -r := neg_le_neg (min_le_right _ _)
      have hid : 3 * ((s - 2) / s - ε) + -1 = 2 * ((s - 2) / s) - 3 * ε - 2 / s := by
        field_simp [hs_pos.ne']; ring
      linarith
    calc δ₁ ^ 3 * (1 / n)
        ≤ n ^ (3 * ((s - 2) / s - ε)) * (1 / n) :=
          mul_le_mul_of_nonneg_right (h1.trans_eq h2) (by positivity)
      _ = n ^ (3 * ((s - 2) / s - ε) + -1) := by rw [h3, h4]
      _ ≤ n ^ (-r) := Real.rpow_le_rpow_of_exponent_le hn hexp
  let M₁ := refinedBoundConst N s 1 α B T * ‖u₀‖
  let M₂ := refinedBoundConst N s 2 α B T * ‖u₀‖
  let M₃ := refinedBoundConst N s 3 α B T * ‖u₀‖
  have hM₁ : 0 ≤ M₁ := mul_nonneg (refinedBoundConst_pos hB).le (norm_nonneg _)
  have hM₂ : 0 ≤ M₂ := mul_nonneg (refinedBoundConst_pos hB).le (norm_nonneg _)
  have hM₃ : 0 ≤ M₃ := mul_nonneg (refinedBoundConst_pos hB).le (norm_nonneg _)
  let E := hsCauchyCommRate N s α B * l2CauchyConst N s α B T * (n ^ (-r) + ‖L w₀‖) +
    sobolevConst N (s - 1) * freqNorm α * M₁ * lowerInterpConst N s α B T *
      (n ^ (-r) + δ₁ * ‖L w₀‖ ^ (1 / s)) +
    hsCauchyErrPrefactor N s α B M₁ M₂ M₃ * n ^ (-r)
  have hE : 0 ≤ E := by
    have hcomm := hsCauchyCommRate_nonneg (N := N) (s := s) (α := α) hB
    have hl2 := l2CauchyConst_nonneg N s α B T
    have hsob := sobolevConst_nonneg N (s - 1)
    have ha := freqNorm_nonneg α
    have hlow := lowerInterpConst_nonneg (N := N) (s := s) (α := α) (T := T) hB
    have herr := hsCauchyErrPrefactor_nonneg (N := N) (s := s) (α := α) hB hM₁ hM₂ hM₃
    positivity
  have hf_deriv : ∀ τ ∈ Icc 0 T,
      HasDerivWithinAt (fun x ↦ D (u x - v x))
        (D (regBOVectorField hs_alg α n (u τ) - regBOVectorField hs_alg α m (v τ)))
        (Icc 0 T) τ := fun τ hτ ↦
    D.hasFDerivAt.comp_hasDerivWithinAt τ ((hu.hasDerivWithinAt hτ).sub (hv.hasDerivWithinAt hτ))
  have hf_inner : ∀ τ ∈ Icc 0 T,
      ⟪D (u τ - v τ),
        D (regBOVectorField hs_alg α n (u τ) - regBOVectorField hs_alg α m (v τ))⟫_ℝ ≤
        hsCauchyRate N s α B * ‖D (u τ - v τ)‖ ^ 2 + E * ‖D (u τ - v τ)‖ := by
    intro τ hτ
    have hstat := inner_fracDerivL2_sub_regBOVectorField_le hN hs α hn hnm (hbdd τ hτ).1
      (hbdd τ hτ).2 (hv₃_cast τ hτ) (hv₃_1 τ hτ) (hv₃_2 τ hτ) (hv₃_3 τ hτ)
    have hL2_τ : ‖L (u τ - v τ)‖ ≤ l2CauchyConst N s α B T * (n ^ (-r) + ‖L w₀‖) := by
      have h1 := hL2 τ hτ
      rw [hmax] at h1
      exact h1.trans (mul_le_mul_of_nonneg_left (add_le_add hL2_inv le_rfl)
        (l2CauchyConst_nonneg N s α B T))
    have hsub1_τ : ‖QPSobolev.castLE (sub_le_self s zero_le_one) (u τ - v τ)‖ ≤
        lowerInterpConst N s α B T * ((1 / n) ^ ((s - 2) / s) + ‖L w₀‖ ^ (1 / s)) := by
      have h1 := norm_sub_one_regBOSolution_le hN hs α hn hm hu hv hbdd τ hτ
      rwa [hmax] at h1
    have hterm2 : sobolevConst N (s - 1) * freqNorm α * (M₁ * δ₁) *
          ‖QPSobolev.castLE (sub_le_self s zero_le_one) (u τ - v τ)‖ ≤
        sobolevConst N (s - 1) * freqNorm α * M₁ * lowerInterpConst N s α B T *
          (n ^ (-r) + δ₁ * ‖L w₀‖ ^ (1 / s)) := by
      have hsob := sobolevConst_nonneg N (s - 1)
      have ha := freqNorm_nonneg α
      have hlow := lowerInterpConst_nonneg (N := N) (s := s) (α := α) (T := T) hB
      calc sobolevConst N (s - 1) * freqNorm α * (M₁ * δ₁) *
            ‖QPSobolev.castLE (sub_le_self s zero_le_one) (u τ - v τ)‖
          ≤ sobolevConst N (s - 1) * freqNorm α * (M₁ * δ₁) *
              (lowerInterpConst N s α B T * ((1 / n) ^ ((s - 2) / s) + ‖L w₀‖ ^ (1 / s))) :=
            mul_le_mul_of_nonneg_left hsub1_τ (by positivity)
        _ = sobolevConst N (s - 1) * freqNorm α * M₁ * lowerInterpConst N s α B T *
              (δ₁ * (1 / n) ^ ((s - 2) / s) + δ₁ * ‖L w₀‖ ^ (1 / s)) := by ring
        _ ≤ sobolevConst N (s - 1) * freqNorm α * M₁ * lowerInterpConst N s α B T *
              (n ^ (-r) + δ₁ * ‖L w₀‖ ^ (1 / s)) :=
            mul_le_mul_of_nonneg_left (add_le_add hinterp_n le_rfl) (by positivity)
    have hterm3 : hsCauchyErrPrefactor N s α B (M₁ * δ₁) (M₂ * δ₁ ^ 2) (M₃ * δ₁ ^ 3) * (1 / n) ≤
        hsCauchyErrPrefactor N s α B M₁ M₂ M₃ * n ^ (-r) := by
      have hδ_le3 : δ₁ ≤ δ₁ ^ 3 := by nlinarith [hδ₁]
      have hδ2_le3 : δ₁ ^ 2 ≤ δ₁ ^ 3 := by nlinarith [hδ₁]
      have hf := fracLeibnizConst_nonneg N s (s - 1)
      have hsob := sobolevConst_nonneg N (s - 1)
      have halg := algebraConst_nonneg N (s + 1)
      have ha := freqNorm_nonneg α
      have hpre : hsCauchyErrPrefactor N s α B (M₁ * δ₁) (M₂ * δ₁ ^ 2) (M₃ * δ₁ ^ 3) ≤
          hsCauchyErrPrefactor N s α B M₁ M₂ M₃ * δ₁ ^ 3 := by
        rw [hsCauchyErrPrefactor_def, hsCauchyErrPrefactor_def]
        have h1 : 4 * fracLeibnizConst N s (s - 1) * B * (M₁ * δ₁) ≤
            4 * fracLeibnizConst N s (s - 1) * B * M₁ * δ₁ ^ 3 := by
          calc 4 * fracLeibnizConst N s (s - 1) * B * (M₁ * δ₁)
              = 4 * fracLeibnizConst N s (s - 1) * B * M₁ * δ₁ := by ring
            _ ≤ 4 * fracLeibnizConst N s (s - 1) * B * M₁ * δ₁ ^ 3 :=
                mul_le_mul_of_nonneg_left hδ_le3 (by positivity)
        have h2 : sobolevConst N (s - 1) * B * (M₁ * δ₁ + M₂ * δ₁ ^ 2) ≤
            sobolevConst N (s - 1) * B * (M₁ + M₂) * δ₁ ^ 3 := by
          have hs_bd : M₁ * δ₁ + M₂ * δ₁ ^ 2 ≤ (M₁ + M₂) * δ₁ ^ 3 := by
            calc M₁ * δ₁ + M₂ * δ₁ ^ 2
                ≤ M₁ * δ₁ ^ 3 + M₂ * δ₁ ^ 3 :=
                  add_le_add (mul_le_mul_of_nonneg_left hδ_le3 hM₁)
                    (mul_le_mul_of_nonneg_left hδ2_le3 hM₂)
              _ = (M₁ + M₂) * δ₁ ^ 3 := by ring
          calc sobolevConst N (s - 1) * B * (M₁ * δ₁ + M₂ * δ₁ ^ 2)
              ≤ sobolevConst N (s - 1) * B * ((M₁ + M₂) * δ₁ ^ 3) :=
                mul_le_mul_of_nonneg_left hs_bd (by positivity)
            _ = sobolevConst N (s - 1) * B * (M₁ + M₂) * δ₁ ^ 3 := by ring
        have h3 : algebraConst N (s + 1) * (M₁ * δ₁) * (M₂ * δ₁ ^ 2) =
            algebraConst N (s + 1) * M₁ * M₂ * δ₁ ^ 3 := by ring
        calc freqNorm α ^ 3 * (M₃ * δ₁ ^ 3) +
              (4 * fracLeibnizConst N s (s - 1) * B * (M₁ * δ₁) +
                sobolevConst N (s - 1) * B * (M₁ * δ₁ + M₂ * δ₁ ^ 2) +
                algebraConst N (s + 1) * (M₁ * δ₁) * (M₂ * δ₁ ^ 2)) * freqNorm α ^ 2
            ≤ freqNorm α ^ 3 * M₃ * δ₁ ^ 3 +
              (4 * fracLeibnizConst N s (s - 1) * B * M₁ * δ₁ ^ 3 +
                sobolevConst N (s - 1) * B * (M₁ + M₂) * δ₁ ^ 3 +
                algebraConst N (s + 1) * M₁ * M₂ * δ₁ ^ 3) * freqNorm α ^ 2 :=
              add_le_add (le_of_eq (by ring))
                (mul_le_mul_of_nonneg_right (add_le_add (add_le_add h1 h2) h3.le) (sq_nonneg _))
          _ = hsCauchyErrPrefactor N s α B M₁ M₂ M₃ * δ₁ ^ 3 := by
              rw [hsCauchyErrPrefactor_def]; ring
      calc hsCauchyErrPrefactor N s α B (M₁ * δ₁) (M₂ * δ₁ ^ 2) (M₃ * δ₁ ^ 3) * (1 / n)
          ≤ (hsCauchyErrPrefactor N s α B M₁ M₂ M₃ * δ₁ ^ 3) * (1 / n) :=
            mul_le_mul_of_nonneg_right hpre (div_nonneg zero_le_one hn0.le)
        _ = hsCauchyErrPrefactor N s α B M₁ M₂ M₃ * (δ₁ ^ 3 * (1 / n)) := by ring
        _ ≤ hsCauchyErrPrefactor N s α B M₁ M₂ M₃ * n ^ (-r) :=
            mul_le_mul_of_nonneg_left hlin_n
              (hsCauchyErrPrefactor_nonneg (N := N) (s := s) (α := α) hB hM₁ hM₂ hM₃)
    have hcoeff_le : hsCauchyCommRate N s α B * ‖L (u τ - v τ)‖ +
          sobolevConst N (s - 1) * freqNorm α * (M₁ * δ₁) *
            ‖QPSobolev.castLE (sub_le_self s zero_le_one) (u τ - v τ)‖ +
          hsCauchyErrPrefactor N s α B (M₁ * δ₁) (M₂ * δ₁ ^ 2) (M₃ * δ₁ ^ 3) * (1 / n) ≤ E := by
      have hterm1 : hsCauchyCommRate N s α B * ‖L (u τ - v τ)‖ ≤
          hsCauchyCommRate N s α B * l2CauchyConst N s α B T * (n ^ (-r) + ‖L w₀‖) :=
        (mul_le_mul_of_nonneg_left hL2_τ (hsCauchyCommRate_nonneg hB)).trans_eq (by ring)
      exact add_le_add (add_le_add hterm1 hterm2) hterm3
    refine hstat.trans ?_
    exact add_le_add le_rfl (mul_le_mul_of_nonneg_right hcoeff_le (norm_nonneg _))
  have hgron := norm_le_add_mul_exp_of_inner_le (hsCauchyRate_nonneg hB) hE hf_deriv hf_inner t ht
  have hinit_eq : D (u 0 - v 0) = D w₀ := by dsimp [w₀]; rw [hu.init, hv.init]
  rw [hinit_eq] at hgron
  have hDw₀ : ‖D w₀‖ ≤ ‖w₀‖ := QPSobolev.norm_fracDerivL2_le hs_nn w₀
  have hLw₀ : ‖L w₀‖ ≤ ‖w₀‖ := QPSobolev.norm_toL2_le hs_nn w₀
  have hrate_nn := hsCauchyRate_nonneg (N := N) (s := s) (α := α) hB
  have hexp_le : Real.exp (hsCauchyRate N s α B * t) ≤ Real.exp (hsCauchyRate N s α B * T) :=
    Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left ht.2 hrate_nn)
  let C_err := hsCauchyCommRate N s α B * l2CauchyConst N s α B T +
    sobolevConst N (s - 1) * freqNorm α * M₁ * lowerInterpConst N s α B T +
    hsCauchyErrPrefactor N s α B M₁ M₂ M₃
  have hC_err_nn : 0 ≤ C_err := by
    have hcomm := hsCauchyCommRate_nonneg (N := N) (s := s) (α := α) hB
    have hl2 := l2CauchyConst_nonneg N s α B T
    have hsob := sobolevConst_nonneg N (s - 1)
    have ha := freqNorm_nonneg α
    have hlow := lowerInterpConst_nonneg (N := N) (s := s) (α := α) (T := T) hB
    have herr := hsCauchyErrPrefactor_nonneg (N := N) (s := s) (α := α) hB hM₁ hM₂ hM₃
    positivity
  have hE_le : E ≤ C_err * (n ^ (-r) + δ₁ * ‖L w₀‖ ^ (1 / s) + ‖w₀‖) := by
    have hcomm := hsCauchyCommRate_nonneg (N := N) (s := s) (α := α) hB
    have hl2 := l2CauchyConst_nonneg N s α B T
    have hsob := sobolevConst_nonneg N (s - 1)
    have ha := freqNorm_nonneg α
    have hlow := lowerInterpConst_nonneg (N := N) (s := s) (α := α) (T := T) hB
    have herr := hsCauchyErrPrefactor_nonneg (N := N) (s := s) (α := α) hB hM₁ hM₂ hM₃
    have ha1 : hsCauchyCommRate N s α B * l2CauchyConst N s α B T * (n ^ (-r) + ‖L w₀‖) ≤
        hsCauchyCommRate N s α B * l2CauchyConst N s α B T *
          (n ^ (-r) + δ₁ * ‖L w₀‖ ^ (1 / s) + ‖w₀‖) :=
      mul_le_mul_of_nonneg_left
        (by linarith [hLw₀, mul_nonneg hδ₁0.le (Real.rpow_nonneg (norm_nonneg (L w₀)) (1 / s))])
        (mul_nonneg hcomm hl2)
    have ha2 : sobolevConst N (s - 1) * freqNorm α * M₁ * lowerInterpConst N s α B T *
          (n ^ (-r) + δ₁ * ‖L w₀‖ ^ (1 / s)) ≤
        sobolevConst N (s - 1) * freqNorm α * M₁ * lowerInterpConst N s α B T *
          (n ^ (-r) + δ₁ * ‖L w₀‖ ^ (1 / s) + ‖w₀‖) :=
      mul_le_mul_of_nonneg_left (le_add_of_nonneg_right (norm_nonneg w₀)) (by positivity)
    have ha3 : hsCauchyErrPrefactor N s α B M₁ M₂ M₃ * n ^ (-r) ≤
        hsCauchyErrPrefactor N s α B M₁ M₂ M₃ *
          (n ^ (-r) + δ₁ * ‖L w₀‖ ^ (1 / s) + ‖w₀‖) :=
      mul_le_mul_of_nonneg_left
        (by linarith [mul_nonneg hδ₁0.le (Real.rpow_nonneg (norm_nonneg (L w₀)) (1 / s)),
          norm_nonneg w₀]) herr
    dsimp only [E, C_err]; linarith
  have hS_nn : 0 ≤ n ^ (-r) + δ₁ * ‖L w₀‖ ^ (1 / s) + ‖w₀‖ := by
    positivity [Real.rpow_nonneg hn0.le (-r), Real.rpow_nonneg (norm_nonneg (L w₀)) (1 / s)]
  have hDw_t : ‖D (u t - v t)‖ ≤ (1 + C_err * T) * Real.exp (hsCauchyRate N s α B * T) *
      (n ^ (-r) + δ₁ * ‖L w₀‖ ^ (1 / s) + ‖w₀‖) := by
    have h1 : ‖D w₀‖ + E * t ≤
        (1 + C_err * T) * (n ^ (-r) + δ₁ * ‖L w₀‖ ^ (1 / s) + ‖w₀‖) := by
      have hw_le : ‖D w₀‖ ≤ 1 * (n ^ (-r) + δ₁ * ‖L w₀‖ ^ (1 / s) + ‖w₀‖) := by
        linarith [hDw₀, Real.rpow_nonneg hn0.le (-r),
          mul_nonneg hδ₁0.le (Real.rpow_nonneg (norm_nonneg (L w₀)) (1 / s))]
      have hEt : E * t ≤ C_err * T * (n ^ (-r) + δ₁ * ‖L w₀‖ ^ (1 / s) + ‖w₀‖) := by
        calc E * t ≤ E * T := mul_le_mul_of_nonneg_left ht.2 hE
          _ ≤ (C_err * (n ^ (-r) + δ₁ * ‖L w₀‖ ^ (1 / s) + ‖w₀‖)) * T :=
              mul_le_mul_of_nonneg_right hE_le hT0
          _ = C_err * T * (n ^ (-r) + δ₁ * ‖L w₀‖ ^ (1 / s) + ‖w₀‖) := by ring
      linarith
    calc ‖D (u t - v t)‖ ≤ (‖D w₀‖ + E * t) * Real.exp (hsCauchyRate N s α B * t) := hgron
      _ ≤ ((1 + C_err * T) * (n ^ (-r) + δ₁ * ‖L w₀‖ ^ (1 / s) + ‖w₀‖)) *
            Real.exp (hsCauchyRate N s α B * T) :=
          mul_le_mul h1 hexp_le (Real.exp_nonneg _) (by positivity)
      _ = _ := by ring
  have hLw_t : ‖L (u t - v t)‖ ≤
      l2CauchyConst N s α B T * (n ^ (-r) + δ₁ * ‖L w₀‖ ^ (1 / s) + ‖w₀‖) := by
    have h1 := hL2 t ht
    rw [hmax] at h1
    refine h1.trans (mul_le_mul_of_nonneg_left ?_ (l2CauchyConst_nonneg N s α B T))
    linarith [hL2_inv, hLw₀, mul_nonneg hδ₁0.le (Real.rpow_nonneg (norm_nonneg (L w₀)) (1 / s))]
  calc ‖u t - v t‖
      ≤ (2 : ℝ) ^ (s / 2) * (‖L (u t - v t)‖ + ‖D (u t - v t)‖) :=
        QPSobolev.norm_le_toL2_add_fracDerivL2 hs_nn (u t - v t)
    _ ≤ (2 : ℝ) ^ (s / 2) *
          (l2CauchyConst N s α B T * (n ^ (-r) + δ₁ * ‖L w₀‖ ^ (1 / s) + ‖w₀‖) +
            (1 + C_err * T) * Real.exp (hsCauchyRate N s α B * T) *
              (n ^ (-r) + δ₁ * ‖L w₀‖ ^ (1 / s) + ‖w₀‖)) :=
        mul_le_mul_of_nonneg_left (add_le_add hLw_t hDw_t) (Real.rpow_nonneg zero_le_two _)
    _ = hsCauchyConst N s α B T ‖u₀‖ * (n ^ (-r) + δ₁ * ‖L w₀‖ ^ (1 / s) + ‖w₀‖) := by
        rw [hsCauchyConst_def]; ring

/-- Deterministic $H^s_{qp}$ Cauchy estimate for solutions of the
regularized Benjamin–Ono equation starting from Bona–Smith regularized initial data
$(u_0)_{\delta_1}$ and $(u_0)_{\delta_2}$ with $1 \le \delta_1 \le \delta_2$, $1 \le n \le m$,
and $\delta_1 \le n^{(s - 2) / s - \varepsilon}$. -/
theorem norm_sub_regBOSolution_dataReg_le {s : ℝ} (hN : 2 ≤ N)
    (hs : (N : ℝ) / 2 + 1 < s) (α : Fin N → ℝ) {n m δ₁ δ₂ T B ε : ℝ} (hn : 1 ≤ n)
    (hnm : n ≤ m) (hδ₁ : 1 ≤ δ₁) (hδ : δ₁ ≤ δ₂) (hε_low : (2 / 3 : ℝ) * ((s - 2) / s) < ε)
    (hε_high : ε < (s - 2) / s) (hscale : δ₁ ≤ n ^ ((s - 2) / s - ε))
    (u₀ : QPSobolev N s) {u v : ℝ → QPSobolev N s}
    (hu : IsRegBOSolution (lt_trans (lt_add_one _) hs) α n (QPSobolev.dataReg δ₁ u₀) T u)
    (hv : IsRegBOSolution (lt_trans (lt_add_one _) hs) α m (QPSobolev.dataReg δ₂ u₀) T v)
    (hbdd : ∀ t ∈ Icc 0 T, ‖u t‖ ≤ B ∧ ‖v t‖ ≤ B) :
    ∀ t ∈ Icc 0 T,
      ‖u t - v t‖ ≤ hsCauchyConst N s α B T ‖u₀‖ *
        (n ^ (-min ε (3 * ε - 2 * ((s - 2) / s))) +
          ‖QPSobolev.dataReg δ₁ u₀ - u₀‖ + ‖QPSobolev.dataReg δ₂ u₀ - u₀‖ +
          ‖QPSobolev.dataReg δ₁ u₀ - u₀‖ ^ (1 / s) +
          ‖QPSobolev.dataReg δ₂ u₀ - u₀‖ ^ (1 / s)) := by
  intro t ht
  have hT0 : 0 ≤ T := ht.1.trans ht.2
  have hB : 0 ≤ B := (norm_nonneg (u t)).trans (hbdd t ht).1
  have hs_two : 2 < s := two_lt_of_hs hN hs
  have hs_pos : 0 < s := by linarith
  have hδ₁0 : 0 < δ₁ := lt_of_lt_of_le zero_lt_one hδ₁
  have hδ₂0 : 0 < δ₂ := lt_of_lt_of_le hδ₁0 hδ
  let hs_alg : (N : ℝ) / 2 < s := lt_trans (lt_add_one _) hs
  let hs_nn : 0 ≤ s := QPSobolev.nonneg_of_div_two_lt hs_alg
  let L := QPSobolev.toL2 (N := N) hs_nn
  have hcore := norm_sub_regBOSolution_dataReg_left_le hN hs α hn hnm hδ₁ hε_low hε_high hscale
    u₀ (QPSobolev.dataReg δ₂ u₀) hu hv hbdd t ht
  have hdiff_hs : ‖QPSobolev.dataReg δ₁ u₀ - QPSobolev.dataReg δ₂ u₀‖ ≤
      ‖QPSobolev.dataReg δ₁ u₀ - u₀‖ + ‖QPSobolev.dataReg δ₂ u₀ - u₀‖ := by
    calc ‖QPSobolev.dataReg δ₁ u₀ - QPSobolev.dataReg δ₂ u₀‖
        = ‖(QPSobolev.dataReg δ₁ u₀ - u₀) - (QPSobolev.dataReg δ₂ u₀ - u₀)‖ := by abel_nf
      _ ≤ ‖QPSobolev.dataReg δ₁ u₀ - u₀‖ + ‖QPSobolev.dataReg δ₂ u₀ - u₀‖ := norm_sub_le _ _
  have hL2_bd : ‖L (QPSobolev.dataReg δ₁ u₀ - QPSobolev.dataReg δ₂ u₀)‖ ≤
      δ₁ ^ (-s) * (‖QPSobolev.dataReg δ₁ u₀ - u₀‖ + ‖QPSobolev.dataReg δ₂ u₀ - u₀‖) := by
    have h1 := QPSobolev.norm_toL2_dataReg_sub_le hs_nn hδ₁0 u₀
    have h2 := QPSobolev.norm_toL2_dataReg_sub_le hs_nn hδ₂0 u₀
    have hδ_neg : δ₂ ^ (-s) ≤ δ₁ ^ (-s) :=
      Real.rpow_le_rpow_of_nonpos hδ₁0 hδ (by linarith)
    have h2' : ‖L (QPSobolev.dataReg δ₂ u₀ - u₀)‖ ≤
        δ₁ ^ (-s) * ‖QPSobolev.dataReg δ₂ u₀ - u₀‖ :=
      h2.trans (mul_le_mul_of_nonneg_right hδ_neg (norm_nonneg _))
    calc ‖L (QPSobolev.dataReg δ₁ u₀ - QPSobolev.dataReg δ₂ u₀)‖
        = ‖L (QPSobolev.dataReg δ₁ u₀ - u₀) - L (QPSobolev.dataReg δ₂ u₀ - u₀)‖ := by
          rw [← map_sub]; congr 1; abel
      _ ≤ ‖L (QPSobolev.dataReg δ₁ u₀ - u₀)‖ + ‖L (QPSobolev.dataReg δ₂ u₀ - u₀)‖ :=
          norm_sub_le _ _
      _ ≤ δ₁ ^ (-s) * ‖QPSobolev.dataReg δ₁ u₀ - u₀‖ +
            δ₁ ^ (-s) * ‖QPSobolev.dataReg δ₂ u₀ - u₀‖ := add_le_add h1 h2'
      _ = δ₁ ^ (-s) * (‖QPSobolev.dataReg δ₁ u₀ - u₀‖ + ‖QPSobolev.dataReg δ₂ u₀ - u₀‖) := by
          ring
  have hθ0 : 0 < 1 / s := one_div_pos.mpr hs_pos
  have hθ1 : 1 / s ≤ 1 := (div_le_one hs_pos).mpr (by linarith)
  have hL2_rpow : δ₁ * ‖L (QPSobolev.dataReg δ₁ u₀ - QPSobolev.dataReg δ₂ u₀)‖ ^ (1 / s) ≤
      ‖QPSobolev.dataReg δ₁ u₀ - u₀‖ ^ (1 / s) +
        ‖QPSobolev.dataReg δ₂ u₀ - u₀‖ ^ (1 / s) := by
    have h1 : ‖L (QPSobolev.dataReg δ₁ u₀ - QPSobolev.dataReg δ₂ u₀)‖ ^ (1 / s) ≤
        (δ₁ ^ (-s) * (‖QPSobolev.dataReg δ₁ u₀ - u₀‖ +
          ‖QPSobolev.dataReg δ₂ u₀ - u₀‖)) ^ (1 / s) :=
      Real.rpow_le_rpow (norm_nonneg _) hL2_bd hθ0.le
    have h2 : (δ₁ ^ (-s) * (‖QPSobolev.dataReg δ₁ u₀ - u₀‖ +
          ‖QPSobolev.dataReg δ₂ u₀ - u₀‖)) ^ (1 / s) =
        δ₁ ^ (-1 : ℝ) * (‖QPSobolev.dataReg δ₁ u₀ - u₀‖ +
          ‖QPSobolev.dataReg δ₂ u₀ - u₀‖) ^ (1 / s) := by
      rw [Real.mul_rpow (Real.rpow_nonneg hδ₁0.le _) (by positivity),
        ← Real.rpow_mul hδ₁0.le]
      congr 2; field_simp [hs_pos.ne']
    have h3 : (‖QPSobolev.dataReg δ₁ u₀ - u₀‖ + ‖QPSobolev.dataReg δ₂ u₀ - u₀‖) ^ (1 / s) ≤
        ‖QPSobolev.dataReg δ₁ u₀ - u₀‖ ^ (1 / s) +
          ‖QPSobolev.dataReg δ₂ u₀ - u₀‖ ^ (1 / s) :=
      add_rpow_le (norm_nonneg _) (norm_nonneg _) hθ0 hθ1
    calc δ₁ * ‖L (QPSobolev.dataReg δ₁ u₀ - QPSobolev.dataReg δ₂ u₀)‖ ^ (1 / s)
        ≤ δ₁ * (δ₁ ^ (-1 : ℝ) * (‖QPSobolev.dataReg δ₁ u₀ - u₀‖ ^ (1 / s) +
            ‖QPSobolev.dataReg δ₂ u₀ - u₀‖ ^ (1 / s))) :=
          mul_le_mul_of_nonneg_left ((h1.trans_eq h2).trans
            (mul_le_mul_of_nonneg_left h3 (Real.rpow_nonneg hδ₁0.le _))) hδ₁0.le
      _ = (δ₁ * δ₁⁻¹) * (‖QPSobolev.dataReg δ₁ u₀ - u₀‖ ^ (1 / s) +
            ‖QPSobolev.dataReg δ₂ u₀ - u₀‖ ^ (1 / s)) := by rw [Real.rpow_neg_one]; ring
      _ = ‖QPSobolev.dataReg δ₁ u₀ - u₀‖ ^ (1 / s) +
            ‖QPSobolev.dataReg δ₂ u₀ - u₀‖ ^ (1 / s) := by
          rw [mul_inv_cancel₀ hδ₁0.ne', one_mul]
  refine hcore.trans (mul_le_mul_of_nonneg_left ?_ (hsCauchyConst_pos hB hT0 (norm_nonneg _)).le)
  linarith [hdiff_hs, hL2_rpow]

/-- Compact-uniform $H^s_{qp}$ Cauchy estimate: for any compact
$\mathcal{K} \subseteq H^s_{qp}$ ($N \ge 2$, $s > N/2 + 1$), common $(T, B)$, admissible
exponent $\varepsilon \in (\frac{2}{3}\frac{s - 2}{s}, \frac{s - 2}{s})$, and tolerance
$\eta > 0$, there exists $M > 1$ such that
$\|u_{n,\delta_1}(t) - u_{m,\delta_2}(t)\|_{H^s_{qp}} < \eta$
uniformly on $[0, T]$ and for all $u_0 \in \mathcal{K}$ whenever $\delta_2 \ge \delta_1 \ge M$,
$m \ge n \ge 1$, and $\delta_1 \le n^{(s - 2)/s - \varepsilon}$. -/
theorem tendsto_uniform_regBOSolution_isCompact {s : ℝ} (hN : 2 ≤ N)
    (hs : (N : ℝ) / 2 + 1 < s) (α : Fin N → ℝ) {K : Set (QPSobolev N s)} (hK : IsCompact K)
    {T B ε η : ℝ} (hT : 0 ≤ T) (hε_low : (2 / 3 : ℝ) * ((s - 2) / s) < ε)
    (hε_high : ε < (s - 2) / s) (hη : 0 < η) :
    ∃ M > (1 : ℝ), ∀ (δ₁ δ₂ n m : ℝ), M ≤ δ₁ → δ₁ ≤ δ₂ → 1 ≤ n → n ≤ m →
      δ₁ ≤ n ^ ((s - 2) / s - ε) → ∀ u₀ ∈ K, ∀ (u v : ℝ → QPSobolev N s),
        IsRegBOSolution (lt_trans (lt_add_one _) hs) α n (QPSobolev.dataReg δ₁ u₀) T u →
        IsRegBOSolution (lt_trans (lt_add_one _) hs) α m (QPSobolev.dataReg δ₂ u₀) T v →
        (∀ t ∈ Icc 0 T, ‖u t‖ ≤ B ∧ ‖v t‖ ≤ B) →
        ∀ t ∈ Icc 0 T, ‖u t - v t‖ < η := by
  obtain ⟨R_raw, hR_raw⟩ := hK.isBounded.subset_closedBall 0
  let R₀ : ℝ := max R_raw 0
  have hR₀ : 0 ≤ R₀ := le_max_right _ _
  let B' : ℝ := max B 0
  have hB' : 0 ≤ B' := le_max_right _ _
  let C : ℝ := hsCauchyConst N s α B' T R₀
  have hC : 0 < C := hsCauchyConst_pos hB' hT hR₀
  have hs_two : 2 < s := two_lt_of_hs hN hs
  have hs_pos : 0 < s := by linarith
  obtain ⟨hr_pos, _⟩ := decay_exponent_pos hs_two hε_low hε_high
  set r : ℝ := min ε (3 * ε - 2 * ((s - 2) / s))
  set θ : ℝ := (s - 2) / s - ε
  have hθ : 0 < θ := sub_pos.mpr hε_high
  let η₁ : ℝ := η / (6 * C)
  have hη₁ : 0 < η₁ := by positivity
  let η₂ : ℝ := (η / (6 * C)) ^ s
  have hη₂ : 0 < η₂ := Real.rpow_pos_of_pos hη₁ s
  obtain ⟨M₁, hM₁⟩ := QPSobolev.uniform_dataReg_sub_of_isCompact hK (min η₁ η₂) (lt_min hη₁ hη₂)
  let M_n : ℝ := (6 * C / η) ^ (θ / r)
  let M : ℝ := max (max (M₁ + 1) 2) M_n
  refine ⟨M, lt_of_lt_of_le (by norm_num) ((le_max_right (M₁ + 1) 2).trans (le_max_left _ _)), ?_⟩
  intro δ₁ δ₂ n m hMδ₁ hδ hn hnm hscale u₀ hu₀ u v hu hv hbdd t ht
  have hB : 0 ≤ B := (norm_nonneg (u t)).trans (hbdd t ht).1
  have hB'_eq : B' = B := max_eq_left hB
  have hδ₁ : 1 ≤ δ₁ := by
    have : (2 : ℝ) ≤ δ₁ := ((le_max_right (M₁ + 1) 2).trans (le_max_left _ _)).trans hMδ₁
    linarith
  have hδ₁0 : 0 < δ₁ := lt_of_lt_of_le zero_lt_one hδ₁
  have hn0 : 0 < n := lt_of_lt_of_le zero_lt_one hn
  have hu₀_R : ‖u₀‖ ≤ R₀ := by
    have hmem := hR_raw hu₀
    rw [mem_closedBall, dist_zero_right] at hmem
    exact hmem.trans (le_max_left _ _)
  have hC_u₀ : hsCauchyConst N s α B T ‖u₀‖ ≤ C := by
    dsimp only [C]; rw [hB'_eq]
    exact hsCauchyConst_mono_R₀ hB hT (norm_nonneg _) hu₀_R
  have hcore := norm_sub_regBOSolution_dataReg_le hN hs α hn hnm hδ₁ hδ hε_low hε_high hscale
    u₀ hu hv hbdd t ht
  have hδ₁_gt_M1 : M₁ < δ₁ := by
    have hle : M₁ + 1 ≤ δ₁ := ((le_max_left (M₁ + 1) 2).trans (le_max_left _ _)).trans hMδ₁
    linarith
  have hδ₂_gt_M1 : M₁ < δ₂ := hδ₁_gt_M1.trans_le hδ
  have hlt1 := hM₁ δ₁ hδ₁_gt_M1 u₀ hu₀
  have hlt2 := hM₁ δ₂ hδ₂_gt_M1 u₀ hu₀
  have hdiff1 : ‖QPSobolev.dataReg δ₁ u₀ - u₀‖ < η / (6 * C) := hlt1.trans_le (min_le_left _ _)
  have hdiff2 : ‖QPSobolev.dataReg δ₂ u₀ - u₀‖ < η / (6 * C) := hlt2.trans_le (min_le_left _ _)
  have hs_inv_pos : 0 < 1 / s := one_div_pos.mpr hs_pos
  have hη₂_rpow : η₂ ^ (1 / s) = η / (6 * C) := by
    dsimp only [η₂]
    rw [← Real.rpow_mul hη₁.le, mul_one_div_cancel hs_pos.ne', Real.rpow_one]
  have hrpow1 : ‖QPSobolev.dataReg δ₁ u₀ - u₀‖ ^ (1 / s) < η / (6 * C) :=
    (Real.rpow_lt_rpow (norm_nonneg _) (hlt1.trans_le (min_le_right _ _))
      hs_inv_pos).trans_eq hη₂_rpow
  have hrpow2 : ‖QPSobolev.dataReg δ₂ u₀ - u₀‖ ^ (1 / s) < η / (6 * C) :=
    (Real.rpow_lt_rpow (norm_nonneg _) (hlt2.trans_le (min_le_right _ _))
      hs_inv_pos).trans_eq hη₂_rpow
  have h_nr : 6 * C / η ≤ n ^ r := by
    have hrθ : 0 ≤ r / θ := div_nonneg hr_pos.le hθ.le
    calc 6 * C / η = ((6 * C / η) ^ (θ / r)) ^ (r / θ) := by
          rw [← Real.rpow_mul (by positivity),
            show (θ / r) * (r / θ) = 1 by field_simp [hr_pos.ne', hθ.ne'], Real.rpow_one]
      _ ≤ δ₁ ^ (r / θ) :=
          Real.rpow_le_rpow (by positivity) ((le_max_right _ _).trans hMδ₁) hrθ
      _ ≤ (n ^ θ) ^ (r / θ) := Real.rpow_le_rpow hδ₁0.le hscale hrθ
      _ = n ^ r := by rw [← Real.rpow_mul hn0.le, mul_div_cancel₀ _ hθ.ne']
  have h_n_neg_r : n ^ (-r) ≤ η / (6 * C) := by
    rw [Real.rpow_neg hn0.le, ← one_div]
    calc 1 / n ^ r ≤ 1 / (6 * C / η) := one_div_le_one_div_of_le (by positivity) h_nr
      _ = η / (6 * C) := by field_simp
  have hsum_lt : n ^ (-r) + ‖QPSobolev.dataReg δ₁ u₀ - u₀‖ +
        ‖QPSobolev.dataReg δ₂ u₀ - u₀‖ + ‖QPSobolev.dataReg δ₁ u₀ - u₀‖ ^ (1 / s) +
        ‖QPSobolev.dataReg δ₂ u₀ - u₀‖ ^ (1 / s) <
      5 * (η / (6 * C)) := by linarith
  have hsum_nn : 0 ≤ n ^ (-r) + ‖QPSobolev.dataReg δ₁ u₀ - u₀‖ +
      ‖QPSobolev.dataReg δ₂ u₀ - u₀‖ + ‖QPSobolev.dataReg δ₁ u₀ - u₀‖ ^ (1 / s) +
      ‖QPSobolev.dataReg δ₂ u₀ - u₀‖ ^ (1 / s) :=
    add_nonneg (add_nonneg (add_nonneg (add_nonneg (Real.rpow_nonneg hn0.le (-r))
      (norm_nonneg _)) (norm_nonneg _)) (Real.rpow_nonneg (norm_nonneg _) (1 / s)))
      (Real.rpow_nonneg (norm_nonneg _) (1 / s))
  calc ‖u t - v t‖
      ≤ hsCauchyConst N s α B T ‖u₀‖ *
          (n ^ (-r) + ‖QPSobolev.dataReg δ₁ u₀ - u₀‖ +
            ‖QPSobolev.dataReg δ₂ u₀ - u₀‖ + ‖QPSobolev.dataReg δ₁ u₀ - u₀‖ ^ (1 / s) +
            ‖QPSobolev.dataReg δ₂ u₀ - u₀‖ ^ (1 / s)) := hcore
    _ ≤ C *
          (n ^ (-r) + ‖QPSobolev.dataReg δ₁ u₀ - u₀‖ +
            ‖QPSobolev.dataReg δ₂ u₀ - u₀‖ + ‖QPSobolev.dataReg δ₁ u₀ - u₀‖ ^ (1 / s) +
            ‖QPSobolev.dataReg δ₂ u₀ - u₀‖ ^ (1 / s)) :=
        mul_le_mul_of_nonneg_right hC_u₀ hsum_nn
    _ < C * (5 * (η / (6 * C))) := mul_lt_mul_of_pos_left hsum_lt hC
    _ = 5 / 6 * η := by field_simp [hC.ne']
    _ < η := by linarith

end HsCauchyEstimate

end Papers.arxiv_2412_12457

end

