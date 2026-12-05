module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Zecheng Gan, Xuanzhao Gao, Jiuyang Liang,
   Zhenli Xu, "Random Batch Ewald Method for Dielectrically Confined Coulomb Systems",
   arXiv:2405.06333 (v1), https://arxiv.org/abs/2405.06333. Original paper copyright (c) 2025
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2405_06333.Ewald2DSummation

import Mathlib.Analysis.Normed.Group.Tannery
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Topology.Algebra.InfiniteSum.NatInt
import Mathlib.Topology.Algebra.InfiniteSum.Real

/-!
# Dielectric Polarization Kernels and Cross-Layer Quasi-2D Fourier Expansion

This module formalizes the geometric separation bounds, Fourier polarization kernels
$\zeta(h)$ and $\beta_{ij}(h)$ (`\label{eq::34}`--`\label{eq::36}`, `new.tex:565--576`), the
counterexample refuting the swapped $\lfloor l/2 \rfloor \leftrightarrow \lceil l/2 \rceil$
inline formula in `new.tex:523`, and the cross-layer quasi-2D Coulomb Fourier identity
(`new.tex:558--566`) from `arXiv:2405.06333v1`.

## Main declarations

- `Papers.arxiv_2405_06333.imageZPlus_sub_ge`, `sub_imageZMinus_ge`, `abs_sub_imageZPlus_le`,
  `abs_sub_imageZMinus_le`: vertical separation bounds for planar image charges.
- `Papers.arxiv_2405_06333.dielectricZeta`, `dielectricBetaSeries`, `dielectricBetaClosedForm`:
  Fourier polarization factors $\zeta(h)$ and $\beta_{ij}(h)$.
- `Papers.arxiv_2405_06333.dielectricBetaSeries_eq_closedForm`: Eq. (3.6) (`new.tex:570`).
- `Papers.arxiv_2405_06333.dielectricBetaLiteralSeries_ne_closedForm`: counterexample to the
  swapped floor/ceiling exponents in `new.tex:523`.
- `Papers.arxiv_2405_06333.crossCoulombQ2D_eq_fourier`: exact 2D Fourier expansion for
  vertically separated charge-neutral layers.
-/

public section

noncomputable section

namespace Papers.arxiv_2405_06333

open MeasureTheory Complex Real Filter Set Asymptotics
open scoped BigOperators Topology FourierTransform RealInnerProductSpace

/-! ### 1. Image vertical separations and reflection-factor bounds -/

/-- For $z_i, z_j \in [0, H]$ and $l \ge 1$, the $l$-th top image satisfies
$z_{j+}^{(l)} - z_i \ge (l - 1) H \ge 0$. -/
theorem imageZPlus_sub_ge {H zi zj : ℝ} (_hH : 0 ≤ H) (_hzi0 : 0 ≤ zi) (hziH : zi ≤ H)
    (hzj0 : 0 ≤ zj) (hzjH : zj ≤ H) {l : ℕ} (hl : 1 ≤ l) :
    ((l - 1 : ℕ) : ℝ) * H ≤ imageZPlus H zj l - zi := by
  rw [imageZPlus_def]
  rcases Nat.even_or_odd' l with ⟨k, rfl | rfl⟩
  · have hk1 : 1 ≤ k := by omega
    have hpow : (-1 : ℝ) ^ (2 * k) = 1 := Even.neg_one_pow ⟨k, by ring⟩
    have hdiv : (2 * k + 1) / 2 = k := by omega
    have hsub : ((2 * k - 1 : ℕ) : ℝ) = 2 * (k : ℝ) - 1 := by
      rw [Nat.cast_sub hl]; push_cast; ring
    rw [hpow, hdiv, hsub]
    nlinarith
  · have hpow : (-1 : ℝ) ^ (2 * k + 1) = -1 := Odd.neg_one_pow ⟨k, rfl⟩
    have hdiv : (2 * k + 1 + 1) / 2 = k + 1 := by omega
    have hsub : ((2 * k + 1 - 1 : ℕ) : ℝ) = 2 * (k : ℝ) := by
      have : 2 * k + 1 - 1 = 2 * k := by omega
      rw [this]; push_cast; ring
    rw [hpow, hdiv, hsub]
    push_cast
    nlinarith

/-- For $z_i, z_j \in [0, H]$ and $l \ge 1$, the $l$-th bottom image satisfies
$z_i - z_{j-}^{(l)} \ge (l - 1) H \ge 0$. -/
theorem sub_imageZMinus_ge {H zi zj : ℝ} (_hH : 0 ≤ H) (hzi0 : 0 ≤ zi) (_hziH : zi ≤ H)
    (hzj0 : 0 ≤ zj) (hzjH : zj ≤ H) {l : ℕ} (hl : 1 ≤ l) :
    ((l - 1 : ℕ) : ℝ) * H ≤ zi - imageZMinus H zj l := by
  rw [imageZMinus_def]
  rcases Nat.even_or_odd' l with ⟨k, rfl | rfl⟩
  · have hk1 : 1 ≤ k := by omega
    have hpow : (-1 : ℝ) ^ (2 * k) = 1 := Even.neg_one_pow ⟨k, by ring⟩
    have hdiv : (2 * k) / 2 = k := by omega
    have hsub : ((2 * k - 1 : ℕ) : ℝ) = 2 * (k : ℝ) - 1 := by
      rw [Nat.cast_sub hl]; push_cast; ring
    rw [hpow, hdiv, hsub]
    nlinarith
  · have hpow : (-1 : ℝ) ^ (2 * k + 1) = -1 := Odd.neg_one_pow ⟨k, rfl⟩
    have hdiv : (2 * k + 1) / 2 = k := by omega
    have hsub : ((2 * k + 1 - 1 : ℕ) : ℝ) = 2 * (k : ℝ) := by
      have : 2 * k + 1 - 1 = 2 * k := by omega
      rw [this]; push_cast; ring
    rw [hpow, hdiv, hsub]
    nlinarith

/-- For $z_i, z_j \in [0, H]$ and $l \ge 1$, $|z_i - z_{j+}^{(l)}| = z_{j+}^{(l)} - z_i$. -/
theorem abs_sub_imageZPlus_eq {H zi zj : ℝ} (hH : 0 ≤ H) (hzi0 : 0 ≤ zi) (hziH : zi ≤ H)
    (hzj0 : 0 ≤ zj) (hzjH : zj ≤ H) {l : ℕ} (hl : 1 ≤ l) :
    |zi - imageZPlus H zj l| = imageZPlus H zj l - zi := by
  have hge := imageZPlus_sub_ge hH hzi0 hziH hzj0 hzjH hl
  have hnn : 0 ≤ ((l - 1 : ℕ) : ℝ) * H := by positivity
  rw [abs_sub_comm, abs_of_nonneg (hnn.trans hge)]

/-- For $z_i, z_j \in [0, H]$ and $l \ge 1$, $|z_i - z_{j-}^{(l)}| = z_i - z_{j-}^{(l)}$. -/
theorem abs_sub_imageZMinus_eq {H zi zj : ℝ} (hH : 0 ≤ H) (hzi0 : 0 ≤ zi) (hziH : zi ≤ H)
    (hzj0 : 0 ≤ zj) (hzjH : zj ≤ H) {l : ℕ} (hl : 1 ≤ l) :
    |zi - imageZMinus H zj l| = zi - imageZMinus H zj l := by
  have hge := sub_imageZMinus_ge hH hzi0 hziH hzj0 hzjH hl
  have hnn : 0 ≤ ((l - 1 : ℕ) : ℝ) * H := by positivity
  exact abs_of_nonneg (hnn.trans hge)

/-- Upper bound $|z_i - z_{j+}^{(l)}| \le (l + 1) H$ for $z_i, z_j \in [0, H]$ and $l \ge 1$. -/
theorem abs_sub_imageZPlus_le {H zi zj : ℝ} (hH : 0 ≤ H) (hzi0 : 0 ≤ zi) (hziH : zi ≤ H)
    (hzj0 : 0 ≤ zj) (hzjH : zj ≤ H) {l : ℕ} (hl : 1 ≤ l) :
    |zi - imageZPlus H zj l| ≤ ((l + 1 : ℕ) : ℝ) * H := by
  rw [abs_sub_imageZPlus_eq hH hzi0 hziH hzj0 hzjH hl, imageZPlus_def]
  rcases Nat.even_or_odd' l with ⟨k, rfl | rfl⟩
  · have hpow : (-1 : ℝ) ^ (2 * k) = 1 := Even.neg_one_pow ⟨k, by ring⟩
    have hdiv : (2 * k + 1) / 2 = k := by omega
    rw [hpow, hdiv]; push_cast; nlinarith
  · have hpow : (-1 : ℝ) ^ (2 * k + 1) = -1 := Odd.neg_one_pow ⟨k, rfl⟩
    have hdiv : (2 * k + 1 + 1) / 2 = k + 1 := by omega
    rw [hpow, hdiv]; push_cast; nlinarith

/-- Upper bound $|z_i - z_{j-}^{(l)}| \le (l + 1) H$ for $z_i, z_j \in [0, H]$ and $l \ge 1$. -/
theorem abs_sub_imageZMinus_le {H zi zj : ℝ} (hH : 0 ≤ H) (hzi0 : 0 ≤ zi) (hziH : zi ≤ H)
    (hzj0 : 0 ≤ zj) (hzjH : zj ≤ H) {l : ℕ} (hl : 1 ≤ l) :
    |zi - imageZMinus H zj l| ≤ ((l + 1 : ℕ) : ℝ) * H := by
  rw [abs_sub_imageZMinus_eq hH hzi0 hziH hzj0 hzjH hl, imageZMinus_def]
  rcases Nat.even_or_odd' l with ⟨k, rfl | rfl⟩
  · have hpow : (-1 : ℝ) ^ (2 * k) = 1 := Even.neg_one_pow ⟨k, by ring⟩
    have hdiv : (2 * k) / 2 = k := by omega
    rw [hpow, hdiv]; push_cast; nlinarith
  · have hpow : (-1 : ℝ) ^ (2 * k + 1) = -1 := Odd.neg_one_pow ⟨k, rfl⟩
    have hdiv : (2 * k + 1) / 2 = k := by omega
    rw [hpow, hdiv]; push_cast; nlinarith

/-- Strict separation $z_i < z_{j+}^{(l)}$ on the open slab $z_i, z_j \in (0, H)$ for all
$l \ge 1$. -/
theorem lt_imageZPlus_of_openSlab {H zi zj : ℝ} (hzi0 : 0 < zi) (hziH : zi < H)
    (hzj0 : 0 < zj) (hzjH : zj < H) {l : ℕ} (hl : 1 ≤ l) :
    zi < imageZPlus H zj l := by
  have hH : 0 < H := hzi0.trans hziH
  rcases eq_or_lt_of_le hl with rfl | _
  · rw [imageZPlus_def]; norm_num; linarith
  · have hge := imageZPlus_sub_ge hH.le hzi0.le hziH.le hzj0.le hzjH.le hl
    have h1 : (1 : ℝ) ≤ ((l - 1 : ℕ) : ℝ) := by exact_mod_cast (by omega : 1 ≤ l - 1)
    nlinarith

/-- Strict separation $z_{j-}^{(l)} < z_i$ on the open slab $z_i, z_j \in (0, H)$ for all
$l \ge 1$. -/
theorem imageZMinus_lt_of_openSlab {H zi zj : ℝ} (hzi0 : 0 < zi) (hziH : zi < H)
    (hzj0 : 0 < zj) (hzjH : zj < H) {l : ℕ} (hl : 1 ≤ l) :
    imageZMinus H zj l < zi := by
  have hH : 0 < H := hzi0.trans hziH
  rcases eq_or_lt_of_le hl with rfl | _
  · rw [imageZMinus_def]; norm_num; linarith
  · have hge := sub_imageZMinus_ge hH.le hzi0.le hziH.le hzj0.le hzjH.le hl
    have h1 : (1 : ℝ) ≤ ((l - 1 : ℕ) : ℝ) := by exact_mod_cast (by omega : 1 ≤ l - 1)
    nlinarith

/-- Monotonicity of the total image-layer reflection weight: when $|\gamma_{\mathrm{top}}| \le 1$
and $|\gamma_{\mathrm{bot}}| \le 1$, $|\gamma_+^{(l+1)}| + |\gamma_-^{(l+1)}| \le
|\gamma_+^{(l)}| + |\gamma_-^{(l)}|$ for every $l \in \mathbb{N}$. -/
theorem abs_imageFactor_sum_succ_le {γtop γbot : ℝ} (hγt : |γtop| ≤ 1) (hγb : |γbot| ≤ 1)
    (l : ℕ) :
    |imageFactorPlus γtop γbot (l + 1)| + |imageFactorMinus γtop γbot (l + 1)| ≤
      |imageFactorPlus γtop γbot l| + |imageFactorMinus γtop γbot l| := by
  simp only [imageFactorPlus_def, imageFactorMinus_def, abs_mul, abs_pow]
  rcases Nat.even_or_odd' l with ⟨k, rfl | rfl⟩
  · have d1 : (2 * k + 1) / 2 = k := by omega
    have d2 : (2 * k) / 2 = k := by omega
    have d3 : (2 * k + 1 + 1) / 2 = k + 1 := by omega
    rw [d1, d2, d3]
    have ht1 : |γtop| ^ (k + 1) * |γbot| ^ k ≤ |γtop| ^ k * |γbot| ^ k := by
      rw [pow_succ |γtop| k, mul_right_comm]
      exact mul_le_of_le_one_right (by positivity) hγt
    have ht2 : |γtop| ^ k * |γbot| ^ (k + 1) ≤ |γtop| ^ k * |γbot| ^ k := by
      rw [pow_succ |γbot| k, ← mul_assoc]
      exact mul_le_of_le_one_right (by positivity) hγb
    linarith
  · have d1 : (2 * k + 1 + 1) / 2 = k + 1 := by omega
    have d2 : (2 * k + 1) / 2 = k := by omega
    have d3 : (2 * k + 1 + 1 + 1) / 2 = k + 1 := by omega
    rw [d1, d2, d3]
    have ht1 : |γtop| ^ (k + 1) * |γbot| ^ (k + 1) ≤ |γtop| ^ (k + 1) * |γbot| ^ k := by
      rw [pow_succ |γbot| k, ← mul_assoc]
      exact mul_le_of_le_one_right (by positivity) hγb
    have ht2 : |γtop| ^ (k + 1) * |γbot| ^ (k + 1) ≤ |γtop| ^ k * |γbot| ^ (k + 1) := by
      rw [pow_succ |γtop| k, mul_right_comm]
      exact mul_le_of_le_one_right (by positivity) hγt
    linarith

/-- Iterated monotonicity of $|\gamma_+^{(l)}| + |\gamma_-^{(l)}|$ across reflection levels. -/
theorem abs_imageFactor_sum_add_le {γtop γbot : ℝ} (hγt : |γtop| ≤ 1) (hγb : |γbot| ≤ 1)
    (l m : ℕ) :
    |imageFactorPlus γtop γbot (l + m)| + |imageFactorMinus γtop γbot (l + m)| ≤
      |imageFactorPlus γtop γbot l| + |imageFactorMinus γtop γbot l| := by
  induction m with
  | zero => simp
  | succ m ih => exact (abs_imageFactor_sum_succ_le hγt hγb (l + m)).trans ih

/-- Individual bound $|\gamma_\pm^{(l)}| \le 1$ when
$|\gamma_{\mathrm{top}}|, |\gamma_{\mathrm{bot}}| \le 1$. -/
theorem abs_imageFactor_le_one {γtop γbot : ℝ} (hγt : |γtop| ≤ 1) (hγb : |γbot| ≤ 1) (l : ℕ) :
    |imageFactorPlus γtop γbot l| ≤ 1 ∧ |imageFactorMinus γtop γbot l| ≤ 1 := by
  simp only [imageFactorPlus_def, imageFactorMinus_def, abs_mul, abs_pow]
  exact ⟨(mul_le_of_le_one_right (by positivity) (pow_le_one₀ (abs_nonneg _) hγb)).trans
      (pow_le_one₀ (abs_nonneg _) hγt),
    (mul_le_of_le_one_right (by positivity) (pow_le_one₀ (abs_nonneg _) hγb)).trans
      (pow_le_one₀ (abs_nonneg _) hγt)⟩

/-! ### 2. Closed-form Fourier polarization kernel $\beta_{ij}(h)$ and $\zeta(h)$ -/

/-- Geometric multiple-reflection factor
$\zeta(h) = \frac{1}{1 - \gamma_{\mathrm{top}}\gamma_{\mathrm{bot}} e^{-2hH}}$
(`\label{eq::36}`, `new.tex:575`). -/
def dielectricZeta (γtop γbot H h : ℝ) : ℝ :=
  1 / (1 - γtop * γbot * Real.exp (-2 * h * H))

theorem dielectricZeta_def (γtop γbot H h : ℝ) :
    dielectricZeta γtop γbot H h = 1 / (1 - γtop * γbot * Real.exp (-2 * h * H)) := (rfl)

/-- Exact geometric series identity Eq. (3.7) (`\label{eq::36}`, `new.tex:575`) for $h, H > 0$ and
$|\gamma_{\mathrm{top}}|, |\gamma_{\mathrm{bot}}| \le 1$. -/
theorem dielectricZeta_eq_tsum {γtop γbot H h : ℝ} (hγt : |γtop| ≤ 1) (hγb : |γbot| ≤ 1)
    (hH : 0 < H) (hh : 0 < h) :
    Summable (fun n : ℕ ↦ (γtop * γbot * Real.exp (-2 * h * H)) ^ n) ∧
      (∑' n : ℕ, (γtop * γbot * Real.exp (-2 * h * H)) ^ n) =
        dielectricZeta γtop γbot H h := by
  have hlt : |γtop * γbot * Real.exp (-2 * h * H)| < 1 := by
    rw [abs_mul, abs_mul, abs_of_pos (Real.exp_pos _)]
    have hprod : |γtop| * |γbot| ≤ 1 := (mul_le_of_le_one_right (abs_nonneg _) hγb).trans hγt
    have hexp : Real.exp (-2 * h * H) < 1 := Real.exp_lt_one_iff.mpr (by nlinarith)
    calc
      |γtop| * |γbot| * Real.exp (-2 * h * H)
          ≤ 1 * Real.exp (-2 * h * H) :=
            mul_le_mul_of_nonneg_right hprod (Real.exp_pos _).le
      _ < 1 := by linarith
  have hsum : Summable (fun n : ℕ ↦ (γtop * γbot * Real.exp (-2 * h * H)) ^ n) :=
    summable_geometric_of_abs_lt_one hlt
  refine ⟨hsum, ?_⟩
  rw [tsum_geometric_of_abs_lt_one hlt, dielectricZeta_def, one_div]

/-- Infinite reflection-series Fourier factor $\beta_{ij}(h)$ (`\label{eq::34}`, `new.tex:565`). -/
def dielectricBetaSeries (γtop γbot H zi zj h : ℝ) : ℝ :=
  ∑' k : ℕ,
    (imageFactorPlus γtop γbot (k + 1) * Real.exp (-h * |zi - imageZPlus H zj (k + 1)|) +
      imageFactorMinus γtop γbot (k + 1) * Real.exp (-h * |zi - imageZMinus H zj (k + 1)|))

theorem dielectricBetaSeries_def (γtop γbot H zi zj h : ℝ) :
    dielectricBetaSeries γtop γbot H zi zj h =
      ∑' k : ℕ,
        (imageFactorPlus γtop γbot (k + 1) * Real.exp (-h * |zi - imageZPlus H zj (k + 1)|) +
          imageFactorMinus γtop γbot (k + 1) *
            Real.exp (-h * |zi - imageZMinus H zj (k + 1)|)) := (rfl)

/-- Closed-form Fourier polarization factor $\beta_{ij}(h)$ (`new.tex:570`, Eq. 3.6). -/
def dielectricBetaClosedForm (γtop γbot H zi zj h : ℝ) : ℝ :=
  (γbot * Real.exp (-h * |zi + zj|) +
    γtop * Real.exp (-h * |2 * H - (zi + zj)|) +
    γtop * γbot * (Real.exp (-h * |2 * H - (zi - zj)|) +
      Real.exp (-h * |2 * H + (zi - zj)|))) *
    dielectricZeta γtop γbot H h

theorem dielectricBetaClosedForm_def (γtop γbot H zi zj h : ℝ) :
    dielectricBetaClosedForm γtop γbot H zi zj h =
      (γbot * Real.exp (-h * |zi + zj|) +
        γtop * Real.exp (-h * |2 * H - (zi + zj)|) +
        γtop * γbot * (Real.exp (-h * |2 * H - (zi - zj)|) +
          Real.exp (-h * |2 * H + (zi - zj)|))) *
        dielectricZeta γtop γbot H h := (rfl)

/-- Absolute summability of the image-series Fourier factor $\beta_{ij}(h)$ for $h, H > 0$,
$z_i, z_j \in [0, H]$, and $|\gamma_{\mathrm{top}}|, |\gamma_{\mathrm{bot}}| \le 1$. -/
theorem summable_dielectricBetaSeries {γtop γbot H zi zj h : ℝ}
    (hγt : |γtop| ≤ 1) (hγb : |γbot| ≤ 1) (hH : 0 < H) (hh : 0 < h)
    (hzi0 : 0 ≤ zi) (hziH : zi ≤ H) (hzj0 : 0 ≤ zj) (hzjH : zj ≤ H) :
    Summable (fun k : ℕ ↦
      imageFactorPlus γtop γbot (k + 1) * Real.exp (-h * |zi - imageZPlus H zj (k + 1)|) +
        imageFactorMinus γtop γbot (k + 1) * Real.exp (-h * |zi - imageZMinus H zj (k + 1)|)) := by
  have hlt : Real.exp (-h * H) < 1 := Real.exp_lt_one_iff.mpr (by nlinarith)
  have hs_geom := (summable_geometric_of_lt_one (Real.exp_pos _).le hlt).mul_left 2
  refine Summable.of_abs (hs_geom.of_nonneg_of_le (fun _ ↦ abs_nonneg _) fun k ↦ ?_)
  obtain ⟨hfp, hfm⟩ := abs_imageFactor_le_one hγt hγb (k + 1)
  have hp : (k : ℝ) * H ≤ |zi - imageZPlus H zj (k + 1)| := by
    rw [abs_sub_imageZPlus_eq hH.le hzi0 hziH hzj0 hzjH (Nat.succ_le_succ k.zero_le)]
    simpa using imageZPlus_sub_ge hH.le hzi0 hziH hzj0 hzjH (Nat.succ_le_succ k.zero_le)
  have hm : (k : ℝ) * H ≤ |zi - imageZMinus H zj (k + 1)| := by
    rw [abs_sub_imageZMinus_eq hH.le hzi0 hziH hzj0 hzjH (Nat.succ_le_succ k.zero_le)]
    simpa using sub_imageZMinus_ge hH.le hzi0 hziH hzj0 hzjH (Nat.succ_le_succ k.zero_le)
  have ep : Real.exp (-h * |zi - imageZPlus H zj (k + 1)|) ≤ (Real.exp (-h * H)) ^ k := by
    rw [← Real.exp_nat_mul]
    exact Real.exp_le_exp.mpr (by nlinarith)
  have em : Real.exp (-h * |zi - imageZMinus H zj (k + 1)|) ≤ (Real.exp (-h * H)) ^ k := by
    rw [← Real.exp_nat_mul]
    exact Real.exp_le_exp.mpr (by nlinarith)
  calc
    |imageFactorPlus γtop γbot (k + 1) * Real.exp (-h * |zi - imageZPlus H zj (k + 1)|) +
        imageFactorMinus γtop γbot (k + 1) * Real.exp (-h * |zi - imageZMinus H zj (k + 1)|)|
        ≤ |imageFactorPlus γtop γbot (k + 1)| * Real.exp (-h * |zi - imageZPlus H zj (k + 1)|) +
            |imageFactorMinus γtop γbot (k + 1)| *
              Real.exp (-h * |zi - imageZMinus H zj (k + 1)|) := by
          refine (abs_add_le _ _).trans ?_
          rw [abs_mul, abs_mul, abs_of_pos (Real.exp_pos _), abs_of_pos (Real.exp_pos _)]
    _ ≤ 1 * (Real.exp (-h * H)) ^ k + 1 * (Real.exp (-h * H)) ^ k :=
          add_le_add (mul_le_mul hfp ep (Real.exp_pos _).le zero_le_one)
            (mul_le_mul hfm em (Real.exp_pos _).le zero_le_one)
    _ = 2 * (Real.exp (-h * H)) ^ k := by ring

/-- Exact closed-form evaluation Eq. (3.6) (`new.tex:570`) of $\beta_{ij}(h)$ for $z_i, z_j \in
[0, H]$, $h > 0$, $H > 0$, and $|\gamma_{\mathrm{top}}|, |\gamma_{\mathrm{bot}}| \le 1$. -/
theorem dielectricBetaSeries_eq_closedForm {γtop γbot H zi zj h : ℝ}
    (hγt : |γtop| ≤ 1) (hγb : |γbot| ≤ 1) (hH : 0 < H) (hh : 0 < h)
    (hzi0 : 0 ≤ zi) (hziH : zi ≤ H) (hzj0 : 0 ≤ zj) (hzjH : zj ≤ H) :
    dielectricBetaSeries γtop γbot H zi zj h =
      dielectricBetaClosedForm γtop γbot H zi zj h := by
  let term : ℕ → ℝ := fun k ↦
    imageFactorPlus γtop γbot (k + 1) * Real.exp (-h * |zi - imageZPlus H zj (k + 1)|) +
      imageFactorMinus γtop γbot (k + 1) * Real.exp (-h * |zi - imageZMinus H zj (k + 1)|)
  have hs : Summable term :=
    summable_dielectricBetaSeries hγt hγb hH hh hzi0 hziH hzj0 hzjH
  have hs_even : Summable (fun n : ℕ ↦ term (2 * n)) :=
    hs.comp_injective fun _ _ h ↦ by omega
  have hs_odd : Summable (fun n : ℕ ↦ term (2 * n + 1)) :=
    hs.comp_injective fun _ _ h ↦ by omega
  obtain ⟨hzeta_sum, hzeta_eq⟩ := dielectricZeta_eq_tsum hγt hγb hH hh
  have heven_eq : ∀ n : ℕ, term (2 * n) =
      (γtop * Real.exp (-h * |2 * H - (zi + zj)|) + γbot * Real.exp (-h * |zi + zj|)) *
        (γtop * γbot * Real.exp (-2 * h * H)) ^ n := by
    intro n
    dsimp [term]
    rw [abs_sub_imageZPlus_eq hH.le hzi0 hziH hzj0 hzjH (by omega),
      abs_sub_imageZMinus_eq hH.le hzi0 hziH hzj0 hzjH (by omega),
      imageFactorPlus_def, imageFactorMinus_def, imageZPlus_def, imageZMinus_def]
    have d1 : (2 * n + 1 + 1) / 2 = n + 1 := by omega
    have d2 : (2 * n + 1) / 2 = n := by omega
    have hp : (-1 : ℝ) ^ (2 * n + 1) = -1 := Odd.neg_one_pow ⟨n, rfl⟩
    rw [d1, d2, hp, abs_of_nonneg (by linarith : 0 ≤ 2 * H - (zi + zj)),
      abs_of_nonneg (by linarith : 0 ≤ zi + zj)]
    push_cast
    have e1 : -h * (-1 * zj + 2 * ((n : ℝ) + 1) * H - zi) =
        -h * (2 * H - (zi + zj)) + (n : ℝ) * (-2 * h * H) := by ring
    have e2 : -h * (zi - (-1 * zj - 2 * (n : ℝ) * H)) =
        -h * (zi + zj) + (n : ℝ) * (-2 * h * H) := by ring
    rw [e1, e2, Real.exp_add, Real.exp_add, Real.exp_nat_mul, mul_pow, mul_pow, pow_succ]
    ring
  have hodd_eq : ∀ n : ℕ, term (2 * n + 1) =
      (γtop * γbot * (Real.exp (-h * |2 * H - (zi - zj)|) +
        Real.exp (-h * |2 * H + (zi - zj)|))) *
        (γtop * γbot * Real.exp (-2 * h * H)) ^ n := by
    intro n
    dsimp [term]
    rw [abs_sub_imageZPlus_eq hH.le hzi0 hziH hzj0 hzjH (by omega),
      abs_sub_imageZMinus_eq hH.le hzi0 hziH hzj0 hzjH (by omega),
      imageFactorPlus_def, imageFactorMinus_def, imageZPlus_def, imageZMinus_def]
    have d1 : (2 * n + 1 + 1 + 1) / 2 = n + 1 := by omega
    have d2 : (2 * n + 1 + 1) / 2 = n + 1 := by omega
    have hp : (-1 : ℝ) ^ (2 * n + 1 + 1) = 1 := Even.neg_one_pow ⟨n + 1, by ring⟩
    rw [d1, d2, hp, abs_of_nonneg (by linarith : 0 ≤ 2 * H - (zi - zj)),
      abs_of_nonneg (by linarith : 0 ≤ 2 * H + (zi - zj))]
    push_cast
    have e1 : -h * (1 * zj + 2 * ((n : ℝ) + 1) * H - zi) =
        -h * (2 * H - (zi - zj)) + (n : ℝ) * (-2 * h * H) := by ring
    have e2 : -h * (zi - (1 * zj - 2 * ((n : ℝ) + 1) * H)) =
        -h * (2 * H + (zi - zj)) + (n : ℝ) * (-2 * h * H) := by ring
    rw [e1, e2, Real.exp_add, Real.exp_add, Real.exp_nat_mul, mul_pow, mul_pow, pow_succ, pow_succ]
    ring
  rw [dielectricBetaSeries_def]
  change (∑' k : ℕ, term k) = _
  rw [← tsum_even_add_odd hs_even hs_odd]
  simp_rw [heven_eq, hodd_eq, tsum_mul_left, hzeta_eq, dielectricBetaClosedForm_def]
  ring

/-- Counterexample to the literal inline formulas `imageFactorPlusLiteral` /
`imageFactorMinusLiteral` printed in `new.tex:523`: whenever $\gamma_{\mathrm{top}} \neq
\gamma_{\mathrm{bot}}$, $H > 0$, and $h > 0$, the reflection series with the literal swapped
exponents fails to equal the closed-form kernel `dielectricBetaClosedForm` (`new.tex:570`) at
$z_i = z_j = 0$. -/
theorem dielectricBetaLiteralSeries_ne_closedForm {γtop γbot H h : ℝ}
    (hγt : |γtop| ≤ 1) (hγb : |γbot| ≤ 1) (hne : γtop ≠ γbot) (hH : 0 < H) (hh : 0 < h) :
    (∑' k : ℕ,
      (imageFactorPlusLiteral γtop γbot (k + 1) * Real.exp (-h * |0 - imageZPlus H 0 (k + 1)|) +
        imageFactorMinusLiteral γtop γbot (k + 1) *
          Real.exp (-h * |0 - imageZMinus H 0 (k + 1)|))) ≠
      dielectricBetaClosedForm γtop γbot H 0 0 h := by
  have hswap : (∑' k : ℕ,
      (imageFactorPlusLiteral γtop γbot (k + 1) * Real.exp (-h * |0 - imageZPlus H 0 (k + 1)|) +
        imageFactorMinusLiteral γtop γbot (k + 1) *
          Real.exp (-h * |0 - imageZMinus H 0 (k + 1)|))) =
      dielectricBetaSeries γbot γtop H 0 0 h := by
    rw [dielectricBetaSeries_def]
    refine tsum_congr fun k ↦ ?_
    simp only [imageFactorPlusLiteral_def, imageFactorMinusLiteral_def,
      imageFactorPlus_def, imageFactorMinus_def]
    ring
  rw [hswap, dielectricBetaSeries_eq_closedForm hγb hγt hH hh le_rfl hH.le le_rfl hH.le,
    dielectricBetaClosedForm_def, dielectricBetaClosedForm_def, dielectricZeta_def]
  intro heq
  have hlt : |γtop * γbot * Real.exp (-2 * h * H)| < 1 := by
    rw [abs_mul, abs_mul, abs_of_pos (Real.exp_pos _)]
    have hprod : |γtop| * |γbot| ≤ 1 := (mul_le_of_le_one_right (abs_nonneg _) hγb).trans hγt
    have hexp : Real.exp (-2 * h * H) < 1 := Real.exp_lt_one_iff.mpr (by nlinarith)
    have hm := mul_le_mul_of_nonneg_right hprod (Real.exp_pos (-2 * h * H)).le
    linarith
  have hden_pos : 0 < 1 - γtop * γbot * Real.exp (-2 * h * H) := by
    linarith [(abs_lt.mp hlt).2]
  have hcomm_den : 1 - γbot * γtop * Real.exp (-2 * h * H) =
      1 - γtop * γbot * Real.exp (-2 * h * H) := by ring
  rw [hcomm_den] at heq
  have hnum_eq : γtop * Real.exp (-h * |0 + 0|) + γbot * Real.exp (-h * |2 * H - (0 + 0)|) +
      γbot * γtop * (Real.exp (-h * |2 * H - (0 - 0)|) + Real.exp (-h * |2 * H + (0 - 0)|)) =
      γbot * Real.exp (-h * |0 + 0|) + γtop * Real.exp (-h * |2 * H - (0 + 0)|) +
      γtop * γbot * (Real.exp (-h * |2 * H - (0 - 0)|) + Real.exp (-h * |2 * H + (0 - 0)|)) :=
    mul_right_cancel₀ (one_div_ne_zero hden_pos.ne') heq
  simp only [add_zero, sub_zero, abs_zero, mul_zero, Real.exp_zero, mul_one,
    abs_of_pos (by positivity : 0 < 2 * H)] at hnum_eq
  have hexp_lt : Real.exp (-h * (2 * H)) < 1 := Real.exp_lt_one_iff.mpr (by nlinarith)
  have hdiff : (γtop - γbot) * (1 - Real.exp (-h * (2 * H))) = 0 := by linarith
  rcases mul_eq_zero.mp hdiff with h1 | h2
  · exact hne (sub_eq_zero.mp h1)
  · linarith

/-! ### 3. Exact Fourier identity for cross-layer quasi-2D Coulomb sums -/

/-- Uniform-in-$\alpha$ exponential bound $0 \le \mathcal{G}_\alpha(h, z) \le 3 e^{-h |z|}$ for
all $\alpha > 0$, $h \ge 0$, and $z \in \mathbb{R}$. -/
theorem ewald2DKernelG_le_three_exp {α h : ℝ} (hα : 0 < α) (hh : 0 ≤ h) (z : ℝ) :
    ewald2DKernelG α h z ≤ 3 * Real.exp (-h * |z|) := by
  suffices hnn_case : ∀ u : ℝ, 0 ≤ u → ewald2DKernelG α h u ≤ 3 * Real.exp (-h * u) by
    rcases le_total 0 z with hz | hz
    · rw [abs_of_nonneg hz]; exact hnn_case z hz
    · rw [abs_of_nonpos hz, ← ewald2DKernelG_neg_z]; exact hnn_case (-z) (neg_nonneg.mpr hz)
  intro u hu
  rw [ewald2DKernelG_def]
  have h1 : Real.exp (h * u) * TauCeti.Real.erfc (h / (2 * α) + α * u) ≤ Real.exp (-h * u) := by
    have herfc := erfc_le_exp_neg_sq (show 0 ≤ h / (2 * α) + α * u by positivity)
    calc
      Real.exp (h * u) * TauCeti.Real.erfc (h / (2 * α) + α * u)
          ≤ Real.exp (h * u) * Real.exp (-(h / (2 * α) + α * u) ^ 2) :=
            mul_le_mul_of_nonneg_left herfc (Real.exp_pos _).le
      _ = Real.exp (h * u - (h / (2 * α) + α * u) ^ 2) := by rw [← Real.exp_add]; ring_nf
      _ ≤ Real.exp (-h * u) := by
            apply Real.exp_le_exp.mpr
            have hid : h * u - (h / (2 * α) + α * u) ^ 2 =
                -h * u - (h / (2 * α) - α * u) ^ 2 := by
              field_simp [hα.ne']; ring
            nlinarith [sq_nonneg (h / (2 * α) - α * u)]
  have h2 : Real.exp (-h * u) * TauCeti.Real.erfc (h / (2 * α) - α * u) ≤
      2 * Real.exp (-h * u) := by
    have herfc2 : TauCeti.Real.erfc (h / (2 * α) - α * u) ≤ 2 :=
      (TauCeti.Real.erfc_lt_two _).le
    calc
      Real.exp (-h * u) * TauCeti.Real.erfc (h / (2 * α) - α * u)
          ≤ Real.exp (-h * u) * 2 := mul_le_mul_of_nonneg_left herfc2 (Real.exp_pos _).le
      _ = 2 * Real.exp (-h * u) := mul_comm _ _
  linarith

/-- Pointwise limit $\lim_{m \to \infty} \mathcal{G}_{m+1}(h, z) = 2 e^{-h |z|}$ for $|z| > 0$. -/
private lemma tendsto_ewald2DKernelG_atTop {h z : ℝ} (hz : z ≠ 0) :
    Tendsto (fun m : ℕ ↦ ewald2DKernelG ((m : ℝ) + 1) h z)
      atTop (𝓝 (2 * Real.exp (-h * |z|))) := by
  suffices hpos : ∀ u : ℝ, 0 < u →
      Tendsto (fun m : ℕ ↦ ewald2DKernelG ((m : ℝ) + 1) h u) atTop (𝓝 (2 * Real.exp (-h * u))) by
    rcases lt_trichotomy z 0 with hlt | rfl | hgt
    · have ht := hpos (-z) (neg_pos.mpr hlt)
      rw [abs_of_neg hlt]
      exact ht.congr fun m ↦ ewald2DKernelG_neg_z _ _ z
    · exact absurd rfl hz
    · rw [abs_of_pos hgt]; exact hpos z hgt
  intro u hu
  have hα_top : Tendsto (fun m : ℕ ↦ (m : ℝ) + 1) atTop atTop :=
    tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds
  have hdiv_zero : Tendsto (fun m : ℕ ↦ h / (2 * ((m : ℝ) + 1))) atTop (𝓝 0) := by
    have h1 : Tendsto (fun m : ℕ ↦ (h / 2) * (((m : ℝ) + 1)⁻¹)) atTop (𝓝 ((h / 2) * 0)) :=
      (tendsto_inv_atTop_zero.comp hα_top).const_mul (h / 2)
    simpa [div_eq_mul_inv, mul_assoc, mul_comm, mul_left_comm] using h1
  have harg1 : Tendsto (fun m : ℕ ↦ h / (2 * ((m : ℝ) + 1)) + ((m : ℝ) + 1) * u) atTop atTop := by
    rw [Filter.tendsto_atTop]
    intro B
    have h1 := (Metric.tendsto_nhds.mp hdiv_zero) 1 one_pos
    have h2 := (Filter.tendsto_atTop.mp (hα_top.atTop_mul_const hu)) (B + 1)
    filter_upwards [h1, h2] with m hm1 hm2
    rw [Real.dist_eq, sub_zero] at hm1
    linarith [(abs_lt.mp hm1).1]
  have harg2 : Tendsto (fun m : ℕ ↦ h / (2 * ((m : ℝ) + 1)) - ((m : ℝ) + 1) * u) atTop atBot := by
    have htop2 : Tendsto (fun m : ℕ ↦ -h / (2 * ((m : ℝ) + 1)) + ((m : ℝ) + 1) * u)
        atTop atTop := by
      rw [Filter.tendsto_atTop]
      intro B
      have hdiv_neg : Tendsto (fun m : ℕ ↦ -h / (2 * ((m : ℝ) + 1))) atTop (𝓝 0) := by
        simpa [neg_div] using hdiv_zero.neg
      have h1 := (Metric.tendsto_nhds.mp hdiv_neg) 1 one_pos
      have h2 := (Filter.tendsto_atTop.mp (hα_top.atTop_mul_const hu)) (B + 1)
      filter_upwards [h1, h2] with m hm1 hm2
      rw [Real.dist_eq, sub_zero] at hm1
      linarith [(abs_lt.mp hm1).1]
    exact (tendsto_neg_atTop_atBot.comp htop2).congr fun m ↦ by dsimp; ring
  have ht1 : Tendsto (fun m : ℕ ↦
      Real.exp (h * u) * TauCeti.Real.erfc (h / (2 * ((m : ℝ) + 1)) + ((m : ℝ) + 1) * u))
      atTop (𝓝 0) := by
    simpa using (TauCeti.Real.tendsto_erfc_atTop.comp harg1).const_mul (Real.exp (h * u))
  have ht2 : Tendsto (fun m : ℕ ↦
      Real.exp (-h * u) * TauCeti.Real.erfc (h / (2 * ((m : ℝ) + 1)) - ((m : ℝ) + 1) * u))
      atTop (𝓝 (2 * Real.exp (-h * u))) := by
    have herfc_bot : Tendsto TauCeti.Real.erfc atBot (𝓝 2) := by
      have h1 : Tendsto (fun x : ℝ ↦ 1 - TauCeti.Real.erf x) atBot (𝓝 (1 - (-1))) :=
        tendsto_const_nhds.sub TauCeti.Real.tendsto_erf_atBot
      norm_num at h1
      exact h1.congr fun x ↦ (TauCeti.Real.erfc_def x).symm
    simpa [mul_comm] using (herfc_bot.comp harg2).const_mul (Real.exp (-h * u))
  simpa [ewald2DKernelG_def] using ht1.add ht2

/-- Purely algebraic quadrupole double-difference bound: for $\|\bm{u}\| + \|\bm{v}\| \le R$ with
$R > 0$ and $\|\bm{\ell}\| \ge 2 R$,
$\bigl|\frac{1}{\|\bm{\ell}+\bm{u}+\bm{v}\|} - \frac{1}{\|\bm{\ell}+\bm{v}\|} -
\frac{1}{\|\bm{\ell}+\bm{u}\|} + \frac{1}{\|\bm{\ell}\|}\bigr| \le
\frac{1160 R^2}{\|\bm{\ell}\|^3}$. -/
private lemma inv_norm_double_diff_le {ℓ u v : EuclideanSpace ℝ (Fin 3)} {R : ℝ}
    (hR : 0 < R) (huR : ‖u‖ + ‖v‖ ≤ R) (hℓ : 2 * R ≤ ‖ℓ‖) :
    |1 / ‖ℓ + u + v‖ - 1 / ‖ℓ + v‖ - 1 / ‖ℓ + u‖ + 1 / ‖ℓ‖| ≤
      1160 * R ^ 2 / ‖ℓ‖ ^ 3 := by
  let a := ‖ℓ + u + v‖
  let b := ‖ℓ + u‖
  let c := ‖ℓ + v‖
  let d := ‖ℓ‖
  have hd_pos : 0 < d := by dsimp [d]; linarith
  have hu_le : ‖u‖ ≤ R := by linarith [norm_nonneg v]
  have hv_le : ‖v‖ ≤ R := by linarith [norm_nonneg u]
  have huv_le : ‖u + v‖ ≤ R := (norm_add_le u v).trans huR
  have ha_ge : d / 2 ≤ a := by
    have h1 := norm_sub_norm_le ℓ (-(u + v))
    rw [sub_neg_eq_add, norm_neg, ← add_assoc] at h1
    dsimp [a, d]; linarith
  have hb_ge : d / 2 ≤ b := by
    have h1 := norm_sub_norm_le ℓ (-u)
    rw [sub_neg_eq_add, norm_neg] at h1
    dsimp [b, d]; linarith
  have hc_ge : d / 2 ≤ c := by
    have h1 := norm_sub_norm_le ℓ (-v)
    rw [sub_neg_eq_add, norm_neg] at h1
    dsimp [c, d]; linarith
  have ha_le : a ≤ 2 * d := by
    have h1 : ‖ℓ + u + v‖ ≤ ‖ℓ‖ + ‖u + v‖ := by rw [add_assoc]; exact norm_add_le _ _
    dsimp [a, d]; linarith
  have hb_le : b ≤ 2 * d := by
    have h1 := norm_add_le ℓ u
    dsimp [b, d]; linarith
  have hc_le : c ≤ 2 * d := by
    have h1 := norm_add_le ℓ v
    dsimp [c, d]; linarith
  have ha_pos : 0 < a := by linarith
  have hb_pos : 0 < b := by linarith
  have hc_pos : 0 < c := by linarith
  let P := a * b * (a + b)
  let Q := c * d * (c + d)
  have hP_ge : d ^ 3 / 4 ≤ P := by
    have hab : d ≤ a + b := by linarith
    have hab_mul : (d / 2) * (d / 2) ≤ a * b :=
      mul_le_mul ha_ge hb_ge (by positivity) ha_pos.le
    calc
      d ^ 3 / 4 = ((d / 2) * (d / 2)) * d := by ring
      _ ≤ (a * b) * (a + b) := mul_le_mul hab_mul hab hd_pos.le (by positivity)
  have hQ_ge : d ^ 3 / 4 ≤ Q := by
    have hcd : d ≤ c + d := by linarith
    have hcd_mul : (d / 2) * (d / 2) ≤ c * d :=
      mul_le_mul hc_ge (by linarith : d / 2 ≤ d) (by positivity) hc_pos.le
    calc
      d ^ 3 / 4 = ((d / 2) * (d / 2)) * d := by ring
      _ ≤ (c * d) * (c + d) := mul_le_mul hcd_mul hcd hd_pos.le (by positivity)
  have hP_pos : 0 < P := by linarith [pow_pos hd_pos 3]
  have hQ_pos : 0 < Q := by linarith [pow_pos hd_pos 3]
  have hrat : 1 / a - 1 / c - 1 / b + 1 / d =
      ((b ^ 2 - a ^ 2) - (d ^ 2 - c ^ 2)) / P +
        (d ^ 2 - c ^ 2) * (Q - P) / (P * Q) := by
    dsimp [P, Q]
    have hab_pos : 0 < a + b := by linarith
    have hcd_pos : 0 < c + d := by linarith
    field_simp [ha_pos.ne', hb_pos.ne', hc_pos.ne', hd_pos.ne', hab_pos.ne', hcd_pos.ne']
    ring
  have hsq_diff : (b ^ 2 - a ^ 2) - (d ^ 2 - c ^ 2) = -2 * ⟪u, v⟫ := by
    have ha2 : a ^ 2 = b ^ 2 + 2 * ⟪ℓ + u, v⟫ + ‖v‖ ^ 2 := by
      dsimp [a, b]; exact norm_add_sq_real (ℓ + u) v
    have hc2 : c ^ 2 = d ^ 2 + 2 * ⟪ℓ, v⟫ + ‖v‖ ^ 2 := by
      dsimp [c, d]; exact norm_add_sq_real ℓ v
    rw [ha2, hc2, inner_add_left]
    ring
  have hnum1 : |(b ^ 2 - a ^ 2) - (d ^ 2 - c ^ 2)| ≤ 2 * R ^ 2 := by
    rw [hsq_diff, abs_mul, abs_of_neg (by norm_num : (-2 : ℝ) < 0), neg_neg]
    have hcs := abs_real_inner_le_norm u v
    have hm : ‖u‖ * ‖v‖ ≤ R * R :=
      mul_le_mul hu_le hv_le (norm_nonneg v) hR.le
    linarith
  have hdc2 : |d ^ 2 - c ^ 2| ≤ 3 * d * R := by
    have hc2 : d ^ 2 - c ^ 2 = -(2 * ⟪ℓ, v⟫ + ‖v‖ ^ 2) := by
      have h0 : c ^ 2 = d ^ 2 + 2 * ⟪ℓ, v⟫ + ‖v‖ ^ 2 := norm_add_sq_real ℓ v
      linarith
    rw [hc2, abs_neg]
    have hcs : |⟪ℓ, v⟫| ≤ d * R :=
      (abs_real_inner_le_norm ℓ v).trans (mul_le_mul_of_nonneg_left hv_le hd_pos.le)
    have hv2 : ‖v‖ ^ 2 ≤ d * R := by
      have hRd : R ≤ d := by dsimp [d]; linarith
      calc
        ‖v‖ ^ 2 = ‖v‖ * ‖v‖ := sq _
        _ ≤ d * R := mul_le_mul (hv_le.trans hRd) hv_le (norm_nonneg v) hd_pos.le
    have htri : |2 * ⟪ℓ, v⟫ + ‖v‖ ^ 2| ≤ 2 * |⟪ℓ, v⟫| + ‖v‖ ^ 2 := by
      refine (abs_add_le _ _).trans ?_
      rw [abs_mul, abs_of_pos two_pos, abs_of_nonneg (sq_nonneg ‖v‖)]
    linarith
  have hQP : |Q - P| ≤ 24 * R * d ^ 2 := by
    have hfac : Q - P =
        (c - a) * (d * c + d * a + d ^ 2) + (d - b) * (a ^ 2 + a * b + a * d) := by
      dsimp [P, Q]; ring
    have hca : |c - a| ≤ R := by
      have h1 := abs_norm_sub_norm_le (ℓ + u + v) (ℓ + v)
      have heq : ℓ + u + v - (ℓ + v) = u := by abel
      rw [heq] at h1
      rw [abs_sub_comm]; exact h1.trans hu_le
    have hdb : |d - b| ≤ R := by
      have h1 := abs_norm_sub_norm_le (ℓ + u) ℓ
      have heq : ℓ + u - ℓ = u := by abel
      rw [heq] at h1
      rw [abs_sub_comm]; exact h1.trans hu_le
    have hq1 : |d * c + d * a + d ^ 2| ≤ 12 * d ^ 2 := by
      rw [abs_of_nonneg (by positivity)]
      have m1 : d * c ≤ 2 * d ^ 2 := by
        calc d * c ≤ d * (2 * d) := mul_le_mul_of_nonneg_left hc_le hd_pos.le
        _ = 2 * d ^ 2 := by ring
      have m2 : d * a ≤ 2 * d ^ 2 := by
        calc d * a ≤ d * (2 * d) := mul_le_mul_of_nonneg_left ha_le hd_pos.le
        _ = 2 * d ^ 2 := by ring
      linarith [sq_nonneg d]
    have hq2 : |a ^ 2 + a * b + a * d| ≤ 12 * d ^ 2 := by
      rw [abs_of_nonneg (by positivity)]
      have m1 : a ^ 2 ≤ 4 * d ^ 2 := by
        calc a ^ 2 ≤ (2 * d) ^ 2 := pow_le_pow_left₀ ha_pos.le ha_le 2
        _ = 4 * d ^ 2 := by ring
      have m2 : a * b ≤ 4 * d ^ 2 := by
        calc a * b ≤ (2 * d) * (2 * d) := mul_le_mul ha_le hb_le hb_pos.le (by positivity)
        _ = 4 * d ^ 2 := by ring
      have m3 : a * d ≤ 2 * d ^ 2 := by
        calc a * d ≤ (2 * d) * d := mul_le_mul_of_nonneg_right ha_le hd_pos.le
        _ = 2 * d ^ 2 := by ring
      linarith [sq_nonneg d]
    rw [hfac]
    refine (abs_add_le _ _).trans ?_
    rw [abs_mul, abs_mul]
    have p1 := mul_le_mul hca hq1 (abs_nonneg _) hR.le
    have p2 := mul_le_mul hdb hq2 (abs_nonneg _) hR.le
    linarith
  change |1 / a - 1 / c - 1 / b + 1 / d| ≤ 1160 * R ^ 2 / d ^ 3
  rw [hrat]
  have ht1 : |((b ^ 2 - a ^ 2) - (d ^ 2 - c ^ 2)) / P| ≤ 8 * R ^ 2 / d ^ 3 := by
    rw [abs_div, abs_of_pos hP_pos]
    calc
      |(b ^ 2 - a ^ 2) - (d ^ 2 - c ^ 2)| / P
          ≤ (2 * R ^ 2) / (d ^ 3 / 4) := div_le_div₀ (by positivity) hnum1 (by positivity) hP_ge
      _ = 8 * R ^ 2 / d ^ 3 := by field_simp [hd_pos.ne']; ring
  have ht2 : |(d ^ 2 - c ^ 2) * (Q - P) / (P * Q)| ≤ 1152 * R ^ 2 / d ^ 3 := by
    rw [abs_div, abs_mul, abs_of_pos (mul_pos hP_pos hQ_pos)]
    have hPQ_ge : (d ^ 3 / 4) * (d ^ 3 / 4) ≤ P * Q :=
      mul_le_mul hP_ge hQ_ge (by positivity) hP_pos.le
    have hnum_le : |d ^ 2 - c ^ 2| * |Q - P| ≤ 72 * R ^ 2 * d ^ 3 := by
      calc
        |d ^ 2 - c ^ 2| * |Q - P|
            ≤ (3 * d * R) * (24 * R * d ^ 2) :=
              mul_le_mul hdc2 hQP (abs_nonneg _) (by positivity)
        _ = 72 * R ^ 2 * d ^ 3 := by ring
    calc
      |d ^ 2 - c ^ 2| * |Q - P| / (P * Q)
          ≤ (72 * R ^ 2 * d ^ 3) / ((d ^ 3 / 4) * (d ^ 3 / 4)) :=
            div_le_div₀ (by positivity) hnum_le (by positivity) hPQ_ge
      _ = 1152 * R ^ 2 / d ^ 3 := by field_simp [hd_pos.ne']; ring
  refine (abs_add_le _ _).trans ?_
  have hsum : 8 * R ^ 2 / d ^ 3 + 1152 * R ^ 2 / d ^ 3 = 1160 * R ^ 2 / d ^ 3 := by ring
  linarith

/-- Summability of the cross-layer quasi-2D Coulomb cell series for two charge-neutral layers. -/
private lemma summable_crossCoulombCell {Lx Ly : ℝ} (hLx : 0 < Lx) (hLy : 0 < Ly)
    {N : ℕ} {q : Fin N → ℝ} (hq : IsChargeNeutral q)
    (r r' : Fin N → EuclideanSpace ℝ (Fin 3)) :
    Summable (fun n : ℤ × ℤ ↦
      ∑ i, ∑ j, q i * q j / ‖r i - r' j + latticeShift2D Lx Ly n‖) := by
  have hq0 : ∑ i, q i = 0 := (isChargeNeutral_iff q).mp hq
  let crossCell : ℤ × ℤ → ℝ := fun n ↦
    ∑ i, ∑ j, q i * q j / ‖r i - r' j + latticeShift2D Lx Ly n‖
  change Summable crossCell
  let R : ℝ := 2 * (∑ i, (‖r i‖ + ‖r' i‖)) + 1
  have hR_pos : 0 < R := by
    have : 0 ≤ ∑ i, (‖r i‖ + ‖r' i‖) := Finset.sum_nonneg fun _ _ ↦ by positivity
    dsimp [R]; linarith
  have hmin : 0 < min Lx Ly := lt_min hLx hLy
  let K : ℕ := Nat.ceil (4 * R / min Lx Ly) + 1
  let box : Finset (ℤ × ℤ) := Finset.Icc (-(K : ℤ)) (K : ℤ) ×ˢ Finset.Icc (-(K : ℤ)) (K : ℤ)
  let C_dom : ℝ := (∑ i, |q i|) ^ 2 * (1160 * R ^ 2)
  let invCube : ℤ × ℤ → ℝ := fun n ↦
    if n = 0 then (0 : ℝ) else 1 / ‖latticeShift2D Lx Ly n‖ ^ 3
  have hs_cube := (summable_inv_latticeShift2D_cube hLx hLy).mul_left C_dom
  have hs_fin : Summable (fun n : ℤ × ℤ ↦
      if n ∈ box then |crossCell n| - C_dom * invCube n else 0) :=
    summable_of_ne_finset_zero (s := box) fun n hn ↦ by simp [hn]
  have hs_dom : Summable (fun n : ℤ × ℤ ↦
      if n ∈ box then |crossCell n| else C_dom * invCube n) :=
    (hs_cube.add hs_fin).congr fun n ↦ by by_cases hn : n ∈ box <;> simp [hn, invCube]
  refine Summable.of_abs (hs_dom.of_nonneg_of_le (fun _ ↦ abs_nonneg _) fun n ↦ ?_)
  by_cases hn : n ∈ box
  · simp [hn]
  · simp only [hn, ↓reduceIte]
    have hn0 : n ≠ 0 := by
      rintro rfl
      exact hn (by simp [box])
    have hout : (K : ℝ) < |(n.1 : ℝ)| + |(n.2 : ℝ)| := by
      by_contra hle_k
      push Not at hle_k
      apply hn
      rw [Finset.mem_product]
      have hi1 : -(K : ℤ) ≤ n.1 ∧ n.1 ≤ (K : ℤ) := by
        exact_mod_cast abs_le.mp (by linarith [abs_nonneg (n.2 : ℝ)] : |(n.1 : ℝ)| ≤ K)
      have hi2 : -(K : ℤ) ≤ n.2 ∧ n.2 ≤ (K : ℤ) := by
        exact_mod_cast abs_le.mp (by linarith [abs_nonneg (n.1 : ℝ)] : |(n.2 : ℝ)| ≤ K)
      exact ⟨Finset.mem_Icc.mpr hi1, Finset.mem_Icc.mpr hi2⟩
    let ℓ := latticeShift2D Lx Ly n
    have hK_ge : 4 * R / min Lx Ly ≤ (K : ℝ) := by
      dsimp [K]; push_cast; linarith [Nat.le_ceil (4 * R / min Lx Ly)]
    have hℓ_ge_2R : 2 * R ≤ ‖ℓ‖ := by
      have hm := mul_le_mul_of_nonneg_left (hK_ge.trans hout.le)
        (by positivity : 0 ≤ min Lx Ly / 2)
      have hs : (min Lx Ly / 2) * (4 * R / min Lx Ly) = 2 * R := by
        field_simp [hmin.ne']; ring
      linarith [norm_latticeShift2D_ge_sum_abs hLx hLy n]
    have hcancel : crossCell n = ∑ i, ∑ j, q i * q j *
        (1 / ‖ℓ + r i + (-r' j)‖ - 1 / ‖ℓ + (-r' j)‖ - 1 / ‖ℓ + r i‖ + 1 / ‖ℓ‖) := by
      dsimp [crossCell, ℓ]
      have hc1 : (∑ i, ∑ j, q i * q j * (1 / ‖latticeShift2D Lx Ly n + (-r' j)‖)) = 0 := by
        rw [Finset.sum_comm]
        refine Finset.sum_eq_zero fun j _ ↦ ?_
        have : (∑ i, q i * q j * (1 / ‖latticeShift2D Lx Ly n + (-r' j)‖)) =
            (∑ i, q i) * (q j * (1 / ‖latticeShift2D Lx Ly n + (-r' j)‖)) := by
          rw [Finset.sum_mul]; refine Finset.sum_congr rfl fun _ _ ↦ by ring
        rw [this, hq0, zero_mul]
      have hc2 : (∑ i, ∑ j, q i * q j * (1 / ‖latticeShift2D Lx Ly n + r i‖)) = 0 := by
        refine Finset.sum_eq_zero fun i _ ↦ ?_
        have : (∑ j, q i * q j * (1 / ‖latticeShift2D Lx Ly n + r i‖)) =
            q i * (1 / ‖latticeShift2D Lx Ly n + r i‖) * ∑ j, q j := by
          rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun _ _ ↦ by ring
        rw [this, hq0, mul_zero]
      have hc3 : (∑ i, ∑ j, q i * q j * (1 / ‖latticeShift2D Lx Ly n‖)) = 0 := by
        refine Finset.sum_eq_zero fun i _ ↦ ?_
        have : (∑ j, q i * q j * (1 / ‖latticeShift2D Lx Ly n‖)) =
            q i * (1 / ‖latticeShift2D Lx Ly n‖) * ∑ j, q j := by
          rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun _ _ ↦ by ring
        rw [this, hq0, mul_zero]
      simp_rw [mul_add, mul_sub, Finset.sum_add_distrib, Finset.sum_sub_distrib,
        hc1, hc2, hc3, sub_zero, add_zero, mul_one_div]
      refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
      have heq : latticeShift2D Lx Ly n + r i + -r' j = r i - r' j + latticeShift2D Lx Ly n := by
        abel
      rw [heq]
    rw [hcancel]
    have hinv_eq : invCube n = 1 / ‖ℓ‖ ^ 3 := by simp [invCube, hn0, ℓ]
    rw [hinv_eq]
    calc
      |∑ i, ∑ j, q i * q j *
          (1 / ‖ℓ + r i + (-r' j)‖ - 1 / ‖ℓ + (-r' j)‖ - 1 / ‖ℓ + r i‖ + 1 / ‖ℓ‖)|
          ≤ ∑ i, ∑ j, |q i| * |q j| * (1160 * R ^ 2 / ‖ℓ‖ ^ 3) := by
            refine (Finset.abs_sum_le_sum_abs _ _).trans
              ((Finset.sum_le_sum fun _ _ ↦ Finset.abs_sum_le_sum_abs _ _).trans ?_)
            refine Finset.sum_le_sum fun i _ ↦ Finset.sum_le_sum fun j _ ↦ ?_
            rw [abs_mul, abs_mul]
            have huR : ‖r i‖ + ‖-r' j‖ ≤ R := by
              have hi : ‖r i‖ + ‖r' i‖ ≤ ∑ m, (‖r m‖ + ‖r' m‖) :=
                Finset.single_le_sum (fun m _ ↦ add_nonneg (norm_nonneg (r m))
                  (norm_nonneg (r' m))) (Finset.mem_univ i)
              have hj : ‖r j‖ + ‖r' j‖ ≤ ∑ m, (‖r m‖ + ‖r' m‖) :=
                Finset.single_le_sum (fun m _ ↦ add_nonneg (norm_nonneg (r m))
                  (norm_nonneg (r' m))) (Finset.mem_univ j)
              have hR_eq : R = 2 * (∑ m, (‖r m‖ + ‖r' m‖)) + 1 := rfl
              rw [hR_eq, norm_neg]
              linarith [norm_nonneg (r' i), norm_nonneg (r j)]
            exact mul_le_mul_of_nonneg_left (inv_norm_double_diff_le hR_pos huR hℓ_ge_2R)
              (by positivity)
      _ = C_dom * (1 / ‖ℓ‖ ^ 3) := by
            dsimp [C_dom]
            simp_rw [mul_assoc, ← Finset.mul_sum, ← Finset.sum_mul]
            ring

/-- Summability of the real-space `erfc` cross-layer series for any $\alpha > 0$. -/
theorem summable_crossRealCell {Lx Ly α : ℝ} (hLx : 0 < Lx) (hLy : 0 < Ly) (hα : 0 < α)
    {N : ℕ} (q : Fin N → ℝ) (r r' : Fin N → EuclideanSpace ℝ (Fin 3)) :
    Summable (fun n : ℤ × ℤ ↦
      ∑ i, ∑ j, q i * q j * TauCeti.Real.erfc (α * ‖r i - r' j + latticeShift2D Lx Ly n‖) /
        ‖r i - r' j + latticeShift2D Lx Ly n‖) := by
  let qAbs : Fin (N + N) → ℝ := Fin.addCases (fun i : Fin N ↦ |q i|) (fun j : Fin N ↦ |q j|)
  let rComb : Fin (N + N) → EuclideanSpace ℝ (Fin 3) := Fin.addCases r r'
  have hs_abs := summable_ewald2DRealCellTerm hLx hLy hα qAbs rComb
  refine Summable.of_abs (hs_abs.of_nonneg_of_le (fun _ ↦ abs_nonneg _) fun n ↦ ?_)
  rw [ewald2DRealCellTerm_def, Fin.sum_univ_add]
  simp_rw [Fin.sum_univ_add, Finset.sum_add_distrib]
  have hnn : ∀ k₁ k₂ : Fin (N + N), 0 ≤
      (if k₁ = k₂ ∧ n = 0 then (0 : ℝ) else
        qAbs k₁ * qAbs k₂ *
          TauCeti.Real.erfc (α * ‖rComb k₁ - rComb k₂ + latticeShift2D Lx Ly n‖) /
          ‖rComb k₁ - rComb k₂ + latticeShift2D Lx Ly n‖) := fun k₁ k₂ ↦ by
    split_ifs
    · exact le_rfl
    · have hk1 : 0 ≤ qAbs k₁ :=
        Fin.addCases (motive := fun k ↦ 0 ≤ qAbs k)
          (fun i ↦ by simp only [qAbs, Fin.addCases_left, abs_nonneg])
          (fun j ↦ by simp only [qAbs, Fin.addCases_right, abs_nonneg]) k₁
      have hk2 : 0 ≤ qAbs k₂ :=
        Fin.addCases (motive := fun k ↦ 0 ≤ qAbs k)
          (fun i ↦ by simp only [qAbs, Fin.addCases_left, abs_nonneg])
          (fun j ↦ by simp only [qAbs, Fin.addCases_right, abs_nonneg]) k₂
      exact div_nonneg (mul_nonneg (mul_nonneg hk1 hk2) (TauCeti.Real.erfc_pos _).le)
        (norm_nonneg _)
  have h11 : 0 ≤ ∑ i : Fin N, ∑ j : Fin N,
      (if Fin.castAdd N i = Fin.castAdd N j ∧ n = 0 then (0 : ℝ) else
        qAbs (Fin.castAdd N i) * qAbs (Fin.castAdd N j) *
          TauCeti.Real.erfc
            (α * ‖rComb (Fin.castAdd N i) - rComb (Fin.castAdd N j) + latticeShift2D Lx Ly n‖) /
          ‖rComb (Fin.castAdd N i) - rComb (Fin.castAdd N j) + latticeShift2D Lx Ly n‖) :=
    Finset.sum_nonneg fun i _ ↦ Finset.sum_nonneg fun j _ ↦ hnn (Fin.castAdd N i) (Fin.castAdd N j)
  have h21 : 0 ≤ ∑ j : Fin N, ∑ i : Fin N,
      (if Fin.natAdd N j = Fin.castAdd N i ∧ n = 0 then (0 : ℝ) else
        qAbs (Fin.natAdd N j) * qAbs (Fin.castAdd N i) *
          TauCeti.Real.erfc
            (α * ‖rComb (Fin.natAdd N j) - rComb (Fin.castAdd N i) + latticeShift2D Lx Ly n‖) /
          ‖rComb (Fin.natAdd N j) - rComb (Fin.castAdd N i) + latticeShift2D Lx Ly n‖) :=
    Finset.sum_nonneg fun j _ ↦ Finset.sum_nonneg fun i _ ↦ hnn (Fin.natAdd N j) (Fin.castAdd N i)
  have h22 : 0 ≤ ∑ i : Fin N, ∑ j : Fin N,
      (if Fin.natAdd N i = Fin.natAdd N j ∧ n = 0 then (0 : ℝ) else
        qAbs (Fin.natAdd N i) * qAbs (Fin.natAdd N j) *
          TauCeti.Real.erfc
            (α * ‖rComb (Fin.natAdd N i) - rComb (Fin.natAdd N j) + latticeShift2D Lx Ly n‖) /
          ‖rComb (Fin.natAdd N i) - rComb (Fin.natAdd N j) + latticeShift2D Lx Ly n‖) :=
    Finset.sum_nonneg fun i _ ↦ Finset.sum_nonneg fun j _ ↦ hnn (Fin.natAdd N i) (Fin.natAdd N j)
  have h12 : |∑ i, ∑ j, q i * q j *
      TauCeti.Real.erfc (α * ‖r i - r' j + latticeShift2D Lx Ly n‖) /
        ‖r i - r' j + latticeShift2D Lx Ly n‖| ≤
      ∑ i : Fin N, ∑ j : Fin N,
        (if Fin.castAdd N i = Fin.natAdd N j ∧ n = 0 then (0 : ℝ) else
          qAbs (Fin.castAdd N i) * qAbs (Fin.natAdd N j) *
            TauCeti.Real.erfc
              (α * ‖rComb (Fin.castAdd N i) - rComb (Fin.natAdd N j) + latticeShift2D Lx Ly n‖) /
            ‖rComb (Fin.castAdd N i) - rComb (Fin.natAdd N j) + latticeShift2D Lx Ly n‖) := by
    refine (Finset.abs_sum_le_sum_abs _ _).trans
      ((Finset.sum_le_sum fun _ _ ↦ Finset.abs_sum_le_sum_abs _ _).trans ?_)
    refine Finset.sum_le_sum fun i _ ↦ Finset.sum_le_sum fun j _ ↦ ?_
    have hne : Fin.castAdd N i ≠ Fin.natAdd N j := fun heq ↦ by
      have p1 : (Fin.castAdd N i).1 < N := i.2
      have p2 : N ≤ (Fin.natAdd N j).1 := Nat.le_add_right N j.1
      rw [heq] at p1; omega
    simp only [hne, false_and, ↓reduceIte, qAbs, rComb, Fin.addCases_left, Fin.addCases_right]
    rw [abs_div, abs_mul, abs_mul, abs_of_pos (TauCeti.Real.erfc_pos _),
      abs_of_nonneg (norm_nonneg _)]
  linarith

/-- Bilinear polarization identity for the Ewald2D decomposition of two vertically separated
charge-neutral layers at any $\alpha > 0$. -/
theorem crossCoulombQ2D_eq_ewald2D {Lx Ly α : ℝ} (hLx : 0 < Lx) (hLy : 0 < Ly)
    (hα : 0 < α) {N : ℕ} {q : Fin N → ℝ} (hq : IsChargeNeutral q)
    {r r' : Fin N → EuclideanSpace ℝ (Fin 3)}
    (hr : PairwiseDistinctMod2D Lx Ly r) (hr' : PairwiseDistinctMod2D Lx Ly r')
    (hsep : (∀ i j, coordZ (r i) < coordZ (r' j)) ∨ (∀ i j, coordZ (r' j) < coordZ (r i))) :
    ((1 / 2 : ℝ) * ∑' n : ℤ × ℤ,
        ∑ i, ∑ j, q i * q j / ‖r i - r' j + latticeShift2D Lx Ly n‖) =
      (1 / 2 : ℝ) *
        (∑' n : ℤ × ℤ, ∑ i, ∑ j,
          q i * q j * TauCeti.Real.erfc (α * ‖r i - r' j + latticeShift2D Lx Ly n‖) /
            ‖r i - r' j + latticeShift2D Lx Ly n‖) +
      (π / (2 * Lx * Ly)) * ∑ i, ∑ j, q i * q j *
        (∑' n : {n : ℤ × ℤ // n ≠ 0},
          let h := recipVec2D Lx Ly n.1
          Real.cos ⟪h, r i - r' j⟫ / ‖h‖ *
            ewald2DKernelG α ‖h‖ (coordZ (r i) - coordZ (r' j))) +
      (-π / (Lx * Ly)) * ∑ i, ∑ j, q i * q j *
        ((coordZ (r i) - coordZ (r' j)) *
            TauCeti.Real.erf (α * (coordZ (r i) - coordZ (r' j))) +
          1 / (α * √π) * Real.exp (-α ^ 2 * (coordZ (r i) - coordZ (r' j)) ^ 2)) := by
  have hq0 : ∑ i, q i = 0 := (isChargeNeutral_iff q).mp hq
  let qComb : ℝ → Fin (N + N) → ℝ := fun s ↦ Fin.addCases q (fun j ↦ s * q j)
  let rComb : Fin (N + N) → EuclideanSpace ℝ (Fin 3) := Fin.addCases r r'
  have hqComb : ∀ s : ℝ, IsChargeNeutral (qComb s) := fun s ↦ by
    rw [isChargeNeutral_iff, Fin.sum_univ_add]
    simp only [qComb, Fin.addCases_left, Fin.addCases_right, ← Finset.mul_sum, hq0, mul_zero,
      add_zero]
  have hsplit_idx : ∀ k : Fin (N + N), (∃ i, k = Fin.castAdd N i) ∨ (∃ j, k = Fin.natAdd N j) :=
    Fin.addCases (m := N) (n := N) (motive := fun k ↦
      (∃ i, k = Fin.castAdd N i) ∨ (∃ j, k = Fin.natAdd N j))
      (fun i ↦ Or.inl ⟨i, rfl⟩) (fun j ↦ Or.inr ⟨j, rfl⟩)
  have hrComb : PairwiseDistinctMod2D Lx Ly rComb := by
    rw [pairwiseDistinctMod2D_iff]
    have hr1 := (pairwiseDistinctMod2D_iff Lx Ly r).mp hr
    have hr2 := (pairwiseDistinctMod2D_iff Lx Ly r').mp hr'
    intro k₁ k₂ n hne h0
    obtain ⟨i₁, rfl⟩ | ⟨j₁, rfl⟩ := hsplit_idx k₁ <;>
      obtain ⟨i₂, rfl⟩ | ⟨j₂, rfl⟩ := hsplit_idx k₂
    · simp only [rComb, Fin.addCases_left] at h0
      exact hr1 i₁ i₂ n (fun ⟨h, hn⟩ ↦ hne ⟨congrArg (Fin.castAdd N) h, hn⟩) h0
    · simp only [rComb, Fin.addCases_left, Fin.addCases_right] at h0
      have hz : coordZ (r i₁ - r' j₂ + latticeShift2D Lx Ly n) = 0 := by
        simpa using congrArg coordZ h0
      simp only [coordZ_add, coordZ_sub, coordZ_latticeShift2D, add_zero] at hz
      rcases hsep with hlt | hgt <;> [linarith [hlt i₁ j₂]; linarith [hgt i₁ j₂]]
    · simp only [rComb, Fin.addCases_left, Fin.addCases_right] at h0
      have hz : coordZ (r' j₁ - r i₂ + latticeShift2D Lx Ly n) = 0 := by
        simpa using congrArg coordZ h0
      simp only [coordZ_add, coordZ_sub, coordZ_latticeShift2D, add_zero] at hz
      rcases hsep with hlt | hgt <;> [linarith [hlt i₂ j₁]; linarith [hgt i₂ j₁]]
    · simp only [rComb, Fin.addCases_right] at h0
      exact hr2 j₁ j₂ n (fun ⟨h, hn⟩ ↦ hne ⟨congrArg (Fin.natAdd N) h, hn⟩) h0
  let crossCell : ℤ × ℤ → ℝ := fun n ↦
    ∑ i, ∑ j, q i * q j / ‖r i - r' j + latticeShift2D Lx Ly n‖
  have hs_cross : Summable crossCell := summable_crossCoulombCell hLx hLy hq r r'
  have hs_cross_neg : Summable (fun n : ℤ × ℤ ↦ crossCell (-n)) :=
    (Equiv.neg (ℤ × ℤ)).summable_iff.mpr hs_cross
  have hneg_cross : (∑' n : ℤ × ℤ, crossCell (-n)) = ∑' n : ℤ × ℤ, crossCell n :=
    (Equiv.neg (ℤ × ℤ)).tsum_eq crossCell
  have hcell_diff : ∀ n : ℤ × ℤ,
      coulombCellTermQ2D Lx Ly (qComb 1) rComb n -
        coulombCellTermQ2D Lx Ly (qComb (-1)) rComb n =
      2 * crossCell n + 2 * crossCell (-n) := by
    intro n
    rw [coulombCellTermQ2D_def, coulombCellTermQ2D_def, ← Finset.sum_sub_distrib]
    simp_rw [← Finset.sum_sub_distrib]
    rw [Fin.sum_univ_add]
    simp_rw [Fin.sum_univ_add, Finset.sum_add_distrib]
    have h11 : (∑ i : Fin N, ∑ j : Fin N,
        ((if Fin.castAdd N i = Fin.castAdd N j ∧ n = 0 then (0 : ℝ) else
            qComb 1 (Fin.castAdd N i) * qComb 1 (Fin.castAdd N j) /
              ‖rComb (Fin.castAdd N i) - rComb (Fin.castAdd N j) + latticeShift2D Lx Ly n‖) -
          (if Fin.castAdd N i = Fin.castAdd N j ∧ n = 0 then (0 : ℝ) else
            qComb (-1) (Fin.castAdd N i) * qComb (-1) (Fin.castAdd N j) /
              ‖rComb (Fin.castAdd N i) - rComb (Fin.castAdd N j) + latticeShift2D Lx Ly n‖))) =
        0 := Finset.sum_eq_zero fun _ _ ↦ Finset.sum_eq_zero fun _ _ ↦ by simp [qComb]
    have h22 : (∑ i : Fin N, ∑ j : Fin N,
        ((if Fin.natAdd N i = Fin.natAdd N j ∧ n = 0 then (0 : ℝ) else
            qComb 1 (Fin.natAdd N i) * qComb 1 (Fin.natAdd N j) /
              ‖rComb (Fin.natAdd N i) - rComb (Fin.natAdd N j) + latticeShift2D Lx Ly n‖) -
          (if Fin.natAdd N i = Fin.natAdd N j ∧ n = 0 then (0 : ℝ) else
            qComb (-1) (Fin.natAdd N i) * qComb (-1) (Fin.natAdd N j) /
              ‖rComb (Fin.natAdd N i) - rComb (Fin.natAdd N j) + latticeShift2D Lx Ly n‖))) =
        0 := Finset.sum_eq_zero fun i _ ↦ Finset.sum_eq_zero fun j _ ↦ by
          split_ifs
          · ring
          · simp only [qComb, Fin.addCases_right]; ring
    have h12 : (∑ i : Fin N, ∑ j : Fin N,
        ((if Fin.castAdd N i = Fin.natAdd N j ∧ n = 0 then (0 : ℝ) else
            qComb 1 (Fin.castAdd N i) * qComb 1 (Fin.natAdd N j) /
              ‖rComb (Fin.castAdd N i) - rComb (Fin.natAdd N j) + latticeShift2D Lx Ly n‖) -
          (if Fin.castAdd N i = Fin.natAdd N j ∧ n = 0 then (0 : ℝ) else
            qComb (-1) (Fin.castAdd N i) * qComb (-1) (Fin.natAdd N j) /
              ‖rComb (Fin.castAdd N i) - rComb (Fin.natAdd N j) + latticeShift2D Lx Ly n‖))) =
        2 * crossCell n := by
      dsimp [crossCell]; rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      have hne : Fin.castAdd N i ≠ Fin.natAdd N j := fun heq ↦ by
        have p1 : (Fin.castAdd N i).1 < N := i.2
        have p2 : N ≤ (Fin.natAdd N j).1 := Nat.le_add_right N j.1
        rw [heq] at p1; omega
      simp only [hne, false_and, ↓reduceIte, qComb, rComb, Fin.addCases_left, Fin.addCases_right]
      ring
    have h21 : (∑ j : Fin N, ∑ i : Fin N,
        ((if Fin.natAdd N j = Fin.castAdd N i ∧ n = 0 then (0 : ℝ) else
            qComb 1 (Fin.natAdd N j) * qComb 1 (Fin.castAdd N i) /
              ‖rComb (Fin.natAdd N j) - rComb (Fin.castAdd N i) + latticeShift2D Lx Ly n‖) -
          (if Fin.natAdd N j = Fin.castAdd N i ∧ n = 0 then (0 : ℝ) else
            qComb (-1) (Fin.natAdd N j) * qComb (-1) (Fin.castAdd N i) /
              ‖rComb (Fin.natAdd N j) - rComb (Fin.castAdd N i) + latticeShift2D Lx Ly n‖))) =
        2 * crossCell (-n) := by
      dsimp [crossCell]; rw [Finset.sum_comm, Finset.mul_sum]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      have hne : Fin.natAdd N j ≠ Fin.castAdd N i := fun heq ↦ by
        have p1 : (Fin.castAdd N i).1 < N := i.2
        have p2 : N ≤ (Fin.natAdd N j).1 := Nat.le_add_right N j.1
        rw [← heq] at p1; omega
      simp only [hne, false_and, ↓reduceIte, qComb, rComb, Fin.addCases_left, Fin.addCases_right]
      have hnorm_eq : ‖r' j - r i + latticeShift2D Lx Ly n‖ =
          ‖r i - r' j + latticeShift2D Lx Ly (-n)‖ := by
        rw [latticeShift2D_neg, ← norm_neg]; congr 1; abel
      rw [hnorm_eq]; ring
    rw [h11, h12, h21, h22]; ring
  have hs_c1 := summable_coulombCellTermQ2D hLx hLy (hqComb 1) rComb
  have hs_cm1 := summable_coulombCellTermQ2D hLx hLy (hqComb (-1)) rComb
  have hlhs_eq : (1 / 2 : ℝ) * (∑' n : ℤ × ℤ, crossCell n) =
      (1 / 4 : ℝ) *
        (coulombEnergyQ2D Lx Ly (qComb 1) rComb -
          coulombEnergyQ2D Lx Ly (qComb (-1)) rComb) := by
    rw [coulombEnergyQ2D_def, coulombEnergyQ2D_def, ← mul_sub, ← hs_c1.tsum_sub hs_cm1,
      tsum_congr hcell_diff, (hs_cross.mul_left 2).tsum_add (hs_cross_neg.mul_left 2),
      tsum_mul_left, tsum_mul_left, hneg_cross]
    ring
  change (1 / 2 : ℝ) * (∑' n : ℤ × ℤ, crossCell n) = _
  rw [hlhs_eq, coulombEnergyQ2D_eq_ewald2D hLx hLy hα (hqComb 1) hrComb,
    coulombEnergyQ2D_eq_ewald2D hLx hLy hα (hqComb (-1)) hrComb]
  let realCross : ℤ × ℤ → ℝ := fun n ↦
    ∑ i, ∑ j, q i * q j * TauCeti.Real.erfc (α * ‖r i - r' j + latticeShift2D Lx Ly n‖) /
      ‖r i - r' j + latticeShift2D Lx Ly n‖
  have hs_rc : Summable realCross := summable_crossRealCell hLx hLy hα q r r'
  have hs_rc_neg : Summable (fun n : ℤ × ℤ ↦ realCross (-n)) :=
    (Equiv.neg (ℤ × ℤ)).summable_iff.mpr hs_rc
  have hneg_rc : (∑' n : ℤ × ℤ, realCross (-n)) = ∑' n : ℤ × ℤ, realCross n :=
    (Equiv.neg (ℤ × ℤ)).tsum_eq realCross
  have hrc_cell : ∀ n : ℤ × ℤ,
      ewald2DRealCellTerm Lx Ly α (qComb 1) rComb n -
        ewald2DRealCellTerm Lx Ly α (qComb (-1)) rComb n =
      2 * realCross n + 2 * realCross (-n) := by
    intro n
    rw [ewald2DRealCellTerm_def, ewald2DRealCellTerm_def, ← Finset.sum_sub_distrib]
    simp_rw [← Finset.sum_sub_distrib]
    rw [Fin.sum_univ_add]
    simp_rw [Fin.sum_univ_add, Finset.sum_add_distrib]
    have z11 : (∑ i : Fin N, ∑ j : Fin N,
        ((if Fin.castAdd N i = Fin.castAdd N j ∧ n = 0 then (0 : ℝ) else
            qComb 1 (Fin.castAdd N i) * qComb 1 (Fin.castAdd N j) *
              TauCeti.Real.erfc (α *
                ‖rComb (Fin.castAdd N i) - rComb (Fin.castAdd N j) + latticeShift2D Lx Ly n‖) /
              ‖rComb (Fin.castAdd N i) - rComb (Fin.castAdd N j) + latticeShift2D Lx Ly n‖) -
          (if Fin.castAdd N i = Fin.castAdd N j ∧ n = 0 then (0 : ℝ) else
            qComb (-1) (Fin.castAdd N i) * qComb (-1) (Fin.castAdd N j) *
              TauCeti.Real.erfc (α *
                ‖rComb (Fin.castAdd N i) - rComb (Fin.castAdd N j) + latticeShift2D Lx Ly n‖) /
              ‖rComb (Fin.castAdd N i) - rComb (Fin.castAdd N j) + latticeShift2D Lx Ly n‖))) =
        0 := Finset.sum_eq_zero fun _ _ ↦ Finset.sum_eq_zero fun _ _ ↦ by simp [qComb]
    have z22 : (∑ i : Fin N, ∑ j : Fin N,
        ((if Fin.natAdd N i = Fin.natAdd N j ∧ n = 0 then (0 : ℝ) else
            qComb 1 (Fin.natAdd N i) * qComb 1 (Fin.natAdd N j) *
              TauCeti.Real.erfc (α *
                ‖rComb (Fin.natAdd N i) - rComb (Fin.natAdd N j) + latticeShift2D Lx Ly n‖) /
              ‖rComb (Fin.natAdd N i) - rComb (Fin.natAdd N j) + latticeShift2D Lx Ly n‖) -
          (if Fin.natAdd N i = Fin.natAdd N j ∧ n = 0 then (0 : ℝ) else
            qComb (-1) (Fin.natAdd N i) * qComb (-1) (Fin.natAdd N j) *
              TauCeti.Real.erfc (α *
                ‖rComb (Fin.natAdd N i) - rComb (Fin.natAdd N j) + latticeShift2D Lx Ly n‖) /
              ‖rComb (Fin.natAdd N i) - rComb (Fin.natAdd N j) + latticeShift2D Lx Ly n‖))) =
        0 := Finset.sum_eq_zero fun _ _ ↦ Finset.sum_eq_zero fun _ _ ↦ by
          split_ifs
          · ring
          · simp only [qComb, Fin.addCases_right]; ring
    have z12 : (∑ i : Fin N, ∑ j : Fin N,
        ((if Fin.castAdd N i = Fin.natAdd N j ∧ n = 0 then (0 : ℝ) else
            qComb 1 (Fin.castAdd N i) * qComb 1 (Fin.natAdd N j) *
              TauCeti.Real.erfc (α *
                ‖rComb (Fin.castAdd N i) - rComb (Fin.natAdd N j) + latticeShift2D Lx Ly n‖) /
              ‖rComb (Fin.castAdd N i) - rComb (Fin.natAdd N j) + latticeShift2D Lx Ly n‖) -
          (if Fin.castAdd N i = Fin.natAdd N j ∧ n = 0 then (0 : ℝ) else
            qComb (-1) (Fin.castAdd N i) * qComb (-1) (Fin.natAdd N j) *
              TauCeti.Real.erfc (α *
                ‖rComb (Fin.castAdd N i) - rComb (Fin.natAdd N j) + latticeShift2D Lx Ly n‖) /
              ‖rComb (Fin.castAdd N i) - rComb (Fin.natAdd N j) + latticeShift2D Lx Ly n‖))) =
        2 * realCross n := by
      dsimp [realCross]; rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      have hne : Fin.castAdd N i ≠ Fin.natAdd N j := fun heq ↦ by
        have p1 : (Fin.castAdd N i).1 < N := i.2
        have p2 : N ≤ (Fin.natAdd N j).1 := Nat.le_add_right N j.1
        rw [heq] at p1; omega
      simp only [hne, false_and, ↓reduceIte, qComb, rComb, Fin.addCases_left, Fin.addCases_right]
      ring
    have z21 : (∑ j : Fin N, ∑ i : Fin N,
        ((if Fin.natAdd N j = Fin.castAdd N i ∧ n = 0 then (0 : ℝ) else
            qComb 1 (Fin.natAdd N j) * qComb 1 (Fin.castAdd N i) *
              TauCeti.Real.erfc (α *
                ‖rComb (Fin.natAdd N j) - rComb (Fin.castAdd N i) + latticeShift2D Lx Ly n‖) /
              ‖rComb (Fin.natAdd N j) - rComb (Fin.castAdd N i) + latticeShift2D Lx Ly n‖) -
          (if Fin.natAdd N j = Fin.castAdd N i ∧ n = 0 then (0 : ℝ) else
            qComb (-1) (Fin.natAdd N j) * qComb (-1) (Fin.castAdd N i) *
              TauCeti.Real.erfc (α *
                ‖rComb (Fin.natAdd N j) - rComb (Fin.castAdd N i) + latticeShift2D Lx Ly n‖) /
              ‖rComb (Fin.natAdd N j) - rComb (Fin.castAdd N i) + latticeShift2D Lx Ly n‖))) =
        2 * realCross (-n) := by
      dsimp [realCross]; rw [Finset.sum_comm, Finset.mul_sum]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      have hne : Fin.natAdd N j ≠ Fin.castAdd N i := fun heq ↦ by
        have p1 : (Fin.castAdd N i).1 < N := i.2
        have p2 : N ≤ (Fin.natAdd N j).1 := Nat.le_add_right N j.1
        rw [← heq] at p1; omega
      simp only [hne, false_and, ↓reduceIte, qComb, rComb, Fin.addCases_left, Fin.addCases_right]
      have hnorm_eq : ‖r' j - r i + latticeShift2D Lx Ly n‖ =
          ‖r i - r' j + latticeShift2D Lx Ly (-n)‖ := by
        rw [latticeShift2D_neg, ← norm_neg]; congr 1; abel
      rw [hnorm_eq]; ring
    rw [z11, z12, z21, z22]; ring
  have hreal_diff : (1 / 4 : ℝ) *
      (ewald2DReal Lx Ly α (qComb 1) rComb -
        ewald2DReal Lx Ly α (qComb (-1)) rComb) =
      (1 / 2 : ℝ) * ∑' n : ℤ × ℤ, realCross n := by
    have hs1 := summable_ewald2DRealCellTerm hLx hLy hα (qComb 1) rComb
    have hs2 := summable_ewald2DRealCellTerm hLx hLy hα (qComb (-1)) rComb
    rw [ewald2DReal_def, ewald2DReal_def, ← mul_sub, ← hs1.tsum_sub hs2,
      tsum_congr hrc_cell, (hs_rc.mul_left 2).tsum_add (hs_rc_neg.mul_left 2),
      tsum_mul_left, tsum_mul_left, hneg_rc]
    ring
  have hbilin_diff : ∀ (M_fn : EuclideanSpace ℝ (Fin 3) → ℝ),
      (∀ v, M_fn (-v) = M_fn v) →
      (∑ k₁, ∑ k₂, qComb 1 k₁ * qComb 1 k₂ * M_fn (rComb k₁ - rComb k₂)) -
        (∑ k₁, ∑ k₂, qComb (-1) k₁ * qComb (-1) k₂ * M_fn (rComb k₁ - rComb k₂)) =
      4 * ∑ i, ∑ j, q i * q j * M_fn (r i - r' j) := by
    intro M_fn heven
    rw [← Finset.sum_sub_distrib]
    simp_rw [← Finset.sum_sub_distrib]
    rw [Fin.sum_univ_add]
    simp_rw [Fin.sum_univ_add, Finset.sum_add_distrib]
    have b11 : (∑ i : Fin N, ∑ j : Fin N,
        (qComb 1 (Fin.castAdd N i) * qComb 1 (Fin.castAdd N j) *
            M_fn (rComb (Fin.castAdd N i) - rComb (Fin.castAdd N j)) -
          qComb (-1) (Fin.castAdd N i) * qComb (-1) (Fin.castAdd N j) *
            M_fn (rComb (Fin.castAdd N i) - rComb (Fin.castAdd N j)))) = 0 :=
      Finset.sum_eq_zero fun _ _ ↦ Finset.sum_eq_zero fun _ _ ↦ by
        simp only [qComb, Fin.addCases_left]; ring
    have b22 : (∑ i : Fin N, ∑ j : Fin N,
        (qComb 1 (Fin.natAdd N i) * qComb 1 (Fin.natAdd N j) *
            M_fn (rComb (Fin.natAdd N i) - rComb (Fin.natAdd N j)) -
          qComb (-1) (Fin.natAdd N i) * qComb (-1) (Fin.natAdd N j) *
            M_fn (rComb (Fin.natAdd N i) - rComb (Fin.natAdd N j)))) = 0 :=
      Finset.sum_eq_zero fun _ _ ↦ Finset.sum_eq_zero fun _ _ ↦ by
        simp only [qComb, Fin.addCases_right]; ring
    have b12 : (∑ i : Fin N, ∑ j : Fin N,
        (qComb 1 (Fin.castAdd N i) * qComb 1 (Fin.natAdd N j) *
            M_fn (rComb (Fin.castAdd N i) - rComb (Fin.natAdd N j)) -
          qComb (-1) (Fin.castAdd N i) * qComb (-1) (Fin.natAdd N j) *
            M_fn (rComb (Fin.castAdd N i) - rComb (Fin.natAdd N j)))) =
        2 * ∑ i, ∑ j, q i * q j * M_fn (r i - r' j) := by
      rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun j _ ↦ ?_
      simp only [qComb, rComb, Fin.addCases_left, Fin.addCases_right]; ring
    have b21 : (∑ j : Fin N, ∑ i : Fin N,
        (qComb 1 (Fin.natAdd N j) * qComb 1 (Fin.castAdd N i) *
            M_fn (rComb (Fin.natAdd N j) - rComb (Fin.castAdd N i)) -
          qComb (-1) (Fin.natAdd N j) * qComb (-1) (Fin.castAdd N i) *
            M_fn (rComb (Fin.natAdd N j) - rComb (Fin.castAdd N i)))) =
        2 * ∑ i, ∑ j, q i * q j * M_fn (r i - r' j) := by
      rw [Finset.sum_comm, Finset.mul_sum]; refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun j _ ↦ ?_
      simp only [qComb, rComb, Fin.addCases_left, Fin.addCases_right]
      have hneg : r' j - r i = -(r i - r' j) := by abel
      rw [hneg, heven]; ring
    rw [b11, b12, b21, b22]; ring
  have hself_eq : (∑ k, qComb 1 k ^ 2) = ∑ k, qComb (-1) k ^ 2 := by
    rw [Fin.sum_univ_add, Fin.sum_univ_add]
    congr 1
    · refine Finset.sum_congr rfl fun i _ ↦ by
        dsimp only [qComb]; rw [Fin.addCases_left, Fin.addCases_left]
    · refine Finset.sum_congr rfl fun j _ ↦ by
        dsimp only [qComb]; rw [Fin.addCases_right, Fin.addCases_right]; ring
  have hfour_diff : (1 / 4 : ℝ) *
      (ewald2DFourier Lx Ly α (qComb 1) rComb -
        ewald2DFourier Lx Ly α (qComb (-1)) rComb) =
    (π / (2 * Lx * Ly)) * ∑ i, ∑ j, q i * q j *
      (∑' n : {n : ℤ × ℤ // n ≠ 0},
        let h := recipVec2D Lx Ly n.1
        Real.cos ⟪h, r i - r' j⟫ / ‖h‖ *
          ewald2DKernelG α ‖h‖ (coordZ (r i) - coordZ (r' j))) +
    (-π / (Lx * Ly)) * ∑ i, ∑ j, q i * q j *
      ((coordZ (r i) - coordZ (r' j)) *
          TauCeti.Real.erf (α * (coordZ (r i) - coordZ (r' j))) +
        1 / (α * √π) * Real.exp (-α ^ 2 * (coordZ (r i) - coordZ (r' j)) ^ 2)) := by
    rw [ewald2DFourier_def, ewald2DFourier_def, ewald2DZeroMode_def, ewald2DZeroMode_def,
      hself_eq]
    let M1 : EuclideanSpace ℝ (Fin 3) → ℝ := fun v ↦
      ∑' n : {n : ℤ × ℤ // n ≠ 0},
        let h := recipVec2D Lx Ly n.1
        Real.cos ⟪h, v⟫ / ‖h‖ * ewald2DKernelG α ‖h‖ (coordZ v)
    have hM1_even : ∀ v, M1 (-v) = M1 v := fun v ↦ by
      dsimp [M1]
      refine tsum_congr fun n ↦ ?_
      simp only [inner_neg_right, Real.cos_neg, coordZ_neg, ewald2DKernelG_neg_z]
    let M0 : EuclideanSpace ℝ (Fin 3) → ℝ := fun v ↦
      coordZ v * TauCeti.Real.erf (α * coordZ v) +
        1 / (α * √π) * Real.exp (-α ^ 2 * coordZ v ^ 2)
    have hM0_even : ∀ v, M0 (-v) = M0 v := fun v ↦ by
      dsimp [M0]
      simp only [coordZ_neg, mul_neg, TauCeti.Real.erf_neg, even_two.neg_pow]
      ring
    have hb1 := hbilin_diff M1 hM1_even
    have hb0 := hbilin_diff M0 hM0_even
    dsimp [M1, M0] at hb1 hb0 ⊢
    simp only [coordZ_sub] at hb1 hb0
    linear_combination (1 / 4) * (π / (2 * Lx * Ly)) * hb1 +
      (1 / 4) * (-π / (Lx * Ly)) * hb0
  dsimp [realCross] at hreal_diff
  linarith [hreal_diff, hfour_diff]

/-- Exact 2D Fourier expansion for the cross Coulomb interaction between two vertically separated
charge-neutral configurations (`new.tex:558--566`): when all particles in `r'` lie strictly above
all particles in `r` (or all strictly below), the $\bm{h} = \bm{0}$ planar sheet contribution
cancels identically by charge neutrality. -/
theorem crossCoulombQ2D_eq_fourier {Lx Ly : ℝ} (hLx : 0 < Lx) (hLy : 0 < Ly)
    {N : ℕ} {q : Fin N → ℝ} (hq : IsChargeNeutral q)
    {r r' : Fin N → EuclideanSpace ℝ (Fin 3)}
    (hr : PairwiseDistinctMod2D Lx Ly r) (hr' : PairwiseDistinctMod2D Lx Ly r')
    (hsep : (∀ i j, coordZ (r i) < coordZ (r' j)) ∨ (∀ i j, coordZ (r' j) < coordZ (r i))) :
    Summable (fun n : ℤ × ℤ ↦
      ∑ i, ∑ j, q i * q j / ‖r i - r' j + latticeShift2D Lx Ly n‖) ∧
    ((1 / 2 : ℝ) * ∑' n : ℤ × ℤ,
        ∑ i, ∑ j, q i * q j / ‖r i - r' j + latticeShift2D Lx Ly n‖) =
      (π / (Lx * Ly)) * ∑ i, ∑ j, q i * q j *
        ∑' n : {n : ℤ × ℤ // n ≠ 0},
          Real.cos ⟪recipVec2D Lx Ly n.1, r i - r' j⟫ / ‖recipVec2D Lx Ly n.1‖ *
            Real.exp (-‖recipVec2D Lx Ly n.1‖ * |coordZ (r i) - coordZ (r' j)|) := by
  have hq0 : ∑ i, q i = 0 := (isChargeNeutral_iff q).mp hq
  have ht_fin_sum : ∀ (s : Finset (Fin N)) (f : Fin N → ℕ → ℝ) (g : Fin N → ℝ),
      (∀ i ∈ s, Tendsto (f i) atTop (𝓝 (g i))) →
        Tendsto (fun m ↦ ∑ i ∈ s, f i m) atTop (𝓝 (∑ i ∈ s, g i)) := by
    intro s f g hfg
    induction s using Finset.induction_on with
    | empty => simp
    | insert a s ha ih =>
        simp_rw [Finset.sum_insert ha]
        exact (hfg a (Finset.mem_insert_self a s)).add
          (ih fun b hb ↦ hfg b (Finset.mem_insert_of_mem hb))
  refine ⟨summable_crossCoulombCell hLx hLy hq r r', ?_⟩
  let αm : ℕ → ℝ := fun m ↦ (m : ℝ) + 1
  have hαm_pos : ∀ m, 0 < αm m := fun m ↦ by dsimp [αm]; positivity
  have hE_alpha : ∀ m : ℕ,
      ((1 / 2 : ℝ) * ∑' n : ℤ × ℤ,
        ∑ i, ∑ j, q i * q j / ‖r i - r' j + latticeShift2D Lx Ly n‖) =
      (1 / 2 : ℝ) *
        (∑' n : ℤ × ℤ, ∑ i, ∑ j,
          q i * q j * TauCeti.Real.erfc (αm m * ‖r i - r' j + latticeShift2D Lx Ly n‖) /
            ‖r i - r' j + latticeShift2D Lx Ly n‖) +
      (π / (2 * Lx * Ly)) * ∑ i, ∑ j, q i * q j *
        (∑' n : {n : ℤ × ℤ // n ≠ 0},
          let h := recipVec2D Lx Ly n.1
          Real.cos ⟪h, r i - r' j⟫ / ‖h‖ *
            ewald2DKernelG (αm m) ‖h‖ (coordZ (r i) - coordZ (r' j))) +
      (-π / (Lx * Ly)) * ∑ i, ∑ j, q i * q j *
        ((coordZ (r i) - coordZ (r' j)) *
            TauCeti.Real.erf (αm m * (coordZ (r i) - coordZ (r' j))) +
          1 / (αm m * √π) * Real.exp (-(αm m) ^ 2 * (coordZ (r i) - coordZ (r' j)) ^ 2)) :=
    fun m ↦ crossCoulombQ2D_eq_ewald2D hLx hLy (hαm_pos m) hq hr hr' hsep
  have hlim_real : Tendsto (fun m : ℕ ↦
      (1 / 2 : ℝ) * ∑' n : ℤ × ℤ, ∑ i, ∑ j,
        q i * q j * TauCeti.Real.erfc (αm m * ‖r i - r' j + latticeShift2D Lx Ly n‖) /
          ‖r i - r' j + latticeShift2D Lx Ly n‖) atTop (𝓝 0) := by
    have hs_bound := summable_crossRealCell hLx hLy one_pos (fun i ↦ |q i|) r r'
    have ht_zero : Tendsto (fun m : ℕ ↦ ∑' n : ℤ × ℤ, ∑ i, ∑ j,
        q i * q j * TauCeti.Real.erfc (αm m * ‖r i - r' j + latticeShift2D Lx Ly n‖) /
          ‖r i - r' j + latticeShift2D Lx Ly n‖) atTop (𝓝 (∑' _ : ℤ × ℤ, (0 : ℝ))) := by
      refine tendsto_tsum_of_dominated_convergence hs_bound (fun n ↦ ?_)
        (Eventually.of_forall fun m n ↦ ?_)
      · have hsum_0 : (0 : ℝ) = ∑ _i : Fin N, ∑ _j : Fin N, (0 : ℝ) := by simp
        rw [hsum_0]
        refine ht_fin_sum Finset.univ _ _ fun i _ ↦ ht_fin_sum Finset.univ _ _ fun j _ ↦ ?_
        have hd_pos : 0 < ‖r i - r' j + latticeShift2D Lx Ly n‖ := by
          rw [norm_pos_iff]
          intro h0
          have hz : coordZ (r i - r' j + latticeShift2D Lx Ly n) = 0 := by
            simpa using congrArg coordZ h0
          simp only [coordZ_add, coordZ_sub, coordZ_latticeShift2D, add_zero] at hz
          rcases hsep with hlt | hgt <;> [linarith [hlt i j]; linarith [hgt i j]]
        have htop : Tendsto (fun m : ℕ ↦ αm m * ‖r i - r' j + latticeShift2D Lx Ly n‖)
            atTop atTop :=
          (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds).atTop_mul_const hd_pos
        have herfc0 := ((TauCeti.Real.tendsto_erfc_atTop.comp htop).const_mul
          (q i * q j)).div_const ‖r i - r' j + latticeShift2D Lx Ly n‖
        simpa using herfc0
      · rw [Real.norm_eq_abs]
        refine (Finset.abs_sum_le_sum_abs _ _).trans
          ((Finset.sum_le_sum fun _ _ ↦ Finset.abs_sum_le_sum_abs _ _).trans ?_)
        refine Finset.sum_le_sum fun i _ ↦ Finset.sum_le_sum fun j _ ↦ ?_
        rw [abs_div, abs_mul, abs_mul, abs_of_pos (TauCeti.Real.erfc_pos _),
          abs_of_nonneg (norm_nonneg _)]
        have h1_le : 1 * ‖r i - r' j + latticeShift2D Lx Ly n‖ ≤
            αm m * ‖r i - r' j + latticeShift2D Lx Ly n‖ :=
          mul_le_mul_of_nonneg_right (by dsimp [αm]; linarith [Nat.cast_nonneg (α := ℝ) m])
            (norm_nonneg _)
        have herfc_anti : TauCeti.Real.erfc (αm m * ‖r i - r' j + latticeShift2D Lx Ly n‖) ≤
            TauCeti.Real.erfc (1 * ‖r i - r' j + latticeShift2D Lx Ly n‖) := by
          let a0 := 1 * ‖r i - r' j + latticeShift2D Lx Ly n‖
          let b0 := αm m * ‖r i - r' j + latticeShift2D Lx Ly n‖
          have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt
            (fun t _ ↦ TauCeti.Real.hasDerivAt_erfc t)
            ((by fun_prop :
              Continuous (fun t ↦ -(2 / √π * Real.exp (-t ^ 2)))).intervalIntegrable a0 b0)
          have hnp : ∫ t in a0..b0, -(2 / √π * Real.exp (-t ^ 2)) ≤ 0 := by
            have hnn : 0 ≤ ∫ t in a0..b0, 2 / √π * Real.exp (-t ^ 2) :=
              intervalIntegral.integral_nonneg h1_le fun t _ ↦ by positivity
            rw [intervalIntegral.integral_neg]
            linarith
          linarith
        exact div_le_div_of_nonneg_right
          (mul_le_mul_of_nonneg_left herfc_anti (by positivity)) (norm_nonneg _)
    simpa using ht_zero.const_mul (1 / 2 : ℝ)
  have hlim_modes : Tendsto (fun m : ℕ ↦
      (π / (2 * Lx * Ly)) * ∑ i, ∑ j, q i * q j *
        (∑' n : {n : ℤ × ℤ // n ≠ 0},
          let h := recipVec2D Lx Ly n.1
          Real.cos ⟪h, r i - r' j⟫ / ‖h‖ *
            ewald2DKernelG (αm m) ‖h‖ (coordZ (r i) - coordZ (r' j))))
      atTop
      (𝓝 ((π / (Lx * Ly)) * ∑ i, ∑ j, q i * q j *
        ∑' n : {n : ℤ × ℤ // n ≠ 0},
          Real.cos ⟪recipVec2D Lx Ly n.1, r i - r' j⟫ / ‖recipVec2D Lx Ly n.1‖ *
            Real.exp (-‖recipVec2D Lx Ly n.1‖ * |coordZ (r i) - coordZ (r' j)|))) := by
    have hsum_lim : Tendsto (fun m : ℕ ↦
        ∑ i, ∑ j, q i * q j *
          (∑' n : {n : ℤ × ℤ // n ≠ 0},
            let h := recipVec2D Lx Ly n.1
            Real.cos ⟪h, r i - r' j⟫ / ‖h‖ *
              ewald2DKernelG (αm m) ‖h‖ (coordZ (r i) - coordZ (r' j))))
        atTop
        (𝓝 (∑ i, ∑ j, q i * q j *
          ∑' n : {n : ℤ × ℤ // n ≠ 0},
            Real.cos ⟪recipVec2D Lx Ly n.1, r i - r' j⟫ / ‖recipVec2D Lx Ly n.1‖ *
              (2 * Real.exp (-‖recipVec2D Lx Ly n.1‖ * |coordZ (r i) - coordZ (r' j)|)))) := by
      refine ht_fin_sum Finset.univ _ _ fun i _ ↦ ht_fin_sum Finset.univ _ _ fun j _ ↦ ?_
      let dz := coordZ (r i) - coordZ (r' j)
      have hdz_ne : dz ≠ 0 := by
        dsimp [dz]
        rcases hsep with hlt | hgt <;> [linarith [hlt i j]; linarith [hgt i j]]
      have hdz_pos : 0 < |dz| := abs_pos.mpr hdz_ne
      have hs_dom := (summable_exp_neg_mul_recipVec2D_div_norm hLx hLy hdz_pos).mul_left 3
      have ht_ij := tendsto_tsum_of_dominated_convergence hs_dom
        (f := fun m (n : {n : ℤ × ℤ // n ≠ 0}) ↦
          Real.cos ⟪recipVec2D Lx Ly n.1, r i - r' j⟫ / ‖recipVec2D Lx Ly n.1‖ *
            ewald2DKernelG (αm m) ‖recipVec2D Lx Ly n.1‖ dz)
        (g := fun n : {n : ℤ × ℤ // n ≠ 0} ↦
          Real.cos ⟪recipVec2D Lx Ly n.1, r i - r' j⟫ / ‖recipVec2D Lx Ly n.1‖ *
            (2 * Real.exp (-‖recipVec2D Lx Ly n.1‖ * |dz|)))
        (fun n ↦ (tendsto_ewald2DKernelG_atTop hdz_ne).const_mul _)
        (Eventually.of_forall fun m n ↦ by
          let h := ‖recipVec2D Lx Ly n.1‖
          have hh : 0 < h := recipVec2D_norm_pos hLx hLy n.2
          rw [Real.norm_eq_abs, abs_mul, abs_div, abs_of_pos hh,
            abs_of_nonneg (ewald2DKernelG_nonneg (αm m) h dz)]
          have hc : |Real.cos ⟪recipVec2D Lx Ly n.1, r i - r' j⟫| / h ≤ 1 / h :=
            div_le_div_of_nonneg_right (Real.abs_cos_le_one _) hh.le
          have hg := ewald2DKernelG_le_three_exp (hαm_pos m) hh.le dz
          calc
            |Real.cos ⟪recipVec2D Lx Ly n.1, r i - r' j⟫| / h * ewald2DKernelG (αm m) h dz
                ≤ (1 / h) * (3 * Real.exp (-h * |dz|)) :=
                  mul_le_mul hc hg (ewald2DKernelG_nonneg (αm m) h dz) (by positivity)
            _ = 3 * (Real.exp (-|dz| * h) / h) := by ring_nf)
      exact ht_ij.const_mul (q i * q j)
    suffices heq : (π / (2 * Lx * Ly)) * (∑ i, ∑ j, q i * q j *
        ∑' n : {n : ℤ × ℤ // n ≠ 0},
          Real.cos ⟪recipVec2D Lx Ly n.1, r i - r' j⟫ / ‖recipVec2D Lx Ly n.1‖ *
            (2 * Real.exp (-‖recipVec2D Lx Ly n.1‖ * |coordZ (r i) - coordZ (r' j)|))) =
        (π / (Lx * Ly)) * ∑ i, ∑ j, q i * q j *
          ∑' n : {n : ℤ × ℤ // n ≠ 0},
            Real.cos ⟪recipVec2D Lx Ly n.1, r i - r' j⟫ / ‖recipVec2D Lx Ly n.1‖ *
              Real.exp (-‖recipVec2D Lx Ly n.1‖ * |coordZ (r i) - coordZ (r' j)|) from
      heq ▸ hsum_lim.const_mul (π / (2 * Lx * Ly))
    have hpull2 : ∀ i j : Fin N,
        (∑' n : {n : ℤ × ℤ // n ≠ 0},
          Real.cos ⟪recipVec2D Lx Ly n.1, r i - r' j⟫ / ‖recipVec2D Lx Ly n.1‖ *
            (2 * Real.exp (-‖recipVec2D Lx Ly n.1‖ * |coordZ (r i) - coordZ (r' j)|))) =
        2 * ∑' n : {n : ℤ × ℤ // n ≠ 0},
          Real.cos ⟪recipVec2D Lx Ly n.1, r i - r' j⟫ / ‖recipVec2D Lx Ly n.1‖ *
            Real.exp (-‖recipVec2D Lx Ly n.1‖ * |coordZ (r i) - coordZ (r' j)|) := by
      intro i j
      rw [← tsum_mul_left]
      exact tsum_congr fun _ ↦ by ring
    simp_rw [hpull2]
    rw [Finset.mul_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [Finset.mul_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    generalize (∑' n : {n : ℤ × ℤ // n ≠ 0},
      Real.cos ⟪recipVec2D Lx Ly n.1, r i - r' j⟫ / ‖recipVec2D Lx Ly n.1‖ *
        Real.exp (-‖recipVec2D Lx Ly n.1‖ * |coordZ (r i) - coordZ (r' j)|)) = T
    field_simp [hLx.ne', hLy.ne']
  have hlim_zero : Tendsto (fun m : ℕ ↦
      (-π / (Lx * Ly)) * ∑ i, ∑ j, q i * q j *
        ((coordZ (r i) - coordZ (r' j)) *
            TauCeti.Real.erf (αm m * (coordZ (r i) - coordZ (r' j))) +
          1 / (αm m * √π) * Real.exp (-(αm m) ^ 2 * (coordZ (r i) - coordZ (r' j)) ^ 2)))
      atTop (𝓝 0) := by
    have hsum_lim : Tendsto (fun m : ℕ ↦
        ∑ i, ∑ j, q i * q j *
          ((coordZ (r i) - coordZ (r' j)) *
              TauCeti.Real.erf (αm m * (coordZ (r i) - coordZ (r' j))) +
            1 / (αm m * √π) * Real.exp (-(αm m) ^ 2 * (coordZ (r i) - coordZ (r' j)) ^ 2)))
        atTop (𝓝 (∑ i, ∑ j, q i * q j * |coordZ (r i) - coordZ (r' j)|)) := by
      refine ht_fin_sum Finset.univ _ _ fun i _ ↦ ht_fin_sum Finset.univ _ _ fun j _ ↦ ?_
      let dz := coordZ (r i) - coordZ (r' j)
      have hdz_ne : dz ≠ 0 := by
        dsimp [dz]
        rcases hsep with hlt | hgt <;> [linarith [hlt i j]; linarith [hgt i j]]
      have hα_top : Tendsto αm atTop atTop :=
        tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds
      have ht_erf : Tendsto (fun m : ℕ ↦ dz * TauCeti.Real.erf (αm m * dz)) atTop (𝓝 |dz|) := by
        rcases lt_or_gt_of_ne hdz_ne with hneg | hpos
        · have hbot : Tendsto (fun m : ℕ ↦ αm m * dz) atTop atBot :=
            (tendsto_neg_atTop_atBot.comp (hα_top.atTop_mul_const (neg_pos.mpr hneg))).congr
              fun m ↦ by dsimp; ring
          have h := (TauCeti.Real.tendsto_erf_atBot.comp hbot).const_mul dz
          rw [abs_of_neg hneg]
          simpa using h
        · have htop : Tendsto (fun m : ℕ ↦ αm m * dz) atTop atTop := hα_top.atTop_mul_const hpos
          have h := (TauCeti.Real.tendsto_erf_atTop.comp htop).const_mul dz
          rw [abs_of_pos hpos]
          simpa using h
      have ht_exp : Tendsto (fun m : ℕ ↦
          1 / (αm m * √π) * Real.exp (-(αm m) ^ 2 * dz ^ 2)) atTop (𝓝 0) := by
        refine squeeze_zero_norm (a := fun m : ℕ ↦ (1 / √π) * (αm m)⁻¹) (fun m ↦ ?_) ?_
        · rw [Real.norm_eq_abs, abs_mul, abs_of_pos (by positivity : 0 < 1 / (αm m * √π)),
            abs_of_pos (Real.exp_pos _)]
          have he1 : Real.exp (-(αm m) ^ 2 * dz ^ 2) ≤ 1 :=
            Real.exp_le_one_iff.mpr (by nlinarith [sq_nonneg (αm m * dz)])
          calc
            1 / (αm m * √π) * Real.exp (-(αm m) ^ 2 * dz ^ 2)
                ≤ 1 / (αm m * √π) * 1 := mul_le_mul_of_nonneg_left he1 (by positivity)
            _ = (1 / √π) * (αm m)⁻¹ := by field_simp [(hαm_pos m).ne']
        · simpa using (tendsto_inv_atTop_zero.comp hα_top).const_mul (1 / √π)
      exact ((ht_erf.add ht_exp).const_mul (q i * q j)).trans_eq (by ring_nf; rfl)
    have hsheet_zero : (∑ i, ∑ j, q i * q j * |coordZ (r i) - coordZ (r' j)|) = 0 := by
      rcases hsep with hlt | hgt
      · have habs : ∀ i j, |coordZ (r i) - coordZ (r' j)| = coordZ (r' j) - coordZ (r i) :=
          fun i j ↦ by rw [abs_sub_comm, abs_of_pos (sub_pos.mpr (hlt i j))]
        simp_rw [habs, mul_sub, Finset.sum_sub_distrib]
        have s1 : (∑ i, ∑ j, q i * q j * coordZ (r' j)) = 0 := by
          rw [Finset.sum_comm]
          refine Finset.sum_eq_zero fun j _ ↦ ?_
          have : (∑ i, q i * q j * coordZ (r' j)) = (∑ i, q i) * (q j * coordZ (r' j)) := by
            rw [Finset.sum_mul]; refine Finset.sum_congr rfl fun _ _ ↦ by ring
          rw [this, hq0, zero_mul]
        have s2 : (∑ i, ∑ j, q i * q j * coordZ (r i)) = 0 := by
          refine Finset.sum_eq_zero fun i _ ↦ ?_
          have : (∑ j, q i * q j * coordZ (r i)) = q i * coordZ (r i) * ∑ j, q j := by
            rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun _ _ ↦ by ring
          rw [this, hq0, mul_zero]
        rw [s1, s2, sub_self]
      · have habs : ∀ i j, |coordZ (r i) - coordZ (r' j)| = coordZ (r i) - coordZ (r' j) :=
          fun i j ↦ abs_of_pos (sub_pos.mpr (hgt i j))
        simp_rw [habs, mul_sub, Finset.sum_sub_distrib]
        have s1 : (∑ i, ∑ j, q i * q j * coordZ (r i)) = 0 := by
          refine Finset.sum_eq_zero fun i _ ↦ ?_
          have : (∑ j, q i * q j * coordZ (r i)) = q i * coordZ (r i) * ∑ j, q j := by
            rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun _ _ ↦ by ring
          rw [this, hq0, mul_zero]
        have s2 : (∑ i, ∑ j, q i * q j * coordZ (r' j)) = 0 := by
          rw [Finset.sum_comm]
          refine Finset.sum_eq_zero fun j _ ↦ ?_
          have : (∑ i, q i * q j * coordZ (r' j)) = (∑ i, q i) * (q j * coordZ (r' j)) := by
            rw [Finset.sum_mul]; refine Finset.sum_congr rfl fun _ _ ↦ by ring
          rw [this, hq0, zero_mul]
        rw [s1, s2, sub_self]
    rw [hsheet_zero] at hsum_lim
    simpa using hsum_lim.const_mul (-π / (Lx * Ly))
  have hrhs_tend := (hlim_real.add hlim_modes).add hlim_zero
  simp only [zero_add, add_zero] at hrhs_tend
  exact tendsto_nhds_unique tendsto_const_nhds (hrhs_tend.congr fun m ↦ (hE_alpha m).symm)

end Papers.arxiv_2405_06333

end

end
