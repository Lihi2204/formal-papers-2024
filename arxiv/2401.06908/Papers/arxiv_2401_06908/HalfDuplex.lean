module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Pavel Mach, Zdenek Becvar, Mohammadsaleh
   Nikooroo, "Multi-hop Relaying with Mixed Half and Full Duplex Relays for Offloading to MEC",
   arXiv:2401.06908 (v1), https://arxiv.org/abs/2401.06908v1. Original paper copyright (c) 2024
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.Data.Matrix.Basic
public import Papers.arxiv_2401_06908.ConvexCalculus
public import Papers.arxiv_2401_06908.SystemModel

/-!
# HD+HD Multi-Hop Relaying Optimization (Section IV.A, Lemma 1)

This module formalizes Section IV.A of Pavel Mach, Zdenek Becvar, and
Mohammadsaleh Nikooroo, *"Multi-hop Relaying with Mixed Half and Full Duplex Relays for Offloading
to MEC"* (`arXiv:2401.06908v1`), covering the half-duplex power inversion, sum
energy expression, bandwidth monotonicity (`b_n = B_{\max}`), reformulated
problem, diagonal Hessian matrix, and Lemma 1 (convexity of the objective and
constraints of `(P1)`).

## Main declarations

* `Papers.arxiv_2401_06908.hdHopPower` and `Papers.arxiv_2401_06908.hdHopEnergy`:
  closed-form half-duplex hop power $p_n = \frac{K_n}{g_n}(2^{D/(t_n^{hd} b_n)} - 1)$ and energy
  $E_n^{hd} = t_n^{hd} p_n$.
* `Papers.arxiv_2401_06908.hdTotalEnergy` and `Papers.arxiv_2401_06908.hdReducedEnergy`:
  three-hop HD+HD sum energy objective before and after setting $b_n = B_{\max}$.
* `Papers.arxiv_2401_06908.hdHopEnergy_strictAntiOn_bandwidth` and
  `Papers.arxiv_2401_06908.hdReducedEnergy_le_hdTotalEnergy`: strict decrease of per-hop energy in
  bandwidth $b_n$ and optimality of $b_n = B_{\max}$.
* `Papers.arxiv_2401_06908.hdMinSlotTime` and
  `Papers.arxiv_2401_06908.hdHopPower_le_iff_minSlotTime_le`: linear reformulation
  $t_n^{hd} \ge \frac{D}{B_{\max}\log_2(1 + g_n P_{\max}/K_n)}$ of the peak power bound
  $p_n \le P_{\max}$.
* `Papers.arxiv_2401_06908.hdHessianMatrix` and
  `Papers.arxiv_2401_06908.hdHessianMatrix_posDef`: the $3 \times 3$ diagonal Hessian matrix $H$
  and proof of its positive definiteness on $(0, \infty)^3$.
* `Papers.arxiv_2401_06908.lemma1_hdObjective_strictConvexOn`,
  `Papers.arxiv_2401_06908.lemma1_hdObjective_convexOn`, and
  `Papers.arxiv_2401_06908.lemma1_hdFeasible_convex`: Lemma 1 (strict convexity and convexity of
  the objective of `(P1)` and convexity of all constraints).

## Source correspondence

Read against `Offloading_relaying_CR2.tex` (`arXiv:2401.06908v1`):
* `\label{IVa}` (lines 260–316):
  - Eq. (12) `\label{P_HD}` (lines 264–267): `hdHopPower`, `hdHopPower_pos`
  - Eq. (13) `\label{E_HDHD}` (lines 269–272): `hdHopEnergy`, `hdTotalEnergy`
  - Bandwidth monotonicity (line 274): `hdHopEnergy_strictAntiOn_bandwidth`,
    `hdReducedEnergy_le_hdTotalEnergy`
  - Eq. (14) `\label{P1}` (lines 276–286): `hdReducedEnergy`, `IsHdFeasible`
  - Lemma 1 (lines 295–315):
    - Eq. (15) (lines 301–306): `hdHessianConst`, `hdHessianMatrix`, `hdHessianMatrix_posDef`
    - Eq. (16) (lines 311–314): `hdMinSlotTime`, `hdHopPower_le_iff_minSlotTime_le`
    - Joint convexity of `(P1)`: `lemma1_hdObjective_strictConvexOn`,
      `lemma1_hdObjective_convexOn`, `lemma1_hdFeasible_convex`

## Formalization Notes
None.
-/

@[expose] public section
noncomputable section

open Set
open scoped BigOperators

namespace Papers.arxiv_2401_06908

/-! ### Half-duplex hop power, energy, and bandwidth monotonicity -/

/-- Closed-form half-duplex hop transmission power
$p_n = \frac{K_n}{g_n}\bigl(2^{D/(t_n^{hd} b_n)} - 1\bigr)$ with $K_n = b_n(\sigma + I_b)$. -/
def hdHopPower (σ I_b D b t g : ℝ) : ℝ :=
  (b * (σ + I_b) / g) * ((2 : ℝ) ^ (D / (t * b)) - 1)

/-- Definitional unfolding of `hdHopPower`. -/
theorem hdHopPower_def (σ I_b D b t g : ℝ) :
    hdHopPower σ I_b D b t g = (b * (σ + I_b) / g) * ((2 : ℝ) ^ (D / (t * b)) - 1) := rfl

/-- Positivity of `hdHopPower` for positive parameters. -/
theorem hdHopPower_pos {σ I_b D b t g : ℝ}
    (hN : 0 < σ + I_b) (hD : 0 < D) (hb : 0 < b) (ht : 0 < t) (hg : 0 < g) :
    0 < hdHopPower σ I_b D b t g :=
  mul_pos (div_pos (mul_pos hb hN) hg) (rpowTwoDiv_pos hD (mul_pos ht hb))

/-- Half-duplex single-hop transmission energy $E_n^{hd} = t_n^{hd} p_n$. -/
def hdHopEnergy (σ I_b D b t g : ℝ) : ℝ :=
  t * hdHopPower σ I_b D b t g

/-- Definitional unfolding of `hdHopEnergy`. -/
theorem hdHopEnergy_def (σ I_b D b t g : ℝ) :
    hdHopEnergy σ I_b D b t g = t * hdHopPower σ I_b D b t g := rfl

/-- Representation of `hdHopEnergy` via the univariate kernel `mulRpowTwoDiv D (t * b)`. -/
theorem hdHopEnergy_eq_mulRpowTwoDiv (σ I_b D b t g : ℝ) :
    hdHopEnergy σ I_b D b t g = ((σ + I_b) / g) * mulRpowTwoDiv D (t * b) := by
  rw [hdHopEnergy_def, hdHopPower_def, mulRpowTwoDiv_def]
  ring

/-- Strict decrease of `hdHopEnergy` with respect to allocated bandwidth $b_n \in (0, \infty)$
for fixed positive slot duration $t_n > 0$. -/
theorem hdHopEnergy_strictAntiOn_bandwidth {σ I_b D t g : ℝ}
    (hN : 0 < σ + I_b) (hD : 0 < D) (ht : 0 < t) (hg : 0 < g) :
    StrictAntiOn (fun b ↦ hdHopEnergy σ I_b D b t g) (Ioi 0) := by
  intro b₁ hb₁ b₂ hb₂ hb
  simp only [hdHopEnergy_eq_mulRpowTwoDiv]
  refine mul_lt_mul_of_pos_left ?_ (div_pos hN hg)
  exact strictAntiOn_mulRpowTwoDiv hD (mul_pos ht hb₁) (mul_pos ht hb₂)
    (mul_lt_mul_of_pos_left hb ht)

/-- Three-hop HD+HD sum transmission energy $\sum_{n=1}^3 E_n^{hd}(t_n, b_n)$. -/
def hdTotalEnergy (σ I_b D : ℝ) (g b t : Fin 3 → ℝ) : ℝ :=
  ∑ i : Fin 3, hdHopEnergy σ I_b D (b i) (t i) (g i)

/-- Reduced HD+HD sum energy objective of `(P1)` obtained by setting $b_n = B_{\max}$ on all
three hops. -/
def hdReducedEnergy (σ I_b D B_max : ℝ) (g t : Fin 3 → ℝ) : ℝ :=
  hdTotalEnergy σ I_b D g (fun _ ↦ B_max) t

/-- Setting $b_n = B_{\max}$ on every hop minimizes `hdTotalEnergy` over all bandwidth vectors
$0 < b_n \le B_{\max}$. -/
theorem hdReducedEnergy_le_hdTotalEnergy {σ I_b D B_max : ℝ} {g b t : Fin 3 → ℝ}
    (hN : 0 < σ + I_b) (hD : 0 < D) (hg : ∀ i, 0 < g i) (ht : ∀ i, 0 < t i)
    (hb_pos : ∀ i, 0 < b i) (hb_le : ∀ i, b i ≤ B_max) :
    hdReducedEnergy σ I_b D B_max g t ≤ hdTotalEnergy σ I_b D g b t := by
  simp only [hdReducedEnergy, hdTotalEnergy]
  refine Finset.sum_le_sum fun i _ ↦ ?_
  have hB : 0 < B_max := lt_of_lt_of_le (hb_pos i) (hb_le i)
  exact (hdHopEnergy_strictAntiOn_bandwidth hN hD (ht i) (hg i)).antitoneOn
    (hb_pos i) hB (hb_le i)

/-! ### Power-bound reformulation, diagonal Hessian, and Lemma 1 -/

/-- Minimum slot duration $\frac{D}{B_{\max}\log_2(1 + g_n P_{\max}/K_n)}$ corresponding to
the peak transmit power constraint $p_n \le P_{\max}$ at $b_n = B_{\max}$. -/
def hdMinSlotTime (σ I_b D B_max P_max g_i : ℝ) : ℝ :=
  D / (B_max * Real.logb 2 (1 + g_i * P_max / (B_max * (σ + I_b))))

/-- Equivalence of the peak power constraint $p_n \le P_{\max}$ with the linear lower bound
$t_n^{hd} \ge \frac{D}{B_{\max}\log_2(1 + g_n P_{\max}/K_n)}$ for $t_n^{hd} > 0$. -/
theorem hdHopPower_le_iff_minSlotTime_le {σ I_b D B_max P_max g_i t_i : ℝ}
    (hN : 0 < σ + I_b) (hB : 0 < B_max) (hP : 0 < P_max)
    (hg : 0 < g_i) (ht : 0 < t_i) :
    hdHopPower σ I_b D B_max t_i g_i ≤ P_max ↔
      hdMinSlotTime σ I_b D B_max P_max g_i ≤ t_i := by
  have hBK : 0 < B_max * (σ + I_b) := mul_pos hB hN
  have hsnr : 0 < g_i * P_max / (B_max * (σ + I_b)) := div_pos (mul_pos hg hP) hBK
  have hlog : 0 < Real.logb 2 (1 + g_i * P_max / (B_max * (σ + I_b))) :=
    Real.logb_pos (by norm_num) (by linarith)
  have hden : 0 < B_max * Real.logb 2 (1 + g_i * P_max / (B_max * (σ + I_b))) :=
    mul_pos hB hlog
  rw [hdHopPower_def, hdMinSlotTime, div_le_iff₀ hden,
    mul_comm t_i (B_max * Real.logb 2 (1 + g_i * P_max / (B_max * (σ + I_b)))),
    ← div_le_iff₀ ht]
  constructor
  · intro hp
    have h1 : (2 : ℝ) ^ (D / (t_i * B_max)) - 1 ≤ g_i * P_max / (B_max * (σ + I_b)) := by
      rw [div_mul_eq_mul_div, div_le_iff₀ hg] at hp
      rw [le_div_iff₀ hBK]
      linarith
    have h2 : (2 : ℝ) ^ (D / (t_i * B_max)) ≤ 1 + g_i * P_max / (B_max * (σ + I_b)) := by
      linarith
    have h3 := Real.logb_le_logb_of_le (by norm_num : (1 : ℝ) < 2)
      (Real.rpow_pos_of_pos (by norm_num : (0 : ℝ) < 2) _) h2
    rw [Real.logb_rpow (by norm_num) (by norm_num), div_le_iff₀ (mul_pos ht hB)] at h3
    rw [div_le_iff₀ ht]
    calc D ≤ Real.logb 2 (1 + g_i * P_max / (B_max * (σ + I_b))) * (t_i * B_max) := h3
      _ = B_max * Real.logb 2 (1 + g_i * P_max / (B_max * (σ + I_b))) * t_i := by ring
  · intro htmin
    rw [div_le_iff₀ ht] at htmin
    have h1 : D / (t_i * B_max) ≤ Real.logb 2 (1 + g_i * P_max / (B_max * (σ + I_b))) := by
      rw [div_le_iff₀ (mul_pos ht hB)]
      calc D ≤ B_max * Real.logb 2 (1 + g_i * P_max / (B_max * (σ + I_b))) * t_i := htmin
        _ = Real.logb 2 (1 + g_i * P_max / (B_max * (σ + I_b))) * (t_i * B_max) := by ring
    have h2 : (2 : ℝ) ^ (D / (t_i * B_max)) ≤ 1 + g_i * P_max / (B_max * (σ + I_b)) := by
      calc (2 : ℝ) ^ (D / (t_i * B_max))
          ≤ (2 : ℝ) ^ Real.logb 2 (1 + g_i * P_max / (B_max * (σ + I_b))) :=
            Real.rpow_le_rpow_of_exponent_le (by norm_num) h1
        _ = 1 + g_i * P_max / (B_max * (σ + I_b)) :=
            Real.rpow_logb (by norm_num) (by norm_num) (by linarith)
    have h3 : (2 : ℝ) ^ (D / (t_i * B_max)) - 1 ≤ g_i * P_max / (B_max * (σ + I_b)) := by
      linarith
    rw [le_div_iff₀ hBK] at h3
    rw [div_mul_eq_mul_div, div_le_iff₀ hg]
    linarith

/-- Hessian scaling constant $L = (\sigma + I_b) D^2 \ln^2(2) / B_{\max}$. -/
def hdHessianConst (σ I_b D B_max : ℝ) : ℝ :=
  (σ + I_b) * D ^ 2 * (Real.log 2) ^ 2 / B_max

/-- The $3 \times 3$ diagonal Hessian matrix $H$ of `hdReducedEnergy` at $\boldsymbol{\mathcal{T}}$
with diagonal entries $L \frac{2^{D/(t_i B_{\max})}}{t_i^3 g_i}$. -/
def hdHessianMatrix (σ I_b D B_max : ℝ) (g t : Fin 3 → ℝ) : Matrix (Fin 3) (Fin 3) ℝ :=
  Matrix.diagonal fun i ↦
    hdHessianConst σ I_b D B_max * (2 : ℝ) ^ (D / (t i * B_max)) / ((t i) ^ 3 * g i)

/-- Positive definiteness of the $3 \times 3$ diagonal Hessian matrix `hdHessianMatrix` on
$(0, \infty)^3$: $v^T H v > 0$ for every nonzero $v \in \mathbb{R}^3$. -/
theorem hdHessianMatrix_posDef {σ I_b D B_max : ℝ} {g t : Fin 3 → ℝ}
    (hN : 0 < σ + I_b) (hD : 0 < D) (hB : 0 < B_max)
    (hg : ∀ i, 0 < g i) (ht : ∀ i, 0 < t i) {v : Fin 3 → ℝ} (hv : v ≠ 0) :
    0 < ∑ i : Fin 3, ∑ j : Fin 3, v i * hdHessianMatrix σ I_b D B_max g t i j * v j := by
  have hlog2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hL : 0 < hdHessianConst σ I_b D B_max := by
    rw [hdHessianConst]
    positivity
  have hdiag_pos : ∀ i : Fin 3,
      0 < hdHessianConst σ I_b D B_max * (2 : ℝ) ^ (D / (t i * B_max)) / ((t i) ^ 3 * g i) := by
    intro i
    have hpow : 0 < (2 : ℝ) ^ (D / (t i * B_max)) := Real.rpow_pos_of_pos (by norm_num) _
    have hden : 0 < (t i) ^ 3 * g i := mul_pos (pow_pos (ht i) 3) (hg i)
    positivity
  have hsum_eq :
      (∑ i : Fin 3, ∑ j : Fin 3, v i * hdHessianMatrix σ I_b D B_max g t i j * v j) =
      ∑ i : Fin 3,
        (hdHessianConst σ I_b D B_max * (2 : ℝ) ^ (D / (t i * B_max)) / ((t i) ^ 3 * g i)) *
          (v i) ^ 2 := by
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [Finset.sum_eq_single i]
    · simp [hdHessianMatrix]; ring
    · intro j _ hji
      simp [hdHessianMatrix, Matrix.diagonal_apply_ne _ (Ne.symm hji)]
    · intro hi
      exact absurd (Finset.mem_univ i) hi
  rw [hsum_eq]
  obtain ⟨i₀, hi₀⟩ := Function.ne_iff.1 hv
  refine Finset.sum_pos' (fun i _ ↦ mul_nonneg (hdiag_pos i).le (sq_nonneg (v i)))
    ⟨i₀, Finset.mem_univ i₀, mul_pos (hdiag_pos i₀) (sq_pos_of_ne_zero hi₀)⟩

/-- Feasible slot-time set of the HD+HD problem `(P1)`:
(a) $\sum_{i=1}^3 t_i \le T_{\max} - t^{cp}$,
(b) $t_i > 0$ for all $i$, and
(c) $p_i(t_i, B_{\max}) \le P_{\max}$ for all $i$. -/
def IsHdFeasible (σ I_b D T_max t_cp P_max B_max : ℝ) (g t : Fin 3 → ℝ) : Prop :=
  (∑ i : Fin 3, t i ≤ T_max - t_cp) ∧
  (∀ i : Fin 3, 0 < t i) ∧
  (∀ i : Fin 3, hdHopPower σ I_b D B_max (t i) (g i) ≤ P_max)

/-- **Lemma 1 (Objective strict convexity)**: for positive system parameters, `hdReducedEnergy`
is strictly convex on the positive orthant $\{t \in \mathbb{R}^3 \mid \forall i,\; t_i > 0\}$. -/
theorem lemma1_hdObjective_strictConvexOn {σ I_b D B_max : ℝ} {g : Fin 3 → ℝ}
    (hN : 0 < σ + I_b) (hD : 0 < D) (hB : 0 < B_max) (hg : ∀ i, 0 < g i) :
    StrictConvexOn ℝ {t : Fin 3 → ℝ | ∀ i, 0 < t i} (hdReducedEnergy σ I_b D B_max g) := by
  have hconv_set : Convex ℝ {t : Fin 3 → ℝ | ∀ i, 0 < t i} := by
    intro t₁ ht₁ t₂ ht₂ a b ha hb hab i
    rcases eq_or_lt_of_le ha with rfl | ha'
    · simp only [zero_add] at hab
      simp [hab, ht₂ i]
    · exact add_pos_of_pos_of_nonneg (mul_pos ha' (ht₁ i)) (mul_nonneg hb (ht₂ i).le)
  refine ⟨hconv_set, fun t₁ ht₁ t₂ ht₂ ht_ne a b ha hb hab ↦ ?_⟩
  obtain ⟨i₀, hi₀⟩ := Function.ne_iff.1 ht_ne
  have hterm_le : ∀ i : Fin 3,
      hdHopEnergy σ I_b D B_max ((a • t₁ + b • t₂) i) (g i) ≤
        a * hdHopEnergy σ I_b D B_max (t₁ i) (g i) +
          b * hdHopEnergy σ I_b D B_max (t₂ i) (g i) := by
    intro i
    simp only [hdHopEnergy_eq_mulRpowTwoDiv, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
    have hlin : (a * t₁ i + b * t₂ i) * B_max = a * (t₁ i * B_max) + b * (t₂ i * B_max) := by
      ring
    rw [hlin]
    have hmul := (convexOn_mulRpowTwoDiv hD).2 (mul_pos (ht₁ i) hB) (mul_pos (ht₂ i) hB)
      ha.le hb.le hab
    simp only [smul_eq_mul] at hmul
    have hc : 0 < (σ + I_b) / g i := div_pos hN (hg i)
    nlinarith
  have hterm_lt :
      hdHopEnergy σ I_b D B_max ((a • t₁ + b • t₂) i₀) (g i₀) <
        a * hdHopEnergy σ I_b D B_max (t₁ i₀) (g i₀) +
          b * hdHopEnergy σ I_b D B_max (t₂ i₀) (g i₀) := by
    simp only [hdHopEnergy_eq_mulRpowTwoDiv, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
    have hlin : (a * t₁ i₀ + b * t₂ i₀) * B_max = a * (t₁ i₀ * B_max) + b * (t₂ i₀ * B_max) := by
      ring
    rw [hlin]
    have hne_mul : t₁ i₀ * B_max ≠ t₂ i₀ * B_max := fun h ↦ hi₀ (mul_right_cancel₀ hB.ne' h)
    have hmul := (strictConvexOn_mulRpowTwoDiv hD).2 (mul_pos (ht₁ i₀) hB) (mul_pos (ht₂ i₀) hB)
      hne_mul ha hb hab
    simp only [smul_eq_mul] at hmul
    have hc : 0 < (σ + I_b) / g i₀ := div_pos hN (hg i₀)
    nlinarith
  simp only [hdReducedEnergy, hdTotalEnergy, smul_eq_mul, Finset.mul_sum, ← Finset.sum_add_distrib]
  exact Finset.sum_lt_sum (fun i _ ↦ hterm_le i) ⟨i₀, Finset.mem_univ i₀, hterm_lt⟩

/-- **Lemma 1 (Objective convexity)**: `hdReducedEnergy` is convex on
$\{t \in \mathbb{R}^3 \mid \forall i,\; t_i > 0\}$. -/
theorem lemma1_hdObjective_convexOn {σ I_b D B_max : ℝ} {g : Fin 3 → ℝ}
    (hN : 0 < σ + I_b) (hD : 0 < D) (hB : 0 < B_max) (hg : ∀ i, 0 < g i) :
    ConvexOn ℝ {t : Fin 3 → ℝ | ∀ i, 0 < t i} (hdReducedEnergy σ I_b D B_max g) :=
  (lemma1_hdObjective_strictConvexOn hN hD hB hg).convexOn

/-- **Lemma 1 (Constraint convexity)**: all constraints of problem `(P1)` define a convex
feasible set in $\mathbb{R}^3$. -/
theorem lemma1_hdFeasible_convex {σ I_b D T_max t_cp P_max B_max : ℝ} {g : Fin 3 → ℝ}
    (hN : 0 < σ + I_b) (hB : 0 < B_max) (hP : 0 < P_max) (hg : ∀ i, 0 < g i) :
    Convex ℝ {t : Fin 3 → ℝ | IsHdFeasible σ I_b D T_max t_cp P_max B_max g t} := by
  rintro t₁ ⟨ht1_sum, ht1_pos, hp1⟩ t₂ ⟨ht2_sum, ht2_pos, hp2⟩ a b ha hb hab
  refine ⟨?_, ?_, ?_⟩
  · simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, Finset.sum_add_distrib, ← Finset.mul_sum]
    calc a * ∑ i, t₁ i + b * ∑ i, t₂ i
        ≤ a * (T_max - t_cp) + b * (T_max - t_cp) :=
          add_le_add (mul_le_mul_of_nonneg_left ht1_sum ha) (mul_le_mul_of_nonneg_left ht2_sum hb)
      _ = (a + b) * (T_max - t_cp) := by ring
      _ = T_max - t_cp := by rw [hab, one_mul]
  · intro i
    rcases eq_or_lt_of_le ha with rfl | ha'
    · simp only [zero_add] at hab
      simp [hab, ht2_pos i]
    · exact add_pos_of_pos_of_nonneg (mul_pos ha' (ht1_pos i)) (mul_nonneg hb (ht2_pos i).le)
  · intro i
    have ht_combo_pos : 0 < (a • t₁ + b • t₂) i := by
      rcases eq_or_lt_of_le ha with rfl | ha'
      · simp only [zero_add] at hab
        simp [hab, ht2_pos i]
      · exact add_pos_of_pos_of_nonneg (mul_pos ha' (ht1_pos i)) (mul_nonneg hb (ht2_pos i).le)
    rw [hdHopPower_le_iff_minSlotTime_le hN hB hP (hg i) ht_combo_pos]
    have h1 := (hdHopPower_le_iff_minSlotTime_le hN hB hP (hg i) (ht1_pos i)).1 (hp1 i)
    have h2 := (hdHopPower_le_iff_minSlotTime_le hN hB hP (hg i) (ht2_pos i)).1 (hp2 i)
    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
    calc hdMinSlotTime σ I_b D B_max P_max (g i)
        = (a + b) * hdMinSlotTime σ I_b D B_max P_max (g i) := by rw [hab, one_mul]
      _ = a * hdMinSlotTime σ I_b D B_max P_max (g i) +
            b * hdMinSlotTime σ I_b D B_max P_max (g i) := by ring
      _ ≤ a * t₁ i + b * t₂ i :=
          add_le_add (mul_le_mul_of_nonneg_left h1 ha) (mul_le_mul_of_nonneg_left h2 hb)

end Papers.arxiv_2401_06908
