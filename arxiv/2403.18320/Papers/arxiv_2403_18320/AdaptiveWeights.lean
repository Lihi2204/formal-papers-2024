/-
Copyright (c) 2026 The Formal Papers contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Zhenting Luan, Defeng Sun, Haoning Wang,
   Liping Zhang, "Efficient Online Prediction for High-Dimensional Time Series via Joint Tensor
   Tucker Decomposition", arXiv:2403.18320, https://arxiv.org/abs/2403.18320. Original paper
   copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2403_18320.Defs
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-!
# TOPA-AAW: Automatically Adaptive Weights and Online Updates (`arXiv:2403.18320`)

This module formalizes Section 4 and the parameter-sensitivity
properties of Section 5.2 from Zhenting Luan, Defeng Sun, Haoning
Wang, and Liping Zhang, *Efficient Online Prediction for High-Dimensional Time Series via Joint
Tensor Tucker Decomposition* (`arXiv:2403.18320`):

* Tucker-decomposition residual error `tuckerResidualError` (eq. `(37)`), nonnegativity, exactness
  vanishing, and orthogonal projection bound `0 ≤ tuckerResidualError ≤ 1`.
* Automatically adaptive weights `aawWeight` (eq. `(36)`), strict positivity and upper bound
  $(1 - \alpha)\beta \le \omega_t^{(T+1)} \le 1$ preventing data discard (Remark 3), strict
  monotonicity of the temporal damping factor $1 - \alpha^k$,
  and historical weight collapse at $\alpha = 1$ (Section 5.2).
* Sliding-window AAW objective `aawObjective` (eq. `(35)`), nonnegativity,
  exact recovery of `stageTwoObj` (eq. `(21)`) when $\tau = T + 1$ and $\omega_t \equiv 1$, and
  historical regularization collapse at $\alpha = 1$.
* Modified AAW online update formulas (Section 4, unnumbered display equations): new core
  initialization `aawNewCoreInit` with global quadratic optimality, Procrustes target
  `aawProcrustesTarget`, and sequential sliding-window core tensor update `aawCoreTensorUpdate`
  with per-step optimality.
* Per-iteration computational complexity scaling `aawTotalComplexity` vs. `topaTotalComplexity`
  (Section 4, $\tau / T$ reduction ratio).
-/

open scoped Matrix.Norms.Frobenius ComplexConjugate
open Matrix

public section

namespace Papers.arxiv_2403_18320

/-! ### 1. Tucker-Decomposition Residual Error `(37)` -/

/-- Relative Tucker-decomposition residual error (eq. `(37)`):
$$\epsilon_t^{(T+1)} =
\frac{\|\mathcal{X}_t - \mathcal{G}_t^{(T+1)} \prod_{m=1}^M \times_m U_m^{(T+1)}\|_F^2}
{\|\mathcal{X}_t\|_F^2}.$$
When $\mathcal{X}_t = 0$, real division totalizes to `0`. -/
@[expose] noncomputable def tuckerResidualError {M : ℕ} {I R : Fin M → ℕ}
    (X : Tensor M I) (G : Tensor M R)
    (U : (m : Fin M) → Matrix (Fin (I m)) (Fin (R m)) ℂ) : ℝ :=
  tensorNormSq (X - tuckerContract U G) / tensorNormSq X

/-- Definitional expansion of `tuckerResidualError`. -/
theorem tuckerResidualError_def {M : ℕ} {I R : Fin M → ℕ}
    (X : Tensor M I) (G : Tensor M R)
    (U : (m : Fin M) → Matrix (Fin (I m)) (Fin (R m)) ℂ) :
    tuckerResidualError X G U =
      tensorNormSq (X - tuckerContract U G) / tensorNormSq X := rfl

@[simp]
theorem tuckerResidualError_nonneg {M : ℕ} {I R : Fin M → ℕ}
    (X : Tensor M I) (G : Tensor M R)
    (U : (m : Fin M) → Matrix (Fin (I m)) (Fin (R m)) ℂ) :
    0 ≤ tuckerResidualError X G U :=
  div_nonneg (tensorNormSq_nonneg _) (tensorNormSq_nonneg _)

@[simp]
theorem tuckerResidualError_of_zero_tensor {M : ℕ} {I R : Fin M → ℕ}
    (G : Tensor M R) (U : (m : Fin M) → Matrix (Fin (I m)) (Fin (R m)) ℂ) :
    tuckerResidualError (0 : Tensor M I) G U = 0 := by
  simp [tuckerResidualError_def]

/-- Exact Tucker factorization yields zero residual error $\epsilon_t^{(T+1)} = 0$. -/
theorem tuckerResidualError_eq_zero_of_exact_tucker {M : ℕ} {I R : Fin M → ℕ}
    {X : Tensor M I} {G : Tensor M R}
    {U : (m : Fin M) → Matrix (Fin (I m)) (Fin (R m)) ℂ}
    (hX : X = tuckerContract U G) :
    tuckerResidualError X G U = 0 := by
  subst hX
  simp [tuckerResidualError_def]

/-- Orthogonal projection Pythagorean identity for Stiefel factor matrices:
$$\|\mathcal{X} - (\mathcal{X} \prod_{m=1}^M \times_m U_m^H) \prod_{m=1}^M \times_m U_m\|_F^2 +
\|\mathcal{X} \prod_{m=1}^M \times_m U_m^H\|_F^2 = \|\mathcal{X}\|_F^2.$$ -/
theorem tensorNormSq_sub_tuckerContract_proj {M : ℕ} {I R : Fin M → ℕ}
    {U : (m : Fin M) → Matrix (Fin (I m)) (Fin (R m)) ℂ} (hU : IsAllStiefelFactors U)
    (X : Tensor M I) :
    tensorNormSq (X - tuckerContract U (tuckerContract (fun m ↦ (U m)ᴴ) X)) +
      tensorNormSq (tuckerContract (fun m ↦ (U m)ᴴ) X) = tensorNormSq X := by
  let G := tuckerContract (fun m ↦ (U m)ᴴ) X
  have hinner : RCLike.re (tensorInner X (tuckerContract U G)) = tensorNormSq G := by
    have hconj : tensorInner X (tuckerContract U G) =
        starRingEnd ℂ (tensorInner (tuckerContract U G) X) :=
      (tensorInner_conj_symm X (tuckerContract U G)).symm
    rw [hconj, tensorInner_tuckerContract_left, tensorInner_self_eq_tensorNormSq]
    simp [Complex.conj_ofReal]
  have hproj : tensorNormSq (tuckerContract U G) = tensorNormSq G :=
    tensorNormSq_tuckerContract_eq_of_mem_semiUnitarySet hU G
  rw [tensorNormSq_sub, hinner, hproj]
  ring

/-- For the canonical Stiefel projection $\mathcal{G} = \mathcal{X} \prod_{m=1}^M \times_m U_m^H$,
the relative Tucker residual error satisfies $\epsilon_t^{(T+1)} \le 1$. -/
theorem tuckerResidualError_proj_le_one {M : ℕ} {I R : Fin M → ℕ}
    {U : (m : Fin M) → Matrix (Fin (I m)) (Fin (R m)) ℂ} (hU : IsAllStiefelFactors U)
    (X : Tensor M I) :
    tuckerResidualError X (tuckerContract (fun m ↦ (U m)ᴴ) X) U ≤ 1 := by
  rw [tuckerResidualError_def]
  refine div_le_one_of_le₀ ?_ (tensorNormSq_nonneg X)
  linarith [tensorNormSq_sub_tuckerContract_proj hU X,
    tensorNormSq_nonneg (tuckerContract (fun m ↦ (U m)ᴴ) X)]

/-! ### 2. Automatically Adaptive Weights `(36)`, Remark 3, and Section 5.2 Sensitivity -/

/-- Automatically adaptive weight $\omega_t^{(T+1)}$ (eq. `(36)`) on 0-based time index `t : ℕ`
for sliding window length `tau : ℕ` at step `T : ℕ`.

In 1-based paper indexing, the sliding window is $t_{\mathrm{1}} \in [T_{\mathrm{1}} - \tau + 2,
T_{\mathrm{1}} + 1]$, with newest step $t_{\mathrm{1}} = T_{\mathrm{1}} + 1$ having weight $1$
and historical steps having exponent $t_{\mathrm{1}} - (T_{\mathrm{1}} - \tau + 1)$. Under the
0-based shift $t = t_{\mathrm{1}} - 1$, $T = T_{\mathrm{1}}$, the newest step is `t = T` and each
historical window step `T + 1 - tau ≤ t < T` has exponent `(t + 1) - (T - tau + 1) = t + tau - T`
(which equals `1` at the oldest window step `t = T + 1 - tau` and `tau - 1` at `t = T - 1`). -/
@[expose] def aawWeight (alpha beta : ℝ) (tau T : ℕ) (eps : ℕ → ℝ) (t : ℕ) : ℝ :=
  if t = T then 1
  else if T + 1 - tau ≤ t ∧ t < T then
    (1 - alpha ^ (t + tau - T)) * max beta (1 - eps t)
  else 0

/-- Definitional expansion of `aawWeight`. -/
theorem aawWeight_def (alpha beta : ℝ) (tau T : ℕ) (eps : ℕ → ℝ) (t : ℕ) :
    aawWeight alpha beta tau T eps t =
      if t = T then 1
      else if T + 1 - tau ≤ t ∧ t < T then
        (1 - alpha ^ (t + tau - T)) * max beta (1 - eps t)
      else 0 := rfl

@[simp]
theorem aawWeight_newest_eq_one (alpha beta : ℝ) (tau T : ℕ) (eps : ℕ → ℝ) :
    aawWeight alpha beta tau T eps T = 1 := by
  simp [aawWeight_def]

theorem aawWeight_of_mem_window (alpha beta : ℝ) (tau T : ℕ) (eps : ℕ → ℝ)
    {t : ℕ} (hlo : T + 1 - tau ≤ t) (hhi : t < T) :
    aawWeight alpha beta tau T eps t =
      (1 - alpha ^ (t + tau - T)) * max beta (1 - eps t) := by
  have hne : t ≠ T := Nat.ne_of_lt hhi
  simp [aawWeight_def, hne, hlo, hhi]

theorem aawWeight_of_not_mem_window (alpha beta : ℝ) (tau T : ℕ) (eps : ℕ → ℝ)
    {t : ℕ} (hne : t ≠ T) (ht : t < T + 1 - tau ∨ T < t) :
    aawWeight alpha beta tau T eps t = 0 := by
  rw [aawWeight_def]
  split_ifs with h1 h2
  · exact False.elim (hne h1)
  · omega
  · rfl

theorem aawWeight_nonneg {alpha beta : ℝ} (halpha0 : 0 ≤ alpha) (halpha1 : alpha ≤ 1)
    (hbeta : 0 ≤ beta) (tau T : ℕ) (eps : ℕ → ℝ) (t : ℕ) :
    0 ≤ aawWeight alpha beta tau T eps t := by
  rw [aawWeight_def]
  split_ifs with h1 h2
  · exact zero_le_one
  · refine mul_nonneg ?_ (le_trans hbeta (le_max_left _ _))
    have hpow : alpha ^ (t + tau - T) ≤ 1 := pow_le_one₀ halpha0 halpha1
    linarith
  · exact le_rfl

/-- Remark 3 and eq. `(36)` weight bounds: for $\alpha \in (0, 1)$,
$\beta \in (0, 1]$, and nonnegative residual error $\epsilon_t \ge 0$, every historical datum in
the sliding window satisfies $0 < (1 - \alpha)\beta \le \omega_t^{(T+1)} \le 1$, preventing even
heavily noisy observations ($\epsilon_t \ge 1$) from being entirely discarded. -/
theorem aawWeight_pos_and_le_one {alpha beta : ℝ}
    (halpha0 : 0 < alpha) (halpha1 : alpha < 1)
    (hbeta0 : 0 < beta) (hbeta1 : beta ≤ 1)
    {tau T t : ℕ} (hlo : T + 1 - tau ≤ t) (hhi : t < T)
    {eps : ℕ → ℝ} (heps : 0 ≤ eps t) :
    0 < (1 - alpha) * beta ∧
      (1 - alpha) * beta ≤ aawWeight alpha beta tau T eps t ∧
      aawWeight alpha beta tau T eps t ≤ 1 := by
  rw [aawWeight_of_mem_window alpha beta tau T eps hlo hhi]
  have hexp : 1 ≤ t + tau - T := by omega
  have hpow_le : alpha ^ (t + tau - T) ≤ alpha :=
    pow_le_of_le_one (le_of_lt halpha0) (le_of_lt halpha1) (Nat.ne_of_gt hexp)
  have hpow_nonneg : 0 ≤ alpha ^ (t + tau - T) := pow_nonneg (le_of_lt halpha0) _
  have hdamp_lo : 1 - alpha ≤ 1 - alpha ^ (t + tau - T) := by linarith
  have hdamp_hi : 1 - alpha ^ (t + tau - T) ≤ 1 := by linarith
  have hres_lo : beta ≤ max beta (1 - eps t) := le_max_left _ _
  have hres_hi : max beta (1 - eps t) ≤ 1 := max_le hbeta1 (by linarith)
  refine ⟨mul_pos (by linarith) hbeta0, ?_, ?_⟩
  · exact mul_le_mul hdamp_lo hres_lo (le_of_lt hbeta0) (by linarith)
  · nlinarith [le_trans (le_of_lt hbeta0) hres_lo]

/-- Specialization of `aawWeight_pos_and_le_one` when $\epsilon_t$ is the Tucker residual error
`tuckerResidualError (X t) (G t) U`, whose nonnegativity holds unconditionally. -/
theorem aawWeight_tuckerResidual_pos_and_le_one {alpha beta : ℝ}
    (halpha0 : 0 < alpha) (halpha1 : alpha < 1)
    (hbeta0 : 0 < beta) (hbeta1 : beta ≤ 1)
    {tau T t : ℕ} (hlo : T + 1 - tau ≤ t) (hhi : t < T)
    {M : ℕ} {I R : Fin M → ℕ} (X : ℕ → Tensor M I) (G : ℕ → Tensor M R)
    (U : (m : Fin M) → Matrix (Fin (I m)) (Fin (R m)) ℂ) :
    0 < (1 - alpha) * beta ∧
      (1 - alpha) * beta ≤
        aawWeight alpha beta tau T (fun s ↦ tuckerResidualError (X s) (G s) U) t ∧
      aawWeight alpha beta tau T (fun s ↦ tuckerResidualError (X s) (G s) U) t ≤ 1 :=
  aawWeight_pos_and_le_one halpha0 halpha1 hbeta0 hbeta1 hlo hhi
    (tuckerResidualError_nonneg (X t) (G t) U)

/-- For $\alpha \in (0, 1)$, the temporal damping factor $k \mapsto 1 - \alpha^k$ is strictly
increasing in $k \in \mathbb{N}$. -/
theorem aawDamping_strictMono {alpha : ℝ} (halpha0 : 0 < alpha) (halpha1 : alpha < 1) :
    StrictMono (fun k : ℕ ↦ 1 - alpha ^ k) := by
  intro a b hab
  have hpow : alpha ^ b < alpha ^ a := pow_lt_pow_right_of_lt_one₀ halpha0 halpha1 hab
  linarith

/-- For $\alpha \in (0, 1)$ and a positive residual factor $r > 0$, $k \mapsto (1 - \alpha^k) r$
is strictly increasing in $k \in \mathbb{N}$. -/
theorem aawWeight_damping_strictMono {alpha r : ℝ}
    (halpha0 : 0 < alpha) (halpha1 : alpha < 1) (hr : 0 < r) :
    StrictMono (fun k : ℕ ↦ (1 - alpha ^ k) * r) := by
  intro a b hab
  exact mul_lt_mul_of_pos_right (aawDamping_strictMono halpha0 halpha1 hab) hr

/-- For a constant residual error $\epsilon_0$ with $\max\{\beta, 1 - \epsilon_0\} > 0$ and
$\alpha \in (0, 1)$, newer observations in the sliding window ($t_1 < t_2 < T$) receive strictly
larger adaptive weights than older observations. -/
theorem aawWeight_strictMono_of_const_residual {alpha beta eps₀ : ℝ}
    (halpha0 : 0 < alpha) (halpha1 : alpha < 1) (hres : 0 < max beta (1 - eps₀))
    {tau T t₁ t₂ : ℕ} (hlo : T + 1 - tau ≤ t₁) (ht : t₁ < t₂) (hhi : t₂ < T) :
    aawWeight alpha beta tau T (fun _ ↦ eps₀) t₁ <
      aawWeight alpha beta tau T (fun _ ↦ eps₀) t₂ := by
  have hlo₂ : T + 1 - tau ≤ t₂ := le_trans hlo (Nat.le_of_lt ht)
  rw [aawWeight_of_mem_window alpha beta tau T _ hlo (lt_trans ht hhi),
    aawWeight_of_mem_window alpha beta tau T _ hlo₂ hhi]
  have hexp : t₁ + tau - T < t₂ + tau - T := by omega
  exact aawWeight_damping_strictMono halpha0 halpha1 hres hexp

/-- Section 5.2 (line 735): setting $\alpha = 1$ collapses the adaptive weight $\omega_t^{(T+1)}$
to $0$ at every historical step $t < T$, discarding all past observations in the data-fidelity
regularization term. -/
@[simp]
theorem aawWeight_collapse_at_alpha_one (beta : ℝ) (tau T : ℕ) (eps : ℕ → ℝ)
    {t : ℕ} (ht : t < T) :
    aawWeight 1 beta tau T eps t = 0 := by
  by_cases hlo : T + 1 - tau ≤ t
  · rw [aawWeight_of_mem_window 1 beta tau T eps hlo ht]
    simp
  · exact aawWeight_of_not_mem_window 1 beta tau T eps (Nat.ne_of_lt ht)
      (Or.inl (Nat.lt_of_not_ge hlo))

/-! ### 3. AAW Sliding-Window Objective `(35)` -/

/-- Sliding-window regularized objective $F_{T+1}^{(\mathrm{AAW})}(\mathscr{G}_{[T+1]},
\bm{\alpha}, \mathscr{U})$ (eq. `(35)`) over the window of length `tau`
ending at the newest 0-based observation `T`:
$$F_{T+1}^{(\mathrm{AAW})} =
\sum_{t = \max\{p, T+1-\tau\}}^{T} \|\mathcal{G}_t - f_{\bm{\alpha}}(\mathcal{G}_{[t-1]})\|_F^2
+ \sum_{t = T+1-\tau}^{T} \varphi \omega_t
\|\mathcal{G}_t - \mathcal{X}_t \prod_{m=1}^M \times_m U_m^H\|_F^2.$$ -/
@[expose] def aawObjective {T p M : ℕ} {I R : Fin M → ℕ} (phi : ℝ) (tau : ℕ)
    (omega : ℕ → ℝ) (X : TensorSeries (T + 1) M I) (G : TensorSeries (T + 1) M R)
    (alpha : Fin p → ℂ) (U : (m : Fin M) → Matrix (Fin (I m)) (Fin (R m)) ℂ) : ℝ :=
  (Finset.sum (Finset.Ico (max p (T + 1 - tau)) (T + 1)).attach fun t ↦
    tensorNormSq (G ⟨t.1, (Finset.mem_Ico.mp t.2).2⟩ -
      arPredict alpha (extendSeries G) t.1)) +
  Finset.sum (Finset.Ico (T + 1 - tau) (T + 1)).attach fun t ↦
    phi * omega t.1 *
      tensorNormSq (G ⟨t.1, (Finset.mem_Ico.mp t.2).2⟩ -
        tuckerContract (fun m ↦ (U m)ᴴ) (X ⟨t.1, (Finset.mem_Ico.mp t.2).2⟩))

/-- Definitional expansion of `aawObjective`. -/
theorem aawObjective_def {T p M : ℕ} {I R : Fin M → ℕ} (phi : ℝ) (tau : ℕ)
    (omega : ℕ → ℝ) (X : TensorSeries (T + 1) M I) (G : TensorSeries (T + 1) M R)
    (alpha : Fin p → ℂ) (U : (m : Fin M) → Matrix (Fin (I m)) (Fin (R m)) ℂ) :
    aawObjective phi tau omega X G alpha U =
      (Finset.sum (Finset.Ico (max p (T + 1 - tau)) (T + 1)).attach fun t ↦
        tensorNormSq (G ⟨t.1, (Finset.mem_Ico.mp t.2).2⟩ -
          arPredict alpha (extendSeries G) t.1)) +
      Finset.sum (Finset.Ico (T + 1 - tau) (T + 1)).attach fun t ↦
        phi * omega t.1 *
          tensorNormSq (G ⟨t.1, (Finset.mem_Ico.mp t.2).2⟩ -
            tuckerContract (fun m ↦ (U m)ᴴ) (X ⟨t.1, (Finset.mem_Ico.mp t.2).2⟩)) := rfl

theorem aawObjective_nonneg {T p M : ℕ} {I R : Fin M → ℕ} {phi : ℝ} (hphi : 0 ≤ phi)
    (tau : ℕ) {omega : ℕ → ℝ} (homega : ∀ t, 0 ≤ omega t)
    (X : TensorSeries (T + 1) M I) (G : TensorSeries (T + 1) M R)
    (alpha : Fin p → ℂ) (U : (m : Fin M) → Matrix (Fin (I m)) (Fin (R m)) ℂ) :
    0 ≤ aawObjective phi tau omega X G alpha U := by
  rw [aawObjective_def]
  refine add_nonneg (Finset.sum_nonneg fun _ _ ↦ tensorNormSq_nonneg _) ?_
  refine Finset.sum_nonneg fun t _ ↦ ?_
  exact mul_nonneg (mul_nonneg hphi (homega t.1)) (tensorNormSq_nonneg _)

/-- When the sliding window starts at or after step `p` (`p ≤ T + 1 - tau`), `aawObjective`
combines into a single window sum matching eq. `(35)`. -/
theorem aawObjective_eq_window_sum_of_le {T p M : ℕ} {I R : Fin M → ℕ} (phi : ℝ)
    {tau : ℕ} (hwin : p ≤ T + 1 - tau)
    (omega : ℕ → ℝ) (X : TensorSeries (T + 1) M I) (G : TensorSeries (T + 1) M R)
    (alpha : Fin p → ℂ) (U : (m : Fin M) → Matrix (Fin (I m)) (Fin (R m)) ℂ) :
    aawObjective phi tau omega X G alpha U =
      Finset.sum (Finset.Ico (T + 1 - tau) (T + 1)).attach fun t ↦
        tensorNormSq (G ⟨t.1, (Finset.mem_Ico.mp t.2).2⟩ -
          arPredict alpha (extendSeries G) t.1) +
        phi * omega t.1 *
          tensorNormSq (G ⟨t.1, (Finset.mem_Ico.mp t.2).2⟩ -
            tuckerContract (fun m ↦ (U m)ᴴ) (X ⟨t.1, (Finset.mem_Ico.mp t.2).2⟩)) := by
  rw [aawObjective_def, max_eq_right hwin, ← Finset.sum_add_distrib]

/-- With full window $\tau = T + 1$ and unit weights $\omega_t \equiv 1$, `aawObjective`
coincides identically with the unweighted Stage II objective `stageTwoObj` (eq. `(21)`). -/
theorem aawObjective_eq_stageTwoObj_of_full_window_unit_weights {T p M : ℕ} {I R : Fin M → ℕ}
    (phi : ℝ) (X : TensorSeries (T + 1) M I) (G : TensorSeries (T + 1) M R)
    (alpha : Fin p → ℂ) (U : (m : Fin M) → Matrix (Fin (I m)) (Fin (R m)) ℂ) :
    aawObjective phi (T + 1) (fun _ ↦ 1) X G alpha U =
      stageTwoObj phi X G alpha U := by
  rw [aawObjective_def, stageTwoObj_def, stageOneObj_def]
  have hsub : T + 1 - (T + 1) = 0 := by omega
  rw [hsub, Nat.max_zero]
  simp only [mul_one]
  congr 1
  rw [← Finset.mul_sum]
  congr 1
  symm
  refine Finset.sum_bij
    (fun (t : Fin (T + 1)) _ ↦ ⟨t.1, Finset.mem_Ico.mpr ⟨Nat.zero_le _, t.2⟩⟩)
    (fun _ _ ↦ Finset.mem_attach _ _)
    (fun _ _ _ _ h ↦ Fin.ext (congrArg Subtype.val h))
    (fun b _ ↦ ⟨⟨b.1, (Finset.mem_Ico.mp b.2).2⟩, Finset.mem_univ _, Subtype.ext rfl⟩)
    (fun _ _ ↦ rfl)

/-- Section 5.2 (line 735): when $\alpha = 1$ and $\tau \ge 1$, the data-fidelity penalty in
`aawObjective` reduces solely to the newest step $t = T$. -/
theorem aawObjective_dataTerm_collapse_at_alpha_one {T M : ℕ} {I R : Fin M → ℕ}
    (phi beta : ℝ) {tau : ℕ} (htau : 1 ≤ tau) (eps : ℕ → ℝ)
    (X : TensorSeries (T + 1) M I) (G : TensorSeries (T + 1) M R)
    (U : (m : Fin M) → Matrix (Fin (I m)) (Fin (R m)) ℂ) :
    (Finset.sum (Finset.Ico (T + 1 - tau) (T + 1)).attach fun t ↦
      phi * aawWeight 1 beta tau T eps t.1 *
        tensorNormSq (G ⟨t.1, (Finset.mem_Ico.mp t.2).2⟩ -
          tuckerContract (fun m ↦ (U m)ᴴ) (X ⟨t.1, (Finset.mem_Ico.mp t.2).2⟩))) =
      phi * tensorNormSq (G ⟨T, Nat.lt_succ_self T⟩ -
        tuckerContract (fun m ↦ (U m)ᴴ) (X ⟨T, Nat.lt_succ_self T⟩)) := by
  have hmemT : T ∈ Finset.Ico (T + 1 - tau) (T + 1) :=
    Finset.mem_Ico.mpr ⟨by omega, Nat.lt_succ_self T⟩
  rw [Finset.sum_eq_single ⟨T, hmemT⟩]
  · simp
  · intro t _ hne
    have hlt : t.1 < T := by
      have hle : t.1 ≤ T := Nat.lt_succ_iff.mp (Finset.mem_Ico.mp t.2).2
      exact lt_of_le_of_ne hle (fun h ↦ hne (Subtype.ext h))
    simp [hlt]
  · intro hnot
    exact False.elim (hnot (Finset.mem_attach _ ⟨T, hmemT⟩))

/-! ### 4. Modified AAW Online Update Operators (Section 4) -/

/-- AAW new core tensor initialization $\mathcal{G}_{T+1}^{(T)}$ (Section 4, line 618):
$$\mathcal{G}_{T+1}^{(T)} = \frac{1}{1 + \varphi \omega_{T+1}^{(T+1)}}
\left( f_{\bm{\alpha}^{(T)}}(\mathscr{G}_{[T]}^{(T)}) +
\varphi \omega_{T+1}^{(T+1)} \mathcal{X}_{T+1} \prod_{m=1}^M \times_m (U_m^{(T)})^H \right).$$ -/
@[expose] noncomputable def aawNewCoreInit {p M : ℕ} {I R : Fin M → ℕ}
    (phi omega : ℝ) (alpha : Fin p → ℂ)
    (U : (m : Fin M) → Matrix (Fin (I m)) (Fin (R m)) ℂ)
    (G_hist : ℕ → Tensor M R) (X_new : Tensor M I) (T : ℕ) : Tensor M R :=
  ((1 + phi * omega)⁻¹ : ℝ) •
    (arPredict alpha G_hist T +
      (phi * omega : ℝ) • tuckerContract (fun m ↦ (U m)ᴴ) X_new)

/-- Definitional expansion of `aawNewCoreInit`. -/
theorem aawNewCoreInit_def {p M : ℕ} {I R : Fin M → ℕ}
    (phi omega : ℝ) (alpha : Fin p → ℂ)
    (U : (m : Fin M) → Matrix (Fin (I m)) (Fin (R m)) ℂ)
    (G_hist : ℕ → Tensor M R) (X_new : Tensor M I) (T : ℕ) :
    aawNewCoreInit phi omega alpha U G_hist X_new T =
      ((1 + phi * omega)⁻¹ : ℝ) •
        (arPredict alpha G_hist T +
          (phi * omega : ℝ) • tuckerContract (fun m ↦ (U m)ᴴ) X_new) := rfl

/-- New-step quadratic objective minimized by `aawNewCoreInit` (Section 4):
$$\|\mathcal{G}_{T+1} - f_{\bm{\alpha}^{(T)}}(\mathscr{G}_{[T]}^{(T)})\|_F^2 +
\varphi \omega_{T+1}^{(T+1)}
\|\mathcal{G}_{T+1} - \mathcal{X}_{T+1} \prod_{m=1}^M \times_m (U_m^{(T)})^H\|_F^2.$$ -/
@[expose] noncomputable def aawNewCoreObj {p M : ℕ} {I R : Fin M → ℕ}
    (phi omega : ℝ) (alpha : Fin p → ℂ)
    (U : (m : Fin M) → Matrix (Fin (I m)) (Fin (R m)) ℂ)
    (G_hist : ℕ → Tensor M R) (X_new : Tensor M I) (T : ℕ)
    (G : Tensor M R) : ℝ :=
  tensorNormSq (G - arPredict alpha G_hist T) +
    phi * omega * tensorNormSq (G - tuckerContract (fun m ↦ (U m)ᴴ) X_new)

/-- Definitional expansion of `aawNewCoreObj`. -/
theorem aawNewCoreObj_def {p M : ℕ} {I R : Fin M → ℕ}
    (phi omega : ℝ) (alpha : Fin p → ℂ)
    (U : (m : Fin M) → Matrix (Fin (I m)) (Fin (R m)) ℂ)
    (G_hist : ℕ → Tensor M R) (X_new : Tensor M I) (T : ℕ)
    (G : Tensor M R) :
    aawNewCoreObj phi omega alpha U G_hist X_new T G =
      tensorNormSq (G - arPredict alpha G_hist T) +
        phi * omega * tensorNormSq (G - tuckerContract (fun m ↦ (U m)ᴴ) X_new) := rfl

private theorem weighted_two_term_quad_eq {M : ℕ} {R : Fin M → ℕ}
    {w : ℝ} (hw : w ≠ -1) (A B G : Tensor M R) :
    let G_star : Tensor M R := ((1 + w)⁻¹ : ℝ) • (A + w • B)
    tensorNormSq (G - A) + w * tensorNormSq (G - B) =
      tensorNormSq (G_star - A) + w * tensorNormSq (G_star - B) +
        (1 + w) * tensorNormSq (G - G_star) := by
  intro G_star
  have h1w : (1 + w : ℝ) ≠ 0 := by
    intro h
    apply hw
    linarith
  have hstat : (G_star - A) + w • (G_star - B) = 0 := by
    ext idx
    simp only [G_star, Pi.add_apply, Pi.sub_apply, Pi.smul_apply, Pi.zero_apply,
      Complex.real_smul, Complex.ofReal_inv, Complex.ofReal_add, Complex.ofReal_one]
    have h1wC : (1 + (w : ℂ)) ≠ 0 := by exact_mod_cast h1w
    field_simp [h1wC]
    ring
  have hnorm_split : ∀ Y : Tensor M R, tensorNormSq (G - Y) =
      tensorNormSq (G - G_star) +
        2 * RCLike.re (tensorInner (G - G_star) (G_star - Y)) +
        tensorNormSq (G_star - Y) := by
    intro Y
    have hsplit : G - Y = (G - G_star) - (-(G_star - Y)) := by abel
    rw [hsplit, tensorNormSq_sub]
    have hneg : RCLike.re (tensorInner (G - G_star) (-(G_star - Y))) =
        -RCLike.re (tensorInner (G - G_star) (G_star - Y)) := by
      have h1 : tensorInner (G - G_star) (-(G_star - Y)) =
          -tensorInner (G - G_star) (G_star - Y) := by
        simpa [neg_one_smul] using tensorInner_smul_right (-1 : ℂ) (G - G_star) (G_star - Y)
      rw [h1, map_neg]
    have hnegSq : tensorNormSq (-(G_star - Y)) = tensorNormSq (G_star - Y) := by
      simp only [tensorNormSq_def, Pi.neg_apply, Complex.normSq_neg]
    rw [hneg, hnegSq]
    ring
  have hcross :
      RCLike.re (tensorInner (G - G_star) (G_star - A)) +
        w * RCLike.re (tensorInner (G - G_star) (G_star - B)) = 0 := by
    have hlin : tensorInner (G - G_star) ((G_star - A) + w • (G_star - B)) =
        tensorInner (G - G_star) (G_star - A) +
          (w : ℂ) * tensorInner (G - G_star) (G_star - B) := by
      rw [tensorInner_add_right]
      congr 1
      have hsmul : w • (G_star - B) = (w : ℂ) • (G_star - B) := by
        ext idx; simp [Complex.real_smul]
      rw [hsmul, tensorInner_smul_right]
    have hzero : RCLike.re (tensorInner (G - G_star) ((G_star - A) + w • (G_star - B))) = 0 := by
      rw [hstat]
      simp [tensorInner_def]
    rw [hlin, map_add] at hzero
    have hre : RCLike.re ((w : ℂ) * tensorInner (G - G_star) (G_star - B)) =
        w * RCLike.re (tensorInner (G - G_star) (G_star - B)) := by
      simp
    linarith
  rw [hnorm_split A, hnorm_split B]
  linarith

/-- Exact quadratic completion for `aawNewCoreObj` around `aawNewCoreInit`. -/
theorem aawNewCoreObj_eq_add_sq {p M : ℕ} {I R : Fin M → ℕ}
    {phi omega : ℝ} (hw : 0 ≤ phi * omega) (alpha : Fin p → ℂ)
    (U : (m : Fin M) → Matrix (Fin (I m)) (Fin (R m)) ℂ)
    (G_hist : ℕ → Tensor M R) (X_new : Tensor M I) (T : ℕ)
    (G : Tensor M R) :
    aawNewCoreObj phi omega alpha U G_hist X_new T G =
      aawNewCoreObj phi omega alpha U G_hist X_new T
          (aawNewCoreInit phi omega alpha U G_hist X_new T) +
        (1 + phi * omega) *
          tensorNormSq (G - aawNewCoreInit phi omega alpha U G_hist X_new T) := by
  have hne : phi * omega ≠ -1 := by linarith
  simpa only [aawNewCoreObj_def, aawNewCoreInit_def] using
    weighted_two_term_quad_eq hne (arPredict alpha G_hist T)
      (tuckerContract (fun m ↦ (U m)ᴴ) X_new) G

/-- Global optimality of `aawNewCoreInit` (Section 4): for `0 ≤ phi * omega`, `aawNewCoreInit`
minimizes `aawNewCoreObj` over all core tensors `G : Tensor M R`. -/
theorem aawNewCoreInit_isGlobalMin {p M : ℕ} {I R : Fin M → ℕ}
    {phi omega : ℝ} (hw : 0 ≤ phi * omega) (alpha : Fin p → ℂ)
    (U : (m : Fin M) → Matrix (Fin (I m)) (Fin (R m)) ℂ)
    (G_hist : ℕ → Tensor M R) (X_new : Tensor M I) (T : ℕ)
    (G : Tensor M R) :
    aawNewCoreObj phi omega alpha U G_hist X_new T
        (aawNewCoreInit phi omega alpha U G_hist X_new T) ≤
      aawNewCoreObj phi omega alpha U G_hist X_new T G := by
  rw [aawNewCoreObj_eq_add_sq hw alpha U G_hist X_new T G]
  have hnonneg :
      0 ≤ (1 + phi * omega) *
        tensorNormSq (G - aawNewCoreInit phi omega alpha U G_hist X_new T) :=
    mul_nonneg (by linarith) (tensorNormSq_nonneg _)
  linarith

/-- Gauss–Seidel factor family during the $(k+1)$-th mode-$m$ Stiefel update: already-updated
factors $U_{i,k+1}$ for $i < m$ and previous-iterate factors $U_{j,k}$ for $j \ge m$. -/
@[expose] def aawMixedStepFactors {M : ℕ} {I R : Fin M → ℕ}
    (U_curr U_next : (j : Fin M) → Matrix (Fin (I j)) (Fin (R j)) ℂ)
    (m : Fin M) (j : Fin M) : Matrix (Fin (I j)) (Fin (R j)) ℂ :=
  if j < m then U_next j else U_curr j

/-- Definitional expansion of `aawMixedStepFactors`. -/
theorem aawMixedStepFactors_def {M : ℕ} {I R : Fin M → ℕ}
    (U_curr U_next : (j : Fin M) → Matrix (Fin (I j)) (Fin (R j)) ℂ)
    (m j : Fin M) :
    aawMixedStepFactors U_curr U_next m j = if j < m then U_next j else U_curr j := rfl

/-- Weighted orthogonal Procrustes target matrix in the AAW $U_m$-subproblem (Section 4,
line 626):
$$\sum_{t = T - \tau + 2}^{T + 1} \omega_t^{(T+1)}
\left(\mathcal{X}_t \prod_{i < m} \times_i (U_{i,k+1}^{(T+1)})^H
\prod_{j > m} \times_j (U_{j,k}^{(T+1)})^H\right)_{(m)}
\left(\mathcal{G}_{t,k}^{(T+1)}\right)_{(m)}^H + \frac{\lambda}{2\varphi} U_{m,k}^{(T+1)}.$$ -/
@[expose] noncomputable def aawProcrustesTarget {M : ℕ} {I R : Fin M → ℕ}
    (phi lambda_reg : ℝ) (tau T : ℕ) (omega : ℕ → ℝ)
    (X : ℕ → Tensor M I) (G_curr : ℕ → Tensor M R)
    (U_curr U_next : (j : Fin M) → Matrix (Fin (I j)) (Fin (R j)) ℂ)
    (m : Fin M) : Matrix (Fin (I m)) (Fin (R m)) ℂ :=
  (Finset.sum (Finset.Ico (T + 1 - tau) (T + 1)).attach fun t ↦
    let H_t := tuckerContract (I := Function.update R m (I m))
      (leaveOneOutConjFactors (aawMixedStepFactors U_curr U_next m) m) (X t.1)
    let H_unfold : Matrix (Fin (I m)) ((j : {j : Fin M // j ≠ m}) → Fin (R j)) ℂ :=
      (modeUnfold m H_t).submatrix
        (Fin.cast (Function.update_self m (I m) R).symm)
        (fun rest j ↦ Fin.cast (Function.update_of_ne j.2 (I m) R).symm (rest j))
    (omega t.1 : ℂ) • (H_unfold * (modeUnfold m (G_curr t.1))ᴴ)) +
    ((lambda_reg / (2 * phi) : ℝ) : ℂ) • U_curr m

/-- Definitional expansion of `aawProcrustesTarget`. -/
theorem aawProcrustesTarget_def {M : ℕ} {I R : Fin M → ℕ}
    (phi lambda_reg : ℝ) (tau T : ℕ) (omega : ℕ → ℝ)
    (X : ℕ → Tensor M I) (G_curr : ℕ → Tensor M R)
    (U_curr U_next : (j : Fin M) → Matrix (Fin (I j)) (Fin (R j)) ℂ)
    (m : Fin M) :
    aawProcrustesTarget phi lambda_reg tau T omega X G_curr U_curr U_next m =
      (Finset.sum (Finset.Ico (T + 1 - tau) (T + 1)).attach fun t ↦
        let H_t := tuckerContract (I := Function.update R m (I m))
          (leaveOneOutConjFactors (aawMixedStepFactors U_curr U_next m) m) (X t.1)
        let H_unfold : Matrix (Fin (I m)) ((j : {j : Fin M // j ≠ m}) → Fin (R j)) ℂ :=
          (modeUnfold m H_t).submatrix
            (Fin.cast (Function.update_self m (I m) R).symm)
            (fun rest j ↦ Fin.cast (Function.update_of_ne j.2 (I m) R).symm (rest j))
        (omega t.1 : ℂ) • (H_unfold * (modeUnfold m (G_curr t.1))ᴴ)) +
        ((lambda_reg / (2 * phi) : ℝ) : ℂ) • U_curr m := rfl

/-- Single-step AAW core tensor update at time `t` (Section 4, line 632):
$$\mathcal{G}_{t,k+1}^{(T+1)} =
\frac{1}{1 + \varphi \omega_t^{(T+1)} + \frac{\lambda}{2}}
\left[ f_{\bm{\alpha}_{k+1}^{(T+1)}}(\mathscr{G}_{[t-1],k+1}^{(T+1)}) +
\varphi \omega_t^{(T+1)} \mathcal{X}_t \prod_{m=1}^M \times_m (U_{m,k+1}^{(T+1)})^H +
\frac{\lambda}{2} \mathcal{G}_{t,k}^{(T+1)} \right].$$ -/
@[expose] noncomputable def aawCoreTensorStep {p M : ℕ} {I R : Fin M → ℕ}
    (phi lambda_reg omega_t : ℝ) (alpha_next : Fin p → ℂ)
    (U_next : (m : Fin M) → Matrix (Fin (I m)) (Fin (R m)) ℂ)
    (G_prefix : ℕ → Tensor M R) (G_prev_t : Tensor M R)
    (X_t : Tensor M I) (t : ℕ) : Tensor M R :=
  ((1 + phi * omega_t + lambda_reg / 2)⁻¹ : ℝ) •
    (arPredict alpha_next G_prefix t +
      (phi * omega_t : ℝ) • tuckerContract (fun m ↦ (U_next m)ᴴ) X_t +
      (lambda_reg / 2 : ℝ) • G_prev_t)

/-- Definitional expansion of `aawCoreTensorStep`. -/
theorem aawCoreTensorStep_def {p M : ℕ} {I R : Fin M → ℕ}
    (phi lambda_reg omega_t : ℝ) (alpha_next : Fin p → ℂ)
    (U_next : (m : Fin M) → Matrix (Fin (I m)) (Fin (R m)) ℂ)
    (G_prefix : ℕ → Tensor M R) (G_prev_t : Tensor M R)
    (X_t : Tensor M I) (t : ℕ) :
    aawCoreTensorStep phi lambda_reg omega_t alpha_next U_next G_prefix G_prev_t X_t t =
      ((1 + phi * omega_t + lambda_reg / 2)⁻¹ : ℝ) •
        (arPredict alpha_next G_prefix t +
          (phi * omega_t : ℝ) • tuckerContract (fun m ↦ (U_next m)ᴴ) X_t +
          (lambda_reg / 2 : ℝ) • G_prev_t) := rfl

/-- Proximal quadratic objective at time step `t` minimized by `aawCoreTensorStep` (Section 4). -/
@[expose] noncomputable def aawCoreSubproblemObj {p M : ℕ} {I R : Fin M → ℕ}
    (phi lambda_reg omega_t : ℝ) (alpha_next : Fin p → ℂ)
    (U_next : (m : Fin M) → Matrix (Fin (I m)) (Fin (R m)) ℂ)
    (G_prefix : ℕ → Tensor M R) (G_prev_t : Tensor M R)
    (X_t : Tensor M I) (t : ℕ) (G : Tensor M R) : ℝ :=
  tensorNormSq (G - arPredict alpha_next G_prefix t) +
    phi * omega_t * tensorNormSq (G - tuckerContract (fun m ↦ (U_next m)ᴴ) X_t) +
    (lambda_reg / 2) * tensorNormSq (G - G_prev_t)

/-- Definitional expansion of `aawCoreSubproblemObj`. -/
theorem aawCoreSubproblemObj_def {p M : ℕ} {I R : Fin M → ℕ}
    (phi lambda_reg omega_t : ℝ) (alpha_next : Fin p → ℂ)
    (U_next : (m : Fin M) → Matrix (Fin (I m)) (Fin (R m)) ℂ)
    (G_prefix : ℕ → Tensor M R) (G_prev_t : Tensor M R)
    (X_t : Tensor M I) (t : ℕ) (G : Tensor M R) :
    aawCoreSubproblemObj phi lambda_reg omega_t alpha_next U_next G_prefix G_prev_t X_t t G =
      tensorNormSq (G - arPredict alpha_next G_prefix t) +
        phi * omega_t * tensorNormSq (G - tuckerContract (fun m ↦ (U_next m)ᴴ) X_t) +
        (lambda_reg / 2) * tensorNormSq (G - G_prev_t) := rfl

private theorem weighted_three_term_quad_eq {M : ℕ} {R : Fin M → ℕ}
    {w₁ w₂ : ℝ} (hw : 1 + w₁ + w₂ ≠ 0) (A B C G : Tensor M R) :
    let G_star : Tensor M R := ((1 + w₁ + w₂)⁻¹ : ℝ) • (A + w₁ • B + w₂ • C)
    tensorNormSq (G - A) + w₁ * tensorNormSq (G - B) + w₂ * tensorNormSq (G - C) =
      tensorNormSq (G_star - A) + w₁ * tensorNormSq (G_star - B) +
        w₂ * tensorNormSq (G_star - C) + (1 + w₁ + w₂) * tensorNormSq (G - G_star) := by
  intro G_star
  have hstat : (G_star - A) + w₁ • (G_star - B) + w₂ • (G_star - C) = 0 := by
    ext idx
    simp only [G_star, Pi.add_apply, Pi.sub_apply, Pi.smul_apply, Pi.zero_apply,
      Complex.real_smul, Complex.ofReal_inv, Complex.ofReal_add, Complex.ofReal_one]
    have hwC : (1 + (w₁ : ℂ) + (w₂ : ℂ)) ≠ 0 := by exact_mod_cast hw
    field_simp [hwC]
    ring
  have hnorm_split : ∀ Y : Tensor M R, tensorNormSq (G - Y) =
      tensorNormSq (G - G_star) +
        2 * RCLike.re (tensorInner (G - G_star) (G_star - Y)) +
        tensorNormSq (G_star - Y) := by
    intro Y
    have hsplit : G - Y = (G - G_star) - (-(G_star - Y)) := by abel
    rw [hsplit, tensorNormSq_sub]
    have hneg : RCLike.re (tensorInner (G - G_star) (-(G_star - Y))) =
        -RCLike.re (tensorInner (G - G_star) (G_star - Y)) := by
      have h1 : tensorInner (G - G_star) (-(G_star - Y)) =
          -tensorInner (G - G_star) (G_star - Y) := by
        simpa [neg_one_smul] using tensorInner_smul_right (-1 : ℂ) (G - G_star) (G_star - Y)
      rw [h1, map_neg]
    have hnegSq : tensorNormSq (-(G_star - Y)) = tensorNormSq (G_star - Y) := by
      simp only [tensorNormSq_def, Pi.neg_apply, Complex.normSq_neg]
    rw [hneg, hnegSq]
    ring
  have hcross :
      RCLike.re (tensorInner (G - G_star) (G_star - A)) +
        w₁ * RCLike.re (tensorInner (G - G_star) (G_star - B)) +
        w₂ * RCLike.re (tensorInner (G - G_star) (G_star - C)) = 0 := by
    have hlin :
        tensorInner (G - G_star) ((G_star - A) + w₁ • (G_star - B) + w₂ • (G_star - C)) =
          tensorInner (G - G_star) (G_star - A) +
            (w₁ : ℂ) * tensorInner (G - G_star) (G_star - B) +
            (w₂ : ℂ) * tensorInner (G - G_star) (G_star - C) := by
      rw [tensorInner_add_right, tensorInner_add_right]
      congr 1
      · congr 1
        have h1 : w₁ • (G_star - B) = (w₁ : ℂ) • (G_star - B) := by
          ext idx; simp [Complex.real_smul]
        rw [h1, tensorInner_smul_right]
      · have h2 : w₂ • (G_star - C) = (w₂ : ℂ) • (G_star - C) := by
          ext idx; simp [Complex.real_smul]
        rw [h2, tensorInner_smul_right]
    have hzero :
        RCLike.re (tensorInner (G - G_star)
          ((G_star - A) + w₁ • (G_star - B) + w₂ • (G_star - C))) = 0 := by
      rw [hstat]
      simp [tensorInner_def]
    rw [hlin, map_add, map_add] at hzero
    have hre1 : RCLike.re ((w₁ : ℂ) * tensorInner (G - G_star) (G_star - B)) =
        w₁ * RCLike.re (tensorInner (G - G_star) (G_star - B)) := by simp
    have hre2 : RCLike.re ((w₂ : ℂ) * tensorInner (G - G_star) (G_star - C)) =
        w₂ * RCLike.re (tensorInner (G - G_star) (G_star - C)) := by simp
    linarith
  rw [hnorm_split A, hnorm_split B, hnorm_split C]
  linarith

/-- Global optimality of `aawCoreTensorStep` (Section 4): for `0 ≤ phi * omega_t` and
`0 ≤ lambda_reg`, `aawCoreTensorStep` globally minimizes `aawCoreSubproblemObj`. -/
theorem aawCoreTensorStep_isGlobalMin {p M : ℕ} {I R : Fin M → ℕ}
    {phi lambda_reg omega_t : ℝ} (hw : 0 ≤ phi * omega_t) (hlam : 0 ≤ lambda_reg)
    (alpha_next : Fin p → ℂ)
    (U_next : (m : Fin M) → Matrix (Fin (I m)) (Fin (R m)) ℂ)
    (G_prefix : ℕ → Tensor M R) (G_prev_t : Tensor M R)
    (X_t : Tensor M I) (t : ℕ) (G : Tensor M R) :
    aawCoreSubproblemObj phi lambda_reg omega_t alpha_next U_next G_prefix G_prev_t X_t t
        (aawCoreTensorStep phi lambda_reg omega_t alpha_next U_next G_prefix G_prev_t X_t t) ≤
      aawCoreSubproblemObj phi lambda_reg omega_t alpha_next U_next G_prefix G_prev_t X_t t G := by
  have hpos : 1 + phi * omega_t + lambda_reg / 2 ≠ 0 := by linarith
  have heq := weighted_three_term_quad_eq hpos (arPredict alpha_next G_prefix t)
    (tuckerContract (fun m ↦ (U_next m)ᴴ) X_t) G_prev_t G
  simp only [aawCoreSubproblemObj_def, aawCoreTensorStep_def] at heq ⊢
  have hnonneg :
      0 ≤ (1 + phi * omega_t + lambda_reg / 2) *
        tensorNormSq (G -
          aawCoreTensorStep phi lambda_reg omega_t alpha_next U_next G_prefix G_prev_t X_t t) :=
    mul_nonneg (by linarith) (tensorNormSq_nonneg _)
  rw [aawCoreTensorStep_def] at hnonneg
  linarith

/-- Prefix state after sequentially updating indices `< n` in the sliding window. -/
@[expose] noncomputable def aawCoreTensorPrefix {p M : ℕ} {I R : Fin M → ℕ}
    (phi lambda_reg : ℝ) (tau T : ℕ) (omega : ℕ → ℝ)
    (alpha_next : Fin p → ℂ)
    (U_next : (m : Fin M) → Matrix (Fin (I m)) (Fin (R m)) ℂ)
    (G_curr : ℕ → Tensor M R) (X : ℕ → Tensor M I) : ℕ → ℕ → Tensor M R
  | 0 => G_curr
  | n + 1 =>
    let prev := aawCoreTensorPrefix phi lambda_reg tau T omega alpha_next U_next G_curr X n
    Function.update prev n
      (if T + 1 - tau ≤ n ∧ n ≤ T then
        aawCoreTensorStep phi lambda_reg (omega n) alpha_next U_next prev (G_curr n) (X n) n
      else G_curr n)

private theorem aawCoreTensorPrefix_of_lt {p M : ℕ} {I R : Fin M → ℕ}
    (phi lambda_reg : ℝ) (tau T : ℕ) (omega : ℕ → ℝ)
    (alpha_next : Fin p → ℂ)
    (U_next : (m : Fin M) → Matrix (Fin (I m)) (Fin (R m)) ℂ)
    (G_curr : ℕ → Tensor M R) (X : ℕ → Tensor M I)
    {n s : ℕ} (hsn : s < n) :
    aawCoreTensorPrefix phi lambda_reg tau T omega alpha_next U_next G_curr X n s =
      aawCoreTensorPrefix phi lambda_reg tau T omega alpha_next U_next G_curr X (s + 1) s := by
  induction n with
  | zero => exact False.elim (Nat.not_lt_zero s hsn)
  | succ n ih =>
    rcases Nat.lt_succ_iff_lt_or_eq.mp hsn with hlt | rfl
    · have hne : s ≠ n := Nat.ne_of_lt hlt
      simp [aawCoreTensorPrefix, Function.update_of_ne hne, ih hlt]
    · rfl

/-- Full Gauss–Seidel sequential AAW core tensor series update $\mathscr{G}_{[T+1],k+1}^{(T+1)}$
across the sliding window $t \in [T + 1 - \tau, T]$ (Section 4, lines 630–633). -/
@[expose] noncomputable def aawCoreTensorUpdate {p M : ℕ} {I R : Fin M → ℕ}
    (phi lambda_reg : ℝ) (tau T : ℕ) (omega : ℕ → ℝ)
    (alpha_next : Fin p → ℂ)
    (U_next : (m : Fin M) → Matrix (Fin (I m)) (Fin (R m)) ℂ)
    (G_curr : ℕ → Tensor M R) (X : ℕ → Tensor M I) (t : ℕ) : Tensor M R :=
  aawCoreTensorPrefix phi lambda_reg tau T omega alpha_next U_next G_curr X (t + 1) t

/-- Definitional expansion of `aawCoreTensorUpdate`. -/
theorem aawCoreTensorUpdate_def {p M : ℕ} {I R : Fin M → ℕ}
    (phi lambda_reg : ℝ) (tau T : ℕ) (omega : ℕ → ℝ)
    (alpha_next : Fin p → ℂ)
    (U_next : (m : Fin M) → Matrix (Fin (I m)) (Fin (R m)) ℂ)
    (G_curr : ℕ → Tensor M R) (X : ℕ → Tensor M I) (t : ℕ) :
    aawCoreTensorUpdate phi lambda_reg tau T omega alpha_next U_next G_curr X t =
      aawCoreTensorPrefix phi lambda_reg tau T omega alpha_next U_next G_curr X (t + 1) t := rfl

/-- On the sliding window `T + 1 - tau ≤ t ≤ T` with `p ≤ t`, `aawCoreTensorUpdate` satisfies the
exact sequential recurrence (Section 4) reading the already-updated core tensors at indices `s <
t`. -/
theorem aawCoreTensorUpdate_eq_step {p M : ℕ} {I R : Fin M → ℕ}
    (phi lambda_reg : ℝ) (tau T : ℕ) (omega : ℕ → ℝ)
    (alpha_next : Fin p → ℂ)
    (U_next : (m : Fin M) → Matrix (Fin (I m)) (Fin (R m)) ℂ)
    (G_curr : ℕ → Tensor M R) (X : ℕ → Tensor M I)
    {t : ℕ} (hp : p ≤ t) (hlo : T + 1 - tau ≤ t) (hhi : t ≤ T) :
    aawCoreTensorUpdate phi lambda_reg tau T omega alpha_next U_next G_curr X t =
      aawCoreTensorStep phi lambda_reg (omega t) alpha_next U_next
        (aawCoreTensorUpdate phi lambda_reg tau T omega alpha_next U_next G_curr X)
        (G_curr t) (X t) t := by
  have hite :
      (if T + 1 - tau ≤ t ∧ t ≤ T then
        aawCoreTensorStep phi lambda_reg (omega t) alpha_next U_next
          (aawCoreTensorPrefix phi lambda_reg tau T omega alpha_next U_next G_curr X t)
          (G_curr t) (X t) t
      else G_curr t) =
      aawCoreTensorStep phi lambda_reg (omega t) alpha_next U_next
        (aawCoreTensorPrefix phi lambda_reg tau T omega alpha_next U_next G_curr X t)
        (G_curr t) (X t) t :=
    ite_eq_left_iff.mpr fun hnot ↦ False.elim (hnot ⟨hlo, hhi⟩)
  rw [aawCoreTensorUpdate_def, aawCoreTensorPrefix, Function.update_self,
    hite, aawCoreTensorStep_def, aawCoreTensorStep_def]
  congr 1
  refine congrArg (· + _ + _) ?_
  rw [arPredict_def, arPredict_def]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  have hi : i.1 < p := i.2
  have hlt : t - (i.1 + 1) < t := by omega
  rw [aawCoreTensorPrefix_of_lt phi lambda_reg tau T omega alpha_next U_next G_curr X hlt,
    aawCoreTensorUpdate_def]

/-! ### 5. AAW Per-Iteration Complexity Scaling (Section 4) -/

/-- Dominant per-iteration arithmetic operation count of TOPA-AAW with sliding window length
`tau` (Section 4, line 637): $M^2 \tau \bar{I}^M \bar{R} + M \tau \bar{R}^M \bar{I}$. -/
@[expose] def aawTotalComplexity (M tau I_bar R_bar : ℕ) : ℕ :=
  M ^ 2 * tau * I_bar ^ M * R_bar + M * tau * R_bar ^ M * I_bar

/-- Definitional expansion of `aawTotalComplexity`. -/
theorem aawTotalComplexity_def (M tau I_bar R_bar : ℕ) :
    aawTotalComplexity M tau I_bar R_bar =
      M ^ 2 * tau * I_bar ^ M * R_bar + M * tau * R_bar ^ M * I_bar := rfl

/-- Dominant per-iteration arithmetic operation count of TOPA-Stage II at horizon `T`
(Table 1, line 574): $M^2 T \bar{I}^M \bar{R} + M T \bar{R}^M \bar{I}$. -/
@[expose] def topaTotalComplexity (M T I_bar R_bar : ℕ) : ℕ :=
  M ^ 2 * T * I_bar ^ M * R_bar + M * T * R_bar ^ M * I_bar

/-- Definitional expansion of `topaTotalComplexity`. -/
theorem topaTotalComplexity_def (M T I_bar R_bar : ℕ) :
    topaTotalComplexity M T I_bar R_bar =
      M ^ 2 * T * I_bar ^ M * R_bar + M * T * R_bar ^ M * I_bar := rfl

/-- Exact $\tau / T$ complexity scaling ratio between TOPA-AAW and TOPA-Stage II
(Section 4, line 636). -/
theorem aawTotalComplexity_eq_ratio (M tau T I_bar R_bar : ℕ) (hT : T ≠ 0) :
    (aawTotalComplexity M tau I_bar R_bar : ℝ) =
      (tau : ℝ) / (T : ℝ) * (topaTotalComplexity M T I_bar R_bar : ℝ) := by
  have hT' : (T : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hT
  simp only [aawTotalComplexity_def, topaTotalComplexity_def, Nat.cast_add, Nat.cast_mul,
    Nat.cast_pow]
  field_simp

/-- When the sliding window satisfies $\tau \le T$, TOPA-AAW requires no more dominant
per-iteration operations than TOPA-Stage II. -/
theorem aawTotalComplexity_le_topaTotalComplexity {M tau T I_bar R_bar : ℕ} (h : tau ≤ T) :
    aawTotalComplexity M tau I_bar R_bar ≤ topaTotalComplexity M T I_bar R_bar := by
  simp only [aawTotalComplexity_def, topaTotalComplexity_def]
  gcongr

end Papers.arxiv_2403_18320
