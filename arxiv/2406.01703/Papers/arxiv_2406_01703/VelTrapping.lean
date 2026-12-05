module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Conor Carty, Young-Pil Choi, Chiara
   Cicolani, Cristina Pignotti, "Asymptotic synchronization of Kuramoto oscillators with time
   delay and non-universal interaction", arXiv:2406.01703v1, https://arxiv.org/abs/2406.01703.
   Original paper copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Basic.Real.Basic
public import Mathlib.Combinatorics.Digraph.Basic
public import Papers.arxiv_2406_01703.DigraphDepth
public import Papers.arxiv_2406_01703.System

import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.Tactic

/-!
# Second-Order Velocity Equations, Delay-Window Trapping, and Grönwall Estimates

This module establishes the shared velocity-level differential, trigonometric, Grönwall, and
trapping infrastructure for Sections 3 and 4 of Carty, Choi, Cicolani, and Pignotti
(`arXiv:2406.01703v1`).

## Main declarations

* `Papers.«arxiv-2406.01703».kuramotoVelDeriv`, `hasDerivAt_kuramotoVel_of_maxDelay_lt`,
  `abs_kuramotoVelDeriv_le`, `abs_kuramotoVel_sub_le_of_maxDelay_lt`: the differentiated velocity
  ODE for `t > maxDelay τMat` and the `2 * κ * velBound Ω κ` Lipschitz estimate.
* `Papers.«arxiv-2406.01703».xiStar`, `xiStar_pos`, `xiStar_le_cos_delayed_sub`: positive cosine
  lower bound `ξ_* := cos (R_ω * τ + d_∞)`.
* `Papers.«arxiv-2406.01703».exp_gronwall_upper`: finite-interval exponential Grönwall upper bound
  for `HasDerivAt` functions.
* `Papers.«arxiv-2406.01703».tauOut`, `tauMin`, `tauMin_pos_of_isStronglyConnected`,
  `exists_adj_eq_tauOut`: outgoing edge delays `τ_i` and minimum outgoing delay `τ_0`.
* `Papers.«arxiv-2406.01703».windowMaxVel`, `windowMinVel`, `vel_trapping_on_Icc`: unified
  velocity-window extrema and barrier trapping on `[T - rad i, ∞)`.

## Source correspondence

* Section 3, `\eqref{second_order}`: `kuramotoVelDeriv`, `hasDerivAt_kuramotoVel_of_maxDelay_lt`,
  `abs_kuramotoVelDeriv_le`.
* Section 3, Remark 3.1 (`\label{rem1}`): `xiStar`, `xiStar_pos`, `xiStar_le_cos_delayed_sub`.
* Section 3, Lemma 3.1 (`\label{5.1}`), Remark 3.2 (`\label{remark5.1}`), and Section 4, Lemma 4.1
  (`\label{3.1}`): `tauOut`, `tauMin`, `windowMaxVel`, `windowMinVel`, `vel_trapping_on_Icc`.
-/

@[expose] public section

namespace Papers.arxiv_2406_01703

open Filter Finset Metric Real Set
open scoped Topology

/-! ### Second-Order Velocity Equation -/

/-- Differentiated velocity coupling expression
`d/dt ω_i(t) = (κ/(N-1)) ∑_{j≠i} χ_{ij} cos(θ_j(t - τ_{ij}) - θ_i(t))`
`  * (ω_j(t - τ_{ij}) - ω_i(t))`. -/
noncomputable def kuramotoVelDeriv {N : ℕ} (G : Digraph (Fin N)) (κ : ℝ)
    (τMat : Fin N → Fin N → ℝ) (θ : Fin N → ℝ → ℝ) (i : Fin N)
    (t : ℝ) : ℝ :=
  (κ / (N - 1)) *
    ∑ j : Fin N,
      if j ≠ i then
        adjIndicator G i j * Real.cos (θ j (t - τMat i j) - θ i t) *
          (kuramotoVel θ j (t - τMat i j) - kuramotoVel θ i t)
      else 0

/-- Definitional unfolding lemma for `kuramotoVelDeriv`. -/
theorem kuramotoVelDeriv_def {N : ℕ} (G : Digraph (Fin N)) (κ : ℝ)
    (τMat : Fin N → Fin N → ℝ) (θ : Fin N → ℝ → ℝ) (i : Fin N)
    (t : ℝ) :
    kuramotoVelDeriv G κ τMat θ i t =
      (κ / (N - 1)) *
        ∑ j : Fin N,
          if j ≠ i then
            adjIndicator G i j * Real.cos (θ j (t - τMat i j) - θ i t) *
              (kuramotoVel θ j (t - τMat i j) - kuramotoVel θ i t)
          else 0 :=
  rfl

/-- Differentiability and derivative formula for `kuramotoVel θ i` at any `t > maxDelay τMat`.
At such times both `t > 0` and every delayed time `t - τMat i j > 0`. -/
theorem hasDerivAt_kuramotoVel_of_maxDelay_lt {N : ℕ} {G : Digraph (Fin N)} {Ω : Fin N → ℝ}
    {κ : ℝ} {τMat : Fin N → Fin N → ℝ} (hτ : IsNonnegDelayMatrix τMat)
    {θ₀ θ : Fin N → ℝ → ℝ} (hsol : IsKuramotoSolution G Ω κ τMat θ₀ θ)
    (i : Fin N) {t : ℝ} (ht : maxDelay τMat < t) :
    HasDerivAt (kuramotoVel θ i) (kuramotoVelDeriv G κ τMat θ i t) t := by
  have ht_pos : 0 < t := lt_of_le_of_lt (maxDelay_nonneg hτ) ht
  let rhs : ℝ → ℝ := fun s =>
    Ω i + (κ / (N - 1)) *
      ∑ j : Fin N,
        if j ≠ i then adjIndicator G i j * Real.sin (θ j (s - τMat i j) - θ i s) else 0
  have hev : kuramotoVel θ i =ᶠ[𝓝 t] rhs :=
    Filter.eventuallyEq_of_mem (Ioi_mem_nhds ht_pos) fun s hs => kuramotoVel_of_pos hsol i hs
  have hterm : ∀ j : Fin N,
      HasDerivAt
        (fun s => if j ≠ i then
          adjIndicator G i j * Real.sin (θ j (s - τMat i j) - θ i s) else 0)
        (if j ≠ i then
          adjIndicator G i j * Real.cos (θ j (t - τMat i j) - θ i t) *
            (kuramotoVel θ j (t - τMat i j) - kuramotoVel θ i t)
        else 0) t := by
    intro j
    by_cases hji : j = i
    · subst hji
      simp [hasDerivAt_const]
    · simp only [ne_eq, hji, not_false_eq_true, ↓reduceIte]
      have hdel_pos : 0 < t - τMat i j := sub_pos.mpr ((le_maxDelay τMat i j).trans_lt ht)
      have hθj : HasDerivAt (fun s => θ j (s - τMat i j))
          (kuramotoVel θ j (t - τMat i j)) t := by
        have hd := (hasDerivAt_kuramotoVel hsol j hdel_pos).comp t
          ((hasDerivAt_id t).sub_const (τMat i j))
        simpa [Function.comp_def, mul_one] using hd
      have hθi : HasDerivAt (θ i) (kuramotoVel θ i t) t :=
        hasDerivAt_kuramotoVel hsol i ht_pos
      have hsin : HasDerivAt (fun s => Real.sin (θ j (s - τMat i j) - θ i s))
          (Real.cos (θ j (t - τMat i j) - θ i t) *
            (kuramotoVel θ j (t - τMat i j) - kuramotoVel θ i t)) t :=
        (hθj.fun_sub hθi).sin
      exact (hsin.const_mul (adjIndicator G i j)).congr_deriv (by ring)
  have hsum : HasDerivAt
      (fun s => ∑ j : Fin N,
        if j ≠ i then adjIndicator G i j * Real.sin (θ j (s - τMat i j) - θ i s) else 0)
      (∑ j : Fin N,
        if j ≠ i then
          adjIndicator G i j * Real.cos (θ j (t - τMat i j) - θ i t) *
            (kuramotoVel θ j (t - τMat i j) - kuramotoVel θ i t)
        else 0) t :=
    HasDerivAt.fun_sum fun j _ => hterm j
  have hrhs : HasDerivAt rhs (kuramotoVelDeriv G κ τMat θ i t) t := by
    have h1 := (hsum.const_mul (κ / (N - 1))).const_add (Ω i)
    rw [kuramotoVelDeriv_def]
    exact h1.congr_deriv rfl
  exact hrhs.congr_of_eventuallyEq hev

/-- Uniform derivative bound `|d/dt ω_i(t)| ≤ 2 * κ * R_ω` for all `t > maxDelay τMat` when
`κ ≥ 0`. -/
theorem abs_kuramotoVelDeriv_le {N : ℕ} {G : Digraph (Fin N)} {Ω : Fin N → ℝ} {κ : ℝ}
    {τMat : Fin N → Fin N → ℝ} (hτ : IsNonnegDelayMatrix τMat) {θ₀ θ : Fin N → ℝ → ℝ}
    (hsol : IsKuramotoSolution G Ω κ τMat θ₀ θ) (hκ : 0 ≤ κ) (i : Fin N)
    {t : ℝ} (ht : maxDelay τMat < t) :
    |kuramotoVelDeriv G κ τMat θ i t| ≤ 2 * κ * velBound Ω κ := by
  have ht_pos : 0 < t := lt_of_le_of_lt (maxDelay_nonneg hτ) ht
  have hωi : |kuramotoVel θ i t| ≤ velBound Ω κ :=
    abs_vel_le_velBound hsol hκ i ht_pos
  have hterm : ∀ j : Fin N,
      |if j ≠ i then
          adjIndicator G i j * Real.cos (θ j (t - τMat i j) - θ i t) *
            (kuramotoVel θ j (t - τMat i j) - kuramotoVel θ i t)
        else 0| ≤
        if j ≠ i then 2 * velBound Ω κ else 0 := by
    intro j
    by_cases hji : j = i
    · subst hji; simp
    · simp only [ne_eq, hji, not_false_eq_true, ↓reduceIte, abs_mul]
      have hdel_pos : 0 < t - τMat i j := sub_pos.mpr ((le_maxDelay τMat i j).trans_lt ht)
      have hωj : |kuramotoVel θ j (t - τMat i j)| ≤ velBound Ω κ :=
        abs_vel_le_velBound hsol hκ j hdel_pos
      have hadj : |adjIndicator G i j| ≤ 1 :=
        abs_le.mpr ⟨by linarith [adjIndicator_nonneg G i j], adjIndicator_le_one G i j⟩
      have hvel_diff : |kuramotoVel θ j (t - τMat i j) - kuramotoVel θ i t| ≤
          2 * velBound Ω κ :=
        (abs_sub _ _).trans (by linarith)
      have hprod1 : |adjIndicator G i j| * |Real.cos (θ j (t - τMat i j) - θ i t)| ≤ 1 :=
        (mul_le_mul hadj (Real.abs_cos_le_one _) (abs_nonneg _) zero_le_one).trans_eq (one_mul 1)
      exact (mul_le_mul hprod1 hvel_diff (abs_nonneg _) zero_le_one).trans_eq (one_mul _)
  have hsum :
      |∑ j : Fin N,
          if j ≠ i then
            adjIndicator G i j * Real.cos (θ j (t - τMat i j) - θ i t) *
              (kuramotoVel θ j (t - τMat i j) - kuramotoVel θ i t)
          else 0| ≤
        ((N - 1 : ℕ) : ℝ) * (2 * velBound Ω κ) := by
    calc
      |∑ j : Fin N, _|
          ≤ ∑ j : Fin N,
              |if j ≠ i then
                  adjIndicator G i j * Real.cos (θ j (t - τMat i j) - θ i t) *
                    (kuramotoVel θ j (t - τMat i j) - kuramotoVel θ i t)
                else 0| :=
            Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ j : Fin N, if j ≠ i then 2 * velBound Ω κ else 0 :=
            Finset.sum_le_sum fun j _ => hterm j
      _ = ∑ _j ∈ Finset.univ.erase i, (2 * velBound Ω κ) := by
            rw [← Finset.sum_filter]
            congr 1
            ext j
            simp [Finset.mem_erase, and_comm]
      _ = ((N - 1 : ℕ) : ℝ) * (2 * velBound Ω κ) := by
            rw [Finset.sum_const, Finset.card_erase_of_mem (Finset.mem_univ i),
              Finset.card_fin, nsmul_eq_mul]
  have hden_nonneg : (0 : ℝ) ≤ ((N - 1 : ℕ) : ℝ) := Nat.cast_nonneg _
  have hNm1 : (N : ℝ) - 1 = ((N - 1 : ℕ) : ℝ) := by
    rw [Nat.cast_sub (Fin.pos i), Nat.cast_one]
  rw [kuramotoVelDeriv_def, hNm1, abs_mul, abs_of_nonneg (div_nonneg hκ hden_nonneg)]
  calc
    (κ / ((N - 1 : ℕ) : ℝ)) * |∑ j : Fin N, _|
        ≤ (κ / ((N - 1 : ℕ) : ℝ)) * (((N - 1 : ℕ) : ℝ) * (2 * velBound Ω κ)) :=
          mul_le_mul_of_nonneg_left hsum (div_nonneg hκ hden_nonneg)
    _ ≤ 2 * κ * velBound Ω κ := by
          rcases eq_or_ne ((N - 1 : ℕ) : ℝ) 0 with hd | hd
          · rw [hd, div_zero, zero_mul]
            exact mul_nonneg (by positivity) (velBound_nonneg Ω hκ)
          · rw [← mul_assoc, div_mul_cancel₀ _ hd]
            ring_nf
            exact le_rfl

/-- Lipschitz estimate `|ω_i(s) - ω_i(t)| ≤ 2 * κ * R_ω * |s - t|` on any closed interval
`[a, b]` lying strictly above `maxDelay τMat`. -/
theorem abs_kuramotoVel_sub_le_of_maxDelay_lt {N : ℕ} {G : Digraph (Fin N)} {Ω : Fin N → ℝ}
    {κ : ℝ} {τMat : Fin N → Fin N → ℝ} (hτ : IsNonnegDelayMatrix τMat)
    {θ₀ θ : Fin N → ℝ → ℝ} (hsol : IsKuramotoSolution G Ω κ τMat θ₀ θ) (hκ : 0 ≤ κ)
    (i : Fin N) {a b s t : ℝ} (ha : maxDelay τMat < a)
    (hs : s ∈ Set.Icc a b) (ht : t ∈ Set.Icc a b) :
    |kuramotoVel θ i s - kuramotoVel θ i t| ≤ 2 * κ * velBound Ω κ * |s - t| := by
  wlog hst : s ≤ t generalizing s t
  · rw [abs_sub_comm (kuramotoVel θ i s), abs_sub_comm s t]
    exact this ht hs (le_of_not_ge hst)
  rcases eq_or_lt_of_le hst with rfl | hlt
  · simp
  · have hcont : ContinuousOn (kuramotoVel θ i) (Set.Icc s t) :=
      (continuousOn_kuramotoVel_Ioi hτ hsol i).mono fun x hx => by
        simp only [Set.mem_Icc, Set.mem_Ioi] at hx ⊢
        linarith [maxDelay_nonneg hτ, hs.1, hx.1]
    have hdiff : ∀ x ∈ Set.Ioo s t,
        HasDerivAt (kuramotoVel θ i) (kuramotoVelDeriv G κ τMat θ i x) x := fun x hx =>
      hasDerivAt_kuramotoVel_of_maxDelay_lt hτ hsol i (lt_of_lt_of_le ha (hs.1.trans hx.1.le))
    obtain ⟨c, hc, hslope⟩ :=
      exists_hasDerivAt_eq_slope (kuramotoVel θ i) (kuramotoVelDeriv G κ τMat θ i)
        hlt hcont hdiff
    have hts : 0 < t - s := sub_pos.mpr hlt
    have heq : kuramotoVel θ i s - kuramotoVel θ i t =
        -(kuramotoVelDeriv G κ τMat θ i c * (t - s)) := by
      have : kuramotoVel θ i t - kuramotoVel θ i s =
          kuramotoVelDeriv G κ τMat θ i c * (t - s) := by
        rw [hslope, div_mul_cancel₀ _ hts.ne']
      linarith
    have hbound := abs_kuramotoVelDeriv_le hτ hsol hκ i
      (lt_of_lt_of_le ha (hs.1.trans hc.1.le))
    rw [heq, abs_neg, abs_mul, abs_sub_comm s t, abs_of_pos hts]
    exact mul_le_mul_of_nonneg_right hbound hts.le

/-! ### Cosine Lower Bound -/

/-- Positive cosine threshold `ξ_* := Real.cos (velBound Ω κ * maxDelay τMat + dInf)`. -/
noncomputable def xiStar {N : ℕ} (Ω : Fin N → ℝ) (κ : ℝ) (τMat : Fin N → Fin N → ℝ)
    (dInf : ℝ) : ℝ :=
  Real.cos (velBound Ω κ * maxDelay τMat + dInf)

/-- Definitional unfolding lemma for `xiStar`. -/
theorem xiStar_def {N : ℕ} (Ω : Fin N → ℝ) (κ : ℝ) (τMat : Fin N → Fin N → ℝ) (dInf : ℝ) :
    xiStar Ω κ τMat dInf = Real.cos (velBound Ω κ * maxDelay τMat + dInf) :=
  rfl

/-- Strict positivity of `xiStar Ω κ τMat dInf` when `0 ≤ κ`, `0 ≤ dInf`, and
`dInf + R_ω * τ < π / 2`. -/
theorem xiStar_pos {N : ℕ} (Ω : Fin N → ℝ) {κ : ℝ} (hκ : 0 ≤ κ) {τMat : Fin N → Fin N → ℝ}
    (hτ : IsNonnegDelayMatrix τMat) {dInf : ℝ} (hdInf : 0 ≤ dInf)
    (hdelay : dInf + velBound Ω κ * maxDelay τMat < Real.pi / 2) :
    0 < xiStar Ω κ τMat dInf := by
  have hnn : 0 ≤ velBound Ω κ * maxDelay τMat + dInf :=
    add_nonneg (mul_nonneg (velBound_nonneg Ω hκ) (maxDelay_nonneg hτ)) hdInf
  rw [xiStar_def]
  exact Real.cos_pos_of_mem_Ioo ⟨by linarith [Real.pi_pos], by linarith⟩

/-- Upper bound `xiStar Ω κ τMat dInf ≤ 1`. -/
theorem xiStar_le_one {N : ℕ} (Ω : Fin N → ℝ) (κ : ℝ) (τMat : Fin N → Fin N → ℝ)
    (dInf : ℝ) : xiStar Ω κ τMat dInf ≤ 1 :=
  Real.cos_le_one _

/-- Whenever `maxDelay τMat ≤ t` and `phaseDiam θ t ≤ dInf`, every delayed phase difference
`θ_a(t - τ_{ba}) - θ_c(t)` satisfies
`xiStar Ω κ τMat dInf ≤ Real.cos (θ_a(t - τ_{ba}) - θ_c(t))`. -/
theorem xiStar_le_cos_delayed_sub {N : ℕ} {G : Digraph (Fin N)} {Ω : Fin N → ℝ} {κ : ℝ}
    {τMat : Fin N → Fin N → ℝ} (hτ : IsNonnegDelayMatrix τMat) {θ₀ θ : Fin N → ℝ → ℝ}
    (hsol : IsKuramotoSolution G Ω κ τMat θ₀ θ) (hκ : 0 ≤ κ) {dInf t : ℝ}
    (hdelay : dInf + velBound Ω κ * maxDelay τMat < Real.pi / 2)
    (ht_tau : maxDelay τMat ≤ t) (hphase : phaseDiam θ t ≤ dInf) (a b c : Fin N) :
    xiStar Ω κ τMat dInf ≤ Real.cos (θ a (t - τMat b a) - θ c t) := by
  have h1 : |θ a (t - τMat b a) - θ a t| ≤ velBound Ω κ * maxDelay τMat :=
    abs_delayed_phase_sub_le_of_le hτ hsol hκ b a ((le_maxDelay τMat b a).trans ht_tau)
  have h2 : |θ a t - θ c t| ≤ dInf := (abs_sub_le_phaseDiam θ t a c).trans hphase
  have hdiff : |θ a (t - τMat b a) - θ c t| ≤ velBound Ω κ * maxDelay τMat + dInf := by
    calc
      |θ a (t - τMat b a) - θ c t|
          = |(θ a (t - τMat b a) - θ a t) + (θ a t - θ c t)| := by ring_nf
      _ ≤ |θ a (t - τMat b a) - θ a t| + |θ a t - θ c t| := abs_add_le _ _
      _ ≤ velBound Ω κ * maxDelay τMat + dInf := add_le_add h1 h2
  rw [xiStar_def, ← Real.cos_abs (θ a (t - τMat b a) - θ c t)]
  exact Real.cos_le_cos_of_nonneg_of_le_pi (abs_nonneg _) (by linarith [Real.pi_pos]) hdiff

/-! ### Finite-Interval Exponential Grönwall Estimate -/

/-- Upper exponential Grönwall bound: if `g` is continuous on `[a, b]` and satisfies
`g' s ≤ lam * (C - g s)` on `(a, b)`, then
`g t ≤ Real.exp (-lam * (t - a)) * g a + (1 - Real.exp (-lam * (t - a))) * C` for `t ∈ [a, b]`. -/
theorem exp_gronwall_upper {g g' : ℝ → ℝ} {a b lam C : ℝ} (hg : ContinuousOn g (Set.Icc a b))
    (hd : ∀ s ∈ Set.Ioo a b, HasDerivAt g (g' s) s)
    (hle : ∀ s ∈ Set.Ioo a b, g' s ≤ lam * (C - g s)) {t : ℝ} (ht : t ∈ Set.Icc a b) :
    g t ≤ Real.exp (-lam * (t - a)) * g a + (1 - Real.exp (-lam * (t - a))) * C := by
  let F : ℝ → ℝ := fun s => (g s - C) * Real.exp (lam * (s - a))
  have hF_cont : ContinuousOn F (Set.Icc a b) :=
    (hg.sub continuousOn_const).mul
      (Real.continuous_exp.comp_continuousOn (continuousOn_const.mul (continuousOn_id.sub
        continuousOn_const)))
  have hF_deriv : ∀ s ∈ interior (Set.Icc a b),
      HasDerivWithinAt F ((g' s - lam * (C - g s)) * Real.exp (lam * (s - a)))
        (interior (Set.Icc a b)) s := by
    intro s hs
    rw [interior_Icc] at hs
    have h1 : HasDerivAt (fun x => g x - C) (g' s) s := (hd s hs).sub_const C
    have h2 : HasDerivAt (fun x => Real.exp (lam * (x - a)))
        (Real.exp (lam * (s - a)) * lam) s := by
      have harg : HasDerivAt (fun x => lam * (x - a)) lam s := by
        simpa only [mul_one] using ((hasDerivAt_id' s).sub_const a).const_mul lam
      simpa only [mul_comm] using harg.exp
    refine (h1.mul h2).hasDerivWithinAt.congr_deriv ?_
    ring
  have hF_anti : AntitoneOn F (Set.Icc a b) :=
    antitoneOn_of_hasDerivWithinAt_nonpos (convex_Icc a b) hF_cont hF_deriv fun s hs => by
      rw [interior_Icc] at hs
      exact mul_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr (hle s hs)) (Real.exp_pos _).le
  have ha_mem : a ∈ Set.Icc a b := ⟨le_rfl, ht.1.trans ht.2⟩
  have hFa : F t ≤ F a := hF_anti ha_mem ht ht.1
  have hFa_eval : F a = g a - C := by simp [F]
  rw [hFa_eval] at hFa
  have hexp_neg : 0 < Real.exp (-lam * (t - a)) := Real.exp_pos _
  have hscaled := mul_le_mul_of_nonneg_right hFa hexp_neg.le
  have hprod : F t * Real.exp (-lam * (t - a)) = g t - C := by
    dsimp only [F]
    rw [mul_assoc, ← Real.exp_add, show lam * (t - a) + -lam * (t - a) = 0 by ring,
      Real.exp_zero, mul_one]
  rw [hprod] at hscaled
  linarith

/-! ### Outgoing Edge Delays and Velocity-Window Extrema -/

/-- Outgoing delay radius `τ_i := max_{j ≠ i, G.Adj j i} τ_{ji}` for vertex `i` (and `0` if `i`
has no distinct influencing dependents). -/
noncomputable def tauOut {N : ℕ} (G : Digraph (Fin N)) (τMat : Fin N → Fin N → ℝ)
    (i : Fin N) : ℝ := by
  classical
  exact
    let S : Finset (Fin N) := Finset.univ.filter fun j => j ≠ i ∧ G.Adj j i
    if h : S.Nonempty then S.sup' h fun j => τMat j i else 0

/-- Definitional unfolding lemma for `tauOut`. -/
theorem tauOut_def {N : ℕ} (G : Digraph (Fin N)) (τMat : Fin N → Fin N → ℝ) (i : Fin N) :
    tauOut G τMat i = by
      classical
      exact
        let S : Finset (Fin N) := Finset.univ.filter fun j => j ≠ i ∧ G.Adj j i
        if h : S.Nonempty then S.sup' h fun j => τMat j i else 0 :=
  rfl

/-- Every incoming arc delay `τMat j i` with `j ≠ i` and `G.Adj j i` is bounded by `tauOut`. -/
theorem le_tauOut_of_adj {N : ℕ} (G : Digraph (Fin N)) (τMat : Fin N → Fin N → ℝ)
    {i j : Fin N} (hne : j ≠ i) (hadj : G.Adj j i) :
    τMat j i ≤ tauOut G τMat i := by
  classical
  let S : Finset (Fin N) := Finset.univ.filter fun k => k ≠ i ∧ G.Adj k i
  have hj : j ∈ S := Finset.mem_filter.mpr ⟨Finset.mem_univ j, hne, hadj⟩
  have hS : S.Nonempty := ⟨j, hj⟩
  rw [tauOut_def]
  dsimp only
  rw [dite_eq_left hS]
  exact Finset.le_sup' (fun k => τMat k i) hj

/-- Nonnegativity of `tauOut G τMat i` for any nonnegative delay matrix. -/
theorem tauOut_nonneg {N : ℕ} (G : Digraph (Fin N)) {τMat : Fin N → Fin N → ℝ}
    (hτ : IsNonnegDelayMatrix τMat) (i : Fin N) : 0 ≤ tauOut G τMat i := by
  classical
  rw [tauOut_def]
  dsimp only
  split_ifs with h
  · obtain ⟨j, hj⟩ := h
    exact (hτ.2 j i).trans (Finset.le_sup' (fun k => τMat k i) hj)
  · exact le_rfl

/-- Upper bound `tauOut G τMat i ≤ maxDelay τMat` for any nonnegative delay matrix. -/
theorem tauOut_le_maxDelay {N : ℕ} (G : Digraph (Fin N)) {τMat : Fin N → Fin N → ℝ}
    (hτ : IsNonnegDelayMatrix τMat) (i : Fin N) : tauOut G τMat i ≤ maxDelay τMat := by
  classical
  rw [tauOut_def]
  dsimp only
  split_ifs with h
  · exact Finset.sup'_le h _ fun j _ => le_maxDelay τMat j i
  · exact maxDelay_nonneg hτ

/-- In a strongly connected digraph with `2 ≤ N`, every vertex `i` influences a distinct vertex
`i₁ ≠ i` (`G.Adj i₁ i`) achieving `τMat i₁ i = tauOut G τMat i`. -/
theorem exists_adj_eq_tauOut {N : ℕ} {G : Digraph (Fin N)} (hG : G.IsStronglyConnected)
    (hN : 2 ≤ N) (τMat : Fin N → Fin N → ℝ) (i : Fin N) :
    ∃ i₁ : Fin N, i₁ ≠ i ∧ G.Adj i₁ i ∧ τMat i₁ i = tauOut G τMat i := by
  classical
  obtain ⟨j₀, hj₀_ne, hj₀_adj⟩ := exists_inEdge_of_isStronglyConnected hG hN i
  let S : Finset (Fin N) := Finset.univ.filter fun k => k ≠ i ∧ G.Adj k i
  have hS : S.Nonempty := ⟨j₀, Finset.mem_filter.mpr ⟨Finset.mem_univ j₀, hj₀_ne, hj₀_adj⟩⟩
  obtain ⟨i₁, hi₁_mem, hi₁_eq⟩ := Finset.exists_mem_eq_sup' hS (fun k => τMat k i)
  have hi₁_prop := (Finset.mem_filter.mp hi₁_mem).2
  refine ⟨i₁, hi₁_prop.1, hi₁_prop.2, ?_⟩
  rw [tauOut_def]
  dsimp only
  rw [dite_eq_left hS]
  exact hi₁_eq.symm

/-- Strict positivity of `tauOut G τMat i` in a strongly connected digraph with `2 ≤ N` and a
Kuramoto delay matrix. -/
theorem tauOut_pos_of_isStronglyConnected {N : ℕ} {G : Digraph (Fin N)}
    (hG : G.IsStronglyConnected) (hN : 2 ≤ N) {τMat : Fin N → Fin N → ℝ}
    (hτ : IsKuramotoDelayMatrix G τMat) (i : Fin N) : 0 < tauOut G τMat i := by
  obtain ⟨i₁, _, hadj, heq⟩ := exists_adj_eq_tauOut hG hN τMat i
  rw [← heq]
  exact hτ.2 i₁ i hadj

/-- Minimum outgoing delay `τ_0 := min_i τ_i` across all vertices (and `0` when `N = 0`). -/
noncomputable def tauMin {N : ℕ} (G : Digraph (Fin N)) (τMat : Fin N → Fin N → ℝ) : ℝ :=
  if h : 0 < N then
    (Finset.univ : Finset (Fin N)).inf' ⟨⟨0, h⟩, Finset.mem_univ _⟩ fun i => tauOut G τMat i
  else 0

/-- Infimum characterization of `tauMin` when `Fin N` is nonempty. -/
theorem tauMin_def {N : ℕ} [Nonempty (Fin N)] (G : Digraph (Fin N))
    (τMat : Fin N → Fin N → ℝ) :
    tauMin G τMat = (Finset.univ : Finset (Fin N)).inf' Finset.univ_nonempty
      fun i => tauOut G τMat i := by
  have hN : 0 < N := Fin.pos_iff_nonempty.mpr ‹_›
  rw [tauMin, dite_eq_left hN]

/-- Lower bound `tauMin G τMat ≤ tauOut G τMat i` for every vertex `i`. -/
theorem tauMin_le_tauOut {N : ℕ} (G : Digraph (Fin N)) (τMat : Fin N → Fin N → ℝ)
    (i : Fin N) : tauMin G τMat ≤ tauOut G τMat i := by
  let _ : Nonempty (Fin N) := ⟨i⟩
  rw [tauMin_def]
  exact Finset.inf'_le (fun k => tauOut G τMat k) (Finset.mem_univ i)

/-- Strict positivity of `tauMin G τMat` in a strongly connected digraph with `2 ≤ N` and a
Kuramoto delay matrix. -/
theorem tauMin_pos_of_isStronglyConnected {N : ℕ} {G : Digraph (Fin N)}
    (hG : G.IsStronglyConnected) (hN : 2 ≤ N) {τMat : Fin N → Fin N → ℝ}
    (hτ : IsKuramotoDelayMatrix G τMat) : 0 < tauMin G τMat := by
  have hpos : 0 < N := by omega
  let _ : Nonempty (Fin N) := ⟨⟨0, hpos⟩⟩
  rw [tauMin_def]
  exact (Finset.lt_inf'_iff Finset.univ_nonempty).mpr fun i _ =>
    tauOut_pos_of_isStronglyConnected hG hN hτ i

/-- Nonnegativity of `tauMin G τMat` for any nonnegative delay matrix. -/
theorem tauMin_nonneg {N : ℕ} (G : Digraph (Fin N)) {τMat : Fin N → Fin N → ℝ}
    (hτ : IsNonnegDelayMatrix τMat) : 0 ≤ tauMin G τMat := by
  by_cases hN : 0 < N
  · let _ : Nonempty (Fin N) := ⟨⟨0, hN⟩⟩
    rw [tauMin_def]
    exact (Finset.le_inf'_iff Finset.univ_nonempty _).mpr fun i _ => tauOut_nonneg G hτ i
  · rw [tauMin, dite_eq_right hN]

/-- Maximum velocity over the backward delay windows `[T - rad j, T]` across all oscillators `j`
(and `0` when `N = 0`). -/
noncomputable def windowMaxVel {N : ℕ} (θ : Fin N → ℝ → ℝ)
    (rad : Fin N → ℝ) (T : ℝ) : ℝ :=
  if h : 0 < N then
    (Finset.univ : Finset (Fin N)).sup' ⟨⟨0, h⟩, Finset.mem_univ _⟩ fun j =>
      sSup ((kuramotoVel θ j) '' Set.Icc (T - rad j) T)
  else 0

/-- Minimum velocity over the backward delay windows `[T - rad j, T]` across all oscillators `j`
(and `0` when `N = 0`). -/
noncomputable def windowMinVel {N : ℕ} (θ : Fin N → ℝ → ℝ)
    (rad : Fin N → ℝ) (T : ℝ) : ℝ :=
  if h : 0 < N then
    (Finset.univ : Finset (Fin N)).inf' ⟨⟨0, h⟩, Finset.mem_univ _⟩ fun j =>
      sInf ((kuramotoVel θ j) '' Set.Icc (T - rad j) T)
  else 0

/-- Supremum characterization of `windowMaxVel` when `Fin N` is nonempty. -/
theorem windowMaxVel_def {N : ℕ} [Nonempty (Fin N)] (θ : Fin N → ℝ → ℝ)
    (rad : Fin N → ℝ) (T : ℝ) :
    windowMaxVel θ rad T =
      (Finset.univ : Finset (Fin N)).sup' Finset.univ_nonempty fun j =>
        sSup ((kuramotoVel θ j) '' Set.Icc (T - rad j) T) := by
  have hN : 0 < N := Fin.pos_iff_nonempty.mpr ‹_›
  rw [windowMaxVel, dite_eq_left hN]

/-- Infimum characterization of `windowMinVel` when `Fin N` is nonempty. -/
theorem windowMinVel_def {N : ℕ} [Nonempty (Fin N)] (θ : Fin N → ℝ → ℝ)
    (rad : Fin N → ℝ) (T : ℝ) :
    windowMinVel θ rad T =
      (Finset.univ : Finset (Fin N)).inf' Finset.univ_nonempty fun j =>
        sInf ((kuramotoVel θ j) '' Set.Icc (T - rad j) T) := by
  have hN : 0 < N := Fin.pos_iff_nonempty.mpr ‹_›
  rw [windowMinVel, dite_eq_left hN]

private lemma continuousOn_vel_window {N : ℕ} {G : Digraph (Fin N)} {Ω : Fin N → ℝ} {κ : ℝ}
    {τMat : Fin N → Fin N → ℝ} (hτ : IsNonnegDelayMatrix τMat) {θ₀ θ : Fin N → ℝ → ℝ}
    (hsol : IsKuramotoSolution G Ω κ τMat θ₀ θ) {rad : Fin N → ℝ} {T : ℝ}
    (hT : maxDelay τMat < T) (hrad_le : ∀ j, rad j ≤ maxDelay τMat) (j : Fin N) :
    ContinuousOn (kuramotoVel θ j) (Set.Icc (T - rad j) T) :=
  (continuousOn_kuramotoVel_Ioi hτ hsol j).mono fun s hs => by
    simp only [Set.mem_Icc, Set.mem_Ioi] at hs ⊢
    linarith [maxDelay_nonneg hτ, hrad_le j]

/-- Upper window bound `kuramotoVel θ i t ≤ windowMaxVel θ rad T` for every
`t ∈ [T - rad i, T]`. -/
theorem kuramotoVel_le_windowMaxVel {N : ℕ} {G : Digraph (Fin N)} {Ω : Fin N → ℝ} {κ : ℝ}
    {τMat : Fin N → Fin N → ℝ} (hτ : IsNonnegDelayMatrix τMat) {θ₀ θ : Fin N → ℝ → ℝ}
    (hsol : IsKuramotoSolution G Ω κ τMat θ₀ θ) {rad : Fin N → ℝ} {T : ℝ}
    (hT : maxDelay τMat < T) (hrad_le : ∀ j, rad j ≤ maxDelay τMat) (i : Fin N) {t : ℝ}
    (ht : t ∈ Set.Icc (T - rad i) T) :
    kuramotoVel θ i t ≤ windowMaxVel θ rad T := by
  let _ : Nonempty (Fin N) := ⟨i⟩
  rw [windowMaxVel_def]
  have hcont := continuousOn_vel_window hτ hsol hT hrad_le i
  have hbdd : BddAbove ((kuramotoVel θ i) '' Set.Icc (T - rad i) T) :=
    isCompact_Icc.bddAbove_image hcont
  exact (le_csSup hbdd ⟨t, ht, rfl⟩).trans
    (Finset.le_sup' (fun j => sSup ((kuramotoVel θ j) '' Set.Icc (T - rad j) T))
      (Finset.mem_univ i))

/-- Lower window bound `windowMinVel θ rad T ≤ kuramotoVel θ i t` for every
`t ∈ [T - rad i, T]`. -/
theorem windowMinVel_le_kuramotoVel {N : ℕ} {G : Digraph (Fin N)} {Ω : Fin N → ℝ} {κ : ℝ}
    {τMat : Fin N → Fin N → ℝ} (hτ : IsNonnegDelayMatrix τMat) {θ₀ θ : Fin N → ℝ → ℝ}
    (hsol : IsKuramotoSolution G Ω κ τMat θ₀ θ) {rad : Fin N → ℝ} {T : ℝ}
    (hT : maxDelay τMat < T) (hrad_le : ∀ j, rad j ≤ maxDelay τMat) (i : Fin N) {t : ℝ}
    (ht : t ∈ Set.Icc (T - rad i) T) :
    windowMinVel θ rad T ≤ kuramotoVel θ i t := by
  let _ : Nonempty (Fin N) := ⟨i⟩
  rw [windowMinVel_def]
  have hcont := continuousOn_vel_window hτ hsol hT hrad_le i
  have hbdd : BddBelow ((kuramotoVel θ i) '' Set.Icc (T - rad i) T) :=
    isCompact_Icc.bddBelow_image hcont
  exact (Finset.inf'_le (fun j => sInf ((kuramotoVel θ j) '' Set.Icc (T - rad j) T))
      (Finset.mem_univ i)).trans (csInf_le hbdd ⟨t, ht, rfl⟩)

/-- Ordering `windowMinVel ≤ windowMaxVel` whenever `0 ≤ rad j ≤ maxDelay τMat < T`. -/
theorem windowMinVel_le_windowMaxVel {N : ℕ} (hN : 0 < N) {G : Digraph (Fin N)} {Ω : Fin N → ℝ}
    {κ : ℝ} {τMat : Fin N → Fin N → ℝ} (hτ : IsNonnegDelayMatrix τMat)
    {θ₀ θ : Fin N → ℝ → ℝ} (hsol : IsKuramotoSolution G Ω κ τMat θ₀ θ)
    {rad : Fin N → ℝ} {T : ℝ} (hT : maxDelay τMat < T)
    (hrad_nn : ∀ j, 0 ≤ rad j) (hrad_le : ∀ j, rad j ≤ maxDelay τMat) :
    windowMinVel θ rad T ≤ windowMaxVel θ rad T := by
  let i₀ : Fin N := ⟨0, hN⟩
  have hmem : T ∈ Set.Icc (T - rad i₀) T := ⟨by linarith [hrad_nn i₀], le_rfl⟩
  exact (windowMinVel_le_kuramotoVel hτ hsol hT hrad_le i₀ hmem).trans
    (kuramotoVel_le_windowMaxVel hτ hsol hT hrad_le i₀ hmem)

/-- Attainment of `windowMaxVel`: there exist an oscillator `i` and `s ∈ [T - rad i, T]` with
`kuramotoVel θ i s = windowMaxVel θ rad T`. -/
theorem exists_eq_windowMaxVel {N : ℕ} [Nonempty (Fin N)] {G : Digraph (Fin N)} {Ω : Fin N → ℝ}
    {κ : ℝ} {τMat : Fin N → Fin N → ℝ} (hτ : IsNonnegDelayMatrix τMat)
    {θ₀ θ : Fin N → ℝ → ℝ} (hsol : IsKuramotoSolution G Ω κ τMat θ₀ θ)
    {rad : Fin N → ℝ} {T : ℝ} (hT : maxDelay τMat < T)
    (hrad_nn : ∀ j, 0 ≤ rad j) (hrad_le : ∀ j, rad j ≤ maxDelay τMat) :
    ∃ i : Fin N, ∃ s ∈ Set.Icc (T - rad i) T,
      kuramotoVel θ i s = windowMaxVel θ rad T := by
  rw [windowMaxVel_def]
  obtain ⟨i, -, hi⟩ := Finset.exists_mem_eq_sup' Finset.univ_nonempty
    (fun j => sSup ((kuramotoVel θ j) '' Set.Icc (T - rad j) T))
  have hne : (Set.Icc (T - rad i) T).Nonempty := ⟨T, by linarith [hrad_nn i], le_rfl⟩
  have hcont := continuousOn_vel_window hτ hsol hT hrad_le i
  obtain ⟨s, hs, hsmax⟩ := isCompact_Icc.exists_isMaxOn hne hcont
  have hs_eq : sSup ((kuramotoVel θ i) '' Set.Icc (T - rad i) T) = kuramotoVel θ i s :=
    le_antisymm (csSup_le (hne.image _) (forall_mem_image.2 fun x hx => hsmax hx))
      (le_csSup (isCompact_Icc.bddAbove_image hcont) ⟨s, hs, rfl⟩)
  exact ⟨i, s, hs, (hi.trans hs_eq).symm⟩

/-- Attainment of `windowMinVel`: there exist an oscillator `i` and `s ∈ [T - rad i, T]` with
`kuramotoVel θ i s = windowMinVel θ rad T`. -/
theorem exists_eq_windowMinVel {N : ℕ} [Nonempty (Fin N)] {G : Digraph (Fin N)} {Ω : Fin N → ℝ}
    {κ : ℝ} {τMat : Fin N → Fin N → ℝ} (hτ : IsNonnegDelayMatrix τMat)
    {θ₀ θ : Fin N → ℝ → ℝ} (hsol : IsKuramotoSolution G Ω κ τMat θ₀ θ)
    {rad : Fin N → ℝ} {T : ℝ} (hT : maxDelay τMat < T)
    (hrad_nn : ∀ j, 0 ≤ rad j) (hrad_le : ∀ j, rad j ≤ maxDelay τMat) :
    ∃ i : Fin N, ∃ s ∈ Set.Icc (T - rad i) T,
      kuramotoVel θ i s = windowMinVel θ rad T := by
  rw [windowMinVel_def]
  obtain ⟨i, -, hi⟩ := Finset.exists_mem_eq_inf' Finset.univ_nonempty
    (fun j => sInf ((kuramotoVel θ j) '' Set.Icc (T - rad j) T))
  have hne : (Set.Icc (T - rad i) T).Nonempty := ⟨T, by linarith [hrad_nn i], le_rfl⟩
  have hcont := continuousOn_vel_window hτ hsol hT hrad_le i
  obtain ⟨s, hs, hsmin⟩ := isCompact_Icc.exists_isMinOn hne hcont
  have hs_eq : sInf ((kuramotoVel θ i) '' Set.Icc (T - rad i) T) = kuramotoVel θ i s :=
    le_antisymm (csInf_le (isCompact_Icc.bddBelow_image hcont) ⟨s, hs, rfl⟩)
      (le_csInf (hne.image _) (forall_mem_image.2 fun x hx => hsmin hx))
  exact ⟨i, s, hs, (hi.trans hs_eq).symm⟩

private lemma vel_trapping_signed {N : ℕ} {G : Digraph (Fin N)} {Ω : Fin N → ℝ} {κ : ℝ}
    {τMat : Fin N → Fin N → ℝ} (hτ : IsNonnegDelayMatrix τMat) {θ₀ θ : Fin N → ℝ → ℝ}
    (hsol : IsKuramotoSolution G Ω κ τMat θ₀ θ) (hκ : 0 ≤ κ)
    {rad : Fin N → ℝ} {T : ℝ} (hT : maxDelay τMat < T)
    (hrad_edge : ∀ j k, j ≠ k → G.Adj j k → τMat j k ≤ rad k)
    (hcos : ∀ t ≥ T, ∀ i j, 0 ≤ Real.cos (θ j (t - τMat i j) - θ i t))
    {sgn M₀ : ℝ}
    (hM₀ : ∀ i, ∀ t ∈ Set.Icc (T - rad i) T, sgn * kuramotoVel θ i t ≤ M₀)
    (hMT : ∀ i, sgn * kuramotoVel θ i T ≤ M₀) :
    ∀ i : Fin N, ∀ t ≥ T, sgn * kuramotoVel θ i t ≤ M₀ := by
  have hcont_Ici : ∀ i : Fin N, ContinuousOn (fun t => sgn * kuramotoVel θ i t) (Set.Ici T) :=
    fun i => continuousOn_const.mul (continuousOn_kuramotoVel_Ici_of_pos hτ hsol i
      (lt_of_le_of_lt (maxDelay_nonneg hτ) hT))
  have heps : ∀ ε > 0, ∀ i : Fin N, ∀ t ≥ T, sgn * kuramotoVel θ i t < M₀ + ε := by
    intro ε hε
    let B : ℝ := M₀ + ε
    let S : Set ℝ := {t : ℝ | T ≤ t ∧ ∃ i : Fin N, B ≤ sgn * kuramotoVel θ i t}
    by_cases hS : S.Nonempty
    · exfalso
      have ⟨_, _, i_wit, _⟩ := hS
      let _ : Nonempty (Fin N) := ⟨i_wit⟩
      let s : ℝ := sInf S
      have hs_ge_T : T ≤ s := le_csInf hS fun t ht => ht.1
      have hT_lt : ∀ i : Fin N, sgn * kuramotoVel θ i T < B :=
        fun i => lt_of_le_of_lt (hMT i) (lt_add_of_pos_right M₀ hε)
      have hδ_all : ∀ i : Fin N, ∃ δ > 0, ∀ t ∈ Set.Ico T (T + δ),
          sgn * kuramotoVel θ i t < B := by
        intro i
        have htend := (hcont_Ici i T le_rfl).tendsto
        have hev : ∀ᶠ t in 𝓝[Set.Ici T] T, sgn * kuramotoVel θ i t < B :=
          htend.eventually (Iio_mem_nhds (hT_lt i))
        obtain ⟨δ, hδ, hball⟩ := Metric.mem_nhdsWithin_iff.mp hev
        refine ⟨δ, hδ, fun t ht => hball ⟨?_, ht.1⟩⟩
        rw [Metric.mem_ball, Real.dist_eq, abs_of_nonneg (sub_nonneg.mpr ht.1)]
        linarith [ht.2]
      choose δ hδ_pos hδ_lt using hδ_all
      let δ₀ : ℝ := (Finset.univ : Finset (Fin N)).inf' Finset.univ_nonempty δ
      have hδ₀_pos : 0 < δ₀ := (Finset.lt_inf'_iff Finset.univ_nonempty).mpr fun i _ => hδ_pos i
      have hs_gt_T : T < s := by
        have hle : T + δ₀ ≤ s := le_csInf hS fun t ⟨htT, i, hi⟩ => by
          by_contra! hlt
          have hmem : t ∈ Set.Ico T (T + δ i) := ⟨htT, lt_of_lt_of_le hlt
            (by linarith [Finset.inf'_le δ (Finset.mem_univ i)])⟩
          exact not_lt.mpr hi (hδ_lt i t hmem)
        linarith
      have hlt_on_Ico : ∀ t ∈ Set.Ico T s, ∀ i : Fin N, sgn * kuramotoVel θ i t < B := by
        intro t ht i
        by_contra! hge
        have hmem : t ∈ S := ⟨ht.1, i, hge⟩
        exact not_le.mpr ht.2 (csInf_le ⟨T, fun x hx => hx.1⟩ hmem)
      have hle_on_Icc : ∀ t ∈ Set.Icc T s, ∀ i : Fin N, sgn * kuramotoVel θ i t ≤ B := by
        intro t ht i
        rcases eq_or_lt_of_le ht.2 with rfl | hlt
        · have hlim : Tendsto (fun x => sgn * kuramotoVel θ i x) (𝓝[<] s)
              (𝓝 (sgn * kuramotoVel θ i s)) := by
            have hsub : Set.Ico T s ∈ 𝓝[<] s := Ico_mem_nhdsLT hs_gt_T
            exact ((hcont_Ici i s hs_ge_T).mono Set.Ico_subset_Ici_self).tendsto.mono_left
              (nhdsWithin_le_of_mem hsub)
          exact le_of_tendsto hlim (eventually_of_mem (Ico_mem_nhdsLT hs_gt_T)
            fun x hx => (hlt_on_Ico x hx i).le)
        · exact (hlt_on_Ico t ⟨ht.1, hlt⟩ i).le
      have hex_iMax : ∃ i : Fin N, B ≤ sgn * kuramotoVel θ i s := by
        have hex_seq : ∀ n : ℕ, ∃ t ∈ S, t < s + 1 / ((n : ℝ) + 1) := fun n =>
          Real.lt_sInf_add_pos hS (div_pos zero_lt_one (by positivity))
        choose seq hseq_mem hseq_lt using hex_seq
        have hseq_tend : Tendsto seq atTop (𝓝[Set.Ici T] s) := by
          refine tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ ?_
            (Eventually.of_forall fun n => (hseq_mem n).1)
          have hzero : Tendsto (fun n : ℕ => s + 1 / ((n : ℝ) + 1)) atTop (𝓝 (s + 0)) :=
            tendsto_const_nhds.add tendsto_one_div_add_atTop_nhds_zero_nat
          rw [add_zero] at hzero
          exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hzero
            (fun n => csInf_le ⟨T, fun x hx => hx.1⟩ (hseq_mem n))
            (fun n => (hseq_lt n).le)
        choose idx hidx using fun n => (hseq_mem n).2
        obtain ⟨i₀, hi₀_inf⟩ := Finite.exists_infinite_fiber idx
        have hfreq : ∃ᶠ n in atTop, idx n = i₀ := by
          refine Filter.frequently_atTop.mpr fun M => ?_
          by_contra! hno
          have hfin : (idx ⁻¹' {i₀}).Finite := (Set.finite_lt_nat M).subset fun n hn => by
            change n < M
            by_contra hle
            exact hno n (Nat.le_of_not_lt hle) hn
          have _ : Infinite (idx ⁻¹' {i₀}) := hi₀_inf
          exact (Set.finite_coe_iff.mpr hfin).false
        have hlim_i₀ : Tendsto (fun n => sgn * kuramotoVel θ i₀ (seq n)) atTop
            (𝓝 (sgn * kuramotoVel θ i₀ s)) :=
          (hcont_Ici i₀ s hs_ge_T).tendsto.comp hseq_tend
        refine ⟨i₀, ?_⟩
        by_contra! hlt
        obtain ⟨n, hn_eq, hn_lt⟩ :=
          (hfreq.and_eventually (hlim_i₀.eventually (Iio_mem_nhds hlt))).exists
        have hge := hidx n
        rw [hn_eq] at hge
        exact not_le.mpr hn_lt hge
      obtain ⟨i₀, hi₀_ge⟩ := hex_iMax
      have hderiv_ineq : ∀ t ∈ Set.Ioo T s,
          sgn * kuramotoVelDeriv G κ τMat θ i₀ t ≤ κ * (B - sgn * kuramotoVel θ i₀ t) := by
        intro t ht
        have hcos_nn : ∀ j : Fin N,
            0 ≤ adjIndicator G i₀ j * Real.cos (θ j (t - τMat i₀ j) - θ i₀ t) := fun j =>
          mul_nonneg (adjIndicator_nonneg G i₀ j) (hcos t ht.1.le i₀ j)
        have hcos_le1 : ∀ j : Fin N,
            adjIndicator G i₀ j * Real.cos (θ j (t - τMat i₀ j) - θ i₀ t) ≤ 1 := fun j =>
          (mul_le_mul (adjIndicator_le_one G i₀ j) (Real.cos_le_one _)
            (hcos t ht.1.le i₀ j) zero_le_one).trans_eq (one_mul 1)
        have hB_self : 0 ≤ B - sgn * kuramotoVel θ i₀ t :=
          sub_nonneg.mpr (hle_on_Icc t ⟨ht.1.le, ht.2.le⟩ i₀)
        have hterm : ∀ j : Fin N,
            sgn * (if j ≠ i₀ then
              adjIndicator G i₀ j * Real.cos (θ j (t - τMat i₀ j) - θ i₀ t) *
                (kuramotoVel θ j (t - τMat i₀ j) - kuramotoVel θ i₀ t)
            else 0) ≤
              if j ≠ i₀ then B - sgn * kuramotoVel θ i₀ t else 0 := by
          intro j
          by_cases hji : j = i₀
          · subst hji; simp
          · simp only [ne_eq, hji, not_false_eq_true, ↓reduceIte]
            by_cases hadj : G.Adj i₀ j
            · have hdel_ge : T - rad j ≤ t - τMat i₀ j := by
                linarith [ht.1, hrad_edge i₀ j (Ne.symm hji) hadj]
              have hdel_le_s : t - τMat i₀ j ≤ s := by
                linarith [ht.2, hτ.2 i₀ j]
              have hj_le_B : sgn * kuramotoVel θ j (t - τMat i₀ j) ≤ B := by
                rcases le_total (t - τMat i₀ j) T with hleT | hgeT
                · exact (hM₀ j (t - τMat i₀ j) ⟨hdel_ge, hleT⟩).trans (by linarith)
                · exact hle_on_Icc (t - τMat i₀ j) ⟨hgeT, hdel_le_s⟩ j
              have hdiff_le :
                  sgn * (kuramotoVel θ j (t - τMat i₀ j) - kuramotoVel θ i₀ t) ≤
                    B - sgn * kuramotoVel θ i₀ t := by
                calc
                  sgn * (kuramotoVel θ j (t - τMat i₀ j) - kuramotoVel θ i₀ t)
                      = sgn * kuramotoVel θ j (t - τMat i₀ j) - sgn * kuramotoVel θ i₀ t := by
                        ring
                  _ ≤ B - sgn * kuramotoVel θ i₀ t := sub_le_sub_right hj_le_B _
              have heq_sgn :
                  sgn * (adjIndicator G i₀ j * Real.cos (θ j (t - τMat i₀ j) - θ i₀ t) *
                      (kuramotoVel θ j (t - τMat i₀ j) - kuramotoVel θ i₀ t)) =
                    (adjIndicator G i₀ j * Real.cos (θ j (t - τMat i₀ j) - θ i₀ t)) *
                      (sgn * (kuramotoVel θ j (t - τMat i₀ j) - kuramotoVel θ i₀ t)) := by
                ring
              rw [heq_sgn]
              exact (mul_le_mul_of_nonneg_left hdiff_le (hcos_nn j)).trans
                ((mul_le_mul_of_nonneg_right (hcos_le1 j) hB_self).trans_eq (one_mul _))
            · have hadj0 : adjIndicator G i₀ j = 0 := by
                classical
                rw [adjIndicator_def, ite_eq_right_iff]
                intro h
                exact absurd h hadj
              rw [hadj0]
              simp [hB_self]
        have hsum_le :
            sgn * ∑ j : Fin N,
                (if j ≠ i₀ then
                  adjIndicator G i₀ j * Real.cos (θ j (t - τMat i₀ j) - θ i₀ t) *
                    (kuramotoVel θ j (t - τMat i₀ j) - kuramotoVel θ i₀ t)
                else 0) ≤
              ((N - 1 : ℕ) : ℝ) * (B - sgn * kuramotoVel θ i₀ t) := by
          rw [Finset.mul_sum]
          calc
            ∑ j : Fin N, _ ≤ ∑ j : Fin N, if j ≠ i₀ then B - sgn * kuramotoVel θ i₀ t else 0 :=
              Finset.sum_le_sum fun j _ => hterm j
            _ = ∑ _j ∈ Finset.univ.erase i₀, (B - sgn * kuramotoVel θ i₀ t) := by
              rw [← Finset.sum_filter]
              congr 1
              ext j
              simp [Finset.mem_erase, and_comm]
            _ = ((N - 1 : ℕ) : ℝ) * (B - sgn * kuramotoVel θ i₀ t) := by
              rw [Finset.sum_const, Finset.card_erase_of_mem (Finset.mem_univ i₀),
                Finset.card_fin, nsmul_eq_mul]
        have hden_nonneg : (0 : ℝ) ≤ ((N - 1 : ℕ) : ℝ) := Nat.cast_nonneg _
        have hNm1 : (N : ℝ) - 1 = ((N - 1 : ℕ) : ℝ) := by
          rw [Nat.cast_sub (Fin.pos i₀), Nat.cast_one]
        rw [kuramotoVelDeriv_def, hNm1]
        have heq_mul :
            sgn * ((κ / ((N - 1 : ℕ) : ℝ)) * ∑ j : Fin N,
                if j ≠ i₀ then
                  adjIndicator G i₀ j * Real.cos (θ j (t - τMat i₀ j) - θ i₀ t) *
                    (kuramotoVel θ j (t - τMat i₀ j) - kuramotoVel θ i₀ t)
                else 0) =
              (κ / ((N - 1 : ℕ) : ℝ)) * (sgn * ∑ j : Fin N,
                if j ≠ i₀ then
                  adjIndicator G i₀ j * Real.cos (θ j (t - τMat i₀ j) - θ i₀ t) *
                    (kuramotoVel θ j (t - τMat i₀ j) - kuramotoVel θ i₀ t)
                else 0) := by ring
        rw [heq_mul]
        calc
          (κ / ((N - 1 : ℕ) : ℝ)) * (sgn * ∑ j : Fin N, _)
              ≤ (κ / ((N - 1 : ℕ) : ℝ)) * (((N - 1 : ℕ) : ℝ) * (B - sgn * kuramotoVel θ i₀ t)) :=
                mul_le_mul_of_nonneg_left hsum_le (div_nonneg hκ hden_nonneg)
          _ ≤ κ * (B - sgn * kuramotoVel θ i₀ t) := by
                rcases eq_or_ne ((N - 1 : ℕ) : ℝ) 0 with hd | hd
                · rw [hd, div_zero, zero_mul]
                  exact mul_nonneg hκ hB_self
                · rw [← mul_assoc, div_mul_cancel₀ _ hd]
      have hgron := exp_gronwall_upper
        (g := fun t => sgn * kuramotoVel θ i₀ t)
        (g' := fun t => sgn * kuramotoVelDeriv G κ τMat θ i₀ t)
        ((hcont_Ici i₀).mono Set.Icc_subset_Ici_self)
        (fun t ht => ((hasDerivAt_kuramotoVel_of_maxDelay_lt hτ hsol i₀
          (lt_of_lt_of_le hT ht.1.le)).const_mul sgn))
        hderiv_ineq ⟨hs_ge_T, le_rfl⟩
      have hexp_pos : 0 < Real.exp (-κ * (s - T)) := Real.exp_pos _
      have hT_M₀ : sgn * kuramotoVel θ i₀ T ≤ B - ε := by
        dsimp only [B]
        linarith [hMT i₀]
      have hcontra : sgn * kuramotoVel θ i₀ s ≤ B - ε * Real.exp (-κ * (s - T)) := by
        have h1 : Real.exp (-κ * (s - T)) * (sgn * kuramotoVel θ i₀ T) ≤
            Real.exp (-κ * (s - T)) * (B - ε) :=
          mul_le_mul_of_nonneg_left hT_M₀ hexp_pos.le
        linarith
      have hstrict : B - ε * Real.exp (-κ * (s - T)) < B :=
        sub_lt_self B (mul_pos hε hexp_pos)
      exact not_le.mpr (hcontra.trans_lt hstrict) hi₀_ge
    · rw [Set.not_nonempty_iff_eq_empty] at hS
      intro i t ht
      by_contra! hge
      have hmem : t ∈ S := ⟨ht, i, hge⟩
      rw [hS] at hmem
      exact Set.notMem_empty t hmem
  intro i t ht
  exact le_of_forall_pos_lt_add fun ε hε => heps ε hε i t ht

/-- Unified velocity trapping on `[T - rad i, ∞)`: under `0 ≤ κ`, `maxDelay τMat < T`,
`0 ≤ rad j ≤ maxDelay τMat`, arc bound `τMat j k ≤ rad k` for `j ≠ k` with `G.Adj j k`, and
nonnegative cosine coupling `0 ≤ cos (θ_j(t - τ_{ij}) - θ_i(t))` for `t ≥ T`, every velocity
`ω_i(t)` remains inside `[windowMinVel θ rad T, windowMaxVel θ rad T]` for all
`t ≥ T - rad i`. -/
theorem vel_trapping_on_Icc {N : ℕ} {G : Digraph (Fin N)} {Ω : Fin N → ℝ} {κ : ℝ}
    {τMat : Fin N → Fin N → ℝ} (hτ : IsNonnegDelayMatrix τMat) {θ₀ θ : Fin N → ℝ → ℝ}
    (hsol : IsKuramotoSolution G Ω κ τMat θ₀ θ) (hκ : 0 ≤ κ)
    {rad : Fin N → ℝ} {T : ℝ} (hT : maxDelay τMat < T)
    (hrad_nn : ∀ j, 0 ≤ rad j) (hrad_le : ∀ j, rad j ≤ maxDelay τMat)
    (hrad_edge : ∀ j k, j ≠ k → G.Adj j k → τMat j k ≤ rad k)
    (hcos : ∀ t ≥ T, ∀ i j, 0 ≤ Real.cos (θ j (t - τMat i j) - θ i t)) (i : Fin N)
    {t : ℝ} (ht : T - rad i ≤ t) :
    windowMinVel θ rad T ≤ kuramotoVel θ i t ∧
      kuramotoVel θ i t ≤ windowMaxVel θ rad T := by
  rcases le_total t T with hleT | hgeT
  · exact ⟨windowMinVel_le_kuramotoVel hτ hsol hT hrad_le i ⟨ht, hleT⟩,
      kuramotoVel_le_windowMaxVel hτ hsol hT hrad_le i ⟨ht, hleT⟩⟩
  · have hT_mem : ∀ j : Fin N, T ∈ Set.Icc (T - rad j) T := fun j =>
      ⟨by linarith [hrad_nn j], le_rfl⟩
    have hup := vel_trapping_signed hτ hsol hκ hT hrad_edge hcos
      (sgn := 1) (M₀ := windowMaxVel θ rad T)
      (fun j s hs => by
        simpa only [one_mul] using kuramotoVel_le_windowMaxVel hτ hsol hT hrad_le j hs)
      (fun j => by
        simpa only [one_mul] using kuramotoVel_le_windowMaxVel hτ hsol hT hrad_le j (hT_mem j))
      i t hgeT
    have hlo := vel_trapping_signed hτ hsol hκ hT hrad_edge hcos
      (sgn := -1) (M₀ := -windowMinVel θ rad T)
      (fun j s hs => by
        simpa only [neg_mul, one_mul, neg_le_neg_iff] using
          windowMinVel_le_kuramotoVel hτ hsol hT hrad_le j hs)
      (fun j => by
        simpa only [neg_mul, one_mul, neg_le_neg_iff] using
          windowMinVel_le_kuramotoVel hτ hsol hT hrad_le j (hT_mem j))
      i t hgeT
    simp only [one_mul, neg_mul, neg_le_neg_iff] at hup hlo
    exact ⟨hlo, hup⟩

end Papers.arxiv_2406_01703
