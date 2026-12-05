module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Mustafa S. Abbas, Zahra Mobini, Hien Quoc
   Ngo, Michail Matthaiou, "Unicast-Multicast Cell-Free Massive MIMO: Gradient-Based Resource
   Allocation", arXiv:2410.03506 (v1), https://arxiv.org/abs/2410.03506v1. Original paper
   copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.Calculus.Deriv.Add
public import Mathlib.Analysis.Calculus.Deriv.Comp
public import Mathlib.Analysis.Calculus.Deriv.Inv
public import Mathlib.Analysis.Calculus.Deriv.Mul
public import Mathlib.Analysis.Calculus.Deriv.Pow
public import Mathlib.Analysis.SpecialFunctions.Log.Deriv
public import Papers.arxiv_2410_03506.OptDefs

/-!
# Partial Derivatives of Signal, SINR, and Penalty Terms

This module proves the coordinatewise `HasDerivAt` identities for the unicast and multicast
signal numerators, interference-plus-noise denominators, spectral efficiencies, QoS/binary/coupling
penalties, and cross-interference derivatives of `arXiv:2410.03506v1` under standard Lean axioms.

## Source correspondence

- `Globecom.tex`, lines 611–695 (`arXiv:2410.03506v1`): Equations (30)–(33), (36)–(38), and
  the unnumbered display at lines 683–689.
-/

public section

namespace Papers.arxiv_2410_03506

open scoped BigOperators

variable {N U M : Type*} {K : M → Type*}

/-! ### Coordinate-Update Calculus Primitives -/

/-- Derivative of a `Fintype` sum $\sum_{a \in \alpha} f(a, t)$ with respect to $t$. -/
private lemma hasDerivAt_fintype_sum {α : Type*} [Fintype α]
    (f : α → ℝ → ℝ) (f' : α → ℝ) (t₀ : ℝ) (hf : ∀ a : α, HasDerivAt (f a) (f' a) t₀) :
    HasDerivAt (fun t : ℝ ↦ ∑ a : α, f a t) (∑ a : α, f' a) t₀ :=
  HasDerivAt.fun_sum (u := Finset.univ) fun a _ ↦ hf a

/-- Single-coordinate derivative of a 1D sum $\sum_{a \in \alpha} g(a, v_a)$ at `n`. -/
private lemma hasDerivAt_sum_update1D {α : Type*} [Fintype α] [DecidableEq α]
    (v : α → ℝ) (n : α) (g : α → ℝ → ℝ) (g' : ℝ) (hg : HasDerivAt (g n) g' (v n)) :
    HasDerivAt (fun t : ℝ ↦ ∑ n' : α, g n' (Function.update v n t n')) g' (v n) := by
  have hsum : HasDerivAt (fun t : ℝ ↦ ∑ n' : α, g n' (Function.update v n t n'))
      (∑ n' : α, if n' = n then g' else 0) (v n) := by
    refine hasDerivAt_fintype_sum _ _ (v n) fun n' ↦ ?_
    by_cases h : n' = n
    · subst h; simp [hg]
    · have hconst : (fun t : ℝ ↦ g n' (Function.update v n t n')) = fun _ ↦ g n' (v n') := by
        ext t; simp [Function.update_of_ne h]
      simp only [h, ↓reduceIte, hconst]; exact hasDerivAt_const (v n) (g n' (v n'))
  exact hsum.congr_deriv (by simp)

/-- Single-coordinate derivative of a column sum $\sum_{n'} g(n', A_{n',i})$. -/
private lemma hasDerivAt_sum_update2D_col {α β : Type*}
    [Fintype α] [DecidableEq α] [DecidableEq β]
    (A : α → β → ℝ) (n : α) (u i : β) (g : α → ℝ → ℝ) (g' : ℝ)
    (hg : HasDerivAt (g n) g' (A n u)) :
    HasDerivAt (fun t : ℝ ↦ ∑ n' : α, g n' (update2D A n u t n' i))
      (if i = u then g' else 0) (A n u) := by
  by_cases hiu : i = u
  · subst hiu; simp only [↓reduceIte]
    have h_eq : (fun t : ℝ ↦ ∑ n' : α, g n' (update2D A n i t n' i)) =
        fun t : ℝ ↦ ∑ n' : α, g n' (Function.update (fun n'' ↦ A n'' i) n t n') := by
      ext t; refine Finset.sum_congr rfl fun n' _ ↦ ?_
      by_cases hn : n' = n <;> simp [update2D_apply, hn]
    rw [h_eq]; exact hasDerivAt_sum_update1D (fun n'' ↦ A n'' i) n g g' hg
  · simp only [hiu, ↓reduceIte]
    have hconst : (fun t : ℝ ↦ ∑ n' : α, g n' (update2D A n u t n' i)) =
        fun _ ↦ ∑ n' : α, g n' (A n' i) := by
      ext t; refine Finset.sum_congr rfl fun n' _ ↦ by rw [update2D_of_ne_right A n n' t hiu]
    rw [hconst]; exact hasDerivAt_const (A n u) _

/-- Single-coordinate derivative of a 2D sum $\sum_{u'} \sum_{n'} g(n', u', A_{n',u'})$. -/
private lemma hasDerivAt_double_sum_update2D {α β : Type*}
    [Fintype α] [Fintype β] [DecidableEq α] [DecidableEq β]
    (A : α → β → ℝ) (n : α) (u : β) (g : α → β → ℝ → ℝ) (g' : ℝ)
    (hg : HasDerivAt (g n u) g' (A n u)) :
    HasDerivAt (fun t : ℝ ↦ ∑ u' : β, ∑ n' : α, g n' u' (update2D A n u t n' u'))
      g' (A n u) := by
  have hsum : HasDerivAt (fun t : ℝ ↦ ∑ u' : β, ∑ n' : α, g n' u' (update2D A n u t n' u'))
      (∑ u' : β, if u' = u then g' else 0) (A n u) := by
    refine hasDerivAt_fintype_sum _ _ (A n u) fun u' ↦ ?_
    by_cases hu : u' = u
    · subst hu; simpa using hasDerivAt_sum_update2D_col A n u' u' (fun n' ↦ g n' u') g' hg
    · simp only [hu, ↓reduceIte]
      have hconst : (fun t : ℝ ↦ ∑ n' : α, g n' u' (update2D A n u t n' u')) =
          fun _ ↦ ∑ n' : α, g n' u' (A n' u') := by
        ext t; refine Finset.sum_congr rfl fun n' _ ↦ by rw [update2D_of_ne_right A n n' t hu]
      rw [hconst]; exact hasDerivAt_const (A n u) _
  exact hsum.congr_deriv (by simp)

/-- Derivative of $t \mapsto c - f(t)$. -/
private lemma hasDerivAt_const_sub {f : ℝ → ℝ} {f' t₀ : ℝ} (c : ℝ) (hf : HasDerivAt f f' t₀) :
    HasDerivAt (fun t : ℝ ↦ c - f t) (-f') t₀ :=
  ((hasDerivAt_const t₀ c).sub hf).congr_deriv (zero_sub f')

/-- The squared hinge function $x \mapsto (\max(0, x))^2$ is continuously differentiable on all of
$\mathbb{R}$ with derivative $2 \max(0, x_0)$ at every point $x_0 \in \mathbb{R}$. -/
lemma hasDerivAt_sq_max_zero (x₀ : ℝ) :
    HasDerivAt (fun x : ℝ ↦ (max 0 x) ^ 2) (2 * max 0 x₀) x₀ := by
  rcases lt_trichotomy x₀ 0 with hx | rfl | hx
  · rw [max_eq_left (le_of_lt hx), mul_zero]
    have h_ev : (fun x : ℝ ↦ (max 0 x) ^ 2) =ᶠ[nhds x₀] fun _ ↦ (0 : ℝ) := by
      filter_upwards [gt_mem_nhds hx] with x hx'; simp [max_eq_left (le_of_lt hx')]
    exact (hasDerivAt_const x₀ (0 : ℝ)).congr_of_eventuallyEq h_ev
  · rw [show 2 * max (0 : ℝ) 0 = 0 by simp, ← hasDerivWithinAt_univ,
      ← Set.Iic_union_Ici (a := (0 : ℝ))]
    refine HasDerivWithinAt.union ?_ ?_
    · refine (hasDerivWithinAt_const 0 (Set.Iic 0) (0 : ℝ)).congr (fun x hx ↦ ?_) (by simp)
      simp [max_eq_left hx]
    · have h_sq : HasDerivWithinAt (fun x : ℝ ↦ x ^ 2) 0 (Set.Ici 0) 0 :=
        ((hasDerivAt_pow 2 (0 : ℝ)).hasDerivWithinAt (s := Set.Ici 0)).congr_deriv (by ring)
      refine h_sq.congr (fun x hx ↦ ?_) (by simp); simp [max_eq_right hx]
  · rw [max_eq_right (le_of_lt hx)]
    have h_sq : HasDerivAt (fun x : ℝ ↦ x ^ 2) (2 * x₀) x₀ :=
      (hasDerivAt_pow 2 x₀).congr_deriv (by ring)
    have h_ev : (fun x : ℝ ↦ (max 0 x) ^ 2) =ᶠ[nhds x₀] fun x : ℝ ↦ x ^ 2 := by
      filter_upwards [lt_mem_nhds hx] with x hx'; simp [max_eq_right (le_of_lt hx')]
    exact h_sq.congr_of_eventuallyEq h_ev

/-- Chain rule for $(\max(0, f(t)))^2$. -/
private lemma hasDerivAt_sq_max_zero_comp {f : ℝ → ℝ} {f' t₀ : ℝ} (hf : HasDerivAt f f' t₀) :
    HasDerivAt (fun t : ℝ ↦ (max 0 (f t)) ^ 2) (2 * max 0 (f t₀) * f') t₀ :=
  (hasDerivAt_sq_max_zero (f t₀)).comp t₀ hf

/-- Derivative of a finite sum of squared hinge penalties $\sum_a (\max(0, c - f_a(t)))^2$. -/
private lemma hasDerivAt_sum_sq_max_sub {α : Type*} [Fintype α]
    (c : ℝ) (f : α → ℝ → ℝ) (f' : α → ℝ) (t₀ : ℝ) (hf : ∀ a : α, HasDerivAt (f a) (f' a) t₀) :
    HasDerivAt (fun t : ℝ ↦ ∑ a : α, (max 0 (c - f a t)) ^ 2)
      (-(∑ a : α, 2 * max 0 (c - f a t₀) * f' a)) t₀ := by
  refine (hasDerivAt_fintype_sum _ _ t₀ fun a ↦
    hasDerivAt_sq_max_zero_comp (hasDerivAt_const_sub c (hf a))).congr_deriv ?_
  simp [mul_neg, Finset.sum_neg_distrib]

/-- Quotient derivative identity for the spectral efficiency functional
$t \mapsto \frac{T - \tau}{T} \log_2\left(1 + \frac{U(t)}{V(t)}\right)$ (Equations (30) and
(36)). -/
lemma hasDerivAt_spectralEfficiency_div {U_fn V_fn : ℝ → ℝ} {dU dV t₀ : ℝ} (T τ : ℝ)
    (hU : HasDerivAt U_fn dU t₀) (hV : HasDerivAt V_fn dV t₀)
    (hU_nonneg : 0 ≤ U_fn t₀) (hV_pos : 0 < V_fn t₀) :
    HasDerivAt (fun t : ℝ ↦ spectralEfficiency T τ (U_fn t / V_fn t))
      ((T - τ) / (T * Real.log 2) *
        ((dU + dV) / (U_fn t₀ + V_fn t₀) - dV / V_fn t₀)) t₀ := by
  simp_rw [spectralEfficiency_def]
  have hV_ne : V_fn t₀ ≠ 0 := ne_of_gt hV_pos
  have hUV_ne : U_fn t₀ + V_fn t₀ ≠ 0 := ne_of_gt (add_pos_of_nonneg_of_pos hU_nonneg hV_pos)
  have h1_pos : 0 < 1 + U_fn t₀ / V_fn t₀ := by
    have : 0 ≤ U_fn t₀ / V_fn t₀ := div_nonneg hU_nonneg (le_of_lt hV_pos)
    linarith
  have h_quot : HasDerivAt (fun t : ℝ ↦ 1 + U_fn t / V_fn t)
      ((dU * V_fn t₀ - U_fn t₀ * dV) / (V_fn t₀) ^ 2) t₀ := (hU.div hV hV_ne).const_add 1
  have h_full : HasDerivAt (fun t : ℝ ↦ (T - τ) / T * (Real.log (1 + U_fn t / V_fn t) / Real.log 2))
      ((T - τ) / T *
        ((((dU * V_fn t₀ - U_fn t₀ * dV) / (V_fn t₀) ^ 2) / (1 + U_fn t₀ / V_fn t₀)) /
          Real.log 2)) t₀ :=
    (((h_quot.log (ne_of_gt h1_pos)).div_const (Real.log 2)).const_mul ((T - τ) / T))
  refine h_full.congr_deriv ?_
  have h_alg : ((dU * V_fn t₀ - U_fn t₀ * dV) / (V_fn t₀) ^ 2) / (1 + U_fn t₀ / V_fn t₀) =
      (dU + dV) / (U_fn t₀ + V_fn t₀) - dV / V_fn t₀ := by
    field_simp [hV_ne, hUV_ne]; ring
  rw [h_alg]; ring

/-! ### Closed-Form Partial Derivatives of SINR, SE, and Penalty Terms -/

/-- Non-negativity of the unicast signal power numerator $U_i(\boldsymbol{\theta}) \ge 0$. -/
lemma unicastSignalNum_nonneg [Fintype N] (p_dl L : ℝ) (γ θ : N → U → ℝ) (i : U) :
    0 ≤ unicastSignalNum p_dl L γ θ i := by
  rw [unicastSignalNum_def]; exact sq_nonneg _

/-- Non-negativity of the multicast signal power numerator $U_{i,k}(\boldsymbol{\theta}) \ge 0$.
-/
lemma multicastSignalNum_nonneg [Fintype N] (p_dl L : ℝ)
    (ξ : ∀ _n : N, ∀ m : M, K m → ℝ) (ζ θ_mc : N → M → ℝ) (i : M) (k : K i) :
    0 ≤ multicastSignalNum p_dl L ξ ζ θ_mc i k := by
  rw [multicastSignalNum_def]; exact sq_nonneg _

/-- Equation (31a) (`Globecom.tex`, lines 620–625): partial derivative of the unicast signal
numerator $U_i(\boldsymbol{\theta})$ with respect to $\theta_{n,u}$. -/
theorem hasDerivAt_unicastSignalNum [Fintype N] [DecidableEq N] [DecidableEq U]
    (p_dl L : ℝ) (γ θ : N → U → ℝ) (n : N) (u i : U) :
    HasDerivAt (fun t : ℝ ↦ unicastSignalNum p_dl L γ (update2D θ n u t) i)
      (partialUnicastSignalNum p_dl L γ θ n u i) (θ n u) := by
  simp_rw [unicastSignalNum_def]
  have h_col := hasDerivAt_sum_update2D_col θ n u i
    (fun n' x ↦ x * Real.sqrt (γ n' i)) (Real.sqrt (γ n i))
    (((hasDerivAt_id (θ n u)).mul_const (Real.sqrt (γ n i))).congr_deriv (one_mul _))
  have h_sq := (h_col.const_mul (Real.sqrt p_dl * L)).pow 2
  rw [update2D_self] at h_sq
  refine h_sq.congr_deriv ?_
  rw [partialUnicastSignalNum_def]
  by_cases hiu : i = u <;> simp [hiu]

/-- Equation (31b) (`Globecom.tex`, lines 626–630): partial derivative of the unicast
interference-plus-noise denominator $V_i(\boldsymbol{\theta})$ with respect to $\theta_{n,u}$. -/
theorem hasDerivAt_unicastInterfDenom [Fintype N] [Fintype U] [Fintype M]
    [DecidableEq N] [DecidableEq U]
    (p_dl L : ℝ) (β θ : N → U → ℝ) (θ_mc : N → M → ℝ) (n : N) (u i : U) :
    HasDerivAt (fun t : ℝ ↦ unicastInterfDenom p_dl L β (update2D θ n u t) θ_mc i)
      (partialUnicastInterfDenom p_dl L β θ n u i) (θ n u) := by
  simp_rw [unicastInterfDenom_def]
  have h_double := hasDerivAt_double_sum_update2D θ n u (fun n' _ x ↦ x ^ 2 * β n' i)
    (2 * θ n u * β n i) (((hasDerivAt_pow 2 (θ n u)).mul_const (β n i)).congr_deriv (by ring))
  refine (((h_double.const_mul (p_dl * L)).add_const
    (p_dl * L * ∑ m : M, ∑ n' : N, (θ_mc n' m) ^ 2 * β n' i)).add_const 1).congr_deriv ?_
  rw [partialUnicastInterfDenom_def]; ring

/-- Case-split form of `partialUnicastInterfDenom` matching the two branches in Equation (31b)
(`Globecom.tex`, lines 627–629). -/
lemma partialUnicastInterfDenom_eq_ite [DecidableEq U] (p_dl L : ℝ) (β θ : N → U → ℝ)
    (n : N) (u i : U) :
    partialUnicastInterfDenom p_dl L β θ n u i =
      if i = u then 2 * p_dl * L * θ n u * β n u else 2 * p_dl * L * θ n u * β n i := by
  rw [partialUnicastInterfDenom_def]
  by_cases h : i = u <;> simp [h]

/-- Equation (30) (`Globecom.tex`, lines 613–615): closed-form partial derivative of the unicast
spectral efficiency $\mathrm{SE}_i(\boldsymbol{\theta})$ with respect to $\theta_{n,u}$. -/
theorem hasDerivAt_unicastSETheta [Fintype N] [Fintype U] [Fintype M]
    [DecidableEq N] [DecidableEq U]
    (T τ p_dl L : ℝ) (β γ θ : N → U → ℝ) (θ_mc : N → M → ℝ) (n : N) (u i : U)
    (hV : 0 < unicastInterfDenom p_dl L β θ θ_mc i)
    (hU : 0 ≤ unicastSignalNum p_dl L γ θ i := unicastSignalNum_nonneg p_dl L γ θ i) :
    HasDerivAt (fun t : ℝ ↦ unicastSETheta T τ p_dl L β γ (update2D θ n u t) θ_mc i)
      (partialUnicastSE T τ p_dl L β γ θ θ_mc n u i) (θ n u) := by
  simp_rw [unicastSETheta_def, unicastSINRTheta_def]
  have h_div := hasDerivAt_spectralEfficiency_div T τ
    (hasDerivAt_unicastSignalNum p_dl L γ θ n u i)
    (hasDerivAt_unicastInterfDenom p_dl L β θ θ_mc n u i)
    (by simpa [update2D_self] using hU) (by simpa [update2D_self] using hV)
  rw [update2D_self, ← partialUnicastSE_def] at h_div
  exact h_div

/-- Equation (37a) (`Globecom.tex`, lines 668–672): partial derivative of the multicast signal
numerator $U_{i,k}(\boldsymbol{\theta})$ with respect to $\bar{\theta}_{n,m}$. -/
theorem hasDerivAt_multicastSignalNum [Fintype N] [DecidableEq N] [DecidableEq M]
    (p_dl L : ℝ) (ξ : ∀ _n : N, ∀ m : M, K m → ℝ) (ζ θ_mc : N → M → ℝ)
    (n : N) (m i : M) (k : K i) (hp_dl : 0 ≤ p_dl) :
    HasDerivAt (fun t : ℝ ↦ multicastSignalNum p_dl L ξ ζ (update2D θ_mc n m t) i k)
      (partialMulticastSignalNum p_dl L ξ ζ θ_mc n m i k) (θ_mc n m) := by
  simp_rw [multicastSignalNum_def]
  have h_col := hasDerivAt_sum_update2D_col θ_mc n m i
    (fun n' x ↦ x * (ξ n' i k / Real.sqrt (ζ n' i))) (ξ n i k / Real.sqrt (ζ n i))
    (((hasDerivAt_id (θ_mc n m)).mul_const
      (ξ n i k / Real.sqrt (ζ n i))).congr_deriv (one_mul _))
  have h_sq := (h_col.const_mul (Real.sqrt p_dl * L)).pow 2
  rw [update2D_self] at h_sq
  refine h_sq.congr_deriv ?_
  rw [partialMulticastSignalNum_def]
  by_cases him : i = m
  · subst him; simp only [↓reduceIte]
    have h_sqrt : Real.sqrt p_dl * Real.sqrt p_dl = p_dl := Real.mul_self_sqrt hp_dl
    calc
      2 * (Real.sqrt p_dl * L * ∑ n' : N, θ_mc n' i * (ξ n' i k / Real.sqrt (ζ n' i))) ^ (2 - 1) *
          (Real.sqrt p_dl * L * (ξ n i k / Real.sqrt (ζ n i)))
        = 2 * L ^ 2 * (Real.sqrt p_dl * Real.sqrt p_dl) *
            (∑ n' : N, θ_mc n' i * (ξ n' i k / Real.sqrt (ζ n' i))) *
            (ξ n i k / Real.sqrt (ζ n i)) := by ring
      _ = 2 * L ^ 2 * p_dl *
            (∑ n' : N, θ_mc n' i * (ξ n' i k / Real.sqrt (ζ n' i))) *
            (ξ n i k / Real.sqrt (ζ n i)) := by rw [h_sqrt]
  · simp [him]

/-- Equation (37b) (`Globecom.tex`, lines 673–677): partial derivative of the multicast
interference-plus-noise denominator $V_{i,k}(\boldsymbol{\theta})$ with respect to
$\bar{\theta}_{n,m}$. -/
theorem hasDerivAt_multicastInterfDenom [Fintype N] [Fintype U] [Fintype M]
    [DecidableEq N] [DecidableEq M]
    (p_dl L : ℝ) (lam_mc : ∀ _n : N, ∀ m : M, K m → ℝ)
    (θ : N → U → ℝ) (θ_mc : N → M → ℝ) (n : N) (m i : M) (k : K i) :
    HasDerivAt (fun t : ℝ ↦ multicastInterfDenom p_dl L lam_mc θ (update2D θ_mc n m t) i k)
      (partialMulticastInterfDenom p_dl L lam_mc θ_mc n m i k) (θ_mc n m) := by
  simp_rw [multicastInterfDenom_def]
  have h_double := hasDerivAt_double_sum_update2D θ_mc n m (fun n' _ x ↦ x ^ 2 * lam_mc n' i k)
    (2 * θ_mc n m * lam_mc n i k)
    (((hasDerivAt_pow 2 (θ_mc n m)).mul_const (lam_mc n i k)).congr_deriv (by ring))
  refine (((h_double.const_mul (p_dl * L)).add_const
    (p_dl * L * ∑ u : U, ∑ n' : N, (θ n' u) ^ 2 * lam_mc n' i k)).add_const 1).congr_deriv ?_
  rw [partialMulticastInterfDenom_def]; ring

/-- Equation (36) (`Globecom.tex`, lines 659–664): closed-form partial derivative of the multicast
spectral efficiency $\mathrm{SE}_{i,k}(\boldsymbol{\theta})$ with respect to
$\bar{\theta}_{n,m}$. -/
theorem hasDerivAt_multicastSETheta [Fintype N] [Fintype U] [Fintype M]
    [DecidableEq N] [DecidableEq M]
    (T τ p_dl L : ℝ) (lam_mc ξ : ∀ _n : N, ∀ m : M, K m → ℝ) (ζ : N → M → ℝ)
    (θ : N → U → ℝ) (θ_mc : N → M → ℝ) (n : N) (m i : M) (k : K i) (hp_dl : 0 ≤ p_dl)
    (hV : 0 < multicastInterfDenom p_dl L lam_mc θ θ_mc i k)
    (hU : 0 ≤ multicastSignalNum p_dl L ξ ζ θ_mc i k :=
      multicastSignalNum_nonneg p_dl L ξ ζ θ_mc i k) :
    HasDerivAt (fun t : ℝ ↦ multicastSETheta T τ p_dl L lam_mc ξ ζ θ (update2D θ_mc n m t) i k)
      (partialMulticastSE T τ p_dl L lam_mc ξ ζ θ θ_mc n m i k) (θ_mc n m) := by
  simp_rw [multicastSETheta_def, multicastSINRTheta_def]
  have h_div := hasDerivAt_spectralEfficiency_div T τ
    (hasDerivAt_multicastSignalNum p_dl L ξ ζ θ_mc n m i k hp_dl)
    (hasDerivAt_multicastInterfDenom p_dl L lam_mc θ θ_mc n m i k)
    (by simpa [update2D_self] using hU) (by simpa [update2D_self] using hV)
  rw [update2D_self, ← partialMulticastSE_def] at h_div
  exact h_div

/-- `Globecom.tex`, line 636: $\mathrm{SE}_i(\boldsymbol{\theta})$ is independent of the auxiliary
association variables $z_{n,u}$, so $\frac{\partial \mathrm{SE}_i}{\partial z_{n,u}} = 0$. -/
theorem hasDerivAt_unicastSETheta_by_z [Fintype N] [Fintype U] [Fintype M]
    (T τ p_dl L : ℝ) (β γ θ : N → U → ℝ) (θ_mc : N → M → ℝ) (z : N → U → ℝ) (n : N) (u i : U) :
    HasDerivAt (fun _t : ℝ ↦ unicastSETheta T τ p_dl L β γ θ θ_mc i) 0 (z n u) :=
  hasDerivAt_const (z n u) (unicastSETheta T τ p_dl L β γ θ θ_mc i)

/-- `Globecom.tex`, line 682: $\mathrm{SE}_{i,k}(\boldsymbol{\theta})$ is independent of the
auxiliary multicast association variables $\bar{z}_{n,m}$, so
$\frac{\partial \mathrm{SE}_{i,k}}{\partial \bar{z}_{n,m}} = 0$. -/
theorem hasDerivAt_multicastSETheta_by_z_mc [Fintype N] [Fintype U] [Fintype M]
    (T τ p_dl L : ℝ) (lam_mc ξ : ∀ _n : N, ∀ m : M, K m → ℝ) (ζ : N → M → ℝ)
    (θ : N → U → ℝ) (θ_mc z_mc : N → M → ℝ) (n : N) (m i : M) (k : K i) :
    HasDerivAt (fun _t : ℝ ↦ multicastSETheta T τ p_dl L lam_mc ξ ζ θ θ_mc i k) 0 (z_mc n m) :=
  hasDerivAt_const (z_mc n m) (multicastSETheta T τ p_dl L lam_mc ξ ζ θ θ_mc i k)

/-- Partial derivative of $C_{1,u}(\boldsymbol{\theta})$ with respect to $\theta_{n,u}$. -/
theorem hasDerivAt_penaltyC1Unicast_theta [Fintype N] [Fintype U] [Fintype M]
    [DecidableEq N] [DecidableEq U]
    (T τ p_dl L SE_QoS : ℝ) (β γ θ : N → U → ℝ) (θ_mc : N → M → ℝ) (n : N) (u : U)
    (hV : ∀ i : U, 0 < unicastInterfDenom p_dl L β θ θ_mc i) :
    HasDerivAt (fun t : ℝ ↦ penaltyC1Unicast T τ p_dl L SE_QoS β γ (update2D θ n u t) θ_mc)
      (-(∑ i : U, 2 * max 0 (SE_QoS - unicastSETheta T τ p_dl L β γ θ θ_mc i) *
          partialUnicastSE T τ p_dl L β γ θ θ_mc n u i)) (θ n u) := by
  simp_rw [penaltyC1Unicast_def]
  have h := hasDerivAt_sum_sq_max_sub SE_QoS
    (fun i t ↦ unicastSETheta T τ p_dl L β γ (update2D θ n u t) θ_mc i)
    (fun i ↦ partialUnicastSE T τ p_dl L β γ θ θ_mc n u i) (θ n u)
    (fun i ↦ hasDerivAt_unicastSETheta T τ p_dl L β γ θ θ_mc n u i (hV i))
  rw [update2D_self] at h; exact h

/-- Partial derivative of $C_{3,u}(\boldsymbol{\theta}, \mathbf{z})$ with respect to
$\theta_{n,u}$. -/
theorem hasDerivAt_penaltyC3Unicast_theta [Fintype N] [Fintype U] [DecidableEq N] [DecidableEq U]
    (θ z : N → U → ℝ) (n : N) (u : U) :
    HasDerivAt (fun t : ℝ ↦ penaltyC3Unicast (update2D θ n u t) z)
      (4 * max 0 ((θ n u) ^ 2 - (z n u) ^ 2) * θ n u) (θ n u) := by
  simp_rw [penaltyC3Unicast_def]
  have h_double : HasDerivAt
      (fun t : ℝ ↦ ∑ i : U, ∑ n' : N, (max 0 ((update2D θ n u t n' i) ^ 2 - (z n' i) ^ 2)) ^ 2)
      (4 * max 0 ((θ n u) ^ 2 - (z n u) ^ 2) * θ n u) (θ n u) := by
    refine hasDerivAt_double_sum_update2D θ n u
      (fun n' i x ↦ (max 0 (x ^ 2 - (z n' i) ^ 2)) ^ 2)
      (4 * max 0 ((θ n u) ^ 2 - (z n u) ^ 2) * θ n u) ?_
    have h_inner : HasDerivAt (fun x : ℝ ↦ x ^ 2 - (z n u) ^ 2) (2 * θ n u) (θ n u) :=
      ((hasDerivAt_pow 2 (θ n u)).sub_const ((z n u) ^ 2)).congr_deriv (by ring)
    exact (hasDerivAt_sq_max_zero_comp h_inner).congr_deriv (by ring)
  have h_eq :
      (fun t : ℝ ↦ ∑ i : U, ((max 0 (1 - ∑ n' : N, (z n' i) ^ 2)) ^ 2 +
        ∑ n' : N, (max 0 ((update2D θ n u t n' i) ^ 2 - (z n' i) ^ 2)) ^ 2)) =
      fun t : ℝ ↦ (∑ i : U, (max 0 (1 - ∑ n' : N, (z n' i) ^ 2)) ^ 2) +
        ∑ i : U, ∑ n' : N, (max 0 ((update2D θ n u t n' i) ^ 2 - (z n' i) ^ 2)) ^ 2 := by
    ext t; exact Finset.sum_add_distrib
  rw [h_eq]; exact h_double.const_add (∑ i : U, (max 0 (1 - ∑ n' : N, (z n' i) ^ 2)) ^ 2)

/-- Equation (32) (`Globecom.tex`, lines 638–640): closed-form partial derivative of the combined
unicast penalty $C_u(\boldsymbol{\vartheta})$ with respect to $\theta_{n,u}$. -/
theorem hasDerivAt_combinedPenaltyUnicast_theta [Fintype N] [Fintype U] [Fintype M]
    [DecidableEq N] [DecidableEq U]
    (T τ p_dl L SE_QoS μ₁ μ₂ μ₃ : ℝ) (β γ θ : N → U → ℝ) (θ_mc : N → M → ℝ)
    (z : N → U → ℝ) (n : N) (u : U)
    (hV : ∀ i : U, 0 < unicastInterfDenom p_dl L β θ θ_mc i) :
    HasDerivAt
      (fun t : ℝ ↦
        combinedPenaltyUnicast T τ p_dl L SE_QoS μ₁ μ₂ μ₃ β γ (update2D θ n u t) θ_mc z)
      (partialCombinedPenaltyUnicastTheta T τ p_dl L SE_QoS μ₁ μ₃ β γ θ θ_mc z n u) (θ n u) := by
  simp_rw [combinedPenaltyUnicast_def]
  have h1 := (hasDerivAt_penaltyC1Unicast_theta T τ p_dl L SE_QoS β γ θ θ_mc n u hV).const_mul μ₁
  have h2 := hasDerivAt_const (θ n u) (μ₂ * penaltyC2Unicast z)
  have h3 := (hasDerivAt_penaltyC3Unicast_theta θ z n u).const_mul μ₃
  refine ((h1.add h2).add h3).congr_deriv ?_
  rw [partialCombinedPenaltyUnicastTheta_def]
  ring

/-- Partial derivative of $C_{2,u}(\mathbf{z})$ with respect to $z_{n,u}$. -/
theorem hasDerivAt_penaltyC2Unicast_z [Fintype N] [Fintype U] [DecidableEq N] [DecidableEq U]
    (z : N → U → ℝ) (n : N) (u : U) :
    HasDerivAt (fun t : ℝ ↦ penaltyC2Unicast (update2D z n u t))
      (2 * z n u - 4 * (z n u) ^ 3) (z n u) := by
  simp_rw [penaltyC2Unicast_def]
  refine hasDerivAt_double_sum_update2D z n u (fun _ _ x ↦ x ^ 2 - x ^ 4)
    (2 * z n u - 4 * (z n u) ^ 3) ?_
  exact ((hasDerivAt_pow 2 (z n u)).congr_deriv (by ring)).sub
    ((hasDerivAt_pow 4 (z n u)).congr_deriv (by ring))

/-- Partial derivative of $C_{3,u}(\boldsymbol{\theta}, \mathbf{z})$ with respect to $z_{n,u}$. -/
theorem hasDerivAt_penaltyC3Unicast_z [Fintype N] [Fintype U] [DecidableEq N] [DecidableEq U]
    (θ z : N → U → ℝ) (n : N) (u : U) :
    HasDerivAt (fun t : ℝ ↦ penaltyC3Unicast θ (update2D z n u t))
      (-(4 * max 0 ((θ n u) ^ 2 - (z n u) ^ 2) * z n u) -
        4 * max 0 (1 - ∑ n' : N, (z n' u) ^ 2) * z n u) (z n u) := by
  simp_rw [penaltyC3Unicast_def]
  have h_eq :
      (fun t : ℝ ↦ ∑ i : U, ((max 0 (1 - ∑ n' : N, (update2D z n u t n' i) ^ 2)) ^ 2 +
        ∑ n' : N, (max 0 ((θ n' i) ^ 2 - (update2D z n u t n' i) ^ 2)) ^ 2)) =
      fun t : ℝ ↦ (∑ i : U, (max 0 (1 - ∑ n' : N, (update2D z n u t n' i) ^ 2)) ^ 2) +
        ∑ i : U, ∑ n' : N, (max 0 ((θ n' i) ^ 2 - (update2D z n u t n' i) ^ 2)) ^ 2 := by
    ext t; exact Finset.sum_add_distrib
  rw [h_eq]
  have h_first : HasDerivAt
      (fun t : ℝ ↦ ∑ i : U, (max 0 (1 - ∑ n' : N, (update2D z n u t n' i) ^ 2)) ^ 2)
      (-(4 * max 0 (1 - ∑ n' : N, (z n' u) ^ 2) * z n u)) (z n u) := by
    have h_s := hasDerivAt_sum_sq_max_sub 1
      (fun i t ↦ ∑ n' : N, (update2D z n u t n' i) ^ 2)
      (fun i ↦ if i = u then 2 * z n u else 0) (z n u)
      (fun i ↦ hasDerivAt_sum_update2D_col z n u i (fun _ x ↦ x ^ 2) (2 * z n u)
        ((hasDerivAt_pow 2 (z n u)).congr_deriv (by ring)))
    rw [update2D_self] at h_s
    refine h_s.congr_deriv ?_; simp; ring
  have h_second : HasDerivAt
      (fun t : ℝ ↦ ∑ i : U, ∑ n' : N, (max 0 ((θ n' i) ^ 2 - (update2D z n u t n' i) ^ 2)) ^ 2)
      (-(4 * max 0 ((θ n u) ^ 2 - (z n u) ^ 2) * z n u)) (z n u) := by
    refine hasDerivAt_double_sum_update2D z n u
      (fun n' i x ↦ (max 0 ((θ n' i) ^ 2 - x ^ 2)) ^ 2)
      (-(4 * max 0 ((θ n u) ^ 2 - (z n u) ^ 2) * z n u)) ?_
    have hp : HasDerivAt (fun x : ℝ ↦ x ^ 2) (2 * z n u) (z n u) :=
      (hasDerivAt_pow 2 (z n u)).congr_deriv (by ring)
    exact (hasDerivAt_sq_max_zero_comp
      (hasDerivAt_const_sub ((θ n u) ^ 2) hp)).congr_deriv (by ring)
  exact (h_first.add h_second).congr_deriv (by ring)

/-- Equation (33) (`Globecom.tex`, lines 643–645): closed-form partial derivative of the combined
unicast penalty $C_u(\boldsymbol{\vartheta})$ with respect to $z_{n,u}$ (with `\max` restored on
the middle term). -/
theorem hasDerivAt_combinedPenaltyUnicast_z [Fintype N] [Fintype U] [Fintype M]
    [DecidableEq N] [DecidableEq U]
    (T τ p_dl L SE_QoS μ₁ μ₂ μ₃ : ℝ) (β γ θ : N → U → ℝ) (θ_mc : N → M → ℝ)
    (z : N → U → ℝ) (n : N) (u : U) :
    HasDerivAt
      (fun t : ℝ ↦
        combinedPenaltyUnicast T τ p_dl L SE_QoS μ₁ μ₂ μ₃ β γ θ θ_mc (update2D z n u t))
      (partialCombinedPenaltyUnicastZ μ₂ μ₃ θ z n u) (z n u) := by
  simp_rw [combinedPenaltyUnicast_def]
  have h1 := hasDerivAt_const (z n u) (μ₁ * penaltyC1Unicast T τ p_dl L SE_QoS β γ θ θ_mc)
  have h2 := (hasDerivAt_penaltyC2Unicast_z z n u).const_mul μ₂
  have h3 := (hasDerivAt_penaltyC3Unicast_z θ z n u).const_mul μ₃
  refine ((h1.add h2).add h3).congr_deriv ?_
  rw [partialCombinedPenaltyUnicastZ_def]
  ring

/-- Partial derivative of $\bar{C}_{1,m}(\boldsymbol{\theta})$ with respect to
$\bar{\theta}_{n,m}$. -/
theorem hasDerivAt_penaltyC1Multicast_theta [Fintype N] [Fintype U] [Fintype M]
    [∀ m, Fintype (K m)] [DecidableEq N] [DecidableEq M]
    (T τ p_dl L SE_mc_QoS : ℝ) (lam_mc ξ : ∀ _n : N, ∀ m : M, K m → ℝ) (ζ : N → M → ℝ)
    (θ : N → U → ℝ) (θ_mc : N → M → ℝ) (n : N) (m : M) (hp_dl : 0 ≤ p_dl)
    (hV : ∀ i : M, ∀ k : K i, 0 < multicastInterfDenom p_dl L lam_mc θ θ_mc i k) :
    HasDerivAt
      (fun t : ℝ ↦ penaltyC1Multicast T τ p_dl L SE_mc_QoS lam_mc ξ ζ θ (update2D θ_mc n m t))
      (-(∑ i : M, ∑ k : K i,
          2 * max 0 (SE_mc_QoS - multicastSETheta T τ p_dl L lam_mc ξ ζ θ θ_mc i k) *
            partialMulticastSE T τ p_dl L lam_mc ξ ζ θ θ_mc n m i k)) (θ_mc n m) := by
  simp_rw [penaltyC1Multicast_def]
  have h_sum := hasDerivAt_fintype_sum _ _ (θ_mc n m) fun i ↦
    hasDerivAt_sum_sq_max_sub SE_mc_QoS
      (fun k t ↦ multicastSETheta T τ p_dl L lam_mc ξ ζ θ (update2D θ_mc n m t) i k)
      (fun k ↦ partialMulticastSE T τ p_dl L lam_mc ξ ζ θ θ_mc n m i k) (θ_mc n m)
      (fun k ↦ hasDerivAt_multicastSETheta T τ p_dl L lam_mc ξ ζ θ θ_mc n m i k hp_dl (hV i k))
  rw [update2D_self] at h_sum
  exact h_sum.congr_deriv (by simp [Finset.sum_neg_distrib])

/-- Unnumbered display (`Globecom.tex`, lines 683–689, immediately preceding Equation (38)):
closed-form partial derivative of $\bar{C}_m(\boldsymbol{\vartheta})$ with respect to
$\bar{\theta}_{n,m}$ (with $i \in \mathcal{M}$, $k \in \mathcal{K}_i$, and $\mathrm{SE}_{i,k}$). -/
theorem hasDerivAt_combinedPenaltyMulticast_theta [Fintype N] [Fintype U] [Fintype M]
    [∀ m, Fintype (K m)] [DecidableEq N] [DecidableEq M]
    (T τ p_dl L SE_mc_QoS μ₁ μ₂ μ₃ : ℝ) (lam_mc ξ : ∀ _n : N, ∀ m : M, K m → ℝ)
    (ζ : N → M → ℝ) (θ : N → U → ℝ) (θ_mc z_mc : N → M → ℝ) (n : N) (m : M) (hp_dl : 0 ≤ p_dl)
    (hV : ∀ i : M, ∀ k : K i, 0 < multicastInterfDenom p_dl L lam_mc θ θ_mc i k) :
    HasDerivAt
      (fun t : ℝ ↦
        combinedPenaltyMulticast T τ p_dl L SE_mc_QoS μ₁ μ₂ μ₃ lam_mc ξ ζ θ
          (update2D θ_mc n m t) z_mc)
      (partialCombinedPenaltyMulticastTheta T τ p_dl L SE_mc_QoS μ₁ μ₃ lam_mc ξ ζ θ
        θ_mc z_mc n m) (θ_mc n m) := by
  simp_rw [combinedPenaltyMulticast_def]
  have h1 :=
    (hasDerivAt_penaltyC1Multicast_theta T τ p_dl L SE_mc_QoS lam_mc ξ ζ θ θ_mc n m hp_dl
      hV).const_mul μ₁
  have h2 := hasDerivAt_const (θ_mc n m) (μ₂ * penaltyC2Multicast z_mc)
  have h3 := (hasDerivAt_penaltyC3Unicast_theta θ_mc z_mc n m).const_mul μ₃
  simp_rw [penaltyC3Multicast_def]
  simp_rw [← penaltyC3Unicast_def]
  refine ((h1.add h2).add h3).congr_deriv ?_
  rw [partialCombinedPenaltyMulticastTheta_def]
  ring

/-- Equation (38) (`Globecom.tex`, lines 691–695): closed-form partial derivative of the combined
multicast penalty $\bar{C}_m(\boldsymbol{\vartheta})$ with respect to $\bar{z}_{n,m}$ (with `\max`
restored on the middle term). -/
theorem hasDerivAt_combinedPenaltyMulticast_z [Fintype N] [Fintype U] [Fintype M]
    [∀ m, Fintype (K m)] [DecidableEq N] [DecidableEq M]
    (T τ p_dl L SE_mc_QoS μ₁ μ₂ μ₃ : ℝ) (lam_mc ξ : ∀ _n : N, ∀ m : M, K m → ℝ)
    (ζ : N → M → ℝ) (θ : N → U → ℝ) (θ_mc z_mc : N → M → ℝ) (n : N) (m : M) :
    HasDerivAt
      (fun t : ℝ ↦
        combinedPenaltyMulticast T τ p_dl L SE_mc_QoS μ₁ μ₂ μ₃ lam_mc ξ ζ θ θ_mc
          (update2D z_mc n m t))
      (partialCombinedPenaltyMulticastZ μ₂ μ₃ θ_mc z_mc n m) (z_mc n m) := by
  simp_rw [combinedPenaltyMulticast_def, penaltyC2Multicast_def, penaltyC3Multicast_def]
  simp_rw [← penaltyC2Unicast_def, ← penaltyC3Unicast_def]
  have h1 :=
    hasDerivAt_const (z_mc n m) (μ₁ * penaltyC1Multicast T τ p_dl L SE_mc_QoS lam_mc ξ ζ θ θ_mc)
  have h2 := (hasDerivAt_penaltyC2Unicast_z z_mc n m).const_mul μ₂
  have h3 := (hasDerivAt_penaltyC3Unicast_z θ_mc z_mc n m).const_mul μ₃
  refine ((h1.add h2).add h3).congr_deriv ?_
  rw [partialCombinedPenaltyMulticastZ_def]
  ring

/-! ### Cross-Interference Partial Derivatives -/

/-- Partial derivative of the multicast interference denominator $V_{i,k}(\boldsymbol{\theta})$
with respect to unicast power variable $\theta_{n,u}$. -/
theorem hasDerivAt_multicastInterfDenom_by_theta [Fintype N] [Fintype U] [Fintype M]
    [DecidableEq N] [DecidableEq U]
    (p_dl L : ℝ) (lam_mc : ∀ _n : N, ∀ m : M, K m → ℝ)
    (θ : N → U → ℝ) (θ_mc : N → M → ℝ) (n : N) (u : U) (i : M) (k : K i) :
    HasDerivAt (fun t : ℝ ↦ multicastInterfDenom p_dl L lam_mc (update2D θ n u t) θ_mc i k)
      (2 * p_dl * L * θ n u * lam_mc n i k) (θ n u) := by
  simp_rw [multicastInterfDenom_def]
  have h_double := hasDerivAt_double_sum_update2D θ n u (fun n' _ x ↦ x ^ 2 * lam_mc n' i k)
    (2 * θ n u * lam_mc n i k)
    (((hasDerivAt_pow 2 (θ n u)).mul_const (lam_mc n i k)).congr_deriv (by ring))
  exact (((h_double.const_mul (p_dl * L)).const_add
    (p_dl * L * ∑ m' : M, ∑ n' : N, (θ_mc n' m') ^ 2 * lam_mc n' i k)).add_const 1).congr_deriv
    (by ring)

/-- Cross-interference partial derivative
$\frac{\partial \mathrm{SE}_{i,k}(\boldsymbol{\theta})}{\partial \theta_{n,u}}$ induced by unicast
power $\theta_{n,u}$ in the denominator $V_{i,k}(\boldsymbol{\theta})$. -/
theorem hasDerivAt_multicastSETheta_by_theta [Fintype N] [Fintype U] [Fintype M]
    [DecidableEq N] [DecidableEq U]
    (T τ p_dl L : ℝ) (lam_mc ξ : ∀ _n : N, ∀ m : M, K m → ℝ) (ζ : N → M → ℝ)
    (θ : N → U → ℝ) (θ_mc : N → M → ℝ) (n : N) (u : U) (i : M) (k : K i)
    (hV : 0 < multicastInterfDenom p_dl L lam_mc θ θ_mc i k) :
    HasDerivAt (fun t : ℝ ↦ multicastSETheta T τ p_dl L lam_mc ξ ζ (update2D θ n u t) θ_mc i k)
      (partialMulticastSEByTheta T τ p_dl L lam_mc ξ ζ θ θ_mc n u i k) (θ n u) := by
  simp_rw [multicastSETheta_def, multicastSINRTheta_def]
  have h_div := hasDerivAt_spectralEfficiency_div T τ
    (hasDerivAt_const (θ n u) (multicastSignalNum p_dl L ξ ζ θ_mc i k))
    (hasDerivAt_multicastInterfDenom_by_theta p_dl L lam_mc θ θ_mc n u i k)
    (multicastSignalNum_nonneg p_dl L ξ ζ θ_mc i k) (by simpa [update2D_self] using hV)
  rw [update2D_self] at h_div
  refine h_div.congr_deriv ?_
  rw [partialMulticastSEByTheta_def]
  ring

/-- Partial derivative of the unicast interference denominator $V_i(\boldsymbol{\theta})$ with
respect to multicast power variable $\bar{\theta}_{n,m}$. -/
theorem hasDerivAt_unicastInterfDenom_by_theta_mc [Fintype N] [Fintype U] [Fintype M]
    [DecidableEq N] [DecidableEq M]
    (p_dl L : ℝ) (β θ : N → U → ℝ) (θ_mc : N → M → ℝ) (n : N) (m : M) (i : U) :
    HasDerivAt (fun t : ℝ ↦ unicastInterfDenom p_dl L β θ (update2D θ_mc n m t) i)
      (2 * p_dl * L * θ_mc n m * β n i) (θ_mc n m) := by
  simp_rw [unicastInterfDenom_def]
  have h_double := hasDerivAt_double_sum_update2D θ_mc n m (fun n' _ x ↦ x ^ 2 * β n' i)
    (2 * θ_mc n m * β n i)
    (((hasDerivAt_pow 2 (θ_mc n m)).mul_const (β n i)).congr_deriv (by ring))
  exact (((h_double.const_mul (p_dl * L)).const_add
    (p_dl * L * ∑ u' : U, ∑ n' : N, (θ n' u') ^ 2 * β n' i)).add_const 1).congr_deriv
    (by ring)

/-- Cross-interference partial derivative
$\frac{\partial \mathrm{SE}_i(\boldsymbol{\theta})}{\partial \bar{\theta}_{n,m}}$ induced by
multicast power $\bar{\theta}_{n,m}$ in the denominator $V_i(\boldsymbol{\theta})$. -/
theorem hasDerivAt_unicastSETheta_by_theta_mc [Fintype N] [Fintype U] [Fintype M]
    [DecidableEq N] [DecidableEq M]
    (T τ p_dl L : ℝ) (β γ θ : N → U → ℝ) (θ_mc : N → M → ℝ) (n : N) (m : M) (i : U)
    (hV : 0 < unicastInterfDenom p_dl L β θ θ_mc i) :
    HasDerivAt (fun t : ℝ ↦ unicastSETheta T τ p_dl L β γ θ (update2D θ_mc n m t) i)
      (partialUnicastSEByThetaMc T τ p_dl L β γ θ θ_mc n m i) (θ_mc n m) := by
  simp_rw [unicastSETheta_def, unicastSINRTheta_def]
  have h_div := hasDerivAt_spectralEfficiency_div T τ
    (hasDerivAt_const (θ_mc n m) (unicastSignalNum p_dl L γ θ i))
    (hasDerivAt_unicastInterfDenom_by_theta_mc p_dl L β θ θ_mc n m i)
    (unicastSignalNum_nonneg p_dl L γ θ i) (by simpa [update2D_self] using hV)
  rw [update2D_self] at h_div
  refine h_div.congr_deriv ?_
  rw [partialUnicastSEByThetaMc_def]
  ring

end Papers.arxiv_2410_03506

end
