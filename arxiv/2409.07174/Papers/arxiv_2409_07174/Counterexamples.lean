module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Sachin Bhalekar, Janardhan Chevala,
   Prashant M. Gade, "Dynamical Analysis Of Fractional Order Generalized Logistic Map",
   arXiv:2409.07174, https://arxiv.org/abs/2409.07174v1. Original paper copyright (c) 2024 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2409_07174.MapAndEquilibria
public import Papers.arxiv_2409_07174.Synchronization

/-!
# Counterexamples and Sharp Domain Obstructions for the Fractional Generalized Logistic Map

Formalizes genuine-carrier counterexamples and domain-obstruction theorems under standard Lean
axioms documenting the sharp hypothesis boundaries in S. Bhalekar, J. Chevala, and P. M. Gade,
*Dynamical Analysis Of Fractional Order Generalized Logistic Map* (`arXiv:2409.07174v1`,
`GLM-Arxiv.tex`).

## Main declarations

- `Papers.arxiv_2409_07174.wuBaleanu_H3_not_sync_on_unshifted_subinterval`,
  `Papers.arxiv_2409_07174.wuBaleanu_H3_counterexample`,
  `Papers.arxiv_2409_07174.wuBaleanu_H4_not_sync_on_unshifted_subinterval`: non-synchronization
  of Eqs. (7)–(8) across the unshifted subinterval $k \in (\mu - 1, \mu)$ for all
  $0 < \alpha \le 1$.
- `Papers.arxiv_2409_07174.glm_H2_not_global_sync_zero_right`,
  `Papers.arxiv_2409_07174.glm_H2_not_global_sync_example_6_2_params`,
  `Papers.arxiv_2409_07174.wuBaleanu_H4_not_global_sync`,
  `Papers.arxiv_2409_07174.glm_zero_right_H4_not_global_sync`: pole-free constant-error
  counterexamples to global synchronization under $H_2$ and $H_4$.
- `Papers.arxiv_2409_07174.glm_split_radical_obstruction_of_neg`,
  `Papers.arxiv_2409_07174.glm_split_radical_neg_mu_obstruction`: real-radicand and principal
  complex square-root obstructions for the split-radical formulas when $\mu < 0$ and
  $\Delta(\mu, r) > 0$.

## Source correspondence

- `GLM-Arxiv.tex:397–401, 406`: `wuBaleanu_H3_not_sync_on_unshifted_subinterval`,
  `wuBaleanu_H3_counterexample`, and `wuBaleanu_H4_not_sync_on_unshifted_subinterval`.
- `GLM-Arxiv.tex:356–358, 400–401, 426–428`: `glm_H2_not_global_sync_zero_right`,
  `glm_H2_not_global_sync_example_6_2_params`, `wuBaleanu_H4_not_global_sync`, and
  `glm_zero_right_H4_not_global_sync`.
- `GLM-Arxiv.tex:134–135, 148–149, 172–173, 486–488`: `glm_split_radical_obstruction_of_neg` and
  `glm_split_radical_neg_mu_obstruction`.

## Formalization Notes

Provides the compiling counterexamples referenced in `README.md#formalization-notes` for
`arXiv:2409.07174v1`, verified on genuine pole-free fractional Volterra and Caputo trajectories.
-/

@[expose] public section

namespace Papers.arxiv_2409_07174

open DiscreteFractional Dynamics Filter
open scoped Topology

/-! ### Private Trajectory and Limit Helpers -/

section PrivateHelpers

private lemma not_tendsto_zero_of_abs_ge {e : ℕ → ℝ} {c : ℝ} (hc : 0 < c)
    (he : ∀ t : ℕ, c ≤ |e t|) : ¬ Tendsto e atTop (𝓝 0) := by
  intro htend
  obtain ⟨T, hT⟩ := Metric.tendsto_atTop.mp htend c hc
  have hlt := hT T le_rfl
  rw [Real.dist_eq, sub_zero] at hlt
  linarith [he T]

private lemma not_isSynchronized_of_const_ne_zero {x y : ℕ → ℝ} {c : ℝ} (hc : c ≠ 0)
    (he : ∀ t : ℕ, syncError x y t = c) : ¬ IsSynchronized x y := by
  rw [isSynchronized_iff]
  exact not_tendsto_zero_of_abs_ge (abs_pos.mpr hc) fun t ↦ by rw [he t]

private lemma one_le_linearVolterraOrbit_of_one_le {α a : ℝ} (h0 : 0 < α) (ha : 1 ≤ a) (t : ℕ) :
    1 ≤ linearVolterraOrbit α a 1 t := by
  induction t using Nat.strong_induction_on with
  | ind t ih =>
    cases t with
    | zero => rw [linearVolterraOrbit_zero]
    | succ t =>
      rw [linearVolterraOrbit_succ]
      have hsum : 0 ≤ ∑ j ∈ Finset.range (t + 1),
          fracKernel α (t - j) * ((a - 1) * linearVolterraOrbit α a 1 j) :=
        Finset.sum_nonneg fun j hj ↦ mul_nonneg (fracKernel_nonneg h0 (t - j))
          (mul_nonneg (by linarith) (by linarith [ih j (Finset.mem_range.mp hj)]))
      linarith

private lemma syncError_wuBaleanu_volterra_eq_local {α μ : ℝ} {H : ℝ → ℝ → ℝ} {x y : ℕ → ℝ}
    (hx : wuBaleanuMasterSol α μ x) (hy : wuBaleanuSlaveSol α μ H x y) (t : ℕ) :
    syncError x y t = syncError x y 0 + ∑ j ∈ Finset.Icc 1 t, fracKernel α (t - j) *
      (μ * x (j - 1) * (1 - x (j - 1)) - μ * y (j - 1) * (1 - y (j - 1)) -
        H (x (j - 1)) (y (j - 1))) := by
  have hxt := (wuBaleanuMasterSol_def α μ x ▸ hx) t
  have hyt := (wuBaleanuSlaveSol_def α μ H x y ▸ hy) t
  rw [syncError_apply, syncError_apply, hxt, hyt,
    show (x 0 + ∑ j ∈ Finset.Icc 1 t,
          fracKernel α (t - j) * (μ * x (j - 1) * (1 - x (j - 1)))) -
        (y 0 + ∑ j ∈ Finset.Icc 1 t, fracKernel α (t - j) *
          (μ * y (j - 1) * (1 - y (j - 1)) + H (x (j - 1)) (y (j - 1)))) =
      (x 0 - y 0) +
        (∑ j ∈ Finset.Icc 1 t, fracKernel α (t - j) * (μ * x (j - 1) * (1 - x (j - 1))) -
          ∑ j ∈ Finset.Icc 1 t, fracKernel α (t - j) *
            (μ * y (j - 1) * (1 - y (j - 1)) + H (x (j - 1)) (y (j - 1)))) by ring,
    ← Finset.sum_sub_distrib]
  congr 1; refine Finset.sum_congr rfl fun j _ ↦ ?_; rw [← mul_sub]; congr 1; ring

private lemma wuBaleanuMasterOrbit_zero_init (α μ : ℝ) :
    wuBaleanuMasterOrbit α μ 0 = fun _ ↦ 0 :=
  ((wuBaleanuMasterSol_iff_eq_orbit (α := α) (μ := μ) (x := fun _ ↦ 0)).mp
    (by rw [wuBaleanuMasterSol_def]; intro t; simp)).symm

private lemma volterraMapOrbit_glmMap_zero_init (α μ r : ℝ) :
    volterraMapOrbit α (glmMap μ r) 0 = fun _ ↦ 0 := by
  ext t; simpa using volterraMapOrbit_of_isEquilibrium (α := α) (isEquilibrium_glmEq1 μ r) t

private lemma glmSlaveOrbit_eq_const_of_step_zero {α μ r : ℝ} {H : ℝ → ℝ → ℝ}
    {x : ℕ → ℝ} {y₀ : ℝ} (hstep : ∀ j : ℕ, glmMap μ r y₀ - y₀ + H (x j) y₀ = 0) :
    glmSlaveOrbit α μ r H x y₀ = fun _ ↦ y₀ := by
  refine ((glmSlaveSol_iff_eq_glmSlaveOrbit (α := α) (μ := μ) (r := r) (H := H)
    (x := x) (y := fun _ ↦ y₀)).mp ?_).symm
  rw [glmSlaveSol_def]; intro t
  rw [Finset.sum_eq_zero fun j _ ↦ by rw [hstep (j - 1), mul_zero], add_zero]

private lemma wuBaleanuSlaveOrbit_eq_const_of_step_zero {α μ : ℝ} {H : ℝ → ℝ → ℝ}
    {x : ℕ → ℝ} {y₀ : ℝ} (hstep : ∀ j : ℕ, μ * y₀ * (1 - y₀) + H (x j) y₀ = 0) :
    wuBaleanuSlaveOrbit α μ H x y₀ = fun _ ↦ y₀ := by
  refine ((wuBaleanuSlaveSol_iff_eq_orbit (α := α) (μ := μ) (H := H)
    (x := x) (y := fun _ ↦ y₀)).mp ?_).symm
  rw [wuBaleanuSlaveSol_def]; intro t
  rw [Finset.sum_eq_zero fun j _ ↦ by rw [hstep (j - 1), mul_zero], add_zero]

private lemma wuBaleanuMasterOrbit_caputo {α μ x₀ : ℝ} (h0 : 0 < α) (h1 : α ≤ 1) :
    ∀ n : ℕ, caputoDiff α (wuBaleanuMasterOrbit α μ x₀) n =
      μ * wuBaleanuMasterOrbit α μ x₀ n * (1 - wuBaleanuMasterOrbit α μ x₀ n) := by
  have hsol := wuBaleanuMasterSol_wuBaleanuMasterOrbit α μ x₀
  rw [wuBaleanuMasterSol_def] at hsol
  exact (caputoDiff_eq_iff_volterra_forcing h0 h1 (wuBaleanuMasterOrbit α μ x₀)
    (fun n ↦ μ * wuBaleanuMasterOrbit α μ x₀ n * (1 - wuBaleanuMasterOrbit α μ x₀ n))).mpr hsol

private lemma wuBaleanuSlaveOrbit_caputo {α μ : ℝ} (h0 : 0 < α) (h1 : α ≤ 1)
    (H : ℝ → ℝ → ℝ) (x : ℕ → ℝ) (y₀ : ℝ) :
    ∀ n : ℕ, caputoDiff α (wuBaleanuSlaveOrbit α μ H x y₀) n =
      μ * wuBaleanuSlaveOrbit α μ H x y₀ n * (1 - wuBaleanuSlaveOrbit α μ H x y₀ n) +
        H (x n) (wuBaleanuSlaveOrbit α μ H x y₀ n) := by
  have hsol := wuBaleanuSlaveSol_wuBaleanuSlaveOrbit α μ H x y₀
  rw [wuBaleanuSlaveSol_def] at hsol
  exact (caputoDiff_eq_iff_volterra_forcing h0 h1 (wuBaleanuSlaveOrbit α μ H x y₀)
    (fun n ↦ μ * wuBaleanuSlaveOrbit α μ H x y₀ n * (1 - wuBaleanuSlaveOrbit α μ H x y₀ n) +
      H (x n) (wuBaleanuSlaveOrbit α μ H x y₀ n))).mpr hsol

private lemma glmSlaveOrbit_caputo {α μ r : ℝ} (h0 : 0 < α) (h1 : α ≤ 1)
    (H : ℝ → ℝ → ℝ) (x : ℕ → ℝ) (y₀ : ℝ) :
    ∀ n : ℕ, caputoDiff α (glmSlaveOrbit α μ r H x y₀) n =
      glmMap μ r (glmSlaveOrbit α μ r H x y₀ n) - glmSlaveOrbit α μ r H x y₀ n +
        H (x n) (glmSlaveOrbit α μ r H x y₀ n) := by
  have hsol := glmSlaveSol_glmSlaveOrbit α μ r H x y₀
  rw [glmSlaveSol_def] at hsol
  exact (caputoDiff_eq_iff_volterra_forcing h0 h1 (glmSlaveOrbit α μ r H x y₀)
    (fun n ↦ glmMap μ r (glmSlaveOrbit α μ r H x y₀ n) - glmSlaveOrbit α μ r H x y₀ n +
      H (x n) (glmSlaveOrbit α μ r H x y₀ n))).mpr hsol

end PrivateHelpers

/-! ### Unshifted Gain Subinterval Counterexamples for the Wu–Baleanu System -/

section UnshiftedGainSubinterval

/-- On the nonempty subinterval $k \in (\mu - 1, \mu) \subset (\mu - 1, \mu - 1 + 2^\alpha)$,
for every fractional or integer order $0 < \alpha \le 1$ and any distinct initial states
$x_0 \neq y_0$, the Wu–Baleanu master–slave trajectories under `glmControllerH3 μ k` satisfy
the Caputo difference equations of order $\alpha$ while $|E(t)| \ge |x_0 - y_0| > 0$ for all
$t \in \mathbb{N}$, so synchronization fails. -/
theorem wuBaleanu_H3_not_sync_on_unshifted_subinterval {α μ k x₀ y₀ : ℝ}
    (h0 : 0 < α) (h1 : α ≤ 1) (hklo : μ - 1 < k) (hkhi : k < μ) (hxy : x₀ ≠ y₀) :
    let x := wuBaleanuMasterOrbit α μ x₀
    let y := wuBaleanuSlaveOrbit α μ (glmControllerH3 μ k) x y₀
    k ∈ Set.Ioo (μ - 1) (μ - 1 + (2 : ℝ) ^ α) ∧
      (∀ n : ℕ, caputoDiff α x n = μ * x n * (1 - x n)) ∧
      (∀ n : ℕ, caputoDiff α y n = μ * y n * (1 - y n) + glmControllerH3 μ k (x n) (y n)) ∧
      0 < |x₀ - y₀| ∧ (∀ t : ℕ, |x₀ - y₀| ≤ |syncError x y t|) ∧ ¬ IsSynchronized x y := by
  dsimp only
  set x := wuBaleanuMasterOrbit α μ x₀
  set y := wuBaleanuSlaveOrbit α μ (glmControllerH3 μ k) x y₀
  have h2pow : (1 : ℝ) < (2 : ℝ) ^ α := Real.one_lt_rpow (by norm_num) h0
  have habs_pos : 0 < |x₀ - y₀| := abs_pos.mpr (sub_ne_zero.mpr hxy)
  have hlin : linearVolterraSol α (1 + μ - k) (syncError x y) := by
    refine linearVolterraSol_iff_forall_eq.mpr fun t ↦ ?_
    rw [syncError_wuBaleanu_volterra_eq_local
      (wuBaleanuMasterSol_wuBaleanuMasterOrbit α μ x₀)
      (wuBaleanuSlaveSol_wuBaleanuSlaveOrbit α μ (glmControllerH3 μ k) x y₀) t]
    congr 1; refine Finset.sum_congr rfl fun j _ ↦ ?_; congr 1
    rw [glmControllerH3_apply, syncError_apply]; ring
  have herr_eq : syncError x y = linearVolterraOrbit α (1 + μ - k) (x₀ - y₀) := by
    have h := linearVolterraSol_iff_eq.mp hlin
    have hx0 : x 0 = x₀ := wuBaleanuMasterOrbit_zero α μ x₀
    have hy0 : y 0 = y₀ := wuBaleanuSlaveOrbit_zero α μ (glmControllerH3 μ k) x y₀
    rwa [syncError_apply, hx0, hy0] at h
  have hge : ∀ t : ℕ, |x₀ - y₀| ≤ |syncError x y t| := fun t ↦ by
    have h1_le := one_le_linearVolterraOrbit_of_one_le h0 (a := 1 + μ - k) (by linarith) t
    rw [herr_eq, linearVolterraOrbit_eq_mul_self, abs_mul,
      abs_of_nonneg (by linarith : 0 ≤ linearVolterraOrbit α (1 + μ - k) 1 t)]
    exact le_mul_of_one_le_right (abs_nonneg _) h1_le
  exact ⟨⟨hklo, by linarith⟩, wuBaleanuMasterOrbit_caputo h0 h1,
    wuBaleanuSlaveOrbit_caputo h0 h1 (glmControllerH3 μ k) x y₀, habs_pos, hge,
    isSynchronized_iff.not.mpr (not_tendsto_zero_of_abs_ge habs_pos hge)⟩

/-- Concrete fractional ($\alpha = 1 / 2$) and integer ($\alpha = 1$) counterexamples for the
Wu–Baleanu master–slave system under `glmControllerH3` at $\mu = p = 2$, $k = 3 / 2$,
$x_0 = 1 / 4$, and $y_0 = 1 / 2$. -/
theorem wuBaleanu_H3_counterexample :
    ((3 / 2 : ℝ) ∈ Set.Ioo (2 - 1) (2 - 1 + (2 : ℝ) ^ (1 / 2 : ℝ)) ∧
      ¬ IsSynchronized (wuBaleanuMasterOrbit (1 / 2) 2 (1 / 4))
        (wuBaleanuSlaveOrbit (1 / 2) 2 (glmControllerH3 2 (3 / 2))
          (wuBaleanuMasterOrbit (1 / 2) 2 (1 / 4)) (1 / 2))) ∧
    ((3 / 2 : ℝ) ∈ Set.Ioo (2 - 1) (2 - 1 + (2 : ℝ) ^ (1 : ℝ)) ∧
      ¬ IsSynchronized (wuBaleanuMasterOrbit 1 2 (1 / 4))
        (wuBaleanuSlaveOrbit 1 2 (glmControllerH3 2 (3 / 2))
          (wuBaleanuMasterOrbit 1 2 (1 / 4)) (1 / 2))) := by
  have hhalf := wuBaleanu_H3_not_sync_on_unshifted_subinterval (α := 1 / 2) (μ := 2)
    (k := 3 / 2) (x₀ := 1 / 4) (y₀ := 1 / 2) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num)
  have hone := wuBaleanu_H3_not_sync_on_unshifted_subinterval (α := 1) (μ := 2)
    (k := 3 / 2) (x₀ := 1 / 4) (y₀ := 1 / 2) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num)
  exact ⟨⟨hhalf.1, hhalf.2.2.2.2.2⟩, ⟨hone.1, hone.2.2.2.2.2⟩⟩

/-- On the subinterval $k \in (\mu - 1, \mu) \subset (\mu - 1, \mu - 1 + 2^\alpha)$ with $\mu > 0$
and $0 < \alpha \le 1$, for $x_0 = 0$ and any negative initial slave state $y_0 < 0$ (including
arbitrarily small $|x_0 - y_0| = -y_0 > 0$), the Wu–Baleanu synchronization error under
`glmControllerH4 μ k` satisfies $E(t) \ge -y_0 > 0$ for all $t \in \mathbb{N}$, refuting both
global and local synchronization on $(\mu - 1, \mu)$. -/
theorem wuBaleanu_H4_not_sync_on_unshifted_subinterval {α μ k y₀ : ℝ}
    (h0 : 0 < α) (h1 : α ≤ 1) (hμ : 0 < μ) (hklo : μ - 1 < k) (hkhi : k < μ) (hy₀ : y₀ < 0) :
    let x := wuBaleanuMasterOrbit α μ 0
    let y := wuBaleanuSlaveOrbit α μ (glmControllerH4 μ k) x y₀
    k ∈ Set.Ioo (μ - 1) (μ - 1 + (2 : ℝ) ^ α) ∧ x = (fun _ ↦ 0) ∧
      (∀ n : ℕ, caputoDiff α x n = μ * x n * (1 - x n)) ∧
      (∀ n : ℕ, caputoDiff α y n = μ * y n * (1 - y n) + glmControllerH4 μ k (x n) (y n)) ∧
      0 < -y₀ ∧ (∀ t : ℕ, -y₀ ≤ syncError x y t) ∧ ¬ IsSynchronized x y := by
  dsimp only
  set x := wuBaleanuMasterOrbit α μ 0
  set y := wuBaleanuSlaveOrbit α μ (glmControllerH4 μ k) x y₀
  have h2pow : (1 : ℝ) < (2 : ℝ) ^ α := Real.one_lt_rpow (by norm_num) h0
  have herr_volterra : ∀ t : ℕ, syncError x y t = -y₀ + ∑ j ∈ Finset.Icc 1 t,
      fracKernel α (t - j) *
        ((μ - k) * syncError x y (j - 1) + μ * syncError x y (j - 1) ^ 2) := fun t ↦ by
    rw [syncError_wuBaleanu_volterra_eq_local
      (wuBaleanuMasterSol_wuBaleanuMasterOrbit α μ 0)
      (wuBaleanuSlaveSol_wuBaleanuSlaveOrbit α μ (glmControllerH4 μ k) x y₀) t,
      syncError_apply, wuBaleanuMasterOrbit_zero, wuBaleanuSlaveOrbit_zero, zero_sub]
    congr 1; refine Finset.sum_congr rfl fun j _ ↦ ?_; congr 1
    rw [glmControllerH4_apply, syncError_apply]; ring
  have hge : ∀ t : ℕ, -y₀ ≤ syncError x y t := fun t ↦ by
    induction t using Nat.strong_induction_on with
    | ind t ih =>
      rw [herr_volterra t]
      have hsum : 0 ≤ ∑ j ∈ Finset.Icc 1 t, fracKernel α (t - j) *
          ((μ - k) * syncError x y (j - 1) + μ * syncError x y (j - 1) ^ 2) := by
        refine Finset.sum_nonneg fun j hj ↦ ?_
        have hj_lt : j - 1 < t := by have := Finset.mem_Icc.mp hj; omega
        have hj_pos : 0 < syncError x y (j - 1) := lt_of_lt_of_le (neg_pos.mpr hy₀) (ih _ hj_lt)
        exact mul_nonneg (fracKernel_nonneg h0 (t - j))
          (add_nonneg (mul_nonneg (by linarith) hj_pos.le) (by positivity))
      linarith
  exact ⟨⟨hklo, by linarith⟩, wuBaleanuMasterOrbit_zero_init α μ,
    wuBaleanuMasterOrbit_caputo h0 h1, wuBaleanuSlaveOrbit_caputo h0 h1 (glmControllerH4 μ k) x y₀,
    neg_pos.mpr hy₀, hge, isSynchronized_iff.not.mpr
      (not_tendsto_zero_of_abs_ge (neg_pos.mpr hy₀) fun t ↦ (hge t).trans (le_abs_self _))⟩

end UnshiftedGainSubinterval

/-! ### Non-Global Synchronization Counterexamples for Controllers $H_2$ and $H_4$ -/

section NonGlobalSynchronization

/-- At $r = 0$, for every $0 < \alpha \le 1$, $\mu \neq 0$, and $k \in (-1, -1 + 2^\alpha)$,
initializing at $x_0 = 0$ and $y_0 = -(k + 1) / \mu \neq 0$ produces pole-free constant
trajectories $x \equiv 0$ and $y \equiv y_0$ under `glmControllerH2 μ 0 μ k` with constant
nonzero error $(k + 1) / \mu \neq 0$, showing synchronization under $H_2$ is strictly local. -/
theorem glm_H2_not_global_sync_zero_right {α μ k : ℝ}
    (h0 : 0 < α) (h1 : α ≤ 1) (hμ : μ ≠ 0) (hklo : -1 < k) (hkhi : k < -1 + (2 : ℝ) ^ α) :
    let y₀ := -(k + 1) / μ
    let x := volterraMapOrbit α (glmMap μ 0) 0
    let y := glmSlaveOrbit α μ 0 (glmControllerH2 μ 0 μ k) x y₀
    k ∈ Set.Ioo (-1) (-1 + (2 : ℝ) ^ α) ∧ y₀ ≠ 0 ∧ x = (fun _ ↦ 0) ∧ y = (fun _ ↦ y₀) ∧
      (∀ n : ℕ, caputoDiff α x n = glmMap μ 0 (x n) - x n) ∧
      (∀ n : ℕ, caputoDiff α y n =
        glmMap μ 0 (y n) - y n + glmControllerH2 μ 0 μ k (x n) (y n)) ∧
      (∀ t : ℕ, glmDenom μ 0 (x t) = 1 ∧ glmDenom μ 0 (y t) = 1) ∧
      (∀ t : ℕ, syncError x y t = (k + 1) / μ) ∧ (k + 1) / μ ≠ 0 ∧ ¬ IsSynchronized x y := by
  dsimp only
  set y₀ : ℝ := -(k + 1) / μ
  set x := volterraMapOrbit α (glmMap μ 0) 0
  set y := glmSlaveOrbit α μ 0 (glmControllerH2 μ 0 μ k) x y₀
  have hk1_ne : k + 1 ≠ 0 := by linarith
  have herr_ne : (k + 1) / μ ≠ 0 := div_ne_zero hk1_ne hμ
  have hx_eq : x = fun _ ↦ 0 := volterraMapOrbit_glmMap_zero_init α μ 0
  have hy_eq : y = fun _ ↦ y₀ := glmSlaveOrbit_eq_const_of_step_zero fun j ↦ by
    rw [congrFun hx_eq j, glmMap_eq_formula, glmControllerH2_apply]
    simp only [zero_mul, add_zero, div_one, mul_one]; dsimp [y₀]; field_simp [hμ]; ring
  have herr : ∀ t : ℕ, syncError x y t = (k + 1) / μ := fun t ↦ by
    rw [syncError_apply, congrFun hx_eq t, congrFun hy_eq t]; dsimp [y₀]; ring
  exact ⟨⟨hklo, hkhi⟩, div_ne_zero (neg_ne_zero.mpr hk1_ne) hμ, hx_eq, hy_eq,
    (glm_caputoDiff_iff_volterraMapSol h0 h1 μ 0 x).mpr
      (volterraMapSol_volterraMapOrbit α (glmMap μ 0) 0),
    glmSlaveOrbit_caputo h0 h1 (glmControllerH2 μ 0 μ k) x y₀,
    fun t ↦ ⟨glmDenom_zero_right μ (x t), glmDenom_zero_right μ (y t)⟩,
    herr, herr_ne, not_isSynchronized_of_const_ne_zero herr_ne herr⟩

private lemma example62_quad_consequences {c : ℝ} (hquad : 133 * c ^ 2 - 209 * c + 10 = 0) :
    c ≠ 0 ∧ glmDenom (-19 / 5) (7 / 2) c ≠ 0 ∧
      glmMap (-19 / 5) (7 / 2) c - c +
        glmControllerH2 (-19 / 5) (7 / 2) (-19 / 5) (-1 / 2) 0 c = 0 := by
  have hc_ne : c ≠ 0 := fun hz ↦ by rw [hz] at hquad; norm_num at hquad
  have hden_eq : glmDenom (-19 / 5) (7 / 2) c = (38 / 5) * c := by
    rw [glmDenom_eq_expanded]; linear_combination hquad / 10
  refine ⟨hc_ne, by rw [hden_eq]; exact mul_ne_zero (by norm_num) hc_ne, ?_⟩
  rw [glmMap_apply, Dynamics.logisticMap_apply, glmControllerH2_apply,
    ← glmDenom_eq_expanded, ← glmDenom_eq_expanded, glmDenom_at_zero, hden_eq]
  field_simp [hc_ne]; ring

/-- Nonzero-$r$ pole-free counterexample to global synchronization under `glmControllerH2` at the
exact parameter tuple $\alpha = 1 / 5$, $\mu = p = -19 / 5$, $r = 7 / 2$, $k = -1 / 2$: with
$x_0 = 0$ and $y_0 = (209 - \sqrt{38361}) / 266 \neq 0$, both master $x \equiv 0$ and slave
$y \equiv y_0$ avoid all poles of `glmMap (-19 / 5) (7 / 2)` for all $t \in \mathbb{N}$ while
maintaining constant nonzero synchronization error $-y_0 \neq 0$. -/
theorem glm_H2_not_global_sync_example_6_2_params :
    let y₀ : ℝ := (209 - Real.sqrt 38361) / 266
    let x := volterraMapOrbit (1 / 5) (glmMap (-19 / 5) (7 / 2)) 0
    let y := glmSlaveOrbit (1 / 5) (-19 / 5) (7 / 2)
      (glmControllerH2 (-19 / 5) (7 / 2) (-19 / 5) (-1 / 2)) x y₀
    (0 < (1 / 5 : ℝ) ∧ (1 / 5 : ℝ) ≤ 1) ∧
      (-1 < (-1 / 2 : ℝ) ∧ (-1 / 2 : ℝ) < -1 + (2 : ℝ) ^ (1 / 5 : ℝ)) ∧
      133 * y₀ ^ 2 - 209 * y₀ + 10 = 0 ∧ y₀ ≠ 0 ∧ glmDenom (-19 / 5) (7 / 2) y₀ ≠ 0 ∧
      x = (fun _ ↦ 0) ∧ y = (fun _ ↦ y₀) ∧
      volterraMapSol (1 / 5) (glmMap (-19 / 5) (7 / 2)) x ∧
      glmSlaveSol (1 / 5) (-19 / 5) (7 / 2)
        (glmControllerH2 (-19 / 5) (7 / 2) (-19 / 5) (-1 / 2)) x y ∧
      (∀ t : ℕ, glmDenom (-19 / 5) (7 / 2) (x t) ≠ 0 ∧
        glmDenom (-19 / 5) (7 / 2) (y t) ≠ 0) ∧
      (∀ t : ℕ, syncError x y t = -y₀) ∧ -y₀ ≠ 0 ∧ ¬ IsSynchronized x y := by
  dsimp only
  set y₀ : ℝ := (209 - Real.sqrt 38361) / 266
  set x := volterraMapOrbit (1 / 5) (glmMap (-19 / 5) (7 / 2)) 0
  set y := glmSlaveOrbit (1 / 5) (-19 / 5) (7 / 2)
    (glmControllerH2 (-19 / 5) (7 / 2) (-19 / 5) (-1 / 2)) x y₀
  have h2pow : (1 : ℝ) < (2 : ℝ) ^ (1 / 5 : ℝ) :=
    Real.one_lt_rpow (by norm_num) (by norm_num)
  have hquad : 133 * y₀ ^ 2 - 209 * y₀ + 10 = 0 := by
    have hs : (Real.sqrt 38361) ^ 2 = 38361 := Real.sq_sqrt (by norm_num)
    dsimp [y₀]; linear_combination hs / 532
  obtain ⟨hy₀_ne, hden_ne, hstep0⟩ := example62_quad_consequences hquad
  have hx_eq : x = fun _ ↦ 0 := volterraMapOrbit_glmMap_zero_init (1 / 5) (-19 / 5) (7 / 2)
  have hy_eq : y = fun _ ↦ y₀ :=
    glmSlaveOrbit_eq_const_of_step_zero fun j ↦ by rwa [congrFun hx_eq j]
  have hpole : ∀ t : ℕ, glmDenom (-19 / 5) (7 / 2) (x t) ≠ 0 ∧
      glmDenom (-19 / 5) (7 / 2) (y t) ≠ 0 := fun t ↦ by
    rw [congrFun hx_eq t, congrFun hy_eq t, glmDenom_at_zero]; exact ⟨one_ne_zero, hden_ne⟩
  have herr : ∀ t : ℕ, syncError x y t = -y₀ := fun t ↦ by
    rw [syncError_apply, congrFun hx_eq t, congrFun hy_eq t, zero_sub]
  exact ⟨⟨by norm_num, by norm_num⟩, ⟨by norm_num, by linarith⟩, hquad, hy₀_ne, hden_ne,
    hx_eq, hy_eq, volterraMapSol_volterraMapOrbit _ _ _, glmSlaveSol_glmSlaveOrbit _ _ _ _ _ _,
    hpole, herr, neg_ne_zero.mpr hy₀_ne,
    not_isSynchronized_of_const_ne_zero (neg_ne_zero.mpr hy₀_ne) herr⟩

/-- Even on the shifted gain interval $k \in (\mu, \mu + 2^\alpha)$, for every $0 < \alpha \le 1$
and $\mu \neq 0$, initializing the Wu–Baleanu master–slave system at $x_0 = 0$ and
$y_0 = -(k - \mu) / \mu \neq 0$ under `glmControllerH4 μ k` yields constant trajectories
$x \equiv 0$ and $y \equiv y_0$ with constant nonzero error $(k - \mu) / \mu \neq 0$, showing
synchronization under $H_4$ is strictly local. -/
theorem wuBaleanu_H4_not_global_sync {α μ k : ℝ}
    (h0 : 0 < α) (h1 : α ≤ 1) (hμ : μ ≠ 0) (hklo : μ < k) (hkhi : k < μ + (2 : ℝ) ^ α) :
    let y₀ := -(k - μ) / μ
    let x := wuBaleanuMasterOrbit α μ 0
    let y := wuBaleanuSlaveOrbit α μ (glmControllerH4 μ k) x y₀
    k ∈ Set.Ioo μ (μ + (2 : ℝ) ^ α) ∧ y₀ ≠ 0 ∧ x = (fun _ ↦ 0) ∧ y = (fun _ ↦ y₀) ∧
      (∀ n : ℕ, caputoDiff α x n = μ * x n * (1 - x n)) ∧
      (∀ n : ℕ, caputoDiff α y n = μ * y n * (1 - y n) + glmControllerH4 μ k (x n) (y n)) ∧
      (∀ t : ℕ, syncError x y t = (k - μ) / μ) ∧ (k - μ) / μ ≠ 0 ∧ ¬ IsSynchronized x y := by
  dsimp only
  set y₀ : ℝ := -(k - μ) / μ
  set x := wuBaleanuMasterOrbit α μ 0
  set y := wuBaleanuSlaveOrbit α μ (glmControllerH4 μ k) x y₀
  have hkm_ne : k - μ ≠ 0 := by linarith
  have herr_ne : (k - μ) / μ ≠ 0 := div_ne_zero hkm_ne hμ
  have hx_eq : x = fun _ ↦ 0 := wuBaleanuMasterOrbit_zero_init α μ
  have hy_eq : y = fun _ ↦ y₀ := wuBaleanuSlaveOrbit_eq_const_of_step_zero fun j ↦ by
    rw [congrFun hx_eq j, glmControllerH4_apply]; dsimp [y₀]; field_simp [hμ]; ring
  have herr : ∀ t : ℕ, syncError x y t = (k - μ) / μ := fun t ↦ by
    rw [syncError_apply, congrFun hx_eq t, congrFun hy_eq t]; dsimp [y₀]; ring
  exact ⟨⟨hklo, hkhi⟩, div_ne_zero (neg_ne_zero.mpr hkm_ne) hμ, hx_eq, hy_eq,
    wuBaleanuMasterOrbit_caputo h0 h1,
    wuBaleanuSlaveOrbit_caputo h0 h1 (glmControllerH4 μ k) x y₀,
    herr, herr_ne, not_isSynchronized_of_const_ne_zero herr_ne herr⟩

/-- At $r = 0$, for every $0 < \alpha \le 1$, $\mu \neq 0$, and
$k \in (\mu - 1, \mu - 1 + 2^\alpha)$, initializing the standard fractional GLM master–slave
system at $x_0 = 0$ and $y_0 = -(k - \mu + 1) / \mu \neq 0$ under `glmControllerH4 μ k` produces
pole-free constant trajectories $x \equiv 0$ and $y \equiv y_0$ with constant nonzero error
$(k - \mu + 1) / \mu \neq 0$, showing synchronization under $H_4$ at $r = 0$ is strictly local. -/
theorem glm_zero_right_H4_not_global_sync {α μ k : ℝ}
    (h0 : 0 < α) (h1 : α ≤ 1) (hμ : μ ≠ 0)
    (hklo : μ - 1 < k) (hkhi : k < μ - 1 + (2 : ℝ) ^ α) :
    let y₀ := -(k - μ + 1) / μ
    let x := volterraMapOrbit α (glmMap μ 0) 0
    let y := glmSlaveOrbit α μ 0 (glmControllerH4 μ k) x y₀
    k ∈ Set.Ioo (μ - 1) (μ - 1 + (2 : ℝ) ^ α) ∧ y₀ ≠ 0 ∧ x = (fun _ ↦ 0) ∧ y = (fun _ ↦ y₀) ∧
      (∀ n : ℕ, caputoDiff α x n = glmMap μ 0 (x n) - x n) ∧
      (∀ n : ℕ, caputoDiff α y n =
        glmMap μ 0 (y n) - y n + glmControllerH4 μ k (x n) (y n)) ∧
      (∀ t : ℕ, glmDenom μ 0 (x t) = 1 ∧ glmDenom μ 0 (y t) = 1) ∧
      (∀ t : ℕ, syncError x y t = (k - μ + 1) / μ) ∧ (k - μ + 1) / μ ≠ 0 ∧
      ¬ IsSynchronized x y := by
  dsimp only
  set y₀ : ℝ := -(k - μ + 1) / μ
  set x := volterraMapOrbit α (glmMap μ 0) 0
  set y := glmSlaveOrbit α μ 0 (glmControllerH4 μ k) x y₀
  have hkm1_ne : k - μ + 1 ≠ 0 := by linarith
  have herr_ne : (k - μ + 1) / μ ≠ 0 := div_ne_zero hkm1_ne hμ
  have hx_eq : x = fun _ ↦ 0 := volterraMapOrbit_glmMap_zero_init α μ 0
  have hy_eq : y = fun _ ↦ y₀ := glmSlaveOrbit_eq_const_of_step_zero fun j ↦ by
    rw [congrFun hx_eq j, glmMap_eq_formula, glmControllerH4_apply]
    simp only [zero_mul, add_zero, div_one]; dsimp [y₀]; field_simp [hμ]; ring
  have herr : ∀ t : ℕ, syncError x y t = (k - μ + 1) / μ := fun t ↦ by
    rw [syncError_apply, congrFun hx_eq t, congrFun hy_eq t]; dsimp [y₀]; ring
  exact ⟨⟨hklo, hkhi⟩, div_ne_zero (neg_ne_zero.mpr hkm1_ne) hμ, hx_eq, hy_eq,
    (glm_caputoDiff_iff_volterraMapSol h0 h1 μ 0 x).mpr
      (volterraMapSol_volterraMapOrbit α (glmMap μ 0) 0),
    glmSlaveOrbit_caputo h0 h1 (glmControllerH4 μ k) x y₀,
    fun t ↦ ⟨glmDenom_zero_right μ (x t), glmDenom_zero_right μ (y t)⟩,
    herr, herr_ne, not_isSynchronized_of_const_ne_zero herr_ne herr⟩

end NonGlobalSynchronization

/-! ### Split-Radical Obstruction on the Negative-$\mu$ Existence Branch -/

section SplitRadicalObstruction

private lemma cpow_half_mul_cpow_half_of_neg {a b : ℝ} (ha : a < 0) (hb : b < 0) :
    ((a : ℂ) ^ (1 / 2 : ℂ)) * ((b : ℂ) ^ (1 / 2 : ℂ)) =
      -((Real.sqrt (a * b) : ℝ) : ℂ) := by
  have hu : 0 ≤ -a := by linarith
  have hv : 0 ≤ -b := by linarith
  have hab : 0 ≤ a * b := by nlinarith
  rw [Complex.ofReal_cpow_of_nonpos ha.le (1 / 2 : ℂ),
    Complex.ofReal_cpow_of_nonpos hb.le (1 / 2 : ℂ)]
  have hexp : Complex.exp (Real.pi * Complex.I * (1 / 2 : ℂ)) *
      Complex.exp (Real.pi * Complex.I * (1 / 2 : ℂ)) = -1 := by
    rw [← Complex.exp_add,
      show Real.pi * Complex.I * (1 / 2 : ℂ) + Real.pi * Complex.I * (1 / 2 : ℂ) =
        Real.pi * Complex.I by ring,
      Complex.exp_pi_mul_I]
  have hpos : ((-a : ℂ) ^ (1 / 2 : ℂ)) * ((-b : ℂ) ^ (1 / 2 : ℂ)) =
      ((Real.sqrt (a * b) : ℝ) : ℂ) := by
    rw [← Complex.ofReal_neg, ← Complex.ofReal_neg,
      ← Complex.mul_cpow_ofReal_nonneg hu hv (1 / 2 : ℂ), ← Complex.ofReal_mul,
      show (-a) * (-b) = a * b by ring,
      show (1 / 2 : ℂ) = ((1 / 2 : ℝ) : ℂ) by push_cast; ring,
      ← Complex.ofReal_cpow hab (1 / 2 : ℝ), ← Real.sqrt_eq_rpow]
  calc (((-a : ℂ) ^ (1 / 2 : ℂ) * Complex.exp (Real.pi * Complex.I * (1 / 2 : ℂ))) *
        ((-b : ℂ) ^ (1 / 2 : ℂ) * Complex.exp (Real.pi * Complex.I * (1 / 2 : ℂ)))) =
      (((-a : ℂ) ^ (1 / 2 : ℂ)) * ((-b : ℂ) ^ (1 / 2 : ℂ))) *
        (Complex.exp (Real.pi * Complex.I * (1 / 2 : ℂ)) *
          Complex.exp (Real.pi * Complex.I * (1 / 2 : ℂ))) := by ring
    _ = ((Real.sqrt (a * b) : ℝ) : ℂ) * (-1) := by rw [hpos, hexp]
    _ = -((Real.sqrt (a * b) : ℝ) : ℂ) := by ring

/-- General obstruction to the split-radical factorization
$\sqrt{\mu}\sqrt{4 r + \mu - 2 r \mu + r^2 \mu}$ across the entire negative-$\mu$ half of the
strict existence region ($r \neq 0$, $\mu < 0$, $\mathrm{glmDiscriminant}(\mu, r) > 0$):
all three equilibria $x_1^*$, $x_2^*$, $x_3^*$ of `glmMap μ r` are pairwise distinct, real,
pole-free, and differentiable with real multipliers, yet both split radicands $\mu$ and
$4 r + \mu - 2 r \mu + r^2 \mu$ are strictly negative (admitting no real square roots) and the
product of their principal complex square roots equals
$-\sqrt{\mathrm{glmDiscriminant}(\mu, r)} \neq \sqrt{\mathrm{glmDiscriminant}(\mu, r)}$. -/
theorem glm_split_radical_obstruction_of_neg {μ r : ℝ} (hr : r ≠ 0) (hμ : μ < 0)
    (hΔ : 0 < glmDiscriminant μ r) :
    0 < glmDiscriminant μ r ∧
      IsEquilibrium (glmMap μ r) glmEq1 ∧ IsEquilibrium (glmMap μ r) (glmEq2 μ r) ∧
      IsEquilibrium (glmMap μ r) (glmEq3 μ r) ∧
      glmDenom μ r glmEq1 ≠ 0 ∧ glmDenom μ r (glmEq2 μ r) ≠ 0 ∧ glmDenom μ r (glmEq3 μ r) ≠ 0 ∧
      HasDerivAt (glmMap μ r) (glmDerivEq2 μ r) (glmEq2 μ r) ∧
      HasDerivAt (glmMap μ r) (glmDerivEq3 μ r) (glmEq3 μ r) ∧
      glmEq1 ≠ glmEq2 μ r ∧ glmEq1 ≠ glmEq3 μ r ∧ glmEq2 μ r ≠ glmEq3 μ r ∧
      μ < 0 ∧ 4 * r + μ - 2 * r * μ + r ^ 2 * μ < 0 ∧
      (¬ ∃ u : ℝ, u ^ 2 = μ) ∧ (¬ ∃ v : ℝ, v ^ 2 = 4 * r + μ - 2 * r * μ + r ^ 2 * μ) ∧
      ((μ : ℂ) ^ (1 / 2 : ℂ)) *
          (((4 * r + μ - 2 * r * μ + r ^ 2 * μ : ℝ) : ℂ) ^ (1 / 2 : ℂ)) =
        -((Real.sqrt (glmDiscriminant μ r) : ℝ) : ℂ) ∧
      -((Real.sqrt (glmDiscriminant μ r) : ℝ) : ℂ) ≠
        ((Real.sqrt (glmDiscriminant μ r) : ℝ) : ℂ) := by
  have hμ_ne : μ ≠ 0 := hμ.ne
  have h2rm : 2 * r * μ ≠ 0 := mul_ne_zero (mul_ne_zero two_ne_zero hr) hμ_ne
  have h4rm1 : 4 * r * μ * (μ - 1) ≠ 0 :=
    mul_ne_zero (mul_ne_zero (mul_ne_zero (by norm_num) hr) hμ_ne) (by linarith)
  have hsqrt_pos : 0 < Real.sqrt (glmDiscriminant μ r) := Real.sqrt_pos.mpr hΔ
  have hfac : glmDiscriminant μ r = μ * (4 * r + μ - 2 * r * μ + r ^ 2 * μ) := by
    rw [glmDiscriminant_apply]; ring
  have hB_neg : 4 * r + μ - 2 * r * μ + r ^ 2 * μ < 0 := by nlinarith [hΔ, hfac]
  have h12 : glmEq1 ≠ glmEq2 μ r := fun h12 ↦ by
    have hnum : μ + r * μ - Real.sqrt (glmDiscriminant μ r) = 0 :=
      (div_eq_zero_iff.mp (by rw [← glmEq2_apply, ← h12, glmEq1_eq_zero])).resolve_right h2rm
    have hsq : (Real.sqrt (glmDiscriminant μ r)) ^ 2 = (μ + r * μ) ^ 2 := by
      rw [show Real.sqrt (glmDiscriminant μ r) = μ + r * μ by linarith]
    rw [Real.sq_sqrt hΔ.le, glmDiscriminant_apply] at hsq
    exact h4rm1 (by linear_combination -hsq)
  have h13 : glmEq1 ≠ glmEq3 μ r := fun h13 ↦ by
    have hnum : μ + r * μ + Real.sqrt (glmDiscriminant μ r) = 0 :=
      (div_eq_zero_iff.mp (by rw [← glmEq3_apply, ← h13, glmEq1_eq_zero])).resolve_right h2rm
    have hsq : (Real.sqrt (glmDiscriminant μ r)) ^ 2 = (-(μ + r * μ)) ^ 2 := by
      rw [show Real.sqrt (glmDiscriminant μ r) = -(μ + r * μ) by linarith]
    rw [Real.sq_sqrt hΔ.le, glmDiscriminant_apply] at hsq
    exact h4rm1 (by linear_combination -hsq)
  have h23 : glmEq2 μ r ≠ glmEq3 μ r := fun h23 ↦ by
    rw [glmEq2_apply, glmEq3_apply, div_eq_div_iff h2rm h2rm] at h23
    exact (mul_ne_zero hsqrt_pos.ne' h2rm) (by linear_combination -h23 / 2)
  have hc_ne : -((Real.sqrt (glmDiscriminant μ r) : ℝ) : ℂ) ≠
      ((Real.sqrt (glmDiscriminant μ r) : ℝ) : ℂ) := fun hceq ↦ by
    have hre := congrArg Complex.re hceq
    simp only [Complex.neg_re, Complex.ofReal_re] at hre; linarith
  exact ⟨hΔ, isEquilibrium_glmEq1 μ r, isEquilibrium_glmEq2 hr hμ_ne hΔ.le,
    isEquilibrium_glmEq3 hr hμ_ne hΔ.le,
    by rw [glmEq1_eq_zero, glmDenom_at_zero]; exact one_ne_zero,
    glmDenom_glmEq2_ne_zero hr hμ_ne hΔ.le, glmDenom_glmEq3_ne_zero hr hμ_ne hΔ.le,
    hasDerivAt_glmMap_glmEq2 hr hμ_ne hΔ.le, hasDerivAt_glmMap_glmEq3 hr hμ_ne hΔ.le,
    h12, h13, h23, hμ, hB_neg, fun ⟨u, hu⟩ ↦ by linarith [sq_nonneg u],
    fun ⟨v, hv⟩ ↦ by linarith [sq_nonneg v],
    by rw [cpow_half_mul_cpow_half_of_neg hμ hB_neg, ← hfac], hc_ne⟩

/-- Concrete instantiations of the negative-$\mu$ split-radical obstruction at both
$(\mu, r) = (-19 / 5, 7 / 2)$ and $(\mu, r) = (-4, -1)$: in each case
$\mathrm{glmDiscriminant}(\mu, r) > 0$ and `glmEq1`, `glmEq2 μ r`, `glmEq3 μ r` are three pairwise
distinct pole-free real equilibria of `glmMap μ r` with real multipliers `glmDerivEq2 μ r` and
`glmDerivEq3 μ r`, whereas neither split radicand admits a real square root and their principal
complex square-root product carries the opposite sign. -/
theorem glm_split_radical_neg_mu_obstruction {μ r : ℝ}
    (hparam : (μ = -19 / 5 ∧ r = 7 / 2) ∨ (μ = -4 ∧ r = -1)) :
    0 < glmDiscriminant μ r ∧
      IsEquilibrium (glmMap μ r) glmEq1 ∧ IsEquilibrium (glmMap μ r) (glmEq2 μ r) ∧
      IsEquilibrium (glmMap μ r) (glmEq3 μ r) ∧
      glmDenom μ r glmEq1 ≠ 0 ∧ glmDenom μ r (glmEq2 μ r) ≠ 0 ∧ glmDenom μ r (glmEq3 μ r) ≠ 0 ∧
      HasDerivAt (glmMap μ r) (glmDerivEq2 μ r) (glmEq2 μ r) ∧
      HasDerivAt (glmMap μ r) (glmDerivEq3 μ r) (glmEq3 μ r) ∧
      glmEq1 ≠ glmEq2 μ r ∧ glmEq1 ≠ glmEq3 μ r ∧ glmEq2 μ r ≠ glmEq3 μ r ∧
      μ < 0 ∧ 4 * r + μ - 2 * r * μ + r ^ 2 * μ < 0 ∧
      (¬ ∃ u : ℝ, u ^ 2 = μ) ∧ (¬ ∃ v : ℝ, v ^ 2 = 4 * r + μ - 2 * r * μ + r ^ 2 * μ) ∧
      ((μ : ℂ) ^ (1 / 2 : ℂ)) *
          (((4 * r + μ - 2 * r * μ + r ^ 2 * μ : ℝ) : ℂ) ^ (1 / 2 : ℂ)) =
        -((Real.sqrt (glmDiscriminant μ r) : ℝ) : ℂ) ∧
      -((Real.sqrt (glmDiscriminant μ r) : ℝ) : ℂ) ≠
        ((Real.sqrt (glmDiscriminant μ r) : ℝ) : ℂ) := by
  rcases hparam with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;>
    exact glm_split_radical_obstruction_of_neg (by norm_num) (by norm_num)
      (by rw [glmDiscriminant_apply]; norm_num)

end SplitRadicalObstruction

end Papers.arxiv_2409_07174
