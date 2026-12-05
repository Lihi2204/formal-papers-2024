module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Lorenzo Maggi, Alois Herzog, Azra
   Zejnilagic, Christophe Grangeat, "Smooth Actual EIRP Control for EMF Compliance with Minimum
   Traffic Guarantees", arXiv:2404.06624 (v1), https://arxiv.org/abs/2404.06624. Original paper
   copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2404_06624.Budget

/-!
# Iterative Exact Budget Update (Algorithm 2) and Conservative Budget (Proposition 3, Algorithm 3)

This module formalizes Sections III-B and III-C, Appendices C--F, and the conservative-budget
exactness regimes discussed in Section IV-C of Lorenzo Maggi, Aloïs Herzog, Azra Zejnilagic, and
Christophe Grangeat, *Smooth Actual EIRP Control for EMF Compliance with Minimum Traffic
Guarantees* (`arXiv:2404.06624v1`).

## Main declarations

- `Papers.«arxiv-2404.06624».ellN`, `Papers.«arxiv-2404.06624».ell`:
  Maximizing lookback horizon index $\ell_t^n$ and $\ell_t$.
- `Papers.«arxiv-2404.06624».property1_omega_succ_of_ell_lt`,
  `Papers.«arxiv-2404.06624».greedy_budget_depletion_of_ell_lt`,
  `Papers.«arxiv-2404.06624».property2_ellN_succ_succ`,
  `Papers.«arxiv-2404.06624».property3_omega_succ_of_ge`:
  Properties 1, 2, and 3 governing constant-time updates of $\Omega_t$ and $\ell_t^n$.
- `Papers.«arxiv-2404.06624».alg2State`, `Papers.«arxiv-2404.06624».alg2Budget`,
  `Papers.«arxiv-2404.06624».alg2Budget_eq_budget`:
  Algorithm 2 and proof that its iterative state transition produces the exact budget $\Gamma_t$.
- `Papers.«arxiv-2404.06624».conservativeOmega`,
  `Papers.«arxiv-2404.06624».conservativeBudget`,
  `Papers.«arxiv-2404.06624».prop3_conservativeBudget_le_budget`:
  Conservative excess $\widetilde{\Omega}_t$, conservative budget $\widetilde{\Gamma}_t$, and
  Proposition 3 ($\widetilde{\Gamma}_t \le \Gamma_t$).
- `Papers.«arxiv-2404.06624».alg3Omega`, `Papers.«arxiv-2404.06624».alg3Budget`,
  `Papers.«arxiv-2404.06624».alg3Budget_eq_conservativeBudget`:
  Algorithm 3 ($O(1)$ incremental conservative budget update) and exactness proof.
- `Papers.«arxiv-2404.06624».conservativeBudget_eq_budget_of_le`,
  `Papers.«arxiv-2404.06624».conservativeBudget_eq_budget_of_ge`,
  `Papers.«arxiv-2404.06624».exists_conservativeBudget_lt_budget`:
  Low-load and high-load exactness regimes and strict middle-load separation
  $\widetilde{\Gamma}_t < \Gamma_t$.

## Source correspondence

- Equation (`eq:Omega_tn`) (`EIRP_control_arxiv.tex:183, 185`): `ellN`, `ell`
- Property 1 (`\label{prop:recurs_algo}`, `EIRP_control_arxiv.tex:239-241, 486-503`):
  `property1_omega_succ_of_ell_lt`, `greedy_budget_depletion_of_ell_lt`
- Property 2 (`\label{prop:recursive_ell}`, `EIRP_control_arxiv.tex:244-246, 507-518`):
  `property2_ellN_succ_succ`
- Property 3 (`\label{prop:TB_update}`, `EIRP_control_arxiv.tex:249-254, 521-525`):
  `property3_omega_succ_of_ge`, `property3_omega_succ_padded`
- Algorithm 2 (`\label{alg:iterative}`, `EIRP_control_arxiv.tex:261-279`):
  `alg2State`, `alg2Omega`, `alg2Budget`, `alg2Omega_eq_omega`, `alg2Budget_eq_budget`
- Equations (13)--(14) & Proposition 3 (`\label{prop:legacy}`,
  `EIRP_control_arxiv.tex:294-304, 529-538`):
  `conservativeOmega`, `conservativeBudget`, `omega_le_conservativeOmega`,
  `prop3_conservativeBudget_le_budget`
- Algorithm 3 (`\label{alg:legacy}`, `EIRP_control_arxiv.tex:311-319`):
  `alg3Omega`, `alg3Budget`, `conservativeOmega_succ`, `alg3Budget_eq_conservativeBudget`
- Exactness and separation regimes (`EIRP_control_arxiv.tex:440-442`):
  `conservativeBudget_eq_budget_of_le`, `conservativeBudget_eq_budget_of_ge`,
  `exists_conservativeBudget_lt_budget`
-/

public section

namespace Papers.arxiv_2404_06624

open Finset

/-! ### Section III-B: Argmax $\ell_t^n$, Properties 1--3, and Algorithm 2 -/

/-- The maximizing lookback index $\ell_t^n := \mathrm{argmax}_{0 \le k \le n} a_{t,k}$,
defined canonically as the smallest index $k \in \{0, \dots, n\}$ attaining $\Omega_t^n$
(`EIRP_control_arxiv.tex:183, 510-512`). -/
noncomputable def ellN (c : ℕ → ℝ) (ρ C_bar : ℝ) (t n : ℕ) : ℕ :=
  by
    classical
    exact Nat.find (exists_le_excessSum_eq_omegaN c ρ C_bar t n)

lemma ellN_le (c : ℕ → ℝ) (ρ C_bar : ℝ) (t n : ℕ) :
    ellN c ρ C_bar t n ≤ n := by
  classical
  unfold ellN
  exact (Nat.find_spec (exists_le_excessSum_eq_omegaN c ρ C_bar t n)).1

lemma excessSum_ellN (c : ℕ → ℝ) (ρ C_bar : ℝ) (t n : ℕ) :
    excessSum c ρ C_bar t (ellN c ρ C_bar t n) = omegaN c ρ C_bar t n := by
  classical
  unfold ellN
  exact (Nat.find_spec (exists_le_excessSum_eq_omegaN c ρ C_bar t n)).2

lemma ellN_min (c : ℕ → ℝ) (ρ C_bar : ℝ) (t n : ℕ) {k : ℕ}
    (hk : k ≤ n) (h_eq : excessSum c ρ C_bar t k = omegaN c ρ C_bar t n) :
    ellN c ρ C_bar t n ≤ k := by
  classical
  unfold ellN
  exact Nat.find_min' (exists_le_excessSum_eq_omegaN c ρ C_bar t n) ⟨hk, h_eq⟩

lemma excessSum_lt_omegaN_of_lt_ellN (c : ℕ → ℝ) (ρ C_bar : ℝ) (t n : ℕ) {k : ℕ}
    (hk : k < ellN c ρ C_bar t n) :
    excessSum c ρ C_bar t k < omegaN c ρ C_bar t n := by
  have hk_le : k ≤ n := le_trans (le_of_lt hk) (ellN_le c ρ C_bar t n)
  apply lt_of_le_of_ne (excessSum_le_omegaN c ρ C_bar t hk_le)
  intro h_eq
  exact not_le_of_gt hk (ellN_min c ρ C_bar t n hk_le h_eq)

/-- Unique characterization of $\ell_t^n$ as the least index $m \le n$ achieving $\Omega_t^n$. -/
theorem ellN_eq_iff (c : ℕ → ℝ) (ρ C_bar : ℝ) (t n m : ℕ) :
    ellN c ρ C_bar t n = m ↔
      m ≤ n ∧ excessSum c ρ C_bar t m = omegaN c ρ C_bar t n ∧
        ∀ k < m, excessSum c ρ C_bar t k < omegaN c ρ C_bar t n := by
  constructor
  · rintro rfl
    exact ⟨ellN_le c ρ C_bar t n, excessSum_ellN c ρ C_bar t n,
      fun k hk ↦ excessSum_lt_omegaN_of_lt_ellN c ρ C_bar t n hk⟩
  · rintro ⟨hm_le, hm_eq, hm_min⟩
    apply le_antisymm (ellN_min c ρ C_bar t n hm_le hm_eq)
    by_contra h_lt
    push Not at h_lt
    exact ne_of_lt (hm_min _ h_lt) (excessSum_ellN c ρ C_bar t n)

@[simp]
lemma ellN_zero (c : ℕ → ℝ) (ρ C_bar : ℝ) (t : ℕ) :
    ellN c ρ C_bar t 0 = 0 := by
  have h := ellN_le c ρ C_bar t 0
  omega

lemma ellN_eq_zero_of_omegaN_eq_zero (c : ℕ → ℝ) (ρ C_bar : ℝ) (t n : ℕ)
    (h0 : omegaN c ρ C_bar t n = 0) :
    ellN c ρ C_bar t n = 0 := by
  rw [ellN_eq_iff]
  refine ⟨Nat.zero_le n, ?_, fun k hk ↦ by omega⟩
  rw [excessSum_zero, h0]

/-- When $\ell_t^n \le m \le n$, the maximum over $\{0, \dots, n\}$ is already achieved within
$\{0, \dots, m\}$, so $\Omega_t^m = \Omega_t^n$ and $\ell_t^m = \ell_t^n$
(`EIRP_control_arxiv.tex:494-497`). -/
theorem omegaN_eq_of_ellN_le (c : ℕ → ℝ) (ρ C_bar : ℝ) (t : ℕ) {m n : ℕ}
    (hmn : m ≤ n) (h_ell : ellN c ρ C_bar t n ≤ m) :
    omegaN c ρ C_bar t m = omegaN c ρ C_bar t n := by
  apply le_antisymm (omegaN_mono_right c ρ C_bar t hmn)
  rw [← excessSum_ellN c ρ C_bar t n]
  exact excessSum_le_omegaN c ρ C_bar t h_ell

theorem ellN_eq_of_ellN_le (c : ℕ → ℝ) (ρ C_bar : ℝ) (t : ℕ) {m n : ℕ}
    (hmn : m ≤ n) (h_ell : ellN c ρ C_bar t n ≤ m) :
    ellN c ρ C_bar t m = ellN c ρ C_bar t n := by
  have h_om := omegaN_eq_of_ellN_le c ρ C_bar t hmn h_ell
  rw [ellN_eq_iff]
  refine ⟨h_ell, ?_, ?_⟩
  · rw [h_om, excessSum_ellN]
  · intro k hk
    rw [h_om]
    exact excessSum_lt_omegaN_of_lt_ellN c ρ C_bar t n hk

/-- The sliding-window maximizing lookback index $\ell_t := \ell_t^{\min(t, W-1)}$
(`EIRP_control_arxiv.tex:185`). -/
noncomputable def ell (c : ℕ → ℝ) (ρ C_bar : ℝ) (W t : ℕ) : ℕ :=
  ellN c ρ C_bar t (min t (W - 1))

lemma ell_def (c : ℕ → ℝ) (ρ C_bar : ℝ) (W t : ℕ) :
    ell c ρ C_bar W t = ellN c ρ C_bar t (min t (W - 1)) := by rfl

@[simp]
lemma ell_zero_time (c : ℕ → ℝ) (ρ C_bar : ℝ) (W : ℕ) :
    ell c ρ C_bar W 0 = 0 := by
  simp [ell]

lemma ell_le_min (c : ℕ → ℝ) (ρ C_bar : ℝ) (W t : ℕ) :
    ell c ρ C_bar W t ≤ min t (W - 1) :=
  ellN_le c ρ C_bar t (min t (W - 1))

lemma excessSum_ell (c : ℕ → ℝ) (ρ C_bar : ℝ) (W t : ℕ) :
    excessSum c ρ C_bar t (ell c ρ C_bar W t) = omega c ρ C_bar W t := by
  rw [ell_def, omega_def]
  exact excessSum_ellN c ρ C_bar t (min t (W - 1))

/-- Property 1 (`\label{prop:recurs_algo}`, `EIRP_control_arxiv.tex:239-241, 486-503`):
If $\ell_t < W - 1$, then $\Omega_{t+1} = [\Omega_t + c_t - \rho \overline{C}]^+$. -/
theorem property1_omega_succ_of_ell_lt (c : ℕ → ℝ) (ρ C_bar : ℝ) {W t : ℕ}
    (h_ell : ell c ρ C_bar W t < W - 1) :
    omega c ρ C_bar W (t + 1) = (omega c ρ C_bar W t + c t - ρ * C_bar)⁺ := by
  rw [omega_def, omega_def]
  by_cases ht : t < W - 1
  · have hmin1 : min t (W - 1) = t := Nat.min_eq_left (le_of_lt ht)
    have hmin2 : min (t + 1) (W - 1) = t + 1 := Nat.min_eq_left ht
    rw [hmin1, hmin2, prop2_omegaN_succ_succ]
  · push Not at ht
    have hW2 : 1 ≤ W - 1 := by omega
    have hmin1 : min t (W - 1) = W - 1 := Nat.min_eq_right ht
    have hmin2 : min (t + 1) (W - 1) = W - 1 := Nat.min_eq_right (le_trans ht (Nat.le_succ t))
    rw [hmin1, hmin2]
    have h_W1 : W - 1 = (W - 2) + 1 := by omega
    rw [h_W1, prop2_omegaN_succ_succ]
    rw [ell_def, hmin1] at h_ell
    have h_ell_le : ellN c ρ C_bar t ((W - 2) + 1) ≤ W - 2 := by
      rw [← h_W1]
      omega
    have h_om_eq := omegaN_eq_of_ellN_le c ρ C_bar t (Nat.le_succ (W - 2)) h_ell_le
    rw [h_om_eq]

/-- General greedy budget depletion (`EIRP_control_arxiv.tex:130, 327`):
whenever $\ell_t < W - 1$ (which holds in particular for all $t < W - 1$), if the greedy policy
sets $\gamma_t = \Gamma_t$ and consumption reaches $c_t = \Gamma_t$ (with $\overline{C} \ge 0$,
$\rho \le 1$), then at period $t + 1$ the budget depletes to $\Gamma_{t+1} = \rho \overline{C}$. -/
theorem greedy_budget_depletion_of_ell_lt (c : ℕ → ℝ) {ρ C_bar : ℝ} {W t : ℕ}
    (hC : 0 ≤ C_bar) (hρ : ρ ≤ 1) (h_ell : ell c ρ C_bar W t < W - 1)
    (hc_greedy : c t = budget c ρ C_bar W t) :
    budget c ρ C_bar W (t + 1) = ρ * C_bar := by
  rw [budget_def] at hc_greedy ⊢
  rw [property1_omega_succ_of_ell_lt c ρ C_bar h_ell]
  have h_sum : omega c ρ C_bar W t + c t - ρ * C_bar = C_bar * (1 - ρ) * (W : ℝ) := by linarith
  have h1 : 0 ≤ 1 - ρ := sub_nonneg.mpr hρ
  have h_nonneg : 0 ≤ C_bar * (1 - ρ) * (W : ℝ) := by positivity
  rw [h_sum, posPart_eq_self.mpr h_nonneg]
  ring

/-- Property 2 (`\label{prop:recursive_ell}`, `EIRP_control_arxiv.tex:244-246, 507-518`):
If $\Omega_{t+1}^{n+1} > 0$, then $\ell_{t+1}^{n+1} = \ell_t^n + 1$; otherwise
$\ell_{t+1}^{n+1} = 0$. -/
theorem property2_ellN_succ_succ (c : ℕ → ℝ) (ρ C_bar : ℝ) (t n : ℕ) :
    ellN c ρ C_bar (t + 1) (n + 1) =
      if 0 < omegaN c ρ C_bar (t + 1) (n + 1) then ellN c ρ C_bar t n + 1 else 0 := by
  split_ifs with h_pos
  · rw [ellN_eq_iff]
    have h_pos_sum : 0 < omegaN c ρ C_bar t n + c t - ρ * C_bar := by
      rw [prop2_omegaN_succ_succ] at h_pos
      by_contra h_le
      push Not at h_le
      rw [posPart_eq_zero.mpr h_le] at h_pos
      exact lt_irrefl 0 h_pos
    have h_om_succ : omegaN c ρ C_bar (t + 1) (n + 1) =
        omegaN c ρ C_bar t n + c t - ρ * C_bar := by
      rw [prop2_omegaN_succ_succ, posPart_eq_self.mpr (le_of_lt h_pos_sum)]
    refine ⟨Nat.succ_le_succ (ellN_le c ρ C_bar t n), ?_, ?_⟩
    · rw [excessSum_succ_succ, excessSum_ellN, h_om_succ]
    · intro k hk
      rcases k with _ | k'
      · rw [excessSum_zero]
        exact h_pos
      · rw [excessSum_succ_succ, h_om_succ]
        have hk' : k' < ellN c ρ C_bar t n := Nat.lt_of_succ_lt_succ hk
        have h_lt := excessSum_lt_omegaN_of_lt_ellN c ρ C_bar t n hk'
        linarith
  · push Not at h_pos
    have h_zero : omegaN c ρ C_bar (t + 1) (n + 1) = 0 :=
      le_antisymm h_pos (omegaN_nonneg c ρ C_bar (t + 1) (n + 1))
    exact ellN_eq_zero_of_omegaN_eq_zero c ρ C_bar (t + 1) (n + 1) h_zero

/-- Corollary of Property 2 for the sliding-window argmax $\ell_{t+1}$ whenever
$\ell_t < W - 1$. -/
theorem ell_succ_of_ell_lt (c : ℕ → ℝ) (ρ C_bar : ℝ) {W t : ℕ}
    (h_ell : ell c ρ C_bar W t < W - 1) :
    ell c ρ C_bar W (t + 1) =
      if 0 < omega c ρ C_bar W (t + 1) then ell c ρ C_bar W t + 1 else 0 := by
  rw [ell_def, ell_def, omega_def]
  by_cases ht : t < W - 1
  · have hmin1 : min t (W - 1) = t := Nat.min_eq_left (le_of_lt ht)
    have hmin2 : min (t + 1) (W - 1) = t + 1 := Nat.min_eq_left ht
    rw [hmin1, hmin2, property2_ellN_succ_succ]
  · push Not at ht
    have hmin1 : min t (W - 1) = W - 1 := Nat.min_eq_right ht
    have hmin2 : min (t + 1) (W - 1) = W - 1 := Nat.min_eq_right (le_trans ht (Nat.le_succ t))
    rw [hmin1, hmin2]
    have h_W1 : W - 1 = (W - 2) + 1 := by omega
    rw [ell_def, hmin1] at h_ell
    have h_ell_le : ellN c ρ C_bar t (W - 1) ≤ W - 2 := by omega
    have h_ell_eq : ellN c ρ C_bar t (W - 2) = ellN c ρ C_bar t (W - 1) := by
      have h_le : W - 2 ≤ W - 1 := by omega
      exact ellN_eq_of_ellN_le c ρ C_bar t h_le h_ell_le
    rw [← h_ell_eq]
    conv_lhs => rw [h_W1]
    rw [property2_ellN_succ_succ, ← h_W1]

/-- When all $n$ recent consumption samples satisfy $c_{t-i} \ge \rho \overline{C}$ for
$1 \le i \le n$, the maximum excess $\Omega_t^n$ is achieved by the full sum $a_{t,n}$
(`EIRP_control_arxiv.tex:524`). -/
theorem omegaN_eq_excessSum_of_ge (c : ℕ → ℝ) {ρ C_bar : ℝ} {t n : ℕ}
    (h_ge : ∀ i ∈ Finset.Icc 1 n, ρ * C_bar ≤ c (t - i)) :
    omegaN c ρ C_bar t n = excessSum c ρ C_bar t n := by
  apply le_antisymm _ (excessSum_le_omegaN c ρ C_bar t (le_refl n))
  rw [omegaN_le_iff]
  intro k hk
  rw [excessSum_def, excessSum_def]
  have h_sub : Finset.Icc 1 k ⊆ Finset.Icc 1 n :=
    Finset.Icc_subset_Icc_right hk
  exact Finset.sum_le_sum_of_subset_of_nonneg h_sub
    (fun i hi _ ↦ sub_nonneg.mpr (h_ge i hi))

/-- Property 3 (`\label{prop:TB_update}`, `EIRP_control_arxiv.tex:249-254, 521-525`):
If $W \ge 1$, $t \ge W - 1$, and $c_{t-i} \ge \rho \overline{C}$ for all $0 \le i \le W - 1$,
then $\Omega_{t+1} = \Omega_t + c_t - c_{t - W + 1}$. -/
theorem property3_omega_succ_of_ge (c : ℕ → ℝ) {ρ C_bar : ℝ} {W t : ℕ}
    (hW : 0 < W) (ht : W - 1 ≤ t)
    (h_ge : ∀ i ≤ W - 1, ρ * C_bar ≤ c (t - i)) :
    omega c ρ C_bar W (t + 1) = omega c ρ C_bar W t + c t - c (t - (W - 1)) := by
  rw [omega_def, omega_def]
  have hmin1 : min t (W - 1) = W - 1 := Nat.min_eq_right ht
  have hmin2 : min (t + 1) (W - 1) = W - 1 := Nat.min_eq_right (le_trans ht (Nat.le_succ t))
  rw [hmin1, hmin2]
  have h_om_t : omegaN c ρ C_bar t (W - 1) = excessSum c ρ C_bar t (W - 1) := by
    apply omegaN_eq_excessSum_of_ge
    intro i hi
    rw [Finset.mem_Icc] at hi
    exact h_ge i hi.2
  have h_om_succ : omegaN c ρ C_bar (t + 1) (W - 1) = excessSum c ρ C_bar (t + 1) (W - 1) := by
    apply omegaN_eq_excessSum_of_ge
    intro i hi
    rw [Finset.mem_Icc] at hi
    have h_sub : t + 1 - i = t - (i - 1) := by omega
    rw [h_sub]
    exact h_ge (i - 1) (by omega)
  rw [h_om_t, h_om_succ]
  rcases eq_or_lt_of_le (Nat.succ_le_of_lt hW) with hW1 | hW2
  · have hW_eq : W - 1 = 0 := by omega
    rw [hW_eq, excessSum_zero, excessSum_zero, Nat.sub_zero]
    ring
  · have h_W1 : W - 1 = (W - 2) + 1 := by omega
    have h_split : Finset.Icc 1 (W - 2 + 1) =
        Finset.Icc 1 (W - 2) ∪ ({W - 2 + 1} : Finset ℕ) := by
      ext i
      simp only [Finset.mem_Icc, Finset.mem_union, Finset.mem_singleton]
      omega
    have h_disj : Disjoint (Finset.Icc 1 (W - 2)) ({W - 2 + 1} : Finset ℕ) := by
      rw [Finset.disjoint_singleton_right, Finset.mem_Icc]
      omega
    have h_rhs : excessSum c ρ C_bar t (W - 2 + 1) =
        excessSum c ρ C_bar t (W - 2) + (c (t - (W - 2 + 1)) - ρ * C_bar) := by
      rw [excessSum_def, h_split, Finset.sum_union h_disj, Finset.sum_singleton, ← excessSum_def]
    rw [h_W1, excessSum_succ_succ, h_rhs]
    ring

/-- Zero-padded consumption sequence $c_j := 0$ for $j < 0$ used in the initialization of
Algorithms 2 and 3 (`EIRP_control_arxiv.tex:263, 313`). -/
def paddedConsumption (c : ℕ → ℝ) (j : ℤ) : ℝ :=
  if j < 0 then 0 else c j.toNat

@[simp]
lemma paddedConsumption_natCast (c : ℕ → ℝ) (t : ℕ) :
    paddedConsumption c (t : ℤ) = c t := by
  simp [paddedConsumption]

lemma paddedConsumption_of_lt_zero (c : ℕ → ℝ) {j : ℤ} (hj : j < 0) :
    paddedConsumption c j = 0 := by
  simp [paddedConsumption, hj]

/-- Zero-padded version of Property 3 holding for all $t \ge 0$: if $W \ge 1$,
$\rho \overline{C} \ge 0$, and $c_{t-i} \ge \rho \overline{C}$ for all $0 \le i \le W - 1$ (with
$c_j = 0$ for $j < 0$), then $\Omega_{t+1} = \Omega_t + c_t - c_{t - W + 1}$
(`EIRP_control_arxiv.tex:250, 266-268`). -/
theorem property3_omega_succ_padded (c : ℕ → ℝ) {ρ C_bar : ℝ} {W t : ℕ}
    (hW : 0 < W) (hρC : 0 ≤ ρ * C_bar)
    (h_ge : ∀ i ≤ W - 1, ρ * C_bar ≤ paddedConsumption c ((t : ℤ) - (i : ℤ))) :
    omega c ρ C_bar W (t + 1) =
      omega c ρ C_bar W t + c t - paddedConsumption c ((t : ℤ) - (W : ℤ) + 1) := by
  by_cases ht : W - 1 ≤ t
  · have h_ge_nat : ∀ i ≤ W - 1, ρ * C_bar ≤ c (t - i) := by
      intro i hi
      have h_eq : (t : ℤ) - (i : ℤ) = ((t - i : ℕ) : ℤ) := by omega
      have h := h_ge i hi
      rwa [h_eq, paddedConsumption_natCast] at h
    rw [property3_omega_succ_of_ge c hW ht h_ge_nat]
    have h_eq : (t : ℤ) - (W : ℤ) + 1 = ((t - (W - 1) : ℕ) : ℤ) := by omega
    rw [h_eq, paddedConsumption_natCast]
  · push Not at ht
    have h_neg : (t : ℤ) - ((W - 1 : ℕ) : ℤ) < 0 := by omega
    have h_ρC_le_zero : ρ * C_bar ≤ 0 := by
      have h := h_ge (W - 1) (le_refl _)
      rwa [paddedConsumption_of_lt_zero c h_neg] at h
    have h_ρC_zero : ρ * C_bar = 0 := le_antisymm h_ρC_le_zero hρC
    have h_neg2 : (t : ℤ) - (W : ℤ) + 1 < 0 := by omega
    rw [paddedConsumption_of_lt_zero c h_neg2, sub_zero, omega_def, omega_def]
    have hmin1 : min t (W - 1) = t := Nat.min_eq_left (le_of_lt ht)
    have hmin2 : min (t + 1) (W - 1) = t + 1 := Nat.min_eq_left ht
    rw [hmin1, hmin2, prop2_omegaN_succ_succ, h_ρC_zero, sub_zero, posPart_eq_self.mpr]
    have h_ct : 0 ≤ c t := by
      have h0 := h_ge 0 (Nat.zero_le _)
      rw [Nat.cast_zero, sub_zero, paddedConsumption_natCast, h_ρC_zero] at h0
      exact h0
    linarith [omegaN_nonneg c ρ C_bar t t]

/-- Iterative state `(Ω_t, ℓ_t)` of Algorithm 2 (`\label{alg:iterative}`,
`EIRP_control_arxiv.tex:261-279`). -/
noncomputable def alg2State (c : ℕ → ℝ) (ρ C_bar : ℝ) (W : ℕ) : ℕ → ℝ × ℕ
  | 0 => (0, 0)
  | t + 1 =>
    by
      classical
      let prev := alg2State c ρ C_bar W t
      let Ω_t := prev.1
      let ℓ_t := prev.2
      let Ω_next :=
        if ∀ i ≤ W - 1, ρ * C_bar ≤ paddedConsumption c ((t : ℤ) - (i : ℤ)) then
          Ω_t + c t - paddedConsumption c ((t : ℤ) - (W : ℤ) + 1)
        else if ℓ_t < W - 1 then
          (Ω_t + c t - ρ * C_bar)⁺
        else
          omegaFromScratch c ρ C_bar W (t + 1)
      let ℓ_next := if 0 < Ω_next then ℓ_t + 1 else 0
      exact (Ω_next, ℓ_next)

/-- The window excess $\Omega_t$ computed iteratively by Algorithm 2
(`EIRP_control_arxiv.tex:261-279`). -/
noncomputable def alg2Omega (c : ℕ → ℝ) (ρ C_bar : ℝ) (W t : ℕ) : ℝ :=
  (alg2State c ρ C_bar W t).1

/-- The lookback counter $\ell_t$ maintained iteratively by Algorithm 2
(`EIRP_control_arxiv.tex:261-279`). -/
noncomputable def alg2Ell (c : ℕ → ℝ) (ρ C_bar : ℝ) (W t : ℕ) : ℕ :=
  (alg2State c ρ C_bar W t).2

/-- The EIRP budget $\Gamma_t$ returned by Algorithm 2 (`EIRP_control_arxiv.tex:277`). -/
noncomputable def alg2Budget (c : ℕ → ℝ) (ρ C_bar : ℝ) (W t : ℕ) : ℝ :=
  ρ * C_bar + C_bar * (1 - ρ) * (W : ℝ) - alg2Omega c ρ C_bar W t

lemma alg2Budget_def (c : ℕ → ℝ) (ρ C_bar : ℝ) (W t : ℕ) :
    alg2Budget c ρ C_bar W t =
      ρ * C_bar + C_bar * (1 - ρ) * (W : ℝ) - alg2Omega c ρ C_bar W t := by rfl

/-- Combined invariant of Algorithm 2: for every period $t \ge 0$, `alg2Omega` equals the exact
window excess $\Omega_t$, and whenever `alg2Ell ≤ W - 1`, `alg2Ell` coincides with the exact
sliding-window argmax $\ell_t$ (`EIRP_control_arxiv.tex:256-279`). -/
theorem alg2State_correct (c : ℕ → ℝ) {ρ C_bar : ℝ} {W : ℕ}
    (hW : 0 < W) (hρC : 0 ≤ ρ * C_bar) (t : ℕ) :
    alg2Omega c ρ C_bar W t = omega c ρ C_bar W t ∧
      (alg2Ell c ρ C_bar W t ≤ W - 1 → alg2Ell c ρ C_bar W t = ell c ρ C_bar W t) := by
  induction t with
  | zero =>
    refine ⟨?_, fun _ ↦ ?_⟩
    · simp [alg2Omega, alg2State]
    · simp [alg2Ell, alg2State]
  | succ t ih =>
    rcases ih with ⟨h_om_t, h_ell_t⟩
    have h_om_succ : alg2Omega c ρ C_bar W (t + 1) = omega c ρ C_bar W (t + 1) := by
      unfold alg2Omega alg2State
      dsimp only
      split_ifs with h_cond1 h_cond2
      · change alg2Omega c ρ C_bar W t + c t - paddedConsumption c ((t : ℤ) - (W : ℤ) + 1) = _
        rw [h_om_t, property3_omega_succ_padded c hW hρC h_cond1]
      · change (alg2Omega c ρ C_bar W t + c t - ρ * C_bar)⁺ = _
        have h_ell_eq : alg2Ell c ρ C_bar W t = ell c ρ C_bar W t :=
          h_ell_t (le_of_lt h_cond2)
        have h_lt : ell c ρ C_bar W t < W - 1 := by
          rwa [← h_ell_eq]
        rw [h_om_t, property1_omega_succ_of_ell_lt c ρ C_bar h_lt]
      · exact alg1_omegaFromScratch_eq_omega c ρ C_bar W (t + 1)
    refine ⟨h_om_succ, ?_⟩
    have h_ell_step : alg2Ell c ρ C_bar W (t + 1) =
        if 0 < omega c ρ C_bar W (t + 1) then alg2Ell c ρ C_bar W t + 1 else 0 := by
      rw [← h_om_succ]
      rfl
    intro h_le
    rw [h_ell_step] at h_le ⊢
    split_ifs at h_le ⊢ with h_pos
    · have h_lt_t : alg2Ell c ρ C_bar W t < W - 1 := by omega
      have h_eq_t : alg2Ell c ρ C_bar W t = ell c ρ C_bar W t :=
        h_ell_t (le_of_lt h_lt_t)
      have h_ell_lt : ell c ρ C_bar W t < W - 1 := by
        rwa [← h_eq_t]
      rw [ell_succ_of_ell_lt c ρ C_bar h_ell_lt]
      simp [h_pos, h_eq_t]
    · push Not at h_pos
      have h_zero : omega c ρ C_bar W (t + 1) = 0 :=
        le_antisymm h_pos (omega_nonneg c ρ C_bar W (t + 1))
      rw [omega_def] at h_zero
      rw [ell_def]
      exact (ellN_eq_zero_of_omegaN_eq_zero c ρ C_bar (t + 1) (min (t + 1) (W - 1)) h_zero).symm

/-- Algorithm 2 computes the exact window excess $\Omega_t$ at every period $t \ge 0$
(`EIRP_control_arxiv.tex:261-279`). -/
theorem alg2Omega_eq_omega (c : ℕ → ℝ) {ρ C_bar : ℝ} {W : ℕ}
    (hW : 0 < W) (hρC : 0 ≤ ρ * C_bar) (t : ℕ) :
    alg2Omega c ρ C_bar W t = omega c ρ C_bar W t :=
  (alg2State_correct c hW hρC t).1

/-- Algorithm 2 returns the exact EIRP budget $\Gamma_t$ at every period $t \ge 0$
(`EIRP_control_arxiv.tex:261-279`, `\label{alg:iterative}`). -/
theorem alg2Budget_eq_budget (c : ℕ → ℝ) {ρ C_bar : ℝ} {W : ℕ}
    (hW : 0 < W) (hρC : 0 ≤ ρ * C_bar) (t : ℕ) :
    alg2Budget c ρ C_bar W t = budget c ρ C_bar W t := by
  rw [alg2Budget_def, budget_def, alg2Omega_eq_omega c hW hρC t]

/-! ### Section III-C: Low-Complexity Conservative Approximation and Algorithm 3 -/

/-- The conservative window excess
$\widetilde{\Omega}_t := \sum_{i=1}^{\min(t, W-1)} [c_{t-i} - \rho \overline{C}]^+$
(`EIRP_control_arxiv.tex:292-295`, Eq. (13)). -/
def conservativeOmega (c : ℕ → ℝ) (ρ C_bar : ℝ) (W t : ℕ) : ℝ :=
  ∑ i ∈ Finset.Icc 1 (min t (W - 1)), (c (t - i) - ρ * C_bar)⁺

lemma conservativeOmega_def (c : ℕ → ℝ) (ρ C_bar : ℝ) (W t : ℕ) :
    conservativeOmega c ρ C_bar W t =
      ∑ i ∈ Finset.Icc 1 (min t (W - 1)), (c (t - i) - ρ * C_bar)⁺ := by rfl

@[simp]
lemma conservativeOmega_zero_time (c : ℕ → ℝ) (ρ C_bar : ℝ) (W : ℕ) :
    conservativeOmega c ρ C_bar W 0 = 0 := by
  simp [conservativeOmega]

lemma conservativeOmega_nonneg (c : ℕ → ℝ) (ρ C_bar : ℝ) (W t : ℕ) :
    0 ≤ conservativeOmega c ρ C_bar W t :=
  Finset.sum_nonneg (fun _ _ ↦ posPart_nonneg _)

/-- The conservative EIRP budget
$\widetilde{\Gamma}_t := \rho \overline{C} + \overline{C}(1 - \rho) W - \widetilde{\Omega}_t$
(`EIRP_control_arxiv.tex:298`, Eq. (14)). -/
def conservativeBudget (c : ℕ → ℝ) (ρ C_bar : ℝ) (W t : ℕ) : ℝ :=
  ρ * C_bar + C_bar * (1 - ρ) * (W : ℝ) - conservativeOmega c ρ C_bar W t

lemma conservativeBudget_def (c : ℕ → ℝ) (ρ C_bar : ℝ) (W t : ℕ) :
    conservativeBudget c ρ C_bar W t =
      ρ * C_bar + C_bar * (1 - ρ) * (W : ℝ) - conservativeOmega c ρ C_bar W t := by rfl

/-- The exact window excess $\Omega_t$ never exceeds the conservative window excess
$\widetilde{\Omega}_t$ (`EIRP_control_arxiv.tex:532-533`). -/
theorem omega_le_conservativeOmega (c : ℕ → ℝ) (ρ C_bar : ℝ) (W t : ℕ) :
    omega c ρ C_bar W t ≤ conservativeOmega c ρ C_bar W t := by
  rw [omega_def, omegaN_le_iff]
  intro k hk
  rw [excessSum_def, conservativeOmega_def]
  calc ∑ i ∈ Finset.Icc 1 k, (c (t - i) - ρ * C_bar)
      ≤ ∑ i ∈ Finset.Icc 1 k, (c (t - i) - ρ * C_bar)⁺ :=
        Finset.sum_le_sum (fun i _ ↦ le_posPart _)
    _ ≤ ∑ i ∈ Finset.Icc 1 (min t (W - 1)), (c (t - i) - ρ * C_bar)⁺ :=
        Finset.sum_le_sum_of_subset_of_nonneg (Finset.Icc_subset_Icc_right hk)
          (fun _ _ _ ↦ posPart_nonneg _)

/-- Proposition 3 (`\label{prop:legacy}`, `EIRP_control_arxiv.tex:302-304, 529-538`):
The conservative EIRP budget $\widetilde{\Gamma}_t$ is at most the exact EIRP budget $\Gamma_t$
for all periods $t \ge 0$. -/
theorem prop3_conservativeBudget_le_budget (c : ℕ → ℝ) (ρ C_bar : ℝ) (W t : ℕ) :
    conservativeBudget c ρ C_bar W t ≤ budget c ρ C_bar W t := by
  rw [conservativeBudget_def, budget_def]
  linarith [omega_le_conservativeOmega c ρ C_bar W t]

/-- Any control policy satisfying the conservative budget bound
$\rho \overline{C} \le \gamma_t \le \widetilde{\Gamma}_t$ and $0 \le c_t \le \gamma_t$
is a feasible trajectory (`EIRP_control_arxiv.tex:296-306`). -/
theorem isFeasibleTrajectory_of_le_conservativeBudget (c γ : ℕ → ℝ) {ρ C_bar : ℝ} {W : ℕ}
    (hW : 0 < W) (hρC : 0 ≤ ρ * C_bar)
    (h_cap : SatisfiesCap c γ)
    (h_min : SatisfiesMinService γ ρ C_bar)
    (h_cons : ∀ t : ℕ, γ t ≤ conservativeBudget c ρ C_bar W t) :
    IsFeasibleTrajectory c γ ρ C_bar W :=
  prop1_isFeasibleTrajectory_of_le_budget c γ hW hρC h_cap h_min
    (fun t ↦ le_trans (h_cons t) (prop3_conservativeBudget_le_budget c ρ C_bar W t))

/-- Constant-complexity incremental update $\widetilde{\Omega}_t$ of Algorithm 3
(`\label{alg:legacy}`, `EIRP_control_arxiv.tex:311-319`). -/
def alg3Omega (c : ℕ → ℝ) (ρ C_bar : ℝ) (W : ℕ) : ℕ → ℝ
  | 0 => 0
  | t + 1 =>
    alg3Omega c ρ C_bar W t +
      (c t - ρ * C_bar)⁺ -
      (paddedConsumption c ((t : ℤ) + 1 - (W : ℤ)) - ρ * C_bar)⁺

@[simp]
lemma alg3Omega_zero (c : ℕ → ℝ) (ρ C_bar : ℝ) (W : ℕ) :
    alg3Omega c ρ C_bar W 0 = 0 := by rfl

@[simp]
lemma alg3Omega_succ (c : ℕ → ℝ) (ρ C_bar : ℝ) (W t : ℕ) :
    alg3Omega c ρ C_bar W (t + 1) =
      alg3Omega c ρ C_bar W t +
        (c t - ρ * C_bar)⁺ -
        (paddedConsumption c ((t : ℤ) + 1 - (W : ℤ)) - ρ * C_bar)⁺ := by rfl

/-- Constant-complexity conservative budget $\widetilde{\Gamma}_t$ returned by Algorithm 3
(`EIRP_control_arxiv.tex:317`). -/
def alg3Budget (c : ℕ → ℝ) (ρ C_bar : ℝ) (W t : ℕ) : ℝ :=
  ρ * C_bar + C_bar * (1 - ρ) * (W : ℝ) - alg3Omega c ρ C_bar W t

lemma alg3Budget_def (c : ℕ → ℝ) (ρ C_bar : ℝ) (W t : ℕ) :
    alg3Budget c ρ C_bar W t =
      ρ * C_bar + C_bar * (1 - ρ) * (W : ℝ) - alg3Omega c ρ C_bar W t := by rfl

/-- The conservative window excess $\widetilde{\Omega}_t$ satisfies the constant-time one-step
recurrence $\widetilde{\Omega}_{t+1} = \widetilde{\Omega}_t + [c_t - \rho \overline{C}]^+ -
[c_{t + 1 - W} - \rho \overline{C}]^+$ of Algorithm 3 (`EIRP_control_arxiv.tex:316`). -/
theorem conservativeOmega_succ (c : ℕ → ℝ) {ρ C_bar : ℝ} {W : ℕ}
    (hW : 0 < W) (hρC : 0 ≤ ρ * C_bar) (t : ℕ) :
    conservativeOmega c ρ C_bar W (t + 1) =
      conservativeOmega c ρ C_bar W t +
        (c t - ρ * C_bar)⁺ -
        (paddedConsumption c ((t : ℤ) + 1 - (W : ℤ)) - ρ * C_bar)⁺ := by
  rw [conservativeOmega_def, conservativeOmega_def]
  by_cases ht : t < W - 1
  · have hmin1 : min t (W - 1) = t := Nat.min_eq_left (le_of_lt ht)
    have hmin2 : min (t + 1) (W - 1) = t + 1 := Nat.min_eq_left ht
    rw [hmin1, hmin2]
    have h_neg : (t : ℤ) + 1 - (W : ℤ) < 0 := by omega
    rw [paddedConsumption_of_lt_zero c h_neg, zero_sub,
      posPart_eq_zero.mpr (neg_nonpos.mpr hρC), sub_zero]
    have h_split : Finset.Icc 1 (t + 1) = ({1} : Finset ℕ) ∪ Finset.Icc 2 (t + 1) := by
      ext i
      simp only [Finset.mem_Icc, Finset.mem_union, Finset.mem_singleton]
      omega
    have h_disj : Disjoint ({1} : Finset ℕ) (Finset.Icc 2 (t + 1)) := by
      rw [Finset.disjoint_singleton_left, Finset.mem_Icc]
      omega
    rw [h_split, Finset.sum_union h_disj, Finset.sum_singleton, Nat.add_sub_cancel]
    have h_reindex : ∑ i ∈ Finset.Icc 2 (t + 1), (c (t + 1 - i) - ρ * C_bar)⁺ =
        ∑ j ∈ Finset.Icc 1 t, (c (t - j) - ρ * C_bar)⁺ := by
      refine Finset.sum_bij (fun i _ ↦ i - 1) ?_ ?_ ?_ ?_
      · intro i hi
        rw [Finset.mem_Icc] at hi ⊢
        omega
      · intro i₁ hi₁ i₂ hi₂ h_eq
        rw [Finset.mem_Icc] at hi₁ hi₂
        omega
      · intro j hj
        rw [Finset.mem_Icc] at hj
        refine ⟨j + 1, ?_, by omega⟩
        rw [Finset.mem_Icc]
        omega
      · intro i hi
        rw [Finset.mem_Icc] at hi
        have h_sub : t + 1 - i = t - (i - 1) := by omega
        rw [h_sub]
    rw [h_reindex, add_comm]
  · push Not at ht
    have hmin1 : min t (W - 1) = W - 1 := Nat.min_eq_right ht
    have hmin2 : min (t + 1) (W - 1) = W - 1 := Nat.min_eq_right (le_trans ht (Nat.le_succ t))
    rw [hmin1, hmin2]
    have h_eq : (t : ℤ) + 1 - (W : ℤ) = ((t - (W - 1) : ℕ) : ℤ) := by omega
    rw [h_eq, paddedConsumption_natCast]
    rcases eq_or_lt_of_le (Nat.succ_le_of_lt hW) with hW1 | hW2
    · have hW_eq : W - 1 = 0 := by omega
      rw [hW_eq, Nat.sub_zero]
      simp
    · have h_W1 : W - 1 = (W - 2) + 1 := by omega
      rw [h_W1]
      have h_split1 : Finset.Icc 1 (W - 2 + 1) =
          ({1} : Finset ℕ) ∪ Finset.Icc 2 (W - 2 + 1) := by
        ext i
        simp only [Finset.mem_Icc, Finset.mem_union, Finset.mem_singleton]
        omega
      have h_disj1 : Disjoint ({1} : Finset ℕ) (Finset.Icc 2 (W - 2 + 1)) := by
        rw [Finset.disjoint_singleton_left, Finset.mem_Icc]
        omega
      have h_lhs : ∑ i ∈ Finset.Icc 1 (W - 2 + 1), (c (t + 1 - i) - ρ * C_bar)⁺ =
          (c t - ρ * C_bar)⁺ +
            ∑ j ∈ Finset.Icc 1 (W - 2), (c (t - j) - ρ * C_bar)⁺ := by
        rw [h_split1, Finset.sum_union h_disj1, Finset.sum_singleton, Nat.add_sub_cancel]
        congr 1
        refine Finset.sum_bij (fun i _ ↦ i - 1) ?_ ?_ ?_ ?_
        · intro i hi
          rw [Finset.mem_Icc] at hi ⊢
          omega
        · intro i₁ hi₁ i₂ hi₂ h_eq
          rw [Finset.mem_Icc] at hi₁ hi₂
          omega
        · intro j hj
          rw [Finset.mem_Icc] at hj
          refine ⟨j + 1, ?_, by omega⟩
          rw [Finset.mem_Icc]
          omega
        · intro i hi
          rw [Finset.mem_Icc] at hi
          have h_sub : t + 1 - i = t - (i - 1) := by omega
          rw [h_sub]
      have h_split2 : Finset.Icc 1 (W - 2 + 1) =
          Finset.Icc 1 (W - 2) ∪ ({W - 2 + 1} : Finset ℕ) := by
        ext i
        simp only [Finset.mem_Icc, Finset.mem_union, Finset.mem_singleton]
        omega
      have h_disj2 : Disjoint (Finset.Icc 1 (W - 2)) ({W - 2 + 1} : Finset ℕ) := by
        rw [Finset.disjoint_singleton_right, Finset.mem_Icc]
        omega
      have h_rhs : ∑ i ∈ Finset.Icc 1 (W - 2 + 1), (c (t - i) - ρ * C_bar)⁺ =
          (∑ i ∈ Finset.Icc 1 (W - 2), (c (t - i) - ρ * C_bar)⁺) +
            (c (t - (W - 2 + 1)) - ρ * C_bar)⁺ := by
        rw [h_split2, Finset.sum_union h_disj2, Finset.sum_singleton]
      rw [h_lhs, h_rhs]
      ring

/-- Algorithm 3 computes the exact conservative excess $\widetilde{\Omega}_t$ at every period
$t \ge 0$ (`EIRP_control_arxiv.tex:311-319`). -/
theorem alg3Omega_eq_conservativeOmega (c : ℕ → ℝ) {ρ C_bar : ℝ} {W : ℕ}
    (hW : 0 < W) (hρC : 0 ≤ ρ * C_bar) (t : ℕ) :
    alg3Omega c ρ C_bar W t = conservativeOmega c ρ C_bar W t := by
  induction t with
  | zero => simp
  | succ t ih =>
    rw [alg3Omega_succ, ih, conservativeOmega_succ c hW hρC t]

/-- Algorithm 3 returns the conservative budget $\widetilde{\Gamma}_t$ in $O(1)$ operations per
period (`EIRP_control_arxiv.tex:311-319`, `\label{alg:legacy}`). -/
theorem alg3Budget_eq_conservativeBudget (c : ℕ → ℝ) {ρ C_bar : ℝ} {W : ℕ}
    (hW : 0 < W) (hρC : 0 ≤ ρ * C_bar) (t : ℕ) :
    alg3Budget c ρ C_bar W t = conservativeBudget c ρ C_bar W t := by
  rw [alg3Budget_def, conservativeBudget_def, alg3Omega_eq_conservativeOmega c hW hρC t]

/-! ### Exactness and Separation Regimes of the Conservative Budget (Section IV-C) -/

/-- Low-consumption exactness regime (`EIRP_control_arxiv.tex:440-441`):
when $c_{t-i} \le \rho \overline{C}$ for all $1 \le i \le \min(t, W-1)$, both $\Omega_t$ and
$\widetilde{\Omega}_t$ vanish, so $\widetilde{\Gamma}_t = \Gamma_t$. -/
theorem conservativeBudget_eq_budget_of_le (c : ℕ → ℝ) {ρ C_bar : ℝ} {W t : ℕ}
    (h_le : ∀ i ∈ Finset.Icc 1 (min t (W - 1)), c (t - i) ≤ ρ * C_bar) :
    conservativeBudget c ρ C_bar W t = budget c ρ C_bar W t := by
  have h_cons_zero : conservativeOmega c ρ C_bar W t = 0 := by
    rw [conservativeOmega_def]
    refine Finset.sum_eq_zero (fun i hi ↦ ?_)
    exact posPart_eq_zero.mpr (sub_nonpos.mpr (h_le i hi))
  have h_om_zero : omega c ρ C_bar W t = 0 :=
    le_antisymm (by linarith [omega_le_conservativeOmega c ρ C_bar W t])
      (omega_nonneg c ρ C_bar W t)
  rw [conservativeBudget_def, budget_def, h_cons_zero, h_om_zero]

/-- High-consumption exactness regime (`EIRP_control_arxiv.tex:441-442`):
when $c_{t-i} \ge \rho \overline{C}$ for all $1 \le i \le \min(t, W-1)$, the approximate excess
$[c_{t-i} - \rho \overline{C}]^+$ equals $c_{t-i} - \rho \overline{C}$, so
$\widetilde{\Omega}_t = \Omega_t$ and $\widetilde{\Gamma}_t = \Gamma_t$. -/
theorem conservativeBudget_eq_budget_of_ge (c : ℕ → ℝ) {ρ C_bar : ℝ} {W t : ℕ}
    (h_ge : ∀ i ∈ Finset.Icc 1 (min t (W - 1)), ρ * C_bar ≤ c (t - i)) :
    conservativeBudget c ρ C_bar W t = budget c ρ C_bar W t := by
  have h_om_eq : omega c ρ C_bar W t = conservativeOmega c ρ C_bar W t := by
    rw [omega_def, omegaN_eq_excessSum_of_ge c h_ge, excessSum_def, conservativeOmega_def]
    refine Finset.sum_congr rfl (fun i hi ↦ ?_)
    exact (posPart_eq_self.mpr (sub_nonneg.mpr (h_ge i hi))).symm
  rw [conservativeBudget_def, budget_def, h_om_eq]

/-- Middle-load strict separation witness (`EIRP_control_arxiv.tex:442`):
when past consumption fluctuates above and below $\rho \overline{C}$ (here $c_0 = 2$, $c_1 = 0$
with $\rho = 1/2$, $\overline{C} = 2$, $W = 4$, $t = 2$), the exact budget accounts for the
consumption deficit $\rho \overline{C} - c_1 = 1$ whereas $\widetilde{\Gamma}_2$ ignores it,
giving $\widetilde{\Gamma}_2 < \Gamma_2$. -/
theorem exists_conservativeBudget_lt_budget :
    ∃ (c : ℕ → ℝ),
      (∀ s, 0 ≤ c s) ∧
      SatisfiesEmf c 2 4 ∧
      conservativeBudget c (1 / 2) 2 4 2 < budget c (1 / 2) 2 4 2 := by
  let c : ℕ → ℝ := fun s ↦ if s = 0 then 2 else 0
  refine ⟨c, ?_, ?_, ?_⟩
  · intro s
    dsimp only [c]
    split_ifs <;> norm_num
  · rw [satisfiesEmf_iff]
    intro s
    rw [satisfiesEmfAt_iff_windowSum_le (by norm_num : 0 < 4), windowSum_def]
    calc ∑ i ∈ Finset.Icc (s - min s (4 - 1)) s, c i
        ≤ ∑ _i ∈ Finset.Icc (s - min s (4 - 1)) s, (2 : ℝ) := by
          refine Finset.sum_le_sum (fun i _ ↦ ?_)
          dsimp only [c]
          split_ifs <;> norm_num
      _ = ((Finset.Icc (s - min s (4 - 1)) s).card : ℝ) * 2 := by
          rw [Finset.sum_const, nsmul_eq_mul]
      _ ≤ (4 : ℝ) * 2 := by
          have h_card : (Finset.Icc (s - min s (4 - 1)) s).card ≤ 4 := by
            rw [Nat.card_Icc]
            omega
          have h_cast : ((Finset.Icc (s - min s (4 - 1)) s).card : ℝ) ≤ 4 := by
            exact_mod_cast h_card
          linarith
  · rw [conservativeBudget_def, budget_def]
    have h_om_le : omega c (1 / 2) 2 4 2 ≤ 0 := by
      rw [omega_def, omegaN_le_iff]
      intro k hk
      have hk2 : k = 0 ∨ k = 1 ∨ k = 2 := by omega
      rcases hk2 with rfl | rfl | rfl
      · simp
      · rw [excessSum_def]
        norm_num [c]
      · rw [excessSum_def]
        have hIcc : Finset.Icc 1 2 = ({1, 2} : Finset ℕ) := by decide
        rw [hIcc]
        norm_num [c]
    have h_cons_eq : conservativeOmega c (1 / 2) 2 4 2 = 1 := by
      rw [conservativeOmega_def]
      have hmin : min 2 (4 - 1) = 2 := by decide
      have hIcc : Finset.Icc 1 2 = ({1, 2} : Finset ℕ) := by decide
      rw [hmin, hIcc]
      simp only [Finset.sum_pair (by decide : (1 : ℕ) ≠ 2), c]
      have h1 : ((0 : ℝ) - 1 / 2 * 2)⁺ = 0 := posPart_eq_zero.mpr (by norm_num)
      have h2 : ((2 : ℝ) - 1 / 2 * 2)⁺ = 1 := by
        rw [posPart_eq_self.mpr (by norm_num)]
        norm_num
      norm_num [h1, h2]
    linarith

end Papers.arxiv_2404_06624
