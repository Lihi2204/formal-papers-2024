module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Xinlu Zhang, Yansha Deng, Toktam Mahmoodi,
   "Joint Model Pruning and Resource Allocation for Wireless Time-triggered Federated Learning",
   arXiv:2408.01765 (v1), https://arxiv.org/abs/2408.01765, DOI:
   https://doi.org/10.1109/GLOBECOM52923.2024.10901166. Original paper copyright (c) 2024 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2408_01765.SystemModel

import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Closed-Form Optimal Tier Pruning Ratio Under Fixed Bandwidth Allocation

Formalizes Section III.B.1 (`\label{eq25}`, Theorem 2) of Xinlu Zhang, Yansha Deng, and Toktam
Mahmoodi, *Joint Model Pruning and Resource Allocation for Wireless Time-triggered Federated
Learning* (`arXiv:2408.01765v1`):

1. **Closed-form optimal pruning ratio**:
   $\rho^*_{m, k} = \max(0, 1 - (m \Delta T - W_{u, \mathrm{conv}} d)
   / (d \, W_{u, \mathrm{fully}}))$
   where $d = \xi (c_u / f_u) + \hat{q} / R_{m, u}^k$ is `unitWeightDelay`.
2. **Feasibility and optimality (Theorem 2)**: nonnegativity, upper-bound characterization
   $\rho^*_{m, k} \le 1 \iff W_{u, \mathrm{conv}} d \le m \Delta T$, latency satisfaction,
   and unique global minimality for any positive linear convergence objective weight on
   $\rho \in [0, 1]$.
3. **Monotonicity in uplink rate and bandwidth**: antitone dependence of $\rho^*_{m, k}$ on
   the uplink rate $R$ and on the allocated bandwidth share $b_{k, m}$ under Shannon capacity.

## Main declarations

- `Papers.arxiv_2408_01765.optimalPruningRatio`, `optimalPruningRatio_def`,
  `optimalPruningRatio_eq_max_sub`, `optimalPruningRatio_nonneg`
- `Papers.arxiv_2408_01765.optimalPruningRatio_le_one_iff`
- `Papers.arxiv_2408_01765.optimalPruningRatio_le_of_latency_le` (Theorem 2)
- `Papers.arxiv_2408_01765.totalLatency_optimalPruningRatio_le`,
  `optimalPruningRatio_isUniqueMin`
- `Papers.arxiv_2408_01765.uplinkRate_monotone_bandwidth`,
  `optimalPruningRatio_antitone_rate`, `optimalPruningRatio_antitone_bandwidth`

## Source correspondence

Anchored to `conference_main.tex`:
- Section III.B.1 (`\label{eq25}`, Theorem 2): `optimalPruningRatio`,
  `optimalPruningRatio_le_one_iff`, `optimalPruningRatio_le_of_latency_le`,
  `totalLatency_optimalPruningRatio_le`, `optimalPruningRatio_isUniqueMin`,
  `optimalPruningRatio_antitone_rate`, `optimalPruningRatio_antitone_bandwidth`.

## Formalization Notes

None in Section III.B.1.
-/

@[expose] public section

noncomputable section

namespace Papers.arxiv_2408_01765

/-! ### 1. Closed-Form Optimal Tier Pruning Ratio -/

/-- Closed-form optimal tier pruning ratio `\label{eq25}` under fixed uplink rate $R$:
$\rho^*_{m, k} = \max(0, 1 - (m \Delta T - W_{u, \mathrm{conv}} d) / (d \, W_{u, \mathrm{fully}}))$
where $d = \xi (c / f) + \hat{q} / R$ is `unitWeightDelay`. -/
def optimalPruningRatio (m : ℕ) (ΔT Wconv Wfully ξ c f qHat R : ℝ) : ℝ :=
  max 0 (1 - ((m : ℝ) * ΔT - Wconv * unitWeightDelay ξ qHat c f R) /
    (unitWeightDelay ξ qHat c f R * Wfully))

/-- Definitional unfolding of `optimalPruningRatio`. -/
theorem optimalPruningRatio_def (m : ℕ) (ΔT Wconv Wfully ξ c f qHat R : ℝ) :
    optimalPruningRatio m ΔT Wconv Wfully ξ c f qHat R =
      max 0 (1 - ((m : ℝ) * ΔT - Wconv * unitWeightDelay ξ qHat c f R) /
        (unitWeightDelay ξ qHat c f R * Wfully)) := rfl

/-- Separated algebraic form of `optimalPruningRatio` isolating the reciprocal dependence on
`unitWeightDelay`. -/
theorem optimalPruningRatio_eq_max_sub (m : ℕ) (ΔT Wconv Wfully ξ c f qHat R : ℝ)
    (hd : unitWeightDelay ξ qHat c f R ≠ 0) (hfully : Wfully ≠ 0) :
    optimalPruningRatio m ΔT Wconv Wfully ξ c f qHat R =
      max 0 (1 + Wconv / Wfully -
        ((m : ℝ) * ΔT) / (unitWeightDelay ξ qHat c f R * Wfully)) := by
  rw [optimalPruningRatio_def]
  congr 1
  field_simp
  ring

/-- The closed-form optimal pruning ratio `\label{eq25}` is always nonnegative. -/
theorem optimalPruningRatio_nonneg (m : ℕ) (ΔT Wconv Wfully ξ c f qHat R : ℝ) :
    0 ≤ optimalPruningRatio m ΔT Wconv Wfully ξ c f qHat R :=
  le_max_left 0 _

/-- Necessary and sufficient feasibility condition for the optimal pruning ratio `\label{eq25}`
to lie in $[0, 1]$: the unpruned convolutional layer alone must complete within the tier
deadline $m \Delta T$. -/
theorem optimalPruningRatio_le_one_iff {m : ℕ} {ΔT Wconv Wfully ξ c f qHat R : ℝ}
    (hd : 0 < unitWeightDelay ξ qHat c f R) (hfully : 0 < Wfully) :
    optimalPruningRatio m ΔT Wconv Wfully ξ c f qHat R ≤ 1 ↔
      Wconv * unitWeightDelay ξ qHat c f R ≤ (m : ℝ) * ΔT := by
  rw [optimalPruningRatio_def, max_le_iff]
  have hden : 0 < unitWeightDelay ξ qHat c f R * Wfully := mul_pos hd hfully
  constructor
  · rintro ⟨_, hle⟩
    have hdiv : 0 ≤ ((m : ℝ) * ΔT - Wconv * unitWeightDelay ξ qHat c f R) /
        (unitWeightDelay ξ qHat c f R * Wfully) := by linarith
    have hnum : 0 ≤ (m : ℝ) * ΔT - Wconv * unitWeightDelay ξ qHat c f R := by
      rwa [le_div_iff₀ hden, zero_mul] at hdiv
    linarith
  · intro hfeas
    refine ⟨zero_le_one, ?_⟩
    have hdiv : 0 ≤ ((m : ℝ) * ΔT - Wconv * unitWeightDelay ξ qHat c f R) /
        (unitWeightDelay ξ qHat c f R * Wfully) :=
      div_nonneg (sub_nonneg.mpr hfeas) hden.le
    linarith

/-! ### 2. Latency Satisfaction and Optimality (Theorem 2) -/

/-- **Theorem 2**: under positive unit per-weight delay and positive
fully-connected weight count, any nonnegative pruning ratio $\rho \ge 0$ satisfying the tier
latency constraint $\tau_{\mathrm{total}}(\rho) \le m \Delta T$ is bounded below by the
closed-form optimal pruning ratio $\rho^*_{m, k}$. -/
theorem optimalPruningRatio_le_of_latency_le {m : ℕ} {ΔT Wconv Wfully ξ c f qHat R ρ : ℝ}
    (hd : 0 < unitWeightDelay ξ qHat c f R) (hfully : 0 < Wfully) (hρ : 0 ≤ ρ)
    (hlat : totalLatency ξ qHat Wconv Wfully ρ c f R ≤ (m : ℝ) * ΔT) :
    optimalPruningRatio m ΔT Wconv Wfully ξ c f qHat R ≤ ρ := by
  rw [optimalPruningRatio_def, max_le_iff]
  refine ⟨hρ, ?_⟩
  rw [totalLatency_eq_mul] at hlat
  have hden : 0 < unitWeightDelay ξ qHat c f R * Wfully := mul_pos hd hfully
  have hmul : (1 - ρ) * (unitWeightDelay ξ qHat c f R * Wfully) ≤
      (m : ℝ) * ΔT - Wconv * unitWeightDelay ξ qHat c f R := by
    linarith
  have hdiv : 1 - ρ ≤ ((m : ℝ) * ΔT - Wconv * unitWeightDelay ξ qHat c f R) /
      (unitWeightDelay ξ qHat c f R * Wfully) :=
    (le_div_iff₀ hden).mpr hmul
  linarith

/-- Evaluating the total per-round latency at the closed-form optimal pruning ratio
`\label{eq25}` always satisfies the tier latency deadline $m \Delta T$. -/
theorem totalLatency_optimalPruningRatio_le {m : ℕ} {ΔT Wconv Wfully ξ c f qHat R : ℝ}
    (hd : 0 < unitWeightDelay ξ qHat c f R) (hfully : 0 < Wfully) :
    totalLatency ξ qHat Wconv Wfully
      (optimalPruningRatio m ΔT Wconv Wfully ξ c f qHat R) c f R ≤ (m : ℝ) * ΔT := by
  rw [totalLatency_eq_mul, optimalPruningRatio_def]
  set d := unitWeightDelay ξ qHat c f R
  set x := 1 - ((m : ℝ) * ΔT - Wconv * d) / (d * Wfully)
  have hxmax : x ≤ max 0 x := le_max_right 0 x
  have hmono : (Wconv + (1 - max 0 x) * Wfully) * d ≤ (Wconv + (1 - x) * Wfully) * d := by
    have h1 : (1 - max 0 x) * Wfully ≤ (1 - x) * Wfully :=
      mul_le_mul_of_nonneg_right (by linarith) hfully.le
    exact mul_le_mul_of_nonneg_right (by linarith) hd.le
  have heq : (Wconv + (1 - x) * Wfully) * d = (m : ℝ) * ΔT := by
    have hd0 : d ≠ 0 := hd.ne'
    have hf0 : Wfully ≠ 0 := hfully.ne'
    dsimp only [x]
    field_simp
    ring
  linarith

/-- Global optimality and uniqueness of $\rho^*_{m, k}$ for the fixed-bandwidth
linear subproblem of `\label{eq21}`: when the convolutional layer alone satisfies
$W_{u, \mathrm{conv}} d \le m \Delta T$ and the convergence objective weight $\omega > 0$
(such as $\xi \frac{3 L D^2}{(1 - 4 L \delta) M} \frac{S_m^2}{D_m^2}$ in `\label{eq21}`),
$\rho^*_{m, k}$ is feasible in $[0, 1]$, meets the tier deadline $m \Delta T$, and uniquely
minimizes $\omega \rho$ over all feasible $\rho \in [0, 1]$. -/
theorem optimalPruningRatio_isUniqueMin {m : ℕ} {ΔT Wconv Wfully ξ c f qHat R objWeight : ℝ}
    (hd : 0 < unitWeightDelay ξ qHat c f R) (hfully : 0 < Wfully)
    (hfeas : Wconv * unitWeightDelay ξ qHat c f R ≤ (m : ℝ) * ΔT)
    (hw : 0 < objWeight) :
    let ρStar := optimalPruningRatio m ΔT Wconv Wfully ξ c f qHat R
    (0 ≤ ρStar ∧ ρStar ≤ 1) ∧
    totalLatency ξ qHat Wconv Wfully ρStar c f R ≤ (m : ℝ) * ΔT ∧
    ∀ ρ : ℝ, 0 ≤ ρ → ρ ≤ 1 →
      totalLatency ξ qHat Wconv Wfully ρ c f R ≤ (m : ℝ) * ΔT →
      objWeight * ρStar ≤ objWeight * ρ ∧
        (objWeight * ρStar = objWeight * ρ ↔ ρ = ρStar) := by
  dsimp only
  refine ⟨⟨optimalPruningRatio_nonneg m ΔT Wconv Wfully ξ c f qHat R,
    (optimalPruningRatio_le_one_iff hd hfully).mpr hfeas⟩,
    totalLatency_optimalPruningRatio_le hd hfully, ?_⟩
  intro ρ hρ0 _ hlat
  have hle : optimalPruningRatio m ΔT Wconv Wfully ξ c f qHat R ≤ ρ :=
    optimalPruningRatio_le_of_latency_le hd hfully hρ0 hlat
  refine ⟨mul_le_mul_of_nonneg_left hle hw.le, ?_⟩
  rw [mul_right_inj' hw.ne', eq_comm]

/-! ### 3. Monotonicity in Uplink Rate and Allocated Bandwidth -/

/-- Shannon uplink rate `\label{eq13}` is monotone nondecreasing in the allocated bandwidth
share $b$ when $B, p, g, N_0 \ge 0$. -/
theorem uplinkRate_monotone_bandwidth {b₁ b₂ B p g N0 : ℝ}
    (hB : 0 ≤ B) (hp : 0 ≤ p) (hg : 0 ≤ g) (hN0 : 0 ≤ N0) (hb : b₁ ≤ b₂) :
    uplinkRate b₁ B p g N0 ≤ uplinkRate b₂ B p g N0 := by
  rw [uplinkRate_def, uplinkRate_def, mul_assoc b₁, mul_assoc b₂]
  have hsnr : 1 ≤ 1 + p * g / N0 :=
    le_add_of_nonneg_right (div_nonneg (mul_nonneg hp hg) hN0)
  have hlog : 0 ≤ Real.logb 2 (1 + p * g / N0) := Real.logb_nonneg (by norm_num) hsnr
  exact mul_le_mul_of_nonneg_right hb (mul_nonneg hB hlog)

/-- Higher uplink transmission rate $R_1 \le R_2$ reduces `unitWeightDelay` and therefore
decreases (antitone) the closed-form optimal pruning ratio `\label{eq25}`. -/
theorem optimalPruningRatio_antitone_rate {m : ℕ} {ΔT Wconv Wfully ξ c f qHat R₁ R₂ : ℝ}
    (hΔ : 0 ≤ ΔT) (hfully : 0 < Wfully) (hq : 0 ≤ qHat)
    (hd₂ : 0 < unitWeightDelay ξ qHat c f R₂)
    (hR₁ : 0 < R₁) (hR : R₁ ≤ R₂) :
    optimalPruningRatio m ΔT Wconv Wfully ξ c f qHat R₂ ≤
      optimalPruningRatio m ΔT Wconv Wfully ξ c f qHat R₁ := by
  have hd_le : unitWeightDelay ξ qHat c f R₂ ≤ unitWeightDelay ξ qHat c f R₁ := by
    rw [unitWeightDelay_def, unitWeightDelay_def]
    exact add_le_add le_rfl (div_le_div_of_nonneg_left hq hR₁ hR)
  have hd₁ : 0 < unitWeightDelay ξ qHat c f R₁ := lt_of_lt_of_le hd₂ hd_le
  rw [optimalPruningRatio_eq_max_sub m ΔT Wconv Wfully ξ c f qHat R₂ hd₂.ne' hfully.ne',
    optimalPruningRatio_eq_max_sub m ΔT Wconv Wfully ξ c f qHat R₁ hd₁.ne' hfully.ne']
  have hmΔ : 0 ≤ (m : ℝ) * ΔT := mul_nonneg (Nat.cast_nonneg m) hΔ
  have hden_pos : 0 < unitWeightDelay ξ qHat c f R₂ * Wfully := mul_pos hd₂ hfully
  have hden_le : unitWeightDelay ξ qHat c f R₂ * Wfully ≤
      unitWeightDelay ξ qHat c f R₁ * Wfully :=
    mul_le_mul_of_nonneg_right hd_le hfully.le
  have hfrac : ((m : ℝ) * ΔT) / (unitWeightDelay ξ qHat c f R₁ * Wfully) ≤
      ((m : ℝ) * ΔT) / (unitWeightDelay ξ qHat c f R₂ * Wfully) :=
    div_le_div_of_nonneg_left hmΔ hden_pos hden_le
  exact max_le_max_left 0 (sub_le_sub_left hfrac _)

/-- Increasing the allocated bandwidth share $b_1 \le b_2$ increases the Shannon uplink rate
`\label{eq13}` and therefore decreases (antitone) the closed-form optimal pruning ratio
`\label{eq25}`. -/
theorem optimalPruningRatio_antitone_bandwidth {m : ℕ}
    {ΔT Wconv Wfully ξ c f qHat b₁ b₂ B p g N0 : ℝ}
    (hΔ : 0 ≤ ΔT) (hfully : 0 < Wfully) (hξ : 0 < ξ) (hq : 0 < qHat) (hc : 0 < c)
    (hf : 0 < f) (hb₁ : 0 < b₁) (hB : 0 < B) (hp : 0 < p) (hg : 0 < g) (hN0 : 0 < N0)
    (hb : b₁ ≤ b₂) :
    optimalPruningRatio m ΔT Wconv Wfully ξ c f qHat (uplinkRate b₂ B p g N0) ≤
      optimalPruningRatio m ΔT Wconv Wfully ξ c f qHat (uplinkRate b₁ B p g N0) := by
  have hb₂ : 0 < b₂ := lt_of_lt_of_le hb₁ hb
  have hR₁ : 0 < uplinkRate b₁ B p g N0 := uplinkRate_pos hb₁ hB hp hg hN0
  have hR₂ : 0 < uplinkRate b₂ B p g N0 := uplinkRate_pos hb₂ hB hp hg hN0
  have hd₂ : 0 < unitWeightDelay ξ qHat c f (uplinkRate b₂ B p g N0) :=
    unitWeightDelay_pos hξ hq hc hf hR₂
  have hR : uplinkRate b₁ B p g N0 ≤ uplinkRate b₂ B p g N0 :=
    uplinkRate_monotone_bandwidth hB.le hp.le hg.le hN0.le hb
  exact optimalPruningRatio_antitone_rate hΔ hfully hq.le hd₂ hR₁ hR

end Papers.arxiv_2408_01765
