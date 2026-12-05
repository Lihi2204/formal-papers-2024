module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jaehyup Seong, Juha Park, Dong-Hyun Jung,
   Jeonghun Park, Wonjae Shin, "Rate-Splitting for Joint Unicast and Multicast Transmission in
   LEO Satellite Networks with Non-Uniform Traffic Demand", arXiv:2408.02872 (v1),
   https://arxiv.org/abs/2408.02872v1. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2408_02872.ProblemFormulation

/-!
# LogSumExp Smoothing, Fractional Common-Rate Allocation, and NEPv Eigenvalue Scalars

Formalization of the second half of Section III-A (LogSumExp smoothing of the minimum common rate,
fractional common-rate portion parameterization, and unconstrained Problem $\mathscr{P}_5$
equivalence with $\mathscr{P}_4$) together with the shared KKT eigenvalue scalars
$\lambda(\bar{\mathbf{f}}, \mathbf{v})$, $\lambda_{\sf num}(\bar{\mathbf{f}}, \mathbf{v})$, and
$\lambda_{\sf den}(\bar{\mathbf{f}}, \mathbf{v})$ from Section III-B (equations (43)–(45)) of
Jaehyup Seong, Juha Park, Dong-Hyun Jung, Jeonghun Park, and Wonjae Shin, *Rate-Splitting for
Joint Unicast and Multicast Transmission in LEO Satellite Networks with Non-Uniform Traffic Demand*
(`arXiv:2408.02872v1`).

## Main declarations

* **LogSumExp smooth minimum approximation (Section III-A, Eq. (34))**:
  * `Papers.arxiv_2408_02872.noumLogSumExp`,
    `Papers.arxiv_2408_02872.noumLogSumExp_eq_log_rpow`,
    `Papers.arxiv_2408_02872.noumLogSumExp_ge_infi`,
    `Papers.arxiv_2408_02872.noumLogSumExp_le_infi_add`,
    `Papers.arxiv_2408_02872.noumLogSumExp_tendsto_infi`.
* **Fractional common-rate allocation and $\mathscr{P}_4 \leftrightarrow \mathscr{P}_5$
  equivalence (Section III-A, Eqs. (35)–(38))**:
  * `Papers.arxiv_2408_02872.noumMatrixE`, `Papers.arxiv_2408_02872.noumPortionRatio`,
    `Papers.arxiv_2408_02872.noumCommonPortionUnicast`,
    `Papers.arxiv_2408_02872.noumCommonPortionMulticast`.
  * `Papers.arxiv_2408_02872.IsNoumP4Feasible`,
    `Papers.arxiv_2408_02872.noumP5Objective`,
    `Papers.arxiv_2408_02872.isNoumP4Feasible_noumCommonPortion`,
    `Papers.arxiv_2408_02872.IsNoumP4Feasible.exists_noumCommonPortion`.
* **KKT exponential eigenvalue scalars (Section III-B, Eqs. (43)–(45))**:
  * `Papers.arxiv_2408_02872.noumLambda`,
    `Papers.arxiv_2408_02872.noumLambdaNum`,
    `Papers.arxiv_2408_02872.noumLambdaDen`,
    `Papers.arxiv_2408_02872.noumLambda_eq_exp_neg_noumP5Objective`,
    `Papers.arxiv_2408_02872.noumLambda_mul_noumLambdaDen`,
    `Papers.arxiv_2408_02872.noumLambda_le_iff_noumP5Objective_ge`,
    `Papers.arxiv_2408_02872.noumLambda_lt_iff_noumP5Objective_gt`.

## Source correspondence

In `arXiv.tex` (Section III-A, lines 940–1008, and Section III-B,
lines 1232–1250 and 1455–1456):
*  (Eq. (34)): `noumLogSumExp`, `noumLogSumExp_eq_log_rpow`,
  `noumLogSumExp_ge_infi`, `noumLogSumExp_le_infi_add`, `noumLogSumExp_tendsto_infi`.
* , , ,  (Eqs. (34a)–(38)):
  `noumMatrixE`, `noumPortionRatio`, `noumPortionRatio_eq_quadForm`, `sum_noumPortionRatio`,
  `noumCommonPortionUnicast`, `noumCommonPortionMulticast`, `IsNoumP4Feasible`, `noumP5Objective`,
  `isNoumP4Feasible_noumCommonPortion`, `IsNoumP4Feasible.exists_noumCommonPortion`.
* , ,  (Eqs. (43)–(45) and lines 1455–1456):
  `noumLambda`, `noumLambdaNum`, `noumLambdaDen`, `noumLambda_eq_exp_neg_noumP5Objective`,
  `noumLambda_mul_noumLambdaDen`, `noumLambda_le_iff_noumP5Objective_ge`,
  `noumLambda_lt_iff_noumP5Objective_gt`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2408_02872

open scoped BigOperators

/-! ### LogSumExp Smoothing and Fractional Common-Rate Allocation -/

section LogSumExpAndFractional

variable {K Nt : ℕ}

/-- Smooth LogSumExp minimum approximation of a rate vector $\mathbf{r} \in \mathbb{R}^K$ with
smoothing parameter $\alpha \in \mathbb{R}$ (Eq. (34), ). -/
noncomputable def noumLogSumExp (α : ℝ) (r : Fin K → ℝ) : ℝ :=
  -α * Real.log ((1 / (K : ℝ)) * ∑ i : Fin K, Real.exp (-(1 / α) * r i))

theorem noumLogSumExp_def (α : ℝ) (r : Fin K → ℝ) :
    noumLogSumExp α r =
      -α * Real.log ((1 / (K : ℝ)) * ∑ i : Fin K, Real.exp (-(1 / α) * r i)) := by rfl

private theorem avg_exp_pos [NeZero K] (α : ℝ) (r : Fin K → ℝ) :
    0 < (1 / (K : ℝ)) * ∑ i : Fin K, Real.exp (-(1 / α) * r i) := by
  have hK : 0 < (K : ℝ) := Nat.cast_pos.mpr (NeZero.pos K)
  have hsum : 0 < ∑ i : Fin K, Real.exp (-(1 / α) * r i) :=
    Finset.sum_pos (fun i _ ↦ Real.exp_pos _) Finset.univ_nonempty
  positivity

/-- Power-inside-logarithm form of the LogSumExp approximation matching the notation of
Eq. (34). -/
theorem noumLogSumExp_eq_log_rpow [NeZero K] (α : ℝ) (r : Fin K → ℝ) :
    noumLogSumExp α r =
      Real.log (((1 / (K : ℝ)) * ∑ i : Fin K, Real.exp (-(1 / α) * r i)) ^ (-α)) := by
  rw [noumLogSumExp_def, Real.log_rpow (avg_exp_pos α r)]

/-- Lower sandwich bound for the normalized LogSumExp approximation: for $K \geq 1$ and
$\alpha > 0$, $\min_{i \in \mathcal{K}} r_i \leq \mathrm{LSE}_\alpha(\mathbf{r})$. -/
theorem noumLogSumExp_ge_infi [NeZero K] {α : ℝ} (hα : 0 < α) (r : Fin K → ℝ) :
    (⨅ i : Fin K, r i) ≤ noumLogSumExp α r := by
  unfold noumLogSumExp
  set m := ⨅ i : Fin K, r i
  have hK : 0 < (K : ℝ) := Nat.cast_pos.mpr (NeZero.pos K)
  have hsum_le : (∑ i : Fin K, Real.exp (-(1 / α) * r i)) ≤
      (K : ℝ) * Real.exp (-(1 / α) * m) := by
    calc (∑ i : Fin K, Real.exp (-(1 / α) * r i))
        ≤ ∑ _i : Fin K, Real.exp (-(1 / α) * m) := by
          refine Finset.sum_le_sum fun i _ ↦ Real.exp_le_exp.mpr ?_
          have hmi : m ≤ r i := ciInf_le (Set.finite_range r).bddBelow i
          have hinv : 0 ≤ 1 / α := by positivity
          linarith [mul_le_mul_of_nonneg_left hmi hinv]
      _ = (K : ℝ) * Real.exp (-(1 / α) * m) := by simp
  have havg_le : (1 / (K : ℝ)) * (∑ i : Fin K, Real.exp (-(1 / α) * r i)) ≤
      Real.exp (-(1 / α) * m) := by
    calc (1 / (K : ℝ)) * (∑ i : Fin K, Real.exp (-(1 / α) * r i))
        ≤ (1 / (K : ℝ)) * ((K : ℝ) * Real.exp (-(1 / α) * m)) :=
          mul_le_mul_of_nonneg_left hsum_le (by positivity)
      _ = Real.exp (-(1 / α) * m) := by
          rw [← mul_assoc, one_div_mul_cancel hK.ne', one_mul]
  have hlog : Real.log ((1 / (K : ℝ)) * ∑ i : Fin K, Real.exp (-(1 / α) * r i)) ≤
      -(1 / α) * m := by
    calc Real.log ((1 / (K : ℝ)) * ∑ i : Fin K, Real.exp (-(1 / α) * r i))
        ≤ Real.log (Real.exp (-(1 / α) * m)) :=
          Real.log_le_log (avg_exp_pos α r) havg_le
      _ = -(1 / α) * m := Real.log_exp _
  have hmul : -α * (-(1 / α) * m) ≤
      -α * Real.log ((1 / (K : ℝ)) * ∑ i : Fin K, Real.exp (-(1 / α) * r i)) :=
    mul_le_mul_of_nonpos_left hlog (by linarith)
  have hcancel : -α * (-(1 / α) * m) = m := by field_simp [hα.ne']
  linarith

/-- Upper sandwich bound for the normalized LogSumExp approximation: for $K \geq 1$ and
$\alpha > 0$,
$\mathrm{LSE}_\alpha(\mathbf{r}) \leq \min_{i \in \mathcal{K}} r_i + \alpha \log K$. -/
theorem noumLogSumExp_le_infi_add [NeZero K] {α : ℝ} (hα : 0 < α) (r : Fin K → ℝ) :
    noumLogSumExp α r ≤ (⨅ i : Fin K, r i) + α * Real.log (K : ℝ) := by
  unfold noumLogSumExp
  set m := ⨅ i : Fin K, r i
  have hK : 0 < (K : ℝ) := Nat.cast_pos.mpr (NeZero.pos K)
  obtain ⟨i₀, hi₀⟩ : ∃ i₀ : Fin K, r i₀ = m := exists_eq_ciInf_of_finite
  have hsingle : Real.exp (-(1 / α) * m) ≤ ∑ i : Fin K, Real.exp (-(1 / α) * r i) := by
    rw [← hi₀]
    exact Finset.single_le_sum (f := fun i ↦ Real.exp (-(1 / α) * r i))
      (fun i _ ↦ (Real.exp_pos _).le) (Finset.mem_univ i₀)
  have havg_ge : (1 / (K : ℝ)) * Real.exp (-(1 / α) * m) ≤
      (1 / (K : ℝ)) * ∑ i : Fin K, Real.exp (-(1 / α) * r i) :=
    mul_le_mul_of_nonneg_left hsingle (by positivity)
  have hpos_lhs : 0 < (1 / (K : ℝ)) * Real.exp (-(1 / α) * m) := by positivity
  have hlog : -Real.log (K : ℝ) + (-(1 / α) * m) ≤
      Real.log ((1 / (K : ℝ)) * ∑ i : Fin K, Real.exp (-(1 / α) * r i)) := by
    have hlog_eq : Real.log ((1 / (K : ℝ)) * Real.exp (-(1 / α) * m)) =
        -Real.log (K : ℝ) + (-(1 / α) * m) := by
      rw [Real.log_mul (by positivity) (Real.exp_pos _).ne', one_div, Real.log_inv, Real.log_exp]
    rw [← hlog_eq]
    exact Real.log_le_log hpos_lhs havg_ge
  have hmul : -α * Real.log ((1 / (K : ℝ)) * ∑ i : Fin K, Real.exp (-(1 / α) * r i)) ≤
      -α * (-Real.log (K : ℝ) + (-(1 / α) * m)) :=
    mul_le_mul_of_nonpos_left hlog (by linarith)
  have hcancel : -α * (-Real.log (K : ℝ) + (-(1 / α) * m)) = m + α * Real.log (K : ℝ) := by
    have : -α * (-(1 / α) * m) = m := by field_simp [hα.ne']
    linarith [show -α * (-Real.log (K : ℝ) + (-(1 / α) * m)) =
      α * Real.log (K : ℝ) + (-α * (-(1 / α) * m)) by ring]
  linarith

/-- As the smoothing parameter $\alpha \to 0^+$, the LogSumExp approximation converges to the exact
minimum $\min_{i \in \mathcal{K}} r_i$ (Eq. (34), , line 949). -/
theorem noumLogSumExp_tendsto_infi [NeZero K] (r : Fin K → ℝ) :
    Filter.Tendsto (fun α ↦ noumLogSumExp α r) (nhdsWithin 0 (Set.Ioi 0))
      (nhds (⨅ i : Fin K, r i)) := by
  have hlow : ∀ᶠ α in nhdsWithin 0 (Set.Ioi 0), (⨅ i : Fin K, r i) ≤ noumLogSumExp α r := by
    filter_upwards [self_mem_nhdsWithin] with α hα
    exact noumLogSumExp_ge_infi hα r
  have hhigh : ∀ᶠ α in nhdsWithin 0 (Set.Ioi 0),
      noumLogSumExp α r ≤ (⨅ i : Fin K, r i) + α * Real.log (K : ℝ) := by
    filter_upwards [self_mem_nhdsWithin] with α hα
    exact noumLogSumExp_le_infi_add hα r
  have htend_high : Filter.Tendsto (fun α : ℝ ↦ (⨅ i : Fin K, r i) + α * Real.log (K : ℝ))
      (nhdsWithin 0 (Set.Ioi 0)) (nhds (⨅ i : Fin K, r i)) := by
    have hcont : Continuous (fun α : ℝ ↦ (⨅ i : Fin K, r i) + α * Real.log (K : ℝ)) := by
      fun_prop
    simpa using hcont.tendsto 0 |>.mono_left nhdsWithin_le_nhds
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds htend_high hlow hhigh

/-- Non-negativity of the LogSumExp approximation whenever all components $r_i \geq 0$ and
$\alpha > 0$. -/
theorem noumLogSumExp_nonneg [NeZero K] {α : ℝ} (hα : 0 < α) {r : Fin K → ℝ}
    (hr : ∀ i : Fin K, 0 ≤ r i) :
    0 ≤ noumLogSumExp α r :=
  (Real.iInf_nonneg hr).trans (noumLogSumExp_ge_infi hα r)

/-- Unit diagonal matrix $\mathbf{E}_m \in \mathbb{R}^{(K+1) \times (K+1)}$ whose $(m, m)$-th entry
is $1$ and all other entries are $0$ (Section III-A, line 984). -/
def noumMatrixE (m : Fin (K + 1)) : Matrix (Fin (K + 1)) (Fin (K + 1)) ℝ :=
  Matrix.single m m 1

theorem noumMatrixE_def (m : Fin (K + 1)) :
    noumMatrixE m = Matrix.single m m 1 := by rfl

@[simp, grind =]
theorem noumMatrixE_apply (m i j : Fin (K + 1)) :
    noumMatrixE m i j = if m = i ∧ m = j then 1 else 0 := by rfl

/-- Fractional common-rate portion ratio $v_m^2 / \sum_{j=1}^{K+1} v_j^2$ associated with auxiliary
allocation vector $\mathbf{v} \in \mathbb{R}^{K+1}$ and stream index $m \in \mathrm{Fin}(K+1)$
(Eqs. (35)–(36), lines 993–995). -/
noncomputable def noumPortionRatio (v : Fin (K + 1) → ℝ) (m : Fin (K + 1)) : ℝ :=
  (v m) ^ 2 / ∑ j : Fin (K + 1), (v j) ^ 2

theorem noumPortionRatio_def (v : Fin (K + 1) → ℝ) (m : Fin (K + 1)) :
    noumPortionRatio v m = (v m) ^ 2 / ∑ j : Fin (K + 1), (v j) ^ 2 := by rfl

/-- Scale invariance of `noumPortionRatio` under nonzero real scaling
$\mathbf{v} \mapsto c\mathbf{v}$. -/
theorem noumPortionRatio_smul {c : ℝ} (hc : c ≠ 0) (v : Fin (K + 1) → ℝ) (m : Fin (K + 1)) :
    noumPortionRatio (c • v) m = noumPortionRatio v m := by
  rw [noumPortionRatio_def, noumPortionRatio_def]
  have hsum : (∑ j : Fin (K + 1), (c * v j) ^ 2) = c ^ 2 * ∑ j : Fin (K + 1), (v j) ^ 2 := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ ↦ by ring
  simp only [Pi.smul_apply, smul_eq_mul, hsum]
  rw [show (c * v m) ^ 2 = c ^ 2 * (v m) ^ 2 by ring]
  exact mul_div_mul_left _ _ (pow_ne_zero 2 hc)

/-- Quadratic-form representation of the portion ratio (Section III-A, line 993):
$(\mathbf{v}^{\sf T} \mathbf{E}_m \mathbf{v}) / (\mathbf{v}^{\sf T} \mathbf{v}) =
v_m^2 / \sum_{j=1}^{K+1} v_j^2$. -/
theorem noumPortionRatio_eq_quadForm (v : Fin (K + 1) → ℝ) (m : Fin (K + 1)) :
    (v ⬝ᵥ (noumMatrixE m).mulVec v) / (v ⬝ᵥ v) = noumPortionRatio v m := by
  unfold noumPortionRatio noumMatrixE
  congr 1
  · rw [Matrix.single_mulVec, dotProduct, Finset.sum_eq_single m]
    · simp [sq]
    · intro i _ him; simp [Function.update_of_ne him]
    · intro hm; exact (hm (Finset.mem_univ m)).elim
  · simp [dotProduct, sq]

/-- Each portion ratio $v_m^2 / \sum_j v_j^2$ is non-negative (Section III-A, line 993). -/
theorem noumPortionRatio_nonneg (v : Fin (K + 1) → ℝ) (m : Fin (K + 1)) :
    0 ≤ noumPortionRatio v m := by
  unfold noumPortionRatio
  exact div_nonneg (sq_nonneg _) (Finset.sum_nonneg fun j _ ↦ sq_nonneg _)

/-- Each portion ratio $v_m^2 / \sum_j v_j^2$ is at most $1$ (Section III-A, line 993). -/
theorem noumPortionRatio_le_one (v : Fin (K + 1) → ℝ) (m : Fin (K + 1)) :
    noumPortionRatio v m ≤ 1 := by
  unfold noumPortionRatio
  by_cases hsum : (∑ j : Fin (K + 1), (v j) ^ 2) = 0
  · simp [hsum]
  · have hpos : 0 < ∑ j : Fin (K + 1), (v j) ^ 2 :=
      lt_of_le_of_ne (Finset.sum_nonneg fun j _ ↦ sq_nonneg _) (Ne.symm hsum)
    rw [div_le_one hpos]
    exact Finset.single_le_sum (f := fun j ↦ (v j) ^ 2) (fun j _ ↦ sq_nonneg _) (Finset.mem_univ m)

/-- For any nonzero vector $\mathbf{v} \neq 0$, the $K + 1$ portion ratios sum to $1$
(Section III-A, line 995). -/
theorem sum_noumPortionRatio {v : Fin (K + 1) → ℝ} (hv : v ≠ 0) :
    (∑ m : Fin (K + 1), noumPortionRatio v m) = 1 := by
  unfold noumPortionRatio
  simp_rw [div_eq_mul_inv, ← Finset.sum_mul]
  obtain ⟨m₀, hm₀⟩ := Function.ne_iff.mp hv
  have hpos : 0 < ∑ j : Fin (K + 1), (v j) ^ 2 :=
    Finset.sum_pos' (fun j _ ↦ sq_nonneg _) ⟨m₀, Finset.mem_univ m₀, sq_pos_of_ne_zero hm₀⟩
  exact mul_inv_cancel₀ hpos.ne'

/-- Fractional common-rate portion $C_j(\bar{\mathbf{f}}, \mathbf{v})$ allocated to user $j$'s
unicast message (Eq. (35)). -/
noncomputable def noumCommonPortionUnicast (a : Fin K → Fin Nt → ℂ) (γ : Fin K → ℝ) (σnSq P α : ℝ)
    (fBar : Fin (K + 1) × Fin Nt → ℂ) (v : Fin (K + 1) → ℝ) (j : Fin K) : ℝ :=
  noumPortionRatio v (Fin.castSucc j) *
    noumLogSumExp α (noumRayleighCommonRate a γ σnSq P fBar)

theorem noumCommonPortionUnicast_def (a : Fin K → Fin Nt → ℂ) (γ : Fin K → ℝ) (σnSq P α : ℝ)
    (fBar : Fin (K + 1) × Fin Nt → ℂ) (v : Fin (K + 1) → ℝ) (j : Fin K) :
    noumCommonPortionUnicast a γ σnSq P α fBar v j =
      noumPortionRatio v (Fin.castSucc j) *
        noumLogSumExp α (noumRayleighCommonRate a γ σnSq P fBar) := by rfl

/-- Fractional common-rate portion $C_{\sf mc}(\bar{\mathbf{f}}, \mathbf{v})$ allocated to the
multicast message (Eq. (36)). -/
noncomputable def noumCommonPortionMulticast (a : Fin K → Fin Nt → ℂ) (γ : Fin K → ℝ)
    (σnSq P α : ℝ) (fBar : Fin (K + 1) × Fin Nt → ℂ) (v : Fin (K + 1) → ℝ) : ℝ :=
  noumPortionRatio v (Fin.last K) *
    noumLogSumExp α (noumRayleighCommonRate a γ σnSq P fBar)

theorem noumCommonPortionMulticast_def (a : Fin K → Fin Nt → ℂ) (γ : Fin K → ℝ) (σnSq P α : ℝ)
    (fBar : Fin (K + 1) × Fin Nt → ℂ) (v : Fin (K + 1) → ℝ) :
    noumCommonPortionMulticast a γ σnSq P α fBar v =
      noumPortionRatio v (Fin.last K) *
        noumLogSumExp α (noumRayleighCommonRate a γ σnSq P fBar) := by rfl

/-- For any $\mathbf{v} \neq 0$, the fractional unicast and multicast common-rate allocations
automatically satisfy the equality constraint (34a) of Problem
$\mathscr{P}_4$. -/
theorem sum_noumCommonPortionUnicast_add_multicast (a : Fin K → Fin Nt → ℂ) (γ : Fin K → ℝ)
    (σnSq P α : ℝ) (fBar : Fin (K + 1) × Fin Nt → ℂ) {v : Fin (K + 1) → ℝ} (hv : v ≠ 0) :
    (∑ j : Fin K, noumCommonPortionUnicast a γ σnSq P α fBar v j) +
      noumCommonPortionMulticast a γ σnSq P α fBar v =
      noumLogSumExp α (noumRayleighCommonRate a γ σnSq P fBar) := by
  unfold noumCommonPortionUnicast noumCommonPortionMulticast
  rw [← Finset.sum_mul, ← add_mul, ← Fin.sum_univ_castSucc, sum_noumPortionRatio hv, one_mul]

/-- The fractional unicast common-rate allocation $C_j(\bar{\mathbf{f}}, \mathbf{v})$ satisfies the
non-negativity constraint (34b) when $K \geq 1$, $\alpha > 0$,
$\gamma_k \geq 0$, $\sigma_n^2 > 0$, and $P > 0$. -/
theorem noumCommonPortionUnicast_nonneg [NeZero K] (a : Fin K → Fin Nt → ℂ) (γ : Fin K → ℝ)
    (σnSq P : ℝ) {α : ℝ} (hα : 0 < α)
    (hγ : ∀ k : Fin K, 0 ≤ γ k) (hσ : 0 < σnSq) (hP : 0 < P)
    (fBar : Fin (K + 1) × Fin Nt → ℂ) (v : Fin (K + 1) → ℝ) (j : Fin K) :
    0 ≤ noumCommonPortionUnicast a γ σnSq P α fBar v j :=
  mul_nonneg (noumPortionRatio_nonneg v (Fin.castSucc j))
    (noumLogSumExp_nonneg hα fun k ↦
      noumRayleighCommonRate_nonneg a γ σnSq P fBar k (hγ k) hσ hP)

/-- The fractional multicast common-rate allocation $C_{\sf mc}(\bar{\mathbf{f}}, \mathbf{v})$
satisfies the non-negativity constraint (34b) when $K \geq 1$, $\alpha > 0$,
$\gamma_k \geq 0$, $\sigma_n^2 > 0$, and $P > 0$. -/
theorem noumCommonPortionMulticast_nonneg [NeZero K] (a : Fin K → Fin Nt → ℂ) (γ : Fin K → ℝ)
    (σnSq P : ℝ) {α : ℝ} (hα : 0 < α)
    (hγ : ∀ k : Fin K, 0 ≤ γ k) (hσ : 0 < σnSq) (hP : 0 < P)
    (fBar : Fin (K + 1) × Fin Nt → ℂ) (v : Fin (K + 1) → ℝ) :
    0 ≤ noumCommonPortionMulticast a γ σnSq P α fBar v :=
  mul_nonneg (noumPortionRatio_nonneg v (Fin.last K))
    (noumLogSumExp_nonneg hα fun k ↦
      noumRayleighCommonRate_nonneg a γ σnSq P fBar k (hγ k) hσ hP)

/-- Feasibility predicate for the LogSumExp-smoothed Problem $\mathscr{P}_4$
(Eqs. (34a)–(34b), , , ). -/
def IsNoumP4Feasible (a : Fin K → Fin Nt → ℂ) (γ : Fin K → ℝ) (σnSq P α : ℝ)
    (fBar : Fin (K + 1) × Fin Nt → ℂ) (c : Fin K → ℝ) (cMc : ℝ) : Prop :=
  fBar ≠ 0 ∧
    (∑ j : Fin K, c j) + cMc = noumLogSumExp α (noumRayleighCommonRate a γ σnSq P fBar) ∧
    (∀ k : Fin K, 0 ≤ c k) ∧
    0 ≤ cMc

@[simp, grind =]
theorem isNoumP4Feasible_iff (a : Fin K → Fin Nt → ℂ) (γ : Fin K → ℝ) (σnSq P α : ℝ)
    (fBar : Fin (K + 1) × Fin Nt → ℂ) (c : Fin K → ℝ) (cMc : ℝ) :
    IsNoumP4Feasible a γ σnSq P α fBar c cMc ↔
      fBar ≠ 0 ∧
        (∑ j : Fin K, c j) + cMc = noumLogSumExp α (noumRayleighCommonRate a γ σnSq P fBar) ∧
        (∀ k : Fin K, 0 ≤ c k) ∧
        0 ≤ cMc := by rfl

/-- Unconstrained objective function $f(\bar{\mathbf{f}}, \mathbf{v})$ of Problem $\mathscr{P}_5$
(Eqs. (37)–(38), ). -/
noncomputable def noumP5Objective (a : Fin K → Fin Nt → ℂ) (γ : Fin K → ℝ) (σnSq P α : ℝ)
    (rTarget : Fin K → ℝ) (rTargetMc ηMc : ℝ)
    (fBar : Fin (K + 1) × Fin Nt → ℂ) (v : Fin (K + 1) → ℝ) : ℝ :=
  (∑ j : Fin K,
    (rTarget j - (noumRayleighPrivateRate a γ σnSq P fBar j +
      noumCommonPortionUnicast a γ σnSq P α fBar v j)) ^ 2) +
    ηMc * (rTargetMc - noumCommonPortionMulticast a γ σnSq P α fBar v) ^ 2

theorem noumP5Objective_def (a : Fin K → Fin Nt → ℂ) (γ : Fin K → ℝ) (σnSq P α : ℝ)
    (rTarget : Fin K → ℝ) (rTargetMc ηMc : ℝ)
    (fBar : Fin (K + 1) × Fin Nt → ℂ) (v : Fin (K + 1) → ℝ) :
    noumP5Objective a γ σnSq P α rTarget rTargetMc ηMc fBar v =
      (∑ j : Fin K,
        (rTarget j - (noumRayleighPrivateRate a γ σnSq P fBar j +
          noumCommonPortionUnicast a γ σnSq P α fBar v j)) ^ 2) +
        ηMc * (rTargetMc - noumCommonPortionMulticast a γ σnSq P α fBar v) ^ 2 := by rfl

/-- The unconstrained $\mathscr{P}_5$ objective $f(\bar{\mathbf{f}}, \mathbf{v})$ equals the
$\mathscr{P}_4$ objective evaluated at the fractional common-rate allocations
$C_j(\bar{\mathbf{f}}, \mathbf{v})$ and $C_{\sf mc}(\bar{\mathbf{f}}, \mathbf{v})$. -/
theorem noumP5Objective_eq_noumRayleighObjective (a : Fin K → Fin Nt → ℂ) (γ : Fin K → ℝ)
    (σnSq P α : ℝ) (rTarget : Fin K → ℝ) (rTargetMc ηMc : ℝ)
    (fBar : Fin (K + 1) × Fin Nt → ℂ) (v : Fin (K + 1) → ℝ) :
    noumP5Objective a γ σnSq P α rTarget rTargetMc ηMc fBar v =
      noumRayleighObjective a γ σnSq P rTarget rTargetMc ηMc fBar
        (noumCommonPortionUnicast a γ σnSq P α fBar v)
        (noumCommonPortionMulticast a γ σnSq P α fBar v) := by
  rw [noumP5Objective_def, noumRayleighObjective_def, noumP1Objective_def]
  congr 1
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  ring

/-- Forward direction of the $\mathscr{P}_4 \leftrightarrow \mathscr{P}_5$ equivalence: for any
nonzero $\bar{\mathbf{f}} \neq 0$ and $\mathbf{v} \neq 0$ (with $K \geq 1$, $\alpha > 0$,
$\gamma_k \geq 0$, $\sigma_n^2 > 0$, $P > 0$), the fractional allocations
$(C_j(\bar{\mathbf{f}}, \mathbf{v}), C_{\sf mc}(\bar{\mathbf{f}}, \mathbf{v}))$ form a feasible
solution of Problem $\mathscr{P}_4$. -/
theorem isNoumP4Feasible_noumCommonPortion [NeZero K] (a : Fin K → Fin Nt → ℂ) (γ : Fin K → ℝ)
    (σnSq P : ℝ) {α : ℝ} (hα : 0 < α)
    (hγ : ∀ k : Fin K, 0 ≤ γ k) (hσ : 0 < σnSq) (hP : 0 < P)
    {fBar : Fin (K + 1) × Fin Nt → ℂ} (hf : fBar ≠ 0) {v : Fin (K + 1) → ℝ} (hv : v ≠ 0) :
    IsNoumP4Feasible a γ σnSq P α fBar
      (noumCommonPortionUnicast a γ σnSq P α fBar v)
      (noumCommonPortionMulticast a γ σnSq P α fBar v) :=
  ⟨hf, sum_noumCommonPortionUnicast_add_multicast a γ σnSq P α fBar hv,
    noumCommonPortionUnicast_nonneg a γ σnSq P hα hγ hσ hP fBar v,
    noumCommonPortionMulticast_nonneg a γ σnSq P hα hγ hσ hP fBar v⟩

/-- Converse direction of the $\mathscr{P}_4 \leftrightarrow \mathscr{P}_5$ equivalence: every
feasible point $(\bar{\mathbf{f}}, \mathbf{c}, C_{\sf mc})$ of Problem $\mathscr{P}_4$ is realized
by some nonzero auxiliary vector $\mathbf{v} \in \mathbb{R}^{K+1} \setminus \{0\}$ such that
$C_j = C_j(\bar{\mathbf{f}}, \mathbf{v})$, $C_{\sf mc} = C_{\sf mc}(\bar{\mathbf{f}}, \mathbf{v})$,
and the $\mathscr{P}_5$ objective at $(\bar{\mathbf{f}}, \mathbf{v})$ equals the $\mathscr{P}_4$
objective at $(\bar{\mathbf{f}}, \mathbf{c}, C_{\sf mc})$ (Section III-A, lines 975–1008). -/
theorem IsNoumP4Feasible.exists_noumCommonPortion {a : Fin K → Fin Nt → ℂ} {γ : Fin K → ℝ}
    {σnSq P α : ℝ} {fBar : Fin (K + 1) × Fin Nt → ℂ} {c : Fin K → ℝ} {cMc : ℝ}
    (rTarget : Fin K → ℝ) (rTargetMc ηMc : ℝ)
    (h : IsNoumP4Feasible a γ σnSq P α fBar c cMc) :
    ∃ v : Fin (K + 1) → ℝ, v ≠ 0 ∧
      noumCommonPortionUnicast a γ σnSq P α fBar v = c ∧
      noumCommonPortionMulticast a γ σnSq P α fBar v = cMc ∧
      noumP5Objective a γ σnSq P α rTarget rTargetMc ηMc fBar v =
        noumRayleighObjective a γ σnSq P rTarget rTargetMc ηMc fBar c cMc := by
  rcases h with ⟨_, hsum, hc, hcMc⟩
  have hsum_c : 0 ≤ ∑ j : Fin K, c j := Finset.sum_nonneg fun j _ ↦ hc j
  by_cases hL0 : noumLogSumExp α (noumRayleighCommonRate a γ σnSq P fBar) = 0
  · have hcMc0 : cMc = 0 := by linarith
    have hc0 : ∀ j : Fin K, c j = 0 := fun j ↦
      (Finset.sum_eq_zero_iff_of_nonneg fun i _ ↦ hc i).mp (by linarith) j (Finset.mem_univ j)
    have huni : noumCommonPortionUnicast a γ σnSq P α fBar (fun _ ↦ 1) = c := by
      ext j; simp [noumCommonPortionUnicast, hL0, hc0 j]
    have hmc : noumCommonPortionMulticast a γ σnSq P α fBar (fun _ ↦ 1) = cMc := by
      simp [noumCommonPortionMulticast, hL0, hcMc0]
    refine ⟨fun _ ↦ 1, ?_, huni, hmc, ?_⟩
    · intro hzero
      have : (1 : ℝ) = 0 := congr_fun hzero 0
      norm_num at this
    · rw [noumP5Objective_eq_noumRayleighObjective, huni, hmc]
  · let v : Fin (K + 1) → ℝ := Fin.lastCases (Real.sqrt cMc) (fun j ↦ Real.sqrt (c j))
    have hv_sum :
        (∑ m : Fin (K + 1), (v m) ^ 2) =
          noumLogSumExp α (noumRayleighCommonRate a γ σnSq P fBar) := by
      rw [Fin.sum_univ_castSucc]
      simp only [v, Fin.lastCases_castSucc, Fin.lastCases_last]
      rw [Finset.sum_congr rfl fun j _ ↦ Real.sq_sqrt (hc j), Real.sq_sqrt hcMc, hsum]
    have hv_ne : v ≠ 0 := by
      intro hv0
      rw [hv0] at hv_sum
      simp at hv_sum
      exact hL0 hv_sum.symm
    have huni : noumCommonPortionUnicast a γ σnSq P α fBar v = c := by
      ext j
      unfold noumCommonPortionUnicast noumPortionRatio
      rw [hv_sum]
      simp only [v, Fin.lastCases_castSucc, Real.sq_sqrt (hc j)]
      exact div_mul_cancel₀ (c j) hL0
    have hmc : noumCommonPortionMulticast a γ σnSq P α fBar v = cMc := by
      unfold noumCommonPortionMulticast noumPortionRatio
      rw [hv_sum]
      simp only [v, Fin.lastCases_last, Real.sq_sqrt hcMc]
      exact div_mul_cancel₀ cMc hL0
    refine ⟨v, hv_ne, huni, hmc, ?_⟩
    rw [noumP5Objective_eq_noumRayleighObjective, huni, hmc]

/-! ### KKT Exponential Eigenvalue Scalars (Equations (43)–(45)) -/

/-- Numerator exponential factor $\lambda_{\sf num}(\bar{\mathbf{f}}, \mathbf{v}) =
\prod_{j=1}^K \exp\bigl(-|R_{{\sf target}, j} - (\bar{R}_{{\sf p}, j}(\bar{\mathbf{f}}) +
C_j(\bar{\mathbf{f}}, \mathbf{v}))|^2\bigr)$ in the KKT matrices $\mathbf{A}$ and $\mathbf{D}$
(Eq. (44), ). -/
noncomputable def noumLambdaNum (a : Fin K → Fin Nt → ℂ) (γ : Fin K → ℝ) (σnSq P α : ℝ)
    (rTarget : Fin K → ℝ)
    (fBar : Fin (K + 1) × Fin Nt → ℂ) (v : Fin (K + 1) → ℝ) : ℝ :=
  ∏ j : Fin K, Real.exp (-(rTarget j -
    (noumRayleighPrivateRate a γ σnSq P fBar j +
      noumCommonPortionUnicast a γ σnSq P α fBar v j)) ^ 2)

theorem noumLambdaNum_def (a : Fin K → Fin Nt → ℂ) (γ : Fin K → ℝ) (σnSq P α : ℝ)
    (rTarget : Fin K → ℝ)
    (fBar : Fin (K + 1) × Fin Nt → ℂ) (v : Fin (K + 1) → ℝ) :
    noumLambdaNum a γ σnSq P α rTarget fBar v =
      ∏ j : Fin K, Real.exp (-(rTarget j -
        (noumRayleighPrivateRate a γ σnSq P fBar j +
          noumCommonPortionUnicast a γ σnSq P α fBar v j)) ^ 2) := by rfl

/-- Strictly positive sign of $\lambda_{\sf num}(\bar{\mathbf{f}}, \mathbf{v}) > 0$. -/
theorem noumLambdaNum_pos (a : Fin K → Fin Nt → ℂ) (γ : Fin K → ℝ) (σnSq P α : ℝ)
    (rTarget : Fin K → ℝ)
    (fBar : Fin (K + 1) × Fin Nt → ℂ) (v : Fin (K + 1) → ℝ) :
    0 < noumLambdaNum a γ σnSq P α rTarget fBar v :=
  Finset.prod_pos fun _ _ ↦ Real.exp_pos _

/-- Denominator exponential factor $\lambda_{\sf den}(\bar{\mathbf{f}}, \mathbf{v}) =
\exp\bigl(\eta_{\sf mc} |R_{\sf target, mc} - C_{\sf mc}(\bar{\mathbf{f}}, \mathbf{v})|^2\bigr)$
in the KKT matrices $\mathbf{B}$ and $\mathbf{E}$ (Eq. (45), ). -/
noncomputable def noumLambdaDen (a : Fin K → Fin Nt → ℂ) (γ : Fin K → ℝ) (σnSq P α : ℝ)
    (rTargetMc ηMc : ℝ)
    (fBar : Fin (K + 1) × Fin Nt → ℂ) (v : Fin (K + 1) → ℝ) : ℝ :=
  Real.exp (ηMc * (rTargetMc - noumCommonPortionMulticast a γ σnSq P α fBar v) ^ 2)

theorem noumLambdaDen_def (a : Fin K → Fin Nt → ℂ) (γ : Fin K → ℝ) (σnSq P α : ℝ)
    (rTargetMc ηMc : ℝ)
    (fBar : Fin (K + 1) × Fin Nt → ℂ) (v : Fin (K + 1) → ℝ) :
    noumLambdaDen a γ σnSq P α rTargetMc ηMc fBar v =
      Real.exp (ηMc * (rTargetMc - noumCommonPortionMulticast a γ σnSq P α fBar v) ^ 2) := by rfl

/-- Strictly positive sign of $\lambda_{\sf den}(\bar{\mathbf{f}}, \mathbf{v}) > 0$. -/
theorem noumLambdaDen_pos (a : Fin K → Fin Nt → ℂ) (γ : Fin K → ℝ) (σnSq P α : ℝ)
    (rTargetMc ηMc : ℝ)
    (fBar : Fin (K + 1) × Fin Nt → ℂ) (v : Fin (K + 1) → ℝ) :
    0 < noumLambdaDen a γ σnSq P α rTargetMc ηMc fBar v :=
  Real.exp_pos _

/-- Nonlinear eigenvalue scalar $\lambda(\bar{\mathbf{f}}, \mathbf{v})$ of the first-order KKT
equations (Eq. (43), ):
$$\lambda(\bar{\mathbf{f}}, \mathbf{v}) =
  \exp\bigl(-\eta_{\sf mc}|R_{\sf target, mc} - C_{\sf mc}|^2\bigr)
  \prod_{j=1}^K \exp\bigl(-|R_{{\sf target}, j} - (\bar{R}_{{\sf p}, j} + C_j)|^2\bigr).$$ -/
noncomputable def noumLambda (a : Fin K → Fin Nt → ℂ) (γ : Fin K → ℝ) (σnSq P α : ℝ)
    (rTarget : Fin K → ℝ) (rTargetMc ηMc : ℝ)
    (fBar : Fin (K + 1) × Fin Nt → ℂ) (v : Fin (K + 1) → ℝ) : ℝ :=
  Real.exp (-ηMc * (rTargetMc - noumCommonPortionMulticast a γ σnSq P α fBar v) ^ 2) *
    noumLambdaNum a γ σnSq P α rTarget fBar v

theorem noumLambda_def (a : Fin K → Fin Nt → ℂ) (γ : Fin K → ℝ) (σnSq P α : ℝ)
    (rTarget : Fin K → ℝ) (rTargetMc ηMc : ℝ)
    (fBar : Fin (K + 1) × Fin Nt → ℂ) (v : Fin (K + 1) → ℝ) :
    noumLambda a γ σnSq P α rTarget rTargetMc ηMc fBar v =
      Real.exp (-ηMc * (rTargetMc - noumCommonPortionMulticast a γ σnSq P α fBar v) ^ 2) *
        noumLambdaNum a γ σnSq P α rTarget fBar v := by rfl

/-- Strictly positive sign of $\lambda(\bar{\mathbf{f}}, \mathbf{v}) > 0$. -/
theorem noumLambda_pos (a : Fin K → Fin Nt → ℂ) (γ : Fin K → ℝ) (σnSq P α : ℝ)
    (rTarget : Fin K → ℝ) (rTargetMc ηMc : ℝ)
    (fBar : Fin (K + 1) × Fin Nt → ℂ) (v : Fin (K + 1) → ℝ) :
    0 < noumLambda a γ σnSq P α rTarget rTargetMc ηMc fBar v :=
  mul_pos (Real.exp_pos _) (noumLambdaNum_pos a γ σnSq P α rTarget fBar v)

/-- Cancellation identity $\lambda(\bar{\mathbf{f}}, \mathbf{v}) \cdot
\lambda_{\sf den}(\bar{\mathbf{f}}, \mathbf{v}) =
\lambda_{\sf num}(\bar{\mathbf{f}}, \mathbf{v})$ (Eqs. (43)–(45)). -/
theorem noumLambda_mul_noumLambdaDen (a : Fin K → Fin Nt → ℂ) (γ : Fin K → ℝ) (σnSq P α : ℝ)
    (rTarget : Fin K → ℝ) (rTargetMc ηMc : ℝ)
    (fBar : Fin (K + 1) × Fin Nt → ℂ) (v : Fin (K + 1) → ℝ) :
    noumLambda a γ σnSq P α rTarget rTargetMc ηMc fBar v *
        noumLambdaDen a γ σnSq P α rTargetMc ηMc fBar v =
      noumLambdaNum a γ σnSq P α rTarget fBar v := by
  rw [noumLambda_def, noumLambdaDen_def, mul_right_comm, ← Real.exp_add]
  have hzero :
      -ηMc * (rTargetMc - noumCommonPortionMulticast a γ σnSq P α fBar v) ^ 2 +
        ηMc * (rTargetMc - noumCommonPortionMulticast a γ σnSq P α fBar v) ^ 2 = 0 := by ring
  rw [hzero, Real.exp_zero, one_mul]

/-- Objective-exponential identity $\lambda(\bar{\mathbf{f}}, \mathbf{v}) =
\exp(-f(\bar{\mathbf{f}}, \mathbf{v}))$ linking the NEPv eigenvalue to the unconstrained
Problem $\mathscr{P}_5$ objective (Section III-B Step III, lines 1455–1456). -/
theorem noumLambda_eq_exp_neg_noumP5Objective (a : Fin K → Fin Nt → ℂ) (γ : Fin K → ℝ)
    (σnSq P α : ℝ) (rTarget : Fin K → ℝ) (rTargetMc ηMc : ℝ)
    (fBar : Fin (K + 1) × Fin Nt → ℂ) (v : Fin (K + 1) → ℝ) :
    noumLambda a γ σnSq P α rTarget rTargetMc ηMc fBar v =
      Real.exp (-noumP5Objective a γ σnSq P α rTarget rTargetMc ηMc fBar v) := by
  rw [noumLambda_def, noumLambdaNum_def, ← Real.exp_sum, ← Real.exp_add, noumP5Objective_def]
  congr 1
  simp only [Finset.sum_neg_distrib]
  ring

/-- Maximizing the NEPv eigenvalue $\lambda(\bar{\mathbf{f}}, \mathbf{v})$ is order-equivalent to
minimizing the Problem $\mathscr{P}_5$ rate-matching objective $f(\bar{\mathbf{f}}, \mathbf{v})$
(Section III-B Step III, lines 1455–1456). -/
theorem noumLambda_le_iff_noumP5Objective_ge (a : Fin K → Fin Nt → ℂ) (γ : Fin K → ℝ)
    (σnSq P α : ℝ) (rTarget : Fin K → ℝ) (rTargetMc ηMc : ℝ)
    (fBar₁ fBar₂ : Fin (K + 1) × Fin Nt → ℂ) (v₁ v₂ : Fin (K + 1) → ℝ) :
    noumLambda a γ σnSq P α rTarget rTargetMc ηMc fBar₁ v₁ ≤
        noumLambda a γ σnSq P α rTarget rTargetMc ηMc fBar₂ v₂ ↔
      noumP5Objective a γ σnSq P α rTarget rTargetMc ηMc fBar₂ v₂ ≤
        noumP5Objective a γ σnSq P α rTarget rTargetMc ηMc fBar₁ v₁ := by
  rw [noumLambda_eq_exp_neg_noumP5Objective, noumLambda_eq_exp_neg_noumP5Objective,
    Real.exp_le_exp, neg_le_neg_iff]

/-- Strict order reversal between $\lambda(\bar{\mathbf{f}}, \mathbf{v})$ and
$f(\bar{\mathbf{f}}, \mathbf{v})$ (Section III-B Step III, lines 1455–1456). -/
theorem noumLambda_lt_iff_noumP5Objective_gt (a : Fin K → Fin Nt → ℂ) (γ : Fin K → ℝ)
    (σnSq P α : ℝ) (rTarget : Fin K → ℝ) (rTargetMc ηMc : ℝ)
    (fBar₁ fBar₂ : Fin (K + 1) × Fin Nt → ℂ) (v₁ v₂ : Fin (K + 1) → ℝ) :
    noumLambda a γ σnSq P α rTarget rTargetMc ηMc fBar₁ v₁ <
        noumLambda a γ σnSq P α rTarget rTargetMc ηMc fBar₂ v₂ ↔
      noumP5Objective a γ σnSq P α rTarget rTargetMc ηMc fBar₂ v₂ <
        noumP5Objective a γ σnSq P α rTarget rTargetMc ηMc fBar₁ v₁ := by
  rw [noumLambda_eq_exp_neg_noumP5Objective, noumLambda_eq_exp_neg_noumP5Objective,
    Real.exp_lt_exp, neg_lt_neg_iff]

end LogSumExpAndFractional

end Papers.arxiv_2408_02872

end
