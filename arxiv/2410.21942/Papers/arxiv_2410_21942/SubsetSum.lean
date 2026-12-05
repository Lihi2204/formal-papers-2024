module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Karl Bringmann, Nick Fischer, Vasileios
   Nakos, "Beating Bellman's Algorithm for Subset Sum", arXiv:2410.21942,
   https://arxiv.org/abs/2410.21942. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2410_21942.SubsetSumScaling
import CslibFrontier.Probability.PMF.Event
import CslibFrontier.Probability.PMF.EventBind
import CslibFrontier.Probability.PMF.TotalProbability
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Data.Finset.Card
import Mathlib.Data.Nat.Log
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# High-Dimensional and 1D Subset Sum (Theorems 1.1 and 1.3)

Completes Section 4.4 (`sec:high-dim:sec:scaling`, `main.tex:691-706`) and proves the two main
randomized Subset Sum theorems of Bringmann–Fischer–Nakos:
- **Outer binary scaling algorithm (`subsetSumScaleRec`, `subsetSumHighDimPMF`,
  `main.tex:694-706`)**: recursively estimates $|\mathcal{S}(X, t)|$ via
  `scaling_card_bound_of_ge_two` and calls Algorithm 3 (`fastSubsetSumPMF`).
- **Theorem 1.3 (`thm:subset-sum-high-dim`, `subsetSum_highDim_theorem`, `main.tex:315-317`)**:
  high-dimensional randomized Subset Sum in time
  $\widetilde{O}((|X| + (|\mathcal{S}(X, t)| + 1) \cdot (|X| + 1)^{1 - 1/(d+1)}))$ with high
  probability.
- **Theorem 1.1 (`thm:subset-sum`, `subsetSum_1d_theorem`, `main.tex:286-288`)**:
  one-dimensional randomized Subset Sum in time
  $\widetilde{O}((|X| + (|\mathcal{S}(X, t)| + 1) \cdot \sqrt{|X| + 1}))$ with high probability.
-/

public section

namespace Papers.arxiv_2410_21942

open scoped Pointwise ENNReal

/-! ### Section 4.4 outer randomized algorithm (`main.tex:694-706`) -/

/-- Output and cost returned by the Section 4.4 randomized high-dimensional Subset Sum
algorithm (`subsetSumHighDimPMF`). -/
@[ext]
structure SubsetSumResult (d : ℕ) where
  /-- Computed subset-sum set `⊆ S(X, t)`. -/
  output : Finset (Fin d → ℕ)
  /-- Total running-time cost in the sparse-convolution query model. -/
  cost : ℝ

/-- Recursive Section 4.4 scaling algorithm (`main.tex:695`), carrying an error-floor parameter
`N_err` so every internal invocation of Algorithm 3 (`fastSubsetSumPMF`) has failure probability
at most `1 / (N_err + 2)^40`. -/
noncomputable def subsetSumScaleRec (d : ℕ) (C_conv : ℝ) (N_err : ℕ)
    (X : List (Fin d → ℕ)) (t : ℕ) : PMF (SubsetSumResult d) :=
  if hbase : X.length ≤ 1 ∨ t ≤ 1 then
    if X.isEmpty then
      PMF.pure ⟨{0}, 0⟩
    else
      let prog := bellmanAlg d X t
      PMF.pure ⟨evalProg prog, costProg (sumsetWeightOf (lvConvCost C_conv)) prog + 1⟩
  else
    let X₁ := X.take (X.length / 2)
    let X₂ := X.drop (X.length / 2)
    (subsetSumScaleRec d C_conv N_err X₁ (t / 2)).bind fun r₁ ↦
      (subsetSumScaleRec d C_conv N_err X₂ (t / 2)).bind fun r₂ ↦
        let s_est := r₁.output.card ^ (4 * d) * r₂.output.card ^ (4 * d) * X.length ^ (4 * d)
        let s_call := max s_est N_err
        (fastSubsetSumPMF d C_conv X t s_call).map fun tr ↦
          ⟨tr.output, r₁.cost + r₂.cost + tr.cost + ((X.length + 1 : ℕ) : ℝ)⟩
termination_by X.length
decreasing_by
  all_goals simp only [List.length_take, List.length_drop]; omega

/-- **High-dimensional randomized Subset Sum algorithm** (Theorem 1.3, `main.tex:694-706`):
executes `subsetSumScaleRec` with root error floor `N_err = X.length`. -/
noncomputable def subsetSumHighDimPMF (d : ℕ) (C_conv : ℝ)
    (X : List (Fin d → ℕ)) (t : ℕ) : PMF (SubsetSumResult d) :=
  subsetSumScaleRec d C_conv X.length X t

/-- Unfolding equation for `subsetSumHighDimPMF`. -/
theorem subsetSumHighDimPMF_eq (d : ℕ) (C_conv : ℝ) (X : List (Fin d → ℕ)) (t : ℕ) :
    subsetSumHighDimPMF d C_conv X t = subsetSumScaleRec d C_conv X.length X t := by
  simp only [subsetSumHighDimPMF]

/-- Base-case unfolding of `subsetSumScaleRec`. -/
theorem subsetSumScaleRec_base (d : ℕ) (C_conv : ℝ) (N_err : ℕ)
    (X : List (Fin d → ℕ)) (t : ℕ) (hbase : X.length ≤ 1 ∨ t ≤ 1) :
    subsetSumScaleRec d C_conv N_err X t =
      if X.isEmpty then
        PMF.pure ⟨{0}, 0⟩
      else
        let prog := bellmanAlg d X t
        PMF.pure ⟨evalProg prog, costProg (sumsetWeightOf (lvConvCost C_conv)) prog + 1⟩ := by
  rw [subsetSumScaleRec, dite_eq_left hbase]

/-- Recursive-step unfolding of `subsetSumScaleRec`. -/
theorem subsetSumScaleRec_step (d : ℕ) (C_conv : ℝ) (N_err : ℕ)
    (X : List (Fin d → ℕ)) (t : ℕ) (hstep : ¬ (X.length ≤ 1 ∨ t ≤ 1)) :
    let X₁ := X.take (X.length / 2)
    let X₂ := X.drop (X.length / 2)
    subsetSumScaleRec d C_conv N_err X t =
      (subsetSumScaleRec d C_conv N_err X₁ (t / 2)).bind fun r₁ ↦
        (subsetSumScaleRec d C_conv N_err X₂ (t / 2)).bind fun r₂ ↦
          let s_est := r₁.output.card ^ (4 * d) * r₂.output.card ^ (4 * d) * X.length ^ (4 * d)
          let s_call := max s_est N_err
          (fastSubsetSumPMF d C_conv X t s_call).map fun tr ↦
            ⟨tr.output, r₁.cost + r₂.cost + tr.cost + ((X.length + 1 : ℕ) : ℝ)⟩ := by
  rw [subsetSumScaleRec, dite_eq_right hstep]

/-- One-sided soundness of `subsetSumScaleRec`: every output in the support is a subset of
`S(X, t)`. -/
theorem subsetSumScaleRec_support_subset (d : ℕ) (C_conv : ℝ) (hC : 0 ≤ C_conv)
    (N_err : ℕ) (X : List (Fin d → ℕ)) (t : ℕ) {r : SubsetSumResult d}
    (hr : r ∈ (subsetSumScaleRec d C_conv N_err X t).support) :
    r.output ⊆ subsetSumsUpTo d (X : Multiset (Fin d → ℕ)) t := by
  by_cases hbase : X.length ≤ 1 ∨ t ≤ 1
  · rw [subsetSumScaleRec_base d C_conv N_err X t hbase] at hr
    by_cases hemp : X.isEmpty
    · simp only [hemp, ↓reduceIte, PMF.mem_support_pure_iff] at hr
      subst hr
      intro z hz
      rw [Finset.mem_singleton.1 hz]
      exact zero_mem_subsetSumsUpTo d _ t
    · simp only [hemp, Bool.false_eq_true, ↓reduceIte, PMF.mem_support_pure_iff] at hr
      subst hr
      simp [bellmanAlg_eval]
  · rw [subsetSumScaleRec_step d C_conv N_err X t hbase] at hr
    dsimp only at hr
    simp only [PMF.mem_support_bind_iff, PMF.mem_support_map_iff] at hr
    obtain ⟨_, _, _, _, tr, htr, rfl⟩ := hr
    rw [fastSubsetSumPMF_eq] at htr
    exact (fastSubsetSumRec_support_inv d C_conv hC _ _ X t htr).1

/-! ### High-probability joint correctness and running-time proof (`main.tex:699-706`) -/

private noncomputable def scaleTreeCostBound {d : ℕ} (M_node : ℝ)
    (X : List (Fin d → ℕ)) (t : ℕ) : ℝ :=
  ∑ ℓ ∈ Finset.range (Nat.clog 2 X.length + 1),
    ((scaleTreeLevels X t ℓ).map fun Y : List (Fin d → ℕ) ↦
      M_node * ((Y.length : ℝ) +
        (((subsetSumsUpTo d (Multiset.ofList Y) (t / 2 ^ ℓ)).card : ℝ) + 1) *
          ((Y.length : ℝ) + 1) ^ (1 - 1 / ((d : ℝ) + 1)))).sum

private theorem clog2_half_add_one_le {m n : ℕ} (hn : 2 ≤ n) (hm : m ≤ (n + 1) / 2) :
    Nat.clog 2 m + 1 ≤ Nat.clog 2 n := by
  have hcl_pos : 1 ≤ Nat.clog 2 n := by
    have hpow := Nat.le_pow_clog (by omega : 1 < 2) n
    by_contra h0; push Not at h0
    have : Nat.clog 2 n = 0 := by omega
    rw [this, pow_zero] at hpow; omega
  by_cases hm1 : m ≤ 1
  · have : Nat.clog 2 m = 0 :=
      Nat.eq_zero_of_le_zero ((Nat.clog_le_iff_le_pow (by omega : 1 < 2)).2 (by simpa using hm1))
    omega
  · have hpow := Nat.le_pow_clog (by omega : 1 < 2) n
    have h2p : 2 ^ Nat.clog 2 n = 2 * 2 ^ (Nat.clog 2 n - 1) := by
      conv_lhs => rw [show Nat.clog 2 n = (Nat.clog 2 n - 1) + 1 by omega, pow_succ']
    have hm_le : m ≤ 2 ^ (Nat.clog 2 n - 1) := by omega
    have hclm := (Nat.clog_le_iff_le_pow (by omega : 1 < 2)).2 hm_le
    omega

private theorem subsetSumScaleRec_step_log_le (d S₁_c S₂_c X_len S_root N_err : ℕ)
    (hS1 : S₁_c ≤ S_root) (hS2 : S₂_c ≤ S_root) (hX : X_len ≤ N_err) :
    let s_est := S₁_c ^ (4 * d) * S₂_c ^ (4 * d) * X_len ^ (4 * d)
    let s_call := max s_est N_err
    let M_root : ℝ := max (S_root : ℝ) (N_err : ℝ) + 2
    let L_root : ℝ := Real.log M_root + Real.log ((d : ℝ) + 2) + 1
    let M_call : ℝ := max (s_call : ℝ) (X_len : ℝ) + 2
    let L_call : ℝ := Real.log M_call + Real.log ((d : ℝ) + 2) + 1
    (N_err : ℝ) + 2 ≤ M_call ∧ L_call ≤ ((12 * d + 2 : ℕ) : ℝ) * L_root := by
  dsimp only
  set s_est := S₁_c ^ (4 * d) * S₂_c ^ (4 * d) * X_len ^ (4 * d)
  set s_call := max s_est N_err
  set M_root : ℝ := max (S_root : ℝ) (N_err : ℝ) + 2
  set L_root : ℝ := Real.log M_root + Real.log ((d : ℝ) + 2) + 1
  set M_call : ℝ := max (s_call : ℝ) (X_len : ℝ) + 2
  set L_call : ℝ := Real.log M_call + Real.log ((d : ℝ) + 2) + 1
  have hMroot2 : (2 : ℝ) ≤ M_root := by
    have hnn : (0 : ℝ) ≤ max (S_root : ℝ) (N_err : ℝ) :=
      le_trans (Nat.cast_nonneg S_root) (le_max_left _ _)
    dsimp only [M_root]; linarith only [hnn]
  have hlogd_nn : 0 ≤ Real.log ((d : ℝ) + 2) :=
    Real.log_nonneg (by linarith only [Nat.cast_nonneg (α := ℝ) d])
  have hMcall_ge : (N_err : ℝ) + 2 ≤ M_call := by
    have h1 : (N_err : ℝ) ≤ (s_call : ℝ) := Nat.cast_le.2 (le_max_right _ _)
    have h2 : (s_call : ℝ) ≤ max (s_call : ℝ) (X_len : ℝ) := le_max_left _ _
    dsimp only [M_call]; linarith only [h1, h2]
  refine ⟨hMcall_ge, ?_⟩
  have hS1_r : (S₁_c : ℝ) ≤ M_root - 2 := by
    have h1 : (S₁_c : ℝ) ≤ (S_root : ℝ) := Nat.cast_le.2 hS1
    have h2 : (S_root : ℝ) ≤ max (S_root : ℝ) (N_err : ℝ) := le_max_left _ _
    dsimp only [M_root]; linarith only [h1, h2]
  have hS2_r : (S₂_c : ℝ) ≤ M_root - 2 := by
    have h1 : (S₂_c : ℝ) ≤ (S_root : ℝ) := Nat.cast_le.2 hS2
    have h2 : (S_root : ℝ) ≤ max (S_root : ℝ) (N_err : ℝ) := le_max_left _ _
    dsimp only [M_root]; linarith only [h1, h2]
  have hX_r : (X_len : ℝ) ≤ M_root - 2 := by
    have h1 : (X_len : ℝ) ≤ (N_err : ℝ) := Nat.cast_le.2 hX
    have h2 : (N_err : ℝ) ≤ max (S_root : ℝ) (N_err : ℝ) := le_max_right _ _
    dsimp only [M_root]; linarith only [h1, h2]
  have hN_r : (N_err : ℝ) ≤ M_root - 2 := by
    have h2 : (N_err : ℝ) ≤ max (S_root : ℝ) (N_err : ℝ) := le_max_right _ _
    dsimp only [M_root]; linarith only [h2]
  have hs_est_le : (s_est : ℝ) ≤ M_root ^ (12 * d) := by
    dsimp only [s_est]; push_cast
    have ha : (S₁_c : ℝ) ^ (4 * d) ≤ M_root ^ (4 * d) :=
      pow_le_pow_left₀ (Nat.cast_nonneg _) (by linarith only [hS1_r]) _
    have hb : (S₂_c : ℝ) ^ (4 * d) ≤ M_root ^ (4 * d) :=
      pow_le_pow_left₀ (Nat.cast_nonneg _) (by linarith only [hS2_r]) _
    have hc : (X_len : ℝ) ^ (4 * d) ≤ M_root ^ (4 * d) :=
      pow_le_pow_left₀ (Nat.cast_nonneg _) (by linarith only [hX_r]) _
    have hMr_nn : 0 ≤ M_root := by linarith only [hMroot2]
    calc
      (S₁_c : ℝ) ^ (4 * d) * (S₂_c : ℝ) ^ (4 * d) * (X_len : ℝ) ^ (4 * d)
        ≤ M_root ^ (4 * d) * M_root ^ (4 * d) * M_root ^ (4 * d) :=
          mul_le_mul (mul_le_mul ha hb (pow_nonneg (Nat.cast_nonneg _) _) (pow_nonneg hMr_nn _))
            hc (pow_nonneg (Nat.cast_nonneg _) _)
            (mul_nonneg (pow_nonneg hMr_nn _) (pow_nonneg hMr_nn _))
      _ = M_root ^ (12 * d) := by rw [← pow_add, ← pow_add]; congr 1; omega
  have hpow_ge : M_root ^ (12 * d) + 2 ≤ M_root ^ (12 * d + 2) := by
    have h1 : (1 : ℝ) ≤ M_root ^ (12 * d) := one_le_pow₀ (by linarith only [hMroot2])
    have h4 : (4 : ℝ) ≤ M_root ^ 2 := by nlinarith only [hMroot2]
    rw [pow_add]; nlinarith only [h1, h4]
  have hMcall_le : M_call ≤ M_root ^ (12 * d + 2) := by
    have hsc_le : (s_call : ℝ) ≤ max (M_root ^ (12 * d)) (M_root - 2) := by
      dsimp only [s_call]; rw [Nat.cast_max]; exact max_le_max hs_est_le hN_r
    have h2 : max (s_call : ℝ) (X_len : ℝ) ≤ max (M_root ^ (12 * d)) (M_root - 2) :=
      max_le hsc_le (hX_r.trans (le_max_right _ _))
    rcases le_total (M_root - 2) (M_root ^ (12 * d)) with h | h
    · rw [max_eq_left h] at h2
      dsimp only [M_call]; linarith only [h2, hpow_ge]
    · rw [max_eq_right h] at h2
      have hmr : M_root ≤ M_root ^ (12 * d + 2) := by
        have h1 : M_root ^ 1 ≤ M_root ^ (12 * d + 2) :=
          pow_le_pow_right₀ (by linarith only [hMroot2]) (by omega)
        simpa using h1
      dsimp only [M_call]; linarith only [h2, hmr]
  have hMcall_pos : 0 < M_call := by
    have : (0 : ℝ) ≤ (N_err : ℝ) := Nat.cast_nonneg N_err
    linarith only [hMcall_ge, this]
  have hlog_le : Real.log M_call ≤ ((12 * d + 2 : ℕ) : ℝ) * Real.log M_root := by
    have h1 := Real.log_le_log hMcall_pos hMcall_le
    rwa [Real.log_pow] at h1
  have hd1 : (1 : ℝ) ≤ ((12 * d + 2 : ℕ) : ℝ) := by exact_mod_cast (by omega : 1 ≤ 12 * d + 2)
  dsimp only [L_call, L_root]
  nlinarith only [hlog_le, hd1, hlogd_nn]

private theorem mul_reassoc_four (a b c e : ℝ) : a * b * (c * e) = (a * c * e) * b := by ring

private theorem add_mul_one_add (a b c : ℝ) : (a * b) * c + b * c = ((1 + a) * b) * c := by ring

private theorem add_four_group (a b c e : ℝ) : a + b + c + e = (a + b) + (c + e) := by ring

private theorem subsetSumScaleRec_step_cost_le (d : ℕ) (C_conv : ℝ) (hC : 0 ≤ C_conv)
    (M_node L_root L_call c₁ c₂ c_tr : ℝ)
    (hLroot1 : 1 ≤ L_root) (hLcall_nn : 0 ≤ L_call)
    (hLcall_le : L_call ≤ ((12 * d + 2 : ℕ) : ℝ) * L_root)
    (hMnode_step : (1 + subsetSumTimeConst d C_conv * ((12 * d + 2 : ℕ) : ℝ) ^ (2 * d + 24)) *
      L_root ^ (2 * d + 24) ≤ M_node)
    (X : List (Fin d → ℕ)) (t : ℕ) (hbase : ¬ (X.length ≤ 1 ∨ t ≤ 1))
    (hc₁ : c₁ ≤ scaleTreeCostBound M_node (X.take (X.length / 2)) (t / 2))
    (hc₂ : c₂ ≤ scaleTreeCostBound M_node (X.drop (X.length / 2)) (t / 2))
    (hc_tr : c_tr ≤ subsetSumTimeConst d C_conv *
      ((X.length : ℝ) +
        (((subsetSumsUpTo d (X : Multiset (Fin d → ℕ)) t).card : ℝ) + 1) *
          ((X.length : ℝ) + 1) ^ (1 - 1 / ((d : ℝ) + 1))) *
      L_call ^ (2 * d + 24)) :
    c₁ + c₂ + c_tr + ((X.length + 1 : ℕ) : ℝ) ≤ scaleTreeCostBound M_node X t := by
  set X₁ := X.take (X.length / 2)
  set X₂ := X.drop (X.length / 2)
  set S := subsetSumsUpTo d (X : Multiset (Fin d → ℕ)) t
  have hX2 : 2 ≤ X.length := by omega
  have h1_len : X₁.length = X.length / 2 := by dsimp only [X₁]; rw [List.length_take]; omega
  have h2_len : X₂.length = X.length - X.length / 2 := by dsimp only [X₂]; rw [List.length_drop]
  have hcl1_le : Nat.clog 2 X₁.length + 1 ≤ Nat.clog 2 X.length :=
    clog2_half_add_one_le hX2 (by omega)
  have hcl2_le : Nat.clog 2 X₂.length + 1 ≤ Nat.clog 2 X.length :=
    clog2_half_add_one_le hX2 (by omega)
  have hdiv_eq : ∀ ℓ : ℕ, (t / 2) / 2 ^ ℓ = t / 2 ^ (ℓ + 1) := fun ℓ ↦ by
    rw [Nat.div_div_eq_div_mul, pow_succ']
  have hlift1 : c₁ ≤ ∑ ℓ ∈ Finset.range (Nat.clog 2 X.length),
      ((scaleTreeLevels X₁ (t / 2) ℓ).map fun Y : List (Fin d → ℕ) ↦
        M_node * ((Y.length : ℝ) +
          (((subsetSumsUpTo d (Multiset.ofList Y) (t / 2 ^ (ℓ + 1))).card : ℝ) + 1) *
            ((Y.length : ℝ) + 1) ^ (1 - 1 / ((d : ℝ) + 1)))).sum := by
    refine hc₁.trans_eq ?_
    rw [scaleTreeCostBound]
    refine (Finset.sum_subset (Finset.range_mono hcl1_le) fun ℓ _ hnot ↦ ?_).trans ?_
    · rw [Finset.mem_range] at hnot
      rw [(scaleTreeLevels_inv X₁ (t / 2) ℓ).2.2.2 (by omega)]; simp
    · refine Finset.sum_congr rfl fun ℓ _ ↦ by simp_rw [hdiv_eq ℓ]
  have hlift2 : c₂ ≤ ∑ ℓ ∈ Finset.range (Nat.clog 2 X.length),
      ((scaleTreeLevels X₂ (t / 2) ℓ).map fun Y : List (Fin d → ℕ) ↦
        M_node * ((Y.length : ℝ) +
          (((subsetSumsUpTo d (Multiset.ofList Y) (t / 2 ^ (ℓ + 1))).card : ℝ) + 1) *
            ((Y.length : ℝ) + 1) ^ (1 - 1 / ((d : ℝ) + 1)))).sum := by
    refine hc₂.trans_eq ?_
    rw [scaleTreeCostBound]
    refine (Finset.sum_subset (Finset.range_mono hcl2_le) fun ℓ _ hnot ↦ ?_).trans ?_
    · rw [Finset.mem_range] at hnot
      rw [(scaleTreeLevels_inv X₂ (t / 2) ℓ).2.2.2 (by omega)]; simp
    · refine Finset.sum_congr rfl fun ℓ _ ↦ by simp_rw [hdiv_eq ℓ]
  have hch_sum : c₁ + c₂ ≤ ∑ ℓ ∈ Finset.range (Nat.clog 2 X.length),
      ((scaleTreeLevels X t (ℓ + 1)).map fun Y : List (Fin d → ℕ) ↦
        M_node * ((Y.length : ℝ) +
          (((subsetSumsUpTo d (Multiset.ofList Y) (t / 2 ^ (ℓ + 1))).card : ℝ) + 1) *
            ((Y.length : ℝ) + 1) ^ (1 - 1 / ((d : ℝ) + 1)))).sum := by
    refine (add_le_add hlift1 hlift2).trans_eq ?_
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun ℓ _ ↦ ?_
    rw [scaleTreeLevels_succ]; simp [hbase, X₁, X₂, List.map_append, List.sum_append]
  set Q_X : ℝ := (X.length : ℝ) + ((S.card : ℝ) + 1) *
    ((X.length : ℝ) + 1) ^ (1 - 1 / ((d : ℝ) + 1))
  have hp_nn : 0 ≤ 1 - 1 / ((d : ℝ) + 1) := by
    have : 1 / ((d : ℝ) + 1) ≤ 1 :=
      div_le_one_of_le₀ (by linarith only [Nat.cast_nonneg (α := ℝ) d])
        (by linarith only [Nat.cast_nonneg (α := ℝ) d])
    linarith only [this]
  have hX1_nn : 0 ≤ (X.length : ℝ) + 1 := add_nonneg (Nat.cast_nonneg _) zero_le_one
  have hQ_nn : 0 ≤ Q_X :=
    add_nonneg (Nat.cast_nonneg _)
      (mul_nonneg (add_nonneg (Nat.cast_nonneg _) zero_le_one) (Real.rpow_nonneg hX1_nn _))
  have hXpow1 : (1 : ℝ) ≤ ((X.length : ℝ) + 1) ^ (1 - 1 / ((d : ℝ) + 1)) :=
    Real.one_le_rpow (le_add_of_nonneg_left (Nat.cast_nonneg X.length)) hp_nn
  have hQX_ge : ((X.length + 1 : ℕ) : ℝ) ≤ Q_X := by
    rw [Nat.cast_add, Nat.cast_one]
    have h1 : (1 : ℝ) ≤ (S.card : ℝ) + 1 := le_add_of_nonneg_left (Nat.cast_nonneg S.card)
    exact add_le_add le_rfl (one_le_mul_of_one_le_of_one_le h1 hXpow1)
  have hLpow_le : L_call ^ (2 * d + 24) ≤
      ((12 * d + 2 : ℕ) : ℝ) ^ (2 * d + 24) * L_root ^ (2 * d + 24) :=
    (pow_le_pow_left₀ hLcall_nn hLcall_le _).trans_eq (mul_pow _ _ _)
  have htime_nn : 0 ≤ subsetSumTimeConst d C_conv := subsetSumTimeConst_nonneg d hC
  have htr_le : c_tr ≤ (subsetSumTimeConst d C_conv *
      ((12 * d + 2 : ℕ) : ℝ) ^ (2 * d + 24) * L_root ^ (2 * d + 24)) * Q_X :=
    hc_tr.trans ((mul_le_mul_of_nonneg_left hLpow_le (mul_nonneg htime_nn hQ_nn)).trans_eq
      (mul_reassoc_four ..))
  have hnode_le : c_tr + ((X.length + 1 : ℕ) : ℝ) ≤ M_node * Q_X := by
    have h1 : ((X.length + 1 : ℕ) : ℝ) ≤ L_root ^ (2 * d + 24) * Q_X :=
      hQX_ge.trans (le_mul_of_one_le_left hQ_nn (one_le_pow₀ hLroot1))
    have hsum := (add_le_add htr_le h1).trans_eq (add_mul_one_add ..)
    exact hsum.trans (mul_le_mul_of_nonneg_right hMnode_step hQ_nn)
  rw [scaleTreeCostBound, Finset.sum_range_succ']
  have hXne : X.isEmpty = false := by
    cases X with
    | nil => simp at hX2
    | cons _ _ => rfl
  have h0_eq : ((scaleTreeLevels X t 0).map fun Y : List (Fin d → ℕ) ↦
      M_node * ((Y.length : ℝ) +
        (((subsetSumsUpTo d (Multiset.ofList Y) (t / 2 ^ 0)).card : ℝ) + 1) *
          ((Y.length : ℝ) + 1) ^ (1 - 1 / ((d : ℝ) + 1)))).sum = M_node * Q_X := by
    rw [scaleTreeLevels_zero, hXne]; simp [Q_X, S]
  rw [h0_eq, add_four_group]
  exact add_le_add hch_sum hnode_le

private theorem subsetSumScaleRec_step_prob (d : ℕ) (C_conv : ℝ) (hC : 0 ≤ C_conv)
    (S_root N_err : ℕ) (M_node : ℝ)
    (hMnode_step : (1 + subsetSumTimeConst d C_conv * ((12 * d + 2 : ℕ) : ℝ) ^ (2 * d + 24)) *
      (Real.log (max (S_root : ℝ) (N_err : ℝ) + 2) + Real.log ((d : ℝ) + 2) + 1) ^ (2 * d + 24) ≤
      M_node)
    (X : List (Fin d → ℕ)) (t : ℕ)
    (hbase : ¬ (X.length ≤ 1 ∨ t ≤ 1))
    (hX_le : X.length ≤ N_err)
    (hS_le : (subsetSumsUpTo d (X : Multiset (Fin d → ℕ)) t).card ≤ S_root)
    (r₁ r₂ : SubsetSumResult d)
    (hr₁ : r₁.output = subsetSumsUpTo d (X.take (X.length / 2) : Multiset (Fin d → ℕ)) (t / 2) ∧
      r₁.cost ≤ scaleTreeCostBound M_node (X.take (X.length / 2)) (t / 2))
    (hr₂ : r₂.output = subsetSumsUpTo d (X.drop (X.length / 2) : Multiset (Fin d → ℕ)) (t / 2) ∧
      r₂.cost ≤ scaleTreeCostBound M_node (X.drop (X.length / 2)) (t / 2)) :
    let s_est := r₁.output.card ^ (4 * d) * r₂.output.card ^ (4 * d) * X.length ^ (4 * d)
    let s_call := max s_est N_err
    (((fastSubsetSumPMF d C_conv X t s_call).map fun tr ↦
        (⟨tr.output, r₁.cost + r₂.cost + tr.cost + ((X.length + 1 : ℕ) : ℝ)⟩ :
          SubsetSumResult d)).toOuterMeasure
      {r : SubsetSumResult d |
        r.output = subsetSumsUpTo d (X : Multiset (Fin d → ℕ)) t ∧
        r.cost ≤ scaleTreeCostBound M_node X t}ᶜ).toReal ≤
      (1 : ℝ) / ((N_err : ℝ) + 2) ^ 40 := by
  dsimp only
  set X₁ := X.take (X.length / 2)
  set X₂ := X.drop (X.length / 2)
  set S := subsetSumsUpTo d (X : Multiset (Fin d → ℕ)) t
  set S₁ := subsetSumsUpTo d (X₁ : Multiset (Fin d → ℕ)) (t / 2)
  set S₂ := subsetSumsUpTo d (X₂ : Multiset (Fin d → ℕ)) (t / 2)
  have hX2 : 2 ≤ X.length := by omega
  have hXapp : (X₁ : Multiset (Fin d → ℕ)) + (X₂ : Multiset (Fin d → ℕ)) =
      (X : Multiset (Fin d → ℕ)) := by
    conv_rhs => rw [← List.take_append_drop (X.length / 2) X]
    exact (Multiset.coe_add _ _).symm
  have hS1_le : S₁.card ≤ S_root :=
    (Finset.card_le_card ((subsetSumsUpTo_mono
      (hXapp ▸ le_add_of_nonneg_right (Multiset.zero_le _))).trans
      (subsetSumsUpTo_mono_target (Nat.div_le_self t 2)))).trans hS_le
  have hS2_le : S₂.card ≤ S_root :=
    (Finset.card_le_card ((subsetSumsUpTo_mono
      (hXapp ▸ le_add_of_nonneg_left (Multiset.zero_le _))).trans
      (subsetSumsUpTo_mono_target (Nat.div_le_self t 2)))).trans hS_le
  set s_est := r₁.output.card ^ (4 * d) * r₂.output.card ^ (4 * d) * X.length ^ (4 * d)
  set s_call := max s_est N_err
  have hs_call_ge : S.card ≤ s_call := by
    have hXcat : X₁ ++ X₂ = X := List.take_append_drop (X.length / 2) X
    have hsc := scaling_card_bound_of_ge_two X₁ X₂ t (by rw [hXcat]; exact hX2)
    rw [hXcat] at hsc
    refine le_trans ?_ (le_max_left s_est N_err)
    dsimp only [s_est, S]; rwa [hr₁.1, hr₂.1]
  have hlog := subsetSumScaleRec_step_log_le d S₁.card S₂.card X.length S_root N_err
    hS1_le hS2_le hX_le
  dsimp only at hlog
  rw [← hr₁.1, ← hr₂.1] at hlog
  set M_call : ℝ := max (s_call : ℝ) (X.length : ℝ) + 2
  set L_call : ℝ := Real.log M_call + Real.log ((d : ℝ) + 2) + 1
  set M_root : ℝ := max (S_root : ℝ) (N_err : ℝ) + 2
  set L_root : ℝ := Real.log M_root + Real.log ((d : ℝ) + 2) + 1
  have hMcall_ge : (N_err : ℝ) + 2 ≤ M_call := hlog.1
  have hLcall_le : L_call ≤ ((12 * d + 2 : ℕ) : ℝ) * L_root := hlog.2
  have hlogd_nn : 0 ≤ Real.log ((d : ℝ) + 2) :=
    Real.log_nonneg (by linarith only [Nat.cast_nonneg (α := ℝ) d])
  have hLroot1 : 1 ≤ L_root := by
    have hM2 : (2 : ℝ) ≤ M_root := by
      have hnn : (0 : ℝ) ≤ max (S_root : ℝ) (N_err : ℝ) :=
        le_trans (Nat.cast_nonneg S_root) (le_max_left _ _)
      dsimp only [M_root]; linarith only [hnn]
    have hlm := Real.log_nonneg (by linarith only [hM2] : (1 : ℝ) ≤ M_root)
    dsimp only [L_root]; linarith only [hlm, hlogd_nn]
  have hLcall_nn : 0 ≤ L_call := by
    have hM1 : (1 : ℝ) ≤ M_call :=
      le_trans (by linarith only [Nat.cast_nonneg (α := ℝ) N_err]) hMcall_ge
    exact add_nonneg (add_nonneg (Real.log_nonneg hM1) hlogd_nn) zero_le_one
  have htime := subsetSum_time_prob d C_conv hC X t s_call hs_call_ge
  dsimp only at htime
  let mkRes : SubsetSumTrace d → SubsetSumResult d := fun tr ↦
    ⟨tr.output, r₁.cost + r₂.cost + tr.cost + ((X.length + 1 : ℕ) : ℝ)⟩
  set GoodX : Set (SubsetSumResult d) :=
    {r | r.output = S ∧ r.cost ≤ scaleTreeCostBound M_node X t}
  set GoodTr : Set (SubsetSumTrace d) :=
    {tr | tr.output = S ∧
      tr.cost ≤ subsetSumTimeConst d C_conv *
        ((X.length : ℝ) + ((S.card : ℝ) + 1) *
          ((X.length : ℝ) + 1) ^ (1 - 1 / ((d : ℝ) + 1))) *
        L_call ^ (2 * d + 24)}
  have hcompl : mkRes ⁻¹' GoodXᶜ ⊆ GoodTrᶜ := fun tr htr ⟨hout, hcost⟩ ↦
    htr ⟨hout, subsetSumScaleRec_step_cost_le d C_conv hC M_node L_root L_call
      r₁.cost r₂.cost tr.cost hLroot1 hLcall_nn hLcall_le hMnode_step X t hbase
      hr₁.2 hr₂.2 hcost⟩
  rw [toOuterMeasure_map_eq]
  have hmono : ((fastSubsetSumPMF d C_conv X t s_call).toOuterMeasure
      (mkRes ⁻¹' GoodXᶜ)).toReal ≤
      ((fastSubsetSumPMF d C_conv X t s_call).toOuterMeasure GoodTrᶜ).toReal :=
    ENNReal.toReal_mono (Cslib.Probability.PMF.toOuterMeasure_ne_top _ _)
      ((fastSubsetSumPMF d C_conv X t s_call).toOuterMeasure.mono hcompl)
  have hsum1 := Cslib.Probability.PMF.toOuterMeasure_toReal_add_compl
    (fastSubsetSumPMF d C_conv X t s_call) GoodTr
  have hN2_pos : (0 : ℝ) < (N_err : ℝ) + 2 := by linarith only [Nat.cast_nonneg (α := ℝ) N_err]
  have hfrac_le : 1 / M_call ^ 40 ≤ 1 / ((N_err : ℝ) + 2) ^ 40 :=
    one_div_le_one_div_of_le (pow_pos hN2_pos 40) (pow_le_pow_left₀ hN2_pos.le hMcall_ge 40)
  have hc_le : ((fastSubsetSumPMF d C_conv X t s_call).toOuterMeasure GoodTrᶜ).toReal ≤
      1 / M_call ^ 40 := by
    have h1 : 1 - ((fastSubsetSumPMF d C_conv X t s_call).toOuterMeasure GoodTr).toReal ≤
        1 / M_call ^ 40 := sub_le_comm.1 htime
    exact (eq_sub_of_add_eq' hsum1).trans_le h1
  exact hmono.trans (hc_le.trans hfrac_le)

private theorem subsetSumScaleRec_good_prob (d : ℕ) (C_conv : ℝ) (hC : 0 ≤ C_conv)
    (S_root N_err : ℕ) (M_node : ℝ)
    (hMnode_base : (2 : ℝ) ^ d + 3 ≤ M_node)
    (hMnode_step : (1 + subsetSumTimeConst d C_conv * ((12 * d + 2 : ℕ) : ℝ) ^ (2 * d + 24)) *
      (Real.log (max (S_root : ℝ) (N_err : ℝ) + 2) + Real.log ((d : ℝ) + 2) + 1) ^ (2 * d + 24) ≤
      M_node)
    (X : List (Fin d → ℕ)) (t : ℕ)
    (hX_le : X.length ≤ N_err)
    (hS_le : (subsetSumsUpTo d (X : Multiset (Fin d → ℕ)) t).card ≤ S_root) :
    ((subsetSumScaleRec d C_conv N_err X t).toOuterMeasure
      {r : SubsetSumResult d |
        r.output = subsetSumsUpTo d (X : Multiset (Fin d → ℕ)) t ∧
        r.cost ≤ scaleTreeCostBound M_node X t}ᶜ).toReal ≤
      (scaleTreeNodes X t : ℝ) / ((N_err : ℝ) + 2) ^ 40 := by
  have hp_nn : 0 ≤ 1 - 1 / ((d : ℝ) + 1) := by
    have : 1 / ((d : ℝ) + 1) ≤ 1 :=
      div_le_one_of_le₀ (by linarith [Nat.cast_nonneg (α := ℝ) d]) (by positivity)
    linarith
  induction hn : X.length using Nat.strong_induction_on generalizing X t with
  | ind n ih =>
    by_cases hbase : X.length ≤ 1 ∨ t ≤ 1
    · rw [subsetSumScaleRec_base d C_conv N_err X t hbase]
      have hnodes0 : scaleTreeNodes X t = 0 := by rw [scaleTreeNodes_eq]; simp [hbase]
      rw [hnodes0, Nat.cast_zero, zero_div]
      set S := subsetSumsUpTo d (X : Multiset (Fin d → ℕ)) t
      by_cases hemp : X.isEmpty
      · have hXnil : X = [] := List.isEmpty_iff.1 hemp
        subst hXnil
        simp only [List.isEmpty_nil, ↓reduceIte, toOuterMeasure_pure_apply]
        have hgood0 : (⟨{0}, 0⟩ : SubsetSumResult d) ∈
            {r : SubsetSumResult d |
              r.output = subsetSumsUpTo d (([] : List (Fin d → ℕ)) : Multiset (Fin d → ℕ)) t ∧
              r.cost ≤ scaleTreeCostBound (d := d) M_node ([] : List (Fin d → ℕ)) t} := by
          refine ⟨?_, ?_⟩
          · ext z
            simp only [Finset.mem_singleton, Multiset.coe_nil, mem_subsetSumsUpTo_iff,
              subsetSums_zero]
            exact ⟨fun h ↦ ⟨h, fun i ↦ by rw [h]; exact Nat.zero_le _⟩, fun h ↦ h.1⟩
          · simp [scaleTreeCostBound, scaleTreeLevels_zero]
        have hnotmem : (⟨{0}, 0⟩ : SubsetSumResult d) ∉
            ({r : SubsetSumResult d |
              r.output = subsetSumsUpTo d (([] : List (Fin d → ℕ)) : Multiset (Fin d → ℕ)) t ∧
              r.cost ≤ scaleTreeCostBound (d := d) M_node ([] : List (Fin d → ℕ)) t})ᶜ :=
          fun h ↦ h hgood0
        rw [ite_eq_right (fun h ↦ absurd h hnotmem), ENNReal.toReal_zero]
      · simp only [hemp, Bool.false_eq_true, ↓reduceIte, toOuterMeasure_pure_apply]
        have hXpos : 1 ≤ X.length := by
          cases X with
          | nil => simp at hemp
          | cons _ _ => simp
        have hSpos : 1 ≤ S.card := card_subsetSumsUpTo_pos d _ t
        have hXpow1 : (1 : ℝ) ≤ ((X.length : ℝ) + 1) ^ (1 - 1 / ((d : ℝ) + 1)) :=
          Real.one_le_rpow (by linarith [Nat.cast_nonneg (α := ℝ) X.length]) hp_nn
        have hbell_le : costProg (sumsetWeightOf (lvConvCost C_conv)) (bellmanAlg d X t) + 1 ≤
            M_node * ((X.length : ℝ) + ((S.card : ℝ) + 1) *
              ((X.length : ℝ) + 1) ^ (1 - 1 / ((d : ℝ) + 1))) := by
          have hbell := bellmanAlg_cost_le d (lvConvCost C_conv) X t
          have h1 : (((S.card + 1) * X.length : ℕ) : ℝ) + 1 ≤
              ((2 : ℝ) ^ d + 3) * ((X.length : ℝ) + (S.card : ℝ)) := by
            rcases hbase with hX1 | ht1
            · have hXeq : X.length = 1 := by omega
              rw [hXeq]; push_cast
              have h2d : (1 : ℝ) ≤ (2 : ℝ) ^ d := one_le_pow₀ (by norm_num)
              nlinarith [show (1 : ℝ) ≤ (S.card : ℝ) by exact_mod_cast hSpos]
            · have hS2d : S.card ≤ 2 ^ d :=
                (Finset.card_le_card ((subsetSumsUpTo_subset_box d _ t).trans
                  (box_mono ht1))).trans_eq (by simp [card_box])
              have hS2d_r : (S.card : ℝ) ≤ (2 : ℝ) ^ d := by exact_mod_cast hS2d
              have hX1_r : (1 : ℝ) ≤ (X.length : ℝ) := by exact_mod_cast hXpos
              push_cast
              nlinarith [Nat.cast_nonneg (α := ℝ) S.card]
          have h2 : (X.length : ℝ) + (S.card : ℝ) ≤
              (X.length : ℝ) + ((S.card : ℝ) + 1) *
                ((X.length : ℝ) + 1) ^ (1 - 1 / ((d : ℝ) + 1)) := by
            have h3 : (S.card : ℝ) ≤ ((S.card : ℝ) + 1) *
                ((X.length : ℝ) + 1) ^ (1 - 1 / ((d : ℝ) + 1)) := by
              nlinarith [Nat.cast_nonneg (α := ℝ) S.card]
            linarith only [h3]
          have hQ_nn : (0 : ℝ) ≤ (X.length : ℝ) + ((S.card : ℝ) + 1) *
              ((X.length : ℝ) + 1) ^ (1 - 1 / ((d : ℝ) + 1)) := by positivity
          calc
            costProg (sumsetWeightOf (lvConvCost C_conv)) (bellmanAlg d X t) + 1
              ≤ (((S.card + 1) * X.length : ℕ) : ℝ) + 1 := by linarith only [hbell]
            _ ≤ ((2 : ℝ) ^ d + 3) * ((X.length : ℝ) + (S.card : ℝ)) := h1
            _ ≤ ((2 : ℝ) ^ d + 3) * ((X.length : ℝ) + ((S.card : ℝ) + 1) *
                  ((X.length : ℝ) + 1) ^ (1 - 1 / ((d : ℝ) + 1))) :=
                mul_le_mul_of_nonneg_left h2 (by positivity)
            _ ≤ M_node * ((X.length : ℝ) + ((S.card : ℝ) + 1) *
                  ((X.length : ℝ) + 1) ^ (1 - 1 / ((d : ℝ) + 1))) :=
                mul_le_mul_of_nonneg_right hMnode_base hQ_nn
        have hsum_eq : scaleTreeCostBound M_node X t =
            M_node * ((X.length : ℝ) + ((S.card : ℝ) + 1) *
              ((X.length : ℝ) + 1) ^ (1 - 1 / ((d : ℝ) + 1))) := by
          rw [scaleTreeCostBound, Finset.sum_range_succ']
          have hrest : ∑ ℓ ∈ Finset.range (Nat.clog 2 X.length),
              ((scaleTreeLevels X t (ℓ + 1)).map fun Y : List (Fin d → ℕ) ↦
                M_node * ((Y.length : ℝ) +
                  (((subsetSumsUpTo d (Multiset.ofList Y) (t / 2 ^ (ℓ + 1))).card : ℝ) + 1) *
                    ((Y.length : ℝ) + 1) ^ (1 - 1 / ((d : ℝ) + 1)))).sum = 0 := by
            refine Finset.sum_eq_zero fun ℓ _ ↦ ?_
            rw [scaleTreeLevels_succ]; simp [hbase]
          rw [hrest, zero_add, scaleTreeLevels_zero]
          simp [hemp, S]
        have hnotmem : (⟨evalProg (bellmanAlg d X t),
              costProg (sumsetWeightOf (lvConvCost C_conv)) (bellmanAlg d X t) + 1⟩ :
              SubsetSumResult d) ∉
            ({r : SubsetSumResult d | r.output = S ∧ r.cost ≤ scaleTreeCostBound M_node X t})ᶜ := by
          intro hnot
          apply hnot
          refine ⟨bellmanAlg_eval d X t, ?_⟩
          rw [hsum_eq]; exact hbell_le
        rw [ite_eq_right (fun h ↦ absurd h hnotmem), ENNReal.toReal_zero]
    · rw [subsetSumScaleRec_step d C_conv N_err X t hbase]
      dsimp only
      set X₁ := X.take (X.length / 2)
      set X₂ := X.drop (X.length / 2)
      have h1_len : X₁.length = X.length / 2 := by dsimp only [X₁]; rw [List.length_take]; omega
      have h2_len : X₂.length = X.length - X.length / 2 := by dsimp only [X₂]; rw [List.length_drop]
      have hX1_sub : (X₁ : Multiset (Fin d → ℕ)) ≤ (X : Multiset (Fin d → ℕ)) := by
        have : (X₁ : Multiset (Fin d → ℕ)) + (X₂ : Multiset (Fin d → ℕ)) =
            (X : Multiset (Fin d → ℕ)) := by
          conv_rhs => rw [← List.take_append_drop (X.length / 2) X]
          exact (Multiset.coe_add _ _).symm
        rw [← this]; exact le_add_of_nonneg_right (Multiset.zero_le _)
      have hX2_sub : (X₂ : Multiset (Fin d → ℕ)) ≤ (X : Multiset (Fin d → ℕ)) := by
        have : (X₁ : Multiset (Fin d → ℕ)) + (X₂ : Multiset (Fin d → ℕ)) =
            (X : Multiset (Fin d → ℕ)) := by
          conv_rhs => rw [← List.take_append_drop (X.length / 2) X]
          exact (Multiset.coe_add _ _).symm
        rw [← this]; exact le_add_of_nonneg_left (Multiset.zero_le _)
      have hS1_le : (subsetSumsUpTo d (X₁ : Multiset (Fin d → ℕ)) (t / 2)).card ≤ S_root :=
        (Finset.card_le_card ((subsetSumsUpTo_mono hX1_sub).trans
          (subsetSumsUpTo_mono_target (Nat.div_le_self t 2)))).trans hS_le
      have hS2_le : (subsetSumsUpTo d (X₂ : Multiset (Fin d → ℕ)) (t / 2)).card ≤ S_root :=
        (Finset.card_le_card ((subsetSumsUpTo_mono hX2_sub).trans
          (subsetSumsUpTo_mono_target (Nat.div_le_self t 2)))).trans hS_le
      have ih1 := ih X₁.length (by omega) X₁ (t / 2) (by omega) hS1_le rfl
      have ih2 := ih X₂.length (by omega) X₂ (t / 2) (by omega) hS2_le rfl
      set Good₁ : Set (SubsetSumResult d) :=
        {r₁ | r₁.output = subsetSumsUpTo d (X₁ : Multiset (Fin d → ℕ)) (t / 2) ∧
          r₁.cost ≤ scaleTreeCostBound M_node X₁ (t / 2)}
      set Good₂ : Set (SubsetSumResult d) :=
        {r₂ | r₂.output = subsetSumsUpTo d (X₂ : Multiset (Fin d → ℕ)) (t / 2) ∧
          r₂.cost ≤ scaleTreeCostBound M_node X₂ (t / 2)}
      set GoodX : Set (SubsetSumResult d) :=
        {r | r.output = subsetSumsUpTo d (X : Multiset (Fin d → ℕ)) t ∧
          r.cost ≤ scaleTreeCostBound M_node X t}
      have hnodes_eq : scaleTreeNodes X t =
          1 + scaleTreeNodes X₁ (t / 2) + scaleTreeNodes X₂ (t / 2) := by
        rw [scaleTreeNodes_eq]; simp [hbase, X₁, X₂]
      let f_step : SubsetSumResult d → SubsetSumResult d → PMF (SubsetSumResult d) :=
        fun r₁ r₂ ↦
          let s_est := r₁.output.card ^ (4 * d) * r₂.output.card ^ (4 * d) * X.length ^ (4 * d)
          let s_call := max s_est N_err
          (fastSubsetSumPMF d C_conv X t s_call).map fun tr ↦
            ⟨tr.output, r₁.cost + r₂.cost + tr.cost + ((X.length + 1 : ℕ) : ℝ)⟩
      have hinner_fn : ∀ r₁ ∈ (subsetSumScaleRec d C_conv N_err X₁ (t / 2)).support, r₁ ∈ Good₁ →
          (((subsetSumScaleRec d C_conv N_err X₂ (t / 2)).bind (f_step r₁)).toOuterMeasure
            GoodXᶜ).toReal ≤ ((scaleTreeNodes X₂ (t / 2) : ℝ) + 1) / ((N_err : ℝ) + 2) ^ 40 := by
        intro r₁ _ hr₁
        have hstep_fn : ∀ r₂ ∈ (subsetSumScaleRec d C_conv N_err X₂ (t / 2)).support, r₂ ∈ Good₂ →
            ((f_step r₁ r₂).toOuterMeasure GoodXᶜ).toReal ≤ (1 : ℝ) / ((N_err : ℝ) + 2) ^ 40 :=
          fun r₂ _ hr₂ ↦
            subsetSumScaleRec_step_prob d C_conv hC S_root N_err M_node hMnode_step X t hbase
              hX_le hS_le r₁ r₂ hr₁ hr₂
        have hinner := Cslib.Probability.PMF.toOuterMeasure_bind_failure_toReal_le
          (subsetSumScaleRec d C_conv N_err X₂ (t / 2)) (f_step r₁) Good₂ GoodXᶜ
          (div_nonneg zero_le_one (pow_nonneg (add_nonneg (Nat.cast_nonneg _) (by norm_num)) 40))
          hstep_fn
        exact hinner.trans ((add_le_add ih2 le_rfl).trans_eq (add_div _ _ _).symm)
      have houter := Cslib.Probability.PMF.toOuterMeasure_bind_failure_toReal_le
        (subsetSumScaleRec d C_conv N_err X₁ (t / 2))
        (fun r₁ ↦ (subsetSumScaleRec d C_conv N_err X₂ (t / 2)).bind (f_step r₁))
        Good₁ GoodXᶜ
        (div_nonneg (add_nonneg (Nat.cast_nonneg _) zero_le_one)
          (pow_nonneg (add_nonneg (Nat.cast_nonneg _) (by norm_num)) 40))
        hinner_fn
      have htot_eq : (scaleTreeNodes X₁ (t / 2) : ℝ) / ((N_err : ℝ) + 2) ^ 40 +
          ((scaleTreeNodes X₂ (t / 2) : ℝ) + 1) / ((N_err : ℝ) + 2) ^ 40 =
          (scaleTreeNodes X t : ℝ) / ((N_err : ℝ) + 2) ^ 40 := by
        rw [← add_div, hnodes_eq]; congr 1; push_cast; ring
      exact houter.trans ((add_le_add ih1 le_rfl).trans_eq htot_eq)

/-- Explicit constant for Theorems 1.3 and 1.1 (`subsetSum_highDim_theorem` and
`subsetSum_1d_theorem`). -/
noncomputable def subsetSumHighDimConst (d : ℕ) (C_conv : ℝ) : ℝ :=
  18 * ((2 : ℝ) ^ d + 5 + subsetSumTimeConst d C_conv * ((12 * d + 2 : ℕ) : ℝ) ^ (2 * d + 24))

private theorem subsetSum_level_sum_le {d : ℕ} (X : List (Fin d → ℕ)) (t ℓ : ℕ)
    (M_node : ℝ) (hMnode_nn : 0 ≤ M_node) :
    let S := subsetSumsUpTo d (X : Multiset (Fin d → ℕ)) t
    ((scaleTreeLevels X t ℓ).map fun Y : List (Fin d → ℕ) ↦
      M_node * ((Y.length : ℝ) +
        (((subsetSumsUpTo d (Multiset.ofList Y) (t / 2 ^ ℓ)).card : ℝ) + 1) *
          ((Y.length : ℝ) + 1) ^ (1 - 1 / ((d : ℝ) + 1)))).sum ≤
    6 * M_node * ((X.length : ℝ) + ((S.card : ℝ) + 1) *
      ((X.length : ℝ) + 1) ^ (1 - 1 / ((d : ℝ) + 1))) := by
  dsimp only
  set S := subsetSumsUpTo d (X : Multiset (Fin d → ℕ)) t
  have hp_nn : 0 ≤ 1 - 1 / ((d : ℝ) + 1) := by
    have : 1 / ((d : ℝ) + 1) ≤ 1 :=
      div_le_one_of_le₀ (by linarith [Nat.cast_nonneg (α := ℝ) d]) (by positivity)
    linarith
  have hp_le1 : 1 - 1 / ((d : ℝ) + 1) ≤ 1 := by
    have : (0 : ℝ) ≤ 1 / ((d : ℝ) + 1) := by positivity
    linarith
  set Ls := scaleTreeLevels X t ℓ
  have hinv := scaleTreeLevels_inv X t ℓ
  have hLs_sub : (Ls.map Multiset.ofList).sum ≤ (X : Multiset (Fin d → ℕ)) := hinv.2.1
  have hLs_sum_len : (Ls.map List.length).sum ≤ X.length := by
    have h1 := Multiset.card_le_card hLs_sub
    have hcard_eq : ((Ls.map Multiset.ofList).sum).card = (Ls.map List.length).sum := by
      clear h1 hLs_sub hinv
      induction Ls with
      | nil => simp
      | cons Y Ys ih => simp [ih]
    rwa [hcard_eq, Multiset.coe_card] at h1
  have hLs_mul : Ls.length * (t / 2 ^ ℓ) ≤ t :=
    (Nat.mul_le_mul_right (t / 2 ^ ℓ) hinv.1).trans (Nat.mul_div_le t (2 ^ ℓ))
  have hchunk := sum_card_sub_one_chunk_le (X : Multiset (Fin d → ℕ)) (t / 2 ^ ℓ) t Ls
    hLs_sub hLs_mul
  have hitem : ∀ Y ∈ Ls,
      M_node * ((Y.length : ℝ) +
        (((subsetSumsUpTo d (Multiset.ofList Y) (t / 2 ^ ℓ)).card : ℝ) + 1) *
          ((Y.length : ℝ) + 1) ^ (1 - 1 / ((d : ℝ) + 1))) ≤
      M_node * (5 * (Y.length : ℝ) +
        (((subsetSumsUpTo d (Multiset.ofList Y) (t / 2 ^ ℓ)).card - 1 : ℕ) : ℝ) *
          ((X.length : ℝ) + 1) ^ (1 - 1 / ((d : ℝ) + 1))) := by
    intro Y hY
    refine mul_le_mul_of_nonneg_left ?_ hMnode_nn
    have hY1 : 1 ≤ Y.length := hinv.2.2.1 Y hY
    have hY_le_X : Y.length ≤ X.length :=
      (List.le_sum_of_mem (List.mem_map.2 ⟨Y, hY, rfl⟩)).trans hLs_sum_len
    have hYpow_lin : ((Y.length : ℝ) + 1) ^ (1 - 1 / ((d : ℝ) + 1)) ≤ 2 * (Y.length : ℝ) := by
      have h1 : ((Y.length : ℝ) + 1) ^ (1 - 1 / ((d : ℝ) + 1)) ≤
          ((Y.length : ℝ) + 1) ^ (1 : ℝ) :=
        Real.rpow_le_rpow_of_exponent_le (by linarith [Nat.cast_nonneg (α := ℝ) Y.length]) hp_le1
      rw [Real.rpow_one] at h1
      have hY1_r : (1 : ℝ) ≤ (Y.length : ℝ) := by exact_mod_cast hY1
      linarith
    have hYpow_X : ((Y.length : ℝ) + 1) ^ (1 - 1 / ((d : ℝ) + 1)) ≤
        ((X.length : ℝ) + 1) ^ (1 - 1 / ((d : ℝ) + 1)) :=
      Real.rpow_le_rpow (by positivity) (by
        have : (Y.length : ℝ) ≤ (X.length : ℝ) := Nat.cast_le.2 hY_le_X; linarith) hp_nn
    have hSposY : 1 ≤ (subsetSumsUpTo d (Multiset.ofList Y) (t / 2 ^ ℓ)).card :=
      card_subsetSumsUpTo_pos d _ _
    have hsplitS : ((subsetSumsUpTo d (Multiset.ofList Y) (t / 2 ^ ℓ)).card : ℝ) + 1 =
        (((subsetSumsUpTo d (Multiset.ofList Y) (t / 2 ^ ℓ)).card - 1 : ℕ) : ℝ) + 2 := by
      rw [Nat.cast_sub hSposY, Nat.cast_one]; ring
    rw [hsplitS, add_mul]
    have hmul := mul_le_mul_of_nonneg_left hYpow_X
      (Nat.cast_nonneg (α := ℝ) ((subsetSumsUpTo d (Multiset.ofList Y) (t / 2 ^ ℓ)).card - 1))
    linarith
  have hsum_gen : ∀ L' : List (List (Fin d → ℕ)),
      (∀ Y ∈ L',
        M_node * ((Y.length : ℝ) +
          (((subsetSumsUpTo d (Multiset.ofList Y) (t / 2 ^ ℓ)).card : ℝ) + 1) *
            ((Y.length : ℝ) + 1) ^ (1 - 1 / ((d : ℝ) + 1))) ≤
        M_node * (5 * (Y.length : ℝ) +
          (((subsetSumsUpTo d (Multiset.ofList Y) (t / 2 ^ ℓ)).card - 1 : ℕ) : ℝ) *
            ((X.length : ℝ) + 1) ^ (1 - 1 / ((d : ℝ) + 1)))) →
      (L'.map fun Y : List (Fin d → ℕ) ↦
        M_node * ((Y.length : ℝ) +
          (((subsetSumsUpTo d (Multiset.ofList Y) (t / 2 ^ ℓ)).card : ℝ) + 1) *
            ((Y.length : ℝ) + 1) ^ (1 - 1 / ((d : ℝ) + 1)))).sum ≤
      M_node * (5 * ((L'.map List.length).sum : ℝ) +
        (((L'.map fun Y : List (Fin d → ℕ) ↦
            (subsetSumsUpTo d (Multiset.ofList Y) (t / 2 ^ ℓ)).card - 1).sum : ℕ) : ℝ) *
          ((X.length : ℝ) + 1) ^ (1 - 1 / ((d : ℝ) + 1))) := by
    intro L'
    induction L' with
    | nil => intro _; simp
    | cons Y Ys ih =>
      intro h
      simp only [List.map_cons, List.sum_cons, Nat.cast_add]
      have h1 := h Y (List.mem_cons_self ..)
      have h2 := ih fun W hW ↦ h W (List.mem_cons_of_mem Y hW)
      linarith
  refine (hsum_gen Ls hitem).trans ?_
  have h5X : 5 * ((Ls.map List.length).sum : ℝ) ≤ 5 * (X.length : ℝ) := by
    have : ((Ls.map List.length).sum : ℝ) ≤ (X.length : ℝ) := Nat.cast_le.2 hLs_sum_len
    linarith
  have h1S : (((Ls.map fun Y : List (Fin d → ℕ) ↦
      (subsetSumsUpTo d (Multiset.ofList Y) (t / 2 ^ ℓ)).card - 1).sum : ℕ) : ℝ) ≤
      (S.card : ℝ) + 1 := by
    have h1 : (((Ls.map fun Y : List (Fin d → ℕ) ↦
        (subsetSumsUpTo d (Multiset.ofList Y) (t / 2 ^ ℓ)).card - 1).sum : ℕ) : ℝ) ≤
        (S.card : ℝ) := by exact_mod_cast hchunk
    linarith
  have hcomb : 5 * ((Ls.map List.length).sum : ℝ) +
      (((Ls.map fun Y : List (Fin d → ℕ) ↦
          (subsetSumsUpTo d (Multiset.ofList Y) (t / 2 ^ ℓ)).card - 1).sum : ℕ) : ℝ) *
        ((X.length : ℝ) + 1) ^ (1 - 1 / ((d : ℝ) + 1)) ≤
      6 * ((X.length : ℝ) + ((S.card : ℝ) + 1) *
        ((X.length : ℝ) + 1) ^ (1 - 1 / ((d : ℝ) + 1))) := by
    have hmul := mul_le_mul_of_nonneg_right h1S
      (show (0 : ℝ) ≤ ((X.length : ℝ) + 1) ^ (1 - 1 / ((d : ℝ) + 1)) by positivity)
    linarith [Nat.cast_nonneg (α := ℝ) X.length,
      show (0 : ℝ) ≤ ((S.card : ℝ) + 1) *
        ((X.length : ℝ) + 1) ^ (1 - 1 / ((d : ℝ) + 1)) by positivity]
  have hMcomb := mul_le_mul_of_nonneg_left hcomb hMnode_nn
  have hrew : ∀ a b : ℝ, a * (6 * b) = 6 * a * b := fun _ _ ↦ by ring
  exact hMcomb.trans_eq (hrew ..)

private theorem clog2_add_one_le_three_mul (n : ℕ) (M : ℝ) {L : ℝ}
    (hXleM : (n : ℝ) + 2 ≤ M) (hL : Real.log M + 1 ≤ L) :
    ((Nat.clog 2 n + 1 : ℕ) : ℝ) ≤ 3 * L := by
  have hcl_log : Nat.clog 2 n ≤ Nat.log 2 (n + 2) + 1 := by
    by_cases h0 : n = 0
    · simp [h0]
    · exact ((Nat.clog_le_iff_le_pow (by omega : 1 < 2)).2
        (Nat.lt_pow_succ_log_self (by omega : 1 < 2) n).le).trans
        (Nat.add_le_add_right (Nat.log_mono_right (by omega)) 1)
  have h1 := natLog2_le_two_mul_realLog n
  have h2 := Real.log_le_log (by positivity) hXleM
  have hlog0 : 0 ≤ Real.log ((n : ℝ) + 2) :=
    Real.log_nonneg (by linarith only [Nat.cast_nonneg (α := ℝ) n])
  have hcl_r : (Nat.clog 2 n : ℝ) ≤ (Nat.log 2 (n + 2) : ℝ) + 1 := by exact_mod_cast hcl_log
  push_cast
  linarith only [hcl_r, h1, h2, hL, hlog0]

private theorem mul_three_six_assoc (a b c e : ℝ) :
    (3 * a) * (6 * (b * c) * e) = (18 * b) * e * (a * c) := by ring

private theorem subsetSum_highDim_cost_le (d : ℕ) (C_conv : ℝ) (hC : 0 ≤ C_conv)
    (X : List (Fin d → ℕ)) (t : ℕ) :
    let S := subsetSumsUpTo d (X : Multiset (Fin d → ℕ)) t
    let M : ℝ := max (S.card : ℝ) (X.length : ℝ) + 2
    let L : ℝ := Real.log M + Real.log ((d : ℝ) + 2) + 1
    let M_node : ℝ := ((2 : ℝ) ^ d + 5 +
      subsetSumTimeConst d C_conv * ((12 * d + 2 : ℕ) : ℝ) ^ (2 * d + 24)) *
      L ^ (2 * d + 24)
    ((2 : ℝ) ^ d + 3 ≤ M_node) ∧
    ((1 + subsetSumTimeConst d C_conv * ((12 * d + 2 : ℕ) : ℝ) ^ (2 * d + 24)) *
      L ^ (2 * d + 24) ≤ M_node) ∧
    scaleTreeCostBound M_node X t ≤
      subsetSumHighDimConst d C_conv *
        ((X.length : ℝ) + ((S.card : ℝ) + 1) *
          ((X.length : ℝ) + 1) ^ (1 - 1 / ((d : ℝ) + 1))) *
        L ^ (2 * d + 25) := by
  dsimp only
  set S := subsetSumsUpTo d (X : Multiset (Fin d → ℕ)) t
  set M : ℝ := max (S.card : ℝ) (X.length : ℝ) + 2
  set L : ℝ := Real.log M + Real.log ((d : ℝ) + 2) + 1
  set B_node : ℝ := (2 : ℝ) ^ d + 5 +
    subsetSumTimeConst d C_conv * ((12 * d + 2 : ℕ) : ℝ) ^ (2 * d + 24)
  set M_node : ℝ := B_node * L ^ (2 * d + 24)
  have hM2 : (2 : ℝ) ≤ M := by
    have hnn : (0 : ℝ) ≤ max (S.card : ℝ) (X.length : ℝ) :=
      le_trans (Nat.cast_nonneg S.card) (le_max_left _ _)
    dsimp only [M]; linarith only [hnn]
  have hlogM_nn : 0 ≤ Real.log M := Real.log_nonneg (by linarith only [hM2])
  have hlogd_nn : 0 ≤ Real.log ((d : ℝ) + 2) :=
    Real.log_nonneg (by linarith only [Nat.cast_nonneg (α := ℝ) d])
  have hL1 : 1 ≤ L := by dsimp only [L]; linarith only [hlogM_nn, hlogd_nn]
  have hLpow1 : 1 ≤ L ^ (2 * d + 24) := one_le_pow₀ hL1
  have hLpow_nn : 0 ≤ L ^ (2 * d + 24) := le_trans zero_le_one hLpow1
  have htime_nn : 0 ≤ subsetSumTimeConst d C_conv := subsetSumTimeConst_nonneg d hC
  have hterm_nn : 0 ≤ subsetSumTimeConst d C_conv * ((12 * d + 2 : ℕ) : ℝ) ^ (2 * d + 24) :=
    mul_nonneg htime_nn (pow_nonneg (Nat.cast_nonneg _) _)
  have h2d_nn : (0 : ℝ) ≤ (2 : ℝ) ^ d := pow_nonneg (by norm_num) d
  have hB_nn : 0 ≤ B_node := add_nonneg (add_nonneg h2d_nn (by norm_num)) hterm_nn
  have hMnode_nn : 0 ≤ M_node := mul_nonneg hB_nn hLpow_nn
  refine ⟨?_, ?_, ?_⟩
  · have ha : (2 : ℝ) ^ d + 3 ≤ B_node :=
      le_add_of_le_of_nonneg (add_le_add le_rfl (by norm_num : (3 : ℝ) ≤ 5)) hterm_nn
    exact ha.trans (le_mul_of_one_le_right hB_nn hLpow1)
  · refine mul_le_mul_of_nonneg_right ?_ hLpow_nn
    exact add_le_add (le_add_of_nonneg_of_le h2d_nn (by norm_num : (1 : ℝ) ≤ 5)) le_rfl
  · have hlevel_le : ∀ ℓ ∈ Finset.range (Nat.clog 2 X.length + 1),
        ((scaleTreeLevels X t ℓ).map fun Y : List (Fin d → ℕ) ↦
          M_node * ((Y.length : ℝ) +
            (((subsetSumsUpTo d (Multiset.ofList Y) (t / 2 ^ ℓ)).card : ℝ) + 1) *
              ((Y.length : ℝ) + 1) ^ (1 - 1 / ((d : ℝ) + 1)))).sum ≤
        6 * M_node * ((X.length : ℝ) + ((S.card : ℝ) + 1) *
          ((X.length : ℝ) + 1) ^ (1 - 1 / ((d : ℝ) + 1))) := fun ℓ _ ↦
      subsetSum_level_sum_le X t ℓ M_node hMnode_nn
    have hclog_le : ((Nat.clog 2 X.length + 1 : ℕ) : ℝ) ≤ 3 * L :=
      clog2_add_one_le_three_mul X.length M
        (add_le_add (le_max_right (S.card : ℝ) (X.length : ℝ)) le_rfl)
        (add_le_add (le_add_of_nonneg_right hlogd_nn) le_rfl)
    have hX1_nn : 0 ≤ (X.length : ℝ) + 1 := add_nonneg (Nat.cast_nonneg _) zero_le_one
    have hQ_nn : 0 ≤ (X.length : ℝ) + ((S.card : ℝ) + 1) *
        ((X.length : ℝ) + 1) ^ (1 - 1 / ((d : ℝ) + 1)) :=
      add_nonneg (Nat.cast_nonneg _)
        (mul_nonneg (add_nonneg (Nat.cast_nonneg _) zero_le_one) (Real.rpow_nonneg hX1_nn _))
    have h6MQ_nn : 0 ≤ 6 * M_node * ((X.length : ℝ) + ((S.card : ℝ) + 1) *
        ((X.length : ℝ) + 1) ^ (1 - 1 / ((d : ℝ) + 1))) :=
      mul_nonneg (mul_nonneg (by norm_num) hMnode_nn) hQ_nn
    rw [scaleTreeCostBound]
    calc
      ∑ ℓ ∈ Finset.range (Nat.clog 2 X.length + 1), _
        ≤ ∑ _ℓ ∈ Finset.range (Nat.clog 2 X.length + 1),
            6 * M_node * ((X.length : ℝ) + ((S.card : ℝ) + 1) *
              ((X.length : ℝ) + 1) ^ (1 - 1 / ((d : ℝ) + 1))) :=
          Finset.sum_le_sum hlevel_le
      _ = ((Nat.clog 2 X.length + 1 : ℕ) : ℝ) * (6 * M_node * ((X.length : ℝ) +
            ((S.card : ℝ) + 1) * ((X.length : ℝ) + 1) ^ (1 - 1 / ((d : ℝ) + 1)))) := by
          rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
      _ ≤ (3 * L) * (6 * M_node * ((X.length : ℝ) +
            ((S.card : ℝ) + 1) * ((X.length : ℝ) + 1) ^ (1 - 1 / ((d : ℝ) + 1)))) :=
          mul_le_mul_of_nonneg_right hclog_le h6MQ_nn
      _ = subsetSumHighDimConst d C_conv *
            ((X.length : ℝ) + ((S.card : ℝ) + 1) *
              ((X.length : ℝ) + 1) ^ (1 - 1 / ((d : ℝ) + 1))) *
            (L * L ^ (2 * d + 24)) := by
          rw [subsetSumHighDimConst]
          exact mul_three_six_assoc L B_node (L ^ (2 * d + 24)) _
      _ = subsetSumHighDimConst d C_conv *
            ((X.length : ℝ) + ((S.card : ℝ) + 1) *
              ((X.length : ℝ) + 1) ^ (1 - 1 / ((d : ℝ) + 1))) *
            L ^ (2 * d + 25) := by
          congr 1; rw [← pow_succ']

/-- **Theorem 1.3 (`thm:subset-sum-high-dim`, `main.tex:315-317`, `main.tex:691-706`)**:
For any `d : ℕ`, any `X : List (Fin d → ℕ)`, and any target `t : ℕ`, the randomized scaling
algorithm `subsetSumHighDimPMF` always returns a subset of `S(X, t)` and simultaneously computes
`S(X, t)` exactly in time
`O((|X| + (|S(X, t)| + 1) * (|X| + 1)^(1 - 1/(d+1))) *`
`(log(max |S(X, t)| |X| + 2) + log(d + 2) + 1)^(2d + 25))`
with probability at least `1 - 1 / (|X| + 2)^39`. -/
theorem subsetSum_highDim_theorem (d : ℕ) (C_conv : ℝ) (hC : 0 ≤ C_conv)
    (X : List (Fin d → ℕ)) (t : ℕ) :
    let p := subsetSumHighDimPMF d C_conv X t
    let S := subsetSumsUpTo d (X : Multiset (Fin d → ℕ)) t
    let M : ℝ := max (S.card : ℝ) (X.length : ℝ) + 2
    let L : ℝ := Real.log M + Real.log ((d : ℝ) + 2) + 1
    (∀ r ∈ p.support, r.output ⊆ S) ∧
    1 - 1 / ((X.length : ℝ) + 2) ^ 39 ≤
      (p.toOuterMeasure {r |
        r.output = S ∧
        r.cost ≤ subsetSumHighDimConst d C_conv *
          ((X.length : ℝ) + ((S.card : ℝ) + 1) *
            ((X.length : ℝ) + 1) ^ (1 - 1 / ((d : ℝ) + 1))) *
          L ^ (2 * d + 25)}).toReal := by
  dsimp only
  set S := subsetSumsUpTo d (X : Multiset (Fin d → ℕ)) t
  set M : ℝ := max (S.card : ℝ) (X.length : ℝ) + 2
  set L : ℝ := Real.log M + Real.log ((d : ℝ) + 2) + 1
  set M_node : ℝ := ((2 : ℝ) ^ d + 5 +
      subsetSumTimeConst d C_conv * ((12 * d + 2 : ℕ) : ℝ) ^ (2 * d + 24)) *
    L ^ (2 * d + 24)
  rw [subsetSumHighDimPMF_eq]
  refine ⟨fun r hr ↦ subsetSumScaleRec_support_subset d C_conv hC X.length X t hr, ?_⟩
  obtain ⟨hMnode_base, hMnode_step, htot_cost⟩ := subsetSum_highDim_cost_le d C_conv hC X t
  have hprob := subsetSumScaleRec_good_prob d C_conv hC S.card X.length M_node hMnode_base
    hMnode_step X t le_rfl le_rfl
  set GoodRec : Set (SubsetSumResult d) :=
    {r | r.output = S ∧ r.cost ≤ scaleTreeCostBound M_node X t}
  set GoodFinal : Set (SubsetSumResult d) :=
    {r | r.output = S ∧
      r.cost ≤ subsetSumHighDimConst d C_conv *
        ((X.length : ℝ) + ((S.card : ℝ) + 1) *
          ((X.length : ℝ) + 1) ^ (1 - 1 / ((d : ℝ) + 1))) *
        L ^ (2 * d + 25)}
  have hsub_good : GoodRec ⊆ GoodFinal := fun r ⟨hout, hcost⟩ ↦ ⟨hout, hcost.trans htot_cost⟩
  have hX2_pos : (0 : ℝ) < (X.length : ℝ) + 2 := by
    linarith only [Nat.cast_nonneg (α := ℝ) X.length]
  have hnodes_le : (scaleTreeNodes X t : ℝ) / ((X.length : ℝ) + 2) ^ 40 ≤
      1 / ((X.length : ℝ) + 2) ^ 39 := by
    have h1 : (scaleTreeNodes X t : ℝ) ≤ (X.length : ℝ) + 2 := by
      have hn : scaleTreeNodes X t ≤ X.length :=
        (scaleTreeNodes_le_sub_one X t).trans (Nat.sub_le _ _)
      have hcast : (scaleTreeNodes X t : ℝ) ≤ (X.length : ℝ) := Nat.cast_le.2 hn
      linarith only [hcast]
    have hpow : ((X.length : ℝ) + 2) ^ 40 = ((X.length : ℝ) + 2) * ((X.length : ℝ) + 2) ^ 39 :=
      pow_succ' _ 39
    rw [div_le_div_iff₀ (pow_pos hX2_pos 40) (pow_pos hX2_pos 39), one_mul, hpow]
    exact mul_le_mul_of_nonneg_right h1 (pow_nonneg hX2_pos.le 39)
  have hsum1 := Cslib.Probability.PMF.toOuterMeasure_toReal_add_compl
    (subsetSumScaleRec d C_conv X.length X t) GoodRec
  have hmono : ((subsetSumScaleRec d C_conv X.length X t).toOuterMeasure GoodRec).toReal ≤
      ((subsetSumScaleRec d C_conv X.length X t).toOuterMeasure GoodFinal).toReal :=
    ENNReal.toReal_mono (Cslib.Probability.PMF.toOuterMeasure_ne_top _ _)
      ((subsetSumScaleRec d C_conv X.length X t).toOuterMeasure.mono hsub_good)
  have h1 : 1 - 1 / ((X.length : ℝ) + 2) ^ 39 ≤
      1 - ((subsetSumScaleRec d C_conv X.length X t).toOuterMeasure GoodRecᶜ).toReal :=
    sub_le_sub_left (hprob.trans hnodes_le) 1
  have h2 : 1 - ((subsetSumScaleRec d C_conv X.length X t).toOuterMeasure GoodRecᶜ).toReal =
      ((subsetSumScaleRec d C_conv X.length X t).toOuterMeasure GoodRec).toReal :=
    (eq_sub_of_add_eq hsum1).symm
  exact (h1.trans_eq h2).trans hmono

/-! ### Theorem 1.1: One-Dimensional Subset Sum (`thm:subset-sum`, `main.tex:286-288`) -/

/-- Output and cost returned by the 1D randomized Subset Sum algorithm (`subsetSum1DPMF`). -/
@[ext]
structure SubsetSum1DResult where
  /-- Computed subset-sum set `⊆ subsetSumsUpTo1D X t`. -/
  output : Finset ℕ
  /-- Total running-time cost in the sparse-convolution query model. -/
  cost : ℝ

/-- **One-dimensional randomized Subset Sum algorithm** (Theorem 1.1, `main.tex:286-288`):
embeds `X : List ℕ` into `Fin 1 → ℕ` via `vec1Equiv.symm`, runs `subsetSumHighDimPMF 1`, and
projects the output back via `vec1Equiv`. -/
noncomputable def subsetSum1DPMF (C_conv : ℝ) (X : List ℕ) (t : ℕ) : PMF SubsetSum1DResult :=
  (subsetSumHighDimPMF 1 C_conv (X.map vec1Equiv.symm) t).map fun r ↦
    ⟨r.output.image vec1Equiv, r.cost⟩

/-- **Theorem 1.1 (`thm:subset-sum`, `main.tex:286-288`)**:
For any multiset `X : List ℕ` and target `t : ℕ`, the randomized algorithm `subsetSum1DPMF`
always returns a subset of `S(X, t)` and simultaneously computes `S(X, t)` exactly in time
`O((|X| + (|S(X, t)| + 1) * sqrt(|X| + 1)) * (log(max |S(X, t)| |X| + 2) + log 3 + 1)^27)`
with probability at least `1 - 1 / (|X| + 2)^39`. -/
theorem subsetSum_1d_theorem (C_conv : ℝ) (hC : 0 ≤ C_conv) (X : List ℕ) (t : ℕ) :
    let p := subsetSum1DPMF C_conv X t
    let S := subsetSumsUpTo1D (X : Multiset ℕ) t
    let M : ℝ := max (S.card : ℝ) (X.length : ℝ) + 2
    let L : ℝ := Real.log M + Real.log 3 + 1
    (∀ r ∈ p.support, r.output ⊆ S) ∧
    1 - 1 / ((X.length : ℝ) + 2) ^ 39 ≤
      (p.toOuterMeasure {r |
        r.output = S ∧
        r.cost ≤ subsetSumHighDimConst 1 C_conv *
          ((X.length : ℝ) + ((S.card : ℝ) + 1) * Real.sqrt ((X.length : ℝ) + 1)) *
          L ^ 27}).toReal := by
  dsimp only
  set Xv : List (Fin 1 → ℕ) := X.map vec1Equiv.symm
  have hXv_len : Xv.length = X.length := List.length_map _
  have hXv_mult : (Xv : Multiset (Fin 1 → ℕ)) = (X : Multiset ℕ).map vec1Equiv.symm := by
    simp [Xv]
  have hS_img : (subsetSumsUpTo 1 (Xv : Multiset (Fin 1 → ℕ)) t).image vec1Equiv =
      subsetSumsUpTo1D (X : Multiset ℕ) t := by
    rw [hXv_mult]
    exact subsetSumsUpTo_one_equiv (X : Multiset ℕ) t
  have hS_card : (subsetSumsUpTo 1 (Xv : Multiset (Fin 1 → ℕ)) t).card =
      (subsetSumsUpTo1D (X : Multiset ℕ) t).card := by
    rw [← hS_img, Finset.card_image_of_injective _ vec1Equiv.injective]
  have h1d := subsetSum_highDim_theorem 1 C_conv hC Xv t
  dsimp only at h1d
  have hsqrt : ((X.length : ℝ) + 1) ^ (1 - 1 / (((1 : ℕ) : ℝ) + 1)) =
      Real.sqrt ((X.length : ℝ) + 1) := by
    rw [Real.sqrt_eq_rpow]
    congr 1; norm_num
  have hlog3 : Real.log (((1 : ℕ) : ℝ) + 2) = Real.log 3 := by congr 1; norm_num
  refine ⟨?_, ?_⟩
  · intro r hr
    simp only [subsetSum1DPMF, PMF.mem_support_map_iff] at hr
    obtain ⟨r', hr', rfl⟩ := hr
    rw [← hS_img]
    exact Finset.image_subset_image (h1d.1 r' hr')
  · rw [subsetSum1DPMF, toOuterMeasure_map_eq]
    have hprob := h1d.2
    rw [hXv_len, hS_card, hsqrt, hlog3] at hprob
    refine hprob.trans (ENNReal.toReal_mono (Cslib.Probability.PMF.toOuterMeasure_ne_top _ _)
      ((subsetSumHighDimPMF 1 C_conv Xv t).toOuterMeasure.mono fun r' ⟨hout, hcost⟩ ↦ ?_))
    refine ⟨?_, hcost⟩
    dsimp only
    rw [hout, hS_img]

end Papers.arxiv_2410_21942
