module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Siddharth Prasad, Ellen Vitercik,
   Maria-Florina Balcan, Tuomas Sandholm, "New Sequence-Independent Lifting Techniques for
   Cutting Planes and When They Induce Facets", arXiv:2401.13773,
   https://arxiv.org/abs/2401.13773. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2401_13773.Defs

/-!
# Superadditive Lifting Functions, Extensions, and Domination Properties

Formalization under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`) of the
superadditivity, undominatedness, convex-combination, and counterexample results in Section 2 and
Appendices A--B of Prasad, Vitercik, Balcan, and Sandholm (`arXiv:2401.13773`):

- **Appendix A** (`stepWeight`, `logisticWeight`, `gns_erratum_stepWeight_counterexample`,
  `gns_erratum_logisticWeight_counterexample`): counterexamples disproving the Gu--Nemhauser--
  Savelsbergh claim for arbitrary nondecreasing symmetric weights `w` via both a step function and
  the logistic weight `w_{0.9}`.
- **Appendix B** (`tildeStepLiftingFn_eq_of_mem_flat`, `tildeStepLiftingFn_eq_of_mem_sloped`,
  `tildeStepLiftingFn_isSuperadditiveOn_reachable`, `tildeStepLiftingFn_isSuperadditiveOn_Ici`,
  `tildeStepLiftingFn_finite_horizon_counterexample`): superadditivity of the infinite-horizon
  extension `tildeStepLiftingFn` on reachable prefix-sum points (and `[0, ∞)` when divergent),
  plus a convergent counterexample (`u i = v i = (1 / 2) ^ i`) showing the piecewise formula
  fails to extend to `[0, ∞)` when `sup_h M_h < ∞`.
- **Theorem 2.1** (`linearLiftingFn_isSuperadditiveOn`, `linearLiftingFn_valid_knapsackPolytope`,
  `pcLiftingFn_isSuperadditiveOn`, `pcLiftingFn_valid_knapsackPolytope`,
  `linearLiftingFn_undominatedOn_compl`, `closedLinearLiftingFn_isSuperadditiveOn`,
  `closedLinearLiftingFn_isUndominatedLiftingFn`, `linearLiftingFn_not_undominated_of_lt`,
  `linearLiftingFn_isUndominatedLiftingFn_of_inv`):
  superadditivity of `g_k` and `g_0`, undominatedness away from sloped right endpoints, full
  undominatedness of `closedLinearLiftingFn` and `g_{1/ρ₁}`, and failure of full
  undominatedness of `g_k` for `k < 1 / ρ₁` when `0 < ρ₁`.
- **Superadditivity threshold when `μ₁ - λ < ρ₁`** (`linearLiftingFn_superadditiveOn_iff_of_lt`,
  `pcLiftingFn_not_superadditive_of_lt`, `linearLiftingFn_superadditive_lt_inv_counterexample`):
  exact threshold `1 / (ρ₁ + 2 (μ₁ - λ)) ≤ k` when `0 < ρ₁` and `μ₁ - λ < ρ₁`.
- **Proposition 2.2 and Example 2.3** (`linearLiftingFn_cut_of_pc_and_gns`,
  `unitCubeHalfspace_inter_subset_linearLiftingFn`, `example_running`): convex-combination
  domination of `g_k` by `g_0` and `g_{1/ρ₁}`, plus the four-item running example.

## Source correspondence

- `appendix.tex:1-16`: `stepWeight`, `logisticWeight`, `gnsErratumWeights`,
  `gnsErratumCover`, `gnsErratumXStar`, `gns_erratum_stepWeight_counterexample`,
  `gns_erratum_logisticWeight_counterexample`.
- `appendix.tex:17-81`: `tildeStepLiftingFn_eq_of_mem_flat`,
  `tildeStepLiftingFn_eq_of_mem_sloped`, `tildeStepLiftingFn_isSuperadditiveOn_reachable`,
  `tildeStepLiftingFn_isSuperadditiveOn_Ici`, `tildeStepLiftingFn_finite_horizon_counterexample`.
- `arxiv.tex:53-55`: `linearLiftingFn_isSuperadditiveOn`,
  `linearLiftingFn_valid_knapsackPolytope`, `pcLiftingFn_isSuperadditiveOn`,
  `pcLiftingFn_valid_knapsackPolytope`, `linearLiftingFn_undominatedOn_compl`,
  `closedLinearLiftingFn_isSuperadditiveOn`, `closedLinearLiftingFn_isUndominatedLiftingFn`,
  `linearLiftingFn_not_undominated_of_lt`, `linearLiftingFn_isUndominatedLiftingFn_of_inv`.
- `arxiv.tex:57`: `linearLiftingFn_superadditiveOn_iff_of_lt`,
  `pcLiftingFn_not_superadditive_of_lt`, `linearLiftingFn_superadditive_lt_inv_counterexample`.
- `arxiv.tex:61-64`: `linearLiftingFn_cut_of_pc_and_gns`,
  `unitCubeHalfspace_inter_subset_linearLiftingFn`.
- `arxiv.tex:82-84`: `example_running`.
-/

public section

namespace Papers.arxiv_2401_13773

open PaperLib Optimization.KnapsackCover

section AppendixA

/-- Symmetric step weight taking `0` below `ρ₁ / 2`, `1 / 2` at `ρ₁ / 2`, and `1` above
`ρ₁ / 2`. -/
noncomputable def stepWeight (ρ₁ x : ℝ) : ℝ :=
  if x < ρ₁ / 2 then 0 else if x = ρ₁ / 2 then 1 / 2 else 1

lemma stepWeight_def (ρ₁ x : ℝ) :
    stepWeight ρ₁ x = if x < ρ₁ / 2 then 0 else if x = ρ₁ / 2 then 1 / 2 else 1 := by rfl

@[simp] lemma stepWeight_apply (ρ₁ x : ℝ) :
    stepWeight ρ₁ x = if x < ρ₁ / 2 then 0 else if x = ρ₁ / 2 then 2⁻¹ else 1 := by
  rw [stepWeight_def, one_div]

lemma stepWeight_of_lt {ρ₁ x : ℝ} (hx : x < ρ₁ / 2) : stepWeight ρ₁ x = 0 := by
  rw [stepWeight_def, ite_eq_left_iff.mpr (fun h ↦ absurd hx h)]

lemma stepWeight_mid (ρ₁ : ℝ) : stepWeight ρ₁ (ρ₁ / 2) = 1 / 2 := by
  rw [stepWeight_def, ite_eq_right_iff.mpr (fun h ↦ absurd h (lt_irrefl _)),
    ite_eq_left_iff.mpr (fun h ↦ absurd rfl h)]

lemma stepWeight_of_gt {ρ₁ x : ℝ} (hx : ρ₁ / 2 < x) : stepWeight ρ₁ x = 1 := by
  rw [stepWeight_def, ite_eq_right_iff.mpr (fun h ↦ absurd h (not_lt.mpr hx.le)),
    ite_eq_right_iff.mpr (fun h ↦ absurd h hx.ne')]

/-- `stepWeight ρ₁` is symmetric around `ρ₁ / 2`: `w(x) + w(ρ₁ - x) = 1`. -/
lemma stepWeight_symm (ρ₁ x : ℝ) : stepWeight ρ₁ x + stepWeight ρ₁ (ρ₁ - x) = 1 := by
  rcases lt_trichotomy x (ρ₁ / 2) with hlt | rfl | hgt
  · rw [stepWeight_of_lt hlt, stepWeight_of_gt (by linarith), zero_add]
  · rw [show ρ₁ - ρ₁ / 2 = ρ₁ / 2 by ring, stepWeight_mid]; norm_num
  · rw [stepWeight_of_gt hgt, stepWeight_of_lt (by linarith), add_zero]

/-- `stepWeight ρ₁` is monotone on `ℝ`. -/
lemma stepWeight_mono (ρ₁ : ℝ) : Monotone (stepWeight ρ₁) := by
  intro x y hxy
  rcases lt_trichotomy x (ρ₁ / 2) with hx | rfl | hx <;>
    rcases lt_trichotomy y (ρ₁ / 2) with hy | rfl | hy
  · rw [stepWeight_of_lt hx, stepWeight_of_lt hy]
  · rw [stepWeight_of_lt hx, stepWeight_mid]; norm_num
  · rw [stepWeight_of_lt hx, stepWeight_of_gt hy]; norm_num
  · exact absurd hxy (not_le.mpr hy)
  · rw [stepWeight_mid]
  · rw [stepWeight_mid, stepWeight_of_gt hy]; norm_num
  · exact absurd hxy (not_le.mpr (hy.trans hx))
  · exact absurd hxy (not_le.mpr hx)
  · rw [stepWeight_of_gt hx, stepWeight_of_gt hy]

/-- `stepWeight ρ₁` maps every real number into `[0, 1]`. -/
lemma stepWeight_mem_Icc (ρ₁ x : ℝ) : stepWeight ρ₁ x ∈ Set.Icc (0 : ℝ) 1 := by
  rw [stepWeight_def]; split_ifs <;> norm_num

/-- Symmetric logistic weight `(1 + exp (-k * (x - ρ₁ / 2)))⁻¹` centered at `ρ₁ / 2`. -/
noncomputable def logisticWeight (ρ₁ k x : ℝ) : ℝ :=
  1 / (1 + Real.exp (-k * (x - ρ₁ / 2)))

lemma logisticWeight_def (ρ₁ k x : ℝ) :
    logisticWeight ρ₁ k x = 1 / (1 + Real.exp (-k * (x - ρ₁ / 2))) := by rfl

@[simp] lemma logisticWeight_apply (ρ₁ k x : ℝ) :
    logisticWeight ρ₁ k x = (1 + Real.exp (-(k * (x - ρ₁ / 2))))⁻¹ := by
  rw [logisticWeight_def, one_div, neg_mul]

/-- `logisticWeight ρ₁ k` satisfies `w(x) + w(ρ₁ - x) = 1` for all `x`. -/
lemma logisticWeight_symm (ρ₁ k x : ℝ) :
    logisticWeight ρ₁ k x + logisticWeight ρ₁ k (ρ₁ - x) = 1 := by
  let u : ℝ := -k * (x - ρ₁ / 2)
  have h1 : -k * (x - ρ₁ / 2) = u := rfl
  have h2 : -k * ((ρ₁ - x) - ρ₁ / 2) = -u := by dsimp [u]; ring
  rw [logisticWeight_def, logisticWeight_def, h1, h2, Real.exp_neg]
  have hp : 0 < Real.exp u := Real.exp_pos u
  have hne1 : 1 + Real.exp u ≠ 0 := by linarith
  have hne2 : 1 + (Real.exp u)⁻¹ ≠ 0 := by positivity
  field_simp [hp.ne', hne1, hne2]; ring

/-- For `0 ≤ k`, `logisticWeight ρ₁ k` is monotone on `ℝ`. -/
lemma logisticWeight_mono {ρ₁ k : ℝ} (hk : 0 ≤ k) : Monotone (logisticWeight ρ₁ k) := by
  intro x y hxy
  rw [logisticWeight_def, logisticWeight_def]
  have hexp : Real.exp (-k * (y - ρ₁ / 2)) ≤ Real.exp (-k * (x - ρ₁ / 2)) :=
    Real.exp_le_exp.mpr (by nlinarith)
  exact one_div_le_one_div_of_le (by positivity) (by linarith)

/-- `logisticWeight ρ₁ k` maps every real number into `[0, 1]`. -/
lemma logisticWeight_mem_Icc (ρ₁ k x : ℝ) : logisticWeight ρ₁ k x ∈ Set.Icc (0 : ℝ) 1 := by
  rw [logisticWeight_def]
  have hexp : 0 < Real.exp (-k * (x - ρ₁ / 2)) := Real.exp_pos _
  exact ⟨by positivity, div_le_one_of_le₀ (by linarith) (by positivity)⟩

/-- Seven-item knapsack weights `![112, 108, 107, 106, 102, 84, 82]` for the GNS counterexample. -/
def gnsErratumWeights : Fin 7 → ℕ := ![112, 108, 107, 106, 102, 84, 82]

lemma gnsErratumWeights_def :
    gnsErratumWeights = ![112, 108, 107, 106, 102, 84, 82] := by rfl

/-- Minimal cover `{1, 2, 3}` (0-indexed) of weight sum `108 + 107 + 106 = 321 > 268`. -/
def gnsErratumCover : Finset (Fin 7) := {1, 2, 3}

lemma gnsErratumCover_def : gnsErratumCover = ({1, 2, 3} : Finset (Fin 7)) := by rfl

/-- Optimal feasible binary point `![0, 0, 0, 0, 1, 1, 1]` satisfying the knapsack constraint
with equality (`102 + 84 + 82 = 268`). -/
def gnsErratumXStar : Fin 7 → ℝ := ![0, 0, 0, 0, 1, 1, 1]

lemma gnsErratumXStar_def : gnsErratumXStar = (![0, 0, 0, 0, 1, 1, 1] : Fin 7 → ℝ) := by rfl

private lemma gnsErratum_isMinimalCover :
    IsMinimalCover gnsErratumWeights 268 gnsErratumCover := by
  rw [isMinimalCover_iff, isCover_iff]
  refine ⟨by decide, fun i hi ↦ ?_⟩
  fin_cases i <;> revert hi <;> decide

private lemma gnsErratum_sortedWeights (k : Fin 3) :
    sortedWeights gnsErratumWeights gnsErratumCover k.1 = ![108, 107, 106] k := by
  have hcard : gnsErratumCover.card = 3 := by decide
  let c : Fin 3 ≃ gnsErratumCover :=
    ⟨fun m ↦ ⟨![1, 2, 3] m, by fin_cases m <;> decide⟩,
      fun ⟨i, hi⟩ ↦ if i = 1 then 0 else if i = 2 then 1 else 2,
      fun m ↦ by fin_cases m <;> decide,
      fun ⟨i, hi⟩ ↦ by fin_cases i <;> revert hi <;> decide⟩
  have hc_anti : Antitone (fun m ↦ gnsErratumWeights (c m)) := fun m₁ m₂ hm ↦ by
    fin_cases m₁ <;> fin_cases m₂ <;> revert hm <;> decide
  rw [sortedWeights_eq_of_bij gnsErratumWeights gnsErratumCover ((finCongr hcard).trans c)
    (fun _ _ hm ↦ hc_anti (Fin.mk_le_mk.mpr (Fin.mk_le_mk.mp hm))) ⟨k.1, by omega⟩]
  fin_cases k <;> rfl

private lemma gnsErratum_cut_sum (w : ℝ → ℝ) :
    ∑ j ∈ gnsErratumCover, gnsErratumXStar j +
        ∑ j ∈ Finset.univ \ gnsErratumCover,
          gnsLiftingFn gnsErratumWeights 268 gnsErratumCover w (gnsErratumWeights j : ℝ) *
            gnsErratumXStar j =
      gnsLiftingFn gnsErratumWeights 268 gnsErratumCover w 102 +
        gnsLiftingFn gnsErratumWeights 268 gnsErratumCover w 84 +
        gnsLiftingFn gnsErratumWeights 268 gnsErratumCover w 82 := by
  have hD : Finset.univ \ gnsErratumCover = ({0, 4, 5, 6} : Finset (Fin 7)) := by decide
  rw [hD, gnsErratumCover_def]
  simp only [Finset.mem_insert, Finset.mem_singleton, Fin.isValue, Finset.sum_insert,
    Finset.sum_singleton, not_false_eq_true, Fin.reduceEq, or_self]
  norm_num [gnsErratumXStar_def, gnsErratumWeights_def]
  ring

/-- Verified cover parameters and optimal feasible point for the seven-item GNS counterexample:
`C = {1, 2, 3}` is a minimal cover with `μ₁ = 108`, `μ₂ = 215`, `μ₃ = 321`, `λ = 53`,
`ρ₀ = 53`, `ρ₁ = 52`, `ρ₂ = 51`, and `μ₁ - λ = 55 ≥ 52 = ρ₁`. -/
theorem gnsErratum_params :
    IsMinimalCover gnsErratumWeights 268 gnsErratumCover ∧
      gnsErratumXStar ∈ knapsackPoints gnsErratumWeights 268 ∧
      prefixSum gnsErratumWeights gnsErratumCover 1 = 108 ∧
      prefixSum gnsErratumWeights gnsErratumCover 2 = 215 ∧
      prefixSum gnsErratumWeights gnsErratumCover 3 = 321 ∧
      coverExcess gnsErratumWeights 268 gnsErratumCover = 53 ∧
      guRho gnsErratumWeights 268 gnsErratumCover 0 = 53 ∧
      guRho gnsErratumWeights 268 gnsErratumCover 1 = 52 ∧
      guRho gnsErratumWeights 268 gnsErratumCover 2 = 51 ∧
      (prefixSum gnsErratumWeights gnsErratumCover 1 : ℝ) -
        coverExcess gnsErratumWeights 268 gnsErratumCover = 55 ∧
      guRho gnsErratumWeights 268 gnsErratumCover 1 ≤
        (prefixSum gnsErratumWeights gnsErratumCover 1 : ℝ) -
          coverExcess gnsErratumWeights 268 gnsErratumCover := by
  have hsw0 : sortedWeights gnsErratumWeights gnsErratumCover 0 = 108 := gnsErratum_sortedWeights 0
  have hsw1 : sortedWeights gnsErratumWeights gnsErratumCover 1 = 107 := gnsErratum_sortedWeights 1
  have hsw2 : sortedWeights gnsErratumWeights gnsErratumCover 2 = 106 := gnsErratum_sortedWeights 2
  have hμ1 : prefixSum gnsErratumWeights gnsErratumCover 1 = 108 := by
    rw [prefixSum_succ, prefixSum_zero, zero_add, hsw0]
  have hμ2 : prefixSum gnsErratumWeights gnsErratumCover 2 = 215 := by
    rw [prefixSum_succ, hμ1, hsw1]
  have hμ3 : prefixSum gnsErratumWeights gnsErratumCover 3 = 321 := by
    rw [prefixSum_succ, hμ2, hsw2]
  have hcard : gnsErratumCover.card = 3 := by decide
  have hlam : coverExcess gnsErratumWeights 268 gnsErratumCover = 53 := by
    rw [coverExcess_def, hcard, hμ3]; norm_num
  have hρ0 : guRho gnsErratumWeights 268 gnsErratumCover 0 = 53 := by
    rw [guRho_def, hsw0, hlam]; norm_num
  have hρ1 : guRho gnsErratumWeights 268 gnsErratumCover 1 = 52 := by
    rw [guRho_def, hsw0, hsw1, hlam]; norm_num
  have hρ2 : guRho gnsErratumWeights 268 gnsErratumCover 2 = 51 := by
    rw [guRho_def, hsw0, hsw2, hlam]; norm_num
  have hx : gnsErratumXStar ∈ knapsackPoints gnsErratumWeights 268 := by
    rw [mem_knapsackPoints_iff]
    refine ⟨fun j ↦ by fin_cases j <;> norm_num [gnsErratumXStar_def], ?_⟩
    rw [Fin.sum_univ_seven]; norm_num [gnsErratumWeights_def, gnsErratumXStar_def]
  exact ⟨gnsErratum_isMinimalCover, hx, hμ1, hμ2, hμ3, hlam, hρ0, hρ1, hρ2,
    by rw [hμ1, hlam]; norm_num, by rw [hμ1, hlam, hρ1]; norm_num⟩

private lemma gnsErratum_eval_sloped1 (w : ℝ → ℝ) {z : ℝ} (hz1 : 55 < z) (hz2 : z ≤ 107) :
    gnsLiftingFn gnsErratumWeights 268 gnsErratumCover w z = 1 - w (107 - z) := by
  obtain ⟨hC, _, hμ1, _, _, hlam, _, hρ1, _, _, _⟩ := gnsErratum_params
  have hz : z ∈ slopedInterval gnsErratumWeights 268 gnsErratumCover 1 := by
    rw [mem_slopedInterval_iff, hμ1, hlam, hρ1]; norm_num; exact ⟨hz1, hz2⟩
  rw [gnsLiftingFn_eq_of_mem_slopedInterval hC w le_rfl (by decide) hz, hμ1, hlam, hρ1]
  norm_num

private lemma gnsErratum_eval_sloped2 (w : ℝ → ℝ) {z : ℝ} (hz1 : 162 < z) (hz2 : z ≤ 213) :
    gnsLiftingFn gnsErratumWeights 268 gnsErratumCover w z = 2 - w (213 - z) := by
  obtain ⟨hC, _, _, hμ2, _, hlam, _, _, hρ2, _, _⟩ := gnsErratum_params
  have hz : z ∈ slopedInterval gnsErratumWeights 268 gnsErratumCover 2 := by
    rw [mem_slopedInterval_iff, hμ2, hlam, hρ2]; norm_num; exact ⟨hz1, hz2⟩
  rw [gnsLiftingFn_eq_of_mem_slopedInterval hC w (by decide) (by decide) hz, hμ2, hlam, hρ2]
  norm_num

/-- Counterexample using `stepWeight 52`: `stepWeight 52` is monotone on `[0, 52]`, takes values
in `[0, 1]`, and satisfies `w(x) + w(52 - x) = 1`, yet `gnsLiftingFn ... (stepWeight 52)` fails
superadditivity at `82 + 82 = 164` (`1 + 1 > 1`) and produces a cut violated by `xStar`. -/
theorem gns_erratum_stepWeight_counterexample :
    let w := stepWeight 52
    let g := gnsLiftingFn gnsErratumWeights 268 gnsErratumCover w
    MonotoneOn w (Set.Icc 0 52) ∧
      (∀ x ∈ Set.Icc (0 : ℝ) 52, w x ∈ Set.Icc (0 : ℝ) 1) ∧
      (∀ x, w x + w (52 - x) = 1) ∧
      ¬ Function.IsSuperadditiveOn g (Set.Icc 0 268) ∧
      2 < ∑ j ∈ gnsErratumCover, gnsErratumXStar j +
        ∑ j ∈ Finset.univ \ gnsErratumCover, g (gnsErratumWeights j : ℝ) * gnsErratumXStar j ∧
      ¬ (∀ x ∈ knapsackPoints gnsErratumWeights 268,
        ∑ j ∈ gnsErratumCover, x j +
          ∑ j ∈ Finset.univ \ gnsErratumCover, g (gnsErratumWeights j : ℝ) * x j ≤
            (gnsErratumCover.card : ℝ) - 1) := by
  intro w g
  have hg82 : g 82 = 1 := by
    dsimp [g, w]
    rw [gnsErratum_eval_sloped1 _ (by norm_num) (by norm_num),
      stepWeight_of_lt (by norm_num : (107 - 82 : ℝ) < 52 / 2)]
    norm_num
  have hg84 : g 84 = 1 := by
    dsimp [g, w]
    rw [gnsErratum_eval_sloped1 _ (by norm_num) (by norm_num),
      stepWeight_of_lt (by norm_num : (107 - 84 : ℝ) < 52 / 2)]
    norm_num
  have hg102 : g 102 = 1 := by
    dsimp [g, w]
    rw [gnsErratum_eval_sloped1 _ (by norm_num) (by norm_num),
      stepWeight_of_lt (by norm_num : (107 - 102 : ℝ) < 52 / 2)]
    norm_num
  have hg164 : g 164 = 1 := by
    dsimp [g, w]
    rw [gnsErratum_eval_sloped2 _ (by norm_num) (by norm_num),
      stepWeight_of_gt (by norm_num : (52 / 2 : ℝ) < 213 - 164)]
    norm_num
  have hnsup : ¬ Function.IsSuperadditiveOn g (Set.Icc 0 268) := by
    intro hsup
    have h := (Function.isSuperadditiveOn_iff g (Set.Icc 0 268)).mp hsup
      (by constructor <;> norm_num : (82 : ℝ) ∈ Set.Icc 0 268)
      (by constructor <;> norm_num : (82 : ℝ) ∈ Set.Icc 0 268)
      (by constructor <;> norm_num : (82 : ℝ) + 82 ∈ Set.Icc 0 268)
    rw [show (82 : ℝ) + 82 = 164 by norm_num, hg82, hg164] at h
    norm_num at h
  have hviol : 2 < ∑ j ∈ gnsErratumCover, gnsErratumXStar j +
      ∑ j ∈ Finset.univ \ gnsErratumCover, g (gnsErratumWeights j : ℝ) * gnsErratumXStar j := by
    rw [gnsErratum_cut_sum]
    change 2 < g 102 + g 84 + g 82
    rw [hg102, hg84, hg82]; norm_num
  have hx := gnsErratum_params.2.1
  have hcard : (gnsErratumCover.card : ℝ) - 1 = 2 := by
    rw [show gnsErratumCover.card = 3 by decide]; norm_num
  refine ⟨(stepWeight_mono 52).monotoneOn _, fun x _ ↦ stepWeight_mem_Icc 52 x,
    fun x ↦ stepWeight_symm 52 x, hnsup, hviol, fun hval ↦ ?_⟩
  linarith [hval gnsErratumXStar hx, hviol, hcard]

/-- Counterexample using `logisticWeight 52 (9 / 10)`: `w_{0.9}` is monotone on `[0, 52]`, takes
values in `[0, 1]`, and satisfies `w(x) + w(52 - x) = 1`, yet `gnsLiftingFn ... (w_{0.9})` fails
superadditivity at `82 + 82 = 164` and yields an invalid cut violated by `xStar`. -/
theorem gns_erratum_logisticWeight_counterexample :
    let w := logisticWeight 52 (9 / 10)
    let g := gnsLiftingFn gnsErratumWeights 268 gnsErratumCover w
    MonotoneOn w (Set.Icc 0 52) ∧
      (∀ x ∈ Set.Icc (0 : ℝ) 52, w x ∈ Set.Icc (0 : ℝ) 1) ∧
      (∀ x, w x + w (52 - x) = 1) ∧
      ¬ Function.IsSuperadditiveOn g (Set.Icc 0 268) ∧
      2 < ∑ j ∈ gnsErratumCover, gnsErratumXStar j +
        ∑ j ∈ Finset.univ \ gnsErratumCover, g (gnsErratumWeights j : ℝ) * gnsErratumXStar j ∧
      ¬ (∀ x ∈ knapsackPoints gnsErratumWeights 268,
        ∑ j ∈ gnsErratumCover, x j +
          ∑ j ∈ Finset.univ \ gnsErratumCover, g (gnsErratumWeights j : ℝ) * x j ≤
            (gnsErratumCover.card : ℝ) - 1) := by
  intro w g
  have hexp09 : (23 / 10 : ℝ) < Real.exp (9 / 10) := by
    have hsum := Real.sum_le_exp_of_nonneg (by norm_num : (0 : ℝ) ≤ 9 / 10) 3
    simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, zero_add,
      Nat.factorial] at hsum
    linarith
  have hexp207 : (21 : ℝ) < Real.exp (207 / 10) := by
    have hlt := Real.add_one_lt_exp (by norm_num : (207 / 10 : ℝ) ≠ 0)
    linarith
  have hg82_gt : (23 / 33 : ℝ) < g 82 := by
    dsimp [g, w]
    rw [gnsErratum_eval_sloped1 _ (by norm_num) (by norm_num), logisticWeight_def,
      show -(9 / 10 : ℝ) * (107 - 82 - 52 / 2) = 9 / 10 by norm_num]
    have hdiv : (1 : ℝ) / (1 + Real.exp (9 / 10)) < 1 / (1 + 23 / 10) :=
      one_div_lt_one_div_of_lt (by norm_num) (by linarith)
    linarith
  have hg84_ge : g 82 ≤ g 84 := by
    dsimp [g, w]
    rw [gnsErratum_eval_sloped1 _ (by norm_num) (by norm_num),
      gnsErratum_eval_sloped1 _ (by norm_num) (by norm_num)]
    linarith [logisticWeight_mono (ρ₁ := 52) (by norm_num : (0 : ℝ) ≤ 9 / 10)
      (by norm_num : (107 - 84 : ℝ) ≤ 107 - 82)]
  have hg102_ge : g 82 ≤ g 102 := by
    dsimp [g, w]
    rw [gnsErratum_eval_sloped1 _ (by norm_num) (by norm_num),
      gnsErratum_eval_sloped1 _ (by norm_num) (by norm_num)]
    linarith [logisticWeight_mono (ρ₁ := 52) (by norm_num : (0 : ℝ) ≤ 9 / 10)
      (by norm_num : (107 - 102 : ℝ) ≤ 107 - 82)]
  have hg164_lt : g 164 < 23 / 22 := by
    dsimp [g, w]
    rw [gnsErratum_eval_sloped2 _ (by norm_num) (by norm_num), logisticWeight_def,
      show -(9 / 10 : ℝ) * (213 - 164 - 52 / 2) = -(207 / 10) by norm_num, Real.exp_neg]
    have hinv : (Real.exp (207 / 10))⁻¹ < (21 : ℝ)⁻¹ :=
      inv_strictAnti₀ (by positivity) hexp207
    have hdiv : (1 : ℝ) / (1 + (21 : ℝ)⁻¹) < 1 / (1 + (Real.exp (207 / 10))⁻¹) :=
      one_div_lt_one_div_of_lt (by positivity) (by linarith)
    linarith
  have hnsup : ¬ Function.IsSuperadditiveOn g (Set.Icc 0 268) := by
    intro hsup
    have h := (Function.isSuperadditiveOn_iff g (Set.Icc 0 268)).mp hsup
      (by constructor <;> norm_num : (82 : ℝ) ∈ Set.Icc 0 268)
      (by constructor <;> norm_num : (82 : ℝ) ∈ Set.Icc 0 268)
      (by constructor <;> norm_num : (82 : ℝ) + 82 ∈ Set.Icc 0 268)
    rw [show (82 : ℝ) + 82 = 164 by norm_num] at h
    linarith
  have hviol : 2 < ∑ j ∈ gnsErratumCover, gnsErratumXStar j +
      ∑ j ∈ Finset.univ \ gnsErratumCover, g (gnsErratumWeights j : ℝ) * gnsErratumXStar j := by
    rw [gnsErratum_cut_sum]
    linarith
  have hx := gnsErratum_params.2.1
  have hcard : (gnsErratumCover.card : ℝ) - 1 = 2 := by
    rw [show gnsErratumCover.card = 3 by decide]; norm_num
  refine ⟨(logisticWeight_mono (by norm_num : (0 : ℝ) ≤ 9 / 10)).monotoneOn _,
    fun x _ ↦ logisticWeight_mem_Icc 52 (9 / 10) x,
    fun x ↦ logisticWeight_symm 52 (9 / 10) x, hnsup, hviol, fun hval ↦ ?_⟩
  linarith [hval gnsErratumXStar hx, hviol, hcard]

end AppendixA

section AppendixB

private lemma stepPrefixSum_nonneg {u v : ℕ → ℝ} (hu : ∀ i, 0 ≤ u i) (hv : ∀ i, 0 ≤ v i)
    (h : ℕ) : 0 ≤ stepPrefixSum u v h :=
  stepPrefixSum_zero u v ▸ stepPrefixSum_mono (fun i ↦ add_nonneg (hu i) (hv i)) (Nat.zero_le h)

private lemma tilde_flat_disjoint {u v : ℕ → ℝ} (hu : ∀ i, 0 ≤ u i) (hv : ∀ i, 0 ≤ v i)
    {h₁ h₂ : ℕ} (hne : h₁ ≠ h₂) :
    Disjoint (Set.Ioc (stepPrefixSum u v h₁) (stepPrefixSum u v h₁ + u h₁))
      (Set.Ioc (stepPrefixSum u v h₂) (stepPrefixSum u v h₂ + u h₂)) := by
  wlog hlt : h₁ < h₂
  · exact (this hu hv hne.symm (by omega)).symm
  exact Set.disjoint_left.mpr fun _ a b ↦ by
    have hm := stepPrefixSum_mono (fun i ↦ add_nonneg (hu i) (hv i)) hlt
    rw [stepPrefixSum_succ] at hm; linarith [a.2, b.1, hv h₁]

private lemma tilde_sloped_disjoint {u v : ℕ → ℝ} (hu : ∀ i, 0 ≤ u i) (hv : ∀ i, 0 ≤ v i)
    {h₁ h₂ : ℕ} (hne : h₁ ≠ h₂) :
    Disjoint (Set.Ioc (stepPrefixSum u v h₁ + u h₁) (stepPrefixSum u v (h₁ + 1)))
      (Set.Ioc (stepPrefixSum u v h₂ + u h₂) (stepPrefixSum u v (h₂ + 1))) := by
  wlog hlt : h₁ < h₂
  · exact (this hu hv hne.symm (by omega)).symm
  exact Set.disjoint_left.mpr fun _ a b ↦ by
    have hm := stepPrefixSum_mono (fun i ↦ add_nonneg (hu i) (hv i)) hlt
    linarith [a.2, b.1, hu h₂]

private lemma tilde_flat_sloped_disjoint {u v : ℕ → ℝ} (hu : ∀ i, 0 ≤ u i) (hv : ∀ i, 0 ≤ v i)
    (h₁ h₂ : ℕ) :
    Disjoint (Set.Ioc (stepPrefixSum u v h₁) (stepPrefixSum u v h₁ + u h₁))
      (Set.Ioc (stepPrefixSum u v h₂ + u h₂) (stepPrefixSum u v (h₂ + 1))) :=
  Set.disjoint_left.mpr fun _ a b ↦ by
    have hm := stepPrefixSum_mono fun i ↦ add_nonneg (hu i) (hv i)
    rcases lt_trichotomy h₁ h₂ with hlt | rfl | hgt
    · have := hm hlt; rw [stepPrefixSum_succ] at this; linarith [a.2, b.1, hv h₁, hu h₂]
    · linarith [a.2, b.1]
    · have := hm (show h₂ + 1 ≤ h₁ by omega); linarith [a.1, b.2]

private lemma exists_step_partition {N : ℕ} (hN : 1 ≤ N) {M u : ℕ → ℝ} (hM0 : M 0 = 0)
    {z : ℝ} (hz : z ∈ Set.Ioc 0 (M (N - 1) + u (N - 1))) :
    (∃ h < N, z ∈ Set.Ioc (M h) (M h + u h)) ∨
      (∃ h, 1 ≤ h ∧ h < N ∧ z ∈ Set.Ioc (M (h - 1) + u (h - 1)) (M h)) := by
  classical
  let S := (Finset.range N).filter fun h ↦ M h < z
  have h0 : 0 ∈ S := Finset.mem_filter.mpr ⟨Finset.mem_range.mpr hN, hM0 ▸ hz.1⟩
  let h := S.max' ⟨0, h0⟩
  have hhS := Finset.mem_filter.mp (S.max'_mem ⟨0, h0⟩)
  by_cases hf : z ≤ M h + u h
  · exact Or.inl ⟨h, Finset.mem_range.mp hhS.1, hhS.2, hf⟩
  have hltN : h + 1 < N := by_contra fun hge ↦ by
    have := Finset.mem_range.mp hhS.1
    exact not_lt_of_ge hz.2 (by rw [show N - 1 = h by omega]; exact not_le.mp hf)
  exact Or.inr ⟨h + 1, Nat.le_add_left 1 h, hltN, ⟨by simpa using hf, by_contra fun hgt ↦
    absurd (S.le_max' _ (Finset.mem_filter.mpr ⟨Finset.mem_range.mpr hltN,
      not_le.mp hgt⟩)) (by omega)⟩⟩

/-- Value of `tildeStepLiftingFn u v w` on the flat interval `(M_h, M_h + u_h]`. -/
theorem tildeStepLiftingFn_eq_of_mem_flat {u v : ℕ → ℝ} (hu : ∀ i, 0 ≤ u i)
    (hv : ∀ i, 0 ≤ v i) (w : ℝ → ℝ) {h : ℕ} {z : ℝ}
    (hz : z ∈ Set.Ioc (stepPrefixSum u v h) (stepPrefixSum u v h + u h)) :
    tildeStepLiftingFn u v w z = (h : ℝ) := by
  classical
  have hzpos : 0 < z := lt_of_le_of_lt (stepPrefixSum_nonneg hu hv h) hz.1
  have hex : ∃ k : ℕ, z ∈ Set.Ioc (stepPrefixSum u v k) (stepPrefixSum u v k + u k) := ⟨h, hz⟩
  rw [tildeStepLiftingFn_def, ite_eq_right_iff.mpr fun hle ↦ absurd hzpos (not_lt.mpr hle),
    dite_eq_left hex]
  congr 1
  by_contra hne
  exact Set.disjoint_left.mp (tilde_flat_disjoint hu hv hne) hex.choose_spec hz

/-- Value of `tildeStepLiftingFn u v w` on the sloped interval `(M_h + u_h, M_{h+1}]`. -/
theorem tildeStepLiftingFn_eq_of_mem_sloped {u v : ℕ → ℝ} (hu : ∀ i, 0 ≤ u i)
    (hv : ∀ i, 0 ≤ v i) (w : ℝ → ℝ) {h : ℕ} {z : ℝ}
    (hz : z ∈ Set.Ioc (stepPrefixSum u v h + u h) (stepPrefixSum u v (h + 1))) :
    tildeStepLiftingFn u v w z = (h : ℝ) + 1 - w (stepPrefixSum u v (h + 1) - z) := by
  classical
  have hzpos : 0 < z := lt_of_le_of_lt (add_nonneg (stepPrefixSum_nonneg hu hv h) (hu h)) hz.1
  have hex : ∃ k : ℕ, z ∈ Set.Ioc (stepPrefixSum u v k + u k) (stepPrefixSum u v (k + 1)) :=
    ⟨h, hz⟩
  rw [tildeStepLiftingFn_def, ite_eq_right_iff.mpr fun hle ↦ absurd hzpos (not_lt.mpr hle),
    dite_eq_right fun ⟨k, hzk⟩ ↦ Set.disjoint_left.mp (tilde_flat_sloped_disjoint hu hv k h)
      hzk hz,
    dite_eq_left hex]
  have hcho : hex.choose = h := by
    by_contra hne
    exact Set.disjoint_left.mp (tilde_sloped_disjoint hu hv hne) hex.choose_spec hz
  rw [hcho]

private lemma tildeStepLiftingFn_eq_stepLiftingFn {N : ℕ} (hN : 1 ≤ N) {u v : ℕ → ℝ}
    (hu : ∀ i, 0 ≤ u i) (hv : ∀ i, 0 ≤ v i) (w : ℝ → ℝ) {z : ℝ}
    (hz : z ∈ Set.Icc 0 (stepPrefixSum u v (N - 1) + u (N - 1))) :
    tildeStepLiftingFn u v w z = stepLiftingFn N u v w z := by
  rcases eq_or_lt_of_le hz.1 with rfl | hzpos
  · rw [tildeStepLiftingFn_zero, stepLiftingFn_zero]
  rcases exists_step_partition hN (stepPrefixSum_zero u v) ⟨hzpos, hz.2⟩ with
    ⟨h, hh, hzf⟩ | ⟨h, h1, hh, hzs⟩
  · rw [tildeStepLiftingFn_eq_of_mem_flat hu hv w hzf,
      stepLiftingFn_eq_of_mem_flat hu hv w hh hzf]
  · have hzs' : z ∈ Set.Ioc (stepPrefixSum u v (h - 1) + u (h - 1))
        (stepPrefixSum u v ((h - 1) + 1)) := by
      rwa [Nat.sub_add_cancel h1]
    rw [tildeStepLiftingFn_eq_of_mem_sloped hu hv w hzs',
      stepLiftingFn_eq_of_mem_sloped hu hv w h1 hh hzs,
      Nat.cast_sub h1, Nat.cast_one, sub_add_cancel, Nat.sub_add_cancel h1]

/-- Infinite-horizon step-sequence superadditivity on reachable prefix-sum points: for nonnegative
antitone sequences `u, v` with `0 < v 0`, `v 0 ≤ u 0`, and `k ∈ [0, 1 / v 0]`,
`tildeStepLiftingFn` with weight `linearWeight (v 0) k` is superadditive on
`{z | 0 ≤ z ∧ ∃ h, z ≤ stepPrefixSum u v h}`. -/
theorem tildeStepLiftingFn_isSuperadditiveOn_reachable {u v : ℕ → ℝ}
    (hu_nn : ∀ i, 0 ≤ u i) (hv_nn : ∀ i, 0 ≤ v i) (hu_anti : Antitone u) (hv_anti : Antitone v)
    (hv0 : 0 < v 0) {k : ℝ} (hk : k ∈ Set.Icc 0 (1 / v 0)) (hvu : v 0 ≤ u 0) :
    Function.IsSuperadditiveOn (tildeStepLiftingFn u v (linearWeight (v 0) k))
      {z : ℝ | 0 ≤ z ∧ ∃ h, z ≤ stepPrefixSum u v h} := by
  rw [Function.isSuperadditiveOn_iff]
  rintro z₁ ⟨hz₁0, h₁, hz₁h⟩ z₂ ⟨hz₂0, h₂, hz₂h⟩ ⟨_, h₃, hz₃h⟩
  let N : ℕ := max (max h₁ h₂) h₃ + 1
  have hN : 1 ≤ N := Nat.le_add_left 1 _
  have hM := stepPrefixSum_mono fun i ↦ add_nonneg (hu_nn i) (hv_nn i)
  have hmem (z : ℝ) (hz0 : 0 ≤ z) {h : ℕ} (hh : h ≤ N - 1) (hzh : z ≤ stepPrefixSum u v h) :
      z ∈ Set.Icc 0 (stepPrefixSum u v (N - 1) + u (N - 1)) :=
    ⟨hz0, hzh.trans ((hM hh).trans (le_add_of_nonneg_right (hu_nn (N - 1))))⟩
  have h1 : z₁ ∈ Set.Icc 0 (stepPrefixSum u v (N - 1) + u (N - 1)) :=
    hmem z₁ hz₁0 (by omega) hz₁h
  have h2 : z₂ ∈ Set.Icc 0 (stepPrefixSum u v (N - 1) + u (N - 1)) :=
    hmem z₂ hz₂0 (by omega) hz₂h
  have h3 : z₁ + z₂ ∈ Set.Icc 0 (stepPrefixSum u v (N - 1) + u (N - 1)) :=
    hmem (z₁ + z₂) (add_nonneg hz₁0 hz₂0) (by omega) hz₃h
  rw [tildeStepLiftingFn_eq_stepLiftingFn hN hu_nn hv_nn _ h1,
    tildeStepLiftingFn_eq_stepLiftingFn hN hu_nn hv_nn _ h2,
    tildeStepLiftingFn_eq_stepLiftingFn hN hu_nn hv_nn _ h3]
  have hw : linearWeight (v 0) k = fun x ↦ k * x + (1 - k * v 0) / 2 := by
    ext x; exact linearWeight_apply (v 0) k x
  rw [hw]
  exact (Function.isSuperadditiveOn_iff _ _).mp
    (stepLiftingFn_isSuperadditiveOn hN hu_nn hv_nn hu_anti hv_anti hv0 hk (Or.inl hvu))
    h1 h2 h3

/-- Infinite-horizon step-sequence superadditivity on `[0, ∞)`: when `stepPrefixSum u v` diverges
to `∞`, `tildeStepLiftingFn u v (linearWeight (v 0) k)` is superadditive on `[0, ∞)`. -/
theorem tildeStepLiftingFn_isSuperadditiveOn_Ici {u v : ℕ → ℝ}
    (hu_nn : ∀ i, 0 ≤ u i) (hv_nn : ∀ i, 0 ≤ v i) (hu_anti : Antitone u) (hv_anti : Antitone v)
    (hv0 : 0 < v 0) {k : ℝ} (hk : k ∈ Set.Icc 0 (1 / v 0)) (hvu : v 0 ≤ u 0)
    (hdiv : ∀ B : ℝ, ∃ h, B ≤ stepPrefixSum u v h) :
    Function.IsSuperadditiveOn (tildeStepLiftingFn u v (linearWeight (v 0) k)) (Set.Ici 0) :=
  (tildeStepLiftingFn_isSuperadditiveOn_reachable hu_nn hv_nn hu_anti hv_anti hv0 hk hvu).mono
    fun z hz ↦ ⟨hz, hdiv z⟩

/-- Infinite-horizon counterexample without prefix-sum divergence: for `u i = v i = (1 / 2) ^ i`
and `k = 0`, all positivity, monotonicity, `u i + v i > 0`, and `v 0 ≤ u 0` assumptions hold,
yet `stepPrefixSum u v h = 4 - 4 * (1 / 2) ^ h < 4` for every `h`, so `5` lies outside the
piecewise domain `[0, 4)` (`tildeStepLiftingFn ... 5 = 0`) while
`tildeStepLiftingFn ... (5 / 2) = 1`, refuting superadditivity on `Set.Ici 0`. -/
theorem tildeStepLiftingFn_finite_horizon_counterexample :
    let u : ℕ → ℝ := fun i ↦ (1 / 2 : ℝ) ^ i
    let v : ℕ → ℝ := fun i ↦ (1 / 2 : ℝ) ^ i
    let g := tildeStepLiftingFn u v (linearWeight (v 0) 0)
    (∀ i, 0 < u i ∧ 0 < v i ∧ 0 < u i + v i) ∧
      Antitone u ∧ Antitone v ∧ v 0 ≤ u 0 ∧
      (0 : ℝ) ∈ Set.Icc 0 (1 / v 0) ∧
      (∀ h, stepPrefixSum u v h < 4) ∧
      (∀ h, (5 : ℝ) ∉ Set.Ioc (stepPrefixSum u v h) (stepPrefixSum u v h + u h)) ∧
      (∀ h, (5 : ℝ) ∉ Set.Ioc (stepPrefixSum u v h + u h) (stepPrefixSum u v (h + 1))) ∧
      g (5 / 2) = 1 ∧ g 5 = 0 ∧ ¬ Function.IsSuperadditiveOn g (Set.Ici 0) := by
  intro u v g
  have hu_pos : ∀ i, 0 < u i := fun i ↦ by dsimp [u]; positivity
  have hv_pos : ∀ i, 0 < v i := hu_pos
  have hu_nn : ∀ i, 0 ≤ u i := fun i ↦ (hu_pos i).le
  have hv_nn : ∀ i, 0 ≤ v i := hu_nn
  have hanti : Antitone u := fun i j hij ↦ by
    induction hij with
    | refl => exact le_rfl
    | @step k _ ih => dsimp [u] at ih ⊢; rw [pow_succ]; linarith [hu_pos k]
  have hM_eq : ∀ h, stepPrefixSum u v h = 4 - 4 * (1 / 2 : ℝ) ^ h := by
    intro h
    induction h with
    | zero => simp [stepPrefixSum_zero]
    | succ h ih =>
      rw [stepPrefixSum_succ, ih]
      dsimp [u, v]
      rw [pow_succ']
      ring
  have hM_lt : ∀ h, stepPrefixSum u v h < 4 := fun h ↦ by
    rw [hM_eq h]
    linarith [show (0 : ℝ) < 4 * (1 / 2 : ℝ) ^ h by positivity]
  have hu_half : ∀ h, stepPrefixSum u v h + u h ≤ stepPrefixSum u v (h + 1) := fun h ↦ by
    rw [stepPrefixSum_succ]; linarith [hv_nn h]
  have h5_flat : ∀ h, (5 : ℝ) ∉ Set.Ioc (stepPrefixSum u v h) (stepPrefixSum u v h + u h) :=
    fun h hmem ↦ by linarith [hmem.2, hu_half h, hM_lt (h + 1)]
  have h5_sloped : ∀ h,
      (5 : ℝ) ∉ Set.Ioc (stepPrefixSum u v h + u h) (stepPrefixSum u v (h + 1)) :=
    fun h hmem ↦ by linarith [hmem.2, hM_lt (h + 1)]
  have hM1 : stepPrefixSum u v 1 = 2 := by rw [hM_eq 1]; norm_num
  have hu1 : u 1 = 1 / 2 := by dsimp [u]; norm_num
  have hg_mid : g (5 / 2) = 1 := by
    have h1 := tildeStepLiftingFn_eq_of_mem_flat hu_nn hv_nn (linearWeight (v 0) 0) (h := 1)
      (z := (5 / 2 : ℝ)) (by rw [hM1, hu1]; constructor <;> norm_num)
    simpa [g] using h1
  have hg5 : g 5 = 0 := by
    classical
    dsimp [g]
    rw [tildeStepLiftingFn_def,
      ite_eq_right_iff.mpr (fun h ↦ absurd (by norm_num : (0 : ℝ) < 5) (not_lt.mpr h)),
      dite_eq_right (fun ⟨h, hmem⟩ ↦ h5_flat h hmem),
      dite_eq_right (fun ⟨h, hmem⟩ ↦ h5_sloped h hmem)]
  have hnot_sup : ¬ Function.IsSuperadditiveOn g (Set.Ici 0) := by
    intro hsup
    have h := (Function.isSuperadditiveOn_iff g (Set.Ici 0)).mp hsup
      (by norm_num : (5 / 2 : ℝ) ∈ Set.Ici 0)
      (by norm_num : (5 / 2 : ℝ) ∈ Set.Ici 0)
      (by norm_num : (5 / 2 : ℝ) + 5 / 2 ∈ Set.Ici 0)
    rw [show (5 / 2 : ℝ) + 5 / 2 = 5 by norm_num, hg_mid, hg5] at h
    norm_num at h
  exact ⟨fun i ↦ ⟨hu_pos i, hv_pos i, add_pos (hu_pos i) (hv_pos i)⟩, hanti, hanti, le_rfl,
    ⟨le_rfl, by dsimp [v]; norm_num⟩, hM_lt, h5_flat, h5_sloped, hg_mid, hg5, hnot_sup⟩

end AppendixB

section TheoremSuperadditive

private lemma mul_guRho_le_one {ι : Type*} {a : ι → ℕ} {b : ℕ} {C : Finset ι} {k : ℝ}
    (hk : k ∈ Set.Icc 0 (1 / guRho a b C 1)) : k * guRho a b C 1 ≤ 1 := by
  rcases eq_or_lt_of_le (guRho_nonneg a b C 1) with hr0 | hrp
  · rw [← hr0, mul_zero]; norm_num
  · exact (le_div_iff₀ hrp).mp hk.2

private lemma guRho_eq_of_pos {ι : Type*} {a : ι → ℕ} {b : ℕ} {C : Finset ι} {h : ℕ}
    (hr : 0 < guRho a b C h) :
    guRho a b C h =
      (sortedWeights a C h : ℝ) - ((sortedWeights a C 0 : ℝ) - coverExcess a b C) := by
  rw [guRho_def] at hr ⊢
  exact max_eq_right (not_lt.mp fun hlt ↦ by simp [hlt.le] at hr)

private lemma nat_le_linearLiftingFn_of_gt {ι : Type*} [DecidableEq ι] {a : ι → ℕ} {b : ℕ}
    {C : Finset ι} (hC : IsMinimalCover a b C) {k : ℝ} (hk : k ∈ Set.Icc 0 (1 / guRho a b C 1))
    {r : ℕ} {z : ℝ}
    (hzl : (prefixSum a C r : ℝ) - coverExcess a b C + guRho a b C r < z)
    (hzr : z ≤ (b : ℝ)) : (r : ℝ) ≤ linearLiftingFn a b C k z := by
  have hm_nn : 0 ≤ (prefixSum a C r : ℝ) - coverExcess a b C + guRho a b C r := by
    let u : ℕ → ℝ := fun i ↦ (sortedWeights a C i : ℝ) - guRho a b C i
    let v : ℕ → ℝ := fun i ↦ guRho a b C (i + 1)
    have hM : ∀ h, stepPrefixSum u v h =
        (prefixSum a C h : ℝ) - coverExcess a b C + guRho a b C h := by
      intro h; induction h with
      | zero => simp [prefixSum_zero, guRho_zero hC.isCover]
      | succ h ih =>
        rw [stepPrefixSum_succ, ih, prefixSum_succ, Nat.cast_add]; dsimp [u, v]; ring
    rw [← hM r]
    exact stepPrefixSum_nonneg (fun i ↦ sub_nonneg.mpr (guRho_le_sortedWeights hC i))
      (fun i ↦ guRho_nonneg a b C (i + 1)) r
  have hzp : 0 < z := lt_of_le_of_lt hm_nn hzl
  rcases exists_mem_flatInterval_or_slopedInterval_of_mem_Ioc hC ⟨hzp, hzr⟩ with
    ⟨s, hs, hzf⟩ | ⟨s, hs1, hs, hzs⟩
  · rw [linearLiftingFn_eq_of_mem_flatInterval hC k hs hzf]
    have hrs : r ≤ s := by
      by_contra hlt; push Not at hlt
      have hm := Nat.cast_le (α := ℝ).mpr (prefixSum_mono a C hlt)
      linarith [(mem_flatInterval_iff.mp hzf).2, guRho_nonneg a b C r]
    exact Nat.cast_le.mpr hrs
  · rw [linearLiftingFn_eq_of_mem_slopedInterval hC k hs1 hs hzs]
    have hlt : r < s := by
      by_contra hle; push Not at hle
      rcases eq_or_lt_of_le hle with rfl | hsr
      · linarith [(mem_slopedInterval_iff.mp hzs).2]
      · have hm := Nat.cast_le (α := ℝ).mpr (prefixSum_mono a C hsr)
        have hsub := slopedInterval_subset_Ioc_balas hC s hzs
        linarith [hsub.2, guRho_nonneg a b C r]
    have harg : (prefixSum a C s : ℝ) - coverExcess a b C + guRho a b C s - z ∈
        Set.Ico 0 (guRho a b C 1) :=
      ⟨by linarith [(mem_slopedInterval_iff.mp hzs).2],
        by linarith [(mem_slopedInterval_iff.mp hzs).1, guRho_antitone a b C hs1]⟩
    have hw1 : linearWeight (guRho a b C 1) k
        ((prefixSum a C s : ℝ) - coverExcess a b C + guRho a b C s - z) ≤ 1 := by
      rw [linearWeight_def]
      rcases eq_or_lt_of_le (guRho_nonneg a b C 1) with hr0 | hrp
      · have := harg.1; have := harg.2; linarith
      · have hkρ : k * guRho a b C 1 ≤ 1 := (le_div_iff₀ hrp).mp hk.2
        nlinarith [hk.1, harg.2]
    have hrs : (r : ℝ) + 1 ≤ (s : ℝ) := by exact_mod_cast hlt
    linarith

private lemma coverStep_u_nonneg {ι : Type*} [DecidableEq ι] {a : ι → ℕ} {b : ℕ}
    {C : Finset ι} (hC : IsMinimalCover a b C) (i : ℕ) :
    0 ≤ (sortedWeights a C i : ℝ) - guRho a b C i :=
  sub_nonneg.mpr (guRho_le_sortedWeights hC i)

private lemma coverStep_v_nonneg {ι : Type*} {a : ι → ℕ} {b : ℕ} {C : Finset ι} (i : ℕ) :
    0 ≤ guRho a b C (i + 1) :=
  guRho_nonneg a b C (i + 1)

private lemma coverStep_u_antitone {ι : Type*} {a : ι → ℕ} {b : ℕ} {C : Finset ι} :
    Antitone (fun i ↦ (sortedWeights a C i : ℝ) - guRho a b C i) := by
  intro i j hi
  have eqm (m : ℕ) : (sortedWeights a C m : ℝ) - guRho a b C m =
      min (sortedWeights a C m : ℝ) ((sortedWeights a C 0 : ℝ) - coverExcess a b C) := by
    rw [guRho_def]; simp only [max_def, min_def]; split_ifs <;> linarith
  dsimp only; rw [eqm, eqm]
  exact min_le_min (Nat.cast_le.mpr (sortedWeights_antitone a C hi)) le_rfl

private lemma coverStep_v_antitone {ι : Type*} {a : ι → ℕ} {b : ℕ} {C : Finset ι} :
    Antitone (fun i ↦ guRho a b C (i + 1)) :=
  fun _ _ hi ↦ guRho_antitone a b C (Nat.add_le_add_right hi 1)

/-- **Superadditivity of `linearLiftingFn a b C k`**: for `k ∈ [0, 1 / ρ₁]` and `μ₁ - λ ≥ ρ₁`,
`linearLiftingFn a b C k` is superadditive on `[0, b]`. -/
theorem linearLiftingFn_isSuperadditiveOn {ι : Type*} [DecidableEq ι] {a : ι → ℕ} {b : ℕ}
    {C : Finset ι} (hC : IsMinimalCover a b C) {k : ℝ}
    (hk : k ∈ Set.Icc 0 (1 / guRho a b C 1))
    (hμρ : guRho a b C 1 ≤ (prefixSum a C 1 : ℝ) - coverExcess a b C) :
    Function.IsSuperadditiveOn (linearLiftingFn a b C k) (Set.Icc 0 (b : ℝ)) := by
  let u : ℕ → ℝ := fun i ↦ (sortedWeights a C i : ℝ) - guRho a b C i
  let v : ℕ → ℝ := fun i ↦ guRho a b C (i + 1)
  obtain ⟨htop, heq⟩ := gnsLiftingFn_eq_stepLiftingFn hC (linearWeight (guRho a b C 1) k)
  rw [Function.isSuperadditiveOn_iff]
  intro x hx y hy hxy
  simp only [linearLiftingFn_def]
  rw [heq x hx, heq y hy, heq (x + y) hxy]
  refine (Function.isSuperadditiveOn_iff _ _).mp ?_ (htop ▸ hx) (htop ▸ hy) (htop ▸ hxy)
  rcases eq_or_lt_of_le (guRho_nonneg a b C 1) with hr0 | hrpos
  · exact stepLiftingFn_isSuperadditiveOn_of_v_zero hC.nonempty.card_pos
      (coverStep_u_nonneg hC) coverStep_v_nonneg coverStep_u_antitone coverStep_v_antitone
      hr0.symm _
  · have hv0 : 0 < v 0 := hrpos
    have hvu : v 0 ≤ u 0 := by
      dsimp [u, v]
      simpa [prefixSum_succ, prefixSum_zero, guRho_zero hC.isCover] using hμρ
    have hw : linearWeight (guRho a b C 1) k = fun z ↦ k * z + (1 - k * v 0) / 2 := by
      ext z; exact linearWeight_apply (guRho a b C 1) k z
    rw [hw]
    exact stepLiftingFn_isSuperadditiveOn hC.nonempty.card_pos (coverStep_u_nonneg hC)
      coverStep_v_nonneg coverStep_u_antitone coverStep_v_antitone hv0 hk (Or.inl hvu)

/-- Validity of the lifted cover cut using `linearLiftingFn a b C k` on `knapsackPolytope a b`
when `k ∈ [0, 1 / ρ₁]` and `μ₁ - λ ≥ ρ₁`. -/
theorem linearLiftingFn_valid_knapsackPolytope {ι : Type*} [Fintype ι] [DecidableEq ι]
    {a : ι → ℕ} {b : ℕ} {C : Finset ι} (hC : IsMinimalCover a b C) {k : ℝ}
    (hk : k ∈ Set.Icc 0 (1 / guRho a b C 1))
    (hμρ : guRho a b C 1 ≤ (prefixSum a C 1 : ℝ) - coverExcess a b C)
    {x : ι → ℝ} (hx : x ∈ knapsackPolytope a b) :
    ∑ j ∈ C, x j + ∑ j ∈ Finset.univ \ C, linearLiftingFn a b C k (a j : ℝ) * x j ≤
      (C.card : ℝ) - 1 :=
  wolsey_superadditive_lifting_valid hC.isCover (linearLiftingFn_isSuperadditiveOn hC hk hμρ)
    (fun _ hz ↦ linearLiftingFn_le_liftingFn hC hk.1 (mul_guRho_le_one hk) hz.1) hx

/-- **Piecewise-constant (PC) lifting superadditivity**: when `μ₁ - λ ≥ ρ₁`, `pcLiftingFn a b C`
is superadditive on `[0, b]`. -/
theorem pcLiftingFn_isSuperadditiveOn {ι : Type*} [DecidableEq ι] {a : ι → ℕ} {b : ℕ}
    {C : Finset ι} (hC : IsMinimalCover a b C)
    (hμρ : guRho a b C 1 ≤ (prefixSum a C 1 : ℝ) - coverExcess a b C) :
    Function.IsSuperadditiveOn (pcLiftingFn a b C) (Set.Icc 0 (b : ℝ)) := by
  have h0 : (0 : ℝ) ∈ Set.Icc 0 (1 / guRho a b C 1) :=
    ⟨le_rfl, div_nonneg zero_le_one (guRho_nonneg a b C 1)⟩
  rw [show pcLiftingFn a b C = linearLiftingFn a b C 0 by ext z; exact pcLiftingFn_def a b C z]
  exact linearLiftingFn_isSuperadditiveOn hC h0 hμρ

/-- Validity of the PC lifted cover cut on `knapsackPolytope a b` when `μ₁ - λ ≥ ρ₁`. -/
theorem pcLiftingFn_valid_knapsackPolytope {ι : Type*} [Fintype ι] [DecidableEq ι]
    {a : ι → ℕ} {b : ℕ} {C : Finset ι} (hC : IsMinimalCover a b C)
    (hμρ : guRho a b C 1 ≤ (prefixSum a C 1 : ℝ) - coverExcess a b C)
    {x : ι → ℝ} (hx : x ∈ knapsackPolytope a b) :
    ∑ j ∈ C, x j + ∑ j ∈ Finset.univ \ C, pcLiftingFn a b C (a j : ℝ) * x j ≤
      (C.card : ℝ) - 1 := by
  have h0 : (0 : ℝ) ∈ Set.Icc 0 (1 / guRho a b C 1) :=
    ⟨le_rfl, div_nonneg zero_le_one (guRho_nonneg a b C 1)⟩
  simpa only [pcLiftingFn_def] using linearLiftingFn_valid_knapsackPolytope hC h0 hμρ hx

/-- **Partial undominatedness of `linearLiftingFn`**: for `k ∈ [0, 1 / ρ₁]` and `μ₁ - λ ≥ ρ₁`,
`linearLiftingFn a b C k` is undominated on `[0, b] \ slopedRightEndpoints a b C`. -/
theorem linearLiftingFn_undominatedOn_compl {ι : Type*} [DecidableEq ι] {a : ι → ℕ} {b : ℕ}
    {C : Finset ι} (hC : IsMinimalCover a b C) {k : ℝ}
    (hk : k ∈ Set.Icc 0 (1 / guRho a b C 1))
    (hμρ : guRho a b C 1 ≤ (prefixSum a C 1 : ℝ) - coverExcess a b C) :
    IsUndominatedLiftingFnOn a b C (linearLiftingFn a b C k)
      (Set.Icc 0 (b : ℝ) \ slopedRightEndpoints a b C) := by
  let g := linearLiftingFn a b C k
  refine isUndominatedLiftingFnOn_iff.mpr ⟨linearLiftingFn_isSuperadditiveOn hC hk hμρ,
    fun z hz ↦ linearLiftingFn_le_liftingFn hC hk.1 (mul_guRho_le_one hk) hz.1,
    fun g' hg'_sup hg'_le hg_le z ⟨hz, hz_not⟩ ↦ ?_⟩
  rcases eq_or_lt_of_le hz.1 with rfl | hzpos
  · have h0 := (Function.isSuperadditiveOn_iff g' _).mp hg'_sup hz hz (by simp)
    rw [add_zero] at h0
    linarith [hg_le 0 hz, linearLiftingFn_zero a b C k]
  rcases exists_mem_flatInterval_or_slopedInterval_of_mem_Ioc hC ⟨hzpos, hz.2⟩ with
    ⟨h, hh, hzf⟩ | ⟨h, h1, hh, hzs⟩
  · have hb := flatInterval_subset_Ioc_balas a b C h hzf
    linarith [(hg'_le z hz).trans_eq (balas_liftingFn_eq_of_mem_Ioc hh hb.1 hb.2),
      linearLiftingFn_eq_of_mem_flatInterval hC k hh hzf, hg_le z hz]
  · have hzm := mem_slopedInterval_iff.mp hzs
    have hrp : 0 < guRho a b C h := slopedInterval_nonempty_iff.mp ⟨z, hzs⟩
    have hz_lt : z < (prefixSum a C h : ℝ) - coverExcess a b C + guRho a b C h :=
      lt_of_le_of_ne hzm.2 fun heq ↦
        hz_not (mem_slopedRightEndpoints_iff.mpr ⟨h, h1, hh, hrp, heq⟩)
    let z' := (prefixSum a C 1 : ℝ) - coverExcess a b C +
      ((prefixSum a C h : ℝ) - coverExcess a b C + guRho a b C h - z)
    have hz's : z' ∈ slopedInterval a b C 1 := mem_slopedInterval_iff.mpr
      ⟨by dsimp [z']; linarith, by dsimp [z']; linarith [hzm.1, guRho_antitone a b C h1]⟩
    have hz'_Ioc := slopedInterval_subset_Ioc hC le_rfl (lt_of_le_of_lt h1 hh) hz's
    have hz_sum : z + z' = (prefixSum a C (h + 1) : ℝ) - coverExcess a b C := by
      dsimp [z']
      rw [prefixSum_succ a C h, Nat.cast_add,
        show prefixSum a C 1 = sortedWeights a C 0 by simp [prefixSum_succ],
        guRho_eq_of_pos hrp]
      ring
    have hsm : z + z' ∈ Set.Icc 0 (b : ℝ) := ⟨add_nonneg hz.1 hz'_Ioc.1.le, by
      rw [hz_sum, coverExcess_def]
      linarith [Nat.cast_le (α := ℝ).mpr (prefixSum_mono a C hh)]⟩
    have hg_sum : g z + g z' = (h : ℝ) := by
      dsimp [g]
      rw [linearLiftingFn_eq_of_mem_slopedInterval hC k h1 hh hzs,
        linearLiftingFn_eq_of_mem_slopedInterval hC k le_rfl (lt_of_le_of_lt h1 hh) hz's]
      have harg : (prefixSum a C 1 : ℝ) - coverExcess a b C + guRho a b C 1 - z' =
          guRho a b C 1 -
            ((prefixSum a C h : ℝ) - coverExcess a b C + guRho a b C h - z) := by
        dsimp [z']; ring
      rw [harg, sub_add_sub_comm,
        linearWeight_symm (guRho a b C 1) k
          ((prefixSum a C h : ℝ) - coverExcess a b C + guRho a b C h - z)]
      ring
    linarith [(Function.isSuperadditiveOn_iff g' _).mp hg'_sup hz ⟨hz'_Ioc.1.le, hz'_Ioc.2⟩ hsm,
      (hg'_le (z + z') hsm).trans_eq (balas_liftingFn_eq_of_mem_Ioc hh
        (lt_add_of_lt_of_pos hzm.1 hz'_Ioc.1) hz_sum.le),
      hg_le z hz, hg_le z' ⟨hz'_Ioc.1.le, hz'_Ioc.2⟩]

/-- **Superadditivity of the right-endpoint closure**: for `k ∈ [0, 1 / ρ₁]` and
`μ₁ - λ ≥ ρ₁`, `closedLinearLiftingFn a b C k` is superadditive on `[0, b]`. -/
theorem closedLinearLiftingFn_isSuperadditiveOn {ι : Type*} [DecidableEq ι] {a : ι → ℕ} {b : ℕ}
    {C : Finset ι} (hC : IsMinimalCover a b C) {k : ℝ}
    (hk : k ∈ Set.Icc 0 (1 / guRho a b C 1))
    (hμρ : guRho a b C 1 ≤ (prefixSum a C 1 : ℝ) - coverExcess a b C) :
    Function.IsSuperadditiveOn (closedLinearLiftingFn a b C k) (Set.Icc 0 (b : ℝ)) := by
  let g := linearLiftingFn a b C k
  let gbar := closedLinearLiftingFn a b C k
  let w := linearWeight (guRho a b C 1) k
  let u : ℕ → ℝ := fun i ↦ (sortedWeights a C i : ℝ) - guRho a b C i
  let v : ℕ → ℝ := fun i ↦ guRho a b C (i + 1)
  let M : ℕ → ℝ := stepPrefixSum u v
  have hu_nn := coverStep_u_nonneg hC
  have hv_nn := coverStep_v_nonneg (a := a) (b := b) (C := C)
  have hu_anti : Antitone u := coverStep_u_antitone
  have hv_anti : Antitone v := coverStep_v_antitone
  have hM_eq (h : ℕ) : M h = (prefixSum a C h : ℝ) - coverExcess a b C + guRho a b C h := by
    induction h with
    | zero => simp [M, prefixSum_zero, guRho_zero hC.isCover]
    | succ h ih =>
      dsimp [M] at ih ⊢
      rw [stepPrefixSum_succ, ih, prefixSum_succ, Nat.cast_add]; dsimp [u, v]; ring
  have hMu_eq (h : ℕ) : M h + u h = (prefixSum a C (h + 1) : ℝ) - coverExcess a b C := by
    rw [hM_eq h, prefixSum_succ, Nat.cast_add]; dsimp [u]; ring
  have hM_add (p q : ℕ) : M (p + q) ≤ M p + M q := by
    dsimp [M]; rw [stepPrefixSum_def, Finset.sum_range_add, stepPrefixSum_def, stepPrefixSum_def]
    exact add_le_add_right (Finset.sum_le_sum fun i _ ↦
      add_le_add (hu_anti (Nat.le_add_left i p)) (hv_anti (Nat.le_add_left i p))) _
  have hle (z : ℝ) : g z ≤ gbar z :=
    linearLiftingFn_le_closedLinearLiftingFn hC hk.1 (mul_guRho_le_one hk) z
  have hsup_g := linearLiftingFn_isSuperadditiveOn hC hk hμρ
  have hstep : ∀ {z₁ z₂ : ℝ}, z₁ ∈ slopedRightEndpoints a b C → z₂ ∈ Set.Icc 0 (b : ℝ) →
      z₁ + z₂ ∈ Set.Icc 0 (b : ℝ) → gbar z₁ + gbar z₂ ≤ gbar (z₁ + z₂) := by
    intro z₁ z₂ hz₁ hz₂ hsum
    obtain ⟨h₁, h₁1, h₁lt, hr₁, rfl⟩ := mem_slopedRightEndpoints_iff.mp hz₁
    have hsum_b : M h₁ + z₂ ≤ (b : ℝ) := by rw [hM_eq h₁]; exact hsum.2
    have hg1 : gbar ((prefixSum a C h₁ : ℝ) - coverExcess a b C + guRho a b C h₁) = (h₁ : ℝ) :=
      closedLinearLiftingFn_eq_of_right_endpoint hC k h₁1 h₁lt hr₁
    rw [hg1, ← hM_eq h₁]
    rcases eq_or_lt_of_le hz₂.1 with rfl | hz₂p
    · dsimp [gbar]
      rw [closedLinearLiftingFn_zero, add_zero, add_zero, hM_eq h₁,
        closedLinearLiftingFn_eq_of_right_endpoint hC k h₁1 h₁lt hr₁]
    rcases exists_mem_flatInterval_or_slopedInterval_of_mem_Ioc hC ⟨hz₂p, hz₂.2⟩ with
      ⟨h₂, h₂lt, hz₂f⟩ | ⟨h₂, h₂1, h₂lt, hz₂s⟩
    · have hg2 : gbar z₂ = (h₂ : ℝ) := closedLinearLiftingFn_eq_of_mem_flatInterval hC k h₂lt hz₂f
      have hgt : (prefixSum a C (h₁ + h₂) : ℝ) - coverExcess a b C + guRho a b C (h₁ + h₂) <
          M h₁ + z₂ := by
        rw [← hM_eq (h₁ + h₂)]
        have hzm := mem_flatInterval_iff.mp hz₂f
        rw [← hM_eq h₂] at hzm
        linarith [hM_add h₁ h₂, hzm.1]
      rw [hg2, ← Nat.cast_add (R := ℝ) h₁ h₂]
      exact (nat_le_linearLiftingFn_of_gt hC hk hgt hsum_b).trans (hle (M h₁ + z₂))
    · have hr₂ : 0 < guRho a b C h₂ := slopedInterval_nonempty_iff.mp ⟨z₂, hz₂s⟩
      have hz₂m := mem_slopedInterval_iff.mp hz₂s
      rw [← hM_eq h₂] at hz₂m
      rcases eq_or_lt_of_le hz₂m.2 with hzr | hz₂lt
      · rw [hzr, hM_eq h₂]
        rw [show gbar ((prefixSum a C h₂ : ℝ) - coverExcess a b C + guRho a b C h₂) = (h₂ : ℝ)
          from closedLinearLiftingFn_eq_of_right_endpoint hC k h₂1 h₂lt hr₂, ← hM_eq h₂]
        rcases lt_or_eq_of_le (hM_add h₁ h₂) with hlt | heq
        · have hgt : (prefixSum a C (h₁ + h₂) : ℝ) - coverExcess a b C + guRho a b C (h₁ + h₂) <
              M h₁ + M h₂ := by rwa [← hM_eq (h₁ + h₂)]
          have hsum_b' : M h₁ + M h₂ ≤ (b : ℝ) := by rw [← hzr]; exact hsum_b
          rw [← Nat.cast_add (R := ℝ) h₁ h₂]
          exact (nat_le_linearLiftingFn_of_gt hC hk hgt hsum_b').trans (hle _)
        · have hsum_eq : ∑ j ∈ Finset.range h₂, (u j + v j) =
              ∑ j ∈ Finset.range h₂, (u (h₁ + j) + v (h₁ + j)) := by
            have h12 : M (h₁ + h₂) =
                M h₁ + ∑ j ∈ Finset.range h₂, (u (h₁ + j) + v (h₁ + j)) := by
              dsimp [M]; rw [stepPrefixSum_def, Finset.sum_range_add, stepPrefixSum_def]
            change M (h₁ + h₂) = M h₁ + M h₂ at heq
            rw [h12] at heq
            dsimp [M] at heq; rw [stepPrefixSum_def, stepPrefixSum_def] at heq; linarith
          have hterm_le (j : ℕ) : u (h₁ + j) + v (h₁ + j) ≤ u j + v j :=
            add_le_add (hu_anti (Nat.le_add_left j h₁)) (hv_anti (Nat.le_add_left j h₁))
          have hmem_last : h₂ - 1 ∈ Finset.range h₂ := Finset.mem_range.mpr (by omega)
          have hlast_eq : u (h₁ + (h₂ - 1)) + v (h₁ + (h₂ - 1)) = u (h₂ - 1) + v (h₂ - 1) := by
            have hsplit1 := Finset.add_sum_erase (Finset.range h₂) (fun j ↦ u j + v j) hmem_last
            have hsplit2 := Finset.add_sum_erase (Finset.range h₂)
              (fun j ↦ u (h₁ + j) + v (h₁ + j)) hmem_last
            have hrest : ∑ j ∈ (Finset.range h₂).erase (h₂ - 1), (u (h₁ + j) + v (h₁ + j)) ≤
                ∑ j ∈ (Finset.range h₂).erase (h₂ - 1), (u j + v j) :=
              Finset.sum_le_sum fun j _ ↦ hterm_le j
            have hle_last := hterm_le (h₂ - 1)
            linarith
          have hv_eq : v (h₁ + (h₂ - 1)) = v (h₂ - 1) := by
            have hu1 : u (h₁ + (h₂ - 1)) ≤ u (h₂ - 1) := hu_anti (Nat.le_add_left _ h₁)
            have hv1 : v (h₁ + (h₂ - 1)) ≤ v (h₂ - 1) := hv_anti (Nat.le_add_left _ h₁)
            linarith
          have hr12 : 0 < guRho a b C (h₁ + h₂) := by
            have hidx : h₁ + (h₂ - 1) + 1 = h₁ + h₂ := by omega
            change guRho a b C (h₁ + (h₂ - 1) + 1) = guRho a b C (h₂ - 1 + 1) at hv_eq
            rw [hidx, Nat.sub_add_cancel h₂1] at hv_eq
            linarith
          have h12_lt : h₁ + h₂ < C.card := by
            by_contra hge; push Not at hge
            have h0 := guRho_eq_zero_of_le hC hge
            linarith
          dsimp [gbar]
          rw [← heq, hM_eq (h₁ + h₂),
            closedLinearLiftingFn_eq_of_right_endpoint hC k (by omega) h12_lt hr12, Nat.cast_add]
      · have hzb : z₂ < (prefixSum a C h₂ : ℝ) - coverExcess a b C + guRho a b C h₂ := by
          rwa [← hM_eq h₂]
        rw [show gbar z₂ = g z₂ from
          closedLinearLiftingFn_eq_of_mem_sloped_lt hC k h₂1 h₂lt hz₂s hzb]
        rw [show g z₂ = (h₂ : ℝ) - w ((prefixSum a C h₂ : ℝ) - coverExcess a b C +
            guRho a b C h₂ - z₂) from
          linearLiftingFn_eq_of_mem_slopedInterval hC k h₂1 h₂lt hz₂s, ← hM_eq h₂]
        have harg2 : M h₂ - z₂ ∈ Set.Ico 0 (guRho a b C 1) :=
          ⟨sub_nonneg.mpr hz₂m.2, by
            rw [hM_eq h₂]
            linarith [hz₂m.1, guRho_antitone a b C h₂1]⟩
        have hw0 : 0 ≤ w (M h₂ - z₂) := by
          dsimp [w]; rw [linearWeight_def]; nlinarith [hk.1, mul_guRho_le_one hk, harg2.1]
        rcases lt_or_ge (M (h₁ + h₂)) (M h₁ + z₂) with hlt | hle_sum
        · have hgt : (prefixSum a C (h₁ + h₂) : ℝ) - coverExcess a b C + guRho a b C (h₁ + h₂) <
              M h₁ + z₂ := by rwa [← hM_eq (h₁ + h₂)]
          have hnat := nat_le_linearLiftingFn_of_gt hC hk hgt hsum_b
          rw [Nat.cast_add] at hnat
          linarith [hle (M h₁ + z₂)]
        · have hlow_u : M (h₁ + h₂ - 1) + u (h₁ + h₂ - 1) < M h₁ + z₂ := by
            have h12 : M (h₁ + h₂ - 1) ≤ M h₁ + M (h₂ - 1) :=
              (show h₁ + h₂ - 1 = h₁ + (h₂ - 1) by omega) ▸ hM_add h₁ (h₂ - 1)
            have hu_le : u (h₁ + h₂ - 1) ≤ u (h₂ - 1) := hu_anti (by omega)
            have hmu_eq' : M (h₂ - 1) + u (h₂ - 1) =
                (prefixSum a C h₂ : ℝ) - coverExcess a b C := by
              have := hMu_eq (h₂ - 1)
              rwa [Nat.sub_add_cancel h₂1] at this
            linarith [hz₂m.1]
          have h12_lt : h₁ + h₂ < C.card := by
            by_contra hge; push Not at hge
            have hcard_pos := hC.nonempty.card_pos
            have htop_b : M (C.card - 1) + u (C.card - 1) = (b : ℝ) := by
              rw [hMu_eq (C.card - 1), show C.card - 1 + 1 = C.card by omega, coverExcess_def]
              ring
            have hmono_mu : M (C.card - 1) + u (C.card - 1) ≤
                M (h₁ + h₂ - 1) + u (h₁ + h₂ - 1) := by
              rw [hMu_eq (C.card - 1), hMu_eq (h₁ + h₂ - 1)]
              have hm := Nat.cast_le (α := ℝ).mpr
                (prefixSum_mono a C (show C.card - 1 + 1 ≤ h₁ + h₂ - 1 + 1 by omega))
              linarith
            linarith
          have hzsum_s : M h₁ + z₂ ∈ slopedInterval a b C (h₁ + h₂) := by
            rw [mem_slopedInterval_iff, ← hM_eq (h₁ + h₂)]
            have hmu_s : M (h₁ + h₂ - 1) + u (h₁ + h₂ - 1) =
                (prefixSum a C (h₁ + h₂) : ℝ) - coverExcess a b C := by
              have := hMu_eq (h₁ + h₂ - 1)
              rwa [show h₁ + h₂ - 1 + 1 = h₁ + h₂ by omega] at this
            exact ⟨by linarith, hle_sum⟩
          have hgsum_eq : g (M h₁ + z₂) =
              ((h₁ + h₂ : ℕ) : ℝ) - w (M (h₁ + h₂) - (M h₁ + z₂)) := by
            dsimp [g, w]
            rw [linearLiftingFn_eq_of_mem_slopedInterval hC k (by omega) h12_lt hzsum_s,
              hM_eq (h₁ + h₂)]
          have hw_mono : w (M (h₁ + h₂) - (M h₁ + z₂)) ≤ w (M h₂ - z₂) :=
            linearWeight_mono hk.1 (by linarith [hM_add h₁ h₂])
          have hle_sum' := hle (M h₁ + z₂)
          rw [hgsum_eq, Nat.cast_add] at hle_sum'
          linarith
  rw [Function.isSuperadditiveOn_iff]
  intro z₁ hz₁ z₂ hz₂ hsum
  by_cases h1 : z₁ ∈ slopedRightEndpoints a b C
  · exact hstep h1 hz₂ hsum
  by_cases h2 : z₂ ∈ slopedRightEndpoints a b C
  · rw [add_comm (gbar z₁) (gbar z₂), add_comm z₁ z₂]
    exact hstep h2 hz₁ (by rwa [add_comm])
  rw [closedLinearLiftingFn_eq_linearLiftingFn_of_notMem hC k h1,
    closedLinearLiftingFn_eq_linearLiftingFn_of_notMem hC k h2]
  exact ((Function.isSuperadditiveOn_iff g _).mp hsup_g hz₁ hz₂ hsum).trans (hle (z₁ + z₂))

/-- **Full undominatedness of `closedLinearLiftingFn`**: for `k ∈ [0, 1 / ρ₁]` and
`μ₁ - λ ≥ ρ₁`, `closedLinearLiftingFn a b C k` is undominated on all of `[0, b]`. -/
theorem closedLinearLiftingFn_isUndominatedLiftingFn {ι : Type*} [DecidableEq ι] {a : ι → ℕ}
    {b : ℕ} {C : Finset ι} (hC : IsMinimalCover a b C) {k : ℝ}
    (hk : k ∈ Set.Icc 0 (1 / guRho a b C 1))
    (hμρ : guRho a b C 1 ≤ (prefixSum a C 1 : ℝ) - coverExcess a b C) :
    IsUndominatedLiftingFn a b C (closedLinearLiftingFn a b C k) := by
  let g := linearLiftingFn a b C k
  let gbar := closedLinearLiftingFn a b C k
  refine isUndominatedLiftingFn_iff.mpr ⟨closedLinearLiftingFn_isSuperadditiveOn hC hk hμρ,
    fun z hz ↦ closedLinearLiftingFn_le_liftingFn hC hk.1 (mul_guRho_le_one hk) hz.1,
    fun g' hg'_sup hg'_le hgbar_le z hz ↦ ?_⟩
  by_cases hmem : z ∈ slopedRightEndpoints a b C
  · obtain ⟨h, h1, hlt, hr, rfl⟩ := mem_slopedRightEndpoints_iff.mp hmem
    have hg_eq : gbar ((prefixSum a C h : ℝ) - coverExcess a b C + guRho a b C h) = (h : ℝ) :=
      closedLinearLiftingFn_eq_of_right_endpoint hC k h1 hlt hr
    have hzs : (prefixSum a C h : ℝ) - coverExcess a b C + guRho a b C h ∈
        slopedInterval a b C h :=
      mem_slopedInterval_iff.mpr ⟨by linarith, le_rfl⟩
    have hb := slopedInterval_subset_Ioc_balas hC h hzs
    linarith [hg'_le _ hz, balas_liftingFn_eq_of_mem_Ioc hlt hb.1 hb.2, hgbar_le _ hz, hg_eq]
  · have hg_le : ∀ w ∈ Set.Icc 0 (b : ℝ), g w ≤ g' w := fun w hw ↦
      (linearLiftingFn_le_closedLinearLiftingFn hC hk.1 (mul_guRho_le_one hk) w).trans
        (hgbar_le w hw)
    have hpart := (isUndominatedLiftingFnOn_iff.mp
      (linearLiftingFn_undominatedOn_compl hC hk hμρ)).2.2 g' hg'_sup hg'_le hg_le z ⟨hz, hmem⟩
    rwa [closedLinearLiftingFn_eq_linearLiftingFn_of_notMem hC k hmem]

/-- **Non-undominatedness of `g_k` at sloped right endpoints**: when `0 < ρ₁`,
`μ₁ - λ ≥ ρ₁`, and `k ∈ [0, 1 / ρ₁)`, `linearLiftingFn a b C k` is strictly dominated by
`closedLinearLiftingFn a b C k` at `μ₁ - λ + ρ₁`, hence is not undominated on `[0, b]`. -/
theorem linearLiftingFn_not_undominated_of_lt {ι : Type*} [DecidableEq ι] {a : ι → ℕ} {b : ℕ}
    {C : Finset ι} (hC : IsMinimalCover a b C) (hρ : 0 < guRho a b C 1)
    (hμρ : guRho a b C 1 ≤ (prefixSum a C 1 : ℝ) - coverExcess a b C)
    {k : ℝ} (hk : k ∈ Set.Ico 0 (1 / guRho a b C 1)) :
    ¬ IsUndominatedLiftingFn a b C (linearLiftingFn a b C k) := by
  intro hund
  have hk_Icc : k ∈ Set.Icc 0 (1 / guRho a b C 1) := Set.Ico_subset_Icc_self hk
  have h1lt : 1 < C.card := by
    by_contra hle; push Not at hle
    linarith [guRho_eq_zero_of_le hC hle]
  let z₀ : ℝ := (prefixSum a C 1 : ℝ) - coverExcess a b C + guRho a b C 1
  have hz₀_s : z₀ ∈ slopedInterval a b C 1 := mem_slopedInterval_iff.mpr ⟨by linarith, le_rfl⟩
  have hz₀_Ioc := slopedInterval_subset_Ioc hC le_rfl h1lt hz₀_s
  have heq := (isUndominatedLiftingFn_iff.mp hund).2.2 (closedLinearLiftingFn a b C k)
    (closedLinearLiftingFn_isSuperadditiveOn hC hk_Icc hμρ)
    (fun z hz ↦ closedLinearLiftingFn_le_liftingFn hC hk.1 (mul_guRho_le_one hk_Icc) hz.1)
    (fun z _ ↦ linearLiftingFn_le_closedLinearLiftingFn hC hk.1 (mul_guRho_le_one hk_Icc) z)
    z₀ ⟨hz₀_Ioc.1.le, hz₀_Ioc.2⟩
  rw [closedLinearLiftingFn_eq_of_right_endpoint hC k le_rfl h1lt hρ,
    linearLiftingFn_eq_of_mem_slopedInterval hC k le_rfl h1lt hz₀_s, sub_self,
    linearWeight_def] at heq
  have hkρ : k * guRho a b C 1 < 1 := (lt_div_iff₀ hρ).mp hk.2
  linarith

/-- **Full undominatedness of `linearLiftingFn` at `k = 1 / ρ₁`**: when `0 < ρ₁`,
`linearLiftingFn a b C (1 / ρ₁)` equals `gnsPaperLiftingFn a b C` and is undominated on
`[0, b]`. -/
theorem linearLiftingFn_isUndominatedLiftingFn_of_inv {ι : Type*} [DecidableEq ι] {a : ι → ℕ}
    {b : ℕ} {C : Finset ι} (hC : IsMinimalCover a b C) (hρ : 0 < guRho a b C 1) :
    IsUndominatedLiftingFn a b C (linearLiftingFn a b C (1 / guRho a b C 1)) := by
  have heq : linearLiftingFn a b C (1 / guRho a b C 1) = gnsPaperLiftingFn a b C := by
    ext z; exact (gnsPaperLiftingFn_eq_linearLiftingFn hρ.ne' z).symm
  rw [heq, show gnsPaperLiftingFn a b C = gnsLiftingFn a b C (gnsStandardWeight a b C) from
    funext fun z ↦ gnsPaperLiftingFn_def a b C z]
  exact gnsLiftingFn_undominated_gns hC

end TheoremSuperadditive

section SuperadditiveCharacterization

/-- **Exact superadditivity threshold when `μ₁ - λ < ρ₁`**: assuming `0 < ρ₁`, `μ₁ - λ < ρ₁`,
and `k ∈ [0, 1 / ρ₁]`, `linearLiftingFn a b C k` is superadditive on `[0, b]` if and only if
`1 / (ρ₁ + 2 * (μ₁ - λ)) ≤ k`. -/
theorem linearLiftingFn_superadditiveOn_iff_of_lt {ι : Type*} [DecidableEq ι] {a : ι → ℕ}
    {b : ℕ} {C : Finset ι} (hC : IsMinimalCover a b C) (hρ : 0 < guRho a b C 1)
    (hμρ : (prefixSum a C 1 : ℝ) - coverExcess a b C < guRho a b C 1)
    {k : ℝ} (hk : k ∈ Set.Icc 0 (1 / guRho a b C 1)) :
    Function.IsSuperadditiveOn (linearLiftingFn a b C k) (Set.Icc 0 (b : ℝ)) ↔
      1 / (guRho a b C 1 + 2 * ((prefixSum a C 1 : ℝ) - coverExcess a b C)) ≤ k := by
  have h1lt : 1 < C.card := by
    by_contra hle; push Not at hle
    linarith [guRho_eq_zero_of_le hC hle]
  have hu0_nn : 0 ≤ (prefixSum a C 1 : ℝ) - coverExcess a b C := by
    rw [prefixSum_succ, prefixSum_zero, zero_add]
    linarith [coverExcess_le_sortedWeights hC hC.nonempty.card_pos]
  have hden_pos : 0 < guRho a b C 1 + 2 * ((prefixSum a C 1 : ℝ) - coverExcess a b C) := by
    linarith
  refine ⟨fun hsup ↦ ?_, fun hk_lo ↦ ?_⟩
  · let u₀ : ℝ := (prefixSum a C 1 : ℝ) - coverExcess a b C
    let ρ₁ : ℝ := guRho a b C 1
    let z : ℝ := u₀ + (ρ₁ - u₀) / 4
    have hz_s : z ∈ slopedInterval a b C 1 := mem_slopedInterval_iff.mpr
      ⟨by dsimp [z, u₀, ρ₁]; linarith, by dsimp [z, u₀, ρ₁]; linarith⟩
    have h2z_s : z + z ∈ slopedInterval a b C 1 := mem_slopedInterval_iff.mpr
      ⟨by dsimp [z, u₀, ρ₁]; linarith, by dsimp [z, u₀, ρ₁]; linarith⟩
    have hz_Icc : z ∈ Set.Icc 0 (b : ℝ) :=
      have h := slopedInterval_subset_Ioc hC le_rfl h1lt hz_s; ⟨h.1.le, h.2⟩
    have h2z_Icc : z + z ∈ Set.Icc 0 (b : ℝ) :=
      have h := slopedInterval_subset_Ioc hC le_rfl h1lt h2z_s; ⟨h.1.le, h.2⟩
    have hle := (Function.isSuperadditiveOn_iff _ _).mp hsup hz_Icc hz_Icc h2z_Icc
    rw [linearLiftingFn_eq_of_mem_slopedInterval hC k le_rfl h1lt hz_s,
      linearLiftingFn_eq_of_mem_slopedInterval hC k le_rfl h1lt h2z_s,
      linearWeight_def, linearWeight_def] at hle
    have hmul : 1 ≤ k * (ρ₁ + 2 * u₀) := by
      dsimp [u₀, ρ₁] at *; linarith
    exact (div_le_iff₀ hden_pos).mpr hmul
  · let u : ℕ → ℝ := fun i ↦ (sortedWeights a C i : ℝ) - guRho a b C i
    let v : ℕ → ℝ := fun i ↦ guRho a b C (i + 1)
    obtain ⟨htop, heq⟩ := gnsLiftingFn_eq_stepLiftingFn hC (linearWeight (guRho a b C 1) k)
    rw [Function.isSuperadditiveOn_iff]
    intro x hx y hy hxy
    simp only [linearLiftingFn_def]
    rw [heq x hx, heq y hy, heq (x + y) hxy]
    refine (Function.isSuperadditiveOn_iff _ _).mp ?_ (htop ▸ hx) (htop ▸ hy) (htop ▸ hxy)
    have hv0 : 0 < v 0 := hρ
    have hk_or : v 0 ≤ u 0 ∨ 1 / (v 0 + 2 * u 0) ≤ k := by
      refine Or.inr ?_
      simpa [u, v, prefixSum_succ, prefixSum_zero, guRho_zero hC.isCover] using hk_lo
    have hw : linearWeight (guRho a b C 1) k = fun z ↦ k * z + (1 - k * v 0) / 2 := by
      ext z; exact linearWeight_apply (guRho a b C 1) k z
    rw [hw]
    exact stepLiftingFn_isSuperadditiveOn hC.nonempty.card_pos (coverStep_u_nonneg hC)
      coverStep_v_nonneg coverStep_u_antitone coverStep_v_antitone hv0 hk hk_or

/-- When `μ₁ - λ < ρ₁`, the piecewise-constant lifting function `pcLiftingFn a b C` is never
superadditive on `[0, b]`. -/
theorem pcLiftingFn_not_superadditive_of_lt {ι : Type*} [DecidableEq ι] {a : ι → ℕ} {b : ℕ}
    {C : Finset ι} (hC : IsMinimalCover a b C)
    (hμρ : (prefixSum a C 1 : ℝ) - coverExcess a b C < guRho a b C 1) :
    ¬ Function.IsSuperadditiveOn (pcLiftingFn a b C) (Set.Icc 0 (b : ℝ)) := by
  have hu0_nn : 0 ≤ (prefixSum a C 1 : ℝ) - coverExcess a b C := by
    rw [prefixSum_succ, prefixSum_zero, zero_add]
    linarith [coverExcess_le_sortedWeights hC hC.nonempty.card_pos]
  have hρ : 0 < guRho a b C 1 := lt_of_le_of_lt hu0_nn hμρ
  have h0 : (0 : ℝ) ∈ Set.Icc 0 (1 / guRho a b C 1) :=
    ⟨le_rfl, div_nonneg zero_le_one hρ.le⟩
  rw [show pcLiftingFn a b C = linearLiftingFn a b C 0 by ext z; exact pcLiftingFn_def a b C z,
    linearLiftingFn_superadditiveOn_iff_of_lt hC hρ hμρ h0]
  push Not
  positivity

/-- Concrete two-item counterexample (`a = ![5, 5], b = 6, C = {0, 1}`) showing that when
`μ₁ - λ < ρ₁` (`1 < 4`), `linearLiftingFn a 6 C (1 / 6)` is superadditive on `[0, 6]` even though
`k = 1 / 6 < 1 / 4 = 1 / ρ₁`. -/
theorem linearLiftingFn_superadditive_lt_inv_counterexample :
    let a : Fin 2 → ℕ := ![5, 5]
    let C : Finset (Fin 2) := {0, 1}
    IsMinimalCover a 6 C ∧
      guRho a 6 C 1 = 4 ∧
      (prefixSum a C 1 : ℝ) - coverExcess a 6 C = 1 ∧
      (1 / 6 : ℝ) < 1 / guRho a 6 C 1 ∧
      Function.IsSuperadditiveOn (linearLiftingFn a 6 C (1 / 6)) (Set.Icc 0 6) := by
  intro a C
  have hC : IsMinimalCover a 6 C := isMinimalCover_iff.mpr
    ⟨isCover_iff.mpr (by decide), fun i hi ↦ by fin_cases i <;> revert hi <;> decide⟩
  have hcard : C.card = 2 := by decide
  let c : Fin 2 ≃ C :=
    ⟨fun m ↦ ⟨m, by fin_cases m <;> decide⟩,
      fun ⟨i, _⟩ ↦ i,
      fun m ↦ rfl, fun ⟨i, _⟩ ↦ rfl⟩
  have hc_anti : Antitone (fun m ↦ a (c m)) := fun m₁ m₂ hm ↦ by
    fin_cases m₁ <;> fin_cases m₂ <;> revert hm <;> decide
  have hsw (m : Fin 2) : sortedWeights a C m.1 = 5 := by
    rw [sortedWeights_eq_of_bij a C ((finCongr hcard).trans c)
      (fun _ _ hm ↦ hc_anti (Fin.mk_le_mk.mpr (Fin.mk_le_mk.mp hm))) ⟨m.1, by omega⟩]
    fin_cases m <;> rfl
  have hsw0 : sortedWeights a C 0 = 5 := hsw 0
  have hsw1 : sortedWeights a C 1 = 5 := hsw 1
  have hμ1 : prefixSum a C 1 = 5 := by rw [prefixSum_succ, prefixSum_zero, zero_add, hsw0]
  have hμ2 : prefixSum a C 2 = 10 := by rw [prefixSum_succ, hμ1, hsw1]
  have hlam : coverExcess a 6 C = 4 := by
    rw [coverExcess_def, hcard, hμ2]; norm_num
  have hρ1 : guRho a 6 C 1 = 4 := by
    rw [guRho_def, hsw0, hsw1, hlam]; norm_num
  have hdiff : (prefixSum a C 1 : ℝ) - coverExcess a 6 C = 1 := by
    rw [hμ1, hlam]; norm_num
  have hlt : (prefixSum a C 1 : ℝ) - coverExcess a 6 C < guRho a 6 C 1 := by
    rw [hdiff, hρ1]; norm_num
  have hk : (1 / 6 : ℝ) ∈ Set.Icc 0 (1 / guRho a 6 C 1) := by
    rw [hρ1]; constructor <;> norm_num
  have hsup := (linearLiftingFn_superadditiveOn_iff_of_lt hC (by rw [hρ1]; norm_num) hlt hk).mpr
    (by rw [hρ1, hdiff]; norm_num)
  exact ⟨hC, hρ1, hdiff, by rw [hρ1]; norm_num, hsup⟩

end SuperadditiveCharacterization

section ConvexCombinationAndExample

/-- **Cut domination by PC and GNS cuts**: for `k ∈ [0, 1 / ρ₁]` and any `x : ι → ℝ`, if `x`
satisfies both the PC cut (`g_0`) and the GNS cut (`g_{1/ρ₁}`), then `x` satisfies the `g_k` cut. -/
theorem linearLiftingFn_cut_of_pc_and_gns {ι : Type*} [Fintype ι] [DecidableEq ι]
    {a : ι → ℕ} {b : ℕ} {C : Finset ι} (hC : IsMinimalCover a b C) {k : ℝ}
    (hk : k ∈ Set.Icc 0 (1 / guRho a b C 1)) {x : ι → ℝ}
    (hpc : ∑ j ∈ C, x j + ∑ j ∈ Finset.univ \ C, pcLiftingFn a b C (a j : ℝ) * x j ≤
      (C.card : ℝ) - 1)
    (hgns : ∑ j ∈ C, x j + ∑ j ∈ Finset.univ \ C, gnsPaperLiftingFn a b C (a j : ℝ) * x j ≤
      (C.card : ℝ) - 1) :
    ∑ j ∈ C, x j + ∑ j ∈ Finset.univ \ C, linearLiftingFn a b C k (a j : ℝ) * x j ≤
      (C.card : ℝ) - 1 := by
  rcases eq_or_lt_of_le (guRho_nonneg a b C 1) with hr0 | hrp
  · have hk0 : k = 0 := by
      have hk1 := hk.1
      have hk2 := hk.2
      rw [← hr0, div_zero] at hk2
      linarith
    subst hk0
    simpa only [pcLiftingFn_def] using hpc
  · let t : ℝ := k * guRho a b C 1
    have ht0 : 0 ≤ t := mul_nonneg hk.1 hrp.le
    have ht1 : t ≤ 1 := (le_div_iff₀ hrp).mp hk.2
    have hcomb : ∑ j ∈ C, x j +
          ∑ j ∈ Finset.univ \ C, linearLiftingFn a b C k (a j : ℝ) * x j =
        t * (∑ j ∈ C, x j + ∑ j ∈ Finset.univ \ C, gnsPaperLiftingFn a b C (a j : ℝ) * x j) +
          (1 - t) * (∑ j ∈ C, x j + ∑ j ∈ Finset.univ \ C, pcLiftingFn a b C (a j : ℝ) * x j) := by
      have hsum_eq : ∑ j ∈ Finset.univ \ C, linearLiftingFn a b C k (a j : ℝ) * x j =
          t * ∑ j ∈ Finset.univ \ C, gnsPaperLiftingFn a b C (a j : ℝ) * x j +
            (1 - t) * ∑ j ∈ Finset.univ \ C, pcLiftingFn a b C (a j : ℝ) * x j := by
        rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun j _ ↦ ?_
        rw [linearLiftingFn_eq_convex_comb hC hrp k (a j : ℝ)]
        dsimp [t]; ring
      rw [hsum_eq]; ring
    rw [hcomb]
    nlinarith

/-- Halfspace cut domination on `[0, 1]^ι`: the intersection of the PC and GNS lifted cover cut
halfspaces is contained in the `g_k` halfspace for `k ∈ [0, 1 / ρ₁]`. -/
theorem unitCubeHalfspace_inter_subset_linearLiftingFn {ι : Type*} [Fintype ι] [DecidableEq ι]
    {a : ι → ℕ} {b : ℕ} {C : Finset ι} (hC : IsMinimalCover a b C) {k : ℝ}
    (hk : k ∈ Set.Icc 0 (1 / guRho a b C 1)) :
    unitCubeHalfspace (liftedCutCoeffs C fun j ↦ pcLiftingFn a b C (a j : ℝ))
          ((C.card : ℝ) - 1) ∩
        unitCubeHalfspace (liftedCutCoeffs C fun j ↦ gnsPaperLiftingFn a b C (a j : ℝ))
          ((C.card : ℝ) - 1) ⊆
      unitCubeHalfspace (liftedCutCoeffs C fun j ↦ linearLiftingFn a b C k (a j : ℝ))
        ((C.card : ℝ) - 1) := by
  intro x hx
  rw [Set.mem_inter_iff, mem_unitCubeHalfspace_iff, mem_unitCubeHalfspace_iff] at hx
  rw [mem_unitCubeHalfspace_iff]
  obtain ⟨⟨hx01, hpc⟩, ⟨_, hgns⟩⟩ := hx
  rw [sum_liftedCutCoeffs_mul] at hpc hgns ⊢
  exact ⟨hx01, linearLiftingFn_cut_of_pc_and_gns hC hk hpc hgns⟩

/-- **Four-item running cover example**: cover `C = {0, 1, 2, 3}` with weights `![16, 14, 13, 9]`
and capacity `b = 44`. Verifies `IsMinimalCover`, `μ₁ = 16`, `μ₂ = 30`, `μ₃ = 43`, `μ₄ = 52`
(`≠ 48`), `λ = 8`, `ρ₁ = 6`, `ρ₂ = 5`, `ρ₃ = 1`, `μ₁ - λ ≥ ρ₁`, evaluations of `pcLiftingFn` and
`gnsPaperLiftingFn` on flat/sloped/endpoint points, and `¬ IsUndominatedLiftingFn` for
`pcLiftingFn`. -/
theorem example_running :
    let a : Fin 4 → ℕ := ![16, 14, 13, 9]
    let C : Finset (Fin 4) := {0, 1, 2, 3}
    IsMinimalCover a 44 C ∧
      prefixSum a C 1 = 16 ∧
      prefixSum a C 2 = 30 ∧
      prefixSum a C 3 = 43 ∧
      prefixSum a C 4 = 52 ∧
      prefixSum a C 4 ≠ 48 ∧
      coverExcess a 44 C = 8 ∧
      guRho a 44 C 1 = 6 ∧
      guRho a 44 C 2 = 5 ∧
      guRho a 44 C 3 = 1 ∧
      guRho a 44 C 1 ≤ (prefixSum a C 1 : ℝ) - coverExcess a 44 C ∧
      pcLiftingFn a 44 C 8 = 0 ∧
      gnsPaperLiftingFn a 44 C 8 = 0 ∧
      pcLiftingFn a 44 C 9 = 1 / 2 ∧
      gnsPaperLiftingFn a 44 C 9 = 1 / 6 ∧
      pcLiftingFn a 44 C 11 = 1 / 2 ∧
      gnsPaperLiftingFn a 44 C 11 = 1 / 2 ∧
      pcLiftingFn a 44 C 14 = 1 / 2 ∧
      gnsPaperLiftingFn a 44 C 14 = 1 ∧
      pcLiftingFn a 44 C 23 = 3 / 2 ∧
      gnsPaperLiftingFn a 44 C 23 = 4 / 3 ∧
      pcLiftingFn a 44 C 27 = 3 / 2 ∧
      gnsPaperLiftingFn a 44 C 27 = 2 ∧
      pcLiftingFn a 44 C 36 = 5 / 2 ∧
      gnsPaperLiftingFn a 44 C 36 = 3 ∧
      pcLiftingFn a 44 C 40 = 3 ∧
      gnsPaperLiftingFn a 44 C 40 = 3 ∧
      ¬ IsUndominatedLiftingFn a 44 C (pcLiftingFn a 44 C) := by
  intro a C
  have hC : IsMinimalCover a 44 C := isMinimalCover_iff.mpr
    ⟨isCover_iff.mpr (by decide), fun i hi ↦ by fin_cases i <;> revert hi <;> decide⟩
  have hcard : C.card = 4 := by decide
  let c : Fin 4 ≃ C :=
    ⟨fun m ↦ ⟨m, by fin_cases m <;> decide⟩, fun ⟨i, _⟩ ↦ i,
      fun _ ↦ rfl, fun ⟨_, _⟩ ↦ rfl⟩
  have hc_anti : Antitone (fun m ↦ a (c m)) := fun m₁ m₂ hm ↦ by
    fin_cases m₁ <;> fin_cases m₂ <;> revert hm <;> decide
  have hsw (m : Fin 4) : sortedWeights a C m.1 = a m := by
    rw [sortedWeights_eq_of_bij a C ((finCongr hcard).trans c)
      (fun _ _ hm ↦ hc_anti (Fin.mk_le_mk.mpr (Fin.mk_le_mk.mp hm))) ⟨m.1, by omega⟩]
    fin_cases m <;> rfl
  have hsw0 : sortedWeights a C 0 = 16 := hsw 0
  have hsw1 : sortedWeights a C 1 = 14 := hsw 1
  have hsw2 : sortedWeights a C 2 = 13 := hsw 2
  have hsw3 : sortedWeights a C 3 = 9 := hsw 3
  have hμ1 : prefixSum a C 1 = 16 := by rw [prefixSum_succ, prefixSum_zero, zero_add, hsw0]
  have hμ2 : prefixSum a C 2 = 30 := by rw [prefixSum_succ, hμ1, hsw1]
  have hμ3 : prefixSum a C 3 = 43 := by rw [prefixSum_succ, hμ2, hsw2]
  have hμ4 : prefixSum a C 4 = 52 := by rw [prefixSum_succ, hμ3, hsw3]
  have hlam : coverExcess a 44 C = 8 := by rw [coverExcess_def, hcard, hμ4]; norm_num
  have hρ1 : guRho a 44 C 1 = 6 := by rw [guRho_def, hsw0, hsw1, hlam]; norm_num
  have hρ2 : guRho a 44 C 2 = 5 := by rw [guRho_def, hsw0, hsw2, hlam]; norm_num
  have hρ3 : guRho a 44 C 3 = 1 := by rw [guRho_def, hsw0, hsw3, hlam]; norm_num
  have hμρ : guRho a 44 C 1 ≤ (prefixSum a C 1 : ℝ) - coverExcess a 44 C := by
    rw [hρ1, hμ1, hlam]; norm_num
  have hflat0 (z : ℝ) (h1 : 0 < z) (h2 : z ≤ 8) :
      pcLiftingFn a 44 C z = 0 ∧ gnsPaperLiftingFn a 44 C z = 0 := by
    have hz : z ∈ flatInterval a 44 C 0 := by
      rw [mem_flatInterval_iff, prefixSum_zero, Nat.cast_zero, zero_sub, guRho_zero hC.isCover,
        neg_add_cancel, hμ1, hlam]
      norm_num; exact ⟨h1, h2⟩
    exact ⟨by simpa using pcLiftingFn_eq_of_mem_flatInterval hC (by decide) hz,
      by simpa using gnsPaperLiftingFn_eq_of_mem_flatInterval hC (by decide) hz⟩
  have hflat3 (z : ℝ) (h1 : 36 < z) (h2 : z ≤ 44) :
      pcLiftingFn a 44 C z = 3 ∧ gnsPaperLiftingFn a 44 C z = 3 := by
    have hz : z ∈ flatInterval a 44 C 3 := by
      rw [mem_flatInterval_iff, hμ3, hμ4, hlam, hρ3]
      norm_num; exact ⟨h1, h2⟩
    exact ⟨by simpa using pcLiftingFn_eq_of_mem_flatInterval hC (by decide) hz,
      by simpa using gnsPaperLiftingFn_eq_of_mem_flatInterval hC (by decide) hz⟩
  have hsl1 (z : ℝ) (h1 : 8 < z) (h2 : z ≤ 14) :
      pcLiftingFn a 44 C z = 1 / 2 ∧ gnsPaperLiftingFn a 44 C z = 1 - (14 - z) / 6 := by
    have hz : z ∈ slopedInterval a 44 C 1 := by
      rw [mem_slopedInterval_iff, hμ1, hlam, hρ1]; norm_num; exact ⟨h1, h2⟩
    refine ⟨by rw [pcLiftingFn_eq_of_mem_slopedInterval hC le_rfl (by decide) hz]; norm_num, ?_⟩
    rw [gnsPaperLiftingFn_eq_of_mem_slopedInterval hC le_rfl (by decide) hz, hμ1, hlam, hρ1]
    norm_num
  have hsl2 (z : ℝ) (h1 : 22 < z) (h2 : z ≤ 27) :
      pcLiftingFn a 44 C z = 3 / 2 ∧ gnsPaperLiftingFn a 44 C z = 2 - (27 - z) / 6 := by
    have hz : z ∈ slopedInterval a 44 C 2 := by
      rw [mem_slopedInterval_iff, hμ2, hlam, hρ2]; norm_num; exact ⟨h1, h2⟩
    refine ⟨by
      rw [pcLiftingFn_eq_of_mem_slopedInterval hC (by decide) (by decide) hz]; norm_num, ?_⟩
    rw [gnsPaperLiftingFn_eq_of_mem_slopedInterval hC (by decide) (by decide) hz, hμ2, hlam, hρ2,
      hρ1]
    norm_num
  have hsl3 (z : ℝ) (h1 : 35 < z) (h2 : z ≤ 36) :
      pcLiftingFn a 44 C z = 5 / 2 ∧ gnsPaperLiftingFn a 44 C z = 3 - (36 - z) / 6 := by
    have hz : z ∈ slopedInterval a 44 C 3 := by
      rw [mem_slopedInterval_iff, hμ3, hlam, hρ3]; norm_num; exact ⟨h1, h2⟩
    refine ⟨by
      rw [pcLiftingFn_eq_of_mem_slopedInterval hC (by decide) (by decide) hz]; norm_num, ?_⟩
    rw [gnsPaperLiftingFn_eq_of_mem_slopedInterval hC (by decide) (by decide) hz, hμ3, hlam, hρ3,
      hρ1]
    norm_num
  have hnund : ¬ IsUndominatedLiftingFn a 44 C (pcLiftingFn a 44 C) := by
    have h0 : (0 : ℝ) ∈ Set.Ico 0 (1 / guRho a 44 C 1) := by rw [hρ1]; constructor <;> norm_num
    simpa only [show pcLiftingFn a 44 C = linearLiftingFn a 44 C 0 by
      ext z; exact pcLiftingFn_def a 44 C z] using
      linearLiftingFn_not_undominated_of_lt hC (by rw [hρ1]; norm_num) hμρ h0
  obtain ⟨hpc8, hgns8⟩ := hflat0 8 (by norm_num) (by norm_num)
  obtain ⟨hpc9, hgns9⟩ := hsl1 9 (by norm_num) (by norm_num)
  obtain ⟨hpc11, hgns11⟩ := hsl1 11 (by norm_num) (by norm_num)
  obtain ⟨hpc14, hgns14⟩ := hsl1 14 (by norm_num) (by norm_num)
  obtain ⟨hpc23, hgns23⟩ := hsl2 23 (by norm_num) (by norm_num)
  obtain ⟨hpc27, hgns27⟩ := hsl2 27 (by norm_num) (by norm_num)
  obtain ⟨hpc36, hgns36⟩ := hsl3 36 (by norm_num) (by norm_num)
  obtain ⟨hpc40, hgns40⟩ := hflat3 40 (by norm_num) (by norm_num)
  refine ⟨hC, hμ1, hμ2, hμ3, hμ4, by rw [hμ4]; decide, hlam, hρ1, hρ2, hρ3, hμρ,
    hpc8, hgns8, hpc9, by rw [hgns9]; norm_num, hpc11, by rw [hgns11]; norm_num,
    hpc14, by rw [hgns14]; norm_num, hpc23, by rw [hgns23]; norm_num,
    hpc27, by rw [hgns27]; norm_num, hpc36, by rw [hgns36]; norm_num,
    hpc40, hgns40, hnund⟩

end ConvexCombinationAndExample

end Papers.arxiv_2401_13773
