module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ganzhao Yuan, "ADMM for Nonconvex
   Optimization under Minimal Continuity Assumption", arXiv:2405.03233,
   https://arxiv.org/abs/2405.03233. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2405_03233.Existence
public import Papers.arxiv_2405_03233.Lyapunov

import PaperLib.Optimization.VariationalAnalysis.MoreauSmoothing
import Mathlib.Analysis.InnerProductSpace.Calculus

/-!
# Counterexamples Documenting Repaired Source Statements

Constructs non-degenerate `Problem` and `IpdsAdmmRun` instances satisfying all seven standing
assumptions of `arXiv:2405.03233` (2025-03-31 source snapshot) and every local hypothesis of the
corresponding statement, certifying each mathematical adjustment recorded in
`README.md#formalization-notes`.

## Main declarations

- `Papers.arxiv_2405_03233.errata1_unrepaired_sufficient_decrease_false`: refutes the base
  augmented-Lagrangian potential with `(1 / 2) * C_h * μ^t` in place of
  `(1 / 2) * C_h ^ 2 * μ^t`.
- `Papers.arxiv_2405_03233.errata2_unrepaired_hOp_bound_false`: refutes the one-sided spectral
  bound `‖H^t‖ ≤ β^t * λ_up * qPaper` under `choiceBI` when `P.condNum = 3 / 2`.
- `Papers.arxiv_2405_03233.errata3_unrepaired_crit_c3_false`: refutes the unsigned
  `(1 - 1 / σ)` dual-step stationarity constants under `choiceSU`.
- `Papers.arxiv_2405_03233.errata4_zero_block_aDown_continuing_analysis`: refutes the global
  step-difference bounds without `∀ i, P.A i ≠ 0` (`P.aDown = 0`), even when `LyapunovPotential`
  holds.
- `Papers.arxiv_2405_03233.errata5_unrepaired_crit_c7_false`: refutes the initial-blocks
  stationarity constant `c_7` without the `√(n - 1)` and `√n` Cauchy-Schwarz factors.

## Source correspondence

Certifies the five statement adjustments to `arXiv:2405.03233` (2025-03-31 source snapshot,
`arxiv.tex`) documented in `README.md#formalization-notes`:
- `\label{lemma:suf:dec}` (lines 838, 2118; `README.md#formalization-notes` Item 1):
  `errata1_unrepaired_sufficient_decrease_false`.
- `\label{lemma:reg:mu:L}(b)` and `\label{eq:choice:BI}` (lines 760, 930, 2212;
  `README.md#formalization-notes`
  Item 2): `errata2_unrepaired_hOp_bound_false`.
- `\label{eq:critical:123}(b,c)` (lines 2744–2750; `README.md#formalization-notes` Item 3):
  `errata3_unrepaired_crit_c3_false`.
- `\label{theorem:continuing:analysis}` (lines 1073–1083, 2696–2726; `README.md#formalization-notes`
  Item 4):
  `errata4_zero_block_aDown_continuing_analysis`.
- `\label{eq:critical:123}(c)` (lines 2746, 2750, 2805–2826; `README.md#formalization-notes` Item
  5):
  `errata5_unrepaired_crit_c7_false`.

## Formalization notes

Provides machine-checked counterexamples on non-degenerate `Problem` and `IpdsAdmmRun` instances
for Items 1–5 of `README.md#formalization-notes`; the corresponding repaired statements are proved
in `Descent.lean`,
`Lyapunov.lean`, and `Complexity.lean`.
-/

public section

open Filter Set Topology
open scoped NNReal InnerProductSpace Matrix

namespace Papers.arxiv_2405_03233

private lemma gradient_zero_fn {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [CompleteSpace E] (x : E) : gradient (fun _ : E ↦ (0 : ℝ)) x = 0 :=
  HasGradientAt.gradient <| by
    rw [hasGradientAt_iff_hasFDerivAt, map_zero]; exact hasFDerivAt_const (0 : ℝ) x
private lemma hasLipschitzGrad_zero_fn {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [CompleteSpace E] :
    TauCeti.HasLipschitzGrad 0 (fun _ : E ↦ (0 : ℝ)) (gradient (fun _ : E ↦ (0 : ℝ))) := by
  rw [TauCeti.hasLipschitzGrad_iff]; refine ⟨le_rfl, fun x ↦ ?_, fun _ _ ↦ ?_⟩
  · rw [gradient_zero_fn, map_zero]; exact hasFDerivAt_const (0 : ℝ) x
  · rw [gradient_zero_fn, gradient_zero_fn, sub_self, norm_zero, zero_mul]
private lemma convexOn_mul_norm {E : Type*} [SeminormedAddCommGroup E] [NormedSpace ℝ E]
    (C : ℝ≥0) : ConvexOn ℝ Set.univ (fun z : E ↦ (C : ℝ) * ‖z‖) := by
  refine ⟨convex_univ, fun x _ y _ a b ha hb _ ↦ ?_⟩; simp only [smul_eq_mul]
  have htri : ‖a • x + b • y‖ ≤ a * ‖x‖ + b * ‖y‖ := (norm_add_le _ _).trans_eq <| by
    rw [norm_smul, norm_smul, Real.norm_of_nonneg ha, Real.norm_of_nonneg hb]
  exact (mul_le_mul_of_nonneg_left htri (NNReal.coe_nonneg C)).trans_eq (by ring)
private lemma lipschitzWith_mul_norm {E : Type*} [SeminormedAddCommGroup E] (C : ℝ≥0) :
    LipschitzWith C (fun z : E ↦ (C : ℝ) * ‖z‖) :=
  LipschitzWith.of_dist_le_mul fun x y ↦ by
    rw [Real.dist_eq, dist_eq_norm, ← mul_sub, abs_mul, abs_of_nonneg (NNReal.coe_nonneg C)]
    exact mul_le_mul_of_nonneg_left (abs_norm_sub_norm_le x y) (NNReal.coe_nonneg C)
private lemma mul_norm_prox {k : ℕ} (C : ℝ≥0) :
    (∀ (x : EuclideanSpace ℝ (Fin k)) (μ : ℝ), 0 < μ →
      ∃ y, IsMinOn (fun y' ↦ ((μ / 2 * ‖y' - x‖ ^ 2 : ℝ) : EReal) +
        (((C : ℝ) * ‖y'‖ : ℝ) : EReal)) Set.univ y) ∧
    (∀ (R μ : ℝ), 0 ≤ R → 0 < μ → ∃ B : ℝ, 0 ≤ B ∧ ∀ x y : EuclideanSpace ℝ (Fin k), ‖x‖ ≤ R →
      IsMinOn (fun y' ↦ ((μ / 2 * ‖y' - x‖ ^ 2 : ℝ) : EReal) +
        (((C : ℝ) * ‖y'‖ : ℝ) : EReal)) Set.univ y → ‖y‖ ≤ B) :=
  prox_nonempty_and_bounded_of_bddBelow (fun _ ↦ EReal.coe_nonneg.2 (by positivity))
    ⟨0, EReal.coe_ne_top _⟩ (VariationalAnalysis.lowerSemicontinuous_coe_of_continuous
      (lipschitzWith_mul_norm (E := EuclideanSpace ℝ (Fin k)) C).continuous)
private lemma charIndicator_bdd_coer {E : Type*} [SeminormedAddCommGroup E] {S : Set E}
    {R₀ : ℝ} (hR₀ : 0 ≤ R₀) (hbdd : ∀ u ∈ S, ‖u‖ ≤ R₀) (M : ℝ) :
    ∃ R : ℝ, 0 ≤ R ∧ ∀ u, VariationalAnalysis.charIndicator S u ≤ (M : EReal) → ‖u‖ ≤ R :=
  ⟨R₀, hR₀, fun u hu ↦ by
    by_cases huS : u ∈ S <;> [exact hbdd u huS; skip]
    rw [VariationalAnalysis.charIndicator_of_notMem huS] at hu
    exact (EReal.coe_ne_top M (top_le_iff.mp hu)).elim⟩
private lemma proximalOp_mul_norm_zero {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    [CompleteSpace H] (C : ℝ≥0) {τ : ℝ≥0} (hτ : 0 < τ) :
    VariationalAnalysis.proximalOp (fun z : H ↦ (((C : ℝ) * ‖z‖ : ℝ) : EReal)) τ 0 = 0 := by
  refine (VariationalAnalysis.proximalOp_eq_self_iff_isMinOn
    (VariationalAnalysis.isProperPotential_coe _)
    (VariationalAnalysis.convex_epigraph_coe_of_convexOn (convexOn_mul_norm C))
    (VariationalAnalysis.lowerSemicontinuous_coe_of_continuous
      (lipschitzWith_mul_norm C).continuous) hτ).mpr (isMinOn_univ_iff.2 fun y ↦ ?_)
  rw [norm_zero, mul_zero, EReal.coe_le_coe_iff]
  exact mul_nonneg (NNReal.coe_nonneg C) (norm_nonneg y)

private lemma proximalOp_mul_norm_unit {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    [CompleteSpace H] {C τ : ℝ≥0} (hC : 0 < C) (hτ : 0 < τ) {e : H} (he : ‖e‖ = 1) {r : ℝ}
    (hr : (τ : ℝ) * C < r) :
    VariationalAnalysis.proximalOp (fun z : H ↦ (((C : ℝ) * ‖z‖ : ℝ) : EReal)) τ (r • e) =
      (r - (τ : ℝ) * C) • e := by
  have hC_pos : (0 : ℝ) < C := NNReal.coe_pos.2 hC
  have hτ_pos : (0 : ℝ) < τ := NNReal.coe_pos.2 hτ
  have hsub_pos : 0 < r - (τ : ℝ) * C := sub_pos.2 hr
  set p : H := (r - (τ : ℝ) * C) • e
  have hp_norm : ‖p‖ = r - (τ : ℝ) * C := by
    rw [norm_smul, Real.norm_of_nonneg hsub_pos.le, he, mul_one]
  have hg : (τ : ℝ)⁻¹ • (r • e - p) = (C : ℝ) • e := by
    have hdiff : r • e - p = ((τ : ℝ) * C) • e := by dsimp only [p]; rw [← sub_smul]; congr 1; ring
    rw [hdiff, smul_smul]; congr 1; field_simp [hτ_pos.ne']
  have hmem : (τ : ℝ)⁻¹ • (r • e - p) ∈
      TauCeti.subdifferential (innerₗ H) (fun z : H ↦ (((C : ℝ) * ‖z‖ : ℝ) : EReal)) p := by
    rw [hg, TauCeti.mem_subdifferential_coe_iff (innerₗ H)]; intro z
    rw [innerₗ_apply_apply, inner_sub_left, real_inner_smul_right, real_inner_smul_right]
    have hpe : ⟪p, e⟫_ℝ = r - (τ : ℝ) * C := by
      dsimp only [p]; rw [real_inner_smul_left, real_inner_self_eq_norm_sq, he, one_pow, mul_one]
    have hcs := real_inner_le_norm z e; rw [he, mul_one] at hcs
    rw [hp_norm, hpe]; linarith [mul_le_mul_of_nonneg_left hcs hC_pos.le]
  exact ((VariationalAnalysis.eq_proximalOp_iff_mem_subdifferential
    (VariationalAnalysis.isProperPotential_coe _)
    (VariationalAnalysis.convex_epigraph_coe_of_convexOn (convexOn_mul_norm C))
    (VariationalAnalysis.lowerSemicontinuous_coe_of_continuous
      (lipschitzWith_mul_norm C).continuous) hτ).2 hmem).symm

private lemma moreauEnv_mul_norm_unit {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    [CompleteSpace H] {C μ : ℝ≥0} (hC : 0 < C) (hμ : 0 < μ) {e : H} (he : ‖e‖ = 1) {r : ℝ}
    (hr : (μ : ℝ) * C < r) : moreauEnv (fun z : H ↦ (C : ℝ) * ‖z‖) μ (r • e) =
      (C : ℝ) * r - (1 / 2 : ℝ) * (C : ℝ) ^ 2 * μ := by
  have hμ_pos : (0 : ℝ) < μ := NNReal.coe_pos.2 hμ
  rw [moreauEnv_apply, VariationalAnalysis.toReal_moreauYosida_eq
    (VariationalAnalysis.isProperPotential_coe _)
    (VariationalAnalysis.convex_epigraph_coe_of_convexOn (convexOn_mul_norm C))
    (VariationalAnalysis.lowerSemicontinuous_coe_of_continuous
      (lipschitzWith_mul_norm C).continuous) hμ (r • e),
    proximalOp_mul_norm_unit hC hμ he hr, EReal.toReal_coe]
  have hp_norm : ‖(r - (μ : ℝ) * C) • e‖ = r - (μ : ℝ) * C := by
    rw [norm_smul, Real.norm_of_nonneg (sub_pos.2 hr).le, he, mul_one]
  have hdiff : r • e - (r - (μ : ℝ) * C) • e = ((μ : ℝ) * C) • e := by
    rw [← sub_smul]; congr 1; ring
  rw [hp_norm, hdiff, norm_smul, Real.norm_of_nonneg (by positivity), he, mul_one]
  field_simp [hμ_pos.ne']; ring

private lemma toEuclideanLin_one_apply {k : ℕ} (v : EuclideanSpace ℝ (Fin k)) :
    Matrix.toEuclideanLin (1 : Matrix (Fin k) (Fin k) ℝ) v = v := by
  ext j; change ((1 : Matrix (Fin k) (Fin k) ℝ) *ᵥ v.ofLp) j = v.ofLp j; rw [Matrix.one_mulVec]
private lemma bijective_toEuclideanLin_one (k : ℕ) :
    Function.Bijective (Matrix.toEuclideanLin (1 : Matrix (Fin k) (Fin k) ℝ)) := by
  have heq : (Matrix.toEuclideanLin (1 : Matrix (Fin k) (Fin k) ℝ) :
      EuclideanSpace ℝ (Fin k) → EuclideanSpace ℝ (Fin k)) = id := funext toEuclideanLin_one_apply
  rw [heq]; exact Function.bijective_id
private noncomputable abbrev e1D : EuclideanSpace ℝ (Fin 1) := EuclideanSpace.single 0 1
private lemma norm_e1D : ‖e1D‖ = 1 := by simp [e1D]
private lemma initBlocks_two : initBlocks 2 = {(0 : Fin 2)} := by
  ext i; rw [mem_initBlocks_iff, Finset.mem_singleton]; fin_cases i <;> decide

private noncomputable abbrev mkTwoBlock1D (a₀ : ℝ) (b : EuclideanSpace ℝ (Fin 1))
    (h₀ : EuclideanSpace ℝ (Fin 1) → EReal)
    (hh₀_nn : ∀ u, ((0 : ℝ) : EReal) ≤ h₀ u) (hh₀_prop : ∃ u₀, h₀ u₀ ≠ ⊤)
    (hh₀_lsc : LowerSemicontinuous h₀)
    (hh₀_coer : ∀ M : ℝ, ∃ R₀ : ℝ, 0 ≤ R₀ ∧ ∀ u, h₀ u ≤ (M : EReal) → ‖u‖ ≤ R₀)
    (C_h : ℝ≥0) (hCh : 0 < C_h) : Problem := {
  n := 2, m := 1, d := fun _ ↦ 1, b := b, f := fun _ _ ↦ 0, L := fun _ ↦ 0, C_f := 0, C_h := C_h
  A := fun i ↦ if i = 0 then a₀ • (1 : Matrix (Fin 1) (Fin 1) ℝ) else 1
  h := fun i ↦ if i = 0 then h₀ else fun u ↦ (((C_h : ℝ) * ‖u‖ : ℝ) : EReal)
  hLast := fun u ↦ (C_h : ℝ) * ‖u‖, h_last := fun _ ↦ rfl
  h_ne_bot := fun i x ↦ by
    fin_cases i <;> [exact ne_bot_of_le_ne_bot (EReal.coe_ne_bot 0) (hh₀_nn x);
      exact EReal.coe_ne_bot _]
  h_proper := fun i ↦ by fin_cases i <;> [exact hh₀_prop; exact ⟨0, EReal.coe_ne_top _⟩]
  h_lsc := fun i ↦ by
    fin_cases i <;> [exact hh₀_lsc; exact VariationalAnalysis.lowerSemicontinuous_coe_of_continuous
      (lipschitzWith_mul_norm C_h).continuous]
  hLast_convex := convexOn_mul_norm C_h, f_smooth := fun _ ↦ hasLipschitzGrad_zero_fn
  fLast_lip := LipschitzWith.const' 0, hLast_lip := lipschitzWith_mul_norm C_h
  aLast_surj := (bijective_toEuclideanLin_one 1).2
  penalized_bddBelow := fun βBar hβBar ↦ ⟨0, fun x ↦ by
    rw [Fin.sum_univ_two]
    have h0 : (0 : EReal) ≤ ((0 : ℝ) : EReal) + h₀ (x.ofLp 0) := by
      rw [EReal.coe_zero, zero_add]; exact hh₀_nn (x.ofLp 0)
    have h1 : (0 : EReal) ≤ ((0 : ℝ) : EReal) + (((C_h : ℝ) * ‖x.ofLp 1‖ : ℝ) : EReal) := by
      rw [EReal.coe_zero, zero_add, EReal.coe_nonneg]; positivity
    exact add_nonneg (add_nonneg h0 h1) (EReal.coe_nonneg.2 (by positivity))⟩
  prox_nonempty := fun i x μ hμ ↦ by
    fin_cases i <;> [exact (prox_nonempty_and_bounded_of_bddBelow hh₀_nn hh₀_prop hh₀_lsc).1 x μ hμ;
      exact (mul_norm_prox C_h).1 x μ hμ]
  obj_coercive := fun M ↦ by
    have hCh_pos : (0 : ℝ) < C_h := NNReal.coe_pos.2 hCh
    obtain ⟨R₀, hR₀_nn, hR₀⟩ := hh₀_coer M
    refine ⟨max R₀ (max 0 M / C_h), le_max_of_le_left hR₀_nn, fun x hx i ↦ ?_⟩
    rw [Fin.sum_univ_two] at hx
    simp only [↓reduceIte, Fin.isValue, Fin.one_eq_zero_iff, EReal.coe_zero, zero_add] at hx
    have h1_nn : (0 : EReal) ≤ (((C_h : ℝ) * ‖x.ofLp 1‖ : ℝ) : EReal) :=
      EReal.coe_nonneg.2 (by positivity)
    fin_cases i
    · exact (hR₀ _ ((le_add_of_nonneg_right h1_nn).trans hx)).trans (le_max_left _ _)
    · have hle1 : (((C_h : ℝ) * ‖x.ofLp 1‖ : ℝ) : EReal) ≤ (M : EReal) :=
        (le_add_of_nonneg_left (hh₀_nn (x.ofLp 0))).trans hx
      rw [EReal.coe_le_coe_iff] at hle1
      exact ((le_div_iff₀' hCh_pos).2 (hle1.trans (le_max_right 0 M))).trans (le_max_right _ _)
  prox_bounded := fun i R μ hR hμ ↦ by
    fin_cases i <;>
      [exact (prox_nonempty_and_bounded_of_bddBelow hh₀_nn hh₀_prop hh₀_lsc).2 R μ hR hμ;
       exact (mul_norm_prox C_h).2 R μ hR hμ] }

private lemma mkTwoBlock1D_spectral (a₀ : ℝ) (b : EuclideanSpace ℝ (Fin 1))
    (h₀ : EuclideanSpace ℝ (Fin 1) → EReal)
    (hh₀_nn : ∀ u, ((0 : ℝ) : EReal) ≤ h₀ u) (hh₀_prop : ∃ u₀, h₀ u₀ ≠ ⊤)
    (hh₀_lsc : LowerSemicontinuous h₀)
    (hh₀_coer : ∀ M : ℝ, ∃ R₀ : ℝ, 0 ≤ R₀ ∧ ∀ u, h₀ u ≤ (M : EReal) → ‖u‖ ≤ R₀)
    (C_h : ℝ≥0) (hCh : 0 < C_h) :
    let P := mkTwoBlock1D a₀ b h₀ hh₀_nn hh₀_prop hh₀_lsc hh₀_coer C_h hCh
    P.lamDown = 1 ∧ P.lamUp = 1 ∧ P.condNum = 1 ∧ ConditionBI P ∧ ConditionSU P := by
  intro P; have hA1 : P.A P.lastIdx = (1 : Matrix (Fin 1) (Fin 1) ℝ) := rfl
  have hgram : P.gramOuter = (1 : Matrix (Fin 1) (Fin 1) ℝ) := by
    rw [P.gramOuter_def, hA1, Matrix.transpose_one, mul_one]
  have hmin_ge : 1 ≤ P.lamDown := by
    rw [P.lamDown_def]; exact P.isSymm_gramOuter.le_minEigenvalue_of_forall_dotProduct_le fun c ↦ by
      rw [hgram, Matrix.one_mulVec, one_mul]
  have hmax_le : P.lamUp ≤ 1 := by
    rw [P.lamUp_def]; exact P.isSymm_gramOuter.maxEigenvalue_le_of_forall_le_dotProduct fun c ↦ by
      rw [hgram, Matrix.one_mulVec, one_mul]
  have hmin_eq : P.lamDown = 1 := le_antisymm (P.lamDown_le_lamUp.trans hmax_le) hmin_ge
  have hmax_eq : P.lamUp = 1 := le_antisymm hmax_le (hmin_ge.trans P.lamDown_le_lamUp)
  have hcond : P.condNum = 1 := by rw [P.condNum_def, hmax_eq, hmin_eq, div_one]
  exact ⟨hmin_eq, hmax_eq, hcond,
    conditionBI_iff.mpr ⟨bijective_toEuclideanLin_one 1, by rw [hcond]; norm_num⟩, P.conditionSU⟩

/-! ### Counterexample 1: Missing Square on `C_h` in the Base Potential -/

/-- Counterexample to the unadjusted potential in the sufficient-decrease lemma when `(1 / 2) * C_h`
appears in place of `(1 / 2) * C_h ^ 2`: there exist a two-block problem `P : Problem` satisfying
both `ConditionBI P` and `ConditionSU P` (with `∀ i, P.A i ≠ 0`) and a trajectory
`run : IpdsAdmmRun P (choiceSU P)` along which, for every `ε₂ : ℝ` and every `t ≥ 1`, the
unadjusted sufficient-decrease inequality fails strictly while `run.sufficient_decrease` holds. -/
theorem errata1_unrepaired_sufficient_decrease_false :
    ∃ (P : Problem) (run : IpdsAdmmRun P (choiceSU P)),
      ConditionBI P ∧ ConditionSU P ∧ (∀ i, P.A i ≠ 0) ∧ (choiceSU P).IsAdmissible ∧
      ∀ (ε₂ : ℝ) {t : ℕ}, 1 ≤ t →
        let thetaUnrep : ℕ → ℝ := fun k ↦ P.augLagReal (run.x k) (run.z k) (run.β k) (run.μNN k) +
          (1 / 2 : ℝ) * (P.C_h : ℝ) * run.μ k
        ¬ (run.stepEnergy ε₂ t + thetaUnrep (t + 1) - thetaUnrep t ≤
            (1 / 2 - (choiceSU P).θ₂ + ε₂) * P.blockLip (run.β t) P.lastIdx *
                ‖(run.x (t + 1)).ofLp P.lastIdx - (run.x t).ofLp P.lastIdx‖ ^ 2 +
              (omegaConst (choiceSU P).ξ (choiceSU P).σ / ((choiceSU P).σ * run.β t)) *
                ‖run.z (t + 1) - run.z t‖ ^ 2) := by
  have hh₀_coer := charIndicator_bdd_coer (S := {(0 : EuclideanSpace ℝ (Fin 1))}) le_rfl
    (fun u hu ↦ by rw [Set.mem_singleton_iff.mp hu, norm_zero])
  let P := mkTwoBlock1D 1 ((100 : ℝ) • e1D)
    (VariationalAnalysis.charIndicator {(0 : EuclideanSpace ℝ (Fin 1))})
    (VariationalAnalysis.charIndicator_nonneg _) ⟨0, by simp⟩
    (VariationalAnalysis.lowerSemicontinuous_charIndicator_iff.2 isClosed_singleton)
    hh₀_coer 4 (by norm_num)
  obtain ⟨_, hlamUp, hcond, hBI, hSU⟩ := mkTwoBlock1D_spectral 1 ((100 : ℝ) • e1D)
    (VariationalAnalysis.charIndicator {(0 : EuclideanSpace ℝ (Fin 1))})
    (VariationalAnalysis.charIndicator_nonneg _) ⟨0, by simp⟩
    (VariationalAnalysis.lowerSemicontinuous_charIndicator_iff.2 isClosed_singleton)
    hh₀_coer 4 (by norm_num)
  have hAi : ∀ i : Fin 2, P.A i = 1 := fun i ↦ by
    change (if i = 0 then (1 : ℝ) • (1 : Matrix (Fin 1) (Fin 1) ℝ) else 1) = 1
    rw [one_smul, ite_self]
  have hAne : ∀ i : Fin P.n, P.A i ≠ 0 := fun i h0 ↦ by
    rw [hAi i] at h0; exact one_ne_zero (congrFun (congrFun h0 0) 0)
  have hp : (choiceSU P).IsAdmissible := choiceSU_isAdmissible P
  let params := choiceSU P
  have hξ_val : params.ξ = 1 / 100 := by rw [choiceSU_ξ, hcond, div_one]
  have hδ_val : params.δ = 1 / 100 := by rw [choiceSU_δ, hcond, div_one]
  let xFix : PrimalSpace P.n P.d :=
    WithLp.toLp 2 fun i : Fin 2 ↦ if i = 0 then 0 else (100 : ℝ) • e1D
  let zFix : EuclideanSpace ℝ (Fin P.m) := (-4 : ℝ) • e1D
  have hres_fix : P.linResidual xFix = 0 := by
    rw [P.linResidual_def, Fin.sum_univ_two, hAi 0, hAi 1]
    change matCLM (1 : Matrix (Fin 1) (Fin 1) ℝ) 0 +
      matCLM (1 : Matrix (Fin 1) (Fin 1) ℝ) ((100 : ℝ) • e1D) - (100 : ℝ) • e1D = 0
    rw [map_zero, zero_add, matCLM_apply, toEuclideanLin_one_apply, sub_self]
  have hpref_fix : ∀ i : Fin P.n, P.prefixUpdated xFix xFix i = xFix := fun i ↦ by
    ext j k; rw [P.prefixUpdated_ofLp, ite_self]
  have hgrad_last : ∀ βt : ℝ, P.cyclicGrad xFix xFix zFix βt P.lastIdx = (-4 : ℝ) • e1D :=
    fun βt ↦ by rw [P.cyclicGrad_def, hpref_fix, P.blockGrad_def, hres_fix, smul_zero, add_zero,
      hAi P.lastIdx, Matrix.transpose_one, matCLM_apply, toEuclideanLin_one_apply,
      gradient_zero_fn, zero_add]
  let breveSeq : ℕ → EuclideanSpace ℝ (Fin 1) := fun
    | 0 => 0
    | t + 1 => ((100 : ℝ) - 4 * smoothingSeq P.lamUp params.δ 1000 params.ξ params.p t) • e1D
  have hstep_calc : ∀ t : ℕ,
      let βt := penaltySeq 1000 params.ξ params.p t
      let μt := smoothingSeq P.lamUp params.δ 1000 params.ξ params.p t
      let ρt := params.θ₂ * P.blockLip βt P.lastIdx
      let ct := xFix.ofLp P.lastIdx - ρt⁻¹ • P.cyclicGrad xFix xFix zFix βt P.lastIdx
      (breveSeq (t + 1) = VariationalAnalysis.proximalOp (fun v ↦ (P.hLast v : EReal))
        (Real.toNNReal μt + (Real.toNNReal ρt)⁻¹) ct ∧
      xFix.ofLp P.lastIdx = (1 / (1 + μt * ρt)) • (breveSeq (t + 1) + (μt * ρt) • ct)) ∧
      μt ≤ 1 / 10 := fun t ↦ by
    dsimp only [breveSeq]; set βt := penaltySeq 1000 params.ξ params.p t
    set μt := smoothingSeq P.lamUp params.δ 1000 params.ξ params.p t
    set ρt := params.θ₂ * P.blockLip βt P.lastIdx
    have hβt_def : penaltySeq 1000 params.ξ params.p t = βt := rfl
    have hβt_ge : 1000 ≤ βt := penaltySeq_ge_initial (by norm_num) (by rw [hξ_val]; norm_num) t
    have hβt_pos : 0 < βt := by linarith
    have hμt_eq : μt = 100 / βt := by
      dsimp only [μt]; rw [smoothingSeq_def, hβt_def, hlamUp, hδ_val]; field_simp [hβt_pos.ne']
    have hμt_pos : 0 < μt := by rw [hμt_eq]; positivity
    have hμt_le : μt ≤ 1 / 10 := by rw [hμt_eq, div_le_div_iff₀ hβt_pos (by norm_num)]; linarith
    have hρt_pos : 0 < ρt := by
      have hρt_eq : ρt = (3 / 2 : ℝ) * βt := by
        dsimp only [ρt]; rw [choiceSU_θ₂, P.blockLip_lastIdx, hlamUp]
        change (3 / 2 : ℝ) * (0 + βt * 1) = (3 / 2 : ℝ) * βt; ring
      rw [hρt_eq]; positivity
    have hct_eq : xFix.ofLp P.lastIdx - ρt⁻¹ • P.cyclicGrad xFix xFix zFix βt P.lastIdx =
        (100 + 4 * ρt⁻¹) • e1D := by
      rw [hgrad_last]; change (100 : ℝ) • e1D - ρt⁻¹ • ((-4 : ℝ) • e1D) = _
      rw [smul_smul, ← sub_smul]; congr 1; ring
    set τ : ℝ≥0 := Real.toNNReal μt + (Real.toNNReal ρt)⁻¹
    have hτ_coe : (τ : ℝ) = μt + ρt⁻¹ := by
      dsimp only [τ]; rw [NNReal.coe_add, NNReal.coe_inv, Real.coe_toNNReal μt hμt_pos.le,
        Real.coe_toNNReal ρt hρt_pos.le]
    have hτ_pos : 0 < τ := lt_of_lt_of_le (Real.toNNReal_pos.2 hμt_pos) le_self_add
    have hlt_r : (τ : ℝ) * (4 : ℝ≥0) < 100 + 4 * ρt⁻¹ := by rw [hτ_coe]; push_cast; linarith
    refine ⟨?_, hμt_le⟩; rw [hct_eq]
    change (100 - 4 * μt) • e1D = VariationalAnalysis.proximalOp
        (fun z ↦ ((((4 : ℝ≥0) : ℝ) * ‖z‖ : ℝ) : EReal)) τ ((100 + 4 * ρt⁻¹) • e1D) ∧
      (100 : ℝ) • e1D = (1 / (1 + μt * ρt)) • ((100 - 4 * μt) • e1D +
        (μt * ρt) • ((100 + 4 * ρt⁻¹) • e1D))
    rw [proximalOp_mul_norm_unit (C := 4) (by norm_num) hτ_pos norm_e1D hlt_r, hτ_coe]
    refine ⟨by congr 1; push_cast; ring, ?_⟩; rw [smul_smul, ← add_smul, smul_smul]; congr 1
    have hden_pos : 0 < 1 + μt * ρt := by positivity
    field_simp [hρt_pos.ne', hden_pos.ne']; ring
  let run : IpdsAdmmRun P params := {
    β₀ := 1000, β₀_pos := by norm_num, β₀_ge := by change (0 : ℝ) / _ ≤ 1000; norm_num
    x := fun _ ↦ xFix, xBreve := breveSeq, z := fun _ ↦ zFix
    step_init := fun t i hi ↦ by
      have hi0 : i = 0 := Finset.mem_singleton.mp (initBlocks_two ▸ hi)
      subst hi0; refine isMinOn_univ_iff.2 fun y ↦ ?_
      have hx0 : xFix.ofLp 0 = 0 := rfl; rw [hx0]
      by_cases hy0 : y = 0
      · subst hy0; exact le_rfl
      · change _ ≤ VariationalAnalysis.charIndicator {(0 : EuclideanSpace ℝ (Fin 1))} y + _
        rw [VariationalAnalysis.charIndicator_of_notMem (Set.mem_singleton_iff.not.mpr hy0),
          EReal.top_add_of_ne_bot (EReal.coe_ne_bot _)]; exact le_top
    step_breve := fun t ↦ (hstep_calc t).1.1, step_last := fun t ↦ (hstep_calc t).1.2
    step_dual := fun _ ↦ by rw [hres_fix, smul_zero, add_zero] }
  refine ⟨P, run, hBI, hSU, hAne, hp, fun ε₂ t _ ↦ ?_⟩; dsimp only
  have hstep_zero : run.stepEnergy ε₂ t = 0 := by
    rw [run.stepEnergy_def, initBlocks_two, Finset.sum_singleton]
    change _ * (_ * ‖xFix.ofLp 0 - xFix.ofLp 0‖ ^ 2) +
      _ * ‖xFix.ofLp P.lastIdx - xFix.ofLp P.lastIdx‖ ^ 2 + _ * ‖zFix - zFix‖ ^ 2 = 0; simp
  have hrhs_zero : (1 / 2 - params.θ₂ + ε₂) * P.blockLip (run.β t) P.lastIdx *
      ‖(run.x (t + 1)).ofLp P.lastIdx - (run.x t).ofLp P.lastIdx‖ ^ 2 +
      (omegaConst params.ξ params.σ / (params.σ * run.β t)) *
        ‖run.z (t + 1) - run.z t‖ ^ 2 = 0 := by
    change _ * ‖xFix.ofLp P.lastIdx - xFix.ofLp P.lastIdx‖ ^ 2 + _ * ‖zFix - zFix‖ ^ 2 = 0; simp
  have hlag_eval : ∀ k : ℕ,
      P.augLagReal (run.x k) (run.z k) (run.β k) (run.μNN k) = 400 - 8 * run.μ k := fun k ↦ by
    rw [P.augLagReal_def, initBlocks_two, Finset.sum_singleton]
    have hsm0 : P.augSmooth xFix zFix (run.β k) = 0 := by
      rw [P.augSmooth_def, Fin.sum_univ_two, hres_fix, inner_zero_left, norm_zero]
      change (0 : ℝ) + 0 + 0 + (run.β k / 2) * 0 ^ 2 = 0; ring
    change moreauEnv (fun z ↦ ((4 : ℝ≥0) : ℝ) * ‖z‖) (run.μNN k) ((100 : ℝ) • e1D) +
      (VariationalAnalysis.charIndicator {(0 : EuclideanSpace ℝ (Fin 1))} 0).toReal +
      P.augSmooth xFix zFix (run.β k) = 400 - 8 * run.μ k
    rw [VariationalAnalysis.charIndicator_of_mem (Set.mem_singleton 0), EReal.toReal_zero,
      hsm0, add_zero, add_zero]
    have hμk_le : run.μ k ≤ 1 / 10 := by rw [run.μ_def]; exact (hstep_calc k).2
    have hμNN_coe : (run.μNN k : ℝ) = run.μ k := run.coe_μNN hp k
    have hlt_k : (run.μNN k : ℝ) * (4 : ℝ≥0) < 100 := by rw [hμNN_coe]; push_cast; linarith
    rw [moreauEnv_mul_norm_unit (C := 4) (by norm_num) (run.μNN_pos hp k) norm_e1D hlt_k,
      hμNN_coe]; push_cast; ring
  have hμ_strict : run.μ (t + 1) < run.μ t := by
    rw [run.μ_def, run.μ_def]
    rcases StepRule.isAdmissible_iff.mp hp with ⟨hp_mem, hξ_pos, hδ_pos, _⟩
    exact smoothingSeq_strictAnti P.lamUp_pos hδ_pos run.β₀_pos hξ_pos hp_mem.1 (Nat.lt_succ_self t)
  rw [hstep_zero, hrhs_zero, hlag_eval (t + 1), hlag_eval t]
  change ¬ (0 + (400 - 8 * run.μ (t + 1) + 1 / 2 * ((4 : ℝ≥0) : ℝ) * run.μ (t + 1)) -
      (400 - 8 * run.μ t + 1 / 2 * ((4 : ℝ≥0) : ℝ) * run.μ t) ≤ 0)
  push_cast; intro hle; linarith

/-! ### Counterexample 2: Negative `qPaper` under Admissible `choiceBI` Parameters -/

private noncomputable abbrev problemBI2D : Problem := {
  n := 2, m := 2, d := fun _ ↦ 2, b := 0, f := fun _ _ ↦ 0, L := fun _ ↦ 0, C_f := 0, C_h := 1
  A := fun i ↦ if i = 0 then 1 else Matrix.diagonal ![1, Real.sqrt (3 / 2)]
  h := fun _ u ↦ (((1 : ℝ≥0) * ‖u‖ : ℝ) : EReal), hLast := fun u ↦ (1 : ℝ≥0) * ‖u‖
  h_last := fun _ ↦ rfl, h_ne_bot := fun _ _ ↦ EReal.coe_ne_bot _
  h_proper := fun _ ↦ ⟨0, EReal.coe_ne_top _⟩
  h_lsc := fun _ ↦ VariationalAnalysis.lowerSemicontinuous_coe_of_continuous
    (lipschitzWith_mul_norm (E := EuclideanSpace ℝ (Fin 2)) 1).continuous
  hLast_convex := convexOn_mul_norm 1, f_smooth := fun _ ↦ hasLipschitzGrad_zero_fn
  fLast_lip := LipschitzWith.const' 0, hLast_lip := lipschitzWith_mul_norm 1
  aLast_surj := fun y ↦ by
    have hsq_ne : Real.sqrt (3 / 2) ≠ 0 := (Real.sqrt_pos.2 (by norm_num)).ne'
    refine ⟨WithLp.toLp 2 ![y.ofLp 0, y.ofLp 1 / Real.sqrt (3 / 2)], ?_⟩; ext j
    change ((Matrix.diagonal ![1, Real.sqrt (3 / 2)]) *ᵥ
      ![y.ofLp 0, y.ofLp 1 / Real.sqrt (3 / 2)]) j = y.ofLp j
    rw [Matrix.mulVec_diagonal]; fin_cases j <;> [simp; exact mul_div_cancel₀ (y.ofLp 1) hsq_ne]
  penalized_bddBelow := fun βBar hβBar ↦ ⟨0, fun x ↦ by
    rw [Fin.sum_univ_two]; simp only [EReal.coe_zero, zero_add, NNReal.coe_one, one_mul]
    rw [← EReal.coe_add, ← EReal.coe_add, EReal.coe_nonneg]; positivity⟩
  prox_nonempty := fun _ ↦ (mul_norm_prox 1).1
  obj_coercive := fun M ↦ ⟨max 0 M, le_max_left 0 M, fun x hx i ↦ by
    rw [Fin.sum_univ_two] at hx
    simp only [EReal.coe_zero, zero_add, NNReal.coe_one, one_mul, ← EReal.coe_add,
      EReal.coe_le_coe_iff] at hx
    have hM : ‖x.ofLp 0‖ + ‖x.ofLp 1‖ ≤ max 0 M := hx.trans (le_max_right 0 M)
    fin_cases i
    · change ‖x.ofLp 0‖ ≤ max 0 M; linarith [norm_nonneg (x.ofLp 1)]
    · change ‖x.ofLp 1‖ ≤ max 0 M; linarith [norm_nonneg (x.ofLp 0)]⟩
  prox_bounded := fun _ ↦ (mul_norm_prox 1).2 }

/-- Counterexample to the one-sided spectral-norm formula `‖H^t‖ ≤ β^t * λ_up * qPaper` under the
bijective parameter rule: there exist `P : Problem` satisfying `ConditionBI P` (`∀ i, P.A i ≠ 0`),
admissible `ξ > 0`, `δ ∈ (0, (1 / 3) * (2 / P.condNum - 1))`, and `σ ∈ [1, 2)` for
`params = choiceBI P ξ δ σ`, and `run : IpdsAdmmRun P params` where `qPaper P params < 0`,
`0 < ‖run.hOp t‖`, and `¬ (‖run.hOp t‖ ≤ run.β t * P.lamUp * qPaper P params)` for every `t : ℕ`. -/
theorem errata2_unrepaired_hOp_bound_false :
    ∃ (P : Problem) (ξ δ σ : ℝ) (run : IpdsAdmmRun P (choiceBI P ξ δ σ)),
      ConditionBI P ∧ (∀ i, P.A i ≠ 0) ∧ 0 < ξ ∧
      δ ∈ Set.Ioo (0 : ℝ) ((1 / 3 : ℝ) * (2 / P.condNum - 1)) ∧ σ ∈ Set.Ico (1 : ℝ) 2 ∧
      (choiceBI P ξ δ σ).IsAdmissible ∧ qPaper P (choiceBI P ξ δ σ) < 0 ∧
      ∀ t : ℕ, 0 < ‖run.hOp t‖ ∧
        ¬ (‖run.hOp t‖ ≤ run.β t * P.lamUp * qPaper P (choiceBI P ξ δ σ)) := by
  let P := problemBI2D
  have hA1 : P.A P.lastIdx = Matrix.diagonal ![1, Real.sqrt (3 / 2)] := rfl
  have hgram_diag : Matrix.diagonal ![1, Real.sqrt (3 / 2)] *
      Matrix.diagonal ![1, Real.sqrt (3 / 2)] = Matrix.diagonal ![(1 : ℝ), 3 / 2] := by
    rw [Matrix.diagonal_mul_diagonal]; congr 1; ext i; fin_cases i
    · simp
    · change Real.sqrt (3 / 2) * Real.sqrt (3 / 2) = 3 / 2; exact Real.mul_self_sqrt (by norm_num)
  have hgramOuter : P.gramOuter = Matrix.diagonal ![(1 : ℝ), 3 / 2] := by
    rw [P.gramOuter_def, hA1, Matrix.diagonal_transpose, hgram_diag]
  have hgramInner : P.gramInner = Matrix.diagonal ![(1 : ℝ), 3 / 2] := by
    rw [P.gramInner_def, hA1, Matrix.diagonal_transpose, hgram_diag]
  have hquad : ∀ c : Fin 2 → ℝ,
      dotProduct c (P.gramOuter *ᵥ c) = c 0 ^ 2 + (3 / 2 : ℝ) * c 1 ^ 2 := fun c ↦ by
    rw [hgramOuter]
    have hm0 : (Matrix.diagonal ![(1 : ℝ), 3 / 2] *ᵥ c) 0 = c 0 := by
      rw [Matrix.mulVec_diagonal]; simp
    have hm1 : (Matrix.diagonal ![(1 : ℝ), 3 / 2] *ᵥ c) 1 = (3 / 2 : ℝ) * c 1 := by
      rw [Matrix.mulVec_diagonal]; simp
    change ∑ i : Fin 2, c i * (Matrix.diagonal ![(1 : ℝ), 3 / 2] *ᵥ c) i = _
    rw [Fin.sum_univ_two, hm0, hm1]; ring
  have hdot_norm : ∀ c : Fin 2 → ℝ, dotProduct c c = c 0 ^ 2 + c 1 ^ 2 := fun c ↦ by
    change ∑ i : Fin 2, c i * c i = _; rw [Fin.sum_univ_two]; ring
  have hlamDown : P.lamDown = 1 := le_antisymm
    (by rw [P.lamDown_def]
        have hv : (![(1 : ℝ), 0] : Fin 2 → ℝ) ≠ 0 := fun h0 ↦ by simpa using congrFun h0 0
        have heig : P.gramOuter *ᵥ ![(1 : ℝ), 0] = (1 : ℝ) • ![(1 : ℝ), 0] := by
          rw [hgramOuter]; ext j; rw [Matrix.mulVec_diagonal]; fin_cases j <;> simp
        exact (P.isSymm_gramOuter.eigenvalue_mem_Icc_of_mulVec_eq_smul hv heig).1)
    (by rw [P.lamDown_def]
        exact P.isSymm_gramOuter.le_minEigenvalue_of_forall_dotProduct_le fun c ↦ by
          rw [hquad c, hdot_norm c]; nlinarith [sq_nonneg (c 1)])
  have hlamUp : P.lamUp = 3 / 2 := le_antisymm
    (by rw [P.lamUp_def]
        exact P.isSymm_gramOuter.maxEigenvalue_le_of_forall_le_dotProduct fun c ↦ by
          rw [hquad c, hdot_norm c]; nlinarith [sq_nonneg (c 0)])
    (by rw [P.lamUp_def]
        have hv : (![(0 : ℝ), 1] : Fin 2 → ℝ) ≠ 0 := fun h0 ↦ by simpa using congrFun h0 1
        have heig : P.gramOuter *ᵥ ![(0 : ℝ), 1] = (3 / 2 : ℝ) • ![(0 : ℝ), 1] := by
          rw [hgramOuter]; ext j; rw [Matrix.mulVec_diagonal]; fin_cases j <;> simp
        exact (P.isSymm_gramOuter.eigenvalue_mem_Icc_of_mulVec_eq_smul hv heig).2)
  have hcond : P.condNum = 3 / 2 := by rw [P.condNum_def, hlamUp, hlamDown, div_one]
  have hbij : Function.Bijective (Matrix.toEuclideanLin (P.A P.lastIdx)) := ⟨fun u v huv ↦ by
    have hsq_ne : Real.sqrt (3 / 2) ≠ 0 := (Real.sqrt_pos.2 (by norm_num)).ne'
    ext j; have hj := congrFun (congrArg WithLp.ofLp huv) j
    change ((Matrix.diagonal ![1, Real.sqrt (3 / 2)]) *ᵥ u.ofLp) j =
      ((Matrix.diagonal ![1, Real.sqrt (3 / 2)]) *ᵥ v.ofLp) j at hj
    rw [Matrix.mulVec_diagonal, Matrix.mulVec_diagonal] at hj
    fin_cases j <;> [simpa using hj; exact mul_left_cancel₀ hsq_ne hj], P.aLast_surj⟩
  have hBI : ConditionBI P := conditionBI_iff.mpr ⟨hbij, by rw [hcond]; norm_num⟩
  have hlamDownPrime : P.lamDownPrime = 1 := hBI.lamDown_eq_lamDownPrime.symm.trans hlamDown
  have hAne : ∀ i : Fin P.n, P.A i ≠ 0 := fun i h0 ↦ by
    fin_cases i <;> exact one_ne_zero (congrFun (congrFun h0 0) 0)
  have hδ : (1 / 12 : ℝ) ∈ Set.Ioo (0 : ℝ) ((1 / 3 : ℝ) * (2 / P.condNum - 1)) := by
    rw [hcond]; constructor <;> norm_num
  have hσ : (1 : ℝ) ∈ Set.Ico (1 : ℝ) 2 := ⟨le_rfl, by norm_num⟩
  have hp : (choiceBI P 1 (1 / 12) 1).IsAdmissible := choiceBI_isAdmissible hBI zero_lt_one hδ hσ
  have hθ₂_val : (choiceBI P 1 (1 / 12) 1).θ₂ = 471 / 845 := by
    rw [choiceBI_θ₂, biThetaBar_def, biVarpi_def, omegaConst_def, sigma1_one, hcond]; norm_num
  have hq_neg : qPaper P (choiceBI P 1 (1 / 12) 1) < 0 := by
    rw [qPaper_def, hθ₂_val, choiceBI_δ, hlamDownPrime, hlamUp]; norm_num
  obtain ⟨run, -, -, -⟩ := exists_ipdsAdmmRun P (choiceBI P 1 (1 / 12) 1) hp zero_lt_one
    (by change (0 : ℝ) / _ ≤ 1; norm_num) 0 0
  refine ⟨P, 1, 1 / 12, 1, run, hBI, hAne, zero_lt_one, hδ, hσ, hp, hq_neg, fun t ↦ ?_⟩
  have hβ_pos : 0 < run.β t := run.β_pos hp t
  have hrhs_neg : run.β t * P.lamUp * qPaper P (choiceBI P 1 (1 / 12) 1) < 0 :=
    mul_neg_of_pos_of_neg (mul_pos hβ_pos P.lamUp_pos) hq_neg
  let e₂ : EuclideanSpace ℝ (Fin 2) := EuclideanSpace.single 1 1
  have he₂_norm : ‖e₂‖ = 1 := by simp [e₂]
  have hgram_e₂ : matCLM P.gramInner e₂ = (3 / 2 : ℝ) • e₂ := by
    rw [matCLM_apply, hgramInner]; ext j
    change ((Matrix.diagonal ![(1 : ℝ), 3 / 2]) *ᵥ e₂.ofLp) j = ((3 / 2 : ℝ) • e₂).ofLp j
    rw [Matrix.mulVec_diagonal]; fin_cases j <;> simp [e₂]
  have hhOp_e₂ : run.hOp t e₂ = ((-561 / 845 : ℝ) * run.β t) • e₂ := by
    rw [run.hOp_def, sub_apply, smul_apply, smul_apply, ContinuousLinearMap.id_apply,
      P.blockLip_lastIdx, hlamUp, hθ₂_val, hgram_e₂]
    change ((471 / 845 : ℝ) * (0 + run.β t * (3 / 2))) • e₂ - run.β t • ((3 / 2 : ℝ) • e₂) = _
    rw [smul_smul, ← sub_smul]; congr 1; ring
  have hhOp_pos : 0 < ‖run.hOp t‖ := by
    have hle := (run.hOp t).le_opNorm e₂
    rw [he₂_norm, mul_one, hhOp_e₂, norm_smul, he₂_norm, mul_one, Real.norm_eq_abs,
      abs_mul, abs_of_pos hβ_pos, show |(-561 / 845 : ℝ)| = 561 / 845 by norm_num] at hle
    linarith [show 0 < (561 / 845 : ℝ) * run.β t by positivity]
  exact ⟨hhOp_pos, fun hle ↦ by linarith⟩

/-! ### Counterexample 3: Negative `c_3` and `c_6` without Absolute Values under `choiceSU` -/

/-- Counterexample to the unsigned `(1 - 1 / σ)` coefficients in the critical-point subgradient
bounds under `choiceSU`: there exist `P : Problem` satisfying both `ConditionBI P` and
`ConditionSU P` (`∀ i, P.A i ≠ 0`) and `run : IpdsAdmmRun P (choiceSU P)` such that at `t = 0`,
every block stationarity set at `(run.approxPoint 1, run.z 1)` is nonempty, both stationarity
distances are positive, and both bounds fail without `|1 - 1 / σ|` (for every `q : ℝ`). -/
theorem errata3_unrepaired_crit_c3_false :
    ∃ (P : Problem) (run : IpdsAdmmRun P (choiceSU P)),
      ConditionBI P ∧ ConditionSU P ∧ (∀ i, P.A i ≠ 0) ∧ (choiceSU P).IsAdmissible ∧
      (∀ i : Fin P.n, (P.stationaritySet (run.approxPoint 1) (run.z 1) i).Nonempty) ∧
      0 < Metric.infDist 0 (P.stationaritySet (run.approxPoint 1) (run.z 1) P.lastIdx) ∧
      0 < (∑ i ∈ initBlocks P.n,
        Metric.infDist 0 (P.stationaritySet (run.approxPoint 1) (run.z 1) i)) ∧
      (∀ q : ℝ,
        let c3 := (1 - 1 / (choiceSU P).σ) * P.aUp
        let c4 := q * P.lamUp + P.L P.lastIdx / run.β₀
        let c5 := P.L P.lastIdx * (P.C_h : ℝ) / ((choiceSU P).δ * P.lamUp)
        ¬ (Metric.infDist 0 (P.stationaritySet (run.approxPoint 1) (run.z 1) P.lastIdx) ≤
            c3 * ‖run.z 1 - run.z 0‖ + c4 * ‖run.β 0 • (run.x 1 - run.x 0)‖ + c5 * (run.β 0)⁻¹)) ∧
      (let c6 := (1 - 1 / (choiceSU P).σ) * P.aUp * ((P.n : ℝ) - 1)
       let c7 := P.lBar * Real.sqrt ((P.n : ℝ) - 1) / run.β₀ +
         (choiceSU P).θ₁ * (P.lBar / run.β₀ + P.aUp ^ 2) + P.aUp ^ 2 * ((P.n : ℝ) - 1)
       ¬ (∑ i ∈ initBlocks P.n,
            Metric.infDist 0 (P.stationaritySet (run.approxPoint 1) (run.z 1) i) ≤
          c6 * ‖run.z 1 - run.z 0‖ + c7 * ‖run.β 0 • (run.x 1 - run.x 0)‖)) := by
  have hh₀_nn : ∀ u : EuclideanSpace ℝ (Fin 1),
      ((0 : ℝ) : EReal) ≤ (((1 : ℝ≥0) * ‖u‖ : ℝ) : EReal) :=
    fun _ ↦ EReal.coe_nonneg.2 (by positivity)
  have hh₀_lsc : LowerSemicontinuous
      (fun u : EuclideanSpace ℝ (Fin 1) ↦ (((1 : ℝ≥0) * ‖u‖ : ℝ) : EReal)) :=
    VariationalAnalysis.lowerSemicontinuous_coe_of_continuous
      (lipschitzWith_mul_norm (E := EuclideanSpace ℝ (Fin 1)) 1).continuous
  have hh₀_coer : ∀ M : ℝ, ∃ R₀ : ℝ, 0 ≤ R₀ ∧ ∀ u : EuclideanSpace ℝ (Fin 1),
      (((1 : ℝ≥0) * ‖u‖ : ℝ) : EReal) ≤ (M : EReal) → ‖u‖ ≤ R₀ := fun M ↦
    ⟨max 0 M, le_max_left 0 M, fun u hu ↦ by
      rw [NNReal.coe_one, one_mul, EReal.coe_le_coe_iff] at hu; exact hu.trans (le_max_right 0 M)⟩
  let P := mkTwoBlock1D 1 ((-1 : ℝ) • e1D) (fun u ↦ (((1 : ℝ≥0) * ‖u‖ : ℝ) : EReal))
    hh₀_nn ⟨0, EReal.coe_ne_top _⟩ hh₀_lsc hh₀_coer 1 zero_lt_one
  obtain ⟨_, hlamUp, hcond, hBI, hSU⟩ := mkTwoBlock1D_spectral 1 ((-1 : ℝ) • e1D)
    (fun u ↦ (((1 : ℝ≥0) * ‖u‖ : ℝ) : EReal)) hh₀_nn ⟨0, EReal.coe_ne_top _⟩
    hh₀_lsc hh₀_coer 1 zero_lt_one
  have hAi_eq : ∀ i : Fin 2, P.A i = (1 : Matrix (Fin 1) (Fin 1) ℝ) := fun i ↦ by
    change (if i = 0 then (1 : ℝ) • (1 : Matrix (Fin 1) (Fin 1) ℝ) else 1) = 1
    rw [one_smul, ite_self]
  have hAne : ∀ i : Fin P.n, P.A i ≠ 0 := fun i h0 ↦ by
    rw [hAi_eq i] at h0; exact one_ne_zero (congrFun (congrFun h0 0) 0)
  have hp : (choiceSU P).IsAdmissible := choiceSU_isAdmissible P
  obtain ⟨run, hβ₀_eq, hx0_eq, hz0_eq⟩ := exists_ipdsAdmmRun P (choiceSU P) hp
    (by norm_num : (0 : ℝ) < 10) (by change (0 : ℝ) / _ ≤ 10; norm_num) 0 ((-10 : ℝ) • e1D)
  have hβ0 : run.β 0 = 10 := by
    rw [run.β_def, hβ₀_eq, penaltySeq_zero (by rw [choiceSU_p]; norm_num)]
  have hres0 : P.linResidual 0 = e1D := by
    rw [P.linResidual_def, Fin.sum_univ_two]
    change matCLM (P.A 0) 0 + matCLM (P.A 1) 0 - (-1 : ℝ) • e1D = e1D
    rw [map_zero, map_zero, add_zero, zero_sub, neg_smul, neg_neg, one_smul]
  have hsum10 : (-10 : ℝ) • e1D + (10 : ℝ) • e1D = 0 := by rw [← add_smul]; norm_num
  have hpref0_0 : P.prefixUpdated (run.x 1) (run.x 0) 0 = 0 := by
    ext j k; rw [P.prefixUpdated_ofLp, hx0_eq]; simp
  have hgt0 : P.cyclicGrad (run.x 1) (run.x 0) (run.z 0) (run.β 0) 0 = 0 := by
    rw [P.cyclicGrad_def, hpref0_0, P.blockGrad_def, hres0, hz0_eq, hβ0, hsum10, map_zero,
      gradient_zero_fn, add_zero]
  have hnorm1 : ‖matCLM (1 : Matrix (Fin 1) (Fin 1) ℝ)‖ = 1 := by
    have hsq : ‖matCLM (1 : Matrix (Fin 1) (Fin 1) ℝ)‖ ^ 2 = 1 := by
      rw [← hAi_eq P.lastIdx, P.norm_matCLM_last_sq, hlamUp]
    nlinarith [norm_nonneg (matCLM (1 : Matrix (Fin 1) (Fin 1) ℝ))]
  have hx1_0 : (run.x 1).ofLp 0 = 0 := by
    have h0mem : (0 : Fin 2) ∈ initBlocks 2 := by rw [initBlocks_two]; simp
    have hmin := (isMinOn_univ_iff.mp (run.step_init 0 0 h0mem)) 0; dsimp only at hmin
    have hρ0 : (choiceSU P).θ₁ * P.blockLip (run.β 0) 0 = 101 / 10 := by
      rw [choiceSU_θ₁, P.blockLip_def, hβ0, hAi_eq 0, hnorm1]
      change (101 / 100 : ℝ) * (0 + 10 * 1 ^ 2) = 101 / 10; norm_num
    change (((1 : ℝ≥0) * ‖(run.x 1).ofLp 0‖ : ℝ) : EReal) + _ ≤
      (((1 : ℝ≥0) * ‖(0 : EuclideanSpace ℝ (Fin 1))‖ : ℝ) : EReal) + _ at hmin
    rw [← run.β_def 0, hgt0, hx0_eq, hρ0, ← EReal.coe_add, ← EReal.coe_add,
      EReal.coe_le_coe_iff] at hmin
    simp only [WithLp.ofLp_zero, Pi.zero_apply, sub_zero, inner_zero_right, norm_zero,
      NNReal.coe_one, one_mul] at hmin
    exact norm_eq_zero.mp
      (by nlinarith [norm_nonneg ((run.x 1).ofLp 0), sq_nonneg ‖(run.x 1).ofLp 0‖])
  have hpref0_1 : P.prefixUpdated (run.x 1) (run.x 0) P.lastIdx = 0 := by
    ext j k; rw [P.prefixUpdated_ofLp, hx0_eq]; fin_cases j <;> [simp [hx1_0]; skip]
    change (if (1 : Fin 2) < 1 then (run.x 1).ofLp 1 else 0).ofLp k = 0
    rw [ite_eq_right (lt_irrefl (1 : Fin 2))]; rfl
  have hgt1 : P.cyclicGrad (run.x 1) (run.x 0) (run.z 0) (run.β 0) P.lastIdx = 0 := by
    rw [P.cyclicGrad_def, hpref0_1, P.blockGrad_def, hres0, hz0_eq, hβ0, hsum10, map_zero,
      gradient_zero_fn, add_zero]
  have hct0 : (run.x 0).ofLp P.lastIdx - ((choiceSU P).θ₂ * P.blockLip
      (penaltySeq run.β₀ (choiceSU P).ξ (choiceSU P).p 0) P.lastIdx)⁻¹ •
      P.cyclicGrad (run.x 1) (run.x 0) (run.z 0)
        (penaltySeq run.β₀ (choiceSU P).ξ (choiceSU P).p 0) P.lastIdx = 0 := by
    rw [← run.β_def 0, hgt1, hx0_eq, smul_zero]; exact sub_zero 0
  have hbreve1 : run.xBreve 1 = 0 := by
    have hb := run.step_breve 0; dsimp only at hb; rw [hct0] at hb
    have hμ0_pos : 0 < smoothingSeq P.lamUp (choiceSU P).δ run.β₀ (choiceSU P).ξ
        (choiceSU P).p 0 := by rw [← run.μ_def 0]; exact run.μ_pos hp 0
    exact hb.trans (proximalOp_mul_norm_zero 1
      (lt_of_lt_of_le (Real.toNNReal_pos.2 hμ0_pos) le_self_add))
  have hx1_1 : (run.x 1).ofLp P.lastIdx = 0 := by
    have hl := run.step_last 0; dsimp only at hl
    rwa [hct0, hbreve1, smul_zero, add_zero, smul_zero] at hl
  have hx1_eq_0 : run.x 1 = 0 := by
    ext j k; fin_cases j <;> [exact congrFun (congrArg WithLp.ofLp hx1_0) k;
      exact congrFun (congrArg WithLp.ofLp hx1_1) k]
  have happrox1 : run.approxPoint 1 = 0 := by
    rw [run.approxPoint_def, hx1_eq_0, hbreve1]; exact P.updateBlock_self 0 P.lastIdx
  have hσ_val : (choiceSU P).σ = 1 / 100 := by rw [choiceSU_σ, hcond, div_one]
  have hz1_sub : run.z 1 - run.z 0 = (1 / 10 : ℝ) • e1D := by
    have hd := run.step_dual 0; rw [← run.β_def 0, hx1_eq_0, hres0, hσ_val, hβ0] at hd
    rw [hd, add_sub_cancel_left]; congr 1; norm_num
  have hz1_eq : run.z 1 = (-99 / 10 : ℝ) • e1D := by
    calc run.z 1 = run.z 0 + (run.z 1 - run.z 0) := by abel
      _ = (-10 : ℝ) • e1D + (1 / 10 : ℝ) • e1D := by rw [hz1_sub, hz0_eq]
      _ = (-99 / 10 : ℝ) • e1D := by rw [← add_smul]; congr 1; norm_num
  have hnorm_dz : ‖run.z 1 - run.z 0‖ = 1 / 10 := by
    rw [hz1_sub, norm_smul, norm_e1D, mul_one]; norm_num
  have hnorm_dx : ‖run.β 0 • (run.x 1 - run.x 0)‖ = 0 := by
    rw [hx1_eq_0, hx0_eq, sub_self, smul_zero, norm_zero]
  have haUp : P.aUp = 1 := le_antisymm
    (by rw [P.aUp_def, Finset.sup'_le_iff]; intro i _; rw [hAi_eq i, hnorm1])
    (by have hle := P.norm_matCLM_le_aUp P.lastIdx; rwa [hAi_eq P.lastIdx, hnorm1] at hle)
  have hne_stat : ∀ i : Fin P.n, (P.stationaritySet (run.approxPoint 1) (run.z 1) i).Nonempty :=
    run.stationaritySet_approxPoint_nonempty hp 0
  have hdist_pos : ∀ i : Fin 2,
      0 < Metric.infDist 0 (P.stationaritySet (run.approxPoint 1) (run.z 1) i) := fun i ↦ by
    have hhi_eq : P.h i = fun u ↦ (((1 : ℝ≥0) * ‖u‖ : ℝ) : EReal) := by fin_cases i <;> rfl
    have hge : (8 : ℝ) ≤ Metric.infDist 0 (P.stationaritySet (run.approxPoint 1) (run.z 1) i) :=
      (Metric.le_infDist (hne_stat i)).2 fun v hv ↦ by
        rw [P.stationaritySet_def, happrox1] at hv; rcases hv with ⟨g, hg, rfl⟩
        rw [hhi_eq, WithLp.ofLp_zero,
          innerLimitingSubdiff_coe_eq_convexSubdiff (convexOn_mul_norm 1)] at hg
        have hgnorm : ‖g‖ ≤ 1 := by
          simpa using VariationalAnalysis.norm_le_of_mem_subdifferential_of_lipschitzWith
            (lipschitzWith_mul_norm 1) hg
        rw [gradient_zero_fn, zero_add, hAi_eq i, Matrix.transpose_one, matCLM_apply,
          toEuclideanLin_one_apply, hz1_eq, dist_zero_left]
        have hz_norm : ‖(-99 / 10 : ℝ) • e1D‖ = 99 / 10 := by
          rw [norm_smul, norm_e1D, mul_one]; norm_num
        linarith [show ‖(-99 / 10 : ℝ) • e1D‖ ≤ ‖g + (-99 / 10 : ℝ) • e1D‖ + ‖g‖ by
          simpa [add_sub_cancel_left] using norm_sub_le (g + (-99 / 10 : ℝ) • e1D) g]
    linarith
  have hinit_pos : 0 < ∑ i ∈ initBlocks P.n,
      Metric.infDist 0 (P.stationaritySet (run.approxPoint 1) (run.z 1) i) := by
    rw [initBlocks_two, Finset.sum_singleton]; exact hdist_pos 0
  refine ⟨P, run, hBI, hSU, hAne, hp, hne_stat, hdist_pos P.lastIdx, hinit_pos, fun q ↦ ?_, ?_⟩
  · dsimp only; rw [hσ_val, haUp, hnorm_dz, hnorm_dx]
    change ¬ (Metric.infDist 0 (P.stationaritySet (run.approxPoint 1) (run.z 1) P.lastIdx) ≤
      (1 - 1 / (1 / 100 : ℝ)) * 1 * (1 / 10 : ℝ) + (q * P.lamUp + 0 / run.β₀) * 0 +
        (0 * ((1 : ℝ≥0) : ℝ) / ((choiceSU P).δ * P.lamUp)) * (run.β 0)⁻¹)
    have hrhs : (1 - 1 / (1 / 100 : ℝ)) * 1 * (1 / 10 : ℝ) + (q * P.lamUp + 0 / run.β₀) * 0 +
        (0 * ((1 : ℝ≥0) : ℝ) / ((choiceSU P).δ * P.lamUp)) * (run.β 0)⁻¹ < 0 := by norm_num
    have hlhs := hdist_pos P.lastIdx; intro hle; linarith
  · dsimp only; rw [hσ_val, haUp, hnorm_dz, hnorm_dx, mul_zero, add_zero]
    change ¬ (∑ i ∈ initBlocks P.n,
        Metric.infDist 0 (P.stationaritySet (run.approxPoint 1) (run.z 1) i) ≤
      (1 - 1 / (1 / 100 : ℝ)) * 1 * ((2 : ℕ) - 1) * (1 / 10 : ℝ))
    have hrhs : (1 - 1 / (1 / 100 : ℝ)) * 1 * ((2 : ℕ) - 1) * (1 / 10 : ℝ) < 0 := by norm_num
    intro hle; linarith

/-! ### Counterexample 4: Zero Initial Constraint Block (`P.aDown = 0`) -/

/-- Counterexample to the global step-difference bounds without `∀ i, P.A i ≠ 0`: there exist a
two-block problem `P : Problem` satisfying both `ConditionBI P` and `ConditionSU P` with
`P.A 0 = 0` (`P.aDown = 0`) and `run : IpdsAdmmRun P (choiceSU P)` admitting
`LyapunovPotential P (choiceSU P) run` for which neither the cumulative `O(β^T)` bound nor the
best-iterate `O(β^T / T)` bound holds for any constant `K : ℝ`. -/
theorem errata4_zero_block_aDown_continuing_analysis :
    ∃ (P : Problem) (run : IpdsAdmmRun P (choiceSU P)),
      ConditionBI P ∧ ConditionSU P ∧ (choiceSU P).IsAdmissible ∧
      Nonempty (LyapunovPotential P (choiceSU P) run) ∧ P.aDown = 0 ∧
      (¬ ∃ K : ℝ, ∀ T : ℕ, 1 ≤ T → ∑ t ∈ Finset.Icc 1 T,
        (‖run.z (t + 1) - run.z t‖ ^ 2 + ‖run.β t • (run.x (t + 1) - run.x t)‖ ^ 2) ≤ K * run.β T) ∧
      (¬ ∃ K : ℝ, ∀ T : ℕ, 1 ≤ T → ∃ tBar ∈ Finset.Icc 1 T,
        ‖run.z (tBar + 1) - run.z tBar‖ ^ 2 +
          ‖run.β tBar • (run.x (tBar + 1) - run.x tBar)‖ ^ 2 ≤ K * run.β T / (T : ℝ)) := by
  let S : Set (EuclideanSpace ℝ (Fin 1)) := {0, e1D}
  have hh₀_lsc : LowerSemicontinuous (VariationalAnalysis.charIndicator S) :=
    VariationalAnalysis.lowerSemicontinuous_charIndicator_iff.2
      (isClosed_singleton.union isClosed_singleton)
  have hh₀_coer := charIndicator_bdd_coer (S := S) zero_le_one fun u hu ↦ by
    rcases hu with rfl | rfl <;> [exact norm_zero.trans_le zero_le_one; exact norm_e1D.le]
  let P := mkTwoBlock1D 0 0 (VariationalAnalysis.charIndicator S)
    (VariationalAnalysis.charIndicator_nonneg S) ⟨0, by simp [S]⟩ hh₀_lsc hh₀_coer 1 zero_lt_one
  obtain ⟨_, _, hcond, hBI, hSU⟩ := mkTwoBlock1D_spectral 0 0
    (VariationalAnalysis.charIndicator S) (VariationalAnalysis.charIndicator_nonneg S)
    ⟨0, by simp [S]⟩ hh₀_lsc hh₀_coer 1 zero_lt_one
  have hA0 : P.A 0 = 0 := by
    change (if (0 : Fin 2) = 0 then (0 : ℝ) • (1 : Matrix (Fin 1) (Fin 1) ℝ) else 1) = 0; simp
  have haDown0 : P.aDown = 0 := le_antisymm
    (by have hle := P.aDown_le_norm_matCLM 0; rwa [hA0, matCLM_zero, norm_zero] at hle)
    (by rw [P.aDown_def, Finset.le_inf'_iff]; intro i _; exact norm_nonneg _)
  have hp : (choiceSU P).IsAdmissible := choiceSU_isAdmissible P
  let xSeq : ℕ → PrimalSpace P.n P.d := fun t ↦ WithLp.toLp 2 fun i : Fin 2 ↦
    if i = 0 then (if t % 2 = 0 then (0 : EuclideanSpace ℝ (Fin 1)) else e1D) else 0
  have hres_zero : ∀ w : PrimalSpace P.n P.d, w.ofLp 1 = 0 → P.linResidual w = 0 := fun w hw1 ↦ by
    rw [P.linResidual_def, Fin.sum_univ_two, hA0, matCLM_zero, zero_apply, hw1, map_zero,
      add_zero, sub_self]
  have hgt_zero : ∀ (t : ℕ) (i : Fin 2), P.cyclicGrad (xSeq (t + 1)) (xSeq t) 0
      (penaltySeq 1 (choiceSU P).ξ (choiceSU P).p t) i = 0 := fun t i ↦ by
    have hpref1 : (P.prefixUpdated (xSeq (t + 1)) (xSeq t) i).ofLp 1 = 0 := by
      rw [P.prefixUpdated_ofLp]; have h10 : (1 : Fin 2) ≠ 0 := by decide
      split_ifs <;> simp [xSeq, h10]
    rw [P.cyclicGrad_def, P.blockGrad_def, hres_zero _ hpref1, smul_zero, add_zero, map_zero,
      gradient_zero_fn, add_zero]
  let run : IpdsAdmmRun P (choiceSU P) := {
    β₀ := 1, β₀_pos := zero_lt_one, β₀_ge := by change (0 : ℝ) / _ ≤ 1; norm_num
    x := xSeq, xBreve := fun _ ↦ 0, z := fun _ ↦ 0
    step_init := fun t i hi ↦ by
      have hi0 : i = 0 := Finset.mem_singleton.mp (initBlocks_two ▸ hi)
      subst hi0; refine isMinOn_univ_iff.2 fun y ↦ ?_; dsimp only
      have hLip0 : P.blockLip (penaltySeq 1 (choiceSU P).ξ (choiceSU P).p t) 0 = 0 := by
        rw [P.blockLip_def, hA0, matCLM_zero, norm_zero]; change (0 : ℝ) + _ * 0 ^ 2 = 0; ring
      have hmem : (xSeq (t + 1)).ofLp 0 ∈ S := by
        change (if (t + 1) % 2 = 0 then (0 : EuclideanSpace ℝ (Fin 1)) else e1D) ∈ S
        split_ifs <;> [exact Or.inl rfl; exact Or.inr rfl]
      have hquad_zero : ∀ z : EuclideanSpace ℝ (Fin 1), ((⟪z, (0 : EuclideanSpace ℝ (Fin 1))⟫_ℝ +
          ((choiceSU P).θ₁ * 0 / 2) * ‖z‖ ^ 2 : ℝ) : EReal) = 0 := fun z ↦ by
        rw [inner_zero_right]; norm_num
      rw [hgt_zero t 0, hLip0]
      change VariationalAnalysis.charIndicator S ((xSeq (t + 1)).ofLp 0) + _ ≤
        VariationalAnalysis.charIndicator S y + _
      rw [hquad_zero, hquad_zero, add_zero, add_zero, VariationalAnalysis.charIndicator_of_mem hmem]
      exact VariationalAnalysis.charIndicator_nonneg S y
    step_breve := fun t ↦ by
      dsimp only; have hx1 : (xSeq t).ofLp P.lastIdx = 0 := rfl
      rw [hx1, hgt_zero t P.lastIdx, smul_zero, sub_zero]
      have hμ_pos : 0 < smoothingSeq P.lamUp (choiceSU P).δ 1 (choiceSU P).ξ (choiceSU P).p t :=
        smoothingSeq_pos P.lamUp_pos (StepRule.isAdmissible_iff.mp hp).2.2.1 zero_lt_one
          (StepRule.isAdmissible_iff.mp hp).2.1.le (choiceSU P).p t
      exact (proximalOp_mul_norm_zero 1
        (lt_of_lt_of_le (Real.toNNReal_pos.2 hμ_pos) le_self_add)).symm
    step_last := fun t ↦ by
      dsimp only; have hx1 : (xSeq t).ofLp P.lastIdx = 0 := rfl
      have hx1_next : (xSeq (t + 1)).ofLp P.lastIdx = 0 := rfl
      rw [hx1, hx1_next, hgt_zero t P.lastIdx, smul_zero, sub_zero, smul_zero, add_zero, smul_zero]
    step_dual := fun _ ↦ by
      change (0 : EuclideanSpace ℝ (Fin 1)) = 0 + _ • P.linResidual (xSeq _)
      rw [hres_zero _ rfl, smul_zero, add_zero] }
  have hstep_sq : ∀ t : ℕ, ‖run.z (t + 1) - run.z t‖ ^ 2 +
      ‖run.β t • (run.x (t + 1) - run.x t)‖ ^ 2 = (run.β t) ^ 2 := fun t ↦ by
    have hz0 : run.z (t + 1) - run.z t = 0 := sub_self 0
    have hdx_sq : ‖run.x (t + 1) - run.x t‖ ^ 2 = 1 := by
      rw [PiLp.norm_sq_eq_of_L2, Fin.sum_univ_two]
      have hd1 : (run.x (t + 1) - run.x t).ofLp 1 = 0 := sub_self 0
      have hd0 : ‖(run.x (t + 1) - run.x t).ofLp 0‖ = 1 := by
        change ‖(if (t + 1) % 2 = 0 then (0 : EuclideanSpace ℝ (Fin 1)) else e1D) -
          (if t % 2 = 0 then 0 else e1D)‖ = 1
        by_cases hev : t % 2 = 0
        · simp [hev, show (t + 1) % 2 ≠ 0 by omega]
        · simp [hev, show (t + 1) % 2 = 0 by omega]
      rw [hd0, hd1, norm_zero]; norm_num
    rw [hz0, norm_zero, zero_pow two_ne_zero, zero_add, norm_smul,
      Real.norm_of_nonneg (run.β_pos hp t).le, mul_pow, hdx_sq, mul_one]
  have hξ_val : (choiceSU P).ξ = 1 / 100 := by rw [choiceSU_ξ, hcond, div_one]
  have hcubes : ∀ m : ℕ, 1 ≤ m → run.β (m ^ 3) = 1 + (1 / 100 : ℝ) * (m : ℝ) := fun m hm ↦ by
    have hm_pos : (0 : ℝ) < m := by exact_mod_cast (Nat.lt_of_lt_of_le Nat.zero_lt_one hm)
    rw [run.β_def, penaltySeq_def, choiceSU_p, hξ_val]
    have hpow : (((m ^ 3 : ℕ) : ℝ)) ^ (1 / 3 : ℝ) = (m : ℝ) := by
      rw [Nat.cast_pow, ← Real.rpow_natCast (m : ℝ) 3, ← Real.rpow_mul hm_pos.le]; norm_num
    change 1 * (1 + (1 / 100 : ℝ) * (((m ^ 3 : ℕ) : ℝ)) ^ (1 / 3 : ℝ)) = _; rw [one_mul, hpow]
  refine ⟨P, run, hBI, hSU, hp, ⟨run.lyapunovPotential_choiceSU⟩, haDown0, ?_, ?_⟩
  · rintro ⟨K, hK⟩; set m : ℕ := Nat.ceil (100 * max 0 K) + 1
    have hm1 : 1 ≤ m := by omega
    have hTm : 1 ≤ m ^ 3 := Nat.one_le_pow 3 m hm1
    have hsingle : (run.β (m ^ 3)) ^ 2 ≤ ∑ t ∈ Finset.Icc 1 (m ^ 3),
        (‖run.z (t + 1) - run.z t‖ ^ 2 + ‖run.β t • (run.x (t + 1) - run.x t)‖ ^ 2) := by
      rw [← hstep_sq (m ^ 3)]; exact Finset.single_le_sum
        (f := fun t ↦ ‖run.z (t + 1) - run.z t‖ ^ 2 + ‖run.β t • (run.x (t + 1) - run.x t)‖ ^ 2)
        (fun _ _ ↦ by positivity) (Finset.mem_Icc.mpr ⟨hTm, le_rfl⟩)
    have hβ_le_K : run.β (m ^ 3) ≤ K := by nlinarith [hK (m ^ 3) hTm, run.β_pos hp (m ^ 3)]
    have hm_ge : 100 * max 0 K < (m : ℝ) := by
      dsimp only [m]; push_cast; linarith [Nat.le_ceil (100 * max 0 K)]
    rw [hcubes m hm1] at hβ_le_K; linarith [le_max_right (0 : ℝ) K]
  · rintro ⟨K, hK⟩; set m : ℕ := Nat.ceil (2 * max 1 K) + 2
    have hm1 : 1 ≤ m := by omega
    obtain ⟨tBar, _, htBar⟩ := hK (m ^ 3) (Nat.one_le_pow 3 m hm1); rw [hstep_sq tBar] at htBar
    have hβ_ge_1 : 1 ≤ run.β tBar := by
      rw [run.β_def]; exact penaltySeq_ge_initial zero_le_one (by rw [hξ_val]; norm_num) tBar
    have h1_le : 1 ≤ K * run.β (m ^ 3) / ((m ^ 3 : ℕ) : ℝ) := by
      nlinarith [sq_nonneg (run.β tBar - 1)]
    have hm_real : (2 : ℝ) ≤ (m : ℝ) := by exact_mod_cast (show 2 ≤ m by omega)
    have hm_gt : 2 * max 1 K < (m : ℝ) := by
      dsimp only [m]; push_cast; linarith [Nat.le_ceil (2 * max 1 K)]
    rw [le_div_iff₀ (by positivity : (0 : ℝ) < ((m ^ 3 : ℕ) : ℝ)), hcubes m hm1,
      Nat.cast_pow] at h1_le
    have hprod_le : K * (1 + (1 / 100 : ℝ) * (m : ℝ)) ≤ max 1 K * (2 * (m : ℝ)) :=
      (mul_le_mul_of_nonneg_right (le_max_right 1 K) (by positivity)).trans
        (mul_le_mul_of_nonneg_left (by linarith) (zero_le_one.trans (le_max_left 1 K)))
    nlinarith [mul_lt_mul_of_pos_left hm_gt (by linarith : (0 : ℝ) < m)]

/-! ### Counterexample 5: Missing `√(n - 1)` and `√n` Factors in `c_7` -/

private noncomputable def quadShift (a : ℝ) (y : EuclideanSpace ℝ (Fin 1)) : ℝ :=
  (1 / 2 : ℝ) * ‖y + a • e1D‖ ^ 2

private lemma hasFDerivAt_quadShift (a : ℝ) (y : EuclideanSpace ℝ (Fin 1)) :
    HasFDerivAt (quadShift a) (innerSL ℝ (y + a • e1D)) y := by
  have hnsq := ((hasStrictFDerivAt_norm_sq (y + a • e1D)).hasFDerivAt.comp y
    ((hasFDerivAt_id y).add_const (a • e1D))).const_mul (1 / 2 : ℝ)
  convert hnsq using 1
  · rfl
  · ext v; change ⟪y + a • e1D, v⟫_ℝ = (1 / 2 : ℝ) * ((2 : ℕ) • ⟪y + a • e1D, v⟫_ℝ)
    rw [nsmul_eq_mul]; ring

private lemma gradient_quadShift (a : ℝ) (y : EuclideanSpace ℝ (Fin 1)) :
    gradient (quadShift a) y = y + a • e1D :=
  HasGradientAt.gradient (hasGradientAt_iff_hasFDerivAt.mpr (hasFDerivAt_quadShift a y))

private lemma hasLipschitzGrad_quadShift (a : ℝ) :
    TauCeti.HasLipschitzGrad 1 (quadShift a) (gradient (quadShift a)) := by
  rw [TauCeti.hasLipschitzGrad_iff]
  refine ⟨zero_le_one, fun y ↦ by rw [gradient_quadShift]; exact hasFDerivAt_quadShift a y,
    fun y₁ y₂ ↦ ?_⟩
  rw [gradient_quadShift, gradient_quadShift, add_sub_add_right_eq_sub, one_mul]

private lemma quadShift_prox (a : ℝ) :
    (∀ (x : EuclideanSpace ℝ (Fin 1)) (μ : ℝ), 0 < μ →
      ∃ y, IsMinOn (fun y' ↦ ((μ / 2 * ‖y' - x‖ ^ 2 : ℝ) : EReal) +
        (quadShift a y' : EReal)) Set.univ y) ∧
    (∀ (R μ : ℝ), 0 ≤ R → 0 < μ → ∃ B : ℝ, 0 ≤ B ∧ ∀ x y : EuclideanSpace ℝ (Fin 1), ‖x‖ ≤ R →
      IsMinOn (fun y' ↦ ((μ / 2 * ‖y' - x‖ ^ 2 : ℝ) : EReal) +
        (quadShift a y' : EReal)) Set.univ y → ‖y‖ ≤ B) :=
  prox_nonempty_and_bounded_of_bddBelow
    (fun y ↦ EReal.coe_nonneg.2 (by rw [quadShift]; positivity)) ⟨0, EReal.coe_ne_top _⟩
    (VariationalAnalysis.lowerSemicontinuous_coe_of_continuous
      (hasLipschitzGrad_quadShift a).continuous)

private lemma quadShift_subproblem_eq_zero {g ρ : ℝ} (hρ : 0 < ρ)
    {y₀ : EuclideanSpace ℝ (Fin 1)}
    (hmin : IsMinOn (fun y ↦ (quadShift (ρ - g) y : EReal) +
      ((⟪y - e1D, g • e1D⟫_ℝ + (ρ / 2) * ‖y - e1D‖ ^ 2 : ℝ) : EReal)) Set.univ y₀) :
    y₀ = 0 := by
  have heval : ∀ y : EuclideanSpace ℝ (Fin 1),
      quadShift (ρ - g) y + (⟪y - e1D, g • e1D⟫_ℝ + (ρ / 2) * ‖y - e1D‖ ^ 2) =
        ((1 + ρ) / 2) * ‖y‖ ^ 2 + ((1 / 2 : ℝ) * (ρ - g) ^ 2 - g + ρ / 2) := fun y ↦ by
    rw [quadShift, norm_add_sq_real, norm_sub_sq_real, inner_sub_left]
    simp only [real_inner_smul_right, real_inner_self_eq_norm_sq, norm_smul, Real.norm_eq_abs,
      norm_e1D, mul_one, sq_abs]
    ring
  have hle := isMinOn_univ_iff.mp hmin 0
  rw [← EReal.coe_add, ← EReal.coe_add, EReal.coe_le_coe_iff, heval y₀, heval 0, norm_zero] at hle
  exact norm_eq_zero.mp (by nlinarith [norm_nonneg y₀, sq_nonneg ‖y₀‖])

private noncomputable abbrev problemC7 : Problem := {
  n := 7, m := 1, d := fun _ ↦ 1, b := 0, f := fun _ _ ↦ 0, L := fun _ ↦ 0, C_f := 0, C_h := 1
  A := fun _ ↦ 1
  h := fun i ↦ if i = lastBlock 7 then fun u ↦ (((1 : ℝ≥0) * ‖u‖ : ℝ) : EReal)
    else fun u ↦ (quadShift ((i.val : ℝ) - 649 / 100) u : EReal)
  hLast := fun u ↦ (1 : ℝ≥0) * ‖u‖, h_last := fun _ ↦ by simp
  h_ne_bot := fun i u ↦ by split_ifs <;> exact EReal.coe_ne_bot _
  h_proper := fun i ↦ ⟨0, by split_ifs <;> exact EReal.coe_ne_top _⟩
  h_lsc := fun i ↦ by
    split_ifs <;> [exact VariationalAnalysis.lowerSemicontinuous_coe_of_continuous
      (lipschitzWith_mul_norm (E := EuclideanSpace ℝ (Fin 1)) 1).continuous;
      exact VariationalAnalysis.lowerSemicontinuous_coe_of_continuous
        (hasLipschitzGrad_quadShift _).continuous]
  hLast_convex := convexOn_mul_norm 1, f_smooth := fun _ ↦ hasLipschitzGrad_zero_fn
  fLast_lip := LipschitzWith.const' 0, hLast_lip := lipschitzWith_mul_norm 1
  aLast_surj := (bijective_toEuclideanLin_one 1).2
  penalized_bddBelow := fun βBar hβBar ↦ ⟨0, fun x ↦ by
    refine add_nonneg (Finset.sum_nonneg fun i _ ↦ ?_) (EReal.coe_nonneg.2 (by positivity))
    rw [EReal.coe_zero, zero_add]
    split_ifs <;> [exact EReal.coe_nonneg.2 (by positivity);
      exact EReal.coe_nonneg.2 (by rw [quadShift]; positivity)]⟩
  prox_nonempty := fun i x μ hμ ↦ by
    split_ifs <;> [exact (mul_norm_prox 1).1 x μ hμ; exact (quadShift_prox _).1 x μ hμ]
  obj_coercive := fun M ↦ ⟨max (max 0 M) (7 + Real.sqrt (2 * max 0 M)),
    le_max_of_le_left (le_max_left 0 M), fun x hx i ↦ by
    have hnn : ∀ j : Fin 7, (0 : EReal) ≤ ((0 : ℝ) : EReal) +
        (if j = lastBlock 7 then (((1 : ℝ≥0) * ‖x.ofLp j‖ : ℝ) : EReal)
          else (quadShift ((j.val : ℝ) - 649 / 100) (x.ofLp j) : EReal)) := fun j ↦ by
      rw [EReal.coe_zero, zero_add]
      split_ifs <;> [exact EReal.coe_nonneg.2 (by positivity);
        exact EReal.coe_nonneg.2 (by rw [quadShift]; positivity)]
    have hle_i := (Finset.single_le_sum (fun j _ ↦ hnn j) (Finset.mem_univ i)).trans hx
    rw [EReal.coe_zero, zero_add] at hle_i; split_ifs at hle_i with hi
    · rw [NNReal.coe_one, one_mul, EReal.coe_le_coe_iff] at hle_i
      exact (hle_i.trans (le_max_right 0 M)).trans (le_max_left _ _)
    · rw [EReal.coe_le_coe_iff, quadShift] at hle_i
      set a := (i.val : ℝ) - 649 / 100
      have hsq : ‖x.ofLp i + a • e1D‖ ^ 2 ≤ 2 * max 0 M := by linarith [le_max_right 0 M]
      have hrt : ‖x.ofLp i + a • e1D‖ ≤ Real.sqrt (2 * max 0 M) :=
        (Real.sqrt_sq (norm_nonneg (x.ofLp i + a • e1D))).symm ▸ Real.sqrt_le_sqrt hsq
      have htri : ‖x.ofLp i‖ ≤ ‖x.ofLp i + a • e1D‖ + ‖a • e1D‖ := by
        simpa [add_sub_cancel_right] using norm_sub_le (x.ofLp i + a • e1D) (a • e1D)
      have ha_le : ‖a • e1D‖ ≤ 7 := by
        rw [norm_smul, norm_e1D, mul_one, Real.norm_eq_abs, abs_le]
        have hi_lt : (i.val : ℝ) ≤ 6 := by exact_mod_cast Nat.le_of_lt_succ i.isLt
        have hi_nn : (0 : ℝ) ≤ i.val := Nat.cast_nonneg i.val
        dsimp only [a]; constructor <;> linarith
      exact (htri.trans (by linarith)).trans (le_max_right _ _)⟩
  prox_bounded := fun i R μ hR hμ ↦ by
    split_ifs <;> [exact (mul_norm_prox 1).2 R μ hR hμ; exact (quadShift_prox _).2 R μ hR hμ] }

private lemma problemC7_spectral :
    problemC7.lamUp = 1 ∧ problemC7.condNum = 1 ∧ ConditionBI problemC7 ∧
      ‖matCLM (1 : Matrix (Fin 1) (Fin 1) ℝ)‖ = 1 := by
  let P := problemC7
  have hgram : P.gramOuter = (1 : Matrix (Fin 1) (Fin 1) ℝ) := by
    rw [P.gramOuter_def]; change 1 * (1 : Matrix (Fin 1) (Fin 1) ℝ)ᵀ = 1
    rw [Matrix.transpose_one, mul_one]
  have hmin_ge : 1 ≤ P.lamDown := by
    rw [P.lamDown_def]; exact P.isSymm_gramOuter.le_minEigenvalue_of_forall_dotProduct_le fun c ↦ by
      rw [hgram, Matrix.one_mulVec, one_mul]
  have hmax_le : P.lamUp ≤ 1 := by
    rw [P.lamUp_def]; exact P.isSymm_gramOuter.maxEigenvalue_le_of_forall_le_dotProduct fun c ↦ by
      rw [hgram, Matrix.one_mulVec, one_mul]
  have hlamDown : P.lamDown = 1 := le_antisymm (P.lamDown_le_lamUp.trans hmax_le) hmin_ge
  have hlamUp : P.lamUp = 1 := le_antisymm hmax_le (hmin_ge.trans P.lamDown_le_lamUp)
  have hcond : P.condNum = 1 := by rw [P.condNum_def, hlamUp, hlamDown, div_one]
  have hnorm1 : ‖matCLM (1 : Matrix (Fin 1) (Fin 1) ℝ)‖ = 1 := by
    have hsq : ‖matCLM (1 : Matrix (Fin 1) (Fin 1) ℝ)‖ ^ 2 = 1 := by
      simpa [hlamUp] using P.norm_matCLM_last_sq
    nlinarith [norm_nonneg (matCLM (1 : Matrix (Fin 1) (Fin 1) ℝ))]
  exact ⟨hlamUp, hcond,
    conditionBI_iff.mpr ⟨bijective_toEuclideanLin_one 1, by rw [hcond]; norm_num⟩, hnorm1⟩

/-- Counterexample to the initial-blocks primal-step constant `c_7` without the `√(n - 1)` and `√n`
Cauchy-Schwarz factors: there exist a seven-block problem `P : Problem` satisfying both
`ConditionBI P` and `ConditionSU P` (with `∀ i, P.A i ≠ 0`) and a trajectory
`run : IpdsAdmmRun P (choiceSU P)` with `run.z 1 = run.z 0` such that every block stationarity set
at `(run.approxPoint 1, run.z 1)` is nonempty and, for every `c6 : ℝ`, the initial-blocks
stationarity bound with the unadjusted `c_7` fails strictly. -/
theorem errata5_unrepaired_crit_c7_false :
    ∃ (P : Problem) (run : IpdsAdmmRun P (choiceSU P)),
      ConditionBI P ∧ ConditionSU P ∧ (∀ i, P.A i ≠ 0) ∧ (choiceSU P).IsAdmissible ∧
      (∀ i : Fin P.n, (P.stationaritySet (run.approxPoint 1) (run.z 1) i).Nonempty) ∧
      run.z 1 = run.z 0 ∧
      ∀ c6 : ℝ,
        let c7Unrep := P.lBar * Real.sqrt ((P.n - 1 : ℕ) : ℝ) / run.β₀ +
          (choiceSU P).θ₁ * (P.lBar / run.β₀ + P.aUp ^ 2) + P.aUp ^ 2 * ((P.n - 1 : ℕ) : ℝ)
        ¬ (∑ i ∈ initBlocks P.n,
              Metric.infDist 0 (P.stationaritySet (run.approxPoint 1) (run.z 1) i) ≤
            c6 * ‖run.z 1 - run.z 0‖ + c7Unrep * ‖run.β 0 • (run.x 1 - run.x 0)‖) := by
  let P := problemC7; obtain ⟨hlamUp, _, hBI, hnorm1⟩ := problemC7_spectral
  have hA_all : ∀ i : Fin P.n, P.A i = (1 : Matrix (Fin 1) (Fin 1) ℝ) := fun _ ↦ rfl
  have hAne : ∀ i : Fin P.n, P.A i ≠ 0 := fun i h0 ↦
    one_ne_zero (congrFun (congrFun (hA_all i ▸ h0) 0) 0)
  have hp : (choiceSU P).IsAdmissible := choiceSU_isAdmissible P
  let x₀ : PrimalSpace P.n P.d := WithLp.toLp 2 (fun _ : Fin 7 ↦ e1D)
  obtain ⟨run, hβ₀_eq, hx0_eq, hz0_eq⟩ := exists_ipdsAdmmRun P (choiceSU P) hp zero_lt_one
    (by change (0 : ℝ) / _ ≤ 1; norm_num) x₀ ((1 / 2 : ℝ) • e1D)
  have hβ0 : run.β 0 = 1 := by
    rw [run.β_def, hβ₀_eq, penaltySeq_zero (by rw [choiceSU_p]; norm_num)]
  have hgt_eval : ∀ i : Fin 7, (∀ j : Fin 7, j < i → (run.x 1).ofLp j = 0) →
      P.cyclicGrad (run.x 1) (run.x 0) (run.z 0) (run.β 0) i =
        (15 / 2 - (i.val : ℝ)) • e1D := fun i hprev ↦ by
    have hres : P.linResidual (P.prefixUpdated (run.x 1) (run.x 0) i) =
        (7 - (i.val : ℝ)) • e1D := by
      rw [P.linResidual_def]
      have hsum : ∑ j : Fin 7, matCLM (P.A j) ((P.prefixUpdated (run.x 1) (run.x 0) i).ofLp j) =
          ∑ j : Fin 7, (if j.val < i.val then (0 : ℝ) else 1) • e1D :=
        Finset.sum_congr rfl fun j _ ↦ by
          rw [hA_all j, matCLM_apply, toEuclideanLin_one_apply, P.prefixUpdated_ofLp, hx0_eq]
          by_cases hj : j < i
          · rw [ite_eq_left hj, ite_eq_left (Fin.lt_def.mp hj), hprev j hj, zero_smul]
          · rw [ite_eq_right hj, ite_eq_right (mt Fin.lt_def.mpr hj), one_smul]
      change (∑ j : Fin 7, matCLM (P.A j) ((P.prefixUpdated (run.x 1) (run.x 0) i).ofLp j)) - 0 = _
      rw [sub_zero, hsum, ← Finset.sum_smul,
        Fin.sum_univ_eq_sum_range (fun m : ℕ ↦ if m < i.val then (0 : ℝ) else 1) 7]
      congr 1; fin_cases i <;> simp only [Finset.sum_range_succ, Finset.sum_range_zero] <;> norm_num
    rw [P.cyclicGrad_def, P.blockGrad_def, hres, hz0_eq, hβ0, one_smul, hA_all i,
      Matrix.transpose_one, matCLM_apply, toEuclideanLin_one_apply, gradient_zero_fn, zero_add,
      ← add_smul]; congr 1; ring
  have hx1_init : ∀ k : ℕ, k < 6 → ∀ i : Fin 7, i.val = k → (run.x 1).ofLp i = 0 := by
    intro k; induction k using Nat.strong_induction_on with
    | ind k ih =>
      intro hk i hik
      have hne_last : i ≠ P.lastIdx := fun heq ↦ by
        have hv : i.val = 6 := congrArg Fin.val heq; omega
      have hprev : ∀ j : Fin 7, j < i → (run.x 1).ofLp j = 0 := fun j hj ↦
        ih j.val (hik ▸ Fin.lt_def.mp hj) (by omega) j rfl
      have hmin := run.step_init 0 i (mem_initBlocks_iff.mpr hne_last); dsimp only at hmin
      have hhi : P.h i = fun u ↦ (quadShift ((i.val : ℝ) - 649 / 100) u : EReal) :=
        ite_eq_right hne_last
      have hρ : (choiceSU P).θ₁ * P.blockLip (run.β 0) i = 101 / 100 := by
        rw [choiceSU_θ₁, P.blockLip_def, hβ0, hA_all i, hnorm1]
        change (101 / 100 : ℝ) * (0 + 1 * 1 ^ 2) = 101 / 100; norm_num
      have hx0_i : (run.x 0).ofLp i = e1D := by rw [hx0_eq]
      have ha_eq : (i.val : ℝ) - 649 / 100 = 101 / 100 - (15 / 2 - (i.val : ℝ)) := by ring
      rw [← run.β_def 0, hgt_eval i hprev, hhi, hρ, hx0_i, ha_eq] at hmin
      exact quadShift_subproblem_eq_zero (by norm_num) hmin
  have hgt_last : P.cyclicGrad (run.x 1) (run.x 0) (run.z 0) (run.β 0) P.lastIdx =
      (3 / 2 : ℝ) • e1D := by
    rw [hgt_eval P.lastIdx (fun j hj ↦ hx1_init j.val (Fin.lt_def.mp hj) j rfl)]
    congr 1; change (15 / 2 : ℝ) - (6 : ℕ) = 3 / 2; norm_num
  have hρ_last : (choiceSU P).θ₂ * P.blockLip (run.β 0) P.lastIdx = 3 / 2 := by
    rw [choiceSU_θ₂, P.blockLip_lastIdx, hβ0, hlamUp]
    change (3 / 2 : ℝ) * (0 + 1 * 1) = 3 / 2; norm_num
  have hct0 : (run.x 0).ofLp P.lastIdx - ((choiceSU P).θ₂ * P.blockLip
      (penaltySeq run.β₀ (choiceSU P).ξ (choiceSU P).p 0) P.lastIdx)⁻¹ •
      P.cyclicGrad (run.x 1) (run.x 0) (run.z 0)
        (penaltySeq run.β₀ (choiceSU P).ξ (choiceSU P).p 0) P.lastIdx = 0 := by
    rw [← run.β_def 0, hgt_last, hρ_last, hx0_eq]
    change e1D - (3 / 2 : ℝ)⁻¹ • ((3 / 2 : ℝ) • e1D) = 0; rw [smul_smul]; norm_num
  have hbreve1 : run.xBreve 1 = 0 := by
    have hb := run.step_breve 0; dsimp only at hb; rw [hct0] at hb
    have hμ0_pos : 0 < smoothingSeq P.lamUp (choiceSU P).δ run.β₀ (choiceSU P).ξ
        (choiceSU P).p 0 := by rw [← run.μ_def 0]; exact run.μ_pos hp 0
    exact hb.trans (proximalOp_mul_norm_zero 1
      (lt_of_lt_of_le (Real.toNNReal_pos.2 hμ0_pos) le_self_add))
  have hx1_last : (run.x 1).ofLp P.lastIdx = 0 := by
    have hl := run.step_last 0; dsimp only at hl
    rwa [hct0, hbreve1, smul_zero, add_zero, smul_zero] at hl
  have hx1_eq_0 : run.x 1 = 0 := by
    ext j k; by_cases hj : j.val < 6
    · rw [hx1_init j.val hj j rfl]; rfl
    · have hj7 : j.val < 7 := j.isLt
      have hjeq : j = P.lastIdx := Fin.ext (show j.val = 6 by omega)
      rw [hjeq, hx1_last]; rfl
  have happrox1 : run.approxPoint 1 = 0 := by
    rw [run.approxPoint_def, hx1_eq_0, hbreve1]; exact P.updateBlock_self 0 P.lastIdx
  have hres1 : P.linResidual (run.x 1) = 0 := by
    rw [hx1_eq_0, P.linResidual_def]; change (∑ j : Fin 7, matCLM (P.A j) 0) - 0 = 0; simp
  have hz1_eq_z0 : run.z 1 = run.z 0 := by
    have hd := run.step_dual 0; rwa [hres1, smul_zero, add_zero] at hd
  have hdist_init : ∀ i ∈ initBlocks P.n,
      Metric.infDist 0 (P.stationaritySet (run.approxPoint 1) (run.z 1) i) =
        599 / 100 - (i.val : ℝ) := fun i hi ↦ by
    have hne : i ≠ P.lastIdx := mem_initBlocks_iff.mp hi
    have hhi : P.h i = fun u ↦ (quadShift ((i.val : ℝ) - 649 / 100) u : EReal) := ite_eq_right hne
    have hsub : VariationalAnalysis.innerLimitingSubdiff (P.h i) 0 =
        {((i.val : ℝ) - 649 / 100) • e1D} := by
      rw [hhi, (innerSubdiff_coe_eq_singleton_of_hasLipschitzGrad
        (hasLipschitzGrad_quadShift _) 0).2, gradient_quadShift, zero_add]
    have hstat : P.stationaritySet (run.approxPoint 1) (run.z 1) i =
        {((i.val : ℝ) - 599 / 100) • e1D} := by
      ext v
      rw [P.stationaritySet_def, happrox1, hz1_eq_z0, hz0_eq, WithLp.ofLp_zero, Pi.zero_apply,
        hsub, gradient_zero_fn, hA_all i, Matrix.transpose_one, matCLM_apply,
        toEuclideanLin_one_apply]
      simp only [Set.mem_ofPred_eq, Set.mem_singleton_iff, exists_eq_left, zero_add]
      rw [← add_smul, show (i.val : ℝ) - 649 / 100 + 1 / 2 = (i.val : ℝ) - 599 / 100 by ring]
    have hi_le : (i.val : ℝ) ≤ 5 := by
      have hv_ne : i.val ≠ 6 := fun hv ↦ hne (Fin.ext hv)
      have hi7 : i.val < 7 := i.isLt
      exact_mod_cast (show i.val ≤ 5 by omega)
    rw [hstat, Metric.infDist_singleton, dist_zero_left, norm_smul, norm_e1D, mul_one,
      Real.norm_eq_abs, abs_of_neg (by linarith)]; ring
  have hlhs : ∑ i ∈ initBlocks P.n,
      Metric.infDist 0 (P.stationaritySet (run.approxPoint 1) (run.z 1) i) = 2094 / 100 := by
    rw [Finset.sum_congr rfl hdist_init]
    have hsum_all : ∑ i : Fin 7, ((599 / 100 : ℝ) - (i.val : ℝ)) = 2093 / 100 := by
      rw [Fin.sum_univ_eq_sum_range (fun m : ℕ ↦ (599 / 100 : ℝ) - (m : ℝ)) 7]; norm_num
    have hsplit := Finset.add_sum_erase Finset.univ
      (fun i : Fin 7 ↦ (599 / 100 : ℝ) - (i.val : ℝ)) (Finset.mem_univ (lastBlock 7))
    rw [← initBlocks_def, hsum_all] at hsplit
    change ((599 / 100 : ℝ) - (6 : ℕ)) + _ = 2093 / 100 at hsplit; linarith
  have hlBar : P.lBar = 0 := by rw [P.lBar_def]; exact Finset.sup'_const Finset.univ_nonempty 0
  have haUp : P.aUp = 1 := le_antisymm
    (by rw [P.aUp_def, Finset.sup'_le_iff]; intro i _; rw [hA_all i, hnorm1])
    (by have hle := P.norm_matCLM_le_aUp P.lastIdx; rwa [hA_all P.lastIdx, hnorm1] at hle)
  have hdx_norm : ‖run.β 0 • (run.x 1 - run.x 0)‖ = Real.sqrt 7 := by
    rw [hβ0, one_smul, hx1_eq_0, zero_sub, norm_neg, hx0_eq]
    have hsq : ‖x₀‖ ^ 2 = 7 := by
      rw [PiLp.norm_sq_eq_of_L2]
      have hterm : ∀ i : Fin 7, ‖x₀.ofLp i‖ ^ 2 = 1 := fun _ ↦ by
        change ‖e1D‖ ^ 2 = 1; rw [norm_e1D, one_pow]
      simp_rw [hterm]; norm_num
    rw [← Real.sqrt_sq (norm_nonneg x₀), hsq]
  refine ⟨P, run, hBI, P.conditionSU, hAne, hp, run.stationaritySet_approxPoint_nonempty hp 0,
    hz1_eq_z0, fun c6 ↦ ?_⟩
  dsimp only; rw [hlhs, hz1_eq_z0, sub_self, norm_zero, mul_zero, zero_add, hlBar, haUp, hβ₀_eq,
    choiceSU_θ₁, hdx_norm]
  change ¬ ((2094 / 100 : ℝ) ≤ (0 * Real.sqrt (((7 - 1 : ℕ) : ℝ)) / 1 +
    (101 / 100 : ℝ) * (0 / 1 + 1 ^ 2) + 1 ^ 2 * (((7 - 1 : ℕ) : ℝ))) * Real.sqrt 7)
  intro hle
  have hsq := pow_le_pow_left₀ (by norm_num)
    (show (2094 / 100 : ℝ) ≤ (701 / 100 : ℝ) * Real.sqrt 7 by linarith) 2
  rw [mul_pow, Real.sq_sqrt (by norm_num)] at hsq; norm_num at hsq

end Papers.arxiv_2405_03233

end
