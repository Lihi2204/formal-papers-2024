module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Adrian Göß, Alexander Martin, Sebastian
   Pokutta, Kartikey Sharma, "Norm-induced Cuts: Outer Approximation for Lipschitzian Constraint
   Functions", arXiv:2403.11546, https://arxiv.org/abs/2403.11546, DOI:
   https://doi.org/10.1007/s10898-025-01563-9. Original paper copyright (c) 2025 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2403_11546.DomainGeometry

import Mathlib.MeasureTheory.Measure.Haar.OfBasis
import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar

/-!
# Problem Complexity of Modified Method NIC: Upper and Minimax Lower Bounds

This module completes the formalization of Section 4.2 (`termination.tex`, lines 73–159) of
*Norm-induced Cuts: Outer Approximation for Lipschitzian Constraint Functions* (`arXiv:2403.11546`),
proving the volumetric upper bound on oracle calls `T(ε)` (Theorem 4.6), the scale-consistent
floor-radius repairs together with the compiling counterexample to the unscaled floor `η = ε` when
`ρ(Ω) < 1`, the per-instance counterexample to the stated universal lower bound, and a complete
first-principles proof of the Nemirovsky–Yudin minimax complexity lower bound (Theorem 4.5) under
standard Lean axioms.

## Main declarations

- **Closed-ball Minkowski volume ratio and upper complexity bound**:
  `closedBall_add_ball_zero`, `volumeRatioBound_closedBall`, `volumeRatioBound_le_domainRadius`,
  `card_le_domainRadius_of_isPacking`, `approxNicRun_returned_oracleCalls_le`,
  `approxNicRunCoord_returned_oracleCalls_le`, `approxNicRunPiLp_returned_oracleCalls_le`,
  `exists_approxNicRun_returned_stepB_of_le_one`,
  `exists_approxNicRunPiLp_returned_stepB_of_le_one`.
- **Step-(b) floor-radius discrepancy and scale-consistent repairs**:
  `approxNicRun_stepB_infeasible_counterexample`, `feasibleSet_subset_approxRelaxedSet_div`,
  `exists_approxNicRun_returned_unnormalized`, `exists_approxNicRun_returned_normalized`,
  `feasibleSet_subset_approxRelaxedSet_div_piLp`, `exists_approxNicRunPiLp_returned_unnormalized`,
  `exists_approxNicRunPiLp_returned_normalized`.
- **Per-instance lower-bound discrepancy, Nemirovsky–Yudin minimax lower bound, and `Θ(ε^{-n})`
  sandwich**: `approxNicRun_single_call_counterexample`, `nemirovsky_yudin_causal_lower_bound`,
  `nemirovsky_yudin_approxNic_lower_bound`, `approxNic_complexity_sandwich_boxSet_fin_two`,
  `nemirovsky_yudin_causal_lower_bound_piLp`, `nemirovsky_yudin_approxNicPiLp_lower_bound`,
  `approxNicPiLp_complexity_sandwich_boxSet_fin_two`.

## Source correspondence

- Theorem 4.6 (`termination.tex:135-157`):
  `closedBall_add_ball_zero`, `volumeRatioBound_closedBall`, `volumeRatioBound_le_domainRadius`,
  `card_le_domainRadius_of_isPacking`, `approxNicRun_returned_oracleCalls_le`,
  `approxNicRunCoord_returned_oracleCalls_le`, `approxNicRunPiLp_returned_oracleCalls_le`,
  `exists_approxNicRun_returned_stepB_of_le_one`,
  `exists_approxNicRunPiLp_returned_stepB_of_le_one`, `feasibleSet_subset_approxRelaxedSet_div`,
  `exists_approxNicRun_returned_unnormalized`, `exists_approxNicRun_returned_normalized`,
  `feasibleSet_subset_approxRelaxedSet_div_piLp`, `exists_approxNicRunPiLp_returned_unnormalized`,
  `exists_approxNicRunPiLp_returned_normalized`, `approxNicRun_stepB_infeasible_counterexample`.
- Theorem 4.5 (`termination.tex:125-133, 159`):
  `approxNicRun_single_call_counterexample`, `nemirovsky_yudin_causal_lower_bound`,
  `nemirovsky_yudin_approxNic_lower_bound`, `approxNic_complexity_sandwich_boxSet_fin_two`,
  `nemirovsky_yudin_causal_lower_bound_piLp`, `nemirovsky_yudin_approxNicPiLp_lower_bound`,
  `approxNicPiLp_complexity_sandwich_boxSet_fin_two`.

## Formalization notes

- **Modified cut floor radius after constraint normalization (`termination.tex:90-93, 112-123,
  140-146`)**: Normalizing `r` by `ρ(Ω) * L` produces `r_norm = normalizedConstraint Ω L r` with
  Lipschitz constant `L_norm = 1 / ρ(Ω)`. When `ρ(Ω) < 1` (`L_norm > 1`), an iterate `x^k` with
  `r_norm x^k > ε` need only lie at distance `> ε * ρ(Ω)` from the optimal feasible point `x*`, so
  adding a cut with unscaled floor radius `max(‖r_norm(x^k)_+‖ / L_norm, ε)` in step (b) can cut off
  `x*` and empty the relaxed set even when `B_ε(x*) ⊆ Ω`
  (`approxNicRun_stepB_infeasible_counterexample` exhibits `.infeasible 2` on `Ω = [0, 1]` for both
  `L = L_norm = 2` and `L = 1`). Every returning
  run of step-(b) satisfies the literal upper bound `(2 * ρ(Ω) + ε)^n / ε^n` unconditionally
  (`approxNicRun_returned_oracleCalls_le`), step-(b) terminates with an `ε`-approximate solution
  whenever `0 < L ≤ 1` (`exists_approxNicRun_returned_stepB_of_le_one`), and using the
  scale-consistent floor `η = ε / L` (`η = ε * ρ(Ω)` on `r_norm`) guarantees finite `ε`-approximate
  termination for all `L > 0` and `ρ(Ω) > 0` (`exists_approxNicRun_returned_unnormalized`,
  `exists_approxNicRun_returned_normalized`).
- **Minimax quantifier in the complexity lower bound (`termination.tex:126-133`)**: Stated
  per-instance for a fixed problem, `T(ε) ≥ (c / α(Ω))^n / ε^n` fails because a fixed feasible
  instance whose unconstrained objective minimizer `x^0 = solve Ω` already lies in the feasible set
  halts in `T(ε) = 1` oracle call for every `ε > 0` (`approxNicRun_single_call_counterexample`).
  Interpreted as Nemirovsky and Yudin's worst-case (minimax) lower bound over normalized Lipschitz
  problem instances on `Ω` for any deterministic zero-order causal oracle sequence, the bound holds
  with explicit universal constant `c = 1 / 4` (`nemirovsky_yudin_causal_lower_bound`,
  `nemirovsky_yudin_approxNic_lower_bound`).
-/

public section

open Set MeasureTheory
open scoped ENNReal Pointwise

namespace Papers.arxiv_2403_11546

/-! ### 1. Closed-Ball Minkowski Sum and Volumetric Upper Complexity Bound -/

section UpperComplexityBound

section ClosedBallMinkowski

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- In any real normed vector space, the Minkowski sum of a closed ball `Metric.closedBall xBar R`
(`0 ≤ R`) and an open ball `Metric.ball 0 r` (`0 < r`) equals `Metric.ball xBar (R + r)`. -/
theorem closedBall_add_ball_zero (xBar : E) {R r : ℝ} (hR : 0 ≤ R) (hr : 0 < r) :
    Metric.closedBall xBar R + Metric.ball (0 : E) r = Metric.ball xBar (R + r) := by
  ext z
  simp only [Set.mem_add, Metric.mem_closedBall, Metric.mem_ball, dist_eq_norm, sub_zero]
  constructor
  · rintro ⟨u, hu, v, hv, rfl⟩
    calc
      ‖u + v - xBar‖ = ‖(u - xBar) + v‖ := by abel_nf
      _ ≤ ‖u - xBar‖ + ‖v‖ := norm_add_le _ _
      _ < R + r := add_lt_add_of_le_of_lt hu hv
  · intro hz
    have hsum : 0 < R + r := add_pos_of_nonneg_of_pos hR hr
    let t : ℝ := R / (R + r)
    have ht_nn : 0 ≤ t := div_nonneg hR hsum.le
    have h1t_eq : 1 - t = r / (R + r) := by
      dsimp [t]; rw [one_sub_div hsum.ne', add_sub_cancel_left]
    have h1t_pos : 0 < 1 - t := h1t_eq ▸ div_pos hr hsum
    refine ⟨xBar + t • (z - xBar), ?_, (1 - t) • (z - xBar), ?_, ?_⟩
    · rw [add_sub_cancel_left, norm_smul, Real.norm_of_nonneg ht_nn]
      exact (mul_le_mul_of_nonneg_left hz.le ht_nn).trans_eq (div_mul_cancel₀ R hsum.ne')
    · rw [norm_smul, Real.norm_of_nonneg h1t_pos.le, h1t_eq]
      exact (mul_lt_mul_of_pos_left hz (div_pos hr hsum)).trans_eq (div_mul_cancel₀ r hsum.ne')
    · rw [add_assoc, ← add_smul, add_sub_cancel, one_smul, add_sub_cancel]

end ClosedBallMinkowski

section HaarClosedBallBound

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]

/-- Exact additive-Haar volume-ratio formula for a closed ball `Metric.closedBall xBar R` (`0 ≤ R`)
at packing scale `0 < ε`:
`volumeRatioBound μ (Metric.closedBall xBar R) ε = (2 * R + ε) ^ n / ε ^ n` where
`n = Module.finrank ℝ E`. -/
theorem volumeRatioBound_closedBall (μ : Measure E) [Measure.IsAddHaarMeasure μ]
    (xBar : E) {R ε : ℝ} (hR : 0 ≤ R) (hε : 0 < ε) :
    volumeRatioBound μ (Metric.closedBall xBar R) ε =
      (2 * R + ε) ^ Module.finrank ℝ E / ε ^ Module.finrank ℝ E := by
  have hε2 : 0 < ε / 2 := half_pos hε
  have hu_pos : 0 < μ.real (Metric.ball (0 : E) 1) :=
    ENNReal.toReal_pos (Metric.measure_ball_pos μ (0 : E) one_pos).ne' measure_ball_ne_top
  have hreal_ball : ∀ (y : E) {s : ℝ}, 0 < s →
      μ.real (Metric.ball y s) = s ^ Module.finrank ℝ E * μ.real (Metric.ball (0 : E) 1) := by
    intro y s hs
    rw [Measure.real, Measure.addHaar_ball_of_pos μ y hs, ENNReal.toReal_mul,
      ENNReal.toReal_ofReal (pow_nonneg hs.le _), ← Measure.real]
  rw [volumeRatioBound_eq_div_ball μ _ hε, closedBall_add_ball_zero xBar hR hε2,
    hreal_ball xBar (add_pos_of_nonneg_of_pos hR hε2), hreal_ball (0 : E) hε2,
    mul_div_mul_right _ _ hu_pos.ne', ← div_pow, ← div_pow]
  congr 1
  field_simp

/-- For any compact nonempty subset `Ω` of a finite-dimensional real normed space and `0 < ε`,
`volumeRatioBound μ Ω ε ≤ (2 * domainRadius Ω + ε) ^ n / ε ^ n`. -/
theorem volumeRatioBound_le_domainRadius (μ : Measure E) [Measure.IsAddHaarMeasure μ]
    {Ω : Set E} {ε : ℝ} (hΩ : IsCompact Ω) (hne : Ω.Nonempty) (hε : 0 < ε) :
    volumeRatioBound μ Ω ε ≤
      (2 * domainRadius Ω + ε) ^ Module.finrank ℝ E / ε ^ Module.finrank ℝ E := by
  obtain ⟨xBar, -, hsub, -⟩ := exists_mem_closedBall_domainRadius hΩ hne
  exact (volumeRatioBound_mono_set μ hsub Metric.isBounded_closedBall hε).trans_eq
    (volumeRatioBound_closedBall μ xBar (domainRadius_nonneg Ω) hε)

end HaarClosedBallBound

section MeasureFreeUpperBound

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]

/-- Measure-free volumetric bound on `ε`-packings of a compact nonempty domain `Ω`: every
`ε`-packing `P` of `Ω` (`0 < ε`) satisfies
`(P.card : ℝ) ≤ (2 * domainRadius Ω + ε) ^ Module.finrank ℝ E / ε ^ Module.finrank ℝ E`. -/
theorem card_le_domainRadius_of_isPacking {Ω : Set E} {ε : ℝ} {P : Finset E}
    (hΩ : IsCompact Ω) (hne : Ω.Nonempty) (hε : 0 < ε) (hP : IsPacking Ω ε P) :
    (P.card : ℝ) ≤ (2 * domainRadius Ω + ε) ^ Module.finrank ℝ E / ε ^ Module.finrank ℝ E := by
  let _ : MeasurableSpace E := borel E
  have : BorelSpace E := ⟨rfl⟩
  let μ : Measure E := (Module.finBasis ℝ E).addHaar
  exact (card_le_volumeRatioBound_of_isPacking μ hΩ.isBounded hε hP).trans
    (volumeRatioBound_le_domainRadius μ hΩ hne hε)

private lemma isPacking_and_card_le_of_approxNicRunCoord_returned {m : ℕ}
    {Y : Type*} [NormedAddCommGroup Y] [Lattice Y] {coord : Y → Fin m → ℝ}
    {Ω : Set E} {L ε η : ℝ} {r : E → Y} {solve : Set E → E} {k : ℕ} {xStar : E}
    (hΩ : IsCompact Ω) (hη : 0 < η)
    (hsolve : ∀ S ⊆ Ω, IsCompact S → S.Nonempty → solve S ∈ S)
    (hrun : approxNicRunCoord coord Ω L ε η r solve = .returned k xStar) :
    IsApproxSolution Ω (fun z ↦ coord (r z)) ε xStar ∧
      ((k + 1 : ℕ) : ℝ) ≤
        (2 * domainRadius Ω + η) ^ Module.finrank ℝ E / η ^ Module.finrank ℝ E := by
  classical
  let x := approxNicSeq Ω L η r solve
  obtain ⟨hne_k, hrk, rfl, hprior⟩ := approxNicRunCoord_eq_returned_iff.mp hrun
  have hx_mem : ∀ j < k + 1, x j ∈ approxRelaxedSet Ω L η r x j := by
    intro j hj
    dsimp [x]; rw [approxNicSeq_apply]
    rcases Nat.lt_succ_iff_lt_or_eq.mp hj with hlt | hj_eq
    · exact hsolve _ (approxRelaxedSet_subset Ω L η r x j)
        (isCompact_approxRelaxedSet L η r x j hΩ) (hprior j hlt).1
    · rw [hj_eq]
      exact hsolve _ (approxRelaxedSet_subset Ω L η r x k)
        (isCompact_approxRelaxedSet L η r x k hΩ) hne_k
  have hsep : ∀ {i j : ℕ}, i < j → j < k + 1 → η ≤ dist (x j) (x i) := by
    intro i j hij hjk
    have hcut := (mem_approxRelaxedSet_iff.mp (hx_mem j hjk)).2 i hij
    rw [approxCutRadius_def] at hcut
    rw [dist_eq_norm]
    exact (le_max_right _ η).trans hcut
  have hinj : Set.InjOn x (Finset.range (k + 1) : Set ℕ) := by
    intro i hi j hj heq
    rcases lt_trichotomy i j with hij | rfl | hji
    · have hle := hsep hij (Finset.mem_range.mp hj)
      rw [heq, dist_self] at hle; linarith
    · rfl
    · have hle := hsep hji (Finset.mem_range.mp hi)
      rw [heq, dist_self] at hle; linarith
  have hpack : IsPacking Ω η ((Finset.range (k + 1)).image x) := by
    rw [isPacking_iff]
    refine ⟨fun u hu ↦ ?_, Metric.isSeparatedBy_iff.mpr fun u hu v hv hne ↦ ?_⟩
    · rcases Finset.mem_image.mp hu with ⟨j, hj, rfl⟩
      exact (mem_approxRelaxedSet_iff.mp (hx_mem j (Finset.mem_range.mp hj))).1
    · rcases Finset.mem_image.mp (Finset.mem_coe.mp hu) with ⟨i, hi, rfl⟩
      rcases Finset.mem_image.mp (Finset.mem_coe.mp hv) with ⟨j, hj, rfl⟩
      rcases lt_trichotomy i j with hij | rfl | hji
      · rw [dist_comm]; exact hsep hij (Finset.mem_range.mp hj)
      · exact False.elim (hne rfl)
      · exact hsep hji (Finset.mem_range.mp hi)
  have hcard : ((Finset.range (k + 1)).image x).card = k + 1 := by
    rw [Finset.card_image_of_injOn hinj, Finset.card_range]
  have hxStarΩ : x k ∈ Ω :=
    (mem_approxRelaxedSet_iff.mp (hx_mem k (Nat.lt_succ_self k))).1
  have hbound : ((k + 1 : ℕ) : ℝ) ≤
      (2 * domainRadius Ω + η) ^ Module.finrank ℝ E / η ^ Module.finrank ℝ E := by
    rw [← hcard]
    exact card_le_domainRadius_of_isPacking hΩ ⟨x k, hxStarΩ⟩ hη hpack
  exact ⟨isApproxSolution_iff.mpr ⟨hxStarΩ, hrk⟩, hbound⟩

/-- Upper complexity bound on any returning run of step-(b) modified Method NIC (`η = ε`) for any
normed-lattice codomain `Y`: whenever `approxNicRunCoord coord Ω L ε ε r solve = .returned k xStar`
on a compact domain `Ω ⊆ E` with `0 < ε` and a subproblem oracle `solve` selecting points of
nonempty compact subsets of `Ω`, `xStar` is an `ε`-approximate solution,
`approxOracleCallsCoord coord Ω L ε ε r solve = k + 1`, and
`((k + 1 : ℕ) : ℝ) ≤ (2 * domainRadius Ω + ε) ^ Module.finrank ℝ E / ε ^ Module.finrank ℝ E`. -/
theorem approxNicRunCoord_returned_oracleCalls_le {m : ℕ}
    {Y : Type*} [NormedAddCommGroup Y] [Lattice Y] {coord : Y → Fin m → ℝ}
    {Ω : Set E} {L ε : ℝ} {r : E → Y} {solve : Set E → E} {k : ℕ} {xStar : E}
    (hΩ : IsCompact Ω) (hε : 0 < ε)
    (hsolve : ∀ S ⊆ Ω, IsCompact S → S.Nonempty → solve S ∈ S)
    (hrun : approxNicRunCoord coord Ω L ε ε r solve = .returned k xStar) :
    IsApproxSolution Ω (fun z ↦ coord (r z)) ε xStar ∧
      approxOracleCallsCoord coord Ω L ε ε r solve = ((k + 1 : ℕ) : ℕ∞) ∧
      ((k + 1 : ℕ) : ℝ) ≤
        (2 * domainRadius Ω + ε) ^ Module.finrank ℝ E / ε ^ Module.finrank ℝ E := by
  obtain ⟨hsol, hbound⟩ := isPacking_and_card_le_of_approxNicRunCoord_returned hΩ hε hsolve hrun
  have hcalls : approxOracleCallsCoord coord Ω L ε ε r solve = ((k + 1 : ℕ) : ℕ∞) := by
    rw [approxOracleCallsCoord_def, hrun]
  exact ⟨hsol, hcalls, hbound⟩

/-- Upper complexity bound on any returning run of step-(b) modified Method NIC (`η = ε`) for
`PiLp p` constraint codomains (`1 ≤ p ≤ ∞`). -/
theorem approxNicRunPiLp_returned_oracleCalls_le {p : ℝ≥0∞} [Fact (1 ≤ p)] {m : ℕ}
    {Ω : Set E} {L ε : ℝ} {r : E → PiLp p (fun _ : Fin m ↦ ℝ)} {solve : Set E → E}
    {k : ℕ} {xStar : E} (hΩ : IsCompact Ω) (hε : 0 < ε)
    (hsolve : ∀ S ⊆ Ω, IsCompact S → S.Nonempty → solve S ∈ S)
    (hrun : approxNicRunPiLp Ω L ε ε r solve = .returned k xStar) :
    IsApproxSolution Ω (fun z q ↦ (r z).ofLp q) ε xStar ∧
      approxOracleCallsPiLp Ω L ε ε r solve = ((k + 1 : ℕ) : ℕ∞) ∧
      ((k + 1 : ℕ) : ℝ) ≤
        (2 * domainRadius Ω + ε) ^ Module.finrank ℝ E / ε ^ Module.finrank ℝ E := by
  rw [approxNicRunPiLp_def] at hrun
  rw [approxOracleCallsPiLp_def]
  exact approxNicRunCoord_returned_oracleCalls_le hΩ hε hsolve hrun

/-- Upper complexity bound on any returning run of step-(b) modified Method NIC (`η = ε`): whenever
`approxNicRun Ω L ε ε r solve = .returned k xStar` on a compact domain `Ω ⊆ E` with `0 < ε` and a
subproblem oracle `solve` selecting points of nonempty compact subsets of `Ω`, `xStar` is an
`ε`-approximate solution, `approxOracleCalls Ω L ε ε r solve = k + 1`, and
`((k + 1 : ℕ) : ℝ) ≤ (2 * domainRadius Ω + ε) ^ Module.finrank ℝ E / ε ^ Module.finrank ℝ E`. -/
theorem approxNicRun_returned_oracleCalls_le {m : ℕ}
    {Ω : Set E} {L ε : ℝ} {r : E → Fin m → ℝ} {solve : Set E → E} {k : ℕ} {xStar : E}
    (hΩ : IsCompact Ω) (hε : 0 < ε)
    (hsolve : ∀ S ⊆ Ω, IsCompact S → S.Nonempty → solve S ∈ S)
    (hrun : approxNicRun Ω L ε ε r solve = .returned k xStar) :
    IsApproxSolution Ω r ε xStar ∧
      approxOracleCalls Ω L ε ε r solve = ((k + 1 : ℕ) : ℕ∞) ∧
      ((k + 1 : ℕ) : ℝ) ≤
        (2 * domainRadius Ω + ε) ^ Module.finrank ℝ E / ε ^ Module.finrank ℝ E := by
  rw [← approxNicRunCoord_id] at hrun
  rw [← approxOracleCallsCoord_id]
  exact approxNicRunCoord_returned_oracleCalls_le hΩ hε hsolve hrun

end MeasureFreeUpperBound

/-! ### 2. Outer Approximation with Scale-Consistent Floor Radius and Step-(b) Analysis -/

section ScaleConsistentOuterApprox

/-- Outer-approximation invariance for modified Method NIC with floor radius `η ≤ ε / L`: if
`0 < L`, `0 ≤ ε`, `η ≤ ε / L`, `r : X → Fin m → ℝ` is `L`-Lipschitz on `Ω`, and every prior iterate
`x i` (`i < k`) lies in `Ω` and fails `∀ q, r (x i) q ≤ ε`, then
`feasibleSet Ω r ⊆ approxRelaxedSet Ω L η r x k`. -/
theorem feasibleSet_subset_approxRelaxedSet_div {m : ℕ} {X : Type*} [NormedAddCommGroup X]
    {Ω : Set X} {L ε η : ℝ} {r : X → Fin m → ℝ} {x : ℕ → X} {k : ℕ}
    (hL : 0 < L) (hε : 0 ≤ ε) (hη : η ≤ ε / L)
    (hlip : ∀ u ∈ Ω, ∀ v ∈ Ω, ‖r u - r v‖ ≤ L * ‖u - v‖)
    (hx : ∀ i < k, x i ∈ Ω ∧ ¬ ∀ q : Fin m, r (x i) q ≤ ε) :
    feasibleSet Ω r ⊆ approxRelaxedSet Ω L η r x k := by
  intro z hz
  obtain ⟨hzΩ, hrz⟩ := mem_feasibleSet_iff.mp hz
  refine mem_approxRelaxedSet_iff.mpr ⟨hzΩ, fun i hi ↦ ?_⟩
  obtain ⟨hxiΩ, hnot⟩ := hx i hi
  have hnot_sol : ¬ IsApproxSolution Ω r ε (x i) :=
    fun hsol ↦ hnot (isApproxSolution_iff.mp hsol).2
  have hlt_norm : ε < ‖r (x i) ⊔ 0‖ := lt_norm_sup_zero_of_not_isApproxSolution hxiΩ hε hnot_sol
  have hη_lt : η < cutRadius L r (x i) :=
    hη.trans_lt (by rw [cutRadius_def]; exact div_lt_div_of_pos_right hlt_norm hL)
  have hcut : cutRadius L r (x i) ≤ ‖z - x i‖ :=
    isNormInducedCut_iff_cutRadius_le.mp
      (isNormInducedCut_of_lipschitz hL hrz (hlip z hzΩ (x i) hxiΩ))
  rw [approxCutRadius_def, max_eq_left hη_lt.le]
  exact hcut

private lemma exists_approxNicRunCoord_returned_of_outer {m : ℕ} {E Y : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    [NormedAddCommGroup Y] [Lattice Y] {coord : Y → Fin m → ℝ}
    {Ω : Set E} {L ε η : ℝ} {r : E → Y} {f : E → ℝ} {solve : Set E → E}
    (hΩ : IsCompact Ω) (hη : 0 < η)
    (houter : ∀ k, (∀ i < k, approxNicSeq Ω L η r solve i ∈ Ω ∧
        ¬ ∀ q : Fin m, coord (r (approxNicSeq Ω L η r solve i)) q ≤ ε) →
      feasibleSet Ω r ⊆ approxRelaxedSet Ω L η r (approxNicSeq Ω L η r solve) k)
    (hfeas : (feasibleSet Ω r).Nonempty)
    (hsolve : ∀ S ⊆ Ω, IsCompact S → S.Nonempty → solve S ∈ S ∧ IsMinOn f S (solve S)) :
    ∃ k xStar,
      approxNicRunCoord coord Ω L ε η r solve = .returned k xStar ∧
      IsApproxSolution Ω (fun z ↦ coord (r z)) ε xStar ∧
      (∀ z ∈ feasibleSet Ω r, f xStar ≤ f z) ∧
      approxOracleCallsCoord coord Ω L ε η r solve = ((k + 1 : ℕ) : ℕ∞) ∧
      ((k + 1 : ℕ) : ℝ) ≤
        (2 * domainRadius Ω + η) ^ Module.finrank ℝ E / η ^ Module.finrank ℝ E := by
  let x := approxNicSeq Ω L η r solve
  have hx_mem : ∀ i, (approxRelaxedSet Ω L η r x i).Nonempty →
      x i ∈ approxRelaxedSet Ω L η r x i ∧
        IsMinOn f (approxRelaxedSet Ω L η r x i) (x i) := by
    intro i hne
    dsimp [x]; rw [approxNicSeq_apply]
    exact hsolve _ (approxRelaxedSet_subset Ω L η r x i)
      (isCompact_approxRelaxedSet L η r x i hΩ) hne
  have hsolve_mem : ∀ S ⊆ Ω, IsCompact S → S.Nonempty → solve S ∈ S :=
    fun S hS hSc hSne ↦ (hsolve S hS hSc hSne).1
  rcases hrun : approxNicRunCoord coord Ω L ε η r solve with k | ⟨k, xStar⟩ | y
  · obtain ⟨hemp, hprior⟩ := approxNicRunCoord_eq_infeasible_iff.mp hrun
    have hsub := houter k fun i hi ↦
      ⟨(mem_approxRelaxedSet_iff.mp (hx_mem i (hprior i hi).1).1).1, (hprior i hi).2⟩
    exact False.elim ((hfeas.mono hsub).ne_empty hemp)
  · obtain ⟨hsol, hbound_η⟩ :=
      isPacking_and_card_le_of_approxNicRunCoord_returned hΩ hη hsolve_mem hrun
    obtain ⟨hne_k, -, hxStar_eq, hprior⟩ := approxNicRunCoord_eq_returned_iff.mp hrun
    have hsub := houter k fun i hi ↦
      ⟨(mem_approxRelaxedSet_iff.mp (hx_mem i (hprior i hi).1).1).1, (hprior i hi).2⟩
    have hmin_f : ∀ z ∈ feasibleSet Ω r, f xStar ≤ f z := fun z hz ↦ by
      rw [hxStar_eq]
      exact isMinOn_iff.mp (hx_mem k hne_k).2 z (hsub hz)
    have hcalls : approxOracleCallsCoord coord Ω L ε η r solve = ((k + 1 : ℕ) : ℕ∞) := by
      rw [approxOracleCallsCoord_def, hrun]
    exact ⟨k, xStar, rfl, hsol, hmin_f, hcalls, hbound_η⟩
  · obtain ⟨-, hall⟩ := approxNicRunCoord_eq_infinite_iff.mp hrun
    classical
    have hlt_top : normPackingNumber Ω η < ⊤ := normPackingNumber_lt_top_of_isCompact hΩ hη
    obtain ⟨M, hM⟩ := ENat.ne_top_iff_exists.mp hlt_top.ne
    have hx_j : ∀ j < M + 1, x j ∈ approxRelaxedSet Ω L η r x j :=
      fun j _ ↦ (hx_mem j (hall j).1).1
    have hsep : ∀ {i j : ℕ}, i < j → j < M + 1 → η ≤ dist (x j) (x i) := by
      intro i j hij hjM
      have hcut := (mem_approxRelaxedSet_iff.mp (hx_j j hjM)).2 i hij
      rw [approxCutRadius_def] at hcut
      rw [dist_eq_norm]
      exact (le_max_right _ η).trans hcut
    have hinj : Set.InjOn x (Finset.range (M + 1) : Set ℕ) := by
      intro i hi j hj heq
      rcases lt_trichotomy i j with hij | rfl | hji
      · have hle := hsep hij (Finset.mem_range.mp hj); rw [heq, dist_self] at hle; linarith
      · rfl
      · have hle := hsep hji (Finset.mem_range.mp hi); rw [heq, dist_self] at hle; linarith
    have hpack : IsPacking Ω η ((Finset.range (M + 1)).image x) := by
      rw [isPacking_iff]
      refine ⟨fun u hu ↦ ?_, Metric.isSeparatedBy_iff.mpr fun u hu v hv hne ↦ ?_⟩
      · rcases Finset.mem_image.mp hu with ⟨j, hj, rfl⟩
        exact (mem_approxRelaxedSet_iff.mp (hx_j j (Finset.mem_range.mp hj))).1
      · rcases Finset.mem_image.mp (Finset.mem_coe.mp hu) with ⟨i, hi, rfl⟩
        rcases Finset.mem_image.mp (Finset.mem_coe.mp hv) with ⟨j, hj, rfl⟩
        rcases lt_trichotomy i j with hij | rfl | hji
        · rw [dist_comm]; exact hsep hij (Finset.mem_range.mp hj)
        · exact False.elim (hne rfl)
        · exact hsep hji (Finset.mem_range.mp hi)
    have hcard : ((Finset.range (M + 1)).image x).card = M + 1 := by
      rw [Finset.card_image_of_injOn hinj, Finset.card_range]
    have hle : ((M + 1 : ℕ) : ℕ∞) ≤ normPackingNumber Ω η :=
      hcard ▸ card_le_normPackingNumber hpack
    rw [← hM, Nat.cast_le] at hle; omega

/-- Complete finite-termination and complexity guarantee for modified Method NIC with
scale-consistent floor radius `η = ε / L`: for compact `Ω ⊆ E`, `0 < L`, `0 < ε`, `L`-Lipschitz `r`
with `(feasibleSet Ω r).Nonempty`, and a global-minimizing subproblem oracle `solve` for `f`,
`approxNicRun Ω L ε (ε / L) r solve` returns an `ε`-approximate solution `xStar` satisfying
`∀ z ∈ feasibleSet Ω r, f xStar ≤ f z` in `k + 1` oracle calls with
`((k + 1 : ℕ) : ℝ) ≤ (2 * L * domainRadius Ω + ε) ^ n / ε ^ n`. -/
theorem exists_approxNicRun_returned_unnormalized {m : ℕ} {E : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    {Ω : Set E} {L ε : ℝ} {r : E → Fin m → ℝ} {f : E → ℝ} {solve : Set E → E}
    (hΩ : IsCompact Ω) (hL : 0 < L) (hε : 0 < ε)
    (hlip : ∀ u ∈ Ω, ∀ v ∈ Ω, ‖r u - r v‖ ≤ L * ‖u - v‖)
    (hfeas : (feasibleSet Ω r).Nonempty)
    (hsolve : ∀ S ⊆ Ω, IsCompact S → S.Nonempty → solve S ∈ S ∧ IsMinOn f S (solve S)) :
    ∃ k xStar,
      approxNicRun Ω L ε (ε / L) r solve = .returned k xStar ∧
      IsApproxSolution Ω r ε xStar ∧
      (∀ z ∈ feasibleSet Ω r, f xStar ≤ f z) ∧
      approxOracleCalls Ω L ε (ε / L) r solve = ((k + 1 : ℕ) : ℕ∞) ∧
      ((k + 1 : ℕ) : ℝ) ≤
        (2 * L * domainRadius Ω + ε) ^ Module.finrank ℝ E / ε ^ Module.finrank ℝ E := by
  obtain ⟨k, xStar, hrun, hsol, hmin, hcalls, hbound⟩ :=
    exists_approxNicRunCoord_returned_of_outer (coord := id) hΩ (div_pos hε hL)
      (fun k hk ↦ feasibleSet_subset_approxRelaxedSet_div hL hε.le le_rfl hlip hk)
      hfeas hsolve
  rw [approxNicRunCoord_id] at hrun
  rw [approxOracleCallsCoord_id] at hcalls
  have hscale : (2 * domainRadius Ω + ε / L) ^ Module.finrank ℝ E /
      (ε / L) ^ Module.finrank ℝ E =
      (2 * L * domainRadius Ω + ε) ^ Module.finrank ℝ E / ε ^ Module.finrank ℝ E := by
    rw [← div_pow, ← div_pow]; congr 1
    have hL_ne : L ≠ 0 := hL.ne'
    have hε_ne : ε ≠ 0 := hε.ne'
    field_simp
  exact ⟨k, xStar, hrun, hsol, hmin, hcalls, hbound.trans_eq hscale⟩

/-- When `0 < L ≤ 1` (for instance on `normalizedConstraint Ω L₀ r₀` whenever `1 ≤ domainRadius Ω`),
step-(b) modified Method NIC with unscaled floor `η = ε` preserves outer approximation and returns
an `ε`-approximate solution `xStar` satisfying `∀ z ∈ feasibleSet Ω r, f xStar ≤ f z` in `k + 1`
oracle calls with literal upper bound
`((k + 1 : ℕ) : ℝ) ≤ (2 * domainRadius Ω + ε) ^ Module.finrank ℝ E / ε ^ Module.finrank ℝ E`. -/
theorem exists_approxNicRun_returned_stepB_of_le_one {m : ℕ} {E : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    {Ω : Set E} {L ε : ℝ} {r : E → Fin m → ℝ} {f : E → ℝ} {solve : Set E → E}
    (hΩ : IsCompact Ω) (hL_pos : 0 < L) (hL_le : L ≤ 1) (hε : 0 < ε)
    (hlip : ∀ u ∈ Ω, ∀ v ∈ Ω, ‖r u - r v‖ ≤ L * ‖u - v‖)
    (hfeas : (feasibleSet Ω r).Nonempty)
    (hsolve : ∀ S ⊆ Ω, IsCompact S → S.Nonempty → solve S ∈ S ∧ IsMinOn f S (solve S)) :
    ∃ k xStar,
      approxNicRun Ω L ε ε r solve = .returned k xStar ∧
      IsApproxSolution Ω r ε xStar ∧
      (∀ z ∈ feasibleSet Ω r, f xStar ≤ f z) ∧
      approxOracleCalls Ω L ε ε r solve = ((k + 1 : ℕ) : ℕ∞) ∧
      ((k + 1 : ℕ) : ℝ) ≤
        (2 * domainRadius Ω + ε) ^ Module.finrank ℝ E / ε ^ Module.finrank ℝ E := by
  have hη_le : ε ≤ ε / L := by
    rw [le_div_iff₀ hL_pos]
    exact (mul_le_mul_of_nonneg_left hL_le hε.le).trans_eq (mul_one ε)
  obtain ⟨k, xStar, hrun, hsol, hmin, hcalls, hbound⟩ :=
    exists_approxNicRunCoord_returned_of_outer (coord := id) hΩ hε
      (fun k hk ↦ feasibleSet_subset_approxRelaxedSet_div hL_pos hε.le hη_le hlip hk)
      hfeas hsolve
  rw [approxNicRunCoord_id] at hrun
  rw [approxOracleCallsCoord_id] at hcalls
  exact ⟨k, xStar, hrun, hsol, hmin, hcalls, hbound⟩

/-- Scale-invariant complexity upper bound on normalized constraints
`normalizedConstraint Ω L r`: for compact `Ω ⊆ E` with `(interior Ω).Nonempty` in a nontrivial
finite-dimensional real normed space, `0 < L`, `0 < ε`, and `(feasibleSet Ω r).Nonempty`, running
modified Method NIC on `normalizedConstraint Ω L r` with Lipschitz constant `1 / domainRadius Ω`
and floor radius `η = ε * domainRadius Ω` returns an `ε`-approximate solution of
`normalizedConstraint Ω L r` (i.e. `(ε * domainRadius Ω * L)`-approximate for `r`) in `k + 1`
oracle calls with `((k + 1 : ℕ) : ℝ) ≤ (2 + ε) ^ Module.finrank ℝ E / ε ^ Module.finrank ℝ E`. -/
theorem exists_approxNicRun_returned_normalized {m : ℕ} {E : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E] [Nontrivial E]
    {Ω : Set E} {L ε : ℝ} {r : E → Fin m → ℝ} {f : E → ℝ} {solve : Set E → E}
    (hΩ : IsCompact Ω) (hint : (interior Ω).Nonempty) (hL : 0 < L) (hε : 0 < ε)
    (hlip : ∀ u ∈ Ω, ∀ v ∈ Ω, ‖r u - r v‖ ≤ L * ‖u - v‖)
    (hfeas : (feasibleSet Ω r).Nonempty)
    (hsolve : ∀ S ⊆ Ω, IsCompact S → S.Nonempty → solve S ∈ S ∧ IsMinOn f S (solve S)) :
    ∃ k xStar,
      approxNicRun Ω (1 / domainRadius Ω) ε (ε * domainRadius Ω)
        (normalizedConstraint Ω L r) solve = .returned k xStar ∧
      IsApproxSolution Ω (normalizedConstraint Ω L r) ε xStar ∧
      (∀ z ∈ feasibleSet Ω r, f xStar ≤ f z) ∧
      approxOracleCalls Ω (1 / domainRadius Ω) ε (ε * domainRadius Ω)
        (normalizedConstraint Ω L r) solve = ((k + 1 : ℕ) : ℕ∞) ∧
      ((k + 1 : ℕ) : ℝ) ≤
        (2 + ε) ^ Module.finrank ℝ E / ε ^ Module.finrank ℝ E := by
  have hρ : 0 < domainRadius Ω := domainRadius_pos hΩ.isBounded hint
  obtain ⟨hfeas_eq, hlip_norm⟩ := lipschitz_normalizedConstraint hρ hL hlip
  have hL_norm : 0 < 1 / domainRadius Ω := one_div_pos.mpr hρ
  have hη_eq : ε / (1 / domainRadius Ω) = ε * domainRadius Ω := by
    rw [div_div_eq_mul_div, div_one]
  obtain ⟨k, xStar, hrun, hsol, hmin, hcalls, hbound⟩ :=
    exists_approxNicRun_returned_unnormalized hΩ hL_norm hε hlip_norm (hfeas_eq.symm ▸ hfeas) hsolve
  rw [hη_eq] at hrun hcalls
  rw [hfeas_eq] at hmin
  have hsimp : 2 * (1 / domainRadius Ω) * domainRadius Ω + ε = 2 + ε := by
    have hρ_ne : domainRadius Ω ≠ 0 := hρ.ne'; field_simp
  rw [hsimp] at hbound
  exact ⟨k, xStar, hrun, hsol, hmin, hcalls, hbound⟩

/-- `PiLp p` (`1 ≤ p ≤ ∞`) outer-approximation invariance for modified Method NIC with floor radius
`η ≤ ε / L`: if `0 < L`, `0 ≤ ε`, `η ≤ ε / L`, `r : X → PiLp p (fun _ : Fin m ↦ ℝ)` is `L`-Lipschitz
on `Ω`, and every prior iterate `x i` (`i < k`) lies in `Ω` and fails componentwise `ε`-feasibility,
then `feasibleSet Ω r ⊆ approxRelaxedSet Ω L η r x k`. -/
theorem feasibleSet_subset_approxRelaxedSet_div_piLp {p : ℝ≥0∞} [Fact (1 ≤ p)] {m : ℕ}
    {X : Type*} [NormedAddCommGroup X]
    {Ω : Set X} {L ε η : ℝ} {r : X → PiLp p (fun _ : Fin m ↦ ℝ)} {x : ℕ → X} {k : ℕ}
    (hL : 0 < L) (hε : 0 ≤ ε) (hη : η ≤ ε / L)
    (hlip : ∀ u ∈ Ω, ∀ v ∈ Ω, ‖r u - r v‖ ≤ L * ‖u - v‖)
    (hx : ∀ i < k, x i ∈ Ω ∧ ¬ ∀ q : Fin m, (r (x i)).ofLp q ≤ ε) :
    feasibleSet Ω r ⊆ approxRelaxedSet Ω L η r x k := by
  intro z hz
  obtain ⟨hzΩ, hrz⟩ := mem_feasibleSet_iff.mp hz
  refine mem_approxRelaxedSet_iff.mpr ⟨hzΩ, fun i hi ↦ ?_⟩
  obtain ⟨hxiΩ, hnot⟩ := hx i hi
  have hnot_sol : ¬ IsApproxSolution Ω (fun w q ↦ (r w).ofLp q) ε (x i) :=
    fun hsol ↦ hnot (isApproxSolution_iff.mp hsol).2
  have hlt_norm : ε < ‖r (x i) ⊔ 0‖ :=
    lt_norm_sup_zero_piLp_of_not_isApproxSolution hxiΩ hε hnot_sol
  have hη_lt : η < cutRadius L r (x i) :=
    hη.trans_lt (by rw [cutRadius_def]; exact div_lt_div_of_pos_right hlt_norm hL)
  have hcut : cutRadius L r (x i) ≤ ‖z - x i‖ :=
    isNormInducedCut_iff_cutRadius_le.mp
      (isNormInducedCut_of_lipschitz hL hrz (hlip z hzΩ (x i) hxiΩ))
  rw [approxCutRadius_def, max_eq_left hη_lt.le]
  exact hcut

/-- Finite-termination and upper complexity guarantee for `approxNicRunPiLp` (`1 ≤ p ≤ ∞`) with
scale-consistent floor radius `η = ε / L`. -/
theorem exists_approxNicRunPiLp_returned_unnormalized {p : ℝ≥0∞} [Fact (1 ≤ p)] {m : ℕ}
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    {Ω : Set E} {L ε : ℝ} {r : E → PiLp p (fun _ : Fin m ↦ ℝ)} {f : E → ℝ} {solve : Set E → E}
    (hΩ : IsCompact Ω) (hL : 0 < L) (hε : 0 < ε)
    (hlip : ∀ u ∈ Ω, ∀ v ∈ Ω, ‖r u - r v‖ ≤ L * ‖u - v‖)
    (hfeas : (feasibleSet Ω r).Nonempty)
    (hsolve : ∀ S ⊆ Ω, IsCompact S → S.Nonempty → solve S ∈ S ∧ IsMinOn f S (solve S)) :
    ∃ k xStar,
      approxNicRunPiLp Ω L ε (ε / L) r solve = .returned k xStar ∧
      IsApproxSolution Ω (fun z q ↦ (r z).ofLp q) ε xStar ∧
      (∀ z ∈ feasibleSet Ω r, f xStar ≤ f z) ∧
      approxOracleCallsPiLp Ω L ε (ε / L) r solve = ((k + 1 : ℕ) : ℕ∞) ∧
      ((k + 1 : ℕ) : ℝ) ≤
        (2 * L * domainRadius Ω + ε) ^ Module.finrank ℝ E / ε ^ Module.finrank ℝ E := by
  obtain ⟨k, xStar, hrun, hsol, hmin, hcalls, hbound⟩ :=
    exists_approxNicRunCoord_returned_of_outer (coord := WithLp.ofLp) hΩ (div_pos hε hL)
      (fun k hk ↦ feasibleSet_subset_approxRelaxedSet_div_piLp hL hε.le le_rfl hlip hk)
      hfeas hsolve
  rw [← approxNicRunPiLp_def] at hrun
  rw [← approxOracleCallsPiLp_def] at hcalls
  have hscale : (2 * domainRadius Ω + ε / L) ^ Module.finrank ℝ E /
      (ε / L) ^ Module.finrank ℝ E =
      (2 * L * domainRadius Ω + ε) ^ Module.finrank ℝ E / ε ^ Module.finrank ℝ E := by
    rw [← div_pow, ← div_pow]; congr 1
    have hL_ne : L ≠ 0 := hL.ne'
    have hε_ne : ε ≠ 0 := hε.ne'
    field_simp
  exact ⟨k, xStar, hrun, hsol, hmin, hcalls, hbound.trans_eq hscale⟩

/-- Finite-termination and literal upper complexity guarantee for step-(b) `approxNicRunPiLp`
(`1 ≤ p ≤ ∞`, floor `η = ε`) whenever `0 < L ≤ 1`. -/
theorem exists_approxNicRunPiLp_returned_stepB_of_le_one {p : ℝ≥0∞} [Fact (1 ≤ p)] {m : ℕ}
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    {Ω : Set E} {L ε : ℝ} {r : E → PiLp p (fun _ : Fin m ↦ ℝ)} {f : E → ℝ} {solve : Set E → E}
    (hΩ : IsCompact Ω) (hL_pos : 0 < L) (hL_le : L ≤ 1) (hε : 0 < ε)
    (hlip : ∀ u ∈ Ω, ∀ v ∈ Ω, ‖r u - r v‖ ≤ L * ‖u - v‖)
    (hfeas : (feasibleSet Ω r).Nonempty)
    (hsolve : ∀ S ⊆ Ω, IsCompact S → S.Nonempty → solve S ∈ S ∧ IsMinOn f S (solve S)) :
    ∃ k xStar,
      approxNicRunPiLp Ω L ε ε r solve = .returned k xStar ∧
      IsApproxSolution Ω (fun z q ↦ (r z).ofLp q) ε xStar ∧
      (∀ z ∈ feasibleSet Ω r, f xStar ≤ f z) ∧
      approxOracleCallsPiLp Ω L ε ε r solve = ((k + 1 : ℕ) : ℕ∞) ∧
      ((k + 1 : ℕ) : ℝ) ≤
        (2 * domainRadius Ω + ε) ^ Module.finrank ℝ E / ε ^ Module.finrank ℝ E := by
  have hη_le : ε ≤ ε / L := by
    rw [le_div_iff₀ hL_pos]
    exact (mul_le_mul_of_nonneg_left hL_le hε.le).trans_eq (mul_one ε)
  obtain ⟨k, xStar, hrun, hsol, hmin, hcalls, hbound⟩ :=
    exists_approxNicRunCoord_returned_of_outer (coord := WithLp.ofLp) hΩ hε
      (fun k hk ↦ feasibleSet_subset_approxRelaxedSet_div_piLp hL_pos hε.le hη_le hlip hk)
      hfeas hsolve
  rw [← approxNicRunPiLp_def] at hrun
  rw [← approxOracleCallsPiLp_def] at hcalls
  exact ⟨k, xStar, hrun, hsol, hmin, hcalls, hbound⟩

/-- Scale-invariant complexity upper bound on normalized `PiLp p` constraints (`1 ≤ p ≤ ∞`):
running `approxNicRunPiLp` on `normalizedConstraintNormed Ω L r` with Lipschitz constant
`1 / domainRadius Ω` and floor radius `η = ε * domainRadius Ω` returns an `ε`-approximate solution
in `k + 1` oracle calls with `((k + 1 : ℕ) : ℝ) ≤ (2 + ε) ^ n / ε ^ n`. -/
theorem exists_approxNicRunPiLp_returned_normalized {p : ℝ≥0∞} [Fact (1 ≤ p)] {m : ℕ}
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E] [Nontrivial E]
    {Ω : Set E} {L ε : ℝ} {r : E → PiLp p (fun _ : Fin m ↦ ℝ)} {f : E → ℝ} {solve : Set E → E}
    (hΩ : IsCompact Ω) (hint : (interior Ω).Nonempty) (hL : 0 < L) (hε : 0 < ε)
    (hlip : ∀ u ∈ Ω, ∀ v ∈ Ω, ‖r u - r v‖ ≤ L * ‖u - v‖)
    (hfeas : (feasibleSet Ω r).Nonempty)
    (hsolve : ∀ S ⊆ Ω, IsCompact S → S.Nonempty → solve S ∈ S ∧ IsMinOn f S (solve S)) :
    ∃ k xStar,
      approxNicRunPiLp Ω (1 / domainRadius Ω) ε (ε * domainRadius Ω)
        (normalizedConstraintNormed Ω L r) solve = .returned k xStar ∧
      IsApproxSolution Ω (fun z q ↦ (normalizedConstraintNormed Ω L r z).ofLp q) ε xStar ∧
      (∀ z ∈ feasibleSet Ω r, f xStar ≤ f z) ∧
      approxOracleCallsPiLp Ω (1 / domainRadius Ω) ε (ε * domainRadius Ω)
        (normalizedConstraintNormed Ω L r) solve = ((k + 1 : ℕ) : ℕ∞) ∧
      ((k + 1 : ℕ) : ℝ) ≤
        (2 + ε) ^ Module.finrank ℝ E / ε ^ Module.finrank ℝ E := by
  have hρ : 0 < domainRadius Ω := domainRadius_pos hΩ.isBounded hint
  obtain ⟨hfeas_eq, hlip_norm⟩ := lipschitz_normalizedConstraintNormed hρ hL hlip
  have hL_norm : 0 < 1 / domainRadius Ω := one_div_pos.mpr hρ
  have hη_eq : ε / (1 / domainRadius Ω) = ε * domainRadius Ω := by
    rw [div_div_eq_mul_div, div_one]
  obtain ⟨k, xStar, hrun, hsol, hmin, hcalls, hbound⟩ :=
    exists_approxNicRunPiLp_returned_unnormalized hΩ hL_norm hε hlip_norm
      (hfeas_eq.symm ▸ hfeas) hsolve
  rw [hη_eq] at hrun hcalls
  rw [hfeas_eq] at hmin
  have hsimp : 2 * (1 / domainRadius Ω) * domainRadius Ω + ε = 2 + ε := by
    have hρ_ne : domainRadius Ω ≠ 0 := hρ.ne'
    field_simp
  rw [hsimp] at hbound
  exact ⟨k, xStar, hrun, hsol, hmin, hcalls, hbound⟩

end ScaleConsistentOuterApprox

/-! ### 3. Compiling Counterexample to Unscaled Step-(b) Floor When `ρ(Ω) < 1` (Erratum 1) -/

section StepBCounterexample

/-- Compiling counterexample showing that when `domainRadius Ω < 1`, step-(b) modified Method NIC
with unscaled floor radius `η = ε` can cut off the optimal solution and terminate with
`.infeasible 2` (`approxOracleCalls = ⊤`) even when `Ω` is compact with nonempty interior, the
objective and normalized constraint are Lipschitz, and the open `ε`-ball around the unique optimal
solution lies inside `Ω`:
on `Ω = [0, 1] ⊆ Fin 1 → ℝ` (`domainRadius Ω = 1 / 2`, `(interior Ω).Nonempty`), with `1`-Lipschitz
objective `f x = abs (|x 0 - 1 / 2| - 1 / 4)`, `1`-Lipschitz constraint
`r_orig x _ = |x 0 - 1 / 2|`, normalized `2`-Lipschitz constraint
`r_norm = normalizedConstraint Ω 1 r_orig` (`r_norm x _ = 2 * |x 0 - 1 / 2|`), unique optimal
feasible point `x* = 1 / 2`, and `ε = 2 / 5` satisfying `Metric.ball x* ε ⊆ Ω`, every
global-minimizing oracle `solve` yields `approxNicRun Ω 2 (2 / 5) (2 / 5) r_norm solve =
.infeasible 2` and `approxNicRun Ω 1 (2 / 5) (2 / 5) r_norm solve = .infeasible 2`. -/
theorem approxNicRun_stepB_infeasible_counterexample :
    let Ω : Set (Fin 1 → ℝ) := boxSet 0 1
    let f : (Fin 1 → ℝ) → ℝ := fun x ↦ abs (|x 0 - 1 / 2| - 1 / 4)
    let rOrig : (Fin 1 → ℝ) → Fin 1 → ℝ := fun x _ ↦ |x 0 - 1 / 2|
    let rNorm : (Fin 1 → ℝ) → Fin 1 → ℝ := normalizedConstraint Ω 1 rOrig
    let xOpt : Fin 1 → ℝ := fun _ ↦ 1 / 2
    let ε : ℝ := 2 / 5
    IsCompact Ω ∧
      (interior Ω).Nonempty ∧
      domainRadius Ω = 1 / 2 ∧
      LipschitzWith 1 f ∧
      (∀ u ∈ Ω, ∀ v ∈ Ω, ‖rOrig u - rOrig v‖ ≤ 1 * ‖u - v‖) ∧
      (∀ u ∈ Ω, ∀ v ∈ Ω, ‖rNorm u - rNorm v‖ ≤ (1 / domainRadius Ω) * ‖u - v‖) ∧
      feasibleSet Ω rNorm = {xOpt} ∧
      Metric.ball xOpt ε ⊆ Ω ∧
      ∀ solve : Set (Fin 1 → ℝ) → (Fin 1 → ℝ),
        (∀ S ⊆ Ω, IsCompact S → S.Nonempty → solve S ∈ S ∧ IsMinOn f S (solve S)) →
        approxNicRun Ω (1 / domainRadius Ω) ε ε rNorm solve = .infeasible 2 ∧
          approxOracleCalls Ω (1 / domainRadius Ω) ε ε rNorm solve = ⊤ ∧
          approxNicRun Ω 1 ε ε rNorm solve = .infeasible 2 := by
  intro Ω f rOrig rNorm xOpt ε
  have hΩ_compact : IsCompact Ω := isCompact_boxSet 0 1
  have hxOpt_ball : Metric.ball xOpt ε ⊆ Ω := by
    intro y hy
    rw [mem_boxSet_iff]
    intro j
    rw [Fin.fin_one_eq_zero j]
    have hdist : |y 0 - 1 / 2| < 2 / 5 := by
      have h1 := (norm_le_pi_norm (y - xOpt) 0).trans_lt
        (by simpa [Metric.mem_ball, dist_eq_norm] using hy)
      simpa [xOpt, ε, Real.norm_eq_abs] using h1
    rw [abs_lt] at hdist
    simp only [Pi.zero_apply, Pi.one_apply]
    exact ⟨by linarith, by linarith⟩
  have hint : (interior Ω).Nonempty :=
    ⟨xOpt, mem_interior.mpr ⟨Metric.ball xOpt ε, hxOpt_ball, Metric.isOpen_ball,
      Metric.mem_ball_self (by norm_num [ε])⟩⟩
  have hρ : domainRadius Ω = 1 / 2 := by
    have : Nontrivial (Fin 1 → ℝ) := Function.nontrivial
    have heq : Ω = Metric.closedBall xOpt (1 / 2) := by
      ext y
      rw [mem_boxSet_iff, Metric.mem_closedBall, dist_eq_norm,
        pi_norm_le_iff_of_nonneg (by norm_num)]
      refine ⟨fun h i ↦ ?_, fun h i ↦ ?_⟩
      · rw [Fin.fin_one_eq_zero i]
        have hy0 := h 0
        simp only [Pi.zero_apply, Pi.one_apply] at hy0
        rw [Pi.sub_apply, Real.norm_eq_abs, abs_le]
        dsimp [xOpt]; exact ⟨by linarith, by linarith⟩
      · rw [Fin.fin_one_eq_zero i]
        have hy0 := h 0
        rw [Pi.sub_apply, Real.norm_eq_abs, abs_le] at hy0
        dsimp [xOpt] at hy0
        simp only [Pi.zero_apply, Pi.one_apply]
        exact ⟨by linarith, by linarith⟩
    rw [heq]
    exact domainRadius_closedBall xOpt (by norm_num)
  have hf_lip : LipschitzWith 1 f := by
    refine LipschitzWith.of_dist_le_mul fun u v ↦ ?_
    rw [NNReal.coe_one, one_mul, Real.dist_eq]
    have hcoord : |u 0 - v 0| ≤ dist u v := by
      rw [dist_eq_norm]
      simpa [Real.norm_eq_abs] using norm_le_pi_norm (u - v) 0
    have h1 : abs (abs (|u 0 - 1 / 2| - 1 / 4) - abs (|v 0 - 1 / 2| - 1 / 4)) ≤
        abs (|u 0 - 1 / 2| - |v 0 - 1 / 2|) :=
      (abs_abs_sub_abs_le_abs_sub _ _).trans_eq (by ring_nf)
    have h2 : abs (|u 0 - 1 / 2| - |v 0 - 1 / 2|) ≤ |u 0 - v 0| :=
      (abs_abs_sub_abs_le_abs_sub _ _).trans_eq (by ring_nf)
    exact (h1.trans h2).trans hcoord
  have hrOrig_lip : ∀ u ∈ Ω, ∀ v ∈ Ω, ‖rOrig u - rOrig v‖ ≤ 1 * ‖u - v‖ := by
    intro u _ v _; rw [one_mul]
    refine (pi_norm_le_iff_of_nonneg (norm_nonneg (u - v))).mpr fun i ↦ ?_
    have hcoord : |u 0 - v 0| ≤ ‖u - v‖ := by
      simpa [Real.norm_eq_abs] using norm_le_pi_norm (u - v) 0
    have habs : abs (|u 0 - 1 / 2| - |v 0 - 1 / 2|) ≤ |u 0 - v 0| :=
      (abs_abs_sub_abs_le_abs_sub _ _).trans_eq (by ring_nf)
    simpa [rOrig, Real.norm_eq_abs] using habs.trans hcoord
  have hρ_pos : 0 < domainRadius Ω := by linarith
  obtain ⟨hfeas_eq, hrNorm_lip⟩ := lipschitz_normalizedConstraint hρ_pos one_pos hrOrig_lip
  have hfeas_norm : feasibleSet Ω rNorm = {xOpt} := by
    rw [hfeas_eq]
    ext y
    simp only [mem_feasibleSet_iff, Set.mem_singleton_iff]
    constructor
    · rintro ⟨-, hry⟩
      ext i; rw [Fin.fin_one_eq_zero i]
      have h0 : |y 0 - 1 / 2| = 0 := le_antisymm (hry 0) (abs_nonneg _)
      dsimp [xOpt]; linarith [abs_eq_zero.mp h0]
    · rintro rfl
      refine ⟨?_, fun _ ↦ by simp [rOrig, xOpt]⟩
      rw [mem_boxSet_iff]; intro _; simp [xOpt]; norm_num
  have hrNorm_val : ∀ y, rNorm y = fun _ ↦ 2 * |y 0 - 1 / 2| := fun y ↦ by
    ext _; simp [rNorm, normalizedConstraint_apply, hρ, rOrig]; ring
  refine ⟨hΩ_compact, hint, hρ, hf_lip, hrOrig_lip, hrNorm_lip, hfeas_norm, hxOpt_ball, ?_⟩
  intro solve hsolve
  let pL : Fin 1 → ℝ := fun _ ↦ 1 / 4
  let pR : Fin 1 → ℝ := fun _ ↦ 3 / 4
  have hpL_Ω : pL ∈ Ω := by rw [mem_boxSet_iff]; intro _; simp [pL]; norm_num
  have hpR_Ω : pR ∈ Ω := by rw [mem_boxSet_iff]; intro _; simp [pR]; norm_num
  have hfpL : f pL = 0 := by dsimp [f, pL]; norm_num
  have hfpR : f pR = 0 := by dsimp [f, pR]; norm_num
  have hf_zero_iff : ∀ y : Fin 1 → ℝ, f y ≤ 0 ↔ y = pL ∨ y = pR := by
    intro y
    constructor
    · intro hy
      have habs0 : abs (|y 0 - 1 / 2| - 1 / 4) = 0 :=
        le_antisymm hy (abs_nonneg _)
      have h1 : |y 0 - 1 / 2| = 1 / 4 := by linarith [abs_eq_zero.mp habs0]
      rcases eq_or_eq_neg_of_abs_eq h1 with hpos | hneg
      · right; ext i; rw [Fin.fin_one_eq_zero i]; dsimp [pR]; linarith
      · left; ext i; rw [Fin.fin_one_eq_zero i]; dsimp [pL]; linarith
    · rintro (rfl | rfl)
      · exact hfpL.le
      · exact hfpR.le
  have hrun_for_L : ∀ L_val : ℝ, (L_val = 2 ∨ L_val = 1) →
      approxNicRun Ω L_val ε ε rNorm solve = .infeasible 2 := by
    intro L_val hL_cases
    let x := approxNicSeq Ω L_val ε rNorm solve
    have hQ0 : approxRelaxedSet Ω L_val ε rNorm x 0 = Ω := by simp
    have hx0_spec := hsolve Ω subset_rfl hΩ_compact ⟨pL, hpL_Ω⟩
    have hx0_eq : x 0 = solve Ω := by simp [x]
    have hx0_f : f (x 0) ≤ 0 := by
      rw [hx0_eq]; exact (isMinOn_iff.mp hx0_spec.2 pL hpL_Ω).trans_eq hfpL
    have hcut_p : ∀ p : Fin 1 → ℝ, (p = pL ∨ p = pR) →
        2 / 5 ≤ approxCutRadius L_val ε rNorm p ∧ approxCutRadius L_val ε rNorm p ≤ 1 / 2 := by
      intro p hp
      have hrp : ‖rNorm p ⊔ 0‖ = 1 / 2 := by
        have hval : rNorm p = fun _ ↦ (1 / 2 : ℝ) := by
          rw [hrNorm_val]; ext _; rcases hp with rfl | rfl <;> dsimp [pL, pR] <;> norm_num
        rw [hval]
        refine le_antisymm ((pi_norm_le_iff_of_nonneg (by norm_num)).mpr fun i ↦ ?_) ?_
        · rw [pi_sup_zero_apply]; norm_num
        · have h0 := norm_le_pi_norm ((fun _ : Fin 1 ↦ (1 / 2 : ℝ)) ⊔ 0) 0
          rw [pi_sup_zero_apply] at h0; norm_num at h0; exact h0
      rw [approxCutRadius_def, cutRadius_def, hrp]
      rcases hL_cases with rfl | rfl <;> norm_num [ε]
    have hnot_approx_p : ∀ p : Fin 1 → ℝ, (p = pL ∨ p = pR) → ¬ ∀ q : Fin 1, rNorm p q ≤ ε := by
      intro p hp hall
      have h0 := hall 0
      rw [hrNorm_val] at h0
      rcases hp with rfl | rfl <;> dsimp [pL, pR, ε] at h0 <;> linarith
    have hdist_LR : ‖pR - pL‖ = 1 / 2 ∧ ‖pL - pR‖ = 1 / 2 := by
      have h1 : ‖pR - pL‖ = 1 / 2 := by
        refine le_antisymm ((pi_norm_le_iff_of_nonneg (by norm_num)).mpr fun i ↦ ?_) ?_
        · rw [Fin.fin_one_eq_zero i, Pi.sub_apply, Real.norm_eq_abs]; dsimp [pL, pR]; norm_num
        · have h0 := norm_le_pi_norm (pR - pL) 0
          rw [Pi.sub_apply, Real.norm_eq_abs] at h0; dsimp [pL, pR] at h0; norm_num at h0; exact h0
      exact ⟨h1, by rw [norm_sub_rev]; exact h1⟩
    rcases (hf_zero_iff (x 0)).mp hx0_f with hx0_L | hx0_R
    · have hpR_Q1 : pR ∈ approxRelaxedSet Ω L_val ε rNorm x 1 := by
        rw [mem_approxRelaxedSet_iff]
        refine ⟨hpR_Ω, fun i hi ↦ ?_⟩
        have hi0 : i = 0 := by omega
        rw [hi0, hx0_L, hdist_LR.1]
        exact (hcut_p pL (Or.inl rfl)).2
      have hx1_spec := hsolve _ (approxRelaxedSet_subset Ω L_val ε rNorm x 1)
        (isCompact_approxRelaxedSet L_val ε rNorm x 1 hΩ_compact) ⟨pR, hpR_Q1⟩
      have hx1_f : f (x 1) ≤ 0 := by
        dsimp [x]; rw [approxNicSeq_apply]
        exact (isMinOn_iff.mp hx1_spec.2 pR hpR_Q1).trans_eq hfpR
      have hx1_not_L : x 1 ≠ pL := by
        intro heq
        have hmem : pL ∈ approxRelaxedSet Ω L_val ε rNorm x 1 := by
          rw [← heq]; dsimp [x]; rw [approxNicSeq_apply]; exact hx1_spec.1
        have hcut0 := (mem_approxRelaxedSet_iff.mp hmem).2 0 zero_lt_one
        rw [hx0_L, sub_self, norm_zero] at hcut0
        linarith [(hcut_p pL (Or.inl rfl)).1]
      have hx1_R : x 1 = pR := ((hf_zero_iff (x 1)).mp hx1_f).resolve_left hx1_not_L
      have hQ2_empty : approxRelaxedSet Ω L_val ε rNorm x 2 = ∅ := by
        ext z
        simp only [mem_approxRelaxedSet_iff, Set.mem_empty_iff_false, iff_false, not_and]
        intro hzΩ hall
        have hz_box := mem_boxSet_iff.mp hzΩ 0
        simp only [Pi.zero_apply, Pi.one_apply] at hz_box
        have hc0 := hall 0 (by omega)
        have hc1 := hall 1 (by omega)
        rw [hx0_L] at hc0; rw [hx1_R] at hc1
        have h0_ge : 2 / 5 ≤ |z 0 - 1 / 4| := by
          have hle := ((hcut_p pL (Or.inl rfl)).1.trans hc0)
          have hpi : ‖z - pL‖ ≤ |z 0 - 1 / 4| :=
            (pi_norm_le_iff_of_nonneg (abs_nonneg _)).mpr fun i ↦ by
              rw [Fin.fin_one_eq_zero i, Pi.sub_apply, Real.norm_eq_abs]
          exact hle.trans hpi
        have h1_ge : 2 / 5 ≤ |z 0 - 3 / 4| := by
          have hle := ((hcut_p pR (Or.inr rfl)).1.trans hc1)
          have hpi : ‖z - pR‖ ≤ |z 0 - 3 / 4| :=
            (pi_norm_le_iff_of_nonneg (abs_nonneg _)).mpr fun i ↦ by
              rw [Fin.fin_one_eq_zero i, Pi.sub_apply, Real.norm_eq_abs]
          exact hle.trans hpi
        rcases le_or_gt (z 0) (1 / 4) with hz1 | hz1
        · rw [abs_of_nonpos (by linarith)] at h0_ge; linarith
        · rw [abs_of_pos (by linarith)] at h0_ge
          rcases le_or_gt (z 0) (3 / 4) with hz2 | hz2
          · rw [abs_of_nonpos (by linarith)] at h1_ge; linarith
          · rw [abs_of_pos (by linarith)] at h1_ge; linarith
      refine approxNicRun_eq_infeasible_iff.mpr ⟨hQ2_empty, fun i hi ↦ ?_⟩
      interval_cases i
      · refine ⟨?_, ?_⟩
        · change (approxRelaxedSet Ω L_val ε rNorm x 0).Nonempty
          rw [hQ0]; exact ⟨pL, hpL_Ω⟩
        · change ¬ ∀ q : Fin 1, rNorm (x 0) q ≤ ε
          rw [hx0_L]; exact hnot_approx_p pL (Or.inl rfl)
      · refine ⟨⟨pR, hpR_Q1⟩, ?_⟩
        change ¬ ∀ q : Fin 1, rNorm (x 1) q ≤ ε
        rw [hx1_R]; exact hnot_approx_p pR (Or.inr rfl)
    · have hpL_Q1 : pL ∈ approxRelaxedSet Ω L_val ε rNorm x 1 := by
        rw [mem_approxRelaxedSet_iff]
        refine ⟨hpL_Ω, fun i hi ↦ ?_⟩
        have hi0 : i = 0 := by omega
        rw [hi0, hx0_R, hdist_LR.2]
        exact (hcut_p pR (Or.inr rfl)).2
      have hx1_spec := hsolve _ (approxRelaxedSet_subset Ω L_val ε rNorm x 1)
        (isCompact_approxRelaxedSet L_val ε rNorm x 1 hΩ_compact) ⟨pL, hpL_Q1⟩
      have hx1_f : f (x 1) ≤ 0 := by
        dsimp [x]; rw [approxNicSeq_apply]
        exact (isMinOn_iff.mp hx1_spec.2 pL hpL_Q1).trans_eq hfpL
      have hx1_not_R : x 1 ≠ pR := by
        intro heq
        have hmem : pR ∈ approxRelaxedSet Ω L_val ε rNorm x 1 := by
          rw [← heq]; dsimp [x]; rw [approxNicSeq_apply]; exact hx1_spec.1
        have hcut0 := (mem_approxRelaxedSet_iff.mp hmem).2 0 zero_lt_one
        rw [hx0_R, sub_self, norm_zero] at hcut0
        linarith [(hcut_p pR (Or.inr rfl)).1]
      have hx1_L : x 1 = pL := ((hf_zero_iff (x 1)).mp hx1_f).resolve_right hx1_not_R
      have hQ2_empty : approxRelaxedSet Ω L_val ε rNorm x 2 = ∅ := by
        ext z
        simp only [mem_approxRelaxedSet_iff, Set.mem_empty_iff_false, iff_false, not_and]
        intro hzΩ hall
        have hz_box := mem_boxSet_iff.mp hzΩ 0
        simp only [Pi.zero_apply, Pi.one_apply] at hz_box
        have hc0 := hall 0 (by omega)
        have hc1 := hall 1 (by omega)
        rw [hx0_R] at hc0; rw [hx1_L] at hc1
        have h0_ge : 2 / 5 ≤ |z 0 - 3 / 4| := by
          have hle := ((hcut_p pR (Or.inr rfl)).1.trans hc0)
          have hpi : ‖z - pR‖ ≤ |z 0 - 3 / 4| :=
            (pi_norm_le_iff_of_nonneg (abs_nonneg _)).mpr fun i ↦ by
              rw [Fin.fin_one_eq_zero i, Pi.sub_apply, Real.norm_eq_abs]
          exact hle.trans hpi
        have h1_ge : 2 / 5 ≤ |z 0 - 1 / 4| := by
          have hle := ((hcut_p pL (Or.inl rfl)).1.trans hc1)
          have hpi : ‖z - pL‖ ≤ |z 0 - 1 / 4| :=
            (pi_norm_le_iff_of_nonneg (abs_nonneg _)).mpr fun i ↦ by
              rw [Fin.fin_one_eq_zero i, Pi.sub_apply, Real.norm_eq_abs]
          exact hle.trans hpi
        rcases le_or_gt (z 0) (1 / 4) with hz1 | hz1
        · rw [abs_of_nonpos (by linarith)] at h1_ge; linarith
        · rw [abs_of_pos (by linarith)] at h1_ge
          rcases le_or_gt (z 0) (3 / 4) with hz2 | hz2
          · rw [abs_of_nonpos (by linarith)] at h0_ge; linarith
          · rw [abs_of_pos (by linarith)] at h0_ge; linarith
      refine approxNicRun_eq_infeasible_iff.mpr ⟨hQ2_empty, fun i hi ↦ ?_⟩
      interval_cases i
      · refine ⟨?_, ?_⟩
        · change (approxRelaxedSet Ω L_val ε rNorm x 0).Nonempty
          rw [hQ0]; exact ⟨pR, hpR_Ω⟩
        · change ¬ ∀ q : Fin 1, rNorm (x 0) q ≤ ε
          rw [hx0_R]; exact hnot_approx_p pR (Or.inr rfl)
      · refine ⟨⟨pL, hpL_Q1⟩, ?_⟩
        change ¬ ∀ q : Fin 1, rNorm (x 1) q ≤ ε
        rw [hx1_L]; exact hnot_approx_p pL (Or.inl rfl)
  have h1div : 1 / domainRadius Ω = 2 := by rw [hρ]; norm_num
  have hrun2 : approxNicRun Ω (1 / domainRadius Ω) ε ε rNorm solve = .infeasible 2 := by
    rw [h1div]; exact hrun_for_L 2 (Or.inl rfl)
  have hcalls2 : approxOracleCalls Ω (1 / domainRadius Ω) ε ε rNorm solve = ⊤ := by
    rw [approxOracleCalls_def, hrun2]
  exact ⟨hrun2, hcalls2, hrun_for_L 1 (Or.inr rfl)⟩

end StepBCounterexample

/-! ### 4. Per-Instance Disproof (Erratum 2) and Nemirovsky–Yudin Minimax Lower Bound -/

section MinimaxLowerBound

/-- Compiling counterexample to a per-instance universal lower bound in arbitrary dimension `n ≥ 1`
(`[NeZero n]`): on `Ω = [-1, 1]^n` (`domainRadius Ω = 1`, `domainAsphericity Ω = 1`),
with `1`-Lipschitz objective `f x = ‖x‖` and normalized `1`-Lipschitz constraint
`r x _ = ‖x‖ - 1 / 2` (`normalizedConstraint Ω 1 r = r`, `Metric.ball 0 (1 / 2) ⊆ feasibleSet Ω r`),
modified Method NIC with `globalMinOracle f` returns `0` in `approxOracleCalls = 1` oracle call for
every `0 < ε` and every floor `η`, so no constant `c > 0` satisfies
`(c / domainAsphericity Ω) ^ n / ε ^ n ≤ 1` for all `0 < ε ≤ 1 / 2`. -/
theorem approxNicRun_single_call_counterexample {n m : ℕ} [NeZero n] :
    let Ω : Set (Fin n → ℝ) := boxSet (fun _ ↦ -1) (fun _ ↦ 1)
    let f : (Fin n → ℝ) → ℝ := fun x ↦ ‖x‖
    let r : (Fin n → ℝ) → Fin m → ℝ := fun x _ ↦ ‖x‖ - 1 / 2
    IsCompact Ω ∧
      (interior Ω).Nonempty ∧
      domainRadius Ω = 1 ∧
      domainAsphericity Ω = 1 ∧
      LipschitzWith 1 f ∧
      normalizedConstraint Ω 1 r = r ∧
      (∀ u ∈ Ω, ∀ v ∈ Ω, ‖r u - r v‖ ≤ 1 * ‖u - v‖) ∧
      Metric.ball (0 : Fin n → ℝ) (1 / 2) ⊆ feasibleSet Ω r ∧
      (∀ ε > 0, ∀ η : ℝ,
        approxNicRun Ω 1 ε η r (globalMinOracle f) = .returned 0 0 ∧
        approxOracleCalls Ω 1 ε η r (globalMinOracle f) = 1) ∧
      ¬ ∃ c > 0, ∀ ε, 0 < ε → ε ≤ 1 / 2 →
        (c / domainAsphericity Ω) ^ n / ε ^ n ≤ 1 := by
  intro Ω f r
  have hΩ : IsCompact Ω := isCompact_boxSet _ _
  have hball_feas : Metric.ball (0 : Fin n → ℝ) (1 / 2) ⊆ feasibleSet Ω r := by
    intro x hx
    rw [Metric.mem_ball, dist_zero_right] at hx
    refine mem_feasibleSet_iff.mpr ⟨?_, fun _ ↦ by dsimp [r]; linarith⟩
    rw [mem_boxSet_iff]; intro j
    have hj : |x j| < 1 / 2 :=
      (by simpa [Real.norm_eq_abs] using norm_le_pi_norm x j : |x j| ≤ ‖x‖).trans_lt hx
    rw [abs_lt] at hj
    exact ⟨by linarith, by linarith⟩
  have hint : (interior Ω).Nonempty :=
    ⟨0, mem_interior.mpr ⟨Metric.ball 0 (1 / 2), hball_feas.trans (feasibleSet_subset Ω r),
      Metric.isOpen_ball, Metric.mem_ball_self (by norm_num)⟩⟩
  have hρ : domainRadius Ω = 1 := domainRadius_boxSet_symm one_pos
  have hα : domainAsphericity Ω = 1 := domainAsphericity_boxSet_symm one_pos
  have hf_lip : LipschitzWith 1 f := by
    refine LipschitzWith.of_dist_le_mul fun u v ↦ ?_
    rw [NNReal.coe_one, one_mul, Real.dist_eq, dist_eq_norm]
    exact abs_norm_sub_norm_le u v
  have hnorm_eq : normalizedConstraint Ω 1 r = r := by
    ext x q; simp [normalizedConstraint_apply, hρ]
  have hr_lip : ∀ u ∈ Ω, ∀ v ∈ Ω, ‖r u - r v‖ ≤ 1 * ‖u - v‖ := by
    intro u _ v _; rw [one_mul]
    refine (pi_norm_le_iff_of_nonneg (norm_nonneg (u - v))).mpr fun _ ↦ ?_
    simpa [r, Real.norm_eq_abs] using abs_norm_sub_norm_le u v
  have h0_Ω : (0 : Fin n → ℝ) ∈ Ω :=
    (mem_feasibleSet_iff.mp (hball_feas (Metric.mem_ball_self (by norm_num)))).1
  have hmin0 : globalMinOracle f Ω = 0 := by
    obtain ⟨_, hmin⟩ :=
      globalMinOracle_mem_and_isMinOn hΩ ⟨0, h0_Ω⟩ hf_lip.continuous.continuousOn
    have hle0 : ‖globalMinOracle f Ω‖ ≤ 0 := by
      simpa [f] using isMinOn_iff.mp hmin 0 h0_Ω
    exact norm_le_zero_iff.mp hle0
  have hrun_all : ∀ ε > 0, ∀ η : ℝ,
      approxNicRun Ω 1 ε η r (globalMinOracle f) = .returned 0 0 ∧
      approxOracleCalls Ω 1 ε η r (globalMinOracle f) = 1 := by
    intro ε hε η
    have hrun : approxNicRun Ω 1 ε η r (globalMinOracle f) = .returned 0 0 := by
      refine approxNicRun_eq_returned_iff.mpr ⟨?_, ?_, ?_, fun _ hi ↦ by omega⟩
      · rw [approxRelaxedSet_zero]; exact ⟨0, h0_Ω⟩
      · intro _; rw [approxNicSeq_zero, hmin0]; dsimp [r]; norm_num; linarith
      · rw [approxNicSeq_zero, hmin0]
    exact ⟨hrun, by rw [approxOracleCalls_def, hrun]; rfl⟩
  have hno_c : ¬ ∃ c > 0, ∀ ε, 0 < ε → ε ≤ 1 / 2 →
      (c / domainAsphericity Ω) ^ n / ε ^ n ≤ 1 := by
    rintro ⟨c, hc, hall⟩
    let ε₀ : ℝ := min (1 / 2) (c / 2)
    have hε₀_pos : 0 < ε₀ := lt_min (by norm_num) (half_pos hc)
    have hε₀_le : ε₀ ≤ 1 / 2 := min_le_left _ _
    have hle := hall ε₀ hε₀_pos hε₀_le
    rw [hα, div_one, ← div_pow] at hle
    have h2 : (2 : ℝ) ≤ c / ε₀ := by
      rw [le_div_iff₀ hε₀_pos]
      have hmin2 : ε₀ ≤ c / 2 := min_le_right _ _
      linarith
    have hn_pos : 0 < n := NeZero.pos n
    have hpow : (2 : ℝ) ≤ (c / ε₀) ^ n :=
      h2.trans (le_self_pow₀ (by linarith : (1 : ℝ) ≤ c / ε₀) hn_pos.ne')
    linarith
  exact ⟨hΩ, hint, hρ, hα, hf_lip, hnorm_eq, hr_lip, hball_feas, hrun_all, hno_c⟩

private lemma abs_min_sub_min_le (c a b : ℝ) : |min c a - min c b| ≤ |a - b| := by
  rw [abs_sub_le_iff]
  constructor
  · rcases le_total c b with hcb | hbc
    · rw [min_eq_left hcb]; linarith [min_le_left c a, abs_nonneg (a - b)]
    · rw [min_eq_right hbc]; linarith [min_le_right c a, le_abs_self (a - b)]
  · rcases le_total c a with hca | hac
    · rw [min_eq_left hca]; linarith [min_le_left c b, abs_nonneg (a - b)]
    · rw [min_eq_right hac]; linarith [min_le_right c b, neg_le_abs (a - b)]

private lemma exists_interior_point_outside_query_balls {E : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E] [Nontrivial E]
    {Ω : Set E} {ε : ℝ} (y : ℕ → E) {K : ℕ}
    (hΩ : IsCompact Ω) (hint : (interior Ω).Nonempty) (hε : 0 < ε)
    (hK : (K : ℝ) < ((1 / 4) / domainAsphericity Ω) ^ Module.finrank ℝ E /
      ε ^ Module.finrank ℝ E) :
    ∃ xStar : E,
      xStar ∈ interior Ω ∧
        Metric.ball xStar (domainRadius Ω / (4 * domainAsphericity Ω)) ⊆ Ω ∧
        ∀ i < K, 2 * ε * domainRadius Ω ≤ ‖y i - xStar‖ := by
  let ρ : ℝ := domainRadius Ω
  let α : ℝ := domainAsphericity Ω
  let n : ℕ := Module.finrank ℝ E
  have hρ : 0 < ρ := domainRadius_pos hΩ.isBounded hint
  have hα : 0 < α := domainAsphericity_pos hΩ.isBounded hint
  have hin_pos : 0 < Convex.inradius Ω := inradius_pos_of_interior_nonempty hΩ.isBounded hint
  have hin_eq : Convex.inradius Ω = ρ / α := by
    have hdiv := domainAsphericity_eq_div_inradius hΩ.isBounded hint
    change α = ρ / Convex.inradius Ω at hdiv
    field_simp [hα.ne', hin_pos.ne'] at hdiv ⊢
    linarith
  have h34_lt : 3 * ρ / (4 * α) < Convex.inradius Ω := by
    rw [hin_eq]
    have hpos : 0 < ρ / (4 * α) := by positivity
    linarith [show ρ / α - 3 * ρ / (4 * α) = ρ / (4 * α) by field_simp [hα.ne']; ring]
  have hS_in_ne : {t : ℝ | 0 < t ∧ ∃ x ∈ Ω, Metric.ball x t ⊆ Ω}.Nonempty := by
    obtain ⟨z, hz⟩ := hint
    obtain ⟨t, ht, hb⟩ := Metric.mem_nhds_iff.mp (mem_interior_iff_mem_nhds.mp hz)
    exact ⟨t, ht, z, interior_subset hz, hb⟩
  rw [Convex.inradius_def] at h34_lt
  have hbdd_in : BddAbove {t : ℝ | 0 < t ∧ ∃ x ∈ Ω, Metric.ball x t ⊆ Ω} :=
    ⟨Metric.diam Ω / 2, fun t ⟨_, _, _, hsub⟩ ↦ by
      linarith [Convex.two_mul_le_diam_of_ball_subset hΩ.isBounded hsub]⟩
  obtain ⟨r', hr'_mem, h34_lt_r'⟩ := (lt_csSup_iff hbdd_in hS_in_ne).mp h34_lt
  rcases Set.mem_ofPred_eq.mp hr'_mem with ⟨-, x₀, -, hx₀_ball⟩
  let s : ℝ := ρ / (2 * α)
  have hs_pos : 0 < s := by positivity
  let rad : ℝ := 2 * ε * ρ
  have hrad_pos : 0 < rad := by positivity
  let _ : MeasurableSpace E := borel E
  have : BorelSpace E := ⟨rfl⟩
  let μ : Measure E := (Module.finBasis ℝ E).addHaar
  have hu_pos : 0 < μ.real (Metric.ball (0 : E) 1) :=
    ENNReal.toReal_pos (Metric.measure_ball_pos μ (0 : E) one_pos).ne' measure_ball_ne_top
  have hreal_ball : ∀ (z : E) {t : ℝ}, 0 < t →
      μ.real (Metric.ball z t) = t ^ n * μ.real (Metric.ball (0 : E) 1) := by
    intro z t ht
    rw [Measure.real, Measure.addHaar_ball_of_pos μ z ht, ENNReal.toReal_mul,
      ENNReal.toReal_ofReal (pow_nonneg ht.le _), ← Measure.real]
  have hpow_lt : (K : ℝ) * rad ^ n < s ^ n := by
    have hmul := mul_lt_mul_of_pos_right hK (pow_pos hrad_pos n)
    have hrhs : ((1 / 4) / α) ^ n / ε ^ n * rad ^ n = s ^ n := by
      rw [← div_pow, ← mul_pow]
      congr 1
      dsimp [rad, s]
      have hε_ne : ε ≠ 0 := hε.ne'
      have hα_ne : α ≠ 0 := hα.ne'
      field_simp
      ring
    exact hmul.trans_eq hrhs
  let U : Set E := ⋃ i ∈ Finset.range K, Metric.ball (y i) rad
  have hU_meas_lt : μ U < ⊤ :=
    (measure_biUnion_finset_le (Finset.range K) (fun i ↦ Metric.ball (y i) rad)).trans_lt
      (ENNReal.sum_lt_top.mpr fun _ _ ↦ measure_ball_lt_top)
  have hU_vol_lt : μ.real U < μ.real (Metric.ball x₀ s) := by
    have hsubadd : μ.real U ≤ ∑ i ∈ Finset.range K, μ.real (Metric.ball (y i) rad) :=
      measureReal_biUnion_finset_le (Finset.range K) (fun i ↦ Metric.ball (y i) rad)
    have hsum_eq : (∑ i ∈ Finset.range K, μ.real (Metric.ball (y i) rad)) =
        (K : ℝ) * rad ^ n * μ.real (Metric.ball (0 : E) 1) := by
      calc
        (∑ i ∈ Finset.range K, μ.real (Metric.ball (y i) rad))
            = ∑ _i ∈ Finset.range K, (rad ^ n * μ.real (Metric.ball (0 : E) 1)) :=
              Finset.sum_congr rfl fun i _ ↦ hreal_ball (y i) hrad_pos
        _ = (K : ℝ) * rad ^ n * μ.real (Metric.ball (0 : E) 1) := by
            rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul, mul_assoc]
    rw [hreal_ball x₀ hs_pos]
    exact (hsubadd.trans_eq hsum_eq).trans_lt (mul_lt_mul_of_pos_right hpow_lt hu_pos)
  have hdiff_ne : (Metric.ball x₀ s \ U).Nonempty := by
    by_contra hemp
    have hsub : Metric.ball x₀ s ⊆ U := fun z hz ↦ by_contra fun hnot ↦ hemp ⟨z, hz, hnot⟩
    exact hU_vol_lt.not_ge (measureReal_mono hsub hU_meas_lt.ne)
  obtain ⟨xStar, hxStar_s, hxStar_notU⟩ := hdiff_ne
  have hxStar_ball_Ω : Metric.ball xStar (ρ / (4 * α)) ⊆ Ω := by
    intro z hz
    apply hx₀_ball
    rw [Metric.mem_ball] at hz hxStar_s ⊢
    have hsum : s + ρ / (4 * α) = 3 * ρ / (4 * α) := by
      dsimp [s]; field_simp [hα.ne']; ring
    linarith [dist_triangle z xStar x₀]
  have hxStar_int : xStar ∈ interior Ω :=
    mem_interior.mpr ⟨Metric.ball xStar (ρ / (4 * α)), hxStar_ball_Ω, Metric.isOpen_ball,
      Metric.mem_ball_self (by positivity)⟩
  refine ⟨xStar, hxStar_int, hxStar_ball_Ω, fun i hi ↦ ?_⟩
  have hnot_ball : xStar ∉ Metric.ball (y i) rad := fun hmem ↦
    hxStar_notU (Set.mem_iUnion₂.mpr ⟨i, Finset.mem_range.mpr hi, hmem⟩)
  rw [Metric.mem_ball, dist_eq_norm, norm_sub_rev, not_lt] at hnot_ball
  exact hnot_ball

/-- First-principles Nemirovsky–Yudin causal complexity lower bound: in any nontrivial
finite-dimensional real normed space `E`, for any compact `Ω : Set E` with `(interior Ω).Nonempty`,
`[NeZero m]`, `0 < ε`, any constraint-causal zero-order query rule `query`
(`IsConstraintZeroOrderCausal query`), and any `K : ℕ` satisfying
`(K : ℝ) < ((1 / 4) / domainAsphericity Ω) ^ Module.finrank ℝ E / ε ^ Module.finrank ℝ E`, there
exist `xStar ∈ interior Ω`, a `1`-Lipschitz constraint `rOrig : E → Fin m → ℝ`, and its normalized
`(1 / domainRadius Ω)`-Lipschitz counterpart `r = normalizedConstraint Ω 1 rOrig` such that:
1. `Metric.ball xStar (domainRadius Ω / (4 * domainAsphericity Ω)) ⊆ Ω`,
2. `feasibleSet Ω r = {xStar}`, and
3. for every `i < K`, `r (query r i) 0 = 2 * ε > ε`, hence `¬ IsApproxSolution Ω r ε (query r i)`.
-/
theorem nemirovsky_yudin_causal_lower_bound {m : ℕ} [NeZero m] {E : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E] [Nontrivial E]
    {Ω : Set E} {ε : ℝ} {query : (E → Fin m → ℝ) → ℕ → E} {K : ℕ}
    (hΩ : IsCompact Ω) (hint : (interior Ω).Nonempty) (hε : 0 < ε)
    (hCausal : IsConstraintZeroOrderCausal query)
    (hK : (K : ℝ) < ((1 / 4) / domainAsphericity Ω) ^ Module.finrank ℝ E /
      ε ^ Module.finrank ℝ E) :
    ∃ (xStar : E) (rOrig : E → Fin m → ℝ),
      let r := normalizedConstraint Ω 1 rOrig
      xStar ∈ interior Ω ∧
        Metric.ball xStar (domainRadius Ω / (4 * domainAsphericity Ω)) ⊆ Ω ∧
        (∀ u ∈ Ω, ∀ v ∈ Ω, ‖rOrig u - rOrig v‖ ≤ 1 * ‖u - v‖) ∧
        (∀ u ∈ Ω, ∀ v ∈ Ω, ‖r u - r v‖ ≤ (1 / domainRadius Ω) * ‖u - v‖) ∧
        feasibleSet Ω r = {xStar} ∧
        ∀ i < K, r (query r i) 0 = 2 * ε ∧ ¬ IsApproxSolution Ω r ε (query r i) := by
  let ρ : ℝ := domainRadius Ω
  have hρ : 0 < ρ := domainRadius_pos hΩ.isBounded hint
  let rad : ℝ := 2 * ε * ρ
  have hrad_pos : 0 < rad := by positivity
  let r₀ : E → Fin m → ℝ := fun _ _ ↦ 2 * ε
  let y : ℕ → E := query r₀
  obtain ⟨xStar, hxStar_int, hxStar_ball_Ω, hy_dist⟩ :=
    exists_interior_point_outside_query_balls y hΩ hint hε hK
  let rOrig : E → Fin m → ℝ := fun x _ ↦ min rad ‖x - xStar‖
  let r : E → Fin m → ℝ := normalizedConstraint Ω 1 rOrig
  have hrOrig_lip : ∀ u ∈ Ω, ∀ v ∈ Ω, ‖rOrig u - rOrig v‖ ≤ 1 * ‖u - v‖ := by
    intro u _ v _; rw [one_mul]
    refine (pi_norm_le_iff_of_nonneg (norm_nonneg (u - v))).mpr fun _ ↦ ?_
    have hmin := abs_min_sub_min_le rad ‖u - xStar‖ ‖v - xStar‖
    have htri : |‖u - xStar‖ - ‖v - xStar‖| ≤ ‖u - v‖ :=
      (abs_norm_sub_norm_le (u - xStar) (v - xStar)).trans_eq (by congr 1; abel)
    simpa [rOrig, Real.norm_eq_abs] using hmin.trans htri
  obtain ⟨hfeas_eq, hr_lip⟩ := lipschitz_normalizedConstraint hρ one_pos hrOrig_lip
  have hr_apply : ∀ x q, r x q = min (2 * ε) (‖x - xStar‖ / ρ) := by
    intro x q
    dsimp [r, rOrig, rad]
    rw [normalizedConstraint_apply, mul_one]
    rcases le_total (2 * ε * ρ) ‖x - xStar‖ with hle | hle
    · have hle' : 2 * ε ≤ ‖x - xStar‖ / ρ := (le_div_iff₀ hρ).mpr hle
      rw [min_eq_left hle, min_eq_left hle', mul_div_cancel_right₀ (2 * ε) hρ.ne']
    · have hle' : ‖x - xStar‖ / ρ ≤ 2 * ε := (div_le_iff₀ hρ).mpr hle
      rw [min_eq_right hle, min_eq_right hle']
  have hfeas_r : feasibleSet Ω r = {xStar} := by
    rw [hfeas_eq]
    ext x
    simp only [mem_feasibleSet_iff, Set.mem_singleton_iff]
    constructor
    · rintro ⟨-, hrx⟩
      have h0 : min rad ‖x - xStar‖ ≤ 0 := hrx 0
      rcases le_total rad ‖x - xStar‖ with hle | hle
      · rw [min_eq_left hle] at h0; linarith
      · rw [min_eq_right hle] at h0
        exact sub_eq_zero.mp (norm_le_zero_iff.mp h0)
    · rintro rfl
      refine ⟨interior_subset hxStar_int, fun _ ↦ ?_⟩
      dsimp [rOrig]; simp [hrad_pos.le]
  have hy_far : ∀ i < K, r (y i) = r₀ (y i) := by
    intro i hi
    have hdiv : 2 * ε ≤ ‖y i - xStar‖ / ρ := (le_div_iff₀ hρ).mpr (hy_dist i hi)
    ext q
    rw [hr_apply, min_eq_left hdiv]
  have hCausal' := (isConstraintZeroOrderCausal_def query).mp hCausal
  have hquery_eq : ∀ i < K, query r i = y i :=
    fun i hiK ↦ (hCausal' r₀ r i fun j hji ↦ (hy_far j (hji.trans hiK)).symm).symm
  refine ⟨xStar, rOrig, hxStar_int, hxStar_ball_Ω, hrOrig_lip, hr_lip, hfeas_r, fun i hi ↦ ?_⟩
  have hval : r (query r i) 0 = 2 * ε := by
    rw [hquery_eq i hi, hy_far i hi]
  refine ⟨hval, fun hsol ↦ ?_⟩
  have hle := (isApproxSolution_iff.mp hsol).2 0
  linarith

private lemma ball_subset_of_four_mul_asphericity_le {E : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [Nontrivial E]
    {Ω : Set E} {xStar : E} {ε : ℝ} (hΩ : IsCompact Ω) (hint : (interior Ω).Nonempty)
    (hxStar_ball : Metric.ball xStar (domainRadius Ω / (4 * domainAsphericity Ω)) ⊆ Ω)
    (hsmall : 4 * domainAsphericity Ω * ε ≤ 1) :
    Metric.ball xStar (ε * domainRadius Ω) ⊆ Ω := by
  have hρ : 0 < domainRadius Ω := domainRadius_pos hΩ.isBounded hint
  have hα : 0 < domainAsphericity Ω := domainAsphericity_pos hΩ.isBounded hint
  have hrad_le : ε * domainRadius Ω ≤ domainRadius Ω / (4 * domainAsphericity Ω) := by
    rw [le_div_iff₀ (by positivity)]
    calc
      ε * domainRadius Ω * (4 * domainAsphericity Ω)
          = domainRadius Ω * (4 * domainAsphericity Ω * ε) := by ring
      _ ≤ domainRadius Ω * 1 := mul_le_mul_of_nonneg_left hsmall hρ.le
      _ = domainRadius Ω := mul_one _
  exact (Metric.ball_subset_ball hrad_le).trans hxStar_ball

/-- Minimax lower bound for modified Method NIC (with explicit universal constant
`c = 1 / 4 > 0`): for any compact `Ω : Set E` with `(interior Ω).Nonempty` in a nontrivial
finite-dimensional real normed space `E`, `[NeZero m]`, `0 < ε`, and any parameters `(L, η, solve)`
of modified Method NIC, there exist `xStar ∈ interior Ω` and a `1`-Lipschitz constraint
`rOrig : E → Fin m → ℝ` such that `r = normalizedConstraint Ω 1 rOrig` has unique feasible point
`xStar` (`Metric.ball xStar (domainRadius Ω / (4 * domainAsphericity Ω)) ⊆ Ω`, and
`Metric.ball xStar (ε * domainRadius Ω) ⊆ Ω` whenever `4 * domainAsphericity Ω * ε ≤ 1`), and
whenever `approxOracleCalls Ω L ε η r solve = (t : ℕ∞)` is finite,
`((1 / 4) / domainAsphericity Ω) ^ Module.finrank ℝ E / ε ^ Module.finrank ℝ E ≤ (t : ℝ)`. -/
theorem nemirovsky_yudin_approxNic_lower_bound {m : ℕ} [NeZero m] {E : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E] [Nontrivial E]
    {Ω : Set E} {ε : ℝ} (hΩ : IsCompact Ω) (hint : (interior Ω).Nonempty) (hε : 0 < ε)
    (L η : ℝ) (solve : Set E → E) :
    ∃ (xStar : E) (rOrig : E → Fin m → ℝ),
      let r := normalizedConstraint Ω 1 rOrig
      xStar ∈ interior Ω ∧
        Metric.ball xStar (domainRadius Ω / (4 * domainAsphericity Ω)) ⊆ Ω ∧
        (4 * domainAsphericity Ω * ε ≤ 1 →
          Metric.ball xStar (ε * domainRadius Ω) ⊆ Ω) ∧
        (∀ u ∈ Ω, ∀ v ∈ Ω, ‖rOrig u - rOrig v‖ ≤ 1 * ‖u - v‖) ∧
        (∀ u ∈ Ω, ∀ v ∈ Ω, ‖r u - r v‖ ≤ (1 / domainRadius Ω) * ‖u - v‖) ∧
        feasibleSet Ω r = {xStar} ∧
        ∀ t : ℕ, approxOracleCalls Ω L ε η r solve = (t : ℕ∞) →
          ((1 / 4) / domainAsphericity Ω) ^ Module.finrank ℝ E /
            ε ^ Module.finrank ℝ E ≤ (t : ℝ) := by
  let B : ℝ := ((1 / 4) / domainAsphericity Ω) ^ Module.finrank ℝ E / ε ^ Module.finrank ℝ E
  have hα : 0 < domainAsphericity Ω := domainAsphericity_pos hΩ.isBounded hint
  have hB_pos : 0 < B := by dsimp [B]; positivity
  let M : ℕ := ⌈B⌉₊
  have hM_pos : 0 < M := Nat.ceil_pos.mpr hB_pos
  let K : ℕ := M - 1
  have hK_lt_B : (K : ℝ) < B := by
    by_contra hge; push Not at hge; have := Nat.ceil_le.mpr hge; omega
  obtain ⟨xStar, rOrig, hxStar_int, hxStar_ball, hrOrig_lip, hr_lip, hfeas, hfail⟩ :=
    nemirovsky_yudin_causal_lower_bound hΩ hint hε
      (isConstraintZeroOrderCausal_approxNicSeq (Y := Fin m → ℝ) Ω L η solve) hK_lt_B
  refine ⟨xStar, rOrig, hxStar_int, hxStar_ball,
    ball_subset_of_four_mul_asphericity_le hΩ hint hxStar_ball,
    hrOrig_lip, hr_lip, hfeas, fun t ht ↦ ?_⟩
  obtain ⟨k, _, hrun, rfl⟩ := approxOracleCalls_eq_coe_iff.mp ht
  obtain ⟨-, hrk, -, -⟩ := approxNicRun_eq_returned_iff.mp hrun
  have hk_ge : K ≤ k := by
    by_contra hlt; push Not at hlt; linarith [(hfail k hlt).1, hrk 0]
  exact (Nat.le_ceil B).trans (by exact_mod_cast (by omega : M ≤ k + 1))

private lemma boxSet_fin_two_symm_geom :
    IsCompact (boxSet (fun _ : Fin 2 ↦ (-1 : ℝ)) (fun _ ↦ 1)) ∧
      (interior (boxSet (fun _ : Fin 2 ↦ (-1 : ℝ)) (fun _ ↦ 1))).Nonempty ∧
      domainRadius (boxSet (fun _ : Fin 2 ↦ (-1 : ℝ)) (fun _ ↦ 1)) = 1 ∧
      domainAsphericity (boxSet (fun _ : Fin 2 ↦ (-1 : ℝ)) (fun _ ↦ 1)) = 1 := by
  have hball0 : Metric.ball (0 : Fin 2 → ℝ) 1 ⊆ boxSet (fun _ ↦ -1) (fun _ ↦ 1) := fun y hy ↦ by
    rw [Metric.mem_ball, dist_zero_right] at hy; rw [mem_boxSet_iff]; intro j
    have hj : |y j| < 1 :=
      (by simpa [Real.norm_eq_abs] using norm_le_pi_norm y j : |y j| ≤ ‖y‖).trans_lt hy
    rw [abs_lt] at hj; exact ⟨hj.1.le, hj.2.le⟩
  exact ⟨isCompact_boxSet _ _, ⟨0, mem_interior.mpr ⟨Metric.ball 0 1, hball0, Metric.isOpen_ball,
    Metric.mem_ball_self one_pos⟩⟩, domainRadius_boxSet_symm one_pos,
    domainAsphericity_boxSet_symm one_pos⟩

/-- Concrete two-dimensional `Θ(ε^{-2})` complexity sandwich on `Ω = [-1, 1]^2 ⊆ Fin 2 → ℝ`
(`domainRadius Ω = 1`, `domainAsphericity Ω = 1`, so step-(b) floor `η = ε` and normalized Lipschitz
constant `1 / domainRadius Ω = 1` coincide directly with the scale-consistent parameters): for every
`0 < ε ≤ 1 / 4` and every Lipschitz objective `f : (Fin 2 → ℝ) → ℝ`, there exists a `1`-Lipschitz
normalized problem `r = normalizedConstraint Ω 1 rOrig` with unique optimal solution
`xStar ∈ interior Ω` satisfying `Metric.ball xStar ε ⊆ Ω` on which modified Method NIC with
`globalMinOracle f` returns an `ε`-approximate solution in `k + 1` oracle calls satisfying both
`((1 / 4) / domainAsphericity Ω) ^ 2 / ε ^ 2 ≤ ((k + 1 : ℕ) : ℝ)` and
`((k + 1 : ℕ) : ℝ) ≤ (2 * domainRadius Ω + ε) ^ 2 / ε ^ 2`. -/
theorem approxNic_complexity_sandwich_boxSet_fin_two {ε : ℝ} {K_f : NNReal}
    {f : (Fin 2 → ℝ) → ℝ} (hε_pos : 0 < ε) (hε_le : ε ≤ 1 / 4) (hf : LipschitzWith K_f f) :
    let Ω : Set (Fin 2 → ℝ) := boxSet (fun _ ↦ -1) (fun _ ↦ 1)
    ∃ (xStar xApprox : Fin 2 → ℝ) (rOrig : (Fin 2 → ℝ) → Fin 1 → ℝ) (k : ℕ),
      let r := normalizedConstraint Ω 1 rOrig
      xStar ∈ interior Ω ∧
        Metric.ball xStar ε ⊆ Ω ∧
        feasibleSet Ω r = {xStar} ∧
        approxNicRun Ω 1 ε ε r (globalMinOracle f) = .returned k xApprox ∧
        IsApproxSolution Ω r ε xApprox ∧
        f xApprox ≤ f xStar ∧
        ((1 / 4) / domainAsphericity Ω) ^ 2 / ε ^ 2 ≤ ((k + 1 : ℕ) : ℝ) ∧
        ((k + 1 : ℕ) : ℝ) ≤ (2 * domainRadius Ω + ε) ^ 2 / ε ^ 2 := by
  intro Ω
  have : Nontrivial (Fin 2 → ℝ) := Function.nontrivial
  obtain ⟨hΩ, hint, hρ, hα⟩ := boxSet_fin_two_symm_geom
  obtain ⟨xStar, rOrig, hxStar_int, -, hxStar_εball, -, hr_lip, hfeas, hlb⟩ :=
    nemirovsky_yudin_approxNic_lower_bound (m := 1) hΩ hint hε_pos 1 ε (globalMinOracle f)
  have hxStar_ball' : Metric.ball xStar ε ⊆ Ω := by
    have h := hxStar_εball (by rw [hα]; linarith)
    rwa [hρ, mul_one] at h
  have hr_lip1 : ∀ u ∈ Ω, ∀ v ∈ Ω,
      ‖normalizedConstraint Ω 1 rOrig u - normalizedConstraint Ω 1 rOrig v‖ ≤ 1 * ‖u - v‖ := by
    rwa [hρ, div_one] at hr_lip
  obtain ⟨k, xApprox, hrun, hsol, hmin_f, hcalls, hub⟩ :=
    exists_approxNicRun_returned_stepB_of_le_one hΩ one_pos le_rfl hε_pos hr_lip1
      (hfeas ▸ Set.singleton_nonempty xStar)
      (fun _ _ hSc hSne ↦ globalMinOracle_mem_and_isMinOn hSc hSne hf.continuous.continuousOn)
  have hfinrank : Module.finrank ℝ (Fin 2 → ℝ) = 2 := Module.finrank_fin_fun ℝ
  have hlb_k := hlb (k + 1) hcalls
  rw [hfinrank] at hlb_k hub
  exact ⟨xStar, xApprox, rOrig, k, hxStar_int, hxStar_ball', hfeas, hrun, hsol,
    hmin_f xStar (hfeas ▸ Set.mem_singleton xStar), hlb_k, hub⟩

/-- First-principles Nemirovsky–Yudin causal complexity lower bound for `PiLp p` constraint
codomains (`1 ≤ p ≤ ∞`, including Euclidean `p = 2`, `p = 1`, and `p = ∞`): with explicit universal
constant `c = 1 / 4 > 0` independent of `p` and `m ≥ 1`, any zero-order causal query sequence taking
fewer than `((1 / 4) / domainAsphericity Ω)^n / ε^n` evaluations misses a `1`-Lipschitz `PiLp p`
instance whose normalized `(1 / domainRadius Ω)`-Lipschitz counterpart has unique feasible point
`xStar ∈ interior Ω`. -/
theorem nemirovsky_yudin_causal_lower_bound_piLp {p : ℝ≥0∞} [Fact (1 ≤ p)] {m : ℕ} [NeZero m]
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E] [Nontrivial E]
    {Ω : Set E} {ε : ℝ} {query : (E → PiLp p (fun _ : Fin m ↦ ℝ)) → ℕ → E} {K : ℕ}
    (hΩ : IsCompact Ω) (hint : (interior Ω).Nonempty) (hε : 0 < ε)
    (hCausal : IsConstraintZeroOrderCausal query)
    (hK : (K : ℝ) < ((1 / 4) / domainAsphericity Ω) ^ Module.finrank ℝ E /
      ε ^ Module.finrank ℝ E) :
    ∃ (xStar : E) (rOrig : E → PiLp p (fun _ : Fin m ↦ ℝ)),
      let r := normalizedConstraintNormed Ω 1 rOrig
      xStar ∈ interior Ω ∧
        Metric.ball xStar (domainRadius Ω / (4 * domainAsphericity Ω)) ⊆ Ω ∧
        (∀ u ∈ Ω, ∀ v ∈ Ω, ‖rOrig u - rOrig v‖ ≤ 1 * ‖u - v‖) ∧
        (∀ u ∈ Ω, ∀ v ∈ Ω, ‖r u - r v‖ ≤ (1 / domainRadius Ω) * ‖u - v‖) ∧
        feasibleSet Ω r = {xStar} ∧
        ∀ i < K, (r (query r i)).ofLp 0 = 2 * ε ∧
          ¬ IsApproxSolution Ω (fun z q ↦ (r z).ofLp q) ε (query r i) := by
  let ρ : ℝ := domainRadius Ω
  have hρ : 0 < ρ := domainRadius_pos hΩ.isBounded hint
  let rad : ℝ := 2 * ε * ρ
  have hrad_pos : 0 < rad := by positivity
  let r₀ : E → PiLp p (fun _ : Fin m ↦ ℝ) := fun _ ↦ PiLp.single p (0 : Fin m) (2 * ε)
  let y : ℕ → E := query r₀
  obtain ⟨xStar, hxStar_int, hxStar_ball_Ω, hy_dist⟩ :=
    exists_interior_point_outside_query_balls y hΩ hint hε hK
  let rOrig : E → PiLp p (fun _ : Fin m ↦ ℝ) :=
    fun x ↦ PiLp.single p (0 : Fin m) (min rad ‖x - xStar‖)
  let r : E → PiLp p (fun _ : Fin m ↦ ℝ) := normalizedConstraintNormed Ω 1 rOrig
  have hrOrig_lip : ∀ u ∈ Ω, ∀ v ∈ Ω, ‖rOrig u - rOrig v‖ ≤ 1 * ‖u - v‖ := by
    intro u _ v _; rw [one_mul]
    have hdiff : rOrig u - rOrig v =
        PiLp.single p (0 : Fin m) (min rad ‖u - xStar‖ - min rad ‖v - xStar‖) := by
      ext q; by_cases hq : q = 0 <;> simp [rOrig, hq]
    rw [hdiff, PiLp.norm_single p (fun _ : Fin m ↦ ℝ) (0 : Fin m), Real.norm_eq_abs]
    have hmin := abs_min_sub_min_le rad ‖u - xStar‖ ‖v - xStar‖
    have htri : |‖u - xStar‖ - ‖v - xStar‖| ≤ ‖u - v‖ :=
      (abs_norm_sub_norm_le (u - xStar) (v - xStar)).trans_eq (by congr 1; abel)
    exact hmin.trans htri
  obtain ⟨hfeas_eq, hr_lip⟩ := lipschitz_normalizedConstraintNormed hρ one_pos hrOrig_lip
  have hfeas_r : feasibleSet Ω r = {xStar} := by
    rw [hfeas_eq]; ext x
    simp only [mem_feasibleSet_iff, Set.mem_singleton_iff]
    constructor
    · rintro ⟨-, hrx⟩
      have h0 : (rOrig x).ofLp 0 ≤ (0 : PiLp p (fun _ : Fin m ↦ ℝ)).ofLp 0 := hrx 0
      have h0' : min rad ‖x - xStar‖ ≤ 0 := by
        have heq := PiLp.single_apply p ℝ (0 : Fin m) (min rad ‖x - xStar‖) 0
        simp only [↓reduceIte] at heq
        exact heq ▸ h0
      rcases le_total rad ‖x - xStar‖ with hle | hle
      · rw [min_eq_left hle] at h0'; linarith
      · rw [min_eq_right hle] at h0'; exact sub_eq_zero.mp (norm_le_zero_iff.mp h0')
    · rintro rfl
      refine ⟨interior_subset hxStar_int, ?_⟩
      dsimp [rOrig]; rw [sub_self, norm_zero, min_eq_right hrad_pos.le,
        (PiLp.single_eq_zero_iff p (0 : Fin m)).mpr rfl]
  have hy_far : ∀ i < K, r (y i) = r₀ (y i) := by
    intro i hi; ext q
    change (normalizedConstraintNormed Ω 1 rOrig (y i)).ofLp q = (r₀ (y i)).ofLp q
    rw [normalizedConstraintNormed_ofLp_apply, mul_one,
      PiLp.single_apply p ℝ (0 : Fin m), PiLp.single_apply p ℝ (0 : Fin m)]
    split_ifs
    · rw [min_eq_left (hy_dist i hi), mul_div_cancel_right₀ (2 * ε) hρ.ne']
    · exact zero_div ρ
  have hCausal' := (isConstraintZeroOrderCausal_def query).mp hCausal
  have hquery_eq : ∀ i < K, query r i = y i :=
    fun i hiK ↦ (hCausal' r₀ r i fun j hji ↦ (hy_far j (hji.trans hiK)).symm).symm
  refine ⟨xStar, rOrig, hxStar_int, hxStar_ball_Ω, hrOrig_lip, hr_lip, hfeas_r, fun i hi ↦ ?_⟩
  have hval : (r (query r i)).ofLp 0 = 2 * ε := by
    rw [hquery_eq i hi, hy_far i hi]
    have heq := PiLp.single_apply p ℝ (0 : Fin m) (2 * ε) 0
    simpa only [↓reduceIte] using heq
  exact ⟨hval, fun hsol ↦ by linarith [(isApproxSolution_iff.mp hsol).2 0]⟩

/-- Minimax lower bound for `approxNicRunPiLp` (`1 ≤ p ≤ ∞`, with explicit universal constant
`c = 1 / 4 > 0`): for any compact `Ω : Set E` with `(interior Ω).Nonempty` in a nontrivial
finite-dimensional real normed space `E`, `[NeZero m]`, `0 < ε`, and any parameters `(L, η, solve)`,
there exists a normalized `(1 / domainRadius Ω)`-Lipschitz `PiLp p` constraint forcing
`((1 / 4) / domainAsphericity Ω) ^ Module.finrank ℝ E / ε ^ Module.finrank ℝ E ≤ (t : ℝ)` whenever
`approxOracleCallsPiLp Ω L ε η r solve = (t : ℕ∞)`. -/
theorem nemirovsky_yudin_approxNicPiLp_lower_bound {p : ℝ≥0∞} [Fact (1 ≤ p)] {m : ℕ} [NeZero m]
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E] [Nontrivial E]
    {Ω : Set E} {ε : ℝ} (hΩ : IsCompact Ω) (hint : (interior Ω).Nonempty) (hε : 0 < ε)
    (L η : ℝ) (solve : Set E → E) :
    ∃ (xStar : E) (rOrig : E → PiLp p (fun _ : Fin m ↦ ℝ)),
      let r := normalizedConstraintNormed Ω 1 rOrig
      xStar ∈ interior Ω ∧
        Metric.ball xStar (domainRadius Ω / (4 * domainAsphericity Ω)) ⊆ Ω ∧
        (4 * domainAsphericity Ω * ε ≤ 1 →
          Metric.ball xStar (ε * domainRadius Ω) ⊆ Ω) ∧
        (∀ u ∈ Ω, ∀ v ∈ Ω, ‖rOrig u - rOrig v‖ ≤ 1 * ‖u - v‖) ∧
        (∀ u ∈ Ω, ∀ v ∈ Ω, ‖r u - r v‖ ≤ (1 / domainRadius Ω) * ‖u - v‖) ∧
        feasibleSet Ω r = {xStar} ∧
        ∀ t : ℕ, approxOracleCallsPiLp Ω L ε η r solve = (t : ℕ∞) →
          ((1 / 4) / domainAsphericity Ω) ^ Module.finrank ℝ E /
            ε ^ Module.finrank ℝ E ≤ (t : ℝ) := by
  let B : ℝ := ((1 / 4) / domainAsphericity Ω) ^ Module.finrank ℝ E / ε ^ Module.finrank ℝ E
  have hα : 0 < domainAsphericity Ω := domainAsphericity_pos hΩ.isBounded hint
  have hB_pos : 0 < B := by dsimp [B]; positivity
  let M : ℕ := ⌈B⌉₊
  have hM_pos : 0 < M := Nat.ceil_pos.mpr hB_pos
  let K : ℕ := M - 1
  have hK_lt_B : (K : ℝ) < B := by
    by_contra hge; push Not at hge; have := Nat.ceil_le.mpr hge; omega
  obtain ⟨xStar, rOrig, hxStar_int, hxStar_ball, hrOrig_lip, hr_lip, hfeas, hfail⟩ :=
    nemirovsky_yudin_causal_lower_bound_piLp hΩ hint hε
      (isConstraintZeroOrderCausal_approxNicSeq
        (Y := PiLp p (fun _ : Fin m ↦ ℝ)) Ω L η solve) hK_lt_B
  refine ⟨xStar, rOrig, hxStar_int, hxStar_ball,
    ball_subset_of_four_mul_asphericity_le hΩ hint hxStar_ball,
    hrOrig_lip, hr_lip, hfeas, fun t ht ↦ ?_⟩
  obtain ⟨k, _, hrun, rfl⟩ := approxOracleCallsPiLp_eq_coe_iff.mp ht
  obtain ⟨-, hrk, -, -⟩ := approxNicRunPiLp_eq_returned_iff.mp hrun
  have hk_ge : K ≤ k := by
    by_contra hlt; push Not at hlt; linarith [(hfail k hlt).1, hrk 0]
  exact (Nat.le_ceil B).trans (by exact_mod_cast (by omega : M ≤ k + 1))

/-- Concrete two-dimensional `Θ(ε^{-2})` complexity sandwich on `Ω = [-1, 1]^2` for `PiLp p`
constraint codomains across all `1 ≤ p ≤ ∞` (`[NeZero m]`, including Euclidean `p = 2`). -/
theorem approxNicPiLp_complexity_sandwich_boxSet_fin_two {p : ℝ≥0∞} [Fact (1 ≤ p)] {m : ℕ}
    [NeZero m] {ε : ℝ} {K_f : NNReal} {f : (Fin 2 → ℝ) → ℝ}
    (hε_pos : 0 < ε) (hε_le : ε ≤ 1 / 4) (hf : LipschitzWith K_f f) :
    let Ω : Set (Fin 2 → ℝ) := boxSet (fun _ ↦ -1) (fun _ ↦ 1)
    ∃ (xStar xApprox : Fin 2 → ℝ)
      (rOrig : (Fin 2 → ℝ) → PiLp p (fun _ : Fin m ↦ ℝ)) (k : ℕ),
      let r := normalizedConstraintNormed Ω 1 rOrig
      xStar ∈ interior Ω ∧
        Metric.ball xStar ε ⊆ Ω ∧
        feasibleSet Ω r = {xStar} ∧
        approxNicRunPiLp Ω 1 ε ε r (globalMinOracle f) = .returned k xApprox ∧
        IsApproxSolution Ω (fun z q ↦ (r z).ofLp q) ε xApprox ∧
        f xApprox ≤ f xStar ∧
        ((1 / 4) / domainAsphericity Ω) ^ 2 / ε ^ 2 ≤ ((k + 1 : ℕ) : ℝ) ∧
        ((k + 1 : ℕ) : ℝ) ≤ (2 * domainRadius Ω + ε) ^ 2 / ε ^ 2 := by
  intro Ω
  have : Nontrivial (Fin 2 → ℝ) := Function.nontrivial
  obtain ⟨hΩ, hint, hρ, hα⟩ := boxSet_fin_two_symm_geom
  obtain ⟨xStar, rOrig, hxStar_int, -, hxStar_εball, -, hr_lip, hfeas, hlb⟩ :=
    nemirovsky_yudin_approxNicPiLp_lower_bound (p := p) (m := m) hΩ hint hε_pos 1 ε
      (globalMinOracle f)
  have hxStar_ball' : Metric.ball xStar ε ⊆ Ω := by
    have h := hxStar_εball (by rw [hα]; linarith)
    rwa [hρ, mul_one] at h
  have hr_lip1 : ∀ u ∈ Ω, ∀ v ∈ Ω,
      ‖normalizedConstraintNormed Ω 1 rOrig u - normalizedConstraintNormed Ω 1 rOrig v‖ ≤
        1 * ‖u - v‖ := by
    rwa [hρ, div_one] at hr_lip
  obtain ⟨k, xApprox, hrun, hsol, hmin_f, hcalls, hub⟩ :=
    exists_approxNicRunPiLp_returned_stepB_of_le_one hΩ one_pos le_rfl hε_pos hr_lip1
      (hfeas ▸ Set.singleton_nonempty xStar)
      (fun _ _ hSc hSne ↦ globalMinOracle_mem_and_isMinOn hSc hSne hf.continuous.continuousOn)
  have hfinrank : Module.finrank ℝ (Fin 2 → ℝ) = 2 := Module.finrank_fin_fun ℝ
  have hlb_k := hlb (k + 1) hcalls
  rw [hfinrank] at hlb_k hub
  exact ⟨xStar, xApprox, rOrig, k, hxStar_int, hxStar_ball', hfeas, hrun, hsol,
    hmin_f xStar (hfeas ▸ Set.mem_singleton xStar), hlb_k, hub⟩

end MinimaxLowerBound

end UpperComplexityBound

end Papers.arxiv_2403_11546

end
