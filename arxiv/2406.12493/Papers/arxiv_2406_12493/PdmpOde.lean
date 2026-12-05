module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Gaetan Barbet, James MacLaurin, Moshe
   Silverstein, "Large Deviations of Piecewise-Deterministic-Markov-Processes with Application
   to Stochastic Calcium Waves", arXiv:2406.12493v1, https://arxiv.org/abs/2406.12493. Original
   paper copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2406_12493.Defs
public import Papers.arxiv_2406_12493.TrajectoryTopology

import Mathlib.Analysis.Calculus.Deriv.Pi
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Topology.ContinuousMap.Compact
import Mathlib.Topology.MetricSpace.Contracting

/-!
# Global Picard–Lindelöf ODE Flow and Mean-Field Continuation for Coupled PDMPs

Global existence, uniqueness, semigroup property, continuity, and Gronwall growth bounds for the
slow ODE flow of `PdmpSystem`, together with the zero-cost coupled mean-field continuation
operator on `PdmpTrajectory sys`:

1. **Global autonomous Picard–Lindelöf solver**: Banach contraction (`ContractingWith.fixedPoint`)
   on intervals of length $\delta = \frac{1}{2(L + 1)}$ patched inductively over
   $[n\delta, (n+1)\delta]$, with Gronwall uniqueness and perturbation stability.
2. **Slow PDMP ODE flow (`odeFlow`)**: `odeFlow_zero`, `odeFlow_eq_integral`, `odeFlow_unique`,
   `odeFlow_add`, `continuous_odeFlow`, and `odeFlow_norm_le`.
3. **Coupled mean-field zero-cost continuation (`meanFieldContinuation`)**: agrees with `ω₀` on
   $[0, T_0]$, solves the coupled mean-field ODE
   $\dot{z}_\alpha = \lambda_\alpha(x, u)$, $\dot{u} = A(u, x)$ on $[T_0, \infty)$, and incurs
   zero rate cost on $(T_0, \infty)$ (`pdmpRate_meanFieldContinuation_le`).

## Source correspondence

- `Large-Deviations-Calcium-Channels-Final--3.tex`
  (`arXiv:2406.12493v1`), Section 1 & Section 4 (`\label{Theorem Main LDP}` lower bound).
-/

public section

noncomputable section

open Filter MeasureTheory ProbabilityTheory Real Set Topology
open scoped ENNReal NNReal BigOperators Interval

namespace Papers.arxiv_2406_12493

/-! ### 1. Global Autonomous Lipschitz ODE Solver -/

section AutonomousOde

private lemma continuous_of_lipschitz {k : ℕ} {f : (Fin k → ℝ) → (Fin k → ℝ)} {L : ℝ}
    (hL : 0 ≤ L) (hf : ∀ y₁ y₂, ‖f y₁ - f y₂‖ ≤ L * ‖y₁ - y₂‖) : Continuous f := by
  rw [Metric.continuous_iff]
  intro y ε hε
  refine ⟨ε / (L + 1), div_pos hε (by linarith), fun y' hy' ↦ ?_⟩
  rw [dist_eq_norm] at hy' ⊢
  calc ‖f y' - f y‖ ≤ L * ‖y' - y‖ := hf y' y
    _ ≤ (L + 1) * ‖y' - y‖ := mul_le_mul_of_nonneg_right (by linarith) (norm_nonneg _)
    _ < (L + 1) * (ε / (L + 1)) := mul_lt_mul_of_pos_left hy' (by linarith)
    _ = ε := mul_div_cancel₀ _ (by linarith)

private def picardMap {k : ℕ} (f : (Fin k → ℝ) → (Fin k → ℝ)) {L : ℝ} (hL : 0 ≤ L)
    (hf : ∀ y₁ y₂, ‖f y₁ - f y₂‖ ≤ L * ‖y₁ - y₂‖) (y₀ : Fin k → ℝ)
    (u : C(Set.Icc (0 : ℝ) (1 / (2 * (L + 1))), Fin k → ℝ)) :
    C(Set.Icc (0 : ℝ) (1 / (2 * (L + 1))), Fin k → ℝ) where
  toFun t := y₀ + ∫ s in (0 : ℝ)..(t : ℝ),
    f (u (Set.projIcc 0 (1 / (2 * (L + 1))) (by positivity) s))
  continuous_toFun := by
    have hint : ∀ a b : ℝ, IntervalIntegrable
        (fun s : ℝ ↦ f (u (Set.projIcc 0 (1 / (2 * (L + 1))) (by positivity) s))) volume a b :=
      fun a b ↦ ((continuous_of_lipschitz hL hf).comp
        (u.continuous.comp continuous_projIcc)).intervalIntegrable a b
    exact continuous_const.add
      ((intervalIntegral.continuous_primitive hint 0).comp continuous_subtype_val)

private lemma contractingWith_picardMap {k : ℕ} (f : (Fin k → ℝ) → (Fin k → ℝ)) {L : ℝ}
    (hL : 0 ≤ L) (hf : ∀ y₁ y₂, ‖f y₁ - f y₂‖ ≤ L * ‖y₁ - y₂‖) (y₀ : Fin k → ℝ) :
    ContractingWith (1 / 2 : ℝ≥0) (picardMap f hL hf y₀) := by
  let δ : ℝ := 1 / (2 * (L + 1))
  have hδ : 0 < δ := by positivity
  have : CompactSpace (Set.Icc (0 : ℝ) δ) := isCompact_iff_compactSpace.mp isCompact_Icc
  refine ⟨by norm_num, LipschitzWith.of_dist_le_mul fun u v ↦ ?_⟩
  rw [NNReal.coe_div, NNReal.coe_one, NNReal.coe_ofNat,
    ContinuousMap.dist_le (mul_nonneg (by norm_num) dist_nonneg)]
  intro t
  rw [dist_eq_norm]
  simp only [picardMap, ContinuousMap.coe_mk, add_sub_add_left_eq_sub]
  have hu_int : IntervalIntegrable
      (fun s : ℝ ↦ f (u (Set.projIcc 0 δ hδ.le s))) volume 0 (t : ℝ) :=
    ((continuous_of_lipschitz hL hf).comp
      (u.continuous.comp continuous_projIcc)).intervalIntegrable 0 (t : ℝ)
  have hv_int : IntervalIntegrable
      (fun s : ℝ ↦ f (v (Set.projIcc 0 δ hδ.le s))) volume 0 (t : ℝ) :=
    ((continuous_of_lipschitz hL hf).comp
      (v.continuous.comp continuous_projIcc)).intervalIntegrable 0 (t : ℝ)
  rw [← intervalIntegral.integral_sub hu_int hv_int]
  have hbound : ∀ s ∈ Set.uIoc (0 : ℝ) (t : ℝ),
      ‖f (u (Set.projIcc 0 δ hδ.le s)) - f (v (Set.projIcc 0 δ hδ.le s))‖ ≤
        L * dist u v := fun s _ ↦
    (hf _ _).trans (mul_le_mul_of_nonneg_left
      ((dist_eq_norm _ _).symm.trans_le (ContinuousMap.dist_apply_le_dist _)) hL)
  have hint_norm := intervalIntegral.norm_integral_le_of_norm_le_const hbound
  rw [sub_zero, abs_of_nonneg t.2.1] at hint_norm
  calc ‖∫ s in (0 : ℝ)..(t : ℝ),
          (f (u (Set.projIcc 0 δ hδ.le s)) - f (v (Set.projIcc 0 δ hδ.le s)))‖
      ≤ L * dist u v * (t : ℝ) := hint_norm
    _ ≤ L * dist u v * δ := mul_le_mul_of_nonneg_left t.2.2 (mul_nonneg hL dist_nonneg)
    _ = (L * δ) * dist u v := by ring
    _ ≤ (1 / 2 : ℝ) * dist u v := by
        refine mul_le_mul_of_nonneg_right ?_ dist_nonneg
        dsimp only [δ]
        rw [mul_one_div, div_le_div_iff₀ (by positivity) (by norm_num)]
        linarith

private def localOdeSol {k : ℕ} (f : (Fin k → ℝ) → (Fin k → ℝ)) {L : ℝ} (hL : 0 ≤ L)
    (hf : ∀ y₁ y₂, ‖f y₁ - f y₂‖ ≤ L * ‖y₁ - y₂‖) (y₀ : Fin k → ℝ) :
    C(Set.Icc (0 : ℝ) (1 / (2 * (L + 1))), Fin k → ℝ) :=
  let : CompactSpace (Set.Icc (0 : ℝ) (1 / (2 * (L + 1)))) :=
    isCompact_iff_compactSpace.mp isCompact_Icc
  let : Nonempty (Set.Icc (0 : ℝ) (1 / (2 * (L + 1)))) :=
    ⟨⟨0, le_rfl, by positivity⟩⟩
  let : CompleteSpace C(Set.Icc (0 : ℝ) (1 / (2 * (L + 1))), Fin k → ℝ) :=
    (ContinuousMap.isometryEquivBoundedOfCompact _ _).completeSpace
  ContractingWith.fixedPoint (picardMap f hL hf y₀) (contractingWith_picardMap f hL hf y₀)

private lemma localOdeSol_eq {k : ℕ} (f : (Fin k → ℝ) → (Fin k → ℝ)) {L : ℝ} (hL : 0 ≤ L)
    (hf : ∀ y₁ y₂, ‖f y₁ - f y₂‖ ≤ L * ‖y₁ - y₂‖) (y₀ : Fin k → ℝ)
    (t : Set.Icc (0 : ℝ) (1 / (2 * (L + 1)))) :
    localOdeSol f hL hf y₀ t =
      y₀ + ∫ s in (0 : ℝ)..(t : ℝ),
        f (localOdeSol f hL hf y₀ (Set.projIcc 0 (1 / (2 * (L + 1))) (by positivity) s)) := by
  have : CompactSpace (Set.Icc (0 : ℝ) (1 / (2 * (L + 1)))) :=
    isCompact_iff_compactSpace.mp isCompact_Icc
  have : Nonempty (Set.Icc (0 : ℝ) (1 / (2 * (L + 1)))) :=
    ⟨⟨0, le_rfl, by positivity⟩⟩
  have : CompleteSpace C(Set.Icc (0 : ℝ) (1 / (2 * (L + 1))), Fin k → ℝ) :=
    (ContinuousMap.isometryEquivBoundedOfCompact _ _).completeSpace
  have hfix : picardMap f hL hf y₀ (localOdeSol f hL hf y₀) = localOdeSol f hL hf y₀ :=
    (contractingWith_picardMap f hL hf y₀).fixedPoint_isFixedPt
  exact (DFunLike.congr_fun hfix t).symm

private lemma localOdeSol_zero {k : ℕ} (f : (Fin k → ℝ) → (Fin k → ℝ)) {L : ℝ} (hL : 0 ≤ L)
    (hf : ∀ y₁ y₂, ‖f y₁ - f y₂‖ ≤ L * ‖y₁ - y₂‖) (y₀ : Fin k → ℝ) :
    localOdeSol f hL hf y₀ ⟨0, le_rfl, by positivity⟩ = y₀ := by
  rw [localOdeSol_eq]
  simp

private def odeStepState {k : ℕ} (f : (Fin k → ℝ) → (Fin k → ℝ)) {L : ℝ} (hL : 0 ≤ L)
    (hf : ∀ y₁ y₂, ‖f y₁ - f y₂‖ ≤ L * ‖y₁ - y₂‖) (y₀ : Fin k → ℝ) : ℕ → Fin k → ℝ
  | 0 => y₀
  | n + 1 => localOdeSol f hL hf (odeStepState f hL hf y₀ n)
      ⟨1 / (2 * (L + 1)), by positivity, le_rfl⟩

private def autonomousOdeFun {k : ℕ} (f : (Fin k → ℝ) → (Fin k → ℝ)) {L : ℝ} (hL : 0 ≤ L)
    (hf : ∀ y₁ y₂, ‖f y₁ - f y₂‖ ≤ L * ‖y₁ - y₂‖) (y₀ : Fin k → ℝ) (t : ℝ≥0) :
    Fin k → ℝ :=
  let δ : ℝ := 1 / (2 * (L + 1))
  let n : ℕ := ⌊(t : ℝ) / δ⌋₊
  localOdeSol f hL hf (odeStepState f hL hf y₀ n)
    ⟨(t : ℝ) - (n : ℝ) * δ,
      sub_nonneg.mpr ((le_div_iff₀ (by positivity)).mp
        (Nat.floor_le (div_nonneg t.2 (by positivity)))),
      sub_le_iff_le_add'.mpr (by
        have hlt := (div_lt_iff₀ (by positivity)).mp (Nat.lt_floor_add_one ((t : ℝ) / δ))
        linarith)⟩

private lemma autonomousOdeFun_eq_localOdeSol {k : ℕ} (f : (Fin k → ℝ) → (Fin k → ℝ))
    {L : ℝ} (hL : 0 ≤ L) (hf : ∀ y₁ y₂, ‖f y₁ - f y₂‖ ≤ L * ‖y₁ - y₂‖) (y₀ : Fin k → ℝ)
    (m : ℕ) {s : ℝ} (hs1 : (m : ℝ) * (1 / (2 * (L + 1))) ≤ s)
    (hs2 : s ≤ ((m + 1 : ℕ) : ℝ) * (1 / (2 * (L + 1)))) :
    autonomousOdeFun f hL hf y₀ s.toNNReal =
      localOdeSol f hL hf (odeStepState f hL hf y₀ m)
        ⟨s - (m : ℝ) * (1 / (2 * (L + 1))), by linarith, by push_cast at hs2 ⊢; linarith⟩ := by
  let δ : ℝ := 1 / (2 * (L + 1))
  have hδ : 0 < δ := by positivity
  have hs0 : 0 ≤ s := (mul_nonneg (Nat.cast_nonneg m) hδ.le).trans hs1
  have hst : (s.toNNReal : ℝ) = s := Real.coe_toNNReal s hs0
  rcases eq_or_lt_of_le hs2 with heq_top | hlt
  · have hs_coe : (s.toNNReal : ℝ) = ((m + 1 : ℕ) : ℝ) * δ := hst.trans heq_top
    have hn : ⌊(s.toNNReal : ℝ) / δ⌋₊ = m + 1 := by
      rw [hs_coe, mul_div_cancel_right₀ _ hδ.ne']
      exact Nat.floor_natCast (m + 1)
    dsimp only [autonomousOdeFun]
    have hpt : (⟨(s.toNNReal : ℝ) - (⌊(s.toNNReal : ℝ) / δ⌋₊ : ℝ) * δ,
        sub_nonneg.mpr ((le_div_iff₀ (by positivity)).mp
          (Nat.floor_le (div_nonneg s.toNNReal.2 (by positivity)))),
        sub_le_iff_le_add'.mpr (by
          have hlt' := (div_lt_iff₀ (by positivity)).mp
            (Nat.lt_floor_add_one ((s.toNNReal : ℝ) / δ))
          linarith)⟩ : Set.Icc (0 : ℝ) δ) = ⟨0, le_rfl, hδ.le⟩ :=
      Subtype.ext (by dsimp only; rw [hn, hs_coe, sub_self])
    have hstep_eq : odeStepState f hL hf y₀ ⌊(s.toNNReal : ℝ) / δ⌋₊ =
        odeStepState f hL hf y₀ (m + 1) := congrArg (odeStepState f hL hf y₀) hn
    rw [hpt, hstep_eq, localOdeSol_zero, odeStepState]
    congr 1
    exact Subtype.ext (by dsimp only; rw [heq_top]; push_cast; ring)
  · have hn : ⌊(s.toNNReal : ℝ) / δ⌋₊ = m := by
      rw [hst, Nat.floor_eq_iff (div_nonneg hs0 hδ.le)]
      refine ⟨(le_div_iff₀ hδ).mpr hs1, (div_lt_iff₀ hδ).mpr ?_⟩
      simpa [δ] using hlt
    dsimp only [autonomousOdeFun]
    have hpt : (⟨(s.toNNReal : ℝ) - (⌊(s.toNNReal : ℝ) / δ⌋₊ : ℝ) * δ,
        sub_nonneg.mpr ((le_div_iff₀ (by positivity)).mp
          (Nat.floor_le (div_nonneg s.toNNReal.2 (by positivity)))),
        sub_le_iff_le_add'.mpr (by
          have hlt' := (div_lt_iff₀ (by positivity)).mp
            (Nat.lt_floor_add_one ((s.toNNReal : ℝ) / δ))
          linarith)⟩ : Set.Icc (0 : ℝ) δ) =
        ⟨s - (m : ℝ) * (1 / (2 * (L + 1))), by linarith,
          by push_cast at hs2 ⊢; linarith⟩ :=
      Subtype.ext (by dsimp only; rw [hn, hst])
    have hstep_eq : odeStepState f hL hf y₀ ⌊(s.toNNReal : ℝ) / δ⌋₊ =
        odeStepState f hL hf y₀ m := congrArg (odeStepState f hL hf y₀) hn
    rw [hpt, hstep_eq]

private lemma continuous_autonomousOdeFun {k : ℕ} (f : (Fin k → ℝ) → (Fin k → ℝ))
    {L : ℝ} (hL : 0 ≤ L) (hf : ∀ y₁ y₂, ‖f y₁ - f y₂‖ ≤ L * ‖y₁ - y₂‖) (y₀ : Fin k → ℝ) :
    Continuous (autonomousOdeFun f hL hf y₀) := by
  let δ : ℝ := 1 / (2 * (L + 1))
  have hδ : 0 < δ := by positivity
  have hstep : ∀ N : ℕ, ContinuousOn (autonomousOdeFun f hL hf y₀)
      {t : ℝ≥0 | (t : ℝ) ≤ (N : ℝ) * δ} := by
    intro N
    induction N with
    | zero =>
      have hset : {t : ℝ≥0 | (t : ℝ) ≤ ((0 : ℕ) : ℝ) * δ} = {0} := by
        ext t
        simp only [Nat.cast_zero, zero_mul, Set.mem_ofPred_eq, Set.mem_singleton_iff]
        exact ⟨fun ht ↦ NNReal.coe_injective (le_antisymm ht t.2), fun ht ↦ by simp [ht]⟩
      rw [hset]
      exact continuousOn_singleton (autonomousOdeFun f hL hf y₀) (0 : ℝ≥0)
    | succ N ih =>
      let S₁ : Set ℝ≥0 := {t : ℝ≥0 | (t : ℝ) ≤ (N : ℝ) * δ}
      let S₂ : Set ℝ≥0 := {t : ℝ≥0 | (N : ℝ) * δ ≤ (t : ℝ) ∧ (t : ℝ) ≤ ((N + 1 : ℕ) : ℝ) * δ}
      have hunion : {t : ℝ≥0 | (t : ℝ) ≤ ((N + 1 : ℕ) : ℝ) * δ} = S₁ ∪ S₂ := by
        ext t
        simp only [S₁, S₂, Set.mem_ofPred_eq, Set.mem_union]
        constructor
        · intro ht
          rcases le_total (t : ℝ) ((N : ℝ) * δ) with h | h
          · exact Or.inl h
          · exact Or.inr ⟨h, ht⟩
        · rintro (ht | ⟨_, ht⟩)
          · exact ht.trans (mul_le_mul_of_nonneg_right (by exact_mod_cast Nat.le_succ N) hδ.le)
          · exact ht
      have hS₁ : IsClosed S₁ := isClosed_le NNReal.continuous_coe continuous_const
      have hS₂ : IsClosed S₂ :=
        (isClosed_le continuous_const NNReal.continuous_coe).inter
          (isClosed_le NNReal.continuous_coe continuous_const)
      have hcon₂ : ContinuousOn (autonomousOdeFun f hL hf y₀) S₂ := by
        let g : ℝ≥0 → Set.Icc (0 : ℝ) δ := fun t ↦
          Set.projIcc 0 δ hδ.le ((t : ℝ) - (N : ℝ) * δ)
        have hg_cont : Continuous g :=
          continuous_projIcc.comp (NNReal.continuous_coe.sub continuous_const)
        refine ((localOdeSol f hL hf (odeStepState f hL hf y₀ N)).continuous.comp
          hg_cont).continuousOn.congr fun t ht ↦ ?_
        have ht2 : (t : ℝ) ≤ ((N : ℝ) + 1) * δ := by simpa [S₂] using ht.2
        have heq := autonomousOdeFun_eq_localOdeSol f hL hf y₀ N ht.1 ht.2
        rw [Real.toNNReal_coe] at heq
        rw [heq]
        congr 1
        exact (Set.projIcc_of_mem hδ.le
          ⟨sub_nonneg.mpr ht.1, sub_le_iff_le_add'.mpr (by linarith [ht2])⟩).symm
      rw [hunion]
      exact ih.union_of_isClosed hcon₂ hS₁ hS₂
  rw [continuous_iff_continuousAt]
  intro t₀
  obtain ⟨N, hN⟩ := exists_nat_gt ((t₀ : ℝ) / δ)
  have ht₀ : (t₀ : ℝ) < (N : ℝ) * δ := (div_lt_iff₀ hδ).mp hN
  let U : Set ℝ≥0 := {t : ℝ≥0 | (t : ℝ) < (N : ℝ) * δ}
  have hU_open : IsOpen U := isOpen_lt NNReal.continuous_coe continuous_const
  have hU_sub : U ⊆ {t : ℝ≥0 | (t : ℝ) ≤ (N : ℝ) * δ} :=
    fun _ ht ↦ le_of_lt (show (_ : ℝ) < _ from ht)
  exact ((hstep N).mono hU_sub).continuousAt (hU_open.mem_nhds ht₀)

private def autonomousOdeFlow {k : ℕ} (f : (Fin k → ℝ) → (Fin k → ℝ)) {L : ℝ} (hL : 0 ≤ L)
    (hf : ∀ y₁ y₂, ‖f y₁ - f y₂‖ ≤ L * ‖y₁ - y₂‖) (y₀ : Fin k → ℝ) :
    C(ℝ≥0, Fin k → ℝ) :=
  ⟨autonomousOdeFun f hL hf y₀, continuous_autonomousOdeFun f hL hf y₀⟩

private lemma autonomousOdeFlow_zero {k : ℕ} (f : (Fin k → ℝ) → (Fin k → ℝ)) {L : ℝ} (hL : 0 ≤ L)
    (hf : ∀ y₁ y₂, ‖f y₁ - f y₂‖ ≤ L * ‖y₁ - y₂‖) (y₀ : Fin k → ℝ) :
    autonomousOdeFlow f hL hf y₀ 0 = y₀ := by
  have heq := autonomousOdeFun_eq_localOdeSol f hL hf y₀ 0 (s := 0) (by simp) (by positivity)
  rw [Real.toNNReal_zero] at heq
  change autonomousOdeFun f hL hf y₀ 0 = y₀
  rw [heq]
  simpa [odeStepState] using localOdeSol_zero f hL hf y₀

private lemma continuous_f_comp_flow {k : ℕ} (f : (Fin k → ℝ) → (Fin k → ℝ)) {L : ℝ} (hL : 0 ≤ L)
    (hf : ∀ y₁ y₂, ‖f y₁ - f y₂‖ ≤ L * ‖y₁ - y₂‖) (u : C(ℝ≥0, Fin k → ℝ)) :
    Continuous fun s : ℝ ↦ f (u s.toNNReal) :=
  (continuous_of_lipschitz hL hf).comp (u.continuous.comp continuous_real_toNNReal)

private lemma intervalIntegrable_f_comp_flow {k : ℕ} (f : (Fin k → ℝ) → (Fin k → ℝ))
    {L : ℝ} (hL : 0 ≤ L) (hf : ∀ y₁ y₂, ‖f y₁ - f y₂‖ ≤ L * ‖y₁ - y₂‖)
    (u : C(ℝ≥0, Fin k → ℝ)) (a b : ℝ) :
    IntervalIntegrable (fun s : ℝ ↦ f (u s.toNNReal)) volume a b :=
  (continuous_f_comp_flow f hL hf u).intervalIntegrable a b

private lemma autonomousOdeFlow_eq_integral {k : ℕ} (f : (Fin k → ℝ) → (Fin k → ℝ))
    {L : ℝ} (hL : 0 ≤ L) (hf : ∀ y₁ y₂, ‖f y₁ - f y₂‖ ≤ L * ‖y₁ - y₂‖) (y₀ : Fin k → ℝ)
    (t : ℝ≥0) (j : Fin k) :
    autonomousOdeFlow f hL hf y₀ t j = y₀ j +
      ∫ s in (0 : ℝ)..(t : ℝ), f (autonomousOdeFlow f hL hf y₀ s.toNNReal) j := by
  let δ : ℝ := 1 / (2 * (L + 1))
  have hδ : 0 < δ := by positivity
  let u := autonomousOdeFlow f hL hf y₀
  have hvec : ∀ N : ℕ, ∀ r : ℝ≥0, (r : ℝ) ≤ (N : ℝ) * δ →
      u r = y₀ + ∫ s in (0 : ℝ)..(r : ℝ), f (u s.toNNReal) := by
    intro N
    induction N with
    | zero =>
      intro r hr
      have hr0 : r = 0 := NNReal.coe_injective (le_antisymm (by simpa using hr) r.2)
      subst hr0
      simp [u, autonomousOdeFlow_zero]
    | succ N ih =>
      intro r hr
      rcases le_or_gt (r : ℝ) ((N : ℝ) * δ) with hrN | hrN
      · exact ih r hrN
      · let rN : ℝ≥0 := Real.toNNReal ((N : ℝ) * δ)
        have hrN_coe : (rN : ℝ) = (N : ℝ) * δ :=
          Real.coe_toNNReal _ (mul_nonneg (Nat.cast_nonneg N) hδ.le)
        have hihN : u rN = y₀ + ∫ s in (0 : ℝ)..((N : ℝ) * δ), f (u s.toNNReal) := by
          have h := ih rN hrN_coe.le
          rwa [hrN_coe] at h
        have hrN_state : u rN = odeStepState f hL hf y₀ N := by
          have heq := autonomousOdeFun_eq_localOdeSol f hL hf y₀ N
            le_rfl (mul_le_mul_of_nonneg_right (by exact_mod_cast Nat.le_succ N) hδ.le)
          change autonomousOdeFun f hL hf y₀ rN = _
          rw [heq]
          simpa using localOdeSol_zero f hL hf (odeStepState f hL hf y₀ N)
        have hadj := intervalIntegral.integral_add_adjacent_intervals
          (intervalIntegrable_f_comp_flow f hL hf u 0 ((N : ℝ) * δ))
          (intervalIntegrable_f_comp_flow f hL hf u ((N : ℝ) * δ) (r : ℝ))
        have hsub_eq :
            (∫ s in ((N : ℝ) * δ)..(r : ℝ), f (u s.toNNReal)) =
              ∫ x in (0 : ℝ)..((r : ℝ) - (N : ℝ) * δ),
                f (localOdeSol f hL hf (odeStepState f hL hf y₀ N)
                  (Set.projIcc 0 δ hδ.le x)) := by
          have hcongr : EqOn (fun s : ℝ ↦ f (u s.toNNReal))
              (fun s : ℝ ↦ f (localOdeSol f hL hf (odeStepState f hL hf y₀ N)
                (Set.projIcc 0 δ hδ.le (s - (N : ℝ) * δ))))
              (Set.uIcc ((N : ℝ) * δ) (r : ℝ)) := by
            intro s hs
            rw [Set.uIcc_of_le hrN.le] at hs
            have hs_le : s ≤ ((N + 1 : ℕ) : ℝ) * δ := hs.2.trans hr
            have heq := autonomousOdeFun_eq_localOdeSol f hL hf y₀ N hs.1 hs_le
            change f (autonomousOdeFun f hL hf y₀ s.toNNReal) = _
            rw [heq]
            congr 2
            exact (Set.projIcc_of_mem hδ.le ⟨sub_nonneg.mpr hs.1,
              sub_le_iff_le_add'.mpr (by push_cast at hs_le ⊢; linarith)⟩).symm
          rw [intervalIntegral.integral_congr hcongr]
          simpa [sub_self] using (intervalIntegral.integral_comp_sub_right
            (fun x : ℝ ↦ f (localOdeSol f hL hf (odeStepState f hL hf y₀ N)
              (Set.projIcc 0 δ hδ.le x))) ((N : ℝ) * δ)
            (a := (N : ℝ) * δ) (b := (r : ℝ)))
        have hloc := localOdeSol_eq f hL hf (odeStepState f hL hf y₀ N)
          ⟨(r : ℝ) - (N : ℝ) * δ, sub_nonneg.mpr hrN.le,
            sub_le_iff_le_add'.mpr (by push_cast at hr ⊢; linarith)⟩
        have hur : u r = localOdeSol f hL hf (odeStepState f hL hf y₀ N)
            ⟨(r : ℝ) - (N : ℝ) * δ, sub_nonneg.mpr hrN.le,
              sub_le_iff_le_add'.mpr (by push_cast at hr ⊢; linarith)⟩ := by
          have heq := autonomousOdeFun_eq_localOdeSol f hL hf y₀ N hrN.le hr
          rwa [Real.toNNReal_coe] at heq
        rw [← hadj, hsub_eq, ← add_assoc, ← hihN, hrN_state, hur, hloc]
  obtain ⟨N, hN⟩ := exists_nat_ge ((t : ℝ) / δ)
  have htN : (t : ℝ) ≤ (N : ℝ) * δ := (div_le_iff₀ hδ).mp hN
  have hvec_t := congrFun (hvec N t htN) j
  rw [hvec_t, Pi.add_apply]
  congr 1
  exact ((ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin k ↦ ℝ) j).intervalIntegral_comp_comm
    (intervalIntegrable_f_comp_flow f hL hf u 0 (t : ℝ))).symm

private lemma hasDerivWithinAt_pi_of_coord_ode {ι : Type*} [Finite ι]
    {f : ℝ → ι → ℝ} {f' : ι → ℝ} {s : Set ℝ} {x : ℝ}
    (h : ∀ i, HasDerivWithinAt (fun r ↦ f r i) (f' i) s x) :
    HasDerivWithinAt f f' s x := by
  have := Fintype.ofFinite ι
  rw [hasDerivWithinAt_iff_hasFDerivWithinAt]
  have hpi : HasFDerivWithinAt (fun r i ↦ f r i)
      (ContinuousLinearMap.pi fun i ↦ ContinuousLinearMap.toSpanSingleton ℝ (f' i)) s x :=
    hasFDerivWithinAt_pi.mpr fun i ↦ (h i).hasFDerivWithinAt
  convert hpi using 1
  ext y
  simp

private lemma hasDerivWithinAt_of_integral_eq_Icc {k : ℕ} (f : (Fin k → ℝ) → (Fin k → ℝ))
    {L : ℝ} (hL : 0 ≤ L) (hf : ∀ y₁ y₂, ‖f y₁ - f y₂‖ ≤ L * ‖y₁ - y₂‖)
    (u : C(ℝ≥0, Fin k → ℝ)) (y₀ : Fin k → ℝ) (T : ℝ≥0)
    (hu : ∀ t ≤ T, ∀ j : Fin k, u t j = y₀ j + ∫ s in (0 : ℝ)..(t : ℝ), f (u s.toNNReal) j)
    {r : ℝ} (hr : r ∈ Set.Ico (0 : ℝ) (T : ℝ)) :
    HasDerivWithinAt (fun s : ℝ ↦ u s.toNNReal) (f (u r.toNNReal)) (Set.Ici r) r := by
  refine hasDerivWithinAt_pi_of_coord_ode fun j ↦ ?_
  have hcont : Continuous fun s : ℝ ↦ f (u s.toNNReal) j :=
    (continuous_apply j).comp (continuous_f_comp_flow f hL hf u)
  have hd := (intervalIntegral.integral_hasDerivAt_right
    (hcont.intervalIntegrable 0 r) hcont.stronglyMeasurable.stronglyMeasurableAtFilter
    hcont.continuousAt).hasDerivWithinAt (s := Set.Ici r)
  refine (hd.const_add (y₀ j)).congr_of_eventuallyEq_of_mem ?_ (show r ∈ Set.Ici r from le_rfl)
  have hlt : r < (T : ℝ) := hr.2
  have hnhds : Set.Ico r (T : ℝ) ∈ 𝓝[Set.Ici r] r := Ico_mem_nhdsGE hlt
  filter_upwards [hnhds] with s hs
  have hs0 : 0 ≤ s := hr.1.trans hs.1
  have hsT : s.toNNReal ≤ T := Real.toNNReal_le_iff_le_coe.mpr hs.2.le
  have heq := hu s.toNNReal hsT j
  rwa [Real.coe_toNNReal s hs0] at heq

private lemma ode_gronwall_sub_le {k : ℕ} (f₁ f₂ : (Fin k → ℝ) → (Fin k → ℝ))
    {L₁ L₂ : ℝ} (hL₁ : 0 ≤ L₁) (hL₂ : 0 ≤ L₂)
    (hf₁ : ∀ y₁ y₂, ‖f₁ y₁ - f₁ y₂‖ ≤ L₁ * ‖y₁ - y₂‖)
    (hf₂ : ∀ y₁ y₂, ‖f₂ y₁ - f₂ y₂‖ ≤ L₂ * ‖y₁ - y₂‖)
    (u₁ u₂ : C(ℝ≥0, Fin k → ℝ)) (y₁ y₂ : Fin k → ℝ) (T : ℝ≥0)
    (hu₁ : ∀ t ≤ T, ∀ j : Fin k, u₁ t j = y₁ j + ∫ s in (0 : ℝ)..(t : ℝ), f₁ (u₁ s.toNNReal) j)
    (hu₂ : ∀ t ≤ T, ∀ j : Fin k, u₂ t j = y₂ j + ∫ s in (0 : ℝ)..(t : ℝ), f₂ (u₂ s.toNNReal) j)
    {η : ℝ} (hη : ∀ y, ‖f₁ y - f₂ y‖ ≤ η)
    {t : ℝ≥0} (ht : t ≤ T) :
    ‖u₁ t - u₂ t‖ ≤ gronwallBound ‖y₁ - y₂‖ L₁ η (t : ℝ) := by
  let g : ℝ → ℝ≥0 → Fin k → ℝ := fun _ _ ↦ 0
  let φ : ℝ → Fin k → ℝ := fun r ↦ u₁ r.toNNReal - u₂ r.toNNReal
  let φ' : ℝ → Fin k → ℝ := fun r ↦ f₁ (u₁ r.toNNReal) - f₂ (u₂ r.toNNReal)
  have hφ_cont : ContinuousOn φ (Set.Icc 0 (T : ℝ)) :=
    ((u₁.continuous.comp continuous_real_toNNReal).sub
      (u₂.continuous.comp continuous_real_toNNReal)).continuousOn
  have hφ_deriv : ∀ r ∈ Set.Ico (0 : ℝ) (T : ℝ),
      HasDerivWithinAt φ (φ' r) (Set.Ici r) r := fun r hr ↦
    (hasDerivWithinAt_of_integral_eq_Icc f₁ hL₁ hf₁ u₁ y₁ T hu₁ hr).sub
      (hasDerivWithinAt_of_integral_eq_Icc f₂ hL₂ hf₂ u₂ y₂ T hu₂ hr)
  have hφ0 : ‖φ 0‖ ≤ ‖y₁ - y₂‖ := by
    have h0 : φ 0 = y₁ - y₂ := by
      ext j
      simp only [φ, Pi.sub_apply, Real.toNNReal_zero]
      have h1 := hu₁ 0 (zero_le : 0 ≤ T) j
      have h2 := hu₂ 0 (zero_le : 0 ≤ T) j
      simp only [NNReal.coe_zero, intervalIntegral.integral_same, add_zero] at h1 h2
      rw [h1, h2]
    simp [h0]
  have hbound : ∀ r ∈ Set.Ico (0 : ℝ) (T : ℝ), ‖φ' r‖ ≤ L₁ * ‖φ r‖ + η := fun r _ ↦ by
    calc ‖f₁ (u₁ r.toNNReal) - f₂ (u₂ r.toNNReal)‖
        ≤ ‖f₁ (u₁ r.toNNReal) - f₁ (u₂ r.toNNReal)‖ +
            ‖f₁ (u₂ r.toNNReal) - f₂ (u₂ r.toNNReal)‖ := norm_sub_le_norm_sub_add_norm_sub _ _ _
      _ ≤ L₁ * ‖u₁ r.toNNReal - u₂ r.toNNReal‖ + η :=
          add_le_add (hf₁ _ _) (hη _)
  have hgron := norm_le_gronwallBound_of_norm_deriv_right_le hφ_cont hφ_deriv hφ0 hbound
    (t : ℝ) ⟨t.2, NNReal.coe_le_coe.mpr ht⟩
  simpa [φ, Real.toNNReal_coe] using hgron

private lemma autonomousOdeFlow_unique {k : ℕ} (f : (Fin k → ℝ) → (Fin k → ℝ))
    {L : ℝ} (hL : 0 ≤ L) (hf : ∀ y₁ y₂, ‖f y₁ - f y₂‖ ≤ L * ‖y₁ - y₂‖)
    (y₀ : Fin k → ℝ) (u : C(ℝ≥0, Fin k → ℝ)) (T : ℝ≥0)
    (hu : ∀ t ≤ T, ∀ j : Fin k, u t j = y₀ j + ∫ s in (0 : ℝ)..(t : ℝ), f (u s.toNNReal) j)
    {t : ℝ≥0} (ht : t ≤ T) :
    u t = autonomousOdeFlow f hL hf y₀ t := by
  have hle := ode_gronwall_sub_le f f hL hL hf hf u (autonomousOdeFlow f hL hf y₀) y₀ y₀ T hu
    (fun s _ j ↦ autonomousOdeFlow_eq_integral f hL hf y₀ s j)
    (η := 0) (fun y ↦ by simp) ht
  simp only [sub_self, norm_zero, gronwallBound_ε0_δ0, norm_le_zero_iff, sub_eq_zero] at hle
  exact hle

end AutonomousOde

/-! ### 2. Global Picard–Lindelöf Slow ODE Flow for `PdmpSystem` -/

section SlowOdeFlow

private lemma drift_lipschitz_fixed_conc {M d m : ℕ} (sys : PdmpSystem M d m) (x : Fin d → ℝ)
    (u₁ u₂ : Fin m → ℝ) :
    ‖sys.drift u₁ x - sys.drift u₂ x‖ ≤ sys.lipschitzConst * ‖u₁ - u₂‖ := by
  simpa using sys.drift_lipschitz u₁ x u₂ x

/-- Global Picard–Lindelöf flow $t \mapsto u(t)$ solving the slow ODE
$u(t) = u_0 + \int_0^t A(u(s), x)\,ds$ for fixed concentration $x \in \mathbb{R}^d$. -/
def odeFlow {M d m : ℕ} (sys : PdmpSystem M d m) (x : Fin d → ℝ) (u₀ : Fin m → ℝ) :
    C(ℝ≥0, Fin m → ℝ) :=
  autonomousOdeFlow (fun u ↦ sys.drift u x) sys.lipschitzConst_nonneg
    (drift_lipschitz_fixed_conc sys x) u₀

/-- Initial condition of `odeFlow` at $t = 0$. -/
@[simp]
theorem odeFlow_zero {M d m : ℕ} (sys : PdmpSystem M d m) (x : Fin d → ℝ) (u₀ : Fin m → ℝ) :
    odeFlow sys x u₀ 0 = u₀ :=
  autonomousOdeFlow_zero _ sys.lipschitzConst_nonneg _ u₀

/-- Integral equation satisfied by `odeFlow` on $[0, \infty)$. -/
theorem odeFlow_eq_integral {M d m : ℕ} (sys : PdmpSystem M d m) (x : Fin d → ℝ)
    (u₀ : Fin m → ℝ) (t : ℝ≥0) (j : Fin m) :
    odeFlow sys x u₀ t j = u₀ j +
      ∫ s in (0 : ℝ)..(t : ℝ), sys.drift (odeFlow sys x u₀ s.toNNReal) x j :=
  autonomousOdeFlow_eq_integral _ sys.lipschitzConst_nonneg _ u₀ t j

/-- Uniqueness of solutions to the slow integral ODE on $[0, T]$. -/
theorem odeFlow_unique {M d m : ℕ} (sys : PdmpSystem M d m) (x : Fin d → ℝ)
    (u₀ : Fin m → ℝ) (u : C(ℝ≥0, Fin m → ℝ)) (T : ℝ≥0)
    (hu : ∀ t ≤ T, ∀ j : Fin m, u t j = u₀ j +
      ∫ s in (0 : ℝ)..(t : ℝ), sys.drift (u s.toNNReal) x j)
    {t : ℝ≥0} (ht : t ≤ T) :
    u t = odeFlow sys x u₀ t :=
  autonomousOdeFlow_unique _ sys.lipschitzConst_nonneg _ u₀ u T hu ht

/-- Semigroup flow property
`odeFlow sys x u₀ (t₁ + t₂) = odeFlow sys x (odeFlow sys x u₀ t₁) t₂`. -/
theorem odeFlow_add {M d m : ℕ} (sys : PdmpSystem M d m) (x : Fin d → ℝ)
    (u₀ : Fin m → ℝ) (t₁ t₂ : ℝ≥0) :
    odeFlow sys x u₀ (t₁ + t₂) = odeFlow sys x (odeFlow sys x u₀ t₁) t₂ := by
  let v : C(ℝ≥0, Fin m → ℝ) :=
    ⟨fun s ↦ odeFlow sys x u₀ (t₁ + s),
      (odeFlow sys x u₀).continuous.comp (continuous_const.add continuous_id)⟩
  have hv : ∀ s ≤ t₂, ∀ j : Fin m, v s j = odeFlow sys x u₀ t₁ j +
      ∫ r in (0 : ℝ)..(s : ℝ), sys.drift (v r.toNNReal) x j := by
    intro s _ j
    dsimp only [v, ContinuousMap.coe_mk]
    rw [odeFlow_eq_integral sys x u₀ (t₁ + s) j, odeFlow_eq_integral sys x u₀ t₁ j]
    have hcont : Continuous fun r : ℝ ↦ sys.drift (odeFlow sys x u₀ r.toNNReal) x j :=
      (continuous_apply j).comp (continuous_f_comp_flow (fun u ↦ sys.drift u x)
        sys.lipschitzConst_nonneg (drift_lipschitz_fixed_conc sys x) (odeFlow sys x u₀))
    have hadj := intervalIntegral.integral_add_adjacent_intervals
      (μ := volume)
      (hcont.intervalIntegrable 0 (t₁ : ℝ))
      (hcont.intervalIntegrable (t₁ : ℝ) ((t₁ + s : ℝ≥0) : ℝ))
    have hshift :
        (∫ r in (t₁ : ℝ)..((t₁ + s : ℝ≥0) : ℝ), sys.drift (odeFlow sys x u₀ r.toNNReal) x j) =
          ∫ r in (0 : ℝ)..(s : ℝ), sys.drift (odeFlow sys x u₀ (t₁ + r.toNNReal)) x j := by
      have hcomp := intervalIntegral.integral_comp_add_left
        (fun r : ℝ ↦ sys.drift (odeFlow sys x u₀ r.toNNReal) x j) (t₁ : ℝ)
        (a := (0 : ℝ)) (b := (s : ℝ))
      simp only [add_zero, ← NNReal.coe_add] at hcomp
      rw [← hcomp]
      refine intervalIntegral.integral_congr fun r hr ↦ ?_
      rw [Set.uIcc_of_le (NNReal.coe_nonneg s)] at hr
      have hto : Real.toNNReal ((t₁ : ℝ) + r) = t₁ + Real.toNNReal r := by
        rw [Real.toNNReal_add (NNReal.coe_nonneg t₁) hr.1, Real.toNNReal_coe]
      simp only [hto]
    rw [← hadj, hshift, add_assoc]
  exact odeFlow_unique sys x (odeFlow sys x u₀ t₁) v t₂ hv le_rfl

/-- Explicit Gronwall growth bound for `odeFlow`:
`‖odeFlow sys x u₀ t‖ ≤ (‖u₀‖ + (1 + ‖x‖) * sys.growthBound * t) * exp (sys.growthBound * t)`. -/
theorem odeFlow_norm_le {M d m : ℕ} (sys : PdmpSystem M d m) (x : Fin d → ℝ)
    (u₀ : Fin m → ℝ) (t : ℝ≥0) :
    ‖odeFlow sys x u₀ t‖ ≤
      (‖u₀‖ + (1 + ‖x‖) * sys.growthBound * (t : ℝ)) * Real.exp (sys.growthBound * (t : ℝ)) := by
  let u := odeFlow sys x u₀
  let K : ℝ := sys.growthBound
  have hK : 0 < K := sys.growthBound_pos
  have hu_cont : ContinuousOn (fun r : ℝ ↦ u r.toNNReal) (Set.Icc 0 (t : ℝ)) :=
    (u.continuous.comp continuous_real_toNNReal).continuousOn
  have hu_deriv : ∀ r ∈ Set.Ico (0 : ℝ) (t : ℝ),
      HasDerivWithinAt (fun r : ℝ ↦ u r.toNNReal) (sys.drift (u r.toNNReal) x) (Set.Ici r) r :=
    fun r hr ↦ hasDerivWithinAt_of_integral_eq_Icc (fun w ↦ sys.drift w x)
      sys.lipschitzConst_nonneg (drift_lipschitz_fixed_conc sys x) u u₀ t
      (fun s _ j ↦ odeFlow_eq_integral sys x u₀ s j) hr
  have hu0 : ‖u (0 : ℝ).toNNReal‖ ≤ ‖u₀‖ := by simp [u]
  have hbound : ∀ r ∈ Set.Ico (0 : ℝ) (t : ℝ),
      ‖sys.drift (u r.toNNReal) x‖ ≤ K * ‖u r.toNNReal‖ + K * (1 + ‖x‖) := fun r _ ↦ by
    calc ‖sys.drift (u r.toNNReal) x‖
        ≤ K * (1 + ‖u r.toNNReal‖ + ‖x‖) := sys.drift_growth _ _
      _ = K * ‖u r.toNNReal‖ + K * (1 + ‖x‖) := by ring
  have hgron := norm_le_gronwallBound_of_norm_deriv_right_le hu_cont hu_deriv hu0 hbound
    (t : ℝ) ⟨t.2, le_rfl⟩
  rw [Real.toNNReal_coe, gronwallBound_of_K_ne_0 hK.ne'] at hgron
  dsimp only at hgron
  rw [sub_zero] at hgron
  have hexp_sub : Real.exp (K * (t : ℝ)) - 1 ≤ (K * (t : ℝ)) * Real.exp (K * (t : ℝ)) := by
    have h1 : 1 - K * (t : ℝ) ≤ Real.exp (-(K * (t : ℝ))) := by
      linarith [Real.add_one_le_exp (-(K * (t : ℝ)))]
    have hmul := mul_le_mul_of_nonneg_right h1 (Real.exp_pos (K * (t : ℝ))).le
    rw [Real.exp_neg, inv_mul_cancel₀ (Real.exp_pos (K * (t : ℝ))).ne'] at hmul
    linarith
  calc ‖u t‖
      ≤ ‖u₀‖ * Real.exp (K * (t : ℝ)) +
          (K * (1 + ‖x‖)) / K * (Real.exp (K * (t : ℝ)) - 1) := hgron
    _ = ‖u₀‖ * Real.exp (K * (t : ℝ)) + (1 + ‖x‖) * (Real.exp (K * (t : ℝ)) - 1) := by
        rw [mul_div_cancel_left₀ _ hK.ne']
    _ ≤ ‖u₀‖ * Real.exp (K * (t : ℝ)) +
          (1 + ‖x‖) * ((K * (t : ℝ)) * Real.exp (K * (t : ℝ))) :=
        add_le_add le_rfl (mul_le_mul_of_nonneg_left hexp_sub (by positivity))
    _ = (‖u₀‖ + (1 + ‖x‖) * K * (t : ℝ)) * Real.exp (K * (t : ℝ)) := by ring

/-- Joint continuity of `(x, u₀, t) ↦ odeFlow sys x u₀ t` on
`(Fin d → ℝ) × (Fin m → ℝ) × ℝ≥0`. -/
theorem continuous_odeFlow {M d m : ℕ} (sys : PdmpSystem M d m) :
    Continuous fun p : (Fin d → ℝ) × (Fin m → ℝ) × ℝ≥0 ↦ odeFlow sys p.1 p.2.1 p.2.2 := by
  rw [continuous_iff_continuousAt]
  rintro ⟨x₀, u₀, t₀⟩
  rw [Metric.continuousAt_iff]
  intro ε hε
  let C : ℝ := sys.lipschitzConst
  have hC : 0 ≤ C := sys.lipschitzConst_nonneg
  let T : ℝ≥0 := t₀ + 1
  have ht₀T : t₀ ≤ T := le_add_right le_rfl
  let M₀ : ℝ := (‖u₀‖ + (1 + ‖x₀‖) * sys.growthBound * (T : ℝ)) *
    Real.exp (sys.growthBound * (T : ℝ))
  have hM₀_nn : 0 ≤ M₀ := by
    dsimp only [M₀]
    have := sys.growthBound_pos
    positivity
  let L_t : ℝ := sys.growthBound * (1 + M₀ + ‖x₀‖) + 1
  have hL_t : 0 < L_t := by
    dsimp only [L_t]
    have := sys.growthBound_pos
    positivity
  have hgron_cont : Continuous fun q : ℝ × ℝ ↦ gronwallBound q.1 C (C * q.2) (T : ℝ) := by
    by_cases hC0 : C = 0
    · simp only [hC0, gronwallBound_K0, zero_mul, add_zero]
      exact continuous_fst
    · simp only [gronwallBound_of_K_ne_0 hC0]
      exact (continuous_fst.mul continuous_const).add
        (((continuous_const.mul continuous_snd).div_const C).mul continuous_const)
  have hgron_zero : gronwallBound 0 C (C * 0) (T : ℝ) = 0 := by
    rw [mul_zero, gronwallBound_ε0_δ0]
  obtain ⟨δ₁, hδ₁, hball₁⟩ :=
    Metric.continuousAt_iff.mp (hgron_cont.continuousAt (x := (0, 0))) (ε / 2) (half_pos hε)
  dsimp only at hball₁
  rw [hgron_zero] at hball₁
  let δ : ℝ := min 1 (min δ₁ (ε / (2 * L_t)))
  have hδ : 0 < δ := lt_min zero_lt_one (lt_min hδ₁ (by positivity))
  refine ⟨δ, hδ, fun ⟨x, u, t⟩ hdist ↦ ?_⟩
  have hx_dist : ‖x - x₀‖ < δ := by
    simpa [Prod.dist_eq, dist_eq_norm] using (le_max_left _ _).trans_lt hdist
  have hu_dist : ‖u - u₀‖ < δ := by
    simpa [Prod.dist_eq, dist_eq_norm] using
      ((le_max_left _ _).trans (le_max_right _ _)).trans_lt hdist
  have ht_dist : |(t : ℝ) - (t₀ : ℝ)| < δ := by
    simpa [Prod.dist_eq, NNReal.dist_eq] using
      ((le_max_right _ _).trans (le_max_right _ _)).trans_lt hdist
  have htT : t ≤ T := NNReal.coe_le_coe.mp (by
    rw [NNReal.coe_add, NNReal.coe_one]
    have hδ_le : δ ≤ 1 := min_le_left 1 _
    linarith [(abs_lt.mp ht_dist).2])
  have hspatial : ‖odeFlow sys x u t - odeFlow sys x₀ u₀ t‖ < ε / 2 := by
    have hle := ode_gronwall_sub_le (fun w ↦ sys.drift w x) (fun w ↦ sys.drift w x₀)
      hC hC (drift_lipschitz_fixed_conc sys x) (drift_lipschitz_fixed_conc sys x₀)
      (odeFlow sys x u) (odeFlow sys x₀ u₀) u u₀ T
      (fun s _ j ↦ odeFlow_eq_integral sys x u s j)
      (fun s _ j ↦ odeFlow_eq_integral sys x₀ u₀ s j)
      (fun w ↦ by simpa using sys.drift_lipschitz w x w x₀) htT
    have hmono := gronwallBound_mono (norm_nonneg (u - u₀))
      (mul_nonneg hC (norm_nonneg (x - x₀))) hC (NNReal.coe_le_coe.mpr htT)
    have hq_norm : dist (‖u - u₀‖, ‖x - x₀‖) (0, 0) < δ₁ := by
      rw [Prod.dist_eq, Real.dist_eq, sub_zero, abs_of_nonneg (norm_nonneg _),
        Real.dist_eq, sub_zero, abs_of_nonneg (norm_nonneg _), max_lt_iff]
      exact ⟨hu_dist.trans_le ((min_le_right _ _).trans (min_le_left _ _)),
        hx_dist.trans_le ((min_le_right _ _).trans (min_le_left _ _))⟩
    have hball := hball₁ hq_norm
    have hgb_nn : 0 ≤ gronwallBound ‖u - u₀‖ C (C * ‖x - x₀‖) (T : ℝ) := by
      by_cases hC0 : C = 0
      · simp only [hC0, gronwallBound_K0, zero_mul, add_zero]
        exact norm_nonneg _
      · simp only [gronwallBound_of_K_ne_0 hC0]
        have hexp : 0 ≤ Real.exp (C * (T : ℝ)) - 1 :=
          sub_nonneg.mpr (Real.one_le_exp (mul_nonneg hC (NNReal.coe_nonneg T)))
        positivity
    rw [Real.dist_eq, sub_zero, abs_of_nonneg hgb_nn] at hball
    exact hle.trans_lt (hmono.trans_lt hball)
  have htime : ‖odeFlow sys x₀ u₀ t - odeFlow sys x₀ u₀ t₀‖ < ε / 2 := by
    rw [pi_norm_lt_iff (half_pos hε)]
    intro j
    rw [Pi.sub_apply, Real.norm_eq_abs,
      odeFlow_eq_integral sys x₀ u₀ t j, odeFlow_eq_integral sys x₀ u₀ t₀ j,
      add_sub_add_left_eq_sub]
    have hcont_j : Continuous fun s : ℝ ↦ sys.drift (odeFlow sys x₀ u₀ s.toNNReal) x₀ j :=
      (continuous_apply j).comp (continuous_f_comp_flow (fun w ↦ sys.drift w x₀) hC
        (drift_lipschitz_fixed_conc sys x₀) (odeFlow sys x₀ u₀))
    have hint_t := hcont_j.intervalIntegrable (μ := volume) 0 (t : ℝ)
    have hint_t₀ := hcont_j.intervalIntegrable (μ := volume) 0 (t₀ : ℝ)
    have hdiff_int :
        (∫ s in (0 : ℝ)..(t : ℝ), sys.drift (odeFlow sys x₀ u₀ s.toNNReal) x₀ j) -
          (∫ s in (0 : ℝ)..(t₀ : ℝ), sys.drift (odeFlow sys x₀ u₀ s.toNNReal) x₀ j) =
          ∫ s in (t₀ : ℝ)..(t : ℝ), sys.drift (odeFlow sys x₀ u₀ s.toNNReal) x₀ j :=
      intervalIntegral.integral_interval_sub_left hint_t hint_t₀
    rw [hdiff_int]
    have hbound : ∀ s ∈ Set.uIoc (t₀ : ℝ) (t : ℝ),
        ‖sys.drift (odeFlow sys x₀ u₀ s.toNNReal) x₀ j‖ ≤ L_t := by
      intro s hs
      have hs_le : s.toNNReal ≤ T := by
        rcases Set.mem_uIcc.mp (Set.uIoc_subset_uIcc hs) with ⟨_, hst⟩ | ⟨_, hst₀⟩
        · exact Real.toNNReal_le_iff_le_coe.mpr (hst.trans (NNReal.coe_le_coe.mpr htT))
        · exact Real.toNNReal_le_iff_le_coe.mpr (hst₀.trans (NNReal.coe_le_coe.mpr ht₀T))
      have hnorm_s : ‖odeFlow sys x₀ u₀ s.toNNReal‖ ≤ M₀ := by
        refine (odeFlow_norm_le sys x₀ u₀ s.toNNReal).trans ?_
        have hcoe : (s.toNNReal : ℝ) ≤ (T : ℝ) := NNReal.coe_le_coe.mpr hs_le
        have hgb : 0 ≤ sys.growthBound := sys.growthBound_pos.le
        dsimp only [M₀]
        exact mul_le_mul (add_le_add le_rfl (mul_le_mul_of_nonneg_left hcoe (by positivity)))
          (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left hcoe hgb))
          (Real.exp_pos _).le (by positivity)
      calc ‖sys.drift (odeFlow sys x₀ u₀ s.toNNReal) x₀ j‖
          ≤ ‖sys.drift (odeFlow sys x₀ u₀ s.toNNReal) x₀‖ := norm_le_pi_norm _ j
        _ ≤ sys.growthBound * (1 + ‖odeFlow sys x₀ u₀ s.toNNReal‖ + ‖x₀‖) :=
            sys.drift_growth _ _
        _ ≤ sys.growthBound * (1 + M₀ + ‖x₀‖) := by gcongr; exact sys.growthBound_pos.le
        _ ≤ L_t := le_add_of_nonneg_right zero_le_one
    have hint_norm := intervalIntegral.norm_integral_le_of_norm_le_const hbound
    rw [Real.norm_eq_abs] at hint_norm
    calc |∫ s in (t₀ : ℝ)..(t : ℝ), sys.drift (odeFlow sys x₀ u₀ s.toNNReal) x₀ j|
        ≤ L_t * |(t : ℝ) - (t₀ : ℝ)| := hint_norm
      _ < L_t * (ε / (2 * L_t)) :=
          mul_lt_mul_of_pos_left
            (ht_dist.trans_le ((min_le_right _ _).trans (min_le_right _ _))) hL_t
      _ = ε / 2 := by field_simp [hL_t.ne']
  rw [dist_eq_norm]
  exact (norm_sub_le_norm_sub_add_norm_sub _ (odeFlow sys x₀ u₀ t) _).trans_lt
    ((add_lt_add hspatial htime).trans_eq (add_halves ε))

end SlowOdeFlow

/-! ### 3. Coupled Mean-Field Zero-Cost Continuation -/

section MeanFieldContinuation

private def fluxPart {M m : ℕ} (y : Fin (M + m) → ℝ) : Fin M → ℝ :=
  fun α ↦ y (Fin.castAdd m α)

private def slowPart {M m : ℕ} (y : Fin (M + m) → ℝ) : Fin m → ℝ :=
  fun j ↦ y (Fin.natAdd M j)

private def concOfFlux {M d m : ℕ} (sys : PdmpSystem M d m) (z : Fin M → ℝ) : Fin d → ℝ :=
  fun i ↦ sys.initConc i + ∑ α : Fin M, z α * sys.stoich α i

private def coupledField {M d m : ℕ} (sys : PdmpSystem M d m)
    (y : Fin (M + m) → ℝ) : Fin (M + m) → ℝ :=
  Fin.append
    (fun α : Fin M ↦ sys.rate α (concOfFlux sys (fluxPart y)) (slowPart y))
    (fun j : Fin m ↦ sys.drift (slowPart y) (concOfFlux sys (fluxPart y)) j)

private lemma coupledField_lipschitz {M d m : ℕ} (sys : PdmpSystem M d m)
    (y₁ y₂ : Fin (M + m) → ℝ) :
    ‖coupledField sys y₁ - coupledField sys y₂‖ ≤
      sys.lipschitzConst * (1 + stoichNormConst sys) * ‖y₁ - y₂‖ := by
  have hL : 0 ≤ sys.lipschitzConst * (1 + stoichNormConst sys) :=
    mul_nonneg sys.lipschitzConst_nonneg (add_nonneg zero_le_one (stoichNormConst_nonneg sys))
  have hflux_norm : ‖fluxPart y₁ - fluxPart y₂‖ ≤ ‖y₁ - y₂‖ := by
    rw [pi_norm_le_iff_of_nonneg (norm_nonneg _)]
    intro α
    simpa [fluxPart] using norm_le_pi_norm (y₁ - y₂) (Fin.castAdd m α)
  have hslow_norm : ‖slowPart y₁ - slowPart y₂‖ ≤ ‖y₁ - y₂‖ := by
    rw [pi_norm_le_iff_of_nonneg (norm_nonneg _)]
    intro j
    simpa [slowPart] using norm_le_pi_norm (y₁ - y₂) (Fin.natAdd M j)
  have hconc_norm :
      ‖concOfFlux sys (fluxPart y₁) - concOfFlux sys (fluxPart y₂)‖ ≤
        stoichNormConst sys * ‖y₁ - y₂‖ := by
    rw [pi_norm_le_iff_of_nonneg (mul_nonneg (stoichNormConst_nonneg sys) (norm_nonneg _))]
    intro i
    rw [Pi.sub_apply, Real.norm_eq_abs, concOfFlux, concOfFlux]
    have hdiff : (sys.initConc i + ∑ α : Fin M, fluxPart y₁ α * sys.stoich α i) -
        (sys.initConc i + ∑ α : Fin M, fluxPart y₂ α * sys.stoich α i) =
        ∑ α : Fin M, (fluxPart y₁ α - fluxPart y₂ α) * sys.stoich α i := by
      rw [add_sub_add_left_eq_sub, ← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun α _ ↦ by ring
    rw [hdiff]
    calc |∑ α : Fin M, (fluxPart y₁ α - fluxPart y₂ α) * sys.stoich α i|
        ≤ ∑ α : Fin M, |(fluxPart y₁ α - fluxPart y₂ α) * sys.stoich α i| :=
          Finset.abs_sum_le_sum_abs _ _
      _ = ∑ α : Fin M, |fluxPart y₁ α - fluxPart y₂ α| * |sys.stoich α i| := by
          refine Finset.sum_congr rfl fun α _ ↦ abs_mul _ _
      _ ≤ ∑ α : Fin M, ‖y₁ - y₂‖ * ‖sys.stoich α‖ := by
          refine Finset.sum_le_sum fun α _ ↦ mul_le_mul
            ((norm_le_pi_norm (fluxPart y₁ - fluxPart y₂) α).trans hflux_norm)
            (norm_le_pi_norm (sys.stoich α) i) (abs_nonneg _) (norm_nonneg _)
      _ = stoichNormConst sys * ‖y₁ - y₂‖ := by
          rw [stoichNormConst_def, Finset.sum_mul]
          refine Finset.sum_congr rfl fun α _ ↦ mul_comm _ _
  rw [pi_norm_le_iff_of_nonneg (mul_nonneg hL (norm_nonneg _))]
  intro k
  refine Fin.addCases (fun α ↦ ?_) (fun j ↦ ?_) k
  · simp only [Pi.sub_apply, coupledField, Fin.append_left, Real.norm_eq_abs]
    calc |sys.rate α (concOfFlux sys (fluxPart y₁)) (slowPart y₁) -
            sys.rate α (concOfFlux sys (fluxPart y₂)) (slowPart y₂)|
        ≤ sys.lipschitzConst * (‖slowPart y₁ - slowPart y₂‖ +
            ‖concOfFlux sys (fluxPart y₁) - concOfFlux sys (fluxPart y₂)‖) :=
          sys.rate_lipschitz _ _ _ _ _
      _ ≤ sys.lipschitzConst * (‖y₁ - y₂‖ + stoichNormConst sys * ‖y₁ - y₂‖) :=
          mul_le_mul_of_nonneg_left (add_le_add hslow_norm hconc_norm) sys.lipschitzConst_nonneg
      _ = sys.lipschitzConst * (1 + stoichNormConst sys) * ‖y₁ - y₂‖ := by ring
  · simp only [Pi.sub_apply, coupledField, Fin.append_right, Real.norm_eq_abs]
    calc |sys.drift (slowPart y₁) (concOfFlux sys (fluxPart y₁)) j -
            sys.drift (slowPart y₂) (concOfFlux sys (fluxPart y₂)) j|
        ≤ ‖sys.drift (slowPart y₁) (concOfFlux sys (fluxPart y₁)) -
            sys.drift (slowPart y₂) (concOfFlux sys (fluxPart y₂))‖ := by
          simpa using norm_le_pi_norm
            (sys.drift (slowPart y₁) (concOfFlux sys (fluxPart y₁)) -
              sys.drift (slowPart y₂) (concOfFlux sys (fluxPart y₂))) j
      _ ≤ sys.lipschitzConst * (‖slowPart y₁ - slowPart y₂‖ +
            ‖concOfFlux sys (fluxPart y₁) - concOfFlux sys (fluxPart y₂)‖) :=
          sys.drift_lipschitz _ _ _ _
      _ ≤ sys.lipschitzConst * (‖y₁ - y₂‖ + stoichNormConst sys * ‖y₁ - y₂‖) :=
          mul_le_mul_of_nonneg_left (add_le_add hslow_norm hconc_norm) sys.lipschitzConst_nonneg
      _ = sys.lipschitzConst * (1 + stoichNormConst sys) * ‖y₁ - y₂‖ := by ring

private def coupledTailFlow {M d m : ℕ} (sys : PdmpSystem M d m) (ω₀ : PdmpTrajectory sys)
    (T₀ : ℝ≥0) : C(ℝ≥0, Fin (M + m) → ℝ) :=
  autonomousOdeFlow (coupledField sys)
    (mul_nonneg sys.lipschitzConst_nonneg (add_nonneg zero_le_one (stoichNormConst_nonneg sys)))
    (coupledField_lipschitz sys)
    (Fin.append (fun α ↦ ω₀.flux α T₀) (ω₀.slow T₀))

private lemma coupledTailFlow_zero_flux {M d m : ℕ} (sys : PdmpSystem M d m)
    (ω₀ : PdmpTrajectory sys) (T₀ : ℝ≥0) (α : Fin M) :
    fluxPart (coupledTailFlow sys ω₀ T₀ 0) α = ω₀.flux α T₀ := by
  dsimp only [coupledTailFlow, fluxPart]
  rw [autonomousOdeFlow_zero]
  simp

private lemma coupledTailFlow_zero_slow {M d m : ℕ} (sys : PdmpSystem M d m)
    (ω₀ : PdmpTrajectory sys) (T₀ : ℝ≥0) :
    slowPart (coupledTailFlow sys ω₀ T₀ 0) = ω₀.slow T₀ := by
  ext j
  dsimp only [coupledTailFlow, slowPart]
  rw [autonomousOdeFlow_zero]
  simp

private lemma coupledTailFlow_flux_eq_integral {M d m : ℕ} (sys : PdmpSystem M d m)
    (ω₀ : PdmpTrajectory sys) (T₀ : ℝ≥0) (r : ℝ≥0) (α : Fin M) :
    fluxPart (coupledTailFlow sys ω₀ T₀ r) α = ω₀.flux α T₀ +
      ∫ s in (0 : ℝ)..(r : ℝ),
        sys.rate α (concOfFlux sys (fluxPart (coupledTailFlow sys ω₀ T₀ s.toNNReal)))
          (slowPart (coupledTailFlow sys ω₀ T₀ s.toNNReal)) := by
  dsimp only [coupledTailFlow, fluxPart]
  rw [autonomousOdeFlow_eq_integral]
  simp [coupledField]

private lemma coupledTailFlow_slow_eq_integral {M d m : ℕ} (sys : PdmpSystem M d m)
    (ω₀ : PdmpTrajectory sys) (T₀ : ℝ≥0) (r : ℝ≥0) (j : Fin m) :
    slowPart (coupledTailFlow sys ω₀ T₀ r) j = ω₀.slow T₀ j +
      ∫ s in (0 : ℝ)..(r : ℝ),
        sys.drift (slowPart (coupledTailFlow sys ω₀ T₀ s.toNNReal))
          (concOfFlux sys (fluxPart (coupledTailFlow sys ω₀ T₀ s.toNNReal))) j := by
  dsimp only [coupledTailFlow, slowPart]
  rw [autonomousOdeFlow_eq_integral]
  simp [coupledField]

private lemma coupledTailFlow_flux_monotone {M d m : ℕ} (sys : PdmpSystem M d m)
    (ω₀ : PdmpTrajectory sys) (T₀ : ℝ≥0) (α : Fin M) :
    Monotone fun r : ℝ≥0 ↦ fluxPart (coupledTailFlow sys ω₀ T₀ r) α := by
  intro r₁ r₂ hr
  dsimp only
  rw [coupledTailFlow_flux_eq_integral sys ω₀ T₀ r₁ α,
    coupledTailFlow_flux_eq_integral sys ω₀ T₀ r₂ α]
  have hcont : Continuous fun s : ℝ ↦
      coupledField sys (coupledTailFlow sys ω₀ T₀ s.toNNReal) (Fin.castAdd m α) :=
    (continuous_apply (Fin.castAdd m α)).comp
      (continuous_f_comp_flow (coupledField sys)
        (mul_nonneg sys.lipschitzConst_nonneg (add_nonneg zero_le_one (stoichNormConst_nonneg sys)))
        (coupledField_lipschitz sys) (coupledTailFlow sys ω₀ T₀))
  have hadj := intervalIntegral.integral_add_adjacent_intervals (μ := volume)
    (hcont.intervalIntegrable 0 (r₁ : ℝ))
    (hcont.intervalIntegrable (r₁ : ℝ) (r₂ : ℝ))
  simp only [coupledField, Fin.append_left] at hadj
  rw [← hadj]
  have hnonneg : 0 ≤ ∫ s in (r₁ : ℝ)..(r₂ : ℝ),
      sys.rate α (concOfFlux sys (fluxPart (coupledTailFlow sys ω₀ T₀ s.toNNReal)))
        (slowPart (coupledTailFlow sys ω₀ T₀ s.toNNReal)) :=
    intervalIntegral.integral_nonneg (μ := volume) (NNReal.coe_le_coe.mpr hr)
      fun _ _ ↦ sys.rate_nonneg _ _ _
  linarith

private def continuationFluxFun {M d m : ℕ} (sys : PdmpSystem M d m) (ω₀ : PdmpTrajectory sys)
    (T₀ : ℝ≥0) (α : Fin M) (t : ℝ≥0) : ℝ :=
  if t ≤ T₀ then ω₀.flux α t else fluxPart (coupledTailFlow sys ω₀ T₀ (t - T₀)) α

private lemma continuationFluxFun_eq_of_le {M d m : ℕ} (sys : PdmpSystem M d m)
    (ω₀ : PdmpTrajectory sys) (T₀ : ℝ≥0) (α : Fin M) {t : ℝ≥0} (ht : t ≤ T₀) :
    continuationFluxFun sys ω₀ T₀ α t = ω₀.flux α t :=
  ite_eq_left_iff.mpr fun h ↦ absurd ht h

private lemma continuationFluxFun_eq_of_ge {M d m : ℕ} (sys : PdmpSystem M d m)
    (ω₀ : PdmpTrajectory sys) (T₀ : ℝ≥0) (α : Fin M) {t : ℝ≥0} (ht : T₀ ≤ t) :
    continuationFluxFun sys ω₀ T₀ α t = fluxPart (coupledTailFlow sys ω₀ T₀ (t - T₀)) α := by
  dsimp only [continuationFluxFun]
  split_ifs with h
  · obtain rfl : t = T₀ := le_antisymm h ht
    rw [tsub_self, coupledTailFlow_zero_flux]
  · rfl

private lemma isCadlag_continuationFluxFun {M d m : ℕ} (sys : PdmpSystem M d m)
    (ω₀ : PdmpTrajectory sys) (T₀ : ℝ≥0) (α : Fin M) :
    IsCadlag (continuationFluxFun sys ω₀ T₀ α) := by
  have htail_cont : Continuous fun t : ℝ≥0 ↦
      fluxPart (coupledTailFlow sys ω₀ T₀ (t - T₀)) α :=
    (continuous_apply (Fin.castAdd m α)).comp
      ((coupledTailFlow sys ω₀ T₀).continuous.comp (continuous_id.sub continuous_const))
  refine ⟨fun t ↦ ?_, fun t ↦ ?_⟩
  · rcases lt_or_ge t T₀ with ht | ht
    · rw [ContinuousWithinAt, continuationFluxFun_eq_of_le sys ω₀ T₀ α ht.le]
      refine ((ω₀.flux α).toSkorokhod.isRightContinuous t).congr' ?_
      filter_upwards [nhdsWithin_le_nhds (isOpen_Iio.mem_nhds ht)] with s hs
      exact (continuationFluxFun_eq_of_le sys ω₀ T₀ α (le_of_lt hs)).symm
    · rw [ContinuousWithinAt, continuationFluxFun_eq_of_ge sys ω₀ T₀ α ht]
      refine htail_cont.continuousAt.continuousWithinAt.congr' ?_
      filter_upwards [self_mem_nhdsWithin] with s hs
      exact (continuationFluxFun_eq_of_ge sys ω₀ T₀ α (ht.trans (le_of_lt hs))).symm
  · rcases le_or_gt t T₀ with ht | ht
    · obtain ⟨L, hL⟩ := (ω₀.flux α).toSkorokhod.isCadlag.tendsto_nhdsLT t
      refine ⟨L, hL.congr' ?_⟩
      filter_upwards [self_mem_nhdsWithin] with s hs
      exact (continuationFluxFun_eq_of_le sys ω₀ T₀ α ((le_of_lt hs).trans ht)).symm
    · refine ⟨fluxPart (coupledTailFlow sys ω₀ T₀ (t - T₀)) α, ?_⟩
      refine htail_cont.continuousAt.continuousWithinAt.congr' ?_
      filter_upwards [nhdsWithin_le_nhds (isOpen_Ioi.mem_nhds ht)] with s hs
      exact (continuationFluxFun_eq_of_ge sys ω₀ T₀ α (le_of_lt hs)).symm

private def continuationFlux {M d m : ℕ} (sys : PdmpSystem M d m) (ω₀ : PdmpTrajectory sys)
    (T₀ : ℝ≥0) (α : Fin M) : MonotoneCadlagHalfLine where
  toSkorokhod := ⟨continuationFluxFun sys ω₀ T₀ α, isCadlag_continuationFluxFun sys ω₀ T₀ α⟩
  map_zero' := by
    change continuationFluxFun sys ω₀ T₀ α 0 = 0
    rw [continuationFluxFun_eq_of_le sys ω₀ T₀ α (zero_le : 0 ≤ T₀)]
    exact (ω₀.flux α).map_zero
  monotone' := by
    intro t₁ t₂ ht
    change continuationFluxFun sys ω₀ T₀ α t₁ ≤ continuationFluxFun sys ω₀ T₀ α t₂
    rcases le_or_gt t₂ T₀ with ht₂ | ht₂
    · rw [continuationFluxFun_eq_of_le sys ω₀ T₀ α (ht.trans ht₂),
        continuationFluxFun_eq_of_le sys ω₀ T₀ α ht₂]
      exact (ω₀.flux α).monotone ht
    · rcases le_or_gt t₁ T₀ with ht₁ | ht₁
      · rw [continuationFluxFun_eq_of_le sys ω₀ T₀ α ht₁,
          continuationFluxFun_eq_of_ge sys ω₀ T₀ α ht₂.le]
        calc ω₀.flux α t₁
            ≤ ω₀.flux α T₀ := (ω₀.flux α).monotone ht₁
          _ = fluxPart (coupledTailFlow sys ω₀ T₀ 0) α :=
              (coupledTailFlow_zero_flux sys ω₀ T₀ α).symm
          _ ≤ fluxPart (coupledTailFlow sys ω₀ T₀ (t₂ - T₀)) α :=
              coupledTailFlow_flux_monotone sys ω₀ T₀ α (zero_le : 0 ≤ t₂ - T₀)
      · rw [continuationFluxFun_eq_of_ge sys ω₀ T₀ α ht₁.le,
          continuationFluxFun_eq_of_ge sys ω₀ T₀ α ht₂.le]
        exact coupledTailFlow_flux_monotone sys ω₀ T₀ α (tsub_le_tsub_right ht T₀)

private def continuationConc {M d m : ℕ} (sys : PdmpSystem M d m) (ω₀ : PdmpTrajectory sys)
    (T₀ : ℝ≥0) : ProbabilityTheory.SkorokhodSpace (Fin d → ℝ) :=
  ProbabilityTheory.SkorokhodSpace.const sys.initConc +
    ∑ α : Fin M, (continuationFlux sys ω₀ T₀ α).toSkorokhod.map
      (fun r : ℝ ↦ fun i : Fin d ↦ r * sys.stoich α i)
      (continuous_pi fun _ ↦ continuous_id.mul continuous_const)

private lemma continuationConc_apply {M d m : ℕ} (sys : PdmpSystem M d m)
    (ω₀ : PdmpTrajectory sys) (T₀ t : ℝ≥0) (i : Fin d) :
    continuationConc sys ω₀ T₀ t i =
      concOfFlux sys (fun α ↦ continuationFlux sys ω₀ T₀ α t) i := by
  have hsum : ∀ s : Finset (Fin M),
      (∑ α ∈ s, (continuationFlux sys ω₀ T₀ α).toSkorokhod.map
        (fun r : ℝ ↦ fun j : Fin d ↦ r * sys.stoich α j)
        (continuous_pi fun _ ↦ continuous_id.mul continuous_const)) t i =
        ∑ α ∈ s, continuationFlux sys ω₀ T₀ α t * sys.stoich α i := by
    intro s
    induction s using Finset.induction_on with
    | empty => simp [ProbabilityTheory.SkorokhodSpace.zero_apply]
    | @insert α s ha ih =>
      rw [Finset.sum_insert ha, ProbabilityTheory.SkorokhodSpace.add_apply, Pi.add_apply,
        ProbabilityTheory.SkorokhodSpace.map_apply, ih, Finset.sum_insert ha]
      rfl
  dsimp only [continuationConc, concOfFlux]
  rw [ProbabilityTheory.SkorokhodSpace.add_apply, Pi.add_apply,
    ProbabilityTheory.SkorokhodSpace.const_apply, hsum Finset.univ]

private def continuationSlow {M d m : ℕ} (sys : PdmpSystem M d m) (ω₀ : PdmpTrajectory sys)
    (T₀ : ℝ≥0) : C(ℝ≥0, Fin m → ℝ) where
  toFun t := if t ≤ T₀ then ω₀.slow t else slowPart (coupledTailFlow sys ω₀ T₀ (t - T₀))
  continuous_toFun := by
    let g₁ : ℝ≥0 → Fin m → ℝ := fun t ↦ ω₀.slow t
    let g₂ : ℝ≥0 → Fin m → ℝ := fun t ↦ slowPart (coupledTailFlow sys ω₀ T₀ (t - T₀))
    have hg₁ : Continuous g₁ := ω₀.slow.continuous
    have hg₂ : Continuous g₂ :=
      continuous_pi fun j ↦ (continuous_apply (Fin.natAdd M j)).comp
        ((coupledTailFlow sys ω₀ T₀).continuous.comp (continuous_id.sub continuous_const))
    have hunion : (Set.Iic T₀ ∪ Set.Ici T₀ : Set ℝ≥0) = Set.univ := by
      ext t; simp
    rw [← continuousOn_univ, ← hunion]
    refine (hg₁.continuousOn.congr fun t ht ↦ ?_).union_of_isClosed
      (hg₂.continuousOn.congr fun t ht ↦ ?_) isClosed_Iic isClosed_Ici
    · exact ite_eq_left_iff.mpr fun h ↦ absurd ht h
    · split_ifs with h
      · have ht_eq : t = T₀ := le_antisymm h ht
        subst ht_eq
        dsimp only [g₁, g₂]
        rw [tsub_self, coupledTailFlow_zero_slow]
      · rfl

/-- Zero-cost coupled mean-field continuation of `ω₀ : PdmpTrajectory sys` beyond horizon `T₀`:
agrees with `ω₀` on `[0, T₀]` and evolves along the mean-field ODE
$\dot{z}_\alpha = \lambda_\alpha(x, u)$, $\dot{u} = A(u, x)$ on `[T₀, ∞)`. -/
def meanFieldContinuation {M d m : ℕ} (sys : PdmpSystem M d m) (ω₀ : PdmpTrajectory sys)
    (T₀ : ℝ≥0) : PdmpTrajectory sys where
  flux := continuationFlux sys ω₀ T₀
  conc := continuationConc sys ω₀ T₀
  slow := continuationSlow sys ω₀ T₀
  conc_eq t i := continuationConc_apply sys ω₀ T₀ t i
  slow_eq t j := by
    rcases le_or_gt t T₀ with ht | ht
    · have hslow_t : continuationSlow sys ω₀ T₀ t j = ω₀.slow t j := by
        simp [continuationSlow, ht]
      rw [hslow_t, ω₀.slow_eq t j]
      congr 1
      refine intervalIntegral.integral_congr fun s hs ↦ ?_
      rw [Set.uIcc_of_le (NNReal.coe_nonneg t)] at hs
      have hsT : s.toNNReal ≤ T₀ := (Real.toNNReal_le_iff_le_coe.mpr hs.2).trans ht
      have hs_slow : continuationSlow sys ω₀ T₀ s.toNNReal = ω₀.slow s.toNNReal := by
        ext k; simp [continuationSlow, hsT]
      have hs_conc : continuationConc sys ω₀ T₀ s.toNNReal = ω₀.conc s.toNNReal := by
        ext i
        rw [continuationConc_apply, ω₀.conc_eq s.toNNReal i]
        dsimp only [concOfFlux]
        congr 1
        refine Finset.sum_congr rfl fun α _ ↦ ?_
        change continuationFluxFun sys ω₀ T₀ α s.toNNReal * _ = _
        rw [continuationFluxFun_eq_of_le sys ω₀ T₀ α hsT]
      rw [hs_slow, hs_conc]
    · have hadj := intervalIntegral.integral_add_adjacent_intervals
        (intervalIntegrable_drift_comp sys (continuationConc sys ω₀ T₀)
          (continuationSlow sys ω₀ T₀) j 0 (T₀ : ℝ))
        (intervalIntegrable_drift_comp sys (continuationConc sys ω₀ T₀)
          (continuationSlow sys ω₀ T₀) j (T₀ : ℝ) (t : ℝ))
      have hhead : sys.initSlow j +
          ∫ s in (0 : ℝ)..(T₀ : ℝ),
            sys.drift (continuationSlow sys ω₀ T₀ s.toNNReal)
              (continuationConc sys ω₀ T₀ s.toNNReal) j =
          ω₀.slow T₀ j := by
        rw [ω₀.slow_eq T₀ j]
        congr 1
        refine intervalIntegral.integral_congr fun s hs ↦ ?_
        rw [Set.uIcc_of_le (NNReal.coe_nonneg T₀)] at hs
        have hsT : s.toNNReal ≤ T₀ := Real.toNNReal_le_iff_le_coe.mpr hs.2
        have hs_slow : continuationSlow sys ω₀ T₀ s.toNNReal = ω₀.slow s.toNNReal := by
          ext k; simp [continuationSlow, hsT]
        have hs_conc : continuationConc sys ω₀ T₀ s.toNNReal = ω₀.conc s.toNNReal := by
          ext i
          rw [continuationConc_apply, ω₀.conc_eq s.toNNReal i]
          dsimp only [concOfFlux]
          congr 1
          refine Finset.sum_congr rfl fun α _ ↦ ?_
          change continuationFluxFun sys ω₀ T₀ α s.toNNReal * _ = _
          rw [continuationFluxFun_eq_of_le sys ω₀ T₀ α hsT]
        rw [hs_slow, hs_conc]
      have htail :
          (∫ s in (T₀ : ℝ)..(t : ℝ),
            sys.drift (continuationSlow sys ω₀ T₀ s.toNNReal)
              (continuationConc sys ω₀ T₀ s.toNNReal) j) =
            ∫ r in (0 : ℝ)..((t - T₀ : ℝ≥0) : ℝ),
              sys.drift (slowPart (coupledTailFlow sys ω₀ T₀ r.toNNReal))
                (concOfFlux sys (fluxPart (coupledTailFlow sys ω₀ T₀ r.toNNReal))) j := by
        have hcomp := intervalIntegral.integral_comp_add_left
          (fun s : ℝ ↦ sys.drift (continuationSlow sys ω₀ T₀ s.toNNReal)
            (continuationConc sys ω₀ T₀ s.toNNReal) j)
          (T₀ : ℝ) (a := (0 : ℝ)) (b := ((t - T₀ : ℝ≥0) : ℝ))
        have hcoe_sub : (T₀ : ℝ) + ((t - T₀ : ℝ≥0) : ℝ) = (t : ℝ) := by
          rw [← NNReal.coe_add, add_tsub_cancel_of_le ht.le]
        rw [add_zero, hcoe_sub] at hcomp
        rw [← hcomp]
        refine intervalIntegral.integral_congr fun r hr ↦ ?_
        rw [Set.uIcc_of_le (NNReal.coe_nonneg (t - T₀))] at hr
        have hto : Real.toNNReal ((T₀ : ℝ) + r) = T₀ + Real.toNNReal r := by
          rw [Real.toNNReal_add (NNReal.coe_nonneg T₀) hr.1, Real.toNNReal_coe]
        have hge : T₀ ≤ T₀ + r.toNNReal := le_add_right le_rfl
        have hsub : T₀ + r.toNNReal - T₀ = r.toNNReal := add_tsub_cancel_left T₀ r.toNNReal
        have hs_slow : continuationSlow sys ω₀ T₀ (T₀ + r.toNNReal) =
            slowPart (coupledTailFlow sys ω₀ T₀ r.toNNReal) := by
          ext k
          dsimp only [continuationSlow, ContinuousMap.coe_mk]
          split_ifs with hle
          · have hr0 : r.toNNReal = 0 := by
              have h0 : T₀ + r.toNNReal = T₀ := le_antisymm hle hge
              have := congrArg (· - T₀) h0
              simpa [add_tsub_cancel_left] using this
            rw [hr0, add_zero, coupledTailFlow_zero_slow]
          · rw [hsub]
        have hs_conc : continuationConc sys ω₀ T₀ (T₀ + r.toNNReal) =
            concOfFlux sys (fluxPart (coupledTailFlow sys ω₀ T₀ r.toNNReal)) := by
          ext i
          rw [continuationConc_apply]
          congr 1
          ext α
          change continuationFluxFun sys ω₀ T₀ α (T₀ + r.toNNReal) = _
          rw [continuationFluxFun_eq_of_ge sys ω₀ T₀ α hge, hsub]
        simp only [hto, hs_slow, hs_conc]
      have hslow_t : continuationSlow sys ω₀ T₀ t j =
          slowPart (coupledTailFlow sys ω₀ T₀ (t - T₀)) j := by
        simp [continuationSlow, not_le.mpr ht]
      rw [← hadj, ← add_assoc, hhead, htail,
        ← coupledTailFlow_slow_eq_integral sys ω₀ T₀ (t - T₀) j, hslow_t]

/-- Agreement of `(meanFieldContinuation sys ω₀ T₀).flux` with `ω₀.flux` on `[0, T₀]`. -/
theorem meanFieldContinuation_flux_eq_of_le {M d m : ℕ} (sys : PdmpSystem M d m)
    (ω₀ : PdmpTrajectory sys) (T₀ : ℝ≥0) {α : Fin M} {t : ℝ≥0} (ht : t ≤ T₀) :
    (meanFieldContinuation sys ω₀ T₀).flux α t = ω₀.flux α t :=
  continuationFluxFun_eq_of_le sys ω₀ T₀ α ht

/-- Agreement of `(meanFieldContinuation sys ω₀ T₀).conc` with `ω₀.conc` on `[0, T₀]`. -/
theorem meanFieldContinuation_conc_eq_of_le {M d m : ℕ} (sys : PdmpSystem M d m)
    (ω₀ : PdmpTrajectory sys) (T₀ : ℝ≥0) {t : ℝ≥0} (ht : t ≤ T₀) :
    (meanFieldContinuation sys ω₀ T₀).conc t = ω₀.conc t := by
  ext i
  rw [(meanFieldContinuation sys ω₀ T₀).conc_eq t i, ω₀.conc_eq t i]
  simp [meanFieldContinuation_flux_eq_of_le sys ω₀ T₀ ht]

/-- Agreement of `(meanFieldContinuation sys ω₀ T₀).slow` with `ω₀.slow` on `[0, T₀]`. -/
theorem meanFieldContinuation_slow_eq_of_le {M d m : ℕ} (sys : PdmpSystem M d m)
    (ω₀ : PdmpTrajectory sys) (T₀ : ℝ≥0) {t : ℝ≥0} (ht : t ≤ T₀) :
    (meanFieldContinuation sys ω₀ T₀).slow t = ω₀.slow t := by
  ext j
  change continuationSlow sys ω₀ T₀ t j = ω₀.slow t j
  simp [continuationSlow, ht]

/-- Integral representation of `(meanFieldContinuation sys ω₀ T₀).flux` on `[T₀, ∞)`:
$z_\alpha(t) = z_\alpha(T_0) + \int_{T_0}^t \lambda_\alpha(x(s), u(s))\,ds$. -/
theorem meanFieldContinuation_flux_eq_integral_of_ge {M d m : ℕ} (sys : PdmpSystem M d m)
    (ω₀ : PdmpTrajectory sys) (T₀ : ℝ≥0) {t : ℝ≥0} (ht : T₀ ≤ t) (α : Fin M) :
    (meanFieldContinuation sys ω₀ T₀).flux α t = ω₀.flux α T₀ +
      ∫ s in (T₀ : ℝ)..(t : ℝ),
        sys.rate α ((meanFieldContinuation sys ω₀ T₀).conc s.toNNReal)
          ((meanFieldContinuation sys ω₀ T₀).slow s.toNNReal) := by
  let ω := meanFieldContinuation sys ω₀ T₀
  change continuationFluxFun sys ω₀ T₀ α t = _
  rw [continuationFluxFun_eq_of_ge sys ω₀ T₀ α ht,
    coupledTailFlow_flux_eq_integral sys ω₀ T₀ (t - T₀) α]
  congr 1
  have hcomp := intervalIntegral.integral_comp_add_left
    (fun s : ℝ ↦ sys.rate α (ω.conc s.toNNReal) (ω.slow s.toNNReal))
    (T₀ : ℝ) (a := (0 : ℝ)) (b := ((t - T₀ : ℝ≥0) : ℝ))
  have hcoe_sub : (T₀ : ℝ) + ((t - T₀ : ℝ≥0) : ℝ) = (t : ℝ) := by
    rw [← NNReal.coe_add, add_tsub_cancel_of_le ht]
  rw [add_zero, hcoe_sub] at hcomp
  rw [← hcomp]
  refine intervalIntegral.integral_congr fun r hr ↦ ?_
  rw [Set.uIcc_of_le (NNReal.coe_nonneg (t - T₀))] at hr
  have hto : Real.toNNReal ((T₀ : ℝ) + r) = T₀ + Real.toNNReal r := by
    rw [Real.toNNReal_add (NNReal.coe_nonneg T₀) hr.1, Real.toNNReal_coe]
  have hge : T₀ ≤ T₀ + r.toNNReal := le_add_right le_rfl
  have hsub : T₀ + r.toNNReal - T₀ = r.toNNReal := add_tsub_cancel_left T₀ r.toNNReal
  have hs_slow : ω.slow (T₀ + r.toNNReal) = slowPart (coupledTailFlow sys ω₀ T₀ r.toNNReal) := by
    ext k
    change continuationSlow sys ω₀ T₀ (T₀ + r.toNNReal) k = _
    dsimp only [continuationSlow, ContinuousMap.coe_mk]
    split_ifs with hle
    · have hr0 : r.toNNReal = 0 := by
        have h0 : T₀ + r.toNNReal = T₀ := le_antisymm hle hge
        have := congrArg (· - T₀) h0
        simpa [add_tsub_cancel_left] using this
      rw [hr0, add_zero, coupledTailFlow_zero_slow]
    · rw [hsub]
  have hs_conc : ω.conc (T₀ + r.toNNReal) =
      concOfFlux sys (fluxPart (coupledTailFlow sys ω₀ T₀ r.toNNReal)) := by
    ext i
    rw [ω.conc_eq (T₀ + r.toNNReal) i]
    dsimp only [concOfFlux]
    congr 1
    refine Finset.sum_congr rfl fun β _ ↦ ?_
    change continuationFluxFun sys ω₀ T₀ β (T₀ + r.toNNReal) * _ = _
    rw [continuationFluxFun_eq_of_ge sys ω₀ T₀ β hge, hsub]
  simp only [hto, hs_slow, hs_conc]

private lemma reactionCostENN_self_eq_zero {lam : ℝ} (hlam : 0 ≤ lam) :
    reactionCostENN lam lam = 0 := by
  rcases eq_or_lt_of_le hlam with rfl | hpos
  · change (if (0 : ℝ) < 0 then ⊤ else
      if (0 : ℝ) ≤ 0 then (if (0 : ℝ) = 0 then 0 else ⊤) else
        ENNReal.ofReal (reactionCost 0 0)) = 0
    norm_num
  · rw [reactionCostENN_of_pos_of_nonneg hpos hpos.le, reactionCost_of_pos hpos,
      div_self hpos.ne', poissonEntropy_one, mul_zero, ENNReal.ofReal_zero]

/-- Zero-cost continuation rate bound: extending `ω₀` beyond `T₀` along the coupled mean-field
ODE incurs zero additional rate cost on `(T₀, ∞)`. -/
theorem pdmpRate_meanFieldContinuation_le {M d m : ℕ} (sys : PdmpSystem M d m)
    (ω₀ : PdmpTrajectory sys) (T₀ : ℝ≥0) (zdot : Fin M → ℝ → ℝ)
    (hzdot : ∀ α, HasLocallyIntegrableDeriv (ω₀.flux α) (zdot α)) :
    pdmpRate sys (meanFieldContinuation sys ω₀ T₀) ≤
      ∑ α : Fin M, ∫⁻ r in Set.Ioo (0 : ℝ) (T₀ : ℝ),
        reactionCostENN (sys.rate α (ω₀.conc r.toNNReal) (ω₀.slow r.toNNReal)) (zdot α r) := by
  let ω := meanFieldContinuation sys ω₀ T₀
  let zdot' : Fin M → ℝ → ℝ := fun α r ↦
    if r ≤ (T₀ : ℝ) then zdot α r else sys.rate α (ω.conc r.toNNReal) (ω.slow r.toNNReal)
  have hconc_meas : Measurable ω.conc :=
    (ProbabilityTheory.stronglyMeasurable_of_isRightContinuous
      ω.conc.isRightContinuous).measurable
  have hrate_meas : ∀ α : Fin M, Measurable fun r : ℝ ↦
      sys.rate α (ω.conc r.toNNReal) (ω.slow r.toNNReal) := fun α ↦
    (continuous_rate_prod sys α).measurable.comp
      ((hconc_meas.comp continuous_real_toNNReal.measurable).prodMk
        (ω.slow.continuous.measurable.comp continuous_real_toNNReal.measurable))
  have hzdot' : ∀ α : Fin M, HasLocallyIntegrableDeriv (ω.flux α) (zdot' α) := by
    intro α
    have hmeas : Measurable (zdot' α) :=
      Measurable.ite measurableSet_Iic (hzdot α).1 (hrate_meas α)
    have hloc : LocallyIntegrable (zdot' α) volume := by
      have heq : zdot' α =
          Set.indicator (Set.Iic (T₀ : ℝ)) (zdot α) +
            Set.indicator (Set.Ioi (T₀ : ℝ))
              (fun r : ℝ ↦ sys.rate α (ω.conc r.toNNReal) (ω.slow r.toNNReal)) := by
        ext r
        by_cases hr : r ≤ (T₀ : ℝ)
        · simp [zdot', hr, not_lt.mpr hr]
        · simp [zdot', hr, lt_of_not_ge hr]
      rw [heq]
      refine ((hzdot α).2.1.indicator measurableSet_Iic).add ?_
      refine (locallyIntegrable_const sys.rateBound).mono
        ((hrate_meas α).aestronglyMeasurable.indicator measurableSet_Ioi)
        (Eventually.of_forall fun r ↦ ?_)
      by_cases hr : (T₀ : ℝ) < r
      · have hmem : r ∈ Set.Ioi (T₀ : ℝ) := hr
        rw [Set.indicator_of_mem hmem, Real.norm_eq_abs, abs_of_nonneg (sys.rate_nonneg _ _ _),
          Real.norm_eq_abs, abs_of_nonneg sys.rateBound_pos.le]
        exact sys.rate_le _ _ _
      · have hnmem : r ∉ Set.Ioi (T₀ : ℝ) := hr
        rw [Set.indicator_of_notMem hnmem, norm_zero, Real.norm_eq_abs,
          abs_of_nonneg sys.rateBound_pos.le]
        exact sys.rateBound_pos.le
    refine ⟨hmeas, hloc, fun t ↦ ?_⟩
    rcases le_or_gt t T₀ with ht | ht
    · rw [meanFieldContinuation_flux_eq_of_le sys ω₀ T₀ ht,
        meanFieldContinuation_flux_eq_of_le sys ω₀ T₀ (zero_le : 0 ≤ T₀), (hzdot α).2.2 t]
      congr 1
      refine intervalIntegral.integral_congr fun s hs ↦ ?_
      rw [Set.uIcc_of_le (NNReal.coe_nonneg t)] at hs
      exact (ite_eq_left_iff.mpr fun h ↦
        absurd (hs.2.trans (NNReal.coe_le_coe.mpr ht)) h).symm
    · have hadj := intervalIntegral.integral_add_adjacent_intervals
        (hloc.integrableOn_isCompact (isCompact_uIcc (a := (0 : ℝ)) (b :=
          (T₀ : ℝ)))).intervalIntegrable
        (hloc.integrableOn_isCompact (isCompact_uIcc (a := (T₀ : ℝ)) (b :=
          (t : ℝ)))).intervalIntegrable
      have hhead : ω.flux α 0 + ∫ s in (0 : ℝ)..(T₀ : ℝ), zdot' α s = ω₀.flux α T₀ := by
        rw [meanFieldContinuation_flux_eq_of_le sys ω₀ T₀ (zero_le : 0 ≤ T₀), (hzdot α).2.2 T₀]
        congr 1
        refine intervalIntegral.integral_congr fun s hs ↦ ?_
        rw [Set.uIcc_of_le (NNReal.coe_nonneg T₀)] at hs
        exact ite_eq_left_iff.mpr fun h ↦ absurd hs.2 h
      have htail :
          (∫ s in (T₀ : ℝ)..(t : ℝ), zdot' α s) =
            ∫ s in (T₀ : ℝ)..(t : ℝ), sys.rate α (ω.conc s.toNNReal) (ω.slow s.toNNReal) := by
        rw [intervalIntegral.integral_of_le (NNReal.coe_le_coe.mpr ht.le),
          intervalIntegral.integral_of_le (NNReal.coe_le_coe.mpr ht.le)]
        refine setIntegral_congr_fun measurableSet_Ioc fun s hs ↦ ?_
        exact ite_eq_right_iff.mpr fun h ↦ absurd h (not_le.mpr hs.1)
      rw [← hadj, ← add_assoc, hhead, htail,
        meanFieldContinuation_flux_eq_integral_of_ge sys ω₀ T₀ ht.le α]
  refine (iInf₂_le zdot' hzdot').trans (Finset.sum_le_sum fun α _ ↦ ?_)
  have hsplit := lintegral_add_compl
    (fun r : ℝ ↦ reactionCostENN (sys.rate α (ω.conc r.toNNReal) (ω.slow r.toNNReal)) (zdot' α r))
    (measurableSet_Iic (a := (T₀ : ℝ))) (μ := volume.restrict (Set.Ioi (0 : ℝ)))
  rw [← hsplit]
  have hcompl :
      (∫⁻ r in (Set.Iic (T₀ : ℝ))ᶜ,
        reactionCostENN (sys.rate α (ω.conc r.toNNReal) (ω.slow r.toNNReal)) (zdot' α r)
        ∂volume.restrict (Set.Ioi (0 : ℝ))) = 0 := by
    rw [Measure.restrict_restrict measurableSet_Iic.compl, Set.compl_Iic, Set.Ioi_inter_Ioi]
    have hzero : EqOn
        (fun r : ℝ ↦ reactionCostENN (sys.rate α (ω.conc r.toNNReal) (ω.slow r.toNNReal))
          (zdot' α r))
        (fun _ ↦ 0) (Set.Ioi (max (T₀ : ℝ) 0)) := fun r hr ↦ by
      have hrT : (T₀ : ℝ) < r := (le_max_left _ _).trans_lt hr
      dsimp only [zdot']
      rw [ite_eq_right_iff.mpr fun h ↦ absurd h (not_le.mpr hrT)]
      exact reactionCostENN_self_eq_zero (sys.rate_nonneg _ _ _)
    rw [setLIntegral_congr_fun measurableSet_Ioi hzero]
    simp
  rw [hcompl, add_zero, Measure.restrict_restrict measurableSet_Iic,
    show Set.Iic (T₀ : ℝ) ∩ Set.Ioi (0 : ℝ) = Set.Ioc (0 : ℝ) (T₀ : ℝ) from Set.inter_comm _ _,
    Measure.restrict_congr_set Ioo_ae_eq_Ioc.symm]
  refine le_of_eq (setLIntegral_congr_fun measurableSet_Ioo fun r hr ↦ ?_)
  have hrT_coe : r ≤ (T₀ : ℝ) := hr.2.le
  have hrT : r.toNNReal ≤ T₀ := Real.toNNReal_le_iff_le_coe.mpr hrT_coe
  dsimp only [zdot']
  rw [ite_eq_left_iff.mpr fun h ↦ absurd hrT_coe h,
    meanFieldContinuation_conc_eq_of_le sys ω₀ T₀ hrT,
    meanFieldContinuation_slow_eq_of_le sys ω₀ T₀ hrT]

end MeanFieldContinuation

end Papers.arxiv_2406_12493
