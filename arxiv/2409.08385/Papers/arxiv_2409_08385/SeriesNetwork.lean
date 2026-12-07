module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Samuel Affar, Hugh Medal, "A Successive
   Refinement Algorithm for Tri-Level Stochastic Defender-Attacker Problems with
   Decision-Dependent Probability Distributions", arXiv:2409.08385 (v1),
   https://arxiv.org/abs/2409.08385. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2409_08385.MaxFlowExample

import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Series-Network Max-Flow Recourse and Dual Counterexamples (`arXiv:2409.08385`)

Concrete 3-vertex series network `0 → 1 → 2` (`SeriesPathHom`) realizing `maxFlowRecourse`,
`penalizedMaxFlowRecourse`, and `RecourseLP` (`seriesFlowRecourseLP`), together with compiling
counterexamples for the Section 8.1 max-flow dual and flow-conservation discrepancies documented in
`README.md#formalization-notes`:

- **Series-path flow formulas and Cormican–Morton–Wood envelope gap**: exact bottleneck flow formula
  `maxFlowRecourse_seriesPath` (`2 * min (ω 0) (ω 1)`) and strict fractional gap
  `penalizedMaxFlow_lt_maxFlow_fractional_witness` (`0 < 1` at `ξ ≡ 1/2`).
- **Concrete `RecourseLP` match**: `seriesFlowRecourseLP`, proving `lpRecourse = -maxFlowRecourse`
  on `[0, 1]^2` (`seriesFlowRecourseLP_eq_neg_maxFlow`) and
  `lpBinaryPenaltyRecourse = -2 * max 0 (ω 0 + ω 1 - 1)`
  (`seriesFlowBinaryPenalty_eq_neg_penalizedMaxFlow`).
- **Section 8.1 dual and conservation counterexamples**:
  `exists_maxFlowDual_unfixed_omission_counterexample`,
  `exists_maxFlowDual_complement_prob_counterexample`,
  `exists_maxFlowStandardDual_unfixed_omission_counterexample`,
  `exists_maxFlowDual_reversed_epigraph_counterexample`,
  `exists_maxFlowDefender_reversed_sense_counterexample`, and
  `exists_maxFlow_flowConservation_sign_counterexample`.

## Main declarations

- `Papers.arxiv_2409_08385.SeriesPathHom`, `Papers.arxiv_2409_08385.seriesCap`,
  `Papers.arxiv_2409_08385.seriesHalfXi`, `Papers.arxiv_2409_08385.seriesEdge01`,
  `Papers.arxiv_2409_08385.seriesEdge12`, `Papers.arxiv_2409_08385.seriesArcEquiv`,
  `Papers.arxiv_2409_08385.liftSeriesXi`, `Papers.arxiv_2409_08385.maxFlowRecourse_seriesPath`,
  `Papers.arxiv_2409_08385.sum_seriesPathHom`,
  `Papers.arxiv_2409_08385.penalizedMaxFlow_lt_maxFlow_fractional_witness`.
- `Papers.arxiv_2409_08385.exists_maxFlowDual_unfixed_omission_counterexample`,
  `Papers.arxiv_2409_08385.exists_maxFlowDual_complement_prob_counterexample`,
  `Papers.arxiv_2409_08385.exists_maxFlowStandardDual_unfixed_omission_counterexample`,
  `Papers.arxiv_2409_08385.exists_maxFlowDual_reversed_epigraph_counterexample`,
  `Papers.arxiv_2409_08385.exists_maxFlowDefender_reversed_sense_counterexample`,
  `Papers.arxiv_2409_08385.exists_maxFlow_flowConservation_sign_counterexample`.
- `Papers.arxiv_2409_08385.seriesFlowRecourseLP`,
  `Papers.arxiv_2409_08385.seriesFlowRecourseLP_eq_neg_maxFlow`,
  `Papers.arxiv_2409_08385.seriesFlowBinaryPenalty_eq_neg_penalizedMaxFlow`.

## Source correspondence

- `main.tex` (`arXiv:2409.08385v1`, Section 8.1 at `main.tex:675–749`, `(24)`–`(29)` at
  `main.tex:679–748`): `seriesFlowRecourseLP`, `seriesFlowRecourseLP_eq_neg_maxFlow`,
  `seriesFlowBinaryPenalty_eq_neg_penalizedMaxFlow`,
  `penalizedMaxFlow_lt_maxFlow_fractional_witness`, and the six Section 8.1 counterexamples.

## Formalization Notes

See `README.md#formalization-notes` for Section 8.1 (`main.tex:677–686, 710, 715, 724,
730–748`).
-/

public section

namespace Papers.arxiv_2409_08385

open scoped BigOperators Matrix
open TauCeti Optimization

section SeriesNetworkInstantiation

/-- Arrow family of the 3-vertex series network `0 → 1 → 2` (`0` = source, `1` = intermediate
node, `2` = sink). -/
@[expose] def SeriesPathHom (v w : Fin 3) : Type :=
  if (v = 0 ∧ w = 1) ∨ (v = 1 ∧ w = 2) then Unit else Empty

/-- Finite type instance for arrows `SeriesPathHom v w`. -/
instance instFintypeSeriesPathHom (v w : Fin 3) : Fintype (SeriesPathHom v w) := by
  unfold SeriesPathHom; split_ifs <;> infer_instance

/-- Decidable equality instance for arrows `SeriesPathHom v w`. -/
instance instDecidableEqSeriesPathHom (v w : Fin 3) : DecidableEq (SeriesPathHom v w) := by
  unfold SeriesPathHom; split_ifs <;> infer_instance

/-- Subsingleton instance ensuring at most one arc per ordered vertex pair in `SeriesPathHom`. -/
instance instSubsingletonSeriesPathHom (v w : Fin 3) : Subsingleton (SeriesPathHom v w) := by
  unfold SeriesPathHom; split_ifs <;> infer_instance

/-- Nominal capacity `2` on each arc of `SeriesPathHom`. -/
@[expose] noncomputable def seriesCap : Assignment SeriesPathHom ℝ := fun _ _ _ ↦ 2

lemma seriesCap_def : seriesCap = (fun _ _ _ ↦ (2 : ℝ)) := rfl

@[simp, grind =] lemma seriesCap_apply {v w : Fin 3} (e : SeriesPathHom v w) :
    seriesCap e = 2 := rfl

/-- Constant fractional availability `ξ ≡ 1 / 2` on `SeriesPathHom`. -/
@[expose] noncomputable def seriesHalfXi : (Σ v w, SeriesPathHom v w) → ℝ := fun _ ↦ (1 / 2 : ℝ)

lemma seriesHalfXi_def : seriesHalfXi = (fun _ ↦ (1 / 2 : ℝ)) := rfl

@[simp, grind =] lemma seriesHalfXi_apply (a : Σ v w, SeriesPathHom v w) :
    seriesHalfXi a = 1 / 2 := rfl

/-- Canonical unique arrow `0 → 1` in `SeriesPathHom`. -/
@[expose] def seriesEdge01 : SeriesPathHom 0 1 := by
  unfold SeriesPathHom
  rw [ite_eq_left_iff.mpr fun h ↦ absurd (.inl ⟨rfl, rfl⟩) h]
  exact ()

/-- Canonical unique arrow `1 → 2` in `SeriesPathHom`. -/
@[expose] def seriesEdge12 : SeriesPathHom 1 2 := by
  unfold SeriesPathHom
  rw [ite_eq_left_iff.mpr fun h ↦ absurd (.inr ⟨rfl, rfl⟩) h]
  exact ()

/-- Explicit equivalence between the arrow sigma type `(Σ v w, SeriesPathHom v w)` and `Fin 2`
(`0` = arc `0 → 1`, `1` = arc `1 → 2`). -/
@[expose] def seriesArcEquiv : (Σ v w, SeriesPathHom v w) ≃ Fin 2 where
  toFun a :=
    match a with
    | ⟨0, 1, _⟩ => 0
    | ⟨1, 2, _⟩ => 1
    | ⟨0, 0, e⟩ => Empty.elim e
    | ⟨0, 2, e⟩ => Empty.elim e
    | ⟨1, 0, e⟩ => Empty.elim e
    | ⟨1, 1, e⟩ => Empty.elim e
    | ⟨2, 0, e⟩ => Empty.elim e
    | ⟨2, 1, e⟩ => Empty.elim e
    | ⟨2, 2, e⟩ => Empty.elim e
  invFun i := if i = 0 then ⟨0, 1, seriesEdge01⟩ else ⟨1, 2, seriesEdge12⟩
  left_inv a := by
    rcases a with ⟨v, w, e⟩
    fin_cases v <;> fin_cases w <;>
      first | exact Empty.elim e | (dsimp; congr 2)
  right_inv i := by fin_cases i <;> rfl

@[simp] lemma seriesArcEquiv_zero (e : SeriesPathHom 0 1) :
    seriesArcEquiv ⟨0, 1, e⟩ = 0 := rfl

@[simp] lemma seriesArcEquiv_one (e : SeriesPathHom 1 2) :
    seriesArcEquiv ⟨1, 2, e⟩ = 1 := rfl

@[simp] lemma seriesArcEquiv_symm_zero :
    seriesArcEquiv.symm 0 = ⟨0, 1, seriesEdge01⟩ := rfl

@[simp] lemma seriesArcEquiv_symm_one :
    seriesArcEquiv.symm 1 = ⟨1, 2, seriesEdge12⟩ := rfl

private lemma seriesHom_sum_eq {v w : Fin 3}
    (e₀ : SeriesPathHom v w) (g : SeriesPathHom v w → ℝ) :
    ∑ e : SeriesPathHom v w, g e = g e₀ :=
  Fintype.sum_subsingleton g e₀

/-- Lift a 2-arc availability vector `ω : Fin 2 → ℝ` to `(Σ v w, SeriesPathHom v w) → ℝ`. -/
@[expose] def liftSeriesXi (ω : Fin 2 → ℝ) : (Σ v w, SeriesPathHom v w) → ℝ :=
  fun a ↦ ω (seriesArcEquiv a)

lemma liftSeriesXi_def (ω : Fin 2 → ℝ) :
    liftSeriesXi ω = fun a ↦ ω (seriesArcEquiv a) := rfl

lemma liftSeriesXi_apply (ω : Fin 2 → ℝ) (a : Σ v w, SeriesPathHom v w) :
    liftSeriesXi ω a = ω (seriesArcEquiv a) := rfl

@[simp] lemma liftSeriesXi_zero (ω : Fin 2 → ℝ) (e : SeriesPathHom 0 1) :
    liftSeriesXi ω ⟨0, 1, e⟩ = ω 0 := rfl

@[simp] lemma liftSeriesXi_one (ω : Fin 2 → ℝ) (e : SeriesPathHom 1 2) :
    liftSeriesXi ω ⟨1, 2, e⟩ = ω 1 := rfl

/-- Exact formula for `maxFlowRecourse seriesCap 0 2 (liftSeriesXi ω)` for `0 ≤ ω`:
`2 * min (ω 0) (ω 1)` (the bottleneck capacity of the 2-arc series path). -/
theorem maxFlowRecourse_seriesPath {ω : Fin 2 → ℝ} (h0 : 0 ≤ ω 0) (h1 : 0 ≤ ω 1) :
    maxFlowRecourse seriesCap 0 2 (liftSeriesXi ω) = 2 * min (ω 0) (ω 1) := by
  have hcap : 0 ≤ seriesCap := fun _ _ _ ↦ by norm_num [seriesCap]
  have hnn : ∀ a, 0 ≤ liftSeriesXi ω a := fun a ↦ by
    change 0 ≤ ω (seriesArcEquiv a)
    rcases Fin.eq_zero_or_eq_succ (seriesArcEquiv a) with hi | ⟨j, hj⟩
    · rw [hi]; exact h0
    · have hj1 : seriesArcEquiv a = 1 := by fin_cases j; exact hj
      rw [hj1]; exact h1
  rw [maxFlowRecourse_eq_minCut hcap (by decide : (0 : Fin 3) ≠ 2) hnn]
  have hcut0 : arrowSum (scaledCap seriesCap (liftSeriesXi ω)) {0} ({0}ᶜ) = 2 * ω 0 := by
    have hc : ({0}ᶜ : Finset (Fin 3)) = {1, 2} := by decide
    rw [arrowSum_def, hc, Finset.sum_singleton, Finset.sum_pair (by decide : (1 : Fin 3) ≠ 2)]
    have he1 : ∑ e : SeriesPathHom 0 1, scaledCap seriesCap (liftSeriesXi ω) e = 2 * ω 0 := by
      rw [seriesHom_sum_eq seriesEdge01]
      simp [scaledCap_apply, seriesCap]
    have he2 : ∑ e : SeriesPathHom 0 2, scaledCap seriesCap (liftSeriesXi ω) e = 0 := by
      have : IsEmpty (SeriesPathHom 0 2) := ⟨fun e ↦ Empty.elim e⟩
      simp
    linarith
  have hcut01 : arrowSum (scaledCap seriesCap (liftSeriesXi ω)) {0, 1} ({0, 1}ᶜ) = 2 * ω 1 := by
    have hc : ({0, 1}ᶜ : Finset (Fin 3)) = {2} := by decide
    rw [arrowSum_def, hc, Finset.sum_pair (by decide : (0 : Fin 3) ≠ 1),
      Finset.sum_singleton, Finset.sum_singleton]
    have he1 : ∑ e : SeriesPathHom 0 2, scaledCap seriesCap (liftSeriesXi ω) e = 0 := by
      have : IsEmpty (SeriesPathHom 0 2) := ⟨fun e ↦ Empty.elim e⟩
      simp
    have he2 : ∑ e : SeriesPathHom 1 2, scaledCap seriesCap (liftSeriesXi ω) e = 2 * ω 1 := by
      rw [seriesHom_sum_eq seriesEdge12]
      simp [scaledCap_apply, seriesCap]
    linarith
  have hadm : ∀ T : Finset (Fin 3), (0 : Fin 3) ∈ T → (2 : Fin 3) ∉ T → T = {0} ∨ T = {0, 1} := by
    intro T h0T h2T
    by_cases h1T : (1 : Fin 3) ∈ T
    · right; ext x; fin_cases x <;> simp_all
    · left; ext x; fin_cases x <;> simp_all
  rcases le_total (ω 0) (ω 1) with hle | hle
  · rw [min_eq_left hle]
    have hmin : TerminalCut.IsMinimum
        (fun S : Finset (Fin 3) ↦ arrowSum (scaledCap seriesCap (liftSeriesXi ω)) S Sᶜ)
        {0} {2} {0} := by
      rw [TerminalCut.isMinimum_singleton_iff]
      refine ⟨by simp, by simp, fun T h0T h2T ↦ ?_⟩
      rcases hadm T h0T h2T with rfl | rfl
      · exact le_rfl
      · linarith [hcut0, hcut01]
    rw [hmin.pairMinimumValue_eq, hcut0]
  · rw [min_eq_right hle]
    have hmin : TerminalCut.IsMinimum
        (fun S : Finset (Fin 3) ↦ arrowSum (scaledCap seriesCap (liftSeriesXi ω)) S Sᶜ)
        {0} {2} {0, 1} := by
      rw [TerminalCut.isMinimum_singleton_iff]
      refine ⟨by simp, by simp, fun T h0T h2T ↦ ?_⟩
      rcases hadm T h0T h2T with rfl | rfl
      · linarith [hcut0, hcut01]
      · exact le_rfl
    rw [hmin.pairMinimumValue_eq, hcut01]

/-- Sum of any real-valued arc function over `SeriesPathHom` reduces to `0 → 1` plus `1 → 2`. -/
lemma sum_seriesPathHom {g : (v : Fin 3) → (w : Fin 3) → SeriesPathHom v w → ℝ} :
    (∑ v : Fin 3, ∑ w : Fin 3, ∑ e : SeriesPathHom v w, g v w e) =
      g 0 1 seriesEdge01 + g 1 2 seriesEdge12 := by
  have hempty : ∀ {v w : Fin 3}, IsEmpty (SeriesPathHom v w) →
      (∑ e : SeriesPathHom v w, g v w e) = 0 := fun _ ↦ by simp
  rw [Fin.sum_univ_three]
  simp only [Fin.sum_univ_three,
    hempty (⟨fun e ↦ Empty.elim e⟩ : IsEmpty (SeriesPathHom 0 0)),
    hempty (⟨fun e ↦ Empty.elim e⟩ : IsEmpty (SeriesPathHom 0 2)),
    hempty (⟨fun e ↦ Empty.elim e⟩ : IsEmpty (SeriesPathHom 1 0)),
    hempty (⟨fun e ↦ Empty.elim e⟩ : IsEmpty (SeriesPathHom 1 1)),
    hempty (⟨fun e ↦ Empty.elim e⟩ : IsEmpty (SeriesPathHom 2 0)),
    hempty (⟨fun e ↦ Empty.elim e⟩ : IsEmpty (SeriesPathHom 2 1)),
    hempty (⟨fun e ↦ Empty.elim e⟩ : IsEmpty (SeriesPathHom 2 2)),
    seriesHom_sum_eq seriesEdge01, seriesHom_sum_eq seriesEdge12]
  ring

/-- Convex lower-envelope gap on `SeriesPathHom`: at fractional `ξ ≡ 1 / 2`,
`penalizedMaxFlowRecourse seriesCap 0 2 seriesHalfXi = 0 < 1 =
maxFlowRecourse seriesCap 0 2 seriesHalfXi`. -/
theorem penalizedMaxFlow_lt_maxFlow_fractional_witness :
    penalizedMaxFlowRecourse seriesCap 0 2 seriesHalfXi = 0 ∧
      maxFlowRecourse seriesCap 0 2 seriesHalfXi = 1 := by
  have hcap : 0 ≤ seriesCap := fun _ _ _ ↦ by norm_num [seriesCap]
  have hxi_eq : seriesHalfXi = liftSeriesXi (fun _ ↦ 1 / 2) := rfl
  have hmax : maxFlowRecourse seriesCap 0 2 seriesHalfXi = 1 := by
    rw [hxi_eq, maxFlowRecourse_seriesPath (by norm_num) (by norm_num)]
    norm_num
  have hpen : penalizedMaxFlowRecourse seriesCap 0 2 seriesHalfXi = 0 := by
    rw [penalizedMaxFlowRecourse_apply]
    refine le_antisymm ?_ ?_
    · have hNe : ((fun f : Flow seriesCap 0 2 ↦
          f.toBoundedFlow.val - ∑ v : Fin 3, ∑ w : Fin 3, ∑ e : SeriesPathHom v w,
            (1 - seriesHalfXi ⟨v, w, e⟩) * f.toFun e) '' Set.univ).Nonempty :=
        ⟨_, Flow.zero hcap, Set.mem_univ _, rfl⟩
      refine csSup_le hNe ?_
      rintro _ ⟨f, _, rfl⟩
      have h01 : f.toBoundedFlow.val = arrowSum f.toFun {0} ({0}ᶜ) - arrowSum f.toFun ({0}ᶜ) {0} :=
        f.val_eq_arrowSum_sub (by simp) (by simp)
      have h01' : f.toBoundedFlow.val =
          arrowSum f.toFun {0, 1} ({0, 1}ᶜ) - arrowSum f.toFun ({0, 1}ᶜ) {0, 1} :=
        f.val_eq_arrowSum_sub (by simp) (by simp)
      have hback1 : 0 ≤ arrowSum f.toFun ({0}ᶜ) {0} := by
        rw [arrowSum_def]
        exact Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun e _ ↦
          f.nonneg e
      have hback2 : 0 ≤ arrowSum f.toFun ({0, 1}ᶜ) {0, 1} := by
        rw [arrowSum_def]
        exact Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun e _ ↦
          f.nonneg e
      have hf01 : arrowSum f.toFun {0} ({0}ᶜ) = f.toFun seriesEdge01 := by
        have hc : ({0}ᶜ : Finset (Fin 3)) = {1, 2} := by decide
        rw [arrowSum_def, hc, Finset.sum_singleton, Finset.sum_pair (by decide : (1 : Fin 3) ≠ 2)]
        have he1 : (∑ e : SeriesPathHom 0 1, f.toFun e) = f.toFun seriesEdge01 :=
          seriesHom_sum_eq seriesEdge01 _
        have he2 : (∑ e : SeriesPathHom 0 2, f.toFun e) = 0 := by
          have : IsEmpty (SeriesPathHom 0 2) := ⟨fun e ↦ Empty.elim e⟩; simp
        linarith
      have hf12 : arrowSum f.toFun {0, 1} ({0, 1}ᶜ) = f.toFun seriesEdge12 := by
        have hc : ({0, 1}ᶜ : Finset (Fin 3)) = {2} := by decide
        rw [arrowSum_def, hc, Finset.sum_pair (by decide : (0 : Fin 3) ≠ 1),
          Finset.sum_singleton, Finset.sum_singleton]
        have he1 : (∑ e : SeriesPathHom 0 2, f.toFun e) = 0 := by
          have : IsEmpty (SeriesPathHom 0 2) := ⟨fun e ↦ Empty.elim e⟩; simp
        have he2 : (∑ e : SeriesPathHom 1 2, f.toFun e) = f.toFun seriesEdge12 :=
          seriesHom_sum_eq seriesEdge12 _
        linarith
      have hpen_sum : ∑ v : Fin 3, ∑ w : Fin 3, ∑ e : SeriesPathHom v w,
            (1 - seriesHalfXi ⟨v, w, e⟩) * f.toFun e =
          (1 / 2 : ℝ) * f.toFun seriesEdge01 + (1 / 2 : ℝ) * f.toFun seriesEdge12 := by
        rw [sum_seriesPathHom]
        norm_num [seriesHalfXi]
      linarith
    · refine le_csSup (penalizedMaxFlowObj_bddAbove (by decide : (0 : Fin 3) ≠ 2) seriesHalfXi)
        ⟨Flow.zero hcap, Set.mem_univ _, ?_⟩
      simp [Flow.val_zero, Flow.zero_toFun]
  exact ⟨hpen, hmax⟩

/-- Counterexample on `SeriesPathHom` verifying that summing `cap e * β e` only over fixed-available
arcs `1(λ)` (omitting unfixed arcs where `0 < ξbar < 1`) fails to upper-bound
`penalizedMaxFlowRecourse`: at `ξbar = (1, 1/2)` (arc `0 → 1` fixed to `1`, arc `1 → 2` unfixed at
mean `1/2`), `α = (0, 0, 1)` and `β = (0, 1/2)` satisfy `MaxFlowDualFeasible`, the true
`penalizedMaxFlowRecourse` equals `1`, whereas summing `cap * β` only over fixed-`1` arcs gives
`0 < 1`. -/
theorem exists_maxFlowDual_unfixed_omission_counterexample :
    ∃ (ξbar : (Σ v w, SeriesPathHom v w) → ℝ) (α : Fin 3 → ℝ) (β : Assignment SeriesPathHom ℝ),
      ξbar ⟨0, 1, seriesEdge01⟩ = 1 ∧
      ξbar ⟨1, 2, seriesEdge12⟩ = 1 / 2 ∧
      MaxFlowDualFeasible (Fin 3) SeriesPathHom 0 2 ξbar α β ∧
      penalizedMaxFlowRecourse seriesCap 0 2 ξbar = 1 ∧
      seriesCap seriesEdge01 * β seriesEdge01 = 0 ∧
      ¬ (penalizedMaxFlowRecourse seriesCap 0 2 ξbar ≤
          seriesCap seriesEdge01 * β seriesEdge01) := by
  let ξbar := liftSeriesXi (fun i ↦ if i = 0 then 1 else 1 / 2)
  let α : Fin 3 → ℝ := fun v ↦ if v = 2 then 1 else 0
  let β : Assignment SeriesPathHom ℝ := fun v w _ ↦ if v = 1 ∧ w = 2 then 1 / 2 else 0
  have hξ0 : ξbar ⟨0, 1, seriesEdge01⟩ = 1 := rfl
  have hξ1 : ξbar ⟨1, 2, seriesEdge12⟩ = 1 / 2 := rfl
  have hDual : MaxFlowDualFeasible (Fin 3) SeriesPathHom 0 2 ξbar α β := by
    refine ⟨by simp [α], by simp [α], fun v w e ↦ ?_, fun v w e ↦ ?_⟩
    · dsimp [β]; split_ifs <;> norm_num
    · fin_cases v <;> fin_cases w
      · exact Empty.elim e
      · have he : e = seriesEdge01 := Subsingleton.elim _ _; subst he
        change (0 : ℝ) ≤ α 0 - α 1 + β seriesEdge01 + (1 - ξbar ⟨0, 1, seriesEdge01⟩)
        rw [hξ0]; norm_num [α, β]
      · exact Empty.elim e
      · exact Empty.elim e
      · exact Empty.elim e
      · have he : e = seriesEdge12 := Subsingleton.elim _ _; subst he
        change (0 : ℝ) ≤ α 1 - α 2 + β seriesEdge12 + (1 - ξbar ⟨1, 2, seriesEdge12⟩)
        rw [hξ1]; norm_num [α, β]
      · exact Empty.elim e
      · exact Empty.elim e
      · exact Empty.elim e
  have hle : penalizedMaxFlowRecourse seriesCap 0 2 ξbar ≤ 1 := by
    have hw := maxFlowDual_weak_duality (cap := seriesCap)
      (fun _ _ _ ↦ by norm_num [seriesCap]) hDual
    have hsum : (∑ v : Fin 3, ∑ w : Fin 3, ∑ e : SeriesPathHom v w, seriesCap e * β e) = 1 := by
      rw [sum_seriesPathHom]; norm_num [seriesCap, β]
    linarith
  have hge : 1 ≤ penalizedMaxFlowRecourse seriesCap 0 2 ξbar := by
    let fFun : Assignment SeriesPathHom ℝ := fun _ _ _ ↦ 2
    have hf_mem : fFun ∈ Set.Icc 0 seriesCap :=
      ⟨fun _ _ _ ↦ by norm_num [fFun], fun _ _ _ ↦ by norm_num [fFun, seriesCap]⟩
    have hempty : ∀ {u w : Fin 3}, IsEmpty (SeriesPathHom u w) →
        (∑ e : SeriesPathHom u w, fFun e) = 0 := fun _ ↦ by simp
    have hf_cons : ∀ v : Fin 3, v ≠ 0 → v ≠ 2 → excessAt fFun v = 0 := fun v hv0 hv2 ↦ by
      have hv1 : v = 1 := by fin_cases v <;> simp_all
      subst hv1
      rw [excessAt_def, Fin.sum_univ_three, Fin.sum_univ_three]
      simp only [hempty (⟨fun e ↦ Empty.elim e⟩ : IsEmpty (SeriesPathHom 1 1)),
        hempty (⟨fun e ↦ Empty.elim e⟩ : IsEmpty (SeriesPathHom 2 1)),
        hempty (⟨fun e ↦ Empty.elim e⟩ : IsEmpty (SeriesPathHom 1 0)),
        seriesHom_sum_eq seriesEdge01, seriesHom_sum_eq seriesEdge12]
      norm_num [fFun]
    have hf_val : excessAt fFun 2 = 2 := by
      rw [excessAt_def, Fin.sum_univ_three, Fin.sum_univ_three]
      simp only [hempty (⟨fun e ↦ Empty.elim e⟩ : IsEmpty (SeriesPathHom 0 2)),
        hempty (⟨fun e ↦ Empty.elim e⟩ : IsEmpty (SeriesPathHom 2 2)),
        hempty (⟨fun e ↦ Empty.elim e⟩ : IsEmpty (SeriesPathHom 2 0)),
        hempty (⟨fun e ↦ Empty.elim e⟩ : IsEmpty (SeriesPathHom 2 1)),
        seriesHom_sum_eq seriesEdge12]
      norm_num [fFun]
    let f : Flow seriesCap 0 2 := ⟨⟨fFun, hf_mem, hf_cons⟩, by linarith⟩
    have hobj : f.toBoundedFlow.val -
        ∑ v : Fin 3, ∑ w : Fin 3, ∑ e : SeriesPathHom v w,
          (1 - ξbar ⟨v, w, e⟩) * f.toFun e = 1 := by
      have hv : f.toBoundedFlow.val = 2 := by rw [BoundedFlow.val_def]; exact hf_val
      rw [hv, sum_seriesPathHom, hξ0, hξ1]
      change (2 : ℝ) - ((1 - 1) * fFun seriesEdge01 + (1 - 1 / 2) * fFun seriesEdge12) = 1
      norm_num [fFun]
    rw [← hobj]
    exact le_csSup (penalizedMaxFlowObj_bddAbove (by decide : (0 : Fin 3) ≠ 2) ξbar)
      ⟨f, Set.mem_univ f, rfl⟩
  have hpen_eq : penalizedMaxFlowRecourse seriesCap 0 2 ξbar = 1 := le_antisymm hle hge
  have h01_zero : seriesCap seriesEdge01 * β seriesEdge01 = 0 := by norm_num [seriesCap, β]
  refine ⟨ξbar, α, β, hξ0, hξ1, hDual, hpen_eq, h01_zero, ?_⟩
  rw [hpen_eq, h01_zero]
  norm_num

/-- Counterexample on `SeriesPathHom` verifying that writing `1 - contestStateProb 0 ℓ ℓ'` instead
of `1 - contestStateProb 1 ℓ ℓ'` in the dualized max-flow constraint invalidates weak duality: when
both arcs are defended at `ℓ = 1` and unattacked (`ℓ' = 0`), the true survival probability is
`contestStateProb 1 1 0 = 1` so `penalizedMaxFlowRecourse = 2`, whereas
`1 - contestStateProb 0 1 0 = 1` allows `α = (0, 0, 1)` and `β = 0` to satisfy
`0 ≤ α v - α w + β e + (1 - contestStateProb 0 1 0)` on every arc while giving dual objective
`∑ cap * β = 0 < 2 = penalizedMaxFlowRecourse`. -/
theorem exists_maxFlowDual_complement_prob_counterexample :
    ∃ (α : Fin 3 → ℝ) (β : Assignment SeriesPathHom ℝ),
      α 0 = 0 ∧ α 2 = 1 ∧ (∀ v w (e : SeriesPathHom v w), 0 ≤ β e) ∧
      (∀ v w (e : SeriesPathHom v w), 0 ≤ α v - α w + β e + (1 - contestStateProb 0 1 0)) ∧
      (∑ v : Fin 3, ∑ w : Fin 3, ∑ e : SeriesPathHom v w, seriesCap e * β e) = 0 ∧
      penalizedMaxFlowRecourse seriesCap 0 2 (fun _ ↦ contestStateProb 1 1 0) = 2 ∧
      ¬ (penalizedMaxFlowRecourse seriesCap 0 2 (fun _ ↦ contestStateProb 1 1 0) ≤
          ∑ v : Fin 3, ∑ w : Fin 3, ∑ e : SeriesPathHom v w, seriesCap e * β e) := by
  let α : Fin 3 → ℝ := fun v ↦ if v = 2 then 1 else 0
  let β : Assignment SeriesPathHom ℝ := fun _ _ _ ↦ 0
  have h1 : contestStateProb 1 1 0 = 1 := by simp [contestStateProb_apply, contestSuccessProb_apply]
  have h0 : contestStateProb 0 1 0 = 0 := by simp [contestStateProb_apply, contestSuccessProb_apply]
  have hcap : 0 ≤ seriesCap := fun _ _ _ ↦ by norm_num [seriesCap]
  have hpen : penalizedMaxFlowRecourse seriesCap 0 2 (fun _ ↦ contestStateProb 1 1 0) = 2 := by
    have hfn : (fun _ : (Σ v w, SeriesPathHom v w) ↦ contestStateProb 1 1 0) =
        liftSeriesXi (fun _ ↦ 1) := funext fun _ ↦ h1
    have hbin : ∀ a, liftSeriesXi (fun _ ↦ 1) a = 0 ∨ liftSeriesXi (fun _ ↦ 1) a = 1 :=
      fun _ ↦ .inr rfl
    rw [hfn,
      penalizedMaxFlowRecourse_eq_maxFlowRecourse_of_binary hcap (by decide : (0 : Fin 3) ≠ 2) hbin,
      maxFlowRecourse_seriesPath zero_le_one zero_le_one]
    norm_num
  have hsum : (∑ v : Fin 3, ∑ w : Fin 3, ∑ e : SeriesPathHom v w, seriesCap e * β e) = 0 := by
    rw [sum_seriesPathHom]
    norm_num [β]
  refine ⟨α, β, by simp [α], by simp [α], fun _ _ _ ↦ le_rfl, fun v w e ↦ ?_, hsum, hpen, ?_⟩
  · rw [h0]
    fin_cases v <;> fin_cases w <;> first | exact Empty.elim e | norm_num [α, β]
  · rw [hpen, hsum]
    norm_num

/-- Counterexample showing that restricting the scaled dual cut sum to fixed-`1` arcs (omitting
unfixed arcs) violates weak duality: on `SeriesPathHom` at `ξbar = (1, 1/2)`, `α = (0, 0, 1)` and
`β = (0, 1)` satisfy `MaxFlowStandardDualFeasible` and `maxFlowRecourse seriesCap 0 2 ξbar = 1`,
whereas summing `scaledCap` only over arc `0 → 1` gives `0 < 1`. -/
theorem exists_maxFlowStandardDual_unfixed_omission_counterexample :
    ∃ (ξbar : (Σ v w, SeriesPathHom v w) → ℝ) (α : Fin 3 → ℝ) (β : Assignment SeriesPathHom ℝ),
      ξbar ⟨0, 1, seriesEdge01⟩ = 1 ∧
      ξbar ⟨1, 2, seriesEdge12⟩ = 1 / 2 ∧
      MaxFlowStandardDualFeasible (Fin 3) SeriesPathHom 0 2 α β ∧
      maxFlowRecourse seriesCap 0 2 ξbar = 1 ∧
      scaledCap seriesCap ξbar seriesEdge01 * β seriesEdge01 = 0 ∧
      ¬ (maxFlowRecourse seriesCap 0 2 ξbar ≤
          scaledCap seriesCap ξbar seriesEdge01 * β seriesEdge01) := by
  let ξbar := liftSeriesXi (fun i ↦ if i = 0 then 1 else 1 / 2)
  let α : Fin 3 → ℝ := fun v ↦ if v = 2 then 1 else 0
  let β : Assignment SeriesPathHom ℝ := fun v w _ ↦ if v = 1 ∧ w = 2 then 1 else 0
  have hξ0 : ξbar ⟨0, 1, seriesEdge01⟩ = 1 := rfl
  have hξ1 : ξbar ⟨1, 2, seriesEdge12⟩ = 1 / 2 := rfl
  have hDual : MaxFlowStandardDualFeasible (Fin 3) SeriesPathHom 0 2 α β := by
    refine ⟨by simp [α], by simp [α], fun v w e ↦ ?_, fun v w e ↦ ?_⟩
    · dsimp [β]; split_ifs <;> norm_num
    · fin_cases v <;> fin_cases w <;> first | exact Empty.elim e | norm_num [α, β]
  have hmax : maxFlowRecourse seriesCap 0 2 ξbar = 1 := by
    change maxFlowRecourse seriesCap 0 2 (liftSeriesXi fun i ↦ if i = 0 then 1 else 1 / 2) = 1
    rw [maxFlowRecourse_seriesPath (by norm_num) (by norm_num)]
    norm_num
  have h01 : scaledCap seriesCap ξbar seriesEdge01 * β seriesEdge01 = 0 := by
    simp [scaledCap_apply, seriesCap, β]
  refine ⟨ξbar, α, β, hξ0, hξ1, hDual, hmax, h01, ?_⟩
  rw [hmax, h01]
  norm_num

/-- Counterexample showing that reversing the epigraph inequality `∑ cap * β ≤ θ₀` to
`θ₀ ≤ ∑ cap * β` under minimization makes `θ₀` unbounded below: on `SeriesPathHom` at `ξbar ≡ 1`,
`α = (0, 0, 1)` and `β = (0, 1)` satisfy `MaxFlowDualFeasible` with dual sum `2`, so
`θ₀ ≤ ∑ cap * β` admits `θ₀ = -100 < 2 = maxFlowRecourse`. -/
theorem exists_maxFlowDual_reversed_epigraph_counterexample :
    ∃ (θ₀ : ℝ) (α : Fin 3 → ℝ) (β : Assignment SeriesPathHom ℝ),
      MaxFlowDualFeasible (Fin 3) SeriesPathHom 0 2 (fun _ ↦ 1) α β ∧
      θ₀ ≤ ∑ v : Fin 3, ∑ w : Fin 3, ∑ e : SeriesPathHom v w, seriesCap e * β e ∧
      θ₀ < maxFlowRecourse seriesCap 0 2 (fun _ ↦ 1) := by
  let α : Fin 3 → ℝ := fun v ↦ if v = 2 then 1 else 0
  let β : Assignment SeriesPathHom ℝ := fun v w _ ↦ if v = 1 ∧ w = 2 then 1 else 0
  have hDual : MaxFlowDualFeasible (Fin 3) SeriesPathHom 0 2 (fun _ ↦ 1) α β := by
    refine ⟨by simp [α], by simp [α], fun v w e ↦ ?_, fun v w e ↦ ?_⟩
    · dsimp [β]; split_ifs <;> norm_num
    · fin_cases v <;> fin_cases w <;>
        first | exact Empty.elim e | (change (0 : ℝ) ≤ α _ - α _ + β e + (1 - 1); norm_num [α, β])
  have hsum : (∑ v : Fin 3, ∑ w : Fin 3, ∑ e : SeriesPathHom v w, seriesCap e * β e) = 2 := by
    rw [sum_seriesPathHom]; norm_num [seriesCap, β]
  have hmax : maxFlowRecourse seriesCap 0 2 (fun _ ↦ 1) = 2 := by
    have hfn : (fun _ : (Σ v w, SeriesPathHom v w) ↦ (1 : ℝ)) = liftSeriesXi (fun _ ↦ 1) := rfl
    rw [hfn, maxFlowRecourse_seriesPath zero_le_one zero_le_one]; norm_num
  refine ⟨-100, α, β, hDual, ?_, ?_⟩ <;> linarith

/-- Counterexample showing that reversing the max-flow defender epigraph constraint to
`∑ scaledCap * β ≤ θ₀` admits arbitrarily large `θ₀` above `maxFlowRecourse`: on `SeriesPathHom`
at `ξbar ≡ 1`, `α = (0, 0, 1)` and `β = (0, 1)` satisfy `MaxFlowStandardDualFeasible` with cut
value `2 = maxFlowRecourse`, yet `∑ scaledCap * β ≤ θ₀` admits `θ₀ = 100 > maxFlowRecourse`. -/
theorem exists_maxFlowDefender_reversed_sense_counterexample :
    ∃ (θ₀ : ℝ) (α : Fin 3 → ℝ) (β : Assignment SeriesPathHom ℝ),
      MaxFlowStandardDualFeasible (Fin 3) SeriesPathHom 0 2 α β ∧
      (∑ v : Fin 3, ∑ w : Fin 3, ∑ e : SeriesPathHom v w,
        scaledCap seriesCap (fun _ ↦ 1) e * β e) ≤ θ₀ ∧
      maxFlowRecourse seriesCap 0 2 (fun _ ↦ 1) < θ₀ := by
  let α : Fin 3 → ℝ := fun v ↦ if v = 2 then 1 else 0
  let β : Assignment SeriesPathHom ℝ := fun v w _ ↦ if v = 1 ∧ w = 2 then 1 else 0
  have hDual : MaxFlowStandardDualFeasible (Fin 3) SeriesPathHom 0 2 α β := by
    refine ⟨by simp [α], by simp [α], fun v w e ↦ ?_, fun v w e ↦ ?_⟩
    · dsimp [β]; split_ifs <;> norm_num
    · fin_cases v <;> fin_cases w <;> first | exact Empty.elim e | norm_num [α, β]
  have hsum : (∑ v : Fin 3, ∑ w : Fin 3, ∑ e : SeriesPathHom v w,
      scaledCap seriesCap (fun _ ↦ 1) e * β e) = 2 := by
    rw [sum_seriesPathHom]
    norm_num [scaledCap_apply, seriesCap, β]
  have hmax : maxFlowRecourse seriesCap 0 2 (fun _ ↦ 1) = 2 := by
    have hfn : (fun _ : (Σ v w, SeriesPathHom v w) ↦ (1 : ℝ)) = liftSeriesXi (fun _ ↦ 1) := rfl
    rw [hfn, maxFlowRecourse_seriesPath zero_le_one zero_le_one]
    norm_num
  refine ⟨100, α, β, hDual, ?_, ?_⟩ <;> linarith

/-- Witness showing that on `SeriesPathHom` (`0 → 1 → 2`), where source `0` has no incoming
arcs and arc flows `y` are nonnegative, the outflow-minus-inflow convention
`outflow 0 - inflow 0 = -y_ts` enforces `y_ts ≤ 0`, whereas
`0 < maxFlowRecourse seriesCap 0 2 (fun _ ↦ 1)`. -/
theorem exists_maxFlow_flowConservation_sign_counterexample :
    (∀ (y : Assignment SeriesPathHom ℝ) (y_ts : ℝ),
      (∀ v w (e : SeriesPathHom v w), 0 ≤ y e) →
      (∑ w : Fin 3, ∑ e : SeriesPathHom 0 w, y e) -
        (∑ v : Fin 3, ∑ e : SeriesPathHom v 0, y e) = -y_ts →
      y_ts ≤ 0) ∧
    (0 : ℝ) < maxFlowRecourse seriesCap 0 2 (fun _ ↦ 1) := by
  refine ⟨fun y y_ts hy hbal ↦ ?_, ?_⟩
  · have hin0 : (∑ v : Fin 3, ∑ e : SeriesPathHom v 0, y e) = 0 := by
      refine Finset.sum_eq_zero fun v _ ↦ Finset.sum_eq_zero fun e _ ↦ ?_
      fin_cases v <;> exact Empty.elim e
    have hout0 : 0 ≤ ∑ w : Fin 3, ∑ e : SeriesPathHom 0 w, y e :=
      Finset.sum_nonneg fun w _ ↦ Finset.sum_nonneg fun e _ ↦ hy 0 w e
    linarith
  · have hfn : (fun _ : (Σ v w, SeriesPathHom v w) ↦ (1 : ℝ)) = liftSeriesXi (fun _ ↦ 1) := rfl
    rw [hfn, maxFlowRecourse_seriesPath zero_le_one zero_le_one]
    norm_num

/-- Concrete `RecourseLP` instantiation for negated maximum-flow recourse on `SeriesPathHom`:
two arc flow variables `y : Fin 2 → ℝ` (`y 0` on `0 → 1`, `y 1` on `1 → 2`) with conservation
`y 0 - y 1 = 0` at internal vertex `1`, box domain `0 ≤ y j ≤ 2`, variable upper bounds
`y j ≤ 2 * ω j`, and minimization objective `-y 0`. -/
@[expose] noncomputable def seriesFlowRecourseLP : RecourseLP Unit (Fin 2) (Fin 2) where
  cost := fun j ↦ if j = 0 then -1 else 0
  mat := Matrix.of fun _ j ↦ if j = 0 then 1 else -1
  rhs := fun _ ↦ 0
  rhsUB := fun ω j ↦ 2 * ω j
  domain := {y | ∀ j, 0 ≤ y j ∧ y j ≤ 2}
  convex_domain := by
    rintro y₁ hy₁ y₂ hy₂ a b ha hb hab j
    have h1 := hy₁ j
    have h2 := hy₂ j
    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
    refine ⟨add_nonneg (mul_nonneg ha h1.1) (mul_nonneg hb h2.1), ?_⟩
    calc
      a * y₁ j + b * y₂ j ≤ a * 2 + b * 2 :=
        add_le_add (mul_le_mul_of_nonneg_left h1.2 ha) (mul_le_mul_of_nonneg_left h2.2 hb)
      _ = (a + b) * 2 := by ring
      _ = 2 := by rw [hab, one_mul]

@[simp, grind =] lemma seriesFlowRecourseLP_cost (j : Fin 2) :
    seriesFlowRecourseLP.cost j = if j = 0 then -1 else 0 := rfl

@[simp, grind =] lemma seriesFlowRecourseLP_mat (i : Unit) (j : Fin 2) :
    seriesFlowRecourseLP.mat i j = if j = 0 then 1 else -1 := rfl

@[simp, grind =] lemma seriesFlowRecourseLP_rhs (i : Unit) :
    seriesFlowRecourseLP.rhs i = 0 := rfl

@[simp, grind =] lemma seriesFlowRecourseLP_rhsUB (ω : Fin 2 → ℝ) (j : Fin 2) :
    seriesFlowRecourseLP.rhsUB ω j = 2 * ω j := rfl

@[simp, grind =] lemma mem_seriesFlowRecourseLP_domain {y : Fin 2 → ℝ} :
    y ∈ seriesFlowRecourseLP.domain ↔ ∀ j, 0 ≤ y j ∧ y j ≤ 2 := .rfl

/-- On `ω ∈ [0, 1]^2`, `lpRecourse seriesFlowRecourseLP ω` equals
`-maxFlowRecourse seriesCap 0 2 (liftSeriesXi ω)`. -/
theorem seriesFlowRecourseLP_eq_neg_maxFlow {ω : Fin 2 → ℝ}
    (h0 : ω 0 ∈ Set.Icc 0 1) (h1 : ω 1 ∈ Set.Icc 0 1) :
    lpRecourse seriesFlowRecourseLP ω = -maxFlowRecourse seriesCap 0 2 (liftSeriesXi ω) := by
  rw [maxFlowRecourse_seriesPath h0.1 h1.1, lpRecourse_apply]
  let m := 2 * min (ω 0) (ω 1)
  have hm0 : 0 ≤ m := mul_nonneg (by norm_num) (le_min h0.1 h1.1)
  have hm2 : m ≤ 2 := by
    have hmin1 : min (ω 0) (ω 1) ≤ 1 := (min_le_left _ _).trans h0.2
    linarith
  have hm_fe : lpPrimalFeasible seriesFlowRecourseLP ω (fun _ ↦ m) := by
    refine ⟨fun _ ↦ ⟨hm0, hm2⟩, ?_, fun j ↦ ?_⟩
    · ext ⟨⟩
      simp [seriesFlowRecourseLP, Matrix.mulVec, dotProduct, Fin.sum_univ_two]
    · fin_cases j
      · exact mul_le_mul_of_nonneg_left (min_le_left _ _) (by norm_num)
      · exact mul_le_mul_of_nonneg_left (min_le_right _ _) (by norm_num)
  have hcost_val : ∀ y : Fin 2 → ℝ, seriesFlowRecourseLP.cost ⬝ᵥ y = -y 0 := fun y ↦ by
    rw [dotProduct, Fin.sum_univ_two]
    simp [seriesFlowRecourseLP]
  have hlow : ∀ y, lpPrimalFeasible seriesFlowRecourseLP ω y →
      -m ≤ seriesFlowRecourseLP.cost ⬝ᵥ y := by
    rintro y ⟨_, hy_eq, hy_ub⟩
    have hcons : y 0 - y 1 = 0 := by
      have hc := congrFun hy_eq ()
      simpa [seriesFlowRecourseLP, Matrix.mulVec, dotProduct, Fin.sum_univ_two, sub_eq_add_neg]
        using hc
    have hy01 : y 0 = y 1 := sub_eq_zero.mp hcons
    have hub0 : y 0 ≤ 2 * ω 0 := hy_ub 0
    have hub1 : y 0 ≤ 2 * ω 1 := hy01.trans_le (hy_ub 1)
    have hub_min : y 0 ≤ m := by
      rcases min_cases (ω 0) (ω 1) with ⟨hmin, _⟩ | ⟨hmin, _⟩ <;>
        [exact hub0.trans_eq (by simp [m, hmin]); exact hub1.trans_eq (by simp [m, hmin])]
    rw [hcost_val y]
    linarith
  change sInf ((seriesFlowRecourseLP.cost ⬝ᵥ ·) ''
    {y | lpPrimalFeasible seriesFlowRecourseLP ω y}) = -m
  refine le_antisymm ?_ ?_
  · exact csInf_le ⟨-m, by rintro _ ⟨y, hy, rfl⟩; exact hlow y hy⟩
      ⟨fun _ ↦ m, hm_fe, hcost_val _⟩
  · exact le_csInf ⟨-m, fun _ ↦ m, hm_fe, hcost_val _⟩
      (by rintro _ ⟨y, hy, rfl⟩; exact hlow y hy)

/-- Closed-form evaluation of `lpBinaryPenaltyRecourse seriesFlowRecourseLP (fun _ ↦ 1) ω`:
`-2 * max 0 (ω 0 + ω 1 - 1)`. -/
theorem seriesFlowBinaryPenalty_eq_neg_penalizedMaxFlow {ω : Fin 2 → ℝ} :
    lpBinaryPenaltyRecourse seriesFlowRecourseLP (fun _ ↦ 1) ω =
      -2 * max 0 (ω 0 + ω 1 - 1) := by
  rw [lpBinaryPenaltyRecourse_apply]
  let c := ω 0 + ω 1 - 1
  have hobj_eq : ∀ y : Fin 2 → ℝ,
      y ∈ {y | y ∈ seriesFlowRecourseLP.domain ∧
        seriesFlowRecourseLP.mat *ᵥ y = seriesFlowRecourseLP.rhs} →
      seriesFlowRecourseLP.cost ⬝ᵥ y + ∑ j : Fin 2, (1 : ℝ) * (1 - ω j) * y j = -c * y 0 := by
    rintro y ⟨_, hy_eq⟩
    have hcons : y 0 - y 1 = 0 := by
      have hc := congrFun hy_eq ()
      simpa [seriesFlowRecourseLP, Matrix.mulVec, dotProduct, Fin.sum_univ_two, sub_eq_add_neg]
        using hc
    have hy01 : y 1 = y 0 := (sub_eq_zero.mp hcons).symm
    have h1 : seriesFlowRecourseLP.cost ⬝ᵥ y = -y 0 := by
      rw [dotProduct, Fin.sum_univ_two]
      simp [seriesFlowRecourseLP]
    have h2 : (∑ j : Fin 2, (1 : ℝ) * (1 - ω j) * y j) =
        (1 - ω 0) * y 0 + (1 - ω 1) * y 0 := by
      rw [Fin.sum_univ_two, hy01]
      ring
    rw [h1, h2]
    dsimp [c]
    ring
  have hlow : ∀ y : Fin 2 → ℝ,
      y ∈ {y | y ∈ seriesFlowRecourseLP.domain ∧
        seriesFlowRecourseLP.mat *ᵥ y = seriesFlowRecourseLP.rhs} →
      -2 * max 0 c ≤ seriesFlowRecourseLP.cost ⬝ᵥ y + ∑ j : Fin 2, (1 : ℝ) * (1 - ω j) * y j := by
    rintro y hy
    rw [hobj_eq y hy]
    have hy0 := hy.1 0
    rcases le_total c 0 with hc0 | hc0
    · rw [max_eq_left hc0]
      nlinarith [hy0.1]
    · rw [max_eq_right hc0]
      nlinarith [hy0.2]
  let yStar : Fin 2 → ℝ := fun _ ↦ if 0 ≤ c then 2 else 0
  have hyStar_mem : yStar ∈ {y | y ∈ seriesFlowRecourseLP.domain ∧
      seriesFlowRecourseLP.mat *ᵥ y = seriesFlowRecourseLP.rhs} := by
    refine ⟨fun _ ↦ by dsimp [yStar]; split_ifs <;> norm_num, ?_⟩
    ext ⟨⟩
    simp [seriesFlowRecourseLP, yStar, Matrix.mulVec, dotProduct]
  have hyStar_val :
      seriesFlowRecourseLP.cost ⬝ᵥ yStar + ∑ j : Fin 2, (1 : ℝ) * (1 - ω j) * yStar j =
        -2 * max 0 c := by
    rw [hobj_eq yStar hyStar_mem]
    dsimp [yStar]
    split_ifs with hc0
    · rw [max_eq_right hc0]; ring
    · push Not at hc0
      rw [max_eq_left hc0.le]; ring
  refine le_antisymm ?_ ?_
  · exact csInf_le ⟨-2 * max 0 c, by rintro _ ⟨y, hy, rfl⟩; exact hlow y hy⟩
      ⟨yStar, hyStar_mem, hyStar_val⟩
  · exact le_csInf ⟨-2 * max 0 c, yStar, hyStar_mem, hyStar_val⟩
      (by rintro _ ⟨y, hy, rfl⟩; exact hlow y hy)

end SeriesNetworkInstantiation

end Papers.arxiv_2409_08385
