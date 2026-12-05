module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Dorit S. Hochbaum, Philipp Baumann, Olivier
   Goldschmidt, Yiqing Zhang, "A Fast and Effective Breakpoints Heuristic Algorithm for the
   Quadratic Knapsack Problem", arXiv:2408.12183v2, https://arxiv.org/abs/2408.12183v2, DOI:
   https://doi.org/10.1016/j.ejor.2024.12.019. Original paper copyright (c) 2024 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import PaperLib.Combinatorics.Network.ParametricCut
public import Papers.arxiv_2408_12183.CompactMinCut
public import Papers.arxiv_2408_12183.LagrangianEnvelope

import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Parametric Minimum Cuts, Nested Breakpoints, and Piecewise Concave Envelope

This module formalizes Section 6 (`\label{sec:parametric}`) and the parametric breakpoint
structure of Section 4 of Hochbaum–Baumann–Goldschmidt–Zhang (`arXiv:2408.12183`):

1. **GGT parametric network structure**: Under multiplier negation `μ ↦ -μ`, the
   `s`-excess capacities `qkpStCap inst (-μ)` form a Gallo–Grigoriadis–Tarjan (GGT)
   parametric capacity family (`TauCeti.IsGGTParametricCapacity`), with source capacities
   nonincreasing in `λ`, sink capacities nondecreasing in `λ`, and original arc capacities
   constant in `λ`.
2. **Extremal minimum cuts and solution enclosures**: Defines `parametricMinCutSmallest inst lam`
   and `parametricMinCutLargest inst lam` as the projections of the least and greatest minimum
   `s`–`t` cuts of the `s`-excess flow network (Figure 5), proving both solve `λ`-QKP, bracket every
   `λ`-QKP maximizer (`S_min ⊆ S ⊆ S_max`), and are QKP-optimal at their respective budgets for
   `λ ≥ 0`.
3. **Nestedness and `≤ n` breakpoint cardinality bounds (`main.tex`, line 314)**: Proves weak
   nestedness `S_{λ₁} ⊆ S_{λ₂}` for all `λ₂ ≤ λ₁`, strict cross-solution nestedness for any
   `λ₂ < λ₁` when all node costs are positive (`0 < q_i`), and the chain cardinality bounds: at
   most `n + 1` distinct canonical cuts (including `∅`) and at most `n` nonempty canonical cuts.
4. **Piecewise-linear concave envelope & breakpoint bracketing**: Constructs `nonnegCutFinset`,
   establishes a shared multiplier `0 < λ*` for every pair of consecutive nonnegative cuts
   `S₁ ⊂ S₂`, proves `concaveEnvelope` is affine with slope `(f(S₂) - f(S₁)) / (q(S₂) - q(S₁))`
   on `[q(S₁), q(S₂)]`, and provides exact breakpoint/bracket extraction for any `B ≥ 0`.

## Main declarations

- **GGT parametric capacities**: `Papers.arxiv_2408_12183.qkpParamCap`,
  `Papers.arxiv_2408_12183.isGGTParametricCapacity_qkpParamCap`,
  `Papers.arxiv_2408_12183.qkpStCap_source_anti`, `Papers.arxiv_2408_12183.qkpStCap_sink_mono`,
  `Papers.arxiv_2408_12183.qkpStCap_original_const`.
- **Canonical parametric cuts**: `Papers.arxiv_2408_12183.parametricMinCutSmallest`,
  `Papers.arxiv_2408_12183.parametricMinCutLargest`,
  `Papers.arxiv_2408_12183.isRelaxedQKPOpt_parametricMinCutSmallest`,
  `Papers.arxiv_2408_12183.isRelaxedQKPOpt_parametricMinCutLargest`,
  `Papers.arxiv_2408_12183.parametricMinCutSmallest_subset_of_isRelaxedQKPOpt`,
  `Papers.arxiv_2408_12183.subset_parametricMinCutLargest_of_isRelaxedQKPOpt`,
  `Papers.arxiv_2408_12183.isQKPOptimal_parametricMinCutSmallest`,
  `Papers.arxiv_2408_12183.qkpOptVal_eq_concaveEnvelope_parametricMinCutSmallest`.
- **Nestedness & cardinality bounds**: `parametricMinCutSmallest_subset_of_le`,
  `Papers.arxiv_2408_12183.parametricMinCutLargest_subset_of_le`,
  `Papers.arxiv_2408_12183.supermodular_qkpObj`,
  `Papers.arxiv_2408_12183.isRelaxedQKPOpt_subset_of_lt`,
  `Papers.arxiv_2408_12183.parametricMinCutLargest_subset_smallest_of_lt`,
  `Papers.arxiv_2408_12183.ncard_range_parametricMinCutSmallest_le`,
  `Papers.arxiv_2408_12183.ncard_range_parametricMinCutSmallest_sdiff_empty_le`.
- **Piecewise concave envelope & bracketing**: `Papers.arxiv_2408_12183.nonnegCutFinset`,
  `Papers.arxiv_2408_12183.IsConsecutiveCut`,
  `Papers.arxiv_2408_12183.exists_shared_lam_of_isConsecutiveCut`,
  `Papers.arxiv_2408_12183.segment_slope_anti_of_isConsecutiveCut`,
  `Papers.arxiv_2408_12183.first_positive_breakpoint_densest`,
  `Papers.arxiv_2408_12183.concaveEnvelope_eq_segment_of_isConsecutiveCut`,
  `Papers.arxiv_2408_12183.exists_nonnegCutFinset_bracket_or_full`.

## Source correspondence

Corresponds to Section 6 (`\label{sec:parametric}`, `main.tex` lines 311–315) on the Figure 5
(`\label{fig:graph3}`) parametric flow network and the concave envelope breakpoint geometry in
Section 4 (`\label{sec:Lagrange-envelope}`) and Section 7 (`main.tex` lines 318–320) of
Hochbaum–Baumann–Goldschmidt–Zhang (`arXiv:2408.12183`).
-/

@[expose] public section

namespace Papers.arxiv_2408_12183

open Finset

/-! ### GGT parametric network structure for Figure 5 (`s`-excess network) -/

section GGTParametric

variable {V : Type*}

/-- Canonical `Fintype` instance for digraph arrow homs `inst.graph.AdjHom u v`. -/
@[instance_reducible]
noncomputable def qkpAdjFintype (inst : QKPInstance V) (u v : V) :
    Fintype (inst.graph.AdjHom u v) := by
  classical exact Fintype.ofFinite _

private lemma qkpStTerminalDisjoint_aux :
    Disjoint ({Sum.inr false} : Finset (V ⊕ Bool)) {Sum.inr true} :=
  Finset.disjoint_singleton.mpr (Sum.inr_injective.ne Bool.false_ne_true)

private lemma stTerminalNe_aux : (Sum.inr false : V ⊕ Bool) ≠ Sum.inr true :=
  Sum.inr_injective.ne Bool.false_ne_true

/-- Source capacities in `qkpStCap inst` are nonincreasing (antitone) in `λ`. -/
theorem qkpStCap_source_anti [Fintype V] (inst : QKPInstance V) {lam₁ lam₂ : ℝ}
    (hle : lam₁ ≤ lam₂) {i : V} (hi : i ∈ (Finset.univ : Finset V)) :
    qkpStCap inst lam₂
        (TauCeti.AuxTerminalHom.source (Q := inst.graph.AdjHom) (B := Finset.univ) hi) ≤
      qkpStCap inst lam₁
        (TauCeti.AuxTerminalHom.source (Q := inst.graph.AdjHom) (B := Finset.univ) hi) := by
  simp only [qkpStCap_source]
  exact max_le_max (nodeExcessWeight_anti inst hle i) le_rfl

/-- Sink capacities in `qkpStCap inst` are nondecreasing (monotone) in `λ`. -/
theorem qkpStCap_sink_mono [Fintype V] (inst : QKPInstance V) {lam₁ lam₂ : ℝ}
    (hle : lam₁ ≤ lam₂) {j : V} (hj : j ∈ (Finset.univ : Finset V)) :
    qkpStCap inst lam₁
        (TauCeti.AuxTerminalHom.sink (Q := inst.graph.AdjHom) (A := Finset.univ) hj) ≤
      qkpStCap inst lam₂
        (TauCeti.AuxTerminalHom.sink (Q := inst.graph.AdjHom) (A := Finset.univ) hj) := by
  simp only [qkpStCap_sink]
  exact max_le_max (neg_le_neg (nodeExcessWeight_anti inst hle j)) le_rfl

/-- Original digraph arc capacities in `qkpStCap inst` are constant in `λ`. -/
theorem qkpStCap_original_const [Fintype V] (inst : QKPInstance V) (lam₁ lam₂ : ℝ) {u v : V}
    (e : inst.graph.AdjHom u v) :
    qkpStCap inst lam₁
        (TauCeti.AuxTerminalHom.original (A := Finset.univ) (B := Finset.univ) e) =
      qkpStCap inst lam₂
        (TauCeti.AuxTerminalHom.original (A := Finset.univ) (B := Finset.univ) e) := by
  simp only [qkpStCap_original]

/-- Reparameterized `s`-excess capacities `μ ↦ qkpStCap inst (-μ)`, putting the network in
standard increasing-source / decreasing-sink GGT form. -/
noncomputable def qkpParamCap [Fintype V] (inst : QKPInstance V) (mu : ℝ) :
    TauCeti.Assignment
      (TauCeti.AuxTerminalHom inst.graph.AdjHom Finset.univ Finset.univ) ℝ :=
  qkpStCap inst (-mu)

lemma qkpParamCap_def [Fintype V] (inst : QKPInstance V) (mu : ℝ) :
    qkpParamCap inst mu = qkpStCap inst (-mu) := rfl

@[simp, grind =]
lemma qkpParamCap_neg [Fintype V] (inst : QKPInstance V) (lam : ℝ) :
    qkpParamCap inst (-lam) = qkpStCap inst lam := by
  simp [qkpParamCap_def]

/-- `qkpParamCap inst` satisfies `TauCeti.IsGGTParametricCapacity` with respect to source
`Sum.inr false` and sink `Sum.inr true`. -/
theorem isGGTParametricCapacity_qkpParamCap [Fintype V] (inst : QKPInstance V) :
    TauCeti.IsGGTParametricCapacity (qkpParamCap inst) (Sum.inr false) (Sum.inr true) := by
  rw [TauCeti.isGGTParametricCapacity_iff]
  refine ⟨fun mu ↦ qkpStCap_nonneg inst (-mu), ?_, ?_, ?_⟩
  · intro mu₁ mu₂ hle v hvt e
    rcases v with i | b
    · rw [TauCeti.AuxTerminalHom.eq_source e, qkpParamCap_def, qkpParamCap_def]
      exact qkpStCap_source_anti inst (neg_le_neg hle) _
    · cases b with
      | false => exact PEmpty.elim e
      | true => exact PEmpty.elim e
  · intro mu₁ mu₂ hle u hus e
    rcases u with j | b
    · rw [TauCeti.AuxTerminalHom.eq_sink e, qkpParamCap_def, qkpParamCap_def]
      exact qkpStCap_sink_mono inst (neg_le_neg hle) _
    · cases b with
      | false => exact PEmpty.elim e
      | true => exact PEmpty.elim e
  · intro mu₁ mu₂ u v hus hvt e
    rcases u with i | b <;> rcases v with j | b'
    · rw [← TauCeti.AuxTerminalHom.original_originalEquiv_symm e, qkpParamCap_def, qkpParamCap_def]
      exact qkpStCap_original_const inst (-mu₁) (-mu₂) _
    · cases b' with
      | false => exact PEmpty.elim e
      | true => exact absurd rfl hvt
    · cases b with
      | false => exact absurd rfl hus
      | true => exact PEmpty.elim e
    · cases b with
      | false => exact PEmpty.elim e
      | true => exact PEmpty.elim e

end GGTParametric

/-! ### Extremal minimum cuts and `λ`-QKP solution enclosures -/

section ExtremalCuts

variable {V : Type*}

private lemma mem_qkpStLift_iff [DecidableEq V] (S : Finset V) (x : V ⊕ Bool) :
    x ∈ qkpStLift S ↔ x = Sum.inr false ∨ ∃ v ∈ S, Sum.inl v = x := by
  change x ∈ insert (Sum.inr false) (S.map Function.Embedding.inl) ↔ _
  simp only [mem_insert, mem_map, Function.Embedding.inl_apply]

private lemma qkpStLift_toLeft_of_isAdmissible [DecidableEq V]
    {T : Finset (V ⊕ Bool)}
    (hT : TauCeti.TerminalCut.IsAdmissible ({Sum.inr false} : Finset (V ⊕ Bool))
      {Sum.inr true} T) :
    qkpStLift T.toLeft = T := by
  obtain ⟨hσ, hτ⟩ := TauCeti.TerminalCut.isAdmissible_singleton.mp hT
  ext x
  rw [mem_qkpStLift_iff]
  cases x with
  | inl v => simp
  | inr b =>
    cases b with
    | false => simp [hσ]
    | true => simp [hτ]

private lemma toLeft_subset_toLeft_iff_of_isAdmissible
    {T₁ T₂ : Finset (V ⊕ Bool)}
    (h₁ : TauCeti.TerminalCut.IsAdmissible ({Sum.inr false} : Finset (V ⊕ Bool))
      {Sum.inr true} T₁)
    (h₂ : TauCeti.TerminalCut.IsAdmissible ({Sum.inr false} : Finset (V ⊕ Bool))
      {Sum.inr true} T₂) :
    T₁.toLeft ⊆ T₂.toLeft ↔ T₁ ⊆ T₂ := by
  classical
  constructor
  · intro hsub x hx
    rw [← qkpStLift_toLeft_of_isAdmissible h₁, mem_qkpStLift_iff] at hx
    rw [← qkpStLift_toLeft_of_isAdmissible h₂, mem_qkpStLift_iff]
    rcases hx with rfl | ⟨v, hv, rfl⟩
    · exact Or.inl rfl
    · exact Or.inr ⟨v, hsub hv, rfl⟩
  · intro hsub v hv
    rw [Finset.mem_toLeft] at hv ⊢
    exact hsub hv

/-- Canonical smallest minimum-cut solution `S_λ` of `λ`-QKP in the `s`-excess flow network. -/
noncomputable def parametricMinCutSmallest [Fintype V] [DecidableEq V] (inst : QKPInstance V)
    (lam : ℝ) : Finset V :=
  let _ := qkpAdjFintype inst
  let hsub := (isGGTParametricCapacity_qkpParamCap inst).isSubmodular_arrowSum (-lam)
  (TauCeti.TerminalCut.smallest hsub
    (Finset.disjoint_singleton.mpr (Sum.inr_injective.ne Bool.false_ne_true))).toLeft

/-- Canonical largest minimum-cut solution of `λ`-QKP in the `s`-excess flow network. -/
noncomputable def parametricMinCutLargest [Fintype V] [DecidableEq V] (inst : QKPInstance V)
    (lam : ℝ) : Finset V :=
  let _ := qkpAdjFintype inst
  let hsub := (isGGTParametricCapacity_qkpParamCap inst).isSubmodular_arrowSum (-lam)
  (TauCeti.TerminalCut.largest hsub
    (Finset.disjoint_singleton.mpr (Sum.inr_injective.ne Bool.false_ne_true))).toLeft

lemma parametricMinCutSmallest_def [Fintype V] [DecidableEq V] (inst : QKPInstance V)
    (lam : ℝ) :
    parametricMinCutSmallest inst lam =
      let _ := qkpAdjFintype inst
      let hsub := (isGGTParametricCapacity_qkpParamCap inst).isSubmodular_arrowSum (-lam)
      (TauCeti.TerminalCut.smallest hsub
        (Finset.disjoint_singleton.mpr (Sum.inr_injective.ne Bool.false_ne_true))).toLeft := rfl

lemma parametricMinCutLargest_def [Fintype V] [DecidableEq V] (inst : QKPInstance V)
    (lam : ℝ) :
    parametricMinCutLargest inst lam =
      let _ := qkpAdjFintype inst
      let hsub := (isGGTParametricCapacity_qkpParamCap inst).isSubmodular_arrowSum (-lam)
      (TauCeti.TerminalCut.largest hsub
        (Finset.disjoint_singleton.mpr (Sum.inr_injective.ne Bool.false_ne_true))).toLeft := rfl

/-- For any `lam : ℝ`, `parametricMinCutSmallest inst lam` is `λ`-QKP optimal. -/
theorem isRelaxedQKPOpt_parametricMinCutSmallest [Fintype V] [DecidableEq V]
    (inst : QKPInstance V) (lam : ℝ) :
    IsRelaxedQKPOpt inst lam (parametricMinCutSmallest inst lam) := by
  let _ := qkpAdjFintype inst
  let hsub := (isGGTParametricCapacity_qkpParamCap inst).isSubmodular_arrowSum (-lam)
  have hmin := (TauCeti.TerminalCut.isLeast_smallest hsub qkpStTerminalDisjoint_aux).1
  have hmin' :
      TauCeti.TerminalCut.IsMinimum (fun U ↦ TauCeti.arrowSum (qkpStCap inst lam) U Uᶜ)
        {Sum.inr false} {Sum.inr true}
        (TauCeti.TerminalCut.smallest hsub qkpStTerminalDisjoint_aux) := by
    simpa [qkpParamCap_neg] using hmin
  exact ((isMinimum_qkpStCap_iff inst lam).mp hmin').2

/-- For any `lam : ℝ`, `parametricMinCutLargest inst lam` is `λ`-QKP optimal. -/
theorem isRelaxedQKPOpt_parametricMinCutLargest [Fintype V] [DecidableEq V]
    (inst : QKPInstance V) (lam : ℝ) :
    IsRelaxedQKPOpt inst lam (parametricMinCutLargest inst lam) := by
  let _ := qkpAdjFintype inst
  let hsub := (isGGTParametricCapacity_qkpParamCap inst).isSubmodular_arrowSum (-lam)
  have hmin := (TauCeti.TerminalCut.isGreatest_largest hsub qkpStTerminalDisjoint_aux).1
  have hmin' :
      TauCeti.TerminalCut.IsMinimum (fun U ↦ TauCeti.arrowSum (qkpStCap inst lam) U Uᶜ)
        {Sum.inr false} {Sum.inr true}
        (TauCeti.TerminalCut.largest hsub qkpStTerminalDisjoint_aux) := by
    simpa [qkpParamCap_neg] using hmin
  exact ((isMinimum_qkpStCap_iff inst lam).mp hmin').2

/-- `parametricMinCutSmallest inst lam` is contained in every `λ`-QKP maximizer `S`. -/
theorem parametricMinCutSmallest_subset_of_isRelaxedQKPOpt [Fintype V] [DecidableEq V]
    (inst : QKPInstance V) {lam : ℝ} {S : Finset V} (hS : IsRelaxedQKPOpt inst lam S) :
    parametricMinCutSmallest inst lam ⊆ S := by
  let _ := qkpAdjFintype inst
  let hsub := (isGGTParametricCapacity_qkpParamCap inst).isSubmodular_arrowSum (-lam)
  have hminS :
      TauCeti.TerminalCut.IsMinimum (fun U ↦ TauCeti.arrowSum (qkpParamCap inst (-lam)) U Uᶜ)
        {Sum.inr false} {Sum.inr true} (qkpStLift S) := by
    rw [qkpParamCap_neg]
    exact (isMinimum_qkpStCap_lift_iff inst lam S).mpr hS
  have hle := (TauCeti.TerminalCut.isLeast_smallest hsub qkpStTerminalDisjoint_aux).2 hminS
  have hadm := (TauCeti.TerminalCut.isLeast_smallest hsub qkpStTerminalDisjoint_aux).1.admissible
  rw [← toLeft_subset_toLeft_iff_of_isAdmissible hadm (isAdmissible_qkpStLift S), toLeft_qkpStLift]
    at hle
  exact hle

/-- Every `λ`-QKP maximizer `S` is contained in `parametricMinCutLargest inst lam`. -/
theorem subset_parametricMinCutLargest_of_isRelaxedQKPOpt [Fintype V] [DecidableEq V]
    (inst : QKPInstance V) {lam : ℝ} {S : Finset V} (hS : IsRelaxedQKPOpt inst lam S) :
    S ⊆ parametricMinCutLargest inst lam := by
  let _ := qkpAdjFintype inst
  let hsub := (isGGTParametricCapacity_qkpParamCap inst).isSubmodular_arrowSum (-lam)
  have hminS :
      TauCeti.TerminalCut.IsMinimum (fun U ↦ TauCeti.arrowSum (qkpParamCap inst (-lam)) U Uᶜ)
        {Sum.inr false} {Sum.inr true} (qkpStLift S) := by
    rw [qkpParamCap_neg]
    exact (isMinimum_qkpStCap_lift_iff inst lam S).mpr hS
  have hle := (TauCeti.TerminalCut.isGreatest_largest hsub qkpStTerminalDisjoint_aux).2 hminS
  have hadm := (TauCeti.TerminalCut.isGreatest_largest hsub qkpStTerminalDisjoint_aux).1.admissible
  rw [← toLeft_subset_toLeft_iff_of_isAdmissible (isAdmissible_qkpStLift S) hadm, toLeft_qkpStLift]
    at hle
  exact hle

/-- Lifting `parametricMinCutSmallest inst lam` yields the least minimum `{s}`–`{t}` cut in
`qkpStCap inst lam` for any `Fintype` instance on `inst.graph.AdjHom`. -/
theorem isLeast_qkpStCap_lift_parametricMinCutSmallest [Fintype V] [DecidableEq V]
    (inst : QKPInstance V) [∀ u v, Fintype (inst.graph.AdjHom u v)] (lam : ℝ) :
    IsLeast
      {T | TauCeti.TerminalCut.IsMinimum
        (fun U ↦ TauCeti.arrowSum (qkpStCap inst lam) U Uᶜ) {Sum.inr false} {Sum.inr true} T}
      (qkpStLift (parametricMinCutSmallest inst lam)) := by
  refine ⟨(isMinimum_qkpStCap_lift_iff inst lam _).mpr
    (isRelaxedQKPOpt_parametricMinCutSmallest inst lam), fun T hT ↦ ?_⟩
  obtain ⟨hTadm, hTopt⟩ := (isMinimum_qkpStCap_iff inst lam).mp hT
  have hsub := parametricMinCutSmallest_subset_of_isRelaxedQKPOpt inst hTopt
  rw [← toLeft_qkpStLift (parametricMinCutSmallest inst lam)] at hsub
  exact (toLeft_subset_toLeft_iff_of_isAdmissible (isAdmissible_qkpStLift _) hTadm).mp hsub

/-- Lifting `parametricMinCutLargest inst lam` yields the greatest minimum `{s}`–`{t}` cut in
`qkpStCap inst lam` for any `Fintype` instance on `inst.graph.AdjHom`. -/
theorem isGreatest_qkpStCap_lift_parametricMinCutLargest [Fintype V] [DecidableEq V]
    (inst : QKPInstance V) [∀ u v, Fintype (inst.graph.AdjHom u v)] (lam : ℝ) :
    IsGreatest
      {T | TauCeti.TerminalCut.IsMinimum
        (fun U ↦ TauCeti.arrowSum (qkpStCap inst lam) U Uᶜ) {Sum.inr false} {Sum.inr true} T}
      (qkpStLift (parametricMinCutLargest inst lam)) := by
  refine ⟨(isMinimum_qkpStCap_lift_iff inst lam _).mpr
    (isRelaxedQKPOpt_parametricMinCutLargest inst lam), fun T hT ↦ ?_⟩
  obtain ⟨hTadm, hTopt⟩ := (isMinimum_qkpStCap_iff inst lam).mp hT
  have hsub := subset_parametricMinCutLargest_of_isRelaxedQKPOpt inst hTopt
  rw [← toLeft_qkpStLift (parametricMinCutLargest inst lam)] at hsub
  exact (toLeft_subset_toLeft_iff_of_isAdmissible hTadm (isAdmissible_qkpStLift _)).mp hsub

/-- The extremal canonical cuts satisfy `parametricMinCutSmallest inst lam ⊆
parametricMinCutLargest inst lam`. -/
theorem parametricMinCutSmallest_subset_largest [Fintype V] [DecidableEq V]
    (inst : QKPInstance V) (lam : ℝ) :
    parametricMinCutSmallest inst lam ⊆ parametricMinCutLargest inst lam :=
  parametricMinCutSmallest_subset_of_isRelaxedQKPOpt inst
    (isRelaxedQKPOpt_parametricMinCutLargest inst lam)

/-- Characterization of `parametricMinCutSmallest`: it is the unique subset that is `λ`-QKP
optimal and contained in every `λ`-QKP optimal subset. -/
theorem parametricMinCutSmallest_eq_iff [Fintype V] [DecidableEq V] (inst : QKPInstance V)
    {lam : ℝ} {S : Finset V} :
    parametricMinCutSmallest inst lam = S ↔
      IsRelaxedQKPOpt inst lam S ∧ ∀ T : Finset V, IsRelaxedQKPOpt inst lam T → S ⊆ T := by
  constructor
  · rintro rfl
    exact ⟨isRelaxedQKPOpt_parametricMinCutSmallest inst lam,
      fun _ hT ↦ parametricMinCutSmallest_subset_of_isRelaxedQKPOpt inst hT⟩
  · rintro ⟨hS, hleast⟩
    exact Finset.Subset.antisymm (parametricMinCutSmallest_subset_of_isRelaxedQKPOpt inst hS)
      (hleast _ (isRelaxedQKPOpt_parametricMinCutSmallest inst lam))

/-- Characterization of `parametricMinCutLargest`: it is the unique subset that is `λ`-QKP
optimal and contains every `λ`-QKP optimal subset. -/
theorem parametricMinCutLargest_eq_iff [Fintype V] [DecidableEq V] (inst : QKPInstance V)
    {lam : ℝ} {S : Finset V} :
    parametricMinCutLargest inst lam = S ↔
      IsRelaxedQKPOpt inst lam S ∧ ∀ T : Finset V, IsRelaxedQKPOpt inst lam T → T ⊆ S := by
  constructor
  · rintro rfl
    exact ⟨isRelaxedQKPOpt_parametricMinCutLargest inst lam,
      fun _ hT ↦ subset_parametricMinCutLargest_of_isRelaxedQKPOpt inst hT⟩
  · rintro ⟨hS, hgreat⟩
    exact Finset.Subset.antisymm (hgreat _ (isRelaxedQKPOpt_parametricMinCutLargest inst lam))
      (subset_parametricMinCutLargest_of_isRelaxedQKPOpt inst hS)

/-- If `S` is the unique `λ`-QKP maximizer, both extremal cuts equal `S`. -/
theorem parametricMinCut_eq_of_unique [Fintype V] [DecidableEq V] (inst : QKPInstance V)
    {lam : ℝ} {S : Finset V} (huniq : ∀ T : Finset V, IsRelaxedQKPOpt inst lam T ↔ T = S) :
    parametricMinCutSmallest inst lam = S ∧ parametricMinCutLargest inst lam = S := by
  have hS : IsRelaxedQKPOpt inst lam S := (huniq S).mpr rfl
  exact ⟨(parametricMinCutSmallest_eq_iff inst).mpr
      ⟨hS, fun T hT ↦ by rw [(huniq T).mp hT]⟩,
    (parametricMinCutLargest_eq_iff inst).mpr ⟨hS, fun T hT ↦ by rw [(huniq T).mp hT]⟩⟩

/-- For `0 ≤ lam`, `parametricMinCutSmallest inst lam` is QKP-optimal at its budget. -/
theorem isQKPOptimal_parametricMinCutSmallest [Fintype V] [DecidableEq V]
    (inst : QKPInstance V) {lam : ℝ} (hlam : 0 ≤ lam) :
    IsQKPOptimal inst (costSum inst (parametricMinCutSmallest inst lam))
      (parametricMinCutSmallest inst lam) :=
  (isRelaxedQKPOpt_parametricMinCutSmallest inst lam).isQKPOptimal inst hlam

/-- For `0 ≤ lam`, `parametricMinCutLargest inst lam` is QKP-optimal at its budget. -/
theorem isQKPOptimal_parametricMinCutLargest [Fintype V] [DecidableEq V]
    (inst : QKPInstance V) {lam : ℝ} (hlam : 0 ≤ lam) :
    IsQKPOptimal inst (costSum inst (parametricMinCutLargest inst lam))
      (parametricMinCutLargest inst lam) :=
  (isRelaxedQKPOpt_parametricMinCutLargest inst lam).isQKPOptimal inst hlam

/-- At every nonnegative breakpoint `S_λ`, QKP optimal value and the concave envelope agree. -/
theorem qkpOptVal_eq_concaveEnvelope_parametricMinCutSmallest [Fintype V] [DecidableEq V]
    (inst : QKPInstance V) {lam : ℝ} (hlam : 0 ≤ lam) :
    qkpOptVal inst (costSum inst (parametricMinCutSmallest inst lam)) =
      concaveEnvelope inst (costSum inst (parametricMinCutSmallest inst lam)) :=
  (isRelaxedQKPOpt_parametricMinCutSmallest inst lam).qkpOptVal_eq_concaveEnvelope inst hlam

end ExtremalCuts

/-! ### Nestedness and breakpoint cardinality bounds -/

section NestednessAndCardinality

variable {V : Type*}

/-- Nestedness of smallest minimum cuts: whenever `lam₂ ≤ lam₁`,
`parametricMinCutSmallest inst lam₁ ⊆ parametricMinCutSmallest inst lam₂`. -/
theorem parametricMinCutSmallest_subset_of_le [Fintype V] [DecidableEq V] (inst : QKPInstance V)
    {lam₁ lam₂ : ℝ} (hle : lam₂ ≤ lam₁) :
    parametricMinCutSmallest inst lam₁ ⊆ parametricMinCutSmallest inst lam₂ := by
  let _ := qkpAdjFintype inst
  let hggt := isGGTParametricCapacity_qkpParamCap inst
  have hsub := hggt.smallest_subset stTerminalNe_aux (neg_le_neg hle)
  have hadm₁ := (TauCeti.TerminalCut.isLeast_smallest (hggt.isSubmodular_arrowSum (-lam₁))
    qkpStTerminalDisjoint_aux).1.admissible
  have hadm₂ := (TauCeti.TerminalCut.isLeast_smallest (hggt.isSubmodular_arrowSum (-lam₂))
    qkpStTerminalDisjoint_aux).1.admissible
  exact (toLeft_subset_toLeft_iff_of_isAdmissible hadm₁ hadm₂).mpr hsub

/-- Nestedness of largest minimum cuts: whenever `lam₂ ≤ lam₁`,
`parametricMinCutLargest inst lam₁ ⊆ parametricMinCutLargest inst lam₂`. -/
theorem parametricMinCutLargest_subset_of_le [Fintype V] [DecidableEq V] (inst : QKPInstance V)
    {lam₁ lam₂ : ℝ} (hle : lam₂ ≤ lam₁) :
    parametricMinCutLargest inst lam₁ ⊆ parametricMinCutLargest inst lam₂ := by
  let _ := qkpAdjFintype inst
  let hggt := isGGTParametricCapacity_qkpParamCap inst
  have hsub := hggt.largest_subset stTerminalNe_aux (neg_le_neg hle)
  have hadm₁ := (TauCeti.TerminalCut.isGreatest_largest (hggt.isSubmodular_arrowSum (-lam₁))
    qkpStTerminalDisjoint_aux).1.admissible
  have hadm₂ := (TauCeti.TerminalCut.isGreatest_largest (hggt.isSubmodular_arrowSum (-lam₂))
    qkpStTerminalDisjoint_aux).1.admissible
  exact (toLeft_subset_toLeft_iff_of_isAdmissible hadm₁ hadm₂).mpr hsub

/-- Supermodularity of `qkpObj inst`: because `pairUtil ≥ 0` and `diagUtil` is modular,
`qkpObj inst S₁ + qkpObj inst S₂ ≤ qkpObj inst (S₁ ∪ S₂) + qkpObj inst (S₁ ∩ S₂)`. -/
theorem supermodular_qkpObj [DecidableEq V] (inst : QKPInstance V) (S₁ S₂ : Finset V) :
    qkpObj inst S₁ + qkpObj inst S₂ ≤ qkpObj inst (S₁ ∪ S₂) + qkpObj inst (S₁ ∩ S₂) := by
  classical
  let w : V → V → ℝ := fun i j ↦ if inst.graph.Adj i j then inst.pairUtil i j else 0
  have hw_nn : ∀ i j, 0 ≤ w i j := fun i j ↦ by
    dsimp only [w]
    split_ifs
    · exact inst.pairUtil_nonneg i j
    · exact le_rfl
  let U : Finset V := S₁ ∪ S₂
  have hpair_sub : ∀ A : Finset V, A ⊆ U →
      pairUtilSum inst A A = ∑ i ∈ U, ∑ j ∈ U, if i ∈ A ∧ j ∈ A then w i j else 0 := by
    intro A hA
    rw [pairUtilSum_eq_sum]
    rw [← Finset.sum_filter_add_sum_filter_not U (fun i ↦ i ∈ A)]
    have hi0 : ∑ i ∈ U.filter (fun i ↦ i ∉ A), ∑ j ∈ U,
        (if i ∈ A ∧ j ∈ A then w i j else 0) = 0 :=
      Finset.sum_eq_zero fun i hi ↦ Finset.sum_eq_zero fun j _ ↦ by simp [(mem_filter.mp hi).2]
    rw [hi0, add_zero]
    have hfiltA : U.filter (fun i ↦ i ∈ A) = A := by
      ext i
      exact ⟨fun h ↦ (mem_filter.mp h).2, fun h ↦ mem_filter.mpr ⟨hA h, h⟩⟩
    rw [hfiltA]
    refine Finset.sum_congr rfl fun i hi ↦ ?_
    rw [← Finset.sum_filter_add_sum_filter_not U (fun j ↦ j ∈ A)]
    have hj0 : ∑ j ∈ U.filter (fun j ↦ j ∉ A),
        (if i ∈ A ∧ j ∈ A then w i j else 0) = 0 :=
      Finset.sum_eq_zero fun j hj ↦ by simp [(mem_filter.mp hj).2]
    rw [hj0, add_zero, hfiltA]
    exact Finset.sum_congr rfl fun j hj ↦ by simp [hi, hj, w]
  have hp1 := hpair_sub S₁ Finset.subset_union_left
  have hp2 := hpair_sub S₂ Finset.subset_union_right
  have hpu := hpair_sub (S₁ ∪ S₂) Subset.rfl
  have hpi := hpair_sub (S₁ ∩ S₂) (Finset.inter_subset_left.trans Finset.subset_union_left)
  have hp_le : pairUtilSum inst S₁ S₁ + pairUtilSum inst S₂ S₂ ≤
      pairUtilSum inst (S₁ ∪ S₂) (S₁ ∪ S₂) + pairUtilSum inst (S₁ ∩ S₂) (S₁ ∩ S₂) := by
    rw [hp1, hp2, hpu, hpi, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
    refine Finset.sum_le_sum fun i _ ↦ ?_
    rw [← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
    refine Finset.sum_le_sum fun j _ ↦ ?_
    have hij := hw_nn i j
    by_cases hi1 : i ∈ S₁ <;> by_cases hi2 : i ∈ S₂ <;>
      by_cases hj1 : j ∈ S₁ <;> by_cases hj2 : j ∈ S₂ <;> simp [hi1, hi2, hj1, hj2, hij]
  have hd : diagUtilSum inst (S₁ ∪ S₂) + diagUtilSum inst (S₁ ∩ S₂) =
      diagUtilSum inst S₁ + diagUtilSum inst S₂ := by
    simp only [diagUtilSum_def]
    exact Finset.sum_union_inter ..
  rw [qkpObj_def, qkpObj_def, qkpObj_def, qkpObj_def]
  linarith

/-- Strict cross-multiplier nestedness: when all node costs are strictly positive
(`0 < inst.cost i`), for any `lam₂ < lam₁`, every `λ₁`-QKP maximizer `S₁` is a subset of every
`λ₂`-QKP maximizer `S₂`. -/
theorem isRelaxedQKPOpt_subset_of_lt (inst : QKPInstance V)
    (hcost_pos : ∀ i, 0 < inst.cost i) {lam₁ lam₂ : ℝ} (hlam : lam₂ < lam₁)
    {S₁ S₂ : Finset V} (h₁ : IsRelaxedQKPOpt inst lam₁ S₁)
    (h₂ : IsRelaxedQKPOpt inst lam₂ S₂) :
    S₁ ⊆ S₂ := by
  classical
  have h1 := h₁ (S₁ ∩ S₂)
  have h2 := h₂ (S₁ ∪ S₂)
  have hsup := supermodular_qkpObj inst S₁ S₂
  have hc_ui : costSum inst (S₁ ∪ S₂) + costSum inst (S₁ ∩ S₂) =
      costSum inst S₁ + costSum inst S₂ := by
    simp only [costSum_def]
    exact Finset.sum_union_inter ..
  have hc_sdiff : costSum inst (S₁ ∪ S₂) = costSum inst S₂ + costSum inst (S₁ \ S₂) := by
    simp only [costSum_def]
    rw [← Finset.sdiff_union_self_eq_union, Finset.sum_union Finset.sdiff_disjoint, add_comm]
  have hc1 : costSum inst S₁ - costSum inst (S₁ ∩ S₂) = costSum inst (S₁ \ S₂) := by linarith
  have hc2 : costSum inst (S₁ ∪ S₂) - costSum inst S₂ = costSum inst (S₁ \ S₂) := by linarith
  rw [relaxedQKPObj_def, relaxedQKPObj_def] at h1 h2
  have hdiff : lam₁ * (costSum inst S₁ - costSum inst (S₁ ∩ S₂)) ≤
      lam₂ * (costSum inst (S₁ ∪ S₂) - costSum inst S₂) := by linarith
  rw [hc1, hc2] at hdiff
  have hmul : (lam₁ - lam₂) * costSum inst (S₁ \ S₂) ≤ 0 := by linarith
  have hle0 : costSum inst (S₁ \ S₂) ≤ 0 :=
    nonpos_of_mul_nonpos_right hmul (sub_pos.mpr hlam)
  rw [← Finset.sdiff_eq_empty_iff_subset, Finset.eq_empty_iff_forall_notMem]
  intro i hi
  have hi_le : inst.cost i ≤ costSum inst (S₁ \ S₂) := by
    rw [costSum_def]
    exact Finset.single_le_sum (fun j _ ↦ inst.cost_nonneg j) hi
  linarith [hcost_pos i]

/-- Under positive node costs `∀ i, 0 < inst.cost i` and `lam₂ < lam₁`, even the largest
`λ₁`-QKP maximizer is contained in the smallest `λ₂`-QKP maximizer. -/
theorem parametricMinCutLargest_subset_smallest_of_lt [Fintype V] [DecidableEq V]
    (inst : QKPInstance V) (hcost_pos : ∀ i, 0 < inst.cost i) {lam₁ lam₂ : ℝ}
    (hlam : lam₂ < lam₁) :
    parametricMinCutLargest inst lam₁ ⊆ parametricMinCutSmallest inst lam₂ :=
  isRelaxedQKPOpt_subset_of_lt inst hcost_pos hlam
    (isRelaxedQKPOpt_parametricMinCutLargest inst lam₁)
    (isRelaxedQKPOpt_parametricMinCutSmallest inst lam₂)

/-- The range of smallest canonical cuts `lam ↦ parametricMinCutSmallest inst lam` forms a `⊆`
chain (`IsChain (· ⊆ ·)`). -/
theorem isChain_range_parametricMinCutSmallest [Fintype V] [DecidableEq V]
    (inst : QKPInstance V) :
    IsChain (· ⊆ ·) (Set.range (parametricMinCutSmallest inst)) := by
  rintro _ ⟨lam₁, rfl⟩ _ ⟨lam₂, rfl⟩ _
  rcases le_total lam₁ lam₂ with hle | hle
  · exact Or.inr (parametricMinCutSmallest_subset_of_le inst hle)
  · exact Or.inl (parametricMinCutSmallest_subset_of_le inst hle)

/-- The range of largest canonical cuts `lam ↦ parametricMinCutLargest inst lam` forms a `⊆`
chain (`IsChain (· ⊆ ·)`). -/
theorem isChain_range_parametricMinCutLargest [Fintype V] [DecidableEq V]
    (inst : QKPInstance V) :
    IsChain (· ⊆ ·) (Set.range (parametricMinCutLargest inst)) := by
  rintro _ ⟨lam₁, rfl⟩ _ ⟨lam₂, rfl⟩ _
  rcases le_total lam₁ lam₂ with hle | hle
  · exact Or.inr (parametricMinCutLargest_subset_of_le inst hle)
  · exact Or.inl (parametricMinCutLargest_subset_of_le inst hle)

private lemma ncard_le_card_add_one_of_isChain [Fintype V] {𝒞 : Set (Finset V)}
    (hchain : IsChain (· ⊆ ·) 𝒞) :
    𝒞.ncard ≤ Fintype.card V + 1 := by
  have hinj : Set.InjOn Finset.card 𝒞 := by
    intro S hS T hT hcard
    by_contra hne
    rcases hchain hS hT hne with hsub | hsub
    · exact (Finset.card_lt_card (Finset.ssubset_iff_subset_ne.mpr ⟨hsub, hne⟩)).ne hcard
    · exact (Finset.card_lt_card (Finset.ssubset_iff_subset_ne.mpr ⟨hsub, Ne.symm hne⟩)).ne' hcard
  have hmaps : ∀ S ∈ 𝒞, S.card ∈ ((Finset.range (Fintype.card V + 1) : Finset ℕ) : Set ℕ) := by
    intro S _
    refine Finset.mem_coe.mpr (Finset.mem_range.mpr (Nat.lt_succ_of_le (Finset.card_le_univ S)))
  calc 𝒞.ncard
      ≤ ((Finset.range (Fintype.card V + 1) : Finset ℕ) : Set ℕ).ncard :=
        Set.ncard_le_ncard_of_injOn _ hmaps hinj (Finset.finite_toSet _)
    _ = Fintype.card V + 1 := by rw [Set.ncard_coe_finset, Finset.card_range]

private lemma ncard_sdiff_empty_le_card_of_isChain [Fintype V] {𝒞 : Set (Finset V)}
    (hchain : IsChain (· ⊆ ·) 𝒞) :
    (𝒞 \ {∅}).ncard ≤ Fintype.card V := by
  have hinj : Set.InjOn Finset.card (𝒞 \ {∅}) := by
    intro S hS T hT hcard
    by_contra hne
    rcases hchain hS.1 hT.1 hne with hsub | hsub
    · exact (Finset.card_lt_card (Finset.ssubset_iff_subset_ne.mpr ⟨hsub, hne⟩)).ne hcard
    · exact (Finset.card_lt_card (Finset.ssubset_iff_subset_ne.mpr ⟨hsub, Ne.symm hne⟩)).ne' hcard
  have hmaps : ∀ S ∈ 𝒞 \ {∅}, S.card ∈ ((Finset.Icc 1 (Fintype.card V) : Finset ℕ) : Set ℕ) := by
    intro S hS
    have hpos : 1 ≤ S.card :=
      (Finset.nonempty_iff_ne_empty.mpr (Set.notMem_singleton_iff.mp hS.2)).card_pos
    exact Finset.mem_coe.mpr (Finset.mem_Icc.mpr ⟨hpos, Finset.card_le_univ S⟩)
  calc (𝒞 \ {∅}).ncard
      ≤ ((Finset.Icc 1 (Fintype.card V) : Finset ℕ) : Set ℕ).ncard :=
        Set.ncard_le_ncard_of_injOn _ hmaps hinj (Finset.finite_toSet _)
    _ = Fintype.card V := by rw [Set.ncard_coe_finset, Nat.card_Icc]; omega

/-- At most `n + 1` distinct sets occur along `lam ↦ parametricMinCutSmallest inst lam`
(including the empty set `∅`), via TauCeti's GGT chain bound on `qkpParamCap`. -/
theorem ncard_range_parametricMinCutSmallest_le [Fintype V] [DecidableEq V]
    (inst : QKPInstance V) :
    (Set.range (parametricMinCutSmallest inst)).ncard ≤ Fintype.card V + 1 := by
  let _ := qkpAdjFintype inst
  let hggt := isGGTParametricCapacity_qkpParamCap inst
  have hle := hggt.ncard_range_smallest_le stTerminalNe_aux
  have himg : Set.range (parametricMinCutSmallest inst) =
      Finset.toLeft '' (Set.range fun mu : ℝ ↦
        TauCeti.TerminalCut.smallest (hggt.isSubmodular_arrowSum mu)
          qkpStTerminalDisjoint_aux) := by
    ext S
    simp only [Set.mem_range, Set.mem_image]
    constructor
    · rintro ⟨lam, rfl⟩
      exact ⟨TauCeti.TerminalCut.smallest (hggt.isSubmodular_arrowSum (-lam))
        qkpStTerminalDisjoint_aux, ⟨-lam, rfl⟩, rfl⟩
    · rintro ⟨_, ⟨mu, rfl⟩, rfl⟩
      refine ⟨-mu, ?_⟩
      simp [parametricMinCutSmallest_def]
  calc (Set.range (parametricMinCutSmallest inst)).ncard
      = (Finset.toLeft '' (Set.range fun mu : ℝ ↦
          TauCeti.TerminalCut.smallest (hggt.isSubmodular_arrowSum mu)
            qkpStTerminalDisjoint_aux)).ncard := by rw [himg]
    _ ≤ (Set.range fun mu : ℝ ↦
          TauCeti.TerminalCut.smallest (hggt.isSubmodular_arrowSum mu)
            qkpStTerminalDisjoint_aux).ncard := Set.ncard_image_le (Set.toFinite _)
    _ ≤ Fintype.card (V ⊕ Bool) - 1 := hle
    _ = Fintype.card V + 1 := by simp [Fintype.card_sum]

/-- Excluding `∅`, at most `Fintype.card V` distinct subsets occur along
`lam ↦ parametricMinCutSmallest inst lam`. -/
theorem ncard_range_parametricMinCutSmallest_sdiff_empty_le [Fintype V] [DecidableEq V]
    (inst : QKPInstance V) :
    (Set.range (parametricMinCutSmallest inst) \ {∅}).ncard ≤ Fintype.card V :=
  ncard_sdiff_empty_le_card_of_isChain (isChain_range_parametricMinCutSmallest inst)

/-- At most `n + 1` distinct largest canonical cuts occur along `lam ↦
parametricMinCutLargest inst lam`, and at most `n` nonempty ones. -/
theorem ncard_range_parametricMinCutLargest_le [Fintype V] [DecidableEq V]
    (inst : QKPInstance V) :
    (Set.range (parametricMinCutLargest inst)).ncard ≤ Fintype.card V + 1 ∧
      (Set.range (parametricMinCutLargest inst) \ {∅}).ncard ≤ Fintype.card V :=
  ⟨ncard_le_card_add_one_of_isChain (isChain_range_parametricMinCutLargest inst),
    ncard_sdiff_empty_le_card_of_isChain (isChain_range_parametricMinCutLargest inst)⟩

end NestednessAndCardinality

/-! ### Nonnegative-multiplier breakpoint chain, consecutive segments, and bracketing -/

section PiecewiseEnvelope

variable {V : Type*}

/-- Finite collection of canonical parametric minimum-cut solutions attained at nonnegative
Lagrange multipliers `lam ≥ 0`. -/
noncomputable def nonnegCutFinset [Fintype V] [DecidableEq V] (inst : QKPInstance V) :
    Finset (Finset V) := by
  classical
  exact Finset.univ.filter fun S : Finset V ↦
    ∃ lam : ℝ, 0 ≤ lam ∧ parametricMinCutSmallest inst lam = S

@[simp, grind =]
theorem mem_nonnegCutFinset_iff [Fintype V] [DecidableEq V] {inst : QKPInstance V}
    {S : Finset V} :
    S ∈ nonnegCutFinset inst ↔ ∃ lam : ℝ, 0 ≤ lam ∧ parametricMinCutSmallest inst lam = S := by
  classical simp [nonnegCutFinset]

/-- The canonical nonnegative breakpoint family `nonnegCutFinset inst` is always nonempty
(containing `parametricMinCutSmallest inst 0`). -/
theorem nonnegCutFinset_nonempty [Fintype V] [DecidableEq V] (inst : QKPInstance V) :
    (nonnegCutFinset inst).Nonempty :=
  ⟨parametricMinCutSmallest inst 0, mem_nonnegCutFinset_iff.mpr ⟨0, le_rfl, rfl⟩⟩

/-- When all node costs are strictly positive, `∅` belongs to `nonnegCutFinset inst`. -/
theorem empty_mem_nonnegCutFinset [Fintype V] [DecidableEq V] (inst : QKPInstance V)
    (hcost_pos : ∀ i, 0 < inst.cost i) :
    ∅ ∈ nonnegCutFinset inst := by
  rcases isEmpty_or_nonempty V with hempty | hne
  · refine mem_nonnegCutFinset_iff.mpr ⟨0, le_rfl, ?_⟩
    exact Subsingleton.elim _ _
  · refine mem_nonnegCutFinset_iff.mpr ⟨max 0 (lambdaUpperBound inst) + 1, by positivity, ?_⟩
    exact ((isRelaxedQKPOpt_iff_empty_of_lambdaUpperBound_lt inst hcost_pos
      (lt_of_le_of_lt (le_max_right _ _) (lt_add_one _))
      (parametricMinCutSmallest inst _))).mp
      (isRelaxedQKPOpt_parametricMinCutSmallest inst _)

/-- The nonnegative canonical cut collection forms a `⊆`-chain of cardinality at most `n + 1`
(at most `n` nonempty breakpoint sets). -/
theorem nonnegCutFinset_isChain_and_card_le [Fintype V] [DecidableEq V] (inst : QKPInstance V) :
    IsChain (· ⊆ ·) (↑(nonnegCutFinset inst) : Set (Finset V)) ∧
      (nonnegCutFinset inst).card ≤ Fintype.card V + 1 ∧
      ((nonnegCutFinset inst).erase ∅).card ≤ Fintype.card V := by
  have hchain : IsChain (· ⊆ ·) (↑(nonnegCutFinset inst) : Set (Finset V)) := by
    intro S hS T hT _
    obtain ⟨lam₁, -, rfl⟩ := mem_nonnegCutFinset_iff.mp (Finset.mem_coe.mp hS)
    obtain ⟨lam₂, -, rfl⟩ := mem_nonnegCutFinset_iff.mp (Finset.mem_coe.mp hT)
    rcases le_total lam₁ lam₂ with hle | hle
    · exact Or.inr (parametricMinCutSmallest_subset_of_le inst hle)
    · exact Or.inl (parametricMinCutSmallest_subset_of_le inst hle)
  have hc1 := ncard_le_card_add_one_of_isChain hchain
  have hc2 := ncard_sdiff_empty_le_card_of_isChain hchain
  rw [Set.ncard_coe_finset] at hc1
  rw [show (↑(nonnegCutFinset inst) : Set (Finset V)) \ {∅} = ↑((nonnegCutFinset inst).erase ∅) by
    ext x; simp, Set.ncard_coe_finset] at hc2
  exact ⟨hchain, hc1, hc2⟩

/-- Two nonnegative breakpoint cuts `S₁, S₂` are consecutive (`S₁` immediately preceding `S₂`
along the nested chain `nonnegCutFinset inst`). -/
def IsConsecutiveCut [Fintype V] [DecidableEq V] (inst : QKPInstance V) (S₁ S₂ : Finset V) :
    Prop :=
  S₁ ∈ nonnegCutFinset inst ∧ S₂ ∈ nonnegCutFinset inst ∧ S₁ ⊂ S₂ ∧
    ∀ S ∈ nonnegCutFinset inst, ¬(S₁ ⊂ S ∧ S ⊂ S₂)

lemma isConsecutiveCut_iff [Fintype V] [DecidableEq V] {inst : QKPInstance V}
    {S₁ S₂ : Finset V} :
    IsConsecutiveCut inst S₁ S₂ ↔
      S₁ ∈ nonnegCutFinset inst ∧ S₂ ∈ nonnegCutFinset inst ∧ S₁ ⊂ S₂ ∧
        ∀ S ∈ nonnegCutFinset inst, ¬(S₁ ⊂ S ∧ S ⊂ S₂) := Iff.rfl

private lemma isRelaxedQKPOpt_of_sInf (inst : QKPInstance V) (S : Finset V)
    {I : Set ℝ} (hne : I.Nonempty) (hbb : BddBelow I)
    (hopt : ∀ lam ∈ I, IsRelaxedQKPOpt inst lam S) :
    IsRelaxedQKPOpt inst (sInf I) S := by
  intro T
  rw [relaxedQKPObj_def, relaxedQKPObj_def]
  refine le_of_forall_pos_lt_add fun delta hdelta ↦ ?_
  have hpos_den : 0 < costSum inst T + costSum inst S + 1 := by
    have := costSum_nonneg inst T
    have := costSum_nonneg inst S
    linarith
  let eps : ℝ := delta / (costSum inst T + costSum inst S + 1)
  have heps : 0 < eps := div_pos hdelta hpos_den
  obtain ⟨lam, hlamI, hlam_lt⟩ := exists_lt_of_csInf_lt hne (lt_add_of_pos_right (sInf I) heps)
  have hle_lam : sInf I ≤ lam := csInf_le hbb hlamI
  have hT := hopt lam hlamI T
  rw [relaxedQKPObj_def, relaxedQKPObj_def] at hT
  have hdiff : costSum inst T - costSum inst S ≤ costSum inst T + costSum inst S + 1 := by
    have := costSum_nonneg inst S
    linarith
  have hprod : (lam - sInf I) * (costSum inst T - costSum inst S) < delta := by
    have h1 := mul_le_mul_of_nonneg_left hdiff (sub_nonneg.mpr hle_lam)
    have h2 : (lam - sInf I) * (costSum inst T + costSum inst S + 1) <
        eps * (costSum inst T + costSum inst S + 1) :=
      mul_lt_mul_of_pos_right (by linarith) hpos_den
    rw [div_mul_cancel₀ delta hpos_den.ne'] at h2
    exact h1.trans_lt h2
  have hsplit : (lam - sInf I) * (costSum inst T - costSum inst S) =
      lam * costSum inst T - sInf I * costSum inst T -
        (lam * costSum inst S - sInf I * costSum inst S) := by ring
  rw [hsplit] at hprod
  linarith

private lemma isRelaxedQKPOpt_of_sSup (inst : QKPInstance V) (S : Finset V)
    {I : Set ℝ} (hne : I.Nonempty) (hba : BddAbove I)
    (hopt : ∀ lam ∈ I, IsRelaxedQKPOpt inst lam S) :
    IsRelaxedQKPOpt inst (sSup I) S := by
  intro T
  rw [relaxedQKPObj_def, relaxedQKPObj_def]
  refine le_of_forall_pos_lt_add fun delta hdelta ↦ ?_
  have hpos_den : 0 < costSum inst T + costSum inst S + 1 := by
    have := costSum_nonneg inst T
    have := costSum_nonneg inst S
    linarith
  let eps : ℝ := delta / (costSum inst T + costSum inst S + 1)
  have heps : 0 < eps := div_pos hdelta hpos_den
  obtain ⟨lam, hlamI, hlt_lam⟩ := exists_lt_of_lt_csSup hne (sub_lt_self (sSup I) heps)
  have hlam_le : lam ≤ sSup I := le_csSup hba hlamI
  have hT := hopt lam hlamI T
  rw [relaxedQKPObj_def, relaxedQKPObj_def] at hT
  have hdiff : costSum inst S - costSum inst T ≤ costSum inst T + costSum inst S + 1 := by
    have := costSum_nonneg inst T
    linarith
  have hprod : (sSup I - lam) * (costSum inst S - costSum inst T) < delta := by
    have h1 := mul_le_mul_of_nonneg_left hdiff (sub_nonneg.mpr hlam_le)
    have h2 : (sSup I - lam) * (costSum inst T + costSum inst S + 1) <
        eps * (costSum inst T + costSum inst S + 1) :=
      mul_lt_mul_of_pos_right (by linarith) hpos_den
    rw [div_mul_cancel₀ delta hpos_den.ne'] at h2
    exact h1.trans_lt h2
  have hsplit : (sSup I - lam) * (costSum inst S - costSum inst T) =
      sSup I * costSum inst S - lam * costSum inst S -
        (sSup I * costSum inst T - lam * costSum inst T) := by ring
  rw [hsplit] at hprod
  linarith

private lemma costSum_lt_of_ssubset (inst : QKPInstance V)
    (hcost_pos : ∀ i, 0 < inst.cost i) {S₁ S₂ : Finset V} (hsub : S₁ ⊂ S₂) :
    costSum inst S₁ < costSum inst S₂ := by
  classical
  obtain ⟨i₀, hi₀S₂, hi₀S₁⟩ := Finset.exists_of_ssubset hsub
  have hsplit : costSum inst (S₂ \ S₁) + costSum inst S₁ = costSum inst S₂ := by
    simp only [costSum_def]
    exact Finset.sum_sdiff hsub.subset
  have hpos : 0 < costSum inst (S₂ \ S₁) := by
    rw [costSum_def]
    have hle : inst.cost i₀ ≤ ∑ i ∈ S₂ \ S₁, inst.cost i :=
      Finset.single_le_sum (fun j _ ↦ inst.cost_nonneg j) (Finset.mem_sdiff.mpr ⟨hi₀S₂, hi₀S₁⟩)
    exact lt_of_lt_of_le (hcost_pos i₀) hle
  linarith

/-- Consecutive breakpoint shared multiplier: for any pair of consecutive nonnegative canonical cuts
`S₁ ⊂ S₂` under positive node costs, there exists a strictly positive breakpoint slope `0 < lam` at
which both `S₁` and `S₂` optimize `λ`-QKP, and `lam` equals the discrete slope
`(qkpObj inst S₂ - qkpObj inst S₁) / (costSum inst S₂ - costSum inst S₁)`. -/
theorem exists_shared_lam_of_isConsecutiveCut [Fintype V] [DecidableEq V] (inst : QKPInstance V)
    (hcost_pos : ∀ i, 0 < inst.cost i) {S₁ S₂ : Finset V} (hcon : IsConsecutiveCut inst S₁ S₂) :
    ∃ lam : ℝ, 0 < lam ∧
      lam = (qkpObj inst S₂ - qkpObj inst S₁) / (costSum inst S₂ - costSum inst S₁) ∧
      IsRelaxedQKPOpt inst lam S₁ ∧ IsRelaxedQKPOpt inst lam S₂ := by
  rcases hcon with ⟨hS₁_mem, hS₂_mem, hsub, hno⟩
  let I₁ : Set ℝ := {lam : ℝ | 0 ≤ lam ∧ parametricMinCutSmallest inst lam = S₁}
  let I₂ : Set ℝ := {lam : ℝ | 0 ≤ lam ∧ parametricMinCutSmallest inst lam = S₂}
  have hne₁ : I₁.Nonempty := by
    obtain ⟨lam, hlam, heq⟩ := mem_nonnegCutFinset_iff.mp hS₁_mem
    exact ⟨lam, hlam, heq⟩
  have hne₂ : I₂.Nonempty := by
    obtain ⟨lam, hlam, heq⟩ := mem_nonnegCutFinset_iff.mp hS₂_mem
    exact ⟨lam, hlam, heq⟩
  have hlt_all : ∀ lam₂ ∈ I₂, ∀ lam₁ ∈ I₁, lam₂ < lam₁ := by
    intro lam₂ h₂ lam₁ h₁
    by_contra hnot
    have hle : lam₁ ≤ lam₂ := le_of_not_gt hnot
    have hsub21 := parametricMinCutSmallest_subset_of_le inst hle
    rw [h₁.2, h₂.2] at hsub21
    exact hsub.not_subset hsub21
  have hbb₁ : BddBelow I₁ := ⟨0, fun _ h ↦ h.1⟩
  have hba₂ : BddAbove I₂ := by
    obtain ⟨lam₁, h₁⟩ := hne₁
    exact ⟨lam₁, fun lam₂ h₂ ↦ (hlt_all lam₂ h₂ lam₁ h₁).le⟩
  have hsup_le_inf : sSup I₂ ≤ sInf I₁ :=
    csSup_le hne₂ fun lam₂ h₂ ↦ le_csInf hne₁ fun lam₁ h₁ ↦ (hlt_all lam₂ h₂ lam₁ h₁).le
  have hgap : sSup I₂ = sInf I₁ := by
    refine le_antisymm hsup_le_inf (le_of_not_gt fun hlt ↦ ?_)
    let mu : ℝ := (sSup I₂ + sInf I₁) / 2
    have hmu_gt : sSup I₂ < mu := by dsimp only [mu]; linarith
    have hmu_lt : mu < sInf I₁ := by dsimp only [mu]; linarith
    obtain ⟨lam₂₀, h₂₀⟩ := hne₂
    have hmu_nonneg : 0 ≤ mu := (h₂₀.1.trans (le_csSup hba₂ h₂₀)).trans hmu_gt.le
    let S₃ := parametricMinCutSmallest inst mu
    have hS₃_mem : S₃ ∈ nonnegCutFinset inst := mem_nonnegCutFinset_iff.mpr ⟨mu, hmu_nonneg, rfl⟩
    have hne₁' : S₃ ≠ S₁ := by
      intro heq
      have hmem₁ : mu ∈ I₁ := ⟨hmu_nonneg, heq⟩
      exact hmu_lt.not_ge (csInf_le hbb₁ hmem₁)
    have hne₂' : S₃ ≠ S₂ := by
      intro heq
      have hmem₂ : mu ∈ I₂ := ⟨hmu_nonneg, heq⟩
      exact hmu_gt.not_ge (le_csSup hba₂ hmem₂)
    obtain ⟨lam₁₀, h₁₀⟩ := hne₁
    have hsub13 : S₁ ⊆ S₃ := by
      rw [← h₁₀.2]
      exact parametricMinCutSmallest_subset_of_le inst (hmu_lt.trans_le (csInf_le hbb₁ h₁₀)).le
    have hsub32 : S₃ ⊆ S₂ := by
      rw [← h₂₀.2]
      exact parametricMinCutSmallest_subset_of_le inst ((le_csSup hba₂ h₂₀).trans_lt hmu_gt).le
    exact hno S₃ hS₃_mem ⟨Finset.ssubset_iff_subset_ne.mpr ⟨hsub13, hne₁'.symm⟩,
      Finset.ssubset_iff_subset_ne.mpr ⟨hsub32, hne₂'⟩⟩
  let lamstar : ℝ := sInf I₁
  have hopt₁ : IsRelaxedQKPOpt inst lamstar S₁ := isRelaxedQKPOpt_of_sInf inst S₁ hne₁ hbb₁
    fun lam hlam ↦ hlam.2 ▸ isRelaxedQKPOpt_parametricMinCutSmallest inst lam
  have hopt₂ : IsRelaxedQKPOpt inst lamstar S₂ := by
    rw [show lamstar = sSup I₂ from hgap.symm]
    exact isRelaxedQKPOpt_of_sSup inst S₂ hne₂ hba₂
      fun lam hlam ↦ hlam.2 ▸ isRelaxedQKPOpt_parametricMinCutSmallest inst lam
  have hlamstar_nonneg : 0 ≤ lamstar := le_csInf hne₁ fun _ h ↦ h.1
  have hlamstar_pos : 0 < lamstar := by
    refine lt_of_le_of_ne hlamstar_nonneg ?_
    intro h0
    have hsup0 : sSup I₂ = 0 := hgap.trans h0.symm
    obtain ⟨lam₂₀, h₂₀⟩ := hne₂
    have hlam₂_le : lam₂₀ ≤ 0 := hsup0 ▸ le_csSup hba₂ h₂₀
    have hlam₂_eq : lam₂₀ = 0 := le_antisymm hlam₂_le h₂₀.1
    have hS₂_eq0 : parametricMinCutSmallest inst 0 = S₂ := hlam₂_eq ▸ h₂₀.2
    have hopt₁0 : IsRelaxedQKPOpt inst 0 S₁ := by rwa [← h0] at hopt₁
    have hsub21 := parametricMinCutSmallest_subset_of_isRelaxedQKPOpt inst hopt₁0
    rw [hS₂_eq0] at hsub21
    exact hsub.not_subset hsub21
  have hc_lt : costSum inst S₁ < costSum inst S₂ := costSum_lt_of_ssubset inst hcost_pos hsub
  have hs := slope_between_isRelaxedQKPOpt inst hopt₁ hopt₂ hc_lt
  exact ⟨lamstar, hlamstar_pos, le_antisymm hs.1 hs.2, hopt₁, hopt₂⟩

/-- Decreasing breakpoint slopes: along consecutive canonical breakpoints `S₁ ⊂ S₂ ⊂ S₃` under
positive node costs `∀ i, 0 < inst.cost i`, the concave envelope segment slopes decrease
strictly. -/
theorem segment_slope_anti_of_isConsecutiveCut [Fintype V] [DecidableEq V] (inst : QKPInstance V)
    (hcost_pos : ∀ i, 0 < inst.cost i) {S₁ S₂ S₃ : Finset V}
    (hcon₁₂ : IsConsecutiveCut inst S₁ S₂) (hcon₂₃ : IsConsecutiveCut inst S₂ S₃) :
    (qkpObj inst S₃ - qkpObj inst S₂) / (costSum inst S₃ - costSum inst S₂) <
      (qkpObj inst S₂ - qkpObj inst S₁) / (costSum inst S₂ - costSum inst S₁) := by
  obtain ⟨lam₁₂, -, heq₁₂, h12_1, -⟩ := exists_shared_lam_of_isConsecutiveCut inst hcost_pos hcon₁₂
  obtain ⟨lam₂₃, -, heq₂₃, -, h23_3⟩ := exists_shared_lam_of_isConsecutiveCut inst hcost_pos hcon₂₃
  obtain ⟨lam₂, -, hS₂⟩ := mem_nonnegCutFinset_iff.mp hcon₁₂.2.1
  have hopt₂ : IsRelaxedQKPOpt inst lam₂ S₂ :=
    hS₂ ▸ isRelaxedQKPOpt_parametricMinCutSmallest inst lam₂
  have hlt_left : lam₂ < lam₁₂ := by
    by_contra hnot
    rcases eq_or_lt_of_le (le_of_not_gt hnot) with rfl | hlt
    · have hsub := parametricMinCutSmallest_subset_of_isRelaxedQKPOpt inst h12_1
      rw [hS₂] at hsub
      exact hcon₁₂.2.2.1.not_subset hsub
    · have hsub := isRelaxedQKPOpt_subset_of_lt inst hcost_pos hlt hopt₂ h12_1
      exact hcon₁₂.2.2.1.not_subset hsub
  have hle_right : lam₂₃ ≤ lam₂ := by
    by_contra hnot
    have hsub := isRelaxedQKPOpt_subset_of_lt inst hcost_pos (lt_of_not_ge hnot) h23_3 hopt₂
    exact hcon₂₃.2.2.1.not_subset hsub
  rw [← heq₁₂, ← heq₂₃]
  exact hle_right.trans_lt hlt_left

/-- First positive canonical breakpoint is a weighted densest subgraph: under positive node costs
`∀ i, 0 < inst.cost i`, if `S₁` immediately succeeds `∅` along the nonnegative breakpoint chain
(`IsConsecutiveCut inst ∅ S₁`), then `S₁` maximizes the benefit-to-cost ratio
`qkpObj T / costSum T` (`= firstBreakpointSlope inst`) and is QKP-optimal at its budget
`costSum inst S₁`. -/
theorem first_positive_breakpoint_densest [Fintype V] [DecidableEq V] (inst : QKPInstance V)
    (hcost_pos : ∀ i, 0 < inst.cost i) {S₁ : Finset V} (hcon : IsConsecutiveCut inst ∅ S₁) :
    0 < costSum inst S₁ ∧
      qkpObj inst S₁ / costSum inst S₁ = firstBreakpointSlope inst ∧
      IsQKPOptimal inst (costSum inst S₁) S₁ ∧
      (∀ T : Finset V, 0 < costSum inst T →
        qkpObj inst T / costSum inst T ≤ qkpObj inst S₁ / costSum inst S₁) := by
  obtain ⟨lam, hlam_pos, heq, hopt0, hopt1⟩ :=
    exists_shared_lam_of_isConsecutiveCut inst hcost_pos hcon
  have hzero : ∀ S : Finset V, costSum inst S = 0 → qkpObj inst S ≤ 0 := fun _ hS ↦
    qkpObj_nonpos_of_costSum_eq_zero_of_cost_pos inst hcost_pos hS
  have hslope_le : firstBreakpointSlope inst ≤ lam :=
    (isRelaxedQKPOpt_empty_iff inst hzero hlam_pos.le).mp hopt0
  have hc1_pos : 0 < costSum inst S₁ := costSum_lt_of_ssubset inst hcost_pos hcon.2.2.1 |>.trans_le'
    (by rw [costSum_empty])
  have hdiv_eq : qkpObj inst S₁ / costSum inst S₁ = lam := by
    simpa [qkpObj_empty, costSum_empty, sub_zero] using heq.symm
  have hslope_ge : lam ≤ firstBreakpointSlope inst := by
    rw [← hdiv_eq]
    exact firstBreakpointSlope_ge_div inst hc1_pos
  have hlam_eq : lam = firstBreakpointSlope inst := le_antisymm hslope_ge hslope_le
  refine ⟨hc1_pos, hdiv_eq.trans hlam_eq, hopt1.isQKPOptimal inst hlam_pos.le, fun T hT ↦ ?_⟩
  rw [hdiv_eq.trans hlam_eq]
  exact firstBreakpointSlope_ge_div inst hT

/-- Piecewise-linear concave envelope formula between consecutive breakpoints: on
`[costSum inst S₁, costSum inst S₂]` for any consecutive cuts `S₁ ⊂ S₂` under positive node costs,
`concaveEnvelope inst B` equals linear interpolation between `(costSum inst S₁, qkpObj inst S₁)`
and `(costSum inst S₂, qkpObj inst S₂)`. -/
theorem concaveEnvelope_eq_segment_of_isConsecutiveCut [Fintype V] [DecidableEq V]
    (inst : QKPInstance V) (hcost_pos : ∀ i, 0 < inst.cost i) {S₁ S₂ : Finset V}
    (hcon : IsConsecutiveCut inst S₁ S₂) {B : ℝ} (hlo : costSum inst S₁ ≤ B)
    (hhi : B ≤ costSum inst S₂) :
    concaveEnvelope inst B =
      qkpObj inst S₁ +
        ((qkpObj inst S₂ - qkpObj inst S₁) / (costSum inst S₂ - costSum inst S₁)) *
          (B - costSum inst S₁) := by
  obtain ⟨lam, hlam_pos, rfl, h₁, h₂⟩ :=
    exists_shared_lam_of_isConsecutiveCut inst hcost_pos hcon
  exact (concaveEnvelope_eq_on_segment inst hlam_pos.le h₁ h₂ hlo hhi).1

/-- Complete budget partition for nonnegative budgets: under positive node costs
`∀ i, 0 < inst.cost i`, every budget `B ≥ 0` either:
1. meets or exceeds the unconstrained canonical solution budget
   `costSum inst (parametricMinCutSmallest inst 0) ≤ B` (so `parametricMinCutSmallest inst 0` is
   QKP-optimal and `qkpOptVal inst B = concaveEnvelope inst B`);
2. matches a breakpoint budget `B = costSum inst S` for some `S ∈ nonnegCutFinset inst` (so `S`
   is QKP-optimal and `qkpOptVal inst B = concaveEnvelope inst B`); or
3. lies strictly between two consecutive breakpoint cuts `S₁ ⊂ S₂` with
   `costSum inst S₁ < B < costSum inst S₂`. -/
theorem exists_nonnegCutFinset_bracket_or_full [Fintype V] [DecidableEq V]
    (inst : QKPInstance V) (hcost_pos : ∀ i, 0 < inst.cost i) {B : ℝ} (hB : 0 ≤ B) :
    (costSum inst (parametricMinCutSmallest inst 0) ≤ B ∧
        IsQKPOptimal inst B (parametricMinCutSmallest inst 0) ∧
        qkpOptVal inst B = concaveEnvelope inst B) ∨
      (∃ S ∈ nonnegCutFinset inst, costSum inst S = B ∧
        IsQKPOptimal inst B S ∧ qkpOptVal inst B = concaveEnvelope inst B) ∨
      (∃ S₁ S₂ : Finset V, IsConsecutiveCut inst S₁ S₂ ∧
        costSum inst S₁ < B ∧ B < costSum inst S₂) := by
  by_cases hfull : costSum inst (parametricMinCutSmallest inst 0) ≤ B
  · refine Or.inl ⟨hfull, ?_, ?_⟩
    · refine ⟨hfull, fun T _ ↦ ?_⟩
      have h0 := (isRelaxedQKPOpt_parametricMinCutSmallest inst 0) T
      simpa [relaxedQKPObj_def] using h0
    · refine le_antisymm (qkpOptVal_le_concaveEnvelope inst hB) ?_
      have hle_L := concaveEnvelope_le_lagrangianRelaxation inst hB le_rfl
      rw [lagrangianRelaxation_eq_relaxedQKPVal_add, zero_mul, add_zero,
        ← (isRelaxedQKPOpt_parametricMinCutSmallest inst 0).relaxedQKPObj_eq_relaxedQKPVal,
        relaxedQKPObj_def, zero_mul, sub_zero] at hle_L
      exact hle_L.trans (qkpObj_le_qkpOptVal inst hfull)
  · right
    by_cases hexact : ∃ S ∈ nonnegCutFinset inst, costSum inst S = B
    · obtain ⟨S, hS_mem, hcost_eq⟩ := hexact
      obtain ⟨lam, hlam, rfl⟩ := mem_nonnegCutFinset_iff.mp hS_mem
      refine Or.inl ⟨parametricMinCutSmallest inst lam, hS_mem, hcost_eq, ?_, ?_⟩
      · simpa [hcost_eq] using isQKPOptimal_parametricMinCutSmallest inst hlam
      · simpa [hcost_eq] using qkpOptVal_eq_concaveEnvelope_parametricMinCutSmallest inst hlam
    · right
      let below := (nonnegCutFinset inst).filter fun S ↦ costSum inst S < B
      let above := (nonnegCutFinset inst).filter fun S ↦ B < costSum inst S
      have hB_pos : 0 < B := by
        refine lt_of_le_of_ne hB fun hB0 ↦ hexact ?_
        exact ⟨∅, empty_mem_nonnegCutFinset inst hcost_pos, by rw [costSum_empty, hB0]⟩
      have hbelow_ne : below.Nonempty :=
        ⟨∅, Finset.mem_filter.mpr ⟨empty_mem_nonnegCutFinset inst hcost_pos, by
          rwa [costSum_empty]⟩⟩
      have habove_ne : above.Nonempty :=
        ⟨parametricMinCutSmallest inst 0, Finset.mem_filter.mpr
          ⟨mem_nonnegCutFinset_iff.mpr ⟨0, le_rfl, rfl⟩, lt_of_not_ge hfull⟩⟩
      obtain ⟨S₁, hS₁_mem, hS₁_max⟩ := Finset.exists_max_image below Finset.card hbelow_ne
      obtain ⟨S₂, hS₂_mem, hS₂_min⟩ := Finset.exists_min_image above Finset.card habove_ne
      have hS₁_cut := (Finset.mem_filter.mp hS₁_mem).1
      have hS₁_lt := (Finset.mem_filter.mp hS₁_mem).2
      have hS₂_cut := (Finset.mem_filter.mp hS₂_mem).1
      have hS₂_gt := (Finset.mem_filter.mp hS₂_mem).2
      have hchain := (nonnegCutFinset_isChain_and_card_le inst).1
      have hne12 : S₁ ≠ S₂ := fun heq ↦ by rw [heq] at hS₁_lt; linarith
      have hsub12 : S₁ ⊆ S₂ := by
        rcases hchain hS₁_cut hS₂_cut hne12 with h12 | h21
        · exact h12
        · exfalso
          have hc21 : costSum inst S₂ ≤ costSum inst S₁ := by
            simp only [costSum_def]
            exact Finset.sum_le_sum_of_subset_of_nonneg h21 fun j _ _ ↦ inst.cost_nonneg j
          linarith
      have hssub12 : S₁ ⊂ S₂ := Finset.ssubset_iff_subset_ne.mpr ⟨hsub12, hne12⟩
      refine ⟨S₁, S₂, ⟨hS₁_cut, hS₂_cut, hssub12, fun S hS ⟨h1S, hS2⟩ ↦ ?_⟩, hS₁_lt, hS₂_gt⟩
      have hneB : costSum inst S ≠ B := fun hEq ↦ hexact ⟨S, hS, hEq⟩
      rcases lt_or_gt_of_ne hneB with hltB | hgtB
      · have hcard := hS₁_max S (Finset.mem_filter.mpr ⟨hS, hltB⟩)
        exact (Finset.card_lt_card h1S).not_ge hcard
      · have hcard := hS₂_min S (Finset.mem_filter.mpr ⟨hS, hgtB⟩)
        exact (Finset.card_lt_card hS2).not_ge hcard

end PiecewiseEnvelope

end Papers.arxiv_2408_12183
