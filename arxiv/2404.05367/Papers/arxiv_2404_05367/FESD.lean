module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Anton Pozharskiy, Armin Nurkanović, Moritz
   Diehl, "Finite Elements with Switch Detection for Numerical Optimal Control of Projected
   Dynamical Systems", arXiv:2404.05367, https://arxiv.org/abs/2404.05367. Original paper
   copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2404_05367.Defs
public import PaperLib.NumericalAnalysis.TimeIntegration.RungeKutta
public import Mathlib.Analysis.InnerProductSpace.PiL2

/-!
# Finite Elements with Switch Detection (FESD) for Projected Dynamical Systems

This module formalizes the Finite Elements with Switch Detection (FESD) discretization of Dynamic
Complementarity Systems (DCS), cross-complementarity and interior mode-disjointness equivalence,
discrete switch identification at finite-element boundaries (including both the repaired global
cross-complementarity formulation and sharp Runge–Kutta-feasible counterexamples to the literal
index range at the first boundary), step-equilibration via Boolean complementarity relations and
LP KKT conditions for `max`, and the direct optimal control formulation with FESD.

All results are proved under standard Lean axioms.

## Main declarations

- `Papers.arxiv_2404_05367.lastStage`, `IsChainedRK`, `DiscreteRKFeasible`: Runge–Kutta stage
  discretization of the DCS with element chaining.
- `Papers.arxiv_2404_05367.CrossComplementarityFromTwo`, `CrossComplementarityFull`,
  `NoInteriorSwitchDisjoint`, `crossComplementarityFull_iff_stageComp_and_disjoint`:
  cross-complementarity constraints and their equivalence with stage complementarity plus absence
  of interior switches.
- `Papers.arxiv_2404_05367.elemStronglyActive`, `elemInactive`,
  `switch_identification_full`, `switch_identification_literal_ge_three`,
  `counterexample_prop3_n_eq_two_8a`, `counterexample_prop3_n_eq_two_8b`:
  discrete boundary switch identification and RK-feasible counterexamples for the literal index
  range at the boundary between the first two finite elements.
- `Papers.arxiv_2404_05367.BoolOrRel`, `BoolAndRel`, `MaxLPKKT`,
  `boolOrRel_pos_iff`, `boolOrRel_eq_zero_iff`, `boolAndRel_iff_eq_min`,
  `boolAndRel_pos_iff`, `boolAndRel_eq_zero_iff`, `max_isLeast_lp`, `maxLPKKT_iff_eq_max`:
  algebraic Boolean relations and LP KKT characterization of `max`.
- `Papers.arxiv_2404_05367.sigmaCBackward`, `sigmaCForward`, `sigmaLamBackward`,
  `sigmaLamForward`, `StepEquilibrationAt`, `StepEquilibrationSystem`,
  `table1_entering`, `table1_leaving`, `table1_no_switch_boundary`, `table1_no_switch_interior`,
  `crossComplementarity_of_no_switch`:
  step-equilibration sums, indicator case table, and redundancy of cross-complementarity without
  switches.
- `Papers.arxiv_2404_05367.DiscreteFESDStageFeasible`, `DiscreteFESDOCPFeasible`:
  single-interval FESD feasibility and multi-interval direct optimal control feasibility.

## Source correspondence

Corresponds to Section III (`eq:discrete-dcs`, `eq:set-disjointness`, `eq:cross-complementarity`,
Proposition 3 / `prop:switch-identification`, `eq:weak-at-boundary`, Table I / `tab:nupds`,
`eq:sigmas`, and Section III-D / `sec:discrete-ocp`) of `cdc2024_fesd_pds.tex`
(`arXiv:2404.05367`).

## Formalization Notes

In `eq:cross-complementarity` (`cdc2024_fesd_pds.tex:390-398`), all three constraints (7a–c) are
indexed over `n = 2, ..., N_fe`. Omitting intra-element cross-complementarity (7a) on the first
finite element (`n = 1`) causes Proposition 3 (`eq:weak-at-boundary:1` and `eq:weak-at-boundary:2`)
to fail at `n = 2`, as shown by the 2-stage Lobatto-IIIA RK-feasible counterexamples
`counterexample_prop3_n_eq_two_8a` and `counterexample_prop3_n_eq_two_8b` (which even satisfy step
equilibration). Under the literal index range, Proposition 3 holds for `n ≥ 3`
(`switch_identification_literal_ge_three`); extending (7a) to `n = 1` (`CrossComplementarityFull`)
repairs Proposition 3 for all `n ∈ {2, ..., N_fe}` (`switch_identification_full`).
-/

public section

namespace Papers.arxiv_2404_05367

open Set
open scoped InnerProductSpace

/-! ### Runge–Kutta discretization of DCS -/

section DiscreteRKBase

variable {H : Type*} {nfe ns : ℕ}

/-- The final stage index `ns - 1` of an `ns`-stage Runge–Kutta method with `0 < ns`. -/
def lastStage (hns : 0 < ns) : Fin ns :=
  ⟨ns - 1, Nat.sub_lt hns Nat.one_pos⟩

/-- Definitional unfolding of `lastStage`. -/
theorem lastStage_def (hns : 0 < ns) :
    lastStage hns = ⟨ns - 1, Nat.sub_lt hns Nat.one_pos⟩ := by rfl

@[simp] theorem lastStage_val (hns : 0 < ns) :
    (lastStage hns).val = ns - 1 := by rfl

/-- Continuity between consecutive finite elements when the final Runge–Kutta node is `1`:
the initial state of element `n` equals the final stage state of element `n - 1`. -/
def IsChainedRK (hns : 0 < ns) (x0 : Fin nfe → H) (x : Fin nfe → Fin ns → H) : Prop :=
  ∀ (n : Fin nfe) (hn : 1 ≤ n.val), x0 n = x ⟨n.val - 1, by omega⟩ (lastStage hns)

/-- Definitional unfolding of `IsChainedRK`. -/
theorem isChainedRK_def (hns : 0 < ns) (x0 : Fin nfe → H) (x : Fin nfe → Fin ns → H) :
    IsChainedRK hns x0 x =
      (∀ (n : Fin nfe) (hn : 1 ≤ n.val), x0 n = x ⟨n.val - 1, by omega⟩ (lastStage hns)) := by
  rfl

end DiscreteRKBase

section DiscreteRK

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
variable {U : Type*} {nc nfe ns : ℕ}

/-- Feasibility of a multi-element Runge–Kutta discretization of a Dynamic Complementarity System:
each stage satisfies the Runge–Kutta collocation equation and stagewise algebraic complementarity,
and consecutive finite elements are chained at the final stage. -/
def DiscreteRKFeasible (hns : 0 < ns) (T : ButcherTableau ns) (c : Fin nc → H → ℝ)
    (f : H → U → H) (u : U) (h : Fin nfe → ℝ) (x0 : Fin nfe → H) (x : Fin nfe → Fin ns → H)
    (lam : Fin nfe → Fin ns → Fin nc → ℝ) : Prop :=
  (∀ (n : Fin nfe) (i : Fin ns),
    x n i =
      x0 n + h n • ∑ j : Fin ns, T.matrix i j • (f (x n j) u + gradSum c (x n j) (lam n j))) ∧
    (∀ (n : Fin nfe) (i : Fin ns) (k : Fin nc), complementarity (c k (x n i)) (lam n i k)) ∧
    IsChainedRK hns x0 x

/-- Definitional unfolding of `DiscreteRKFeasible`. -/
theorem discreteRKFeasible_def (hns : 0 < ns) (T : ButcherTableau ns) (c : Fin nc → H → ℝ)
    (f : H → U → H) (u : U) (h : Fin nfe → ℝ) (x0 : Fin nfe → H) (x : Fin nfe → Fin ns → H)
    (lam : Fin nfe → Fin ns → Fin nc → ℝ) :
    DiscreteRKFeasible hns T c f u h x0 x lam =
      ((∀ (n : Fin nfe) (i : Fin ns),
        x n i =
          x0 n + h n • ∑ j : Fin ns, T.matrix i j • (f (x n j) u + gradSum c (x n j) (lam n j))) ∧
        (∀ (n : Fin nfe) (i : Fin ns) (k : Fin nc), complementarity (c k (x n i)) (lam n i k)) ∧
        IsChainedRK hns x0 x) := by rfl

end DiscreteRK

/-! ### Cross-complementarity and interior mode-disjointness -/

section CrossComplementarity

variable {H : Type*} {nc nfe ns : ℕ}

/-- Cross-complementarity constraints indexed over finite elements starting from the second element
(`1 ≤ n.val`), enforcing intra-element cross-complementarity on elements `n ≥ 1` and boundary
cross-complementarity between the final stage of element `n - 1` and all stages of element `n`. -/
def CrossComplementarityFromTwo (hns : 0 < ns) (c : Fin nc → H → ℝ)
    (x : Fin nfe → Fin ns → H) (lam : Fin nfe → Fin ns → Fin nc → ℝ) : Prop :=
  ∀ (n : Fin nfe) (hn : 1 ≤ n.val) (i j : Fin ns) (k : Fin nc),
    complementarity (c k (x n i)) (lam n j k) ∧
      complementarity (c k (x ⟨n.val - 1, by omega⟩ (lastStage hns))) (lam n j k) ∧
      complementarity (c k (x n i)) (lam ⟨n.val - 1, by omega⟩ (lastStage hns) k)

/-- Definitional unfolding of `CrossComplementarityFromTwo`. -/
theorem crossComplementarityFromTwo_def (hns : 0 < ns) (c : Fin nc → H → ℝ)
    (x : Fin nfe → Fin ns → H) (lam : Fin nfe → Fin ns → Fin nc → ℝ) :
    CrossComplementarityFromTwo hns c x lam =
      (∀ (n : Fin nfe) (hn : 1 ≤ n.val) (i j : Fin ns) (k : Fin nc),
        complementarity (c k (x n i)) (lam n j k) ∧
          complementarity (c k (x ⟨n.val - 1, by omega⟩ (lastStage hns))) (lam n j k) ∧
          complementarity (c k (x n i)) (lam ⟨n.val - 1, by omega⟩ (lastStage hns) k)) := by rfl

/-- Full cross-complementarity constraints: intra-element cross-complementarity holds on every
finite element (including the first), and boundary cross-complementarity holds between the final
stage of element `n - 1` and all stages of element `n` whenever `1 ≤ n.val`. -/
def CrossComplementarityFull (hns : 0 < ns) (c : Fin nc → H → ℝ)
    (x : Fin nfe → Fin ns → H) (lam : Fin nfe → Fin ns → Fin nc → ℝ) : Prop :=
  (∀ (n : Fin nfe) (i j : Fin ns) (k : Fin nc),
    complementarity (c k (x n i)) (lam n j k)) ∧
    (∀ (n : Fin nfe) (hn : 1 ≤ n.val) (i j : Fin ns) (k : Fin nc),
      complementarity (c k (x ⟨n.val - 1, by omega⟩ (lastStage hns))) (lam n j k) ∧
        complementarity (c k (x n i)) (lam ⟨n.val - 1, by omega⟩ (lastStage hns) k))

/-- Definitional unfolding of `CrossComplementarityFull`. -/
theorem crossComplementarityFull_def (hns : 0 < ns) (c : Fin nc → H → ℝ)
    (x : Fin nfe → Fin ns → H) (lam : Fin nfe → Fin ns → Fin nc → ℝ) :
    CrossComplementarityFull hns c x lam =
      ((∀ (n : Fin nfe) (i j : Fin ns) (k : Fin nc),
        complementarity (c k (x n i)) (lam n j k)) ∧
        (∀ (n : Fin nfe) (hn : 1 ≤ n.val) (i j : Fin ns) (k : Fin nc),
          complementarity (c k (x ⟨n.val - 1, by omega⟩ (lastStage hns))) (lam n j k) ∧
            complementarity (c k (x n i)) (lam ⟨n.val - 1, by omega⟩ (lastStage hns) k))) := by rfl

/-- Full cross-complementarity implies cross-complementarity from the second element onward. -/
theorem CrossComplementarityFull.toFromTwo {hns : 0 < ns} {c : Fin nc → H → ℝ}
    {x : Fin nfe → Fin ns → H} {lam : Fin nfe → Fin ns → Fin nc → ℝ}
    (h : CrossComplementarityFull hns c x lam) :
    CrossComplementarityFromTwo hns c x lam := by
  rw [crossComplementarityFull_def] at h
  rw [crossComplementarityFromTwo_def]
  intro n hn i j k
  exact ⟨h.1 n i j k, (h.2 n hn i j k).1, (h.2 n hn i j k).2⟩

/-- Absence of interior switches across finite elements: no constraint is simultaneously strongly
active at one stage and inactive at another stage of the same finite element or across the left
boundary stage `x_{n-1, ns}` and element `n`. -/
def NoInteriorSwitchDisjoint (hns : 0 < ns) (c : Fin nc → H → ℝ)
    (x : Fin nfe → Fin ns → H) (lam : Fin nfe → Fin ns → Fin nc → ℝ) : Prop :=
  (∀ (n : Fin nfe) (i j : Fin ns),
    Disjoint (stronglyActiveSet c (x n i) (lam n i)) (inactiveSet c (x n j) (lam n j))) ∧
    (∀ (n : Fin nfe) (hn : 1 ≤ n.val) (i j : Fin ns),
      Disjoint
        (stronglyActiveSet c (x ⟨n.val - 1, by omega⟩ (lastStage hns))
          (lam ⟨n.val - 1, by omega⟩ (lastStage hns)))
        (inactiveSet c (x n j) (lam n j)) ∧
      Disjoint (stronglyActiveSet c (x n i) (lam n i))
        (inactiveSet c (x ⟨n.val - 1, by omega⟩ (lastStage hns))
          (lam ⟨n.val - 1, by omega⟩ (lastStage hns))))

/-- Definitional unfolding of `NoInteriorSwitchDisjoint`. -/
theorem noInteriorSwitchDisjoint_def (hns : 0 < ns) (c : Fin nc → H → ℝ)
    (x : Fin nfe → Fin ns → H) (lam : Fin nfe → Fin ns → Fin nc → ℝ) :
    NoInteriorSwitchDisjoint hns c x lam =
      ((∀ (n : Fin nfe) (i j : Fin ns),
        Disjoint (stronglyActiveSet c (x n i) (lam n i)) (inactiveSet c (x n j) (lam n j))) ∧
        (∀ (n : Fin nfe) (hn : 1 ≤ n.val) (i j : Fin ns),
          Disjoint
            (stronglyActiveSet c (x ⟨n.val - 1, by omega⟩ (lastStage hns))
              (lam ⟨n.val - 1, by omega⟩ (lastStage hns)))
            (inactiveSet c (x n j) (lam n j)) ∧
          Disjoint (stronglyActiveSet c (x n i) (lam n i))
            (inactiveSet c (x ⟨n.val - 1, by omega⟩ (lastStage hns))
              (lam ⟨n.val - 1, by omega⟩ (lastStage hns))))) := by rfl

private lemma disjoint_of_cross_comp {c : Fin nc → H → ℝ} {x₁ x₂ : H}
    {lam₁ lam₂ : Fin nc → ℝ} (h : ∀ k, complementarity (c k x₂) (lam₁ k)) :
    Disjoint (stronglyActiveSet c x₁ lam₁) (inactiveSet c x₂ lam₂) := by
  rw [Set.disjoint_left]
  intro k hs hi
  rw [mem_stronglyActiveSet_iff] at hs
  rw [mem_inactiveSet_iff] at hi
  have hmul : c k x₂ * lam₁ k = 0 := (complementarity_iff.mp (h k)).2.2
  exact absurd hmul (mul_pos hi.1 hs.2).ne'

private lemma cross_comp_of_disjoint {c : Fin nc → H → ℝ} {x₁ x₂ : H}
    {lam₁ lam₂ : Fin nc → ℝ}
    (h₁ : ∀ k, complementarity (c k x₁) (lam₁ k))
    (h₂ : ∀ k, complementarity (c k x₂) (lam₂ k))
    (hdisj : Disjoint (stronglyActiveSet c x₂ lam₂) (inactiveSet c x₁ lam₁)) (k : Fin nc) :
    complementarity (c k x₁) (lam₂ k) := by
  obtain ⟨hc₁, _, hmul₁⟩ := complementarity_iff.mp (h₁ k)
  obtain ⟨_, hl₂, hmul₂⟩ := complementarity_iff.mp (h₂ k)
  rw [complementarity_iff]
  refine ⟨hc₁, hl₂, ?_⟩
  by_contra hne
  have hcpos : 0 < c k x₁ := lt_of_le_of_ne hc₁ (fun h0 ↦ hne (by simp [← h0]))
  have hlpos : 0 < lam₂ k := lt_of_le_of_ne hl₂ (fun h0 ↦ hne (by simp [← h0]))
  have hl₁0 : lam₁ k = 0 := (mul_eq_zero.mp hmul₁).resolve_left hcpos.ne'
  have hc₂0 : c k x₂ = 0 := (mul_eq_zero.mp hmul₂).resolve_right hlpos.ne'
  exact Set.disjoint_left.mp hdisj
    (mem_stronglyActiveSet_iff.mpr ⟨hc₂0, hlpos⟩)
    (mem_inactiveSet_iff.mpr ⟨hcpos, hl₁0⟩)

/-- Full cross-complementarity is equivalent to stagewise complementarity combined with absence of
interior switches across all finite elements and boundaries. -/
theorem crossComplementarityFull_iff_stageComp_and_disjoint {hns : 0 < ns}
    {c : Fin nc → H → ℝ} {x : Fin nfe → Fin ns → H} {lam : Fin nfe → Fin ns → Fin nc → ℝ} :
    CrossComplementarityFull hns c x lam ↔
      (∀ (n : Fin nfe) (i : Fin ns) (k : Fin nc), complementarity (c k (x n i)) (lam n i k)) ∧
        NoInteriorSwitchDisjoint hns c x lam := by
  rw [crossComplementarityFull_def, noInteriorSwitchDisjoint_def]
  constructor
  · rintro ⟨ha, hbc⟩
    refine ⟨fun n i k ↦ ha n i i k, fun n i j ↦ disjoint_of_cross_comp (fun k ↦ ha n j i k), ?_⟩
    intro n hn i j
    exact ⟨disjoint_of_cross_comp (fun k ↦ (hbc n hn j j k).2),
      disjoint_of_cross_comp (fun k ↦ (hbc n hn i i k).1)⟩
  · rintro ⟨hstage, hdisjInner, hdisjBdy⟩
    refine ⟨fun n i j k ↦ cross_comp_of_disjoint (hstage n i) (hstage n j) (hdisjInner n j i) k,
      ?_⟩
    intro n hn i j k
    refine ⟨cross_comp_of_disjoint (hstage ⟨n.val - 1, by omega⟩ (lastStage hns)) (hstage n j)
        (hdisjBdy n hn j j).2 k,
      cross_comp_of_disjoint (hstage n i) (hstage ⟨n.val - 1, by omega⟩ (lastStage hns))
        (hdisjBdy n hn i i).1 k⟩

/-! ### Switch identification at finite-element boundaries -/

/-- Elementwise union of strongly active constraint indices across all Runge–Kutta stages of
finite element `n`. -/
def elemStronglyActive (c : Fin nc → H → ℝ) (x : Fin nfe → Fin ns → H)
    (lam : Fin nfe → Fin ns → Fin nc → ℝ) (n : Fin nfe) : Set (Fin nc) :=
  ⋃ i : Fin ns, stronglyActiveSet c (x n i) (lam n i)

/-- Definitional unfolding of `elemStronglyActive`. -/
theorem elemStronglyActive_def (c : Fin nc → H → ℝ) (x : Fin nfe → Fin ns → H)
    (lam : Fin nfe → Fin ns → Fin nc → ℝ) (n : Fin nfe) :
    elemStronglyActive c x lam n = ⋃ i : Fin ns, stronglyActiveSet c (x n i) (lam n i) := by rfl

@[simp] theorem mem_elemStronglyActive_iff {c : Fin nc → H → ℝ} {x : Fin nfe → Fin ns → H}
    {lam : Fin nfe → Fin ns → Fin nc → ℝ} {n : Fin nfe} {k : Fin nc} :
    k ∈ elemStronglyActive c x lam n ↔ ∃ i : Fin ns, c k (x n i) = 0 ∧ 0 < lam n i k := by
  simp [elemStronglyActive_def]

/-- Elementwise union of inactive constraint indices across all Runge–Kutta stages of finite
element `n`. -/
def elemInactive (c : Fin nc → H → ℝ) (x : Fin nfe → Fin ns → H)
    (lam : Fin nfe → Fin ns → Fin nc → ℝ) (n : Fin nfe) : Set (Fin nc) :=
  ⋃ i : Fin ns, inactiveSet c (x n i) (lam n i)

/-- Definitional unfolding of `elemInactive`. -/
theorem elemInactive_def (c : Fin nc → H → ℝ) (x : Fin nfe → Fin ns → H)
    (lam : Fin nfe → Fin ns → Fin nc → ℝ) (n : Fin nfe) :
    elemInactive c x lam n = ⋃ i : Fin ns, inactiveSet c (x n i) (lam n i) := by rfl

@[simp] theorem mem_elemInactive_iff {c : Fin nc → H → ℝ} {x : Fin nfe → Fin ns → H}
    {lam : Fin nfe → Fin ns → Fin nc → ℝ} {n : Fin nfe} {k : Fin nc} :
    k ∈ elemInactive c x lam n ↔ ∃ i : Fin ns, 0 < c k (x n i) ∧ lam n i k = 0 := by
  simp [elemInactive_def]

private lemma switch_identification_at {hns : 0 < ns} {c : Fin nc → H → ℝ}
    {x : Fin nfe → Fin ns → H} {lam : Fin nfe → Fin ns → Fin nc → ℝ}
    {n : Fin nfe} (hn : 1 ≤ n.val)
    (hPrevIntra : ∀ (i j : Fin ns) (k : Fin nc),
      complementarity (c k (x ⟨n.val - 1, by omega⟩ i)) (lam ⟨n.val - 1, by omega⟩ j k))
    (hBdyC : ∀ (j : Fin ns) (k : Fin nc),
      complementarity (c k (x ⟨n.val - 1, by omega⟩ (lastStage hns))) (lam n j k))
    (hBdyLam : ∀ (i : Fin ns) (k : Fin nc),
      complementarity (c k (x n i)) (lam ⟨n.val - 1, by omega⟩ (lastStage hns) k)) :
    elemStronglyActive c x lam ⟨n.val - 1, by omega⟩ ∩ elemInactive c x lam n ⊆
        weaklyActiveSet c (x ⟨n.val - 1, by omega⟩ (lastStage hns))
          (lam ⟨n.val - 1, by omega⟩ (lastStage hns)) ∧
      elemInactive c x lam ⟨n.val - 1, by omega⟩ ∩ elemStronglyActive c x lam n ⊆
        weaklyActiveSet c (x ⟨n.val - 1, by omega⟩ (lastStage hns))
          (lam ⟨n.val - 1, by omega⟩ (lastStage hns)) := by
  constructor
  · intro k hk
    rcases mem_elemStronglyActive_iff.mp hk.1 with ⟨i, _, hli⟩
    rcases mem_elemInactive_iff.mp hk.2 with ⟨j, hcj, _⟩
    rw [mem_weaklyActiveSet_iff]
    have hc0 : c k (x ⟨n.val - 1, by omega⟩ (lastStage hns)) = 0 :=
      (mul_eq_zero.mp (complementarity_iff.mp (hPrevIntra (lastStage hns) i k)).2.2).resolve_right
        hli.ne'
    have hl0 : lam ⟨n.val - 1, by omega⟩ (lastStage hns) k = 0 :=
      (mul_eq_zero.mp (complementarity_iff.mp (hBdyLam j k)).2.2).resolve_left hcj.ne'
    exact ⟨hc0, hl0⟩
  · intro k hk
    rcases mem_elemInactive_iff.mp hk.1 with ⟨i, hci, _⟩
    rcases mem_elemStronglyActive_iff.mp hk.2 with ⟨j, _, hlj⟩
    rw [mem_weaklyActiveSet_iff]
    have hc0 : c k (x ⟨n.val - 1, by omega⟩ (lastStage hns)) = 0 :=
      (mul_eq_zero.mp (complementarity_iff.mp (hBdyC j k)).2.2).resolve_right hlj.ne'
    have hl0 : lam ⟨n.val - 1, by omega⟩ (lastStage hns) k = 0 :=
      (mul_eq_zero.mp (complementarity_iff.mp (hPrevIntra i (lastStage hns) k)).2.2).resolve_left
        hci.ne'
    exact ⟨hc0, hl0⟩

/-- Under full cross-complementarity, any constraint switching between strongly active and inactive
across consecutive finite elements `n - 1` and `n` (`1 ≤ n.val`) is weakly active at the shared
boundary stage `(n - 1, lastStage)`. -/
theorem switch_identification_full {hns : 0 < ns} {c : Fin nc → H → ℝ}
    {x : Fin nfe → Fin ns → H} {lam : Fin nfe → Fin ns → Fin nc → ℝ}
    (hcross : CrossComplementarityFull hns c x lam) (n : Fin nfe) (hn : 1 ≤ n.val) :
    elemStronglyActive c x lam ⟨n.val - 1, by omega⟩ ∩ elemInactive c x lam n ⊆
        weaklyActiveSet c (x ⟨n.val - 1, by omega⟩ (lastStage hns))
          (lam ⟨n.val - 1, by omega⟩ (lastStage hns)) ∧
      elemInactive c x lam ⟨n.val - 1, by omega⟩ ∩ elemStronglyActive c x lam n ⊆
        weaklyActiveSet c (x ⟨n.val - 1, by omega⟩ (lastStage hns))
          (lam ⟨n.val - 1, by omega⟩ (lastStage hns)) := by
  rw [crossComplementarityFull_def] at hcross
  exact switch_identification_at hn
    (fun i j k ↦ hcross.1 ⟨n.val - 1, by omega⟩ i j k)
    (fun j k ↦ (hcross.2 n hn (lastStage hns) j k).1)
    (fun i k ↦ (hcross.2 n hn i (lastStage hns) k).2)

/-- Under cross-complementarity indexed from the second element onward, both boundary switch
identification inclusions hold for every finite element `n` with `2 ≤ n.val`. -/
theorem switch_identification_literal_ge_three {hns : 0 < ns} {c : Fin nc → H → ℝ}
    {x : Fin nfe → Fin ns → H} {lam : Fin nfe → Fin ns → Fin nc → ℝ}
    (hcross : CrossComplementarityFromTwo hns c x lam) (n : Fin nfe) (hn : 2 ≤ n.val) :
    elemStronglyActive c x lam ⟨n.val - 1, by omega⟩ ∩ elemInactive c x lam n ⊆
        weaklyActiveSet c (x ⟨n.val - 1, by omega⟩ (lastStage hns))
          (lam ⟨n.val - 1, by omega⟩ (lastStage hns)) ∧
      elemInactive c x lam ⟨n.val - 1, by omega⟩ ∩ elemStronglyActive c x lam n ⊆
        weaklyActiveSet c (x ⟨n.val - 1, by omega⟩ (lastStage hns))
          (lam ⟨n.val - 1, by omega⟩ (lastStage hns)) := by
  rw [crossComplementarityFromTwo_def] at hcross
  have hn1 : 1 ≤ n.val := by omega
  have hprev1 : 1 ≤ (⟨n.val - 1, by omega⟩ : Fin nfe).val := by dsimp; omega
  exact switch_identification_at hn1
    (fun i j k ↦ (hcross ⟨n.val - 1, by omega⟩ hprev1 i j k).1)
    (fun j k ↦ (hcross n hn1 (lastStage hns) j k).2.1)
    (fun i k ↦ (hcross n hn1 i (lastStage hns) k).2.2)

end CrossComplementarity

/-! ### Step-equilibration, Boolean relations, LP KKT for `max`, and indicator table -/

section StepEquilibration

/-- Algebraic Boolean OR relation on reals: `x ≤ z`, `y ≤ z`, and `z ≤ x + y`. -/
def BoolOrRel (x y z : ℝ) : Prop :=
  x ≤ z ∧ y ≤ z ∧ z ≤ x + y

/-- Definitional unfolding of `BoolOrRel`. -/
theorem boolOrRel_def (x y z : ℝ) :
    BoolOrRel x y z = (x ≤ z ∧ y ≤ z ∧ z ≤ x + y) := by rfl

/-- Characterization of `BoolOrRel`. -/
@[simp] theorem boolOrRel_iff {x y z : ℝ} :
    BoolOrRel x y z ↔ x ≤ z ∧ y ≤ z ∧ z ≤ x + y := by rfl

/-- Any triple satisfying `BoolOrRel` consists of nonnegative reals. -/
theorem boolOrRel_nonneg {x y z : ℝ} (h : BoolOrRel x y z) :
    0 ≤ x ∧ 0 ≤ y ∧ 0 ≤ z := by
  rw [boolOrRel_iff] at h
  exact ⟨by linarith, by linarith, by linarith⟩

/-- Positivity characterization of `BoolOrRel`: `z > 0` iff `x > 0` or `y > 0`. -/
theorem boolOrRel_pos_iff {x y z : ℝ} (h : BoolOrRel x y z) :
    0 < z ↔ 0 < x ∨ 0 < y := by
  obtain ⟨hx, hy, _⟩ := boolOrRel_nonneg h
  rw [boolOrRel_iff] at h
  constructor
  · intro hz
    by_contra hneg
    push Not at hneg
    linarith
  · rintro (hxp | hyp) <;> linarith

/-- Zero characterization of `BoolOrRel`: `z = 0` iff both `x = 0` and `y = 0`. -/
theorem boolOrRel_eq_zero_iff {x y z : ℝ} (h : BoolOrRel x y z) :
    z = 0 ↔ x = 0 ∧ y = 0 := by
  obtain ⟨hx, hy, _⟩ := boolOrRel_nonneg h
  rw [boolOrRel_iff] at h
  constructor
  · intro hz; exact ⟨by linarith, by linarith⟩
  · rintro ⟨hx0, hy0⟩; linarith

/-- Algebraic Boolean AND relation on reals: `z ≤ x`, `z ≤ y`, and `x + y - max x y ≤ z`. -/
def BoolAndRel (x y z : ℝ) : Prop :=
  z ≤ x ∧ z ≤ y ∧ x + y - max x y ≤ z

/-- Definitional unfolding of `BoolAndRel`. -/
theorem boolAndRel_def (x y z : ℝ) :
    BoolAndRel x y z = (z ≤ x ∧ z ≤ y ∧ x + y - max x y ≤ z) := by rfl

/-- Characterization of `BoolAndRel`. -/
@[simp] theorem boolAndRel_iff {x y z : ℝ} :
    BoolAndRel x y z ↔ z ≤ x ∧ z ≤ y ∧ x + y - max x y ≤ z := by rfl

/-- The Boolean AND relation pins `z` uniquely to `min x y`. -/
theorem boolAndRel_iff_eq_min {x y z : ℝ} :
    BoolAndRel x y z ↔ z = min x y := by
  rw [boolAndRel_iff]
  have hsum : min x y + max x y = x + y := min_add_max x y
  constructor
  · rintro ⟨hzx, hzy, hlb⟩
    exact le_antisymm (le_min hzx hzy) (by linarith)
  · rintro rfl
    exact ⟨min_le_left x y, min_le_right x y, by linarith⟩

/-- Positivity characterization of `BoolAndRel`: `z > 0` iff both `x > 0` and `y > 0`. -/
theorem boolAndRel_pos_iff {x y z : ℝ} (h : BoolAndRel x y z) :
    0 < z ↔ 0 < x ∧ 0 < y := by
  rw [boolAndRel_iff_eq_min.mp h, lt_min_iff]

/-- Zero characterization of `BoolAndRel` on nonnegative inputs: `z = 0` iff `x = 0` or `y = 0`. -/
theorem boolAndRel_eq_zero_iff {x y z : ℝ} (hx : 0 ≤ x) (hy : 0 ≤ y) (h : BoolAndRel x y z) :
    z = 0 ↔ x = 0 ∨ y = 0 := by
  rw [boolAndRel_iff_eq_min.mp h]
  constructor
  · intro hmin
    rcases le_total x y with hxy | hyx
    · left; rwa [min_eq_left hxy] at hmin
    · right; rwa [min_eq_right hyx] at hmin
  · rintro (rfl | rfl)
    · exact min_eq_left hy
    · exact min_eq_right hx

/-- Karush–Kuhn–Tucker optimality conditions for the scalar linear program minimizing `z` subject
to `x ≤ z` and `y ≤ z`. -/
def MaxLPKKT (x y z : ℝ) : Prop :=
  x ≤ z ∧ y ≤ z ∧
    ∃ μ₁ μ₂ : ℝ, 0 ≤ μ₁ ∧ 0 ≤ μ₂ ∧ μ₁ + μ₂ = 1 ∧ μ₁ * (z - x) = 0 ∧ μ₂ * (z - y) = 0

/-- Definitional unfolding of `MaxLPKKT`. -/
theorem maxLPKKT_def (x y z : ℝ) :
    MaxLPKKT x y z =
      (x ≤ z ∧ y ≤ z ∧
        ∃ μ₁ μ₂ : ℝ, 0 ≤ μ₁ ∧ 0 ≤ μ₂ ∧ μ₁ + μ₂ = 1 ∧ μ₁ * (z - x) = 0 ∧ μ₂ * (z - y) = 0) := by
  rfl

/-- Characterization of `MaxLPKKT`. -/
theorem maxLPKKT_iff {x y z : ℝ} :
    MaxLPKKT x y z ↔
      x ≤ z ∧ y ≤ z ∧
        ∃ μ₁ μ₂ : ℝ, 0 ≤ μ₁ ∧ 0 ≤ μ₂ ∧ μ₁ + μ₂ = 1 ∧ μ₁ * (z - x) = 0 ∧ μ₂ * (z - y) = 0 := by
  rfl

/-- `max x y` is the least feasible point of the linear program `min {z | x ≤ z ∧ y ≤ z}`. -/
theorem max_isLeast_lp (x y : ℝ) :
    IsLeast {z : ℝ | x ≤ z ∧ y ≤ z} (max x y) :=
  ⟨⟨le_max_left x y, le_max_right x y⟩, fun _ ⟨hx, hy⟩ ↦ max_le hx hy⟩

/-- The LP KKT conditions characterize `z = max x y` exactly. -/
theorem maxLPKKT_iff_eq_max {x y z : ℝ} :
    MaxLPKKT x y z ↔ z = max x y := by
  rw [maxLPKKT_iff]
  constructor
  · rintro ⟨hxz, hyz, μ₁, μ₂, _, _, hsum, hc₁, hc₂⟩
    by_cases hμ₁ : μ₁ = 0
    · have hμ₂ : μ₂ = 1 := by linarith
      have hzy : z = y := by nlinarith
      rw [hzy, max_eq_right (by linarith)]
    · have hzx : z = x := by
        have hsub : z - x = 0 := (mul_eq_zero.mp hc₁).resolve_left hμ₁
        linarith
      rw [hzx, max_eq_left (by linarith)]
  · rintro rfl
    refine ⟨le_max_left x y, le_max_right x y, ?_⟩
    rcases le_total x y with hxy | hyx
    · exact ⟨0, 1, le_rfl, zero_le_one, by norm_num, by norm_num, by simp [max_eq_right hxy]⟩
    · exact ⟨1, 0, zero_le_one, le_rfl, by norm_num, by simp [max_eq_left hyx], by norm_num⟩

/-- Scalar step-equilibration constraints at a finite-element boundary with big-M parameter `M`. -/
def StepEquilibrationAt (M sCB sCF sLB sLF piC piL nu hPrev hCurr : ℝ) : Prop :=
  BoolOrRel sCB sCF piC ∧
    BoolOrRel sLB sLF piL ∧
    BoolAndRel piC piL nu ∧
    -nu * M ≤ hPrev - hCurr ∧
    hPrev - hCurr ≤ nu * M

/-- Definitional unfolding of `StepEquilibrationAt`. -/
theorem stepEquilibrationAt_def (M sCB sCF sLB sLF piC piL nu hPrev hCurr : ℝ) :
    StepEquilibrationAt M sCB sCF sLB sLF piC piL nu hPrev hCurr =
      (BoolOrRel sCB sCF piC ∧
        BoolOrRel sLB sLF piL ∧
        BoolAndRel piC piL nu ∧
        -nu * M ≤ hPrev - hCurr ∧
        hPrev - hCurr ≤ nu * M) := by rfl

/-- Boundary indicator behavior when entering the constraint boundary: strictly positive backward
constraint sum and forward multiplier sum imply strictly positive indicators `piC`, `piL`, `nu`. -/
theorem table1_entering {M sCB sCF sLB sLF piC piL nu hPrev hCurr : ℝ}
    (hse : StepEquilibrationAt M sCB sCF sLB sLF piC piL nu hPrev hCurr)
    (hCB : 0 < sCB) (hLF : 0 < sLF) :
    0 < piC ∧ 0 < piL ∧ 0 < nu := by
  rw [stepEquilibrationAt_def] at hse
  have hpiC : 0 < piC := (boolOrRel_pos_iff hse.1).mpr (Or.inl hCB)
  have hpiL : 0 < piL := (boolOrRel_pos_iff hse.2.1).mpr (Or.inr hLF)
  exact ⟨hpiC, hpiL, (boolAndRel_pos_iff hse.2.2.1).mpr ⟨hpiC, hpiL⟩⟩

/-- Boundary indicator behavior when leaving the constraint boundary: strictly positive forward
constraint sum and backward multiplier sum imply strictly positive indicators `piC`, `piL`, `nu`. -/
theorem table1_leaving {M sCB sCF sLB sLF piC piL nu hPrev hCurr : ℝ}
    (hse : StepEquilibrationAt M sCB sCF sLB sLF piC piL nu hPrev hCurr)
    (hCF : 0 < sCF) (hLB : 0 < sLB) :
    0 < piC ∧ 0 < piL ∧ 0 < nu := by
  rw [stepEquilibrationAt_def] at hse
  have hpiC : 0 < piC := (boolOrRel_pos_iff hse.1).mpr (Or.inr hCF)
  have hpiL : 0 < piL := (boolOrRel_pos_iff hse.2.1).mpr (Or.inl hLB)
  exact ⟨hpiC, hpiL, (boolAndRel_pos_iff hse.2.2.1).mpr ⟨hpiC, hpiL⟩⟩

/-- Boundary indicator behavior when remaining on the constraint boundary without switching:
`piC = 0`, `piL > 0`, `nu = 0`, and adjacent step sizes are forced equal (`hPrev = hCurr`). -/
theorem table1_no_switch_boundary {M sCB sCF sLB sLF piC piL nu hPrev hCurr : ℝ}
    (hse : StepEquilibrationAt M sCB sCF sLB sLF piC piL nu hPrev hCurr)
    (hCB : sCB = 0) (hCF : sCF = 0) (hLB : 0 < sLB) :
    piC = 0 ∧ 0 < piL ∧ nu = 0 ∧ hPrev = hCurr := by
  rw [stepEquilibrationAt_def] at hse
  have hpiC : piC = 0 := (boolOrRel_eq_zero_iff hse.1).mpr ⟨hCB, hCF⟩
  have hpiL : 0 < piL := (boolOrRel_pos_iff hse.2.1).mpr (Or.inl hLB)
  have hnu : nu = 0 :=
    (boolAndRel_eq_zero_iff (boolOrRel_nonneg hse.1).2.2
      (boolOrRel_nonneg hse.2.1).2.2 hse.2.2.1).mpr (Or.inl hpiC)
  have hlo := hse.2.2.2.1
  have hhi := hse.2.2.2.2
  rw [hnu] at hlo hhi
  exact ⟨hpiC, hpiL, hnu, by linarith⟩

/-- Boundary indicator behavior when remaining in the strict interior without switching:
`piC > 0`, `piL = 0`, `nu = 0`, and adjacent step sizes are forced equal (`hPrev = hCurr`). -/
theorem table1_no_switch_interior {M sCB sCF sLB sLF piC piL nu hPrev hCurr : ℝ}
    (hse : StepEquilibrationAt M sCB sCF sLB sLF piC piL nu hPrev hCurr)
    (hCB : 0 < sCB) (hLB : sLB = 0) (hLF : sLF = 0) :
    0 < piC ∧ piL = 0 ∧ nu = 0 ∧ hPrev = hCurr := by
  rw [stepEquilibrationAt_def] at hse
  have hpiC : 0 < piC := (boolOrRel_pos_iff hse.1).mpr (Or.inl hCB)
  have hpiL : piL = 0 := (boolOrRel_eq_zero_iff hse.2.1).mpr ⟨hLB, hLF⟩
  have hnu : nu = 0 :=
    (boolAndRel_eq_zero_iff (boolOrRel_nonneg hse.1).2.2
      (boolOrRel_nonneg hse.2.1).2.2 hse.2.2.1).mpr (Or.inr hpiL)
  have hlo := hse.2.2.2.1
  have hhi := hse.2.2.2.2
  rw [hnu] at hlo hhi
  exact ⟨hpiC, hpiL, hnu, by linarith⟩

section SumsAndNoSwitch

variable {H : Type*} {nc nfe ns : ℕ}

/-- Backward sum of constraint values over all stages of finite element `n - 1`. -/
def sigmaCBackward (c : Fin nc → H → ℝ) (x : Fin nfe → Fin ns → H)
    (n : Fin nfe) (hn : 1 ≤ n.val) (k : Fin nc) : ℝ :=
  ∑ j : Fin ns, c k (x ⟨n.val - 1, by omega⟩ j)

/-- Definitional unfolding of `sigmaCBackward`. -/
theorem sigmaCBackward_def (c : Fin nc → H → ℝ) (x : Fin nfe → Fin ns → H)
    (n : Fin nfe) (hn : 1 ≤ n.val) (k : Fin nc) :
    sigmaCBackward c x n hn k = ∑ j : Fin ns, c k (x ⟨n.val - 1, by omega⟩ j) := by rfl

@[simp] theorem sigmaCBackward_apply (c : Fin nc → H → ℝ) (x : Fin nfe → Fin ns → H)
    (n : Fin nfe) (hn : 1 ≤ n.val) (k : Fin nc) :
    sigmaCBackward c x n hn k = ∑ j : Fin ns, c k (x ⟨n.val - 1, by omega⟩ j) := by rfl

/-- Forward sum of constraint values over all stages of finite element `n`. -/
def sigmaCForward (c : Fin nc → H → ℝ) (x : Fin nfe → Fin ns → H)
    (n : Fin nfe) (k : Fin nc) : ℝ :=
  ∑ j : Fin ns, c k (x n j)

/-- Definitional unfolding of `sigmaCForward`. -/
theorem sigmaCForward_def (c : Fin nc → H → ℝ) (x : Fin nfe → Fin ns → H)
    (n : Fin nfe) (k : Fin nc) :
    sigmaCForward c x n k = ∑ j : Fin ns, c k (x n j) := by rfl

@[simp] theorem sigmaCForward_apply (c : Fin nc → H → ℝ) (x : Fin nfe → Fin ns → H)
    (n : Fin nfe) (k : Fin nc) :
    sigmaCForward c x n k = ∑ j : Fin ns, c k (x n j) := by rfl

/-- Backward sum of Lagrange multipliers over all stages of finite element `n - 1`. -/
def sigmaLamBackward (lam : Fin nfe → Fin ns → Fin nc → ℝ)
    (n : Fin nfe) (hn : 1 ≤ n.val) (k : Fin nc) : ℝ :=
  ∑ j : Fin ns, lam ⟨n.val - 1, by omega⟩ j k

/-- Definitional unfolding of `sigmaLamBackward`. -/
theorem sigmaLamBackward_def (lam : Fin nfe → Fin ns → Fin nc → ℝ)
    (n : Fin nfe) (hn : 1 ≤ n.val) (k : Fin nc) :
    sigmaLamBackward lam n hn k = ∑ j : Fin ns, lam ⟨n.val - 1, by omega⟩ j k := by rfl

@[simp] theorem sigmaLamBackward_apply (lam : Fin nfe → Fin ns → Fin nc → ℝ)
    (n : Fin nfe) (hn : 1 ≤ n.val) (k : Fin nc) :
    sigmaLamBackward lam n hn k = ∑ j : Fin ns, lam ⟨n.val - 1, by omega⟩ j k := by rfl

/-- Forward sum of Lagrange multipliers over all stages of finite element `n`. -/
def sigmaLamForward (lam : Fin nfe → Fin ns → Fin nc → ℝ)
    (n : Fin nfe) (k : Fin nc) : ℝ :=
  ∑ j : Fin ns, lam n j k

/-- Definitional unfolding of `sigmaLamForward`. -/
theorem sigmaLamForward_def (lam : Fin nfe → Fin ns → Fin nc → ℝ)
    (n : Fin nfe) (k : Fin nc) :
    sigmaLamForward lam n k = ∑ j : Fin ns, lam n j k := by rfl

@[simp] theorem sigmaLamForward_apply (lam : Fin nfe → Fin ns → Fin nc → ℝ)
    (n : Fin nfe) (k : Fin nc) :
    sigmaLamForward lam n k = ∑ j : Fin ns, lam n j k := by rfl

/-- Multi-constraint step-equilibration system across all interior finite-element boundaries
`1 ≤ n.val`: for each constraint `k`, `piC`, `piL`, and `nu` satisfy the Boolean OR/AND
relations on the backward/forward sums, and the step-size difference `h_{n-1} - h_n` is bounded by
`± (∑ k, nu n k) * M`. -/
def StepEquilibrationSystem (M : ℝ) (c : Fin nc → H → ℝ) (x : Fin nfe → Fin ns → H)
    (lam : Fin nfe → Fin ns → Fin nc → ℝ) (h : Fin nfe → ℝ)
    (piC piL nu : Fin nfe → Fin nc → ℝ) : Prop :=
  ∀ (n : Fin nfe) (hn : 1 ≤ n.val),
    (∀ k : Fin nc,
      BoolOrRel (sigmaCBackward c x n hn k) (sigmaCForward c x n k) (piC n k) ∧
        BoolOrRel (sigmaLamBackward lam n hn k) (sigmaLamForward lam n k) (piL n k) ∧
        BoolAndRel (piC n k) (piL n k) (nu n k)) ∧
      -(∑ k : Fin nc, nu n k) * M ≤ h ⟨n.val - 1, by omega⟩ - h n ∧
      h ⟨n.val - 1, by omega⟩ - h n ≤ (∑ k : Fin nc, nu n k) * M

/-- Definitional unfolding of `StepEquilibrationSystem`. -/
theorem stepEquilibrationSystem_def (M : ℝ) (c : Fin nc → H → ℝ) (x : Fin nfe → Fin ns → H)
    (lam : Fin nfe → Fin ns → Fin nc → ℝ) (h : Fin nfe → ℝ)
    (piC piL nu : Fin nfe → Fin nc → ℝ) :
    StepEquilibrationSystem M c x lam h piC piL nu =
      (∀ (n : Fin nfe) (hn : 1 ≤ n.val),
        (∀ k : Fin nc,
          BoolOrRel (sigmaCBackward c x n hn k) (sigmaCForward c x n k) (piC n k) ∧
            BoolOrRel (sigmaLamBackward lam n hn k) (sigmaLamForward lam n k) (piL n k) ∧
            BoolAndRel (piC n k) (piL n k) (nu n k)) ∧
          -(∑ k : Fin nc, nu n k) * M ≤ h ⟨n.val - 1, by omega⟩ - h n ∧
          h ⟨n.val - 1, by omega⟩ - h n ≤ (∑ k : Fin nc, nu n k) * M) := by rfl

/-- When no constraint switches across the boundary between finite elements `n - 1` and `n`
(every switch indicator `nu n k` vanishes), step-equilibration forces equal adjacent step sizes. -/
theorem stepEquilibrationSystem_eq_step_of_nu_zero {M : ℝ} {c : Fin nc → H → ℝ}
    {x : Fin nfe → Fin ns → H} {lam : Fin nfe → Fin ns → Fin nc → ℝ} {h : Fin nfe → ℝ}
    {piC piL nu : Fin nfe → Fin nc → ℝ}
    (hse : StepEquilibrationSystem M c x lam h piC piL nu) (n : Fin nfe) (hn : 1 ≤ n.val)
    (hnu : ∀ k : Fin nc, nu n k = 0) :
    h ⟨n.val - 1, by omega⟩ = h n := by
  rw [stepEquilibrationSystem_def] at hse
  obtain ⟨_, hlo, hhi⟩ := hse n hn
  have hsum : ∑ k : Fin nc, nu n k = 0 := Finset.sum_eq_zero fun k _ ↦ hnu k
  rw [hsum] at hlo hhi
  linarith

/-- If no constraint switches across adjacent finite elements `n - 1` and `n` (for every constraint
`k`, either `c_k` vanishes across all stages of both elements or `lam_k` vanishes across all stages
of both elements), then stagewise complementarity implies all cross-complementarity conditions on
elements `n - 1` and `n`. -/
theorem crossComplementarity_of_no_switch {hns : 0 < ns} {c : Fin nc → H → ℝ}
    {x : Fin nfe → Fin ns → H} {lam : Fin nfe → Fin ns → Fin nc → ℝ}
    (hcomp : ∀ (m : Fin nfe) (i : Fin ns) (k : Fin nc), complementarity (c k (x m i)) (lam m i k))
    (n : Fin nfe) (hn : 1 ≤ n.val)
    (hnoswitch : ∀ k : Fin nc,
      (∀ i : Fin ns, c k (x ⟨n.val - 1, by omega⟩ i) = 0 ∧ c k (x n i) = 0) ∨
      (∀ i : Fin ns, lam ⟨n.val - 1, by omega⟩ i k = 0 ∧ lam n i k = 0)) :
    ∀ (i j : Fin ns) (k : Fin nc),
      complementarity (c k (x ⟨n.val - 1, by omega⟩ i)) (lam ⟨n.val - 1, by omega⟩ j k) ∧
      complementarity (c k (x n i)) (lam n j k) ∧
      complementarity (c k (x ⟨n.val - 1, by omega⟩ (lastStage hns))) (lam n j k) ∧
      complementarity (c k (x n i)) (lam ⟨n.val - 1, by omega⟩ (lastStage hns) k) := by
  intro i j k
  have hcPrev := (complementarity_iff.mp (hcomp ⟨n.val - 1, by omega⟩ i k)).1
  have hlPrev := (complementarity_iff.mp (hcomp ⟨n.val - 1, by omega⟩ j k)).2.1
  have hcPrevLast := (complementarity_iff.mp (hcomp ⟨n.val - 1, by omega⟩ (lastStage hns) k)).1
  have hlPrevLast := (complementarity_iff.mp (hcomp ⟨n.val - 1, by omega⟩ (lastStage hns) k)).2.1
  have hcCurr := (complementarity_iff.mp (hcomp n i k)).1
  have hlCurr := (complementarity_iff.mp (hcomp n j k)).2.1
  rcases hnoswitch k with hc0 | hl0
  · refine ⟨?_, ?_, ?_, ?_⟩ <;> rw [complementarity_iff]
    · exact ⟨hcPrev, hlPrev, by simp [(hc0 i).1]⟩
    · exact ⟨hcCurr, hlCurr, by simp [(hc0 i).2]⟩
    · exact ⟨hcPrevLast, hlCurr, by simp [(hc0 (lastStage hns)).1]⟩
    · exact ⟨hcCurr, hlPrevLast, by simp [(hc0 i).2]⟩
  · refine ⟨?_, ?_, ?_, ?_⟩ <;> rw [complementarity_iff]
    · exact ⟨hcPrev, hlPrev, by simp [(hl0 j).1]⟩
    · exact ⟨hcCurr, hlCurr, by simp [(hl0 j).2]⟩
    · exact ⟨hcPrevLast, hlCurr, by simp [(hl0 j).2]⟩
    · exact ⟨hcCurr, hlPrevLast, by simp [(hl0 (lastStage hns)).1]⟩

end SumsAndNoSwitch

end StepEquilibration

/-! ### Runge–Kutta-feasible counterexamples to literal switch identification at `n = 1` -/

section SwitchIdentificationCounterexamples

private noncomputable def lobattoIIIATableau : ButcherTableau 2 where
  matrix := Matrix.of fun i _ : Fin 2 ↦ if i.val = 0 then (0 : ℝ) else (1 / 2 : ℝ)
  weights := fun _ : Fin 2 ↦ (1 / 2 : ℝ)
  nodes := fun i : Fin 2 ↦ if i.val = 0 then (0 : ℝ) else (1 : ℝ)

private lemma lobattoIIIATableau_isNodeConsistent : lobattoIIIATableau.IsNodeConsistent := by
  rw [ButcherTableau.isNodeConsistent_iff]
  intro i
  fin_cases i <;> simp [lobattoIIIATableau]

private lemma lobattoIIIATableau_isOrderOne : lobattoIIIATableau.IsOrderOne := by
  rw [ButcherTableau.isOrderOne_iff, Fin.sum_univ_two]
  norm_num [lobattoIIIATableau]

private lemma lobattoIIIATableau_lastNode :
    lobattoIIIATableau.nodes (lastStage (by omega : 0 < 2)) = 1 := by
  simp [lobattoIIIATableau, lastStage_def]

private lemma gradient_coord0 (y : EuclideanSpace ℝ (Fin 1)) :
    gradient (fun x : EuclideanSpace ℝ (Fin 1) ↦ x 0) y =
      EuclideanSpace.single (0 : Fin 1) (1 : ℝ) := by
  let e0 : EuclideanSpace ℝ (Fin 1) := EuclideanSpace.single (0 : Fin 1) (1 : ℝ)
  have hfun : (fun x : EuclideanSpace ℝ (Fin 1) ↦ x 0) = fun x ↦ ⟪e0, x⟫_ℝ := by
    funext x
    simp [e0, EuclideanSpace.inner_single_left]
  rw [hfun]
  have hdual : InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin 1)) e0 = innerSL ℝ e0 := by
    ext x
    simp
  have hfd : HasFDerivAt (fun x : EuclideanSpace ℝ (Fin 1) ↦ ⟪e0, x⟫_ℝ)
      (InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin 1)) e0) y := by
    rw [hdual]
    exact (innerSL ℝ e0).hasFDerivAt
  exact (hasGradientAt_iff_hasFDerivAt.mpr hfd).gradient

private lemma contDiff_coord0 :
    ContDiff ℝ 2 (fun x : EuclideanSpace ℝ (Fin 1) ↦ x 0) := by
  let e0 : EuclideanSpace ℝ (Fin 1) := EuclideanSpace.single (0 : Fin 1) (1 : ℝ)
  have hfun : (fun x : EuclideanSpace ℝ (Fin 1) ↦ x 0) = fun x ↦ ⟪e0, x⟫_ℝ := by
    funext x
    simp [e0, EuclideanSpace.inner_single_left]
  rw [hfun]
  exact (InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin 1)) e0).contDiff

private lemma convex_feasibleSet_coord0 :
    Convex ℝ (feasibleSet (fun (_ : Fin 1) (y : EuclideanSpace ℝ (Fin 1)) ↦ y 0)) := by
  intro x hx y hy a b ha hb _
  rw [mem_feasibleSet_iff] at hx hy ⊢
  intro i
  fin_cases i
  have hx0 : 0 ≤ x 0 := hx 0
  have hy0 : 0 ≤ y 0 := hy 0
  have hval : (a • x + b • y) 0 = a * x 0 + b * y 0 := by simp
  rw [hval]
  nlinarith

private lemma hasLICQAt_coord0 (y : EuclideanSpace ℝ (Fin 1)) :
    HasLICQAt (fun (_ : Fin 1) (z : EuclideanSpace ℝ (Fin 1)) ↦ z 0) y := by
  rw [hasLICQAt_iff, Fintype.linearIndependent_iff]
  intro g hg j
  rcases j with ⟨j, hj⟩
  fin_cases j
  have hcoord :
      (∑ i : {i : Fin 1 // y 0 = 0},
        g i • gradient (fun z : EuclideanSpace ℝ (Fin 1) ↦ z 0) y) 0 = 0 := by
    rw [hg]
    rfl
  have hsum :
      (∑ i : {i : Fin 1 // y 0 = 0},
        g i • gradient (fun z : EuclideanSpace ℝ (Fin 1) ↦ z 0) y) 0 = g ⟨0, hj⟩ := by
    rw [Finset.sum_eq_single ⟨0, hj⟩]
    · simp [gradient_coord0]
    · intro b _ hb
      rcases b with ⟨b, hb'⟩
      fin_cases b
      exact (hb rfl).elim
    · intro hmem
      exact (hmem (Finset.mem_univ _)).elim
  simpa [hsum] using hcoord

/-- Counterexample showing that the first boundary switch-identification inclusion fails at the
boundary between the first two finite elements (`n = 1` in 0-indexed `Fin 2`) under the literal
cross-complementarity range `CrossComplementarityFromTwo`, even for a node-consistent order-1
2-stage Lobatto-IIIA Runge–Kutta discretization with final node `1`, `1 < M`, positive step sizes,
smooth convex globally LICQ constraints, smooth dynamics, RK feasibility, and step-equilibration
feasibility. -/
theorem counterexample_prop3_n_eq_two_8a :
    ∃ (T : ButcherTableau 2) (M : ℝ) (c : Fin 1 → EuclideanSpace ℝ (Fin 1) → ℝ)
      (f : EuclideanSpace ℝ (Fin 1) → Unit → EuclideanSpace ℝ (Fin 1))
      (h : Fin 2 → ℝ) (x0 : Fin 2 → EuclideanSpace ℝ (Fin 1))
      (x : Fin 2 → Fin 2 → EuclideanSpace ℝ (Fin 1)) (lam : Fin 2 → Fin 2 → Fin 1 → ℝ)
      (piC piL nu : Fin 2 → Fin 1 → ℝ),
      T.IsNodeConsistent ∧
      T.IsOrderOne ∧
      T.nodes (lastStage (by omega : 0 < 2)) = 1 ∧
      1 < M ∧
      (∀ i : Fin 1, ContDiff ℝ 2 (c i)) ∧
      ContDiff ℝ 2 (fun y ↦ f y ()) ∧
      IsClosed (feasibleSet c) ∧
      Convex ℝ (feasibleSet c) ∧
      (∀ y ∈ feasibleSet c, HasLICQAt c y) ∧
      (∀ n : Fin 2, 0 < h n) ∧
      DiscreteRKFeasible (by omega : 0 < 2) T c f () h x0 x lam ∧
      CrossComplementarityFromTwo (by omega : 0 < 2) c x lam ∧
      StepEquilibrationSystem M c x lam h piC piL nu ∧
      (0 : Fin 1) ∈ elemStronglyActive c x lam 0 ∩ elemInactive c x lam 1 ∧
      (0 : Fin 1) ∉ weaklyActiveSet c (x 0 (lastStage (by omega : 0 < 2)))
        (lam 0 (lastStage (by omega : 0 < 2))) := by
  let c : Fin 1 → EuclideanSpace ℝ (Fin 1) → ℝ := fun _ y ↦ y 0
  let f : EuclideanSpace ℝ (Fin 1) → Unit → EuclideanSpace ℝ (Fin 1) :=
    fun _ _ ↦ EuclideanSpace.single 0 (1 : ℝ)
  let h : Fin 2 → ℝ := fun _ ↦ 1
  let x0 : Fin 2 → EuclideanSpace ℝ (Fin 1) := fun n ↦
    if n.val = 0 then EuclideanSpace.single 0 (0 : ℝ) else EuclideanSpace.single 0 (3 / 2 : ℝ)
  let x : Fin 2 → Fin 2 → EuclideanSpace ℝ (Fin 1) := fun n i ↦
    if n.val = 0 then
      if i.val = 0 then EuclideanSpace.single 0 (0 : ℝ) else EuclideanSpace.single 0 (3 / 2 : ℝ)
    else
      if i.val = 0 then EuclideanSpace.single 0 (3 / 2 : ℝ) else EuclideanSpace.single 0 (5 / 2 : ℝ)
  let lam : Fin 2 → Fin 2 → Fin 1 → ℝ := fun n i _ ↦
    if n.val = 0 ∧ i.val = 0 then 1 else 0
  let piC : Fin 2 → Fin 1 → ℝ := fun _ _ ↦ 4
  let piL : Fin 2 → Fin 1 → ℝ := fun _ _ ↦ 1
  let nu : Fin 2 → Fin 1 → ℝ := fun _ _ ↦ 1
  refine ⟨lobattoIIIATableau, 2, c, f, h, x0, x, lam, piC, piL, nu,
    lobattoIIIATableau_isNodeConsistent, lobattoIIIATableau_isOrderOne,
    lobattoIIIATableau_lastNode, by norm_num, fun _ ↦ contDiff_coord0, contDiff_const,
    isClosed_feasibleSet fun _ ↦ contDiff_coord0.continuous, convex_feasibleSet_coord0,
    fun y _ ↦ hasLICQAt_coord0 y, fun _ ↦ zero_lt_one, ?_, ?_, ?_, ?_, ?_⟩
  · rw [discreteRKFeasible_def, isChainedRK_def]
    refine ⟨?_, ?_, ?_⟩
    · intro n i
      fin_cases n <;> fin_cases i <;>
        (ext a; fin_cases a; simp [lobattoIIIATableau, c, f, h, x0, x, lam, gradSum_apply,
          gradient_coord0, Fin.sum_univ_two]) <;> norm_num
    · intro n i k
      fin_cases n <;> fin_cases i <;> fin_cases k <;>
        simp [c, x, lam, complementarity_iff] <;> norm_num
    · intro n hn
      fin_cases n
      · exact absurd hn (by decide)
      · simp [x0, x, lastStage_def]
  · rw [crossComplementarityFromTwo_def]
    intro n hn i j k
    fin_cases n
    · exact absurd hn (by decide)
    · fin_cases i <;> fin_cases j <;> fin_cases k <;>
        simp [c, x, lam, lastStage_def, complementarity_iff] <;> norm_num
  · rw [stepEquilibrationSystem_def]
    intro n hn
    fin_cases n
    · exact absurd hn (by decide)
    · refine ⟨fun k ↦ ?_, ?_, ?_⟩
      · fin_cases k
        simp [c, x, lam, piC, piL, nu, Fin.sum_univ_two]
        norm_num
      · simp [h, nu]
      · simp [h, nu]
  · refine ⟨mem_elemStronglyActive_iff.mpr ⟨0, ?_⟩, mem_elemInactive_iff.mpr ⟨0, ?_⟩⟩
    · simp [c, x, lam]
    · simp [c, x, lam]
  · rw [mem_weaklyActiveSet_iff]
    simp [c, x, lam, lastStage_def]

/-- Counterexample showing that the second boundary switch-identification inclusion fails at the
boundary between the first two finite elements (`n = 1` in 0-indexed `Fin 2`) under the literal
cross-complementarity range `CrossComplementarityFromTwo`, even for a node-consistent order-1
2-stage Lobatto-IIIA Runge–Kutta discretization with final node `1`, `1 < M`, positive step sizes,
smooth convex globally LICQ constraints, smooth dynamics, RK feasibility, and step-equilibration
feasibility. -/
theorem counterexample_prop3_n_eq_two_8b :
    ∃ (T : ButcherTableau 2) (M : ℝ) (c : Fin 1 → EuclideanSpace ℝ (Fin 1) → ℝ)
      (f : EuclideanSpace ℝ (Fin 1) → Unit → EuclideanSpace ℝ (Fin 1))
      (h : Fin 2 → ℝ) (x0 : Fin 2 → EuclideanSpace ℝ (Fin 1))
      (x : Fin 2 → Fin 2 → EuclideanSpace ℝ (Fin 1)) (lam : Fin 2 → Fin 2 → Fin 1 → ℝ)
      (piC piL nu : Fin 2 → Fin 1 → ℝ),
      T.IsNodeConsistent ∧
      T.IsOrderOne ∧
      T.nodes (lastStage (by omega : 0 < 2)) = 1 ∧
      1 < M ∧
      (∀ i : Fin 1, ContDiff ℝ 2 (c i)) ∧
      ContDiff ℝ 2 (fun y ↦ f y ()) ∧
      IsClosed (feasibleSet c) ∧
      Convex ℝ (feasibleSet c) ∧
      (∀ y ∈ feasibleSet c, HasLICQAt c y) ∧
      (∀ n : Fin 2, 0 < h n) ∧
      DiscreteRKFeasible (by omega : 0 < 2) T c f () h x0 x lam ∧
      CrossComplementarityFromTwo (by omega : 0 < 2) c x lam ∧
      StepEquilibrationSystem M c x lam h piC piL nu ∧
      (0 : Fin 1) ∈ elemInactive c x lam 0 ∩ elemStronglyActive c x lam 1 ∧
      (0 : Fin 1) ∉ weaklyActiveSet c (x 0 (lastStage (by omega : 0 < 2)))
        (lam 0 (lastStage (by omega : 0 < 2))) := by
  let c : Fin 1 → EuclideanSpace ℝ (Fin 1) → ℝ := fun _ y ↦ y 0
  let f : EuclideanSpace ℝ (Fin 1) → Unit → EuclideanSpace ℝ (Fin 1) :=
    fun _ _ ↦ EuclideanSpace.single 0 (-2 : ℝ)
  let h : Fin 2 → ℝ := fun _ ↦ 1
  let x0 : Fin 2 → EuclideanSpace ℝ (Fin 1) := fun n ↦
    if n.val = 0 then EuclideanSpace.single 0 (1 : ℝ) else EuclideanSpace.single 0 (0 : ℝ)
  let x : Fin 2 → Fin 2 → EuclideanSpace ℝ (Fin 1) := fun n i ↦
    if n.val = 0 ∧ i.val = 0 then EuclideanSpace.single 0 (1 : ℝ)
    else EuclideanSpace.single 0 (0 : ℝ)
  let lam : Fin 2 → Fin 2 → Fin 1 → ℝ := fun n i _ ↦
    if n.val = 0 ∧ i.val = 0 then 0 else 2
  let piC : Fin 2 → Fin 1 → ℝ := fun _ _ ↦ 1
  let piL : Fin 2 → Fin 1 → ℝ := fun _ _ ↦ 4
  let nu : Fin 2 → Fin 1 → ℝ := fun _ _ ↦ 1
  refine ⟨lobattoIIIATableau, 2, c, f, h, x0, x, lam, piC, piL, nu,
    lobattoIIIATableau_isNodeConsistent, lobattoIIIATableau_isOrderOne,
    lobattoIIIATableau_lastNode, by norm_num, fun _ ↦ contDiff_coord0, contDiff_const,
    isClosed_feasibleSet fun _ ↦ contDiff_coord0.continuous, convex_feasibleSet_coord0,
    fun y _ ↦ hasLICQAt_coord0 y, fun _ ↦ zero_lt_one, ?_, ?_, ?_, ?_, ?_⟩
  · rw [discreteRKFeasible_def, isChainedRK_def]
    refine ⟨?_, ?_, ?_⟩
    · intro n i
      fin_cases n <;> fin_cases i <;>
        · ext a
          fin_cases a
          simp [lobattoIIIATableau, c, f, h, x0, x, lam, gradSum_apply, gradient_coord0,
            Fin.sum_univ_two]
    · intro n i k
      fin_cases n <;> fin_cases i <;> fin_cases k <;>
        simp [c, x, lam, complementarity_iff]
    · intro n hn
      fin_cases n
      · exact absurd hn (by decide)
      · simp [x0, x, lastStage_def]
  · rw [crossComplementarityFromTwo_def]
    intro n hn i j k
    fin_cases n
    · exact absurd hn (by decide)
    · fin_cases i <;> fin_cases j <;> fin_cases k <;>
        simp [c, x, lam, lastStage_def, complementarity_iff]
  · rw [stepEquilibrationSystem_def]
    intro n hn
    fin_cases n
    · exact absurd hn (by decide)
    · refine ⟨fun k ↦ ?_, ?_, ?_⟩
      · fin_cases k
        simp [c, x, lam, piC, piL, nu, Fin.sum_univ_two]
        norm_num
      · simp [h, nu]
      · simp [h, nu]
  · refine ⟨mem_elemInactive_iff.mpr ⟨0, ?_⟩, mem_elemStronglyActive_iff.mpr ⟨0, ?_⟩⟩
    · simp [c, x, lam]
    · simp [c, x, lam]
  · rw [mem_weaklyActiveSet_iff]
    simp [c, x, lam, lastStage_def]

end SwitchIdentificationCounterexamples

/-! ### Direct optimal control with FESD -/

section DirectOCPFESD

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
variable {U : Type*} {nc nfe ns N ngp ngt : ℕ}

/-- Single control-interval FESD feasibility: Runge–Kutta discretization of the DCS with element
chaining, full cross-complementarity, and step-equilibration constraints. -/
def DiscreteFESDStageFeasible (hns : 0 < ns) (T : ButcherTableau ns) (M : ℝ)
    (c : Fin nc → H → ℝ) (f : H → U → H) (u : U) (h : Fin nfe → ℝ)
    (x0 : Fin nfe → H) (x : Fin nfe → Fin ns → H) (lam : Fin nfe → Fin ns → Fin nc → ℝ)
    (piC piL nu : Fin nfe → Fin nc → ℝ) : Prop :=
  DiscreteRKFeasible hns T c f u h x0 x lam ∧
    CrossComplementarityFull hns c x lam ∧
    StepEquilibrationSystem M c x lam h piC piL nu

/-- Definitional unfolding of `DiscreteFESDStageFeasible`. -/
theorem discreteFESDStageFeasible_def (hns : 0 < ns) (T : ButcherTableau ns) (M : ℝ)
    (c : Fin nc → H → ℝ) (f : H → U → H) (u : U) (h : Fin nfe → ℝ)
    (x0 : Fin nfe → H) (x : Fin nfe → Fin ns → H) (lam : Fin nfe → Fin ns → Fin nc → ℝ)
    (piC piL nu : Fin nfe → Fin nc → ℝ) :
    DiscreteFESDStageFeasible hns T M c f u h x0 x lam piC piL nu =
      (DiscreteRKFeasible hns T c f u h x0 x lam ∧
        CrossComplementarityFull hns c x lam ∧
        StepEquilibrationSystem M c x lam h piC piL nu) := by rfl

/-- Any feasible solution to a single FESD control interval satisfies discrete boundary switch
identification at every internal finite-element boundary `1 ≤ n.val`. -/
theorem DiscreteFESDStageFeasible.switch_identification {hns : 0 < ns} {T : ButcherTableau ns}
    {M : ℝ} {c : Fin nc → H → ℝ} {f : H → U → H} {u : U} {h : Fin nfe → ℝ}
    {x0 : Fin nfe → H} {x : Fin nfe → Fin ns → H} {lam : Fin nfe → Fin ns → Fin nc → ℝ}
    {piC piL nu : Fin nfe → Fin nc → ℝ}
    (hfesd : DiscreteFESDStageFeasible hns T M c f u h x0 x lam piC piL nu)
    (n : Fin nfe) (hn : 1 ≤ n.val) :
    elemStronglyActive c x lam ⟨n.val - 1, by omega⟩ ∩ elemInactive c x lam n ⊆
        weaklyActiveSet c (x ⟨n.val - 1, by omega⟩ (lastStage hns))
          (lam ⟨n.val - 1, by omega⟩ (lastStage hns)) ∧
      elemInactive c x lam ⟨n.val - 1, by omega⟩ ∩ elemStronglyActive c x lam n ⊆
        weaklyActiveSet c (x ⟨n.val - 1, by omega⟩ (lastStage hns))
          (lam ⟨n.val - 1, by omega⟩ (lastStage hns)) := by
  rw [discreteFESDStageFeasible_def] at hfesd
  exact switch_identification_full hfesd.2.1 n hn

/-- Multi-interval direct optimal control feasibility with FESD over `N` uniformly sized control
intervals on `[0, Tfin]`: initial state matching `xBar0`, state continuity across control-interval
boundaries, per-interval FESD feasibility, uniform durations `∑ n, h m n = Tfin / N`, path
constraints `gp ≤ 0`, and terminal constraints `gt ≤ 0`. -/
def DiscreteFESDOCPFeasible (hN : 0 < N) (hnfe : 0 < nfe) (hns : 0 < ns)
    (T : ButcherTableau ns) (M Tfin : ℝ) (c : Fin nc → H → ℝ) (f : H → U → H)
    (gp : Fin ngp → (Fin nfe → Fin ns → H) → U → ℝ) (gt : Fin ngt → H → ℝ) (xBar0 : H)
    (x0 : Fin N → Fin nfe → H) (x : Fin N → Fin nfe → Fin ns → H) (u : Fin N → U)
    (lam : Fin N → Fin nfe → Fin ns → Fin nc → ℝ) (h : Fin N → Fin nfe → ℝ)
    (piC piL nu : Fin N → Fin nfe → Fin nc → ℝ) : Prop :=
  x0 ⟨0, hN⟩ ⟨0, hnfe⟩ = xBar0 ∧
    (∀ (m : Fin N) (hm : 1 ≤ m.val),
      x0 m ⟨0, hnfe⟩ =
        x ⟨m.val - 1, by omega⟩ ⟨nfe - 1, Nat.sub_lt hnfe Nat.one_pos⟩ (lastStage hns)) ∧
    (∀ m : Fin N,
      DiscreteFESDStageFeasible hns T M c f (u m) (h m) (x0 m) (x m) (lam m)
        (piC m) (piL m) (nu m)) ∧
    (∀ m : Fin N, ∑ n : Fin nfe, h m n = Tfin / (N : ℝ)) ∧
    (∀ (m : Fin N) (j : Fin ngp), gp j (x m) (u m) ≤ 0) ∧
    (∀ j : Fin ngt,
      gt j (x ⟨N - 1, Nat.sub_lt hN Nat.one_pos⟩
        ⟨nfe - 1, Nat.sub_lt hnfe Nat.one_pos⟩ (lastStage hns)) ≤ 0)

/-- Definitional unfolding of `DiscreteFESDOCPFeasible`. -/
theorem discreteFESDOCPFeasible_def (hN : 0 < N) (hnfe : 0 < nfe) (hns : 0 < ns)
    (T : ButcherTableau ns) (M Tfin : ℝ) (c : Fin nc → H → ℝ) (f : H → U → H)
    (gp : Fin ngp → (Fin nfe → Fin ns → H) → U → ℝ) (gt : Fin ngt → H → ℝ) (xBar0 : H)
    (x0 : Fin N → Fin nfe → H) (x : Fin N → Fin nfe → Fin ns → H) (u : Fin N → U)
    (lam : Fin N → Fin nfe → Fin ns → Fin nc → ℝ) (h : Fin N → Fin nfe → ℝ)
    (piC piL nu : Fin N → Fin nfe → Fin nc → ℝ) :
    DiscreteFESDOCPFeasible hN hnfe hns T M Tfin c f gp gt xBar0 x0 x u lam h piC piL nu =
      (x0 ⟨0, hN⟩ ⟨0, hnfe⟩ = xBar0 ∧
        (∀ (m : Fin N) (hm : 1 ≤ m.val),
          x0 m ⟨0, hnfe⟩ =
            x ⟨m.val - 1, by omega⟩ ⟨nfe - 1, Nat.sub_lt hnfe Nat.one_pos⟩ (lastStage hns)) ∧
        (∀ m : Fin N,
          DiscreteFESDStageFeasible hns T M c f (u m) (h m) (x0 m) (x m) (lam m)
            (piC m) (piL m) (nu m)) ∧
        (∀ m : Fin N, ∑ n : Fin nfe, h m n = Tfin / (N : ℝ)) ∧
        (∀ (m : Fin N) (j : Fin ngp), gp j (x m) (u m) ≤ 0) ∧
        (∀ j : Fin ngt,
          gt j (x ⟨N - 1, Nat.sub_lt hN Nat.one_pos⟩
            ⟨nfe - 1, Nat.sub_lt hnfe Nat.one_pos⟩ (lastStage hns)) ≤ 0)) := by rfl

/-- The sum of all finite-element step sizes across all control intervals of a feasible discrete
FESD optimal control trajectory equals the total time horizon `Tfin`. -/
theorem DiscreteFESDOCPFeasible.sum_steps_eq_horizon {hN : 0 < N} {hnfe : 0 < nfe} {hns : 0 < ns}
    {T : ButcherTableau ns} {M Tfin : ℝ} {c : Fin nc → H → ℝ} {f : H → U → H}
    {gp : Fin ngp → (Fin nfe → Fin ns → H) → U → ℝ} {gt : Fin ngt → H → ℝ} {xBar0 : H}
    {x0 : Fin N → Fin nfe → H} {x : Fin N → Fin nfe → Fin ns → H} {u : Fin N → U}
    {lam : Fin N → Fin nfe → Fin ns → Fin nc → ℝ} {h : Fin N → Fin nfe → ℝ}
    {piC piL nu : Fin N → Fin nfe → Fin nc → ℝ}
    (hocp : DiscreteFESDOCPFeasible hN hnfe hns T M Tfin c f gp gt xBar0 x0 x u lam h piC piL nu) :
    ∑ m : Fin N, ∑ n : Fin nfe, h m n = Tfin := by
  rw [discreteFESDOCPFeasible_def] at hocp
  have hNne : (N : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.pos_iff_ne_zero.mp hN)
  calc
    ∑ m : Fin N, ∑ n : Fin nfe, h m n = ∑ _m : Fin N, (Tfin / (N : ℝ)) :=
      Finset.sum_congr rfl fun m _ ↦ hocp.2.2.2.1 m
    _ = (N : ℝ) * (Tfin / (N : ℝ)) := by simp
    _ = Tfin := mul_div_cancel₀ Tfin hNne

end DirectOCPFESD

end Papers.arxiv_2404_05367
