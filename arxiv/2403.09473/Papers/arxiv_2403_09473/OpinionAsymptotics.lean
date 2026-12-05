module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Anthony Couthures, Thomas Mongaillard,
   Vineeth S. Varma, Samson Lasaulce, Irinel-Constantin Morărescu, "Analysis of a continuous
   opinion and discrete action dynamics model coupled with an external dynamics" (compiled title:
   "Analysis of a continuous opinion and discrete action dynamics model coupled with an external
   observation dynamics"), arXiv:2403.09473v1, https://arxiv.org/abs/2403.09473, DOI:
   https://doi.org/10.23919/ECC64448.2024.10591291. Original paper copyright (c) 2024 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see Section 5 of https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2403_09473.Defs

import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Topology.Order.MonotoneConvergence

/-!
# Coupled CODA and External Observation Dynamics: Opinion Asymptotics

Monotonicity trichotomies and stationary-signal convergence theorems for Section 3.1 of
`arXiv:2403.09473v1` (`main_arxiv.tex`), under standard Lean axioms.

## Main declarations

- **Lemma 1**: `Dynamics.cubicOpinionMap_lt_of_lt`,
  `Dynamics.cubicOpinionMap_gt_of_gt`, `Dynamics.cubicOpinionMap_trichotomy`,
  `Dynamics.cubicOpinionMap_strict_trichotomy`, `Dynamics.effectiveField_mem_Ioo_of_ne`,
  `Dynamics.decoupledOpinion_mem_Ioo`, `Dynamics.coupledOpinion_mem_Ioo`,
  `Dynamics.decoupledOpinion_trichotomy`, `Dynamics.coupledOpinion_trichotomy`,
  `Dynamics.decoupledOpinion_strict_trichotomy_of_ne_zero`,
  `Dynamics.coupledOpinion_strict_trichotomy_of_ne_zero`,
  `Dynamics.decoupledOpinion_strict_trichotomy_zero`,
  `Dynamics.coupledOpinion_strict_trichotomy_zero`, and
  `Dynamics.cubicOpinionMap_strict_trichotomy_zero_counterexample`.
- **Proposition 1 and boundary counterexample**:
  `Dynamics.continuous_cubicOpinionMap`, `Dynamics.natCast_tendsto_imp_eventuallyConstant`,
  `Dynamics.effectiveField_mem_ratAffineSpan`, `Dynamics.decoupledOpinion_tendsto_of_stationary`,
  `Dynamics.coupledOpinion_tendsto_of_stationary`, and
  `Dynamics.proposition_one_boundary_counterexample`.

## Source correspondence

- `main_arxiv.tex` (`arXiv:2403.09473v1`), Section 3.1:
  - Monotonicity trichotomy (`\label{lemma:monotonicity}`, lines 151–176):
    `Dynamics.cubicOpinionMap_trichotomy`, `Dynamics.cubicOpinionMap_strict_trichotomy`,
    `Dynamics.decoupledOpinion_trichotomy`, `Dynamics.coupledOpinion_trichotomy`,
    `Dynamics.decoupledOpinion_strict_trichotomy_of_ne_zero`,
    `Dynamics.coupledOpinion_strict_trichotomy_of_ne_zero`,
    `Dynamics.decoupledOpinion_strict_trichotomy_zero`,
    `Dynamics.coupledOpinion_strict_trichotomy_zero`.
  - Stationary-signal opinion convergence (Proposition 1, lines 181–206):
    `Dynamics.effectiveField_mem_ratAffineSpan`, `Dynamics.decoupledOpinion_tendsto_of_stationary`,
    `Dynamics.coupledOpinion_tendsto_of_stationary`.

## Formalization Notes

- Lemma 1 (`\label{lemma:monotonicity}`, lines 151–164) states strict inequalities for all
  `k : ℕ`, whereas reaching `θ_i(k) = 0` at `k ≥ 1` yields equality `θ_i(k + 1) = f_i(k)`,
  witnessed by `Dynamics.cubicOpinionMap_strict_trichotomy_zero_counterexample`.
- Proposition 1 (lines 181–206) omits the interior persistence condition `θ_i(k) ∈ (-1, 1)`:
  hitting `0` then `f_i(k) = ±1` pins `θ_i` at `±1` even if `f_i(k)` later stabilizes inside
  `(-1, 1)`, witnessed by `Dynamics.proposition_one_boundary_counterexample`. Line 199 also
  misprints `f_i^* ≥ 1` for `f_i^* ≥ -1`. See `README.md#formalization-notes`.
-/

public section

namespace Papers.arxiv_2403_09473

namespace Dynamics

private lemma inDegree_eq_card_filter {V : Type*} [Fintype V]
    (G : Digraph V) [DecidableRel G.Adj] (i : V) :
    G.inDegree i = (Finset.univ.filter fun u ↦ G.Adj u i).card := by
  rw [← card_inNeighborFinset]; congr 1; ext u; simp

private lemma posNeighborCount_eq_card_filter {V : Type*} [Fintype V]
    (G : Digraph V) [DecidableRel G.Adj] (q : V → ℝ) (i : V) :
    posNeighborCount G q i = (Finset.univ.filter fun u ↦ G.Adj u i ∧ q u = 1).card := by
  rw [posNeighborCount_def]; congr 1; ext u; simp

private lemma card_filter_fin2_singleton {p : Fin 2 → Prop} [DecidablePred p] (x : Fin 2)
    (h : ∀ u : Fin 2, p u ↔ u = x) : (Finset.univ.filter p).card = 1 := by
  rw [show Finset.univ.filter p = {x} from by ext u; simp [h], Finset.card_singleton]

private lemma card_filter_fin2_empty {p : Fin 2 → Prop} [DecidablePred p]
    (h : ∀ u : Fin 2, ¬ p u) : (Finset.univ.filter p).card = 0 := by
  rw [Finset.card_eq_zero, Finset.eq_empty_iff_forall_notMem]; intro u hu; simp [h] at hu

section LemmaOneMonotonicity

/-- Lower branch of Lemma 1: if `x ∈ (-1, 1)` and `x < f`, then `x < cubicOpinionMap f x ≤ f`,
with strict upper inequality `cubicOpinionMap f x < f` if and only if `x ≠ 0`. -/
theorem cubicOpinionMap_lt_of_lt {f x : ℝ} (hx : x ∈ Set.Ioo (-1 : ℝ) 1) (hxf : x < f) :
    x < cubicOpinionMap f x ∧ cubicOpinionMap f x ≤ f ∧ (cubicOpinionMap f x < f ↔ x ≠ 0) := by
  have h1x : 0 < 1 - x ^ 2 := by nlinarith [hx.1, hx.2]
  have hfx : 0 < f - x := sub_pos.mpr hxf
  have hlo : x < cubicOpinionMap f x := by
    linarith [show 0 < cubicOpinionMap f x - x by
      rw [cubicOpinionMap_sub_self]; exact mul_pos h1x hfx]
  have hhi : cubicOpinionMap f x ≤ f := by
    linarith [show 0 ≤ f - cubicOpinionMap f x by
      rw [sub_cubicOpinionMap]; exact mul_nonneg (sq_nonneg x) hfx.le]
  refine ⟨hlo, hhi, ⟨fun hlt hx0 ↦ by subst hx0; simp at hlt, fun hx0 ↦ ?_⟩⟩
  linarith [show 0 < f - cubicOpinionMap f x by
    rw [sub_cubicOpinionMap]; exact mul_pos (sq_pos_of_ne_zero hx0) hfx]

/-- Upper branch of Lemma 1: if `x ∈ (-1, 1)` and `f < x`, then `f ≤ cubicOpinionMap f x < x`,
with strict lower inequality `f < cubicOpinionMap f x` if and only if `x ≠ 0`. -/
theorem cubicOpinionMap_gt_of_gt {f x : ℝ} (hx : x ∈ Set.Ioo (-1 : ℝ) 1) (hfx : f < x) :
    f ≤ cubicOpinionMap f x ∧ cubicOpinionMap f x < x ∧ (f < cubicOpinionMap f x ↔ x ≠ 0) := by
  obtain ⟨hlo, hhi, hiff⟩ := cubicOpinionMap_lt_of_lt (f := -f) (x := -x)
    ⟨by linarith [hx.2], by linarith [hx.1]⟩ (by linarith)
  rw [cubicOpinionMap_neg] at hlo hhi hiff
  refine ⟨by linarith, by linarith,
    ⟨fun hlt ↦ neg_ne_zero.mp (hiff.mp (by linarith)), fun hx0 ↦ ?_⟩⟩
  have := hiff.mpr (neg_ne_zero.mpr hx0); linarith

/-- One-step cubic map trichotomy (Lemma 1): for `x ∈ (-1, 1)` and `f : ℝ`, either `x < f`,
`f < x`, or `x = f`, with corresponding monotonicity inequalities. -/
theorem cubicOpinionMap_trichotomy {f x : ℝ} (hx : x ∈ Set.Ioo (-1 : ℝ) 1) :
    (x < f ∧ x < cubicOpinionMap f x ∧ cubicOpinionMap f x ≤ f ∧
      (cubicOpinionMap f x < f ↔ x ≠ 0)) ∨
    (f < x ∧ f ≤ cubicOpinionMap f x ∧ cubicOpinionMap f x < x ∧
      (f < cubicOpinionMap f x ↔ x ≠ 0)) ∨
    (x = f ∧ x = cubicOpinionMap f x ∧ cubicOpinionMap f x = f) := by
  rcases lt_trichotomy x f with hlt | rfl | hgt
  · exact .inl ⟨hlt, cubicOpinionMap_lt_of_lt hx hlt⟩
  · exact .inr (.inr ⟨rfl, (cubicOpinionMap_self x).symm, cubicOpinionMap_self x⟩)
  · exact .inr (.inl ⟨hgt, cubicOpinionMap_gt_of_gt hx hgt⟩)

/-- Strict one-step cubic map trichotomy when `x ∈ (-1, 1) \ {0}`. -/
theorem cubicOpinionMap_strict_trichotomy {f x : ℝ} (hx : x ∈ Set.Ioo (-1 : ℝ) 1)
    (hx0 : x ≠ 0) :
    (x < f ∧ x < cubicOpinionMap f x ∧ cubicOpinionMap f x < f) ∨
    (f < x ∧ f < cubicOpinionMap f x ∧ cubicOpinionMap f x < x) ∨
    (x = f ∧ x = cubicOpinionMap f x ∧ cubicOpinionMap f x = f) := by
  rcases cubicOpinionMap_trichotomy hx with ⟨h1, h2, _, hiff⟩ | ⟨h1, _, h2, hiff⟩ | h
  · exact .inl ⟨h1, h2, hiff.mpr hx0⟩
  · exact .inr (.inl ⟨h1, hiff.mpr hx0, h2⟩)
  · exact .inr (.inr h)

section TrajectoryTrichotomy

variable {V : Type*} [Fintype V]

/-- For `0 < β < 1`, binary in-neighbor actions, and binary `qp`, the effective field lies strictly
inside `(-1, 1)` whenever the neighbor action average differs from `qp`. -/
theorem effectiveField_mem_Ioo_of_ne (G : Digraph V) {β : ℝ} (hβ0 : 0 < β) (hβ1 : β < 1)
    {q : V → ℝ} {qp : ℝ} (i : V) (hqN : ∀ j ∈ inNeighborFinset G i, IsBinaryAction (q j))
    (hqp : IsBinaryAction qp)
    (hne : ((posNeighborCount G q i : ℝ) - (negNeighborCount G q i : ℝ)) /
      (G.inDegree i : ℝ) ≠ qp) :
    effectiveField G β q qp i ∈ Set.Ioo (-1 : ℝ) 1 := by
  rw [effectiveField_def]
  set avg := ((posNeighborCount G q i : ℝ) - (negNeighborCount G q i : ℝ)) / (G.inDegree i : ℝ)
  have hsum : (posNeighborCount G q i : ℝ) + (negNeighborCount G q i : ℝ) = (G.inDegree i : ℝ) :=
    mod_cast posNeighborCount_add_negNeighborCount_eq_inDegree G i hqN
  have havg_Icc : avg ∈ Set.Icc (-1 : ℝ) 1 := by
    by_cases hdeg : (G.inDegree i : ℝ) = 0
    · simp [avg, hdeg]
    · have hdeg_pos : 0 < (G.inDegree i : ℝ) := lt_of_le_of_ne (Nat.cast_nonneg _) (Ne.symm hdeg)
      have hpos_nn : (0 : ℝ) ≤ (posNeighborCount G q i : ℝ) := Nat.cast_nonneg _
      have hneg_nn : (0 : ℝ) ≤ (negNeighborCount G q i : ℝ) := Nat.cast_nonneg _
      exact ⟨(le_div_iff₀ hdeg_pos).mpr (by linarith), (div_le_one hdeg_pos).mpr (by linarith)⟩
  have h1β : 0 < 1 - β := sub_pos.mpr hβ1
  rcases hqp with rfl | rfl
  · have hlt : avg < 1 := lt_of_le_of_ne havg_Icc.2 hne
    have hge : -1 ≤ avg := havg_Icc.1; constructor <;> nlinarith
  · have hgt : -1 < avg := lt_of_le_of_ne havg_Icc.1 (Ne.symm hne)
    have hle : avg ≤ 1 := havg_Icc.2; constructor <;> nlinarith

/-- Invariance of `(-1, 1)` along a decoupled opinion trajectory when each step's effective field
lies in `(-1, 1)`. -/
theorem decoupledOpinion_mem_Ioo (G : Digraph V) (β : ℝ) (qp : ℕ → ℝ) (θ₀ : V → ℝ) {i : V}
    (hdeg : 0 < G.inDegree i) (hθ : θ₀ i ∈ Set.Ioo (-1 : ℝ) 1)
    (hf : ∀ k, decoupledEffectiveField G β qp θ₀ k i ∈ Set.Ioo (-1 : ℝ) 1) (k : ℕ) :
    decoupledOpinion G β qp θ₀ k i ∈ Set.Ioo (-1 : ℝ) 1 := by
  induction k with
  | zero => simpa using hθ
  | succ k ih =>
    rw [decoupledOpinion_succ_eq_cubicOpinionMap G β qp θ₀ k hdeg]
    exact cubicOpinionMap_mem_Ioo_of_abs_lt_one (hf k) ih

/-- Invariance of `(-1, 1)` along a coupled opinion trajectory when each step's effective field
lies in `(-1, 1)`. -/
theorem coupledOpinion_mem_Ioo (G : Digraph V) (β γ emin emax pbar : ℝ) (θ₀ : V → ℝ) (p₀ : ℝ)
    {i : V} (hdeg : 0 < G.inDegree i) (hθ : θ₀ i ∈ Set.Ioo (-1 : ℝ) 1)
    (hf : ∀ k, coupledEffectiveField G β γ emin emax pbar θ₀ p₀ k i ∈ Set.Ioo (-1 : ℝ) 1)
    (k : ℕ) :
    coupledOpinion G β γ emin emax pbar θ₀ p₀ k i ∈ Set.Ioo (-1 : ℝ) 1 := by
  rw [coupledOpinion_eq_decoupledOpinion]
  exact decoupledOpinion_mem_Ioo G β _ θ₀ hdeg hθ
    (fun m ↦ by simpa only [coupledEffectiveField_eq_decoupledEffectiveField] using hf m) k

/-- Trajectory trichotomy (Lemma 1) for the decoupled opinion dynamics when
`θ_i(k) ∈ (-1, 1)`. -/
theorem decoupledOpinion_trichotomy (G : Digraph V) (β : ℝ) (qp : ℕ → ℝ) (θ₀ : V → ℝ) {i : V}
    (hdeg : 0 < G.inDegree i) {k : ℕ}
    (hx : decoupledOpinion G β qp θ₀ k i ∈ Set.Ioo (-1 : ℝ) 1) :
    let x := decoupledOpinion G β qp θ₀ k i
    let x' := decoupledOpinion G β qp θ₀ (k + 1) i
    let f := decoupledEffectiveField G β qp θ₀ k i
    (x < f ∧ x < x' ∧ x' ≤ f ∧ (x' < f ↔ x ≠ 0)) ∨
    (f < x ∧ f ≤ x' ∧ x' < x ∧ (f < x' ↔ x ≠ 0)) ∨ (x = f ∧ x = x' ∧ x' = f) := by
  dsimp only; rw [decoupledOpinion_succ_eq_cubicOpinionMap G β qp θ₀ k hdeg]
  exact cubicOpinionMap_trichotomy hx

/-- Trajectory trichotomy (Lemma 1) for the coupled opinion dynamics when
`θ_i(k) ∈ (-1, 1)`. -/
theorem coupledOpinion_trichotomy (G : Digraph V) (β γ emin emax pbar : ℝ) (θ₀ : V → ℝ) (p₀ : ℝ)
    {i : V} (hdeg : 0 < G.inDegree i) {k : ℕ}
    (hx : coupledOpinion G β γ emin emax pbar θ₀ p₀ k i ∈ Set.Ioo (-1 : ℝ) 1) :
    let x := coupledOpinion G β γ emin emax pbar θ₀ p₀ k i
    let x' := coupledOpinion G β γ emin emax pbar θ₀ p₀ (k + 1) i
    let f := coupledEffectiveField G β γ emin emax pbar θ₀ p₀ k i
    (x < f ∧ x < x' ∧ x' ≤ f ∧ (x' < f ↔ x ≠ 0)) ∨
    (f < x ∧ f ≤ x' ∧ x' < x ∧ (f < x' ↔ x ≠ 0)) ∨ (x = f ∧ x = x' ∧ x' = f) := by
  dsimp only; rw [coupledOpinion_succ_eq_cubicOpinionMap G β γ emin emax pbar θ₀ p₀ k hdeg]
  exact cubicOpinionMap_trichotomy hx

/-- Strict trajectory trichotomy for the decoupled dynamics when `θ_i(k) ∈ (-1, 1) \ {0}`. -/
theorem decoupledOpinion_strict_trichotomy_of_ne_zero (G : Digraph V) (β : ℝ) (qp : ℕ → ℝ)
    (θ₀ : V → ℝ) {i : V} (hdeg : 0 < G.inDegree i) {k : ℕ}
    (hx : decoupledOpinion G β qp θ₀ k i ∈ Set.Ioo (-1 : ℝ) 1)
    (hx0 : decoupledOpinion G β qp θ₀ k i ≠ 0) :
    let x := decoupledOpinion G β qp θ₀ k i
    let x' := decoupledOpinion G β qp θ₀ (k + 1) i
    let f := decoupledEffectiveField G β qp θ₀ k i
    (x < f ∧ x < x' ∧ x' < f) ∨ (f < x ∧ f < x' ∧ x' < x) ∨ (x = f ∧ x = x' ∧ x' = f) := by
  dsimp only; rw [decoupledOpinion_succ_eq_cubicOpinionMap G β qp θ₀ k hdeg]
  exact cubicOpinionMap_strict_trichotomy hx hx0

/-- Strict trajectory trichotomy for the coupled dynamics when `θ_i(k) ∈ (-1, 1) \ {0}`. -/
theorem coupledOpinion_strict_trichotomy_of_ne_zero (G : Digraph V) (β γ emin emax pbar : ℝ)
    (θ₀ : V → ℝ) (p₀ : ℝ) {i : V} (hdeg : 0 < G.inDegree i) {k : ℕ}
    (hx : coupledOpinion G β γ emin emax pbar θ₀ p₀ k i ∈ Set.Ioo (-1 : ℝ) 1)
    (hx0 : coupledOpinion G β γ emin emax pbar θ₀ p₀ k i ≠ 0) :
    let x := coupledOpinion G β γ emin emax pbar θ₀ p₀ k i
    let x' := coupledOpinion G β γ emin emax pbar θ₀ p₀ (k + 1) i
    let f := coupledEffectiveField G β γ emin emax pbar θ₀ p₀ k i
    (x < f ∧ x < x' ∧ x' < f) ∨ (f < x ∧ f < x' ∧ x' < x) ∨ (x = f ∧ x = x' ∧ x' = f) := by
  dsimp only; rw [coupledOpinion_succ_eq_cubicOpinionMap G β γ emin emax pbar θ₀ p₀ k hdeg]
  exact cubicOpinionMap_strict_trichotomy hx hx0

/-- At `k = 0`, Standing Assumption 1 (`IsOffBorderInitial`) ensures strict trichotomy in Lemma 1
for the decoupled dynamics. -/
theorem decoupledOpinion_strict_trichotomy_zero (G : Digraph V) (β : ℝ) (qp : ℕ → ℝ)
    {pbar : ℝ} {θ₀ : V → ℝ} {p₀ : ℝ} (h0 : IsOffBorderInitial pbar θ₀ p₀) {i : V}
    (hdeg : 0 < G.inDegree i) :
    let x := decoupledOpinion G β qp θ₀ 0 i
    let x' := decoupledOpinion G β qp θ₀ 1 i
    let f := decoupledEffectiveField G β qp θ₀ 0 i
    (x < f ∧ x < x' ∧ x' < f) ∨ (f < x ∧ f < x' ∧ x' < x) ∨ (x = f ∧ x = x' ∧ x' = f) :=
  decoupledOpinion_strict_trichotomy_of_ne_zero G β qp θ₀ hdeg
    (by simpa using h0.mem_Ioo i) (by simpa using h0.opinion_ne_zero i)

/-- At `k = 0`, Standing Assumption 1 (`IsOffBorderInitial`) ensures strict trichotomy in Lemma 1
for the coupled dynamics. -/
theorem coupledOpinion_strict_trichotomy_zero (G : Digraph V) (β γ emin emax pbar : ℝ)
    {θ₀ : V → ℝ} {p₀ : ℝ} (h0 : IsOffBorderInitial pbar θ₀ p₀) {i : V}
    (hdeg : 0 < G.inDegree i) :
    let x := coupledOpinion G β γ emin emax pbar θ₀ p₀ 0 i
    let x' := coupledOpinion G β γ emin emax pbar θ₀ p₀ 1 i
    let f := coupledEffectiveField G β γ emin emax pbar θ₀ p₀ 0 i
    (x < f ∧ x < x' ∧ x' < f) ∨ (f < x ∧ f < x' ∧ x' < x) ∨ (x = f ∧ x = x' ∧ x' = f) :=
  coupledOpinion_strict_trichotomy_of_ne_zero G β γ emin emax pbar θ₀ p₀ hdeg
    (by simpa using h0.mem_Ioo i) (by simpa using h0.opinion_ne_zero i)

end TrajectoryTrichotomy

/-- Erratum counterexample for Lemma 1: in the scalar map,
starting from `θ₀ = 1 / 2 ∈ (-1, 1) \ {0}` with `f₀ = -1 / 6` and `f₁ = 1 / 2`, we hit
`θ₁ = cubicOpinionMap f₀ θ₀ = 0 < f₁` yet `θ₂ = cubicOpinionMap f₁ θ₁ = 1 / 2 = f₁`; in the
realized two-agent decoupled trajectory under `IsOffBorderInitial` (with `β = 5 / 12`), the agent
likewise hits `θ₁(1) = 0 < f₁(1) = 1 / 6` and `θ₁(2) = 1 / 6 = f₁(1)`. -/
theorem cubicOpinionMap_strict_trichotomy_zero_counterexample :
    let θ₀ : ℝ := 1 / 2
    let f₀ : ℝ := -1 / 6
    let f₁ : ℝ := 1 / 2
    let θ₁ := cubicOpinionMap f₀ θ₀
    let θ₂ := cubicOpinionMap f₁ θ₁
    θ₀ ∈ Set.Ioo (-1 : ℝ) 1 ∧ θ₀ ≠ 0 ∧ θ₁ = 0 ∧ θ₁ < f₁ ∧ ¬ (θ₂ < f₁) ∧
    ∃ (G : Digraph (Fin 2)) (β : ℝ) (qp : ℕ → ℝ) (θInit : Fin 2 → ℝ) (pbar p₀ : ℝ),
      0 ≤ β ∧ β ≤ 1 ∧ (∀ k, IsBinaryAction (qp k)) ∧ IsOffBorderInitial pbar θInit p₀ ∧
      0 < G.inDegree 1 ∧
      decoupledOpinion G β qp θInit 1 1 = 0 ∧
      decoupledOpinion G β qp θInit 1 1 < decoupledEffectiveField G β qp θInit 1 1 ∧
      ¬ (decoupledOpinion G β qp θInit 2 1 < decoupledEffectiveField G β qp θInit 1 1) := by
  intro θ₀ f₀ f₁ θ₁ θ₂
  have h1 : θ₁ = 0 := by dsimp [θ₁, f₀, θ₀]; rw [cubicOpinionMap_def]; norm_num
  have h2 : ¬ (θ₂ < f₁) := by
    dsimp [θ₂, θ₁, f₁, f₀, θ₀]; rw [cubicOpinionMap_def, cubicOpinionMap_def]; norm_num
  refine ⟨⟨by norm_num [θ₀], by norm_num [θ₀]⟩, by norm_num [θ₀], h1,
    by rw [h1]; norm_num [f₁], h2, ?_⟩
  let G : Digraph (Fin 2) := ⟨fun u v ↦ u ≠ v⟩
  let β : ℝ := 5 / 12
  let qp : ℕ → ℝ := fun k ↦ if k = 0 then 1 else -1
  let θInit : Fin 2 → ℝ := ![(-1 / 2 : ℝ), (1 / 2 : ℝ)]
  have hadj : ∀ u v : Fin 2, G.Adj u v ↔ u ≠ v := fun _ _ ↦ Iff.rfl
  have hcard : ∀ v : Fin 2, G.inDegree v = 1 := fun v ↦ by
    rw [inDegree_eq_card_filter]; fin_cases v <;> decide
  refine ⟨G, β, qp, θInit, 0, 1, by norm_num [β], by norm_num [β],
    fun k ↦ by dsimp [qp]; split_ifs <;> simp,
    isOffBorderInitial_iff.mpr
      ⟨fun i ↦ by fin_cases i <;> constructor <;> norm_num [θInit], by norm_num⟩,
    by rw [hcard 1]; omega, ?_⟩
  have hq0_0 : decoupledAction G β qp θInit 0 0 = -1 := by
    rw [decoupledAction_zero, initOpinionAction_of_neg (by norm_num [θInit])]
  have hq0_1 : decoupledAction G β qp θInit 0 1 = 1 := by
    rw [decoupledAction_zero, initOpinionAction_of_pos (by norm_num [θInit])]
  have hpos0_1 : posNeighborCount G (decoupledAction G β qp θInit 0) 1 = 0 := by
    rw [posNeighborCount_eq_card_filter]; exact card_filter_fin2_empty fun u ↦ by
      simp only [hadj]; fin_cases u <;> simp [hq0_0]; norm_num
  have hpos0_0 : posNeighborCount G (decoupledAction G β qp θInit 0) 0 = 1 := by
    rw [posNeighborCount_eq_card_filter]; exact card_filter_fin2_singleton 1 fun u ↦ by
      simp only [hadj]; fin_cases u <;> simp [hq0_0, hq0_1]
  have hf0_1 : decoupledEffectiveField G β qp θInit 0 1 = -1 / 6 := by
    rw [decoupledEffectiveField_eq, effectiveField_eq_two_mul_posNeighborCount G β (qp 0) 1
      (fun j _ ↦ isBinaryAction_decoupledAction G β qp θInit 0 j), hpos0_1, hcard 1]
    dsimp [β, qp]; norm_num
  have hf0_0 : decoupledEffectiveField G β qp θInit 0 0 = 1 := by
    rw [decoupledEffectiveField_eq, effectiveField_eq_two_mul_posNeighborCount G β (qp 0) 0
      (fun j _ ↦ isBinaryAction_decoupledAction G β qp θInit 0 j), hpos0_0, hcard 0]
    dsimp [β, qp]; norm_num
  have hθ1_1 : decoupledOpinion G β qp θInit 1 1 = 0 := by
    rw [decoupledOpinion_succ_eq_cubicOpinionMap G β qp θInit 0 (by rw [hcard 1]; omega),
      hf0_1, decoupledOpinion_zero]; exact h1
  have hθ1_0 : decoupledOpinion G β qp θInit 1 0 = 5 / 8 := by
    rw [decoupledOpinion_succ_eq_cubicOpinionMap G β qp θInit 0 (by rw [hcard 0]; omega),
      hf0_0, decoupledOpinion_zero]
    change cubicOpinionMap 1 (-1 / 2) = 5 / 8; rw [cubicOpinionMap_def]; norm_num
  have hq1_0 : decoupledAction G β qp θInit 1 0 = 1 :=
    decoupledAction_eq_one_of_pos (by linarith [hθ1_0])
  have hpos1_1 : posNeighborCount G (decoupledAction G β qp θInit 1) 1 = 1 := by
    rw [posNeighborCount_eq_card_filter]; exact card_filter_fin2_singleton 0 fun u ↦ by
      simp only [hadj]; fin_cases u
      · change (0 : Fin 2) ≠ 1 ∧ decoupledAction G β qp θInit 1 0 = 1 ↔ (0 : Fin 2) = 0
        rw [hq1_0]; norm_num
      · change (1 : Fin 2) ≠ 1 ∧ decoupledAction G β qp θInit 1 1 = 1 ↔ (1 : Fin 2) = 0; norm_num
  have hf1_1 : decoupledEffectiveField G β qp θInit 1 1 = 1 / 6 := by
    rw [decoupledEffectiveField_eq, effectiveField_eq_two_mul_posNeighborCount G β (qp 1) 1
      (fun j _ ↦ isBinaryAction_decoupledAction G β qp θInit 1 j), hpos1_1, hcard 1]
    dsimp [β, qp]; norm_num
  have hθ2_1 : decoupledOpinion G β qp θInit 2 1 = 1 / 6 := by
    rw [decoupledOpinion_succ_eq_cubicOpinionMap G β qp θInit 1 (by rw [hcard 1]; omega),
      hf1_1, hθ1_1]; simp
  exact ⟨hθ1_1, by rw [hθ1_1, hf1_1]; norm_num, by rw [hθ2_1, hf1_1]; norm_num⟩

end LemmaOneMonotonicity

section PropositionOneConvergence

variable {V : Type*} [Fintype V]

/-- Rational-affine membership of any steady-state effective target field in `ℚ + β ℚ`. -/
theorem effectiveField_mem_ratAffineSpan (G : Digraph V) (β : ℝ) (i : V)
    (nPos : ℕ) {qp : ℝ} (hqp : IsBinaryAction qp) :
    ∃ a b : ℚ,
      (1 - β) * ((2 * (nPos : ℝ) - (G.inDegree i : ℝ)) / (G.inDegree i : ℝ)) + β * qp =
        (a : ℝ) + β * (b : ℝ) := by
  let a : ℚ := (2 * (nPos : ℚ) - (G.inDegree i : ℚ)) / (G.inDegree i : ℚ)
  have ha : ((2 * (nPos : ℝ) - (G.inDegree i : ℝ)) / (G.inDegree i : ℝ)) = (a : ℝ) := by
    dsimp [a]; push_cast; rfl
  rcases hqp with rfl | rfl
  · refine ⟨a, 1 - a, ?_⟩; rw [ha]; push_cast; ring
  · refine ⟨a, -1 - a, ?_⟩; rw [ha]; push_cast; ring

/-- Continuity of `cubicOpinionMap f` for any target field `f : ℝ`. -/
theorem continuous_cubicOpinionMap (f : ℝ) : Continuous (cubicOpinionMap f) := by
  rw [show cubicOpinionMap f = fun x ↦ x + (1 - x ^ 2) * (f - x) from
    funext fun x ↦ cubicOpinionMap_def f x]; fun_prop

/-- Any `ℕ`-valued sequence whose real coercion converges is eventually constant. -/
theorem natCast_tendsto_imp_eventuallyConstant {u : ℕ → ℕ} {L : ℝ}
    (h : Filter.Tendsto (fun k ↦ (u k : ℝ)) Filter.atTop (nhds L)) :
    ∃ n : ℕ, IsEventuallyConstant u n ∧ L = (n : ℝ) := by
  obtain ⟨K, hK⟩ := Metric.tendsto_atTop.mp h (1 / 2) (by norm_num)
  have heq_of_ge : ∀ k ≥ K, u k = u K := fun k hk ↦ by
    have hk_dist : |(u k : ℝ) - L| < 1 / 2 := by simpa [Real.dist_eq] using hK k hk
    have hK_dist : |(u K : ℝ) - L| < 1 / 2 := by simpa [Real.dist_eq] using hK K le_rfl
    have habs : |(u k : ℝ) - (u K : ℝ)| < 1 := by
      calc |(u k : ℝ) - (u K : ℝ)| = |((u k : ℝ) - L) - ((u K : ℝ) - L)| := by ring_nf
        _ ≤ |(u k : ℝ) - L| + |(u K : ℝ) - L| := abs_sub _ _
        _ < 1 / 2 + 1 / 2 := add_lt_add hk_dist hK_dist
        _ = 1 := by norm_num
    rw [abs_lt] at habs
    exact le_antisymm
      (Nat.lt_succ_iff.mp (by exact_mod_cast (by linarith [habs.2] : (u k : ℝ) < (u K : ℝ) + 1)))
      (Nat.lt_succ_iff.mp (by exact_mod_cast (by linarith [habs.1] : (u K : ℝ) < (u k : ℝ) + 1)))
  exact ⟨u K, isEventuallyConstant_iff_exists_forall_ge.mpr ⟨K, heq_of_ge⟩,
    tendsto_nhds_unique (h.congr' (Filter.eventually_atTop.mpr
      ⟨K, fun k hk ↦ congrArg Nat.cast (heq_of_ge k hk)⟩)) tendsto_const_nhds⟩

private lemma tendsto_cubicOpinionMap_iterate_of_lt {f : ℝ} (hf : f ∈ Set.Icc (-1 : ℝ) 1)
    {x : ℕ → ℝ} (hx0 : x 0 ∈ Set.Ioo (-1 : ℝ) 1)
    (hstep : ∀ k, x (k + 1) = cubicOpinionMap f (x k)) (hlt0 : x 0 < f) :
    Filter.Tendsto x Filter.atTop (nhds f) := by
  have hx1_gt : x 0 < x 1 := by rw [hstep 0]; exact (cubicOpinionMap_lt_of_lt hx0 hlt0).1
  have hle : ∀ k, x 0 ≤ x k ∧ x k ≤ f ∧ x k ≤ x (k + 1) := fun k ↦ by
    induction k with
    | zero => exact ⟨le_rfl, hlt0.le, hx1_gt.le⟩
    | succ k ih =>
      have hk1_ge : x 0 ≤ x (k + 1) := ih.1.trans ih.2.2
      have hk1_le : x (k + 1) ≤ f := by
        rcases lt_or_eq_of_le ih.2.1 with hlt | heq
        · rw [hstep k]
          exact (cubicOpinionMap_lt_of_lt ⟨hx0.1.trans_le ih.1, hlt.trans_le hf.2⟩ hlt).2.1
        · rw [hstep k, heq, cubicOpinionMap_self]
      refine ⟨hk1_ge, hk1_le, ?_⟩
      rcases lt_or_eq_of_le hk1_le with hlt | heq
      · rw [hstep (k + 1)]
        exact (cubicOpinionMap_lt_of_lt ⟨hx0.1.trans_le hk1_ge, hlt.trans_le hf.2⟩ hlt).1.le
      · rw [hstep (k + 1), heq, cubicOpinionMap_self]
  have hbdd : BddAbove (Set.range x) := ⟨f, by rintro _ ⟨k, rfl⟩; exact (hle k).2.1⟩
  set L := ⨆ k, x k
  have hL : Filter.Tendsto x Filter.atTop (nhds L) :=
    tendsto_atTop_ciSup (monotone_nat_of_le_succ fun k ↦ (hle k).2.2) hbdd
  have hL_le : L ≤ f := ciSup_le fun k ↦ (hle k).2.1
  have hL_gt : x 0 < L := lt_of_lt_of_le hx1_gt (le_ciSup hbdd 1)
  have hdiff_lim :
      Filter.Tendsto (fun k ↦ (1 - (x k) ^ 2) * (f - x k)) Filter.atTop (nhds (L - L)) := by
    rw [show (fun k ↦ (1 - (x k) ^ 2) * (f - x k)) = (fun k ↦ x (k + 1) - x k) from
      funext fun k ↦ by rw [hstep k, cubicOpinionMap_sub_self]]
    exact (hL.comp (Filter.tendsto_add_atTop_nat 1)).sub hL
  have hprod : (1 - L ^ 2) * (f - L) = 0 := by
    have huniq := tendsto_nhds_unique
      ((tendsto_const_nhds.sub (hL.pow 2)).mul (tendsto_const_nhds.sub hL)) hdiff_lim
    linarith
  have hLf : L = f := by
    rcases mul_eq_zero.mp hprod with h1 | h2
    · rcases mul_eq_zero.mp (by linarith : (1 - L) * (1 + L) = 0) with h1L | h2L
      · linarith [hf.2]
      · exfalso; linarith [hx0.1]
    · linarith
  rwa [hLf] at hL

private lemma tendsto_cubicOpinionMap_iterate {f : ℝ} (hf : f ∈ Set.Icc (-1 : ℝ) 1)
    {x : ℕ → ℝ} (hx0 : x 0 ∈ Set.Ioo (-1 : ℝ) 1)
    (hstep : ∀ k, x (k + 1) = cubicOpinionMap f (x k)) :
    Filter.Tendsto x Filter.atTop (nhds f) := by
  rcases lt_trichotomy (x 0) f with hlt | rfl | hgt
  · exact tendsto_cubicOpinionMap_iterate_of_lt hf hx0 hstep hlt
  · rw [show x = fun _ ↦ x 0 from funext fun k ↦ by
      induction k with | zero => rfl | succ k ih => rw [hstep k, ih, cubicOpinionMap_self]]
    exact tendsto_const_nhds
  · have hlim := tendsto_cubicOpinionMap_iterate_of_lt (f := -f) (x := fun k ↦ -x k)
      ⟨by linarith [hf.2], by linarith [hf.1]⟩ ⟨by linarith [hx0.2], by linarith [hx0.1]⟩
      (fun k ↦ by rw [hstep k, cubicOpinionMap_neg]) (by linarith)
    simpa using hlim.neg

/-- Proposition 1 (decoupled dynamics): for `0 ≤ β ≤ 1`, if `(q_p(k))` and `(n_i^+(k))` are
eventually constant with limits `q_p^*` and `n_i^{+*}` and `θ_i(k) ∈ (-1, 1)` for all `k`, then
`θ_i(k)` converges to `θ_i^* = (1 - β)(2 n_i^{+*} - n_i)/n_i + β q_p^* ∈ ℚ + β ℚ`. -/
theorem decoupledOpinion_tendsto_of_stationary (G : Digraph V) {β : ℝ} (hβ0 : 0 ≤ β)
    (hβ1 : β ≤ 1) {qp : ℕ → ℝ} (hqpBin : ∀ k, IsBinaryAction (qp k)) {θ₀ : V → ℝ} {i : V}
    (hdeg : 0 < G.inDegree i) (hθ : ∀ k, decoupledOpinion G β qp θ₀ k i ∈ Set.Ioo (-1 : ℝ) 1)
    {qpStar : ℝ} {nPosStar : ℕ} (hqp : IsEventuallyConstant qp qpStar)
    (hnPos : IsEventuallyConstant
      (fun k ↦ posNeighborCount G (decoupledAction G β qp θ₀ k) i) nPosStar) :
    let θStar :=
      (1 - β) * ((2 * (nPosStar : ℝ) - (G.inDegree i : ℝ)) / (G.inDegree i : ℝ)) + β * qpStar
    Filter.Tendsto (fun k ↦ decoupledOpinion G β qp θ₀ k i) Filter.atTop (nhds θStar) ∧
      ∃ a b : ℚ, θStar = (a : ℝ) + β * (b : ℝ) := by
  dsimp only
  obtain ⟨K₁, hK₁⟩ := isEventuallyConstant_iff_exists_forall_ge.mp hqp
  obtain ⟨K₂, hK₂⟩ := isEventuallyConstant_iff_exists_forall_ge.mp hnPos
  set K := max K₁ K₂
  have hqpStarBin : IsBinaryAction qpStar := by rw [← hK₁ K (le_max_left _ _)]; exact hqpBin K
  set θStar :=
    (1 - β) * ((2 * (nPosStar : ℝ) - (G.inDegree i : ℝ)) / (G.inDegree i : ℝ)) + β * qpStar
  have hf_const : ∀ k ≥ K, decoupledEffectiveField G β qp θ₀ k i = θStar := fun k hk ↦ by
    rw [decoupledEffectiveField_eq, effectiveField_eq_two_mul_posNeighborCount G β (qp k) i
      (fun j _ ↦ isBinaryAction_decoupledAction G β qp θ₀ k j),
      hK₂ k (le_trans (le_max_right _ _) hk), hK₁ k (le_trans (le_max_left _ _) hk)]
  have hθStar_mem : θStar ∈ Set.Icc (-1 : ℝ) 1 := by
    rw [← hf_const K le_rfl, decoupledEffectiveField_eq]
    exact effectiveField_mem_Icc G hβ0 hβ1 i
      (fun j _ ↦ isBinaryAction_decoupledAction G β qp θ₀ K j) (hqpBin K)
  have hshift : Filter.Tendsto (fun m ↦ decoupledOpinion G β qp θ₀ (m + K) i)
      Filter.atTop (nhds θStar) :=
    tendsto_cubicOpinionMap_iterate hθStar_mem (by simpa using hθ K) fun m ↦ by
      rw [Nat.succ_add, decoupledOpinion_succ_eq_cubicOpinionMap G β qp θ₀ (m + K) hdeg,
        hf_const (m + K) (Nat.le_add_left K m)]
  rw [← Filter.tendsto_add_atTop_iff_nat K]
  exact ⟨hshift, effectiveField_mem_ratAffineSpan G β i nPosStar hqpStarBin⟩

/-- Proposition 1 (coupled dynamics): for `0 ≤ β ≤ 1`, if `(q_p(k))` and `(n_i^+(k))` are
eventually constant with limits `q_p^*` and `n_i^{+*}` and `θ_i(k) ∈ (-1, 1)` for all `k`, then
`θ_i(k)` converges to `θ_i^* = (1 - β)(2 n_i^{+*} - n_i)/n_i + β q_p^* ∈ ℚ + β ℚ`. -/
theorem coupledOpinion_tendsto_of_stationary (G : Digraph V) {β : ℝ} (hβ0 : 0 ≤ β)
    (hβ1 : β ≤ 1) (γ emin emax pbar : ℝ) {θ₀ : V → ℝ} (p₀ : ℝ) {i : V}
    (hdeg : 0 < G.inDegree i)
    (hθ : ∀ k, coupledOpinion G β γ emin emax pbar θ₀ p₀ k i ∈ Set.Ioo (-1 : ℝ) 1)
    {qpStar : ℝ} {nPosStar : ℕ}
    (hqp : IsEventuallyConstant (coupledEnvAction G β γ emin emax pbar θ₀ p₀) qpStar)
    (hnPos : IsEventuallyConstant
      (fun k ↦ posNeighborCount G (coupledAction G β γ emin emax pbar θ₀ p₀ k) i) nPosStar) :
    let θStar :=
      (1 - β) * ((2 * (nPosStar : ℝ) - (G.inDegree i : ℝ)) / (G.inDegree i : ℝ)) + β * qpStar
    Filter.Tendsto (fun k ↦ coupledOpinion G β γ emin emax pbar θ₀ p₀ k i)
      Filter.atTop (nhds θStar) ∧ ∃ a b : ℚ, θStar = (a : ℝ) + β * (b : ℝ) := by
  simpa only [coupledOpinion_eq_decoupledOpinion, coupledAction_eq_decoupledAction] using
    decoupledOpinion_tendsto_of_stationary G hβ0 hβ1
      (isBinaryAction_coupledEnvAction G β γ emin emax pbar θ₀ p₀) hdeg
      (fun k ↦ by simpa only [coupledOpinion_eq_decoupledOpinion] using hθ k) hqp
      (by simpa only [coupledAction_eq_decoupledAction] using hnPos)

/-- Coupled boundary counterexample for Lemma 1 and Proposition 1: on the complete loopless digraph
on `Fin 2` with `β = 5 / 12`, `γ = 1 / 2`, `emin = 0`, `emax = 1`, `pbar = 3 / 2`,
`θ₀ = ![-1 / 2, 1 / 2]`, `p₀ = 0`, Standing Assumption 1 (`IsOffBorderInitial`) holds, yet
`θ₁(1) = 0`, `θ₁(2) = 1 ∉ (-1, 1)`, and for all `k ≥ 2`, `θ₁(k) = 1`, `n₁^+(k) = 1`, and
`q_p(k) = -1`, so `θ₁(k)` converges to `1` rather than the stationary target `1 / 6`. -/
theorem proposition_one_boundary_counterexample :
    let G : Digraph (Fin 2) := ⟨fun u v ↦ u ≠ v⟩
    let β : ℝ := 5 / 12
    let γ : ℝ := 1 / 2
    let emin : ℝ := 0
    let emax : ℝ := 1
    let pbar : ℝ := 3 / 2
    let θ₀ : Fin 2 → ℝ := ![(-1 / 2 : ℝ), (1 / 2 : ℝ)]
    let p₀ : ℝ := 0
    G.IsLoopless ∧ G.IsSymmetric ∧ (∀ i : Fin 2, 0 < G.inDegree i) ∧
      IsOffBorderInitial pbar θ₀ p₀ ∧ 0 < β ∧ β < 1 ∧ 0 < γ ∧ γ < 1 ∧ emin ≤ emax ∧
      coupledOpinion G β γ emin emax pbar θ₀ p₀ 1 1 = 0 ∧
      coupledOpinion G β γ emin emax pbar θ₀ p₀ 2 1 = 1 ∧
      IsEventuallyConstant (coupledEnvAction G β γ emin emax pbar θ₀ p₀) (-1) ∧
      IsEventuallyConstant
        (fun k ↦ posNeighborCount G (coupledAction G β γ emin emax pbar θ₀ p₀ k) 1) 1 ∧
      (∀ k ≥ 2, coupledOpinion G β γ emin emax pbar θ₀ p₀ k 1 = 1) ∧
      ¬ Filter.Tendsto (fun k ↦ coupledOpinion G β γ emin emax pbar θ₀ p₀ k 1) Filter.atTop
        (nhds ((1 - β) * ((2 * (1 : ℝ) - (G.inDegree 1 : ℝ)) / (G.inDegree 1 : ℝ)) +
          β * (-1))) := by
  classical
  intro G β γ emin emax pbar θ₀ p₀
  have hl : G.IsLoopless := fun _ h ↦ h rfl
  have hs : G.IsSymmetric := fun _ _ h ↦ h.symm
  have hd : ∀ i : Fin 2, G.inDegree i = 1 := fun i ↦ by
    rw [← card_inNeighborFinset, Finset.card_eq_one]
    fin_cases i
    · refine ⟨1, Finset.eq_singleton_iff_unique_mem.mpr ⟨mem_inNeighborFinset.mpr (by simp [G]),
        fun u hu ↦ by rw [mem_inNeighborFinset] at hu; fin_cases u <;> simp_all [G]⟩⟩
    · refine ⟨0, Finset.eq_singleton_iff_unique_mem.mpr ⟨mem_inNeighborFinset.mpr (by simp [G]),
        fun u hu ↦ by rw [mem_inNeighborFinset] at hu; fin_cases u <;> simp_all [G]⟩⟩
  have hdeg : ∀ i : Fin 2, 0 < G.inDegree i := fun i ↦ by rw [hd i]; omega
  have hoff : IsOffBorderInitial pbar θ₀ p₀ := isOffBorderInitial_iff.mpr
    ⟨fun i ↦ by fin_cases i <;> constructor <;> norm_num [θ₀], by norm_num [p₀, pbar]⟩
  have hq0_0 : coupledAction G β γ emin emax pbar θ₀ p₀ 0 0 = -1 := by
    rw [coupledAction_zero]; exact initOpinionAction_of_neg (by norm_num [θ₀])
  have hq0_1 : coupledAction G β γ emin emax pbar θ₀ p₀ 0 1 = 1 := by
    rw [coupledAction_zero]; exact initOpinionAction_of_pos (by norm_num [θ₀])
  have hqp0 : coupledEnvAction G β γ emin emax pbar θ₀ p₀ 0 = 1 := by
    rw [coupledEnvAction_zero]; exact initEnvAction_of_lt (by norm_num [p₀, pbar])
  have hpos0_0 : posNeighborCount G (coupledAction G β γ emin emax pbar θ₀ p₀ 0) 0 = 1 := by
    rw [posNeighborCount_def, Finset.card_eq_one]
    refine ⟨1, Finset.eq_singleton_iff_unique_mem.mpr
      ⟨mem_posNeighborFinset.mpr ⟨by simp [G], hq0_1⟩, fun u hu ↦ ?_⟩⟩
    rw [mem_posNeighborFinset] at hu; fin_cases u <;> simp_all [G]
  have hpos0_1 : posNeighborCount G (coupledAction G β γ emin emax pbar θ₀ p₀ 0) 1 = 0 := by
    rw [posNeighborCount_def, Finset.card_eq_zero, Finset.eq_empty_iff_forall_notMem]
    intro u hu; rw [mem_posNeighborFinset] at hu
    fin_cases u
    · have h0 := hu.2; change coupledAction G β γ emin emax pbar θ₀ p₀ 0 0 = 1 at h0
      linarith [hq0_0]
    · simp [G] at hu
  have hf0_0 : coupledEffectiveField G β γ emin emax pbar θ₀ p₀ 0 0 = 1 := by
    rw [coupledEffectiveField_eq, effectiveField_eq_two_mul_posNeighborCount G β _ 0
      (fun j _ ↦ isBinaryAction_coupledAction G β γ emin emax pbar θ₀ p₀ 0 j), hpos0_0, hd 0,
      hqp0]; dsimp [β]; norm_num
  have hf0_1 : coupledEffectiveField G β γ emin emax pbar θ₀ p₀ 0 1 = -1 / 6 := by
    rw [coupledEffectiveField_eq, effectiveField_eq_two_mul_posNeighborCount G β _ 1
      (fun j _ ↦ isBinaryAction_coupledAction G β γ emin emax pbar θ₀ p₀ 0 j), hpos0_1, hd 1,
      hqp0]; dsimp [β]; norm_num
  have hθ1_0 : coupledOpinion G β γ emin emax pbar θ₀ p₀ 1 0 = 5 / 8 := by
    rw [coupledOpinion_succ_eq_cubicOpinionMap G β γ emin emax pbar θ₀ p₀ 0 (hdeg 0),
      hf0_0, coupledOpinion_zero]
    change cubicOpinionMap 1 (-1 / 2) = 5 / 8; rw [cubicOpinionMap_def]; norm_num
  have hθ1_1 : coupledOpinion G β γ emin emax pbar θ₀ p₀ 1 1 = 0 := by
    rw [coupledOpinion_succ_eq_cubicOpinionMap G β γ emin emax pbar θ₀ p₀ 0 (hdeg 1),
      hf0_1, coupledOpinion_zero]
    change cubicOpinionMap (-1 / 6) (1 / 2) = 0; rw [cubicOpinionMap_def]; norm_num
  have hq1_0 : coupledAction G β γ emin emax pbar θ₀ p₀ 1 0 = 1 :=
    coupledAction_eq_one_of_pos (by rw [hθ1_0]; norm_num)
  have hq1_1 : coupledAction G β γ emin emax pbar θ₀ p₀ 1 1 = 1 := by
    rw [coupledAction_succ, hθ1_1, opinionActionStep_zero, hq0_1]
  have hp1 : coupledPollution G β γ emin emax pbar θ₀ p₀ 1 = 1 := by
    rw [coupledPollution_succ, pollutionStep_def, coupledPollution_zero, Fin.sum_univ_two,
      hq0_0, hq0_1, agentEmission_neg_one, agentEmission_one]
    dsimp [p₀, γ, emin, emax]; norm_num
  have hqp1 : coupledEnvAction G β γ emin emax pbar θ₀ p₀ 1 = 1 :=
    coupledEnvAction_eq_one_of_lt (by rw [hp1]; dsimp [pbar]; norm_num)
  have hpos1_1 : posNeighborCount G (coupledAction G β γ emin emax pbar θ₀ p₀ 1) 1 = 1 := by
    rw [posNeighborCount_def, Finset.card_eq_one]
    refine ⟨0, Finset.eq_singleton_iff_unique_mem.mpr
      ⟨mem_posNeighborFinset.mpr ⟨by simp [G], hq1_0⟩, fun u hu ↦ ?_⟩⟩
    rw [mem_posNeighborFinset] at hu; fin_cases u <;> simp_all [G]
  have hf1_1 : coupledEffectiveField G β γ emin emax pbar θ₀ p₀ 1 1 = 1 := by
    rw [coupledEffectiveField_eq, effectiveField_eq_two_mul_posNeighborCount G β _ 1
      (fun j _ ↦ isBinaryAction_coupledAction G β γ emin emax pbar θ₀ p₀ 1 j), hpos1_1, hd 1,
      hqp1]; dsimp [β]; norm_num
  have hθ2_1 : coupledOpinion G β γ emin emax pbar θ₀ p₀ 2 1 = 1 := by
    rw [coupledOpinion_succ_eq_cubicOpinionMap G β γ emin emax pbar θ₀ p₀ 1 (hdeg 1),
      hf1_1, hθ1_1, cubicOpinionMap_zero_right]
  have hpos1_0 : posNeighborCount G (coupledAction G β γ emin emax pbar θ₀ p₀ 1) 0 = 1 := by
    rw [posNeighborCount_def, Finset.card_eq_one]
    refine ⟨1, Finset.eq_singleton_iff_unique_mem.mpr
      ⟨mem_posNeighborFinset.mpr ⟨by simp [G], hq1_1⟩, fun u hu ↦ ?_⟩⟩
    rw [mem_posNeighborFinset] at hu; fin_cases u <;> simp_all [G]
  have hf1_0 : coupledEffectiveField G β γ emin emax pbar θ₀ p₀ 1 0 = 1 := by
    rw [coupledEffectiveField_eq, effectiveField_eq_two_mul_posNeighborCount G β _ 0
      (fun j _ ↦ isBinaryAction_coupledAction G β γ emin emax pbar θ₀ p₀ 1 j), hpos1_0, hd 0,
      hqp1]; dsimp [β]; norm_num
  have hθ2_0 : coupledOpinion G β γ emin emax pbar θ₀ p₀ 2 0 ∈ Set.Ico (1 / 6 : ℝ) 1 := by
    rw [coupledOpinion_succ_eq_cubicOpinionMap G β γ emin emax pbar θ₀ p₀ 1 (hdeg 0),
      hf1_0, hθ1_0, cubicOpinionMap_def]
    constructor <;> norm_num
  have hp2 : coupledPollution G β γ emin emax pbar θ₀ p₀ 2 = 5 / 2 := by
    rw [coupledPollution_succ, pollutionStep_def, hp1, Fin.sum_univ_two, hq1_0, hq1_1,
      agentEmission_one]; dsimp [γ, emin, emax]; norm_num
  have htail : ∀ m : ℕ,
      coupledOpinion G β γ emin emax pbar θ₀ p₀ (2 + m) 1 = 1 ∧
      coupledAction G β γ emin emax pbar θ₀ p₀ (2 + m) 1 = 1 ∧
      coupledOpinion G β γ emin emax pbar θ₀ p₀ (2 + m) 0 ∈ Set.Ico (1 / 6 : ℝ) 1 ∧
      coupledAction G β γ emin emax pbar θ₀ p₀ (2 + m) 0 = 1 ∧
      pbar < coupledPollution G β γ emin emax pbar θ₀ p₀ (2 + m) ∧
      coupledEnvAction G β γ emin emax pbar θ₀ p₀ (2 + m) = -1 := by
    intro m; induction m with
    | zero =>
      have hq2_1 : coupledAction G β γ emin emax pbar θ₀ p₀ 2 1 = 1 :=
        coupledAction_eq_one_of_pos (by rw [hθ2_1]; norm_num)
      have hq2_0 : coupledAction G β γ emin emax pbar θ₀ p₀ 2 0 = 1 :=
        coupledAction_eq_one_of_pos (by linarith [hθ2_0.1])
      have hp2_gt : pbar < coupledPollution G β γ emin emax pbar θ₀ p₀ 2 := by
        rw [hp2]; dsimp [pbar]; norm_num
      exact ⟨hθ2_1, hq2_1, hθ2_0, hq2_0, hp2_gt, coupledEnvAction_eq_neg_one_of_gt hp2_gt⟩
    | succ m ih =>
      obtain ⟨ihθ1, ihq1, ihθ0, ihq0, ihp, ihqp⟩ := ih
      have hst : 2 + (m + 1) = (2 + m) + 1 := by omega
      have hθ1' : coupledOpinion G β γ emin emax pbar θ₀ p₀ (2 + (m + 1)) 1 = 1 := by
        rw [hst, coupledOpinion_succ, opinionStep_of_eq_one G β _ _ ihθ1]
      have hq1' : coupledAction G β γ emin emax pbar θ₀ p₀ (2 + (m + 1)) 1 = 1 :=
        coupledAction_eq_one_of_pos (by rw [hθ1']; norm_num)
      have hpos0 : posNeighborCount G (coupledAction G β γ emin emax pbar θ₀ p₀ (2 + m)) 0 = 1 := by
        rw [posNeighborCount_def, Finset.card_eq_one]
        refine ⟨1, Finset.eq_singleton_iff_unique_mem.mpr
          ⟨mem_posNeighborFinset.mpr ⟨by simp [G], ihq1⟩, fun u hu ↦ ?_⟩⟩
        rw [mem_posNeighborFinset] at hu; fin_cases u <;> simp_all [G]
      have hf0 : coupledEffectiveField G β γ emin emax pbar θ₀ p₀ (2 + m) 0 = 1 / 6 := by
        rw [coupledEffectiveField_eq, effectiveField_eq_two_mul_posNeighborCount G β _ 0
          (fun j _ ↦ isBinaryAction_coupledAction G β γ emin emax pbar θ₀ p₀ (2 + m) j),
          hpos0, hd 0, ihqp]; dsimp [β]; norm_num
      have hθ0' :
          coupledOpinion G β γ emin emax pbar θ₀ p₀ (2 + (m + 1)) 0 ∈ Set.Ico (1 / 6 : ℝ) 1 := by
        rw [hst, coupledOpinion_succ_eq_cubicOpinionMap G β γ emin emax pbar θ₀ p₀ (2 + m)
          (hdeg 0), hf0]
        set x := coupledOpinion G β γ emin emax pbar θ₀ p₀ (2 + m) 0
        have hlo : 1 / 6 ≤ cubicOpinionMap (1 / 6) x := by
          linarith [show 1 / 6 - cubicOpinionMap (1 / 6) x ≤ 0 by
            rw [sub_cubicOpinionMap]; exact mul_nonpos_of_nonneg_of_nonpos (sq_nonneg x)
              (by linarith [ihθ0.1])]
        have hhi : cubicOpinionMap (1 / 6) x < 1 := by
          have h1x : 0 ≤ 1 - x ^ 2 := by nlinarith [ihθ0.1, ihθ0.2]
          have hstep : cubicOpinionMap (1 / 6) x - x ≤ 0 := by
            rw [cubicOpinionMap_sub_self]
            exact mul_nonpos_of_nonneg_of_nonpos h1x (by linarith [ihθ0.1])
          linarith [ihθ0.2]
        exact ⟨hlo, hhi⟩
      have hq0' : coupledAction G β γ emin emax pbar θ₀ p₀ (2 + (m + 1)) 0 = 1 :=
        coupledAction_eq_one_of_pos (by linarith [hθ0'.1])
      have hp' : pbar < coupledPollution G β γ emin emax pbar θ₀ p₀ (2 + (m + 1)) := by
        rw [hst, coupledPollution_succ, pollutionStep_def, Fin.sum_univ_two, ihq0, ihq1,
          agentEmission_one]
        dsimp [γ, emax, pbar] at ihp ⊢; linarith
      exact ⟨hθ1', hq1', hθ0', hq0', hp', coupledEnvAction_eq_neg_one_of_gt hp'⟩
  have hqp_ev : IsEventuallyConstant (coupledEnvAction G β γ emin emax pbar θ₀ p₀) (-1) :=
    isEventuallyConstant_iff_exists_forall_ge.mpr ⟨2, fun k hk ↦ by
      obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le hk; exact (htail m).2.2.2.2.2⟩
  have hpos_ev : IsEventuallyConstant
      (fun k ↦ posNeighborCount G (coupledAction G β γ emin emax pbar θ₀ p₀ k) 1) 1 := by
    rw [isEventuallyConstant_iff_exists_forall_ge]
    refine ⟨1, fun k hk ↦ ?_⟩
    have hq0k : coupledAction G β γ emin emax pbar θ₀ p₀ k 0 = 1 := by
      rcases eq_or_lt_of_le hk with rfl | hgt
      · exact hq1_0
      · obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le (Nat.succ_le_of_lt hgt)
        exact (htail m).2.2.2.1
    rw [posNeighborCount_def, Finset.card_eq_one]
    refine ⟨0, Finset.eq_singleton_iff_unique_mem.mpr
      ⟨mem_posNeighborFinset.mpr ⟨by simp [G], hq0k⟩, fun u hu ↦ ?_⟩⟩
    rw [mem_posNeighborFinset] at hu; fin_cases u <;> simp_all [G]
  have hθ_ge2 : ∀ k ≥ 2, coupledOpinion G β γ emin emax pbar θ₀ p₀ k 1 = 1 := fun k hk ↦ by
    obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le hk; exact (htail m).1
  refine ⟨hl, hs, hdeg, hoff, by norm_num [β], by norm_num [β], by norm_num [γ], by norm_num [γ],
    by norm_num [emin, emax], hθ1_1, hθ2_1, hqp_ev, hpos_ev, hθ_ge2, ?_⟩
  intro hlim
  have hlim1 : Filter.Tendsto (fun k ↦ coupledOpinion G β γ emin emax pbar θ₀ p₀ k 1)
      Filter.atTop (nhds 1) :=
    tendsto_const_nhds.congr' (Filter.eventually_atTop.mpr ⟨2, fun k hk ↦ (hθ_ge2 k hk).symm⟩)
  have heq := tendsto_nhds_unique hlim1 hlim
  rw [hd 1] at heq; dsimp [β] at heq; norm_num at heq

end PropositionOneConvergence

end Dynamics

end Papers.arxiv_2403_09473
