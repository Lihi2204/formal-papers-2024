module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Elisabeth Halser, Elisabeth Finhold, Neele
   Leithäuser, Jan Schwientek, Katrin Teichert, Karl-Heinz Küfer, "Multicriteria Adjustable
   Robustness", arXiv:2406.07959, https://arxiv.org/abs/2406.07959. Original paper copyright (c)
   2024 the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2406_07959.MaroEfficiency

import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith

/-!
# Three-Stage Set-Optimization Efficiency (SMARO) and Separation Figures (Section 3)

Formalization of the three-stage set-optimization formulation `(SMARO)` (`\eqref{SMARO}`), the
continuous wait-and-see illustration of Figure 1, the separation
counterexamples of Figure 2, and the source-discrepancy
witnesses for Remark 9 and Lemma 10 in Section 3 of *Multicriteria Adjustable Robustness*
(`arXiv:2406.07959v1`, Halser et al.).

## Main declarations

- **Three-stage `(SMARO)` formulation**: `smaroStage1`, `smaroStage2`, `smaroFront`,
  `IsSmaroEfficient`, `smaroStage1_eq_maroInnerFront`, `isSmaroEfficient_iff_exists`.
- **Figure 1 continuous-recourse witness**: `fig1S`, `fig1U`, `fig1Y`,
  `fig1F`, `maroInnerFront_fig1_ssubset_image`, `isStrictlyHighlyMaroEfficient_fig1S`.
- **Source-discrepancy witnesses (Remark 9 & Lemma 10)**: `remark9_arg_order_counterexample`,
  `remark9_upper_image_counterexample`, `lemma10_scalarMin_forward_counterexample`.
- **Figure 2 separation witnesses**:
  `fig2Left_multiScenario_not_smaro`, `fig2Right_smaro_not_multiScenario`.

## Source correspondence

Anchored to `paper.tex` (`arXiv:2406.07959v1`, Section 3):
- Figure 1 (`\label{visualization}`, `lines 372–395`): `fig1S`, `fig1U`, `fig1Y`, `fig1F`,
  `maroInnerFront_fig1_ssubset_image`, `isStrictlyHighlyMaroEfficient_fig1S`.
- Remark 9 (`lines 434–444`) & Lemma 10 (`lines 446–462`): `remark9_arg_order_counterexample`,
  `remark9_upper_image_counterexample`, `lemma10_scalarMin_forward_counterexample`.
- `\eqref{SMARO}` (`lines 467–471`): `smaroStage1`, `smaroStage2`, `smaroFront`,
  `IsSmaroEfficient`.
- Figure 2 (`\label{Paretofrontandcounterexample}`, `lines 475–507`):
  `fig2Left_multiScenario_not_smaro`, `fig2Right_smaro_not_multiScenario`.
-/

@[expose] public section

namespace Papers.arxiv_2406_07959

open Multiobjective

/-! ### Equation (SMARO): Three-stage set-optimization efficiency -/

section Smaro

variable {X Ω W ι : Type*}

/-- Stage 1 of `(SMARO)`: minimizing nondominated set `paretoSet (f x u '' Y x u) id`. -/
def smaroStage1 (Y : X → Ω → Set W) (f : X → Ω → W → ι → ℝ) (x : X) (u : Ω) : Set (ι → ℝ) :=
  paretoSet (f x u '' Y x u) id

theorem smaroStage1_def (Y : X → Ω → Set W) (f : X → Ω → W → ι → ℝ) (x : X) (u : Ω) :
    smaroStage1 Y f x u = paretoSet (f x u '' Y x u) id := rfl

@[simp, grind =]
theorem smaroStage1_eq_maroInnerFront (Y : X → Ω → Set W) (f : X → Ω → W → ι → ℝ) (x : X)
    (u : Ω) : smaroStage1 Y f x u = maroInnerFront Y f x u := by
  ext z
  simp only [smaroStage1_def, maroInnerFront_apply, mem_paretoSet_iff, mem_paretoFront_iff,
    isEfficient_iff, Set.mem_image, id_eq, forall_exists_index, and_imp]
  exact ⟨by rintro ⟨⟨y, hy, rfl⟩, hmin⟩; exact ⟨y, ⟨hy, fun y' hy' ↦ hmin _ y' hy' rfl⟩, rfl⟩,
    by rintro ⟨y, ⟨hy, hmin⟩, rfl⟩; exact ⟨⟨y, hy, rfl⟩, by rintro _ y' hy' rfl; exact hmin y' hy'⟩⟩

/-- Stage 2 of `(SMARO)`: maximizing nondominated set
`maxNondominatedSet (⋃ u ∈ U, smaroStage1 Y f x u) id`. -/
def smaroStage2 (U : Set Ω) (Y : X → Ω → Set W) (f : X → Ω → W → ι → ℝ) (x : X) :
    Set (ι → ℝ) := maxNondominatedSet (⋃ u ∈ U, smaroStage1 Y f x u) id

theorem smaroStage2_def (U : Set Ω) (Y : X → Ω → Set W) (f : X → Ω → W → ι → ℝ) (x : X) :
    smaroStage2 U Y f x = maxNondominatedSet (⋃ u ∈ U, smaroStage1 Y f x u) id := rfl

@[simp, grind =]
theorem mem_smaroStage2_iff {U : Set Ω} {Y : X → Ω → Set W} {f : X → Ω → W → ι → ℝ} {x : X}
    {z : ι → ℝ} :
    z ∈ smaroStage2 U Y f x ↔
      z ∈ (⋃ u ∈ U, smaroStage1 Y f x u) ∧
        ∀ w ∈ (⋃ u ∈ U, smaroStage1 Y f x u), z ≤ w → w = z := mem_maxNondominatedSet_id_iff

/-- Stage 3 of `(SMARO)`: minimizing nondominated front
`paretoSet (⋃ x ∈ S, smaroStage2 U Y f x) id`. -/
def smaroFront (S : Set X) (U : Set Ω) (Y : X → Ω → Set W) (f : X → Ω → W → ι → ℝ) :
    Set (ι → ℝ) := paretoSet (⋃ x ∈ S, smaroStage2 U Y f x) id

theorem smaroFront_def (S : Set X) (U : Set Ω) (Y : X → Ω → Set W) (f : X → Ω → W → ι → ℝ) :
    smaroFront S U Y f = paretoSet (⋃ x ∈ S, smaroStage2 U Y f x) id := rfl

@[simp, grind =]
theorem mem_smaroFront_iff {S : Set X} {U : Set Ω} {Y : X → Ω → Set W}
    {f : X → Ω → W → ι → ℝ} {z : ι → ℝ} :
    z ∈ smaroFront S U Y f ↔
      z ∈ (⋃ x ∈ S, smaroStage2 U Y f x) ∧ ∀ w ∈ (⋃ x ∈ S, smaroStage2 U Y f x), ¬ w < z := by
  simp only [smaroFront_def, mem_paretoSet_iff, isEfficient_iff, id_eq]

/-- `x` is efficient for `(SMARO)` if `x ∈ S` and `smaroStage2 U Y f x` meets
`smaroFront S U Y f`. -/
def IsSmaroEfficient (S : Set X) (U : Set Ω) (Y : X → Ω → Set W) (f : X → Ω → W → ι → ℝ)
    (x : X) : Prop := x ∈ S ∧ (smaroStage2 U Y f x ∩ smaroFront S U Y f).Nonempty

theorem isSmaroEfficient_def (S : Set X) (U : Set Ω) (Y : X → Ω → Set W)
    (f : X → Ω → W → ι → ℝ) (x : X) :
    IsSmaroEfficient S U Y f x = (x ∈ S ∧ (smaroStage2 U Y f x ∩ smaroFront S U Y f).Nonempty) :=
  rfl

@[simp, grind =]
theorem isSmaroEfficient_iff {S : Set X} {U : Set Ω} {Y : X → Ω → Set W}
    {f : X → Ω → W → ι → ℝ} {x : X} :
    IsSmaroEfficient S U Y f x ↔
      x ∈ S ∧ (smaroStage2 U Y f x ∩ smaroFront S U Y f).Nonempty := Iff.rfl

/-- Explicit quantifier characterization of `IsSmaroEfficient`. -/
theorem isSmaroEfficient_iff_exists {S : Set X} {U : Set Ω} {Y : X → Ω → Set W}
    {f : X → Ω → W → ι → ℝ} {x : X} :
    IsSmaroEfficient S U Y f x ↔
      x ∈ S ∧ ∃ z ∈ smaroStage2 U Y f x, ∀ x' ∈ S, ∀ w ∈ smaroStage2 U Y f x', ¬ w < z := by
  refine and_congr_right fun hx ↦ ⟨?_, ?_⟩
  · rintro ⟨z, hz2, hzf⟩
    exact ⟨z, hz2, fun x' hx' w hw ↦ (mem_smaroFront_iff.mp hzf).2 w (Set.mem_biUnion hx' hw)⟩
  · rintro ⟨z, hz2, hmin⟩
    refine ⟨z, hz2, mem_smaroFront_iff.mpr ⟨Set.mem_biUnion hx hz2, fun w hw ↦ ?_⟩⟩
    obtain ⟨x', hx', hw2⟩ := Set.mem_iUnion₂.mp hw
    exact hmin x' hx' w hw2

end Smaro

/-! ### Figure 1 continuous-recourse witness -/

section Figure1

/-- Two-decision feasible set `{0, 1} ⊆ ℝ` for Figure 1. -/
def fig1S : Set ℝ := {0, 1}

theorem fig1S_def : fig1S = {0, 1} := rfl

/-- Two-scenario uncertainty set `{0, 1} ⊆ ℝ` for Figure 1. -/
def fig1U : Set ℝ := {0, 1}

theorem fig1U_def : fig1U = {0, 1} := rfl

/-- Continuous square wait-and-see feasible set `[0, 1] ×ˢ [0, 1]` for Figure 1. -/
def fig1Y (_ _ : ℝ) : Set (ℝ × ℝ) := Set.Icc 0 1 ×ˢ Set.Icc 0 1

theorem fig1Y_def (x u : ℝ) : fig1Y x u = Set.Icc 0 1 ×ˢ Set.Icc 0 1 := rfl

/-- Globally continuous bi-objective map matching Figure 1: lower-left
hyperbolic Pareto arcs `20 / (t + 1.5) - 1 + u` on `[0.5, 6.5]` (`x = 0`) and
`10 / (s + 1.5) + 1.5 + u` on `[0.5, 8.5]` (`x = 1`), spanning the shaded regions for `y.2 > 0`. -/
noncomputable def fig1F (x u : ℝ) (y : ℝ × ℝ) : Fin 2 → ℝ :=
  let t : ℝ := 1 / 2 + 6 * y.1
  let s : ℝ := 1 / 2 + 8 * y.1
  let g0 : Fin 2 → ℝ :=
    (1 - y.2) • ![t, 20 / max (t + 3 / 2) 1 - 1 + u] + y.2 • ![5, 6 + u]
  let g1 : Fin 2 → ℝ :=
    (1 - y.2) • ![s, 10 / max (s + 3 / 2) 1 + 3 / 2 + u] + y.2 • ![6, 8 + u]
  (1 - x) • g0 + x • g1

theorem fig1F_def (x u : ℝ) (y : ℝ × ℝ) :
    fig1F x u y =
      let t : ℝ := 1 / 2 + 6 * y.1
      let s : ℝ := 1 / 2 + 8 * y.1
      let g0 : Fin 2 → ℝ :=
        (1 - y.2) • ![t, 20 / max (t + 3 / 2) 1 - 1 + u] + y.2 • ![5, 6 + u]
      let g1 : Fin 2 → ℝ :=
        (1 - y.2) • ![s, 10 / max (s + 3 / 2) 1 + 3 / 2 + u] + y.2 • ![6, 8 + u]
      (1 - x) • g0 + x • g1 := rfl

private lemma fig1F_zero_bot {y₁ : ℝ} (hy₁ : 0 ≤ y₁) (u : ℝ) :
    fig1F 0 u (y₁, 0) = ![1 / 2 + 6 * y₁, 20 / (2 + 6 * y₁) - 1 + u] := by
  have hmax : max (1 / 2 + 6 * y₁ + 3 / 2) 1 = 2 + 6 * y₁ :=
    (max_eq_left (by linarith)).trans (by ring)
  ext i; fin_cases i
  · simp [fig1F_def]
  · dsimp [fig1F_def]; rw [hmax]; ring

private lemma fig1F_one_bot {y₁ : ℝ} (hy₁ : 0 ≤ y₁) (u : ℝ) :
    fig1F 1 u (y₁, 0) = ![1 / 2 + 8 * y₁, 10 / (2 + 8 * y₁) + 3 / 2 + u] := by
  have hmax : max (1 / 2 + 8 * y₁ + 3 / 2) 1 = 2 + 8 * y₁ :=
    (max_eq_left (by linarith)).trans (by ring)
  ext i; fin_cases i
  · simp [fig1F_def]
  · dsimp [fig1F_def]; rw [hmax]; ring

private lemma fig1F_zero_ge {u : ℝ} {y : ℝ × ℝ} (hy : y ∈ fig1Y 0 u) :
    1 / 2 ≤ fig1F 0 u y 0 ∧ 3 / 2 + u ≤ fig1F 0 u y 1 := by
  rw [fig1Y_def] at hy
  have hy₁ : 0 ≤ 6 * y.1 := by linarith [hy.1.1]
  have hy₁_le : 6 * y.1 ≤ 6 := by linarith [hy.1.2]
  have hmax : max (1 / 2 + 6 * y.1 + 3 / 2) 1 = 2 + 6 * y.1 :=
    (max_eq_left (by linarith)).trans (by ring)
  have hdiv : 5 / 2 ≤ 20 / (2 + 6 * y.1) := by
    rw [le_div_iff₀ (by linarith)]; linarith
  simp only [fig1F_def, hmax, sub_zero, one_smul, zero_smul, add_zero, Pi.add_apply,
    Pi.smul_apply, smul_eq_mul, Matrix.cons_val_zero, Matrix.cons_val_one]
  constructor
  · nlinarith [hy.2.1, hy.2.2]
  · nlinarith [hy.2.1, hy.2.2]

private lemma fig1F_one_ge {u : ℝ} {y : ℝ × ℝ} (hy : y ∈ fig1Y 1 u) :
    1 / 2 ≤ fig1F 1 u y 0 ∧ 5 / 2 + u ≤ fig1F 1 u y 1 := by
  rw [fig1Y_def] at hy
  have hy₁ : 0 ≤ 8 * y.1 := by linarith [hy.1.1]
  have hy₁_le : 8 * y.1 ≤ 8 := by linarith [hy.1.2]
  have hmax : max (1 / 2 + 8 * y.1 + 3 / 2) 1 = 2 + 8 * y.1 :=
    (max_eq_left (by linarith)).trans (by ring)
  have hdiv : 1 ≤ 10 / (2 + 8 * y.1) := by
    rw [le_div_iff₀ (by linarith)]; linarith
  simp only [fig1F_def, hmax, sub_self, zero_smul, one_smul, zero_add, Pi.add_apply,
    Pi.smul_apply, smul_eq_mul, Matrix.cons_val_zero, Matrix.cons_val_one]
  constructor
  · nlinarith [hy.2.1, hy.2.2]
  · nlinarith [hy.2.1, hy.2.2]

/-- In Figure 1, the inner wait-and-see Pareto front `maroInnerFront`
at `(0, 0)` is a strict subset of the unreduced wait-and-see objective image `maroInnerImage`. -/
theorem maroInnerFront_fig1_ssubset_image :
    maroInnerFront fig1Y fig1F 0 0 ⊂ maroInnerImage fig1Y fig1F 0 0 := by
  refine ⟨maroInnerFront_subset_maroInnerImage fig1Y fig1F 0 0, fun hsub ↦ ?_⟩
  have htop : fig1F 0 0 (0, 1) ∈ maroInnerImage fig1Y fig1F 0 0 :=
    ⟨(0, 1), ⟨⟨le_rfl, zero_le_one⟩, ⟨zero_le_one, le_rfl⟩⟩, rfl⟩
  obtain ⟨y, hy, heq⟩ := (mem_paretoFront_iff.mp (hsub htop))
  refine hy.2 (1 / 2, 0) ⟨⟨by norm_num, by norm_num⟩, ⟨le_rfl, zero_le_one⟩⟩ ?_
  have hmid := fig1F_zero_bot (by norm_num : (0 : ℝ) ≤ 1 / 2) 0
  have h01 : fig1F 0 0 (0, 1) = ![5, 6] := by
    ext i; fin_cases i <;> simp [fig1F_def]
  rw [heq, hmid, h01, Pi.lt_def, Pi.le_def]
  exact ⟨fun i ↦ by fin_cases i <;> norm_num, 0, by norm_num⟩

private lemma fig1F_one_eq (x : ℝ) (y : ℝ × ℝ) :
    fig1F x 1 y = fig1F x 0 y + ![0, 1] := by
  ext i; fin_cases i
  · simp [fig1F_def]
  · dsimp [fig1F_def]; ring

private lemma add_mem_maroInnerFront_fig1_one {x : ℝ} {z : Fin 2 → ℝ}
    (hz : z ∈ maroInnerFront fig1Y fig1F x 0) :
    z + ![0, 1] ∈ maroInnerFront fig1Y fig1F x 1 := by
  obtain ⟨y, ⟨hy, hmin⟩, rfl⟩ := hz
  refine ⟨y, ⟨hy, fun y' hy' hlt ↦ ?_⟩, fig1F_one_eq x y⟩
  rw [fig1F_one_eq, fig1F_one_eq, add_lt_add_iff_right] at hlt
  exact hmin y' hy' hlt

private lemma exists_mem_maroInnerFront_fig1_zero {x : ℝ} {z' : Fin 2 → ℝ}
    (hz' : z' ∈ maroInnerFront fig1Y fig1F x 1) :
    ∃ z ∈ maroInnerFront fig1Y fig1F x 0, z' = z + ![0, 1] := by
  obtain ⟨y, ⟨hy, hmin⟩, rfl⟩ := hz'
  refine ⟨fig1F x 0 y, ⟨y, ⟨hy, fun y' hy' hlt ↦ hmin y' hy' ?_⟩, rfl⟩, fig1F_one_eq x y⟩
  rwa [fig1F_one_eq, fig1F_one_eq, add_lt_add_iff_right]

private lemma not_upper_fig1_one {x₁ x₂ : ℝ}
    (hnot : ¬ SetOrderSpec.upper.le (maroInnerFront fig1Y fig1F x₁ 0)
      (maroInnerFront fig1Y fig1F x₂ 0)) :
    ¬ SetOrderSpec.upper.le (maroInnerFront fig1Y fig1F x₁ 1)
      (maroInnerFront fig1Y fig1F x₂ 1) := by
  rw [SetOrderSpec.le_upper] at hnot ⊢
  intro hup; apply hnot; intro a ha
  obtain ⟨b', hb', hle⟩ := hup (a + ![0, 1]) (add_mem_maroInnerFront_fig1_one ha)
  obtain ⟨b, hb, rfl⟩ := exists_mem_maroInnerFront_fig1_zero hb'
  exact ⟨b, hb, (add_le_add_iff_right _).mp hle⟩

private lemma not_lower_fig1_one {x₁ x₂ : ℝ}
    (hnot : ¬ SetOrderSpec.lower.le (maroInnerFront fig1Y fig1F x₁ 0)
      (maroInnerFront fig1Y fig1F x₂ 0)) :
    ¬ SetOrderSpec.lower.le (maroInnerFront fig1Y fig1F x₁ 1)
      (maroInnerFront fig1Y fig1F x₂ 1) := by
  rw [SetOrderSpec.le_lower] at hnot ⊢
  intro hlow; apply hnot; intro b hb
  obtain ⟨a', ha', hle⟩ := hlow (b + ![0, 1]) (add_mem_maroInnerFront_fig1_one hb)
  obtain ⟨a, ha, rfl⟩ := exists_mem_maroInnerFront_fig1_zero ha'
  exact ⟨a, ha, (add_le_add_iff_right _).mp hle⟩

/-- In Figure 1, the inner Pareto fronts of `x₁ = 0` and `x₂ = 1` cross,
so both `0` and `1` are strictly highly (and strictly multi-scenario) MARO-efficient under
`SetOrderSpec.upper` and `SetOrderSpec.lower`. -/
theorem isStrictlyHighlyMaroEfficient_fig1S :
    IsStrictlyHighlyMaroEfficient .upper fig1S fig1U fig1Y fig1F 0 ∧
      IsStrictlyHighlyMaroEfficient .upper fig1S fig1U fig1Y fig1F 1 ∧
      IsStrictlyHighlyMaroEfficient .lower fig1S fig1U fig1Y fig1F 0 ∧
      IsStrictlyHighlyMaroEfficient .lower fig1S fig1U fig1Y fig1F 1 := by
  have heff_00 : fig1F 0 0 (0, 0) ∈ maroInnerFront fig1Y fig1F 0 0 := by
    refine ⟨(0, 0), ⟨⟨⟨le_rfl, zero_le_one⟩, ⟨le_rfl, zero_le_one⟩⟩, fun y hy hlt ↦ ?_⟩, rfl⟩
    have h0 := (fig1F_zero_ge hy).1
    rw [fig1F_zero_bot le_rfl 0] at hlt
    obtain ⟨hle, i, hi⟩ := Pi.lt_def.mp hlt
    fin_cases i
    · simp at hi; linarith
    · have hle0 := hle 0; norm_num at hle0
      have hy0 : fig1F 0 0 y 0 = 1 / 2 := le_antisymm hle0 h0
      simp only [fig1F_def, sub_zero, one_smul, zero_smul, add_zero, Pi.add_apply,
        Pi.smul_apply, smul_eq_mul, Matrix.cons_val_zero] at hy0
      rw [fig1Y_def] at hy
      have hy2 : y.2 = 0 := by nlinarith [hy.1.1, hy.2.1, hy.2.2]
      have hy1 : y.1 = 0 := by nlinarith [hy.1.1, hy.2.1, hy2]
      have heq_y : y = (0, 0) := Prod.ext hy1 hy2
      rw [heq_y, fig1F_zero_bot le_rfl 0] at hlt; exact lt_irrefl _ hlt
  have heff_01 : fig1F 0 0 (1, 0) ∈ maroInnerFront fig1Y fig1F 0 0 := by
    refine ⟨(1, 0), ⟨⟨⟨zero_le_one, le_rfl⟩, ⟨le_rfl, zero_le_one⟩⟩, fun y hy hlt ↦ ?_⟩, rfl⟩
    have h1 := (fig1F_zero_ge hy).2
    rw [fig1F_zero_bot zero_le_one 0] at hlt
    obtain ⟨hle, i, hi⟩ := Pi.lt_def.mp hlt
    fin_cases i
    · have hi0 : fig1F 0 0 y 0 < 13 / 2 := by
        have h := hi; norm_num at h; exact h
      have hle1 := hle 1; norm_num at hle1
      have hy1_eq : fig1F 0 0 y 1 = 3 / 2 := le_antisymm hle1 (by linarith)
      rw [fig1Y_def] at hy
      have hmax : max (1 / 2 + 6 * y.1 + 3 / 2) 1 = 2 + 6 * y.1 :=
        (max_eq_left (by linarith [hy.1.1])).trans (by ring)
      simp only [fig1F_def, hmax, sub_zero, one_smul, zero_smul, add_zero, Pi.add_apply,
        Pi.smul_apply, smul_eq_mul, Matrix.cons_val_zero, Matrix.cons_val_one] at hi0 hy1_eq
      have hdiv : 5 / 2 ≤ 20 / (2 + 6 * y.1) := by
        rw [le_div_iff₀ (by linarith [hy.1.1])]; linarith [hy.1.2]
      have hy2 : y.2 = 0 := by nlinarith [hy.2.1, hy.2.2]
      rw [hy2] at hy1_eq hi0
      have hdiv_eq : 20 / (2 + 6 * y.1) = 5 / 2 := by linarith
      rw [div_eq_iff (by linarith [hy.1.1])] at hdiv_eq
      linarith
    · simp at hi; norm_num at hi; linarith
  have heff_10 : fig1F 1 0 (0, 0) ∈ maroInnerFront fig1Y fig1F 1 0 := by
    refine ⟨(0, 0), ⟨⟨⟨le_rfl, zero_le_one⟩, ⟨le_rfl, zero_le_one⟩⟩, fun y hy hlt ↦ ?_⟩, rfl⟩
    have h0 := (fig1F_one_ge hy).1
    rw [fig1F_one_bot le_rfl 0] at hlt
    obtain ⟨hle, i, hi⟩ := Pi.lt_def.mp hlt
    fin_cases i
    · simp at hi; linarith
    · have hle0 := hle 0; norm_num at hle0
      have hy0 : fig1F 1 0 y 0 = 1 / 2 := le_antisymm hle0 h0
      simp only [fig1F_def, sub_self, zero_smul, one_smul, zero_add, Pi.add_apply,
        Pi.smul_apply, smul_eq_mul, Matrix.cons_val_zero] at hy0
      rw [fig1Y_def] at hy
      have hy2 : y.2 = 0 := by nlinarith [hy.1.1, hy.2.1, hy.2.2]
      have hy1 : y.1 = 0 := by nlinarith [hy.1.1, hy.2.1, hy2]
      have heq_y : y = (0, 0) := Prod.ext hy1 hy2
      rw [heq_y, fig1F_one_bot le_rfl 0] at hlt; exact lt_irrefl _ hlt
  have heff_11 : fig1F 1 0 (1, 0) ∈ maroInnerFront fig1Y fig1F 1 0 := by
    refine ⟨(1, 0), ⟨⟨⟨zero_le_one, le_rfl⟩, ⟨le_rfl, zero_le_one⟩⟩, fun y hy hlt ↦ ?_⟩, rfl⟩
    rw [fig1F_one_bot zero_le_one 0] at hlt
    obtain ⟨hle, i, hi⟩ := Pi.lt_def.mp hlt
    fin_cases i
    · have hi0 : fig1F 1 0 y 0 < 17 / 2 := by
        have h := hi; norm_num at h; exact h
      have hle1 := hle 1; norm_num at hle1
      rw [fig1Y_def] at hy
      have hmax : max (1 / 2 + 8 * y.1 + 3 / 2) 1 = 2 + 8 * y.1 :=
        (max_eq_left (by linarith [hy.1.1])).trans (by ring)
      simp only [fig1F_def, hmax, sub_self, zero_smul, one_smul, zero_add, Pi.add_apply,
        Pi.smul_apply, smul_eq_mul, Matrix.cons_val_zero, Matrix.cons_val_one] at hi0 hle1
      have hdiv : 1 ≤ 10 / (2 + 8 * y.1) := by
        rw [le_div_iff₀ (by linarith [hy.1.1])]; linarith [hy.1.2]
      have hy2 : y.2 = 0 := by nlinarith [hy.2.1, hy.2.2]
      rw [hy2] at hle1 hi0
      have hdiv_eq : 10 / (2 + 8 * y.1) = 1 := by linarith
      rw [div_eq_iff (by linarith [hy.1.1])] at hdiv_eq
      linarith
    · simp at hi; norm_num at hi
      have h1 := (fig1F_one_ge hy).2; linarith
  have hnot_up_10 : ¬ SetOrderSpec.upper.le (maroInnerFront fig1Y fig1F 1 0)
      (maroInnerFront fig1Y fig1F 0 0) := by
    rw [SetOrderSpec.le_upper]; intro hup
    obtain ⟨b, hb, hle⟩ := hup (fig1F 1 0 (1, 0)) heff_11
    obtain ⟨y, hy, rfl⟩ := paretoFront_subset_image _ _ hb
    have h0 := hle 0; rw [fig1F_one_bot zero_le_one 0] at h0
    simp only [Matrix.cons_val_zero] at h0
    rw [fig1Y_def] at hy
    have hmax : max (1 / 2 + 6 * y.1 + 3 / 2) 1 = 2 + 6 * y.1 :=
      (max_eq_left (by linarith [hy.1.1])).trans (by ring)
    simp only [fig1F_def, hmax, sub_zero, one_smul, zero_smul, add_zero, Pi.add_apply,
      Pi.smul_apply, smul_eq_mul, Matrix.cons_val_zero] at h0
    nlinarith [hy.1.1, hy.1.2, hy.2.1, hy.2.2]
  have hnot_up_01 : ¬ SetOrderSpec.upper.le (maroInnerFront fig1Y fig1F 0 0)
      (maroInnerFront fig1Y fig1F 1 0) := by
    rw [SetOrderSpec.le_upper]; intro hup
    obtain ⟨b, hb, hle⟩ := hup (fig1F 0 0 (0, 0)) heff_00
    obtain ⟨y, hy, rfl⟩ := paretoFront_subset_image _ _ hb
    have h1 := hle 1; rw [fig1F_zero_bot le_rfl 0] at h1
    simp only [Matrix.cons_val_one] at h1; norm_num at h1
    rw [fig1Y_def] at hy
    have hmax : max (1 / 2 + 8 * y.1 + 3 / 2) 1 = 2 + 8 * y.1 :=
      (max_eq_left (by linarith [hy.1.1])).trans (by ring)
    have hdiv : 10 / (2 + 8 * y.1) ≤ 5 := by
      rw [div_le_iff₀ (by linarith [hy.1.1])]; linarith [hy.1.1]
    simp only [fig1F_def, hmax, sub_self, zero_smul, one_smul, zero_add, Pi.add_apply,
      Pi.smul_apply, smul_eq_mul, Matrix.cons_val_one, Matrix.cons_val_fin_one] at h1
    nlinarith [hy.2.1, hy.2.2]
  have hnot_low_10 : ¬ SetOrderSpec.lower.le (maroInnerFront fig1Y fig1F 1 0)
      (maroInnerFront fig1Y fig1F 0 0) := by
    rw [SetOrderSpec.le_lower]; intro hlow
    obtain ⟨a, ha, hle⟩ := hlow (fig1F 0 0 (1, 0)) heff_01
    obtain ⟨y, hy, rfl⟩ := paretoFront_subset_image _ _ ha
    have h1 := hle 1; rw [fig1F_zero_bot zero_le_one 0] at h1
    simp only [Matrix.cons_val_one] at h1; norm_num at h1
    have hge := (fig1F_one_ge hy).2; linarith
  have hnot_low_01 : ¬ SetOrderSpec.lower.le (maroInnerFront fig1Y fig1F 0 0)
      (maroInnerFront fig1Y fig1F 1 0) := by
    rw [SetOrderSpec.le_lower]; intro hlow
    obtain ⟨a, ha, hle⟩ := hlow (fig1F 1 0 (0, 0)) heff_10
    obtain ⟨y, hy, rfl⟩ := paretoFront_subset_image _ _ ha
    have h0 := hle 0; have h1 := hle 1
    rw [fig1F_one_bot le_rfl 0] at h0 h1
    norm_num at h0 h1
    have hy0 : fig1F 0 0 y 0 = 1 / 2 := le_antisymm h0 (fig1F_zero_ge hy).1
    rw [fig1Y_def] at hy
    have hmax : max (1 / 2 + 6 * y.1 + 3 / 2) 1 = 2 + 6 * y.1 :=
      (max_eq_left (by linarith [hy.1.1])).trans (by ring)
    simp only [fig1F_def, hmax, sub_zero, one_smul, zero_smul, add_zero, Pi.add_apply,
      Pi.smul_apply, smul_eq_mul, Matrix.cons_val_zero, Matrix.cons_val_one] at hy0 h1
    have hy2 : y.2 = 0 := by nlinarith [hy.1.1, hy.2.1, hy.2.2]
    have hy1 : y.1 = 0 := by nlinarith [hy.1.1, hy.2.1, hy2]
    rw [hy1, hy2] at h1; norm_num at h1
  refine ⟨⟨by simp [fig1S_def], ?_⟩, ⟨by simp [fig1S_def], ?_⟩,
    ⟨by simp [fig1S_def], ?_⟩, ⟨by simp [fig1S_def], ?_⟩⟩
  · rintro u hu x' (rfl | rfl) hne hle
    · exact hne rfl
    · rcases hu with rfl | rfl
      · exact hnot_up_10 hle
      · exact not_upper_fig1_one hnot_up_10 hle
  · rintro u hu x' (rfl | rfl) hne hle
    · rcases hu with rfl | rfl
      · exact hnot_up_01 hle
      · exact not_upper_fig1_one hnot_up_01 hle
    · exact hne rfl
  · rintro u hu x' (rfl | rfl) hne hle
    · exact hne rfl
    · rcases hu with rfl | rfl
      · exact hnot_low_10 hle
      · exact not_lower_fig1_one hnot_low_10 hle
  · rintro u hu x' (rfl | rfl) hne hle
    · rcases hu with rfl | rfl
      · exact hnot_low_01 hle
      · exact not_lower_fig1_one hnot_low_01 hle
    · exact hne rfl

end Figure1

/-! ### Source discrepancies and Figure 2 separation witnesses -/

section Witnesses

private def witnessF1 (x _u _y : Fin 1 → ℝ) : Fin 2 → ℝ := ![1 + x 0, 1 + x 0]

private noncomputable def witnessF2 (x _u _y : Fin 1 → ℝ) : Fin 2 → ℝ :=
  ![2 * (1 - x 0), 2 * (1 - x 0) + 3 * x 0]

private noncomputable def fig2LeftObj (x u _y : Fin 1 → ℝ) : Fin 2 → ℝ :=
  let t := u 0
  let g1 : Fin 2 → ℝ := ((t - 1) * (t - 2) / 2) • (![3, 7] : Fin 2 → ℝ) -
    (t * (t - 2)) • ![5, 5] + (t * (t - 1) / 2) • ![8, 4]
  let g2 : Fin 2 → ℝ := ((t - 1) * (t - 2) / 2) • (![7, 3] : Fin 2 → ℝ) -
    (t * (t - 2)) • ![4, 4] + (t * (t - 1) / 2) • ![2, 6]
  (1 - x 0) • g1 + x 0 • g2

private noncomputable def fig2RightObj (x u _y : Fin 1 → ℝ) : Fin 2 → ℝ :=
  let t := u 0
  let g1 : Fin 2 → ℝ := (1 - t) • (![3, 7] : Fin 2 → ℝ) + t • ![5, 5]
  let g2 : Fin 2 → ℝ := (1 - t) • (![2, 2] : Fin 2 → ℝ) + t • ![4, 4]
  (1 - x 0) • g1 + x 0 • g2

private lemma witness_compact_pair : IsCompact ({![0], ![1]} : Set (Fin 1 → ℝ)) :=
  ((Set.finite_singleton _).insert _).isCompact

private lemma witness_compact_triple : IsCompact ({![0], ![1], ![2]} : Set (Fin 1 → ℝ)) :=
  (((Set.finite_singleton _).insert _).insert _).isCompact

private lemma vec1_zero_ne_one : (![0] : Fin 1 → ℝ) ≠ ![1] := by
  intro h; have h0 := congr_fun h 0; norm_num at h0

private lemma vec1_one_ne_zero : (![1] : Fin 1 → ℝ) ≠ ![0] := vec1_zero_ne_one.symm

/-- Source discrepancy witness (Remark 9): on compact sets `S = {![0], ![1]}`, `U = {![0]}`,
`Y = {![0]}`, and continuous `f x _ _ = ![1 + x 0, 1 + x 0]`, `![0]` is strictly MARO-efficient
for `.upper` and `.lower` yet fails the reversed-argument Remark 9 formula, while dominated `![1]`
satisfies it. -/
theorem remark9_arg_order_counterexample :
    ∃ (S : Set (Fin 1 → ℝ)) (U : Set (Fin 1 → ℝ))
      (Y : (Fin 1 → ℝ) → (Fin 1 → ℝ) → Set (Fin 1 → ℝ))
      (f : (Fin 1 → ℝ) → (Fin 1 → ℝ) → (Fin 1 → ℝ) → Fin 2 → ℝ),
      IsCompact S ∧ S.Nonempty ∧ IsCompact U ∧ U.Nonempty ∧ U = {![0]} ∧
      (∀ x u, IsCompact (Y x u) ∧ (Y x u).Nonempty) ∧
      Continuous (fun p : (Fin 1 → ℝ) × (Fin 1 → ℝ) × (Fin 1 → ℝ) ↦ f p.1 p.2.1 p.2.2) ∧
      IsStrictlyFlimsyMaroEfficient .upper S U Y f ![0] ∧
      IsStrictlyFlimsyMaroEfficient .lower S U Y f ![0] ∧
      (¬ ∀ x' ∈ S, x' ≠ ![0] →
        ¬ SetUpperLe (maroInnerImage Y f ![0] ![0]) (maroInnerImage Y f x' ![0])) ∧
      (¬ ∀ x' ∈ S, x' ≠ ![0] →
        ¬ SetLowerLe (maroInnerImage Y f ![0] ![0]) (maroInnerImage Y f x' ![0])) ∧
      (∀ x' ∈ S, x' ≠ ![1] →
        ¬ SetLowerLe (maroInnerImage Y f ![1] ![0]) (maroInnerImage Y f x' ![0])) ∧
      ¬ IsWeaklyFlimsyMaroEfficient .lower S U Y f ![1] := by
  let S : Set (Fin 1 → ℝ) := {![0], ![1]}
  let U : Set (Fin 1 → ℝ) := {![0]}
  let Y : (Fin 1 → ℝ) → (Fin 1 → ℝ) → Set (Fin 1 → ℝ) := fun _ _ ↦ {![0]}
  refine ⟨S, U, Y, witnessF1, witness_compact_pair, Set.insert_nonempty _ _,
    (Set.finite_singleton _).isCompact, Set.singleton_nonempty _, rfl,
    fun _ _ ↦ ⟨(Set.finite_singleton _).isCompact, Set.singleton_nonempty _⟩, ?_,
    ?_, ?_, ?_, ?_, ?_, ?_⟩
  · refine continuous_pi fun i ↦ ?_
    fin_cases i <;> exact continuous_const.add ((continuous_apply 0).comp continuous_fst)
  · refine ⟨by simp [S], ![0], rfl, ?_⟩
    rintro x' (rfl | rfl) hne hle
    · exact hne rfl
    · rw [maroInnerFront_singleton, maroInnerFront_singleton, SetOrderSpec.le_upper_singleton_iff]
        at hle
      have h0 := hle 0; simp [witnessF1] at h0; norm_num at h0
  · refine ⟨by simp [S], ![0], rfl, ?_⟩
    rintro x' (rfl | rfl) hne hle
    · exact hne rfl
    · rw [maroInnerFront_singleton, maroInnerFront_singleton, SetOrderSpec.le_lower_singleton_iff]
        at hle
      have h0 := hle 0; simp [witnessF1] at h0; norm_num at h0
  · refine fun h ↦ h ![1] (by simp [S]) vec1_one_ne_zero ?_
    simp only [maroInnerImage_apply, Y, Set.image_singleton, setUpperLe_singleton_iff]
    intro i; fin_cases i <;> simp [witnessF1]
  · refine fun h ↦ h ![1] (by simp [S]) vec1_one_ne_zero ?_
    simp only [maroInnerImage_apply, Y, Set.image_singleton, setLowerLe_singleton_iff]
    intro i; fin_cases i <;> simp [witnessF1]
  · rintro x' (rfl | rfl) hne hle
    · simp only [maroInnerImage_apply, Y, Set.image_singleton, setLowerLe_singleton_iff] at hle
      have h0 := hle 0; simp [witnessF1] at h0; norm_num at h0
    · exact hne rfl
  · rintro ⟨_, u, hu, hnot⟩; rw [Set.mem_singleton_iff] at hu; subst hu
    refine hnot ![0] (by simp [S]) vec1_zero_ne_one ?_
    rw [maroInnerFront_singleton, maroInnerFront_singleton, SetOrderSpec.lt_lower_singleton_iff,
      stronglyDominates_fin_two]; simp [witnessF1]

/-- Source discrepancy witness (Remark 9, `.upper` image-replacement failure): even after
restoring the `(x', x)` argument order on `U = {![0]}` with compact continuous interval recourse
`Y _ _ = Set.Icc 0 1`, replacing `maroInnerFront` by `maroInnerImage` fails in both directions
for strict (`SetUpperLe`) and weak (`SetUpperLt`) `.upper` MARO-efficiency. -/
theorem remark9_upper_image_counterexample :
    ∃ (S : Set (Fin 1 → ℝ)) (U : Set (Fin 1 → ℝ))
      (Y : (Fin 1 → ℝ) → (Fin 1 → ℝ) → Set ℝ)
      (f : (Fin 1 → ℝ) → (Fin 1 → ℝ) → ℝ → Fin 2 → ℝ),
      IsCompact S ∧ S.Nontrivial ∧ IsCompact U ∧ U.Nonempty ∧ U = {![0]} ∧
      (∀ x u, IsCompact (Y x u) ∧ (Y x u).Nonempty) ∧
      Continuous (fun p : (Fin 1 → ℝ) × (Fin 1 → ℝ) × ℝ ↦ f p.1 p.2.1 p.2.2) ∧
      IsStrictlyFlimsyMaroEfficient .upper S U Y f ![0] ∧
      IsWeaklyFlimsyMaroEfficient .upper S U Y f ![0] ∧
      (¬ ∀ x' ∈ S, x' ≠ ![0] →
        ¬ SetUpperLe (maroInnerImage Y f x' ![0]) (maroInnerImage Y f ![0] ![0])) ∧
      (¬ ∀ x' ∈ S, x' ≠ ![0] →
        ¬ SetUpperLt (maroInnerImage Y f x' ![0]) (maroInnerImage Y f ![0] ![0])) ∧
      ¬ IsStrictlyFlimsyMaroEfficient .upper S U Y f ![1] ∧
      ¬ IsWeaklyFlimsyMaroEfficient .upper S U Y f ![1] ∧
      (∀ x' ∈ S, x' ≠ ![1] →
        ¬ SetUpperLe (maroInnerImage Y f x' ![0]) (maroInnerImage Y f ![1] ![0])) ∧
      (∀ x' ∈ S, x' ≠ ![1] →
        ¬ SetUpperLt (maroInnerImage Y f x' ![0]) (maroInnerImage Y f ![1] ![0])) := by
  let S : Set (Fin 1 → ℝ) := {![0], ![1]}
  let U : Set (Fin 1 → ℝ) := {![0]}
  let Y : (Fin 1 → ℝ) → (Fin 1 → ℝ) → Set ℝ := fun _ _ ↦ Set.Icc 0 1
  let f : (Fin 1 → ℝ) → (Fin 1 → ℝ) → ℝ → Fin 2 → ℝ := fun x _ y ↦
    ![(1 - x 0) * (3 * y) + x 0, (1 - x 0) * (3 * y) + x 0]
  have hf0_val : ∀ y : ℝ, f ![0] ![0] y = ![3 * y, 3 * y] := fun y ↦ by
    ext i; fin_cases i <;> simp [f]
  have hf1_val : ∀ y : ℝ, f ![1] ![0] y = ![1, 1] := fun y ↦ by
    ext i; fin_cases i <;> simp [f]
  have hfront0 : maroInnerFront Y f ![0] ![0] = {![0, 0]} := by
    ext z
    simp only [maroInnerFront_apply, mem_paretoFront_iff, isEfficient_iff, Y, Set.mem_Icc,
      hf0_val, Set.mem_singleton_iff]
    constructor
    · rintro ⟨y, ⟨⟨hy0, hy1⟩, hmin⟩, rfl⟩
      by_cases hy : y = 0
      · subst hy; ext i; fin_cases i <;> norm_num
      · have hy_pos : 0 < y := lt_of_le_of_ne hy0 (Ne.symm hy)
        exfalso
        refine hmin 0 ⟨le_rfl, zero_le_one⟩ (Pi.lt_def.mpr ⟨fun i ↦ ?_, 0, ?_⟩)
        · fin_cases i <;> simp <;> linarith
        · simp; linarith
    · rintro rfl
      refine ⟨0, ⟨⟨le_rfl, zero_le_one⟩, fun y hy hlt ↦ ?_⟩, ?_⟩
      · obtain ⟨_, i, hi⟩ := Pi.lt_def.mp hlt
        fin_cases i <;> simp at hi <;> linarith [hy.1]
      · ext i; fin_cases i <;> norm_num
  have himage1 : maroInnerImage Y f ![1] ![0] = {![1, 1]} := by
    ext z
    simp only [maroInnerImage_apply, Y, Set.mem_image, Set.mem_Icc, hf1_val,
      Set.mem_singleton_iff]
    exact ⟨fun ⟨_, _, hz⟩ ↦ hz.symm, fun hz ↦ ⟨0, ⟨le_rfl, zero_le_one⟩, hz.symm⟩⟩
  have hfront1 : maroInnerFront Y f ![1] ![0] = {![1, 1]} := by
    ext z
    simp only [maroInnerFront_apply, mem_paretoFront_iff, isEfficient_iff, Y, Set.mem_Icc,
      hf1_val, Set.mem_singleton_iff]
    exact ⟨fun ⟨_, _, hz⟩ ↦ hz.symm,
      fun hz ↦ ⟨0, ⟨⟨le_rfl, zero_le_one⟩, fun _ _ hlt ↦ lt_irrefl _ hlt⟩, hz.symm⟩⟩
  have hS_nt : S.Nontrivial := ⟨![0], by simp [S], ![1], by simp [S], vec1_zero_ne_one⟩
  have hstr0 : IsStrictlyFlimsyMaroEfficient .upper S U Y f ![0] := by
    refine ⟨by simp [S], ![0], rfl, ?_⟩
    rintro x' (rfl | rfl) hne hle
    · exact hne rfl
    · rw [SetOrderSpec.le_upper, hfront1, hfront0, setUpperLe_singleton_iff] at hle
      have h0 := hle 0; norm_num at h0
  have hnot_w1 : ¬ IsWeaklyFlimsyMaroEfficient .upper S U Y f ![1] := by
    rintro ⟨_, u, hu, hnot⟩
    rw [Set.mem_singleton_iff] at hu; subst hu
    refine hnot ![0] (by simp [S]) vec1_zero_ne_one ?_
    rw [SetOrderSpec.lt_upper, hfront0, hfront1, setUpperLt_singleton_iff,
      stronglyDominates_fin_two]
    norm_num
  have hlt_img10 :
      SetUpperLt (maroInnerImage Y f ![1] ![0]) (maroInnerImage Y f ![0] ![0]) := by
    rw [himage1]
    rintro a rfl
    refine ⟨![3, 3], ⟨1, ⟨zero_le_one, le_rfl⟩, ?_⟩, ?_⟩
    · rw [hf0_val]; ext i; fin_cases i <;> norm_num
    · rw [stronglyDominates_fin_two]; norm_num
  have hnle_img01 :
      ¬ SetUpperLe (maroInnerImage Y f ![0] ![0]) (maroInnerImage Y f ![1] ![0]) := by
    intro hle
    have hmem : (![3, 3] : Fin 2 → ℝ) ∈ maroInnerImage Y f ![0] ![0] :=
      ⟨1, ⟨zero_le_one, le_rfl⟩, by rw [hf0_val]; ext i; fin_cases i <;> norm_num⟩
    obtain ⟨b, hb, h3b⟩ := hle ![3, 3] hmem
    rw [himage1, Set.mem_singleton_iff] at hb; subst hb
    have h0 := h3b 0; norm_num at h0
  refine ⟨S, U, Y, f, witness_compact_pair, hS_nt, (Set.finite_singleton _).isCompact,
    Set.singleton_nonempty _, rfl, fun _ _ ↦ ⟨isCompact_Icc, ⟨0, le_rfl, zero_le_one⟩⟩, ?_,
    hstr0, hstr0.isWeaklyFlimsyMaroEfficient,
    fun h ↦ h ![1] (by simp [S]) vec1_one_ne_zero hlt_img10.setUpperLe,
    fun h ↦ h ![1] (by simp [S]) vec1_one_ne_zero hlt_img10,
    fun h ↦ hnot_w1 h.isWeaklyFlimsyMaroEfficient, hnot_w1, ?_, ?_⟩
  · refine continuous_pi fun i ↦ ?_
    fin_cases i <;> dsimp [f] <;> fun_prop
  · rintro x' (rfl | rfl) hne hle
    · exact hnle_img01 hle
    · exact hne rfl
  · rintro x' (rfl | rfl) hne hlt
    · exact hnle_img01 hlt.setUpperLe
    · exact hne rfl

/-- Source discrepancy witness (Lemma 10): on compact sets `S = {![0], ![1]}`, `U = {![0]}`,
`Y = {![0]}`, continuous `f` with `f ![0] ![0] ![0] = ![2, 2]` and `f ![1] ![0] ![0] = ![0, 3]`,
and `w = ![1 / 2, 1 / 2] ∈ semiPosCone (Fin 2)`, `![0]` satisfies all five MRO predicates while
failing all five `.scalarMin w` MARO-efficiency predicates. -/
theorem lemma10_scalarMin_forward_counterexample :
    ∃ (S : Set (Fin 1 → ℝ)) (U : Set (Fin 1 → ℝ))
      (Y : (Fin 1 → ℝ) → (Fin 1 → ℝ) → Set (Fin 1 → ℝ))
      (f : (Fin 1 → ℝ) → (Fin 1 → ℝ) → (Fin 1 → ℝ) → Fin 2 → ℝ) (w : Fin 2 → ℝ),
      IsCompact S ∧ S.Nonempty ∧ IsCompact U ∧ U.Nonempty ∧
      (∀ x u, IsCompact (Y x u) ∧ (Y x u).Nonempty) ∧
      (∀ x u, Y x u = {![0]}) ∧
      Continuous (fun p : (Fin 1 → ℝ) × (Fin 1 → ℝ) × (Fin 1 → ℝ) ↦ f p.1 p.2.1 p.2.2) ∧
      w ∈ semiPosCone (Fin 2) ∧
      IsStrictlyFlimsyRobustEfficient S U (fun x u ↦ f x u ![0]) ![0] ∧
      IsWeaklyFlimsyRobustEfficient S U (fun x u ↦ f x u ![0]) ![0] ∧
      IsStrictlyHighlyRobustEfficient S U (fun x u ↦ f x u ![0]) ![0] ∧
      IsWeaklyHighlyRobustEfficient S U (fun x u ↦ f x u ![0]) ![0] ∧
      IsStrictlyMultiScenarioEfficient S U (fun x u ↦ f x u ![0]) ![0] ∧
      ¬ IsStrictlyFlimsyMaroEfficient (.scalarMin w) S U Y f ![0] ∧
      ¬ IsWeaklyFlimsyMaroEfficient (.scalarMin w) S U Y f ![0] ∧
      ¬ IsStrictlyHighlyMaroEfficient (.scalarMin w) S U Y f ![0] ∧
      ¬ IsWeaklyHighlyMaroEfficient (.scalarMin w) S U Y f ![0] ∧
      ¬ IsStrictlyMultiScenarioMaroEfficient (.scalarMin w) S U Y f ![0] := by
  let S : Set (Fin 1 → ℝ) := {![0], ![1]}
  let U : Set (Fin 1 → ℝ) := {![0]}
  let Y : (Fin 1 → ℝ) → (Fin 1 → ℝ) → Set (Fin 1 → ℝ) := fun _ _ ↦ {![0]}
  let w : Fin 2 → ℝ := ![1 / 2, 1 / 2]
  have hw : w ∈ semiPosCone (Fin 2) := by
    rw [mem_semiPosCone_iff, Pi.lt_def]
    refine ⟨fun i ↦ by fin_cases i <;> norm_num [w], 0, by norm_num [w]⟩
  have hstrict_h : IsStrictlyHighlyRobustEfficient S U (fun x u ↦ witnessF2 x u ![0]) ![0] := by
    refine isStrictlyHighlyRobustEfficient_iff.mpr ⟨by simp [S], ?_⟩
    rintro u hu x' (rfl | rfl) hne hle
    · exact hne rfl
    · rw [Set.mem_singleton_iff] at hu; subst hu
      have h1 := hle 1; simp [witnessF2] at h1; norm_num at h1
  have hstrict_f : IsStrictlyFlimsyRobustEfficient S U (fun x u ↦ witnessF2 x u ![0]) ![0] :=
    ⟨by simp [S], ![0], rfl, hstrict_h.2 ![0] rfl⟩
  have hnot_wf : ¬ IsWeaklyFlimsyMaroEfficient (.scalarMin w) S U Y witnessF2 ![0] := by
    rintro ⟨_, u, hu, hnot⟩; rw [Set.mem_singleton_iff] at hu; subst hu
    refine hnot ![1] (by simp [S]) vec1_one_ne_zero ?_
    rw [maroInnerFront_singleton, maroInnerFront_singleton, SetOrderSpec.lt_scalarMin,
      setScalarMinLt_singleton_iff, weightedObj_fin_two, weightedObj_fin_two]
    simp [w, witnessF2]; norm_num
  refine ⟨S, U, Y, witnessF2, w, witness_compact_pair, Set.insert_nonempty _ _,
    (Set.finite_singleton _).isCompact, Set.singleton_nonempty _,
    fun _ _ ↦ ⟨(Set.finite_singleton _).isCompact, Set.singleton_nonempty _⟩, fun _ _ ↦ rfl,
    ?_, hw, hstrict_f, hstrict_f.isFlimsyRobustEfficient.isWeaklyFlimsyRobustEfficient, hstrict_h,
    hstrict_h.isHighlyRobustEfficient.isWeaklyHighlyRobustEfficient,
    hstrict_h.isStrictlyMultiScenarioEfficient (Set.singleton_nonempty _), ?_, hnot_wf, ?_, ?_, ?_⟩
  · refine continuous_pi fun i ↦ ?_
    have hx : Continuous (fun p : (Fin 1 → ℝ) × (Fin 1 → ℝ) × (Fin 1 → ℝ) ↦ p.1 0) :=
      (continuous_apply 0).comp continuous_fst
    fin_cases i
    · exact continuous_const.mul (continuous_const.sub hx)
    · exact (continuous_const.mul (continuous_const.sub hx)).add (continuous_const.mul hx)
  · exact fun h ↦ hnot_wf h.isWeaklyFlimsyMaroEfficient
  · exact fun h ↦ hnot_wf
      (h.isStrictlyFlimsyMaroEfficient (Set.singleton_nonempty _)).isWeaklyFlimsyMaroEfficient
  · exact fun h ↦ hnot_wf (h.isWeaklyFlimsyMaroEfficient (Set.singleton_nonempty _))
  · refine fun h ↦ h.2 ![1] (by simp [S]) vec1_one_ne_zero (fun u hu ↦ ?_)
    rw [Set.mem_singleton_iff] at hu; subst hu
    rw [maroInnerFront_singleton, maroInnerFront_singleton, SetOrderSpec.le_scalarMin,
      setScalarMinLe_singleton_iff, weightedObj_fin_two, weightedObj_fin_two]
    simp [w, witnessF2]; norm_num

private lemma fig2LeftObj_eval_00 : fig2LeftObj ![0] ![0] ![0] = ![3, 7] := by
  ext i; fin_cases i <;> (dsimp [fig2LeftObj]; norm_num)

private lemma fig2LeftObj_eval_01 : fig2LeftObj ![0] ![1] ![0] = ![5, 5] := by
  ext i; fin_cases i <;> (dsimp [fig2LeftObj]; norm_num)

private lemma fig2LeftObj_eval_02 : fig2LeftObj ![0] ![2] ![0] = ![8, 4] := by
  ext i; fin_cases i <;> (dsimp [fig2LeftObj]; norm_num)

private lemma fig2LeftObj_eval_10 : fig2LeftObj ![1] ![0] ![0] = ![7, 3] := by
  ext i; fin_cases i <;> (dsimp [fig2LeftObj]; norm_num)

private lemma fig2LeftObj_eval_11 : fig2LeftObj ![1] ![1] ![0] = ![4, 4] := by
  ext i; fin_cases i <;> (dsimp [fig2LeftObj]; norm_num)

private lemma fig2LeftObj_eval_12 : fig2LeftObj ![1] ![2] ![0] = ![2, 6] := by
  ext i; fin_cases i <;> (dsimp [fig2LeftObj]; norm_num)

private lemma continuous_fig2LeftObj :
    Continuous
      (fun p : (Fin 1 → ℝ) × (Fin 1 → ℝ) × (Fin 1 → ℝ) ↦ fig2LeftObj p.1 p.2.1 p.2.2) := by
  have ht : Continuous (fun p : (Fin 1 → ℝ) × (Fin 1 → ℝ) × (Fin 1 → ℝ) ↦ p.2.1 0) :=
    (continuous_apply 0).comp (continuous_fst.comp continuous_snd)
  have hx : Continuous (fun p : (Fin 1 → ℝ) × (Fin 1 → ℝ) × (Fin 1 → ℝ) ↦ p.1 0) :=
    (continuous_apply 0).comp continuous_fst
  have hc1 : Continuous (fun p : (Fin 1 → ℝ) × (Fin 1 → ℝ) × (Fin 1 → ℝ) ↦
      (p.2.1 0 - 1) * (p.2.1 0 - 2) / 2) :=
    ((ht.sub continuous_const).mul (ht.sub continuous_const)).div_const 2
  have hc2 : Continuous (fun p : (Fin 1 → ℝ) × (Fin 1 → ℝ) × (Fin 1 → ℝ) ↦
      p.2.1 0 * (p.2.1 0 - 2)) := ht.mul (ht.sub continuous_const)
  have hc3 : Continuous (fun p : (Fin 1 → ℝ) × (Fin 1 → ℝ) × (Fin 1 → ℝ) ↦
      p.2.1 0 * (p.2.1 0 - 1) / 2) := (ht.mul (ht.sub continuous_const)).div_const 2
  exact ((continuous_const.sub hx).smul
    (((hc1.smul continuous_const).sub (hc2.smul continuous_const)).add
      (hc3.smul continuous_const))).add
    (hx.smul (((hc1.smul continuous_const).sub (hc2.smul continuous_const)).add
      (hc3.smul continuous_const)))

/-- Figure 2 (left) separation witness: on compact sets `S = {![0], ![1]}`,
`U = {![0], ![1], ![2]}`, `Y = {![0]}`, and continuous `fig2LeftObj`, both `![0]` and `![1]` are
strictly multi-scenario MARO-efficient for `.lower`, while `![0]` is not SMARO-efficient. -/
theorem fig2Left_multiScenario_not_smaro :
    ∃ (S : Set (Fin 1 → ℝ)) (U : Set (Fin 1 → ℝ))
      (Y : (Fin 1 → ℝ) → (Fin 1 → ℝ) → Set (Fin 1 → ℝ))
      (f : (Fin 1 → ℝ) → (Fin 1 → ℝ) → (Fin 1 → ℝ) → Fin 2 → ℝ),
      IsCompact S ∧ S.Nonempty ∧ IsCompact U ∧ U.Nonempty ∧
      (∀ x u, IsCompact (Y x u) ∧ (Y x u).Nonempty) ∧
      Continuous (fun p : (Fin 1 → ℝ) × (Fin 1 → ℝ) × (Fin 1 → ℝ) ↦ f p.1 p.2.1 p.2.2) ∧
      IsStrictlyMultiScenarioMaroEfficient .lower S U Y f ![0] ∧
      IsStrictlyMultiScenarioMaroEfficient .lower S U Y f ![1] ∧
      ¬ IsSmaroEfficient S U Y f ![0] := by
  let S : Set (Fin 1 → ℝ) := {![0], ![1]}
  let U : Set (Fin 1 → ℝ) := {![0], ![1], ![2]}
  let Y : (Fin 1 → ℝ) → (Fin 1 → ℝ) → Set (Fin 1 → ℝ) := fun _ _ ↦ {![0]}
  have hms0 : IsStrictlyMultiScenarioMaroEfficient .lower S U Y fig2LeftObj ![0] := by
    refine ⟨by simp [S], ?_⟩
    rintro x' (rfl | rfl) hne hmap
    · exact hne rfl
    · have h0 := setMapLe_iff.mp hmap ![0] (by simp [U])
      rw [SetOrderSpec.le_lower, maroInnerFront_singleton, maroInnerFront_singleton,
        setLowerLe_singleton_iff, fig2LeftObj_eval_10, fig2LeftObj_eval_00] at h0
      have hbad := h0 0; norm_num at hbad
  have hms1 : IsStrictlyMultiScenarioMaroEfficient .lower S U Y fig2LeftObj ![1] := by
    refine ⟨by simp [S], ?_⟩
    rintro x' (rfl | rfl) hne hmap
    · have h0 := setMapLe_iff.mp hmap ![1] (by simp [U])
      rw [SetOrderSpec.le_lower, maroInnerFront_singleton, maroInnerFront_singleton,
        setLowerLe_singleton_iff, fig2LeftObj_eval_01, fig2LeftObj_eval_11] at h0
      have hbad := h0 0; norm_num at hbad
    · exact hne rfl
  have h2_mem : ∀ u ∈ U, fig2LeftObj ![1] u ![0] ∈ smaroStage2 U Y fig2LeftObj ![1] := by
    intro u hu; rw [mem_smaroStage2_iff]
    refine ⟨Set.mem_biUnion hu (by dsimp [Y]; rw [smaroStage1_eq_maroInnerFront]; simp),
      fun w hw hle ↦ ?_⟩
    obtain ⟨u', hu', hw1⟩ := Set.mem_iUnion₂.mp hw
    rw [smaroStage1_eq_maroInnerFront, maroInnerFront_singleton, Set.mem_singleton_iff] at hw1
    subst hw1
    rcases hu with rfl | rfl | rfl <;> rcases hu' with rfl | rfl | rfl
    · rfl
    · have h0 := hle 0; rw [fig2LeftObj_eval_10, fig2LeftObj_eval_11] at h0; norm_num at h0
    · have h0 := hle 0; rw [fig2LeftObj_eval_10, fig2LeftObj_eval_12] at h0; norm_num at h0
    · have h1 := hle 1; rw [fig2LeftObj_eval_11, fig2LeftObj_eval_10] at h1; norm_num at h1
    · rfl
    · have h0 := hle 0; rw [fig2LeftObj_eval_11, fig2LeftObj_eval_12] at h0; norm_num at h0
    · have h1 := hle 1; rw [fig2LeftObj_eval_12, fig2LeftObj_eval_10] at h1; norm_num at h1
    · have h1 := hle 1; rw [fig2LeftObj_eval_12, fig2LeftObj_eval_11] at h1; norm_num at h1
    · rfl
  have hnot_smaro : ¬ IsSmaroEfficient S U Y fig2LeftObj ![0] := by
    rw [isSmaroEfficient_iff_exists]
    rintro ⟨_, z, hz2, hfront⟩
    obtain ⟨u, hu, hzu⟩ := Set.mem_iUnion₂.mp (mem_smaroStage2_iff.mp hz2).1
    rw [smaroStage1_eq_maroInnerFront, maroInnerFront_singleton, Set.mem_singleton_iff] at hzu
    subst hzu
    rcases hu with rfl | rfl | rfl
    · refine hfront ![1] (by simp [S]) (fig2LeftObj ![1] ![2] ![0]) (h2_mem ![2] (by simp [U])) ?_
      rw [fig2LeftObj_eval_12, fig2LeftObj_eval_00]
      exact Pi.lt_def.mpr ⟨fun i ↦ by fin_cases i <;> norm_num, 0, by norm_num⟩
    · refine hfront ![1] (by simp [S]) (fig2LeftObj ![1] ![1] ![0]) (h2_mem ![1] (by simp [U])) ?_
      rw [fig2LeftObj_eval_11, fig2LeftObj_eval_01]
      exact Pi.lt_def.mpr ⟨fun i ↦ by fin_cases i <;> norm_num, 0, by norm_num⟩
    · refine hfront ![1] (by simp [S]) (fig2LeftObj ![1] ![0] ![0]) (h2_mem ![0] (by simp [U])) ?_
      rw [fig2LeftObj_eval_10, fig2LeftObj_eval_02]
      exact Pi.lt_def.mpr ⟨fun i ↦ by fin_cases i <;> norm_num, 0, by norm_num⟩
  exact ⟨S, U, Y, fig2LeftObj, witness_compact_pair, Set.insert_nonempty _ _,
    witness_compact_triple, Set.insert_nonempty _ _,
    fun _ _ ↦ ⟨(Set.finite_singleton _).isCompact, Set.singleton_nonempty _⟩,
    continuous_fig2LeftObj, hms0, hms1, hnot_smaro⟩

private lemma fig2RightObj_eval_00 : fig2RightObj ![0] ![0] ![0] = ![3, 7] := by
  ext i; fin_cases i <;> simp [fig2RightObj]

private lemma fig2RightObj_eval_01 : fig2RightObj ![0] ![1] ![0] = ![5, 5] := by
  ext i; fin_cases i <;> simp [fig2RightObj]

private lemma fig2RightObj_eval_10 : fig2RightObj ![1] ![0] ![0] = ![2, 2] := by
  ext i; fin_cases i <;> simp [fig2RightObj]

private lemma fig2RightObj_eval_11 : fig2RightObj ![1] ![1] ![0] = ![4, 4] := by
  ext i; fin_cases i <;> simp [fig2RightObj]

/-- Figure 2 (right) separation witness: on compact sets `S = {![0], ![1]}`,
`U = {![0], ![1]}`, `Y = {![0]}`, and continuous `fig2RightObj`, `![0]` is SMARO-efficient yet
not strictly multi-scenario MARO-efficient for `.lower` (dominated by `![1]` in every scenario). -/
theorem fig2Right_smaro_not_multiScenario :
    ∃ (S : Set (Fin 1 → ℝ)) (U : Set (Fin 1 → ℝ))
      (Y : (Fin 1 → ℝ) → (Fin 1 → ℝ) → Set (Fin 1 → ℝ))
      (f : (Fin 1 → ℝ) → (Fin 1 → ℝ) → (Fin 1 → ℝ) → Fin 2 → ℝ),
      IsCompact S ∧ S.Nonempty ∧ IsCompact U ∧ U.Nonempty ∧
      (∀ x u, IsCompact (Y x u) ∧ (Y x u).Nonempty) ∧
      Continuous (fun p : (Fin 1 → ℝ) × (Fin 1 → ℝ) × (Fin 1 → ℝ) ↦ f p.1 p.2.1 p.2.2) ∧
      IsSmaroEfficient S U Y f ![0] ∧
      ¬ IsStrictlyMultiScenarioMaroEfficient .lower S U Y f ![0] := by
  let S : Set (Fin 1 → ℝ) := {![0], ![1]}
  let U : Set (Fin 1 → ℝ) := {![0], ![1]}
  let Y : (Fin 1 → ℝ) → (Fin 1 → ℝ) → Set (Fin 1 → ℝ) := fun _ _ ↦ {![0]}
  have ht : Continuous (fun p : (Fin 1 → ℝ) × (Fin 1 → ℝ) × (Fin 1 → ℝ) ↦ p.2.1 0) :=
    (continuous_apply 0).comp (continuous_fst.comp continuous_snd)
  have hx : Continuous (fun p : (Fin 1 → ℝ) × (Fin 1 → ℝ) × (Fin 1 → ℝ) ↦ p.1 0) :=
    (continuous_apply 0).comp continuous_fst
  have hcont : Continuous
      (fun p : (Fin 1 → ℝ) × (Fin 1 → ℝ) × (Fin 1 → ℝ) ↦ fig2RightObj p.1 p.2.1 p.2.2) :=
    ((continuous_const.sub hx).smul
      (((continuous_const.sub ht).smul continuous_const).add (ht.smul continuous_const))).add
      (hx.smul (((continuous_const.sub ht).smul continuous_const).add (ht.smul continuous_const)))
  have h37_stage2 : fig2RightObj ![0] ![0] ![0] ∈ smaroStage2 U Y fig2RightObj ![0] := by
    rw [mem_smaroStage2_iff]
    refine ⟨Set.mem_biUnion (x := ![0]) (by simp [U])
      (by dsimp [Y]; rw [smaroStage1_eq_maroInnerFront]; simp), fun w hw hle ↦ ?_⟩
    obtain ⟨u, hu, hw1⟩ := Set.mem_iUnion₂.mp hw
    rw [smaroStage1_eq_maroInnerFront, maroInnerFront_singleton, Set.mem_singleton_iff] at hw1
    subst hw1
    rcases hu with rfl | rfl
    · rfl
    · have h1 := hle 1; rw [fig2RightObj_eval_00, fig2RightObj_eval_01] at h1; norm_num at h1
  have hsmaro : IsSmaroEfficient S U Y fig2RightObj ![0] := by
    rw [isSmaroEfficient_iff_exists]
    refine ⟨by simp [S], fig2RightObj ![0] ![0] ![0], h37_stage2, fun x' hx' w hw hlt ↦ ?_⟩
    obtain ⟨u, hu, hw1⟩ := Set.mem_iUnion₂.mp (mem_smaroStage2_iff.mp hw).1
    rw [smaroStage1_eq_maroInnerFront, maroInnerFront_singleton, Set.mem_singleton_iff] at hw1
    subst hw1
    rcases hx' with rfl | rfl
    · rcases hu with rfl | rfl
      · exact lt_irrefl _ hlt
      · have h0 := hlt.le 0; rw [fig2RightObj_eval_01, fig2RightObj_eval_00] at h0; norm_num at h0
    · rcases hu with rfl | rfl
      · have heq := (mem_smaroStage2_iff.mp hw).2 (fig2RightObj ![1] ![1] ![0])
          (Set.mem_biUnion (x := ![1]) (by simp [U])
            (by dsimp [Y]; rw [smaroStage1_eq_maroInnerFront]; simp))
          (fun i ↦ by rw [fig2RightObj_eval_10, fig2RightObj_eval_11]; fin_cases i <;> norm_num)
        have h0 := congr_fun heq 0; rw [fig2RightObj_eval_10, fig2RightObj_eval_11] at h0
        norm_num at h0
      · have h0 := hlt.le 0; rw [fig2RightObj_eval_11, fig2RightObj_eval_00] at h0; norm_num at h0
  have hnot_ms : ¬ IsStrictlyMultiScenarioMaroEfficient .lower S U Y fig2RightObj ![0] := by
    intro hms; refine hms.2 ![1] (by simp [S]) vec1_one_ne_zero fun u hu ↦ ?_
    rw [SetOrderSpec.le_lower, maroInnerFront_singleton, maroInnerFront_singleton,
      setLowerLe_singleton_iff]
    rcases hu with rfl | rfl
    · rw [fig2RightObj_eval_10, fig2RightObj_eval_00]; intro i; fin_cases i <;> norm_num
    · rw [fig2RightObj_eval_11, fig2RightObj_eval_01]; intro i; fin_cases i <;> norm_num
  exact ⟨S, U, Y, fig2RightObj, witness_compact_pair, Set.insert_nonempty _ _,
    witness_compact_pair, Set.insert_nonempty _ _,
    fun _ _ ↦ ⟨(Set.finite_singleton _).isCompact, Set.singleton_nonempty _⟩,
    hcont, hsmaro, hnot_ms⟩

end Witnesses

end Papers.arxiv_2406_07959
