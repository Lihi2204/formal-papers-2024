module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Xi Chen, Mo Liu, Yining Wang, Yuan Zhou, "A
   Re-solving Heuristic for Dynamic Assortment Optimization with Knapsack Constraints",
   arXiv:2407.05564, https://arxiv.org/abs/2407.05564. Original paper copyright (c) 2025 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2407_05564.Defs
import PaperLib.Optimization.LinearProgramming.StrongDuality

/-!
# Fluid Approximation Duality, Charnes–Cooper Reformulation, and Benchmark Bounds

Linear-fractional reformulation, Lagrangian duality, and benchmark upper-bound properties of the
static fluid approximation `Φ(γ₀)` and denominator-budgeted LP `Ψ(γ, s)` (`arXiv:2407.05564`).

## Main declarations

- `Papers.arxiv_2407_05564.charnesCooperEquiv`, `sSup_linearFracObj_eq_sSup_charnesCooperPos`,
  `sSup_linearFracObj_eq_sSup_charnesCooper_of_isBounded`: Charnes–Cooper transformation.
- `Papers.arxiv_2407_05564.integral_choiceProfit_eq_assortmentRevenue`,
  `integral_choiceResourceUse_eq_assortmentResourceUse`: single-period MNL expectation bridges.
- `Papers.arxiv_2407_05564.ValidAssortment`, `AssortmentDistFeasible`, `assortmentDistOptVal`,
  `integral_sum_assortmentRevenue_le_assortmentDistOptVal`: LP `OPT_1` and admissible bound.
- `Papers.arxiv_2407_05564.dualG1`, `dualG2`, `dualG3`, `dualG1_eq_dualG2_and_dualG3`:
  Lagrangian dual functions `g_1, g_2, g_3` and their pointwise equivalence.
- `Papers.arxiv_2407_05564.exists_isFluidOptimal`, `assortmentDistOptVal_eq_fluidOptVal`,
  `integral_sum_assortmentRevenue_le_fluidRevenue`, `IsFluidOptimal.isPsiOptimal`,
  `IsFluidOptimal.fluidOptVal_eq_psiOptVal_div`: fluid attainment, strong duality `OPT_1 = Φ(γ₀)`,
  admissible-policy fluid benchmark bound, and `Φ(γ) = R(x^F) = Ψ(γ, s) / s`.

## Source correspondence

- Fluid benchmark and `Φ`–`Ψ` relation: `arxiv.tex`.
- Alternative LP `OPT_1`, dual equivalence `g_1 = g_2 = g_3`, and strong duality:
  `\label{app:fluid}`,
  `\label{eq:proof-fluid-ap1}`–`\label{eq:proof-fluid-ap4}`,
  `\label{lem:dual-equivalence}`.
- Charnes–Cooper linear-fractional transformation: `\label{sec:cp}`.

## Formalization notes

None in the numbered statements proved in this module.
-/

namespace Papers.arxiv_2407_05564

public section

open Finset Matrix MeasureTheory LinearProgramming

/-! ### Charnes–Cooper linear-fractional transformation -/

section CharnesCooper

variable {ι κ : Type*}

/-- Inverse Charnes–Cooper map `(y, t) ↦ (1 / t) • y`. -/
noncomputable def charnesCooperFromLP (yt : (κ → ℝ) × ℝ) : κ → ℝ := (1 / yt.2) • yt.1

lemma charnesCooperFromLP_def (yt : (κ → ℝ) × ℝ) :
    charnesCooperFromLP yt = (1 / yt.2) • yt.1 := by rfl

variable [Fintype κ]

/-- Linear-fractional objective `(c ⬝ᵥ x + α) / (d ⬝ᵥ x + β)`. -/
noncomputable def linearFracObj (c d : κ → ℝ) (α β : ℝ) (x : κ → ℝ) : ℝ :=
  (c ⬝ᵥ x + α) / (d ⬝ᵥ x + β)

lemma linearFracObj_def (c d : κ → ℝ) (α β : ℝ) (x : κ → ℝ) :
    linearFracObj c d α β x = (c ⬝ᵥ x + α) / (d ⬝ᵥ x + β) := by rfl

/-- Feasibility `A *ᵥ x ≤ b` with positive denominator `0 < d ⬝ᵥ x + β`. -/
def LinearFracFeasible (A : Matrix ι κ ℝ) (b : ι → ℝ) (d : κ → ℝ) (β : ℝ) (x : κ → ℝ) : Prop :=
  A *ᵥ x ≤ b ∧ 0 < d ⬝ᵥ x + β

lemma linearFracFeasible_def (A : Matrix ι κ ℝ) (b : ι → ℝ) (d : κ → ℝ) (β : ℝ) (x : κ → ℝ) :
    LinearFracFeasible A b d β x = (A *ᵥ x ≤ b ∧ 0 < d ⬝ᵥ x + β) := by rfl

@[simp]
lemma linearFracFeasible_iff (A : Matrix ι κ ℝ) (b : ι → ℝ) (d : κ → ℝ) (β : ℝ) (x : κ → ℝ) :
    LinearFracFeasible A b d β x ↔ A *ᵥ x ≤ b ∧ 0 < d ⬝ᵥ x + β := by rfl

/-- Transformed Charnes–Cooper linear objective `c ⬝ᵥ y + α * t`. -/
def charnesCooperObj (c : κ → ℝ) (α : ℝ) (yt : (κ → ℝ) × ℝ) : ℝ := c ⬝ᵥ yt.1 + α * yt.2

lemma charnesCooperObj_def (c : κ → ℝ) (α : ℝ) (yt : (κ → ℝ) × ℝ) :
    charnesCooperObj c α yt = c ⬝ᵥ yt.1 + α * yt.2 := by rfl

/-- Strict-`t` Charnes–Cooper LP feasibility: `A *ᵥ y ≤ t • b`, `d ⬝ᵥ y + β * t = 1`, `0 < t`. -/
def CharnesCooperPosFeasible (A : Matrix ι κ ℝ) (b : ι → ℝ) (d : κ → ℝ) (β : ℝ)
    (yt : (κ → ℝ) × ℝ) : Prop :=
  A *ᵥ yt.1 ≤ yt.2 • b ∧ d ⬝ᵥ yt.1 + β * yt.2 = 1 ∧ 0 < yt.2

lemma charnesCooperPosFeasible_def (A : Matrix ι κ ℝ) (b : ι → ℝ) (d : κ → ℝ) (β : ℝ)
    (yt : (κ → ℝ) × ℝ) :
    CharnesCooperPosFeasible A b d β yt =
      (A *ᵥ yt.1 ≤ yt.2 • b ∧ d ⬝ᵥ yt.1 + β * yt.2 = 1 ∧ 0 < yt.2) := by rfl

@[simp]
lemma charnesCooperPosFeasible_iff (A : Matrix ι κ ℝ) (b : ι → ℝ) (d : κ → ℝ) (β : ℝ)
    (yt : (κ → ℝ) × ℝ) :
    CharnesCooperPosFeasible A b d β yt ↔
      A *ᵥ yt.1 ≤ yt.2 • b ∧ d ⬝ᵥ yt.1 + β * yt.2 = 1 ∧ 0 < yt.2 := by rfl

/-- Closed Charnes–Cooper LP feasibility: `A *ᵥ y ≤ t • b`, `d ⬝ᵥ y + β * t = 1`, `0 ≤ t`. -/
def CharnesCooperFeasible (A : Matrix ι κ ℝ) (b : ι → ℝ) (d : κ → ℝ) (β : ℝ)
    (yt : (κ → ℝ) × ℝ) : Prop :=
  A *ᵥ yt.1 ≤ yt.2 • b ∧ d ⬝ᵥ yt.1 + β * yt.2 = 1 ∧ 0 ≤ yt.2

lemma charnesCooperFeasible_def (A : Matrix ι κ ℝ) (b : ι → ℝ) (d : κ → ℝ) (β : ℝ)
    (yt : (κ → ℝ) × ℝ) :
    CharnesCooperFeasible A b d β yt =
      (A *ᵥ yt.1 ≤ yt.2 • b ∧ d ⬝ᵥ yt.1 + β * yt.2 = 1 ∧ 0 ≤ yt.2) := by rfl

@[simp]
lemma charnesCooperFeasible_iff (A : Matrix ι κ ℝ) (b : ι → ℝ) (d : κ → ℝ) (β : ℝ)
    (yt : (κ → ℝ) × ℝ) :
    CharnesCooperFeasible A b d β yt ↔
      A *ᵥ yt.1 ≤ yt.2 • b ∧ d ⬝ᵥ yt.1 + β * yt.2 = 1 ∧ 0 ≤ yt.2 := by rfl

/-- Forward Charnes–Cooper map `x ↦ ((1 / (d ⬝ᵥ x + β)) • x, 1 / (d ⬝ᵥ x + β))`. -/
noncomputable def charnesCooperToLP (d : κ → ℝ) (β : ℝ) (x : κ → ℝ) : (κ → ℝ) × ℝ :=
  ((1 / (d ⬝ᵥ x + β)) • x, 1 / (d ⬝ᵥ x + β))

lemma charnesCooperToLP_def (d : κ → ℝ) (β : ℝ) (x : κ → ℝ) :
    charnesCooperToLP d β x = ((1 / (d ⬝ᵥ x + β)) • x, 1 / (d ⬝ᵥ x + β)) := by rfl

/-- Forward Charnes–Cooper map sends feasible points to `t > 0` LP-feasible points. -/
theorem charnesCooperToLP_posFeasible {A : Matrix ι κ ℝ} {b : ι → ℝ} {d : κ → ℝ} {β : ℝ}
    {x : κ → ℝ} (hx : LinearFracFeasible A b d β x) :
    CharnesCooperPosFeasible A b d β (charnesCooperToLP d β x) := by
  have ht : 0 < 1 / (d ⬝ᵥ x + β) := one_div_pos.mpr hx.2
  refine ⟨fun i ↦ ?_, ?_, ht⟩
  · rw [charnesCooperToLP_def, Matrix.mulVec_smul]
    exact mul_le_mul_of_nonneg_left (hx.1 i) ht.le
  · rw [charnesCooperToLP_def, dotProduct_smul, smul_eq_mul]
    have hne : d ⬝ᵥ x + β ≠ 0 := hx.2.ne'; field_simp [hne]

/-- Inverse Charnes–Cooper map sends `t > 0` LP-feasible points to fractional-feasible points. -/
theorem charnesCooperFromLP_feasible {A : Matrix ι κ ℝ} {b : ι → ℝ} {d : κ → ℝ} {β : ℝ}
    {yt : (κ → ℝ) × ℝ} (hyt : CharnesCooperPosFeasible A b d β yt) :
    LinearFracFeasible A b d β (charnesCooperFromLP yt) := by
  rcases hyt with ⟨hAy, hnorm, ht⟩
  have hinv : 0 < 1 / yt.2 := one_div_pos.mpr ht
  have hne : yt.2 ≠ 0 := ht.ne'
  refine ⟨fun i ↦ ?_, ?_⟩
  · rw [charnesCooperFromLP_def, Matrix.mulVec_smul]
    simpa [Pi.smul_apply, smul_eq_mul, inv_mul_cancel_left₀ hne] using
      mul_le_mul_of_nonneg_left (hAy i) hinv.le
  · rw [charnesCooperFromLP_def, dotProduct_smul, smul_eq_mul]
    have hcalc : 1 / yt.2 * (d ⬝ᵥ yt.1) + β = (d ⬝ᵥ yt.1 + β * yt.2) / yt.2 := by field_simp [hne]
    exact hcalc ▸ hnorm ▸ hinv

/-- Left-inverse identity `(1 / t) • y = x` for the Charnes–Cooper transformation. -/
theorem charnesCooperFromLP_toLP {d : κ → ℝ} {β : ℝ} {x : κ → ℝ} (hpos : 0 < d ⬝ᵥ x + β) :
    charnesCooperFromLP (charnesCooperToLP d β x) = x := by
  have hne : d ⬝ᵥ x + β ≠ 0 := hpos.ne'
  ext j; simp [charnesCooperFromLP_def, charnesCooperToLP_def, hne]

/-- Right-inverse identity for the Charnes–Cooper transformation on normalized pairs with `t > 0`.
-/
theorem charnesCooperToLP_fromLP {d : κ → ℝ} {β : ℝ} {yt : (κ → ℝ) × ℝ}
    (hnorm : d ⬝ᵥ yt.1 + β * yt.2 = 1) (ht : 0 < yt.2) :
    charnesCooperToLP d β (charnesCooperFromLP yt) = yt := by
  have hne : yt.2 ≠ 0 := ht.ne'
  have hden : d ⬝ᵥ charnesCooperFromLP yt + β = 1 / yt.2 := by
    rw [charnesCooperFromLP_def, dotProduct_smul, smul_eq_mul]
    have hcalc : 1 / yt.2 * (d ⬝ᵥ yt.1) + β = (d ⬝ᵥ yt.1 + β * yt.2) / yt.2 := by field_simp [hne]
    rw [hcalc, hnorm]
  exact Prod.ext (funext fun j ↦ by
    rw [charnesCooperToLP_def, hden, charnesCooperFromLP_def]
    simp [Pi.smul_apply, smul_eq_mul, hne]) (by rw [charnesCooperToLP_def, hden]; simp)

/-- Bijection between linear-fractional feasible points and `t > 0` Charnes–Cooper LP points. -/
noncomputable def charnesCooperEquiv (A : Matrix ι κ ℝ) (b : ι → ℝ) (d : κ → ℝ) (β : ℝ) :
    {x : κ → ℝ // LinearFracFeasible A b d β x} ≃
      {yt : (κ → ℝ) × ℝ // CharnesCooperPosFeasible A b d β yt} where
  toFun x := ⟨charnesCooperToLP d β x.1, charnesCooperToLP_posFeasible x.2⟩
  invFun yt := ⟨charnesCooperFromLP yt.1, charnesCooperFromLP_feasible yt.2⟩
  left_inv x := Subtype.ext (charnesCooperFromLP_toLP x.2.2)
  right_inv yt := Subtype.ext (charnesCooperToLP_fromLP yt.2.2.1 yt.2.2.2)

/-- Forward Charnes–Cooper map preserves objective values. -/
theorem charnesCooperObj_toLP (c : κ → ℝ) {d : κ → ℝ} (α : ℝ) {β : ℝ} {x : κ → ℝ}
    (hpos : 0 < d ⬝ᵥ x + β) :
    charnesCooperObj c α (charnesCooperToLP d β x) = linearFracObj c d α β x := by
  have hne : d ⬝ᵥ x + β ≠ 0 := hpos.ne'
  rw [charnesCooperObj_def, charnesCooperToLP_def, linearFracObj_def, dotProduct_smul,
    smul_eq_mul]
  field_simp [hne]

/-- Inverse Charnes–Cooper map preserves objective values on normalized pairs with `t > 0`. -/
theorem linearFracObj_fromLP (c : κ → ℝ) {d : κ → ℝ} (α : ℝ) {β : ℝ} {yt : (κ → ℝ) × ℝ}
    (hnorm : d ⬝ᵥ yt.1 + β * yt.2 = 1) (ht : 0 < yt.2) :
    linearFracObj c d α β (charnesCooperFromLP yt) = charnesCooperObj c α yt := by
  have hpos : 0 < d ⬝ᵥ charnesCooperFromLP yt + β :=
    (charnesCooperFromLP_feasible (A := (0 : Matrix Empty κ ℝ)) (b := 0)
      ⟨Empty.rec, hnorm, ht⟩).2
  rw [← charnesCooperObj_toLP c α hpos, charnesCooperToLP_fromLP hnorm ht]

/-- Equality of optimal values between a linear-fractional program and its `t > 0` Charnes–Cooper
LP transformation. -/
theorem sSup_linearFracObj_eq_sSup_charnesCooperPos (A : Matrix ι κ ℝ) (b : ι → ℝ)
    (c d : κ → ℝ) (α β : ℝ) :
    sSup (linearFracObj c d α β '' {x | LinearFracFeasible A b d β x}) =
      sSup (charnesCooperObj c α '' {yt | CharnesCooperPosFeasible A b d β yt}) := by
  congr 1; ext v; exact ⟨fun ⟨x, hx, hEq⟩ ↦
    ⟨charnesCooperToLP d β x, charnesCooperToLP_posFeasible hx,
      hEq ▸ charnesCooperObj_toLP c α hx.2⟩,
    fun ⟨yt, hyt, hEq⟩ ↦ ⟨charnesCooperFromLP yt, charnesCooperFromLP_feasible hyt,
      hEq ▸ linearFracObj_fromLP c α hyt.2.1 hyt.2.2⟩⟩

/-- When `{x | A *ᵥ x ≤ b}` is nonempty and bounded, `CharnesCooperFeasible` forces `0 < t`. -/
theorem charnesCooperFeasible_iff_pos_of_isBounded {A : Matrix ι κ ℝ} {b : ι → ℝ} {d : κ → ℝ}
    {β : ℝ} (hfeas : ∃ x, A *ᵥ x ≤ b) (hbdd : Bornology.IsBounded {x : κ → ℝ | A *ᵥ x ≤ b})
    (yt : (κ → ℝ) × ℝ) :
    CharnesCooperFeasible A b d β yt ↔ CharnesCooperPosFeasible A b d β yt := by
  refine ⟨fun ⟨hAy, hnorm, ht0⟩ ↦ ⟨hAy, hnorm, ?_⟩, fun ⟨hAy, hnorm, ht⟩ ↦ ⟨hAy, hnorm, ht.le⟩⟩
  rcases lt_or_eq_of_le ht0 with ht | ht_zero
  · exact ht
  · exfalso
    obtain ⟨x₀, hx₀⟩ := hfeas
    obtain ⟨C, hC⟩ := Metric.isBounded_iff_subset_closedBall (c := (0 : κ → ℝ)).mp hbdd
    have hy0 : yt.1 = 0 := by
      ext j; by_contra hj
      have habs : 0 < |yt.1 j| := abs_pos.mpr hj
      let r : ℝ := (|x₀ j| + max C 0 + 1) / |yt.1 j|
      have hr : 0 ≤ r := div_nonneg (by positivity) habs.le
      have hmem : x₀ + r • yt.1 ∈ {x : κ → ℝ | A *ᵥ x ≤ b} := fun i ↦ by
        rw [Matrix.mulVec_add, Matrix.mulVec_smul, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
        nlinarith [hx₀ i, show (A *ᵥ yt.1) i ≤ 0 by simpa [← ht_zero] using hAy i]
      have hcoord : |x₀ j + r * yt.1 j| ≤ C := (norm_le_pi_norm (x₀ + r • yt.1) j).trans
        (by simpa [Metric.mem_closedBall, dist_zero_right] using hC hmem)
      have htri : |r * yt.1 j| - |x₀ j| ≤ |x₀ j + r * yt.1 j| := by
        simpa [sub_neg_eq_add, add_comm] using abs_sub_abs_le_abs_sub (r * yt.1 j) (-x₀ j)
      rw [abs_mul, abs_of_nonneg hr, div_mul_cancel₀ _ habs.ne'] at htri
      linarith [le_max_left C 0]
    simp [hy0, ← ht_zero] at hnorm

/-- Equality of optimal values between a linear-fractional program on a nonempty bounded
polyhedron and its closed `t ≥ 0` Charnes–Cooper LP transformation. -/
theorem sSup_linearFracObj_eq_sSup_charnesCooper_of_isBounded {A : Matrix ι κ ℝ} {b : ι → ℝ}
    (c d : κ → ℝ) (α β : ℝ) (hfeas : ∃ x, A *ᵥ x ≤ b)
    (hbdd : Bornology.IsBounded {x : κ → ℝ | A *ᵥ x ≤ b}) :
    sSup (linearFracObj c d α β '' {x | LinearFracFeasible A b d β x}) =
      sSup (charnesCooperObj c α '' {yt | CharnesCooperFeasible A b d β yt}) := by
  rw [sSup_linearFracObj_eq_sSup_charnesCooperPos]; congr 2; ext yt
  exact (charnesCooperFeasible_iff_pos_of_isBounded hfeas hbdd yt).symm

end CharnesCooper

/-! ### Single-period expectation bridges and assortment-distribution LP `OPT_1` -/

section AlternativeFluidLP

private lemma integrable_sum_finset {Ω ι : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    (s : Finset ι) {f : ι → Ω → ℝ} (hf : ∀ i ∈ s, Integrable (f i) P) :
    Integrable (fun ω ↦ ∑ i ∈ s, f i ω) P := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    simp only [Finset.sum_insert ha]
    exact (hf a (Finset.mem_insert_self a s)).add
      (ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi))

private lemma integral_sum_finset {Ω ι : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    (s : Finset ι) {f : ι → Ω → ℝ} (hf : ∀ i ∈ s, Integrable (f i) P) :
    ∫ ω, (∑ i ∈ s, f i ω) ∂P = ∑ i ∈ s, ∫ ω, f i ω ∂P := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    simp only [Finset.sum_insert ha]
    rw [integral_add (hf a (Finset.mem_insert_self a s))
      (integrable_sum_finset s fun i hi ↦ hf i (Finset.mem_insert_of_mem hi)),
      ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi)]

private lemma integrable_and_integral_comp_fintype {Ω α : Type*} [MeasurableSpace Ω]
    [Fintype α] (P : Measure Ω) [IsProbabilityMeasure P]
    {f : Ω → α} (hf : ∀ a : α, MeasurableSet {ω | f ω = a}) (g : α → ℝ) :
    Integrable (fun ω ↦ g (f ω)) P ∧
      ∫ ω, g (f ω) ∂P = ∑ a : α, P.real {ω | f ω = a} * g a := by
  classical
  have hpt : (fun ω ↦ g (f ω)) =
      fun ω ↦ ∑ a : α, ({ω' | f ω' = a}.indicator (fun _ ↦ g a)) ω := by
    ext ω; simp [Set.indicator_apply]
  have ht : ∀ a, Integrable (fun ω ↦ ({ω' | f ω' = a}.indicator (fun _ ↦ g a)) ω) P :=
    fun a ↦ (integrable_const (g a)).indicator (hf a)
  rw [hpt]
  refine ⟨integrable_sum_finset Finset.univ fun a _ ↦ ht a, ?_⟩
  rw [integral_sum_finset Finset.univ fun a _ ↦ ht a]
  exact Finset.sum_congr rfl fun a _ ↦ by rw [integral_indicator_const (g a) (hf a), smul_eq_mul]

section SinglePeriod

variable {N M K T : ℕ} (model : MNLAssortmentModel N M) {C₀ : Fin M → ℝ}
  {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
  {S : Fin T → Ω → Finset (Fin N)} {choice : Fin T → Ω → Option (Fin N)}

/-- Single-period assortment revenue is integrable under any admissible policy. -/
theorem IsAdmissiblePolicy.integrable_assortmentRevenue
    (hπ : IsAdmissiblePolicy model K C₀ P S choice) (t : Fin T) :
    Integrable (fun ω ↦ assortmentRevenue model (S t ω)) P :=
  (integrable_and_integral_comp_fintype P (hπ.measurableSet_assortment t)
    (assortmentRevenue model)).1

/-- Single-period realized profit is integrable under any admissible policy. -/
theorem IsAdmissiblePolicy.integrable_choiceProfit
    (hπ : IsAdmissiblePolicy model K C₀ P S choice) (t : Fin T) :
    Integrable (fun ω ↦ choiceProfit model (choice t ω)) P :=
  (integrable_and_integral_comp_fintype P (hπ.measurableSet_choice t) (choiceProfit model)).1

/-- Single-period assortment resource use is integrable under any admissible policy. -/
theorem IsAdmissiblePolicy.integrable_assortmentResourceUse
    (hπ : IsAdmissiblePolicy model K C₀ P S choice) (t : Fin T) (j : Fin M) :
    Integrable (fun ω ↦ assortmentResourceUse model (S t ω) j) P :=
  (integrable_and_integral_comp_fintype P (hπ.measurableSet_assortment t)
    (fun s ↦ assortmentResourceUse model s j)).1

/-- Single-period realized resource use is integrable under any admissible policy. -/
theorem IsAdmissiblePolicy.integrable_choiceResourceUse
    (hπ : IsAdmissiblePolicy model K C₀ P S choice) (t : Fin T) (j : Fin M) :
    Integrable (fun ω ↦ choiceResourceUse model (choice t ω) j) P :=
  (integrable_and_integral_comp_fintype P (hπ.measurableSet_choice t)
    (fun c ↦ choiceResourceUse model c j)).1

private lemma integral_choice_eq_sum_mnlChoiceProb
    (hπ : IsAdmissiblePolicy model K C₀ P S choice) (t : Fin T) (φ : Option (Fin N) → ℝ)
    (hφ0 : φ none = 0) :
    ∫ ω, φ (choice t ω) ∂P =
      ∫ ω, (∑ i : Fin N, φ (some i) * mnlChoiceProb model (S t ω) i) ∂P := by
  have hpair : ∀ p : Finset (Fin N) × Option (Fin N),
      MeasurableSet {ω | (S t ω, choice t ω) = p} := fun ⟨s, c⟩ ↦ by
    have heq : {ω | (S t ω, choice t ω) = (s, c)} = {ω | S t ω = s} ∩ {ω | choice t ω = c} := by
      ext ω; simp [Prod.ext_iff]
    exact heq ▸ (hπ.measurableSet_assortment t s).inter (hπ.measurableSet_choice t c)
  have hL := (integrable_and_integral_comp_fintype P hpair
    (fun p : Finset (Fin N) × Option (Fin N) ↦ φ p.2)).2
  have hR := (integrable_and_integral_comp_fintype P (hπ.measurableSet_assortment t)
    (fun s ↦ ∑ i : Fin N, φ (some i) * mnlChoiceProb model s i)).2
  change ∫ ω, (fun p : Finset (Fin N) × Option (Fin N) ↦ φ p.2) (S t ω, choice t ω) ∂P = _ at hL ⊢
  rw [hL, hR, Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun s _ ↦ ?_
  rw [Fintype.sum_option, hφ0, mul_zero, zero_add, Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  have hset : {ω | (S t ω, choice t ω) = (s, some i)} =
      {ω | S t ω = s ∧ choice t ω = some i} := by
    ext ω; simp [Prod.ext_iff]
  rw [hset, hπ.mnl_law t s i]; ring

/-- Expected realized single-period profit equals expected assortment revenue `E[R(S_t)]`. -/
theorem integral_choiceProfit_eq_assortmentRevenue
    (hπ : IsAdmissiblePolicy model K C₀ P S choice) (t : Fin T) :
    ∫ ω, choiceProfit model (choice t ω) ∂P = ∫ ω, assortmentRevenue model (S t ω) ∂P := by
  rw [integral_choice_eq_sum_mnlChoiceProb model hπ t (choiceProfit model) (choiceProfit_none _)]
  exact integral_congr_ae (Filter.Eventually.of_forall fun ω ↦ by
    simp [assortmentRevenue_eq_sum_mul])

/-- Expected realized single-period consumption of resource `j` equals `E[(Aᵀ ν(S_t))_j]`. -/
theorem integral_choiceResourceUse_eq_assortmentResourceUse
    (hπ : IsAdmissiblePolicy model K C₀ P S choice) (t : Fin T) (j : Fin M) :
    ∫ ω, choiceResourceUse model (choice t ω) j ∂P =
      ∫ ω, assortmentResourceUse model (S t ω) j ∂P := by
  rw [integral_choice_eq_sum_mnlChoiceProb model hπ t
    (fun c ↦ choiceResourceUse model c j) (choiceResourceUse_none _ j)]
  exact integral_congr_ae (Filter.Eventually.of_forall fun ω ↦ by
    simp [assortmentResourceUse_apply])

end SinglePeriod

variable {N M : ℕ} (model : MNLAssortmentModel N M)

/-- Assortments `𝒮 = {S ⊆ Fin N | |S| ≤ K}` respecting capacity `K`. -/
abbrev ValidAssortment (N K : ℕ) : Type := {S : Finset (Fin N) // S.card ≤ K}

/-- Probability simplex `Δ^𝒮` over valid assortments of cardinality at most `K`. -/
def AssortmentSimplex (N K : ℕ) (q : ValidAssortment N K → ℝ) : Prop :=
  (∀ S, 0 ≤ q S) ∧ ∑ S : ValidAssortment N K, q S = 1

lemma assortmentSimplex_def (N K : ℕ) (q : ValidAssortment N K → ℝ) :
    AssortmentSimplex N K q = ((∀ S, 0 ≤ q S) ∧ ∑ S : ValidAssortment N K, q S = 1) := by rfl

@[simp]
lemma assortmentSimplex_iff (N K : ℕ) (q : ValidAssortment N K → ℝ) :
    AssortmentSimplex N K q ↔ (∀ S, 0 ≤ q S) ∧ ∑ S : ValidAssortment N K, q S = 1 := by rfl

/-- Feasibility of an assortment distribution `q ∈ Δ^𝒮` in the alternative fluid LP `OPT_1`. -/
def AssortmentDistFeasible (K : ℕ) (γ₀ : Fin M → ℝ) (q : ValidAssortment N K → ℝ) : Prop :=
  AssortmentSimplex N K q ∧
    ∀ j : Fin M, ∑ S : ValidAssortment N K, q S * assortmentResourceUse model S.1 j ≤ γ₀ j

lemma assortmentDistFeasible_def (K : ℕ) (γ₀ : Fin M → ℝ) (q : ValidAssortment N K → ℝ) :
    AssortmentDistFeasible model K γ₀ q =
      (AssortmentSimplex N K q ∧
        ∀ j : Fin M, ∑ S : ValidAssortment N K, q S * assortmentResourceUse model S.1 j ≤ γ₀ j) :=
  by rfl

@[simp]
lemma assortmentDistFeasible_iff (K : ℕ) (γ₀ : Fin M → ℝ) (q : ValidAssortment N K → ℝ) :
    AssortmentDistFeasible model K γ₀ q ↔
      AssortmentSimplex N K q ∧
        ∀ j : Fin M, ∑ S : ValidAssortment N K, q S * assortmentResourceUse model S.1 j ≤ γ₀ j :=
  by rfl

/-- Expected per-period revenue `∑_{S ∈ 𝒮} q_S R(S)` of an assortment distribution `q`. -/
noncomputable def assortmentDistObj (K : ℕ) (q : ValidAssortment N K → ℝ) : ℝ :=
  ∑ S : ValidAssortment N K, q S * assortmentRevenue model S.1

lemma assortmentDistObj_def (K : ℕ) (q : ValidAssortment N K → ℝ) :
    assortmentDistObj model K q =
      ∑ S : ValidAssortment N K, q S * assortmentRevenue model S.1 := by rfl

/-- Optimal objective value `OPT_1` of the assortment-distribution fluid LP. -/
noncomputable def assortmentDistOptVal (K : ℕ) (γ₀ : Fin M → ℝ) : ℝ :=
  sSup (assortmentDistObj model K '' {q | AssortmentDistFeasible model K γ₀ q})

lemma assortmentDistOptVal_def (K : ℕ) (γ₀ : Fin M → ℝ) :
    assortmentDistOptVal model K γ₀ =
      sSup (assortmentDistObj model K '' {q | AssortmentDistFeasible model K γ₀ q}) := by rfl

private lemma assortmentDistFeasible_empty {K : ℕ} {γ₀ : Fin M → ℝ} (hγ₀ : ∀ j, 0 ≤ γ₀ j) :
    AssortmentDistFeasible model K γ₀ (fun S ↦ if S = ⟨∅, Nat.zero_le K⟩ then 1 else 0) :=
  ⟨⟨fun _ ↦ by dsimp only; split_ifs <;> norm_num, by simp⟩, fun j ↦ by
    simpa [assortmentResourceUse_apply, mnlChoiceProb_apply] using hγ₀ j⟩

private lemma bddAbove_assortmentDistObj (K : ℕ) (γ₀ : Fin M → ℝ) :
    BddAbove (assortmentDistObj model K '' {q | AssortmentDistFeasible model K γ₀ q}) :=
  ⟨1, by rintro _ ⟨q, hq, rfl⟩; rw [assortmentDistObj_def, ← hq.1.2]
         exact Finset.sum_le_sum fun S _ ↦
           mul_le_of_le_one_right (hq.1.1 S) (assortmentRevenue_lt_one model S.1).le⟩

/-- Total expected assortment revenue of any admissible policy over `T` periods with initial
inventory `T • γ₀` is bounded above by `T * OPT_1`. -/
theorem integral_sum_assortmentRevenue_le_assortmentDistOptVal {K : ℕ} {γ₀ : Fin M → ℝ}
    (hγ₀ : ∀ j, 0 ≤ γ₀ j) {T : ℕ} {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {S : Fin T → Ω → Finset (Fin N)}
    {choice : Fin T → Ω → Option (Fin N)}
    (hπ : IsAdmissiblePolicy model K (fun j ↦ (T : ℝ) * γ₀ j) P S choice) :
    ∫ ω, (∑ t : Fin T, assortmentRevenue model (S t ω)) ∂P ≤
      (T : ℝ) * assortmentDistOptVal model K γ₀ := by
  rcases Nat.eq_zero_or_pos T with rfl | hTpos
  · simp
  have hT : (0 : ℝ) < (T : ℝ) := Nat.cast_pos.mpr hTpos
  have hTne : (T : ℝ) ≠ 0 := hT.ne'
  have hmeasV : ∀ (t : Fin T) (s : ValidAssortment N K),
      MeasurableSet {ω | (⟨S t ω, hπ.card_le t ω⟩ : ValidAssortment N K) = s} :=
    fun t s ↦ by simpa [Subtype.ext_iff] using hπ.measurableSet_assortment t s.1
  let qHat : ValidAssortment N K → ℝ :=
    fun s ↦ (1 / (T : ℝ)) * ∑ t : Fin T, P.real {ω | S t ω = s.1}
  have hqHat_sum : ∀ g : Finset (Fin N) → ℝ, ∑ s : ValidAssortment N K, qHat s * g s.1 =
      (1 / (T : ℝ)) * ∑ t : Fin T, ∫ ω, g (S t ω) ∂P := fun g ↦ by
    dsimp only [qHat]
    calc _ = (1 / (T : ℝ)) * ∑ t : Fin T, ∑ s : ValidAssortment N K,
            P.real {ω | S t ω = s.1} * g s.1 := by
          simp only [Finset.sum_mul, Finset.mul_sum]; rw [Finset.sum_comm]
          exact Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦ by ring
      _ = (1 / (T : ℝ)) * ∑ t : Fin T, ∫ ω, g (S t ω) ∂P := by
          congr 1; refine Finset.sum_congr rfl fun t _ ↦ ?_
          simpa [Subtype.ext_iff] using ((integrable_and_integral_comp_fintype P (hmeasV t)
            (fun s : ValidAssortment N K ↦ g s.1)).2).symm
  have huniv : P.real Set.univ = 1 := by simp [Measure.real]
  have hqHat_feas : AssortmentDistFeasible model K γ₀ qHat := by
    refine ⟨⟨fun _ ↦ mul_nonneg (one_div_nonneg.mpr hT.le)
      (Finset.sum_nonneg fun _ _ ↦ measureReal_nonneg), ?_⟩, fun j ↦ ?_⟩
    · simpa [huniv, hTne] using hqHat_sum (fun _ ↦ 1)
    · rw [hqHat_sum (fun s ↦ assortmentResourceUse model s j)]
      have hch : (∑ t : Fin T, ∫ ω, assortmentResourceUse model (S t ω) j ∂P) =
          ∫ ω, (∑ t : Fin T, choiceResourceUse model (choice t ω) j) ∂P := by
        rw [integral_sum_finset Finset.univ fun t _ ↦ hπ.integrable_choiceResourceUse model t j]
        exact Finset.sum_congr rfl fun t _ ↦
          (integral_choiceResourceUse_eq_assortmentResourceUse model hπ t j).symm
      rw [hch]
      have hle : ∫ ω, (∑ t : Fin T, choiceResourceUse model (choice t ω) j) ∂P ≤
          (T : ℝ) * γ₀ j := by
        simpa [huniv] using integral_mono
          (integrable_sum_finset Finset.univ fun t _ ↦ hπ.integrable_choiceResourceUse model t j)
          (integrable_const _)
          (fun ω ↦ hπ.sum_choiceResourceUse_le model (fun j' ↦ mul_nonneg hT.le (hγ₀ j')) ω j)
      exact (mul_le_mul_of_nonneg_left hle (one_div_nonneg.mpr hT.le)).trans_eq
        (by field_simp [hTne])
  have hobj : ∫ ω, (∑ t : Fin T, assortmentRevenue model (S t ω)) ∂P =
      (T : ℝ) * assortmentDistObj model K qHat := by
    rw [assortmentDistObj_def, hqHat_sum (assortmentRevenue model),
      integral_sum_finset Finset.univ fun t _ ↦ hπ.integrable_assortmentRevenue model t]
    field_simp [hTne]
  rw [hobj]
  exact mul_le_mul_of_nonneg_left
    (le_csSup (bddAbove_assortmentDistObj model K γ₀) ⟨qHat, hqHat_feas, rfl⟩) hT.le

/-- Total expected realized profit of any admissible policy over `T` periods with initial
inventory `T • γ₀` is bounded above by `T * OPT_1`. -/
theorem integral_sum_choiceProfit_le_assortmentDistOptVal {K : ℕ} {γ₀ : Fin M → ℝ}
    (hγ₀ : ∀ j, 0 ≤ γ₀ j) {T : ℕ} {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {S : Fin T → Ω → Finset (Fin N)}
    {choice : Fin T → Ω → Option (Fin N)}
    (hπ : IsAdmissiblePolicy model K (fun j ↦ (T : ℝ) * γ₀ j) P S choice) :
    ∫ ω, (∑ t : Fin T, choiceProfit model (choice t ω)) ∂P ≤
      (T : ℝ) * assortmentDistOptVal model K γ₀ := by
  rw [integral_sum_finset Finset.univ fun t _ ↦ hπ.integrable_choiceProfit model t]
  have heq : (∑ t : Fin T, ∫ ω, choiceProfit model (choice t ω) ∂P) =
      ∫ ω, (∑ t : Fin T, assortmentRevenue model (S t ω)) ∂P := by
    rw [integral_sum_finset Finset.univ fun t _ ↦ hπ.integrable_assortmentRevenue model t]
    exact Finset.sum_congr rfl fun t _ ↦ integral_choiceProfit_eq_assortmentRevenue model hπ t
  exact heq ▸ integral_sum_assortmentRevenue_le_assortmentDistOptVal model hγ₀ hπ

end AlternativeFluidLP

/-! ### Lagrangian dual functions `g_1, g_2, g_3` and dual equivalence -/

section LagrangianDuals

variable {N M : ℕ} (model : MNLAssortmentModel N M)

/-- Fractional capacity domain `𝒳 = {x ∈ [0, 1]^N | ∑_i x_i ≤ K}`. -/
def FracAssortmentDom (N K : ℕ) (x : Fin N → ℝ) : Prop :=
  (∀ i, 0 ≤ x i ∧ x i ≤ 1) ∧ ∑ i : Fin N, x i ≤ (K : ℝ)

lemma fracAssortmentDom_def (N K : ℕ) (x : Fin N → ℝ) :
    FracAssortmentDom N K x = ((∀ i, 0 ≤ x i ∧ x i ≤ 1) ∧ ∑ i : Fin N, x i ≤ (K : ℝ)) := by rfl

@[simp]
lemma fracAssortmentDom_iff (N K : ℕ) (x : Fin N → ℝ) :
    FracAssortmentDom N K x ↔ (∀ i, 0 ≤ x i ∧ x i ≤ 1) ∧ ∑ i : Fin N, x i ≤ (K : ℝ) := by rfl

/-- Charnes–Cooper polytope `𝒵 = {(z, t) | ∑ v_i z_i + t = 1, z ≥ 0, t ≥ 0, z ≤ t, ∑ z_i ≤ K t}`.
-/
def FluidCCDom (K : ℕ) (zt : (Fin N → ℝ) × ℝ) : Prop :=
  (∑ i : Fin N, model.v i * zt.1 i) + zt.2 = 1 ∧ (∀ i, 0 ≤ zt.1 i) ∧ 0 ≤ zt.2 ∧
    (∀ i, zt.1 i ≤ zt.2) ∧ ∑ i : Fin N, zt.1 i ≤ (K : ℝ) * zt.2

lemma fluidCCDom_def (K : ℕ) (zt : (Fin N → ℝ) × ℝ) :
    FluidCCDom model K zt =
      ((∑ i : Fin N, model.v i * zt.1 i) + zt.2 = 1 ∧ (∀ i, 0 ≤ zt.1 i) ∧ 0 ≤ zt.2 ∧
        (∀ i, zt.1 i ≤ zt.2) ∧ ∑ i : Fin N, zt.1 i ≤ (K : ℝ) * zt.2) := by rfl

@[simp]
lemma fluidCCDom_iff (K : ℕ) (zt : (Fin N → ℝ) × ℝ) :
    FluidCCDom model K zt ↔
      (∑ i : Fin N, model.v i * zt.1 i) + zt.2 = 1 ∧ (∀ i, 0 ≤ zt.1 i) ∧ 0 ≤ zt.2 ∧
        (∀ i, zt.1 i ≤ zt.2) ∧ ∑ i : Fin N, zt.1 i ≤ (K : ℝ) * zt.2 := by rfl

/-- Every pair `(z, t)` in the Charnes–Cooper polytope `𝒵` satisfies `0 < t`. -/
theorem FluidCCDom.snd_pos {K : ℕ} {zt : (Fin N → ℝ) × ℝ} (hzt : FluidCCDom model K zt) :
    0 < zt.2 := by
  rcases hzt with ⟨hsum, hz0, ht0, hzt_le, _⟩
  rcases lt_or_eq_of_le ht0 with ht | ht_zero
  · exact ht
  · exfalso
    have hz_eq : ∀ i, zt.1 i = 0 := fun i ↦ le_antisymm (ht_zero ▸ hzt_le i) (hz0 i)
    simp [hz_eq, ← ht_zero] at hsum

private lemma fluidCCDom_of_frac (K : ℕ) {x : Fin N → ℝ} (hx : FracAssortmentDom N K x) :
    FluidCCDom model K (fun i ↦ x i / mnlDenom model x, 1 / mnlDenom model x) := by
  have hden : 0 < mnlDenom model x := mnlDenom_pos model fun i ↦ (hx.1 i).1
  refine ⟨?_, fun i ↦ div_nonneg (hx.1 i).1 hden.le, one_div_nonneg.mpr hden.le,
    fun i ↦ div_le_div_of_nonneg_right (hx.1 i).2 hden.le,
    by rw [← Finset.sum_div, mul_one_div]; exact div_le_div_of_nonneg_right hx.2 hden.le⟩
  have hsum : (∑ i : Fin N, model.v i * (x i / mnlDenom model x)) + 1 / mnlDenom model x =
      mnlDenom model x / mnlDenom model x := by
    rw [mnlDenom_def, add_div, add_comm, Finset.sum_div]
    congr 1; exact Finset.sum_congr rfl fun i _ ↦ (mul_div_assoc (model.v i) (x i) _).symm
  rw [hsum, div_self hden.ne']

private lemma fracAssortmentDom_and_denom_of_cc (K : ℕ) {zt : (Fin N → ℝ) × ℝ}
    (hzt : FluidCCDom model K zt) :
    FracAssortmentDom N K (fun i ↦ zt.1 i / zt.2) ∧
      mnlDenom model (fun i ↦ zt.1 i / zt.2) = 1 / zt.2 := by
  have ht : 0 < zt.2 := hzt.snd_pos model
  refine ⟨⟨fun i ↦ ⟨div_nonneg (hzt.2.1 i) ht.le, (div_le_one ht).mpr (hzt.2.2.2.1 i)⟩,
    by rw [← Finset.sum_div, div_le_iff₀ ht]; exact hzt.2.2.2.2⟩, ?_⟩
  rw [mnlDenom_def]
  have hcalc : 1 + ∑ i : Fin N, model.v i * (zt.1 i / zt.2) =
      ((∑ i : Fin N, model.v i * zt.1 i) + zt.2) / zt.2 := by
    rw [add_div, div_self ht.ne', add_comm, Finset.sum_div]
    congr 1; exact Finset.sum_congr rfl fun i _ ↦ (mul_div_assoc _ _ _).symm
  rw [hcalc, hzt.1]

/-- Lagrangian dual function `g_1(λ)` of the assortment-distribution LP `OPT_1`. -/
noncomputable def dualG1 (K : ℕ) (γ₀ lam : Fin M → ℝ) : ℝ :=
  sSup ((fun S : Finset (Fin N) ↦
    assortmentRevenue model S - (∑ j : Fin M, lam j * assortmentResourceUse model S j) +
      ∑ j : Fin M, lam j * γ₀ j) '' {S | S.card ≤ K})

lemma dualG1_def (K : ℕ) (γ₀ lam : Fin M → ℝ) :
    dualG1 model K γ₀ lam =
      sSup ((fun S : Finset (Fin N) ↦
        assortmentRevenue model S - (∑ j : Fin M, lam j * assortmentResourceUse model S j) +
          ∑ j : Fin M, lam j * γ₀ j) '' {S | S.card ≤ K}) := by rfl

/-- Lagrangian dual function `g_2(λ)` of the fractional fluid approximation `Φ(γ₀)`. -/
noncomputable def dualG2 (K : ℕ) (γ₀ lam : Fin M → ℝ) : ℝ :=
  sSup ((fun x : Fin N → ℝ ↦
    (∑ i : Fin N, (model.r i - ∑ j : Fin M, model.A i j * lam j) * model.v i * x i) /
      mnlDenom model x + ∑ j : Fin M, lam j * γ₀ j) '' {x | FracAssortmentDom N K x})

lemma dualG2_def (K : ℕ) (γ₀ lam : Fin M → ℝ) :
    dualG2 model K γ₀ lam =
      sSup ((fun x : Fin N → ℝ ↦
        (∑ i : Fin N, (model.r i - ∑ j : Fin M, model.A i j * lam j) * model.v i * x i) /
          mnlDenom model x + ∑ j : Fin M, lam j * γ₀ j) '' {x | FracAssortmentDom N K x}) := by
  rfl

/-- Lagrangian dual function `g_3(λ)` of the Charnes–Cooper LP reformulation over `𝒵`. -/
noncomputable def dualG3 (K : ℕ) (γ₀ lam : Fin M → ℝ) : ℝ :=
  sSup ((fun zt : (Fin N → ℝ) × ℝ ↦
    (∑ i : Fin N, (model.r i - ∑ j : Fin M, model.A i j * lam j) * model.v i * zt.1 i) +
      ∑ j : Fin M, lam j * γ₀ j) '' {zt | FluidCCDom model K zt})

lemma dualG3_def (K : ℕ) (γ₀ lam : Fin M → ℝ) :
    dualG3 model K γ₀ lam =
      sSup ((fun zt : (Fin N → ℝ) × ℝ ↦
        (∑ i : Fin N, (model.r i - ∑ j : Fin M, model.A i j * lam j) * model.v i * zt.1 i) +
          ∑ j : Fin M, lam j * γ₀ j) '' {zt | FluidCCDom model K zt}) := by rfl

/-- Simplex representation of `g_1(λ)` as the maximum of the Lagrangian over `q ∈ Δ^𝒮`. -/
theorem dualG1_eq_sSup_simplex (K : ℕ) (γ₀ lam : Fin M → ℝ) :
    dualG1 model K γ₀ lam =
      sSup ((fun q : ValidAssortment N K → ℝ ↦
        (∑ S : ValidAssortment N K, q S * assortmentRevenue model S.1) -
          ∑ j : Fin M, lam j *
            ((∑ S : ValidAssortment N K, q S * assortmentResourceUse model S.1 j) - γ₀ j)) ''
        {q | AssortmentSimplex N K q}) := by
  let f : ValidAssortment N K → ℝ := fun S ↦
    assortmentRevenue model S.1 - (∑ j : Fin M, lam j * assortmentResourceUse model S.1 j) +
      ∑ j : Fin M, lam j * γ₀ j
  obtain ⟨SStar, _, hmax⟩ :=
    Finset.exists_max_image Finset.univ f ⟨⟨∅, Nat.zero_le K⟩, Finset.mem_univ _⟩
  have hlin : ∀ q : ValidAssortment N K → ℝ, AssortmentSimplex N K q →
      (∑ S : ValidAssortment N K, q S * assortmentRevenue model S.1) -
        ∑ j : Fin M, lam j *
          ((∑ S : ValidAssortment N K, q S * assortmentResourceUse model S.1 j) - γ₀ j) =
        ∑ S : ValidAssortment N K, q S * f S := fun q hq ↦ by
    have h1 : ∑ S : ValidAssortment N K, q S * f S =
        (∑ S : ValidAssortment N K, q S * assortmentRevenue model S.1) -
          (∑ S : ValidAssortment N K, ∑ j : Fin M,
            q S * (lam j * assortmentResourceUse model S.1 j)) +
          (∑ S : ValidAssortment N K, q S) * ∑ j : Fin M, lam j * γ₀ j := by
      simp only [f, mul_add, mul_sub, Finset.sum_add_distrib, Finset.sum_sub_distrib,
        ← Finset.sum_mul]
      congr 2; exact Finset.sum_congr rfl fun _ _ ↦ Finset.mul_sum _ _ _
    have h2 : ∑ j : Fin M, lam j *
          ((∑ S : ValidAssortment N K, q S * assortmentResourceUse model S.1 j) - γ₀ j) =
        (∑ S : ValidAssortment N K, ∑ j : Fin M,
          q S * (lam j * assortmentResourceUse model S.1 j)) - ∑ j : Fin M, lam j * γ₀ j := by
      simp only [mul_sub, Finset.sum_sub_distrib, Finset.mul_sum]
      congr 1; rw [Finset.sum_comm]
      exact Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦ by ring
    rw [hq.2, one_mul] at h1; linarith
  have hG1 : dualG1 model K γ₀ lam = f SStar := by
    rw [dualG1_def]
    refine le_antisymm (csSup_le ⟨f ⟨∅, Nat.zero_le K⟩, ∅, Nat.zero_le K, rfl⟩ ?_)
      (le_csSup ⟨f SStar, ?_⟩ ⟨SStar.1, SStar.2, rfl⟩) <;>
      { rintro _ ⟨S, hS, rfl⟩; exact hmax ⟨S, hS⟩ (Finset.mem_univ _) }
  rw [hG1]
  let qStar : ValidAssortment N K → ℝ := fun S ↦ if S = SStar then 1 else 0
  have hqStar : AssortmentSimplex N K qStar :=
    ⟨fun _ ↦ by dsimp only [qStar]; split_ifs <;> norm_num, by simp [qStar]⟩
  have hle : ∀ q, AssortmentSimplex N K q → (∑ S, q S * assortmentRevenue model S.1) -
      ∑ j, lam j * ((∑ S, q S * assortmentResourceUse model S.1 j) - γ₀ j) ≤ f SStar :=
    fun q hq ↦ by
      rw [hlin q hq, ← one_mul (f SStar), ← hq.2, Finset.sum_mul]
      exact Finset.sum_le_sum fun S _ ↦
        mul_le_mul_of_nonneg_left (hmax S (Finset.mem_univ _)) (hq.1 S)
  refine le_antisymm ?_ (csSup_le ⟨_, qStar, hqStar, rfl⟩ fun _ ⟨q, hq, hEq⟩ ↦ hEq ▸ hle q hq)
  refine le_csSup ⟨f SStar, fun _ ⟨q, hq, hEq⟩ ↦ hEq ▸ hle q hq⟩ ⟨qStar, hqStar, ?_⟩
  dsimp only; rw [hlin qStar hqStar]; simp [qStar]

/-- Reduced-profit fractional representation of `g_1(λ)` over assortments `|S| ≤ K`. -/
theorem dualG1_eq_sSup_reduced (K : ℕ) (γ₀ lam : Fin M → ℝ) :
    dualG1 model K γ₀ lam =
      sSup ((fun S : Finset (Fin N) ↦
        (∑ i ∈ S, (model.r i - ∑ j : Fin M, model.A i j * lam j) * model.v i) /
          assortmentDenom model S + ∑ j : Fin M, lam j * γ₀ j) '' {S | S.card ≤ K}) := by
  rw [dualG1_def]; congr 1; ext y
  refine exists_congr fun S ↦ and_congr_right fun _ ↦ ?_
  dsimp only
  have hres : (∑ j : Fin M, lam j * assortmentResourceUse model S j) =
      (∑ i ∈ S, (∑ j : Fin M, model.A i j * lam j) * model.v i) / assortmentDenom model S := by
    rw [Finset.sum_div]; simp only [assortmentResourceUse_apply, Finset.mul_sum]
    rw [Finset.sum_comm, ← Finset.sum_subset (Finset.subset_univ S)]
    · refine Finset.sum_congr rfl fun i hi ↦ ?_
      simp only [mnlChoiceProb_apply, hi, ↓reduceIte, Finset.sum_mul, Finset.sum_div]
      exact Finset.sum_congr rfl fun _ _ ↦ by ring
    · intro i _ hi; simp [mnlChoiceProb_apply, hi]
  have hsub : assortmentRevenue model S - ∑ j : Fin M, lam j * assortmentResourceUse model S j =
      (∑ i ∈ S, (model.r i - ∑ j : Fin M, model.A i j * lam j) * model.v i) /
        assortmentDenom model S := by
    rw [assortmentRevenue_def, hres, ← sub_div, ← Finset.sum_sub_distrib]
    congr 1; exact Finset.sum_congr rfl fun _ _ ↦ by ring
  rw [hsub]

/-- Lagrangian representation of `g_2(λ)` over `x ∈ 𝒳`. -/
theorem dualG2_eq_sSup_lagrangian (K : ℕ) (γ₀ lam : Fin M → ℝ) :
    dualG2 model K γ₀ lam =
      sSup ((fun x : Fin N → ℝ ↦
        fluidRevenue model x - ∑ j : Fin M, lam j * (fluidResourceUse model x j - γ₀ j)) ''
        {x | FracAssortmentDom N K x}) := by
  rw [dualG2_def]; congr 1; ext y
  refine exists_congr fun x ↦ and_congr_right fun _ ↦ ?_
  dsimp only
  have hcalc : (∑ i : Fin N, (model.r i - ∑ j : Fin M, model.A i j * lam j) * model.v i * x i) /
        mnlDenom model x + ∑ j : Fin M, lam j * γ₀ j =
      fluidRevenue model x - ∑ j : Fin M, lam j * (fluidResourceUse model x j - γ₀ j) := by
    rw [fluidRevenue_def]
    simp only [fluidResourceUse_apply, fluidPurchaseProb_apply, mul_sub, Finset.sum_sub_distrib,
      Finset.mul_sum]
    rw [Finset.sum_comm]; simp only [mul_div_assoc', ← Finset.sum_div]
    have hnum : (∑ i : Fin N, (model.r i - ∑ j : Fin M, model.A i j * lam j) * model.v i * x i) =
        (∑ i : Fin N, model.r i * model.v i * x i) -
          ∑ i : Fin N, ∑ j : Fin M, lam j * (model.A i j * (model.v i * x i)) := by
      rw [← Finset.sum_sub_distrib]; refine Finset.sum_congr rfl fun i _ ↦ ?_
      simp only [sub_mul, Finset.sum_mul]; congr 1
      exact Finset.sum_congr rfl fun _ _ ↦ by ring
    rw [hnum, sub_div]; ring
  rw [hcalc]

/-- Lagrangian representation of `g_3(λ)` over `(z, t) ∈ 𝒵`. -/
theorem dualG3_eq_sSup_lagrangian (K : ℕ) (γ₀ lam : Fin M → ℝ) :
    dualG3 model K γ₀ lam =
      sSup ((fun zt : (Fin N → ℝ) × ℝ ↦
        (∑ i : Fin N, model.r i * model.v i * zt.1 i) -
          ∑ j : Fin M, lam j *
            ((∑ i : Fin N, (model.A i j - γ₀ j) * model.v i * zt.1 i) - γ₀ j * zt.2)) ''
        {zt | FluidCCDom model K zt}) := by
  rw [dualG3_def]; congr 1; ext y
  refine exists_congr fun zt ↦ and_congr_right fun hzt ↦ ?_
  dsimp only; rw [Set.mem_ofPred_eq, fluidCCDom_iff] at hzt
  have h1 : zt.2 = 1 - ∑ i : Fin N, model.v i * zt.1 i := by linarith [hzt.1]
  have hterm : ∑ j : Fin M, lam j *
        ((∑ i : Fin N, (model.A i j - γ₀ j) * model.v i * zt.1 i) - γ₀ j * zt.2) =
      (∑ i : Fin N, (∑ j : Fin M, model.A i j * lam j) * model.v i * zt.1 i) -
        ∑ j : Fin M, lam j * γ₀ j := by
    have hinner : ∀ j : Fin M,
        (∑ i : Fin N, (model.A i j - γ₀ j) * model.v i * zt.1 i) - γ₀ j * zt.2 =
        (∑ i : Fin N, model.A i j * model.v i * zt.1 i) - γ₀ j := fun j ↦ by
      rw [h1]
      have hexp : ∑ i : Fin N, (model.A i j - γ₀ j) * model.v i * zt.1 i =
          (∑ i : Fin N, model.A i j * model.v i * zt.1 i) -
            γ₀ j * ∑ i : Fin N, model.v i * zt.1 i := by
        simp only [sub_mul, Finset.sum_sub_distrib, Finset.mul_sum]; congr 1
        exact Finset.sum_congr rfl fun _ _ ↦ by ring
      linarith
    simp only [hinner, mul_sub, Finset.sum_sub_distrib, Finset.mul_sum]
    congr 1; rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun i _ ↦ ?_
    simp only [Finset.sum_mul]; exact Finset.sum_congr rfl fun _ _ ↦ by ring
  have hnum : (∑ i : Fin N, (model.r i - ∑ j : Fin M, model.A i j * lam j) * model.v i * zt.1 i) =
      (∑ i : Fin N, model.r i * model.v i * zt.1 i) -
        ∑ i : Fin N, (∑ j : Fin M, model.A i j * lam j) * model.v i * zt.1 i := by
    simp only [sub_mul, Finset.sum_sub_distrib]
  have hcalc :
      (∑ i : Fin N, (model.r i - ∑ j : Fin M, model.A i j * lam j) * model.v i * zt.1 i) +
        ∑ j : Fin M, lam j * γ₀ j =
      (∑ i : Fin N, model.r i * model.v i * zt.1 i) -
        ∑ j : Fin M, lam j *
          ((∑ i : Fin N, (model.A i j - γ₀ j) * model.v i * zt.1 i) - γ₀ j * zt.2) := by
    linarith
  rw [hcalc]

private lemma continuous_sum_finset {X ι : Type*} [TopologicalSpace X] (s : Finset ι)
    {f : ι → X → ℝ} (hf : ∀ i ∈ s, Continuous (f i)) :
    Continuous (fun x ↦ ∑ i ∈ s, f i x) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using continuous_const
  | insert a s ha ih =>
    simp only [Finset.sum_insert ha]
    exact (hf a (Finset.mem_insert_self a s)).add
      (ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi))

private lemma isCompact_fracAssortmentDom (N K : ℕ) :
    IsCompact {x : Fin N → ℝ | FracAssortmentDom N K x} := by
  have heq : {x : Fin N → ℝ | FracAssortmentDom N K x} =
      Set.pi Set.univ (fun _ : Fin N ↦ Set.Icc (0 : ℝ) 1) ∩
        {x : Fin N → ℝ | ∑ i : Fin N, x i ≤ (K : ℝ)} := by
    ext x; simp only [Set.mem_ofPred_eq, Set.mem_inter_iff, Set.mem_univ_pi, Set.mem_Icc,
      fracAssortmentDom_iff]
  exact heq ▸ (isCompact_univ_pi fun _ ↦ isCompact_Icc).inter_right
    (isClosed_le (continuous_sum_finset _ fun i _ ↦ continuous_apply i) continuous_const)

private lemma exists_topK_subset {α : Type*} [DecidableEq α] (P : Finset α) (ς : α → ℝ) :
    ∀ k : ℕ, k ≤ P.card → ∃ S ⊆ P, S.card = k ∧ ∀ i ∈ S, ∀ j ∈ P \ S, ς j ≤ ς i
  | 0, _ => ⟨∅, Finset.empty_subset P, Finset.card_empty, by simp⟩
  | k + 1, hk => by
    obtain ⟨S₀, hS₀P, hcard₀, htop₀⟩ := exists_topK_subset P ς k (Nat.le_of_succ_le hk)
    have hdiff : (P \ S₀).Nonempty := Finset.nonempty_iff_ne_empty.mpr fun hemp ↦ by
      have := Finset.card_le_card (Finset.sdiff_eq_empty_iff_subset.mp hemp); omega
    obtain ⟨m, hm, hmax⟩ := Finset.exists_max_image (P \ S₀) ς hdiff
    obtain ⟨hmP, hmS₀⟩ := Finset.mem_sdiff.mp hm
    refine ⟨insert m S₀, Finset.insert_subset hmP hS₀P, Finset.card_insert_of_notMem hmS₀ ▸
      congrArg (· + 1) hcard₀, fun i hi j hj ↦ ?_⟩
    obtain ⟨hjP, hjIns⟩ := Finset.mem_sdiff.mp hj
    have hjS₀ : j ∈ P \ S₀ :=
      Finset.mem_sdiff.mpr ⟨hjP, fun h ↦ hjIns (Finset.mem_insert_of_mem h)⟩
    rcases Finset.mem_insert.mp hi with rfl | hiS₀
    · exact hmax j hjS₀
    · exact htop₀ i hiS₀ j hjS₀

private lemma exists_finset_card_le_sum_ge (N K : ℕ) (ς x : Fin N → ℝ)
    (hx : FracAssortmentDom N K x) :
    ∃ S : Finset (Fin N), S.card ≤ K ∧ ∑ i : Fin N, ς i * x i ≤ ∑ i ∈ S, ς i := by
  let P : Finset (Fin N) := Finset.univ.filter fun i ↦ 0 ≤ ς i
  have hleP : ∑ i : Fin N, ς i * x i ≤ ∑ i ∈ P, ς i * x i := by
    rw [← Finset.sum_filter_add_sum_filter_not Finset.univ (fun i ↦ 0 ≤ ς i)]
    linarith [Finset.sum_nonpos (s := Finset.univ.filter fun i ↦ ¬ 0 ≤ ς i) fun i hi ↦
      mul_nonpos_of_nonpos_of_nonneg (not_le.mp (Finset.mem_filter.mp hi).2).le (hx.1 i).1]
  have hsumP : ∑ i ∈ P, x i ≤ (K : ℝ) :=
    (Finset.sum_le_univ_sum_of_nonneg fun i ↦ (hx.1 i).1).trans hx.2
  rcases le_or_gt P.card K with hPK | hKP
  · exact ⟨P, hPK, hleP.trans (Finset.sum_le_sum fun i hi ↦
      mul_le_of_le_one_right (Finset.mem_filter.mp hi).2 (hx.1 i).2)⟩
  · rcases Nat.eq_zero_or_pos K with rfl | hKpos
    · have hx0 : ∀ i ∈ P, x i = 0 :=
        (Finset.sum_eq_zero_iff_of_nonneg fun i _ ↦ (hx.1 i).1).mp
          (le_antisymm (by simpa using hsumP) (Finset.sum_nonneg fun i _ ↦ (hx.1 i).1))
      exact ⟨∅, le_rfl, hleP.trans (by simp +contextual [hx0])⟩
    · obtain ⟨S, hSP, hcard, htop⟩ := exists_topK_subset P ς K hKP.le
      obtain ⟨i₀, hi₀S, hmin⟩ := Finset.exists_min_image S ς (Finset.card_pos.mp (hcard ▸ hKpos))
      refine ⟨S, hcard.le, hleP.trans ?_⟩
      have hsplit : ∑ i ∈ P, ς i * x i =
          (∑ i ∈ P, (ς i - ς i₀) * x i) + ς i₀ * ∑ i ∈ P, x i := by
        rw [Finset.mul_sum, ← Finset.sum_add_distrib]
        exact Finset.sum_congr rfl fun _ _ ↦ by ring
      have hpart : ∑ i ∈ P, (ς i - ς i₀) * x i ≤ (∑ i ∈ S, ς i) - (K : ℝ) * ς i₀ := by
        rw [← Finset.sum_sdiff hSP]
        have hdiff_le : ∑ i ∈ P \ S, (ς i - ς i₀) * x i ≤ 0 :=
          Finset.sum_nonpos fun j hj ↦
            mul_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr (htop i₀ hi₀S j hj)) (hx.1 j).1
        have hS_le : ∑ i ∈ S, (ς i - ς i₀) * x i ≤ (∑ i ∈ S, ς i) - (K : ℝ) * ς i₀ :=
          (Finset.sum_le_sum fun i hi ↦
            mul_le_of_le_one_right (sub_nonneg.mpr (hmin i hi)) (hx.1 i).2).trans_eq
            (by simp [Finset.sum_sub_distrib, hcard])
        linarith
      linarith [mul_le_mul_of_nonneg_left hsumP (Finset.mem_filter.mp (hSP hi₀S)).2]

/-- Pointwise equality `g_1(λ) = g_2(λ)` between the assortment-distribution and fractional dual
functions. -/
theorem dualG1_eq_dualG2 (K : ℕ) (γ₀ lam : Fin M → ℝ) :
    dualG1 model K γ₀ lam = dualG2 model K γ₀ lam := by
  let w : Fin N → ℝ := fun i ↦ (model.r i - ∑ j : Fin M, model.A i j * lam j) * model.v i
  let c₀ : ℝ := ∑ j : Fin M, lam j * γ₀ j
  let fX : (Fin N → ℝ) → ℝ := fun x ↦ (∑ i : Fin N, w i * x i) / mnlDenom model x + c₀
  let fS : Finset (Fin N) → ℝ := fun S ↦ (∑ i ∈ S, w i) / assortmentDenom model S + c₀
  have hcont : ContinuousOn fX {x : Fin N → ℝ | FracAssortmentDom N K x} := by
    refine ContinuousOn.add (ContinuousOn.div
      ((continuous_sum_finset _ fun i _ ↦ continuous_const.mul (continuous_apply i)).continuousOn)
      ?_ fun x hx ↦ (mnlDenom_pos model fun i ↦ (hx.1 i).1).ne') continuousOn_const
    rw [funext (mnlDenom_def model)]
    exact (continuous_const.add
      (continuous_sum_finset _ fun i _ ↦ continuous_const.mul (continuous_apply i))).continuousOn
  obtain ⟨xSharp, hxSharp, hmaxX⟩ := (isCompact_fracAssortmentDom N K).exists_isMaxOn
    ⟨0, fun _ ↦ ⟨le_rfl, zero_le_one⟩, by simp⟩ hcont
  have hG2_eq : dualG2 model K γ₀ lam = fX xSharp := by
    rw [dualG2_def]; change sSup (fX '' {x | FracAssortmentDom N K x}) = fX xSharp
    refine le_antisymm (csSup_le ⟨fX xSharp, xSharp, hxSharp, rfl⟩ ?_)
      (le_csSup ⟨fX xSharp, ?_⟩ ⟨xSharp, hxSharp, rfl⟩) <;>
      { rintro _ ⟨x, hx, rfl⟩; exact hmaxX hx }
  rw [dualG1_eq_sSup_reduced, hG2_eq]; change sSup (fS '' {S | S.card ≤ K}) = fX xSharp
  have hS_to_X : ∀ S : Finset (Fin N), S.card ≤ K → fS S ≤ fX xSharp := fun S hS ↦ by
    have hxS : FracAssortmentDom N K (indicatorVec S) :=
      ⟨fun i ↦ ⟨indicatorVec_nonneg S i, indicatorVec_le_one S i⟩,
        by rw [sum_indicatorVec]; exact_mod_cast hS⟩
    have heq : fX (indicatorVec S) = fS S := by
      dsimp only [fX, fS]; rw [mnlDenom_indicatorVec]; congr 2
      simp [indicatorVec_apply, mul_ite, Finset.sum_ite_mem]
    exact heq ▸ hmaxX hxS
  refine le_antisymm (csSup_le ⟨fS ∅, ∅, Nat.zero_le K, rfl⟩
    fun _ ⟨S, hS, hEq⟩ ↦ hEq ▸ hS_to_X S hS) ?_
  let gStar : ℝ := (∑ i : Fin N, w i * xSharp i) / mnlDenom model xSharp
  have hg_eq : ∑ i : Fin N, (w i - gStar * model.v i) * xSharp i = gStar := by
    have hmul : ∑ i : Fin N, w i * xSharp i = gStar * mnlDenom model xSharp :=
      (div_eq_iff (mnlDenom_pos model fun i ↦ (hxSharp.1 i).1).ne').mp rfl
    rw [mnlDenom_def, mul_add, mul_one, Finset.mul_sum] at hmul
    have hsub : ∑ i : Fin N, (w i - gStar * model.v i) * xSharp i =
        (∑ i : Fin N, w i * xSharp i) - ∑ i : Fin N, gStar * (model.v i * xSharp i) := by
      simp only [sub_mul, Finset.sum_sub_distrib]; congr 1
      exact Finset.sum_congr rfl fun _ _ ↦ by ring
    linarith
  obtain ⟨S, hScard, hSge⟩ :=
    exists_finset_card_le_sum_ge N K (fun i ↦ w i - gStar * model.v i) xSharp hxSharp
  have hg_le : gStar ≤ (∑ i ∈ S, w i) / assortmentDenom model S := by
    rw [le_div_iff₀ (assortmentDenom_pos model S), assortmentDenom_def]
    have hSsub : ∑ i ∈ S, (w i - gStar * model.v i) =
        (∑ i ∈ S, w i) - gStar * ∑ i ∈ S, model.v i := by
      simp [sub_eq_add_neg, Finset.sum_add_distrib, Finset.mul_sum]
    linarith
  exact (add_le_add_left hg_le c₀).trans
    (le_csSup ⟨fX xSharp, fun _ ⟨T, hT, hEq⟩ ↦ hEq ▸ hS_to_X T hT⟩ ⟨S, hScard, rfl⟩)

/-- Pointwise equality `g_2(λ) = g_3(λ)` between the fractional and Charnes–Cooper dual functions.
-/
theorem dualG2_eq_dualG3 (K : ℕ) (γ₀ lam : Fin M → ℝ) :
    dualG2 model K γ₀ lam = dualG3 model K γ₀ lam := by
  rw [dualG2_def, dualG3_def]; congr 1; ext y; constructor
  · rintro ⟨x, hx, rfl⟩
    refine ⟨(fun i ↦ x i / mnlDenom model x, 1 / mnlDenom model x),
      fluidCCDom_of_frac model K hx, ?_⟩
    dsimp only; congr 1; rw [Finset.sum_div]
    exact Finset.sum_congr rfl fun _ _ ↦ (mul_div_assoc _ _ _).symm
  · rintro ⟨zt, hzt, rfl⟩
    obtain ⟨hx, hden⟩ := fracAssortmentDom_and_denom_of_cc model K hzt
    have hne : zt.2 ≠ 0 := (hzt.snd_pos model).ne'
    refine ⟨fun i ↦ zt.1 i / zt.2, hx, ?_⟩
    dsimp only; congr 1; rw [hden]
    simp only [← mul_div_assoc, ← Finset.sum_div]; field_simp [hne]

/-- Pointwise equivalence `g_1(λ) = g_2(λ) = g_3(λ)` of all three Lagrangian dual functions. -/
theorem dualG1_eq_dualG2_and_dualG3 (K : ℕ) (γ₀ lam : Fin M → ℝ) :
    dualG1 model K γ₀ lam = dualG2 model K γ₀ lam ∧
      dualG2 model K γ₀ lam = dualG3 model K γ₀ lam :=
  ⟨dualG1_eq_dualG2 model K γ₀ lam, dualG2_eq_dualG3 model K γ₀ lam⟩

end LagrangianDuals

/-! ### Existence of fluid optimum and LP strong duality (`OPT_1 = Φ(γ₀)`) -/

section FluidExistenceAndStrongDuality

private lemma lagrangian_strong_duality {R Z : Type*} [Fintype R] [Fintype Z] {M : ℕ}
    (AZ : Matrix R Z ℝ) (cZ : Z → ℝ) (B : Matrix R (Fin M) ℝ) (b : R → ℝ) (γ₀ : Fin M → ℝ)
    (hy₀ : ∃ y, IsIneqDualFeasible AZ cZ y ∧ ∀ j, (Bᵀ *ᵥ y) j ≤ γ₀ j)
    (huZ : ∀ lam : Fin M → ℝ, ∃ uZ, IsIneqPrimalFeasible AZ (b - B *ᵥ lam) uZ) :
    sSup ((b ⬝ᵥ ·) '' {y | IsIneqDualFeasible AZ cZ y ∧ ∀ j, (Bᵀ *ᵥ y) j ≤ γ₀ j}) =
      sInf ((fun lam : Fin M → ℝ ↦
        sSup ((fun y ↦ (b - B *ᵥ lam) ⬝ᵥ y + ∑ j : Fin M, lam j * γ₀ j) ''
          {y | IsIneqDualFeasible AZ cZ y})) '' {lam | ∀ j, 0 ≤ lam j}) := by
  let A : Matrix R (Z ⊕ Fin M) ℝ := Matrix.of fun r k ↦ Sum.elim (AZ r) (B r) k
  let c : Z ⊕ Fin M → ℝ := Sum.elim cZ γ₀
  have hD : ∀ y, IsIneqDualFeasible A c y ↔
      IsIneqDualFeasible AZ cZ y ∧ ∀ j, (Bᵀ *ᵥ y) j ≤ γ₀ j := fun y ↦ by
    simp only [isIneqDualFeasible_iff, Sum.forall, A, c, Matrix.mulVec, dotProduct,
      Matrix.transpose_apply, Matrix.of_apply, Sum.elim_inl, Sum.elim_inr]
    tauto
  have hP : ∀ u : Z ⊕ Fin M → ℝ, IsIneqPrimalFeasible A b u ↔
      IsIneqPrimalFeasible AZ (b - B *ᵥ (u ∘ .inr)) (u ∘ .inl) ∧ ∀ j, 0 ≤ u (.inr j) :=
    fun u ↦ by
      simp only [isIneqPrimalFeasible_iff, Sum.forall, A, Matrix.mulVec, dotProduct,
        Fintype.sum_sum_type, Matrix.of_apply, Sum.elim_inl, Sum.elim_inr, Pi.sub_apply,
        Function.comp_apply, sub_le_iff_le_add]
      tauto
  have hc : ∀ u : Z ⊕ Fin M → ℝ,
      c ⬝ᵥ u = cZ ⬝ᵥ (u ∘ .inl) + ∑ j : Fin M, u (.inr j) * γ₀ j := fun u ↦ by
    simp only [c, dotProduct, Fintype.sum_sum_type, Sum.elim_inl, Sum.elim_inr,
      Function.comp_apply]
    congr 1; exact Finset.sum_congr rfl fun _ _ ↦ mul_comm _ _
  obtain ⟨y₀, hy₀Z, hy₀B⟩ := hy₀
  obtain ⟨uZ₀0, huZ₀0⟩ := huZ 0
  have hu₀ : IsIneqPrimalFeasible A b (Sum.elim uZ₀0 0) :=
    (hP _).mpr ⟨by simpa using huZ₀0, fun _ ↦ le_rfl⟩
  have hy₀A : IsIneqDualFeasible A c y₀ := (hD y₀).mpr ⟨hy₀Z, hy₀B⟩
  have hSD := sInf_ineqPrimalObj_eq_sSup_ineqDualObj_of_feasible ⟨_, hu₀⟩ ⟨y₀, hy₀A⟩
  have hLHS : sSup ((b ⬝ᵥ ·) '' {y | IsIneqDualFeasible A c y}) =
      sSup ((b ⬝ᵥ ·) '' {y | IsIneqDualFeasible AZ cZ y ∧ ∀ j, (Bᵀ *ᵥ y) j ≤ γ₀ j}) := by
    congr 2; ext y; exact hD y
  rw [← hLHS, ← hSD]
  let G : (Fin M → ℝ) → ℝ := fun lam ↦
    sSup ((fun y ↦ (b - B *ᵥ lam) ⬝ᵥ y + ∑ j : Fin M, lam j * γ₀ j) ''
      {y | IsIneqDualFeasible AZ cZ y})
  have hP_le : ∀ u, IsIneqPrimalFeasible A b u → G (u ∘ .inr) ≤ c ⬝ᵥ u := fun u hu ↦ by
    obtain ⟨huZ', _⟩ := (hP u).mp hu
    rw [hc u]
    refine csSup_le ⟨_, y₀, hy₀Z, rfl⟩ ?_
    rintro _ ⟨y, hy, rfl⟩
    exact add_le_add_left (ineq_weak_duality huZ' hy) _
  have hG_to_P : ∀ lam, (∀ j, 0 ≤ lam j) → ∃ u, IsIneqPrimalFeasible A b u ∧ c ⬝ᵥ u = G lam :=
    fun lam hlam ↦ by
      obtain ⟨uZ₀, huZ₀⟩ := huZ lam
      obtain ⟨uZ, yStar, huZ_opt, hyStar_opt, hEqZ⟩ :=
        exists_isIneqPrimalOptimal_and_isIneqDualOptimal_of_feasible ⟨uZ₀, huZ₀⟩ ⟨y₀, hy₀Z⟩
      refine ⟨Sum.elim uZ lam, (hP _).mpr ⟨by simpa using huZ_opt.1, hlam⟩, ?_⟩
      rw [hc]
      change cZ ⬝ᵥ uZ + ∑ j : Fin M, lam j * γ₀ j = G lam
      rw [hEqZ]
      have hbdd : BddAbove ((fun y ↦ (b - B *ᵥ lam) ⬝ᵥ y + ∑ j : Fin M, lam j * γ₀ j) ''
          {y | IsIneqDualFeasible AZ cZ y}) :=
        ⟨cZ ⬝ᵥ uZ₀ + ∑ j : Fin M, lam j * γ₀ j, fun _ ⟨y, hy, hEq⟩ ↦
          hEq ▸ add_le_add_left (ineq_weak_duality huZ₀ hy) _⟩
      exact le_antisymm (le_csSup hbdd ⟨yStar, hyStar_opt.1, rfl⟩)
        (csSup_le ⟨_, y₀, hy₀Z, rfl⟩ fun _ ⟨y, hy, hEq⟩ ↦
          hEq ▸ add_le_add_left (hyStar_opt.2 y hy) _)
  have hbddP : BddBelow ((c ⬝ᵥ ·) '' {u | IsIneqPrimalFeasible A b u}) :=
    ⟨b ⬝ᵥ y₀, fun _ ⟨u, hu, hEq⟩ ↦ hEq ▸ ineq_weak_duality hu hy₀A⟩
  have hbddG : BddBelow (G '' {lam : Fin M → ℝ | ∀ j, 0 ≤ lam j}) :=
    ⟨b ⬝ᵥ y₀, fun _ ⟨lam, hlam, hEq⟩ ↦ by
      obtain ⟨u, hu, huEq⟩ := hG_to_P lam hlam
      rw [← hEq, ← huEq]; exact ineq_weak_duality hu hy₀A⟩
  exact le_antisymm
    (le_csInf ⟨G 0, 0, fun _ ↦ le_rfl, rfl⟩ fun _ ⟨lam, hlam, hEq⟩ ↦ by
      obtain ⟨u, hu, huEq⟩ := hG_to_P lam hlam
      rw [← hEq]; change sInf ((c ⬝ᵥ ·) '' {u | IsIneqPrimalFeasible A b u}) ≤ G lam
      rw [← huEq]; exact csInf_le hbddP ⟨u, hu, rfl⟩)
    (le_csInf ⟨_, _, hu₀, rfl⟩ fun _ ⟨u, hu, hEq⟩ ↦
      hEq ▸ (csInf_le hbddG ⟨u ∘ .inr, ((hP u).mp hu).2, rfl⟩).trans (hP_le u hu))

variable {N M : ℕ} (model : MNLAssortmentModel N M)

/-- Feasibility in `Φ(γ)` implies `0 ≤ γ_j` for every resource `j`. -/
theorem FluidFeasible.gamma_nonneg {K : ℕ} {γ : Fin M → ℝ} {x : Fin N → ℝ}
    (hx : FluidFeasible model K γ x) (j : Fin M) : 0 ≤ γ j := by
  rw [fluidFeasible_iff] at hx
  refine le_trans ?_ (hx.2.2 j); rw [fluidResourceUse_apply]
  refine Finset.sum_nonneg fun i _ ↦ mul_nonneg (model.A_nonneg i j) ?_
  rw [fluidPurchaseProb_apply]
  exact div_nonneg (mul_nonneg (model.v_pos i).le (hx.1 i).1)
    (mnlDenom_pos model fun k ↦ (hx.1 k).1).le

/-- For any `γ₀ ≥ 0`, the fluid approximation `Φ(γ₀)` attains an optimal solution `xF`. -/
theorem exists_isFluidOptimal (K : ℕ) {γ₀ : Fin M → ℝ} (hγ₀ : ∀ j, 0 ≤ γ₀ j) :
    ∃ xF : Fin N → ℝ, IsFluidOptimal model K γ₀ xF := by
  let s₀ : ℝ := 1 + ∑ i : Fin N, model.v i
  have heq : {x : Fin N → ℝ | FluidFeasible model K γ₀ x} =
      {x : Fin N → ℝ | FracAssortmentDom N K x} ∩ ⋂ c : PsiConstraintIdx N M,
        {x : Fin N → ℝ | (psiStdMatrix model γ₀ *ᵥ x) c ≤ psiStdRhs K γ₀ s₀ c} := by
    ext x; simp only [Set.mem_ofPred_eq, Set.mem_inter_iff, Set.mem_iInter, ← psiFeasible_iff_std,
      psiFeasible_iff]
    refine ⟨fun hx ↦ ?_, fun ⟨_, hx, _⟩ ↦ hx⟩
    obtain ⟨hx01, hxK, _⟩ := (fluidFeasible_iff model K γ₀ x).mp hx
    exact ⟨⟨hx01, hxK⟩, hx, by
      rw [mnlDenom_def]
      exact add_le_add_right
        (Finset.sum_le_sum fun i _ ↦ mul_le_of_le_one_right (model.v_pos i).le (hx01 i).2) 1⟩
  have hlin_cont : ∀ w : Fin N → ℝ, Continuous fun x : Fin N → ℝ ↦ ∑ i : Fin N, w i * x i :=
    fun w ↦ continuous_sum_finset _ fun i _ ↦ continuous_const.mul (continuous_apply i)
  have hcomp : IsCompact {x : Fin N → ℝ | FluidFeasible model K γ₀ x} := by
    rw [heq]; refine (isCompact_fracAssortmentDom N K).inter_right (isClosed_iInter fun c ↦ ?_)
    simp only [Matrix.mulVec, dotProduct]
    exact isClosed_le (hlin_cont _) continuous_const
  have hcont : ContinuousOn (fluidRevenue model)
      {x : Fin N → ℝ | FluidFeasible model K γ₀ x} := by
    rw [funext (fluidRevenue_def model)]
    refine ContinuousOn.div (hlin_cont _).continuousOn ?_ fun x hx ↦ ?_
    · rw [funext (mnlDenom_def model)]
      exact (continuous_const.add (hlin_cont _)).continuousOn
    · rw [Set.mem_ofPred_eq, fluidFeasible_iff] at hx
      exact (mnlDenom_pos model fun i ↦ (hx.1 i).1).ne'
  obtain ⟨xF, hxF, hmax⟩ := hcomp.exists_isMaxOn ⟨0, fluidFeasible_zero model hγ₀⟩ hcont
  exact ⟨xF, (isFluidOptimal_iff model K γ₀ xF).mpr ⟨hxF, fun y hy ↦ hmax hy⟩⟩

/-- LP strong duality for `OPT_1`: `OPT_1 = inf_{λ ≥ 0} g_1(λ)`. -/
theorem assortmentDistOptVal_eq_sInf_dualG1 (K : ℕ) {γ₀ : Fin M → ℝ} (hγ₀ : ∀ j, 0 ≤ γ₀ j) :
    assortmentDistOptVal model K γ₀ =
      sInf (dualG1 model K γ₀ '' {lam : Fin M → ℝ | ∀ j, 0 ≤ lam j}) := by
  let AZ : Matrix (ValidAssortment N K) Bool ℝ := Matrix.of fun _ b ↦ if b then 1 else -1
  let cZ : Bool → ℝ := fun b ↦ if b then 1 else -1
  let B : Matrix (ValidAssortment N K) (Fin M) ℝ :=
    Matrix.of fun S j ↦ assortmentResourceUse model S.1 j
  let b : ValidAssortment N K → ℝ := fun S ↦ assortmentRevenue model S.1
  have hZ : ∀ q, IsIneqDualFeasible AZ cZ q ↔ AssortmentSimplex N K q := fun q ↦ by
    rw [isIneqDualFeasible_iff, Bool.forall_bool, assortmentSimplex_iff]
    refine ⟨fun ⟨⟨hn, hp⟩, hq0⟩ ↦ ⟨hq0, ?_⟩, fun ⟨hq0, hq1⟩ ↦ ⟨⟨?_, ?_⟩, hq0⟩⟩
    · have h1 : ∑ S, q S ≤ 1 := by simpa [AZ, cZ, Matrix.mulVec, dotProduct] using hp
      have h2 : -(∑ S, q S) ≤ -1 := by simpa [AZ, cZ, Matrix.mulVec, dotProduct] using hn
      linarith
    · simp [AZ, cZ, Matrix.mulVec, dotProduct, hq1]
    · simp [AZ, cZ, Matrix.mulVec, dotProduct, hq1]
  have hB : ∀ q j, (Bᵀ *ᵥ q) j = ∑ S, q S * assortmentResourceUse model S.1 j := fun q j ↦ by
    simp [B, Matrix.mulVec, dotProduct, mul_comm]
  have h0 := assortmentDistFeasible_empty model (K := K) hγ₀
  have hSD := lagrangian_strong_duality AZ cZ B b γ₀
    ⟨_, (hZ _).mpr h0.1, fun j ↦ by rw [hB]; exact h0.2 j⟩ fun lam ↦
      ⟨fun z ↦ match z with | false => 0 | true => ∑ S, max ((b - B *ᵥ lam) S) 0,
        (isIneqPrimalFeasible_iff).mpr ⟨fun S ↦ by
          simp only [AZ, Matrix.mulVec, dotProduct, Fintype.sum_bool, Matrix.of_apply, ↓reduceIte,
            Bool.false_eq_true, mul_zero, one_mul, add_zero]
          exact (le_max_left _ 0).trans
            (Finset.single_le_sum (fun _ _ ↦ le_max_right _ 0) (Finset.mem_univ S)),
          fun z ↦ by
            cases z
            · exact le_rfl
            · exact Finset.sum_nonneg fun _ _ ↦ le_max_right _ 0⟩⟩
  have hLHS : assortmentDistOptVal model K γ₀ =
      sSup ((b ⬝ᵥ ·) '' {q | IsIneqDualFeasible AZ cZ q ∧ ∀ j, (Bᵀ *ᵥ q) j ≤ γ₀ j}) := by
    rw [assortmentDistOptVal_def]; congr 1; ext v
    simp only [Set.mem_image, Set.mem_ofPred_eq, assortmentDistFeasible_iff, hZ, hB,
      assortmentDistObj_def, dotProduct, b]
    refine exists_congr fun q ↦ and_congr_right fun _ ↦ ?_
    rw [show (∑ S : ValidAssortment N K, q S * assortmentRevenue model S.1) =
      ∑ x : ValidAssortment N K, assortmentRevenue model x.1 * q x from
      Finset.sum_congr rfl fun _ _ ↦ mul_comm _ _]
  rw [hLHS, hSD]; congr 1; ext v
  refine exists_congr fun lam ↦ and_congr_right fun _ ↦ ?_
  have hG1 : sSup ((fun y ↦ (b - B *ᵥ lam) ⬝ᵥ y + ∑ j : Fin M, lam j * γ₀ j) ''
      {y | IsIneqDualFeasible AZ cZ y}) = dualG1 model K γ₀ lam := by
    rw [dualG1_eq_sSup_simplex]; congr 1; ext x
    simp only [Set.mem_image, Set.mem_ofPred_eq, hZ]
    refine exists_congr fun q ↦ and_congr_right fun _ ↦ ?_
    have heq : (b - B *ᵥ lam) ⬝ᵥ q + ∑ j : Fin M, lam j * γ₀ j =
        (∑ S : ValidAssortment N K, q S * assortmentRevenue model S.1) -
          ∑ j : Fin M, lam j *
            ((∑ S : ValidAssortment N K, q S * assortmentResourceUse model S.1 j) - γ₀ j) := by
      simp only [Pi.sub_apply, dotProduct, B, b, Matrix.mulVec, Matrix.of_apply, sub_mul,
        Finset.sum_sub_distrib, mul_sub, Finset.mul_sum]
      have hswap : (∑ x_1 : ValidAssortment N K,
            (∑ x_2 : Fin M, assortmentResourceUse model x_1.1 x_2 * lam x_2) * q x_1) =
          ∑ x_1 : Fin M, ∑ x_2 : ValidAssortment N K,
            lam x_1 * (q x_2 * assortmentResourceUse model x_2.1 x_1) := by
        simp only [Finset.sum_mul]; rw [Finset.sum_comm]
        exact Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦ by ring
      have hrev : (∑ x_1 : ValidAssortment N K, assortmentRevenue model x_1.1 * q x_1) =
          ∑ x_1 : ValidAssortment N K, q x_1 * assortmentRevenue model x_1.1 :=
        Finset.sum_congr rfl fun _ _ ↦ mul_comm _ _
      linarith
    rw [heq]
  dsimp only; rw [hG1]

/-- LP strong duality for the Charnes–Cooper fluid LP: `Φ(γ₀) = inf_{λ ≥ 0} g_3(λ)`. -/
theorem fluidOptVal_eq_sInf_dualG3 (K : ℕ) {γ₀ : Fin M → ℝ} (hγ₀ : ∀ j, 0 ≤ γ₀ j) :
    fluidOptVal model K γ₀ =
      sInf (dualG3 model K γ₀ '' {lam : Fin M → ℝ | ∀ j, 0 ≤ lam j}) := by
  let AZ : Matrix (Fin N ⊕ Unit) ((Bool ⊕ Unit) ⊕ Fin N) ℝ :=
    Matrix.of fun r k ↦ match r, k with
      | .inl i, .inl (.inl true) => model.v i | .inl i, .inl (.inl false) => -model.v i
      | .inl _, .inl (.inr ()) => 1 | .inl i, .inr i' => if i = i' then 1 else 0
      | .inr (), .inl (.inl true) => 1 | .inr (), .inl (.inl false) => -1
      | .inr (), .inl (.inr ()) => -(K : ℝ) | .inr (), .inr _ => -1
  let cZ : (Bool ⊕ Unit) ⊕ Fin N → ℝ := fun k ↦ match k with
    | .inl (.inl true) => 1 | .inl (.inl false) => -1 | _ => 0
  let B : Matrix (Fin N ⊕ Unit) (Fin M) ℝ := Matrix.of fun r j ↦ match r with
    | .inl i => model.A i j * model.v i | .inr () => 0
  let b : Fin N ⊕ Unit → ℝ := fun r ↦
    match r with | .inl i => model.r i * model.v i | .inr () => 0
  have hZ : ∀ y, IsIneqDualFeasible AZ cZ y ↔
      FluidCCDom model K (fun i ↦ y (.inl i), y (.inr ())) := fun y ↦ by
    rw [isIneqDualFeasible_iff, fluidCCDom_iff]; dsimp only; constructor
    · rintro ⟨hle, hy0⟩
      have hp : ∑ x : Fin N, model.v x * y (.inl x) + y (.inr ()) ≤ 1 := by
        simpa [AZ, cZ, Matrix.mulVec, dotProduct, Fintype.sum_sum_type] using
          hle (.inl (.inl true))
      have hn := hle (.inl (.inl false))
      simp only [AZ, cZ, Matrix.mulVec, dotProduct, Fintype.sum_sum_type, Fintype.sum_unique,
        Matrix.of_apply, Matrix.transpose_apply, neg_mul, one_mul, Finset.sum_neg_distrib] at hn
      change -(∑ x : Fin N, model.v x * y (.inl x)) + -y (.inr ()) ≤ -1 at hn
      refine ⟨by linarith, fun i ↦ hy0 (.inl i), hy0 (.inr ()), fun i ↦ ?_, ?_⟩
      · have hi := hle (.inr i)
        simp only [AZ, cZ, Matrix.mulVec, dotProduct, Fintype.sum_sum_type, Fintype.sum_unique,
          Matrix.of_apply, Matrix.transpose_apply, ite_mul, one_mul, zero_mul,
          Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte] at hi
        change y (.inl i) + (-1) * y (.inr ()) ≤ 0 at hi; linarith
      · have hc := hle (.inl (.inr ()))
        simp only [AZ, cZ, Matrix.mulVec, dotProduct, Fintype.sum_sum_type, Fintype.sum_unique,
          Matrix.of_apply, Matrix.transpose_apply, one_mul] at hc
        change (∑ x : Fin N, y (.inl x)) + -(K : ℝ) * y (.inr ()) ≤ 0 at hc; linarith
    · rintro ⟨hsum, hz0, ht0, hzt_le, hcap⟩
      refine ⟨?_, Sum.rec hz0 fun _ ↦ ht0⟩
      rintro (((false | true) | ⟨⟩) | i)
      · simp only [AZ, cZ, Matrix.mulVec, dotProduct, Fintype.sum_sum_type, Fintype.sum_unique,
          Matrix.of_apply, Matrix.transpose_apply, neg_mul, one_mul, Finset.sum_neg_distrib]
        change -(∑ x : Fin N, model.v x * y (.inl x)) + -y (.inr ()) ≤ -1; linarith
      · simp only [AZ, cZ, Matrix.mulVec, dotProduct, Fintype.sum_sum_type, Fintype.sum_unique,
          Matrix.of_apply, Matrix.transpose_apply]
        change (∑ x : Fin N, model.v x * y (.inl x)) + 1 * y (.inr ()) ≤ 1; linarith
      · simp only [AZ, cZ, Matrix.mulVec, dotProduct, Fintype.sum_sum_type, Fintype.sum_unique,
          Matrix.of_apply, Matrix.transpose_apply, one_mul]
        change (∑ x : Fin N, y (.inl x)) + -(K : ℝ) * y (.inr ()) ≤ 0; linarith
      · simp only [AZ, cZ, Matrix.mulVec, dotProduct, Fintype.sum_sum_type, Fintype.sum_unique,
          Matrix.of_apply, Matrix.transpose_apply, ite_mul, one_mul, zero_mul,
          Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
        change y (.inl i) + (-1) * y (.inr ()) ≤ 0; linarith [hzt_le i]
  have hB : ∀ y j, (Bᵀ *ᵥ y) j = ∑ i : Fin N, model.A i j * model.v i * y (.inl i) := fun y j ↦ by
    simp [B, Matrix.mulVec, dotProduct, Fintype.sum_sum_type]
  let y₀ : Fin N ⊕ Unit → ℝ := Sum.elim 0 fun _ ↦ 1
  have hy₀ : IsIneqDualFeasible AZ cZ y₀ ∧ ∀ j, (Bᵀ *ᵥ y₀) j ≤ γ₀ j :=
    ⟨(hZ y₀).mpr ⟨by simp [y₀], fun _ ↦ le_rfl, zero_le_one, fun _ ↦ zero_le_one, by simp [y₀]⟩,
      fun j ↦ by simpa [hB, y₀] using hγ₀ j⟩
  have hSD := lagrangian_strong_duality AZ cZ B b γ₀ ⟨y₀, hy₀⟩ fun lam ↦ by
    let w : Fin N → ℝ := fun i ↦ (b - B *ᵥ lam) (.inl i)
    refine ⟨fun zk ↦ match zk with
      | .inl (.inl true) => ∑ i : Fin N, max (w i) 0 | .inr i => max (w i) 0 | _ => 0,
      (isIneqPrimalFeasible_iff).mpr ⟨?_, ?_⟩⟩
    · rintro (i | ⟨⟩)
      · simp only [AZ, Matrix.mulVec, dotProduct, Fintype.sum_sum_type, Fintype.sum_bool,
          Fintype.sum_unique, Matrix.of_apply, mul_zero, zero_mul, add_zero, ite_mul, one_mul,
          Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte]
        have hα : 0 ≤ model.v i * ∑ k : Fin N, max (w k) 0 :=
          mul_nonneg (model.v_pos i).le (Finset.sum_nonneg fun _ _ ↦ le_max_right _ _)
        linarith [le_max_left (w i) 0]
      · simp [AZ, B, b, Matrix.mulVec, dotProduct, Fintype.sum_sum_type]
    · rintro (((false | true) | ⟨⟩) | _)
      · exact le_rfl
      · exact Finset.sum_nonneg fun _ _ ↦ le_max_right _ _
      · exact le_rfl
      · exact le_max_right _ _
  have hLHS : fluidOptVal model K γ₀ =
      sSup ((b ⬝ᵥ ·) '' {y | IsIneqDualFeasible AZ cZ y ∧ ∀ j, (Bᵀ *ᵥ y) j ≤ γ₀ j}) := by
    rw [fluidOptVal_def]; congr 1; ext v; constructor
    · rintro ⟨x, hx, rfl⟩
      rw [Set.mem_ofPred_eq, fluidFeasible_iff] at hx
      let y : Fin N ⊕ Unit → ℝ :=
        Sum.elim (fun i ↦ x i / mnlDenom model x) fun _ ↦ 1 / mnlDenom model x
      refine ⟨y, ⟨(hZ y).mpr (fluidCCDom_of_frac model K ⟨hx.1, hx.2.1⟩), fun j ↦ ?_⟩, ?_⟩
      · rw [hB]; refine le_trans (le_of_eq ?_) (hx.2.2 j)
        rw [fluidResourceUse_apply]; refine Finset.sum_congr rfl fun i _ ↦ ?_
        rw [fluidPurchaseProb_apply]; dsimp only [y, Sum.elim_inl]; ring
      · dsimp only [y, b]; rw [fluidRevenue_def]
        simp only [dotProduct, Fintype.sum_sum_type, Fintype.sum_unique, Sum.elim_inl, zero_mul,
          ← mul_div_assoc, ← Finset.sum_div]
        ring
    · rintro ⟨y, ⟨hyZ, hyB⟩, rfl⟩
      have hcc := (hZ y).mp hyZ
      obtain ⟨hxdom, hden⟩ := fracAssortmentDom_and_denom_of_cc model K hcc
      have hne : y (.inr ()) ≠ 0 := (hcc.snd_pos model).ne'
      let x : Fin N → ℝ := fun i ↦ y (.inl i) / y (.inr ())
      refine ⟨x, (fluidFeasible_iff model K γ₀ x).mpr ⟨hxdom.1, hxdom.2, fun j ↦ ?_⟩, ?_⟩
      · rw [fluidResourceUse_apply]
        have hprob : ∀ i, fluidPurchaseProb model x i = model.v i * y (.inl i) := fun i ↦ by
          rw [fluidPurchaseProb_apply, hden]; dsimp only [x]; field_simp [hne]
        simp only [hprob, ← mul_assoc]; rw [← hB]; exact hyB j
      · dsimp only [b]; rw [fluidRevenue_def, hden]
        simp only [x, dotProduct, Fintype.sum_sum_type, Fintype.sum_unique, zero_mul,
          ← mul_div_assoc, ← Finset.sum_div]
        field_simp [hne]; ring
  rw [hLHS, hSD]; congr 1; ext v
  refine exists_congr fun lam ↦ and_congr_right fun _ ↦ ?_
  have hG3 : sSup ((fun y ↦ (b - B *ᵥ lam) ⬝ᵥ y + ∑ j : Fin M, lam j * γ₀ j) ''
      {y | IsIneqDualFeasible AZ cZ y}) = dualG3 model K γ₀ lam := by
    rw [dualG3_def]; congr 1; ext w; constructor
    · rintro ⟨y, hy, rfl⟩
      refine ⟨(fun i ↦ y (.inl i), y (.inr ())), (hZ y).mp hy, ?_⟩
      have hterm : ∀ i : Fin N,
          (model.r i - ∑ j : Fin M, model.A i j * lam j) * model.v i * y (.inl i) =
            (model.r i * model.v i - ∑ j : Fin M, model.A i j * model.v i * lam j) *
              y (.inl i) := fun i ↦ by
        rw [sub_mul, Finset.sum_mul]; congr 2; exact Finset.sum_congr rfl fun _ _ ↦ by ring
      simp [b, B, Pi.sub_apply, dotProduct, Fintype.sum_sum_type, Matrix.mulVec, hterm]
    · rintro ⟨zt, hzt, rfl⟩
      let y : Fin N ⊕ Unit → ℝ := Sum.elim zt.1 fun _ ↦ zt.2
      refine ⟨y, (hZ y).mpr hzt, ?_⟩
      have hterm : ∀ i : Fin N,
          (model.r i * model.v i - ∑ j : Fin M, model.A i j * model.v i * lam j) * zt.1 i =
            (model.r i - ∑ j : Fin M, model.A i j * lam j) * model.v i * zt.1 i := fun i ↦ by
        rw [eq_comm, sub_mul, Finset.sum_mul]; congr 2
        exact Finset.sum_congr rfl fun _ _ ↦ by ring
      simp [y, b, B, Pi.sub_apply, dotProduct, Fintype.sum_sum_type, Matrix.mulVec, hterm]
  dsimp only; rw [hG3]

/-- LP strong duality between `OPT_1` and `Φ(γ₀)`: `OPT_1 = Φ(γ₀)` for any `γ₀ ≥ 0`. -/
theorem assortmentDistOptVal_eq_fluidOptVal (K : ℕ) {γ₀ : Fin M → ℝ} (hγ₀ : ∀ j, 0 ≤ γ₀ j) :
    assortmentDistOptVal model K γ₀ = fluidOptVal model K γ₀ := by
  rw [assortmentDistOptVal_eq_sInf_dualG1 model K hγ₀, fluidOptVal_eq_sInf_dualG3 model K hγ₀]
  congr 1; ext v
  exact exists_congr fun lam ↦ and_congr_right fun _ ↦ by rw [dualG1_eq_dualG2, dualG2_eq_dualG3]

end FluidExistenceAndStrongDuality

/-! ### Fluid benchmark bounds and connection between `Φ` and `Ψ` -/

section BenchmarkAndPsiConnection

variable {N M : ℕ} (model : MNLAssortmentModel N M)

/-- Total expected assortment revenue of any admissible policy over `T` periods with initial
inventory `T • γ₀` is bounded above by `T * Φ(γ₀)`. -/
theorem integral_sum_assortmentRevenue_le_fluidOptVal {K : ℕ} {γ₀ : Fin M → ℝ}
    (hγ₀ : ∀ j, 0 ≤ γ₀ j) {T : ℕ} {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {S : Fin T → Ω → Finset (Fin N)}
    {choice : Fin T → Ω → Option (Fin N)}
    (hπ : IsAdmissiblePolicy model K (fun j ↦ (T : ℝ) * γ₀ j) P S choice) :
    ∫ ω, (∑ t : Fin T, assortmentRevenue model (S t ω)) ∂P ≤
      (T : ℝ) * fluidOptVal model K γ₀ :=
  assortmentDistOptVal_eq_fluidOptVal model K hγ₀ ▸
    integral_sum_assortmentRevenue_le_assortmentDistOptVal model hγ₀ hπ

/-- Total expected realized profit of any admissible policy over `T` periods with initial
inventory `T • γ₀` is bounded above by `T * Φ(γ₀)`. -/
theorem integral_sum_choiceProfit_le_fluidOptVal {K : ℕ} {γ₀ : Fin M → ℝ}
    (hγ₀ : ∀ j, 0 ≤ γ₀ j) {T : ℕ} {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {S : Fin T → Ω → Finset (Fin N)}
    {choice : Fin T → Ω → Option (Fin N)}
    (hπ : IsAdmissiblePolicy model K (fun j ↦ (T : ℝ) * γ₀ j) P S choice) :
    ∫ ω, (∑ t : Fin T, choiceProfit model (choice t ω)) ∂P ≤
      (T : ℝ) * fluidOptVal model K γ₀ :=
  assortmentDistOptVal_eq_fluidOptVal model K hγ₀ ▸
    integral_sum_choiceProfit_le_assortmentDistOptVal model hγ₀ hπ

/-- For any optimal solution `xF` to `Φ(γ₀)` and any admissible policy over `T` periods with
initial inventory `T • γ₀`, `E[∑_{t=1}^T R(S_t)] ≤ T * R(xF)`. -/
theorem integral_sum_assortmentRevenue_le_fluidRevenue {K : ℕ} {γ₀ : Fin M → ℝ}
    {xF : Fin N → ℝ} (hxF : IsFluidOptimal model K γ₀ xF) {T : ℕ} {Ω : Type*}
    [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {S : Fin T → Ω → Finset (Fin N)} {choice : Fin T → Ω → Option (Fin N)}
    (hπ : IsAdmissiblePolicy model K (fun j ↦ (T : ℝ) * γ₀ j) P S choice) :
    ∫ ω, (∑ t : Fin T, assortmentRevenue model (S t ω)) ∂P ≤
      (T : ℝ) * fluidRevenue model xF := by
  rw [isFluidOptimal_eq_fluidOptVal model hxF]
  exact integral_sum_assortmentRevenue_le_fluidOptVal model
    (((isFluidOptimal_iff model K γ₀ xF).mp hxF).1.gamma_nonneg model) hπ

/-- For any optimal solution `xF` to `Φ(γ₀)` and any admissible policy over `T` periods with
initial inventory `T • γ₀`, `E[∑_{t=1}^T r_{i_t}] ≤ T * R(xF)`. -/
theorem integral_sum_choiceProfit_le_fluidRevenue {K : ℕ} {γ₀ : Fin M → ℝ}
    {xF : Fin N → ℝ} (hxF : IsFluidOptimal model K γ₀ xF) {T : ℕ} {Ω : Type*}
    [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {S : Fin T → Ω → Finset (Fin N)} {choice : Fin T → Ω → Option (Fin N)}
    (hπ : IsAdmissiblePolicy model K (fun j ↦ (T : ℝ) * γ₀ j) P S choice) :
    ∫ ω, (∑ t : Fin T, choiceProfit model (choice t ω)) ∂P ≤
      (T : ℝ) * fluidRevenue model xF := by
  rw [isFluidOptimal_eq_fluidOptVal model hxF]
  exact integral_sum_choiceProfit_le_fluidOptVal model
    (((isFluidOptimal_iff model K γ₀ xF).mp hxF).1.gamma_nonneg model) hπ

/-- Any optimal solution `xF` to `Φ(γ)` is also optimal for `Ψ(γ, s)` at `s = 1 + ∑_i v_i xF_i`.
-/
theorem IsFluidOptimal.isPsiOptimal {K : ℕ} {γ : Fin M → ℝ} {xF : Fin N → ℝ}
    (hxF : IsFluidOptimal model K γ xF) :
    IsPsiOptimal model K γ (mnlDenom model xF) xF := by
  obtain ⟨hxfeas, hxopt⟩ := (isFluidOptimal_iff model K γ xF).mp hxF
  have hx01 := ((fluidFeasible_iff model K γ xF).mp hxfeas).1
  have hxpos : 0 < mnlDenom model xF := mnlDenom_pos model fun i ↦ (hx01 i).1
  rw [isPsiOptimal_iff]
  refine ⟨(psiFeasible_iff model K γ (mnlDenom model xF) xF).mpr ⟨hxfeas, le_rfl⟩, fun y hy ↦ ?_⟩
  obtain ⟨hyfeas, hyden⟩ := (psiFeasible_iff model K γ (mnlDenom model xF) y).mp hy
  have hypos : 0 < mnlDenom model y :=
    mnlDenom_pos model fun i ↦ (((fluidFeasible_iff model K γ y).mp hyfeas).1 i).1
  rw [psiObj_eq_fluidRevenue_mul model hypos.ne', psiObj_eq_fluidRevenue_mul model hxpos.ne']
  exact mul_le_mul (hxopt y hyfeas) hyden hypos.le
    (fluidRevenue_nonneg model fun i ↦ (hx01 i).1)

/-- For any optimal solution `xF` to `Φ(γ)`, `Ψ(γ, s) = s * Φ(γ)` at `s = 1 + ∑_i v_i xF_i`. -/
theorem IsFluidOptimal.psiOptVal_eq {K : ℕ} {γ : Fin M → ℝ} {xF : Fin N → ℝ}
    (hxF : IsFluidOptimal model K γ xF) :
    psiOptVal model K γ (mnlDenom model xF) =
      mnlDenom model xF * fluidOptVal model K γ := by
  have hx01 :=
    ((fluidFeasible_iff model K γ xF).mp ((isFluidOptimal_iff model K γ xF).mp hxF).1).1
  rw [← isPsiOptimal_eq_psiOptVal model (hxF.isPsiOptimal model),
    psiObj_eq_fluidRevenue_mul model (mnlDenom_pos model fun i ↦ (hx01 i).1).ne',
    isFluidOptimal_eq_fluidOptVal model hxF, mul_comm]

/-- For any optimal solution `xF` to `Φ(γ)` and `s = 1 + ∑_i v_i xF_i`,
`Φ(γ) = R(xF) = Ψ(γ, s) / s`. -/
theorem IsFluidOptimal.fluidOptVal_eq_psiOptVal_div {K : ℕ} {γ : Fin M → ℝ} {xF : Fin N → ℝ}
    (hxF : IsFluidOptimal model K γ xF) :
    fluidOptVal model K γ = fluidRevenue model xF ∧
      fluidRevenue model xF =
        psiOptVal model K γ (mnlDenom model xF) / mnlDenom model xF := by
  have hx01 :=
    ((fluidFeasible_iff model K γ xF).mp ((isFluidOptimal_iff model K γ xF).mp hxF).1).1
  have hopt := (isFluidOptimal_eq_fluidOptVal model hxF).symm
  exact ⟨hopt, by
    rw [hxF.psiOptVal_eq model, ← hopt,
      mul_div_cancel_left₀ _ (mnlDenom_pos model fun i ↦ (hx01 i).1).ne']⟩

end BenchmarkAndPsiConnection

end

end Papers.arxiv_2407_05564
