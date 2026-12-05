module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
   Andrea Simonetto, "Flexible Optimization for Cyber-Physical and Human Systems",
   arXiv:2403.03847 (v1), https://arxiv.org/abs/2403.03847. Original paper copyright (c) 2024
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4;
   no endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.Optimization.Performative.LinearDualSensitivity
public import Mathlib.Analysis.InnerProductSpace.ProdL2
public import Mathlib.Analysis.Normed.Lp.MeasurableSpace

/-!
# Deterministic Flexible Optimization Formulation

Formalizes the deterministic flexible optimization problems (`P₁`, `P_{2,d}`, `P^φ_{2,d}`, and
`P_{3,d}`) from Section 2 and Section 2.1 of Andrea Simonetto, *Flexible Optimization for
Cyber-Physical and Human Systems* (`main-arXiv.tex`,
`arXiv:2403.03847v1`).

## Main declarations

- **Hyperbox geometry & diagonal perturbations**: `Papers.arxiv_2403_03847.unitHyperbox`,
  `Papers.arxiv_2403_03847.nonempty_unitHyperbox`,
  `Papers.arxiv_2403_03847.convex_unitHyperbox`,
  `Papers.arxiv_2403_03847.isClosed_unitHyperbox`,
  `Papers.arxiv_2403_03847.isCompact_unitHyperbox`,
  `Papers.arxiv_2403_03847.diagMul`, `Papers.arxiv_2403_03847.diagMatrix`,
  `Papers.arxiv_2403_03847.matrixToEuclideanCLM_diagMatrix_eq_diagMul`,
  `Papers.arxiv_2403_03847.perturbedEvalCLM`,
  `Papers.arxiv_2403_03847.userChoiceBox`, `Papers.arxiv_2403_03847.userChoiceBox_mono`.
- **Deterministic flexible domains & feasible sets (`P₁`, `P_{2,d}`, `P^φ_{2,d}`, `P_{3,d}`)**:
  `Papers.arxiv_2403_03847.flexDomain`, `Papers.arxiv_2403_03847.convex_flexDomain`,
  `Papers.arxiv_2403_03847.isClosed_flexDomain`, `Papers.arxiv_2403_03847.nonempty_flexDomain`,
  `Papers.arxiv_2403_03847.flexFeasibleSet`,
  `Papers.arxiv_2403_03847.mem_flexFeasibleSet_iff_userChoiceBox_subset`,
  `Papers.arxiv_2403_03847.convex_flexFeasibleSet`,
  `Papers.arxiv_2403_03847.zero_beta_mem_flexFeasibleSet_iff`,
  `Papers.arxiv_2403_03847.robustIneqSet`,
  `Papers.arxiv_2403_03847.robustIneqSet_eq_flexFeasibleSet`,
  `Papers.arxiv_2403_03847.convex_robustIneqSet`,
  `Papers.arxiv_2403_03847.isClosed_robustIneqSet`.
- **Flexible objectives & convexity**: `Papers.arxiv_2403_03847.linearFlexObj`,
  `Papers.arxiv_2403_03847.phiFlexObj`, `Papers.arxiv_2403_03847.quadPenalty`,
  `Papers.arxiv_2403_03847.phiFlexObj_quadPenalty_zero`,
  `Papers.arxiv_2403_03847.isMinOn_p1_of_p2_zero_weights`,
  `Papers.arxiv_2403_03847.convexOn_phiFlexObj`,
  `Papers.arxiv_2403_03847.strongConvexOn_phiFlexObj_quadPenalty`.

## Source correspondence

Anchored to `main-arXiv.tex` (`arXiv:2403.03847v1`):
- Section 2 (`\label{eq:standard}`, `P_1`): `IsMinOn f X x`,
  `zero_beta_mem_flexFeasibleSet_iff`.
- Section 2.1 (`\label{eq.p2}`, `P_{2,d}`): `unitHyperbox`, `diagMul`, `diagMatrix`,
  `userChoiceBox`, `flexDomain`, `flexFeasibleSet`,
  `mem_flexFeasibleSet_iff_userChoiceBox_subset`, `linearFlexObj`.
- Section 2.1 (`\label{eq.p2p}`, `P^φ_{2,d}`): `phiFlexObj`, `quadPenalty`,
  `convexOn_phiFlexObj`, `strongConvexOn_phiFlexObj_quadPenalty`.
- Section 2.1 (`\label{eq.p3}`, `P_{3,d}`): `perturbedEvalCLM`, `robustIneqSet`,
  `robustIneqSet_eq_flexFeasibleSet`, `convex_robustIneqSet`, `isClosed_robustIneqSet`.

## Formalization Notes

None.
-/

public section

open Set
open scoped ENNReal Matrix

namespace Papers.arxiv_2403_03847

/-! ### Unit hyperbox, diagonal perturbations, and user-choice boxes -/

section HyperboxAndDiag

/-- The unit hyperbox `[-1, 1]^n` in `EuclideanSpace ℝ (Fin n)`. -/
def unitHyperbox (n : ℕ) : Set (EuclideanSpace ℝ (Fin n)) :=
  {z | ∀ i, z i ∈ Set.Icc (-1 : ℝ) 1}

/-- Definitional unfolding of `unitHyperbox`. -/
theorem unitHyperbox_def (n : ℕ) :
    unitHyperbox n = {z : EuclideanSpace ℝ (Fin n) | ∀ i, z i ∈ Set.Icc (-1 : ℝ) 1} := by rfl

/-- Coordinatewise membership characterization for `unitHyperbox`. -/
@[simp, grind =]
theorem mem_unitHyperbox_iff {n : ℕ} {z : EuclideanSpace ℝ (Fin n)} :
    z ∈ unitHyperbox n ↔ ∀ i, z i ∈ Set.Icc (-1 : ℝ) 1 := by rfl

/-- The origin lies in `unitHyperbox n`. -/
theorem zero_mem_unitHyperbox (n : ℕ) : (0 : EuclideanSpace ℝ (Fin n)) ∈ unitHyperbox n :=
  fun _ ↦ ⟨by norm_num, by norm_num⟩

/-- `unitHyperbox n` is nonempty for every dimension `n`. -/
theorem nonempty_unitHyperbox (n : ℕ) : (unitHyperbox n).Nonempty :=
  ⟨0, zero_mem_unitHyperbox n⟩

/-- `unitHyperbox n` is convex. -/
theorem convex_unitHyperbox (n : ℕ) : Convex ℝ (unitHyperbox n) := by
  intro z₁ hz₁ z₂ hz₂ a b ha hb hab i
  simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, Set.mem_Icc]
  rcases hz₁ i with ⟨hl₁, hu₁⟩
  rcases hz₂ i with ⟨hl₂, hu₂⟩
  exact ⟨by nlinarith, by nlinarith⟩

/-- `unitHyperbox n` is closed in `EuclideanSpace ℝ (Fin n)`. -/
theorem isClosed_unitHyperbox (n : ℕ) : IsClosed (unitHyperbox n) := by
  have heq : unitHyperbox n =
      ⋂ i : Fin n, {z : EuclideanSpace ℝ (Fin n) | -1 ≤ z i ∧ z i ≤ 1} := by
    ext z; simp [Set.mem_Icc]
  rw [heq]
  exact isClosed_iInter fun i ↦
    (isClosed_le continuous_const (PiLp.continuous_apply 2 _ i)).inter
      (isClosed_le (PiLp.continuous_apply 2 _ i) continuous_const)

/-- `unitHyperbox n` is compact in `EuclideanSpace ℝ (Fin n)`. -/
theorem isCompact_unitHyperbox (n : ℕ) : IsCompact (unitHyperbox n) := by
  have hsub : unitHyperbox n ⊆ Metric.closedBall (0 : EuclideanSpace ℝ (Fin n)) (Real.sqrt n) := by
    intro z hz
    rw [Metric.mem_closedBall, dist_zero_right]
    refine Real.le_sqrt_of_sq_le ?_
    rw [EuclideanSpace.norm_sq_eq]
    calc
      ∑ i : Fin n, ‖z i‖ ^ 2 ≤ ∑ _i : Fin n, (1 : ℝ) ^ 2 := by
        refine Finset.sum_le_sum fun i _ ↦ ?_
        have hzi : |z i| ≤ 1 := abs_le.mpr (hz i)
        simpa only [Real.norm_eq_abs, sq_abs] using pow_le_pow_left₀ (abs_nonneg _) hzi 2
      _ = n := by simp
  exact Metric.isCompact_of_isClosed_isBounded (isClosed_unitHyperbox n)
    (Metric.isBounded_closedBall.subset hsub)

/-- Measurability of `unitHyperbox n` in `EuclideanSpace ℝ (Fin n)`. -/
theorem measurableSet_unitHyperbox (n : ℕ) : MeasurableSet (unitHyperbox n) :=
  (isClosed_unitHyperbox n).measurableSet

/-- Coordinatewise product `[diag(z)] β = (z_1 β_1, ..., z_n β_n)` in
`EuclideanSpace ℝ (Fin n)`. -/
def diagMul {n : ℕ} (z β : EuclideanSpace ℝ (Fin n)) : EuclideanSpace ℝ (Fin n) :=
  WithLp.toLp 2 (fun i ↦ z i * β i)

/-- Definitional unfolding of `diagMul`. -/
theorem diagMul_def {n : ℕ} (z β : EuclideanSpace ℝ (Fin n)) :
    diagMul z β = WithLp.toLp 2 (fun i ↦ z i * β i) := by rfl

/-- Coordinatewise evaluation of `diagMul`. -/
@[simp, grind =]
theorem diagMul_apply {n : ℕ} (z β : EuclideanSpace ℝ (Fin n)) (i : Fin n) :
    diagMul z β i = z i * β i := by rfl

/-- Commutativity of `diagMul`. -/
theorem diagMul_comm {n : ℕ} (z β : EuclideanSpace ℝ (Fin n)) :
    diagMul z β = diagMul β z := by
  ext i; simp only [diagMul_apply]; exact mul_comm (z i) (β i)

/-- Left-zero law for `diagMul`. -/
@[simp]
theorem diagMul_zero_left {n : ℕ} (β : EuclideanSpace ℝ (Fin n)) :
    diagMul (0 : EuclideanSpace ℝ (Fin n)) β = 0 := by
  ext i; simp

/-- Right-zero law for `diagMul`. -/
@[simp]
theorem diagMul_zero_right {n : ℕ} (z : EuclideanSpace ℝ (Fin n)) :
    diagMul z (0 : EuclideanSpace ℝ (Fin n)) = 0 := by
  ext i; simp

/-- The `n × n` diagonal matrix `[diag(z)]` associated with `z : EuclideanSpace ℝ (Fin n)`. -/
def diagMatrix {n : ℕ} (z : EuclideanSpace ℝ (Fin n)) : Matrix (Fin n) (Fin n) ℝ :=
  Matrix.diagonal z.ofLp

/-- Definitional unfolding of `diagMatrix`. -/
theorem diagMatrix_def {n : ℕ} (z : EuclideanSpace ℝ (Fin n)) :
    diagMatrix z = Matrix.diagonal z.ofLp := by rfl

/-- Entrywise evaluation of `diagMatrix`. -/
@[simp, grind =]
theorem diagMatrix_apply {n : ℕ} (z : EuclideanSpace ℝ (Fin n)) (i j : Fin n) :
    diagMatrix z i j = if i = j then z i else 0 := by
  exact Matrix.diagonal_apply z.ofLp i j

/-- Acting on `β` by `Performative.matrixToEuclideanCLM (diagMatrix z)` equals `diagMul z β`. -/
theorem matrixToEuclideanCLM_diagMatrix_eq_diagMul {n : ℕ} (z β : EuclideanSpace ℝ (Fin n)) :
    Performative.matrixToEuclideanCLM (diagMatrix z) β = diagMul z β := by
  ext i
  rw [Performative.matrixToEuclideanCLM_apply]
  simp [Matrix.toEuclideanLin, Matrix.toLpLin_apply, diagMatrix_def, Matrix.mulVec_diagonal]

/-- Continuous linear map `y ↦ y.fst + diagMul z y.snd` (`A(y) z + b(y)`) for fixed `z`. -/
noncomputable def perturbedEvalCLM {n : ℕ} (z : EuclideanSpace ℝ (Fin n)) :
    WithLp 2 (EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n)) →L[ℝ]
      EuclideanSpace ℝ (Fin n) :=
  WithLp.fstL 2 ℝ (EuclideanSpace ℝ (Fin n)) (EuclideanSpace ℝ (Fin n)) +
    (Performative.matrixToEuclideanCLM (diagMatrix z)).comp
      (WithLp.sndL 2 ℝ (EuclideanSpace ℝ (Fin n)) (EuclideanSpace ℝ (Fin n)))

/-- Definitional unfolding of `perturbedEvalCLM`. -/
theorem perturbedEvalCLM_def {n : ℕ} (z : EuclideanSpace ℝ (Fin n)) :
    perturbedEvalCLM z =
      WithLp.fstL 2 ℝ (EuclideanSpace ℝ (Fin n)) (EuclideanSpace ℝ (Fin n)) +
        (Performative.matrixToEuclideanCLM (diagMatrix z)).comp
          (WithLp.sndL 2 ℝ (EuclideanSpace ℝ (Fin n)) (EuclideanSpace ℝ (Fin n))) := by rfl

/-- Evaluation of `perturbedEvalCLM z y` equals `y.fst + diagMul z y.snd`. -/
@[simp, grind =]
theorem perturbedEvalCLM_apply {n : ℕ} (z : EuclideanSpace ℝ (Fin n))
    (y : WithLp 2 (EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n))) :
    perturbedEvalCLM z y = y.fst + diagMul z y.snd := by
  rw [perturbedEvalCLM_def, add_apply, ContinuousLinearMap.comp_apply,
    WithLp.fstL_apply, WithLp.sndL_apply, matrixToEuclideanCLM_diagMatrix_eq_diagMul]

/-- Continuity of `y ↦ y.fst + diagMul z y.snd` for fixed `z`. -/
theorem continuous_add_diagMul_fst_snd {n : ℕ} (z : EuclideanSpace ℝ (Fin n)) :
    Continuous (fun y : WithLp 2 (EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n)) ↦
      y.fst + diagMul z y.snd) := by
  simpa only [← perturbedEvalCLM_apply] using (perturbedEvalCLM z).continuous

/-- The user-choice hyperbox `∏_{i=1}^n [x_i - β_i, x_i + β_i]` centered at `x` with half-widths
`β`. -/
def userChoiceBox {n : ℕ} (x β : EuclideanSpace ℝ (Fin n)) : Set (EuclideanSpace ℝ (Fin n)) :=
  {u | ∀ i, u i ∈ Set.Icc (x i - β i) (x i + β i)}

/-- Definitional unfolding of `userChoiceBox`. -/
theorem userChoiceBox_def {n : ℕ} (x β : EuclideanSpace ℝ (Fin n)) :
    userChoiceBox x β =
      {u : EuclideanSpace ℝ (Fin n) | ∀ i, u i ∈ Set.Icc (x i - β i) (x i + β i)} := by rfl

/-- Coordinatewise membership characterization for `userChoiceBox`. -/
@[simp, grind =]
theorem mem_userChoiceBox_iff {n : ℕ} {x β u : EuclideanSpace ℝ (Fin n)} :
    u ∈ userChoiceBox x β ↔ ∀ i, u i ∈ Set.Icc (x i - β i) (x i + β i) := by rfl

/-- Shrinking flexibility radii `β₁ ≤ β₂` coordinatewise shrinks the user-choice hyperbox. -/
theorem userChoiceBox_mono {n : ℕ} {x β₁ β₂ : EuclideanSpace ℝ (Fin n)}
    (hβ : ∀ i, β₁ i ≤ β₂ i) : userChoiceBox x β₁ ⊆ userChoiceBox x β₂ := by
  intro u hu i
  rcases hu i with ⟨hl, hu'⟩
  exact ⟨by linarith [hβ i], by linarith [hβ i]⟩

end HyperboxAndDiag

/-! ### Deterministic flexible domains, feasible sets, and robust inequality sets -/

section DeterministicFormulation

/-- The flexible decision domain `Y = ℝ^n × ℝ_+^n`, represented in
`WithLp 2 (EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n))` as `{y | ∀ i, 0 ≤ y.snd i}`. -/
def flexDomain (n : ℕ) : Set (WithLp 2 (EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n))) :=
  {y | ∀ i, 0 ≤ y.snd i}

/-- Definitional unfolding of `flexDomain`. -/
theorem flexDomain_def (n : ℕ) :
    flexDomain n =
      {y : WithLp 2 (EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n)) | ∀ i, 0 ≤ y.snd i} := by
  rfl

/-- Coordinatewise membership characterization for `flexDomain`. -/
@[simp, grind =]
theorem mem_flexDomain_iff {n : ℕ}
    {y : WithLp 2 (EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n))} :
    y ∈ flexDomain n ↔ ∀ i, 0 ≤ y.snd i := by rfl

/-- Membership in `flexDomain n` means `y.snd` lies in `Performative.nonnegOrthant n`. -/
theorem mem_flexDomain_iff_snd_mem_nonnegOrthant {n : ℕ}
    {y : WithLp 2 (EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n))} :
    y ∈ flexDomain n ↔ y.snd ∈ Performative.nonnegOrthant n := by
  simp only [mem_flexDomain_iff, Performative.mem_nonnegOrthant_iff]

/-- `flexDomain n` is convex. -/
theorem convex_flexDomain (n : ℕ) : Convex ℝ (flexDomain n) := by
  have hpre : flexDomain n =
      (WithLp.sndₗ 2 ℝ (EuclideanSpace ℝ (Fin n)) (EuclideanSpace ℝ (Fin n))) ⁻¹'
        Performative.nonnegOrthant n := by
    ext y; exact mem_flexDomain_iff_snd_mem_nonnegOrthant
  rw [hpre]
  exact (Performative.convex_nonnegOrthant n).linear_preimage _

/-- `flexDomain n` is closed. -/
theorem isClosed_flexDomain (n : ℕ) : IsClosed (flexDomain n) := by
  have hpre : flexDomain n =
      (fun y : WithLp 2 (EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n)) ↦ y.snd) ⁻¹'
        Performative.nonnegOrthant n := by
    ext y; exact mem_flexDomain_iff_snd_mem_nonnegOrthant
  have hcont : Continuous
      (fun y : WithLp 2 (EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n)) ↦ y.snd) :=
    continuous_snd.comp
      (WithLp.prodContinuousLinearEquiv 2 ℝ (EuclideanSpace ℝ (Fin n))
        (EuclideanSpace ℝ (Fin n))).continuous
  rw [hpre]
  exact (Performative.isClosed_nonnegOrthant n).preimage hcont

/-- `flexDomain n` is nonempty (inhabited by `0`). -/
theorem nonempty_flexDomain (n : ℕ) : (flexDomain n).Nonempty :=
  ⟨0, mem_flexDomain_iff_snd_mem_nonnegOrthant.mpr (Performative.zero_mem_nonnegOrthant n)⟩

/-- The robust flexible feasible set for `P_{2,d}` and `P^φ_{2,d}`:
`{y ∈ flexDomain n | ∀ z ∈ unitHyperbox n, y.fst + diagMul z y.snd ∈ X}`. -/
def flexFeasibleSet {n : ℕ} (X : Set (EuclideanSpace ℝ (Fin n))) :
    Set (WithLp 2 (EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n))) :=
  {y | y ∈ flexDomain n ∧ ∀ z ∈ unitHyperbox n, y.fst + diagMul z y.snd ∈ X}

/-- Definitional unfolding of `flexFeasibleSet`. -/
theorem flexFeasibleSet_def {n : ℕ} (X : Set (EuclideanSpace ℝ (Fin n))) :
    flexFeasibleSet X =
      {y : WithLp 2 (EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n)) |
        y ∈ flexDomain n ∧ ∀ z ∈ unitHyperbox n, y.fst + diagMul z y.snd ∈ X} := by rfl

/-- Membership characterization for `flexFeasibleSet`. -/
@[simp, grind =]
theorem mem_flexFeasibleSet_iff {n : ℕ} {X : Set (EuclideanSpace ℝ (Fin n))}
    {y : WithLp 2 (EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n))} :
    y ∈ flexFeasibleSet X ↔
      y ∈ flexDomain n ∧ ∀ z ∈ unitHyperbox n, y.fst + diagMul z y.snd ∈ X := by rfl

/-- For nonnegative flexibility `β`, the image of `unitHyperbox n` under `z ↦ x + diagMul z β` is
precisely `userChoiceBox x β`. -/
theorem image_add_diagMul_unitHyperbox_eq_userChoiceBox {n : ℕ}
    {x β : EuclideanSpace ℝ (Fin n)} (hβ : ∀ i, 0 ≤ β i) :
    (fun z ↦ x + diagMul z β) '' unitHyperbox n = userChoiceBox x β := by
  ext u
  constructor
  · rintro ⟨z, hz, rfl⟩ i
    have hzi := hz i
    have hbi := hβ i
    simp only [PiLp.add_apply, diagMul_apply, Set.mem_Icc] at hzi ⊢
    exact ⟨by nlinarith, by nlinarith⟩
  · intro hu
    classical
    refine ⟨WithLp.toLp 2 (fun i ↦ if β i = 0 then 0 else (u i - x i) / β i), ?_, ?_⟩
    · intro i
      have hui := hu i
      by_cases h0 : β i = 0
      · simp [h0]
      · have hpos : 0 < β i := lt_of_le_of_ne (hβ i) (Ne.symm h0)
        simp only [h0, ↓reduceIte, Set.mem_Icc] at hui ⊢
        exact ⟨(le_div_iff₀ hpos).mpr (by linarith), (div_le_iff₀ hpos).mpr (by linarith)⟩
    · ext i
      have hui := hu i
      by_cases h0 : β i = 0
      · simp only [PiLp.add_apply, diagMul_apply, h0, ↓reduceIte, mul_zero, add_zero]
        simp only [Set.mem_Icc, h0, sub_zero, add_zero] at hui
        exact le_antisymm hui.1 hui.2
      · simp only [PiLp.add_apply, diagMul_apply, h0, ↓reduceIte]
        rw [div_mul_cancel₀ _ h0]
        ring

/-- For `y ∈ flexDomain n`, robust feasibility over `unitHyperbox n` is equivalent to inclusion of
the entire user-choice box `userChoiceBox y.fst y.snd ⊆ X`. -/
theorem forall_mem_unitHyperbox_iff_userChoiceBox_subset {n : ℕ}
    {X : Set (EuclideanSpace ℝ (Fin n))}
    {y : WithLp 2 (EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n))}
    (hy : y ∈ flexDomain n) :
    (∀ z ∈ unitHyperbox n, y.fst + diagMul z y.snd ∈ X) ↔ userChoiceBox y.fst y.snd ⊆ X := by
  rw [← image_add_diagMul_unitHyperbox_eq_userChoiceBox hy, Set.image_subset_iff]
  rfl

/-- For `y ∈ flexDomain n`, membership in `flexFeasibleSet X` is equivalent to
`userChoiceBox y.fst y.snd ⊆ X`. -/
theorem mem_flexFeasibleSet_iff_userChoiceBox_subset {n : ℕ}
    {X : Set (EuclideanSpace ℝ (Fin n))}
    {y : WithLp 2 (EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n))}
    (hy : y ∈ flexDomain n) :
    y ∈ flexFeasibleSet X ↔ userChoiceBox y.fst y.snd ⊆ X := by
  rw [mem_flexFeasibleSet_iff, and_iff_right hy,
    forall_mem_unitHyperbox_iff_userChoiceBox_subset hy]

/-- Every point inside `userChoiceBox y.fst y.snd` belongs to `X` when `y ∈ flexFeasibleSet X`. -/
theorem mem_of_mem_userChoiceBox_of_mem_flexFeasibleSet {n : ℕ}
    {X : Set (EuclideanSpace ℝ (Fin n))}
    {y : WithLp 2 (EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n))}
    {u : EuclideanSpace ℝ (Fin n)} (hy : y ∈ flexFeasibleSet X)
    (hu : u ∈ userChoiceBox y.fst y.snd) : u ∈ X :=
  (mem_flexFeasibleSet_iff_userChoiceBox_subset hy.1).mp hy hu

/-- When `X` is convex, `flexFeasibleSet X` is convex. -/
theorem convex_flexFeasibleSet {n : ℕ} {X : Set (EuclideanSpace ℝ (Fin n))} (hX : Convex ℝ X) :
    Convex ℝ (flexFeasibleSet X) := by
  intro y₁ hy₁ y₂ hy₂ a b ha hb hab
  refine ⟨convex_flexDomain n hy₁.1 hy₂.1 ha hb hab, fun z hz ↦ ?_⟩
  have hcomb : (a • y₁ + b • y₂).fst + diagMul z (a • y₁ + b • y₂).snd =
      a • (y₁.fst + diagMul z y₁.snd) + b • (y₂.fst + diagMul z y₂.snd) := by
    ext i
    simp only [PiLp.add_apply, PiLp.smul_apply, WithLp.add_fst, WithLp.smul_fst, WithLp.add_snd,
      WithLp.smul_snd, diagMul_apply, smul_eq_mul]
    ring
  rw [hcomb]
  exact hX (hy₁.2 z hz) (hy₂.2 z hz) ha hb hab

/-- Embedding `P₁` at zero flexibility `β = 0`: `(x, 0) ∈ flexFeasibleSet X ↔ x ∈ X`. -/
theorem zero_beta_mem_flexFeasibleSet_iff {n : ℕ} {X : Set (EuclideanSpace ℝ (Fin n))}
    {x : EuclideanSpace ℝ (Fin n)} :
    WithLp.toLp 2 (x, (0 : EuclideanSpace ℝ (Fin n))) ∈ flexFeasibleSet X ↔ x ∈ X := by
  constructor
  · intro hy
    simpa only [WithLp.toLp_fst, WithLp.toLp_snd, diagMul_zero_right, add_zero] using
      hy.2 0 (zero_mem_unitHyperbox n)
  · intro hx
    refine ⟨fun _ ↦ le_rfl, fun z _ ↦ ?_⟩
    simpa only [WithLp.toLp_fst, WithLp.toLp_snd, diagMul_zero_right, add_zero] using hx

/-- Every point `y ∈ flexFeasibleSet X` has nominal decision `y.fst ∈ X`. -/
theorem fst_mem_of_mem_flexFeasibleSet {n : ℕ} {X : Set (EuclideanSpace ℝ (Fin n))}
    {y : WithLp 2 (EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n))}
    (hy : y ∈ flexFeasibleSet X) : y.fst ∈ X := by
  have h0 := hy.2 0 (zero_mem_unitHyperbox n)
  rwa [diagMul_zero_left, add_zero] at h0

/-- The robust inequality feasible set for `P_{3,d}`:
`{y ∈ flexDomain n | ∀ z ∈ unitHyperbox n, ∀ j, h (y.fst + diagMul z y.snd) j ≤ 0}`. -/
def robustIneqSet {n m : ℕ} (h : EuclideanSpace ℝ (Fin n) → Fin m → ℝ) :
    Set (WithLp 2 (EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n))) :=
  {y | y ∈ flexDomain n ∧ ∀ z ∈ unitHyperbox n, ∀ j, h (y.fst + diagMul z y.snd) j ≤ 0}

/-- Definitional unfolding of `robustIneqSet`. -/
theorem robustIneqSet_def {n m : ℕ} (h : EuclideanSpace ℝ (Fin n) → Fin m → ℝ) :
    robustIneqSet h =
      {y : WithLp 2 (EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n)) |
        y ∈ flexDomain n ∧ ∀ z ∈ unitHyperbox n, ∀ j, h (y.fst + diagMul z y.snd) j ≤ 0} := by
  rfl

/-- Membership characterization for `robustIneqSet`. -/
@[simp, grind =]
theorem mem_robustIneqSet_iff {n m : ℕ} {h : EuclideanSpace ℝ (Fin n) → Fin m → ℝ}
    {y : WithLp 2 (EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n))} :
    y ∈ robustIneqSet h ↔
      y ∈ flexDomain n ∧ ∀ z ∈ unitHyperbox n, ∀ j, h (y.fst + diagMul z y.snd) j ≤ 0 := by rfl

/-- Equivalence between `robustIneqSet h` and `flexFeasibleSet {u | ∀ j, h u j ≤ 0}`. -/
theorem robustIneqSet_eq_flexFeasibleSet {n m : ℕ}
    (h : EuclideanSpace ℝ (Fin n) → Fin m → ℝ) :
    robustIneqSet h = flexFeasibleSet {u | ∀ j, h u j ≤ 0} := by rfl

/-- When each inequality component `u ↦ h u j` is convex on `Set.univ`, `robustIneqSet h` is
convex. -/
theorem convex_robustIneqSet {n m : ℕ} {h : EuclideanSpace ℝ (Fin n) → Fin m → ℝ}
    (hh : ∀ j : Fin m, ConvexOn ℝ Set.univ (fun u ↦ h u j)) :
    Convex ℝ (robustIneqSet h) := by
  rw [robustIneqSet_eq_flexFeasibleSet]
  refine convex_flexFeasibleSet ?_
  have hsub : {u : EuclideanSpace ℝ (Fin n) | ∀ j, h u j ≤ 0} =
      ⋂ j : Fin m, {u : EuclideanSpace ℝ (Fin n) | u ∈ Set.univ ∧ h u j ≤ 0} := by
    ext u; simp
  rw [hsub]
  exact convex_iInter fun j ↦ (hh j).convex_le 0

/-- When each inequality component `u ↦ h u j` is continuous, `robustIneqSet h` is closed. -/
theorem isClosed_robustIneqSet {n m : ℕ} {h : EuclideanSpace ℝ (Fin n) → Fin m → ℝ}
    (hh : ∀ j : Fin m, Continuous (fun u ↦ h u j)) :
    IsClosed (robustIneqSet h) := by
  have heq : robustIneqSet h =
      flexDomain n ∩
        ⋂ z ∈ unitHyperbox n, ⋂ j : Fin m,
          {y : WithLp 2 (EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n)) |
            h (y.fst + diagMul z y.snd) j ≤ 0} := by
    ext y
    simp [mem_robustIneqSet_iff]
  rw [heq]
  refine (isClosed_flexDomain n).inter (isClosed_biInter fun z _ ↦ isClosed_iInter fun j ↦ ?_)
  exact isClosed_le ((hh j).comp (continuous_add_diagMul_fst_snd z)) continuous_const

/-- Compatibility of the matrix-affine representation `A(y) z + b(y)` with `y.fst + diagMul z y.snd`
where `A(y) = [diag(β)]` and `b(y) = x`. -/
theorem matrixToEuclideanCLM_diagMatrix_snd_add_fst {n : ℕ}
    (y : WithLp 2 (EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n)))
    (z : EuclideanSpace ℝ (Fin n)) :
    Performative.matrixToEuclideanCLM (diagMatrix y.snd) z + y.fst = y.fst + diagMul z y.snd := by
  rw [matrixToEuclideanCLM_diagMatrix_eq_diagMul, diagMul_comm, add_comm]

end DeterministicFormulation

/-! ### Flexible objectives, convexity, and strong convexity -/

section FlexibleObjectives

/-- Linear flexible objective `f(x) - ∑ i, w_i β_i` for `P_{2,d}`. -/
def linearFlexObj {n : ℕ} (w : Fin n → ℝ) (f : EuclideanSpace ℝ (Fin n) → ℝ)
    (y : WithLp 2 (EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n))) : ℝ :=
  f y.fst - ∑ i, w i * y.snd i

/-- Definitional unfolding of `linearFlexObj`. -/
theorem linearFlexObj_def {n : ℕ} (w : Fin n → ℝ) (f : EuclideanSpace ℝ (Fin n) → ℝ)
    (y : WithLp 2 (EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n))) :
    linearFlexObj w f y = f y.fst - ∑ i, w i * y.snd i := by rfl

/-- Evaluation of `linearFlexObj`. -/
@[simp, grind =]
theorem linearFlexObj_apply {n : ℕ} (w : Fin n → ℝ) (f : EuclideanSpace ℝ (Fin n) → ℝ)
    (y : WithLp 2 (EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n))) :
    linearFlexObj w f y = f y.fst - ∑ i, w i * y.snd i := by rfl

/-- Generalized flexible objective `f(x) + ∑ i, w_i φ_i(β_i)` for `P^φ_{2,d}`. -/
def phiFlexObj {n : ℕ} (w : Fin n → ℝ) (φ : Fin n → ℝ → ℝ)
    (f : EuclideanSpace ℝ (Fin n) → ℝ)
    (y : WithLp 2 (EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n))) : ℝ :=
  f y.fst + ∑ i, w i * φ i (y.snd i)

/-- Definitional unfolding of `phiFlexObj`. -/
theorem phiFlexObj_def {n : ℕ} (w : Fin n → ℝ) (φ : Fin n → ℝ → ℝ)
    (f : EuclideanSpace ℝ (Fin n) → ℝ)
    (y : WithLp 2 (EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n))) :
    phiFlexObj w φ f y = f y.fst + ∑ i, w i * φ i (y.snd i) := by rfl

/-- Evaluation of `phiFlexObj`. -/
@[simp, grind =]
theorem phiFlexObj_apply {n : ℕ} (w : Fin n → ℝ) (φ : Fin n → ℝ → ℝ)
    (f : EuclideanSpace ℝ (Fin n) → ℝ)
    (y : WithLp 2 (EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n))) :
    phiFlexObj w φ f y = f y.fst + ∑ i, w i * φ i (y.snd i) := by rfl

/-- Quadratic flexibility penalty `φ(t) = -t + (ε / 2) t^2`. -/
noncomputable def quadPenalty (ε : ℝ) (t : ℝ) : ℝ :=
  -t + (ε / 2) * t ^ 2

/-- Definitional unfolding of `quadPenalty`. -/
theorem quadPenalty_def (ε t : ℝ) : quadPenalty ε t = -t + (ε / 2) * t ^ 2 := by rfl

/-- Evaluation of `quadPenalty`. -/
@[simp, grind =]
theorem quadPenalty_apply (ε t : ℝ) : quadPenalty ε t = -t + (ε / 2) * t ^ 2 := by rfl

/-- At `ε = 0`, `phiFlexObj` with `quadPenalty 0` reduces to `linearFlexObj`. -/
theorem phiFlexObj_quadPenalty_zero {n : ℕ} (w : Fin n → ℝ) (f : EuclideanSpace ℝ (Fin n) → ℝ)
    (y : WithLp 2 (EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n))) :
    phiFlexObj w (fun _ ↦ quadPenalty 0) f y = linearFlexObj w f y := by
  simp only [phiFlexObj_apply, quadPenalty_apply, zero_div, zero_mul, add_zero, mul_neg,
    Finset.sum_neg_distrib, linearFlexObj_apply]
  ring

/-- On `β = 0`, `linearFlexObj w f` coincides with `f`. -/
theorem linearFlexObj_zero_beta {n : ℕ} (w : Fin n → ℝ) (f : EuclideanSpace ℝ (Fin n) → ℝ)
    (x : EuclideanSpace ℝ (Fin n)) :
    linearFlexObj w f (WithLp.toLp 2 (x, (0 : EuclideanSpace ℝ (Fin n)))) = f x := by
  simp

/-- If `w = 0`, then any `P_{2,d}` minimizer `y ∈ flexFeasibleSet X` projects via `y.fst` to a
`P₁` minimizer of `f` on `X`. -/
theorem isMinOn_p1_of_p2_zero_weights {n : ℕ} {X : Set (EuclideanSpace ℝ (Fin n))}
    {f : EuclideanSpace ℝ (Fin n) → ℝ}
    {y : WithLp 2 (EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n))}
    (hmin : IsMinOn (linearFlexObj (0 : Fin n → ℝ) f) (flexFeasibleSet X) y) :
    IsMinOn f X y.fst := by
  intro x hx
  have hle := hmin (zero_beta_mem_flexFeasibleSet_iff.mpr hx)
  simpa using hle

/-- Convexity of `phiFlexObj w φ f` on any convex set `S`, given nonnegative weights `w_i ≥ 0`,
convex `f`, and convex `φ_i`. -/
theorem convexOn_phiFlexObj {n : ℕ}
    {S : Set (WithLp 2 (EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n)))}
    (hS : Convex ℝ S) {w : Fin n → ℝ} {φ : Fin n → ℝ → ℝ}
    {f : EuclideanSpace ℝ (Fin n) → ℝ} (hw : ∀ i, 0 ≤ w i) (hf : ConvexOn ℝ Set.univ f)
    (hφ : ∀ i, ConvexOn ℝ Set.univ (φ i)) :
    ConvexOn ℝ S (phiFlexObj w φ f) := by
  refine ⟨hS, fun y₁ _ y₂ _ a b ha hb hab ↦ ?_⟩
  have hf_ineq : f (a • y₁.fst + b • y₂.fst) ≤ a * f y₁.fst + b * f y₂.fst := by
    simpa only [smul_eq_mul] using hf.2 (Set.mem_univ y₁.fst) (Set.mem_univ y₂.fst) ha hb hab
  have hsum_ineq : ∑ i : Fin n, w i * φ i (a * y₁.snd i + b * y₂.snd i) ≤
      a * (∑ i : Fin n, w i * φ i (y₁.snd i)) +
        b * (∑ i : Fin n, w i * φ i (y₂.snd i)) := by
    rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_le_sum fun i _ ↦ ?_
    have hφi := (hφ i).2 (Set.mem_univ (y₁.snd i)) (Set.mem_univ (y₂.snd i)) ha hb hab
    simp only [smul_eq_mul] at hφi
    have hmul := mul_le_mul_of_nonneg_left hφi (hw i)
    linarith
  simp only [phiFlexObj_apply, WithLp.add_fst, WithLp.smul_fst, WithLp.add_snd, WithLp.smul_snd,
    PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
  linarith

private lemma quadPenalty_convex_comb_eq (ε a b u v : ℝ) (hab : a + b = 1) :
    quadPenalty ε (a * u + b * v) =
      a * quadPenalty ε u + b * quadPenalty ε v - a * b * (ε / 2 * (u - v) ^ 2) := by
  rw [quadPenalty_apply, quadPenalty_apply, quadPenalty_apply]
  obtain rfl := eq_sub_of_add_eq hab
  ring

/-- Strong convexity of `phiFlexObj w (fun _ ↦ quadPenalty ε) f` on any convex set `S`, with
modulus `min γ_x (w_min * ε)` whenever `f` is `γ_x`-strongly convex, `0 ≤ ε`, and
`∀ i, w_min ≤ w i`. -/
theorem strongConvexOn_phiFlexObj_quadPenalty {n : ℕ}
    {S : Set (WithLp 2 (EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n)))}
    (hS : Convex ℝ S) {w : Fin n → ℝ} {w_min γ_x ε : ℝ} (hw : ∀ i, w_min ≤ w i)
    (hε : 0 ≤ ε) {f : EuclideanSpace ℝ (Fin n) → ℝ} (hf : StrongConvexOn Set.univ γ_x f) :
    StrongConvexOn S (min γ_x (w_min * ε)) (phiFlexObj w (fun _ ↦ quadPenalty ε) f) := by
  refine ⟨hS, fun y₁ _ y₂ _ a b ha hb hab ↦ ?_⟩
  set m : ℝ := min γ_x (w_min * ε)
  have hm_left : m ≤ γ_x := min_le_left _ _
  have hm_right : m ≤ w_min * ε := min_le_right _ _
  have hf_sc := hf.2 (Set.mem_univ y₁.fst) (Set.mem_univ y₂.fst) ha hb hab
  simp only [smul_eq_mul] at hf_sc
  have hf_bound : f (a • y₁.fst + b • y₂.fst) ≤
      a * f y₁.fst + b * f y₂.fst - a * b * (m / 2 * ‖y₁.fst - y₂.fst‖ ^ 2) := by
    have hmul : a * b * (m / 2 * ‖y₁.fst - y₂.fst‖ ^ 2) ≤
        a * b * (γ_x / 2 * ‖y₁.fst - y₂.fst‖ ^ 2) := by gcongr
    linarith
  have hsum_bound : ∑ i : Fin n, w i * quadPenalty ε (a * y₁.snd i + b * y₂.snd i) ≤
      a * (∑ i : Fin n, w i * quadPenalty ε (y₁.snd i)) +
        b * (∑ i : Fin n, w i * quadPenalty ε (y₂.snd i)) -
        a * b * (m / 2 * ‖y₁.snd - y₂.snd‖ ^ 2) := by
    have hnorm_snd : ‖y₁.snd - y₂.snd‖ ^ 2 = ∑ i : Fin n, (y₁.snd i - y₂.snd i) ^ 2 := by
      rw [EuclideanSpace.norm_sq_eq]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      simp [Real.norm_eq_abs]
    rw [hnorm_snd, Finset.mul_sum, Finset.mul_sum, Finset.mul_sum, Finset.mul_sum,
      ← Finset.sum_add_distrib, ← Finset.sum_sub_distrib]
    refine Finset.sum_le_sum fun i _ ↦ ?_
    rw [quadPenalty_convex_comb_eq ε a b (y₁.snd i) (y₂.snd i) hab]
    have hwi : m ≤ w i * ε := hm_right.trans (mul_le_mul_of_nonneg_right (hw i) hε)
    have hquad : a * b * (m / 2 * (y₁.snd i - y₂.snd i) ^ 2) ≤
        w i * (a * b * (ε / 2 * (y₁.snd i - y₂.snd i) ^ 2)) := by
      have hmul : m * (a * b * (y₁.snd i - y₂.snd i) ^ 2) ≤
          (w i * ε) * (a * b * (y₁.snd i - y₂.snd i) ^ 2) :=
        mul_le_mul_of_nonneg_right hwi (by positivity)
      linarith
    linarith
  have hnorm_prod : ‖y₁ - y₂‖ ^ 2 = ‖y₁.fst - y₂.fst‖ ^ 2 + ‖y₁.snd - y₂.snd‖ ^ 2 := by
    simpa only [WithLp.sub_fst, WithLp.sub_snd] using WithLp.prod_norm_sq_eq_of_L2 (y₁ - y₂)
  simp only [phiFlexObj_apply, WithLp.add_fst, WithLp.smul_fst, WithLp.add_snd, WithLp.smul_snd,
    PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
  rw [hnorm_prod]
  linarith

end FlexibleObjectives

end Papers.arxiv_2403_03847
