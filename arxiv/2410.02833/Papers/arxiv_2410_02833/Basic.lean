module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Francisco Daunas, Iñaki Esnaola, Samir M.
   Perlaza, H. Vincent Poor, "Asymmetry of the Relative Entropy in the Regularization of
   Empirical Risk Minimization", arXiv:2410.02833, https://arxiv.org/abs/2410.02833. Original
   paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Analysis.GibbsMeasuresAs.FreeEnergy
public import TauCeti.InformationTheory.KullbackLeibler.Tilted
public import TauCeti.MeasureTheory.Measure.Support

/-!
# ERM-RER Framework and Type-I Gibbs Solution

This module formalizes the foundational objects of Empirical Risk Minimization with Relative
Entropy Regularization (ERM-RER):

- Dataset-induced empirical risk functions `MeasureTheory.empiricalRiskFn`, the ERM minimizer
  set `MeasureTheory.ermMinimizerSet`, expected empirical risk
  `MeasureTheory.expectedEmpiricalRisk`, and extended empirical risk
  `MeasureTheory.lintegralEmpiricalRisk`.
- Absolute-continuity constraint domains `MeasureTheory.triangleUpSet` ($\triangle_Q$),
  `MeasureTheory.triangleDownSet` ($\bigtriangledown_Q$), and `MeasureTheory.circleSet`
  ($\bigcirc_Q = \bigtriangledown_Q \cap \triangle_Q$).
- Risk separability `MeasureTheory.IsSeparableRisk` and its exact equivalence with non-constancy
  almost everywhere, plus $(\delta, \varepsilon)$-optimality `MeasureTheory.IsDeltaEpsilonOptimal`.
- The Type-I cumulant generating function `MeasureTheory.cumulantGenFun` and Boltzmann-Gibbs
  posterior `MeasureTheory.type1GibbsOf`, together with unconditional integrability, extended
  and real variational optimality over $\triangle_Q$, Radon-Nikodym density formulas, support
  preservation, and sensitivity `MeasureTheory.sensitivityType1`.

## Main declarations

- `Papers.arxiv_2410_02833.empiricalRiskFn`, `Papers.arxiv_2410_02833.ermMinimizerSet`:
  dataset-induced empirical risk and ERM solution set.
- `Papers.arxiv_2410_02833.expectedEmpiricalRisk`,
  `Papers.arxiv_2410_02833.lintegralEmpiricalRisk`: real and extended expected empirical risk
  functionals.
- `Papers.arxiv_2410_02833.triangleUpSet`, `Papers.arxiv_2410_02833.triangleDownSet`,
  `Papers.arxiv_2410_02833.circleSet`: optimization domains for Type-I, Type-II, and mutually
  absolutely continuous measures.
- `Papers.arxiv_2410_02833.IsSeparableRisk`,
  `Papers.arxiv_2410_02833.not_isSeparableRisk_iff_exists_ae_eq_const`: separability predicate and
  equivalence with almost-everywhere constancy for nonnegative risks.
- `Papers.arxiv_2410_02833.sublevelRiskSet`, `Papers.arxiv_2410_02833.IsDeltaEpsilonOptimal`:
  sublevel sets and $(\delta, \varepsilon)$-optimality.
- `Papers.arxiv_2410_02833.cumulantGenFun`, `Papers.arxiv_2410_02833.type1GibbsOf`,
  `Papers.arxiv_2410_02833.type1Obj`, `Papers.arxiv_2410_02833.lintegralType1Obj`,
  `Papers.arxiv_2410_02833.IsType1Minimizer`, `Papers.arxiv_2410_02833.sensitivityType1`: Type-I
  ERM-RER solution, optimality, support equality, and sensitivity identity.

## Source correspondence

- `\label{EqTheDataSet}`, `\label{EqEll}`, `\label{EqLxy}`, `\label{EqOriginalOP}`,
  `\label{EqHatTheta}`: `Papers.arxiv_2410_02833.empiricalRiskFn`,
  `Papers.arxiv_2410_02833.ermMinimizerSet`,
  `Papers.arxiv_2410_02833.exists_classifier_loss_eq_risk`.
- `\label{DefEmpiricalRisk}`, `\label{EqRxy}`: `Papers.arxiv_2410_02833.expectedEmpiricalRisk`,
  `Papers.arxiv_2410_02833.lintegralEmpiricalRisk`.
- `\label{DefSetTriangUp}`, `\label{DefSetTriangDown}`, `\label{Eq_ProofThT2_setofmeasures}`:
  `Papers.arxiv_2410_02833.triangleUpSet`, `Papers.arxiv_2410_02833.triangleDownSet`,
  `Papers.arxiv_2410_02833.circleSet`.
- `\label{DefSeparableLxy}`: `Papers.arxiv_2410_02833.IsSeparableRisk`,
  `Papers.arxiv_2410_02833.not_isSeparableRisk_iff_exists_ae_eq_const`.
- `\label{EqDefKfunction}`, `\label{EqOpType1ERMRERNormal}`, `\label{lemm_OptimalModelType1}`,
  `\label{EqGenpdfType1}`: `Papers.arxiv_2410_02833.cumulantGenFun`,
  `Papers.arxiv_2410_02833.type1GibbsOf`,
  `Papers.arxiv_2410_02833.lintegralType1Obj_eq_add_klDiv_type1GibbsOf`,
  `Papers.arxiv_2410_02833.isType1Minimizer_iff_eq_type1GibbsOf`,
  `Papers.arxiv_2410_02833.rnDeriv_type1GibbsOf`,
  `Papers.arxiv_2410_02833.support_type1GibbsOf_eq`.
- `\label{EqType2LsetLamb2zero}`, `\label{DefDeltaEpsilonOp}`:
  `Papers.arxiv_2410_02833.sublevelRiskSet`, `Papers.arxiv_2410_02833.IsDeltaEpsilonOptimal`.
- `\label{DefERMSensitivity}`: `Papers.arxiv_2410_02833.sensitivityType1`,
  `Papers.arxiv_2410_02833.sensitivityType1_eq_klDiv`.
-/

@[expose] public section

open MeasureTheory ProbabilityTheory Real InformationTheory Set
open scoped ENNReal NNReal Topology

namespace Papers.arxiv_2410_02833

section EmpiricalRisk

variable {M : Type*}

/-- The empirical risk function `L_z : M → ℝ` induced by a classifier `f : M → X → Y`,
nonnegative loss `ℓ : Y → Y → ℝ`, and dataset `z : Fin n → X × Y`. -/
noncomputable def empiricalRiskFn {X Y : Type*} {n : ℕ} (f : M → X → Y) (ℓ : Y → Y → ℝ)
    (z : Fin n → X × Y) (θ : M) : ℝ :=
  (n : ℝ)⁻¹ * ∑ i : Fin n, ℓ (f θ (z i).1) (z i).2

/-- Defining formula for `MeasureTheory.empiricalRiskFn`. -/
theorem empiricalRiskFn_def {X Y : Type*} {n : ℕ} (f : M → X → Y) (ℓ : Y → Y → ℝ)
    (z : Fin n → X × Y) (θ : M) :
    empiricalRiskFn f ℓ z θ = (n : ℝ)⁻¹ * ∑ i : Fin n, ℓ (f θ (z i).1) (z i).2 :=
  rfl

/-- If the point-loss `ℓ` is nonnegative, the empirical risk function is everywhere
nonnegative. -/
@[simp]
theorem empiricalRiskFn_nonneg {X Y : Type*} {n : ℕ} {f : M → X → Y} {ℓ : Y → Y → ℝ}
    (hℓ : ∀ y₁ y₂, 0 ≤ ℓ y₁ y₂) (z : Fin n → X × Y) (θ : M) :
    0 ≤ empiricalRiskFn f ℓ z θ := by
  rw [empiricalRiskFn_def]
  exact mul_nonneg (inv_nonneg.mpr (Nat.cast_nonneg n))
    (Finset.sum_nonneg fun _ _ ↦ hℓ _ _)

/-- The ERM solution set `T(z) = {θ : M | ∀ θ', L θ ≤ L θ'}` of global minimizers of `L`. -/
def ermMinimizerSet (L : M → ℝ) : Set M :=
  {θ : M | ∀ θ' : M, L θ ≤ L θ'}

/-- Defining formula for `MeasureTheory.ermMinimizerSet`. -/
theorem ermMinimizerSet_def (L : M → ℝ) :
    ermMinimizerSet L = {θ : M | ∀ θ' : M, L θ ≤ L θ'} :=
  rfl

/-- Membership characterization for `MeasureTheory.ermMinimizerSet`. -/
@[simp, grind =]
theorem mem_ermMinimizerSet_iff {L : M → ℝ} {θ : M} :
    θ ∈ ermMinimizerSet L ↔ ∀ θ' : M, L θ ≤ L θ' :=
  Iff.rfl

/-- Sublevel (Rashomon) set `L_z(δ) = {θ : M | L θ ≤ δ}`. -/
def sublevelRiskSet (L : M → ℝ) (delta : ℝ) : Set M :=
  {θ : M | L θ ≤ delta}

/-- Defining formula for `MeasureTheory.sublevelRiskSet`. -/
theorem sublevelRiskSet_def (L : M → ℝ) (delta : ℝ) :
    sublevelRiskSet L delta = {θ : M | L θ ≤ delta} :=
  rfl

/-- Membership characterization for `MeasureTheory.sublevelRiskSet`. -/
@[simp, grind =]
theorem mem_sublevelRiskSet_iff {L : M → ℝ} {delta : ℝ} {θ : M} :
    θ ∈ sublevelRiskSet L delta ↔ L θ ≤ delta :=
  Iff.rfl

/-- Monotonicity of sublevel sets in the threshold `delta`. -/
theorem sublevelRiskSet_mono {L : M → ℝ} {d₁ d₂ : ℝ} (hd : d₁ ≤ d₂) :
    sublevelRiskSet L d₁ ⊆ sublevelRiskSet L d₂ :=
  fun _ h ↦ le_trans h hd

section

variable [MeasurableSpace M]

/-- Measurability of `empiricalRiskFn` from componentwise measurability of each labeled sample. -/
theorem measurable_empiricalRiskFn {X Y : Type*} {n : ℕ} {f : M → X → Y} {ℓ : Y → Y → ℝ}
    (hfℓ : ∀ x y, Measurable fun θ ↦ ℓ (f θ x) y) (z : Fin n → X × Y) :
    Measurable (empiricalRiskFn f ℓ z) := by
  rw [funext (empiricalRiskFn_def f ℓ z)]
  exact (Finset.measurable_sum _ fun i _ ↦ hfℓ (z i).1 (z i).2).const_mul _

/-- Every nonnegative measurable function `L : M → ℝ` arises as `empiricalRiskFn` for a single
labeled sample with nonnegative zero-diagonal loss. -/
theorem exists_classifier_loss_eq_risk {L : M → ℝ} (hL0 : ∀ θ, 0 ≤ L θ) (hLm : Measurable L) :
    ∃ (f : M → Unit → ℝ) (ℓ : ℝ → ℝ → ℝ) (z : Fin 1 → Unit × ℝ),
      (∀ y₁ y₂, 0 ≤ ℓ y₁ y₂) ∧ (∀ y, ℓ y y = 0) ∧
        (∀ x y, Measurable fun θ ↦ ℓ (f θ x) y) ∧ empiricalRiskFn f ℓ z = L := by
  refine ⟨fun θ _ ↦ L θ, fun y₁ y₂ ↦ |y₁ - y₂|, fun _ ↦ ((), 0),
    fun _ _ ↦ abs_nonneg _, fun y ↦ by simp,
    fun _ y ↦ continuous_abs.measurable.comp (hLm.sub_const y), ?_⟩
  ext θ
  simp [empiricalRiskFn_def, abs_of_nonneg (hL0 θ)]

/-- The real-valued expected empirical risk `R_z(P) = ∫ θ, L θ ∂P`. Callers using Bochner
integrals should guard with `Integrable L P` or use `lintegralEmpiricalRisk`. -/
noncomputable def expectedEmpiricalRisk (L : M → ℝ) (P : Measure M) : ℝ :=
  ∫ θ, L θ ∂P

/-- Defining formula for `MeasureTheory.expectedEmpiricalRisk`. -/
theorem expectedEmpiricalRisk_def (L : M → ℝ) (P : Measure M) :
    expectedEmpiricalRisk L P = ∫ θ, L θ ∂P :=
  rfl

/-- Linearity in additive constants for `expectedEmpiricalRisk` against a probability measure. -/
theorem expectedEmpiricalRisk_add_const {L : M → ℝ} {P : Measure M} [IsProbabilityMeasure P]
    (hL : Integrable L P) (c : ℝ) :
    expectedEmpiricalRisk (fun θ ↦ L θ + c) P = expectedEmpiricalRisk L P + c := by
  rw [expectedEmpiricalRisk_def, integral_add hL (integrable_const c), integral_const,
    probReal_univ, smul_eq_mul, one_mul, expectedEmpiricalRisk_def]

/-- Expected empirical risk of a constant risk function against a probability measure. -/
@[simp]
theorem expectedEmpiricalRisk_const (c : ℝ) (P : Measure M) [IsProbabilityMeasure P] :
    expectedEmpiricalRisk (fun _ ↦ c) P = c := by
  simp [expectedEmpiricalRisk_def]

/-- Congruence of `expectedEmpiricalRisk` under almost-everywhere equal risks. -/
theorem expectedEmpiricalRisk_congr_ae {L₁ L₂ : M → ℝ} {P : Measure M} (h : L₁ =ᵐ[P] L₂) :
    expectedEmpiricalRisk L₁ P = expectedEmpiricalRisk L₂ P :=
  integral_congr_ae h

/-- The extended-real expected empirical risk `∫⁻ θ, ENNReal.ofReal (L θ) ∂P : ℝ≥0∞`, valid for
arbitrary nonnegative measurable risks without integrability assumptions. -/
noncomputable def lintegralEmpiricalRisk (L : M → ℝ) (P : Measure M) : ℝ≥0∞ :=
  ∫⁻ θ, ENNReal.ofReal (L θ) ∂P

/-- Defining formula for `MeasureTheory.lintegralEmpiricalRisk`. -/
theorem lintegralEmpiricalRisk_def (L : M → ℝ) (P : Measure M) :
    lintegralEmpiricalRisk L P = ∫⁻ θ, ENNReal.ofReal (L θ) ∂P :=
  rfl

/-- Bridge between extended and real expected empirical risks under integrability and
almost-everywhere nonnegativity. -/
theorem expectedEmpiricalRisk_eq_toReal_lintegral {L : M → ℝ} {P : Measure M}
    (hL : Integrable L P) (hL0 : 0 ≤ᵐ[P] L) :
    expectedEmpiricalRisk L P = (lintegralEmpiricalRisk L P).toReal := by
  rw [expectedEmpiricalRisk_def, lintegralEmpiricalRisk_def,
    ← ofReal_integral_eq_lintegral_ofReal hL hL0, ENNReal.toReal_ofReal (integral_nonneg_of_ae hL0)]

/-- For nonnegative integrable risks, the extended expected empirical risk equals
`ENNReal.ofReal (expectedEmpiricalRisk L P)`. -/
theorem ofReal_expectedEmpiricalRisk_eq_lintegral {L : M → ℝ} {P : Measure M}
    (hL : Integrable L P) (hL0 : 0 ≤ᵐ[P] L) :
    ENNReal.ofReal (expectedEmpiricalRisk L P) = lintegralEmpiricalRisk L P := by
  rw [expectedEmpiricalRisk_def, lintegralEmpiricalRisk_def,
    ofReal_integral_eq_lintegral_ofReal hL hL0]

/-- Measurability of the sublevel set `sublevelRiskSet L delta` when `L` is measurable. -/
theorem measurableSet_sublevelRiskSet {L : M → ℝ} (hL : Measurable L) (delta : ℝ) :
    MeasurableSet (sublevelRiskSet L delta) :=
  hL measurableSet_Iic

/-- A probability measure `P` is `(δ, ε)`-optimal for `L` if `0 < delta`, `0 < eps`, `eps < 1`,
and `P (L_z(δ)) > 1 - ε`. -/
def IsDeltaEpsilonOptimal (L : M → ℝ) (delta eps : ℝ) (P : Measure M) : Prop :=
  0 < delta ∧ 0 < eps ∧ eps < 1 ∧ IsProbabilityMeasure P ∧
    ENNReal.ofReal (1 - eps) < P (sublevelRiskSet L delta)

/-- Defining equivalence for `MeasureTheory.IsDeltaEpsilonOptimal`. -/
theorem isDeltaEpsilonOptimal_def (L : M → ℝ) (delta eps : ℝ) (P : Measure M) :
    IsDeltaEpsilonOptimal L delta eps P ↔
      0 < delta ∧ 0 < eps ∧ eps < 1 ∧ IsProbabilityMeasure P ∧
        ENNReal.ofReal (1 - eps) < P (sublevelRiskSet L delta) :=
  Iff.rfl

/-- Simp characterization for `MeasureTheory.IsDeltaEpsilonOptimal`. -/
@[simp, grind =]
theorem isDeltaEpsilonOptimal_iff {L : M → ℝ} {delta eps : ℝ} {P : Measure M} :
    IsDeltaEpsilonOptimal L delta eps P ↔
      0 < delta ∧ 0 < eps ∧ eps < 1 ∧ IsProbabilityMeasure P ∧
        ENNReal.ofReal (1 - eps) < P (sublevelRiskSet L delta) :=
  Iff.rfl

end

end EmpiricalRisk

section Domains

variable {M : Type*} [MeasurableSpace M]

/-- The Type-I optimization domain `△_Q(M) = {P : Measure M | IsProbabilityMeasure P ∧ P ≪ Q}`. -/
def triangleUpSet (Q : Measure M) : Set (Measure M) :=
  {P : Measure M | IsProbabilityMeasure P ∧ P ≪ Q}

/-- Defining formula for `MeasureTheory.triangleUpSet`. -/
theorem triangleUpSet_def (Q : Measure M) :
    triangleUpSet Q = {P : Measure M | IsProbabilityMeasure P ∧ P ≪ Q} :=
  rfl

/-- Membership characterization for `MeasureTheory.triangleUpSet`. -/
@[simp, grind =]
theorem mem_triangleUpSet_iff {Q P : Measure M} :
    P ∈ triangleUpSet Q ↔ IsProbabilityMeasure P ∧ P ≪ Q :=
  Iff.rfl

/-- The Type-II optimization domain `▽_Q(M) = {P : Measure M | IsProbabilityMeasure P ∧ Q ≪ P}`. -/
def triangleDownSet (Q : Measure M) : Set (Measure M) :=
  {P : Measure M | IsProbabilityMeasure P ∧ Q ≪ P}

/-- Defining formula for `MeasureTheory.triangleDownSet`. -/
theorem triangleDownSet_def (Q : Measure M) :
    triangleDownSet Q = {P : Measure M | IsProbabilityMeasure P ∧ Q ≪ P} :=
  rfl

/-- Membership characterization for `MeasureTheory.triangleDownSet`. -/
@[simp, grind =]
theorem mem_triangleDownSet_iff {Q P : Measure M} :
    P ∈ triangleDownSet Q ↔ IsProbabilityMeasure P ∧ Q ≪ P :=
  Iff.rfl

/-- The ancillary mutual absolute-continuity domain `○_Q(M) = ▽_Q(M) ∩ △_Q(M)`. -/
def circleSet (Q : Measure M) : Set (Measure M) :=
  triangleDownSet Q ∩ triangleUpSet Q

/-- Defining formula for `MeasureTheory.circleSet`. -/
theorem circleSet_def (Q : Measure M) :
    circleSet Q = triangleDownSet Q ∩ triangleUpSet Q :=
  rfl

/-- Membership characterization for `MeasureTheory.circleSet`. -/
@[simp, grind =]
theorem mem_circleSet_iff {Q P : Measure M} :
    P ∈ circleSet Q ↔ IsProbabilityMeasure P ∧ Q ≪ P ∧ P ≪ Q := by
  simp only [circleSet_def, Set.mem_inter_iff, mem_triangleDownSet_iff, mem_triangleUpSet_iff]
  tauto

/-- `circleSet Q` is contained in `triangleDownSet Q`. -/
theorem circleSet_subset_triangleDownSet (Q : Measure M) :
    circleSet Q ⊆ triangleDownSet Q :=
  Set.inter_subset_left

/-- `circleSet Q` is contained in `triangleUpSet Q`. -/
theorem circleSet_subset_triangleUpSet (Q : Measure M) :
    circleSet Q ⊆ triangleUpSet Q :=
  Set.inter_subset_right

/-- Every probability measure belongs to its own `circleSet`. -/
theorem self_mem_circleSet (Q : Measure M) [IsProbabilityMeasure Q] :
    Q ∈ circleSet Q :=
  mem_circleSet_iff.mpr ⟨‹IsProbabilityMeasure Q›, .rfl, .rfl⟩

end Domains

section Separability

variable {M : Type*} [MeasurableSpace M]

/-- Separability of a risk function `L` with respect to a measure `P`: there exist `c > 0` and two
`P`-nonnegligible sets `A, B : Set M` such that `L θ₁ < c < L θ₂` for all `θ₁ ∈ A` and `θ₂ ∈ B`. -/
def IsSeparableRisk (P : Measure M) (L : M → ℝ) : Prop :=
  ∃ c > 0, ∃ A B : Set M, P A ≠ 0 ∧ P B ≠ 0 ∧ ∀ θ₁ ∈ A, ∀ θ₂ ∈ B, L θ₁ < c ∧ c < L θ₂

/-- Defining characterization for `MeasureTheory.IsSeparableRisk`. -/
theorem isSeparableRisk_def (P : Measure M) (L : M → ℝ) :
    IsSeparableRisk P L ↔
      ∃ c > 0, ∃ A B : Set M, P A ≠ 0 ∧ P B ≠ 0 ∧
        ∀ θ₁ ∈ A, ∀ θ₂ ∈ B, L θ₁ < c ∧ c < L θ₂ :=
  Iff.rfl

/-- Equivalence between general separability and separability witnessed by measurable sets when `L`
is `P`-a.e. measurable. -/
theorem isSeparableRisk_iff_exists_measurable {P : Measure M} {L : M → ℝ}
    (hL : AEMeasurable L P) :
    IsSeparableRisk P L ↔
      ∃ c > 0, ∃ A B : Set M, MeasurableSet A ∧ MeasurableSet B ∧ P A ≠ 0 ∧ P B ≠ 0 ∧
        ∀ θ₁ ∈ A, ∀ θ₂ ∈ B, L θ₁ < c ∧ c < L θ₂ := by
  refine ⟨fun ⟨c, hc, A, B, hPA, hPB, hAB⟩ ↦ ?_,
    fun ⟨c, hc, A, B, _, _, hPA, hPB, hAB⟩ ↦ ⟨c, hc, A, B, hPA, hPB, hAB⟩⟩
  let g := hL.mk L
  have hg : Measurable g := hL.measurable_mk
  have hLg : L =ᵐ[P] g := hL.ae_eq_mk
  let A₀ := {θ : M | g θ < c}
  let B₀ := {θ : M | c < g θ}
  have hA₀m : MeasurableSet A₀ := hg measurableSet_Iio
  have hB₀m : MeasurableSet B₀ := hg measurableSet_Ioi
  have hLgNull : P {θ : M | L θ ≠ g θ} = 0 := ae_iff.mp hLg
  have hPA₀ : P A₀ ≠ 0 := by
    intro h0
    apply hPA
    refine measure_mono_null (fun θ hθ ↦ ?_) (measure_union_null h0 hLgNull)
    by_cases heq : L θ = g θ
    · left
      change g θ < c
      rw [← heq]
      by_cases hB : B.Nonempty
      · obtain ⟨θ₂, hθ₂⟩ := hB
        exact (hAB θ hθ θ₂ hθ₂).1
      · exact False.elim (hPB (by simp [Set.not_nonempty_iff_eq_empty.mp hB]))
    · exact Or.inr heq
  have hPB₀ : P B₀ ≠ 0 := by
    intro h0
    apply hPB
    refine measure_mono_null (fun θ hθ ↦ ?_) (measure_union_null h0 hLgNull)
    by_cases heq : L θ = g θ
    · left
      change c < g θ
      rw [← heq]
      by_cases hA : A.Nonempty
      · obtain ⟨θ₁, hθ₁⟩ := hA
        exact (hAB θ₁ hθ₁ θ hθ).2
      · exact False.elim (hPA (by simp [Set.not_nonempty_iff_eq_empty.mp hA]))
    · exact Or.inr heq
  let N := toMeasurable P {θ : M | L θ ≠ g θ}
  have hNm : MeasurableSet N := measurableSet_toMeasurable P _
  have hPN : P N = 0 := by simpa only [N, measure_toMeasurable] using hLgNull
  refine ⟨c, hc, A₀ \ N, B₀ \ N, hA₀m.diff hNm, hB₀m.diff hNm, ?_, ?_, ?_⟩
  · intro h0
    apply hPA₀
    exact measure_mono_null (fun θ hθ ↦ by
      by_cases hmem : θ ∈ N <;> [exact Or.inr hmem; exact Or.inl ⟨hθ, hmem⟩])
      (measure_union_null h0 hPN)
  · intro h0
    apply hPB₀
    exact measure_mono_null (fun θ hθ ↦ by
      by_cases hmem : θ ∈ N <;> [exact Or.inr hmem; exact Or.inl ⟨hθ, hmem⟩])
      (measure_union_null h0 hPN)
  · intro θ₁ ⟨h₁, h₁N⟩ θ₂ ⟨h₂, h₂N⟩
    have h₁eq : L θ₁ = g θ₁ := by
      by_contra hne
      exact h₁N (subset_toMeasurable P _ hne)
    have h₂eq : L θ₂ = g θ₂ := by
      by_contra hne
      exact h₂N (subset_toMeasurable P _ hne)
    exact ⟨h₁eq ▸ h₁, h₂eq ▸ h₂⟩

/-- A nonnegative empirical risk function `L` is nonseparable with respect to a probability
measure `P` if and only if `L` is `P`-almost everywhere equal to a nonnegative constant. -/
theorem not_isSeparableRisk_iff_exists_ae_eq_const {P : Measure M} [IsProbabilityMeasure P]
    {L : M → ℝ} (hL0 : 0 ≤ᵐ[P] L) :
    ¬ IsSeparableRisk P L ↔ ∃ a : ℝ, 0 ≤ a ∧ L =ᵐ[P] fun _ ↦ a := by
  constructor
  · intro hnot
    have hcov : (⋃ n : ℕ, {θ : M | L θ ≤ (n + 1 : ℝ)}) = Set.univ := by
      ext θ
      simp only [Set.mem_iUnion, Set.mem_ofPred_eq, Set.mem_univ, iff_true]
      obtain ⟨n, hn⟩ := exists_nat_gt (L θ)
      exact ⟨n, le_trans hn.le (by exact_mod_cast Nat.le_succ n)⟩
    have hN : ∃ N : ℕ, P {θ : M | L θ ≤ (N + 1 : ℝ)} ≠ 0 := by
      by_contra hall
      push Not at hall
      have h0 : P Set.univ = 0 := hcov ▸ measure_iUnion_null hall
      simp at h0
    obtain ⟨N, hPN⟩ := hN
    let E : Set ℝ := {d : ℝ | 0 ≤ d ∧ P {θ : M | d < L θ} = 0}
    have hNE : E.Nonempty := by
      refine ⟨(N + 2 : ℝ), by positivity, ?_⟩
      by_contra hpos
      exact hnot ⟨(N + 2 : ℝ), by positivity, {θ : M | L θ < (N + 2 : ℝ)},
        {θ : M | (N + 2 : ℝ) < L θ},
        fun h0 ↦ hPN (measure_mono_null
          (fun θ (hθ : L θ ≤ (N + 1 : ℝ)) ↦ show L θ < (N + 2 : ℝ) by linarith) h0),
        hpos, fun θ₁ h₁ θ₂ h₂ ↦ ⟨h₁, h₂⟩⟩
    have hE_bdd : BddBelow E := ⟨0, fun _ h ↦ h.1⟩
    let a : ℝ := sInf E
    have ha0 : 0 ≤ a := le_csInf hNE fun _ h ↦ h.1
    have h_gt : ∀ n : ℕ, P {θ : M | a + (n + 1 : ℝ)⁻¹ < L θ} = 0 := by
      intro n
      have hlt : a < a + (n + 1 : ℝ)⁻¹ := lt_add_of_pos_right a (by positivity)
      obtain ⟨d, hdE, hdlt⟩ := exists_lt_of_csInf_lt hNE hlt
      exact measure_mono_null (fun θ hθ ↦ lt_of_le_of_lt hdlt.le hθ) hdE.2
    have h_above_null : P {θ : M | a < L θ} = 0 := by
      have hsub : {θ : M | a < L θ} ⊆ ⋃ n : ℕ, {θ : M | a + (n + 1 : ℝ)⁻¹ < L θ} := by
        intro θ hθ
        obtain ⟨n, hn⟩ := exists_nat_one_div_lt (sub_pos.mpr hθ)
        rw [one_div] at hn
        simp only [Set.mem_iUnion, Set.mem_ofPred_eq]
        exact ⟨n, by linarith⟩
      exact measure_mono_null hsub (measure_iUnion_null h_gt)
    have h_below_null : P {θ : M | L θ < a} = 0 := by
      rcases ha0.eq_or_lt with ha_zero | ha_pos
      · exact measure_mono_null (fun θ hθ ↦ not_le.mpr (lt_of_lt_of_eq hθ ha_zero.symm))
          (ae_iff.mp hL0)
      · have h_lt_step : ∀ n : ℕ, 0 < a - (n + 1 : ℝ)⁻¹ →
            P {θ : M | L θ < a - (n + 1 : ℝ)⁻¹} = 0 := by
          intro n hcpos
          have hnot_mem : a - (n + 1 : ℝ)⁻¹ ∉ E :=
            fun hm ↦ (csInf_le hE_bdd hm).not_gt (sub_lt_self a (by positivity))
          have hP_pos : P {θ : M | a - (n + 1 : ℝ)⁻¹ < L θ} ≠ 0 :=
            fun h0 ↦ hnot_mem ⟨hcpos.le, h0⟩
          by_contra hA
          exact hnot ⟨a - (n + 1 : ℝ)⁻¹, hcpos, {θ : M | L θ < a - (n + 1 : ℝ)⁻¹},
            {θ : M | a - (n + 1 : ℝ)⁻¹ < L θ}, hA, hP_pos, fun θ₁ h₁ θ₂ h₂ ↦ ⟨h₁, h₂⟩⟩
        obtain ⟨k, hk⟩ := exists_nat_one_div_lt ha_pos
        rw [one_div] at hk
        have hsub : {θ : M | L θ < a} ⊆ ⋃ n : ℕ, {θ : M | L θ < a - (k + n + 1 : ℝ)⁻¹} := by
          intro θ hθ
          obtain ⟨m, hm⟩ := exists_nat_one_div_lt (sub_pos.mpr hθ)
          rw [one_div] at hm
          simp only [Set.mem_iUnion, Set.mem_ofPred_eq]
          refine ⟨m, ?_⟩
          have hle : (k + m + 1 : ℝ)⁻¹ ≤ (m + 1 : ℝ)⁻¹ :=
            inv_anti₀ (by positivity) (by linarith [show (0 : ℝ) ≤ (k : ℝ) by positivity])
          linarith
        refine measure_mono_null hsub (measure_iUnion_null fun n ↦ ?_)
        have hk' : ((k + n : ℝ) + 1)⁻¹ ≤ (k + 1 : ℝ)⁻¹ :=
          inv_anti₀ (by positivity) (by linarith [show (0 : ℝ) ≤ (n : ℝ) by positivity])
        have hcpos : 0 < a - ((k + n : ℕ) + 1 : ℝ)⁻¹ := by
          push_cast
          linarith
        simpa [Nat.cast_add, add_assoc] using h_lt_step (k + n) hcpos
    refine ⟨a, ha0, ae_iff.mpr ?_⟩
    exact measure_mono_null (fun θ (hθ : L θ ≠ a) ↦ lt_or_gt_of_ne hθ)
      (measure_union_null h_below_null h_above_null)
  · rintro ⟨a, -, ha⟩ ⟨c, hc, A, B, hPA, hPB, hAB⟩
    by_cases hAc : a < c
    · have hB_null : P B = 0 := by
        refine measure_mono_null (fun θ hθ ↦ ?_) (ae_iff.mp ha)
        intro heq
        by_cases hA : A.Nonempty
        · obtain ⟨θ₁, hθ₁⟩ := hA
          linarith [(hAB θ₁ hθ₁ θ hθ).2]
        · exact hPA (by simp [Set.not_nonempty_iff_eq_empty.mp hA])
      exact hPB hB_null
    · have hA_null : P A = 0 := by
        refine measure_mono_null (fun θ hθ ↦ ?_) (ae_iff.mp ha)
        intro heq
        by_cases hB : B.Nonempty
        · obtain ⟨θ₂, hθ₂⟩ := hB
          linarith [(hAB θ hθ θ₂ hθ₂).1]
        · exact hPB (by simp [Set.not_nonempty_iff_eq_empty.mp hB])
      exact hPA hA_null

/-- Equivalence between mutually absolutely continuous measures preserves risk separability. -/
theorem IsSeparableRisk.congr_ac_equiv {P Q : Measure M} {L : M → ℝ}
    (hPQ : P ≪ Q) (hQP : Q ≪ P) :
    IsSeparableRisk P L ↔ IsSeparableRisk Q L := by
  constructor <;> rintro ⟨c, hc, A, B, hA, hB, hAB⟩
  · exact ⟨c, hc, A, B, fun h0 ↦ hA (hPQ h0), fun h0 ↦ hB (hPQ h0), hAB⟩
  · exact ⟨c, hc, A, B, fun h0 ↦ hA (hQP h0), fun h0 ↦ hB (hQP h0), hAB⟩

end Separability

section Type1

variable {M : Type*} [MeasurableSpace M]

/-- The cumulant generating function `K_{Q,L}(t) = log ∫ exp (t * L θ) dQ(θ)` of an empirical
risk function `L` with respect to reference measure `Q`. -/
noncomputable def cumulantGenFun (Q : Measure M) (L : M → ℝ) (t : ℝ) : ℝ :=
  Real.log (∫ θ, Real.exp (t * L θ) ∂Q)

/-- Defining formula for `MeasureTheory.cumulantGenFun`. -/
theorem cumulantGenFun_def (Q : Measure M) (L : M → ℝ) (t : ℝ) :
    cumulantGenFun Q L t = Real.log (∫ θ, Real.exp (t * L θ) ∂Q) :=
  rfl

/-- At `-lam⁻¹`, the cumulant generating function agrees with `MeasureTheory.logPartition` at
inverse temperature `lam⁻¹`. -/
theorem cumulantGenFun_neg_inv_eq_logPartition (Q : Measure M) (L : M → ℝ) (lam : ℝ) :
    cumulantGenFun Q L (-lam⁻¹) = logPartition Q lam⁻¹ L := by
  rw [cumulantGenFun_def, logPartition_def, gibbsPartition_def]
  congr 2 with θ
  rw [neg_mul]

/-- If `L` is `Q`-a.e. nonnegative and measurable with respect to a probability measure `Q`, then
`exp (-(lam⁻¹ * L θ))` is `Q`-integrable for every `lam > 0`. -/
theorem integrable_exp_neg_div_of_nonneg {Q : Measure M} [IsProbabilityMeasure Q] {L : M → ℝ}
    (hLm : AEMeasurable L Q) (hL0 : 0 ≤ᵐ[Q] L) {lam : ℝ} (hlam : 0 < lam) :
    Integrable (fun θ ↦ Real.exp (-(lam⁻¹ * L θ))) Q := by
  refine (integrable_const (1 : ℝ)).mono' ((hLm.const_mul lam⁻¹).neg.exp).aestronglyMeasurable ?_
  filter_upwards [hL0] with θ hθ
  rw [Real.norm_eq_abs, abs_of_pos (Real.exp_pos _), Real.exp_le_one_iff]
  exact neg_nonpos.mpr (mul_nonneg (inv_nonneg.mpr hlam.le) hθ)

/-- If `L` is `Q`-a.e. nonnegative and measurable with respect to a probability measure `Q`, then
`exp (-(lam⁻¹ * L θ)) * L θ` is `Q`-integrable for every `lam > 0`. -/
theorem integrable_mul_exp_neg_div_of_nonneg {Q : Measure M} [IsProbabilityMeasure Q] {L : M → ℝ}
    (hLm : AEMeasurable L Q) (hL0 : 0 ≤ᵐ[Q] L) {lam : ℝ} (hlam : 0 < lam) :
    Integrable (fun θ ↦ Real.exp (-(lam⁻¹ * L θ)) * L θ) Q := by
  have hm : AEStronglyMeasurable (fun θ ↦ Real.exp (-(lam⁻¹ * L θ)) * L θ) Q :=
    (((hLm.const_mul lam⁻¹).neg.exp).mul hLm).aestronglyMeasurable
  refine (integrable_const lam).mono' hm ?_
  filter_upwards [hL0] with θ hθ
  have hnonneg : 0 ≤ Real.exp (-(lam⁻¹ * L θ)) * L θ :=
    mul_nonneg (Real.exp_pos _).le hθ
  rw [Real.norm_eq_abs, abs_of_nonneg hnonneg]
  have hy : 0 ≤ lam⁻¹ * L θ := mul_nonneg (inv_nonneg.mpr hlam.le) hθ
  have hexp : lam⁻¹ * L θ ≤ Real.exp (lam⁻¹ * L θ) := by
    linarith [Real.add_one_le_exp (lam⁻¹ * L θ)]
  have hmul : lam⁻¹ * L θ * Real.exp (-(lam⁻¹ * L θ)) ≤ 1 := by
    rw [Real.exp_neg, ← div_eq_mul_inv, div_le_one (Real.exp_pos _)]
    exact hexp
  calc
    Real.exp (-(lam⁻¹ * L θ)) * L θ = lam * (lam⁻¹ * L θ * Real.exp (-(lam⁻¹ * L θ))) := by
      field_simp [hlam.ne']
    _ ≤ lam * 1 := mul_le_mul_of_nonneg_left hmul hlam.le
    _ = lam := mul_one lam

/-- The Type-I ERM-RER Boltzmann-Gibbs posterior measure `P^{(Q)}_{z, lam}` defined as
`gibbsMeasure Q lam⁻¹ L`. -/
noncomputable def type1GibbsOf (Q : Measure M) (L : M → ℝ) (lam : ℝ) : Measure M :=
  gibbsMeasure Q lam⁻¹ L

/-- Defining formula for `MeasureTheory.type1GibbsOf`. -/
theorem type1GibbsOf_def (Q : Measure M) (L : M → ℝ) (lam : ℝ) :
    type1GibbsOf Q L lam = gibbsMeasure Q lam⁻¹ L :=
  rfl

/-- For a probability measure `Q`, `Q`-a.e. nonnegative measurable risk `L`, and `lam > 0`,
`type1GibbsOf Q L lam` is a probability measure. -/
theorem isProbabilityMeasure_type1GibbsOf {Q : Measure M} [IsProbabilityMeasure Q] {L : M → ℝ}
    (hLm : AEMeasurable L Q) (hL0 : 0 ≤ᵐ[Q] L) {lam : ℝ} (hlam : 0 < lam) :
    IsProbabilityMeasure (type1GibbsOf Q L lam) :=
  isProbabilityMeasure_gibbsMeasure (integrable_exp_neg_div_of_nonneg hLm hL0 hlam)

/-- For a probability measure `Q`, `Q`-a.e. nonnegative measurable risk `L`, and `lam > 0`, `L` is
automatically integrable against `type1GibbsOf Q L lam`. -/
theorem integrable_type1GibbsOf {Q : Measure M} [IsProbabilityMeasure Q] {L : M → ℝ}
    (hLm : AEMeasurable L Q) (hL0 : 0 ≤ᵐ[Q] L) {lam : ℝ} (hlam : 0 < lam) :
    Integrable L (type1GibbsOf Q L lam) := by
  have hZ := integrable_exp_neg_div_of_nonneg hLm hL0 hlam
  rw [type1GibbsOf_def, integrable_gibbsMeasure_iff hZ]
  simpa [smul_eq_mul] using integrable_mul_exp_neg_div_of_nonneg hLm hL0 hlam

/-- `type1GibbsOf Q L lam` is always absolutely continuous with respect to `Q`. -/
theorem type1GibbsOf_absolutelyContinuous (Q : Measure M) (L : M → ℝ) (lam : ℝ) :
    type1GibbsOf Q L lam ≪ Q :=
  gibbsMeasure_absolutelyContinuous Q lam⁻¹ L

/-- When `L` is `Q`-a.e. nonnegative measurable and `lam > 0`, `Q` is absolutely continuous with
respect to `type1GibbsOf Q L lam`. -/
theorem absolutelyContinuous_type1GibbsOf {Q : Measure M} [IsProbabilityMeasure Q] {L : M → ℝ}
    (hLm : AEMeasurable L Q) (hL0 : 0 ≤ᵐ[Q] L) {lam : ℝ} (hlam : 0 < lam) :
    Q ≪ type1GibbsOf Q L lam :=
  absolutelyContinuous_gibbsMeasure (integrable_exp_neg_div_of_nonneg hLm hL0 hlam)

/-- `type1GibbsOf Q L lam` lies in `circleSet Q`. -/
theorem type1GibbsOf_mem_circleSet {Q : Measure M} [IsProbabilityMeasure Q] {L : M → ℝ}
    (hLm : AEMeasurable L Q) (hL0 : 0 ≤ᵐ[Q] L) {lam : ℝ} (hlam : 0 < lam) :
    type1GibbsOf Q L lam ∈ circleSet Q :=
  mem_circleSet_iff.mpr
    ⟨isProbabilityMeasure_type1GibbsOf hLm hL0 hlam,
      absolutelyContinuous_type1GibbsOf hLm hL0 hlam,
      type1GibbsOf_absolutelyContinuous Q L lam⟩

/-- `type1GibbsOf Q L lam` lies in `triangleUpSet Q`. -/
theorem type1GibbsOf_mem_triangleUpSet {Q : Measure M} [IsProbabilityMeasure Q] {L : M → ℝ}
    (hLm : AEMeasurable L Q) (hL0 : 0 ≤ᵐ[Q] L) {lam : ℝ} (hlam : 0 < lam) :
    type1GibbsOf Q L lam ∈ triangleUpSet Q :=
  circleSet_subset_triangleUpSet Q (type1GibbsOf_mem_circleSet hLm hL0 hlam)

/-- Radon-Nikodym derivative formula for `type1GibbsOf Q L lam` with respect to `Q`. -/
theorem rnDeriv_type1GibbsOf {Q : Measure M} [IsProbabilityMeasure Q] {L : M → ℝ}
    (hLm : AEMeasurable L Q) (hL0 : 0 ≤ᵐ[Q] L) {lam : ℝ} (hlam : 0 < lam) :
    (type1GibbsOf Q L lam).rnDeriv Q =ᵐ[Q]
      fun θ ↦ ENNReal.ofReal (Real.exp (-cumulantGenFun Q L (-lam⁻¹) - lam⁻¹ * L θ)) := by
  have hZ := integrable_exp_neg_div_of_nonneg hLm hL0 hlam
  filter_upwards [rnDeriv_gibbsMeasure_eq_exp_sub_logPartition hZ] with θ hθ
  rw [type1GibbsOf_def, hθ, cumulantGenFun_neg_inv_eq_logPartition]
  congr 2
  ring

/-- Log-Radon-Nikodym derivative formula for `type1GibbsOf Q L lam` with respect to `Q`. -/
theorem log_rnDeriv_type1GibbsOf {Q : Measure M} [IsProbabilityMeasure Q] {L : M → ℝ}
    (hLm : AEMeasurable L Q) (hL0 : 0 ≤ᵐ[Q] L) {lam : ℝ} (hlam : 0 < lam) :
    (fun θ ↦ Real.log (((type1GibbsOf Q L lam).rnDeriv Q θ).toReal)) =ᵐ[Q]
      fun θ ↦ -cumulantGenFun Q L (-lam⁻¹) - lam⁻¹ * L θ := by
  have hZ := integrable_exp_neg_div_of_nonneg hLm hL0 hlam
  filter_upwards [log_rnDeriv_gibbsMeasure_self hZ] with θ hθ
  rw [type1GibbsOf_def, hθ, cumulantGenFun_neg_inv_eq_logPartition]
  ring

/-- On any topological measurable space, `type1GibbsOf Q L lam` has the same topological support as
`Q`. -/
theorem support_type1GibbsOf_eq [TopologicalSpace M] {Q : Measure M} [IsProbabilityMeasure Q]
    {L : M → ℝ} (hLm : AEMeasurable L Q) (hL0 : 0 ≤ᵐ[Q] L) {lam : ℝ} (hlam : 0 < lam) :
    (type1GibbsOf Q L lam).support = Q.support :=
  Set.Subset.antisymm (type1GibbsOf_absolutelyContinuous Q L lam).support_mono
    (absolutelyContinuous_type1GibbsOf hLm hL0 hlam).support_mono

/-- Extended Type-I ERM-RER objective `∫⁻ L dP + ofReal lam * D_KL(P ‖ Q)` in `ℝ≥0∞`. -/
noncomputable def lintegralType1Obj (Q : Measure M) (L : M → ℝ) (lam : ℝ) (P : Measure M) :
    ℝ≥0∞ :=
  lintegralEmpiricalRisk L P + ENNReal.ofReal lam * InformationTheory.klDiv P Q

/-- Defining formula for `MeasureTheory.lintegralType1Obj`. -/
theorem lintegralType1Obj_def (Q : Measure M) (L : M → ℝ) (lam : ℝ) (P : Measure M) :
    lintegralType1Obj Q L lam P =
      lintegralEmpiricalRisk L P + ENNReal.ofReal lam * InformationTheory.klDiv P Q :=
  rfl

/-- Real-valued Type-I ERM-RER objective `R_z(P) + lam * (D_KL(P ‖ Q)).toReal`. -/
noncomputable def type1Obj (Q : Measure M) (L : M → ℝ) (lam : ℝ) (P : Measure M) : ℝ :=
  expectedEmpiricalRisk L P + lam * (InformationTheory.klDiv P Q).toReal

/-- Defining formula for `MeasureTheory.type1Obj`. -/
theorem type1Obj_def (Q : Measure M) (L : M → ℝ) (lam : ℝ) (P : Measure M) :
    type1Obj Q L lam P =
      expectedEmpiricalRisk L P + lam * (InformationTheory.klDiv P Q).toReal :=
  rfl

/-- Predicate characterizing minimizers of the Type-I ERM-RER optimization problem over
`triangleUpSet Q`. -/
def IsType1Minimizer (Q : Measure M) (L : M → ℝ) (lam : ℝ) (P : Measure M) : Prop :=
  P ∈ triangleUpSet Q ∧
    ∀ σ ∈ triangleUpSet Q, lintegralType1Obj Q L lam P ≤ lintegralType1Obj Q L lam σ

/-- Defining equivalence for `MeasureTheory.IsType1Minimizer`. -/
theorem isType1Minimizer_def (Q : Measure M) (L : M → ℝ) (lam : ℝ) (P : Measure M) :
    IsType1Minimizer Q L lam P ↔
      P ∈ triangleUpSet Q ∧
        ∀ σ ∈ triangleUpSet Q, lintegralType1Obj Q L lam P ≤ lintegralType1Obj Q L lam σ :=
  Iff.rfl

/-- Simp characterization of `MeasureTheory.IsType1Minimizer`. -/
@[simp, grind =]
theorem isType1Minimizer_iff {Q : Measure M} {L : M → ℝ} {lam : ℝ} {P : Measure M} :
    IsType1Minimizer Q L lam P ↔
      P ∈ triangleUpSet Q ∧
        ∀ σ ∈ triangleUpSet Q, lintegralType1Obj Q L lam P ≤ lintegralType1Obj Q L lam σ :=
  Iff.rfl

/-- Extended KL gap identity for the Type-I ERM-RER objective: for any probability measure `P`,
`lintegralType1Obj Q L lam P` decomposes unconditionally into `-lam * K_{Q,L}(-lam⁻¹)` plus
`lam * D_KL(P ‖ type1GibbsOf Q L lam)`. -/
theorem lintegralType1Obj_eq_add_klDiv_type1GibbsOf {Q P : Measure M} [IsProbabilityMeasure Q]
    [IsProbabilityMeasure P] {L : M → ℝ} (hLm : AEMeasurable L Q) (hL0 : 0 ≤ᵐ[Q] L) {lam : ℝ}
    (hlam : 0 < lam) :
    lintegralType1Obj Q L lam P =
      ENNReal.ofReal (-lam * cumulantGenFun Q L (-lam⁻¹)) +
        ENNReal.ofReal lam * InformationTheory.klDiv P (type1GibbsOf Q L lam) := by
  have hf_meas : AEMeasurable (fun θ ↦ lam⁻¹ * L θ) Q := hLm.const_mul lam⁻¹
  have hf_nonneg : 0 ≤ᵐ[Q] fun θ ↦ lam⁻¹ * L θ :=
    hL0.mono fun _ hθ ↦ mul_nonneg (inv_nonneg.mpr hlam.le) hθ
  have htilted := TauCeti.klDiv_tilted_neg_add_ofReal_neg_log (μ := P) hf_meas hf_nonneg
  have hexp : Integrable (fun θ ↦ Real.exp (-(lam⁻¹ * L θ))) Q :=
    integrable_exp_neg_div_of_nonneg hLm hL0 hlam
  have hZpos : 0 < ∫ θ, Real.exp (-(lam⁻¹ * L θ)) ∂Q := integral_exp_pos hexp
  have hZle1 : ∫ θ, Real.exp (-(lam⁻¹ * L θ)) ∂Q ≤ 1 := by
    have hle : ∀ᵐ θ ∂Q, Real.exp (-(lam⁻¹ * L θ)) ≤ 1 := by
      filter_upwards [hf_nonneg] with θ hθ
      exact Real.exp_le_one_iff.mpr (neg_nonpos.mpr hθ)
    exact (integral_mono_ae hexp (integrable_const 1) hle).trans_eq (by simp)
  have hlog_nonneg : 0 ≤ -Real.log (∫ θ, Real.exp (-(lam⁻¹ * L θ)) ∂Q) :=
    neg_nonneg.mpr (Real.log_nonpos hZpos.le hZle1)
  have hmul_eq := congrArg (ENNReal.ofReal lam * ·) htilted
  rw [mul_add, mul_add] at hmul_eq
  have hKeq : ENNReal.ofReal lam * ENNReal.ofReal (-Real.log (∫ θ, Real.exp (-(lam⁻¹ * L θ)) ∂Q)) =
      ENNReal.ofReal (-lam * cumulantGenFun Q L (-lam⁻¹)) := by
    rw [← ENNReal.ofReal_mul hlam.le, cumulantGenFun_def]
    congr 1
    simp_rw [neg_mul]
    ring
  have hLeq : ENNReal.ofReal lam * ∫⁻ θ, ENNReal.ofReal (lam⁻¹ * L θ) ∂P =
      lintegralEmpiricalRisk L P := by
    rw [← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top, lintegralEmpiricalRisk_def]
    congr 1 with θ
    rw [← ENNReal.ofReal_mul hlam.le, mul_inv_cancel_left₀ hlam.ne']
  have hGeq : Q.tilted (fun θ ↦ -(lam⁻¹ * L θ)) = type1GibbsOf Q L lam := by
    rw [type1GibbsOf_def, gibbsMeasure_def]
  rw [hKeq, hLeq, hGeq, add_comm] at hmul_eq
  rw [lintegralType1Obj_def, ← hmul_eq]

/-- Value of `lintegralType1Obj` at `type1GibbsOf Q L lam`. -/
@[simp]
theorem lintegralType1Obj_type1GibbsOf {Q : Measure M} [IsProbabilityMeasure Q] {L : M → ℝ}
    (hLm : AEMeasurable L Q) (hL0 : 0 ≤ᵐ[Q] L) {lam : ℝ} (hlam : 0 < lam) :
    lintegralType1Obj Q L lam (type1GibbsOf Q L lam) =
      ENNReal.ofReal (-lam * cumulantGenFun Q L (-lam⁻¹)) := by
  have := isProbabilityMeasure_type1GibbsOf hLm hL0 hlam
  rw [lintegralType1Obj_eq_add_klDiv_type1GibbsOf hLm hL0 hlam, InformationTheory.klDiv_self,
    mul_zero, add_zero]

/-- `IsLeast` formulation of the Type-I ERM-RER variational principle over `triangleUpSet Q`. -/
theorem isLeast_lintegralType1Obj {Q : Measure M} [IsProbabilityMeasure Q] {L : M → ℝ}
    (hLm : AEMeasurable L Q) (hL0 : 0 ≤ᵐ[Q] L) {lam : ℝ} (hlam : 0 < lam) :
    IsLeast ((lintegralType1Obj Q L lam) '' triangleUpSet Q)
      (ENNReal.ofReal (-lam * cumulantGenFun Q L (-lam⁻¹))) := by
  refine ⟨⟨type1GibbsOf Q L lam, type1GibbsOf_mem_triangleUpSet hLm hL0 hlam,
    lintegralType1Obj_type1GibbsOf hLm hL0 hlam⟩, ?_⟩
  rintro _ ⟨σ, hσ, rfl⟩
  have : IsProbabilityMeasure σ := hσ.1
  rw [lintegralType1Obj_eq_add_klDiv_type1GibbsOf hLm hL0 hlam]
  exact le_self_add

/-- Uniqueness of the Type-I ERM-RER minimizer over `triangleUpSet Q`: a measure minimizes the
Type-I ERM-RER objective over `triangleUpSet Q` if and only if it equals `type1GibbsOf Q L lam`. -/
theorem isType1Minimizer_iff_eq_type1GibbsOf {Q P : Measure M} [IsProbabilityMeasure Q]
    {L : M → ℝ} (hLm : AEMeasurable L Q) (hL0 : 0 ≤ᵐ[Q] L) {lam : ℝ} (hlam : 0 < lam) :
    IsType1Minimizer Q L lam P ↔ P = type1GibbsOf Q L lam := by
  refine ⟨fun h ↦ ?_, fun h ↦ ?_⟩
  · have hPprob : IsProbabilityMeasure P := h.1.1
    have hGprob : IsProbabilityMeasure (type1GibbsOf Q L lam) :=
      isProbabilityMeasure_type1GibbsOf hLm hL0 hlam
    have hle := h.2 (type1GibbsOf Q L lam) (type1GibbsOf_mem_triangleUpSet hLm hL0 hlam)
    rw [lintegralType1Obj_eq_add_klDiv_type1GibbsOf hLm hL0 hlam,
      lintegralType1Obj_type1GibbsOf hLm hL0 hlam] at hle
    have hmul0 : ENNReal.ofReal lam * InformationTheory.klDiv P (type1GibbsOf Q L lam) ≤ 0 := by
      have hle' :
          ENNReal.ofReal (-lam * cumulantGenFun Q L (-lam⁻¹)) +
            ENNReal.ofReal lam * InformationTheory.klDiv P (type1GibbsOf Q L lam) ≤
          ENNReal.ofReal (-lam * cumulantGenFun Q L (-lam⁻¹)) + 0 := by
        simpa only [add_zero] using hle
      exact (ENNReal.add_le_add_iff_left ENNReal.ofReal_ne_top).mp hle'
    have heq0 : ENNReal.ofReal lam * InformationTheory.klDiv P (type1GibbsOf Q L lam) = 0 :=
      le_antisymm hmul0 zero_le
    have hkl0 : InformationTheory.klDiv P (type1GibbsOf Q L lam) = 0 :=
      (mul_eq_zero.mp heq0).resolve_left (ENNReal.ofReal_pos.mpr hlam).ne'
    exact InformationTheory.klDiv_eq_zero_iff.mp hkl0
  · subst h
    refine ⟨type1GibbsOf_mem_triangleUpSet hLm hL0 hlam, fun σ hσ ↦ ?_⟩
    rw [lintegralType1Obj_type1GibbsOf hLm hL0 hlam]
    exact (isLeast_lintegralType1Obj hLm hL0 hlam).2 ⟨σ, hσ, rfl⟩

/-- `D_KL(type1GibbsOf Q L lam ‖ Q)` is finite whenever `L` is `Q`-a.e. nonnegative measurable and
`lam > 0`. -/
theorem klDiv_type1GibbsOf_ne_top {Q : Measure M} [IsProbabilityMeasure Q] {L : M → ℝ}
    (hLm : AEMeasurable L Q) (hL0 : 0 ≤ᵐ[Q] L) {lam : ℝ} (hlam : 0 < lam) :
    InformationTheory.klDiv (type1GibbsOf Q L lam) Q ≠ ⊤ := by
  have hZ := integrable_exp_neg_div_of_nonneg hLm hL0 hlam
  have hHg := integrable_type1GibbsOf hLm hL0 hlam
  have hGprob : IsProbabilityMeasure (type1GibbsOf Q L lam) :=
    isProbabilityMeasure_type1GibbsOf hLm hL0 hlam
  rw [type1GibbsOf_def] at hHg hGprob ⊢
  exact (klDiv_gibbsMeasure_ne_top_iff hZ hHg).mp (by simp)

/-- Closed-form identity
`D_KL(type1GibbsOf Q L lam ‖ Q) = -(lam⁻¹ * R_z(type1GibbsOf) + K(-lam⁻¹))`. -/
theorem klDiv_type1GibbsOf_eq {Q : Measure M} [IsProbabilityMeasure Q] {L : M → ℝ}
    (hLm : AEMeasurable L Q) (hL0 : 0 ≤ᵐ[Q] L) {lam : ℝ} (hlam : 0 < lam) :
    (InformationTheory.klDiv (type1GibbsOf Q L lam) Q).toReal =
      -(lam⁻¹ * expectedEmpiricalRisk L (type1GibbsOf Q L lam) +
        cumulantGenFun Q L (-lam⁻¹)) := by
  have hZ := integrable_exp_neg_div_of_nonneg hLm hL0 hlam
  have hHg := integrable_type1GibbsOf hLm hL0 hlam
  have hkl : InformationTheory.klDiv (type1GibbsOf Q L lam) Q ≠ ⊤ :=
    klDiv_type1GibbsOf_ne_top hLm hL0 hlam
  have : IsProbabilityMeasure (type1GibbsOf Q L lam) :=
    isProbabilityMeasure_type1GibbsOf hLm hL0 hlam
  have hgap := integral_add_inv_mul_toReal_klDiv_sub_helmholtzFreeEnergy
    (inv_pos.mpr hlam) hZ hHg hkl
  rw [← type1GibbsOf_def, inv_inv, InformationTheory.klDiv_self, ENNReal.toReal_zero, mul_zero,
    sub_eq_zero, helmholtzFreeEnergy_def, ← cumulantGenFun_neg_inv_eq_logPartition,
    ← expectedEmpiricalRisk_def, div_inv_eq_mul] at hgap
  apply mul_left_cancel₀ hlam.ne'
  have hinv : lam * (lam⁻¹ * expectedEmpiricalRisk L (type1GibbsOf Q L lam)) =
      expectedEmpiricalRisk L (type1GibbsOf Q L lam) := by
    rw [← mul_assoc, mul_inv_cancel₀ hlam.ne', one_mul]
  linarith

/-- Real-valued Type-I variational bridge: for `P ∈ triangleUpSet Q` with `Integrable L P` and
finite KL divergence to `Q`, `type1Obj Q L lam P` agrees with
`(lintegralType1Obj Q L lam P).toReal`. -/
theorem type1Obj_eq_toReal_lintegralType1Obj {Q P : Measure M}
    (hP : P ∈ triangleUpSet Q) {L : M → ℝ} (hL0 : 0 ≤ᵐ[Q] L) (hLP : Integrable L P) {lam : ℝ}
    (hlam : 0 < lam) (hkl : InformationTheory.klDiv P Q ≠ ⊤) :
    type1Obj Q L lam P = (lintegralType1Obj Q L lam P).toReal := by
  have hL0P : 0 ≤ᵐ[P] L := hP.2.ae_le hL0
  have hLint_ne_top : lintegralEmpiricalRisk L P ≠ ⊤ := by
    rw [← ofReal_expectedEmpiricalRisk_eq_lintegral hLP hL0P]
    exact ENNReal.ofReal_ne_top
  rw [type1Obj_def, lintegralType1Obj_def,
    ENNReal.toReal_add hLint_ne_top (ENNReal.mul_ne_top ENNReal.ofReal_ne_top hkl),
    expectedEmpiricalRisk_eq_toReal_lintegral hLP hL0P,
    ENNReal.toReal_mul, ENNReal.toReal_ofReal hlam.le]

/-- Equivalence between `IsType1Minimizer Q L lam P` and `IsGibbsMinimizer Q lam⁻¹ L P` when `L` is
`Q`-a.e. nonnegative measurable and `lam > 0`. -/
theorem isType1Minimizer_iff_isGibbsMinimizer {Q P : Measure M} [IsProbabilityMeasure Q]
    {L : M → ℝ} (hLm : AEMeasurable L Q) (hL0 : 0 ≤ᵐ[Q] L) {lam : ℝ} (hlam : 0 < lam) :
    IsType1Minimizer Q L lam P ↔ IsGibbsMinimizer Q lam⁻¹ L P := by
  rw [isType1Minimizer_iff_eq_type1GibbsOf hLm hL0 hlam, type1GibbsOf_def,
    isGibbsMinimizer_iff_eq_gibbsMeasure (inv_pos.mpr hlam)
      (integrable_exp_neg_div_of_nonneg hLm hL0 hlam) (by
        rw [← type1GibbsOf_def]
        exact integrable_type1GibbsOf hLm hL0 hlam)]

/-- Sensitivity of the Type-I expected empirical risk:
`S_{Q, lam}(z, P) = R_z(P) - R_z(P^{(Q)}_{z, lam})`. -/
noncomputable def sensitivityType1 (Q : Measure M) (L : M → ℝ) (lam : ℝ) (P : Measure M) : ℝ :=
  expectedEmpiricalRisk L P - expectedEmpiricalRisk L (type1GibbsOf Q L lam)

/-- Defining formula for `MeasureTheory.sensitivityType1`. -/
theorem sensitivityType1_def (Q : Measure M) (L : M → ℝ) (lam : ℝ) (P : Measure M) :
    sensitivityType1 Q L lam P =
      expectedEmpiricalRisk L P - expectedEmpiricalRisk L (type1GibbsOf Q L lam) :=
  rfl

/-- Exact Kullback-Leibler expression for `sensitivityType1`: for any `P ∈ triangleUpSet Q` with
`Integrable L P` and `klDiv P Q ≠ ⊤`,
`S_{Q, lam}(z, P) = lam * (D_KL(P ‖ P^{(Q)}) + D_KL(P^{(Q)} ‖ Q) - D_KL(P ‖ Q))`. -/
theorem sensitivityType1_eq_klDiv {Q P : Measure M} [IsProbabilityMeasure Q]
    (hP : P ∈ triangleUpSet Q) {L : M → ℝ} (hLm : AEMeasurable L Q) (hL0 : 0 ≤ᵐ[Q] L)
    (hLP : Integrable L P) {lam : ℝ} (hlam : 0 < lam) (hkl : InformationTheory.klDiv P Q ≠ ⊤) :
    sensitivityType1 Q L lam P =
      lam * ((InformationTheory.klDiv P (type1GibbsOf Q L lam)).toReal +
        (InformationTheory.klDiv (type1GibbsOf Q L lam) Q).toReal -
        (InformationTheory.klDiv P Q).toReal) := by
  have : IsProbabilityMeasure P := hP.1
  have hZ := integrable_exp_neg_div_of_nonneg hLm hL0 hlam
  have hgap := integral_add_inv_mul_toReal_klDiv_sub_helmholtzFreeEnergy
    (inv_pos.mpr hlam) hZ hLP hkl
  rw [inv_inv, ← type1GibbsOf_def, ← expectedEmpiricalRisk_def, helmholtzFreeEnergy_def,
    ← cumulantGenFun_neg_inv_eq_logPartition, div_inv_eq_mul] at hgap
  have hGkl := klDiv_type1GibbsOf_eq hLm hL0 hlam
  have hinv : lam * (lam⁻¹ * expectedEmpiricalRisk L (type1GibbsOf Q L lam)) =
      expectedEmpiricalRisk L (type1GibbsOf Q L lam) := by
    rw [← mul_assoc, mul_inv_cancel₀ hlam.ne', one_mul]
  have hK : -cumulantGenFun Q L (-lam⁻¹) * lam =
      expectedEmpiricalRisk L (type1GibbsOf Q L lam) +
        lam * (InformationTheory.klDiv (type1GibbsOf Q L lam) Q).toReal := by
    linarith [congrArg (lam * ·) hGkl]
  rw [sensitivityType1_def]
  linarith

end Type1

end Papers.arxiv_2410_02833
