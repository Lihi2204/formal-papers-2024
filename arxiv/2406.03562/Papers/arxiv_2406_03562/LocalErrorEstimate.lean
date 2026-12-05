module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Max Hirsch, Federico Pichi, Jan S.
   Hesthaven, "Neural Empirical Interpolation Method for Nonlinear Model Reduction",
   arXiv:2406.03562, https://arxiv.org/abs/2406.03562, DOI: https://doi.org/10.1137/24m1681434.
   Original paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2406_03562.Orthogonalization
public import Mathlib.Analysis.InnerProductSpace.Projection.Basic
public import Mathlib.MeasureTheory.Constructions.Pi
public import Mathlib.MeasureTheory.Function.LpSeminorm.Basic
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace

import Mathlib.MeasureTheory.Function.LpSeminorm.CompareExp
import Mathlib.MeasureTheory.Function.LpSeminorm.LpNorm
import Mathlib.MeasureTheory.Function.LpSeminorm.TriangleInequality
import Mathlib.MeasureTheory.Function.LpSpace.Basic
import Mathlib.Topology.Algebra.Module.FiniteDimension

/-!
# Local Error Estimate and Projection Decay for NEIM

Under standard Lean axioms, this module formalizes the `L^2` local error analysis of the Neural
Empirical Interpolation Method (NEIM) in the constant-mode regime, decomposing generalization
error into projection, training, interpolation, and interaction terms, with compact-domain
specialization and projection-error decay properties.

## Main declarations
- `exactModeMatrix`, `exactModeAction`, `approxModeMatrix`, `matMulEuclid_exactModeMatrix`,
  `matMulEuclid_approxModeMatrix`: exact and neural mode matrices and actions.
- `IsExactModeCoeff`, `isExactModeCoeff_iff_starProjection`, `exists_isExactModeCoeff`,
  `isExactModeCoeff_inner_of_orthonormal`, `existsUnique_isExactModeCoeff_of_orthonormal`,
  `continuous_inner_modeCoeff`, `continuousOn_inner_modeCoeff`, `measurable_inner_modeCoeff`.
- `l2Norm`, `linfNorm`, `neimGenError`, `l2Norm_sq_eq_integral`, `l2Norm_const`.
- `neimGenError_le_three_terms`, `neimGenError_le_holder_sum`, `neim_local_error_estimate`,
  `neim_local_error_estimate_compact`, `projection_error_antitone`, `orthonormal_modes_le_rank`,
  `exactModeAction_neimExactModes_eq_self`, `projection_error_neimExactModes_eq_zero`.

## Source correspondence
From `NEIM.tex` (`arXiv:2406.03562`):
- Section 3.4.1 (`NEIM.tex:389-416`): `exactModeMatrix`, `exactModeAction`, `approxModeMatrix`,
  `IsExactModeCoeff`, `exists_isExactModeCoeff`, `existsUnique_isExactModeCoeff_of_orthonormal`,
  `l2Norm`, `linfNorm`, `neimGenError`.
- Section 3.4.1 (`NEIM.tex:418-426`) and Section 2 (`NEIM.tex:110`):
  `neimGenError_le_three_terms`, `neimGenError_le_holder_sum`, `neim_local_error_estimate`,
  `neim_local_error_estimate_compact`.
- Section 3.4.1 (`NEIM.tex:428`) and Remark 1 (`NEIM.tex:239-241`): `projection_error_antitone`,
  `orthonormal_modes_le_rank`, `exactModeAction_neimExactModes_eq_self`,
  `projection_error_neimExactModes_eq_zero`.

## Formalization Notes
None.
-/

public section
namespace Papers.arxiv_2406_03562

open scoped InnerProductSpace ENNReal
open Matrix MeasureTheory

/-! ### Exact and Approximate Mode Matrices and Least-Squares Coefficients -/

/-- Matrix `M^{(k)} ∈ ℝ^{r × k}` whose `i`-th column is the exact constant mode `z i ∈ ℝ^r`. -/
def exactModeMatrix {r k : ℕ} (z : Fin k → EuclideanSpace ℝ (Fin r)) :
    Matrix (Fin r) (Fin k) ℝ := Matrix.of fun a i ↦ z i a
lemma exactModeMatrix_def {r k : ℕ} (z : Fin k → EuclideanSpace ℝ (Fin r)) :
    exactModeMatrix z = Matrix.of fun a i ↦ z i a := by rfl
@[simp, grind =] lemma exactModeMatrix_apply {r k : ℕ} (z : Fin k → EuclideanSpace ℝ (Fin r))
    (a : Fin r) (i : Fin k) : exactModeMatrix z a i = z i a := by rfl
/-- Euclidean action of `exactModeMatrix z` on `θ ∈ ℝ^k` expands as `∑ i, θ_i z_i`. -/
theorem matMulEuclid_exactModeMatrix {r k : ℕ} (z : Fin k → EuclideanSpace ℝ (Fin r))
    (θ : EuclideanSpace ℝ (Fin k)) :
    matMulEuclid (exactModeMatrix z) θ = ∑ i : Fin k, θ i • z i := by
  ext a; simp [matMulEuclid_apply, Matrix.mulVec, dotProduct, mul_comm]

/-- Linear combination `M^{(k)} θ ∈ ℝ^r` of exact modes `z` weighted by `θ : Fin k → ℝ`. -/
noncomputable def exactModeAction {r k : ℕ} (z : Fin k → EuclideanSpace ℝ (Fin r))
    (θ : Fin k → ℝ) : EuclideanSpace ℝ (Fin r) := WithLp.toLp 2 (exactModeMatrix z *ᵥ θ)
lemma exactModeAction_def {r k : ℕ} (z : Fin k → EuclideanSpace ℝ (Fin r)) (θ : Fin k → ℝ) :
    exactModeAction z θ = WithLp.toLp 2 (exactModeMatrix z *ᵥ θ) := by rfl
@[simp, grind =] lemma exactModeAction_apply {r k : ℕ} (z : Fin k → EuclideanSpace ℝ (Fin r))
    (θ : Fin k → ℝ) (a : Fin r) : exactModeAction z θ a = (exactModeMatrix z *ᵥ θ) a := by rfl
/-- Compatibility between `exactModeAction` and `matMulEuclid` on `EuclideanSpace ℝ (Fin k)`. -/
theorem exactModeAction_eq_matMulEuclid {r k : ℕ} (z : Fin k → EuclideanSpace ℝ (Fin r))
    (θ : Fin k → ℝ) :
    exactModeAction z θ = matMulEuclid (exactModeMatrix z) (WithLp.toLp 2 θ) := by
  rw [matMulEuclid_def, exactModeAction_def]
/-- Expansion of `exactModeAction z θ` as the mode sum `∑ i : Fin k, θ i • z i`. -/
theorem exactModeAction_eq_sum {r k : ℕ} (z : Fin k → EuclideanSpace ℝ (Fin r))
    (θ : Fin k → ℝ) : exactModeAction z θ = ∑ i : Fin k, θ i • z i := by
  rw [exactModeAction_eq_matMulEuclid, matMulEuclid_exactModeMatrix]
@[simp] lemma exactModeAction_zero {r k : ℕ} (z : Fin k → EuclideanSpace ℝ (Fin r)) :
    exactModeAction z 0 = 0 := by simp [exactModeAction_eq_sum]
lemma exactModeAction_mem_span {r k : ℕ} (z : Fin k → EuclideanSpace ℝ (Fin r))
    (θ : Fin k → ℝ) : exactModeAction z θ ∈ Submodule.span ℝ (Set.range z) := by
  rw [exactModeAction_eq_sum]
  exact sum_mem fun i _ ↦ Submodule.smul_mem _ _ (Submodule.subset_span ⟨i, rfl⟩)
private lemma mem_span_iff_exists_exactModeAction {r k : ℕ}
    (z : Fin k → EuclideanSpace ℝ (Fin r)) (w : EuclideanSpace ℝ (Fin r)) :
    w ∈ Submodule.span ℝ (Set.range z) ↔ ∃ θ : Fin k → ℝ, exactModeAction z θ = w := by
  rw [Submodule.mem_span_range_iff_exists_fun ℝ]
  exact exists_congr fun _ ↦ by rw [exactModeAction_eq_sum]

/-- Parameter-dependent neural mode matrix `M̂^{(k)}(μ)` with columns `M_net i (vTilde μ)`. -/
def approxModeMatrix {r k : ℕ} {P : Type*}
    (M_net : Fin k → EuclideanSpace ℝ (Fin r) → EuclideanSpace ℝ (Fin r))
    (vTilde : P → EuclideanSpace ℝ (Fin r)) (μ : P) : Matrix (Fin r) (Fin k) ℝ :=
  Matrix.of fun a i ↦ M_net i (vTilde μ) a
lemma approxModeMatrix_def {r k : ℕ} {P : Type*}
    (M_net : Fin k → EuclideanSpace ℝ (Fin r) → EuclideanSpace ℝ (Fin r))
    (vTilde : P → EuclideanSpace ℝ (Fin r)) (μ : P) :
    approxModeMatrix M_net vTilde μ = Matrix.of fun a i ↦ M_net i (vTilde μ) a := by rfl
@[simp, grind =] lemma approxModeMatrix_apply {r k : ℕ} {P : Type*}
    (M_net : Fin k → EuclideanSpace ℝ (Fin r) → EuclideanSpace ℝ (Fin r))
    (vTilde : P → EuclideanSpace ℝ (Fin r)) (μ : P) (a : Fin r) (i : Fin k) :
    approxModeMatrix M_net vTilde μ a i = M_net i (vTilde μ) a := by rfl
/-- Matrix-vector identity `M̂^{(k)}(μ) θ̂^{(k)}(μ) = N̂(ṽ(μ); μ)` for the NEIM expansion. -/
theorem matMulEuclid_approxModeMatrix {r k : ℕ} {P : Type*}
    (M_net : Fin k → EuclideanSpace ℝ (Fin r) → EuclideanSpace ℝ (Fin r))
    (vTilde : P → EuclideanSpace ℝ (Fin r)) (θ_hat : P → Fin k → ℝ) (μ : P) :
    matMulEuclid (approxModeMatrix M_net vTilde μ) (WithLp.toLp 2 (θ_hat μ)) =
      neimApprox θ_hat M_net (vTilde μ) μ := by
  ext a; simp [matMulEuclid_apply, neimApprox_apply, Matrix.mulVec, dotProduct, mul_comm]

/-- Pointwise Euclidean least-squares optimality predicate for exact mode coefficients. -/
def IsExactModeCoeff {r k : ℕ} {P : Type*} (z : Fin k → EuclideanSpace ℝ (Fin r))
    (N_red : P → EuclideanSpace ℝ (Fin r)) (θ_exact : P → Fin k → ℝ) : Prop :=
  ∀ μ : P, ∀ θ : Fin k → ℝ,
    ‖N_red μ - exactModeAction z (θ_exact μ)‖ ≤ ‖N_red μ - exactModeAction z θ‖
@[simp, grind =] lemma isExactModeCoeff_iff {r k : ℕ} {P : Type*}
    (z : Fin k → EuclideanSpace ℝ (Fin r)) (N_red : P → EuclideanSpace ℝ (Fin r))
    (θ_exact : P → Fin k → ℝ) : IsExactModeCoeff z N_red θ_exact ↔ ∀ μ : P, ∀ θ : Fin k → ℝ,
      ‖N_red μ - exactModeAction z (θ_exact μ)‖ ≤ ‖N_red μ - exactModeAction z θ‖ := by rfl

private lemma norm_sub_sq_eq_starProjection {r : ℕ}
    (K : Submodule ℝ (EuclideanSpace ℝ (Fin r))) (w u : EuclideanSpace ℝ (Fin r)) (hu : u ∈ K) :
    ‖w - u‖ ^ 2 = ‖w - K.starProjection w‖ ^ 2 + ‖K.starProjection w - u‖ ^ 2 := by
  have h0 : ⟪w - K.starProjection w, K.starProjection w - u⟫_ℝ = 0 :=
    (Submodule.mem_orthogonal' K _).mp (Submodule.sub_starProjection_mem_orthogonal w) _
      (Submodule.sub_mem K (Submodule.starProjection_apply_mem K w) hu)
  have hsplit : w - u = (w - K.starProjection w) + (K.starProjection w - u) := by abel
  rw [hsplit, norm_add_sq_real, h0]; ring

/-- Characterization of `IsExactModeCoeff` via orthogonal projection onto `span(z)`. -/
theorem isExactModeCoeff_iff_starProjection {r k : ℕ} {P : Type*}
    (z : Fin k → EuclideanSpace ℝ (Fin r)) (N_red : P → EuclideanSpace ℝ (Fin r))
    (θ_exact : P → Fin k → ℝ) : IsExactModeCoeff z N_red θ_exact ↔ ∀ μ : P,
      exactModeAction z (θ_exact μ) =
        (Submodule.span ℝ (Set.range z)).starProjection (N_red μ) := by
  set K := Submodule.span ℝ (Set.range z); refine ⟨fun hθ μ ↦ ?_, fun hproj μ θ ↦ ?_⟩
  · obtain ⟨c, hc⟩ := (mem_span_iff_exists_exactModeAction z _).mp
      (Submodule.starProjection_apply_mem K (N_red μ))
    have hsq := pow_le_pow_left₀ (norm_nonneg _) (hc ▸ hθ μ c) 2
    have hpyth := norm_sub_sq_eq_starProjection K (N_red μ)
      (exactModeAction z (θ_exact μ)) (exactModeAction_mem_span z (θ_exact μ))
    exact (sub_eq_zero.mp (norm_eq_zero.mp
      (sq_eq_zero_iff.mp (le_antisymm (by linarith) (sq_nonneg _))))).symm
  · rw [hproj μ]
    have hpyth := norm_sub_sq_eq_starProjection K (N_red μ) _ (exactModeAction_mem_span z θ)
    nlinarith [sq_nonneg ‖K.starProjection (N_red μ) - exactModeAction z θ‖,
      norm_nonneg (N_red μ - K.starProjection (N_red μ)),
      norm_nonneg (N_red μ - exactModeAction z θ)]

/-- Unconditional existence of exact least-squares mode coefficients `θ_exact`. -/
theorem exists_isExactModeCoeff {r k : ℕ} {P : Type*}
    (z : Fin k → EuclideanSpace ℝ (Fin r)) (N_red : P → EuclideanSpace ℝ (Fin r)) :
    ∃ θ_exact : P → Fin k → ℝ, IsExactModeCoeff z N_red θ_exact := by
  have hex (μ : P) := (mem_span_iff_exists_exactModeAction z _).mp
    (Submodule.starProjection_apply_mem (Submodule.span ℝ (Set.range z)) (N_red μ))
  exact ⟨fun μ ↦ Classical.choose (hex μ),
    (isExactModeCoeff_iff_starProjection z N_red _).mpr fun μ ↦ Classical.choose_spec (hex μ)⟩

private lemma starProjection_span_orthonormal {r k : ℕ} {z : Fin k → EuclideanSpace ℝ (Fin r)}
    (hz : Orthonormal ℝ z) (w : EuclideanSpace ℝ (Fin r)) :
    (Submodule.span ℝ (Set.range z)).starProjection w = ∑ i : Fin k, ⟪z i, w⟫_ℝ • z i := by
  set K := Submodule.span ℝ (Set.range z); set s := ∑ i : Fin k, ⟪z i, w⟫_ℝ • z i
  have hs_mem : s ∈ K :=
    sum_mem fun i _ ↦ Submodule.smul_mem _ _ (Submodule.subset_span ⟨i, rfl⟩)
  have horth : w - s ∈ Kᗮ := (Submodule.mem_orthogonal' K _).mpr fun u hu ↦ by
    refine Submodule.span_induction ?_ (by simp)
      (fun x y _ _ hx hy ↦ by rw [inner_add_right, hx, hy, add_zero])
      (fun c x _ hx ↦ by rw [inner_smul_right, hx, mul_zero]) hu
    rintro _ ⟨j, rfl⟩; rw [inner_sub_left, sum_inner]
    have h1 : ∑ i : Fin k, ⟪⟪z i, w⟫_ℝ • z i, z j⟫_ℝ = ∑ i : Fin k, ⟪z i, w⟫_ℝ * ⟪z i, z j⟫_ℝ :=
      Finset.sum_congr rfl fun i _ ↦ by simp [inner_smul_left]
    rw [h1, Finset.sum_eq_single j (fun i _ hij ↦ by rw [hz.2 hij, mul_zero])
      (fun h ↦ absurd (Finset.mem_univ j) h), real_inner_self_eq_norm_sq, hz.1 j, one_pow,
      mul_one, real_inner_comm, sub_self]
  have heq : K.starProjection w - s = (w - s) - (w - K.starProjection w) := by abel
  have hdiff_orth : K.starProjection w - s ∈ Kᗮ :=
    heq ▸ Submodule.sub_mem Kᗮ horth (Submodule.sub_starProjection_mem_orthogonal w)
  exact sub_eq_zero.mp (inner_self_eq_zero.mp ((Submodule.mem_orthogonal' K _).mp hdiff_orth _
    (Submodule.sub_mem K (Submodule.starProjection_apply_mem K w) hs_mem)))

/-- For orthonormal `z`, `fun μ i ↦ ⟪z i, N_red μ⟫_ℝ` satisfies `IsExactModeCoeff z N_red`. -/
theorem isExactModeCoeff_inner_of_orthonormal {r k : ℕ} {P : Type*}
    {z : Fin k → EuclideanSpace ℝ (Fin r)} (hz : Orthonormal ℝ z)
    (N_red : P → EuclideanSpace ℝ (Fin r)) :
    IsExactModeCoeff z N_red (fun μ i ↦ ⟪z i, N_red μ⟫_ℝ) :=
  (isExactModeCoeff_iff_starProjection z N_red _).mpr fun μ ↦ by
    rw [exactModeAction_eq_sum, starProjection_span_orthonormal hz]
/-- For orthonormal `z`, `fun μ i ↦ ⟪z i, N_red μ⟫_ℝ` is the unique exact coefficient map. -/
theorem existsUnique_isExactModeCoeff_of_orthonormal {r k : ℕ} {P : Type*}
    {z : Fin k → EuclideanSpace ℝ (Fin r)} (hz : Orthonormal ℝ z)
    (N_red : P → EuclideanSpace ℝ (Fin r)) :
    ∃! θ_exact : P → Fin k → ℝ, IsExactModeCoeff z N_red θ_exact := by
  refine ⟨fun μ i ↦ ⟪z i, N_red μ⟫_ℝ, isExactModeCoeff_inner_of_orthonormal hz N_red, ?_⟩
  intro θ hθ; have hproj := (isExactModeCoeff_iff_starProjection z N_red θ).mp hθ; funext μ i
  have heq : ∑ j : Fin k, θ μ j • z j = ∑ j : Fin k, ⟪z j, N_red μ⟫_ℝ • z j := by
    rw [← exactModeAction_eq_sum, hproj μ, starProjection_span_orthonormal hz]
  exact sub_eq_zero.mp (Fintype.linearIndependent_iff.mp hz.linearIndependent
    (fun j ↦ θ μ j - ⟪z j, N_red μ⟫_ℝ) (by simp [sub_smul, Finset.sum_sub_distrib, heq]) i)
/-- Continuity of the orthonormal exact mode coefficients whenever `N_red` is continuous. -/
theorem continuous_inner_modeCoeff {r k : ℕ} {P : Type*} [TopologicalSpace P]
    (z : Fin k → EuclideanSpace ℝ (Fin r)) {N_red : P → EuclideanSpace ℝ (Fin r)}
    (hN : Continuous N_red) : Continuous (fun μ : P ↦ fun i : Fin k ↦ ⟪z i, N_red μ⟫_ℝ) :=
  continuous_pi fun i ↦ (continuous_const (y := z i)).inner hN
/-- Continuity on `s` of each orthonormal mode coefficient when `N_red` is continuous on `s`. -/
theorem continuousOn_inner_modeCoeff {r k : ℕ} {P : Type*} [TopologicalSpace P]
    (z : Fin k → EuclideanSpace ℝ (Fin r)) {s : Set P} {N_red : P → EuclideanSpace ℝ (Fin r)}
    (hN : ContinuousOn N_red s) (i : Fin k) : ContinuousOn (fun μ : P ↦ ⟪z i, N_red μ⟫_ℝ) s :=
  (continuousOn_const (c := z i)).inner hN
/-- Measurability of the orthonormal exact mode coefficients whenever `N_red` is measurable. -/
theorem measurable_inner_modeCoeff {r k : ℕ} {P : Type*} [MeasurableSpace P]
    (z : Fin k → EuclideanSpace ℝ (Fin r)) {N_red : P → EuclideanSpace ℝ (Fin r)}
    (hN : Measurable N_red) : Measurable (fun μ : P ↦ fun i : Fin k ↦ ⟪z i, N_red μ⟫_ℝ) :=
  Measurable.of_eval fun i ↦
    ((continuous_const (y := z i)).inner continuous_id).measurable.comp hN

/-! ### Parameter-Space `L^2` and `L^∞` Norms and NEIM Generalization Error -/

/-- Real-valued Bochner `L^2(ν)` norm `(eLpNorm F 2 ν).toReal` of `F : P → ℝ^r`. -/
noncomputable def l2Norm {r : ℕ} {P : Type*} [MeasurableSpace P]
    (ν : Measure P) (F : P → EuclideanSpace ℝ (Fin r)) : ℝ := (eLpNorm F 2 ν).toReal
lemma l2Norm_def {r : ℕ} {P : Type*} [MeasurableSpace P] (ν : Measure P)
    (F : P → EuclideanSpace ℝ (Fin r)) : l2Norm ν F = (eLpNorm F 2 ν).toReal := by rfl
lemma l2Norm_nonneg {r : ℕ} {P : Type*} [MeasurableSpace P] (ν : Measure P)
    (F : P → EuclideanSpace ℝ (Fin r)) : 0 ≤ l2Norm ν F := ENNReal.toReal_nonneg
@[simp] lemma l2Norm_zero {r : ℕ} {P : Type*} [MeasurableSpace P] (ν : Measure P) :
    l2Norm ν (0 : P → EuclideanSpace ℝ (Fin r)) = 0 := by simp [l2Norm_def]
lemma l2Norm_sub_comm {r : ℕ} {P : Type*} [MeasurableSpace P]
    (ν : Measure P) (F G : P → EuclideanSpace ℝ (Fin r)) :
    l2Norm ν (fun μ ↦ F μ - G μ) = l2Norm ν (fun μ ↦ G μ - F μ) := by
  rw [l2Norm_def, l2Norm_def, ← eLpNorm_neg]; congr 2; ext μ; simp
/-- Squared Bochner `L^2(ν)` norm identity `l2Norm ν F ^ 2 = ∫ μ, ‖F μ‖ ^ 2 ∂ν`. -/
theorem l2Norm_sq_eq_integral {r : ℕ} {P : Type*} [MeasurableSpace P] (ν : Measure P)
    {F : P → EuclideanSpace ℝ (Fin r)} (hF : MemLp F 2 ν) :
    l2Norm ν F ^ 2 = ∫ μ, ‖F μ‖ ^ 2 ∂ν := by
  have hlp : l2Norm ν F = lpNorm F 2 ν := rfl
  rw [hlp, lpNorm_eq_integral_norm_rpow_toReal (by norm_num) (by simp) hF.aestronglyMeasurable,
    ENNReal.toReal_ofNat]
  have hnn : 0 ≤ ∫ x, ‖F x‖ ^ (2 : ℝ) ∂ν :=
    integral_nonneg fun _ ↦ Real.rpow_nonneg (norm_nonneg _) _
  rw [← Real.rpow_natCast _ 2, ← Real.rpow_mul hnn]; norm_num
/-- `L^2(ν)` norm of a constant vector on a finite measure space equals `‖c‖₂ * √(ν(univ))`. -/
theorem l2Norm_const {r : ℕ} {P : Type*} [MeasurableSpace P] (ν : Measure P) [IsFiniteMeasure ν]
    (c : EuclideanSpace ℝ (Fin r)) :
    l2Norm ν (fun _ : P ↦ c) = ‖c‖ * Real.sqrt (ν.real Set.univ) := by
  refine (sq_eq_sq₀ (l2Norm_nonneg ν _) (mul_nonneg (norm_nonneg c) (Real.sqrt_nonneg _))).mp ?_
  rw [l2Norm_sq_eq_integral ν (memLp_const c), integral_const, smul_eq_mul, mul_pow,
    Real.sq_sqrt measureReal_nonneg, mul_comm]

/-- Real-valued essential supremum `L^∞(ν)` norm `(eLpNorm g ⊤ ν).toReal` of `g : P → ℝ`. -/
noncomputable def linfNorm {P : Type*} [MeasurableSpace P] (ν : Measure P) (g : P → ℝ) : ℝ :=
  (eLpNorm g ⊤ ν).toReal
lemma linfNorm_def {P : Type*} [MeasurableSpace P] (ν : Measure P) (g : P → ℝ) :
    linfNorm ν g = (eLpNorm g ⊤ ν).toReal := by rfl
lemma linfNorm_nonneg {P : Type*} [MeasurableSpace P] (ν : Measure P) (g : P → ℝ) :
    0 ≤ linfNorm ν g := ENNReal.toReal_nonneg

/-- Parameter-space `L^2(ν)` generalization error `‖N_red - M̂^{(k)} θ̂^{(k)}‖_{L^2(ν)}`. -/
noncomputable def neimGenError {r k : ℕ} {P : Type*} [MeasurableSpace P] (ν : Measure P)
    (N_red : P → EuclideanSpace ℝ (Fin r))
    (M_net : Fin k → EuclideanSpace ℝ (Fin r) → EuclideanSpace ℝ (Fin r))
    (vTilde : P → EuclideanSpace ℝ (Fin r)) (θ_hat : P → Fin k → ℝ) : ℝ :=
  l2Norm ν (fun μ ↦ N_red μ - neimApprox θ_hat M_net (vTilde μ) μ)
lemma neimGenError_def {r k : ℕ} {P : Type*} [MeasurableSpace P] (ν : Measure P)
    (N_red : P → EuclideanSpace ℝ (Fin r))
    (M_net : Fin k → EuclideanSpace ℝ (Fin r) → EuclideanSpace ℝ (Fin r))
    (vTilde : P → EuclideanSpace ℝ (Fin r)) (θ_hat : P → Fin k → ℝ) :
    neimGenError ν N_red M_net vTilde θ_hat =
      l2Norm ν (fun μ ↦ N_red μ - neimApprox θ_hat M_net (vTilde μ) μ) := by rfl
lemma neimGenError_nonneg {r k : ℕ} {P : Type*} [MeasurableSpace P] (ν : Measure P)
    (N_red : P → EuclideanSpace ℝ (Fin r))
    (M_net : Fin k → EuclideanSpace ℝ (Fin r) → EuclideanSpace ℝ (Fin r))
    (vTilde : P → EuclideanSpace ℝ (Fin r)) (θ_hat : P → Fin k → ℝ) :
    0 ≤ neimGenError ν N_red M_net vTilde θ_hat := l2Norm_nonneg ν _

/-! ### Local Error Estimate: Three-Term, Hölder, Four-Term, and Compact-Domain Bounds -/

private lemma memLp_smul_top_l2 {r : ℕ} {P : Type*} [MeasurableSpace P] {ν : Measure P}
    {φ : P → ℝ} {F : P → EuclideanSpace ℝ (Fin r)} (hφ : MemLp φ ⊤ ν) (hF : MemLp F 2 ν) :
    MemLp (fun μ ↦ φ μ • F μ) 2 ν :=
  (eLpNorm_smul_le_eLpNorm_top_mul_eLpNorm_of_pos (φ := φ) (f := F) 2 (by norm_num)).trans_lt
    (ENNReal.mul_lt_top hφ.eLpNorm_lt_top hF.eLpNorm_lt_top)

private lemma l2Norm_add_le {r : ℕ} {P : Type*} [MeasurableSpace P] {ν : Measure P}
    {F G : P → EuclideanSpace ℝ (Fin r)} (hF : MemLp F 2 ν) (hG : MemLp G 2 ν) :
    l2Norm ν (F + G) ≤ l2Norm ν F + l2Norm ν G := by
  rw [l2Norm_def, l2Norm_def, l2Norm_def,
    ← ENNReal.toReal_add hF.eLpNorm_lt_top.ne hG.eLpNorm_lt_top.ne]
  exact ENNReal.toReal_mono (ENNReal.add_lt_top.mpr ⟨hF.eLpNorm_lt_top, hG.eLpNorm_lt_top⟩).ne
    (eLpNorm_add_le (by norm_num))

private lemma l2Norm_sum_smul_le {r k : ℕ} {P : Type*} [MeasurableSpace P] {ν : Measure P}
    {c : P → Fin k → ℝ} {G : Fin k → P → EuclideanSpace ℝ (Fin r)}
    (hc : ∀ i, MemLp (fun μ ↦ c μ i) ⊤ ν) (hG : ∀ i, MemLp (G i) 2 ν) :
    l2Norm ν (fun μ ↦ ∑ i : Fin k, c μ i • G i μ) ≤
      ∑ i : Fin k, l2Norm ν (G i) * linfNorm ν (fun μ ↦ c μ i) := by
  have hm (i : Fin k) := memLp_smul_top_l2 (hc i) (hG i)
  have heq : (fun μ ↦ ∑ i : Fin k, c μ i • G i μ) = ∑ i : Fin k, fun μ ↦ c μ i • G i μ := by
    ext μ; simp
  have h1 : l2Norm ν (fun μ ↦ ∑ i : Fin k, c μ i • G i μ) ≤
      ∑ i : Fin k, l2Norm ν (fun μ ↦ c μ i • G i μ) := by
    simp_rw [l2Norm_def, heq, ← ENNReal.toReal_sum fun i _ ↦ (hm i).eLpNorm_lt_top.ne]
    exact ENNReal.toReal_mono (ENNReal.sum_lt_top.mpr fun i _ ↦ (hm i).eLpNorm_lt_top).ne
      (eLpNorm_sum_le (p := 2) (by norm_num))
  refine h1.trans (Finset.sum_le_sum fun i _ ↦ ?_)
  change l2Norm ν ((fun μ ↦ c μ i) • G i) ≤ l2Norm ν (G i) * linfNorm ν (fun μ ↦ c μ i)
  rw [l2Norm_def, l2Norm_def, linfNorm_def, mul_comm, ← ENNReal.toReal_mul]
  exact ENNReal.toReal_mono (ENNReal.mul_lt_top (hc i).eLpNorm_lt_top (hG i).eLpNorm_lt_top).ne
    (eLpNorm_smul_le_eLpNorm_top_mul_eLpNorm_of_pos 2 (by norm_num))

private lemma memLp_neimApprox {r k : ℕ} {P : Type*} [MeasurableSpace P] {ν : Measure P}
    {M_net : Fin k → EuclideanSpace ℝ (Fin r) → EuclideanSpace ℝ (Fin r)}
    {vTilde : P → EuclideanSpace ℝ (Fin r)} {θ : P → Fin k → ℝ}
    (hM : ∀ i : Fin k, MemLp (fun μ ↦ M_net i (vTilde μ)) 2 ν)
    (hθ : ∀ i : Fin k, MemLp (fun μ ↦ θ μ i) ⊤ ν) :
    MemLp (fun μ ↦ neimApprox θ M_net (vTilde μ) μ) 2 ν := by
  have heq : (fun μ ↦ neimApprox θ M_net (vTilde μ) μ) =
      ∑ i : Fin k, fun μ ↦ θ μ i • M_net i (vTilde μ) := by ext μ; simp [neimApprox_def]
  rw [heq]; exact (eLpNorm_sum_le (p := 2) (by norm_num)).trans_lt
    (ENNReal.sum_lt_top.mpr fun i _ ↦ (memLp_smul_top_l2 (hθ i) (hM i)).eLpNorm_lt_top)

/-- Three-term `L^2(ν)` triangle decomposition of the NEIM generalization error. -/
theorem neimGenError_le_three_terms {r k : ℕ} {P : Type*} [MeasurableSpace P] (ν : Measure P)
    [IsFiniteMeasure ν] (z : Fin k → EuclideanSpace ℝ (Fin r))
    {N_red : P → EuclideanSpace ℝ (Fin r)}
    {M_net : Fin k → EuclideanSpace ℝ (Fin r) → EuclideanSpace ℝ (Fin r)}
    {vTilde : P → EuclideanSpace ℝ (Fin r)} {θ_exact θ_hat : P → Fin k → ℝ}
    (hN : MemLp N_red 2 ν) (hM : ∀ i, MemLp (fun μ ↦ M_net i (vTilde μ)) 2 ν)
    (hθ : ∀ i, MemLp (fun μ ↦ θ_exact μ i) ⊤ ν) (hθhat : ∀ i, MemLp (fun μ ↦ θ_hat μ i) ⊤ ν) :
    neimGenError ν N_red M_net vTilde θ_hat ≤
      l2Norm ν (fun μ ↦ N_red μ - exactModeAction z (θ_exact μ)) +
      l2Norm ν (fun μ ↦ exactModeAction z (θ_exact μ) - neimApprox θ_exact M_net (vTilde μ) μ) +
      l2Norm ν (fun μ ↦ neimApprox θ_exact M_net (vTilde μ) μ -
        neimApprox θ_hat M_net (vTilde μ) μ) := by
  set f₁ : P → EuclideanSpace ℝ (Fin r) := fun μ ↦ N_red μ - exactModeAction z (θ_exact μ)
  set f₂ : P → EuclideanSpace ℝ (Fin r) :=
    fun μ ↦ exactModeAction z (θ_exact μ) - neimApprox θ_exact M_net (vTilde μ) μ
  set f₃ : P → EuclideanSpace ℝ (Fin r) :=
    fun μ ↦ neimApprox θ_exact M_net (vTilde μ) μ - neimApprox θ_hat M_net (vTilde μ) μ
  have hex : MemLp (fun μ ↦ exactModeAction z (θ_exact μ)) 2 ν := by
    simpa [exactModeAction_eq_sum, neimApprox_def] using
      memLp_neimApprox (M_net := fun i _ ↦ z i) (vTilde := 0) (fun i ↦ memLp_const (z i)) hθ
  have h1 : MemLp f₁ 2 ν := hN.sub hex
  have h2 : MemLp f₂ 2 ν := hex.sub (memLp_neimApprox hM hθ)
  have h3 : MemLp f₃ 2 ν := (memLp_neimApprox hM hθ).sub (memLp_neimApprox hM hθhat)
  have hsplit : (fun μ ↦ N_red μ - neimApprox θ_hat M_net (vTilde μ) μ) = (f₁ + f₂) + f₃ :=
    funext fun μ ↦ by simp [f₁, f₂, f₃]
  rw [neimGenError_def, hsplit]; linarith [l2Norm_add_le (h1.add h2) h3, l2Norm_add_le h1 h2]

/-- Intermediate `L^2`–`L^∞` Hölder bound on the NEIM generalization error. -/
theorem neimGenError_le_holder_sum {r k : ℕ} {P : Type*} [MeasurableSpace P] (ν : Measure P)
    [IsFiniteMeasure ν] (z : Fin k → EuclideanSpace ℝ (Fin r))
    {N_red : P → EuclideanSpace ℝ (Fin r)}
    {M_net : Fin k → EuclideanSpace ℝ (Fin r) → EuclideanSpace ℝ (Fin r)}
    {vTilde : P → EuclideanSpace ℝ (Fin r)} {θ_exact θ_hat : P → Fin k → ℝ}
    (hN : MemLp N_red 2 ν) (hM : ∀ i, MemLp (fun μ ↦ M_net i (vTilde μ)) 2 ν)
    (hθ : ∀ i, MemLp (fun μ ↦ θ_exact μ i) ⊤ ν) (hθhat : ∀ i, MemLp (fun μ ↦ θ_hat μ i) ⊤ ν) :
    neimGenError ν N_red M_net vTilde θ_hat ≤
      l2Norm ν (fun μ ↦ N_red μ - exactModeAction z (θ_exact μ)) +
      ∑ i : Fin k,
        l2Norm ν (fun μ ↦ z i - M_net i (vTilde μ)) * linfNorm ν (fun μ ↦ θ_exact μ i) +
      ∑ i : Fin k, l2Norm ν (fun μ ↦ M_net i (vTilde μ)) *
        linfNorm ν (fun μ ↦ θ_exact μ i - θ_hat μ i) := by
  refine (neimGenError_le_three_terms ν z hN hM hθ hθhat).trans ?_
  have hf2 : (fun μ ↦ exactModeAction z (θ_exact μ) - neimApprox θ_exact M_net (vTilde μ) μ) =
      fun μ ↦ ∑ i : Fin k, θ_exact μ i • (z i - M_net i (vTilde μ)) := by
    funext μ; rw [exactModeAction_eq_sum, neimApprox_def, ← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl fun i _ ↦ (smul_sub (θ_exact μ i) (z i) _).symm
  have hf3 : (fun μ ↦ neimApprox θ_exact M_net (vTilde μ) μ -
      neimApprox θ_hat M_net (vTilde μ) μ) =
      fun μ ↦ ∑ i : Fin k, (θ_exact μ i - θ_hat μ i) • M_net i (vTilde μ) := by
    funext μ; rw [neimApprox_def, neimApprox_def, ← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl fun i _ ↦ (sub_smul (θ_exact μ i) (θ_hat μ i) _).symm
  have h2 := hf2 ▸ l2Norm_sum_smul_le (G := fun i μ ↦ z i - M_net i (vTilde μ))
    hθ (fun i ↦ (memLp_const (z i)).sub (hM i))
  have h3 := hf3 ▸ l2Norm_sum_smul_le (c := fun μ i ↦ θ_exact μ i - θ_hat μ i)
    (fun i ↦ (hθ i).sub (hθhat i)) hM
  linarith

/-- Four-term `L^2(ν)` local error estimate for NEIM under unit-norm modes (`‖z_i‖₂ = 1`). -/
theorem neim_local_error_estimate {r k : ℕ} {P : Type*} [MeasurableSpace P] (ν : Measure P)
    [IsFiniteMeasure ν] {z : Fin k → EuclideanSpace ℝ (Fin r)} (hz : ∀ i : Fin k, ‖z i‖ = 1)
    {N_red : P → EuclideanSpace ℝ (Fin r)}
    {M_net : Fin k → EuclideanSpace ℝ (Fin r) → EuclideanSpace ℝ (Fin r)}
    {vTilde : P → EuclideanSpace ℝ (Fin r)} {θ_exact θ_hat : P → Fin k → ℝ}
    (hN : MemLp N_red 2 ν) (hM : ∀ i, MemLp (fun μ ↦ M_net i (vTilde μ)) 2 ν)
    (hθ : ∀ i, MemLp (fun μ ↦ θ_exact μ i) ⊤ ν) (hθhat : ∀ i, MemLp (fun μ ↦ θ_hat μ i) ⊤ ν) :
    neimGenError ν N_red M_net vTilde θ_hat ≤
      l2Norm ν (fun μ ↦ N_red μ - exactModeAction z (θ_exact μ)) +
      ∑ i : Fin k,
        l2Norm ν (fun μ ↦ z i - M_net i (vTilde μ)) * linfNorm ν (fun μ ↦ θ_exact μ i) +
      Real.sqrt (ν.real Set.univ) * ∑ i : Fin k, linfNorm ν (fun μ ↦ θ_exact μ i - θ_hat μ i) +
      ∑ i : Fin k, l2Norm ν (fun μ ↦ M_net i (vTilde μ) - z i) *
        linfNorm ν (fun μ ↦ θ_exact μ i - θ_hat μ i) := by
  refine (neimGenError_le_holder_sum ν z hN hM hθ hθhat).trans ?_
  rw [add_assoc (_ + _)]; refine add_le_add_right ?_ _
  rw [Finset.mul_sum, ← Finset.sum_add_distrib]; refine Finset.sum_le_sum fun i _ ↦ ?_
  rw [← add_mul]; refine mul_le_mul_of_nonneg_right ?_ (linfNorm_nonneg ν _)
  have hsplit : (fun μ ↦ M_net i (vTilde μ)) =
      (fun _ ↦ z i) + fun μ ↦ M_net i (vTilde μ) - z i := funext fun _ ↦ by simp
  have hle := l2Norm_add_le (memLp_const (z i)) ((hM i).sub (memLp_const (z i)))
  rw [hsplit]; rwa [l2Norm_const, hz i, one_mul] at hle

private lemma memLp_restrict_of_continuousOn {p : ℕ} {E : Type*}
    [NormedAddCommGroup E] [SecondCountableTopology E]
    {P_set : Set (EuclideanSpace ℝ (Fin p))} (hP_compact : IsCompact P_set)
    (hP_meas : MeasurableSet P_set) {f : EuclideanSpace ℝ (Fin p) → E}
    (hf : ContinuousOn f P_set) (q : ℝ≥0∞) : MemLp f q (volume.restrict P_set) := by
  have : IsFiniteMeasure (volume.restrict P_set) :=
    ⟨by rw [Measure.restrict_apply_univ]; exact hP_compact.measure_lt_top⟩
  obtain ⟨C, hC⟩ := hP_compact.exists_bound_of_continuousOn hf
  refine MemLp.of_bound (hf.aestronglyMeasurable hP_meas) C ?_
  filter_upwards [ae_restrict_mem hP_meas] with x hx using hC x hx

/-- Specialization of the four-term NEIM local error estimate to a compact measurable domain
`P_set ⊆ ℝ^p` under `volume.restrict P_set`, orthonormal exact modes, and continuous maps. -/
theorem neim_local_error_estimate_compact {p r k : ℕ} {P_set : Set (EuclideanSpace ℝ (Fin p))}
    (hP_compact : IsCompact P_set) (hP_meas : MeasurableSet P_set)
    {z : Fin k → EuclideanSpace ℝ (Fin r)} (hz : Orthonormal ℝ z)
    {N_red : EuclideanSpace ℝ (Fin p) → EuclideanSpace ℝ (Fin r)}
    (hN_cont : ContinuousOn N_red P_set)
    {M_net : Fin k → EuclideanSpace ℝ (Fin r) → EuclideanSpace ℝ (Fin r)}
    (hM_cont : ∀ i : Fin k, Continuous (M_net i))
    {vTilde : EuclideanSpace ℝ (Fin p) → EuclideanSpace ℝ (Fin r)}
    (hv_cont : ContinuousOn vTilde P_set) {θ_hat : EuclideanSpace ℝ (Fin p) → Fin k → ℝ}
    (hθhat_cont : ∀ i : Fin k, ContinuousOn (fun μ ↦ θ_hat μ i) P_set) :
    let ν := volume.restrict P_set
    let θ_exact : EuclideanSpace ℝ (Fin p) → Fin k → ℝ := fun μ i ↦ ⟪z i, N_red μ⟫_ℝ
    neimGenError ν N_red M_net vTilde θ_hat ≤
      l2Norm ν (fun μ ↦ N_red μ - exactModeAction z (θ_exact μ)) +
      ∑ i : Fin k,
        l2Norm ν (fun μ ↦ z i - M_net i (vTilde μ)) * linfNorm ν (fun μ ↦ θ_exact μ i) +
      Real.sqrt (volume.real P_set) *
        ∑ i : Fin k, linfNorm ν (fun μ ↦ θ_exact μ i - θ_hat μ i) +
      ∑ i : Fin k, l2Norm ν (fun μ ↦ M_net i (vTilde μ) - z i) *
        linfNorm ν (fun μ ↦ θ_exact μ i - θ_hat μ i) := by
  dsimp only; have : IsFiniteMeasure (volume.restrict P_set) :=
    ⟨by rw [Measure.restrict_apply_univ]; exact hP_compact.measure_lt_top⟩
  have hN := memLp_restrict_of_continuousOn hP_compact hP_meas hN_cont 2
  have hM (i : Fin k) := memLp_restrict_of_continuousOn hP_compact hP_meas
    ((hM_cont i).comp_continuousOn hv_cont) 2
  have hθ (i : Fin k) := memLp_restrict_of_continuousOn hP_compact hP_meas
    (continuousOn_inner_modeCoeff z hN_cont i) ⊤
  have hθhat (i : Fin k) := memLp_restrict_of_continuousOn hP_compact hP_meas (hθhat_cont i) ⊤
  simpa [Measure.real] using
    neim_local_error_estimate (volume.restrict P_set) hz.1 hN hM hθ hθhat

/-! ### Projection Error Monotonicity and Full-Rank Vanishing -/

/-- Monotonicity of the `L^2(ν)` exact-mode projection error as the mode prefix grows. -/
theorem projection_error_antitone {r k j₁ j₂ : ℕ} {P : Type*} [MeasurableSpace P]
    (ν : Measure P) (z : Fin k → EuclideanSpace ℝ (Fin r)) {hj₁ : j₁ ≤ k} {hj₂ : j₂ ≤ k}
    (h12 : j₁ ≤ j₂) {N_red : P → EuclideanSpace ℝ (Fin r)} (hN : MemLp N_red 2 ν)
    {θ₁ : P → Fin j₁ → ℝ} (hθ₁ : IsExactModeCoeff (z ∘ Fin.castLE hj₁) N_red θ₁)
    {θ₂ : P → Fin j₂ → ℝ} (hθ₂ : IsExactModeCoeff (z ∘ Fin.castLE hj₂) N_red θ₂) :
    l2Norm ν (fun μ ↦ N_red μ - exactModeAction (z ∘ Fin.castLE hj₂) (θ₂ μ)) ≤
      l2Norm ν (fun μ ↦ N_red μ - exactModeAction (z ∘ Fin.castLE hj₁) (θ₁ μ)) := by
  have hres {j} (z' : Fin j → EuclideanSpace ℝ (Fin r)) {θ : P → Fin j → ℝ}
      (hθ : IsExactModeCoeff z' N_red θ) :
      MemLp (fun μ ↦ N_red μ - exactModeAction z' (θ μ)) 2 ν := by
    have hproj := (isExactModeCoeff_iff_starProjection z' N_red θ).mp hθ
    simpa [Function.comp_def, hproj] using (ContinuousLinearMap.id ℝ _ -
      (Submodule.span ℝ (Set.range z')).starProjection).comp_memLp' hN
  have hpt : ∀ μ : P, ‖N_red μ - exactModeAction (z ∘ Fin.castLE hj₂) (θ₂ μ)‖ ≤
      ‖N_red μ - exactModeAction (z ∘ Fin.castLE hj₁) (θ₁ μ)‖ := fun μ ↦ by
    let θ_ext : Fin j₂ → ℝ := fun a ↦ if h : (a : ℕ) < j₁ then θ₁ μ ⟨a, h⟩ else 0
    have hact : exactModeAction (z ∘ Fin.castLE hj₂) θ_ext =
        exactModeAction (z ∘ Fin.castLE hj₁) (θ₁ μ) := by
      rw [exactModeAction_eq_sum, exactModeAction_eq_sum]
      have hsub : ∑ a : Fin j₁, θ₁ μ a • (z ∘ Fin.castLE hj₁) a =
          ∑ a ∈ Finset.univ.map (Fin.castLEEmb h12), θ_ext a • (z ∘ Fin.castLE hj₂) a := by
        rw [Finset.sum_map]; exact Finset.sum_congr rfl fun a _ ↦ by simp [θ_ext, a.isLt]
      rw [hsub]; refine (Finset.sum_subset (Finset.subset_univ _) fun b _ hb ↦ ?_).symm
      have hnot : ¬ (b : ℕ) < j₁ := fun hlt ↦
        hb (Finset.mem_map.mpr ⟨⟨b, hlt⟩, Finset.mem_univ _, by ext; rfl⟩)
      simp [θ_ext, hnot]
    rw [← hact]; exact hθ₂ μ θ_ext
  rw [l2Norm_def, l2Norm_def]
  exact ENNReal.toReal_mono (hres _ hθ₁).eLpNorm_lt_top.ne
    (eLpNorm_mono (hres _ hθ₂).aestronglyMeasurable hpt)

/-- Any orthonormal mode family `z : Fin k → ℝ^r` has at most `r` modes (`k ≤ r`). -/
theorem orthonormal_modes_le_rank {r k : ℕ} {z : Fin k → EuclideanSpace ℝ (Fin r)}
    (hz : Orthonormal ℝ z) : k ≤ r := by
  simpa using hz.linearIndependent.fintype_card_le_finrank

/-- At full reduced rank `k = r`, for linearly independent training vectors `y : Fin r → ℝ^r`,
`z = neimExactModes y` reconstructs every `w ∈ ℝ^r` identically. -/
theorem exactModeAction_neimExactModes_eq_self {r : ℕ}
    {y : Fin r → EuclideanSpace ℝ (Fin r)} (hli : LinearIndependent ℝ y)
    (w : EuclideanSpace ℝ (Fin r)) :
    exactModeAction (neimExactModes y) (fun i ↦ ⟪neimExactModes y i, w⟫_ℝ) = w := by
  have horth_bot : (Submodule.span ℝ (Set.range (neimExactModes y)))ᗮ = ⊥ := by
    rw [span_neimExactModes_eq_top hli, Submodule.top_orthogonal_eq_bot]
  rw [exactModeAction_eq_sum,
    ← starProjection_span_orthonormal (orthonormal_neimExactModes hli) w]
  have horth := Submodule.sub_starProjection_mem_orthogonal
    (K := Submodule.span ℝ (Set.range (neimExactModes y))) w
  rw [horth_bot, Submodule.mem_bot] at horth; exact (sub_eq_zero.mp horth).symm

/-- At full reduced rank `k = r`, for linearly independent training nonlinearities `y`,
the `L^2(ν)` projection error onto `z = neimExactModes y` vanishes identically. -/
theorem projection_error_neimExactModes_eq_zero {r : ℕ} {P : Type*} [MeasurableSpace P]
    (ν : Measure P) {y : Fin r → EuclideanSpace ℝ (Fin r)} (hli : LinearIndependent ℝ y)
    (N_red : P → EuclideanSpace ℝ (Fin r)) :
    Orthonormal ℝ (neimExactModes y) ∧ (∀ i : Fin r, ‖neimExactModes y i‖ = 1) ∧
      (∀ μ : P, exactModeAction (neimExactModes y) (fun i ↦ ⟪neimExactModes y i, N_red μ⟫_ℝ) =
        N_red μ) ∧
      l2Norm ν (fun μ ↦ N_red μ -
        exactModeAction (neimExactModes y) (fun i ↦ ⟪neimExactModes y i, N_red μ⟫_ℝ)) = 0 := by
  have hz := orthonormal_neimExactModes hli
  have hpt (μ : P) := exactModeAction_neimExactModes_eq_self hli (N_red μ)
  refine ⟨hz, hz.1, hpt, ?_⟩
  have hzero : (fun μ ↦ N_red μ -
      exactModeAction (neimExactModes y) (fun i ↦ ⟪neimExactModes y i, N_red μ⟫_ℝ)) = 0 :=
    funext fun μ ↦ by rw [hpt μ, sub_self]; rfl
  rw [hzero, l2Norm_zero]

end Papers.arxiv_2406_03562
