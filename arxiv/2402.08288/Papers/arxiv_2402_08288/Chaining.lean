module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Pedro Abdalla, Shahar Mendelson,
   "Covariance estimation with direction dependence accuracy", arXiv:2402.08288,
   https://arxiv.org/abs/2402.08288, DOI: https://doi.org/10.1007/s00440-025-01376-7. Public
   domain dedication under CC0 1.0 (https://creativecommons.org/publicdomain/zero/1.0/),
   provided without warranties (see
   https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications: formalized in
   Lean 4; no endorsement by the original authors is implied. See
   README.md.
-/

public import Papers.arxiv_2402_08288.CorrelationTerm
public import Papers.arxiv_2402_08288.Defs
public import Papers.arxiv_2402_08288.UniformMoM
public import PaperLib.Probability.GenericChaining.Defs

import PaperLib.Dynamics.Semigroup.SqueezingDimension
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.InnerProductSpace.Projection.Basic
import Mathlib.Analysis.Matrix.Order
import Mathlib.Analysis.Matrix.PosDef
import Mathlib.Analysis.SpecialFunctions.Log.Base
import Mathlib.Data.Nat.Log
import Mathlib.Probability.Distributions.Gaussian.Fernique
import Mathlib.Probability.Moments.Variance
import Papers.arxiv_2402_08288.Spectral
import TauCeti.Analysis.Matrix.EuclideanLin
import TauCeti.Analysis.Matrix.Sqrt
import TauCeti.Probability.Distributions.Gaussian.Affine
import TauCeti.Probability.Distributions.Gaussian.Density
import TauCeti.Probability.Distributions.Gaussian.Moments
import TauCeti.Probability.Distributions.Gaussian.Multivariate

/-!
# Generic Chaining, Counterexamples, and Correlation Term Estimation

Formalization of Section 3.3 (`main.tex`, L1054–1295):

1. **Admissible sequence bridge** (`main.tex:1069-1075`): `IsAdmissibleSubsetSeq`,
   `isAdmissiblePartitionSeq_implies_exists_subsetSeq`, and
   `isAdmissibleSubsetSeq_implies_exists_partitionSeq`.
2. **Literal-statement counterexamples** (in `ChainingCounterexamples.lean`):
   `counterexample_literal_talagrand_mm_appendix` (`main.tex:1077-1090`) and
   `counterexample_literal_application_talagrand_mm` (`main.tex:1138-1144`).
3. **Repaired truncated volumetric chaining on the `L₂`-unit sphere**:
   `chainRadius`, `proxyUnitBall`, `HasProxySepNet`, `dataDependentNet`, `dataDependentProj`,
   `talagrand_mm_truncated_repaired`, and `chaining_on_l2_unit_sphere`.
4. **Correlation term estimation** (Proposition `prop:Estimation_correlation_term`,
   `main.tex:1058-1064`, `1147-1295`): `chainStartLevel`, `chainStopLevel`, `chainBlocks`,
   `baseBlocks`, `correlationPairEst`, `correlationEst`, `estimation_correlation_term_pair`,
   `estimation_correlation_term`, and `estimation_correlation_term_tailEigenSum`.
-/

public section

namespace Papers.arxiv_2402_08288

open MeasureTheory ProbabilityTheory Matrix Real Set
open scoped BigOperators ENNReal MatrixOrder NNReal RealInnerProductSpace

/-! ### 1. Admissible Subset Sequences and Equivalence with `IsAdmissiblePartitionSeq` -/

section AdmissibleBridge

/-- An admissible subset sequence `(T_s)_{s ≥ 0}` of `T` (`main.tex:1069-1075`):
each `T_s` is a finite subset of `T` with `|T_0| ≤ 1` and `|T_s| ≤ 2^(2^s)` (`admissibleCard s`). -/
@[expose]
def IsAdmissibleSubsetSeq {X : Type*} (T : Set X) (S : ℕ → Finset X) : Prop :=
  (∀ s, (S s : Set X) ⊆ T) ∧ ∀ s, (S s).card ≤ admissibleCard s

lemma isAdmissibleSubsetSeq_def {X : Type*} (T : Set X) (S : ℕ → Finset X) :
    IsAdmissibleSubsetSeq T S =
      ((∀ s, (S s : Set X) ⊆ T) ∧ ∀ s, (S s).card ≤ admissibleCard s) := rfl

@[simp]
lemma isAdmissibleSubsetSeq_iff {X : Type*} {T : Set X} {S : ℕ → Finset X} :
    IsAdmissibleSubsetSeq T S ↔
      (∀ s, (S s : Set X) ⊆ T) ∧ ∀ s, (S s).card ≤ admissibleCard s := Iff.rfl

/-- From any admissible partition sequence `A` of `T`, picking one representative per nonempty
cell yields an admissible subset sequence `S` whose elements lie in the same cell `cellOf A s x`. -/
theorem isAdmissiblePartitionSeq_implies_exists_subsetSeq {X : Type*} {T : Set X}
    {A : ℕ → Finset (Set X)} (hA : IsAdmissiblePartitionSeq T A) (d : X → X → ℝ) :
    ∃ S : ℕ → Finset X, IsAdmissibleSubsetSeq T S ∧
      ∀ s, ∀ x ∈ T, ∃ y ∈ S s, y ∈ cellOf A s x ∧
        ENNReal.ofReal (d x y) ≤ quasiEDiam d (cellOf A s x) := by
  classical
  let pick (C : Set X) : Finset X := if h : C.Nonempty then {h.some} else ∅
  let S : ℕ → Finset X := fun s ↦ (A s).biUnion pick
  refine ⟨S, ⟨fun s y hy ↦ ?_, fun s ↦ ?_⟩, fun s x hx ↦ ?_⟩
  · obtain ⟨C, hCA, hyC⟩ := Finset.mem_biUnion.mp (Finset.mem_coe.mp hy)
    by_cases hne : C.Nonempty
    · simp only [pick, dite_eq_left_of_eq_true (eq_true hne), Finset.mem_singleton] at hyC
      exact hA.subset_self s C hCA (hyC ▸ hne.some_mem)
    · simp [pick, hne] at hyC
  · have h1 : ∑ C ∈ A s, (pick C).card ≤ ∑ _C ∈ A s, 1 := by
      refine Finset.sum_le_sum fun C _ ↦ ?_; by_cases h : C.Nonempty <;> simp [pick, h]
    exact (Finset.card_biUnion_le.trans (h1.trans_eq (by simp))).trans (hA.card_le s)
  · have hmem := hA.cellOf_mem s hx; have hxC := hA.mem_cellOf_self s hx
    have hne : (cellOf A s x).Nonempty := ⟨x, hxC⟩
    exact ⟨hne.some, Finset.mem_biUnion.mpr ⟨cellOf A s x, hmem, by simp [pick, hne]⟩,
      hne.some_mem, ofReal_le_quasiEDiam hxC hne.some_mem⟩

/-- Converse bridge: any admissible subset sequence `S` covering `T` within radius `r s` under a
pseudo-`K`-quasimetric `d` induces an admissible partition sequence `A` with level-`s + 1` cell
diameter at most `ENNReal.ofReal (2 * K * r s)`. -/
theorem isAdmissibleSubsetSeq_implies_exists_partitionSeq {X : Type*} {d : X → X → ℝ} {K : ℝ}
    (hd : IsPseudoQuasiMetric d K) {T : Set X} {S : ℕ → Finset X}
    (hS : IsAdmissibleSubsetSeq T S) {r : ℕ → ℝ}
    (hcov : ∀ s, ∀ x ∈ T, ∃ y ∈ S s, d x y ≤ r s) :
    ∃ A : ℕ → Finset (Set X), IsAdmissiblePartitionSeq T A ∧
      ∀ s, ∀ x ∈ T, quasiEDiam d (cellOf A (s + 1) x) ≤ ENNReal.ofReal (2 * K * r s) :=
  hd.exists_isAdmissiblePartitionSeq_of_externalCovers fun s ↦
    hasExternalQuasiCover_iff.mpr ⟨S s, (hS.2 s).trans (admissibleCard_le_two_pow_two_pow s),
      hcov s⟩

end AdmissibleBridge

/-! ### 3. Data-Dependent Volumetric Nets and Repaired Chaining on the `L₂`-Unit Sphere -/

section RepairedChaining

/-- Scale radius `δ_s = 7 / 2 ^ (2^s / r)` for volumetric nets on `D̂_E = {u ∈ E | σ̂ u ≤ 1}`. -/
@[expose]
noncomputable def chainRadius (r s : ℕ) : ℝ :=
  if r = 0 then 1 else 7 / (2 : ℝ) ^ ((2 ^ s : ℝ) / (r : ℝ))

lemma chainRadius_def (r s : ℕ) :
    chainRadius r s = if r = 0 then 1 else 7 / (2 : ℝ) ^ ((2 ^ s : ℝ) / (r : ℝ)) := rfl

lemma chainRadius_pos (r s : ℕ) : 0 < chainRadius r s := by
  rw [chainRadius_def]; split_ifs <;> positivity

/-- The data-dependent proxy ball `D̂_E = {u ∈ E | σ̂ u ≤ 1}`. -/
@[expose]
def proxyUnitBall {d : ℕ} (E : Submodule ℝ (EuclideanSpace ℝ (Fin d)))
    (σHat : EuclideanSpace ℝ (Fin d) → ℝ) : Set (EuclideanSpace ℝ (Fin d)) :=
  {u | u ∈ E ∧ σHat u ≤ 1}

lemma proxyUnitBall_def {d : ℕ} (E : Submodule ℝ (EuclideanSpace ℝ (Fin d)))
    (σHat : EuclideanSpace ℝ (Fin d) → ℝ) :
    proxyUnitBall E σHat = {u | u ∈ E ∧ σHat u ≤ 1} := rfl

@[simp]
lemma mem_proxyUnitBall_iff {d : ℕ} {E : Submodule ℝ (EuclideanSpace ℝ (Fin d))}
    {σHat : EuclideanSpace ℝ (Fin d) → ℝ} {u : EuclideanSpace ℝ (Fin d)} :
    u ∈ proxyUnitBall E σHat ↔ u ∈ E ∧ σHat u ≤ 1 := Iff.rfl

/-- Existence of a `k`-element `δ`-separated subset of `proxyUnitBall E σHat` under `σHat`. -/
@[expose]
def HasProxySepNet {d : ℕ} (E : Submodule ℝ (EuclideanSpace ℝ (Fin d)))
    (σHat : EuclideanSpace ℝ (Fin d) → ℝ) (δ : ℝ) (k : ℕ) : Prop :=
  ∃ 𝒩 : Finset (EuclideanSpace ℝ (Fin d)),
    𝒩.card = k ∧ (𝒩 : Set (EuclideanSpace ℝ (Fin d))) ⊆ proxyUnitBall E σHat ∧
    ∀ u ∈ 𝒩, ∀ v ∈ 𝒩, u ≠ v → δ < σHat (u - v)

lemma hasProxySepNet_def {d : ℕ} (E : Submodule ℝ (EuclideanSpace ℝ (Fin d)))
    (σHat : EuclideanSpace ℝ (Fin d) → ℝ) (δ : ℝ) (k : ℕ) :
    HasProxySepNet E σHat δ k =
      (∃ 𝒩 : Finset (EuclideanSpace ℝ (Fin d)),
        𝒩.card = k ∧ (𝒩 : Set (EuclideanSpace ℝ (Fin d))) ⊆ proxyUnitBall E σHat ∧
        ∀ u ∈ 𝒩, ∀ v ∈ 𝒩, u ≠ v → δ < σHat (u - v)) := rfl

/-- Data-dependent volumetric net `𝒩_s ⊆ D̂_E` of cardinality at most `2^(2^s)` constructed purely
from `(E, σHat)` via maximal `chainRadius r s`-packing capped at `2^(2^s)`. -/
noncomputable def dataDependentNet {d : ℕ} (E : Submodule ℝ (EuclideanSpace ℝ (Fin d)))
    (σHat : EuclideanSpace ℝ (Fin d) → ℝ) (s : ℕ) : Finset (EuclideanSpace ℝ (Fin d)) := by
  classical
  let δ := chainRadius (Module.finrank ℝ E) s
  let kMax := Nat.findGreatest (HasProxySepNet E σHat δ) (2 ^ (2 ^ s))
  exact if h : HasProxySepNet E σHat δ kMax then h.choose else ∅

lemma dataDependentNet_card_le {d : ℕ} (E : Submodule ℝ (EuclideanSpace ℝ (Fin d)))
    (σHat : EuclideanSpace ℝ (Fin d) → ℝ) (s : ℕ) :
    (dataDependentNet E σHat s).card ≤ 2 ^ (2 ^ s) := by
  classical
  unfold dataDependentNet; dsimp only
  split_ifs with h
  · exact h.choose_spec.1.le.trans (Nat.findGreatest_le (2 ^ (2 ^ s)))
  · simp

lemma dataDependentNet_subset {d : ℕ} (E : Submodule ℝ (EuclideanSpace ℝ (Fin d)))
    (σHat : EuclideanSpace ℝ (Fin d) → ℝ) (s : ℕ) :
    (dataDependentNet E σHat s : Set (EuclideanSpace ℝ (Fin d))) ⊆ proxyUnitBall E σHat := by
  classical
  unfold dataDependentNet; dsimp only
  split_ifs with h
  · exact h.choose_spec.2.1
  · simp

/-- Data-dependent nearest-neighbor projection `π_s : ℝ^d → 𝒩_s` under `σHat (u - ·)` (defaulting
to `0` if `𝒩_s` is empty). -/
noncomputable def dataDependentProj {d : ℕ} (E : Submodule ℝ (EuclideanSpace ℝ (Fin d)))
    (σHat : EuclideanSpace ℝ (Fin d) → ℝ) (s : ℕ) (u : EuclideanSpace ℝ (Fin d)) :
    EuclideanSpace ℝ (Fin d) := by
  classical
  let 𝒩 := dataDependentNet E σHat s
  exact if h : 𝒩.Nonempty then
    (Finset.exists_min_image 𝒩 (fun w ↦ σHat (u - w)) h).choose
  else 0

lemma dataDependentProj_mem {d : ℕ} {E : Submodule ℝ (EuclideanSpace ℝ (Fin d))}
    {σHat : EuclideanSpace ℝ (Fin d) → ℝ} {s : ℕ} (hne : (dataDependentNet E σHat s).Nonempty)
    (u : EuclideanSpace ℝ (Fin d)) :
    dataDependentProj E σHat s u ∈ dataDependentNet E σHat s := by
  classical
  unfold dataDependentProj; dsimp only; rw [dite_eq_left_of_eq_true (eq_true hne)]
  exact (Finset.exists_min_image _ (fun w ↦ σHat (u - w)) hne).choose_spec.1

lemma dataDependentProj_le {d : ℕ} {E : Submodule ℝ (EuclideanSpace ℝ (Fin d))}
    {σHat : EuclideanSpace ℝ (Fin d) → ℝ} {s : ℕ} (u : EuclideanSpace ℝ (Fin d))
    {w : EuclideanSpace ℝ (Fin d)} (hw : w ∈ dataDependentNet E σHat s) :
    σHat (u - dataDependentProj E σHat s u) ≤ σHat (u - w) := by
  classical
  have hne : (dataDependentNet E σHat s).Nonempty := ⟨w, hw⟩
  unfold dataDependentProj; dsimp only; rw [dite_eq_left_of_eq_true (eq_true hne)]
  exact (Finset.exists_min_image _ (fun v ↦ σHat (u - v)) hne).choose_spec.2 w hw

private lemma sum_Icc_shift (a b : ℕ) (f : ℕ → ℝ) :
    ∑ s ∈ Finset.Icc a b, f (s - a) = ∑ j ∈ Finset.range (b + 1 - a), f j :=
  Finset.sum_bij (fun s _ ↦ s - a)
    (fun s hs ↦ by rw [Finset.mem_Icc] at hs; rw [Finset.mem_range]; omega)
    (fun x hx y hy h ↦ by rw [Finset.mem_Icc] at hx hy; omega)
    (fun j hj ↦ ⟨a + j, by rw [Finset.mem_range] at hj; rw [Finset.mem_Icc]; omega, by omega⟩)
    (fun _ _ ↦ rfl)

private lemma geom_sum_le_inv_one_sub {c : ℝ} (hc0 : 0 ≤ c) (hc1 : c < 1) (m : ℕ) :
    ∑ j ∈ Finset.range m, c ^ j ≤ 1 / (1 - c) := by
  rw [geom_sum_eq hc1.ne]; have hden : 0 < 1 - c := sub_pos.mpr hc1
  rw [show (c ^ m - 1) / (c - 1) = (1 - c ^ m) / (1 - c) by
    rw [div_eq_div_iff (sub_ne_zero.mpr hc1.ne) hden.ne']; ring]
  exact div_le_div_of_nonneg_right (by linarith [pow_nonneg hc0 m]) hden.le

private lemma sqrtCov_mul_self {d : ℕ} {μ : Measure (EuclideanSpace ℝ (Fin d))}
    [IsProbabilityMeasure μ] (hμ2 : MemLp id 2 μ) :
    (CFC.sqrt (TauCeti.covMatrix μ))ᵀ = CFC.sqrt (TauCeti.covMatrix μ) ∧
      CFC.sqrt (TauCeti.covMatrix μ) * CFC.sqrt (TauCeti.covMatrix μ) = TauCeti.covMatrix μ := by
  have hCov := TauCeti.posSemidef_covMatrix μ hμ2
  have hR := Matrix.nonneg_iff_posSemidef.mp (CFC.sqrt_nonneg (TauCeti.covMatrix μ))
  have hRt : (CFC.sqrt (TauCeti.covMatrix μ))ᵀ = CFC.sqrt (TauCeti.covMatrix μ) := by
    ext i j; simpa [Matrix.conjTranspose] using congrFun (congrFun hR.isHermitian i) j
  exact ⟨hRt, by have h := hCov.sqrt_mul_transpose_sqrt; rwa [hRt] at h⟩

private lemma marginalStd_eq_norm_sqrtCov {d : ℕ}
    {μ : Measure (EuclideanSpace ℝ (Fin d))} [IsProbabilityMeasure μ]
    (hμ2 : MemLp id 2 μ) (hmean : ∫ x, x ∂μ = 0) (w : EuclideanSpace ℝ (Fin d)) :
    marginalStd μ w = ‖(CFC.sqrt (TauCeti.covMatrix μ)).toEuclideanLin w‖ := by
  obtain ⟨hRt, hRR⟩ := sqrtCov_mul_self hμ2
  rw [marginalStd_def, marginalVar_eq_quadForm_covMatrix hμ2 hmean w, quadForm_def]
  have hin : ⟪(CFC.sqrt (TauCeti.covMatrix μ)).toEuclideanLin w,
        (CFC.sqrt (TauCeti.covMatrix μ)).toEuclideanLin w⟫ =
      ⟪w, (TauCeti.covMatrix μ).toEuclideanLin w⟫ := by
    simpa [Matrix.conjTranspose_eq_transpose_of_trivial, hRt, Matrix.mul_one, hRR] using
      Matrix.inner_toEuclideanLin_toEuclideanLin (CFC.sqrt (TauCeti.covMatrix μ))
        (1 : Matrix (Fin d) (Fin d) ℝ) w
  rw [← hin, real_inner_self_eq_norm_sq, Real.sqrt_sq (norm_nonneg _)]

private lemma card_le_volumetric_of_proxy_sep {d : ℕ}
    {μ : Measure (EuclideanSpace ℝ (Fin d))} [IsProbabilityMeasure μ]
    (hμ2 : MemLp id 2 μ) (hmean : ∫ x, x ∂μ = 0)
    {E : Submodule ℝ (EuclideanSpace ℝ (Fin d))}
    {σHat : EuclideanSpace ℝ (Fin d) → ℝ}
    (hlo : ∀ u ∈ E, (1 / 2 : ℝ) * marginalStd μ u ≤ σHat u)
    (hhi : ∀ u ∈ E, σHat u ≤ (3 / 2 : ℝ) * marginalStd μ u)
    {δ : ℝ} (hδ : 0 < δ) {𝒩 : Finset (EuclideanSpace ℝ (Fin d))}
    (hsub : (𝒩 : Set (EuclideanSpace ℝ (Fin d))) ⊆ proxyUnitBall E σHat)
    (hsep : ∀ u ∈ 𝒩, ∀ v ∈ 𝒩, u ≠ v → δ < σHat (u - v)) :
    (𝒩.card : ℝ) ≤ (1 + 6 / δ) ^ Module.finrank ℝ E := by
  classical
  set R : Matrix (Fin d) (Fin d) ℝ := CFC.sqrt (TauCeti.covMatrix μ)
  have hSq := marginalStd_eq_norm_sqrtCov hμ2 hmean
  let F : Submodule ℝ (EuclideanSpace ℝ (Fin d)) := E.map R.toEuclideanLin
  let φ : EuclideanSpace ℝ (Fin d) → F := fun u ↦
    if hu : u ∈ E then ⟨R.toEuclideanLin u, ⟨u, hu, rfl⟩⟩ else 0
  have hφ_inj : Set.InjOn φ (𝒩 : Set (EuclideanSpace ℝ (Fin d))) := fun u hu v hv huv ↦ by
    by_contra hne; have huE := (hsub hu).1; have hvE := (hsub hv).1
    have heq : R.toEuclideanLin u = R.toEuclideanLin v := by
      simpa [φ, huE, hvE] using congrArg Subtype.val huv
    have hσ0 : marginalStd μ (u - v) = 0 := by rw [hSq, map_sub, heq, sub_self, norm_zero]
    linarith [hsep u hu v hv hne, hhi (u - v) (E.sub_mem huE hvE)]
  have hball : (𝒩.image φ : Set F) ⊆ Metric.closedBall (0 : F) 2 := by
    intro y hy; obtain ⟨u, hu, rfl⟩ := Finset.mem_image.mp (Finset.mem_coe.mp hy)
    have huE := (hsub hu).1; rw [Metric.mem_closedBall, dist_zero_right]
    simp only [φ, dite_eq_left_of_eq_true (eq_true huE)]
    change ‖R.toEuclideanLin u‖ ≤ 2; rw [← hSq u]; linarith [hlo u huE, (hsub hu).2]
  set δ' : ℝ := (2 / 3 : ℝ) * δ; have hδ'_pos : 0 < δ' := by positivity
  have hsepF : Metric.IsSeparated (δ'.toNNReal : ℝ≥0∞) (𝒩.image φ : Set F) := by
    intro y₁ hy₁ y₂ hy₂ hne
    obtain ⟨u₁, hu₁, rfl⟩ := Finset.mem_image.mp (Finset.mem_coe.mp hy₁)
    obtain ⟨u₂, hu₂, rfl⟩ := Finset.mem_image.mp (Finset.mem_coe.mp hy₂)
    have hu₁E := (hsub hu₁).1; have hu₂E := (hsub hu₂).1
    have hdist_gt : δ' < dist (φ u₁) (φ u₂) := by
      have hdist_eq : dist (φ u₁) (φ u₂) = marginalStd μ (u₁ - u₂) := by
        rw [dist_eq_norm, hSq, map_sub]
        simp only [φ, dite_eq_left_of_eq_true (eq_true hu₁E),
          dite_eq_left_of_eq_true (eq_true hu₂E)]; rfl
      rw [hdist_eq]; dsimp only [δ']
      linarith [hsep u₁ hu₁ u₂ hu₂ (fun h ↦ hne (congrArg φ h)),
        hhi (u₁ - u₂) (E.sub_mem hu₁E hu₂E)]
    rw [edist_dist, ← ENNReal.ofReal_coe_nnreal, Real.coe_toNNReal δ' hδ'_pos.le]
    exact (ENNReal.ofReal_lt_ofReal_iff (dist_pos.mpr hne)).mpr hdist_gt
  have hle_pack : ((𝒩.image φ).card : ℕ∞) ≤
      Metric.packingNumber δ'.toNNReal (Metric.closedBall (0 : F) 2) := by
    have h1 := hsepF.encard_le_packingNumber hball; rwa [Set.encard_coe_eq_coe_finsetCard] at h1
  have hfin_pack : Metric.packingNumber δ'.toNNReal (Metric.closedBall (0 : F) 2) ≠ ⊤ := by
    obtain ⟨C, _, hCf, hC_cov⟩ := Metric.exists_finite_isCover_of_totallyBounded
      (Real.toNNReal_pos.mpr (half_pos hδ'_pos)).ne' (isCompact_closedBall (0 : F) 2).totallyBounded
    have h2 : 2 * (δ' / 2).toNNReal = δ'.toNNReal := by
      ext; push_cast
      rw [Real.coe_toNNReal _ (half_pos hδ'_pos).le, Real.coe_toNNReal _ hδ'_pos.le]; ring
    exact ne_top_of_le_ne_top hCf.encard_lt_top.ne <|
      h2 ▸ (Metric.packingNumber_two_mul_le_externalCoveringNumber (δ' / 2).toNNReal _).trans
        hC_cov.externalCoveringNumber_le_encard
  have hcard_le_nat : (𝒩.image φ).card ≤
      (Metric.packingNumber δ'.toNNReal (Metric.closedBall (0 : F) 2)).toNat :=
    Nat.cast_le.mp (by rwa [ENat.natCast_toNat hfin_pack])
  calc (𝒩.card : ℝ) = ((𝒩.image φ).card : ℝ) := by
          exact_mod_cast (Finset.card_image_of_injOn hφ_inj).symm
    _ ≤ ((Metric.packingNumber δ'.toNNReal (Metric.closedBall (0 : F) 2)).toNat : ℝ) := by
        exact_mod_cast hcard_le_nat
    _ ≤ (1 + 2 * (2 : ℝ) / δ') ^ Module.finrank ℝ F :=
        Dynamics.Semigroup.packingNumber_closedBall_le_pow_finrank (0 : F) (by norm_num) hδ'_pos
    _ = (1 + 6 / δ) ^ Module.finrank ℝ F := by
        rw [show 1 + 2 * (2 : ℝ) / δ' = 1 + 6 / δ by dsimp only [δ']; field_simp [hδ.ne']; ring]
    _ ≤ (1 + 6 / δ) ^ Module.finrank ℝ E := pow_le_pow_right₀
        (by linarith [div_pos (by norm_num : (0 : ℝ) < 6) hδ]) (Submodule.finrank_map_le _ _)

private lemma volumetric_pow_le_two_pow {r : ℕ} {t : ℝ} (ht : 3 ≤ t) :
    (1 + 6 / (7 / (2 : ℝ) ^ t)) ^ r ≤ (2 : ℝ) ^ ((r : ℝ) * t) := by
  have h2t_ge8 : (8 : ℝ) ≤ (2 : ℝ) ^ t :=
    (show (8 : ℝ) = (2 : ℝ) ^ (3 : ℝ) by norm_num).trans_le
      (Real.rpow_le_rpow_of_exponent_le (by norm_num) ht)
  have hbase : 1 + 6 / (7 / (2 : ℝ) ^ t) ≤ (2 : ℝ) ^ t := by
    rw [div_div_eq_mul_div, show 6 * (2 : ℝ) ^ t / 7 = (6 / 7 : ℝ) * (2 : ℝ) ^ t by ring]; linarith
  exact (pow_le_pow_left₀ (by positivity) hbase r).trans_eq
    (by rw [← Real.rpow_natCast, ← Real.rpow_mul (by norm_num), mul_comm])

/-- **Repaired truncated volumetric chaining on the proxy `L₂`-unit ball** (replacing the broken
`B_2^d` chaining of `main.tex:1077-1090, 1138-1144`): assuming `1 ≤ r := Module.finrank ℝ E`,
`3 * r ≤ 2^s`, and `(1/2) σ ≤ σHat ≤ (3/2) σ` on `E` (with `σHat (-v) = σHat v` on `E`), the
purely data-dependent nets `dataDependentNet E σHat s` and projections `dataDependentProj E σHat s`
satisfy `|𝒩_s| ≤ 2^(2^s)`, `𝒩_s.Nonempty`, and `σ(u - π_s u) ≤ 14 * 2^(-(2^s : ℝ) / r)` for all
`u ∈ proxyUnitBall E σHat` (zero `λ_1` dependence). -/
theorem talagrand_mm_truncated_repaired {d : ℕ}
    {μ : Measure (EuclideanSpace ℝ (Fin d))} [IsProbabilityMeasure μ]
    (hμ2 : MemLp id 2 μ) (hmean : ∫ x, x ∂μ = 0)
    {E : Submodule ℝ (EuclideanSpace ℝ (Fin d))} (hr : 1 ≤ Module.finrank ℝ E)
    {σHat : EuclideanSpace ℝ (Fin d) → ℝ}
    (hlo : ∀ u ∈ E, (1 / 2 : ℝ) * marginalStd μ u ≤ σHat u)
    (hhi : ∀ u ∈ E, σHat u ≤ (3 / 2 : ℝ) * marginalStd μ u)
    (hsym : ∀ u ∈ E, σHat (-u) = σHat u)
    {s : ℕ} (hs : 3 * Module.finrank ℝ E ≤ 2 ^ s) :
    (dataDependentNet E σHat s).card ≤ 2 ^ (2 ^ s) ∧
    (dataDependentNet E σHat s).Nonempty ∧
    ∀ u ∈ proxyUnitBall E σHat,
      marginalStd μ (u - dataDependentProj E σHat s u) ≤
        14 * (2 : ℝ) ^ (-((2 ^ s : ℝ) / (Module.finrank ℝ E : ℝ))) := by
  classical
  set r : ℕ := Module.finrank ℝ E; set δ : ℝ := chainRadius r s
  have hr_pos : (0 : ℝ) < (r : ℝ) := Nat.cast_pos.mpr hr
  have hδ_eq : δ = 7 / (2 : ℝ) ^ ((2 ^ s : ℝ) / (r : ℝ)) := by
    simp [δ, chainRadius_def, show r ≠ 0 by omega]
  have hδ_pos : 0 < δ := chainRadius_pos r s
  have hpack : ∀ k, HasProxySepNet E σHat δ k → k ≤ 2 ^ (2 ^ s) := fun k ⟨𝒩, hk, hsub, hsep⟩ ↦ by
    have ht_ge3 : (3 : ℝ) ≤ (2 ^ s : ℝ) / (r : ℝ) := by
      rw [le_div_iff₀ hr_pos]; exact_mod_cast hs
    have h1 := card_le_volumetric_of_proxy_sep hμ2 hmean hlo hhi hδ_pos hsub hsep
    have h2 : (1 + 6 / δ) ^ r ≤ ((2 ^ (2 ^ s) : ℕ) : ℝ) := by
      rw [hδ_eq]; refine (volumetric_pow_le_two_pow ht_ge3).trans_eq ?_
      rw [show (r : ℝ) * ((2 ^ s : ℝ) / (r : ℝ)) = (2 ^ s : ℕ) by
        field_simp [hr_pos.ne']; norm_cast, Real.rpow_natCast]; norm_cast
    exact_mod_cast (hk ▸ h1.trans h2)
  have hσ0_le : σHat 0 ≤ 0 := by
    have h0 := hhi 0 E.zero_mem
    rwa [show marginalStd μ 0 = 0 by rw [marginalStd_def, marginalVar_def]; simp, mul_zero] at h0
  set cap : ℕ := 2 ^ (2 ^ s)
  set kMax : ℕ := Nat.findGreatest (HasProxySepNet E σHat δ) cap
  have hkMax : HasProxySepNet E σHat δ kMax :=
    Nat.findGreatest_spec (Nat.zero_le cap) ⟨∅, rfl, by simp, by simp⟩
  have hkMax_ge1 : 1 ≤ kMax := Nat.le_findGreatest Nat.one_le_two_pow
    ⟨{0}, Finset.card_singleton 0, by simp [proxyUnitBall, E.zero_mem]; linarith, by simp⟩
  have hnet_eq : dataDependentNet E σHat s = hkMax.choose := by
    unfold dataDependentNet; dsimp only; rw [dite_eq_left_of_eq_true (eq_true hkMax)]
  have hnet_card : (dataDependentNet E σHat s).card = kMax := hnet_eq ▸ hkMax.choose_spec.1
  have hnet_sub : (dataDependentNet E σHat s : Set (EuclideanSpace ℝ (Fin d))) ⊆
      proxyUnitBall E σHat := hnet_eq ▸ hkMax.choose_spec.2.1
  have hnet_sep : ∀ u ∈ dataDependentNet E σHat s, ∀ v ∈ dataDependentNet E σHat s,
      u ≠ v → δ < σHat (u - v) := hnet_eq ▸ hkMax.choose_spec.2.2
  have hnet_ne : (dataDependentNet E σHat s).Nonempty := Finset.card_pos.mp (by omega)
  refine ⟨dataDependentNet_card_le E σHat s, hnet_ne, fun u hu ↦ ?_⟩
  have hcov : ∃ w ∈ dataDependentNet E σHat s, σHat (u - w) ≤ δ := by
    by_cases hmem : u ∈ dataDependentNet E σHat s
    · exact ⟨u, hmem, by rw [sub_self]; linarith⟩
    · by_contra hfar; push Not at hfar
      have hPsucc : HasProxySepNet E σHat δ (kMax + 1) := by
        refine ⟨insert u (dataDependentNet E σHat s),
          by rw [Finset.card_insert_of_notMem hmem, hnet_card], ?_, ?_⟩
        · intro x hx; rcases Finset.mem_insert.mp (Finset.mem_coe.mp hx) with rfl | hx'
          · exact hu
          · exact hnet_sub hx'
        · intro x hx y hy hxy
          rcases Finset.mem_insert.mp hx with rfl | hx'
          · rcases Finset.mem_insert.mp hy with rfl | hy'
            · exact (hxy rfl).elim
            · exact hfar y hy'
          · rcases Finset.mem_insert.mp hy with rfl | hy'
            · rw [← neg_sub y x, hsym (y - x) (E.sub_mem hu.1 (hnet_sub hx').1)]
              exact hfar x hx'
            · exact hnet_sep x hx' y hy' hxy
      have := Nat.le_findGreatest (hpack (kMax + 1) hPsucc) hPsucc; omega
  obtain ⟨w, hw, hwu⟩ := hcov
  have h1 := hlo _ (E.sub_mem hu.1 (hnet_sub (dataDependentProj_mem hnet_ne u)).1)
  have h2 := (dataDependentProj_le u hw).trans hwu
  have h3 : 2 * δ = 14 * (2 : ℝ) ^ (-((2 ^ s : ℝ) / (r : ℝ))) := by
    rw [hδ_eq, Real.rpow_neg (by norm_num), div_eq_mul_inv]; ring
  linarith

private lemma chain_step_sums_le {r s₀ : ℕ} (s₁ : ℕ) (hr : 1 ≤ r) (hs₀ : 3 * r ≤ 2 ^ s₀)
    (hs₀_hi : 2 ^ s₀ < 6 * r) :
    (∑ s ∈ Finset.Icc (s₀ + 1) s₁, (2 : ℝ) ^ (-((2 ^ (s - 1) : ℝ) / (r : ℝ)))) ≤ 1 / 4 ∧
    (∑ s ∈ Finset.Icc (s₀ + 1) s₁,
      (2 : ℝ) ^ ((s : ℝ) / 2) * (2 : ℝ) ^ (-((2 ^ (s - 1) : ℝ) / (r : ℝ)))) ≤
        Real.sqrt (r : ℝ) := by
  have hr_pos : (0 : ℝ) < (r : ℝ) := Nat.cast_pos.mpr hr
  have hexp_ge : ∀ j : ℕ, (3 : ℝ) + 3 * (j : ℝ) ≤ (2 ^ (s₀ + j) : ℝ) / (r : ℝ) := fun j ↦ by
    have hj : j + 1 ≤ 2 ^ j := by
      induction j with
      | zero => norm_num
      | succ k ih => have : 1 ≤ 2 ^ k := Nat.one_le_two_pow; rw [pow_succ]; omega
    have hpow : 3 * (j + 1) * r ≤ 2 ^ (s₀ + j) := by
      calc 3 * (j + 1) * r = (j + 1) * (3 * r) := by ring
        _ ≤ 2 ^ j * 2 ^ s₀ := Nat.mul_le_mul hj hs₀
        _ = 2 ^ (s₀ + j) := by rw [pow_add, mul_comm]
    rw [le_div_iff₀ hr_pos]
    have hreal : ((3 * (j + 1) * r : ℕ) : ℝ) ≤ ((2 ^ (s₀ + j) : ℕ) : ℝ) := by exact_mod_cast hpow
    push_cast at hreal ⊢; linarith
  refine ⟨?_, ?_⟩
  · have hterm : ∀ s ∈ Finset.Icc (s₀ + 1) s₁,
        (2 : ℝ) ^ (-((2 ^ (s - 1) : ℝ) / (r : ℝ))) ≤ (1 / 8 : ℝ) * (1 / 8 : ℝ) ^ (s - (s₀ + 1)) :=
      fun s hs ↦ by
        rw [Finset.mem_Icc] at hs; set j := s - (s₀ + 1); rw [show s - 1 = s₀ + j by omega]
        refine (Real.rpow_le_rpow_of_exponent_le (z := -(3 + 3 * (j : ℝ))) (by norm_num)
          (by linarith [hexp_ge j])).trans_eq ?_
        rw [show -(3 + 3 * (j : ℝ)) = (-3 : ℝ) + (-3 : ℝ) * (j : ℝ) by ring,
          Real.rpow_add (by norm_num), Real.rpow_mul (by norm_num), Real.rpow_natCast,
          show (2 : ℝ) ^ (-3 : ℝ) = 1 / 8 by norm_num]
    calc _ ≤ (1 / 8 : ℝ) * ∑ j ∈ Finset.range (s₁ + 1 - (s₀ + 1)), (1 / 8 : ℝ) ^ j := by
            rw [← sum_Icc_shift (s₀ + 1) s₁ (fun j ↦ (1 / 8 : ℝ) ^ j), Finset.mul_sum]
            exact Finset.sum_le_sum hterm
      _ ≤ (1 / 8 : ℝ) * (1 / (1 - 1 / 8)) :=
            mul_le_mul_of_nonneg_left (geom_sum_le_inv_one_sub (by norm_num) (by norm_num) _)
              (by norm_num)
      _ ≤ 1 / 4 := by norm_num
  · have h2s₀_le : (2 : ℝ) ^ ((s₀ + 1 : ℝ) / 2) ≤ Real.sqrt (12 * (r : ℝ)) := by
      have hsq : (2 : ℝ) ^ (s₀ + 1 : ℕ) ≤ 12 * (r : ℝ) := by
        have : 2 ^ (s₀ + 1) ≤ 12 * r := by rw [pow_succ]; omega
        exact_mod_cast this
      rw [show (2 : ℝ) ^ ((s₀ + 1 : ℝ) / 2) = Real.sqrt ((2 : ℝ) ^ (s₀ + 1 : ℕ)) by
        rw [Real.sqrt_eq_rpow, ← Real.rpow_natCast, ← Real.rpow_mul (by norm_num)]
        congr 1; push_cast; ring]
      exact Real.sqrt_le_sqrt hsq
    have hterm : ∀ s ∈ Finset.Icc (s₀ + 1) s₁,
        (2 : ℝ) ^ ((s : ℝ) / 2) * (2 : ℝ) ^ (-((2 ^ (s - 1) : ℝ) / (r : ℝ))) ≤
          (Real.sqrt 12 / 8 * Real.sqrt (r : ℝ)) * (1 / 4 : ℝ) ^ (s - (s₀ + 1)) := fun s hs ↦ by
      rw [Finset.mem_Icc] at hs; set j := s - (s₀ + 1)
      have hs_eq : (s : ℝ) = (s₀ + 1 : ℝ) + (j : ℝ) := by exact_mod_cast (by omega : s = s₀ + 1 + j)
      rw [hs_eq, show s - 1 = s₀ + j by omega, add_div, Real.rpow_add (by norm_num), mul_assoc]
      have hpow_j : (2 : ℝ) ^ ((j : ℝ) / 2) * (2 : ℝ) ^ (-((2 ^ (s₀ + j) : ℝ) / (r : ℝ))) ≤
          (1 / 8 : ℝ) * (1 / 4 : ℝ) ^ j := by
        rw [← Real.rpow_add (by norm_num)]
        refine (Real.rpow_le_rpow_of_exponent_le (z := -3 - 2 * (j : ℝ)) (by norm_num)
          (by linarith [hexp_ge j])).trans_eq ?_
        rw [show (-3 - 2 * (j : ℝ)) = (-3 : ℝ) + (-2 : ℝ) * (j : ℝ) by ring,
          Real.rpow_add (by norm_num), Real.rpow_mul (by norm_num), Real.rpow_natCast,
          show (2 : ℝ) ^ (-3 : ℝ) = 1 / 8 by norm_num, show (2 : ℝ) ^ (-2 : ℝ) = 1 / 4 by norm_num]
      exact (mul_le_mul h2s₀_le hpow_j (by positivity) (Real.sqrt_nonneg _)).trans_eq
        (by rw [Real.sqrt_mul (by norm_num)]; ring)
    have hsqrt12 : Real.sqrt 12 / 8 * (1 / (1 - 1 / 4 : ℝ)) ≤ 1 := by
      have : Real.sqrt 12 ≤ 4 := by rw [Real.sqrt_le_left (by norm_num)]; norm_num
      linarith
    calc _ ≤ (Real.sqrt 12 / 8 * Real.sqrt (r : ℝ)) *
            ∑ j ∈ Finset.range (s₁ + 1 - (s₀ + 1)), (1 / 4 : ℝ) ^ j := by
            rw [← sum_Icc_shift (s₀ + 1) s₁ (fun j ↦ (1 / 4 : ℝ) ^ j), Finset.mul_sum]
            exact Finset.sum_le_sum hterm
      _ ≤ (Real.sqrt 12 / 8 * Real.sqrt (r : ℝ)) * (1 / (1 - 1 / 4)) :=
            mul_le_mul_of_nonneg_left (geom_sum_le_inv_one_sub (by norm_num) (by norm_num) _)
              (by positivity)
      _ ≤ Real.sqrt (r : ℝ) := by nlinarith [Real.sqrt_nonneg (r : ℝ)]

/-- **Chaining on the proxy `L₂`-unit sphere/ball**: combining `talagrand_mm_truncated_repaired`
with geometric step-sum bounds yields, for all `u ∈ proxyUnitBall E σHat` and `s₁ ≥ s₀`:
`σ(π_{s₀} u) ≤ 2`, per-step bound `28 * 2^(-2^(s-1)/r)`, step sum `≤ 7`, weighted step sum
`≤ 28 * √r`, and truncation error `≤ 14 * 2^(-2^s₁ / r)`. -/
theorem chaining_on_l2_unit_sphere {d : ℕ}
    {μ : Measure (EuclideanSpace ℝ (Fin d))} [IsProbabilityMeasure μ]
    (hμ2 : MemLp id 2 μ) (hmean : ∫ x, x ∂μ = 0)
    {E : Submodule ℝ (EuclideanSpace ℝ (Fin d))} (hr : 1 ≤ Module.finrank ℝ E)
    {σHat : EuclideanSpace ℝ (Fin d) → ℝ}
    (hlo : ∀ u ∈ E, (1 / 2 : ℝ) * marginalStd μ u ≤ σHat u)
    (hhi : ∀ u ∈ E, σHat u ≤ (3 / 2 : ℝ) * marginalStd μ u)
    (hsym : ∀ u ∈ E, σHat (-u) = σHat u)
    {s₀ s₁ : ℕ} (hs₀ : 3 * Module.finrank ℝ E ≤ 2 ^ s₀)
    (hs₀_hi : 2 ^ s₀ < 6 * Module.finrank ℝ E) (hs₀₁ : s₀ ≤ s₁)
    {u : EuclideanSpace ℝ (Fin d)} (hu : u ∈ proxyUnitBall E σHat) :
    marginalStd μ (dataDependentProj E σHat s₀ u) ≤ 2 ∧
    (∀ s ∈ Finset.Icc (s₀ + 1) s₁,
      marginalStd μ (dataDependentProj E σHat s u - dataDependentProj E σHat (s - 1) u) ≤
        28 * (2 : ℝ) ^ (-((2 ^ (s - 1) : ℝ) / (Module.finrank ℝ E : ℝ)))) ∧
    (∑ s ∈ Finset.Icc (s₀ + 1) s₁,
      marginalStd μ (dataDependentProj E σHat s u - dataDependentProj E σHat (s - 1) u)) ≤ 7 ∧
    (∑ s ∈ Finset.Icc (s₀ + 1) s₁,
      (2 : ℝ) ^ ((s : ℝ) / 2) *
        marginalStd μ (dataDependentProj E σHat s u - dataDependentProj E σHat (s - 1) u)) ≤
      28 * Real.sqrt (Module.finrank ℝ E : ℝ) ∧
    marginalStd μ (u - dataDependentProj E σHat s₁ u) ≤
      14 * (2 : ℝ) ^ (-((2 ^ s₁ : ℝ) / (Module.finrank ℝ E : ℝ))) := by
  set r : ℕ := Module.finrank ℝ E
  have hrep : ∀ s, s₀ ≤ s →
      (dataDependentNet E σHat s).Nonempty ∧
      marginalStd μ (u - dataDependentProj E σHat s u) ≤
        14 * (2 : ℝ) ^ (-((2 ^ s : ℝ) / (r : ℝ))) := fun s hs ↦ by
    have h := talagrand_mm_truncated_repaired hμ2 hmean hr hlo hhi hsym
      (hs₀.trans (Nat.pow_le_pow_right (by norm_num) hs))
    exact ⟨h.2.1, h.2.2 u hu⟩
  have hπ0_le2 : marginalStd μ (dataDependentProj E σHat s₀ u) ≤ 2 := by
    have hmem := dataDependentNet_subset E σHat s₀ (dataDependentProj_mem (hrep s₀ le_rfl).1 u)
    linarith [hlo _ hmem.1, hmem.2]
  have hstep : ∀ s ∈ Finset.Icc (s₀ + 1) s₁,
      marginalStd μ (dataDependentProj E σHat s u - dataDependentProj E σHat (s - 1) u) ≤
        28 * (2 : ℝ) ^ (-((2 ^ (s - 1) : ℝ) / (r : ℝ))) := fun s hs ↦ by
    rw [Finset.mem_Icc] at hs
    have h1 := (hrep s (by omega)).2; have h2 := (hrep (s - 1) (by omega)).2
    have hneg_std : marginalStd μ (-(u - dataDependentProj E σHat s u)) =
        marginalStd μ (u - dataDependentProj E σHat s u) := by
      rw [marginalStd_def, marginalStd_def, marginalVar_def, marginalVar_def]
      congr 1; exact integral_congr_ae (ae_of_all _ fun y ↦ by simp only [inner_neg_right, neg_sq])
    have hmono : (2 : ℝ) ^ (-((2 ^ s : ℝ) / (r : ℝ))) ≤
        (2 : ℝ) ^ (-((2 ^ (s - 1) : ℝ) / (r : ℝ))) :=
      Real.rpow_le_rpow_of_exponent_le (by norm_num) <| neg_le_neg <|
        div_le_div_of_nonneg_right
          (by exact_mod_cast Nat.pow_le_pow_right (by norm_num) (Nat.sub_le s 1))
          (Nat.cast_nonneg (α := ℝ) r)
    have htri : marginalStd μ (dataDependentProj E σHat s u - dataDependentProj E σHat (s - 1) u) ≤
        marginalStd μ (u - dataDependentProj E σHat (s - 1) u) +
          marginalStd μ (u - dataDependentProj E σHat s u) := by
      rw [show dataDependentProj E σHat s u - dataDependentProj E σHat (s - 1) u =
        (u - dataDependentProj E σHat (s - 1) u) + (-(u - dataDependentProj E σHat s u)) by abel,
        ← hneg_std]
      exact marginalStd_add_le hμ2 hmean _ _
    linarith
  obtain ⟨hsum1, hsum2⟩ := chain_step_sums_le s₁ hr hs₀ hs₀_hi
  refine ⟨hπ0_le2, hstep, ?_, ?_, (hrep s₁ hs₀₁).2⟩
  · have h := (Finset.sum_le_sum hstep).trans_eq (Finset.mul_sum _ _ _).symm; linarith
  · exact ((Finset.sum_le_sum fun s hs ↦
      (mul_le_mul_of_nonneg_left (hstep s hs) (by positivity)).trans_eq (by ring)).trans_eq
      (Finset.mul_sum _ _ _).symm).trans (mul_le_mul_of_nonneg_left hsum2 (by norm_num))

end RepairedChaining

/-! ### 4. Proposition `prop:Estimation_correlation_term`: Correlation Term Estimator -/

section CorrelationEstimator

/-- Starting chaining level `s₀ = Nat.clog 2 (3 * r)` (`3 * r ≤ 2^s₀ < 6 * r` for `r ≥ 1`). -/
@[expose]
def chainStartLevel (r : ℕ) : ℕ := Nat.clog 2 (3 * r)
lemma chainStartLevel_def (r : ℕ) : chainStartLevel r = Nat.clog 2 (3 * r) := rfl

lemma chainStartLevel_bounds {r : ℕ} (hr : 1 ≤ r) :
    3 * r ≤ 2 ^ chainStartLevel r ∧ 2 ^ chainStartLevel r < 6 * r := by
  rw [chainStartLevel_def]
  have hlo : 3 * r ≤ 2 ^ Nat.clog 2 (3 * r) := Nat.le_pow_clog (by norm_num) (3 * r)
  have hpos : 0 < Nat.clog 2 (3 * r) := Nat.clog_pos (by norm_num) (by omega)
  have hpred : 2 ^ (Nat.clog 2 (3 * r)).pred < 3 * r :=
    Nat.pow_pred_clog_lt_self 2 (by omega)
  have heq : 2 ^ Nat.clog 2 (3 * r) = 2 * 2 ^ (Nat.clog 2 (3 * r)).pred := by
    cases hc : Nat.clog 2 (3 * r) with | zero => omega | succ k => simp [pow_succ, mul_comm]
  omega

/-- Stopping chaining level `s₁`: the largest `s ≤ N` with `300 * (n + 2^s) ≤ N`. -/
@[expose]
def chainStopLevel (N n : ℕ) : ℕ := Nat.findGreatest (fun s ↦ 300 * (n + 2 ^ s) ≤ N) N
lemma chainStopLevel_def (N n : ℕ) :
    chainStopLevel N n = Nat.findGreatest (fun s ↦ 300 * (n + 2 ^ s) ≤ N) N := rfl

/-- Block count used at chaining level `s` (clamped to `[1, N]`). -/
@[expose]
def chainBlocks (N n s : ℕ) : ℕ := min N (max 1 (300 * (n + 2 ^ s)))
lemma chainBlocks_def (N n s : ℕ) :
    chainBlocks N n s = min N (max 1 (300 * (n + 2 ^ s))) := rfl

/-- Base-level block count `n_II = min N (max 1 (300 * n))`. -/
@[expose]
def baseBlocks (N n : ℕ) : ℕ := min N (max 1 (300 * n))
lemma baseBlocks_def (N n : ℕ) : baseBlocks N n = min N (max 1 (300 * n)) := rfl

lemma baseBlocks_neZero {N n : ℕ} (hN : 1 ≤ N) : NeZero (baseBlocks N n) :=
  ⟨by rw [baseBlocks_def]; omega⟩

lemma chainBlocks_neZero {N n s : ℕ} (hN : 1 ≤ N) : NeZero (chainBlocks N n s) :=
  ⟨by rw [chainBlocks_def]; omega⟩

/-- Explicit correlation estimator on pairs `(u, v)` (`u ∈ E`, `v ∈ Eᗮ`, `main.tex:1165-1180`):
returns `0` if `r = 0`, `N = 0`, or `σHat u ≤ 0`; otherwise normalizes `w = (σHat u)⁻¹ • u` and
sums the base-level MoM estimate at `π_{s₀} w` plus the telescopic link MoM estimates at
`π_s w - π_{s-1} w` for `s ∈ [s₀ + 1, s₁]`, rescaled by `σHat u`. -/
@[expose]
noncomputable def correlationPairEst {d N : ℕ} (E : Submodule ℝ (EuclideanSpace ℝ (Fin d)))
    (σHat : EuclideanSpace ℝ (Fin d) → ℝ) (n : ℕ) (x : Fin N → EuclideanSpace ℝ (Fin d))
    (u v : EuclideanSpace ℝ (Fin d)) : ℝ :=
  if hN : 1 ≤ N then
    let r := Module.finrank ℝ E
    if r = 0 ∨ σHat u ≤ 0 then 0
    else
      let w : EuclideanSpace ℝ (Fin d) := (σHat u)⁻¹ • u
      let s₀ := chainStartLevel r
      let s₁ := chainStopLevel N n
      σHat u * (@momFuncEst _ N (baseBlocks N n) (N / baseBlocks N n) (baseBlocks_neZero hN)
          (Nat.mul_div_le N (baseBlocks N n)) x (corrFunc (dataDependentProj E σHat s₀ w) v) +
        ∑ s ∈ Finset.Icc (s₀ + 1) s₁,
          @momFuncEst _ N (chainBlocks N n s) (N / chainBlocks N n s) (chainBlocks_neZero hN)
            (Nat.mul_div_le N (chainBlocks N n s)) x
            (corrFunc (dataDependentProj E σHat s w - dataDependentProj E σHat (s - 1) w) v))
  else 0

lemma correlationPairEst_def {d N : ℕ} (E : Submodule ℝ (EuclideanSpace ℝ (Fin d)))
    (σHat : EuclideanSpace ℝ (Fin d) → ℝ) (n : ℕ) (x : Fin N → EuclideanSpace ℝ (Fin d))
    (u v : EuclideanSpace ℝ (Fin d)) :
    correlationPairEst E σHat n x u v =
      if hN : 1 ≤ N then
        let r := Module.finrank ℝ E
        if r = 0 ∨ σHat u ≤ 0 then 0
        else
          let w : EuclideanSpace ℝ (Fin d) := (σHat u)⁻¹ • u
          let s₀ := chainStartLevel r
          let s₁ := chainStopLevel N n
          σHat u * (@momFuncEst _ N (baseBlocks N n) (N / baseBlocks N n) (baseBlocks_neZero hN)
              (Nat.mul_div_le N (baseBlocks N n)) x (corrFunc (dataDependentProj E σHat s₀ w) v) +
            ∑ s ∈ Finset.Icc (s₀ + 1) s₁,
              @momFuncEst _ N (chainBlocks N n s) (N / chainBlocks N n s) (chainBlocks_neZero hN)
                (Nat.mul_div_le N (chainBlocks N n s)) x
                (corrFunc (dataDependentProj E σHat s w - dataDependentProj E σHat (s - 1) w) v))
      else 0 := rfl

/-- Correlation estimator evaluated on a single vector `u ∈ ℝ^d` via orthogonal decomposition
`(P_E u, P_{E^⊥} u)`: estimates `⟪P_E u, Σ (P_{E^⊥} u)⟫` (`main.tex:1060`). -/
@[expose]
noncomputable def correlationEst {d N : ℕ} (E : Submodule ℝ (EuclideanSpace ℝ (Fin d)))
    (σHat : EuclideanSpace ℝ (Fin d) → ℝ) (n : ℕ) (x : Fin N → EuclideanSpace ℝ (Fin d))
    (u : EuclideanSpace ℝ (Fin d)) : ℝ :=
  correlationPairEst E σHat n x (E.starProjection u) (Eᗮ.starProjection u)

lemma correlationEst_def {d N : ℕ} (E : Submodule ℝ (EuclideanSpace ℝ (Fin d)))
    (σHat : EuclideanSpace ℝ (Fin d) → ℝ) (n : ℕ) (x : Fin N → EuclideanSpace ℝ (Fin d))
    (u : EuclideanSpace ℝ (Fin d)) :
    correlationEst E σHat n x u =
      correlationPairEst E σHat n x (E.starProjection u) (Eᗮ.starProjection u) := rfl

private lemma continuous_momFuncEst_corrFunc {d N n m : ℕ} [NeZero n] [NeZero m]
    (hnm : n * m ≤ N) (z θ : EuclideanSpace ℝ (Fin d)) :
    Continuous fun x : Fin N → EuclideanSpace ℝ (Fin d) ↦ momFuncEst hnm x (corrFunc z θ) := by
  have hlip : ∀ (a b : Fin n → Fin m → ℝ) (ε : ℝ), (∀ j i, |a j i - b j i| ≤ ε) →
      |medianOfMeans a - medianOfMeans b| ≤ ε := fun a b ε hε ↦ by
    have hle : ∀ u v : Fin n → Fin m → ℝ, (∀ j i, u j i ≤ v j i + ε) →
        medianOfMeans u ≤ medianOfMeans v + ε := fun u v huv ↦ by
      have ha : medianOfMeans (fun j i ↦ v j i + ε) = medianOfMeans v + ε := by
        simpa using medianOfMeans_affine (a := 1) zero_le_one ε v
      exact (medianOfMeans_mono huv).trans_eq ha
    exact abs_le.mpr ⟨by linarith [hle b a fun j i ↦ by linarith [(abs_le.mp (hε j i)).1]],
      by linarith [hle a b fun j i ↦ by linarith [(abs_le.mp (hε j i)).2]]⟩
  have hcont_m : Continuous (medianOfMeans : (Fin n → Fin m → ℝ) → ℝ) :=
    Metric.continuous_iff.mpr fun a ε hε ↦ ⟨ε, hε, fun b hb ↦ by
      rw [Real.dist_eq]
      exact (hlip b a (dist b a) fun j i ↦ (Real.dist_eq (b j i) (a j i)).symm.trans_le
        ((dist_le_pi_dist (b j) (a j) i).trans (dist_le_pi_dist b a j))).trans_lt hb⟩
  exact hcont_m.comp (continuous_pi fun j ↦ continuous_pi fun i ↦ by
    change Continuous fun x : Fin N → EuclideanSpace ℝ (Fin d) ↦
      ⟪x (blockIndex hnm j i), z⟫ * ⟪x (blockIndex hnm j i), θ⟫
    fun_prop)

private lemma probReal_iInter_ge_one_sub_sum {α ι : Type*} [MeasurableSpace α]
    {ν : Measure α} [IsProbabilityMeasure ν] (s : Finset ι) (G : ι → Set α) (p : ι → ℝ)
    (hG : ∀ i ∈ s, MeasurableSet (G i)) (hp : ∀ i ∈ s, 1 - p i ≤ ν.real (G i)) :
    1 - ∑ i ∈ s, p i ≤ ν.real (⋂ i ∈ s, G i) := by
  classical
  have hcompl_le : ∀ i ∈ s, ν (G i)ᶜ ≤ ENNReal.ofReal (max 0 (p i)) := fun i hi ↦ by
    have hc : ν.real (G i)ᶜ ≤ p i := by
      rw [measureReal_compl (hG i hi), probReal_univ]; linarith [hp i hi]
    rw [← ENNReal.ofReal_toReal (measure_ne_top ν (G i)ᶜ)]
    exact ENNReal.ofReal_le_ofReal (hc.trans (le_max_right _ _))
  have hp_nn : ∀ i ∈ s, 0 ≤ p i := fun i hi ↦ by
    have hle1 : ν.real (G i) ≤ 1 := by
      rw [measureReal_def]
      exact (ENNReal.toReal_mono ENNReal.one_ne_top prob_le_one).trans_eq ENNReal.toReal_one
    linarith [hp i hi]
  have hsum_compl : ν.real (⋃ i ∈ s, (G i)ᶜ) ≤ ∑ i ∈ s, p i := by
    have hr := ENNReal.toReal_mono (ENNReal.sum_ne_top.mpr fun _ _ ↦ ENNReal.ofReal_ne_top)
      ((measure_biUnion_finset_le s _).trans (Finset.sum_le_sum hcompl_le))
    rw [ENNReal.toReal_sum (fun _ _ ↦ ENNReal.ofReal_ne_top)] at hr
    exact hr.trans_eq (Finset.sum_congr rfl fun i hi ↦ by
      rw [ENNReal.toReal_ofReal (le_max_left _ _), max_eq_right (hp_nn i hi)])
  have htot' := ENNReal.toReal_mono
    (ENNReal.add_ne_top.mpr ⟨measure_ne_top ν _, measure_ne_top ν _⟩) (by
      rw [← measure_univ (μ := ν), ← Set.union_compl_self (⋂ i ∈ s, G i), Set.compl_iInter₂]
      exact measure_union_le _ _ : (1 : ℝ≥0∞) ≤ ν (⋂ i ∈ s, G i) + ν (⋃ i ∈ s, (G i)ᶜ))
  rw [ENNReal.toReal_one, ENNReal.toReal_add (measure_ne_top ν _) (measure_ne_top ν _),
    ← measureReal_def, ← measureReal_def] at htot'
  linarith

private lemma abs_inner_covMatrix_le_marginalStd {d : ℕ}
    {μ : Measure (EuclideanSpace ℝ (Fin d))} [IsProbabilityMeasure μ]
    (hμ2 : MemLp id 2 μ) (hmean : ∫ x, x ∂μ = 0) (a b : EuclideanSpace ℝ (Fin d)) :
    |⟪a, (TauCeti.covMatrix μ).toEuclideanLin b⟫| ≤ marginalStd μ a * marginalStd μ b := by
  obtain ⟨hRt, hRR⟩ := sqrtCov_mul_self hμ2
  set R := CFC.sqrt (TauCeti.covMatrix μ)
  have hinner : ⟪R.toEuclideanLin a, R.toEuclideanLin b⟫ =
      ⟪a, (TauCeti.covMatrix μ).toEuclideanLin b⟫ := by
    have h := LinearMap.adjoint_inner_left R.toEuclideanLin (R.toEuclideanLin b) a
    rw [← Matrix.toEuclideanLin_conjTranspose_eq_adjoint,
      Matrix.conjTranspose_eq_transpose_of_trivial, hRt] at h
    have h1 := congrFun (congrArg DFunLike.coe
      (Matrix.toLin_mul (EuclideanSpace.basisFun (Fin d) ℝ).toBasis
        (EuclideanSpace.basisFun (Fin d) ℝ).toBasis
        (EuclideanSpace.basisFun (Fin d) ℝ).toBasis R R)) b
    rw [hRR, LinearMap.comp_apply, ← Matrix.toEuclideanLin_eq_toLin_orthonormal] at h1
    rw [h, ← h1]
  rw [marginalStd_eq_norm_sqrtCov hμ2 hmean a, marginalStd_eq_norm_sqrtCov hμ2 hmean b, ← hinner]
  exact abs_real_inner_le_norm _ _

private lemma sum_biUnion_le_of_nonneg {α β : Type*} [DecidableEq β] (s : Finset α)
    (t : α → Finset β) {f : β → ℝ} (hf : ∀ b, 0 ≤ f b) :
    ∑ b ∈ s.biUnion t, f b ≤ ∑ a ∈ s, ∑ b ∈ t a, f b := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    rw [Finset.biUnion_insert, Finset.sum_insert ha]
    have hu := Finset.sum_union_inter (s₁ := t a) (s₂ := s.biUnion t) (f := f)
    linarith [Finset.sum_nonneg fun b (_ : b ∈ t a ∩ s.biUnion t) ↦ hf b]

private lemma sum_Icc_sub_prev (s₀ s₁ : ℕ) (h : s₀ ≤ s₁) (g : ℕ → ℝ) :
    ∑ s ∈ Finset.Icc (s₀ + 1) s₁, (g s - g (s - 1)) = g s₁ - g s₀ := by
  induction s₁, h using Nat.le_induction with
  | base => simp
  | succ k hk ih =>
    rw [show Finset.Icc (s₀ + 1) (k + 1) = insert (k + 1) (Finset.Icc (s₀ + 1) k) by
      ext m; simp only [Finset.mem_Icc, Finset.mem_insert]; omega,
      Finset.sum_insert (by simp), ih]; simp

private lemma truncation_decay_le_four_sqrt_div {N n r : ℕ} (hn : 1 ≤ n) (h6r : 6 * r ≤ n)
    (hN : 600 * n ≤ N) (hr : 1 ≤ r) :
    (2 : ℝ) ^ (-((2 ^ chainStopLevel N n : ℝ) / (r : ℝ))) ≤
      4 * Real.sqrt ((n : ℝ) / (N : ℝ)) := by
  set s₁ := chainStopLevel N n
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn
  have hr_pos : (0 : ℝ) < (r : ℝ) := Nat.cast_pos.mpr hr
  have hN_pos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr (by omega)
  have hs₁_lt_N : s₁ < N := by
    have hle : 300 * (n + 2 ^ s₁) ≤ N :=
      Nat.findGreatest_spec (P := fun s ↦ 300 * (n + 2 ^ s) ≤ N) (Nat.zero_le N) (by omega)
    have hpow : s₁ < 2 ^ s₁ := Nat.lt_two_pow_self; omega
  have hs₁_next : N < 300 * (n + 2 ^ (s₁ + 1)) := by
    by_contra hle; push Not at hle
    have h1 : s₁ + 1 ≤ s₁ :=
      Nat.le_findGreatest (P := fun s ↦ 300 * (n + 2 ^ s) ≤ N) (by omega) hle
    omega
  set x : ℝ := (2 ^ s₁ : ℝ) / (r : ℝ)
  have hx_ge3 : 3 ≤ x := by
    have hnat : 3 * r ≤ 2 ^ s₁ := by rw [pow_succ] at hs₁_next; omega
    dsimp only [x]; rw [le_div_iff₀ hr_pos]; exact_mod_cast hnat
  have hN_div_le : (N : ℝ) / (n : ℝ) ≤ 300 + 100 * x := by
    have h1 : (N : ℝ) ≤ 300 * (n : ℝ) + 600 * (2 ^ s₁ : ℝ) := by
      exact_mod_cast (by rw [pow_succ] at hs₁_next; omega : N ≤ 300 * n + 600 * 2 ^ s₁)
    have h6r_r : 6 * (r : ℝ) ≤ (n : ℝ) := by exact_mod_cast h6r
    have h2 : 600 * (2 ^ s₁ : ℝ) ≤ 100 * x * (n : ℝ) := by
      rw [show 600 * (2 ^ s₁ : ℝ) = 100 * x * (6 * (r : ℝ)) by
        dsimp only [x]; field_simp [hr_pos.ne']; ring]; gcongr
    rw [div_le_iff₀ hn_pos]; linarith
  have hpow_ge : 300 + 100 * x ≤ 16 * (2 : ℝ) ^ (2 * x) := by
    have hlog2 : (1 / 2 : ℝ) ≤ Real.log 2 := by
      have hsq : Real.exp (1 / 2 : ℝ) ^ 2 = Real.exp 1 := by rw [← Real.exp_nat_mul]; norm_num
      exact (Real.log_exp _).symm.trans_le (Real.log_le_log (Real.exp_pos _)
        (by nlinarith [Real.exp_one_lt_d9, Real.exp_pos (1 / 2 : ℝ),
          sq_nonneg (Real.exp (1 / 2 : ℝ) - 2)]))
    have h2y : 1 + (x - 3) ≤ (2 : ℝ) ^ (2 * x - 6) := by
      rw [Real.rpow_def_of_pos (by norm_num : (0 : ℝ) < 2)]
      nlinarith [Real.add_one_le_exp (Real.log 2 * (2 * x - 6))]
    rw [show (2 : ℝ) ^ (2 * x) = 64 * (2 : ℝ) ^ (2 * x - 6) by
      rw [show (64 : ℝ) = (2 : ℝ) ^ (6 : ℝ) by norm_num, ← Real.rpow_add (by norm_num)]
      congr 1; ring]; nlinarith
  have hsq : ((2 : ℝ) ^ (-x)) ^ 2 ≤ (4 * Real.sqrt ((n : ℝ) / (N : ℝ))) ^ 2 := by
    rw [mul_pow, Real.sq_sqrt (by positivity), ← Real.rpow_natCast,
      ← Real.rpow_mul (by norm_num), show -x * (2 : ℕ) = -(2 * x) by push_cast; ring,
      Real.rpow_neg (by norm_num), inv_le_iff_one_le_mul₀ (by positivity)]
    have h2 := mul_le_mul_of_nonneg_right (hN_div_le.trans hpow_ge)
      (by positivity : 0 ≤ (n : ℝ) / (N : ℝ))
    have h1 : (N : ℝ) / (n : ℝ) * ((n : ℝ) / (N : ℝ)) = 1 := by field_simp [hn_pos.ne', hN_pos.ne']
    rw [h1] at h2; linarith
  have ha : 0 ≤ (2 : ℝ) ^ (-x) := by positivity
  have hb : 0 ≤ 4 * Real.sqrt ((n : ℝ) / (N : ℝ)) := by positivity
  nlinarith [sq_nonneg ((2 : ℝ) ^ (-x) - 4 * Real.sqrt ((n : ℝ) / (N : ℝ)))]

private lemma chain_union_prob_le_exp_neg {n s₀ s₁ : ℕ} (hn : 1 ≤ n) (hs₀_hi : 2 ^ s₀ < n) :
    ((2 ^ (2 ^ s₀) : ℕ) : ℝ) * Real.exp (-(1 / 100 : ℝ) * (300 * n : ℕ)) +
      ∑ s ∈ Finset.Icc (s₀ + 1) s₁,
        (((2 ^ (2 ^ s) : ℕ) * (2 ^ (2 ^ (s - 1)) : ℕ) : ℕ) : ℝ) *
          Real.exp (-(1 / 100 : ℝ) * (300 * (n + 2 ^ s) : ℕ)) ≤
      Real.exp (-(n : ℝ)) := by
  have h2_le_e : (2 : ℝ) ≤ Real.exp 1 := by linarith [Real.exp_one_gt_d9]
  have h2pow_le_exp : ∀ k : ℕ, ((2 ^ k : ℕ) : ℝ) ≤ Real.exp (k : ℝ) := fun k ↦ by
    calc ((2 ^ k : ℕ) : ℝ) = (2 : ℝ) ^ k := by norm_cast
      _ ≤ (Real.exp 1) ^ k := pow_le_pow_left₀ (by norm_num) h2_le_e k
      _ = Real.exp (k : ℝ) := by rw [← Real.exp_nat_mul]; simp
  have he_neg_le : ∀ t : ℝ, 1 ≤ t → Real.exp (-t) ≤ 1 / 2 := fun t ht ↦ by
    rw [Real.exp_neg]
    exact (inv_le_iff_one_le_mul₀ (Real.exp_pos t)).mpr
      (by linarith [h2_le_e.trans (Real.exp_le_exp.mpr ht)])
  have hn1 : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
  have hbase : ((2 ^ (2 ^ s₀) : ℕ) : ℝ) * Real.exp (-(1 / 100 : ℝ) * (300 * n : ℕ)) ≤
      (1 / 2 : ℝ) * Real.exp (-(n : ℝ)) := by
    have hs₀_r : ((2 ^ s₀ : ℕ) : ℝ) ≤ (n : ℝ) := by exact_mod_cast hs₀_hi.le
    calc _ ≤ Real.exp (((2 ^ s₀ : ℕ) : ℝ) + -(1 / 100 : ℝ) * ((300 * n : ℕ) : ℝ)) := by
          rw [Real.exp_add]; exact mul_le_mul_of_nonneg_right (h2pow_le_exp _) (Real.exp_pos _).le
      _ ≤ Real.exp (-(n : ℝ)) * Real.exp (-(n : ℝ)) := by
          rw [← Real.exp_add]; refine Real.exp_le_exp.mpr ?_; push_cast at hs₀_r ⊢; linarith
      _ ≤ (1 / 2 : ℝ) * Real.exp (-(n : ℝ)) :=
          mul_le_mul_of_nonneg_right (he_neg_le n hn1) (Real.exp_pos _).le
  have hlink : ∑ s ∈ Finset.Icc (s₀ + 1) s₁,
        (((2 ^ (2 ^ s) : ℕ) * (2 ^ (2 ^ (s - 1)) : ℕ) : ℕ) : ℝ) *
          Real.exp (-(1 / 100 : ℝ) * (300 * (n + 2 ^ s) : ℕ)) ≤
      (1 / 2 : ℝ) * Real.exp (-(n : ℝ)) := by
    have hterm : ∀ s ∈ Finset.Icc (s₀ + 1) s₁,
        (((2 ^ (2 ^ s) : ℕ) * (2 ^ (2 ^ (s - 1)) : ℕ) : ℕ) : ℝ) *
            Real.exp (-(1 / 100 : ℝ) * (300 * (n + 2 ^ s) : ℕ)) ≤
          (Real.exp (-(3 : ℝ) * (n : ℝ)) * (1 / 2 : ℝ)) * (1 / 2 : ℝ) ^ (s - (s₀ + 1)) :=
      fun s hs ↦ by
        rw [Finset.mem_Icc] at hs
        have h1 : ((2 ^ (s - 1) : ℕ) : ℝ) ≤ ((2 ^ s : ℕ) : ℝ) := by
          exact_mod_cast Nat.pow_le_pow_right (by norm_num) (Nat.sub_le s 1)
        have h2 : ((s - (s₀ + 1) + 1 : ℕ) : ℝ) ≤ ((2 ^ s : ℕ) : ℝ) := by
          have : s < 2 ^ s := Nat.lt_two_pow_self
          exact_mod_cast (by omega : s - (s₀ + 1) + 1 ≤ 2 ^ s)
        have hpow_half : Real.exp (-((s - (s₀ + 1) + 1 : ℕ) : ℝ)) ≤
            (1 / 2 : ℝ) * (1 / 2 : ℝ) ^ (s - (s₀ + 1)) := by
          rw [show -((s - (s₀ + 1) + 1 : ℕ) : ℝ) = ((s - (s₀ + 1) + 1 : ℕ) : ℝ) * (-1 : ℝ) by ring,
            Real.exp_nat_mul]
          exact (pow_le_pow_left₀ (Real.exp_pos _).le (he_neg_le 1 le_rfl) _).trans_eq
            (by rw [pow_succ, mul_comm])
        calc _ ≤ Real.exp (((2 ^ s + 2 ^ (s - 1) : ℕ) : ℝ) +
                -(1 / 100 : ℝ) * ((300 * (n + 2 ^ s) : ℕ) : ℝ)) := by
              rw [Real.exp_add]
              exact mul_le_mul_of_nonneg_right (by rw [← pow_add]; exact h2pow_le_exp _)
                (Real.exp_pos _).le
          _ ≤ Real.exp (-(3 : ℝ) * (n : ℝ)) * Real.exp (-((s - (s₀ + 1) + 1 : ℕ) : ℝ)) := by
              rw [← Real.exp_add]; refine Real.exp_le_exp.mpr ?_; push_cast at h1 h2 ⊢; linarith
          _ ≤ (Real.exp (-(3 : ℝ) * (n : ℝ)) * (1 / 2 : ℝ)) * (1 / 2 : ℝ) ^ (s - (s₀ + 1)) := by
              rw [mul_assoc]; exact mul_le_mul_of_nonneg_left hpow_half (Real.exp_pos _).le
    have he3n : Real.exp (-(3 : ℝ) * (n : ℝ)) ≤ (1 / 2 : ℝ) * Real.exp (-(n : ℝ)) := by
      rw [show -(3 : ℝ) * (n : ℝ) = -(2 * (n : ℝ)) + -(n : ℝ) by ring, Real.exp_add]
      exact mul_le_mul_of_nonneg_right (he_neg_le (2 * n) (by linarith)) (Real.exp_pos _).le
    calc _ ≤ (Real.exp (-(3 : ℝ) * (n : ℝ)) * (1 / 2 : ℝ)) *
            ∑ j ∈ Finset.range (s₁ + 1 - (s₀ + 1)), (1 / 2 : ℝ) ^ j := by
            rw [← sum_Icc_shift (s₀ + 1) s₁ (fun j ↦ (1 / 2 : ℝ) ^ j), Finset.mul_sum]
            exact Finset.sum_le_sum hterm
      _ ≤ (Real.exp (-(3 : ℝ) * (n : ℝ)) * (1 / 2 : ℝ)) * (1 / (1 - 1 / 2)) :=
            mul_le_mul_of_nonneg_left (geom_sum_le_inv_one_sub (by norm_num) (by norm_num) _)
              (by positivity)
      _ = Real.exp (-(3 : ℝ) * (n : ℝ)) := by ring
      _ ≤ (1 / 2 : ℝ) * Real.exp (-(n : ℝ)) := he3n
  linarith

/-- **Proposition `prop:Estimation_correlation_term` (pair form)** (`main.tex:1058-1064`,
`main.tex:1147-1295`): given a subspace `E ⊆ ℝ^d`, a 1-homogeneous symmetric proxy `σHat : ℝ^d → ℝ`
satisfying `(1/2) σ(u) ≤ σHat(u) ≤ (3/2) σ(u)` on `E`, and sample-size regime `1 ≤ n`,
`6 * Module.finrank ℝ E ≤ n`, `600 * n ≤ N`, under `SatisfiesL4L2Equiv μ κ`, with probability at
least `1 - exp (-n)` under `μ^N`, simultaneously for all `u ∈ E` and all `v ∈ subspaceUnitBall Eᗮ`:
```
|correlationPairEst E σHat n x u v - ⟪u, Σ v⟫|
  ≤ 39500 * κ^2 * marginalStd μ u *
      (√(opNorm Σ_{E^⊥}) * √(n / N) + √(Tr(Σ_{E^⊥}) / N)).
``` -/
theorem estimation_correlation_term_pair {d N n : ℕ} (hn : 1 ≤ n)
    {μ : Measure (EuclideanSpace ℝ (Fin d))} {κ : ℝ} (hL4 : SatisfiesL4L2Equiv μ κ)
    (E : Submodule ℝ (EuclideanSpace ℝ (Fin d)))
    (h6r : 6 * Module.finrank ℝ E ≤ n) (hN : 600 * n ≤ N)
    {σHat : EuclideanSpace ℝ (Fin d) → ℝ}
    (hhom : ∀ (c : ℝ) (u : EuclideanSpace ℝ (Fin d)), 0 ≤ c → u ∈ E → σHat (c • u) = c * σHat u)
    (hsym : ∀ u ∈ E, σHat (-u) = σHat u)
    (hlo : ∀ u ∈ E, (1 / 2 : ℝ) * marginalStd μ u ≤ σHat u)
    (hhi : ∀ u ∈ E, σHat u ≤ (3 / 2 : ℝ) * marginalStd μ u) :
    1 - Real.exp (-(n : ℝ)) ≤
      (Measure.pi fun _ : Fin N ↦ μ).real
        {x : Fin N → EuclideanSpace ℝ (Fin d) |
          ∀ u ∈ E, ∀ v ∈ subspaceUnitBall Eᗮ,
            |correlationPairEst E σHat n x u v - ⟪u, (TauCeti.covMatrix μ).toEuclideanLin v⟫| ≤
              39500 * κ ^ 2 * marginalStd μ u *
                (Real.sqrt (opNorm (projectedCovMatrix μ Eᗮ)) * Real.sqrt ((n : ℝ) / (N : ℝ)) +
                  Real.sqrt ((projectedCovMatrix μ Eᗮ).trace / (N : ℝ)))} := by
  classical
  have : IsProbabilityMeasure μ := hL4.1
  set P_N : Measure (Fin N → EuclideanSpace ℝ (Fin d)) := Measure.pi fun _ : Fin N ↦ μ
  set r : ℕ := Module.finrank ℝ E; set opE : ℝ := opNorm (projectedCovMatrix μ Eᗮ)
  set trE : ℝ := (projectedCovMatrix μ Eᗮ).trace
  set opR : ℝ := Real.sqrt opE * Real.sqrt ((n : ℝ) / (N : ℝ))
  set trR : ℝ := Real.sqrt (trE / (N : ℝ))
  have hop_nn : 0 ≤ opE := opNorm_nonneg _
  have htr_nn : 0 ≤ trE := projectedCovMatrix_trace_nonneg μ hL4.memLp_two Eᗮ
  have hN1 : 1 ≤ N := by omega
  have hN_pos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr (by omega)
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn
  by_cases hr0 : r = 0
  · have huniv : {x : Fin N → EuclideanSpace ℝ (Fin d) |
        ∀ u ∈ E, ∀ v ∈ subspaceUnitBall Eᗮ,
          |correlationPairEst E σHat n x u v - ⟪u, (TauCeti.covMatrix μ).toEuclideanLin v⟫| ≤
            39500 * κ ^ 2 * marginalStd μ u * (opR + trR)} = Set.univ := by
      ext x; simp only [Set.mem_ofPred_eq, Set.mem_univ, iff_true]; intro u hu v _
      have hu0 : u = 0 := by have hbot := Submodule.finrank_eq_zero.mp hr0; rwa [hbot] at hu
      rw [hu0, correlationPairEst_def, dite_eq_left_of_eq_true (eq_true hN1)]
      dsimp only
      rw [ite_eq_left_of_eq_true _ _ (eq_true (Or.inl hr0)), inner_zero_left, sub_zero, abs_zero]
      exact mul_nonneg (mul_nonneg (by positivity) (marginalStd_nonneg μ 0)) (by positivity)
    rw [huniv, probReal_univ]; linarith [Real.exp_pos (-(n : ℝ))]
  have hr : 1 ≤ r := Nat.one_le_iff_ne_zero.mpr hr0
  set s₀ : ℕ := chainStartLevel r; set s₁ : ℕ := chainStopLevel N n
  obtain ⟨hs₀_lo, hs₀_hi⟩ := chainStartLevel_bounds hr
  have hs₀_lo' : 3 * r ≤ 2 ^ s₀ := hs₀_lo; have hs₀_hi' : 2 ^ s₀ < 6 * r := hs₀_hi
  have hs₀_lt_n : 2 ^ s₀ < n := by omega
  have hs₀_le_s₁ : s₀ ≤ s₁ :=
    Nat.le_findGreatest (P := fun s ↦ 300 * (n + 2 ^ s) ≤ N)
      ((Nat.lt_two_pow_self.le).trans (by omega)) (by omega)
  have hs₁_cond : 300 * (n + 2 ^ s₁) ≤ N :=
    Nat.findGreatest_spec (P := fun s ↦ 300 * (n + 2 ^ s) ≤ N) (Nat.zero_le N) (by omega)
  have hn0_eq : baseBlocks N n = 300 * n := by rw [baseBlocks_def]; omega
  have hns_eq : ∀ s ∈ Finset.Icc (s₀ + 1) s₁, chainBlocks N n s = 300 * (n + 2 ^ s) := fun s hs ↦ by
    have hpow : 2 ^ s ≤ 2 ^ s₁ :=
      Nat.pow_le_pow_right (by norm_num : 1 ≤ 2) (Finset.mem_Icc.mp hs).2
    have h1 : 300 * (n + 2 ^ s) ≤ N :=
      (Nat.mul_le_mul_left 300 (Nat.add_le_add_left hpow n)).trans hs₁_cond
    have hpos : 1 ≤ 300 * (n + 2 ^ s) :=
      (by norm_num : 1 ≤ 300).trans (Nat.le_mul_of_pos_right 300 (Nat.add_pos_left hn _))
    rw [chainBlocks_def, max_eq_right hpos, min_eq_right h1]
  let baseIdx : Finset (ℕ × EuclideanSpace ℝ (Fin d)) :=
    (dataDependentNet E σHat s₀).image fun z ↦ (0, z)
  let linkIdx (s : ℕ) : Finset (ℕ × EuclideanSpace ℝ (Fin d)) :=
    (dataDependentNet E σHat s ×ˢ dataDependentNet E σHat (s - 1)).image fun p ↦ (s, p.1 - p.2)
  let allIdx : Finset (ℕ × EuclideanSpace ℝ (Fin d)) :=
    baseIdx ∪ (Finset.Icc (s₀ + 1) s₁).biUnion linkIdx
  let blockOf (q : ℕ × EuclideanSpace ℝ (Fin d)) : ℕ :=
    if q.1 = 0 then baseBlocks N n else chainBlocks N n q.1
  have hblock_pos : ∀ q, 1 ≤ blockOf q := fun q ↦ by
    dsimp only [blockOf]; split_ifs <;> [rw [baseBlocks_def]; rw [chainBlocks_def]] <;> omega
  have hblock_leN : ∀ q, blockOf q ≤ N := fun q ↦ by
    dsimp only [blockOf]; split_ifs <;> [rw [baseBlocks_def]; rw [chainBlocks_def]] <;>
      exact Nat.min_le_left _ _
  have hblock_nz : ∀ q, NeZero (blockOf q) := fun q ↦ ⟨by have := hblock_pos q; omega⟩
  let linkGood (q : ℕ × EuclideanSpace ℝ (Fin d)) : Set (Fin N → EuclideanSpace ℝ (Fin d)) :=
    {x | ∀ θ ∈ subspaceUnitBall Eᗮ,
      |@momFuncEst _ N (blockOf q) (N / blockOf q) (hblock_nz q)
          (Nat.mul_div_le N (blockOf q)) x (corrFunc q.2 θ) -
          ⟪q.2, (TauCeti.covMatrix μ).toEuclideanLin θ⟫| ≤
        κ ^ 2 * marginalStd μ q.2 *
          (7 * Real.sqrt opE * Real.sqrt ((blockOf q : ℝ) / (N : ℝ)) + 2897 * trR)}
  let linkFail (q : ℕ × EuclideanSpace ℝ (Fin d)) : ℝ :=
    Real.exp (-(1 / 100 : ℝ) * (blockOf q : ℝ))
  have hlink_meas : ∀ q ∈ allIdx, MeasurableSet (linkGood q) := fun q _ ↦ by
    have : NeZero (blockOf q) := hblock_nz q
    have : NeZero (N / blockOf q) :=
      ⟨(Nat.div_pos (hblock_leN q) (Nat.pos_of_ne_zero (NeZero.ne _))).ne'⟩
    have heq : linkGood q = ⋂ θ ∈ subspaceUnitBall Eᗮ,
        {x : Fin N → EuclideanSpace ℝ (Fin d) |
          |momFuncEst (Nat.mul_div_le N (blockOf q)) x (corrFunc q.2 θ) -
              ⟪q.2, (TauCeti.covMatrix μ).toEuclideanLin θ⟫| ≤
            κ ^ 2 * marginalStd μ q.2 *
              (7 * Real.sqrt opE * Real.sqrt ((blockOf q : ℝ) / (N : ℝ)) + 2897 * trR)} := by
      ext x; simp [linkGood]
    rw [heq]
    exact (isClosed_biInter fun θ _ ↦ isClosed_le
      ((continuous_momFuncEst_corrFunc (Nat.mul_div_le N (blockOf q)) q.2 θ).sub
        continuous_const).abs continuous_const).measurableSet
  have hG_prob := probReal_iInter_ge_one_sub_sum allIdx linkGood linkFail hlink_meas fun q _ ↦ by
    have : NeZero (blockOf q) := hblock_nz q
    exact estimate_correlation_fixed_z (n := blockOf q) (hblock_leN q) hL4 E q.2
  have hfail_le : ∑ q ∈ allIdx, linkFail q ≤ Real.exp (-(n : ℝ)) := by
    have hnn : ∀ q, 0 ≤ linkFail q := fun _ ↦ (Real.exp_pos _).le
    have h_union : ∑ q ∈ allIdx, linkFail q ≤
        (∑ q ∈ baseIdx, linkFail q) +
          ∑ q ∈ (Finset.Icc (s₀ + 1) s₁).biUnion linkIdx, linkFail q := by
      have h := Finset.sum_union_inter (s₁ := baseIdx)
        (s₂ := (Finset.Icc (s₀ + 1) s₁).biUnion linkIdx) (f := linkFail)
      have hpos : 0 ≤ ∑ q ∈ baseIdx ∩ (Finset.Icc (s₀ + 1) s₁).biUnion linkIdx, linkFail q :=
        Finset.sum_nonneg fun q _ ↦ hnn q
      linarith
    have hbase_sum : ∑ q ∈ baseIdx, linkFail q ≤
        ((2 ^ (2 ^ s₀) : ℕ) : ℝ) * Real.exp (-(1 / 100 : ℝ) * (300 * n : ℕ)) := by
      rw [Finset.sum_congr rfl (g := fun _ ↦ Real.exp (-(1 / 100 : ℝ) * (300 * n : ℕ))) fun q hq ↦
          by obtain ⟨z, _, rfl⟩ := Finset.mem_image.mp hq; simp [linkFail, blockOf, hn0_eq],
        Finset.sum_const, nsmul_eq_mul]
      exact mul_le_mul_of_nonneg_right
        (by exact_mod_cast Finset.card_image_le.trans (dataDependentNet_card_le E σHat s₀))
        (Real.exp_pos _).le
    have hlink_sum : ∀ s ∈ Finset.Icc (s₀ + 1) s₁, ∑ q ∈ linkIdx s, linkFail q ≤
        (((2 ^ (2 ^ s) : ℕ) * (2 ^ (2 ^ (s - 1)) : ℕ) : ℕ) : ℝ) *
          Real.exp (-(1 / 100 : ℝ) * (300 * (n + 2 ^ s) : ℕ)) := fun s hs ↦ by
      have hs_ne : s ≠ 0 := by have := (Finset.mem_Icc.mp hs).1; omega
      rw [Finset.sum_congr rfl (g := fun _ ↦ Real.exp (-(1 / 100 : ℝ) * (300 * (n + 2 ^ s) : ℕ)))
          fun q hq ↦ by obtain ⟨p, _, rfl⟩ := Finset.mem_image.mp hq
                        simp [linkFail, blockOf, hs_ne, hns_eq s hs],
        Finset.sum_const, nsmul_eq_mul]
      have hcard : (linkIdx s).card ≤ 2 ^ (2 ^ s) * 2 ^ (2 ^ (s - 1)) :=
        Finset.card_image_le.trans <| by
          rw [Finset.card_product]
          exact Nat.mul_le_mul (dataDependentNet_card_le E σHat s)
            (dataDependentNet_card_le E σHat (s - 1))
      exact mul_le_mul_of_nonneg_right (by exact_mod_cast hcard) (Real.exp_pos _).le
    exact ((h_union.trans (add_le_add_right (sum_biUnion_le_of_nonneg _ _ hnn) _)).trans
      (add_le_add hbase_sum (Finset.sum_le_sum hlink_sum))).trans
      (chain_union_prob_le_exp_neg hn hs₀_lt_n)
  have hsub : (⋂ q ∈ allIdx, linkGood q) ⊆
      {x : Fin N → EuclideanSpace ℝ (Fin d) |
        ∀ u ∈ E, ∀ v ∈ subspaceUnitBall Eᗮ,
          |correlationPairEst E σHat n x u v - ⟪u, (TauCeti.covMatrix μ).toEuclideanLin v⟫| ≤
            39500 * κ ^ 2 * marginalStd μ u * (opR + trR)} := by
    intro x hx u hu v hv
    have hx' : ∀ q ∈ allIdx, x ∈ linkGood q := fun q hq ↦ (Set.mem_iInter₂.mp hx) q hq
    by_cases hσu0 : marginalStd μ u = 0
    · have hσHat0 : σHat u = 0 := by
        have h1 := hlo u hu; have h2 := hhi u hu; rw [hσu0, mul_zero] at h1 h2; linarith
      have hcov0 : ⟪u, (TauCeti.covMatrix μ).toEuclideanLin v⟫ = 0 := by
        have hcs := abs_inner_covMatrix_le_marginalStd hL4.memLp_two hL4.2.2.1 u v
        rw [hσu0, zero_mul] at hcs; exact abs_nonpos_iff.mp hcs
      rw [correlationPairEst_def, dite_eq_left_of_eq_true (eq_true hN1)]; dsimp only
      rw [ite_eq_left_of_eq_true _ _ (eq_true (Or.inr hσHat0.le)),
        hcov0, sub_zero, abs_zero, hσu0, mul_zero, zero_mul]
    have hσu_pos : 0 < marginalStd μ u := lt_of_le_of_ne (marginalStd_nonneg μ u) (Ne.symm hσu0)
    have hκ_ge1 : 1 ≤ κ := one_le_of_satisfiesL4L2Equiv hL4 (by rw [← marginalStd_sq]; positivity)
    have hσHat_pos : 0 < σHat u := lt_of_lt_of_le (by positivity) (hlo u hu)
    set w : EuclideanSpace ℝ (Fin d) := (σHat u)⁻¹ • u; let pr := dataDependentProj E σHat
    have hw_ball : w ∈ proxyUnitBall E σHat := ⟨E.smul_mem _ hu, by
      rw [hhom (σHat u)⁻¹ u (inv_nonneg.mpr hσHat_pos.le) hu, inv_mul_cancel₀ hσHat_pos.ne']⟩
    obtain ⟨hπ0_le2, _, hsum_step, hsum_wstep, htrunc⟩ :=
      chaining_on_l2_unit_sphere hL4.memLp_two hL4.2.2.1 hr hlo hhi hsym
        hs₀_lo' hs₀_hi' hs₀_le_s₁ hw_ball
    have htele : ⟪w, (TauCeti.covMatrix μ).toEuclideanLin v⟫ =
        ⟪pr s₀ w, (TauCeti.covMatrix μ).toEuclideanLin v⟫ +
        (∑ s ∈ Finset.Icc (s₀ + 1) s₁,
          ⟪pr s w - pr (s - 1) w, (TauCeti.covMatrix μ).toEuclideanLin v⟫) +
        ⟪w - pr s₁ w, (TauCeti.covMatrix μ).toEuclideanLin v⟫ := by
      rw [Finset.sum_congr rfl fun s _ ↦ inner_sub_left (pr s w) (pr (s - 1) w) _,
        sum_Icc_sub_prev s₀ s₁ hs₀_le_s₁
          (fun s ↦ ⟪pr s w, (TauCeti.covMatrix μ).toEuclideanLin v⟫), inner_sub_left]; ring
    have hnet_ne : ∀ s, s₀ ≤ s → (dataDependentNet E σHat s).Nonempty := fun s hs ↦
      (talagrand_mm_truncated_repaired hL4.memLp_two hL4.2.2.1 hr hlo hhi hsym
        (hs₀_lo'.trans (Nat.pow_le_pow_right (by norm_num) hs))).2.1
    have hsqrt300 : Real.sqrt 300 ≤ 18 := by rw [Real.sqrt_le_left (by norm_num)]; norm_num
    let B_est : ℝ := @momFuncEst _ N (baseBlocks N n) (N / baseBlocks N n) (baseBlocks_neZero hN1)
      (Nat.mul_div_le N (baseBlocks N n)) x (corrFunc (pr s₀ w) v)
    let B_tru : ℝ := ⟪pr s₀ w, (TauCeti.covMatrix μ).toEuclideanLin v⟫
    let linkEst (s : ℕ) : ℝ :=
      @momFuncEst _ N (chainBlocks N n s) (N / chainBlocks N n s) (chainBlocks_neZero hN1)
        (Nat.mul_div_le N (chainBlocks N n s)) x (corrFunc (pr s w - pr (s - 1) w) v)
    let linkTru (s : ℕ) : ℝ := ⟪pr s w - pr (s - 1) w, (TauCeti.covMatrix μ).toEuclideanLin v⟫
    have hbase_err : |B_est - B_tru| ≤ κ ^ 2 * (252 * opR + 5794 * trR) := by
      have h1 := hx' _ (Finset.mem_union_left _
        (Finset.mem_image_of_mem _ (dataDependentProj_mem (hnet_ne s₀ le_rfl) w))) v hv
      dsimp only [linkGood, blockOf] at h1; simp only [ite_true] at h1
      have h1' : |B_est - B_tru| ≤ κ ^ 2 * marginalStd μ (pr s₀ w) *
          (7 * Real.sqrt opE * Real.sqrt ((300 * n : ℝ) / (N : ℝ)) + 2897 * trR) := by
        simpa [B_est, B_tru, hn0_eq] using h1
      have h300 : Real.sqrt ((300 * n : ℝ) / (N : ℝ)) ≤ 18 * Real.sqrt ((n : ℝ) / (N : ℝ)) := by
        rw [mul_div_assoc, Real.sqrt_mul (by norm_num)]
        exact mul_le_mul_of_nonneg_right hsqrt300 (Real.sqrt_nonneg _)
      exact (h1'.trans (by gcongr : _ ≤ κ ^ 2 * 2 *
        (7 * Real.sqrt opE * (18 * Real.sqrt ((n : ℝ) / (N : ℝ))) + 2897 * trR))).trans_eq
        (by dsimp only [opR]; ring)
    have hsqrt_split : ∀ s : ℕ, Real.sqrt ((300 * (n + 2 ^ s) : ℝ) / (N : ℝ)) ≤
        18 * (Real.sqrt ((n : ℝ) / (N : ℝ)) + (2 : ℝ) ^ ((s : ℝ) / 2) / Real.sqrt (N : ℝ)) :=
      fun s ↦ by
        have h1 : Real.sqrt ((n : ℝ) + (2 ^ s : ℝ)) ≤
            Real.sqrt (n : ℝ) + (2 : ℝ) ^ ((s : ℝ) / 2) := by
          rw [show (2 : ℝ) ^ ((s : ℝ) / 2) = Real.sqrt ((2 : ℝ) ^ s) by
            rw [Real.sqrt_eq_rpow, ← Real.rpow_natCast, ← Real.rpow_mul (by norm_num)]; ring_nf]
          refine Real.sqrt_le_iff.mpr ⟨by positivity, ?_⟩
          rw [add_sq, Real.sq_sqrt hn_pos.le, Real.sq_sqrt (by positivity)]
          linarith [show 0 ≤ 2 * Real.sqrt (n : ℝ) * Real.sqrt ((2 : ℝ) ^ s) by positivity]
        calc Real.sqrt ((300 * (n + 2 ^ s) : ℝ) / (N : ℝ))
            = Real.sqrt 300 * (Real.sqrt ((n : ℝ) + (2 ^ s : ℝ)) / Real.sqrt (N : ℝ)) := by
              rw [Real.sqrt_div (by positivity), Real.sqrt_mul (by norm_num), mul_div_assoc]
          _ ≤ 18 * ((Real.sqrt (n : ℝ) + (2 : ℝ) ^ ((s : ℝ) / 2)) / Real.sqrt (N : ℝ)) := by gcongr
          _ = _ := by rw [add_div, ← Real.sqrt_div hn_pos.le]
    have hsum_links_err : ∑ s ∈ Finset.Icc (s₀ + 1) s₁, |linkEst s - linkTru s| ≤
        κ ^ 2 * (4410 * opR + 20279 * trR) := by
      have hterm_le : ∀ s ∈ Finset.Icc (s₀ + 1) s₁, |linkEst s - linkTru s| ≤
            κ ^ 2 * (126 * opR + 2897 * trR) * marginalStd μ (pr s w - pr (s - 1) w) +
            κ ^ 2 * (126 * Real.sqrt opE / Real.sqrt (N : ℝ)) *
              ((2 : ℝ) ^ ((s : ℝ) / 2) * marginalStd μ (pr s w - pr (s - 1) w)) := fun s hs ↦ by
        have hs' := Finset.mem_Icc.mp hs
        have h1 := hx' _ (Finset.mem_union_right _ (Finset.mem_biUnion.mpr ⟨s, hs,
          Finset.mem_image.mpr ⟨(pr s w, pr (s - 1) w), Finset.mem_product.mpr
            ⟨dataDependentProj_mem (hnet_ne s (by omega)) w,
             dataDependentProj_mem (hnet_ne (s - 1) (by omega)) w⟩, rfl⟩⟩)) v hv
        dsimp only [linkGood, blockOf] at h1; simp only [show s ≠ 0 by omega, ite_false] at h1
        have h1' : |linkEst s - linkTru s| ≤ κ ^ 2 * marginalStd μ (pr s w - pr (s - 1) w) *
            (7 * Real.sqrt opE * Real.sqrt ((300 * (n + 2 ^ s) : ℝ) / (N : ℝ)) +
              2897 * trR) := by simpa [linkEst, linkTru, hns_eq s hs] using h1
        have h2 := hsqrt_split s; have hΔ_nn := marginalStd_nonneg μ (pr s w - pr (s - 1) w)
        exact h1'.trans ((by gcongr : _ ≤ κ ^ 2 * marginalStd μ (pr s w - pr (s - 1) w) *
            (7 * Real.sqrt opE * (18 * (Real.sqrt ((n : ℝ) / (N : ℝ)) +
              (2 : ℝ) ^ ((s : ℝ) / 2) / Real.sqrt (N : ℝ))) + 2897 * trR)).trans_eq
          (by dsimp only [opR]; ring))
      have hr_le_n : Real.sqrt (r : ℝ) ≤ Real.sqrt (n : ℝ) :=
        Real.sqrt_le_sqrt (by exact_mod_cast (by omega : r ≤ n))
      have hsum_le : ∑ s ∈ Finset.Icc (s₀ + 1) s₁, |linkEst s - linkTru s| ≤
          κ ^ 2 * (126 * opR + 2897 * trR) * 7 +
            κ ^ 2 * (126 * Real.sqrt opE / Real.sqrt (N : ℝ)) * (28 * Real.sqrt (n : ℝ)) :=
        ((Finset.sum_le_sum hterm_le).trans_eq (by
          rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum])).trans
          (add_le_add (mul_le_mul_of_nonneg_left hsum_step (by positivity))
            (mul_le_mul_of_nonneg_left (hsum_wstep.trans (by gcongr)) (by positivity)))
      exact hsum_le.trans_eq (by dsimp only [opR]; rw [Real.sqrt_div hn_pos.le]; ring)
    have hrem_err : |⟪w - pr s₁ w, (TauCeti.covMatrix μ).toEuclideanLin v⟫| ≤ 56 * opR := by
      have hv_std : marginalStd μ v ≤ Real.sqrt opE := by
        rw [mem_subspaceUnitBall_iff] at hv; rw [marginalStd_def]
        exact Real.sqrt_le_sqrt <|
          (marginalVar_le_opNorm_projectedCovMatrix hL4.memLp_two hL4.2.2.1 hv.2).trans <|
            (mul_le_mul_of_nonneg_left (by nlinarith [hv.1, norm_nonneg v] : ‖v‖ ^ 2 ≤ 1)
              hop_nn).trans_eq (mul_one _)
      have hdec := truncation_decay_le_four_sqrt_div hn h6r hN hr
      exact ((abs_inner_covMatrix_le_marginalStd hL4.memLp_two hL4.2.2.1 _ _).trans
        ((mul_le_mul htrunc hv_std (marginalStd_nonneg μ v) (by positivity)).trans
          (by gcongr : (14 * (2 : ℝ) ^ (-((2 ^ s₁ : ℝ) / (r : ℝ)))) * Real.sqrt opE ≤
            (14 * (4 * Real.sqrt ((n : ℝ) / (N : ℝ)))) * Real.sqrt opE))).trans_eq
        (by dsimp only [opR]; ring)
    set S_est : ℝ := ∑ s ∈ Finset.Icc (s₀ + 1) s₁, linkEst s
    set S_tru : ℝ := ∑ s ∈ Finset.Icc (s₀ + 1) s₁, linkTru s
    set R_tru : ℝ := ⟪w - pr s₁ w, (TauCeti.covMatrix μ).toEuclideanLin v⟫
    have hS_diff : |S_est - S_tru| ≤ κ ^ 2 * (4410 * opR + 20279 * trR) := by
      dsimp only [S_est, S_tru]; rw [← Finset.sum_sub_distrib]
      exact (Finset.abs_sum_le_sum_abs _ _).trans hsum_links_err
    have hw_err : |B_est + S_est - ⟪w, (TauCeti.covMatrix μ).toEuclideanLin v⟫| ≤
        26300 * κ ^ 2 * (opR + trR) := by
      rw [htele]
      have htri : |B_est + S_est - (B_tru + S_tru + R_tru)| ≤
          |B_est - B_tru| + |S_est - S_tru| + |R_tru| := by
        rw [show B_est + S_est - (B_tru + S_tru + R_tru) =
          (B_est - B_tru) + (S_est - S_tru) + -R_tru by ring]
        refine (abs_add_le _ _).trans ?_
        rw [abs_neg]; linarith [abs_add_le (B_est - B_tru) (S_est - S_tru)]
      have hrem_κ : |R_tru| ≤ κ ^ 2 * (56 * opR) :=
        hrem_err.trans (le_mul_of_one_le_left (by positivity) (by nlinarith))
      have htot := htri.trans (add_le_add (add_le_add hbase_err hS_diff) hrem_κ)
      have hA_nn : 0 ≤ opR := by positivity
      have hB_nn : 0 ≤ trR := by positivity
      nlinarith [sq_nonneg κ]
    have hest_u : correlationPairEst E σHat n x u v = σHat u * (B_est + S_est) := by
      rw [correlationPairEst_def, dite_eq_left_of_eq_true (eq_true hN1)]; dsimp only
      rw [ite_eq_right_of_eq_false _ _ (eq_false (not_or.mpr ⟨hr0, not_le.mpr hσHat_pos⟩))]
    have hcov_u : ⟪u, (TauCeti.covMatrix μ).toEuclideanLin v⟫ =
        σHat u * ⟪w, (TauCeti.covMatrix μ).toEuclideanLin v⟫ := by
      conv_lhs => rw [show u = σHat u • w by
        dsimp only [w]; rw [smul_smul, mul_inv_cancel₀ hσHat_pos.ne', one_smul]]
      rw [inner_smul_left, conj_trivial]
    rw [hest_u, hcov_u, ← mul_sub, abs_mul, abs_of_pos hσHat_pos]
    have hmul := mul_le_mul (hhi u hu) hw_err (abs_nonneg _) (by positivity)
    linarith [show 0 ≤ κ ^ 2 * marginalStd μ u * (opR + trR) by positivity]
  exact (by linarith : 1 - Real.exp (-(n : ℝ)) ≤ 1 - ∑ q ∈ allIdx, linkFail q).trans
    (hG_prob.trans (measureReal_mono hsub (measure_ne_top P_N _)))

/-- **Proposition `prop:Estimation_correlation_term` (unit-sphere decomposition form)**
(`main.tex:1058-1064`): evaluating `correlationEst E σHat n x u` directly at `u ∈ unitSphere d`
estimates the cross-term `⟪P_E u, Σ (P_{E^⊥} u)⟫` uniformly over `S^{d-1}` with probability at
least `1 - exp (-n)`. -/
theorem estimation_correlation_term {d N n : ℕ} (hn : 1 ≤ n)
    {μ : Measure (EuclideanSpace ℝ (Fin d))} {κ : ℝ} (hL4 : SatisfiesL4L2Equiv μ κ)
    (E : Submodule ℝ (EuclideanSpace ℝ (Fin d)))
    (h6r : 6 * Module.finrank ℝ E ≤ n) (hN : 600 * n ≤ N)
    {σHat : EuclideanSpace ℝ (Fin d) → ℝ}
    (hhom : ∀ (c : ℝ) (u : EuclideanSpace ℝ (Fin d)), 0 ≤ c → u ∈ E → σHat (c • u) = c * σHat u)
    (hsym : ∀ u ∈ E, σHat (-u) = σHat u)
    (hlo : ∀ u ∈ E, (1 / 2 : ℝ) * marginalStd μ u ≤ σHat u)
    (hhi : ∀ u ∈ E, σHat u ≤ (3 / 2 : ℝ) * marginalStd μ u) :
    1 - Real.exp (-(n : ℝ)) ≤
      (Measure.pi fun _ : Fin N ↦ μ).real
        {x : Fin N → EuclideanSpace ℝ (Fin d) | ∀ u ∈ unitSphere d,
          |correlationEst E σHat n x u -
              ⟪E.starProjection u, (TauCeti.covMatrix μ).toEuclideanLin (Eᗮ.starProjection u)⟫| ≤
            39500 * κ ^ 2 * marginalStd μ (E.starProjection u) *
              (Real.sqrt (opNorm (projectedCovMatrix μ Eᗮ)) * Real.sqrt ((n : ℝ) / (N : ℝ)) +
                Real.sqrt ((projectedCovMatrix μ Eᗮ).trace / (N : ℝ)))} := by
  have : IsProbabilityMeasure μ := hL4.1
  refine (estimation_correlation_term_pair hn hL4 E h6r hN hhom hsym hlo hhi).trans
    (measureReal_mono (fun x hx u hu ↦ ?_) (measure_ne_top _ _))
  rw [correlationEst_def]
  exact hx (E.starProjection u) (E.starProjection_apply_mem u) (Eᗮ.starProjection u)
    (mem_subspaceUnitBall_iff.mpr
      ⟨(Eᗮ.norm_starProjection_apply_le u).trans (mem_unitSphere_iff.mp hu).le,
       Eᗮ.starProjection_apply_mem u⟩)

/-- **Proposition `prop:Estimation_correlation_term` (eigenvalue tail-sum form,
`main.tex:1060`)**: combining `estimation_correlation_term` with `trace_proj_cov_le` bounds the
correlation error in terms of `opNorm (projectedCovMatrix μ Eᗮ)` and
`tailEigenSum (TauCeti.covMatrix μ) (Module.finrank ℝ E + 1)`. -/
theorem estimation_correlation_term_tailEigenSum {d N n : ℕ} (hn : 1 ≤ n)
    {μ : Measure (EuclideanSpace ℝ (Fin d))} {κ : ℝ} (hL4 : SatisfiesL4L2Equiv μ κ)
    (E : Submodule ℝ (EuclideanSpace ℝ (Fin d)))
    (h6r : 6 * Module.finrank ℝ E ≤ n) (hN : 600 * n ≤ N)
    {σHat : EuclideanSpace ℝ (Fin d) → ℝ}
    (hhom : ∀ (c : ℝ) (u : EuclideanSpace ℝ (Fin d)), 0 ≤ c → u ∈ E → σHat (c • u) = c * σHat u)
    (hsym : ∀ u ∈ E, σHat (-u) = σHat u)
    (hlo : ∀ u ∈ E, (1 / 2 : ℝ) * marginalStd μ u ≤ σHat u)
    (hhi : ∀ u ∈ E, σHat u ≤ (3 / 2 : ℝ) * marginalStd μ u) :
    1 - Real.exp (-(n : ℝ)) ≤
      (Measure.pi fun _ : Fin N ↦ μ).real
        {x : Fin N → EuclideanSpace ℝ (Fin d) | ∀ u ∈ unitSphere d,
          |correlationEst E σHat n x u -
              ⟪E.starProjection u, (TauCeti.covMatrix μ).toEuclideanLin (Eᗮ.starProjection u)⟫| ≤
            79000 * κ ^ 2 * marginalStd μ (E.starProjection u) *
              (Real.sqrt (opNorm (projectedCovMatrix μ Eᗮ)) * Real.sqrt ((n : ℝ) / (N : ℝ)) +
                Real.sqrt (tailEigenSum (TauCeti.covMatrix μ) (Module.finrank ℝ E + 1) /
                  (N : ℝ)))} := by
  have : IsProbabilityMeasure μ := hL4.1
  have hN_pos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr (by omega)
  set opE := opNorm (projectedCovMatrix μ Eᗮ)
  set tailE := tailEigenSum (TauCeti.covMatrix μ) (Module.finrank ℝ E + 1)
  have htr_le : (projectedCovMatrix μ Eᗮ).trace ≤ (Module.finrank ℝ E : ℝ) * opE + tailE := by
    simpa [← projectedCovMatrix_def] using
      trace_proj_cov_le (TauCeti.posSemidef_covMatrix μ hL4.memLp_two) E (Module.finrank ℝ E)
  have hsqrt_tr : Real.sqrt ((projectedCovMatrix μ Eᗮ).trace / (N : ℝ)) ≤
      Real.sqrt opE * Real.sqrt ((n : ℝ) / (N : ℝ)) + Real.sqrt (tailE / (N : ℝ)) := by
    have hr_le_n : (Module.finrank ℝ E : ℝ) ≤ (n : ℝ) := by exact_mod_cast (by omega : _ ≤ n)
    have hop_nn : 0 ≤ opE := opNorm_nonneg _
    have htail_nn : 0 ≤ tailE :=
      tailEigenSum_nonneg (TauCeti.posSemidef_covMatrix μ hL4.memLp_two) _
    have h1 : (projectedCovMatrix μ Eᗮ).trace / (N : ℝ) ≤
        opE * ((n : ℝ) / (N : ℝ)) + tailE / (N : ℝ) := by
      have hdiv := (div_le_div_of_nonneg_right htr_le hN_pos.le).trans
        (by gcongr : ((Module.finrank ℝ E : ℝ) * opE + tailE) / (N : ℝ) ≤
          ((n : ℝ) * opE + tailE) / (N : ℝ))
      linarith [show ((n : ℝ) * opE + tailE) / (N : ℝ) =
        opE * ((n : ℝ) / (N : ℝ)) + tailE / (N : ℝ) by ring]
    refine (Real.sqrt_le_sqrt h1).trans (Real.sqrt_le_iff.mpr ⟨by positivity, ?_⟩)
    rw [add_sq, mul_pow, Real.sq_sqrt hop_nn, Real.sq_sqrt (by positivity),
      Real.sq_sqrt (by positivity)]
    linarith [show 0 ≤ 2 * (Real.sqrt opE * Real.sqrt ((n : ℝ) / (N : ℝ))) *
      Real.sqrt (tailE / (N : ℝ)) by positivity]
  refine (estimation_correlation_term hn hL4 E h6r hN hhom hsym hlo hhi).trans
    (measureReal_mono (fun x hx u hu ↦ ?_) (measure_ne_top _ _))
  have h3 := mul_le_mul_of_nonneg_left
    (by linarith [Real.sqrt_nonneg (tailE / (N : ℝ))] :
      Real.sqrt opE * Real.sqrt ((n : ℝ) / (N : ℝ)) +
          Real.sqrt ((projectedCovMatrix μ Eᗮ).trace / (N : ℝ)) ≤
        2 * (Real.sqrt opE * Real.sqrt ((n : ℝ) / (N : ℝ)) + Real.sqrt (tailE / (N : ℝ))))
    (mul_nonneg (by positivity : 0 ≤ 39500 * κ ^ 2) (marginalStd_nonneg μ (E.starProjection u)))
  linarith [hx u hu]

/-- Subspace correlation error constant
`39500 * κ^2 * (1 + √κ₄) * (√(2 * κ₄ / κE) + √(2 * κ₄ + 1))`
for Proposition `prop:Estimation_correlation_term` (`main.tex:1058-1062`). -/
@[expose]
noncomputable def correlationSubspaceConst (κ κ₄ κE : ℝ) : ℝ :=
  39500 * κ ^ 2 * (1 + Real.sqrt κ₄) *
    (Real.sqrt (2 * κ₄ / κE) + Real.sqrt (2 * κ₄ + 1))

lemma correlationSubspaceConst_def (κ κ₄ κE : ℝ) :
    correlationSubspaceConst κ κ₄ κE =
      39500 * κ ^ 2 * (1 + Real.sqrt κ₄) *
        (Real.sqrt (2 * κ₄ / κE) + Real.sqrt (2 * κ₄ + 1)) := rfl

/-- **Proposition `prop:Estimation_correlation_term`** (`main.tex:1058-1062`, subspace-event
form): given a subspace `E ⊆ ℝ^d` of dimension `r = Module.finrank ℝ E` satisfying
`κE * n ≤ r`, `6 * r ≤ n`, `600 * n ≤ N`, and the Lemma `lem:construction_E_Eperp` variance
bound `∀ u ∈ Eᗮ ∩ S^{d-1}, σ²(u) ≤ κ₄ λ_r`, together with an `L₂`-seminorm proxy `σHat` on `E`,
with probability at least `1 - exp (-n)` under `μ^N`, simultaneously for all `u ∈ S^{d-1}`,
```
|correlationEst E σHat n x u - ⟪P_E u, Σ (P_{E^⊥} u)⟫|
  ≤ correlationSubspaceConst κ κ₄ κE *
      (max (σ u) (√λ_r) * √(tailEigenSum Σ ((r + 1) / 2) / N)).
``` -/
theorem estimation_correlation_term_of_subspace {d N n : ℕ} (hn : 1 ≤ n)
    {μ : Measure (EuclideanSpace ℝ (Fin d))} {κ : ℝ} (hL4 : SatisfiesL4L2Equiv μ κ)
    (E : Submodule ℝ (EuclideanSpace ℝ (Fin d)))
    (h6r : 6 * Module.finrank ℝ E ≤ n) (hN : 600 * n ≤ N)
    {κ₄ κE : ℝ} (hκ₄ : 0 ≤ κ₄) (hκE : 0 < κE)
    (hr_ge : κE * (n : ℝ) ≤ (Module.finrank ℝ E : ℝ))
    (hE : ∀ u ∈ subspaceUnitSphere Eᗮ,
      marginalVar μ u ≤ κ₄ * orderedEigenvalue (TauCeti.covMatrix μ) (Module.finrank ℝ E))
    {σHat : EuclideanSpace ℝ (Fin d) → ℝ}
    (hhom : ∀ (c : ℝ) (u : EuclideanSpace ℝ (Fin d)), 0 ≤ c → u ∈ E → σHat (c • u) = c * σHat u)
    (hsym : ∀ u ∈ E, σHat (-u) = σHat u)
    (hlo : ∀ u ∈ E, (1 / 2 : ℝ) * marginalStd μ u ≤ σHat u)
    (hhi : ∀ u ∈ E, σHat u ≤ (3 / 2 : ℝ) * marginalStd μ u) :
    1 - Real.exp (-(n : ℝ)) ≤
      (Measure.pi fun _ : Fin N ↦ μ).real
        {x : Fin N → EuclideanSpace ℝ (Fin d) | ∀ u ∈ unitSphere d,
          |correlationEst E σHat n x u -
              ⟪E.starProjection u, (TauCeti.covMatrix μ).toEuclideanLin (Eᗮ.starProjection u)⟫| ≤
            correlationSubspaceConst κ κ₄ κE *
              (max (marginalStd μ u)
                  (Real.sqrt (orderedEigenvalue (TauCeti.covMatrix μ) (Module.finrank ℝ E))) *
                Real.sqrt (tailEigenSum (TauCeti.covMatrix μ)
                  ((Module.finrank ℝ E + 1) / 2) / (N : ℝ)))} := by
  have : IsProbabilityMeasure μ := hL4.1
  have hμ2 := hL4.memLp_two
  have hmean := hL4.2.2.1
  set Smat := TauCeti.covMatrix μ
  have hS_psd : Smat.PosSemidef := TauCeti.posSemidef_covMatrix μ hμ2
  set r : ℕ := Module.finrank ℝ E
  set lam_r : ℝ := orderedEigenvalue Smat r
  set tail_half : ℝ := tailEigenSum Smat ((r + 1) / 2)
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn
  have hr_pos_real : (0 : ℝ) < (r : ℝ) := lt_of_lt_of_le (mul_pos hκE hn_pos) hr_ge
  have hr1 : 1 ≤ r := Nat.cast_pos.mp hr_pos_real
  have hrd : r ≤ d := (Submodule.finrank_le E).trans (by simp)
  have hN_pos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr (by omega)
  have hlam_nn : 0 ≤ lam_r := orderedEigenvalue_nonneg hS_psd r
  have htail_nn : 0 ≤ tail_half := tailEigenSum_nonneg hS_psd _
  set Sperp : Matrix (Fin d) (Fin d) ℝ := projectedCovMatrix μ Eᗮ with hSperp
  have hSp_psd : Sperp.PosSemidef := projectedCovMatrix_posSemidef μ hμ2 Eᗮ
  have hq_perp : ∀ v : EuclideanSpace ℝ (Fin d),
      quadForm Sperp v = marginalVar μ (Eᗮ.starProjection v) := fun v ↦ by
    have hmul : ∀ (A B : Matrix (Fin d) (Fin d) ℝ) (w : EuclideanSpace ℝ (Fin d)),
        (A * B).toEuclideanLin w = A.toEuclideanLin (B.toEuclideanLin w) := fun A B w ↦ by
      simp only [← Matrix.coe_toEuclideanCLM_eq_toEuclideanLin, map_mul]; rfl
    rw [marginalVar_eq_quadForm_covMatrix hμ2 hmean, quadForm_def, quadForm_def, hSperp,
      projectedCovMatrix_def, hmul, hmul, orthProjMatrix_toEuclideanLin,
      orthProjMatrix_toEuclideanLin]
    exact (Eᗮ.starProjection_isSymmetric v (Smat.toEuclideanLin (Eᗮ.starProjection v))).symm
  have hvar_perp_le : ∀ v ∈ unitSphere d,
      marginalVar μ (Eᗮ.starProjection v) ≤ κ₄ * lam_r := fun v hv ↦ by
    set w : EuclideanSpace ℝ (Fin d) := Eᗮ.starProjection v
    by_cases hw : w = 0
    · rw [hw, marginalVar_def]
      simp only [inner_zero_right, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow,
        integral_zero]
      positivity
    have hwn : 0 < ‖w‖ := norm_pos_iff.mpr hw
    have hw_le1 : ‖w‖ ≤ 1 := (Eᗮ.norm_starProjection_apply_le v).trans (mem_unitSphere_iff.mp hv).le
    set w' : EuclideanSpace ℝ (Fin d) := ‖w‖⁻¹ • w
    have hw'_sph : w' ∈ subspaceUnitSphere Eᗮ := mem_subspaceUnitSphere_iff.mpr
      ⟨by rw [norm_smul, norm_inv, norm_norm, inv_mul_cancel₀ hwn.ne'],
       Eᗮ.smul_mem _ (Eᗮ.starProjection_apply_mem v)⟩
    have hmv : marginalVar μ w = ‖w‖ ^ 2 * marginalVar μ w' := by
      conv_lhs => rw [show w = ‖w‖ • w' by simp [w', smul_smul, mul_inv_cancel₀ hwn.ne']]
      simp only [marginalVar_def, inner_smul_right, mul_pow, integral_const_mul]
    rw [hmv]
    have hwn_sq : ‖w‖ ^ 2 ≤ 1 := by simpa using pow_le_pow_left₀ (norm_nonneg w) hw_le1 2
    calc ‖w‖ ^ 2 * marginalVar μ w' ≤ 1 * (κ₄ * lam_r) :=
          mul_le_mul hwn_sq (hE w' hw'_sph) (marginalVar_nonneg _ _) zero_le_one
      _ = κ₄ * lam_r := one_mul _
  have hop_perp_le : opNorm Sperp ≤ κ₄ * lam_r := by
    refine opNorm_le_of_forall_quadForm hSp_psd.isHermitian (by positivity) fun v hv ↦ ?_
    rw [abs_of_nonneg (quadForm_nonneg_of_posSemidef hSp_psd v), hq_perp v]
    exact hvar_perp_le v hv
  have hr_lam : (r : ℝ) * lam_r ≤ 2 * tail_half :=
    mul_orderedEigenvalue_le_two_mul_tailEigenSum hS_psd hr1 hrd
  have htr_le : Sperp.trace ≤ (2 * κ₄ + 1) * tail_half := by
    have h1 : Sperp.trace ≤ (r : ℝ) * opNorm Sperp + tailEigenSum Smat (r + 1) := by
      simpa only [Sperp, projectedCovMatrix_def] using trace_proj_cov_le hS_psd E r
    have h2 : (r : ℝ) * opNorm Sperp ≤ 2 * κ₄ * tail_half := by
      calc (r : ℝ) * opNorm Sperp ≤ (r : ℝ) * (κ₄ * lam_r) :=
            mul_le_mul_of_nonneg_left hop_perp_le (Nat.cast_nonneg r)
        _ = κ₄ * ((r : ℝ) * lam_r) := by ring
        _ ≤ κ₄ * (2 * tail_half) := mul_le_mul_of_nonneg_left hr_lam hκ₄
        _ = 2 * κ₄ * tail_half := by ring
    have h3 : tailEigenSum Smat (r + 1) ≤ tail_half :=
      tailEigenSum_antitone hS_psd (by omega : (r + 1) / 2 ≤ r + 1)
    linarith
  have hn_op_le : (n : ℝ) * opNorm Sperp ≤ (2 * κ₄ / κE) * tail_half := by
    have hn_le_r : (n : ℝ) ≤ (r : ℝ) / κE := (le_div_iff₀' hκE).mpr hr_ge
    calc (n : ℝ) * opNorm Sperp ≤ ((r : ℝ) / κE) * (κ₄ * lam_r) :=
          mul_le_mul hn_le_r hop_perp_le (opNorm_nonneg _) (by positivity)
      _ = (κ₄ / κE) * ((r : ℝ) * lam_r) := by ring
      _ ≤ (κ₄ / κE) * (2 * tail_half) := mul_le_mul_of_nonneg_left hr_lam (by positivity)
      _ = (2 * κ₄ / κE) * tail_half := by ring
  have hrate_le :
      Real.sqrt (opNorm Sperp) * Real.sqrt ((n : ℝ) / (N : ℝ)) +
          Real.sqrt (Sperp.trace / (N : ℝ)) ≤
        (Real.sqrt (2 * κ₄ / κE) + Real.sqrt (2 * κ₄ + 1)) *
          Real.sqrt (tail_half / (N : ℝ)) := by
    have h1 : Real.sqrt (opNorm Sperp) * Real.sqrt ((n : ℝ) / (N : ℝ)) ≤
        Real.sqrt (2 * κ₄ / κE) * Real.sqrt (tail_half / (N : ℝ)) := by
      rw [← Real.sqrt_mul (opNorm_nonneg _), ← Real.sqrt_mul (by positivity)]
      refine Real.sqrt_le_sqrt ?_
      calc opNorm Sperp * ((n : ℝ) / (N : ℝ)) = ((n : ℝ) * opNorm Sperp) / (N : ℝ) := by ring
        _ ≤ ((2 * κ₄ / κE) * tail_half) / (N : ℝ) :=
            div_le_div_of_nonneg_right hn_op_le hN_pos.le
        _ = (2 * κ₄ / κE) * (tail_half / (N : ℝ)) := by ring
    have h2 : Real.sqrt (Sperp.trace / (N : ℝ)) ≤
        Real.sqrt (2 * κ₄ + 1) * Real.sqrt (tail_half / (N : ℝ)) := by
      rw [← Real.sqrt_mul (by positivity)]
      refine Real.sqrt_le_sqrt ?_
      calc Sperp.trace / (N : ℝ) ≤ ((2 * κ₄ + 1) * tail_half) / (N : ℝ) :=
            div_le_div_of_nonneg_right htr_le hN_pos.le
        _ = (2 * κ₄ + 1) * (tail_half / (N : ℝ)) := by ring
    linarith
  refine (estimation_correlation_term hn hL4 E h6r hN hhom hsym hlo hhi).trans
    (measureReal_mono (fun x hx u hu ↦ ?_) (measure_ne_top _ _))
  have hxu := hx u hu
  have hσ_Ep : marginalStd μ (Eᗮ.starProjection u) ≤ Real.sqrt κ₄ * Real.sqrt lam_r := by
    rw [marginalStd_def, ← Real.sqrt_mul hκ₄]
    exact Real.sqrt_le_sqrt (hvar_perp_le u hu)
  have hσ_PE : marginalStd μ (E.starProjection u) ≤
      (1 + Real.sqrt κ₄) * max (marginalStd μ u) (Real.sqrt lam_r) := by
    have hsub : E.starProjection u = u + -(Eᗮ.starProjection u) :=
      eq_sub_of_add_eq (Submodule.starProjection_add_starProjection_orthogonal (K := E) u)
    have hneg : marginalStd μ (-(Eᗮ.starProjection u)) = marginalStd μ (Eᗮ.starProjection u) := by
      simp only [marginalStd_def, marginalVar_def, inner_neg_right, neg_sq]
    have htri := marginalStd_add_le hμ2 hmean u (-(Eᗮ.starProjection u))
    rw [← hsub, hneg] at htri
    have h1 : marginalStd μ u ≤ max (marginalStd μ u) (Real.sqrt lam_r) := le_max_left _ _
    have h2 : Real.sqrt lam_r ≤ max (marginalStd μ u) (Real.sqrt lam_r) := le_max_right _ _
    have h4 : Real.sqrt κ₄ * Real.sqrt lam_r ≤
        Real.sqrt κ₄ * max (marginalStd μ u) (Real.sqrt lam_r) :=
      mul_le_mul_of_nonneg_left h2 (Real.sqrt_nonneg _)
    linarith [hσ_Ep]
  have hmul_bds :
      39500 * κ ^ 2 * marginalStd μ (E.starProjection u) *
          (Real.sqrt (opNorm Sperp) * Real.sqrt ((n : ℝ) / (N : ℝ)) +
            Real.sqrt (Sperp.trace / (N : ℝ))) ≤
        correlationSubspaceConst κ κ₄ κE *
          (max (marginalStd μ u) (Real.sqrt lam_r) * Real.sqrt (tail_half / (N : ℝ))) := by
    have h1 : 0 ≤ 39500 * κ ^ 2 := by positivity
    have h2 : 39500 * κ ^ 2 * marginalStd μ (E.starProjection u) ≤
        39500 * κ ^ 2 * ((1 + Real.sqrt κ₄) * max (marginalStd μ u) (Real.sqrt lam_r)) :=
      mul_le_mul_of_nonneg_left hσ_PE h1
    have h3 : 0 ≤ Real.sqrt (opNorm Sperp) * Real.sqrt ((n : ℝ) / (N : ℝ)) +
        Real.sqrt (Sperp.trace / (N : ℝ)) := by positivity
    have h4 : 0 ≤ 39500 * κ ^ 2 * ((1 + Real.sqrt κ₄) *
        max (marginalStd μ u) (Real.sqrt lam_r)) := by
      have : 0 ≤ max (marginalStd μ u) (Real.sqrt lam_r) :=
        le_trans (Real.sqrt_nonneg _) (le_max_right _ _)
      positivity
    calc _ ≤ 39500 * κ ^ 2 * ((1 + Real.sqrt κ₄) * max (marginalStd μ u) (Real.sqrt lam_r)) *
            ((Real.sqrt (2 * κ₄ / κE) + Real.sqrt (2 * κ₄ + 1)) *
              Real.sqrt (tail_half / (N : ℝ))) := mul_le_mul h2 hrate_le h3 h4
      _ = _ := by rw [correlationSubspaceConst_def]; ring
  exact hxu.trans hmul_bds

end CorrelationEstimator

end Papers.arxiv_2402_08288
