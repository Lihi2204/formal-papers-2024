module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Yingru Li, "Simple, unified analysis of
   Johnson-Lindenstrauss with applications", arXiv:2402.10232 (v1),
   https://arxiv.org/abs/2402.10232. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Probability.Concentration.JohnsonLindenstrauss
public import PaperLib.Probability.Concentration.SubGamma
public import PaperLib.Probability.Concentration.SubWeibullBernstein
public import PaperLib.Statistics.HighDimensional.SubgaussianProcess
public import TauCeti.Probability.Distributions.Uniform.Finite
public import TauCeti.Probability.Distributions.Uniform.Sphere.Basic

import Mathlib.Analysis.InnerProductSpace.PiL2

/-!
# Core Definitions and JL Constructions for `arXiv:2402.10232v1`

Foundational definitions for Yingru Li, *"Simple, unified analysis of Johnson-Lindenstrauss with
applications"* (`arXiv:2402.10232v1`):

1. **Geometry preservation and JL lemma criterion** (`eq:geometry-preserve`, `lem:djl`):
   `IsGeometryPreserving`.
2. **Sub-Gaussian scalar and vector parameterization** (`sections/intro.tex:69-70`):
   `IsSubgaussianK` (`HasSubgaussianMGF X (K ^ 2) P`) and `IsSubgaussianVecK`
   (`IsSubgaussianVec Z (K ^ 2) P`).
3. **Random projection constructions** (`sections/jl.tex:2-20, 223-236`):
   * Gaussian JL (`def:gaussian-jl`): `gaussianJLMatrixMeasure`.
   * Binary-coin JL (`def:binary-jl`): `binaryJLVec`, `binaryJLMatrixMeasure`.
   * $s$-Sparse JL (`def:sparse-jl`): `sparseSubsetLaw`, `sparseMaskVec`, `sparseJLColVec`,
     `sparseJLSpaceMeasure`, `sparseJLMatrixMeasure`.
   * Spherical JL (`def:sphere-jl`): `sphericalJLMatrixMeasure`.
   * Bernstein / sub-exponential sub-Gaussian JL (`def:bernstein`): `IsBernsteinJL` (literal source
     definition), `IsRepairedBernsteinJL` (unit expected squared norm + Bernstein moment bound),
     and `IsSubExponentialJL` (unit expected squared norm + two-sided sub-gamma MGF bound matching
     the sub-exponential composition remark at `sections/jl.tex:234-236`, uniformly subsuming
     Gaussian, spherical, binary-coin, and repaired Bernstein constructions with `m`-independent
     parameters).
4. **Squared-norm diagonal/off-diagonal decomposition** (`eq:decomposition`,
   `eq:decomposition-sparse`): `jlProjApply`, `vecQuadFormOffDiag`, and algebraic identities.

## Source correspondence

* `sections/intro.tex`: `\label{eq:geometry-preserve}`,
  `\label{lem:djl}`, lines 68–70.
* `sections/jl.tex`: `\label{def:gaussian-jl}`,
  `\label{def:binary-jl}`, `\label{def:sparse-jl}`, `\label{def:sphere-jl}`,
  `\label{def:bernstein}`, `\label{eq:decomposition}`, `\label{eq:decomposition-sparse}`.

## Formalization notes

* `def:bernstein` (`sections/jl.tex:223-229`) omits $\mathbb{E}\|\mathbf{z}_i\|^2 = 1$ and writes
  exponent $(k - 2) / 2$ for $k \ge 3$ (omitting $k = 2$). `IsBernsteinJL` captures the literal
  source definition; `IsRepairedBernsteinJL` and `IsSubExponentialJL` provide sharp repaired
  conditions yielding $m = O(\varepsilon^{-2} \log(1/\delta))$ (with `IsSubExponentialJL`
  capturing Gaussian, spherical, and binary-coin constructions uniformly with `m`-independent
  constants).
-/

public section

open MeasureTheory Set
open scoped ENNReal NNReal RealInnerProductSpace InnerProductSpace Finset
open scoped ProbabilityTheory

namespace Papers.arxiv_2402_10232

/-! ### 1. Geometry preservation, JL criterion, and K-sub-Gaussianity -/

section CorePredicates

/-- Linear projection action of an `m × n` real matrix `M` on `x : EuclideanSpace ℝ (Fin n)`. -/
@[expose]
noncomputable def jlProjApply {m n : ℕ} (M : Matrix (Fin m) (Fin n) ℝ)
    (x : EuclideanSpace ℝ (Fin n)) : EuclideanSpace ℝ (Fin m) :=
  WithLp.toLp 2 (fun k ↦ ∑ i : Fin n, M k i * x i)

/-- Definitional unfolding of `jlProjApply`. -/
lemma jlProjApply_def {m n : ℕ} (M : Matrix (Fin m) (Fin n) ℝ)
    (x : EuclideanSpace ℝ (Fin n)) :
    jlProjApply M x = WithLp.toLp 2 (fun k ↦ ∑ i : Fin n, M k i * x i) := rfl

/-- Coordinate evaluation of `jlProjApply`. -/
@[simp, grind =] lemma jlProjApply_apply {m n : ℕ} (M : Matrix (Fin m) (Fin n) ℝ)
    (x : EuclideanSpace ℝ (Fin n)) (k : Fin m) :
    jlProjApply M x k = ∑ i : Fin n, M k i * x i := rfl

/-- Zero vector maps to zero under `jlProjApply`. -/
@[simp] lemma jlProjApply_zero {m n : ℕ} (M : Matrix (Fin m) (Fin n) ℝ) :
    jlProjApply M 0 = 0 := by ext k; simp

/-- `jlProjApply` expressed via column vectors `col : Fin n → EuclideanSpace ℝ (Fin m)`. -/
lemma jlProjApply_eq_sum_col {m n : ℕ} (col : Fin n → EuclideanSpace ℝ (Fin m))
    (x : EuclideanSpace ℝ (Fin n)) :
    jlProjApply (Matrix.of fun k i ↦ col i k) x = ∑ i : Fin n, x i • col i := by
  ext k
  simp [jlProjApply_apply, mul_comm]

/-- A probability law `D` on `m × n` real matrices satisfies `(ε, δ)`-geometry preservation
(`eq:geometry-preserve`) if for every `x : EuclideanSpace ℝ (Fin n)`,
`D.real {M | (1 - ε) ‖x‖² ≤ ‖M x‖² ≤ (1 + ε) ‖x‖²} ≥ 1 - δ`. -/
@[expose]
def IsGeometryPreserving {m n : ℕ} (D : Measure (Matrix (Fin m) (Fin n) ℝ))
    (ε δ : ℝ) : Prop :=
  IsProbabilityMeasure D ∧
    ∀ x : EuclideanSpace ℝ (Fin n),
      1 - δ ≤ D.real {M | (1 - ε) * ‖x‖ ^ 2 ≤ ‖jlProjApply M x‖ ^ 2 ∧
        ‖jlProjApply M x‖ ^ 2 ≤ (1 + ε) * ‖x‖ ^ 2}

/-- Definitional unfolding of `IsGeometryPreserving`. -/
lemma isGeometryPreserving_def {m n : ℕ} (D : Measure (Matrix (Fin m) (Fin n) ℝ))
    (ε δ : ℝ) :
    IsGeometryPreserving D ε δ =
      (IsProbabilityMeasure D ∧
        ∀ x : EuclideanSpace ℝ (Fin n),
          1 - δ ≤ D.real {M | (1 - ε) * ‖x‖ ^ 2 ≤ ‖jlProjApply M x‖ ^ 2 ∧
            ‖jlProjApply M x‖ ^ 2 ≤ (1 + ε) * ‖x‖ ^ 2}) := rfl

/-- Equivalent failure-probability formulation of `IsGeometryPreserving`. -/
lemma isGeometryPreserving_iff_bad_le {m n : ℕ} (D : Measure (Matrix (Fin m) (Fin n) ℝ))
    (ε δ : ℝ) :
    IsGeometryPreserving D ε δ ↔
      IsProbabilityMeasure D ∧
        ∀ x : EuclideanSpace ℝ (Fin n),
          D.real {M | ‖jlProjApply M x‖ ^ 2 < (1 - ε) * ‖x‖ ^ 2 ∨
            (1 + ε) * ‖x‖ ^ 2 < ‖jlProjApply M x‖ ^ 2} ≤ δ := by
  rw [isGeometryPreserving_def]
  refine and_congr_right fun hprob ↦ forall_congr' fun x ↦ ?_
  have hmeas : MeasurableSet {M : Matrix (Fin m) (Fin n) ℝ |
      (1 - ε) * ‖x‖ ^ 2 ≤ ‖jlProjApply M x‖ ^ 2 ∧
        ‖jlProjApply M x‖ ^ 2 ≤ (1 + ε) * ‖x‖ ^ 2} := by
    have hfun : Continuous fun M : Matrix (Fin m) (Fin n) ℝ ↦ ‖jlProjApply M x‖ ^ 2 := by
      rw [show (fun M : Matrix (Fin m) (Fin n) ℝ ↦ ‖jlProjApply M x‖ ^ 2) =
          fun M ↦ ∑ k : Fin m, (∑ i : Fin n, M k i * x i) ^ 2 by
        funext M; rw [EuclideanSpace.norm_sq_eq]; simp [Real.norm_eq_abs, sq_abs]]
      fun_prop
    exact (isClosed_le continuous_const hfun).measurableSet.inter
      (isClosed_le hfun continuous_const).measurableSet
  have hcompl : {M : Matrix (Fin m) (Fin n) ℝ |
      ‖jlProjApply M x‖ ^ 2 < (1 - ε) * ‖x‖ ^ 2 ∨
        (1 + ε) * ‖x‖ ^ 2 < ‖jlProjApply M x‖ ^ 2} =
      {M : Matrix (Fin m) (Fin n) ℝ |
        (1 - ε) * ‖x‖ ^ 2 ≤ ‖jlProjApply M x‖ ^ 2 ∧
          ‖jlProjApply M x‖ ^ 2 ≤ (1 + ε) * ‖x‖ ^ 2}ᶜ := by
    ext M
    simp only [Set.mem_ofPred_eq, Set.mem_compl_iff, not_and, not_le]
    constructor
    · rintro (h1 | h2) hle
      · linarith
      · exact h2
    · intro h
      rcases lt_or_ge (‖jlProjApply M x‖ ^ 2) ((1 - ε) * ‖x‖ ^ 2) with hlt | hge
      · exact Or.inl hlt
      · exact Or.inr (h hge)
  rw [hcompl, measureReal_compl hmeas, probReal_univ]
  constructor <;> intro h <;> linarith

/-- Equivalence via absolute deviation `ε * ‖x‖² ≤ |‖M x‖² - ‖x‖²|`. -/
lemma isGeometryPreserving_of_forall_abs_ge_le {m n : ℕ}
    {D : Measure (Matrix (Fin m) (Fin n) ℝ)} [IsProbabilityMeasure D] {ε δ : ℝ}
    (hbad : ∀ x : EuclideanSpace ℝ (Fin n),
      D.real {M | ε * ‖x‖ ^ 2 ≤ |‖jlProjApply M x‖ ^ 2 - ‖x‖ ^ 2|} ≤ δ) :
    IsGeometryPreserving D ε δ := by
  rw [isGeometryPreserving_iff_bad_le]
  refine ⟨inferInstance, fun x ↦ (measureReal_mono ?_ (measure_ne_top D _)).trans (hbad x)⟩
  intro M hM
  simp only [Set.mem_ofPred_eq] at hM ⊢
  rcases hM with hlt | hgt
  · exact le_abs.mpr (Or.inr (by linarith))
  · exact le_abs.mpr (Or.inl (by linarith))

/-- Scalar `K`-sub-Gaussianity (`sections/intro.tex:69`): `𝔼[exp (λ X)] ≤ exp (λ² K² / 2)` for
all `λ : ℝ`, packaged via Mathlib's `HasSubgaussianMGF X (K ^ 2) μ`. -/
@[expose]
def IsSubgaussianK {Ω : Type*} [MeasurableSpace Ω] (X : Ω → ℝ) (K : ℝ≥0)
    (μ : Measure Ω := by volume_tac) : Prop :=
  ProbabilityTheory.HasSubgaussianMGF X (K ^ 2) μ

/-- Characterization of `IsSubgaussianK`. -/
@[simp, grind =] lemma isSubgaussianK_iff {Ω : Type*} [MeasurableSpace Ω] (X : Ω → ℝ) (K : ℝ≥0)
    (μ : Measure Ω) :
    IsSubgaussianK X K μ ↔ ProbabilityTheory.HasSubgaussianMGF X (K ^ 2) μ := Iff.rfl

/-- Vector `K`-sub-Gaussianity in `E` (`sections/intro.tex:70`): every unit-norm (equivalently
sphere) linear functional `⟪v, X⟫` is `K`-sub-Gaussian, i.e., `IsSubgaussianVec X (K ^ 2) μ`. -/
@[expose]
def IsSubgaussianVecK {Ω E : Type*} [MeasurableSpace Ω] [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] (X : Ω → E) (K : ℝ≥0) (μ : Measure Ω := by volume_tac) : Prop :=
  ProbabilityTheory.IsSubgaussianVec X (K ^ 2) μ

/-- Characterization of `IsSubgaussianVecK` via `‖v‖ = 1` projections (when `μ` is zero or a
probability measure). -/
lemma isSubgaussianVecK_iff_forall_sphere {Ω E : Type*} [MeasurableSpace Ω]
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] (X : Ω → E) (K : ℝ≥0) (μ : Measure Ω)
    [IsZeroOrProbabilityMeasure μ] :
    IsSubgaussianVecK X K μ ↔
      ∀ v : E, ‖v‖ = 1 → IsSubgaussianK (fun ω ↦ ⟪v, X ω⟫_ℝ) K μ := by
  rw [IsSubgaussianVecK, ProbabilityTheory.isSubgaussianVec_iff_forall_norm_le_one]
  refine ⟨fun h v hv ↦ h v hv.le, fun h u hu ↦ ?_⟩
  by_cases hu0 : u = 0
  · subst hu0
    simpa [IsSubgaussianK] using
      (ProbabilityTheory.HasSubgaussianMGF.fun_zero (Ω := Ω) (μ := μ)).mono
        (by positivity : (0 : ℝ≥0) ≤ K ^ 2)
  · have hpos : 0 < ‖u‖ := norm_pos_iff.mpr hu0
    have hv : ‖‖u‖⁻¹ • u‖ = 1 := by
      rw [norm_smul, norm_inv, Real.norm_of_nonneg hpos.le, inv_mul_cancel₀ hpos.ne']
    have hK2 : NNReal.mk (‖u‖ ^ 2) (sq_nonneg ‖u‖) * (K ^ 2) ≤ K ^ 2 := by
      rw [← NNReal.coe_le_coe]
      push_cast
      have hsq1 : ‖u‖ ^ 2 ≤ 1 := by nlinarith [norm_nonneg u]
      exact mul_le_of_le_one_left (sq_nonneg _) hsq1
    exact ((h _ hv).const_mul ‖u‖ |>.mono hK2).congr (ae_of_all _ fun ω ↦ by
      dsimp only; rw [real_inner_smul_left, ← mul_assoc, mul_inv_cancel₀ hpos.ne', one_mul])

end CorePredicates

/-! ### 2. The Five JL Random Projection Constructions -/

section Constructions

/-- Scaled random vector `(1 / √m) * ±1` in `EuclideanSpace ℝ (Fin m)` on `Fin m → Bool`
(`def:binary-jl`, `ex:unifcube`). -/
@[expose]
noncomputable def binaryJLVec (m : ℕ) (ω : Fin m → Bool) : EuclideanSpace ℝ (Fin m) :=
  (1 / Real.sqrt m) • ProbabilityTheory.rademacherEuclideanVec (Fin m) ω

/-- Definitional unfolding of `binaryJLVec`. -/
lemma binaryJLVec_def (m : ℕ) (ω : Fin m → Bool) :
    binaryJLVec m ω = (1 / Real.sqrt m) • ProbabilityTheory.rademacherEuclideanVec (Fin m) ω :=
  rfl

/-- Coordinate evaluation of `binaryJLVec`. -/
@[simp, grind =] lemma binaryJLVec_apply (m : ℕ) (ω : Fin m → Bool) (k : Fin m) :
    binaryJLVec m ω k = (1 / Real.sqrt m) * if ω k then 1 else -1 := rfl

/-- Measurability of `binaryJLVec`. -/
lemma measurable_binaryJLVec (m : ℕ) : Measurable (binaryJLVec m) :=
  Measurable.of_discrete

/-- Every sample of `binaryJLVec m` for `m ≥ 1` has unit Euclidean norm. -/
@[simp] theorem norm_binaryJLVec {m : ℕ} (hm : 1 ≤ m) (ω : Fin m → Bool) :
    ‖binaryJLVec m ω‖ = 1 := by
  have hm0 : (0 : ℝ) < m := Nat.cast_pos.mpr hm
  rw [binaryJLVec_def, norm_smul, Real.norm_of_nonneg (by positivity),
    ProbabilityTheory.norm_rademacherEuclideanVec, Fintype.card_fin]
  exact one_div_mul_cancel (Real.sqrt_ne_zero'.mpr hm0)

/-- Matrix constructed from `n` column vectors `z : Fin n → EuclideanSpace ℝ (Fin m)`. -/
@[expose]
noncomputable def matrixOfColumns {m n : ℕ} (z : Fin n → EuclideanSpace ℝ (Fin m)) :
    Matrix (Fin m) (Fin n) ℝ :=
  Matrix.of fun k i ↦ z i k

/-- Entry evaluation of `matrixOfColumns`. -/
@[simp, grind =] lemma matrixOfColumns_apply {m n : ℕ}
    (z : Fin n → EuclideanSpace ℝ (Fin m)) (k : Fin m) (i : Fin n) :
    matrixOfColumns z k i = z i k := rfl

/-- Measurability of `matrixOfColumns` on `Fin n → EuclideanSpace ℝ (Fin m)`. -/
lemma measurable_matrixOfColumns (m n : ℕ) :
    Measurable (fun z : Fin n → EuclideanSpace ℝ (Fin m) ↦ matrixOfColumns z) :=
  Measurable.of_eval fun k ↦ Measurable.of_eval fun i ↦
    (PiLp.continuous_apply 2 (fun _ : Fin m ↦ ℝ) k).measurable.comp (measurable_pi_apply i)

/-- **Gaussian JL distribution** (`def:gaussian-jl`): independent columns
`z_i ~ N(0, (1 / m) I_m)` on `Matrix (Fin m) (Fin n) ℝ` (i.i.d. `N(0, 1 / m)` entries). -/
@[expose]
noncomputable def gaussianJLMatrixMeasure (m n : ℕ) : Measure (Matrix (Fin m) (Fin n) ℝ) :=
  (ProbabilityTheory.jlGaussianMatrixMeasure m n).map
    fun G k i ↦ (1 / Real.sqrt m) * G k i

/-- Definitional unfolding of `gaussianJLMatrixMeasure`. -/
lemma gaussianJLMatrixMeasure_def (m n : ℕ) :
    gaussianJLMatrixMeasure m n =
      (ProbabilityTheory.jlGaussianMatrixMeasure m n).map
        fun G k i ↦ (1 / Real.sqrt m) * G k i := rfl

/-- `gaussianJLMatrixMeasure m n` is a probability measure. -/
instance instIsProbabilityMeasureGaussianJLMatrixMeasure (m n : ℕ) :
    IsProbabilityMeasure (gaussianJLMatrixMeasure m n) := by
  rw [gaussianJLMatrixMeasure_def]
  have hmeas : Measurable (fun (G : Fin m → Fin n → ℝ) ↦
      Matrix.of fun (k : Fin m) (i : Fin n) ↦ (1 / Real.sqrt m) * G k i) :=
    Measurable.of_eval fun k ↦ Measurable.of_eval fun i ↦
      measurable_const.mul ((measurable_pi_apply i).comp (measurable_pi_apply k))
  exact (Measure.isProbabilityMeasure_map_iff hmeas.aemeasurable).2 inferInstance

/-- **Binary-coin JL distribution** (`def:binary-jl`): independent columns
`z_i ~ (1 / √m) * U({1, -1}^m)` on `Matrix (Fin m) (Fin n) ℝ`. -/
@[expose]
noncomputable def binaryJLMatrixMeasure (m n : ℕ) : Measure (Matrix (Fin m) (Fin n) ℝ) :=
  (Measure.pi fun _ : Fin n ↦ ProbabilityTheory.rademacherProductMeasure (Fin m)).map
    fun ω ↦ matrixOfColumns (fun i ↦ binaryJLVec m (ω i))

/-- Definitional unfolding of `binaryJLMatrixMeasure`. -/
lemma binaryJLMatrixMeasure_def (m n : ℕ) :
    binaryJLMatrixMeasure m n =
      (Measure.pi fun _ : Fin n ↦ ProbabilityTheory.rademacherProductMeasure (Fin m)).map
        fun ω ↦ matrixOfColumns (fun i ↦ binaryJLVec m (ω i)) := rfl

/-- `binaryJLMatrixMeasure m n` is a probability measure. -/
instance instIsProbabilityMeasureBinaryJLMatrixMeasure (m n : ℕ) :
    IsProbabilityMeasure (binaryJLMatrixMeasure m n) := by
  rw [binaryJLMatrixMeasure_def]
  exact (Measure.isProbabilityMeasure_map_iff (Measurable.of_discrete).aemeasurable).2 inferInstance

/-- **Spherical JL distribution** (`def:sphere-jl`): independent columns
`z_i ~ U(S^{m-1})` on `Matrix (Fin m) (Fin n) ℝ`. -/
@[expose]
noncomputable def sphericalJLMatrixMeasure (m n : ℕ) : Measure (Matrix (Fin m) (Fin n) ℝ) :=
  (Measure.pi fun _ : Fin n ↦
      TauCeti.Probability.uniformSphereMeasure (EuclideanSpace ℝ (Fin m))).map
    fun ω ↦ matrixOfColumns (fun i ↦ (ω i : EuclideanSpace ℝ (Fin m)))

/-- Definitional unfolding of `sphericalJLMatrixMeasure`. -/
lemma sphericalJLMatrixMeasure_def (m n : ℕ) :
    sphericalJLMatrixMeasure m n =
      (Measure.pi fun _ : Fin n ↦
          TauCeti.Probability.uniformSphereMeasure (EuclideanSpace ℝ (Fin m))).map
        fun ω ↦ matrixOfColumns (fun i ↦ (ω i : EuclideanSpace ℝ (Fin m))) := rfl

/-- `sphericalJLMatrixMeasure m n` is a probability measure for `m ≥ 1`. -/
instance instIsProbabilityMeasureSphericalJLMatrixMeasure (m n : ℕ) [NeZero m] :
    IsProbabilityMeasure (sphericalJLMatrixMeasure m n) := by
  rw [sphericalJLMatrixMeasure_def]
  have hmeas : Measurable (fun ω : Fin n → Metric.sphere (0 : EuclideanSpace ℝ (Fin m)) 1 ↦
      matrixOfColumns (fun i ↦ (ω i : EuclideanSpace ℝ (Fin m)))) :=
    (measurable_matrixOfColumns m n).comp
      (Measurable.of_eval fun i ↦ measurable_subtype_coe.comp (measurable_pi_apply i))
  exact (Measure.isProbabilityMeasure_map_iff hmeas.aemeasurable).2 inferInstance

/-- Uniform measure on `s`-element subsets of `Fin m` (`def:sparse-jl`). -/
@[expose]
noncomputable def sparseSubsetLaw (m s : ℕ) : Measure (Finset (Fin m)) :=
  ProbabilityTheory.uniformOn
    ((Finset.univ : Finset (Fin m)).powersetCard s : Set (Finset (Fin m)))

/-- Definitional unfolding of `sparseSubsetLaw`. -/
lemma sparseSubsetLaw_def (m s : ℕ) :
    sparseSubsetLaw m s =
      ProbabilityTheory.uniformOn
        ((Finset.univ : Finset (Fin m)).powersetCard s : Set (Finset (Fin m))) := rfl

/-- Indicator vector `η_S ∈ {0, 1}^m` of an `s`-subset `S ⊆ Fin m`. -/
@[expose]
def sparseMaskVec (m : ℕ) (S : Finset (Fin m)) (k : Fin m) : ℝ :=
  if k ∈ S then 1 else 0

/-- Evaluation of `sparseMaskVec`. -/
@[simp, grind =] lemma sparseMaskVec_apply (m : ℕ) (S : Finset (Fin m)) (k : Fin m) :
    sparseMaskVec m S k = if k ∈ S then 1 else 0 := rfl

/-- `sparseSubsetLaw m s` is a probability measure whenever `s ≤ m`. -/
lemma isProbabilityMeasure_sparseSubsetLaw {m s : ℕ} (hsm : s ≤ m) :
    IsProbabilityMeasure (sparseSubsetLaw m s) := by
  rw [sparseSubsetLaw_def]
  refine ProbabilityTheory.isProbabilityMeasure_uniformOn (Finset.finite_toSet _) ?_
  exact Finset.powersetCard_nonempty.mpr (by simpa using hsm)

/-- **Sparse JL column vector** (`def:sparse-jl`): `√(m / s) * (η ⊙ z)` where `η` is `s`-hot and
`z` is scaled binary-coin `(1 / √m) * (±1)^m`. -/
@[expose]
noncomputable def sparseJLColVec (m s : ℕ) (S : Finset (Fin m)) (ω : Fin m → Bool) :
    EuclideanSpace ℝ (Fin m) :=
  WithLp.toLp 2 fun k ↦
    Real.sqrt ((m : ℝ) / (s : ℝ)) * (sparseMaskVec m S k * binaryJLVec m ω k)

/-- Coordinate evaluation of `sparseJLColVec`. -/
@[simp, grind =] lemma sparseJLColVec_apply (m s : ℕ) (S : Finset (Fin m)) (ω : Fin m → Bool)
    (k : Fin m) :
    sparseJLColVec m s S ω k =
      Real.sqrt ((m : ℝ) / (s : ℝ)) * (sparseMaskVec m S k * binaryJLVec m ω k) := rfl

/-- Every `s`-sparse JL column with `1 ≤ s ≤ m` has deterministic Euclidean norm `1`. -/
@[simp] theorem norm_sparseJLColVec {m s : ℕ} (hs : 1 ≤ s) (hsm : s ≤ m) {S : Finset (Fin m)}
    (hS : #S = s) (ω : Fin m → Bool) :
    ‖sparseJLColVec m s S ω‖ = 1 := by
  have hm : 1 ≤ m := hs.trans hsm
  have hs0 : (0 : ℝ) < s := Nat.cast_pos.mpr hs
  have hm0 : (0 : ℝ) < m := Nat.cast_pos.mpr hm
  have hsq : ‖sparseJLColVec m s S ω‖ ^ 2 = 1 := by
    rw [EuclideanSpace.norm_sq_eq]
    have hterm : ∀ k : Fin m, ‖sparseJLColVec m s S ω k‖ ^ 2 =
        if k ∈ S then (s : ℝ)⁻¹ else 0 := fun k ↦ by
      rw [Real.norm_eq_abs, sq_abs, sparseJLColVec_apply, binaryJLVec_apply, mul_pow,
        Real.sq_sqrt (by positivity), sparseMaskVec_apply]
      have hrad : (if ω k then (1 : ℝ) else -1) ^ 2 = 1 := by cases ω k <;> norm_num
      by_cases hk : k ∈ S
      · simp only [hk, ↓reduceIte, one_mul, mul_pow, one_div, inv_pow, Real.sq_sqrt hm0.le, hrad,
          mul_one]
        field_simp [hs0.ne', hm0.ne']
      · simp [hk]
    simp_rw [hterm, Finset.sum_ite_mem, Finset.univ_inter, Finset.sum_const, nsmul_eq_mul, hS]
    exact mul_inv_cancel₀ hs0.ne'
  nlinarith [norm_nonneg (sparseJLColVec m s S ω)]

/-- Product probability space carrying independent `s`-hot masks `S_i` and binary-coin signs `ω_i`
for the `s`-sparse JL transform (`def:sparse-jl`). -/
@[expose]
noncomputable def sparseJLSpaceMeasure (m s n : ℕ) :
    Measure ((Fin n → Finset (Fin m)) × (Fin n → Fin m → Bool)) :=
  (Measure.pi fun _ : Fin n ↦ sparseSubsetLaw m s).prod
    (Measure.pi fun _ : Fin n ↦ ProbabilityTheory.rademacherProductMeasure (Fin m))

/-- `sparseJLSpaceMeasure m s n` is a probability measure whenever `s ≤ m`. -/
lemma isProbabilityMeasure_sparseJLSpaceMeasure {m s : ℕ} (n : ℕ) (hsm : s ≤ m) :
    IsProbabilityMeasure (sparseJLSpaceMeasure m s n) := by
  have : IsProbabilityMeasure (sparseSubsetLaw m s) := isProbabilityMeasure_sparseSubsetLaw hsm
  have : IsProbabilityMeasure (Measure.pi fun _ : Fin n ↦ sparseSubsetLaw m s) :=
    MeasureTheory.Measure.pi.instIsProbabilityMeasure _
  rw [sparseJLSpaceMeasure]
  exact MeasureTheory.Measure.prod.instIsProbabilityMeasure _ _

/-- **Sparse JL distribution** (`def:sparse-jl`): pushforward law of
`matrixOfColumns (sparseJLColVec)` on `Matrix (Fin m) (Fin n) ℝ`. -/
@[expose]
noncomputable def sparseJLMatrixMeasure (m s n : ℕ) : Measure (Matrix (Fin m) (Fin n) ℝ) :=
  (sparseJLSpaceMeasure m s n).map
    fun p ↦ matrixOfColumns (fun i ↦ sparseJLColVec m s (p.1 i) (p.2 i))

/-- Definitional unfolding of `sparseJLMatrixMeasure`. -/
lemma sparseJLMatrixMeasure_def (m s n : ℕ) :
    sparseJLMatrixMeasure m s n =
      (sparseJLSpaceMeasure m s n).map
        fun p ↦ matrixOfColumns (fun i ↦ sparseJLColVec m s (p.1 i) (p.2 i)) := rfl

/-- `sparseJLMatrixMeasure m s n` is a probability measure whenever `s ≤ m`. -/
lemma isProbabilityMeasure_sparseJLMatrixMeasure {m s : ℕ} (n : ℕ) (hsm : s ≤ m) :
    IsProbabilityMeasure (sparseJLMatrixMeasure m s n) := by
  have : IsProbabilityMeasure (sparseJLSpaceMeasure m s n) :=
    isProbabilityMeasure_sparseJLSpaceMeasure n hsm
  rw [sparseJLMatrixMeasure_def]
  exact (Measure.isProbabilityMeasure_map_iff (Measurable.of_discrete).aemeasurable).2 inferInstance

/-- **Literal Bernstein sub-Gaussian JL condition** (`def:bernstein`, `sections/jl.tex:223-229`):
independent `1/√m`-sub-Gaussian columns with mean `0` and
`𝔼|‖z_i‖² - 𝔼‖z_i‖²|^k ≤ C k! (1/m)^{(k-2)/2}` for all `k ≥ 3`.
Note: literally omits `𝔼‖z_i‖² = 1` and `k = 2`. -/
def IsBernsteinJL {Ω : Type*} [MeasurableSpace Ω] {m n : ℕ}
    (z : Fin n → Ω → EuclideanSpace ℝ (Fin m)) (P : Measure Ω) : Prop :=
  IsProbabilityMeasure P ∧
    ProbabilityTheory.iIndepFun z P ∧
      (∀ i : Fin n, IsSubgaussianVecK (z i) ⟨1 / Real.sqrt m, by positivity⟩ P) ∧
        (∀ i : Fin n, ∫ ω, z i ω ∂P = 0) ∧
          ∃ C : ℝ, 0 < C ∧ ∀ (i : Fin n) (k : ℕ), 3 ≤ k →
            ∫ ω, |‖z i ω‖ ^ 2 - ∫ ω', ‖z i ω'‖ ^ 2 ∂P| ^ k ∂P ≤
              C * (k.factorial : ℝ) * ((1 / (m : ℝ)) ^ (((k : ℝ) - 2) / 2))

/-- Definitional unfolding of `IsBernsteinJL`. -/
lemma isBernsteinJL_def {Ω : Type*} [MeasurableSpace Ω] {m n : ℕ}
    (z : Fin n → Ω → EuclideanSpace ℝ (Fin m)) (P : Measure Ω) :
    IsBernsteinJL z P = (IsProbabilityMeasure P ∧
      ProbabilityTheory.iIndepFun z P ∧
        (∀ i : Fin n, IsSubgaussianVecK (z i) ⟨1 / Real.sqrt m, by positivity⟩ P) ∧
          (∀ i : Fin n, ∫ ω, z i ω ∂P = 0) ∧
            ∃ C : ℝ, 0 < C ∧ ∀ (i : Fin n) (k : ℕ), 3 ≤ k →
              ∫ ω, |‖z i ω‖ ^ 2 - ∫ ω', ‖z i ω'‖ ^ 2 ∂P| ^ k ∂P ≤
                C * (k.factorial : ℝ) * ((1 / (m : ℝ)) ^ (((k : ℝ) - 2) / 2))) := by rfl

/-- Equivalent characterization of `IsBernsteinJL`. -/
lemma isBernsteinJL_iff {Ω : Type*} [MeasurableSpace Ω] {m n : ℕ}
    (z : Fin n → Ω → EuclideanSpace ℝ (Fin m)) (P : Measure Ω) :
    IsBernsteinJL z P ↔ IsProbabilityMeasure P ∧
      ProbabilityTheory.iIndepFun z P ∧
        (∀ i : Fin n, IsSubgaussianVecK (z i) ⟨1 / Real.sqrt m, by positivity⟩ P) ∧
          (∀ i : Fin n, ∫ ω, z i ω ∂P = 0) ∧
            ∃ C : ℝ, 0 < C ∧ ∀ (i : Fin n) (k : ℕ), 3 ≤ k →
              ∫ ω, |‖z i ω‖ ^ 2 - ∫ ω', ‖z i ω'‖ ^ 2 ∂P| ^ k ∂P ≤
                C * (k.factorial : ℝ) * ((1 / (m : ℝ)) ^ (((k : ℝ) - 2) / 2)) := by
  rw [isBernsteinJL_def]

/-- **Repaired Bernstein sub-Gaussian JL condition**: independent `1/√m`-sub-Gaussian columns
satisfying `𝔼‖z_i‖² = 1` and the variance-and-scale Bernstein moment condition
`𝔼|‖z_i‖² - 1|^k ≤ (k! / 2) * (v₀ / m) * (b₀ / m)^{k - 2}` for all `k ≥ 2`
(`ProbabilityTheory.HasBernsteinMomentBound`). -/
def IsRepairedBernsteinJL {Ω : Type*} [MeasurableSpace Ω] {m n : ℕ}
    (z : Fin n → Ω → EuclideanSpace ℝ (Fin m)) (v₀ b₀ : ℝ≥0) (P : Measure Ω) : Prop :=
  IsProbabilityMeasure P ∧
    ProbabilityTheory.iIndepFun z P ∧
      (∀ i : Fin n, IsSubgaussianVecK (z i) ⟨1 / Real.sqrt m, by positivity⟩ P) ∧
        (∀ i : Fin n, ∫ ω, ‖z i ω‖ ^ 2 ∂P = 1) ∧
          (∀ i : Fin n, ProbabilityTheory.HasBernsteinMomentBound
            (fun ω ↦ ‖z i ω‖ ^ 2 - 1) (v₀ / m) (b₀ / m) P)

/-- Definitional unfolding of `IsRepairedBernsteinJL`. -/
lemma isRepairedBernsteinJL_def {Ω : Type*} [MeasurableSpace Ω] {m n : ℕ}
    (z : Fin n → Ω → EuclideanSpace ℝ (Fin m)) (v₀ b₀ : ℝ≥0) (P : Measure Ω) :
    IsRepairedBernsteinJL z v₀ b₀ P = (IsProbabilityMeasure P ∧
      ProbabilityTheory.iIndepFun z P ∧
        (∀ i : Fin n, IsSubgaussianVecK (z i) ⟨1 / Real.sqrt m, by positivity⟩ P) ∧
          (∀ i : Fin n, ∫ ω, ‖z i ω‖ ^ 2 ∂P = 1) ∧
            (∀ i : Fin n, ProbabilityTheory.HasBernsteinMomentBound
              (fun ω ↦ ‖z i ω‖ ^ 2 - 1) (v₀ / m) (b₀ / m) P)) := by rfl

/-- Equivalent characterization of `IsRepairedBernsteinJL`. -/
lemma isRepairedBernsteinJL_iff {Ω : Type*} [MeasurableSpace Ω] {m n : ℕ}
    (z : Fin n → Ω → EuclideanSpace ℝ (Fin m)) (v₀ b₀ : ℝ≥0) (P : Measure Ω) :
    IsRepairedBernsteinJL z v₀ b₀ P ↔ IsProbabilityMeasure P ∧
      ProbabilityTheory.iIndepFun z P ∧
        (∀ i : Fin n, IsSubgaussianVecK (z i) ⟨1 / Real.sqrt m, by positivity⟩ P) ∧
          (∀ i : Fin n, ∫ ω, ‖z i ω‖ ^ 2 ∂P = 1) ∧
            (∀ i : Fin n, ProbabilityTheory.HasBernsteinMomentBound
              (fun ω ↦ ‖z i ω‖ ^ 2 - 1) (v₀ / m) (b₀ / m) P) := by
  rw [isRepairedBernsteinJL_def]

/-- **Sub-exponential (two-sided sub-gamma) sub-Gaussian JL condition** (`def:bernstein` and
sub-exponential composition remark at `sections/jl.tex:234-236`): independent
`(1 / √m)`-sub-Gaussian columns with `𝔼‖z_i‖² = 1` and two-sided sub-gamma MGF parameters
`(v₀ / m, c₀ / m)` for `‖z_i‖² - 1`. Uniformly subsumes Gaussian (`v₀ = 2, c₀ = 2`), spherical
(`v₀ = 0, c₀ = 0`), binary-coin (`v₀ = 0, c₀ = 0`), and `IsRepairedBernsteinJL` constructions with
`m`-independent parameters, yielding `m = O(ε⁻² log(2 / δ))`. -/
def IsSubExponentialJL {Ω : Type*} [MeasurableSpace Ω] {m n : ℕ}
    (z : Fin n → Ω → EuclideanSpace ℝ (Fin m)) (v₀ c₀ : ℝ≥0) (P : Measure Ω) : Prop :=
  IsProbabilityMeasure P ∧
    ProbabilityTheory.iIndepFun z P ∧
      (∀ i : Fin n, IsSubgaussianVecK (z i) ⟨1 / Real.sqrt m, by positivity⟩ P) ∧
        (∀ i : Fin n, ∫ ω, ‖z i ω‖ ^ 2 ∂P = 1) ∧
          (∀ i : Fin n, ProbabilityTheory.HasTwoSidedSubGammaMGF
            (fun ω ↦ ‖z i ω‖ ^ 2 - 1) (v₀ / m) (c₀ / m) P)

/-- Definitional unfolding of `IsSubExponentialJL`. -/
lemma isSubExponentialJL_def {Ω : Type*} [MeasurableSpace Ω] {m n : ℕ}
    (z : Fin n → Ω → EuclideanSpace ℝ (Fin m)) (v₀ c₀ : ℝ≥0) (P : Measure Ω) :
    IsSubExponentialJL z v₀ c₀ P = (IsProbabilityMeasure P ∧
      ProbabilityTheory.iIndepFun z P ∧
        (∀ i : Fin n, IsSubgaussianVecK (z i) ⟨1 / Real.sqrt m, by positivity⟩ P) ∧
          (∀ i : Fin n, ∫ ω, ‖z i ω‖ ^ 2 ∂P = 1) ∧
            (∀ i : Fin n, ProbabilityTheory.HasTwoSidedSubGammaMGF
              (fun ω ↦ ‖z i ω‖ ^ 2 - 1) (v₀ / m) (c₀ / m) P)) := by rfl

/-- Equivalent characterization of `IsSubExponentialJL`. -/
lemma isSubExponentialJL_iff {Ω : Type*} [MeasurableSpace Ω] {m n : ℕ}
    (z : Fin n → Ω → EuclideanSpace ℝ (Fin m)) (v₀ c₀ : ℝ≥0) (P : Measure Ω) :
    IsSubExponentialJL z v₀ c₀ P ↔ IsProbabilityMeasure P ∧
      ProbabilityTheory.iIndepFun z P ∧
        (∀ i : Fin n, IsSubgaussianVecK (z i) ⟨1 / Real.sqrt m, by positivity⟩ P) ∧
          (∀ i : Fin n, ∫ ω, ‖z i ω‖ ^ 2 ∂P = 1) ∧
            (∀ i : Fin n, ProbabilityTheory.HasTwoSidedSubGammaMGF
              (fun ω ↦ ‖z i ω‖ ^ 2 - 1) (v₀ / m) (c₀ / m) P) := by
  rw [isSubExponentialJL_def]

end Constructions

/-! ### 3. Off-diagonal / diagonal squared-norm decomposition (`eq:decomposition`) -/

section Decomposition

/-- Off-diagonal inner-product quadratic form `∑_{i ≠ j} A i j * ⟪X i, X j⟫` for a family of
vectors `X : ι → EuclideanSpace ℝ κ`. -/
@[expose]
noncomputable def vecQuadFormOffDiag {ι κ : Type*} [Fintype ι] [DecidableEq ι] [Fintype κ]
    (A : Matrix ι ι ℝ) (X : ι → EuclideanSpace ℝ κ) : ℝ :=
  ∑ i : ι, ∑ j : ι, if i = j then 0 else A i j * ⟪X i, X j⟫_ℝ

/-- Definitional unfolding of `vecQuadFormOffDiag`. -/
lemma vecQuadFormOffDiag_def {ι κ : Type*} [Fintype ι] [DecidableEq ι] [Fintype κ]
    (A : Matrix ι ι ℝ) (X : ι → EuclideanSpace ℝ κ) :
    vecQuadFormOffDiag A X =
      ∑ i : ι, ∑ j : ι, if i = j then 0 else A i j * ⟪X i, X j⟫_ℝ := rfl

/-- **Quadratic-form decomposition (`eq:decomposition`)**: for any column vectors
`z : Fin n → EuclideanSpace ℝ (Fin m)` and `x : EuclideanSpace ℝ (Fin n)`,
`‖M x‖² - ‖x‖² = ∑_{i ≠ j} x_i x_j ⟪z_i, z_j⟫ + ∑_i x_i² (‖z_i‖² - 1)`. -/
theorem norm_sq_jlProjApply_sub_norm_sq {m n : ℕ} (z : Fin n → EuclideanSpace ℝ (Fin m))
    (x : EuclideanSpace ℝ (Fin n)) :
    ‖jlProjApply (matrixOfColumns z) x‖ ^ 2 - ‖x‖ ^ 2 =
      vecQuadFormOffDiag (Matrix.vecMulVec x.ofLp x.ofLp) z +
        ∑ i : Fin n, x i ^ 2 * (‖z i‖ ^ 2 - 1) := by
  have hnorm_x : ‖x‖ ^ 2 = ∑ i : Fin n, x i ^ 2 := by
    rw [EuclideanSpace.norm_sq_eq]; simp [Real.norm_eq_abs, sq_abs]
  have hcol : jlProjApply (matrixOfColumns z) x = ∑ i : Fin n, x i • z i := by
    ext k; simp [jlProjApply_apply, matrixOfColumns_apply, mul_comm]
  have hsq : ‖jlProjApply (matrixOfColumns z) x‖ ^ 2 =
      ∑ i : Fin n, ∑ j : Fin n, x i * x j * ⟪z i, z j⟫_ℝ := by
    rw [hcol, ← real_inner_self_eq_norm_sq, sum_inner]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [inner_sum]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [real_inner_smul_left, real_inner_smul_right, mul_assoc]
  rw [hsq, hnorm_x, vecQuadFormOffDiag_def]
  have hsplit : (∑ i : Fin n, ∑ j : Fin n, x i * x j * ⟪z i, z j⟫_ℝ) - ∑ i : Fin n, x i ^ 2 =
      ∑ i : Fin n, ((∑ j : Fin n, if i = j then 0 else (x i * x j) * ⟪z i, z j⟫_ℝ) +
        x i ^ 2 * (‖z i‖ ^ 2 - 1)) := by
    rw [← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    have hdiag : (∑ j : Fin n, x i * x j * ⟪z i, z j⟫_ℝ) =
        (∑ j : Fin n, if i = j then 0 else x i * x j * ⟪z i, z j⟫_ℝ) +
          x i ^ 2 * ‖z i‖ ^ 2 := by
      have hite : ∀ j : Fin n, x i * x j * ⟪z i, z j⟫_ℝ =
          (if i = j then 0 else x i * x j * ⟪z i, z j⟫_ℝ) +
            if i = j then x i ^ 2 * ‖z i‖ ^ 2 else 0 := fun j ↦ by
        by_cases hij : i = j
        · subst hij; rw [real_inner_self_eq_norm_sq]; simp [sq, mul_assoc]
        · simp [hij]
      rw [Finset.sum_congr rfl fun j _ ↦ hite j, Finset.sum_add_distrib]
      congr 1
      rw [Finset.sum_ite_eq, ite_eq_left_iff.mpr (fun h ↦ absurd (Finset.mem_univ i) h)]
    rw [hdiag]; ring
  rw [hsplit, Finset.sum_add_distrib]
  refine congrArg (· + ∑ i : Fin n, x i ^ 2 * (‖z i‖ ^ 2 - 1)) ?_
  refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
  by_cases hij : i = j
  · simp [hij]
  · simp [hij, Matrix.vecMulVec_apply]

/-- Unit-norm specialization of `norm_sq_jlProjApply_sub_norm_sq`: when `‖z i‖ = 1` for all `i`,
the diagonal term vanishes identically (`eq:decomposition`). -/
theorem norm_sq_jlProjApply_sub_norm_sq_of_unit {m n : ℕ}
    {z : Fin n → EuclideanSpace ℝ (Fin m)} (hz : ∀ i, ‖z i‖ = 1)
    (x : EuclideanSpace ℝ (Fin n)) :
    ‖jlProjApply (matrixOfColumns z) x‖ ^ 2 - ‖x‖ ^ 2 =
      vecQuadFormOffDiag (Matrix.vecMulVec x.ofLp x.ofLp) z := by
  rw [norm_sq_jlProjApply_sub_norm_sq]
  simp [hz]

end Decomposition

end Papers.arxiv_2402_10232
