module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jyoti, Lalit Kumar Vashisht, "Operators for
   matrix-valued Riesz bases over LCA groups", arXiv:2410.09446,
   https://arxiv.org/abs/2410.09446, DOI: https://doi.org/10.1007/s00025-025-02541-z. Original
   paper copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.InnerProductSpace.Adjoint
public import Mathlib.Analysis.InnerProductSpace.l2Space
public import Mathlib.Analysis.Matrix.MeasurableSpace
public import Mathlib.MeasureTheory.Function.L2Space
public import Mathlib.MeasureTheory.Measure.Haar.Basic
public import Mathlib.MeasureTheory.Measure.SeparableMeasure
public import TauCeti.Analysis.Matrix.Frobenius

/-!
# Matrix-Valued $L^2$ Spaces, Inner Products, and Matrix-Valued Adjointability

Foundational infrastructure inside `Papers.arxiv_2410_09446` for `MatrixL2 G μ s r`, the Hilbert
space $L^2(G, \mathbb{C}^{s \times r})$ equipped with the Frobenius norm, its entrywise linear
isometry `matrixL2EntryEquiv` onto $M_{s \times r}(L^2(G, \mathbb{C}))$, separability over
metrizable $\sigma$-compact locally compact abelian groups, left $M_s(\mathbb{C})$-module action,
the $M_s(\mathbb{C})$-valued inner product `matrixInner`, and matrix-valued adjointability
`IsMatrixAdjointable`.

## Main declarations

* `instMatrixSecondCountableTopology`, `frobeniusUniformSpace`, `frobeniusTopologicalSpace`,
  `frobeniusExposedInnerProductSpace`, `frobeniusSecondCountableTopology`, `frobeniusBorelSpace`,
  `frobeniusCompleteSpace`: scoped Frobenius topological, Borel, second-countable, completeness,
  and inner product instances compatible with `Matrix.Norms.Frobenius`.
* `MatrixL2`, `matrixEntryCLM`, `matrixSingleCLM`, `matrixEntryLpCLM`, `matrixSingleLpCLM`,
  `matrixL2EntryEquiv`, `norm_matrixL2_eq`, `integral_matrixL2_apply`: the space
  $L^2(G, \mathbb{C}^{s \times r})$, its entrywise linear isometry with
  $M_{s \times r}(L^2(G, \mathbb{C}))$, Frobenius norm formula, and entrywise Bochner integral.
* `secondCountableTopology_matrixL2`, `separableSpace_matrixL2`: second-countability and
  separability over metrizable $\sigma$-compact LCA groups.
* `matrixMulLeftCLM`, `instModuleMatrixMatrixL2`, `norm_matrix_smul_le`,
  `integrable_mul_conjTranspose`, `matrixInner`, `matrixInner_apply`, `matrixInner_smul_add_left`,
  `matrixInner_conjTranspose`, `trace_matrixInner`, `re_trace_matrixInner_self`,
  `norm_eq_sqrt_re_trace_matrixInner`, `norm_matrixInner_le`, `norm_matrixInner_le_mul_dim`,
  `tendsto_matrixInner_left`, `tendsto_matrixInner_right`: left $M_s(\mathbb{C})$-module action,
  matrix-valued inner product, trace identity, and Cauchy–Schwarz bounds.
* `IsMatrixAdjointable`, `isMatrixAdjointable_def`, `isMatrixAdjointable_iff`,
  `IsMatrixAdjointable.symm`, `IsMatrixAdjointable.unit_inv`, `IsMatrixAdjointable.add`,
  `IsMatrixAdjointable.comp`, `IsMatrixAdjointable.mul`, `IsMatrixAdjointable.adjoint`,
  `IsMatrixAdjointable.aeval`, `isMatrixAdjointable_of_tendsto_apply`,
  `IsMatrixAdjointable.map_matrix_smul`, `isMatrixAdjointable_iff_map_matrix_smul`: matrix-valued
  adjointability, algebraic and strong-operator closure properties, and characterization via left
  $M_s(\mathbb{C})$-linearity.

## Source correspondence

* `main.tex`:
  * `\label{eqnorm1}`: `MatrixL2`, `matrixL2EntryEquiv`, `norm_matrixL2_eq`,
    `integral_matrixL2_apply`.
  * `\label{dminp}`: `matrixMulLeftCLM`, `integrable_mul_conjTranspose`, `matrixInner`,
    `matrixInner_apply`, `matrixInner_smul_add_left`, `matrixInner_conjTranspose`.
  * `\label{indenIIhcI}`: `trace_matrixInner`, `re_trace_matrixInner_self`,
    `norm_eq_sqrt_re_trace_matrixInner`, `secondCountableTopology_matrixL2`,
    `separableSpace_matrixL2`.
  * `\label{lemcs}`: `norm_matrixInner_le`, `norm_matrixInner_le_mul_dim`,
    `tendsto_matrixInner_left`, `tendsto_matrixInner_right`.
  * `\label{lemb}`: `IsMatrixAdjointable`, `IsMatrixAdjointable.symm`,
    `IsMatrixAdjointable.unit_inv`, `IsMatrixAdjointable.add`, `IsMatrixAdjointable.comp`,
    `IsMatrixAdjointable.mul`, `IsMatrixAdjointable.aeval`,
    `isMatrixAdjointable_of_tendsto_apply`.
  * `\label{lem1}`: `IsMatrixAdjointable.map_matrix_smul`,
    `isMatrixAdjointable_iff_map_matrix_smul`.

## Formalization Notes

None.
-/

@[expose] public section
noncomputable section

namespace Papers.arxiv_2410_09446

open Filter Set Topology ContinuousLinearMap MeasureTheory
open scoped ENNReal NNReal InnerProduct InnerProductSpace ComplexConjugate
open scoped Matrix Matrix.Norms.Frobenius

/-! ### Second-countability and Frobenius topology/completeness of finite matrices -/

/-- Finite matrices over a second-countable topological space form a second-countable space. -/
scoped instance instMatrixSecondCountableTopology {m n α : Type*} [Countable m] [Countable n]
    [TopologicalSpace α] [SecondCountableTopology α] :
    SecondCountableTopology (Matrix m n α) :=
  inferInstanceAs <| SecondCountableTopology (m → n → α)

/-- The uniformity underlying the Frobenius norm on finite matrices, definitionally equal to the
product uniformity. -/
@[instance_reducible]
def frobeniusUniformSpace {m n α : Type*} [Fintype m] [Fintype n]
    [SeminormedAddCommGroup α] : UniformSpace (Matrix m n α) :=
  (Matrix.frobeniusSeminormedAddCommGroup (m := m) (n := n) (α := α)).toUniformSpace

/-- The topology underlying the Frobenius norm on finite matrices, definitionally equal to the
entrywise product topology. -/
@[instance_reducible]
def frobeniusTopologicalSpace {m n α : Type*} [Fintype m] [Fintype n]
    [SeminormedAddCommGroup α] : TopologicalSpace (Matrix m n α) :=
  (frobeniusUniformSpace (m := m) (n := n) (α := α)).toTopologicalSpace

/-- Exposed Frobenius inner product space instance whose underlying `NormedSpace` is definitionally
`Matrix.frobeniusNormedSpace` and whose `Inner` coincides with `Matrix.frobeniusInnerProductSpace`.
-/
@[instance_reducible]
def frobeniusExposedInnerProductSpace {𝕜 E m n : Type*} [RCLike 𝕜]
    [Fintype m] [Fintype n] [SeminormedAddCommGroup E] [InnerProductSpace 𝕜 E] :
    InnerProductSpace 𝕜 (Matrix m n E) :=
  { __ := (Matrix.frobeniusNormedSpace : NormedSpace 𝕜 (Matrix m n E))
    toInner := Matrix.frobeniusInnerProductSpace.toInner
    norm_sq_eq_re_inner A := by
      simpa only [Matrix.frobenius_inner_def] using
        @InnerProductSpace.norm_sq_eq_re_inner 𝕜 (Matrix m n E) _ _
          Matrix.frobeniusInnerProductSpace A
    conj_inner_symm A B := by simp [Matrix.frobenius_inner_def]
    add_left A B C := by simp [Matrix.frobenius_inner_def, inner_add_left]
    smul_left A B r := Matrix.frobenius_inner_smul_left r A B }

/-- Second-countability of finite matrices with respect to the Frobenius norm topology. -/
theorem frobeniusSecondCountableTopology {m n α : Type*} [Fintype m] [Fintype n]
    [SeminormedAddCommGroup α] [SecondCountableTopology α] :
    @SecondCountableTopology (Matrix m n α) frobeniusTopologicalSpace :=
  inferInstanceAs (SecondCountableTopology (m → n → α))

/-- Borel measurability of finite matrices with respect to the Frobenius norm topology. -/
theorem frobeniusBorelSpace {m n α : Type*} [Fintype m] [Fintype n]
    [SeminormedAddCommGroup α] [SecondCountableTopology α] [MeasurableSpace α] [BorelSpace α] :
    @BorelSpace (Matrix m n α) frobeniusTopologicalSpace inferInstance :=
  inferInstanceAs (BorelSpace (m → n → α))

/-- Finite matrices over a complete normed group are complete with respect to the Frobenius
uniformity. -/
theorem frobeniusCompleteSpace {m n α : Type*} [Fintype m] [Fintype n]
    [NormedAddCommGroup α] [CompleteSpace α] :
    @CompleteSpace (Matrix m n α) frobeniusUniformSpace :=
  inferInstanceAs (CompleteSpace (m → n → α))

attribute [scoped instance 2000]
  frobeniusUniformSpace
  frobeniusTopologicalSpace
  frobeniusExposedInnerProductSpace
attribute [scoped instance]
  frobeniusSecondCountableTopology
  frobeniusBorelSpace
  frobeniusCompleteSpace

open scoped Papers.arxiv_2410_09446

/-! ### 1. The space `MatrixL2`, entrywise equivalence, Frobenius norm, and separability -/

/-- The Hilbert space $L^2(G, \mathbb{C}^{s \times r})$ of square-integrable $s \times r$ complex
matrix-valued functions with respect to a measure $\mu$ on $G$, equipped with the Frobenius norm and
inner product. -/
abbrev MatrixL2 (G : Type*) [MeasurableSpace G] (μ : Measure G) (s r : ℕ) : Type _ :=
  MeasureTheory.Lp (Matrix (Fin s) (Fin r) ℂ) 2 μ

section EntryEquiv

variable {G : Type*} [MeasurableSpace G] {μ : Measure G} {s r : ℕ}

/-- Coordinate projection `A ↦ A i j` on `Matrix (Fin s) (Fin r) ℂ` as a continuous `ℂ`-linear
map. -/
def matrixEntryCLM (i : Fin s) (j : Fin r) : Matrix (Fin s) (Fin r) ℂ →L[ℂ] ℂ :=
  LinearMap.mkContinuous
    { toFun := fun A ↦ A i j
      map_add' := fun _ _ ↦ rfl
      map_smul' := fun _ _ ↦ rfl }
    1 fun A ↦ by
      rw [one_mul]
      exact Matrix.norm_apply_le_frobenius_norm A i j

@[simp]
theorem matrixEntryCLM_apply (i : Fin s) (j : Fin r) (A : Matrix (Fin s) (Fin r) ℂ) :
    matrixEntryCLM i j A = A i j := rfl

/-- Single-entry matrix embedding `c ↦ Matrix.single i j c` as a continuous `ℂ`-linear map. -/
def matrixSingleCLM (i : Fin s) (j : Fin r) : ℂ →L[ℂ] Matrix (Fin s) (Fin r) ℂ :=
  LinearMap.mkContinuous
    { toFun := fun c ↦ Matrix.single i j c
      map_add' := fun a b ↦ by
        ext p q
        simp only [Matrix.single_apply, Matrix.add_apply]
        split_ifs <;> simp
      map_smul' := fun a b ↦ by
        ext p q
        simp only [Matrix.single_apply, Matrix.smul_apply, smul_eq_mul]
        split_ifs <;> simp }
    1 fun c ↦ by
      rw [one_mul]
      change ‖Matrix.single i j c‖ ≤ ‖c‖
      rw [Matrix.frobenius_norm_def]
      have hsum : (∑ p : Fin s, ∑ q : Fin r, ‖Matrix.single i j c p q‖ ^ (2 : ℝ)) =
          ‖c‖ ^ (2 : ℝ) := by
        rw [Finset.sum_eq_single i, Finset.sum_eq_single j]
        · simp
        · intro q _ hq
          have h0 : Matrix.single i j c i q = 0 := by simp [Matrix.single, hq.symm]
          simp [h0]
        · simp
        · intro p _ hp
          refine Finset.sum_eq_zero fun q _ ↦ ?_
          have h0 : Matrix.single i j c p q = 0 := by simp [Matrix.single, hp.symm]
          simp [h0]
        · simp
      rw [hsum, ← Real.rpow_mul (norm_nonneg c)]
      norm_num

@[simp]
theorem matrixSingleCLM_apply (i : Fin s) (j : Fin r) (c : ℂ) :
    matrixSingleCLM i j c = Matrix.single i j c := rfl

/-- Continuous `ℂ`-linear coordinate projection `f ↦ f_{i,j}` from `MatrixL2 G μ s r` to
`Lp ℂ 2 μ`. -/
def matrixEntryLpCLM (i : Fin s) (j : Fin r) : MatrixL2 G μ s r →L[ℂ] Lp ℂ 2 μ :=
  (matrixEntryCLM i j).compLpL 2 μ

/-- Continuous `ℂ`-linear single-entry embedding from `Lp ℂ 2 μ` into `MatrixL2 G μ s r`. -/
def matrixSingleLpCLM (i : Fin s) (j : Fin r) : Lp ℂ 2 μ →L[ℂ] MatrixL2 G μ s r :=
  (matrixSingleCLM i j).compLpL 2 μ

/-- Almost-everywhere evaluation of `matrixEntryLpCLM i j f`. -/
theorem coeFn_matrixEntryLpCLM (i : Fin s) (j : Fin r) (f : MatrixL2 G μ s r) :
    ⇑(matrixEntryLpCLM i j f) =ᵐ[μ] fun x ↦ f x i j :=
  (matrixEntryCLM i j).coeFn_compLpL f

/-- Almost-everywhere evaluation of `matrixSingleLpCLM i j u`. -/
theorem coeFn_matrixSingleLpCLM (i : Fin s) (j : Fin r) (u : Lp ℂ 2 μ) :
    ⇑(matrixSingleLpCLM i j u) =ᵐ[μ] fun x ↦ Matrix.single i j (u x) :=
  (matrixSingleCLM i j).coeFn_compLpL u

@[simp]
theorem matrixEntryLpCLM_matrixSingleLpCLM (i p : Fin s) (j q : Fin r) (u : Lp ℂ 2 μ) :
    matrixEntryLpCLM i j (matrixSingleLpCLM p q u) = if i = p ∧ j = q then u else 0 := by
  split_ifs with h
  · rcases h with ⟨rfl, rfl⟩
    rw [Lp.ext_iff]
    filter_upwards [coeFn_matrixEntryLpCLM i j (matrixSingleLpCLM i j u),
      coeFn_matrixSingleLpCLM i j u] with x h1 h2
    rw [h1, h2, Matrix.single_apply_same]
  · rw [Lp.ext_iff]
    filter_upwards [coeFn_matrixEntryLpCLM i j (matrixSingleLpCLM p q u),
      coeFn_matrixSingleLpCLM p q u, Lp.coeFn_zero ℂ 2 μ] with x h1 h2 hz
    rw [h1, h2, hz, Pi.zero_apply, Matrix.single_apply]
    exact ite_eq_right_iff.mpr fun hpq ↦ absurd ⟨hpq.1.symm, hpq.2.symm⟩ h

private lemma norm_lp_two_sq (u : Lp ℂ 2 μ) : ‖u‖ ^ (2 : ℝ) = ∫ x, ‖u x‖ ^ 2 ∂μ := by
  have hre := (RCLike.reCLM (K := ℂ)).integral_comp_comm (L2.integrable_inner u u)
  simp only [RCLike.reCLM_apply] at hre
  rw [Real.rpow_two, ← inner_self_eq_norm_sq (𝕜 := ℂ) u, L2.inner_def, ← hre]
  refine integral_congr_ae (Filter.Eventually.of_forall fun x ↦ ?_)
  exact inner_self_eq_norm_sq (𝕜 := ℂ) (u x)

/-- Entrywise `ℂ`-linear isometric equivalence between `MatrixL2 G μ s r` and
`Matrix (Fin s) (Fin r) (Lp ℂ 2 μ)` equipped with the Frobenius norm. -/
def matrixL2EntryEquiv : MatrixL2 G μ s r ≃ₗᵢ[ℂ] Matrix (Fin s) (Fin r) (Lp ℂ 2 μ) where
  toFun f := Matrix.of fun i j ↦ matrixEntryLpCLM i j f
  invFun M := ∑ i : Fin s, ∑ j : Fin r, matrixSingleLpCLM i j (M i j)
  map_add' f g := by
    refine Matrix.ext fun i j ↦ ?_
    exact map_add (matrixEntryLpCLM i j) f g
  map_smul' c f := by
    refine Matrix.ext fun i j ↦ ?_
    exact map_smul (matrixEntryLpCLM i j) c f
  left_inv f := by
    rw [Lp.ext_iff]
    have hrow : ∀ i : Fin s, ∀ᵐ x ∂μ,
        ⇑(∑ j : Fin r, matrixSingleLpCLM i j (matrixEntryLpCLM i j f)) x =
          ∑ j : Fin r, Matrix.single i j (f x i j) := fun i ↦ by
      have hj : ∀ᵐ x ∂μ, ∀ j : Fin r,
          ⇑(matrixSingleLpCLM i j (matrixEntryLpCLM i j f)) x =
            Matrix.single i j (f x i j) :=
        ae_all_iff.2 fun j ↦ by
          filter_upwards [coeFn_matrixSingleLpCLM i j (matrixEntryLpCLM i j f),
            coeFn_matrixEntryLpCLM i j f] with x h1 h2
          rw [h1, h2]
      filter_upwards [Lp.coeFn_finsetSum Finset.univ
        (fun j ↦ matrixSingleLpCLM i j (matrixEntryLpCLM i j f)), hj] with x hsum hj'
      have hsum' : ⇑(∑ j : Fin r, matrixSingleLpCLM i j (matrixEntryLpCLM i j f)) x =
          ∑ j : Fin r, ⇑(matrixSingleLpCLM i j (matrixEntryLpCLM i j f)) x := by
        rw [hsum, Finset.sum_apply]
      rw [hsum']
      exact Finset.sum_congr rfl fun j _ ↦ hj' j
    have hall : ∀ᵐ x ∂μ, ∀ i : Fin s,
        ⇑(∑ j : Fin r, matrixSingleLpCLM i j (matrixEntryLpCLM i j f)) x =
          ∑ j : Fin r, Matrix.single i j (f x i j) := ae_all_iff.2 hrow
    simp only [Matrix.of_apply]
    filter_upwards [Lp.coeFn_finsetSum Finset.univ
      (fun i ↦ ∑ j : Fin r, matrixSingleLpCLM i j (matrixEntryLpCLM i j f)), hall] with x hsum hi'
    have hsum' : ⇑(∑ i : Fin s, ∑ j : Fin r, matrixSingleLpCLM i j (matrixEntryLpCLM i j f)) x =
        ∑ i : Fin s, ⇑(∑ j : Fin r, matrixSingleLpCLM i j (matrixEntryLpCLM i j f)) x := by
      rw [hsum, Finset.sum_apply]
    have hpt : (∑ i : Fin s, ∑ j : Fin r, Matrix.single i j (f x i j)) = f x := by
      ext p q
      simp only [Matrix.sum_apply]
      rw [Finset.sum_eq_single p, Finset.sum_eq_single q]
      · simp
      · intro j _ hj
        simp [Matrix.single, hj]
      · simp
      · intro i _ hi
        exact Finset.sum_eq_zero fun j _ ↦ by simp [Matrix.single, hi]
      · simp
    exact hsum'.trans ((Finset.sum_congr rfl fun i _ ↦ hi' i).trans hpt)
  right_inv M := by
    ext p q : 2
    simp only [Matrix.of_apply, map_sum, matrixEntryLpCLM_matrixSingleLpCLM]
    rw [Finset.sum_eq_single p, Finset.sum_eq_single q]
    · simp
    · intro j _ hj
      simp [hj.symm]
    · simp
    · intro i _ hi
      exact Finset.sum_eq_zero fun j _ ↦ by simp [hi.symm]
    · simp
  norm_map' f := by
    refine (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp ?_
    change ‖Matrix.of fun i j ↦ matrixEntryLpCLM i j f‖ ^ 2 = ‖f‖ ^ 2
    rw [Matrix.frobenius_norm_def, ← Real.sqrt_eq_rpow,
      Real.sq_sqrt (Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ by positivity)]
    have hre := (RCLike.reCLM (K := ℂ)).integral_comp_comm (L2.integrable_inner f f)
    simp only [RCLike.reCLM_apply] at hre
    rw [← inner_self_eq_norm_sq (𝕜 := ℂ) f, L2.inner_def, ← hre]
    have hint : ∀ i : Fin s, ∀ j : Fin r, Integrable (fun x ↦ ‖f x i j‖ ^ 2) μ := fun i j ↦ by
      have hm : MemLp (fun x ↦ f x i j) 2 μ := (matrixEntryCLM i j).comp_memLp f
      exact (memLp_two_iff_integrable_sq_norm hm.aestronglyMeasurable).mp hm
    calc
      ∑ i : Fin s, ∑ j : Fin r, ‖(Matrix.of fun i j ↦ matrixEntryLpCLM i j f) i j‖ ^ (2 : ℝ)
        = ∑ i : Fin s, ∑ j : Fin r, ∫ x, ‖f x i j‖ ^ 2 ∂μ := by
          refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
          rw [Matrix.of_apply, norm_lp_two_sq]
          refine integral_congr_ae ?_
          filter_upwards [coeFn_matrixEntryLpCLM i j f] with x hx
          rw [hx]
      _ = ∫ x, ∑ i : Fin s, ∑ j : Fin r, ‖f x i j‖ ^ 2 ∂μ := by
          simp_rw [← integral_finsetSum Finset.univ fun j _ ↦ hint _ j,
            ← integral_finsetSum Finset.univ
              fun i _ ↦ integrable_finsetSum Finset.univ fun j _ ↦ hint i j]
      _ = ∫ x, RCLike.re ⟪f x, f x⟫_ℂ ∂μ := by
          refine integral_congr_ae (Filter.Eventually.of_forall fun x ↦ ?_)
          simp only [Matrix.frobenius_inner_def, map_sum, inner_self_eq_norm_sq]

@[simp]
theorem matrixL2EntryEquiv_apply (f : MatrixL2 G μ s r) (i : Fin s) (j : Fin r) :
    matrixL2EntryEquiv f i j = matrixEntryLpCLM i j f := rfl

@[simp]
theorem matrixL2EntryEquiv_symm_apply (M : Matrix (Fin s) (Fin r) (Lp ℂ 2 μ)) :
    matrixL2EntryEquiv.symm M = ∑ i : Fin s, ∑ j : Fin r, matrixSingleLpCLM i j (M i j) := rfl

/-- Almost-everywhere evaluation of `matrixL2EntryEquiv f i j`. -/
theorem coeFn_matrixL2EntryEquiv (f : MatrixL2 G μ s r) (i : Fin s) (j : Fin r) :
    ⇑(matrixL2EntryEquiv f i j) =ᵐ[μ] fun x ↦ f x i j :=
  coeFn_matrixEntryLpCLM i j f

/-- `matrixL2EntryEquiv` preserves the Frobenius inner product. -/
theorem inner_matrixL2EntryEquiv (f g : MatrixL2 G μ s r) :
    ⟪matrixL2EntryEquiv f, matrixL2EntryEquiv g⟫_ℂ = ⟪f, g⟫_ℂ :=
  matrixL2EntryEquiv.inner_map_map f g

/-- Frobenius norm formula `‖f‖ = (∑ i, ∑ j, ∫ x, ‖f_{ij}(x)‖ ^ 2 ∂μ) ^ (1 / 2)` on
`MatrixL2 G μ s r`. -/
theorem norm_matrixL2_eq (f : MatrixL2 G μ s r) :
    ‖f‖ = (∑ i : Fin s, ∑ j : Fin r, ∫ x, ‖matrixL2EntryEquiv f i j x‖ ^ 2 ∂μ) ^ (1 / 2 : ℝ) := by
  rw [← matrixL2EntryEquiv.norm_map f, Matrix.frobenius_norm_def]
  congr 1
  exact Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦
    norm_lp_two_sq (matrixL2EntryEquiv f i j)

/-- Entrywise formula for the Bochner integral of an integrable `f : MatrixL2 G μ s r`. -/
theorem integral_matrixL2_apply {f : MatrixL2 G μ s r} (hf : Integrable f μ)
    (i : Fin s) (j : Fin r) :
    (∫ x, f x ∂μ) i j = ∫ x, matrixL2EntryEquiv f i j x ∂μ := by
  have hcomm := ((matrixEntryCLM i j).restrictScalars ℝ).integral_comp_comm hf
  simp only [ContinuousLinearMap.coe_restrictScalars', matrixEntryCLM_apply] at hcomm
  rw [← hcomm]
  exact integral_congr_ae (coeFn_matrixL2EntryEquiv f i j).symm

end EntryEquiv

section Separability

/-- Over a metrizable $\sigma$-compact additive group equipped with the Borel $\sigma$-algebra and
an additive Haar measure, `MatrixL2 G μ s r` has second-countable topology. -/
theorem secondCountableTopology_matrixL2 {G : Type*} [AddCommGroup G] [TopologicalSpace G]
    [TopologicalSpace.MetrizableSpace G] [SigmaCompactSpace G] [MeasurableSpace G] [BorelSpace G]
    (μ : Measure G) [μ.IsAddHaarMeasure] (s r : ℕ) :
    SecondCountableTopology (MatrixL2 G μ s r) := by
  have : Fact ((2 : ℝ≥0∞) ≠ ∞) := ⟨by simp⟩
  infer_instance

/-- Over a metrizable $\sigma$-compact additive group equipped with the Borel $\sigma$-algebra and
an additive Haar measure, `MatrixL2 G μ s r` is a separable Hilbert space. -/
theorem separableSpace_matrixL2 {G : Type*} [AddCommGroup G] [TopologicalSpace G]
    [TopologicalSpace.MetrizableSpace G] [SigmaCompactSpace G] [MeasurableSpace G] [BorelSpace G]
    (μ : Measure G) [μ.IsAddHaarMeasure] (s r : ℕ) :
    TopologicalSpace.SeparableSpace (MatrixL2 G μ s r) := by
  have := secondCountableTopology_matrixL2 μ s r
  infer_instance

end Separability

/-! ### 2. Left $M_s(\mathbb{C})$-module structure and the matrix-valued inner product -/

section ModuleAndMatrixInner

variable {G : Type*} [MeasurableSpace G] {μ : Measure G} {s r : ℕ}

/-- Left matrix multiplication `B ↦ A * B` on `Matrix (Fin s) (Fin r) ℂ` as a continuous
`ℂ`-linear map. -/
def matrixMulLeftMatCLM (A : Matrix (Fin s) (Fin s) ℂ) :
    Matrix (Fin s) (Fin r) ℂ →L[ℂ] Matrix (Fin s) (Fin r) ℂ :=
  LinearMap.mkContinuous
    { toFun := fun B ↦ A * B
      map_add' := fun B₁ B₂ ↦ Matrix.mul_add A B₁ B₂
      map_smul' := fun c B ↦ Matrix.mul_smul A c B }
    ‖A‖ fun B ↦ Matrix.frobenius_norm_mul A B

@[simp]
theorem matrixMulLeftMatCLM_apply (A : Matrix (Fin s) (Fin s) ℂ)
    (B : Matrix (Fin s) (Fin r) ℂ) :
    matrixMulLeftMatCLM A B = A * B := rfl

private lemma norm_matrixMulLeftMatCLM_le (A : Matrix (Fin s) (Fin s) ℂ) :
    ‖matrixMulLeftMatCLM (r := r) A‖ ≤ ‖A‖ :=
  LinearMap.mkContinuous_norm_le _ (norm_nonneg A) _

/-- Continuous `ℂ`-linear left action of `A : Matrix (Fin s) (Fin s) ℂ` on `MatrixL2 G μ s r` via
pointwise left matrix multiplication. -/
def matrixMulLeftCLM (A : Matrix (Fin s) (Fin s) ℂ) :
    MatrixL2 G μ s r →L[ℂ] MatrixL2 G μ s r :=
  (matrixMulLeftMatCLM A).compLpL 2 μ

/-- Definitional formula for `MeasureTheory.matrixMulLeftCLM` via `ContinuousLinearMap.compLp`. -/
theorem matrixMulLeftCLM_def (A : Matrix (Fin s) (Fin s) ℂ) (f : MatrixL2 G μ s r) :
    matrixMulLeftCLM A f = (matrixMulLeftMatCLM A).compLp f := rfl

/-- Almost-everywhere pointwise formula for `matrixMulLeftCLM A f`. -/
theorem coeFn_matrixMulLeftCLM (A : Matrix (Fin s) (Fin s) ℂ) (f : MatrixL2 G μ s r) :
    ⇑(matrixMulLeftCLM A f) =ᵐ[μ] fun x ↦ A * f x :=
  (matrixMulLeftMatCLM A).coeFn_compLpL f

/-- Operator norm bound `‖matrixMulLeftCLM A‖ ≤ ‖A‖` in Frobenius norm. -/
theorem norm_matrixMulLeftCLM_le (A : Matrix (Fin s) (Fin s) ℂ) :
    ‖matrixMulLeftCLM (G := G) (μ := μ) (r := r) A‖ ≤ ‖A‖ :=
  ((matrixMulLeftMatCLM A).norm_compLpL_le).trans (norm_matrixMulLeftMatCLM_le A)

/-- Left scalar action of `Matrix (Fin s) (Fin s) ℂ` on `MatrixL2 G μ s r` via
`matrixMulLeftCLM`. -/
scoped instance (priority := 2000) instSMulMatrixMatrixL2 :
    SMul (Matrix (Fin s) (Fin s) ℂ) (MatrixL2 G μ s r) where
  smul A f := matrixMulLeftCLM A f

/-- Definitional formula `A • f = matrixMulLeftCLM A f` on `MatrixL2 G μ s r`. -/
theorem matrix_smul_def (A : Matrix (Fin s) (Fin s) ℂ) (f : MatrixL2 G μ s r) :
    A • f = matrixMulLeftCLM A f := rfl

/-- Almost-everywhere evaluation `(A • f) x = A * f x` on `MatrixL2 G μ s r`. -/
theorem coeFn_matrix_smul (A : Matrix (Fin s) (Fin s) ℂ) (f : MatrixL2 G μ s r) :
    ⇑(A • f) =ᵐ[μ] fun x ↦ A * f x :=
  coeFn_matrixMulLeftCLM A f

/-- Left `Matrix (Fin s) (Fin s) ℂ`-module structure on `MatrixL2 G μ s r` given by
`A • f = matrixMulLeftCLM A f`. -/
scoped instance (priority := 2000) instModuleMatrixMatrixL2 :
    Module (Matrix (Fin s) (Fin s) ℂ) (MatrixL2 G μ s r) where
  one_smul f := by
    rw [Lp.ext_iff]
    filter_upwards [coeFn_matrix_smul 1 f] with x hx
    rw [hx, Matrix.one_mul]
  mul_smul A B f := by
    rw [Lp.ext_iff]
    filter_upwards [coeFn_matrix_smul (A * B) f, coeFn_matrix_smul A (B • f),
      coeFn_matrix_smul B f] with x hab ha hb
    rw [hab, ha, hb, Matrix.mul_assoc]
  smul_zero A := map_zero (matrixMulLeftCLM A)
  smul_add A f g := map_add (matrixMulLeftCLM A) f g
  add_smul A B f := by
    rw [Lp.ext_iff]
    filter_upwards [coeFn_matrix_smul (A + B) f, Lp.coeFn_add (A • f) (B • f),
      coeFn_matrix_smul A f, coeFn_matrix_smul B f] with x hab hadd ha hb
    rw [hab, hadd, Pi.add_apply, ha, hb, Matrix.add_mul]
  zero_smul f := by
    rw [Lp.ext_iff]
    filter_upwards [coeFn_matrix_smul 0 f, Lp.coeFn_zero (Matrix (Fin s) (Fin r) ℂ) 2 μ]
      with x h0 hz
    rw [h0, hz, Pi.zero_apply, Matrix.zero_mul]

/-- Scalar tower compatibility between `ℂ` and `Matrix (Fin s) (Fin s) ℂ` on
`MatrixL2 G μ s r`. -/
scoped instance instIsScalarTowerComplexMatrixMatrixL2 :
    IsScalarTower ℂ (Matrix (Fin s) (Fin s) ℂ) (MatrixL2 G μ s r) where
  smul_assoc c A f := by
    rw [Lp.ext_iff]
    filter_upwards [coeFn_matrix_smul (c • A) f, Lp.coeFn_smul c (A • f),
      coeFn_matrix_smul A f] with x hca hc ha
    rw [hca, hc, Pi.smul_apply, ha, Matrix.smul_mul]

/-- Commutativity of `ℂ`-scalar multiplication and left `Matrix (Fin s) (Fin s) ℂ`-multiplication
on `MatrixL2 G μ s r`. -/
scoped instance instSMulCommClassComplexMatrixMatrixL2 :
    SMulCommClass ℂ (Matrix (Fin s) (Fin s) ℂ) (MatrixL2 G μ s r) where
  smul_comm c A f := (map_smul (matrixMulLeftCLM A) c f).symm

/-- Frobenius norm bound `‖A • f‖ ≤ ‖A‖ * ‖f‖` for the left `Matrix (Fin s) (Fin s) ℂ`-action on
`MatrixL2 G μ s r`. -/
theorem norm_matrix_smul_le (A : Matrix (Fin s) (Fin s) ℂ) (f : MatrixL2 G μ s r) :
    ‖A • f‖ ≤ ‖A‖ * ‖f‖ :=
  ((matrixMulLeftCLM A).le_opNorm f).trans
    (mul_le_mul_of_nonneg_right (norm_matrixMulLeftCLM_le A) (norm_nonneg f))

/-- Entrywise coordinate formula for `matrixEntryLpCLM i j (A • f)`. -/
@[simp]
theorem matrixEntryLpCLM_matrix_smul (A : Matrix (Fin s) (Fin s) ℂ)
    (f : MatrixL2 G μ s r) (i : Fin s) (j : Fin r) :
    matrixEntryLpCLM i j (A • f) = ∑ k : Fin s, A i k • matrixEntryLpCLM k j f := by
  rw [Lp.ext_iff]
  have hsum : ⇑(∑ k : Fin s, A i k • matrixEntryLpCLM k j f) =ᵐ[μ]
      fun x ↦ ∑ k : Fin s, A i k * f x k j := by
    have hall : ∀ᵐ x ∂μ, ∀ k : Fin s,
        ⇑(A i k • matrixEntryLpCLM k j f) x = A i k * f x k j :=
      ae_all_iff.2 fun k ↦ by
        filter_upwards [Lp.coeFn_smul (A i k) (matrixEntryLpCLM k j f),
          coeFn_matrixEntryLpCLM k j f] with x hsmul hf
        have h1 : ⇑(A i k • matrixEntryLpCLM k j f) x =
            A i k • ⇑(matrixEntryLpCLM k j f) x := by
          rw [hsmul, Pi.smul_apply]
        rw [h1, hf, smul_eq_mul]
    filter_upwards [Lp.coeFn_finsetSum Finset.univ
      (fun k ↦ A i k • matrixEntryLpCLM k j f), hall] with x hfin hk'
    have hfin' : ⇑(∑ k : Fin s, A i k • matrixEntryLpCLM k j f) x =
        ∑ k : Fin s, ⇑(A i k • matrixEntryLpCLM k j f) x := by
      rw [hfin, Finset.sum_apply]
    rw [hfin']
    exact Finset.sum_congr rfl fun k _ ↦ hk' k
  filter_upwards [coeFn_matrixEntryLpCLM i j (A • f), coeFn_matrix_smul A f, hsum]
    with x haf hA hs
  rw [haf, hA, Matrix.mul_apply, hs]

/-- Pointwise product `x ↦ f x * (g x)ᴴ` is Bochner integrable for all `f, g : MatrixL2 G μ s r`. -/
theorem integrable_mul_conjTranspose (f g : MatrixL2 G μ s r) :
    Integrable (fun x ↦ f x * (g x)ᴴ) μ := by
  have hentry : ∀ i k : Fin s, Integrable (fun x ↦ (f x * (g x)ᴴ) i k) μ := by
    intro i k
    simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, RCLike.star_def]
    refine integrable_finsetSum Finset.univ fun j _ ↦ ?_
    have hgj : Integrable (fun x ↦ ⟪matrixL2EntryEquiv g k j x, matrixL2EntryEquiv f i j x⟫_ℂ) μ :=
      L2.integrable_inner (matrixL2EntryEquiv g k j) (matrixL2EntryEquiv f i j)
    refine hgj.congr ?_
    filter_upwards [coeFn_matrixL2EntryEquiv f i j, coeFn_matrixL2EntryEquiv g k j] with x hf hg
    rw [hf, hg, RCLike.inner_apply', mul_comm]
  have hsum : Integrable (fun x ↦ ∑ i : Fin s, ∑ k : Fin s,
      matrixSingleCLM i k ((f x * (g x)ᴴ) i k)) μ :=
    integrable_finsetSum Finset.univ fun i _ ↦
      integrable_finsetSum Finset.univ fun k _ ↦
        (matrixSingleCLM i k).integrable_comp (hentry i k)
  refine hsum.congr (Filter.Eventually.of_forall fun x ↦ ?_)
  dsimp only
  ext p q
  simp only [Matrix.sum_apply, matrixSingleCLM_apply]
  rw [Finset.sum_eq_single p, Finset.sum_eq_single q]
  · simp
  · intro k _ hk
    simp [Matrix.single, hk]
  · simp
  · intro i _ hi
    exact Finset.sum_eq_zero fun k _ ↦ by simp [Matrix.single, hi]
  · simp

/-- The $M_s(\mathbb{C})$-valued inner product
$\langle f, g \rangle = \int_G f(x) g(x)^* \, d\mu(x)$ on `MatrixL2 G μ s r`. -/
def matrixInner (f g : MatrixL2 G μ s r) : Matrix (Fin s) (Fin s) ℂ :=
  ∫ x, f x * (g x)ᴴ ∂μ

/-- Definitional formula for `MeasureTheory.matrixInner`. -/
theorem matrixInner_def (f g : MatrixL2 G μ s r) :
    matrixInner f g = ∫ x, f x * (g x)ᴴ ∂μ := rfl

/-- Entrywise formula expressing `matrixInner f g i k` in terms of scalar `L²` inner products of
matrix entries. -/
theorem matrixInner_apply (f g : MatrixL2 G μ s r) (i k : Fin s) :
    matrixInner f g i k =
      ∑ j : Fin r, ⟪matrixL2EntryEquiv g k j, matrixL2EntryEquiv f i j⟫_ℂ := by
  have hcomm := ((matrixEntryCLM i k).restrictScalars ℝ).integral_comp_comm
    (integrable_mul_conjTranspose f g)
  simp only [ContinuousLinearMap.coe_restrictScalars', matrixEntryCLM_apply] at hcomm
  rw [matrixInner_def, ← hcomm]
  have hint : ∀ j : Fin r, Integrable (fun x ↦ f x i j * conj (g x k j)) μ := fun j ↦ by
    refine (L2.integrable_inner (matrixL2EntryEquiv g k j) (matrixL2EntryEquiv f i j)).congr ?_
    filter_upwards [coeFn_matrixL2EntryEquiv f i j, coeFn_matrixL2EntryEquiv g k j] with x hf hg
    rw [hf, hg, RCLike.inner_apply', mul_comm]
  simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, RCLike.star_def]
  rw [integral_finsetSum Finset.univ fun j _ ↦ hint j]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [L2.inner_def]
  refine integral_congr_ae ?_
  filter_upwards [coeFn_matrixL2EntryEquiv f i j, coeFn_matrixL2EntryEquiv g k j] with x hf hg
  rw [hf, hg, RCLike.inner_apply', mul_comm]

@[simp, grind =]
theorem matrixInner_zero_left (g : MatrixL2 G μ s r) :
    matrixInner (0 : MatrixL2 G μ s r) g = 0 := by
  ext i k
  simp [matrixInner_apply]

@[simp, grind =]
theorem matrixInner_zero_right (f : MatrixL2 G μ s r) :
    matrixInner f (0 : MatrixL2 G μ s r) = 0 := by
  ext i k
  simp [matrixInner_apply]

@[simp, grind =]
theorem matrixInner_add_left (f₁ f₂ g : MatrixL2 G μ s r) :
    matrixInner (f₁ + f₂) g = matrixInner f₁ g + matrixInner f₂ g := by
  ext i k
  simp [matrixInner_apply, inner_add_right, Finset.sum_add_distrib]

@[simp, grind =]
theorem matrixInner_add_right (f g₁ g₂ : MatrixL2 G μ s r) :
    matrixInner f (g₁ + g₂) = matrixInner f g₁ + matrixInner f g₂ := by
  ext i k
  simp [matrixInner_apply, inner_add_left, Finset.sum_add_distrib]

@[simp, grind =]
theorem matrixInner_neg_left (f g : MatrixL2 G μ s r) :
    matrixInner (-f) g = -matrixInner f g := by
  ext i k
  simp [matrixInner_apply]

@[simp, grind =]
theorem matrixInner_neg_right (f g : MatrixL2 G μ s r) :
    matrixInner f (-g) = -matrixInner f g := by
  ext i k
  simp [matrixInner_apply]

@[simp, grind =]
theorem matrixInner_sub_left (f₁ f₂ g : MatrixL2 G μ s r) :
    matrixInner (f₁ - f₂) g = matrixInner f₁ g - matrixInner f₂ g := by
  rw [sub_eq_add_neg, matrixInner_add_left, matrixInner_neg_left, ← sub_eq_add_neg]

@[simp, grind =]
theorem matrixInner_sub_right (f g₁ g₂ : MatrixL2 G μ s r) :
    matrixInner f (g₁ - g₂) = matrixInner f g₁ - matrixInner f g₂ := by
  rw [sub_eq_add_neg, matrixInner_add_right, matrixInner_neg_right, ← sub_eq_add_neg]

@[simp, grind =]
theorem matrixInner_matrix_smul_left (A : Matrix (Fin s) (Fin s) ℂ) (f g : MatrixL2 G μ s r) :
    matrixInner (A • f) g = A * matrixInner f g := by
  ext i k
  simp only [matrixInner_apply, matrixL2EntryEquiv_apply, matrixEntryLpCLM_matrix_smul, inner_sum,
    inner_smul_right, Matrix.mul_apply, Finset.mul_sum]
  exact Finset.sum_comm

@[simp, grind =]
theorem matrixInner_matrix_smul_right (A : Matrix (Fin s) (Fin s) ℂ) (f g : MatrixL2 G μ s r) :
    matrixInner f (A • g) = matrixInner f g * Aᴴ := by
  ext i k
  simp only [matrixInner_apply, matrixL2EntryEquiv_apply, matrixEntryLpCLM_matrix_smul, sum_inner,
    inner_smul_left, Matrix.mul_apply, Matrix.conjTranspose_apply, RCLike.star_def, Finset.sum_mul]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun l _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
  exact mul_comm _ _

/-- Left $M_s(\mathbb{C})$-linearity of `matrixInner`:
`matrixInner (A • f + B • g) h = A * matrixInner f h + B * matrixInner g h`. -/
theorem matrixInner_smul_add_left (A B : Matrix (Fin s) (Fin s) ℂ)
    (f g h : MatrixL2 G μ s r) :
    matrixInner (A • f + B • g) h = A * matrixInner f h + B * matrixInner g h := by
  rw [matrixInner_add_left, matrixInner_matrix_smul_left, matrixInner_matrix_smul_left]

@[simp, grind =]
theorem matrixInner_smul_left (c : ℂ) (f g : MatrixL2 G μ s r) :
    matrixInner (c • f) g = c • matrixInner f g := by
  ext i k
  simp [matrixInner_apply, inner_smul_right, Finset.mul_sum]

@[simp, grind =]
theorem matrixInner_smul_right (c : ℂ) (f g : MatrixL2 G μ s r) :
    matrixInner f (c • g) = star c • matrixInner f g := by
  ext i k
  simp [matrixInner_apply, inner_smul_left, Finset.mul_sum]

/-- Conjugate-transpose symmetry `(matrixInner g f)ᴴ = matrixInner f g`. -/
@[simp, grind =]
theorem matrixInner_conjTranspose (f g : MatrixL2 G μ s r) :
    (matrixInner g f)ᴴ = matrixInner f g := by
  ext i k
  simp [matrixInner_apply, Matrix.conjTranspose_apply]

/-- Trace of the matrix-valued inner product recovers the scalar Hilbert-space inner product:
`(matrixInner f g).trace = ⟪g, f⟫_ℂ`. -/
@[simp, grind =]
theorem trace_matrixInner (f g : MatrixL2 G μ s r) :
    (matrixInner f g).trace = ⟪g, f⟫_ℂ := by
  rw [Matrix.trace]
  simp only [Matrix.diag_apply, matrixInner_apply, ← Matrix.frobenius_inner_def,
    inner_matrixL2EntryEquiv]

/-- The real part of `(matrixInner f f).trace` equals the squared Frobenius norm `‖f‖ ^ 2`. -/
theorem re_trace_matrixInner_self (f : MatrixL2 G μ s r) :
    RCLike.re (matrixInner f f).trace = ‖f‖ ^ 2 := by
  rw [trace_matrixInner, inner_self_eq_norm_sq]

/-- The Frobenius norm of `f : MatrixL2 G μ s r` equals `√(re (tr (matrixInner f f)))`. -/
theorem norm_eq_sqrt_re_trace_matrixInner (f : MatrixL2 G μ s r) :
    ‖f‖ = Real.sqrt (RCLike.re (matrixInner f f).trace) := by
  rw [re_trace_matrixInner_self, Real.sqrt_sq (norm_nonneg f)]

/-- Sharp Frobenius Cauchy–Schwarz inequality `‖matrixInner f g‖ ≤ ‖f‖ * ‖g‖`. -/
theorem norm_matrixInner_le (f g : MatrixL2 G μ s r) :
    ‖matrixInner f g‖ ≤ ‖f‖ * ‖g‖ := by
  rw [matrixInner_def]
  have hfn : MemLp (fun x ↦ ‖f x‖) 2 μ := (Lp.memLp f).norm
  have hgn : MemLp (fun x ↦ ‖g x‖) 2 μ := (Lp.memLp g).norm
  let uf : Lp ℝ 2 μ := hfn.toLp (fun x ↦ ‖f x‖)
  let ug : Lp ℝ 2 μ := hgn.toLp (fun x ↦ ‖g x‖)
  have huf : ‖uf‖ = ‖f‖ := by
    rw [Lp.norm_toLp, Lp.norm_def]
    congr 1
    exact eLpNorm_norm (⇑f) (Lp.aestronglyMeasurable f)
  have hug : ‖ug‖ = ‖g‖ := by
    rw [Lp.norm_toLp, Lp.norm_def]
    congr 1
    exact eLpNorm_norm (⇑g) (Lp.aestronglyMeasurable g)
  calc
    ‖∫ x, f x * (g x)ᴴ ∂μ‖
      ≤ ∫ x, ‖f x * (g x)ᴴ‖ ∂μ := norm_integral_le_integral_norm _
    _ ≤ ∫ x, ‖f x‖ * ‖g x‖ ∂μ := by
        refine integral_mono_of_nonneg (Filter.Eventually.of_forall fun _ ↦ norm_nonneg _)
          (hfn.integrable_mul hgn) (Filter.Eventually.of_forall fun x ↦ ?_)
        exact (Matrix.frobenius_norm_mul (f x) (g x)ᴴ).trans_eq
          (by rw [Matrix.frobenius_norm_conjTranspose])
    _ = ⟪uf, ug⟫_ℝ := by
        rw [L2.inner_def]
        refine integral_congr_ae ?_
        filter_upwards [MemLp.coeFn_toLp hfn, MemLp.coeFn_toLp hgn] with x hfx hgx
        simp [uf, ug, hfx, hgx, mul_comm]
    _ ≤ ‖uf‖ * ‖ug‖ := real_inner_le_norm uf ug
    _ = ‖f‖ * ‖g‖ := by rw [huf, hug]

/-- Dimensional Frobenius Cauchy–Schwarz bound `‖matrixInner f g‖ ≤ r * s * ‖f‖ * ‖g‖`, valid for
all `s, r : ℕ`. -/
theorem norm_matrixInner_le_mul_dim (f g : MatrixL2 G μ s r) :
    ‖matrixInner f g‖ ≤ (r : ℝ) * (s : ℝ) * ‖f‖ * ‖g‖ := by
  rcases Nat.eq_zero_or_pos s with rfl | hs
  · have hzero : matrixInner f g = 0 := Subsingleton.elim _ _
    simp [hzero]
  · rcases Nat.eq_zero_or_pos r with rfl | hr
    · have hf : f = 0 := by
        rw [Lp.ext_iff]
        filter_upwards [Lp.coeFn_zero (Matrix (Fin s) (Fin 0) ℂ) 2 μ] with x _
        exact Subsingleton.elim _ _
      simp [hf]
    · have hrs : (1 : ℝ) ≤ (r : ℝ) * (s : ℝ) := by
        have hr1 : (1 : ℝ) ≤ r := by exact_mod_cast hr
        have hs1 : (1 : ℝ) ≤ s := by exact_mod_cast hs
        nlinarith
      calc
        ‖matrixInner f g‖ ≤ ‖f‖ * ‖g‖ := norm_matrixInner_le f g
        _ = 1 * (‖f‖ * ‖g‖) := (one_mul _).symm
        _ ≤ ((r : ℝ) * (s : ℝ)) * (‖f‖ * ‖g‖) :=
            mul_le_mul_of_nonneg_right hrs (by positivity)
        _ = (r : ℝ) * (s : ℝ) * ‖f‖ * ‖g‖ := by ring

/-- Continuity (`Tendsto`) of `matrixInner` in its first argument. -/
theorem tendsto_matrixInner_left {ι' : Type*} {l : Filter ι'}
    {F : ι' → MatrixL2 G μ s r} {f : MatrixL2 G μ s r}
    (hF : Tendsto F l (𝓝 f)) (g : MatrixL2 G μ s r) :
    Tendsto (fun k ↦ matrixInner (F k) g) l (𝓝 (matrixInner f g)) := by
  rw [tendsto_iff_norm_sub_tendsto_zero] at hF ⊢
  refine squeeze_zero (fun _ ↦ norm_nonneg _) (fun k ↦ ?_)
    (by simpa using hF.mul_const ‖g‖)
  rw [← matrixInner_sub_left]
  exact norm_matrixInner_le _ _

/-- Continuity (`Tendsto`) of `matrixInner` in its second argument. -/
theorem tendsto_matrixInner_right {ι' : Type*} {l : Filter ι'}
    {F : ι' → MatrixL2 G μ s r} {g : MatrixL2 G μ s r}
    (f : MatrixL2 G μ s r) (hF : Tendsto F l (𝓝 g)) :
    Tendsto (fun k ↦ matrixInner f (F k)) l (𝓝 (matrixInner f g)) := by
  rw [tendsto_iff_norm_sub_tendsto_zero] at hF ⊢
  refine squeeze_zero (fun _ ↦ norm_nonneg _) (fun k ↦ ?_)
    (by simpa using hF.const_mul ‖f‖)
  rw [← matrixInner_sub_right]
  exact norm_matrixInner_le _ _

end ModuleAndMatrixInner

/-! ### 3. Matrix-valued adjointability, algebraic closure, and left $M_s(\mathbb{C})$-linearity -/

section Adjointable

variable {G : Type*} [MeasurableSpace G] {μ : Measure G} {s r : ℕ}

/-- A bounded `ℂ`-linear operator `U` on `MatrixL2 G μ s r` is adjointable with respect to the
matrix-valued inner product if `matrixInner (U f) g = matrixInner f ((U†) g)` for all `f, g`,
where `U†` is the Hilbert-space adjoint of `U`. -/
def IsMatrixAdjointable (U : MatrixL2 G μ s r →L[ℂ] MatrixL2 G μ s r) : Prop :=
  ∀ f g : MatrixL2 G μ s r, matrixInner (U f) g = matrixInner f ((U†) g)

/-- Definitional formula for `MeasureTheory.IsMatrixAdjointable`. -/
theorem isMatrixAdjointable_def (U : MatrixL2 G μ s r →L[ℂ] MatrixL2 G μ s r) :
    IsMatrixAdjointable U =
      ∀ f g : MatrixL2 G μ s r, matrixInner (U f) g = matrixInner f ((U†) g) := rfl

/-- Characterization of `MeasureTheory.IsMatrixAdjointable`. -/
@[simp, grind =]
theorem isMatrixAdjointable_iff {U : MatrixL2 G μ s r →L[ℂ] MatrixL2 G μ s r} :
    IsMatrixAdjointable U ↔
      ∀ f g : MatrixL2 G μ s r, matrixInner (U f) g = matrixInner f ((U†) g) := Iff.rfl

/-- `1` is adjointable with respect to the matrix-valued inner product. -/
theorem isMatrixAdjointable_one :
    IsMatrixAdjointable (1 : MatrixL2 G μ s r →L[ℂ] MatrixL2 G μ s r) := fun f g ↦ by
  rw [ContinuousLinearMap.adjoint_one]
  rfl

/-- `ContinuousLinearMap.id` is adjointable with respect to the matrix-valued inner product. -/
theorem isMatrixAdjointable_id :
    IsMatrixAdjointable (ContinuousLinearMap.id ℂ (MatrixL2 G μ s r)) :=
  isMatrixAdjointable_one

/-- `0` is adjointable with respect to the matrix-valued inner product. -/
theorem isMatrixAdjointable_zero :
    IsMatrixAdjointable (0 : MatrixL2 G μ s r →L[ℂ] MatrixL2 G μ s r) := fun f g ↦ by
  rw [map_zero, zero_apply, zero_apply, matrixInner_zero_left, matrixInner_zero_right]

/-- A bounded linear operator is matrix-adjointable if and only if its Hilbert adjoint is
matrix-adjointable. -/
theorem IsMatrixAdjointable.adjoint {U : MatrixL2 G μ s r →L[ℂ] MatrixL2 G μ s r} :
    IsMatrixAdjointable (U†) ↔ IsMatrixAdjointable U := by
  constructor <;> intro h f g
  · rw [← matrixInner_conjTranspose (U f) g, ← ContinuousLinearMap.adjoint_adjoint U,
      ← h g f, ContinuousLinearMap.adjoint_adjoint, matrixInner_conjTranspose]
  · rw [← matrixInner_conjTranspose ((U†) f) g, ← h g f, ContinuousLinearMap.adjoint_adjoint,
      matrixInner_conjTranspose]

/-- Matrix-adjointable operators are closed under addition. -/
theorem IsMatrixAdjointable.add {U V : MatrixL2 G μ s r →L[ℂ] MatrixL2 G μ s r}
    (hU : IsMatrixAdjointable U) (hV : IsMatrixAdjointable V) :
    IsMatrixAdjointable (U + V) := fun f g ↦ by
  rw [add_apply, matrixInner_add_left, map_add, add_apply, matrixInner_add_right, hU f g, hV f g]

/-- Matrix-adjointable operators are closed under negation. -/
theorem IsMatrixAdjointable.neg {U : MatrixL2 G μ s r →L[ℂ] MatrixL2 G μ s r}
    (hU : IsMatrixAdjointable U) :
    IsMatrixAdjointable (-U) := fun f g ↦ by
  rw [neg_apply, matrixInner_neg_left, map_neg, neg_apply, matrixInner_neg_right, hU f g]

/-- Matrix-adjointable operators are closed under subtraction. -/
theorem IsMatrixAdjointable.sub {U V : MatrixL2 G μ s r →L[ℂ] MatrixL2 G μ s r}
    (hU : IsMatrixAdjointable U) (hV : IsMatrixAdjointable V) :
    IsMatrixAdjointable (U - V) := by
  rw [sub_eq_add_neg]
  exact hU.add hV.neg

/-- Matrix-adjointable operators are closed under `ℂ`-scalar multiplication. -/
theorem IsMatrixAdjointable.smul {U : MatrixL2 G μ s r →L[ℂ] MatrixL2 G μ s r}
    (c : ℂ) (hU : IsMatrixAdjointable U) :
    IsMatrixAdjointable (c • U) := fun f g ↦ by
  rw [smul_apply, matrixInner_smul_left, map_smulₛₗ, smul_apply, matrixInner_smul_right,
    hU f g, RCLike.star_def, starRingEnd_self_apply]

/-- Matrix-adjointable operators are closed under composition. -/
theorem IsMatrixAdjointable.comp {U V : MatrixL2 G μ s r →L[ℂ] MatrixL2 G μ s r}
    (hU : IsMatrixAdjointable U) (hV : IsMatrixAdjointable V) :
    IsMatrixAdjointable (U.comp V) := fun f g ↦ by
  rw [ContinuousLinearMap.comp_apply, hU (V f) g, hV f ((U†) g),
    ContinuousLinearMap.adjoint_comp, ContinuousLinearMap.comp_apply]

/-- Matrix-adjointable operators are closed under operator multiplication. -/
theorem IsMatrixAdjointable.mul {U V : MatrixL2 G μ s r →L[ℂ] MatrixL2 G μ s r}
    (hU : IsMatrixAdjointable U) (hV : IsMatrixAdjointable V) :
    IsMatrixAdjointable (U * V) :=
  hU.comp hV

/-- Matrix-adjointable operators are closed under natural powers. -/
theorem IsMatrixAdjointable.pow {U : MatrixL2 G μ s r →L[ℂ] MatrixL2 G μ s r}
    (hU : IsMatrixAdjointable U) (n : ℕ) :
    IsMatrixAdjointable (U ^ n) := by
  induction n with
  | zero =>
    rw [pow_zero]
    exact isMatrixAdjointable_one
  | succ k ih =>
    rw [pow_succ]
    exact ih.mul hU

/-- Every complex polynomial in a matrix-adjointable operator is matrix-adjointable. -/
theorem IsMatrixAdjointable.aeval {U : MatrixL2 G μ s r →L[ℂ] MatrixL2 G μ s r}
    (hU : IsMatrixAdjointable U) (p : Polynomial ℂ) :
    IsMatrixAdjointable (Polynomial.aeval U p) := by
  induction p using Polynomial.induction_on' with
  | add p q hp hq =>
    rw [map_add]
    exact hp.add hq
  | monomial n c =>
    rw [Polynomial.aeval_monomial, Algebra.algebraMap_eq_smul_one, smul_mul_assoc, one_mul]
    exact (hU.pow n).smul c

/-- Strong-operator-topology closure: if `A k` is matrix-adjointable for all `k`, `A k x → T x` for
all `x`, and `(A k)† y → (T†) y` for all `y` along a nontrivial filter `l`, then `T` is
matrix-adjointable. -/
theorem isMatrixAdjointable_of_tendsto_apply {ι' : Type*} {l : Filter ι'} [l.NeBot]
    {A : ι' → MatrixL2 G μ s r →L[ℂ] MatrixL2 G μ s r}
    {T : MatrixL2 G μ s r →L[ℂ] MatrixL2 G μ s r}
    (hA : ∀ k, IsMatrixAdjointable (A k))
    (hT : ∀ x, Tendsto (fun k ↦ A k x) l (𝓝 (T x)))
    (hT_adj : ∀ y, Tendsto (fun k ↦ ((A k)†) y) l (𝓝 ((T†) y))) :
    IsMatrixAdjointable T := fun f g ↦ by
  have h1 : Tendsto (fun k ↦ matrixInner (A k f) g) l (𝓝 (matrixInner (T f) g)) :=
    tendsto_matrixInner_left (hT f) g
  have h2 : Tendsto (fun k ↦ matrixInner f (((A k)†) g)) l (𝓝 (matrixInner f ((T†) g))) :=
    tendsto_matrixInner_right f (hT_adj g)
  have heq : (fun k ↦ matrixInner (A k f) g) = fun k ↦ matrixInner f (((A k)†) g) :=
    funext fun k ↦ hA k f g
  rw [heq] at h1
  exact tendsto_nhds_unique h1 h2

/-- Every matrix-adjointable bounded linear operator commutes with left multiplication by matrices
in `Matrix (Fin s) (Fin s) ℂ`. -/
theorem IsMatrixAdjointable.map_matrix_smul {T : MatrixL2 G μ s r →L[ℂ] MatrixL2 G μ s r}
    (hT : IsMatrixAdjointable T) (M : Matrix (Fin s) (Fin s) ℂ) (f : MatrixL2 G μ s r) :
    T (M • f) = M • T f := by
  refine ext_inner_left ℂ fun g ↦ ?_
  rw [← trace_matrixInner, hT (M • f) g, matrixInner_matrix_smul_left, ← hT f g,
    ← matrixInner_matrix_smul_left, trace_matrixInner]

/-- A bounded `ℂ`-linear operator on `MatrixL2 G μ s r` is matrix-adjointable if and only if it is
left `Matrix (Fin s) (Fin s) ℂ`-linear. -/
theorem isMatrixAdjointable_iff_map_matrix_smul
    {T : MatrixL2 G μ s r →L[ℂ] MatrixL2 G μ s r} :
    IsMatrixAdjointable T ↔
      ∀ (M : Matrix (Fin s) (Fin s) ℂ) (f : MatrixL2 G μ s r), T (M • f) = M • T f := by
  refine ⟨fun hT M f ↦ hT.map_matrix_smul M f, fun hM f g ↦ ?_⟩
  ext i k
  have htr : ∀ M : Matrix (Fin s) (Fin s) ℂ,
      (M * matrixInner (T f) g).trace = (M * matrixInner f ((T†) g)).trace := fun M ↦ by
    calc
      (M * matrixInner (T f) g).trace = (matrixInner (M • T f) g).trace := by
        rw [matrixInner_matrix_smul_left]
      _ = (matrixInner (T (M • f)) g).trace := by rw [hM M f]
      _ = ⟪g, T (M • f)⟫_ℂ := trace_matrixInner _ _
      _ = ⟪(T†) g, M • f⟫_ℂ := (ContinuousLinearMap.adjoint_inner_left T (M • f) g).symm
      _ = (matrixInner (M • f) ((T†) g)).trace := (trace_matrixInner _ _).symm
      _ = (M * matrixInner f ((T†) g)).trace := by rw [matrixInner_matrix_smul_left]
  have hsingle : ∀ A : Matrix (Fin s) (Fin s) ℂ,
      (Matrix.single k i (1 : ℂ) * A).trace = A i k := fun A ↦ by
    simp only [Matrix.trace, Matrix.diag_apply, Matrix.mul_apply]
    rw [Finset.sum_eq_single k]
    · rw [Finset.sum_eq_single i]
      · simp
      · intro j _ hj
        simp [Matrix.single, hj.symm]
      · simp
    · intro l _ hl
      exact Finset.sum_eq_zero fun j _ ↦ by simp [Matrix.single, hl.symm]
    · simp
  rw [← hsingle (matrixInner (T f) g), ← hsingle (matrixInner f ((T†) g)),
    htr (Matrix.single k i 1)]

/-- The inverse of a matrix-adjointable continuous linear equivalence is matrix-adjointable. -/
theorem IsMatrixAdjointable.symm (e : MatrixL2 G μ s r ≃L[ℂ] MatrixL2 G μ s r)
    (he : IsMatrixAdjointable (e : MatrixL2 G μ s r →L[ℂ] MatrixL2 G μ s r)) :
    IsMatrixAdjointable (e.symm : MatrixL2 G μ s r →L[ℂ] MatrixL2 G μ s r) := by
  rw [isMatrixAdjointable_iff_map_matrix_smul]
  intro M f
  apply e.injective
  have h1 : (e : MatrixL2 G μ s r →L[ℂ] MatrixL2 G μ s r)
      ((e.symm : MatrixL2 G μ s r →L[ℂ] MatrixL2 G μ s r) (M • f)) = M • f :=
    e.apply_symm_apply (M • f)
  have h2 : (e : MatrixL2 G μ s r →L[ℂ] MatrixL2 G μ s r)
      (M • (e.symm : MatrixL2 G μ s r →L[ℂ] MatrixL2 G μ s r) f) = M • f := by
    rw [he.map_matrix_smul]
    exact congrArg (M • ·) (e.apply_symm_apply f)
  exact h1.trans h2.symm

/-- The inverse of an invertible matrix-adjointable operator is matrix-adjointable. -/
theorem IsMatrixAdjointable.unit_inv {U : MatrixL2 G μ s r →L[ℂ] MatrixL2 G μ s r}
    (hU : IsUnit U) (h : IsMatrixAdjointable U) :
    IsMatrixAdjointable (↑hU.unit⁻¹ : MatrixL2 G μ s r →L[ℂ] MatrixL2 G μ s r) := by
  rw [isMatrixAdjointable_iff_map_matrix_smul]
  intro M f
  let V : MatrixL2 G μ s r →L[ℂ] MatrixL2 G μ s r := ↑hU.unit⁻¹
  have hleft : ∀ x, U (V x) = x := fun x ↦ by
    have hmul : (U * V) x = (1 : MatrixL2 G μ s r →L[ℂ] MatrixL2 G μ s r) x :=
      congrArg (fun T ↦ T x) hU.mul_val_inv
    simpa only [mul_apply_eq_comp, ContinuousLinearMap.comp_apply, one_apply_eq_self] using hmul
  have hright : ∀ x, V (U x) = x := fun x ↦ by
    have hmul : (V * U) x = (1 : MatrixL2 G μ s r →L[ℂ] MatrixL2 G μ s r) x :=
      congrArg (fun T ↦ T x) hU.val_inv_mul
    simpa only [mul_apply_eq_comp, ContinuousLinearMap.comp_apply, one_apply_eq_self] using hmul
  change V (M • f) = M • V f
  rw [← hleft f, ← h.map_matrix_smul M (V f), hright, hleft]

end Adjointable

end Papers.arxiv_2410_09446
