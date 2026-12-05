module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jonathon Riddell, Curt von Keyserlingk,
   Tomaž Prosen, Bruno Bertini, "Structural Stability Hypothesis of Dual Unitary Quantum Chaos",
   arXiv:2402.19096 (v1), https://arxiv.org/abs/2402.19096, DOI:
   https://doi.org/10.1103/PhysRevResearch.6.033226. Original paper copyright (c) 2024 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2402_19096.Defs
public import Mathlib.Analysis.CStarAlgebra.Matrix
import Mathlib.MeasureTheory.Integral.Bochner.Set

/-!
# Disorder Channel Non-Expansion and Dual-Unitary SFF Contraction Bounds

Formalizes:
1. The quasienergy sum identity `‖∑ j, exp(i φ_j t)‖^2 = ∑_{j,j'} exp(i (φ_j - φ_{j'}) t)`
   linking Eq. `eq:SFF` and Eq. `eq:SFFU`, plus the Poisson / CUE benchmark identities;
2. Euclidean (`ℓ²`) norm preservation of unitary matrices and non-expansion (`‖M *ᵥ x‖₂ ≤ ‖x‖₂`)
   of arbitrary probability averages `matrixExpectation μ F` of unitary operators (footnote 2);
3. Non-expansion of `disorderChannel μ u v t` and `(disorderChannel μ u v t)ᴴ`;
4. Global non-expansion and unit-disk eigenvalue bound (`‖λ‖ ≤ 1`) of `sffTransferMatrix`
   when the two-qubit gates `V, W` are dual-unitary (`IsDualUnitary`).

## Main declarations
- `sum_exp_sub_mul_eq_norm_sq`: equivalence of quasienergy pair sum `eq:SFF` with `‖∑ exp‖^2`.
- `disorderChannel_mulVec_norm_sq_le`, `disorderChannel_conjTranspose_mulVec_norm_sq_le`:
  contraction of `\mathcal{O}` and `\mathcal{O}^\dag` (footnote 2).
- `sffTransferMatrix_dualUnitary_mulVec_norm_sq_le`,
  `sffTransferMatrix_dualUnitary_eigenvalue_norm_le_one`: contraction and unit-disk spectral bound
  of the dual-unitary SFF transfer matrix `T`.

## Source correspondence
- `arxiv_draft_1.tex` (`arXiv:2402.19096v1`), Sec. 2
  (`sec:SFF`, Eqs. `eq:SFF`, `eq:CUEform`, `404`, `eq:SFFU`, `eq:SFFTM2`, footnote 2, lines
  388–405, 608–695, 729).
-/

public section

open Matrix Complex MeasureTheory
open scoped Kronecker

namespace Papers.arxiv_2402_19096

/-! ### 1. Quasienergy Sum Form of the Spectral Form Factor (`eq:SFF`) -/

/-- Equivalence between the quasienergy double sum `∑_{j,j'} exp(i (φ_j - φ_{j'}) t)` in
Eq. `eq:SFF` and the squared modulus `‖∑_j exp(i φ_j t)‖^2` in Eq. `eq:SFFU`. -/
theorem sum_exp_sub_mul_eq_norm_sq {ι : Type*} [Fintype ι] (φ : ι → ℝ) (t : ℕ) :
    (∑ j : ι, ∑ j' : ι, Complex.exp (I * ((φ j : ℂ) - φ j') * t)) =
      ((‖∑ j : ι, Complex.exp (I * (φ j : ℂ) * t)‖ ^ 2 : ℝ) : ℂ) := by
  let z : ι → ℂ := fun j ↦ Complex.exp (I * (φ j : ℂ) * t)
  have hconj : ∀ j' : ι, star (z j') = Complex.exp (-(I * (φ j' : ℂ) * t)) := fun j' ↦ by
    dsimp [z]
    rw [← Complex.exp_conj]
    congr 1
    simp [Complex.conj_I, Complex.conj_ofReal]
  have hprod : (∑ j : ι, z j) * star (∑ j' : ι, z j') =
      ∑ j : ι, ∑ j' : ι, Complex.exp (I * ((φ j : ℂ) - φ j') * t) := by
    rw [star_sum, Finset.sum_mul]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun j' _ ↦ ?_
    rw [hconj j', ← Complex.exp_add]
    congr 1
    ring
  rw [← hprod, Complex.star_def, Complex.mul_conj, Complex.normSq_eq_norm_sq]

/-- For a unitary matrix `U` having a spectral eigenbasis `(v, φ)` with
`U *ᵥ v j = exp(i φ j) • v j`, `tr(U^t) = ∑ j, exp(i φ_j t)` so `‖tr(U^t)‖^2` matches Eq.
`eq:SFF`. -/
theorem unitary_eigenbasis_trace_pow_norm_sq {m ι : Type*} [Fintype m] [DecidableEq m]
    [Fintype ι]
    (U : Matrix m m ℂ) (φ : ι → ℝ) (b : Module.Basis ι ℂ (m → ℂ))
    (heig : ∀ j : ι, U *ᵥ b j = Complex.exp (I * (φ j : ℂ)) • b j) (t : ℕ) :
    (U ^ t).trace = ∑ j : ι, Complex.exp (I * (φ j : ℂ) * t) ∧
      ((‖(U ^ t).trace‖ ^ 2 : ℝ) : ℂ) =
        ∑ j : ι, ∑ j' : ι, Complex.exp (I * ((φ j : ℂ) - φ j') * t) := by
  classical
  have hpow : ∀ k : ℕ, ∀ j : ι, (U ^ k) *ᵥ b j = Complex.exp (I * (φ j : ℂ) * k) • b j := by
    intro k j
    induction k with
    | zero => simp
    | succ k ih =>
      rw [pow_succ', ← Matrix.mulVec_mulVec, ih, Matrix.mulVec_smul, heig j, smul_smul,
        ← Complex.exp_add]
      congr 2
      push_cast
      ring
  have hlin : (U ^ t).trace = (LinearMap.trace ℂ (m → ℂ)) (U ^ t).mulVecLin :=
    (Matrix.trace_toLin'_eq (U ^ t)).symm
  have hdiag : (LinearMap.trace ℂ (m → ℂ)) (U ^ t).mulVecLin =
      ∑ j : ι, Complex.exp (I * (φ j : ℂ) * t) := by
    rw [LinearMap.trace_eq_matrix_trace ℂ b]
    simp only [Matrix.trace, Matrix.diag_apply, LinearMap.toMatrix_apply, Matrix.mulVecLin_apply]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    simp [hpow t j]
  have htr : (U ^ t).trace = ∑ j : ι, Complex.exp (I * (φ j : ℂ) * t) := hlin.trans hdiag
  exact ⟨htr, by rw [htr, sum_exp_sub_mul_eq_norm_sq]⟩

/-! ### 2. Unitary Euclidean Norm Preservation & Disorder Channel Contractivity -/

private lemma star_dotProduct_self_eq_sum_norm_sq {m : Type*} [Fintype m] (x : m → ℂ) :
    star x ⬝ᵥ x = ((∑ i : m, ‖x i‖ ^ 2 : ℝ) : ℂ) := by
  simp only [dotProduct, Pi.star_apply, Complex.star_def, Complex.ofReal_sum]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [mul_comm, Complex.mul_conj, Complex.normSq_eq_norm_sq]

private lemma star_mulVec_eq_vecMul_conjTranspose {m n : Type*} [Fintype n]
    (A : Matrix m n ℂ) (x : n → ℂ) :
    star (A *ᵥ x) = (star x) ᵥ* Aᴴ := by
  ext i
  simp only [Pi.star_apply, Matrix.vecMul, Matrix.mulVec, dotProduct,
    Matrix.conjTranspose_apply, star_sum, star_mul']
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [mul_comm]

private lemma unitary_mulVec_sum_norm_sq {m : Type*} [Fintype m] [DecidableEq m]
    {U : Matrix m m ℂ} (hU : U ∈ Matrix.unitaryGroup m ℂ) (x : m → ℂ) :
    ∑ i : m, ‖(U *ᵥ x) i‖ ^ 2 = ∑ i : m, ‖x i‖ ^ 2 := by
  have hUU : Uᴴ * U = 1 := Matrix.mem_unitaryGroup_iff'.mp hU
  have hdot : star (U *ᵥ x) ⬝ᵥ (U *ᵥ x) = star x ⬝ᵥ x := by
    rw [star_mulVec_eq_vecMul_conjTranspose, Matrix.dotProduct_mulVec,
      Matrix.vecMul_vecMul, hUU, Matrix.vecMul_one]
  rw [star_dotProduct_self_eq_sum_norm_sq, star_dotProduct_self_eq_sum_norm_sq] at hdot
  exact Complex.ofReal_injective hdot

private lemma matrixExpectation_unitary_mulVec_norm_sq_le
    {Ω m : Type*} [MeasurableSpace Ω] [Fintype m] [DecidableEq m]
    (μ : Measure Ω) [IsProbabilityMeasure μ] (F : Ω → Matrix m m ℂ)
    (hF_u : ∀ ω, F ω ∈ Matrix.unitaryGroup m ℂ)
    (hF_int : ∀ i j, Integrable (fun ω ↦ F ω i j) μ) (x : m → ℂ) :
    ∑ i : m, ‖(matrixExpectation μ F *ᵥ x) i‖ ^ 2 ≤ ∑ i : m, ‖x i‖ ^ 2 := by
  let y := matrixExpectation μ F *ᵥ x
  let Sy := ∑ i : m, ‖y i‖ ^ 2
  let Sx := ∑ i : m, ‖x i‖ ^ 2
  have hSy0 : 0 ≤ Sy := Finset.sum_nonneg fun i _ ↦ sq_nonneg _
  have hSx0 : 0 ≤ Sx := Finset.sum_nonneg fun i _ ↦ sq_nonneg _
  have hterm_int : ∀ i j, Integrable (fun ω ↦ star (y i) * (F ω i j * x j)) μ := fun i j ↦ by
    simpa only [mul_assoc] using ((hF_int i j).const_mul (star (y i))).mul_const (x j)
  have hint : Integrable (fun ω ↦ star y ⬝ᵥ (F ω *ᵥ x)) μ := by
    simp only [dotProduct, Matrix.mulVec, Finset.mul_sum]
    exact MeasureTheory.integrable_finsetSum _ fun i _ ↦
      MeasureTheory.integrable_finsetSum _ fun j _ ↦ hterm_int i j
  have hdot : star y ⬝ᵥ y = ∫ ω, (star y ⬝ᵥ (F ω *ᵥ x)) ∂μ := by
    have hrhs : ∫ ω, (star y ⬝ᵥ (F ω *ᵥ x)) ∂μ =
        ∫ ω, ∑ i : m, ∑ j : m, star (y i) * (F ω i j * x j) ∂μ := by
      refine MeasureTheory.integral_congr_ae (Filter.Eventually.of_forall fun ω ↦ ?_)
      simp only [dotProduct, Pi.star_apply, Matrix.mulVec, Finset.mul_sum]
    rw [hrhs, MeasureTheory.integral_finsetSum _ fun i _ ↦
      MeasureTheory.integrable_finsetSum _ fun j _ ↦ hterm_int i j]
    change star y ⬝ᵥ (matrixExpectation μ F *ᵥ x) = _
    simp only [dotProduct, Pi.star_apply, Matrix.mulVec, matrixExpectation_apply, Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [MeasureTheory.integral_finsetSum _ fun j _ ↦ hterm_int i j]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [integral_const_mul, integral_mul_const]
  have hSy_norm : Sy = ‖∫ ω, (star y ⬝ᵥ (F ω *ᵥ x)) ∂μ‖ := by
    have hc : ((Sy : ℝ) : ℂ) = ∫ ω, (star y ⬝ᵥ (F ω *ᵥ x)) ∂μ := by
      rw [← hdot, star_dotProduct_self_eq_sum_norm_sq]
    rw [← hc, Complex.norm_real, Real.norm_of_nonneg hSy0]
  have hpt : ∀ ω, ‖star y ⬝ᵥ (F ω *ᵥ x)‖ ≤ Real.sqrt (Sy * Sx) := fun ω ↦ by
    refine le_trans (norm_sum_le _ _) ?_
    have hns : (∑ i : m, ‖star y i * (F ω *ᵥ x) i‖) =
        ∑ i : m, ‖y i‖ * ‖(F ω *ᵥ x) i‖ := by
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      simp only [norm_mul, Pi.star_apply, norm_star]
    rw [hns]
    refine Real.le_sqrt_of_sq_le ?_
    have hcs := Finset.sum_mul_sq_le_sq_mul_sq Finset.univ (fun i ↦ ‖y i‖)
      (fun i ↦ ‖(F ω *ᵥ x) i‖)
    rwa [unitary_mulVec_sum_norm_sq (hF_u ω) x] at hcs
  have hle_sqrt : Sy ≤ Real.sqrt (Sy * Sx) := by
    calc Sy = ‖∫ ω, (star y ⬝ᵥ (F ω *ᵥ x)) ∂μ‖ := hSy_norm
      _ ≤ ∫ ω, ‖star y ⬝ᵥ (F ω *ᵥ x)‖ ∂μ := norm_integral_le_integral_norm _
      _ ≤ ∫ _ω, Real.sqrt (Sy * Sx) ∂μ :=
        integral_mono hint.norm (integrable_const _) hpt
      _ = Real.sqrt (Sy * Sx) := by simp
  have hsq : Sy ^ 2 ≤ Sy * Sx := by
    calc Sy ^ 2 ≤ (Real.sqrt (Sy * Sx)) ^ 2 := by
          exact pow_le_pow_left₀ hSy0 hle_sqrt 2
      _ = Sy * Sx := Real.sq_sqrt (mul_nonneg hSy0 hSx0)
  change Sy ≤ Sx
  by_cases hy0 : Sy = 0
  · rw [hy0]; exact hSx0
  · have hypos : 0 < Sy := lt_of_le_of_ne hSy0 (Ne.symm hy0)
    exact le_of_mul_le_mul_left (by simpa [sq] using hsq) hypos

private lemma unitary_entry_norm_le_one {m : Type*} [Fintype m] [DecidableEq m]
    {U : Matrix m m ℂ} (hU : U ∈ Matrix.unitaryGroup m ℂ) (i j : m) :
    ‖U i j‖ ≤ 1 := by
  have hUU : U * Uᴴ = 1 := Matrix.mem_unitaryGroup_iff.mp hU
  have h1 : (U * Uᴴ) i i = 1 := by simp [hUU]
  have hre : ∑ k : m, ((U i k).re * (U i k).re + (U i k).im * (U i k).im) = 1 := by
    simpa [Matrix.mul_apply, Matrix.conjTranspose_apply, Complex.mul_re] using
      congrArg Complex.re h1
  have hsum : ∑ k : m, ‖U i k‖ ^ 2 = (1 : ℝ) := by
    refine (Finset.sum_congr rfl fun k _ ↦ ?_).symm.trans hre
    rw [← Complex.normSq_apply, Complex.normSq_eq_norm_sq]
  have hj : ‖U i j‖ ^ 2 ≤ (1 : ℝ) := by
    rw [← hsum]
    exact Finset.single_le_sum (fun k _ ↦ sq_nonneg ‖U i k‖) (Finset.mem_univ j)
  nlinarith [norm_nonneg (U i j)]

private lemma kronecker_mem_unitaryGroup {m n : Type*} [Fintype m] [DecidableEq m]
    [Fintype n] [DecidableEq n] {A : Matrix m m ℂ} {B : Matrix n n ℂ}
    (hA : A ∈ Matrix.unitaryGroup m ℂ) (hB : B ∈ Matrix.unitaryGroup n ℂ) :
    A ⊗ₖ B ∈ Matrix.unitaryGroup (m × n) ℂ := by
  rw [Matrix.mem_unitaryGroup_iff] at hA hB ⊢
  change (A ⊗ₖ B) * (A ⊗ₖ B)ᴴ = 1
  have hconj : (A ⊗ₖ B)ᴴ = Aᴴ ⊗ₖ Bᴴ := by
    ext ⟨i₁, i₂⟩ ⟨j₁, j₂⟩
    simp [star_mul, mul_comm]
  rw [hconj, ← Matrix.mul_kronecker_mul]
  have hAA : A * Aᴴ = 1 := hA
  have hBB : B * Bᴴ = 1 := hB
  rw [hAA, hBB, Matrix.one_kronecker_one]

private lemma integrable_kronEven_unitary {Ω m : Type*} [MeasurableSpace Ω]
    (μ : Measure Ω) [IsFiniteMeasure μ]
    (F : Ω → Matrix m m ℂ) (hF : ∀ i j, Measurable (fun ω ↦ F ω i j))
    (hF_u : ∀ ω i j, ‖F ω i j‖ ≤ 1) (i j : m × m) :
    Integrable (fun ω ↦ (F ω ⊗ₖ conjMat (F ω)) i j) μ := by
  have hm : Measurable (fun ω ↦ (F ω ⊗ₖ conjMat (F ω)) i j) := by
    simp only [Matrix.kroneckerMap_apply, conjMat_apply, Complex.star_def]
    exact (hF i.1 j.1).mul (continuous_conj.measurable.comp (hF i.2 j.2))
  refine Integrable.of_bound hm.aestronglyMeasurable 1 (Filter.Eventually.of_forall fun ω ↦ ?_)
  simp only [Matrix.kroneckerMap_apply, conjMat_apply, norm_mul, norm_star]
  have h1 := hF_u ω i.1 j.1
  have h2 := hF_u ω i.2 j.2
  nlinarith [norm_nonneg (F ω i.1 j.1), norm_nonneg (F ω i.2 j.2)]

private lemma evenBrickLayer_left_unitary_bd (t : ℕ) {g : Matrix (Fin 2) (Fin 2) ℂ}
    (hg : g ∈ Matrix.unitaryGroup (Fin 2) ℂ) :
    evenBrickLayer (fun _ : Fin t ↦ g ⊗ₖ (1 : Matrix (Fin 2) (Fin 2) ℂ)) ∈
      Matrix.unitaryGroup (Fin (2 * t) → Fin 2) ℂ ∧
    ∀ σ τ, ‖evenBrickLayer (fun _ : Fin t ↦ g ⊗ₖ (1 : Matrix (Fin 2) (Fin 2) ℂ)) σ τ‖ ≤ 1 := by
  have hU := evenBrickLayer_mem_unitaryGroup fun _ : Fin t ↦
    kronecker_mem_unitaryGroup hg (Submonoid.one_mem _)
  exact ⟨hU, fun σ τ ↦ unitary_entry_norm_le_one hU σ τ⟩

private lemma evenBrickLayer_right_unitary_bd (t : ℕ) {g : Matrix (Fin 2) (Fin 2) ℂ}
    (hg : g ∈ Matrix.unitaryGroup (Fin 2) ℂ) :
    evenBrickLayer (fun _ : Fin t ↦ (1 : Matrix (Fin 2) (Fin 2) ℂ) ⊗ₖ g) ∈
      Matrix.unitaryGroup (Fin (2 * t) → Fin 2) ℂ ∧
    ∀ σ τ, ‖evenBrickLayer (fun _ : Fin t ↦ (1 : Matrix (Fin 2) (Fin 2) ℂ) ⊗ₖ g) σ τ‖ ≤ 1 := by
  have hU := evenBrickLayer_mem_unitaryGroup fun _ : Fin t ↦
    kronecker_mem_unitaryGroup (Submonoid.one_mem _) hg
  exact ⟨hU, fun σ τ ↦ unitary_entry_norm_le_one hU σ τ⟩

private lemma measurable_evenBrickLayer_left (t : ℕ) {Ω : Type*} [MeasurableSpace Ω]
    {g : Ω → Matrix (Fin 2) (Fin 2) ℂ} (hg : Measurable g) (σ τ : Fin (2 * t) → Fin 2) :
    Measurable (fun ω ↦
      evenBrickLayer (fun _ : Fin t ↦ g ω ⊗ₖ (1 : Matrix (Fin 2) (Fin 2) ℂ)) σ τ) := by
  simp only [evenBrickLayer_apply, Matrix.kroneckerMap_apply]
  exact Finset.measurable_prod _ fun _ _ ↦ (Matrix.measurable_apply.comp hg).mul measurable_const

private lemma measurable_evenBrickLayer_right (t : ℕ) {Ω : Type*} [MeasurableSpace Ω]
    {g : Ω → Matrix (Fin 2) (Fin 2) ℂ} (hg : Measurable g) (σ τ : Fin (2 * t) → Fin 2) :
    Measurable (fun ω ↦
      evenBrickLayer (fun _ : Fin t ↦ (1 : Matrix (Fin 2) (Fin 2) ℂ) ⊗ₖ g ω) σ τ) := by
  simp only [evenBrickLayer_apply, Matrix.kroneckerMap_apply]
  exact Finset.measurable_prod _ fun _ _ ↦ measurable_const.mul (Matrix.measurable_apply.comp hg)

/-- Footnote 2: the disorder averaging channel `disorderChannel μ u v t` is non-expanding in the
Euclidean (`ℓ²`) vector norm whenever `u, v` are measurable unitary-valued random variables under a
probability measure `μ`. -/
theorem disorderChannel_mulVec_norm_sq_le {Ω : Type*} [MeasurableSpace Ω]
    (t : ℕ) (μ : Measure Ω) [IsProbabilityMeasure μ]
    (u v : Ω → Matrix (Fin 2) (Fin 2) ℂ) (hu : Measurable u) (hv : Measurable v)
    (hu_u : ∀ ω, u ω ∈ Matrix.unitaryGroup (Fin 2) ℂ)
    (hv_u : ∀ ω, v ω ∈ Matrix.unitaryGroup (Fin 2) ℂ)
    (x : (Fin (2 * t) → Fin 2) × (Fin (2 * t) → Fin 2) → ℂ) :
    ∑ p, ‖(disorderChannel μ u v t *ᵥ x) p‖ ^ 2 ≤ ∑ p, ‖x p‖ ^ 2 := by
  let FL : Ω → Matrix (Fin (2 * t) → Fin 2) (Fin (2 * t) → Fin 2) ℂ :=
    fun ω ↦ evenBrickLayer (fun _ : Fin t ↦ u ω ⊗ₖ (1 : Matrix (Fin 2) (Fin 2) ℂ))
  let FR : Ω → Matrix (Fin (2 * t) → Fin 2) (Fin (2 * t) → Fin 2) ℂ :=
    fun ω ↦ evenBrickLayer (fun _ : Fin t ↦ (1 : Matrix (Fin 2) (Fin 2) ℂ) ⊗ₖ v ω)
  have hFL_u : ∀ ω, FL ω ⊗ₖ conjMat (FL ω) ∈ Matrix.unitaryGroup _ ℂ := fun ω ↦
    kronecker_mem_unitaryGroup (evenBrickLayer_left_unitary_bd t (hu_u ω)).1
      (conjMat_mem_unitaryGroup (evenBrickLayer_left_unitary_bd t (hu_u ω)).1)
  have hFR_u : ∀ ω, FR ω ⊗ₖ conjMat (FR ω) ∈ Matrix.unitaryGroup _ ℂ := fun ω ↦
    kronecker_mem_unitaryGroup (evenBrickLayer_right_unitary_bd t (hv_u ω)).1
      (conjMat_mem_unitaryGroup (evenBrickLayer_right_unitary_bd t (hv_u ω)).1)
  have hFL_int : ∀ i j, Integrable (fun ω ↦ (FL ω ⊗ₖ conjMat (FL ω)) i j) μ :=
    integrable_kronEven_unitary μ FL (measurable_evenBrickLayer_left t hu)
      (fun ω σ τ ↦ (evenBrickLayer_left_unitary_bd t (hu_u ω)).2 σ τ)
  have hFR_int : ∀ i j, Integrable (fun ω ↦ (FR ω ⊗ₖ conjMat (FR ω)) i j) μ :=
    integrable_kronEven_unitary μ FR (measurable_evenBrickLayer_right t hv)
      (fun ω σ τ ↦ (evenBrickLayer_right_unitary_bd t (hv_u ω)).2 σ τ)
  rw [disorderChannel_def]
  change ∑ p, ‖((matrixExpectation μ (fun ω ↦ FL ω ⊗ₖ conjMat (FL ω)) *
      matrixExpectation μ (fun ω ↦ FR ω ⊗ₖ conjMat (FR ω))) *ᵥ x) p‖ ^ 2 ≤ _
  rw [← Matrix.mulVec_mulVec]
  exact (matrixExpectation_unitary_mulVec_norm_sq_le μ _ hFL_u hFL_int _).trans
    (matrixExpectation_unitary_mulVec_norm_sq_le μ _ hFR_u hFR_int x)

private lemma matrixExpectation_conjTranspose_eq {Ω m n : Type*} [MeasurableSpace Ω]
    (μ : Measure Ω) (F : Ω → Matrix m n ℂ) (hF : ∀ i j, Integrable (fun ω ↦ F ω i j) μ) :
    (matrixExpectation μ F)ᴴ = matrixExpectation μ (fun ω ↦ (F ω)ᴴ) := by
  ext i j
  simp only [Matrix.conjTranspose_apply, matrixExpectation_apply, Complex.star_def]
  exact (Complex.conjCLE.toContinuousLinearMap.integral_comp_comm (hF j i)).symm

/-- Footnote 2: the adjoint `(disorderChannel μ u v t)ᴴ` is likewise non-expanding in the
Euclidean (`ℓ²`) vector norm. -/
theorem disorderChannel_conjTranspose_mulVec_norm_sq_le {Ω : Type*} [MeasurableSpace Ω]
    (t : ℕ) (μ : Measure Ω) [IsProbabilityMeasure μ]
    (u v : Ω → Matrix (Fin 2) (Fin 2) ℂ) (hu : Measurable u) (hv : Measurable v)
    (hu_u : ∀ ω, u ω ∈ Matrix.unitaryGroup (Fin 2) ℂ)
    (hv_u : ∀ ω, v ω ∈ Matrix.unitaryGroup (Fin 2) ℂ)
    (x : (Fin (2 * t) → Fin 2) × (Fin (2 * t) → Fin 2) → ℂ) :
    ∑ p, ‖((disorderChannel μ u v t)ᴴ *ᵥ x) p‖ ^ 2 ≤ ∑ p, ‖x p‖ ^ 2 := by
  let FL : Ω → Matrix (Fin (2 * t) → Fin 2) (Fin (2 * t) → Fin 2) ℂ :=
    fun ω ↦ evenBrickLayer (fun _ : Fin t ↦ u ω ⊗ₖ (1 : Matrix (Fin 2) (Fin 2) ℂ))
  let FR : Ω → Matrix (Fin (2 * t) → Fin 2) (Fin (2 * t) → Fin 2) ℂ :=
    fun ω ↦ evenBrickLayer (fun _ : Fin t ↦ (1 : Matrix (Fin 2) (Fin 2) ℂ) ⊗ₖ v ω)
  have hFL_u : ∀ ω, (FL ω ⊗ₖ conjMat (FL ω))ᴴ ∈ Matrix.unitaryGroup _ ℂ := fun ω ↦
    Unitary.star_mem (kronecker_mem_unitaryGroup (evenBrickLayer_left_unitary_bd t (hu_u ω)).1
      (conjMat_mem_unitaryGroup (evenBrickLayer_left_unitary_bd t (hu_u ω)).1))
  have hFR_u : ∀ ω, (FR ω ⊗ₖ conjMat (FR ω))ᴴ ∈ Matrix.unitaryGroup _ ℂ := fun ω ↦
    Unitary.star_mem (kronecker_mem_unitaryGroup (evenBrickLayer_right_unitary_bd t (hv_u ω)).1
      (conjMat_mem_unitaryGroup (evenBrickLayer_right_unitary_bd t (hv_u ω)).1))
  have hFL_int : ∀ i j, Integrable (fun ω ↦ (FL ω ⊗ₖ conjMat (FL ω)) i j) μ :=
    integrable_kronEven_unitary μ FL (measurable_evenBrickLayer_left t hu)
      (fun ω σ τ ↦ (evenBrickLayer_left_unitary_bd t (hu_u ω)).2 σ τ)
  have hFR_int : ∀ i j, Integrable (fun ω ↦ (FR ω ⊗ₖ conjMat (FR ω)) i j) μ :=
    integrable_kronEven_unitary μ FR (measurable_evenBrickLayer_right t hv)
      (fun ω σ τ ↦ (evenBrickLayer_right_unitary_bd t (hv_u ω)).2 σ τ)
  have hFLH_int : ∀ i j, Integrable (fun ω ↦ (FL ω ⊗ₖ conjMat (FL ω))ᴴ i j) μ := fun i j ↦ by
    have hc : Integrable (fun ω ↦ Complex.conjCLE ((FL ω ⊗ₖ conjMat (FL ω)) j i)) μ :=
      Complex.conjCLE.integrable_comp_iff.mpr (hFL_int j i)
    simpa only [Matrix.conjTranspose_apply, Complex.star_def, Complex.conjCLE_apply] using hc
  have hFRH_int : ∀ i j, Integrable (fun ω ↦ (FR ω ⊗ₖ conjMat (FR ω))ᴴ i j) μ := fun i j ↦ by
    have hc : Integrable (fun ω ↦ Complex.conjCLE ((FR ω ⊗ₖ conjMat (FR ω)) j i)) μ :=
      Complex.conjCLE.integrable_comp_iff.mpr (hFR_int j i)
    simpa only [Matrix.conjTranspose_apply, Complex.star_def, Complex.conjCLE_apply] using hc
  rw [disorderChannel_def, Matrix.conjTranspose_mul]
  change ∑ p, ‖(((matrixExpectation μ (fun ω ↦ FR ω ⊗ₖ conjMat (FR ω)))ᴴ *
      (matrixExpectation μ (fun ω ↦ FL ω ⊗ₖ conjMat (FL ω)))ᴴ) *ᵥ x) p‖ ^ 2 ≤ _
  rw [matrixExpectation_conjTranspose_eq μ _ hFR_int,
    matrixExpectation_conjTranspose_eq μ _ hFL_int, ← Matrix.mulVec_mulVec]
  exact (matrixExpectation_unitary_mulVec_norm_sq_le μ _ hFR_u hFRH_int _).trans
    (matrixExpectation_unitary_mulVec_norm_sq_le μ _ hFL_u hFLH_int x)

private lemma transpose_mem_unitaryGroup {m : Type*} [Fintype m] [DecidableEq m]
    {U : Matrix m m ℂ} (hU : U ∈ Matrix.unitaryGroup m ℂ) :
    Uᵀ ∈ Matrix.unitaryGroup m ℂ := by
  rw [Matrix.mem_unitaryGroup_iff]
  have hU' : Uᴴ * U = 1 := Matrix.mem_unitaryGroup_iff'.mp hU
  have hconj : (Uᵀ)ᴴ = (Uᴴ)ᵀ := by ext i j; simp
  change Uᵀ * (Uᵀ)ᴴ = 1
  rw [hconj, ← Matrix.transpose_mul, hU', Matrix.transpose_one]

/-- When both two-qubit gates `V, W` are dual-unitary (`IsDualUnitary`), the space transfer
matrix `sffTransferMatrix t V W μ u v` is non-expanding in the `ℓ²` vector norm. -/
theorem sffTransferMatrix_dualUnitary_mulVec_norm_sq_le {Ω : Type*} [MeasurableSpace Ω]
    (t : ℕ) [NeZero t]
    {V W : Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) ℂ}
    (hV : IsDualUnitary V) (hW : IsDualUnitary W)
    (μ : Measure Ω) [IsProbabilityMeasure μ]
    (u v : Ω → Matrix (Fin 2) (Fin 2) ℂ) (hu : Measurable u) (hv : Measurable v)
    (hu_u : ∀ ω, u ω ∈ Matrix.unitaryGroup (Fin 2) ℂ)
    (hv_u : ∀ ω, v ω ∈ Matrix.unitaryGroup (Fin 2) ℂ)
    (x : (Fin (2 * t) → Fin 2) × (Fin (2 * t) → Fin 2) → ℂ) :
    ∑ p, ‖(sffTransferMatrix t V W μ u v *ᵥ x) p‖ ^ 2 ≤ ∑ p, ‖x p‖ ^ 2 := by
  have hne : NeZero (2 * t) := ⟨by simp [NeZero.ne t]⟩
  have hVcol : evenBrickLayer (fun _ : Fin t ↦ reshuffleGate V) ∈ Matrix.unitaryGroup _ ℂ :=
    evenBrickLayer_mem_unitaryGroup fun _ ↦ (isDualUnitary_iff.mp hV).2
  have hWcol : evenBrickLayer (fun _ : Fin t ↦ reshuffleGate W) ∈ Matrix.unitaryGroup _ ℂ :=
    evenBrickLayer_mem_unitaryGroup fun _ ↦ (isDualUnitary_iff.mp hW).2
  have hS : siteShift (2 * t) ∈ Matrix.unitaryGroup _ ℂ := siteShift_mem_unitaryGroup (2 * t)
  have hSH : (siteShift (2 * t))ᴴ ∈ Matrix.unitaryGroup _ ℂ := by
    simpa [Matrix.star_eq_conjTranspose] using Unitary.star_mem hS
  have hKV := kronecker_mem_unitaryGroup hVcol (conjMat_mem_unitaryGroup hVcol)
  have hKW := kronecker_mem_unitaryGroup hWcol (conjMat_mem_unitaryGroup hWcol)
  have hKS := kronecker_mem_unitaryGroup hS (conjMat_mem_unitaryGroup hS)
  have hKSH := kronecker_mem_unitaryGroup hSH (transpose_mem_unitaryGroup hS)
  rw [sffTransferMatrix_def]
  dsimp only
  simp only [← Matrix.mulVec_mulVec]
  rw [unitary_mulVec_sum_norm_sq hKV]
  refine (disorderChannel_conjTranspose_mulVec_norm_sq_le t μ u v hu hv hu_u hv_u _).trans ?_
  rw [unitary_mulVec_sum_norm_sq hKS, unitary_mulVec_sum_norm_sq hKW,
    unitary_mulVec_sum_norm_sq hKSH]
  exact disorderChannel_mulVec_norm_sq_le t μ u v hu hv hu_u hv_u x

/-- Spectral radius bound for the dual-unitary SFF transfer matrix: every eigenvalue `lam` of
`sffTransferMatrix t V W μ u v` satisfies `‖lam‖ ≤ 1`. -/
theorem sffTransferMatrix_dualUnitary_eigenvalue_norm_le_one {Ω : Type*} [MeasurableSpace Ω]
    (t : ℕ) [NeZero t]
    {V W : Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) ℂ}
    (hV : IsDualUnitary V) (hW : IsDualUnitary W)
    (μ : Measure Ω) [IsProbabilityMeasure μ]
    (u v : Ω → Matrix (Fin 2) (Fin 2) ℂ) (hu : Measurable u) (hv : Measurable v)
    (hu_u : ∀ ω, u ω ∈ Matrix.unitaryGroup (Fin 2) ℂ)
    (hv_u : ∀ ω, v ω ∈ Matrix.unitaryGroup (Fin 2) ℂ)
    {lam : ℂ} (hlam : Module.End.HasEigenvalue (sffTransferMatrix t V W μ u v).mulVecLin lam) :
    ‖lam‖ ≤ 1 := by
  obtain ⟨v₀, hv₀⟩ := hlam.exists_hasEigenvector
  have hne : v₀ ≠ 0 := hv₀.right
  have heig : sffTransferMatrix t V W μ u v *ᵥ v₀ = lam • v₀ := by
    simpa [Module.End.HasEigenvector] using hv₀.1
  have hle := sffTransferMatrix_dualUnitary_mulVec_norm_sq_le t hV hW μ u v hu hv hu_u hv_u v₀
  rw [heig] at hle
  have hscale : ∑ p, ‖(lam • v₀) p‖ ^ 2 = ‖lam‖ ^ 2 * ∑ p, ‖v₀ p‖ ^ 2 := by
    simp only [Pi.smul_apply, smul_eq_mul, norm_mul, mul_pow, Finset.mul_sum]
  rw [hscale] at hle
  have hpos : 0 < ∑ p, ‖v₀ p‖ ^ 2 := by
    obtain ⟨p₀, hp₀⟩ := Function.ne_iff.mp hne
    exact Finset.sum_pos' (fun p _ ↦ sq_nonneg _)
      ⟨p₀, Finset.mem_univ p₀, sq_pos_of_pos (norm_pos_iff.mpr hp₀)⟩
  have hsq : ‖lam‖ ^ 2 ≤ 1 := by
    have hmul : ‖lam‖ ^ 2 * ∑ p, ‖v₀ p‖ ^ 2 ≤ 1 * ∑ p, ‖v₀ p‖ ^ 2 := by
      simpa [one_mul] using hle
    exact le_of_mul_le_mul_right hmul hpos
  nlinarith [norm_nonneg lam]

end Papers.arxiv_2402_19096
