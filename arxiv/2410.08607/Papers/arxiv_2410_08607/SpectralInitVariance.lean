module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Zeyu Xiang, Haifeng Wang, Jiayi Lv, Yujie
   Wang, Yuxue Wang, Yuxuan Ma, Jinchi Chen, "Riemannian Gradient Descent Method to Joint Blind
   Super-Resolution and Demixing in ISAC", arXiv:2410.08607 (v1),
   https://arxiv.org/abs/2410.08607. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/


public import Papers.arxiv_2410_08607.SpectralInit
public import TauCeti.Analysis.Matrix.EuclideanLin
public import Mathlib.Analysis.Matrix.MeasurableSpace
public import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap
import Mathlib.MeasureTheory.Integral.IntegrableOn

/-!
# Spectral Initialization Term Bounds, Expectation, and Anti-Diagonal Variance Estimates

This module establishes the deterministic operator-norm bounds, measurability, integrability,
and Bochner expectation identity $\mathbb{E}[\mathcal{G}\mathcal{A}_k^*\mathcal{A}
\mathcal{G}^*(\bm{Z}_\natural)] = \bm{Z}_{k,\natural}$ for the summands of the pre-retraction
spectral initialization `spectralInitPre`.
-/

public section

namespace Papers.arxiv_2410_08607

open Complex Matrix
open scoped BigOperators Matrix Matrix.Norms.L2Operator


/-- The $j$-th column of the normalized Hankel adjoint $\mathcal{G}^*(\bm{Z}_{l,\natural})$
for user $l$. -/
noncomputable def xScaled {K n s n₁ n₂ : ℕ}
    (Z_nat : Fin K → Matrix (Fin n₁ × Fin s) (Fin n₂) ℂ) (l : Fin K) (j : Fin n) : Fin s → ℂ :=
  fun p ↦ normHankelAdjoint n (Z_nat l) p j

theorem xScaled_def {K n s n₁ n₂ : ℕ}
    (Z_nat : Fin K → Matrix (Fin n₁ × Fin s) (Fin n₂) ℂ) (l : Fin K) (j : Fin n) :
    xScaled Z_nat l j = fun p ↦ normHankelAdjoint n (Z_nat l) p j := by
  funext p; rw [xScaled]

/-- The $j$-th weighted noiseless measurement sample
$(\mathcal{A}\widetilde{\mathcal{G}}^*(\bm{Z}_\natural))[j]$. -/
noncomputable def ySample {K n s n₁ n₂ : ℕ}
    (B : Fin K → Matrix (Fin n) (Fin s) ℂ)
    (Z_nat : Fin K → Matrix (Fin n₁ × Fin s) (Fin n₂) ℂ) (j : Fin n) : ℂ :=
  jointMeasOp B (fun l ↦ normHankelAdjoint n (Z_nat l)) j

theorem ySample_def {K n s n₁ n₂ : ℕ}
    (B : Fin K → Matrix (Fin n) (Fin s) ℂ)
    (Z_nat : Fin K → Matrix (Fin n₁ × Fin s) (Fin n₂) ℂ) (j : Fin n) :
    ySample B Z_nat j = jointMeasOp B (fun l ↦ normHankelAdjoint n (Z_nat l)) j := by
  rw [ySample]

/-- The $j$-th independent rank-one lifted summand
$\mathcal{G}(y_j \bm{b}_{k,j}\bm{e}_j^{\mathsf{T}})$ in the spectral initialization matrix for
user $k$. -/
noncomputable def initTerm {K n s n₁ n₂ : ℕ} (hn : n₁ + n₂ = n + 1)
    (B : Fin K → Matrix (Fin n) (Fin s) ℂ)
    (Z_nat : Fin K → Matrix (Fin n₁ × Fin s) (Fin n₂) ℂ) (k : Fin K) (j : Fin n) :
    Matrix (Fin n₁ × Fin s) (Fin n₂) ℂ :=
  normHankelLift hn (ySample B Z_nat j • measAtom (B k) j)

theorem initTerm_def {K n s n₁ n₂ : ℕ} (hn : n₁ + n₂ = n + 1)
    (B : Fin K → Matrix (Fin n) (Fin s) ℂ)
    (Z_nat : Fin K → Matrix (Fin n₁ × Fin s) (Fin n₂) ℂ) (k : Fin K) (j : Fin n) :
    initTerm hn B Z_nat k j = normHankelLift hn (ySample B Z_nat j • measAtom (B k) j) := by
  rw [initTerm]

/-- Bochner expectation of the $j$-th spectral-initialization summand `initTerm` for user $k$. -/
noncomputable def initTermMean {Ω : Type*} [MeasurableSpace Ω]
    (ℙ : MeasureTheory.Measure Ω) {K n s n₁ n₂ : ℕ} (hn : n₁ + n₂ = n + 1)
    (B : Ω → Fin K → Matrix (Fin n) (Fin s) ℂ)
    (Z_nat : Fin K → Matrix (Fin n₁ × Fin s) (Fin n₂) ℂ) (k : Fin K) (j : Fin n) :
    Matrix (Fin n₁ × Fin s) (Fin n₂) ℂ :=
  ∫ ω, initTerm hn (B ω) Z_nat k j ∂ℙ

theorem initTermMean_def {Ω : Type*} [MeasurableSpace Ω]
    (ℙ : MeasureTheory.Measure Ω) {K n s n₁ n₂ : ℕ} (hn : n₁ + n₂ = n + 1)
    (B : Ω → Fin K → Matrix (Fin n) (Fin s) ℂ)
    (Z_nat : Fin K → Matrix (Fin n₁ × Fin s) (Fin n₂) ℂ) (k : Fin K) (j : Fin n) :
    initTermMean ℙ hn B Z_nat k j = ∫ ω, initTerm hn (B ω) Z_nat k j ∂ℙ := by
  rw [initTermMean]

/-- Centered $j$-th spectral-initialization summand `initTerm - initTermMean` for Matrix
Bernstein. -/
noncomputable def initCenteredTerm {Ω : Type*} [MeasurableSpace Ω]
    (ℙ : MeasureTheory.Measure Ω) {K n s n₁ n₂ : ℕ} (hn : n₁ + n₂ = n + 1)
    (B : Ω → Fin K → Matrix (Fin n) (Fin s) ℂ)
    (Z_nat : Fin K → Matrix (Fin n₁ × Fin s) (Fin n₂) ℂ) (k : Fin K) (j : Fin n) (ω : Ω) :
    Matrix (Fin n₁ × Fin s) (Fin n₂) ℂ :=
  initTerm hn (B ω) Z_nat k j - initTermMean ℙ hn B Z_nat k j

theorem initCenteredTerm_def {Ω : Type*} [MeasurableSpace Ω]
    (ℙ : MeasureTheory.Measure Ω) {K n s n₁ n₂ : ℕ} (hn : n₁ + n₂ = n + 1)
    (B : Ω → Fin K → Matrix (Fin n) (Fin s) ℂ)
    (Z_nat : Fin K → Matrix (Fin n₁ × Fin s) (Fin n₂) ℂ) (k : Fin K) (j : Fin n) (ω : Ω) :
    initCenteredTerm ℙ hn B Z_nat k j ω =
      initTerm hn (B ω) Z_nat k j - initTermMean ℙ hn B Z_nat k j := by
  rw [initCenteredTerm]

private noncomputable def normHankelLiftLM {s n n₁ n₂ : ℕ} (hn : n₁ + n₂ = n + 1) :
    Matrix (Fin s) (Fin n) ℂ →ₗ[ℝ] Matrix (Fin n₁ × Fin s) (Fin n₂) ℂ where
  toFun := normHankelLift hn
  map_add' := normHankelLift_add hn
  map_smul' c X := by
    change normHankelLift hn ((c : ℂ) • X) = (c : ℂ) • normHankelLift hn X
    exact normHankelLift_smul hn (c : ℂ) X

private def matrixEntryLM {m n : Type*} (i : m) (j : n) : Matrix m n ℂ →ₗ[ℝ] ℂ where
  toFun A := A i j
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

/-- Deterministic map sending the $j$-th codebook slice $(b_1,\dots,b_K) \in (\mathbb{C}^s)^K$
to the corresponding spectral-initialization summand `initTerm`. -/
noncomputable def initTermOfSlice {K n s n₁ n₂ : ℕ} (hn : n₁ + n₂ = n + 1)
    (Z_nat : Fin K → Matrix (Fin n₁ × Fin s) (Fin n₂) ℂ) (k : Fin K) (j : Fin n)
    (b : Fin K → Fin s → ℂ) : Matrix (Fin n₁ × Fin s) (Fin n₂) ℂ :=
  normHankelLift hn
    ((∑ l : Fin K, ∑ p : Fin s, star (b l p) * xScaled Z_nat l j p) •
      Matrix.vecMulVec (b k) (Pi.single j 1))

theorem initTermOfSlice_def {K n s n₁ n₂ : ℕ} (hn : n₁ + n₂ = n + 1)
    (Z_nat : Fin K → Matrix (Fin n₁ × Fin s) (Fin n₂) ℂ) (k : Fin K) (j : Fin n)
    (b : Fin K → Fin s → ℂ) :
    initTermOfSlice hn Z_nat k j b =
      normHankelLift hn
        ((∑ l : Fin K, ∑ p : Fin s, star (b l p) * xScaled Z_nat l j p) •
          Matrix.vecMulVec (b k) (Pi.single j 1)) := by
  rw [initTermOfSlice]

/-- Hankel anti-diagonal index $j_1 + j_2 \in \mathrm{Fin}\, n$ for $n_1 + n_2 = n + 1$. -/
def hankelSumIdx {n₁ n₂ n : ℕ} (hn : n₁ + n₂ = n + 1)
    (j₁ : Fin n₁) (j₂ : Fin n₂) : Fin n :=
  ⟨j₁.1 + j₂.1, by have := j₁.isLt; have := j₂.isLt; omega⟩

theorem hankelSumIdx_val {n₁ n₂ n : ℕ} (hn : n₁ + n₂ = n + 1)
    (j₁ : Fin n₁) (j₂ : Fin n₂) :
    (hankelSumIdx hn j₁ j₂).1 = j₁.1 + j₂.1 := by
  simp only [hankelSumIdx]

theorem initTermOfSlice_eq {K n s n₁ n₂ : ℕ} (hn : n₁ + n₂ = n + 1)
    (B : Fin K → Matrix (Fin n) (Fin s) ℂ)
    (Z_nat : Fin K → Matrix (Fin n₁ × Fin s) (Fin n₂) ℂ) (k : Fin K) (j : Fin n) :
    initTermOfSlice hn Z_nat k j (fun l ↦ codebookVec (B l) j) = initTerm hn B Z_nat k j := by
  simp only [initTermOfSlice, initTerm, ySample, xScaled, measAtom_def]
  congr 2
  rw [jointMeasOp_apply]
  refine Finset.sum_congr rfl fun l _ ↦ ?_
  rw [measOp_apply]
  refine Finset.sum_congr rfl fun p _ ↦ ?_
  rw [codebookVec_apply, star_star]

theorem continuous_initTermOfSlice {K n s n₁ n₂ : ℕ} (hn : n₁ + n₂ = n + 1)
    (Z_nat : Fin K → Matrix (Fin n₁ × Fin s) (Fin n₂) ℂ) (k : Fin K) (j : Fin n) :
    Continuous (initTermOfSlice hn Z_nat k j) := by
  let scalarFn : (Fin K → Fin s → ℂ) → ℂ :=
    fun b ↦ ∑ l : Fin K, ∑ p : Fin s, star (b l p) * xScaled Z_nat l j p
  have hscalar : Continuous scalarFn := by fun_prop
  let matLM : (Fin K → Fin s → ℂ) →ₗ[ℝ] Matrix (Fin s) (Fin n) ℂ :=
    { toFun := fun b ↦ Matrix.vecMulVec (b k) (Pi.single j 1)
      map_add' := fun b₁ b₂ ↦ by ext p i; simp [Matrix.vecMulVec_apply, add_mul]
      map_smul' := fun c b ↦ by
        ext p i
        simp [Matrix.vecMulVec_apply]
        ring }
  have hmat : Continuous matLM := LinearMap.continuous_of_finiteDimensional matLM
  have hlift : Continuous (normHankelLiftLM (s := s) hn) :=
    LinearMap.continuous_of_finiteDimensional (normHankelLiftLM (s := s) hn)
  change Continuous (fun b ↦ normHankelLiftLM (s := s) hn (scalarFn b • matLM b))
  exact hlift.comp (hscalar.smul hmat)

theorem sum_initTerm_eq_spectralInitPre {K n s n₁ n₂ : ℕ} (hn : n₁ + n₂ = n + 1)
    (B : Fin K → Matrix (Fin n) (Fin s) ℂ)
    (Z_nat : Fin K → Matrix (Fin n₁ × Fin s) (Fin n₂) ℂ) (k : Fin K) :
    ∑ j : Fin n, initTerm hn B Z_nat k j = spectralInitPre hn B Z_nat k := by
  calc ∑ j : Fin n, initTerm hn B Z_nat k j
      = ∑ j : Fin n, normHankelLiftLM hn (ySample B Z_nat j • measAtom (B k) j) := rfl
    _ = normHankelLiftLM hn (∑ j : Fin n, ySample B Z_nat j • measAtom (B k) j) :=
        (map_sum (normHankelLiftLM hn) _ _).symm
    _ = spectralInitPre hn B Z_nat k := by
        rw [spectralInitPre_def, measAdjoint_def]
        rfl

theorem s_pos_of_hasMu1 {K s n₁ n₂ r n : ℕ} [Nonempty (Fin K)] [Nonempty (Fin r)]
    {U : Fin K → Matrix (Fin n₁ × Fin s) (Fin r) ℂ} {σ : Fin K → Fin r → ℝ}
    {V : Fin K → Matrix (Fin n₂) (Fin r) ℂ}
    {Z_nat : Fin K → Matrix (Fin n₁ × Fin s) (Fin n₂) ℂ} {μ₁ : ℝ}
    (hAssump1 : HasMu1Incoherence n U σ V Z_nat μ₁) : 0 < s := by
  by_contra hs0
  have hs_zero : s = 0 := Nat.eq_zero_of_not_pos hs0
  subst hs_zero
  obtain ⟨k⟩ := ‹Nonempty (Fin K)›
  obtain ⟨q⟩ := ‹Nonempty (Fin r)›
  have hU := (isPosCompactSVD_iff _ _ _ _).mp (hAssump1.isSVD k) |>.1
  have hq := congrArg (fun M : Matrix (Fin r) (Fin r) ℂ ↦ M q q) hU
  simp only [Matrix.mul_apply, Finset.univ_eq_empty, Finset.sum_empty, Matrix.one_apply_eq] at hq
  exact one_ne_zero hq.symm

private lemma normHankelAdjoint_eq_sqrt_mul_Znat {K n s n₁ n₂ : ℕ}
    (hn₁ : 0 < n₁) (hn₂ : 0 < n₂) (hn : n₁ + n₂ = n + 1)
    {Z_nat : Fin K → Matrix (Fin n₁ × Fin s) (Fin n₂) ℂ}
    (hZnat : ∀ l : Fin K, normHankelComplProj hn (Z_nat l) = 0)
    (l : Fin K) (j : Fin n) {j₁ : Fin n₁} {j₂ : Fin n₂}
    (hj : (j₁, j₂) ∈ hankelAntiDiag n₁ n₂ j) (p : Fin s) :
    normHankelAdjoint n (Z_nat l) p j =
      (Real.sqrt (hankelWeight n₁ n₂ j) : ℂ) * Z_nat l (j₁, p) j₂ := by
  have hval := congrArg (fun M : Matrix (Fin n₁ × Fin s) (Fin n₂) ℂ ↦ M (j₁, p) j₂)
    (sub_eq_zero.mp (hZnat l)).symm
  have hj_eq : (⟨j₁.1 + j₂.1, by have := j₁.isLt; have := j₂.isLt; omega⟩ : Fin n) = j :=
    Fin.ext (mem_hankelAntiDiag_iff.mp hj)
  rw [normHankelProj_def, normHankelLift_apply, hj_eq] at hval
  rw [← hval, ← mul_assoc, mul_inv_cancel₀ (sqrt_hankelWeight_ne_zero hn₁ hn₂ hn j), one_mul]

private lemma vecL2NormSq_xScaled_eq {K n s n₁ n₂ : ℕ}
    (hn₁ : 0 < n₁) (hn₂ : 0 < n₂) (hn : n₁ + n₂ = n + 1)
    {Z_nat : Fin K → Matrix (Fin n₁ × Fin s) (Fin n₂) ℂ}
    (hZnat : ∀ l : Fin K, normHankelComplProj hn (Z_nat l) = 0)
    (l : Fin K) (j : Fin n) {j₁ : Fin n₁} {j₂ : Fin n₂}
    (hj : (j₁, j₂) ∈ hankelAntiDiag n₁ n₂ j) :
    vecL2NormSq (xScaled Z_nat l j) =
      (hankelWeight n₁ n₂ j : ℝ) * ∑ p : Fin s, ‖Z_nat l (j₁, p) j₂‖ ^ 2 := by
  rw [vecL2NormSq_def, Finset.mul_sum]
  refine Finset.sum_congr rfl fun p _ ↦ ?_
  change ‖normHankelAdjoint n (Z_nat l) p j‖ ^ 2 = _
  rw [normHankelAdjoint_eq_sqrt_mul_Znat hn₁ hn₂ hn hZnat l j hj p, norm_mul,
    Complex.norm_real, Real.norm_of_nonneg (Real.sqrt_nonneg _), mul_pow,
    Real.sq_sqrt (Nat.cast_nonneg _)]

private lemma vecL2NormSq_xScaled_div_hankelWeight {K n s n₁ n₂ : ℕ}
    (hn₁ : 0 < n₁) (hn₂ : 0 < n₂) (hn : n₁ + n₂ = n + 1)
    {Z_nat : Fin K → Matrix (Fin n₁ × Fin s) (Fin n₂) ℂ}
    (hZnat : ∀ l : Fin K, normHankelComplProj hn (Z_nat l) = 0)
    (l : Fin K) (j₁ : Fin n₁) (j₂ : Fin n₂) :
    vecL2NormSq (xScaled Z_nat l (hankelSumIdx hn j₁ j₂)) /
        (hankelWeight n₁ n₂ (hankelSumIdx hn j₁ j₂) : ℝ) =
      ∑ p : Fin s, ‖Z_nat l (j₁, p) j₂‖ ^ 2 := by
  let j : Fin n := hankelSumIdx hn j₁ j₂
  have hwpos : (0 : ℝ) < hankelWeight n₁ n₂ j := Nat.cast_pos.mpr (hankelWeight_pos hn₁ hn₂ hn j)
  rw [vecL2NormSq_xScaled_eq hn₁ hn₂ hn hZnat l j (mem_hankelAntiDiag_iff.mpr rfl),
    mul_div_cancel_left₀ _ hwpos.ne']

private lemma sum_sv_mul_right_row_sq_le {K n s n₁ n₂ r : ℕ}
    [Nonempty (Fin K)] [Nonempty (Fin r)]
    {U : Fin K → Matrix (Fin n₁ × Fin s) (Fin r) ℂ} {σ : Fin K → Fin r → ℝ}
    {V : Fin K → Matrix (Fin n₂) (Fin r) ℂ}
    {Z_nat : Fin K → Matrix (Fin n₁ × Fin s) (Fin n₂) ℂ} {μ₁ : ℝ}
    (hAssump1 : HasMu1Incoherence n U σ V Z_nat μ₁) (l : Fin K) (j₂ : Fin n₂) :
    ∑ q : Fin r, ‖(σ l q : ℂ) * star (V l j₂ q)‖ ^ 2 ≤
      (Finset.univ.sup' Finset.univ_nonempty (fun l' ↦ maxSV (σ l'))) ^ 2 * (μ₁ * r / n) := by
  let σ_max := Finset.univ.sup' Finset.univ_nonempty (fun l' ↦ maxSV (σ l'))
  have hσ_pos := (isPosCompactSVD_iff _ _ _ _).mp (hAssump1.isSVD l) |>.2.2.1
  have h1 : ∑ q : Fin r, ‖(σ l q : ℂ) * star (V l j₂ q)‖ ^ 2 ≤
      σ_max ^ 2 * vecL2NormSq (fun q ↦ V l j₂ q) := by
    rw [vecL2NormSq_def, Finset.mul_sum]
    refine Finset.sum_le_sum fun q _ ↦ ?_
    rw [norm_mul, norm_star, Complex.norm_real, Real.norm_eq_abs, abs_of_pos (hσ_pos q), mul_pow]
    refine mul_le_mul_of_nonneg_right ?_ (sq_nonneg _)
    exact pow_le_pow_left₀ (hσ_pos q).le
      ((le_maxSV (σ l) q).trans (Finset.le_sup' (fun l' ↦ maxSV (σ l')) (Finset.mem_univ l))) 2
  exact h1.trans (mul_le_mul_of_nonneg_left (hAssump1.right_row_le l j₂) (sq_nonneg _))

theorem vecL2Norm_xScaled_le {K n s n₁ n₂ r : ℕ}
    [Nonempty (Fin K)] [Nonempty (Fin r)]
    (hn₁ : 0 < n₁) (hn₂ : 0 < n₂) (hn : n₁ + n₂ = n + 1)
    {U : Fin K → Matrix (Fin n₁ × Fin s) (Fin r) ℂ} {σ : Fin K → Fin r → ℝ}
    {V : Fin K → Matrix (Fin n₂) (Fin r) ℂ}
    {Z_nat : Fin K → Matrix (Fin n₁ × Fin s) (Fin n₂) ℂ} {μ₁ : ℝ}
    (hAssump1 : HasMu1Incoherence n U σ V Z_nat μ₁)
    (hZnat : ∀ l : Fin K, normHankelComplProj hn (Z_nat l) = 0)
    (l : Fin K) (j : Fin n) :
    vecL2Norm (xScaled Z_nat l j) ≤
      Real.sqrt (hankelWeight n₁ n₂ j) * (μ₁ * r / n) *
        (Finset.univ.sup' Finset.univ_nonempty (fun l' ↦ maxSV (σ l'))) := by
  let σ_max := Finset.univ.sup' Finset.univ_nonempty (fun l' ↦ maxSV (σ l'))
  have hw_pos := hankelWeight_pos hn₁ hn₂ hn j
  rw [hankelWeight_def, Finset.card_pos] at hw_pos
  obtain ⟨⟨j₁, j₂⟩, hj⟩ := hw_pos
  have hZeq := (isPosCompactSVD_iff _ _ _ _).mp (hAssump1.isSVD l) |>.2.2.2
  have hentry : ∀ p : Fin s, ‖Z_nat l (j₁, p) j₂‖ =
      ‖∑ q : Fin r, svdLeftBlock (U l) j₁ p q * ((σ l q : ℂ) * star (V l j₂ q))‖ := by
    intro p
    rw [congrArg (fun M : Matrix (Fin n₁ × Fin s) (Fin n₂) ℂ ↦ M (j₁, p) j₂) hZeq,
      Matrix.mul_apply]
    congr 1
    exact Finset.sum_congr rfl fun q _ ↦ by
      rw [Matrix.mul_diagonal, Matrix.conjTranspose_apply, svdLeftBlock_apply, mul_assoc]
  have hZ_sum : ∑ p : Fin s, ‖Z_nat l (j₁, p) j₂‖ ^ 2 ≤ (μ₁ * r / n) ^ 2 * σ_max ^ 2 := by
    open scoped Matrix.Norms.Frobenius in
    have hle1 : ∑ p : Fin s, ‖Z_nat l (j₁, p) j₂‖ ^ 2 ≤
        ‖svdLeftBlock (U l) j₁‖ ^ 2 * ∑ q : Fin r, ‖(σ l q : ℂ) * star (V l j₂ q)‖ ^ 2 := by
      rw [frobenius_norm_sq_eq_sum, Finset.sum_mul]
      refine Finset.sum_le_sum fun p _ ↦ ?_
      rw [hentry p]
      have htri : ‖∑ q : Fin r, svdLeftBlock (U l) j₁ p q * ((σ l q : ℂ) * star (V l j₂ q))‖ ≤
          ∑ q : Fin r, ‖svdLeftBlock (U l) j₁ p q‖ * ‖(σ l q : ℂ) * star (V l j₂ q)‖ :=
        (norm_sum_le _ _).trans (Finset.sum_le_sum fun q _ ↦ by rw [norm_mul])
      exact (pow_le_pow_left₀ (norm_nonneg _) htri 2).trans
        (Finset.sum_mul_sq_le_sq_mul_sq Finset.univ _ _)
    calc ∑ p : Fin s, ‖Z_nat l (j₁, p) j₂‖ ^ 2
        ≤ ‖svdLeftBlock (U l) j₁‖ ^ 2 *
            ∑ q : Fin r, ‖(σ l q : ℂ) * star (V l j₂ q)‖ ^ 2 := hle1
      _ ≤ (μ₁ * r / n) * (σ_max ^ 2 * (μ₁ * r / n)) :=
          mul_le_mul (hAssump1.left_block_le l j₁) (sum_sv_mul_right_row_sq_le hAssump1 l j₂)
            (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _) (by positivity [hAssump1.mu1_pos])
      _ = (μ₁ * r / n) ^ 2 * σ_max ^ 2 := by ring
  have hσ_max_nn : 0 ≤ σ_max := by
    have hpos := maxSV_pos ((isPosCompactSVD_iff _ _ _ _).mp (hAssump1.isSVD l) |>.2.2.1)
    exact hpos.le.trans (Finset.le_sup' (fun l' ↦ maxSV (σ l')) (Finset.mem_univ l))
  refine (sq_le_sq₀ (vecL2Norm_nonneg _) (by positivity [hAssump1.mu1_pos])).mp ?_
  rw [vecL2Norm_sq, vecL2NormSq_xScaled_eq hn₁ hn₂ hn hZnat l j hj, mul_pow, mul_pow,
    Real.sq_sqrt (Nat.cast_nonneg _), mul_assoc]
  exact mul_le_mul_of_nonneg_left hZ_sum (Nat.cast_nonneg _)

theorem sum_row_vecL2NormSq_div_le {K n s n₁ n₂ r : ℕ}
    [Nonempty (Fin K)] [Nonempty (Fin r)]
    (hn₁ : 0 < n₁) (hn₂ : 0 < n₂) (hn : n₁ + n₂ = n + 1)
    {U : Fin K → Matrix (Fin n₁ × Fin s) (Fin r) ℂ} {σ : Fin K → Fin r → ℝ}
    {V : Fin K → Matrix (Fin n₂) (Fin r) ℂ}
    {Z_nat : Fin K → Matrix (Fin n₁ × Fin s) (Fin n₂) ℂ} {μ₁ : ℝ}
    (hAssump1 : HasMu1Incoherence n U σ V Z_nat μ₁)
    (hZnat : ∀ l : Fin K, normHankelComplProj hn (Z_nat l) = 0)
    (l : Fin K) (j₁ : Fin n₁) :
    ∑ j₂ : Fin n₂, vecL2NormSq (xScaled Z_nat l (hankelSumIdx hn j₁ j₂)) /
        (hankelWeight n₁ n₂ (hankelSumIdx hn j₁ j₂) : ℝ) ≤
      (μ₁ * r / n) *
        (Finset.univ.sup' Finset.univ_nonempty (fun l' ↦ maxSV (σ l'))) ^ 2 := by
  open scoped Matrix.Norms.Frobenius in
  let σ_max := Finset.univ.sup' Finset.univ_nonempty (fun l' ↦ maxSV (σ l'))
  simp_rw [vecL2NormSq_xScaled_div_hankelWeight hn₁ hn₂ hn hZnat]
  rw [Finset.sum_comm]
  let D : Matrix (Fin r) (Fin r) ℂ := Matrix.diagonal (fun q ↦ (σ l q : ℂ))
  let M : Matrix (Fin s) (Fin r) ℂ := svdLeftBlock (U l) j₁ * D
  have hV_iso : (V l)ᴴ * V l = 1 := (isPosCompactSVD_iff _ _ _ _).mp (hAssump1.isSVD l) |>.2.1
  have hZeq := (isPosCompactSVD_iff _ _ _ _).mp (hAssump1.isSVD l) |>.2.2.2
  have hrow_eq : ∑ p : Fin s, ∑ j₂ : Fin n₂, ‖Z_nat l (j₁, p) j₂‖ ^ 2 = ‖M * (V l)ᴴ‖ ^ 2 := by
    rw [frobenius_norm_sq_eq_sum]
    refine Finset.sum_congr rfl fun p _ ↦ Finset.sum_congr rfl fun j₂ _ ↦ ?_
    rw [congrArg (fun A : Matrix (Fin n₁ × Fin s) (Fin n₂) ℂ ↦ A (j₁, p) j₂) hZeq,
      Matrix.mul_apply, Matrix.mul_apply]
    congr 2
    exact Finset.sum_congr rfl fun q _ ↦ by
      simp [M, D, Matrix.mul_diagonal, svdLeftBlock_apply]
  have hnorm_MV : ‖M * (V l)ᴴ‖ ^ 2 = ‖M‖ ^ 2 := by
    rw [← frobInner_self_re, ← frobInner_self_re]
    congr 1
    rw [frobInner_def, frobInner_def, conjTranspose_mul, conjTranspose_conjTranspose]
    calc (V l * Mᴴ * (M * (V l)ᴴ)).trace
        = ((V l)ᴴ * (V l * Mᴴ * M)).trace := by
          rw [← Matrix.mul_assoc (V l * Mᴴ) M (V l)ᴴ, Matrix.trace_mul_comm]
      _ = (((V l)ᴴ * V l) * (Mᴴ * M)).trace := by simp only [Matrix.mul_assoc]
      _ = (Mᴴ * M).trace := by rw [hV_iso, Matrix.one_mul]
  have hσ_pos := (isPosCompactSVD_iff _ _ _ _).mp (hAssump1.isSVD l) |>.2.2.1
  have hM_le : ‖M‖ ^ 2 ≤ ‖svdLeftBlock (U l) j₁‖ ^ 2 * σ_max ^ 2 := by
    rw [frobenius_norm_sq_eq_sum, frobenius_norm_sq_eq_sum, Finset.sum_mul]
    refine Finset.sum_le_sum fun p _ ↦ ?_
    rw [Finset.sum_mul]
    refine Finset.sum_le_sum fun q _ ↦ ?_
    simp only [M, D, Matrix.mul_diagonal, norm_mul, Complex.norm_real, Real.norm_eq_abs,
      abs_of_pos (hσ_pos q), mul_pow]
    exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (hσ_pos q).le
      ((le_maxSV (σ l) q).trans (Finset.le_sup' (fun l' ↦ maxSV (σ l')) (Finset.mem_univ l))) 2)
      (sq_nonneg _)
  calc ∑ p : Fin s, ∑ j₂ : Fin n₂, ‖Z_nat l (j₁, p) j₂‖ ^ 2
      = ‖M‖ ^ 2 := hrow_eq.trans hnorm_MV
    _ ≤ ‖svdLeftBlock (U l) j₁‖ ^ 2 * σ_max ^ 2 := hM_le
    _ ≤ (μ₁ * r / n) * σ_max ^ 2 :=
        mul_le_mul_of_nonneg_right (hAssump1.left_block_le l j₁) (sq_nonneg _)

theorem sum_col_vecL2NormSq_div_le {K n s n₁ n₂ r : ℕ}
    [Nonempty (Fin K)] [Nonempty (Fin r)]
    (hn₁ : 0 < n₁) (hn₂ : 0 < n₂) (hn : n₁ + n₂ = n + 1)
    {U : Fin K → Matrix (Fin n₁ × Fin s) (Fin r) ℂ} {σ : Fin K → Fin r → ℝ}
    {V : Fin K → Matrix (Fin n₂) (Fin r) ℂ}
    {Z_nat : Fin K → Matrix (Fin n₁ × Fin s) (Fin n₂) ℂ} {μ₁ : ℝ}
    (hAssump1 : HasMu1Incoherence n U σ V Z_nat μ₁)
    (hZnat : ∀ l : Fin K, normHankelComplProj hn (Z_nat l) = 0)
    (l : Fin K) (j₂ : Fin n₂) :
    ∑ j₁ : Fin n₁, vecL2NormSq (xScaled Z_nat l (hankelSumIdx hn j₁ j₂)) /
        (hankelWeight n₁ n₂ (hankelSumIdx hn j₁ j₂) : ℝ) ≤
      (μ₁ * r / n) *
        (Finset.univ.sup' Finset.univ_nonempty (fun l' ↦ maxSV (σ l'))) ^ 2 := by
  let σ_max := Finset.univ.sup' Finset.univ_nonempty (fun l' ↦ maxSV (σ l'))
  simp_rw [vecL2NormSq_xScaled_div_hankelWeight hn₁ hn₂ hn hZnat]
  rw [← Fintype.sum_prod_type (fun jp : Fin n₁ × Fin s ↦ ‖Z_nat l jp j₂‖ ^ 2)]
  have hU_iso : (U l)ᴴ * U l = 1 := (isPosCompactSVD_iff _ _ _ _).mp (hAssump1.isSVD l) |>.1
  have hZeq := (isPosCompactSVD_iff _ _ _ _).mp (hAssump1.isSVD l) |>.2.2.2
  let y : Fin r → ℂ := fun q ↦ (σ l q : ℂ) * star (V l j₂ q)
  have hcol_eq : ∀ jp : Fin n₁ × Fin s, Z_nat l jp j₂ = (U l *ᵥ y) jp := fun jp ↦ by
    rw [congrArg (fun A : Matrix (Fin n₁ × Fin s) (Fin n₂) ℂ ↦ A jp j₂) hZeq,
      Matrix.mul_apply, Matrix.mulVec]
    exact Finset.sum_congr rfl fun q _ ↦ by rw [Matrix.mul_diagonal, Matrix.conjTranspose_apply,
      mul_assoc]
  have hsum_eq : ∑ jp : Fin n₁ × Fin s, ‖Z_nat l jp j₂‖ ^ 2 = ∑ q : Fin r, ‖y q‖ ^ 2 := by
    simp_rw [hcol_eq]
    have hC : ((∑ jp : Fin n₁ × Fin s, ‖(U l *ᵥ y) jp‖ ^ 2 : ℝ) : ℂ) =
        ((∑ q : Fin r, ‖y q‖ ^ 2 : ℝ) : ℂ) := by
      have hdot : ∀ {ι : Type} [Fintype ι] (v : ι → ℂ),
          ((∑ i : ι, ‖v i‖ ^ 2 : ℝ) : ℂ) = dotProduct (star v) v := fun v ↦ by
        rw [dotProduct, Complex.ofReal_sum]
        exact Finset.sum_congr rfl fun i _ ↦ by
          rw [Pi.star_apply, Complex.star_def, Complex.conj_mul', Complex.ofReal_pow]
      rw [hdot (U l *ᵥ y), hdot y]
      calc dotProduct (star (U l *ᵥ y)) (U l *ᵥ y)
          = dotProduct (star y ᵥ* (U l)ᴴ) (U l *ᵥ y) := by rw [Matrix.star_mulVec]
        _ = dotProduct (star y) ((U l)ᴴ *ᵥ (U l *ᵥ y)) :=
            (Matrix.dotProduct_mulVec (star y) (U l)ᴴ _).symm
        _ = dotProduct (star y) (((U l)ᴴ * U l) *ᵥ y) := by rw [Matrix.mulVec_mulVec]
        _ = dotProduct (star y) y := by rw [hU_iso, Matrix.one_mulVec]
    exact Complex.ofReal_injective hC
  rw [hsum_eq, mul_comm]
  exact sum_sv_mul_right_row_sq_le hAssump1 l j₂

theorem norm_sum_sq_eq_sum_norm_sq_of_unique {ι E : Type*} [NormedAddCommGroup E]
    (s : Finset ι) (f : ι → E) (huniq : ∀ a ∈ s, ∀ b ∈ s, f a ≠ 0 → f b ≠ 0 → a = b) :
    ‖∑ i ∈ s, f i‖ ^ 2 = ∑ i ∈ s, ‖f i‖ ^ 2 := by
  by_cases hex : ∃ a ∈ s, f a ≠ 0
  · obtain ⟨a, has, hfa⟩ := hex
    rw [Finset.sum_eq_single a (fun b hbs hba ↦ by_contra fun hfb ↦ hba (huniq b hbs a has hfb hfa))
        (fun ha ↦ absurd has ha),
      Finset.sum_eq_single a (fun b hbs hba ↦ by
        have hfb : f b = 0 := by_contra fun hne ↦ hba (huniq b hbs a has hne hfa)
        rw [hfb, norm_zero, zero_pow two_ne_zero]) (fun ha ↦ absurd has ha)]
  · push Not at hex
    rw [Finset.sum_eq_zero fun i hi ↦ hex i hi,
      Finset.sum_eq_zero fun i hi ↦ by rw [hex i hi, norm_zero, zero_pow two_ne_zero],
      norm_zero, zero_pow two_ne_zero]

theorem normHankelLift_vecMulVec_single_mulVec_norm_sq {s n n₁ n₂ : ℕ}
    (hn : n₁ + n₂ = n + 1) (u : Fin s → ℂ) (j : Fin n) (x : Fin n₂ → ℂ)
    (j₁ : Fin n₁) (p : Fin s) :
    ‖(normHankelLift hn (Matrix.vecMulVec u (Pi.single j 1)) *ᵥ x) (j₁, p)‖ ^ 2 =
      ∑ j₂ : Fin n₂, if j₁.1 + j₂.1 = j.1 then
        (hankelWeight n₁ n₂ j : ℝ)⁻¹ * ‖u p‖ ^ 2 * ‖x j₂‖ ^ 2 else 0 := by
  have hmul : (normHankelLift hn (Matrix.vecMulVec u (Pi.single j 1)) *ᵥ x) (j₁, p) =
      ∑ j₂ : Fin n₂, if j₁.1 + j₂.1 = j.1 then
        ((Real.sqrt (hankelWeight n₁ n₂ j))⁻¹ : ℂ) * u p * x j₂ else 0 := by
    rw [Matrix.mulVec, dotProduct]
    refine Finset.sum_congr rfl fun j₂ _ ↦ ?_
    rw [normHankelLift_apply, Matrix.vecMulVec_apply]
    by_cases hsum : j₁.1 + j₂.1 = j.1
    · have hj_eq : (⟨j₁.1 + j₂.1, by have := j₁.isLt; have := j₂.isLt; omega⟩ : Fin n) = j :=
        Fin.ext hsum
      rw [ite_eq_left_iff.mpr fun h ↦ absurd hsum h, hj_eq, Pi.single_eq_same, mul_one, mul_assoc]
    · have hj_ne : (⟨j₁.1 + j₂.1, by have := j₁.isLt; have := j₂.isLt; omega⟩ : Fin n) ≠ j :=
        fun heq ↦ hsum (congrArg Fin.val heq)
      rw [ite_eq_right_iff.mpr fun h ↦ absurd h hsum, Pi.single_eq_of_ne hj_ne, mul_zero,
        mul_zero, zero_mul]
  rw [hmul, norm_sum_sq_eq_sum_norm_sq_of_unique Finset.univ _ (fun a _ b _ ha hb ↦ by
    have ha1 : j₁.1 + a.1 = j.1 := by
      split_ifs at ha with h <;> first | exact h | exact absurd rfl ha
    have hb1 : j₁.1 + b.1 = j.1 := by
      split_ifs at hb with h <;> first | exact h | exact absurd rfl hb
    exact Fin.ext (by omega))]
  refine Finset.sum_congr rfl fun j₂ _ ↦ ?_
  split_ifs
  · rw [norm_mul, norm_mul, norm_inv, Complex.norm_real,
      Real.norm_of_nonneg (Real.sqrt_nonneg _), mul_pow, mul_pow, inv_pow,
      Real.sq_sqrt (Nat.cast_nonneg _)]
  · simp

private lemma l2_opNorm_normHankelLift_vecMulVec_single_le {s n n₁ n₂ : ℕ}
    (hn₁ : 0 < n₁) (hn₂ : 0 < n₂) (hn : n₁ + n₂ = n + 1) (u : Fin s → ℂ) (j : Fin n) :
    ‖normHankelLift hn (Matrix.vecMulVec u (Pi.single j 1))‖ ≤
      vecL2Norm u / Real.sqrt (hankelWeight n₁ n₂ j) := by
  let A := normHankelLift hn (Matrix.vecMulVec u (Pi.single j 1))
  have hwpos : 0 < (hankelWeight n₁ n₂ j : ℝ) :=
    Nat.cast_pos.mpr (hankelWeight_pos hn₁ hn₂ hn j)
  have hbound : 0 ≤ vecL2Norm u / Real.sqrt (hankelWeight n₁ n₂ j) :=
    div_nonneg (vecL2Norm_nonneg u) (Real.sqrt_nonneg _)
  rw [Matrix.l2_opNorm_def]
  refine ContinuousLinearMap.opNorm_le_bound _ hbound fun x ↦ ?_
  change ‖WithLp.toLp 2 (A *ᵥ x.ofLp)‖ ≤ (vecL2Norm u / Real.sqrt (hankelWeight n₁ n₂ j)) * ‖x‖
  refine (sq_le_sq₀ (norm_nonneg _) (mul_nonneg hbound (norm_nonneg x))).mp ?_
  rw [EuclideanSpace.norm_sq_eq, mul_pow, EuclideanSpace.norm_sq_eq, div_pow, vecL2Norm_sq,
    Real.sq_sqrt hwpos.le]
  simp only [Fintype.sum_prod_type]
  calc ∑ j₁ : Fin n₁, ∑ p : Fin s, ‖(A *ᵥ x.ofLp) (j₁, p)‖ ^ 2
      = ∑ j₁ : Fin n₁, ∑ p : Fin s, ∑ j₂ : Fin n₂, (if j₁.1 + j₂.1 = j.1 then
          (hankelWeight n₁ n₂ j : ℝ)⁻¹ * ‖u p‖ ^ 2 * ‖x j₂‖ ^ 2 else 0) :=
          Finset.sum_congr rfl fun j₁ _ ↦ Finset.sum_congr rfl fun p _ ↦
            normHankelLift_vecMulVec_single_mulVec_norm_sq hn u j x.ofLp j₁ p
    _ = ∑ j₂ : Fin n₂, ∑ j₁ : Fin n₁, (if j₁.1 + j₂.1 = j.1 then
          (vecL2NormSq u / hankelWeight n₁ n₂ j) * ‖x j₂‖ ^ 2 else 0) := by
          simp_rw [fun j₁ : Fin n₁ ↦ Finset.sum_comm (s := Finset.univ) (t := Finset.univ)
            (f := fun p j₂ ↦ if j₁.1 + j₂.1 = j.1 then
              (hankelWeight n₁ n₂ j : ℝ)⁻¹ * ‖u p‖ ^ 2 * ‖x j₂‖ ^ 2 else 0)]
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun j₂ _ ↦ Finset.sum_congr rfl fun j₁ _ ↦ ?_
          split_ifs
          · rw [← Finset.sum_mul, ← Finset.mul_sum, vecL2NormSq_def, div_eq_inv_mul]
          · simp
    _ ≤ ∑ j₂ : Fin n₂, (vecL2NormSq u / hankelWeight n₁ n₂ j) * ‖x j₂‖ ^ 2 := by
          refine Finset.sum_le_sum fun j₂ _ ↦ ?_
          by_cases hex : ∃ j₁ : Fin n₁, j₁.1 + j₂.1 = j.1
          · obtain ⟨j₁₀, hj₁₀⟩ := hex
            rw [Finset.sum_eq_single j₁₀]
            · simp [hj₁₀]
            · intro j₁ _ hne
              exact ite_eq_right_iff.mpr fun h ↦ absurd (Fin.ext (by omega)) hne
            · intro hmem; exact absurd (Finset.mem_univ j₁₀) hmem
          · have hz : ∀ j₁ : Fin n₁, (if j₁.1 + j₂.1 = j.1 then
                  (vecL2NormSq u / hankelWeight n₁ n₂ j) * ‖x j₂‖ ^ 2 else 0) = 0 := fun j₁ ↦
                ite_eq_right_iff.mpr fun h ↦ absurd ⟨j₁, h⟩ hex
            simp [hz, mul_nonneg (div_nonneg (vecL2NormSq_nonneg u) hwpos.le) (sq_nonneg _)]
    _ = (vecL2NormSq u / hankelWeight n₁ n₂ j) * ∑ j₂ : Fin n₂, ‖x j₂‖ ^ 2 :=
          (Finset.mul_sum _ _ _).symm

theorem l2_opNorm_initTerm_le {K n s n₁ n₂ r : ℕ}
    [Nonempty (Fin K)] [Nonempty (Fin r)]
    (hn₁ : 0 < n₁) (hn₂ : 0 < n₂) (hn : n₁ + n₂ = n + 1)
    {B : Fin K → Matrix (Fin n) (Fin s) ℂ} {μ₀ : ℝ}
    (hB : HasMu0IncoherentColumns B μ₀)
    {U : Fin K → Matrix (Fin n₁ × Fin s) (Fin r) ℂ} {σ : Fin K → Fin r → ℝ}
    {V : Fin K → Matrix (Fin n₂) (Fin r) ℂ}
    {Z_nat : Fin K → Matrix (Fin n₁ × Fin s) (Fin n₂) ℂ} {μ₁ : ℝ}
    (hAssump1 : HasMu1Incoherence n U σ V Z_nat μ₁)
    (hZnat : ∀ l : Fin K, normHankelComplProj hn (Z_nat l) = 0)
    (k : Fin K) (j : Fin n) :
    ‖initTerm hn B Z_nat k j‖ ≤
      (K : ℝ) * μ₀ * s * μ₁ * r *
        (Finset.univ.sup' Finset.univ_nonempty (fun l' ↦ maxSV (σ l'))) / n := by
  let σ_max := Finset.univ.sup' Finset.univ_nonempty (fun l' ↦ maxSV (σ l'))
  have hσ_max_nn : 0 ≤ σ_max := by
    have hpos := maxSV_pos ((isPosCompactSVD_iff _ _ _ _).mp (hAssump1.isSVD k) |>.2.2.1)
    exact hpos.le.trans (Finset.le_sup' (fun l' ↦ maxSV (σ l')) (Finset.mem_univ k))
  have hμs_nn : 0 ≤ μ₀ * s := mul_nonneg hB.mu0_nonneg (Nat.cast_nonneg s)
  have hy_bd : ‖ySample B Z_nat j‖ ≤
      (K : ℝ) * Real.sqrt (μ₀ * s) * Real.sqrt (hankelWeight n₁ n₂ j) * (μ₁ * r / n) * σ_max := by
    rw [ySample, jointMeasOp_apply]
    have hterm : ∀ l : Fin K, ‖measOp (B l) (normHankelAdjoint n (Z_nat l)) j‖ ≤
        Real.sqrt (μ₀ * s) * (Real.sqrt (hankelWeight n₁ n₂ j) * (μ₁ * r / n) * σ_max) := by
      intro l
      rw [measOp_apply]
      have h1 : ‖∑ p : Fin s, B l j p * normHankelAdjoint n (Z_nat l) p j‖ ≤
          ∑ p : Fin s, ‖B l j p‖ * ‖xScaled Z_nat l j p‖ :=
        (norm_sum_le _ _).trans (Finset.sum_le_sum fun p _ ↦ by rw [norm_mul]; rfl)
      have h2 : ∑ p : Fin s, ‖B l j p‖ * ‖xScaled Z_nat l j p‖ ≤
          Real.sqrt (∑ p : Fin s, ‖B l j p‖ ^ 2) * vecL2Norm (xScaled Z_nat l j) := by
        refine (sq_le_sq₀ (Finset.sum_nonneg fun _ _ ↦ by positivity)
          (mul_nonneg (Real.sqrt_nonneg _) (vecL2Norm_nonneg _))).mp ?_
        rw [mul_pow, Real.sq_sqrt (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _), vecL2Norm_sq,
          vecL2NormSq_def]
        exact Finset.sum_mul_sq_le_sq_mul_sq Finset.univ
          (fun p : Fin s ↦ ‖B l j p‖) (fun p : Fin s ↦ ‖xScaled Z_nat l j p‖)
      exact h1.trans (h2.trans (mul_le_mul (Real.sqrt_le_sqrt (hB.sum_norm_sq_le l j))
        (vecL2Norm_xScaled_le hn₁ hn₂ hn hAssump1 hZnat l j)
        (vecL2Norm_nonneg _) (Real.sqrt_nonneg _)))
    calc ‖∑ l : Fin K, measOp (B l) (normHankelAdjoint n (Z_nat l)) j‖
        ≤ ∑ l : Fin K, ‖measOp (B l) (normHankelAdjoint n (Z_nat l)) j‖ := norm_sum_le _ _
      _ ≤ ∑ _l : Fin K,
            (Real.sqrt (μ₀ * s) * (Real.sqrt (hankelWeight n₁ n₂ j) * (μ₁ * r / n) * σ_max)) :=
          Finset.sum_le_sum fun l _ ↦ hterm l
      _ = (K : ℝ) * Real.sqrt (μ₀ * s) * Real.sqrt (hankelWeight n₁ n₂ j) *
            (μ₁ * r / n) * σ_max := by
          rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]; ring
  have hvec_eq : ySample B Z_nat j • measAtom (B k) j =
      Matrix.vecMulVec (ySample B Z_nat j • codebookVec (B k) j) (Pi.single j 1) := by
    ext p i; simp [measAtom_def, Matrix.vecMulVec_apply, mul_assoc]
  rw [initTerm_def, hvec_eq]
  have hcode_norm : vecL2Norm (codebookVec (B k) j) ≤ Real.sqrt (μ₀ * s) := by
    refine (sq_le_sq₀ (vecL2Norm_nonneg _) (Real.sqrt_nonneg _)).mp ?_
    rw [vecL2Norm_sq, Real.sq_sqrt hμs_nn, vecL2NormSq_def]
    simpa [codebookVec_apply, norm_star] using hB.sum_norm_sq_le k j
  have hsmul_norm : vecL2Norm (ySample B Z_nat j • codebookVec (B k) j) =
      ‖ySample B Z_nat j‖ * vecL2Norm (codebookVec (B k) j) := by
    refine (sq_eq_sq₀ (vecL2Norm_nonneg _) (mul_nonneg (norm_nonneg _) (vecL2Norm_nonneg _))).mp ?_
    rw [vecL2Norm_sq, mul_pow, vecL2Norm_sq, vecL2NormSq_def, vecL2NormSq_def, Finset.mul_sum]
    exact Finset.sum_congr rfl fun p _ ↦ by rw [Pi.smul_apply, smul_eq_mul, norm_mul, mul_pow]
  have hwpos := sqrt_hankelWeight_pos hn₁ hn₂ hn j
  calc ‖normHankelLift hn
          (Matrix.vecMulVec (ySample B Z_nat j • codebookVec (B k) j) (Pi.single j 1))‖
      ≤ vecL2Norm (ySample B Z_nat j • codebookVec (B k) j) / Real.sqrt (hankelWeight n₁ n₂ j) :=
        l2_opNorm_normHankelLift_vecMulVec_single_le hn₁ hn₂ hn _ j
    _ = ‖ySample B Z_nat j‖ * vecL2Norm (codebookVec (B k) j) /
          Real.sqrt (hankelWeight n₁ n₂ j) := by rw [hsmul_norm]
    _ ≤ ((K : ℝ) * Real.sqrt (μ₀ * s) * Real.sqrt (hankelWeight n₁ n₂ j) *
            (μ₁ * r / n) * σ_max) * Real.sqrt (μ₀ * s) / Real.sqrt (hankelWeight n₁ n₂ j) :=
          div_le_div_of_nonneg_right
            (mul_le_mul hy_bd hcode_norm (vecL2Norm_nonneg _) (by positivity [hAssump1.mu1_pos]))
            hwpos.le
    _ = (K : ℝ) * μ₀ * s * μ₁ * r * σ_max / n := by
          have heq : ((K : ℝ) * Real.sqrt (μ₀ * s) * Real.sqrt (hankelWeight n₁ n₂ j) *
              (μ₁ * r / n) * σ_max) * Real.sqrt (μ₀ * s) / Real.sqrt (hankelWeight n₁ n₂ j) =
              ((K : ℝ) * (Real.sqrt (μ₀ * s) * Real.sqrt (μ₀ * s)) * (μ₁ * r / n) * σ_max) *
                (Real.sqrt (hankelWeight n₁ n₂ j) / Real.sqrt (hankelWeight n₁ n₂ j)) := by ring
          rw [heq, Real.mul_self_sqrt hμs_nn, div_self hwpos.ne', mul_one]; ring

theorem integrable_sum_aux {Ω E ι : Type*} [MeasurableSpace Ω] {μ : MeasureTheory.Measure Ω}
    [NormedAddCommGroup E] (s : Finset ι) {f : ι → Ω → E}
    (hf : ∀ i ∈ s, MeasureTheory.Integrable (f i) μ) :
    MeasureTheory.Integrable (fun ω ↦ ∑ i ∈ s, f i ω) μ := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    simp only [Finset.sum_insert ha]
    exact (hf a (Finset.mem_insert_self a s)).add
      (ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi))

theorem integral_sum_aux {Ω E ι : Type*} [MeasurableSpace Ω] {μ : MeasureTheory.Measure Ω}
    [NormedAddCommGroup E] [NormedSpace ℝ E] (s : Finset ι) {f : ι → Ω → E}
    (hf : ∀ i ∈ s, MeasureTheory.Integrable (f i) μ) :
    ∫ ω, ∑ i ∈ s, f i ω ∂μ = ∑ i ∈ s, ∫ ω, f i ω ∂μ := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    simp only [Finset.sum_insert ha]
    rw [MeasureTheory.integral_add (hf a (Finset.mem_insert_self a s))
      (integrable_sum_aux s fun i hi ↦ hf i (Finset.mem_insert_of_mem hi)),
      ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi)]

private lemma measurable_codebook_entry {Ω : Type*} [MeasurableSpace Ω]
    {ℙ : MeasureTheory.Measure Ω} {K n s : ℕ}
    {B : Ω → Fin K → Matrix (Fin n) (Fin s) ℂ} {F : MeasureTheory.Measure (Fin s → ℂ)} {μ₀ : ℝ}
    (hCode : IsIIDMu0Codebook ℙ B F μ₀) (l : Fin K) (j : Fin n) (p : Fin s) :
    Measurable (fun ω ↦ B ω l j p) := by
  have heq : (fun ω ↦ B ω l j p) = fun ω ↦ star (codebookVec (B ω l) j p) := by
    funext ω; rw [codebookVec_apply, star_star]
  rw [heq]
  exact continuous_star.measurable.comp ((measurable_pi_apply p).comp (hCode.measurable l j))

theorem measurable_initTerm {Ω : Type*} [MeasurableSpace Ω]
    {ℙ : MeasureTheory.Measure Ω} {K n s n₁ n₂ : ℕ} (hn : n₁ + n₂ = n + 1)
    {B : Ω → Fin K → Matrix (Fin n) (Fin s) ℂ} {F : MeasureTheory.Measure (Fin s → ℂ)} {μ₀ : ℝ}
    (hCode : IsIIDMu0Codebook ℙ B F μ₀)
    (Z_nat : Fin K → Matrix (Fin n₁ × Fin s) (Fin n₂) ℂ) (k : Fin K) (j : Fin n) :
    Measurable (fun ω ↦ initTerm hn (B ω) Z_nat k j) := by
  have heq : (fun ω ↦ initTerm hn (B ω) Z_nat k j) =
      fun ω ↦ initTermOfSlice hn Z_nat k j (fun l ↦ codebookVec (B ω l) j) := by
    funext ω; exact (initTermOfSlice_eq hn (B ω) Z_nat k j).symm
  rw [heq]
  exact (continuous_initTermOfSlice hn Z_nat k j).measurable.comp
    (measurable_pi_iff.mpr fun l ↦ hCode.measurable l j)

theorem integrable_initTerm {Ω : Type*} [MeasurableSpace Ω]
    {ℙ : MeasureTheory.Measure Ω} {K n s n₁ n₂ r : ℕ}
    [Nonempty (Fin K)] [Nonempty (Fin r)]
    (hn₁ : 0 < n₁) (hn₂ : 0 < n₂) (hn : n₁ + n₂ = n + 1)
    {B : Ω → Fin K → Matrix (Fin n) (Fin s) ℂ} {F : MeasureTheory.Measure (Fin s → ℂ)} {μ₀ : ℝ}
    (hCode : IsIIDMu0Codebook ℙ B F μ₀)
    {U : Fin K → Matrix (Fin n₁ × Fin s) (Fin r) ℂ} {σ : Fin K → Fin r → ℝ}
    {V : Fin K → Matrix (Fin n₂) (Fin r) ℂ}
    {Z_nat : Fin K → Matrix (Fin n₁ × Fin s) (Fin n₂) ℂ} {μ₁ : ℝ}
    (hAssump1 : HasMu1Incoherence n U σ V Z_nat μ₁)
    (hZnat : ∀ l : Fin K, normHankelComplProj hn (Z_nat l) = 0)
    (k : Fin K) (j : Fin n) :
    MeasureTheory.Integrable (fun ω ↦ initTerm hn (B ω) Z_nat k j) ℙ := by
  have : MeasureTheory.IsProbabilityMeasure ℙ := hCode.isProb
  let L₀ := (K : ℝ) * μ₀ * s * μ₁ * r *
    (Finset.univ.sup' Finset.univ_nonempty (fun l' ↦ maxSV (σ l'))) / n
  refine MeasureTheory.Integrable.of_bound
    (measurable_initTerm hn hCode Z_nat k j).aestronglyMeasurable L₀ ?_
  filter_upwards [hCode.ae_hasMu0IncoherentColumns] with ω hω
  exact l2_opNorm_initTerm_le hn₁ hn₂ hn hω hAssump1 hZnat k j

private lemma integrable_codebook_entry_mul_star {Ω : Type*} [MeasurableSpace Ω]
    {ℙ : MeasureTheory.Measure Ω} {K n s : ℕ}
    {B : Ω → Fin K → Matrix (Fin n) (Fin s) ℂ} {F : MeasureTheory.Measure (Fin s → ℂ)} {μ₀ : ℝ}
    (hCode : IsIIDMu0Codebook ℙ B F μ₀) (l k : Fin K) (j : Fin n) (q p : Fin s) :
    MeasureTheory.Integrable (fun ω ↦ B ω l j q * star (B ω k j p)) ℙ := by
  have : MeasureTheory.IsProbabilityMeasure ℙ := hCode.isProb
  have hmeas : Measurable (fun ω ↦ B ω l j q * star (B ω k j p)) :=
    (measurable_codebook_entry hCode l j q).mul
      (continuous_star.measurable.comp (measurable_codebook_entry hCode k j p))
  refine MeasureTheory.Integrable.of_bound hmeas.aestronglyMeasurable μ₀ ?_
  filter_upwards [hCode.ae_hasMu0IncoherentColumns] with ω hω
  rw [norm_mul, norm_star, ← Real.sq_sqrt hω.mu0_nonneg, sq]
  exact mul_le_mul (hω.norm_entry_le l j q) (hω.norm_entry_le k j p) (norm_nonneg _)
    (Real.sqrt_nonneg _)

theorem integrable_ySample_norm_sq {Ω : Type*} [MeasurableSpace Ω]
    {ℙ : MeasureTheory.Measure Ω} {K n s n₁ n₂ : ℕ}
    {B : Ω → Fin K → Matrix (Fin n) (Fin s) ℂ} {F : MeasureTheory.Measure (Fin s → ℂ)} {μ₀ : ℝ}
    (hCode : IsIIDMu0Codebook ℙ B F μ₀)
    (Z_nat : Fin K → Matrix (Fin n₁ × Fin s) (Fin n₂) ℂ) (j : Fin n) :
    MeasureTheory.Integrable (fun ω ↦ ‖ySample (B ω) Z_nat j‖ ^ 2) ℙ := by
  have : MeasureTheory.IsProbabilityMeasure ℙ := hCode.isProb
  have hmeas_y : Measurable (fun ω ↦ ySample (B ω) Z_nat j) := by
    have heq : (fun ω ↦ ySample (B ω) Z_nat j) =
        fun ω ↦ ∑ l : Fin K, ∑ p : Fin s, B ω l j p * xScaled Z_nat l j p := by
      funext ω
      rw [ySample, jointMeasOp_apply]
      exact Finset.sum_congr rfl fun l _ ↦ measOp_apply (B ω l) (normHankelAdjoint n (Z_nat l)) j
    rw [heq]
    exact Finset.measurable_sum Finset.univ fun l _ ↦ Finset.measurable_sum Finset.univ fun p _ ↦
      (measurable_codebook_entry hCode l j p).mul measurable_const
  let C := ∑ l : Fin K, ∑ p : Fin s, ‖xScaled Z_nat l j p‖
  refine MeasureTheory.Integrable.of_bound
    ((continuous_norm.pow 2).measurable.comp hmeas_y).aestronglyMeasurable (μ₀ * C ^ 2) ?_
  filter_upwards [hCode.ae_hasMu0IncoherentColumns] with ω hω
  have hnorm : ‖ySample (B ω) Z_nat j‖ ≤ Real.sqrt μ₀ * C := by
    rw [ySample, jointMeasOp_apply]
    calc ‖∑ l : Fin K, measOp (B ω l) (normHankelAdjoint n (Z_nat l)) j‖
        ≤ ∑ l : Fin K, ∑ p : Fin s, ‖B ω l j p‖ * ‖xScaled Z_nat l j p‖ := by
          refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun l _ ↦ ?_)
          rw [measOp_apply]
          exact (norm_sum_le _ _).trans (Finset.sum_le_sum fun p _ ↦ by rw [norm_mul]; rfl)
      _ ≤ ∑ l : Fin K, ∑ p : Fin s, Real.sqrt μ₀ * ‖xScaled Z_nat l j p‖ :=
          Finset.sum_le_sum fun l _ ↦ Finset.sum_le_sum fun p _ ↦
            mul_le_mul_of_nonneg_right (hω.norm_entry_le l j p) (norm_nonneg _)
      _ = Real.sqrt μ₀ * C := by simp [C, Finset.mul_sum]
  rw [Real.norm_of_nonneg (sq_nonneg _), ← Real.sq_sqrt hω.mu0_nonneg, ← mul_pow]
  exact pow_le_pow_left₀ (norm_nonneg _) hnorm 2

theorem sum_initTermMean_eq {Ω : Type*} [MeasurableSpace Ω]
    {ℙ : MeasureTheory.Measure Ω} {K n s n₁ n₂ r : ℕ}
    [Nonempty (Fin K)] [Nonempty (Fin r)]
    (hn₁ : 0 < n₁) (hn₂ : 0 < n₂) (hn : n₁ + n₂ = n + 1)
    {B : Ω → Fin K → Matrix (Fin n) (Fin s) ℂ} {F : MeasureTheory.Measure (Fin s → ℂ)} {μ₀ : ℝ}
    (hCode : IsIIDMu0Codebook ℙ B F μ₀)
    {U : Fin K → Matrix (Fin n₁ × Fin s) (Fin r) ℂ} {σ : Fin K → Fin r → ℝ}
    {V : Fin K → Matrix (Fin n₂) (Fin r) ℂ}
    {Z_nat : Fin K → Matrix (Fin n₁ × Fin s) (Fin n₂) ℂ} {μ₁ : ℝ}
    (hAssump1 : HasMu1Incoherence n U σ V Z_nat μ₁)
    (hZnat : ∀ l : Fin K, normHankelComplProj hn (Z_nat l) = 0)
    (k : Fin K) :
    ∑ j : Fin n, initTermMean ℙ hn B Z_nat k j = Z_nat k := by
  have hint_j : ∀ j ∈ (Finset.univ : Finset (Fin n)),
      MeasureTheory.Integrable (fun ω ↦ initTerm hn (B ω) Z_nat k j) ℙ := fun j _ ↦
    integrable_initTerm hn₁ hn₂ hn hCode hAssump1 hZnat k j
  have hsum_int : ∑ j : Fin n, initTermMean ℙ hn B Z_nat k j =
      ∫ ω, spectralInitPre hn (B ω) Z_nat k ∂ℙ := by
    simp only [initTermMean_def, ← integral_sum_aux Finset.univ hint_j,
      sum_initTerm_eq_spectralInitPre]
  have hint_pre : MeasureTheory.Integrable (fun ω ↦ spectralInitPre hn (B ω) Z_nat k) ℙ := by
    simp_rw [← sum_initTerm_eq_spectralInitPre]
    exact integrable_sum_aux Finset.univ hint_j
  rw [hsum_int]
  ext jp j₂
  rcases jp with ⟨j₁, p⟩
  let entryCLM : Matrix (Fin n₁ × Fin s) (Fin n₂) ℂ →L[ℝ] ℂ :=
    LinearMap.toContinuousLinearMap (matrixEntryLM (j₁, p) j₂)
  change entryCLM (∫ ω, spectralInitPre hn (B ω) Z_nat k ∂ℙ) = Z_nat k (j₁, p) j₂
  rw [← entryCLM.integral_comp_comm hint_pre]
  let j : Fin n := hankelSumIdx hn j₁ j₂
  have hcell : ∀ ω : Ω, entryCLM (spectralInitPre hn (B ω) Z_nat k) =
      ((Real.sqrt (hankelWeight n₁ n₂ j))⁻¹ : ℂ) *
        ∑ l : Fin K, ∑ q : Fin s,
          (B ω l j q * star (B ω k j p)) * normHankelAdjoint n (Z_nat l) q j := by
    intro ω
    change spectralInitPre hn (B ω) Z_nat k (j₁, p) j₂ = _
    rw [spectralInitPre_def, normHankelLift_apply, measAdjoint_apply, jointMeasOp_apply]
    change ((Real.sqrt (hankelWeight n₁ n₂ j))⁻¹ : ℂ) *
        ((∑ l : Fin K, measOp (B ω l) (normHankelAdjoint n (Z_nat l)) j) * star (B ω k j p)) = _
    rw [Finset.sum_mul]
    congr 1
    refine Finset.sum_congr rfl fun l _ ↦ ?_
    rw [measOp_apply, Finset.sum_mul]
    refine Finset.sum_congr rfl fun q _ ↦ ?_
    ring
  simp_rw [hcell, MeasureTheory.integral_const_mul]
  have hint_lq : ∀ l : Fin K, ∀ q : Fin s,
      MeasureTheory.Integrable
        (fun ω ↦ (B ω l j q * star (B ω k j p)) * normHankelAdjoint n (Z_nat l) q j) ℙ :=
    fun l q ↦ (integrable_codebook_entry_mul_star hCode l k j q p).mul_const _
  have hint_l : ∀ l ∈ (Finset.univ : Finset (Fin K)),
      MeasureTheory.Integrable (fun ω ↦ ∑ q : Fin s,
        (B ω l j q * star (B ω k j p)) * normHankelAdjoint n (Z_nat l) q j) ℙ :=
    fun l _ ↦ integrable_sum_aux Finset.univ fun q _ ↦ hint_lq l q
  rw [integral_sum_aux Finset.univ hint_l]
  have hterm : ∀ l : Fin K,
      (∫ ω, ∑ q : Fin s,
        (B ω l j q * star (B ω k j p)) * normHankelAdjoint n (Z_nat l) q j ∂ℙ) =
      if l = k then normHankelAdjoint n (Z_nat k) p j else 0 := by
    intro l
    rw [integral_sum_aux Finset.univ fun q _ ↦ hint_lq l q]
    by_cases hlk : l = k
    · subst hlk
      rw [ite_eq_left_iff.mpr fun h ↦ absurd rfl h, Finset.sum_eq_single p]
      · rw [MeasureTheory.integral_mul_const, hCode.integral_entry_mul_star l l j p p]; simp
      · intro q _ hqp
        rw [MeasureTheory.integral_mul_const, hCode.integral_entry_mul_star l l j q p]; simp [hqp]
      · intro hp; exact absurd (Finset.mem_univ p) hp
    · rw [ite_eq_right_iff.mpr fun h ↦ absurd h hlk]
      refine Finset.sum_eq_zero fun q _ ↦ ?_
      rw [MeasureTheory.integral_mul_const, hCode.integral_entry_mul_star l k j q p]; simp [hlk]
  simp_rw [hterm]
  simp only [Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
  have hproj : normHankelProj hn (Z_nat k) = Z_nat k := (sub_eq_zero.mp (hZnat k)).symm
  have hval := congrArg (fun M : Matrix (Fin n₁ × Fin s) (Fin n₂) ℂ ↦ M (j₁, p) j₂) hproj
  rw [normHankelProj_def, normHankelLift_apply] at hval
  exact hval

theorem integral_norm_sq_ySample {Ω : Type*} [MeasurableSpace Ω]
    {ℙ : MeasureTheory.Measure Ω} {K n s n₁ n₂ : ℕ}
    {B : Ω → Fin K → Matrix (Fin n) (Fin s) ℂ} {F : MeasureTheory.Measure (Fin s → ℂ)} {μ₀ : ℝ}
    (hCode : IsIIDMu0Codebook ℙ B F μ₀)
    (Z_nat : Fin K → Matrix (Fin n₁ × Fin s) (Fin n₂) ℂ) (j : Fin n) :
    ∫ ω, ‖ySample (B ω) Z_nat j‖ ^ 2 ∂ℙ = ∑ l : Fin K, vecL2NormSq (xScaled Z_nat l j) := by
  have hint_norm := integrable_ySample_norm_sq hCode Z_nat j
  have hC : Complex.ofRealCLM (∫ ω, ‖ySample (B ω) Z_nat j‖ ^ 2 ∂ℙ) =
      ((∑ l : Fin K, vecL2NormSq (xScaled Z_nat l j) : ℝ) : ℂ) := by
    rw [← Complex.ofRealCLM.integral_comp_comm hint_norm]
    have hexpand : ∀ ω : Ω, Complex.ofRealCLM (‖ySample (B ω) Z_nat j‖ ^ 2) =
        ∑ l : Fin K, ∑ p : Fin s, ∑ l' : Fin K, ∑ p' : Fin s,
          (B ω l j p * star (B ω l' j p')) *
            (xScaled Z_nat l j p * star (xScaled Z_nat l' j p')) := by
      intro ω
      change ((‖ySample (B ω) Z_nat j‖ ^ 2 : ℝ) : ℂ) = _
      have hsq : ((‖ySample (B ω) Z_nat j‖ ^ 2 : ℝ) : ℂ) =
          ySample (B ω) Z_nat j * star (ySample (B ω) Z_nat j) := by
        rw [Complex.ofReal_pow, ← Complex.conj_mul', ← Complex.star_def, mul_comm]
      have hy : ySample (B ω) Z_nat j =
          ∑ l : Fin K, ∑ p : Fin s, B ω l j p * xScaled Z_nat l j p := by
        rw [ySample, jointMeasOp_apply]
        exact Finset.sum_congr rfl fun l _ ↦ measOp_apply (B ω l) (normHankelAdjoint n (Z_nat l)) j
      rw [hsq, hy, Finset.sum_mul]
      refine Finset.sum_congr rfl fun l _ ↦ ?_
      rw [Finset.sum_mul]
      refine Finset.sum_congr rfl fun p _ ↦ ?_
      simp only [star_sum, star_mul', Finset.mul_sum]
      refine Finset.sum_congr rfl fun l' _ ↦ Finset.sum_congr rfl fun p' _ ↦ ?_
      ring
    simp_rw [hexpand]
    have hint4 : ∀ l p l' p', MeasureTheory.Integrable
        (fun ω ↦ (B ω l j p * star (B ω l' j p')) *
          (xScaled Z_nat l j p * star (xScaled Z_nat l' j p'))) ℙ := fun l p l' p' ↦
      (integrable_codebook_entry_mul_star hCode l l' j p p').mul_const _
    have hint3 : ∀ l p l', MeasureTheory.Integrable
        (fun ω ↦ ∑ p' : Fin s, (B ω l j p * star (B ω l' j p')) *
          (xScaled Z_nat l j p * star (xScaled Z_nat l' j p'))) ℙ := fun l p l' ↦
      integrable_sum_aux Finset.univ fun p' _ ↦ hint4 l p l' p'
    have hint2 : ∀ l p, MeasureTheory.Integrable
        (fun ω ↦ ∑ l' : Fin K, ∑ p' : Fin s, (B ω l j p * star (B ω l' j p')) *
          (xScaled Z_nat l j p * star (xScaled Z_nat l' j p'))) ℙ := fun l p ↦
      integrable_sum_aux Finset.univ fun l' _ ↦ hint3 l p l'
    have hint1 : ∀ l, MeasureTheory.Integrable
        (fun ω ↦ ∑ p : Fin s, ∑ l' : Fin K, ∑ p' : Fin s, (B ω l j p * star (B ω l' j p')) *
          (xScaled Z_nat l j p * star (xScaled Z_nat l' j p'))) ℙ := fun l ↦
      integrable_sum_aux Finset.univ fun p _ ↦ hint2 l p
    rw [integral_sum_aux Finset.univ fun l _ ↦ hint1 l]
    simp only [Complex.ofReal_sum, vecL2NormSq_def]
    refine Finset.sum_congr rfl fun l _ ↦ ?_
    rw [integral_sum_aux Finset.univ fun p _ ↦ hint2 l p]
    refine Finset.sum_congr rfl fun p _ ↦ ?_
    rw [integral_sum_aux Finset.univ fun l' _ ↦ hint3 l p l']
    rw [Finset.sum_eq_single l]
    · rw [integral_sum_aux Finset.univ fun p' _ ↦ hint4 l p l p', Finset.sum_eq_single p]
      · rw [MeasureTheory.integral_mul_const, hCode.integral_entry_mul_star l l j p p]
        simp only [and_self, ↓reduceIte, one_mul, Complex.star_def, Complex.ofReal_pow,
          ← Complex.conj_mul', mul_comm]
      · intro p' _ hp'
        rw [MeasureTheory.integral_mul_const, hCode.integral_entry_mul_star l l j p p']
        simp [Ne.symm hp']
      · intro hp; exact absurd (Finset.mem_univ p) hp
    · intro l' _ hl'
      rw [integral_sum_aux Finset.univ fun p' _ ↦ hint4 l p l' p']
      refine Finset.sum_eq_zero fun p' _ ↦ ?_
      rw [MeasureTheory.integral_mul_const, hCode.integral_entry_mul_star l l' j p p']
      simp [Ne.symm hl']
    · intro hl; exact absurd (Finset.mem_univ l) hl
  exact Complex.ofReal_injective hC


end Papers.arxiv_2410_08607
