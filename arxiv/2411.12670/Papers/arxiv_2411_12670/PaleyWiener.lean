module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Akram Aldroubi, Victor Bailey, Ilya
   Krishtal, Brendan Miller, Armenak Petrosyan, "Reconstructing Graph Signals from Noisy
   Dynamical Samples", arXiv:2411.12670 (v1), https://arxiv.org/abs/2411.12670v1. Original paper
   copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.Matrix.Normed
public import Mathlib.Analysis.Normed.Algebra.MatrixExponential
public import Mathlib.Analysis.SpecialFunctions.ExpDeriv
public import Mathlib.Analysis.SpecialFunctions.Exponential
public import Papers.arxiv_2411_12670.GraphOperator

/-!
# Paley-Wiener Spaces, Dynamical Evolution, and Sampling Matrices on Graphs

This module formalizes the Paley-Wiener subspaces, continuous and discrete dynamical evolution, and
space-time sampling matrices from Section 1 and Section 2 of Aldroubi, Bailey, Krishtal, Miller,
and Petrosyan, *Reconstructing Graph Signals from Noisy Dynamical Samples* (`arXiv:2411.12670v1`),
on canonical `Matrix.unitaryGroup V ℂ` and `EuclideanSpace ℂ V` ($\ell^2(V)$) carriers:

1. **Paley-Wiener Spaces in $\ell^2(V)$**:
   Intrinsic frequency-cutoff Paley-Wiener subspaces $PW_\omega(A) \subseteq \ell^2(V)$
   (`paleyWienerCutoff`), indexed Paley-Wiener subspaces $PW_k \subseteq \ell^2(V)$
   (`paleyWienerSpace`), and their characterization via $\Pi_k$ and spectral coordinates.
2. **Continuous and Discrete Dynamical Evolution on Graphs**:
   The intrinsic continuous-time initial value problem trajectory $u(t) = e^{tA} u_0$
   (`ivpTrajectory`) solving $\dot{u}(t) = A u(t)$, $u(0) = u_0$ in $\ell^2(V)$, its spectral
   representation, the discrete-time trajectory $u_m = A^m u_0$ (`discreteTrajectory`), and
   invariance of $PW_\omega(A)$ and $PW_k$ under continuous and discrete evolution.
3. **Vertex Sub-Sampling and Space-Time Dynamical Sampling Operators**:
   The diagonal vertex sub-sampling projection matrix $S_\Omega$ (`subSamplingMatrix`), the full
   space-time dynamical sampling matrix $\mathcal{A}_\Omega$ (`dynamicalSamplingMatrix`), and the
   subspace-restricted dynamical sampling operators $\mathcal{A}_{(W, \Omega)}$
   (`subspaceDynamicalSamplingMatrix`, `submoduleDynamicalSamplingMap`).

## Main declarations

* `Papers.arxiv_2411_12670.paleyWienerCutoff`, `Papers.arxiv_2411_12670.paleyWienerSpace`:
  Paley-Wiener subspaces $PW_\omega(A)$ and $PW_k$ of $\ell^2(V)$ (`EuclideanSpace ℂ V`).
* `Papers.arxiv_2411_12670.ivpTrajectory`, `Papers.arxiv_2411_12670.discreteTrajectory`:
  Continuous-time and discrete-time evolution trajectories in $\ell^2(V)$.
* `Papers.arxiv_2411_12670.subSamplingMatrix`,
  `Papers.arxiv_2411_12670.dynamicalSamplingMatrix`,
  `Papers.arxiv_2411_12670.subspaceDynamicalSamplingMatrix`,
  `Papers.arxiv_2411_12670.submoduleDynamicalSamplingMap`: Vertex sub-sampling matrix $S_\Omega$
  and space-time dynamical sampling matrices/operators $\mathcal{A}_\Omega$ and
  $\mathcal{A}_{(W, \Omega)}$.

## Source correspondence

* Section 1, Eq. (1) (`\label{DFM1}`, `main.tex` lines 102–110): `ivpTrajectory`,
  `hasDerivAt_ivpTrajectory`, `ivpTrajectory_mem_paleyWienerCutoff`,
  `ivpTrajectory_mem_paleyWienerSpace`.
* Section 1.2, Definition 2 (`\label{PW}`, `main.tex` lines 191–198): `paleyWienerCutoff`,
  `paleyWienerCutoff_spectralMatrix`, `paleyWienerSpace`, `mem_paleyWienerSpace_iff_pwProj`,
  `mem_paleyWienerSpace_iff_exists_coordPWProj`, `paleyWienerCutoff_eq_paleyWienerSpace`.
* Section 2, Definition 3 (`main.tex` lines 240–246), Eq. (2) (`\label{AOmatrix}`, lines 249–254),
  and Section 3.1, Eq. (3) (`\label{DIVP}`, lines 410–414) & Remark 1(2) (line 454):
  `discreteTrajectory`, `subSamplingMatrix`, `dynamicalSamplingMatrix`,
  `subspaceDynamicalSamplingMatrix`, `submoduleDynamicalSamplingMap`,
  `submoduleDynamicalSamplingMap_apply`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2411_12670

open Finset Matrix SimpleGraph
open scoped ComplexOrder InnerProductSpace

variable {V : Type*} [Fintype V] [DecidableEq V] {n : ℕ}

private lemma mul_conjTranspose_of_mem_unitaryGroup {B : Matrix V V ℂ}
    (hB : B ∈ Matrix.unitaryGroup V ℂ) : B * Bᴴ = 1 :=
  Matrix.mem_unitaryGroup_iff.mp hB

private lemma conjTranspose_mul_of_mem_unitaryGroup {B : Matrix V V ℂ}
    (hB : B ∈ Matrix.unitaryGroup V ℂ) : Bᴴ * B = 1 :=
  Matrix.mem_unitaryGroup_iff'.mp hB

/-!
## Section 1: Paley-Wiener Spaces in $\ell^2(V)$
-/

/-- Intrinsic frequency-cutoff Paley-Wiener space $PW_\omega(A) \subseteq \ell^2(V)$ defined as the
span of all eigenvectors of $A$ in `EuclideanSpace ℂ V` whose real eigenvalue is bounded above by
$\omega$. -/
noncomputable def paleyWienerCutoff (A : Matrix V V ℂ) (ω : ℝ) :
    Submodule ℂ (EuclideanSpace ℂ V) :=
  Submodule.span ℂ {v : EuclideanSpace ℂ V | ∃ μ : ℝ, μ ≤ ω ∧ A.toEuclideanLin v = (μ : ℂ) • v}

theorem paleyWienerCutoff_def (A : Matrix V V ℂ) (ω : ℝ) :
    paleyWienerCutoff A ω =
      Submodule.span ℂ
        {v : EuclideanSpace ℂ V | ∃ μ : ℝ, μ ≤ ω ∧ A.toEuclideanLin v = (μ : ℂ) • v} := by
  rfl

private lemma spectralMatrix_mulVec_col {B : Matrix V V ℂ} (hB : B * Bᴴ = 1)
    (d : V → ℝ) (i : V) :
    spectralMatrix B d *ᵥ (fun x : V ↦ Bᴴ x i) = (d i : ℂ) • (fun x : V ↦ Bᴴ x i) := by
  have hcol : (fun x : V ↦ Bᴴ x i) = Bᴴ *ᵥ Pi.single i 1 := by ext x; simp
  rw [hcol]
  calc
    spectralMatrix B d *ᵥ (Bᴴ *ᵥ Pi.single i 1)
      = (Bᴴ * Matrix.diagonal (fun j ↦ (d j : ℂ)) * (B * Bᴴ)) *ᵥ Pi.single i 1 := by
        rw [spectralMatrix_def, mulVec_mulVec, Matrix.mul_assoc, Matrix.mul_assoc]
    _ = Bᴴ *ᵥ (Matrix.diagonal (fun j ↦ (d j : ℂ)) *ᵥ Pi.single i 1) := by
        rw [hB, Matrix.mul_one, ← mulVec_mulVec]
    _ = (d i : ℂ) • (Bᴴ *ᵥ Pi.single i 1) := by
        rw [Matrix.diagonal_mulVec_single]; ext x; simp [mul_comm]

/-- For a unitary matrix $B \in \mathrm{U}(V, \mathbb{C})$, the intrinsic Paley-Wiener space
$PW_\omega(B^* \mathrm{diag}(d_A) B)$ equals the span in $\ell^2(V)$ of the columns of $B^*$ with
eigenvalue $d_A(i) \le \omega$. -/
theorem paleyWienerCutoff_spectralMatrix {B : Matrix V V ℂ} (hB : B ∈ Matrix.unitaryGroup V ℂ)
    (dA : V → ℝ) (ω : ℝ) :
    paleyWienerCutoff (spectralMatrix B dA) ω =
      Submodule.span ℂ
        ((fun i : V ↦ WithLp.toLp 2 (fun x : V ↦ Bᴴ x i)) '' {i : V | dA i ≤ ω}) := by
  have hBB : B * Bᴴ = 1 := mul_conjTranspose_of_mem_unitaryGroup hB
  have hB'B : Bᴴ * B = 1 := conjTranspose_mul_of_mem_unitaryGroup hB
  apply le_antisymm
  · rw [paleyWienerCutoff_def, Submodule.span_le]
    rintro v ⟨μ, hμ, hv⟩
    let x : V → ℂ := B *ᵥ v.ofLp
    have hdiag : Matrix.diagonal (fun i ↦ (dA i : ℂ)) *ᵥ x = (μ : ℂ) • x := by
      have hv' : spectralMatrix B dA *ᵥ v.ofLp = (μ : ℂ) • v.ofLp := by
        simpa [Matrix.toLpLin_apply] using congr_arg WithLp.ofLp hv
      have hmul := congr_arg (B *ᵥ ·) hv'
      simpa only [spectralMatrix_def, mulVec_mulVec, ← Matrix.mul_assoc, hBB, Matrix.one_mul,
        mulVec_smul, x] using hmul
    have hexp : v = ∑ i ∈ Finset.univ.filter (fun i : V ↦ dA i ≤ ω),
        x i • WithLp.toLp 2 (fun y : V ↦ Bᴴ y i) := by
      have hv_eq : Bᴴ *ᵥ x = v.ofLp := by
        dsimp [x]; rw [mulVec_mulVec, hB'B, one_mulVec]
      ext y
      simp only [WithLp.ofLp_sum, WithLp.ofLp_smul, Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
      rw [← hv_eq, mulVec, dotProduct, ← Finset.sum_subset (Finset.subset_univ _)]
      · exact Finset.sum_congr rfl fun i _ ↦ mul_comm (Bᴴ y i) (x i)
      · intro i _ hi
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hi
        have hxi : x i = 0 := by
          by_contra hne
          have hdi := congr_fun hdiag i
          simp only [mulVec_diagonal, Pi.smul_apply, smul_eq_mul] at hdi
          have heq : (dA i : ℂ) = (μ : ℂ) := mul_right_cancel₀ hne hdi
          exact hi ((Complex.ofReal_inj.mp heq).le.trans hμ)
        rw [hxi, mul_zero]
    rw [hexp]
    refine Submodule.sum_mem _ fun i hi ↦ Submodule.smul_mem _ (x i) (Submodule.subset_span ?_)
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hi
    exact ⟨i, hi, rfl⟩
  · rw [Submodule.span_le]
    rintro _ ⟨i, hi, rfl⟩
    rw [Set.mem_ofPred_eq] at hi
    refine Submodule.subset_span ⟨dA i, hi, ?_⟩
    ext x
    simpa [Matrix.toLpLin_apply] using congr_fun (spectralMatrix_mulVec_col hBB dA i) x

/-- Indexed Paley-Wiener space $PW_k \subseteq \ell^2(V)$ defined as the range of the orthogonal
projection $\Pi_k$ on `EuclideanSpace ℂ V`. -/
noncomputable def paleyWienerSpace (B : Matrix V V ℂ) (block : V → Fin n) (k : ℕ) :
    Submodule ℂ (EuclideanSpace ℂ V) :=
  LinearMap.range (pwProj B block k).toEuclideanLin

theorem paleyWienerSpace_def (B : Matrix V V ℂ) (block : V → Fin n) (k : ℕ) :
    paleyWienerSpace B block k = LinearMap.range (pwProj B block k).toEuclideanLin := by
  rfl

/-- When $B$ is unitary, $f \in PW_k$ if and only if $\Pi_k f = f$. -/
theorem mem_paleyWienerSpace_iff_pwProj {B : Matrix V V ℂ} (hB : B ∈ Matrix.unitaryGroup V ℂ)
    (block : V → Fin n) (k : ℕ) (f : EuclideanSpace ℂ V) :
    f ∈ paleyWienerSpace B block k ↔ (pwProj B block k).toEuclideanLin f = f := by
  rw [paleyWienerSpace, LinearMap.mem_range]
  refine ⟨?_, fun hf ↦ ⟨f, hf⟩⟩
  rintro ⟨g, rfl⟩
  change ((pwProj B block k).toEuclideanLin ∘ₗ (pwProj B block k).toEuclideanLin) g = _
  rw [← Matrix.toLpLin_mul_same 2, pwProj_mul_self hB]

/-- When $B$ is unitary, $f \in PW_k$ if and only if $f = B^* x$ for some spectral coordinate
vector $x \in \ell^2(V)$ supported on the first $k$ blocks. -/
theorem mem_paleyWienerSpace_iff_exists_coordPWProj {B : Matrix V V ℂ}
    (hB : B ∈ Matrix.unitaryGroup V ℂ) (block : V → Fin n) (k : ℕ) (f : EuclideanSpace ℂ V) :
    f ∈ paleyWienerSpace B block k ↔
      ∃ x : EuclideanSpace ℂ V,
        (coordPWProj block k).toEuclideanLin x = x ∧ f = Bᴴ.toEuclideanLin x := by
  have hBB : B * Bᴴ = 1 := mul_conjTranspose_of_mem_unitaryGroup hB
  rw [mem_paleyWienerSpace_iff_pwProj hB]
  refine ⟨fun hf ↦ ?_, ?_⟩
  · refine ⟨(coordPWProj block k).toEuclideanLin (B.toEuclideanLin f), ?_, ?_⟩
    · change ((coordPWProj block k).toEuclideanLin ∘ₗ (coordPWProj block k).toEuclideanLin) _ = _
      rw [← Matrix.toLpLin_mul_same 2, coordPWProj_mul_self]
    · symm
      calc
        Bᴴ.toEuclideanLin ((coordPWProj block k).toEuclideanLin (B.toEuclideanLin f))
          = (Bᴴ * coordPWProj block k * B).toEuclideanLin f := by
            simp only [Matrix.toLpLin_mul_same 2, LinearMap.comp_apply]
        _ = f := by rw [← pwProj_def, hf]
  · rintro ⟨x, hx, rfl⟩
    calc
      (pwProj B block k).toEuclideanLin (Bᴴ.toEuclideanLin x)
        = (Bᴴ * coordPWProj block k * (B * Bᴴ)).toEuclideanLin x := by
          rw [pwProj_def, ← LinearMap.comp_apply, ← Matrix.toLpLin_mul_same 2]
          simp only [Matrix.mul_assoc]
      _ = Bᴴ.toEuclideanLin ((coordPWProj block k).toEuclideanLin x) := by
          rw [hBB, Matrix.mul_one, Matrix.toLpLin_mul_same 2, LinearMap.comp_apply]
      _ = Bᴴ.toEuclideanLin x := by rw [hx]

/-- When $B$ is unitary, $PW_k$ coincides with the span in $\ell^2(V)$ of the columns of $B^*$ in
the first $k$ spectral blocks. -/
theorem paleyWienerSpace_eq_span_cols {B : Matrix V V ℂ} (hB : B ∈ Matrix.unitaryGroup V ℂ)
    (block : V → Fin n) (k : ℕ) :
    paleyWienerSpace B block k =
      Submodule.span ℂ
        ((fun i : V ↦ WithLp.toLp 2 (fun x : V ↦ Bᴴ x i)) ''
          {i : V | (block i).val < k}) := by
  apply le_antisymm
  · intro f hf
    rcases (mem_paleyWienerSpace_iff_exists_coordPWProj hB block k f).mp hf with ⟨x, hx, rfl⟩
    have hexp : Bᴴ.toEuclideanLin x =
        ∑ i ∈ Finset.univ.filter (fun i : V ↦ (block i).val < k),
          x.ofLp i • WithLp.toLp 2 (fun y : V ↦ Bᴴ y i) := by
      ext y
      simp only [Matrix.toLpLin_apply, mulVec, dotProduct, WithLp.ofLp_sum, WithLp.ofLp_smul,
        Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
      rw [← Finset.sum_subset (Finset.subset_univ _)]
      · exact Finset.sum_congr rfl fun i _ ↦ mul_comm (Bᴴ y i) (x.ofLp i)
      · intro i _ hi
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hi
        have hxi : (coordPWProj block k *ᵥ x.ofLp) i = x.ofLp i := by
          simpa [Matrix.toLpLin_apply] using congr_fun (congr_arg WithLp.ofLp hx) i
        simp only [coordPWProj_mulVec, hi, ↓reduceIte] at hxi
        rw [← hxi, mul_zero]
    rw [hexp]
    refine Submodule.sum_mem _ fun i hi ↦
      Submodule.smul_mem _ (x.ofLp i) (Submodule.subset_span ?_)
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hi
    exact ⟨i, hi, rfl⟩
  · rw [Submodule.span_le]
    rintro f ⟨i, hi, rfl⟩
    rw [Set.mem_ofPred_eq] at hi
    rw [SetLike.mem_coe, mem_paleyWienerSpace_iff_exists_coordPWProj hB]
    refine ⟨EuclideanSpace.single i 1, ?_, ?_⟩
    · ext y
      by_cases hy : y = i
      · subst hy; simp [Matrix.toLpLin_apply, hi]
      · simp [Matrix.toLpLin_apply, hy]
    · ext y; simp [Matrix.toLpLin_apply]

/-- When the block eigenvalues $\lambda_1 < \dots < \lambda_n$ are strictly increasing and $B$ is
unitary, $PW_{\lambda_j}(A)$ equals the indexed Paley-Wiener space $PW_{j+1}$. -/
theorem paleyWienerCutoff_eq_paleyWienerSpace {B : Matrix V V ℂ}
    (hB : B ∈ Matrix.unitaryGroup V ℂ) {eig : Fin n → ℝ} (heig : StrictMono eig)
    (block : V → Fin n) (j : Fin n) :
    paleyWienerCutoff (spectralMatrix B (fun i ↦ eig (block i))) (eig j) =
      paleyWienerSpace B block (j.val + 1) := by
  rw [paleyWienerCutoff_spectralMatrix hB, paleyWienerSpace_eq_span_cols hB]
  congr 2; ext i
  simp only [Set.mem_ofPred_eq, heig.le_iff_le, Fin.le_def, Nat.lt_succ_iff]

/-!
## Section 3: Continuous and Discrete Dynamical Evolution on Graphs
-/

/-- Continuous-time trajectory $u(t) = e^{tA} u_0 \in \ell^2(V)$ solving the initial value problem
$\dot{u}(t) = A u(t)$, $u(0) = u_0$. -/
noncomputable def ivpTrajectory (A : Matrix V V ℂ) (u₀ : EuclideanSpace ℂ V) (t : ℝ) :
    EuclideanSpace ℂ V :=
  (NormedSpace.exp (t • A)).toEuclideanLin u₀

theorem ivpTrajectory_def (A : Matrix V V ℂ) (u₀ : EuclideanSpace ℂ V) (t : ℝ) :
    ivpTrajectory A u₀ t = (NormedSpace.exp (t • A)).toEuclideanLin u₀ := by
  rfl

/-- Discrete-time trajectory $u_m = A^m u_0 \in \ell^2(V)$. -/
noncomputable def discreteTrajectory (A : Matrix V V ℂ) (u₀ : EuclideanSpace ℂ V) (m : ℕ) :
    EuclideanSpace ℂ V :=
  (A ^ m).toEuclideanLin u₀

theorem discreteTrajectory_def (A : Matrix V V ℂ) (u₀ : EuclideanSpace ℂ V) (m : ℕ) :
    discreteTrajectory A u₀ m = (A ^ m).toEuclideanLin u₀ := by
  rfl

/-- At $t = 0$, the continuous-time IVP trajectory satisfies $u(0) = u_0$. -/
@[simp, grind =]
theorem ivpTrajectory_zero (A : Matrix V V ℂ) (u₀ : EuclideanSpace ℂ V) :
    ivpTrajectory A u₀ 0 = u₀ := by
  simp [ivpTrajectory, NormedSpace.exp_zero]

/-- Semigroup property of the continuous-time IVP trajectory:
$u(t_1 + t_2) = e^{t_1 A} u(t_2)$. -/
theorem ivpTrajectory_add (A : Matrix V V ℂ) (u₀ : EuclideanSpace ℂ V) (t₁ t₂ : ℝ) :
    ivpTrajectory A u₀ (t₁ + t₂) = ivpTrajectory A (ivpTrajectory A u₀ t₂) t₁ := by
  have hcomm : Commute (t₁ • A) (t₂ • A) := ((Commute.refl A).smul_left t₁).smul_right t₂
  rw [ivpTrajectory, add_smul, Matrix.exp_add_of_commute (t₁ • A) (t₂ • A) hcomm,
    Matrix.toLpLin_mul_same 2, LinearMap.comp_apply, ← ivpTrajectory, ← ivpTrajectory]

/-- Additivity of `ivpTrajectory` in the initial signal $u_0$. -/
theorem ivpTrajectory_add_init (A : Matrix V V ℂ) (u₀ v₀ : EuclideanSpace ℂ V) (t : ℝ) :
    ivpTrajectory A (u₀ + v₀) t = ivpTrajectory A u₀ t + ivpTrajectory A v₀ t :=
  map_add _ u₀ v₀

/-- Scalar $\mathbb{C}$-homogeneity of `ivpTrajectory` in the initial signal $u_0$. -/
theorem ivpTrajectory_smul_init (A : Matrix V V ℂ) (c : ℂ) (u₀ : EuclideanSpace ℂ V) (t : ℝ) :
    ivpTrajectory A (c • u₀) t = c • ivpTrajectory A u₀ t :=
  map_smul _ c u₀

/-- At step $m = 0$, the discrete-time trajectory satisfies $u_0 = u_0$. -/
@[simp, grind =]
theorem discreteTrajectory_zero (A : Matrix V V ℂ) (u₀ : EuclideanSpace ℂ V) :
    discreteTrajectory A u₀ 0 = u₀ := by
  simp [discreteTrajectory]

/-- Single-step recursion for the discrete-time trajectory: $u_{m+1} = A u_m$. -/
theorem discreteTrajectory_succ (A : Matrix V V ℂ) (u₀ : EuclideanSpace ℂ V) (m : ℕ) :
    discreteTrajectory A u₀ (m + 1) = A.toEuclideanLin (discreteTrajectory A u₀ m) := by
  rw [discreteTrajectory, pow_succ', Matrix.toLpLin_mul_same 2, LinearMap.comp_apply,
    discreteTrajectory]

/-- Coordinatewise time derivative of `ivpTrajectory`: for every vertex $v \in V$,
$\frac{d}{dt} u_v(t) = (A u(t))_v$. -/
theorem hasDerivAt_ivpTrajectory_apply (A : Matrix V V ℂ) (u₀ : EuclideanSpace ℂ V)
    (t : ℝ) (v : V) :
    HasDerivAt (fun s : ℝ ↦ (ivpTrajectory A u₀ s).ofLp v)
      ((A.toEuclideanLin (ivpTrajectory A u₀ t)).ofLp v) t := by
  open scoped Matrix.Norms.Operator in
  have hmat : HasDerivAt (fun s : ℝ ↦ NormedSpace.exp (s • A))
      (A * NormedSpace.exp (t • A)) t :=
    hasDerivAt_exp_smul_const' A t
  have hentry : ∀ w : V,
      HasDerivAt (fun s : ℝ ↦ NormedSpace.exp (s • A) v w)
        ((A * NormedSpace.exp (t • A)) v w) t := fun w ↦ by
    open scoped Matrix.Norms.Operator in
    let proj : Matrix V V ℂ →L[ℝ] ℂ :=
      { toFun := fun M ↦ M v w
        map_add' := fun _ _ ↦ rfl
        map_smul' := fun _ _ ↦ rfl
        cont := (continuous_apply w).comp (continuous_apply v) }
    exact proj.hasFDerivAt.comp_hasDerivAt t hmat
  have hsum : HasDerivAt
      (fun s : ℝ ↦ ∑ w : V, NormedSpace.exp (s • A) v w * u₀.ofLp w)
      (∑ w : V, (A * NormedSpace.exp (t • A)) v w * u₀.ofLp w) t :=
    HasDerivAt.fun_sum fun w _ ↦ (hentry w).mul_const (u₀.ofLp w)
  have hlhs : (fun s : ℝ ↦ (ivpTrajectory A u₀ s).ofLp v) =
      fun s : ℝ ↦ ∑ w : V, NormedSpace.exp (s • A) v w * u₀.ofLp w := by
    ext s; simp [ivpTrajectory, Matrix.toLpLin_apply, mulVec, dotProduct]
  have hrhs : (A.toEuclideanLin (ivpTrajectory A u₀ t)).ofLp v =
      ∑ w : V, (A * NormedSpace.exp (t • A)) v w * u₀.ofLp w := by
    change ((A.toEuclideanLin ∘ₗ (NormedSpace.exp (t • A)).toEuclideanLin) u₀).ofLp v = _
    rw [← Matrix.toLpLin_mul_same 2]
    simp [Matrix.toLpLin_apply, mulVec, dotProduct]
  rwa [hlhs, hrhs]

/-- The continuous-time trajectory $u(t) = e^{tA} u_0$ solves the differential equation
$\dot{u}(t) = A u(t)$ in $\ell^2(V)$ for all $t \in \mathbb{R}$. -/
theorem hasDerivAt_ivpTrajectory (A : Matrix V V ℂ) (u₀ : EuclideanSpace ℂ V) (t : ℝ) :
    HasDerivAt (ivpTrajectory A u₀) (A.toEuclideanLin (ivpTrajectory A u₀ t)) t := by
  have hsum : HasDerivAt
      (fun s : ℝ ↦ ∑ v : V, (ivpTrajectory A u₀ s).ofLp v • EuclideanSpace.single v (1 : ℂ))
      (∑ v : V, (A.toEuclideanLin (ivpTrajectory A u₀ t)).ofLp v •
        EuclideanSpace.single v (1 : ℂ)) t :=
    HasDerivAt.fun_sum fun v _ ↦
      (hasDerivAt_ivpTrajectory_apply A u₀ t v).smul_const (EuclideanSpace.single v (1 : ℂ))
  have hexp : ∀ x : EuclideanSpace ℂ V,
      (∑ v : V, x.ofLp v • EuclideanSpace.single v (1 : ℂ)) = x := fun x ↦ by
    ext v
    simp [WithLp.ofLp_sum, WithLp.ofLp_smul, EuclideanSpace.single, Pi.single_apply]
  rwa [funext fun s ↦ hexp (ivpTrajectory A u₀ s),
    hexp (A.toEuclideanLin (ivpTrajectory A u₀ t))] at hsum

/-- Action of `ivpTrajectory` on an eigenvector $A v = \mu v$: $e^{tA} v = e^{t\mu} v$. -/
theorem ivpTrajectory_of_eigenvector (A : Matrix V V ℂ) {v : EuclideanSpace ℂ V} {μ : ℝ}
    (hv : A.toEuclideanLin v = (μ : ℂ) • v) (t : ℝ) :
    ivpTrajectory A v t = (Real.exp (t * μ) : ℂ) • v := by
  ext w
  let g : ℝ → ℂ := fun s ↦ (Real.exp (-s * μ) : ℂ) * (ivpTrajectory A v s).ofLp w
  have hg_deriv : ∀ s : ℝ, HasDerivAt g 0 s := fun s ↦ by
    have hexp : HasDerivAt (fun r : ℝ ↦ (Real.exp (-r * μ) : ℂ))
        (((-μ * Real.exp (-s * μ) : ℝ) : ℂ)) s := by
      have h1 : HasDerivAt (fun r : ℝ ↦ -r * μ) (-μ) s := by
        simpa using ((hasDerivAt_id' s).neg).mul_const μ
      simpa [mul_comm] using h1.exp.ofReal_comp
    have hivp := hasDerivAt_ivpTrajectory_apply A v s w
    have hcomm : A * NormedSpace.exp (s • A) = NormedSpace.exp (s • A) * A := by
      open scoped Matrix.Norms.Operator in
      exact ((Commute.refl A).smul_left s).exp_left.symm
    have hlin : (A.toEuclideanLin (ivpTrajectory A v s)).ofLp w =
        (μ : ℂ) * (ivpTrajectory A v s).ofLp w := by
      change ((A.toEuclideanLin ∘ₗ (NormedSpace.exp (s • A)).toEuclideanLin) v).ofLp w = _
      rw [← Matrix.toLpLin_mul_same 2, hcomm, Matrix.toLpLin_mul_same 2, LinearMap.comp_apply,
        hv, map_smul, ← ivpTrajectory_def, WithLp.ofLp_smul, Pi.smul_apply, smul_eq_mul]
    have hprod := hexp.mul hivp
    rw [hlin] at hprod
    convert hprod using 1
    push_cast; ring
  have hg_eq : g t = g 0 :=
    is_const_of_deriv_eq_zero (fun s ↦ (hg_deriv s).differentiableAt)
      (fun s ↦ (hg_deriv s).deriv) t 0
  have hg0 : g 0 = v.ofLp w := by simp [g]
  rw [hg0] at hg_eq
  simp only [WithLp.ofLp_smul, Pi.smul_apply, smul_eq_mul]
  calc
    (ivpTrajectory A v t).ofLp w
      = (Real.exp (t * μ) : ℂ) * g t := by
        dsimp [g]
        rw [← mul_assoc, ← Complex.ofReal_mul, ← Real.exp_add]
        simp
    _ = (Real.exp (t * μ) : ℂ) * v.ofLp w := by rw [hg_eq]

/-- Invariance of the frequency-cutoff Paley-Wiener space $PW_\omega(A)$ under continuous-time
evolution $u(t) = e^{tA} u_0$. -/
theorem ivpTrajectory_mem_paleyWienerCutoff (A : Matrix V V ℂ) (ω : ℝ)
    {u₀ : EuclideanSpace ℂ V} (hu₀ : u₀ ∈ paleyWienerCutoff A ω) (t : ℝ) :
    ivpTrajectory A u₀ t ∈ paleyWienerCutoff A ω := by
  rw [paleyWienerCutoff_def] at hu₀
  refine Submodule.span_induction ?_ ?_ ?_ ?_ hu₀
  · rintro v ⟨μ, hμ, hv⟩
    rw [ivpTrajectory_of_eigenvector A hv t]
    exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨μ, hμ, hv⟩)
  · simp [ivpTrajectory]
  · intro x y _ _ hx hy
    rw [ivpTrajectory_add_init]
    exact Submodule.add_mem _ hx hy
  · intro c x _ hx
    rw [ivpTrajectory_smul_init]
    exact Submodule.smul_mem _ c hx

/-- Uniqueness for the continuous-time IVP (Eq. (1)): any differentiable trajectory
$u : \mathbb{R} \to \ell^2(V)$ solving $\dot{u}(t) = A u(t)$ with $u(0) = u_0$ equals
$e^{tA} u_0$. -/
theorem eq_ivpTrajectory_of_hasDerivAt (A : Matrix V V ℂ) {u : ℝ → EuclideanSpace ℂ V}
    {u₀ : EuclideanSpace ℂ V} (h₀ : u 0 = u₀)
    (hderiv : ∀ t : ℝ, HasDerivAt u (A.toEuclideanLin (u t)) t) (t : ℝ) :
    u t = ivpTrajectory A u₀ t := by
  let g : ℝ → EuclideanSpace ℂ V := fun s ↦ (NormedSpace.exp ((-s) • A)).toEuclideanLin (u s)
  have hg_coord : ∀ (v : V) (s : ℝ), HasDerivAt (fun r : ℝ ↦ (g r).ofLp v) 0 s := fun v s ↦ by
    open scoped Matrix.Norms.Operator in
    have hmat : HasDerivAt (fun r : ℝ ↦ NormedSpace.exp ((-r) • A))
        (-(NormedSpace.exp ((-s) • A) * A)) s := by
      have h1 : HasDerivAt (fun r : ℝ ↦ NormedSpace.exp (r • (-A)))
          (NormedSpace.exp (s • (-A)) * (-A)) s := hasDerivAt_exp_smul_const (-A) s
      have hfun : (fun r : ℝ ↦ NormedSpace.exp (r • (-A))) =
          fun r : ℝ ↦ NormedSpace.exp ((-r) • A) := funext fun r ↦ by rw [smul_neg, neg_smul]
      rw [hfun, smul_neg, ← neg_smul, mul_neg] at h1
      exact h1
    have hentry : ∀ w : V,
        HasDerivAt (fun r : ℝ ↦ NormedSpace.exp ((-r) • A) v w)
          ((-(NormedSpace.exp ((-s) • A) * A)) v w) s := fun w ↦ by
      open scoped Matrix.Norms.Operator in
      let proj : Matrix V V ℂ →L[ℝ] ℂ :=
        { toFun := fun M ↦ M v w
          map_add' := fun _ _ ↦ rfl
          map_smul' := fun _ _ ↦ rfl
          cont := (continuous_apply w).comp (continuous_apply v) }
      exact proj.hasFDerivAt.comp_hasDerivAt s hmat
    have hu : ∀ w : V,
        HasDerivAt (fun r : ℝ ↦ (u r).ofLp w) ((A.toEuclideanLin (u s)).ofLp w) s := fun w ↦ by
      let ev : EuclideanSpace ℂ V →L[ℝ] ℂ :=
        { toFun := fun x ↦ x.ofLp w
          map_add' := fun _ _ ↦ rfl
          map_smul' := fun _ _ ↦ rfl
          cont := PiLp.continuous_apply 2 _ w }
      exact ev.hasFDerivAt.comp_hasDerivAt s (hderiv s)
    have hsum : HasDerivAt
        (fun r : ℝ ↦ ∑ w : V, NormedSpace.exp ((-r) • A) v w * (u r).ofLp w)
        (∑ w : V, ((-(NormedSpace.exp ((-s) • A) * A)) v w * (u s).ofLp w +
          NormedSpace.exp ((-s) • A) v w * (A.toEuclideanLin (u s)).ofLp w)) s :=
      HasDerivAt.fun_sum fun w _ ↦ (hentry w).mul (hu w)
    have hlhs : (fun r : ℝ ↦ (g r).ofLp v) =
        fun r : ℝ ↦ ∑ w : V, NormedSpace.exp ((-r) • A) v w * (u r).ofLp w := by
      ext r; simp [g, Matrix.toLpLin_apply, mulVec, dotProduct]
    have hzero : (∑ w : V, ((-(NormedSpace.exp ((-s) • A) * A)) v w * (u s).ofLp w +
        NormedSpace.exp ((-s) • A) v w * (A.toEuclideanLin (u s)).ofLp w)) = 0 := by
      rw [Finset.sum_add_distrib]
      have hterm1 : ∑ w : V, (-(NormedSpace.exp ((-s) • A) * A)) v w * (u s).ofLp w =
          -((NormedSpace.exp ((-s) • A) * A).toEuclideanLin (u s)).ofLp v := by
        simp [Matrix.toLpLin_apply, mulVec, dotProduct, Finset.sum_neg_distrib]
      have hterm2 : ∑ w : V, NormedSpace.exp ((-s) • A) v w * (A.toEuclideanLin (u s)).ofLp w =
          ((NormedSpace.exp ((-s) • A) * A).toEuclideanLin (u s)).ofLp v := by
        change ((NormedSpace.exp ((-s) • A)).toEuclideanLin (A.toEuclideanLin (u s))).ofLp v = _
        rw [← LinearMap.comp_apply, ← Matrix.toLpLin_mul_same 2]
      rw [hterm1, hterm2, neg_add_cancel]
    rw [hlhs, ← hzero]
    exact hsum
  have hg_const : g t = g 0 := by
    ext v
    exact is_const_of_deriv_eq_zero (fun s ↦ (hg_coord v s).differentiableAt)
      (fun s ↦ (hg_coord v s).deriv) t 0
  have hg0 : g 0 = u₀ := by simp [g, NormedSpace.exp_zero, h₀]
  rw [hg0] at hg_const
  calc u t = ((NormedSpace.exp (t • A) * NormedSpace.exp ((-t) • A)).toEuclideanLin) (u t) := by
        have hcomm : Commute (t • A) ((-t) • A) :=
          ((Commute.refl A).smul_left t).smul_right (-t)
        rw [← Matrix.exp_add_of_commute _ _ hcomm, ← add_smul, add_neg_cancel, zero_smul,
          NormedSpace.exp_zero, Matrix.toLpLin_one, LinearMap.id_apply]
    _ = (NormedSpace.exp (t • A)).toEuclideanLin (g t) := by
        rw [Matrix.toLpLin_mul_same 2, LinearMap.comp_apply]
    _ = ivpTrajectory A u₀ t := by rw [hg_const, ivpTrajectory_def]

/-- Any differentiable solution $u : \mathbb{R} \to \ell^2(V)$ of the IVP $\dot{u}(t) = A u(t)$,
$u(0) = u_0 \in PW_\omega(A)$ remains in $PW_\omega(A)$ for all $t \in \mathbb{R}$. -/
theorem mem_paleyWienerCutoff_of_ivp (A : Matrix V V ℂ) (ω : ℝ) {u : ℝ → EuclideanSpace ℂ V}
    {u₀ : EuclideanSpace ℂ V} (h₀ : u 0 = u₀) (hu₀ : u₀ ∈ paleyWienerCutoff A ω)
    (hderiv : ∀ t : ℝ, HasDerivAt u (A.toEuclideanLin (u t)) t) (t : ℝ) :
    u t ∈ paleyWienerCutoff A ω := by
  rw [eq_ivpTrajectory_of_hasDerivAt A h₀ hderiv t]
  exact ivpTrajectory_mem_paleyWienerCutoff A ω hu₀ t

/-- Invariance of the frequency-cutoff Paley-Wiener space $PW_\omega(A)$ under discrete-time
evolution $u_m = A^m u_0$. -/
theorem discreteTrajectory_mem_paleyWienerCutoff (A : Matrix V V ℂ) (ω : ℝ)
    {u₀ : EuclideanSpace ℂ V} (hu₀ : u₀ ∈ paleyWienerCutoff A ω) (m : ℕ) :
    discreteTrajectory A u₀ m ∈ paleyWienerCutoff A ω := by
  induction m with
  | zero => simpa using hu₀
  | succ m ih =>
    rw [discreteTrajectory_succ]
    refine Submodule.span_induction ?_ ?_ ?_ ?_ ih
    · rintro v ⟨μ, hμ, hv⟩
      rw [hv]
      exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨μ, hμ, hv⟩)
    · simp
    · intro x y _ _ hx hy; rw [map_add]; exact Submodule.add_mem _ hx hy
    · intro c x _ hx; rw [map_smul]; exact Submodule.smul_mem _ c hx

/-- Any spectral matrix $B^* \mathrm{diag}(d) B$ maps $PW_k$ into itself when $B$ is unitary. -/
theorem spectralMatrix_mem_paleyWienerSpace {B : Matrix V V ℂ}
    (hB : B ∈ Matrix.unitaryGroup V ℂ) (d : V → ℝ) (block : V → Fin n) (k : ℕ)
    {u : EuclideanSpace ℂ V} (hu : u ∈ paleyWienerSpace B block k) :
    (spectralMatrix B d).toEuclideanLin u ∈ paleyWienerSpace B block k := by
  rw [mem_paleyWienerSpace_iff_pwProj hB] at hu ⊢
  change ((pwProj B block k).toEuclideanLin ∘ₗ (spectralMatrix B d).toEuclideanLin) u = _
  rw [← Matrix.toLpLin_mul_same 2, ← (commute_spectralMatrix_pwProj hB d block k).eq,
    Matrix.toLpLin_mul_same 2, LinearMap.comp_apply, hu]

/-- Explicit spectral synthesis formula for `ivpTrajectory (spectralMatrix B dA) u₀ t`. -/
theorem ivpTrajectory_spectralMatrix_eq {B : Matrix V V ℂ} (hB : B ∈ Matrix.unitaryGroup V ℂ)
    (dA : V → ℝ) (u₀ : EuclideanSpace ℂ V) (t : ℝ) :
    ivpTrajectory (spectralMatrix B dA) u₀ t =
      (spectralMatrix B (fun i ↦ Real.exp (t * dA i))).toEuclideanLin u₀ := by
  have hBB : B * Bᴴ = 1 := mul_conjTranspose_of_mem_unitaryGroup hB
  have hB'B : Bᴴ * B = 1 := conjTranspose_mul_of_mem_unitaryGroup hB
  let x : V → ℂ := B *ᵥ u₀.ofLp
  let col : V → EuclideanSpace ℂ V := fun i ↦ WithLp.toLp 2 (fun y : V ↦ Bᴴ y i)
  have hu₀_sum : u₀ = ∑ i : V, x i • col i := by
    have hx : Bᴴ *ᵥ x = u₀.ofLp := by dsimp [x]; rw [mulVec_mulVec, hB'B, one_mulVec]
    ext y
    simp only [WithLp.ofLp_sum, WithLp.ofLp_smul, Finset.sum_apply, Pi.smul_apply, smul_eq_mul,
      col]
    rw [← hx, mulVec, dotProduct]
    exact Finset.sum_congr rfl fun i _ ↦ mul_comm (Bᴴ y i) (x i)
  rw [ivpTrajectory_def, hu₀_sum, map_sum, map_sum]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [map_smul, map_smul, ← ivpTrajectory_def]
  refine congr_arg (x i • ·) ?_
  have heig : (spectralMatrix B dA).toEuclideanLin (col i) = (dA i : ℂ) • col i := by
    ext y; simpa [Matrix.toLpLin_apply, col] using congr_fun (spectralMatrix_mulVec_col hBB dA i) y
  have hrhs : (spectralMatrix B (fun j ↦ Real.exp (t * dA j))).toEuclideanLin (col i) =
      (Real.exp (t * dA i) : ℂ) • col i := by
    ext y
    simpa [Matrix.toLpLin_apply, col] using
      congr_fun (spectralMatrix_mulVec_col hBB (fun j ↦ Real.exp (t * dA j)) i) y
  rw [ivpTrajectory_of_eigenvector _ heig t, hrhs]

/-- Invariance of $PW_k$ under continuous-time evolution $u(t) = e^{tA} u_0$. -/
theorem ivpTrajectory_mem_paleyWienerSpace {B : Matrix V V ℂ}
    (hB : B ∈ Matrix.unitaryGroup V ℂ) (dA : V → ℝ) (block : V → Fin n) (k : ℕ)
    {u₀ : EuclideanSpace ℂ V} (hu₀ : u₀ ∈ paleyWienerSpace B block k) (t : ℝ) :
    ivpTrajectory (spectralMatrix B dA) u₀ t ∈ paleyWienerSpace B block k := by
  rw [ivpTrajectory_spectralMatrix_eq hB]
  exact spectralMatrix_mem_paleyWienerSpace hB _ block k hu₀

/-- Invariance of $PW_k$ under discrete-time evolution $u_m = A^m u_0$. -/
theorem discreteTrajectory_mem_paleyWienerSpace {B : Matrix V V ℂ}
    (hB : B ∈ Matrix.unitaryGroup V ℂ) (dA : V → ℝ) (block : V → Fin n) (k : ℕ)
    {u₀ : EuclideanSpace ℂ V} (hu₀ : u₀ ∈ paleyWienerSpace B block k) (m : ℕ) :
    discreteTrajectory (spectralMatrix B dA) u₀ m ∈ paleyWienerSpace B block k := by
  rw [discreteTrajectory_def, spectralMatrix_pow hB]
  exact spectralMatrix_mem_paleyWienerSpace hB (dA ^ m) block k hu₀

/-!
## Section 4: Sub-Sampling Matrix $S_\Omega$ and Dynamical Sampling Operators
-/

/-- The diagonal vertex sub-sampling matrix $S_\Omega \in \mathbb{C}^{V \times V}$ associated with
$\Omega \subseteq V$, defined by $(S_\Omega)_{j,j} = 1$ if $j \in \Omega$ and $0$ otherwise. -/
def subSamplingMatrix (Ω : Finset V) : Matrix V V ℂ :=
  Matrix.diagonal (fun j ↦ if j ∈ Ω then (1 : ℂ) else 0)

omit [Fintype V] in
theorem subSamplingMatrix_def (Ω : Finset V) :
    subSamplingMatrix Ω = Matrix.diagonal (fun j ↦ if j ∈ Ω then (1 : ℂ) else 0) := by
  rfl

omit [Fintype V] in
@[simp, grind =]
theorem subSamplingMatrix_apply (Ω : Finset V) (i j : V) :
    subSamplingMatrix Ω i j = if i = j then (if i ∈ Ω then (1 : ℂ) else 0) else 0 := by
  simp [subSamplingMatrix, Matrix.diagonal]

@[simp, grind =]
theorem subSamplingMatrix_mulVec (Ω : Finset V) (f : V → ℂ) (j : V) :
    (subSamplingMatrix Ω *ᵥ f) j = if j ∈ Ω then f j else 0 := by
  simp [subSamplingMatrix, mulVec_diagonal]

omit [Fintype V] in
/-- The vertex sub-sampling matrix $S_\Omega$ is Hermitian. -/
theorem isHermitian_subSamplingMatrix (Ω : Finset V) :
    (subSamplingMatrix Ω).IsHermitian := by
  rw [subSamplingMatrix, isHermitian_diagonal_iff]
  intro j; split_ifs <;> simp

/-- The vertex sub-sampling matrix $S_\Omega$ is idempotent: $S_\Omega^2 = S_\Omega$. -/
@[simp, grind =]
theorem subSamplingMatrix_mul_self (Ω : Finset V) :
    subSamplingMatrix Ω * subSamplingMatrix Ω = subSamplingMatrix Ω := by
  rw [subSamplingMatrix, Matrix.diagonal_mul_diagonal]
  congr 1; ext j; split_ifs <;> simp

omit [Fintype V] in
/-- The vertex sub-sampling matrix $S_\Omega$ is positive semidefinite. -/
theorem posSemidef_subSamplingMatrix (Ω : Finset V) :
    (subSamplingMatrix Ω).PosSemidef := by
  rw [subSamplingMatrix, posSemidef_diagonal_iff]
  intro j; split_ifs <;> simp

omit [Fintype V] in
@[simp, grind =]
theorem subSamplingMatrix_empty :
    subSamplingMatrix (∅ : Finset V) = 0 := by
  ext i j; simp

@[simp, grind =]
theorem subSamplingMatrix_univ :
    subSamplingMatrix (Finset.univ : Finset V) = 1 := by
  ext i j
  by_cases h : i = j
  · subst h; simp
  · simp [h]

omit [Fintype V] in
/-- Decomposition of $S_\Omega$ into rank-one single-vertex sub-sampling matrices:
$S_\Omega = \sum_{v \in \Omega} S_{\{v\}}$. -/
theorem subSamplingMatrix_eq_sum_singleton (Ω : Finset V) :
    subSamplingMatrix Ω = ∑ v ∈ Ω, subSamplingMatrix ({v} : Finset V) := by
  ext i j
  rw [Matrix.sum_apply]
  by_cases h : i = j
  · subst h; simp [subSamplingMatrix_apply]
  · simp [subSamplingMatrix_apply, h]

/-- Full space-time dynamical sampling matrix
$\mathcal{A}_\Omega = [S_\Omega, A S_\Omega, \dots, A^{L-1} S_\Omega]^* \in
\mathbb{C}^{(L \times V) \times V}$. -/
def dynamicalSamplingMatrix (A : Matrix V V ℂ) (Ω : Finset V) (L : ℕ) :
    Matrix (Fin L × V) V ℂ :=
  Matrix.of (fun (p : Fin L × V) j ↦ (subSamplingMatrix Ω * (A ^ p.1.val)) p.2 j)

theorem dynamicalSamplingMatrix_def (A : Matrix V V ℂ) (Ω : Finset V) (L : ℕ) :
    dynamicalSamplingMatrix A Ω L =
      Matrix.of (fun (p : Fin L × V) j ↦ (subSamplingMatrix Ω * (A ^ p.1.val)) p.2 j) := by
  rfl

@[simp, grind =]
theorem dynamicalSamplingMatrix_apply (A : Matrix V V ℂ) (Ω : Finset V) (L : ℕ)
    (p : Fin L × V) (j : V) :
    dynamicalSamplingMatrix A Ω L p j = (subSamplingMatrix Ω * (A ^ p.1.val)) p.2 j := by
  rfl

/-- Applying $\mathcal{A}_\Omega$ to $f \in \mathbb{C}^V$ evaluates $S_\Omega A^t f$ at $(t, v)$. -/
@[simp, grind =]
theorem dynamicalSamplingMatrix_mulVec (A : Matrix V V ℂ) (Ω : Finset V) (L : ℕ)
    (f : V → ℂ) (p : Fin L × V) :
    (dynamicalSamplingMatrix A Ω L *ᵥ f) p =
      (subSamplingMatrix Ω *ᵥ ((A ^ p.1.val) *ᵥ f)) p.2 := by
  rw [dynamicalSamplingMatrix_def, mulVec_mulVec]; rfl

/-- Subspace-restricted dynamical sampling matrix
$\mathcal{A}_{(W, \Omega)} = \mathcal{A}_\Omega \iota_W \in \mathbb{C}^{(L \times V) \times m}$. -/
def subspaceDynamicalSamplingMatrix {m : Type*}
    (A : Matrix V V ℂ) (ιW : Matrix V m ℂ) (Ω : Finset V) (L : ℕ) :
    Matrix (Fin L × V) m ℂ :=
  dynamicalSamplingMatrix A Ω L * ιW

theorem subspaceDynamicalSamplingMatrix_def {m : Type*}
    (A : Matrix V V ℂ) (ιW : Matrix V m ℂ) (Ω : Finset V) (L : ℕ) :
    subspaceDynamicalSamplingMatrix A ιW Ω L = dynamicalSamplingMatrix A Ω L * ιW := by
  rfl

@[simp, grind =]
theorem subspaceDynamicalSamplingMatrix_mulVec {m : Type*} [Fintype m]
    (A : Matrix V V ℂ) (ιW : Matrix V m ℂ) (Ω : Finset V) (L : ℕ) (x : m → ℂ) :
    subspaceDynamicalSamplingMatrix A ιW Ω L *ᵥ x =
      dynamicalSamplingMatrix A Ω L *ᵥ (ιW *ᵥ x) := by
  rw [subspaceDynamicalSamplingMatrix, mulVec_mulVec]

/-- When $A$ is Hermitian, each time-block $t$ of $\mathcal{A}_{(W, \Omega)}$ equals
$(I_W^* A^t S_\Omega)^*$. -/
theorem subspaceDynamicalSamplingMatrix_eq_conjTranspose_block {m : Type*}
    {A : Matrix V V ℂ} (hA : A.IsHermitian) (ιW : Matrix V m ℂ) (Ω : Finset V) (L : ℕ)
    (p : Fin L × V) (j : m) :
    subspaceDynamicalSamplingMatrix A ιW Ω L p j =
      (ιWᴴ * (A ^ p.1.val) * subSamplingMatrix Ω)ᴴ p.2 j := by
  have hS : (subSamplingMatrix Ω)ᴴ = subSamplingMatrix Ω := isHermitian_subSamplingMatrix Ω
  have hAp : (A ^ p.1.val)ᴴ = A ^ p.1.val := hA.pow p.1.val
  rw [subspaceDynamicalSamplingMatrix_def, conjTranspose_mul, conjTranspose_mul,
    conjTranspose_conjTranspose, hS, hAp, ← Matrix.mul_assoc]
  rfl

/-- Dynamical sampling linear map restricted to a Hilbert subspace
$W \subseteq \ell^2(V)$ (`Submodule ℂ (EuclideanSpace ℂ V)`). -/
noncomputable def submoduleDynamicalSamplingMap (A : Matrix V V ℂ)
    (W : Submodule ℂ (EuclideanSpace ℂ V)) (Ω : Finset V) (L : ℕ) :
    W →ₗ[ℂ] EuclideanSpace ℂ (Fin L × V) :=
  (dynamicalSamplingMatrix A Ω L).toEuclideanLin.comp W.subtype

/-- For every $w \in W$, $\mathcal{A}_{(W, \Omega)} w = \mathcal{A}_\Omega w$ in
$\ell^2(\mathrm{Fin}\,L \times V)$. -/
@[simp, grind =]
theorem submoduleDynamicalSamplingMap_apply (A : Matrix V V ℂ)
    (W : Submodule ℂ (EuclideanSpace ℂ V)) (Ω : Finset V) (L : ℕ) (w : W) :
    submoduleDynamicalSamplingMap A W Ω L w =
      (dynamicalSamplingMatrix A Ω L).toEuclideanLin (w : EuclideanSpace ℂ V) := by
  rfl

end Papers.arxiv_2411_12670
