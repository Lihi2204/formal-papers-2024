module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Zaid Ahsan, Harry Dankowicz, Christian Kuehn, "Adjoint-Based Projections for Uncertainty
Quantification near Stochastically Perturbed Limit Cycles and Tori", arXiv:2404.13429 (v1),
https://arxiv.org/abs/2404.13429. Original paper copyright (c) 2024 the author(s), licensed under
CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements and
proofs translated and formalized in Lean 4; no endorsement by the original authors is implied. See
Papers/arxiv-2404.13429/README.md. -/

public import Papers.arxiv_2404_13429.VariationalAdjoint

import Mathlib.Analysis.Calculus.Deriv.Pi
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.MeasureTheory.Integral.Prod

/-!
# Discretized Fourier-Collocation Operators and Adjoint BVP (Proposition A.6, Part 1)

Defines the Fourier-collocation nodal stacking operators, block-diagonal variational matrices,
nodal vector field, and discretized quasiperiodic adjoint boundary-value problem `(1283)–(1298)`
from Appendix A of Ahsan, Dankowicz, and Kuehn (`arXiv:2404.13429v1`), together with the forward
implication from the continuous adjoint BVP to its collocation discretization (**Proposition A.6**,
first part) under standard Lean axioms.

## Main declarations
- `Papers.«arxiv-2404.13429».nodalStack`, `Papers.«arxiv-2404.13429».nodalStackCLE`,
  `Papers.«arxiv-2404.13429».nodalVarCoeff`, `Papers.«arxiv-2404.13429».nodalF`,
  `Papers.«arxiv-2404.13429».orbitCollocStack`: nodal stacking and block-diagonal collocation
  operators on `EuclideanSpace ℝ (Fin (2 * N + 1) × Fin n)`.
- `Papers.«arxiv-2404.13429».matrix_mul_kronecker_one`,
  `Papers.«arxiv-2404.13429».kronecker_one_transpose`,
  `Papers.«arxiv-2404.13429».fourierRotMat_mul_diff`: Kronecker-identity and rotation-commutation
  lemmas used across the discretized variational adjoint proofs.
- `Papers.«arxiv-2404.13429».IsDiscretizedQuasiperiodicAdjointBVP`,
  `Papers.«arxiv-2404.13429».continuousBVP_to_discretizedBVP`: discretized quasiperiodic adjoint
  BVP `(1283)–(1298)` and its forward implication from the continuous adjoint BVP.

## Source correspondence
- `arXiv:2404.13429v1`, Appendix A (lines 1275–1310 of `AhsanDankowiczKuehn.tex`): discretized
  adjoint BVP `(1283)–(1298)` and first part of Proposition A.6 (`\label{prop:discrete}`).

-/

public section

open Filter Set MeasureTheory intervalIntegral ContinuousLinearMap
open scoped Matrix Matrix.Norms.Operator Kronecker RealInnerProductSpace Topology ContDiff

namespace Papers.arxiv_2404_13429

section DiscretizedOps

/-- Commutation `𝓡(ρ) 𝓓 = 𝓓 𝓡(ρ)` of the Fourier rotation and differentiation matrices. -/
theorem fourierRotMat_mul_diff (N : ℕ) (ρ : ℝ) :
    fourierRotMat N ρ * fourierDiffMat N = fourierDiffMat N * fourierRotMat N ρ := by
  ext i j
  have hs : HasDerivAt (fun r : ℝ ↦ ρ + r) 1 0 := by
    simpa using (hasDerivAt_id (0 : ℝ)).const_add ρ
  have hL : HasDerivAt (fun r ↦ fourierRotMat N (ρ + r) i j)
      ((fourierRotMat N ρ * fourierDiffMat N) i j) 0 := by
    have h0 := (hasDerivAt_fourierRotMat_apply N (ρ + 0) i j).comp 0 hs
    exact h0.congr_deriv (by simp)
  have hR : HasDerivAt (fun r ↦ (fourierRotMat N ρ * fourierRotMat N r) i j)
      ((fourierDiffMat N * fourierRotMat N ρ) i j) 0 := by
    have hmul : ∀ r : ℝ, (fourierRotMat N ρ * fourierRotMat N r) i j =
        (fourierRotMat N r * fourierRotMat N ρ) i j := fun r ↦ by
      rw [← fourierRotMat_add, add_comm ρ r, fourierRotMat_add]
    simp_rw [hmul, Matrix.mul_apply]
    refine (HasDerivAt.fun_sum fun l _ ↦
      (hasDerivAt_fourierRotMat_apply N 0 i l).mul_const (fourierRotMat N ρ l j)).congr_deriv ?_
    simp [fourierRotMat_zero]
  have hR' : HasDerivAt (fun r ↦ fourierRotMat N (ρ + r) i j)
      ((fourierDiffMat N * fourierRotMat N ρ) i j) 0 := by
    have hfun : (fun r ↦ (fourierRotMat N ρ * fourierRotMat N r) i j) =
        fun r ↦ fourierRotMat N (ρ + r) i j := funext fun r ↦ by rw [← fourierRotMat_add]
    rwa [← hfun]
  exact hL.unique hR'

/-- Kronecker product multiplicativity `(A * B) ⊗ I_n = (A ⊗ I_n) * (B ⊗ I_n)`. -/
theorem matrix_mul_kronecker_one {l k m n : ℕ} (A : Matrix (Fin l) (Fin k) ℝ)
    (B : Matrix (Fin k) (Fin m) ℝ) :
    (A * B) ⊗ₖ (1 : Matrix (Fin n) (Fin n) ℝ) =
      (A ⊗ₖ (1 : Matrix (Fin n) (Fin n) ℝ)) * (B ⊗ₖ (1 : Matrix (Fin n) (Fin n) ℝ)) := by
  rw [← Matrix.mul_kronecker_mul, Matrix.mul_one]

/-- Transpose of a Kronecker product with the identity `(A ⊗ I_n)ᵀ = Aᵀ ⊗ I_n`. -/
theorem kronecker_one_transpose {l m n : ℕ} (A : Matrix (Fin l) (Fin m) ℝ) :
    (A ⊗ₖ (1 : Matrix (Fin n) (Fin n) ℝ))ᵀ = Aᵀ ⊗ₖ (1 : Matrix (Fin n) (Fin n) ℝ) := by
  rw [← Matrix.kroneckerMap_transpose, Matrix.transpose_one]

/-- Left-inverse identity `(𝓕⁻¹ ⊗ I_n) * (𝓕 ⊗ I_n) = 1`. -/
theorem fourierInv_kronecker_mul_fourier (N n : ℕ) :
    ((fourierInvMat N) ⊗ₖ (1 : Matrix (Fin n) (Fin n) ℝ)) *
      ((fourierMat N) ⊗ₖ (1 : Matrix (Fin n) (Fin n) ℝ)) = 1 := by
  rw [← matrix_mul_kronecker_one, fourierInvMat_mul_fourierMat, Matrix.one_kronecker_one]

/-- Right-inverse identity `(𝓕 ⊗ I_n) * (𝓕⁻¹ ⊗ I_n) = 1`. -/
theorem fourier_kronecker_mul_fourierInv (N n : ℕ) :
    ((fourierMat N) ⊗ₖ (1 : Matrix (Fin n) (Fin n) ℝ)) *
      ((fourierInvMat N) ⊗ₖ (1 : Matrix (Fin n) (Fin n) ℝ)) = 1 := by
  rw [← matrix_mul_kronecker_one, fourierMat_mul_fourierInvMat, Matrix.one_kronecker_one]

/-- Adjoint identity for `Matrix.toEuclideanCLM` on an arbitrary finite index type `ι`. -/
theorem inner_toEuclideanCLM_transpose_of {ι : Type*} [Fintype ι] [DecidableEq ι]
    (A : Matrix ι ι ℝ) (x y : EuclideanSpace ℝ ι) :
    ⟪Matrix.toEuclideanCLM (𝕜 := ℝ) Aᵀ x, y⟫ = ⟪x, Matrix.toEuclideanCLM (𝕜 := ℝ) A y⟫ := by
  rw [real_inner_comm, Matrix.inner_toEuclideanCLM, Matrix.inner_toEuclideanCLM,
    Matrix.dotProduct_mulVec, Matrix.vecMul_transpose, dotProduct_comm]

/-- Multiplicativity of `Matrix.toEuclideanCLM` on `Fin a × Fin b`. -/
theorem toEuclideanCLM_prod_mul {a b : ℕ}
    (A B : Matrix (Fin a × Fin b) (Fin a × Fin b) ℝ)
    (x : EuclideanSpace ℝ (Fin a × Fin b)) :
    Matrix.toEuclideanCLM (𝕜 := ℝ) A (Matrix.toEuclideanCLM (𝕜 := ℝ) B x) =
      Matrix.toEuclideanCLM (𝕜 := ℝ) (A * B) x := by
  ext i; simp [Matrix.ofLp_toEuclideanCLM, Matrix.mulVec_mulVec]

private lemma continuous_fin_cons {m : ℕ} (φ₁ : ℝ) :
    Continuous (fun φ_tail : Fin m → ℝ ↦ Fin.cons (α := fun _ ↦ ℝ) φ₁ φ_tail) :=
  continuous_pi fun idx ↦ by
    rcases Fin.eq_zero_or_eq_succ idx with rfl | ⟨i, rfl⟩
    · simpa using continuous_const
    · simpa using continuous_apply i

/-- Continuity of `a ↦ Fin.cons φ₁ (g a)` for continuous `g`. -/
theorem continuous_prod_fin_cons {α : Type*} [TopologicalSpace α] {m : ℕ} (φ₁ : ℝ)
    (g : α → Fin m → ℝ) (hg : Continuous g) :
    Continuous (fun a : α ↦ Fin.cons (α := fun _ ↦ ℝ) φ₁ (g a)) :=
  (continuous_fin_cons φ₁).comp hg

private lemma continuous_prod_swap_fin_cons {m : ℕ} :
    Continuous (fun p : ℝ × (Fin m → ℝ) ↦ Fin.cons (α := fun _ ↦ ℝ) p.1 p.2) :=
  continuous_pi fun idx ↦ by
    rcases Fin.eq_zero_or_eq_succ idx with rfl | ⟨i, rfl⟩
    · simpa using continuous_fst
    · exact (continuous_apply i).comp continuous_snd

/-- Trigonometric polynomial closure of the torus tangent vectors in the first angle `φ₁`. -/
theorem isTrigPoly_tangentVec_cons {n m N : ℕ} (o : QuasiperiodicTorus n (m + 1))
    (hγ_trig : ∀ φ_tail t, IsTrigPoly N (fun φ₁ ↦ o.γ (Fin.cons φ₁ φ_tail) t))
    (r : Fin (m + 2)) (φ_tail : Fin m → ℝ) (t : ℝ) :
    IsTrigPoly N (fun φ₁ ↦ o.tangentVec (Fin.cons φ₁ φ_tail) t r) := by
  have h12 : (1 : WithTop ℕ∞) ≤ 2 := by decide
  let W : ℝ → Fin (2 * N + 1) → ℝ := fun φ₁ j ↦ (fourierBasisRow N φ₁ ᵥ* fourierMat N) j
  have hrep : ∀ φ₁ s (ψ : Fin m → ℝ), o.γ (Fin.cons φ₁ ψ) s =
      ∑ j : Fin (2 * N + 1), W φ₁ j • o.γ (Fin.cons (collocationNode N j) ψ) s :=
    fun φ₁ s ψ ↦ (hγ_trig ψ s).eq_sum_collocationNode φ₁
  have hsum_trig : ∀ c : Fin (2 * N + 1) → EuclideanSpace ℝ (Fin n),
      IsTrigPoly N (fun φ₁ ↦ ∑ j : Fin (2 * N + 1), W φ₁ j • c j) := fun c ↦ by
    rw [isTrigPoly_def]
    refine ⟨∑ j, (fourierMat N 0 j) • c j,
      fun k ↦ ∑ j, (fourierMat N (cosModeIdx k) j) • c j,
      fun k ↦ ∑ j, (fourierMat N (sinModeIdx k) j) • c j, fun φ₁ ↦ ?_⟩
    simp only [W, Matrix.vecMul, dotProduct]
    have hsum_j : ∀ j : Fin (2 * N + 1),
        (∑ i : Fin (2 * N + 1), fourierBasisRow N φ₁ i * fourierMat N i j) =
          fourierMat N 0 j + ∑ k : Fin N,
            (Real.cos (2 * Real.pi * (k.val + 1 : ℝ) * φ₁) *
              fourierMat N (cosModeIdx k) j +
             Real.sin (2 * Real.pi * (k.val + 1 : ℝ) * φ₁) *
              fourierMat N (sinModeIdx k) j) := fun j ↦ by
      rw [sum_fourierModes]
      simp only [fourierBasisRow_zero_mode, one_mul, fourierBasisRow_cosModeIdx,
        fourierBasisRow_sinModeIdx]
    simp_rw [hsum_j]
    simp only [add_smul, Finset.sum_add_distrib, Finset.sum_smul, Finset.smul_sum, smul_smul]
    congr 1; congr 1 <;> rw [Finset.sum_comm]
  refine Fin.cases ?_ (fun i ↦ ?_) r
  · have hdt : ∀ φ₁, o.derivTime (Fin.cons φ₁ φ_tail) t =
        ∑ j : Fin (2 * N + 1),
          W φ₁ j • o.derivTime (Fin.cons (collocationNode N j) φ_tail) t :=
      fun φ₁ ↦ by
        have hlin_t : HasDerivAt (fun s : ℝ ↦ o.γ (Fin.cons φ₁ φ_tail) s)
            (o.derivTime (Fin.cons φ₁ φ_tail) t) t :=
          (o.hγ_ode (Fin.cons φ₁ φ_tail) t).congr_deriv (o.derivTime_eq_smul_f _ _).symm
        have hd1 : HasDerivAt (fun s ↦ ∑ j : Fin (2 * N + 1),
            W φ₁ j • o.γ (Fin.cons (collocationNode N j) φ_tail) s)
            (∑ j : Fin (2 * N + 1),
              W φ₁ j • o.derivTime (Fin.cons (collocationNode N j) φ_tail) t) t :=
          HasDerivAt.fun_sum fun j _ ↦
            ((o.hγ_ode (Fin.cons (collocationNode N j) φ_tail) t).congr_deriv
              (o.derivTime_eq_smul_f _ _).symm).const_smul (W φ₁ j)
        exact (hlin_t.congr_of_eventuallyEq
          (.of_forall fun s ↦ (hrep φ₁ s φ_tail).symm)).unique hd1
    have hfun : (fun φ₁ ↦ o.tangentVec (Fin.cons φ₁ φ_tail) t 0) = fun φ₁ ↦
        ∑ j : Fin (2 * N + 1),
          W φ₁ j • o.derivTime (Fin.cons (collocationNode N j) φ_tail) t :=
      funext fun φ₁ ↦ by rw [QuasiperiodicTorus.tangentVec_zero, hdt φ₁]
    rw [hfun]; exact hsum_trig _
  · refine Fin.cases ?_ (fun k ↦ ?_) i
    · have hhd : ∀ φ₁, HasDerivAt (fun s ↦ o.γ (Fin.cons s φ_tail) t)
          (o.derivPhase 0 (Fin.cons φ₁ φ_tail) t) φ₁ := fun φ₁ ↦ by
        have hmap : HasDerivAt (fun s : ℝ ↦ Fin.cons (α := fun _ ↦ ℝ) s φ_tail)
            (Pi.single (0 : Fin (m + 1)) (1 : ℝ)) φ₁ := hasDerivAt_pi.mpr fun idx ↦ by
          rcases Fin.eq_zero_or_eq_succ idx with rfl | ⟨j, rfl⟩
          · exact (hasDerivAt_id φ₁).congr_deriv (by simp)
          · exact (hasDerivAt_const φ₁ (φ_tail j)).congr_deriv (by simp)
        have hslice :=
          (o.hγ_smooth.of_le h12).comp (contDiff_id.prodMk (contDiff_const (c := t)))
        have hcomp := (hslice.differentiable one_ne_zero _).hasFDerivAt.comp_hasDerivAt φ₁ hmap
        exact hcomp.congr_deriv (by
          change (fderiv ℝ (fun x ↦ o.γ x t) (Fin.cons φ₁ φ_tail)) (Pi.single 0 1) = _
          rw [o.derivPhase_def])
      have hderiv := (hγ_trig φ_tail t).hasDerivAt
      have hEq : ∀ φ₁, o.derivPhase 0 (Fin.cons φ₁ φ_tail) t =
          ∑ l : Fin (2 * N + 1),
            ((fourierBasisRow N φ₁ ᵥ* (fourierDiffMat N * fourierMat N)) l) •
              o.γ (Fin.cons (collocationNode N l) φ_tail) t :=
        fun φ₁ ↦ (hhd φ₁).unique (hderiv φ₁)
      have hrep0 : (fun φ₁ ↦ o.derivPhase 0 (Fin.cons φ₁ φ_tail) t) = fun φ₁ ↦
          ∑ j : Fin (2 * N + 1), W φ₁ j •
            (∑ l : Fin (2 * N + 1),
              ((fourierInvMat N * (fourierDiffMat N * fourierMat N)) j l) •
                o.γ (Fin.cons (collocationNode N l) φ_tail) t) := funext fun φ₁ ↦ by
        rw [hEq φ₁]
        simp_rw [Finset.smul_sum, smul_smul]
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun l _ ↦ ?_
        rw [← Finset.sum_smul]
        congr 1
        have hvec := congrFun (show (fourierBasisRow N φ₁ ᵥ* fourierMat N) ᵥ*
            (fourierInvMat N * (fourierDiffMat N * fourierMat N)) =
            fourierBasisRow N φ₁ ᵥ* (fourierDiffMat N * fourierMat N) by
          rw [Matrix.vecMul_vecMul, ← Matrix.mul_assoc, fourierMat_mul_fourierInvMat,
            Matrix.one_mul]) l
        exact hvec.symm
      have hfun : (fun φ₁ ↦ o.tangentVec (Fin.cons φ₁ φ_tail) t (Fin.succ 0)) = fun φ₁ ↦
          ∑ j : Fin (2 * N + 1), W φ₁ j •
            (∑ l : Fin (2 * N + 1),
              ((fourierInvMat N * (fourierDiffMat N * fourierMat N)) j l) •
                o.γ (Fin.cons (collocationNode N l) φ_tail) t) := funext fun φ₁ ↦ by
        rw [QuasiperiodicTorus.tangentVec_succ]; exact congrFun hrep0 φ₁
      rw [hfun]; exact hsum_trig _
    · have hd_tail : ∀ φ₁, o.derivPhase k.succ (Fin.cons φ₁ φ_tail) t =
          ∑ j : Fin (2 * N + 1), W φ₁ j •
            o.derivPhase k.succ (Fin.cons (collocationNode N j) φ_tail) t := fun φ₁ ↦ by
        have hs1 : ∀ φ₁',
            HasDerivAt (fun r : ℝ ↦ o.γ (Fin.cons φ₁' (φ_tail + r • Pi.single k 1)) t)
              (o.derivPhase k.succ (Fin.cons φ₁' φ_tail) t) 0 := fun φ₁' ↦ by
          have hmap : HasDerivAt
              (fun r : ℝ ↦ Fin.cons (α := fun _ ↦ ℝ) φ₁' (φ_tail + r • Pi.single k 1))
              (Pi.single k.succ (1 : ℝ)) 0 := hasDerivAt_pi.mpr fun idx ↦ by
            rcases Fin.eq_zero_or_eq_succ idx with rfl | ⟨j, rfl⟩
            · simpa using hasDerivAt_const (0 : ℝ) φ₁'
            · by_cases hjk : j = k
              · subst hjk
                simpa using ((hasDerivAt_id (0 : ℝ)).mul_const (1 : ℝ)).const_add (φ_tail j)
              · simpa [hjk] using hasDerivAt_const (0 : ℝ) (φ_tail j)
          have hslice :=
            (o.hγ_smooth.of_le h12).comp (contDiff_id.prodMk (contDiff_const (c := t)))
          refine ((hslice.differentiable one_ne_zero _).hasFDerivAt.comp_hasDerivAt 0
            hmap).congr_deriv ?_
          change (fderiv ℝ (fun x ↦ o.γ x t)
            (Fin.cons φ₁' (φ_tail + (0 : ℝ) • Pi.single k 1))) (Pi.single k.succ 1) = _
          simp only [zero_smul, add_zero, o.derivPhase_def]
        have hs2 : HasDerivAt (fun r : ℝ ↦ ∑ j : Fin (2 * N + 1),
            W φ₁ j • o.γ (Fin.cons (collocationNode N j) (φ_tail + r • Pi.single k 1)) t)
            (∑ j : Fin (2 * N + 1), W φ₁ j •
              o.derivPhase k.succ (Fin.cons (collocationNode N j) φ_tail) t) 0 :=
          HasDerivAt.fun_sum fun j _ ↦ (hs1 (collocationNode N j)).const_smul (W φ₁ j)
        exact ((hs1 φ₁).congr_of_eventuallyEq
          (.of_forall fun r ↦ (hrep φ₁ t _).symm)).unique hs2
      have hfun : (fun φ₁ ↦ o.tangentVec (Fin.cons φ₁ φ_tail) t k.succ.succ) = fun φ₁ ↦
          ∑ j : Fin (2 * N + 1), W φ₁ j •
            o.derivPhase k.succ (Fin.cons (collocationNode N j) φ_tail) t :=
        funext fun φ₁ ↦ by rw [QuasiperiodicTorus.tangentVec_succ, hd_tail φ₁]
      rw [hfun]; exact hsum_trig _

/-- Nodal stacked vector in `EuclideanSpace ℝ (Fin (2 * N + 1) × Fin n)` assembling values at
the `2N + 1` Fourier collocation nodes. -/
def nodalStack (N n : ℕ) (v : Fin (2 * N + 1) → EuclideanSpace ℝ (Fin n)) :
    EuclideanSpace ℝ (Fin (2 * N + 1) × Fin n) :=
  WithLp.toLp 2 (fun p ↦ (v p.1).ofLp p.2)

/-- Explicit definition of `nodalStack`. -/
theorem nodalStack_def (N n : ℕ) (v : Fin (2 * N + 1) → EuclideanSpace ℝ (Fin n)) :
    nodalStack N n v = WithLp.toLp 2 (fun p ↦ (v p.1).ofLp p.2) := by rfl

/-- Entry formula for `nodalStack`. -/
@[simp] theorem nodalStack_ofLp (N n : ℕ) (v : Fin (2 * N + 1) → EuclideanSpace ℝ (Fin n))
    (j : Fin (2 * N + 1)) (r : Fin n) :
    (nodalStack N n v).ofLp (j, r) = (v j).ofLp r := by rfl

/-- Continuous linear equivalence between `(Fin (2 * N + 1) → EuclideanSpace ℝ (Fin n))` and
`EuclideanSpace ℝ (Fin (2 * N + 1) × Fin n)` given by `nodalStack`. -/
noncomputable def nodalStackCLE (N n : ℕ) :
    (Fin (2 * N + 1) → EuclideanSpace ℝ (Fin n)) ≃L[ℝ]
      EuclideanSpace ℝ (Fin (2 * N + 1) × Fin n) :=
  LinearEquiv.toContinuousLinearEquiv
    { toFun := nodalStack N n
      invFun := fun x j ↦ WithLp.toLp 2 (fun r ↦ x.ofLp (j, r))
      map_add' := fun _ _ ↦ rfl, map_smul' := fun _ _ ↦ rfl
      left_inv := fun v ↦ by ext j r; rfl
      right_inv := fun x ↦ by ext ⟨j, r⟩; rfl }

/-- Forward evaluation of `nodalStackCLE`. -/
@[simp] theorem nodalStackCLE_apply (N n : ℕ) (v : Fin (2 * N + 1) → EuclideanSpace ℝ (Fin n)) :
    nodalStackCLE N n v = nodalStack N n v := by rfl

/-- Inverse evaluation of `nodalStackCLE`. -/
@[simp] theorem nodalStackCLE_symm_apply (N n : ℕ)
    (x : EuclideanSpace ℝ (Fin (2 * N + 1) × Fin n)) (j : Fin (2 * N + 1)) :
    (nodalStackCLE N n).symm x j = WithLp.toLp 2 (fun r ↦ x.ofLp (j, r)) := by rfl

/-- Identification of `(nodalStack N n (fun j ↦ g (collocationNode N j))).ofLp` with
`collocationVec N g`. -/
theorem nodalStack_eq_collocationVec {N n : ℕ} (g : ℝ → EuclideanSpace ℝ (Fin n)) :
    (nodalStack N n (fun j ↦ g (collocationNode N j))).ofLp = collocationVec N g :=
  funext fun ⟨j, r⟩ ↦ by simp [collocationVec_apply]

/-- Derivative rule for `nodalStack` along a family of curves. -/
theorem hasDerivAt_nodalStack {N n : ℕ}
    {v v' : Fin (2 * N + 1) → ℝ → EuclideanSpace ℝ (Fin n)} {t : ℝ}
    (hv : ∀ j, HasDerivAt (v j) (v' j t) t) :
    HasDerivAt (fun s ↦ nodalStack N n (fun j ↦ v j s)) (nodalStack N n (fun j ↦ v' j t)) t :=
  ((nodalStackCLE N n).hasFDerivAt.comp_hasDerivAt t (hasDerivAt_pi.mpr hv)).congr_deriv rfl

/-- Continuity of `nodalStack` applied to a family of continuous maps. -/
theorem continuous_nodalStack {α : Type*} [TopologicalSpace α] {N n : ℕ}
    {v : Fin (2 * N + 1) → α → EuclideanSpace ℝ (Fin n)} (hv : ∀ j, Continuous (v j)) :
    Continuous (fun a ↦ nodalStack N n (fun j ↦ v j a)) :=
  (nodalStackCLE N n).continuous.comp (continuous_pi hv)

/-- `C¹` regularity of `nodalStack` applied to a family of `C¹` maps on `(Fin m → ℝ) × ℝ`. -/
theorem contDiff_nodalStack {N n m : ℕ}
    {v : Fin (2 * N + 1) → (Fin m → ℝ) → ℝ → EuclideanSpace ℝ (Fin n)}
    (hv : ∀ j, ContDiff ℝ 1 (Function.uncurry (v j))) :
    ContDiff ℝ 1 (Function.uncurry fun φ t ↦ nodalStack N n (fun j ↦ v j φ t)) :=
  (nodalStackCLE N n).contDiff.comp (contDiff_pi.mpr hv)

/-- Block-diagonal variational matrix `(1283)` on `Fin (2 * N + 1) × Fin n` along `φ_tail`. -/
noncomputable def nodalVarCoeff {n m : ℕ} (o : QuasiperiodicTorus n (m + 1)) (N : ℕ)
    (φ_tail : Fin m → ℝ) (t : ℝ) :
    Matrix (Fin (2 * N + 1) × Fin n) (Fin (2 * N + 1) × Fin n) ℝ :=
  Matrix.of fun (j, r) (l, s) ↦
    if j = l then o.varCoeff (Fin.cons (collocationNode N j) φ_tail) t r s else 0

/-- Explicit definition of `nodalVarCoeff`. -/
theorem nodalVarCoeff_def {n m : ℕ} (o : QuasiperiodicTorus n (m + 1)) (N : ℕ)
    (φ_tail : Fin m → ℝ) (t : ℝ) :
    nodalVarCoeff o N φ_tail t = Matrix.of fun (j, r) (l, s) ↦
      if j = l then o.varCoeff (Fin.cons (collocationNode N j) φ_tail) t r s else 0 := by rfl

/-- Entry formula for `nodalVarCoeff`. -/
@[simp] theorem nodalVarCoeff_apply {n m : ℕ} (o : QuasiperiodicTorus n (m + 1)) (N : ℕ)
    (φ_tail : Fin m → ℝ) (t : ℝ) (j l : Fin (2 * N + 1)) (r s : Fin n) :
    nodalVarCoeff o N φ_tail t (j, r) (l, s) =
      if j = l then o.varCoeff (Fin.cons (collocationNode N j) φ_tail) t r s else 0 := by rfl

/-- Block-diagonal action of `nodalVarCoeff` on `nodalStack`. -/
theorem nodalVarCoeff_mulVec_stack {n m N : ℕ} (o : QuasiperiodicTorus n (m + 1))
    (φ_tail : Fin m → ℝ) (t : ℝ) (v : Fin (2 * N + 1) → EuclideanSpace ℝ (Fin n)) :
    nodalStack N n (fun j ↦
      Matrix.toEuclideanCLM (𝕜 := ℝ)
        (o.varCoeff (Fin.cons (collocationNode N j) φ_tail) t) (v j)) =
      Matrix.toEuclideanCLM (𝕜 := ℝ) (nodalVarCoeff o N φ_tail t) (nodalStack N n v) := by
  ext ⟨j, r⟩
  simp only [nodalStack_ofLp, Matrix.ofLp_toEuclideanCLM, Matrix.mulVec, dotProduct,
    Fintype.sum_prod_type, nodalVarCoeff_apply]
  rw [Finset.sum_eq_single j]
  · simp
  · intro l _ hl; simp [hl.symm]
  · intro hj; exact absurd (Finset.mem_univ j) hj

/-- Joint continuity of `(φ_tail, t) ↦ nodalVarCoeff o N φ_tail t`. -/
theorem continuous_nodalVarCoeff {n m : ℕ} (o : QuasiperiodicTorus n (m + 1)) (N : ℕ) :
    Continuous (fun p : (Fin m → ℝ) × ℝ ↦ nodalVarCoeff o N p.1 p.2) := by
  let E : Matrix (Fin (2 * N + 1) × Fin n) (Fin (2 * N + 1) × Fin n) ℝ ≃L[ℝ]
      ((Fin (2 * N + 1) × Fin n) → (Fin (2 * N + 1) × Fin n) → ℝ) :=
    LinearEquiv.toContinuousLinearEquiv
      { toFun := fun M i j ↦ M i j, invFun := Matrix.of,
        map_add' := fun _ _ ↦ rfl, map_smul' := fun _ _ ↦ rfl,
        left_inv := fun _ ↦ rfl, right_inv := fun _ ↦ rfl }
  have hfun : (fun p : (Fin m → ℝ) × ℝ ↦ nodalVarCoeff o N p.1 p.2) =
      fun p ↦ E.symm (fun ⟨j, r⟩ ⟨l, s⟩ ↦
        if j = l then o.varCoeff (Fin.cons (collocationNode N j) p.1) p.2 r s else 0) := by
    ext p ⟨j, r⟩ ⟨l, s⟩; rfl
  rw [hfun]
  refine E.symm.continuous.comp (continuous_pi fun ⟨j, r⟩ ↦ continuous_pi fun ⟨l, s⟩ ↦ ?_)
  by_cases hjl : j = l
  · subst hjl
    have hcons : Continuous (fun p : (Fin m → ℝ) × ℝ ↦
        (Fin.cons (α := fun _ ↦ ℝ) (collocationNode N j) p.1, p.2)) :=
      (continuous_prod_fin_cons (collocationNode N j) (fun p : (Fin m → ℝ) × ℝ ↦ p.1)
        continuous_fst).prodMk continuous_snd
    have hc_entry : Continuous (fun p : (Fin m → ℝ) × ℝ ↦
        o.varCoeff (Fin.cons (collocationNode N j) p.1) p.2 r s) :=
      ((continuous_apply s).comp ((continuous_apply r).comp
        o.contDiff_varCoeff_uncurry.continuous)).comp hcons
    simpa using hc_entry
  · simpa [hjl] using continuous_const

/-- `ℤ^m`-periodicity of `nodalVarCoeff o N · t`. -/
theorem isZPeriodic_nodalVarCoeff {n m : ℕ} (o : QuasiperiodicTorus n (m + 1)) (N : ℕ)
    (t : ℝ) : IsZPeriodic (fun φ_tail ↦ nodalVarCoeff o N φ_tail t) := fun k φ_tail ↦ by
  ext ⟨j, r⟩ ⟨l, s⟩
  by_cases hjl : j = l
  · subst hjl
    have hc : Fin.cons (collocationNode N j) (φ_tail + fun i ↦ (k i : ℝ)) =
        Fin.cons (collocationNode N j) φ_tail +
          fun idx ↦ ((Fin.cons (α := fun _ ↦ ℤ) 0 k idx : ℤ) : ℝ) := by
      ext idx; refine Fin.cases (by simp) (fun i ↦ by simp) idx
    simp only [nodalVarCoeff_apply, ↓reduceIte, hc]
    have hp := o.isZPeriodic_varCoeff t (Fin.cons 0 k) (Fin.cons (collocationNode N j) φ_tail)
    exact congrArg (fun M : Matrix (Fin n) (Fin n) ℝ ↦ M r s) hp
  · simp [hjl]

/-- Equivalence between `∀ φ₁, u (φ₁ + ρ₁) = v φ₁` and the Kronecker matrix identity for
degree-`≤ N` trigonometric polynomials `u, v`. -/
theorem trigPoly_qper_iff_kronecker {n N : ℕ} {u v : ℝ → EuclideanSpace ℝ (Fin n)}
    (hu : IsTrigPoly N u) (hv : IsTrigPoly N v) (ρ₁ : ℝ) :
    (∀ φ₁ : ℝ, u (φ₁ + ρ₁) = v φ₁) ↔
      ((fourierMat N) ⊗ₖ (1 : Matrix (Fin n) (Fin n) ℝ)) *ᵥ collocationVec N v =
        (((fourierRotMat N ρ₁ * fourierMat N) ⊗ₖ (1 : Matrix (Fin n) (Fin n) ℝ)) *ᵥ
          collocationVec N u) := by
  have hid : ∀ φ₁ r,
      (((Matrix.replicateRow (Fin 1) (fourierBasisRow N φ₁) * fourierMat N) ⊗ₖ
        (1 : Matrix (Fin n) (Fin n) ℝ)) *ᵥ collocationVec N v) (0, r) =
      (((Matrix.replicateRow (Fin 1) (fourierBasisRow N φ₁) *
        (fourierRotMat N ρ₁ * fourierMat N)) ⊗ₖ (1 : Matrix (Fin n) (Fin n) ℝ)) *ᵥ
          collocationVec N u) (0, r) ↔ (v φ₁).ofLp r = (u (φ₁ + ρ₁)).ofLp r := fun φ₁ r ↦ by
    rw [trigPoly_kronecker_collocationVec_eq hv φ₁ r, ← Matrix.mul_assoc,
      trigPoly_add_kronecker_collocationVec_eq hu φ₁ ρ₁ r]
  constructor
  · intro heq
    have hinv_eq : collocationVec N v =
        ((fourierInvMat N * (fourierRotMat N ρ₁ * fourierMat N)) ⊗ₖ
          (1 : Matrix (Fin n) (Fin n) ℝ)) *ᵥ collocationVec N u := by
      refine funext fun ⟨j, r⟩ ↦ ?_
      have hj := (hid (collocationNode N j) r).mpr
        (congrArg (fun x : EuclideanSpace ℝ (Fin n) ↦ x.ofLp r) (heq (collocationNode N j)).symm)
      have hrow : ∀ (P : Matrix (Fin (2 * N + 1)) (Fin (2 * N + 1)) ℝ)
          (q : (Fin (2 * N + 1) × Fin n) → ℝ),
          (((Matrix.replicateRow (Fin 1) (fourierBasisRow N (collocationNode N j)) * P) ⊗ₖ
            (1 : Matrix (Fin n) (Fin n) ℝ)) *ᵥ q) (0, r) =
          (((fourierInvMat N * P) ⊗ₖ (1 : Matrix (Fin n) (Fin n) ℝ)) *ᵥ q) (j, r) := fun P q ↦ by
        simp only [Matrix.mulVec, dotProduct, Fintype.sum_prod_type, Matrix.kroneckerMap_apply,
          Matrix.mul_apply, Matrix.replicateRow_apply, fourierInvMat_apply]
      rw [hrow, hrow, fourierInvMat_mul_fourierMat, Matrix.one_kronecker_one,
        Matrix.one_mulVec] at hj
      exact hj
    rw [hinv_eq, Matrix.mulVec_mulVec, ← matrix_mul_kronecker_one, ← Matrix.mul_assoc,
      fourierMat_mul_fourierInvMat, Matrix.one_mul]
  · intro heq φ₁; ext r
    have hmul := congrFun (congrArg
      (((Matrix.replicateRow (Fin 1) (fourierBasisRow N φ₁)) ⊗ₖ
        (1 : Matrix (Fin n) (Fin n) ℝ)) *ᵥ ·) heq) (0, r)
    rw [Matrix.mulVec_mulVec, Matrix.mulVec_mulVec, ← matrix_mul_kronecker_one,
      ← matrix_mul_kronecker_one] at hmul
    exact ((hid φ₁ r).mp hmul).symm

/-- Fubini swap integrating out the first torus coordinate `φ₁` inside `torusIntegral`. -/
theorem torusIntegral_succ_swap {m : ℕ} {g : (Fin (m + 1) → ℝ) → ℝ} (hg : Continuous g) :
    torusIntegral g =
      torusIntegral (fun φ_tail ↦ ∫ φ₁ in (0 : ℝ)..1, g (Fin.cons φ₁ φ_tail)) := by
  rw [torusIntegral_succ hg]
  simp_rw [intervalIntegral.integral_of_le zero_le_one, torusIntegral_def]
  have hcont_p : Continuous (fun p : ℝ × (Fin m → ℝ) ↦ g (Fin.cons p.1 p.2)) :=
    hg.comp continuous_prod_swap_fin_cons
  have hint : Integrable (Function.uncurry fun φ₁ φ_tail ↦ g (Fin.cons φ₁ φ_tail))
      ((volume.restrict (Set.Ioc (0 : ℝ) 1)).prod (volume.restrict (torusBox m))) := by
    rw [MeasureTheory.Measure.prod_restrict, ← IntegrableOn]
    refine (hcont_p.continuousOn.integrableOn_compact
      (isCompact_Icc.prod (isCompact_univ_pi fun _ ↦ isCompact_Icc))).mono_set fun p hp ↦
      ⟨Ioc_subset_Icc_self hp.1, fun i _ ↦ Ioc_subset_Icc_self (by
        have hp2 := hp.2; rw [torusBox_def] at hp2; exact hp2 i (Set.mem_univ i))⟩
  exact MeasureTheory.integral_integral_swap hint

/-- Compatibility of `Fin.cons` with addition by `ρ : Fin (m + 1) → ℝ`. -/
theorem fin_cons_shift {m : ℕ} (φ₁ : ℝ) (φ_tail : Fin m → ℝ) (ρ : Fin (m + 1) → ℝ) :
    Fin.cons (φ₁ + ρ 0) (φ_tail + Fin.tail ρ) = Fin.cons φ₁ φ_tail + ρ := by
  ext idx; refine Fin.cases (by simp) (fun l ↦ by simp [Fin.tail]) idx

/-- Discretized Fourier-collocation adjoint boundary-value problem `(1283)–(1298)`. -/
def IsDiscretizedQuasiperiodicAdjointBVP {n m : ℕ} (o : QuasiperiodicTorus n (m + 1)) (N : ℕ)
    (dS : ℝ) (dϱ : Fin (m + 1) → ℝ)
    (μ : (Fin (m + 1) → ℝ) → ℝ → EuclideanSpace ℝ (Fin n)) : Prop :=
  (∀ (j : Fin (2 * N + 1)) (φ_tail : Fin m → ℝ) (t : ℝ), t ∈ Set.Icc (0 : ℝ) 1 →
    HasDerivAt (μ (Fin.cons (collocationNode N j) φ_tail))
      (-(Matrix.toEuclideanCLM (𝕜 := ℝ) (o.varCoeff (Fin.cons (collocationNode N j) φ_tail) t)ᵀ
        (μ (Fin.cons (collocationNode N j) φ_tail) t))) t) ∧
  (∀ φ_tail : Fin m → ℝ,
    ((fourierMat N) ⊗ₖ (1 : Matrix (Fin n) (Fin n) ℝ)) *ᵥ
        collocationVec N (fun φ₁ ↦ μ (Fin.cons φ₁ φ_tail) 1) =
      (((fourierRotMat N (o.ρ 0) * fourierMat N) ⊗ₖ (1 : Matrix (Fin n) (Fin n) ℝ)) *ᵥ
        collocationVec N (fun φ₁ ↦ μ (Fin.cons φ₁ (φ_tail + Fin.tail o.ρ)) 0))) ∧
  ((1 / (2 * N + 1 : ℝ)) * torusIntegral (fun φ_tail ↦
      collocationVec N (fun φ₁ ↦ μ (Fin.cons φ₁ φ_tail) 1) ⬝ᵥ
        collocationVec N (fun φ₁ ↦ o.derivTime (Fin.cons φ₁ φ_tail) 1)) = o.T * dS) ∧
  (∀ i : Fin m, (1 / (2 * N + 1 : ℝ)) * torusIntegral (fun φ_tail ↦
      collocationVec N (fun φ₁ ↦ μ (Fin.cons φ₁ φ_tail) 1) ⬝ᵥ
        collocationVec N (fun φ₁ ↦ o.derivPhase i.succ (Fin.cons φ₁ φ_tail) 1)) = -dϱ i.succ) ∧
  (torusIntegral (fun φ_tail ↦
      collocationVec N (fun φ₁ ↦ μ (Fin.cons φ₁ φ_tail) 1) ⬝ᵥ
        ((((fourierMat N)ᵀ * (fourierDiffMat N)ᵀ * fourierWeightMat N * fourierMat N) ⊗ₖ
          (1 : Matrix (Fin n) (Fin n) ℝ)) *ᵥ
          collocationVec N (fun φ₁ ↦ o.γ (Fin.cons φ₁ φ_tail) 1))) = dϱ 0)

/-- Explicit definition of `IsDiscretizedQuasiperiodicAdjointBVP`. -/
theorem isDiscretizedQuasiperiodicAdjointBVP_def {n m : ℕ} (o : QuasiperiodicTorus n (m + 1))
    (N : ℕ) (dS : ℝ) (dϱ : Fin (m + 1) → ℝ)
    (μ : (Fin (m + 1) → ℝ) → ℝ → EuclideanSpace ℝ (Fin n)) :
    IsDiscretizedQuasiperiodicAdjointBVP o N dS dϱ μ ↔
      (∀ (j : Fin (2 * N + 1)) (φ_tail : Fin m → ℝ) (t : ℝ), t ∈ Set.Icc (0 : ℝ) 1 →
        HasDerivAt (μ (Fin.cons (collocationNode N j) φ_tail))
          (-(Matrix.toEuclideanCLM (𝕜 := ℝ)
            (o.varCoeff (Fin.cons (collocationNode N j) φ_tail) t)ᵀ
            (μ (Fin.cons (collocationNode N j) φ_tail) t))) t) ∧
      (∀ φ_tail : Fin m → ℝ,
        ((fourierMat N) ⊗ₖ (1 : Matrix (Fin n) (Fin n) ℝ)) *ᵥ
            collocationVec N (fun φ₁ ↦ μ (Fin.cons φ₁ φ_tail) 1) =
          (((fourierRotMat N (o.ρ 0) * fourierMat N) ⊗ₖ (1 : Matrix (Fin n) (Fin n) ℝ)) *ᵥ
            collocationVec N (fun φ₁ ↦ μ (Fin.cons φ₁ (φ_tail + Fin.tail o.ρ)) 0))) ∧
      ((1 / (2 * N + 1 : ℝ)) * torusIntegral (fun φ_tail ↦
          collocationVec N (fun φ₁ ↦ μ (Fin.cons φ₁ φ_tail) 1) ⬝ᵥ
            collocationVec N (fun φ₁ ↦ o.derivTime (Fin.cons φ₁ φ_tail) 1)) = o.T * dS) ∧
      (∀ i : Fin m, (1 / (2 * N + 1 : ℝ)) * torusIntegral (fun φ_tail ↦
          collocationVec N (fun φ₁ ↦ μ (Fin.cons φ₁ φ_tail) 1) ⬝ᵥ
            collocationVec N (fun φ₁ ↦ o.derivPhase i.succ (Fin.cons φ₁ φ_tail) 1)) =
          -dϱ i.succ) ∧
      (torusIntegral (fun φ_tail ↦
          collocationVec N (fun φ₁ ↦ μ (Fin.cons φ₁ φ_tail) 1) ⬝ᵥ
            ((((fourierMat N)ᵀ * (fourierDiffMat N)ᵀ * fourierWeightMat N * fourierMat N) ⊗ₖ
              (1 : Matrix (Fin n) (Fin n) ℝ)) *ᵥ
              collocationVec N (fun φ₁ ↦ o.γ (Fin.cons φ₁ φ_tail) 1))) = dϱ 0) := by
  rfl

/-- Implication from the continuous quasiperiodic adjoint BVP to its Fourier-collocation
discretization `(1283)–(1298)` (**Proposition A.6**, first part). -/
theorem continuousBVP_to_discretizedBVP {n m : ℕ} (o : QuasiperiodicTorus n (m + 1)) (N : ℕ)
    (dS : ℝ) (dϱ : Fin (m + 1) → ℝ)
    {μ : (Fin (m + 1) → ℝ) → ℝ → EuclideanSpace ℝ (Fin n)}
    (hγ_trig : ∀ φ_tail t, IsTrigPoly N (fun φ₁ ↦ o.γ (Fin.cons φ₁ φ_tail) t))
    (hμ_trig : ∀ φ_tail t, IsTrigPoly N (fun φ₁ ↦ μ (Fin.cons φ₁ φ_tail) t))
    (hμ_sm : ContDiff ℝ 1 (Function.uncurry μ))
    (hode : ∀ φ, ∀ t ∈ Set.Icc (0 : ℝ) 1,
      HasDerivAt (μ φ) (-(Matrix.toEuclideanCLM (𝕜 := ℝ) (o.varCoeff φ t)ᵀ (μ φ t))) t)
    (hbc : ∀ φ, μ (φ + o.ρ) 0 = μ φ 1)
    (hnorm : ∀ idx : Fin (m + 2),
      torusIntegral (fun φ ↦ ⟪μ φ 1, o.tangentVec φ 1 idx⟫) =
        Fin.cases (o.T * dS) (fun i ↦ -dϱ i) idx) :
    IsDiscretizedQuasiperiodicAdjointBVP o N dS dϱ μ := by
  have h12 : (1 : WithTop ℕ∞) ≤ 2 := by decide
  have hμ1_cont : Continuous (fun φ ↦ μ φ 1) :=
    hμ_sm.continuous.comp (continuous_id.prodMk continuous_const)
  have hpair_eq : ∀ (f₂ : (Fin (m + 1) → ℝ) → EuclideanSpace ℝ (Fin n)), Continuous f₂ →
      (∀ φ_tail, IsTrigPoly N (fun φ₁ ↦ f₂ (Fin.cons φ₁ φ_tail))) →
      torusIntegral (fun φ ↦ ⟪μ φ 1, f₂ φ⟫) = (1 / (2 * N + 1 : ℝ)) * torusIntegral (fun φ_tail ↦
        collocationVec N (fun φ₁ ↦ μ (Fin.cons φ₁ φ_tail) 1) ⬝ᵥ
          collocationVec N (fun φ₁ ↦ f₂ (Fin.cons φ₁ φ_tail))) := fun f₂ hf₂ hf₂_tr ↦ by
    have hci : Continuous (fun φ ↦ ⟪μ φ 1, f₂ φ⟫) :=
      continuous_inner.comp (hμ1_cont.prodMk hf₂)
    rw [torusIntegral_succ_swap hci]
    simp_rw [fun φ_tail ↦ intervalIntegral_inner_trigPoly_eq (hμ_trig φ_tail 1) (hf₂_tr φ_tail)]
    exact torusIntegral_smul (1 / (2 * N + 1 : ℝ)) _
  have h00_eq : torusIntegral (fun φ ↦ ⟪μ φ 1, o.derivPhase 0 φ 1⟫) =
      -(torusIntegral (fun φ_tail ↦
        collocationVec N (fun φ₁ ↦ μ (Fin.cons φ₁ φ_tail) 1) ⬝ᵥ
          ((((fourierMat N)ᵀ * (fourierDiffMat N)ᵀ * fourierWeightMat N * fourierMat N) ⊗ₖ
            (1 : Matrix (Fin n) (Fin n) ℝ)) *ᵥ
            collocationVec N (fun φ₁ ↦ o.γ (Fin.cons φ₁ φ_tail) 1)))) := by
    have hdp : Continuous (fun φ ↦ o.derivPhase 0 φ 1) :=
      (o.contDiff_derivPhase_uncurry 0).continuous.comp (continuous_id.prodMk continuous_const)
    have hci : Continuous (fun φ ↦ ⟪μ φ 1, o.derivPhase 0 φ 1⟫) :=
      continuous_inner.comp (hμ1_cont.prodMk hdp)
    rw [torusIntegral_succ_swap hci]
    have hd0 : ∀ φ_tail φ₁, o.derivPhase 0 (Fin.cons φ₁ φ_tail) 1 =
        deriv (fun s ↦ o.γ (Fin.cons s φ_tail) 1) φ₁ := fun φ_tail φ₁ ↦ by
      have hmap : HasDerivAt (fun s : ℝ ↦ Fin.cons (α := fun _ ↦ ℝ) s φ_tail)
          (Pi.single (0 : Fin (m + 1)) (1 : ℝ)) φ₁ := hasDerivAt_pi.mpr fun idx ↦ by
        rcases Fin.eq_zero_or_eq_succ idx with rfl | ⟨j, rfl⟩
        · exact (hasDerivAt_id φ₁).congr_deriv (by simp)
        · exact (hasDerivAt_const φ₁ (φ_tail j)).congr_deriv (by simp)
      have hslice :=
        (o.hγ_smooth.of_le h12).comp (contDiff_id.prodMk (contDiff_const (c := (1 : ℝ))))
      exact (((hslice.differentiable one_ne_zero _).hasFDerivAt.comp_hasDerivAt φ₁
        hmap).congr_deriv (by
          change (fderiv ℝ (fun x ↦ o.γ x 1) (Fin.cons φ₁ φ_tail)) (Pi.single 0 1) = _
          rw [o.derivPhase_def])).deriv.symm
    simp_rw [fun φ_tail ↦ show (∫ φ₁ in (0 : ℝ)..1,
        ⟪μ (Fin.cons φ₁ φ_tail) 1, o.derivPhase 0 (Fin.cons φ₁ φ_tail) 1⟫) =
        -(collocationVec N (fun φ₁ ↦ μ (Fin.cons φ₁ φ_tail) 1) ⬝ᵥ
          ((((fourierMat N)ᵀ * (fourierDiffMat N)ᵀ * fourierWeightMat N * fourierMat N) ⊗ₖ
            (1 : Matrix (Fin n) (Fin n) ℝ)) *ᵥ
            collocationVec N (fun φ₁ ↦ o.γ (Fin.cons φ₁ φ_tail) 1))) from by
      simp_rw [hd0 φ_tail]
      exact intervalIntegral_inner_trigPoly_deriv_eq (hμ_trig φ_tail 1) (hγ_trig φ_tail 1)]
    simpa [smul_eq_mul] using torusIntegral_smul (-1 : ℝ) (fun φ_tail ↦
      collocationVec N (fun φ₁ ↦ μ (Fin.cons φ₁ φ_tail) 1) ⬝ᵥ
        ((((fourierMat N)ᵀ * (fourierDiffMat N)ᵀ * fourierWeightMat N * fourierMat N) ⊗ₖ
          (1 : Matrix (Fin n) (Fin n) ℝ)) *ᵥ
          collocationVec N (fun φ₁ ↦ o.γ (Fin.cons φ₁ φ_tail) 1)))
  refine ⟨fun j φ_tail t ht ↦ hode (Fin.cons (collocationNode N j) φ_tail) t ht,
    fun φ_tail ↦ (trigPoly_qper_iff_kronecker (hμ_trig (φ_tail + Fin.tail o.ρ) 0)
      (hμ_trig φ_tail 1) (o.ρ 0)).mp fun φ₁ ↦ by rw [fin_cons_shift, hbc], ?_, fun i ↦ ?_, ?_⟩
  · have h0 := hnorm 0; simp only [QuasiperiodicTorus.tangentVec_zero, Fin.cases_zero] at h0
    have hc : Continuous (fun φ ↦ o.derivTime φ 1) :=
      o.contDiff_derivTime_uncurry.continuous.comp (continuous_id.prodMk continuous_const)
    rw [← h0, hpair_eq (fun φ ↦ o.derivTime φ 1) hc
      (fun φ_tail ↦ by simpa using isTrigPoly_tangentVec_cons o hγ_trig 0 φ_tail 1)]
  · have hi := hnorm i.succ.succ
    simp only [QuasiperiodicTorus.tangentVec_succ, Fin.cases_succ] at hi
    have hc : Continuous (fun φ ↦ o.derivPhase i.succ φ 1) :=
      (o.contDiff_derivPhase_uncurry i.succ).continuous.comp
        (continuous_id.prodMk continuous_const)
    rw [← hi, hpair_eq (fun φ ↦ o.derivPhase i.succ φ 1) hc
      (fun φ_tail ↦ by simpa using isTrigPoly_tangentVec_cons o hγ_trig i.succ.succ φ_tail 1)]
  · have h0 := hnorm 1
    simp only [show (1 : Fin (m + 2)) = Fin.succ 0 from rfl, QuasiperiodicTorus.tangentVec_succ,
      Fin.cases_succ] at h0
    linarith [h00_eq]

/-- Blockwise evaluation of vector field `f` on stacked collocation vectors in
`EuclideanSpace ℝ (Fin (2 * N + 1) × Fin n)`. -/
noncomputable def nodalF {n : ℕ}
    (f : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)) (N : ℕ)
    (x : EuclideanSpace ℝ (Fin (2 * N + 1) × Fin n)) :
    EuclideanSpace ℝ (Fin (2 * N + 1) × Fin n) :=
  nodalStack N n (fun j ↦ f (WithLp.toLp 2 (fun r ↦ x.ofLp (j, r))))

/-- Explicit definition of `nodalF`. -/
theorem nodalF_def {n : ℕ} (f : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)) (N : ℕ)
    (x : EuclideanSpace ℝ (Fin (2 * N + 1) × Fin n)) :
    nodalF f N x = nodalStack N n (fun j ↦ f (WithLp.toLp 2 (fun r ↦ x.ofLp (j, r)))) := by rfl

/-- Stacked collocation vector field `G(φ_tail, t)` evaluating `o.γ` at collocation nodes. -/
noncomputable def orbitCollocStack {n m : ℕ} (o : QuasiperiodicTorus n (m + 1)) (N : ℕ)
    (φ_tail : Fin m → ℝ) (t : ℝ) : EuclideanSpace ℝ (Fin (2 * N + 1) × Fin n) :=
  nodalStack N n (fun j ↦ o.γ (Fin.cons (collocationNode N j) φ_tail) t)

/-- Explicit definition of `orbitCollocStack`. -/
theorem orbitCollocStack_def {n m : ℕ} (o : QuasiperiodicTorus n (m + 1)) (N : ℕ)
    (φ_tail : Fin m → ℝ) (t : ℝ) :
    orbitCollocStack o N φ_tail t =
      nodalStack N n (fun j ↦ o.γ (Fin.cons (collocationNode N j) φ_tail) t) := by rfl

/-- `C²` regularity of the stacked nodal vector field `nodalF f N`. -/
theorem contDiff_nodalF {n N : ℕ}
    {f : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)} (hf : ContDiff ℝ 2 f) :
    ContDiff ℝ 2 (nodalF f N) := by
  let L := nodalStackCLE N n
  have hpi : ContDiff ℝ 2 (fun x (j : Fin (2 * N + 1)) ↦ f (L.symm x j)) :=
    contDiff_pi.mpr fun j ↦ hf.comp
      ((ContinuousLinearMap.proj (R := ℝ) (φ := fun _ ↦ EuclideanSpace ℝ (Fin n)) j).comp
        L.symm.toContinuousLinearMap).contDiff
  exact L.contDiff.comp hpi

/-- Fréchet derivative of `nodalF o.f N` along `orbitCollocStack o N φ_tail t`. -/
theorem fderiv_nodalF {n m N : ℕ} (o : QuasiperiodicTorus n (m + 1))
    (φ_tail : Fin m → ℝ) (t : ℝ) (v : EuclideanSpace ℝ (Fin (2 * N + 1) × Fin n)) :
    o.T • fderiv ℝ (nodalF o.f N) (orbitCollocStack o N φ_tail t) v =
      Matrix.toEuclideanCLM (𝕜 := ℝ) (nodalVarCoeff o N φ_tail t) v := by
  have h20 : (2 : WithTop ℕ∞) ≠ 0 := by decide
  let L := nodalStackCLE N n
  let π : Fin (2 * N + 1) →
      EuclideanSpace ℝ (Fin (2 * N + 1) × Fin n) →L[ℝ] EuclideanSpace ℝ (Fin n) :=
    fun j ↦ (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ ↦ EuclideanSpace ℝ (Fin n)) j).comp
      L.symm.toContinuousLinearMap
  have hfd_tot : HasFDerivAt (nodalF o.f N) (L.toContinuousLinearMap.comp (ContinuousLinearMap.pi
      fun j ↦ (fderiv ℝ o.f (π j (orbitCollocStack o N φ_tail t))).comp (π j)))
      (orbitCollocStack o N φ_tail t) :=
    L.hasFDerivAt.comp _ (hasFDerivAt_pi.mpr fun j ↦
      ((o.hf.differentiable h20 _).hasFDerivAt).comp _ (π j).hasFDerivAt)
  rw [hfd_tot.fderiv]; ext ⟨j, r⟩
  have hπ_G : π j (orbitCollocStack o N φ_tail t) =
      o.γ (Fin.cons (collocationNode N j) φ_tail) t := by ext s; rfl
  change o.T * ((fderiv ℝ o.f (π j (orbitCollocStack o N φ_tail t)) (π j v)).ofLp r) =
    (Matrix.toEuclideanCLM (𝕜 := ℝ) (nodalVarCoeff o N φ_tail t) v).ofLp (j, r)
  rw [hπ_G]
  have hv_j : o.T • fderiv ℝ o.f (o.γ (Fin.cons (collocationNode N j) φ_tail) t) (π j v) =
      Matrix.toEuclideanCLM (𝕜 := ℝ)
        (o.varCoeff (Fin.cons (collocationNode N j) φ_tail) t) (π j v) := by
    change (o.T • fderiv ℝ o.f _) _ = _
    rw [o.toEuclideanCLM_varCoeff]
  have hv_r := congrArg (fun x : EuclideanSpace ℝ (Fin n) ↦ x.ofLp r) hv_j
  rw [WithLp.ofLp_smul, Pi.smul_apply, smul_eq_mul] at hv_r
  rw [hv_r, Matrix.ofLp_toEuclideanCLM, Matrix.ofLp_toEuclideanCLM, Matrix.mulVec, dotProduct,
    Matrix.mulVec, dotProduct, Fintype.sum_prod_type, Finset.sum_eq_single j]
  · refine Finset.sum_congr rfl fun s _ ↦ ?_
    have hs : (π j v).ofLp s = v.ofLp (j, s) := rfl
    simp [nodalVarCoeff_apply, hs]
  · intro l _ hl; simp [nodalVarCoeff_apply, Ne.symm hl]
  · intro hj; exact absurd (Finset.mem_univ j) hj

/-- Joint `C¹` regularity of `orbitCollocStack o N`. -/
theorem contDiff_orbitCollocStack {n m : ℕ} (o : QuasiperiodicTorus n (m + 1)) (N : ℕ) :
    ContDiff ℝ 1 (Function.uncurry (orbitCollocStack o N)) := by
  have h12 : (1 : WithTop ℕ∞) ≤ 2 := by decide
  refine contDiff_nodalStack
    (v := fun j φ_tail t ↦ o.γ (Fin.cons (collocationNode N j) φ_tail) t) fun j ↦ ?_
  have hpi : ContDiff ℝ 1 (fun p : (Fin m → ℝ) × ℝ ↦
      Fin.cons (α := fun _ ↦ ℝ) (collocationNode N j) p.1) :=
    contDiff_pi.mpr fun idx ↦ by
      rcases Fin.eq_zero_or_eq_succ idx with rfl | ⟨i, rfl⟩
      · exact contDiff_const
      · exact (contDiff_apply ℝ (fun _ : Fin m ↦ ℝ) i).comp contDiff_fst
  exact (o.hγ_smooth.of_le h12).comp (hpi.prodMk contDiff_snd)

end DiscretizedOps

end Papers.arxiv_2404_13429
