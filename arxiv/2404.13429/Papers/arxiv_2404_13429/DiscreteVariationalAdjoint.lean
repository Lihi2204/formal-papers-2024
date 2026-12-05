module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Zaid Ahsan, Harry Dankowicz, Christian Kuehn, "Adjoint-Based Projections for Uncertainty
Quantification near Stochastically Perturbed Limit Cycles and Tori", arXiv:2404.13429 (v1),
https://arxiv.org/abs/2404.13429. Original paper copyright (c) 2024 the author(s), licensed under
CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements and
proofs translated and formalized in Lean 4; no endorsement by the original authors is implied. See
Papers/arxiv-2404.13429/README.md. -/

public import Papers.arxiv_2404_13429.DiscretizedOps

import Mathlib.Analysis.Calculus.Deriv.Pi
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.LinearAlgebra.Matrix.ToLinearEquiv
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Integral.Prod

/-!
# Discretized Fourier-Collocation Constraint Lagrangians (Proposition A.6 & Corollary A.7)

Formalizes the discretized Fourier-collocation constraint Lagrangians and variational stationarity
equivalences of Appendix A (`\label{prop:discrete}` and Corollary A.7, lines 1275–1325 of
`AhsanDankowiczKuehn.tex` in `arXiv:2404.13429v1`) under standard Lean axioms.

## Source correspondence
- `arXiv:2404.13429v1`, Appendix A (lines 1275–1325): Proposition A.6 (`\label{prop:discrete}`)
  and Corollary A.7.

-/

public section

open Filter Set MeasureTheory intervalIntegral ContinuousLinearMap
open scoped Matrix Matrix.Norms.Operator Kronecker RealInnerProductSpace Topology ContDiff

namespace Papers.arxiv_2404_13429

section DiscreteAdjoint

/-- Discretized Fourier-collocation constraint Lagrangian `(1302)–(1303)` of Proposition A.6. -/
noncomputable def discretizedConstraintLagrangian {n m : ℕ} (o : QuasiperiodicTorus n (m + 1))
    (N : ℕ) (obj_d : ℝ → (Fin (m + 1) → ℝ) → ℝ)
    (h : Fin (m + 2) → EuclideanSpace ℝ (Fin n) → ℝ)
    (M : (Fin m → ℝ) → ℝ → EuclideanSpace ℝ (Fin (2 * N + 1) × Fin n))
    (w : (Fin m → ℝ) → EuclideanSpace ℝ (Fin (2 * N + 1) × Fin n)) (κ : Fin (m + 2) → ℝ)
    (Ξ : (Fin m → ℝ) → ℝ → EuclideanSpace ℝ (Fin (2 * N + 1) × Fin n))
    (S : ℝ) (ϱ : Fin (m + 1) → ℝ) : ℝ :=
  obj_d S ϱ +
    torusIntegral (fun φ_tail ↦ ∫ t in (0 : ℝ)..1,
      ⟪M φ_tail t, deriv (Ξ φ_tail) t - S • nodalStack N n (fun j ↦
        o.f (WithLp.toLp 2 (fun r ↦ (Ξ φ_tail t).ofLp (j, r))))⟫) +
    torusIntegral (fun φ_tail ↦ ⟪w φ_tail,
      WithLp.toLp 2 ((((fourierRotMat N (ϱ 0) * fourierMat N) ⊗ₖ
          (1 : Matrix (Fin n) (Fin n) ℝ)) *ᵥ (Ξ (φ_tail + Fin.tail ϱ) 0).ofLp) -
        (((fourierMat N) ⊗ₖ (1 : Matrix (Fin n) (Fin n) ℝ)) *ᵥ (Ξ φ_tail 1).ofLp))⟫) +
    ∑ c : Fin (m + 2), κ c * h c (WithLp.toLp 2 (fun r ↦ (Ξ 0 0).ofLp (0, r)))

/-- Explicit definition of `discretizedConstraintLagrangian`. -/
theorem discretizedConstraintLagrangian_def {n m : ℕ} (o : QuasiperiodicTorus n (m + 1))
    (N : ℕ) (obj_d : ℝ → (Fin (m + 1) → ℝ) → ℝ)
    (h : Fin (m + 2) → EuclideanSpace ℝ (Fin n) → ℝ)
    (M : (Fin m → ℝ) → ℝ → EuclideanSpace ℝ (Fin (2 * N + 1) × Fin n))
    (w : (Fin m → ℝ) → EuclideanSpace ℝ (Fin (2 * N + 1) × Fin n)) (κ : Fin (m + 2) → ℝ)
    (Ξ : (Fin m → ℝ) → ℝ → EuclideanSpace ℝ (Fin (2 * N + 1) × Fin n))
    (S : ℝ) (ϱ : Fin (m + 1) → ℝ) :
    discretizedConstraintLagrangian o N obj_d h M w κ Ξ S ϱ =
      obj_d S ϱ +
        torusIntegral (fun φ_tail ↦ ∫ t in (0 : ℝ)..1,
          ⟪M φ_tail t, deriv (Ξ φ_tail) t - S • nodalStack N n (fun j ↦
            o.f (WithLp.toLp 2 (fun r ↦ (Ξ φ_tail t).ofLp (j, r))))⟫) +
        torusIntegral (fun φ_tail ↦ ⟪w φ_tail,
          WithLp.toLp 2 ((((fourierRotMat N (ϱ 0) * fourierMat N) ⊗ₖ
              (1 : Matrix (Fin n) (Fin n) ℝ)) *ᵥ (Ξ (φ_tail + Fin.tail ϱ) 0).ofLp) -
            (((fourierMat N) ⊗ₖ (1 : Matrix (Fin n) (Fin n) ℝ)) *ᵥ (Ξ φ_tail 1).ofLp))⟫) +
        ∑ c : Fin (m + 2), κ c * h c (WithLp.toLp 2 (fun r ↦ (Ξ 0 0).ofLp (0, r))) := by
  rfl

/-- Discretized time-adjoint Lagrangian with `obj_d S ϱ = (2N + 1) * Real.log S` (`(1302)`). -/
noncomputable def discretizedTimeLagrangian {n m : ℕ} (o : QuasiperiodicTorus n (m + 1)) (N : ℕ)
    (h : Fin (m + 2) → EuclideanSpace ℝ (Fin n) → ℝ)
    (M : (Fin m → ℝ) → ℝ → EuclideanSpace ℝ (Fin (2 * N + 1) × Fin n))
    (w : (Fin m → ℝ) → EuclideanSpace ℝ (Fin (2 * N + 1) × Fin n)) (κ : Fin (m + 2) → ℝ)
    (Ξ : (Fin m → ℝ) → ℝ → EuclideanSpace ℝ (Fin (2 * N + 1) × Fin n))
    (S : ℝ) (ϱ : Fin (m + 1) → ℝ) : ℝ :=
  discretizedConstraintLagrangian o N (fun S _ ↦ (2 * N + 1 : ℝ) * Real.log S) h M w κ Ξ S ϱ

/-- Explicit definition of `discretizedTimeLagrangian`. -/
theorem discretizedTimeLagrangian_def {n m : ℕ} (o : QuasiperiodicTorus n (m + 1)) (N : ℕ)
    (h : Fin (m + 2) → EuclideanSpace ℝ (Fin n) → ℝ)
    (M : (Fin m → ℝ) → ℝ → EuclideanSpace ℝ (Fin (2 * N + 1) × Fin n))
    (w : (Fin m → ℝ) → EuclideanSpace ℝ (Fin (2 * N + 1) × Fin n)) (κ : Fin (m + 2) → ℝ)
    (Ξ : (Fin m → ℝ) → ℝ → EuclideanSpace ℝ (Fin (2 * N + 1) × Fin n))
    (S : ℝ) (ϱ : Fin (m + 1) → ℝ) :
    discretizedTimeLagrangian o N h M w κ Ξ S ϱ =
      discretizedConstraintLagrangian o N (fun S _ ↦ (2 * N + 1 : ℝ) * Real.log S)
        h M w κ Ξ S ϱ := by
  rfl

/-- Discretized phase-adjoint Lagrangian with `obj_d S ϱ = -(2N + 1) * ϱ idx` (Cor. A.7). -/
noncomputable def discretizedPhaseLagrangian {n m : ℕ} (o : QuasiperiodicTorus n (m + 1)) (N : ℕ)
    (idx : Fin (m + 1)) (h : Fin (m + 2) → EuclideanSpace ℝ (Fin n) → ℝ)
    (M : (Fin m → ℝ) → ℝ → EuclideanSpace ℝ (Fin (2 * N + 1) × Fin n))
    (w : (Fin m → ℝ) → EuclideanSpace ℝ (Fin (2 * N + 1) × Fin n)) (κ : Fin (m + 2) → ℝ)
    (Ξ : (Fin m → ℝ) → ℝ → EuclideanSpace ℝ (Fin (2 * N + 1) × Fin n))
    (S : ℝ) (ϱ : Fin (m + 1) → ℝ) : ℝ :=
  discretizedConstraintLagrangian o N (fun _ ϱ ↦ -(2 * N + 1 : ℝ) * ϱ idx) h M w κ Ξ S ϱ

/-- Explicit definition of `discretizedPhaseLagrangian`. -/
theorem discretizedPhaseLagrangian_def {n m : ℕ} (o : QuasiperiodicTorus n (m + 1)) (N : ℕ)
    (idx : Fin (m + 1)) (h : Fin (m + 2) → EuclideanSpace ℝ (Fin n) → ℝ)
    (M : (Fin m → ℝ) → ℝ → EuclideanSpace ℝ (Fin (2 * N + 1) × Fin n))
    (w : (Fin m → ℝ) → EuclideanSpace ℝ (Fin (2 * N + 1) × Fin n)) (κ : Fin (m + 2) → ℝ)
    (Ξ : (Fin m → ℝ) → ℝ → EuclideanSpace ℝ (Fin (2 * N + 1) × Fin n))
    (S : ℝ) (ϱ : Fin (m + 1) → ℝ) :
    discretizedPhaseLagrangian o N idx h M w κ Ξ S ϱ =
      discretizedConstraintLagrangian o N (fun _ ϱ ↦ -(2 * N + 1 : ℝ) * ϱ idx)
        h M w κ Ξ S ϱ := by
  rfl

/-- Directional Gateaux stationarity of `discretizedConstraintLagrangian` at
`(orbitCollocStack o N, o.T, o.ρ)`. -/
def IsDiscretizedLagrangianStationary {n m : ℕ} (o : QuasiperiodicTorus n (m + 1)) (N : ℕ)
    (obj_d : ℝ → (Fin (m + 1) → ℝ) → ℝ)
    (h : Fin (m + 2) → EuclideanSpace ℝ (Fin n) → ℝ)
    (M : (Fin m → ℝ) → ℝ → EuclideanSpace ℝ (Fin (2 * N + 1) × Fin n))
    (w : (Fin m → ℝ) → EuclideanSpace ℝ (Fin (2 * N + 1) × Fin n)) (κ : Fin (m + 2) → ℝ) : Prop :=
  ∀ (δΞ : (Fin m → ℝ) → ℝ → EuclideanSpace ℝ (Fin (2 * N + 1) × Fin n))
    (δS : ℝ) (δϱ : Fin (m + 1) → ℝ),
    ContDiff ℝ 1 (Function.uncurry δΞ) → (∀ t, IsZPeriodic (fun φ_tail ↦ δΞ φ_tail t)) →
    HasDerivAt (fun ε : ℝ ↦ discretizedConstraintLagrangian o N obj_d h M w κ
      (fun φ_tail t ↦ orbitCollocStack o N φ_tail t + ε • δΞ φ_tail t)
      (o.T + ε * δS) (o.ρ + ε • δϱ)) 0 0

/-- Explicit definition of `IsDiscretizedLagrangianStationary`. -/
theorem isDiscretizedLagrangianStationary_def {n m : ℕ} (o : QuasiperiodicTorus n (m + 1))
    (N : ℕ) (obj_d : ℝ → (Fin (m + 1) → ℝ) → ℝ)
    (h : Fin (m + 2) → EuclideanSpace ℝ (Fin n) → ℝ)
    (M : (Fin m → ℝ) → ℝ → EuclideanSpace ℝ (Fin (2 * N + 1) × Fin n))
    (w : (Fin m → ℝ) → EuclideanSpace ℝ (Fin (2 * N + 1) × Fin n)) (κ : Fin (m + 2) → ℝ) :
    IsDiscretizedLagrangianStationary o N obj_d h M w κ ↔
      ∀ (δΞ : (Fin m → ℝ) → ℝ → EuclideanSpace ℝ (Fin (2 * N + 1) × Fin n))
        (δS : ℝ) (δϱ : Fin (m + 1) → ℝ),
        ContDiff ℝ 1 (Function.uncurry δΞ) → (∀ t, IsZPeriodic (fun φ_tail ↦ δΞ φ_tail t)) →
        HasDerivAt (fun ε : ℝ ↦ discretizedConstraintLagrangian o N obj_d h M w κ
          (fun φ_tail t ↦ orbitCollocStack o N φ_tail t + ε • δΞ φ_tail t)
          (o.T + ε * δS) (o.ρ + ε • δϱ)) 0 0 := by
  rfl

private noncomputable def prodMatPiCLE (a b : ℕ) :
    Matrix (Fin a × Fin b) (Fin a × Fin b) ℝ ≃L[ℝ] ((Fin a × Fin b) → (Fin a × Fin b) → ℝ) :=
  LinearEquiv.toContinuousLinearEquiv
    { toFun := fun M i j ↦ M i j, invFun := Matrix.of,
      map_add' := fun _ _ ↦ rfl, map_smul' := fun _ _ ↦ rfl,
      left_inv := fun _ ↦ rfl, right_inv := fun _ ↦ rfl }

private noncomputable def prodToEuclideanCLE (a b : ℕ) :
    Matrix (Fin a × Fin b) (Fin a × Fin b) ℝ ≃L[ℝ]
      (EuclideanSpace ℝ (Fin a × Fin b) →L[ℝ] EuclideanSpace ℝ (Fin a × Fin b)) :=
  (Matrix.toEuclideanCLM (n := Fin a × Fin b)
    (𝕜 := ℝ)).toAlgEquiv.toLinearEquiv.toContinuousLinearEquiv

private noncomputable def discRMat (N n : ℕ) (r : ℝ) :
    Matrix (Fin (2 * N + 1) × Fin n) (Fin (2 * N + 1) × Fin n) ℝ :=
  (fourierRotMat N r * fourierMat N) ⊗ₖ (1 : Matrix (Fin n) (Fin n) ℝ)

private noncomputable def discRdMat (N n : ℕ) (r : ℝ) :
    Matrix (Fin (2 * N + 1) × Fin n) (Fin (2 * N + 1) × Fin n) ℝ :=
  (fourierRotMat N r * fourierDiffMat N * fourierMat N) ⊗ₖ (1 : Matrix (Fin n) (Fin n) ℝ)

private lemma continuous_rotKron {N n : ℕ} : Continuous (discRMat N n) :=
  (prodMatPiCLE (2 * N + 1) n).symm.continuous.comp
    (continuous_pi fun ⟨j, _r⟩ ↦ continuous_pi fun ⟨_l, _s⟩ ↦
      (continuous_finset_sum_fn Finset.univ fun (k : Fin (2 * N + 1)) _ ↦
        (continuous_iff_continuousAt.mpr fun z ↦
          (hasDerivAt_fourierRotMat_apply N z j k).continuousAt).mul continuous_const).mul
        continuous_const)

private lemma continuous_rotDiffKron {N n : ℕ} : Continuous (discRdMat N n) :=
  (prodMatPiCLE (2 * N + 1) n).symm.continuous.comp
    (continuous_pi fun ⟨j, _r⟩ ↦ continuous_pi fun ⟨_l, _s⟩ ↦
      (continuous_finset_sum_fn Finset.univ fun (_m₁ : Fin (2 * N + 1)) _ ↦
        (continuous_finset_sum_fn Finset.univ fun (k : Fin (2 * N + 1)) _ ↦
          (continuous_iff_continuousAt.mpr fun z ↦
            (hasDerivAt_fourierRotMat_apply N z j k).continuousAt).mul continuous_const).mul
          continuous_const).mul continuous_const)

private lemma hasDerivAt_discRMat_clm (N n : ℕ) (ρ₀ dρ₀ ε : ℝ) :
    HasDerivAt
      (fun r ↦ Matrix.toEuclideanCLM (𝕜 := ℝ) (discRMat N n (ρ₀ + r * dρ₀)))
      (Matrix.toEuclideanCLM (𝕜 := ℝ) (dρ₀ • discRdMat N n (ρ₀ + ε * dρ₀))) ε := by
  have hr_lin : HasDerivAt (fun r : ℝ ↦ ρ₀ + r * dρ₀) dρ₀ ε := by
    simpa using ((hasDerivAt_id ε).mul_const dρ₀).const_add ρ₀
  have hpi : HasDerivAt (fun r ↦ prodMatPiCLE (2 * N + 1) n (discRMat N n (ρ₀ + r * dρ₀)))
      (prodMatPiCLE (2 * N + 1) n (dρ₀ • discRdMat N n (ρ₀ + ε * dρ₀))) ε :=
    hasDerivAt_pi.mpr fun ⟨j, r⟩ ↦ hasDerivAt_pi.mpr fun ⟨l, s⟩ ↦ by
      change HasDerivAt (fun x ↦ (∑ k, fourierRotMat N (ρ₀ + x * dρ₀) j k * fourierMat N k l) *
          (1 : Matrix (Fin n) (Fin n) ℝ) r s)
        (dρ₀ * ((∑ m₁, (∑ k, fourierRotMat N (ρ₀ + ε * dρ₀) j k * fourierDiffMat N k m₁) *
          fourierMat N m₁ l) * (1 : Matrix (Fin n) (Fin n) ℝ) r s)) ε
      refine ((HasDerivAt.fun_sum fun k _ ↦
        ((hasDerivAt_fourierRotMat_apply N (ρ₀ + ε * dρ₀) j k).comp ε hr_lin).mul_const
          (fourierMat N k l)).mul_const _).congr_deriv ?_
      simp_rw [Matrix.mul_apply, Finset.sum_mul, Finset.mul_sum]
      exact Finset.sum_congr rfl fun k _ ↦ Finset.sum_congr rfl fun m₁ _ ↦ by ring
  exact (prodToEuclideanCLE (2 * N + 1) n).hasFDerivAt.comp_hasDerivAt ε
    ((prodMatPiCLE (2 * N + 1) n).symm.hasFDerivAt.comp_hasDerivAt ε hpi)

private lemma fderiv_orbitCollocStack_zero_single {n m N : ℕ}
    (o : QuasiperiodicTorus n (m + 1)) (ψ : Fin m → ℝ) (i : Fin m) :
    fderiv ℝ (fun p ↦ orbitCollocStack o N p 0) ψ (Pi.single i (1 : ℝ)) =
      nodalStack N n (fun j ↦ o.derivPhase i.succ (Fin.cons (collocationNode N j) ψ) 0) := by
  have h12 : (1 : WithTop ℕ∞) ≤ 2 := by decide
  have hG0_sm : ContDiff ℝ 1 (fun p ↦ orbitCollocStack o N p 0) :=
    (contDiff_orbitCollocStack o N).comp (contDiff_id.prodMk contDiff_const)
  have hlin : HasDerivAt (fun r : ℝ ↦ ψ + r • Pi.single i (1 : ℝ)) (Pi.single i (1 : ℝ)) 0 := by
    simpa using ((hasDerivAt_id (0 : ℝ)).smul_const (Pi.single i (1 : ℝ))).const_add ψ
  have hfd : HasFDerivAt (fun p ↦ orbitCollocStack o N p 0)
      (fderiv ℝ (fun p ↦ orbitCollocStack o N p 0) ψ)
      (ψ + (0 : ℝ) • Pi.single i (1 : ℝ)) := by
    simpa using (hG0_sm.differentiable one_ne_zero ψ).hasFDerivAt
  have hd1 := hfd.comp_hasDerivAt 0 hlin
  have hd2 : HasDerivAt (fun r : ℝ ↦ orbitCollocStack o N (ψ + r • Pi.single i (1 : ℝ)) 0)
      (nodalStack N n (fun j ↦ o.derivPhase i.succ (Fin.cons (collocationNode N j) ψ) 0)) 0 := by
    simp_rw [orbitCollocStack_def]
    refine hasDerivAt_nodalStack
      (v' := fun j _ ↦ o.derivPhase i.succ (Fin.cons (collocationNode N j) ψ) 0) fun j ↦ ?_
    have hmap : HasDerivAt (fun r : ℝ ↦
          Fin.cons (α := fun _ ↦ ℝ) (collocationNode N j) (ψ + r • Pi.single i (1 : ℝ)))
        (Pi.single i.succ (1 : ℝ)) 0 := hasDerivAt_pi.mpr fun idx ↦ by
      rcases Fin.eq_zero_or_eq_succ idx with rfl | ⟨l, rfl⟩
      · simpa using hasDerivAt_const (0 : ℝ) (collocationNode N j)
      · by_cases hli : l = i
        · subst hli
          simpa using ((hasDerivAt_id (0 : ℝ)).mul_const (1 : ℝ)).const_add (ψ l)
        · simpa [hli] using hasDerivAt_const (0 : ℝ) (ψ l)
    have hslice :=
      (o.hγ_smooth.of_le h12).comp (contDiff_id.prodMk (contDiff_const (c := (0 : ℝ))))
    refine ((hslice.differentiable one_ne_zero _).hasFDerivAt.comp_hasDerivAt 0
      hmap).congr_deriv ?_
    change (fderiv ℝ (fun x ↦ o.γ x 0)
      (Fin.cons (collocationNode N j) (ψ + (0 : ℝ) • Pi.single i 1))) (Pi.single i.succ 1) = _
    simp only [zero_smul, add_zero, o.derivPhase_def]
  exact hd1.unique hd2

private lemma continuous_discretizedBdryIntegrand {n m N : ℕ}
    (o : QuasiperiodicTorus n (m + 1))
    {w : (Fin m → ℝ) → EuclideanSpace ℝ (Fin (2 * N + 1) × Fin n)} (hw_cont : Continuous w)
    {δΞ : (Fin m → ℝ) → ℝ → EuclideanSpace ℝ (Fin (2 * N + 1) × Fin n)}
    (hδΞ : ContDiff ℝ 1 (Function.uncurry δΞ)) (δϱ : Fin (m + 1) → ℝ) :
    Continuous (fun q : ℝ × (Fin m → ℝ) ↦
      ⟪w q.2, Matrix.toEuclideanCLM (𝕜 := ℝ) (discRMat N n (o.ρ 0 + q.1 * δϱ 0))
          (orbitCollocStack o N (q.2 + (Fin.tail o.ρ + q.1 • Fin.tail δϱ)) 0 +
            q.1 • δΞ (q.2 + (Fin.tail o.ρ + q.1 • Fin.tail δϱ)) 0) -
        Matrix.toEuclideanCLM (𝕜 := ℝ) ((fourierMat N) ⊗ₖ (1 : Matrix (Fin n) (Fin n) ℝ))
          (orbitCollocStack o N q.2 1 + q.1 • δΞ q.2 1)⟫) := by
  have hG0 : ContDiff ℝ 1 (fun ψ ↦ orbitCollocStack o N ψ 0) :=
    (contDiff_orbitCollocStack o N).comp (contDiff_id.prodMk contDiff_const)
  have hD0 : ContDiff ℝ 1 (fun ψ ↦ δΞ ψ 0) := hδΞ.comp (contDiff_id.prodMk contDiff_const)
  have hsh : Continuous (fun q : ℝ × (Fin m → ℝ) ↦ q.2 + (Fin.tail o.ρ + q.1 • Fin.tail δϱ)) :=
    continuous_snd.add (continuous_const.add (continuous_fst.smul continuous_const))
  have hr_cont : Continuous (fun q : ℝ × (Fin m → ℝ) ↦ o.ρ 0 + q.1 * δϱ 0) :=
    continuous_const.add (continuous_fst.mul continuous_const)
  have hR_clm : Continuous (fun r ↦ Matrix.toEuclideanCLM (𝕜 := ℝ) (discRMat N n r)) :=
    (prodToEuclideanCLE (2 * N + 1) n).continuous.comp continuous_rotKron
  refine continuous_inner.comp ((hw_cont.comp continuous_snd).prodMk ?_)
  refine ((hR_clm.comp hr_cont).clm_apply ((hG0.continuous.comp hsh).add
    (continuous_fst.smul (hD0.continuous.comp hsh)))).sub ?_
  exact continuous_const.clm_apply (((contDiff_orbitCollocStack o N).continuous.comp
    (continuous_snd.prodMk continuous_const)).add (continuous_fst.smul
    (hδΞ.continuous.comp (continuous_snd.prodMk continuous_const))))

private lemma continuous_discretizedBdryDeriv {n m N : ℕ}
    (o : QuasiperiodicTorus n (m + 1))
    {w : (Fin m → ℝ) → EuclideanSpace ℝ (Fin (2 * N + 1) × Fin n)} (hw_cont : Continuous w)
    {δΞ : (Fin m → ℝ) → ℝ → EuclideanSpace ℝ (Fin (2 * N + 1) × Fin n)}
    (hδΞ : ContDiff ℝ 1 (Function.uncurry δΞ)) (δϱ : Fin (m + 1) → ℝ) :
    Continuous (fun q : ℝ × (Fin m → ℝ) ↦
      ⟪w q.2, (Matrix.toEuclideanCLM (𝕜 := ℝ) (δϱ 0 • discRdMat N n (o.ρ 0 + q.1 * δϱ 0))
          (orbitCollocStack o N (q.2 + (Fin.tail o.ρ + q.1 • Fin.tail δϱ)) 0 +
            q.1 • δΞ (q.2 + (Fin.tail o.ρ + q.1 • Fin.tail δϱ)) 0) +
        Matrix.toEuclideanCLM (𝕜 := ℝ) (discRMat N n (o.ρ 0 + q.1 * δϱ 0))
          (fderiv ℝ (fun ψ ↦ orbitCollocStack o N ψ 0)
              (q.2 + (Fin.tail o.ρ + q.1 • Fin.tail δϱ)) (Fin.tail δϱ) +
            (δΞ (q.2 + (Fin.tail o.ρ + q.1 • Fin.tail δϱ)) 0 +
              q.1 • fderiv ℝ (fun ψ ↦ δΞ ψ 0)
                (q.2 + (Fin.tail o.ρ + q.1 • Fin.tail δϱ)) (Fin.tail δϱ)))) -
        Matrix.toEuclideanCLM (𝕜 := ℝ) ((fourierMat N) ⊗ₖ (1 : Matrix (Fin n) (Fin n) ℝ))
          (δΞ q.2 1)⟫) := by
  have hG0 : ContDiff ℝ 1 (fun ψ ↦ orbitCollocStack o N ψ 0) :=
    (contDiff_orbitCollocStack o N).comp (contDiff_id.prodMk contDiff_const)
  have hD0 : ContDiff ℝ 1 (fun ψ ↦ δΞ ψ 0) := hδΞ.comp (contDiff_id.prodMk contDiff_const)
  have hsh : Continuous (fun q : ℝ × (Fin m → ℝ) ↦ q.2 + (Fin.tail o.ρ + q.1 • Fin.tail δϱ)) :=
    continuous_snd.add (continuous_const.add (continuous_fst.smul continuous_const))
  have hr_cont : Continuous (fun q : ℝ × (Fin m → ℝ) ↦ o.ρ 0 + q.1 * δϱ 0) :=
    continuous_const.add (continuous_fst.mul continuous_const)
  have hR_clm : Continuous (fun r ↦ Matrix.toEuclideanCLM (𝕜 := ℝ) (discRMat N n r)) :=
    (prodToEuclideanCLE (2 * N + 1) n).continuous.comp continuous_rotKron
  have hRd_clm : Continuous (fun r ↦ Matrix.toEuclideanCLM (𝕜 := ℝ) (discRdMat N n r)) :=
    (prodToEuclideanCLE (2 * N + 1) n).continuous.comp continuous_rotDiffKron
  refine continuous_inner.comp ((hw_cont.comp continuous_snd).prodMk ?_)
  have ht1 : Continuous (fun q : ℝ × (Fin m → ℝ) ↦
      Matrix.toEuclideanCLM (𝕜 := ℝ) (δϱ 0 • discRdMat N n (o.ρ 0 + q.1 * δϱ 0))
        (orbitCollocStack o N (q.2 + (Fin.tail o.ρ + q.1 • Fin.tail δϱ)) 0 +
          q.1 • δΞ (q.2 + (Fin.tail o.ρ + q.1 • Fin.tail δϱ)) 0)) := by
    have hsm : Continuous (fun r ↦ Matrix.toEuclideanCLM (𝕜 := ℝ) (δϱ 0 • discRdMat N n r)) := by
      have heq : (fun r ↦ Matrix.toEuclideanCLM (𝕜 := ℝ) (δϱ 0 • discRdMat N n r)) =
          fun r ↦ δϱ 0 • Matrix.toEuclideanCLM (𝕜 := ℝ) (discRdMat N n r) := funext fun r ↦ by
        rw [map_smul]
      rw [heq]
      exact (continuous_const (y := δϱ 0)).smul hRd_clm
    exact (hsm.comp hr_cont).clm_apply
      ((hG0.continuous.comp hsh).add (continuous_fst.smul (hD0.continuous.comp hsh)))
  have ht2 : Continuous (fun q : ℝ × (Fin m → ℝ) ↦
      Matrix.toEuclideanCLM (𝕜 := ℝ) (discRMat N n (o.ρ 0 + q.1 * δϱ 0))
        (fderiv ℝ (fun ψ ↦ orbitCollocStack o N ψ 0)
            (q.2 + (Fin.tail o.ρ + q.1 • Fin.tail δϱ)) (Fin.tail δϱ) +
          (δΞ (q.2 + (Fin.tail o.ρ + q.1 • Fin.tail δϱ)) 0 +
            q.1 • fderiv ℝ (fun ψ ↦ δΞ ψ 0)
              (q.2 + (Fin.tail o.ρ + q.1 • Fin.tail δϱ)) (Fin.tail δϱ)))) :=
    (hR_clm.comp hr_cont).clm_apply
      ((((hG0.continuous_fderiv one_ne_zero).comp hsh).clm_apply continuous_const).add
        ((hD0.continuous.comp hsh).add (continuous_fst.smul
          (((hD0.continuous_fderiv one_ne_zero).comp hsh).clm_apply continuous_const))))
  exact (ht1.add ht2).sub (continuous_const.clm_apply
    (hδΞ.continuous.comp (continuous_snd.prodMk continuous_const)))

private lemma hasDerivAt_discretizedBdry {n m : ℕ} (o : QuasiperiodicTorus n (m + 1)) (N : ℕ)
    {w : (Fin m → ℝ) → EuclideanSpace ℝ (Fin (2 * N + 1) × Fin n)} (hw_cont : Continuous w)
    {δΞ : (Fin m → ℝ) → ℝ → EuclideanSpace ℝ (Fin (2 * N + 1) × Fin n)}
    (hδΞ : ContDiff ℝ 1 (Function.uncurry δΞ)) (δϱ : Fin (m + 1) → ℝ) :
    HasDerivAt (fun ε : ℝ ↦ torusIntegral (fun φ_tail ↦ ⟪w φ_tail,
      Matrix.toEuclideanCLM (𝕜 := ℝ) (discRMat N n (o.ρ 0 + ε * δϱ 0))
        (orbitCollocStack o N (φ_tail + (Fin.tail o.ρ + ε • Fin.tail δϱ)) 0 +
          ε • δΞ (φ_tail + (Fin.tail o.ρ + ε • Fin.tail δϱ)) 0) -
      Matrix.toEuclideanCLM (𝕜 := ℝ) ((fourierMat N) ⊗ₖ (1 : Matrix (Fin n) (Fin n) ℝ))
        (orbitCollocStack o N φ_tail 1 + ε • δΞ φ_tail 1)⟫))
      (torusIntegral (fun φ_tail ↦ ⟪w φ_tail,
        Matrix.toEuclideanCLM (𝕜 := ℝ) (discRMat N n (o.ρ 0))
          (δΞ (φ_tail + Fin.tail o.ρ) 0) -
        Matrix.toEuclideanCLM (𝕜 := ℝ) ((fourierMat N) ⊗ₖ (1 : Matrix (Fin n) (Fin n) ℝ))
          (δΞ φ_tail 1)⟫) +
        δϱ 0 * torusIntegral (fun φ_tail ↦ ⟪w φ_tail,
          Matrix.toEuclideanCLM (𝕜 := ℝ) (discRdMat N n (o.ρ 0))
            (orbitCollocStack o N (φ_tail + Fin.tail o.ρ) 0)⟫) +
        ∑ i : Fin m, δϱ i.succ * torusIntegral (fun φ_tail ↦ ⟪w φ_tail,
          Matrix.toEuclideanCLM (𝕜 := ℝ) (discRMat N n (o.ρ 0))
            (nodalStack N n (fun j ↦ o.derivPhase i.succ
              (Fin.cons (collocationNode N j) (φ_tail + Fin.tail o.ρ)) 0))⟫)) 0 := by
  let G0 : (Fin m → ℝ) → EuclideanSpace ℝ (Fin (2 * N + 1) × Fin n) :=
    fun ψ ↦ orbitCollocStack o N ψ 0
  let D0 : (Fin m → ℝ) → EuclideanSpace ℝ (Fin (2 * N + 1) × Fin n) := fun ψ ↦ δΞ ψ 0
  have hG0_sm : ContDiff ℝ 1 G0 :=
    (contDiff_orbitCollocStack o N).comp (contDiff_id.prodMk contDiff_const)
  have hD0_sm : ContDiff ℝ 1 D0 := hδΞ.comp (contDiff_id.prodMk contDiff_const)
  let B : ℝ × (Fin m → ℝ) → ℝ := fun q ↦
    ⟪w q.2, Matrix.toEuclideanCLM (𝕜 := ℝ) (discRMat N n (o.ρ 0 + q.1 * δϱ 0))
        (G0 (q.2 + (Fin.tail o.ρ + q.1 • Fin.tail δϱ)) +
          q.1 • D0 (q.2 + (Fin.tail o.ρ + q.1 • Fin.tail δϱ))) -
      Matrix.toEuclideanCLM (𝕜 := ℝ) ((fourierMat N) ⊗ₖ (1 : Matrix (Fin n) (Fin n) ℝ))
        (orbitCollocStack o N q.2 1 + q.1 • δΞ q.2 1)⟫
  let B' : ℝ × (Fin m → ℝ) → ℝ := fun q ↦
    ⟪w q.2, (Matrix.toEuclideanCLM (𝕜 := ℝ) (δϱ 0 • discRdMat N n (o.ρ 0 + q.1 * δϱ 0))
        (G0 (q.2 + (Fin.tail o.ρ + q.1 • Fin.tail δϱ)) +
          q.1 • D0 (q.2 + (Fin.tail o.ρ + q.1 • Fin.tail δϱ))) +
       Matrix.toEuclideanCLM (𝕜 := ℝ) (discRMat N n (o.ρ 0 + q.1 * δϱ 0))
        (fderiv ℝ G0 (q.2 + (Fin.tail o.ρ + q.1 • Fin.tail δϱ)) (Fin.tail δϱ) +
          (D0 (q.2 + (Fin.tail o.ρ + q.1 • Fin.tail δϱ)) +
            q.1 • fderiv ℝ D0 (q.2 + (Fin.tail o.ρ + q.1 • Fin.tail δϱ)) (Fin.tail δϱ)))) -
      Matrix.toEuclideanCLM (𝕜 := ℝ) ((fourierMat N) ⊗ₖ (1 : Matrix (Fin n) (Fin n) ℝ))
        (δΞ q.2 1)⟫
  have hB_cont : Continuous B := continuous_discretizedBdryIntegrand o hw_cont hδΞ δϱ
  have hB'_cont : Continuous B' := continuous_discretizedBdryDeriv o hw_cont hδΞ δϱ
  have hB_diff : ∀ ε φ_tail, HasDerivAt (fun r ↦ B (r, φ_tail)) (B' (ε, φ_tail)) ε :=
    fun ε φ_tail ↦ by
      have hp : HasDerivAt (fun r : ℝ ↦ φ_tail + (Fin.tail o.ρ + r • Fin.tail δϱ))
          (Fin.tail δϱ) ε := by
        simpa using (((hasDerivAt_id ε).smul_const (Fin.tail δϱ)).const_add
          (Fin.tail o.ρ)).const_add φ_tail
      have hD_comp : HasDerivAt (fun r ↦ D0 (φ_tail + (Fin.tail o.ρ + r • Fin.tail δϱ)))
          (fderiv ℝ D0 (φ_tail + (Fin.tail o.ρ + ε • Fin.tail δϱ)) (Fin.tail δϱ)) ε :=
        (hD0_sm.differentiable one_ne_zero _).hasFDerivAt.comp_hasDerivAt ε hp
      have harg_d := ((hG0_sm.differentiable one_ne_zero _).hasFDerivAt.comp_hasDerivAt ε hp).add
        (((hasDerivAt_id ε).smul hD_comp).congr_deriv (by
          simp only [id_eq, one_smul]; exact add_comm _ _))
      have hR_d := hasDerivAt_discRMat_clm N n (o.ρ 0) (δϱ 0) ε
      have h3 : HasDerivAt (fun r : ℝ ↦ Matrix.toEuclideanCLM (𝕜 := ℝ)
          ((fourierMat N) ⊗ₖ (1 : Matrix (Fin n) (Fin n) ℝ))
          (orbitCollocStack o N φ_tail 1 + r • δΞ φ_tail 1))
          (Matrix.toEuclideanCLM (𝕜 := ℝ) ((fourierMat N) ⊗ₖ (1 : Matrix (Fin n) (Fin n) ℝ))
            (δΞ φ_tail 1)) ε := by
        have hlin : HasDerivAt (fun r : ℝ ↦ orbitCollocStack o N φ_tail 1 + r • δΞ φ_tail 1)
            (δΞ φ_tail 1) ε := by
          simpa using ((hasDerivAt_id ε).smul_const (δΞ φ_tail 1)).const_add
            (orbitCollocStack o N φ_tail 1)
        exact ((Matrix.toEuclideanCLM (𝕜 := ℝ)
          ((fourierMat N) ⊗ₖ (1 : Matrix (Fin n) (Fin n) ℝ))).hasFDerivAt.comp_hasDerivAt
          ε hlin).congr_deriv (by simp)
      exact ((hasDerivAt_const ε (w φ_tail)).inner ℝ
        ((hR_d.clm_apply harg_d).sub h3)).congr_deriv (by simp [B'])
  refine (hasDerivAt_torusIntegral hB_cont hB'_cont hB_diff 0).congr_deriv ?_
  have hδϱ_eq : Fin.tail δϱ =
      ∑ i : Fin m, δϱ i.succ • Pi.single (M := fun _ : Fin m ↦ ℝ) i (1 : ℝ) := by
    ext j; simp [Finset.sum_apply, Pi.single_apply, Fin.tail]
  have hpt : ∀ φ_tail, B' (0, φ_tail) =
      ⟪w φ_tail, Matrix.toEuclideanCLM (𝕜 := ℝ) (discRMat N n (o.ρ 0))
          (D0 (φ_tail + Fin.tail o.ρ)) -
        Matrix.toEuclideanCLM (𝕜 := ℝ) ((fourierMat N) ⊗ₖ (1 : Matrix (Fin n) (Fin n) ℝ))
          (δΞ φ_tail 1)⟫ +
      δϱ 0 * ⟪w φ_tail,
        Matrix.toEuclideanCLM (𝕜 := ℝ) (discRdMat N n (o.ρ 0)) (G0 (φ_tail + Fin.tail o.ρ))⟫ +
      ∑ i : Fin m, δϱ i.succ * ⟪w φ_tail, Matrix.toEuclideanCLM (𝕜 := ℝ) (discRMat N n (o.ρ 0))
        (nodalStack N n (fun j ↦
          o.derivPhase i.succ (Fin.cons (collocationNode N j) (φ_tail + Fin.tail o.ρ)) 0))⟫ :=
    fun φ_tail ↦ by
      dsimp [B']; simp only [zero_mul, add_zero, zero_smul]
      rw [map_smul, smul_apply, map_add, sub_eq_add_neg,
        inner_add_right, inner_add_right, inner_add_right, real_inner_smul_right]
      have h1 : ⟪w φ_tail, Matrix.toEuclideanCLM (𝕜 := ℝ) (discRMat N n (o.ρ 0))
          (fderiv ℝ G0 (φ_tail + Fin.tail o.ρ) (Fin.tail δϱ))⟫ =
          ∑ i : Fin m, δϱ i.succ * ⟪w φ_tail, Matrix.toEuclideanCLM (𝕜 := ℝ) (discRMat N n (o.ρ 0))
            (nodalStack N n (fun j ↦ o.derivPhase i.succ
              (Fin.cons (collocationNode N j) (φ_tail + Fin.tail o.ρ)) 0))⟫ := by
        nth_rw 1 [hδϱ_eq]; rw [map_sum, map_sum, inner_sum]
        refine Finset.sum_congr rfl fun i _ ↦ ?_
        rw [map_smul, map_smul, real_inner_smul_right, fderiv_orbitCollocStack_zero_single]
      rw [h1, inner_neg_right, inner_sub_right]; ring
  simp_rw [hpt]
  have hg0 : Continuous (fun φ_tail ↦
      ⟪w φ_tail, Matrix.toEuclideanCLM (𝕜 := ℝ) (discRMat N n (o.ρ 0)) (D0 (φ_tail + Fin.tail o.ρ))
        - Matrix.toEuclideanCLM (𝕜 := ℝ) ((fourierMat N) ⊗ₖ (1 : Matrix (Fin n) (Fin n) ℝ))
          (δΞ φ_tail 1)⟫) :=
    continuous_inner.comp (hw_cont.prodMk ((continuous_const.clm_apply
      (hD0_sm.continuous.comp (continuous_id.add continuous_const))).sub
      (continuous_const.clm_apply (hδΞ.continuous.comp (continuous_id.prodMk continuous_const)))))
  have hg1 : Continuous (fun φ_tail ↦ δϱ 0 * ⟪w φ_tail,
      Matrix.toEuclideanCLM (𝕜 := ℝ) (discRdMat N n (o.ρ 0)) (G0 (φ_tail + Fin.tail o.ρ))⟫) :=
    continuous_const.mul (continuous_inner.comp (hw_cont.prodMk
      (continuous_const.clm_apply (hG0_sm.continuous.comp (continuous_id.add continuous_const)))))
  have hg01 : Continuous (fun φ_tail ↦
      ⟪w φ_tail, Matrix.toEuclideanCLM (𝕜 := ℝ) (discRMat N n (o.ρ 0)) (D0 (φ_tail + Fin.tail o.ρ))
        - Matrix.toEuclideanCLM (𝕜 := ℝ) ((fourierMat N) ⊗ₖ (1 : Matrix (Fin n) (Fin n) ℝ))
          (δΞ φ_tail 1)⟫ +
      δϱ 0 * ⟪w φ_tail,
        Matrix.toEuclideanCLM (𝕜 := ℝ) (discRdMat N n (o.ρ 0)) (G0 (φ_tail + Fin.tail o.ρ))⟫) :=
    hg0.add hg1
  have hg_i : ∀ i : Fin m, Continuous (fun φ_tail ↦ δϱ i.succ * ⟪w φ_tail,
      Matrix.toEuclideanCLM (𝕜 := ℝ) (discRMat N n (o.ρ 0)) (nodalStack N n (fun j ↦
        o.derivPhase i.succ (Fin.cons (collocationNode N j) (φ_tail + Fin.tail o.ρ)) 0))⟫) :=
    fun i ↦ continuous_const.mul (continuous_inner.comp (hw_cont.prodMk (continuous_const.clm_apply
      (continuous_nodalStack fun j ↦
        (o.contDiff_derivPhase_uncurry i.succ).continuous.comp
          ((continuous_prod_fin_cons (collocationNode N j)
            (fun φ_tail : Fin m → ℝ ↦ φ_tail + Fin.tail o.ρ)
            (continuous_id.add continuous_const)).prodMk continuous_const)))))
  rw [torusIntegral_add hg01 (continuous_finset_sum_fn Finset.univ fun i _ ↦ hg_i i),
    torusIntegral_add hg0 hg1, torusIntegral_finset_sum Finset.univ fun i _ ↦ hg_i i]
  dsimp only [D0, G0]
  congr 1
  · congr 1
    rw [show (fun φ_tail ↦ δϱ 0 * ⟪w φ_tail, Matrix.toEuclideanCLM (𝕜 := ℝ) (discRdMat N n (o.ρ 0))
        (orbitCollocStack o N (φ_tail + Fin.tail o.ρ) 0)⟫) = fun φ_tail ↦ δϱ 0 • ⟪w φ_tail,
        Matrix.toEuclideanCLM (𝕜 := ℝ) (discRdMat N n (o.ρ 0))
          (orbitCollocStack o N (φ_tail + Fin.tail o.ρ) 0)⟫ from rfl,
      torusIntegral_smul, smul_eq_mul]
  · refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [show (fun φ_tail ↦ δϱ i.succ * ⟪w φ_tail,
        Matrix.toEuclideanCLM (𝕜 := ℝ) (discRMat N n (o.ρ 0))
          (nodalStack N n (fun j ↦ o.derivPhase i.succ
            (Fin.cons (collocationNode N j) (φ_tail + Fin.tail o.ρ)) 0))⟫) =
      fun φ_tail ↦ δϱ i.succ • ⟪w φ_tail, Matrix.toEuclideanCLM (𝕜 := ℝ) (discRMat N n (o.ρ 0))
        (nodalStack N n (fun j ↦ o.derivPhase i.succ
          (Fin.cons (collocationNode N j) (φ_tail + Fin.tail o.ρ)) 0))⟫ from rfl,
      torusIntegral_smul, smul_eq_mul]

private lemma discretizedConstraintLagrangian_gateaux {n m : ℕ}
    (o : QuasiperiodicTorus n (m + 1)) (N : ℕ) {obj_d : ℝ → (Fin (m + 1) → ℝ) → ℝ} {dObj : ℝ}
    {h : Fin (m + 2) → EuclideanSpace ℝ (Fin n) → ℝ} (hh : ∀ c, ContDiff ℝ 1 (h c))
    {M : (Fin m → ℝ) → ℝ → EuclideanSpace ℝ (Fin (2 * N + 1) × Fin n)}
    (hM : ContDiff ℝ 1 (Function.uncurry M))
    {w : (Fin m → ℝ) → EuclideanSpace ℝ (Fin (2 * N + 1) × Fin n)} (hw_cont : Continuous w)
    (κ : Fin (m + 2) → ℝ)
    {δΞ : (Fin m → ℝ) → ℝ → EuclideanSpace ℝ (Fin (2 * N + 1) × Fin n)}
    (hδΞ : ContDiff ℝ 1 (Function.uncurry δΞ)) {δS : ℝ} {δϱ : Fin (m + 1) → ℝ}
    (hobj : HasDerivAt (fun ε : ℝ ↦ obj_d (o.T + ε * δS) (o.ρ + ε • δϱ)) dObj 0) :
    HasDerivAt (fun ε : ℝ ↦ discretizedConstraintLagrangian o N obj_d h M w κ
      (fun φ_tail t ↦ orbitCollocStack o N φ_tail t + ε • δΞ φ_tail t)
      (o.T + ε * δS) (o.ρ + ε • δϱ))
      (dObj - δS * torusIntegral (fun φ_tail ↦ ∫ t in (0 : ℝ)..1,
          ⟪M φ_tail t, nodalF o.f N (orbitCollocStack o N φ_tail t)⟫) +
        torusIntegral (fun φ_tail ↦ ∫ t in (0 : ℝ)..1,
          (⟪M φ_tail t, deriv (δΞ φ_tail) t⟫ -
            ⟪Matrix.toEuclideanCLM (𝕜 := ℝ) (nodalVarCoeff o N φ_tail t)ᵀ (M φ_tail t),
              δΞ φ_tail t⟫)) +
        torusIntegral (fun φ_tail ↦ ⟪w φ_tail,
          Matrix.toEuclideanCLM (𝕜 := ℝ)
            ((fourierRotMat N (o.ρ 0) * fourierMat N) ⊗ₖ (1 : Matrix (Fin n) (Fin n) ℝ))
            (δΞ (φ_tail + Fin.tail o.ρ) 0) -
          Matrix.toEuclideanCLM (𝕜 := ℝ) ((fourierMat N) ⊗ₖ (1 : Matrix (Fin n) (Fin n) ℝ))
            (δΞ φ_tail 1)⟫) +
        δϱ 0 * torusIntegral (fun φ_tail ↦ ⟪w φ_tail,
          Matrix.toEuclideanCLM (𝕜 := ℝ)
            ((fourierRotMat N (o.ρ 0) * fourierDiffMat N * fourierMat N) ⊗ₖ
              (1 : Matrix (Fin n) (Fin n) ℝ))
            (orbitCollocStack o N (φ_tail + Fin.tail o.ρ) 0)⟫) +
        ∑ i : Fin m, δϱ i.succ * torusIntegral (fun φ_tail ↦ ⟪w φ_tail,
          Matrix.toEuclideanCLM (𝕜 := ℝ)
            ((fourierRotMat N (o.ρ 0) * fourierMat N) ⊗ₖ (1 : Matrix (Fin n) (Fin n) ℝ))
            (nodalStack N n (fun j ↦ o.derivPhase i.succ
              (Fin.cons (collocationNode N j) (φ_tail + Fin.tail o.ρ)) 0))⟫) +
        ∑ c : Fin (m + 2), κ c * fderiv ℝ (h c) (o.γ 0 0)
          (WithLp.toLp 2 (fun r ↦ (δΞ 0 0).ofLp (0, r)))) 0 := by
  have hbulk := hasDerivAt_torus_bulk (contDiff_nodalF o.hf) o.T
    (contDiff_orbitCollocStack o N) hM hδΞ δS
  have hbdry := hasDerivAt_discretizedBdry o N hw_cont hδΞ δϱ
  have hx0_eq : WithLp.toLp 2 (fun r ↦ (orbitCollocStack o N 0 0).ofLp (0, r)) = o.γ 0 0 := by
    ext r
    rw [orbitCollocStack_def, nodalStack_ofLp, collocationNode_zero,
      show Fin.cons (α := fun _ ↦ ℝ) 0 (0 : Fin m → ℝ) = 0 from by
        ext idx; refine Fin.cases rfl (fun _ ↦ rfl) idx]
  have hphase_d : HasDerivAt (fun ε : ℝ ↦ ∑ c : Fin (m + 2), κ c * h c
      (WithLp.toLp 2 (fun r ↦ (orbitCollocStack o N 0 0 + ε • δΞ 0 0).ofLp (0, r))))
      (∑ c : Fin (m + 2), κ c * fderiv ℝ (h c) (o.γ 0 0)
        (WithLp.toLp 2 (fun r ↦ (δΞ 0 0).ofLp (0, r)))) 0 := by
    have hrew : (fun ε : ℝ ↦ ∑ c : Fin (m + 2), κ c * h c
          (WithLp.toLp 2 (fun r ↦ (orbitCollocStack o N 0 0 + ε • δΞ 0 0).ofLp (0, r)))) =
        fun ε ↦ ∑ c : Fin (m + 2), κ c * h c
          (o.γ 0 0 + ε • WithLp.toLp 2 (fun r ↦ (δΞ 0 0).ofLp (0, r))) :=
      funext fun ε ↦ Finset.sum_congr rfl fun c _ ↦ congrArg (fun x ↦ κ c * h c x) <| by
        rw [← hx0_eq]; ext r; rfl
    rw [hrew]; exact hasDerivAt_phaseCond_sum (o.γ 0 0) _ hh κ
  have hlag_eq : (fun ε : ℝ ↦ discretizedConstraintLagrangian o N obj_d h M w κ
        (fun φ_tail t ↦ orbitCollocStack o N φ_tail t + ε • δΞ φ_tail t)
        (o.T + ε * δS) (o.ρ + ε • δϱ)) =
      fun ε ↦ obj_d (o.T + ε * δS) (o.ρ + ε • δϱ) +
        torusIntegral (fun φ_tail ↦ ∫ t in (0 : ℝ)..1,
          ⟪M φ_tail t, deriv (fun s ↦ orbitCollocStack o N φ_tail s + ε • δΞ φ_tail s) t -
            (o.T + ε * δS) • nodalF o.f N (orbitCollocStack o N φ_tail t + ε • δΞ φ_tail t)⟫) +
        torusIntegral (fun φ_tail ↦ ⟪w φ_tail,
          Matrix.toEuclideanCLM (𝕜 := ℝ) (discRMat N n (o.ρ 0 + ε * δϱ 0))
            (orbitCollocStack o N (φ_tail + (Fin.tail o.ρ + ε • Fin.tail δϱ)) 0 +
              ε • δΞ (φ_tail + (Fin.tail o.ρ + ε • Fin.tail δϱ)) 0) -
          Matrix.toEuclideanCLM (𝕜 := ℝ) ((fourierMat N) ⊗ₖ (1 : Matrix (Fin n) (Fin n) ℝ))
            (orbitCollocStack o N φ_tail 1 + ε • δΞ φ_tail 1)⟫) +
        ∑ c : Fin (m + 2), κ c * h c
          (WithLp.toLp 2 (fun r ↦ (orbitCollocStack o N 0 0 + ε • δΞ 0 0).ofLp (0, r))) :=
    funext fun ε ↦ by
      simp only [discretizedConstraintLagrangian_def, nodalF_def, discRMat]
      congr 2
  rw [hlag_eq]
  refine (((hobj.add hbulk).add hbdry).add hphase_d).congr_deriv ?_
  have hvar_eq : ∀ φ_tail t,
      ⟪M φ_tail t, o.T • fderiv ℝ (nodalF o.f N) (orbitCollocStack o N φ_tail t) (δΞ φ_tail t)⟫ =
      ⟪Matrix.toEuclideanCLM (𝕜 := ℝ) (nodalVarCoeff o N φ_tail t)ᵀ (M φ_tail t), δΞ φ_tail t⟫ :=
    fun φ_tail t ↦ by
      rw [fderiv_nodalF, ← inner_toEuclideanCLM_transpose_of]
  change (dObj + (-δS * torusIntegral (fun φ_tail ↦ ∫ t in (0 : ℝ)..1,
      ⟪M φ_tail t, nodalF o.f N (orbitCollocStack o N φ_tail t)⟫) +
      torusIntegral (fun φ_tail ↦ ∫ t in (0 : ℝ)..1, (⟪M φ_tail t, deriv (δΞ φ_tail) t⟫ -
        ⟪M φ_tail t, o.T • fderiv ℝ (nodalF o.f N)
          (orbitCollocStack o N φ_tail t) (δΞ φ_tail t)⟫))) +
      (torusIntegral (fun φ_tail ↦ ⟪w φ_tail, Matrix.toEuclideanCLM (𝕜 := ℝ) (discRMat N n (o.ρ 0))
          (δΞ (φ_tail + Fin.tail o.ρ) 0) -
        Matrix.toEuclideanCLM (𝕜 := ℝ) ((fourierMat N) ⊗ₖ (1 : Matrix (Fin n) (Fin n) ℝ))
          (δΞ φ_tail 1)⟫) +
        δϱ 0 * torusIntegral (fun φ_tail ↦ ⟪w φ_tail,
          Matrix.toEuclideanCLM (𝕜 := ℝ) (discRdMat N n (o.ρ 0))
            (orbitCollocStack o N (φ_tail + Fin.tail o.ρ) 0)⟫) +
        ∑ i : Fin m, δϱ i.succ * torusIntegral (fun φ_tail ↦ ⟪w φ_tail,
          Matrix.toEuclideanCLM (𝕜 := ℝ) (discRMat N n (o.ρ 0))
            (nodalStack N n (fun j ↦ o.derivPhase i.succ
              (Fin.cons (collocationNode N j) (φ_tail + Fin.tail o.ρ)) 0))⟫)) +
      ∑ c : Fin (m + 2), κ c * fderiv ℝ (h c) (o.γ 0 0)
        (WithLp.toLp 2 (fun r ↦ (δΞ 0 0).ofLp (0, r)))) = _
  simp_rw [hvar_eq]; dsimp only [discRMat, discRdMat]; ring

private lemma discretized_time_norm_eq {n m N : ℕ} (o : QuasiperiodicTorus n (m + 1))
    {M : (Fin m → ℝ) → ℝ → EuclideanSpace ℝ (Fin (2 * N + 1) × Fin n)}
    (hode : ∀ φ_tail, ∀ t ∈ Set.Icc (0 : ℝ) 1,
      HasDerivAt (M φ_tail) (-(Matrix.toEuclideanCLM (𝕜 := ℝ) (nodalVarCoeff o N φ_tail t)ᵀ
        (M φ_tail t))) t) :
    torusIntegral (fun φ_tail ↦ ⟪M φ_tail 1, nodalStack N n (fun j ↦
      o.derivTime (Fin.cons (collocationNode N j) φ_tail) 1)⟫) =
      o.T * torusIntegral (fun φ_tail ↦ ∫ t in (0 : ℝ)..1,
        ⟪M φ_tail t, nodalF o.f N (orbitCollocStack o N φ_tail t)⟫) := by
  have hconst : ∀ φ_tail t, t ∈ Set.Icc (0 : ℝ) 1 →
      ⟪M φ_tail t, nodalStack N n (fun j ↦
        o.derivTime (Fin.cons (collocationNode N j) φ_tail) t)⟫ =
      ⟪M φ_tail 1, nodalStack N n (fun j ↦
        o.derivTime (Fin.cons (collocationNode N j) φ_tail) 1)⟫ := fun φ_tail t ht ↦
    eq_at_one_of_hasDerivAt_zero (g := fun s ↦ ⟪M φ_tail s, nodalStack N n (fun j ↦
      o.derivTime (Fin.cons (collocationNode N j) φ_tail) s)⟫) (fun s hs ↦ by
      have hd := hasDerivAt_nodalStack
        (v := fun j u ↦ o.derivTime (Fin.cons (collocationNode N j) φ_tail) u)
        (v' := fun j u ↦ Matrix.toEuclideanCLM (𝕜 := ℝ)
          (o.varCoeff (Fin.cons (collocationNode N j) φ_tail) u)
          (o.derivTime (Fin.cons (collocationNode N j) φ_tail) u))
        fun j ↦ by
          have hd0 := hasDerivAt_tangentVec o 0 (Fin.cons (collocationNode N j) φ_tail) s
          rw [o.tangentVec_zero] at hd0
          exact hd0.congr_of_eventuallyEq (.of_forall fun u ↦ (o.tangentVec_zero _ _).symm)
      have hclm : nodalStack N n (fun j ↦ Matrix.toEuclideanCLM (𝕜 := ℝ)
          (o.varCoeff (Fin.cons (collocationNode N j) φ_tail) s)
          (o.derivTime (Fin.cons (collocationNode N j) φ_tail) s)) =
          Matrix.toEuclideanCLM (𝕜 := ℝ) (nodalVarCoeff o N φ_tail s)
            (nodalStack N n (fun j ↦ o.derivTime (Fin.cons (collocationNode N j) φ_tail) s)) :=
        nodalVarCoeff_mulVec_stack o φ_tail s _
      refine ((hode φ_tail s hs).inner ℝ hd).congr_deriv ?_
      rw [hclm, inner_neg_left, inner_toEuclideanCLM_transpose_of]; ring) ht
  have hpt : ∀ φ_tail, ⟪M φ_tail 1, nodalStack N n (fun j ↦
      o.derivTime (Fin.cons (collocationNode N j) φ_tail) 1)⟫ =
      o.T * ∫ t in (0 : ℝ)..1, ⟪M φ_tail t, nodalF o.f N (orbitCollocStack o N φ_tail t)⟫ :=
    fun φ_tail ↦ by
      have hint1 : (∫ t in (0 : ℝ)..1, ⟪M φ_tail t, nodalStack N n (fun j ↦
          o.derivTime (Fin.cons (collocationNode N j) φ_tail) t)⟫) =
          ⟪M φ_tail 1, nodalStack N n (fun j ↦
            o.derivTime (Fin.cons (collocationNode N j) φ_tail) 1)⟫ := by
        rw [intervalIntegral.integral_congr (g := fun _ ↦ ⟪M φ_tail 1,
            nodalStack N n (fun j ↦
              o.derivTime (Fin.cons (collocationNode N j) φ_tail) 1)⟫) (fun t ht ↦ by
            rw [Set.uIcc_of_le zero_le_one] at ht; exact hconst φ_tail t ht),
          intervalIntegral.integral_const, sub_zero, one_smul]
      rw [← hint1]
      have heq_f : ∀ t, nodalStack N n (fun j ↦
          o.derivTime (Fin.cons (collocationNode N j) φ_tail) t) =
          o.T • nodalF o.f N (orbitCollocStack o N φ_tail t) := fun t ↦ by
        ext ⟨j, r⟩; simp [nodalF_def, orbitCollocStack_def, o.derivTime_eq_smul_f]
      simp_rw [heq_f, real_inner_smul_right, intervalIntegral.integral_const_mul]
  simp_rw [hpt]; exact torusIntegral_smul o.T _

private lemma discretized_bdry_shift {n m N : ℕ} (ρ : Fin (m + 1) → ℝ)
    {w : (Fin m → ℝ) → EuclideanSpace ℝ (Fin (2 * N + 1) × Fin n)}
    (hw_cont : Continuous w) (hw_per : IsZPeriodic w)
    {δΞ : (Fin m → ℝ) → ℝ → EuclideanSpace ℝ (Fin (2 * N + 1) × Fin n)}
    (hδΞ : ContDiff ℝ 1 (Function.uncurry δΞ)) (hδΞ_per : ∀ t, IsZPeriodic (fun φ ↦ δΞ φ t)) :
    torusIntegral (fun φ_tail ↦ ⟪w φ_tail,
      Matrix.toEuclideanCLM (𝕜 := ℝ)
        ((fourierRotMat N (ρ 0) * fourierMat N) ⊗ₖ (1 : Matrix (Fin n) (Fin n) ℝ))
        (δΞ (φ_tail + Fin.tail ρ) 0) -
      Matrix.toEuclideanCLM (𝕜 := ℝ) ((fourierMat N) ⊗ₖ (1 : Matrix (Fin n) (Fin n) ℝ))
        (δΞ φ_tail 1)⟫) =
    torusIntegral (fun φ_tail ↦ ⟪Matrix.toEuclideanCLM (𝕜 := ℝ)
      ((fourierRotMat N (ρ 0) * fourierMat N) ⊗ₖ (1 : Matrix (Fin n) (Fin n) ℝ))ᵀ
        (w (φ_tail - Fin.tail ρ)), δΞ φ_tail 0⟫) -
    torusIntegral (fun φ_tail ↦ ⟪Matrix.toEuclideanCLM (𝕜 := ℝ)
      ((fourierMat N) ⊗ₖ (1 : Matrix (Fin n) (Fin n) ℝ))ᵀ (w φ_tail), δΞ φ_tail 1⟫) := by
  let FMat := (fourierMat N) ⊗ₖ (1 : Matrix (Fin n) (Fin n) ℝ)
  let RMat := (fourierRotMat N (ρ 0) * fourierMat N) ⊗ₖ (1 : Matrix (Fin n) (Fin n) ℝ)
  have h1 : (fun φ_tail ↦
      ⟪w φ_tail, Matrix.toEuclideanCLM (𝕜 := ℝ) RMat (δΞ (φ_tail + Fin.tail ρ) 0)
        - Matrix.toEuclideanCLM (𝕜 := ℝ) FMat (δΞ φ_tail 1)⟫) =
      fun φ_tail ↦
        ⟪Matrix.toEuclideanCLM (𝕜 := ℝ) RMatᵀ (w φ_tail), δΞ (φ_tail + Fin.tail ρ) 0⟫ -
        ⟪Matrix.toEuclideanCLM (𝕜 := ℝ) FMatᵀ (w φ_tail), δΞ φ_tail 1⟫ :=
    funext fun φ_tail ↦ by
      rw [inner_sub_right, ← inner_toEuclideanCLM_transpose_of, ← inner_toEuclideanCLM_transpose_of]
  rw [h1, torusIntegral_sub
    (continuous_inner.comp (((Matrix.toEuclideanCLM (𝕜 := ℝ) RMatᵀ).continuous.comp hw_cont).prodMk
      (hδΞ.continuous.comp ((continuous_id.add continuous_const).prodMk continuous_const))))
    (continuous_inner.comp (((Matrix.toEuclideanCLM (𝕜 := ℝ) FMatᵀ).continuous.comp hw_cont).prodMk
      (hδΞ.continuous.comp (continuous_id.prodMk continuous_const))))]
  congr 1
  have hwR_per : IsZPeriodic (fun φ_tail ↦
      Matrix.toEuclideanCLM (𝕜 := ℝ) RMatᵀ (w (φ_tail - Fin.tail ρ))) := fun k φ_tail ↦ by
    have hw' := hw_per.comp_sub (Fin.tail ρ) k φ_tail; dsimp at hw' ⊢; rw [hw']
  simpa only [add_sub_cancel_right] using torusIntegral_add_right
    (g := fun φ_tail ↦ ⟪Matrix.toEuclideanCLM (𝕜 := ℝ) RMatᵀ (w (φ_tail - Fin.tail ρ)),
      δΞ φ_tail 0⟫)
    (continuous_inner.comp (((Matrix.toEuclideanCLM (𝕜 := ℝ) RMatᵀ).continuous.comp
      (hw_cont.comp (continuous_id.sub continuous_const))).prodMk
      (hδΞ.continuous.comp (continuous_id.prodMk continuous_const))))
    (fun k φ_tail ↦ by
      have ha := hwR_per k φ_tail; have hb := hδΞ_per 0 k φ_tail; dsimp at ha hb ⊢; rw [ha, hb])
    (Fin.tail ρ)

private lemma discretized_phase_tail_pair {n m N : ℕ} (o : QuasiperiodicTorus n (m + 1))
    (hγ_trig : ∀ φ_tail t, IsTrigPoly N (fun φ₁ ↦ o.γ (Fin.cons φ₁ φ_tail) t))
    (m1 : EuclideanSpace ℝ (Fin (2 * N + 1) × Fin n)) (i : Fin m) (φ_tail : Fin m → ℝ) :
    ⟪Matrix.toEuclideanCLM (𝕜 := ℝ) ((fourierInvMat N)ᵀ ⊗ₖ (1 : Matrix (Fin n) (Fin n) ℝ)) m1,
      Matrix.toEuclideanCLM (𝕜 := ℝ)
        ((fourierRotMat N (o.ρ 0) * fourierMat N) ⊗ₖ (1 : Matrix (Fin n) (Fin n) ℝ))
        (nodalStack N n (fun j ↦ o.derivPhase i.succ
          (Fin.cons (collocationNode N j) (φ_tail + Fin.tail o.ρ)) 0))⟫ =
    ⟪m1, nodalStack N n (fun j ↦
      o.derivPhase i.succ (Fin.cons (collocationNode N j) φ_tail) 1)⟫ := by
  rw [← kronecker_one_transpose, inner_toEuclideanCLM_transpose_of, toEuclideanCLM_prod_mul,
    ← matrix_mul_kronecker_one]
  congr 1
  have htr := (trigPoly_qper_iff_kronecker
    (by simpa only [QuasiperiodicTorus.tangentVec_succ] using
      isTrigPoly_tangentVec_cons o hγ_trig i.succ.succ (φ_tail + Fin.tail o.ρ) 0)
    (by simpa only [QuasiperiodicTorus.tangentVec_succ] using
      isTrigPoly_tangentVec_cons o hγ_trig i.succ.succ φ_tail 1) (o.ρ 0)).mp fun φ₁ ↦ by
      rw [fin_cons_shift, ← o.derivPhase_add_one i.succ _ 0, zero_add]
  have hinv := congrArg (fun v ↦ ((fourierInvMat N) ⊗ₖ (1 : Matrix (Fin n) (Fin n) ℝ)) *ᵥ v) htr
  rw [Matrix.mulVec_mulVec, Matrix.mulVec_mulVec, fourierInv_kronecker_mul_fourier,
    Matrix.one_mulVec, ← matrix_mul_kronecker_one] at hinv
  ext ⟨j, r⟩
  have h1 := congrFun hinv.symm (j, r)
  rw [← nodalStack_eq_collocationVec (fun φ₁ ↦ o.derivPhase i.succ (Fin.cons φ₁ φ_tail) 1),
    ← nodalStack_eq_collocationVec
      (fun φ₁ ↦ o.derivPhase i.succ (Fin.cons φ₁ (φ_tail + Fin.tail o.ρ)) 0)] at h1
  simpa only [Matrix.ofLp_toEuclideanCLM] using h1

private lemma discretized_phase_head_pair {n m N : ℕ} (o : QuasiperiodicTorus n (m + 1))
    (hγ_trig : ∀ φ_tail t, IsTrigPoly N (fun φ₁ ↦ o.γ (Fin.cons φ₁ φ_tail) t))
    (m1 : EuclideanSpace ℝ (Fin (2 * N + 1) × Fin n)) (φ_tail : Fin m → ℝ) :
    ⟪Matrix.toEuclideanCLM (𝕜 := ℝ) ((fourierInvMat N)ᵀ ⊗ₖ (1 : Matrix (Fin n) (Fin n) ℝ)) m1,
      Matrix.toEuclideanCLM (𝕜 := ℝ)
        ((fourierRotMat N (o.ρ 0) * fourierDiffMat N * fourierMat N) ⊗ₖ
          (1 : Matrix (Fin n) (Fin n) ℝ)) (orbitCollocStack o N (φ_tail + Fin.tail o.ρ) 0)⟫ =
    -(2 * N + 1 : ℝ) * (m1.ofLp ⬝ᵥ
      ((((fourierMat N)ᵀ * (fourierDiffMat N)ᵀ * fourierWeightMat N * fourierMat N) ⊗ₖ
        (1 : Matrix (Fin n) (Fin n) ℝ)) *ᵥ (orbitCollocStack o N φ_tail 1).ofLp)) := by
  have h2N : (2 * N + 1 : ℝ) ≠ 0 := by positivity
  have hq_tr := (trigPoly_qper_iff_kronecker
    (hγ_trig (φ_tail + Fin.tail o.ρ) 0) (hγ_trig φ_tail 1) (o.ρ 0)).mp fun φ₁ ↦ by
      rw [fin_cons_shift, ← o.hγ_qper (Fin.cons φ₁ φ_tail) 0, zero_add]
  have hG_vec : ((fourierRotMat N (o.ρ 0) * fourierMat N) ⊗ₖ (1 : Matrix (Fin n) (Fin n) ℝ)) *ᵥ
      (orbitCollocStack o N (φ_tail + Fin.tail o.ρ) 0).ofLp =
      ((fourierMat N) ⊗ₖ (1 : Matrix (Fin n) (Fin n) ℝ)) *ᵥ
        (orbitCollocStack o N φ_tail 1).ofLp := by
    have h := hq_tr.symm
    change ((fourierRotMat N (o.ρ 0) * fourierMat N) ⊗ₖ (1 : Matrix (Fin n) (Fin n) ℝ)) *ᵥ
        collocationVec N (fun φ₁ ↦ o.γ (Fin.cons φ₁ (φ_tail + Fin.tail o.ρ)) 0) =
      ((fourierMat N) ⊗ₖ (1 : Matrix (Fin n) (Fin n) ℝ)) *ᵥ
        collocationVec N (fun φ₁ ↦ o.γ (Fin.cons φ₁ φ_tail) 1) at h
    rw [← nodalStack_eq_collocationVec (fun φ₁ ↦ o.γ (Fin.cons φ₁ (φ_tail + Fin.tail o.ρ)) 0),
      ← nodalStack_eq_collocationVec (fun φ₁ ↦ o.γ (Fin.cons φ₁ φ_tail) 1),
      ← orbitCollocStack_def, ← orbitCollocStack_def] at h
    exact h
  have hRd_split : ((fourierRotMat N (o.ρ 0) * fourierDiffMat N * fourierMat N) ⊗ₖ
        (1 : Matrix (Fin n) (Fin n) ℝ)) =
      ((fourierDiffMat N * fourierMat N) ⊗ₖ (1 : Matrix (Fin n) (Fin n) ℝ)) *
        (((fourierInvMat N) ⊗ₖ (1 : Matrix (Fin n) (Fin n) ℝ)) *
          ((fourierRotMat N (o.ρ 0) * fourierMat N) ⊗ₖ (1 : Matrix (Fin n) (Fin n) ℝ))) := by
    rw [← matrix_mul_kronecker_one, ← matrix_mul_kronecker_one, fourierRotMat_mul_diff]
    congr 1
    calc fourierDiffMat N * fourierRotMat N (o.ρ 0) * fourierMat N
        = (fourierDiffMat N * (fourierMat N * fourierInvMat N)) *
            (fourierRotMat N (o.ρ 0) * fourierMat N) := by
          rw [fourierMat_mul_fourierInvMat, Matrix.mul_one, Matrix.mul_assoc]
      _ = (fourierDiffMat N * fourierMat N) *
            (fourierInvMat N * (fourierRotMat N (o.ρ 0) * fourierMat N)) := by
          simp only [Matrix.mul_assoc]
  have hRd_G : Matrix.toEuclideanCLM (𝕜 := ℝ)
      ((fourierRotMat N (o.ρ 0) * fourierDiffMat N * fourierMat N) ⊗ₖ
        (1 : Matrix (Fin n) (Fin n) ℝ)) (orbitCollocStack o N (φ_tail + Fin.tail o.ρ) 0) =
      Matrix.toEuclideanCLM (𝕜 := ℝ)
        ((fourierDiffMat N * fourierMat N) ⊗ₖ (1 : Matrix (Fin n) (Fin n) ℝ))
        (orbitCollocStack o N φ_tail 1) := by
    have h1 : ((fourierInvMat N) ⊗ₖ (1 : Matrix (Fin n) (Fin n) ℝ)) *ᵥ
        (((fourierRotMat N (o.ρ 0) * fourierMat N) ⊗ₖ (1 : Matrix (Fin n) (Fin n) ℝ)) *ᵥ
          (orbitCollocStack o N (φ_tail + Fin.tail o.ρ) 0).ofLp) =
        (orbitCollocStack o N φ_tail 1).ofLp := by
      rw [hG_vec, Matrix.mulVec_mulVec, fourierInv_kronecker_mul_fourier, Matrix.one_mulVec]
    ext ⟨j, r⟩
    rw [Matrix.ofLp_toEuclideanCLM, hRd_split, ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec,
      h1, Matrix.ofLp_toEuclideanCLM]
  rw [hRd_G, Matrix.inner_toEuclideanCLM, Matrix.ofLp_toEuclideanCLM,
    ← kronecker_one_transpose, Matrix.mulVec_transpose, Matrix.dotProduct_mulVec,
    Matrix.vecMul_vecMul, ← Matrix.dotProduct_mulVec, ← matrix_mul_kronecker_one]
  have hinv_tr : fourierInvMat N = (2 * N + 1 : ℝ) • ((fourierMat N)ᵀ * fourierWeightMat N) := by
    have h1 := fourierMat_transpose_mul_weight_mul_fourierMat N
    have h2 := congrArg (· * fourierInvMat N) h1
    rw [Matrix.mul_assoc, fourierMat_mul_fourierInvMat, Matrix.mul_one, Matrix.smul_mul,
      Matrix.one_mul] at h2
    have h3 := congrArg ((2 * N + 1 : ℝ) • ·) h2
    rw [smul_smul, mul_one_div_cancel h2N, one_smul] at h3; exact h3.symm
  have hmat_id : (fourierInvMat N) * (fourierDiffMat N * fourierMat N) =
      -(2 * N + 1 : ℝ) •
        ((fourierMat N)ᵀ * (fourierDiffMat N)ᵀ * fourierWeightMat N * fourierMat N) := by
    rw [hinv_tr, Matrix.smul_mul, ← Matrix.mul_assoc,
      fourierMat_transpose_mul_diff_transpose_mul_weight_mul_fourierMat, smul_neg, neg_smul,
      neg_neg]
  rw [hmat_id, Matrix.smul_kronecker, Matrix.smul_mulVec, dotProduct_smul, smul_eq_mul]

private lemma discretized_bc_elim {n N : ℕ} (ρ₁ : ℝ)
    (u v : EuclideanSpace ℝ (Fin (2 * N + 1) × Fin n)) :
    Matrix.toEuclideanCLM (𝕜 := ℝ) ((fourierMat N) ⊗ₖ (1 : Matrix (Fin n) (Fin n) ℝ)) u =
      Matrix.toEuclideanCLM (𝕜 := ℝ)
        ((fourierRotMat N ρ₁ * fourierMat N) ⊗ₖ (1 : Matrix (Fin n) (Fin n) ℝ)) v ↔
    Matrix.toEuclideanCLM (𝕜 := ℝ)
        ((fourierRotMat N ρ₁ * fourierMat N) ⊗ₖ (1 : Matrix (Fin n) (Fin n) ℝ))ᵀ
        (Matrix.toEuclideanCLM (𝕜 := ℝ) ((fourierInvMat N)ᵀ ⊗ₖ (1 : Matrix (Fin n) (Fin n) ℝ)) u) =
      v := by
  have h2N : (2 * N + 1 : ℝ) ≠ 0 := by positivity
  let FMat := (fourierMat N) ⊗ₖ (1 : Matrix (Fin n) (Fin n) ℝ)
  let FiMat := (fourierInvMat N) ⊗ₖ (1 : Matrix (Fin n) (Fin n) ℝ)
  let RMat := (fourierRotMat N ρ₁ * fourierMat N) ⊗ₖ (1 : Matrix (Fin n) (Fin n) ℝ)
  have hFi_T : FiMatᵀ = (fourierInvMat N)ᵀ ⊗ₖ (1 : Matrix (Fin n) (Fin n) ℝ) :=
    kronecker_one_transpose _
  constructor
  · intro hbc
    have h_id : (RMatᵀ * FiMatᵀ) * (FiMat * RMat) = 1 := by
      dsimp only [RMat, FiMat]
      rw [kronecker_one_transpose, kronecker_one_transpose, ← matrix_mul_kronecker_one,
        ← matrix_mul_kronecker_one, ← matrix_mul_kronecker_one]
      have hinv_f : (fourierInvMat N)ᵀ * fourierInvMat N =
          (2 * N + 1 : ℝ) • fourierWeightMat N := by
        have h1 := fourierMat_transpose_mul_weight_mul_fourierMat N
        have h2 := congrArg (fun X ↦ (fourierInvMat N)ᵀ * X * fourierInvMat N) h1
        have h2' : ((fourierInvMat N)ᵀ * (fourierMat N)ᵀ) * fourierWeightMat N *
            (fourierMat N * fourierInvMat N) =
            (fourierInvMat N)ᵀ * ((1 / (2 * N + 1 : ℝ)) • (1 : Matrix _ _ ℝ)) *
              fourierInvMat N := by
          simpa only [Matrix.mul_assoc] using h2
        rw [← Matrix.transpose_mul, fourierMat_mul_fourierInvMat, Matrix.transpose_one,
          Matrix.one_mul, Matrix.mul_one, Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_one] at h2'
        have h3 := congrArg ((2 * N + 1 : ℝ) • ·) h2'
        rw [smul_smul, mul_one_div_cancel h2N, one_smul] at h3; exact h3.symm
      calc ((fourierRotMat N ρ₁ * fourierMat N)ᵀ * (fourierInvMat N)ᵀ *
            (fourierInvMat N * (fourierRotMat N ρ₁ * fourierMat N))) ⊗ₖ
            (1 : Matrix (Fin n) (Fin n) ℝ)
          = ((fourierMat N)ᵀ * ((fourierRotMat N ρ₁)ᵀ *
              (((fourierInvMat N)ᵀ * fourierInvMat N) * fourierRotMat N ρ₁)) *
              fourierMat N) ⊗ₖ (1 : Matrix (Fin n) (Fin n) ℝ) := by
            congr 1; rw [Matrix.transpose_mul]; noncomm_ring
        _ = ((fourierMat N)ᵀ * ((fourierRotMat N ρ₁)ᵀ *
              (((2 * N + 1 : ℝ) • fourierWeightMat N) * fourierRotMat N ρ₁)) *
              fourierMat N) ⊗ₖ (1 : Matrix (Fin n) (Fin n) ℝ) := by rw [hinv_f]
        _ = ((2 * N + 1 : ℝ) • ((fourierMat N)ᵀ * fourierWeightMat N * fourierMat N)) ⊗ₖ
              (1 : Matrix (Fin n) (Fin n) ℝ) := by
            congr 1; rw [Matrix.smul_mul, Matrix.mul_smul, Matrix.mul_smul,
              ← fourierRotMat_mul_weight, ← Matrix.mul_assoc (fourierRotMat N ρ₁)ᵀ,
              fourierRotMat_transpose_mul_self, Matrix.one_mul]; noncomm_ring
        _ = 1 := by
            rw [fourierMat_transpose_mul_weight_mul_fourierMat, smul_smul, mul_one_div_cancel h2N,
              one_smul, Matrix.one_kronecker_one]
    have hbc2 := congrArg (Matrix.toEuclideanCLM (𝕜 := ℝ) (RMatᵀ * (FiMatᵀ * FiMat))) hbc
    rw [toEuclideanCLM_prod_mul, toEuclideanCLM_prod_mul] at hbc2
    have hL : (RMatᵀ * (FiMatᵀ * FiMat)) * FMat = RMatᵀ * FiMatᵀ := by
      calc (RMatᵀ * (FiMatᵀ * FiMat)) * FMat
          = RMatᵀ * (FiMatᵀ * (FiMat * FMat)) := by simp only [Matrix.mul_assoc]
        _ = RMatᵀ * FiMatᵀ := by rw [fourierInv_kronecker_mul_fourier, Matrix.mul_one]
    have hR : (RMatᵀ * (FiMatᵀ * FiMat)) * RMat = 1 := by
      rw [← Matrix.mul_assoc, ← h_id]; simp only [Matrix.mul_assoc]
    rw [hL, hR, map_one, one_apply_eq_self, ← toEuclideanCLM_prod_mul] at hbc2
    have hEq : Matrix.toEuclideanCLM (𝕜 := ℝ)
        ((fourierRotMat N ρ₁ * fourierMat N) ⊗ₖ (1 : Matrix (Fin n) (Fin n) ℝ))ᵀ
        (Matrix.toEuclideanCLM (𝕜 := ℝ)
          ((fourierInvMat N)ᵀ ⊗ₖ (1 : Matrix (Fin n) (Fin n) ℝ)) u) =
        Matrix.toEuclideanCLM (𝕜 := ℝ) RMatᵀ (Matrix.toEuclideanCLM (𝕜 := ℝ) FiMatᵀ u) := by
      simp [RMat, FiMat, hFi_T]
    exact hEq.trans hbc2
  · intro h0
    have h0' : Matrix.toEuclideanCLM (𝕜 := ℝ) (RMatᵀ * FiMatᵀ) u = v := by
      rw [← toEuclideanCLM_prod_mul]; simpa only [RMat, hFi_T] using h0
    have h1 := congrArg (Matrix.toEuclideanCLM (𝕜 := ℝ) RMat) h0'.symm
    rw [toEuclideanCLM_prod_mul] at h1
    have hmat_id : RMat * (RMatᵀ * FiMatᵀ) = FMat := by
      dsimp only [RMat, FiMat, FMat]
      rw [kronecker_one_transpose, kronecker_one_transpose, ← matrix_mul_kronecker_one,
        ← matrix_mul_kronecker_one]
      congr 1
      calc (fourierRotMat N ρ₁ * fourierMat N) *
            ((fourierRotMat N ρ₁ * fourierMat N)ᵀ * (fourierInvMat N)ᵀ)
          = (fourierRotMat N ρ₁ * (fourierMat N * (fourierMat N)ᵀ) *
              (fourierRotMat N ρ₁)ᵀ) * (fourierInvMat N)ᵀ := by
            rw [Matrix.transpose_mul]; noncomm_ring
        _ = (fourierMat N * (fourierMat N)ᵀ) * (fourierInvMat N)ᵀ := by
            rw [fourierRotMat_conj_fourierMat_mul_transpose]
        _ = fourierMat N * ((fourierInvMat N * fourierMat N)ᵀ) := by
            rw [Matrix.transpose_mul, Matrix.mul_assoc]
        _ = fourierMat N := by
            rw [fourierInvMat_mul_fourierMat, Matrix.transpose_one, Matrix.mul_one]
    rw [hmat_id] at h1; exact h1.symm

/-- Multiplier elimination (`w(φ_tail) = (𝓕⁻¹ᵀ ⊗ I_n) M(φ_tail, 1)`, `κ = 0`, without Dirac
deltas) and discretized BVP for `IsDiscretizedLagrangianStationary` (**Proposition A.6**). -/
theorem discretizedLagrangianStationary_multipliers {n m : ℕ}
    (o : QuasiperiodicTorus n (m + 1)) (N : ℕ)
    (hγ_trig : ∀ φ_tail t, IsTrigPoly N (fun φ₁ ↦ o.γ (Fin.cons φ₁ φ_tail) t))
    {obj_d : ℝ → (Fin (m + 1) → ℝ) → ℝ} {dS : ℝ} {dϱ : Fin (m + 1) → ℝ}
    (hobj : ∀ (δS : ℝ) (δϱ : Fin (m + 1) → ℝ),
      HasDerivAt (fun ε : ℝ ↦ obj_d (o.T + ε * δS) (o.ρ + ε • δϱ))
        ((2 * N + 1 : ℝ) * (dS * δS + ∑ i : Fin (m + 1), dϱ i * δϱ i)) 0)
    {h : Fin (m + 2) → EuclideanSpace ℝ (Fin n) → ℝ} (hh : ∀ c, ContDiff ℝ 1 (h c))
    (hh_trans : IsUnit (phaseTransversalityMat o h))
    {M : (Fin m → ℝ) → ℝ → EuclideanSpace ℝ (Fin (2 * N + 1) × Fin n)}
    (hM : ContDiff ℝ 1 (Function.uncurry M)) (hM_per : ∀ t, IsZPeriodic (fun φ_tail ↦ M φ_tail t))
    {w : (Fin m → ℝ) → EuclideanSpace ℝ (Fin (2 * N + 1) × Fin n)}
    (hw_cont : Continuous w) (hw_per : IsZPeriodic w) {κ : Fin (m + 2) → ℝ}
    (hstat : IsDiscretizedLagrangianStationary o N obj_d h M w κ) :
    (∀ φ_tail, w φ_tail = Matrix.toEuclideanCLM (𝕜 := ℝ)
      ((fourierInvMat N)ᵀ ⊗ₖ (1 : Matrix (Fin n) (Fin n) ℝ)) (M φ_tail 1)) ∧
    κ = 0 ∧
    (∀ φ_tail, ∀ t ∈ Set.Icc (0 : ℝ) 1,
      HasDerivAt (M φ_tail) (-(Matrix.toEuclideanCLM (𝕜 := ℝ) (nodalVarCoeff o N φ_tail t)ᵀ
        (M φ_tail t))) t) ∧
    (∀ φ_tail, Matrix.toEuclideanCLM (𝕜 := ℝ)
        ((fourierMat N) ⊗ₖ (1 : Matrix (Fin n) (Fin n) ℝ)) (M φ_tail 1) =
      Matrix.toEuclideanCLM (𝕜 := ℝ)
        ((fourierRotMat N (o.ρ 0) * fourierMat N) ⊗ₖ (1 : Matrix (Fin n) (Fin n) ℝ))
        (M (φ_tail + Fin.tail o.ρ) 0)) ∧
    ((1 / (2 * N + 1 : ℝ)) * torusIntegral (fun φ_tail ↦ ⟪M φ_tail 1,
      nodalStack N n (fun j ↦ o.derivTime (Fin.cons (collocationNode N j) φ_tail) 1)⟫) =
      o.T * dS) ∧
    (∀ i : Fin m, (1 / (2 * N + 1 : ℝ)) * torusIntegral (fun φ_tail ↦
      ⟪M φ_tail 1, nodalStack N n (fun j ↦
        o.derivPhase i.succ (Fin.cons (collocationNode N j) φ_tail) 1)⟫) = -dϱ i.succ) ∧
    (torusIntegral (fun φ_tail ↦
      (M φ_tail 1).ofLp ⬝ᵥ
        ((((fourierMat N)ᵀ * (fourierDiffMat N)ᵀ * fourierWeightMat N * fourierMat N) ⊗ₖ
          (1 : Matrix (Fin n) (Fin n) ℝ)) *ᵥ (orbitCollocStack o N φ_tail 1).ofLp)) = dϱ 0) := by
  have h2N : (2 * N + 1 : ℝ) ≠ 0 := by positivity
  let FMat := (fourierMat N) ⊗ₖ (1 : Matrix (Fin n) (Fin n) ℝ)
  let FiMat := (fourierInvMat N) ⊗ₖ (1 : Matrix (Fin n) (Fin n) ℝ)
  let RMat := (fourierRotMat N (o.ρ 0) * fourierMat N) ⊗ₖ (1 : Matrix (Fin n) (Fin n) ℝ)
  let RdMat := (fourierRotMat N (o.ρ 0) * fourierDiffMat N * fourierMat N) ⊗ₖ
    (1 : Matrix (Fin n) (Fin n) ℝ)
  have hgateaux : ∀ (δΞ : (Fin m → ℝ) → ℝ → EuclideanSpace ℝ (Fin (2 * N + 1) × Fin n))
      (δS : ℝ) (δϱ : Fin (m + 1) → ℝ),
      ContDiff ℝ 1 (Function.uncurry δΞ) → (∀ t, IsZPeriodic (fun φ_tail ↦ δΞ φ_tail t)) →
      (2 * N + 1 : ℝ) * (dS * δS + ∑ i : Fin (m + 1), dϱ i * δϱ i) -
        δS * torusIntegral (fun φ_tail ↦ ∫ t in (0 : ℝ)..1,
          ⟪M φ_tail t, nodalF o.f N (orbitCollocStack o N φ_tail t)⟫) +
        torusIntegral (fun φ_tail ↦ ∫ t in (0 : ℝ)..1,
          (⟪M φ_tail t, deriv (δΞ φ_tail) t⟫ -
            ⟪Matrix.toEuclideanCLM (𝕜 := ℝ) (nodalVarCoeff o N φ_tail t)ᵀ (M φ_tail t),
              δΞ φ_tail t⟫)) +
        torusIntegral (fun φ_tail ↦
          ⟪w φ_tail, Matrix.toEuclideanCLM (𝕜 := ℝ) RMat (δΞ (φ_tail + Fin.tail o.ρ) 0) -
            Matrix.toEuclideanCLM (𝕜 := ℝ) FMat (δΞ φ_tail 1)⟫) +
        δϱ 0 * torusIntegral (fun φ_tail ↦
          ⟪w φ_tail, Matrix.toEuclideanCLM (𝕜 := ℝ) RdMat
            (orbitCollocStack o N (φ_tail + Fin.tail o.ρ) 0)⟫) +
        ∑ i : Fin m, δϱ i.succ * torusIntegral (fun φ_tail ↦
          ⟪w φ_tail, Matrix.toEuclideanCLM (𝕜 := ℝ) RMat (nodalStack N n (fun j ↦
            o.derivPhase i.succ (Fin.cons (collocationNode N j) (φ_tail + Fin.tail o.ρ)) 0))⟫) +
        ∑ c : Fin (m + 2), κ c * fderiv ℝ (h c) (o.γ 0 0)
          (WithLp.toLp 2 (fun r ↦ (δΞ 0 0).ofLp (0, r))) = 0 :=
    fun δΞ δS δϱ hδΞ hδΞ_per ↦
      (discretizedConstraintLagrangian_gateaux o N hh hM hw_cont κ hδΞ
        (hobj δS δϱ)).unique (hstat δΞ δS δϱ hδΞ hδΞ_per)
  have hκ : κ = 0 := isUnit_mulVec_eq_zero hh_trans <| funext fun r ↦ by
    let δΞ_r : (Fin m → ℝ) → ℝ → EuclideanSpace ℝ (Fin (2 * N + 1) × Fin n) :=
      fun φ_tail t ↦
        nodalStack N n (fun j ↦ o.tangentVec (Fin.cons (collocationNode N j) φ_tail) t r)
    have hδΞ_r_sm : ContDiff ℝ 1 (Function.uncurry δΞ_r) :=
      contDiff_nodalStack (v := fun j φ_tail t ↦
        o.tangentVec (Fin.cons (collocationNode N j) φ_tail) t r) fun j ↦
        (contDiff_tangentVec o r).comp ((contDiff_pi.mpr fun idx ↦ by
          rcases Fin.eq_zero_or_eq_succ idx with rfl | ⟨i, rfl⟩
          · exact contDiff_const
          · exact (contDiff_apply ℝ (fun _ : Fin m ↦ ℝ) i).comp contDiff_fst).prodMk contDiff_snd)
    have hδΞ_r_per : ∀ t, IsZPeriodic (fun φ_tail ↦ δΞ_r φ_tail t) := fun t k φ_tail ↦ by
      ext ⟨j, s⟩
      have hc : Fin.cons (collocationNode N j) (φ_tail + fun i ↦ (k i : ℝ)) =
          Fin.cons (collocationNode N j) φ_tail +
            fun idx ↦ ((Fin.cons (α := fun _ ↦ ℤ) 0 k idx : ℤ) : ℝ) := by
        ext idx; refine Fin.cases (by simp) (fun i ↦ by simp) idx
      simp only [δΞ_r, nodalStack_ofLp, hc]
      exact congrArg (fun x : EuclideanSpace ℝ (Fin n) ↦ x.ofLp s)
        (isZPeriodic_tangentVec o r t (Fin.cons 0 k) (Fin.cons (collocationNode N j) φ_tail))
    have hb0 : ∀ φ_tail t, ⟪M φ_tail t, deriv (δΞ_r φ_tail) t⟫ -
        ⟪Matrix.toEuclideanCLM (𝕜 := ℝ) (nodalVarCoeff o N φ_tail t)ᵀ (M φ_tail t),
          δΞ_r φ_tail t⟫ = 0 := fun φ_tail t ↦ by
      have hd := hasDerivAt_nodalStack (v := fun j s ↦
          o.tangentVec (Fin.cons (collocationNode N j) φ_tail) s r)
        (v' := fun j s ↦ Matrix.toEuclideanCLM (𝕜 := ℝ)
          (o.varCoeff (Fin.cons (collocationNode N j) φ_tail) s)
          (o.tangentVec (Fin.cons (collocationNode N j) φ_tail) s r))
        (fun j ↦ hasDerivAt_tangentVec o r (Fin.cons (collocationNode N j) φ_tail) t)
      change ⟪M φ_tail t, deriv (fun s ↦ nodalStack N n
          (fun j ↦ o.tangentVec (Fin.cons (collocationNode N j) φ_tail) s r)) t⟫ - _ = 0
      rw [hd.deriv, nodalVarCoeff_mulVec_stack, inner_toEuclideanCLM_transpose_of, sub_self]
    have hq0 : ∀ φ_tail, Matrix.toEuclideanCLM (𝕜 := ℝ) RMat (δΞ_r (φ_tail + Fin.tail o.ρ) 0) -
        Matrix.toEuclideanCLM (𝕜 := ℝ) FMat (δΞ_r φ_tail 1) = 0 := fun φ_tail ↦ by
      have htr := (trigPoly_qper_iff_kronecker
        (isTrigPoly_tangentVec_cons o hγ_trig r (φ_tail + Fin.tail o.ρ) 0)
        (isTrigPoly_tangentVec_cons o hγ_trig r φ_tail 1) (o.ρ 0)).mp fun φ₁ ↦ by
        rw [fin_cons_shift, tangentVec_qper o r]
      ext ⟨j, s⟩
      have hlp := congrFun htr (j, s)
      rw [← nodalStack_eq_collocationVec
          (fun φ₁ ↦ o.tangentVec (Fin.cons φ₁ φ_tail) 1 r),
        ← nodalStack_eq_collocationVec
          (fun φ₁ ↦ o.tangentVec (Fin.cons φ₁ (φ_tail + Fin.tail o.ρ)) 0 r)] at hlp
      simp only [WithLp.ofLp_sub, Matrix.ofLp_toEuclideanCLM, Pi.sub_apply, WithLp.ofLp_zero,
        Pi.zero_apply]
      change (RMat *ᵥ (δΞ_r (φ_tail + Fin.tail o.ρ) 0).ofLp) (j, s) -
        (FMat *ᵥ (δΞ_r φ_tail 1).ofLp) (j, s) = 0
      linarith
    have hx0 : WithLp.toLp 2 (fun s ↦ (δΞ_r 0 0).ofLp (0, s)) = o.tangentVec 0 0 r := by
      ext s
      dsimp only [δΞ_r]
      rw [nodalStack_ofLp, collocationNode_zero,
        show Fin.cons (α := fun _ ↦ ℝ) 0 (0 : Fin m → ℝ) = 0 from by
          ext idx; refine Fin.cases rfl (fun _ ↦ rfl) idx]
    have htest := hgateaux δΞ_r 0 0 hδΞ_r_sm hδΞ_r_per
    simp only [Pi.zero_apply, mul_zero, zero_mul, Finset.sum_const_zero, add_zero, zero_add,
      sub_zero, hb0, intervalIntegral.integral_zero, torusIntegral_const, hq0,
      inner_zero_right, hx0] at htest
    simpa [Matrix.mulVec, dotProduct, mul_comm] using htest
  have hw_cont' : Continuous (fun φ_tail ↦ Matrix.toEuclideanCLM (𝕜 := ℝ) FMatᵀ (w φ_tail)) :=
    (Matrix.toEuclideanCLM (𝕜 := ℝ) FMatᵀ).continuous.comp hw_cont
  have hw_per' : IsZPeriodic (fun φ_tail ↦ Matrix.toEuclideanCLM (𝕜 := ℝ) FMatᵀ (w φ_tail)) :=
    fun k φ_tail ↦ by dsimp; rw [hw_per k φ_tail]
  have hw0_cont : Continuous (fun φ_tail ↦
      Matrix.toEuclideanCLM (𝕜 := ℝ) RMatᵀ (w (φ_tail - Fin.tail o.ρ))) :=
    (Matrix.toEuclideanCLM (𝕜 := ℝ) RMatᵀ).continuous.comp
      (hw_cont.comp (continuous_id.sub continuous_const))
  have hw0_per : IsZPeriodic (fun φ_tail ↦
      Matrix.toEuclideanCLM (𝕜 := ℝ) RMatᵀ (w (φ_tail - Fin.tail o.ρ))) :=
    fun k φ_tail ↦ by have hw' := hw_per.comp_sub (Fin.tail o.ρ) k φ_tail; dsimp at hw' ⊢; rw [hw']
  obtain ⟨hode, hwF_eq, hqper_sub⟩ := (torus_eulerLagrange_iff
    (continuous_nodalVarCoeff o N) (isZPeriodic_nodalVarCoeff o N) hM hM_per
    hw_cont' hw_per' hw0_cont hw0_per).mp fun δΞ hδΞ hδΞ_per ↦ by
      have h0 := hgateaux δΞ 0 0 hδΞ hδΞ_per
      simp only [hκ, Pi.zero_apply, mul_zero, zero_mul, Finset.sum_const_zero, add_zero, zero_add,
        sub_zero] at h0
      rw [discretized_bdry_shift o.ρ hw_cont hw_per hδΞ hδΞ_per] at h0; linarith
  have hw_eq : ∀ φ_tail, w φ_tail = Matrix.toEuclideanCLM (𝕜 := ℝ)
      ((fourierInvMat N)ᵀ ⊗ₖ (1 : Matrix (Fin n) (Fin n) ℝ)) (M φ_tail 1) := fun φ_tail ↦ by
    have h1 := congrArg (Matrix.toEuclideanCLM (𝕜 := ℝ) FiMatᵀ) (hwF_eq φ_tail)
    rw [toEuclideanCLM_prod_mul, ← Matrix.transpose_mul,
      fourier_kronecker_mul_fourierInv N n, Matrix.transpose_one, map_one,
      one_apply_eq_self] at h1
    simpa only [FiMat, kronecker_one_transpose] using h1
  have hbc : ∀ φ_tail, Matrix.toEuclideanCLM (𝕜 := ℝ) FMat (M φ_tail 1) =
      Matrix.toEuclideanCLM (𝕜 := ℝ) RMat (M (φ_tail + Fin.tail o.ρ) 0) := fun φ_tail ↦
    (discretized_bc_elim (o.ρ 0) (M φ_tail 1) (M (φ_tail + Fin.tail o.ρ) 0)).mpr <| by
      have h0 := hqper_sub (φ_tail + Fin.tail o.ρ)
      rw [add_sub_cancel_right, hw_eq φ_tail] at h0; exact h0
  have hS_norm : (1 / (2 * N + 1 : ℝ)) * torusIntegral (fun φ_tail ↦ ⟪M φ_tail 1,
      nodalStack N n (fun j ↦ o.derivTime (Fin.cons (collocationNode N j) φ_tail) 1)⟫) =
      o.T * dS := by
    have hS := hgateaux (fun _ _ ↦ 0) 1 0 contDiff_const (fun _ _ _ ↦ rfl)
    simp only [mul_one, Pi.zero_apply, zero_mul, Finset.sum_const_zero, add_zero, deriv_const,
      inner_zero_right, sub_self, intervalIntegral.integral_zero, torusIntegral_const,
      map_zero] at hS
    have hM_f : torusIntegral (fun φ_tail ↦ ∫ t in (0 : ℝ)..1,
        ⟪M φ_tail t, nodalF o.f N (orbitCollocStack o N φ_tail t)⟫) = (2 * N + 1 : ℝ) * dS := by
      have hsub : ((2 * N + 1 : ℝ) * (dS + ∑ x : Fin (m + 1), dϱ x * 0) -
          torusIntegral (fun φ_tail ↦ ∫ t in (0 : ℝ)..1,
            ⟪M φ_tail t, nodalF o.f N (orbitCollocStack o N φ_tail t)⟫)) = 0 := by
        simpa [hκ] using hS
      simp only [mul_zero, Finset.sum_const_zero, add_zero] at hsub
      linarith
    rw [discretized_time_norm_eq o hode, hM_f]; field_simp [h2N]
  have hphase_tail : ∀ i : Fin m, (1 / (2 * N + 1 : ℝ)) * torusIntegral (fun φ_tail ↦
      ⟪M φ_tail 1, nodalStack N n (fun j ↦
        o.derivPhase i.succ (Fin.cons (collocationNode N j) φ_tail) 1)⟫) = -dϱ i.succ := fun i ↦ by
    have hρ := hgateaux (fun _ _ ↦ 0) 0 (Pi.single (M := fun _ : Fin (m + 1) ↦ ℝ) i.succ (1 : ℝ))
      contDiff_const (fun _ _ _ ↦ rfl)
    simp only [mul_zero, zero_add, zero_mul, sub_zero, deriv_const, inner_zero_right, sub_self,
      intervalIntegral.integral_zero, torusIntegral_const, map_zero, Pi.single_apply,
      Fin.succ_inj, ite_mul, one_mul, mul_ite, mul_one, Finset.sum_ite_eq',
      Finset.mem_univ] at hρ
    simp_rw [hw_eq] at hρ
    have hpt_eq : ∀ φ_tail,
        ⟪Matrix.toEuclideanCLM (𝕜 := ℝ) ((fourierInvMat N)ᵀ ⊗ₖ (1 : Matrix (Fin n) (Fin n) ℝ))
            (M φ_tail 1),
          Matrix.toEuclideanCLM (𝕜 := ℝ) RMat (nodalStack N n (fun j ↦
            o.derivPhase i.succ (Fin.cons (collocationNode N j) (φ_tail + Fin.tail o.ρ)) 0))⟫ =
        ⟪M φ_tail 1, nodalStack N n (fun j ↦
          o.derivPhase i.succ (Fin.cons (collocationNode N j) φ_tail) 1)⟫ := fun φ_tail ↦
      discretized_phase_tail_pair o hγ_trig (M φ_tail 1) i φ_tail
    simp_rw [hpt_eq] at hρ
    have hsum_single : ∑ x : Fin (m + 1), dϱ x * (if i.succ = x then (1 : ℝ) else 0) =
        dϱ i.succ := by simp [Finset.sum_ite_eq]
    have hρ' : (2 * N + 1 : ℝ) * dϱ i.succ + torusIntegral (fun φ_tail ↦ ⟪M φ_tail 1,
        nodalStack N n (fun j ↦
          o.derivPhase i.succ (Fin.cons (collocationNode N j) φ_tail) 1)⟫) = 0 := by
      have h0 : (2 * N + 1 : ℝ) * ∑ x : Fin (m + 1), dϱ x * (if i.succ = x then (1 : ℝ) else 0) +
          torusIntegral (fun φ_tail ↦ ⟪M φ_tail 1, nodalStack N n (fun j ↦
            o.derivPhase i.succ (Fin.cons (collocationNode N j) φ_tail) 1)⟫) = 0 := by
        simpa [hκ, Pi.single_apply, (Fin.succ_ne_zero i).symm] using hρ
      rw [hsum_single] at h0; exact h0
    field_simp [h2N]; linarith
  have hphase_head : torusIntegral (fun φ_tail ↦ (M φ_tail 1).ofLp ⬝ᵥ
      ((((fourierMat N)ᵀ * (fourierDiffMat N)ᵀ * fourierWeightMat N * fourierMat N) ⊗ₖ
        (1 : Matrix (Fin n) (Fin n) ℝ)) *ᵥ (orbitCollocStack o N φ_tail 1).ofLp)) = dϱ 0 := by
    have hρ0 := hgateaux (fun _ _ ↦ 0) 0 (Pi.single (M := fun _ : Fin (m + 1) ↦ ℝ) 0 (1 : ℝ))
      contDiff_const (fun _ _ _ ↦ rfl)
    simp only [mul_zero, zero_add, zero_mul, sub_zero, deriv_const, inner_zero_right, sub_self,
      intervalIntegral.integral_zero, torusIntegral_const, map_zero, Finset.sum_const_zero,
      Pi.single_apply, Fin.succ_ne_zero, ↓reduceIte, mul_ite, mul_one, Finset.sum_ite_eq',
      Finset.mem_univ] at hρ0
    simp_rw [hw_eq] at hρ0
    have hph_eq : ∀ φ_tail,
        ⟪Matrix.toEuclideanCLM (𝕜 := ℝ) ((fourierInvMat N)ᵀ ⊗ₖ (1 : Matrix (Fin n) (Fin n) ℝ))
            (M φ_tail 1),
          Matrix.toEuclideanCLM (𝕜 := ℝ) RdMat
            (orbitCollocStack o N (φ_tail + Fin.tail o.ρ) 0)⟫ =
        -(2 * N + 1 : ℝ) * ((M φ_tail 1).ofLp ⬝ᵥ
          ((((fourierMat N)ᵀ * (fourierDiffMat N)ᵀ * fourierWeightMat N * fourierMat N) ⊗ₖ
            (1 : Matrix (Fin n) (Fin n) ℝ)) *ᵥ (orbitCollocStack o N φ_tail 1).ofLp)) :=
      fun φ_tail ↦ discretized_phase_head_pair o hγ_trig (M φ_tail 1) φ_tail
    simp_rw [hph_eq] at hρ0
    have hsm : torusIntegral (fun φ_tail ↦ -(2 * N + 1 : ℝ) * ((M φ_tail 1).ofLp ⬝ᵥ
        ((((fourierMat N)ᵀ * (fourierDiffMat N)ᵀ * fourierWeightMat N * fourierMat N) ⊗ₖ
          (1 : Matrix (Fin n) (Fin n) ℝ)) *ᵥ (orbitCollocStack o N φ_tail 1).ofLp))) =
        -(2 * N + 1 : ℝ) * torusIntegral (fun φ_tail ↦ (M φ_tail 1).ofLp ⬝ᵥ
          ((((fourierMat N)ᵀ * (fourierDiffMat N)ᵀ * fourierWeightMat N * fourierMat N) ⊗ₖ
            (1 : Matrix (Fin n) (Fin n) ℝ)) *ᵥ (orbitCollocStack o N φ_tail 1).ofLp)) :=
      torusIntegral_smul (-(2 * N + 1 : ℝ)) _
    rw [hsm] at hρ0
    simp only [hκ, Pi.zero_apply, zero_mul, Finset.sum_const_zero, add_zero] at hρ0
    exact mul_left_cancel₀ h2N (by linarith)
  exact ⟨hw_eq, hκ, hode, hbc, hS_norm, hphase_tail, hphase_head⟩

/-- **Proposition A.6** (`\label{prop:discrete}`, `AhsanDankowiczKuehn.tex`, lines 1275–1320):
equivalence between stationarity of `discretizedTimeLagrangian` (resp. general
`discretizedConstraintLagrangian`) and the discretized quasiperiodic adjoint BVP `(1283)–(1298)`. -/
theorem exists_discretizedLagrangianStationary_iff {n m : ℕ}
    (o : QuasiperiodicTorus n (m + 1)) (N : ℕ)
    (hγ_trig : ∀ φ_tail t, IsTrigPoly N (fun φ₁ ↦ o.γ (Fin.cons φ₁ φ_tail) t))
    {obj_d : ℝ → (Fin (m + 1) → ℝ) → ℝ} {dS : ℝ} {dϱ : Fin (m + 1) → ℝ}
    (hobj : ∀ (δS : ℝ) (δϱ : Fin (m + 1) → ℝ),
      HasDerivAt (fun ε : ℝ ↦ obj_d (o.T + ε * δS) (o.ρ + ε • δϱ))
        ((2 * N + 1 : ℝ) * (dS * δS + ∑ i : Fin (m + 1), dϱ i * δϱ i)) 0)
    {h : Fin (m + 2) → EuclideanSpace ℝ (Fin n) → ℝ} (hh : ∀ c, ContDiff ℝ 1 (h c))
    (hh_trans : IsUnit (phaseTransversalityMat o h))
    {M : (Fin m → ℝ) → ℝ → EuclideanSpace ℝ (Fin (2 * N + 1) × Fin n)}
    (hM : ContDiff ℝ 1 (Function.uncurry M)) (hM_per : ∀ t, IsZPeriodic (fun φ_tail ↦ M φ_tail t)) :
    (∃ (w : (Fin m → ℝ) → EuclideanSpace ℝ (Fin (2 * N + 1) × Fin n)) (κ : Fin (m + 2) → ℝ),
      Continuous w ∧ IsZPeriodic w ∧ IsDiscretizedLagrangianStationary o N obj_d h M w κ) ↔
    (∀ φ_tail, ∀ t ∈ Set.Icc (0 : ℝ) 1,
      HasDerivAt (M φ_tail) (-(Matrix.toEuclideanCLM (𝕜 := ℝ) (nodalVarCoeff o N φ_tail t)ᵀ
        (M φ_tail t))) t) ∧
    (∀ φ_tail, Matrix.toEuclideanCLM (𝕜 := ℝ)
        ((fourierMat N) ⊗ₖ (1 : Matrix (Fin n) (Fin n) ℝ)) (M φ_tail 1) =
      Matrix.toEuclideanCLM (𝕜 := ℝ)
        ((fourierRotMat N (o.ρ 0) * fourierMat N) ⊗ₖ (1 : Matrix (Fin n) (Fin n) ℝ))
        (M (φ_tail + Fin.tail o.ρ) 0)) ∧
    ((1 / (2 * N + 1 : ℝ)) * torusIntegral (fun φ_tail ↦ ⟪M φ_tail 1,
      nodalStack N n (fun j ↦ o.derivTime (Fin.cons (collocationNode N j) φ_tail) 1)⟫) =
      o.T * dS) ∧
    (∀ i : Fin m, (1 / (2 * N + 1 : ℝ)) * torusIntegral (fun φ_tail ↦
      ⟪M φ_tail 1, nodalStack N n (fun j ↦
        o.derivPhase i.succ (Fin.cons (collocationNode N j) φ_tail) 1)⟫) = -dϱ i.succ) ∧
    (torusIntegral (fun φ_tail ↦
      (M φ_tail 1).ofLp ⬝ᵥ
        ((((fourierMat N)ᵀ * (fourierDiffMat N)ᵀ * fourierWeightMat N * fourierMat N) ⊗ₖ
          (1 : Matrix (Fin n) (Fin n) ℝ)) *ᵥ (orbitCollocStack o N φ_tail 1).ofLp)) = dϱ 0) := by
  have h2N : (2 * N + 1 : ℝ) ≠ 0 := by positivity
  let FMat := (fourierMat N) ⊗ₖ (1 : Matrix (Fin n) (Fin n) ℝ)
  let FiMat := (fourierInvMat N) ⊗ₖ (1 : Matrix (Fin n) (Fin n) ℝ)
  let RMat := (fourierRotMat N (o.ρ 0) * fourierMat N) ⊗ₖ (1 : Matrix (Fin n) (Fin n) ℝ)
  constructor
  · rintro ⟨w, κ, hw_cont, hw_per, hstat⟩
    exact (discretizedLagrangianStationary_multipliers o N hγ_trig hobj hh hh_trans hM hM_per
      hw_cont hw_per hstat).2.2
  · rintro ⟨hode, hbc, hS_norm, hphase_tail, hphase_head⟩
    let w : (Fin m → ℝ) → EuclideanSpace ℝ (Fin (2 * N + 1) × Fin n) := fun φ_tail ↦
      Matrix.toEuclideanCLM (𝕜 := ℝ) FiMatᵀ (M φ_tail 1)
    have hw_cont : Continuous w := (Matrix.toEuclideanCLM (𝕜 := ℝ) FiMatᵀ).continuous.comp
      (hM.continuous.comp (continuous_id.prodMk continuous_const))
    have hw_per : IsZPeriodic w := fun k φ_tail ↦ by
      have hm1 : M (φ_tail + fun i ↦ (k i : ℝ)) 1 = M φ_tail 1 := hM_per 1 k φ_tail
      dsimp [w]; rw [hm1]
    refine ⟨w, 0, hw_cont, hw_per, fun δΞ δS δϱ hδΞ hδΞ_per ↦
      (discretizedConstraintLagrangian_gateaux o N hh hM hw_cont 0 hδΞ
        (hobj δS δϱ)).congr_deriv ?_⟩
    have hwF : ∀ φ_tail, Matrix.toEuclideanCLM (𝕜 := ℝ) FMatᵀ (w φ_tail) = M φ_tail 1 :=
      fun φ_tail ↦ by
        dsimp [w]; rw [toEuclideanCLM_prod_mul, ← Matrix.transpose_mul,
          fourierInv_kronecker_mul_fourier N n, Matrix.transpose_one, map_one,
          one_apply_eq_self]
    have hwR : ∀ φ_tail, Matrix.toEuclideanCLM (𝕜 := ℝ) RMatᵀ (w (φ_tail - Fin.tail o.ρ)) =
        M φ_tail 0 := fun φ_tail ↦ by
      have hbc' := hbc (φ_tail - Fin.tail o.ρ); rw [sub_add_cancel] at hbc'
      have h_el := (discretized_bc_elim (o.ρ 0) (M (φ_tail - Fin.tail o.ρ) 1) (M φ_tail 0)).mp hbc'
      simpa only [w, FiMat, RMat, kronecker_one_transpose] using h_el
    have hel := (torus_eulerLagrange_iff
      (continuous_nodalVarCoeff o N) (isZPeriodic_nodalVarCoeff o N) hM hM_per
      (b₁ := fun φ_tail ↦ Matrix.toEuclideanCLM (𝕜 := ℝ) FMatᵀ (w φ_tail))
      ((Matrix.toEuclideanCLM (𝕜 := ℝ) FMatᵀ).continuous.comp hw_cont)
      (fun k φ_tail ↦ by dsimp; rw [hw_per k φ_tail])
      (b₀ := fun φ_tail ↦ Matrix.toEuclideanCLM (𝕜 := ℝ) RMatᵀ (w (φ_tail - Fin.tail o.ρ)))
      ((Matrix.toEuclideanCLM (𝕜 := ℝ) RMatᵀ).continuous.comp
        (hw_cont.comp (continuous_id.sub continuous_const)))
      (fun k φ_tail ↦ by
        have hw' := hw_per.comp_sub (Fin.tail o.ρ) k φ_tail; dsimp at hw' ⊢; rw [hw'])).mpr
      ⟨hode, hwF, hwR⟩ δΞ hδΞ hδΞ_per
    have hM_f : torusIntegral (fun φ_tail ↦ ∫ t in (0 : ℝ)..1,
        ⟪M φ_tail t, nodalF o.f N (orbitCollocStack o N φ_tail t)⟫) = (2 * N + 1 : ℝ) * dS := by
      have h0 : torusIntegral (fun φ_tail ↦ ⟪M φ_tail 1, nodalStack N n (fun j ↦
          o.derivTime (Fin.cons (collocationNode N j) φ_tail) 1)⟫) =
          (2 * N + 1 : ℝ) * (o.T * dS) := by field_simp [h2N] at hS_norm ⊢; exact hS_norm
      refine mul_left_cancel₀ o.hT.ne' ?_; rw [← discretized_time_norm_eq o hode, h0]; ring
    have hhead_term : δϱ 0 * torusIntegral (fun φ_tail ↦ ⟪w φ_tail,
        Matrix.toEuclideanCLM (𝕜 := ℝ)
          ((fourierRotMat N (o.ρ 0) * fourierDiffMat N * fourierMat N) ⊗ₖ
            (1 : Matrix (Fin n) (Fin n) ℝ)) (orbitCollocStack o N (φ_tail + Fin.tail o.ρ) 0)⟫) =
        -(2 * N + 1 : ℝ) * (dϱ 0 * δϱ 0) := by
      have hph_eq : ∀ φ_tail, ⟪w φ_tail, Matrix.toEuclideanCLM (𝕜 := ℝ)
          ((fourierRotMat N (o.ρ 0) * fourierDiffMat N * fourierMat N) ⊗ₖ
            (1 : Matrix (Fin n) (Fin n) ℝ)) (orbitCollocStack o N (φ_tail + Fin.tail o.ρ) 0)⟫ =
          -(2 * N + 1 : ℝ) * ((M φ_tail 1).ofLp ⬝ᵥ
            ((((fourierMat N)ᵀ * (fourierDiffMat N)ᵀ * fourierWeightMat N * fourierMat N) ⊗ₖ
              (1 : Matrix (Fin n) (Fin n) ℝ)) *ᵥ (orbitCollocStack o N φ_tail 1).ofLp)) := by
        intro φ_tail
        simp only [w, FiMat, kronecker_one_transpose]
        exact discretized_phase_head_pair o hγ_trig (M φ_tail 1) φ_tail
      simp_rw [hph_eq]
      rw [show (fun φ_tail ↦ -(2 * N + 1 : ℝ) * ((M φ_tail 1).ofLp ⬝ᵥ
          ((((fourierMat N)ᵀ * (fourierDiffMat N)ᵀ * fourierWeightMat N * fourierMat N) ⊗ₖ
            (1 : Matrix (Fin n) (Fin n) ℝ)) *ᵥ (orbitCollocStack o N φ_tail 1).ofLp))) =
          fun φ_tail ↦ (-(2 * N + 1 : ℝ)) • ((M φ_tail 1).ofLp ⬝ᵥ
          ((((fourierMat N)ᵀ * (fourierDiffMat N)ᵀ * fourierWeightMat N * fourierMat N) ⊗ₖ
            (1 : Matrix (Fin n) (Fin n) ℝ)) *ᵥ (orbitCollocStack o N φ_tail 1).ofLp)) from rfl,
        torusIntegral_smul, smul_eq_mul, hphase_head]; ring
    have htail_sum : ∑ i : Fin m, δϱ i.succ * torusIntegral (fun φ_tail ↦ ⟪w φ_tail,
        Matrix.toEuclideanCLM (𝕜 := ℝ) RMat (nodalStack N n (fun j ↦
          o.derivPhase i.succ (Fin.cons (collocationNode N j) (φ_tail + Fin.tail o.ρ)) 0))⟫) =
        -(2 * N + 1 : ℝ) * ∑ i : Fin m, dϱ i.succ * δϱ i.succ := by
      rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun i _ ↦ ?_
      have hpt_eq : ∀ φ_tail, ⟪w φ_tail, Matrix.toEuclideanCLM (𝕜 := ℝ) RMat (nodalStack N n
          (fun j ↦ o.derivPhase i.succ
            (Fin.cons (collocationNode N j) (φ_tail + Fin.tail o.ρ)) 0))⟫ =
          ⟪M φ_tail 1, nodalStack N n (fun j ↦
            o.derivPhase i.succ (Fin.cons (collocationNode N j) φ_tail) 1)⟫ := fun φ_tail ↦ by
        simp only [w, FiMat, kronecker_one_transpose, RMat]
        exact discretized_phase_tail_pair o hγ_trig (M φ_tail 1) i φ_tail
      simp_rw [hpt_eq]
      have hi := hphase_tail i
      have h0 : torusIntegral (fun φ_tail ↦ ⟪M φ_tail 1, nodalStack N n (fun j ↦
          o.derivPhase i.succ (Fin.cons (collocationNode N j) φ_tail) 1)⟫) =
          -(2 * N + 1 : ℝ) * dϱ i.succ := by field_simp [h2N] at hi; linarith
      rw [h0]; ring
    rw [Fin.sum_univ_succ]
    simp only [Pi.zero_apply, zero_mul, Finset.sum_const_zero, add_zero, hM_f, hhead_term,
      discretized_bdry_shift o.ρ hw_cont hw_per hδΞ hδΞ_per]
    have htail_sum' : ∑ i : Fin m, δϱ i.succ * torusIntegral (fun φ_tail ↦ ⟪w φ_tail,
        Matrix.toEuclideanCLM (𝕜 := ℝ) RMat (nodalStack N n (fun j ↦
          o.derivPhase i.succ (Fin.cons (collocationNode N j) (φ_tail + Fin.tail o.ρ)) 0))⟫) =
        -(2 * N + 1 : ℝ) * ∑ i : Fin m, dϱ i.succ * δϱ i.succ := htail_sum
    rw [htail_sum']
    linarith [hel]

/-- **Proposition A.6** specialized to `discretizedTimeLagrangian` (`(2N + 1) * Real.log S`). -/
theorem exists_discretizedTimeLagrangianStationary_iff {n m : ℕ}
    (o : QuasiperiodicTorus n (m + 1)) (N : ℕ)
    (hγ_trig : ∀ φ_tail t, IsTrigPoly N (fun φ₁ ↦ o.γ (Fin.cons φ₁ φ_tail) t))
    {h : Fin (m + 2) → EuclideanSpace ℝ (Fin n) → ℝ} (hh : ∀ c, ContDiff ℝ 1 (h c))
    (hh_trans : IsUnit (phaseTransversalityMat o h))
    {M : (Fin m → ℝ) → ℝ → EuclideanSpace ℝ (Fin (2 * N + 1) × Fin n)}
    (hM : ContDiff ℝ 1 (Function.uncurry M)) (hM_per : ∀ t, IsZPeriodic (fun φ_tail ↦ M φ_tail t)) :
    (∃ (w : (Fin m → ℝ) → EuclideanSpace ℝ (Fin (2 * N + 1) × Fin n)) (κ : Fin (m + 2) → ℝ),
      Continuous w ∧ IsZPeriodic w ∧
        IsDiscretizedLagrangianStationary o N (fun S _ ↦ (2 * N + 1 : ℝ) * Real.log S) h M w κ) ↔
    (∀ φ_tail, ∀ t ∈ Set.Icc (0 : ℝ) 1,
      HasDerivAt (M φ_tail) (-(Matrix.toEuclideanCLM (𝕜 := ℝ) (nodalVarCoeff o N φ_tail t)ᵀ
        (M φ_tail t))) t) ∧
    (∀ φ_tail, Matrix.toEuclideanCLM (𝕜 := ℝ)
        ((fourierMat N) ⊗ₖ (1 : Matrix (Fin n) (Fin n) ℝ)) (M φ_tail 1) =
      Matrix.toEuclideanCLM (𝕜 := ℝ)
        ((fourierRotMat N (o.ρ 0) * fourierMat N) ⊗ₖ (1 : Matrix (Fin n) (Fin n) ℝ))
        (M (φ_tail + Fin.tail o.ρ) 0)) ∧
    ((1 / (2 * N + 1 : ℝ)) * torusIntegral (fun φ_tail ↦ ⟪M φ_tail 1,
      nodalStack N n (fun j ↦ o.derivTime (Fin.cons (collocationNode N j) φ_tail) 1)⟫) = 1) ∧
    (∀ i : Fin m, (1 / (2 * N + 1 : ℝ)) * torusIntegral (fun φ_tail ↦
      ⟪M φ_tail 1, nodalStack N n (fun j ↦
        o.derivPhase i.succ (Fin.cons (collocationNode N j) φ_tail) 1)⟫) = 0) ∧
    (torusIntegral (fun φ_tail ↦
      (M φ_tail 1).ofLp ⬝ᵥ
        ((((fourierMat N)ᵀ * (fourierDiffMat N)ᵀ * fourierWeightMat N * fourierMat N) ⊗ₖ
          (1 : Matrix (Fin n) (Fin n) ℝ)) *ᵥ (orbitCollocStack o N φ_tail 1).ofLp)) = 0) := by
  have hobj : ∀ (δS : ℝ) (δϱ : Fin (m + 1) → ℝ),
      HasDerivAt (fun ε : ℝ ↦ (2 * N + 1 : ℝ) * Real.log (o.T + ε * δS))
        ((2 * N + 1 : ℝ) * ((o.T)⁻¹ * δS + ∑ i : Fin (m + 1), (0 : ℝ) * δϱ i)) 0 := fun δS _ ↦ by
    have hlin : HasDerivAt (fun ε : ℝ ↦ o.T + ε * δS) δS 0 := by
      simpa using ((hasDerivAt_id (0 : ℝ)).mul_const δS).const_add o.T
    exact ((hlin.log (by simpa using o.hT.ne')).const_mul (2 * N + 1 : ℝ)).congr_deriv
      (by simp [div_eq_inv_mul])
  simpa [mul_inv_cancel₀ o.hT.ne'] using
    exists_discretizedLagrangianStationary_iff o N hγ_trig
      (obj_d := fun S _ ↦ (2 * N + 1 : ℝ) * Real.log S) (dS := (o.T)⁻¹) (dϱ := 0) hobj hh
      hh_trans hM hM_per

/-- **Corollary A.7** (`AhsanDankowiczKuehn.tex`, lines 1322–1324):
replacing `(2N + 1) * Real.log S` by `-(2N + 1) * ϱ idx` characterizes the `idx`-th discretized
phase-adjoint BVP. -/
theorem exists_discretizedPhaseLagrangianStationary_iff {n m : ℕ}
    (o : QuasiperiodicTorus n (m + 1)) (N : ℕ) (idx : Fin (m + 1))
    (hγ_trig : ∀ φ_tail t, IsTrigPoly N (fun φ₁ ↦ o.γ (Fin.cons φ₁ φ_tail) t))
    {h : Fin (m + 2) → EuclideanSpace ℝ (Fin n) → ℝ} (hh : ∀ c, ContDiff ℝ 1 (h c))
    (hh_trans : IsUnit (phaseTransversalityMat o h))
    {M : (Fin m → ℝ) → ℝ → EuclideanSpace ℝ (Fin (2 * N + 1) × Fin n)}
    (hM : ContDiff ℝ 1 (Function.uncurry M)) (hM_per : ∀ t, IsZPeriodic (fun φ_tail ↦ M φ_tail t)) :
    (∃ (w : (Fin m → ℝ) → EuclideanSpace ℝ (Fin (2 * N + 1) × Fin n)) (κ : Fin (m + 2) → ℝ),
      Continuous w ∧ IsZPeriodic w ∧
        IsDiscretizedLagrangianStationary o N (fun _ ϱ ↦ -(2 * N + 1 : ℝ) * ϱ idx) h M w κ) ↔
    (∀ φ_tail, ∀ t ∈ Set.Icc (0 : ℝ) 1,
      HasDerivAt (M φ_tail) (-(Matrix.toEuclideanCLM (𝕜 := ℝ) (nodalVarCoeff o N φ_tail t)ᵀ
        (M φ_tail t))) t) ∧
    (∀ φ_tail, Matrix.toEuclideanCLM (𝕜 := ℝ)
        ((fourierMat N) ⊗ₖ (1 : Matrix (Fin n) (Fin n) ℝ)) (M φ_tail 1) =
      Matrix.toEuclideanCLM (𝕜 := ℝ)
        ((fourierRotMat N (o.ρ 0) * fourierMat N) ⊗ₖ (1 : Matrix (Fin n) (Fin n) ℝ))
        (M (φ_tail + Fin.tail o.ρ) 0)) ∧
    ((1 / (2 * N + 1 : ℝ)) * torusIntegral (fun φ_tail ↦ ⟪M φ_tail 1,
      nodalStack N n (fun j ↦ o.derivTime (Fin.cons (collocationNode N j) φ_tail) 1)⟫) = 0) ∧
    (∀ i : Fin m, (1 / (2 * N + 1 : ℝ)) * torusIntegral (fun φ_tail ↦
      ⟪M φ_tail 1, nodalStack N n (fun j ↦
        o.derivPhase i.succ (Fin.cons (collocationNode N j) φ_tail) 1)⟫) =
      if i.succ = idx then 1 else 0) ∧
    (torusIntegral (fun φ_tail ↦
      (M φ_tail 1).ofLp ⬝ᵥ
        ((((fourierMat N)ᵀ * (fourierDiffMat N)ᵀ * fourierWeightMat N * fourierMat N) ⊗ₖ
          (1 : Matrix (Fin n) (Fin n) ℝ)) *ᵥ (orbitCollocStack o N φ_tail 1).ofLp)) =
      if (0 : Fin (m + 1)) = idx then -1 else 0) := by
  let dϱ : Fin (m + 1) → ℝ := Pi.single (M := fun _ : Fin (m + 1) ↦ ℝ) idx (-1 : ℝ)
  have hobj : ∀ (δS : ℝ) (δϱ : Fin (m + 1) → ℝ),
      HasDerivAt (fun ε : ℝ ↦ -(2 * N + 1 : ℝ) * (o.ρ + ε • δϱ) idx)
        ((2 * N + 1 : ℝ) * ((0 : ℝ) * δS + ∑ j : Fin (m + 1), dϱ j * δϱ j)) 0 := fun _ δϱ ↦ by
    have hsum : ∑ j : Fin (m + 1), dϱ j * δϱ j = -δϱ idx := by simp [dϱ, Pi.single_apply]
    rw [show (fun ε : ℝ ↦ -(2 * N + 1 : ℝ) * (o.ρ + ε • δϱ) idx) =
        fun ε ↦ -(2 * N + 1 : ℝ) * o.ρ idx + ε * ((2 * N + 1 : ℝ) * (-δϱ idx)) from
      funext fun _ ↦ by simp; ring, zero_mul, zero_add, hsum]
    simpa using ((hasDerivAt_id (0 : ℝ)).mul_const ((2 * N + 1 : ℝ) * (-δϱ idx))).const_add
      (-(2 * N + 1 : ℝ) * o.ρ idx)
  rw [exists_discretizedLagrangianStationary_iff o N hγ_trig
    (obj_d := fun _ ϱ ↦ -(2 * N + 1 : ℝ) * ϱ idx) (dS := 0) (dϱ := dϱ) hobj hh hh_trans hM
    hM_per]
  refine and_congr_right fun _ ↦ and_congr_right fun _ ↦ ?_
  refine and_congr (by simp) (and_congr ?_ ?_)
  · refine forall_congr' fun i ↦ ?_
    by_cases h : i.succ = idx <;> simp [dϱ, h]
  · by_cases h : (0 : Fin (m + 1)) = idx <;> simp [dϱ, h]

end DiscreteAdjoint

end Papers.arxiv_2404_13429
