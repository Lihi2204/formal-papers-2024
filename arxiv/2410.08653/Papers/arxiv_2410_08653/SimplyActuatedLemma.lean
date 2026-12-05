module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Adan Moran-MacDonald, Manfredi Maggiore,
   Xingbo Wang, "From gymnastics to virtual nonholonomic constraints: energy injection,
   dissipation, and regulation for the acrobot", arXiv:2410.08653 (v1),
   https://arxiv.org/abs/2410.08653, DOI: https://doi.org/10.1109/TCST.2023.3294065. Original
   paper copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.Calculus.FDeriv.Basic
public import Mathlib.Data.Matrix.ColumnRowPartitioned
public import Mathlib.LinearAlgebra.Matrix.Kronecker
public import Papers.arxiv_2410_08653.Defs

import PaperLib.NumericalAnalysis.LinearAlgebra.RankReduction.UnitarySVD
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.FDeriv.Add
import Mathlib.Analysis.Calculus.FDeriv.Linear
import Mathlib.Analysis.Calculus.FDeriv.Mul
import Mathlib.Analysis.Calculus.FDeriv.Prod
import Mathlib.LinearAlgebra.Matrix.Rank

/-!
# Matrix Calculus, Forced Hamilton Equations, and Feedback Normalization

This module formalizes matrix-gradient Kronecker notation, forced mechanical Hamiltonian
dynamics (`IsMechHamiltonianCurve`), left semi-orthogonal feedback normalization
(`lemma:B-orthogonal`, `exists_feedback_leftSemiOrthogonal`), and full-rank left annihilator
construction (`exists_leftAnnihilator_fullRank`, `boldMatrix`) from Section 1 (Notation) and
Section 3.1 of Moran-MacDonald, Maggiore, and Wang (`arXiv:2410.08653v1`).

## Main declarations

* `vecGrad`, `matGrad`, `kroneckerGradQuadratic`, `stackRows`: coordinate and matrix gradients,
  Kronecker-product expansion of quadratic kinetic-energy derivatives, and row stacking.
* `IsMechHamiltonianCurve`, `isMechHamiltonianCurve_iff_fullDynamics`: forced Hamilton equations
  and Kronecker-product equations of motion on `ConfigSpace isAngle`.
* `exists_feedback_leftSemiOrthogonal`: Lemma 1 (`lemma:B-orthogonal`).
* `exists_leftAnnihilator_fullRank`, `boldMatrix`: left annihilator and augmented coordinate
  transformation matrix infrastructure.

## Formalization notes

All results are proved under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).
-/

public section

namespace Papers.arxiv_2410_08653

open Filter
open scoped ContDiff Kronecker Manifold Matrix Matrix.Norms.Elementwise Topology

/-! ### 2. Matrix Calculus, Kronecker Product, and Row Stacking -/

section MatrixCalculus

/-- Coordinate gradient vector `∇_x f(x) = [∂f/∂x₁, …, ∂f/∂xₘ]ᵀ` of a scalar function
`f : (Fin m → ℝ) → ℝ`. -/
noncomputable def vecGrad {m : ℕ} (f : (Fin m → ℝ) → ℝ) (x : Fin m → ℝ) : Fin m → ℝ :=
  fun i ↦ fderiv ℝ f x (Pi.single i 1)

/-- Definitional expansion of `vecGrad`. -/
theorem vecGrad_def {m : ℕ} (f : (Fin m → ℝ) → ℝ) (x : Fin m → ℝ) :
    vecGrad f x = fun i ↦ fderiv ℝ f x (Pi.single i 1) := by
  rfl

@[simp]
theorem vecGrad_apply {m : ℕ} (f : (Fin m → ℝ) → ℝ) (x : Fin m → ℝ) (i : Fin m) :
    vecGrad f x i = fderiv ℝ f x (Pi.single i 1) := by
  rfl

theorem fderiv_apply_eq_dotProduct_vecGrad {m : ℕ} (f : (Fin m → ℝ) → ℝ) (x v : Fin m → ℝ) :
    fderiv ℝ f x v = dotProduct (vecGrad f x) v := by
  have hv : v = ∑ i : Fin m, v i • Pi.single i (1 : ℝ) := by
    ext j
    simp [Pi.single_apply]
  conv_lhs => rw [hv]
  rw [map_sum]
  simp only [map_smul, smul_eq_mul, dotProduct, vecGrad_apply]
  exact Finset.sum_congr rfl fun i _ ↦ mul_comm _ _

/-- Stacked block matrix of partial derivatives `∇_q A(q) = [∂A/∂q₁; …; ∂A/∂qₘ] ∈ ℝ^{mn × n}`
for a matrix-valued map `A : (Fin m → ℝ) → Matrix (Fin n) (Fin n) ℝ`. -/
noncomputable def matGrad {m n : ℕ} (A : (Fin m → ℝ) → Matrix (Fin n) (Fin n) ℝ)
    (q : Fin m → ℝ) : Matrix (Fin m × Fin n) (Fin n) ℝ :=
  Matrix.of fun ir c ↦ fderiv ℝ (fun x ↦ A x ir.2 c) q (Pi.single ir.1 1)

/-- Definitional expansion of `matGrad`. -/
theorem matGrad_def {m n : ℕ} (A : (Fin m → ℝ) → Matrix (Fin n) (Fin n) ℝ)
    (q : Fin m → ℝ) :
    matGrad A q = Matrix.of fun ir c ↦ fderiv ℝ (fun x ↦ A x ir.2 c) q (Pi.single ir.1 1) := by
  rfl

@[simp]
theorem matGrad_apply {m n : ℕ} (A : (Fin m → ℝ) → Matrix (Fin n) (Fin n) ℝ)
    (q : Fin m → ℝ) (i : Fin m) (r c : Fin n) :
    matGrad A q (i, r) c = fderiv ℝ (fun x ↦ A x r c) q (Pi.single i 1) := by
  rfl

/-- Kronecker-product expansion for the gradient of a matrix quadratic form:
`∂/∂qᵢ ((1/2) pᵀ A(q) p) = (1/2) ((Iₘ ⊗ pᵀ) ∇_q A(q) p)ᵢ`. -/
theorem kroneckerGradQuadratic {m n : ℕ}
    (A : (Fin m → ℝ) → Matrix (Fin n) (Fin n) ℝ) (q : Fin m → ℝ) (p : Fin n → ℝ)
    (hA : ∀ r c, DifferentiableAt ℝ (fun x ↦ A x r c) q) (i : Fin m) :
    fderiv ℝ (fun x ↦ (1 / 2 : ℝ) * dotProduct p (A x *ᵥ p)) q (Pi.single i 1) =
      (1 / 2 : ℝ) *
        ((((1 : Matrix (Fin m) (Fin m) ℝ) ⊗ₖ Matrix.replicateRow (Fin 1) p) *
          matGrad A q) *ᵥ p) (i, 0) := by
  have hfun : (fun x ↦ (1 / 2 : ℝ) * dotProduct p (A x *ᵥ p)) =
      fun x ↦ (1 / 2 : ℝ) * ∑ r : Fin n, ∑ c : Fin n, p r * A x r c * p c := by
    funext x
    congr 1
    simp [dotProduct, Matrix.mulVec, Finset.mul_sum, mul_assoc]
  have hrc : ∀ r c : Fin n, HasFDerivAt (fun x ↦ p r * A x r c * p c)
      ((p r * p c) • fderiv ℝ (fun x ↦ A x r c) q) q := fun r c ↦ by
    refine (((hA r c).hasFDerivAt.const_mul (p r)).mul_const (p c)).congr_fderiv ?_
    ext v
    simp only [smul_apply, smul_eq_mul]
    ring
  have hfderiv : HasFDerivAt (fun x ↦ (1 / 2 : ℝ) * dotProduct p (A x *ᵥ p))
      ((1 / 2 : ℝ) • ∑ r : Fin n, ∑ c : Fin n,
        (p r * p c) • fderiv ℝ (fun x ↦ A x r c) q) q := by
    rw [hfun]
    exact (HasFDerivAt.fun_sum fun r _ ↦ HasFDerivAt.fun_sum fun c _ ↦ hrc r c).const_mul _
  rw [hfderiv.fderiv]
  simp only [smul_apply, sum_apply, smul_eq_mul, Matrix.mulVec, dotProduct, Matrix.mul_apply,
    Fintype.sum_prod_type, Matrix.kronecker_apply, Matrix.one_apply, Matrix.replicateRow_apply,
    matGrad_apply]
  congr 1
  calc
    ∑ r : Fin n, ∑ c : Fin n, p r * p c * fderiv ℝ (fun x ↦ A x r c) q (Pi.single i 1)
        = ∑ c : Fin n, (∑ r : Fin n, p r * fderiv ℝ (fun x ↦ A x r c) q (Pi.single i 1)) *
            p c := by
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun c _ ↦ ?_
          rw [Finset.sum_mul]
          exact Finset.sum_congr rfl fun r _ ↦ by ring
    _ = ∑ c : Fin n, (∑ x : Fin m, ∑ r : Fin n,
          (if i = x then (1 : ℝ) else 0) * p r *
            fderiv ℝ (fun y ↦ A y r c) q (Pi.single x 1)) * p c := by
          refine Finset.sum_congr rfl fun c _ ↦ ?_
          congr 1
          rw [Finset.sum_eq_single i]
          · simp
          · intro b _ hb
            simp [hb.symm]
          · intro hi
            exact absurd (Finset.mem_univ i) hi

/-- Stack a `p × c` matrix on top of an `r × c` matrix as a `(p + r) × c` matrix `[A; B]`. -/
def stackRows {p r c : ℕ} (A : Matrix (Fin p) (Fin c) ℝ) (B : Matrix (Fin r) (Fin c) ℝ) :
    Matrix (Fin (p + r)) (Fin c) ℝ :=
  (Matrix.fromRows A B).submatrix finSumFinEquiv.symm id

/-- Definitional expansion of `stackRows`. -/
theorem stackRows_def {p r c : ℕ} (A : Matrix (Fin p) (Fin c) ℝ)
    (B : Matrix (Fin r) (Fin c) ℝ) :
    stackRows A B = (Matrix.fromRows A B).submatrix finSumFinEquiv.symm id := by
  rfl

@[simp]
theorem stackRows_apply_castAdd {p r c : ℕ} (A : Matrix (Fin p) (Fin c) ℝ)
    (B : Matrix (Fin r) (Fin c) ℝ) (i : Fin p) (j : Fin c) :
    stackRows A B (Fin.castAdd r i) j = A i j := by
  simp [stackRows_def, finSumFinEquiv_symm_apply_castAdd]

@[simp]
theorem stackRows_apply_natAdd {p r c : ℕ} (A : Matrix (Fin p) (Fin c) ℝ)
    (B : Matrix (Fin r) (Fin c) ℝ) (i : Fin r) (j : Fin c) :
    stackRows A B (Fin.natAdd p i) j = B i j := by
  simp [stackRows_def, finSumFinEquiv_symm_apply_natAdd]

@[simp]
theorem stackRows_mul {p r c d : ℕ} (A : Matrix (Fin p) (Fin c) ℝ)
    (B : Matrix (Fin r) (Fin c) ℝ) (C : Matrix (Fin c) (Fin d) ℝ) :
    stackRows A B * C = stackRows (A * C) (B * C) := by
  ext i j
  obtain ⟨s, rfl⟩ := finSumFinEquiv.surjective i
  cases s with
  | inl a => simp [finSumFinEquiv_apply_left, Matrix.mul_apply]
  | inr b => simp [finSumFinEquiv_apply_right, Matrix.mul_apply]

theorem stackRows_mulVec_castAdd {p r c : ℕ} (A : Matrix (Fin p) (Fin c) ℝ)
    (B : Matrix (Fin r) (Fin c) ℝ) (x : Fin c → ℝ) (i : Fin p) :
    (stackRows A B *ᵥ x) (Fin.castAdd r i) = (A *ᵥ x) i := by
  simp [Matrix.mulVec, dotProduct]

theorem stackRows_mulVec_natAdd {p r c : ℕ} (A : Matrix (Fin p) (Fin c) ℝ)
    (B : Matrix (Fin r) (Fin c) ℝ) (x : Fin c → ℝ) (i : Fin r) :
    (stackRows A B *ᵥ x) (Fin.natAdd p i) = (B *ᵥ x) i := by
  simp [Matrix.mulVec, dotProduct]

theorem transpose_stackRows_mulVec {p r c : ℕ} (A : Matrix (Fin p) (Fin c) ℝ)
    (B : Matrix (Fin r) (Fin c) ℝ) (v : Fin (p + r) → ℝ) :
    (stackRows A B)ᵀ *ᵥ v =
      Aᵀ *ᵥ (fun i ↦ v (Fin.castAdd r i)) + Bᵀ *ᵥ (fun i ↦ v (Fin.natAdd p i)) := by
  ext j
  simp only [Matrix.mulVec, dotProduct, Matrix.transpose_apply, Pi.add_apply]
  rw [Fin.sum_univ_add]
  simp

end MatrixCalculus

section MechanicalSystem

theorem vecGrad_mechHamiltonianLift_snd {n k : ℕ} {isAngle : Fin n → Bool}
    (S : MechanicalLagrangian n k isAngle) (q p : Fin n → ℝ) :
    vecGrad (fun p' ↦ mechHamiltonianLift S (q, p')) p =
      (S.D (configCover isAngle q))⁻¹ *ᵥ p := by
  let M : Matrix (Fin n) (Fin n) ℝ := (S.D (configCover isAngle q))⁻¹
  let L : (Fin n → ℝ) →L[ℝ] (Fin n → ℝ) := LinearMap.toContinuousLinearMap M.mulVecLin
  let pr : Fin n → ((Fin n → ℝ) →L[ℝ] ℝ) :=
    fun r ↦ ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin n ↦ ℝ) r
  have hSymm : Mᵀ = M := ((S.hD_posDef (configCover isAngle q)).inv.isHermitian).eq
  have hterm : ∀ r : Fin n, HasFDerivAt (fun p' : Fin n → ℝ ↦ p' r * (L p') r)
      (p r • (pr r).comp L + (M *ᵥ p) r • pr r) p := fun r ↦ by
    change HasFDerivAt (fun p' : Fin n → ℝ ↦ pr r p' * ((pr r).comp L) p') _ p
    exact (pr r).hasFDerivAt.mul ((pr r).comp L).hasFDerivAt
  have hsum : HasFDerivAt (fun p' : Fin n → ℝ ↦ (1 / 2 : ℝ) * dotProduct p' (M *ᵥ p') +
      S.P (configCover isAngle q))
      ((1 / 2 : ℝ) • ∑ r : Fin n, (p r • (pr r).comp L + (M *ᵥ p) r • pr r)) p := by
    have heq : (fun p' : Fin n → ℝ ↦ (1 / 2 : ℝ) * dotProduct p' (M *ᵥ p') +
        S.P (configCover isAngle q)) =
        fun p' ↦ (1 / 2 : ℝ) * (∑ r : Fin n, p' r * (L p') r) + S.P (configCover isAngle q) := by
      funext p'
      simp [dotProduct, L]
    rw [heq]
    exact ((HasFDerivAt.fun_sum fun r _ ↦ hterm r).const_mul (1 / 2 : ℝ)).add_const _
  ext i
  rw [vecGrad_apply, mechHamiltonianLift_def]
  simp only [mechHamiltonian_apply] at hsum ⊢
  rw [hsum.fderiv]
  simp only [smul_apply, sum_apply, add_apply, ContinuousLinearMap.comp_apply, pr,
    ContinuousLinearMap.proj_apply, L, LinearMap.coe_toContinuousLinearMap',
    Matrix.mulVecLin_apply, smul_eq_mul, Pi.single_apply]
  have hleft : ∑ r : Fin n, p r * (M *ᵥ Pi.single i (1 : ℝ)) r = (M *ᵥ p) i := by
    have hcol : ∀ r, (M *ᵥ Pi.single i (1 : ℝ)) r = M i r := fun r ↦ by
      rw [Matrix.mulVec_single_one, Matrix.col_apply, ← Matrix.transpose_apply M i r, hSymm]
    simp_rw [hcol, mul_comm (p _)]
    rfl
  have hright : ∑ r : Fin n, (M *ᵥ p) r * (if r = i then (1 : ℝ) else 0) = (M *ᵥ p) i := by
    simp
  rw [Finset.sum_add_distrib, hleft, hright]
  ring

theorem vecGrad_mechHamiltonianLift_fst {n k : ℕ} {isAngle : Fin n → Bool}
    (S : MechanicalLagrangian n k isAngle) (q p : Fin n → ℝ) :
    vecGrad (fun q' ↦ mechHamiltonianLift S (q', p)) q =
      (1 / 2 : ℝ) • (fun i ↦
        ((((1 : Matrix (Fin n) (Fin n) ℝ) ⊗ₖ Matrix.replicateRow (Fin 1) p) *
          matGrad (fun q' ↦ (S.D (configCover isAngle q'))⁻¹) q) *ᵥ p) (i, 0)) +
        vecGrad (S.P ∘ configCover isAngle) q := by
  have hDinv_diff : ∀ r c, DifferentiableAt ℝ (fun q' ↦ (S.D (configCover isAngle q'))⁻¹ r c) q :=
    fun r c ↦ ((contDiff_matrix_iff_entries.mp (contDiff_mechSystem_D_inv S)) r c).differentiable
      (by simp) q
  have hP_diff : DifferentiableAt ℝ (S.P ∘ configCover isAngle) q :=
    S.hP_smooth.differentiable (by simp) q
  have hkin_diff : DifferentiableAt ℝ
      (fun q' ↦ (1 / 2 : ℝ) * dotProduct p ((S.D (configCover isAngle q'))⁻¹ *ᵥ p)) q := by
    have heq : (fun q' ↦ (1 / 2 : ℝ) * dotProduct p ((S.D (configCover isAngle q'))⁻¹ *ᵥ p)) =
        fun q' ↦ (1 / 2 : ℝ) * ∑ r : Fin n, ∑ c : Fin n,
          p r * (S.D (configCover isAngle q'))⁻¹ r c * p c := by
      funext q'
      congr 1
      simp [dotProduct, Matrix.mulVec, Finset.mul_sum, mul_assoc]
    rw [heq]
    exact DifferentiableAt.const_mul (DifferentiableAt.fun_sum fun r _ ↦
      DifferentiableAt.fun_sum fun c _ ↦ ((hDinv_diff r c).const_mul (p r)).mul_const (p c)) _
  ext i
  rw [vecGrad_apply, Pi.add_apply, Pi.smul_apply, smul_eq_mul, vecGrad_apply]
  have hfun : (fun q' ↦ mechHamiltonianLift S (q', p)) =
      (fun q' ↦ (1 / 2 : ℝ) * dotProduct p ((S.D (configCover isAngle q'))⁻¹ *ᵥ p)) +
        (S.P ∘ configCover isAngle) := by
    funext q'
    simp [mechHamiltonianLift_apply, mechHamiltonian_apply]
  rw [hfun, fderiv_add hkin_diff hP_diff, add_apply]
  congr 1
  exact kroneckerGradQuadratic (fun q' ↦ (S.D (configCover isAngle q'))⁻¹) q p hDinv_diff i

/-- Trajectory condition for a forced mechanical system `(q, p)` with input `τ`: near every
time `t₀`, `q` admits a differentiable local lift `qLift` solving Hamilton's equations
`q̇ = ∇_p H`, `ṗ = -∇_q H + B τ`. -/
def IsMechHamiltonianCurve {n k : ℕ} {isAngle : Fin n → Bool}
    (S : MechanicalLagrangian n k isAngle) (q : ℝ → ConfigSpace isAngle) (p : ℝ → (Fin n → ℝ))
    (τ : ℝ → (Fin k → ℝ)) : Prop :=
  ∀ t₀ : ℝ, ∃ qLift : ℝ → (Fin n → ℝ),
    (∀ᶠ t in 𝓝 t₀, configCover isAngle (qLift t) = q t) ∧
    HasDerivAt qLift (vecGrad (fun p' ↦ mechHamiltonianLift S (qLift t₀, p')) (p t₀)) t₀ ∧
    HasDerivAt p
      (-vecGrad (fun q' ↦ mechHamiltonianLift S (q', p t₀)) (qLift t₀) + S.B *ᵥ τ t₀) t₀

/-- Definitional expansion of `IsMechHamiltonianCurve`. -/
theorem isMechHamiltonianCurve_def {n k : ℕ} {isAngle : Fin n → Bool}
    (S : MechanicalLagrangian n k isAngle) (q : ℝ → ConfigSpace isAngle) (p : ℝ → (Fin n → ℝ))
    (τ : ℝ → (Fin k → ℝ)) :
    IsMechHamiltonianCurve S q p τ ↔
      ∀ t₀ : ℝ, ∃ qLift : ℝ → (Fin n → ℝ),
        (∀ᶠ t in 𝓝 t₀, configCover isAngle (qLift t) = q t) ∧
        HasDerivAt qLift (vecGrad (fun p' ↦ mechHamiltonianLift S (qLift t₀, p')) (p t₀)) t₀ ∧
        HasDerivAt p
          (-vecGrad (fun q' ↦ mechHamiltonianLift S (q', p t₀)) (qLift t₀) + S.B *ᵥ τ t₀) t₀ := by
  rfl

/-- Equivalence form of `IsMechHamiltonianCurve`. -/
theorem isMechHamiltonianCurve_iff {n k : ℕ} {isAngle : Fin n → Bool}
    (S : MechanicalLagrangian n k isAngle) (q : ℝ → ConfigSpace isAngle) (p : ℝ → (Fin n → ℝ))
    (τ : ℝ → (Fin k → ℝ)) :
    IsMechHamiltonianCurve S q p τ ↔
      ∀ t₀ : ℝ, ∃ qLift : ℝ → (Fin n → ℝ),
        (∀ᶠ t in 𝓝 t₀, configCover isAngle (qLift t) = q t) ∧
        HasDerivAt qLift (vecGrad (fun p' ↦ mechHamiltonianLift S (qLift t₀, p')) (p t₀)) t₀ ∧
        HasDerivAt p
          (-vecGrad (fun q' ↦ mechHamiltonianLift S (q', p t₀)) (qLift t₀) + S.B *ᵥ τ t₀) t₀ := by
  rfl

/-- Equivalence between Hamilton's equations `IsMechHamiltonianCurve` and the expanded
Kronecker-product mechanical dynamics (`q̇ = D⁻¹(q) p`,
`ṗ = -(1/2)(Iₙ ⊗ pᵀ) ∇_q D⁻¹(q) p - ∇_q P(q) + B τ`). -/
theorem isMechHamiltonianCurve_iff_fullDynamics {n k : ℕ} {isAngle : Fin n → Bool}
    (S : MechanicalLagrangian n k isAngle) (q : ℝ → ConfigSpace isAngle) (p : ℝ → (Fin n → ℝ))
    (τ : ℝ → (Fin k → ℝ)) :
    IsMechHamiltonianCurve S q p τ ↔
      ∀ t₀ : ℝ, ∃ qLift : ℝ → (Fin n → ℝ),
        (∀ᶠ t in 𝓝 t₀, configCover isAngle (qLift t) = q t) ∧
        HasDerivAt qLift ((S.D (q t₀))⁻¹ *ᵥ p t₀) t₀ ∧
        HasDerivAt p
          (-(1 / 2 : ℝ) • (fun i ↦
            ((((1 : Matrix (Fin n) (Fin n) ℝ) ⊗ₖ Matrix.replicateRow (Fin 1) (p t₀)) *
              matGrad (fun q' ↦ (S.D (configCover isAngle q'))⁻¹) (qLift t₀)) *ᵥ
                p t₀) (i, 0)) -
            vecGrad (S.P ∘ configCover isAngle) (qLift t₀) + S.B *ᵥ τ t₀) t₀ := by
  rw [isMechHamiltonianCurve_iff]
  refine forall_congr' fun t₀ ↦ exists_congr fun qLift ↦ and_congr_right fun hcov ↦ ?_
  have hqt₀ : configCover isAngle (qLift t₀) = q t₀ := hcov.self_of_nhds
  have hp' : -vecGrad (fun q' ↦ mechHamiltonianLift S (q', p t₀)) (qLift t₀) + S.B *ᵥ τ t₀ =
      -(1 / 2 : ℝ) • (fun i ↦
        ((((1 : Matrix (Fin n) (Fin n) ℝ) ⊗ₖ Matrix.replicateRow (Fin 1) (p t₀)) *
          matGrad (fun q' ↦ (S.D (configCover isAngle q'))⁻¹) (qLift t₀)) *ᵥ p t₀) (i, 0)) -
        vecGrad (S.P ∘ configCover isAngle) (qLift t₀) + S.B *ᵥ τ t₀ := by
    rw [vecGrad_mechHamiltonianLift_fst]
    ext i
    simp only [Pi.sub_apply, Pi.add_apply, Pi.neg_apply, Pi.smul_apply, smul_eq_mul]
    ring
  rw [vecGrad_mechHamiltonianLift_snd, hqt₀, hp']

end MechanicalSystem

/-! ### 4. Left Semi-Orthogonal Feedback Normalization (Lemma 1) -/

section FeedbackOrthogonalization

/-- **Lemma 1 (`lemma:B-orthogonal`)**: For any full-column-rank matrix `B ∈ ℝ^{n × k}` (`k ≤ n`),
there exists an invertible feedback transformation `T_hat ∈ ℝ^{k × k}` such that `B * T_hat` is
left semi-orthogonal (`(B * T_hat)ᵀ * (B * T_hat) = 1`). -/
theorem exists_feedback_leftSemiOrthogonal {n k : ℕ} (B : Matrix (Fin n) (Fin k) ℝ)
    (hk : k ≤ n) (hB : B.rank = k) :
    ∃ T_hat : Matrix (Fin k) (Fin k) ℝ, IsUnit T_hat ∧ (B * T_hat)ᵀ * (B * T_hat) = 1 := by
  obtain ⟨U, V, σ, hSVD, hσ⟩ := Matrix.exists_unitary_full_svd B
  obtain ⟨_, _, hBeq⟩ := Matrix.isUnitaryFullSVD_iff.mp hSVD
  let Umat : Matrix (Fin n) (Fin n) ℝ := U
  let Vmat : Matrix (Fin k) (Fin k) ℝ := V
  let S : Matrix (Fin n) (Fin k) ℝ := Matrix.rectDiagMatrix (fun i ↦ (σ i : ℝ))
  have hkmin : min n k = k := min_eq_right hk
  have hrank : B.rank = Module.finrank ℝ (LinearMap.range (Matrix.toEuclideanLin B)) := by
    rw [DFunLike.congr_fun Matrix.toEuclideanLin_eq_toLin_orthonormal B]
    exact Matrix.rank_eq_finrank_range_toLin B
      (EuclideanSpace.basisFun (Fin n) ℝ).toBasis (EuclideanSpace.basisFun (Fin k) ℝ).toBasis
  have hs_pos : ∀ i : Fin k, 0 < σ (Fin.cast hkmin.symm i) := fun i ↦ by
    rw [hσ (Fin.cast hkmin.symm i), Fin.val_cast,
      LinearMap.singularValues_pos_iff_lt_finrank_range, ← hrank, hB]
    exact i.2
  let invS : Fin k → ℝ := fun i ↦ (σ (Fin.cast hkmin.symm i))⁻¹
  let T : Matrix (Fin k) (Fin k) ℝ := Matrix.diagonal invS
  have hV_gram_l : Vmat * Vmatᵀ = 1 := by
    rw [← Matrix.conjTranspose_eq_transpose_of_trivial, ← Matrix.star_eq_conjTranspose]
    exact Matrix.mem_unitaryGroup_iff.mp V.2
  have hV_gram : Vmatᵀ * Vmat = 1 := by
    rw [← Matrix.conjTranspose_eq_transpose_of_trivial, ← Matrix.star_eq_conjTranspose]
    exact Matrix.mem_unitaryGroup_iff'.mp V.2
  have hV_unit : IsUnit Vmat := ⟨⟨Vmat, Vmatᵀ, hV_gram_l, hV_gram⟩, rfl⟩
  have hT_unit : IsUnit T := by
    refine ⟨⟨T, Matrix.diagonal (fun i ↦ σ (Fin.cast hkmin.symm i)), ?_, ?_⟩, rfl⟩ <;>
    · ext i j
      by_cases hij : i = j
      · subst hij; simp [T, invS, (hs_pos i).ne']
      · simp [T, hij]
  have hU_gram : Umatᵀ * Umat = 1 := by
    rw [← Matrix.conjTranspose_eq_transpose_of_trivial, ← Matrix.star_eq_conjTranspose]
    exact Matrix.mem_unitaryGroup_iff'.mp U.2
  have hSigma_gram : Sᵀ * S =
      Matrix.diagonal (fun i : Fin k ↦ σ (Fin.cast hkmin.symm i) ^ 2) := by
    rw [← Matrix.conjTranspose_eq_transpose_of_trivial S]
    change (Matrix.rectDiagMatrix (fun i ↦ (σ i : ℝ)))ᴴ *
        Matrix.rectDiagMatrix (fun i ↦ (σ i : ℝ)) = _
    rw [Matrix.conjTranspose_rectDiagMatrix_mul]
    congr 1
    funext j
    split_ifs with hj
    · have hidx : (⟨(j : ℕ), hj⟩ : Fin (min n k)) = Fin.cast hkmin.symm j := Fin.ext rfl
      simp [hidx, sq]
    · exact absurd (hkmin.symm ▸ j.2) hj
  refine ⟨Vmat * T, hV_unit.mul hT_unit, ?_⟩
  have hBT : B * (Vmat * T) = Umat * S * T := by
    rw [hBeq, Matrix.conjTranspose_eq_transpose_of_trivial]
    calc
      Umat * S * Vmatᵀ * (Vmat * T)
          = Umat * S * (Vmatᵀ * Vmat) * T := by simp only [Matrix.mul_assoc]
      _ = Umat * S * T := by rw [hV_gram, Matrix.mul_one]
  calc
    (B * (Vmat * T))ᵀ * (B * (Vmat * T))
        = T * (Sᵀ * (Umatᵀ * Umat) * S) * T := by
          have hT_tr : Tᵀ = T := Matrix.diagonal_transpose invS
          rw [hBT, Matrix.transpose_mul, Matrix.transpose_mul, hT_tr]
          simp only [Matrix.mul_assoc]
    _ = T * (Sᵀ * S) * T := by rw [hU_gram, Matrix.mul_one]
    _ = 1 := by
          rw [hSigma_gram, Matrix.diagonal_mul_diagonal, Matrix.diagonal_mul_diagonal]
          ext i j
          by_cases hij : i = j
          · subst hij; simp [invS, (hs_pos i).ne', sq]
          · simp [hij]

end FeedbackOrthogonalization

/-! ### 5. Left Annihilator and Augmented Transformation Matrix -/

section SimplyActuatedTransform

/-- Existence of a full-rank left annihilator `B^\perp ∈ ℝ^{(n-k) × n}` (`B^\perp B = 0`,
`rank B^\perp = n - k`) for any matrix `B ∈ ℝ^{n × k}` (`k ≤ n`). -/
theorem exists_leftAnnihilator_fullRank {n k : ℕ} (B : Matrix (Fin n) (Fin k) ℝ)
    (hk : k ≤ n) :
    ∃ B_perp : Matrix (Fin (n - k)) (Fin n) ℝ,
      B_perp * B = 0 ∧ B_perp.rank = n - k := by
  obtain ⟨U, V, σ, hSVD, _⟩ := Matrix.exists_unitary_full_svd B
  obtain ⟨_, _, hBeq⟩ := Matrix.isUnitaryFullSVD_iff.mp hSVD
  let Umat : Matrix (Fin n) (Fin n) ℝ := U
  let Vmat : Matrix (Fin k) (Fin k) ℝ := V
  let S : Matrix (Fin n) (Fin k) ℝ := Matrix.rectDiagMatrix (fun i ↦ (σ i : ℝ))
  let idx : Fin (n - k) → Fin n := fun i ↦ ⟨k + i.1, by omega⟩
  have hidx_inj : Function.Injective idx := fun a b h ↦
    Fin.ext (by simpa [idx] using congrArg Fin.val h)
  let B_perp : Matrix (Fin (n - k)) (Fin n) ℝ := Umatᵀ.submatrix idx id
  have hU_gram : Umatᵀ * Umat = 1 := by
    rw [← Matrix.conjTranspose_eq_transpose_of_trivial, ← Matrix.star_eq_conjTranspose]
    exact Matrix.mem_unitaryGroup_iff'.mp U.2
  refine ⟨B_perp, ?_, ?_⟩
  · have hBeval : B = Umat * S * Vmatᵀ := by
      simpa [Umat, Vmat, S, Matrix.conjTranspose_eq_transpose_of_trivial] using hBeq
    have hBU : ∀ i m, (B_perp * Umat) i m = if idx i = m then (1 : ℝ) else 0 := fun i m ↦ by
      simpa [B_perp, Matrix.mul_apply, Matrix.one_apply] using congrFun (congrFun hU_gram (idx i)) m
    have h0 : B_perp * Umat * S = 0 := by
      ext i c
      rw [Matrix.zero_apply, Matrix.mul_apply]
      simp only [hBU]
      rw [Finset.sum_eq_single (idx i)]
      · simp only [↓reduceIte, one_mul, S, Matrix.rectDiagMatrix_apply]
        split_ifs with h
        · exfalso; dsimp [idx] at h; omega
        · rfl
      · intro m _ hm; simp [hm.symm]
      · intro hm; exact absurd (Finset.mem_univ _) hm
    rw [hBeval, ← Matrix.mul_assoc, ← Matrix.mul_assoc, h0, Matrix.zero_mul]
  · have hGram : B_perp * B_perpᵀ = 1 := by
      ext i j
      simpa [B_perp, Matrix.mul_apply, Matrix.transpose_apply, Matrix.one_apply, hidx_inj.eq_iff]
        using congrFun (congrFun hU_gram (idx i)) (idx j)
    have hmul_rank : (B_perp * B_perpᵀ).rank ≤ B_perp.rank := Matrix.rank_mul_le_left _ _
    have hr_le : B_perp.rank ≤ n - k := by simpa using B_perp.rank_le_card_height
    rw [hGram, Matrix.rank_one, Fintype.card_fin] at hmul_rank
    exact le_antisymm hr_le hmul_rank

/-- Augmented matrix `𝐁 = [B^\perp; Bᵀ] ∈ ℝ^{n × n}` built from a left annihilator `B^\perp` and
a left semi-orthogonal input matrix `B`. -/
def boldMatrix {n k : ℕ} (hk : k ≤ n) (B : Matrix (Fin n) (Fin k) ℝ)
    (B_perp : Matrix (Fin (n - k)) (Fin n) ℝ) : Matrix (Fin n) (Fin n) ℝ :=
  (stackRows B_perp Bᵀ).submatrix (Fin.cast (Nat.sub_add_cancel hk).symm) id

/-- Definitional expansion of `boldMatrix`. -/
theorem boldMatrix_def {n k : ℕ} (hk : k ≤ n) (B : Matrix (Fin n) (Fin k) ℝ)
    (B_perp : Matrix (Fin (n - k)) (Fin n) ℝ) :
    boldMatrix hk B B_perp =
      (stackRows B_perp Bᵀ).submatrix (Fin.cast (Nat.sub_add_cancel hk).symm) id := by
  rfl

@[simp]
theorem boldMatrix_apply {n k : ℕ} (hk : k ≤ n) (B : Matrix (Fin n) (Fin k) ℝ)
    (B_perp : Matrix (Fin (n - k)) (Fin n) ℝ) (i j : Fin n) :
    boldMatrix hk B B_perp i j =
      stackRows B_perp Bᵀ (Fin.cast (Nat.sub_add_cancel hk).symm i) j := by
  rfl

end SimplyActuatedTransform

end Papers.arxiv_2410_08653
