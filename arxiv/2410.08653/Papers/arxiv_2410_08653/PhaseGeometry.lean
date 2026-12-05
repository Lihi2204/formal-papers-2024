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


public import Papers.arxiv_2410_08653.Defs
public import Papers.arxiv_2410_08653.SimplyActuated

import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.FDeriv.Add
import Mathlib.Analysis.Calculus.FDeriv.Const
import Mathlib.Analysis.Calculus.FDeriv.Linear
import Mathlib.Analysis.Calculus.FDeriv.Mul
import Mathlib.Analysis.Calculus.FDeriv.Pi
import Mathlib.Analysis.Calculus.FDeriv.Prod
import Mathlib.Geometry.Manifold.ContMDiff.Atlas
import Mathlib.Geometry.Manifold.ContMDiff.Constructions
import Mathlib.Geometry.Manifold.MFDeriv.FDeriv
import Mathlib.Geometry.Manifold.MFDeriv.SpecificFunctions
import TauCeti.Analysis.Calculus.ContDiff.Matrix
import TauCeti.Geometry.Manifold.ContMDiff.Pi
import TauCeti.Geometry.Manifold.IsManifold.Pi
import TauCeti.Geometry.Manifold.LocalDiffeomorph.Basic
import TauCeti.Geometry.Manifold.LocalDiffeomorph.Composition

/-!
# Simply Actuated Phase-Space Geometry and Coordinate Jacobians

Coordinate partitioning (`unactIdx`, `actIdx`, `unactEmbedMatrix`, `unactProjMatrix`,
`actProjMatrix`), control-affine drift/input decomposition, covering manifold lifts on
`ConfigSpace isAngle`, shorthand matrices $\mathcal{A}$ and $\mathcal{M}$ (`matA`, `matM`),
and constraint/potential Jacobians (`dh_q`, `dh_p`, `dh_pu`, `dh_pa`, `mechForceGrad`,
`unactPotentialGrad`) for Section 3.2 of Moran-MacDonald, Maggiore, and Wang
(`arXiv:2410.08653v1`). All proofs use standard Lean axioms.
-/

public section

namespace Papers.arxiv_2410_08653

open Filter Function Set
open scoped ContDiff Kronecker Manifold Matrix Matrix.Norms.Elementwise Topology

local instance instPGTwoPiPos : Fact (0 < 2 * Real.pi) := ⟨Real.two_pi_pos⟩

/-! ### 1. Simply Actuated Coordinate Partitioning and Shorthand Matrices -/

/-- Embedding of unactuated coordinate index `i : Fin (n - k)` into `Fin n` (`hk : k ≤ n`). -/
def unactIdx {n k : ℕ} (hk : k ≤ n) (i : Fin (n - k)) : Fin n :=
  Fin.cast (Nat.sub_add_cancel hk) (Fin.castAdd k i)

theorem unactIdx_def {n k : ℕ} (hk : k ≤ n) :
    unactIdx hk = fun i ↦ Fin.cast (Nat.sub_add_cancel hk) (Fin.castAdd k i) := by rfl
theorem unactIdx_apply {n k : ℕ} (hk : k ≤ n) (i : Fin (n - k)) :
    unactIdx hk i = Fin.cast (Nat.sub_add_cancel hk) (Fin.castAdd k i) := by rfl

/-- Embedding of actuated coordinate index `j : Fin k` into `Fin n` (`hk : k ≤ n`). -/
def actIdx {n k : ℕ} (hk : k ≤ n) (j : Fin k) : Fin n :=
  Fin.cast (Nat.sub_add_cancel hk) (Fin.natAdd (n - k) j)

theorem actIdx_def {n k : ℕ} (hk : k ≤ n) :
    actIdx hk = fun j ↦ Fin.cast (Nat.sub_add_cancel hk) (Fin.natAdd (n - k) j) := by rfl
theorem actIdx_apply {n k : ℕ} (hk : k ≤ n) (j : Fin k) :
    actIdx hk j = Fin.cast (Nat.sub_add_cancel hk) (Fin.natAdd (n - k) j) := by rfl

theorem unactIdx_injective {n k : ℕ} (hk : k ≤ n) : Injective (unactIdx hk) := fun a b h ↦
  Fin.ext (by simpa [unactIdx_apply] using congrArg Fin.val h)

theorem actIdx_injective {n k : ℕ} (hk : k ≤ n) : Injective (actIdx hk) := fun a b h ↦
  Fin.ext (by simpa [actIdx_apply] using congrArg Fin.val h)

theorem unactIdx_ne_actIdx {n k : ℕ} (hk : k ≤ n) (i : Fin (n - k)) (j : Fin k) :
    unactIdx hk i ≠ actIdx hk j := by
  intro h
  have hv := congrArg Fin.val h
  simp only [unactIdx_apply, actIdx_apply, Fin.val_cast, Fin.val_castAdd, Fin.val_natAdd] at hv
  omega

/-- Unactuated column-embedding matrix `[I_{n-k}; 0_{k × (n-k)}] ∈ ℝ^{n × (n-k)}`. -/
def unactEmbedMatrix {n k : ℕ} (hk : k ≤ n) : Matrix (Fin n) (Fin (n - k)) ℝ :=
  (stackRows (1 : Matrix (Fin (n - k)) (Fin (n - k)) ℝ) 0).submatrix
    (Fin.cast (Nat.sub_add_cancel hk).symm) id

theorem unactEmbedMatrix_def {n k : ℕ} (hk : k ≤ n) :
    unactEmbedMatrix hk = (stackRows (1 : Matrix (Fin (n - k)) (Fin (n - k)) ℝ) 0).submatrix
      (Fin.cast (Nat.sub_add_cancel hk).symm) id := by rfl
theorem unactEmbedMatrix_apply {n k : ℕ} (hk : k ≤ n) (r : Fin n) (i : Fin (n - k)) :
    unactEmbedMatrix hk r i = stackRows (1 : Matrix (Fin (n - k)) (Fin (n - k)) ℝ) 0
      (Fin.cast (Nat.sub_add_cancel hk).symm r) i := by rfl

/-- Unactuated row-projection matrix `[I_{n-k}  0_{(n-k) × k}] ∈ ℝ^{(n-k) × n}`. -/
def unactProjMatrix {n k : ℕ} (hk : k ≤ n) : Matrix (Fin (n - k)) (Fin n) ℝ :=
  (unactEmbedMatrix hk)ᵀ

theorem unactProjMatrix_def {n k : ℕ} (hk : k ≤ n) :
    unactProjMatrix hk = (unactEmbedMatrix hk)ᵀ := by rfl
@[simp] theorem unactProjMatrix_apply {n k : ℕ} (hk : k ≤ n) (i : Fin (n - k)) (r : Fin n) :
    unactProjMatrix hk i r = unactEmbedMatrix hk r i := by rfl

/-- Actuated row-projection matrix `[0_{k × (n-k)}  I_k] ∈ ℝ^{k × n}`. -/
def actProjMatrix {n k : ℕ} (hk : k ≤ n) : Matrix (Fin k) (Fin n) ℝ :=
  (simplyActuatedInputMatrix hk)ᵀ

theorem actProjMatrix_def {n k : ℕ} (hk : k ≤ n) :
    actProjMatrix hk = (simplyActuatedInputMatrix hk)ᵀ := by rfl
theorem actProjMatrix_apply {n k : ℕ} (hk : k ≤ n) (j : Fin k) (r : Fin n) :
    actProjMatrix hk j r = simplyActuatedInputMatrix hk r j := by rfl

private lemma fin_eq_unactIdx_or_actIdx {n k : ℕ} (hk : k ≤ n) (r : Fin n) :
    (∃ i : Fin (n - k), r = unactIdx hk i) ∨ (∃ j : Fin k, r = actIdx hk j) := by
  obtain ⟨s, hs⟩ := finSumFinEquiv.surjective (Fin.cast (Nat.sub_add_cancel hk).symm r)
  have hsr : Fin.cast (Nat.sub_add_cancel hk) (finSumFinEquiv s) = r := by simp [hs]
  cases s with
  | inl i => exact Or.inl ⟨i, by rw [unactIdx_apply, ← finSumFinEquiv_apply_left]; exact hsr.symm⟩
  | inr j => exact Or.inr ⟨j, by rw [actIdx_apply, ← finSumFinEquiv_apply_right]; exact hsr.symm⟩

theorem unactEmbedMatrix_eq_ite {n k : ℕ} (hk : k ≤ n) (r : Fin n) (i : Fin (n - k)) :
    unactEmbedMatrix hk r i = if r = unactIdx hk i then 1 else 0 := by
  rcases fin_eq_unactIdx_or_actIdx hk r with ⟨i', rfl⟩ | ⟨j', rfl⟩
  · by_cases hi : i' = i
    · subst hi; simp [unactEmbedMatrix_apply, unactIdx_apply]
    · rw [ite_eq_right_iff.mpr fun h ↦ absurd (unactIdx_injective hk h) hi]
      simp [unactEmbedMatrix_apply, unactIdx_apply, hi]
  · rw [unactEmbedMatrix_apply,
      ite_eq_right_iff.mpr fun h ↦ absurd (Eq.symm h) (unactIdx_ne_actIdx hk i j')]
    simp only [actIdx_apply, Fin.cast_cast, Fin.cast_eq_self, stackRows_apply_natAdd,
      Matrix.zero_apply]

theorem simplyActuatedInputMatrix_eq_ite {n k : ℕ} (hk : k ≤ n) (r : Fin n) (j : Fin k) :
    simplyActuatedInputMatrix hk r j = if r = actIdx hk j then 1 else 0 := by
  rcases fin_eq_unactIdx_or_actIdx hk r with ⟨i', rfl⟩ | ⟨j', rfl⟩
  · rw [simplyActuatedInputMatrix_apply,
      ite_eq_right_iff.mpr fun h ↦ absurd h (unactIdx_ne_actIdx hk i' j)]
    simp only [unactIdx_apply, Fin.cast_cast, Fin.cast_eq_self, stackRows_apply_castAdd,
      Matrix.zero_apply]
  · by_cases hj : j' = j
    · subst hj; simp [simplyActuatedInputMatrix_apply, actIdx_apply]
    · rw [ite_eq_right_iff.mpr fun h ↦ absurd (actIdx_injective hk h) hj]
      simp [simplyActuatedInputMatrix_apply, actIdx_apply, hj]

@[simp]
theorem unactProjMatrix_mulVec_apply {n k : ℕ} (hk : k ≤ n) (p : Fin n → ℝ) (i : Fin (n - k)) :
    (unactProjMatrix hk *ᵥ p) i = p (unactIdx hk i) := by
  simp only [Matrix.mulVec, dotProduct, unactProjMatrix_apply, unactEmbedMatrix_eq_ite]; simp

@[simp]
theorem actProjMatrix_mulVec_apply {n k : ℕ} (hk : k ≤ n) (p : Fin n → ℝ) (j : Fin k) :
    (actProjMatrix hk *ᵥ p) j = p (actIdx hk j) := by
  simp only [Matrix.mulVec, dotProduct, actProjMatrix_apply, simplyActuatedInputMatrix_eq_ite]; simp

@[simp]
theorem unactEmbedMatrix_mulVec_unactIdx {n k : ℕ} (hk : k ≤ n) (v : Fin (n - k) → ℝ)
    (i : Fin (n - k)) : (unactEmbedMatrix hk *ᵥ v) (unactIdx hk i) = v i := by
  simp only [Matrix.mulVec, dotProduct, unactEmbedMatrix_eq_ite, (unactIdx_injective hk).eq_iff]
  simp

@[simp]
theorem unactEmbedMatrix_mulVec_actIdx {n k : ℕ} (hk : k ≤ n) (v : Fin (n - k) → ℝ)
    (j : Fin k) : (unactEmbedMatrix hk *ᵥ v) (actIdx hk j) = 0 := by
  simp only [Matrix.mulVec, dotProduct, unactEmbedMatrix_eq_ite]
  exact Finset.sum_eq_zero fun i _ ↦ by
    rw [ite_eq_right_iff.mpr fun h ↦ absurd (Eq.symm h) (unactIdx_ne_actIdx hk i j), zero_mul]

@[simp]
theorem simplyActuatedInputMatrix_mulVec_unactIdx {n k : ℕ} (hk : k ≤ n) (v : Fin k → ℝ)
    (i : Fin (n - k)) : (simplyActuatedInputMatrix hk *ᵥ v) (unactIdx hk i) = 0 := by
  simp only [Matrix.mulVec, dotProduct, simplyActuatedInputMatrix_eq_ite]
  exact Finset.sum_eq_zero fun j _ ↦ by
    rw [ite_eq_right_iff.mpr fun h ↦ absurd h (unactIdx_ne_actIdx hk i j), zero_mul]

@[simp]
theorem simplyActuatedInputMatrix_mulVec_actIdx {n k : ℕ} (hk : k ≤ n) (v : Fin k → ℝ)
    (j : Fin k) : (simplyActuatedInputMatrix hk *ᵥ v) (actIdx hk j) = v j := by
  simp only [Matrix.mulVec, dotProduct, simplyActuatedInputMatrix_eq_ite,
    (actIdx_injective hk).eq_iff]
  simp

@[simp]
theorem unactProjMatrix_mul_unactEmbedMatrix {n k : ℕ} (hk : k ≤ n) :
    unactProjMatrix hk * unactEmbedMatrix hk = 1 := by
  ext i i'
  simp only [Matrix.mul_apply, unactProjMatrix_apply, unactEmbedMatrix_eq_ite, Matrix.one_apply]
  rw [Finset.sum_eq_single (unactIdx hk i)]
  · simp [(unactIdx_injective hk).eq_iff]
  · intro r _ hr; simp [hr]
  · intro h; exact absurd (Finset.mem_univ _) h

@[simp]
theorem unactProjMatrix_mul_simplyActuatedInputMatrix {n k : ℕ} (hk : k ≤ n) :
    unactProjMatrix hk * simplyActuatedInputMatrix hk = 0 := by
  ext i j
  simp only [Matrix.mul_apply, unactProjMatrix_apply, unactEmbedMatrix_eq_ite,
    simplyActuatedInputMatrix_eq_ite, Matrix.zero_apply]
  refine Finset.sum_eq_zero fun r _ ↦ ?_
  by_cases hr : r = unactIdx hk i
  · subst hr; rw [ite_eq_right_iff.mpr fun h ↦ absurd h (unactIdx_ne_actIdx hk i j), mul_zero]
  · rw [ite_eq_right_iff.mpr fun h ↦ absurd h hr, zero_mul]

@[simp]
theorem actProjMatrix_mul_unactEmbedMatrix {n k : ℕ} (hk : k ≤ n) :
    actProjMatrix hk * unactEmbedMatrix hk = 0 := by
  ext j i
  simp only [Matrix.mul_apply, actProjMatrix_apply, unactEmbedMatrix_eq_ite,
    simplyActuatedInputMatrix_eq_ite, Matrix.zero_apply]
  refine Finset.sum_eq_zero fun r _ ↦ ?_
  by_cases hr : r = actIdx hk j
  · subst hr
    rw [ite_eq_right_iff.mpr fun h ↦ absurd (Eq.symm h) (unactIdx_ne_actIdx hk i j), mul_zero]
  · rw [ite_eq_right_iff.mpr fun h ↦ absurd h hr, zero_mul]

@[simp]
theorem actProjMatrix_mul_simplyActuatedInputMatrix {n k : ℕ} (hk : k ≤ n) :
    actProjMatrix hk * simplyActuatedInputMatrix hk = 1 := by
  ext j j'
  simp only [Matrix.mul_apply, actProjMatrix_apply, simplyActuatedInputMatrix_eq_ite,
    Matrix.one_apply]
  rw [Finset.sum_eq_single (actIdx hk j)]
  · simp [(actIdx_injective hk).eq_iff]
  · intro r _ hr; simp [hr]
  · intro h; exact absurd (Finset.mem_univ _) h

theorem unactEmbed_mul_unactProj_add_simplyActuatedInput_mul_actProj {n k : ℕ} (hk : k ≤ n) :
    unactEmbedMatrix hk * unactProjMatrix hk +
      simplyActuatedInputMatrix hk * actProjMatrix hk = 1 := by
  ext r c
  simp only [Matrix.add_apply, Matrix.mul_apply, unactProjMatrix_apply, actProjMatrix_apply,
    unactEmbedMatrix_eq_ite, simplyActuatedInputMatrix_eq_ite, Matrix.one_apply]
  rcases fin_eq_unactIdx_or_actIdx hk r with ⟨i, rfl⟩ | ⟨j, rfl⟩
  · have h2 : ∑ x : Fin k, (if unactIdx hk i = actIdx hk x then (1 : ℝ) else 0) *
        (if c = actIdx hk x then 1 else 0) = 0 :=
      Finset.sum_eq_zero fun x _ ↦ by
        rw [ite_eq_right_iff.mpr fun h ↦ absurd h (unactIdx_ne_actIdx hk i x), zero_mul]
    rw [h2, add_zero, Finset.sum_eq_single i]
    · simp [eq_comm]
    · intro i' _ hi'
      rw [ite_eq_right_iff.mpr fun h ↦ absurd ((unactIdx_injective hk) (Eq.symm h)) hi', zero_mul]
    · intro hi; exact absurd (Finset.mem_univ i) hi
  · have h1 : ∑ x : Fin (n - k), (if actIdx hk j = unactIdx hk x then (1 : ℝ) else 0) *
        (if c = unactIdx hk x then 1 else 0) = 0 :=
      Finset.sum_eq_zero fun x _ ↦ by
        rw [ite_eq_right_iff.mpr fun h ↦ absurd (Eq.symm h) (unactIdx_ne_actIdx hk x j), zero_mul]
    rw [h1, zero_add, Finset.sum_eq_single j]
    · simp [eq_comm]
    · intro j' _ hj'
      rw [ite_eq_right_iff.mpr fun h ↦ absurd ((actIdx_injective hk) (Eq.symm h)) hj', zero_mul]
    · intro hj; exact absurd (Finset.mem_univ j) hj

/-- Decomposition `p = [I_{n-k}; 0] p_u + [0; I_k] p_a` into unactuated and actuated momenta. -/
theorem eq_unactEmbed_add_simplyActuatedInput {n k : ℕ} (hk : k ≤ n) (p : Fin n → ℝ) :
    p = unactEmbedMatrix hk *ᵥ (unactProjMatrix hk *ᵥ p) +
      simplyActuatedInputMatrix hk *ᵥ (actProjMatrix hk *ᵥ p) := by
  calc
    p = (1 : Matrix (Fin n) (Fin n) ℝ) *ᵥ p := (Matrix.one_mulVec p).symm
    _ = (unactEmbedMatrix hk * unactProjMatrix hk +
          simplyActuatedInputMatrix hk * actProjMatrix hk) *ᵥ p := by
        rw [unactEmbed_mul_unactProj_add_simplyActuatedInput_mul_actProj hk]
    _ = unactEmbedMatrix hk *ᵥ (unactProjMatrix hk *ᵥ p) +
          simplyActuatedInputMatrix hk *ᵥ (actProjMatrix hk *ᵥ p) := by
        rw [Matrix.add_mulVec, Matrix.mulVec_mulVec, Matrix.mulVec_mulVec]

/-- Lifted drift vector field `F₀(q, p) = (D⁻¹(q) p, -∇_q H(q, p))` on `ℝ^n × ℝ^n`. -/
noncomputable def simplyActuatedDrift {n k : ℕ} {isAngle : Fin n → Bool}
    (S : MechanicalLagrangian n k isAngle)
    (z : (Fin n → ℝ) × (Fin n → ℝ)) : (Fin n → ℝ) × (Fin n → ℝ) :=
  ((S.D (configCover isAngle z.1))⁻¹ *ᵥ z.2,
    -vecGrad (fun q' ↦ mechHamiltonianLift S (q', z.2)) z.1)

theorem simplyActuatedDrift_def {n k : ℕ} {isAngle : Fin n → Bool}
    (S : MechanicalLagrangian n k isAngle) : simplyActuatedDrift S = fun z ↦
      ((S.D (configCover isAngle z.1))⁻¹ *ᵥ z.2,
        -vecGrad (fun q' ↦ mechHamiltonianLift S (q', z.2)) z.1) := by rfl

@[simp]
theorem simplyActuatedDrift_apply {n k : ℕ} {isAngle : Fin n → Bool}
    (S : MechanicalLagrangian n k isAngle) (z : (Fin n → ℝ) × (Fin n → ℝ)) :
    simplyActuatedDrift S z = ((S.D (configCover isAngle z.1))⁻¹ *ᵥ z.2,
      -vecGrad (fun q' ↦ mechHamiltonianLift S (q', z.2)) z.1) := by rfl

/-- `j`-th control-input vector field `G_j(q, p) = (0, col_j([0; I_k]))` on `ℝ^n × ℝ^n`. -/
def simplyActuatedInputCol {n k : ℕ} {isAngle : Fin n → Bool}
    (S : MechanicalLagrangian n k isAngle) (j : Fin k)
    (_ : (Fin n → ℝ) × (Fin n → ℝ)) : (Fin n → ℝ) × (Fin n → ℝ) :=
  (0, simplyActuatedInputMatrix S.hk *ᵥ Pi.single j 1)

theorem simplyActuatedInputCol_def {n k : ℕ} {isAngle : Fin n → Bool}
    (S : MechanicalLagrangian n k isAngle) (j : Fin k) : simplyActuatedInputCol S j =
      fun _ ↦ (0, simplyActuatedInputMatrix S.hk *ᵥ Pi.single j 1) := by rfl

@[simp]
theorem simplyActuatedInputCol_apply {n k : ℕ} {isAngle : Fin n → Bool}
    (S : MechanicalLagrangian n k isAngle) (j : Fin k) (z : (Fin n → ℝ) × (Fin n → ℝ)) :
    simplyActuatedInputCol S j z = (0, simplyActuatedInputMatrix S.hk *ᵥ Pi.single j 1) := by rfl

theorem contDiff_simplyActuatedDrift {n k : ℕ} {isAngle : Fin n → Bool}
    (S : MechanicalLagrangian n k isAngle) : ContDiff ℝ ∞ (simplyActuatedDrift S) := by
  have hDinv : ∀ r c, ContDiff ℝ ∞
      (fun z : (Fin n → ℝ) × (Fin n → ℝ) ↦ (S.D (configCover isAngle z.1))⁻¹ r c) := fun r c ↦
    (contDiff_matrix_iff_entries.mp ((contDiff_mechSystem_D_inv S).comp contDiff_fst)) r c
  have hp : ∀ c, ContDiff ℝ ∞ (fun z : (Fin n → ℝ) × (Fin n → ℝ) ↦ z.2 c) := fun c ↦
    (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin n ↦ ℝ) c).contDiff.comp contDiff_snd
  have hfst : ContDiff ℝ ∞
      (fun z : (Fin n → ℝ) × (Fin n → ℝ) ↦ (S.D (configCover isAngle z.1))⁻¹ *ᵥ z.2) := by
    rw [contDiff_pi]
    intro r
    change ContDiff ℝ ∞ (fun z : (Fin n → ℝ) × (Fin n → ℝ) ↦
      ∑ c : Fin n, (S.D (configCover isAngle z.1))⁻¹ r c * z.2 c)
    exact ContDiff.sum fun c _ ↦ (hDinv r c).mul (hp c)
  have hH := contDiff_mechHamiltonianLift S
  have hsnd : ContDiff ℝ ∞ (fun z : (Fin n → ℝ) × (Fin n → ℝ) ↦
      -vecGrad (fun q' ↦ mechHamiltonianLift S (q', z.2)) z.1) := by
    refine ContDiff.neg (contDiff_pi.mpr fun i ↦ ?_)
    have heq : (fun z : (Fin n → ℝ) × (Fin n → ℝ) ↦
        vecGrad (fun q' ↦ mechHamiltonianLift S (q', z.2)) z.1 i) =
        fun z ↦ fderiv ℝ (mechHamiltonianLift S) z (Pi.single i 1, 0) := by
      funext z
      have hd : DifferentiableAt ℝ (mechHamiltonianLift S) z :=
        (hH.differentiable (by simp)).differentiableAt
      have hin : HasFDerivAt (fun q' : Fin n → ℝ ↦ (q', z.2))
          ((ContinuousLinearMap.id ℝ (Fin n → ℝ)).prod 0) z.1 :=
        (hasFDerivAt_id z.1).prodMk (hasFDerivAt_const z.2 z.1)
      have hcomp : HasFDerivAt (fun q' : Fin n → ℝ ↦ mechHamiltonianLift S (q', z.2))
          ((fderiv ℝ (mechHamiltonianLift S) z).comp
            ((ContinuousLinearMap.id ℝ (Fin n → ℝ)).prod 0)) z.1 :=
        hd.hasFDerivAt.comp z.1 hin
      rw [vecGrad_apply, hcomp.fderiv]
      rfl
    rw [heq]
    exact (hH.fderiv_right (m := ∞) (by simp)).clm_apply contDiff_const
  exact hfst.prodMk hsnd

/-- Control-affine decomposition `F₀(z) + ∑ j, τ_j • G_j(z)` for simply actuated systems. -/
theorem simplyActuatedDrift_add_sum_inputCol {n k : ℕ} {isAngle : Fin n → Bool}
    (S : MechanicalLagrangian n k isAngle) (z : (Fin n → ℝ) × (Fin n → ℝ)) (τ : Fin k → ℝ) :
    simplyActuatedDrift S z + ∑ j : Fin k, τ j • simplyActuatedInputCol S j z =
      ((S.D (configCover isAngle z.1))⁻¹ *ᵥ z.2,
        -vecGrad (fun q' ↦ mechHamiltonianLift S (q', z.2)) z.1 +
          simplyActuatedInputMatrix S.hk *ᵥ τ) := by
  have hτ : τ = ∑ j : Fin k, τ j • Pi.single j 1 := by ext j'; simp [Pi.single_apply]
  have hsum : ∑ j : Fin k, τ j • simplyActuatedInputCol S j z =
      (0, simplyActuatedInputMatrix S.hk *ᵥ τ) := by
    conv_rhs => rw [hτ, Matrix.mulVec_sum]
    refine Prod.ext ?_ ?_
    · ext i; simp [Prod.fst_sum]
    · ext i; simp [Prod.snd_sum, Matrix.mulVec_smul]
  rw [hsum, simplyActuatedDrift_apply]
  ext i <;> simp

/-- Model with corners for `ConfigSpace flags`. -/
noncomputable abbrev configModel {m : ℕ} (_ : Fin m → Bool) :=
  ModelWithCorners.pi fun _ : Fin m ↦ 𝓘(ℝ)

/-- Model with corners for `ConfigSpace isAngle × (Fin n → ℝ)`. -/
noncomputable abbrev phaseModel {n : ℕ} (isAngle : Fin n → Bool) :=
  (configModel isAngle).prod 𝓘(ℝ, Fin n → ℝ)

/-- Covering map `(Fin n → ℝ) × (Fin n → ℝ) → ConfigSpace isAngle × (Fin n → ℝ)`. -/
noncomputable def phaseCover {n : ℕ} (isAngle : Fin n → Bool)
    (z : (Fin n → ℝ) × (Fin n → ℝ)) : ConfigSpace isAngle × (Fin n → ℝ) :=
  (configCover isAngle z.1, z.2)

theorem phaseCover_def {n : ℕ} (isAngle : Fin n → Bool) :
    phaseCover isAngle = fun z ↦ (configCover isAngle z.1, z.2) := by rfl
@[simp] theorem phaseCover_apply {n : ℕ} (isAngle : Fin n → Bool)
    (z : (Fin n → ℝ) × (Fin n → ℝ)) : phaseCover isAngle z = (configCover isAngle z.1, z.2) := by
  rfl

theorem phaseCover_surjective {n : ℕ} (isAngle : Fin n → Bool) :
    Surjective (phaseCover isAngle) := by
  rintro ⟨q, p⟩
  obtain ⟨qLift, rfl⟩ := configCover_surjective isAngle q
  exact ⟨(qLift, p), rfl⟩

theorem contMDiff_phaseCover {n : ℕ} (isAngle : Fin n → Bool) {m : ℕ∞ω} :
    ContMDiff 𝓘(ℝ, (Fin n → ℝ) × (Fin n → ℝ)) (phaseModel isAngle) m (phaseCover isAngle) :=
  ((contMDiff_configCover isAngle).comp contDiff_fst.contMDiff).prodMk contDiff_snd.contMDiff

theorem hasMFDerivAt_phaseCover {n : ℕ} (isAngle : Fin n → Bool)
    (z : (Fin n → ℝ) × (Fin n → ℝ)) :
    HasMFDerivAt 𝓘(ℝ, (Fin n → ℝ) × (Fin n → ℝ)) (phaseModel isAngle) (phaseCover isAngle) z
      (ContinuousLinearMap.id ℝ ((Fin n → ℝ) × (Fin n → ℝ))) := by
  have h1 := (hasMFDerivAt_configCover isAngle z.1).comp z
    (ContinuousLinearMap.fst ℝ (Fin n → ℝ) (Fin n → ℝ)).hasMFDerivAt
  have h2 := (ContinuousLinearMap.snd ℝ (Fin n → ℝ) (Fin n → ℝ)).hasMFDerivAt (x := z)
  exact (h1.prodMk h2).congr_mfderiv (by ext ⟨dq, dp⟩ <;> rfl)

theorem isLocalDiffeomorph_phaseCover {n : ℕ} (isAngle : Fin n → Bool) :
    IsLocalDiffeomorph 𝓘(ℝ, (Fin n → ℝ) × (Fin n → ℝ)) (phaseModel isAngle) ∞
      (phaseCover isAngle) := by
  refine TauCeti.isLocalDiffeomorph_of_mfderiv_eq (contMDiff_phaseCover isAngle) (by simp)
    fun z ↦ ⟨ContinuousLinearEquiv.refl ℝ ((Fin n → ℝ) × (Fin n → ℝ)), ?_⟩
  rw [(hasMFDerivAt_phaseCover isAngle z).mfderiv]
  rfl

/-- Intrinsic `r`-th directional derivative on `ConfigSpace isAngle`. -/
noncomputable def configCoordDeriv {n : ℕ} {isAngle : Fin n → Bool}
    (f : ConfigSpace isAngle → ℝ) (q : ConfigSpace isAngle) (r : Fin n) : ℝ :=
  mfderiv (configModel isAngle) 𝓘(ℝ) f q (Pi.single r 1)

theorem configCoordDeriv_def {n : ℕ} {isAngle : Fin n → Bool}
    (f : ConfigSpace isAngle → ℝ) (q : ConfigSpace isAngle) (r : Fin n) :
    configCoordDeriv f q r = mfderiv (configModel isAngle) 𝓘(ℝ) f q (Pi.single r 1) := by rfl

theorem configCoordDeriv_configCover {n : ℕ} {isAngle : Fin n → Bool}
    (f : ConfigSpace isAngle → ℝ) (qLift : Fin n → ℝ)
    (hf : DifferentiableAt ℝ (f ∘ configCover isAngle) qLift) (r : Fin n) :
    configCoordDeriv f (configCover isAngle qLift) r =
      fderiv ℝ (f ∘ configCover isAngle) qLift (Pi.single r 1) := by
  have hmd_comp : MDifferentiableAt 𝓘(ℝ, Fin n → ℝ) 𝓘(ℝ, ℝ)
      (f ∘ configCover isAngle) qLift := mdifferentiableAt_iff_differentiableAt.mpr hf
  have hmd : MDifferentiableAt (configModel isAngle) 𝓘(ℝ, ℝ) f (configCover isAngle qLift) :=
    ((isLocalDiffeomorph_configCover isAngle qLift).mdifferentiableAt_comp_iff
      (by simp)).mp hmd_comp
  have h1 := (hmd.hasMFDerivAt.comp qLift (hasMFDerivAt_configCover isAngle qLift)).mfderiv
  have h2 := hf.hasFDerivAt.hasMFDerivAt.mfderiv
  have h3 := DFunLike.congr_fun (h1.symm.trans h2) (Pi.single r 1)
  exact h3

lemma mfderiv_comp_phaseCover_apply {n : ℕ} {isAngle : Fin n → Bool}
    {E H N : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [TopologicalSpace H] {J : ModelWithCorners ℝ E H}
    [TopologicalSpace N] [ChartedSpace H N]
    (h : ConfigSpace isAngle × (Fin n → ℝ) → N) (z v : (Fin n → ℝ) × (Fin n → ℝ))
    (hh : MDifferentiableAt (phaseModel isAngle) J h (phaseCover isAngle z)) :
    (mfderiv (phaseModel isAngle) J h (phaseCover isAngle z) v : E) =
      (mfderiv 𝓘(ℝ, (Fin n → ℝ) × (Fin n → ℝ)) J (h ∘ phaseCover isAngle) z v : E) := by
  have hchain := hh.hasMFDerivAt.comp z (hasMFDerivAt_phaseCover isAngle z)
  exact (DFunLike.congr_fun hchain.mfderiv v).symm

/-- Shorthand matrix `𝒜(q, p_u) = dh_q M⁻¹(q) ∈ ℝ^{k × n}` (`main.tex:512`). -/
noncomputable def matA {n k : ℕ} {isAngle : Fin n → Bool}
    (S : MechanicalLagrangian n k isAngle) (dhq : Matrix (Fin k) (Fin n) ℝ)
    (q : ConfigSpace isAngle) : Matrix (Fin k) (Fin n) ℝ :=
  dhq * (S.D q)⁻¹

theorem matA_def {n k : ℕ} {isAngle : Fin n → Bool}
    (S : MechanicalLagrangian n k isAngle) (dhq : Matrix (Fin k) (Fin n) ℝ)
    (q : ConfigSpace isAngle) : matA S dhq q = dhq * (S.D q)⁻¹ := by rfl
@[simp] theorem matA_apply {n k : ℕ} {isAngle : Fin n → Bool}
    (S : MechanicalLagrangian n k isAngle) (dhq : Matrix (Fin k) (Fin n) ℝ)
    (q : ConfigSpace isAngle) : matA S dhq q = dhq * (S.D q)⁻¹ := by rfl

/-- Unactuated block matrix gradient `∇_{q_u} M⁻¹(q) ∈ ℝ^{((n-k) × n) × n}` in lifted
coordinates. -/
noncomputable def unactInvInertiaGrad {n k : ℕ} {isAngle : Fin n → Bool}
    (S : MechanicalLagrangian n k isAngle) (qLift : Fin n → ℝ) :
    Matrix (Fin (n - k) × Fin n) (Fin n) ℝ :=
  Matrix.of fun ir c ↦ fderiv ℝ (fun q' ↦ (S.D (configCover isAngle q'))⁻¹ ir.2 c) qLift
    (Pi.single (unactIdx S.hk ir.1) 1)

theorem unactInvInertiaGrad_def {n k : ℕ} {isAngle : Fin n → Bool}
    (S : MechanicalLagrangian n k isAngle) (qLift : Fin n → ℝ) :
    unactInvInertiaGrad S qLift =
      Matrix.of fun ir c ↦ fderiv ℝ (fun q' ↦ (S.D (configCover isAngle q'))⁻¹ ir.2 c) qLift
        (Pi.single (unactIdx S.hk ir.1) 1) := by rfl

@[simp]
theorem unactInvInertiaGrad_apply {n k : ℕ} {isAngle : Fin n → Bool}
    (S : MechanicalLagrangian n k isAngle) (qLift : Fin n → ℝ)
    (i : Fin (n - k)) (r c : Fin n) :
    unactInvInertiaGrad S qLift (i, r) c =
      fderiv ℝ (fun q' ↦ (S.D (configCover isAngle q'))⁻¹ r c) qLift
        (Pi.single (unactIdx S.hk i) 1) := by rfl

/-- Shorthand matrix `ℳ(q, p) = (I_{n-k} ⊗ pᵀ) ∇_{q_u} M⁻¹(q) ∈ ℝ^{(n-k) × n}`
(`main.tex:514`), defined intrinsically on `ConfigSpace isAngle`. -/
noncomputable def matM {n k : ℕ} {isAngle : Fin n → Bool}
    (S : MechanicalLagrangian n k isAngle)
    (q : ConfigSpace isAngle) (p : Fin n → ℝ) : Matrix (Fin (n - k)) (Fin n) ℝ :=
  Matrix.of fun i c ↦ ∑ r : Fin n,
    p r * configCoordDeriv (fun q' ↦ (S.D q')⁻¹ r c) q (unactIdx S.hk i)

theorem matM_def {n k : ℕ} {isAngle : Fin n → Bool}
    (S : MechanicalLagrangian n k isAngle) (q : ConfigSpace isAngle) (p : Fin n → ℝ) :
    matM S q p = Matrix.of fun i c ↦ ∑ r : Fin n,
      p r * configCoordDeriv (fun q' ↦ (S.D q')⁻¹ r c) q (unactIdx S.hk i) := by rfl

@[simp]
theorem matM_apply {n k : ℕ} {isAngle : Fin n → Bool}
    (S : MechanicalLagrangian n k isAngle) (q : ConfigSpace isAngle) (p : Fin n → ℝ)
    (i : Fin (n - k)) (c : Fin n) :
    matM S q p i c = ∑ r : Fin n,
      p r * configCoordDeriv (fun q' ↦ (S.D q')⁻¹ r c) q (unactIdx S.hk i) := by rfl

/-- Kronecker-product expansion `ℳ(q, p) = (I_{n-k} ⊗ pᵀ) ∇_{q_u} M⁻¹(q)` on any lift `qLift`. -/
theorem matM_configCover_kronecker {n k : ℕ} {isAngle : Fin n → Bool}
    (S : MechanicalLagrangian n k isAngle) (qLift p : Fin n → ℝ)
    (i : Fin (n - k)) (c : Fin n) :
    matM S (configCover isAngle qLift) p i c =
      (((1 : Matrix (Fin (n - k)) (Fin (n - k)) ℝ) ⊗ₖ Matrix.replicateRow (Fin 1) p) *
        unactInvInertiaGrad S qLift) (i, 0) c := by
  have hdiff : ∀ r c, DifferentiableAt ℝ
      (fun q' ↦ (S.D (configCover isAngle q'))⁻¹ r c) qLift := fun r c ↦
    ((contDiff_matrix_iff_entries.mp (contDiff_mechSystem_D_inv S)) r c).differentiable
      (by simp) qLift
  rw [matM_apply]
  simp only [Matrix.mul_apply, Fintype.sum_prod_type, Matrix.kronecker_apply, Matrix.one_apply,
    Matrix.replicateRow_apply, unactInvInertiaGrad_apply]
  rw [Finset.sum_eq_single i]
  · refine Finset.sum_congr rfl fun r _ ↦ ?_
    rw [configCoordDeriv_configCover (fun q' ↦ (S.D q')⁻¹ r c) qLift (hdiff r c)]
    simp [Function.comp_def]
  · intro i' _ hi'; simp [hi'.symm]
  · intro hi; exact absurd (Finset.mem_univ i) hi

/-- Momentum derivative identity `∂/∂p ((1/2) ℳ(q, p) p) = ℳ(q, p)` (`main.tex:543-545`),
holding because `M⁻¹(q)` and each `∂_{q_{u,i}} M⁻¹(q)` are symmetric. -/
theorem hasFDerivAt_half_matM_mulVec {n k : ℕ} {isAngle : Fin n → Bool}
    (S : MechanicalLagrangian n k isAngle) (q : ConfigSpace isAngle) (p : Fin n → ℝ) :
    HasFDerivAt (fun p' : Fin n → ℝ ↦ (1 / 2 : ℝ) • (matM S q p' *ᵥ p'))
      (LinearMap.toContinuousLinearMap (matM S q p).mulVecLin) p := by
  have hsymm_fn : ∀ r c : Fin n, (fun q' : ConfigSpace isAngle ↦ (S.D q')⁻¹ r c) =
      (fun q' : ConfigSpace isAngle ↦ (S.D q')⁻¹ c r) := fun r c ↦ by
    funext q'
    have hT : ((S.D q')⁻¹)ᵀ = (S.D q')⁻¹ := ((S.hD_posDef q').inv.isHermitian).eq
    simpa [Matrix.transpose_apply] using congrFun (congrFun hT c) r
  let K : Fin (n - k) → Fin n → Fin n → ℝ := fun i r c ↦
    configCoordDeriv (fun q' ↦ (S.D q')⁻¹ r c) q (unactIdx S.hk i)
  have hK_symm : ∀ i r c, K i r c = K i c r := fun i r c ↦ by
    dsimp only [K]; rw [hsymm_fn r c]
  let pr : Fin n → ((Fin n → ℝ) →L[ℝ] ℝ) :=
    fun r ↦ ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin n ↦ ℝ) r
  let prU : Fin (n - k) → ((Fin (n - k) → ℝ) →L[ℝ] ℝ) :=
    fun i ↦ ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin (n - k) ↦ ℝ) i
  have hcoord : ∀ i : Fin (n - k),
      HasFDerivAt (fun p' : Fin n → ℝ ↦ ((1 / 2 : ℝ) • (matM S q p' *ᵥ p')) i)
        ((prU i).comp (LinearMap.toContinuousLinearMap (matM S q p).mulVecLin)) p := fun i ↦ by
    have hfun : (fun p' : Fin n → ℝ ↦ ((1 / 2 : ℝ) • (matM S q p' *ᵥ p')) i) =
        fun p' ↦ (1 / 2 : ℝ) * ∑ r : Fin n, ∑ c : Fin n, pr r p' * K i r c * pr c p' := by
      funext p'
      simp only [Pi.smul_apply, smul_eq_mul, Matrix.mulVec, dotProduct, matM_apply, K, pr,
        ContinuousLinearMap.proj_apply, Finset.sum_mul]
      congr 1
      rw [Finset.sum_comm]
    rw [hfun]
    have hrc : ∀ r c : Fin n, HasFDerivAt (fun p' : Fin n → ℝ ↦ pr r p' * K i r c * pr c p')
        ((K i r c * p c) • pr r + (p r * K i r c) • pr c) p := fun r c ↦ by
      refine (((pr r).hasFDerivAt.mul_const (K i r c)).mul (pr c).hasFDerivAt).congr_fderiv ?_
      ext v
      simp only [add_apply, smul_apply, pr, ContinuousLinearMap.proj_apply, smul_eq_mul]
      ring
    refine ((HasFDerivAt.fun_sum fun r _ ↦
      HasFDerivAt.fun_sum fun c _ ↦ hrc r c).const_mul (1 / 2 : ℝ)).congr_fderiv ?_
    ext v
    simp only [smul_apply, sum_apply, add_apply, ContinuousLinearMap.comp_apply, prU, pr,
      ContinuousLinearMap.proj_apply, LinearMap.coe_toContinuousLinearMap',
      Matrix.mulVecLin_apply, Matrix.mulVec, dotProduct, matM_apply, K, smul_eq_mul]
    have h1 : ∑ r : Fin n, ∑ c : Fin n, K i r c * p c * v r =
        ∑ c : Fin n, (∑ r : Fin n, p r * K i r c) * v c := by
      calc
        ∑ r : Fin n, ∑ c : Fin n, K i r c * p c * v r
            = ∑ c : Fin n, ∑ r : Fin n, p c * K i c r * v r := by
              rw [Finset.sum_comm]
              exact Finset.sum_congr rfl fun c _ ↦ Finset.sum_congr rfl fun r _ ↦ by
                rw [hK_symm i r c]; ring
        _ = ∑ r : Fin n, (∑ c : Fin n, p c * K i c r) * v r := by
              rw [Finset.sum_comm]
              exact Finset.sum_congr rfl fun r _ ↦ (Finset.sum_mul _ _ _).symm
    have h2 : ∑ r : Fin n, ∑ c : Fin n, p r * K i r c * v c =
        ∑ c : Fin n, (∑ r : Fin n, p r * K i r c) * v c := by
      rw [Finset.sum_comm]
      exact Finset.sum_congr rfl fun c _ ↦ (Finset.sum_mul _ _ _).symm
    simp_rw [Finset.sum_add_distrib]
    rw [h1, h2]
    ring
  exact (hasFDerivAt_pi.mpr hcoord).congr_fderiv (by ext v i; rfl)

theorem fderiv_half_matM_mulVec {n k : ℕ} {isAngle : Fin n → Bool}
    (S : MechanicalLagrangian n k isAngle) (q : ConfigSpace isAngle) (p v : Fin n → ℝ) :
    fderiv ℝ (fun p' : Fin n → ℝ ↦ (1 / 2 : ℝ) • (matM S q p' *ᵥ p')) p v =
      matM S q p *ᵥ v := by
  rw [(hasFDerivAt_half_matM_mulVec S q p).fderiv]
  rfl

/-! ### 2. Virtual Nonholonomic Constraints (Definition 1) and Constraint Manifold -/

lemma coordProj_chartAt {b : Bool} (y₀ : ConfigCoord b) {y : ConfigCoord b}
    (hy : y ∈ (chartAt ℝ y₀).source) : coordProj b (chartAt ℝ y₀ y) = y := by
  cases b
  · rfl
  · exact AddCircle.coe_apply_of_mem_atlas (chart_mem_atlas ℝ y₀) hy

lemma contMDiffOn_chartAt_configCoord {b : Bool} (y₀ : ConfigCoord b) {m : ℕ∞ω} :
    ContMDiffOn 𝓘(ℝ) 𝓘(ℝ) m (chartAt ℝ y₀) (chartAt ℝ y₀).source := by
  simpa using contMDiffOn_extChartAt (I := 𝓘(ℝ)) (n := m) (x := y₀)

lemma mfderiv_chartAt_configCoord {b : Bool} (y₀ : ConfigCoord b) {y : ConfigCoord b}
    (hy : y ∈ (chartAt ℝ y₀).source) :
    mfderiv 𝓘(ℝ) 𝓘(ℝ) (chartAt ℝ y₀) y = ContinuousLinearMap.id ℝ ℝ := by
  cases b
  · exact (hasFDerivAt_id y).hasMFDerivAt.mfderiv
  · exact AddCircle.mfderiv_of_coe_apply
      (fun x hx ↦ AddCircle.coe_apply_of_mem_atlas (chart_mem_atlas ℝ y₀) hx) hy

lemma hasDerivAt_chartAt_comp_coordProj (b : Bool) (y₀ : ConfigCoord b) {r : ℝ}
    (hr : coordProj b r ∈ (chartAt ℝ y₀).source) :
    HasDerivAt (fun s ↦ chartAt ℝ y₀ (coordProj b s)) 1 r := by
  have hmd : MDifferentiableAt 𝓘(ℝ) 𝓘(ℝ) (chartAt ℝ y₀) (coordProj b r) :=
    ((contMDiffOn_chartAt_configCoord y₀ (m := ∞)).contMDiffAt
      ((chartAt ℝ y₀).open_source.mem_nhds hr)).mdifferentiableAt (by simp)
  have hmf := hmd.hasMFDerivAt
  rw [mfderiv_chartAt_configCoord y₀ hr] at hmf
  let idR : ℝ →L[ℝ] ℝ := ContinuousLinearMap.id ℝ ℝ
  have hcomp : HasFDerivAt (fun s ↦ chartAt ℝ y₀ (coordProj b s)) idR r :=
    hasMFDerivAt_iff_hasFDerivAt.mp
      ((hmf.comp r (hasMFDerivAt_coordProj b r)).congr_mfderiv (by ext; rfl))
  simpa [idR] using hcomp.hasDerivAt

/-- Local Euclidean lift of a `C^m` map into `ConfigSpace errAngle` (`1 ≤ m`) with identical
differential (`mfderiv = fderiv`). -/
theorem exists_localChartLift_configSpace {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] {k : ℕ} {errAngle : Fin k → Bool} {m : ℕ∞ω} (hm : 1 ≤ m)
    {g : E → ConfigSpace errAngle} (hg : ContMDiff 𝓘(ℝ, E) (configModel errAngle) m g)
    (x₀ : E) :
    ∃ (V : Set E) (gtilde : E → (Fin k → ℝ)),
      IsOpen V ∧ x₀ ∈ V ∧ ContDiffOn ℝ m gtilde V ∧
      (∀ x ∈ V, configCover errAngle (gtilde x) = g x) ∧
      (∀ x ∈ V, g x = g x₀ ↔ gtilde x = gtilde x₀) ∧
      (∀ x ∈ V, (mfderiv 𝓘(ℝ, E) (configModel errAngle) g x : E →L[ℝ] (Fin k → ℝ)) =
        fderiv ℝ gtilde x) := by
  have hm0 : m ≠ 0 := ENat.one_le_iff_ne_zero_withTop.mp hm
  let V : Set E := ⋂ i : Fin k, (fun x ↦ g x i) ⁻¹' (chartAt ℝ (g x₀ i)).source
  let gtilde : E → (Fin k → ℝ) := fun x i ↦ chartAt ℝ (g x₀ i) (g x i)
  have hgi : ∀ i : Fin k, ContMDiff 𝓘(ℝ, E) 𝓘(ℝ) m (fun x ↦ g x i) := contMDiff_pi_iff.mp hg
  have hV_open : IsOpen V := isOpen_iInter_of_finite fun i ↦
    (chartAt ℝ (g x₀ i)).open_source.preimage (hgi i).continuous
  have hx₀V : x₀ ∈ V := mem_iInter.mpr fun i ↦ mem_chart_source ℝ (g x₀ i)
  have hcd : ContDiffOn ℝ m gtilde V := by
    rw [contDiffOn_pi]
    intro i
    rw [← contMDiffOn_iff_contDiffOn]
    exact (contMDiffOn_chartAt_configCoord (g x₀ i)).comp (hgi i).contMDiffOn
      fun x hx ↦ mem_iInter.mp hx i
  refine ⟨V, gtilde, hV_open, hx₀V, hcd, ?_, ?_, ?_⟩
  · intro x hx; funext i; exact coordProj_chartAt (g x₀ i) (mem_iInter.mp hx i)
  · intro x hx
    refine ⟨fun h ↦ funext fun i ↦ by simp [gtilde, h], fun h ↦ funext fun i ↦ ?_⟩
    exact (chartAt ℝ (g x₀ i)).injOn (mem_iInter.mp hx i) (mem_iInter.mp hx₀V i) (congrFun h i)
  · intro x hx
    have hmd_i : ∀ i : Fin k, MDifferentiableAt 𝓘(ℝ, E) 𝓘(ℝ) (fun y ↦ g y i) x :=
      fun i ↦ ((hgi i) x).mdifferentiableAt hm0
    have hdiff_i : ∀ i : Fin k, DifferentiableAt ℝ (fun y ↦ gtilde y i) x := fun i ↦
      (((contDiffOn_pi.mp hcd i).contDiffAt (hV_open.mem_nhds hx)).differentiableAt hm0)
    rw [TauCeti.mfderiv_pi hmd_i, fderiv_pi hdiff_i]
    ext v i
    have hxi : g x i ∈ (chartAt ℝ (g x₀ i)).source := mem_iInter.mp hx i
    have hch_md : MDifferentiableAt 𝓘(ℝ) 𝓘(ℝ) (chartAt ℝ (g x₀ i)) (g x i) :=
      ((contMDiffOn_chartAt_configCoord (g x₀ i) (m := ∞)).contMDiffAt
        ((chartAt ℝ (g x₀ i)).open_source.mem_nhds hxi)).mdifferentiableAt (by simp)
    have hhmf := hch_md.hasMFDerivAt
    rw [mfderiv_chartAt_configCoord (g x₀ i) hxi] at hhmf
    let Li : E →L[ℝ] ℝ := mfderiv 𝓘(ℝ, E) 𝓘(ℝ) (fun y ↦ g y i) x
    have hcomp : HasFDerivAt (fun y ↦ gtilde y i) Li x :=
      hasMFDerivAt_iff_hasFDerivAt.mp
        ((hhmf.comp x (hmd_i i).hasMFDerivAt).congr_mfderiv (by ext w; rfl))
    exact (DFunLike.congr_fun hcomp.fderiv v).symm

/-- Configuration Jacobian `dh_q(q, p) ∈ ℝ^{k × n}` of a constraint map
`h : ConfigSpace isAngle × (Fin n → ℝ) → ConfigSpace errAngle`. -/
noncomputable def dh_q {n k : ℕ} {isAngle : Fin n → Bool} {errAngle : Fin k → Bool}
    (h : ConfigSpace isAngle × (Fin n → ℝ) → ConfigSpace errAngle)
    (z : ConfigSpace isAngle × (Fin n → ℝ)) : Matrix (Fin k) (Fin n) ℝ :=
  Matrix.of fun i r ↦ mfderiv (phaseModel isAngle) (configModel errAngle) h z
    (Pi.single r 1, 0) i

theorem dh_q_def {n k : ℕ} {isAngle : Fin n → Bool} {errAngle : Fin k → Bool}
    (h : ConfigSpace isAngle × (Fin n → ℝ) → ConfigSpace errAngle)
    (z : ConfigSpace isAngle × (Fin n → ℝ)) : dh_q h z = Matrix.of fun i r ↦
      mfderiv (phaseModel isAngle) (configModel errAngle) h z (Pi.single r 1, 0) i := by rfl

@[simp]
theorem dh_q_apply {n k : ℕ} {isAngle : Fin n → Bool} {errAngle : Fin k → Bool}
    (h : ConfigSpace isAngle × (Fin n → ℝ) → ConfigSpace errAngle)
    (z : ConfigSpace isAngle × (Fin n → ℝ)) (i : Fin k) (r : Fin n) :
    dh_q h z i r =
      mfderiv (phaseModel isAngle) (configModel errAngle) h z (Pi.single r 1, 0) i := by rfl

/-- Momentum Jacobian `dh_p(q, p) ∈ ℝ^{k × n}` of a constraint map `h`. -/
noncomputable def dh_p {n k : ℕ} {isAngle : Fin n → Bool} {errAngle : Fin k → Bool}
    (h : ConfigSpace isAngle × (Fin n → ℝ) → ConfigSpace errAngle)
    (z : ConfigSpace isAngle × (Fin n → ℝ)) : Matrix (Fin k) (Fin n) ℝ :=
  Matrix.of fun i r ↦ mfderiv (phaseModel isAngle) (configModel errAngle) h z
    (0, Pi.single r 1) i

theorem dh_p_def {n k : ℕ} {isAngle : Fin n → Bool} {errAngle : Fin k → Bool}
    (h : ConfigSpace isAngle × (Fin n → ℝ) → ConfigSpace errAngle)
    (z : ConfigSpace isAngle × (Fin n → ℝ)) : dh_p h z = Matrix.of fun i r ↦
      mfderiv (phaseModel isAngle) (configModel errAngle) h z (0, Pi.single r 1) i := by rfl

@[simp]
theorem dh_p_apply {n k : ℕ} {isAngle : Fin n → Bool} {errAngle : Fin k → Bool}
    (h : ConfigSpace isAngle × (Fin n → ℝ) → ConfigSpace errAngle)
    (z : ConfigSpace isAngle × (Fin n → ℝ)) (i : Fin k) (r : Fin n) :
    dh_p h z i r =
      mfderiv (phaseModel isAngle) (configModel errAngle) h z (0, Pi.single r 1) i := by rfl

/-- Unactuated momentum Jacobian `dh_{p_u}(q, p) ∈ ℝ^{k × (n - k)}`. -/
noncomputable def dh_pu {n k : ℕ} {isAngle : Fin n → Bool} {errAngle : Fin k → Bool}
    (hk : k ≤ n) (h : ConfigSpace isAngle × (Fin n → ℝ) → ConfigSpace errAngle)
    (z : ConfigSpace isAngle × (Fin n → ℝ)) : Matrix (Fin k) (Fin (n - k)) ℝ :=
  dh_p h z * unactEmbedMatrix hk

theorem dh_pu_def {n k : ℕ} {isAngle : Fin n → Bool} {errAngle : Fin k → Bool}
    (hk : k ≤ n) (h : ConfigSpace isAngle × (Fin n → ℝ) → ConfigSpace errAngle)
    (z : ConfigSpace isAngle × (Fin n → ℝ)) : dh_pu hk h z = dh_p h z * unactEmbedMatrix hk := by
  rfl

@[simp]
theorem dh_pu_apply {n k : ℕ} {isAngle : Fin n → Bool} {errAngle : Fin k → Bool}
    (hk : k ≤ n) (h : ConfigSpace isAngle × (Fin n → ℝ) → ConfigSpace errAngle)
    (z : ConfigSpace isAngle × (Fin n → ℝ)) (i : Fin k) (l : Fin (n - k)) :
    dh_pu hk h z i l = dh_p h z i (unactIdx hk l) := by
  simp only [dh_pu_def, Matrix.mul_apply, unactEmbedMatrix_eq_ite]; simp

/-- Actuated momentum Jacobian `dh_{p_a}(q, p) ∈ ℝ^{k × k}`. -/
noncomputable def dh_pa {n k : ℕ} {isAngle : Fin n → Bool} {errAngle : Fin k → Bool}
    (hk : k ≤ n) (h : ConfigSpace isAngle × (Fin n → ℝ) → ConfigSpace errAngle)
    (z : ConfigSpace isAngle × (Fin n → ℝ)) : Matrix (Fin k) (Fin k) ℝ :=
  dh_p h z * simplyActuatedInputMatrix hk

theorem dh_pa_def {n k : ℕ} {isAngle : Fin n → Bool} {errAngle : Fin k → Bool}
    (hk : k ≤ n) (h : ConfigSpace isAngle × (Fin n → ℝ) → ConfigSpace errAngle)
    (z : ConfigSpace isAngle × (Fin n → ℝ)) :
    dh_pa hk h z = dh_p h z * simplyActuatedInputMatrix hk := by rfl

@[simp]
theorem dh_pa_apply {n k : ℕ} {isAngle : Fin n → Bool} {errAngle : Fin k → Bool}
    (hk : k ≤ n) (h : ConfigSpace isAngle × (Fin n → ℝ) → ConfigSpace errAngle)
    (z : ConfigSpace isAngle × (Fin n → ℝ)) (i j : Fin k) :
    dh_pa hk h z i j = dh_p h z i (actIdx hk j) := by
  simp only [dh_pa_def, Matrix.mul_apply, simplyActuatedInputMatrix_eq_ite]; simp

theorem mfderiv_constraint_eq_dh_q_add_dh_p {n k : ℕ} {isAngle : Fin n → Bool}
    {errAngle : Fin k → Bool}
    (h : ConfigSpace isAngle × (Fin n → ℝ) → ConfigSpace errAngle)
    (z : ConfigSpace isAngle × (Fin n → ℝ)) (dq dp : Fin n → ℝ) :
    (mfderiv (phaseModel isAngle) (configModel errAngle) h z (dq, dp) : Fin k → ℝ) =
      dh_q h z *ᵥ dq + dh_p h z *ᵥ dp := by
  let L : ((Fin n → ℝ) × (Fin n → ℝ)) →L[ℝ] (Fin k → ℝ) :=
    mfderiv (phaseModel isAngle) (configModel errAngle) h z
  have hsplit : (dq, dp) =
      (∑ r : Fin n, dq r • (Pi.single r 1, (0 : Fin n → ℝ))) +
      (∑ r : Fin n, dp r • ((0 : Fin n → ℝ), Pi.single r 1)) := by
    refine Prod.ext ?_ ?_ <;> · ext r'; simp [Prod.fst_sum, Prod.snd_sum, Pi.single_apply]
  have h1 : L (dq, dp) =
      (∑ r : Fin n, dq r • L (Pi.single r 1, 0)) +
      (∑ r : Fin n, dp r • L (0, Pi.single r 1)) := by
    rw [hsplit, map_add, map_sum, map_sum]
    congr 1 <;> exact Finset.sum_congr rfl fun r _ ↦ map_smul L _ _
  change L (dq, dp) = _
  rw [h1]
  ext i
  simp only [Pi.add_apply, Finset.sum_apply, Pi.smul_apply, smul_eq_mul,
    Matrix.mulVec, dotProduct, dh_q_apply, dh_p_apply, L]
  congr 1 <;> exact Finset.sum_congr rfl fun r _ ↦ mul_comm _ _

theorem dh_p_mulVec_split {n k : ℕ} {isAngle : Fin n → Bool} {errAngle : Fin k → Bool}
    (hk : k ≤ n) (h : ConfigSpace isAngle × (Fin n → ℝ) → ConfigSpace errAngle)
    (z : ConfigSpace isAngle × (Fin n → ℝ)) (v : Fin n → ℝ) :
    dh_p h z *ᵥ v = dh_pu hk h z *ᵥ (unactProjMatrix hk *ᵥ v) +
      dh_pa hk h z *ᵥ (actProjMatrix hk *ᵥ v) := by
  have hv := eq_unactEmbed_add_simplyActuatedInput hk v
  conv_lhs => rw [hv]
  simp only [Matrix.mulVec_add, ← Matrix.mulVec_mulVec, dh_pu_def, dh_pa_def]

/-- Intrinsic configuration gradient `∇_q H(q, p)` on `ConfigSpace isAngle`. -/
noncomputable def mechForceGrad {n k : ℕ} {isAngle : Fin n → Bool}
    (S : MechanicalLagrangian n k isAngle) (q : ConfigSpace isAngle) (p : Fin n → ℝ) :
    Fin n → ℝ :=
  fun i ↦ configCoordDeriv (fun q' ↦ mechHamiltonian S q' p) q i

theorem mechForceGrad_def {n k : ℕ} {isAngle : Fin n → Bool}
    (S : MechanicalLagrangian n k isAngle) (q : ConfigSpace isAngle) (p : Fin n → ℝ) :
    mechForceGrad S q p = fun i ↦ configCoordDeriv (fun q' ↦ mechHamiltonian S q' p) q i := by rfl

@[simp]
theorem mechForceGrad_apply {n k : ℕ} {isAngle : Fin n → Bool}
    (S : MechanicalLagrangian n k isAngle) (q : ConfigSpace isAngle) (p : Fin n → ℝ)
    (i : Fin n) :
    mechForceGrad S q p i = configCoordDeriv (fun q' ↦ mechHamiltonian S q' p) q i := by rfl

theorem mechForceGrad_configCover {n k : ℕ} {isAngle : Fin n → Bool}
    (S : MechanicalLagrangian n k isAngle) (qLift p : Fin n → ℝ) :
    mechForceGrad S (configCover isAngle qLift) p =
      vecGrad (fun q' ↦ mechHamiltonianLift S (q', p)) qLift := by
  have hcomp_eq : ((fun q' ↦ mechHamiltonian S q' p) ∘ configCover isAngle) =
      fun q' ↦ mechHamiltonianLift S (q', p) := by
    funext q'; simp [mechHamiltonianLift_apply]
  have hd : DifferentiableAt ℝ ((fun q' ↦ mechHamiltonian S q' p) ∘ configCover isAngle) qLift := by
    rw [hcomp_eq]
    have hH : DifferentiableAt ℝ (mechHamiltonianLift S) (qLift, p) :=
      ((contDiff_mechHamiltonianLift S).differentiable (by simp)).differentiableAt
    exact hH.comp qLift (differentiableAt_id.prodMk (differentiableAt_const p))
  ext i
  rw [mechForceGrad_apply, configCoordDeriv_configCover _ qLift hd, hcomp_eq, vecGrad_apply]

/-- Intrinsic unactuated potential gradient `∇_{q_u} V(q) ∈ ℝ^{n - k}` on `ConfigSpace isAngle`. -/
noncomputable def unactPotentialGrad {n k : ℕ} {isAngle : Fin n → Bool}
    (S : MechanicalLagrangian n k isAngle) (q : ConfigSpace isAngle) : Fin (n - k) → ℝ :=
  fun i ↦ configCoordDeriv S.P q (unactIdx S.hk i)

theorem unactPotentialGrad_def {n k : ℕ} {isAngle : Fin n → Bool}
    (S : MechanicalLagrangian n k isAngle) (q : ConfigSpace isAngle) :
    unactPotentialGrad S q = fun i ↦ configCoordDeriv S.P q (unactIdx S.hk i) := by rfl

@[simp]
theorem unactPotentialGrad_apply {n k : ℕ} {isAngle : Fin n → Bool}
    (S : MechanicalLagrangian n k isAngle) (q : ConfigSpace isAngle) (i : Fin (n - k)) :
    unactPotentialGrad S q i = configCoordDeriv S.P q (unactIdx S.hk i) := by rfl

theorem unactPotentialGrad_configCover {n k : ℕ} {isAngle : Fin n → Bool}
    (S : MechanicalLagrangian n k isAngle) (qLift : Fin n → ℝ) :
    unactPotentialGrad S (configCover isAngle qLift) =
      unactProjMatrix S.hk *ᵥ vecGrad (S.P ∘ configCover isAngle) qLift := by
  have hP : DifferentiableAt ℝ (S.P ∘ configCover isAngle) qLift :=
    S.hP_smooth.differentiable (by simp) qLift
  ext i
  rw [unactPotentialGrad_apply, configCoordDeriv_configCover S.P qLift hP,
    unactProjMatrix_mulVec_apply, vecGrad_apply]


end Papers.arxiv_2410_08653
