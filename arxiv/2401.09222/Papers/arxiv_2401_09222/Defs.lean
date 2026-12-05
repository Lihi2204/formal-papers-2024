module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Yunchen Tsai, Shingyu Leung, "Local
   Trajectory Variation Exponent (LTVE) for Visualizing Dynamical Systems", arXiv:2401.09222,
   https://arxiv.org/abs/2401.09222. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Analysis.Matrix.ContinuumStrain
public import TauCeti.Analysis.Matrix.Eigenvalues.Basic
public import TauCeti.Analysis.Matrix.Spectrum
public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.SpecialFunctions.Log.Basic

/-!
# Core Definitions for Local Trajectory Variation Exponent (LTVE)

Formalizes the foundational objects of Tsai and Leung, *Local Trajectory Variation Exponent
(LTVE) for Visualizing Dynamical Systems* (`arXiv:2401.09222`): particle trajectories of
non-autonomous ODEs, displacement trajectories, $k$-discrete trajectories and their linear
isomorphism with $\mathbb{R}^{kn}$, trajectory metrics, flow maps, right Cauchy-Green
deformation tensors, finite-time Lyapunov exponents (FTLE), Local Trajectory Variation (LTV),
Local Trajectory Variation Exponent (LTVE), spatial relaxation stencils ($\mathrm{RLTV}_1$,
$\mathrm{RLTV}_2$, $\mathrm{RLTV}_3$), and the uniform rectangular mesh algorithm.

## Main declarations

- `IsTrajectory`, `displacementTrajectory`: ODE solutions on $[t_0, t_0 + T]$ and relative
  displacements $\Psi_{\mathbf{x}_0}(t) = \mathbf{x}(t) - \mathbf{x}(t_0)$.
- `discreteTrajectory`, `discreteTrajectoryLinearEquiv`, `discreteTrajectoryFlatLinearEquiv`:
  uniform $k$-point time sampling on $[t_0, t_0 + T]$ and its canonical linear equivalences
  with $\mathbb{R}^{k \times n}$ and $\mathbb{R}^{kn}$.
- `IsTrajectoryMetric`, `IsTrajectoryMetric.nonneg`, `IsTrajectoryMetric.toMetricSpace`:
  trajectory metric axioms on a trajectory space $\Phi$.
- `IsFlowMap`, `cauchyGreenTensor`, `lambdaMax`, `lambdaMax_eq_opNorm_sq`, `ftle`,
  `ftle_eq_half_log`: flow map, Cauchy-Green tensor $\Delta_0^T(\mathbf{x})$, maximal
  eigenvalue $\Lambda_f(\mathbf{x}) = \|\nabla f(\mathbf{x})\|_{\mathrm{op}}^2$, and FTLE
  $\sigma_0^T(\mathbf{x})$.
- `sphereNeighborhood`, `ltv`, `ltve`, `twoPointDisplacement`, `ftleDisplacementProxy`,
  `ftleFiniteDiff`: $\delta$-sphere neighborhood $\mathcal{B}^\Omega_\delta(\mathbf{x})$, LTV,
  LTVE, and two-trajectory finite-difference FTLE comparison quantities.
- `firstOrderStencil`, `secondOrderStencil`, `thirdOrderStencil`, `rltv1`, `rltv2`, `rltv3`,
  `boxRltv`, `rltveOf`, `rectangularDomain`, `uniformMeshPoint`, `rltveMesh`: spatial relaxation
  schemes and Algorithm 1 on uniform Cartesian meshes.

## Source correspondence

- `content.tex`:
  `\label{Eqn:ODE}`, `\label{def_traj}` (Definitions 2.1–2.2), `\label{def_discrete}`
  (Definition 2.3), Trajectory Metric (Definition 2.4), `\label{eq:FTLE}`, LTV and LTVE
  (Definitions 3.1–3.2), $\Lambda_f$ (`content.tex:125`), $\mathcal{F}_\delta$
  (`content.tex:152`), Relaxed-LTV (Definitions 3.3–3.5), and Algorithm 1 (`content.tex:239-255`).
-/

@[expose] public section

open Set

namespace Papers.arxiv_2401_09222

/-! ### 1. Particle Trajectories, Displacement Trajectories & Discretization -/

section Trajectories

variable {E : Type*} [NormedAddCommGroup E]

/-- Displacement trajectory $\Psi_{\mathbf{x}_0}(t) = \mathbf{x}(t) - \mathbf{x}(t_0)$ measuring
relative displacement from the initial position at $t = t_0$. -/
def displacementTrajectory (x : ℝ → E) (t₀ t : ℝ) : E := x t - x t₀

/-- Definitional formula for `displacementTrajectory`. -/
theorem displacementTrajectory_def (x : ℝ → E) (t₀ : ℝ) :
    displacementTrajectory x t₀ = fun t ↦ x t - x t₀ := rfl

@[simp, grind =]
theorem displacementTrajectory_apply (x : ℝ → E) (t₀ t : ℝ) :
    displacementTrajectory x t₀ t = x t - x t₀ := rfl

theorem displacementTrajectory_self (x : ℝ → E) (t₀ : ℝ) :
    displacementTrajectory x t₀ t₀ = 0 := sub_self (x t₀)

end Trajectories

section ODETrajectories

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- A trajectory $\mathbf{x} : \mathbb{R} \to E$ of the non-autonomous velocity field
$\mathbf{v} : E \to \mathbb{R} \to E$ on $[t_0, t_0 + T]$ starting at
$\mathbf{x}(t_0) = \mathbf{x}_0$ and remaining in $\Omega$. -/
def IsTrajectory (v : E → ℝ → E) (Ω : Set E) (t₀ T : ℝ) (x₀ : E) (x : ℝ → E) : Prop :=
  x t₀ = x₀ ∧ ∀ t ∈ Icc t₀ (t₀ + T), x t ∈ Ω ∧ HasDerivAt x (v (x t) t) t

/-- Definitional characterization of `IsTrajectory`. -/
theorem isTrajectory_def (v : E → ℝ → E) (Ω : Set E) (t₀ T : ℝ) (x₀ : E) (x : ℝ → E) :
    IsTrajectory v Ω t₀ T x₀ x ↔
      x t₀ = x₀ ∧ ∀ t ∈ Icc t₀ (t₀ + T), x t ∈ Ω ∧ HasDerivAt x (v (x t) t) t :=
  Iff.rfl

/-- A trajectory satisfies its initial condition `x t₀ = x₀`. -/
theorem IsTrajectory.init {v : E → ℝ → E} {Ω : Set E} {t₀ T : ℝ} {x₀ : E} {x : ℝ → E}
    (hx : IsTrajectory v Ω t₀ T x₀ x) : x t₀ = x₀ := hx.1

/-- Every point of a trajectory on `[t₀, t₀ + T]` lies in `Ω`. -/
theorem IsTrajectory.mem_domain {v : E → ℝ → E} {Ω : Set E} {t₀ T : ℝ} {x₀ : E} {x : ℝ → E}
    (hx : IsTrajectory v Ω t₀ T x₀ x) {t : ℝ} (ht : t ∈ Icc t₀ (t₀ + T)) : x t ∈ Ω :=
  (hx.2 t ht).1

/-- A trajectory has derivative `v (x t) t` at every `t ∈ [t₀, t₀ + T]`. -/
theorem IsTrajectory.hasDerivAt {v : E → ℝ → E} {Ω : Set E} {t₀ T : ℝ} {x₀ : E} {x : ℝ → E}
    (hx : IsTrajectory v Ω t₀ T x₀ x) {t : ℝ} (ht : t ∈ Icc t₀ (t₀ + T)) :
    HasDerivAt x (v (x t) t) t :=
  (hx.2 t ht).2

/-- A trajectory is continuous on `[t₀, t₀ + T]`. -/
theorem IsTrajectory.continuousOn {v : E → ℝ → E} {Ω : Set E} {t₀ T : ℝ} {x₀ : E} {x : ℝ → E}
    (hx : IsTrajectory v Ω t₀ T x₀ x) : ContinuousOn x (Icc t₀ (t₀ + T)) := fun _ ht ↦
  (hx.hasDerivAt ht).continuousAt.continuousWithinAt

end ODETrajectories

section DiscreteTrajectories

/-- Uniform $k$-discrete trajectory $\Psi_\Delta(j) = \Psi(t_0 + j T / (k - 1))$ for
$j \in \mathrm{Fin}\,k$ ($2 \le k$). -/
noncomputable def discreteTrajectory {E : Type*} (t₀ T : ℝ) (k : ℕ) (Ψ : ℝ → E) (j : Fin k) : E :=
  Ψ (t₀ + (j : ℝ) * T / ((k : ℝ) - 1))

/-- Definitional formula for `discreteTrajectory`. -/
theorem discreteTrajectory_def {E : Type*} (t₀ T : ℝ) (k : ℕ) (Ψ : ℝ → E) (j : Fin k) :
    discreteTrajectory t₀ T k Ψ j = Ψ (t₀ + (j : ℝ) * T / ((k : ℝ) - 1)) := rfl

@[simp, grind =]
theorem discreteTrajectory_zero {E : Type*} (t₀ T : ℝ) (k : ℕ) [NeZero k] (Ψ : ℝ → E) :
    discreteTrajectory t₀ T k Ψ 0 = Ψ t₀ := by
  simp [discreteTrajectory]

theorem discreteTrajectory_last {E : Type*} (t₀ T : ℝ) {k : ℕ} (hk : 2 ≤ k) (Ψ : ℝ → E) :
    discreteTrajectory t₀ T k Ψ ⟨k - 1, Nat.sub_lt (by omega) zero_lt_one⟩ = Ψ (t₀ + T) := by
  have hk1 : (k : ℝ) - 1 ≠ 0 := by
    have : (2 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk
    linarith
  have hcast : ((k - 1 : ℕ) : ℝ) = (k : ℝ) - 1 := by
    rw [Nat.cast_sub (by omega : 1 ≤ k), Nat.cast_one]
  simp only [discreteTrajectory, hcast]
  rw [mul_div_cancel_left₀ T hk1]

/-- Sample time $t_0 + j T / (k - 1)$ lies in $[t_0, t_0 + T]$ when $0 \le T$ and $2 \le k$. -/
theorem discreteSampleTime_mem_Icc {t₀ T : ℝ} (hT : 0 ≤ T) {k : ℕ} (hk : 2 ≤ k) (j : Fin k) :
    t₀ + (j : ℝ) * T / ((k : ℝ) - 1) ∈ Icc t₀ (t₀ + T) := by
  have hk1 : 0 < (k : ℝ) - 1 := by
    have : (2 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk
    linarith
  have hj_le : (j : ℝ) ≤ (k : ℝ) - 1 := by
    have : (j : ℕ) ≤ k - 1 := Nat.le_sub_one_of_lt j.isLt
    have hcast : ((k - 1 : ℕ) : ℝ) = (k : ℝ) - 1 := by
      rw [Nat.cast_sub (by omega : 1 ≤ k), Nat.cast_one]
    rw [← hcast]
    exact_mod_cast this
  refine ⟨le_add_of_nonneg_right (div_nonneg (mul_nonneg (Nat.cast_nonneg _) hT) hk1.le), ?_⟩
  rw [add_le_add_iff_left, div_le_iff₀ hk1]
  exact (mul_le_mul_of_nonneg_right hj_le hT).trans_eq (mul_comm _ _)

/-- Canonical linear isomorphism between $k$-discrete trajectories in $\mathbb{R}^n$ and
$\mathbb{R}^{k \times n}$ (Euclidean space indexed by `Fin k × Fin n`). -/
noncomputable def discreteTrajectoryLinearEquiv (k n : ℕ) :
    (Fin k → EuclideanSpace ℝ (Fin n)) ≃ₗ[ℝ] EuclideanSpace ℝ (Fin k × Fin n) where
  toFun Ψ := WithLp.toLp 2 fun p : Fin k × Fin n ↦ Ψ p.1 p.2
  invFun v j := WithLp.toLp 2 fun i : Fin n ↦ v (j, i)
  left_inv Ψ := by ext j i; rfl
  right_inv v := by ext ⟨j, i⟩; rfl
  map_add' Ψ₁ Ψ₂ := by ext ⟨j, i⟩; rfl
  map_smul' c Ψ := by ext ⟨j, i⟩; rfl

@[simp, grind =]
theorem discreteTrajectoryLinearEquiv_apply (k n : ℕ) (Ψ : Fin k → EuclideanSpace ℝ (Fin n))
    (p : Fin k × Fin n) : discreteTrajectoryLinearEquiv k n Ψ p = Ψ p.1 p.2 := rfl

@[simp, grind =]
theorem discreteTrajectoryLinearEquiv_symm_apply (k n : ℕ) (v : EuclideanSpace ℝ (Fin k × Fin n))
    (j : Fin k) (i : Fin n) : (discreteTrajectoryLinearEquiv k n).symm v j i = v (j, i) := rfl

/-- Canonical linear isomorphism $L$ flattening $k$-discrete trajectories in $\mathbb{R}^n$ into
$\mathbb{R}^{kn}$ (`Fin (k * n) → ℝ`). -/
noncomputable def discreteTrajectoryFlatLinearEquiv (k n : ℕ) :
    (Fin k → EuclideanSpace ℝ (Fin n)) ≃ₗ[ℝ] (Fin (k * n) → ℝ) :=
  ((discreteTrajectoryLinearEquiv k n).trans (WithLp.linearEquiv 2 ℝ (Fin k × Fin n → ℝ))).trans
    (LinearEquiv.piCongrLeft ℝ (fun _ ↦ ℝ) finProdFinEquiv)

@[simp, grind =]
theorem discreteTrajectoryFlatLinearEquiv_apply (k n : ℕ) (Ψ : Fin k → EuclideanSpace ℝ (Fin n))
    (j : Fin k) (i : Fin n) :
    discreteTrajectoryFlatLinearEquiv k n Ψ (finProdFinEquiv (j, i)) = Ψ j i :=
  Equiv.piCongrLeft_apply_apply (fun _ ↦ ℝ) finProdFinEquiv
    (fun p : Fin k × Fin n ↦ (Ψ p.1).ofLp p.2) (j, i)

end DiscreteTrajectories

/-! ### 2. Trajectory Metrics -/

section TrajectoryMetric

/-- Predicate asserting that $d : \Phi \times \Phi \to \mathbb{R}$ is a trajectory metric
(identity of indiscernibles, symmetry, and triangle inequality). -/
structure IsTrajectoryMetric {Φ : Type*} (d : Φ → Φ → ℝ) : Prop where
  /-- Identity of indiscernibles: `d Ψ₁ Ψ₂ = 0 ↔ Ψ₁ = Ψ₂`. -/
  eq_zero_iff : ∀ Ψ₁ Ψ₂ : Φ, d Ψ₁ Ψ₂ = 0 ↔ Ψ₁ = Ψ₂
  /-- Symmetry: `d Ψ₁ Ψ₂ = d Ψ₂ Ψ₁`. -/
  symm : ∀ Ψ₁ Ψ₂ : Φ, d Ψ₁ Ψ₂ = d Ψ₂ Ψ₁
  /-- Triangle inequality: `d Ψ₁ Ψ₃ ≤ d Ψ₁ Ψ₂ + d Ψ₂ Ψ₃`. -/
  triangle : ∀ Ψ₁ Ψ₂ Ψ₃ : Φ, d Ψ₁ Ψ₃ ≤ d Ψ₁ Ψ₂ + d Ψ₂ Ψ₃

theorem IsTrajectoryMetric.self {Φ : Type*} {d : Φ → Φ → ℝ} (hd : IsTrajectoryMetric d)
    (Ψ : Φ) : d Ψ Ψ = 0 :=
  (hd.eq_zero_iff Ψ Ψ).mpr rfl

theorem IsTrajectoryMetric.nonneg {Φ : Type*} {d : Φ → Φ → ℝ} (hd : IsTrajectoryMetric d)
    (Ψ₁ Ψ₂ : Φ) : 0 ≤ d Ψ₁ Ψ₂ := by
  have h := hd.triangle Ψ₁ Ψ₂ Ψ₁
  rw [hd.self, hd.symm Ψ₂ Ψ₁] at h
  linarith

/-- Package a trajectory metric `IsTrajectoryMetric d` as a Mathlib `MetricSpace`. -/
@[instance_reducible]
def IsTrajectoryMetric.toMetricSpace {Φ : Type*} {d : Φ → Φ → ℝ}
    (hd : IsTrajectoryMetric d) : MetricSpace Φ where
  dist := d
  dist_self := hd.self
  dist_comm := hd.symm
  dist_triangle := hd.triangle
  eq_of_dist_eq_zero h := (hd.eq_zero_iff _ _).mp h

/-- Any `MetricSpace` distance function satisfies `IsTrajectoryMetric`. -/
theorem isTrajectoryMetric_dist {Φ : Type*} [MetricSpace Φ] :
    IsTrajectoryMetric (dist : Φ → Φ → ℝ) where
  eq_zero_iff _ _ := dist_eq_zero
  symm := dist_comm
  triangle := dist_triangle

end TrajectoryMetric

/-! ### 3. Flow Map, Cauchy-Green Tensor & Finite-Time Lyapunov Exponent (FTLE) -/

section Ftle

/-- A flow map $f : E \to E$ on $\Omega$ over $[t_0, t_0 + T]$ assigns to each
$\mathbf{x}_0 \in \Omega$ the terminal value $\mathbf{x}(t_0 + T)$ of a trajectory starting at
$\mathbf{x}_0$. -/
def IsFlowMap {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (v : E → ℝ → E) (Ω : Set E) (t₀ T : ℝ) (f : E → E) : Prop :=
  ∀ x₀ ∈ Ω, ∃ x : ℝ → E, IsTrajectory v Ω t₀ T x₀ x ∧ f x₀ = x (t₀ + T)

/-- Definitional characterization of `IsFlowMap`. -/
theorem isFlowMap_def {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (v : E → ℝ → E) (Ω : Set E) (t₀ T : ℝ) (f : E → E) :
    IsFlowMap v Ω t₀ T f ↔
      ∀ x₀ ∈ Ω, ∃ x : ℝ → E, IsTrajectory v Ω t₀ T x₀ x ∧ f x₀ = x (t₀ + T) :=
  Iff.rfl

/-- A flow map over `[t₀, t₀ + T]` (`0 ≤ T`) maps `Ω` into `Ω`. -/
theorem IsFlowMap.mapsTo {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {v : E → ℝ → E} {Ω : Set E} {t₀ T : ℝ} {f : E → E}
    (hf : IsFlowMap v Ω t₀ T f) (hT : 0 ≤ T) : MapsTo f Ω Ω := by
  intro x₀ hx₀
  obtain ⟨x, hx, hfx⟩ := hf x₀ hx₀
  rw [hfx]
  exact hx.mem_domain ⟨by linarith, by linarith⟩

/-- Right Cauchy-Green deformation tensor
$\Delta_0^T(\mathbf{x}) = [\nabla f(\mathbf{x})]^T \nabla f(\mathbf{x})$. -/
noncomputable def cauchyGreenTensor {n : ℕ}
    (f : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n))
    (x : EuclideanSpace ℝ (Fin n)) : Matrix (Fin n) (Fin n) ℝ :=
  Matrix.rightCauchyGreen (Matrix.deformationMatrix f x)

/-- Definitional formula for `cauchyGreenTensor`. -/
theorem cauchyGreenTensor_def {n : ℕ}
    (f : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n))
    (x : EuclideanSpace ℝ (Fin n)) :
    cauchyGreenTensor f x = Matrix.rightCauchyGreen (Matrix.deformationMatrix f x) := rfl

theorem isSymm_cauchyGreenTensor {n : ℕ}
    (f : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n))
    (x : EuclideanSpace ℝ (Fin n)) : (cauchyGreenTensor f x).IsSymm :=
  Matrix.isSymm_rightCauchyGreen _

theorem posSemidef_cauchyGreenTensor {n : ℕ}
    (f : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n))
    (x : EuclideanSpace ℝ (Fin n)) : (cauchyGreenTensor f x).PosSemidef :=
  Matrix.posSemidef_rightCauchyGreen _

/-- Largest eigenvalue $\Lambda_f(\mathbf{x}) = \lambda_{\max}(\Delta_0^T(\mathbf{x}))$ of the
right Cauchy-Green deformation tensor on $\mathbb{R}^n$ ($n \ge 1$). -/
noncomputable def lambdaMax {n : ℕ} [NeZero n]
    (f : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n))
    (x : EuclideanSpace ℝ (Fin n)) : ℝ :=
  ((posSemidef_cauchyGreenTensor f x).isHermitian).eigenvalues₀
    ⟨0, by rw [Fintype.card_fin]; exact NeZero.pos n⟩

/-- Definitional formula for `lambdaMax`. -/
theorem lambdaMax_def {n : ℕ} [NeZero n]
    (f : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n))
    (x : EuclideanSpace ℝ (Fin n)) :
    lambdaMax f x = ((posSemidef_cauchyGreenTensor f x).isHermitian).eigenvalues₀
      ⟨0, by rw [Fintype.card_fin]; exact NeZero.pos n⟩ := rfl

/-- Nonnegativity `0 ≤ lambdaMax f x` from positive semidefiniteness of $\Delta_0^T(\mathbf{x})$. -/
theorem lambdaMax_nonneg {n : ℕ} [NeZero n]
    (f : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n))
    (x : EuclideanSpace ℝ (Fin n)) : 0 ≤ lambdaMax f x :=
  (posSemidef_cauchyGreenTensor f x).eigenvalues₀_nonneg _

open scoped Matrix.Norms.L2Operator in
/-- Spectral-norm characterization
$\Lambda_f(\mathbf{x}) = \|\nabla f(\mathbf{x})\|_{\mathrm{op}}^2$ relating the maximum
eigenvalue of $\Delta_0^T(\mathbf{x})$ to the Euclidean operator norm of $\nabla f(\mathbf{x})$. -/
theorem lambdaMax_eq_opNorm_sq {n : ℕ} [NeZero n]
    (f : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n))
    (x : EuclideanSpace ℝ (Fin n)) :
    lambdaMax f x = ‖fderiv ℝ f x‖ ^ 2 := by
  let F := Matrix.deformationMatrix f x
  let C := Matrix.rightCauchyGreen F
  have hC : C.PosSemidef := Matrix.posSemidef_rightCauchyGreen F
  have hH : C.IsHermitian := hC.isHermitian
  let idx0 : Fin (Fintype.card (Fin n)) := ⟨0, by rw [Fintype.card_fin]; exact NeZero.pos n⟩
  have h_le : hH.eigenvalues₀ idx0 ≤ ‖fderiv ℝ f x‖ ^ 2 := by
    let i₀ : Fin n := Fintype.equivOfCardEq (by simp) idx0
    let u := hH.eigenvectorBasis i₀
    have hu_norm : ‖u‖ = 1 := hH.eigenvectorBasis.orthonormal.1 i₀
    have hu_eig : C.toEuclideanLin u = hH.eigenvalues i₀ • u :=
      hH.toEuclideanLin_eigenvectorBasis i₀
    have heig_eq : hH.eigenvalues i₀ = hH.eigenvalues₀ idx0 :=
      hH.eigenvalues_apply_equivOfCardEq idx0
    have h1 : inner ℝ u (C.toEuclideanLin u) = hH.eigenvalues₀ idx0 := by
      rw [hu_eig, inner_smul_right, real_inner_self_eq_norm_sq, hu_norm, one_pow, mul_one,
        heig_eq]
    have h2 : inner ℝ u (C.toEuclideanLin u) = ‖F.toEuclideanLin u‖ ^ 2 :=
      Matrix.inner_rightCauchyGreen_toEuclideanLin F u
    rw [Matrix.deformationMatrix_mulVec] at h2
    have h3 : ‖fderiv ℝ f x u‖ ≤ ‖fderiv ℝ f x‖ * ‖u‖ := ContinuousLinearMap.le_opNorm _ u
    rw [hu_norm, mul_one] at h3
    calc hH.eigenvalues₀ idx0 = ‖fderiv ℝ f x u‖ ^ 2 := by linarith
      _ ≤ ‖fderiv ℝ f x‖ ^ 2 := pow_le_pow_left₀ (norm_nonneg _) h3 2
  have h_ge : ‖fderiv ℝ f x‖ ^ 2 ≤ hH.eigenvalues₀ idx0 := by
    rw [← Matrix.l2_opNorm_deformationMatrix f x, ← Matrix.l2_opNorm_rightCauchyGreen F]
    change ‖C‖ ≤ hH.eigenvalues₀ idx0
    rw [Matrix.l2_opNorm_def]
    refine ContinuousLinearMap.opNorm_le_bound _ (hC.eigenvalues₀_nonneg idx0) fun v ↦ ?_
    let b := hH.eigenvectorBasis
    have hv_sum : v = ∑ i : Fin n, (b.repr v).ofLp i • b i := (b.sum_repr v).symm
    let w : EuclideanSpace ℝ (Fin n) :=
      WithLp.toLp 2 fun i : Fin n ↦ hH.eigenvalues i * (b.repr v).ofLp i
    have hw_repr : b.repr.symm w = ∑ i : Fin n, (hH.eigenvalues i * (b.repr v).ofLp i) • b i := by
      conv_lhs => rw [← b.sum_repr (b.repr.symm w)]
      simp [w]
    have hCv : C.toEuclideanLin v = b.repr.symm w := by
      conv_lhs => rw [hv_sum]
      rw [map_sum, hw_repr]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [map_smul, hH.toEuclideanLin_eigenvectorBasis i, smul_smul, mul_comm]; rfl
    have h_norm_sq : ‖C.toEuclideanLin v‖ ^ 2 =
        ∑ i : Fin n, (hH.eigenvalues i * (b.repr v).ofLp i) ^ 2 := by
      rw [hCv, LinearIsometryEquiv.norm_map, PiLp.norm_sq_eq_of_L2]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      simp [w, ← abs_mul]
    have hv_norm_sq : ‖v‖ ^ 2 = ∑ i : Fin n, (b.repr v).ofLp i ^ 2 := by
      rw [← b.repr.norm_map v, PiLp.norm_sq_eq_of_L2]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      simp
    have h_term : ∀ i : Fin n,
        (hH.eigenvalues i * (b.repr v).ofLp i) ^ 2 ≤
          (hH.eigenvalues₀ idx0) ^ 2 * (b.repr v).ofLp i ^ 2 := by
      intro i
      let j : Fin (Fintype.card (Fin n)) := (Fintype.equivOfCardEq (by simp)).symm i
      have h_eq : hH.eigenvalues i = hH.eigenvalues₀ j := by
        simpa [j] using hH.eigenvalues_apply_equivOfCardEq j
      have hnonneg : 0 ≤ hH.eigenvalues i := by
        rw [h_eq]
        exact hC.eigenvalues₀_nonneg j
      have hle_max : hH.eigenvalues i ≤ hH.eigenvalues₀ idx0 := by
        rw [h_eq]
        exact hH.eigenvalues₀_antitone (Fin.zero_le j)
      have hsq : (hH.eigenvalues i) ^ 2 ≤ (hH.eigenvalues₀ idx0) ^ 2 :=
        pow_le_pow_left₀ hnonneg hle_max 2
      calc (hH.eigenvalues i * (b.repr v).ofLp i) ^ 2
        _ = (hH.eigenvalues i) ^ 2 * (b.repr v).ofLp i ^ 2 := by ring
        _ ≤ (hH.eigenvalues₀ idx0) ^ 2 * (b.repr v).ofLp i ^ 2 :=
            mul_le_mul_of_nonneg_right hsq (sq_nonneg _)
    have h_total : ‖C.toEuclideanLin v‖ ^ 2 ≤ (hH.eigenvalues₀ idx0 * ‖v‖) ^ 2 := by
      rw [h_norm_sq, mul_pow, hv_norm_sq, Finset.mul_sum]
      exact Finset.sum_le_sum fun i _ ↦ h_term i
    have h_abs : |‖C.toEuclideanLin v‖| ≤ |hH.eigenvalues₀ idx0 * ‖v‖| :=
      sq_le_sq.mp h_total
    rwa [abs_of_nonneg (norm_nonneg _),
      abs_of_nonneg (mul_nonneg (hC.eigenvalues₀_nonneg idx0) (norm_nonneg v))] at h_abs
  exact le_antisymm h_le h_ge

/-- Finite-Time Lyapunov Exponent (FTLE)
$\sigma_0^T(\mathbf{x}) = \frac{1}{|T|} \ln\sqrt{\Lambda_f(\mathbf{x})}$. -/
noncomputable def ftle {n : ℕ} [NeZero n]
    (f : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)) (T : ℝ)
    (x : EuclideanSpace ℝ (Fin n)) : ℝ :=
  (1 / |T|) * Real.log (Real.sqrt (lambdaMax f x))

/-- Definitional formula for `ftle`. -/
theorem ftle_def {n : ℕ} [NeZero n]
    (f : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)) (T : ℝ)
    (x : EuclideanSpace ℝ (Fin n)) :
    ftle f T x = (1 / |T|) * Real.log (Real.sqrt (lambdaMax f x)) := rfl

/-- Equivalent form $\sigma_0^T(\mathbf{x}) = \frac{1}{2|T|}\ln \Lambda_f(\mathbf{x})$. -/
theorem ftle_eq_half_log {n : ℕ} [NeZero n]
    (f : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)) (T : ℝ)
    (x : EuclideanSpace ℝ (Fin n)) :
    ftle f T x = (1 / (2 * |T|)) * Real.log (lambdaMax f x) := by
  rw [ftle_def, Real.log_sqrt (lambdaMax_nonneg f x)]
  ring

/-- Identity map has `lambdaMax id x = 1` and `ftle id T x = 0`. -/
@[simp, grind =]
theorem lambdaMax_id {n : ℕ} [NeZero n] (x : EuclideanSpace ℝ (Fin n)) :
    lambdaMax id x = 1 := by
  rw [lambdaMax_eq_opNorm_sq, fderiv_id]
  have : Nontrivial (EuclideanSpace ℝ (Fin n)) := by
    refine ⟨0, EuclideanSpace.single ⟨0, NeZero.pos n⟩ 1, fun h ↦ ?_⟩
    have h0 := congrFun (congrArg WithLp.ofLp h) ⟨0, NeZero.pos n⟩
    simp at h0
  simp

@[simp, grind =]
theorem ftle_id {n : ℕ} [NeZero n] (T : ℝ) (x : EuclideanSpace ℝ (Fin n)) :
    ftle id T x = 0 := by
  simp [ftle_def]

end Ftle

/-! ### 4. Local Trajectory Variation (LTV), LTVE & Two-Point Proxy -/

section Ltv

variable {E Φ : Type*} [NormedAddCommGroup E]

/-- Discrete $2$-trajectory displacement map $\mathbf{x} \mapsto (0, f(\mathbf{x}) - \mathbf{x})$
used to relate LTVE to FTLE (`content.tex:148-151`). -/
def twoPointDisplacement (f : E → E) (x : E) : Fin 2 → E :=
  ![0, f x - x]

/-- Definitional formula for `twoPointDisplacement`. -/
theorem twoPointDisplacement_def (f : E → E) (x : E) :
    twoPointDisplacement f x = ![0, f x - x] := rfl

@[simp, grind =]
theorem twoPointDisplacement_zero (f : E → E) (x : E) :
    twoPointDisplacement f x 0 = 0 := rfl

@[simp, grind =]
theorem twoPointDisplacement_one (f : E → E) (x : E) :
    twoPointDisplacement f x 1 = f x - x := rfl

end Ltv

section LtvNormed

variable {E Φ : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- A $2$-point discrete sampling of the displacement trajectory of an ODE trajectory `x` starting
at `x₀` with `f x₀ = x (t₀ + T)` agrees with `twoPointDisplacement f x₀` (`content.tex:148-150`). -/
theorem discreteTrajectory_two_displacementTrajectory {v : E → ℝ → E} {Ω : Set E}
    {t₀ T : ℝ} {x₀ : E} {x : ℝ → E} {f : E → E}
    (hx : IsTrajectory v Ω t₀ T x₀ x) (hfx : f x₀ = x (t₀ + T)) :
    discreteTrajectory t₀ T 2 (displacementTrajectory x t₀) = twoPointDisplacement f x₀ := by
  ext j
  fin_cases j
  · simp
  · simp [discreteTrajectory_def, displacementTrajectory_apply, hx.init, hfx,
      show (2 : ℝ) - 1 = 1 by norm_num]

/-- A flow map `IsFlowMap v Ω t₀ T f` induces the $2$-point discrete displacement map
`twoPointDisplacement f` on every `x₀ ∈ Ω` (`content.tex:122, 148-150`). -/
theorem IsFlowMap.discreteTrajectory_two_eq {v : E → ℝ → E} {Ω : Set E} {t₀ T : ℝ} {f : E → E}
    (hf : IsFlowMap v Ω t₀ T f) {x₀ : E} (hx₀ : x₀ ∈ Ω) :
    ∃ x : ℝ → E, IsTrajectory v Ω t₀ T x₀ x ∧
      discreteTrajectory t₀ T 2 (displacementTrajectory x t₀) = twoPointDisplacement f x₀ := by
  obtain ⟨x, hx, hfx⟩ := hf x₀ hx₀
  exact ⟨x, hx, discreteTrajectory_two_displacementTrajectory hx hfx⟩

/-- Unit-sphere perturbation neighborhood $\mathcal{B}^\Omega_\delta(\mathbf{x})$. -/
def sphereNeighborhood (Ω : Set E) (δ : ℝ) (x : E) : Set E :=
  {u : E | ‖u‖ = 1 ∧ x + δ • u ∈ Ω}

/-- Definitional membership characterization for `sphereNeighborhood`. -/
@[simp, grind =]
theorem mem_sphereNeighborhood_iff (Ω : Set E) (δ : ℝ) (x u : E) :
    u ∈ sphereNeighborhood Ω δ x ↔ ‖u‖ = 1 ∧ x + δ • u ∈ Ω := Iff.rfl

/-- Local Trajectory Variation
$\mathrm{LTV}(\mathbf{x}; \delta, T)$ over $\mathcal{B}^\Omega_\delta(\mathbf{x})$. -/
noncomputable def ltv (d : Φ → Φ → ℝ) (Γ : E → Φ) (Ω : Set E) (δ : ℝ) (x : E) : ℝ :=
  sSup ((fun u ↦ d (Γ (x + δ • u)) (Γ x)) '' sphereNeighborhood Ω δ x)

/-- Definitional formula for `ltv`. -/
theorem ltv_def (d : Φ → Φ → ℝ) (Γ : E → Φ) (Ω : Set E) (δ : ℝ) (x : E) :
    ltv d Γ Ω δ x = sSup ((fun u ↦ d (Γ (x + δ • u)) (Γ x)) '' sphereNeighborhood Ω δ x) := rfl

/-- Local Trajectory Variation Exponent
$\mathrm{LTVE}(\mathbf{x}; \delta, T) = \frac{1}{|T|}\ln(\mathrm{LTV}/\delta)$. -/
noncomputable def ltve (d : Φ → Φ → ℝ) (Γ : E → Φ) (Ω : Set E) (δ T : ℝ) (x : E) : ℝ :=
  (1 / |T|) * Real.log ((1 / δ) * ltv d Γ Ω δ x)

/-- Definitional formula for `ltve`. -/
theorem ltve_def (d : Φ → Φ → ℝ) (Γ : E → Φ) (Ω : Set E) (δ T : ℝ) (x : E) :
    ltve d Γ Ω δ T x = (1 / |T|) * Real.log ((1 / δ) * ltv d Γ Ω δ x) := rfl

/-- Finite-difference flow displacement variation $\mathcal{F}_\delta(\mathbf{x})$
(`content.tex:152`). -/
noncomputable def ftleDisplacementProxy (f : E → E) (Ω : Set E) (δ : ℝ) (x : E) : ℝ :=
  sSup ((fun u ↦ ‖f (x + δ • u) - f x‖) '' sphereNeighborhood Ω δ x)

/-- Definitional formula for `ftleDisplacementProxy`. -/
theorem ftleDisplacementProxy_def (f : E → E) (Ω : Set E) (δ : ℝ) (x : E) :
    ftleDisplacementProxy f Ω δ x =
      sSup ((fun u ↦ ‖f (x + δ • u) - f x‖) '' sphereNeighborhood Ω δ x) := rfl

/-- Finite-difference FTLE approximation $\frac{1}{|T|}\ln(\mathcal{F}_\delta(\mathbf{x})/\delta)$
(`content.tex:152`). -/
noncomputable def ftleFiniteDiff (f : E → E) (Ω : Set E) (δ T : ℝ) (x : E) : ℝ :=
  (1 / |T|) * Real.log (ftleDisplacementProxy f Ω δ x / δ)

/-- Definitional formula for `ftleFiniteDiff`. -/
theorem ftleFiniteDiff_def (f : E → E) (Ω : Set E) (δ T : ℝ) (x : E) :
    ftleFiniteDiff f Ω δ T x = (1 / |T|) * Real.log (ftleDisplacementProxy f Ω δ x / δ) := rfl

end LtvNormed

/-! ### 5. Spatial Relaxation Schemes & Rectangular Mesh Algorithm -/

section Relaxation

/-- First-order relaxation stencil $\{\pm e_j \mid j \in \mathrm{Fin}\,n\}$ in $\mathbb{R}^n$. -/
noncomputable def firstOrderStencil (n : ℕ) : Set (EuclideanSpace ℝ (Fin n)) :=
  {u | ∃ (j : Fin n) (s : ℝ), (s = 1 ∨ s = -1) ∧ u = s • EuclideanSpace.single j 1}

/-- Definitional membership characterization for `firstOrderStencil`. -/
@[simp, grind =]
theorem mem_firstOrderStencil_iff (n : ℕ) (u : EuclideanSpace ℝ (Fin n)) :
    u ∈ firstOrderStencil n ↔
      ∃ (j : Fin n) (s : ℝ), (s = 1 ∨ s = -1) ∧ u = s • EuclideanSpace.single j 1 :=
  Iff.rfl

/-- Second-order relaxation stencil $\mathcal{N} = \{\sum_j c_j e_j \mid c_j \in \{-1, 0, 1\}\}$
in $\mathbb{R}^n$ (`content.tex:218`). -/
noncomputable def secondOrderStencil (n : ℕ) : Set (EuclideanSpace ℝ (Fin n)) :=
  {u | ∀ j : Fin n, u j = -1 ∨ u j = 0 ∨ u j = 1}

/-- Definitional membership characterization for `secondOrderStencil`. -/
@[simp, grind =]
theorem mem_secondOrderStencil_iff (n : ℕ) (u : EuclideanSpace ℝ (Fin n)) :
    u ∈ secondOrderStencil n ↔ ∀ j : Fin n, u j = -1 ∨ u j = 0 ∨ u j = 1 :=
  Iff.rfl

/-- Third-order relaxation stencil $\mathcal{N}' = (\mathcal{N} + \{e_i\}) \setminus \{2 e_i\}$
(`content.tex:227`). -/
noncomputable def thirdOrderStencil (n : ℕ) : Set (EuclideanSpace ℝ (Fin n)) :=
  {v | ∃ (u : EuclideanSpace ℝ (Fin n)) (i : Fin n),
    u ∈ secondOrderStencil n ∧ v = u + EuclideanSpace.single i 1} \
    {v | ∃ i : Fin n, v = (2 : ℝ) • EuclideanSpace.single i 1}

/-- Definitional membership characterization for `thirdOrderStencil`. -/
@[simp, grind =]
theorem mem_thirdOrderStencil_iff (n : ℕ) (v : EuclideanSpace ℝ (Fin n)) :
    v ∈ thirdOrderStencil n ↔
      (∃ (u : EuclideanSpace ℝ (Fin n)) (i : Fin n),
        u ∈ secondOrderStencil n ∧ v = u + EuclideanSpace.single i 1) ∧
      ¬ ∃ i : Fin n, v = (2 : ℝ) • EuclideanSpace.single i 1 :=
  Iff.rfl

/-- First-order relaxed LTV (`content.tex:213`). -/
noncomputable def rltv1 {n : ℕ} {Φ : Type*} (d : Φ → Φ → ℝ)
    (Γ : EuclideanSpace ℝ (Fin n) → Φ) (Ω : Set (EuclideanSpace ℝ (Fin n)))
    (δ : ℝ) (x : EuclideanSpace ℝ (Fin n)) : ℝ :=
  sSup ((fun u ↦ d (Γ (x + δ • u)) (Γ x)) '' (firstOrderStencil n ∩ sphereNeighborhood Ω δ x))

/-- Definitional formula for `rltv1`. -/
theorem rltv1_def {n : ℕ} {Φ : Type*} (d : Φ → Φ → ℝ)
    (Γ : EuclideanSpace ℝ (Fin n) → Φ) (Ω : Set (EuclideanSpace ℝ (Fin n)))
    (δ : ℝ) (x : EuclideanSpace ℝ (Fin n)) :
    rltv1 d Γ Ω δ x =
      sSup ((fun u ↦ d (Γ (x + δ • u)) (Γ x)) ''
        (firstOrderStencil n ∩ sphereNeighborhood Ω δ x)) :=
  rfl

/-- Second-order relaxed LTV using literal $\mathcal{N} \cap \mathcal{B}^\Omega_\delta(\mathbf{x})$
(`content.tex:220`). -/
noncomputable def rltv2 {n : ℕ} {Φ : Type*} (d : Φ → Φ → ℝ)
    (Γ : EuclideanSpace ℝ (Fin n) → Φ) (Ω : Set (EuclideanSpace ℝ (Fin n)))
    (δ : ℝ) (x : EuclideanSpace ℝ (Fin n)) : ℝ :=
  sSup ((fun u ↦ d (Γ (x + δ • u)) (Γ x)) '' (secondOrderStencil n ∩ sphereNeighborhood Ω δ x))

/-- Definitional formula for `rltv2`. -/
theorem rltv2_def {n : ℕ} {Φ : Type*} (d : Φ → Φ → ℝ)
    (Γ : EuclideanSpace ℝ (Fin n) → Φ) (Ω : Set (EuclideanSpace ℝ (Fin n)))
    (δ : ℝ) (x : EuclideanSpace ℝ (Fin n)) :
    rltv2 d Γ Ω δ x =
      sSup ((fun u ↦ d (Γ (x + δ • u)) (Γ x)) ''
        (secondOrderStencil n ∩ sphereNeighborhood Ω δ x)) :=
  rfl

/-- Third-order relaxed LTV using literal $\mathcal{N}' \cap \mathcal{B}^\Omega_\delta(\mathbf{x})$
(`content.tex:229`). -/
noncomputable def rltv3 {n : ℕ} {Φ : Type*} (d : Φ → Φ → ℝ)
    (Γ : EuclideanSpace ℝ (Fin n) → Φ) (Ω : Set (EuclideanSpace ℝ (Fin n)))
    (δ : ℝ) (x : EuclideanSpace ℝ (Fin n)) : ℝ :=
  sSup ((fun u ↦ d (Γ (x + δ • u)) (Γ x)) '' (thirdOrderStencil n ∩ sphereNeighborhood Ω δ x))

/-- Definitional formula for `rltv3`. -/
theorem rltv3_def {n : ℕ} {Φ : Type*} (d : Φ → Φ → ℝ)
    (Γ : EuclideanSpace ℝ (Fin n) → Φ) (Ω : Set (EuclideanSpace ℝ (Fin n)))
    (δ : ℝ) (x : EuclideanSpace ℝ (Fin n)) :
    rltv3 d Γ Ω δ x =
      sSup ((fun u ↦ d (Γ (x + δ • u)) (Γ x)) ''
        (thirdOrderStencil n ∩ sphereNeighborhood Ω δ x)) :=
  rfl

/-- Box-neighborhood relaxed LTV over stencil $S$ with $\mathbf{x} + \delta\mathbf{u} \in \Omega$,
without enforcing $\|\mathbf{u}\|_2 = 1$. -/
noncomputable def boxRltv {n : ℕ} {Φ : Type*} (d : Φ → Φ → ℝ)
    (Γ : EuclideanSpace ℝ (Fin n) → Φ) (Ω : Set (EuclideanSpace ℝ (Fin n)))
    (S : Set (EuclideanSpace ℝ (Fin n))) (δ : ℝ) (x : EuclideanSpace ℝ (Fin n)) : ℝ :=
  sSup ((fun u ↦ d (Γ (x + δ • u)) (Γ x)) '' {u ∈ S | x + δ • u ∈ Ω})

/-- Definitional formula for `boxRltv`. -/
theorem boxRltv_def {n : ℕ} {Φ : Type*} (d : Φ → Φ → ℝ)
    (Γ : EuclideanSpace ℝ (Fin n) → Φ) (Ω : Set (EuclideanSpace ℝ (Fin n)))
    (S : Set (EuclideanSpace ℝ (Fin n))) (δ : ℝ) (x : EuclideanSpace ℝ (Fin n)) :
    boxRltv d Γ Ω S δ x =
      sSup ((fun u ↦ d (Γ (x + δ • u)) (Γ x)) '' {u ∈ S | x + δ • u ∈ Ω}) :=
  rfl

/-- Relaxed LTVE associated with any relaxed LTV value $R$. -/
noncomputable def rltveOf (R δ T : ℝ) : ℝ :=
  (1 / |T|) * Real.log ((1 / δ) * R)

/-- Definitional formula for `rltveOf`. -/
theorem rltveOf_def (R δ T : ℝ) : rltveOf R δ T = (1 / |T|) * Real.log ((1 / δ) * R) := rfl

/-- Rectangular computation domain $[x_{1,0}, x_{1,1}] \times \dots \times [x_{n,0}, x_{n,1}]$
(`content.tex:237`). -/
def rectangularDomain {n : ℕ} (lo hi : Fin n → ℝ) : Set (EuclideanSpace ℝ (Fin n)) :=
  {x | ∀ j : Fin n, x j ∈ Icc (lo j) (hi j)}

@[simp, grind =]
theorem mem_rectangularDomain_iff {n : ℕ} (lo hi : Fin n → ℝ) (x : EuclideanSpace ℝ (Fin n)) :
    x ∈ rectangularDomain lo hi ↔ ∀ j : Fin n, x j ∈ Icc (lo j) (hi j) := Iff.rfl

/-- Uniform Cartesian mesh node $\mathbf{x}_{\mathbf{m}} = \mathbf{x}_0 + \delta \mathbf{m}$
for multi-index $\mathbf{m} : \mathrm{Fin}\,n \to \mathbb{N}$ (`content.tex:245`). -/
noncomputable def uniformMeshPoint {n : ℕ} (lo : Fin n → ℝ) (δ : ℝ) (m : Fin n → ℕ) :
    EuclideanSpace ℝ (Fin n) :=
  WithLp.toLp 2 fun j : Fin n ↦ lo j + δ * (m j : ℝ)

@[simp, grind =]
theorem uniformMeshPoint_apply {n : ℕ} (lo : Fin n → ℝ) (δ : ℝ) (m : Fin n → ℕ) (j : Fin n) :
    uniformMeshPoint lo δ m j = lo j + δ * (m j : ℝ) := rfl

/-- Algorithm 1 (`RLTVE`, `content.tex:239-255`): evaluates the relaxed LTVE field on uniform
Cartesian mesh nodes $\mathbf{x}_{\mathbf{m}}$ using stencil $S$. -/
noncomputable def rltveMesh {n : ℕ} {Φ : Type*} (d : Φ → Φ → ℝ)
    (Γ : EuclideanSpace ℝ (Fin n) → Φ) (Ω : Set (EuclideanSpace ℝ (Fin n)))
    (S : Set (EuclideanSpace ℝ (Fin n))) (lo : Fin n → ℝ) (δ T : ℝ)
    (m : Fin n → ℕ) : ℝ :=
  rltveOf (boxRltv d Γ Ω S δ (uniformMeshPoint lo δ m)) δ T

/-- Definitional formula for `rltveMesh`. -/
theorem rltveMesh_def {n : ℕ} {Φ : Type*} (d : Φ → Φ → ℝ)
    (Γ : EuclideanSpace ℝ (Fin n) → Φ) (Ω : Set (EuclideanSpace ℝ (Fin n)))
    (S : Set (EuclideanSpace ℝ (Fin n))) (lo : Fin n → ℝ) (δ T : ℝ) (m : Fin n → ℕ) :
    rltveMesh d Γ Ω S lo δ T m =
      rltveOf (boxRltv d Γ Ω S δ (uniformMeshPoint lo δ m)) δ T :=
  rfl

end Relaxation

end Papers.arxiv_2401_09222
