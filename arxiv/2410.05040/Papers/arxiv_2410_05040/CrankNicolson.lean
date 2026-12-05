module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Gabriel R. Barrenechea, Tristan Pryer, Alex
   Trenam, "A nodally bound-preserving discontinuous Galerkin method for the drift-diffusion
   equation", arXiv:2410.05040v1, https://arxiv.org/abs/2410.05040v1. Original paper copyright (c)
   2025 the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2410_05040.NodalDG
public import Papers.arxiv_2410_05040.Extragradient

import Mathlib.Analysis.InnerProductSpace.Dual
import Mathlib.Analysis.Normed.Module.FiniteDimension
import Mathlib.Topology.Algebra.Module.FiniteDimension

/-!
# Sections 5.1 and 6: Crank–Nicolson Time Discretisation and Extragradient Stiffness Assembly

Formalizes Section 5.1 (`\eqref{eq:Crank-Nicolson-disc}`) and the finite-element stiffness/load
realization of Section 6 (`\eqref{eq:iteration}`) of Barrenechea, Pryer, and Trenam
(`arXiv:2410.05040`):

* Section 5.1: unconstrained Crank–Nicolson well-posedness (`IsCrankNicolsonSol`,
  `existsUnique_crankNicolsonStep_of_coercive`, `crankNicolsonSeq`), energy identity and stability
  (`crankNicolson_energy_identity`, `crankNicolson_stability`,
  `crankNicolson_monotone_of_laplacian_nonpos`), and nodally bound-preserving Crank–Nicolson VI
  (`IsCrankNicolsonNodalSol`, `existsUnique_crankNicolsonNodalStep_of_coercive`,
  `crankNicolsonNodalStep_test_zero`).
* Section 6: coordinate stiffness operator `dgStiffnessOp` and load vector `dgLoadVec` on
  `EuclideanSpace ℝ (Fin N)` via any basis equivalence `Φ`, coercivity transfer
  (`dgStiffnessOp_coercive`), and geometric extragradient convergence
  (`exists_extragradient_nodalBox_convergence`, `exists_extragradient_nodalNonneg_convergence`).
-/

public section

noncomputable section

open Bornology Filter MeasureTheory Metric Module Set TopologicalSpace
open scoped ContDiff Distributions ENNReal Gradient InnerProductSpace NNReal RealInnerProductSpace
open scoped Topology

namespace Papers.arxiv_2410_05040

/-! ### 1. Crank–Nicolson Time Discretisation (Section 5.1) -/

section CrankNicolson

variable {d : ℕ} {Ω : Opens (EuclideanSpace ℝ (Fin d))} {Cell Face : Type*}
variable (T : PolyhedralMesh Ω Cell Face)

/-- One step of the unconstrained Crank–Nicolson DG scheme `\eqref{eq:Crank-Nicolson-disc}`. -/
def IsCrankNicolsonSol {p : ℕ} (ψ : TauCeti.Wkp volume Ω ⊤ 2) (τ σ μ : ℝ)
    (u_prev u_next : DGSpace T p) : Prop :=
  ∀ v : DGSpace T p,
    ⟪BrokenH1.globalL2 T u_next.toBrokenH1, BrokenH1.globalL2 T v.toBrokenH1⟫_ℝ +
      τ * (formAh T σ (DGSpace.toBrokenH2 T p ((1 / 2 : ℝ) • (u_next + u_prev)))
          (DGSpace.toBrokenH2 T p v) +
        formBh T ψ μ ((1 / 2 : ℝ) • (u_next + u_prev)).toBrokenH1 v.toBrokenH1) =
      ⟪BrokenH1.globalL2 T u_prev.toBrokenH1, BrokenH1.globalL2 T v.toBrokenH1⟫_ℝ

private lemma cn_globalL2_eq_two_mul_midpoint_sub {p : ℕ} (u_prev u_next : DGSpace T p)
    (v : DGSpace T p) :
    ⟪BrokenH1.globalL2 T u_next.toBrokenH1, BrokenH1.globalL2 T v.toBrokenH1⟫_ℝ =
      2 * ⟪BrokenH1.globalL2 T ((1 / 2 : ℝ) • (u_next + u_prev)).toBrokenH1,
          BrokenH1.globalL2 T v.toBrokenH1⟫_ℝ -
        ⟪BrokenH1.globalL2 T u_prev.toBrokenH1, BrokenH1.globalL2 T v.toBrokenH1⟫_ℝ := by
  have hlin : (2 : ℝ) • ((1 / 2 : ℝ) • (u_next + u_prev)) - u_prev = u_next := by module
  have hL2 : BrokenH1.globalL2 T u_next.toBrokenH1 =
      (2 : ℝ) • BrokenH1.globalL2 T ((1 / 2 : ℝ) • (u_next + u_prev)).toBrokenH1 -
        BrokenH1.globalL2 T u_prev.toBrokenH1 := by
    calc BrokenH1.globalL2 T u_next.toBrokenH1
        = BrokenH1.globalL2 T
            ((2 : ℝ) • ((1 / 2 : ℝ) • (u_next + u_prev)) - u_prev).toBrokenH1 := by rw [hlin]
      _ = _ := by
          rw [DGSpace.toBrokenH1_sub, DGSpace.toBrokenH1_smul, BrokenH1.globalL2_sub,
            BrokenH1.globalL2_smul]
  rw [hL2, inner_sub_left, real_inner_smul_left]

/-- Midpoint equivalence reducing `\eqref{eq:Crank-Nicolson-disc}` to backward-Euler `cAh` with
step size `τ / 2`. -/
theorem isCrankNicolsonSol_iff_midpoint {p : ℕ} (ψ : TauCeti.Wkp volume Ω ⊤ 2) (τ σ μ : ℝ)
    (u_prev u_next : DGSpace T p) :
    IsCrankNicolsonSol T ψ τ σ μ u_prev u_next ↔
      ∀ v : DGSpace T p,
        cAh T ψ (τ / 2) σ μ
            (DGSpace.toBrokenH2 T p ((1 / 2 : ℝ) • (u_next + u_prev)))
            (DGSpace.toBrokenH2 T p v) =
          ⟪BrokenH1.globalL2 T u_prev.toBrokenH1, BrokenH1.globalL2 T v.toBrokenH1⟫_ℝ := by
  constructor
  · intro h v
    have hv := h v
    rw [cn_globalL2_eq_two_mul_midpoint_sub T u_prev] at hv
    simp only [cAh_def, DGSpace.toBrokenH1_toBrokenH2]
    linarith
  · intro h v
    have hv := h v
    simp only [cAh_def, DGSpace.toBrokenH1_toBrokenH2] at hv
    rw [cn_globalL2_eq_two_mul_midpoint_sub T u_prev]
    linarith

/-- Well-posedness of one Crank–Nicolson DG step `\eqref{eq:Crank-Nicolson-disc}` under coercivity
of `𝒜_h` at step size `τ / 2`. -/
theorem existsUnique_crankNicolsonStep_of_coercive {p : ℕ} {ψ : TauCeti.Wkp volume Ω ⊤ 2}
    {τ σ μ c_A : ℝ} (hτ : 0 ≤ τ) (hσ : 0 ≤ σ) (hμ : 0 ≤ μ) (hcA : 0 < c_A)
    (hcoerc : ∀ w : DGSpace T p, c_A * dgEnergyNormSq T ψ (τ / 2) σ μ w.toBrokenH1 ≤
      cAh T ψ (τ / 2) σ μ (DGSpace.toBrokenH2 T p w) (DGSpace.toBrokenH2 T p w))
    (u_prev : DGSpace T p) :
    ∃! u_next : DGSpace T p, IsCrankNicolsonSol T ψ τ σ μ u_prev u_next := by
  obtain ⟨m, hm, hm_uniq⟩ := existsUnique_dgStep_of_coercive T (div_nonneg hτ zero_le_two)
    hσ hμ hcA hcoerc (BrokenH1.globalL2 T u_prev.toBrokenH1)
  refine ⟨(2 : ℝ) • m - u_prev, ?_, fun u' hu' ↦ ?_⟩
  · dsimp only
    rw [isCrankNicolsonSol_iff_midpoint]
    have hmid : (1 / 2 : ℝ) • ((2 : ℝ) • m - u_prev + u_prev) = m := by module
    rw [hmid]
    exact hm
  · dsimp only at hu'
    rw [isCrankNicolsonSol_iff_midpoint] at hu'
    have hmeq : (1 / 2 : ℝ) • (u' + u_prev) = m := hm_uniq _ hu'
    calc u' = (2 : ℝ) • ((1 / 2 : ℝ) • (u' + u_prev)) - u_prev := by module
      _ = (2 : ℝ) • m - u_prev := by rw [hmeq]

/-- Unique Crank–Nicolson step solution in `DGSpace T p`. -/
def crankNicolsonStep {p : ℕ} {ψ : TauCeti.Wkp volume Ω ⊤ 2} {τ σ μ c_A : ℝ}
    (hτ : 0 ≤ τ) (hσ : 0 ≤ σ) (hμ : 0 ≤ μ) (hcA : 0 < c_A)
    (hcoerc : ∀ w : DGSpace T p, c_A * dgEnergyNormSq T ψ (τ / 2) σ μ w.toBrokenH1 ≤
      cAh T ψ (τ / 2) σ μ (DGSpace.toBrokenH2 T p w) (DGSpace.toBrokenH2 T p w))
    (u_prev : DGSpace T p) : DGSpace T p :=
  (existsUnique_crankNicolsonStep_of_coercive T hτ hσ hμ hcA hcoerc u_prev).choose

theorem crankNicolsonStep_spec {p : ℕ} {ψ : TauCeti.Wkp volume Ω ⊤ 2} {τ σ μ c_A : ℝ}
    (hτ : 0 ≤ τ) (hσ : 0 ≤ σ) (hμ : 0 ≤ μ) (hcA : 0 < c_A)
    (hcoerc : ∀ w : DGSpace T p, c_A * dgEnergyNormSq T ψ (τ / 2) σ μ w.toBrokenH1 ≤
      cAh T ψ (τ / 2) σ μ (DGSpace.toBrokenH2 T p w) (DGSpace.toBrokenH2 T p w))
    (u_prev : DGSpace T p) :
    IsCrankNicolsonSol T ψ τ σ μ u_prev (crankNicolsonStep T hτ hσ hμ hcA hcoerc u_prev) :=
  (existsUnique_crankNicolsonStep_of_coercive T hτ hσ hμ hcA hcoerc u_prev).choose_spec.1

/-- Iterated Crank–Nicolson DG sequence `(u_h^n)_{n ≥ 0}` starting from `dgL2Proj T p u₀`. -/
def crankNicolsonSeq {p : ℕ} {ψ : TauCeti.Wkp volume Ω ⊤ 2} {τ σ μ c_A : ℝ}
    (hτ : 0 ≤ τ) (hσ : 0 ≤ σ) (hμ : 0 ≤ μ) (hcA : 0 < c_A)
    (hcoerc : ∀ w : DGSpace T p, c_A * dgEnergyNormSq T ψ (τ / 2) σ μ w.toBrokenH1 ≤
      cAh T ψ (τ / 2) σ μ (DGSpace.toBrokenH2 T p w) (DGSpace.toBrokenH2 T p w))
    (u₀ : Lp ℝ 2 (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin d))))) : ℕ → DGSpace T p :=
  Nat.rec (dgL2Proj T p u₀) fun _ u_prev ↦
    crankNicolsonStep T hτ hσ hμ hcA hcoerc u_prev

@[simp] theorem crankNicolsonSeq_zero {p : ℕ} {ψ : TauCeti.Wkp volume Ω ⊤ 2} {τ σ μ c_A : ℝ}
    (hτ : 0 ≤ τ) (hσ : 0 ≤ σ) (hμ : 0 ≤ μ) (hcA : 0 < c_A)
    (hcoerc : ∀ w : DGSpace T p, c_A * dgEnergyNormSq T ψ (τ / 2) σ μ w.toBrokenH1 ≤
      cAh T ψ (τ / 2) σ μ (DGSpace.toBrokenH2 T p w) (DGSpace.toBrokenH2 T p w))
    (u₀ : Lp ℝ 2 (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin d))))) :
    crankNicolsonSeq T hτ hσ hμ hcA hcoerc u₀ 0 = dgL2Proj T p u₀ := by rfl

theorem crankNicolsonSeq_succ {p : ℕ} {ψ : TauCeti.Wkp volume Ω ⊤ 2} {τ σ μ c_A : ℝ}
    (hτ : 0 ≤ τ) (hσ : 0 ≤ σ) (hμ : 0 ≤ μ) (hcA : 0 < c_A)
    (hcoerc : ∀ w : DGSpace T p, c_A * dgEnergyNormSq T ψ (τ / 2) σ μ w.toBrokenH1 ≤
      cAh T ψ (τ / 2) σ μ (DGSpace.toBrokenH2 T p w) (DGSpace.toBrokenH2 T p w))
    (u₀ : Lp ℝ 2 (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin d))))) (n : ℕ) :
    crankNicolsonSeq T hτ hσ hμ hcA hcoerc u₀ (n + 1) =
      crankNicolsonStep T hτ hσ hμ hcA hcoerc
        (crankNicolsonSeq T hτ hσ hμ hcA hcoerc u₀ n) := by rfl

/-- Exact energy identity of Section 5.1 obtained by testing `\eqref{eq:Crank-Nicolson-disc}` at
`v_h = (u_h^n + u_h^{n-1}) / 2`. -/
theorem crankNicolson_energy_identity {p : ℕ} {ψ : TauCeti.Wkp volume Ω ⊤ 2} {τ σ μ : ℝ}
    {u_prev u_next : DGSpace T p}
    (hsol : IsCrankNicolsonSol T ψ τ σ μ u_prev u_next) :
    let m : DGSpace T p := (1 / 2 : ℝ) • (u_next + u_prev)
    (1 / 2 : ℝ) * ‖BrokenH1.globalL2 T u_next.toBrokenH1‖ ^ 2 =
      (1 / 2 : ℝ) * ‖BrokenH1.globalL2 T u_prev.toBrokenH1‖ ^ 2 -
        τ * formAh T σ (DGSpace.toBrokenH2 T p m) (DGSpace.toBrokenH2 T p m) -
        τ * formBh T ψ μ m.toBrokenH1 m.toBrokenH1 := by
  intro m
  have hm := hsol m
  have hmL2 : BrokenH1.globalL2 T m.toBrokenH1 =
      (1 / 2 : ℝ) • (BrokenH1.globalL2 T u_next.toBrokenH1 +
        BrokenH1.globalL2 T u_prev.toBrokenH1) := by
    dsimp only [m]
    rw [DGSpace.toBrokenH1_smul, DGSpace.toBrokenH1_add, BrokenH1.globalL2_smul,
      BrokenH1.globalL2_add]
  have hid :
      ⟪BrokenH1.globalL2 T u_next.toBrokenH1, BrokenH1.globalL2 T m.toBrokenH1⟫_ℝ -
        ⟪BrokenH1.globalL2 T u_prev.toBrokenH1, BrokenH1.globalL2 T m.toBrokenH1⟫_ℝ =
      (1 / 2 : ℝ) * ‖BrokenH1.globalL2 T u_next.toBrokenH1‖ ^ 2 -
        (1 / 2 : ℝ) * ‖BrokenH1.globalL2 T u_prev.toBrokenH1‖ ^ 2 := by
    rw [hmL2, real_inner_smul_right, real_inner_smul_right, inner_add_right, inner_add_right,
      real_inner_self_eq_norm_sq, real_inner_self_eq_norm_sq,
      real_inner_comm (BrokenH1.globalL2 T u_prev.toBrokenH1)]
    ring
  linarith

/-- **Section 5.1 Stability Lemma for `\eqref{eq:Crank-Nicolson-disc}`**:
`(1/2)‖u_h^n‖² ≤ (1/2)‖u_h^{n-1}‖² - τ c_a ‖m‖_{sip}² - (τ μ / 2)‖|∇ψ·n|¹/² ⌊m⌋‖² -
τ ∑_K (-1/2 ∫_K m² Δψ)` for `m = (u_h^n + u_h^{n-1})/2`. -/
theorem crankNicolson_stability {p : ℕ} {ψ : TauCeti.Wkp volume Ω ⊤ 2} {τ σ μ c_a : ℝ}
    (hτ : 0 ≤ τ)
    (h_ah : ∀ w : DGSpace T p, c_a * sipNormSq T σ w.toBrokenH1 ≤
      formAh T σ (DGSpace.toBrokenH2 T p w) (DGSpace.toBrokenH2 T p w))
    {u_prev u_next : DGSpace T p}
    (hsol : IsCrankNicolsonSol T ψ τ σ μ u_prev u_next) :
    let m : DGSpace T p := (1 / 2 : ℝ) • (u_next + u_prev)
    (1 / 2 : ℝ) * ‖BrokenH1.globalL2 T u_next.toBrokenH1‖ ^ 2 ≤
      (1 / 2 : ℝ) * ‖BrokenH1.globalL2 T u_prev.toBrokenH1‖ ^ 2 -
        c_a * τ * sipNormSq T σ m.toBrokenH1 -
        (τ * μ / 2) * ∑ e : ↥T.mesh.interiorFaces,
          ∫ x in T.interiorFacetSet e, |gradPsiDotNormal T ψ e x| * (uJump T m.toBrokenH1 e x) ^ 2
            ∂μHE[Module.finrank ℝ (EuclideanSpace ℝ (Fin d)) - 1] -
        τ * ∑ K ∈ (@Finset.univ Cell T.fintypeCell),
          -(1 / 2 : ℝ) * ∫ x in (T.cellDomain K : Set (EuclideanSpace ℝ (Fin d))),
            (TauCeti.W1p.value (m.toBrokenH1 K) x) ^ 2 * laplacianWkp ψ x := by
  intro m
  have hid := crankNicolson_energy_identity T hsol
  dsimp only at hid
  change (1 / 2 : ℝ) * ‖BrokenH1.globalL2 T u_next.toBrokenH1‖ ^ 2 =
    (1 / 2 : ℝ) * ‖BrokenH1.globalL2 T u_prev.toBrokenH1‖ ^ 2 -
      τ * formAh T σ (DGSpace.toBrokenH2 T p m) (DGSpace.toBrokenH2 T p m) -
      τ * formBh T ψ μ m.toBrokenH1 m.toBrokenH1 at hid
  rw [formBh_dg_self_eq T ψ μ m] at hid
  have hah := mul_le_mul_of_nonneg_left (h_ah m) hτ
  linarith

/-- Monotonic `L²(Ω)` energy decay along `\eqref{eq:Crank-Nicolson-disc}` when `Δψ ≤ 0` a.e. -/
theorem crankNicolson_monotone_of_laplacian_nonpos {p : ℕ} {ψ : TauCeti.Wkp volume Ω ⊤ 2}
    (hΔ : ∀ᵐ x ∂volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin d))), laplacianWkp ψ x ≤ 0)
    {τ σ μ c_a : ℝ} (hτ : 0 ≤ τ) (hσ : 0 ≤ σ) (hμ : 0 ≤ μ) (hca : 0 ≤ c_a)
    (h_ah : ∀ w : DGSpace T p, c_a * sipNormSq T σ w.toBrokenH1 ≤
      formAh T σ (DGSpace.toBrokenH2 T p w) (DGSpace.toBrokenH2 T p w))
    {u_prev u_next : DGSpace T p}
    (hsol : IsCrankNicolsonSol T ψ τ σ μ u_prev u_next) :
    ‖BrokenH1.globalL2 T u_next.toBrokenH1‖ ^ 2 ≤ ‖BrokenH1.globalL2 T u_prev.toBrokenH1‖ ^ 2 := by
  let m : DGSpace T p := (1 / 2 : ℝ) • (u_next + u_prev)
  have hst := crankNicolson_stability T hτ h_ah hsol
  have h1 : 0 ≤ c_a * τ * sipNormSq T σ m.toBrokenH1 :=
    mul_nonneg (mul_nonneg hca hτ) (sipNormSq_nonneg T hσ m.toBrokenH1)
  have h2 : 0 ≤ (τ * μ / 2) * ∑ e : ↥T.mesh.interiorFaces,
      ∫ x in T.interiorFacetSet e, |gradPsiDotNormal T ψ e x| * (uJump T m.toBrokenH1 e x) ^ 2
        ∂μHE[Module.finrank ℝ (EuclideanSpace ℝ (Fin d)) - 1] :=
    mul_nonneg (by positivity) (Finset.sum_nonneg fun _ _ ↦
      integral_nonneg fun _ ↦ mul_nonneg (abs_nonneg _) (sq_nonneg _))
  have h3 : 0 ≤ τ * ∑ K ∈ (@Finset.univ Cell T.fintypeCell),
      -(1 / 2 : ℝ) * ∫ x in (T.cellDomain K : Set (EuclideanSpace ℝ (Fin d))),
        (TauCeti.W1p.value (m.toBrokenH1 K) x) ^ 2 * laplacianWkp ψ x := by
    refine mul_nonneg hτ (Finset.sum_nonneg fun K _ ↦ ?_)
    have hΔK : ∀ᵐ x ∂volume.restrict (T.cellDomain K : Set (EuclideanSpace ℝ (Fin d))),
        laplacianWkp ψ x ≤ 0 :=
      ae_restrict_of_ae_restrict_of_subset (SetLike.coe_subset_coe.mpr (T.cellDomain_subset K)) hΔ
    have hint_le : ∫ x in (T.cellDomain K : Set (EuclideanSpace ℝ (Fin d))),
        (TauCeti.W1p.value (m.toBrokenH1 K) x) ^ 2 * laplacianWkp ψ x ≤ 0 :=
      integral_nonpos_of_ae (hΔK.mono fun x hx ↦ mul_nonpos_of_nonneg_of_nonpos (sq_nonneg _) hx)
    linarith
  linarith

theorem crankNicolsonSeq_monotone_of_laplacian_nonpos {p : ℕ} {ψ : TauCeti.Wkp volume Ω ⊤ 2}
    (hΔ : ∀ᵐ x ∂volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin d))), laplacianWkp ψ x ≤ 0)
    {τ σ μ c_a c_A : ℝ} (hτ : 0 ≤ τ) (hσ : 0 ≤ σ) (hμ : 0 ≤ μ) (hca : 0 ≤ c_a)
    (hcA : 0 < c_A)
    (h_ah : ∀ w : DGSpace T p, c_a * sipNormSq T σ w.toBrokenH1 ≤
      formAh T σ (DGSpace.toBrokenH2 T p w) (DGSpace.toBrokenH2 T p w))
    (hcoerc : ∀ w : DGSpace T p, c_A * dgEnergyNormSq T ψ (τ / 2) σ μ w.toBrokenH1 ≤
      cAh T ψ (τ / 2) σ μ (DGSpace.toBrokenH2 T p w) (DGSpace.toBrokenH2 T p w))
    (u₀ : Lp ℝ 2 (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin d))))) (n : ℕ) :
    ‖BrokenH1.globalL2 T (crankNicolsonSeq T hτ hσ hμ hcA hcoerc u₀ (n + 1)).toBrokenH1‖ ^ 2 ≤
      ‖BrokenH1.globalL2 T (crankNicolsonSeq T hτ hσ hμ hcA hcoerc u₀ n).toBrokenH1‖ ^ 2 :=
  crankNicolson_monotone_of_laplacian_nonpos T hΔ hτ hσ hμ hca h_ah
    (crankNicolsonStep_spec T hτ hσ hμ hcA hcoerc _)

/-- Nodally bound-preserving Crank–Nicolson variational inequality step (Section 5.1). -/
def IsCrankNicolsonNodalSol {p : ℕ} {ι : Cell → Type*}
    (node : (K : Cell) → ι K → EuclideanSpace ℝ (Fin d)) (lo hi : ℝ)
    (ψ : TauCeti.Wkp volume Ω ⊤ 2) (τ σ μ : ℝ) (u_prev u_next : DGSpace T p) : Prop :=
  u_next ∈ nodalBoundSet T p node lo hi ∧
    ∀ φ ∈ nodalBoundSet T p node lo hi,
      ⟪BrokenH1.globalL2 T u_prev.toBrokenH1,
          BrokenH1.globalL2 T (φ - u_next).toBrokenH1⟫_ℝ ≤
        ⟪BrokenH1.globalL2 T u_next.toBrokenH1,
            BrokenH1.globalL2 T (φ - u_next).toBrokenH1⟫_ℝ +
          τ * (formAh T σ (DGSpace.toBrokenH2 T p ((1 / 2 : ℝ) • (u_next + u_prev)))
              (DGSpace.toBrokenH2 T p (φ - u_next)) +
            formBh T ψ μ ((1 / 2 : ℝ) • (u_next + u_prev)).toBrokenH1
              (φ - u_next).toBrokenH1)

private lemma crankNicolsonNodal_bilin_iff {p : ℕ} {ι : Cell → Type*}
    (node : (K : Cell) → ι K → EuclideanSpace ℝ (Fin d)) (lo hi : ℝ)
    (ψ : TauCeti.Wkp volume Ω ⊤ 2) (τ σ μ : ℝ) (u_prev u_next : DGSpace T p) :
    IsCrankNicolsonNodalSol T node lo hi ψ τ σ μ u_prev u_next ↔
      u_next ∈ nodalBoundSet T p node lo hi ∧
        ∀ φ ∈ nodalBoundSet T p node lo hi,
          (2 * ⟪BrokenH1.globalL2 T u_prev.toBrokenH1,
              BrokenH1.globalL2 T (φ - u_next).toBrokenH1⟫_ℝ -
            cAhBilLM T p ψ (τ / 2) σ μ u_prev (φ - u_next)) ≤
            cAhBilLM T p ψ (τ / 2) σ μ u_next (φ - u_next) := by
  have hmid_eq : ∀ v : DGSpace T p,
      cAhBilLM T p ψ (τ / 2) σ μ u_next v + cAhBilLM T p ψ (τ / 2) σ μ u_prev v =
        2 * cAh T ψ (τ / 2) σ μ (DGSpace.toBrokenH2 T p ((1 / 2 : ℝ) • (u_next + u_prev)))
          (DGSpace.toBrokenH2 T p v) := fun v ↦ by
    have h1 := ((cAhBilLM T p ψ (τ / 2) σ μ).map_smul (1 / 2 : ℝ) (u_next + u_prev)).symm
    have h2 := congrArg (fun L : DGSpace T p →ₗ[ℝ] ℝ ↦ L v) h1
    have h3 := congrArg (fun L : DGSpace T p →ₗ[ℝ] ℝ ↦ L v)
      ((cAhBilLM T p ψ (τ / 2) σ μ).map_add u_next u_prev)
    rw [LinearMap.smul_apply, smul_eq_mul] at h2
    rw [LinearMap.add_apply] at h3
    simp only [cAhBilLM_apply] at h2 h3 ⊢
    linarith
  have hrhs_expand : ∀ v : DGSpace T p,
      2 * cAh T ψ (τ / 2) σ μ (DGSpace.toBrokenH2 T p ((1 / 2 : ℝ) • (u_next + u_prev)))
          (DGSpace.toBrokenH2 T p v) =
        ⟪BrokenH1.globalL2 T u_next.toBrokenH1, BrokenH1.globalL2 T v.toBrokenH1⟫_ℝ +
          ⟪BrokenH1.globalL2 T u_prev.toBrokenH1, BrokenH1.globalL2 T v.toBrokenH1⟫_ℝ +
          τ * (formAh T σ (DGSpace.toBrokenH2 T p ((1 / 2 : ℝ) • (u_next + u_prev)))
              (DGSpace.toBrokenH2 T p v) +
            formBh T ψ μ ((1 / 2 : ℝ) • (u_next + u_prev)).toBrokenH1 v.toBrokenH1) := fun v ↦ by
    rw [cAh_def, DGSpace.toBrokenH1_toBrokenH2, DGSpace.toBrokenH1_toBrokenH2,
      DGSpace.toBrokenH1_smul, DGSpace.toBrokenH1_add, BrokenH1.globalL2_smul,
      BrokenH1.globalL2_add, real_inner_smul_left, inner_add_left]
    ring
  refine and_congr_right fun _ ↦ forall₂_congr fun φ _ ↦ ?_
  have hid := (hmid_eq (φ - u_next)).trans (hrhs_expand (φ - u_next))
  constructor <;> intro h <;> linarith

private lemma l2_image_nodalBoundSet_props {p : ℕ} {ι : Cell → Type*}
    (node : (K : Cell) → ι K → EuclideanSpace ℝ (Fin d)) {lo hi : ℝ}
    (hlo : lo ≤ 0) (hhi : 0 ≤ hi) :
    ((DGSpace.l2Equiv T p) '' nodalBoundSet T p node lo hi).Nonempty ∧
      IsClosed ((DGSpace.l2Equiv T p) '' nodalBoundSet T p node lo hi) ∧
      Convex ℝ ((DGSpace.l2Equiv T p) '' nodalBoundSet T p node lo hi) := by
  have hne : ((DGSpace.l2Equiv T p) '' nodalBoundSet T p node lo hi).Nonempty :=
    ⟨DGSpace.l2Equiv T p 0, 0, zero_mem_nodalBoundSet T node hlo hhi, rfl⟩
  have hrepr : (DGSpace.l2Equiv T p) '' nodalBoundSet T p node lo hi =
      ⋂ K : Cell, ⋂ i : ι K, {u : dgL2Submodule T p |
        lo ≤ nodalEvalL2LM T p K (node K i) u ∧ nodalEvalL2LM T p K (node K i) u ≤ hi} := by
    ext u
    simp only [Set.mem_image, Set.mem_iInter, Set.mem_ofPred_eq]
    constructor
    · rintro ⟨w, hw, rfl⟩ K i
      rw [mem_nodalBoundSet_iff] at hw
      simpa only [nodalEvalL2LM_apply, LinearEquiv.symm_apply_apply] using hw K i
    · intro hu
      refine ⟨(DGSpace.l2Equiv T p).symm u, ?_, (DGSpace.l2Equiv T p).apply_symm_apply u⟩
      rw [mem_nodalBoundSet_iff]
      intro K i
      simpa only [nodalEvalL2LM_apply] using hu K i
  have hclosed : IsClosed ((DGSpace.l2Equiv T p) '' nodalBoundSet T p node lo hi) := by
    rw [hrepr]
    refine isClosed_iInter fun K ↦ isClosed_iInter fun i ↦ ?_
    have hcont : Continuous (nodalEvalL2LM T p K (node K i)) :=
      (nodalEvalL2LM T p K (node K i)).continuous_of_finiteDimensional
    exact (isClosed_le continuous_const hcont).inter (isClosed_le hcont continuous_const)
  have hconv_base : Convex ℝ (nodalBoundSet T p node lo hi) := by
    intro u hu v hv s t hs ht hst
    rw [mem_nodalBoundSet_iff] at hu hv ⊢
    intro K i
    have hlin : (DGSpace.cellPoly T p (s • u + t • v) K).1 (node K i) =
        s * (DGSpace.cellPoly T p u K).1 (node K i) +
          t * (DGSpace.cellPoly T p v K).1 (node K i) := by
      rw [map_add, map_smul, map_smul, Pi.add_apply, Pi.smul_apply, Pi.smul_apply,
        Submodule.coe_add, Submodule.coe_smul, Submodule.coe_smul, Pi.add_apply, Pi.smul_apply,
        Pi.smul_apply, smul_eq_mul, smul_eq_mul]
    rw [hlin]
    refine ⟨?_, ?_⟩
    · calc lo = s * lo + t * lo := by rw [← add_mul, hst, one_mul]
        _ ≤ _ := add_le_add (mul_le_mul_of_nonneg_left (hu K i).1 hs)
            (mul_le_mul_of_nonneg_left (hv K i).1 ht)
    · calc _ ≤ s * hi + t * hi :=
            add_le_add (mul_le_mul_of_nonneg_left (hu K i).2 hs)
              (mul_le_mul_of_nonneg_left (hv K i).2 ht)
        _ = hi := by rw [← add_mul, hst, one_mul]
  have hconv : Convex ℝ ((DGSpace.l2Equiv T p) '' nodalBoundSet T p node lo hi) := by
    simpa only [LinearEquiv.coe_toLinearMap] using
      hconv_base.linear_image (DGSpace.l2Equiv T p).toLinearMap
  exact ⟨hne, hclosed, hconv⟩

/-- **Well-posedness of the nodally bound-preserving Crank–Nicolson VI step (Section 5.1)**. -/
theorem existsUnique_crankNicolsonNodalStep_of_coercive {p : ℕ} {ι : Cell → Type*}
    (node : (K : Cell) → ι K → EuclideanSpace ℝ (Fin d)) {lo hi : ℝ}
    (hlo : lo ≤ 0) (hhi : 0 ≤ hi)
    {ψ : TauCeti.Wkp volume Ω ⊤ 2} {τ σ μ c_A : ℝ}
    (hτ : 0 ≤ τ) (hσ : 0 ≤ σ) (hμ : 0 ≤ μ) (hcA : 0 < c_A)
    (hcoerc : ∀ w : DGSpace T p, c_A * dgEnergyNormSq T ψ (τ / 2) σ μ w.toBrokenH1 ≤
      cAh T ψ (τ / 2) σ μ (DGSpace.toBrokenH2 T p w) (DGSpace.toBrokenH2 T p w))
    (u_prev : DGSpace T p) :
    ∃! u_next : DGSpace T p, IsCrankNicolsonNodalSol T node lo hi ψ τ σ μ u_prev u_next := by
  obtain ⟨hne, hclosed, hconv⟩ := l2_image_nodalBoundSet_props T node hlo hhi
  have hcoerc_L2 : ∀ w : DGSpace T p,
      c_A * ‖BrokenH1.globalL2 T w.toBrokenH1‖ ^ 2 ≤ cAhBilLM T p ψ (τ / 2) σ μ w w := fun w ↦ by
    rw [cAhBilLM_apply, norm_globalL2_sq]
    have hbd : brokenL2NormSq T w.toBrokenH1 ≤ dgEnergyNormSq T ψ (τ / 2) σ μ w.toBrokenH1 := by
      rw [dgEnergyNormSq_def]
      have h1 : 0 ≤ (τ / 2) * sipNormSq T σ w.toBrokenH1 :=
        mul_nonneg (div_nonneg hτ zero_le_two) (sipNormSq_nonneg T hσ _)
      have h2 : 0 ≤ ((τ / 2) * μ / 2) * ∑ e : ↥T.mesh.interiorFaces,
          ∫ x in T.interiorFacetSet e, |gradPsiDotNormal T ψ e x| *
            (uJump T w.toBrokenH1 e x) ^ 2
            ∂μHE[Module.finrank ℝ (EuclideanSpace ℝ (Fin d)) - 1] :=
        mul_nonneg (by positivity) (Finset.sum_nonneg fun _ _ ↦
          integral_nonneg fun _ ↦ mul_nonneg (abs_nonneg _) (sq_nonneg _))
      linarith
    exact (mul_le_mul_of_nonneg_left hbd hcA.le).trans (hcoerc w)
  let L : DGSpace T p →ₗ[ℝ] ℝ :=
    (2 : ℝ) • dgL2InnerLM T p (BrokenH1.globalL2 T u_prev.toBrokenH1) -
      cAhBilLM T p ψ (τ / 2) σ μ u_prev
  have hvi := existsUnique_bilinVI_of_coercive T (nodalBoundSet T p node lo hi)
    hne hclosed hconv (cAhBilLM T p ψ (τ / 2) σ μ) L hcA hcoerc_L2
  have hL : ∀ u_next : DGSpace T p,
      (u_next ∈ nodalBoundSet T p node lo hi ∧
        ∀ φ ∈ nodalBoundSet T p node lo hi,
          L (φ - u_next) ≤ cAhBilLM T p ψ (τ / 2) σ μ u_next (φ - u_next)) ↔
        IsCrankNicolsonNodalSol T node lo hi ψ τ σ μ u_prev u_next := fun u_next ↦ by
    rw [crankNicolsonNodal_bilin_iff]
    refine and_congr_right fun _ ↦ forall₂_congr fun φ _ ↦ ?_
    dsimp only [L]
    rw [LinearMap.sub_apply, LinearMap.smul_apply, smul_eq_mul, dgL2InnerLM_apply]
  obtain ⟨u, hu, hu_uniq⟩ := hvi
  exact ⟨u, (hL u).mp hu, fun u' hu' ↦ hu_uniq u' ((hL u').mpr hu')⟩

/-- Unique nodally bound-preserving Crank–Nicolson step solution. -/
def crankNicolsonNodalStep {p : ℕ} {ι : Cell → Type*}
    (node : (K : Cell) → ι K → EuclideanSpace ℝ (Fin d)) {lo hi : ℝ}
    (hlo : lo ≤ 0) (hhi : 0 ≤ hi)
    {ψ : TauCeti.Wkp volume Ω ⊤ 2} {τ σ μ c_A : ℝ}
    (hτ : 0 ≤ τ) (hσ : 0 ≤ σ) (hμ : 0 ≤ μ) (hcA : 0 < c_A)
    (hcoerc : ∀ w : DGSpace T p, c_A * dgEnergyNormSq T ψ (τ / 2) σ μ w.toBrokenH1 ≤
      cAh T ψ (τ / 2) σ μ (DGSpace.toBrokenH2 T p w) (DGSpace.toBrokenH2 T p w))
    (u_prev : DGSpace T p) : DGSpace T p :=
  (existsUnique_crankNicolsonNodalStep_of_coercive T node hlo hhi hτ hσ hμ hcA hcoerc u_prev).choose

theorem crankNicolsonNodalStep_mem {p : ℕ} {ι : Cell → Type*}
    (node : (K : Cell) → ι K → EuclideanSpace ℝ (Fin d)) {lo hi : ℝ}
    (hlo : lo ≤ 0) (hhi : 0 ≤ hi)
    {ψ : TauCeti.Wkp volume Ω ⊤ 2} {τ σ μ c_A : ℝ}
    (hτ : 0 ≤ τ) (hσ : 0 ≤ σ) (hμ : 0 ≤ μ) (hcA : 0 < c_A)
    (hcoerc : ∀ w : DGSpace T p, c_A * dgEnergyNormSq T ψ (τ / 2) σ μ w.toBrokenH1 ≤
      cAh T ψ (τ / 2) σ μ (DGSpace.toBrokenH2 T p w) (DGSpace.toBrokenH2 T p w))
    (u_prev : DGSpace T p) :
    crankNicolsonNodalStep T node hlo hhi hτ hσ hμ hcA hcoerc u_prev ∈
      nodalBoundSet T p node lo hi :=
  (existsUnique_crankNicolsonNodalStep_of_coercive T node hlo hhi hτ hσ hμ hcA hcoerc
    u_prev).choose_spec.1.1

theorem crankNicolsonNodalStep_spec {p : ℕ} {ι : Cell → Type*}
    (node : (K : Cell) → ι K → EuclideanSpace ℝ (Fin d)) {lo hi : ℝ}
    (hlo : lo ≤ 0) (hhi : 0 ≤ hi)
    {ψ : TauCeti.Wkp volume Ω ⊤ 2} {τ σ μ c_A : ℝ}
    (hτ : 0 ≤ τ) (hσ : 0 ≤ σ) (hμ : 0 ≤ μ) (hcA : 0 < c_A)
    (hcoerc : ∀ w : DGSpace T p, c_A * dgEnergyNormSq T ψ (τ / 2) σ μ w.toBrokenH1 ≤
      cAh T ψ (τ / 2) σ μ (DGSpace.toBrokenH2 T p w) (DGSpace.toBrokenH2 T p w))
    (u_prev : DGSpace T p) :
    IsCrankNicolsonNodalSol T node lo hi ψ τ σ μ u_prev
      (crankNicolsonNodalStep T node hlo hhi hτ hσ hμ hcA hcoerc u_prev) :=
  (existsUnique_crankNicolsonNodalStep_of_coercive T node hlo hhi hτ hσ hμ hcA hcoerc
    u_prev).choose_spec.1

/-- Iterated nodally bound-preserving Crank–Nicolson DG sequence `(u_h^n)_{n ≥ 0}`. -/
def crankNicolsonNodalSeq {p : ℕ} {ι : Cell → Type*}
    (node : (K : Cell) → ι K → EuclideanSpace ℝ (Fin d)) {lo hi : ℝ}
    (hlo : lo ≤ 0) (hhi : 0 ≤ hi)
    {ψ : TauCeti.Wkp volume Ω ⊤ 2} {τ σ μ c_A : ℝ}
    (hτ : 0 ≤ τ) (hσ : 0 ≤ σ) (hμ : 0 ≤ μ) (hcA : 0 < c_A)
    (hcoerc : ∀ w : DGSpace T p, c_A * dgEnergyNormSq T ψ (τ / 2) σ μ w.toBrokenH1 ≤
      cAh T ψ (τ / 2) σ μ (DGSpace.toBrokenH2 T p w) (DGSpace.toBrokenH2 T p w))
    (u₀_h : DGSpace T p) : ℕ → DGSpace T p :=
  Nat.rec u₀_h fun _ u_prev ↦
    crankNicolsonNodalStep T node hlo hhi hτ hσ hμ hcA hcoerc u_prev

private lemma formAh_smul_right_aux (σ c : ℝ) (u v : BrokenH2 T) :
    formAh T σ u (c • v) = c * formAh T σ u v := by
  simp only [formAh_eq_sum_inner, BrokenH2.toBrokenH1_smul, BrokenH1.grad_smul,
    jumpVec_smul, avgGrad_smul, real_inner_smul_left, real_inner_smul_right,
    mul_sub, Finset.mul_sum]
  congr 1
  refine Finset.sum_congr rfl fun _ _ ↦ ?_
  ring

/-- Testing the nodally bound-preserving Crank–Nicolson VI at `φ = 0 ∈ 𝕍_p^+` yields the
exact energy estimate `(1/2)‖u_h^n‖² ≤ (1/2)‖u_h^{n-1}‖² - τ (a_h(m, u_h^n) + b_h(m, u_h^n))`
for `m = (u_h^n + u_h^{n-1}) / 2`. -/
theorem crankNicolsonNodalStep_test_zero {p : ℕ} {ι : Cell → Type*}
    (node : (K : Cell) → ι K → EuclideanSpace ℝ (Fin d)) {lo hi : ℝ}
    (hlo : lo ≤ 0) (hhi : 0 ≤ hi)
    {ψ : TauCeti.Wkp volume Ω ⊤ 2} {τ σ μ : ℝ}
    {u_prev u_next : DGSpace T p}
    (hsol : IsCrankNicolsonNodalSol T node lo hi ψ τ σ μ u_prev u_next) :
    let m : DGSpace T p := (1 / 2 : ℝ) • (u_next + u_prev)
    (1 / 2 : ℝ) * ‖BrokenH1.globalL2 T u_next.toBrokenH1‖ ^ 2 ≤
      (1 / 2 : ℝ) * ‖BrokenH1.globalL2 T u_prev.toBrokenH1‖ ^ 2 -
        τ * (formAh T σ (DGSpace.toBrokenH2 T p m) (DGSpace.toBrokenH2 T p u_next) +
          formBh T ψ μ m.toBrokenH1 u_next.toBrokenH1) := by
  intro m
  have h0 := hsol.2 0 (zero_mem_nodalBoundSet T node hlo hhi)
  have hneg_L2 : ∀ w : DGSpace T p,
      ⟪BrokenH1.globalL2 T w.toBrokenH1,
          BrokenH1.globalL2 T (0 - u_next).toBrokenH1⟫_ℝ =
        -⟪BrokenH1.globalL2 T w.toBrokenH1, BrokenH1.globalL2 T u_next.toBrokenH1⟫_ℝ :=
    fun w ↦ by
      rw [zero_sub, DGSpace.toBrokenH1_neg, ← neg_one_smul ℝ, BrokenH1.globalL2_smul,
        inner_smul_right, neg_one_mul]
  have hneg_Ah : formAh T σ (DGSpace.toBrokenH2 T p m) (DGSpace.toBrokenH2 T p (0 - u_next)) =
      -formAh T σ (DGSpace.toBrokenH2 T p m) (DGSpace.toBrokenH2 T p u_next) := by
    rw [zero_sub, (DGSpace.toBrokenH2 T p).map_neg u_next,
      ← neg_one_smul ℝ (DGSpace.toBrokenH2 T p u_next), formAh_smul_right_aux]
    ring
  have hneg_Bh : formBh T ψ μ m.toBrokenH1 (0 - u_next).toBrokenH1 =
      -formBh T ψ μ m.toBrokenH1 u_next.toBrokenH1 := by
    have hsm : (0 - u_next).toBrokenH1 = (-1 : ℝ) • u_next.toBrokenH1 := by
      rw [zero_sub, DGSpace.toBrokenH1_neg, neg_one_smul]
    have hbm := (cAhBilLM T p ψ 1 0 μ m).map_smul (-1 : ℝ) u_next
    have hu_h1 : ((-1 : ℝ) • u_next).toBrokenH1 = (-1 : ℝ) • u_next.toBrokenH1 :=
      DGSpace.toBrokenH1_smul T (-1 : ℝ) u_next
    rw [cAhBilLM_apply, cAhBilLM_apply, cAh_def, cAh_def] at hbm
    simp only [DGSpace.toBrokenH1_toBrokenH2] at hbm
    rw [(DGSpace.toBrokenH2 T p).map_smul (-1 : ℝ) u_next, hu_h1, BrokenH1.globalL2_smul,
      real_inner_smul_right, one_mul, one_mul, smul_eq_mul, formAh_smul_right_aux] at hbm
    rw [hsm]
    linarith
  rw [hneg_L2 u_prev, hneg_L2 u_next, hneg_Ah, hneg_Bh] at h0
  have hnorm_next : ⟪BrokenH1.globalL2 T u_next.toBrokenH1,
      BrokenH1.globalL2 T u_next.toBrokenH1⟫_ℝ =
      ‖BrokenH1.globalL2 T u_next.toBrokenH1‖ ^ 2 := real_inner_self_eq_norm_sq _
  have hcs : ⟪BrokenH1.globalL2 T u_prev.toBrokenH1, BrokenH1.globalL2 T u_next.toBrokenH1⟫_ℝ ≤
      (1 / 2 : ℝ) * ‖BrokenH1.globalL2 T u_prev.toBrokenH1‖ ^ 2 +
        (1 / 2 : ℝ) * ‖BrokenH1.globalL2 T u_next.toBrokenH1‖ ^ 2 := by
    have h := (le_abs_self _).trans (abs_real_inner_le_norm
      (BrokenH1.globalL2 T u_prev.toBrokenH1) (BrokenH1.globalL2 T u_next.toBrokenH1))
    nlinarith [sq_nonneg
      (‖BrokenH1.globalL2 T u_prev.toBrokenH1‖ - ‖BrokenH1.globalL2 T u_next.toBrokenH1‖)]
  change _ ≤ _ at h0
  linarith

end CrankNicolson

/-! ### 2. Section 6 Extragradient Stiffness and Load Realization -/

section ExtragradientAssembly

variable {d : ℕ} {Ω : Opens (EuclideanSpace ℝ (Fin d))} {Cell Face : Type*}
variable (T : PolyhedralMesh Ω Cell Face)

private def coordBilLM {p N : ℕ} (Φ : EuclideanSpace ℝ (Fin N) ≃ₗ[ℝ] DGSpace T p)
    (B : DGSpace T p →ₗ[ℝ] DGSpace T p →ₗ[ℝ] ℝ) :
    EuclideanSpace ℝ (Fin N) →ₗ[ℝ] EuclideanSpace ℝ (Fin N) →ₗ[ℝ] ℝ where
  toFun u := (B (Φ u)).comp Φ.toLinearMap
  map_add' u₁ u₂ := by
    ext v
    simp only [LinearMap.coe_comp, LinearEquiv.coe_coe, Function.comp_apply, map_add,
      LinearMap.add_apply]
  map_smul' c u := by
    ext v
    simp only [LinearMap.coe_comp, LinearEquiv.coe_coe, Function.comp_apply, map_smul,
      LinearMap.smul_apply, RingHom.id_apply]

/-- Stiffness matrix operator `A : ℝ^N →L[ℝ] ℝ^N` induced by bilinear form `B` on `DGSpace T p`
through a coordinate basis isomorphism `Φ : EuclideanSpace ℝ (Fin N) ≃ₗ[ℝ] DGSpace T p`. -/
def dgStiffnessOp {p N : ℕ} (Φ : EuclideanSpace ℝ (Fin N) ≃ₗ[ℝ] DGSpace T p)
    (B : DGSpace T p →ₗ[ℝ] DGSpace T p →ₗ[ℝ] ℝ) :
    EuclideanSpace ℝ (Fin N) →L[ℝ] EuclideanSpace ℝ (Fin N) :=
  bilinearFormInnerOp (coordBilLM T Φ B)

theorem dgStiffnessOp_inner {p N : ℕ} (Φ : EuclideanSpace ℝ (Fin N) ≃ₗ[ℝ] DGSpace T p)
    (B : DGSpace T p →ₗ[ℝ] DGSpace T p →ₗ[ℝ] ℝ) (u v : EuclideanSpace ℝ (Fin N)) :
    ⟪dgStiffnessOp T Φ B u, v⟫_ℝ = B (Φ u) (Φ v) := by
  dsimp only [dgStiffnessOp]
  rw [bilinearFormInnerOp_inner]
  rfl

/-- Load vector `Lvec : ℝ^N` induced by functional `L : DGSpace T p →ₗ[ℝ] ℝ` through `Φ`. -/
def dgLoadVec {p N : ℕ} (Φ : EuclideanSpace ℝ (Fin N) ≃ₗ[ℝ] DGSpace T p)
    (L : DGSpace T p →ₗ[ℝ] ℝ) : EuclideanSpace ℝ (Fin N) :=
  (InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin N))).symm
    (L.comp Φ.toLinearMap).toContinuousLinearMap

theorem dgLoadVec_inner {p N : ℕ} (Φ : EuclideanSpace ℝ (Fin N) ≃ₗ[ℝ] DGSpace T p)
    (L : DGSpace T p →ₗ[ℝ] ℝ) (v : EuclideanSpace ℝ (Fin N)) :
    ⟪dgLoadVec T Φ L, v⟫_ℝ = L (Φ v) := by
  dsimp only [dgLoadVec]
  rw [InnerProductSpace.toDual_symm_apply]
  rfl

/-- Equivalence between the Euclidean coordinate variational inequality `VI(K, A x - Lvec)` and
the `DGSpace T p` variational inequality over `Φ '' K`. -/
theorem isVariationalInequalitySol_dgStiffness_iff {p N : ℕ}
    (Φ : EuclideanSpace ℝ (Fin N) ≃ₗ[ℝ] DGSpace T p)
    (B : DGSpace T p →ₗ[ℝ] DGSpace T p →ₗ[ℝ] ℝ) (L : DGSpace T p →ₗ[ℝ] ℝ)
    (K : Set (EuclideanSpace ℝ (Fin N))) (xStar : EuclideanSpace ℝ (Fin N)) :
    GameTheory.IsVariationalInequalitySol K
        (fun x ↦ dgStiffnessOp T Φ B x - dgLoadVec T Φ L) xStar ↔
      xStar ∈ K ∧ ∀ y ∈ K, L (Φ y - Φ xStar) ≤ B (Φ xStar) (Φ y - Φ xStar) := by
  rw [GameTheory.isVariationalInequalitySol_iff]
  refine and_congr_right fun _ ↦ forall₂_congr fun y _ ↦ ?_
  rw [inner_sub_left, dgStiffnessOp_inner, dgLoadVec_inner, ← map_sub Φ y xStar]
  exact sub_nonneg

/-- Transfer of `L²(Ω)` coercivity from `DGSpace T p` to Euclidean coordinates `ℝ^N` via finite
dimensionality of `dgL2Submodule T p`. -/
theorem dgStiffnessOp_coercive {p N : ℕ} (Φ : EuclideanSpace ℝ (Fin N) ≃ₗ[ℝ] DGSpace T p)
    (B : DGSpace T p →ₗ[ℝ] DGSpace T p →ₗ[ℝ] ℝ) {c_A : ℝ} (hcA : 0 < c_A)
    (hcoerc : ∀ w : DGSpace T p, c_A * ‖BrokenH1.globalL2 T w.toBrokenH1‖ ^ 2 ≤ B w w) :
    ∃ α > 0, ∀ x : EuclideanSpace ℝ (Fin N), α * ‖x‖ ^ 2 ≤ ⟪dgStiffnessOp T Φ B x, x⟫_ℝ := by
  let invMap : dgL2Submodule T p →L[ℝ] EuclideanSpace ℝ (Fin N) :=
    ((Φ.symm).toLinearMap.comp (DGSpace.l2Equiv T p).symm.toLinearMap).toContinuousLinearMap
  set C : ℝ := max 1 ‖invMap‖
  have hC_pos : 0 < C := lt_of_lt_of_le zero_lt_one (le_max_left _ _)
  refine ⟨c_A / C ^ 2, div_pos hcA (sq_pos_of_pos hC_pos), fun x ↦ ?_⟩
  have hinv_eq : invMap (DGSpace.l2Equiv T p (Φ x)) = x := by
    change Φ.symm ((DGSpace.l2Equiv T p).symm (DGSpace.l2Equiv T p (Φ x))) = x
    simp
  have hnx : ‖x‖ ≤ C * ‖BrokenH1.globalL2 T (Φ x).toBrokenH1‖ := by
    calc ‖x‖ = ‖invMap (DGSpace.l2Equiv T p (Φ x))‖ := by rw [hinv_eq]
      _ ≤ ‖invMap‖ * ‖DGSpace.l2Equiv T p (Φ x)‖ := invMap.le_opNorm _
      _ ≤ C * ‖DGSpace.l2Equiv T p (Φ x)‖ :=
          mul_le_mul_of_nonneg_right (le_max_right _ _) (norm_nonneg _)
      _ = C * ‖BrokenH1.globalL2 T (Φ x).toBrokenH1‖ := by
          rw [← Submodule.norm_coe, DGSpace.l2Equiv_coe_apply]
  have hsq : ‖x‖ ^ 2 ≤ C ^ 2 * ‖BrokenH1.globalL2 T (Φ x).toBrokenH1‖ ^ 2 := by
    calc ‖x‖ ^ 2 ≤ (C * ‖BrokenH1.globalL2 T (Φ x).toBrokenH1‖) ^ 2 :=
          pow_le_pow_left₀ (norm_nonneg _) hnx 2
      _ = C ^ 2 * ‖BrokenH1.globalL2 T (Φ x).toBrokenH1‖ ^ 2 := by ring
  have hdiv : (c_A / C ^ 2) * ‖x‖ ^ 2 ≤ c_A * ‖BrokenH1.globalL2 T (Φ x).toBrokenH1‖ ^ 2 := by
    calc (c_A / C ^ 2) * ‖x‖ ^ 2
        ≤ (c_A / C ^ 2) * (C ^ 2 * ‖BrokenH1.globalL2 T (Φ x).toBrokenH1‖ ^ 2) :=
          mul_le_mul_of_nonneg_left hsq (div_pos hcA (sq_pos_of_pos hC_pos)).le
      _ = c_A * ‖BrokenH1.globalL2 T (Φ x).toBrokenH1‖ ^ 2 := by field_simp [hC_pos.ne']
  exact hdiv.trans ((hcoerc (Φ x)).trans_eq (dgStiffnessOp_inner T Φ B x x).symm)

/-- **Section 6 Geometric Extragradient Convergence on `nodalBoxSet N lo hi`**
(`\eqref{eq:iteration}`): together with `nodalBoxProj_eq_hilbertProjection`, the projected
stiffness iteration converges geometrically to the unique nodal DG box-VI solution whenever
`0 < γ` and `γ * ‖dgStiffnessOp T Φ B‖ < 1`. -/
theorem exists_extragradient_nodalBox_convergence {p N : ℕ}
    (Φ : EuclideanSpace ℝ (Fin N) ≃ₗ[ℝ] DGSpace T p)
    (B : DGSpace T p →ₗ[ℝ] DGSpace T p →ₗ[ℝ] ℝ) (L : DGSpace T p →ₗ[ℝ] ℝ)
    {c_A lo hi γ : ℝ} (hcA : 0 < c_A) (hlo_hi : lo ≤ hi) (hγ : 0 < γ)
    (hγA : γ * ‖dgStiffnessOp T Φ B‖ < 1)
    (hcoerc : ∀ w : DGSpace T p, c_A * ‖BrokenH1.globalL2 T w.toBrokenH1‖ ^ 2 ≤ B w w)
    (u₀ : EuclideanSpace ℝ (Fin N)) :
    ∃ (α : ℝ) (xStar : EuclideanSpace ℝ (Fin N)), 0 < α ∧
      xStar ∈ nodalBoxSet N lo hi ∧
      (∀ y ∈ nodalBoxSet N lo hi, L (Φ y - Φ xStar) ≤ B (Φ xStar) (Φ y - Φ xStar)) ∧
      (∀ m : ℕ,
        ‖extragradientSeq (nodalBoxSet N lo hi) (nodalBoxSet_nonempty N hlo_hi)
            (isClosed_nodalBoxSet N lo hi).isComplete (convex_nodalBoxSet N lo hi)
            (fun x ↦ dgStiffnessOp T Φ B x - dgLoadVec T Φ L) γ u₀ (m + 1) - xStar‖ ≤
          (Real.sqrt (1 - min (1 - γ ^ 2 * ‖dgStiffnessOp T Φ B‖ ^ 2)
              (2 * γ * α) / 2)) ^ m *
            ‖extragradientSeq (nodalBoxSet N lo hi) (nodalBoxSet_nonempty N hlo_hi)
              (isClosed_nodalBoxSet N lo hi).isComplete (convex_nodalBoxSet N lo hi)
              (fun x ↦ dgStiffnessOp T Φ B x - dgLoadVec T Φ L) γ u₀ 1 - xStar‖) ∧
      Tendsto
        (extragradientSeq (nodalBoxSet N lo hi) (nodalBoxSet_nonempty N hlo_hi)
          (isClosed_nodalBoxSet N lo hi).isComplete (convex_nodalBoxSet N lo hi)
          (fun x ↦ dgStiffnessOp T Φ B x - dgLoadVec T Φ L) γ u₀)
        atTop (𝓝 xStar) := by
  obtain ⟨α, hα, hco_coord⟩ := dgStiffnessOp_coercive T Φ B hcA hcoerc
  obtain ⟨xStar, ⟨hx_vi, hx_geom, hx_lim⟩, _⟩ := affineVI_extragradient
    (nodalBoxSet_nonempty N hlo_hi) (isClosed_nodalBoxSet N lo hi) (convex_nodalBoxSet N lo hi)
    (dgStiffnessOp T Φ B) (dgLoadVec T Φ L) hα hco_coord le_rfl hγ hγA u₀
  obtain ⟨hx_mem, hx_ineq⟩ :=
    (isVariationalInequalitySol_dgStiffness_iff T Φ B L (nodalBoxSet N lo hi) xStar).mp hx_vi
  exact ⟨α, xStar, hα, hx_mem, hx_ineq, hx_geom, hx_lim⟩

/-- **Section 6 Geometric Extragradient Convergence on `nodalNonnegSet N`** (without upper
bound, as used in Sections 6.3–6.4). -/
theorem exists_extragradient_nodalNonneg_convergence {p N : ℕ}
    (Φ : EuclideanSpace ℝ (Fin N) ≃ₗ[ℝ] DGSpace T p)
    (B : DGSpace T p →ₗ[ℝ] DGSpace T p →ₗ[ℝ] ℝ) (L : DGSpace T p →ₗ[ℝ] ℝ)
    {c_A γ : ℝ} (hcA : 0 < c_A) (hγ : 0 < γ) (hγA : γ * ‖dgStiffnessOp T Φ B‖ < 1)
    (hcoerc : ∀ w : DGSpace T p, c_A * ‖BrokenH1.globalL2 T w.toBrokenH1‖ ^ 2 ≤ B w w)
    (u₀ : EuclideanSpace ℝ (Fin N)) :
    ∃ (α : ℝ) (xStar : EuclideanSpace ℝ (Fin N)), 0 < α ∧
      xStar ∈ nodalNonnegSet N ∧
      (∀ y ∈ nodalNonnegSet N, L (Φ y - Φ xStar) ≤ B (Φ xStar) (Φ y - Φ xStar)) ∧
      (∀ m : ℕ,
        ‖extragradientSeq (nodalNonnegSet N) (nodalNonnegSet_nonempty N)
            (isClosed_nodalNonnegSet N).isComplete (convex_nodalNonnegSet N)
            (fun x ↦ dgStiffnessOp T Φ B x - dgLoadVec T Φ L) γ u₀ (m + 1) - xStar‖ ≤
          (Real.sqrt (1 - min (1 - γ ^ 2 * ‖dgStiffnessOp T Φ B‖ ^ 2)
              (2 * γ * α) / 2)) ^ m *
            ‖extragradientSeq (nodalNonnegSet N) (nodalNonnegSet_nonempty N)
              (isClosed_nodalNonnegSet N).isComplete (convex_nodalNonnegSet N)
              (fun x ↦ dgStiffnessOp T Φ B x - dgLoadVec T Φ L) γ u₀ 1 - xStar‖) ∧
      Tendsto
        (extragradientSeq (nodalNonnegSet N) (nodalNonnegSet_nonempty N)
          (isClosed_nodalNonnegSet N).isComplete (convex_nodalNonnegSet N)
          (fun x ↦ dgStiffnessOp T Φ B x - dgLoadVec T Φ L) γ u₀)
        atTop (𝓝 xStar) := by
  obtain ⟨α, hα, hco_coord⟩ := dgStiffnessOp_coercive T Φ B hcA hcoerc
  obtain ⟨xStar, ⟨hx_vi, hx_geom, hx_lim⟩, _⟩ := affineVI_extragradient
    (nodalNonnegSet_nonempty N) (isClosed_nodalNonnegSet N) (convex_nodalNonnegSet N)
    (dgStiffnessOp T Φ B) (dgLoadVec T Φ L) hα hco_coord le_rfl hγ hγA u₀
  obtain ⟨hx_mem, hx_ineq⟩ :=
    (isVariationalInequalitySol_dgStiffness_iff T Φ B L (nodalNonnegSet N) xStar).mp hx_vi
  exact ⟨α, xStar, hα, hx_mem, hx_ineq, hx_geom, hx_lim⟩

end ExtragradientAssembly

end Papers.arxiv_2410_05040

end
