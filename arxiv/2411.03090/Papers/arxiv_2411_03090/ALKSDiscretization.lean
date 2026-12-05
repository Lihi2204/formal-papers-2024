module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Yuta Tanabe, Kentaro Yaji, and Kuniharu Ushijima, "Adjoint lattice kinetic scheme for topology
optimization in fluid problems", arXiv:2411.03090 (v1), https://arxiv.org/abs/2411.03090.
Original paper copyright (c) 2024 the author(s), licensed under CC BY 4.0
(https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements and
proofs translated and formalized in Lean 4; no endorsement by the original authors is implied.
See README.md. -/

public import Papers.arxiv_2411_03090.ALKS

import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Mul

/-!
# ALKS Boundary Conditions and Backward-Marching Discretization

Formalization of the boundary condition penalty variations, six continuous-adjoint boundary
condition equations, normal-flux pairing theorems, and backward-marching discretized Adjoint Lattice
Kinetic Scheme (ALKS) update equations from Tanabe, Yaji, and Ushijima (`arXiv:2411.03090v1`,
§2.5 and Appendix A).

## Main declarations

* `Papers.arxiv_2411_03090.boundaryHeatFlux`,
  `Papers.arxiv_2411_03090.boundaryHeatFlux_variation_eq`,
  `Papers.arxiv_2411_03090.boundaryPenaltyU`, `Papers.arxiv_2411_03090.boundaryPenaltyP`,
  `Papers.arxiv_2411_03090.boundaryPenaltyT`, `Papers.arxiv_2411_03090.boundaryPenaltyQ`,
  `Papers.arxiv_2411_03090.adjointBCHydroUT`, `Papers.arxiv_2411_03090.adjointBCHydroPT`,
  `Papers.arxiv_2411_03090.adjointBCThermalT`, `Papers.arxiv_2411_03090.adjointBCHydroUQ`,
  `Papers.arxiv_2411_03090.adjointBCHydroPQ`, `Papers.arxiv_2411_03090.adjointBCThermalQ`,
  `Papers.arxiv_2411_03090.boundary_normalFlux_pairing_uT`,
  `Papers.arxiv_2411_03090.boundary_normalFlux_pairing_pT`,
  `Papers.arxiv_2411_03090.boundary_normalFlux_pairing_uq`,
  `Papers.arxiv_2411_03090.boundary_normalFlux_pairing_pq`: boundary penalty variations, six
  adjoint boundary residuals, and normal-flux pairing identities.
* `Papers.arxiv_2411_03090.alksHydroStream`, `Papers.arxiv_2411_03090.alksHydroStep`,
  `Papers.arxiv_2411_03090.alksThermalStream`, `Papers.arxiv_2411_03090.alksThermalStep`,
  `Papers.arxiv_2411_03090.alksUpdateDensity`, `Papers.arxiv_2411_03090.alksUpdateVelocity`,
  `Papers.arxiv_2411_03090.alksUpdateStress`, `Papers.arxiv_2411_03090.alksUpdateTemp`,
  `Papers.arxiv_2411_03090.alksUpdateHeatFlux`,
  `Papers.arxiv_2411_03090.alksUpdateStress_symm`,
  `Papers.arxiv_2411_03090.alksUpdateDensity_eq_adjointDensity`,
  `Papers.arxiv_2411_03090.alksUpdateVelocity_eq_adjointVelocity`,
  `Papers.arxiv_2411_03090.alksUpdateStress_eq_adjointStress`,
  `Papers.arxiv_2411_03090.alksUpdateTemp_eq_adjointTemp`,
  `Papers.arxiv_2411_03090.alksUpdateHeatFlux_eq_adjointHeatFlux`,
  `Papers.arxiv_2411_03090.alksUpdateDensity_zero_flow_const`,
  `Papers.arxiv_2411_03090.alksUpdateVelocity_zero_flow_const`,
  `Papers.arxiv_2411_03090.alksUpdateStress_zero_flow_const`,
  `Papers.arxiv_2411_03090.alksUpdateTemp_zero_flow_const`,
  `Papers.arxiv_2411_03090.alksUpdateHeatFlux_zero_flow_const`,
  `Papers.arxiv_2411_03090.adjointDensity_alksHydroStep`,
  `Papers.arxiv_2411_03090.adjointVelocity_alksHydroStep`,
  `Papers.arxiv_2411_03090.adjointVelocity_alksHydroStep_implicit_iff`,
  `Papers.arxiv_2411_03090.adjointTemp_alksThermalStep`: backward-marching ALKS steps,
  macroscopic adjoint updates, moment equivalences, zero-flow constant-field fixed points, and
  post-collision step moment identities.

## Source correspondence

* `main.tex` (`arXiv:2411.03090v1`):
  * §2.5 (`\label{eq:ap}`–`\label{eq:aq}`): `alksUpdateDensity`, `alksUpdateVelocity`,
    `alksUpdateStress`, `alksUpdateTemp`, `alksUpdateHeatFlux`.
  * Appendix A (`\label{eq:afboundaryp}`–`\label{eq:agboundaryq}`): `boundaryHeatFlux`,
    `boundaryHeatFlux_variation_eq`, `boundaryPenaltyU`, `boundaryPenaltyP`, `boundaryPenaltyT`,
    `boundaryPenaltyQ`, the six `adjointBC*` residuals, and the four
    `boundary_normalFlux_pairing_*` theorems.
  * Appendix A (`\label{eq:albef}`–`\label{eq:albeg_ex}`): `alksHydroStream`, `alksHydroStep`,
    `alksThermalStream`, `alksThermalStep`, `adjointDensity_alksHydroStep`,
    `adjointVelocity_alksHydroStep`, `adjointVelocity_alksHydroStep_implicit_iff`,
    `adjointTemp_alksThermalStep`, and the macroscopic moment update theorems.

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2411_03090

open NumericalAnalysis.LatticeBoltzmann
open scoped InnerProductSpace

/-! ### 1. Boundary Condition Variations and Six Adjoint Boundary Equations -/

section BoundaryConditions

private lemma inner_eq_coord_sum {d : ℕ} (a b : EuclideanSpace ℝ (Fin d)) :
    ⟪a, b⟫_ℝ = ∑ α : Fin d, a α * b α := by
  rw [PiLp.inner_apply]
  refine Finset.sum_congr rfl fun α _ ↦ ?_
  simp only [RCLike.inner_apply, conj_trivial, mul_comm]

/-- Convective-subtracted macroscopic heat-flux vector `q_α = ∑ j, (c_{jα} - u_α) g_j` where
`u = macroVelocity S f`. -/
def boundaryHeatFlux {d Q : ℕ} (S : LatticeStencil d Q) (f g : Fin Q → ℝ) :
    EuclideanSpace ℝ (Fin d) :=
  WithLp.toLp 2 (fun α : Fin d ↦ ∑ j : Fin Q, (S.vel j α - macroVelocity S f α) * g j)

theorem boundaryHeatFlux_def {d Q : ℕ} (S : LatticeStencil d Q) (f g : Fin Q → ℝ) :
    boundaryHeatFlux S f g =
      WithLp.toLp 2 (fun α : Fin d ↦ ∑ j : Fin Q, (S.vel j α - macroVelocity S f α) * g j) :=
  rfl

@[simp, grind =]
theorem boundaryHeatFlux_apply {d Q : ℕ} (S : LatticeStencil d Q) (f g : Fin Q → ℝ) (α : Fin d) :
    boundaryHeatFlux S f g α = ∑ j : Fin Q, (S.vel j α - macroVelocity S f α) * g j := rfl

private lemma deriv_affine_zero (a b : ℝ) : deriv (fun ε : ℝ ↦ a + b * ε) 0 = b := by
  simp

/-- **Convective-subtracted heat-flux first variation**: differentiating `⟨n, q(f + ε δf,
g + ε δg)⟩` at `ε = 0` yields `-T ∑ j, ⟨c_j, n⟩ δf_j + ∑ j, ⟨c_j - u, n⟩ δg_j` where
`T = macroTemp g` and `u = macroVelocity S f`. -/
theorem boundaryHeatFlux_variation_eq {d Q : ℕ} (S : LatticeStencil d Q)
    (n : EuclideanSpace ℝ (Fin d)) (f g δf δg : Fin Q → ℝ) :
    deriv (fun ε : ℝ ↦ ⟪n, boundaryHeatFlux S (f + ε • δf) (g + ε • δg)⟫_ℝ) 0 =
      -macroTemp g * ∑ j : Fin Q, ⟪S.vel j, n⟫_ℝ * δf j +
        ∑ j : Fin Q, ⟪S.vel j - macroVelocity S f, n⟫_ℝ * δg j := by
  set a := ⟪n, boundaryHeatFlux S f g⟫_ℝ
  set b := -macroTemp g * ∑ j : Fin Q, ⟪S.vel j, n⟫_ℝ * δf j +
    ∑ j : Fin Q, ⟪S.vel j - macroVelocity S f, n⟫_ℝ * δg j
  set c := -⟪n, deltaVelocity S δf⟫_ℝ * deltaTemp δg
  have hpoly : (fun ε : ℝ ↦ ⟪n, boundaryHeatFlux S (f + ε • δf) (g + ε • δg)⟫_ℝ) =
      fun ε : ℝ ↦ a + b * ε + c * (ε * ε) := by
    ext ε
    have ha : a = ∑ α : Fin d, n α * (∑ j : Fin Q, S.vel j α * g j -
        macroVelocity S f α * macroTemp g) := by
      simp only [a, inner_eq_coord_sum, boundaryHeatFlux_apply]
      refine Finset.sum_congr rfl fun α _ ↦ ?_
      congr 1; simp_rw [sub_mul, Finset.sum_sub_distrib, ← Finset.mul_sum, macroTemp_def]
    have hb : b = ∑ α : Fin d, n α * (-(macroTemp g * deltaVelocity S δf α) +
        ∑ j : Fin Q, (S.vel j α - macroVelocity S f α) * δg j) := by
      simp only [b, inner_eq_coord_sum, PiLp.sub_apply]
      have h1 : (-macroTemp g * ∑ j : Fin Q, (∑ α : Fin d, S.vel j α * n α) * δf j) =
          ∑ α : Fin d, n α * -(macroTemp g * deltaVelocity S δf α) := by
        simp only [Finset.sum_mul, Finset.mul_sum]
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun α _ ↦ ?_
        rw [deltaVelocity_apply]
        simp only [mul_neg, Finset.mul_sum, ← Finset.sum_neg_distrib]
        exact Finset.sum_congr rfl fun j _ ↦ by ring
      have h2 : (∑ j : Fin Q, (∑ α : Fin d, (S.vel j α - macroVelocity S f α) * n α) * δg j) =
          ∑ α : Fin d, n α * ∑ j : Fin Q, (S.vel j α - macroVelocity S f α) * δg j := by
        simp only [Finset.sum_mul]
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun α _ ↦ ?_
        rw [Finset.mul_sum]
        exact Finset.sum_congr rfl fun j _ ↦ by ring
      rw [h1, h2, ← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl fun α _ ↦ by ring
    have hc : c = ∑ α : Fin d, n α * (-deltaVelocity S δf α * deltaTemp δg) := by
      simp only [c, inner_eq_coord_sum, neg_mul]
      rw [Finset.sum_mul, ← Finset.sum_neg_distrib]
      exact Finset.sum_congr rfl fun α _ ↦ by ring
    rw [macroTemp_def] at ha hb
    rw [deltaTemp_def] at hc
    rw [ha, hb, hc, inner_eq_coord_sum, Finset.sum_mul, Finset.sum_mul,
      ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun α _ ↦ ?_
    have hvel : macroVelocity S (f + ε • δf) α =
        macroVelocity S f α + ε * deltaVelocity S δf α := by
      rw [macroVelocity_add, macroVelocity_smul, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul,
        deltaVelocity_eq_macroVelocity]
    have hq : boundaryHeatFlux S (f + ε • δf) (g + ε • δg) α =
        ∑ j : Fin Q, (S.vel j α - macroVelocity S (f + ε • δf) α) * (g j + ε * δg j) := rfl
    rw [hq, hvel]
    have hrhs :
        n α * (∑ j : Fin Q, S.vel j α * g j - macroVelocity S f α * ∑ i : Fin Q, g i) +
          n α * (-((∑ i : Fin Q, g i) * deltaVelocity S δf α) +
            ∑ j : Fin Q, (S.vel j α - macroVelocity S f α) * δg j) * ε +
          n α * (-deltaVelocity S δf α * ∑ j : Fin Q, δg j) * (ε * ε) =
        n α * ((∑ j : Fin Q, S.vel j α * g j - macroVelocity S f α * ∑ i : Fin Q, g i) +
          (-((∑ i : Fin Q, g i) * deltaVelocity S δf α) +
            ∑ j : Fin Q, (S.vel j α - macroVelocity S f α) * δg j) * ε +
          (-deltaVelocity S δf α * ∑ j : Fin Q, δg j) * (ε * ε)) := by ring
    rw [hrhs]
    congr 1
    simp only [sub_mul, mul_add, Finset.sum_sub_distrib, Finset.sum_add_distrib, ← Finset.mul_sum]
    have hε : (∑ x : Fin Q, S.vel x α * (ε * δg x)) = ε * ∑ x : Fin Q, S.vel x α * δg x := by
      rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun j _ ↦ by ring
    rw [hε]
    ring
  rw [hpoly]
  have hd : HasDerivAt (fun ε : ℝ ↦ a + b * ε + c * (ε * ε))
      (0 + b * 1 + c * (1 * 0 + 0 * 1)) 0 :=
    ((hasDerivAt_const (0 : ℝ) a).add ((hasDerivAt_id (0 : ℝ)).const_mul b)).add
      (((hasDerivAt_id (0 : ℝ)).mul (hasDerivAt_id (0 : ℝ))).const_mul c)
  simpa using hd.deriv

/-- Pointwise inlet/wall velocity boundary Lagrange-multiplier penalty `⟨μ̃, u(f) - ū⟩`. -/
noncomputable def boundaryPenaltyU {d Q : ℕ} (S : LatticeStencil d Q)
    (μTilde uBar : EuclideanSpace ℝ (Fin d)) (f : Fin Q → ℝ) : ℝ :=
  ⟪μTilde, macroVelocity S f - uBar⟫_ℝ

theorem boundaryPenaltyU_def {d Q : ℕ} (S : LatticeStencil d Q)
    (μTilde uBar : EuclideanSpace ℝ (Fin d)) (f : Fin Q → ℝ) :
    boundaryPenaltyU S μTilde uBar f = ⟪μTilde, macroVelocity S f - uBar⟫_ℝ := rfl

/-- Pointwise outlet pressure/tangential-velocity boundary penalty
`lamTilde * (ρ(f) - ρBar) + μ̃_s * (⟨tVec, u(f)⟩ - ū_s)`. -/
noncomputable def boundaryPenaltyP {d Q : ℕ} (S : LatticeStencil d Q)
    (tVec : EuclideanSpace ℝ (Fin d)) (lamTilde ρBar μTildeS uBarS : ℝ) (f : Fin Q → ℝ) : ℝ :=
  lamTilde * (macroDensity f - ρBar) + μTildeS * (⟪tVec, macroVelocity S f⟫_ℝ - uBarS)

theorem boundaryPenaltyP_def {d Q : ℕ} (S : LatticeStencil d Q)
    (tVec : EuclideanSpace ℝ (Fin d)) (lamTilde ρBar μTildeS uBarS : ℝ) (f : Fin Q → ℝ) :
    boundaryPenaltyP S tVec lamTilde ρBar μTildeS uBarS f =
      lamTilde * (macroDensity f - ρBar) + μTildeS * (⟪tVec, macroVelocity S f⟫_ℝ - uBarS) := rfl

/-- Pointwise prescribed-temperature boundary penalty `η̃ (T(g) - T̄)`. -/
def boundaryPenaltyT {Q : ℕ} (ηTilde TBar : ℝ) (g : Fin Q → ℝ) : ℝ :=
  ηTilde * (macroTemp g - TBar)

theorem boundaryPenaltyT_def {Q : ℕ} (ηTilde TBar : ℝ) (g : Fin Q → ℝ) :
    boundaryPenaltyT ηTilde TBar g = ηTilde * (macroTemp g - TBar) := rfl

/-- Pointwise prescribed heat-flux boundary penalty `κ̃ (⟨n, q(f, g)⟩ + q̄_w)`. -/
noncomputable def boundaryPenaltyQ {d Q : ℕ} (S : LatticeStencil d Q)
    (n : EuclideanSpace ℝ (Fin d)) (κTilde qBarW : ℝ) (f g : Fin Q → ℝ) : ℝ :=
  κTilde * (⟪n, boundaryHeatFlux S f g⟫_ℝ + qBarW)

theorem boundaryPenaltyQ_def {d Q : ℕ} (S : LatticeStencil d Q)
    (n : EuclideanSpace ℝ (Fin d)) (κTilde qBarW : ℝ) (f g : Fin Q → ℝ) :
    boundaryPenaltyQ S n κTilde qBarW f g = κTilde * (⟪n, boundaryHeatFlux S f g⟫_ℝ + qBarW) := rfl

private lemma boundaryPenaltyU_variation_eq {d Q : ℕ} (S : LatticeStencil d Q)
    (μTilde uBar : EuclideanSpace ℝ (Fin d)) (f δf : Fin Q → ℝ) :
    deriv (fun ε : ℝ ↦ boundaryPenaltyU S μTilde uBar (f + ε • δf)) 0 =
      ∑ j : Fin Q, ⟪μTilde, S.vel j⟫_ℝ * δf j := by
  have haff : (fun ε : ℝ ↦ boundaryPenaltyU S μTilde uBar (f + ε • δf)) =
      fun ε : ℝ ↦ boundaryPenaltyU S μTilde uBar f +
        (∑ j : Fin Q, ⟪μTilde, S.vel j⟫_ℝ * δf j) * ε := by
    ext ε
    simp only [boundaryPenaltyU_def, inner_eq_coord_sum, PiLp.sub_apply, macroVelocity_add,
      macroVelocity_smul, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, macroVelocity_apply]
    simp_rw [mul_sub, mul_add, Finset.sum_sub_distrib, Finset.sum_add_distrib, Finset.sum_mul,
      Finset.mul_sum]
    rw [Finset.sum_comm (f := fun j α ↦ μTilde α * S.vel j α * δf j * ε)]
    have hswap : (∑ α : Fin d, ∑ j : Fin Q, μTilde α * (ε * (S.vel j α * δf j))) =
        ∑ α : Fin d, ∑ j : Fin Q, μTilde α * S.vel j α * δf j * ε :=
      Finset.sum_congr rfl fun α _ ↦ Finset.sum_congr rfl fun j _ ↦ by ring
    rw [hswap]; ring
  rw [haff, deriv_affine_zero]

private lemma boundaryPenaltyP_variation_eq {d Q : ℕ} (S : LatticeStencil d Q)
    (tVec : EuclideanSpace ℝ (Fin d)) (lamTilde ρBar μTildeS uBarS : ℝ) (f δf : Fin Q → ℝ) :
    deriv (fun ε : ℝ ↦ boundaryPenaltyP S tVec lamTilde ρBar μTildeS uBarS (f + ε • δf)) 0 =
      ∑ j : Fin Q, (lamTilde + μTildeS * ⟪tVec, S.vel j⟫_ℝ) * δf j := by
  have haff : (fun ε : ℝ ↦ boundaryPenaltyP S tVec lamTilde ρBar μTildeS uBarS (f + ε • δf)) =
      fun ε : ℝ ↦ boundaryPenaltyP S tVec lamTilde ρBar μTildeS uBarS f +
        (∑ j : Fin Q, (lamTilde + μTildeS * ⟪tVec, S.vel j⟫_ℝ) * δf j) * ε := by
    ext ε
    simp only [boundaryPenaltyP_def, macroVelocity_add, macroVelocity_smul, inner_eq_coord_sum,
      PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, macroVelocity_apply, macroDensity_def]
    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, add_mul, mul_add, mul_sub,
      Finset.sum_add_distrib, Finset.sum_mul, Finset.mul_sum]
    rw [Finset.sum_comm (f := fun j α ↦ μTildeS * (tVec α * S.vel j α) * δf j * ε)]
    have hswap : (∑ α : Fin d, ∑ i : Fin Q, μTildeS * (tVec α * (ε * (S.vel i α * δf i)))) =
        ∑ α : Fin d, ∑ j : Fin Q, μTildeS * (tVec α * S.vel j α) * δf j * ε :=
      Finset.sum_congr rfl fun α _ ↦ Finset.sum_congr rfl fun j _ ↦ by ring
    have hlam : (∑ i : Fin Q, lamTilde * (ε * δf i)) = ∑ i : Fin Q, lamTilde * δf i * ε :=
      Finset.sum_congr rfl fun i _ ↦ by ring
    rw [hswap, hlam]; ring
  rw [haff, deriv_affine_zero]

private lemma boundaryPenaltyT_variation_eq {Q : ℕ} (ηTilde TBar : ℝ) (g δg : Fin Q → ℝ) :
    deriv (fun ε : ℝ ↦ boundaryPenaltyT ηTilde TBar (g + ε • δg)) 0 =
      ∑ j : Fin Q, ηTilde * δg j := by
  have haff : (fun ε : ℝ ↦ boundaryPenaltyT ηTilde TBar (g + ε • δg)) =
      fun ε : ℝ ↦ boundaryPenaltyT ηTilde TBar g + (∑ j : Fin Q, ηTilde * δg j) * ε := by
    ext ε
    simp only [boundaryPenaltyT_def, macroTemp_def, Pi.add_apply, Pi.smul_apply, smul_eq_mul,
      Finset.sum_add_distrib, ← Finset.mul_sum]
    ring
  rw [haff, deriv_affine_zero]

private lemma boundaryPenaltyQ_variation_eq {d Q : ℕ} (S : LatticeStencil d Q)
    (n : EuclideanSpace ℝ (Fin d)) (κTilde qBarW : ℝ) (f g δf δg : Fin Q → ℝ) :
    deriv (fun ε : ℝ ↦ boundaryPenaltyQ S n κTilde qBarW (f + ε • δf) (g + ε • δg)) 0 =
      κTilde * (-macroTemp g * ∑ j : Fin Q, ⟪S.vel j, n⟫_ℝ * δf j +
        ∑ j : Fin Q, ⟪S.vel j - macroVelocity S f, n⟫_ℝ * δg j) := by
  have hfn : (fun ε : ℝ ↦ boundaryPenaltyQ S n κTilde qBarW (f + ε • δf) (g + ε • δg)) =
      fun ε : ℝ ↦ κTilde * ⟪n, boundaryHeatFlux S (f + ε • δf) (g + ε • δg)⟫_ℝ +
        κTilde * qBarW := by
    ext ε; rw [boundaryPenaltyQ_def]; ring
  rw [hfn, deriv_add_const, deriv_const_mul_field, boundaryHeatFlux_variation_eq]

/-- Adjoint hydrodynamic boundary condition residual on `∂O_u ∩ ∂O_T`. -/
noncomputable def adjointBCHydroUT {d Q : ℕ} (S : LatticeStencil d Q)
    (n μTilde : EuclideanSpace ℝ (Fin d)) (fTilde : Fin Q → ℝ)
    (sTilde : Fin d → Fin d → ℝ) (dx A εf : ℝ) (dJbf : Fin Q → ℝ) (j : Fin Q) : ℝ :=
  ⟪n, S.vel j⟫_ℝ * fTilde j -
    εf⁻¹ * dx * A * ∑ α : Fin d, ∑ β : Fin d, n α * (sTilde α β + sTilde β α) * S.vel j β +
    ⟪μTilde, S.vel j⟫_ℝ + dJbf j

theorem adjointBCHydroUT_def {d Q : ℕ} (S : LatticeStencil d Q)
    (n μTilde : EuclideanSpace ℝ (Fin d)) (fTilde : Fin Q → ℝ)
    (sTilde : Fin d → Fin d → ℝ) (dx A εf : ℝ) (dJbf : Fin Q → ℝ) (j : Fin Q) :
    adjointBCHydroUT S n μTilde fTilde sTilde dx A εf dJbf j =
      ⟪n, S.vel j⟫_ℝ * fTilde j -
        εf⁻¹ * dx * A *
          ∑ α : Fin d, ∑ β : Fin d, n α * (sTilde α β + sTilde β α) * S.vel j β +
        ⟪μTilde, S.vel j⟫_ℝ + dJbf j := rfl

/-- Adjoint hydrodynamic boundary condition residual on `∂O_p ∩ ∂O_T`. -/
noncomputable def adjointBCHydroPT {d Q : ℕ} (S : LatticeStencil d Q)
    (n tVec : EuclideanSpace ℝ (Fin d)) (fTilde : Fin Q → ℝ)
    (sTilde : Fin d → Fin d → ℝ) (dx A εf lamTilde μTildeS : ℝ)
    (dJbf : Fin Q → ℝ) (j : Fin Q) : ℝ :=
  ⟪n, S.vel j⟫_ℝ * fTilde j -
    εf⁻¹ * dx * A * ∑ α : Fin d, ∑ β : Fin d, n α * (sTilde α β + sTilde β α) * S.vel j β +
    lamTilde + μTildeS * ⟪tVec, S.vel j⟫_ℝ + dJbf j

theorem adjointBCHydroPT_def {d Q : ℕ} (S : LatticeStencil d Q)
    (n tVec : EuclideanSpace ℝ (Fin d)) (fTilde : Fin Q → ℝ)
    (sTilde : Fin d → Fin d → ℝ) (dx A εf lamTilde μTildeS : ℝ)
    (dJbf : Fin Q → ℝ) (j : Fin Q) :
    adjointBCHydroPT S n tVec fTilde sTilde dx A εf lamTilde μTildeS dJbf j =
      ⟪n, S.vel j⟫_ℝ * fTilde j -
        εf⁻¹ * dx * A *
          ∑ α : Fin d, ∑ β : Fin d, n α * (sTilde α β + sTilde β α) * S.vel j β +
        lamTilde + μTildeS * ⟪tVec, S.vel j⟫_ℝ + dJbf j := rfl

/-- Adjoint thermal boundary condition residual on `∂O_T`. -/
noncomputable def adjointBCThermalT {d Q : ℕ} (S : LatticeStencil d Q)
    (n qTilde : EuclideanSpace ℝ (Fin d)) (gTilde : Fin Q → ℝ)
    (dx B εg ηTilde : ℝ) (dJbg : Fin Q → ℝ) (j : Fin Q) : ℝ :=
  ⟪n, S.vel j⟫_ℝ * gTilde j - εg⁻¹ * dx * B * ⟪n, qTilde⟫_ℝ + ηTilde + dJbg j

theorem adjointBCThermalT_def {d Q : ℕ} (S : LatticeStencil d Q)
    (n qTilde : EuclideanSpace ℝ (Fin d)) (gTilde : Fin Q → ℝ)
    (dx B εg ηTilde : ℝ) (dJbg : Fin Q → ℝ) (j : Fin Q) :
    adjointBCThermalT S n qTilde gTilde dx B εg ηTilde dJbg j =
      ⟪n, S.vel j⟫_ℝ * gTilde j - εg⁻¹ * dx * B * ⟪n, qTilde⟫_ℝ + ηTilde + dJbg j := rfl

/-- Adjoint hydrodynamic boundary condition residual on `∂O_u ∩ ∂O_q`. -/
noncomputable def adjointBCHydroUQ {d Q : ℕ} (S : LatticeStencil d Q)
    (n μTilde : EuclideanSpace ℝ (Fin d)) (fTilde : Fin Q → ℝ)
    (sTilde : Fin d → Fin d → ℝ) (dx A εf κTilde T : ℝ)
    (dJbf : Fin Q → ℝ) (j : Fin Q) : ℝ :=
  ⟪n, S.vel j⟫_ℝ * fTilde j -
    εf⁻¹ * dx * A * ∑ α : Fin d, ∑ β : Fin d, n α * (sTilde α β + sTilde β α) * S.vel j β +
    ⟪μTilde, S.vel j⟫_ℝ - κTilde * T * ⟪n, S.vel j⟫_ℝ + dJbf j

theorem adjointBCHydroUQ_def {d Q : ℕ} (S : LatticeStencil d Q)
    (n μTilde : EuclideanSpace ℝ (Fin d)) (fTilde : Fin Q → ℝ)
    (sTilde : Fin d → Fin d → ℝ) (dx A εf κTilde T : ℝ)
    (dJbf : Fin Q → ℝ) (j : Fin Q) :
    adjointBCHydroUQ S n μTilde fTilde sTilde dx A εf κTilde T dJbf j =
      ⟪n, S.vel j⟫_ℝ * fTilde j -
        εf⁻¹ * dx * A *
          ∑ α : Fin d, ∑ β : Fin d, n α * (sTilde α β + sTilde β α) * S.vel j β +
        ⟪μTilde, S.vel j⟫_ℝ - κTilde * T * ⟪n, S.vel j⟫_ℝ + dJbf j := rfl

/-- Adjoint hydrodynamic boundary condition residual on `∂O_p ∩ ∂O_q`. -/
noncomputable def adjointBCHydroPQ {d Q : ℕ} (S : LatticeStencil d Q)
    (n tVec : EuclideanSpace ℝ (Fin d)) (fTilde : Fin Q → ℝ)
    (sTilde : Fin d → Fin d → ℝ) (dx A εf lamTilde μTildeS κTilde T : ℝ)
    (dJbf : Fin Q → ℝ) (j : Fin Q) : ℝ :=
  ⟪n, S.vel j⟫_ℝ * fTilde j -
    εf⁻¹ * dx * A * ∑ α : Fin d, ∑ β : Fin d, n α * (sTilde α β + sTilde β α) * S.vel j β +
    lamTilde + μTildeS * ⟪tVec, S.vel j⟫_ℝ - κTilde * T * ⟪n, S.vel j⟫_ℝ + dJbf j

theorem adjointBCHydroPQ_def {d Q : ℕ} (S : LatticeStencil d Q)
    (n tVec : EuclideanSpace ℝ (Fin d)) (fTilde : Fin Q → ℝ)
    (sTilde : Fin d → Fin d → ℝ) (dx A εf lamTilde μTildeS κTilde T : ℝ)
    (dJbf : Fin Q → ℝ) (j : Fin Q) :
    adjointBCHydroPQ S n tVec fTilde sTilde dx A εf lamTilde μTildeS κTilde T dJbf j =
      ⟪n, S.vel j⟫_ℝ * fTilde j -
        εf⁻¹ * dx * A *
          ∑ α : Fin d, ∑ β : Fin d, n α * (sTilde α β + sTilde β α) * S.vel j β +
        lamTilde + μTildeS * ⟪tVec, S.vel j⟫_ℝ - κTilde * T * ⟪n, S.vel j⟫_ℝ + dJbf j := rfl

/-- Adjoint thermal boundary condition residual on `∂O_q`. -/
noncomputable def adjointBCThermalQ {d Q : ℕ} (S : LatticeStencil d Q)
    (n u qTilde : EuclideanSpace ℝ (Fin d)) (gTilde : Fin Q → ℝ)
    (dx B εg κTilde : ℝ) (dJbg : Fin Q → ℝ) (j : Fin Q) : ℝ :=
  ⟪n, S.vel j⟫_ℝ * gTilde j - εg⁻¹ * dx * B * ⟪n, qTilde⟫_ℝ +
    κTilde * ⟪S.vel j - u, n⟫_ℝ + dJbg j

theorem adjointBCThermalQ_def {d Q : ℕ} (S : LatticeStencil d Q)
    (n u qTilde : EuclideanSpace ℝ (Fin d)) (gTilde : Fin Q → ℝ)
    (dx B εg κTilde : ℝ) (dJbg : Fin Q → ℝ) (j : Fin Q) :
    adjointBCThermalQ S n u qTilde gTilde dx B εg κTilde dJbg j =
      ⟪n, S.vel j⟫_ℝ * gTilde j - εg⁻¹ * dx * B * ⟪n, qTilde⟫_ℝ +
        κTilde * ⟪S.vel j - u, n⟫_ℝ + dJbg j := rfl

private lemma inner_normal_spatialFlux_eq {d Q : ℕ} (S : LatticeStencil d Q)
    (B : EuclideanSpace ℝ (Fin d) → ℝ)
    (fTilde gTilde δf δg : EuclideanSpace ℝ (Fin d) → Fin Q → ℝ)
    (n : EuclideanSpace ℝ (Fin d)) (dx A εf εg : ℝ) (x : EuclideanSpace ℝ (Fin d)) :
    ⟪n, spatialFlux S B fTilde gTilde δf δg dx A εf εg x⟫_ℝ =
      ∑ j : Fin Q, (⟪n, S.vel j⟫_ℝ * fTilde x j -
        εf⁻¹ * dx * A * ∑ α : Fin d, ∑ β : Fin d,
          n α * (adjointStress S (fTilde x) α β + adjointStress S (fTilde x) β α) * S.vel j β) *
        δf x j +
      ∑ j : Fin Q, (⟪n, S.vel j⟫_ℝ * gTilde x j -
        εg⁻¹ * dx * B x * ⟪n, adjointHeatFlux S (gTilde x)⟫_ℝ) * δg x j := by
  rw [inner_eq_coord_sum]
  simp only [spatialFlux_apply, mul_sub, mul_add, Finset.sum_sub_distrib, Finset.sum_add_distrib]
  have h1 : (∑ α : Fin d, n α * ∑ i : Fin Q, S.vel i α * fTilde x i * δf x i) =
      ∑ j : Fin Q, (⟪n, S.vel j⟫_ℝ * fTilde x j) * δf x j := by
    simp_rw [Finset.mul_sum]; rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [inner_eq_coord_sum, Finset.sum_mul, Finset.sum_mul]
    exact Finset.sum_congr rfl fun α _ ↦ by ring
  have h2 : (∑ α : Fin d, n α * (εf⁻¹ * dx * A * ∑ β : Fin d,
        (adjointStress S (fTilde x) α β + adjointStress S (fTilde x) β α) *
          deltaVelocity S (δf x) β)) =
      ∑ j : Fin Q, (εf⁻¹ * dx * A * ∑ α : Fin d, ∑ β : Fin d,
        n α * (adjointStress S (fTilde x) α β + adjointStress S (fTilde x) β α) * S.vel j β) *
        δf x j := by
    have hbd := boundary_adjointStress_flux_pairing_eq S
      (fun y α β ↦ adjointStress S (fTilde y) α β) n (δf x) dx A εf x
    have hneg : (∑ α : Fin d, n α * (εf⁻¹ * dx * A * ∑ β : Fin d,
          (adjointStress S (fTilde x) α β + adjointStress S (fTilde x) β α) *
            deltaVelocity S (δf x) β)) =
        -(-εf⁻¹ * (dx * A * ∑ β : Fin d, n β * ∑ α : Fin d,
          (adjointStress S (fTilde x) α β + adjointStress S (fTilde x) β α) *
            deltaVelocity S (δf x) α)) := by
      simp only [Finset.mul_sum, neg_mul, ← Finset.sum_neg_distrib, neg_neg]
      exact Finset.sum_congr rfl fun α _ ↦ Finset.sum_congr rfl fun β _ ↦ by ring
    rw [hneg, hbd, ← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    simp only [neg_mul, neg_neg]
    rw [Finset.sum_comm]; congr 1; simp only [Finset.mul_sum]
    exact Finset.sum_congr rfl fun α _ ↦ Finset.sum_congr rfl fun β _ ↦ by ring
  have h3 : (∑ α : Fin d, n α * ∑ i : Fin Q, S.vel i α * gTilde x i * δg x i) =
      ∑ j : Fin Q, (⟪n, S.vel j⟫_ℝ * gTilde x j) * δg x j := by
    simp_rw [Finset.mul_sum]; rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [inner_eq_coord_sum, Finset.sum_mul, Finset.sum_mul]
    exact Finset.sum_congr rfl fun α _ ↦ by ring
  have h4 : (∑ α : Fin d, n α * (εg⁻¹ * dx * B x * deltaTemp (δg x) *
        adjointHeatFlux S (gTilde x) α)) =
      ∑ j : Fin Q, (εg⁻¹ * dx * B x * ⟪n, adjointHeatFlux S (gTilde x)⟫_ℝ) * δg x j := by
    rw [deltaTemp_def, inner_eq_coord_sum]
    simp only [Finset.mul_sum, Finset.sum_mul]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    exact Finset.sum_congr rfl fun α _ ↦ by ring
  rw [h1, h2, h3, h4]
  simp only [sub_mul, mul_add, Finset.sum_sub_distrib]
  ring

/-- **Boundary normal-flux pairing on `∂O_u ∩ ∂O_T`**: contracting `spatialFlux` against outward
normal `n` and adding the boundary objective variation and `R_bu`, `R_bT` penalty variations
gives `dJ_{∂O}/∂γ δγ` plus the pairings of `adjointBCHydroUT` with `δf_j` and
`adjointBCThermalT` with `δg_j`. -/
theorem boundary_normalFlux_pairing_uT {d Q : ℕ} (S : LatticeStencil d Q)
    (B : EuclideanSpace ℝ (Fin d) → ℝ)
    (fTilde gTilde δf δg : EuclideanSpace ℝ (Fin d) → Fin Q → ℝ)
    (n μTilde uBar : EuclideanSpace ℝ (Fin d)) (f g dJbf dJbg : Fin Q → ℝ)
    (dx A εf εg ηTilde TBar dJbγ δγ : ℝ) (x : EuclideanSpace ℝ (Fin d)) :
    ⟪n, spatialFlux S B fTilde gTilde δf δg dx A εf εg x⟫_ℝ +
      (dJbγ * δγ + ∑ j : Fin Q, dJbf j * δf x j + ∑ j : Fin Q, dJbg j * δg x j) +
      deriv (fun ε : ℝ ↦ boundaryPenaltyU S μTilde uBar (f + ε • δf x)) 0 +
      deriv (fun ε : ℝ ↦ boundaryPenaltyT ηTilde TBar (g + ε • δg x)) 0 =
      dJbγ * δγ +
        ∑ j : Fin Q, adjointBCHydroUT S n μTilde (fTilde x) (adjointStress S (fTilde x))
          dx A εf dJbf j * δf x j +
        ∑ j : Fin Q, adjointBCThermalT S n (adjointHeatFlux S (gTilde x)) (gTilde x)
          dx (B x) εg ηTilde dJbg j * δg x j := by
  rw [inner_normal_spatialFlux_eq, boundaryPenaltyU_variation_eq, boundaryPenaltyT_variation_eq]
  simp only [adjointBCHydroUT_def, adjointBCThermalT_def, add_mul, Finset.sum_add_distrib]
  ring

/-- **Boundary normal-flux pairing on `∂O_p ∩ ∂O_T`**: contracting `spatialFlux` against outward
normal `n` and adding the boundary objective variation and `R_bp`, `R_bT` penalty variations
gives `dJ_{∂O}/∂γ δγ` plus the pairings of `adjointBCHydroPT` with `δf_j` and
`adjointBCThermalT` with `δg_j`. -/
theorem boundary_normalFlux_pairing_pT {d Q : ℕ} (S : LatticeStencil d Q)
    (B : EuclideanSpace ℝ (Fin d) → ℝ)
    (fTilde gTilde δf δg : EuclideanSpace ℝ (Fin d) → Fin Q → ℝ)
    (n tVec : EuclideanSpace ℝ (Fin d)) (f g dJbf dJbg : Fin Q → ℝ)
    (dx A εf εg lamTilde ρBar μTildeS uBarS ηTilde TBar dJbγ δγ : ℝ)
    (x : EuclideanSpace ℝ (Fin d)) :
    ⟪n, spatialFlux S B fTilde gTilde δf δg dx A εf εg x⟫_ℝ +
      (dJbγ * δγ + ∑ j : Fin Q, dJbf j * δf x j + ∑ j : Fin Q, dJbg j * δg x j) +
      deriv (fun ε : ℝ ↦ boundaryPenaltyP S tVec lamTilde ρBar μTildeS uBarS (f + ε • δf x)) 0 +
      deriv (fun ε : ℝ ↦ boundaryPenaltyT ηTilde TBar (g + ε • δg x)) 0 =
      dJbγ * δγ +
        ∑ j : Fin Q, adjointBCHydroPT S n tVec (fTilde x) (adjointStress S (fTilde x))
          dx A εf lamTilde μTildeS dJbf j * δf x j +
        ∑ j : Fin Q, adjointBCThermalT S n (adjointHeatFlux S (gTilde x)) (gTilde x)
          dx (B x) εg ηTilde dJbg j * δg x j := by
  rw [inner_normal_spatialFlux_eq, boundaryPenaltyP_variation_eq, boundaryPenaltyT_variation_eq]
  simp only [adjointBCHydroPT_def, adjointBCThermalT_def, add_mul, Finset.sum_add_distrib]
  ring

/-- **Boundary normal-flux pairing on `∂O_u ∩ ∂O_q`**: contracting `spatialFlux` against outward
normal `n` and adding the boundary objective variation and `R_bu`, `R_bq` penalty variations
gives `dJ_{∂O}/∂γ δγ` plus the pairings of `adjointBCHydroUQ` with `δf_j` and
`adjointBCThermalQ` with `δg_j`. -/
theorem boundary_normalFlux_pairing_uq {d Q : ℕ} (S : LatticeStencil d Q)
    (B : EuclideanSpace ℝ (Fin d) → ℝ)
    (fTilde gTilde δf δg : EuclideanSpace ℝ (Fin d) → Fin Q → ℝ)
    (n μTilde uBar : EuclideanSpace ℝ (Fin d)) (f g dJbf dJbg : Fin Q → ℝ)
    (dx A εf εg κTilde qBarW dJbγ δγ : ℝ) (x : EuclideanSpace ℝ (Fin d)) :
    ⟪n, spatialFlux S B fTilde gTilde δf δg dx A εf εg x⟫_ℝ +
      (dJbγ * δγ + ∑ j : Fin Q, dJbf j * δf x j + ∑ j : Fin Q, dJbg j * δg x j) +
      deriv (fun ε : ℝ ↦ boundaryPenaltyU S μTilde uBar (f + ε • δf x)) 0 +
      deriv (fun ε : ℝ ↦ boundaryPenaltyQ S n κTilde qBarW (f + ε • δf x) (g + ε • δg x)) 0 =
      dJbγ * δγ +
        ∑ j : Fin Q, adjointBCHydroUQ S n μTilde (fTilde x) (adjointStress S (fTilde x))
          dx A εf κTilde (macroTemp g) dJbf j * δf x j +
        ∑ j : Fin Q, adjointBCThermalQ S n (macroVelocity S f) (adjointHeatFlux S (gTilde x))
          (gTilde x) dx (B x) εg κTilde dJbg j * δg x j := by
  rw [inner_normal_spatialFlux_eq, boundaryPenaltyU_variation_eq, boundaryPenaltyQ_variation_eq]
  simp only [adjointBCHydroUQ_def, adjointBCThermalQ_def, sub_mul, add_mul, Finset.sum_sub_distrib,
    Finset.sum_add_distrib]
  have hsym : ∀ j : Fin Q, ⟪S.vel j, n⟫_ℝ = ⟪n, S.vel j⟫_ℝ := fun j ↦ real_inner_comm _ _
  simp only [hsym, mul_add, Finset.mul_sum]
  have hκ : (∑ j : Fin Q, κTilde * (-(macroTemp g) * (⟪n, S.vel j⟫_ℝ * δf x j))) =
      -(∑ j : Fin Q, κTilde * macroTemp g * ⟪n, S.vel j⟫_ℝ * δf x j) := by
    rw [← Finset.sum_neg_distrib]; exact Finset.sum_congr rfl fun j _ ↦ by ring
  have hκ2 : (∑ j : Fin Q, κTilde * (⟪S.vel j - macroVelocity S f, n⟫_ℝ * δg x j)) =
      ∑ j : Fin Q, κTilde * ⟪S.vel j - macroVelocity S f, n⟫_ℝ * δg x j :=
    Finset.sum_congr rfl fun j _ ↦ by ring
  have hεg : (∑ j : Fin Q, εg⁻¹ * dx * B x * ⟪n, adjointHeatFlux S (gTilde x)⟫_ℝ * δg x j) =
      ∑ j : Fin Q, dx * εg⁻¹ * B x * ⟪n, adjointHeatFlux S (gTilde x)⟫_ℝ * δg x j :=
    Finset.sum_congr rfl fun j _ ↦ by ring
  rw [hκ, hκ2, hεg]
  ring

/-- **Boundary normal-flux pairing on `∂O_p ∩ ∂O_q`**: contracting `spatialFlux` against outward
normal `n` and adding the boundary objective variation and `R_bp`, `R_bq` penalty variations
gives `dJ_{∂O}/∂γ δγ` plus the pairings of `adjointBCHydroPQ` with `δf_j` and
`adjointBCThermalQ` with `δg_j`. -/
theorem boundary_normalFlux_pairing_pq {d Q : ℕ} (S : LatticeStencil d Q)
    (B : EuclideanSpace ℝ (Fin d) → ℝ)
    (fTilde gTilde δf δg : EuclideanSpace ℝ (Fin d) → Fin Q → ℝ)
    (n tVec : EuclideanSpace ℝ (Fin d)) (f g dJbf dJbg : Fin Q → ℝ)
    (dx A εf εg lamTilde ρBar μTildeS uBarS κTilde qBarW dJbγ δγ : ℝ)
    (x : EuclideanSpace ℝ (Fin d)) :
    ⟪n, spatialFlux S B fTilde gTilde δf δg dx A εf εg x⟫_ℝ +
      (dJbγ * δγ + ∑ j : Fin Q, dJbf j * δf x j + ∑ j : Fin Q, dJbg j * δg x j) +
      deriv (fun ε : ℝ ↦ boundaryPenaltyP S tVec lamTilde ρBar μTildeS uBarS (f + ε • δf x)) 0 +
      deriv (fun ε : ℝ ↦ boundaryPenaltyQ S n κTilde qBarW (f + ε • δf x) (g + ε • δg x)) 0 =
      dJbγ * δγ +
        ∑ j : Fin Q, adjointBCHydroPQ S n tVec (fTilde x) (adjointStress S (fTilde x))
          dx A εf lamTilde μTildeS κTilde (macroTemp g) dJbf j * δf x j +
        ∑ j : Fin Q, adjointBCThermalQ S n (macroVelocity S f) (adjointHeatFlux S (gTilde x))
          (gTilde x) dx (B x) εg κTilde dJbg j * δg x j := by
  rw [inner_normal_spatialFlux_eq, boundaryPenaltyP_variation_eq, boundaryPenaltyQ_variation_eq]
  simp only [adjointBCHydroPQ_def, adjointBCThermalQ_def, sub_mul, add_mul, Finset.sum_sub_distrib,
    Finset.sum_add_distrib]
  have hsym : ∀ j : Fin Q, ⟪S.vel j, n⟫_ℝ = ⟪n, S.vel j⟫_ℝ := fun j ↦ real_inner_comm _ _
  simp only [hsym, mul_add, Finset.mul_sum]
  have hκ : (∑ j : Fin Q, κTilde * (-(macroTemp g) * (⟪n, S.vel j⟫_ℝ * δf x j))) =
      -(∑ j : Fin Q, κTilde * macroTemp g * ⟪n, S.vel j⟫_ℝ * δf x j) := by
    rw [← Finset.sum_neg_distrib]; exact Finset.sum_congr rfl fun j _ ↦ by ring
  have hκ2 : (∑ j : Fin Q, κTilde * (⟪S.vel j - macroVelocity S f, n⟫_ℝ * δg x j)) =
      ∑ j : Fin Q, κTilde * ⟪S.vel j - macroVelocity S f, n⟫_ℝ * δg x j :=
    Finset.sum_congr rfl fun j _ ↦ by ring
  have hεg : (∑ j : Fin Q, εg⁻¹ * dx * B x * ⟪n, adjointHeatFlux S (gTilde x)⟫_ℝ * δg x j) =
      ∑ j : Fin Q, dx * εg⁻¹ * B x * ⟪n, adjointHeatFlux S (gTilde x)⟫_ℝ * δg x j :=
    Finset.sum_congr rfl fun j _ ↦ by ring
  rw [hκ, hκ2, hεg]
  ring

end BoundaryConditions

/-! ### 2. ALKS Backward Marching and Macroscopic Adjoint Update Equations -/

section BackwardMarching

/-- ALKS backward-streaming pre-collision hydrodynamic distribution `f̃_i^*(x, t - Δt) =
f̃_i^{eq}(x + Δx c_i, t)`. -/
noncomputable def alksHydroStream {d Q : ℕ} (S : LatticeStencil d Q)
    (ρTilde : EuclideanSpace ℝ (Fin d) → ℝ)
    (uTilde u : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    (sTilde : EuclideanSpace ℝ (Fin d) → Fin d → Fin d → ℝ)
    (dx A : ℝ) (x : EuclideanSpace ℝ (Fin d)) (i : Fin Q) : ℝ :=
  let xShift := x + dx • S.vel i
  adjointHydroEq S (ρTilde xShift) (uTilde xShift) (u xShift) sTilde dx A xShift i

theorem alksHydroStream_def {d Q : ℕ} (S : LatticeStencil d Q)
    (ρTilde : EuclideanSpace ℝ (Fin d) → ℝ)
    (uTilde u : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    (sTilde : EuclideanSpace ℝ (Fin d) → Fin d → Fin d → ℝ)
    (dx A : ℝ) (x : EuclideanSpace ℝ (Fin d)) (i : Fin Q) :
    alksHydroStream S ρTilde uTilde u sTilde dx A x i =
      adjointHydroEq S (ρTilde (x + dx • S.vel i)) (uTilde (x + dx • S.vel i))
        (u (x + dx • S.vel i)) sTilde dx A (x + dx • S.vel i) i := rfl

/-- ALKS hydrodynamic post-collision backward step `f̃_i(x, t - Δt)`. -/
noncomputable def alksHydroStep {d Q : ℕ} (S : LatticeStencil d Q)
    (ρTilde : EuclideanSpace ℝ (Fin d) → ℝ)
    (uTilde u : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    (sTilde : EuclideanSpace ℝ (Fin d) → Fin d → Fin d → ℝ)
    (dx A αBrink TCur TTildeCur : ℝ)
    (uTildeCur uTildeNext qTildeCur : EuclideanSpace ℝ (Fin d))
    (dGf : Fin d → Fin Q → ℝ) (dQf dJf : Fin Q → ℝ)
    (x : EuclideanSpace ℝ (Fin d)) (i : Fin Q) : ℝ :=
  alksHydroStream S ρTilde uTilde u sTilde dx A x i -
    3 * dx * αBrink * ⟪S.vel i, uTildeCur⟫_ℝ +
    3 * TCur * ⟪qTildeCur, S.vel i⟫_ℝ +
    3 * dx * ∑ α : Fin d, dGf α i * uTildeNext α +
    dx * dQf i * TTildeCur - dJf i

theorem alksHydroStep_def {d Q : ℕ} (S : LatticeStencil d Q)
    (ρTilde : EuclideanSpace ℝ (Fin d) → ℝ)
    (uTilde u : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    (sTilde : EuclideanSpace ℝ (Fin d) → Fin d → Fin d → ℝ)
    (dx A αBrink TCur TTildeCur : ℝ)
    (uTildeCur uTildeNext qTildeCur : EuclideanSpace ℝ (Fin d))
    (dGf : Fin d → Fin Q → ℝ) (dQf dJf : Fin Q → ℝ)
    (x : EuclideanSpace ℝ (Fin d)) (i : Fin Q) :
    alksHydroStep S ρTilde uTilde u sTilde dx A αBrink TCur TTildeCur uTildeCur uTildeNext
        qTildeCur dGf dQf dJf x i =
      alksHydroStream S ρTilde uTilde u sTilde dx A x i -
        3 * dx * αBrink * ⟪S.vel i, uTildeCur⟫_ℝ +
        3 * TCur * ⟪qTildeCur, S.vel i⟫_ℝ +
        3 * dx * ∑ α : Fin d, dGf α i * uTildeNext α +
        dx * dQf i * TTildeCur - dJf i := rfl

/-- ALKS backward-streaming pre-collision thermal distribution `g̃_i^*(x, t - Δt) =
g̃_i^{eq}(x + Δx c_i, t)`. -/
noncomputable def alksThermalStream {d Q : ℕ} (S : LatticeStencil d Q)
    (TTilde : EuclideanSpace ℝ (Fin d) → ℝ)
    (u qTilde : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    (B : EuclideanSpace ℝ (Fin d) → ℝ)
    (dx : ℝ) (x : EuclideanSpace ℝ (Fin d)) (i : Fin Q) : ℝ :=
  let xShift := x + dx • S.vel i
  adjointThermalEq (TTilde xShift) (u xShift) qTilde B dx xShift

theorem alksThermalStream_def {d Q : ℕ} (S : LatticeStencil d Q)
    (TTilde : EuclideanSpace ℝ (Fin d) → ℝ)
    (u qTilde : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    (B : EuclideanSpace ℝ (Fin d) → ℝ)
    (dx : ℝ) (x : EuclideanSpace ℝ (Fin d)) (i : Fin Q) :
    alksThermalStream S TTilde u qTilde B dx x i =
      adjointThermalEq (TTilde (x + dx • S.vel i)) (u (x + dx • S.vel i))
        qTilde B dx (x + dx • S.vel i) := rfl

/-- ALKS thermal post-collision backward step `g̃_i(x, t - Δt)`. -/
noncomputable def alksThermalStep {d Q : ℕ} (S : LatticeStencil d Q)
    (TTilde : EuclideanSpace ℝ (Fin d) → ℝ)
    (u qTilde : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    (B : EuclideanSpace ℝ (Fin d) → ℝ)
    (dx TTildeCur : ℝ) (uTildeCur : EuclideanSpace ℝ (Fin d))
    (dGg : Fin d → Fin Q → ℝ) (dQg dJg : Fin Q → ℝ)
    (x : EuclideanSpace ℝ (Fin d)) (i : Fin Q) : ℝ :=
  alksThermalStream S TTilde u qTilde B dx x i +
    3 * dx * ∑ α : Fin d, dGg α i * uTildeCur α +
    dx * dQg i * TTildeCur - dJg i

theorem alksThermalStep_def {d Q : ℕ} (S : LatticeStencil d Q)
    (TTilde : EuclideanSpace ℝ (Fin d) → ℝ)
    (u qTilde : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    (B : EuclideanSpace ℝ (Fin d) → ℝ)
    (dx TTildeCur : ℝ) (uTildeCur : EuclideanSpace ℝ (Fin d))
    (dGg : Fin d → Fin Q → ℝ) (dQg dJg : Fin Q → ℝ)
    (x : EuclideanSpace ℝ (Fin d)) (i : Fin Q) :
    alksThermalStep S TTilde u qTilde B dx TTildeCur uTildeCur dGg dQg dJg x i =
      alksThermalStream S TTilde u qTilde B dx x i +
        3 * dx * ∑ α : Fin d, dGg α i * uTildeCur α +
        dx * dQg i * TTildeCur - dJg i := rfl

/-- ALKS macroscopic adjoint density update `ρ̃(x, t) = ∑ i, w_i f̃_i^{eq}(x + Δx c_i, t + Δt)`.
-/
noncomputable def alksUpdateDensity {d Q : ℕ} (S : LatticeStencil d Q)
    (ρTilde : EuclideanSpace ℝ (Fin d) → ℝ)
    (uTilde u : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    (sTilde : EuclideanSpace ℝ (Fin d) → Fin d → Fin d → ℝ)
    (dx A : ℝ) (x : EuclideanSpace ℝ (Fin d)) : ℝ :=
  ∑ i : Fin Q, S.weight i * alksHydroStream S ρTilde uTilde u sTilde dx A x i

theorem alksUpdateDensity_def {d Q : ℕ} (S : LatticeStencil d Q)
    (ρTilde : EuclideanSpace ℝ (Fin d) → ℝ)
    (uTilde u : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    (sTilde : EuclideanSpace ℝ (Fin d) → Fin d → Fin d → ℝ)
    (dx A : ℝ) (x : EuclideanSpace ℝ (Fin d)) :
    alksUpdateDensity S ρTilde uTilde u sTilde dx A x =
      ∑ i : Fin Q, S.weight i * alksHydroStream S ρTilde uTilde u sTilde dx A x i := rfl

/-- ALKS macroscopic adjoint velocity update
`ũ_α(x, t) = ∑ i, w_i c_{iα} f̃_i^{eq}(x + Δx c_i, t + Δt)`. -/
noncomputable def alksUpdateVelocity {d Q : ℕ} (S : LatticeStencil d Q)
    (ρTilde : EuclideanSpace ℝ (Fin d) → ℝ)
    (uTilde u : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    (sTilde : EuclideanSpace ℝ (Fin d) → Fin d → Fin d → ℝ)
    (dx A : ℝ) (x : EuclideanSpace ℝ (Fin d)) : EuclideanSpace ℝ (Fin d) :=
  WithLp.toLp 2 (fun α : Fin d ↦
    ∑ i : Fin Q, S.weight i * S.vel i α * alksHydroStream S ρTilde uTilde u sTilde dx A x i)

theorem alksUpdateVelocity_def {d Q : ℕ} (S : LatticeStencil d Q)
    (ρTilde : EuclideanSpace ℝ (Fin d) → ℝ)
    (uTilde u : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    (sTilde : EuclideanSpace ℝ (Fin d) → Fin d → Fin d → ℝ)
    (dx A : ℝ) (x : EuclideanSpace ℝ (Fin d)) :
    alksUpdateVelocity S ρTilde uTilde u sTilde dx A x =
      WithLp.toLp 2 (fun α : Fin d ↦
        ∑ i : Fin Q, S.weight i * S.vel i α *
          alksHydroStream S ρTilde uTilde u sTilde dx A x i) := rfl

@[simp, grind =]
theorem alksUpdateVelocity_apply {d Q : ℕ} (S : LatticeStencil d Q)
    (ρTilde : EuclideanSpace ℝ (Fin d) → ℝ)
    (uTilde u : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    (sTilde : EuclideanSpace ℝ (Fin d) → Fin d → Fin d → ℝ)
    (dx A : ℝ) (x : EuclideanSpace ℝ (Fin d)) (α : Fin d) :
    alksUpdateVelocity S ρTilde uTilde u sTilde dx A x α =
      ∑ i : Fin Q, S.weight i * S.vel i α * alksHydroStream S ρTilde uTilde u sTilde dx A x i :=
  rfl

/-- ALKS macroscopic adjoint stress update
`s̃_{αβ}(x, t) = ∑ i, w_i c_{iα} c_{iβ} f̃_i^{eq}(x + Δx c_i, t + Δt)`. -/
noncomputable def alksUpdateStress {d Q : ℕ} (S : LatticeStencil d Q)
    (ρTilde : EuclideanSpace ℝ (Fin d) → ℝ)
    (uTilde u : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    (sTilde : EuclideanSpace ℝ (Fin d) → Fin d → Fin d → ℝ)
    (dx A : ℝ) (x : EuclideanSpace ℝ (Fin d)) (α β : Fin d) : ℝ :=
  ∑ i : Fin Q, S.weight i * S.vel i α * S.vel i β *
    alksHydroStream S ρTilde uTilde u sTilde dx A x i

theorem alksUpdateStress_def {d Q : ℕ} (S : LatticeStencil d Q)
    (ρTilde : EuclideanSpace ℝ (Fin d) → ℝ)
    (uTilde u : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    (sTilde : EuclideanSpace ℝ (Fin d) → Fin d → Fin d → ℝ)
    (dx A : ℝ) (x : EuclideanSpace ℝ (Fin d)) (α β : Fin d) :
    alksUpdateStress S ρTilde uTilde u sTilde dx A x α β =
      ∑ i : Fin Q, S.weight i * S.vel i α * S.vel i β *
        alksHydroStream S ρTilde uTilde u sTilde dx A x i := rfl

/-- ALKS macroscopic adjoint temperature update `T̃(x, t) = ∑ i, w_i g̃_i^{eq}(x + Δx c_i, t + Δt)`.
-/
noncomputable def alksUpdateTemp {d Q : ℕ} (S : LatticeStencil d Q)
    (TTilde : EuclideanSpace ℝ (Fin d) → ℝ)
    (u qTilde : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    (B : EuclideanSpace ℝ (Fin d) → ℝ)
    (dx : ℝ) (x : EuclideanSpace ℝ (Fin d)) : ℝ :=
  ∑ i : Fin Q, S.weight i * alksThermalStream S TTilde u qTilde B dx x i

theorem alksUpdateTemp_def {d Q : ℕ} (S : LatticeStencil d Q)
    (TTilde : EuclideanSpace ℝ (Fin d) → ℝ)
    (u qTilde : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    (B : EuclideanSpace ℝ (Fin d) → ℝ)
    (dx : ℝ) (x : EuclideanSpace ℝ (Fin d)) :
    alksUpdateTemp S TTilde u qTilde B dx x =
      ∑ i : Fin Q, S.weight i * alksThermalStream S TTilde u qTilde B dx x i := rfl

/-- ALKS macroscopic adjoint heat-flux update
`q̃_α(x, t) = ∑ i, w_i c_{iα} g̃_i^{eq}(x + Δx c_i, t + Δt)`. -/
noncomputable def alksUpdateHeatFlux {d Q : ℕ} (S : LatticeStencil d Q)
    (TTilde : EuclideanSpace ℝ (Fin d) → ℝ)
    (u qTilde : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    (B : EuclideanSpace ℝ (Fin d) → ℝ)
    (dx : ℝ) (x : EuclideanSpace ℝ (Fin d)) : EuclideanSpace ℝ (Fin d) :=
  WithLp.toLp 2 (fun α : Fin d ↦
    ∑ i : Fin Q, S.weight i * S.vel i α * alksThermalStream S TTilde u qTilde B dx x i)

theorem alksUpdateHeatFlux_def {d Q : ℕ} (S : LatticeStencil d Q)
    (TTilde : EuclideanSpace ℝ (Fin d) → ℝ)
    (u qTilde : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    (B : EuclideanSpace ℝ (Fin d) → ℝ)
    (dx : ℝ) (x : EuclideanSpace ℝ (Fin d)) :
    alksUpdateHeatFlux S TTilde u qTilde B dx x =
      WithLp.toLp 2 (fun α : Fin d ↦
        ∑ i : Fin Q, S.weight i * S.vel i α * alksThermalStream S TTilde u qTilde B dx x i) :=
  rfl

@[simp, grind =]
theorem alksUpdateHeatFlux_apply {d Q : ℕ} (S : LatticeStencil d Q)
    (TTilde : EuclideanSpace ℝ (Fin d) → ℝ)
    (u qTilde : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    (B : EuclideanSpace ℝ (Fin d) → ℝ)
    (dx : ℝ) (x : EuclideanSpace ℝ (Fin d)) (α : Fin d) :
    alksUpdateHeatFlux S TTilde u qTilde B dx x α =
      ∑ i : Fin Q, S.weight i * S.vel i α * alksThermalStream S TTilde u qTilde B dx x i := rfl

/-- Symmetry `s̃_{αβ} = s̃_{βα}` of the updated ALKS adjoint stress tensor. -/
theorem alksUpdateStress_symm {d Q : ℕ} (S : LatticeStencil d Q)
    (ρTilde : EuclideanSpace ℝ (Fin d) → ℝ)
    (uTilde u : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    (sTilde : EuclideanSpace ℝ (Fin d) → Fin d → Fin d → ℝ)
    (dx A : ℝ) (x : EuclideanSpace ℝ (Fin d)) (α β : Fin d) :
    alksUpdateStress S ρTilde uTilde u sTilde dx A x α β =
      alksUpdateStress S ρTilde uTilde u sTilde dx A x β α := by
  rw [alksUpdateStress_def, alksUpdateStress_def]
  exact Finset.sum_congr rfl fun i _ ↦ by ring

/-- `alksUpdateDensity` equals `adjointDensity` evaluated on the streamed hydrodynamic adjoint
equilibrium `i ↦ adjointHydroEq ... (x + Δx c_i) i`. -/
theorem alksUpdateDensity_eq_adjointDensity {d Q : ℕ} (S : LatticeStencil d Q)
    (ρTilde : EuclideanSpace ℝ (Fin d) → ℝ)
    (uTilde u : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    (sTilde : EuclideanSpace ℝ (Fin d) → Fin d → Fin d → ℝ)
    (dx A : ℝ) (x : EuclideanSpace ℝ (Fin d)) :
    alksUpdateDensity S ρTilde uTilde u sTilde dx A x =
      adjointDensity S (fun i ↦ adjointHydroEq S (ρTilde (x + dx • S.vel i))
        (uTilde (x + dx • S.vel i)) (u (x + dx • S.vel i)) sTilde dx A (x + dx • S.vel i) i) :=
  rfl

/-- `alksUpdateVelocity` equals `adjointVelocity` evaluated on the streamed hydrodynamic adjoint
equilibrium `i ↦ adjointHydroEq ... (x + Δx c_i) i`. -/
theorem alksUpdateVelocity_eq_adjointVelocity {d Q : ℕ} (S : LatticeStencil d Q)
    (ρTilde : EuclideanSpace ℝ (Fin d) → ℝ)
    (uTilde u : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    (sTilde : EuclideanSpace ℝ (Fin d) → Fin d → Fin d → ℝ)
    (dx A : ℝ) (x : EuclideanSpace ℝ (Fin d)) :
    alksUpdateVelocity S ρTilde uTilde u sTilde dx A x =
      adjointVelocity S (fun i ↦ adjointHydroEq S (ρTilde (x + dx • S.vel i))
        (uTilde (x + dx • S.vel i)) (u (x + dx • S.vel i)) sTilde dx A (x + dx • S.vel i) i) :=
  rfl

/-- `alksUpdateStress` equals `adjointStress` evaluated on the streamed hydrodynamic adjoint
equilibrium `i ↦ adjointHydroEq ... (x + Δx c_i) i`. -/
theorem alksUpdateStress_eq_adjointStress {d Q : ℕ} (S : LatticeStencil d Q)
    (ρTilde : EuclideanSpace ℝ (Fin d) → ℝ)
    (uTilde u : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    (sTilde : EuclideanSpace ℝ (Fin d) → Fin d → Fin d → ℝ)
    (dx A : ℝ) (x : EuclideanSpace ℝ (Fin d)) (α β : Fin d) :
    alksUpdateStress S ρTilde uTilde u sTilde dx A x α β =
      adjointStress S (fun i ↦ adjointHydroEq S (ρTilde (x + dx • S.vel i))
        (uTilde (x + dx • S.vel i)) (u (x + dx • S.vel i)) sTilde dx A (x + dx • S.vel i) i)
        α β := rfl

/-- `alksUpdateTemp` equals `adjointTemp` evaluated on the streamed thermal adjoint
equilibrium `i ↦ adjointThermalEq ... (x + Δx c_i)`. -/
theorem alksUpdateTemp_eq_adjointTemp {d Q : ℕ} (S : LatticeStencil d Q)
    (TTilde : EuclideanSpace ℝ (Fin d) → ℝ)
    (u qTilde : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    (B : EuclideanSpace ℝ (Fin d) → ℝ)
    (dx : ℝ) (x : EuclideanSpace ℝ (Fin d)) :
    alksUpdateTemp S TTilde u qTilde B dx x =
      adjointTemp S (fun i ↦ adjointThermalEq (TTilde (x + dx • S.vel i))
        (u (x + dx • S.vel i)) qTilde B dx (x + dx • S.vel i)) := rfl

/-- `alksUpdateHeatFlux` equals `adjointHeatFlux` evaluated on the streamed thermal adjoint
equilibrium `i ↦ adjointThermalEq ... (x + Δx c_i)`. -/
theorem alksUpdateHeatFlux_eq_adjointHeatFlux {d Q : ℕ} (S : LatticeStencil d Q)
    (TTilde : EuclideanSpace ℝ (Fin d) → ℝ)
    (u qTilde : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    (B : EuclideanSpace ℝ (Fin d) → ℝ)
    (dx : ℝ) (x : EuclideanSpace ℝ (Fin d)) :
    alksUpdateHeatFlux S TTilde u qTilde B dx x =
      adjointHeatFlux S (fun i ↦ adjointThermalEq (TTilde (x + dx • S.vel i))
        (u (x + dx • S.vel i)) qTilde B dx (x + dx • S.vel i)) := rfl

private lemma alksHydroStream_zero_flow_const {d Q : ℕ} (S : LatticeStencil d Q)
    (ρ₀ : ℝ) (u₀ : EuclideanSpace ℝ (Fin d)) (s₀ : Fin d → Fin d → ℝ)
    (dx A : ℝ) (x : EuclideanSpace ℝ (Fin d)) (i : Fin Q) :
    alksHydroStream S (fun _ ↦ ρ₀) (fun _ ↦ u₀) 0 (fun _ ↦ s₀) dx A x i =
      ρ₀ + 3 * ∑ α : Fin d, S.vel i α * u₀ α := by
  rw [alksHydroStream_def, adjointHydroEq_def]
  have hconst : ∀ α β : Fin d,
      coordPartial (fun _ ↦ s₀ α β + s₀ β α) β (x + dx • S.vel i) = 0 :=
    fun α β ↦ coordPartial_const (s₀ α β + s₀ β α) β (x + dx • S.vel i)
  simp only [Pi.zero_apply, PiLp.zero_apply, mul_zero, Finset.sum_const_zero, sub_zero, add_zero,
    hconst, zero_mul]

/-- Zero-flow constant-field fixed-point identity for `alksUpdateDensity` on any isotropic
lattice stencil: spatially constant `(ρ₀, u₀, s₀)` at zero background flow `u = 0` preserves
`ρ̃ = ρ₀`. -/
theorem alksUpdateDensity_zero_flow_const {d Q : ℕ} (S : LatticeStencil d Q)
    [IsIsotropicStencil S] (ρ₀ : ℝ) (u₀ : EuclideanSpace ℝ (Fin d)) (s₀ : Fin d → Fin d → ℝ)
    (dx A : ℝ) (x : EuclideanSpace ℝ (Fin d)) :
    alksUpdateDensity S (fun _ ↦ ρ₀) (fun _ ↦ u₀) 0 (fun _ ↦ s₀) dx A x = ρ₀ := by
  rw [alksUpdateDensity_def]
  have hsplit : ∀ i : Fin Q, S.weight i *
        alksHydroStream S (fun _ ↦ ρ₀) (fun _ ↦ u₀) 0 (fun _ ↦ s₀) dx A x i =
      S.weight i * ρ₀ + 3 * ∑ α : Fin d, (S.weight i * S.vel i α) * u₀ α := fun i ↦ by
    rw [alksHydroStream_zero_flow_const, mul_add]
    congr 1
    rw [Finset.mul_sum, Finset.mul_sum, Finset.mul_sum]
    exact Finset.sum_congr rfl fun α _ ↦ by ring
  simp_rw [hsplit, Finset.sum_add_distrib, ← Finset.sum_mul, sum_weight, one_mul,
    ← Finset.mul_sum]
  rw [Finset.sum_comm]
  simp [← Finset.sum_mul]

/-- Zero-flow constant-field fixed-point identity for `alksUpdateVelocity` on any isotropic
lattice stencil: spatially constant `(ρ₀, u₀, s₀)` at `u = 0` preserves `ũ = u₀`. -/
theorem alksUpdateVelocity_zero_flow_const {d Q : ℕ} (S : LatticeStencil d Q)
    [IsIsotropicStencil S] (ρ₀ : ℝ) (u₀ : EuclideanSpace ℝ (Fin d)) (s₀ : Fin d → Fin d → ℝ)
    (dx A : ℝ) (x : EuclideanSpace ℝ (Fin d)) :
    alksUpdateVelocity S (fun _ ↦ ρ₀) (fun _ ↦ u₀) 0 (fun _ ↦ s₀) dx A x = u₀ := by
  ext γ
  rw [alksUpdateVelocity_apply]
  have hsplit : ∀ i : Fin Q, S.weight i * S.vel i γ *
        alksHydroStream S (fun _ ↦ ρ₀) (fun _ ↦ u₀) 0 (fun _ ↦ s₀) dx A x i =
      (S.weight i * S.vel i γ) * ρ₀ +
        3 * ∑ α : Fin d, (S.weight i * S.vel i γ * S.vel i α) * u₀ α := fun i ↦ by
    rw [alksHydroStream_zero_flow_const, mul_add]
    congr 1
    rw [Finset.mul_sum, Finset.mul_sum, Finset.mul_sum]
    exact Finset.sum_congr rfl fun α _ ↦ by ring
  simp_rw [hsplit, Finset.sum_add_distrib, ← Finset.sum_mul, sum_weight_mul_vel, zero_mul,
    zero_add, ← Finset.mul_sum]
  rw [Finset.sum_comm]
  simp_rw [← Finset.sum_mul, sum_weight_mul_vel_mul_vel]
  by_cases h : d = 0
  · subst h; exact Fin.elim0 γ
  · simp

/-- Zero-flow constant-field fixed-point identity for `alksUpdateStress` on any isotropic lattice
stencil: spatially constant `(ρ₀, u₀, s₀)` at `u = 0` produces the isotropic equilibrium adjoint
stress `(ρ₀ / 3) δ_{αβ}`. -/
theorem alksUpdateStress_zero_flow_const {d Q : ℕ} (S : LatticeStencil d Q)
    [IsIsotropicStencil S] (ρ₀ : ℝ) (u₀ : EuclideanSpace ℝ (Fin d)) (s₀ : Fin d → Fin d → ℝ)
    (dx A : ℝ) (x : EuclideanSpace ℝ (Fin d)) (γ η : Fin d) :
    alksUpdateStress S (fun _ ↦ ρ₀) (fun _ ↦ u₀) 0 (fun _ ↦ s₀) dx A x γ η =
      if γ = η then ρ₀ / 3 else 0 := by
  rw [alksUpdateStress_def]
  have hsplit : ∀ i : Fin Q, S.weight i * S.vel i γ * S.vel i η *
        alksHydroStream S (fun _ ↦ ρ₀) (fun _ ↦ u₀) 0 (fun _ ↦ s₀) dx A x i =
      (S.weight i * S.vel i γ * S.vel i η) * ρ₀ +
        3 * ∑ α : Fin d, (S.weight i * S.vel i γ * S.vel i η * S.vel i α) * u₀ α := fun i ↦ by
    rw [alksHydroStream_zero_flow_const, mul_add]
    congr 1
    rw [Finset.mul_sum, Finset.mul_sum, Finset.mul_sum]
    exact Finset.sum_congr rfl fun α _ ↦ by ring
  simp_rw [hsplit, Finset.sum_add_distrib, ← Finset.sum_mul, sum_weight_mul_vel_mul_vel,
    ← Finset.mul_sum]
  rw [Finset.sum_comm]
  simp_rw [← Finset.sum_mul, sum_weight_mul_vel_three, zero_mul, Finset.sum_const_zero, mul_zero,
    add_zero]
  by_cases h : γ = η <;> simp [h]; ring

private lemma alksThermalStream_zero_flow_const {d Q : ℕ} (S : LatticeStencil d Q)
    (T₀ B₀ : ℝ) (q₀ : EuclideanSpace ℝ (Fin d)) (dx : ℝ) (x : EuclideanSpace ℝ (Fin d))
    (i : Fin Q) :
    alksThermalStream S (fun _ ↦ T₀) 0 (fun _ ↦ q₀) (fun _ ↦ B₀) dx x i = T₀ := by
  rw [alksThermalStream_def, adjointThermalEq_def]
  simp [spatialDiv_const, spatialGrad_const]

/-- Zero-flow constant-field fixed-point identity for `alksUpdateTemp` on any isotropic lattice
stencil: spatially constant `(T₀, q₀, B₀)` at `u = 0` preserves `T̃ = T₀`. -/
theorem alksUpdateTemp_zero_flow_const {d Q : ℕ} (S : LatticeStencil d Q)
    [IsIsotropicStencil S] (T₀ B₀ : ℝ) (q₀ : EuclideanSpace ℝ (Fin d))
    (dx : ℝ) (x : EuclideanSpace ℝ (Fin d)) :
    alksUpdateTemp S (fun _ ↦ T₀) 0 (fun _ ↦ q₀) (fun _ ↦ B₀) dx x = T₀ := by
  rw [alksUpdateTemp_def]
  simp_rw [alksThermalStream_zero_flow_const, ← Finset.sum_mul, sum_weight, one_mul]

/-- Zero-flow constant-field fixed-point identity for `alksUpdateHeatFlux` on any isotropic
lattice stencil: spatially constant `(T₀, q₀, B₀)` at `u = 0` yields `q̃ = 0`. -/
theorem alksUpdateHeatFlux_zero_flow_const {d Q : ℕ} (S : LatticeStencil d Q)
    [IsIsotropicStencil S] (T₀ B₀ : ℝ) (q₀ : EuclideanSpace ℝ (Fin d))
    (dx : ℝ) (x : EuclideanSpace ℝ (Fin d)) :
    alksUpdateHeatFlux S (fun _ ↦ T₀) 0 (fun _ ↦ q₀) (fun _ ↦ B₀) dx x = 0 := by
  ext α
  rw [alksUpdateHeatFlux_apply]
  simp_rw [alksThermalStream_zero_flow_const, ← Finset.sum_mul, sum_weight_mul_vel, zero_mul,
    PiLp.zero_apply]

private lemma sum_weight_mul_inner_vel {d Q : ℕ} (S : LatticeStencil d Q) [IsIsotropicStencil S]
    (v : EuclideanSpace ℝ (Fin d)) :
    ∑ i : Fin Q, S.weight i * ⟪S.vel i, v⟫_ℝ = 0 := by
  simp_rw [inner_eq_coord_sum, Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_eq_zero fun α _ ↦ ?_
  simp_rw [← mul_assoc, ← Finset.sum_mul, sum_weight_mul_vel, zero_mul]

private lemma sum_weight_mul_vel_mul_inner_vel {d Q : ℕ} (S : LatticeStencil d Q)
    [IsIsotropicStencil S] (β : Fin d) (v : EuclideanSpace ℝ (Fin d)) :
    ∑ i : Fin Q, S.weight i * S.vel i β * ⟪S.vel i, v⟫_ℝ = (1 / 3) * v β := by
  simp_rw [inner_eq_coord_sum, Finset.mul_sum]
  rw [Finset.sum_comm]
  simp_rw [← mul_assoc, ← Finset.sum_mul, sum_weight_mul_vel_mul_vel]
  simp

/-- Macroscopic `adjointDensity` of the backward-marching step `alksHydroStep` (Eq. `eq:albef_ex`):
on any isotropic stencil, the Brinkman and thermal-flux `c_i` terms vanish in the zeroth moment,
yielding `alksUpdateDensity` plus the weighted source/objective contributions. -/
theorem adjointDensity_alksHydroStep {d Q : ℕ} (S : LatticeStencil d Q) [IsIsotropicStencil S]
    (ρTilde : EuclideanSpace ℝ (Fin d) → ℝ)
    (uTilde u : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    (sTilde : EuclideanSpace ℝ (Fin d) → Fin d → Fin d → ℝ)
    (dx A αBrink TCur TTildeCur : ℝ)
    (uTildeCur uTildeNext qTildeCur : EuclideanSpace ℝ (Fin d))
    (dGf : Fin d → Fin Q → ℝ) (dQf dJf : Fin Q → ℝ)
    (x : EuclideanSpace ℝ (Fin d)) :
    adjointDensity S (alksHydroStep S ρTilde uTilde u sTilde dx A αBrink TCur TTildeCur
        uTildeCur uTildeNext qTildeCur dGf dQf dJf x) =
      alksUpdateDensity S ρTilde uTilde u sTilde dx A x +
        3 * dx * (∑ i : Fin Q, S.weight i * ∑ α : Fin d, dGf α i * uTildeNext α) +
        dx * TTildeCur * adjointDensity S dQf - adjointDensity S dJf := by
  rw [adjointDensity_def, alksUpdateDensity_def, adjointDensity_def, adjointDensity_def]
  have hexp : ∀ i : Fin Q, S.weight i *
        alksHydroStep S ρTilde uTilde u sTilde dx A αBrink TCur TTildeCur
          uTildeCur uTildeNext qTildeCur dGf dQf dJf x i =
      S.weight i * alksHydroStream S ρTilde uTilde u sTilde dx A x i -
        (3 * dx * αBrink) * (S.weight i * ⟪S.vel i, uTildeCur⟫_ℝ) +
        (3 * TCur) * (S.weight i * ⟪S.vel i, qTildeCur⟫_ℝ) +
        (3 * dx) * (S.weight i * ∑ α : Fin d, dGf α i * uTildeNext α) +
        (dx * TTildeCur) * (S.weight i * dQf i) -
        S.weight i * dJf i := fun i ↦ by
    rw [alksHydroStep_def, real_inner_comm qTildeCur (S.vel i)]; ring
  simp_rw [hexp, Finset.sum_sub_distrib, Finset.sum_add_distrib, Finset.sum_sub_distrib,
    ← Finset.mul_sum, sum_weight_mul_inner_vel]
  ring

/-- Macroscopic `adjointVelocity` of the backward-marching step `alksHydroStep` (Eq. `eq:albef_ex`):
on any isotropic stencil, the Brinkman and thermal-flux terms contract via second-order isotropy
to `-(Δx α_γ) • ũ + T • q̃`. -/
theorem adjointVelocity_alksHydroStep {d Q : ℕ} (S : LatticeStencil d Q) [IsIsotropicStencil S]
    (ρTilde : EuclideanSpace ℝ (Fin d) → ℝ)
    (uTilde u : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    (sTilde : EuclideanSpace ℝ (Fin d) → Fin d → Fin d → ℝ)
    (dx A αBrink TCur TTildeCur : ℝ)
    (uTildeCur uTildeNext qTildeCur : EuclideanSpace ℝ (Fin d))
    (dGf : Fin d → Fin Q → ℝ) (dQf dJf : Fin Q → ℝ)
    (x : EuclideanSpace ℝ (Fin d)) :
    adjointVelocity S (alksHydroStep S ρTilde uTilde u sTilde dx A αBrink TCur TTildeCur
        uTildeCur uTildeNext qTildeCur dGf dQf dJf x) =
      alksUpdateVelocity S ρTilde uTilde u sTilde dx A x -
        (dx * αBrink) • uTildeCur + TCur • qTildeCur +
        (3 * dx) • WithLp.toLp 2
          (fun β ↦ ∑ i : Fin Q, S.weight i * S.vel i β * ∑ α : Fin d, dGf α i * uTildeNext α) +
        (dx * TTildeCur) • adjointVelocity S dQf - adjointVelocity S dJf := by
  ext β
  simp only [adjointVelocity_apply, alksUpdateVelocity_apply, PiLp.add_apply, PiLp.sub_apply,
    PiLp.smul_apply, smul_eq_mul]
  have hexp : ∀ i : Fin Q, S.weight i * S.vel i β *
        alksHydroStep S ρTilde uTilde u sTilde dx A αBrink TCur TTildeCur
          uTildeCur uTildeNext qTildeCur dGf dQf dJf x i =
      S.weight i * S.vel i β * alksHydroStream S ρTilde uTilde u sTilde dx A x i -
        (3 * dx * αBrink) * (S.weight i * S.vel i β * ⟪S.vel i, uTildeCur⟫_ℝ) +
        (3 * TCur) * (S.weight i * S.vel i β * ⟪S.vel i, qTildeCur⟫_ℝ) +
        (3 * dx) * (S.weight i * S.vel i β * ∑ α : Fin d, dGf α i * uTildeNext α) +
        (dx * TTildeCur) * (S.weight i * S.vel i β * dQf i) -
        S.weight i * S.vel i β * dJf i := fun i ↦ by
    rw [alksHydroStep_def, real_inner_comm qTildeCur (S.vel i)]; ring
  simp_rw [hexp, Finset.sum_sub_distrib, Finset.sum_add_distrib, Finset.sum_sub_distrib,
    ← Finset.mul_sum, sum_weight_mul_vel_mul_inner_vel]
  ring

/-- Implicit Brinkman adjoint-velocity update equivalence: when `1 + Δx α_γ ≠ 0` and the interior
distribution derivatives `dGf = 0`, `dQf = 0`, `dJf = 0` vanish,
`ũ = adjointVelocity(alksHydroStep)` is equivalent to
`ũ = (1 / (1 + Δx α_γ)) • (alksUpdateVelocity + T • q̃)`. -/
theorem adjointVelocity_alksHydroStep_implicit_iff {d Q : ℕ} (S : LatticeStencil d Q)
    [IsIsotropicStencil S] (ρTilde : EuclideanSpace ℝ (Fin d) → ℝ)
    (uTilde u : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    (sTilde : EuclideanSpace ℝ (Fin d) → Fin d → Fin d → ℝ)
    {dx αBrink : ℝ} (hden : 1 + dx * αBrink ≠ 0) (A TCur TTildeCur : ℝ)
    (uTildeCur uTildeNext qTildeCur : EuclideanSpace ℝ (Fin d))
    (x : EuclideanSpace ℝ (Fin d)) :
    uTildeCur = adjointVelocity S (alksHydroStep S ρTilde uTilde u sTilde dx A αBrink
        TCur TTildeCur uTildeCur uTildeNext qTildeCur 0 0 0 x) ↔
      uTildeCur = (1 / (1 + dx * αBrink)) •
        (alksUpdateVelocity S ρTilde uTilde u sTilde dx A x + TCur • qTildeCur) := by
  rw [adjointVelocity_alksHydroStep]
  simp only [Pi.zero_apply, zero_mul, Finset.sum_const_zero, mul_zero, adjointVelocity_zero,
    smul_zero, sub_zero]
  have hzero : (WithLp.toLp 2 (fun _ : Fin d ↦ (0 : ℝ)) : EuclideanSpace ℝ (Fin d)) = 0 := rfl
  rw [hzero, smul_zero, add_zero]
  constructor <;> intro h <;> ext β <;>
    have hβ := congrArg (fun v : EuclideanSpace ℝ (Fin d) ↦ v β) h <;>
    simp only [PiLp.add_apply, PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul, add_zero] at hβ ⊢
  · field_simp [hden]; linarith
  · rw [hβ]; field_simp [hden]; ring

/-- Macroscopic `adjointTemp` of the backward-marching thermal step `alksThermalStep`
(Eq. `eq:albeg_ex`): yields `alksUpdateTemp` plus the weighted source/objective contributions. -/
theorem adjointTemp_alksThermalStep {d Q : ℕ} (S : LatticeStencil d Q)
    (TTilde : EuclideanSpace ℝ (Fin d) → ℝ)
    (u qTilde : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    (B : EuclideanSpace ℝ (Fin d) → ℝ)
    (dx TTildeCur : ℝ) (uTildeCur : EuclideanSpace ℝ (Fin d))
    (dGg : Fin d → Fin Q → ℝ) (dQg dJg : Fin Q → ℝ)
    (x : EuclideanSpace ℝ (Fin d)) :
    adjointTemp S (alksThermalStep S TTilde u qTilde B dx TTildeCur uTildeCur
        dGg dQg dJg x) =
      alksUpdateTemp S TTilde u qTilde B dx x +
        3 * dx * (∑ i : Fin Q, S.weight i * ∑ α : Fin d, dGg α i * uTildeCur α) +
        dx * TTildeCur * adjointTemp S dQg - adjointTemp S dJg := by
  rw [adjointTemp_def, alksUpdateTemp_def, adjointTemp_def, adjointTemp_def]
  have hexp : ∀ i : Fin Q, S.weight i *
        alksThermalStep S TTilde u qTilde B dx TTildeCur uTildeCur dGg dQg dJg x i =
      S.weight i * alksThermalStream S TTilde u qTilde B dx x i +
        (3 * dx) * (S.weight i * ∑ α : Fin d, dGg α i * uTildeCur α) +
        (dx * TTildeCur) * (S.weight i * dQg i) -
        S.weight i * dJg i := fun i ↦ by
    rw [alksThermalStep_def]; ring
  simp_rw [hexp, Finset.sum_sub_distrib, Finset.sum_add_distrib, ← Finset.mul_sum]

end BackwardMarching

end Papers.arxiv_2411_03090

end
