module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Agissilaos Athanassoulis, Theodoros
   Katsaounis, Irene Kyza, "Efficient numerical approximations for a non-conservative Nonlinear
   Schrodinger equation appearing in wind-forced ocean waves", arXiv:2401.16835,
   https://arxiv.org/abs/2401.16835. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2401_16835.FiniteElementSpaces
public import Mathlib.Basic.Real.Basic
public import Mathlib.Analysis.Complex.Basic
public import Mathlib.MeasureTheory.Integral.Bochner.Basic

import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap

/-!
# Modified Delfour-Fortin-Payre Scheme and Discrete Balance Laws

This module formalizes the fully implicit modified Delfour--Fortin--Payre (DFP) finite element
scheme and its discrete mass and energy balance laws for the non-conservative nonlinear
Schrödinger equation (NCNLS) with time-dependent coefficients $p(t), q(t), r(t) \in \mathbb{R}$
(`main.tex`, Section 4):

1. **Discrete backward difference and midpoint operators (`dfpBackwardDiff`, `dfpMidpoint`)**:
   $\bar{\partial} U^n = k_n^{-1}(U^{n+1} - U^n)$ and
   $U^{n+1/2} = \frac{1}{2}(U^{n+1} + U^n)$ on any real vector space.
2. **Modified DFP scheme (`IsDFPStep`, `IsDFPSolution`)**: single-step and multi-step fully
   implicit finite element discretization in `ComplexDirichletFESpace hmesh ℓ` using the
   discrete $L^2$-projection `l2Projection` and discrete negative Laplacian
   `negDiscreteLaplacian_of_fe`, together with its variational test-function characterization
   `dfp_step_tested`.
3. **Discrete mass balance and conservation (`dfp_mass_backward_diff`, `dfp_local_mass_balance`,
   `dfp_mass_conserved`)**: exact step-wise mass variation
   $\|U_h^{n+1}\|^2 = \|U_h^n\|^2 - 2 k_n r_{n+1/2}\|U_h^{n+1/2}\|^2$ and global conservation
   when $r_{n+1/2} = 0$.
4. **Local discrete energy balance (`dfp_local_energy_balance`)**: discrete Hamiltonian balance law
   for the modified DFP scheme obtained by testing against $\bar{\partial} U_h^n$ and taking
   imaginary parts.
5. **Conservative limit (`dfp_energy_conserved_step`, `dfp_energy_conserved`)**: exact conservation
   of the discrete NLS Hamiltonian $\frac{1}{2} p_0 \|\nabla_h U_h^n\|^2 -
   \frac{1}{4} q_0 \|U_h^n\|_{L^4}^4$ when $r_{n+1/2} = 0$ and $p, q$ are constant.
6. **Non-vacuity (`exists_nontrivial_dfp_step`)**: explicit nontrivial DFP step on the quadratic
   bubble finite element space in $1\mathrm{D}$ satisfying both the mass and energy balance laws.

All declarations are proved under standard Lean axioms
(`propext`, `Classical.choice`, `Quot.sound`).
-/

public section

noncomputable section

namespace Papers.arxiv_2401_16835

open MeasureTheory Set
open scoped ComplexConjugate InnerProductSpace

local notation "Euc[" d "]" => EuclideanSpace ℝ (Fin d)
local notation "MeshSimplex[" d "]" => Affine.Simplex ℝ (EuclideanSpace ℝ (Fin d)) d

/-! ### 1. Discrete Time Difference and Midpoint Operators -/

section DiscreteTimeOps

/-- Discrete backward time difference `∂̄ u^n = k⁻¹ • (u_next - u_curr)`. -/
@[expose]
def dfpBackwardDiff {V : Type*} [AddCommGroup V] [Module ℝ V] (k : ℝ) (u_curr u_next : V) : V :=
  k⁻¹ • (u_next - u_curr)

theorem dfpBackwardDiff_def {V : Type*} [AddCommGroup V] [Module ℝ V] :
    @dfpBackwardDiff V _ _ = fun k u_curr u_next ↦ k⁻¹ • (u_next - u_curr) := rfl

@[simp, grind =]
theorem dfpBackwardDiff_eq {V : Type*} [AddCommGroup V] [Module ℝ V]
    (k : ℝ) (u_curr u_next : V) :
    dfpBackwardDiff k u_curr u_next = k⁻¹ • (u_next - u_curr) := rfl

theorem dfpBackwardDiff_real (k a b : ℝ) :
    dfpBackwardDiff k a b = (b - a) / k := by
  simp [dfpBackwardDiff, smul_eq_mul, div_eq_inv_mul]

/-- Discrete time midpoint average `u^{n+1/2} = (1 / 2 : ℝ) • (u_next + u_curr)`. -/
@[expose]
def dfpMidpoint {V : Type*} [AddCommGroup V] [Module ℝ V] (u_curr u_next : V) : V :=
  ((1 / 2 : ℝ)) • (u_next + u_curr)

theorem dfpMidpoint_def {V : Type*} [AddCommGroup V] [Module ℝ V] :
    @dfpMidpoint V _ _ = fun u_curr u_next ↦ ((1 / 2 : ℝ)) • (u_next + u_curr) := rfl

@[simp, grind =]
theorem dfpMidpoint_eq {V : Type*} [AddCommGroup V] [Module ℝ V] (u_curr u_next : V) :
    dfpMidpoint u_curr u_next = ((1 / 2 : ℝ)) • (u_next + u_curr) := rfl

section FESpacePointwise

variable {d : ℕ} [NeZero d] {Ω : Set Euc[d]} {mesh : Finset MeshSimplex[d]} {σ Q : ℝ}
  {hmesh : FiniteElement.IsConformingMesh Ω mesh σ Q} {ℓ : ℕ}

theorem dfpBackwardDiff_coe_apply (k : ℝ) (u_curr u_next : ComplexDirichletFESpace hmesh ℓ)
    (x : Euc[d]) :
    dfpBackwardDiff k u_curr u_next x = ((k⁻¹ : ℝ) : ℂ) * (u_next x - u_curr x) := by
  simp [dfpBackwardDiff]
  ring

theorem dfpMidpoint_coe_apply (u_curr u_next : ComplexDirichletFESpace hmesh ℓ) (x : Euc[d]) :
    dfpMidpoint u_curr u_next x = ((1 / 2 : ℝ) : ℂ) * (u_next x + u_curr x) := by
  simp [dfpMidpoint]
  ring

theorem dfpBackwardDiff_gradFE (k : ℝ) (u_curr u_next : ComplexDirichletFESpace hmesh ℓ)
    (x : Euc[d]) :
    (dfpBackwardDiff k u_curr u_next).gradFE x =
      ((k⁻¹ : ℝ) : ℂ) • (u_next.gradFE x - u_curr.gradFE x) := by
  have hsmul : dfpBackwardDiff k u_curr u_next = ((k⁻¹ : ℝ) : ℂ) • (u_next - u_curr) := by
    apply DFunLike.coe_injective
    ext y
    simp only [dfpBackwardDiff_coe_apply, ComplexDirichletFESpace.coe_smul,
      ComplexDirichletFESpace.coe_sub, Pi.smul_apply, Pi.sub_apply, smul_eq_mul]
  rw [hsmul, ComplexDirichletFESpace.gradFE_smul, ComplexDirichletFESpace.gradFE_sub]

theorem dfpMidpoint_gradFE (u_curr u_next : ComplexDirichletFESpace hmesh ℓ) (x : Euc[d]) :
    (dfpMidpoint u_curr u_next).gradFE x =
      ((1 / 2 : ℝ) : ℂ) • (u_next.gradFE x + u_curr.gradFE x) := by
  have hsmul : dfpMidpoint u_curr u_next = ((1 / 2 : ℝ) : ℂ) • (u_next + u_curr) := by
    apply DFunLike.coe_injective
    ext y
    simp only [dfpMidpoint_coe_apply, ComplexDirichletFESpace.coe_smul,
      ComplexDirichletFESpace.coe_add, Pi.smul_apply, Pi.add_apply, smul_eq_mul]
  rw [hsmul, ComplexDirichletFESpace.gradFE_smul, ComplexDirichletFESpace.gradFE_add]

end FESpacePointwise

end DiscreteTimeOps

/-! ### 2. Modified Delfour-Fortin-Payre (DFP) Scheme -/

section DFPSchemeDefs

variable {d : ℕ} [NeZero d] {Ω : Set Euc[d]} {mesh : Finset MeshSimplex[d]} {σ Q : ℝ}
  {hmesh : FiniteElement.IsConformingMesh Ω mesh σ Q} {ℓ : ℕ}

/-- Single step of the modified Delfour--Fortin--Payre (DFP) fully discrete scheme:
`∂̄ U^n + i p_{n+1/2} (-Δ_h U^{n+1/2}) - i (q_{n+1/2}/2) P_h((|U^{n+1}|^2 + |U^n|^2) U^{n+1/2})
 + r_{n+1/2} U^{n+1/2} = 0`. -/
def IsDFPStep (k_n p_mid q_mid r_mid : ℝ)
    (U_curr U_next : ComplexDirichletFESpace hmesh ℓ) : Prop :=
  let U_half := dfpMidpoint U_curr U_next
  dfpBackwardDiff k_n U_curr U_next +
    Complex.I • ((p_mid : ℂ) • negDiscreteLaplacian_of_fe hmesh ℓ U_half) -
    Complex.I • (((q_mid / 2 : ℝ) : ℂ) •
      l2Projection hmesh ℓ
        (fun x ↦ (((‖U_next x‖ ^ 2 + ‖U_curr x‖ ^ 2 : ℝ) : ℂ) * U_half x))) +
    ((r_mid : ℂ) • U_half) = 0

theorem isDFPStep_def (k_n p_mid q_mid r_mid : ℝ)
    (U_curr U_next : ComplexDirichletFESpace hmesh ℓ) :
    IsDFPStep k_n p_mid q_mid r_mid U_curr U_next ↔
      let U_half := dfpMidpoint U_curr U_next
      dfpBackwardDiff k_n U_curr U_next +
        Complex.I • ((p_mid : ℂ) • negDiscreteLaplacian_of_fe hmesh ℓ U_half) -
        Complex.I • (((q_mid / 2 : ℝ) : ℂ) •
          l2Projection hmesh ℓ
            (fun x ↦ (((‖U_next x‖ ^ 2 + ‖U_curr x‖ ^ 2 : ℝ) : ℂ) * U_half x))) +
        ((r_mid : ℂ) • U_half) = 0 :=
  Iff.rfl

/-- Multi-step discrete trajectory `U : ℕ → ComplexDirichletFESpace hmesh ℓ` solving the modified
DFP scheme over `N` steps from `U 0 = l2Projection hmesh ℓ u₀`. -/
def IsDFPSolution (N : ℕ) (k p_mid q_mid r_mid : ℕ → ℝ) (u₀ : Euc[d] → ℂ)
    (U : ℕ → ComplexDirichletFESpace hmesh ℓ) : Prop :=
  U 0 = l2Projection hmesh ℓ u₀ ∧
    ∀ n < N, IsDFPStep (k n) (p_mid n) (q_mid n) (r_mid n) (U n) (U (n + 1))

theorem isDFPSolution_def (N : ℕ) (k p_mid q_mid r_mid : ℕ → ℝ) (u₀ : Euc[d] → ℂ)
    (U : ℕ → ComplexDirichletFESpace hmesh ℓ) :
    IsDFPSolution N k p_mid q_mid r_mid u₀ U ↔
      U 0 = l2Projection hmesh ℓ u₀ ∧
        ∀ n < N, IsDFPStep (k n) (p_mid n) (q_mid n) (r_mid n) (U n) (U (n + 1)) :=
  Iff.rfl

private lemma integrableOn_conj_mul_of_continuousOn
    (hmesh : FiniteElement.IsConformingMesh Ω mesh σ Q)
    {f : Euc[d] → ℂ} (hf : ContinuousOn f (closure Ω))
    (ψ : ComplexDirichletFESpace hmesh ℓ) :
    IntegrableOn (fun x ↦ f x * starRingEnd ℂ (ψ x)) Ω volume := by
  have hc : ContinuousOn (fun x ↦ f x * starRingEnd ℂ (ψ x)) (closure Ω) :=
    hf.mul (Complex.continuous_conj.comp_continuousOn ψ.continuousOn_closure)
  exact (hc.integrableOn_compact hmesh.isCompact_closure).mono_set subset_closure

private lemma dfpNonlinear_continuousOn
    (U_curr U_next : ComplexDirichletFESpace hmesh ℓ) :
    ContinuousOn
      (fun x ↦ (((‖U_next x‖ ^ 2 + ‖U_curr x‖ ^ 2 : ℝ) : ℂ) *
        dfpMidpoint U_curr U_next x)) (closure Ω) := by
  have hnorm : ContinuousOn (fun x ↦ (((‖U_next x‖ ^ 2 + ‖U_curr x‖ ^ 2 : ℝ) : ℂ)))
      (closure Ω) :=
    Complex.continuous_ofReal.comp_continuousOn
      ((U_next.continuousOn_closure.norm.pow 2).add (U_curr.continuousOn_closure.norm.pow 2))
  exact hnorm.mul (dfpMidpoint U_curr U_next).continuousOn_closure

private lemma dfpNonlinear_memLp
    (hmesh : FiniteElement.IsConformingMesh Ω mesh σ Q)
    (U_curr U_next : ComplexDirichletFESpace hmesh ℓ) :
    MemLp
      (fun x ↦ (((‖U_next x‖ ^ 2 + ‖U_curr x‖ ^ 2 : ℝ) : ℂ) *
        dfpMidpoint U_curr U_next x)) 2 (volume.restrict Ω) := by
  have hfin : IsFiniteMeasure (volume.restrict Ω) := ⟨by simp [hmesh.isBounded.measure_lt_top]⟩
  exact (TauCeti.memLp_top_of_continuousOn_closure (Ω := ⟨Ω, hmesh.isOpen⟩) volume
    hmesh.isBounded (dfpNonlinear_continuousOn U_curr U_next)).mono_exponent
    (μ := volume.restrict Ω) le_top

/-- Variational test-function identity obtained by taking the `L^2(Ω)` inner product of the
modified DFP scheme equation with `ψ : ComplexDirichletFESpace hmesh ℓ`. -/
theorem dfp_step_tested {k_n p_mid q_mid r_mid : ℝ}
    {U_curr U_next : ComplexDirichletFESpace hmesh ℓ}
    (hstep : IsDFPStep k_n p_mid q_mid r_mid U_curr U_next)
    (ψ : ComplexDirichletFESpace hmesh ℓ) :
    let U_half := dfpMidpoint U_curr U_next
    (∫ x in Ω, dfpBackwardDiff k_n U_curr U_next x * starRingEnd ℂ (ψ x)) +
      Complex.I * (p_mid : ℂ) * (∫ x in Ω, ⟪ψ.gradFE x, U_half.gradFE x⟫_ℂ) -
      Complex.I * ((q_mid / 2 : ℝ) : ℂ) *
        (∫ x in Ω, ((‖U_next x‖ ^ 2 + ‖U_curr x‖ ^ 2 : ℝ) : ℂ) *
          U_half x * starRingEnd ℂ (ψ x)) +
      (r_mid : ℂ) * (∫ x in Ω, U_half x * starRingEnd ℂ (ψ x)) = 0 := by
  dsimp only
  set U_half := dfpMidpoint U_curr U_next
  set W := dfpBackwardDiff k_n U_curr U_next
  set L := negDiscreteLaplacian_of_fe hmesh ℓ U_half
  set P := l2Projection hmesh ℓ
    (fun x ↦ (((‖U_next x‖ ^ 2 + ‖U_curr x‖ ^ 2 : ℝ) : ℂ) * U_half x))
  have h0 : (W + Complex.I • ((p_mid : ℂ) • L) -
      Complex.I • (((q_mid / 2 : ℝ) : ℂ) • P) + ((r_mid : ℂ) • U_half)) = 0 := hstep
  have hint_zero : ∫ x in Ω,
      (W + Complex.I • ((p_mid : ℂ) • L) -
        Complex.I • (((q_mid / 2 : ℝ) : ℂ) • P) + ((r_mid : ℂ) • U_half)) x *
        starRingEnd ℂ (ψ x) = 0 := by
    rw [h0]
    simp
  have hpt : (fun x : Euc[d] ↦
      (W + Complex.I • ((p_mid : ℂ) • L) -
        Complex.I • (((q_mid / 2 : ℝ) : ℂ) • P) + ((r_mid : ℂ) • U_half)) x *
        starRingEnd ℂ (ψ x)) = fun x ↦
      (W x * starRingEnd ℂ (ψ x) +
        (Complex.I * (p_mid : ℂ)) * (L x * starRingEnd ℂ (ψ x))) -
      (Complex.I * ((q_mid / 2 : ℝ) : ℂ)) * (P x * starRingEnd ℂ (ψ x)) +
      (r_mid : ℂ) * (U_half x * starRingEnd ℂ (ψ x)) := by
    ext x
    simp only [ComplexDirichletFESpace.coe_add, ComplexDirichletFESpace.coe_sub,
      ComplexDirichletFESpace.coe_smul, Pi.add_apply, Pi.sub_apply, Pi.smul_apply, smul_eq_mul]
    ring
  have hW := integrableOn_conj_mul_of_continuousOn hmesh W.continuousOn_closure ψ
  have hL := (integrableOn_conj_mul_of_continuousOn hmesh L.continuousOn_closure ψ).const_mul
    (Complex.I * (p_mid : ℂ))
  have hP := (integrableOn_conj_mul_of_continuousOn hmesh P.continuousOn_closure ψ).const_mul
    (Complex.I * ((q_mid / 2 : ℝ) : ℂ))
  have hU := (integrableOn_conj_mul_of_continuousOn hmesh U_half.continuousOn_closure ψ).const_mul
    (r_mid : ℂ)
  rw [hpt, integral_add _ hU, integral_sub _ hP, integral_add hW hL,
    integral_const_mul, integral_const_mul, integral_const_mul,
    negDiscreteLaplacian_of_fe_spec_complex hmesh ℓ U_half ψ,
    l2Projection_spec_complex hmesh ℓ (dfpNonlinear_memLp hmesh U_curr U_next) ψ] at hint_zero
  · simpa only [mul_assoc] using hint_zero
  · exact hW.add hL
  · exact (hW.add hL).sub hP

end DFPSchemeDefs

/-! ### 3. Local Discrete Mass Balance and Mass Conservation -/

section DFPMassBalance

private lemma sub_mul_conj_add_re (a b : ℂ) :
    ((b - a) * starRingEnd ℂ (b + a)).re = ‖b‖ ^ 2 - ‖a‖ ^ 2 := by
  have h1 : (b - a) * starRingEnd ℂ (b + a) =
      b * starRingEnd ℂ b - a * starRingEnd ℂ a +
        (b * starRingEnd ℂ a - a * starRingEnd ℂ b) := by
    simp only [map_add]; ring
  have h2 : (b * starRingEnd ℂ a - a * starRingEnd ℂ b).re = 0 := by
    have hc : starRingEnd ℂ (a * starRingEnd ℂ b) = b * starRingEnd ℂ a := by simp [mul_comm]
    rw [← hc, Complex.sub_re, Complex.conj_re, sub_self]
  rw [h1, Complex.add_re, Complex.sub_re, h2, add_zero, Complex.mul_conj, Complex.mul_conj,
    Complex.normSq_eq_norm_sq, Complex.normSq_eq_norm_sq, Complex.ofReal_re, Complex.ofReal_re]

private lemma add_mul_conj_sub_re (a b : ℂ) :
    ((b + a) * starRingEnd ℂ (b - a)).re = ‖b‖ ^ 2 - ‖a‖ ^ 2 := by
  have hc : starRingEnd ℂ ((b - a) * starRingEnd ℂ (b + a)) =
      (b + a) * starRingEnd ℂ (b - a) := by simp [mul_comm]
  rw [← hc, Complex.conj_re, sub_mul_conj_add_re]

variable {d : ℕ} [NeZero d] {Ω : Set Euc[d]} {mesh : Finset MeshSimplex[d]} {σ Q : ℝ}
  {hmesh : FiniteElement.IsConformingMesh Ω mesh σ Q} {ℓ : ℕ}

private lemma integrableOn_norm_sq_fe (u : ComplexDirichletFESpace hmesh ℓ) :
    IntegrableOn (fun x ↦ ‖u x‖ ^ 2) Ω volume :=
  (((u.continuousOn_closure.norm.pow 2)).integrableOn_compact
    hmesh.isCompact_closure).mono_set subset_closure

private lemma integrableOn_nonlin_norm_sq (U_curr U_next U_half : ComplexDirichletFESpace hmesh ℓ) :
    IntegrableOn (fun x ↦ (‖U_next x‖ ^ 2 + ‖U_curr x‖ ^ 2) * ‖U_half x‖ ^ 2) Ω volume :=
  ((((U_next.continuousOn_closure.norm.pow 2).add
    (U_curr.continuousOn_closure.norm.pow 2)).mul
    (U_half.continuousOn_closure.norm.pow 2)).integrableOn_compact
    hmesh.isCompact_closure).mono_set subset_closure

private lemma integral_conj_mul_self (u : ComplexDirichletFESpace hmesh ℓ) :
    ∫ x in Ω, u x * starRingEnd ℂ (u x) = ((‖u‖ ^ 2 : ℝ) : ℂ) := by
  have hpt : (fun x : Euc[d] ↦ u x * starRingEnd ℂ (u x)) =
      fun x ↦ Complex.ofRealCLM (‖u x‖ ^ 2) := by
    ext x; rw [Complex.mul_conj, Complex.normSq_eq_norm_sq]; rfl
  rw [hpt, Complex.ofRealCLM.integral_comp_comm (integrableOn_norm_sq_fe u),
    ComplexDirichletFESpace.norm_sq_eq_setIntegral]
  rfl

private lemma integral_inner_gradFE_self (u : ComplexDirichletFESpace hmesh ℓ) :
    ∫ x in Ω, ⟪u.gradFE x, u.gradFE x⟫_ℂ = (u.gradNormSq : ℂ) := by
  have hpt : (fun x : Euc[d] ↦ ⟪u.gradFE x, u.gradFE x⟫_ℂ) =
      fun x ↦ Complex.ofRealCLM (‖u.gradFE x‖ ^ 2) := by
    ext x; apply Complex.ext <;> simp
  rw [hpt, Complex.ofRealCLM.integral_comp_comm
    (ComplexDirichletFESpace.integrableOn_norm_gradFE_sq u),
    ComplexDirichletFESpace.gradNormSq_def]
  rfl

private lemma integral_nonlin_self (U_curr U_next U_half : ComplexDirichletFESpace hmesh ℓ) :
    ∫ x in Ω, ((‖U_next x‖ ^ 2 + ‖U_curr x‖ ^ 2 : ℝ) : ℂ) *
      U_half x * starRingEnd ℂ (U_half x) =
      ((∫ x in Ω, (‖U_next x‖ ^ 2 + ‖U_curr x‖ ^ 2) * ‖U_half x‖ ^ 2 : ℝ) : ℂ) := by
  have hpt : (fun x : Euc[d] ↦ ((‖U_next x‖ ^ 2 + ‖U_curr x‖ ^ 2 : ℝ) : ℂ) *
      U_half x * starRingEnd ℂ (U_half x)) =
      fun x ↦ Complex.ofRealCLM ((‖U_next x‖ ^ 2 + ‖U_curr x‖ ^ 2) * ‖U_half x‖ ^ 2) := by
    ext x; rw [mul_assoc, Complex.mul_conj, Complex.normSq_eq_norm_sq, ← Complex.ofReal_mul]; rfl
  rw [hpt, Complex.ofRealCLM.integral_comp_comm (integrableOn_nonlin_norm_sq U_curr U_next U_half)]
  rfl

/-- Backward time difference of discrete mass for the modified DFP scheme:
`∂̄ (‖U_curr‖^2) = -2 r_{n+1/2} ‖U^{n+1/2}‖^2`. -/
theorem dfp_mass_backward_diff {k_n p_mid q_mid r_mid : ℝ}
    {U_curr U_next : ComplexDirichletFESpace hmesh ℓ}
    (hstep : IsDFPStep k_n p_mid q_mid r_mid U_curr U_next) :
    dfpBackwardDiff k_n (‖U_curr‖ ^ 2) (‖U_next‖ ^ 2) =
      -2 * r_mid * ‖dfpMidpoint U_curr U_next‖ ^ 2 := by
  set U_half := dfpMidpoint U_curr U_next
  have htest := dfp_step_tested hstep U_half
  dsimp only at htest
  rw [integral_inner_gradFE_self, integral_nonlin_self, integral_conj_mul_self] at htest
  have h1 : (∫ x in Ω, dfpBackwardDiff k_n U_curr U_next x * starRingEnd ℂ (U_half x)).re =
      (k_n⁻¹ * (1 / 2 : ℝ)) * (‖U_next‖ ^ 2 - ‖U_curr‖ ^ 2) := by
    have hcomm := Complex.reCLM.integral_comp_comm
      (integrableOn_conj_mul_of_continuousOn hmesh
        (dfpBackwardDiff k_n U_curr U_next).continuousOn_closure U_half)
    simp only [Complex.reCLM_apply] at hcomm
    rw [← hcomm]
    have hpt : (fun x : Euc[d] ↦
        (dfpBackwardDiff k_n U_curr U_next x * starRingEnd ℂ (U_half x)).re) =
        fun x ↦ (k_n⁻¹ * (1 / 2 : ℝ)) * (‖U_next x‖ ^ 2 - ‖U_curr x‖ ^ 2) := by
      ext x
      have hmul : dfpBackwardDiff k_n U_curr U_next x * starRingEnd ℂ (U_half x) =
          ((k_n⁻¹ * (1 / 2 : ℝ) : ℝ) : ℂ) *
            ((U_next x - U_curr x) * starRingEnd ℂ (U_next x + U_curr x)) := by
        simp only [dfpBackwardDiff_coe_apply, dfpMidpoint_coe_apply, U_half, map_mul,
          Complex.conj_ofReal, Complex.ofReal_mul]
        ring
      rw [hmul, Complex.re_ofReal_mul, sub_mul_conj_add_re]
    rw [hpt, integral_const_mul,
      integral_sub (integrableOn_norm_sq_fe U_next) (integrableOn_norm_sq_fe U_curr),
      ← ComplexDirichletFESpace.norm_sq_eq_setIntegral,
      ← ComplexDirichletFESpace.norm_sq_eq_setIntegral]
  have hre := congrArg Complex.re htest
  simp only [Complex.add_re, Complex.sub_re, Complex.mul_re, Complex.mul_im, Complex.ofReal_re,
    Complex.ofReal_im, Complex.I_re, Complex.I_im, Complex.zero_re, zero_mul, one_mul,
    sub_zero, zero_add, mul_zero] at hre
  rw [h1] at hre
  rw [dfpBackwardDiff_eq, smul_eq_mul]
  linarith

/-- Local discrete mass balance (`main.tex:460`, `\eqref{dmbl}`):
`‖U_next‖^2 = ‖U_curr‖^2 - 2 k_n r_{n+1/2} ‖U^{n+1/2}‖^2`. -/
theorem dfp_local_mass_balance {k_n p_mid q_mid r_mid : ℝ}
    {U_curr U_next : ComplexDirichletFESpace hmesh ℓ}
    (hk : k_n ≠ 0)
    (hstep : IsDFPStep k_n p_mid q_mid r_mid U_curr U_next) :
    ‖U_next‖ ^ 2 = ‖U_curr‖ ^ 2 - 2 * k_n * r_mid * ‖dfpMidpoint U_curr U_next‖ ^ 2 := by
  have hbd := dfp_mass_backward_diff hstep
  rw [dfpBackwardDiff_eq, smul_eq_mul] at hbd
  have hmul := congrArg (k_n * ·) hbd
  rw [← mul_assoc, mul_inv_cancel₀ hk, one_mul] at hmul
  linarith

/-- Global discrete mass conservation (`main.tex:460`): when `r_mid = 0` across steps,
`‖U n‖^2 = ‖U 0‖^2` for all `n ≤ N`. -/
theorem dfp_mass_conserved {N : ℕ} {k p_mid q_mid r_mid : ℕ → ℝ}
    {U : ℕ → ComplexDirichletFESpace hmesh ℓ}
    (hk : ∀ m < N, k m ≠ 0)
    (hr : ∀ m < N, r_mid m = 0)
    (hsteps : ∀ m < N, IsDFPStep (k m) (p_mid m) (q_mid m) (r_mid m) (U m) (U (m + 1))) :
    ∀ n ≤ N, ‖U n‖ ^ 2 = ‖U 0‖ ^ 2 := by
  intro n hn
  induction n with
  | zero => rfl
  | succ m ih =>
    have hm : m < N := Nat.lt_of_succ_le hn
    rw [dfp_local_mass_balance (hk m hm) (hsteps m hm), hr m hm]
    ring_nf
    exact ih (Nat.le_of_lt hm)

end DFPMassBalance

/-! ### 4. Lemma 4.1: Local Discrete Energy Balance -/

section DFPEnergyBalance

private lemma inner_sub_add_re {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
    (v w : E) :
    (⟪v - w, v + w⟫_ℂ).re = ‖v‖ ^ 2 - ‖w‖ ^ 2 := by
  have h1 : ⟪v - w, v + w⟫_ℂ =
      ⟪v, v⟫_ℂ - ⟪w, w⟫_ℂ + (⟪v, w⟫_ℂ - ⟪w, v⟫_ℂ) := by
    rw [inner_sub_left, inner_add_right, inner_add_right]; ring
  have h2 : (⟪v, w⟫_ℂ - ⟪w, v⟫_ℂ).re = 0 := by
    rw [Complex.sub_re, ← inner_conj_symm w v, Complex.conj_re, sub_self]
  rw [h1, Complex.add_re, Complex.sub_re, h2, add_zero,
    inner_self_eq_norm_sq_to_K, inner_self_eq_norm_sq_to_K]
  simp [← Complex.ofReal_pow]

variable {d : ℕ} [NeZero d] {Ω : Set Euc[d]} {mesh : Finset MeshSimplex[d]} {σ Q : ℝ}
  {hmesh : FiniteElement.IsConformingMesh Ω mesh σ Q} {ℓ : ℕ}

private lemma integrableOn_l4_fe (u : ComplexDirichletFESpace hmesh ℓ) :
    IntegrableOn (fun x ↦ ‖u x‖ ^ 4) Ω volume :=
  (((u.continuousOn_closure.norm.pow 4)).integrableOn_compact
    hmesh.isCompact_closure).mono_set subset_closure

private lemma integrableOn_scalarGrad_inner (a b : RealDirichletFESpace hmesh ℓ) :
    IntegrableOn (fun x ↦
      ⟪(a : FiniteElement.ConformingScalarFE hmesh ℓ).grad x,
        (b : FiniteElement.ConformingScalarFE hmesh ℓ).grad x⟫_ℝ) Ω volume := by
  have ha := FiniteElement.memLp_piecewiseGrad hmesh
    (FiniteElement.ConformingFE.toSubmoduleLM (a : FiniteElement.ConformingScalarFE hmesh ℓ))
  have hb := FiniteElement.memLp_piecewiseGrad hmesh
    (FiniteElement.ConformingFE.toSubmoduleLM (b : FiniteElement.ConformingScalarFE hmesh ℓ))
  refine (ha.norm.integrable_mul hb.norm).mono'
    (ha.aestronglyMeasurable.inner hb.aestronglyMeasurable) ?_
  filter_upwards with x
  exact norm_inner_le_norm _ _

private lemma integrableOn_inner_gradFE (u v : ComplexDirichletFESpace hmesh ℓ) :
    IntegrableOn (fun x ↦ ⟪u.gradFE x, v.gradFE x⟫_ℂ) Ω volume := by
  have h1 := integrableOn_scalarGrad_inner v.re u.re
  have h2 := integrableOn_scalarGrad_inner v.im u.im
  have h3 := integrableOn_scalarGrad_inner v.im u.re
  have h4 := integrableOn_scalarGrad_inner v.re u.im
  have h12 : Integrable (fun x ↦
      ⟪(v.re : FiniteElement.ConformingScalarFE hmesh ℓ).grad x,
        (u.re : FiniteElement.ConformingScalarFE hmesh ℓ).grad x⟫_ℝ +
      ⟪(v.im : FiniteElement.ConformingScalarFE hmesh ℓ).grad x,
        (u.im : FiniteElement.ConformingScalarFE hmesh ℓ).grad x⟫_ℝ) (volume.restrict Ω) :=
    h1.add h2
  have h34 : Integrable (fun x ↦
      ⟪(v.im : FiniteElement.ConformingScalarFE hmesh ℓ).grad x,
        (u.re : FiniteElement.ConformingScalarFE hmesh ℓ).grad x⟫_ℝ -
      ⟪(v.re : FiniteElement.ConformingScalarFE hmesh ℓ).grad x,
        (u.im : FiniteElement.ConformingScalarFE hmesh ℓ).grad x⟫_ℝ) (volume.restrict Ω) :=
    h3.sub h4
  have hpt : (fun x : Euc[d] ↦ ⟪u.gradFE x, v.gradFE x⟫_ℂ) = fun x ↦
      Complex.ofRealCLM
          (⟪(v.re : FiniteElement.ConformingScalarFE hmesh ℓ).grad x,
              (u.re : FiniteElement.ConformingScalarFE hmesh ℓ).grad x⟫_ℝ +
            ⟪(v.im : FiniteElement.ConformingScalarFE hmesh ℓ).grad x,
              (u.im : FiniteElement.ConformingScalarFE hmesh ℓ).grad x⟫_ℝ) +
        Complex.I * Complex.ofRealCLM
          (⟪(v.im : FiniteElement.ConformingScalarFE hmesh ℓ).grad x,
              (u.re : FiniteElement.ConformingScalarFE hmesh ℓ).grad x⟫_ℝ -
            ⟪(v.re : FiniteElement.ConformingScalarFE hmesh ℓ).grad x,
              (u.im : FiniteElement.ConformingScalarFE hmesh ℓ).grad x⟫_ℝ) :=
    funext fun x ↦ ComplexDirichletFESpace.inner_gradFE_eq_re_im u v x
  rw [hpt]
  exact (Complex.ofRealCLM.integrable_comp h12).add
    ((Complex.ofRealCLM.integrable_comp h34).const_mul Complex.I)

private lemma dfp_energy_r_term {k_n p_mid q_mid r_mid : ℝ}
    {U_curr U_next : ComplexDirichletFESpace hmesh ℓ}
    (hstep : IsDFPStep k_n p_mid q_mid r_mid U_curr U_next) :
    let U_half := dfpMidpoint U_curr U_next
    ((r_mid : ℂ) *
      (∫ x in Ω, U_half x * starRingEnd ℂ (dfpBackwardDiff k_n U_curr U_next x))).im =
      r_mid * (p_mid * U_half.gradNormSq -
        (q_mid / 2 : ℝ) * ∫ x in Ω, (‖U_next x‖ ^ 2 + ‖U_curr x‖ ^ 2) * ‖U_half x‖ ^ 2) := by
  dsimp only
  set U_half := dfpMidpoint U_curr U_next
  set W := dfpBackwardDiff k_n U_curr U_next
  have htest := dfp_step_tested hstep U_half
  dsimp only at htest
  rw [integral_inner_gradFE_self, integral_nonlin_self, integral_conj_mul_self] at htest
  have him := congrArg Complex.im htest
  simp only [Complex.add_im, Complex.sub_im, Complex.mul_im, Complex.ofReal_re,
    Complex.ofReal_im, Complex.I_re, Complex.I_im, Complex.zero_im, zero_mul, one_mul,
    zero_add, mul_zero] at him
  change ((∫ x in Ω, W x * starRingEnd ℂ (U_half x)).im + p_mid * U_half.gradNormSq -
      q_mid / 2 * ∫ x in Ω, (‖U_next x‖ ^ 2 + ‖U_curr x‖ ^ 2) * ‖U_half x‖ ^ 2) + 0 = 0 at him
  have hconj : ∫ x in Ω, U_half x * starRingEnd ℂ (W x) =
      starRingEnd ℂ (∫ x in Ω, W x * starRingEnd ℂ (U_half x)) := by
    rw [← integral_conj]
    refine setIntegral_congr_fun hmesh.isOpen.measurableSet fun x _ ↦ ?_
    simp [mul_comm]
  have hneg : -(∫ x in Ω, W x * starRingEnd ℂ (U_half x)).im =
      p_mid * U_half.gradNormSq -
        (q_mid / 2 : ℝ) * ∫ x in Ω, (‖U_next x‖ ^ 2 + ‖U_curr x‖ ^ 2) * ‖U_half x‖ ^ 2 := by
    linarith
  rw [Complex.im_ofReal_mul, hconj, Complex.conj_im, hneg]

/-- **Lemma 4.1** (`\label{deblDel}`, `\eqref{deblDel}`, `main.tex:462-488`):
Local discrete energy balance law for the modified Delfour--Fortin--Payre scheme. -/
theorem dfp_local_energy_balance {k_n p_mid q_mid r_mid : ℝ}
    {U_curr U_next : ComplexDirichletFESpace hmesh ℓ}
    (hstep : IsDFPStep k_n p_mid q_mid r_mid U_curr U_next) :
    let U_half := dfpMidpoint U_curr U_next
    (1 / 2 : ℝ) * p_mid * dfpBackwardDiff k_n U_curr.gradNormSq U_next.gradNormSq -
      (1 / 4 : ℝ) * q_mid * dfpBackwardDiff k_n U_curr.l4NormPow4 U_next.l4NormPow4 =
      -r_mid * (p_mid * U_half.gradNormSq -
        (q_mid / 2 : ℝ) * ∫ x in Ω, (‖U_next x‖ ^ 2 + ‖U_curr x‖ ^ 2) * ‖U_half x‖ ^ 2) := by
  dsimp only
  set U_half := dfpMidpoint U_curr U_next
  set W := dfpBackwardDiff k_n U_curr U_next
  have htest := dfp_step_tested hstep W
  dsimp only at htest
  rw [integral_conj_mul_self] at htest
  have h2 : (Complex.I * (p_mid : ℂ) *
      (∫ x in Ω, ⟪W.gradFE x, U_half.gradFE x⟫_ℂ)).im =
      (1 / 2 : ℝ) * p_mid * dfpBackwardDiff k_n U_curr.gradNormSq U_next.gradNormSq := by
    have hre_grad : (∫ x in Ω, ⟪W.gradFE x, U_half.gradFE x⟫_ℂ).re =
        (k_n⁻¹ * (1 / 2 : ℝ)) * (U_next.gradNormSq - U_curr.gradNormSq) := by
      have hcomm := Complex.reCLM.integral_comp_comm (integrableOn_inner_gradFE W U_half)
      simp only [Complex.reCLM_apply] at hcomm
      rw [← hcomm]
      have hpt : (fun x : Euc[d] ↦ (⟪W.gradFE x, U_half.gradFE x⟫_ℂ).re) =
          fun x ↦ (k_n⁻¹ * (1 / 2 : ℝ)) *
            (‖U_next.gradFE x‖ ^ 2 - ‖U_curr.gradFE x‖ ^ 2) := by
        ext x
        have hmul : ⟪W.gradFE x, U_half.gradFE x⟫_ℂ =
            ((k_n⁻¹ * (1 / 2 : ℝ) : ℝ) : ℂ) *
              ⟪U_next.gradFE x - U_curr.gradFE x, U_next.gradFE x + U_curr.gradFE x⟫_ℂ := by
          simp only [dfpBackwardDiff_gradFE, dfpMidpoint_gradFE, W, U_half,
            inner_smul_left, inner_smul_right, Complex.conj_ofReal, Complex.ofReal_mul]
          ring
        rw [hmul, Complex.re_ofReal_mul, inner_sub_add_re]
      rw [hpt, integral_const_mul,
        integral_sub (ComplexDirichletFESpace.integrableOn_norm_gradFE_sq U_next)
          (ComplexDirichletFESpace.integrableOn_norm_gradFE_sq U_curr),
        ← ComplexDirichletFESpace.gradNormSq_def, ← ComplexDirichletFESpace.gradNormSq_def]
    simp only [Complex.mul_im, Complex.mul_re, Complex.I_re, Complex.I_im,
      Complex.ofReal_re, Complex.ofReal_im, zero_mul, one_mul, sub_zero, zero_add]
    rw [hre_grad, dfpBackwardDiff_eq, smul_eq_mul]
    ring
  have h3 : (Complex.I * ((q_mid / 2 : ℝ) : ℂ) *
      (∫ x in Ω, ((‖U_next x‖ ^ 2 + ‖U_curr x‖ ^ 2 : ℝ) : ℂ) *
        U_half x * starRingEnd ℂ (W x))).im =
      (1 / 4 : ℝ) * q_mid * dfpBackwardDiff k_n U_curr.l4NormPow4 U_next.l4NormPow4 := by
    have hre_pot : (∫ x in Ω, ((‖U_next x‖ ^ 2 + ‖U_curr x‖ ^ 2 : ℝ) : ℂ) *
        U_half x * starRingEnd ℂ (W x)).re =
        (k_n⁻¹ * (1 / 2 : ℝ)) * (U_next.l4NormPow4 - U_curr.l4NormPow4) := by
      have hint : IntegrableOn
          (fun x ↦ ((‖U_next x‖ ^ 2 + ‖U_curr x‖ ^ 2 : ℝ) : ℂ) *
            U_half x * starRingEnd ℂ (W x)) Ω volume :=
        integrableOn_conj_mul_of_continuousOn hmesh
          (dfpNonlinear_continuousOn U_curr U_next) W
      have hcomm := Complex.reCLM.integral_comp_comm hint
      simp only [Complex.reCLM_apply] at hcomm
      rw [← hcomm]
      have hpt : (fun x : Euc[d] ↦
          (((‖U_next x‖ ^ 2 + ‖U_curr x‖ ^ 2 : ℝ) : ℂ) *
            U_half x * starRingEnd ℂ (W x)).re) =
          fun x ↦ (k_n⁻¹ * (1 / 2 : ℝ)) * (‖U_next x‖ ^ 4 - ‖U_curr x‖ ^ 4) := by
        ext x
        have hmul : ((‖U_next x‖ ^ 2 + ‖U_curr x‖ ^ 2 : ℝ) : ℂ) *
            U_half x * starRingEnd ℂ (W x) =
            (((‖U_next x‖ ^ 2 + ‖U_curr x‖ ^ 2) * (k_n⁻¹ * (1 / 2 : ℝ)) : ℝ) : ℂ) *
              ((U_next x + U_curr x) * starRingEnd ℂ (U_next x - U_curr x)) := by
          simp only [dfpMidpoint_coe_apply, dfpBackwardDiff_coe_apply, U_half, W, map_mul,
            Complex.conj_ofReal, Complex.ofReal_mul]
          ring
        rw [hmul, Complex.re_ofReal_mul, add_mul_conj_sub_re]
        ring
      rw [hpt, integral_const_mul,
        integral_sub (integrableOn_l4_fe U_next) (integrableOn_l4_fe U_curr),
        ← ComplexDirichletFESpace.l4NormPow4_def, ← ComplexDirichletFESpace.l4NormPow4_def]
    simp only [Complex.mul_im, Complex.mul_re, Complex.I_re, Complex.I_im,
      Complex.ofReal_re, Complex.ofReal_im, zero_mul, one_mul, sub_zero, zero_add]
    rw [hre_pot, dfpBackwardDiff_eq, smul_eq_mul]
    ring
  have h4 := dfp_energy_r_term hstep
  dsimp only at h4
  have him := congrArg Complex.im htest
  rw [Complex.add_im, Complex.sub_im, Complex.add_im, h2, h3, h4] at him
  simp only [Complex.ofReal_im, Complex.zero_im] at him
  linarith

end DFPEnergyBalance

/-! ### 5. Remark 4.1: Conservative Limit of DFP Scheme -/

section DFPConservative

variable {d : ℕ} [NeZero d] {Ω : Set Euc[d]} {mesh : Finset MeshSimplex[d]} {σ Q : ℝ}
  {hmesh : FiniteElement.IsConformingMesh Ω mesh σ Q} {ℓ : ℕ}

/-- Single-step Hamiltonian conservation in the conservative limit (`r_mid = 0`, constant `p₀, q₀`,
`main.tex:491-498`): `(1/2) p₀ ‖∇_h U_next‖^2 - (1/4) q₀ ‖U_next‖_{L^4}^4 =
(1/2) p₀ ‖∇_h U_curr‖^2 - (1/4) q₀ ‖U_curr‖_{L^4}^4`. -/
theorem dfp_energy_conserved_step {k_n p₀ q₀ : ℝ}
    {U_curr U_next : ComplexDirichletFESpace hmesh ℓ}
    (hk : k_n ≠ 0)
    (hstep : IsDFPStep k_n p₀ q₀ 0 U_curr U_next) :
    (1 / 2 : ℝ) * p₀ * U_next.gradNormSq - (1 / 4 : ℝ) * q₀ * U_next.l4NormPow4 =
      (1 / 2 : ℝ) * p₀ * U_curr.gradNormSq - (1 / 4 : ℝ) * q₀ * U_curr.l4NormPow4 := by
  have heb := dfp_local_energy_balance hstep
  dsimp only at heb
  rw [dfpBackwardDiff_eq, dfpBackwardDiff_eq, smul_eq_mul, smul_eq_mul] at heb
  simp only [neg_zero, zero_mul] at heb
  have hfac : k_n⁻¹ * ((1 / 2 : ℝ) * p₀ * U_next.gradNormSq - (1 / 4 : ℝ) * q₀ * U_next.l4NormPow4 -
      ((1 / 2 : ℝ) * p₀ * U_curr.gradNormSq - (1 / 4 : ℝ) * q₀ * U_curr.l4NormPow4)) = 0 := by
    linarith
  rcases mul_eq_zero.mp hfac with hinv | hdiff
  · exact absurd (inv_eq_zero.mp hinv) hk
  · exact sub_eq_zero.mp hdiff

/-- Global discrete Hamiltonian conservation (`main.tex:491-498`): when `r_mid = 0` and
`p_mid = p₀, q_mid = q₀` are constant across steps, the discrete NLS Hamiltonian is conserved
at all `n ≤ N`. -/
theorem dfp_energy_conserved {N : ℕ} {p₀ q₀ : ℝ} {k p_mid q_mid r_mid : ℕ → ℝ}
    {U : ℕ → ComplexDirichletFESpace hmesh ℓ}
    (hk : ∀ m < N, k m ≠ 0)
    (hp : ∀ m < N, p_mid m = p₀)
    (hq : ∀ m < N, q_mid m = q₀)
    (hr : ∀ m < N, r_mid m = 0)
    (hsteps : ∀ m < N, IsDFPStep (k m) (p_mid m) (q_mid m) (r_mid m) (U m) (U (m + 1))) :
    ∀ n ≤ N,
      (1 / 2 : ℝ) * p₀ * (U n).gradNormSq - (1 / 4 : ℝ) * q₀ * (U n).l4NormPow4 =
        (1 / 2 : ℝ) * p₀ * (U 0).gradNormSq - (1 / 4 : ℝ) * q₀ * (U 0).l4NormPow4 := by
  intro n hn
  induction n with
  | zero => rfl
  | succ m ih =>
    have hm : m < N := Nat.lt_of_succ_le hn
    have hstep_m := hsteps m hm
    rw [hp m hm, hq m hm, hr m hm] at hstep_m
    rw [dfp_energy_conserved_step (hk m hm) hstep_m]
    exact ih (Nat.le_of_lt hm)

end DFPConservative

/-! ### 6. Non-Vacuity Witness -/

section NonVacuity

/-- Non-vacuity witness: on the conforming $1\mathrm{D}$ quadratic finite element space from
`exists_nonempty_realDirichletFESpace_1d`, there exists a nontrivial `IsDFPStep` (`U_curr ≠ 0`,
`k_n = 1`, `p_mid = 0`, `q_mid = 0`, `r_mid = 1`, `U_next = ((1 / 3 : ℝ) : ℂ) • U_curr`)
simultaneously satisfying the DFP mass balance law and Lemma 4.1. -/
theorem exists_nontrivial_dfp_step :
    ∃ (Ω : Set Euc[1]) (mesh : Finset MeshSimplex[1]) (σ Q : ℝ)
      (hmesh : FiniteElement.IsConformingMesh Ω mesh σ Q)
      (U_curr U_next : ComplexDirichletFESpace hmesh 2),
      U_curr ≠ 0 ∧
      U_next = ((1 / 3 : ℝ) : ℂ) • U_curr ∧
      IsDFPStep 1 0 0 1 U_curr U_next ∧
      ‖U_next‖ ^ 2 = ‖U_curr‖ ^ 2 - 2 * 1 * 1 * ‖dfpMidpoint U_curr U_next‖ ^ 2 ∧
      let U_half := dfpMidpoint U_curr U_next
      (1 / 2 : ℝ) * 0 * dfpBackwardDiff 1 U_curr.gradNormSq U_next.gradNormSq -
        (1 / 4 : ℝ) * 0 * dfpBackwardDiff 1 U_curr.l4NormPow4 U_next.l4NormPow4 =
        -(1 : ℝ) * (0 * U_half.gradNormSq -
          (0 / 2 : ℝ) * ∫ x in Ω, (‖U_next x‖ ^ 2 + ‖U_curr x‖ ^ 2) * ‖U_half x‖ ^ 2) := by
  obtain ⟨Ω, mesh, σ, Q, hmesh, _, hcomplex⟩ := exists_nonempty_realDirichletFESpace_1d
  obtain ⟨U_curr, hU_ne⟩ := exists_ne (0 : ComplexDirichletFESpace hmesh 2)
  let U_next : ComplexDirichletFESpace hmesh 2 := ((1 / 3 : ℝ) : ℂ) • U_curr
  have hstep : IsDFPStep 1 0 0 1 U_curr U_next := by
    rw [isDFPStep_def]
    dsimp only
    apply DFunLike.coe_injective
    ext x
    simp only [ComplexDirichletFESpace.coe_add, ComplexDirichletFESpace.coe_sub,
      ComplexDirichletFESpace.coe_smul, ComplexDirichletFESpace.coe_zero, Pi.add_apply,
      Pi.sub_apply, Pi.smul_apply, Pi.zero_apply, smul_eq_mul,
      dfpBackwardDiff_coe_apply, dfpMidpoint_coe_apply, U_next]
    norm_num
    ring
  exact ⟨Ω, mesh, σ, Q, hmesh, U_curr, U_next, hU_ne, rfl, hstep,
    dfp_local_mass_balance one_ne_zero hstep, dfp_local_energy_balance hstep⟩

end NonVacuity

end Papers.arxiv_2401_16835

end
