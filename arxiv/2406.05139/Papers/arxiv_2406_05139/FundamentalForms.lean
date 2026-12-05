module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ahmet Kazan, Mustafa Altın, "A Geometric
   Application of Soliton Surfaces associated with the Betchov-Da Rios Equation using an
   Extended Darboux Frame Field in $E^{4}$", arXiv:2406.05139 (v1),
   https://arxiv.org/abs/2406.05139. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.SpecialFunctions.Sqrt
public import Mathlib.LinearAlgebra.Matrix.Trace
public import Papers.arxiv_2406_05139.Defs
public import TauCeti.Analysis.InnerProductSpace.SecondFundamentalForm

import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.FDeriv.Symmetric
import Mathlib.Analysis.InnerProductSpace.Calculus
import TauCeti.Analysis.Calculus.SecondDerivative

/-!
# Fundamental Forms and Ganchev–Milousheva Invariants of Betchov–Da Rios Soliton Surfaces

This module formalizes under standard Lean axioms the immersion geometry, first and second
fundamental forms, normal-projection coefficients, and Ganchev–Milousheva curvature invariants of
a Betchov–Da Rios soliton surface in $\mathbb{R}^4$ with respect to the extended Darboux frame
field of the second kind (`ED²`-frame), corresponding to the first part of Section 3 of
Ahmet Kazan and Mustafa Altın, arXiv:2406.05139v1:

1. **Immersion, tangent plane, and normal plane bridges**: Fréchet derivative formulas
   $d\Omega_p(e_0) = T(p)$ and $d\Omega_p(e_1) = \kappa_n(p)^2 \tau_g^1(p) D(p)$, injectivity of
   $d\Omega_p$, tangent span $\mathrm{im}(d\Omega_p) = \mathrm{span}\{T(p), D(p)\}$, and normal
   span $(\mathrm{im}(d\Omega_p))^\perp = \mathrm{span}\{E(p), N(p)\}$.
2. **First fundamental form and positive area element**: metric coefficients $g_{11}, g_{12},
   g_{21}, g_{22}$ and positive area element
   $\mathcal{W} = \sqrt{g_{11} g_{22} - g_{12}^2} = \kappa_n^2 |\tau_g^1| > 0$.
3. **Second partial derivatives and `TauCeti.secondFundamentalForm` bridge**: explicit expansion
   of $\Omega_{vv}$, normal-projection coefficients $c_{ij}^k$, and canonical identification with
   `TauCeti.secondFundamentalForm ℝ S.Ω p` on coordinate basis vectors.
4. **Ganchev–Milousheva invariants**: determinants $\Delta_1, \Delta_2, \Delta_3$, invariant
   second-fundamental-form coefficients $l_{11}, l_{12}, l_{22}$, Weingarten-type matrix $\gamma$,
   and the curvature invariants $k = \det(\gamma)$ and $h = -\tfrac{1}{2}\mathrm{tr}(\gamma)$.

## Main declarations

* `Papers.arxiv_2406_05139.partialVV`.
* `Papers.arxiv_2406_05139.BetchovDaRiosED2Surface.fderiv_omega_apply`,
  `injective_fderiv_omega`, `range_fderiv_omega`, `orthogonal_range_fderiv_omega`.
* `Papers.arxiv_2406_05139.BetchovDaRiosED2Surface.g11`, `g12`, `g21`, `g22`, `areaElement`,
  `areaElement_eq`, `areaElement_pos`, `areaElement_eq_of_tg1_pos`.
* `Papers.arxiv_2406_05139.BetchovDaRiosED2Surface.partialVV_omega`, `c11_1`, `c11_2`, `c12_1`,
  `c12_2`, `c22_1`, `c22_2`, `secondFundamentalForm_coordE0_coordE0`,
  `secondFundamentalForm_coordE0_coordE1`, `secondFundamentalForm_coordE1_coordE1`.
* `Papers.arxiv_2406_05139.BetchovDaRiosED2Surface.delta1`, `delta2`, `delta3`, `l11`, `l12`,
  `l22`, `ganchevGamma`, `ganchevK`, `ganchevH`, `ganchevK_eq`, `ganchevH_eq`,
  `ganchevH_eq_of_tg1_pos`.

## Source correspondence

* Section 3 (lines 602–1051 of `arXiv:2406.05139v1`): Eq. `(3.1)` (`g11_eq`, `g12_eq`, `g21_eq`,
  `g22_eq`); Eq. `(3.2)` (`areaElement_eq`, `areaElement_eq_of_tg1_pos`); Eqs. `(3.3)`–`(3.5)`
  (`secondFundamentalForm_coordE0_coordE0`, `secondFundamentalForm_coordE0_coordE1`,
  `secondFundamentalForm_coordE1_coordE1`, `partialVV_omega`, `c11_1_eq`..`c22_2_eq`);
  Eqs. `(3.6)`–`(3.8)` (`delta1_eq`..`delta3_eq`, `l11_eq`..`l22_eq`, `ganchevGamma`);
  Theorem 2, Eqs. `(3.9)`–`(3.10)` (`ganchevK_eq`, `ganchevH_eq`, `ganchevH_eq_of_tg1_pos`).

## Formalization Notes

* In Eq. `(3.2)` (`\mathcal{W} = \sqrt{g_{11} g_{22} - g_{12}^2}`), the positive square root
  equals $\kappa_n^2 |\tau_g^1|$ (`areaElement_eq`), which coincides with $\kappa_n^2 \tau_g^1$
  precisely when $\tau_g^1 > 0$ (`areaElement_eq_of_tg1_pos`). Consequently, `l11`, `l12`, `l22`,
  `ganchevGamma`, and `ganchevH` carry $|\tau_g^1|$ in general (`ganchevH_eq`) and specialize to
  Eq. `(3.10)` when $\tau_g^1 > 0$ (`ganchevH_eq_of_tg1_pos`), whereas `ganchevK` (`(3.9)`) holds
  unconditionally for all $\tau_g^1 \ne 0$ because $\mathcal{W}^2 = (\kappa_n^2 \tau_g^1)^2$.
  See `README.md#formalization-notes`.
-/

public section

open Matrix WithLp
open scoped ContDiff Matrix Real RealInnerProductSpace Topology

noncomputable section
namespace Papers.arxiv_2406_05139

/-- Second iterated `v`-partial derivative `∂²f/∂v²`. -/
def partialVV {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    (f : EuclideanSpace ℝ (Fin 2) → F) (p : EuclideanSpace ℝ (Fin 2)) : F :=
  partialV (partialV f) p

/-- Defining identity for `partialVV`. -/
theorem partialVV_def {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    (f : EuclideanSpace ℝ (Fin 2) → F) (p : EuclideanSpace ℝ (Fin 2)) :
    partialVV f p = partialV (partialV f) p := by rfl

namespace BetchovDaRiosED2Surface

private lemma diffAt_of_smooth {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] {f : E → F} {U : Set E} (hU : IsOpen U)
    (hf : ContDiffOn ℝ ∞ f U) {p : E} (hp : p ∈ U) : DifferentiableAt ℝ f p :=
  (hf.contDiffAt (hU.mem_nhds hp)).differentiableAt (by simp)

private lemma contDiffAt2_of_smooth {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    {f : EuclideanSpace ℝ (Fin 2) → F} {U : Set (EuclideanSpace ℝ (Fin 2))} (hU : IsOpen U)
    (hf : ContDiffOn ℝ ∞ f U) {p : EuclideanSpace ℝ (Fin 2)} (hp : p ∈ U) :
    ContDiffAt ℝ 2 f p := (hf.contDiffAt (hU.mem_nhds hp)).of_le (by norm_num)

private lemma coord_decomp (v : EuclideanSpace ℝ (Fin 2)) :
    v = v 0 • coordE0 + v 1 • coordE1 := by
  ext i; fin_cases i <;> simp [coordE0_def, coordE1_def]

/-! ### 1. Immersion, Tangent Plane, and Normal Plane Bridges -/

section ImmersionAndPlanes
variable (S : BetchovDaRiosED2Surface) {p : EuclideanSpace ℝ (Fin 2)}

/-- Non-vanishing of the $v$-curve speed factor $\kappa_n(p)^2 \tau_g^1(p)$ on `domain`. -/
theorem kn_sq_mul_tg1_ne_zero (hp : p ∈ S.domain) : S.kn p ^ 2 * S.tg1 p ≠ 0 :=
  mul_ne_zero (pow_ne_zero 2 (S.kn_ne_zero hp)) (S.tg1_ne_zero hp)

/-- Action of the Fréchet derivative $d\Omega_p$ on coordinate basis vectors and arbitrary
parameter vectors, and immersion injectivity on `domain`. -/
theorem fderiv_omega_coordE0 (hp : p ∈ S.domain) : fderiv ℝ S.Ω p coordE0 = S.T p := by
  rw [coordE0_def, ← partialU_eq_fderiv (diffAt_of_smooth S.isOpen_domain S.contDiffOn_omega hp),
    ← S.T_def]
theorem fderiv_omega_coordE1 (hp : p ∈ S.domain) :
    fderiv ℝ S.Ω p coordE1 = (S.kn p ^ 2 * S.tg1 p) • S.D p := by
  rw [coordE1_def, ← partialV_eq_fderiv (diffAt_of_smooth S.isOpen_domain S.contDiffOn_omega hp),
    S.partialV_omega hp]
theorem fderiv_omega_apply (hp : p ∈ S.domain) (v : EuclideanSpace ℝ (Fin 2)) :
    fderiv ℝ S.Ω p v = v 0 • S.T p + (v 1 * (S.kn p ^ 2 * S.tg1 p)) • S.D p := by
  conv_lhs => rw [coord_decomp v]
  rw [map_add, map_smul, map_smul, S.fderiv_omega_coordE0 hp, S.fderiv_omega_coordE1 hp,
    smul_smul]
theorem injective_fderiv_omega (hp : p ∈ S.domain) : Function.Injective (fderiv ℝ S.Ω p) := by
  intro v w hvw; rw [S.fderiv_omega_apply hp v, S.fderiv_omega_apply hp w] at hvw
  have hTT : ⟪S.T p, S.T p⟫ = 1 := by rw [real_inner_self_eq_norm_sq, S.unit_T' hp, one_pow]
  have hDD : ⟪S.D p, S.D p⟫ = 1 := by rw [real_inner_self_eq_norm_sq, S.unit_D' hp, one_pow]
  have hDT : ⟪S.D p, S.T p⟫ = 0 := by rw [real_inner_comm]; exact S.orth_TD'
  have hv0 : v 0 = w 0 := by
    have h0 := congrArg (fun z ↦ ⟪z, S.T p⟫) hvw
    simpa only [inner_add_left, real_inner_smul_left, hTT, hDT, mul_one, mul_zero, add_zero]
      using h0
  have hv1 : v 1 = w 1 := by
    have h1 := congrArg (fun z ↦ ⟪z, S.D p⟫) hvw
    simp only [inner_add_left, real_inner_smul_left, S.orth_TD', hDD, mul_zero, zero_add,
      mul_one] at h1
    exact mul_right_cancel₀ (S.kn_sq_mul_tg1_ne_zero hp) h1
  ext i; fin_cases i
  · exact hv0
  · exact hv1

/-- Tangent-plane membership of $T(p), D(p)$ and normal-plane membership of $E(p), N(p)$. -/
theorem mem_range_fderiv_omega_T (hp : p ∈ S.domain) : S.T p ∈ (fderiv ℝ S.Ω p).range :=
  ⟨coordE0, S.fderiv_omega_coordE0 hp⟩
theorem mem_range_fderiv_omega_D (hp : p ∈ S.domain) : S.D p ∈ (fderiv ℝ S.Ω p).range :=
  ⟨(S.kn p ^ 2 * S.tg1 p)⁻¹ • coordE1, by
    rw [ContinuousLinearMap.coe_coe, map_smul, S.fderiv_omega_coordE1 hp,
      inv_smul_smul₀ (S.kn_sq_mul_tg1_ne_zero hp)]⟩
theorem mem_orthogonal_E (hp : p ∈ S.domain) : S.E p ∈ (fderiv ℝ S.Ω p).rangeᗮ := by
  rw [Submodule.mem_orthogonal']; rintro _ ⟨v, rfl⟩
  have hET : ⟪S.E p, S.T p⟫ = 0 := by rw [real_inner_comm]; exact S.orth_TE hp
  rw [ContinuousLinearMap.coe_coe, S.fderiv_omega_apply hp v, inner_add_right,
    real_inner_smul_right, real_inner_smul_right, hET, S.orth_ED']; ring
theorem mem_orthogonal_N (hp : p ∈ S.domain) : S.N p ∈ (fderiv ℝ S.Ω p).rangeᗮ := by
  rw [Submodule.mem_orthogonal']; rintro _ ⟨v, rfl⟩
  have hNT : ⟪S.N p, S.T p⟫ = 0 := by rw [real_inner_comm]; exact S.orth_TN' hp
  rw [ContinuousLinearMap.coe_coe, S.fderiv_omega_apply hp v, inner_add_right,
    real_inner_smul_right, real_inner_smul_right, hNT, S.orth_ND']; ring

/-- The tangent plane $\mathrm{im}(d\Omega_p)$ is spanned by $\{T(p), D(p)\}$. -/
theorem range_fderiv_omega (hp : p ∈ S.domain) :
    (fderiv ℝ S.Ω p).range = Submodule.span ℝ {S.T p, S.D p} := by
  refine le_antisymm ?_ (Submodule.span_le.mpr ?_)
  · rintro _ ⟨v, rfl⟩; rw [ContinuousLinearMap.coe_coe, S.fderiv_omega_apply hp v]
    exact Submodule.add_mem _
      (Submodule.smul_mem _ _ (Submodule.subset_span (Set.mem_insert _ _)))
      (Submodule.smul_mem _ _ (Submodule.subset_span (Set.mem_insert_of_mem _ rfl)))
  · rintro x (rfl | rfl)
    · exact S.mem_range_fderiv_omega_T hp
    · exact S.mem_range_fderiv_omega_D hp

/-- Orthonormal expansion of any normal vector $w \in (\mathrm{im}(d\Omega_p))^\perp$ along
$(E(p), N(p))$. -/
theorem eq_inner_E_N_of_mem_orthogonal (hp : p ∈ S.domain) {w : EuclideanSpace ℝ (Fin 4)}
    (hw : w ∈ (fderiv ℝ S.Ω p).rangeᗮ) :
    w = ⟪w, S.E p⟫ • S.E p + ⟪w, S.N p⟫ • S.N p := by
  have hwT : ⟪w, S.T p⟫ = 0 :=
    (Submodule.mem_orthogonal' _ w).mp hw (S.T p) (S.mem_range_fderiv_omega_T hp)
  have hwD : ⟪w, S.D p⟫ = 0 :=
    (Submodule.mem_orthogonal' _ w).mp hw (S.D p) (S.mem_range_fderiv_omega_D hp)
  have hexp := eq_sum_orthonormal_four (S.unit_T' hp) (S.unit_E hp) (S.unit_D' hp) (S.unit_N' hp)
    (S.orth_TE hp) S.orth_TD' (S.orth_TN' hp) S.orth_ED' (S.orth_EN hp)
    (by rw [real_inner_comm]; exact S.orth_ND') w
  simpa only [hwT, hwD, zero_smul, zero_add, add_zero] using hexp

/-- The normal plane $(\mathrm{im}(d\Omega_p))^\perp$ is spanned by $\{E(p), N(p)\}$. -/
theorem orthogonal_range_fderiv_omega (hp : p ∈ S.domain) :
    (fderiv ℝ S.Ω p).rangeᗮ = Submodule.span ℝ {S.E p, S.N p} := by
  refine le_antisymm ?_ (Submodule.span_le.mpr ?_)
  · intro w hw; rw [S.eq_inner_E_N_of_mem_orthogonal hp hw]
    exact Submodule.add_mem _
      (Submodule.smul_mem _ _ (Submodule.subset_span (Set.mem_insert _ _)))
      (Submodule.smul_mem _ _ (Submodule.subset_span (Set.mem_insert_of_mem _ rfl)))
  · rintro x (rfl | rfl)
    · exact S.mem_orthogonal_E hp
    · exact S.mem_orthogonal_N hp

end ImmersionAndPlanes

/-! ### 2. First Fundamental Form and Area Element -/

section FirstFundamentalForm
variable (S : BetchovDaRiosED2Surface)

/-- First-fundamental-form coefficient $g_{11} = \langle \Omega_u, \Omega_u \rangle$. -/
def g11 (p : EuclideanSpace ℝ (Fin 2)) : ℝ := ⟪partialU S.Ω p, partialU S.Ω p⟫
/-- First-fundamental-form coefficient $g_{12} = \langle \Omega_u, \Omega_v \rangle$. -/
def g12 (p : EuclideanSpace ℝ (Fin 2)) : ℝ := ⟪partialU S.Ω p, partialV S.Ω p⟫
/-- First-fundamental-form coefficient $g_{21} = \langle \Omega_v, \Omega_u \rangle$. -/
def g21 (p : EuclideanSpace ℝ (Fin 2)) : ℝ := ⟪partialV S.Ω p, partialU S.Ω p⟫
/-- First-fundamental-form coefficient $g_{22} = \langle \Omega_v, \Omega_v \rangle$. -/
def g22 (p : EuclideanSpace ℝ (Fin 2)) : ℝ := ⟪partialV S.Ω p, partialV S.Ω p⟫
/-- Positive area element $\mathcal{W} = \sqrt{g_{11} g_{22} - g_{12}^2}$ of the surface. -/
def areaElement (p : EuclideanSpace ℝ (Fin 2)) : ℝ := √(S.g11 p * S.g22 p - S.g12 p ^ 2)

section MetricDefs
variable (p : EuclideanSpace ℝ (Fin 2))
theorem g11_def : S.g11 p = ⟪partialU S.Ω p, partialU S.Ω p⟫ := by rfl
theorem g12_def : S.g12 p = ⟪partialU S.Ω p, partialV S.Ω p⟫ := by rfl
theorem g21_def : S.g21 p = ⟪partialV S.Ω p, partialU S.Ω p⟫ := by rfl
theorem g22_def : S.g22 p = ⟪partialV S.Ω p, partialV S.Ω p⟫ := by rfl
theorem areaElement_def : S.areaElement p = √(S.g11 p * S.g22 p - S.g12 p ^ 2) := by rfl
theorem g12_eq_g21 : S.g12 p = S.g21 p := real_inner_comm _ _
end MetricDefs

variable {p : EuclideanSpace ℝ (Fin 2)}

/-- Evaluations of the first fundamental form and positive area element on `domain`. -/
theorem g11_eq (hp : p ∈ S.domain) : S.g11 p = 1 := by
  rw [g11_def, real_inner_self_eq_norm_sq, S.unit_T p hp, one_pow]
theorem g12_eq (hp : p ∈ S.domain) : S.g12 p = 0 := by
  rw [g12_def, S.partialU_omega, S.partialV_omega hp, real_inner_smul_right, S.orth_TD', mul_zero]
theorem g21_eq (hp : p ∈ S.domain) : S.g21 p = 0 := by rw [← S.g12_eq_g21, S.g12_eq hp]
theorem g22_eq (hp : p ∈ S.domain) : S.g22 p = S.kn p ^ 4 * S.tg1 p ^ 2 := by
  rw [g22_def, S.partialV_omega hp, real_inner_smul_left, real_inner_smul_right,
    real_inner_self_eq_norm_sq, S.unit_D' hp, one_pow, mul_one]; ring
theorem metric_det_eq (hp : p ∈ S.domain) :
    S.g11 p * S.g22 p - S.g12 p ^ 2 = (S.kn p ^ 2 * S.tg1 p) ^ 2 := by
  rw [S.g11_eq hp, S.g12_eq hp, S.g22_eq hp]; ring
theorem areaElement_eq (hp : p ∈ S.domain) : S.areaElement p = S.kn p ^ 2 * |S.tg1 p| := by
  rw [areaElement_def, S.metric_det_eq hp, Real.sqrt_sq_eq_abs, abs_mul,
    abs_of_nonneg (sq_nonneg (S.kn p))]
theorem areaElement_pos (hp : p ∈ S.domain) : 0 < S.areaElement p := by
  rw [S.areaElement_eq hp]
  exact mul_pos (sq_pos_of_ne_zero (S.kn_ne_zero hp)) (abs_pos.mpr (S.tg1_ne_zero hp))
theorem areaElement_ne_zero (hp : p ∈ S.domain) : S.areaElement p ≠ 0 :=
  (S.areaElement_pos hp).ne'
theorem areaElement_sq (hp : p ∈ S.domain) :
    S.areaElement p ^ 2 = (S.kn p ^ 2 * S.tg1 p) ^ 2 := by
  rw [S.areaElement_eq hp, mul_pow, sq_abs]; ring
theorem areaElement_eq_of_tg1_pos (hp : p ∈ S.domain) (htg : 0 < S.tg1 p) :
    S.areaElement p = S.kn p ^ 2 * S.tg1 p := by rw [S.areaElement_eq hp, abs_of_pos htg]

end FirstFundamentalForm

/-! ### 3. Second Partial Derivatives and `TauCeti.secondFundamentalForm` Bridge -/

section SecondFundamentalFormBridge
variable (S : BetchovDaRiosED2Surface)

/-- Normal-projection coefficient $c_{11}^1 = \langle \Omega_{uu}, E \rangle$. -/
def c11_1 (p : EuclideanSpace ℝ (Fin 2)) : ℝ := ⟪partialUU S.Ω p, S.E p⟫
/-- Normal-projection coefficient $c_{11}^2 = \langle \Omega_{uu}, N \rangle$. -/
def c11_2 (p : EuclideanSpace ℝ (Fin 2)) : ℝ := ⟪partialUU S.Ω p, S.N p⟫
/-- Normal-projection coefficient $c_{12}^1 = \langle \Omega_{uv}, E \rangle$. -/
def c12_1 (p : EuclideanSpace ℝ (Fin 2)) : ℝ := ⟪partialV (partialU S.Ω) p, S.E p⟫
/-- Normal-projection coefficient $c_{12}^2 = \langle \Omega_{uv}, N \rangle$. -/
def c12_2 (p : EuclideanSpace ℝ (Fin 2)) : ℝ := ⟪partialV (partialU S.Ω) p, S.N p⟫
/-- Normal-projection coefficient $c_{22}^1 = \langle \Omega_{vv}, E \rangle$. -/
def c22_1 (p : EuclideanSpace ℝ (Fin 2)) : ℝ := ⟪partialV (partialV S.Ω) p, S.E p⟫
/-- Normal-projection coefficient $c_{22}^2 = \langle \Omega_{vv}, N \rangle$. -/
def c22_2 (p : EuclideanSpace ℝ (Fin 2)) : ℝ := ⟪partialV (partialV S.Ω) p, S.N p⟫

section CoeffCDefs
variable (p : EuclideanSpace ℝ (Fin 2))
theorem c11_1_def : S.c11_1 p = ⟪partialUU S.Ω p, S.E p⟫ := by rfl
theorem c11_2_def : S.c11_2 p = ⟪partialUU S.Ω p, S.N p⟫ := by rfl
theorem c12_1_def : S.c12_1 p = ⟪partialV (partialU S.Ω) p, S.E p⟫ := by rfl
theorem c12_2_def : S.c12_2 p = ⟪partialV (partialU S.Ω) p, S.N p⟫ := by rfl
theorem c22_1_def : S.c22_1 p = ⟪partialV (partialV S.Ω) p, S.E p⟫ := by rfl
theorem c22_2_def : S.c22_2 p = ⟪partialV (partialV S.Ω) p, S.N p⟫ := by rfl
end CoeffCDefs

variable {p : EuclideanSpace ℝ (Fin 2)}

/-- Decomposition of $\Omega_{vv}$ along `(T, E, D, N)` in terms of connection coefficients
$a_{13}, a_{23}, a_{34}$. -/
theorem partialVV_omega_frame (hp : p ∈ S.domain) :
    partialVV S.Ω p = (-S.kn p ^ 2 * S.tg1 p * S.a13 p) • S.T p +
      (-S.kn p ^ 2 * S.tg1 p * S.a23 p) • S.E p +
      partialV (fun q ↦ S.kn q ^ 2 * S.tg1 q) p • S.D p +
      (S.kn p ^ 2 * S.tg1 p * S.a34 p) • S.N p := by
  have dkn := diffAt_of_smooth S.isOpen_domain S.contDiffOn_kn hp
  have dtg := diffAt_of_smooth S.isOpen_domain S.contDiffOn_tg1 hp
  have dD := diffAt_of_smooth S.isOpen_domain S.contDiffOn_D hp
  rw [partialVV_def, partialV_congr_on S.isOpen_domain hp (fun _ hq ↦ S.partialV_omega hq),
    partialV_smul ((dkn.fun_pow 2).fun_mul dtg) dD, S.partialV_D hp]
  simp only [smul_add, smul_sub, neg_smul, smul_neg, smul_smul, neg_mul]; abel

/-- Full curvature-jet expansion of the second $v$-partial derivative $\Omega_{vv}$ along
`(T, E, D, N)` on `domain`. -/
theorem partialVV_omega (hp : p ∈ S.domain) :
    partialVV S.Ω p =
      (-S.kn p ^ 3 * S.tg1 p *
          (S.kn p * partialU S.tg1 p + 2 * S.tg1 p * partialU S.kn p)) • S.T p +
        (S.kn p ^ 2 * S.tg1 p * (-3 * S.kn p * S.kg2 p * partialU S.kg2 p -
          S.kg2 p ^ 2 / S.tg1 p *
            (3 * S.kn p * partialU S.tg1 p + 5 * S.tg1 p * partialU S.kn p) +
          2 * partialUUU S.kn p + 1 / (S.kn p ^ 2 * S.tg1 p) *
            (S.kn p ^ 5 * partialU S.tg1 p + 2 * S.kn p ^ 4 * S.tg1 p * partialU S.kn p -
              2 * S.tg1 p * partialU S.kn p ^ 3 + 2 * S.kn p * partialU S.kn p *
                (partialU S.kn p * partialU S.tg1 p + 2 * S.tg1 p * partialUU S.kn p) +
              S.kn p ^ 3 * partialUUU S.tg1 p + S.kn p ^ 2 *
                (5 * partialU S.kn p * partialUU S.tg1 p +
                  6 * partialU S.tg1 p * partialUU S.kn p)))) • S.E p +
        (S.kn p * (S.kn p * partialV S.tg1 p + 2 * S.tg1 p * partialV S.kn p)) • S.D p +
        (S.kn p ^ 2 * S.tg1 p * (S.kn p * S.tg1 p * S.kg2 p ^ 2 -
          4 * partialU S.kn p * partialU S.tg1 p - S.kn p * partialUU S.tg1 p -
          2 * S.tg1 p / S.kn p * (partialU S.kn p ^ 2 + S.kn p * partialUU S.kn p))) • S.N p := by
  have hkn0 := S.kn_ne_zero hp; have htg0 := S.tg1_ne_zero hp
  have dkn := diffAt_of_smooth S.isOpen_domain S.contDiffOn_kn hp
  have dtg := diffAt_of_smooth S.isOpen_domain S.contDiffOn_tg1 hp
  have hd_prod : partialV (fun q ↦ S.kn q ^ 2 * S.tg1 q) p =
      S.kn p * (S.kn p * partialV S.tg1 p + 2 * S.tg1 p * partialV S.kn p) := by
    rw [partialV_mul (dkn.fun_pow 2) dtg, partialV_pow dkn 2]; norm_num; ring
  have hT_c : -S.kn p ^ 2 * S.tg1 p * S.a13 p =
      -S.kn p ^ 3 * S.tg1 p * (S.kn p * partialU S.tg1 p + 2 * S.tg1 p * partialU S.kn p) := by
    rw [S.a13_def]; ring
  have hE_c : -S.kn p ^ 2 * S.tg1 p * S.a23 p = S.kn p ^ 2 * S.tg1 p *
      (-3 * S.kn p * S.kg2 p * partialU S.kg2 p - S.kg2 p ^ 2 / S.tg1 p *
        (3 * S.kn p * partialU S.tg1 p + 5 * S.tg1 p * partialU S.kn p) + 2 * partialUUU S.kn p +
        1 / (S.kn p ^ 2 * S.tg1 p) * (S.kn p ^ 5 * partialU S.tg1 p +
          2 * S.kn p ^ 4 * S.tg1 p * partialU S.kn p - 2 * S.tg1 p * partialU S.kn p ^ 3 +
          2 * S.kn p * partialU S.kn p *
            (partialU S.kn p * partialU S.tg1 p + 2 * S.tg1 p * partialUU S.kn p) +
          S.kn p ^ 3 * partialUUU S.tg1 p + S.kn p ^ 2 *
            (5 * partialU S.kn p * partialUU S.tg1 p +
              6 * partialU S.tg1 p * partialUU S.kn p))) := by
    rw [S.a23_def, S.a23Num_def]; field_simp [hkn0, htg0]; ring
  have hN_c : S.kn p ^ 2 * S.tg1 p * S.a34 p = S.kn p ^ 2 * S.tg1 p *
      (S.kn p * S.tg1 p * S.kg2 p ^ 2 - 4 * partialU S.kn p * partialU S.tg1 p -
        S.kn p * partialUU S.tg1 p -
        2 * S.tg1 p / S.kn p * (partialU S.kn p ^ 2 + S.kn p * partialUU S.kn p)) := by
    rw [S.a34_def]; field_simp [hkn0]
  rw [S.partialVV_omega_frame hp, hT_c, hE_c, hd_prod, hN_c]

private lemma fderiv_fderiv_omega_coords (hp : p ∈ S.domain) :
    fderiv ℝ (fderiv ℝ S.Ω) p coordE0 coordE0 = partialUU S.Ω p ∧
    fderiv ℝ (fderiv ℝ S.Ω) p coordE0 coordE1 = partialV (partialU S.Ω) p ∧
    fderiv ℝ (fderiv ℝ S.Ω) p coordE1 coordE1 = partialV (partialV S.Ω) p := by
  have hf2 := contDiffAt2_of_smooth S.isOpen_domain S.contDiffOn_omega hp
  have h_evU : partialU S.Ω =ᶠ[𝓝 p] fun q ↦ fderiv ℝ S.Ω q coordE0 := by
    filter_upwards [S.isOpen_domain.mem_nhds hp] with q hq; rw [coordE0_def]
    exact partialU_eq_fderiv (diffAt_of_smooth S.isOpen_domain S.contDiffOn_omega hq)
  have h_evV : partialV S.Ω =ᶠ[𝓝 p] fun q ↦ fderiv ℝ S.Ω q coordE1 := by
    filter_upwards [S.isOpen_domain.mem_nhds hp] with q hq; rw [coordE1_def]
    exact partialV_eq_fderiv (diffAt_of_smooth S.isOpen_domain S.contDiffOn_omega hq)
  have hdU : HasFDerivAt (partialU S.Ω) ((fderiv ℝ (fderiv ℝ S.Ω) p).flip coordE0) p :=
    (hf2.hasFDerivAt_fderiv_apply le_rfl coordE0).congr_of_eventuallyEq h_evU
  have hdV : HasFDerivAt (partialV S.Ω) ((fderiv ℝ (fderiv ℝ S.Ω) p).flip coordE1) p :=
    (hf2.hasFDerivAt_fderiv_apply le_rfl coordE1).congr_of_eventuallyEq h_evV
  refine ⟨?_, ?_, ?_⟩
  · rw [partialUU_def, partialU_eq_fderiv hdU.differentiableAt, ← coordE0_def, hdU.fderiv]; rfl
  · rw [partialV_eq_fderiv hdU.differentiableAt, ← coordE1_def, hdU.fderiv]
    exact (hf2.isSymmSndFDerivAt (by simp)).eq coordE0 coordE1
  · rw [partialV_eq_fderiv hdV.differentiableAt, ← coordE1_def, hdV.fderiv]; rfl

/-- Normal-frame expansion, symmetry, and coordinate-basis bridges for
`TauCeti.secondFundamentalForm ℝ S.Ω p`. -/
theorem secondFundamentalForm_eq_inner_E_N (hp : p ∈ S.domain)
    (v w : EuclideanSpace ℝ (Fin 2)) :
    TauCeti.secondFundamentalForm ℝ S.Ω p v w =
      ⟪TauCeti.secondFundamentalForm ℝ S.Ω p v w, S.E p⟫ • S.E p +
        ⟪TauCeti.secondFundamentalForm ℝ S.Ω p v w, S.N p⟫ • S.N p :=
  S.eq_inner_E_N_of_mem_orthogonal hp
    (TauCeti.secondFundamentalForm_apply_mem_orthogonal S.Ω p v w)
theorem secondFundamentalForm_symm (hp : p ∈ S.domain) (v w : EuclideanSpace ℝ (Fin 2)) :
    TauCeti.secondFundamentalForm ℝ S.Ω p v w = TauCeti.secondFundamentalForm ℝ S.Ω p w v :=
  (contDiffAt2_of_smooth S.isOpen_domain S.contDiffOn_omega hp).secondFundamentalForm_apply_comm
    v w

private lemma sff_pair_E (hp : p ∈ S.domain) (v w : EuclideanSpace ℝ (Fin 2)) :
    ⟪TauCeti.secondFundamentalForm ℝ S.Ω p v w, S.E p⟫ =
      ⟪fderiv ℝ (fderiv ℝ S.Ω) p v w, S.E p⟫ := by
  rw [real_inner_comm, TauCeti.inner_secondFundamentalForm_apply_of_mem_orthogonal
    (S.mem_orthogonal_E hp), real_inner_comm]
private lemma sff_pair_N (hp : p ∈ S.domain) (v w : EuclideanSpace ℝ (Fin 2)) :
    ⟪TauCeti.secondFundamentalForm ℝ S.Ω p v w, S.N p⟫ =
      ⟪fderiv ℝ (fderiv ℝ S.Ω) p v w, S.N p⟫ := by
  rw [real_inner_comm, TauCeti.inner_secondFundamentalForm_apply_of_mem_orthogonal
    (S.mem_orthogonal_N hp), real_inner_comm]

theorem secondFundamentalForm_coordE0_coordE0 (hp : p ∈ S.domain) :
    TauCeti.secondFundamentalForm ℝ S.Ω p coordE0 coordE0 =
      S.c11_1 p • S.E p + S.c11_2 p • S.N p := by
  have ⟨h00, _, _⟩ := S.fderiv_fderiv_omega_coords hp
  rw [S.secondFundamentalForm_eq_inner_E_N hp, S.sff_pair_E hp, S.sff_pair_N hp, h00,
    ← S.c11_1_def, ← S.c11_2_def]
theorem secondFundamentalForm_coordE0_coordE1 (hp : p ∈ S.domain) :
    TauCeti.secondFundamentalForm ℝ S.Ω p coordE0 coordE1 =
      S.c12_1 p • S.E p + S.c12_2 p • S.N p := by
  have ⟨_, h01, _⟩ := S.fderiv_fderiv_omega_coords hp
  rw [S.secondFundamentalForm_eq_inner_E_N hp, S.sff_pair_E hp, S.sff_pair_N hp, h01,
    ← S.c12_1_def, ← S.c12_2_def]
theorem secondFundamentalForm_coordE1_coordE0 (hp : p ∈ S.domain) :
    TauCeti.secondFundamentalForm ℝ S.Ω p coordE1 coordE0 =
      S.c12_1 p • S.E p + S.c12_2 p • S.N p := by
  rw [S.secondFundamentalForm_symm hp, S.secondFundamentalForm_coordE0_coordE1 hp]
theorem secondFundamentalForm_coordE1_coordE1 (hp : p ∈ S.domain) :
    TauCeti.secondFundamentalForm ℝ S.Ω p coordE1 coordE1 =
      S.c22_1 p • S.E p + S.c22_2 p • S.N p := by
  have ⟨_, _, h11⟩ := S.fderiv_fderiv_omega_coords hp
  rw [S.secondFundamentalForm_eq_inner_E_N hp, S.sff_pair_E hp, S.sff_pair_N hp, h11,
    ← S.c22_1_def, ← S.c22_2_def]

/-- Explicit evaluations of the normal-projection coefficients $c_{ij}^k$ on `domain`. -/
theorem c11_1_eq (hp : p ∈ S.domain) : S.c11_1 p = 0 := by
  rw [c11_1_def, S.partialUU_omega hp, real_inner_smul_left, real_inner_comm, S.orth_EN hp,
    mul_zero]
theorem c11_2_eq (hp : p ∈ S.domain) : S.c11_2 p = S.kn p := by
  rw [c11_2_def, S.partialUU_omega hp, real_inner_smul_left, real_inner_self_eq_norm_sq,
    S.unit_N' hp, one_pow, mul_one]
theorem c12_1_eq_a12 (hp : p ∈ S.domain) : S.c12_1 p = S.a12 p := by
  have hEE : ⟪S.E p, S.E p⟫ = 1 := by rw [real_inner_self_eq_norm_sq, S.unit_E hp, one_pow]
  have hDE : ⟪S.D p, S.E p⟫ = 0 := by rw [real_inner_comm]; exact S.orth_ED'
  have hNE : ⟪S.N p, S.E p⟫ = 0 := by rw [real_inner_comm]; exact S.orth_EN hp
  rw [c12_1_def, ← S.T_eq, S.partialV_T hp]
  simp only [inner_add_left, real_inner_smul_left, hEE, hDE, hNE]; ring
theorem c12_1_eq (hp : p ∈ S.domain) : S.c12_1 p = -S.kn p ^ 2 * S.tg1 p * S.kg2 p := by
  rw [S.c12_1_eq_a12 hp, S.a12_def]
theorem c12_2_eq (hp : p ∈ S.domain) : S.c12_2 p = 0 := by
  have hNN : ⟪S.N p, S.N p⟫ = 1 := by rw [real_inner_self_eq_norm_sq, S.unit_N' hp, one_pow]
  have hDN : ⟪S.D p, S.N p⟫ = 0 := by rw [real_inner_comm]; exact S.orth_ND'
  rw [c12_2_def, ← S.T_eq, S.partialV_T hp]
  simp only [inner_add_left, real_inner_smul_left, S.orth_EN hp, hDN, hNN, S.a14_apply]; ring
theorem c22_1_eq_a23 (hp : p ∈ S.domain) :
    S.c22_1 p = -S.kn p ^ 2 * S.tg1 p * S.a23 p := by
  have hEE : ⟪S.E p, S.E p⟫ = 1 := by rw [real_inner_self_eq_norm_sq, S.unit_E hp, one_pow]
  have hDE : ⟪S.D p, S.E p⟫ = 0 := by rw [real_inner_comm]; exact S.orth_ED'
  have hNE : ⟪S.N p, S.E p⟫ = 0 := by rw [real_inner_comm]; exact S.orth_EN hp
  rw [c22_1_def, ← partialVV_def, S.partialVV_omega_frame hp]
  simp only [inner_add_left, real_inner_smul_left, S.orth_TE hp, hEE, hDE, hNE]; ring
theorem c22_1_eq_a23Num (hp : p ∈ S.domain) : S.c22_1 p = S.a23Num p := by
  have h := S.a23_mul_tg1_kn_sq hp; rw [S.c22_1_eq_a23 hp]; linarith
theorem c22_1_eq (hp : p ∈ S.domain) :
    S.c22_1 p = S.kn p ^ 2 * S.tg1 p * (-3 * S.kn p * S.kg2 p * partialU S.kg2 p -
      S.kg2 p ^ 2 / S.tg1 p * (3 * S.kn p * partialU S.tg1 p + 5 * S.tg1 p * partialU S.kn p) +
      2 * partialUUU S.kn p + 1 / (S.kn p ^ 2 * S.tg1 p) *
        (S.kn p ^ 5 * partialU S.tg1 p + 2 * S.kn p ^ 4 * S.tg1 p * partialU S.kn p -
          2 * S.tg1 p * partialU S.kn p ^ 3 + 2 * S.kn p * partialU S.kn p *
            (partialU S.kn p * partialU S.tg1 p + 2 * S.tg1 p * partialUU S.kn p) +
          S.kn p ^ 2 * (5 * partialU S.kn p * partialUU S.tg1 p +
            6 * partialU S.tg1 p * partialUU S.kn p) + S.kn p ^ 3 * partialUUU S.tg1 p)) := by
  rw [S.c22_1_eq_a23Num hp, S.a23Num_def]; field_simp [S.kn_ne_zero hp, S.tg1_ne_zero hp]; ring
theorem c22_2_eq_a34 (hp : p ∈ S.domain) :
    S.c22_2 p = S.kn p ^ 2 * S.tg1 p * S.a34 p := by
  have hNN : ⟪S.N p, S.N p⟫ = 1 := by rw [real_inner_self_eq_norm_sq, S.unit_N' hp, one_pow]
  have hDN : ⟪S.D p, S.N p⟫ = 0 := by rw [real_inner_comm]; exact S.orth_ND'
  rw [c22_2_def, ← partialVV_def, S.partialVV_omega_frame hp]
  simp only [inner_add_left, real_inner_smul_left, S.orth_TN' hp, S.orth_EN hp, hDN, hNN]; ring
theorem c22_2_eq (hp : p ∈ S.domain) :
    S.c22_2 p = S.kn p ^ 2 * S.tg1 p *
      (S.kn p * S.tg1 p * S.kg2 p ^ 2 - 4 * partialU S.kn p * partialU S.tg1 p -
        S.kn p * partialUU S.tg1 p -
        2 * S.tg1 p / S.kn p * (partialU S.kn p ^ 2 + S.kn p * partialUU S.kn p)) := by
  rw [S.c22_2_eq_a34 hp, S.a34_def]; field_simp [S.kn_ne_zero hp]

end SecondFundamentalFormBridge

/-! ### 4. Ganchev–Milousheva Invariants -/

section GanchevMilousheva
variable (S : BetchovDaRiosED2Surface)

/-- First $2 \times 2$ normal-coefficient determinant $\Delta_1$. -/
def delta1 (p : EuclideanSpace ℝ (Fin 2)) : ℝ :=
  Matrix.det ![![S.c11_1 p, S.c12_1 p], ![S.c11_2 p, S.c12_2 p]]
/-- Second $2 \times 2$ normal-coefficient determinant $\Delta_2$. -/
def delta2 (p : EuclideanSpace ℝ (Fin 2)) : ℝ :=
  Matrix.det ![![S.c11_1 p, S.c22_1 p], ![S.c11_2 p, S.c22_2 p]]
/-- Third $2 \times 2$ normal-coefficient determinant $\Delta_3$. -/
def delta3 (p : EuclideanSpace ℝ (Fin 2)) : ℝ :=
  Matrix.det ![![S.c12_1 p, S.c22_1 p], ![S.c12_2 p, S.c22_2 p]]

/-- Ganchev–Milousheva second-fundamental-form coefficient $l_{11} = 2 \Delta_1 / \mathcal{W}$. -/
def l11 (p : EuclideanSpace ℝ (Fin 2)) : ℝ := 2 * S.delta1 p / S.areaElement p
/-- Ganchev–Milousheva second-fundamental-form coefficient $l_{12} = \Delta_2 / \mathcal{W}$. -/
def l12 (p : EuclideanSpace ℝ (Fin 2)) : ℝ := S.delta2 p / S.areaElement p
/-- Ganchev–Milousheva second-fundamental-form coefficient $l_{22} = 2 \Delta_3 / \mathcal{W}$. -/
def l22 (p : EuclideanSpace ℝ (Fin 2)) : ℝ := 2 * S.delta3 p / S.areaElement p

/-- Ganchev–Milousheva $2 \times 2$ Weingarten-type matrix $\gamma = [\gamma_i^j]$ of the surface.
-/
def ganchevGamma (p : EuclideanSpace ℝ (Fin 2)) : Matrix (Fin 2) (Fin 2) ℝ :=
  ![![(S.g12 p * S.l12 p - S.g22 p * S.l11 p) / (S.g11 p * S.g22 p - S.g12 p ^ 2),
      (S.g12 p * S.l11 p - S.g11 p * S.l12 p) / (S.g11 p * S.g22 p - S.g12 p ^ 2)],
    ![(S.g12 p * S.l22 p - S.g22 p * S.l12 p) / (S.g11 p * S.g22 p - S.g12 p ^ 2),
      (S.g12 p * S.l12 p - S.g11 p * S.l22 p) / (S.g11 p * S.g22 p - S.g12 p ^ 2)]]

/-- First Ganchev–Milousheva curvature invariant $k = \det(\gamma)$. -/
def ganchevK (p : EuclideanSpace ℝ (Fin 2)) : ℝ := (S.ganchevGamma p).det
/-- Second Ganchev–Milousheva curvature invariant $h = -\tfrac{1}{2} \mathrm{tr}(\gamma)$. -/
def ganchevH (p : EuclideanSpace ℝ (Fin 2)) : ℝ := -(1 / 2 : ℝ) * (S.ganchevGamma p).trace

section GanchevDefs
variable (p : EuclideanSpace ℝ (Fin 2))
theorem delta1_def :
    S.delta1 p = Matrix.det ![![S.c11_1 p, S.c12_1 p], ![S.c11_2 p, S.c12_2 p]] := by rfl
theorem delta2_def :
    S.delta2 p = Matrix.det ![![S.c11_1 p, S.c22_1 p], ![S.c11_2 p, S.c22_2 p]] := by rfl
theorem delta3_def :
    S.delta3 p = Matrix.det ![![S.c12_1 p, S.c22_1 p], ![S.c12_2 p, S.c22_2 p]] := by rfl
theorem l11_def : S.l11 p = 2 * S.delta1 p / S.areaElement p := by rfl
theorem l12_def : S.l12 p = S.delta2 p / S.areaElement p := by rfl
theorem l22_def : S.l22 p = 2 * S.delta3 p / S.areaElement p := by rfl
theorem ganchevGamma_def : S.ganchevGamma p =
    ![![(S.g12 p * S.l12 p - S.g22 p * S.l11 p) / (S.g11 p * S.g22 p - S.g12 p ^ 2),
        (S.g12 p * S.l11 p - S.g11 p * S.l12 p) / (S.g11 p * S.g22 p - S.g12 p ^ 2)],
      ![(S.g12 p * S.l22 p - S.g22 p * S.l12 p) / (S.g11 p * S.g22 p - S.g12 p ^ 2),
        (S.g12 p * S.l12 p - S.g11 p * S.l22 p) / (S.g11 p * S.g22 p - S.g12 p ^ 2)]] := by rfl
@[simp, grind =] theorem ganchevGamma_zero_zero : S.ganchevGamma p 0 0 =
    (S.g12 p * S.l12 p - S.g22 p * S.l11 p) / (S.g11 p * S.g22 p - S.g12 p ^ 2) := by rfl
@[simp, grind =] theorem ganchevGamma_zero_one : S.ganchevGamma p 0 1 =
    (S.g12 p * S.l11 p - S.g11 p * S.l12 p) / (S.g11 p * S.g22 p - S.g12 p ^ 2) := by rfl
@[simp, grind =] theorem ganchevGamma_one_zero : S.ganchevGamma p 1 0 =
    (S.g12 p * S.l22 p - S.g22 p * S.l12 p) / (S.g11 p * S.g22 p - S.g12 p ^ 2) := by rfl
@[simp, grind =] theorem ganchevGamma_one_one : S.ganchevGamma p 1 1 =
    (S.g12 p * S.l12 p - S.g11 p * S.l22 p) / (S.g11 p * S.g22 p - S.g12 p ^ 2) := by rfl
theorem ganchevK_def : S.ganchevK p = (S.ganchevGamma p).det := by rfl
theorem ganchevH_def : S.ganchevH p = -(1 / 2 : ℝ) * (S.ganchevGamma p).trace := by rfl
end GanchevDefs

variable {p : EuclideanSpace ℝ (Fin 2)}

private lemma det2_pair (a b c d : ℝ) : Matrix.det ![![a, b], ![c, d]] = a * d - b * c :=
  Matrix.det_fin_two (Matrix.of ![![a, b], ![c, d]])

/-- Evaluations of the determinants $\Delta_1, \Delta_2, \Delta_3$ on `domain`. -/
theorem delta1_eq (hp : p ∈ S.domain) : S.delta1 p = S.kn p ^ 3 * S.tg1 p * S.kg2 p := by
  rw [delta1_def, det2_pair, S.c11_1_eq hp, S.c11_2_eq hp, S.c12_1_eq hp, S.c12_2_eq hp]; ring
theorem delta2_eq_a23 (hp : p ∈ S.domain) : S.delta2 p = S.kn p ^ 3 * S.tg1 p * S.a23 p := by
  rw [delta2_def, det2_pair, S.c11_1_eq hp, S.c11_2_eq hp, S.c22_1_eq_a23 hp]; ring
theorem delta2_eq_a23Num (hp : p ∈ S.domain) : S.delta2 p = -S.kn p * S.a23Num p := by
  rw [delta2_def, det2_pair, S.c11_1_eq hp, S.c11_2_eq hp, S.c22_1_eq_a23Num hp]; ring
theorem delta2_eq (hp : p ∈ S.domain) :
    S.delta2 p = -S.kn p * (-3 * S.kn p ^ 3 * S.tg1 p * S.kg2 p * partialU S.kg2 p +
      S.kn p ^ 5 * partialU S.tg1 p + 2 * S.kn p ^ 4 * S.tg1 p * partialU S.kn p -
      2 * S.tg1 p * partialU S.kn p ^ 3 - (S.kn p * S.kg2 p) ^ 2 *
        (3 * S.kn p * partialU S.tg1 p + 5 * S.tg1 p * partialU S.kn p) +
      2 * S.kn p * partialU S.kn p *
        (partialU S.kn p * partialU S.tg1 p + 2 * S.tg1 p * partialUU S.kn p) +
      S.kn p ^ 3 * partialUUU S.tg1 p + S.kn p ^ 2 * (5 * partialU S.kn p * partialUU S.tg1 p +
        6 * partialU S.tg1 p * partialUU S.kn p + 2 * S.tg1 p * partialUUU S.kn p)) := by
  rw [S.delta2_eq_a23Num hp, S.a23Num_def]
theorem delta3_eq_a34 (hp : p ∈ S.domain) :
    S.delta3 p = -S.kn p ^ 4 * S.tg1 p ^ 2 * S.kg2 p * S.a34 p := by
  rw [delta3_def, det2_pair, S.c12_1_eq hp, S.c12_2_eq hp, S.c22_2_eq_a34 hp]; ring
theorem delta3_eq (hp : p ∈ S.domain) :
    S.delta3 p = S.kn p ^ 3 * S.tg1 p ^ 2 * S.kg2 p *
      (-S.kn p ^ 2 * S.tg1 p * S.kg2 p ^ 2 + 2 * S.tg1 p * partialU S.kn p ^ 2 +
        S.kn p ^ 2 * partialUU S.tg1 p +
        2 * S.kn p * (2 * partialU S.kn p * partialU S.tg1 p + S.tg1 p * partialUU S.kn p)) := by
  calc S.delta3 p
    _ = -S.kn p ^ 3 * S.tg1 p ^ 2 * S.kg2 p * (S.a34 p * S.kn p) := by
        rw [S.delta3_eq_a34 hp]; ring
    _ = _ := by rw [S.a34_mul_kn hp]; ring

/-- Evaluations and positive-torsion specializations of $l_{11}, l_{12}, l_{22}$ on `domain`. -/
theorem l11_eq (hp : p ∈ S.domain) :
    S.l11 p = 2 * S.kn p * S.tg1 p * S.kg2 p / |S.tg1 p| := by
  have htg_abs : |S.tg1 p| ≠ 0 := abs_ne_zero.mpr (S.tg1_ne_zero hp)
  rw [l11_def, S.delta1_eq hp, S.areaElement_eq hp]; field_simp [S.kn_ne_zero hp, htg_abs]
theorem l11_eq_of_tg1_pos (hp : p ∈ S.domain) (htg : 0 < S.tg1 p) :
    S.l11 p = 2 * S.kn p * S.kg2 p := by
  rw [S.l11_eq hp, abs_of_pos htg]; field_simp [S.tg1_ne_zero hp]
theorem l12_eq_a23 (hp : p ∈ S.domain) :
    S.l12 p = S.kn p * S.tg1 p * S.a23 p / |S.tg1 p| := by
  have htg_abs : |S.tg1 p| ≠ 0 := abs_ne_zero.mpr (S.tg1_ne_zero hp)
  rw [l12_def, S.delta2_eq_a23 hp, S.areaElement_eq hp]; field_simp [S.kn_ne_zero hp, htg_abs]
theorem l12_eq (hp : p ∈ S.domain) :
    S.l12 p = -1 / (S.kn p * |S.tg1 p|) *
      (-3 * S.kn p ^ 3 * S.tg1 p * S.kg2 p * partialU S.kg2 p +
        S.kn p ^ 5 * partialU S.tg1 p + 2 * S.kn p ^ 4 * S.tg1 p * partialU S.kn p -
        2 * S.tg1 p * partialU S.kn p ^ 3 - (S.kn p * S.kg2 p) ^ 2 *
          (3 * S.kn p * partialU S.tg1 p + 5 * S.tg1 p * partialU S.kn p) +
        2 * S.kn p * partialU S.kn p *
          (partialU S.kn p * partialU S.tg1 p + 2 * S.tg1 p * partialUU S.kn p) +
        S.kn p ^ 3 * partialUUU S.tg1 p + S.kn p ^ 2 * (5 * partialU S.kn p * partialUU S.tg1 p +
          6 * partialU S.tg1 p * partialUU S.kn p + 2 * S.tg1 p * partialUUU S.kn p)) := by
  have htg_abs : |S.tg1 p| ≠ 0 := abs_ne_zero.mpr (S.tg1_ne_zero hp)
  rw [l12_def, S.delta2_eq hp, S.areaElement_eq hp]; field_simp [S.kn_ne_zero hp, htg_abs]
theorem l12_eq_of_tg1_pos (hp : p ∈ S.domain) (htg : 0 < S.tg1 p) :
    S.l12 p = -1 / (S.kn p * S.tg1 p) * (-3 * S.kn p ^ 3 * S.tg1 p * S.kg2 p * partialU S.kg2 p +
      S.kn p ^ 5 * partialU S.tg1 p + 2 * S.kn p ^ 4 * S.tg1 p * partialU S.kn p -
      2 * S.tg1 p * partialU S.kn p ^ 3 - (S.kn p * S.kg2 p) ^ 2 *
        (3 * S.kn p * partialU S.tg1 p + 5 * S.tg1 p * partialU S.kn p) +
      2 * S.kn p * partialU S.kn p *
        (partialU S.kn p * partialU S.tg1 p + 2 * S.tg1 p * partialUU S.kn p) +
      S.kn p ^ 3 * partialUUU S.tg1 p + S.kn p ^ 2 * (5 * partialU S.kn p * partialUU S.tg1 p +
        6 * partialU S.tg1 p * partialUU S.kn p + 2 * S.tg1 p * partialUUU S.kn p)) := by
  rw [S.l12_eq hp, abs_of_pos htg]
theorem l22_eq_a34 (hp : p ∈ S.domain) :
    S.l22 p = -2 * S.kn p ^ 2 * |S.tg1 p| * S.kg2 p * S.a34 p := by
  have htg_abs : |S.tg1 p| ≠ 0 := abs_ne_zero.mpr (S.tg1_ne_zero hp)
  rw [l22_def, S.delta3_eq_a34 hp, (sq_abs (S.tg1 p)).symm, S.areaElement_eq hp]
  field_simp [S.kn_ne_zero hp, htg_abs]
theorem l22_eq (hp : p ∈ S.domain) :
    S.l22 p = 2 * S.kn p * |S.tg1 p| * S.kg2 p *
      (-S.kn p ^ 2 * S.tg1 p * S.kg2 p ^ 2 + 2 * S.tg1 p * partialU S.kn p ^ 2 +
        S.kn p ^ 2 * partialUU S.tg1 p +
        2 * S.kn p * (2 * partialU S.kn p * partialU S.tg1 p + S.tg1 p * partialUU S.kn p)) := by
  calc S.l22 p
    _ = -2 * S.kn p * |S.tg1 p| * S.kg2 p * (S.a34 p * S.kn p) := by
        rw [S.l22_eq_a34 hp]; ring
    _ = _ := by rw [S.a34_mul_kn hp]; ring
theorem l22_eq_of_tg1_pos (hp : p ∈ S.domain) (htg : 0 < S.tg1 p) :
    S.l22 p = 2 * S.kn p * S.tg1 p * S.kg2 p *
      (-S.kn p ^ 2 * S.tg1 p * S.kg2 p ^ 2 + 2 * S.tg1 p * partialU S.kn p ^ 2 +
        S.kn p ^ 2 * partialUU S.tg1 p +
        2 * S.kn p * (2 * partialU S.kn p * partialU S.tg1 p + S.tg1 p * partialUU S.kn p)) := by
  rw [S.l22_eq hp, abs_of_pos htg]

/-- Evaluations and positive-torsion specializations of the matrix entries $\gamma_i^j$ on
`domain`. -/
theorem ganchevGamma_zero_zero_eq (hp : p ∈ S.domain) :
    S.ganchevGamma p 0 0 = -2 * S.kn p * S.tg1 p * S.kg2 p / |S.tg1 p| := by
  have htg_abs : |S.tg1 p| ≠ 0 := abs_ne_zero.mpr (S.tg1_ne_zero hp)
  rw [ganchevGamma_zero_zero, S.g11_eq hp, S.g12_eq hp, S.g22_eq hp, S.l11_eq hp]
  field_simp [S.kn_ne_zero hp, S.tg1_ne_zero hp, htg_abs]; ring
theorem ganchevGamma_zero_zero_eq_of_tg1_pos (hp : p ∈ S.domain) (htg : 0 < S.tg1 p) :
    S.ganchevGamma p 0 0 = -2 * S.kn p * S.kg2 p := by
  rw [S.ganchevGamma_zero_zero_eq hp, abs_of_pos htg]; field_simp [S.tg1_ne_zero hp]
theorem ganchevGamma_zero_one_eq (hp : p ∈ S.domain) :
    S.ganchevGamma p 0 1 = S.a23Num p / (S.kn p ^ 5 * S.tg1 p ^ 2 * |S.tg1 p|) := by
  have htg_abs : |S.tg1 p| ≠ 0 := abs_ne_zero.mpr (S.tg1_ne_zero hp)
  rw [ganchevGamma_zero_one, S.g11_eq hp, S.g12_eq hp, S.g22_eq hp, S.l12_def,
    S.delta2_eq_a23Num hp, S.areaElement_eq hp]
  field_simp [S.kn_ne_zero hp, S.tg1_ne_zero hp, htg_abs]; ring
theorem ganchevGamma_zero_one_eq_of_tg1_pos (hp : p ∈ S.domain) (htg : 0 < S.tg1 p) :
    S.ganchevGamma p 0 1 = 1 / (S.kn p ^ 5 * S.tg1 p ^ 3) *
      (-3 * S.kn p ^ 3 * S.tg1 p * S.kg2 p * partialU S.kg2 p +
        S.kn p ^ 5 * partialU S.tg1 p + 2 * S.kn p ^ 4 * S.tg1 p * partialU S.kn p -
        2 * S.tg1 p * partialU S.kn p ^ 3 - (S.kn p * S.kg2 p) ^ 2 *
          (3 * S.kn p * partialU S.tg1 p + 5 * S.tg1 p * partialU S.kn p) +
        2 * S.kn p * partialU S.kn p *
          (partialU S.kn p * partialU S.tg1 p + 2 * S.tg1 p * partialUU S.kn p) +
        S.kn p ^ 3 * partialUUU S.tg1 p + S.kn p ^ 2 * (5 * partialU S.kn p * partialUU S.tg1 p +
          6 * partialU S.tg1 p * partialUU S.kn p + 2 * S.tg1 p * partialUUU S.kn p)) := by
  rw [S.ganchevGamma_zero_one_eq hp, abs_of_pos htg, S.a23Num_def]
  field_simp [S.kn_ne_zero hp, S.tg1_ne_zero hp]
theorem ganchevGamma_one_zero_eq (hp : p ∈ S.domain) :
    S.ganchevGamma p 1 0 = S.a23Num p / (S.kn p * |S.tg1 p|) := by
  have htg_abs : |S.tg1 p| ≠ 0 := abs_ne_zero.mpr (S.tg1_ne_zero hp)
  rw [ganchevGamma_one_zero, S.g11_eq hp, S.g12_eq hp, S.g22_eq hp, S.l12_def,
    S.delta2_eq_a23Num hp, S.areaElement_eq hp]
  field_simp [S.kn_ne_zero hp, S.tg1_ne_zero hp, htg_abs]; ring
theorem ganchevGamma_one_zero_eq_of_tg1_pos (hp : p ∈ S.domain) (htg : 0 < S.tg1 p) :
    S.ganchevGamma p 1 0 = 1 / (S.kn p * S.tg1 p) *
      (-3 * S.kn p ^ 3 * S.tg1 p * S.kg2 p * partialU S.kg2 p +
        S.kn p ^ 5 * partialU S.tg1 p + 2 * S.kn p ^ 4 * S.tg1 p * partialU S.kn p -
        2 * S.tg1 p * partialU S.kn p ^ 3 - (S.kn p * S.kg2 p) ^ 2 *
          (3 * S.kn p * partialU S.tg1 p + 5 * S.tg1 p * partialU S.kn p) +
        2 * S.kn p * partialU S.kn p *
          (partialU S.kn p * partialU S.tg1 p + 2 * S.tg1 p * partialUU S.kn p) +
        S.kn p ^ 3 * partialUUU S.tg1 p + S.kn p ^ 2 * (5 * partialU S.kn p * partialUU S.tg1 p +
          6 * partialU S.tg1 p * partialUU S.kn p + 2 * S.tg1 p * partialUUU S.kn p)) := by
  rw [S.ganchevGamma_one_zero_eq hp, abs_of_pos htg, S.a23Num_def]
  field_simp [S.kn_ne_zero hp, S.tg1_ne_zero hp]
theorem ganchevGamma_one_one_eq_a34 (hp : p ∈ S.domain) :
    S.ganchevGamma p 1 1 = 2 * S.kg2 p * S.a34 p / (S.kn p ^ 2 * |S.tg1 p|) := by
  have hkn0 := S.kn_ne_zero hp
  have htg_abs : |S.tg1 p| ≠ 0 := abs_ne_zero.mpr (S.tg1_ne_zero hp)
  rw [ganchevGamma_one_one, S.metric_det_eq hp, S.g12_eq hp, S.g11_eq hp, S.l22_eq_a34 hp,
    mul_pow, (sq_abs (S.tg1 p)).symm]
  field_simp [hkn0, htg_abs]; ring
theorem ganchevGamma_one_one_eq (hp : p ∈ S.domain) :
    S.ganchevGamma p 1 1 = -2 * S.kg2 p / (S.kn p ^ 3 * |S.tg1 p|) *
      (-S.kn p ^ 2 * S.tg1 p * S.kg2 p ^ 2 + 2 * S.tg1 p * partialU S.kn p ^ 2 +
        S.kn p ^ 2 * partialUU S.tg1 p +
        2 * S.kn p * (2 * partialU S.kn p * partialU S.tg1 p + S.tg1 p * partialUU S.kn p)) := by
  have hkn0 := S.kn_ne_zero hp
  have htg_abs : |S.tg1 p| ≠ 0 := abs_ne_zero.mpr (S.tg1_ne_zero hp)
  have h := S.a34_mul_kn hp
  rw [S.ganchevGamma_one_one_eq_a34 hp]; field_simp [hkn0, htg_abs]
  linear_combination S.kg2 p * h
theorem ganchevGamma_one_one_eq_of_tg1_pos (hp : p ∈ S.domain) (htg : 0 < S.tg1 p) :
    S.ganchevGamma p 1 1 = -2 * S.kg2 p / (S.kn p ^ 3 * S.tg1 p) *
      (-S.kn p ^ 2 * S.tg1 p * S.kg2 p ^ 2 + 2 * S.tg1 p * partialU S.kn p ^ 2 +
        S.kn p ^ 2 * partialUU S.tg1 p +
        2 * S.kn p * (2 * partialU S.kn p * partialU S.tg1 p + S.tg1 p * partialUU S.kn p)) := by
  rw [S.ganchevGamma_one_one_eq hp, abs_of_pos htg]

/-- Compact connection-coefficient formula for the first Ganchev–Milousheva invariant $k(p)$ on
`domain`, holding unconditionally for all $\tau_g^1(p) \ne 0$. -/
theorem ganchevK_eq_a23_a34 (hp : p ∈ S.domain) :
    S.ganchevK p = -(4 * S.a34 p * S.kn p * S.tg1 p * S.kg2 p ^ 2 + S.a23 p ^ 2) /
      (S.kn p * S.tg1 p) ^ 2 := by
  have hkn0 := S.kn_ne_zero hp; have htg0 := S.tg1_ne_zero hp
  have htg_abs : |S.tg1 p| ≠ 0 := abs_ne_zero.mpr htg0
  have ha23 : S.a23Num p = -S.a23 p * (S.tg1 p * S.kn p ^ 2) := by
    linarith [S.a23_mul_tg1_kn_sq hp]
  rw [ganchevK_def, Matrix.det_fin_two, S.ganchevGamma_zero_zero_eq hp,
    S.ganchevGamma_zero_one_eq hp, S.ganchevGamma_one_zero_eq hp,
    S.ganchevGamma_one_one_eq_a34 hp]
  field_simp [hkn0, htg0, htg_abs]; rw [sq_abs, ha23]; ring

/-- Full curvature-jet formula for the first Ganchev–Milousheva invariant $k(p)$ on `domain`,
holding unconditionally for all $\tau_g^1(p) \ne 0$. -/
theorem ganchevK_eq (hp : p ∈ S.domain) :
    S.ganchevK p = -1 / (S.kn p ^ 6 * S.tg1 p ^ 4) *
      (6 * S.kn p ^ 5 * S.tg1 p * S.kg2 p ^ 3 * partialU S.kg2 p *
          (3 * S.kn p * partialU S.tg1 p + 5 * S.tg1 p * partialU S.kn p) +
        (S.kn p * S.kg2 p) ^ 4 * (4 * S.kn p ^ 2 * S.tg1 p ^ 4 +
          9 * (S.kn p * partialU S.tg1 p) ^ 2 +
          30 * S.kn p * S.tg1 p * partialU S.kn p * partialU S.tg1 p +
          25 * (S.tg1 p * partialU S.kn p) ^ 2) -
        6 * S.kn p ^ 3 * S.tg1 p * S.kg2 p * partialU S.kg2 p *
          (S.kn p ^ 5 * partialU S.tg1 p + 2 * S.kn p ^ 4 * S.tg1 p * partialU S.kn p -
            2 * S.tg1 p * partialU S.kn p ^ 3 + 2 * S.kn p * partialU S.kn p *
              (partialU S.kn p * partialU S.tg1 p + 2 * S.tg1 p * partialUU S.kn p) +
            S.kn p ^ 3 * partialUUU S.tg1 p + S.kn p ^ 2 *
              (5 * partialU S.kn p * partialUU S.tg1 p +
                6 * partialU S.tg1 p * partialUU S.kn p + 2 * S.tg1 p * partialUUU S.kn p)) +
        (S.kn p ^ 5 * partialU S.tg1 p + 2 * S.kn p ^ 4 * S.tg1 p * partialU S.kn p -
          2 * S.tg1 p * partialU S.kn p ^ 3 + 2 * S.kn p * partialU S.kn p *
            (partialU S.kn p * partialU S.tg1 p + 2 * S.tg1 p * partialUU S.kn p) +
          S.kn p ^ 3 * partialUUU S.tg1 p + S.kn p ^ 2 *
            (5 * partialU S.kn p * partialUU S.tg1 p +
              6 * partialU S.tg1 p * partialUU S.kn p + 2 * S.tg1 p * partialUUU S.kn p)) ^ 2 -
        (S.kn p * S.kg2 p) ^ 2 *
          (4 * (S.kn p * S.tg1 p) ^ 3 *
              (4 * partialU S.kn p * partialU S.tg1 p + S.kn p * partialUU S.tg1 p) +
            8 * (S.kn p * S.tg1 p ^ 2) ^ 2 * (partialU S.kn p ^ 2 + S.kn p * partialUU S.kn p) +
            6 * S.kn p ^ 2 * partialU S.tg1 p *
              (S.kn p ^ 4 * partialU S.tg1 p + 2 * partialU S.kn p ^ 2 * partialU S.tg1 p +
                S.kn p ^ 2 * partialUUU S.tg1 p + S.kn p *
                  (5 * partialU S.kn p * partialUU S.tg1 p +
                    6 * partialU S.tg1 p * partialUU S.kn p)) +
            S.tg1 p ^ 2 * (-20 * partialU S.kn p ^ 4 -
              S.kn p ^ 4 * (9 * partialU S.kg2 p ^ 2 - 20 * partialU S.kn p ^ 2) +
              40 * S.kn p * partialU S.kn p ^ 2 * partialUU S.kn p +
              20 * S.kn p ^ 2 * partialU S.kn p * partialUUU S.kn p) +
            2 * S.kn p * S.tg1 p *
              (11 * S.kn p ^ 4 * partialU S.kn p * partialU S.tg1 p +
                4 * partialU S.kn p ^ 3 * partialU S.tg1 p + S.kn p * partialU S.kn p *
                  (25 * partialU S.kn p * partialUU S.tg1 p +
                    42 * partialU S.tg1 p * partialUU S.kn p) +
                S.kn p ^ 2 * (5 * partialU S.kn p * partialUUU S.tg1 p +
                  6 * partialU S.tg1 p * partialUUU S.kn p)))) := by
  rw [S.ganchevK_eq_a23_a34 hp, S.a34_def, S.a23_def, S.a23Num_def]
  field_simp [S.kn_ne_zero hp, S.tg1_ne_zero hp]; ring

/-- Compact, general, and positive-torsion formulas for the second Ganchev–Milousheva invariant
$h(p)$ on `domain`. -/
theorem ganchevH_eq_a34 (hp : p ∈ S.domain) :
    S.ganchevH p =
      (S.kn p ^ 3 * S.tg1 p * S.kg2 p - S.a34 p * S.kg2 p) / (S.kn p ^ 2 * |S.tg1 p|) := by
  have htg_abs : |S.tg1 p| ≠ 0 := abs_ne_zero.mpr (S.tg1_ne_zero hp)
  rw [ganchevH_def, Matrix.trace_fin_two, S.ganchevGamma_zero_zero_eq hp,
    S.ganchevGamma_one_one_eq_a34 hp]
  field_simp [S.kn_ne_zero hp, htg_abs]; ring
theorem ganchevH_eq (hp : p ∈ S.domain) :
    S.ganchevH p = S.kg2 p *
      ((-(S.kn p * S.kg2 p) ^ 2 + S.kn p ^ 4 + 2 * partialU S.kn p ^ 2 +
          2 * S.kn p * partialUU S.kn p) * S.tg1 p +
        (4 * partialU S.kn p * partialU S.tg1 p + S.kn p * partialUU S.tg1 p) * S.kn p) /
      (S.kn p ^ 3 * |S.tg1 p|) := by
  have hkn0 := S.kn_ne_zero hp
  have htg_abs : |S.tg1 p| ≠ 0 := abs_ne_zero.mpr (S.tg1_ne_zero hp)
  have h := S.a34_mul_kn hp
  rw [S.ganchevH_eq_a34 hp]; field_simp [hkn0, htg_abs]
  linear_combination -S.kg2 p * h
theorem ganchevH_eq_of_tg1_pos (hp : p ∈ S.domain) (htg : 0 < S.tg1 p) :
    S.ganchevH p = S.kg2 p *
      ((-(S.kn p * S.kg2 p) ^ 2 + S.kn p ^ 4 + 2 * partialU S.kn p ^ 2 +
          2 * S.kn p * partialUU S.kn p) * S.tg1 p +
        (4 * partialU S.kn p * partialU S.tg1 p + S.kn p * partialUU S.tg1 p) * S.kn p) /
      (S.kn p ^ 3 * S.tg1 p) := by
  rw [S.ganchevH_eq hp, abs_of_pos htg]

end GanchevMilousheva

end BetchovDaRiosED2Surface

end Papers.arxiv_2406_05139

end
