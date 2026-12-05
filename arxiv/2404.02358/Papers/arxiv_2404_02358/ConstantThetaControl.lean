module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Elija Perrier, Christopher S. Jackson,
   "Solving the $KP$ problem with the Global Cartan Decomposition", arXiv:2404.02358 (v1),
   https://arxiv.org/abs/2404.02358v1. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Algebra.Lie.Unitary
public import PaperLib.Analysis.Matrix.SpecialUnitaryExp
public import Papers.arxiv_2404_02358.CartanDecomposition

import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.SpecialFunctions.Sqrt
import TauCeti.Analysis.Matrix.L2OpNorm
import TauCeti.Analysis.Normed.Algebra.Basic

/-!
# Invariant Line Elements, Constant-$\Theta$ Trajectories, and Variational Equations

This module formalizes the general optimal-control theory of `arXiv:2404.02358v1`:

1. **Cartan orthogonality and minimal connection optimality**: orthogonality of `(K, P)` under any
   involution-invariant bilinear form, vanishing cross-terms `B da (adSinh a z) = 0` when
   `[a, da] = 0`, the three-term Pythagorean line-element splitting, unitary trace-form invariance,
   and uniqueness/optimality of the minimal connection `vk = -adCos Θ vc`.
2. **Constant-$\Theta$ control and Jurdjevic geodesic equivalence**: exact equality between the
   constant-$\Theta$ $KAK$ curve and Jurdjevic's geodesic product
   `exp((-t) • Λ) * exp(t • (Λ + P)) * exp(I • Θ₀)`, satisfaction of the time-dependent
   Schrödinger ODE with Hamiltonian in `P`, unitary group containment in `SU(n)` for symmetric
   decompositions of `su(n)`, commutant holonomy evaluation (repaired in general non-abelian `K`
   and collapsed when `[cos ad_Θ Φ, Φ] = 0`), geodesic-frame connection `q⁻¹ dq`, and control
   realization of constant-$\Theta$ costs.
3. **Cartan--Weyl variational equations**: exact partial derivatives of the arc-length Lagrange
   multiplier action, Euler--Lagrange stationarity and gauge-fixing reductions, and `dΘ = 0`
   optimality reduction.
4. **Constant-$\Theta$ Optimality Conjecture**: faithful `Prop` formalization of the paper's
   conjecture (`L334`, `L367`) on symmetric decompositions `(K, P)` of `su(n)` with `[P, P] = K`.

## Main declarations

* `Papers.arxiv_2404_02358.bilinForm_eq_zero_of_isSymmetricDecomposition`
* `Papers.arxiv_2404_02358.bilinForm_adSinh_eq_zero_of_commute`,
  `bilinForm_I_smul_adSin_eq_zero_of_commute`
* `Papers.arxiv_2404_02358.lineElement_pythagoras`, `minimalConnection_optimality`
* `Papers.arxiv_2404_02358.constThetaTurnRate`, `constThetaDriftP`, `constThetaHamGen`,
  `constThetaKAKTraj`, `constThetaJurdjevicTraj`
* `Papers.arxiv_2404_02358.constThetaKAK_eq_jurdjevic`,
  `hasDerivAt_constThetaJurdjevic`, `hasDerivAt_constThetaKAK`,
  `hasDerivAt_geodesicFrame_minimalConnection`, `constThetaTraj_commutant_holonomy`
* `Papers.arxiv_2404_02358.adCos_mem_of_symmetric_su`,
  `I_smul_adSin_mem_of_symmetric_su`, `constThetaTraj_mem_specialUnitary`,
  `constTheta_control_realizes_cost`
* `Papers.arxiv_2404_02358.cwSpeedSq`, `cwLagrangian`,
  `cwLagrangian_hasDerivAt_psiDot`, `cwLagrangian_hasDerivAt_phiDot`,
  `cwLagrangian_hasDerivAt_thetaDot`, `cwLagrangian_hasDerivAt_angle`,
  `cwLagrangian_hasDerivAt_lam`, `constTheta_action_reduction`
* `Papers.arxiv_2404_02358.ConstantThetaOptimalityConjecture`

## Source correspondence

Formalizes Sections 2.2, 2.4, 2.5, 2.6, 2.7, and Appendices A and C of `arXiv:2404.02358v1`
(`main.tex`).
-/

public section

open Complex NormedSpace Topology
open scoped Matrix BigOperators Nat

namespace Papers.arxiv_2404_02358

/-! ### 1. Invariant Bilinear Forms, Line-Element Splitting, and Minimal Connections -/

section InvariantLineElement

/-- Under a symmetric decomposition `(K, P)` with `IsUnit (2 : R)`, any `h.involution`-invariant
bilinear form vanishes between `K` and `P` (`L418`). -/
theorem bilinForm_eq_zero_of_isSymmetricDecomposition {R L : Type*} [CommRing R] [LieRing L]
    [LieAlgebra R L] (h2 : IsUnit (2 : R)) {K : LieSubalgebra R L} {P : Submodule R L}
    (h : LieAlgebra.IsSymmetricDecomposition K P) {B : LinearMap.BilinForm R L}
    (hB : ∀ x y : L, B (h.involution x) (h.involution y) = B x y)
    {x y : L} (hx : x ∈ K) (hy : y ∈ P) : B x y = 0 := by
  have hx' : x ∈ h.involution.toLieHom.fixedSubalgebra := by
    rw [h.fixedSubalgebra_involution h2]; exact hx
  have hy' : y ∈ h.involution.antiFixedSubmodule := by
    rw [h.antiFixedSubmodule_involution h2]; exact hy
  exact LieEquiv.bilinForm_apply_eq_zero_of_mem_fixedSubalgebra_of_mem_antiFixedSubmodule
    h2 hB hx' hy'

/-- Symmetric counterpart of `bilinForm_eq_zero_of_isSymmetricDecomposition` for
`y ∈ P`, `x ∈ K`. -/
theorem bilinForm_eq_zero_of_isSymmetricDecomposition' {R L : Type*} [CommRing R] [LieRing L]
    [LieAlgebra R L] (h2 : IsUnit (2 : R)) {K : LieSubalgebra R L} {P : Submodule R L}
    (h : LieAlgebra.IsSymmetricDecomposition K P) {B : LinearMap.BilinForm R L}
    (hB : ∀ x y : L, B (h.involution x) (h.involution y) = B x y)
    {y x : L} (hy : y ∈ P) (hx : x ∈ K) : B y x = 0 := by
  have hy' : y ∈ h.involution.antiFixedSubmodule := by
    rw [h.antiFixedSubmodule_involution h2]; exact hy
  have hx' : x ∈ h.involution.toLieHom.fixedSubalgebra := by
    rw [h.fixedSubalgebra_involution h2]; exact hx
  exact LieEquiv.bilinForm_apply_eq_zero_of_mem_antiFixedSubmodule_of_mem_fixedSubalgebra
    h2 hB hy' hx'

/-- Any `ad_a`-skew bilinear form vanishes between `da` and `(ad_a)^(n+1)(z)` whenever
`Commute a da` (`L426`). -/
theorem bilinForm_commutator_pow_succ_eq_zero_of_commute {R : Type*} [NormedRing R]
    [NormedAlgebra ℝ R] {B : LinearMap.BilinForm ℝ R} {a da z : R}
    (had : ∀ y w : R, B (a * y - y * a) w = -B y (a * w - w * a))
    (hcomm : Commute a da) (n : ℕ) :
    B da ((TauCeti.Lie.continuousCommutator ℝ a ^ (n + 1)) z) = 0 := by
  rw [pow_succ', mul_apply_eq_comp, TauCeti.Lie.continuousCommutator_apply]
  have hskew : B da (a * ((TauCeti.Lie.continuousCommutator ℝ a ^ n) z) -
      ((TauCeti.Lie.continuousCommutator ℝ a ^ n) z) * a) =
      -B (a * da - da * a) ((TauCeti.Lie.continuousCommutator ℝ a ^ n) z) := by
    rw [had da _, neg_neg]
  rw [hskew, hcomm.eq, sub_self, map_zero, LinearMap.zero_apply, neg_zero]

/-- For a continuous `ad_a`-skew bilinear form `B : R →L[ℝ] R →L[ℝ] ℝ` and commuting `a, da`,
`B da (adSinh a z) = 0` (`L424`, `L1543`). -/
theorem bilinForm_adSinh_eq_zero_of_commute {R : Type*} [NormedRing R] [NormedAlgebra ℝ R]
    [CompleteSpace R] (B : R →L[ℝ] R →L[ℝ] ℝ) {a da z : R}
    (had : ∀ y w : R, B (a * y - y * a) w = -B y (a * w - w * a))
    (hcomm : Commute a da) :
    B da (adSinh a z) = 0 := by
  let BL : LinearMap.BilinForm ℝ R :=
    { toFun := fun x ↦ (B x).toLinearMap
      map_add' := fun x y ↦ by ext w; simp
      map_smul' := fun r x ↦ by ext w; simp }
  have had' : ∀ y w : R, BL (a * y - y * a) w = -BL y (a * w - w * a) := had
  have hs := (adSinh_hasSum a z).map (B da) (B da).continuous
  have hzero : HasSum (fun n : ℕ ↦ (B da) ((((2 * n + 1)! : ℝ)⁻¹) •
      ((TauCeti.Lie.continuousCommutator ℝ a ^ (2 * n + 1)) z))) 0 := by
    refine hasSum_zero.congr_fun fun n ↦ ?_
    rw [map_smul, smul_eq_mul]
    have hpow := bilinForm_commutator_pow_succ_eq_zero_of_commute (B := BL) had' hcomm (2 * n)
      (z := z)
    change _ * B da _ = 0
    rw [show (B da) (((TauCeti.Lie.continuousCommutator ℝ a ^ (2 * n + 1)) z)) =
        BL da (((TauCeti.Lie.continuousCommutator ℝ a ^ (2 * n + 1)) z)) from rfl, hpow,
      mul_zero]
  exact hs.unique hzero

/-- Complex-generator version: if `Commute Θ Θ'` and `B` is `ad_{I • Θ}`-skew, then
`B (I • Θ') (I • adSin Θ z) = 0`. -/
theorem bilinForm_I_smul_adSin_eq_zero_of_commute {R : Type*} [NormedRing R] [NormedAlgebra ℂ R]
    [CompleteSpace R] (B : R →L[ℝ] R →L[ℝ] ℝ) {Θ Θ' z : R}
    (had : ∀ y w : R, B ((I • Θ) * y - y * (I • Θ)) w = -B y ((I • Θ) * w - w * (I • Θ)))
    (hcomm : Commute Θ Θ') :
    B (I • Θ') (I • adSin Θ z) = 0 := by
  rw [I_smul_adSin_eq_adSinh_I_smul]
  exact bilinForm_adSinh_eq_zero_of_commute B had ((hcomm.smul_left I).smul_right I)

/-- Unitary trace bilinear form `traceBilinForm N` is invariant under conjugation by any
`U ∈ Matrix.unitaryGroup N ℂ`. -/
theorem traceBilinForm_conj_unitary {N : Type*} [Fintype N] [DecidableEq N]
    {U : Matrix N N ℂ} (hU : U ∈ Matrix.unitaryGroup N ℂ) (X Y : Matrix N N ℂ) :
    LieAlgebra.Unitary.traceBilinForm N (U * X * Uᴴ) (U * Y * Uᴴ) =
      LieAlgebra.Unitary.traceBilinForm N X Y := by
  have hmul : Uᴴ * U = 1 := by
    simpa [Matrix.star_eq_conjTranspose] using Matrix.mem_unitaryGroup_iff'.mp hU
  rw [LieAlgebra.Unitary.traceBilinForm_apply, LieAlgebra.Unitary.traceBilinForm_apply]
  have hconj : (U * X * Uᴴ)ᴴ * (U * Y * Uᴴ) = U * (Xᴴ * Y) * Uᴴ := by
    simp only [Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose, Matrix.mul_assoc]
    have hassoc : U * (Xᴴ * (Uᴴ * (U * (Y * Uᴴ)))) = U * (Xᴴ * ((Uᴴ * U) * (Y * Uᴴ))) := by
      simp only [Matrix.mul_assoc]
    rw [hassoc, hmul, Matrix.one_mul]
  rw [hconj, Matrix.trace_mul_cycle, hmul, Matrix.one_mul]

/-- Unitary-conjugation invariance with `U⁻¹` (`star U`) form: for `U ∈ unitaryGroup N ℂ`,
`traceBilinForm N (U * X * star U) (U * Y * star U) = traceBilinForm N X Y`. -/
theorem traceBilinForm_conj_unitary_star {N : Type*} [Fintype N] [DecidableEq N]
    {U : Matrix N N ℂ} (hU : U ∈ Matrix.unitaryGroup N ℂ) (X Y : Matrix N N ℂ) :
    LieAlgebra.Unitary.traceBilinForm N (U * X * star U) (U * Y * star U) =
      LieAlgebra.Unitary.traceBilinForm N X Y := by
  simpa [Matrix.star_eq_conjTranspose] using traceBilinForm_conj_unitary hU X Y

/-- **Pythagorean line-element splitting (`L420`, `L424`, `L1543`, `L1824`)**:
for orthogonal `k` vs `da + s` and orthogonal `da` vs `s` under a symmetric bilinear form `B`,
the quadratic form splits into three squares. -/
theorem lineElement_pythagoras {L : Type*} [AddCommMonoid L] [Module ℝ L]
    {B : LinearMap.BilinForm ℝ L} (hsym : B.IsSymm)
    {k da s : L} (hk : B k (da + s) = 0) (hds : B da s = 0) :
    B (k + (da + s)) (k + (da + s)) = B k k + B da da + B s s := by
  have h1 : B (da + s) k = 0 := by rw [hsym.eq, hk]
  have h2 : B s da = 0 := by rw [hsym.eq, hds]
  calc B (k + (da + s)) (k + (da + s))
      = B k k + B k (da + s) + (B (da + s) k + B (da + s) (da + s)) := by
        simp only [map_add, LinearMap.add_apply]; ring
    _ = B k k + B (da + s) (da + s) := by rw [hk, h1, add_zero, zero_add]
    _ = B k k + (B da da + B da s + (B s da + B s s)) := by
        simp only [map_add, LinearMap.add_apply]; ring
    _ = B k k + B da da + B s s := by rw [hds, h2]; ring

/-- **Minimal connection optimality (`L428`, `L1506`, `L1820-L1826`)**:
minimizing the invariant line element over the vertical component `vk ∈ K` yields a unique
global minimum at `vk = -adCosVal`, where the `K`-component vanishes. -/
theorem minimalConnection_optimality {L : Type*} [AddCommGroup L] [Module ℝ L]
    {B : LinearMap.BilinForm ℝ L} (hsym : B.IsSymm) (hpos : B.toQuadraticMap.PosDef)
    (K P : Submodule ℝ L)
    (hKP : ∀ k ∈ K, ∀ p ∈ P, B k p = 0)
    {da s adCosVal : L} (hda : da ∈ P) (hs : s ∈ P) (hds : B da s = 0)
    (had : adCosVal ∈ K) :
    (∀ vk ∈ K, B da da + B s s ≤ B (vk + adCosVal + (da + s)) (vk + adCosVal + (da + s))) ∧
    (∀ vk ∈ K,
      B (vk + adCosVal + (da + s)) (vk + adCosVal + (da + s)) = B da da + B s s ↔
        vk = -adCosVal) := by
  have hsplit : ∀ vk ∈ K,
      B (vk + adCosVal + (da + s)) (vk + adCosVal + (da + s)) =
        B (vk + adCosVal) (vk + adCosVal) + B da da + B s s := by
    intro vk hvk
    exact lineElement_pythagoras hsym (hKP _ (K.add_mem hvk had) _ (P.add_mem hda hs)) hds
  refine ⟨fun vk hvk ↦ ?_, fun vk hvk ↦ ?_⟩
  · rw [hsplit vk hvk]
    have hnn : 0 ≤ B (vk + adCosVal) (vk + adCosVal) := by
      by_cases hz : vk + adCosVal = 0
      · simp [hz]
      · exact (hpos (vk + adCosVal) hz).le
    linarith
  · rw [hsplit vk hvk]
    constructor
    · intro heq
      have h0 : B (vk + adCosVal) (vk + adCosVal) = 0 := by linarith
      have hv0 : vk + adCosVal = 0 := by
        by_contra hne
        exact absurd h0 (hpos (vk + adCosVal) hne).ne'
      exact eq_neg_of_add_eq_zero_left hv0
    · intro hvk_eq
      subst hvk_eq
      simp

end InvariantLineElement

/-! ### 2. Constant-$\Theta$ Trajectories, Jurdjevic Geodesic Equivalence, and Holonomy -/

section ConstantThetaODE

variable {R : Type*} [NormedRing R] [NormedAlgebra ℂ R] [CompleteSpace R]

/-- Constant-$\Theta$ turning rate generator `Λ = T⁻¹ • cos(ad_{Θ₀})(X_K)` (`L867`, `L1753`). -/
noncomputable def constThetaTurnRate (T : ℝ) (Θ₀ X_K : R) : R :=
  T⁻¹ • adCos Θ₀ X_K

/-- Constant-$\Theta$ horizontal drift generator `P = T⁻¹ • (i sin(ad_{Θ₀})(X_K))`
(`L1745`). -/
noncomputable def constThetaDriftP (T : ℝ) (Θ₀ X_K : R) : R :=
  T⁻¹ • (I • adSin Θ₀ X_K)

/-- Time-dependent constant-$\Theta$ Hamiltonian generator `e^{-t Λ} P e^{t Λ}` (`L1745`,
`L1331`). -/
noncomputable def constThetaHamGen (T : ℝ) (Θ₀ X_K : R) (t : ℝ) : R :=
  exp ((-t) • constThetaTurnRate T Θ₀ X_K) * constThetaDriftP T Θ₀ X_K *
    exp (t • constThetaTurnRate T Θ₀ X_K)

/-- Constant-$\Theta$ $KAK$ trajectory `k(t) e^{i Θ₀} c(t)` with minimal connection
`k(t) = e^{-t Λ}` and `c(t) = e^{(t/T) X_K}`. -/
noncomputable def constThetaKAKTraj (T : ℝ) (Θ₀ X_K : R) (t : ℝ) : R :=
  exp ((-t) • constThetaTurnRate T Θ₀ X_K) * exp (I • Θ₀) * exp ((t / T) • X_K)

/-- Jurdjevic geodesic trajectory `e^{-t Λ} e^{t (Λ + P)} U₀` (`L284`, `L1307`). -/
noncomputable def constThetaJurdjevicTraj (T : ℝ) (Θ₀ X_K U₀ : R) (t : ℝ) : R :=
  exp ((-t) • constThetaTurnRate T Θ₀ X_K) *
    exp (t • (constThetaTurnRate T Θ₀ X_K + constThetaDriftP T Θ₀ X_K)) * U₀

omit [CompleteSpace R] in
theorem constThetaTurnRate_def (T : ℝ) (Θ₀ X_K : R) :
    constThetaTurnRate T Θ₀ X_K = T⁻¹ • adCos Θ₀ X_K := by rfl

omit [CompleteSpace R] in
theorem constThetaDriftP_def (T : ℝ) (Θ₀ X_K : R) :
    constThetaDriftP T Θ₀ X_K = T⁻¹ • (I • adSin Θ₀ X_K) := by rfl

omit [CompleteSpace R] in
theorem constThetaHamGen_def (T : ℝ) (Θ₀ X_K : R) (t : ℝ) :
    constThetaHamGen T Θ₀ X_K t =
      exp ((-t) • constThetaTurnRate T Θ₀ X_K) * constThetaDriftP T Θ₀ X_K *
        exp (t • constThetaTurnRate T Θ₀ X_K) := by rfl

omit [CompleteSpace R] in
theorem constThetaKAKTraj_def (T : ℝ) (Θ₀ X_K : R) (t : ℝ) :
    constThetaKAKTraj T Θ₀ X_K t =
      exp ((-t) • constThetaTurnRate T Θ₀ X_K) * exp (I • Θ₀) * exp ((t / T) • X_K) := by rfl

omit [CompleteSpace R] in
theorem constThetaJurdjevicTraj_def (T : ℝ) (Θ₀ X_K U₀ : R) (t : ℝ) :
    constThetaJurdjevicTraj T Θ₀ X_K U₀ t =
      exp ((-t) • constThetaTurnRate T Θ₀ X_K) *
        exp (t • (constThetaTurnRate T Θ₀ X_K + constThetaDriftP T Θ₀ X_K)) * U₀ := by rfl

/-- **Exact $KAK$-to-Jurdjevic geodesic equivalence (`L284`, `L1307`)**:
for every `s : ℝ`, the constant-$\Theta$ $KAK$ curve coincides identically with Jurdjevic's
geodesic product `exp((-s) • Λ) * exp(s • (Λ + P)) * exp(I • Θ₀)`. -/
theorem constThetaKAK_eq_jurdjevic (T : ℝ) (Θ₀ X_K : R) (s : ℝ) :
    constThetaKAKTraj T Θ₀ X_K s =
      constThetaJurdjevicTraj T Θ₀ X_K (exp (I • Θ₀)) s := by
  let _ : NormedAlgebra ℚ R := TauCeti.normedAlgebraRatOfReal
  let eΘ : Rˣ := ⟨exp (I • Θ₀), exp (-(I • Θ₀)),
    by rw [← exp_add_of_commute (Commute.refl (I • Θ₀)).neg_right, add_neg_cancel,
      NormedSpace.exp_zero],
    by rw [← exp_add_of_commute (Commute.refl (I • Θ₀)).neg_left, neg_add_cancel,
      NormedSpace.exp_zero]⟩
  have hconj_arg : (eΘ : R) * ((s / T) • X_K) * ((eΘ⁻¹ : Rˣ) : R) =
      s • (constThetaTurnRate T Θ₀ X_K + constThetaDriftP T Θ₀ X_K) := by
    have heul : exp (I • Θ₀) * X_K * exp (-(I • Θ₀)) = adCos Θ₀ X_K + I • adSin Θ₀ X_K :=
      exp_I_smul_conj Θ₀ X_K
    change exp (I • Θ₀) * ((s / T) • X_K) * exp (-(I • Θ₀)) =
      s • (T⁻¹ • adCos Θ₀ X_K + T⁻¹ • (I • adSin Θ₀ X_K))
    rw [mul_smul_comm, smul_mul_assoc, heul]
    simp only [smul_add, smul_smul, div_eq_mul_inv]
  have hconj := exp_units_conj eΘ ((s / T) • X_K)
  rw [hconj_arg] at hconj
  have hmul : exp ((s / T) • X_K) =
      ((eΘ⁻¹ : Rˣ) : R) *
        exp (s • (constThetaTurnRate T Θ₀ X_K + constThetaDriftP T Θ₀ X_K)) *
        (eΘ : R) := by
    calc exp ((s / T) • X_K)
        = (((eΘ⁻¹ : Rˣ) : R) * (eΘ : R)) * exp ((s / T) • X_K) *
            (((eΘ⁻¹ : Rˣ) : R) * (eΘ : R)) := by
          rw [Units.inv_mul, one_mul, mul_one]
      _ = ((eΘ⁻¹ : Rˣ) : R) *
            ((eΘ : R) * exp ((s / T) • X_K) * ((eΘ⁻¹ : Rˣ) : R)) * (eΘ : R) := by
          simp only [mul_assoc]
      _ = ((eΘ⁻¹ : Rˣ) : R) *
            exp (s • (constThetaTurnRate T Θ₀ X_K + constThetaDriftP T Θ₀ X_K)) * (eΘ : R) := by
          rw [← hconj]
  rw [constThetaKAKTraj_def, constThetaJurdjevicTraj_def, hmul]
  change exp ((-s) • constThetaTurnRate T Θ₀ X_K) * (eΘ : R) *
      (((eΘ⁻¹ : Rˣ) : R) *
        exp (s • (constThetaTurnRate T Θ₀ X_K + constThetaDriftP T Θ₀ X_K)) * (eΘ : R)) =
    exp ((-s) • constThetaTurnRate T Θ₀ X_K) *
      exp (s • (constThetaTurnRate T Θ₀ X_K + constThetaDriftP T Θ₀ X_K)) * (eΘ : R)
  calc exp ((-s) • constThetaTurnRate T Θ₀ X_K) * (eΘ : R) *
        (((eΘ⁻¹ : Rˣ) : R) *
          exp (s • (constThetaTurnRate T Θ₀ X_K + constThetaDriftP T Θ₀ X_K)) * (eΘ : R))
      = exp ((-s) • constThetaTurnRate T Θ₀ X_K) * ((eΘ : R) * ((eΘ⁻¹ : Rˣ) : R)) *
          exp (s • (constThetaTurnRate T Θ₀ X_K + constThetaDriftP T Θ₀ X_K)) * (eΘ : R) := by
        simp only [mul_assoc]
    _ = exp ((-s) • constThetaTurnRate T Θ₀ X_K) *
          exp (s • (constThetaTurnRate T Θ₀ X_K + constThetaDriftP T Θ₀ X_K)) * (eΘ : R) := by
        rw [Units.mul_inv, mul_one]

/-- **Schrödinger ODE for Jurdjevic's geodesic trajectory (`L283`, `L1331`, `L1745`)**:
`dU/dt = constThetaHamGen T Θ₀ X_K t * U(t)`. -/
theorem hasDerivAt_constThetaJurdjevic (T : ℝ) (Θ₀ X_K U₀ : R) (t : ℝ) :
    HasDerivAt (constThetaJurdjevicTraj T Θ₀ X_K U₀)
      (constThetaHamGen T Θ₀ X_K t * constThetaJurdjevicTraj T Θ₀ X_K U₀ t) t := by
  let _ : NormedAlgebra ℚ R := TauCeti.normedAlgebraRatOfReal
  let Λ := constThetaTurnRate T Θ₀ X_K
  let P := constThetaDriftP T Θ₀ X_K
  have hfun : constThetaJurdjevicTraj T Θ₀ X_K U₀ =
      fun s : ℝ ↦ exp ((-s) • Λ) * exp (s • (Λ + P)) * U₀ :=
    funext fun s ↦ rfl
  have h1 : HasDerivAt (fun s : ℝ ↦ exp ((-s) • Λ)) (exp ((-t) • Λ) * (-Λ)) t := by
    refine hasDerivAt_exp_of_commute ?_ ?_
    · simpa using ((hasDerivAt_id t).neg).smul_const Λ
    · exact (Commute.refl Λ).smul_left (-t) |>.neg_right
  have h2 : HasDerivAt (fun s : ℝ ↦ exp (s • (Λ + P)))
      (exp (t • (Λ + P)) * (Λ + P)) t := by
    refine hasDerivAt_exp_of_commute ?_ ?_
    · simpa using (hasDerivAt_id t).smul_const (Λ + P)
    · exact (Commute.refl (Λ + P)).smul_left t
  have hprod : HasDerivAt (constThetaJurdjevicTraj T Θ₀ X_K U₀)
      (((exp ((-t) • Λ) * (-Λ)) * exp (t • (Λ + P)) +
        exp ((-t) • Λ) * (exp (t • (Λ + P)) * (Λ + P))) * U₀) t := by
    rw [hfun]
    exact (h1.mul h2).mul_const U₀
  refine hprod.congr_deriv (Eq.symm ?_)
  have hcomm2 : exp (t • (Λ + P)) * (Λ + P) = (Λ + P) * exp (t • (Λ + P)) :=
    ((Commute.refl (Λ + P)).smul_left t).exp_left.eq
  have hexp_t : exp (t • Λ) * exp ((-t) • Λ) = 1 := by
    rw [← exp_add_of_commute ((Commute.refl Λ).smul_left t |>.smul_right (-t)),
      ← add_smul, add_neg_cancel, zero_smul, NormedSpace.exp_zero]
  rw [hcomm2]
  calc constThetaHamGen T Θ₀ X_K t * constThetaJurdjevicTraj T Θ₀ X_K U₀ t
      = exp ((-t) • Λ) * P * (exp (t • Λ) * exp ((-t) • Λ)) *
          exp (t • (Λ + P)) * U₀ := by
        dsimp only [constThetaHamGen, constThetaJurdjevicTraj, Λ, P]
        simp only [mul_assoc]
    _ = exp ((-t) • Λ) * P * exp (t • (Λ + P)) * U₀ := by
        rw [hexp_t, mul_one]
    _ = ((exp ((-t) • Λ) * (-Λ)) * exp (t • (Λ + P)) +
          exp ((-t) • Λ) * ((Λ + P) * exp (t • (Λ + P)))) * U₀ := by
        noncomm_ring

/-- Clean `constThetaKAKTraj` version of the Schrödinger ODE `dU/dt = H_gen(t) * U(t)`. -/
theorem hasDerivAt_constThetaKAK (T : ℝ) (Θ₀ X_K : R) (t : ℝ) :
    HasDerivAt (constThetaKAKTraj T Θ₀ X_K)
      (constThetaHamGen T Θ₀ X_K t * constThetaKAKTraj T Θ₀ X_K t) t := by
  have hfun : constThetaKAKTraj T Θ₀ X_K =
      constThetaJurdjevicTraj T Θ₀ X_K (exp (I • Θ₀)) :=
    funext fun s ↦ constThetaKAK_eq_jurdjevic T Θ₀ X_K s
  rw [hfun]
  exact hasDerivAt_constThetaJurdjevic T Θ₀ X_K (exp (I • Θ₀)) t

omit [CompleteSpace R] in
/-- **Geodesic-frame minimal connection (`L354`)**:
for `q(s) = k(s) * c(s)` under the minimal connection `k(s)⁻¹ k'(s) = -cos(ad_Θ)(c'(s) c(s)⁻¹)`,
we have `q(t)⁻¹ * q'(t) = c(t)⁻¹ * ((1 - cos(ad_Θ))(c'(t) c(t)⁻¹)) * c(t)`. -/
theorem hasDerivAt_geodesicFrame_minimalConnection {k c : ℝ → Rˣ} {Θ k' c' : R} {t : ℝ}
    (hk : HasDerivAt (fun s ↦ (k s : R)) k' t)
    (hc : HasDerivAt (fun s ↦ (c s : R)) c' t)
    (hmin : ((k t)⁻¹ : Rˣ) * k' = -(adCos Θ (c' * ((c t)⁻¹ : Rˣ)))) :
    let q : ℝ → R := fun s ↦ (k s : R) * (c s : R)
    let vc := c' * ((c t)⁻¹ : Rˣ)
    HasDerivAt q ((q t) * (((c t)⁻¹ : Rˣ) * (vc - adCos Θ vc) * (c t : R))) t := by
  intro q vc
  refine (hk.mul hc).congr_deriv ?_
  have hprod : (q t) * (((c t)⁻¹ : Rˣ) * (vc - adCos Θ vc) * (c t : R)) =
      (k t : R) * (((k t)⁻¹ : Rˣ) * k' + vc) * (c t : R) := by
    dsimp only [q]
    rw [hmin]
    calc (k t : R) * (c t : R) * (((c t)⁻¹ : Rˣ) * (vc - adCos Θ vc) * (c t : R))
        = (k t : R) * ((c t : R) * ((c t)⁻¹ : Rˣ)) * (vc - adCos Θ vc) * (c t : R) := by
          simp only [mul_assoc]
      _ = (k t : R) * (-adCos Θ vc + vc) * (c t : R) := by
          rw [Units.mul_inv, mul_one, sub_eq_neg_add]
  rw [hprod]
  calc k' * (c t : R) + (k t : R) * c'
      = ((k t : R) * ((k t)⁻¹ : Rˣ)) * k' * (c t : R) +
          (k t : R) * (c' * (((c t)⁻¹ : Rˣ) * (c t : R))) := by
        rw [Units.mul_inv, one_mul, Units.inv_mul, mul_one]
    _ = (k t : R) * (((k t)⁻¹ : Rˣ) * k' + vc) * (c t : R) := by
        dsimp only [vc]
        noncomm_ring

/-- **Commutant holonomy evaluation (`L358-363`, `L1720-1740`)**:
when `T ≠ 0` and `exp X_K` commutes with `exp (I • Θ₀)` (i.e. `exp X_K ∈ M`),
`U_KAK(T) * exp (-(I • Θ₀)) = exp (-(adCos Θ₀ X_K)) * exp X_K`; and when `adCos Θ₀ X_K`
commutes with `X_K` (as in `SU(2)` or single-root `SU(3)`), this collapses further to
`exp (X_K - adCos Θ₀ X_K)`. -/
theorem constThetaTraj_commutant_holonomy {T : ℝ} (hT : T ≠ 0) {Θ₀ X_K : R}
    (hcomm : Commute (exp X_K) (exp (I • Θ₀))) :
    constThetaKAKTraj T Θ₀ X_K T * exp (-(I • Θ₀)) =
      exp (-(adCos Θ₀ X_K)) * exp X_K ∧
    (Commute (adCos Θ₀ X_K) X_K →
      constThetaKAKTraj T Θ₀ X_K T * exp (-(I • Θ₀)) =
        exp (X_K - adCos Θ₀ X_K)) := by
  let _ : NormedAlgebra ℚ R := TauCeti.normedAlgebraRatOfReal
  have hbase : constThetaKAKTraj T Θ₀ X_K T * exp (-(I • Θ₀)) =
      exp (-(adCos Θ₀ X_K)) * exp X_K := by
    rw [constThetaKAKTraj_def, div_self hT, one_smul]
    have hsmul : (-T) • constThetaTurnRate T Θ₀ X_K = -(adCos Θ₀ X_K) := by
      rw [constThetaTurnRate_def, neg_smul, smul_smul, mul_inv_cancel₀ hT, one_smul]
    have hexp_inv : exp (I • Θ₀) * exp (-(I • Θ₀)) = 1 := by
      rw [← exp_add_of_commute (Commute.refl (I • Θ₀)).neg_right, add_neg_cancel,
        NormedSpace.exp_zero]
    rw [hsmul]
    calc exp (-(adCos Θ₀ X_K)) * exp (I • Θ₀) * exp X_K * exp (-(I • Θ₀))
        = exp (-(adCos Θ₀ X_K)) * (exp (I • Θ₀) * exp X_K * exp (-(I • Θ₀))) := by
          simp only [mul_assoc]
      _ = exp (-(adCos Θ₀ X_K)) * (exp X_K * exp (I • Θ₀) * exp (-(I • Θ₀))) := by
          rw [hcomm.eq]
      _ = exp (-(adCos Θ₀ X_K)) * exp X_K := by
          simp only [mul_assoc, hexp_inv, mul_one]
  refine ⟨hbase, fun hca ↦ ?_⟩
  rw [hbase, ← exp_add_of_commute hca.neg_left, neg_add_eq_sub]

section SymmetricUnitaryControl

open scoped Matrix.Norms.L2Operator
attribute [local instance 100] LieRing.ofAssociativeRing

private lemma exp_commutator_hasSum {S : Type*} [NormedRing S] [NormedAlgebra ℝ S]
    [CompleteSpace S] (a y : S) :
    HasSum (fun n : ℕ ↦ ((n ! : ℝ)⁻¹) • ((TauCeti.Lie.continuousCommutator ℝ a ^ n) y))
      (exp (TauCeti.Lie.continuousCommutator ℝ a) y) := by
  have hmem : TauCeti.Lie.continuousCommutator ℝ a ∈
      Metric.eball (0 : S →L[ℝ] S) (expSeries ℝ (S →L[ℝ] S)).radius := by
    rw [expSeries_radius_eq_top, Metric.mem_eball]
    exact edist_lt_top _ 0
  have h := (expSeries_hasSum_exp_of_mem_ball' (𝕂 := ℝ)
    (TauCeti.Lie.continuousCommutator ℝ a) hmem).map
    (ContinuousLinearMap.apply ℝ S y) (ContinuousLinearMap.apply ℝ S y).continuous
  refine h.congr_fun fun n ↦ ?_
  rw [Function.comp_apply, ContinuousLinearMap.apply_apply, smul_apply]

/-- Under a symmetric decomposition `(K, P)` with closed `P`, `exp (t • A) * Y * exp ((-t) • A)`
lies in `P` whenever `A ∈ K` and `Y ∈ P` (`L1796`). -/
theorem exp_conj_mem_right_of_mem_left {K : LieSubalgebra ℝ R} {P : Submodule ℝ R}
    (h : LieAlgebra.IsSymmetricDecomposition K P) (hP : IsClosed (P : Set R))
    {A Y : R} (hA : A ∈ K) (hY : Y ∈ P) (t : ℝ) :
    exp (t • A) * Y * exp ((-t) • A) ∈ P := by
  have hpow : ∀ n : ℕ, ((TauCeti.Lie.continuousCommutator ℝ (t • A) ^ n) Y) ∈ P := by
    intro n
    induction n with
    | zero => simpa using hY
    | succ n ih =>
      rw [pow_succ', mul_apply_eq_comp, TauCeti.Lie.continuousCommutator_apply]
      exact h.lie_mem_right (K.smul_mem t hA) ih
  have hexp : exp (TauCeti.Lie.continuousCommutator ℝ (t • A)) Y =
      exp (t • A) * Y * exp ((-t) • A) := by
    simpa [neg_smul] using TauCeti.Lie.exp_continuousCommutator_apply (t • A) Y
  rw [← hexp, ← (exp_commutator_hasSum (t • A) Y).tsum_eq]
  exact tsum_mem hP fun n ↦ P.smul_mem _ (hpow n)

private lemma commutator_I_smul_pow {n : Type*} [Fintype n] [DecidableEq n]
    (Θ : Matrix n n ℂ) :
    ∀ k : ℕ, ∀ X : Matrix n n ℂ,
      (TauCeti.Lie.continuousCommutator ℂ (I • Θ) ^ k) X =
        (I ^ k) • ((TauCeti.Lie.continuousCommutator ℂ Θ ^ k) X)
  | 0, X => by simp
  | k + 1, X => by
    rw [pow_succ', mul_apply_eq_comp, commutator_I_smul_pow Θ k X]
    nth_rw 2 [pow_succ']
    rw [mul_apply_eq_comp]
    simp only [TauCeti.Lie.continuousCommutator_apply, smul_mul_assoc, mul_smul_comm, smul_sub,
      smul_smul, pow_succ', mul_comm (I ^ k) I]

private lemma su_incl_mem_left_bracket {n : Type*} [Fintype n] [DecidableEq n]
    {K : LieSubalgebra ℝ (LieAlgebra.Unitary.su n)}
    {P : Submodule ℝ (LieAlgebra.Unitary.su n)}
    (h : LieAlgebra.IsSymmetricDecomposition K P)
    {a b : Matrix n n ℂ}
    (ha : a ∈ P.map (LieAlgebra.Unitary.su n).incl.toLinearMap)
    (hb : b ∈ P.map (LieAlgebra.Unitary.su n).incl.toLinearMap) :
    a * b - b * a ∈ K.map (LieAlgebra.Unitary.su n).incl := by
  obtain ⟨a', ha', rfl⟩ := Submodule.mem_map.mp ha
  obtain ⟨b', hb', rfl⟩ := Submodule.mem_map.mp hb
  rw [LieSubalgebra.mem_map]
  exact ⟨⁅a', b'⁆, h.lie_mem_left ha' hb', rfl⟩

private lemma su_incl_mem_right_bracket {n : Type*} [Fintype n] [DecidableEq n]
    {K : LieSubalgebra ℝ (LieAlgebra.Unitary.su n)}
    {P : Submodule ℝ (LieAlgebra.Unitary.su n)}
    (h : LieAlgebra.IsSymmetricDecomposition K P)
    {a x : Matrix n n ℂ}
    (ha : a ∈ P.map (LieAlgebra.Unitary.su n).incl.toLinearMap)
    (hx : x ∈ K.map (LieAlgebra.Unitary.su n).incl) :
    a * x - x * a ∈ P.map (LieAlgebra.Unitary.su n).incl.toLinearMap := by
  obtain ⟨a', ha', rfl⟩ := Submodule.mem_map.mp ha
  rw [LieSubalgebra.mem_map] at hx
  obtain ⟨x', hx', rfl⟩ := hx
  exact Submodule.mem_map.mpr ⟨⁅a', x'⁆, h.lie_mem_right_of_mem_right ha' hx', rfl⟩

private lemma su_incl_mem_right_bracket_left {n : Type*} [Fintype n] [DecidableEq n]
    {K : LieSubalgebra ℝ (LieAlgebra.Unitary.su n)}
    {P : Submodule ℝ (LieAlgebra.Unitary.su n)}
    (h : LieAlgebra.IsSymmetricDecomposition K P)
    {x y : Matrix n n ℂ}
    (hx : x ∈ K.map (LieAlgebra.Unitary.su n).incl)
    (hy : y ∈ P.map (LieAlgebra.Unitary.su n).incl.toLinearMap) :
    x * y - y * x ∈ P.map (LieAlgebra.Unitary.su n).incl.toLinearMap := by
  rw [LieSubalgebra.mem_map] at hx
  obtain ⟨x', hx', rfl⟩ := hx
  obtain ⟨y', hy', rfl⟩ := Submodule.mem_map.mp hy
  exact Submodule.mem_map.mpr ⟨⁅x', y'⁆, h.lie_mem_right hx' hy', rfl⟩

private lemma su_commutator_pow_even_mem {n : Type*} [Fintype n] [DecidableEq n]
    {K : LieSubalgebra ℝ (LieAlgebra.Unitary.su n)}
    {P : Submodule ℝ (LieAlgebra.Unitary.su n)}
    (h : LieAlgebra.IsSymmetricDecomposition K P)
    {a : Matrix n n ℂ}
    (ha : a ∈ P.map (LieAlgebra.Unitary.su n).incl.toLinearMap) :
    ∀ m : ℕ, ∀ x ∈ K.map (LieAlgebra.Unitary.su n).incl,
      ((TauCeti.Lie.continuousCommutator ℂ a ^ (2 * m)) x) ∈
        K.map (LieAlgebra.Unitary.su n).incl
  | 0, x, hx => by simpa using hx
  | m + 1, x, hx => by
    rw [show 2 * (m + 1) = 2 + 2 * m by ring, pow_add, pow_two]
    simp only [mul_apply_eq_comp]
    have h1 : TauCeti.Lie.continuousCommutator ℂ a
        ((TauCeti.Lie.continuousCommutator ℂ a ^ (2 * m)) x) ∈
        P.map (LieAlgebra.Unitary.su n).incl.toLinearMap := by
      rw [TauCeti.Lie.continuousCommutator_apply]
      exact su_incl_mem_right_bracket h ha (su_commutator_pow_even_mem h ha m x hx)
    rw [TauCeti.Lie.continuousCommutator_apply]
    exact su_incl_mem_left_bracket h ha h1

private lemma su_commutator_pow_odd_mem {n : Type*} [Fintype n] [DecidableEq n]
    {K : LieSubalgebra ℝ (LieAlgebra.Unitary.su n)}
    {P : Submodule ℝ (LieAlgebra.Unitary.su n)}
    (h : LieAlgebra.IsSymmetricDecomposition K P)
    {a : Matrix n n ℂ}
    (ha : a ∈ P.map (LieAlgebra.Unitary.su n).incl.toLinearMap) (m : ℕ) {x : Matrix n n ℂ}
    (hx : x ∈ K.map (LieAlgebra.Unitary.su n).incl) :
    ((TauCeti.Lie.continuousCommutator ℂ a ^ (2 * m + 1)) x) ∈
      P.map (LieAlgebra.Unitary.su n).incl.toLinearMap := by
  rw [show 2 * m + 1 = 1 + 2 * m by ring, pow_add, pow_one, mul_apply_eq_comp,
    TauCeti.Lie.continuousCommutator_apply]
  exact su_incl_mem_right_bracket h ha (su_commutator_pow_even_mem h ha m x hx)

/-- Under a symmetric decomposition `(K, P)` of `su(n)`, `adCos Θ X` lies in the embedded
`K`-subalgebra whenever `I • Θ` lies in `P` and `X` lies in `K`. -/
theorem adCos_mem_of_symmetric_su {n : Type*} [Fintype n] [DecidableEq n]
    {K : LieSubalgebra ℝ (LieAlgebra.Unitary.su n)}
    {P : Submodule ℝ (LieAlgebra.Unitary.su n)}
    (h : LieAlgebra.IsSymmetricDecomposition K P)
    {Θ X : Matrix n n ℂ}
    (hΘ : I • Θ ∈ P.map (LieAlgebra.Unitary.su n).incl.toLinearMap)
    (hX : X ∈ K.map (LieAlgebra.Unitary.su n).incl) :
    adCos Θ X ∈ K.map (LieAlgebra.Unitary.su n).incl := by
  have hs := (adCos_hasSum Θ X).congr_fun
    (g := fun m : ℕ ↦ (((2 * m)! : ℝ)⁻¹) •
      ((TauCeti.Lie.continuousCommutator ℂ (I • Θ) ^ (2 * m)) X)) fun m ↦ by
    rw [commutator_I_smul_pow, pow_mul, Complex.I_sq, ← Complex.coe_smul, smul_smul,
      Complex.ofReal_inv, Complex.ofReal_natCast, mul_comm]
  rw [← hs.tsum_eq]
  have hclosed : IsClosed
      ((K.map (LieAlgebra.Unitary.su n).incl).toSubmodule : Set (Matrix n n ℂ)) :=
    Submodule.isClosed_of_finiteDimensional _
  exact tsum_mem hclosed fun m ↦
    (K.map (LieAlgebra.Unitary.su n).incl).smul_mem (((2 * m)! : ℝ)⁻¹)
      (su_commutator_pow_even_mem h hΘ m X hX)

/-- Under a symmetric decomposition `(K, P)` of `su(n)`, `I • adSin Θ X` lies in the embedded
`P`-submodule whenever `I • Θ` lies in `P` and `X` lies in `K`. -/
theorem I_smul_adSin_mem_of_symmetric_su {n : Type*} [Fintype n] [DecidableEq n]
    {K : LieSubalgebra ℝ (LieAlgebra.Unitary.su n)}
    {P : Submodule ℝ (LieAlgebra.Unitary.su n)}
    (h : LieAlgebra.IsSymmetricDecomposition K P)
    {Θ X : Matrix n n ℂ}
    (hΘ : I • Θ ∈ P.map (LieAlgebra.Unitary.su n).incl.toLinearMap)
    (hX : X ∈ K.map (LieAlgebra.Unitary.su n).incl) :
    I • adSin Θ X ∈ P.map (LieAlgebra.Unitary.su n).incl.toLinearMap := by
  have hs := ((adSin_hasSum Θ X).const_smul I).congr_fun
    (g := fun m : ℕ ↦ (((2 * m + 1)! : ℝ)⁻¹) •
      ((TauCeti.Lie.continuousCommutator ℂ (I • Θ) ^ (2 * m + 1)) X)) fun m ↦ by
    rw [commutator_I_smul_pow, pow_succ, pow_mul, Complex.I_sq, ← Complex.coe_smul,
      smul_smul, smul_smul, Complex.ofReal_inv, Complex.ofReal_natCast]
    congr 1
    ring
  rw [← hs.tsum_eq]
  have hclosed : IsClosed ((P.map (LieAlgebra.Unitary.su n).incl.toLinearMap : Submodule ℝ _) :
      Set (Matrix n n ℂ)) :=
    Submodule.isClosed_of_finiteDimensional _
  exact tsum_mem hclosed fun m ↦
    (P.map (LieAlgebra.Unitary.su n).incl.toLinearMap).smul_mem (((2 * m + 1)! : ℝ)⁻¹)
      (su_commutator_pow_odd_mem h hΘ m hX)

/-- Under a symmetric decomposition `(K, P)` of `su(n)`, `exp (t • A) * Y * exp ((-t) • A)` lies
in `P` whenever `A ∈ K` and `Y ∈ P`. -/
theorem exp_conj_mem_right_of_symmetric_su {n : Type*} [Fintype n] [DecidableEq n]
    {K : LieSubalgebra ℝ (LieAlgebra.Unitary.su n)}
    {P : Submodule ℝ (LieAlgebra.Unitary.su n)}
    (h : LieAlgebra.IsSymmetricDecomposition K P)
    {A Y : Matrix n n ℂ}
    (hA : A ∈ K.map (LieAlgebra.Unitary.su n).incl)
    (hY : Y ∈ P.map (LieAlgebra.Unitary.su n).incl.toLinearMap) (t : ℝ) :
    exp (t • A) * Y * exp ((-t) • A) ∈ P.map (LieAlgebra.Unitary.su n).incl.toLinearMap := by
  let _ : NormedAlgebra ℝ (Matrix n n ℂ) := Matrix.l2OpNormedAlgebraReal
  have hpow : ∀ m : ℕ, ((TauCeti.Lie.continuousCommutator ℝ (t • A) ^ m) Y) ∈
      P.map (LieAlgebra.Unitary.su n).incl.toLinearMap := by
    intro m
    induction m with
    | zero => simpa using hY
    | succ m ih =>
      rw [pow_succ', mul_apply_eq_comp, TauCeti.Lie.continuousCommutator_apply]
      exact su_incl_mem_right_bracket_left h ((K.map (LieAlgebra.Unitary.su n).incl).smul_mem t hA)
        ih
  have hexp : exp (TauCeti.Lie.continuousCommutator ℝ (t • A)) Y =
      exp (t • A) * Y * exp ((-t) • A) := by
    simpa [neg_smul] using TauCeti.Lie.exp_continuousCommutator_apply (t • A) Y
  have hsum : HasSum (fun m : ℕ ↦ ((m ! : ℝ)⁻¹) •
      ((TauCeti.Lie.continuousCommutator ℝ (t • A) ^ m) Y))
      (exp (TauCeti.Lie.continuousCommutator ℝ (t • A)) Y) :=
    exp_commutator_hasSum (t • A) Y
  rw [← hexp, ← hsum.tsum_eq]
  exact tsum_mem (Submodule.isClosed_of_finiteDimensional _) fun m ↦
    (P.map (LieAlgebra.Unitary.su n).incl.toLinearMap).smul_mem _ (hpow m)

/-- Matrix `SU(n)` verification: when `(K, P)` is a symmetric decomposition of `su(n)`,
`I • Θ₀ ∈ P`, and `X_K ∈ K`, the turning rate lies in `K`, the drift and Hamiltonian
lie in `P`, and the constant-$\Theta$ trajectory stays in `specialUnitaryGroup n ℂ`. -/
theorem constThetaTraj_mem_specialUnitary {n : Type*} [Fintype n] [DecidableEq n]
    {K : LieSubalgebra ℝ (LieAlgebra.Unitary.su n)}
    {P : Submodule ℝ (LieAlgebra.Unitary.su n)}
    (h : LieAlgebra.IsSymmetricDecomposition K P)
    (T : ℝ) {Θ₀ X_K : Matrix n n ℂ}
    (hΘ : I • Θ₀ ∈ P.map (LieAlgebra.Unitary.su n).incl.toLinearMap)
    (hX : X_K ∈ K.map (LieAlgebra.Unitary.su n).incl) (t : ℝ) :
    constThetaTurnRate T Θ₀ X_K ∈ K.map (LieAlgebra.Unitary.su n).incl ∧
    constThetaDriftP T Θ₀ X_K ∈ P.map (LieAlgebra.Unitary.su n).incl.toLinearMap ∧
    constThetaHamGen T Θ₀ X_K t ∈ P.map (LieAlgebra.Unitary.su n).incl.toLinearMap ∧
    constThetaKAKTraj T Θ₀ X_K t ∈ Matrix.specialUnitaryGroup n ℂ := by
  have hΛ : constThetaTurnRate T Θ₀ X_K ∈ K.map (LieAlgebra.Unitary.su n).incl :=
    (K.map (LieAlgebra.Unitary.su n).incl).smul_mem T⁻¹ (adCos_mem_of_symmetric_su h hΘ hX)
  have hP0 : constThetaDriftP T Θ₀ X_K ∈ P.map (LieAlgebra.Unitary.su n).incl.toLinearMap :=
    (P.map (LieAlgebra.Unitary.su n).incl.toLinearMap).smul_mem T⁻¹
      (I_smul_adSin_mem_of_symmetric_su h hΘ hX)
  have hH : constThetaHamGen T Θ₀ X_K t ∈ P.map (LieAlgebra.Unitary.su n).incl.toLinearMap := by
    rw [constThetaHamGen_def]
    simpa [neg_smul] using exp_conj_mem_right_of_symmetric_su h hΛ hP0 (-t)
  have hΛ_su : constThetaTurnRate T Θ₀ X_K ∈ LieAlgebra.Unitary.su n := by
    rw [LieSubalgebra.mem_map] at hΛ
    obtain ⟨y, _, hy⟩ := hΛ
    exact hy ▸ y.2
  have hΘ_su : I • Θ₀ ∈ LieAlgebra.Unitary.su n := by
    obtain ⟨y, _, hy⟩ := Submodule.mem_map.mp hΘ
    exact hy ▸ y.2
  have hX_su : X_K ∈ LieAlgebra.Unitary.su n := by
    rw [LieSubalgebra.mem_map] at hX
    obtain ⟨y, _, hy⟩ := hX
    exact hy ▸ y.2
  have hU : constThetaKAKTraj T Θ₀ X_K t ∈ Matrix.specialUnitaryGroup n ℂ := by
    rw [constThetaKAKTraj_def]
    refine (Matrix.specialUnitaryGroup n ℂ).mul_mem
      ((Matrix.specialUnitaryGroup n ℂ).mul_mem ?_ ?_) ?_
    · exact Matrix.exp_mem_specialUnitaryGroup_of_mem_su
        ((LieAlgebra.Unitary.su n).smul_mem (-t) hΛ_su)
    · exact Matrix.exp_mem_specialUnitaryGroup_of_mem_su hΘ_su
    · exact Matrix.exp_mem_specialUnitaryGroup_of_mem_su
        ((LieAlgebra.Unitary.su n).smul_mem (t / T) hX_su)
  exact ⟨hΛ, hP0, hH, hU⟩

/-- **Constant-$\Theta$ trajectory cost realization**: for any symmetric decomposition `(K, P)`
of `su(n)`, target `X_K`, and constant-$\Theta$ witnesses `(Θ, Φ)` with `I • Θ ∈ P`, `Φ ∈ K`,
`Commute (exp Φ) (exp (I • Θ))`, `exp (-(adCos Θ Φ)) * exp Φ = exp X_K`, and `I • adSin Θ Φ ≠ 0`,
taking `T = √(traceBilinForm n (I • adSin Θ Φ) (I • adSin Θ Φ)) / Ω` yields an explicit
admissible horizontal trajectory achieving `Ω * T = √(normSq (I • adSin Θ Φ))`. -/
theorem constTheta_control_realizes_cost {n : Type*} [Fintype n] [DecidableEq n]
    {K : LieSubalgebra ℝ (LieAlgebra.Unitary.su n)}
    {P : Submodule ℝ (LieAlgebra.Unitary.su n)}
    (h : LieAlgebra.IsSymmetricDecomposition K P)
    {X_K Θ Φ : Matrix n n ℂ}
    (hΘ : I • Θ ∈ P.map (LieAlgebra.Unitary.su n).incl.toLinearMap)
    (hΦ : Φ ∈ K.map (LieAlgebra.Unitary.su n).incl)
    (hcomm : Commute (exp Φ) (exp (I • Θ)))
    (hhol : exp (-(adCos Θ Φ)) * exp Φ = exp X_K)
    (hsin_ne : I • adSin Θ Φ ≠ 0) {Ω : ℝ} (hΩ : 0 < Ω) :
    let normSq := fun A : Matrix n n ℂ ↦ LieAlgebra.Unitary.traceBilinForm n A A
    let L := Real.sqrt (normSq (I • adSin Θ Φ))
    let T := L / Ω
    let U := constThetaKAKTraj T Θ Φ
    let H := constThetaHamGen T Θ Φ
    0 < T ∧
    U 0 ∈ Matrix.specialUnitaryGroup n ℂ ∧
    (∀ t ∈ Set.Icc (0 : ℝ) T,
      H t ∈ P.map (LieAlgebra.Unitary.su n).incl.toLinearMap ∧
      normSq (H t) ≤ Ω ^ 2 ∧
      HasDerivAt U (H t * U t) t) ∧
    U T * (U 0)ᴴ = exp X_K ∧ Ω * T = L := by
  intro normSq L T U H
  have hpos_sq : 0 < normSq (I • adSin Θ Φ) :=
    (LieAlgebra.Unitary.traceBilinForm_posDef n) _ hsin_ne
  have hL_pos : 0 < L := Real.sqrt_pos.mpr hpos_sq
  have hT_pos : 0 < T := div_pos hL_pos hΩ
  have hU0_su : U 0 ∈ Matrix.specialUnitaryGroup n ℂ :=
    (constThetaTraj_mem_specialUnitary h T hΘ hΦ 0).2.2.2
  have hΘ_su : I • Θ ∈ LieAlgebra.Unitary.su n := by
    obtain ⟨y, _, hy⟩ := Submodule.mem_map.mp hΘ
    exact hy ▸ y.2
  have hΛ_su : constThetaTurnRate T Θ Φ ∈ LieAlgebra.Unitary.su n := by
    have hΛ := (constThetaTraj_mem_specialUnitary h T hΘ hΦ 0).1
    rw [LieSubalgebra.mem_map] at hΛ
    obtain ⟨y, _, hy⟩ := hΛ
    exact hy ▸ y.2
  have hH_norm : ∀ t : ℝ, normSq (H t) = Ω ^ 2 := by
    intro t
    have hUΛ : exp ((-t) • constThetaTurnRate T Θ Φ) ∈ Matrix.unitaryGroup n ℂ :=
      Matrix.exp_mem_unitaryGroup_of_mem_u
        (LieAlgebra.Unitary.su_le_u n ((LieAlgebra.Unitary.su n).smul_mem (-t) hΛ_su))
    have hUΛ_conj : (exp ((-t) • constThetaTurnRate T Θ Φ))ᴴ =
        exp (t • constThetaTurnRate T Θ Φ) := by
      rw [← Matrix.exp_conjTranspose, Matrix.conjTranspose_smul, star_trivial,
        LieAlgebra.Unitary.conjTranspose_eq_neg_of_mem_su hΛ_su, smul_neg, ← neg_smul, neg_neg]
    dsimp only [normSq, H]
    rw [constThetaHamGen_def, ← hUΛ_conj, traceBilinForm_conj_unitary hUΛ]
    rw [constThetaDriftP_def, LinearMap.map_smul_of_tower, LinearMap.map_smul,
      LinearMap.smul_apply, smul_eq_mul, smul_eq_mul]
    have hL2 : L ^ 2 = LieAlgebra.Unitary.traceBilinForm n (I • adSin Θ Φ) (I • adSin Θ Φ) :=
      Real.sq_sqrt hpos_sq.le
    rw [← hL2]
    dsimp only [T]
    have hLne : L ≠ 0 := hL_pos.ne'
    have hΩne : Ω ≠ 0 := hΩ.ne'
    field_simp [hLne, hΩne]
  have hU0_conj : (U 0)ᴴ = exp (-(I • Θ)) := by
    dsimp only [U]
    rw [constThetaKAKTraj_def, neg_zero, zero_smul, zero_div, zero_smul, NormedSpace.exp_zero,
      one_mul, mul_one, ← Matrix.exp_conjTranspose,
      LieAlgebra.Unitary.conjTranspose_eq_neg_of_mem_su hΘ_su]
  have hhol_eq : U T * (U 0)ᴴ = exp X_K := by
    rw [hU0_conj]
    exact (constThetaTraj_commutant_holonomy hT_pos.ne' hcomm).1.trans hhol
  refine ⟨hT_pos, hU0_su, fun t _ ↦ ?_, hhol_eq, mul_div_cancel₀ L hΩ.ne'⟩
  refine ⟨(constThetaTraj_mem_specialUnitary h T hΘ hΦ t).2.2.1, le_of_eq (hH_norm t), ?_⟩
  simpa [U, H] using hasDerivAt_constThetaKAK T Θ Φ t

end SymmetricUnitaryControl

end ConstantThetaODE

/-! ### 3. Cartan--Weyl Variational Equations and Euler--Lagrange Reduction -/

section VariationalEulerLagrange

/-- Squared Cartan--Weyl arc-length speed `(L525, L1606-L1613)` parameterized by Cartan
velocities `θ'`, vertical/azimuthal velocities `ψ'`, `φ'`, Cartan metric `gθ`, root metric
weights `gα`, and root angles `cosα`, `sinα`. -/
def cwSpeedSq {ι κ : Type*} [Fintype ι] [Fintype κ]
    (gθ : κ → κ → ℝ) (gα cosα sinα ψ' φ' : ι → ℝ) (θ' : κ → ℝ) : ℝ :=
  (∑ k : κ, ∑ l : κ, gθ k l * θ' k * θ' l) +
    ∑ a : ι, gα a * ((ψ' a + φ' a * cosα a) ^ 2 + (φ' a * sinα a) ^ 2)

/-- Definitional unfolding of `cwSpeedSq`. -/
theorem cwSpeedSq_def {ι κ : Type*} [Fintype ι] [Fintype κ]
    (gθ : κ → κ → ℝ) (gα cosα sinα ψ' φ' : ι → ℝ) (θ' : κ → ℝ) :
    cwSpeedSq gθ gα cosα sinα ψ' φ' θ' =
      (∑ k : κ, ∑ l : κ, gθ k l * θ' k * θ' l) +
        ∑ a : ι, gα a * ((ψ' a + φ' a * cosα a) ^ 2 + (φ' a * sinα a) ^ 2) := by rfl

/-- Lagrange-multiplier action integrand `√(cwSpeedSq) + ∑ a, gα a * lam a * (ψ' a + φ' a * cosα a)`
(`L520`, `L1564`, `L1617`). -/
noncomputable def cwLagrangian {ι κ : Type*} [Fintype ι] [Fintype κ]
    (gθ : κ → κ → ℝ) (gα cosα sinα lam ψ' φ' : ι → ℝ) (θ' : κ → ℝ) : ℝ :=
  Real.sqrt (cwSpeedSq gθ gα cosα sinα ψ' φ' θ') +
    ∑ a : ι, gα a * lam a * (ψ' a + φ' a * cosα a)

/-- Definitional unfolding of `cwLagrangian`. -/
theorem cwLagrangian_def {ι κ : Type*} [Fintype ι] [Fintype κ]
    (gθ : κ → κ → ℝ) (gα cosα sinα lam ψ' φ' : ι → ℝ) (θ' : κ → ℝ) :
    cwLagrangian gθ gα cosα sinα lam ψ' φ' θ' =
      Real.sqrt (cwSpeedSq gθ gα cosα sinα ψ' φ' θ') +
        ∑ a : ι, gα a * lam a * (ψ' a + φ' a * cosα a) := by rfl

private lemma hasDerivAt_finset_sum_eval {ι : Type*} [Fintype ι]
    {f : ι → ℝ → ℝ} {f' : ι → ℝ} {x : ℝ}
    (hf : ∀ a ∈ (Finset.univ : Finset ι), HasDerivAt (f a) (f' a) x) :
    HasDerivAt (fun u : ℝ ↦ ∑ a : ι, f a u) (∑ a : ι, f' a) x := by
  have hsum : (∑ a : ι, f a) = fun u : ℝ ↦ ∑ a : ι, f a u := by
    ext u
    simp [Finset.sum_apply]
  have hd := HasDerivAt.sum hf
  rw [hsum] at hd
  exact hd

/-- Partial derivative with respect to `ψ'_a₀` (`L529`, `L1621`):
`gα a₀ * ((ψ' a₀ + φ' a₀ * cosα a₀) / t' + lam a₀)`. -/
theorem cwLagrangian_hasDerivAt_psiDot {ι κ : Type*} [Fintype ι] [Fintype κ] [DecidableEq ι]
    (gθ : κ → κ → ℝ) (gα cosα sinα lam ψ' φ' : ι → ℝ) (θ' : κ → ℝ) (a₀ : ι)
    (ht : 0 < cwSpeedSq gθ gα cosα sinα ψ' φ' θ') :
    let t' := Real.sqrt (cwSpeedSq gθ gα cosα sinα ψ' φ' θ')
    HasDerivAt
      (fun u : ℝ ↦ cwLagrangian gθ gα cosα sinα lam (Function.update ψ' a₀ u) φ' θ')
      (gα a₀ * ((ψ' a₀ + φ' a₀ * cosα a₀) / t' + lam a₀)) (ψ' a₀) := by
  intro t'
  have hsq : HasDerivAt
      (fun u : ℝ ↦ cwSpeedSq gθ gα cosα sinα (Function.update ψ' a₀ u) φ' θ')
      (2 * gα a₀ * (ψ' a₀ + φ' a₀ * cosα a₀)) (ψ' a₀) := by
    have hsum : (fun u : ℝ ↦ cwSpeedSq gθ gα cosα sinα (Function.update ψ' a₀ u) φ' θ') =
        fun u : ℝ ↦ (∑ k : κ, ∑ l : κ, gθ k l * θ' k * θ' l) +
          ∑ a : ι, if a = a₀ then gα a₀ * ((u + φ' a₀ * cosα a₀) ^ 2 + (φ' a₀ * sinα a₀) ^ 2)
            else gα a * ((ψ' a + φ' a * cosα a) ^ 2 + (φ' a * sinα a) ^ 2) := by
      ext u; simp only [cwSpeedSq]; congr 1
      refine Finset.sum_congr rfl fun a _ ↦ ?_
      by_cases ha : a = a₀ <;> simp [ha]
    rw [hsum]
    have hterm : ∀ a ∈ (Finset.univ : Finset ι), HasDerivAt
        (fun u : ℝ ↦ if a = a₀ then
          gα a₀ * ((u + φ' a₀ * cosα a₀) ^ 2 + (φ' a₀ * sinα a₀) ^ 2)
          else gα a * ((ψ' a + φ' a * cosα a) ^ 2 + (φ' a * sinα a) ^ 2))
        (if a = a₀ then 2 * gα a₀ * (ψ' a₀ + φ' a₀ * cosα a₀) else 0) (ψ' a₀) := by
      intro a _
      by_cases ha : a = a₀
      · simp only [ha, ↓reduceIte]
        have hd : HasDerivAt (fun u : ℝ ↦ u + φ' a₀ * cosα a₀) 1 (ψ' a₀) :=
          (hasDerivAt_id _).add_const _
        have hd2 := hd.pow 2
        have hd3 := (hd2.add_const ((φ' a₀ * sinα a₀) ^ 2)).const_mul (gα a₀)
        refine hd3.congr_deriv ?_; simp; ring
      · simp only [ha, ↓reduceIte]; exact hasDerivAt_const _ _
    have hsumd := (hasDerivAt_finset_sum_eval hterm).const_add
      (∑ k : κ, ∑ l : κ, gθ k l * θ' k * θ' l)
    refine hsumd.congr_deriv ?_
    simp [Finset.sum_ite_eq']
  have hsqrt : HasDerivAt
      (fun u : ℝ ↦ Real.sqrt (cwSpeedSq gθ gα cosα sinα (Function.update ψ' a₀ u) φ' θ'))
      (gα a₀ * (ψ' a₀ + φ' a₀ * cosα a₀) / t') (ψ' a₀) := by
    have hs := hsq.sqrt (by simpa using ht.ne')
    refine hs.congr_deriv ?_
    rw [Function.update_eq_self]
    dsimp only [t']
    ring
  have hlin : HasDerivAt
      (fun u : ℝ ↦ ∑ a : ι, gα a * lam a * (Function.update ψ' a₀ u a + φ' a * cosα a))
      (gα a₀ * lam a₀) (ψ' a₀) := by
    have hterm : ∀ a ∈ (Finset.univ : Finset ι), HasDerivAt
        (fun u : ℝ ↦ gα a * lam a * (Function.update ψ' a₀ u a + φ' a * cosα a))
        (if a = a₀ then gα a₀ * lam a₀ else 0) (ψ' a₀) := by
      intro a _
      by_cases ha : a = a₀
      · subst ha; simp only [↓reduceIte, Function.update_self]
        have hd := ((hasDerivAt_id (ψ' a)).add_const (φ' a * cosα a)).const_mul (gα a * lam a)
        refine hd.congr_deriv ?_; ring
      · simp only [ha, ↓reduceIte, Function.update_of_ne ha]; exact hasDerivAt_const _ _
    simpa [Finset.sum_ite_eq'] using hasDerivAt_finset_sum_eval hterm
  refine (hsqrt.add hlin).congr_deriv ?_
  dsimp only [t']
  ring

/-- Partial derivative with respect to `φ'_a₀` (`L533`, `L1625`), assuming
`cosα a₀ ^ 2 + sinα a₀ ^ 2 = 1`:
`gα a₀ * (φ' a₀ / t' + (ψ' a₀ / t' + lam a₀) * cosα a₀)`. -/
theorem cwLagrangian_hasDerivAt_phiDot {ι κ : Type*} [Fintype ι] [Fintype κ] [DecidableEq ι]
    (gθ : κ → κ → ℝ) (gα cosα sinα lam ψ' φ' : ι → ℝ) (θ' : κ → ℝ) (a₀ : ι)
    (ht : 0 < cwSpeedSq gθ gα cosα sinα ψ' φ' θ')
    (htrig : cosα a₀ ^ 2 + sinα a₀ ^ 2 = 1) :
    let t' := Real.sqrt (cwSpeedSq gθ gα cosα sinα ψ' φ' θ')
    HasDerivAt
      (fun v : ℝ ↦ cwLagrangian gθ gα cosα sinα lam ψ' (Function.update φ' a₀ v) θ')
      (gα a₀ * (φ' a₀ / t' + (ψ' a₀ / t' + lam a₀) * cosα a₀)) (φ' a₀) := by
  intro t'
  have hsq : HasDerivAt
      (fun v : ℝ ↦ cwSpeedSq gθ gα cosα sinα ψ' (Function.update φ' a₀ v) θ')
      (2 * gα a₀ * (φ' a₀ + ψ' a₀ * cosα a₀)) (φ' a₀) := by
    have hsum : (fun v : ℝ ↦ cwSpeedSq gθ gα cosα sinα ψ' (Function.update φ' a₀ v) θ') =
        fun v : ℝ ↦ (∑ k : κ, ∑ l : κ, gθ k l * θ' k * θ' l) +
          ∑ a : ι, if a = a₀ then gα a₀ * ((ψ' a₀ + v * cosα a₀) ^ 2 + (v * sinα a₀) ^ 2)
            else gα a * ((ψ' a + φ' a * cosα a) ^ 2 + (φ' a * sinα a) ^ 2) := by
      ext v; simp only [cwSpeedSq]; congr 1
      refine Finset.sum_congr rfl fun a _ ↦ ?_
      by_cases ha : a = a₀ <;> simp [ha]
    rw [hsum]
    have hterm : ∀ a ∈ (Finset.univ : Finset ι), HasDerivAt
        (fun v : ℝ ↦ if a = a₀ then
          gα a₀ * ((ψ' a₀ + v * cosα a₀) ^ 2 + (v * sinα a₀) ^ 2)
          else gα a * ((ψ' a + φ' a * cosα a) ^ 2 + (φ' a * sinα a) ^ 2))
        (if a = a₀ then 2 * gα a₀ * (φ' a₀ + ψ' a₀ * cosα a₀) else 0) (φ' a₀) := by
      intro a _
      by_cases ha : a = a₀
      · simp only [ha, ↓reduceIte]
        have hd1 : HasDerivAt (fun v : ℝ ↦ ψ' a₀ + v * cosα a₀) (cosα a₀) (φ' a₀) := by
          simpa using ((hasDerivAt_id _).mul_const (cosα a₀)).const_add (ψ' a₀)
        have hd2 : HasDerivAt (fun v : ℝ ↦ v * sinα a₀) (sinα a₀) (φ' a₀) := by
          simpa using (hasDerivAt_id (φ' a₀)).mul_const (sinα a₀)
        have hd := ((hd1.pow 2).add (hd2.pow 2)).const_mul (gα a₀)
        refine hd.congr_deriv ?_
        simp only [Nat.cast_ofNat, Nat.add_one_sub_one, pow_one]
        calc gα a₀ * (2 * (ψ' a₀ + φ' a₀ * cosα a₀) * cosα a₀ +
              2 * (φ' a₀ * sinα a₀) * sinα a₀)
            = 2 * gα a₀ * (φ' a₀ * (cosα a₀ ^ 2 + sinα a₀ ^ 2) + ψ' a₀ * cosα a₀) := by ring
          _ = 2 * gα a₀ * (φ' a₀ + ψ' a₀ * cosα a₀) := by rw [htrig, mul_one]
      · simp only [ha, ↓reduceIte]; exact hasDerivAt_const _ _
    have hsumd := (hasDerivAt_finset_sum_eval hterm).const_add
      (∑ k : κ, ∑ l : κ, gθ k l * θ' k * θ' l)
    refine hsumd.congr_deriv ?_; simp [Finset.sum_ite_eq']
  have hsqrt : HasDerivAt
      (fun v : ℝ ↦ Real.sqrt (cwSpeedSq gθ gα cosα sinα ψ' (Function.update φ' a₀ v) θ'))
      (gα a₀ * (φ' a₀ + ψ' a₀ * cosα a₀) / t') (φ' a₀) := by
    have hs := hsq.sqrt (by simpa using ht.ne')
    refine hs.congr_deriv ?_
    rw [Function.update_eq_self]
    dsimp only [t']
    ring
  have hlin : HasDerivAt
      (fun v : ℝ ↦ ∑ a : ι, gα a * lam a * (ψ' a + Function.update φ' a₀ v a * cosα a))
      (gα a₀ * lam a₀ * cosα a₀) (φ' a₀) := by
    have hterm : ∀ a ∈ (Finset.univ : Finset ι), HasDerivAt
        (fun v : ℝ ↦ gα a * lam a * (ψ' a + Function.update φ' a₀ v a * cosα a))
        (if a = a₀ then gα a₀ * lam a₀ * cosα a₀ else 0) (φ' a₀) := by
      intro a _
      by_cases ha : a = a₀
      · subst ha; simp only [↓reduceIte, Function.update_self]
        have hd := (((hasDerivAt_id (φ' a)).mul_const (cosα a)).const_add (ψ' a)).const_mul
          (gα a * lam a)
        refine hd.congr_deriv ?_; ring
      · simp only [ha, ↓reduceIte, Function.update_of_ne ha]; exact hasDerivAt_const _ _
    simpa [Finset.sum_ite_eq'] using hasDerivAt_finset_sum_eval hterm
  refine (hsqrt.add hlin).congr_deriv ?_
  dsimp only [t']
  ring

/-- Partial derivative with respect to `θ'_k₀` (`L537`, `L1628`) for a symmetric metric
`gθ`: `(∑ l : κ, gθ k₀ l * θ' l) / t'`. -/
theorem cwLagrangian_hasDerivAt_thetaDot {ι κ : Type*} [Fintype ι] [Fintype κ] [DecidableEq κ]
    (gθ : κ → κ → ℝ) (hsym : ∀ k l : κ, gθ k l = gθ l k)
    (gα cosα sinα lam ψ' φ' : ι → ℝ) (θ' : κ → ℝ) (k₀ : κ)
    (ht : 0 < cwSpeedSq gθ gα cosα sinα ψ' φ' θ') :
    let t' := Real.sqrt (cwSpeedSq gθ gα cosα sinα ψ' φ' θ')
    HasDerivAt
      (fun w : ℝ ↦ cwLagrangian gθ gα cosα sinα lam ψ' φ' (Function.update θ' k₀ w))
      ((∑ l : κ, gθ k₀ l * θ' l) / t') (θ' k₀) := by
  intro t'
  have hsq : HasDerivAt
      (fun w : ℝ ↦ cwSpeedSq gθ gα cosα sinα ψ' φ' (Function.update θ' k₀ w))
      (2 * ∑ l : κ, gθ k₀ l * θ' l) (θ' k₀) := by
    have hsum_eq : (fun w : ℝ ↦ cwSpeedSq gθ gα cosα sinα ψ' φ' (Function.update θ' k₀ w)) =
        fun w : ℝ ↦
          (∑ k : κ, ∑ l : κ, gθ k l * ((if k = k₀ then w else θ' k) *
            (if l = k₀ then w else θ' l))) +
          ∑ a : ι, gα a * ((ψ' a + φ' a * cosα a) ^ 2 + (φ' a * sinα a) ^ 2) := by
      ext w; simp only [cwSpeedSq]; congr 1
      refine Finset.sum_congr rfl fun k _ ↦ Finset.sum_congr rfl fun l _ ↦ ?_
      rw [mul_assoc]
      by_cases hk : k = k₀ <;> by_cases hl : l = k₀ <;> simp [hk, hl]
    rw [hsum_eq]
    have hterm : ∀ k ∈ (Finset.univ : Finset κ), HasDerivAt
        (fun w : ℝ ↦ ∑ l : κ, gθ k l * ((if k = k₀ then w else θ' k) *
          (if l = k₀ then w else θ' l)))
        (∑ l : κ, ((if k = k₀ then gθ k l * θ' l else 0) +
          (if l = k₀ then gθ k l * θ' k else 0))) (θ' k₀) := by
      intro k _
      refine hasDerivAt_finset_sum_eval fun l _ ↦ ?_
      have hk_d : HasDerivAt (fun w : ℝ ↦ if k = k₀ then w else θ' k)
          (if k = k₀ then 1 else 0) (θ' k₀) := by
        by_cases hk : k = k₀
        · subst hk; simp only [↓reduceIte]; exact hasDerivAt_id (θ' k)
        · simp only [hk, ↓reduceIte]; exact hasDerivAt_const _ _
      have hl_d : HasDerivAt (fun w : ℝ ↦ if l = k₀ then w else θ' l)
          (if l = k₀ then 1 else 0) (θ' k₀) := by
        by_cases hl : l = k₀
        · subst hl; simp only [↓reduceIte]; exact hasDerivAt_id (θ' l)
        · simp only [hl, ↓reduceIte]; exact hasDerivAt_const _ _
      refine ((hk_d.mul hl_d).const_mul (gθ k l)).congr_deriv ?_
      by_cases hk : k = k₀ <;> by_cases hl : l = k₀
      · subst hk; subst hl; simp only [↓reduceIte]; ring
      · subst hk; simp only [↓reduceIte, hl]; ring
      · subst hl; simp only [hk, ↓reduceIte]; ring
      · simp only [hk, hl, ↓reduceIte]; ring
    have houter : HasDerivAt
        (fun w : ℝ ↦ ∑ k : κ, ∑ l : κ, gθ k l * ((if k = k₀ then w else θ' k) *
          (if l = k₀ then w else θ' l)))
        (2 * ∑ l : κ, gθ k₀ l * θ' l) (θ' k₀) := by
      refine (hasDerivAt_finset_sum_eval hterm).congr_deriv ?_
      simp only [Finset.sum_add_distrib]
      have hfst : (∑ k : κ, ∑ l : κ, if k = k₀ then gθ k l * θ' l else 0) =
          ∑ l : κ, gθ k₀ l * θ' l := by
        rw [Finset.sum_eq_single k₀]
        · simp
        · intro k _ hk; simp [hk]
        · intro hk; exact (hk (Finset.mem_univ k₀)).elim
      have hsnd : (∑ k : κ, ∑ l : κ, if l = k₀ then gθ k l * θ' k else 0) =
          ∑ l : κ, gθ k₀ l * θ' l := by
        refine Finset.sum_congr rfl fun k _ ↦ ?_
        simp [Finset.sum_ite_eq', hsym k k₀]
      rw [hfst, hsnd]
      ring
    exact houter.add_const _
  have hsqrt := hsq.sqrt (by simpa using ht.ne')
  have hc := hsqrt.add_const (∑ a : ι, gα a * lam a * (ψ' a + φ' a * cosα a))
  refine hc.congr_deriv ?_
  rw [Function.update_eq_self]
  dsimp only [t']
  ring

/-- Partial derivative with respect to a coordinate `θ` on which `cosα`, `sinα` depend smoothly
(`L541`, `L1632`): `-∑ a, gα a * (ψ' a / t' + lam a) * φ' a * dα a * sinα a θ₀`. -/
theorem cwLagrangian_hasDerivAt_angle {ι κ : Type*} [Fintype ι] [Fintype κ]
    (gθ : κ → κ → ℝ) (gα lam ψ' φ' : ι → ℝ) (θ' : κ → ℝ)
    (cosα sinα : ι → ℝ → ℝ) (dα : ι → ℝ) (θ₀ : ℝ)
    (hcos : ∀ a, HasDerivAt (cosα a) (-dα a * sinα a θ₀) θ₀)
    (hsin : ∀ a, HasDerivAt (sinα a) (dα a * cosα a θ₀) θ₀)
    (ht : 0 < cwSpeedSq gθ gα (fun a ↦ cosα a θ₀) (fun a ↦ sinα a θ₀) ψ' φ' θ') :
    let t' := Real.sqrt (cwSpeedSq gθ gα (fun a ↦ cosα a θ₀) (fun a ↦ sinα a θ₀) ψ' φ' θ')
    HasDerivAt
      (fun θ : ℝ ↦ cwLagrangian gθ gα (fun a ↦ cosα a θ) (fun a ↦ sinα a θ) lam ψ' φ' θ')
      (-∑ a : ι, gα a * (ψ' a / t' + lam a) * φ' a * dα a * sinα a θ₀) θ₀ := by
  intro t'
  have hsq : HasDerivAt
      (fun θ : ℝ ↦ cwSpeedSq gθ gα (fun a ↦ cosα a θ) (fun a ↦ sinα a θ) ψ' φ' θ')
      (-2 * ∑ a : ι, gα a * ψ' a * φ' a * dα a * sinα a θ₀) θ₀ := by
    have hterm : ∀ a ∈ (Finset.univ : Finset ι), HasDerivAt
        (fun θ : ℝ ↦ gα a * ((ψ' a + φ' a * cosα a θ) ^ 2 + (φ' a * sinα a θ) ^ 2))
        (-2 * (gα a * ψ' a * φ' a * dα a * sinα a θ₀)) θ₀ := by
      intro a _
      have hdc : HasDerivAt (fun θ : ℝ ↦ ψ' a + φ' a * cosα a θ)
          (φ' a * (-dα a * sinα a θ₀)) θ₀ :=
        ((hcos a).const_mul (φ' a)).const_add (ψ' a)
      have hds : HasDerivAt (fun θ : ℝ ↦ φ' a * sinα a θ) (φ' a * (dα a * cosα a θ₀)) θ₀ :=
        (hsin a).const_mul (φ' a)
      have hd := ((hdc.pow 2).add (hds.pow 2)).const_mul (gα a)
      refine hd.congr_deriv ?_
      simp only [Nat.cast_ofNat, Nat.add_one_sub_one, pow_one]
      ring
    have hsumd := (hasDerivAt_finset_sum_eval hterm).const_add
      (∑ k : κ, ∑ l : κ, gθ k l * θ' k * θ' l)
    refine hsumd.congr_deriv ?_
    simp only [Finset.mul_sum]
  have hsqrt : HasDerivAt
      (fun θ : ℝ ↦
        Real.sqrt (cwSpeedSq gθ gα (fun a ↦ cosα a θ) (fun a ↦ sinα a θ) ψ' φ' θ'))
      (-(∑ a : ι, gα a * ψ' a * φ' a * dα a * sinα a θ₀) / t') θ₀ := by
    have hs := hsq.sqrt ht.ne'
    refine hs.congr_deriv ?_
    dsimp only [t']
    ring
  have hlin : HasDerivAt
      (fun θ : ℝ ↦ ∑ a : ι, gα a * lam a * (ψ' a + φ' a * cosα a θ))
      (-∑ a : ι, gα a * lam a * φ' a * dα a * sinα a θ₀) θ₀ := by
    have hterm : ∀ a ∈ (Finset.univ : Finset ι), HasDerivAt
        (fun θ : ℝ ↦ gα a * lam a * (ψ' a + φ' a * cosα a θ))
        (-(gα a * lam a * φ' a * dα a * sinα a θ₀)) θ₀ := by
      intro a _
      have hd := (((hcos a).const_mul (φ' a)).const_add (ψ' a)).const_mul (gα a * lam a)
      refine hd.congr_deriv ?_
      ring
    have hsumd := hasDerivAt_finset_sum_eval hterm
    refine hsumd.congr_deriv ?_
    simp [Finset.sum_neg_distrib]
  refine (hsqrt.add hlin).congr_deriv ?_
  dsimp only [t']
  rw [neg_div, ← neg_add, Finset.sum_div, ← Finset.sum_add_distrib]
  congr 1
  refine Finset.sum_congr rfl fun a _ ↦ ?_
  ring

/-- Partial derivative with respect to Lagrange multiplier `lam a₀` (`L546`, `L1635`):
`gα a₀ * (ψ' a₀ + φ' a₀ * cosα a₀)`. -/
theorem cwLagrangian_hasDerivAt_lam {ι κ : Type*} [Fintype ι] [Fintype κ] [DecidableEq ι]
    (gθ : κ → κ → ℝ) (gα cosα sinα lam ψ' φ' : ι → ℝ) (θ' : κ → ℝ) (a₀ : ι) :
    HasDerivAt
      (fun l : ℝ ↦ cwLagrangian gθ gα cosα sinα (Function.update lam a₀ l) ψ' φ' θ')
      (gα a₀ * (ψ' a₀ + φ' a₀ * cosα a₀)) (lam a₀) := by
  have hterm : ∀ a ∈ (Finset.univ : Finset ι), HasDerivAt
      (fun l : ℝ ↦ gα a * Function.update lam a₀ l a * (ψ' a + φ' a * cosα a))
      (if a = a₀ then gα a₀ * (ψ' a₀ + φ' a₀ * cosα a₀) else 0) (lam a₀) := by
    intro a _
    by_cases ha : a = a₀
    · subst ha; simp only [↓reduceIte, Function.update_self]
      have hd := ((hasDerivAt_id (lam a)).const_mul (gα a)).mul_const (ψ' a + φ' a * cosα a)
      refine hd.congr_deriv ?_; ring
    · simp only [ha, ↓reduceIte, Function.update_of_ne ha]; exact hasDerivAt_const _ _
  have hsumd := (hasDerivAt_finset_sum_eval hterm).const_add
    (Real.sqrt (cwSpeedSq gθ gα cosα sinα ψ' φ' θ'))
  refine hsumd.congr_deriv ?_; simp [Finset.sum_ite_eq']

/-- **Variational constant-$\Theta$ reduction (`L557-L580`, `L1640-L1674`)**:
under `0 < cwSpeedSq`, the minimal connection `ψ' a + φ' a * cosα a = 0`, and gauge fixing
`ψ' a / t' + lam a = 0`, we obtain `0 < t'` together with:
1) the Lagrange multiplier equation holds,
2) the `θ`-force vanishes (`cwLagrangian` derivative in `θ` is `0`),
3) the generalized momentum conjugate to `φ'` reduces to `gα a * (φ' a / t')`, and
4) if `θ' = 0` (stationarity `∂T/∂θ' = 0`), the speed reduces to
   `√(∑ a, gα a * (φ' a * sinα a)^2)`. -/
theorem constTheta_action_reduction {ι κ : Type*} [Fintype ι] [Fintype κ]
    (gθ : κ → κ → ℝ) (gα cosα sinα lam ψ' φ' : ι → ℝ) (θ' : κ → ℝ)
    (ht : 0 < cwSpeedSq gθ gα cosα sinα ψ' φ' θ')
    (hmin : ∀ a, ψ' a + φ' a * cosα a = 0)
    (hgauge : ∀ a, ψ' a / Real.sqrt (cwSpeedSq gθ gα cosα sinα ψ' φ' θ') + lam a = 0)
    (dα : ι → ℝ) :
    let t' := Real.sqrt (cwSpeedSq gθ gα cosα sinα ψ' φ' θ')
    0 < t' ∧
    (∀ a, gα a * (ψ' a + φ' a * cosα a) = 0) ∧
    (-∑ a : ι, gα a * (ψ' a / t' + lam a) * φ' a * dα a * sinα a = 0) ∧
    (∀ a, gα a * (φ' a / t' + (ψ' a / t' + lam a) * cosα a) = gα a * (φ' a / t')) ∧
    (θ' = 0 → t' = Real.sqrt (∑ a : ι, gα a * (φ' a * sinα a) ^ 2)) := by
  intro t'
  refine ⟨Real.sqrt_pos.mpr ht, fun a ↦ by rw [hmin a, mul_zero], ?_,
    fun a ↦ by rw [hgauge a, zero_mul, add_zero], fun hθ ↦ ?_⟩
  · dsimp only [t']
    simp [hgauge]
  · dsimp only [t']
    rw [cwSpeedSq, hθ]
    simp [hmin]

end VariationalEulerLagrange

/-! ### 4. Constant-Theta Optimality Conjecture (L334, L367) -/

section OptimalityConjecture

open scoped Matrix.Norms.L2Operator
attribute [local instance 100] LieRing.ofAssociativeRing

/-- **Constant-$\Theta$ Optimality Conjecture** (`L334`, `L367`):
for any symmetric decomposition `(K, P)` of `su(n)` with `[P, P] = K` and any holonomy target
`exp X_K ∈ K`, the authors conjecture that the minimum synthesis time `Ω * T` over all
smooth horizontal control trajectories `U'(t) = H(t) U(t)` (`H(t) ∈ P`, `‖H(t)‖ ≤ Ω`) hitting
`U(T) * U(0)ᴴ = exp X_K` with `U(0) ∈ SU(n)` is realized by a constant-$\Theta$ geodesic, i.e.,
equals the infimum of `‖sin(ad_Θ)(Φ)‖` subject to `Commute (exp Φ) (exp (I • Θ))` and
`exp (-adCos Θ Φ) * exp Φ = exp X_K`. (Defined strictly as a `Prop`, never an axiom.) -/
def ConstantThetaOptimalityConjecture : Prop :=
  ∀ (n : ℕ) (K : LieSubalgebra ℝ (LieAlgebra.Unitary.su (Fin n)))
    (P : Submodule ℝ (LieAlgebra.Unitary.su (Fin n)))
    (hKP : LieAlgebra.IsSymmetricDecomposition K P),
    hKP.bracketSpanLieIdeal = ⊤ →
    ∀ (X_K : Matrix (Fin n) (Fin n) ℂ),
      X_K ∈ K.map (LieAlgebra.Unitary.su (Fin n)).incl →
      ∀ (Ω : ℝ), 0 < Ω →
      let KMat := K.map (LieAlgebra.Unitary.su (Fin n)).incl
      let PMat := P.map (LieAlgebra.Unitary.su (Fin n)).incl.toLinearMap
      let normSq := fun A : Matrix (Fin n) (Fin n) ℂ ↦
        LieAlgebra.Unitary.traceBilinForm (Fin n) A A
      let constThetaMin := sInf {L : ℝ | ∃ Θ Φ : Matrix (Fin n) (Fin n) ℂ,
        I • Θ ∈ PMat ∧ Φ ∈ KMat ∧ Commute (exp Φ) (exp (I • Θ)) ∧
        exp (-(adCos Θ Φ)) * exp Φ = exp X_K ∧
        L = Real.sqrt (normSq (I • adSin Θ Φ))}
      let controlMin := sInf {L : ℝ | ∃ (T : ℝ) (U H : ℝ → Matrix (Fin n) (Fin n) ℂ),
        0 < T ∧ U 0 ∈ Matrix.specialUnitaryGroup (Fin n) ℂ ∧
        (∀ t ∈ Set.Icc (0 : ℝ) T, H t ∈ PMat ∧ normSq (H t) ≤ Ω ^ 2 ∧
          HasDerivAt U (H t * U t) t) ∧
        U T * (U 0)ᴴ = exp X_K ∧ L = Ω * T}
      controlMin = constThetaMin

theorem constantThetaOptimalityConjecture_def :
    ConstantThetaOptimalityConjecture ↔
      ∀ (n : ℕ) (K : LieSubalgebra ℝ (LieAlgebra.Unitary.su (Fin n)))
        (P : Submodule ℝ (LieAlgebra.Unitary.su (Fin n)))
        (hKP : LieAlgebra.IsSymmetricDecomposition K P),
        hKP.bracketSpanLieIdeal = ⊤ →
        ∀ (X_K : Matrix (Fin n) (Fin n) ℂ),
          X_K ∈ K.map (LieAlgebra.Unitary.su (Fin n)).incl →
          ∀ (Ω : ℝ), 0 < Ω →
          let KMat := K.map (LieAlgebra.Unitary.su (Fin n)).incl
          let PMat := P.map (LieAlgebra.Unitary.su (Fin n)).incl.toLinearMap
          let normSq := fun A : Matrix (Fin n) (Fin n) ℂ ↦
            LieAlgebra.Unitary.traceBilinForm (Fin n) A A
          let constThetaMin := sInf {L : ℝ | ∃ Θ Φ : Matrix (Fin n) (Fin n) ℂ,
            I • Θ ∈ PMat ∧ Φ ∈ KMat ∧ Commute (exp Φ) (exp (I • Θ)) ∧
            exp (-(adCos Θ Φ)) * exp Φ = exp X_K ∧
            L = Real.sqrt (normSq (I • adSin Θ Φ))}
          let controlMin := sInf {L : ℝ | ∃ (T : ℝ) (U H : ℝ → Matrix (Fin n) (Fin n) ℂ),
            0 < T ∧ U 0 ∈ Matrix.specialUnitaryGroup (Fin n) ℂ ∧
            (∀ t ∈ Set.Icc (0 : ℝ) T, H t ∈ PMat ∧ normSq (H t) ≤ Ω ^ 2 ∧
              HasDerivAt U (H t * U t) t) ∧
            U T * (U 0)ᴴ = exp X_K ∧ L = Ω * T}
          controlMin = constThetaMin := by rfl

end OptimalityConjecture

end Papers.arxiv_2404_02358
