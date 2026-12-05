module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Manas Bhatnagar, Robin Young, "A Convergent
   Front Tracking Scheme", arXiv:2411.09086, https://arxiv.org/abs/2411.09086. Original paper
   copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Papers.arxiv_2411_09086.ConservationLaw

import all Papers.arxiv_2411_09086.ConservationLaw
import Mathlib.Analysis.Calculus.ContDiff.Basic
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.Calculus.FDeriv.Add
import Mathlib.Analysis.Calculus.FDeriv.Comp
import Mathlib.Analysis.Calculus.FDeriv.Mul
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.LinearAlgebra.Determinant
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# Thermodynamics and Lagrangian Compressible Euler Equations

Thermodynamic equations of state, the $3 \times 3$ compressible Euler system in Lagrangian
coordinates, simple wave curves, and Rankine–Hugoniot shock and contact loci from Section 8 of
Manas Bhatnagar and Robin Young, *Weak\* solutions III: A convergent front tracking scheme*
(`arXiv:2411.09086`), formalized on `EuclideanSpace ℝ (Fin 3)` under standard Lean axioms.

## Main declarations

* `eulerDomain`, `ThermodynamicEnthalpy`, `polytropicEnthalpy`.
* `eulerConservedL`, `eulerFluxL`, `eulerJacobianConservedL`, `eulerJacobianFluxL`,
  `fderiv_eulerConservedL`, `fderiv_eulerFluxL`, `eulerEigenvalL`, `eulerEigenvecL`,
  `eulerLagrangianLaw`, `hasPureFieldTypes_eulerLagrangianLaw`.
* `eulerSimpleCurve`, `hasDerivAt_eulerSimpleCurve`, `HugoniotBranch`, `polytropicHugoniotBranch`.

## Source correspondence

* Lagrangian Euler system (`\eqref{euler}`, `\eqref{gd}`): `eulerDomain`, `ThermodynamicEnthalpy`,
  `polytropicEnthalpy`, `eulerConservedL`, `eulerFluxL`, `eulerLagrangianLaw`.
* Quasilinear Jacobians and eigensystem (`\eqref{DqDf}`, `\eqref{imp}`, `\eqref{gdev}`):
  `ThermodynamicEnthalpy.acousticImpedance`, `fderiv_eulerConservedL`, `fderiv_eulerFluxL`,
  `eulerEigenvalL`, `eulerEigenvecL`, `hasPureFieldTypes_eulerLagrangianLaw`.
* Simple waves and Rankine–Hugoniot shocks (`\eqref{gdsimp}`, `\eqref{gdshock}`):
  `eulerSimpleCurve`, `hasDerivAt_eulerSimpleCurve`, `HugoniotBranch`, `polytropicHugoniotBranch`.

## Formalization Notes

None.
-/

public section
namespace Papers.arxiv_2411_09086
open Set Filter Topology MeasureTheory intervalIntegral
open scoped InnerProductSpace
/-! ### Phase Domain and Coordinate Helpers -/

/-- Positive-pressure phase domain $\mathcal{U} = \{w = (p, u, s) \in \mathbb{R}^3 \mid 0 < p\}$. -/
def eulerDomain : Set (EuclideanSpace ℝ (Fin 3)) := {w | 0 < w 0}
@[simp] theorem mem_eulerDomain_iff (w) : w ∈ eulerDomain ↔ 0 < w 0 := by rfl
/-- Openness of `eulerDomain`. -/
theorem isOpen_eulerDomain : IsOpen eulerDomain :=
  isOpen_lt continuous_const (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 3)).continuous

/-- Three-component Euclidean vector $(a, b, c)^\top \in \mathbb{R}^3$. -/
noncomputable def vec3 (a b c : ℝ) : EuclideanSpace ℝ (Fin 3) :=
  a • EuclideanSpace.single 0 1 + b • EuclideanSpace.single 1 1 + c • EuclideanSpace.single 2 1
theorem vec3_def (a b c : ℝ) : vec3 a b c =
    a • EuclideanSpace.single 0 1 + b • EuclideanSpace.single 1 1 + c • EuclideanSpace.single 2 1 :=
  by rw [vec3]
@[simp] theorem vec3_zero (a b c : ℝ) : vec3 a b c 0 = a := by simp [vec3]
@[simp] theorem vec3_one (a b c : ℝ) : vec3 a b c 1 = b := by simp [vec3]
@[simp] theorem vec3_two (a b c : ℝ) : vec3 a b c 2 = c := by simp [vec3]

private lemma ext_fin3 {x y : EuclideanSpace ℝ (Fin 3)}
    (h0 : x 0 = y 0) (h1 : x 1 = y 1) (h2 : x 2 = y 2) : x = y := by
  ext i; fin_cases i <;> assumption
private lemma contDiffOn_vec3 {n : WithTop ℕ∞} {f0 f1 f2 : EuclideanSpace ℝ (Fin 3) → ℝ}
    {s : Set (EuclideanSpace ℝ (Fin 3))} (h0 : ContDiffOn ℝ n f0 s)
    (h1 : ContDiffOn ℝ n f1 s) (h2 : ContDiffOn ℝ n f2 s) :
    ContDiffOn ℝ n (fun w ↦ vec3 (f0 w) (f1 w) (f2 w)) s :=
  ((h0.smul contDiffOn_const).add (h1.smul contDiffOn_const)).add (h2.smul contDiffOn_const)
private noncomputable def linForm3 (a b c : ℝ) : EuclideanSpace ℝ (Fin 3) →L[ℝ] ℝ :=
  a • EuclideanSpace.proj (𝕜 := ℝ) 0 + b • EuclideanSpace.proj (𝕜 := ℝ) 1 +
    c • EuclideanSpace.proj (𝕜 := ℝ) 2
private lemma hasFDerivAt_vec3 {f0 f1 f2 : EuclideanSpace ℝ (Fin 3) → ℝ}
    {w : EuclideanSpace ℝ (Fin 3)} {a00 a01 a02 a10 a11 a12 a20 a21 a22 : ℝ}
    (h0 : HasFDerivAt f0 (linForm3 a00 a01 a02) w) (h1 : HasFDerivAt f1 (linForm3 a10 a11 a12) w)
    (h2 : HasFDerivAt f2 (linForm3 a20 a21 a22) w) :
    HasFDerivAt (fun x ↦ vec3 (f0 x) (f1 x) (f2 x))
      ((Matrix.of ![![a00, a01, a02], ![a10, a11, a12], ![a20, a21, a22]]).toEuclideanLin
        |>.toContinuousLinearMap) w := by
  refine (((h0.smul_const (EuclideanSpace.single (0 : Fin 3) (1 : ℝ))).add
    (h1.smul_const (EuclideanSpace.single (1 : Fin 3) (1 : ℝ)))).add
    (h2.smul_const (EuclideanSpace.single (2 : Fin 3) (1 : ℝ)))).congr_fderiv ?_
  refine ContinuousLinearMap.ext fun v ↦ ext_fin3 ?_ ?_ ?_ <;>
    simp [linForm3, ContinuousLinearMap.smulRight_apply, Matrix.toEuclideanLin,
      Matrix.toLpLin_apply, dotProduct, Fin.sum_univ_three]
private lemma det_toEuclideanLin {N : ℕ} (M : Matrix (Fin N) (Fin N) ℝ) :
    (M.toEuclideanLin.toContinuousLinearMap :
      EuclideanSpace ℝ (Fin N) →L[ℝ] EuclideanSpace ℝ (Fin N)).det = M.det := by
  change LinearMap.det (Matrix.toEuclideanLin M) = M.det
  rw [Matrix.toEuclideanLin_eq_toLin_orthonormal, LinearMap.det_toLin]
private lemma det_matrix3 (a00 a01 a02 a10 a11 a12 a20 a21 a22 : ℝ) :
    (Matrix.of ![![a00, a01, a02], ![a10, a11, a12], ![a20, a21, a22]]).det =
      a00 * (a11 * a22 - a12 * a21) - a01 * (a10 * a22 - a12 * a20) +
        a02 * (a10 * a21 - a11 * a20) := by
  rw [Matrix.det_fin_three]
  simp only [Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
    Matrix.head_cons, Matrix.tail_cons]; ring
private lemma uIcc_subset_Ioi_of_pos {a b : ℝ} (ha : 0 < a) (hb : 0 < b) : uIcc a b ⊆ Ioi 0 :=
  fun _ hx ↦ lt_of_lt_of_le (lt_min ha hb) hx.1
private lemma hasDerivAt_fst_comp {g : ℝ → ℝ → ℝ} {L : ℝ × ℝ →L[ℝ] ℝ} {p s : ℝ}
    (hd : HasFDerivAt (Function.uncurry g) L (p, s)) : HasDerivAt (fun q ↦ g q s) (L (1, 0)) p := by
  change HasDerivAt (Function.uncurry g ∘ fun q ↦ (q, s)) (L (1, 0)) p
  exact hd.comp_hasDerivAt p ((hasDerivAt_id' p).prodMk (hasDerivAt_const p s))
private lemma hasDerivAt_snd_comp {g : ℝ → ℝ → ℝ} {L : ℝ × ℝ →L[ℝ] ℝ} {p s : ℝ}
    (hd : HasFDerivAt (Function.uncurry g) L (p, s)) : HasDerivAt (fun η ↦ g p η) (L (0, 1)) s := by
  change HasDerivAt (Function.uncurry g ∘ fun η ↦ (p, η)) (L (0, 1)) s
  exact hd.comp_hasDerivAt s ((hasDerivAt_const s p).prodMk (hasDerivAt_id' s))
private noncomputable def psProj : EuclideanSpace ℝ (Fin 3) →L[ℝ] ℝ × ℝ :=
  (EuclideanSpace.proj (𝕜 := ℝ) 0).prod (EuclideanSpace.proj (𝕜 := ℝ) 2)
private lemma mapsTo_psProj : MapsTo psProj eulerDomain {ps : ℝ × ℝ | 0 < ps.1} := fun _ hw ↦ hw

/-! ### Thermodynamic Equations of State -/

/-- Smooth thermodynamic enthalpy law $h = h(p, s)$ on $\{(p, s) \mid 0 < p\}$ obeying the Second
Law $dh = v\,dp + \theta\,ds$ with $v > 0$, $\theta > 0$, $\partial_p v < 0$, and
$\partial_p c > 0$. -/
structure ThermodynamicEnthalpy where
  /-- Specific enthalpy $h(p, s)$. -/
  enthalpy : ℝ → ℝ → ℝ
  /-- $C^4$ smoothness of $h$ on $\{(p, s) \mid 0 < p\}$, ensuring $C^2$ acoustic impedance. -/
  contDiffOn_enthalpy : ContDiffOn ℝ 4 (Function.uncurry enthalpy) {ps : ℝ × ℝ | 0 < ps.1}
  /-- Positivity of specific volume $v(p, s) = \partial_p h(p, s) > 0$. -/
  specificVolume_pos : ∀ {p : ℝ}, 0 < p → ∀ s : ℝ, 0 < deriv (fun q ↦ enthalpy q s) p
  /-- Positivity of temperature $\theta(p, s) = \partial_s h(p, s) > 0$. -/
  temperature_pos : ∀ {p : ℝ}, 0 < p → ∀ s : ℝ, 0 < deriv (fun η ↦ enthalpy p η) s
  /-- Compressibility $\partial_p v(p, s) < 0$. -/
  deriv_specificVolume_neg :
    ∀ {p : ℝ}, 0 < p → ∀ s : ℝ, deriv (fun q ↦ deriv (fun r ↦ enthalpy r s) q) p < 0
  /-- Genuine nonlinearity $\partial_p c(p, s) > 0$. -/
  deriv_acousticImpedance_pos : ∀ {p : ℝ}, 0 < p → ∀ s : ℝ,
    0 < deriv (fun q ↦ Real.sqrt (-1 / deriv (fun r ↦ deriv (fun τ ↦ enthalpy τ s) r) q)) p

namespace ThermodynamicEnthalpy
variable (H : ThermodynamicEnthalpy)
/-- Specific volume $v(p, s) := \partial_p h(p, s)$. -/
noncomputable def specificVolume (p s : ℝ) : ℝ := deriv (fun q ↦ H.enthalpy q s) p
/-- Absolute temperature $\theta(p, s) := \partial_s h(p, s)$. -/
noncomputable def temperature (p s : ℝ) : ℝ := deriv (fun η ↦ H.enthalpy p η) s
/-- Specific internal energy $e(p, s) := h(p, s) - p v(p, s)$. -/
noncomputable def internalEnergy (p s : ℝ) : ℝ := H.enthalpy p s - p * H.specificVolume p s
/-- Acoustic impedance $c(p, s) := \sqrt{-1 / \partial_p v(p, s)}$. -/
noncomputable def acousticImpedance (p s : ℝ) : ℝ :=
  Real.sqrt (-1 / deriv (fun q ↦ H.specificVolume q s) p)
/-- Eulerian speed of sound $a(p, s) := c(p, s) v(p, s)$. -/
noncomputable def soundSpeed (p s : ℝ) : ℝ := H.acousticImpedance p s * H.specificVolume p s
theorem specificVolume_def (p s : ℝ) : H.specificVolume p s = deriv (H.enthalpy · s) p := by
  rw [specificVolume]
theorem temperature_def (p s : ℝ) : H.temperature p s = deriv (H.enthalpy p) s := by
  rw [temperature]
theorem internalEnergy_def (p s : ℝ) :
    H.internalEnergy p s = H.enthalpy p s - p * H.specificVolume p s := by rw [internalEnergy]
theorem soundSpeed_def (p s : ℝ) :
    H.soundSpeed p s = H.acousticImpedance p s * H.specificVolume p s := by rw [soundSpeed]
private def posPlane : Set (ℝ × ℝ) := {ps | 0 < ps.1}
private lemma isOpen_posPlane : IsOpen posPlane := isOpen_lt continuous_const continuous_fst
/-- Positivity of acoustic impedance $c(p, s) > 0$. -/
theorem acousticImpedance_pos {p : ℝ} (hp : 0 < p) (s : ℝ) : 0 < H.acousticImpedance p s :=
  Real.sqrt_pos.mpr (div_pos_of_neg_of_neg (by norm_num) (H.deriv_specificVolume_neg hp s))
/-- Compressibility relation $\partial_p v(p, s) = -1 / c(p, s)^2$. -/
theorem deriv_specificVolume_eq_neg_inv_sq {p : ℝ} (hp : 0 < p) (s : ℝ) :
    deriv (fun q ↦ H.specificVolume q s) p = -((H.acousticImpedance p s) ^ 2)⁻¹ := by
  have hsq : (H.acousticImpedance p s) ^ 2 = -1 / deriv (fun q ↦ H.specificVolume q s) p :=
    Real.sq_sqrt (le_of_lt (div_pos_of_neg_of_neg (by norm_num) (H.deriv_specificVolume_neg hp s)))
  have hvp := ne_of_lt (H.deriv_specificVolume_neg hp s); rw [hsq]; field_simp
/-- Positivity of Eulerian sound speed $a(p, s) > 0$. -/
theorem soundSpeed_pos {p : ℝ} (hp : 0 < p) (s : ℝ) : 0 < H.soundSpeed p s :=
  mul_pos (H.acousticImpedance_pos hp s) (H.specificVolume_pos hp s)

private lemma hasFDerivAt_of_contDiffOn {g : ℝ → ℝ → ℝ} {n : WithTop ℕ∞} (hn : 1 ≤ n)
    (hg : ContDiffOn ℝ n (Function.uncurry g) posPlane) {p s : ℝ} (hp : 0 < p) :
    HasFDerivAt (Function.uncurry g)
      (deriv (fun q ↦ g q s) p • .fst ℝ ℝ ℝ + deriv (fun η ↦ g p η) s • .snd ℝ ℝ ℝ) (p, s) := by
  have hd := ((hg (p, s) hp).contDiffAt (isOpen_posPlane.mem_nhds hp)).differentiableAt
    (ne_of_gt (lt_of_lt_of_le zero_lt_one hn)) |>.hasFDerivAt
  refine hd.congr_fderiv (ContinuousLinearMap.ext fun ⟨dp, ds⟩ ↦ ?_)
  conv_lhs => rw [show (dp, ds) = dp • ((1 : ℝ), (0 : ℝ)) + ds • ((0 : ℝ), (1 : ℝ)) by simp]
  rw [map_add, map_smul, map_smul, (hasDerivAt_fst_comp hd).deriv, (hasDerivAt_snd_comp hd).deriv]
  simp [mul_comm]
private lemma contDiffOn_partial_fst {g : ℝ → ℝ → ℝ} {k n : WithTop ℕ∞} (hkn : k + 1 ≤ n)
    (hg : ContDiffOn ℝ n (Function.uncurry g) posPlane) :
    ContDiffOn ℝ k (fun ps : ℝ × ℝ ↦ deriv (fun q ↦ g q ps.2) ps.1) posPlane :=
  ((hg.fderiv_of_isOpen isOpen_posPlane hkn).clm_apply
    (contDiffOn_const (c := ((1 : ℝ), (0 : ℝ))))).congr fun ⟨p, s⟩ hp ↦ by
      simpa using congr_arg (fun L : ℝ × ℝ →L[ℝ] ℝ ↦ L (1, 0))
        (hasFDerivAt_of_contDiffOn (le_trans (by norm_num) hkn) hg hp).fderiv.symm

/-- Second Law of Thermodynamics $dh = v\,dp + \theta\,ds$ as a Fréchet derivative. -/
theorem hasFDerivAt_enthalpy {p s : ℝ} (hp : 0 < p) : HasFDerivAt (Function.uncurry H.enthalpy)
    (H.specificVolume p s • .fst ℝ ℝ ℝ + H.temperature p s • .snd ℝ ℝ ℝ) (p, s) :=
  hasFDerivAt_of_contDiffOn (by norm_num) H.contDiffOn_enthalpy hp
/-- Pressure partial derivative $\partial_p h(p, s) = v(p, s)$ at fixed entropy. -/
theorem hasDerivAt_enthalpy_fst {p : ℝ} (hp : 0 < p) (s : ℝ) :
    HasDerivAt (fun q ↦ H.enthalpy q s) (H.specificVolume p s) p := by
  simpa using hasDerivAt_fst_comp (H.hasFDerivAt_enthalpy (p := p) (s := s) hp)
/-- $C^3$ smoothness of specific volume $v(p, s)$ on $p > 0$. -/
theorem contDiffOn_specificVolume :
    ContDiffOn ℝ 3 (Function.uncurry H.specificVolume) {ps : ℝ × ℝ | 0 < ps.1} :=
  contDiffOn_partial_fst (by norm_num) H.contDiffOn_enthalpy
/-- Fréchet derivative of specific volume $v(p, s)$ on $p > 0$. -/
theorem hasFDerivAt_specificVolume {p s : ℝ} (hp : 0 < p) :
    HasFDerivAt (Function.uncurry H.specificVolume)
      (deriv (fun q ↦ H.specificVolume q s) p • .fst ℝ ℝ ℝ +
        deriv (fun η ↦ H.specificVolume p η) s • .snd ℝ ℝ ℝ) (p, s) :=
  hasFDerivAt_of_contDiffOn (by norm_num) H.contDiffOn_specificVolume hp
/-- Pressure partial derivative $\partial_p v(p, s) = -c(p, s)^{-2}$ at fixed entropy. -/
theorem hasDerivAt_specificVolume_fst {p : ℝ} (hp : 0 < p) (s : ℝ) :
    HasDerivAt (fun q ↦ H.specificVolume q s) (-((H.acousticImpedance p s) ^ 2)⁻¹) p := by
  simpa [H.deriv_specificVolume_eq_neg_inv_sq hp s] using
    hasDerivAt_fst_comp (H.hasFDerivAt_specificVolume (p := p) (s := s) hp)
/-- $C^2$ smoothness of acoustic impedance $c(p, s)$ on $p > 0$. -/
theorem contDiffOn_acousticImpedance :
    ContDiffOn ℝ 2 (Function.uncurry H.acousticImpedance) {ps : ℝ × ℝ | 0 < ps.1} := by
  have hvp_cd := contDiffOn_partial_fst (k := 2) (by norm_num) H.contDiffOn_specificVolume
  intro ps hps; have hvp := H.deriv_specificVolume_neg hps ps.2
  exact (Real.contDiffAt_sqrt (ne_of_gt (div_pos_of_neg_of_neg (by norm_num) hvp))).of_le le_top
    |>.comp_contDiffWithinAt ps (contDiffWithinAt_const.div (hvp_cd ps hps) (ne_of_lt hvp))
/-- Fréchet derivative of acoustic impedance $c(p, s)$ on $p > 0$. -/
theorem hasFDerivAt_acousticImpedance {p s : ℝ} (hp : 0 < p) :
    HasFDerivAt (Function.uncurry H.acousticImpedance)
      (deriv (fun q ↦ H.acousticImpedance q s) p • .fst ℝ ℝ ℝ +
        deriv (fun η ↦ H.acousticImpedance p η) s • .snd ℝ ℝ ℝ) (p, s) :=
  hasFDerivAt_of_contDiffOn (by norm_num) H.contDiffOn_acousticImpedance hp
/-- Continuity of inverse acoustic impedance $p \mapsto c(p, s)^{-1}$ on $(0, \infty)$. -/
theorem continuousOn_inv_acousticImpedance (s : ℝ) :
    ContinuousOn (fun p ↦ (H.acousticImpedance p s)⁻¹) (Ioi 0) := fun _ hp ↦
  ((H.contDiffOn_acousticImpedance.continuousOn.continuousWithinAt hp).comp
    (continuousWithinAt_id.prodMk continuousWithinAt_const) fun _ hq ↦ hq).inv₀
    (ne_of_gt (H.acousticImpedance_pos hp s))
/-- $C^2$ smoothness of Eulerian sound speed $a(p, s)$ on $p > 0$. -/
theorem contDiffOn_soundSpeed :
    ContDiffOn ℝ 2 (Function.uncurry H.soundSpeed) {ps : ℝ × ℝ | 0 < ps.1} :=
  H.contDiffOn_acousticImpedance.mul (H.contDiffOn_specificVolume.of_le (by norm_num))

end ThermodynamicEnthalpy

private lemma deriv_polyH_p {γ : ℝ} (hγ : 1 < γ) {p : ℝ} (hp : 0 < p) (s : ℝ) :
    deriv (fun q ↦ γ / (γ - 1) * Real.exp (s / γ) * q ^ ((γ - 1) / γ)) p =
      Real.exp (s / γ) * p ^ (-1 / γ) := by
  have hγ0 : γ ≠ 0 := ne_of_gt (lt_trans zero_lt_one hγ)
  have hγ1 : γ - 1 ≠ 0 := sub_ne_zero.mpr (ne_of_gt hγ)
  rw [((Real.hasDerivAt_rpow_const (p := (γ - 1) / γ) (Or.inl (ne_of_gt hp))).const_mul _).deriv,
    show (γ - 1) / γ - 1 = -1 / γ by field_simp; ring]; field_simp
private lemma deriv2_polyH_p {γ : ℝ} (hγ : 1 < γ) {p : ℝ} (hp : 0 < p) (s : ℝ) :
    deriv (fun q ↦ deriv (fun r ↦ γ / (γ - 1) * Real.exp (s / γ) * r ^ ((γ - 1) / γ)) q) p =
      Real.exp (s / γ) * (-1 / γ * p ^ (-1 / γ - 1)) := by
  have hveq : ∀ᶠ q in 𝓝 p,
      deriv (fun r ↦ γ / (γ - 1) * Real.exp (s / γ) * r ^ ((γ - 1) / γ)) q =
        Real.exp (s / γ) * q ^ (-1 / γ) := by
    filter_upwards [Ioi_mem_nhds hp] with q hq using deriv_polyH_p hγ hq s
  rw [Filter.EventuallyEq.deriv_eq hveq,
    ((Real.hasDerivAt_rpow_const (p := -1 / γ) (Or.inl (ne_of_gt hp))).const_mul _).deriv]
private lemma polyC_formula {γ : ℝ} (hγ : 1 < γ) {p : ℝ} (hp : 0 < p) (s : ℝ) :
    Real.sqrt (-1 / deriv (fun q ↦ deriv
      (fun r ↦ γ / (γ - 1) * Real.exp (s / γ) * r ^ ((γ - 1) / γ)) q) p) =
      Real.sqrt γ * Real.exp (-s / (2 * γ)) * p ^ ((γ + 1) / (2 * γ)) := by
  have hγ0 : 0 < γ := lt_trans zero_lt_one hγ
  rw [deriv2_polyH_p hγ hp s]
  have harg : -1 / (Real.exp (s / γ) * (-1 / γ * p ^ (-1 / γ - 1))) =
      (Real.sqrt γ * Real.exp (-s / (2 * γ)) * p ^ ((γ + 1) / (2 * γ))) ^ 2 := by
    rw [mul_pow, mul_pow, Real.sq_sqrt (le_of_lt hγ0), ← Real.exp_nat_mul, ← Real.rpow_natCast,
      ← Real.rpow_mul (le_of_lt hp), show (2 : ℕ) * (-s / (2 * γ)) = -(s / γ) by
        push_cast; field_simp, Real.exp_neg, show (γ + 1) / (2 * γ) * (2 : ℕ) = -(-1 / γ - 1) by
        push_cast; field_simp; ring, Real.rpow_neg (le_of_lt hp)]; field_simp
  rw [harg, Real.sqrt_sq (by positivity)]

/-- Ideal polytropic gas enthalpy $h(p, s) = \frac{\gamma}{\gamma - 1} e^{s / \gamma}
p^{(\gamma - 1) / \gamma}$ for adiabatic exponent $\gamma > 1$. -/
noncomputable def polytropicEnthalpy (γ : ℝ) (hγ : 1 < γ) : ThermodynamicEnthalpy where
  enthalpy p s := γ / (γ - 1) * Real.exp (s / γ) * p ^ ((γ - 1) / γ)
  contDiffOn_enthalpy := fun ps hps ↦
    ((contDiffWithinAt_const (c := γ / (γ - 1))).mul (Real.contDiff_exp.contDiffWithinAt.comp
      ps (contDiffWithinAt_snd.div_const γ) (mapsTo_univ _ _))).mul
      ((Real.contDiffAt_rpow_const_of_ne (ne_of_gt hps)).comp_contDiffWithinAt ps
        contDiffWithinAt_fst)
  specificVolume_pos := fun hp s ↦ by rw [deriv_polyH_p hγ hp s]; positivity
  temperature_pos := fun {p} hp s ↦ by
    have hγ0 : 0 < γ := lt_trans zero_lt_one hγ; have hγ1 : 0 < γ - 1 := sub_pos.mpr hγ
    have he : HasDerivAt (fun η ↦ γ / (γ - 1) * Real.exp (η / γ) * p ^ ((γ - 1) / γ))
        ((γ - 1)⁻¹ * Real.exp (s / γ) * p ^ ((γ - 1) / γ)) s :=
      ((((hasDerivAt_id' s).div_const γ).exp.const_mul (γ / (γ - 1))).mul_const _).congr_deriv
        (by field_simp)
    rw [he.deriv]; positivity
  deriv_specificVolume_neg := fun hp s ↦ by
    rw [deriv2_polyH_p hγ hp s]
    exact mul_neg_of_pos_of_neg (Real.exp_pos _) (mul_neg_of_neg_of_pos
      (div_neg_of_neg_of_pos (by norm_num) (lt_trans zero_lt_one hγ)) (Real.rpow_pos_of_pos hp _))
  deriv_acousticImpedance_pos := fun {p} hp s ↦ by
    have hγ0 : 0 < γ := lt_trans zero_lt_one hγ
    have hceq : ∀ᶠ q in 𝓝 p, Real.sqrt (-1 / deriv (fun r ↦ deriv
        (fun τ ↦ γ / (γ - 1) * Real.exp (s / γ) * τ ^ ((γ - 1) / γ)) r) q) =
        Real.sqrt γ * Real.exp (-s / (2 * γ)) * q ^ ((γ + 1) / (2 * γ)) := by
      filter_upwards [Ioi_mem_nhds hp] with q hq using polyC_formula hγ hq s
    rw [Filter.EventuallyEq.deriv_eq hceq,
      ((Real.hasDerivAt_rpow_const (p := (γ + 1) / (2 * γ)) (Or.inl (ne_of_gt hp))).const_mul
        _).deriv]; positivity

@[simp] theorem polytropicEnthalpy_specificVolume {γ : ℝ} (hγ : 1 < γ) {p : ℝ} (hp : 0 < p)
    (s : ℝ) : (polytropicEnthalpy γ hγ).specificVolume p s = Real.exp (s / γ) * p ^ (-1 / γ) :=
  deriv_polyH_p hγ hp s
/-- Polytropic enthalpy-volume relation $h(p, s) = \frac{\gamma}{\gamma - 1} p v(p, s)$. -/
theorem polytropicEnthalpy_eq_mul_specificVolume {γ : ℝ} (hγ : 1 < γ) {p : ℝ} (hp : 0 < p)
    (s : ℝ) : (polytropicEnthalpy γ hγ).enthalpy p s =
      γ / (γ - 1) * p * (polytropicEnthalpy γ hγ).specificVolume p s := by
  have hγ0 : γ ≠ 0 := ne_of_gt (lt_trans zero_lt_one hγ)
  rw [polytropicEnthalpy_specificVolume hγ hp s]
  change γ / (γ - 1) * Real.exp (s / γ) * p ^ ((γ - 1) / γ) = _
  have hp1 : p ^ (1 : ℝ) * p ^ (-1 / γ) = p ^ ((γ - 1) / γ) := by
    rw [← Real.rpow_add hp]; congr 1; field_simp; ring
  rw [Real.rpow_one] at hp1; rw [← hp1]; ring
@[simp] theorem polytropicEnthalpy_acousticImpedance {γ : ℝ} (hγ : 1 < γ) {p : ℝ} (hp : 0 < p)
    (s : ℝ) : (polytropicEnthalpy γ hγ).acousticImpedance p s =
      Real.sqrt γ * Real.exp (-s / (2 * γ)) * p ^ ((γ + 1) / (2 * γ)) := polyC_formula hγ hp s
@[simp] theorem polytropicEnthalpy_soundSpeed {γ : ℝ} (hγ : 1 < γ) {p : ℝ} (hp : 0 < p) (s : ℝ) :
    (polytropicEnthalpy γ hγ).soundSpeed p s =
      Real.sqrt γ * Real.exp (s / (2 * γ)) * p ^ ((γ - 1) / (2 * γ)) := by
  have hγ0 : γ ≠ 0 := ne_of_gt (lt_trans zero_lt_one hγ)
  rw [ThermodynamicEnthalpy.soundSpeed, polytropicEnthalpy_acousticImpedance hγ hp s,
    polytropicEnthalpy_specificVolume hγ hp s]
  have hexp : Real.exp (-s / (2 * γ)) * Real.exp (s / γ) = Real.exp (s / (2 * γ)) := by
    rw [← Real.exp_add]; congr 1; field_simp; ring
  have hpow : p ^ ((γ + 1) / (2 * γ)) * p ^ (-1 / γ) = p ^ ((γ - 1) / (2 * γ)) := by
    rw [← Real.rpow_add hp]; congr 1; field_simp; ring
  linear_combination Real.sqrt γ * p ^ ((γ - 1) / (2 * γ)) * hexp +
    Real.sqrt γ * (Real.exp (-s / (2 * γ)) * Real.exp (s / γ)) * hpow
/-! ### Lagrangian Euler System, Eigensystem, and Simple Waves -/
/-- Conserved vector $q^L(w) = (-v, u, \frac{1}{2} u^2 + h - p v)$ in Lagrangian coordinates. -/
noncomputable def eulerConservedL (H : ThermodynamicEnthalpy)
    (w : EuclideanSpace ℝ (Fin 3)) : EuclideanSpace ℝ (Fin 3) :=
  vec3 (-H.specificVolume (w 0) (w 2)) (w 1)
    (2⁻¹ * (w 1) ^ 2 + H.enthalpy (w 0) (w 2) - w 0 * H.specificVolume (w 0) (w 2))
@[simp] theorem eulerConservedL_zero (H : ThermodynamicEnthalpy) (w) :
    eulerConservedL H w 0 = -H.specificVolume (w 0) (w 2) := by simp [eulerConservedL]
@[simp] theorem eulerConservedL_one (H : ThermodynamicEnthalpy) (w) :
    eulerConservedL H w 1 = w 1 := by simp [eulerConservedL]
@[simp] theorem eulerConservedL_two (H : ThermodynamicEnthalpy) (w) : eulerConservedL H w 2 =
    2⁻¹ * (w 1) ^ 2 + H.enthalpy (w 0) (w 2) - w 0 * H.specificVolume (w 0) (w 2) := by
  simp [eulerConservedL]
/-- Third conserved component equals total specific energy $\frac{1}{2} u^2 + e$. -/
theorem eulerConservedL_two_eq_internalEnergy (H : ThermodynamicEnthalpy) (w) :
    eulerConservedL H w 2 = 2⁻¹ * (w 1) ^ 2 + H.internalEnergy (w 0) (w 2) := by
  rw [eulerConservedL_two, H.internalEnergy_def, add_sub_assoc]

/-- Flux vector $f^L(w) = (u, p, u p)$ in Lagrangian coordinates. -/
noncomputable def eulerFluxL (w : EuclideanSpace ℝ (Fin 3)) : EuclideanSpace ℝ (Fin 3) :=
  vec3 (w 1) (w 0) (w 1 * w 0)
@[simp] theorem eulerFluxL_zero (w) : eulerFluxL w 0 = w 1 := by simp [eulerFluxL]
@[simp] theorem eulerFluxL_one (w) : eulerFluxL w 1 = w 0 := by simp [eulerFluxL]
@[simp] theorem eulerFluxL_two (w) : eulerFluxL w 2 = w 1 * w 0 := by simp [eulerFluxL]

/-- Quasilinear Jacobian matrix $Dq^L(w)$ of Lagrangian conserved quantities. -/
noncomputable def eulerJacobianConservedL (H : ThermodynamicEnthalpy)
    (w : EuclideanSpace ℝ (Fin 3)) : Matrix (Fin 3) (Fin 3) ℝ :=
  let vp := deriv (fun q ↦ H.specificVolume q (w 2)) (w 0)
  let vs := deriv (fun η ↦ H.specificVolume (w 0) η) (w 2)
  Matrix.of ![![-vp, 0, -vs], ![0, 1, 0], ![-w 0 * vp, w 1, H.temperature (w 0) (w 2) - w 0 * vs]]
/-- Quasilinear Jacobian matrix $Df^L(w)$ of Lagrangian fluxes. -/
def eulerJacobianFluxL (w : EuclideanSpace ℝ (Fin 3)) : Matrix (Fin 3) (Fin 3) ℝ :=
  Matrix.of ![![0, 1, 0], ![1, 0, 0], ![w 1, w 0, 0]]

/-- Fréchet derivative $Dq^L(w)$ on `eulerDomain`. -/
theorem fderiv_eulerConservedL (H : ThermodynamicEnthalpy)
    {w : EuclideanSpace ℝ (Fin 3)} (hw : w ∈ eulerDomain) :
    fderiv ℝ (eulerConservedL H) w =
      (eulerJacobianConservedL H w).toEuclideanLin.toContinuousLinearMap := by
  have hv := (H.hasFDerivAt_specificVolume (s := w 2) hw).comp w (psProj.hasFDerivAt (x := w))
  have hh := (H.hasFDerivAt_enthalpy (s := w 2) hw).comp w (psProj.hasFDerivAt (x := w))
  have hp := (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 3)).hasFDerivAt (x := w)
  have hu := (EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 3)).hasFDerivAt (x := w)
  exact (hasFDerivAt_vec3
    (hv.neg.congr_fderiv (ContinuousLinearMap.ext fun x ↦ by
      simp only [linForm3, psProj, neg_apply, ContinuousLinearMap.comp_apply, add_apply,
        smul_apply, ContinuousLinearMap.prod_apply, ContinuousLinearMap.coe_fst',
        ContinuousLinearMap.coe_snd', EuclideanSpace.proj, PiLp.proj_apply, smul_eq_mul]; ring))
    (hu.congr_fderiv (ContinuousLinearMap.ext fun x ↦ by simp [linForm3]))
    (((((hu.pow 2).const_mul (2⁻¹ : ℝ)).add hh).sub (hp.mul hv)).congr_fderiv
      (ContinuousLinearMap.ext fun x ↦ by
        simp only [linForm3, psProj, sub_apply, add_apply, smul_apply,
          ContinuousLinearMap.comp_apply, ContinuousLinearMap.prod_apply,
          ContinuousLinearMap.coe_fst', ContinuousLinearMap.coe_snd', Function.comp_apply,
          Function.uncurry_apply_pair, EuclideanSpace.proj, PiLp.proj_apply, smul_eq_mul]
        ring))).fderiv

/-- Fréchet derivative $Df^L(w)$. -/
theorem fderiv_eulerFluxL (w : EuclideanSpace ℝ (Fin 3)) :
    fderiv ℝ eulerFluxL w = (eulerJacobianFluxL w).toEuclideanLin.toContinuousLinearMap := by
  have hp := (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 3)).hasFDerivAt (x := w)
  have hu := (EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 3)).hasFDerivAt (x := w)
  exact (hasFDerivAt_vec3 (hu.congr_fderiv (ContinuousLinearMap.ext fun x ↦ by simp [linForm3]))
    (hp.congr_fderiv (ContinuousLinearMap.ext fun x ↦ by simp [linForm3]))
    ((hu.mul hp).congr_fderiv (ContinuousLinearMap.ext fun x ↦ by simp [linForm3]))).fderiv

/-- Right generalized eigenvectors $r_-(w), r_0(w), r_+(w)$ in Lagrangian coordinates. -/
noncomputable def eulerEigenvecL (H : ThermodynamicEnthalpy) (k : Fin 3)
    (w : EuclideanSpace ℝ (Fin 3)) : EuclideanSpace ℝ (Fin 3) :=
  match k with
  | 0 => vec3 (-1) (H.acousticImpedance (w 0) (w 2))⁻¹ 0
  | 1 => vec3 0 0 1
  | 2 => vec3 1 (H.acousticImpedance (w 0) (w 2))⁻¹ 0
@[simp] theorem eulerEigenvecL_zero (H : ThermodynamicEnthalpy) (w) :
    eulerEigenvecL H 0 w = vec3 (-1) (H.acousticImpedance (w 0) (w 2))⁻¹ 0 := by rfl
@[simp] theorem eulerEigenvecL_one (H) (w) : eulerEigenvecL H 1 w = vec3 0 0 1 := by rfl
@[simp] theorem eulerEigenvecL_two (H : ThermodynamicEnthalpy) (w) :
    eulerEigenvecL H 2 w = vec3 1 (H.acousticImpedance (w 0) (w 2))⁻¹ 0 := by rfl

/-- Characteristic speeds $\lambda_- = -c$, $\lambda_0 = 0$, $\lambda_+ = c$ in Lagrangian
coordinates. -/
noncomputable def eulerEigenvalL (H : ThermodynamicEnthalpy) (k : Fin 3)
    (w : EuclideanSpace ℝ (Fin 3)) : ℝ :=
  match k with
  | 0 => -H.acousticImpedance (w 0) (w 2)
  | 1 => 0
  | 2 => H.acousticImpedance (w 0) (w 2)
@[simp] theorem eulerEigenvalL_zero (H : ThermodynamicEnthalpy) (w) :
    eulerEigenvalL H 0 w = -H.acousticImpedance (w 0) (w 2) := by rfl
@[simp] theorem eulerEigenvalL_one (H) (w) : eulerEigenvalL H 1 w = 0 := by rfl
@[simp] theorem eulerEigenvalL_two (H : ThermodynamicEnthalpy) (w) :
    eulerEigenvalL H 2 w = H.acousticImpedance (w 0) (w 2) := by rfl

/-- Strictly hyperbolic $3 \times 3$ compressible Euler equations in Lagrangian coordinates. -/
noncomputable def eulerLagrangianLaw (H : ThermodynamicEnthalpy) : ConservationLaw 3 where
  domain := eulerDomain; isOpen_domain := isOpen_eulerDomain
  conserved := eulerConservedL H; flux := eulerFluxL
  contDiffOn_conserved := by
    have hproj := (psProj.contDiff (n := 2)).contDiffOn (s := eulerDomain)
    have hv := (H.contDiffOn_specificVolume.of_le (by norm_num)).comp hproj mapsTo_psProj
    have hh := (H.contDiffOn_enthalpy.of_le (by norm_num)).comp hproj mapsTo_psProj
    have hc2 (i : Fin 3) : ContDiffOn ℝ 2 (EuclideanSpace.proj (𝕜 := ℝ) i) eulerDomain :=
      (EuclideanSpace.proj (𝕜 := ℝ) i).contDiff.contDiffOn
    exact contDiffOn_vec3 hv.neg (hc2 1)
      (((contDiffOn_const.mul ((hc2 1).pow 2)).add hh).sub ((hc2 0).mul hv))
  contDiffOn_flux := by
    have hc2 (i : Fin 3) : ContDiffOn ℝ 2 (EuclideanSpace.proj (𝕜 := ℝ) i) eulerDomain :=
      (EuclideanSpace.proj (𝕜 := ℝ) i).contDiff.contDiffOn
    exact contDiffOn_vec3 (hc2 1) (hc2 0) ((hc2 1).mul (hc2 0))
  det_fderiv_conserved_ne_zero := fun w hw ↦ by
    have hdet : (eulerJacobianConservedL H w).det =
        -deriv (fun q ↦ H.specificVolume q (w 2)) (w 0) * H.temperature (w 0) (w 2) := by
      dsimp [eulerJacobianConservedL]; rw [det_matrix3]; ring
    rw [fderiv_eulerConservedL H hw, det_toEuclideanLin, hdet]
    exact ne_of_gt (mul_pos (neg_pos.mpr (H.deriv_specificVolume_neg hw (w 2)))
      (H.temperature_pos hw (w 2)))
  eigenval := eulerEigenvalL H; eigenvec := eulerEigenvecL H
  contDiffOn_eigenval := fun k ↦ by
    have hc := (H.contDiffOn_acousticImpedance.of_le (by norm_num)).comp
      (psProj.contDiff (n := 1)).contDiffOn mapsTo_psProj
    fin_cases k <;> [exact hc.neg; exact contDiffOn_const; exact hc]
  contDiffOn_eigenvec := fun k ↦ by
    have hc := (H.contDiffOn_acousticImpedance.of_le (by norm_num)).comp
      (psProj.contDiff (n := 1)).contDiffOn mapsTo_psProj
    have hcinv : ContDiffOn ℝ 1
        (fun w : EuclideanSpace ℝ (Fin 3) ↦ (H.acousticImpedance (w 0) (w 2))⁻¹) eulerDomain :=
      fun w hw ↦ (hc w hw).inv (ne_of_gt (H.acousticImpedance_pos hw (w 2)))
    fin_cases k <;> [exact contDiffOn_vec3 contDiffOn_const hcinv contDiffOn_const;
      exact contDiffOn_vec3 contDiffOn_const contDiffOn_const contDiffOn_const;
      exact contDiffOn_vec3 contDiffOn_const hcinv contDiffOn_const]
  eigenvec_ne_zero := fun k w _ h0 ↦ by
    fin_cases k <;> [have := congr_arg (· 0) h0; have := congr_arg (· 2) h0;
      have := congr_arg (· 0) h0] <;> simp at this
  generalized_eigenvalue := fun k w hw ↦ by
    rw [fderiv_eulerFluxL w, fderiv_eulerConservedL H hw]
    have hc : H.acousticImpedance (w 0) (w 2) ≠ 0 := ne_of_gt (H.acousticImpedance_pos hw (w 2))
    have hvp := H.deriv_specificVolume_eq_neg_inv_sq hw (w 2)
    fin_cases k <;> refine ext_fin3 ?_ ?_ ?_ <;> (
      simp only [Fin.isValue, LinearMap.coe_toContinuousLinearMap', Matrix.toEuclideanLin,
        Matrix.toLpLin_apply, Matrix.mulVec, dotProduct, Fin.sum_univ_three, PiLp.smul_apply,
        smul_eq_mul, eulerJacobianFluxL, eulerJacobianConservedL, eulerEigenvecL, eulerEigenvalL,
        Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
        Matrix.head_cons, Matrix.tail_cons, vec3_zero, vec3_one, vec3_two, hvp]
      field_simp [hc]; ring)
  strictly_hyperbolic := fun w hw i j hij ↦ by
    have hc := H.acousticImpedance_pos hw (w 2)
    fin_cases i <;> fin_cases j <;> simp only [Fin.isValue, Fin.zero_eta, Fin.mk_one,
      Fin.reduceFinMk, Fin.reduceLT, eulerEigenvalL_zero, eulerEigenvalL_one,
      eulerEigenvalL_two] at hij ⊢ <;> linarith
@[simp] theorem eulerLagrangianLaw_domain (H) : (eulerLagrangianLaw H).domain = eulerDomain := by
  rw [eulerLagrangianLaw]
@[simp] theorem eulerLagrangianLaw_conserved (H) :
    (eulerLagrangianLaw H).conserved = eulerConservedL H := by rw [eulerLagrangianLaw]
@[simp] theorem eulerLagrangianLaw_flux (H) : (eulerLagrangianLaw H).flux = eulerFluxL := by
  rw [eulerLagrangianLaw]
@[simp] theorem eulerLagrangianLaw_eigenval (H) :
    (eulerLagrangianLaw H).eigenval = eulerEigenvalL H := by rw [eulerLagrangianLaw]
@[simp] theorem eulerLagrangianLaw_eigenvec (H) :
    (eulerLagrangianLaw H).eigenvec = eulerEigenvecL H := by rw [eulerLagrangianLaw]

/-- Genuine nonlinearity of the backward ($0$-th) Lagrangian Euler family. -/
theorem isGenuinelyNonlinear_eulerLagrangianLaw_zero (H : ThermodynamicEnthalpy) :
    (eulerLagrangianLaw H).IsGenuinelyNonlinear 0 := fun w hw ↦ by
  rw [ConservationLaw.charNonlinearity_def]
  change 0 < fderiv ℝ (-(Function.uncurry H.acousticImpedance ∘ psProj)) w (eulerEigenvecL H 0 w)
  rw [(((H.hasFDerivAt_acousticImpedance hw).comp w (psProj.hasFDerivAt (x := w))).neg).fderiv]
  simpa [psProj, ThermodynamicEnthalpy.acousticImpedance, ThermodynamicEnthalpy.specificVolume]
    using H.deriv_acousticImpedance_pos hw (w 2)
/-- Linear degeneracy of the stationary ($1$-st) entropy contact family. -/
theorem isLinearlyDegenerate_eulerLagrangianLaw_one (H : ThermodynamicEnthalpy) :
    (eulerLagrangianLaw H).IsLinearlyDegenerate 1 := fun w _ ↦ by
  rw [ConservationLaw.charNonlinearity_def]
  change fderiv ℝ (fun _ : EuclideanSpace ℝ (Fin 3) ↦ (0 : ℝ)) w (eulerEigenvecL H 1 w) = 0; simp
/-- Genuine nonlinearity of the forward ($2$-nd) Lagrangian Euler family. -/
theorem isGenuinelyNonlinear_eulerLagrangianLaw_two (H : ThermodynamicEnthalpy) :
    (eulerLagrangianLaw H).IsGenuinelyNonlinear 2 := fun w hw ↦ by
  rw [ConservationLaw.charNonlinearity_def]
  change 0 < fderiv ℝ (Function.uncurry H.acousticImpedance ∘ psProj) w (eulerEigenvecL H 2 w)
  rw [((H.hasFDerivAt_acousticImpedance hw).comp w (psProj.hasFDerivAt (x := w))).fderiv]
  simpa [psProj, ThermodynamicEnthalpy.acousticImpedance, ThermodynamicEnthalpy.specificVolume]
    using H.deriv_acousticImpedance_pos hw (w 2)
/-- Pure field types of `eulerLagrangianLaw H`. -/
theorem hasPureFieldTypes_eulerLagrangianLaw (H : ThermodynamicEnthalpy) :
    (eulerLagrangianLaw H).HasPureFieldTypes := fun k ↦ by
  fin_cases k <;> [exact Or.inl (isGenuinelyNonlinear_eulerLagrangianLaw_zero H);
    exact Or.inr (isLinearlyDegenerate_eulerLagrangianLaw_one H);
    exact Or.inl (isGenuinelyNonlinear_eulerLagrangianLaw_two H)]

/-- Parameterized simple wave curves $W_k(w, \zeta)$ integrating $r_k$. -/
noncomputable def eulerSimpleCurve (H : ThermodynamicEnthalpy) (k : Fin 3)
    (w : EuclideanSpace ℝ (Fin 3)) (ζ : ℝ) : EuclideanSpace ℝ (Fin 3) :=
  match k with
  | 0 => vec3 (w 0 - ζ) (w 1 + ∫ p in (w 0 - ζ)..(w 0), (H.acousticImpedance p (w 2))⁻¹) (w 2)
  | 1 => vec3 (w 0) (w 1) (w 2 + ζ)
  | 2 => vec3 (w 0 + ζ) (w 1 + ∫ p in (w 0)..(w 0 + ζ), (H.acousticImpedance p (w 2))⁻¹) (w 2)
@[simp] theorem eulerSimpleCurve_zero_family (H) (w) (ζ : ℝ) : eulerSimpleCurve H 0 w ζ =
    vec3 (w 0 - ζ) (w 1 + ∫ p in (w 0 - ζ)..(w 0), (H.acousticImpedance p (w 2))⁻¹) (w 2) := by rfl
@[simp] theorem eulerSimpleCurve_one_family (H) (w) (ζ : ℝ) :
    eulerSimpleCurve H 1 w ζ = vec3 (w 0) (w 1) (w 2 + ζ) := by rfl
@[simp] theorem eulerSimpleCurve_two_family (H) (w) (ζ : ℝ) : eulerSimpleCurve H 2 w ζ =
    vec3 (w 0 + ζ) (w 1 + ∫ p in (w 0)..(w 0 + ζ), (H.acousticImpedance p (w 2))⁻¹) (w 2) := by rfl
@[simp] theorem eulerSimpleCurve_at_zero (H) (k : Fin 3) (w) : eulerSimpleCurve H k w 0 = w := by
  fin_cases k <;> refine ext_fin3 ?_ ?_ ?_ <;> simp
/-- Backward simple-wave jump relations $u_r - u_l = -\int_{p_l}^{p_r} c(p, s_l)^{-1}\,dp$ and
$s_r = s_l$. -/
theorem eulerSimpleCurve_jump_zero (H : ThermodynamicEnthalpy) (w) (ζ : ℝ) :
    let wR := eulerSimpleCurve H 0 w ζ
    wR 1 - w 1 = -(∫ p in (w 0)..(wR 0), (H.acousticImpedance p (w 2))⁻¹) ∧ wR 2 = w 2 := by
  refine ⟨?_, by simp⟩; simp only [eulerSimpleCurve_zero_family, vec3_zero, vec3_one]
  rw [intervalIntegral.integral_symm (w 0) (w 0 - ζ)]; ring
/-- Forward simple-wave jump relations $u_r - u_l = \int_{p_l}^{p_r} c(p, s_l)^{-1}\,dp$ and
$s_r = s_l$. -/
theorem eulerSimpleCurve_jump_two (H : ThermodynamicEnthalpy) (w) (ζ : ℝ) :
    let wR := eulerSimpleCurve H 2 w ζ
    wR 1 - w 1 = (∫ p in (w 0)..(wR 0), (H.acousticImpedance p (w 2))⁻¹) ∧ wR 2 = w 2 :=
  ⟨by simp, by simp⟩
private lemma hasDerivAt_vec3_curve {f0 f1 f2 : ℝ → ℝ} {d0 d1 d2 ζ : ℝ}
    (h0 : HasDerivAt f0 d0 ζ) (h1 : HasDerivAt f1 d1 ζ) (h2 : HasDerivAt f2 d2 ζ) :
    HasDerivAt (fun τ ↦ vec3 (f0 τ) (f1 τ) (f2 τ)) (vec3 d0 d1 d2) ζ :=
  (h0.smul_const (EuclideanSpace.single (0 : Fin 3) (1 : ℝ))).add
    (h1.smul_const (EuclideanSpace.single (1 : Fin 3) (1 : ℝ))) |>.add
    (h2.smul_const (EuclideanSpace.single (2 : Fin 3) (1 : ℝ)))
/-- Autonomous ODE $\frac{d}{d\zeta} W_k(w, \zeta) = r_k(W_k(w, \zeta))$ along `eulerDomain`. -/
theorem hasDerivAt_eulerSimpleCurve (H : ThermodynamicEnthalpy) (k : Fin 3)
    {w : EuclideanSpace ℝ (Fin 3)} (hw : w ∈ eulerDomain) {ζ : ℝ}
    (hζ : eulerSimpleCurve H k w ζ ∈ eulerDomain) :
    HasDerivAt (eulerSimpleCurve H k w)
      ((eulerLagrangianLaw H).eigenvec k (eulerSimpleCurve H k w ζ)) ζ := by
  have hcont := H.continuousOn_inv_acousticImpedance (w 2)
  have hftc {q : ℝ} (hq : 0 < q) := intervalIntegral.integral_hasDerivAt_right
    ((hcont.mono (uIcc_subset_Ioi_of_pos hw hq)).intervalIntegrable)
    (hcont.stronglyMeasurableAtFilter isOpen_Ioi q hq) (hcont.continuousAt (Ioi_mem_nhds hq))
  fin_cases k
  · have hsub := ((hasDerivAt_const ζ (w 0)).sub (hasDerivAt_id ζ)).congr_deriv
      (by ring : (0 : ℝ) - 1 = -1)
    have hu0 := ((hasDerivAt_const ζ (w 1)).sub ((hftc (by simpa using hζ)).comp ζ hsub))
      |>.congr_deriv (by ring : (0 : ℝ) - (H.acousticImpedance (w 0 - ζ) (w 2))⁻¹ * -1 =
        (H.acousticImpedance (w 0 - ζ) (w 2))⁻¹)
    have hu : HasDerivAt
        (fun τ ↦ w 1 + ∫ p in (w 0 - τ)..(w 0), (H.acousticImpedance p (w 2))⁻¹)
        (H.acousticImpedance (w 0 - ζ) (w 2))⁻¹ ζ :=
      hu0.congr_of_eventuallyEq
        (Eventually.of_forall fun τ ↦ by dsimp; rw [integral_symm (w 0) (w 0 - τ)]; ring)
    exact (hasDerivAt_vec3_curve hsub hu (hasDerivAt_const ζ (w 2))).congr_deriv (by simp)
  · have hadd := ((hasDerivAt_const ζ (w 2)).add (hasDerivAt_id ζ)).congr_deriv
      (by ring : (0 : ℝ) + 1 = 1)
    exact (hasDerivAt_vec3_curve (hasDerivAt_const ζ (w 0)) (hasDerivAt_const ζ (w 1))
      hadd).congr_deriv (by simp)
  · have hadd := ((hasDerivAt_const ζ (w 0)).add (hasDerivAt_id ζ)).congr_deriv
      (by ring : (0 : ℝ) + 1 = 1)
    have hu := ((hasDerivAt_const ζ (w 1)).add ((hftc (by simpa using hζ)).comp ζ hadd)).congr_deriv
      (by ring : (0 : ℝ) + (H.acousticImpedance (w 0 + ζ) (w 2))⁻¹ * 1 =
        (H.acousticImpedance (w 0 + ζ) (w 2))⁻¹)
    exact (hasDerivAt_vec3_curve hadd hu (hasDerivAt_const ζ (w 2))).congr_deriv (by simp)
/-! ### Rankine–Hugoniot Jump Relations and Hugoniot Shock Branches -/

/-- Stationary Rankine–Hugoniot jump ($\sigma = 0$) holds iff $p_r = p_l$ and $u_r = u_l$. -/
theorem hasRankineHugoniot_eulerLagrangianLaw_zero_iff (H : ThermodynamicEnthalpy) (wL wR) :
    (eulerLagrangianLaw H).HasRankineHugoniot wL wR 0 ↔
      wL ∈ eulerDomain ∧ wR ∈ eulerDomain ∧ wR 0 = wL 0 ∧ wR 1 = wL 1 := by
  constructor
  · rintro ⟨hwL, hwR, hrh⟩
    have h0 := congr_arg (· 0) hrh; have h1 := congr_arg (· 1) hrh
    simp only [PiLp.sub_apply, zero_smul, PiLp.zero_apply, eulerLagrangianLaw_flux,
      eulerFluxL_zero, eulerFluxL_one] at h0 h1
    exact ⟨hwL, hwR, sub_eq_zero.mp h1, sub_eq_zero.mp h0⟩
  · rintro ⟨hwL, hwR, hp, hu⟩; refine ⟨hwL, hwR, ext_fin3 ?_ ?_ ?_⟩ <;> simp [hp, hu]
/-- Non-stationary Rankine–Hugoniot jump ($\sigma \ne 0$) characterization by continuity, momentum,
and the Hugoniot enthalpy equation $[h] = \bar{v}[p]$. -/
theorem hasRankineHugoniot_eulerLagrangianLaw_ne_zero_iff (H : ThermodynamicEnthalpy)
    {wL wR : EuclideanSpace ℝ (Fin 3)} {σ : ℝ} (hσ : σ ≠ 0) :
    (eulerLagrangianLaw H).HasRankineHugoniot wL wR σ ↔
      wL ∈ eulerDomain ∧ wR ∈ eulerDomain ∧
        wR 1 - wL 1 = σ * (H.specificVolume (wL 0) (wL 2) - H.specificVolume (wR 0) (wR 2)) ∧
        wR 0 - wL 0 = σ * (wR 1 - wL 1) ∧
        H.enthalpy (wR 0) (wR 2) - H.enthalpy (wL 0) (wL 2) =
          (H.specificVolume (wR 0) (wR 2) + H.specificVolume (wL 0) (wL 2)) / 2 *
            (wR 0 - wL 0) := by
  let vL := H.specificVolume (wL 0) (wL 2); let vR := H.specificVolume (wR 0) (wR 2)
  let hL := H.enthalpy (wL 0) (wL 2); let hR := H.enthalpy (wR 0) (wR 2)
  have key : wR 1 * wR 0 - wL 1 * wL 0 -
      σ * (2⁻¹ * (wR 1) ^ 2 + hR - wR 0 * vR - (2⁻¹ * (wL 1) ^ 2 + hL - wL 0 * vL)) =
      (wL 1 + wR 1) / 2 * (wR 0 - wL 0 - σ * (wR 1 - wL 1)) +
        (wL 0 + wR 0) / 2 * (wR 1 - wL 1 - σ * (vL - vR)) -
        σ * (hR - hL - (vR + vL) / 2 * (wR 0 - wL 0)) := by ring
  constructor
  · rintro ⟨hwL, hwR, hrh⟩
    have h0 := sub_eq_zero.mpr (congr_arg (· 0) hrh)
    have h1 := sub_eq_zero.mpr (congr_arg (· 1) hrh)
    have h2 := sub_eq_zero.mpr (congr_arg (· 2) hrh)
    simp only [PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul, eulerLagrangianLaw_flux,
      eulerLagrangianLaw_conserved, eulerFluxL_zero, eulerFluxL_one, eulerFluxL_two,
      eulerConservedL_zero, eulerConservedL_one, eulerConservedL_two] at h0 h1 h2
    have h0' : wR 1 - wL 1 = σ * (vL - vR) := by dsimp [vL, vR]; linarith
    have h1' : wR 0 - wL 0 = σ * (wR 1 - wL 1) := by linarith
    have h2' : σ * (hR - hL - (vR + vL) / 2 * (wR 0 - wL 0)) = 0 := by
      dsimp [vL, vR, hL, hR] at key h0' ⊢
      linear_combination -h2 + key + (wL 1 + wR 1) / 2 * h1' + (wL 0 + wR 0) / 2 * h0'
    exact ⟨hwL, hwR, h0', h1', sub_eq_zero.mp ((mul_eq_zero.mp h2').resolve_left hσ)⟩
  · rintro ⟨hwL, hwR, h0', h1', hh⟩
    refine ⟨hwL, hwR, ext_fin3 ?_ ?_ ?_⟩ <;> simp only [PiLp.sub_apply, PiLp.smul_apply,
      smul_eq_mul, eulerLagrangianLaw_flux, eulerLagrangianLaw_conserved, eulerFluxL_zero,
      eulerFluxL_one, eulerFluxL_two, eulerConservedL_zero, eulerConservedL_one,
      eulerConservedL_two]
    · linarith
    · exact h1'
    · dsimp [vL, vR, hL, hR] at key
      linear_combination key + (wL 1 + wR 1) / 2 * h1' + (wL 0 + wR 0) / 2 * h0' - σ * hh
/-- Quadratic shock speed and velocity-jump identities $[u]^2 = [p][-v]$ and
$\sigma^2 [-v] = [p]$. -/
theorem eulerShock_speed_and_velocity_sq (H : ThermodynamicEnthalpy)
    {wL wR : EuclideanSpace ℝ (Fin 3)} {σ : ℝ} (hσ : σ ≠ 0)
    (hrh : (eulerLagrangianLaw H).HasRankineHugoniot wL wR σ) :
    (wR 1 - wL 1) ^ 2 =
      (wR 0 - wL 0) * (H.specificVolume (wL 0) (wL 2) - H.specificVolume (wR 0) (wR 2)) ∧
    σ ^ 2 * (H.specificVolume (wL 0) (wL 2) - H.specificVolume (wR 0) (wR 2)) = wR 0 - wL 0 := by
  obtain ⟨_, _, h0, h1, _⟩ := (hasRankineHugoniot_eulerLagrangianLaw_ne_zero_iff H hσ).mp hrh
  exact ⟨by linear_combination (wR 1 - wL 1) * h0 -
      (H.specificVolume (wL 0) (wL 2) - H.specificVolume (wR 0) (wR 2)) * h1,
    by linear_combination -h1 - σ * h0⟩
/-- Global compressive Hugoniot shock branch $s_b(p_a, s_a, p_b)$ solving $[h] = \bar{v}[p]$
for $p_b > p_a > 0$, with continuous, strictly increasing, unbounded velocity jump
$\sqrt{(p_b - p_a)(v_a - v_b)}$. -/
structure HugoniotBranch (H : ThermodynamicEnthalpy) where
  /-- Post-shock entropy $s_b(p_a, s_a, p_b)$. -/
  shockEntropy : ℝ → ℝ → ℝ → ℝ
  /-- Continuity of post-shock entropy on $[p_a, \infty)$. -/
  continuousOn_shockEntropy : ∀ {pA : ℝ}, 0 < pA → ∀ sA, ContinuousOn (shockEntropy pA sA) (Ici pA)
  /-- Base value $s_b(p_a, s_a, p_a) = s_a$. -/
  shockEntropy_self : ∀ {pA : ℝ}, 0 < pA → ∀ sA, shockEntropy pA sA pA = sA
  /-- Hugoniot relation $h(p_b, s_b) - h(p_a, s_a) = \frac{1}{2}(v_b + v_a)(p_b - p_a)$. -/
  hugoniot_eq : ∀ {pA pB : ℝ}, 0 < pA → pA < pB → ∀ sA,
    H.enthalpy pB (shockEntropy pA sA pB) - H.enthalpy pA sA =
      (H.specificVolume pB (shockEntropy pA sA pB) + H.specificVolume pA sA) / 2 * (pB - pA)
  /-- Compression across a shock: $v(p_b, s_b) < v(p_a, s_a)$ for $p_b > p_a$. -/
  volume_lt : ∀ {pA pB : ℝ}, 0 < pA → pA < pB → ∀ sA,
    H.specificVolume pB (shockEntropy pA sA pB) < H.specificVolume pA sA
  /-- Strict monotonicity of the shock velocity jump in $p_b \ge p_a$. -/
  strictMonoOn_velJump : ∀ {pA : ℝ}, 0 < pA → ∀ sA, StrictMonoOn (fun pB ↦ Real.sqrt
    ((pB - pA) * (H.specificVolume pA sA - H.specificVolume pB (shockEntropy pA sA pB)))) (Ici pA)
  /-- Unboundedness of the shock velocity jump as $p_b \to \infty$. -/
  tendsto_velJump_atTop : ∀ {pA : ℝ}, 0 < pA → ∀ sA, Tendsto (fun pB ↦ Real.sqrt
    ((pB - pA) * (H.specificVolume pA sA - H.specificVolume pB (shockEntropy pA sA pB))))
    atTop atTop
/-- Exact Rankine–Hugoniot shock branch for an ideal polytropic gas ($\gamma > 1$). -/
noncomputable def polytropicHugoniotBranch (γ : ℝ) (hγ : 1 < γ) :
    HugoniotBranch (polytropicEnthalpy γ hγ) := by
  have hγ0 : 0 < γ := lt_trans zero_lt_one hγ; have hγ1 : 0 < γ - 1 := sub_pos.mpr hγ
  let volRatio (pA pB : ℝ) : ℝ := ((γ + 1) * pA + (γ - 1) * pB) / ((γ - 1) * pA + (γ + 1) * pB)
  have hVR_pos {pA pB : ℝ} (hpA : 0 < pA) (hpB : 0 < pB) : 0 < volRatio pA pB := by
    dsimp [volRatio]; positivity
  have hVR_lt1 {pA pB : ℝ} (hpA : 0 < pA) (hlt : pA < pB) : volRatio pA pB < 1 := by
    dsimp [volRatio]; rw [div_lt_one (by nlinarith)]; nlinarith
  have hVR_eq {pA pB : ℝ} (hpA : 0 < pA) (hle : pA ≤ pB) (sA : ℝ) :
      (polytropicEnthalpy γ hγ).specificVolume pB
        (sA + γ * Real.log (volRatio pA pB * (pB / pA) ^ (1 / γ))) =
      (polytropicEnthalpy γ hγ).specificVolume pA sA * volRatio pA pB := by
    have hpB : 0 < pB := lt_of_lt_of_le hpA hle
    rw [polytropicEnthalpy_specificVolume hγ hpB, polytropicEnthalpy_specificVolume hγ hpA,
      add_div, mul_div_cancel_left₀ _ (ne_of_gt hγ0), Real.exp_add,
      Real.exp_log (mul_pos (hVR_pos hpA hpB) (Real.rpow_pos_of_pos (div_pos hpB hpA) _)),
      Real.div_rpow (le_of_lt hpB) (le_of_lt hpA),
      show pB ^ (-1 / γ) = (pB ^ (1 / γ))⁻¹ by rw [neg_div, Real.rpow_neg (le_of_lt hpB)],
      show pA ^ (-1 / γ) = (pA ^ (1 / γ))⁻¹ by rw [neg_div, Real.rpow_neg (le_of_lt hpA)]]
    have hpB0 := ne_of_gt (Real.rpow_pos_of_pos hpB (1 / γ))
    have hpA0 := ne_of_gt (Real.rpow_pos_of_pos hpA (1 / γ)); field_simp
  have hsub {pA p : ℝ} (hpA : 0 < pA) (hp : pA ≤ p) (sA : ℝ) :
      (p - pA) * ((polytropicEnthalpy γ hγ).specificVolume pA sA -
        (polytropicEnthalpy γ hγ).specificVolume pA sA * volRatio pA p) =
      (polytropicEnthalpy γ hγ).specificVolume pA sA *
        (2 * (p - pA) ^ 2 / ((γ - 1) * pA + (γ + 1) * p)) := by
    have h1 : 1 - volRatio pA p = 2 * (p - pA) / ((γ - 1) * pA + (γ + 1) * p) := by
      dsimp [volRatio]; rw [one_sub_div (ne_of_gt (by nlinarith))]; congr 1; ring
    linear_combination (p - pA) * (polytropicEnthalpy γ hγ).specificVolume pA sA * h1
  refine
    { shockEntropy := fun pA sA pB ↦ sA + γ * Real.log (volRatio pA pB * (pB / pA) ^ (1 / γ))
      continuousOn_shockEntropy := fun {pA} hpA sA ↦
        continuousOn_const.add (continuousOn_const.mul (ContinuousOn.log
          ((ContinuousOn.div (continuousOn_const.add (continuousOn_const.mul continuousOn_id))
            (continuousOn_const.add (continuousOn_const.mul continuousOn_id))
            (fun p hp ↦ ne_of_gt (by dsimp; nlinarith [mem_Ici.mp hp]))).mul
            ((continuousOn_id.div_const pA).rpow_const fun p hp ↦
              Or.inl (ne_of_gt (div_pos (lt_of_lt_of_le hpA (mem_Ici.mp hp)) hpA))))
          fun p hp ↦ ne_of_gt (mul_pos (hVR_pos hpA (lt_of_lt_of_le hpA (mem_Ici.mp hp)))
            (Real.rpow_pos_of_pos (div_pos (lt_of_lt_of_le hpA (mem_Ici.mp hp)) hpA) _))))
      shockEntropy_self := fun {pA} hpA sA ↦ by
        have h1 : volRatio pA pA = 1 := by
          dsimp [volRatio]; rw [div_eq_one_iff_eq (ne_of_gt (by nlinarith))]; ring
        rw [h1, div_self (ne_of_gt hpA), Real.one_rpow, mul_one, Real.log_one, mul_zero, add_zero]
      hugoniot_eq := fun {pA pB} hpA hlt sA ↦ by
        rw [polytropicEnthalpy_eq_mul_specificVolume hγ (lt_trans hpA hlt),
          polytropicEnthalpy_eq_mul_specificVolume hγ hpA, hVR_eq hpA (le_of_lt hlt) sA]
        have h1 : γ / (γ - 1) * (γ - 1) = γ := div_mul_cancel₀ γ (ne_of_gt hγ1)
        have hD : (γ - 1) * pA + (γ + 1) * pB ≠ 0 := ne_of_gt (by nlinarith)
        have h2 : volRatio pA pB * ((γ - 1) * pA + (γ + 1) * pB) = (γ + 1) * pA + (γ - 1) * pB :=
          div_mul_cancel₀ _ hD
        apply mul_right_cancel₀ (mul_ne_zero (ne_of_gt hγ1) hD)
        linear_combination (pB * (polytropicEnthalpy γ hγ).specificVolume pA sA * volRatio pA pB -
            pA * (polytropicEnthalpy γ hγ).specificVolume pA sA) *
            ((γ - 1) * pA + (γ + 1) * pB) * h1 +
          ((polytropicEnthalpy γ hγ).specificVolume pA sA *
            (γ * pB - (γ - 1) / 2 * (pB - pA))) * h2
      volume_lt := fun {pA pB} hpA hlt sA ↦ by
        rw [hVR_eq hpA (le_of_lt hlt) sA]
        exact mul_lt_of_lt_one_right ((polytropicEnthalpy γ hγ).specificVolume_pos hpA sA)
          (hVR_lt1 hpA hlt)
      strictMonoOn_velJump := fun {pA} hpA sA p₁ hp₁ p₂ hp₂ hlt ↦ by
        have hvA := (polytropicEnthalpy γ hγ).specificVolume_pos hpA sA
        have hp1' : pA ≤ p₁ := mem_Ici.mp hp₁; have hp2' : pA ≤ p₂ := mem_Ici.mp hp₂
        have hd1 : 0 < (γ - 1) * pA + (γ + 1) * p₁ := by nlinarith
        dsimp only; rw [hVR_eq hpA hp1' sA, hVR_eq hpA hp2' sA, hsub hpA hp1' sA, hsub hpA hp2' sA]
        refine Real.sqrt_lt_sqrt (mul_nonneg (le_of_lt hvA)
          (div_nonneg (mul_nonneg zero_le_two (sq_nonneg _)) (le_of_lt hd1)))
          (mul_lt_mul_of_pos_left ?_ hvA)
        rw [div_lt_div_iff₀ hd1 (by nlinarith)]
        have ht1 := mul_nonneg (by linarith : 0 ≤ γ + 1)
          (mul_nonneg (sub_nonneg.mpr hp1') (sub_nonneg.mpr hp2'))
        have ht2 := mul_pos (mul_pos (mul_pos zero_lt_two hγ0) hpA)
          (by linarith : 0 < p₁ + p₂ - 2 * pA)
        linarith [mul_pos (sub_pos.mpr hlt) (add_pos_of_nonneg_of_pos ht1 ht2),
          show 2 * (p₂ - pA) ^ 2 * ((γ - 1) * pA + (γ + 1) * p₁) -
            2 * (p₁ - pA) ^ 2 * ((γ - 1) * pA + (γ + 1) * p₂) =
            2 * ((p₂ - p₁) * ((γ + 1) * ((p₁ - pA) * (p₂ - pA)) +
              2 * γ * pA * (p₁ + p₂ - 2 * pA))) by ring]
      tendsto_velJump_atTop := fun {pA} hpA sA ↦ by
        have hvA := (polytropicEnthalpy γ hγ).specificVolume_pos hpA sA
        have hlim : Tendsto (fun pB ↦ Real.sqrt
            ((polytropicEnthalpy γ hγ).specificVolume pA sA / (γ + 1) * (pB + -pA))) atTop atTop :=
          Real.tendsto_sqrt_atTop.comp ((tendsto_id.atTop_add tendsto_const_nhds).const_mul_atTop
            (div_pos hvA (by linarith)))
        refine tendsto_atTop_mono' atTop ?_ hlim
        filter_upwards [eventually_ge_atTop (3 * pA)] with pB hpB
        rw [hVR_eq hpA (by linarith) sA, hsub hpA (by linarith) sA,
          show (polytropicEnthalpy γ hγ).specificVolume pA sA / (γ + 1) * (pB + -pA) =
            (polytropicEnthalpy γ hγ).specificVolume pA sA * ((pB - pA) / (γ + 1)) by ring]
        refine Real.sqrt_le_sqrt (mul_le_mul_of_nonneg_left ?_ (le_of_lt hvA))
        rw [div_le_div_iff₀ (by positivity) (by nlinarith)]
        nlinarith [mul_pos (sub_pos.mpr (show pA < pB by linarith)) hγ0] }

end Papers.arxiv_2411_09086
