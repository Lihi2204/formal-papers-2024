module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Milan Jirasek, Martin Horak, Emma La Malfa
   Ribolla, Chiara Bonvissuto, "Shear-flexible geometrically exact beam element based on finite
   differences", arXiv:2410.04915 (v2), https://arxiv.org/abs/2410.04915v2, DOI:
   https://doi.org/10.1016/j.cma.2024.117671. Original paper copyright (c) 2025 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/


public import Papers.arxiv_2410_04915.ZieglerFirstOrder
public import Papers.arxiv_2410_04915.ShootingAndStiffness

import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv

/-!
# Ziegler Staggered Finite-Difference Shooting Scheme and Rigid-Body Covariance

Staggered finite-difference spatial discretization of the Ziegler shear-flexible geometrically
exact planar beam, midpoint shear-angle Newton–Raphson iteration, and rigid-body translation and
load-free `SO(2)` rotation covariance of the discrete shooting map under standard Lean axioms for
Milan Jirásek, Martin Horák, Emma La Malfa Ribolla, and Chiara Bonvissuto, *Shear-flexible
geometrically exact beam element based on finite differences* (`arXiv:2410.04915v2`).

## Main declarations

* **Midpoint shear-angle residual and Newton–Raphson solver**:
  `Papers.arxiv_2410_04915.zieglerMidFN`,
  `Papers.arxiv_2410_04915.zieglerMidFQ`,
  `Papers.arxiv_2410_04915.hasDerivAt_zieglerMidFN`,
  `Papers.arxiv_2410_04915.hasDerivAt_zieglerMidFQ`,
  `Papers.arxiv_2410_04915.zieglerMidStretch`,
  `Papers.arxiv_2410_04915.zieglerMidF`,
  `Papers.arxiv_2410_04915.zieglerMidF_eq_zieglerShearResidual`,
  `Papers.arxiv_2410_04915.zieglerMidFDeriv`,
  `Papers.arxiv_2410_04915.hasDerivAt_zieglerMidF`,
  `Papers.arxiv_2410_04915.zieglerMidFDeriv_pos`,
  `Papers.arxiv_2410_04915.zieglerShearNewtonStep`,
  `Papers.arxiv_2410_04915.zieglerShearNewtonIter`,
  `Papers.arxiv_2410_04915.zieglerShearNewtonStep_eq_self_iff`.
* **Discrete Ziegler shooting algorithm and rigid-body covariance**:
  `Papers.arxiv_2410_04915.ZieglerFDStepState`,
  `Papers.arxiv_2410_04915.zieglerFDInit`,
  `Papers.arxiv_2410_04915.zieglerFDStep`,
  `Papers.arxiv_2410_04915.zieglerFDLoop`,
  `Papers.arxiv_2410_04915.zieglerFDNewtonLoop`,
  `Papers.arxiv_2410_04915.zieglerFDNewtonShootingMap`,
  `Papers.arxiv_2410_04915.zieglerDiscreteShootingMap`,
  `Papers.arxiv_2410_04915.zieglerFDLoopAux_translate`,
  `Papers.arxiv_2410_04915.isTranslationCovariant_zieglerDiscreteShootingMap`,
  `Papers.arxiv_2410_04915.isRotationCovariant_zieglerFDNewtonShootingMap`,
  `Papers.arxiv_2410_04915.zieglerDiscreteShootingMap_rotate`.

## Source correspondence

* Section 3.4.1 (lines 951–993): auxiliary midpoint force functions `f_N`, `f_Q`, residual `F(χ)`,
  exact derivative `F'(χ)`, and recursive Newton–Raphson iteration for `χ_{i-1/2}`.
* Section 3.4.2 (`\label{sec:3.3.2}`, `\label{ee215}`–`\label{ee231}`, lines 995–1036): staggered
  finite-difference shooting loop with warm-started internal shear-angle iterations and right-end
  coordinate/moment output.

## Formalization Notes

None.
-/

public section
noncomputable section
namespace Papers.arxiv_2410_04915

open Set
open Real (cos sin sqrt)

/-! ### Midpoint shear-angle residual and Newton–Raphson iteration -/

/-- Auxiliary midpoint normal force `f_N(χ) = -P_x cos(φ_h - χ) + P_z sin(φ_h - χ)` as a function
of total force components `(PxTotal, PzTotal)`, midpoint rotation `φh`, and shear angle `χ`. -/
def zieglerMidFN (PxTotal PzTotal φh χ : ℝ) : ℝ :=
  -PxTotal * cos (φh - χ) + PzTotal * sin (φh - χ)

theorem zieglerMidFN_def (PxTotal PzTotal φh χ : ℝ) :
    zieglerMidFN PxTotal PzTotal φh χ =
      -PxTotal * cos (φh - χ) + PzTotal * sin (φh - χ) := by rfl

/-- Auxiliary midpoint true shear force `f_Q(χ) = -P_x sin(φ_h - χ) - P_z cos(φ_h - χ)` as a
function of total force components `(PxTotal, PzTotal)`, midpoint rotation `φh`, and `χ`. -/
def zieglerMidFQ (PxTotal PzTotal φh χ : ℝ) : ℝ :=
  -PxTotal * sin (φh - χ) - PzTotal * cos (φh - χ)

theorem zieglerMidFQ_def (PxTotal PzTotal φh χ : ℝ) :
    zieglerMidFQ PxTotal PzTotal φh χ =
      -PxTotal * sin (φh - χ) - PzTotal * cos (φh - χ) := by rfl

/-- Agreement between `zieglerMidFN` at `(X_ab + P_x, Z_ab + P_z)` and `zieglerIntNormal`. -/
theorem zieglerMidFN_eq_zieglerIntNormal (Xab Zab Px Pz φh χ : ℝ) :
    zieglerMidFN (Xab + Px) (Zab + Pz) φh χ = zieglerIntNormal Xab Zab Px Pz φh χ := by
  rw [zieglerMidFN_def, zieglerIntNormal_def]

/-- Agreement between `zieglerMidFN` and `zieglerIntNormal` with zero distributed offsets. -/
theorem zieglerMidFN_eq_zieglerIntNormal_zero (PxTotal PzTotal φh χ : ℝ) :
    zieglerMidFN PxTotal PzTotal φh χ = zieglerIntNormal PxTotal PzTotal 0 0 φh χ := by
  rw [zieglerMidFN_def, zieglerIntNormal_def, add_zero, add_zero]

/-- Agreement between `zieglerMidFQ` at `(X_ab + P_x, Z_ab + P_z)` and `zieglerIntTrueShear`. -/
theorem zieglerMidFQ_eq_zieglerIntTrueShear (Xab Zab Px Pz φh χ : ℝ) :
    zieglerMidFQ (Xab + Px) (Zab + Pz) φh χ = zieglerIntTrueShear Xab Zab Px Pz φh χ := by
  rw [zieglerMidFQ_def, zieglerIntTrueShear_def]

/-- Agreement between `zieglerMidFQ` and `zieglerIntTrueShear` with zero distributed offsets. -/
theorem zieglerMidFQ_eq_zieglerIntTrueShear_zero (PxTotal PzTotal φh χ : ℝ) :
    zieglerMidFQ PxTotal PzTotal φh χ = zieglerIntTrueShear PxTotal PzTotal 0 0 φh χ := by
  rw [zieglerMidFQ_def, zieglerIntTrueShear_def, add_zero, add_zero]

/-- Euclidean norm invariance `f_N(χ)^2 + f_Q(χ)^2 = P_x^2 + P_z^2`. -/
@[simp, grind =] theorem zieglerMidFN_sq_add_zieglerMidFQ_sq (PxTotal PzTotal φh χ : ℝ) :
    zieglerMidFN PxTotal PzTotal φh χ ^ 2 + zieglerMidFQ PxTotal PzTotal φh χ ^ 2 =
      PxTotal ^ 2 + PzTotal ^ 2 := by
  rw [zieglerMidFN_eq_zieglerIntNormal_zero, zieglerMidFQ_eq_zieglerIntTrueShear_zero,
    zieglerIntNormal_sq_add_trueShear_sq, add_zero, add_zero]

/-- Derivative identity `d f_N / dχ = f_Q(χ)` with respect to the shear angle `χ`. -/
theorem hasDerivAt_zieglerMidFN (PxTotal PzTotal φh χ : ℝ) :
    HasDerivAt (zieglerMidFN PxTotal PzTotal φh) (zieglerMidFQ PxTotal PzTotal φh χ) χ := by
  have hsub : HasDerivAt (fun c : ℝ ↦ φh - c) (-1) χ := by
    simpa using (hasDerivAt_const χ φh).fun_sub (hasDerivAt_id χ)
  exact ((((Real.hasDerivAt_cos (φh - χ)).comp χ hsub).const_mul (-PxTotal)).fun_add
    (((Real.hasDerivAt_sin (φh - χ)).comp χ hsub).const_mul PzTotal)).congr_deriv
    (by rw [zieglerMidFQ_def]; ring)

/-- Derivative identity `d f_Q / dχ = -f_N(χ)` with respect to the shear angle `χ`. -/
theorem hasDerivAt_zieglerMidFQ (PxTotal PzTotal φh χ : ℝ) :
    HasDerivAt (zieglerMidFQ PxTotal PzTotal φh) (-zieglerMidFN PxTotal PzTotal φh χ) χ := by
  have hsub : HasDerivAt (fun c : ℝ ↦ φh - c) (-1) χ := by
    simpa using (hasDerivAt_const χ φh).fun_sub (hasDerivAt_id χ)
  exact ((((Real.hasDerivAt_sin (φh - χ)).comp χ hsub).const_mul (-PxTotal)).fun_sub
    (((Real.hasDerivAt_cos (φh - χ)).comp χ hsub).const_mul PzTotal)).congr_deriv
    (by rw [zieglerMidFN_def]; ring)

/-- Midpoint centerline stretch `λ = 1 + f_N(χ) / EA`. -/
def zieglerMidStretch (S : SectionStiffness) (PxTotal PzTotal φh χ : ℝ) : ℝ :=
  1 + zieglerMidFN PxTotal PzTotal φh χ / S.axial

theorem zieglerMidStretch_def (S : SectionStiffness) (PxTotal PzTotal φh χ : ℝ) :
    zieglerMidStretch S PxTotal PzTotal φh χ =
      1 + zieglerMidFN PxTotal PzTotal φh χ / S.axial := by rfl

/-- Midpoint nonlinear shear-angle residual `F(χ) = GA_s χ - (1 + f_N(χ) / EA) f_Q(χ)`. -/
def zieglerMidF (S : SectionStiffness) (PxTotal PzTotal φh χ : ℝ) : ℝ :=
  S.shear * χ - (1 + zieglerMidFN PxTotal PzTotal φh χ / S.axial) *
    zieglerMidFQ PxTotal PzTotal φh χ

theorem zieglerMidF_def (S : SectionStiffness) (PxTotal PzTotal φh χ : ℝ) :
    zieglerMidF S PxTotal PzTotal φh χ =
      S.shear * χ - (1 + zieglerMidFN PxTotal PzTotal φh χ / S.axial) *
        zieglerMidFQ PxTotal PzTotal φh χ := by rfl

/-- Exact agreement between `zieglerMidF` and `zieglerShearResidual`. -/
theorem zieglerMidF_eq_zieglerShearResidual (S : SectionStiffness) (PxTotal PzTotal φh χ : ℝ) :
    zieglerMidF S PxTotal PzTotal φh χ = zieglerShearResidual S φh PxTotal PzTotal χ := by
  rw [zieglerMidF_def, zieglerMidFN_def, zieglerMidFQ_def, zieglerShearResidual_def]; ring

/-- Exact derivative `F'(χ) = GA_s + f_N(χ) (1 + f_N(χ) / EA) - f_Q(χ)^2 / EA` of `zieglerMidF`. -/
def zieglerMidFDeriv (S : SectionStiffness) (PxTotal PzTotal φh χ : ℝ) : ℝ :=
  S.shear + zieglerMidFN PxTotal PzTotal φh χ *
    (1 + zieglerMidFN PxTotal PzTotal φh χ / S.axial) -
    zieglerMidFQ PxTotal PzTotal φh χ ^ 2 / S.axial

theorem zieglerMidFDeriv_def (S : SectionStiffness) (PxTotal PzTotal φh χ : ℝ) :
    zieglerMidFDeriv S PxTotal PzTotal φh χ =
      S.shear + zieglerMidFN PxTotal PzTotal φh χ *
        (1 + zieglerMidFN PxTotal PzTotal φh χ / S.axial) -
        zieglerMidFQ PxTotal PzTotal φh χ ^ 2 / S.axial := by rfl

/-- Differentiation formula `HasDerivAt (zieglerMidF S PxTotal PzTotal φh) (F'(χ)) χ`. -/
theorem hasDerivAt_zieglerMidF (S : SectionStiffness) (PxTotal PzTotal φh χ : ℝ) :
    HasDerivAt (zieglerMidF S PxTotal PzTotal φh)
      (zieglerMidFDeriv S PxTotal PzTotal φh χ) χ := by
  exact (((hasDerivAt_id χ).const_mul S.shear).fun_sub
    ((((hasDerivAt_zieglerMidFN PxTotal PzTotal φh χ).div_const S.axial).const_add 1).fun_mul
      (hasDerivAt_zieglerMidFQ PxTotal PzTotal φh χ))).congr_deriv
    (by rw [zieglerMidFDeriv_def]; ring)

/-- Strict positivity `0 < F'(χ)` for all `χ : ℝ` on a positive section whenever total force
magnitude `R = √(P_x^2 + P_z^2)` satisfies `R + R^2 / EA < GA_s`. -/
theorem zieglerMidFDeriv_pos {S : SectionStiffness} (hS : S.IsPositive)
    {PxTotal PzTotal : ℝ} (φh χ : ℝ)
    (hF' : sqrt (PxTotal ^ 2 + PzTotal ^ 2) + (PxTotal ^ 2 + PzTotal ^ 2) / S.axial < S.shear) :
    0 < zieglerMidFDeriv S PxTotal PzTotal φh χ := by
  set R := sqrt (PxTotal ^ 2 + PzTotal ^ 2)
  have hEA := S.axial_pos hS
  have hR0 : 0 ≤ R := Real.sqrt_nonneg _
  have hR2 : R ^ 2 = PxTotal ^ 2 + PzTotal ^ 2 := Real.sq_sqrt (by positivity)
  have hnorm := zieglerMidFN_sq_add_zieglerMidFQ_sq PxTotal PzTotal φh χ
  have hN_abs : |zieglerMidFN PxTotal PzTotal φh χ| ≤ R := by
    rw [← Real.sqrt_sq hR0, ← Real.sqrt_sq_eq_abs]
    exact Real.sqrt_le_sqrt (by linarith [sq_nonneg (zieglerMidFQ PxTotal PzTotal φh χ)])
  have hQ2 : zieglerMidFQ PxTotal PzTotal φh χ ^ 2 ≤ PxTotal ^ 2 + PzTotal ^ 2 := by
    linarith [sq_nonneg (zieglerMidFN PxTotal PzTotal φh χ)]
  have hQdiv : zieglerMidFQ PxTotal PzTotal φh χ ^ 2 / S.axial ≤
      (PxTotal ^ 2 + PzTotal ^ 2) / S.axial := div_le_div_of_nonneg_right hQ2 hEA.le
  have hNdiv : 0 ≤ zieglerMidFN PxTotal PzTotal φh χ ^ 2 / S.axial :=
    div_nonneg (sq_nonneg _) hEA.le
  rw [zieglerMidFDeriv_def]
  have hmul : zieglerMidFN PxTotal PzTotal φh χ *
      (1 + zieglerMidFN PxTotal PzTotal φh χ / S.axial) =
      zieglerMidFN PxTotal PzTotal φh χ + zieglerMidFN PxTotal PzTotal φh χ ^ 2 / S.axial := by
    ring
  linarith [(abs_le.mp hN_abs).1]

/-- Single Newton–Raphson update `χ - F(χ) / F'(χ)` for the midpoint shear angle. -/
def zieglerShearNewtonStep (S : SectionStiffness) (PxTotal PzTotal φh χ : ℝ) : ℝ :=
  χ - zieglerMidF S PxTotal PzTotal φh χ / zieglerMidFDeriv S PxTotal PzTotal φh χ

theorem zieglerShearNewtonStep_def (S : SectionStiffness) (PxTotal PzTotal φh χ : ℝ) :
    zieglerShearNewtonStep S PxTotal PzTotal φh χ =
      χ - zieglerMidF S PxTotal PzTotal φh χ / zieglerMidFDeriv S PxTotal PzTotal φh χ := by rfl

/-- `k`-step recursive Newton–Raphson shear-angle solver starting from initial guess `χ0`. -/
def zieglerShearNewtonIter (S : SectionStiffness) (PxTotal PzTotal φh : ℝ) : ℕ → ℝ → ℝ
  | 0, χ0 => χ0
  | k + 1, χ0 =>
      zieglerShearNewtonStep S PxTotal PzTotal φh
        (zieglerShearNewtonIter S PxTotal PzTotal φh k χ0)

@[simp, grind =] theorem zieglerShearNewtonIter_zero
    (S : SectionStiffness) (PxTotal PzTotal φh χ0 : ℝ) :
    zieglerShearNewtonIter S PxTotal PzTotal φh 0 χ0 = χ0 := by rfl

@[simp, grind =] theorem zieglerShearNewtonIter_succ
    (S : SectionStiffness) (PxTotal PzTotal φh : ℝ) (k : ℕ) (χ0 : ℝ) :
    zieglerShearNewtonIter S PxTotal PzTotal φh (k + 1) χ0 =
      zieglerShearNewtonStep S PxTotal PzTotal φh
        (zieglerShearNewtonIter S PxTotal PzTotal φh k χ0) := by rfl

/-- When `F'(χ) ≠ 0`, `χ` is a fixed point of `zieglerShearNewtonStep` if and only if `F(χ) = 0`. -/
theorem zieglerShearNewtonStep_eq_self_iff {S : SectionStiffness} {PxTotal PzTotal φh χ : ℝ}
    (hF' : zieglerMidFDeriv S PxTotal PzTotal φh χ ≠ 0) :
    zieglerShearNewtonStep S PxTotal PzTotal φh χ = χ ↔
      zieglerMidF S PxTotal PzTotal φh χ = 0 := by
  rw [zieglerShearNewtonStep_def, sub_eq_self, div_eq_zero_iff]
  exact ⟨fun h ↦ h.resolve_right hF', Or.inl⟩

/-- Any exact root `F(χ) = 0` is preserved by all `k` iterates of `zieglerShearNewtonIter`. -/
theorem zieglerShearNewtonIter_eq_of_root {S : SectionStiffness} {PxTotal PzTotal φh χ : ℝ}
    (h0 : zieglerMidF S PxTotal PzTotal φh χ = 0) (k : ℕ) :
    zieglerShearNewtonIter S PxTotal PzTotal φh k χ = χ := by
  induction k with
  | zero => rfl
  | succ k ih => rw [zieglerShearNewtonIter_succ, ih, zieglerShearNewtonStep_def, h0, zero_div,
      sub_zero]

/-! ### Discrete Ziegler finite-difference shooting algorithm and rigid-body covariance -/

/-- Grid-point state `(x_i, z_i, φ_i, M_{pi}, M_i)` of the staggered Ziegler finite-difference
spatial march. -/
@[ext]
structure ZieglerFDStepState where
  /-- Horizontal deformed centerline coordinate `x_i`. -/
  x : ℝ
  /-- Vertical deformed centerline coordinate `z_i`. -/
  z : ℝ
  /-- Cross-section rotation angle `φ_i`. -/
  φ : ℝ
  /-- Accumulated distributed-load bending moment contribution `M_{pi}`. -/
  Mp : ℝ
  /-- Total internal bending moment `M_i`. -/
  M : ℝ

/-- Initial left-end finite-difference state `(x_a, z_a, φ_a, 0, -M_{ab})`. -/
def zieglerFDInit (fa ra : Fin 3 → ℝ) : ZieglerFDStepState :=
  ⟨ra 0, ra 1, ra 2, 0, -fa 2⟩

theorem zieglerFDInit_def (fa ra : Fin 3 → ℝ) :
    zieglerFDInit fa ra = ⟨ra 0, ra 1, ra 2, 0, -fa 2⟩ := by rfl

@[simp, grind =] theorem zieglerFDInit_x (fa ra : Fin 3 → ℝ) :
    (zieglerFDInit fa ra).x = ra 0 := by rfl
@[simp, grind =] theorem zieglerFDInit_z (fa ra : Fin 3 → ℝ) :
    (zieglerFDInit fa ra).z = ra 1 := by rfl
@[simp, grind =] theorem zieglerFDInit_φ (fa ra : Fin 3 → ℝ) :
    (zieglerFDInit fa ra).φ = ra 2 := by rfl
@[simp, grind =] theorem zieglerFDInit_Mp (fa ra : Fin 3 → ℝ) :
    (zieglerFDInit fa ra).Mp = 0 := by rfl
@[simp, grind =] theorem zieglerFDInit_M (fa ra : Fin 3 → ℝ) :
    (zieglerFDInit fa ra).M = -fa 2 := by rfl

/-- Single spatial segment update of the staggered Ziegler finite-difference shooting scheme for a
midpoint shear-angle evaluator `χ_fn : ℝ → ℝ → ℝ → ℝ` taking `(φ_{i-1/2}, P_x, P_z)`. -/
def zieglerFDStep (S : SectionStiffness) (χ_fn : ℝ → ℝ → ℝ → ℝ)
    (Δξ PxMid PzMid mMid : ℝ) (fa ra : Fin 3 → ℝ) (st : ZieglerFDStepState) :
    ZieglerFDStepState :=
  let φh := st.φ + st.M / S.bending * (Δξ / 2)
  let χh := χ_fn φh (fa 0 + PxMid) (fa 1 + PzMid)
  let c := cos (φh - χh)
  let s := sin (φh - χh)
  let Nt := -c * (fa 0 + PxMid) + s * (fa 1 + PzMid)
  let lam := 1 + Nt / S.axial
  let Δx := c * lam * Δξ
  let Δz := -s * lam * Δξ
  let xi := st.x + Δx
  let zi := st.z + Δz
  let Mpi := st.Mp - mMid * Δξ + PxMid * Δz - PzMid * Δx
  let Mi := -fa 2 + fa 0 * (zi - ra 1) - fa 1 * (xi - ra 0) + Mpi
  let φi := φh + Mi / S.bending * (Δξ / 2)
  ⟨xi, zi, φi, Mpi, Mi⟩

theorem zieglerFDStep_def (S : SectionStiffness) (χ_fn : ℝ → ℝ → ℝ → ℝ)
    (Δξ PxMid PzMid mMid : ℝ) (fa ra : Fin 3 → ℝ) (st : ZieglerFDStepState) :
    zieglerFDStep S χ_fn Δξ PxMid PzMid mMid fa ra st =
      let φh := st.φ + st.M / S.bending * (Δξ / 2)
      let χh := χ_fn φh (fa 0 + PxMid) (fa 1 + PzMid)
      let c := cos (φh - χh)
      let s := sin (φh - χh)
      let Nt := -c * (fa 0 + PxMid) + s * (fa 1 + PzMid)
      let lam := 1 + Nt / S.axial
      let Δx := c * lam * Δξ
      let Δz := -s * lam * Δξ
      let xi := st.x + Δx
      let zi := st.z + Δz
      let Mpi := st.Mp - mMid * Δξ + PxMid * Δz - PzMid * Δx
      let Mi := -fa 2 + fa 0 * (zi - ra 1) - fa 1 * (xi - ra 0) + Mpi
      let φi := φh + Mi / S.bending * (Δξ / 2)
      ⟨xi, zi, φi, Mpi, Mi⟩ := by rfl

/-- Auxiliary `n`-segment march at fixed step size `Δξ` for the Ziegler finite-difference loop. -/
def zieglerFDLoopAux (S : SectionStiffness) (χ_fn : ℝ → ℝ → ℝ → ℝ) (Δξ : ℝ)
    (Px Pz mMid : ℕ → ℝ) (fa ra : Fin 3 → ℝ) : ℕ → ZieglerFDStepState
  | 0 => zieglerFDInit fa ra
  | i + 1 =>
      zieglerFDStep S χ_fn Δξ (Px i) (Pz i) (mMid i) fa ra
        (zieglerFDLoopAux S χ_fn Δξ Px Pz mMid fa ra i)

@[simp, grind =] theorem zieglerFDLoopAux_zero (S : SectionStiffness) (χ_fn : ℝ → ℝ → ℝ → ℝ)
    (Δξ : ℝ) (Px Pz mMid : ℕ → ℝ) (fa ra : Fin 3 → ℝ) :
    zieglerFDLoopAux S χ_fn Δξ Px Pz mMid fa ra 0 = zieglerFDInit fa ra := by rfl

@[simp, grind =] theorem zieglerFDLoopAux_succ (S : SectionStiffness) (χ_fn : ℝ → ℝ → ℝ → ℝ)
    (Δξ : ℝ) (Px Pz mMid : ℕ → ℝ) (fa ra : Fin 3 → ℝ) (i : ℕ) :
    zieglerFDLoopAux S χ_fn Δξ Px Pz mMid fa ra (i + 1) =
      zieglerFDStep S χ_fn Δξ (Px i) (Pz i) (mMid i) fa ra
        (zieglerFDLoopAux S χ_fn Δξ Px Pz mMid fa ra i) := by rfl

/-- `N`-segment staggered Ziegler finite-difference state on `[0, L]` (`Δξ = L / N`). -/
def zieglerFDLoop (S : SectionStiffness) (χ_fn : ℝ → ℝ → ℝ → ℝ) (L : ℝ) (N : ℕ)
    (Px Pz mMid : ℕ → ℝ) (fa ra : Fin 3 → ℝ) : ZieglerFDStepState :=
  zieglerFDLoopAux S χ_fn (L / N) Px Pz mMid fa ra N

theorem zieglerFDLoop_def (S : SectionStiffness) (χ_fn : ℝ → ℝ → ℝ → ℝ) (L : ℝ) (N : ℕ)
    (Px Pz mMid : ℕ → ℝ) (fa ra : Fin 3 → ℝ) :
    zieglerFDLoop S χ_fn L N Px Pz mMid fa ra =
      zieglerFDLoopAux S χ_fn (L / N) Px Pz mMid fa ra N := by rfl

/-- Auxiliary `n`-segment march carrying the previous midpoint shear angle `χ_{i-3/2}` (`0` at
`i = 0`) as initial guess for `K` internal Newton–Raphson iterations. -/
def zieglerFDNewtonLoopAux (S : SectionStiffness) (K : ℕ) (Δξ : ℝ)
    (Px Pz mMid : ℕ → ℝ) (fa ra : Fin 3 → ℝ) : ℕ → ZieglerFDStepState × ℝ
  | 0 => (zieglerFDInit fa ra, 0)
  | i + 1 =>
      let prev := zieglerFDNewtonLoopAux S K Δξ Px Pz mMid fa ra i
      let φh := prev.1.φ + prev.1.M / S.bending * (Δξ / 2)
      let χ_next := zieglerShearNewtonIter S (fa 0 + Px i) (fa 1 + Pz i) φh K prev.2
      (zieglerFDStep S (fun _ _ _ ↦ χ_next) Δξ (Px i) (Pz i) (mMid i) fa ra prev.1, χ_next)

/-- `N`-segment warm-started `K`-iteration Newton Ziegler finite-difference loop on `[0, L]`. -/
def zieglerFDNewtonLoop (S : SectionStiffness) (K : ℕ) (L : ℝ) (N : ℕ)
    (Px Pz mMid : ℕ → ℝ) (fa ra : Fin 3 → ℝ) : ZieglerFDStepState :=
  (zieglerFDNewtonLoopAux S K (L / N) Px Pz mMid fa ra N).1

theorem zieglerFDNewtonLoop_def (S : SectionStiffness) (K : ℕ) (L : ℝ) (N : ℕ)
    (Px Pz mMid : ℕ → ℝ) (fa ra : Fin 3 → ℝ) :
    zieglerFDNewtonLoop S K L N Px Pz mMid fa ra =
      (zieglerFDNewtonLoopAux S K (L / N) Px Pz mMid fa ra N).1 := by rfl

/-- Load-free discrete Ziegler shooting map produced by `K`-step warm-started Newton iterations. -/
def zieglerFDNewtonShootingMap (S : SectionStiffness) (K : ℕ) (L : ℝ) (N : ℕ)
    (fa ra : Fin 3 → ℝ) : Fin 3 → ℝ :=
  let st := zieglerFDNewtonLoop S K L N 0 0 0 fa ra
  ![st.x, st.z, st.φ]

theorem zieglerFDNewtonShootingMap_def (S : SectionStiffness) (K : ℕ) (L : ℝ) (N : ℕ)
    (fa ra : Fin 3 → ℝ) :
    zieglerFDNewtonShootingMap S K L N fa ra =
      let st := zieglerFDNewtonLoop S K L N 0 0 0 fa ra
      ![st.x, st.z, st.φ] := by rfl

/-- Discrete Ziegler right-end shooting map `g(f_a, r_a) = (x_N, z_N, φ_N)^T` evaluated with the
exact implicit midpoint shear angle `zieglerImplicitShearAngle S`. -/
def zieglerDiscreteShootingMap (S : SectionStiffness) (L : ℝ) (N : ℕ)
    (Px Pz mMid : ℕ → ℝ) (fa ra : Fin 3 → ℝ) : Fin 3 → ℝ :=
  let st := zieglerFDLoop S (zieglerImplicitShearAngle S) L N Px Pz mMid fa ra
  ![st.x, st.z, st.φ]

theorem zieglerDiscreteShootingMap_def (S : SectionStiffness) (L : ℝ) (N : ℕ)
    (Px Pz mMid : ℕ → ℝ) (fa ra : Fin 3 → ℝ) :
    zieglerDiscreteShootingMap S L N Px Pz mMid fa ra =
      let st := zieglerFDLoop S (zieglerImplicitShearAngle S) L N Px Pz mMid fa ra
      ![st.x, st.z, st.φ] := by rfl

/-- Whenever each segment's `K`-step Newton update equals `χ_fn` at that midpoint, the warm-start
Newton loop `zieglerFDNewtonLoop` coincides identically with `zieglerFDLoop`. -/
theorem zieglerFDNewtonLoop_eq_zieglerFDLoop_of_converged (S : SectionStiffness)
    (χ_fn : ℝ → ℝ → ℝ → ℝ) (K : ℕ) (L : ℝ) (N : ℕ) (Px Pz mMid : ℕ → ℝ) (fa ra : Fin 3 → ℝ)
    (hconv : ∀ i < N,
      let prev := zieglerFDNewtonLoopAux S K (L / N) Px Pz mMid fa ra i
      let φh := prev.1.φ + prev.1.M / S.bending * ((L / N) / 2)
      zieglerShearNewtonIter S (fa 0 + Px i) (fa 1 + Pz i) φh K prev.2 =
        χ_fn φh (fa 0 + Px i) (fa 1 + Pz i)) :
    zieglerFDNewtonLoop S K L N Px Pz mMid fa ra =
      zieglerFDLoop S χ_fn L N Px Pz mMid fa ra := by
  rw [zieglerFDNewtonLoop_def, zieglerFDLoop_def]
  suffices ∀ n ≤ N, (zieglerFDNewtonLoopAux S K (L / N) Px Pz mMid fa ra n).1 =
      zieglerFDLoopAux S χ_fn (L / N) Px Pz mMid fa ra n from this N le_rfl
  intro n hn
  induction n with
  | zero => rfl
  | succ i ih =>
    have hi : i < N := Nat.lt_of_succ_le hn
    have hci := hconv i hi
    dsimp only [zieglerFDNewtonLoopAux, zieglerFDLoopAux_succ]
    rw [hci, ih (Nat.le_of_lt hi)]
    simp [zieglerFDStep_def]

/-- Undeformed horizontal benchmark: for `S.IsPositive` and `0 < N`, zero loads and zero left-end
coordinates/forces yield `(L, 0, 0)^T`. -/
theorem zieglerDiscreteShootingMap_undeformed {S : SectionStiffness} (hS : S.IsPositive)
    (L : ℝ) {N : ℕ} (hN : 0 < N) :
    zieglerDiscreteShootingMap S L N 0 0 0 0 0 = ![L, 0, 0] := by
  have hstep : ∀ n : ℕ, zieglerFDLoopAux S (zieglerImplicitShearAngle S) (L / N) 0 0 0 0 0 n =
      ⟨(n : ℝ) * (L / N), 0, 0, 0, 0⟩ := fun n ↦ by
    induction n with
    | zero => ext <;> simp [zieglerFDInit_def]
    | succ i ih =>
      rw [zieglerFDLoopAux_succ, ih]
      ext <;> simp [zieglerFDStep_def, zieglerImplicitShearAngle_zero hS]; ring
  rw [zieglerDiscreteShootingMap_def, zieglerFDLoop_def, hstep N]
  have hN0 : (N : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hN.ne'
  ext k; fin_cases k <;> simp [mul_div_cancel₀ L hN0]

/-- Rigid-body translation equivariance of `zieglerFDLoopAux`: shifting `(ra 0, ra 1)` by
`(dx, dz)` shifts `(x_n, z_n)` by `(dx, dz)` while leaving `(φ_n, M_{pn}, M_n)` invariant. -/
theorem zieglerFDLoopAux_translate (S : SectionStiffness) (χ_fn : ℝ → ℝ → ℝ → ℝ) (Δξ : ℝ)
    (Px Pz mMid : ℕ → ℝ) (fa ra : Fin 3 → ℝ) (dx dz : ℝ) (n : ℕ) :
    let st := zieglerFDLoopAux S χ_fn Δξ Px Pz mMid fa ra n
    zieglerFDLoopAux S χ_fn Δξ Px Pz mMid fa (ra + ![dx, dz, 0]) n =
      ⟨st.x + dx, st.z + dz, st.φ, st.Mp, st.M⟩ := by
  induction n with
  | zero =>
    ext
    · simp only [zieglerFDLoopAux_zero, zieglerFDInit_x, Pi.add_apply, Matrix.cons_val_zero]
    · simp only [zieglerFDLoopAux_zero, zieglerFDInit_z, Pi.add_apply, Matrix.cons_val_one,
        Matrix.cons_val_zero]
    · simp only [zieglerFDLoopAux_zero, zieglerFDInit_φ, Pi.add_apply, Matrix.cons_val_two,
        Matrix.tail_cons, Matrix.head_cons, add_zero]
    · simp only [zieglerFDLoopAux_zero, zieglerFDInit_Mp]
    · simp only [zieglerFDLoopAux_zero, zieglerFDInit_M]
  | succ i ih =>
    dsimp only at ih ⊢
    rw [zieglerFDLoopAux_succ, ih, zieglerFDLoopAux_succ]
    ext
    · simp only [zieglerFDStep_def]; ring
    · simp only [zieglerFDStep_def]; ring
    · simp only [zieglerFDStep_def, Pi.add_apply, Matrix.cons_val_zero, Matrix.cons_val_one]; ring
    · simp only [zieglerFDStep_def]
    · simp only [zieglerFDStep_def, Pi.add_apply, Matrix.cons_val_zero, Matrix.cons_val_one]; ring

/-- Rigid-body translation covariance of `zieglerDiscreteShootingMap` for arbitrary distributed
loads and mesh parameters. -/
theorem isTranslationCovariant_zieglerDiscreteShootingMap (S : SectionStiffness) (L : ℝ) (N : ℕ)
    (Px Pz mMid : ℕ → ℝ) :
    IsTranslationCovariant (zieglerDiscreteShootingMap S L N Px Pz mMid) := by
  rw [isTranslationCovariant_iff]
  intro fa ra dx dz
  have htr := zieglerFDLoopAux_translate S (zieglerImplicitShearAngle S) (L / N)
    Px Pz mMid fa ra dx dz N
  dsimp only at htr
  rw [zieglerDiscreteShootingMap_def, zieglerDiscreteShootingMap_def, zieglerFDLoop_def,
    zieglerFDLoop_def, htr]
  ext k; fin_cases k <;> simp

/-- Euclidean norm invariance `(X cos θ + Z sin θ)^2 + (-X sin θ + Z cos θ)^2 = X^2 + Z^2` of end
forces under `rotateEndForces`. -/
@[simp, grind =] theorem rotateEndForces_norm_sq (θ : ℝ) (fa : Fin 3 → ℝ) :
    rotateEndForces θ fa 0 ^ 2 + rotateEndForces θ fa 1 ^ 2 = fa 0 ^ 2 + fa 1 ^ 2 := by
  simp only [rotateEndForces_def, Matrix.cons_val_zero, Matrix.cons_val_one]
  calc (fa 0 * cos θ + fa 1 * sin θ) ^ 2 + (-fa 0 * sin θ + fa 1 * cos θ) ^ 2
      = (fa 0 ^ 2 + fa 1 ^ 2) * (sin θ ^ 2 + cos θ ^ 2) := by ring
    _ = fa 0 ^ 2 + fa 1 ^ 2 := by rw [Real.sin_sq_add_cos_sq, mul_one]

/-- `SO(2)` rotation invariance of `zieglerMidFN`. -/
theorem zieglerMidFN_rotate (P1 P2 φh χ θ : ℝ) :
    zieglerMidFN (P1 * cos θ + P2 * sin θ) (-P1 * sin θ + P2 * cos θ) (φh + θ) χ =
      zieglerMidFN P1 P2 φh χ := by
  rw [zieglerMidFN_def, zieglerMidFN_def, show φh + θ - χ = (φh - χ) + θ by ring,
    Real.cos_add, Real.sin_add]
  calc -(P1 * cos θ + P2 * sin θ) * (cos (φh - χ) * cos θ - sin (φh - χ) * sin θ) +
        (-P1 * sin θ + P2 * cos θ) * (sin (φh - χ) * cos θ + cos (φh - χ) * sin θ)
      = (-P1 * cos (φh - χ) + P2 * sin (φh - χ)) * (sin θ ^ 2 + cos θ ^ 2) := by ring
    _ = -P1 * cos (φh - χ) + P2 * sin (φh - χ) := by rw [Real.sin_sq_add_cos_sq, mul_one]

/-- `SO(2)` rotation invariance of `zieglerMidFQ`. -/
theorem zieglerMidFQ_rotate (P1 P2 φh χ θ : ℝ) :
    zieglerMidFQ (P1 * cos θ + P2 * sin θ) (-P1 * sin θ + P2 * cos θ) (φh + θ) χ =
      zieglerMidFQ P1 P2 φh χ := by
  rw [zieglerMidFQ_def, zieglerMidFQ_def, show φh + θ - χ = (φh - χ) + θ by ring,
    Real.cos_add, Real.sin_add]
  calc -(P1 * cos θ + P2 * sin θ) * (sin (φh - χ) * cos θ + cos (φh - χ) * sin θ) -
        (-P1 * sin θ + P2 * cos θ) * (cos (φh - χ) * cos θ - sin (φh - χ) * sin θ)
      = (-P1 * sin (φh - χ) - P2 * cos (φh - χ)) * (sin θ ^ 2 + cos θ ^ 2) := by ring
    _ = -P1 * sin (φh - χ) - P2 * cos (φh - χ) := by rw [Real.sin_sq_add_cos_sq, mul_one]

/-- `SO(2)` rotation invariance of `zieglerMidF`. -/
theorem zieglerMidF_rotate (S : SectionStiffness) (P1 P2 φh χ θ : ℝ) :
    zieglerMidF S (P1 * cos θ + P2 * sin θ) (-P1 * sin θ + P2 * cos θ) (φh + θ) χ =
      zieglerMidF S P1 P2 φh χ := by
  rw [zieglerMidF_def, zieglerMidF_def, zieglerMidFN_rotate, zieglerMidFQ_rotate]

/-- `SO(2)` rotation invariance of `zieglerMidFDeriv`. -/
theorem zieglerMidFDeriv_rotate (S : SectionStiffness) (P1 P2 φh χ θ : ℝ) :
    zieglerMidFDeriv S (P1 * cos θ + P2 * sin θ) (-P1 * sin θ + P2 * cos θ) (φh + θ) χ =
      zieglerMidFDeriv S P1 P2 φh χ := by
  rw [zieglerMidFDeriv_def, zieglerMidFDeriv_def, zieglerMidFN_rotate, zieglerMidFQ_rotate]

/-- `SO(2)` rotation invariance of `zieglerShearNewtonIter`. -/
theorem zieglerShearNewtonIter_rotate (S : SectionStiffness) (P1 P2 φh θ : ℝ) (K : ℕ) (χ0 : ℝ) :
    zieglerShearNewtonIter S (P1 * cos θ + P2 * sin θ) (-P1 * sin θ + P2 * cos θ) (φh + θ) K χ0 =
      zieglerShearNewtonIter S P1 P2 φh K χ0 := by
  induction K with
  | zero => rfl
  | succ k ih =>
    rw [zieglerShearNewtonIter_succ, ih, zieglerShearNewtonIter_succ,
      zieglerShearNewtonStep_def, zieglerShearNewtonStep_def,
      zieglerMidF_rotate, zieglerMidFDeriv_rotate]

/-- `SO(2)` rotation invariance of `zieglerImplicitShearAngle` on the unique-solvability ball. -/
theorem zieglerImplicitShearAngle_rotate {S : SectionStiffness} (hS : S.IsPositive)
    (φh P1 P2 θ : ℝ)
    (hF' : sqrt (P1 ^ 2 + P2 ^ 2) + (P1 ^ 2 + P2 ^ 2) / S.axial < S.shear)
    (hBnd : sqrt (P1 ^ 2 + P2 ^ 2) * (1 + sqrt (P1 ^ 2 + P2 ^ 2) / S.axial) <
      S.shear * (Real.pi / 2)) :
    zieglerImplicitShearAngle S (φh + θ) (P1 * cos θ + P2 * sin θ) (-P1 * sin θ + P2 * cos θ) =
      zieglerImplicitShearAngle S φh P1 P2 := by
  have hsq : (P1 * cos θ + P2 * sin θ) ^ 2 + (-P1 * sin θ + P2 * cos θ) ^ 2 = P1 ^ 2 + P2 ^ 2 := by
    simpa [rotateEndForces_def] using rotateEndForces_norm_sq θ ![P1, P2, 0]
  obtain ⟨hmem, h0⟩ := zieglerImplicitShearAngle_spec hS φh P1 P2 hF' hBnd
  refine (zieglerImplicitShearAngle_eq_iff hS (φh + θ)
    (P1 * cos θ + P2 * sin θ) (-P1 * sin θ + P2 * cos θ)
    (by rwa [hsq]) (by rwa [hsq]) hmem).mpr ?_
  rw [← zieglerMidF_eq_zieglerShearResidual, zieglerMidF_rotate,
    zieglerMidF_eq_zieglerShearResidual, h0]

private lemma zieglerFDStep_loadFree_rotate (S : SectionStiffness) (Δξ : ℝ)
    {fa ra : Fin 3 → ℝ} {θ : ℝ} {st : ZieglerFDStepState} {χh : ℝ}
    (hMp : st.Mp = 0) :
    let fa' := rotateEndForces θ fa
    let ra' := rotateCoordsAbout (ra 0) (ra 1) θ ra
    let st' : ZieglerFDStepState :=
      ⟨ra 0 + (st.x - ra 0) * cos θ + (st.z - ra 1) * sin θ,
        ra 1 - (st.x - ra 0) * sin θ + (st.z - ra 1) * cos θ,
        st.φ + θ, 0, st.M⟩
    let out := zieglerFDStep S (fun _ _ _ ↦ χh) Δξ 0 0 0 fa ra st
    zieglerFDStep S (fun _ _ _ ↦ χh) Δξ 0 0 0 fa' ra' st' =
      ⟨ra 0 + (out.x - ra 0) * cos θ + (out.z - ra 1) * sin θ,
        ra 1 - (out.x - ra 0) * sin θ + (out.z - ra 1) * cos θ,
        out.φ + θ, 0, out.M⟩ := by
  intro fa' ra' st' out
  have hcos : cos ((st.φ + θ + st.M / S.bending * (Δξ / 2)) - χh) =
      cos ((st.φ + st.M / S.bending * (Δξ / 2) - χh) + θ) := by congr 1; ring
  have hsin : sin ((st.φ + θ + st.M / S.bending * (Δξ / 2)) - χh) =
      sin ((st.φ + st.M / S.bending * (Δξ / 2) - χh) + θ) := by congr 1; ring
  have hNt : -cos ((st.φ + st.M / S.bending * (Δξ / 2) - χh) + θ) * (fa' 0 + 0) +
      sin ((st.φ + st.M / S.bending * (Δξ / 2) - χh) + θ) * (fa' 1 + 0) =
      -cos (st.φ + st.M / S.bending * (Δξ / 2) - χh) * (fa 0 + 0) +
      sin (st.φ + st.M / S.bending * (Δξ / 2) - χh) * (fa 1 + 0) := by
    have hrot := zieglerMidFN_rotate (fa 0) (fa 1) (st.φ + st.M / S.bending * (Δξ / 2)) χh θ
    rw [zieglerMidFN_def, zieglerMidFN_def,
      show st.φ + st.M / S.bending * (Δξ / 2) + θ - χh =
        (st.φ + st.M / S.bending * (Δξ / 2) - χh) + θ by ring] at hrot
    simp only [fa', rotateEndForces_def, Matrix.cons_val_zero, Matrix.cons_val_one, add_zero]
    linarith
  have hra0 : ra' 0 = ra 0 := by simp [ra', rotateCoordsAbout_self]
  have hra1 : ra' 1 = ra 1 := by simp [ra', rotateCoordsAbout_self]
  have hfa2 : fa' 2 = fa 2 := by simp [fa', rotateEndForces_def]
  have hfa01 : ∀ dx dz : ℝ, fa' 0 * (-dx * sin θ + dz * cos θ) -
      fa' 1 * (dx * cos θ + dz * sin θ) = fa 0 * dz - fa 1 * dx := fun dx dz ↦ by
    simp only [fa', rotateEndForces_def, Matrix.cons_val_zero, Matrix.cons_val_one]
    calc (fa 0 * cos θ + fa 1 * sin θ) * (-dx * sin θ + dz * cos θ) -
          (-fa 0 * sin θ + fa 1 * cos θ) * (dx * cos θ + dz * sin θ)
        = (fa 0 * dz - fa 1 * dx) * (sin θ ^ 2 + cos θ ^ 2) := by ring
      _ = fa 0 * dz - fa 1 * dx := by rw [Real.sin_sq_add_cos_sq, mul_one]
  dsimp only [out, st']
  simp only [zieglerFDStep_def, hcos, hsin, hra0, hra1, hfa2, hMp]
  simp only [hNt]
  simp only [Real.cos_add, Real.sin_add]
  ext
  · dsimp only; ring
  · dsimp only; ring
  · dsimp only
    have hM : -fa 2 + fa' 0 * (ra 1 - (st.x - ra 0) * sin θ + (st.z - ra 1) * cos θ +
        -(sin (st.φ + st.M / S.bending * (Δξ / 2) - χh) * cos θ +
          cos (st.φ + st.M / S.bending * (Δξ / 2) - χh) * sin θ) *
        (1 + (-cos (st.φ + st.M / S.bending * (Δξ / 2) - χh) * (fa 0 + 0) +
          sin (st.φ + st.M / S.bending * (Δξ / 2) - χh) * (fa 1 + 0)) / S.axial) * Δξ - ra 1) -
      fa' 1 * (ra 0 + (st.x - ra 0) * cos θ + (st.z - ra 1) * sin θ +
        (cos (st.φ + st.M / S.bending * (Δξ / 2) - χh) * cos θ -
          sin (st.φ + st.M / S.bending * (Δξ / 2) - χh) * sin θ) *
        (1 + (-cos (st.φ + st.M / S.bending * (Δξ / 2) - χh) * (fa 0 + 0) +
          sin (st.φ + st.M / S.bending * (Δξ / 2) - χh) * (fa 1 + 0)) / S.axial) * Δξ - ra 0) +
      (0 - 0 * Δξ + 0 * (-(sin (st.φ + st.M / S.bending * (Δξ / 2) - χh) * cos θ +
          cos (st.φ + st.M / S.bending * (Δξ / 2) - χh) * sin θ) *
        (1 + (-cos (st.φ + st.M / S.bending * (Δξ / 2) - χh) * (fa 0 + 0) +
          sin (st.φ + st.M / S.bending * (Δξ / 2) - χh) * (fa 1 + 0)) / S.axial) * Δξ) -
        0 * ((cos (st.φ + st.M / S.bending * (Δξ / 2) - χh) * cos θ -
          sin (st.φ + st.M / S.bending * (Δξ / 2) - χh) * sin θ) *
        (1 + (-cos (st.φ + st.M / S.bending * (Δξ / 2) - χh) * (fa 0 + 0) +
          sin (st.φ + st.M / S.bending * (Δξ / 2) - χh) * (fa 1 + 0)) / S.axial) * Δξ)) =
      -fa 2 + fa 0 * (st.z + -sin (st.φ + st.M / S.bending * (Δξ / 2) - χh) *
        (1 + (-cos (st.φ + st.M / S.bending * (Δξ / 2) - χh) * (fa 0 + 0) +
          sin (st.φ + st.M / S.bending * (Δξ / 2) - χh) * (fa 1 + 0)) / S.axial) * Δξ - ra 1) -
      fa 1 * (st.x + cos (st.φ + st.M / S.bending * (Δξ / 2) - χh) *
        (1 + (-cos (st.φ + st.M / S.bending * (Δξ / 2) - χh) * (fa 0 + 0) +
          sin (st.φ + st.M / S.bending * (Δξ / 2) - χh) * (fa 1 + 0)) / S.axial) * Δξ - ra 0) +
      (0 - 0 * Δξ + 0 * (-sin (st.φ + st.M / S.bending * (Δξ / 2) - χh) *
        (1 + (-cos (st.φ + st.M / S.bending * (Δξ / 2) - χh) * (fa 0 + 0) +
          sin (st.φ + st.M / S.bending * (Δξ / 2) - χh) * (fa 1 + 0)) / S.axial) * Δξ) -
        0 * (cos (st.φ + st.M / S.bending * (Δξ / 2) - χh) *
        (1 + (-cos (st.φ + st.M / S.bending * (Δξ / 2) - χh) * (fa 0 + 0) +
          sin (st.φ + st.M / S.bending * (Δξ / 2) - χh) * (fa 1 + 0)) / S.axial) * Δξ)) := by
      linear_combination hfa01 (st.x - ra 0 + cos (st.φ + st.M / S.bending * (Δξ / 2) - χh) *
        (1 + (-cos (st.φ + st.M / S.bending * (Δξ / 2) - χh) * (fa 0 + 0) +
          sin (st.φ + st.M / S.bending * (Δξ / 2) - χh) * (fa 1 + 0)) / S.axial) * Δξ)
        (st.z - ra 1 + -sin (st.φ + st.M / S.bending * (Δξ / 2) - χh) *
        (1 + (-cos (st.φ + st.M / S.bending * (Δξ / 2) - χh) * (fa 0 + 0) +
          sin (st.φ + st.M / S.bending * (Δξ / 2) - χh) * (fa 1 + 0)) / S.axial) * Δξ)
    rw [hM]; ring
  · simp
  · dsimp only
    linear_combination hfa01 (st.x - ra 0 + cos (st.φ + st.M / S.bending * (Δξ / 2) - χh) *
      (1 + (-cos (st.φ + st.M / S.bending * (Δξ / 2) - χh) * (fa 0 + 0) +
        sin (st.φ + st.M / S.bending * (Δξ / 2) - χh) * (fa 1 + 0)) / S.axial) * Δξ)
      (st.z - ra 1 + -sin (st.φ + st.M / S.bending * (Δξ / 2) - χh) *
      (1 + (-cos (st.φ + st.M / S.bending * (Δξ / 2) - χh) * (fa 0 + 0) +
        sin (st.φ + st.M / S.bending * (Δξ / 2) - χh) * (fa 1 + 0)) / S.axial) * Δξ)

/-- Global `SO(2)` rotation covariance of the load-free `K`-iteration Newton discrete Ziegler
shooting map `zieglerFDNewtonShootingMap`. -/
theorem isRotationCovariant_zieglerFDNewtonShootingMap (S : SectionStiffness) (K : ℕ)
    (L : ℝ) (N : ℕ) :
    IsRotationCovariant (zieglerFDNewtonShootingMap S K L N) := by
  rw [isRotationCovariant_iff]
  intro fa ra θ
  suffices ∀ n : ℕ,
      let res := zieglerFDNewtonLoopAux S K (L / N) 0 0 0 fa ra n
      res.1.Mp = 0 ∧
      zieglerFDNewtonLoopAux S K (L / N) 0 0 0 (rotateEndForces θ fa)
        (rotateCoordsAbout (ra 0) (ra 1) θ ra) n =
      (⟨ra 0 + (res.1.x - ra 0) * cos θ + (res.1.z - ra 1) * sin θ,
        ra 1 - (res.1.x - ra 0) * sin θ + (res.1.z - ra 1) * cos θ,
        res.1.φ + θ, 0, res.1.M⟩, res.2) by
    obtain ⟨_, hN⟩ := this N
    rw [zieglerFDNewtonShootingMap_def, zieglerFDNewtonShootingMap_def,
      zieglerFDNewtonLoop_def, zieglerFDNewtonLoop_def, hN]
    ext k; fin_cases k <;> simp [rotateCoordsAbout_def]
  intro n
  induction n with
  | zero =>
    dsimp only [zieglerFDNewtonLoopAux]
    refine ⟨rfl, Prod.ext ?_ rfl⟩
    ext <;> simp [zieglerFDInit_def, rotateEndForces_def, rotateCoordsAbout_self]
  | succ i ih =>
    obtain ⟨hMp, ih_eq⟩ := ih
    refine ⟨by simp [zieglerFDNewtonLoopAux, zieglerFDStep_def, hMp], ?_⟩
    dsimp only [zieglerFDNewtonLoopAux]
    rw [ih_eq]
    have hχ : zieglerShearNewtonIter S (rotateEndForces θ fa 0 + (0 : ℕ → ℝ) i)
        (rotateEndForces θ fa 1 + (0 : ℕ → ℝ) i)
        ((zieglerFDNewtonLoopAux S K (L / N) 0 0 0 fa ra i).1.φ + θ +
          (zieglerFDNewtonLoopAux S K (L / N) 0 0 0 fa ra i).1.M / S.bending * ((L / N) / 2)) K
        (zieglerFDNewtonLoopAux S K (L / N) 0 0 0 fa ra i).2 =
        zieglerShearNewtonIter S (fa 0 + (0 : ℕ → ℝ) i) (fa 1 + (0 : ℕ → ℝ) i)
        ((zieglerFDNewtonLoopAux S K (L / N) 0 0 0 fa ra i).1.φ +
          (zieglerFDNewtonLoopAux S K (L / N) 0 0 0 fa ra i).1.M / S.bending * ((L / N) / 2)) K
        (zieglerFDNewtonLoopAux S K (L / N) 0 0 0 fa ra i).2 := by
      simp only [Pi.zero_apply, add_zero]
      rw [show (zieglerFDNewtonLoopAux S K (L / N) 0 0 0 fa ra i).1.φ + θ +
          (zieglerFDNewtonLoopAux S K (L / N) 0 0 0 fa ra i).1.M / S.bending * ((L / N) / 2) =
          ((zieglerFDNewtonLoopAux S K (L / N) 0 0 0 fa ra i).1.φ +
            (zieglerFDNewtonLoopAux S K (L / N) 0 0 0 fa ra i).1.M / S.bending *
              ((L / N) / 2)) + θ by ring]
      simpa [rotateEndForces_def] using zieglerShearNewtonIter_rotate S (fa 0) (fa 1)
        ((zieglerFDNewtonLoopAux S K (L / N) 0 0 0 fa ra i).1.φ +
          (zieglerFDNewtonLoopAux S K (L / N) 0 0 0 fa ra i).1.M / S.bending * ((L / N) / 2)) θ K
        (zieglerFDNewtonLoopAux S K (L / N) 0 0 0 fa ra i).2
    refine Prod.ext_iff.mpr ⟨?_, hχ⟩
    dsimp only
    rw [hχ]
    simpa only [Pi.zero_apply] using zieglerFDStep_loadFree_rotate S (L / N) hMp

/-- Load-free `SO(2)` rotation covariance of `zieglerDiscreteShootingMap` (evaluated with
`zieglerImplicitShearAngle S`) whenever `(fa 0, fa 1)` lies in the unique-solvability ball. -/
theorem zieglerDiscreteShootingMap_rotate {S : SectionStiffness} (hS : S.IsPositive)
    (L : ℝ) (N : ℕ) {fa : Fin 3 → ℝ} (ra : Fin 3 → ℝ) (θ : ℝ)
    (hF' : sqrt (fa 0 ^ 2 + fa 1 ^ 2) + (fa 0 ^ 2 + fa 1 ^ 2) / S.axial < S.shear)
    (hBnd : sqrt (fa 0 ^ 2 + fa 1 ^ 2) * (1 + sqrt (fa 0 ^ 2 + fa 1 ^ 2) / S.axial) <
      S.shear * (Real.pi / 2)) :
    zieglerDiscreteShootingMap S L N 0 0 0 (rotateEndForces θ fa)
      (rotateCoordsAbout (ra 0) (ra 1) θ ra) =
      rotateCoordsAbout (ra 0) (ra 1) θ (zieglerDiscreteShootingMap S L N 0 0 0 fa ra) := by
  suffices ∀ n : ℕ,
      let st := zieglerFDLoopAux S (zieglerImplicitShearAngle S) (L / N) 0 0 0 fa ra n
      st.Mp = 0 ∧
      zieglerFDLoopAux S (zieglerImplicitShearAngle S) (L / N) 0 0 0 (rotateEndForces θ fa)
        (rotateCoordsAbout (ra 0) (ra 1) θ ra) n =
      ⟨ra 0 + (st.x - ra 0) * cos θ + (st.z - ra 1) * sin θ,
        ra 1 - (st.x - ra 0) * sin θ + (st.z - ra 1) * cos θ,
        st.φ + θ, 0, st.M⟩ by
    obtain ⟨_, hN⟩ := this N
    rw [zieglerDiscreteShootingMap_def, zieglerDiscreteShootingMap_def,
      zieglerFDLoop_def, zieglerFDLoop_def, hN]
    ext k; fin_cases k <;> simp [rotateCoordsAbout_def]
  intro n
  induction n with
  | zero =>
    refine ⟨rfl, ?_⟩
    ext <;> simp [zieglerFDInit_def, rotateEndForces_def, rotateCoordsAbout_self]
  | succ i ih =>
    obtain ⟨hMp, ih_eq⟩ := ih
    refine ⟨by simp [zieglerFDLoopAux_succ, zieglerFDStep_def, hMp], ?_⟩
    rw [zieglerFDLoopAux_succ, ih_eq, zieglerFDLoopAux_succ]
    set st := zieglerFDLoopAux S (zieglerImplicitShearAngle S) (L / N) 0 0 0 fa ra i
    set φh := st.φ + st.M / S.bending * ((L / N) / 2)
    have hχ : zieglerImplicitShearAngle S (st.φ + θ + st.M / S.bending * ((L / N) / 2))
        (rotateEndForces θ fa 0 + 0) (rotateEndForces θ fa 1 + 0) =
        zieglerImplicitShearAngle S φh (fa 0 + 0) (fa 1 + 0) := by
      rw [add_zero, add_zero, add_zero, add_zero,
        show st.φ + θ + st.M / S.bending * ((L / N) / 2) = φh + θ by dsimp [φh]; ring]
      simpa [rotateEndForces_def] using zieglerImplicitShearAngle_rotate hS φh (fa 0) (fa 1) θ
        hF' hBnd
    have hstep1 : zieglerFDStep S (zieglerImplicitShearAngle S) (L / N) 0 0 0
        (rotateEndForces θ fa) (rotateCoordsAbout (ra 0) (ra 1) θ ra)
        ⟨ra 0 + (st.x - ra 0) * cos θ + (st.z - ra 1) * sin θ,
          ra 1 - (st.x - ra 0) * sin θ + (st.z - ra 1) * cos θ, st.φ + θ, 0, st.M⟩ =
        zieglerFDStep S (fun _ _ _ ↦ zieglerImplicitShearAngle S φh (fa 0 + 0) (fa 1 + 0))
          (L / N) 0 0 0 (rotateEndForces θ fa) (rotateCoordsAbout (ra 0) (ra 1) θ ra)
          ⟨ra 0 + (st.x - ra 0) * cos θ + (st.z - ra 1) * sin θ,
            ra 1 - (st.x - ra 0) * sin θ + (st.z - ra 1) * cos θ, st.φ + θ, 0, st.M⟩ := by
      simp only [zieglerFDStep_def, hχ]
    have hstep2 : zieglerFDStep S (zieglerImplicitShearAngle S) (L / N) 0 0 0 fa ra st =
        zieglerFDStep S (fun _ _ _ ↦ zieglerImplicitShearAngle S φh (fa 0 + 0) (fa 1 + 0))
          (L / N) 0 0 0 fa ra st := by
      simp only [zieglerFDStep_def, φh]
    simp only [Pi.zero_apply]
    rw [hstep1, hstep2]
    exact zieglerFDStep_loadFree_rotate S (L / N) hMp

end Papers.arxiv_2410_04915
end
