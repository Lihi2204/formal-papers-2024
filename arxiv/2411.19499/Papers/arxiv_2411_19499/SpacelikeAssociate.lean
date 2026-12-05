module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Seher Kaya, Rafael López, "On intrinsic
   rotational surfaces in the Lorentz-Minkowski space", arXiv:2411.19499v1,
   https://arxiv.org/abs/2411.19499. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2411_19499.Basic
public import TauCeti.Analysis.Complex.Wirtinger.Holomorphic

import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.Calculus.FDeriv.Symmetric
import Mathlib.Analysis.Calculus.ParametricIntervalIntegral
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.DerivHyp
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.LinearCombination

/-!
# Spacelike Associate Surfaces and Bonnet–Lie Transformation

Formalization of the spacelike associate surface theory (Section 3, Proposition 3.1) of
Seher Kaya and Rafael López, *On intrinsic rotational surfaces in the Lorentz-Minkowski space*
(`arXiv:2411.19499v1`).

## Main declarations

- **Traceless rotation conjugation**: `rotMatrix_conj_traceless`,
  `rotMatrix_tangent_conj_traceless`.
- **Schwarz symmetry**: `secondPartial_comm_of_contDiffAt`.
- **Complex lift and Cauchy–Riemann bridge**: `complexLift`,
  `differentiableAt_complexLift_iff_cauchyRiemann`, `differentiableAt_complexLift_swap_iff`.
- **Spacelike associate family**: `associateSpacelike`, `associateSpacelike_coordPartial_zero`,
  `associateSpacelike_coordPartial_one`, `associateSpacelike_tangentSpan_eq`,
  `associateSpacelike_firstFundForm`, `associateSpacelike_isNonDegenerateAt`,
  `associateSpacelike_isUnitNormalAt`, `harmonic_of_conformal_spacelike_zmc`,
  `associateSpacelike_secondFundForm`, `associateSpacelike_shapeOp`,
  `associateSpacelike_tangentShapeOp`, `associateSpacelike_meanCurv_eq_zero`.
- **Rectangular conjugate existence and twist shift**: `exists_conjugate_on_rectDomain`,
  `associateSpacelike_hasTwistOn`, `exists_associateSpacelike_hasTwistOn_shift`,
  `exists_associateSpacelike_zero_shift`.
- **Erratum counterexample**: `spacelikeAssociate_ara_counterexample`.

## Source correspondence

- `smyth-surfaces-finalversion.tex` (`arXiv:2411.19499v1`),
  Section 3, lines 510–520 and 546–547 (Proposition 3.1, `\eqref{ara}`):
  - Holomorphic lift and conjugate surface: `complexLift`,
    `differentiableAt_complexLift_iff_cauchyRiemann`, `exists_conjugate_on_rectDomain`.
  - Associate surface isometry, Gauss-map invariance, and Bonnet–Lie transformation:
    `associateSpacelike`, `associateSpacelike_firstFundForm`,
    `associateSpacelike_isUnitNormalAt`, `associateSpacelike_shapeOp`,
    `associateSpacelike_tangentShapeOp`, `associateSpacelike_meanCurv_eq_zero`,
    `spacelikeAssociate_ara_counterexample`.
  - Twist shift reduction `α(v) = a v + c` to `a v`: `associateSpacelike_hasTwistOn`,
    `exists_associateSpacelike_hasTwistOn_shift`, `exists_associateSpacelike_zero_shift`.

## Formalization Notes

- In Proposition 3.1 (`\eqref{ara}`), the printed spacelike Bonnet–Lie relation
  `A^θ ∘ X^θ = R_θ A R_{-θ} ∘ X` differs from the exact relation by a factor of `2` and sign:
  the coordinate shape-operator matrix satisfies `A^θ_coord = R(-θ/2) A R(θ/2) = R(-θ) A`
  (`associateSpacelike_shapeOp`), and in the shared tangent-plane frame `{X_u, X_v}` it
  satisfies `A^θ_tan = R(θ/2) A R(-θ/2) = A R(-θ)` (`associateSpacelike_tangentShapeOp`).
  Verified on the elliptic catenoid at `θ = π / 2` in `spacelikeAssociate_ara_counterexample`.
-/

public section

open scoped ContDiff Matrix Topology
open PseudoEuclidean

namespace Papers.arxiv_2411_19499

/-! ### 1. Traceless Rotation Conjugation and Derivative Helpers -/

section RotMatrixTraceless

private lemma rotMatrix_00 (θ : ℝ) : rotMatrix θ 0 0 = Real.cos θ := rfl
private lemma rotMatrix_01 (θ : ℝ) : rotMatrix θ 0 1 = -Real.sin θ := rfl
private lemma rotMatrix_10 (θ : ℝ) : rotMatrix θ 1 0 = Real.sin θ := rfl
private lemma rotMatrix_11 (θ : ℝ) : rotMatrix θ 1 1 = Real.cos θ := rfl

/-- For a symmetric traceless `2 × 2` matrix `A`, `rotMatrix (-θ) * A` equals the half-angle
conjugation `rotMatrix (-θ / 2) * A * rotMatrix (θ / 2)`. -/
theorem rotMatrix_conj_traceless {A : Matrix (Fin 2) (Fin 2) ℝ}
    (hsym : A 0 1 = A 1 0) (htr : A 0 0 + A 1 1 = 0) (θ : ℝ) :
    rotMatrix (-θ) * A = rotMatrix (-θ / 2) * A * rotMatrix (θ / 2) := by
  have hA11 : A 1 1 = -A 0 0 := eq_neg_of_add_eq_zero_right htr
  have hnd : -θ / 2 = -(θ / 2) := by ring
  have hc : Real.cos θ = Real.cos (θ / 2) ^ 2 - Real.sin (θ / 2) ^ 2 := by
    conv_lhs => rw [show θ = θ / 2 + θ / 2 by ring, Real.cos_add]
    ring
  have hs : Real.sin θ = 2 * Real.sin (θ / 2) * Real.cos (θ / 2) := by
    conv_lhs => rw [show θ = θ / 2 + θ / 2 by ring, Real.sin_add]
    ring
  rw [hnd]; ext i j; fin_cases i <;> fin_cases j <;>
    simp only [Fin.zero_eta, Fin.mk_one, Matrix.mul_apply, Fin.sum_univ_two,
      rotMatrix_00, rotMatrix_01, rotMatrix_10, rotMatrix_11,
      Real.cos_neg, Real.sin_neg, hsym, hA11, hc, hs] <;> ring

/-- Tangent-plane conjugation identity for a symmetric traceless `2 × 2` matrix `A`:
`rotMatrix θ * (rotMatrix (-θ) * A) * rotMatrix (-θ) =
  rotMatrix (θ / 2) * A * rotMatrix (-θ / 2)`. -/
theorem rotMatrix_tangent_conj_traceless {A : Matrix (Fin 2) (Fin 2) ℝ}
    (hsym : A 0 1 = A 1 0) (htr : A 0 0 + A 1 1 = 0) (θ : ℝ) :
    rotMatrix θ * (rotMatrix (-θ) * A) * rotMatrix (-θ) =
      rotMatrix (θ / 2) * A * rotMatrix (-θ / 2) := by
  rw [← Matrix.mul_assoc, rotMatrix_mul_neg, Matrix.one_mul]
  have h1 := rotMatrix_conj_traceless hsym htr (-θ)
  have hA11 : A 1 1 = -A 0 0 := eq_neg_of_add_eq_zero_right htr
  have hneg : rotMatrix θ * A = A * rotMatrix (-θ) := by
    ext i j; rw [Matrix.mul_apply, Fin.sum_univ_two, Matrix.mul_apply, Fin.sum_univ_two]
    fin_cases i <;> fin_cases j <;>
      simp [rotMatrix_00, rotMatrix_01, rotMatrix_10, rotMatrix_11, hsym, hA11] <;> ring
  rw [← hneg]; simpa [neg_div, neg_neg] using h1

end RotMatrixTraceless

section DerivativeHelpers

private lemma tendsto_update_nhds (x : Fin 2 → ℝ) (i : Fin 2) :
    Filter.Tendsto (fun t : ℝ ↦ Function.update x i t) (nhds (x i)) (nhds x) := by
  have hcont : Continuous (fun t : ℝ ↦ Function.update x i t) := continuous_pi fun j ↦ by
    by_cases hji : j = i
    · subst hji; simpa using continuous_id'
    · simpa [hji] using continuous_const
  simpa [Function.update_eq_self] using hcont.tendsto (x i)

private lemma hasDerivAt_update (x : Fin 2 → ℝ) (i : Fin 2) (t : ℝ) :
    HasDerivAt (fun s ↦ Function.update x i s) (Pi.single i (1 : ℝ)) t := by
  refine hasDerivAt_pi.mpr fun j ↦ ?_
  by_cases hji : j = i
  · subst hji; simpa using hasDerivAt_id' t
  · simpa [hji] using hasDerivAt_const t (x j)

private lemma differentiableAt_slice {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {f : (Fin 2 → ℝ) → E} {x : Fin 2 → ℝ} (hf : DifferentiableAt ℝ f x) (i : Fin 2) :
    DifferentiableAt ℝ (fun t ↦ f (Function.update x i t)) (x i) := by
  rw [← Function.update_eq_self i x] at hf
  exact (hf.hasFDerivAt.comp_hasDerivAt (x i) (hasDerivAt_update x i (x i))).differentiableAt

private lemma coordPartial_eq_fderiv {m : ℕ} {Ψ : (Fin 2 → ℝ) → Fin m → ℝ} {x : Fin 2 → ℝ}
    (hΨ : DifferentiableAt ℝ Ψ x) (i : Fin 2) :
    coordPartial i Ψ x = fderiv ℝ Ψ x (Pi.single i 1) := by
  have hΨu : DifferentiableAt ℝ Ψ (Function.update x i (x i)) := by
    rwa [Function.update_eq_self]
  have hcomp := hΨu.hasFDerivAt.comp_hasDerivAt (x i) (hasDerivAt_update x i (x i))
  rw [Function.update_eq_self] at hcomp
  exact HasDerivAt.coordPartial_eq hcomp

private lemma contDiffAt_differentiableAt_nhds {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] {f : (Fin 2 → ℝ) → E} {p : Fin 2 → ℝ}
    (hf : ContDiffAt ℝ 2 f p) :
    ∀ᶠ q in nhds p, DifferentiableAt ℝ f q := by
  obtain ⟨u, hu, hcu⟩ := hf.contDiffOn le_rfl (by simp)
  rcases mem_nhds_iff.mp hu with ⟨v, hvu, hvopen, hpv⟩
  filter_upwards [hvopen.mem_nhds hpv] with q hqv
  exact ((hcu.mono hvu).contDiffAt (hvopen.mem_nhds hqv)).differentiableAt (by simp)

private lemma coordPartial_differentiableAt {m : ℕ} {Ψ : (Fin 2 → ℝ) → Fin m → ℝ}
    {p : Fin 2 → ℝ} (hΨ : ContDiffAt ℝ 2 Ψ p) (j : Fin 2) :
    DifferentiableAt ℝ (coordPartial j Ψ) p := by
  have hev : (fun q ↦ fderiv ℝ Ψ q (Pi.single j 1)) =ᶠ[nhds p] coordPartial j Ψ := by
    filter_upwards [contDiffAt_differentiableAt_nhds hΨ] with q hq
    exact (coordPartial_eq_fderiv hq j).symm
  have hdf : DifferentiableAt ℝ (fun q ↦ fderiv ℝ Ψ q (Pi.single j 1)) p :=
    ((hΨ.fderiv_right (m := 1) (by decide)).differentiableAt (by decide)).clm_apply
      (differentiableAt_const _)
  exact hdf.congr_of_eventuallyEq hev.symm

private lemma coordPartial_slice_differentiableAt {m : ℕ} {Ψ : (Fin 2 → ℝ) → Fin m → ℝ}
    {p : Fin 2 → ℝ} (hΨ : ContDiffAt ℝ 2 Ψ p) (i j : Fin 2) :
    DifferentiableAt ℝ (fun t ↦ coordPartial j Ψ (Function.update p i t)) (p i) :=
  differentiableAt_slice (coordPartial_differentiableAt hΨ j) i

private lemma secondPartial_eq_sndFDeriv {m : ℕ} {Ψ : (Fin 2 → ℝ) → Fin m → ℝ}
    {p : Fin 2 → ℝ} (hΨ : ContDiffAt ℝ 2 Ψ p) (i j : Fin 2) :
    secondPartial i j Ψ p = fderiv ℝ (fderiv ℝ Ψ) p (Pi.single i 1) (Pi.single j 1) := by
  have hev : (fun q ↦ coordPartial j Ψ q) =ᶠ[nhds p] fun q ↦ fderiv ℝ Ψ q (Pi.single j 1) := by
    filter_upwards [contDiffAt_differentiableAt_nhds hΨ] with q hq
    exact coordPartial_eq_fderiv hq j
  have hd : DifferentiableAt ℝ (fderiv ℝ Ψ) p :=
    (hΨ.fderiv_right (m := 1) (by decide)).differentiableAt (by decide)
  have hclm : HasFDerivAt (fun q ↦ fderiv ℝ Ψ q (Pi.single j 1))
      ((ContinuousLinearMap.apply ℝ (Fin m → ℝ) (Pi.single j 1)).comp (fderiv ℝ (fderiv ℝ Ψ) p))
      (Function.update p i (p i)) := by
    rw [Function.update_eq_self]
    exact (ContinuousLinearMap.apply ℝ (Fin m → ℝ) (Pi.single j 1)).hasFDerivAt.comp p
      hd.hasFDerivAt
  have hslice := hclm.comp_hasDerivAt (p i) (hasDerivAt_update p i (p i))
  rw [secondPartial_def, coordPartial_congr_of_nhds hev]
  exact HasDerivAt.coordPartial_eq hslice

/-- Schwarz symmetry of mixed second partial derivatives for `C²` maps
`(Fin 2 → ℝ) → Fin m → ℝ`. -/
theorem secondPartial_comm_of_contDiffAt {m : ℕ} {Ψ : (Fin 2 → ℝ) → Fin m → ℝ}
    {p : Fin 2 → ℝ} (hΨ : ContDiffAt ℝ 2 Ψ p) (i j : Fin 2) :
    secondPartial i j Ψ p = secondPartial j i Ψ p := by
  rw [secondPartial_eq_sndFDeriv hΨ i j, secondPartial_eq_sndFDeriv hΨ j i]
  exact (hΨ.isSymmSndFDerivAt (by simp)).eq (Pi.single i 1) (Pi.single j 1)

private lemma coordPartial_add_const_smul {m : ℕ} {Ψ₁ Ψ₂ : (Fin 2 → ℝ) → Fin m → ℝ}
    {p : Fin 2 → ℝ} (c₁ c₂ : ℝ) (i : Fin 2)
    (h₁ : DifferentiableAt ℝ Ψ₁ p) (h₂ : DifferentiableAt ℝ Ψ₂ p) :
    coordPartial i (fun q ↦ c₁ • Ψ₁ q + c₂ • Ψ₂ q) p =
      c₁ • coordPartial i Ψ₁ p + c₂ • coordPartial i Ψ₂ p := by
  rw [coordPartial_add ((differentiableAt_slice h₁ i).const_smul c₁)
    ((differentiableAt_slice h₂ i).const_smul c₂), coordPartial_smul, coordPartial_smul]

private lemma secondPartial_add_const_smul {m : ℕ} {Ψ₁ Ψ₂ : (Fin 2 → ℝ) → Fin m → ℝ}
    {p : Fin 2 → ℝ} (c₁ c₂ : ℝ) (i j : Fin 2)
    (h₁ : ContDiffAt ℝ 2 Ψ₁ p) (h₂ : ContDiffAt ℝ 2 Ψ₂ p) :
    secondPartial i j (fun q ↦ c₁ • Ψ₁ q + c₂ • Ψ₂ q) p =
      c₁ • secondPartial i j Ψ₁ p + c₂ • secondPartial i j Ψ₂ p := by
  have hev : coordPartial j (fun q ↦ c₁ • Ψ₁ q + c₂ • Ψ₂ q) =ᶠ[nhds p]
      fun q ↦ c₁ • coordPartial j Ψ₁ q + c₂ • coordPartial j Ψ₂ q := by
    filter_upwards [contDiffAt_differentiableAt_nhds h₁,
      contDiffAt_differentiableAt_nhds h₂] with q hq₁ hq₂
    exact coordPartial_add_const_smul c₁ c₂ j hq₁ hq₂
  rw [secondPartial_def, coordPartial_congr_of_nhds hev,
    coordPartial_add ((coordPartial_slice_differentiableAt h₁ i j).const_smul c₁)
      ((coordPartial_slice_differentiableAt h₂ i j).const_smul c₂),
    coordPartial_smul, coordPartial_smul, ← secondPartial_def, ← secondPartial_def]

private lemma coordPartial_contDiffOn_open {n m : ℕ} {U : Set (Fin 2 → ℝ)} (hU : IsOpen U)
    {f : (Fin 2 → ℝ) → Fin m → ℝ} (hf : ContDiffOn ℝ (n + 1 : ℕ) f U) (i : Fin 2) :
    ContDiffOn ℝ n (coordPartial i f) U := by
  have heq : ∀ p ∈ U, coordPartial i f p = fderivWithin ℝ f U p (Pi.single i 1) := fun p hp ↦ by
    have hdiff : DifferentiableAt ℝ f p :=
      (hf.contDiffAt (hU.mem_nhds hp)).differentiableAt (by simp)
    rw [fderivWithin_eq_fderiv (hU.uniqueDiffWithinAt hp) hdiff]
    exact coordPartial_eq_fderiv hdiff i
  exact ((hf.fderivWithin hU.uniqueDiffOn (m := n) le_rfl).clm_apply contDiffOn_const).congr heq

end DerivativeHelpers

/-! ### 2. Complex Lift, Cauchy–Riemann Bridge, and Spacelike Associate Surfaces -/

section SpacelikeAssociate

/-- Complex lift `z ↦ X(Re z, Im z) + i X*(Re z, Im z)` into `Fin m → ℂ`. -/
noncomputable def complexLift {m : ℕ} (X Xstar : (Fin 2 → ℝ) → Fin m → ℝ)
    (z : ℂ) : Fin m → ℂ :=
  fun k ↦ (X ![z.re, z.im] k : ℂ) + Complex.I * (Xstar ![z.re, z.im] k : ℂ)

/-- Definitional unfolding of `complexLift`. -/
theorem complexLift_def {m : ℕ} (X Xstar : (Fin 2 → ℝ) → Fin m → ℝ) (z : ℂ) :
    complexLift X Xstar z =
      fun k ↦ (X ![z.re, z.im] k : ℂ) + Complex.I * (Xstar ![z.re, z.im] k : ℂ) := by rfl

private noncomputable def complexToFin2 : ℂ →L[ℝ] (Fin 2 → ℝ) :=
  ContinuousLinearMap.pi ![Complex.reCLM, Complex.imCLM]

private lemma complexToFin2_apply (z : ℂ) : complexToFin2 z = ![z.re, z.im] := by
  ext i; fin_cases i <;> rfl

private lemma hasFDerivAt_complexLift_coord {m : ℕ} {X Xstar : (Fin 2 → ℝ) → Fin m → ℝ}
    {z : ℂ} (hX : DifferentiableAt ℝ X ![z.re, z.im])
    (hXs : DifferentiableAt ℝ Xstar ![z.re, z.im]) (k : Fin m) :
    HasFDerivAt (fun w : ℂ ↦ complexLift X Xstar w k)
      ((Complex.ofRealCLM.comp ((ContinuousLinearMap.proj (R := ℝ) k).comp
        (fderiv ℝ X ![z.re, z.im])) +
        (ContinuousLinearMap.mul ℝ ℂ Complex.I).comp (Complex.ofRealCLM.comp
          ((ContinuousLinearMap.proj (R := ℝ) k).comp
            (fderiv ℝ Xstar ![z.re, z.im])))).comp complexToFin2) z := by
  rw [← complexToFin2_apply] at hX hXs ⊢
  let projR : (Fin m → ℝ) →L[ℝ] ℝ := ContinuousLinearMap.proj (R := ℝ) k
  have h1 := ((Complex.ofRealCLM.hasFDerivAt.comp (complexToFin2 z)
    (projR.hasFDerivAt.comp (complexToFin2 z) hX.hasFDerivAt)).comp z complexToFin2.hasFDerivAt)
  have h2 := (((ContinuousLinearMap.mul ℝ ℂ Complex.I).hasFDerivAt.comp (complexToFin2 z)
    (Complex.ofRealCLM.hasFDerivAt.comp (complexToFin2 z)
      (projR.hasFDerivAt.comp (complexToFin2 z) hXs.hasFDerivAt))).comp z
    complexToFin2.hasFDerivAt)
  refine (h1.add h2).congr_of_eventuallyEq (Filter.Eventually.of_forall fun w ↦ ?_)
  simp [complexLift, projR, complexToFin2_apply]

/-- Cauchy–Riemann equivalence via
`TauCeti.differentiableAt_iff_conjWirtingerDeriv_apply_one_eq_zero`:
for real-differentiable `X, Xstar`, `X + i Xstar` is complex differentiable at `z` iff
`∂_0 X = ∂_1 Xstar` and `∂_1 X = -∂_0 Xstar` at `(Re z, Im z)`. -/
theorem differentiableAt_complexLift_iff_cauchyRiemann {m : ℕ}
    {X Xstar : (Fin 2 → ℝ) → Fin m → ℝ} {z : ℂ}
    (hX : DifferentiableAt ℝ X ![z.re, z.im])
    (hXs : DifferentiableAt ℝ Xstar ![z.re, z.im]) :
    DifferentiableAt ℂ (complexLift X Xstar) z ↔
      coordPartial 0 X ![z.re, z.im] = coordPartial 1 Xstar ![z.re, z.im] ∧
        coordPartial 1 X ![z.re, z.im] = -coordPartial 0 Xstar ![z.re, z.im] := by
  have hcoord : ∀ k : Fin m, DifferentiableAt ℝ (fun w ↦ complexLift X Xstar w k) z :=
    fun k ↦ (hasFDerivAt_complexLift_coord hX hXs k).differentiableAt
  have hR : DifferentiableAt ℝ (complexLift X Xstar) z := differentiableAt_pi.mpr hcoord
  rw [TauCeti.differentiableAt_iff_conjWirtingerDeriv_apply_one_eq_zero hR]
  have h1 : complexToFin2 (1 : ℂ) = Pi.single 0 1 := by
    ext i; fin_cases i <;> simp [complexToFin2_apply]
  have hI : complexToFin2 Complex.I = Pi.single 1 1 := by
    ext i; fin_cases i <;> simp [complexToFin2_apply]
  have hfd : ∀ (v : ℂ) (k : Fin m), fderiv ℝ (complexLift X Xstar) z v k =
      (fderiv ℝ X ![z.re, z.im] (complexToFin2 v) k : ℂ) +
        Complex.I * (fderiv ℝ Xstar ![z.re, z.im] (complexToFin2 v) k : ℂ) := fun v k ↦ by
    have hp : (fderiv ℝ (complexLift X Xstar) z v) k =
        fderiv ℝ (fun w ↦ complexLift X Xstar w k) z v := by
      rw [fderiv_pi hcoord, ContinuousLinearMap.pi_apply]
    rw [hp, (hasFDerivAt_complexLift_coord hX hXs k).fderiv]
    simp [Complex.ofRealCLM_apply]
  have hcw : ∀ k : Fin m, TauCeti.conjWirtingerDeriv (complexLift X Xstar) z 1 k =
      (2 : ℂ)⁻¹ *
        ((coordPartial 0 X ![z.re, z.im] k - coordPartial 1 Xstar ![z.re, z.im] k : ℝ) +
          Complex.I *
            (coordPartial 0 Xstar ![z.re, z.im] k + coordPartial 1 X ![z.re, z.im] k : ℝ)) := by
    intro k
    rw [TauCeti.conjWirtingerDeriv_apply]
    simp only [Pi.smul_apply, Pi.add_apply, smul_eq_mul, mul_one]
    rw [hfd 1 k, hfd Complex.I k, h1, hI, ← coordPartial_eq_fderiv hX 0,
      ← coordPartial_eq_fderiv hXs 0, ← coordPartial_eq_fderiv hX 1,
      ← coordPartial_eq_fderiv hXs 1]
    push_cast; ring_nf; simp only [Complex.I_sq]; ring
  constructor
  · intro h0
    constructor <;> ext k
    · have h := congrFun h0 k; rw [hcw k, Pi.zero_apply, mul_eq_zero] at h
      rcases h with h2 | hsum
      · norm_num at h2
      · have hre := congrArg Complex.re hsum; simp at hre; linarith
    · have h := congrFun h0 k; rw [hcw k, Pi.zero_apply, mul_eq_zero] at h
      rcases h with h2 | hsum
      · norm_num at h2
      · have him := congrArg Complex.im hsum; simp at him ⊢; linarith
  · rintro ⟨h0, h1'⟩; ext k; rw [hcw k, Pi.zero_apply]
    have hre : coordPartial 0 X ![z.re, z.im] k - coordPartial 1 Xstar ![z.re, z.im] k = 0 := by
      rw [h0, sub_self]
    have him : coordPartial 0 Xstar ![z.re, z.im] k + coordPartial 1 X ![z.re, z.im] k = 0 := by
      have := congrFun h1' k; simp only [Pi.neg_apply] at this; linarith
    simp [hre, him]

/-- Conjugate-pair Cauchy–Riemann characterization: `Xstar + i X` is complex differentiable at `z`
iff `∂_0 Xstar = ∂_1 X` and `∂_1 Xstar = -∂_0 X` at `(Re z, Im z)`. -/
theorem differentiableAt_complexLift_swap_iff {m : ℕ}
    {X Xstar : (Fin 2 → ℝ) → Fin m → ℝ} {z : ℂ}
    (hX : DifferentiableAt ℝ X ![z.re, z.im])
    (hXs : DifferentiableAt ℝ Xstar ![z.re, z.im]) :
    DifferentiableAt ℂ (complexLift Xstar X) z ↔
      coordPartial 0 Xstar ![z.re, z.im] = coordPartial 1 X ![z.re, z.im] ∧
        coordPartial 1 Xstar ![z.re, z.im] = -coordPartial 0 X ![z.re, z.im] :=
  differentiableAt_complexLift_iff_cauchyRiemann hXs hX

/-- The spacelike associate surface family `X^θ(p) = cos θ • X(p) + sin θ • X*(p)`. -/
noncomputable def associateSpacelike {m : ℕ}
    (X Xstar : (Fin 2 → ℝ) → Fin m → ℝ) (θ : ℝ) (p : Fin 2 → ℝ) : Fin m → ℝ :=
  Real.cos θ • X p + Real.sin θ • Xstar p

/-- Definitional unfolding of `associateSpacelike`. -/
theorem associateSpacelike_def {m : ℕ} (X Xstar : (Fin 2 → ℝ) → Fin m → ℝ)
    (θ : ℝ) (p : Fin 2 → ℝ) :
    associateSpacelike X Xstar θ p = Real.cos θ • X p + Real.sin θ • Xstar p := by rfl

@[simp, grind =] theorem associateSpacelike_zero {m : ℕ}
    (X Xstar : (Fin 2 → ℝ) → Fin m → ℝ) (p : Fin 2 → ℝ) :
    associateSpacelike X Xstar 0 p = X p := by
  simp [associateSpacelike]

@[simp, grind =] theorem associateSpacelike_pi_div_two {m : ℕ}
    (X Xstar : (Fin 2 → ℝ) → Fin m → ℝ) (p : Fin 2 → ℝ) :
    associateSpacelike X Xstar (Real.pi / 2) p = Xstar p := by
  simp [associateSpacelike]

/-- First coordinate partial of `associateSpacelike`:
`∂_0 X^θ = cos θ • ∂_0 X + sin θ • ∂_1 X`. -/
theorem associateSpacelike_coordPartial_zero {m : ℕ} {X Xstar : (Fin 2 → ℝ) → Fin m → ℝ}
    {p : Fin 2 → ℝ} (θ : ℝ) (hX : DifferentiableAt ℝ X p) (hXs : DifferentiableAt ℝ Xstar p)
    (hCR0 : coordPartial 0 Xstar p = coordPartial 1 X p) :
    coordPartial 0 (associateSpacelike X Xstar θ) p =
      Real.cos θ • coordPartial 0 X p + Real.sin θ • coordPartial 1 X p := by
  change coordPartial 0 (fun q ↦ Real.cos θ • X q + Real.sin θ • Xstar q) p = _
  rw [coordPartial_add_const_smul (Real.cos θ) (Real.sin θ) 0 hX hXs, hCR0]

/-- Second coordinate partial of `associateSpacelike`:
`∂_1 X^θ = -sin θ • ∂_0 X + cos θ • ∂_1 X`. -/
theorem associateSpacelike_coordPartial_one {m : ℕ} {X Xstar : (Fin 2 → ℝ) → Fin m → ℝ}
    {p : Fin 2 → ℝ} (θ : ℝ) (hX : DifferentiableAt ℝ X p) (hXs : DifferentiableAt ℝ Xstar p)
    (hCR1 : coordPartial 1 Xstar p = -coordPartial 0 X p) :
    coordPartial 1 (associateSpacelike X Xstar θ) p =
      -Real.sin θ • coordPartial 0 X p + Real.cos θ • coordPartial 1 X p := by
  change coordPartial 1 (fun q ↦ Real.cos θ • X q + Real.sin θ • Xstar q) p = _
  rw [coordPartial_add_const_smul (Real.cos θ) (Real.sin θ) 1 hX hXs, hCR1, smul_neg, neg_smul,
    add_comm]

/-- Tangent planes of `X` and `associateSpacelike X Xstar θ` coincide at `p`. -/
theorem associateSpacelike_tangentSpan_eq {m : ℕ} {X Xstar : (Fin 2 → ℝ) → Fin m → ℝ}
    {p : Fin 2 → ℝ} (θ : ℝ) (hX : DifferentiableAt ℝ X p) (hXs : DifferentiableAt ℝ Xstar p)
    (hCR0 : coordPartial 0 Xstar p = coordPartial 1 X p)
    (hCR1 : coordPartial 1 Xstar p = -coordPartial 0 X p) :
    Submodule.span ℝ (Set.range (tangentFrame (associateSpacelike X Xstar θ) p)) =
      Submodule.span ℝ (Set.range (tangentFrame X p)) := by
  have hu := associateSpacelike_coordPartial_zero θ hX hXs hCR0
  have hv := associateSpacelike_coordPartial_one θ hX hXs hCR1
  have hcs := Real.cos_sq_add_sin_sq θ
  have hmem : ∀ i : Fin 2, tangentFrame X p i ∈
      Submodule.span ℝ (Set.range (tangentFrame (associateSpacelike X Xstar θ) p)) := by
    intro i
    have h0 : tangentFrame (associateSpacelike X Xstar θ) p 0 ∈
        Submodule.span ℝ (Set.range (tangentFrame (associateSpacelike X Xstar θ) p)) :=
      Submodule.subset_span ⟨0, rfl⟩
    have h1 : tangentFrame (associateSpacelike X Xstar θ) p 1 ∈
        Submodule.span ℝ (Set.range (tangentFrame (associateSpacelike X Xstar θ) p)) :=
      Submodule.subset_span ⟨1, rfl⟩
    fin_cases i
    · dsimp only [Fin.zero_eta]
      have hid : tangentFrame X p 0 =
          Real.cos θ • tangentFrame (associateSpacelike X Xstar θ) p 0 -
            Real.sin θ • tangentFrame (associateSpacelike X Xstar θ) p 1 := by
        simp only [tangentFrame_apply, hu, hv, smul_add, smul_smul]
        ext k; simp only [Pi.sub_apply, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
        linear_combination -hcs * coordPartial 0 X p k
      rw [hid]; exact Submodule.sub_mem _ (Submodule.smul_mem _ _ h0) (Submodule.smul_mem _ _ h1)
    · dsimp only [Fin.mk_one]
      have hid : tangentFrame X p 1 =
          Real.sin θ • tangentFrame (associateSpacelike X Xstar θ) p 0 +
            Real.cos θ • tangentFrame (associateSpacelike X Xstar θ) p 1 := by
        simp only [tangentFrame_apply, hu, hv, smul_add, smul_smul]
        ext k; simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
        linear_combination -hcs * coordPartial 1 X p k
      rw [hid]; exact Submodule.add_mem _ (Submodule.smul_mem _ _ h0) (Submodule.smul_mem _ _ h1)
  refine le_antisymm ?_ (Submodule.span_le.mpr (Set.range_subset_iff.mpr hmem))
  refine Submodule.span_le.mpr (Set.range_subset_iff.mpr fun i ↦ ?_)
  have h0 : coordPartial 0 X p ∈ Submodule.span ℝ (Set.range (tangentFrame X p)) :=
    Submodule.subset_span ⟨0, rfl⟩
  have h1 : coordPartial 1 X p ∈ Submodule.span ℝ (Set.range (tangentFrame X p)) :=
    Submodule.subset_span ⟨1, rfl⟩
  fin_cases i <;>
    [change coordPartial 0 (associateSpacelike X Xstar θ) p ∈ _;
     change coordPartial 1 (associateSpacelike X Xstar θ) p ∈ _]
  · rw [hu]; exact Submodule.add_mem _ (Submodule.smul_mem _ _ h0) (Submodule.smul_mem _ _ h1)
  · rw [hv]; exact Submodule.add_mem _ (Submodule.smul_mem _ _ h0) (Submodule.smul_mem _ _ h1)

/-- Isometry of `associateSpacelike` for conformal metrics (`g 0 0 = g 1 1` and `g 0 1 = 0`). -/
theorem associateSpacelike_firstFundForm {m : ℕ} (ε : Fin m → ℝ)
    {X Xstar : (Fin 2 → ℝ) → Fin m → ℝ} {p : Fin 2 → ℝ} (θ : ℝ)
    (hX : DifferentiableAt ℝ X p) (hXs : DifferentiableAt ℝ Xstar p)
    (hCR0 : coordPartial 0 Xstar p = coordPartial 1 X p)
    (hCR1 : coordPartial 1 Xstar p = -coordPartial 0 X p)
    (hdiag : firstFundForm ε X p 0 0 = firstFundForm ε X p 1 1)
    (horth : firstFundForm ε X p 0 1 = 0) :
    firstFundForm ε (associateSpacelike X Xstar θ) p = firstFundForm ε X p := by
  have hu := associateSpacelike_coordPartial_zero θ hX hXs hCR0
  have hv := associateSpacelike_coordPartial_one θ hX hXs hCR1
  have h11 : signedInner ε (coordPartial 1 X p) (coordPartial 1 X p) =
      signedInner ε (coordPartial 0 X p) (coordPartial 0 X p) := hdiag.symm
  have h01 : signedInner ε (coordPartial 0 X p) (coordPartial 1 X p) = 0 := horth
  have h10 : signedInner ε (coordPartial 1 X p) (coordPartial 0 X p) = 0 :=
    (signedInner_comm ε _ _).trans h01
  have hcs := Real.cos_sq_add_sin_sq θ
  ext i j; fin_cases i <;> fin_cases j <;> dsimp only [Fin.zero_eta, Fin.mk_one] <;>
    rw [firstFundForm_apply, firstFundForm_apply]
  · rw [hu]; simp only [signedInner_add_left, signedInner_add_right, signedInner_smul_left,
      signedInner_smul_right, h01, h10, h11]
    linear_combination hcs * signedInner ε (coordPartial 0 X p) (coordPartial 0 X p)
  · rw [hu, hv]; simp only [signedInner_add_left, signedInner_add_right, signedInner_smul_left,
      signedInner_smul_right, h01, h10, h11]; ring
  · rw [hv, hu]; simp only [signedInner_add_left, signedInner_add_right, signedInner_smul_left,
      signedInner_smul_right, h01, h10, h11]; ring
  · rw [hv]; simp only [signedInner_add_left, signedInner_add_right, signedInner_smul_left,
      signedInner_smul_right, h01, h10, h11]
    linear_combination hcs * signedInner ε (coordPartial 0 X p) (coordPartial 0 X p)

/-- Non-degeneracy is preserved by `associateSpacelike` at a conformal point. -/
theorem associateSpacelike_isNonDegenerateAt {m : ℕ} (ε : Fin m → ℝ)
    {X Xstar : (Fin 2 → ℝ) → Fin m → ℝ} {p : Fin 2 → ℝ} (θ : ℝ)
    (hX : DifferentiableAt ℝ X p) (hXs : DifferentiableAt ℝ Xstar p)
    (hCR0 : coordPartial 0 Xstar p = coordPartial 1 X p)
    (hCR1 : coordPartial 1 Xstar p = -coordPartial 0 X p)
    (hdiag : firstFundForm ε X p 0 0 = firstFundForm ε X p 1 1)
    (horth : firstFundForm ε X p 0 1 = 0) (hnd : IsNonDegenerateAt ε X p) :
    IsNonDegenerateAt ε (associateSpacelike X Xstar θ) p := by
  rw [isNonDegenerateAt_iff, associateSpacelike_firstFundForm ε θ hX hXs hCR0 hCR1 hdiag horth]
  exact hnd

/-- Unit normal / Gauss map invariance for `associateSpacelike`. -/
theorem associateSpacelike_isUnitNormalAt {m : ℕ} (ε : Fin m → ℝ)
    {X Xstar N : (Fin 2 → ℝ) → Fin m → ℝ} {p : Fin 2 → ℝ} (θ : ℝ)
    (hX : DifferentiableAt ℝ X p) (hXs : DifferentiableAt ℝ Xstar p)
    (hCR0 : coordPartial 0 Xstar p = coordPartial 1 X p)
    (hCR1 : coordPartial 1 Xstar p = -coordPartial 0 X p)
    (hN : IsUnitNormalAt ε X N p) :
    IsUnitNormalAt ε (associateSpacelike X Xstar θ) N p := by
  have hu := associateSpacelike_coordPartial_zero θ hX hXs hCR0
  have hv := associateSpacelike_coordPartial_one θ hX hXs hCR1
  refine ⟨hN.signedInner_sq_eq_one, fun i ↦ ?_⟩
  fin_cases i <;> dsimp only [Fin.zero_eta, Fin.mk_one] <;> [rw [hu]; rw [hv]] <;>
    rw [signedInner_add_left, signedInner_smul_left, signedInner_smul_left,
      hN.orthogonal 0, hN.orthogonal 1, mul_zero, mul_zero, add_zero]

private lemma diag2_inv (a b : ℝ) (ha : a ≠ 0) (hb : b ≠ 0) :
    (Matrix.of ![![a, 0], ![0, b]])⁻¹ = Matrix.of ![![a⁻¹, 0], ![0, b⁻¹]] := by
  refine Matrix.inv_eq_right_inv ?_
  ext i j; rw [Matrix.mul_apply, Fin.sum_univ_two]
  fin_cases i <;> fin_cases j <;> simp [mul_inv_cancel₀ ha, mul_inv_cancel₀ hb]

private lemma conformal_firstFundForm_inv {m : ℕ} {ε : Fin m → ℝ}
    {X : (Fin 2 → ℝ) → Fin m → ℝ} {p : Fin 2 → ℝ} {ρ : ℝ} (hρ : ρ ≠ 0)
    (hdiag : firstFundForm ε X p 0 0 = firstFundForm ε X p 1 1)
    (horth : firstFundForm ε X p 0 1 = 0) (hg00 : firstFundForm ε X p 0 0 = ρ ^ 2) :
    (firstFundForm ε X p)⁻¹ = Matrix.of ![![(ρ ^ 2)⁻¹, 0], ![0, (ρ ^ 2)⁻¹]] := by
  have hg : firstFundForm ε X p = Matrix.of ![![ρ ^ 2, 0], ![0, ρ ^ 2]] := by
    ext i j; fin_cases i <;> fin_cases j <;> simp only [Matrix.of_apply]
    · exact hg00
    · exact horth
    · exact (firstFundForm_comm ε X p 0 1).symm.trans horth
    · exact hdiag.symm.trans hg00
  rw [hg, diag2_inv (ρ ^ 2) (ρ ^ 2) (pow_ne_zero 2 hρ) (pow_ne_zero 2 hρ)]

private lemma conformal_shapeOp_eq {m : ℕ} {ε : Fin m → ℝ}
    {X N : (Fin 2 → ℝ) → Fin m → ℝ} {p : Fin 2 → ℝ} {ρ : ℝ} (hρ : ρ ≠ 0)
    (hdiag : firstFundForm ε X p 0 0 = firstFundForm ε X p 1 1)
    (horth : firstFundForm ε X p 0 1 = 0) (hg00 : firstFundForm ε X p 0 0 = ρ ^ 2) :
    shapeOp ε X N p = (ρ ^ 2)⁻¹ • secondFundForm ε X N p := by
  rw [shapeOp_def, conformal_firstFundForm_inv hρ hdiag horth hg00]
  ext i j; rw [Matrix.mul_apply, Fin.sum_univ_two]; fin_cases i <;> fin_cases j <;> simp

/-- Harmonicity of any `C²` conformal ZMC surface in a `3`-dimensional nondegenerate
pseudo-Euclidean space (`X_uu + X_vv = 0`). -/
theorem harmonic_of_conformal_spacelike_zmc {ε : Fin 3 → ℝ} (hε : IsCausalSignVec ε)
    {X N : (Fin 2 → ℝ) → Fin 3 → ℝ} {p : Fin 2 → ℝ} {ρ : ℝ} (hρ : ρ ≠ 0)
    (hX : ContDiffAt ℝ 2 X p)
    (hconf : ∀ᶠ q in nhds p, firstFundForm ε X q 0 0 = firstFundForm ε X q 1 1 ∧
      firstFundForm ε X q 0 1 = 0)
    (hg00 : firstFundForm ε X p 0 0 = ρ ^ 2)
    (hN : IsUnitNormalAt ε X N p) (hH : meanCurv ε X N p = 0) :
    secondPartial 0 0 X p + secondPartial 1 1 X p = 0 := by
  have hcomm := secondPartial_comm_of_contDiffAt hX 0 1
  have hρ2 : ρ ^ 2 ≠ 0 := pow_ne_zero 2 hρ
  have hd0 := fun i ↦ coordPartial_slice_differentiableAt hX i 0
  have hd1 := fun i ↦ coordPartial_slice_differentiableAt hX i 1
  have hdiag_ev : ∀ i : Fin 2, (fun t ↦ signedInner ε (coordPartial 0 X (Function.update p i t))
      (coordPartial 0 X (Function.update p i t)) -
      signedInner ε (coordPartial 1 X (Function.update p i t))
      (coordPartial 1 X (Function.update p i t))) =ᶠ[nhds (p i)] 0 := fun i ↦ by
    filter_upwards [(tendsto_update_nhds p i).eventually hconf] with t ht
    simpa [firstFundForm_apply, sub_eq_zero] using ht.1
  have horth_ev : ∀ i : Fin 2, (fun t ↦ signedInner ε (coordPartial 0 X (Function.update p i t))
      (coordPartial 1 X (Function.update p i t))) =ᶠ[nhds (p i)] 0 := fun i ↦ by
    filter_upwards [(tendsto_update_nhds p i).eventually hconf] with t ht; exact ht.2
  have hd_diag0 := ((hasDerivAt_signedInner ε (hd0 0).hasDerivAt (hd0 0).hasDerivAt).sub
    (hasDerivAt_signedInner ε (hd1 0).hasDerivAt (hd1 0).hasDerivAt)).unique
    ((hasDerivAt_const (p 0) (0 : ℝ)).congr_of_eventuallyEq (hdiag_ev 0))
  have hd_orth1 := (hasDerivAt_signedInner ε (hd0 1).hasDerivAt (hd1 1).hasDerivAt).unique
    ((hasDerivAt_const (p 1) (0 : ℝ)).congr_of_eventuallyEq (horth_ev 1))
  have hd_orth0 := (hasDerivAt_signedInner ε (hd0 0).hasDerivAt (hd1 0).hasDerivAt).unique
    ((hasDerivAt_const (p 0) (0 : ℝ)).congr_of_eventuallyEq (horth_ev 0))
  have hd_diag1 := ((hasDerivAt_signedInner ε (hd0 1).hasDerivAt (hd0 1).hasDerivAt).sub
    (hasDerivAt_signedInner ε (hd1 1).hasDerivAt (hd1 1).hasDerivAt)).unique
    ((hasDerivAt_const (p 1) (0 : ℝ)).congr_of_eventuallyEq (hdiag_ev 1))
  simp only [Function.update_eq_self, ← coordPartial_def, ← secondPartial_def]
    at hd_diag0 hd_orth1 hd_orth0 hd_diag1
  have hw0 : signedInner ε (secondPartial 0 0 X p + secondPartial 1 1 X p)
      (coordPartial 0 X p) = 0 := by
    rw [signedInner_add_left]
    rw [signedInner_comm ε (coordPartial 0 X p) (secondPartial 0 0 X p),
      signedInner_comm ε (coordPartial 1 X p) (secondPartial 0 1 X p), hcomm] at hd_diag0
    rw [signedInner_comm ε (coordPartial 0 X p) (secondPartial 1 1 X p)] at hd_orth1
    linear_combination (hd_diag0 + 2 * hd_orth1) / 2
  have hw1 : signedInner ε (secondPartial 0 0 X p + secondPartial 1 1 X p)
      (coordPartial 1 X p) = 0 := by
    rw [signedInner_add_left]
    rw [signedInner_comm ε (coordPartial 0 X p) (secondPartial 0 1 X p), hcomm] at hd_orth0
    rw [signedInner_comm ε (coordPartial 0 X p) (secondPartial 1 0 X p),
      signedInner_comm ε (coordPartial 1 X p) (secondPartial 1 1 X p)] at hd_diag1
    linear_combination hd_orth0 - hd_diag1 / 2
  have hconfp := hconf.self_of_nhds
  have hg11 : firstFundForm ε X p 1 1 = ρ ^ 2 := hconfp.1.symm.trans hg00
  have htr : (shapeOp ε X N p).trace = 0 := (meanCurv_eq_zero_iff (by decide) hN).mp hH
  have hwN : signedInner ε (secondPartial 0 0 X p + secondPartial 1 1 X p) (N p) = 0 := by
    rw [conformal_shapeOp_eq hρ hconfp.1 hconfp.2 hg00, Matrix.trace_smul, smul_eq_mul,
      Matrix.trace, Fin.sum_univ_two] at htr
    dsimp only [Matrix.diag_apply] at htr
    rw [secondFundForm_apply, secondFundForm_apply, ← signedInner_add_left] at htr
    exact (mul_eq_zero.mp htr).resolve_left (inv_ne_zero hρ2)
  set M : Matrix (Fin 3) (Fin 3) ℝ := Matrix.of ![coordPartial 0 X p, coordPartial 1 X p, N p]
  have hgram : M * Matrix.diagonal ε * Mᵀ =
      Matrix.diagonal ![ρ ^ 2, ρ ^ 2, signedInner ε (N p) (N p)] := by
    ext i j
    simp only [Matrix.mul_apply, Fin.sum_univ_three, Matrix.diagonal_apply, Matrix.transpose_apply,
      M, Matrix.of_apply]
    fin_cases i <;> fin_cases j <;> simp only [Fin.zero_eta, Fin.mk_one, Matrix.cons_val_zero,
      Matrix.cons_val_one, Matrix.cons_val_two, Matrix.vecHead, Matrix.vecTail, Function.comp_apply,
      Fin.succ_zero_eq_one, mul_zero, add_zero, zero_add, one_ne_zero, zero_ne_one, ↓reduceIte,
      Fin.reduceEq, Fin.reduceFinMk]
    · simpa [signedInner_apply, Fin.sum_univ_three, mul_comm, mul_left_comm, mul_assoc] using hg00
    · simpa [signedInner_apply, Fin.sum_univ_three, mul_comm, mul_left_comm, mul_assoc] using
        hconfp.2
    · simpa [signedInner_apply, Fin.sum_univ_three, mul_comm, mul_left_comm, mul_assoc] using
        hN.orthogonal 0
    · simpa [signedInner_apply, Fin.sum_univ_three, mul_comm, mul_left_comm, mul_assoc] using
        (signedInner_comm ε _ _).trans hconfp.2
    · simpa [signedInner_apply, Fin.sum_univ_three, mul_comm, mul_left_comm, mul_assoc] using hg11
    · simpa [signedInner_apply, Fin.sum_univ_three, mul_comm, mul_left_comm, mul_assoc] using
        hN.orthogonal 1
    · simpa [signedInner_apply, Fin.sum_univ_three, mul_comm, mul_left_comm, mul_assoc] using
        (signedInner_comm ε _ _).trans (hN.orthogonal 0)
    · simpa [signedInner_apply, Fin.sum_univ_three, mul_comm, mul_left_comm, mul_assoc] using
        (signedInner_comm ε _ _).trans (hN.orthogonal 1)
    · rw [signedInner_apply, Fin.sum_univ_three]; ring
  have hMdet : M.det ≠ 0 := by
    intro h0; have hdet := congrArg Matrix.det hgram
    rw [Matrix.det_mul, Matrix.det_mul, Matrix.det_transpose, h0, zero_mul, zero_mul,
      Matrix.det_diagonal, Fin.prod_univ_three] at hdet
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two] at hdet
    exact absurd hdet.symm (mul_ne_zero (mul_ne_zero hρ2 hρ2) hN.signedInner_self_ne_zero)
  let w := secondPartial 0 0 X p + secondPartial 1 1 X p
  have hmul : Matrix.mulVec M (fun j ↦ ε j * w j) = 0 := by
    ext i; rw [Matrix.mulVec, dotProduct, Fin.sum_univ_three]; fin_cases i <;>
      [simpa [w, M, signedInner_apply, Fin.sum_univ_three, mul_comm, mul_left_comm, mul_assoc]
        using hw0;
       simpa [w, M, signedInner_apply, Fin.sum_univ_three, mul_comm, mul_left_comm, mul_assoc]
        using hw1;
       simpa [w, M, signedInner_apply, Fin.sum_univ_three, mul_comm, mul_left_comm, mul_assoc]
        using hwN]
  have hw_eps : (fun j ↦ ε j * w j) = 0 := Matrix.eq_zero_of_mulVec_eq_zero hMdet hmul
  ext j; simp only [Pi.zero_apply]
  have hj := congrFun hw_eps j; simp only [Pi.zero_apply] at hj
  have hεj := hε.mul_self j; linear_combination ε j * hj - w j * hεj

private lemma conformal_secondFundForm_traceless {m : ℕ} {ε : Fin m → ℝ}
    {X N : (Fin 2 → ℝ) → Fin m → ℝ} {p : Fin 2 → ℝ} {ρ : ℝ} (hρ : ρ ≠ 0)
    (hdiag : firstFundForm ε X p 0 0 = firstFundForm ε X p 1 1)
    (horth : firstFundForm ε X p 0 1 = 0) (hg00 : firstFundForm ε X p 0 0 = ρ ^ 2)
    (hN : IsUnitNormalAt ε X N p) (hH : meanCurv ε X N p = 0) :
    secondFundForm ε X N p 0 0 + secondFundForm ε X N p 1 1 = 0 := by
  have htr : (shapeOp ε X N p).trace = 0 := (meanCurv_eq_zero_iff (by decide) hN).mp hH
  rw [conformal_shapeOp_eq hρ hdiag horth hg00, Matrix.trace_smul, smul_eq_mul,
    Matrix.trace, Fin.sum_univ_two] at htr
  dsimp only [Matrix.diag_apply] at htr
  exact (mul_eq_zero.mp htr).resolve_left (inv_ne_zero (pow_ne_zero 2 hρ))

private lemma conformal_shapeOp_symm_traceless {m : ℕ} {ε : Fin m → ℝ}
    {X N : (Fin 2 → ℝ) → Fin m → ℝ} {p : Fin 2 → ℝ} {ρ : ℝ} (hρ : ρ ≠ 0)
    (hX : ContDiffAt ℝ 2 X p)
    (hdiag : firstFundForm ε X p 0 0 = firstFundForm ε X p 1 1)
    (horth : firstFundForm ε X p 0 1 = 0) (hg00 : firstFundForm ε X p 0 0 = ρ ^ 2)
    (hN : IsUnitNormalAt ε X N p) (hH : meanCurv ε X N p = 0) :
    shapeOp ε X N p 0 1 = shapeOp ε X N p 1 0 ∧
      shapeOp ε X N p 0 0 + shapeOp ε X N p 1 1 = 0 := by
  refine ⟨?_, ?_⟩
  · rw [conformal_shapeOp_eq hρ hdiag horth hg00]
    simp only [Matrix.smul_apply, smul_eq_mul, secondFundForm_apply,
      secondPartial_comm_of_contDiffAt hX 0 1]
  · simpa [Matrix.trace, Matrix.diag, Fin.sum_univ_two] using
      (meanCurv_eq_zero_iff (by decide) hN).mp hH

/-- Exact second fundamental form transformation for `associateSpacelike`:
`h^θ = R(-θ) * h = R(-θ/2) * h * R(θ/2)`. -/
theorem associateSpacelike_secondFundForm {m : ℕ} (ε : Fin m → ℝ)
    {X Xstar N : (Fin 2 → ℝ) → Fin m → ℝ} {p : Fin 2 → ℝ} (θ : ℝ) {ρ : ℝ} (hρ : ρ ≠ 0)
    (hX : ContDiffAt ℝ 2 X p) (hXs : ContDiffAt ℝ 2 Xstar p)
    (hCR_nhds : ∀ᶠ q in nhds p, coordPartial 0 Xstar q = coordPartial 1 X q ∧
      coordPartial 1 Xstar q = -coordPartial 0 X q)
    (hdiag : firstFundForm ε X p 0 0 = firstFundForm ε X p 1 1)
    (horth : firstFundForm ε X p 0 1 = 0) (hg00 : firstFundForm ε X p 0 0 = ρ ^ 2)
    (hN : IsUnitNormalAt ε X N p) (hH : meanCurv ε X N p = 0) :
    secondFundForm ε (associateSpacelike X Xstar θ) N p =
      rotMatrix (-θ) * secondFundForm ε X N p ∧
    secondFundForm ε (associateSpacelike X Xstar θ) N p =
      rotMatrix (-θ / 2) * secondFundForm ε X N p * rotMatrix (θ / 2) := by
  have hcomm := secondPartial_comm_of_contDiffAt hX 0 1
  have htr := conformal_secondFundForm_traceless hρ hdiag horth hg00 hN hH
  have hs00 : secondPartial 0 0 Xstar p = secondPartial 0 1 X p := by
    rw [secondPartial_def, coordPartial_congr_of_nhds (hCR_nhds.mono fun _ h ↦ h.1),
      ← secondPartial_def]
  have hs01 : secondPartial 0 1 Xstar p = -secondPartial 0 0 X p := by
    rw [secondPartial_def, coordPartial_congr_of_nhds (hCR_nhds.mono fun _ h ↦ h.2),
      coordPartial_neg, ← secondPartial_def]
  have hs10 : secondPartial 1 0 Xstar p = secondPartial 1 1 X p := by
    rw [secondPartial_def, coordPartial_congr_of_nhds (hCR_nhds.mono fun _ h ↦ h.1),
      ← secondPartial_def]
  have hs11 : secondPartial 1 1 Xstar p = -secondPartial 1 0 X p := by
    rw [secondPartial_def, coordPartial_congr_of_nhds (hCR_nhds.mono fun _ h ↦ h.2),
      coordPartial_neg, ← secondPartial_def]
  have h10 : secondFundForm ε X N p 1 0 = secondFundForm ε X N p 0 1 := by
    rw [secondFundForm_apply, secondFundForm_apply, hcomm]
  have h11 : secondFundForm ε X N p 1 1 = -secondFundForm ε X N p 0 0 :=
    eq_neg_of_add_eq_zero_right htr
  have h1 : secondFundForm ε (associateSpacelike X Xstar θ) N p =
      rotMatrix (-θ) * secondFundForm ε X N p := by
    change secondFundForm ε (fun q ↦ Real.cos θ • X q + Real.sin θ • Xstar q) N p = _
    ext i j
    rw [secondFundForm_apply, secondPartial_add_const_smul (Real.cos θ) (Real.sin θ) i j hX hXs,
      signedInner_add_left, signedInner_smul_left, signedInner_smul_left,
      Matrix.mul_apply, Fin.sum_univ_two]
    fin_cases i <;> fin_cases j <;>
      simp only [Fin.zero_eta, Fin.mk_one, hs00, hs01, hs10, hs11, signedInner_neg_left,
        rotMatrix_00, rotMatrix_01, rotMatrix_10, rotMatrix_11, Real.cos_neg, Real.sin_neg]
    · rw [← secondFundForm_apply, ← secondFundForm_apply, h10]; ring
    · rw [← secondFundForm_apply, ← secondFundForm_apply, h11]; ring
    · rw [← secondFundForm_apply, ← secondFundForm_apply, h10, h11]; ring
    · rw [← secondFundForm_apply, ← secondFundForm_apply, h10]; ring
  exact ⟨h1, h1.trans (rotMatrix_conj_traceless h10.symm htr θ)⟩

/-- Exact shape operator relation for `associateSpacelike` in coordinates `{∂_u X^θ, ∂_v X^θ}`
(correcting `\eqref{ara}`): `A^θ_coord = R(-θ/2) A R(θ/2) = R(-θ) A`. -/
theorem associateSpacelike_shapeOp {m : ℕ} (ε : Fin m → ℝ)
    {X Xstar N : (Fin 2 → ℝ) → Fin m → ℝ} {p : Fin 2 → ℝ} (θ : ℝ) {ρ : ℝ} (hρ : ρ ≠ 0)
    (hX : ContDiffAt ℝ 2 X p) (hXs : ContDiffAt ℝ 2 Xstar p)
    (hCR_nhds : ∀ᶠ q in nhds p, coordPartial 0 Xstar q = coordPartial 1 X q ∧
      coordPartial 1 Xstar q = -coordPartial 0 X q)
    (hdiag : firstFundForm ε X p 0 0 = firstFundForm ε X p 1 1)
    (horth : firstFundForm ε X p 0 1 = 0) (hg00 : firstFundForm ε X p 0 0 = ρ ^ 2)
    (hN : IsUnitNormalAt ε X N p) (hH : meanCurv ε X N p = 0) :
    shapeOp ε (associateSpacelike X Xstar θ) N p =
      rotMatrix (-θ) * shapeOp ε X N p ∧
    shapeOp ε (associateSpacelike X Xstar θ) N p =
      rotMatrix (-θ / 2) * shapeOp ε X N p * rotMatrix (θ / 2) := by
  have hCRp := hCR_nhds.self_of_nhds
  have hgθ := associateSpacelike_firstFundForm ε θ (hX.differentiableAt (by simp))
    (hXs.differentiableAt (by simp)) hCRp.1 hCRp.2 hdiag horth
  obtain ⟨hh1, _⟩ := associateSpacelike_secondFundForm ε θ hρ hX hXs hCR_nhds hdiag horth hg00 hN hH
  have hs1 : shapeOp ε (associateSpacelike X Xstar θ) N p =
      rotMatrix (-θ) * shapeOp ε X N p := by
    rw [shapeOp_def, hgθ, conformal_firstFundForm_inv hρ hdiag horth hg00, hh1]
    rw [conformal_shapeOp_eq hρ hdiag horth hg00, Matrix.mul_smul]
    ext i j; rw [Matrix.mul_apply, Fin.sum_univ_two]; fin_cases i <;> fin_cases j <;>
      simp [Matrix.mul_apply, Fin.sum_univ_two]
  obtain ⟨hsym, htr⟩ := conformal_shapeOp_symm_traceless hρ hX hdiag horth hg00 hN hH
  exact ⟨hs1, hs1.trans (rotMatrix_conj_traceless hsym htr θ)⟩

/-- Exact tangent-plane Weingarten relation in the shared `{X_u, X_v}` frame:
`R(θ) * shapeOp X^θ * R(-θ) = R(θ/2) * shapeOp X * R(-θ/2)`. -/
theorem associateSpacelike_tangentShapeOp {m : ℕ} (ε : Fin m → ℝ)
    {X Xstar N : (Fin 2 → ℝ) → Fin m → ℝ} {p : Fin 2 → ℝ} (θ : ℝ) {ρ : ℝ} (hρ : ρ ≠ 0)
    (hX : ContDiffAt ℝ 2 X p) (hXs : ContDiffAt ℝ 2 Xstar p)
    (hCR_nhds : ∀ᶠ q in nhds p, coordPartial 0 Xstar q = coordPartial 1 X q ∧
      coordPartial 1 Xstar q = -coordPartial 0 X q)
    (hdiag : firstFundForm ε X p 0 0 = firstFundForm ε X p 1 1)
    (horth : firstFundForm ε X p 0 1 = 0) (hg00 : firstFundForm ε X p 0 0 = ρ ^ 2)
    (hN : IsUnitNormalAt ε X N p) (hH : meanCurv ε X N p = 0) :
    rotMatrix θ * shapeOp ε (associateSpacelike X Xstar θ) N p * rotMatrix (-θ) =
      rotMatrix (θ / 2) * shapeOp ε X N p * rotMatrix (-θ / 2) := by
  obtain ⟨hs1, _⟩ := associateSpacelike_shapeOp ε θ hρ hX hXs hCR_nhds hdiag horth hg00 hN hH
  obtain ⟨hsym, htr⟩ := conformal_shapeOp_symm_traceless hρ hX hdiag horth hg00 hN hH
  rw [hs1]; exact rotMatrix_tangent_conj_traceless hsym htr θ

/-- Preservation of zero mean curvature for `associateSpacelike`. -/
theorem associateSpacelike_meanCurv_eq_zero {m : ℕ} (ε : Fin m → ℝ)
    {X Xstar N : (Fin 2 → ℝ) → Fin m → ℝ} {p : Fin 2 → ℝ} (θ : ℝ) {ρ : ℝ} (hρ : ρ ≠ 0)
    (hX : ContDiffAt ℝ 2 X p) (hXs : ContDiffAt ℝ 2 Xstar p)
    (hCR_nhds : ∀ᶠ q in nhds p, coordPartial 0 Xstar q = coordPartial 1 X q ∧
      coordPartial 1 Xstar q = -coordPartial 0 X q)
    (hdiag : firstFundForm ε X p 0 0 = firstFundForm ε X p 1 1)
    (horth : firstFundForm ε X p 0 1 = 0) (hg00 : firstFundForm ε X p 0 0 = ρ ^ 2)
    (hN : IsUnitNormalAt ε X N p) (hH : meanCurv ε X N p = 0) :
    meanCurv ε (associateSpacelike X Xstar θ) N p = 0 := by
  have hCRp := hCR_nhds.self_of_nhds
  have hNθ := associateSpacelike_isUnitNormalAt ε θ (hX.differentiableAt (by simp))
    (hXs.differentiableAt (by simp)) hCRp.1 hCRp.2 hN
  obtain ⟨hs1, _⟩ := associateSpacelike_shapeOp ε θ hρ hX hXs hCR_nhds hdiag horth hg00 hN hH
  obtain ⟨hsym, htr⟩ := conformal_shapeOp_symm_traceless hρ hX hdiag horth hg00 hN hH
  rw [meanCurv_eq_zero_iff (by decide) hNθ, hs1, Matrix.trace, Fin.sum_univ_two]
  dsimp only [Matrix.diag_apply]
  rw [Matrix.mul_apply, Fin.sum_univ_two, Matrix.mul_apply, Fin.sum_univ_two]
  have hA11 : shapeOp ε X N p 1 1 = -shapeOp ε X N p 0 0 := eq_neg_of_add_eq_zero_right htr
  simp only [rotMatrix_00, rotMatrix_01, rotMatrix_10, rotMatrix_11, Real.cos_neg, Real.sin_neg,
    hsym, hA11]; ring

end SpacelikeAssociate

/-! ### 3. Harmonic Conjugate Existence on Rectangles and Twist Shift -/

section RectangularConjugateAndTwist

private lemma hasFDerivAt_integral_tail {m : ℕ} {I J : Set ℝ} (hI : IsOpenInterval I)
    (hJ : IsOpenInterval J) {F : ℝ → ℝ → Fin m → ℝ}
    (hF : ContinuousOn F.uncurry (I ×ˢ J)) {p : Fin 2 → ℝ} (hp : p ∈ rectDomain I J) :
    HasFDerivAt (fun q : Fin 2 → ℝ ↦ ∫ t in (p 1)..(q 1), F (q 0) t)
      ((ContinuousLinearMap.proj (R := ℝ) (1 : Fin 2)).smulRight (F (p 0) (p 1))) p := by
  have hU : IsOpen (rectDomain I J) := isOpen_rectDomain hI.isOpen hJ.isOpen
  have hF_at : ContinuousAt F.uncurry (p 0, p 1) :=
    hF.continuousAt ((hI.isOpen.prod hJ.isOpen).mem_nhds ⟨hp.1, hp.2⟩)
  rw [hasFDerivAt_iff_isLittleO_nhds_zero]
  rw [Asymptotics.isLittleO_iff]
  intro c hc
  obtain ⟨δ, hδpos, hδ⟩ := Metric.continuousAt_iff.mp hF_at c hc
  have hmem : {h : Fin 2 → ℝ | p + h ∈ rectDomain I J ∧ ‖h‖ < δ} ∈ nhds (0 : Fin 2 → ℝ) := by
    have hcont : Continuous (fun h : Fin 2 → ℝ ↦ p + h) := continuous_const.add continuous_id
    have h0 : p + (0 : Fin 2 → ℝ) ∈ rectDomain I J := by simpa using hp
    refine Filter.mem_of_superset
      (Filter.inter_mem ((hU.preimage hcont).mem_nhds h0) (Metric.ball_mem_nhds 0 hδpos)) ?_
    rintro h ⟨h1, h2⟩
    exact ⟨h1, by simpa [Metric.mem_ball, dist_zero_right] using h2⟩
  filter_upwards [hmem] with h ⟨hph, hhδ⟩
  have hq0 : (p + h) 0 ∈ I := hph.1
  have hq1 : (p + h) 1 ∈ J := hph.2
  have hsub : Set.uIcc (p 1) ((p + h) 1) ⊆ J := hJ.ordConnected.uIcc_subset hp.2 hq1
  have hint : IntervalIntegrable (fun t ↦ F ((p + h) 0) t) MeasureTheory.volume
      (p 1) ((p + h) 1) := by
    refine ContinuousOn.intervalIntegrable ?_
    exact hF.comp (continuous_const.prodMk continuous_id).continuousOn fun t ht ↦ ⟨hq0, hsub ht⟩
  have hzero : (∫ t in (p 1)..(p 1), F (p 0) t) = 0 := intervalIntegral.integral_same
  have hconst : ((ContinuousLinearMap.proj (R := ℝ) (1 : Fin 2)).smulRight (F (p 0) (p 1))) h =
      ∫ _ in (p 1)..((p + h) 1), F (p 0) (p 1) := by
    rw [intervalIntegral.integral_const]
    simp [Pi.add_apply]
  rw [hzero, sub_zero, hconst, ← intervalIntegral.integral_sub hint intervalIntegrable_const]
  have hbound : ∀ t ∈ Set.uIoc (p 1) ((p + h) 1), ‖F ((p + h) 0) t - F (p 0) (p 1)‖ ≤ c := by
    intro t ht
    have ht_icc : t ∈ Set.uIcc (p 1) ((p + h) 1) := Set.uIoc_subset_uIcc ht
    have hd0 : dist ((p + h) 0) (p 0) < δ := by
      rw [Real.dist_eq, Pi.add_apply, add_sub_cancel_left]
      exact lt_of_le_of_lt (norm_le_pi_norm h 0) hhδ
    have hd1 : dist t (p 1) < δ := by
      have hle : |t - p 1| ≤ |(p + h) 1 - p 1| := by
        rcases le_total (p 1) ((p + h) 1) with h1 | h1
        · rw [Set.uIcc_of_le h1] at ht_icc
          rw [abs_of_nonneg (sub_nonneg.mpr ht_icc.1), abs_of_nonneg (sub_nonneg.mpr h1)]
          linarith [ht_icc.2]
        · rw [Set.uIcc_of_ge h1] at ht_icc
          rw [abs_of_nonpos (sub_nonpos.mpr ht_icc.2), abs_of_nonpos (sub_nonpos.mpr h1)]
          linarith [ht_icc.1]
      rw [Real.dist_eq]
      calc |t - p 1| ≤ |(p + h) 1 - p 1| := hle
        _ = ‖h 1‖ := by simp [Pi.add_apply, Real.norm_eq_abs]
        _ ≤ ‖h‖ := norm_le_pi_norm h 1
        _ < δ := hhδ
    have hdist : dist (((p + h) 0), t) (p 0, p 1) < δ := max_lt hd0 hd1
    exact (hδ hdist).le
  calc ‖∫ t in (p 1)..((p + h) 1), (F ((p + h) 0) t - F (p 0) (p 1))‖
      ≤ c * |(p + h) 1 - p 1| := intervalIntegral.norm_integral_le_of_norm_le_const hbound
    _ = c * ‖h 1‖ := by simp [Pi.add_apply, Real.norm_eq_abs]
    _ ≤ c * ‖h‖ := mul_le_mul_of_nonneg_left (norm_le_pi_norm h 1) hc.le

/-- Existence of a `C³` harmonic conjugate on a rectangular domain `I × J`: if `X` is `C³` on
`rectDomain I J` and satisfies `X_uu + X_vv = 0`, then there exists a `C³` map `Xstar` on
`rectDomain I J` satisfying the Cauchy–Riemann equations `∂_0 Xstar = ∂_1 X` and
`∂_1 Xstar = -∂_0 X`. -/
theorem exists_conjugate_on_rectDomain {m : ℕ} {X : (Fin 2 → ℝ) → Fin m → ℝ} {I J : Set ℝ}
    (hI : IsOpenInterval I) (hJ : IsOpenInterval J)
    (hX : ContDiffOn ℝ 3 X (rectDomain I J))
    (hharm : ∀ p ∈ rectDomain I J, secondPartial 0 0 X p + secondPartial 1 1 X p = 0) :
    ∃ Xstar : (Fin 2 → ℝ) → Fin m → ℝ,
      ContDiffOn ℝ 3 Xstar (rectDomain I J) ∧
        ∀ p ∈ rectDomain I J,
          coordPartial 0 Xstar p = coordPartial 1 X p ∧
            coordPartial 1 Xstar p = -coordPartial 0 X p := by
  obtain ⟨u₀, hu₀⟩ := hI.nonempty
  obtain ⟨v₀, hv₀⟩ := hJ.nonempty
  set U := rectDomain I J
  have hU : IsOpen U := isOpen_rectDomain hI.isOpen hJ.isOpen
  have hX0 : ContDiffOn ℝ 2 (coordPartial 0 X) U := coordPartial_contDiffOn_open hU (n := 2) hX 0
  have hX1 : ContDiffOn ℝ 2 (coordPartial 1 X) U := coordPartial_contDiffOn_open hU (n := 2) hX 1
  have hX11 : ContDiffOn ℝ 1 (secondPartial 1 1 X) U :=
    coordPartial_contDiffOn_open hU (n := 1) hX1 1
  set F : ℝ → ℝ → Fin m → ℝ := fun u t ↦ coordPartial 0 X (uvVec u t)
  have hF_cd : ContDiffOn ℝ 2 F.uncurry (I ×ˢ J) :=
    hX0.comp contDiff_uvVec.contDiffOn fun q hq ↦ ⟨hq.1, hq.2⟩
  have hF_cd1 : ContDiffOn ℝ 1 F.uncurry (I ×ˢ J) := hF_cd.of_le (by decide)
  set Xstar : (Fin 2 → ℝ) → Fin m → ℝ := fun p ↦
    (∫ s in u₀..(p 0), coordPartial 1 X (uvVec s v₀)) -
      (∫ t in v₀..(p 1), F (p 0) t)
  set L : (Fin 2 → ℝ) → (Fin 2 → ℝ) →L[ℝ] Fin m → ℝ := fun p ↦
    (ContinuousLinearMap.proj (R := ℝ) (0 : Fin 2)).smulRight (coordPartial 1 X p) -
      (ContinuousLinearMap.proj (R := ℝ) (1 : Fin 2)).smulRight (coordPartial 0 X p)
  have hfd : ∀ p ∈ U, HasFDerivAt Xstar (L p) p := by
    intro p hp
    have hT1 : HasFDerivAt (fun q : Fin 2 → ℝ ↦ ∫ s in u₀..(q 0), coordPartial 1 X (uvVec s v₀))
        ((ContinuousLinearMap.proj (R := ℝ) (0 : Fin 2)).smulRight
          (coordPartial 1 X (uvVec (p 0) v₀))) p := by
      have hg1_cont : ContinuousOn (fun s ↦ coordPartial 1 X (uvVec s v₀)) I :=
        hX1.continuousOn.comp (contDiff_uvVec_left (n := 1) v₀).continuous.continuousOn
          fun s hs ↦ ⟨hs, hv₀⟩
      have hint1 : IntervalIntegrable (fun s ↦ coordPartial 1 X (uvVec s v₀))
          MeasureTheory.volume u₀ (p 0) :=
        (hg1_cont.mono (hI.ordConnected.uIcc_subset hu₀ hp.1)).intervalIntegrable
      have hmeas1 :=
        hg1_cont.stronglyMeasurableAtFilter (μ := MeasureTheory.volume) hI.isOpen (p 0) hp.1
      have hcat1 : ContinuousAt (fun s ↦ coordPartial 1 X (uvVec s v₀)) (p 0) :=
        hg1_cont.continuousAt (hI.isOpen.mem_nhds hp.1)
      have hd1 := intervalIntegral.integral_hasDerivAt_right hint1 hmeas1 hcat1
      have hcomp := hd1.hasFDerivAt.comp p
        (ContinuousLinearMap.proj (R := ℝ) (0 : Fin 2)).hasFDerivAt
      exact hcomp.congr_fderiv (by ext w k; simp)
    have hT2 : HasFDerivAt (fun q : Fin 2 → ℝ ↦ ∫ t in v₀..(p 1), F (q 0) t)
        ((ContinuousLinearMap.proj (R := ℝ) (0 : Fin 2)).smulRight
          (-(coordPartial 1 X p - coordPartial 1 X (uvVec (p 0) v₀)))) p := by
      have hsubJ : Set.uIcc v₀ (p 1) ⊆ J := hJ.ordConnected.uIcc_subset hv₀ hp.2
      have hF_sub : ContDiffOn ℝ 1 F.uncurry (I ×ˢ Set.uIcc v₀ (p 1)) :=
        hF_cd1.mono (Set.prod_mono_right hsubJ)
      have hparam := intervalIntegral.hasFDerivAt_integral_of_contDiffOn (μ := MeasureTheory.volume)
        (hI.isOpen.mem_nhds hp.1) hF_sub
      have hfderiv_eq : ∀ t ∈ Set.uIcc v₀ (p 1),
          fderiv ℝ (fun y ↦ F y t) (p 0) =
            ContinuousLinearMap.smulRightL ℝ ℝ (Fin m → ℝ) (1 : ℝ →L[ℝ] ℝ)
              (secondPartial 0 0 X (uvVec (p 0) t)) := by
        intro t ht
        have hmem : uvVec (p 0) t ∈ U := ⟨hp.1, hsubJ ht⟩
        have hdiff0 : DifferentiableAt ℝ (coordPartial 0 X) (uvVec (p 0) t) :=
          (hX0.contDiffAt (hU.mem_nhds hmem)).differentiableAt (by simp)
        have hsl := differentiableAt_slice hdiff0 0
        have hhd : HasDerivAt (fun y ↦ F y t) (secondPartial 0 0 X (uvVec (p 0) t)) (p 0) := by
          have h1 : HasDerivAt (fun y ↦ coordPartial 0 X (Function.update (uvVec (p 0) t) 0 y))
              (secondPartial 0 0 X (uvVec (p 0) t)) (p 0) := by
            simpa [secondPartial_def, coordPartial_def, uvVec_zero] using hsl.hasDerivAt
          simpa [F, update_uvVec_zero] using h1
        rw [hhd.hasFDerivAt.fderiv]; rfl
      have hhint : IntervalIntegrable (fun t ↦ secondPartial 0 0 X (uvVec (p 0) t))
          MeasureTheory.volume v₀ (p 1) := by
        refine ContinuousOn.intervalIntegrable ?_
        have hX00 : ContDiffOn ℝ 1 (secondPartial 0 0 X) U :=
          coordPartial_contDiffOn_open hU (n := 1) hX0 0
        exact hX00.continuousOn.comp (contDiff_uvVec_right (n := 1) (p 0)).continuous.continuousOn
          fun t ht ↦ ⟨hp.1, hsubJ ht⟩
      have hcomm_int : (∫ t in v₀..(p 1), fderiv ℝ (fun y ↦ F y t) (p 0)) =
          ContinuousLinearMap.smulRightL ℝ ℝ (Fin m → ℝ) (1 : ℝ →L[ℝ] ℝ)
            (∫ t in v₀..(p 1), secondPartial 0 0 X (uvVec (p 0) t)) := by
        rw [intervalIntegral.integral_congr hfderiv_eq]
        exact (ContinuousLinearMap.smulRightL ℝ ℝ (Fin m → ℝ)
          (1 : ℝ →L[ℝ] ℝ)).intervalIntegral_comp_comm hhint
      have hint_val : (∫ t in v₀..(p 1), secondPartial 0 0 X (uvVec (p 0) t)) =
          -(coordPartial 1 X p - coordPartial 1 X (uvVec (p 0) v₀)) := by
        have hneg : ∀ t ∈ Set.uIcc v₀ (p 1),
            secondPartial 0 0 X (uvVec (p 0) t) = -secondPartial 1 1 X (uvVec (p 0) t) := by
          intro t ht
          exact eq_neg_of_add_eq_zero_left (hharm (uvVec (p 0) t) ⟨hp.1, hsubJ ht⟩)
        rw [intervalIntegral.integral_congr hneg, intervalIntegral.integral_neg]
        congr 1
        have hderiv1 : ∀ t ∈ Set.uIcc v₀ (p 1),
            HasDerivAt (fun y ↦ coordPartial 1 X (uvVec (p 0) y))
              (secondPartial 1 1 X (uvVec (p 0) t)) t := by
          intro t ht
          have hmem : uvVec (p 0) t ∈ U := ⟨hp.1, hsubJ ht⟩
          have hdiff1 : DifferentiableAt ℝ (coordPartial 1 X) (uvVec (p 0) t) :=
            (hX1.contDiffAt (hU.mem_nhds hmem)).differentiableAt (by simp)
          have h1 : HasDerivAt (fun y ↦ coordPartial 1 X (Function.update (uvVec (p 0) t) 1 y))
              (secondPartial 1 1 X (uvVec (p 0) t)) t := by
            simpa [secondPartial_def, coordPartial_def, uvVec_one] using
              (differentiableAt_slice hdiff1 1).hasDerivAt
          simpa [update_uvVec_one] using h1
        have hint11 : IntervalIntegrable (fun t ↦ secondPartial 1 1 X (uvVec (p 0) t))
            MeasureTheory.volume v₀ (p 1) :=
          (hX11.continuousOn.comp (contDiff_uvVec_right (n := 1) (p 0)).continuous.continuousOn
            fun t ht ↦ ⟨hp.1, hsubJ ht⟩).intervalIntegrable
        simpa [uvVec_eq] using intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv1 hint11
      rw [hcomm_int, hint_val] at hparam
      have hcomp := hparam.comp p (ContinuousLinearMap.proj (R := ℝ) (0 : Fin 2)).hasFDerivAt
      exact hcomp.congr_fderiv (by ext w k; simp)
    have hT3 : HasFDerivAt (fun q : Fin 2 → ℝ ↦ ∫ t in (p 1)..(q 1), F (q 0) t)
        ((ContinuousLinearMap.proj (R := ℝ) (1 : Fin 2)).smulRight (coordPartial 0 X p)) p := by
      simpa [F, uvVec_eq] using hasFDerivAt_integral_tail hI hJ hF_cd.continuousOn hp
    have hev : Xstar =ᶠ[nhds p] fun q ↦
        (∫ s in u₀..(q 0), coordPartial 1 X (uvVec s v₀)) -
          ((∫ t in v₀..(p 1), F (q 0) t) + (∫ t in (p 1)..(q 1), F (q 0) t)) := by
      filter_upwards [hU.mem_nhds hp] with q hq
      dsimp only [Xstar]
      have ha : IntervalIntegrable (fun t ↦ F (q 0) t) MeasureTheory.volume v₀ (p 1) :=
        (hF_cd.continuousOn.comp (continuous_const.prodMk continuous_id).continuousOn
          fun t ht ↦ ⟨hq.1, hJ.ordConnected.uIcc_subset hv₀ hp.2 ht⟩).intervalIntegrable
      have hb : IntervalIntegrable (fun t ↦ F (q 0) t) MeasureTheory.volume (p 1) (q 1) :=
        (hF_cd.continuousOn.comp (continuous_const.prodMk continuous_id).continuousOn
          fun t ht ↦ ⟨hq.1, hJ.ordConnected.uIcc_subset hp.2 hq.2 ht⟩).intervalIntegrable
      rw [intervalIntegral.integral_add_adjacent_intervals ha hb]
    refine ((hT1.sub (hT2.add hT3)).congr_of_eventuallyEq hev).congr_fderiv ?_
    ext w k
    simp only [L, sub_apply, add_apply, ContinuousLinearMap.smulRight_apply,
      ContinuousLinearMap.proj_apply, Pi.sub_apply, Pi.add_apply, Pi.neg_apply,
      Pi.smul_apply, smul_eq_mul]
    ring
  have hCR : ∀ p ∈ U, coordPartial 0 Xstar p = coordPartial 1 X p ∧
      coordPartial 1 Xstar p = -coordPartial 0 X p := by
    intro p hp
    have hdiff := (hfd p hp).differentiableAt
    constructor
    · rw [coordPartial_eq_fderiv hdiff 0, (hfd p hp).fderiv]
      ext k; simp [L]
    · rw [coordPartial_eq_fderiv hdiff 1, (hfd p hp).fderiv]
      ext k; simp [L]
  have hcd3 : ContDiffOn ℝ 3 Xstar U := by
    rw [show (3 : WithTop ℕ∞) = (2 : ℕ∞) + 1 by decide,
      contDiffOn_succ_iff_fderivWithin hU.uniqueDiffOn]
    refine ⟨fun p hp ↦ (hfd p hp).differentiableAt.differentiableWithinAt, by simp, ?_⟩
    have hL_cd : ContDiffOn ℝ 2 L U := by
      have h0 : ContDiffOn ℝ 2 (fun p ↦
          (ContinuousLinearMap.smulRightL ℝ (Fin 2 → ℝ) (Fin m → ℝ)
            (ContinuousLinearMap.proj (R := ℝ) (0 : Fin 2))) (coordPartial 1 X p)) U :=
        (ContinuousLinearMap.smulRightL ℝ (Fin 2 → ℝ) (Fin m → ℝ)
          (ContinuousLinearMap.proj (R := ℝ) (0 : Fin 2))).contDiff.comp_contDiffOn hX1
      have h1 : ContDiffOn ℝ 2 (fun p ↦
          (ContinuousLinearMap.smulRightL ℝ (Fin 2 → ℝ) (Fin m → ℝ)
            (ContinuousLinearMap.proj (R := ℝ) (1 : Fin 2))) (coordPartial 0 X p)) U :=
        (ContinuousLinearMap.smulRightL ℝ (Fin 2 → ℝ) (Fin m → ℝ)
          (ContinuousLinearMap.proj (R := ℝ) (1 : Fin 2))).contDiff.comp_contDiffOn hX0
      exact h0.sub h1
    refine hL_cd.congr fun p hp ↦ ?_
    rw [fderivWithin_eq_fderiv (hU.uniqueDiffWithinAt hp) (hfd p hp).differentiableAt,
      (hfd p hp).fderiv]
  exact ⟨Xstar, hcd3, hCR⟩

/-- Passing to the spacelike associate surface `X^θ` preserves `HasTwistOn` (with the same
conformal factor `ρ`, unit normal `N`, and principal curvatures `lam1, lam2`), shifts the twist
angle from `α(v)` to `α(v) + θ / 2`, and preserves zero mean curvature. -/
theorem associateSpacelike_hasTwistOn {X Xstar N : (Fin 2 → ℝ) → Fin 3 → ℝ}
    {I J : Set ℝ} {ρ α lam1 lam2 : ℝ → ℝ}
    (h : HasTwistOn X N I J ρ 1 1 α lam1 lam2)
    (hH : ∀ p ∈ rectDomain I J, meanCurv minkowski3Sign X N p = 0)
    (hXs : ContDiffOn ℝ 3 Xstar (rectDomain I J))
    (hCR : ∀ p ∈ rectDomain I J,
      coordPartial 0 Xstar p = coordPartial 1 X p ∧
        coordPartial 1 Xstar p = -coordPartial 0 X p)
    (θ : ℝ) :
    HasTwistOn (associateSpacelike X Xstar θ) N I J ρ 1 1 (fun v ↦ α v + θ / 2) lam1 lam2 ∧
      ∀ p ∈ rectDomain I J, meanCurv minkowski3Sign (associateSpacelike X Xstar θ) N p = 0 := by
  have hrot := h.isIntrinsicRotational
  have hU : IsOpen (rectDomain I J) := hrot.isOpen_rectDomain
  have hXθ_cd : ContDiffOn ℝ 3 (associateSpacelike X Xstar θ) (rectDomain I J) :=
    (hrot.contDiffOn_X.const_smul (Real.cos θ)).add (hXs.const_smul (Real.sin θ))
  have hpt : ∀ p ∈ rectDomain I J,
      firstFundForm minkowski3Sign (associateSpacelike X Xstar θ) p =
        (ρ (p 0)) ^ 2 • Matrix.diagonal ![1, 1] ∧
      IsUnitNormalAt minkowski3Sign (associateSpacelike X Xstar θ) N p ∧
      shapeOp minkowski3Sign (associateSpacelike X Xstar θ) N p =
        rotMatrix (-(α (p 1) + θ / 2)) * Matrix.diagonal ![lam1 (p 0), lam2 (p 0)] *
          rotMatrix (α (p 1) + θ / 2) ∧
      meanCurv minkowski3Sign (associateSpacelike X Xstar θ) N p = 0 := by
    intro p hp
    have hX2 : ContDiffAt ℝ 2 X p :=
      (hrot.contDiffOn_X.of_le (by decide)).contDiffAt (hU.mem_nhds hp)
    have hXs2 : ContDiffAt ℝ 2 Xstar p := (hXs.of_le (by decide)).contDiffAt (hU.mem_nhds hp)
    have hXdiff : DifferentiableAt ℝ X p := hX2.differentiableAt (by simp)
    have hXsdiff : DifferentiableAt ℝ Xstar p := hXs2.differentiableAt (by simp)
    have hCR_nhds : ∀ᶠ q in nhds p, coordPartial 0 Xstar q = coordPartial 1 X q ∧
        coordPartial 1 Xstar q = -coordPartial 0 X q :=
      Filter.eventually_of_mem (hU.mem_nhds hp) hCR
    have hg := hrot.firstFundForm_eq hp
    have hdiag : firstFundForm minkowski3Sign X p 0 0 = firstFundForm minkowski3Sign X p 1 1 := by
      rw [hg]; simp
    have horth : firstFundForm minkowski3Sign X p 0 1 = 0 := by rw [hg]; simp
    have hg00 : firstFundForm minkowski3Sign X p 0 0 = (ρ (p 0)) ^ 2 := by rw [hg]; simp
    have hρne : ρ (p 0) ≠ 0 := (hrot.rho_pos hp.1).ne'
    have hfg : firstFundForm minkowski3Sign (associateSpacelike X Xstar θ) p =
        (ρ (p 0)) ^ 2 • Matrix.diagonal ![1, 1] := by
      rw [associateSpacelike_firstFundForm minkowski3Sign θ hXdiff hXsdiff (hCR p hp).1
        (hCR p hp).2 hdiag horth, hg]
    have hNθ := associateSpacelike_isUnitNormalAt minkowski3Sign θ hXdiff hXsdiff
      (hCR p hp).1 (hCR p hp).2 (h.isUnitNormalAt hp)
    have hsh := (associateSpacelike_shapeOp minkowski3Sign θ hρne hX2 hXs2 hCR_nhds hdiag horth
      hg00 (h.isUnitNormalAt hp) (hH p hp)).2
    have hsh_eq : shapeOp minkowski3Sign (associateSpacelike X Xstar θ) N p =
        rotMatrix (-(α (p 1) + θ / 2)) * Matrix.diagonal ![lam1 (p 0), lam2 (p 0)] *
          rotMatrix (α (p 1) + θ / 2) := by
      rw [hsh, h.shapeOp_eq hp]
      simp only [mul_one, ↓reduceIte]
      rw [Matrix.mul_assoc, Matrix.mul_assoc, ← rotMatrix_add (α (p 1)) (θ / 2),
        ← Matrix.mul_assoc (rotMatrix (-θ / 2)), ← Matrix.mul_assoc (rotMatrix (-θ / 2)),
        ← rotMatrix_add (-θ / 2) (-α (p 1))]
      congr 2; ring
    have hHθ := associateSpacelike_meanCurv_eq_zero minkowski3Sign θ hρne hX2 hXs2 hCR_nhds
      hdiag horth hg00 (h.isUnitNormalAt hp) (hH p hp)
    exact ⟨hfg, hNθ, hsh_eq, hHθ⟩
  refine ⟨⟨⟨hrot.isOpenInterval_left, hrot.isOpenInterval_right, hXθ_cd, hrot.contDiffOn_rho,
    fun u hu ↦ hrot.rho_pos hu, hrot.delta_sq_eq_one, hrot.eps_sq_eq_one, hrot.not_both_neg_one,
    fun p hp ↦ (hpt p hp).1⟩,
    fun p hp ↦ (hpt p hp).2.1, h.contDiffOn_N, h.contDiff_alpha.add contDiff_const,
    fun p hp ↦ by simpa using (hpt p hp).2.2.1⟩,
    fun p hp ↦ (hpt p hp).2.2.2⟩

/-- Existence of a `C³` harmonic conjugate on `rectDomain I J` shifting the twist of any
spacelike ZMC intrinsic rotational surface from `α(v)` to `α(v) + θ / 2`. -/
theorem exists_associateSpacelike_hasTwistOn_shift {X N : (Fin 2 → ℝ) → Fin 3 → ℝ}
    {I J : Set ℝ} {ρ α lam1 lam2 : ℝ → ℝ}
    (h : HasTwistOn X N I J ρ 1 1 α lam1 lam2)
    (hH : ∀ p ∈ rectDomain I J, meanCurv minkowski3Sign X N p = 0)
    (θ : ℝ) :
    ∃ Xstar : (Fin 2 → ℝ) → Fin 3 → ℝ,
      ContDiffOn ℝ 3 Xstar (rectDomain I J) ∧
        (∀ p ∈ rectDomain I J,
          coordPartial 0 Xstar p = coordPartial 1 X p ∧
            coordPartial 1 Xstar p = -coordPartial 0 X p) ∧
        HasTwistOn (associateSpacelike X Xstar θ) N I J ρ 1 1
          (fun v ↦ α v + θ / 2) lam1 lam2 ∧
        ∀ p ∈ rectDomain I J,
          meanCurv minkowski3Sign (associateSpacelike X Xstar θ) N p = 0 := by
  have hrot := h.isIntrinsicRotational
  have hU : IsOpen (rectDomain I J) := hrot.isOpen_rectDomain
  have hharm : ∀ p ∈ rectDomain I J, secondPartial 0 0 X p + secondPartial 1 1 X p = 0 := by
    intro p hp
    have hX2 : ContDiffAt ℝ 2 X p :=
      (hrot.contDiffOn_X.of_le (by decide)).contDiffAt (hU.mem_nhds hp)
    have hconf : ∀ᶠ q in nhds p, firstFundForm minkowski3Sign X q 0 0 =
        firstFundForm minkowski3Sign X q 1 1 ∧ firstFundForm minkowski3Sign X q 0 1 = 0 := by
      filter_upwards [hU.mem_nhds hp] with q hq
      have hgq := hrot.firstFundForm_eq hq
      exact ⟨by rw [hgq]; simp, by rw [hgq]; simp⟩
    have hg00 : firstFundForm minkowski3Sign X p 0 0 = (ρ (p 0)) ^ 2 := by
      rw [hrot.firstFundForm_eq hp]; simp
    exact harmonic_of_conformal_spacelike_zmc isCausalSignVec_minkowski3Sign
      (hrot.rho_pos hp.1).ne' hX2 hconf hg00 (h.isUnitNormalAt hp) (hH p hp)
  obtain ⟨Xstar, hXs, hCR⟩ := exists_conjugate_on_rectDomain hrot.isOpenInterval_left
    hrot.isOpenInterval_right hrot.contDiffOn_X hharm
  obtain ⟨htwist, hHθ⟩ := associateSpacelike_hasTwistOn h hH hXs hCR θ
  exact ⟨Xstar, hXs, hCR, htwist, hHθ⟩

/-- Section 3 zero-shift reduction for spacelike ZMC intrinsic rotational surfaces: any spacelike
ZMC surface with affine twist `α(v) = a * v + c` admits a `C³` harmonic conjugate `Xstar` on
`rectDomain I J` such that `Y := associateSpacelike X Xstar (-2 * c)` has twist `v ↦ a * v`,
zero mean curvature, and a `C³` harmonic conjugate `Ystar` recovering
`X = associateSpacelike Y Ystar (2 * c)`. -/
theorem exists_associateSpacelike_zero_shift {X N : (Fin 2 → ℝ) → Fin 3 → ℝ}
    {I J : Set ℝ} {ρ lam1 lam2 : ℝ → ℝ} {a c : ℝ}
    (h : HasTwistOn X N I J ρ 1 1 (fun v ↦ a * v + c) lam1 lam2)
    (hH : ∀ p ∈ rectDomain I J, meanCurv minkowski3Sign X N p = 0) :
    ∃ (Xstar Ystar : (Fin 2 → ℝ) → Fin 3 → ℝ),
      let Y := associateSpacelike X Xstar (-2 * c)
      ContDiffOn ℝ 3 Xstar (rectDomain I J) ∧
        (∀ p ∈ rectDomain I J,
          coordPartial 0 Xstar p = coordPartial 1 X p ∧
            coordPartial 1 Xstar p = -coordPartial 0 X p) ∧
        HasTwistOn Y N I J ρ 1 1 (fun v ↦ a * v) lam1 lam2 ∧
        (∀ p ∈ rectDomain I J, meanCurv minkowski3Sign Y N p = 0) ∧
        ContDiffOn ℝ 3 Ystar (rectDomain I J) ∧
        (∀ p ∈ rectDomain I J,
          coordPartial 0 Ystar p = coordPartial 1 Y p ∧
            coordPartial 1 Ystar p = -coordPartial 0 Y p) ∧
        X = associateSpacelike Y Ystar (2 * c) := by
  obtain ⟨Xstar, hXs, hCR, htwist, hHY⟩ :=
    exists_associateSpacelike_hasTwistOn_shift h hH (-2 * c)
  have hα : (fun v : ℝ ↦ (a * v + c) + (-2 * c) / 2) = fun v ↦ a * v := by funext v; ring
  rw [hα] at htwist
  set Y := associateSpacelike X Xstar (-2 * c)
  set Ystar : (Fin 2 → ℝ) → Fin 3 → ℝ :=
    fun p ↦ Real.sin (2 * c) • X p + Real.cos (2 * c) • Xstar p
  have hrot := h.isIntrinsicRotational
  have hU : IsOpen (rectDomain I J) := hrot.isOpen_rectDomain
  have hYs_cd : ContDiffOn ℝ 3 Ystar (rectDomain I J) :=
    (hrot.contDiffOn_X.const_smul (Real.sin (2 * c))).add (hXs.const_smul (Real.cos (2 * c)))
  have hCR_Y : ∀ p ∈ rectDomain I J,
      coordPartial 0 Ystar p = coordPartial 1 Y p ∧
        coordPartial 1 Ystar p = -coordPartial 0 Y p := by
    intro p hp
    have hXd : DifferentiableAt ℝ X p :=
      (hrot.contDiffOn_X.contDiffAt (hU.mem_nhds hp)).differentiableAt (by simp)
    have hXsd : DifferentiableAt ℝ Xstar p :=
      (hXs.contDiffAt (hU.mem_nhds hp)).differentiableAt (by simp)
    have hY0 := associateSpacelike_coordPartial_zero (-2 * c) hXd hXsd (hCR p hp).1
    have hY1 := associateSpacelike_coordPartial_one (-2 * c) hXd hXsd (hCR p hp).2
    constructor
    · rw [coordPartial_add_const_smul (Real.sin (2 * c)) (Real.cos (2 * c)) 0 hXd hXsd,
        (hCR p hp).1, hY1]
      simp only [show -2 * c = -(2 * c) by ring, Real.cos_neg, Real.sin_neg, neg_neg]
    · rw [coordPartial_add_const_smul (Real.sin (2 * c)) (Real.cos (2 * c)) 1 hXd hXsd,
        (hCR p hp).2, hY0]
      ext k
      simp only [show -2 * c = -(2 * c) by ring, Real.cos_neg, Real.sin_neg, Pi.add_apply,
        Pi.neg_apply, Pi.smul_apply, smul_eq_mul]
      ring
  have hrec : X = associateSpacelike Y Ystar (2 * c) := by
    funext p; ext k
    simp only [Y, Ystar, associateSpacelike, show -2 * c = -(2 * c) by ring,
      Real.cos_neg, Real.sin_neg, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
    linear_combination -X p k * Real.cos_sq_add_sin_sq (2 * c)
  exact ⟨Xstar, Ystar, hXs, hCR, htwist, hHY, hYs_cd, hCR_Y, hrec⟩

end RectangularConjugateAndTwist

/-! ### 4. Elliptic Catenoid Counterexample to `\eqref{ara}` -/

section EllipticCatenoidCounterexample

private lemma hasDerivAt_vec3 {f₀ f₁ f₂ : ℝ → ℝ} {d₀ d₁ d₂ t : ℝ}
    (h₀ : HasDerivAt f₀ d₀ t) (h₁ : HasDerivAt f₁ d₁ t) (h₂ : HasDerivAt f₂ d₂ t) :
    HasDerivAt (fun x ↦ ![f₀ x, f₁ x, f₂ x]) ![d₀, d₁, d₂] t := by
  refine hasDerivAt_pi.mpr fun k ↦ ?_; fin_cases k <;> assumption

private lemma contDiff_sinh_real : ContDiff ℝ 2 Real.sinh := by
  rw [show Real.sinh = fun x ↦ (Real.exp x - Real.exp (-x)) / 2 from funext Real.sinh_eq]
  exact (Real.contDiff_exp.sub (Real.contDiff_exp.comp contDiff_neg)).div_const 2

private lemma contDiff_cosh_real : ContDiff ℝ 2 Real.cosh := by
  rw [show Real.cosh = fun x ↦ (Real.exp x + Real.exp (-x)) / 2 from funext Real.cosh_eq]
  exact (Real.contDiff_exp.add (Real.contDiff_exp.comp contDiff_neg)).div_const 2

private lemma contDiff_vec3 {f₀ f₁ f₂ : (Fin 2 → ℝ) → ℝ}
    (h₀ : ContDiff ℝ 2 f₀) (h₁ : ContDiff ℝ 2 f₁) (h₂ : ContDiff ℝ 2 f₂) :
    ContDiff ℝ 2 (fun p ↦ ![f₀ p, f₁ p, f₂ p]) :=
  contDiff_pi.mpr fun k ↦ match k with | 0 => h₀ | 1 => h₁ | 2 => h₂

private noncomputable def ellipticCatenoid (p : Fin 2 → ℝ) : Fin 3 → ℝ :=
  ![Real.sinh (p 0) * Real.cos (p 1), Real.sinh (p 0) * Real.sin (p 1), p 0]

private noncomputable def ellipticCatenoidConj (p : Fin 2 → ℝ) : Fin 3 → ℝ :=
  ![-Real.cosh (p 0) * Real.sin (p 1), Real.cosh (p 0) * Real.cos (p 1), -p 1]

private noncomputable def ellipticCatenoidNormal (p : Fin 2 → ℝ) : Fin 3 → ℝ :=
  ![Real.cos (p 1) / Real.sinh (p 0), Real.sin (p 1) / Real.sinh (p 0),
    Real.cosh (p 0) / Real.sinh (p 0)]

private lemma ellipticCatenoid_partial0 (p : Fin 2 → ℝ) :
    coordPartial 0 ellipticCatenoid p =
      ![Real.cosh (p 0) * Real.cos (p 1), Real.cosh (p 0) * Real.sin (p 1), 1] :=
  (hasDerivAt_vec3 ((Real.hasDerivAt_sinh (p 0)).mul_const (Real.cos (p 1)))
    ((Real.hasDerivAt_sinh (p 0)).mul_const (Real.sin (p 1)))
    (hasDerivAt_id' (p 0))).coordPartial_eq

private lemma ellipticCatenoid_partial1 (p : Fin 2 → ℝ) :
    coordPartial 1 ellipticCatenoid p =
      ![-Real.sinh (p 0) * Real.sin (p 1), Real.sinh (p 0) * Real.cos (p 1), 0] :=
  (hasDerivAt_vec3
    (by simpa [neg_mul] using (Real.hasDerivAt_cos (p 1)).const_mul (Real.sinh (p 0)))
    ((Real.hasDerivAt_sin (p 1)).const_mul (Real.sinh (p 0)))
    (hasDerivAt_const (p 1) (p 0))).coordPartial_eq

private lemma ellipticCatenoidConj_partial0 (p : Fin 2 → ℝ) :
    coordPartial 0 ellipticCatenoidConj p = coordPartial 1 ellipticCatenoid p := by
  rw [ellipticCatenoid_partial1]
  exact (hasDerivAt_vec3
    (by simpa [neg_mul] using (Real.hasDerivAt_cosh (p 0)).neg.mul_const (Real.sin (p 1)))
    ((Real.hasDerivAt_cosh (p 0)).mul_const (Real.cos (p 1)))
    (hasDerivAt_const (p 0) (-p 1))).coordPartial_eq

private lemma ellipticCatenoidConj_partial1 (p : Fin 2 → ℝ) :
    coordPartial 1 ellipticCatenoidConj p = -coordPartial 0 ellipticCatenoid p := by
  have h : coordPartial 1 ellipticCatenoidConj p =
      ![-(Real.cosh (p 0) * Real.cos (p 1)), -(Real.cosh (p 0) * Real.sin (p 1)), -1] :=
    (hasDerivAt_vec3
      (by simpa [neg_mul] using (Real.hasDerivAt_sin (p 1)).const_mul (-Real.cosh (p 0)))
      (by simpa [mul_neg, neg_mul] using (Real.hasDerivAt_cos (p 1)).const_mul (Real.cosh (p 0)))
      (by simpa using hasDerivAt_neg (p 1))).coordPartial_eq
  rw [ellipticCatenoid_partial0, h]; ext k; fin_cases k <;> simp

private lemma ellipticCatenoid_second00 (q : Fin 2 → ℝ) :
    secondPartial 0 0 ellipticCatenoid q =
      ![Real.sinh (q 0) * Real.cos (q 1), Real.sinh (q 0) * Real.sin (q 1), 0] := by
  rw [secondPartial_def]
  have hd := hasDerivAt_vec3 ((Real.hasDerivAt_cosh (q 0)).mul_const (Real.cos (q 1)))
    ((Real.hasDerivAt_cosh (q 0)).mul_const (Real.sin (q 1))) (hasDerivAt_const (q 0) (1 : ℝ))
  have hev : (fun t ↦ coordPartial 0 ellipticCatenoid (Function.update q 0 t)) =ᶠ[nhds (q 0)]
      fun x ↦ ![Real.cosh x * Real.cos (q 1), Real.cosh x * Real.sin (q 1), 1] :=
    Filter.Eventually.of_forall fun t ↦ by
      dsimp only; rw [ellipticCatenoid_partial0]; ext k; fin_cases k <;> simp
  exact (hd.congr_of_eventuallyEq hev).coordPartial_eq

private lemma ellipticCatenoid_second11 (q : Fin 2 → ℝ) :
    secondPartial 1 1 ellipticCatenoid q =
      ![-Real.sinh (q 0) * Real.cos (q 1), -Real.sinh (q 0) * Real.sin (q 1), 0] := by
  rw [secondPartial_def]
  have hd := hasDerivAt_vec3
    (((Real.hasDerivAt_sin (q 1)).const_mul (Real.sinh (q 0))).neg)
    (by simpa [mul_neg] using (Real.hasDerivAt_cos (q 1)).const_mul (Real.sinh (q 0)))
    (hasDerivAt_const (q 1) (0 : ℝ))
  have hev : (fun t ↦ coordPartial 1 ellipticCatenoid (Function.update q 1 t)) =ᶠ[nhds (q 1)]
      fun x ↦ ![-(Real.sinh (q 0) * Real.sin x), Real.sinh (q 0) * Real.cos x, 0] :=
    Filter.Eventually.of_forall fun t ↦ by
      dsimp only; rw [ellipticCatenoid_partial1]; ext k; fin_cases k <;> simp [neg_mul]
  simpa [neg_mul] using (hd.congr_of_eventuallyEq hev).coordPartial_eq

/-- Verified erratum counterexample for the spacelike Bonnet–Lie relation (`\eqref{ara}`):
the elliptic catenoid and its conjugate satisfy all hypotheses on `{q | 0 < q 0}`, yet at
`p₀ = ![1, 0]` and `θ = π / 2` both `A^θ` and `R(θ) A^θ R(-θ)` differ from `R(θ) A R(-θ)`,
while the exact `θ / 2` formulas hold. -/
theorem spacelikeAssociate_ara_counterexample :
    ∃ (X Xstar N : (Fin 2 → ℝ) → Fin 3 → ℝ) (p₀ : Fin 2 → ℝ) (θ : ℝ),
      let Ω : Set (Fin 2 → ℝ) := {q | 0 < q 0}
      p₀ ∈ Ω ∧ ContDiff ℝ 2 X ∧ ContDiff ℝ 2 Xstar ∧
      (∀ q, coordPartial 0 Xstar q = coordPartial 1 X q ∧
        coordPartial 1 Xstar q = -coordPartial 0 X q) ∧
      (∀ q ∈ Ω, firstFundForm minkowski3Sign X q = (Real.sinh (q 0) ^ 2) • 1 ∧
        0 < Real.sinh (q 0) ∧
        IsUnitNormalAt minkowski3Sign X N q ∧ meanCurv minkowski3Sign X N q = 0) ∧
      shapeOp minkowski3Sign (associateSpacelike X Xstar θ) N p₀ =
        rotMatrix (-θ / 2) * shapeOp minkowski3Sign X N p₀ * rotMatrix (θ / 2) ∧
      rotMatrix θ * shapeOp minkowski3Sign (associateSpacelike X Xstar θ) N p₀ * rotMatrix (-θ) =
        rotMatrix (θ / 2) * shapeOp minkowski3Sign X N p₀ * rotMatrix (-θ / 2) ∧
      shapeOp minkowski3Sign (associateSpacelike X Xstar θ) N p₀ ≠
        rotMatrix θ * shapeOp minkowski3Sign X N p₀ * rotMatrix (-θ) ∧
      rotMatrix θ * shapeOp minkowski3Sign (associateSpacelike X Xstar θ) N p₀ * rotMatrix (-θ) ≠
        rotMatrix θ * shapeOp minkowski3Sign X N p₀ * rotMatrix (-θ) := by
  refine ⟨ellipticCatenoid, ellipticCatenoidConj, ellipticCatenoidNormal, ![1, 0], Real.pi / 2, ?_⟩
  dsimp only
  have hp0 : (0 : ℝ) < (![1, 0] : Fin 2 → ℝ) 0 := by norm_num
  have hCR : ∀ q, coordPartial 0 ellipticCatenoidConj q = coordPartial 1 ellipticCatenoid q ∧
      coordPartial 1 ellipticCatenoidConj q = -coordPartial 0 ellipticCatenoid q :=
    fun q ↦ ⟨ellipticCatenoidConj_partial0 q, ellipticCatenoidConj_partial1 q⟩
  have hXcd : ContDiff ℝ 2 ellipticCatenoid := contDiff_vec3
    ((contDiff_sinh_real.comp (contDiff_fin2_proj 0)).mul
      (Real.contDiff_cos.comp (contDiff_fin2_proj 1)))
    ((contDiff_sinh_real.comp (contDiff_fin2_proj 0)).mul
      (Real.contDiff_sin.comp (contDiff_fin2_proj 1)))
    (contDiff_fin2_proj 0)
  have hXscd : ContDiff ℝ 2 ellipticCatenoidConj := contDiff_vec3
    ((contDiff_cosh_real.comp (contDiff_fin2_proj 0)).neg.mul
      (Real.contDiff_sin.comp (contDiff_fin2_proj 1)))
    ((contDiff_cosh_real.comp (contDiff_fin2_proj 0)).mul
      (Real.contDiff_cos.comp (contDiff_fin2_proj 1)))
    (contDiff_fin2_proj 1).neg
  have hΩ : ∀ q ∈ {q : Fin 2 → ℝ | 0 < q 0},
      firstFundForm minkowski3Sign ellipticCatenoid q = (Real.sinh (q 0) ^ 2) • 1 ∧
      0 < Real.sinh (q 0) ∧
      IsUnitNormalAt minkowski3Sign ellipticCatenoid ellipticCatenoidNormal q ∧
      meanCurv minkowski3Sign ellipticCatenoid ellipticCatenoidNormal q = 0 := by
    intro q hq
    have hsh_pos : 0 < Real.sinh (q 0) := Real.sinh_pos_iff.mpr hq
    have hsh_ne : Real.sinh (q 0) ≠ 0 := hsh_pos.ne'
    have hcs := Real.cos_sq_add_sin_sq (q 1)
    have hch := Real.cosh_sq_sub_sinh_sq (q 0)
    have hg : firstFundForm minkowski3Sign ellipticCatenoid q = (Real.sinh (q 0) ^ 2) • 1 := by
      ext i j; rw [firstFundForm_apply, signedInner_apply, Fin.sum_univ_three]
      fin_cases i <;> fin_cases j <;>
        simp [minkowski3Sign_def, ellipticCatenoid_partial0, ellipticCatenoid_partial1] <;>
        [nlinarith [hcs, hch]; ring; ring; nlinarith [hcs]]
    have hN : IsUnitNormalAt minkowski3Sign ellipticCatenoid ellipticCatenoidNormal q := by
      refine ⟨?_, fun i ↦ ?_⟩
      · rw [signedInner_apply, Fin.sum_univ_three]
        have hnn : minkowski3Sign 0 * ellipticCatenoidNormal q 0 * ellipticCatenoidNormal q 0 +
            minkowski3Sign 1 * ellipticCatenoidNormal q 1 * ellipticCatenoidNormal q 1 +
            minkowski3Sign 2 * ellipticCatenoidNormal q 2 * ellipticCatenoidNormal q 2 = -1 := by
          simp only [minkowski3Sign_zero, minkowski3Sign_one, minkowski3Sign_two,
            ellipticCatenoidNormal, Matrix.cons_val_zero, Matrix.cons_val_one,
            Matrix.cons_val_two, Matrix.vecHead, Matrix.vecTail, Function.comp_apply,
            Fin.succ_zero_eq_one]
          field_simp [hsh_ne]; linear_combination hcs - hch
        rw [hnn]; norm_num
      · fin_cases i <;>
          simp [minkowski3Sign_def, ellipticCatenoidNormal, ellipticCatenoid_partial0,
            ellipticCatenoid_partial1, signedInner_apply, Fin.sum_univ_three] <;>
          field_simp [hsh_ne]
        · linear_combination Real.cosh (q 0) * hcs
        · ring
    have hH : meanCurv minkowski3Sign ellipticCatenoid ellipticCatenoidNormal q = 0 := by
      rw [meanCurv_eq_zero_iff (by decide) hN]
      rw [conformal_shapeOp_eq hsh_ne (by rw [hg]; simp) (by rw [hg]; simp) (by rw [hg]; simp),
        Matrix.trace_smul, smul_eq_mul, Matrix.trace, Fin.sum_univ_two]
      dsimp only [Matrix.diag_apply]
      rw [secondFundForm_apply, secondFundForm_apply, ← signedInner_add_left]
      have hz : secondPartial 0 0 ellipticCatenoid q +
          secondPartial 1 1 ellipticCatenoid q = 0 := by
        rw [ellipticCatenoid_second00, ellipticCatenoid_second11]; ext k; fin_cases k <;> simp
      rw [hz, signedInner_zero_left, mul_zero]
    exact ⟨hg, hsh_pos, hN, hH⟩
  obtain ⟨hg0, hsh_pos, hN0, hH0⟩ := hΩ ![1, 0] hp0
  have hX2 : ContDiffAt ℝ 2 ellipticCatenoid ![1, 0] := hXcd.contDiffAt
  have hXs2 : ContDiffAt ℝ 2 ellipticCatenoidConj ![1, 0] := hXscd.contDiffAt
  have hg0' : firstFundForm minkowski3Sign ellipticCatenoid ![1, 0] = (Real.sinh 1 ^ 2) • 1 := by
    simpa using hg0
  have hdiag0 : firstFundForm minkowski3Sign ellipticCatenoid ![1, 0] 0 0 =
      firstFundForm minkowski3Sign ellipticCatenoid ![1, 0] 1 1 := by rw [hg0']; simp
  have horth0 : firstFundForm minkowski3Sign ellipticCatenoid ![1, 0] 0 1 = 0 := by rw [hg0']; simp
  have hg00 : firstFundForm minkowski3Sign ellipticCatenoid ![1, 0] 0 0 = Real.sinh 1 ^ 2 := by
    rw [hg0']; simp
  have hCR_nhds : ∀ᶠ q in nhds (![1, 0] : Fin 2 → ℝ),
      coordPartial 0 ellipticCatenoidConj q = coordPartial 1 ellipticCatenoid q ∧
      coordPartial 1 ellipticCatenoidConj q = -coordPartial 0 ellipticCatenoid q :=
    Filter.Eventually.of_forall hCR
  obtain ⟨hsh_coord, hsh_half⟩ := associateSpacelike_shapeOp minkowski3Sign (Real.pi / 2)
    hsh_pos.ne' hX2 hXs2 hCR_nhds hdiag0 horth0 hg00 hN0 hH0
  have hsh_tan := associateSpacelike_tangentShapeOp minkowski3Sign (Real.pi / 2)
    hsh_pos.ne' hX2 hXs2 hCR_nhds hdiag0 horth0 hg00 hN0 hH0
  have hs01 : secondPartial 0 1 ellipticCatenoid ![1, 0] = ![0, Real.cosh 1, 0] := by
    rw [secondPartial_def]
    have hd' := hasDerivAt_vec3 (hasDerivAt_const 1 (0 : ℝ))
      (by simpa using Real.hasDerivAt_sinh 1) (hasDerivAt_const 1 (0 : ℝ))
    have hev : (fun t ↦ coordPartial 1 ellipticCatenoid (Function.update ![1, 0] 0 t)) =ᶠ[nhds 1]
        fun x ↦ ![(0 : ℝ), Real.sinh x, 0] :=
      Filter.Eventually.of_forall fun t ↦ by
        dsimp only; rw [ellipticCatenoid_partial1]; ext k; fin_cases k <;> simp
    exact (hd'.congr_of_eventuallyEq hev).coordPartial_eq
  have hshape : shapeOp minkowski3Sign ellipticCatenoid ellipticCatenoidNormal ![1, 0] =
      (Real.sinh 1 ^ 2)⁻¹ •
        secondFundForm minkowski3Sign ellipticCatenoid ellipticCatenoidNormal ![1, 0] := by
    simpa using conformal_shapeOp_eq hsh_pos.ne' hdiag0 horth0 hg00 (N := ellipticCatenoidNormal)
  have hA00 : shapeOp minkowski3Sign ellipticCatenoid ellipticCatenoidNormal ![1, 0] 0 0 =
      (Real.sinh 1 ^ 2)⁻¹ := by
    have hs00 : secondPartial 0 0 ellipticCatenoid ![1, 0] = ![Real.sinh 1, 0, 0] := by
      simpa using ellipticCatenoid_second00 ![1, 0]
    rw [hshape, Matrix.smul_apply, smul_eq_mul, secondFundForm_apply, hs00, signedInner_apply,
      Fin.sum_univ_three]; simp [ellipticCatenoidNormal, minkowski3Sign_def]
  have hA01 : shapeOp minkowski3Sign ellipticCatenoid ellipticCatenoidNormal ![1, 0] 0 1 = 0 := by
    rw [hshape, Matrix.smul_apply, smul_eq_mul, secondFundForm_apply, hs01, signedInner_apply,
      Fin.sum_univ_three]; simp [ellipticCatenoidNormal, minkowski3Sign_def]
  obtain ⟨hsym, htr⟩ := conformal_shapeOp_symm_traceless hsh_pos.ne' hX2 hdiag0 horth0 hg00 hN0 hH0
  have hA11 : shapeOp minkowski3Sign ellipticCatenoid ellipticCatenoidNormal ![1, 0] 1 1 =
      -(Real.sinh 1 ^ 2)⁻¹ := by linarith
  have hA10 : shapeOp minkowski3Sign ellipticCatenoid ellipticCatenoidNormal ![1, 0] 1 0 = 0 := by
    linarith
  have hne1 : shapeOp minkowski3Sign
      (associateSpacelike ellipticCatenoid ellipticCatenoidConj (Real.pi / 2))
      ellipticCatenoidNormal ![1, 0] ≠
      rotMatrix (Real.pi / 2) *
        shapeOp minkowski3Sign ellipticCatenoid ellipticCatenoidNormal ![1, 0] *
        rotMatrix (-(Real.pi / 2)) := by
    intro heq; have h00 := congrArg (fun M : Matrix (Fin 2) (Fin 2) ℝ ↦ M 0 0) heq
    rw [hsh_coord] at h00
    simp only [Matrix.mul_apply, Fin.sum_univ_two, rotMatrix_00, rotMatrix_01,
      rotMatrix_10, Real.cos_neg, Real.sin_neg, Real.cos_pi_div_two, Real.sin_pi_div_two,
      hA00, hA01, hA10, hA11] at h00; norm_num at h00
  have hne2 : rotMatrix (Real.pi / 2) *
      shapeOp minkowski3Sign
        (associateSpacelike ellipticCatenoid ellipticCatenoidConj (Real.pi / 2))
        ellipticCatenoidNormal ![1, 0] * rotMatrix (-(Real.pi / 2)) ≠
      rotMatrix (Real.pi / 2) *
        shapeOp minkowski3Sign ellipticCatenoid ellipticCatenoidNormal ![1, 0] *
        rotMatrix (-(Real.pi / 2)) := by
    intro heq; have h00 := congrArg (fun M : Matrix (Fin 2) (Fin 2) ℝ ↦ M 0 0) heq
    rw [hsh_tan] at h00
    have hcos_pi4 : Real.cos (Real.pi / 2 / 2) ^ 2 - Real.sin (Real.pi / 2 / 2) ^ 2 = 0 := by
      rw [show Real.pi / 2 / 2 = Real.pi / 4 by ring, Real.cos_pi_div_four, Real.sin_pi_div_four]
      ring
    simp only [Matrix.mul_apply, Fin.sum_univ_two, rotMatrix_00, rotMatrix_01,
      rotMatrix_10, neg_div, Real.cos_neg, Real.sin_neg, Real.cos_pi_div_two,
      Real.sin_pi_div_two, hA00, hA01, hA10, hA11] at h00
    have hsh1 : Real.sinh 1 ≠ 0 := by simp
    exact inv_ne_zero (pow_ne_zero 2 hsh1)
      (by linear_combination h00 - (Real.sinh 1 ^ 2)⁻¹ * hcos_pi4)
  exact ⟨hp0, hXcd, hXscd, hCR, hΩ, hsh_half, hsh_tan, hne1, hne2⟩

end EllipticCatenoidCounterexample

end Papers.arxiv_2411_19499
