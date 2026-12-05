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

public import PaperLib.Algebra.QuadraticAlgebra.SplitComplex
public import Papers.arxiv_2411_19499.Basic

import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.Calculus.ParametricIntervalIntegral
import Mathlib.Analysis.SpecialFunctions.Trigonometric.DerivHyp
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.LinearCombination
import Papers.arxiv_2411_19499.SpacelikeAssociate

/-!
# Paracomplex Calculus and Timelike Associate Surfaces

Formalization of the paracomplex calculus and timelike associate surface theory (Section 3,
Propositions 3.2 and 3.3) of Seher Kaya and Rafael López, *On intrinsic rotational surfaces in the
Lorentz-Minkowski space* (`arXiv:2411.19499v1`). All paraconformal and associate-surface theorems
are proved uniformly for both timelike metric signatures `(δ, ε) = (1, -1)` and `(-1, 1)` under
the nondegeneracy condition `firstFundForm ε X p 0 0 ≠ 0`.

## Main declarations

- **Hyperbolic traceless conjugation**: `hypRotMatrix_conj_traceless`,
  `hypRotMatrix_tangent_conj_traceless`.
- **Paracomplex Wirtinger calculus**: `splitComplexLift`, `paraPartial`, `paracomplexDeriv`,
  `conjParacomplexDeriv`, `IsParaholomorphicAt`, `isParaholomorphicAt_splitComplexLift_iff`,
  `wave_of_paraconformal_timelike_zmc`, `isParaholomorphicAt_paracomplexDeriv_iff_wave`,
  `isParaholomorphicAt_paracomplexDeriv_iff_zmc`.
- **Timelike associate family**: `associateTimelike`, `associateTimelike_coordPartial_zero`,
  `associateTimelike_coordPartial_one`, `associateTimelike_tangentSpan_eq`,
  `associateTimelike_firstFundForm`, `associateTimelike_isNonDegenerateAt`,
  `associateTimelike_isUnitNormalAt`, `associateTimelike_secondFundForm`,
  `associateTimelike_shapeOp`, `associateTimelike_tangentShapeOp`,
  `associateTimelike_meanCurv_eq_zero`.
- **Rectangular paraconjugate existence and twist shift**: `exists_paraconjugate_on_rectDomain`,
  `associateTimelike_hasTwistOn`, `exists_associateTimelike_hasTwistOn_shift`,
  `exists_associateTimelike_zero_shift`.
- **Erratum counterexample**: `timelikeAssociate_aga_counterexample`.

## Source correspondence

- `smyth-surfaces-finalversion.tex` (`arXiv:2411.19499v1`),
  Section 3, lines 521–547 (Propositions 3.2 and 3.3, `\eqref{aga}`):
  - Paracomplex Wirtinger operators and paraholomorphic characterization of timelike ZMC surfaces:
    `splitComplexLift`, `paracomplexDeriv`, `conjParacomplexDeriv`, `IsParaholomorphicAt`,
    `isParaholomorphicAt_splitComplexLift_iff`, `wave_of_paraconformal_timelike_zmc`,
    `isParaholomorphicAt_paracomplexDeriv_iff_wave`,
    `isParaholomorphicAt_paracomplexDeriv_iff_zmc`, `exists_paraconjugate_on_rectDomain`.
  - Timelike associate surface properties and hyperbolic Bonnet–Lie transformation:
    `associateTimelike`, `associateTimelike_tangentSpan_eq`, `associateTimelike_firstFundForm`,
    `associateTimelike_isUnitNormalAt`, `associateTimelike_shapeOp`,
    `associateTimelike_tangentShapeOp`, `associateTimelike_meanCurv_eq_zero`,
    `timelikeAssociate_aga_counterexample`.
  - Twist shift reduction `α(v) = a v + c` to `a v` for both timelike signatures:
    `associateTimelike_hasTwistOn`, `exists_associateTimelike_hasTwistOn_shift`,
    `exists_associateTimelike_zero_shift`.

## Formalization Notes

- In Proposition 3.3 (`\eqref{aga}`), the printed timelike Bonnet–Lie relation
  `A^θ ∘ X^θ = G_θ A G_{-θ} ∘ X` differs from the exact relation by a factor of `2` and sign:
  the coordinate shape-operator matrix satisfies `A^θ_coord = G(-θ/2) A G(θ/2) = G(-θ) A`
  (`associateTimelike_shapeOp`), and in the shared tangent-plane frame `{X_u, X_v}` it
  satisfies `A^θ_tan = G(θ/2) A G(-θ/2) = A G(-θ)` (`associateTimelike_tangentShapeOp`).
  Verified on the timelike Enneper surface at `θ = 1` in `timelikeAssociate_aga_counterexample`.
-/

public section

open scoped ContDiff Matrix Topology
open PseudoEuclidean

namespace Papers.arxiv_2411_19499

/-! ### 1. Hyperbolic Traceless Conjugation and Derivative Helpers -/

section HypRotMatrixTraceless

private lemma hypRotMatrix_00 (θ : ℝ) : hypRotMatrix θ 0 0 = Real.cosh θ := rfl
private lemma hypRotMatrix_01 (θ : ℝ) : hypRotMatrix θ 0 1 = Real.sinh θ := rfl
private lemma hypRotMatrix_10 (θ : ℝ) : hypRotMatrix θ 1 0 = Real.sinh θ := rfl
private lemma hypRotMatrix_11 (θ : ℝ) : hypRotMatrix θ 1 1 = Real.cosh θ := rfl

/-- For a timelike traceless `J`-symmetric `2 × 2` matrix `A` (`A 0 1 = -A 1 0` and
`A 0 0 + A 1 1 = 0`), `hypRotMatrix (-θ) * A` equals
`hypRotMatrix (-θ / 2) * A * hypRotMatrix (θ / 2)`. -/
theorem hypRotMatrix_conj_traceless {A : Matrix (Fin 2) (Fin 2) ℝ}
    (hsym : A 0 1 = -A 1 0) (htr : A 0 0 + A 1 1 = 0) (θ : ℝ) :
    hypRotMatrix (-θ) * A = hypRotMatrix (-θ / 2) * A * hypRotMatrix (θ / 2) := by
  have hA11 : A 1 1 = -A 0 0 := eq_neg_of_add_eq_zero_right htr
  have hA10 : A 1 0 = -A 0 1 := by linarith
  have hnd : -θ / 2 = -(θ / 2) := by ring
  have hc : Real.cosh θ = Real.cosh (θ / 2) ^ 2 + Real.sinh (θ / 2) ^ 2 := by
    conv_lhs => rw [show θ = θ / 2 + θ / 2 by ring, Real.cosh_add]
    ring
  have hs : Real.sinh θ = 2 * Real.sinh (θ / 2) * Real.cosh (θ / 2) := by
    conv_lhs => rw [show θ = θ / 2 + θ / 2 by ring, Real.sinh_add]
    ring
  rw [hnd]; ext i j; fin_cases i <;> fin_cases j <;>
    simp only [Fin.zero_eta, Fin.mk_one, Matrix.mul_apply, Fin.sum_univ_two,
      hypRotMatrix_00, hypRotMatrix_01, hypRotMatrix_10, hypRotMatrix_11,
      Real.cosh_neg, Real.sinh_neg, hA10, hA11, hc, hs] <;> ring

/-- Tangent-plane conjugation identity for a timelike traceless `J`-symmetric `2 × 2` matrix `A`:
`hypRotMatrix θ * (hypRotMatrix (-θ) * A) * hypRotMatrix (-θ) =
  hypRotMatrix (θ / 2) * A * hypRotMatrix (-θ / 2)`. -/
theorem hypRotMatrix_tangent_conj_traceless {A : Matrix (Fin 2) (Fin 2) ℝ}
    (hsym : A 0 1 = -A 1 0) (htr : A 0 0 + A 1 1 = 0) (θ : ℝ) :
    hypRotMatrix θ * (hypRotMatrix (-θ) * A) * hypRotMatrix (-θ) =
      hypRotMatrix (θ / 2) * A * hypRotMatrix (-θ / 2) := by
  rw [← Matrix.mul_assoc, hypRotMatrix_mul_neg, Matrix.one_mul]
  have h1 := hypRotMatrix_conj_traceless hsym htr (-θ)
  have hA11 : A 1 1 = -A 0 0 := eq_neg_of_add_eq_zero_right htr
  have hA10 : A 1 0 = -A 0 1 := by linarith
  have hneg : hypRotMatrix θ * A = A * hypRotMatrix (-θ) := by
    ext i j; rw [Matrix.mul_apply, Fin.sum_univ_two, Matrix.mul_apply, Fin.sum_univ_two]
    fin_cases i <;> fin_cases j <;>
      simp [hypRotMatrix_00, hypRotMatrix_01, hypRotMatrix_10, hypRotMatrix_11, hA10, hA11] <;>
      ring
  rw [← hneg]; simpa [neg_div, neg_neg] using h1

end HypRotMatrixTraceless

section TimelikeDerivHelpers

private lemma tendsto_update_nhds' (x : Fin 2 → ℝ) (i : Fin 2) :
    Filter.Tendsto (fun t : ℝ ↦ Function.update x i t) (nhds (x i)) (nhds x) := by
  have hcont : Continuous (fun t : ℝ ↦ Function.update x i t) := continuous_pi fun j ↦ by
    by_cases hji : j = i
    · subst hji; simpa using continuous_id'
    · simpa [hji] using continuous_const
  simpa [Function.update_eq_self] using hcont.tendsto (x i)

private lemma hasDerivAt_update' (x : Fin 2 → ℝ) (i : Fin 2) (t : ℝ) :
    HasDerivAt (fun s ↦ Function.update x i s) (Pi.single i (1 : ℝ)) t :=
  hasDerivAt_pi.mpr fun j ↦ by
    by_cases hji : j = i
    · subst hji; simpa using hasDerivAt_id' t
    · simpa [hji] using hasDerivAt_const t (x j)

private lemma differentiableAt_slice' {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {f : (Fin 2 → ℝ) → E} {x : Fin 2 → ℝ} (hf : DifferentiableAt ℝ f x) (i : Fin 2) :
    DifferentiableAt ℝ (fun t ↦ f (Function.update x i t)) (x i) := by
  rw [← Function.update_eq_self i x] at hf
  exact (hf.hasFDerivAt.comp_hasDerivAt (x i) (hasDerivAt_update' x i (x i))).differentiableAt

private lemma coordPartial_eq_fderiv' {m : ℕ} {Ψ : (Fin 2 → ℝ) → Fin m → ℝ} {x : Fin 2 → ℝ}
    (hΨ : DifferentiableAt ℝ Ψ x) (i : Fin 2) :
    coordPartial i Ψ x = fderiv ℝ Ψ x (Pi.single i 1) := by
  have hΨu : DifferentiableAt ℝ Ψ (Function.update x i (x i)) := by rwa [Function.update_eq_self]
  have hcomp := hΨu.hasFDerivAt.comp_hasDerivAt (x i) (hasDerivAt_update' x i (x i))
  rw [Function.update_eq_self] at hcomp; exact HasDerivAt.coordPartial_eq hcomp

private lemma coordPartialScalar_eq_coordPartial' {m : ℕ} {Ψ : (Fin 2 → ℝ) → Fin m → ℝ}
    {x : Fin 2 → ℝ} (hΨ : DifferentiableAt ℝ Ψ x) (i : Fin 2) (k : Fin m) :
    coordPartialScalar i (fun q ↦ Ψ q k) x = coordPartial i Ψ x k := by
  have hs := differentiableAt_slice' hΨ i
  exact ((hasDerivAt_pi.mp hs.hasDerivAt k).coordPartialScalar_eq).trans
    (congrFun hs.hasDerivAt.coordPartial_eq k).symm

private lemma contDiffAt_differentiableAt_nhds' {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] {f : (Fin 2 → ℝ) → E} {p : Fin 2 → ℝ} (hf : ContDiffAt ℝ 2 f p) :
    ∀ᶠ q in nhds p, DifferentiableAt ℝ f q := by
  obtain ⟨u, hu, hcu⟩ := hf.contDiffOn le_rfl (by simp)
  rcases mem_nhds_iff.mp hu with ⟨v, hvu, hvopen, hpv⟩
  filter_upwards [hvopen.mem_nhds hpv] with q hqv
  exact ((hcu.mono hvu).contDiffAt (hvopen.mem_nhds hqv)).differentiableAt (by simp)

private lemma coordPartial_differentiableAt' {m : ℕ} {Ψ : (Fin 2 → ℝ) → Fin m → ℝ}
    {p : Fin 2 → ℝ} (hΨ : ContDiffAt ℝ 2 Ψ p) (j : Fin 2) :
    DifferentiableAt ℝ (coordPartial j Ψ) p := by
  have hev : (fun q ↦ fderiv ℝ Ψ q (Pi.single j 1)) =ᶠ[nhds p] coordPartial j Ψ := by
    filter_upwards [contDiffAt_differentiableAt_nhds' hΨ] with q hq
    exact (coordPartial_eq_fderiv' hq j).symm
  exact (((hΨ.fderiv_right (m := 1) (by decide)).differentiableAt (by decide)).clm_apply
    (differentiableAt_const _)).congr_of_eventuallyEq hev.symm

private lemma coordPartial_slice_differentiableAt' {m : ℕ} {Ψ : (Fin 2 → ℝ) → Fin m → ℝ}
    {p : Fin 2 → ℝ} (hΨ : ContDiffAt ℝ 2 Ψ p) (i j : Fin 2) :
    DifferentiableAt ℝ (fun t ↦ coordPartial j Ψ (Function.update p i t)) (p i) :=
  differentiableAt_slice' (coordPartial_differentiableAt' hΨ j) i

private lemma coordPartial_add_const_smul' {m : ℕ} {Ψ₁ Ψ₂ : (Fin 2 → ℝ) → Fin m → ℝ}
    {p : Fin 2 → ℝ} (c₁ c₂ : ℝ) (i : Fin 2)
    (h₁ : DifferentiableAt ℝ Ψ₁ p) (h₂ : DifferentiableAt ℝ Ψ₂ p) :
    coordPartial i (fun q ↦ c₁ • Ψ₁ q + c₂ • Ψ₂ q) p =
      c₁ • coordPartial i Ψ₁ p + c₂ • coordPartial i Ψ₂ p := by
  rw [coordPartial_add ((differentiableAt_slice' h₁ i).const_smul c₁)
    ((differentiableAt_slice' h₂ i).const_smul c₂), coordPartial_smul, coordPartial_smul]

private lemma secondPartial_add_const_smul' {m : ℕ} {Ψ₁ Ψ₂ : (Fin 2 → ℝ) → Fin m → ℝ}
    {p : Fin 2 → ℝ} (c₁ c₂ : ℝ) (i j : Fin 2)
    (h₁ : ContDiffAt ℝ 2 Ψ₁ p) (h₂ : ContDiffAt ℝ 2 Ψ₂ p) :
    secondPartial i j (fun q ↦ c₁ • Ψ₁ q + c₂ • Ψ₂ q) p =
      c₁ • secondPartial i j Ψ₁ p + c₂ • secondPartial i j Ψ₂ p := by
  have hev : coordPartial j (fun q ↦ c₁ • Ψ₁ q + c₂ • Ψ₂ q) =ᶠ[nhds p]
      fun q ↦ c₁ • coordPartial j Ψ₁ q + c₂ • coordPartial j Ψ₂ q := by
    filter_upwards [contDiffAt_differentiableAt_nhds' h₁,
      contDiffAt_differentiableAt_nhds' h₂] with q hq₁ hq₂
    exact coordPartial_add_const_smul' c₁ c₂ j hq₁ hq₂
  rw [secondPartial_def, coordPartial_congr_of_nhds hev,
    coordPartial_add ((coordPartial_slice_differentiableAt' h₁ i j).const_smul c₁)
      ((coordPartial_slice_differentiableAt' h₂ i j).const_smul c₂),
    coordPartial_smul, coordPartial_smul, ← secondPartial_def, ← secondPartial_def]

private lemma coordPartial_contDiffOn_open' {n m : ℕ} {U : Set (Fin 2 → ℝ)} (hU : IsOpen U)
    {f : (Fin 2 → ℝ) → Fin m → ℝ} (hf : ContDiffOn ℝ (n + 1 : ℕ) f U) (i : Fin 2) :
    ContDiffOn ℝ n (coordPartial i f) U := by
  have heq : ∀ p ∈ U, coordPartial i f p = fderivWithin ℝ f U p (Pi.single i 1) := fun p hp ↦ by
    have hdiff := (hf.contDiffAt (hU.mem_nhds hp)).differentiableAt (by simp)
    rw [fderivWithin_eq_fderiv (hU.uniqueDiffWithinAt hp) hdiff]
    exact coordPartial_eq_fderiv' hdiff i
  exact ((hf.fderivWithin hU.uniqueDiffOn (m := n) le_rfl).clm_apply contDiffOn_const).congr heq

private lemma diag2_inv' (a b : ℝ) (ha : a ≠ 0) (hb : b ≠ 0) :
    (Matrix.of ![![a, 0], ![0, b]])⁻¹ = Matrix.of ![![a⁻¹, 0], ![0, b⁻¹]] := by
  refine Matrix.inv_eq_right_inv ?_
  ext i j; rw [Matrix.mul_apply, Fin.sum_univ_two]
  fin_cases i <;> fin_cases j <;> simp [mul_inv_cancel₀ ha, mul_inv_cancel₀ hb]

private lemma paraconformal_firstFundForm_inv {m : ℕ} {ε : Fin m → ℝ}
    {X : (Fin 2 → ℝ) → Fin m → ℝ} {p : Fin 2 → ℝ}
    (hdiag : firstFundForm ε X p 0 0 = -firstFundForm ε X p 1 1)
    (horth : firstFundForm ε X p 0 1 = 0) (hg00 : firstFundForm ε X p 0 0 ≠ 0) :
    (firstFundForm ε X p)⁻¹ =
      Matrix.of ![![(firstFundForm ε X p 0 0)⁻¹, 0], ![0, -(firstFundForm ε X p 0 0)⁻¹]] := by
  set g00 := firstFundForm ε X p 0 0
  have hg11 : firstFundForm ε X p 1 1 = -g00 := by linarith
  have hg : firstFundForm ε X p = Matrix.of ![![g00, 0], ![0, -g00]] := by
    ext i j; fin_cases i <;> fin_cases j <;> simp only [Matrix.of_apply]
    · rfl
    · exact horth
    · exact (firstFundForm_comm ε X p 0 1).symm.trans horth
    · exact hg11
  rw [hg, diag2_inv' g00 (-g00) hg00 (neg_ne_zero.mpr hg00)]
  ext i j; fin_cases i <;> fin_cases j <;> simp

private lemma paraconformal_shapeOp_eq {m : ℕ} {ε : Fin m → ℝ}
    {X N : (Fin 2 → ℝ) → Fin m → ℝ} {p : Fin 2 → ℝ}
    (hdiag : firstFundForm ε X p 0 0 = -firstFundForm ε X p 1 1)
    (horth : firstFundForm ε X p 0 1 = 0) (hg00 : firstFundForm ε X p 0 0 ≠ 0) :
    shapeOp ε X N p =
      Matrix.of ![![(firstFundForm ε X p 0 0)⁻¹, 0], ![0, -(firstFundForm ε X p 0 0)⁻¹]] *
        secondFundForm ε X N p := by
  rw [shapeOp_def, paraconformal_firstFundForm_inv hdiag horth hg00]

private lemma paraconformal_secondFundForm_traceless {m : ℕ} {ε : Fin m → ℝ}
    {X N : (Fin 2 → ℝ) → Fin m → ℝ} {p : Fin 2 → ℝ}
    (hdiag : firstFundForm ε X p 0 0 = -firstFundForm ε X p 1 1)
    (horth : firstFundForm ε X p 0 1 = 0) (hg00 : firstFundForm ε X p 0 0 ≠ 0)
    (hN : IsUnitNormalAt ε X N p) (hH : meanCurv ε X N p = 0) :
    secondFundForm ε X N p 0 0 - secondFundForm ε X N p 1 1 = 0 := by
  have htr : (shapeOp ε X N p).trace = 0 := (meanCurv_eq_zero_iff (by decide) hN).mp hH
  rw [paraconformal_shapeOp_eq hdiag horth hg00, Matrix.trace, Fin.sum_univ_two] at htr
  dsimp only [Matrix.diag_apply] at htr
  rw [Matrix.mul_apply, Fin.sum_univ_two, Matrix.mul_apply, Fin.sum_univ_two] at htr
  simp only [Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one, zero_mul, add_zero,
    zero_add] at htr
  have hmul : (firstFundForm ε X p 0 0)⁻¹ *
      (secondFundForm ε X N p 0 0 - secondFundForm ε X N p 1 1) = 0 := by linarith
  exact (mul_eq_zero.mp hmul).resolve_left (inv_ne_zero hg00)

private lemma paraconformal_shapeOp_jsymm_traceless {m : ℕ} {ε : Fin m → ℝ}
    {X N : (Fin 2 → ℝ) → Fin m → ℝ} {p : Fin 2 → ℝ} (hX : ContDiffAt ℝ 2 X p)
    (hdiag : firstFundForm ε X p 0 0 = -firstFundForm ε X p 1 1)
    (horth : firstFundForm ε X p 0 1 = 0) (hg00 : firstFundForm ε X p 0 0 ≠ 0)
    (hN : IsUnitNormalAt ε X N p) (hH : meanCurv ε X N p = 0) :
    shapeOp ε X N p 0 1 = -shapeOp ε X N p 1 0 ∧
      shapeOp ε X N p 0 0 + shapeOp ε X N p 1 1 = 0 := by
  have hcomm := secondPartial_comm_of_contDiffAt hX 0 1
  refine ⟨?_, ?_⟩
  · rw [paraconformal_shapeOp_eq hdiag horth hg00]
    simp only [Matrix.mul_apply, Fin.sum_univ_two, Matrix.of_apply, Matrix.cons_val_zero,
      Matrix.cons_val_one, zero_mul, add_zero, zero_add, secondFundForm_apply, hcomm, neg_mul,
      neg_neg]
  · simpa [Matrix.trace, Matrix.diag, Fin.sum_univ_two] using
      (meanCurv_eq_zero_iff (by decide) hN).mp hH

end TimelikeDerivHelpers

/-! ### 2. Paracomplex Calculus and Wave Equation Characterization -/

section ParacomplexCalculus

private lemma omega_mul_split (x : SplitComplex ℝ) :
    QuadraticAlgebra.omega * x = ⟨x.im, x.re⟩ := by
  ext <;> simp [QuadraticAlgebra.re_mul, QuadraticAlgebra.im_mul]

/-- Split-complex (paracomplex) lift `p ↦ X(p) + τ X*(p)` into `Fin m → SplitComplex ℝ`. -/
noncomputable def splitComplexLift {m : ℕ} (X Xstar : (Fin 2 → ℝ) → Fin m → ℝ)
    (p : Fin 2 → ℝ) : Fin m → SplitComplex ℝ :=
  fun k ↦ ⟨X p k, Xstar p k⟩

/-- Definitional unfolding of `splitComplexLift`. -/
theorem splitComplexLift_def {m : ℕ} (X Xstar : (Fin 2 → ℝ) → Fin m → ℝ) (p : Fin 2 → ℝ) :
    splitComplexLift X Xstar p = fun k ↦ ⟨X p k, Xstar p k⟩ := by rfl

/-- Componentwise coordinate partial derivative of a `SplitComplex ℝ`-valued map. -/
noncomputable def paraPartial (i : Fin 2) {m : ℕ}
    (F : (Fin 2 → ℝ) → Fin m → SplitComplex ℝ) (p : Fin 2 → ℝ) : Fin m → SplitComplex ℝ :=
  fun k ↦ ⟨coordPartialScalar i (fun q ↦ (F q k).re) p,
    coordPartialScalar i (fun q ↦ (F q k).im) p⟩

/-- Definitional unfolding of `paraPartial`. -/
theorem paraPartial_def (i : Fin 2) {m : ℕ} (F : (Fin 2 → ℝ) → Fin m → SplitComplex ℝ)
    (p : Fin 2 → ℝ) :
    paraPartial i F p = fun k ↦ ⟨coordPartialScalar i (fun q ↦ (F q k).re) p,
      coordPartialScalar i (fun q ↦ (F q k).im) p⟩ := by rfl

/-- Paracomplex Wirtinger derivative `∂F/∂z = (1/2) (∂_u F + τ ∂_v F)`. -/
noncomputable def paracomplexDeriv {m : ℕ}
    (F : (Fin 2 → ℝ) → Fin m → SplitComplex ℝ) (p : Fin 2 → ℝ) : Fin m → SplitComplex ℝ :=
  fun k ↦ ((2 : ℝ)⁻¹ : ℝ) •
    (paraPartial 0 F p k + QuadraticAlgebra.omega * paraPartial 1 F p k)

/-- Definitional unfolding of `paracomplexDeriv`. -/
theorem paracomplexDeriv_def {m : ℕ} (F : (Fin 2 → ℝ) → Fin m → SplitComplex ℝ) (p : Fin 2 → ℝ) :
    paracomplexDeriv F p = fun k ↦ ((2 : ℝ)⁻¹ : ℝ) •
      (paraPartial 0 F p k + QuadraticAlgebra.omega * paraPartial 1 F p k) := by rfl

/-- Conjugate paracomplex Wirtinger derivative `∂F/∂\bar{z} = (1/2) (∂_u F - τ ∂_v F)`. -/
noncomputable def conjParacomplexDeriv {m : ℕ}
    (F : (Fin 2 → ℝ) → Fin m → SplitComplex ℝ) (p : Fin 2 → ℝ) : Fin m → SplitComplex ℝ :=
  fun k ↦ ((2 : ℝ)⁻¹ : ℝ) •
    (paraPartial 0 F p k - QuadraticAlgebra.omega * paraPartial 1 F p k)

/-- Definitional unfolding of `conjParacomplexDeriv`. -/
theorem conjParacomplexDeriv_def {m : ℕ} (F : (Fin 2 → ℝ) → Fin m → SplitComplex ℝ)
    (p : Fin 2 → ℝ) :
    conjParacomplexDeriv F p = fun k ↦ ((2 : ℝ)⁻¹ : ℝ) •
      (paraPartial 0 F p k - QuadraticAlgebra.omega * paraPartial 1 F p k) := by rfl

/-- A map `F : (Fin 2 → ℝ) → Fin m → SplitComplex ℝ` is paraholomorphic at `p` when its real
and paracomplex components are differentiable at `p` and `∂F/∂\bar{z}(p) = 0`. -/
def IsParaholomorphicAt {m : ℕ} (F : (Fin 2 → ℝ) → Fin m → SplitComplex ℝ)
    (p : Fin 2 → ℝ) : Prop :=
  (∀ k : Fin m, DifferentiableAt ℝ (fun q ↦ (F q k).re) p ∧
    DifferentiableAt ℝ (fun q ↦ (F q k).im) p) ∧
    conjParacomplexDeriv F p = 0

/-- Definitional unfolding of `IsParaholomorphicAt`. -/
theorem isParaholomorphicAt_def {m : ℕ} (F : (Fin 2 → ℝ) → Fin m → SplitComplex ℝ)
    (p : Fin 2 → ℝ) :
    IsParaholomorphicAt F p =
      ((∀ k : Fin m, DifferentiableAt ℝ (fun q ↦ (F q k).re) p ∧
        DifferentiableAt ℝ (fun q ↦ (F q k).im) p) ∧
        conjParacomplexDeriv F p = 0) := by rfl

@[simp, grind =] theorem isParaholomorphicAt_iff {m : ℕ}
    (F : (Fin 2 → ℝ) → Fin m → SplitComplex ℝ) (p : Fin 2 → ℝ) :
    IsParaholomorphicAt F p ↔
      (∀ k : Fin m, DifferentiableAt ℝ (fun q ↦ (F q k).re) p ∧
        DifferentiableAt ℝ (fun q ↦ (F q k).im) p) ∧
        conjParacomplexDeriv F p = 0 := by rfl

private lemma conjParacomplexDeriv_re {m : ℕ} (F : (Fin 2 → ℝ) → Fin m → SplitComplex ℝ)
    (p : Fin 2 → ℝ) (k : Fin m) :
    (conjParacomplexDeriv F p k).re =
      2⁻¹ * (coordPartialScalar 0 (fun q ↦ (F q k).re) p -
        coordPartialScalar 1 (fun q ↦ (F q k).im) p) := by
  simp [conjParacomplexDeriv, paraPartial, smul_eq_mul]

private lemma conjParacomplexDeriv_im {m : ℕ} (F : (Fin 2 → ℝ) → Fin m → SplitComplex ℝ)
    (p : Fin 2 → ℝ) (k : Fin m) :
    (conjParacomplexDeriv F p k).im =
      2⁻¹ * (coordPartialScalar 0 (fun q ↦ (F q k).im) p -
        coordPartialScalar 1 (fun q ↦ (F q k).re) p) := by
  simp [conjParacomplexDeriv, paraPartial, smul_eq_mul]

/-- Paracomplex Cauchy–Riemann equivalence: `X + τ X*` is paraholomorphic at `p` iff
`∂_0 X = ∂_1 X*` and `∂_1 X = ∂_0 X*` at `p`. -/
theorem isParaholomorphicAt_splitComplexLift_iff {m : ℕ}
    {X Xstar : (Fin 2 → ℝ) → Fin m → ℝ} {p : Fin 2 → ℝ}
    (hX : DifferentiableAt ℝ X p) (hXs : DifferentiableAt ℝ Xstar p) :
    IsParaholomorphicAt (splitComplexLift X Xstar) p ↔
      coordPartial 0 X p = coordPartial 1 Xstar p ∧
        coordPartial 1 X p = coordPartial 0 Xstar p := by
  have hdiff : ∀ k : Fin m, DifferentiableAt ℝ (fun q ↦ (splitComplexLift X Xstar q k).re) p ∧
      DifferentiableAt ℝ (fun q ↦ (splitComplexLift X Xstar q k).im) p := fun k ↦
    ⟨differentiableAt_pi.mp hX k, differentiableAt_pi.mp hXs k⟩
  constructor
  · intro ⟨_, h0⟩
    constructor <;> ext k
    · have hk := congrArg QuadraticAlgebra.re (congrFun h0 k)
      rw [conjParacomplexDeriv_re, Pi.zero_apply, QuadraticAlgebra.re_zero] at hk
      simp only [splitComplexLift] at hk
      rw [coordPartialScalar_eq_coordPartial' hX 0 k,
        coordPartialScalar_eq_coordPartial' hXs 1 k] at hk; linarith
    · have hk := congrArg QuadraticAlgebra.im (congrFun h0 k)
      rw [conjParacomplexDeriv_im, Pi.zero_apply, QuadraticAlgebra.im_zero] at hk
      simp only [splitComplexLift] at hk
      rw [coordPartialScalar_eq_coordPartial' hXs 0 k,
        coordPartialScalar_eq_coordPartial' hX 1 k] at hk; linarith
  · rintro ⟨h0, h1⟩; refine ⟨hdiff, ?_⟩
    ext k <;> [rw [conjParacomplexDeriv_re]; rw [conjParacomplexDeriv_im]] <;>
      simp only [splitComplexLift, Pi.zero_apply, QuadraticAlgebra.re_zero,
        QuadraticAlgebra.im_zero]
    · rw [coordPartialScalar_eq_coordPartial' hX 0 k, coordPartialScalar_eq_coordPartial' hXs 1 k,
        h0, sub_self, mul_zero]
    · rw [coordPartialScalar_eq_coordPartial' hXs 0 k, coordPartialScalar_eq_coordPartial' hX 1 k,
        h1, sub_self, mul_zero]

/-- Wave equation (`X_uu - X_vv = 0`) for any `C²` paraconformal timelike ZMC surface in a
`3`-dimensional nondegenerate pseudo-Euclidean space, holding for both timelike metric signs
(`firstFundForm ε X p 0 0 ≠ 0`). -/
theorem wave_of_paraconformal_timelike_zmc {ε : Fin 3 → ℝ} (hε : IsCausalSignVec ε)
    {X N : (Fin 2 → ℝ) → Fin 3 → ℝ} {p : Fin 2 → ℝ} (hX : ContDiffAt ℝ 2 X p)
    (hpara : ∀ᶠ q in nhds p, firstFundForm ε X q 0 0 = -firstFundForm ε X q 1 1 ∧
      firstFundForm ε X q 0 1 = 0)
    (hg00 : firstFundForm ε X p 0 0 ≠ 0)
    (hN : IsUnitNormalAt ε X N p) (hH : meanCurv ε X N p = 0) :
    secondPartial 0 0 X p - secondPartial 1 1 X p = 0 := by
  have hcomm := secondPartial_comm_of_contDiffAt hX 0 1
  have hd0 := fun i ↦ coordPartial_slice_differentiableAt' hX i 0
  have hd1 := fun i ↦ coordPartial_slice_differentiableAt' hX i 1
  have hdiag_ev : ∀ i : Fin 2, (fun t ↦ signedInner ε (coordPartial 0 X (Function.update p i t))
      (coordPartial 0 X (Function.update p i t)) +
      signedInner ε (coordPartial 1 X (Function.update p i t))
      (coordPartial 1 X (Function.update p i t))) =ᶠ[nhds (p i)] 0 := fun i ↦ by
    filter_upwards [(tendsto_update_nhds' p i).eventually hpara] with t ht
    simpa [firstFundForm_apply, eq_neg_iff_add_eq_zero] using ht.1
  have horth_ev : ∀ i : Fin 2, (fun t ↦ signedInner ε (coordPartial 0 X (Function.update p i t))
      (coordPartial 1 X (Function.update p i t))) =ᶠ[nhds (p i)] 0 := fun i ↦ by
    filter_upwards [(tendsto_update_nhds' p i).eventually hpara] with t ht; exact ht.2
  have hd_diag0 := ((hasDerivAt_signedInner ε (hd0 0).hasDerivAt (hd0 0).hasDerivAt).add
    (hasDerivAt_signedInner ε (hd1 0).hasDerivAt (hd1 0).hasDerivAt)).unique
    ((hasDerivAt_const (p 0) (0 : ℝ)).congr_of_eventuallyEq (hdiag_ev 0))
  have hd_orth1 := (hasDerivAt_signedInner ε (hd0 1).hasDerivAt (hd1 1).hasDerivAt).unique
    ((hasDerivAt_const (p 1) (0 : ℝ)).congr_of_eventuallyEq (horth_ev 1))
  have hd_orth0 := (hasDerivAt_signedInner ε (hd0 0).hasDerivAt (hd1 0).hasDerivAt).unique
    ((hasDerivAt_const (p 0) (0 : ℝ)).congr_of_eventuallyEq (horth_ev 0))
  have hd_diag1 := ((hasDerivAt_signedInner ε (hd0 1).hasDerivAt (hd0 1).hasDerivAt).add
    (hasDerivAt_signedInner ε (hd1 1).hasDerivAt (hd1 1).hasDerivAt)).unique
    ((hasDerivAt_const (p 1) (0 : ℝ)).congr_of_eventuallyEq (hdiag_ev 1))
  simp only [Function.update_eq_self, ← coordPartial_def, ← secondPartial_def]
    at hd_diag0 hd_orth1 hd_orth0 hd_diag1
  have hw0 : signedInner ε (secondPartial 0 0 X p - secondPartial 1 1 X p)
      (coordPartial 0 X p) = 0 := by
    rw [signedInner_sub_left]
    rw [signedInner_comm ε (coordPartial 0 X p) (secondPartial 0 0 X p),
      signedInner_comm ε (coordPartial 1 X p) (secondPartial 0 1 X p), hcomm] at hd_diag0
    rw [signedInner_comm ε (coordPartial 0 X p) (secondPartial 1 1 X p)] at hd_orth1
    linear_combination (hd_diag0 - 2 * hd_orth1) / 2
  have hw1 : signedInner ε (secondPartial 0 0 X p - secondPartial 1 1 X p)
      (coordPartial 1 X p) = 0 := by
    rw [signedInner_sub_left]
    rw [signedInner_comm ε (coordPartial 0 X p) (secondPartial 0 1 X p), hcomm] at hd_orth0
    rw [signedInner_comm ε (coordPartial 0 X p) (secondPartial 1 0 X p),
      signedInner_comm ε (coordPartial 1 X p) (secondPartial 1 1 X p)] at hd_diag1
    linear_combination hd_orth0 - hd_diag1 / 2
  have hparap := hpara.self_of_nhds
  set g00 := firstFundForm ε X p 0 0
  have hg11 : firstFundForm ε X p 1 1 = -g00 := by linarith [hparap.1]
  have hwN : signedInner ε (secondPartial 0 0 X p - secondPartial 1 1 X p) (N p) = 0 := by
    rw [signedInner_sub_left]
    exact paraconformal_secondFundForm_traceless hparap.1 hparap.2 hg00 hN hH
  set M : Matrix (Fin 3) (Fin 3) ℝ := Matrix.of ![coordPartial 0 X p, coordPartial 1 X p, N p]
  have hMij : ∀ i j : Fin 3, (M * Matrix.diagonal ε * Mᵀ) i j = signedInner ε (M i) (M j) := by
    intro i j; rw [Matrix.mul_apply]
    simp only [Matrix.mul_diagonal, Matrix.transpose_apply, signedInner_apply]
    exact Finset.sum_congr rfl fun k _ ↦ by ring
  have hMrow : ∀ i, M i = ![coordPartial 0 X p, coordPartial 1 X p, N p] i := fun _ ↦ rfl
  have hgram : M * Matrix.diagonal ε * Mᵀ =
      Matrix.diagonal ![g00, -g00, signedInner ε (N p) (N p)] := by
    have h00 : signedInner ε (coordPartial 0 X p) (coordPartial 0 X p) = g00 :=
      (firstFundForm_apply ε X p 0 0).symm
    have h11 : signedInner ε (coordPartial 1 X p) (coordPartial 1 X p) = -g00 :=
      (firstFundForm_apply ε X p 1 1).symm.trans hg11
    have h01 : signedInner ε (coordPartial 0 X p) (coordPartial 1 X p) = 0 :=
      (firstFundForm_apply ε X p 0 1).symm.trans hparap.2
    have h10 := (signedInner_comm ε _ _).trans h01
    have h0N := hN.orthogonal 0; have h1N := hN.orthogonal 1
    have hN0 := (signedInner_comm ε _ _).trans h0N; have hN1 := (signedInner_comm ε _ _).trans h1N
    ext i j; rw [hMij, hMrow, hMrow]; fin_cases i <;> fin_cases j <;>
      simp only [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk, Matrix.diagonal_apply, Fin.reduceEq,
        ↓reduceIte, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
        Matrix.head_cons, Matrix.tail_cons, h00, h11, h01, h10, h0N, h1N, hN0, hN1]
  have hMdet : M.det ≠ 0 := by
    intro h0; have hdet := congrArg Matrix.det hgram
    rw [Matrix.det_mul, Matrix.det_mul, Matrix.det_transpose, h0, zero_mul, zero_mul,
      Matrix.det_diagonal, Fin.prod_univ_three] at hdet
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two] at hdet
    exact absurd hdet.symm
      (mul_ne_zero (mul_ne_zero hg00 (neg_ne_zero.mpr hg00)) hN.signedInner_self_ne_zero)
  let w := secondPartial 0 0 X p - secondPartial 1 1 X p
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

/-- Paraholomorphicity of `∂X/∂z` for a `C²` map `X` is equivalent to `X_uu - X_vv = 0`. -/
theorem isParaholomorphicAt_paracomplexDeriv_iff_wave {m : ℕ}
    {X : (Fin 2 → ℝ) → Fin m → ℝ} {p : Fin 2 → ℝ} (hX : ContDiffAt ℝ 2 X p) :
    IsParaholomorphicAt (paracomplexDeriv (splitComplexLift X 0)) p ↔
      secondPartial 0 0 X p - secondPartial 1 1 X p = 0 := by
  have hre : ∀ k : Fin m, (fun q ↦ (paracomplexDeriv (splitComplexLift X 0) q k).re) =ᶠ[nhds p]
      fun q ↦ 2⁻¹ * coordPartial 0 X q k := fun k ↦ by
    filter_upwards [contDiffAt_differentiableAt_nhds' hX] with q hq
    simp [paracomplexDeriv, paraPartial, splitComplexLift, omega_mul_split, smul_eq_mul,
      coordPartialScalar_eq_coordPartial' hq]
  have him : ∀ k : Fin m, (fun q ↦ (paracomplexDeriv (splitComplexLift X 0) q k).im) =ᶠ[nhds p]
      fun q ↦ 2⁻¹ * coordPartial 1 X q k := fun k ↦ by
    filter_upwards [contDiffAt_differentiableAt_nhds' hX] with q hq
    simp [paracomplexDeriv, paraPartial, splitComplexLift, omega_mul_split, smul_eq_mul,
      coordPartialScalar_eq_coordPartial' hq]
  have hdiff : ∀ k : Fin m,
      DifferentiableAt ℝ (fun q ↦ (paracomplexDeriv (splitComplexLift X 0) q k).re) p ∧
      DifferentiableAt ℝ (fun q ↦ (paracomplexDeriv (splitComplexLift X 0) q k).im) p := fun k ↦
    ⟨((differentiableAt_pi.mp (coordPartial_differentiableAt' hX 0) k).const_mul
        2⁻¹).congr_of_eventuallyEq (hre k),
      ((differentiableAt_pi.mp (coordPartial_differentiableAt' hX 1) k).const_mul
        2⁻¹).congr_of_eventuallyEq (him k)⟩
  have hcomm := secondPartial_comm_of_contDiffAt hX 0 1
  have hc_re : ∀ k : Fin m,
      (conjParacomplexDeriv (paracomplexDeriv (splitComplexLift X 0)) p k).re =
        4⁻¹ * (secondPartial 0 0 X p k - secondPartial 1 1 X p k) := fun k ↦ by
    rw [conjParacomplexDeriv_re, coordPartialScalar_congr_of_nhds (hre k),
      coordPartialScalar_congr_of_nhds (him k), coordPartialScalar_smul, coordPartialScalar_smul,
      coordPartialScalar_eq_coordPartial' (coordPartial_differentiableAt' hX 0) 0 k,
      coordPartialScalar_eq_coordPartial' (coordPartial_differentiableAt' hX 1) 1 k,
      ← secondPartial_def, ← secondPartial_def]; ring
  have hc_im : ∀ k : Fin m,
      (conjParacomplexDeriv (paracomplexDeriv (splitComplexLift X 0)) p k).im = 0 := fun k ↦ by
    rw [conjParacomplexDeriv_im, coordPartialScalar_congr_of_nhds (him k),
      coordPartialScalar_congr_of_nhds (hre k), coordPartialScalar_smul, coordPartialScalar_smul,
      coordPartialScalar_eq_coordPartial' (coordPartial_differentiableAt' hX 1) 0 k,
      coordPartialScalar_eq_coordPartial' (coordPartial_differentiableAt' hX 0) 1 k,
      ← secondPartial_def, ← secondPartial_def, hcomm, sub_self, mul_zero]
  constructor
  · intro ⟨_, h0⟩; ext k
    have hk := congrArg QuadraticAlgebra.re (congrFun h0 k)
    rw [hc_re, Pi.zero_apply, QuadraticAlgebra.re_zero] at hk
    simp only [Pi.sub_apply, Pi.zero_apply]; linarith
  · intro hw; refine ⟨hdiff, ?_⟩
    ext k <;> [rw [hc_re]; rw [hc_im]]
    · have hk := congrFun hw k; simp only [Pi.sub_apply, Pi.zero_apply] at hk ⊢
      rw [hk, mul_zero]; rfl
    · simp

/-- Equivalence between zero mean curvature and paraholomorphicity of `∂X/∂z` for a `C²`
paraconformal timelike surface in `E₁³` (for both timelike signatures, `g 0 0 ≠ 0`). -/
theorem isParaholomorphicAt_paracomplexDeriv_iff_zmc {ε : Fin 3 → ℝ} (hε : IsCausalSignVec ε)
    {X N : (Fin 2 → ℝ) → Fin 3 → ℝ} {p : Fin 2 → ℝ} (hX : ContDiffAt ℝ 2 X p)
    (hpara : ∀ᶠ q in nhds p, firstFundForm ε X q 0 0 = -firstFundForm ε X q 1 1 ∧
      firstFundForm ε X q 0 1 = 0)
    (hg00 : firstFundForm ε X p 0 0 ≠ 0) (hN : IsUnitNormalAt ε X N p) :
    meanCurv ε X N p = 0 ↔ IsParaholomorphicAt (paracomplexDeriv (splitComplexLift X 0)) p := by
  rw [isParaholomorphicAt_paracomplexDeriv_iff_wave hX]
  constructor
  · exact wave_of_paraconformal_timelike_zmc hε hX hpara hg00 hN
  · intro hw
    have hisop := hpara.self_of_nhds
    rw [meanCurv_eq_zero_iff (by decide) hN,
      paraconformal_shapeOp_eq hisop.1 hisop.2 hg00, Matrix.trace, Fin.sum_univ_two]
    dsimp only [Matrix.diag_apply]
    rw [Matrix.mul_apply, Fin.sum_univ_two, Matrix.mul_apply, Fin.sum_univ_two]
    simp only [Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one, zero_mul, add_zero,
      zero_add, secondFundForm_apply]
    have hsub : signedInner ε (secondPartial 0 0 X p) (N p) -
        signedInner ε (secondPartial 1 1 X p) (N p) = 0 := by
      rw [← signedInner_sub_left, hw, signedInner_zero_left]
    linear_combination (firstFundForm ε X p 0 0)⁻¹ * hsub

end ParacomplexCalculus

/-! ### 3. Timelike Associate Surfaces and Hyperbolic Bonnet–Lie Transformation -/

section TimelikeAssociate

/-- The timelike associate surface family `X^θ(p) = cosh θ • X(p) + sinh θ • X*(p)`. -/
noncomputable def associateTimelike {m : ℕ}
    (X Xstar : (Fin 2 → ℝ) → Fin m → ℝ) (θ : ℝ) (p : Fin 2 → ℝ) : Fin m → ℝ :=
  Real.cosh θ • X p + Real.sinh θ • Xstar p

/-- Definitional unfolding of `associateTimelike`. -/
theorem associateTimelike_def {m : ℕ} (X Xstar : (Fin 2 → ℝ) → Fin m → ℝ)
    (θ : ℝ) (p : Fin 2 → ℝ) :
    associateTimelike X Xstar θ p = Real.cosh θ • X p + Real.sinh θ • Xstar p := by rfl

@[simp, grind =] theorem associateTimelike_zero {m : ℕ}
    (X Xstar : (Fin 2 → ℝ) → Fin m → ℝ) (p : Fin 2 → ℝ) :
    associateTimelike X Xstar 0 p = X p := by
  simp [associateTimelike]

/-- First coordinate partial of `associateTimelike`:
`∂_0 X^θ = cosh θ • ∂_0 X + sinh θ • ∂_1 X`. -/
theorem associateTimelike_coordPartial_zero {m : ℕ} {X Xstar : (Fin 2 → ℝ) → Fin m → ℝ}
    {p : Fin 2 → ℝ} (θ : ℝ) (hX : DifferentiableAt ℝ X p) (hXs : DifferentiableAt ℝ Xstar p)
    (hCR0 : coordPartial 0 Xstar p = coordPartial 1 X p) :
    coordPartial 0 (associateTimelike X Xstar θ) p =
      Real.cosh θ • coordPartial 0 X p + Real.sinh θ • coordPartial 1 X p := by
  change coordPartial 0 (fun q ↦ Real.cosh θ • X q + Real.sinh θ • Xstar q) p = _
  rw [coordPartial_add_const_smul' (Real.cosh θ) (Real.sinh θ) 0 hX hXs, hCR0]

/-- Second coordinate partial of `associateTimelike`:
`∂_1 X^θ = sinh θ • ∂_0 X + cosh θ • ∂_1 X`. -/
theorem associateTimelike_coordPartial_one {m : ℕ} {X Xstar : (Fin 2 → ℝ) → Fin m → ℝ}
    {p : Fin 2 → ℝ} (θ : ℝ) (hX : DifferentiableAt ℝ X p) (hXs : DifferentiableAt ℝ Xstar p)
    (hCR1 : coordPartial 1 Xstar p = coordPartial 0 X p) :
    coordPartial 1 (associateTimelike X Xstar θ) p =
      Real.sinh θ • coordPartial 0 X p + Real.cosh θ • coordPartial 1 X p := by
  change coordPartial 1 (fun q ↦ Real.cosh θ • X q + Real.sinh θ • Xstar q) p = _
  rw [coordPartial_add_const_smul' (Real.cosh θ) (Real.sinh θ) 1 hX hXs, hCR1, add_comm]

/-- Tangent planes of `X` and `associateTimelike X Xstar θ` coincide at `p`. -/
theorem associateTimelike_tangentSpan_eq {m : ℕ} {X Xstar : (Fin 2 → ℝ) → Fin m → ℝ}
    {p : Fin 2 → ℝ} (θ : ℝ) (hX : DifferentiableAt ℝ X p) (hXs : DifferentiableAt ℝ Xstar p)
    (hCR0 : coordPartial 0 Xstar p = coordPartial 1 X p)
    (hCR1 : coordPartial 1 Xstar p = coordPartial 0 X p) :
    Submodule.span ℝ (Set.range (tangentFrame (associateTimelike X Xstar θ) p)) =
      Submodule.span ℝ (Set.range (tangentFrame X p)) := by
  have hu := associateTimelike_coordPartial_zero θ hX hXs hCR0
  have hv := associateTimelike_coordPartial_one θ hX hXs hCR1
  have hch := Real.cosh_sq_sub_sinh_sq θ
  set S := Submodule.span ℝ (Set.range (tangentFrame (associateTimelike X Xstar θ) p))
  have hmem : ∀ i : Fin 2, tangentFrame X p i ∈ S := fun i ↦ by
    have h0 : tangentFrame (associateTimelike X Xstar θ) p 0 ∈ S := Submodule.subset_span ⟨0, rfl⟩
    have h1 : tangentFrame (associateTimelike X Xstar θ) p 1 ∈ S := Submodule.subset_span ⟨1, rfl⟩
    fin_cases i
    · have hid : tangentFrame X p 0 =
          Real.cosh θ • tangentFrame (associateTimelike X Xstar θ) p 0 -
            Real.sinh θ • tangentFrame (associateTimelike X Xstar θ) p 1 := by
        simp only [tangentFrame_apply, hu, hv, smul_add, smul_smul]
        ext k; simp only [Pi.sub_apply, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
        linear_combination -hch * coordPartial 0 X p k
      dsimp only; rw [Fin.zero_eta, hid]
      exact Submodule.sub_mem _ (Submodule.smul_mem _ _ h0) (Submodule.smul_mem _ _ h1)
    · have hid : tangentFrame X p 1 =
          -Real.sinh θ • tangentFrame (associateTimelike X Xstar θ) p 0 +
            Real.cosh θ • tangentFrame (associateTimelike X Xstar θ) p 1 := by
        simp only [tangentFrame_apply, hu, hv, smul_add, smul_smul]
        ext k; simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
        linear_combination -hch * coordPartial 1 X p k
      dsimp only; rw [Fin.mk_one, hid]
      exact Submodule.add_mem _ (Submodule.smul_mem _ _ h0) (Submodule.smul_mem _ _ h1)
  refine le_antisymm (Submodule.span_le.mpr (Set.range_subset_iff.mpr fun i ↦ ?_))
    (Submodule.span_le.mpr (Set.range_subset_iff.mpr hmem))
  have h0 : coordPartial 0 X p ∈ Submodule.span ℝ (Set.range (tangentFrame X p)) :=
    Submodule.subset_span ⟨0, rfl⟩
  have h1 : coordPartial 1 X p ∈ Submodule.span ℝ (Set.range (tangentFrame X p)) :=
    Submodule.subset_span ⟨1, rfl⟩
  fin_cases i <;>
    [change coordPartial 0 (associateTimelike X Xstar θ) p ∈ _;
     change coordPartial 1 (associateTimelike X Xstar θ) p ∈ _]
  · rw [hu]; exact Submodule.add_mem _ (Submodule.smul_mem _ _ h0) (Submodule.smul_mem _ _ h1)
  · rw [hv]; exact Submodule.add_mem _ (Submodule.smul_mem _ _ h0) (Submodule.smul_mem _ _ h1)

/-- Isometry of `associateTimelike` for paraconformal metrics (`g 0 0 = -g 1 1` and `g 0 1 = 0`).
Holds for both timelike metric signs. -/
theorem associateTimelike_firstFundForm {m : ℕ} (ε : Fin m → ℝ)
    {X Xstar : (Fin 2 → ℝ) → Fin m → ℝ} {p : Fin 2 → ℝ} (θ : ℝ)
    (hX : DifferentiableAt ℝ X p) (hXs : DifferentiableAt ℝ Xstar p)
    (hCR0 : coordPartial 0 Xstar p = coordPartial 1 X p)
    (hCR1 : coordPartial 1 Xstar p = coordPartial 0 X p)
    (hdiag : firstFundForm ε X p 0 0 = -firstFundForm ε X p 1 1)
    (horth : firstFundForm ε X p 0 1 = 0) :
    firstFundForm ε (associateTimelike X Xstar θ) p = firstFundForm ε X p := by
  have hu := associateTimelike_coordPartial_zero θ hX hXs hCR0
  have hv := associateTimelike_coordPartial_one θ hX hXs hCR1
  have h11 : signedInner ε (coordPartial 1 X p) (coordPartial 1 X p) =
      -signedInner ε (coordPartial 0 X p) (coordPartial 0 X p) := by
    have h0 : signedInner ε (coordPartial 0 X p) (coordPartial 0 X p) =
        -signedInner ε (coordPartial 1 X p) (coordPartial 1 X p) := hdiag
    linarith
  have h01 : signedInner ε (coordPartial 0 X p) (coordPartial 1 X p) = 0 := horth
  have h10 : signedInner ε (coordPartial 1 X p) (coordPartial 0 X p) = 0 :=
    (signedInner_comm ε _ _).trans h01
  have hch := Real.cosh_sq_sub_sinh_sq θ
  ext i j; fin_cases i <;> fin_cases j <;> dsimp only [Fin.zero_eta, Fin.mk_one] <;>
    rw [firstFundForm_apply, firstFundForm_apply]
  · rw [hu]; simp only [signedInner_add_left, signedInner_add_right, signedInner_smul_left,
      signedInner_smul_right, h01, h10, h11]
    linear_combination hch * signedInner ε (coordPartial 0 X p) (coordPartial 0 X p)
  · rw [hu, hv]; simp only [signedInner_add_left, signedInner_add_right, signedInner_smul_left,
      signedInner_smul_right, h01, h10, h11]; ring
  · rw [hv, hu]; simp only [signedInner_add_left, signedInner_add_right, signedInner_smul_left,
      signedInner_smul_right, h01, h10, h11]; ring
  · rw [hv]; simp only [signedInner_add_left, signedInner_add_right, signedInner_smul_left,
      signedInner_smul_right, h01, h10, h11]
    linear_combination -hch * signedInner ε (coordPartial 0 X p) (coordPartial 0 X p)

/-- Non-degeneracy is preserved by `associateTimelike` at a paraconformal point. -/
theorem associateTimelike_isNonDegenerateAt {m : ℕ} (ε : Fin m → ℝ)
    {X Xstar : (Fin 2 → ℝ) → Fin m → ℝ} {p : Fin 2 → ℝ} (θ : ℝ)
    (hX : DifferentiableAt ℝ X p) (hXs : DifferentiableAt ℝ Xstar p)
    (hCR0 : coordPartial 0 Xstar p = coordPartial 1 X p)
    (hCR1 : coordPartial 1 Xstar p = coordPartial 0 X p)
    (hdiag : firstFundForm ε X p 0 0 = -firstFundForm ε X p 1 1)
    (horth : firstFundForm ε X p 0 1 = 0) (hnd : IsNonDegenerateAt ε X p) :
    IsNonDegenerateAt ε (associateTimelike X Xstar θ) p := by
  rw [isNonDegenerateAt_iff, associateTimelike_firstFundForm ε θ hX hXs hCR0 hCR1 hdiag horth]
  exact hnd

/-- Unit normal / Gauss map invariance for `associateTimelike`. -/
theorem associateTimelike_isUnitNormalAt {m : ℕ} (ε : Fin m → ℝ)
    {X Xstar N : (Fin 2 → ℝ) → Fin m → ℝ} {p : Fin 2 → ℝ} (θ : ℝ)
    (hX : DifferentiableAt ℝ X p) (hXs : DifferentiableAt ℝ Xstar p)
    (hCR0 : coordPartial 0 Xstar p = coordPartial 1 X p)
    (hCR1 : coordPartial 1 Xstar p = coordPartial 0 X p)
    (hN : IsUnitNormalAt ε X N p) :
    IsUnitNormalAt ε (associateTimelike X Xstar θ) N p := by
  have hu := associateTimelike_coordPartial_zero θ hX hXs hCR0
  have hv := associateTimelike_coordPartial_one θ hX hXs hCR1
  refine ⟨hN.signedInner_sq_eq_one, fun i ↦ ?_⟩
  fin_cases i <;> dsimp only [Fin.zero_eta, Fin.mk_one] <;> [rw [hu]; rw [hv]] <;>
    rw [signedInner_add_left, signedInner_smul_left, signedInner_smul_left,
      hN.orthogonal 0, hN.orthogonal 1, mul_zero, mul_zero, add_zero]

/-- Exact second fundamental form transformation for `associateTimelike`:
`h^θ = G(θ) * h`, uniformly for both timelike metric signs (`firstFundForm ε X p 0 0 ≠ 0`). -/
theorem associateTimelike_secondFundForm {m : ℕ} (ε : Fin m → ℝ)
    {X Xstar N : (Fin 2 → ℝ) → Fin m → ℝ} {p : Fin 2 → ℝ} (θ : ℝ)
    (hX : ContDiffAt ℝ 2 X p) (hXs : ContDiffAt ℝ 2 Xstar p)
    (hCR_nhds : ∀ᶠ q in nhds p, coordPartial 0 Xstar q = coordPartial 1 X q ∧
      coordPartial 1 Xstar q = coordPartial 0 X q)
    (hdiag : firstFundForm ε X p 0 0 = -firstFundForm ε X p 1 1)
    (horth : firstFundForm ε X p 0 1 = 0) (hg00 : firstFundForm ε X p 0 0 ≠ 0)
    (hN : IsUnitNormalAt ε X N p) (hH : meanCurv ε X N p = 0) :
    secondFundForm ε (associateTimelike X Xstar θ) N p =
      hypRotMatrix θ * secondFundForm ε X N p := by
  have hcomm := secondPartial_comm_of_contDiffAt hX 0 1
  have htr := paraconformal_secondFundForm_traceless hdiag horth hg00 hN hH
  have hs0 : ∀ i : Fin 2, secondPartial i 0 Xstar p = secondPartial i 1 X p := fun i ↦ by
    rw [secondPartial_def, coordPartial_congr_of_nhds (hCR_nhds.mono fun _ h ↦ h.1),
      ← secondPartial_def]
  have hs1 : ∀ i : Fin 2, secondPartial i 1 Xstar p = secondPartial i 0 X p := fun i ↦ by
    rw [secondPartial_def, coordPartial_congr_of_nhds (hCR_nhds.mono fun _ h ↦ h.2),
      ← secondPartial_def]
  have h10 : secondFundForm ε X N p 1 0 = secondFundForm ε X N p 0 1 := by
    rw [secondFundForm_apply, secondFundForm_apply, hcomm]
  have h11 : secondFundForm ε X N p 1 1 = secondFundForm ε X N p 0 0 := by linarith
  change secondFundForm ε (fun q ↦ Real.cosh θ • X q + Real.sinh θ • Xstar q) N p = _
  ext i j
  rw [secondFundForm_apply, secondPartial_add_const_smul' (Real.cosh θ) (Real.sinh θ) i j hX hXs,
    signedInner_add_left, signedInner_smul_left, signedInner_smul_left,
    Matrix.mul_apply, Fin.sum_univ_two]
  fin_cases i <;> fin_cases j <;>
    simp only [Fin.zero_eta, Fin.mk_one, hs0, hs1,
      hypRotMatrix_00, hypRotMatrix_01, hypRotMatrix_10, hypRotMatrix_11]
  · rw [← secondFundForm_apply, ← secondFundForm_apply, h10]
  · rw [← secondFundForm_apply, ← secondFundForm_apply, h11]
  · rw [← secondFundForm_apply, ← secondFundForm_apply, h10, h11]; ring
  · rw [← secondFundForm_apply, ← secondFundForm_apply, h10]; ring

/-- Exact shape operator relation for `associateTimelike` in coordinates `{∂_u X^θ, ∂_v X^θ}`
(correcting `\eqref{aga}`): `A^θ_coord = G(-θ/2) A G(θ/2) = G(-θ) A`, holding uniformly for both
timelike metric signs (`firstFundForm ε X p 0 0 ≠ 0`). -/
theorem associateTimelike_shapeOp {m : ℕ} (ε : Fin m → ℝ)
    {X Xstar N : (Fin 2 → ℝ) → Fin m → ℝ} {p : Fin 2 → ℝ} (θ : ℝ)
    (hX : ContDiffAt ℝ 2 X p) (hXs : ContDiffAt ℝ 2 Xstar p)
    (hCR_nhds : ∀ᶠ q in nhds p, coordPartial 0 Xstar q = coordPartial 1 X q ∧
      coordPartial 1 Xstar q = coordPartial 0 X q)
    (hdiag : firstFundForm ε X p 0 0 = -firstFundForm ε X p 1 1)
    (horth : firstFundForm ε X p 0 1 = 0) (hg00 : firstFundForm ε X p 0 0 ≠ 0)
    (hN : IsUnitNormalAt ε X N p) (hH : meanCurv ε X N p = 0) :
    shapeOp ε (associateTimelike X Xstar θ) N p =
      hypRotMatrix (-θ) * shapeOp ε X N p ∧
    shapeOp ε (associateTimelike X Xstar θ) N p =
      hypRotMatrix (-θ / 2) * shapeOp ε X N p * hypRotMatrix (θ / 2) := by
  have hCRp := hCR_nhds.self_of_nhds
  have hgθ := associateTimelike_firstFundForm ε θ (hX.differentiableAt (by simp))
    (hXs.differentiableAt (by simp)) hCRp.1 hCRp.2 hdiag horth
  have hhθ := associateTimelike_secondFundForm ε θ hX hXs hCR_nhds hdiag horth hg00 hN hH
  have hcomm_mat :
      Matrix.of ![![(firstFundForm ε X p 0 0)⁻¹, 0], ![0, -(firstFundForm ε X p 0 0)⁻¹]] *
        hypRotMatrix θ =
      hypRotMatrix (-θ) *
        Matrix.of ![![(firstFundForm ε X p 0 0)⁻¹, 0], ![0, -(firstFundForm ε X p 0 0)⁻¹]] := by
    ext i j; fin_cases i <;> fin_cases j <;>
      simp [Matrix.mul_apply, Fin.sum_univ_two, hypRotMatrix_00, hypRotMatrix_01,
        hypRotMatrix_10, hypRotMatrix_11, mul_comm]
  have hs1 : shapeOp ε (associateTimelike X Xstar θ) N p =
      hypRotMatrix (-θ) * shapeOp ε X N p := by
    rw [shapeOp_def, hgθ, paraconformal_firstFundForm_inv hdiag horth hg00, hhθ,
      ← Matrix.mul_assoc, hcomm_mat, Matrix.mul_assoc,
      ← paraconformal_shapeOp_eq hdiag horth hg00]
  obtain ⟨hsym, htr⟩ := paraconformal_shapeOp_jsymm_traceless hX hdiag horth hg00 hN hH
  exact ⟨hs1, hs1.trans (hypRotMatrix_conj_traceless hsym htr θ)⟩

/-- Exact tangent-plane Weingarten relation in the shared `{X_u, X_v}` frame:
`G(θ) * shapeOp X^θ * G(-θ) = G(θ/2) * shapeOp X * G(-θ/2)`. -/
theorem associateTimelike_tangentShapeOp {m : ℕ} (ε : Fin m → ℝ)
    {X Xstar N : (Fin 2 → ℝ) → Fin m → ℝ} {p : Fin 2 → ℝ} (θ : ℝ)
    (hX : ContDiffAt ℝ 2 X p) (hXs : ContDiffAt ℝ 2 Xstar p)
    (hCR_nhds : ∀ᶠ q in nhds p, coordPartial 0 Xstar q = coordPartial 1 X q ∧
      coordPartial 1 Xstar q = coordPartial 0 X q)
    (hdiag : firstFundForm ε X p 0 0 = -firstFundForm ε X p 1 1)
    (horth : firstFundForm ε X p 0 1 = 0) (hg00 : firstFundForm ε X p 0 0 ≠ 0)
    (hN : IsUnitNormalAt ε X N p) (hH : meanCurv ε X N p = 0) :
    hypRotMatrix θ * shapeOp ε (associateTimelike X Xstar θ) N p * hypRotMatrix (-θ) =
      hypRotMatrix (θ / 2) * shapeOp ε X N p * hypRotMatrix (-θ / 2) := by
  obtain ⟨hs1, _⟩ := associateTimelike_shapeOp ε θ hX hXs hCR_nhds hdiag horth hg00 hN hH
  obtain ⟨hsym, htr⟩ := paraconformal_shapeOp_jsymm_traceless hX hdiag horth hg00 hN hH
  rw [hs1]; exact hypRotMatrix_tangent_conj_traceless hsym htr θ

/-- Preservation of zero mean curvature for `associateTimelike`, uniformly for both timelike
metric signs (`firstFundForm ε X p 0 0 ≠ 0`). -/
theorem associateTimelike_meanCurv_eq_zero {m : ℕ} (ε : Fin m → ℝ)
    {X Xstar N : (Fin 2 → ℝ) → Fin m → ℝ} {p : Fin 2 → ℝ} (θ : ℝ)
    (hX : ContDiffAt ℝ 2 X p) (hXs : ContDiffAt ℝ 2 Xstar p)
    (hCR_nhds : ∀ᶠ q in nhds p, coordPartial 0 Xstar q = coordPartial 1 X q ∧
      coordPartial 1 Xstar q = coordPartial 0 X q)
    (hdiag : firstFundForm ε X p 0 0 = -firstFundForm ε X p 1 1)
    (horth : firstFundForm ε X p 0 1 = 0) (hg00 : firstFundForm ε X p 0 0 ≠ 0)
    (hN : IsUnitNormalAt ε X N p) (hH : meanCurv ε X N p = 0) :
    meanCurv ε (associateTimelike X Xstar θ) N p = 0 := by
  have hCRp := hCR_nhds.self_of_nhds
  have hNθ := associateTimelike_isUnitNormalAt ε θ (hX.differentiableAt (by simp))
    (hXs.differentiableAt (by simp)) hCRp.1 hCRp.2 hN
  obtain ⟨hs1, _⟩ := associateTimelike_shapeOp ε θ hX hXs hCR_nhds hdiag horth hg00 hN hH
  obtain ⟨hsym, htr⟩ := paraconformal_shapeOp_jsymm_traceless hX hdiag horth hg00 hN hH
  rw [meanCurv_eq_zero_iff (by decide) hNθ, hs1, Matrix.trace, Fin.sum_univ_two]
  dsimp only [Matrix.diag_apply]
  rw [Matrix.mul_apply, Fin.sum_univ_two, Matrix.mul_apply, Fin.sum_univ_two]
  have hA11 : shapeOp ε X N p 1 1 = -shapeOp ε X N p 0 0 := eq_neg_of_add_eq_zero_right htr
  simp only [hypRotMatrix_00, hypRotMatrix_01, hypRotMatrix_10, hypRotMatrix_11,
    Real.cosh_neg, Real.sinh_neg, hsym, hA11]; ring

end TimelikeAssociate

/-! ### 4. Paraconjugate Existence on Rectangles and Twist Shift -/

section RectangularParaconjugateAndTwist

private lemma hasFDerivAt_integral_tail' {m : ℕ} {I J : Set ℝ} (hI : IsOpenInterval I)
    (hJ : IsOpenInterval J) {F : ℝ → ℝ → Fin m → ℝ}
    (hF : ContinuousOn F.uncurry (I ×ˢ J)) {p : Fin 2 → ℝ} (hp : p ∈ rectDomain I J) :
    HasFDerivAt (fun q : Fin 2 → ℝ ↦ ∫ t in (p 1)..(q 1), F (q 0) t)
      ((ContinuousLinearMap.proj (R := ℝ) (1 : Fin 2)).smulRight (F (p 0) (p 1))) p := by
  have hU : IsOpen (rectDomain I J) := isOpen_rectDomain hI.isOpen hJ.isOpen
  have hF_at : ContinuousAt F.uncurry (p 0, p 1) :=
    hF.continuousAt ((hI.isOpen.prod hJ.isOpen).mem_nhds ⟨hp.1, hp.2⟩)
  rw [hasFDerivAt_iff_isLittleO_nhds_zero, Asymptotics.isLittleO_iff]
  intro c hc
  obtain ⟨δ, hδpos, hδ⟩ := Metric.continuousAt_iff.mp hF_at c hc
  have hmem : {h : Fin 2 → ℝ | p + h ∈ rectDomain I J ∧ ‖h‖ < δ} ∈ nhds (0 : Fin 2 → ℝ) :=
    Filter.mem_of_superset (Filter.inter_mem ((hU.preimage (continuous_const.add
      continuous_id)).mem_nhds (by simpa using hp)) (Metric.ball_mem_nhds 0 hδpos))
      fun h ⟨h1, h2⟩ ↦ ⟨h1, by simpa [Metric.mem_ball, dist_zero_right] using h2⟩
  filter_upwards [hmem] with h ⟨hph, hhδ⟩
  have hint : IntervalIntegrable (fun t ↦ F ((p + h) 0) t) MeasureTheory.volume (p 1) ((p + h) 1) :=
    (hF.comp (continuous_const.prodMk continuous_id).continuousOn
      fun t ht ↦ ⟨hph.1, hJ.ordConnected.uIcc_subset hp.2 hph.2 ht⟩).intervalIntegrable
  have hconst : ((ContinuousLinearMap.proj (R := ℝ) (1 : Fin 2)).smulRight (F (p 0) (p 1))) h =
      ∫ _ in (p 1)..((p + h) 1), F (p 0) (p 1) := by
    rw [intervalIntegral.integral_const]; simp [Pi.add_apply]
  rw [intervalIntegral.integral_same, sub_zero, hconst,
    ← intervalIntegral.integral_sub hint intervalIntegrable_const]
  have hbound : ∀ t ∈ Set.uIoc (p 1) ((p + h) 1), ‖F ((p + h) 0) t - F (p 0) (p 1)‖ ≤ c := by
    intro t ht
    have ht_icc := Set.uIoc_subset_uIcc ht
    have hd0 : dist ((p + h) 0) (p 0) < δ := by
      rw [Real.dist_eq, Pi.add_apply, add_sub_cancel_left]
      exact lt_of_le_of_lt (norm_le_pi_norm h 0) hhδ
    have hd1 : dist t (p 1) < δ := by
      rw [Real.dist_eq]
      have hle : |t - p 1| ≤ |(p + h) 1 - p 1| := by
        rcases le_total (p 1) ((p + h) 1) with h1 | h1
        · rw [Set.uIcc_of_le h1] at ht_icc; rw [abs_of_nonneg (by linarith [ht_icc.1]),
            abs_of_nonneg (by linarith)]; linarith [ht_icc.2]
        · rw [Set.uIcc_of_ge h1] at ht_icc; rw [abs_of_nonpos (by linarith [ht_icc.2]),
            abs_of_nonpos (by linarith)]; linarith [ht_icc.1]
      have hlt : |(p + h) 1 - p 1| < δ := by
        simpa [Pi.add_apply, Real.norm_eq_abs] using lt_of_le_of_lt (norm_le_pi_norm h 1) hhδ
      exact hle.trans_lt hlt
    have hdist : dist ((p + h) 0, t) (p 0, p 1) < δ := max_lt hd0 hd1
    exact (hδ hdist).le
  calc ‖∫ t in (p 1)..((p + h) 1), (F ((p + h) 0) t - F (p 0) (p 1))‖
      ≤ c * |(p + h) 1 - p 1| := intervalIntegral.norm_integral_le_of_norm_le_const hbound
    _ = c * ‖h 1‖ := by simp [Pi.add_apply, Real.norm_eq_abs]
    _ ≤ c * ‖h‖ := mul_le_mul_of_nonneg_left (norm_le_pi_norm h 1) hc.le

/-- Existence of a `C³` paraconjugate on a rectangular domain `I × J`: if `X` is `C³` on
`rectDomain I J` and satisfies the wave equation `X_uu - X_vv = 0`, then there exists a `C³` map
`Xstar` on `rectDomain I J` satisfying `∂_0 Xstar = ∂_1 X` and `∂_1 Xstar = ∂_0 X`. -/
theorem exists_paraconjugate_on_rectDomain {m : ℕ} {X : (Fin 2 → ℝ) → Fin m → ℝ} {I J : Set ℝ}
    (hI : IsOpenInterval I) (hJ : IsOpenInterval J)
    (hX : ContDiffOn ℝ 3 X (rectDomain I J))
    (hwave : ∀ p ∈ rectDomain I J, secondPartial 0 0 X p - secondPartial 1 1 X p = 0) :
    ∃ Xstar : (Fin 2 → ℝ) → Fin m → ℝ,
      ContDiffOn ℝ 3 Xstar (rectDomain I J) ∧
        ∀ p ∈ rectDomain I J,
          coordPartial 0 Xstar p = coordPartial 1 X p ∧
            coordPartial 1 Xstar p = coordPartial 0 X p := by
  obtain ⟨u₀, hu₀⟩ := hI.nonempty
  obtain ⟨v₀, hv₀⟩ := hJ.nonempty
  set U := rectDomain I J
  have hU : IsOpen U := isOpen_rectDomain hI.isOpen hJ.isOpen
  have hX0 : ContDiffOn ℝ 2 (coordPartial 0 X) U := coordPartial_contDiffOn_open' hU (n := 2) hX 0
  have hX1 : ContDiffOn ℝ 2 (coordPartial 1 X) U := coordPartial_contDiffOn_open' hU (n := 2) hX 1
  have hX11 : ContDiffOn ℝ 1 (secondPartial 1 1 X) U :=
    coordPartial_contDiffOn_open' hU (n := 1) hX1 1
  set F : ℝ → ℝ → Fin m → ℝ := fun u t ↦ coordPartial 0 X (uvVec u t)
  have hF_cd : ContDiffOn ℝ 2 F.uncurry (I ×ˢ J) :=
    hX0.comp contDiff_uvVec.contDiffOn fun q hq ↦ ⟨hq.1, hq.2⟩
  set Xstar : (Fin 2 → ℝ) → Fin m → ℝ := fun p ↦
    (∫ s in u₀..(p 0), coordPartial 1 X (uvVec s v₀)) + (∫ t in v₀..(p 1), F (p 0) t)
  set L : (Fin 2 → ℝ) → (Fin 2 → ℝ) →L[ℝ] Fin m → ℝ := fun p ↦
    (ContinuousLinearMap.proj (R := ℝ) (0 : Fin 2)).smulRight (coordPartial 1 X p) +
      (ContinuousLinearMap.proj (R := ℝ) (1 : Fin 2)).smulRight (coordPartial 0 X p)
  have hfd : ∀ p ∈ U, HasFDerivAt Xstar (L p) p := by
    intro p hp
    have hT1 : HasFDerivAt (fun q : Fin 2 → ℝ ↦ ∫ s in u₀..(q 0), coordPartial 1 X (uvVec s v₀))
        ((ContinuousLinearMap.proj (R := ℝ) (0 : Fin 2)).smulRight
          (coordPartial 1 X (uvVec (p 0) v₀))) p := by
      have hg1_cont : ContinuousOn (fun s ↦ coordPartial 1 X (uvVec s v₀)) I :=
        hX1.continuousOn.comp (contDiff_uvVec_left (n := 1) v₀).continuous.continuousOn
          fun s hs ↦ ⟨hs, hv₀⟩
      have hd1 := intervalIntegral.integral_hasDerivAt_right
        ((hg1_cont.mono (hI.ordConnected.uIcc_subset hu₀ hp.1)).intervalIntegrable)
        (hg1_cont.stronglyMeasurableAtFilter (μ := MeasureTheory.volume) hI.isOpen (p 0) hp.1)
        (hg1_cont.continuousAt (hI.isOpen.mem_nhds hp.1))
      have hcomp := hd1.hasFDerivAt.comp p
        (ContinuousLinearMap.proj (R := ℝ) (0 : Fin 2)).hasFDerivAt
      exact hcomp.congr_fderiv (by ext w k; simp)
    have hT2 : HasFDerivAt (fun q : Fin 2 → ℝ ↦ ∫ t in v₀..(p 1), F (q 0) t)
        ((ContinuousLinearMap.proj (R := ℝ) (0 : Fin 2)).smulRight
          (coordPartial 1 X p - coordPartial 1 X (uvVec (p 0) v₀))) p := by
      have hsubJ : Set.uIcc v₀ (p 1) ⊆ J := hJ.ordConnected.uIcc_subset hv₀ hp.2
      have hparam := intervalIntegral.hasFDerivAt_integral_of_contDiffOn (μ := MeasureTheory.volume)
        (hI.isOpen.mem_nhds hp.1) ((hF_cd.of_le (by decide)).mono (Set.prod_mono_right hsubJ))
      have hfderiv_eq : ∀ t ∈ Set.uIcc v₀ (p 1),
          fderiv ℝ (fun y ↦ F y t) (p 0) =
            ContinuousLinearMap.smulRightL ℝ ℝ (Fin m → ℝ) (1 : ℝ →L[ℝ] ℝ)
              (secondPartial 0 0 X (uvVec (p 0) t)) := by
        intro t ht
        have hmem : uvVec (p 0) t ∈ U := ⟨hp.1, hsubJ ht⟩
        have hdiff0 : DifferentiableAt ℝ (coordPartial 0 X) (uvVec (p 0) t) :=
          (hX0.contDiffAt (hU.mem_nhds hmem)).differentiableAt (by simp)
        have hhd : HasDerivAt (fun y ↦ F y t) (secondPartial 0 0 X (uvVec (p 0) t)) (p 0) := by
          have h1 : HasDerivAt (fun y ↦ coordPartial 0 X (Function.update (uvVec (p 0) t) 0 y))
              (secondPartial 0 0 X (uvVec (p 0) t)) (p 0) := by
            simpa [secondPartial_def, coordPartial_def, uvVec_zero] using
              (differentiableAt_slice' hdiff0 0).hasDerivAt
          simpa [F, update_uvVec_zero] using h1
        rw [hhd.hasFDerivAt.fderiv]; rfl
      have hhint : IntervalIntegrable (fun t ↦ secondPartial 0 0 X (uvVec (p 0) t))
          MeasureTheory.volume v₀ (p 1) :=
        ((coordPartial_contDiffOn_open' hU (n := 1) hX0 0).continuousOn.comp
          (contDiff_uvVec_right (n := 1) (p 0)).continuous.continuousOn
          fun t ht ↦ ⟨hp.1, hsubJ ht⟩).intervalIntegrable
      have hcomm_int : (∫ t in v₀..(p 1), fderiv ℝ (fun y ↦ F y t) (p 0)) =
          ContinuousLinearMap.smulRightL ℝ ℝ (Fin m → ℝ) (1 : ℝ →L[ℝ] ℝ)
            (∫ t in v₀..(p 1), secondPartial 0 0 X (uvVec (p 0) t)) := by
        rw [intervalIntegral.integral_congr hfderiv_eq]
        exact (ContinuousLinearMap.smulRightL ℝ ℝ (Fin m → ℝ)
          (1 : ℝ →L[ℝ] ℝ)).intervalIntegral_comp_comm hhint
      have hint_val : (∫ t in v₀..(p 1), secondPartial 0 0 X (uvVec (p 0) t)) =
          coordPartial 1 X p - coordPartial 1 X (uvVec (p 0) v₀) := by
        have heq11 : ∀ t ∈ Set.uIcc v₀ (p 1),
            secondPartial 0 0 X (uvVec (p 0) t) = secondPartial 1 1 X (uvVec (p 0) t) :=
          fun t ht ↦ sub_eq_zero.mp (hwave (uvVec (p 0) t) ⟨hp.1, hsubJ ht⟩)
        rw [intervalIntegral.integral_congr heq11]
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
              (differentiableAt_slice' hdiff1 1).hasDerivAt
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
      simpa [F, uvVec_eq] using hasFDerivAt_integral_tail' hI hJ hF_cd.continuousOn hp
    have hev : Xstar =ᶠ[nhds p] fun q ↦
        (∫ s in u₀..(q 0), coordPartial 1 X (uvVec s v₀)) +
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
    refine ((hT1.add (hT2.add hT3)).congr_of_eventuallyEq hev).congr_fderiv ?_
    ext w k
    simp only [L, add_apply, ContinuousLinearMap.smulRight_apply,
      ContinuousLinearMap.proj_apply, Pi.sub_apply, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
    ring
  have hCR : ∀ p ∈ U, coordPartial 0 Xstar p = coordPartial 1 X p ∧
      coordPartial 1 Xstar p = coordPartial 0 X p := fun p hp ↦
    ⟨by rw [coordPartial_eq_fderiv' (hfd p hp).differentiableAt 0, (hfd p hp).fderiv]
        ext k; simp [L],
     by rw [coordPartial_eq_fderiv' (hfd p hp).differentiableAt 1, (hfd p hp).fderiv]
        ext k; simp [L]⟩
  have hcd3 : ContDiffOn ℝ 3 Xstar U := by
    rw [show (3 : WithTop ℕ∞) = (2 : ℕ∞) + 1 by decide,
      contDiffOn_succ_iff_fderivWithin hU.uniqueDiffOn]
    refine ⟨fun p hp ↦ (hfd p hp).differentiableAt.differentiableWithinAt, by simp, ?_⟩
    have hL_cd : ContDiffOn ℝ 2 L U :=
      ((ContinuousLinearMap.smulRightL ℝ (Fin 2 → ℝ) (Fin m → ℝ)
        (ContinuousLinearMap.proj (R := ℝ) (0 : Fin 2))).contDiff.comp_contDiffOn hX1).add
        ((ContinuousLinearMap.smulRightL ℝ (Fin 2 → ℝ) (Fin m → ℝ)
          (ContinuousLinearMap.proj (R := ℝ) (1 : Fin 2))).contDiff.comp_contDiffOn hX0)
    refine hL_cd.congr fun p hp ↦ ?_
    rw [fderivWithin_eq_fderiv (hU.uniqueDiffWithinAt hp) (hfd p hp).differentiableAt,
      (hfd p hp).fderiv]
  exact ⟨Xstar, hcd3, hCR⟩

/-- Passing to the timelike associate surface `X^θ` preserves `HasTwistOn` (for both timelike
metric signatures `δ * ε = -1`), shifts the twist angle from `α(v)` to `α(v) + θ / 2`, and
preserves zero mean curvature. -/
theorem associateTimelike_hasTwistOn {X Xstar N : (Fin 2 → ℝ) → Fin 3 → ℝ}
    {I J : Set ℝ} {ρ α lam1 lam2 : ℝ → ℝ} {δ ε : ℝ} (hδε : δ * ε = -1)
    (h : HasTwistOn X N I J ρ δ ε α lam1 lam2)
    (hH : ∀ p ∈ rectDomain I J, meanCurv minkowski3Sign X N p = 0)
    (hXs : ContDiffOn ℝ 3 Xstar (rectDomain I J))
    (hCR : ∀ p ∈ rectDomain I J,
      coordPartial 0 Xstar p = coordPartial 1 X p ∧
        coordPartial 1 Xstar p = coordPartial 0 X p)
    (θ : ℝ) :
    HasTwistOn (associateTimelike X Xstar θ) N I J ρ δ ε (fun v ↦ α v + θ / 2) lam1 lam2 ∧
      ∀ p ∈ rectDomain I J, meanCurv minkowski3Sign (associateTimelike X Xstar θ) N p = 0 := by
  have hrot := h.isIntrinsicRotational
  have hU : IsOpen (rectDomain I J) := hrot.isOpen_rectDomain
  have hδε_ne1 : δ * ε ≠ 1 := by linarith
  have hε_eq : ε = -δ := by
    rcases hrot.delta_eps_cases with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> linarith
  have hδ_ne : δ ≠ 0 := by intro h0; rw [h0, zero_mul] at hδε; norm_num at hδε
  have hXθ_cd : ContDiffOn ℝ 3 (associateTimelike X Xstar θ) (rectDomain I J) :=
    (hrot.contDiffOn_X.const_smul (Real.cosh θ)).add (hXs.const_smul (Real.sinh θ))
  have hpt : ∀ p ∈ rectDomain I J,
      firstFundForm minkowski3Sign (associateTimelike X Xstar θ) p =
        (ρ (p 0)) ^ 2 • Matrix.diagonal ![δ, ε] ∧
      IsUnitNormalAt minkowski3Sign (associateTimelike X Xstar θ) N p ∧
      shapeOp minkowski3Sign (associateTimelike X Xstar θ) N p =
        hypRotMatrix (-(α (p 1) + θ / 2)) * Matrix.diagonal ![lam1 (p 0), lam2 (p 0)] *
          hypRotMatrix (α (p 1) + θ / 2) ∧
      meanCurv minkowski3Sign (associateTimelike X Xstar θ) N p = 0 := by
    intro p hp
    have hX2 : ContDiffAt ℝ 2 X p :=
      (hrot.contDiffOn_X.of_le (by decide)).contDiffAt (hU.mem_nhds hp)
    have hXs2 : ContDiffAt ℝ 2 Xstar p := (hXs.of_le (by decide)).contDiffAt (hU.mem_nhds hp)
    have hXdiff := hX2.differentiableAt (by simp); have hXsdiff := hXs2.differentiableAt (by simp)
    have hCR_nhds : ∀ᶠ q in nhds p, coordPartial 0 Xstar q = coordPartial 1 X q ∧
        coordPartial 1 Xstar q = coordPartial 0 X q :=
      Filter.eventually_of_mem (hU.mem_nhds hp) hCR
    have hg := hrot.firstFundForm_eq hp
    have hdiag : firstFundForm minkowski3Sign X p 0 0 = -firstFundForm minkowski3Sign X p 1 1 := by
      rw [hg, hε_eq]; simp
    have horth : firstFundForm minkowski3Sign X p 0 1 = 0 := by rw [hg]; simp
    have hg00 : firstFundForm minkowski3Sign X p 0 0 ≠ 0 := by
      rw [hg]; simp [mul_ne_zero (pow_ne_zero 2 (hrot.rho_pos hp.1).ne') hδ_ne]
    have hfg : firstFundForm minkowski3Sign (associateTimelike X Xstar θ) p =
        (ρ (p 0)) ^ 2 • Matrix.diagonal ![δ, ε] := by
      rw [associateTimelike_firstFundForm minkowski3Sign θ hXdiff hXsdiff (hCR p hp).1
        (hCR p hp).2 hdiag horth, hg]
    have hNθ := associateTimelike_isUnitNormalAt minkowski3Sign θ hXdiff hXsdiff
      (hCR p hp).1 (hCR p hp).2 (h.isUnitNormalAt hp)
    have hsh := (associateTimelike_shapeOp minkowski3Sign θ hX2 hXs2 hCR_nhds hdiag horth
      hg00 (h.isUnitNormalAt hp) (hH p hp)).2
    have hsh_eq : shapeOp minkowski3Sign (associateTimelike X Xstar θ) N p =
        hypRotMatrix (-(α (p 1) + θ / 2)) * Matrix.diagonal ![lam1 (p 0), lam2 (p 0)] *
          hypRotMatrix (α (p 1) + θ / 2) := by
      rw [hsh, h.shapeOp_eq hp]; simp only [hδε_ne1, ↓reduceIte]
      rw [Matrix.mul_assoc, Matrix.mul_assoc, ← hypRotMatrix_add (α (p 1)) (θ / 2),
        ← Matrix.mul_assoc (hypRotMatrix (-θ / 2)), ← Matrix.mul_assoc (hypRotMatrix (-θ / 2)),
        ← hypRotMatrix_add (-θ / 2) (-α (p 1))]
      congr 2; ring
    have hHθ := associateTimelike_meanCurv_eq_zero minkowski3Sign θ hX2 hXs2 hCR_nhds
      hdiag horth hg00 (h.isUnitNormalAt hp) (hH p hp)
    exact ⟨hfg, hNθ, hsh_eq, hHθ⟩
  refine ⟨⟨⟨hrot.isOpenInterval_left, hrot.isOpenInterval_right, hXθ_cd, hrot.contDiffOn_rho,
    fun u hu ↦ hrot.rho_pos hu, hrot.delta_sq_eq_one, hrot.eps_sq_eq_one, hrot.not_both_neg_one,
    fun p hp ↦ (hpt p hp).1⟩,
    fun p hp ↦ (hpt p hp).2.1, h.contDiffOn_N, h.contDiff_alpha.add contDiff_const,
    fun p hp ↦ by simp only [hδε_ne1, ↓reduceIte]; exact (hpt p hp).2.2.1⟩,
    fun p hp ↦ (hpt p hp).2.2.2⟩

/-- Existence of a `C³` paraconjugate on `rectDomain I J` shifting the twist of any timelike ZMC
intrinsic rotational surface (of either timelike signature `δ * ε = -1`) from `α(v)` to
`α(v) + θ / 2`. -/
theorem exists_associateTimelike_hasTwistOn_shift {X N : (Fin 2 → ℝ) → Fin 3 → ℝ}
    {I J : Set ℝ} {ρ α lam1 lam2 : ℝ → ℝ} {δ ε : ℝ} (hδε : δ * ε = -1)
    (h : HasTwistOn X N I J ρ δ ε α lam1 lam2)
    (hH : ∀ p ∈ rectDomain I J, meanCurv minkowski3Sign X N p = 0)
    (θ : ℝ) :
    ∃ Xstar : (Fin 2 → ℝ) → Fin 3 → ℝ,
      ContDiffOn ℝ 3 Xstar (rectDomain I J) ∧
        (∀ p ∈ rectDomain I J,
          coordPartial 0 Xstar p = coordPartial 1 X p ∧
            coordPartial 1 Xstar p = coordPartial 0 X p) ∧
        HasTwistOn (associateTimelike X Xstar θ) N I J ρ δ ε
          (fun v ↦ α v + θ / 2) lam1 lam2 ∧
        ∀ p ∈ rectDomain I J,
          meanCurv minkowski3Sign (associateTimelike X Xstar θ) N p = 0 := by
  have hrot := h.isIntrinsicRotational
  have hU : IsOpen (rectDomain I J) := hrot.isOpen_rectDomain
  have hε_eq : ε = -δ := by
    rcases hrot.delta_eps_cases with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> linarith
  have hδ_ne : δ ≠ 0 := by intro h0; rw [h0, zero_mul] at hδε; norm_num at hδε
  have hwave : ∀ p ∈ rectDomain I J, secondPartial 0 0 X p - secondPartial 1 1 X p = 0 := by
    intro p hp
    have hX2 : ContDiffAt ℝ 2 X p :=
      (hrot.contDiffOn_X.of_le (by decide)).contDiffAt (hU.mem_nhds hp)
    have hpara : ∀ᶠ q in nhds p, firstFundForm minkowski3Sign X q 0 0 =
        -firstFundForm minkowski3Sign X q 1 1 ∧ firstFundForm minkowski3Sign X q 0 1 = 0 := by
      filter_upwards [hU.mem_nhds hp] with q hq
      have hgq := hrot.firstFundForm_eq hq; exact ⟨by rw [hgq, hε_eq]; simp, by rw [hgq]; simp⟩
    have hg00 : firstFundForm minkowski3Sign X p 0 0 ≠ 0 := by
      rw [hrot.firstFundForm_eq hp]
      simp [mul_ne_zero (pow_ne_zero 2 (hrot.rho_pos hp.1).ne') hδ_ne]
    exact wave_of_paraconformal_timelike_zmc isCausalSignVec_minkowski3Sign
      hX2 hpara hg00 (h.isUnitNormalAt hp) (hH p hp)
  obtain ⟨Xstar, hXs, hCR⟩ := exists_paraconjugate_on_rectDomain hrot.isOpenInterval_left
    hrot.isOpenInterval_right hrot.contDiffOn_X hwave
  obtain ⟨htwist, hHθ⟩ := associateTimelike_hasTwistOn hδε h hH hXs hCR θ
  exact ⟨Xstar, hXs, hCR, htwist, hHθ⟩

/-- Section 3 zero-shift reduction for timelike ZMC intrinsic rotational surfaces (of either
timelike signature `δ * ε = -1`): any timelike ZMC surface with affine twist `α(v) = a * v + c`
admits a `C³` paraconjugate `Xstar` on `rectDomain I J` such that
`Y := associateTimelike X Xstar (-2 * c)` has twist `v ↦ a * v`, zero mean curvature, and a `C³`
paraconjugate `Ystar` recovering `X = associateTimelike Y Ystar (2 * c)`. -/
theorem exists_associateTimelike_zero_shift {X N : (Fin 2 → ℝ) → Fin 3 → ℝ}
    {I J : Set ℝ} {ρ lam1 lam2 : ℝ → ℝ} {δ ε a c : ℝ} (hδε : δ * ε = -1)
    (h : HasTwistOn X N I J ρ δ ε (fun v ↦ a * v + c) lam1 lam2)
    (hH : ∀ p ∈ rectDomain I J, meanCurv minkowski3Sign X N p = 0) :
    ∃ (Xstar Ystar : (Fin 2 → ℝ) → Fin 3 → ℝ),
      let Y := associateTimelike X Xstar (-2 * c)
      ContDiffOn ℝ 3 Xstar (rectDomain I J) ∧
        (∀ p ∈ rectDomain I J,
          coordPartial 0 Xstar p = coordPartial 1 X p ∧
            coordPartial 1 Xstar p = coordPartial 0 X p) ∧
        HasTwistOn Y N I J ρ δ ε (fun v ↦ a * v) lam1 lam2 ∧
        (∀ p ∈ rectDomain I J, meanCurv minkowski3Sign Y N p = 0) ∧
        ContDiffOn ℝ 3 Ystar (rectDomain I J) ∧
        (∀ p ∈ rectDomain I J,
          coordPartial 0 Ystar p = coordPartial 1 Y p ∧
            coordPartial 1 Ystar p = coordPartial 0 Y p) ∧
        X = associateTimelike Y Ystar (2 * c) := by
  obtain ⟨Xstar, hXs, hCR, htwist, hHY⟩ :=
    exists_associateTimelike_hasTwistOn_shift hδε h hH (-2 * c)
  have hα : (fun v : ℝ ↦ (a * v + c) + (-2 * c) / 2) = fun v ↦ a * v := by funext v; ring
  rw [hα] at htwist
  set Y := associateTimelike X Xstar (-2 * c)
  set Ystar := associateTimelike Xstar X (-2 * c)
  have hrot := h.isIntrinsicRotational
  have hU : IsOpen (rectDomain I J) := hrot.isOpen_rectDomain
  have hYs_cd : ContDiffOn ℝ 3 Ystar (rectDomain I J) :=
    (hXs.const_smul (Real.cosh (-2 * c))).add (hrot.contDiffOn_X.const_smul (Real.sinh (-2 * c)))
  have hCR_Y : ∀ p ∈ rectDomain I J,
      coordPartial 0 Ystar p = coordPartial 1 Y p ∧
        coordPartial 1 Ystar p = coordPartial 0 Y p := by
    intro p hp
    have hXd : DifferentiableAt ℝ X p :=
      (hrot.contDiffOn_X.contDiffAt (hU.mem_nhds hp)).differentiableAt (by simp)
    have hXsd : DifferentiableAt ℝ Xstar p :=
      (hXs.contDiffAt (hU.mem_nhds hp)).differentiableAt (by simp)
    have hY0 := associateTimelike_coordPartial_zero (-2 * c) hXd hXsd (hCR p hp).1
    have hY1 := associateTimelike_coordPartial_one (-2 * c) hXd hXsd (hCR p hp).2
    constructor
    · change coordPartial 0 (fun q ↦ Real.cosh (-2 * c) • Xstar q +
          Real.sinh (-2 * c) • X q) p = _
      rw [coordPartial_add_const_smul' (Real.cosh (-2 * c)) (Real.sinh (-2 * c)) 0 hXsd hXd,
        (hCR p hp).1, hY1, add_comm]
    · change coordPartial 1 (fun q ↦ Real.cosh (-2 * c) • Xstar q +
          Real.sinh (-2 * c) • X q) p = _
      rw [coordPartial_add_const_smul' (Real.cosh (-2 * c)) (Real.sinh (-2 * c)) 1 hXsd hXd,
        (hCR p hp).2, hY0]
  have hrec : X = associateTimelike Y Ystar (2 * c) := by
    funext p; ext k
    simp only [Y, Ystar, associateTimelike, show -2 * c = -(2 * c) by ring,
      Real.cosh_neg, Real.sinh_neg, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
    linear_combination -X p k * Real.cosh_sq_sub_sinh_sq (2 * c)
  exact ⟨Xstar, Ystar, hXs, hCR, htwist, hHY, hYs_cd, hCR_Y, hrec⟩

end RectangularParaconjugateAndTwist

/-! ### 5. Timelike Enneper Counterexample to `\eqref{aga}` -/

section TimelikeEnneperCounterexample

private lemma coordPartial_eq_vec3 {f : (Fin 2 → ℝ) → Fin 3 → ℝ} {i : Fin 2} {p : Fin 2 → ℝ}
    {d₀ d₁ d₂ : ℝ} (h₀ : HasDerivAt (fun t ↦ f (Function.update p i t) 0) d₀ (p i))
    (h₁ : HasDerivAt (fun t ↦ f (Function.update p i t) 1) d₁ (p i))
    (h₂ : HasDerivAt (fun t ↦ f (Function.update p i t) 2) d₂ (p i)) :
    coordPartial i f p = ![d₀, d₁, d₂] :=
  (hasDerivAt_pi.mpr fun k ↦ by fin_cases k <;> assumption).coordPartial_eq

private lemma contDiff_vec3' {f₀ f₁ f₂ : (Fin 2 → ℝ) → ℝ}
    (h₀ : ContDiff ℝ 2 f₀) (h₁ : ContDiff ℝ 2 f₁) (h₂ : ContDiff ℝ 2 f₂) :
    ContDiff ℝ 2 (fun p ↦ ![f₀ p, f₁ p, f₂ p]) :=
  contDiff_pi.mpr fun k ↦ match k with | 0 => h₀ | 1 => h₁ | 2 => h₂

private noncomputable def agaEnneper (p : Fin 2 → ℝ) : Fin 3 → ℝ :=
  ![p 0 ^ 2 + p 1 ^ 2, p 0 - p 0 ^ 3 / 3 - p 0 * p 1 ^ 2, p 1 + p 0 ^ 2 * p 1 + p 1 ^ 3 / 3]

private noncomputable def agaEnneperConj (p : Fin 2 → ℝ) : Fin 3 → ℝ :=
  ![2 * p 0 * p 1, p 1 - p 0 ^ 2 * p 1 - p 1 ^ 3 / 3, p 0 + p 0 ^ 3 / 3 + p 0 * p 1 ^ 2]

private noncomputable def agaEnneperNormal (p : Fin 2 → ℝ) : Fin 3 → ℝ :=
  (1 + p 0 ^ 2 - p 1 ^ 2)⁻¹ • ![1 - p 0 ^ 2 + p 1 ^ 2, -2 * p 0, 2 * p 1]

private lemma hasDerivAt_cubic {f : ℝ → ℝ} {d t : ℝ} (a b c e : ℝ)
    (hf : ∀ x, f x = a + b * x + c * x ^ 2 + e * x ^ 3)
    (hd : b + 2 * c * t + 3 * e * t ^ 2 = d) : HasDerivAt f d t := by
  have h := (((hasDerivAt_const t a).add ((hasDerivAt_id' t).const_mul b)).add
    ((hasDerivAt_pow 2 t).const_mul c)).add ((hasDerivAt_pow 3 t).const_mul e)
  have heq : 0 + b * 1 + c * (↑2 * t ^ (2 - 1)) + e * (↑3 * t ^ (3 - 1)) = d := by
    rw [← hd]; push_cast; ring
  exact heq ▸ h.congr_of_eventuallyEq (Filter.Eventually.of_forall fun x ↦ by dsimp; rw [hf])

private lemma agaEnneper_partial0 (p : Fin 2 → ℝ) :
    coordPartial 0 agaEnneper p = ![2 * p 0, 1 - p 0 ^ 2 - p 1 ^ 2, 2 * p 0 * p 1] :=
  coordPartial_eq_vec3
    (hasDerivAt_cubic (p 1 ^ 2) 0 1 0 (fun x ↦ by simp [agaEnneper]; ring) (by ring))
    (hasDerivAt_cubic 0 (1 - p 1 ^ 2) 0 (-1 / 3) (fun x ↦ by simp [agaEnneper]; ring) (by ring))
    (hasDerivAt_cubic (p 1 + p 1 ^ 3 / 3) 0 (p 1) 0 (fun x ↦ by simp [agaEnneper]; ring) (by ring))

private lemma agaEnneper_partial1 (p : Fin 2 → ℝ) :
    coordPartial 1 agaEnneper p = ![2 * p 1, -2 * p 0 * p 1, 1 + p 0 ^ 2 + p 1 ^ 2] :=
  coordPartial_eq_vec3
    (hasDerivAt_cubic (p 0 ^ 2) 0 1 0 (fun x ↦ by simp [agaEnneper]) (by ring))
    (hasDerivAt_cubic (p 0 - p 0 ^ 3 / 3) 0 (-p 0) 0 (fun x ↦ by simp [agaEnneper]; ring) (by ring))
    (hasDerivAt_cubic 0 (1 + p 0 ^ 2) 0 (1 / 3) (fun x ↦ by simp [agaEnneper]; ring) (by ring))

private lemma agaEnneperConj_partial0 (p : Fin 2 → ℝ) :
    coordPartial 0 agaEnneperConj p = coordPartial 1 agaEnneper p := by
  rw [agaEnneper_partial1]
  exact coordPartial_eq_vec3
    (hasDerivAt_cubic 0 (2 * p 1) 0 0 (fun x ↦ by simp [agaEnneperConj]; ring) (by ring))
    (hasDerivAt_cubic (p 1 - p 1 ^ 3 / 3) 0 (-p 1) 0
      (fun x ↦ by simp [agaEnneperConj]; ring) (by ring))
    (hasDerivAt_cubic 0 (1 + p 1 ^ 2) 0 (1 / 3)
      (fun x ↦ by simp [agaEnneperConj]; ring) (by ring))

private lemma agaEnneperConj_partial1 (p : Fin 2 → ℝ) :
    coordPartial 1 agaEnneperConj p = coordPartial 0 agaEnneper p := by
  rw [agaEnneper_partial0]
  exact coordPartial_eq_vec3
    (hasDerivAt_cubic 0 (2 * p 0) 0 0 (fun x ↦ by simp [agaEnneperConj]) (by ring))
    (hasDerivAt_cubic 0 (1 - p 0 ^ 2) 0 (-1 / 3)
      (fun x ↦ by simp [agaEnneperConj]; ring) (by ring))
    (hasDerivAt_cubic (p 0 + p 0 ^ 3 / 3) 0 (p 0) 0 (fun x ↦ by simp [agaEnneperConj]) (by ring))

private lemma agaEnneper_second00 (q : Fin 2 → ℝ) :
    secondPartial 0 0 agaEnneper q = ![2, -2 * q 0, 2 * q 1] := by
  rw [secondPartial_def]
  exact coordPartial_eq_vec3
    (hasDerivAt_cubic 0 2 0 0 (fun x ↦ by simp [agaEnneper_partial0]) (by ring))
    (hasDerivAt_cubic (1 - q 1 ^ 2) 0 (-1) 0
      (fun x ↦ by simp [agaEnneper_partial0]; ring) (by ring))
    (hasDerivAt_cubic 0 (2 * q 1) 0 0 (fun x ↦ by simp [agaEnneper_partial0]; ring) (by ring))

private lemma agaEnneper_second11 (q : Fin 2 → ℝ) :
    secondPartial 1 1 agaEnneper q = ![2, -2 * q 0, 2 * q 1] := by
  rw [secondPartial_def]
  exact coordPartial_eq_vec3
    (hasDerivAt_cubic 0 2 0 0 (fun x ↦ by simp [agaEnneper_partial1]) (by ring))
    (hasDerivAt_cubic 0 (-2 * q 0) 0 0 (fun x ↦ by simp [agaEnneper_partial1]) (by ring))
    (hasDerivAt_cubic (1 + q 0 ^ 2) 0 1 0 (fun x ↦ by simp [agaEnneper_partial1]) (by ring))

/-- Verified erratum counterexample for the timelike Bonnet–Lie relation (`\eqref{aga}`):
the timelike Enneper surface and its paraconjugate satisfy all hypotheses on
`Ω = {q | 0 < 1 + q 0 ^ 2 - q 1 ^ 2}`, yet at `p₀ = ![0, 0]` and `θ = 1` both `A^θ` and
`G(θ) A^θ G(-θ)` differ from `G(θ) A G(-θ)`, while the exact `θ / 2` formulas hold. -/
theorem timelikeAssociate_aga_counterexample :
    ∃ (X Xstar N : (Fin 2 → ℝ) → Fin 3 → ℝ) (p₀ : Fin 2 → ℝ) (θ : ℝ),
      let Ω : Set (Fin 2 → ℝ) := {q | 0 < 1 + q 0 ^ 2 - q 1 ^ 2}
      p₀ ∈ Ω ∧ ContDiff ℝ 2 X ∧ ContDiff ℝ 2 Xstar ∧
      (∀ q, coordPartial 0 Xstar q = coordPartial 1 X q ∧
        coordPartial 1 Xstar q = coordPartial 0 X q) ∧
      (∀ q ∈ Ω, firstFundForm minkowski3Sign X q =
          Matrix.diagonal ![(1 + q 0 ^ 2 - q 1 ^ 2) ^ 2, -(1 + q 0 ^ 2 - q 1 ^ 2) ^ 2] ∧
        0 < 1 + q 0 ^ 2 - q 1 ^ 2 ∧
        IsUnitNormalAt minkowski3Sign X N q ∧ meanCurv minkowski3Sign X N q = 0) ∧
      shapeOp minkowski3Sign (associateTimelike X Xstar θ) N p₀ =
        hypRotMatrix (-θ / 2) * shapeOp minkowski3Sign X N p₀ * hypRotMatrix (θ / 2) ∧
      hypRotMatrix θ * shapeOp minkowski3Sign (associateTimelike X Xstar θ) N p₀ *
          hypRotMatrix (-θ) =
        hypRotMatrix (θ / 2) * shapeOp minkowski3Sign X N p₀ * hypRotMatrix (-θ / 2) ∧
      shapeOp minkowski3Sign (associateTimelike X Xstar θ) N p₀ ≠
        hypRotMatrix θ * shapeOp minkowski3Sign X N p₀ * hypRotMatrix (-θ) ∧
      hypRotMatrix θ * shapeOp minkowski3Sign (associateTimelike X Xstar θ) N p₀ *
          hypRotMatrix (-θ) ≠
        hypRotMatrix θ * shapeOp minkowski3Sign X N p₀ * hypRotMatrix (-θ) := by
  refine ⟨agaEnneper, agaEnneperConj, agaEnneperNormal, ![0, 0], 1, ?_⟩
  dsimp only
  have hp0 : (0 : ℝ) < 1 + (![0, 0] : Fin 2 → ℝ) 0 ^ 2 - (![0, 0] : Fin 2 → ℝ) 1 ^ 2 := by norm_num
  have hCR : ∀ q, coordPartial 0 agaEnneperConj q = coordPartial 1 agaEnneper q ∧
      coordPartial 1 agaEnneperConj q = coordPartial 0 agaEnneper q :=
    fun q ↦ ⟨agaEnneperConj_partial0 q, agaEnneperConj_partial1 q⟩
  have hXcd : ContDiff ℝ 2 agaEnneper := by
    have c0 := contDiff_fin2_proj (n := 2) 0; have c1 := contDiff_fin2_proj (n := 2) 1
    exact contDiff_vec3' ((c0.pow 2).add (c1.pow 2))
      ((c0.sub ((c0.pow 3).div_const 3)).sub (c0.mul (c1.pow 2)))
      ((c1.add ((c0.pow 2).mul c1)).add ((c1.pow 3).div_const 3))
  have hXscd : ContDiff ℝ 2 agaEnneperConj := by
    have c0 := contDiff_fin2_proj (n := 2) 0; have c1 := contDiff_fin2_proj (n := 2) 1
    exact contDiff_vec3' ((contDiff_const.mul c0).mul c1)
      ((c1.sub ((c0.pow 2).mul c1)).sub ((c1.pow 3).div_const 3))
      ((c0.add ((c0.pow 3).div_const 3)).add (c0.mul (c1.pow 2)))
  have hΩ : ∀ q ∈ {q : Fin 2 → ℝ | 0 < 1 + q 0 ^ 2 - q 1 ^ 2},
      firstFundForm minkowski3Sign agaEnneper q =
        Matrix.diagonal ![(1 + q 0 ^ 2 - q 1 ^ 2) ^ 2, -(1 + q 0 ^ 2 - q 1 ^ 2) ^ 2] ∧
      0 < 1 + q 0 ^ 2 - q 1 ^ 2 ∧
      IsUnitNormalAt minkowski3Sign agaEnneper agaEnneperNormal q ∧
      meanCurv minkowski3Sign agaEnneper agaEnneperNormal q = 0 := by
    intro q hq
    have hρ_ne : 1 + q 0 ^ 2 - q 1 ^ 2 ≠ 0 := hq.ne'
    have hg : firstFundForm minkowski3Sign agaEnneper q =
        Matrix.diagonal ![(1 + q 0 ^ 2 - q 1 ^ 2) ^ 2, -(1 + q 0 ^ 2 - q 1 ^ 2) ^ 2] := by
      ext i j; rw [firstFundForm_apply, signedInner_apply, Fin.sum_univ_three]
      fin_cases i <;> fin_cases j <;>
        simp [minkowski3Sign_def, agaEnneper_partial0, agaEnneper_partial1] <;> ring
    have hN : IsUnitNormalAt minkowski3Sign agaEnneper agaEnneperNormal q := by
      refine ⟨?_, fun i ↦ ?_⟩
      · rw [signedInner_apply, Fin.sum_univ_three]
        have hnn : minkowski3Sign 0 * agaEnneperNormal q 0 * agaEnneperNormal q 0 +
            minkowski3Sign 1 * agaEnneperNormal q 1 * agaEnneperNormal q 1 +
            minkowski3Sign 2 * agaEnneperNormal q 2 * agaEnneperNormal q 2 = 1 := by
          simp only [minkowski3Sign_zero, minkowski3Sign_one, minkowski3Sign_two,
            agaEnneperNormal, Pi.smul_apply, smul_eq_mul, Matrix.cons_val_zero,
            Matrix.cons_val_one, Matrix.cons_val_two, Matrix.vecHead, Matrix.vecTail,
            Function.comp_apply, Fin.succ_zero_eq_one]
          field_simp [hρ_ne]; ring
        rw [hnn]; norm_num
      · fin_cases i <;>
          simp [minkowski3Sign_def, agaEnneperNormal, agaEnneper_partial0,
            agaEnneper_partial1, signedInner_apply, Fin.sum_univ_three] <;>
          field_simp [hρ_ne] <;> ring
    have hH : meanCurv minkowski3Sign agaEnneper agaEnneperNormal q = 0 := by
      have hd : firstFundForm minkowski3Sign agaEnneper q 0 0 =
          -firstFundForm minkowski3Sign agaEnneper q 1 1 := by rw [hg]; simp
      have ho : firstFundForm minkowski3Sign agaEnneper q 0 1 = 0 := by rw [hg]; simp
      have hg00 : firstFundForm minkowski3Sign agaEnneper q 0 0 ≠ 0 := by
        rw [hg]; simp [pow_ne_zero 2 hρ_ne]
      rw [meanCurv_eq_zero_iff (by decide) hN, paraconformal_shapeOp_eq hd ho hg00,
        Matrix.trace, Fin.sum_univ_two]
      dsimp only [Matrix.diag_apply]
      rw [Matrix.mul_apply, Fin.sum_univ_two, Matrix.mul_apply, Fin.sum_univ_two]
      simp only [Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one, zero_mul, add_zero,
        zero_add, secondFundForm_apply, agaEnneper_second00, agaEnneper_second11]
      ring
    exact ⟨hg, hq, hN, hH⟩
  obtain ⟨hg0, _, hN0, hH0⟩ := hΩ ![0, 0] hp0
  have hX2 := hXcd.contDiffAt (x := ![0, 0]); have hXs2 := hXscd.contDiffAt (x := ![0, 0])
  have hg0' : firstFundForm minkowski3Sign agaEnneper ![0, 0] = Matrix.diagonal ![1, -1] := by
    simpa using hg0
  have hdiag0 : firstFundForm minkowski3Sign agaEnneper ![0, 0] 0 0 =
      -firstFundForm minkowski3Sign agaEnneper ![0, 0] 1 1 := by rw [hg0']; simp
  have horth0 : firstFundForm minkowski3Sign agaEnneper ![0, 0] 0 1 = 0 := by rw [hg0']; simp
  have h00eq : firstFundForm minkowski3Sign agaEnneper ![0, 0] 0 0 = 1 := by rw [hg0']; simp
  have hg00 : firstFundForm minkowski3Sign agaEnneper ![0, 0] 0 0 ≠ 0 := by rw [h00eq]; norm_num
  have hCR_nhds : ∀ᶠ q in nhds (![0, 0] : Fin 2 → ℝ),
      coordPartial 0 agaEnneperConj q = coordPartial 1 agaEnneper q ∧
      coordPartial 1 agaEnneperConj q = coordPartial 0 agaEnneper q :=
    Filter.Eventually.of_forall hCR
  obtain ⟨hsh_coord, hsh_half⟩ := associateTimelike_shapeOp minkowski3Sign 1 hX2 hXs2 hCR_nhds
    hdiag0 horth0 hg00 hN0 hH0
  have hsh_tan := associateTimelike_tangentShapeOp minkowski3Sign 1 hX2 hXs2 hCR_nhds
    hdiag0 horth0 hg00 hN0 hH0
  have hs01 : secondPartial 0 1 agaEnneper ![0, 0] = 0 := by
    have h0 : secondPartial 0 1 agaEnneper ![0, 0] = ![(0 : ℝ), 0, 0] := by
      rw [secondPartial_def]
      exact coordPartial_eq_vec3
        (hasDerivAt_cubic 0 0 0 0 (fun x ↦ by simp [agaEnneper_partial1]) (by ring))
        (hasDerivAt_cubic 0 0 0 0 (fun x ↦ by simp [agaEnneper_partial1]) (by ring))
        (hasDerivAt_cubic 1 0 1 0 (fun x ↦ by simp [agaEnneper_partial1]) (by simp))
    rw [h0]; ext k; fin_cases k <;> simp
  have hshape : shapeOp minkowski3Sign agaEnneper agaEnneperNormal ![0, 0] =
      Matrix.of ![![1, 0], ![0, -1]] *
        secondFundForm minkowski3Sign agaEnneper agaEnneperNormal ![0, 0] := by
    have hsh := paraconformal_shapeOp_eq hdiag0 horth0 hg00 (N := agaEnneperNormal)
    rwa [h00eq, inv_one] at hsh
  have hA00 : shapeOp minkowski3Sign agaEnneper agaEnneperNormal ![0, 0] 0 0 = 2 := by
    have hs00 : secondPartial 0 0 agaEnneper ![0, 0] = ![2, 0, 0] := by
      simpa using agaEnneper_second00 ![0, 0]
    rw [hshape, Matrix.mul_apply, Fin.sum_univ_two]; simp [secondFundForm_apply, hs00,
      agaEnneperNormal, minkowski3Sign_def, signedInner_apply, Fin.sum_univ_three]
  have hA01 : shapeOp minkowski3Sign agaEnneper agaEnneperNormal ![0, 0] 0 1 = 0 := by
    rw [hshape, Matrix.mul_apply, Fin.sum_univ_two]; simp [secondFundForm_apply, hs01,
      agaEnneperNormal, minkowski3Sign_def, signedInner_apply, Fin.sum_univ_three]
  obtain ⟨hsym, htr⟩ := paraconformal_shapeOp_jsymm_traceless hX2 hdiag0 horth0 hg00 hN0 hH0
  have hA11 : shapeOp minkowski3Sign agaEnneper agaEnneperNormal ![0, 0] 1 1 = -2 := by linarith
  have hA10 : shapeOp minkowski3Sign agaEnneper agaEnneperNormal ![0, 0] 1 0 = 0 := by linarith
  have hgap : Real.cosh 1 < Real.cosh 1 ^ 2 + Real.sinh 1 ^ 2 := by
    have h1 : 1 < Real.cosh 1 := by
      nlinarith [Real.cosh_sq_sub_sinh_sq 1, Real.sinh_pos_iff.mpr one_pos, Real.one_le_cosh 1]
    nlinarith [Real.cosh_sq_sub_sinh_sq 1]
  have hne1 : shapeOp minkowski3Sign
      (associateTimelike agaEnneper agaEnneperConj 1) agaEnneperNormal ![0, 0] ≠
      hypRotMatrix 1 * shapeOp minkowski3Sign agaEnneper agaEnneperNormal ![0, 0] *
        hypRotMatrix (-1) := by
    intro heq; have h00 := congrArg (fun M : Matrix (Fin 2) (Fin 2) ℝ ↦ M 0 0) heq
    rw [hsh_coord] at h00
    simp only [Matrix.mul_apply, Fin.sum_univ_two, hypRotMatrix_00, hypRotMatrix_01,
      hypRotMatrix_10, Real.cosh_neg, Real.sinh_neg, hA00, hA01, hA10, hA11] at h00
    linarith
  have hne2 : hypRotMatrix 1 *
      shapeOp minkowski3Sign (associateTimelike agaEnneper agaEnneperConj 1)
        agaEnneperNormal ![0, 0] * hypRotMatrix (-1) ≠
      hypRotMatrix 1 * shapeOp minkowski3Sign agaEnneper agaEnneperNormal ![0, 0] *
        hypRotMatrix (-1) := by
    intro heq; have h00 := congrArg (fun M : Matrix (Fin 2) (Fin 2) ℝ ↦ M 0 0) heq
    rw [hsh_tan] at h00
    have hcosh1 : Real.cosh (1 / 2) ^ 2 + Real.sinh (1 / 2) ^ 2 = Real.cosh 1 := by
      conv_rhs => rw [show (1 : ℝ) = 1 / 2 + 1 / 2 by ring, Real.cosh_add]
      ring
    simp only [Matrix.mul_apply, Fin.sum_univ_two, hypRotMatrix_00, hypRotMatrix_01,
      hypRotMatrix_10, neg_div, Real.cosh_neg, Real.sinh_neg, hA00, hA01, hA10, hA11] at h00
    linarith
  exact ⟨hp0, hXcd, hXscd, hCR, hΩ, hsh_half, hsh_tan, hne1, hne2⟩

end TimelikeEnneperCounterexample

end Papers.arxiv_2411_19499
