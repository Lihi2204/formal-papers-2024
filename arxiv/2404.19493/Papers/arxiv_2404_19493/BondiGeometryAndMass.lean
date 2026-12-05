module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Chuxiao Liu, Xiao Zhang, "Spherically
   symmetric Einstein-scalar-field equations for slowly particle-like decaying null infinity",
   arXiv:2404.19493 (v1), https://arxiv.org/abs/2404.19493. Public domain dedication under CC0
   1.0 (https://creativecommons.org/publicdomain/zero/1.0/), provided without warranties (see
   https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications: formalized in
   Lean 4; no endorsement by the original authors is implied. See
   Papers/arxiv-2404.19493/README.md.
-/

public import Mathlib.LinearAlgebra.Matrix.BilinearForm
public import Mathlib.LinearAlgebra.QuadraticForm.Basic
public import Papers.arxiv_2404_19493.Defs
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.MeasureTheory.Integral.IntegralEqImproper
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# Bondi–Sachs Lorentzian Geometry and Final Bondi Mass

Formalizes the Bondi–Sachs Lorentzian metric, its orthonormal frame and causal geodesic
conservation laws, and the asymptotic vanishing of the final Bondi and Bondi–Christodoulou masses
for `1 / 2 < ε < 1`, inside `Papers.«arxiv-2404.19493»`.

## Main declarations

- **Bondi–Sachs Lorentzian geometry**: `bondiMetric`, `bondiInvMetric`, `bondiBilin`,
  `bondiQuadraticForm`, `exists_lorentz_basis_bondiQuadraticForm`, `IsFutureCausalBondiVec`,
  `bondiPartialMetric`, `bondiChristoffel`, `IsBondiGeodesicOn`, `bondiQuadraticForm_conserved`,
  `bondiAngularMomentumSq`, `bondiAngularMomentumSq_conserved`,
  `bondiAzimuthalMomentum_conserved`.
- **Asymptotic metric and Bondi mass estimates**: `one_sub_metricG_le`,
  `tendsto_metricG_atTop_one`, `tendsto_half_mul_one_sub_metricG`, `bcMassAt_eq_integral`,
  `bcMassAt_le`, `bcMass_eq_bondiMass_of_half_lt`, `hasFinalBCMass_zero_of_half_lt`,
  `hasFinalBondiMass_zero_of_half_lt`.

## Source correspondence

Formalizes the Lorentzian Bondi–Sachs metric `\eqref{me}` and the mass decay conclusions of
Theorem `\ref{M}` (lines 862–892) in Chuxiao Liu and Xiao Zhang, *Spherically symmetric
Einstein-scalar-field equations for slowly particle-like decaying null infinity*,
`sesf-lz241221-final.tex` (`arXiv:2404.19493v1`, `CC0 1.0`).
All results hold under standard Lean axioms.

-/

public section

namespace Papers.arxiv_2404_19493

open Filter MeasureTheory Set Topology
open scoped ContDiff Interval Matrix NNReal

/-! ### Bondi–Sachs Lorentzian metric, signature `(1, 3)`, and geodesic conservation laws -/

/--
Symmetric `4 × 4` matrix of the Bondi–Sachs spacetime metric
`ds² = -g(u, r) q(u, r) du² - 2 g(u, r) du dr + r² (dθ² + sin² θ dψ²)` at `x = ![u, r, θ, ψ]`. -/
noncomputable def bondiMetric (g q : ℝ → ℝ → ℝ) (x : Fin 4 → ℝ) : Matrix (Fin 4) (Fin 4) ℝ :=
  !![-g (x 0) (x 1) * q (x 0) (x 1), -g (x 0) (x 1), 0, 0; -g (x 0) (x 1), 0, 0, 0;
     0, 0, (x 1) ^ 2, 0; 0, 0, 0, (x 1) ^ 2 * Real.sin (x 2) ^ 2]

/--
Unconditional defining equation for `bondiMetric`. -/
theorem bondiMetric_def (g q : ℝ → ℝ → ℝ) (x : Fin 4 → ℝ) :
    bondiMetric g q x = !![-g (x 0) (x 1) * q (x 0) (x 1), -g (x 0) (x 1), 0, 0;
      -g (x 0) (x 1), 0, 0, 0; 0, 0, (x 1) ^ 2, 0; 0, 0, 0, (x 1) ^ 2 * Real.sin (x 2) ^ 2] := by
  rfl

/--
The Bondi–Sachs metric matrix is symmetric everywhere. -/
theorem isSymm_bondiMetric (g q : ℝ → ℝ → ℝ) (x : Fin 4 → ℝ) : (bondiMetric g q x).IsSymm := by
  ext i j; fin_cases i <;> fin_cases j <;> rfl

/--
Inverse `4 × 4` Bondi–Sachs metric matrix `g^{μ ν}` at `x = ![u, r, θ, ψ]`. -/
noncomputable def bondiInvMetric (g q : ℝ → ℝ → ℝ) (x : Fin 4 → ℝ) : Matrix (Fin 4) (Fin 4) ℝ :=
  !![0, -(g (x 0) (x 1))⁻¹, 0, 0; -(g (x 0) (x 1))⁻¹, q (x 0) (x 1) / g (x 0) (x 1), 0, 0;
     0, 0, ((x 1) ^ 2)⁻¹, 0; 0, 0, 0, ((x 1) ^ 2 * Real.sin (x 2) ^ 2)⁻¹]

/--
Unconditional defining equation for `bondiInvMetric`. -/
theorem bondiInvMetric_def (g q : ℝ → ℝ → ℝ) (x : Fin 4 → ℝ) :
    bondiInvMetric g q x = !![0, -(g (x 0) (x 1))⁻¹, 0, 0;
      -(g (x 0) (x 1))⁻¹, q (x 0) (x 1) / g (x 0) (x 1), 0, 0;
      0, 0, ((x 1) ^ 2)⁻¹, 0; 0, 0, 0, ((x 1) ^ 2 * Real.sin (x 2) ^ 2)⁻¹] := by rfl

/--
Right inverse identity `bondiMetric * bondiInvMetric = 1` on the regular chart locus. -/
theorem bondiMetric_mul_bondiInvMetric {g q : ℝ → ℝ → ℝ} {x : Fin 4 → ℝ}
    (hg : g (x 0) (x 1) ≠ 0) (hr : x 1 ≠ 0) (hsin : Real.sin (x 2) ≠ 0) :
    bondiMetric g q x * bondiInvMetric g q x = 1 := by
  ext i j; rw [Matrix.mul_apply, Fin.sum_univ_four, bondiMetric_def, bondiInvMetric_def]
  fin_cases i <;> fin_cases j <;>
    (simp only [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk, Matrix.one_apply, Matrix.of_apply,
       Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, ↓reduceIte, Fin.reduceEq]
     field_simp [hg, hr, hsin]; ring)

/--
Left inverse identity `bondiInvMetric * bondiMetric = 1` on the regular chart locus. -/
theorem bondiInvMetric_mul_bondiMetric {g q : ℝ → ℝ → ℝ} {x : Fin 4 → ℝ}
    (hg : g (x 0) (x 1) ≠ 0) (hr : x 1 ≠ 0) (hsin : Real.sin (x 2) ≠ 0) :
    bondiInvMetric g q x * bondiMetric g q x = 1 := by
  ext i j; rw [Matrix.mul_apply, Fin.sum_univ_four, bondiInvMetric_def, bondiMetric_def]
  fin_cases i <;> fin_cases j <;>
    (simp only [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk, Matrix.one_apply, Matrix.of_apply,
       Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, ↓reduceIte, Fin.reduceEq]
     field_simp [hg, hr, hsin]; ring)

/--
Symmetric bilinear form associated with the Bondi–Sachs metric at `x`. -/
noncomputable def bondiBilin (g q : ℝ → ℝ → ℝ) (x : Fin 4 → ℝ) :
    LinearMap.BilinForm ℝ (Fin 4 → ℝ) := (bondiMetric g q x).toBilin'

/--
Unconditional defining equation for `bondiBilin`. -/
theorem bondiBilin_def (g q : ℝ → ℝ → ℝ) (x : Fin 4 → ℝ) :
    bondiBilin g q x = (bondiMetric g q x).toBilin' := by rfl

/--
Coordinate expansion of `bondiBilin g q x v w`. -/
@[simp, grind =]
theorem bondiBilin_apply (g q : ℝ → ℝ → ℝ) (x v w : Fin 4 → ℝ) :
    bondiBilin g q x v w =
      -g (x 0) (x 1) * q (x 0) (x 1) * v 0 * w 0 - g (x 0) (x 1) * (v 0 * w 1 + v 1 * w 0) +
        (x 1) ^ 2 * v 2 * w 2 + (x 1) ^ 2 * Real.sin (x 2) ^ 2 * v 3 * w 3 := by
  rw [bondiBilin_def, Matrix.toBilin'_apply]
  simp only [Fin.sum_univ_four, bondiMetric_def, Matrix.of_apply, Matrix.cons_val_zero,
    Matrix.cons_val_one, Matrix.cons_val]; ring

/--
Quadratic form `ds²(v)` associated with the Bondi–Sachs metric at `x`. -/
noncomputable def bondiQuadraticForm (g q : ℝ → ℝ → ℝ) (x : Fin 4 → ℝ) :
    QuadraticForm ℝ (Fin 4 → ℝ) := (bondiMetric g q x).toQuadraticForm'

/--
Unconditional defining equation for `bondiQuadraticForm`. -/
theorem bondiQuadraticForm_def (g q : ℝ → ℝ → ℝ) (x : Fin 4 → ℝ) :
    bondiQuadraticForm g q x = (bondiMetric g q x).toQuadraticForm' := by rfl

/--
Coordinate expansion of `bondiQuadraticForm g q x v`. -/
@[simp, grind =]
theorem bondiQuadraticForm_apply (g q : ℝ → ℝ → ℝ) (x v : Fin 4 → ℝ) :
    bondiQuadraticForm g q x v =
      -g (x 0) (x 1) * q (x 0) (x 1) * (v 0) ^ 2 - 2 * g (x 0) (x 1) * v 0 * v 1 +
        (x 1) ^ 2 * (v 2) ^ 2 + (x 1) ^ 2 * Real.sin (x 2) ^ 2 * (v 3) ^ 2 := by
  rw [bondiQuadraticForm_def]; change Matrix.toBilin' (bondiMetric g q x) v v = _
  rw [← bondiBilin_def, bondiBilin_apply]; ring

/--
Lorentzian signature `(1, 3)` of the Bondi–Sachs metric on `{x | 0 < x 1 ∧ sin(x 2) ≠ 0}`
whenever `0 < g(x 0, x 1)`: there exists an explicit `bondiBilin`-orthonormal basis `b`
diagonalizing `bondiQuadraticForm` as `-(c 0)² + (c 1)² + (c 2)² + (c 3)²`. -/
theorem exists_lorentz_basis_bondiQuadraticForm {g q : ℝ → ℝ → ℝ} {x : Fin 4 → ℝ}
    (hx : x ∈ {x : Fin 4 → ℝ | 0 < x 1 ∧ Real.sin (x 2) ≠ 0}) (hg : 0 < g (x 0) (x 1)) :
    ∃ b : Module.Basis (Fin 4) ℝ (Fin 4 → ℝ),
      bondiBilin g q x (b 0) (b 0) = -1 ∧
      (∀ i : Fin 3, bondiBilin g q x (b i.succ) (b i.succ) = 1) ∧
      (∀ i j : Fin 4, i ≠ j → bondiBilin g q x (b i) (b j) = 0) ∧
      ∀ v : Fin 4 → ℝ, bondiQuadraticForm g q x v =
        -(b.repr v 0) ^ 2 + (b.repr v 1) ^ 2 + (b.repr v 2) ^ 2 + (b.repr v 3) ^ 2 := by
  obtain ⟨hr, hsin⟩ := hx; let s : ℝ := Real.sqrt (2 * g (x 0) (x 1))
  have hs_pos : 0 < s := Real.sqrt_pos.mpr (by positivity)
  have hg_eq : g (x 0) (x 1) = s ^ 2 / 2 := by
    linarith [Real.sq_sqrt (by positivity : 0 ≤ 2 * g (x 0) (x 1))]
  let q₀ : ℝ := q (x 0) (x 1)
  let P : Matrix (Fin 4) (Fin 4) ℝ :=
    !![1 / s, -1 / s, 0, 0; (2 - q₀) / (2 * s), (2 + q₀) / (2 * s), 0, 0;
       0, 0, 1 / x 1, 0; 0, 0, 0, 1 / (x 1 * Real.sin (x 2))]
  let Pinv : Matrix (Fin 4) (Fin 4) ℝ :=
    !![(2 + q₀) * s / 4, s / 2, 0, 0; (q₀ - 2) * s / 4, s / 2, 0, 0;
       0, 0, x 1, 0; 0, 0, 0, x 1 * Real.sin (x 2)]
  have hPP : P * Pinv = 1 ∧ Pinv * P = 1 := by
    constructor <;>
      (ext i j; rw [Matrix.mul_apply, Fin.sum_univ_four]; fin_cases i <;> fin_cases j <;>
        (simp only [P, Pinv, Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk, Matrix.one_apply,
          Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, ↓reduceIte,
          Fin.reduceEq]; field_simp [hs_pos.ne', hr.ne', hsin]; ring))
  let e : (Fin 4 → ℝ) ≃ₗ[ℝ] (Fin 4 → ℝ) :=
    { toFun := Pinv.mulVecLin, map_add' := map_add Pinv.mulVecLin,
      map_smul' := map_smul Pinv.mulVecLin, invFun := P.mulVecLin,
      left_inv := fun v ↦ by
        change (P *ᵥ (Pinv *ᵥ v)) = v; rw [Matrix.mulVec_mulVec, hPP.1, Matrix.one_mulVec]
      right_inv := fun c ↦ by
        change (Pinv *ᵥ (P *ᵥ c)) = c; rw [Matrix.mulVec_mulVec, hPP.2, Matrix.one_mulVec] }
  let b : Module.Basis (Fin 4) ℝ (Fin 4 → ℝ) := Module.Basis.ofEquivFun e
  have hb (i j : Fin 4) : b i j = P j i := by
    fin_cases i <;> fin_cases j <;> simp [b, e, P, Matrix.mulVec, dotProduct, Fin.sum_univ_four]
  refine ⟨b, ?_, ?_, ?_, fun v ↦ ?_⟩
  · rw [bondiBilin_apply, hg_eq]; simp only [hb, P, q₀, Matrix.of_apply, Matrix.cons_val_zero,
      Matrix.cons_val_one, Matrix.cons_val]; field_simp [hs_pos.ne']; ring
  · intro i; fin_cases i
    · change bondiBilin g q x (b 1) (b 1) = 1; rw [bondiBilin_apply, hg_eq]
      simp only [hb, P, q₀, Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
        Matrix.cons_val]; field_simp [hs_pos.ne']; ring
    · change bondiBilin g q x (b 2) (b 2) = 1; rw [bondiBilin_apply, hg_eq]
      simp only [hb, P, q₀, Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
        Matrix.cons_val]; field_simp [hr.ne']; ring
    · change bondiBilin g q x (b 3) (b 3) = 1; rw [bondiBilin_apply, hg_eq]
      simp only [hb, P, q₀, Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
        Matrix.cons_val]; field_simp [hr.ne', hsin]; ring
  · intro i j hij; fin_cases i <;> fin_cases j <;> try contradiction
    all_goals
      rw [bondiBilin_apply, hg_eq]
      simp only [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk, hb, P, q₀, Matrix.of_apply,
        Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
      field_simp [hs_pos.ne', hr.ne', hsin]; ring
  · change _ = -((Pinv *ᵥ v) 0) ^ 2 + ((Pinv *ᵥ v) 1) ^ 2 +
        ((Pinv *ᵥ v) 2) ^ 2 + ((Pinv *ᵥ v) 3) ^ 2
    rw [bondiQuadraticForm_apply, hg_eq]
    simp only [Matrix.mulVec, dotProduct, Fin.sum_univ_four, Pinv, Matrix.of_apply,
      Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]; ring

/--
Future-pointing causal tangent vectors `v` at `x = ![u, r, θ, ψ]` for the Bondi–Sachs metric. -/
def IsFutureCausalBondiVec (g q : ℝ → ℝ → ℝ) (x v : Fin 4 → ℝ) : Prop :=
  bondiQuadraticForm g q x v ≤ 0 ∧ 0 ≤ v 0 ∧ 0 ≤ q (x 0) (x 1) * v 0 + 2 * v 1 ∧ v ≠ 0

/--
Unfolding equivalence for `IsFutureCausalBondiVec`. -/
@[simp, grind =]
theorem isFutureCausalBondiVec_iff (g q : ℝ → ℝ → ℝ) (x v : Fin 4 → ℝ) :
    IsFutureCausalBondiVec g q x v ↔
      bondiQuadraticForm g q x v ≤ 0 ∧ 0 ≤ v 0 ∧
        0 ≤ q (x 0) (x 1) * v 0 + 2 * v 1 ∧ v ≠ 0 := by rfl

/--
Coordinate partial-derivative matrices `∂_μ (bondiMetric g q)` at `x = ![u, r, θ, ψ]`, using
right-hand derivatives on `[0, ∞)` in `(u, r)`. -/
noncomputable def bondiPartialMetric (g q : ℝ → ℝ → ℝ) (x : Fin 4 → ℝ)
    (mu : Fin 4) : Matrix (Fin 4) (Fin 4) ℝ :=
  let gu := derivWithin (fun u' ↦ g u' (x 1)) (Ici 0) (x 0)
  let gr := derivWithin (g (x 0)) (Ici 0) (x 1)
  let qu := derivWithin (fun u' ↦ q u' (x 1)) (Ici 0) (x 0)
  let qr := derivWithin (q (x 0)) (Ici 0) (x 1)
  match mu with
  | 0 => !![-(gu * q (x 0) (x 1) + g (x 0) (x 1) * qu), -gu, 0, 0; -gu, 0, 0, 0; 0, 0, 0, 0;
            0, 0, 0, 0]
  | 1 => !![-(gr * q (x 0) (x 1) + g (x 0) (x 1) * qr), -gr, 0, 0; -gr, 0, 0, 0;
            0, 0, 2 * x 1, 0; 0, 0, 0, 2 * x 1 * Real.sin (x 2) ^ 2]
  | 2 => !![0, 0, 0, 0; 0, 0, 0, 0; 0, 0, 0, 0;
            0, 0, 0, 2 * (x 1) ^ 2 * Real.sin (x 2) * Real.cos (x 2)]
  | 3 => 0

/--
Unconditional defining equation for `bondiPartialMetric`. -/
theorem bondiPartialMetric_def (g q : ℝ → ℝ → ℝ) (x : Fin 4 → ℝ) (mu : Fin 4) :
    bondiPartialMetric g q x mu =
      let gu := derivWithin (fun u' ↦ g u' (x 1)) (Ici 0) (x 0)
      let gr := derivWithin (g (x 0)) (Ici 0) (x 1)
      let qu := derivWithin (fun u' ↦ q u' (x 1)) (Ici 0) (x 0)
      let qr := derivWithin (q (x 0)) (Ici 0) (x 1)
      match mu with
      | 0 => !![-(gu * q (x 0) (x 1) + g (x 0) (x 1) * qu), -gu, 0, 0; -gu, 0, 0, 0; 0, 0, 0, 0;
                0, 0, 0, 0]
      | 1 => !![-(gr * q (x 0) (x 1) + g (x 0) (x 1) * qr), -gr, 0, 0; -gr, 0, 0, 0;
                0, 0, 2 * x 1, 0; 0, 0, 0, 2 * x 1 * Real.sin (x 2) ^ 2]
      | 2 => !![0, 0, 0, 0; 0, 0, 0, 0; 0, 0, 0, 0;
                0, 0, 0, 2 * (x 1) ^ 2 * Real.sin (x 2) * Real.cos (x 2)]
      | 3 => 0 := by rfl

private lemma bondiPartialMetric_symm (g q : ℝ → ℝ → ℝ) (x : Fin 4 → ℝ) (mu a b : Fin 4) :
    bondiPartialMetric g q x mu a b = bondiPartialMetric g q x mu b a := by
  fin_cases mu <;> fin_cases a <;> fin_cases b <;> rfl

/--
Levi-Civita Christoffel symbols `Γ^λ_{μ ν}` of `bondiMetric g q` at `x`. -/
noncomputable def bondiChristoffel (g q : ℝ → ℝ → ℝ) (x : Fin 4 → ℝ) (lam mu nu : Fin 4) : ℝ :=
  (1 / 2) * ∑ kap : Fin 4, bondiInvMetric g q x lam kap *
    (bondiPartialMetric g q x mu nu kap + bondiPartialMetric g q x nu mu kap -
      bondiPartialMetric g q x kap mu nu)

/--
Unconditional defining equation for `bondiChristoffel`. -/
theorem bondiChristoffel_def (g q : ℝ → ℝ → ℝ) (x : Fin 4 → ℝ) (lam mu nu : Fin 4) :
    bondiChristoffel g q x lam mu nu = (1 / 2) * ∑ kap : Fin 4, bondiInvMetric g q x lam kap *
      (bondiPartialMetric g q x mu nu kap + bondiPartialMetric g q x nu mu kap -
        bondiPartialMetric g q x kap mu nu) := by rfl

/--
Torsion-freeness (symmetry in lower indices) of `bondiChristoffel`. -/
theorem bondiChristoffel_symm (g q : ℝ → ℝ → ℝ) (x : Fin 4 → ℝ) (lam mu nu : Fin 4) :
    bondiChristoffel g q x lam mu nu = bondiChristoffel g q x lam nu mu := by
  rw [bondiChristoffel_def, bondiChristoffel_def]; congr 1
  exact Finset.sum_congr rfl fun kap _ ↦ by rw [bondiPartialMetric_symm g q x kap mu nu]; ring

/--
Affinely parameterized Bondi–Sachs geodesic curve predicate on an interval/set `J ⊆ ℝ`. -/
def IsBondiGeodesicOn (g q : ℝ → ℝ → ℝ) (γ : ℝ → Fin 4 → ℝ) (J : Set ℝ) : Prop :=
  (∀ s ∈ J, γ s 1 ≠ 0) ∧ (∀ s ∈ J, Real.sin (γ s 2) = 0 → deriv γ s 3 = 0) ∧
    (∀ s ∈ J, DifferentiableAt ℝ γ s ∧ DifferentiableAt ℝ (deriv γ) s) ∧
    ∀ s ∈ J, ∀ lam : Fin 4, deriv (deriv γ) s lam + ∑ mu : Fin 4, ∑ nu : Fin 4,
      bondiChristoffel g q (γ s) lam mu nu * deriv γ s mu * deriv γ s nu = 0

/--
Unfolding equivalence for `IsBondiGeodesicOn`. -/
@[simp, grind =]
theorem isBondiGeodesicOn_iff (g q : ℝ → ℝ → ℝ) (γ : ℝ → Fin 4 → ℝ) (J : Set ℝ) :
    IsBondiGeodesicOn g q γ J ↔
      (∀ s ∈ J, γ s 1 ≠ 0) ∧ (∀ s ∈ J, Real.sin (γ s 2) = 0 → deriv γ s 3 = 0) ∧
        (∀ s ∈ J, DifferentiableAt ℝ γ s ∧ DifferentiableAt ℝ (deriv γ) s) ∧
        ∀ s ∈ J, ∀ lam : Fin 4, deriv (deriv γ) s lam + ∑ mu : Fin 4, ∑ nu : Fin 4,
          bondiChristoffel g q (γ s) lam mu nu * deriv γ s mu * deriv γ s nu = 0 := by rfl

/--
Squared spherical angular momentum `L² = r⁴ (θ'² + sin² θ ψ'²)` of a state `(x, v)`. -/
noncomputable def bondiAngularMomentumSq (x v : Fin 4 → ℝ) : ℝ :=
  (x 1) ^ 4 * ((v 2) ^ 2 + Real.sin (x 2) ^ 2 * (v 3) ^ 2)

/--
Unconditional defining equation for `bondiAngularMomentumSq`. -/
theorem bondiAngularMomentumSq_def (x v : Fin 4 → ℝ) :
    bondiAngularMomentumSq x v = (x 1) ^ 4 * ((v 2) ^ 2 + Real.sin (x 2) ^ 2 * (v 3) ^ 2) := by rfl

/--
Evaluation rule for `bondiAngularMomentumSq`. -/
@[simp, grind =]
theorem bondiAngularMomentumSq_apply (x v : Fin 4 → ℝ) :
    bondiAngularMomentumSq x v = (x 1) ^ 4 * ((v 2) ^ 2 + Real.sin (x 2) ^ 2 * (v 3) ^ 2) := by rfl

/-- On a convex real set `D`, a continuous function with zero interior derivative is constant. -/
theorem isConst_of_hasDerivAt_zero_interior {D : Set ℝ} (hD : Convex ℝ D) {f : ℝ → ℝ}
    (hcont : ContinuousOn f D) (hd : ∀ s ∈ interior D, HasDerivAt f 0 s)
    {s₁ s₂ : ℝ} (hs₁ : s₁ ∈ D) (hs₂ : s₂ ∈ D) : f s₁ = f s₂ := by
  have hdiff_on : DifferentiableOn ℝ f (interior D) :=
    fun s hs ↦ (hd s hs).differentiableAt.differentiableWithinAt
  have hmono := monotoneOn_of_deriv_nonneg hD hcont hdiff_on fun s hs ↦ by rw [(hd s hs).deriv]
  have hanti := antitoneOn_of_deriv_nonpos hD hcont hdiff_on fun s hs ↦ by rw [(hd s hs).deriv]
  rcases le_total s₁ s₂ with hle | hle
  · exact le_antisymm (hmono hs₁ hs₂ hle) (hanti hs₁ hs₂ hle)
  · exact le_antisymm (hanti hs₂ hs₁ hle) (hmono hs₂ hs₁ hle)

/--
Conservation of spherical angular momentum `L²` along any Bondi–Sachs geodesic on a convex
parameter set `J` (independent of the metric coefficients `g, q`). -/
theorem bondiAngularMomentumSq_conserved {g q : ℝ → ℝ → ℝ} {γ : ℝ → Fin 4 → ℝ} {J : Set ℝ}
    (hJ : Convex ℝ J) (hγ : IsBondiGeodesicOn g q γ J) {s₁ s₂ : ℝ} (hs₁ : s₁ ∈ J) (hs₂ : s₂ ∈ J) :
    bondiAngularMomentumSq (γ s₁) (deriv γ s₁) = bondiAngularMomentumSq (γ s₂) (deriv γ s₂) := by
  rw [isBondiGeodesicOn_iff] at hγ; obtain ⟨hr_ne, hpole, hdiff, hgeo⟩ := hγ
  have hderiv_F : ∀ s ∈ J, HasDerivAt (fun s ↦ bondiAngularMomentumSq (γ s) (deriv γ s)) 0 s := by
    intro s hs; have hdγ := hasDerivAt_pi.mp (hdiff s hs).1.hasDerivAt
    have hdv := hasDerivAt_pi.mp (hdiff s hs).2.hasDerivAt
    refine ((((hdγ 1).fun_pow 4).fun_mul (((hdv 2).fun_pow 2).fun_add
      (((hdγ 2).sin.fun_pow 2).fun_mul ((hdv 3).fun_pow 2)))).congr_of_eventuallyEq
      (Eventually.of_forall fun t ↦ bondiAngularMomentumSq_apply (γ t) (deriv γ t))).congr_deriv ?_
    have heq2 := hgeo s hs 2; have heq3 := hgeo s hs 3; have hr0 : γ s 1 ≠ 0 := hr_ne s hs
    simp only [Fin.sum_univ_four, bondiChristoffel_def, bondiInvMetric_def, bondiPartialMetric_def,
      Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val,
      Matrix.zero_apply] at heq2 heq3
    have hd2 : deriv (deriv γ) s 2 = -(2 / γ s 1) * deriv γ s 1 * deriv γ s 2 +
        Real.sin (γ s 2) * Real.cos (γ s 2) * (deriv γ s 3) ^ 2 := by
      have h2' : deriv (deriv γ) s 2 + ((2 / γ s 1) * deriv γ s 1 * deriv γ s 2 -
          Real.sin (γ s 2) * Real.cos (γ s 2) * (deriv γ s 3) ^ 2) = 0 := by
        convert heq2 using 2; field_simp [hr0]; ring
      linarith
    by_cases hsin0 : Real.sin (γ s 2) = 0
    · rw [hd2, hsin0, hpole s hs hsin0]; field_simp [hr0]; ring
    · have hd3 : deriv (deriv γ) s 3 = -(2 / γ s 1) * deriv γ s 1 * deriv γ s 3 -
          2 * (Real.cos (γ s 2) / Real.sin (γ s 2)) * deriv γ s 2 * deriv γ s 3 := by
        have h3' : deriv (deriv γ) s 3 + ((2 / γ s 1) * deriv γ s 1 * deriv γ s 3 +
            2 * (Real.cos (γ s 2) / Real.sin (γ s 2)) * deriv γ s 2 * deriv γ s 3) = 0 := by
          convert heq3 using 2; field_simp [hr0, hsin0]; ring
        linarith
      rw [hd2, hd3]; field_simp [hr0, hsin0]; ring
  exact isConst_of_hasDerivAt_zero_interior hJ
    (fun s hs ↦ (hderiv_F s hs).continuousAt.continuousWithinAt)
    (fun s hs ↦ hderiv_F s (interior_subset hs)) hs₁ hs₂

/-- Conservation of azimuthal angular momentum `r² sin² θ ψ'` along any Bondi–Sachs geodesic. -/
theorem bondiAzimuthalMomentum_conserved {g q : ℝ → ℝ → ℝ} {γ : ℝ → Fin 4 → ℝ} {J : Set ℝ}
    (hJ : Convex ℝ J) (hγ : IsBondiGeodesicOn g q γ J) {s₁ s₂ : ℝ} (hs₁ : s₁ ∈ J) (hs₂ : s₂ ∈ J) :
    (γ s₁ 1) ^ 2 * Real.sin (γ s₁ 2) ^ 2 * deriv γ s₁ 3 =
      (γ s₂ 1) ^ 2 * Real.sin (γ s₂ 2) ^ 2 * deriv γ s₂ 3 := by
  rw [isBondiGeodesicOn_iff] at hγ; obtain ⟨hr_ne, hpole, hdiff, hgeo⟩ := hγ
  have hdF : ∀ s ∈ J, HasDerivAt (fun t ↦ (γ t 1) ^ 2 * Real.sin (γ t 2) ^ 2 * deriv γ t 3) 0 s :=
    fun s hs ↦ by
      have hdγ := hasDerivAt_pi.mp (hdiff s hs).1.hasDerivAt
      have hdv := hasDerivAt_pi.mp (hdiff s hs).2.hasDerivAt
      refine ((((hdγ 1).fun_pow 2).fun_mul ((hdγ 2).sin.fun_pow 2)).fun_mul (hdv 3)).congr_deriv ?_
      have heq3 := hgeo s hs 3; have hr0 : γ s 1 ≠ 0 := hr_ne s hs
      simp only [Fin.sum_univ_four, bondiChristoffel_def, bondiInvMetric_def,
        bondiPartialMetric_def, Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
        Matrix.cons_val, Matrix.zero_apply] at heq3
      by_cases hsin0 : Real.sin (γ s 2) = 0
      · rw [hsin0, hpole s hs hsin0]; ring
      · have hd3 : deriv (deriv γ) s 3 = -(2 / γ s 1) * deriv γ s 1 * deriv γ s 3 -
            2 * (Real.cos (γ s 2) / Real.sin (γ s 2)) * deriv γ s 2 * deriv γ s 3 := by
          have h3' : deriv (deriv γ) s 3 + ((2 / γ s 1) * deriv γ s 1 * deriv γ s 3 +
              2 * (Real.cos (γ s 2) / Real.sin (γ s 2)) * deriv γ s 2 * deriv γ s 3) = 0 := by
            convert heq3 using 2; field_simp [hr0, hsin0]; ring
          linarith
        rw [hd3]; field_simp [hr0, hsin0]; ring
  exact isConst_of_hasDerivAt_zero_interior hJ
    (fun s hs ↦ (hdF s hs).continuousAt.continuousWithinAt)
    (fun s hs ↦ hdF s (interior_subset hs)) hs₁ hs₂

/-- Chain rule for a `C¹` function on `[0, ∞) × [0, ∞)` composed with `(α, β)`. -/
theorem hasDerivAt_comp_uncurry_Ici {f : ℝ → ℝ → ℝ}
    (hf : ContDiffOn ℝ 1 (Function.uncurry f) (Ici 0 ×ˢ Ici 0)) {α β : ℝ → ℝ} {α' β' s : ℝ}
    (hα : HasDerivAt α α' s) (hβ : HasDerivAt β β' s)
    (hmem : ∀ᶠ t in 𝓝 s, α t ∈ Ici (0 : ℝ) ∧ β t ∈ Ici (0 : ℝ)) :
    HasDerivAt (fun t ↦ f (α t) (β t))
      (derivWithin (fun u' ↦ f u' (β s)) (Ici 0) (α s) * α' +
        derivWithin (f (α s)) (Ici 0) (β s) * β') s := by
  have hs_mem : (α s, β s) ∈ Ici (0 : ℝ) ×ˢ Ici (0 : ℝ) := hmem.self_of_nhds
  have hfd := (hf.differentiableOn one_ne_zero (α s, β s) hs_mem).hasFDerivWithinAt
  have hinl : HasDerivWithinAt (fun u' ↦ f u' (β s))
      (fderivWithin ℝ (Function.uncurry f) (Ici 0 ×ˢ Ici 0) (α s, β s) (1, 0)) (Ici 0) (α s) :=
    (HasFDerivWithinAt.comp (g := Function.uncurry f) (t := Ici 0 ×ˢ Ici 0) (α s) hfd
      ((hasFDerivAt_prodMk_left (𝕜 := ℝ) (α s) (β s)).hasFDerivWithinAt (s := Ici 0))
      fun _ hu' ↦ ⟨hu', hs_mem.2⟩).hasDerivWithinAt
  have hinr : HasDerivWithinAt (f (α s))
      (fderivWithin ℝ (Function.uncurry f) (Ici 0 ×ˢ Ici 0) (α s, β s) (0, 1)) (Ici 0) (β s) :=
    (HasFDerivWithinAt.comp (g := Function.uncurry f) (t := Ici 0 ×ˢ Ici 0) (β s) hfd
      ((hasFDerivAt_prodMk_right (𝕜 := ℝ) (α s) (β s)).hasFDerivWithinAt (s := Ici 0))
      fun _ hr' ↦ ⟨hs_mem.1, hr'⟩).hasDerivWithinAt
  refine (hfd.comp_hasDerivAt s (hα.prodMk hβ) hmem).congr_deriv ?_
  have hsplit : (α', β') = α' • ((1 : ℝ), (0 : ℝ)) + β' • ((0 : ℝ), (1 : ℝ)) := by ext <;> simp
  rw [hsplit, map_add, map_smul, map_smul, hinl.derivWithin (uniqueDiffOn_Ici 0 (α s) hs_mem.1),
    hinr.derivWithin (uniqueDiffOn_Ici 0 (β s) hs_mem.2), smul_eq_mul, smul_eq_mul]; ring

/--
Conservation of metric energy `bondiQuadraticForm g q (γ s) (deriv γ s)` along any
Bondi–Sachs geodesic in `u ≥ 0, r ≥ 0` on a convex set `J` when `g, q` are `C¹` and `g ≠ 0`. -/
theorem bondiQuadraticForm_conserved {g q : ℝ → ℝ → ℝ}
    (hg_reg : ContDiffOn ℝ 1 (Function.uncurry g) (Ici 0 ×ˢ Ici 0))
    (hq_reg : ContDiffOn ℝ 1 (Function.uncurry q) (Ici 0 ×ˢ Ici 0))
    {γ : ℝ → Fin 4 → ℝ} {J : Set ℝ} (hJ : Convex ℝ J) (hγ : IsBondiGeodesicOn g q γ J)
    (hdom : ∀ s ∈ J, 0 ≤ γ s 0 ∧ 0 ≤ γ s 1 ∧ g (γ s 0) (γ s 1) ≠ 0)
    {s₁ s₂ : ℝ} (hs₁ : s₁ ∈ J) (hs₂ : s₂ ∈ J) :
    bondiQuadraticForm g q (γ s₁) (deriv γ s₁) = bondiQuadraticForm g q (γ s₂) (deriv γ s₂) := by
  rw [isBondiGeodesicOn_iff] at hγ; obtain ⟨hr_ne, hpole, hdiff, hgeo⟩ := hγ
  let E : ℝ → ℝ := fun s ↦ bondiQuadraticForm g q (γ s) (deriv γ s)
  have hcont_γ : ContinuousOn γ J := fun s hs ↦ (hdiff s hs).1.continuousAt.continuousWithinAt
  have hcont_v : ContinuousOn (deriv γ) J :=
    fun s hs ↦ (hdiff s hs).2.continuousAt.continuousWithinAt
  have hcont_ur : ContinuousOn (fun s ↦ (γ s 0, γ s 1)) J :=
    (continuous_apply 0 |>.comp_continuousOn hcont_γ).prodMk
      (continuous_apply 1 |>.comp_continuousOn hcont_γ)
  have hcont_g := hg_reg.continuousOn.comp hcont_ur fun s hs ↦ ⟨(hdom s hs).1, (hdom s hs).2.1⟩
  have hcont_q := hq_reg.continuousOn.comp hcont_ur fun s hs ↦ ⟨(hdom s hs).1, (hdom s hs).2.1⟩
  have hcont_E : ContinuousOn E J := by
    refine ContinuousOn.congr ?_ fun s _ ↦ bondiQuadraticForm_apply g q (γ s) (deriv γ s)
    have c (i : Fin 4) := continuous_apply i |>.comp_continuousOn hcont_v
    have cr := continuous_apply 1 |>.comp_continuousOn hcont_γ
    have cth :=
      Real.continuous_sin.comp_continuousOn (continuous_apply 2 |>.comp_continuousOn hcont_γ)
    exact ((((hcont_g.neg.mul hcont_q).mul ((c 0).pow 2)).sub
      (((continuousOn_const.mul hcont_g).mul (c 0)).mul (c 1))).add
      ((cr.pow 2).mul ((c 2).pow 2))).add (((cr.pow 2).mul (cth.pow 2)).mul ((c 3).pow 2))
  have hd_E : ∀ s ∈ interior J, HasDerivAt E 0 s := fun s hs_int ↦ by
    have hs : s ∈ J := interior_subset hs_int
    have hdγ := hasDerivAt_pi.mp (hdiff s hs).1.hasDerivAt
    have hdv := hasDerivAt_pi.mp (hdiff s hs).2.hasDerivAt
    have hmem : ∀ᶠ t in 𝓝 s, γ t 0 ∈ Ici (0 : ℝ) ∧ γ t 1 ∈ Ici (0 : ℝ) := by
      filter_upwards [mem_interior_iff_mem_nhds.mp hs_int] with t ht
      exact ⟨(hdom t ht).1, (hdom t ht).2.1⟩
    have hdg := hasDerivAt_comp_uncurry_Ici hg_reg (hdγ 0) (hdγ 1) hmem
    have hdq := hasDerivAt_comp_uncurry_Ici hq_reg (hdγ 0) (hdγ 1) hmem
    have hr2 := (hdγ 1).fun_pow 2
    have htot := (((hdg.fun_neg.fun_mul hdq).fun_mul ((hdv 0).fun_pow 2)).fun_sub
      (((hdg.const_mul 2).fun_mul (hdv 0)).fun_mul (hdv 1))).fun_add
      ((hr2.fun_mul ((hdv 2).fun_pow 2)).fun_add
        ((hr2.fun_mul ((hdγ 2).sin.fun_pow 2)).fun_mul ((hdv 3).fun_pow 2)))
    refine (htot.congr_of_eventuallyEq (Eventually.of_forall fun t ↦ by
      dsimp only [E]; rw [bondiQuadraticForm_apply]; ring)).congr_deriv ?_
    have hr0 : γ s 1 ≠ 0 := hr_ne s hs; have hg0 : g (γ s 0) (γ s 1) ≠ 0 := (hdom s hs).2.2
    have hd (i : Fin 4) := eq_neg_of_add_eq_zero_left (hgeo s hs i)
    have hd0 := hd 0; have hd1 := hd 1; have hd2 := hd 2
    simp only [Fin.sum_univ_four, bondiChristoffel_def, bondiInvMetric_def, bondiPartialMetric_def,
      Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val,
      Matrix.zero_apply] at hd0 hd1 hd2
    by_cases hsin0 : Real.sin (γ s 2) = 0
    · rw [hd0, hd1, hd2, hsin0, hpole s hs hsin0]; field_simp [hg0, hr0]; ring
    · have hd3 := hd 3
      simp only [Fin.sum_univ_four, bondiChristoffel_def, bondiInvMetric_def,
        bondiPartialMetric_def, Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
        Matrix.cons_val, Matrix.zero_apply] at hd3
      rw [hd0, hd1, hd2, hd3]; field_simp [hg0, hr0, hsin0]; ring
  exact isConst_of_hasDerivAt_zero_interior hJ hcont_E hd_E hs₁ hs₂

/-! ### Internal decay and metric helpers on `InSpaceX` -/

private lemma integral_Ioi_rpow_neg {a p : ℝ} (ha : 0 < a) (hp : 1 < p) (r : ℝ) (hr : 0 ≤ r) :
    IntegrableOn (fun s : ℝ ↦ (a + s) ^ (-p)) (Ioi r) ∧
      (∫ s in Ioi r, (a + s) ^ (-p)) = 1 / ((p - 1) * (a + r) ^ (p - 1)) := by
  let F : ℝ → ℝ := fun s ↦ -(a + s) ^ (1 - p) / (p - 1); have hp1 : 0 < p - 1 := sub_pos.mpr hp
  have hderiv : ∀ s ∈ Ici r, HasDerivAt F ((a + s) ^ (-p)) s := fun s hs ↦ by
    have has : 0 < a + s := by linarith [mem_Ici.mp hs]
    refine ((((hasDerivAt_id s).const_add a).rpow_const (Or.inl has.ne')
      (p := 1 - p)).neg.div_const (p - 1)).congr_deriv ?_
    simp only [id_eq, one_mul, show (1 - p) - 1 = -p from by ring]; field_simp [hp1.ne']; ring
  have hnonneg : ∀ s ∈ Ioi r, 0 ≤ (a + s) ^ (-p) :=
    fun s hs ↦ Real.rpow_nonneg (by linarith [mem_Ioi.mp hs]) _
  have hlim : Tendsto F atTop (𝓝 0) := by
    have h2 := ((tendsto_rpow_neg_atTop hp1).comp
      (tendsto_atTop_add_const_left atTop a tendsto_id)).congr
      fun s ↦ congrArg ((a + s) ^ ·) (by ring : -(p - 1) = 1 - p)
    simpa [F, zero_div] using h2.neg.div_const (p - 1)
  refine ⟨integrableOn_Ioi_deriv_of_nonneg' hderiv hnonneg hlim, ?_⟩
  rw [integral_Ioi_of_hasDerivAt_of_nonneg' hderiv hnonneg hlim, zero_sub]; simp only [F, neg_div,
    neg_neg]; rw [show 1 - p = -(p - 1) from by ring, Real.rpow_neg (by linarith)]
  field_simp [hp1.ne']

private lemma abs_radialAvg_le_priv {ε : ℝ} (hε₀ : 0 < ε) (hε₁ : ε < 1) {h : ℝ → ℝ → ℝ}
    (hh : InSpaceX ε h) {u r : ℝ} (hu : 0 ≤ u) (hr : 0 ≤ r) :
    |radialAvg (h u) r| ≤ xNorm ε h / ((1 - ε) * (1 + u + r) ^ ε) := by
  have h1e : 0 < 1 - ε := sub_pos.mpr hε₁; have hur : 0 < 1 + u + r := by linarith
  have hx0 : 0 ≤ xNorm ε h := xNorm_nonneg ε h
  rcases eq_or_lt_of_le hr with rfl | hr_pos
  · rw [radialAvg_zero]; exact (abs_apply_le_of_inSpaceX hh hu le_rfl).trans
      (div_le_div_of_nonneg_left hx0 (mul_pos h1e (Real.rpow_pos_of_pos hur _))
        (mul_le_of_le_one_left (Real.rpow_nonneg hur.le _) (by linarith)))
  · rw [radialAvg_of_ne_zero hr_pos.ne', abs_div, abs_of_pos hr_pos, div_le_iff₀ hr_pos]
    have hint_abs : IntervalIntegrable (fun s ↦ |h u s|) volume 0 r :=
      (((contDiffOn_slice_of_inSpaceX hh hu).continuousOn.mono
        Icc_subset_Ici_self).abs).intervalIntegrable_of_Icc hr
    have hint_maj : IntervalIntegrable (fun s ↦ xNorm ε h * (1 + u + s) ^ (-ε)) volume 0 r :=
      (continuousOn_const.mul ((continuousOn_const.add continuousOn_id).rpow_const
        fun s hs ↦ Or.inl (by dsimp; linarith [hs.1]))).intervalIntegrable_of_Icc hr
    let G : ℝ → ℝ := fun s ↦ xNorm ε h * (1 + u + s) ^ (1 - ε) / (1 - ε)
    have hG : ∀ s ∈ uIcc 0 r, HasDerivAt G (xNorm ε h * (1 + u + s) ^ (-ε)) s := fun s hs ↦ by
      rw [uIcc_of_le hr] at hs; have hus : 0 < 1 + u + s := by linarith [hs.1]
      refine (((((hasDerivAt_id s).const_add (1 + u)).rpow_const (Or.inl hus.ne')
        (p := 1 - ε)).const_mul (xNorm ε h)).div_const (1 - ε)).congr_deriv ?_
      simp only [id_eq, one_mul, show (1 - ε) - 1 = -ε from by ring]; field_simp [h1e.ne']
    have hle : |∫ s in (0 : ℝ)..r, h u s| ≤ G r - G 0 :=
      (intervalIntegral.abs_integral_le_integral_abs hr).trans
        ((intervalIntegral.integral_mono_on hr hint_abs hint_maj fun s hs ↦ by
          rw [Real.rpow_neg (by linarith [hs.1]), ← div_eq_mul_inv]
          exact abs_apply_le_of_inSpaceX hh hu hs.1).trans_eq
          (intervalIntegral.integral_eq_sub_of_hasDerivAt hG hint_maj))
    have hp1 : (1 + u + r) ^ (1 - ε) * (1 + u + r) ^ ε = 1 + u + r := by
      rw [← Real.rpow_add hur, sub_add_cancel, Real.rpow_one]
    have hp2 : 1 + u ≤ (1 + u) ^ (1 - ε) * (1 + u + r) ^ ε := by
      have hu1 : (0 : ℝ) ≤ 1 + u := by linarith
      conv_lhs => rw [show (1 + u : ℝ) = (1 + u) ^ (1 - ε) * (1 + u) ^ ε from by
        rw [← Real.rpow_add (by linarith), sub_add_cancel, Real.rpow_one] ]
      exact mul_le_mul_of_nonneg_left
        (Real.rpow_le_rpow hu1 (by linarith : 1 + u ≤ 1 + u + r) hε₀.le)
        (Real.rpow_nonneg hu1 _)
    calc |∫ s in (0 : ℝ)..r, h u s|
        ≤ xNorm ε h * ((1 + u + r) ^ (1 - ε) - (1 + u + 0) ^ (1 - ε)) / (1 - ε) :=
          hle.trans_eq (by simp only [G]; ring)
      _ ≤ xNorm ε h * (r / (1 + u + r) ^ ε) / (1 - ε) := by
          gcongr; refine (le_div_iff₀ (Real.rpow_pos_of_pos hur _)).mpr ?_
          rw [add_zero, sub_mul, hp1]; linarith
      _ = xNorm ε h / ((1 - ε) * (1 + u + r) ^ ε) * r := by
          field_simp [h1e.ne', (Real.rpow_pos_of_pos hur ε).ne']

private lemma abs_sub_radialAvg_le_priv {ε : ℝ} (hε₀ : 0 < ε) (hε₁ : ε < 1) {h : ℝ → ℝ → ℝ}
    (hh : InSpaceX ε h) {u r : ℝ} (hu : 0 ≤ u) (hr : 0 ≤ r) :
    |h u r - radialAvg (h u) r| ≤
      (5 / (ε * (1 - ε))) * xNorm ε h * r / (1 + u + r) ^ (1 + ε) := by
  have h1e : 0 < 1 - ε := sub_pos.mpr hε₁; have hx0 : 0 ≤ xNorm ε h := xNorm_nonneg ε h
  have hur : 0 < 1 + u + r := by linarith
  by_cases hreg : r ≤ 1 + u
  · have hslice := contDiffOn_slice_of_inSpaceX hh hu
    have hcomp_c : ContinuousOn (fun t ↦ h u (t * r)) (Icc 0 1) :=
      hslice.continuousOn.comp (continuous_id.mul continuous_const).continuousOn
        fun _ ht ↦ mul_nonneg ht.1 hr
    rw [radialAvg_eq_integral_unit_of_nonneg hr (hslice.continuousOn.mono Icc_subset_Ici_self),
      show h u r - (∫ t in (0 : ℝ)..1, h u (t * r)) = ∫ t in (0 : ℝ)..1, (h u r - h u (t * r))
        from by rw [intervalIntegral.integral_sub intervalIntegrable_const
          (hcomp_c.intervalIntegrable_of_Icc zero_le_one)]; simp]
    have hmvt : ∀ t ∈ Icc (0 : ℝ) 1, |h u r - h u (t * r)| ≤ xNorm ε h * r / (1 + u) ^ (1 + ε) :=
      fun t ht ↦ by
        have htr_le : t * r ≤ r := mul_le_of_le_one_left hr ht.2
        have htr_nn : 0 ≤ t * r := mul_nonneg ht.1 hr
        have hmv := Convex.norm_image_sub_le_of_norm_hasDerivWithin_le (f := h u)
          (s := Icc (t * r) r) (f' := derivWithin (h u) (Ici 0))
          (C := xNorm ε h / (1 + u) ^ (1 + ε))
          (fun τ hτ ↦ ((hslice.differentiableOn one_ne_zero τ
            (htr_nn.trans hτ.1)).hasDerivWithinAt).mono fun _ hy ↦ htr_nn.trans hy.1)
          (fun τ hτ ↦ by rw [Real.norm_eq_abs]; exact (abs_derivWithin_le_of_inSpaceX hh hu
            (htr_nn.trans hτ.1)).trans (div_le_div_of_nonneg_left hx0
              (Real.rpow_pos_of_pos (by linarith) _)
              (Real.rpow_le_rpow (by linarith) (by linarith [htr_nn, hτ.1]) (by linarith))))
          (convex_Icc (t * r) r) (left_mem_Icc.mpr htr_le) (right_mem_Icc.mpr htr_le)
        simp only [Real.norm_eq_abs, abs_of_nonneg (sub_nonneg.mpr htr_le)] at hmv
        exact hmv.trans ((mul_le_mul_of_nonneg_left (by linarith : r - t * r ≤ r)
          (div_nonneg hx0 (Real.rpow_nonneg (by linarith) _))).trans_eq (by ring))
    have h1 : |∫ t in (0 : ℝ)..1, (h u r - h u (t * r))| ≤ xNorm ε h * r / (1 + u) ^ (1 + ε) :=
      ((intervalIntegral.abs_integral_le_integral_abs zero_le_one).trans
        (intervalIntegral.integral_mono_on zero_le_one
          (((continuousOn_const.sub hcomp_c).abs).intervalIntegrable_of_Icc zero_le_one)
          intervalIntegrable_const hmvt)).trans_eq (by simp)
    have h2pow : (1 + u + r) ^ (1 + ε) ≤ 4 * (1 + u) ^ (1 + ε) :=
      (Real.rpow_le_rpow hur.le (by linarith : 1 + u + r ≤ 2 * (1 + u)) (by linarith)).trans
        ((Real.mul_rpow zero_le_two (by linarith)).trans_le ((mul_le_mul_of_nonneg_right
          (Real.rpow_le_rpow_of_exponent_le one_le_two (by linarith : 1 + ε ≤ 2))
          (Real.rpow_nonneg (by linarith) _)).trans_eq (by norm_num)))
    have hc4 : 4 ≤ 5 / (ε * (1 - ε)) := by rw [le_div_iff₀ (mul_pos hε₀ h1e)]; nlinarith
    exact ((h1.trans_eq (by field_simp : _ = 4 * xNorm ε h * r / (4 * (1 + u) ^ (1 + ε)))).trans
      (div_le_div_of_nonneg_left (by positivity) (Real.rpow_pos_of_pos hur _) h2pow)).trans
      (by gcongr)
  · push Not at hreg
    have h1 : |h u r - radialAvg (h u) r| ≤
        ((2 - ε) / (1 - ε)) * xNorm ε h * (1 + u + r) / (1 + u + r) ^ (1 + ε) :=
      ((abs_sub _ _).trans (add_le_add (abs_apply_le_of_inSpaceX hh hu hr)
        (abs_radialAvg_le_priv hε₀ hε₁ hh hu hr))).trans_eq (by
          rw [Real.rpow_add hur, Real.rpow_one]
          field_simp [h1e.ne', (Real.rpow_pos_of_pos hur ε).ne', hur.ne']; ring)
    have hfac : (2 - ε) / (1 - ε) * 2 ≤ 5 / (ε * (1 - ε)) := by
      rw [div_mul_eq_mul_div, div_le_div_iff₀ h1e (mul_pos hε₀ h1e)]
      linarith [mul_le_mul_of_nonneg_right
        (by nlinarith [sq_nonneg (ε - 1)] : (2 - ε) * 2 * ε ≤ 5) h1e.le]
    refine h1.trans (div_le_div_of_nonneg_right ?_ (Real.rpow_nonneg hur.le _))
    exact ((mul_le_mul_of_nonneg_left (by linarith : 1 + u + r ≤ 2 * r)
      (mul_nonneg (div_nonneg (by linarith) h1e.le) hx0)).trans_eq
      (by ring : _ = ((2 - ε) / (1 - ε) * 2) * xNorm ε h * r)).trans (by gcongr)

private lemma metricIntegrand_le_priv {ε : ℝ} (hε₀ : 0 < ε) (hε₁ : ε < 1) {h : ℝ → ℝ → ℝ}
    (hh : InSpaceX ε h) {u r : ℝ} (hu : 0 ≤ u) (hr : 0 < r) :
    metricIntegrand h u r ≤
      (5 / (ε * (1 - ε))) ^ 2 * xNorm ε h ^ 2 * (1 + u + r) ^ (-(1 + 2 * ε)) := by
  rw [metricIntegrand_def, divRadius_of_ne_zero hr.ne']; have hur : 0 < 1 + u + r := by linarith
  have hsq : (h u r - radialAvg (h u) r) ^ 2 ≤
      ((5 / (ε * (1 - ε))) * xNorm ε h * r / (1 + u + r) ^ (1 + ε)) ^ 2 := by
    rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _)
      (abs_sub_radialAvg_le_priv hε₀ hε₁ hh hu hr.le) 2
  calc (h u r - radialAvg (h u) r) ^ 2 / r
      ≤ (5 / (ε * (1 - ε))) ^ 2 * xNorm ε h ^ 2 * r / (1 + u + r) ^ (2 + 2 * ε) :=
        (div_le_div_of_nonneg_right hsq hr.le).trans_eq (by
          rw [show (2 + 2 * ε : ℝ) = (1 + ε) * 2 from by ring, Real.rpow_mul hur.le, Real.rpow_two]
          field_simp [hr.ne'])
    _ ≤ (5 / (ε * (1 - ε))) ^ 2 * xNorm ε h ^ 2 * (1 + u + r) / (1 + u + r) ^ (2 + 2 * ε) := by
        gcongr; linarith
    _ = (5 / (ε * (1 - ε))) ^ 2 * xNorm ε h ^ 2 * (1 + u + r) ^ (-(1 + 2 * ε)) := by
        rw [Real.rpow_neg hur.le, show (2 + 2 * ε : ℝ) = 1 + (1 + 2 * ε) from by ring,
          Real.rpow_add hur, Real.rpow_one]
        field_simp [hur.ne', (Real.rpow_pos_of_pos hur (1 + 2 * ε)).ne']

/-- On each `u`-slice, `metricIntegrand h u` is continuous on `[0, ∞)`. -/
theorem continuousOn_metricIntegrand_Ici {h : ℝ → ℝ → ℝ} {u : ℝ}
    (hslice : ContDiffOn ℝ 1 (h u) (Ici 0)) : ContinuousOn (metricIntegrand h u) (Ici 0) := by
  intro s hs; rcases eq_or_lt_of_le (mem_Ici.mp hs) with rfl | hs_pos
  · rw [← continuousWithinAt_sdiff_self,
      show Ici (0 : ℝ) \ {0} = Ioi 0 from ext fun x ↦ by simp [lt_iff_le_and_ne, eq_comm],
      ContinuousWithinAt, metricIntegrand_def, divRadius_zero]
    have hmul : Tendsto (fun x : ℝ ↦ x * (divRadius (fun t ↦ h u t - radialAvg (h u) t) x) ^ 2)
        (𝓝[>] 0) (𝓝 0) := by
      simpa using (tendsto_id.mono_left nhdsWithin_le_nhds).mul
        ((tendsto_divRadius_sub_radialAvg_zero hslice).pow 2)
    refine hmul.congr' (eventually_nhdsWithin_of_forall fun x hx ↦ ?_)
    have hx0 : x ≠ 0 := (mem_Ioi.mp hx).ne'
    rw [metricIntegrand_def, divRadius_of_ne_zero hx0, divRadius_of_ne_zero hx0]; field_simp [hx0]
  · have hopen : ContinuousOn (fun x ↦ (h u x - radialAvg (h u) x) ^ 2 / x) (Ioi 0) :=
      (((hslice.continuousOn.mono Ioi_subset_Ici_self).sub
        ((continuousOn_radialAvg_Ici hslice.continuousOn).mono Ioi_subset_Ici_self)).pow 2).div
        continuousOn_id fun _ hx ↦ (mem_Ioi.mp hx).ne'
    exact ((hopen.congr fun x hx ↦ by
      rw [metricIntegrand_def, divRadius_of_ne_zero (mem_Ioi.mp hx).ne']).continuousAt
      (Ioi_mem_nhds hs_pos)).continuousWithinAt

/-- Tail integrability and uniform upper bound for `∫_{r}^∞ metricIntegrand h u s ds`. -/
theorem integrableOn_and_integral_metricIntegrand_le {ε : ℝ} (hε₀ : 0 < ε) (hε₁ : ε < 1)
    {h : ℝ → ℝ → ℝ} (hh : InSpaceX ε h) {u r : ℝ} (hu : 0 ≤ u) (hr : 0 ≤ r) :
    IntegrableOn (metricIntegrand h u) (Ioi r) ∧
      (∫ s in Ioi r, metricIntegrand h u s) ≤
        (5 / (ε * (1 - ε))) ^ 2 * xNorm ε h ^ 2 / (2 * ε * (1 + u + r) ^ (2 * ε)) := by
  have hpow := integral_Ioi_rpow_neg (a := 1 + u) (p := 1 + 2 * ε) (by linarith) (by linarith) r hr
  let maj : ℝ → ℝ := fun s ↦ (5 / (ε * (1 - ε))) ^ 2 * xNorm ε h ^ 2 * (1 + u + s) ^ (-(1 + 2 * ε))
  have hmaj_int : IntegrableOn maj (Ioi r) := hpow.1.const_mul _
  have hint : IntegrableOn (metricIntegrand h u) (Ioi r) :=
    hmaj_int.mono' (((continuousOn_metricIntegrand_Ici (contDiffOn_slice_of_inSpaceX hh hu)).mono
      ((Ioi_subset_Ioi hr).trans Ioi_subset_Ici_self)).aestronglyMeasurable measurableSet_Ioi)
      (ae_restrict_of_forall_mem measurableSet_Ioi fun s hs ↦ by
        have hs0 : 0 < s := hr.trans_lt hs
        have hnn : 0 ≤ metricIntegrand h u s := by
          rw [metricIntegrand_def, divRadius_of_ne_zero hs0.ne']
          exact div_nonneg (sq_nonneg _) hs0.le
        rw [Real.norm_of_nonneg hnn]
        exact metricIntegrand_le_priv hε₀ hε₁ hh hu hs0)
  refine ⟨hint, (setIntegral_mono_on hint hmaj_int measurableSet_Ioi fun s hs ↦
    metricIntegrand_le_priv hε₀ hε₁ hh hu (hr.trans_lt hs)).trans ?_⟩
  dsimp only [maj]; rw [integral_const_mul, hpow.2, show 1 + 2 * ε - 1 = 2 * ε from by ring]
  ring_nf; rfl

/-! ### Vanishing of the final Bondi mass for `1 / 2 < ε < 1` -/

/--
Pointwise asymptotic bound on `1 - metricG h u r` for `h ∈ InSpaceX ε` (`0 < ε < 1`). -/
theorem one_sub_metricG_le {ε : ℝ} (hε₀ : 0 < ε) (hε₁ : ε < 1)
    {h : ℝ → ℝ → ℝ} (hh : InSpaceX ε h) {u r : ℝ} (hu : 0 ≤ u) (hr : 0 ≤ r) :
    1 - metricG h u r ≤
      2 * Real.pi * (5 / (ε * (1 - ε))) ^ 2 * xNorm ε h ^ 2 / (ε * (1 + u + r) ^ (2 * ε)) := by
  have hint := integrableOn_and_integral_metricIntegrand_le hε₀ hε₁ hh hu hr; rw [metricG_def]
  have hexp : 1 - Real.exp (-4 * Real.pi * ∫ r' in Ioi r, metricIntegrand h u r') ≤
      4 * Real.pi * ∫ r' in Ioi r, metricIntegrand h u r' := by
    linarith [Real.add_one_le_exp (-4 * Real.pi * ∫ r' in Ioi r, metricIntegrand h u r')]
  exact hexp.trans ((mul_le_mul_of_nonneg_left hint.2 (by positivity)).trans_eq (by ring))

/--
For any `h ∈ InSpaceX ε` (`0 < ε < 1`) and `u ≥ 0`, `metricG h u r → 1` as `r → ∞`. -/
theorem tendsto_metricG_atTop_one {ε : ℝ} (hε₀ : 0 < ε) (hε₁ : ε < 1)
    {h : ℝ → ℝ → ℝ} (hh : InSpaceX ε h) {u : ℝ} (hu : 0 ≤ u) :
    Tendsto (metricG h u) atTop (𝓝 1) := by
  let C : ℝ := 2 * Real.pi * (5 / (ε * (1 - ε))) ^ 2 * xNorm ε h ^ 2 / ε
  have hlim_sub : Tendsto (fun r ↦ 1 - metricG h u r) atTop (𝓝 0) := by
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds
      (h := fun r ↦ C * (1 + u + r) ^ (-(2 * ε))) ?_ ?_ ?_
    · simpa [mul_zero] using ((tendsto_rpow_neg_atTop (by positivity : 0 < 2 * ε)).comp
        (tendsto_atTop_add_const_left atTop (1 + u) tendsto_id)).const_mul C
    · filter_upwards [eventually_ge_atTop (0 : ℝ)] with r hr
      exact sub_nonneg.mpr (metricG_le_one h u hr)
    · filter_upwards [eventually_ge_atTop (0 : ℝ)] with r hr
      exact (one_sub_metricG_le hε₀ hε₁ hh hu hr).trans_eq
        (by rw [Real.rpow_neg (by linarith)]; dsimp only [C]; ring)
  simpa using (tendsto_const_nhds (x := (1 : ℝ)).sub hlim_sub)

/--
When `1 / 2 < ε < 1`, `(r / 2) * (1 - metricG h u r) → 0` as `r → ∞` for all `u ≥ 0`. -/
theorem tendsto_half_mul_one_sub_metricG {ε : ℝ} (hε₀ : 1 / 2 < ε) (hε₁ : ε < 1)
    {h : ℝ → ℝ → ℝ} (hh : InSpaceX ε h) {u : ℝ} (hu : 0 ≤ u) :
    Tendsto (fun r ↦ (r / 2) * (1 - metricG h u r)) atTop (𝓝 0) := by
  have hε_pos : 0 < ε := by linarith
  let C : ℝ := Real.pi * (5 / (ε * (1 - ε))) ^ 2 * xNorm ε h ^ 2 / ε
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds
    (h := fun r ↦ C * (1 + u + r) ^ (-(2 * ε - 1))) ?_ ?_ ?_
  · simpa [mul_zero] using ((tendsto_rpow_neg_atTop (by linarith : 0 < 2 * ε - 1)).comp
      (tendsto_atTop_add_const_left atTop (1 + u) tendsto_id)).const_mul C
  · filter_upwards [eventually_ge_atTop (0 : ℝ)] with r hr
    exact mul_nonneg (by positivity) (sub_nonneg.mpr (metricG_le_one h u hr))
  · filter_upwards [eventually_ge_atTop (0 : ℝ)] with r hr
    have hur : 0 < 1 + u + r := by linarith
    calc (r / 2) * (1 - metricG h u r)
        ≤ C * r / (1 + u + r) ^ (2 * ε) := (mul_le_mul_of_nonneg_left
          (one_sub_metricG_le hε_pos hε₁ hh hu hr) (by positivity)).trans_eq (by dsimp [C]; ring)
      _ ≤ C * (1 + u + r) / (1 + u + r) ^ (2 * ε) := div_le_div_of_nonneg_right
          (mul_le_mul_of_nonneg_left (by linarith) (by dsimp [C]; positivity))
          (Real.rpow_nonneg hur.le _)
      _ = C * (1 + u + r) ^ (-(2 * ε - 1)) := by
          rw [Real.rpow_neg hur.le, show (2 * ε : ℝ) = 1 + (2 * ε - 1) from by ring,
            Real.rpow_add hur, Real.rpow_one]
          field_simp [hur.ne', (Real.rpow_pos_of_pos hur (2 * ε - 1)).ne']; congr 2; ring

/-- Decomposition `∫_{x}^∞ f = ∫_{0}^∞ f - ∫_{0}^{x} f` for `metricIntegrand h u`. -/
theorem split_tail_integral_metricIntegrand {ε : ℝ} (hε₀ : 0 < ε) (hε₁ : ε < 1)
    {h : ℝ → ℝ → ℝ} (hh : InSpaceX ε h) {u x : ℝ} (hu : 0 ≤ u) (hx : 0 ≤ x) :
    (∫ s in Ioi x, metricIntegrand h u s) =
      (∫ s in Ioi (0 : ℝ), metricIntegrand h u s) - ∫ s in (0 : ℝ)..x, metricIntegrand h u s := by
  have hint0 := (integrableOn_and_integral_metricIntegrand_le hε₀ hε₁ hh hu le_rfl).1
  rw [intervalIntegral.integral_of_le hx]
  have hdisj : Disjoint (Ioc (0 : ℝ) x) (Ioi x) :=
    disjoint_left.mpr fun _ hy1 hy2 ↦ not_lt_of_ge hy1.2 (mem_Ioi.mp hy2)
  have hsum := setIntegral_union hdisj measurableSet_Ioi (hint0.mono_set Ioc_subset_Ioi_self)
    (hint0.mono_set (Ioi_subset_Ioi hx))
  rw [Ioc_union_Ioi_eq_Ioi hx] at hsum; linarith

private lemma hasDerivAt_metricG_of_pos {ε : ℝ} (hε₀ : 0 < ε) (hε₁ : ε < 1)
    {h : ℝ → ℝ → ℝ} (hh : InSpaceX ε h) {u r : ℝ} (hu : 0 ≤ u) (hr : 0 < r) :
    HasDerivAt (metricG h u)
      (4 * Real.pi * (h u r - radialAvg (h u) r) ^ 2 / r * metricG h u r) r := by
  have hcont_f := continuousOn_metricIntegrand_Ici (contDiffOn_slice_of_inSpaceX hh hu)
  have hprim : HasDerivAt (fun x ↦ ∫ s in (0 : ℝ)..x, metricIntegrand h u s)
      (metricIntegrand h u r) r :=
    intervalIntegral.integral_hasDerivAt_right
      (ContinuousOn.intervalIntegrable_of_Icc hr.le (hcont_f.mono Icc_subset_Ici_self))
      ((hcont_f.mono (Ioo_subset_Icc_self.trans Icc_subset_Ici_self)).stronglyMeasurableAtFilter
        isOpen_Ioo r ⟨hr, lt_add_one r⟩) (hcont_f.continuousAt (Ici_mem_nhds hr))
  have htail : HasDerivAt (fun x ↦ -4 * Real.pi * ∫ s in Ioi x, metricIntegrand h u s)
      (4 * Real.pi * metricIntegrand h u r) r := by
    refine ((((hasDerivAt_const r (∫ s in Ioi (0 : ℝ), metricIntegrand h u s)).sub
      hprim).const_mul (-4 * Real.pi)).congr_of_eventuallyEq ?_).congr_deriv (by ring)
    filter_upwards [Ioi_mem_nhds hr] with x hx
    exact congrArg (-4 * Real.pi * ·)
      (split_tail_integral_metricIntegrand hε₀ hε₁ hh hu (mem_Ioi.mp hx).le)
  refine (htail.exp.congr_of_eventuallyEq
    (Eventually.of_forall fun x ↦ (metricG_def h u x).symm)).congr_deriv ?_
  rw [← metricG_def h u r, metricIntegrand_def, divRadius_of_ne_zero hr.ne']; ring

private lemma continuousOn_primitive_Ici {f : ℝ → ℝ} (hf : ContinuousOn f (Ici 0)) :
    ContinuousOn (fun x ↦ ∫ s in (0 : ℝ)..x, f s) (Ici 0) :=
  fun x hx ↦ ((intervalIntegral.continuousOn_primitive_Icc (μ := volume)
    (hf.mono Icc_subset_Ici_self).integrableOn_Icc).congr (fun y hy ↦ by
      rw [intervalIntegral.integral_of_le hy.1, ← integral_Icc_eq_integral_Ioc])
    x ⟨mem_Ici.mp hx, by linarith⟩).mono_of_mem_nhdsWithin
    (inter_mem self_mem_nhdsWithin (nhdsWithin_le_nhds (Iic_mem_nhds (lt_add_one x))))

/-- Continuity of `metricG h u` on `[0, ∞)` for `h ∈ InSpaceX ε` (`0 < ε < 1`). -/
theorem continuousOn_metricG_Ici {ε : ℝ} (hε₀ : 0 < ε) (hε₁ : ε < 1)
    {h : ℝ → ℝ → ℝ} (hh : InSpaceX ε h) {u : ℝ} (hu : 0 ≤ u) :
    ContinuousOn (metricG h u) (Ici 0) :=
  (Real.continuous_exp.comp_continuousOn ((continuousOn_const (c := -4 * Real.pi)).mul
    ((continuousOn_const (c := ∫ s in Ioi (0 : ℝ), metricIntegrand h u s)).sub
      (continuousOn_primitive_Ici (continuousOn_metricIntegrand_Ici
        (contDiffOn_slice_of_inSpaceX hh hu)))))).congr fun x hx ↦
    (metricG_def h u x).trans (by rw [split_tail_integral_metricIntegrand hε₀ hε₁ hh hu hx]; rfl)

private lemma integrableOn_bcMassIntegrand_and_le {ε : ℝ} (hε₀ : 1 / 2 < ε) (hε₁ : ε < 1)
    {h : ℝ → ℝ → ℝ} (hh : InSpaceX ε h) {u : ℝ} (hu : 0 ≤ u) :
    IntegrableOn
      (fun r ↦ (metricQ h u r / metricG h u r) * (h u r - radialAvg (h u) r) ^ 2) (Ioi 0) ∧
      (∫ r in Ioi 0, (metricQ h u r / metricG h u r) * (h u r - radialAvg (h u) r) ^ 2) ≤
        (5 / (ε * (1 - ε))) ^ 2 * xNorm ε h ^ 2 / ((2 * ε - 1) * (1 + u) ^ (2 * ε - 1)) := by
  have hε_pos : 0 < ε := by linarith
  have h1e : 0 < 1 - ε := sub_pos.mpr hε₁; have hx0 : 0 ≤ xNorm ε h := xNorm_nonneg ε h
  have hint_mi := (integrableOn_and_integral_metricIntegrand_le hε_pos hε₁ hh hu le_rfl).1
  have hpow := integral_Ioi_rpow_neg (a := 1 + u) (p := 2 * ε) (by linarith) (by linarith) 0 le_rfl
  have hslice := contDiffOn_slice_of_inSpaceX hh hu
  have hg_cont := continuousOn_metricG_Ici hε_pos hε₁ hh hu
  have hf_cont : ContinuousOn
      (fun r ↦ (metricQ h u r / metricG h u r) * (h u r - radialAvg (h u) r) ^ 2) (Ici 0) :=
    (((continuousOn_radialAvg_Ici hg_cont).congr fun r _ ↦ metricQ_def h u r).div hg_cont
      fun r _ ↦ (metricG_pos h u r).ne').mul
      ((hslice.continuousOn.sub (continuousOn_radialAvg_Ici hslice.continuousOn)).pow 2)
  have hpt : ∀ r > (0 : ℝ),
      (metricQ h u r / metricG h u r) * (h u r - radialAvg (h u) r) ^ 2 ≤
        (5 / (ε * (1 - ε))) ^ 2 * xNorm ε h ^ 2 * (1 + u + r) ^ (-(2 * ε)) := fun r hr ↦ by
    have hqg_le : metricQ h u r / metricG h u r ≤ 1 :=
      (div_le_one (metricG_pos h u r)).mpr (metricQ_le_metricG hint_mi hr.le)
    have hur : 0 < 1 + u + r := by linarith
    have hmi := metricIntegrand_le_priv hε_pos hε₁ hh hu hr
    rw [metricIntegrand_def, divRadius_of_ne_zero hr.ne', div_le_iff₀ hr] at hmi
    have hsq : (h u r - radialAvg (h u) r) ^ 2 ≤
        (5 / (ε * (1 - ε))) ^ 2 * xNorm ε h ^ 2 * (1 + u + r) ^ (-(2 * ε)) :=
      (hmi.trans (mul_le_mul_of_nonneg_left (by linarith : r ≤ 1 + u + r)
        (mul_nonneg (by positivity) (Real.rpow_nonneg hur.le _)))).trans_eq (by
          rw [mul_assoc, ← Real.rpow_add_one hur.ne',
            show -(1 + 2 * ε) + 1 = -(2 * ε) from by ring])
    exact (mul_le_mul_of_nonneg_right hqg_le (sq_nonneg _)).trans (by rw [one_mul]; exact hsq)
  let maj : ℝ → ℝ := fun r ↦ (5 / (ε * (1 - ε))) ^ 2 * xNorm ε h ^ 2 * (1 + u + r) ^ (-(2 * ε))
  have hmaj_int : IntegrableOn maj (Ioi 0) := hpow.1.const_mul _
  have hint := hmaj_int.mono' ((hf_cont.mono Ioi_subset_Ici_self).aestronglyMeasurable
    measurableSet_Ioi) (ae_restrict_of_forall_mem measurableSet_Ioi fun r hr ↦ by
      have hr_pos : 0 < r := mem_Ioi.mp hr
      have hq_nn : 0 ≤ metricQ h u r := by
        rw [metricQ_def, radialAvg_of_ne_zero hr_pos.ne']
        exact div_nonneg (intervalIntegral.integral_nonneg hr_pos.le
          fun s _ ↦ (metricG_pos h u s).le) hr_pos.le
      rw [Real.norm_of_nonneg (mul_nonneg (div_nonneg hq_nn (metricG_pos h u r).le) (sq_nonneg _))]
      exact hpt r hr_pos)
  refine ⟨hint, (setIntegral_mono_on hint hmaj_int measurableSet_Ioi
    fun r hr ↦ hpt r (mem_Ioi.mp hr)).trans ?_⟩
  dsimp only [maj]; rw [integral_const_mul, hpow.2, add_zero]; ring_nf; rfl

/--
Exact integral representation for the Bondi–Christodoulou mass when `1 / 2 < ε < 1`. -/
theorem bcMassAt_eq_integral {ε : ℝ} (hε₀ : 1 / 2 < ε) (hε₁ : ε < 1)
    {h : ℝ → ℝ → ℝ} (hh : InSpaceX ε h) {u : ℝ} (hu : 0 ≤ u) :
    HasBCMass h u
      (2 * Real.pi * ∫ r in Ioi 0,
        (metricQ h u r / metricG h u r) * (h u r - radialAvg (h u) r) ^ 2) := by
  have hε_pos : 0 < ε := by linarith
  have hg_cont := continuousOn_metricG_Ici hε_pos hε₁ hh hu
  let G : ℝ → ℝ := fun r ↦ ∫ s in (0 : ℝ)..r, metricG h u s
  let m : ℝ → ℝ := fun r ↦ (r - G r / metricG h u r) / 2
  let m' : ℝ → ℝ := fun r ↦
    2 * Real.pi * ((metricQ h u r / metricG h u r) * (h u r - radialAvg (h u) r) ^ 2)
  have hm_cont : ContinuousOn m (Ici 0) :=
    (continuousOn_id.sub ((continuousOn_primitive_Ici hg_cont).div hg_cont
      fun r _ ↦ (metricG_pos h u r).ne')).div_const 2
  have hm_deriv : ∀ r > (0 : ℝ), HasDerivAt m (m' r) r := fun r hr ↦ by
    have hG_d : HasDerivAt G (metricG h u r) r := intervalIntegral.integral_hasDerivAt_right
      (ContinuousOn.intervalIntegrable_of_Icc hr.le (hg_cont.mono Icc_subset_Ici_self))
      ((hg_cont.mono (Ioo_subset_Icc_self.trans Icc_subset_Ici_self)).stronglyMeasurableAtFilter
        isOpen_Ioo r ⟨hr, lt_add_one r⟩) (hg_cont.continuousAt (Ici_mem_nhds hr))
    refine (((hasDerivAt_id r).sub (hG_d.div (hasDerivAt_metricG_of_pos hε_pos hε₁ hh hu hr)
      (metricG_pos h u r).ne')).div_const 2).congr_deriv ?_
    have hGr : G r = r * metricQ h u r := by
      dsimp only [G]; rw [metricQ_def, radialAvg_of_ne_zero hr.ne']; field_simp [hr.ne']
    rw [hGr]; dsimp only [m']; field_simp [(metricG_pos h u r).ne', hr.ne']; ring
  have hint_m' : IntegrableOn m' (Ioi 0) :=
    (integrableOn_bcMassIntegrand_and_le hε₀ hε₁ hh hu).1.const_mul (2 * Real.pi)
  have hm_eq : ∀ R > (0 : ℝ), m R = ∫ r in (0 : ℝ)..R, m' r := fun R hR ↦ by
    have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt_of_tendsto hR
      (fun r hr ↦ hm_deriv r hr.1) ((intervalIntegrable_iff_integrableOn_Ioc_of_le hR.le).mpr
        (hint_m'.mono_set Ioc_subset_Ioi_self))
      ((hm_cont 0 self_mem_Ici).mono_left (nhdsWithin_mono 0 Ioi_subset_Ici_self))
      ((hm_cont.continuousAt (Ici_mem_nhds hR)).tendsto.mono_left nhdsWithin_le_nhds)
    have hm0 : m 0 = 0 := by simp [m, G]
    linarith
  rw [hasBCMass_iff, ← integral_const_mul]
  refine ((intervalIntegral_tendsto_integral_Ioi 0 hint_m' tendsto_id).congr'
    (by filter_upwards [eventually_gt_atTop (0 : ℝ)] with R hR; exact (hm_eq R hR).symm)).congr' ?_
  filter_upwards [eventually_gt_atTop (0 : ℝ)] with R hR
  dsimp only [m, G]; rw [metricQ_def, radialAvg_of_ne_zero hR.ne']
  field_simp [hR.ne', (metricG_pos h u R).ne']

/--
Upper bound on the Bondi–Christodoulou mass `bcMassAt h u` for `1 / 2 < ε < 1`. -/
theorem bcMassAt_le {ε : ℝ} (hε₀ : 1 / 2 < ε) (hε₁ : ε < 1)
    {h : ℝ → ℝ → ℝ} (hh : InSpaceX ε h) {u : ℝ} (hu : 0 ≤ u) :
    bcMassAt h u ≤ 2 * Real.pi * (5 / (ε * (1 - ε))) ^ 2 * xNorm ε h ^ 2 /
      ((2 * ε - 1) * (1 + u) ^ (2 * ε - 1)) := by
  rw [(bcMassAt_eq_integral hε₀ hε₁ hh hu).bcMassAt_eq]
  exact (mul_le_mul_of_nonneg_left (integrableOn_bcMassIntegrand_and_le hε₀ hε₁ hh hu).2
    (by positivity)).trans_eq (by ring)

/--
Equivalence of the Bondi–Christodoulou mass and the Bondi mass when `1 / 2 < ε < 1`. -/
theorem bcMass_eq_bondiMass_of_half_lt {ε : ℝ} (hε₀ : 1 / 2 < ε) (hε₁ : ε < 1)
    {h : ℝ → ℝ → ℝ} (hh : InSpaceX ε h) {u : ℝ} (hu : 0 ≤ u) :
    (∀ m, HasBCMass h u m ↔ HasBondiMass h u m) ∧ bcMassAt h u = bondiMassAt h u := by
  have hiff : ∀ m, HasBCMass h u m ↔ HasBondiMass h u m := fun m ↦
    hasBCMass_iff_hasBondiMass (tendsto_metricG_atTop_one (by linarith) hε₁ hh hu)
      (tendsto_half_mul_one_sub_metricG hε₀ hε₁ hh hu)
  have hbc := bcMassAt_eq_integral hε₀ hε₁ hh hu
  exact ⟨hiff, hbc.bcMassAt_eq.trans ((hiff _).mp hbc).bondiMassAt_eq.symm⟩

/--
Vanishing of the final Bondi–Christodoulou mass when `1 / 2 < ε < 1`. -/
theorem hasFinalBCMass_zero_of_half_lt {ε : ℝ} (hε₀ : 1 / 2 < ε) (hε₁ : ε < 1)
    {h : ℝ → ℝ → ℝ} (hh : InSpaceX ε h) : HasFinalBCMass h 0 := by
  rw [hasFinalBCMass_iff]; refine ⟨fun u hu ↦ ⟨_, bcMassAt_eq_integral hε₀ hε₁ hh hu⟩, ?_⟩
  let C : ℝ := 2 * Real.pi * (5 / (ε * (1 - ε))) ^ 2 * xNorm ε h ^ 2 / (2 * ε - 1)
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds
    (h := fun u ↦ C * (1 + u) ^ (-(2 * ε - 1))) ?_ ?_ ?_
  · simpa [mul_zero] using ((tendsto_rpow_neg_atTop (by linarith : 0 < 2 * ε - 1)).comp
      (tendsto_atTop_add_const_left atTop 1 tendsto_id)).const_mul C
  · filter_upwards [eventually_ge_atTop (0 : ℝ)] with u hu
    rw [(bcMassAt_eq_integral hε₀ hε₁ hh hu).bcMassAt_eq]
    refine mul_nonneg (by positivity) (setIntegral_nonneg measurableSet_Ioi fun r hr ↦ ?_)
    have hr_pos : 0 < r := mem_Ioi.mp hr
    have hq_nn : 0 ≤ metricQ h u r := by
      rw [metricQ_def, radialAvg_of_ne_zero hr_pos.ne']
      exact div_nonneg (intervalIntegral.integral_nonneg hr_pos.le fun s _ ↦ (metricG_pos h u s).le)
        hr_pos.le
    exact mul_nonneg (div_nonneg hq_nn (metricG_pos h u r).le) (sq_nonneg _)
  · filter_upwards [eventually_ge_atTop (0 : ℝ)] with u hu
    refine (bcMassAt_le hε₀ hε₁ hh hu).trans_eq ?_
    rw [Real.rpow_neg (by linarith : 0 ≤ 1 + u)]; dsimp only [C]
    field_simp [(by linarith : 2 * ε - 1 ≠ 0),
      (Real.rpow_pos_of_pos (by linarith : 0 < 1 + u) (2 * ε - 1)).ne']

/--
Vanishing of the final Bondi mass when `1 / 2 < ε < 1`. -/
theorem hasFinalBondiMass_zero_of_half_lt {ε : ℝ} (hε₀ : 1 / 2 < ε) (hε₁ : ε < 1)
    {h : ℝ → ℝ → ℝ} (hh : InSpaceX ε h) : HasFinalBondiMass h 0 := by
  have hbc := (hasFinalBCMass_iff _ _).mp (hasFinalBCMass_zero_of_half_lt hε₀ hε₁ hh)
  rw [hasFinalBondiMass_iff]; refine ⟨fun u hu ↦ let ⟨m, hm⟩ := hbc.1 u hu
    ⟨m, ((bcMass_eq_bondiMass_of_half_lt hε₀ hε₁ hh hu).1 m).mp hm⟩, hbc.2.congr' ?_⟩
  filter_upwards [eventually_ge_atTop (0 : ℝ)] with u hu
  exact (bcMass_eq_bondiMass_of_half_lt hε₀ hε₁ hh hu).2

end Papers.arxiv_2404_19493
