module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Gavin M. Brown, Luke T. Peterson, Damennick
   B. Henry, Daniel J. Scheeres, "Structure of Periodic Orbit Families in the Hill Restricted
   4-Body Problem", arXiv:2402.19181, https://arxiv.org/abs/2402.19181, DOI:
   https://doi.org/10.1137/24m1637301. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2402_19181.AutonomousLimit
public import Papers.arxiv_2402_19181.HillVariationAsymptotics
public import Papers.arxiv_2402_19181.MelnikovTheory

/-!
# Primary Tidal Matrix, Perturbation Harmonics, and Melnikov Reductions

This module defines the repaired symmetric primary tidal matrix `[P]`, compares Wintner/Scheeres
`M = m` variation coefficients with Hill's series, defines the small-`m` perturbation terms
`g₁, g₂, g₃` and primary tidal harmonics `h₂, h₃`, and proves the Melnikov reductions along
periodic CR3BP orbits (`arXiv:2402.19181`, Section 3.1 and Appendix B.2).

## Main declarations

- **Primary tidal matrix `[P]`**: `hr4bpKappa`, `hr4bpKappa_lagrangePointL4`, `hr4bpMatrixEntryA`,
  `hr4bpMatrixEntryB`, `hr4bpMatrixEntryC`, `hr4bpMatrixEntryD`, `hr4bpMatrixEntryE`,
  `hr4bpMatrixP`, `transpose_hr4bpMatrixP`, `toEuclideanLin_hr4bpMatrixP`,
  `hr4bpMatrixP_eq_componentForm`.
- **Series comparison and perturbation harmonics**: `scheeresCoeffD`, `scheeresCoeffC`,
  `isBigO_hvoScaleA0_scheeresCoeffD`, `isBigO_hvoCoeffB_neg_one_scheeresCoeffC`,
  `isBigO_hvoCoeffB_one_scheeresCoeffC`, `hr4bpPerturbG1`, `hr4bpPerturbG1_eq_explicit`,
  `hr4bpPerturbH2`, `hr4bpPerturbH2_eq_harmonic`, `hr4bpPerturbH2_periodic`, `hr4bpPerturbH3`,
  `hr4bpPerturbH3_eq_harmonic`, `hr4bpPerturbH3_periodic`, `hr4bpPerturbG2`,
  `hr4bpPerturbG2_periodic`, `hr4bpPerturbG3`, `hr4bpPerturbG3_periodic`.
- **Melnikov reductions**: `continuous_hr4bpPerturbH2_along`, `continuous_hr4bpPerturbH3_along`,
  `melnikovIntegral_hr4bpPerturbG1_eq_zero`,
  `melnikovIntegral_hr4bpPerturbG2_eq_melnikovIntegral_hr4bpPerturbH2`,
  `melnikovIntegral_hr4bpPerturbG3_eq_melnikovIntegral_hr4bpPerturbH3`.

## Source correspondence

- `3_1_EHEM.tex`: lines 1-7, `\label{eqn:MFHk}`.
- `A2_2_A2S2.tex`: `\label{eqn:HP2P}`,
  `\label{eqn:HP2h3rd}`.

## Formalization Notes

`hr4bpMatrixP` uses the unweighted isotropic scalar `κ₃` from Appendix B.2 `\label{eqn:HP2PP}`,
repairing the double-counted primary mass weights in `3_1_EHEM.tex` line 126
`\label{eqn:HR4BPhkP}`; see `PerturbationExpansion.lean` and `README.md#formalization-notes`.
-/

public section
noncomputable section

namespace Papers.arxiv_2402_19181

private lemma toEuclideanLin_eq_vec3 (M : Matrix (Fin 3) (Fin 3) ℝ)
    (v : EuclideanSpace ℝ (Fin 3)) :
    Matrix.toEuclideanLin M v = !₂[M 0 0 * v 0 + M 0 1 * v 1 + M 0 2 * v 2,
      M 1 0 * v 0 + M 1 1 * v 1 + M 1 2 * v 2, M 2 0 * v 0 + M 2 1 * v 1 + M 2 2 * v 2] := by
  ext i; fin_cases i <;>
    simp [Matrix.toEuclideanLin, Matrix.toLpLin_apply, Matrix.mulVec, dotProduct,
      Fin.sum_univ_three]

/-! ### 1. Primary Tidal Matrix Components and Repaired `[P]` -/

/-- Inverse-distance power difference $\kappa_k = R_{1 - \mu, \mathrm{C}}^{-k} -
R_{\mu, \mathrm{C}}^{-k}$ between the two CR3BP primaries. -/
def hr4bpKappa (μ : ℝ) (k : ℕ) (r : EuclideanSpace ℝ (Fin 3)) : ℝ :=
  1 / ‖cr3bpPrimaryVec1 μ r‖ ^ k - 1 / ‖cr3bpPrimaryVec2 μ r‖ ^ k
lemma hr4bpKappa_def (μ : ℝ) (k : ℕ) (r : EuclideanSpace ℝ (Fin 3)) :
    hr4bpKappa μ k r = 1 / ‖cr3bpPrimaryVec1 μ r‖ ^ k - 1 / ‖cr3bpPrimaryVec2 μ r‖ ^ k := by rfl
@[simp] lemma hr4bpKappa_zero (μ : ℝ) (r : EuclideanSpace ℝ (Fin 3)) :
    hr4bpKappa μ 0 r = 0 := by simp [hr4bpKappa_def]

/-- At $L_4(\mu)$, both CR3BP primary distances equal $1$, so $\kappa_k(\mu, L_4(\mu)) = 0$. -/
@[simp] theorem hr4bpKappa_lagrangePointL4 (μ : ℝ) (k : ℕ) :
    hr4bpKappa μ k (lagrangePointL4 μ) = 0 := by simp [hr4bpKappa_def]

/-- Upper-left `(0, 0)` component $a = \kappa_3 - 3(x + \mu)^2 \kappa_5 -
3(2(x + \mu) - 1) / R_{\mu, \mathrm{C}}^5$ of `[P]`. -/
def hr4bpMatrixEntryA (μ : ℝ) (r : EuclideanSpace ℝ (Fin 3)) : ℝ :=
  hr4bpKappa μ 3 r - 3 * (r 0 + μ) ^ 2 * hr4bpKappa μ 5 r -
    3 * ((2 * (r 0 + μ) - 1) / ‖cr3bpPrimaryVec2 μ r‖ ^ 5)
lemma hr4bpMatrixEntryA_def (μ : ℝ) (r : EuclideanSpace ℝ (Fin 3)) :
    hr4bpMatrixEntryA μ r = hr4bpKappa μ 3 r - 3 * (r 0 + μ) ^ 2 * hr4bpKappa μ 5 r -
      3 * ((2 * (r 0 + μ) - 1) / ‖cr3bpPrimaryVec2 μ r‖ ^ 5) := by rfl

/-- Diagonal `(1, 1)` component $b = \kappa_3 - 3 y^2 \kappa_5$ of `[P]`. -/
def hr4bpMatrixEntryB (μ : ℝ) (r : EuclideanSpace ℝ (Fin 3)) : ℝ :=
  hr4bpKappa μ 3 r - 3 * r 1 ^ 2 * hr4bpKappa μ 5 r
lemma hr4bpMatrixEntryB_def (μ : ℝ) (r : EuclideanSpace ℝ (Fin 3)) :
    hr4bpMatrixEntryB μ r = hr4bpKappa μ 3 r - 3 * r 1 ^ 2 * hr4bpKappa μ 5 r := by rfl

/-- Diagonal `(2, 2)` component $c = \kappa_3 - 3 z^2 \kappa_5$ of `[P]`. -/
def hr4bpMatrixEntryC (μ : ℝ) (r : EuclideanSpace ℝ (Fin 3)) : ℝ :=
  hr4bpKappa μ 3 r - 3 * r 2 ^ 2 * hr4bpKappa μ 5 r
lemma hr4bpMatrixEntryC_def (μ : ℝ) (r : EuclideanSpace ℝ (Fin 3)) :
    hr4bpMatrixEntryC μ r = hr4bpKappa μ 3 r - 3 * r 2 ^ 2 * hr4bpKappa μ 5 r := by rfl

/-- Scaled fifth-power inverse-distance difference $d = 3 \kappa_5$ in `[P]`. -/
def hr4bpMatrixEntryD (μ : ℝ) (r : EuclideanSpace ℝ (Fin 3)) : ℝ := 3 * hr4bpKappa μ 5 r
lemma hr4bpMatrixEntryD_def (μ : ℝ) (r : EuclideanSpace ℝ (Fin 3)) :
    hr4bpMatrixEntryD μ r = 3 * hr4bpKappa μ 5 r := by rfl

/-- Secondary inverse-quintic term $e = 3 / R_{\mu, \mathrm{C}}^5$ in `[P]`. -/
def hr4bpMatrixEntryE (μ : ℝ) (r : EuclideanSpace ℝ (Fin 3)) : ℝ := 3 / ‖cr3bpPrimaryVec2 μ r‖ ^ 5
lemma hr4bpMatrixEntryE_def (μ : ℝ) (r : EuclideanSpace ℝ (Fin 3)) :
    hr4bpMatrixEntryE μ r = 3 / ‖cr3bpPrimaryVec2 μ r‖ ^ 5 := by rfl

/-- Symmetric $3 \times 3$ primary tidal difference matrix $[P](\mu, \bm{r})$. -/
def hr4bpMatrixP (μ : ℝ) (r : EuclideanSpace ℝ (Fin 3)) : Matrix (Fin 3) (Fin 3) ℝ :=
  (1 / ‖cr3bpPrimaryVec1 μ r‖ ^ 3 - 1 / ‖cr3bpPrimaryVec2 μ r‖ ^ 3) •
      (1 : Matrix (Fin 3) (Fin 3) ℝ) -
    (3 / ‖cr3bpPrimaryVec1 μ r‖ ^ 5) • vecOuterProd (cr3bpPrimaryVec1 μ r) (cr3bpPrimaryVec1 μ r) +
    (3 / ‖cr3bpPrimaryVec2 μ r‖ ^ 5) • vecOuterProd (cr3bpPrimaryVec2 μ r) (cr3bpPrimaryVec2 μ r)
lemma hr4bpMatrixP_def (μ : ℝ) (r : EuclideanSpace ℝ (Fin 3)) :
    hr4bpMatrixP μ r = (1 / ‖cr3bpPrimaryVec1 μ r‖ ^ 3 - 1 / ‖cr3bpPrimaryVec2 μ r‖ ^ 3) •
        (1 : Matrix (Fin 3) (Fin 3) ℝ) -
      (3 / ‖cr3bpPrimaryVec1 μ r‖ ^ 5) •
        vecOuterProd (cr3bpPrimaryVec1 μ r) (cr3bpPrimaryVec1 μ r) +
      (3 / ‖cr3bpPrimaryVec2 μ r‖ ^ 5) •
        vecOuterProd (cr3bpPrimaryVec2 μ r) (cr3bpPrimaryVec2 μ r) := by rfl

/-- Symmetry of the primary tidal matrix `[P]`. -/
@[simp] theorem transpose_hr4bpMatrixP (μ : ℝ) (r : EuclideanSpace ℝ (Fin 3)) :
    (hr4bpMatrixP μ r).transpose = hr4bpMatrixP μ r := by
  rw [hr4bpMatrixP_def, Matrix.transpose_add, Matrix.transpose_sub, Matrix.transpose_smul,
    Matrix.transpose_smul, Matrix.transpose_smul, Matrix.transpose_one, transpose_vecOuterProd,
    transpose_vecOuterProd]

/-- Coordinate-free action of `hr4bpMatrixP μ r` on a vector `v` in `EuclideanSpace ℝ (Fin 3)`. -/
theorem toEuclideanLin_hr4bpMatrixP (μ : ℝ) (r v : EuclideanSpace ℝ (Fin 3)) :
    Matrix.toEuclideanLin (hr4bpMatrixP μ r) v = hr4bpKappa μ 3 r • v -
      ((3 / ‖cr3bpPrimaryVec1 μ r‖ ^ 5) * inner ℝ (cr3bpPrimaryVec1 μ r) v) • cr3bpPrimaryVec1 μ r +
      ((3 / ‖cr3bpPrimaryVec2 μ r‖ ^ 5) * inner ℝ (cr3bpPrimaryVec2 μ r) v) •
        cr3bpPrimaryVec2 μ r := by
  rw [hr4bpMatrixP_def, ← hr4bpKappa_def, map_add, map_sub, map_smul, map_smul, map_smul,
    LinearMap.add_apply, LinearMap.sub_apply, LinearMap.smul_apply, LinearMap.smul_apply,
    LinearMap.smul_apply, toEuclideanLin_vecOuterProd, toEuclideanLin_vecOuterProd, smul_smul,
    smul_smul]
  rw [show Matrix.toEuclideanLin (1 : Matrix (Fin 3) (Fin 3) ℝ) v = v by
    simp [Matrix.toEuclideanLin]]

/-- Exact component representation of `hr4bpMatrixP μ r` in terms of `hr4bpMatrixEntryA..E`. -/
theorem hr4bpMatrixP_eq_componentForm (μ : ℝ) (r : EuclideanSpace ℝ (Fin 3)) :
    hr4bpMatrixP μ r = Matrix.of ![![hr4bpMatrixEntryA μ r,
        -(hr4bpMatrixEntryD μ r * (r 0 + μ) + hr4bpMatrixEntryE μ r) * r 1,
        -(hr4bpMatrixEntryD μ r * (r 0 + μ) + hr4bpMatrixEntryE μ r) * r 2],
      ![-(hr4bpMatrixEntryD μ r * (r 0 + μ) + hr4bpMatrixEntryE μ r) * r 1,
        hr4bpMatrixEntryB μ r, -hr4bpMatrixEntryD μ r * r 1 * r 2],
      ![-(hr4bpMatrixEntryD μ r * (r 0 + μ) + hr4bpMatrixEntryE μ r) * r 2,
        -hr4bpMatrixEntryD μ r * r 1 * r 2, hr4bpMatrixEntryC μ r]] := by
  ext i j; fin_cases i <;> fin_cases j <;>
    simp only [hr4bpMatrixP_def, hr4bpMatrixEntryA_def, hr4bpMatrixEntryB_def,
      hr4bpMatrixEntryC_def, hr4bpMatrixEntryD_def, hr4bpMatrixEntryE_def, hr4bpKappa_def,
      Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, Matrix.one_apply, vecOuterProd_apply,
      cr3bpPrimaryVec1_apply_zero, cr3bpPrimaryVec1_apply_one, cr3bpPrimaryVec1_apply_two,
      cr3bpPrimaryVec2_apply_zero, cr3bpPrimaryVec2_apply_one, cr3bpPrimaryVec2_apply_two,
      Matrix.of_apply, Matrix.cons_val, Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk, Fin.reduceEq,
      ite_true, ite_false, smul_eq_mul, div_eq_mul_inv] <;> ring

/-! ### 2. Small-`m` Hill Variation Series Connection and Perturbation Terms -/

/-- Direct small-$m$ ($M = m$) rational scale-series coefficients $d_0 = 1$, $d_1 = -2 / 3$,
$d_2 = 7 / 18$, $d_3 = -4 / 81$ (and $0$ for $p \ge 4$) of $a_0(m) / m^{2/3}$. -/
def scheeresCoeffD : ℕ → ℝ | 0 => 1 | 1 => -2 / 3 | 2 => 7 / 18 | 3 => -4 / 81 | _ => 0
lemma scheeresCoeffD_def (p : ℕ) : scheeresCoeffD p =
    match p with | 0 => 1 | 1 => -2 / 3 | 2 => 7 / 18 | 3 => -4 / 81 | _ => 0 := by rfl
@[simp] lemma scheeresCoeffD_zero : scheeresCoeffD 0 = 1 := by rfl
@[simp] lemma scheeresCoeffD_one : scheeresCoeffD 1 = -2 / 3 := by rfl
@[simp] lemma scheeresCoeffD_two : scheeresCoeffD 2 = 7 / 18 := by rfl
@[simp] lemma scheeresCoeffD_three : scheeresCoeffD 3 = -4 / 81 := by rfl

/-- Direct small-$m$ ($M = m$) Fourier-power coefficients $c_{-1,2} = -19 / 16$,
$c_{1,2} = 3 / 16$, $c_{-1,3} = -5 / 3$, $c_{1,3} = 1 / 2$ (and $0$ otherwise) for $b_n(m)$. -/
def scheeresCoeffC (n : ℤ) : ℕ → ℝ
  | 2 => if n = -1 then -19 / 16 else if n = 1 then 3 / 16 else 0
  | 3 => if n = -1 then -5 / 3 else if n = 1 then 1 / 2 else 0
  | _ => 0
lemma scheeresCoeffC_def (n : ℤ) (p : ℕ) : scheeresCoeffC n p =
    match p with
    | 2 => if n = -1 then -19 / 16 else if n = 1 then 3 / 16 else 0
    | 3 => if n = -1 then -5 / 3 else if n = 1 then 1 / 2 else 0
    | _ => 0 := by rfl
@[simp] lemma scheeresCoeffC_neg_one_two : scheeresCoeffC (-1) 2 = -19 / 16 := by rfl
@[simp] lemma scheeresCoeffC_one_two : scheeresCoeffC 1 2 = 3 / 16 := by
  norm_num [scheeresCoeffC_def]
@[simp] lemma scheeresCoeffC_neg_one_three : scheeresCoeffC (-1) 3 = -5 / 3 := by rfl
@[simp] lemma scheeresCoeffC_one_three : scheeresCoeffC 1 3 = 1 / 2 := by
  norm_num [scheeresCoeffC_def]

/-- Fourth-order small-$m$ expansion of $a_0(m) / m^{2/3}$ in terms of `scheeresCoeffD`. -/
theorem isBigO_hvoScaleA0_scheeresCoeffD :
    (fun m ↦ hvoScaleA0 m / m ^ ((2 : ℝ) / 3) - ∑ p ∈ Finset.range 4, scheeresCoeffD p * m ^ p)
      =O[nhdsWithin 0 (Set.Ioi 0)] (fun m ↦ m ^ 4) :=
  isBigO_hvoScaleA0_div_rpow.congr' (Filter.Eventually.of_forall fun m ↦ by
    simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, scheeresCoeffD_zero,
      scheeresCoeffD_one, scheeresCoeffD_two, scheeresCoeffD_three]; ring) Filter.EventuallyEq.rfl

/-- Fourth-order small-$m$ expansion of $b_{-1}(m)$ in terms of `scheeresCoeffC`. -/
theorem isBigO_hvoCoeffB_neg_one_scheeresCoeffC :
    (fun m ↦ hvoCoeffB (-1) m - (scheeresCoeffC (-1) 2 * m ^ 2 + scheeresCoeffC (-1) 3 * m ^ 3))
      =O[nhds 0] (fun m ↦ m ^ 4) :=
  isBigO_hvoCoeffB_neg_one.congr' (Filter.Eventually.of_forall fun m ↦ by
    simp only [scheeresCoeffC_neg_one_two, scheeresCoeffC_neg_one_three]; ring)
    Filter.EventuallyEq.rfl

/-- Fourth-order small-$m$ expansion of $b_1(m)$ in terms of `scheeresCoeffC`. -/
theorem isBigO_hvoCoeffB_one_scheeresCoeffC :
    (fun m ↦ hvoCoeffB 1 m - (scheeresCoeffC 1 2 * m ^ 2 + scheeresCoeffC 1 3 * m ^ 3))
      =O[nhds 0] (fun m ↦ m ^ 4) :=
  isBigO_hvoCoeffB_one.congr' (Filter.Eventually.of_forall fun m ↦ by
    simp only [scheeresCoeffC_one_two, scheeresCoeffC_one_three]) Filter.EventuallyEq.rfl

/-- First-order autonomous perturbation vector field $\bm{g}_1 = 2 \bm{\Omega} \times \bm{v} +
2 \bm{f}$. -/
def hr4bpPerturbG1 (μ : ℝ) (X : EuclideanSpace ℝ (Fin 3) × EuclideanSpace ℝ (Fin 3)) :
    EuclideanSpace ℝ (Fin 3) := (2 : ℝ) • euclidCross omegaVec X.2 + (2 : ℝ) • cr3bpAccel μ X
lemma hr4bpPerturbG1_def (μ : ℝ) (X : EuclideanSpace ℝ (Fin 3) × EuclideanSpace ℝ (Fin 3)) :
    hr4bpPerturbG1 μ X = (2 : ℝ) • euclidCross omegaVec X.2 + (2 : ℝ) • cr3bpAccel μ X := by rfl

/-- Explicit coordinate-and-primary expansion of `hr4bpPerturbG1` with $d_1 = -2 / 3$. -/
theorem hr4bpPerturbG1_eq_explicit (μ : ℝ)
    (X : EuclideanSpace ℝ (Fin 3) × EuclideanSpace ℝ (Fin 3)) :
    hr4bpPerturbG1 μ X = (2 : ℝ) • !₂[X.2 1, -X.2 0, 0] + (2 : ℝ) • !₂[X.1 0, X.1 1, 0] +
      (3 * (-2 / 3 : ℝ)) • (((1 - μ) / ‖cr3bpPrimaryVec1 μ X.1‖ ^ 3) • cr3bpPrimaryVec1 μ X.1 +
        (μ / ‖cr3bpPrimaryVec2 μ X.1‖ ^ 3) • cr3bpPrimaryVec2 μ X.1) := by
  rw [hr4bpPerturbG1_def, cr3bpAccel_def, cr3bpGradPotential_def, euclidCross_omegaVec]
  ext i; fin_cases i <;>
    simp only [PiLp.add_apply, PiLp.sub_apply, PiLp.smul_apply, Matrix.cons_val, Fin.zero_eta,
      Fin.mk_one, Fin.reduceFinMk, smul_eq_mul] <;> ring

/-- Second-order non-autonomous perturbation vector field $\bm{h}_2(\bm{X}, \alpha)$. -/
def hr4bpPerturbH2 (μ : ℝ) (X : EuclideanSpace ℝ (Fin 3) × EuclideanSpace ℝ (Fin 3)) (α : ℝ) :
    EuclideanSpace ℝ (Fin 3) :=
  -(3 / 2 : ℝ) • Matrix.toEuclideanLin
      (Matrix.of ![![-Real.cos (2 * α), Real.sin (2 * α), 0],
        ![Real.sin (2 * α), Real.cos (2 * α), 0], ![0, 0, 2 / 3]]) X.1 -
    ((1 / 8 : ℝ) * (1 - μ) * μ) • Matrix.toEuclideanLin (hr4bpMatrixP μ X.1)
      !₂[-8 * Real.cos (2 * α), 11 * Real.sin (2 * α), 0]
lemma hr4bpPerturbH2_def (μ : ℝ)
    (X : EuclideanSpace ℝ (Fin 3) × EuclideanSpace ℝ (Fin 3)) (α : ℝ) :
    hr4bpPerturbH2 μ X α = -(3 / 2 : ℝ) • Matrix.toEuclideanLin
        (Matrix.of ![![-Real.cos (2 * α), Real.sin (2 * α), 0],
          ![Real.sin (2 * α), Real.cos (2 * α), 0], ![0, 0, 2 / 3]]) X.1 -
      ((1 / 8 : ℝ) * (1 - μ) * μ) • Matrix.toEuclideanLin (hr4bpMatrixP μ X.1)
        !₂[-8 * Real.cos (2 * α), 11 * Real.sin (2 * α), 0] := by rfl

/-- Harmonic decomposition of `hr4bpPerturbH2 μ X α` in terms of `hr4bpMatrixEntryA..E`. -/
theorem hr4bpPerturbH2_eq_harmonic (μ : ℝ)
    (X : EuclideanSpace ℝ (Fin 3) × EuclideanSpace ℝ (Fin 3)) (α : ℝ) :
    hr4bpPerturbH2 μ X α =
      Real.cos (2 * α) • ((3 / 2 : ℝ) • !₂[X.1 0, -X.1 1, 0] - ((1 - μ) * μ) •
          !₂[-hr4bpMatrixEntryA μ X.1,
            X.1 1 * (hr4bpMatrixEntryD μ X.1 * (X.1 0 + μ) + hr4bpMatrixEntryE μ X.1),
            X.1 2 * (hr4bpMatrixEntryD μ X.1 * (X.1 0 + μ) + hr4bpMatrixEntryE μ X.1)]) +
        Real.sin (2 * α) • ((3 / 2 : ℝ) • !₂[-X.1 1, -X.1 0, 0] +
          ((11 / 8 : ℝ) * (1 - μ) * μ) •
            !₂[X.1 1 * (hr4bpMatrixEntryD μ X.1 * (X.1 0 + μ) + hr4bpMatrixEntryE μ X.1),
              -hr4bpMatrixEntryB μ X.1, hr4bpMatrixEntryD μ X.1 * X.1 1 * X.1 2]) +
        !₂[0, 0, -X.1 2] := by
  rw [hr4bpPerturbH2_def, toEuclideanLin_eq_vec3, toEuclideanLin_eq_vec3,
    hr4bpMatrixP_eq_componentForm]
  ext i; fin_cases i <;>
    simp only [PiLp.add_apply, PiLp.sub_apply, PiLp.smul_apply, Matrix.of_apply, Matrix.cons_val,
      Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk, smul_eq_mul] <;> ring

/-- Third-order non-autonomous perturbation vector field $\bm{h}_3(\bm{X}, \alpha)$. -/
def hr4bpPerturbH3 (μ : ℝ) (X : EuclideanSpace ℝ (Fin 3) × EuclideanSpace ℝ (Fin 3)) (α : ℝ) :
    EuclideanSpace ℝ (Fin 3) :=
  -((1 / 12 : ℝ) * (1 - μ) * μ) •
    Matrix.toEuclideanLin (hr4bpMatrixP μ X.1) !₂[-38 * Real.cos (2 * α), 59 * Real.sin (2 * α), 0]
lemma hr4bpPerturbH3_def (μ : ℝ)
    (X : EuclideanSpace ℝ (Fin 3) × EuclideanSpace ℝ (Fin 3)) (α : ℝ) :
    hr4bpPerturbH3 μ X α = -((1 / 12 : ℝ) * (1 - μ) * μ) •
      Matrix.toEuclideanLin (hr4bpMatrixP μ X.1)
        !₂[-38 * Real.cos (2 * α), 59 * Real.sin (2 * α), 0] := by rfl

/-- Harmonic decomposition of `hr4bpPerturbH3 μ X α` in terms of `hr4bpMatrixEntryA..E`. -/
theorem hr4bpPerturbH3_eq_harmonic (μ : ℝ)
    (X : EuclideanSpace ℝ (Fin 3) × EuclideanSpace ℝ (Fin 3)) (α : ℝ) :
    hr4bpPerturbH3 μ X α =
      Real.cos (2 * α) • (-((38 / 12 : ℝ) * (1 - μ) * μ) •
          !₂[-hr4bpMatrixEntryA μ X.1,
            X.1 1 * (hr4bpMatrixEntryD μ X.1 * (X.1 0 + μ) + hr4bpMatrixEntryE μ X.1),
            X.1 2 * (hr4bpMatrixEntryD μ X.1 * (X.1 0 + μ) + hr4bpMatrixEntryE μ X.1)]) +
        Real.sin (2 * α) • (((59 / 12 : ℝ) * (1 - μ) * μ) •
          !₂[X.1 1 * (hr4bpMatrixEntryD μ X.1 * (X.1 0 + μ) + hr4bpMatrixEntryE μ X.1),
            -hr4bpMatrixEntryB μ X.1, hr4bpMatrixEntryD μ X.1 * X.1 1 * X.1 2]) := by
  rw [hr4bpPerturbH3_def, toEuclideanLin_eq_vec3, hr4bpMatrixP_eq_componentForm]
  ext i; fin_cases i <;>
    simp only [PiLp.add_apply, PiLp.smul_apply, Matrix.of_apply, Matrix.cons_val, Fin.zero_eta,
      Fin.mk_one, Fin.reduceFinMk, smul_eq_mul] <;> ring

/-- Full second-order perturbation vector field $\bm{g}_2 = 3 \bm{\Omega} \times \bm{v} +
\frac{3}{2} \bm{f} + \bm{h}_2$. -/
def hr4bpPerturbG2 (μ : ℝ) (X : EuclideanSpace ℝ (Fin 3) × EuclideanSpace ℝ (Fin 3)) (α : ℝ) :
    EuclideanSpace ℝ (Fin 3) :=
  (3 : ℝ) • euclidCross omegaVec X.2 + (3 / 2 : ℝ) • cr3bpAccel μ X + hr4bpPerturbH2 μ X α
lemma hr4bpPerturbG2_def (μ : ℝ)
    (X : EuclideanSpace ℝ (Fin 3) × EuclideanSpace ℝ (Fin 3)) (α : ℝ) :
    hr4bpPerturbG2 μ X α = (3 : ℝ) • euclidCross omegaVec X.2 + (3 / 2 : ℝ) • cr3bpAccel μ X +
      hr4bpPerturbH2 μ X α := by rfl

/-- Full third-order perturbation vector field $\bm{g}_3(\bm{X}, \alpha) =
\bm{h}_3(\bm{X}, \alpha)$. -/
def hr4bpPerturbG3 (μ : ℝ) (X : EuclideanSpace ℝ (Fin 3) × EuclideanSpace ℝ (Fin 3)) (α : ℝ) :
    EuclideanSpace ℝ (Fin 3) := hr4bpPerturbH3 μ X α
lemma hr4bpPerturbG3_def (μ : ℝ)
    (X : EuclideanSpace ℝ (Fin 3) × EuclideanSpace ℝ (Fin 3)) (α : ℝ) :
    hr4bpPerturbG3 μ X α = hr4bpPerturbH3 μ X α := by rfl

private lemma cos_two_mul_add_pi (α : ℝ) : Real.cos (2 * (α + Real.pi)) = Real.cos (2 * α) := by
  rw [show 2 * (α + Real.pi) = 2 * α + 2 * Real.pi by ring, Real.cos_add_two_pi]
private lemma sin_two_mul_add_pi (α : ℝ) : Real.sin (2 * (α + Real.pi)) = Real.sin (2 * α) := by
  rw [show 2 * (α + Real.pi) = 2 * α + 2 * Real.pi by ring, Real.sin_add_two_pi]

/-- $\pi$-periodicity of `hr4bpPerturbH2 μ X` in the forcing phase `α`. -/
theorem hr4bpPerturbH2_periodic (μ : ℝ)
    (X : EuclideanSpace ℝ (Fin 3) × EuclideanSpace ℝ (Fin 3)) :
    Function.Periodic (hr4bpPerturbH2 μ X) Real.pi := by
  intro α; simp only [hr4bpPerturbH2_def, cos_two_mul_add_pi, sin_two_mul_add_pi]

/-- $\pi$-periodicity of `hr4bpPerturbH3 μ X` in the forcing phase `α`. -/
theorem hr4bpPerturbH3_periodic (μ : ℝ)
    (X : EuclideanSpace ℝ (Fin 3) × EuclideanSpace ℝ (Fin 3)) :
    Function.Periodic (hr4bpPerturbH3 μ X) Real.pi := by
  intro α; simp only [hr4bpPerturbH3_def, cos_two_mul_add_pi, sin_two_mul_add_pi]

/-- $\pi$-periodicity of `hr4bpPerturbG2 μ X` in the forcing phase `α`. -/
theorem hr4bpPerturbG2_periodic (μ : ℝ)
    (X : EuclideanSpace ℝ (Fin 3) × EuclideanSpace ℝ (Fin 3)) :
    Function.Periodic (hr4bpPerturbG2 μ X) Real.pi := by
  intro α; simp only [hr4bpPerturbG2_def, hr4bpPerturbH2_periodic μ X α]

/-- $\pi$-periodicity of `hr4bpPerturbG3 μ X` in the forcing phase `α`. -/
theorem hr4bpPerturbG3_periodic (μ : ℝ)
    (X : EuclideanSpace ℝ (Fin 3) × EuclideanSpace ℝ (Fin 3)) :
    Function.Periodic (hr4bpPerturbG3 μ X) Real.pi := by exact hr4bpPerturbH3_periodic μ X


/-! ### 4. Orbit Continuity and Melnikov Integral Reductions -/

private lemma continuous_vec3 {α : Type*} [TopologicalSpace α] {fx fy fz : α → ℝ}
    (hx : Continuous fx) (hy : Continuous fy) (hz : Continuous fz) :
    Continuous (fun t ↦ (!₂[fx t, fy t, fz t] : EuclideanSpace ℝ (Fin 3))) := by
  rw [show (fun t ↦ (!₂[fx t, fy t, fz t] : EuclideanSpace ℝ (Fin 3))) =
    fun t ↦ fx t • iHat + fy t • jHat + fz t • kHat by
    ext t i; fin_cases i <;> simp [iHat_def, jHat_def, kHat_def]]
  exact ((hx.smul continuous_const).add (hy.smul continuous_const)).add (hz.smul continuous_const)

private lemma continuous_toEuclideanLin_hr4bpMatrixP_along {μ : ℝ}
    {r w : ℝ → EuclideanSpace ℝ (Fin 3)} (hr : Continuous r) (hw : Continuous w)
    (h1 : ∀ t, cr3bpPrimaryVec1 μ (r t) ≠ 0) (h2 : ∀ t, cr3bpPrimaryVec2 μ (r t) ≠ 0) :
    Continuous (fun t ↦ Matrix.toEuclideanLin (hr4bpMatrixP μ (r t)) (w t)) := by
  have hc1 : Continuous (fun t ↦ cr3bpPrimaryVec1 μ (r t)) := by
    simp_rw [cr3bpPrimaryVec1_def]; exact hr.add continuous_const
  have hc2 : Continuous (fun t ↦ cr3bpPrimaryVec2 μ (r t)) := by
    simp_rw [cr3bpPrimaryVec2_def]; exact hr.sub continuous_const
  have hn1 (k : ℕ) (t : ℝ) := pow_ne_zero k (norm_ne_zero_iff.mpr (h1 t))
  have hn2 (k : ℕ) (t : ℝ) := pow_ne_zero k (norm_ne_zero_iff.mpr (h2 t))
  have hk3 : Continuous (fun t ↦ hr4bpKappa μ 3 (r t)) := by
    simp_rw [hr4bpKappa_def]
    exact (continuous_const.div (hc1.norm.pow 3) (hn1 3)).sub
      (continuous_const.div (hc2.norm.pow 3) (hn2 3))
  simp_rw [toEuclideanLin_hr4bpMatrixP]
  exact ((hk3.smul hw).sub
    (((continuous_const.div (hc1.norm.pow 5) (hn1 5)).mul (hc1.inner hw)).smul hc1)).add
    (((continuous_const.div (hc2.norm.pow 5) (hn2 5)).mul (hc2.inner hw)).smul hc2)

/-- Along any continuous spatial trajectory `rStar` avoiding both CR3BP primaries, the shifted
non-autonomous perturbation `τ ↦ hr4bpPerturbH2 μ (rStar (s + τ), vStar (s + τ)) (τ₀ + τ)` is
continuous. -/
theorem continuous_hr4bpPerturbH2_along {μ : ℝ} {rStar : ℝ → EuclideanSpace ℝ (Fin 3)}
    (vStar : ℝ → EuclideanSpace ℝ (Fin 3)) (hr : Continuous rStar)
    (h1 : ∀ t, cr3bpPrimaryVec1 μ (rStar t) ≠ 0)
    (h2 : ∀ t, cr3bpPrimaryVec2 μ (rStar t) ≠ 0) (s τ₀ : ℝ) :
    Continuous (fun τ ↦ hr4bpPerturbH2 μ (rStar (s + τ), vStar (s + τ)) (τ₀ + τ)) := by
  let rS : ℝ → EuclideanSpace ℝ (Fin 3) := fun τ ↦ rStar (s + τ)
  have hrS : Continuous rS := by fun_prop
  have hr_i (i : Fin 3) : Continuous (fun τ ↦ rS τ i) := (PiLp.continuous_apply 2 _ i).comp hrS
  have hcos : Continuous (fun τ ↦ Real.cos (2 * (τ₀ + τ))) := by fun_prop
  have hsin : Continuous (fun τ ↦ Real.sin (2 * (τ₀ + τ))) := by fun_prop
  have hquad : Continuous (fun τ ↦ Matrix.toEuclideanLin
      (Matrix.of ![![-Real.cos (2 * (τ₀ + τ)), Real.sin (2 * (τ₀ + τ)), 0],
        ![Real.sin (2 * (τ₀ + τ)), Real.cos (2 * (τ₀ + τ)), 0], ![0, 0, 2 / 3]]) (rS τ)) := by
    rw [show (fun τ ↦ Matrix.toEuclideanLin
        (Matrix.of ![![-Real.cos (2 * (τ₀ + τ)), Real.sin (2 * (τ₀ + τ)), 0],
          ![Real.sin (2 * (τ₀ + τ)), Real.cos (2 * (τ₀ + τ)), 0], ![0, 0, 2 / 3]]) (rS τ)) =
      fun τ ↦ !₂[-Real.cos (2 * (τ₀ + τ)) * rS τ 0 + Real.sin (2 * (τ₀ + τ)) * rS τ 1,
        Real.sin (2 * (τ₀ + τ)) * rS τ 0 + Real.cos (2 * (τ₀ + τ)) * rS τ 1,
        (2 / 3 : ℝ) * rS τ 2] by
      ext τ i; rw [toEuclideanLin_eq_vec3]; fin_cases i <;>
        simp only [Matrix.of_apply, Matrix.cons_val, Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk] <;>
        ring]
    exact continuous_vec3 ((hcos.neg.mul (hr_i 0)).add (hsin.mul (hr_i 1)))
      ((hsin.mul (hr_i 0)).add (hcos.mul (hr_i 1))) (continuous_const.mul (hr_i 2))
  have hw := continuous_vec3 ((continuous_const (y := (-8 : ℝ))).mul hcos)
    ((continuous_const (y := (11 : ℝ))).mul hsin) (continuous_const (y := (0 : ℝ)))
  have htidal := continuous_toEuclideanLin_hr4bpMatrixP_along hrS hw
    (fun τ ↦ h1 (s + τ)) (fun τ ↦ h2 (s + τ))
  simp_rw [hr4bpPerturbH2_def]
  exact (hquad.const_smul (-(3 / 2 : ℝ))).sub (htidal.const_smul ((1 / 8 : ℝ) * (1 - μ) * μ))

/-- Along any continuous spatial trajectory `rStar` avoiding both CR3BP primaries, the shifted
non-autonomous perturbation `τ ↦ hr4bpPerturbH3 μ (rStar (s + τ), vStar (s + τ)) (τ₀ + τ)` is
continuous. -/
theorem continuous_hr4bpPerturbH3_along {μ : ℝ} {rStar : ℝ → EuclideanSpace ℝ (Fin 3)}
    (vStar : ℝ → EuclideanSpace ℝ (Fin 3)) (hr : Continuous rStar)
    (h1 : ∀ t, cr3bpPrimaryVec1 μ (rStar t) ≠ 0)
    (h2 : ∀ t, cr3bpPrimaryVec2 μ (rStar t) ≠ 0) (s τ₀ : ℝ) :
    Continuous (fun τ ↦ hr4bpPerturbH3 μ (rStar (s + τ), vStar (s + τ)) (τ₀ + τ)) := by
  have hw := continuous_vec3 ((continuous_const (y := (-38 : ℝ))).mul
      (by fun_prop : Continuous fun τ ↦ Real.cos (2 * (τ₀ + τ))))
    ((continuous_const (y := (59 : ℝ))).mul
      (by fun_prop : Continuous fun τ ↦ Real.sin (2 * (τ₀ + τ))))
    (continuous_const (y := (0 : ℝ)))
  have htidal := continuous_toEuclideanLin_hr4bpMatrixP_along
    (by fun_prop : Continuous fun τ ↦ rStar (s + τ)) hw (fun τ ↦ h1 (s + τ)) (fun τ ↦ h2 (s + τ))
  simp_rw [hr4bpPerturbH3_def]
  exact htidal.const_smul (-((1 / 12 : ℝ) * (1 - μ) * μ))

/-- Along any `TStar`-periodic CR3BP trajectory `(rStar, vStar)`, the first-order perturbation
`hr4bpPerturbG1` performs zero net work over `[0, a * TStar]`. -/
theorem melnikovIntegral_hr4bpPerturbG1_eq_zero {μ TStar : ℝ}
    {rStar vStar : ℝ → EuclideanSpace ℝ (Fin 3)}
    (hsol : IsCr3bpSolution μ rStar vStar) (hr : Function.Periodic rStar TStar)
    (a : ℕ) (s τ₀ : ℝ) :
    melnikovIntegral (fun X _ ↦ hr4bpPerturbG1 μ X) rStar vStar ((a : ℝ) * TStar) s τ₀ = 0 := by
  rw [melnikovIntegral_def]; simp only [hr4bpPerturbG1_def]
  exact integral_coriolis_add_cr3bpAccel_dot_vel_eq_zero hsol hr 2 2 a s

/-- Along any `TStar`-periodic CR3BP trajectory `(rStar, vStar)`, the Melnikov integral of
`hr4bpPerturbG2 μ` over `[0, a * TStar]` equals that of `hr4bpPerturbH2 μ`. -/
theorem melnikovIntegral_hr4bpPerturbG2_eq_melnikovIntegral_hr4bpPerturbH2 {μ TStar : ℝ}
    {rStar vStar : ℝ → EuclideanSpace ℝ (Fin 3)}
    (hsol : IsCr3bpSolution μ rStar vStar) (hr : Function.Periodic rStar TStar)
    (a : ℕ) (s τ₀ : ℝ) :
    melnikovIntegral (hr4bpPerturbG2 μ) rStar vStar ((a : ℝ) * TStar) s τ₀ =
      melnikovIntegral (hr4bpPerturbH2 μ) rStar vStar ((a : ℝ) * TStar) s τ₀ := by
  rw [melnikovIntegral_def, melnikovIntegral_def]
  have hvS : Continuous (fun τ ↦ vStar (s + τ)) :=
    hsol.continuous_vel.comp (continuous_const.add continuous_id)
  have hrS : Continuous (fun τ ↦ rStar (s + τ)) :=
    hsol.continuous_pos.comp (continuous_const.add continuous_id)
  have hint1 : IntervalIntegrable (fun τ ↦ inner ℝ
      ((3 : ℝ) • euclidCross omegaVec (vStar (s + τ)) +
        (3 / 2 : ℝ) • cr3bpAccel μ (rStar (s + τ), vStar (s + τ))) (vStar (s + τ)))
      MeasureTheory.volume 0 ((a : ℝ) * TStar) := by
    have hc1 : Continuous (fun τ ↦ cr3bpPrimaryVec1 μ (rStar (s + τ))) := by
      simp_rw [cr3bpPrimaryVec1_def]; exact hrS.add continuous_const
    have hc2 : Continuous (fun τ ↦ cr3bpPrimaryVec2 μ (rStar (s + τ))) := by
      simp_rw [cr3bpPrimaryVec2_def]; exact hrS.sub continuous_const
    have hn1 (τ : ℝ) := pow_ne_zero 3 (norm_ne_zero_iff.mpr (hsol.primaryVec1_ne_zero (s + τ)))
    have hn2 (τ : ℝ) := pow_ne_zero 3 (norm_ne_zero_iff.mpr (hsol.primaryVec2_ne_zero (s + τ)))
    have hcent := continuous_vec3 ((PiLp.continuous_apply 2 _ 0).comp hrS)
      ((PiLp.continuous_apply 2 _ 1).comp hrS) (continuous_const (y := (0 : ℝ)))
    have hgrad : Continuous (fun τ ↦ cr3bpGradPotential μ (rStar (s + τ))) := by
      simp_rw [cr3bpGradPotential_def]
      exact (hcent.sub ((continuous_const.div (hc1.norm.pow 3) hn1).smul hc1)).sub
        ((continuous_const.div (hc2.norm.pow 3) hn2).smul hc2)
    rw [show (fun τ ↦ inner ℝ ((3 : ℝ) • euclidCross omegaVec (vStar (s + τ)) +
          (3 / 2 : ℝ) • cr3bpAccel μ (rStar (s + τ), vStar (s + τ))) (vStar (s + τ))) =
        fun τ ↦ (3 / 2 : ℝ) * inner ℝ (cr3bpGradPotential μ (rStar (s + τ))) (vStar (s + τ)) by
      ext τ; simp [inner_add_left, inner_smul_left]]
    exact (continuous_const.mul (hgrad.inner hvS)).intervalIntegrable _ _
  have hint2 : IntervalIntegrable
      (fun τ ↦ inner ℝ (hr4bpPerturbH2 μ (rStar (s + τ), vStar (s + τ)) (τ₀ + τ)) (vStar (s + τ)))
      MeasureTheory.volume 0 ((a : ℝ) * TStar) :=
    ((continuous_hr4bpPerturbH2_along vStar hsol.continuous_pos
      hsol.primaryVec1_ne_zero hsol.primaryVec2_ne_zero s τ₀).inner hvS).intervalIntegrable _ _
  rw [show (fun τ ↦ inner ℝ (hr4bpPerturbG2 μ (rStar (s + τ), vStar (s + τ)) (τ₀ + τ))
        (vStar (s + τ))) =
      fun τ ↦ inner ℝ ((3 : ℝ) • euclidCross omegaVec (vStar (s + τ)) +
          (3 / 2 : ℝ) • cr3bpAccel μ (rStar (s + τ), vStar (s + τ))) (vStar (s + τ)) +
        inner ℝ (hr4bpPerturbH2 μ (rStar (s + τ), vStar (s + τ)) (τ₀ + τ)) (vStar (s + τ)) from
    funext fun τ ↦ by rw [hr4bpPerturbG2_def, inner_add_left],
    intervalIntegral.integral_add hint1 hint2,
    integral_coriolis_add_cr3bpAccel_dot_vel_eq_zero hsol hr 3 (3 / 2) a s, zero_add]

/-- The Melnikov integral of `hr4bpPerturbG3 μ` equals that of `hr4bpPerturbH3 μ`. -/
@[simp] theorem melnikovIntegral_hr4bpPerturbG3_eq_melnikovIntegral_hr4bpPerturbH3 (μ : ℝ)
    (rStar vStar : ℝ → EuclideanSpace ℝ (Fin 3)) (T s τ₀ : ℝ) :
    melnikovIntegral (hr4bpPerturbG3 μ) rStar vStar T s τ₀ =
      melnikovIntegral (hr4bpPerturbH3 μ) rStar vStar T s τ₀ := by rfl

end Papers.arxiv_2402_19181

end

end
