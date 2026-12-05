module

/-
Source paper attribution (adapted work):
Adapted (AI-generated Lean 4 formalization) from: Hongbin Chen, Changtao Sheng, and Li-Lian Wang,
"FEM on nonuniform meshes for nonlocal Laplacian: Semi-analytic Implementation in One Dimension",
arXiv:2407.08988 (v1), https://arxiv.org/abs/2407.08988. Original paper copyright (c) 2024 the
author(s), licensed under Creative Commons Attribution 4.0 International (CC BY 4.0)
(https://creativecommons.org/licenses/by/4.0/), provided without warranties (see Section 5 of
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements
and proofs translated and formalized in Lean 4; no endorsement by the original authors is implied.
See Papers/arxiv_2407_08988/README.md.
-/

public import PaperLib.Analysis.PositiveDefinite.CaratheodoryToeplitz
public import Papers.arxiv_2407_08988.FourierStiffness

import Mathlib.Analysis.SpecialFunctions.Integrals.Basic

/-!
# Uniform-Mesh Nonlocal Toeplitz Stiffness Matrix (`arXiv:2407.08988v1`, Section 2.2)

Reduction of the 1D nonlocal piecewise-linear finite element stiffness matrix on a uniform mesh
`FreeKnotSpline.uniformKnots a b N` to a symmetric banded Toeplitz matrix
`TauCeti.toeplitzMatrix N (fun k : ℤ ↦ uniformGenVec a b δ N ρ k.natAbs)`,
together with the repaired piecewise closed forms for the dimensionless stencil kernel
`uniformKernelI` and the small-horizon fractional kernel specialization.

## Main declarations

1. **Definitions**:
   `uniformStep`, `uniformStep_pos`, `meshStep_uniformKnots_eq_uniformStep`,
   `toeplitzStencilCoeff`, `uniformKernelI`, `uniformKernelI_eq_sum_cubicStencilKernel`,
   `uniformGenVec`, `uniformGenVec_of_lt`, `uniformGenVec_eq_zero_of_le`.
2. **Symmetric Toeplitz Reduction & Bandwidth**:
   `uniformKernelI_neg`, `uniformKernelI_eq_zero_of_le`, `nonuniformIEntry_uniformKnots`,
   `fourierStiffnessMatrix_uniformKnots`, `nonlocalStiffnessℝ_uniformKnots`,
   `isSymm_toeplitzMatrix_uniformGenVec`, `fourierStiffnessMatrix_uniformKnots_eq_zero_of_le`,
   `nonlocalStiffnessℝ_uniformKnots_eq_zero_of_le`.
3. **Piecewise Stencil Kernel Formulas**:
   `uniformKernelI_zero`, `uniformKernelI_one`, `uniformKernelI_of_two_le`.
4. **Small-Horizon Fractional Toeplitz Specialization & Witness**:
   `uniformGenVec_smallHorizonFracKernel`, `nonlocalStiffnessℝ_uniformKnots_smallHorizonFracKernel`,
   `nonlocalStiffnessℝ_uniformKnots_smallHorizonFracKernel_apply`,
   `exists_uniformToeplitz_smallHorizon_witness`.

## Source correspondence

`arxiv-version-CSW2024.tex` (`arXiv:2407.08988v1`, Section 2.2 lines
466–536 and Section 2.3 lines 628–755).

## Formalization Notes

In Remark 2.2 (Eqs. (2.30)–(2.32), lines 724–752), the piecewise formulas for `\mathbb{I}_p(\tau)`
omit the overall factor `1 / 12` present in Eq. (2.29) (line 657);
`uniformKernelI_zero`, `uniformKernelI_one`, and `uniformKernelI_of_two_le` prove the exact
piecewise representations with that `1 / 12` factor.
-/

@[expose] public section

noncomputable section

open MeasureTheory Set Matrix
open scoped BigOperators

namespace Papers.arxiv_2407_08988

/-! ### 1. Uniform Step, Fourth-Difference Stencil, and Generating Vector -/

section Definitions

/-- Uniform element step size `h = (b - a) / (N + 1)` on `[a, b]` with `N` interior knots. -/
def uniformStep (a b : ℝ) (N : ℕ) : ℝ := (b - a) / ((N : ℝ) + 1)

@[simp, grind =] theorem uniformStep_apply (a b : ℝ) (N : ℕ) :
    uniformStep a b N = (b - a) / ((N : ℝ) + 1) := rfl

/-- Positivity `0 < uniformStep a b N` when `a < b`. -/
theorem uniformStep_pos {a b : ℝ} (hab : a < b) (N : ℕ) : 0 < uniformStep a b N :=
  div_pos (sub_pos.mpr hab) (by positivity)

/-- Bridge identifying every element step `meshStep (FreeKnotSpline.uniformKnots a b N) j` with
`uniformStep a b N`. -/
theorem meshStep_uniformKnots_eq_uniformStep (a b : ℝ) (N : ℕ) (j : Fin (N + 1)) :
    meshStep (FreeKnotSpline.uniformKnots a b N) j = uniformStep a b N := by
  rw [meshStep_uniformKnots, uniformStep_apply]

/-- Fourth-difference stencil weights `η_{-2..2} = (1, -4, 6, -4, 1)` indexed by `Fin 5` via
`i ↦ i.val - 2`. -/
def toeplitzStencilCoeff : Fin 5 → ℝ
  | 0 => 1
  | 1 => -4
  | 2 => 6
  | 3 => -4
  | 4 => 1

@[simp, grind =] theorem toeplitzStencilCoeff_zero : toeplitzStencilCoeff 0 = 1 := rfl
@[simp, grind =] theorem toeplitzStencilCoeff_one : toeplitzStencilCoeff 1 = -4 := rfl
@[simp, grind =] theorem toeplitzStencilCoeff_two : toeplitzStencilCoeff 2 = 6 := rfl
@[simp, grind =] theorem toeplitzStencilCoeff_three : toeplitzStencilCoeff 3 = -4 := rfl
@[simp, grind =] theorem toeplitzStencilCoeff_four : toeplitzStencilCoeff 4 = 1 := rfl

private lemma sum_univ_five_apply (g : ℕ → ℝ) :
    ∑ i : Fin 5, toeplitzStencilCoeff i * g i.val =
      g 0 - 4 * g 1 + 6 * g 2 - 4 * g 3 + g 4 := by
  rw [Fin.sum_univ_succ, Fin.sum_univ_succ, Fin.sum_univ_succ, Fin.sum_univ_succ,
    Fin.sum_univ_one]
  change 1 * g 0 + (-4 * g 1 + (6 * g 2 + (-4 * g 3 + 1 * g 4))) = _
  ring

private lemma toeplitzStencilCoeff_rev (i : Fin 5) :
    toeplitzStencilCoeff i.rev = toeplitzStencilCoeff i := by
  fin_cases i <;> rfl

/-- Dimensionless uniform-mesh cubic stencil kernel `I_p(τ)`. -/
def uniformKernelI (p : ℕ) (τ : ℝ) : ℝ :=
  -(1 / 12 : ℝ) * ∑ i : Fin 5, toeplitzStencilCoeff i *
    (|((p : ℝ) + (i.val : ℝ) - 2) + τ| ^ 3 - 2 * |(p : ℝ) + (i.val : ℝ) - 2| ^ 3 +
      |((p : ℝ) + (i.val : ℝ) - 2) - τ| ^ 3)

@[simp, grind =] theorem uniformKernelI_apply (p : ℕ) (τ : ℝ) :
    uniformKernelI p τ = -(1 / 12 : ℝ) * ∑ i : Fin 5, toeplitzStencilCoeff i *
      (|((p : ℝ) + (i.val : ℝ) - 2) + τ| ^ 3 - 2 * |(p : ℝ) + (i.val : ℝ) - 2| ^ 3 +
        |((p : ℝ) + (i.val : ℝ) - 2) - τ| ^ 3) := rfl

/-- Expression of `uniformKernelI p τ` in terms of `cubicStencilKernel`. -/
theorem uniformKernelI_eq_sum_cubicStencilKernel (p : ℕ) (τ : ℝ) :
    uniformKernelI p τ =
      ∑ i : Fin 5, toeplitzStencilCoeff i * cubicStencilKernel ((p : ℝ) + (i.val : ℝ) - 2) τ := by
  simp only [uniformKernelI_apply, cubicStencilKernel_apply, Finset.mul_sum]
  exact Finset.sum_congr rfl fun i _ ↦ by ring

/-- Vanishing of `uniformKernelI` at `τ = 0`. -/
theorem uniformKernelI_zero_snd (p : ℕ) : uniformKernelI p 0 = 0 := by
  simp only [uniformKernelI_eq_sum_cubicStencilKernel, cubicStencilKernel_zero_snd, mul_zero,
    Finset.sum_const_zero]

/-- Toeplitz generating vector `t_p` for uniform-mesh nonlocal stiffness. -/
def uniformGenVec (a b δ : ℝ) (N : ℕ) (ρ : ℝ → ℝ) (p : ℕ) : ℝ :=
  if (p : ℝ) < δ / uniformStep a b N + 2 then
    (uniformStep a b N) ^ 2 *
      ∫ τ in (0 : ℝ)..(δ / uniformStep a b N), uniformKernelI p τ * ρ (τ * uniformStep a b N)
  else 0

@[simp, grind =] theorem uniformGenVec_apply (a b δ : ℝ) (N : ℕ) (ρ : ℝ → ℝ) (p : ℕ) :
    uniformGenVec a b δ N ρ p =
      if (p : ℝ) < δ / uniformStep a b N + 2 then
        (uniformStep a b N) ^ 2 *
          ∫ τ in (0 : ℝ)..(δ / uniformStep a b N), uniformKernelI p τ * ρ (τ * uniformStep a b N)
      else 0 := rfl

/-- Integral evaluation of `uniformGenVec` inside the interaction bandwidth `p < δ / h + 2`. -/
theorem uniformGenVec_of_lt {a b δ : ℝ} {N : ℕ} {ρ : ℝ → ℝ} {p : ℕ}
    (hp : (p : ℝ) < δ / uniformStep a b N + 2) :
    uniformGenVec a b δ N ρ p =
      (uniformStep a b N) ^ 2 *
        ∫ τ in (0 : ℝ)..(δ / uniformStep a b N),
          uniformKernelI p τ * ρ (τ * uniformStep a b N) := by
  rw [uniformGenVec_apply, ite_eq_left hp]

/-- Bandwidth vanishing of `uniformGenVec` when `δ / h + 2 ≤ p`. -/
theorem uniformGenVec_eq_zero_of_le {a b δ : ℝ} {N : ℕ} {ρ : ℝ → ℝ} {p : ℕ}
    (hp : δ / uniformStep a b N + 2 ≤ (p : ℝ)) : uniformGenVec a b δ N ρ p = 0 := by
  rw [uniformGenVec_apply, ite_eq_right (not_lt.mpr hp)]

end Definitions

/-! ### 2. Kernel Properties and Symmetric Toeplitz Stiffness Theorem -/

section ToeplitzTheorem

/-- Evenness `uniformKernelI p (-τ) = uniformKernelI p τ` in the shift argument. -/
theorem uniformKernelI_neg (p : ℕ) (τ : ℝ) : uniformKernelI p (-τ) = uniformKernelI p τ := by
  simp only [uniformKernelI_eq_sum_cubicStencilKernel, cubicStencilKernel_even_snd]

/-- Compact-support vanishing `uniformKernelI p τ = 0` when `0 ≤ τ` and `τ + 2 ≤ p`. -/
theorem uniformKernelI_eq_zero_of_le {p : ℕ} {τ : ℝ} (hτ : 0 ≤ τ) (hp : τ + 2 ≤ (p : ℝ)) :
    uniformKernelI p τ = 0 := by
  have hsum : ∀ i : Fin 5,
      |((p : ℝ) + (i.val : ℝ) - 2) + τ| ^ 3 - 2 * |(p : ℝ) + (i.val : ℝ) - 2| ^ 3 +
        |((p : ℝ) + (i.val : ℝ) - 2) - τ| ^ 3 =
      ((p : ℝ) + (i.val : ℝ) - 2 + τ) ^ 3 - 2 * ((p : ℝ) + (i.val : ℝ) - 2) ^ 3 +
        ((p : ℝ) + (i.val : ℝ) - 2 - τ) ^ 3 := fun i ↦ by
    have hi : (0 : ℝ) ≤ (i.val : ℝ) := Nat.cast_nonneg _
    rw [abs_of_nonneg (by linarith), abs_of_nonneg (by linarith), abs_of_nonneg (by linarith)]
  rw [uniformKernelI_apply, Finset.sum_congr rfl fun i _ ↦ by rw [hsum i],
    sum_univ_five_apply (fun m : ℕ ↦ ((p : ℝ) + (m : ℝ) - 2 + τ) ^ 3 -
      2 * ((p : ℝ) + (m : ℝ) - 2) ^ 3 + ((p : ℝ) + (m : ℝ) - 2 - τ) ^ 3)]
  norm_num; ring

private def threeStencilCoeff : Fin 3 → ℝ
  | 0 => 1
  | 1 => -2
  | 2 => 1

private lemma secondDiffStencil_uniformKnots (a b : ℝ) (N : ℕ) (j : Fin N) (r : Fin 3) :
    secondDiffStencil (FreeKnotSpline.uniformKnots a b N) j r =
      (uniformStep a b N)⁻¹ * threeStencilCoeff r := by
  match r with
  | 0 =>
    rw [secondDiffStencil_zero, meshStep_uniformKnots_eq_uniformStep]; change _ = _ * 1; ring
  | 1 =>
    simp_rw [secondDiffStencil_one, meshStep_uniformKnots_eq_uniformStep]
    change _ = _ * (-2); ring
  | 2 =>
    rw [secondDiffStencil_two, meshStep_uniformKnots_eq_uniformStep]; change _ = _ * 1; ring

private lemma hatStencilNode_val {N : ℕ} (j : Fin N) (r : Fin 3) :
    (hatStencilNode j r).val = j.val + r.val := by
  fin_cases r <;> simp [hatStencilNode_zero, hatStencilNode_one, hatStencilNode_two]

private lemma nodeDistMatrix_uniformKnots (a b : ℝ) (N : ℕ) (j k : Fin N) (r q : Fin 3) :
    nodeDistMatrix (FreeKnotSpline.uniformKnots a b N) j k r q =
      |(((j : ℤ) - (k : ℤ) + ((r : ℤ) - (q : ℤ)) : ℤ) : ℝ) * uniformStep a b N| := by
  rw [nodeDistMatrix_apply, nodeDist_apply, FreeKnotSpline.uniformKnots_apply,
    FreeKnotSpline.uniformKnots_apply, hatStencilNode_val, hatStencilNode_val, uniformStep_apply]
  congr 1; push_cast; ring

private lemma cubicStencilKernel_mul_of_pos {h : ℝ} (hh : 0 < h) (x s : ℝ) :
    cubicStencilKernel (x * h) s = h ^ 3 * cubicStencilKernel x (s / h) := by
  have hne : h ≠ 0 := hh.ne'
  have h1 : x * h + s = h * (x + s / h) := by field_simp [hne]
  have h2 : x * h - s = h * (x - s / h) := by field_simp [hne]
  rw [cubicStencilKernel_apply, cubicStencilKernel_apply, h1, h2, mul_comm x h,
    abs_mul, abs_mul, abs_mul, abs_of_pos hh]
  ring

private lemma sum_threeStencil_eq_fiveStencil (K : ℤ → ℝ) :
    (∑ r : Fin 3, ∑ q : Fin 3,
        (threeStencilCoeff r * threeStencilCoeff q) * K ((r : ℤ) - (q : ℤ))) =
      ∑ i : Fin 5, toeplitzStencilCoeff i * K ((i.val : ℤ) - 2) := by
  rw [Fin.sum_univ_three, Fin.sum_univ_three, Fin.sum_univ_three, Fin.sum_univ_three]
  rw [sum_univ_five_apply (fun m : ℕ ↦ K ((m : ℤ) - 2))]
  change (1 * 1) * K 0 + (1 * -2) * K (-1) + (1 * 1) * K (-2) +
      ((-2 * 1) * K 1 + (-2 * -2) * K 0 + (-2 * 1) * K (-1)) +
      ((1 * 1) * K 2 + (1 * -2) * K 1 + (1 * 1) * K 0) = _
  norm_num; ring

/-- Reduction of the uniform-mesh nonuniform stencil entry `I_{jk}(s)` to the Toeplitz kernel
`h * I_{|j - k|}(s / h)` when `a < b`. -/
theorem nonuniformIEntry_uniformKnots {a b : ℝ} (hab : a < b) {N : ℕ} (j k : Fin N) (s : ℝ) :
    nonuniformIEntry (FreeKnotSpline.uniformKnots a b N) j k s =
      uniformStep a b N *
        uniformKernelI (Int.natAbs ((j : ℤ) - (k : ℤ))) (s / uniformStep a b N) := by
  let h := uniformStep a b N
  have hh : 0 < h := uniformStep_pos hab N
  have hne : h ≠ 0 := hh.ne'
  let d : ℤ := (j : ℤ) - (k : ℤ)
  have hkern : ∀ r q : Fin 3,
      cubicStencilKernel (nodeDistMatrix (FreeKnotSpline.uniformKnots a b N) j k r q) s =
        h ^ 3 * cubicStencilKernel ((d + ((r : ℤ) - (q : ℤ)) : ℤ) : ℝ) (s / h) := fun r q ↦ by
    rw [nodeDistMatrix_uniformKnots, ← cubicStencilKernel_mul_of_pos hh]
    rcases abs_choice (((d + ((r : ℤ) - (q : ℤ)) : ℤ) : ℝ) * h) with ha | ha
    · rw [ha]
    · rw [ha, cubicStencilKernel_even_fst]
  have hred : nonuniformIEntry (FreeKnotSpline.uniformKnots a b N) j k s =
      h * ∑ i : Fin 5, toeplitzStencilCoeff i *
        cubicStencilKernel ((d + ((i.val : ℤ) - 2) : ℤ) : ℝ) (s / h) := by
    rw [nonuniformIEntry_eq_sum, ← sum_threeStencil_eq_fiveStencil
      (fun m : ℤ ↦ cubicStencilKernel ((d + m : ℤ) : ℝ) (s / h))]
    simp_rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun r _ ↦ Finset.sum_congr rfl fun q _ ↦ ?_
    rw [secondDiffStencil_uniformKnots a b N j r, secondDiffStencil_uniformKnots a b N k q,
      hkern r q]
    change (h⁻¹ * threeStencilCoeff r) * (h ^ 3 * _) * (h⁻¹ * threeStencilCoeff q) = _
    field_simp [hne]
  rw [hred, uniformKernelI_eq_sum_cubicStencilKernel]
  congr 1
  rcases Int.natAbs_eq d with hd | hd
  · refine Finset.sum_congr rfl fun i _ ↦ ?_
    congr 2
    rw [hd, Int.cast_add, Int.cast_sub, Int.cast_natCast, Int.cast_natCast, Int.cast_ofNat]; ring
  · refine (Fintype.sum_equiv Fin.revPerm _ _ fun i ↦ ?_).symm
    have hi : i.rev.val = 4 - i.val := by rw [Fin.val_rev]; omega
    have hicast : (i.rev.val : ℝ) = 4 - (i.val : ℝ) := by
      rw [hi, Nat.cast_sub (Nat.le_of_lt_succ i.isLt)]; norm_num
    rw [Fin.revPerm_apply, toeplitzStencilCoeff_rev, ← cubicStencilKernel_even_fst, hd,
      Int.cast_add, Int.cast_sub, Int.cast_neg, Int.cast_natCast, Int.cast_natCast,
      Int.cast_ofNat, hicast]
    congr 2; ring

/-- Fourier semi-analytic nonlocal FEM stiffness matrix on `FreeKnotSpline.uniformKnots a b N` is
the Toeplitz matrix generated by `uniformGenVec`. -/
theorem fourierStiffnessMatrix_uniformKnots {a b δ : ℝ} (hab : a < b) (hδ : 0 ≤ δ) (N : ℕ)
    (ρ : ℝ → ℝ) :
    fourierStiffnessMatrix (FreeKnotSpline.uniformKnots a b N) δ ρ =
      TauCeti.toeplitzMatrix N (fun k : ℤ ↦ uniformGenVec a b δ N ρ k.natAbs) := by
  ext j k
  rw [fourierStiffnessMatrix_apply, TauCeti.toeplitzMatrix_apply]
  let h := uniformStep a b N
  have hh : 0 < h := uniformStep_pos hab N
  have hne : h ≠ 0 := hh.ne'
  let p := Int.natAbs ((j : ℤ) - (k : ℤ))
  rw [show (fun s : ℝ ↦ nonuniformIEntry (FreeKnotSpline.uniformKnots a b N) j k s * ρ s) =
      fun s ↦ h * (uniformKernelI p (s / h) * ρ s) from funext fun s ↦ by
        rw [nonuniformIEntry_uniformKnots hab j k s]; ring]
  by_cases hp : (p : ℝ) < δ / h + 2
  · rw [uniformGenVec_of_lt hp, intervalIntegral.integral_const_mul]
    have hcomp := intervalIntegral.integral_comp_mul_right
      (fun s : ℝ ↦ uniformKernelI p (s / h) * ρ s) hne (a := (0 : ℝ)) (b := δ / h)
    simp only [zero_mul, div_mul_cancel₀ _ hne, mul_div_cancel_right₀ _ hne, smul_eq_mul] at hcomp
    rw [hcomp]; change h * _ = h ^ 2 * _; field_simp [hne]
  · rw [uniformGenVec_eq_zero_of_le (not_lt.mp hp)]
    have hzero : ∫ s in (0 : ℝ)..δ, h * (uniformKernelI p (s / h) * ρ s) =
        ∫ _ in (0 : ℝ)..δ, (0 : ℝ) := intervalIntegral.integral_congr fun s hs ↦ by
      rw [Set.uIcc_of_le hδ] at hs
      have hτ : 0 ≤ s / h := div_nonneg hs.1 hh.le
      have hle : s / h + 2 ≤ (p : ℝ) := by
        have hdiv : s / h ≤ δ / h := div_le_div_of_nonneg_right hs.2 hh.le
        linarith [not_lt.mp hp]
      rw [uniformKernelI_eq_zero_of_le hτ hle, zero_mul, mul_zero]
    rw [hzero, intervalIntegral.integral_zero]

/-- Full-line nonlocal FEM stiffness matrix on `FreeKnotSpline.uniformKnots a b N` equals the
symmetric Toeplitz matrix generated by `uniformGenVec`. -/
theorem nonlocalStiffnessℝ_uniformKnots {a b δ : ℝ} (hab : a < b) (hδ : 0 ≤ δ) (N : ℕ)
    {ρ : ℝ → ℝ} (hρ_int : IntervalIntegrable (fun s ↦ s ^ 2 * ρ s) volume 0 δ) :
    nonlocalStiffnessℝ δ ρ (FreeKnotSpline.uniformKnots a b N) =
      TauCeti.toeplitzMatrix N (fun k : ℤ ↦ uniformGenVec a b δ N ρ k.natAbs) := by
  rw [nonlocalStiffnessℝ_eq_fourierStiffnessMatrix hδ hρ_int
      (FreeKnotSpline.strictMono_uniformKnots hab N),
    fourierStiffnessMatrix_uniformKnots hab hδ N ρ]

/-- Symmetry of the uniform-mesh Toeplitz stiffness matrix `TauCeti.toeplitzMatrix` generated by
`uniformGenVec`. -/
theorem isSymm_toeplitzMatrix_uniformGenVec (a b δ : ℝ) (N : ℕ) (ρ : ℝ → ℝ) :
    (TauCeti.toeplitzMatrix N (fun k : ℤ ↦ uniformGenVec a b δ N ρ k.natAbs)).IsSymm := by
  ext j k
  simp only [Matrix.transpose_apply, TauCeti.toeplitzMatrix_apply]
  rw [show (j : ℤ) - (k : ℤ) = -((k : ℤ) - (j : ℤ)) by ring, Int.natAbs_neg]

/-- Explicit bandwidth vanishing of `fourierStiffnessMatrix` on uniform knots when
`δ / h + 2 ≤ |j - k|`. -/
theorem fourierStiffnessMatrix_uniformKnots_eq_zero_of_le {a b δ : ℝ} (hab : a < b) (hδ : 0 ≤ δ)
    {N : ℕ} (ρ : ℝ → ℝ) {j k : Fin N}
    (hp : δ / uniformStep a b N + 2 ≤ (Int.natAbs ((j : ℤ) - (k : ℤ)) : ℝ)) :
    fourierStiffnessMatrix (FreeKnotSpline.uniformKnots a b N) δ ρ j k = 0 := by
  rw [fourierStiffnessMatrix_uniformKnots hab hδ N ρ, TauCeti.toeplitzMatrix_apply,
    uniformGenVec_eq_zero_of_le hp]

/-- Explicit bandwidth vanishing of `nonlocalStiffnessℝ` on uniform knots when
`δ / h + 2 ≤ |j - k|`. -/
theorem nonlocalStiffnessℝ_uniformKnots_eq_zero_of_le {a b δ : ℝ} (hab : a < b) (hδ : 0 ≤ δ)
    {N : ℕ} {ρ : ℝ → ℝ} (hρ_int : IntervalIntegrable (fun s ↦ s ^ 2 * ρ s) volume 0 δ)
    {j k : Fin N} (hp : δ / uniformStep a b N + 2 ≤ (Int.natAbs ((j : ℤ) - (k : ℤ)) : ℝ)) :
    nonlocalStiffnessℝ δ ρ (FreeKnotSpline.uniformKnots a b N) j k = 0 := by
  rw [nonlocalStiffnessℝ_uniformKnots hab hδ N hρ_int, TauCeti.toeplitzMatrix_apply,
    uniformGenVec_eq_zero_of_le hp]

end ToeplitzTheorem

/-! ### 3. Repaired Piecewise Formulas for `uniformKernelI` -/

section PiecewiseFormulas

private lemma abs_cubic_diff_eq {z τ : ℝ} (hτ : 0 ≤ τ) :
    |z + τ| ^ 3 - 2 * |z| ^ 3 + |z - τ| ^ 3 = 6 * |z| * τ ^ 2 + 2 * (max 0 (τ - |z|)) ^ 3 := by
  have hz : ∀ w : ℝ, 0 ≤ w →
      |w + τ| ^ 3 - 2 * |w| ^ 3 + |w - τ| ^ 3 = 6 * w * τ ^ 2 + 2 * (max 0 (τ - w)) ^ 3 := by
    intro w hw
    rw [abs_of_nonneg (add_nonneg hw hτ), abs_of_nonneg hw]
    rcases le_total w τ with hle | hge
    · rw [abs_of_nonpos (sub_nonpos.mpr hle), max_eq_right (sub_nonneg.mpr hle)]; ring
    · rw [abs_of_nonneg (sub_nonneg.mpr hge), max_eq_left (sub_nonpos.mpr hge)]; ring
  rcases le_total 0 z with hz0 | hz0
  · simpa only [abs_of_nonneg hz0] using hz z hz0
  · have h := hz (-z) (neg_nonneg.mpr hz0)
    rw [show -z + τ = -(z - τ) by ring, show -z - τ = -(z + τ) by ring, abs_neg, abs_neg,
      abs_neg, abs_of_nonpos hz0] at h
    rw [abs_of_nonpos hz0]; linarith

private lemma uniformKernelI_eq_five_terms (p : ℕ) {τ : ℝ} (hτ : 0 ≤ τ) :
    uniformKernelI p τ = -(1 / 12 : ℝ) *
      ((6 * |(p : ℝ) - 2| * τ ^ 2 + 2 * (max 0 (τ - |(p : ℝ) - 2|)) ^ 3) -
       4 * (6 * |(p : ℝ) - 1| * τ ^ 2 + 2 * (max 0 (τ - |(p : ℝ) - 1|)) ^ 3) +
       6 * (6 * (p : ℝ) * τ ^ 2 + 2 * (max 0 (τ - (p : ℝ))) ^ 3) -
       4 * (6 * |(p : ℝ) + 1| * τ ^ 2 + 2 * (max 0 (τ - |(p : ℝ) + 1|)) ^ 3) +
       (6 * |(p : ℝ) + 2| * τ ^ 2 + 2 * (max 0 (τ - |(p : ℝ) + 2|)) ^ 3)) := by
  rw [uniformKernelI_apply]
  simp_rw [abs_cubic_diff_eq hτ]
  rw [sum_univ_five_apply (fun m : ℕ ↦ 6 * |(p : ℝ) + (m : ℝ) - 2| * τ ^ 2 +
    2 * (max 0 (τ - |(p : ℝ) + (m : ℝ) - 2|)) ^ 3)]
  simp only [Nat.cast_zero, add_zero, Nat.cast_one, Nat.cast_ofNat]
  rw [show (p : ℝ) + 1 - 2 = (p : ℝ) - 1 by ring, show (p : ℝ) + 2 - 2 = (p : ℝ) by ring,
    show (p : ℝ) + 3 - 2 = (p : ℝ) + 1 by ring, show (p : ℝ) + 4 - 2 = (p : ℝ) + 2 by ring,
    abs_of_nonneg (Nat.cast_nonneg p : (0 : ℝ) ≤ (p : ℝ))]

/-- Exact piecewise formula for `uniformKernelI 0 τ` (`0 ≤ τ`), repaired by factor `1 / 12`. -/
theorem uniformKernelI_zero {τ : ℝ} (hτ : 0 ≤ τ) :
    uniformKernelI 0 τ =
      if τ < 1 then (2 - τ) * τ ^ 2
      else if τ < 2 then 4 / 3 + (τ - 2) ^ 3 / 3
      else 4 / 3 := by
  rw [uniformKernelI_eq_five_terms 0 hτ]
  norm_num only [sub_zero]; rw [max_eq_right hτ]
  by_cases h1 : τ < 1
  · rw [ite_eq_left h1, max_eq_left (by linarith : τ - 2 ≤ 0),
      max_eq_left (by linarith : τ - 1 ≤ 0)]; ring
  · rw [ite_eq_right h1, max_eq_right (by linarith [not_lt.mp h1] : 0 ≤ τ - 1)]
    by_cases h2 : τ < 2
    · rw [ite_eq_left h2, max_eq_left (by linarith : τ - 2 ≤ 0)]; ring
    · rw [ite_eq_right h2, max_eq_right (by linarith [not_lt.mp h2] : 0 ≤ τ - 2)]; ring

/-- Exact piecewise formula for `uniformKernelI 1 τ` (`0 ≤ τ`), repaired by factor `1 / 12`. -/
theorem uniformKernelI_one {τ : ℝ} (hτ : 0 ≤ τ) :
    uniformKernelI 1 τ =
      if τ < 1 then -((3 - 2 * τ) * τ ^ 2) / 3
      else if τ < 2 then (7 - 21 * τ + 15 * τ ^ 2 - 3 * τ ^ 3) / 6
      else if τ < 3 then 1 / 3 + (τ - 3) ^ 3 / 6
      else 1 / 3 := by
  rw [uniformKernelI_eq_five_terms 1 hτ]
  norm_num only [sub_zero]; rw [max_eq_right hτ]
  by_cases h1 : τ < 1
  · rw [ite_eq_left h1, max_eq_left (by linarith : τ - 1 ≤ 0),
      max_eq_left (by linarith : τ - 2 ≤ 0), max_eq_left (by linarith : τ - 3 ≤ 0)]; ring
  · rw [ite_eq_right h1, max_eq_right (by linarith [not_lt.mp h1] : 0 ≤ τ - 1)]
    by_cases h2 : τ < 2
    · rw [ite_eq_left h2, max_eq_left (by linarith : τ - 2 ≤ 0),
        max_eq_left (by linarith : τ - 3 ≤ 0)]; ring
    · rw [ite_eq_right h2, max_eq_right (by linarith [not_lt.mp h2] : 0 ≤ τ - 2)]
      by_cases h3 : τ < 3
      · rw [ite_eq_left h3, max_eq_left (by linarith : τ - 3 ≤ 0)]; ring
      · rw [ite_eq_right h3, max_eq_right (by linarith [not_lt.mp h3] : 0 ≤ τ - 3)]; ring

/-- Exact piecewise formula for `uniformKernelI p τ` when `2 ≤ p` and `0 ≤ τ`, repaired by factor
`1 / 12`. -/
theorem uniformKernelI_of_two_le {p : ℕ} (hp : 2 ≤ p) {τ : ℝ} (hτ : 0 ≤ τ) :
    uniformKernelI p τ =
      if τ < (p : ℝ) - 2 then 0
      else if τ < (p : ℝ) - 1 then ((p : ℝ) - 2 - τ) ^ 3 / 6
      else if τ < (p : ℝ) then (((p : ℝ) - 2 - τ) ^ 3 - 4 * ((p : ℝ) - 1 - τ) ^ 3) / 6
      else if τ < (p : ℝ) + 1 then (4 * ((p : ℝ) + 1 - τ) ^ 3 - ((p : ℝ) + 2 - τ) ^ 3) / 6
      else if τ < (p : ℝ) + 2 then -(((p : ℝ) + 2 - τ) ^ 3 / 6)
      else 0 := by
  have hp2 : (2 : ℝ) ≤ (p : ℝ) := by exact_mod_cast hp
  rw [uniformKernelI_eq_five_terms p hτ, abs_of_nonneg (by linarith), abs_of_nonneg (by linarith),
    abs_of_nonneg (by linarith), abs_of_nonneg (by linarith)]
  by_cases hm2 : τ < (p : ℝ) - 2
  · rw [ite_eq_left hm2, max_eq_left (by linarith), max_eq_left (by linarith),
      max_eq_left (by linarith), max_eq_left (by linarith), max_eq_left (by linarith)]; ring
  · rw [ite_eq_right hm2, max_eq_right (by linarith [not_lt.mp hm2])]
    by_cases hm1 : τ < (p : ℝ) - 1
    · rw [ite_eq_left hm1, max_eq_left (by linarith), max_eq_left (by linarith),
        max_eq_left (by linarith), max_eq_left (by linarith)]; ring
    · rw [ite_eq_right hm1, max_eq_right (by linarith [not_lt.mp hm1])]
      by_cases h0 : τ < (p : ℝ)
      · rw [ite_eq_left h0, max_eq_left (by linarith), max_eq_left (by linarith),
          max_eq_left (by linarith)]; ring
      · rw [ite_eq_right h0, max_eq_right (by linarith [not_lt.mp h0])]
        by_cases hp1 : τ < (p : ℝ) + 1
        · rw [ite_eq_left hp1, max_eq_left (by linarith), max_eq_left (by linarith)]; ring
        · rw [ite_eq_right hp1, max_eq_right (by linarith [not_lt.mp hp1])]
          by_cases hp2lt : τ < (p : ℝ) + 2
          · rw [ite_eq_left hp2lt, max_eq_left (by linarith)]; ring
          · rw [ite_eq_right hp2lt, max_eq_right (by linarith [not_lt.mp hp2lt])]; ring

end PiecewiseFormulas

/-! ### 4. Small-Horizon Uniform Fractional Toeplitz Specialization & Witness -/

section SmallHorizonSpecialization

private lemma cubed_mul_smallHorizonFracKernel_eq {δ α s : ℝ} (hs : 0 < s) :
    s ^ 3 * smallHorizonFracKernel δ α s = ((2 - α) / δ ^ (2 - α)) * s ^ (2 - α) := by
  rw [smallHorizonFracKernel_apply]
  calc s ^ 3 * (((2 - α) / δ ^ (2 - α)) / s ^ (1 + α))
      = ((2 - α) / δ ^ (2 - α)) * (s ^ (3 : ℝ) / s ^ (1 + α)) := by
        rw [show (3 : ℝ) = ((3 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]; ring
    _ = ((2 - α) / δ ^ (2 - α)) * s ^ (2 - α) := by rw [← Real.rpow_sub hs]; ring_nf

private lemma integral_cubed_mul_smallHorizonFracKernel {δ α : ℝ} (hδ : 0 < δ) (hα : α < 2) :
    ∫ s in (0 : ℝ)..δ, s ^ 3 * smallHorizonFracKernel δ α s = (2 - α) / (3 - α) * δ := by
  have hcongr : ∀ s ∈ Set.uIoc 0 δ,
      s ^ 3 * smallHorizonFracKernel δ α s = ((2 - α) / δ ^ (2 - α)) * s ^ (2 - α) :=
    fun s hs ↦ cubed_mul_smallHorizonFracKernel_eq ((Set.uIoc_of_le hδ.le ▸ hs).1)
  rw [intervalIntegral.integral_congr_ae (Filter.Eventually.of_forall hcongr),
    intervalIntegral.integral_const_mul,
    integral_rpow (Or.inl (by linarith : (-1 : ℝ) < 2 - α))]
  have h3α : 3 - α ≠ 0 := by linarith
  have hδpow : δ ^ (2 - α) ≠ 0 := (Real.rpow_pos_of_pos hδ _).ne'
  rw [show (2 - α) + 1 = 3 - α by ring, Real.zero_rpow h3α, sub_zero,
    show 3 - α = (2 - α) + 1 by ring, Real.rpow_add hδ, Real.rpow_one]
  field_simp [h3α, hδpow]

private lemma intervalIntegrable_cubed_mul_smallHorizonFracKernel {δ α : ℝ} (hδ : 0 < δ)
    (hα : α < 2) :
    IntervalIntegrable (fun s : ℝ ↦ s ^ 3 * smallHorizonFracKernel δ α s) volume 0 δ := by
  refine ((intervalIntegral.intervalIntegrable_rpow' (by linarith : -1 < 2 - α)).const_mul
    ((2 - α) / δ ^ (2 - α))).congr_ae ?_
  filter_upwards [ae_restrict_mem measurableSet_uIoc] with s hs
  exact (cubed_mul_smallHorizonFracKernel_eq ((Set.uIoc_of_le hδ.le ▸ hs).1)).symm

private lemma smallHorizon_uniformGenVec_branch {a b δ α : ℝ} (hab : a < b) (hδ : 0 < δ) (N : ℕ)
    (hδh : δ ≤ uniformStep a b N) (hα : α < 2) {p : ℕ} (hp : (p : ℝ) < δ / uniformStep a b N + 2)
    (c₂ c₃ : ℝ)
    (hk : ∀ τ : ℝ, 0 ≤ τ → τ ≤ 1 → uniformKernelI p τ = c₂ * τ ^ 2 + c₃ * τ ^ 3) :
    uniformGenVec a b δ N (smallHorizonFracKernel δ α) p =
      (c₂ + c₃ * ((2 - α) / (3 - α) * (δ / uniformStep a b N))) / uniformStep a b N := by
  let h := uniformStep a b N
  have hh : 0 < h := uniformStep_pos hab N
  have hne : h ≠ 0 := hh.ne'
  have hdh_pos : 0 < δ / h := div_pos hδ hh
  have hdh_le : δ / h ≤ 1 := (div_le_one hh).mpr hδh
  have hfun (k : ℕ) : (fun τ : ℝ ↦ τ ^ k * smallHorizonFracKernel δ α (τ * h)) =
      fun τ ↦ (h ^ k)⁻¹ * ((τ * h) ^ k * smallHorizonFracKernel δ α (τ * h)) := by
    ext τ; rw [mul_pow]; field_simp [hne]
  have hc {k : ℕ}
      (hint : IntervalIntegrable (fun s : ℝ ↦ s ^ k * smallHorizonFracKernel δ α s) volume 0 δ) :
      IntervalIntegrable (fun τ : ℝ ↦ (τ * h) ^ k * smallHorizonFracKernel δ α (τ * h))
        volume 0 (δ / h) := by
    simpa only [zero_div] using hint.comp_mul_right (c := h)
  have h2c := hc (intervalIntegrable_sq_mul_smallHorizonFracKernel hδ hα)
  have h3c := hc (intervalIntegrable_cubed_mul_smallHorizonFracKernel hδ hα)
  have hcomp2 := intervalIntegral.integral_comp_mul_right
    (fun s : ℝ ↦ s ^ 2 * smallHorizonFracKernel δ α s) hne (a := (0 : ℝ)) (b := δ / h)
  have hcomp3 := intervalIntegral.integral_comp_mul_right
    (fun s : ℝ ↦ s ^ 3 * smallHorizonFracKernel δ α s) hne (a := (0 : ℝ)) (b := δ / h)
  simp only [zero_mul, div_mul_cancel₀ _ hne, smul_eq_mul,
    integral_sq_mul_smallHorizonFracKernel hδ hα, mul_one,
    integral_cubed_mul_smallHorizonFracKernel hδ hα] at hcomp2 hcomp3
  have hcongr : ∫ τ in (0 : ℝ)..(δ / h), uniformKernelI p τ * smallHorizonFracKernel δ α (τ * h) =
      ∫ τ in (0 : ℝ)..(δ / h), (c₂ * (τ ^ 2 * smallHorizonFracKernel δ α (τ * h)) +
        c₃ * (τ ^ 3 * smallHorizonFracKernel δ α (τ * h))) :=
    intervalIntegral.integral_congr fun τ hτ ↦ by
      rw [Set.uIcc_of_le hdh_pos.le] at hτ; rw [hk τ hτ.1 (hτ.2.trans hdh_le)]; ring
  rw [uniformGenVec_of_lt hp, hcongr, intervalIntegral.integral_add
      ((hfun 2 ▸ h2c.const_mul _).const_mul c₂) ((hfun 3 ▸ h3c.const_mul _).const_mul c₃),
    intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul, hfun 2, hfun 3]
  simp_rw [intervalIntegral.integral_const_mul]
  rw [hcomp2, hcomp3]
  have h3α : 3 - α ≠ 0 := by linarith
  change h ^ 2 * _ = (c₂ + c₃ * ((2 - α) / (3 - α) * (δ / h))) / h
  field_simp [hne, h3α]

/-- Exact generating vector of the small-horizon (`0 < δ ≤ h`) uniform-mesh fractional stiffness
matrix. -/
theorem uniformGenVec_smallHorizonFracKernel {a b δ α : ℝ} (hab : a < b) (hδ : 0 < δ) (N : ℕ)
    (hδh : δ ≤ uniformStep a b N) (hα : α < 2) (p : ℕ) :
    uniformGenVec a b δ N (smallHorizonFracKernel δ α) p =
      if p = 0 then (2 - (2 - α) / (3 - α) * (δ / uniformStep a b N)) / uniformStep a b N
      else if p = 1 then
        (-1 + 2 * (2 - α) / (3 * (3 - α)) * (δ / uniformStep a b N)) / uniformStep a b N
      else if p = 2 then
        (-(2 - α) / (6 * (3 - α)) * (δ / uniformStep a b N)) / uniformStep a b N
      else 0 := by
  have hh : 0 < uniformStep a b N := uniformStep_pos hab N
  have hdh_pos : 0 < δ / uniformStep a b N := div_pos hδ hh
  have h3α : 3 - α ≠ 0 := by linarith
  rcases eq_or_ne p 0 with rfl | hp0
  · rw [ite_eq_left rfl, smallHorizon_uniformGenVec_branch hab hδ N hδh hα (by linarith) 2 (-1)
      fun τ h0 h1 ↦ by
        rw [uniformKernelI_zero h0]; rcases lt_or_ge τ 1 with h | h
        exacts [by rw [ite_eq_left h]; ring, by rw [le_antisymm h1 h]; norm_num]]; ring
  · rw [ite_eq_right hp0]
    rcases eq_or_ne p 1 with rfl | hp1
    · rw [ite_eq_left rfl, smallHorizon_uniformGenVec_branch hab hδ N hδh hα (by linarith) (-1)
        (2 / 3) fun τ h0 h1 ↦ by
          rw [uniformKernelI_one h0]; rcases lt_or_ge τ 1 with h | h
          exacts [by rw [ite_eq_left h]; ring, by rw [le_antisymm h1 h]; norm_num]]
      field_simp [hh.ne', h3α]
    · rw [ite_eq_right hp1]
      rcases eq_or_ne p 2 with rfl | hp2
      · rw [ite_eq_left rfl, smallHorizon_uniformGenVec_branch hab hδ N hδh hα (by linarith) 0
          (-(1 / 6)) fun τ h0 h1 ↦ by
            rw [uniformKernelI_of_two_le (p := 2) le_rfl h0]; norm_num only
            rw [ite_eq_right (not_lt.mpr h0)]; rcases lt_or_ge τ 1 with h | h
            exacts [by rw [ite_eq_left h]; ring, by rw [le_antisymm h1 h]; norm_num]]
        field_simp [hh.ne', h3α]; ring
      · rw [ite_eq_right hp2, uniformGenVec_eq_zero_of_le]
        have hdh_le : δ / uniformStep a b N ≤ 1 := (div_le_one hh).mpr hδh
        have hp3 : (3 : ℝ) ≤ (p : ℝ) := by exact_mod_cast (by omega : 3 ≤ p)
        linarith

/-- Pentadiagonal symmetric Toeplitz formula for `nonlocalStiffnessℝ` on a uniform mesh in the
small-horizon regime `0 < δ ≤ uniformStep a b N` with `smallHorizonFracKernel δ α` (`α < 2`). -/
theorem nonlocalStiffnessℝ_uniformKnots_smallHorizonFracKernel {a b δ α : ℝ} (hab : a < b)
    (hδ : 0 < δ) (N : ℕ) (hδh : δ ≤ uniformStep a b N) (hα : α < 2) :
    nonlocalStiffnessℝ δ (smallHorizonFracKernel δ α) (FreeKnotSpline.uniformKnots a b N) =
      TauCeti.toeplitzMatrix N (fun k : ℤ ↦
        if k.natAbs = 0 then
          (2 - (2 - α) / (3 - α) * (δ / uniformStep a b N)) / uniformStep a b N
        else if k.natAbs = 1 then
          (-1 + 2 * (2 - α) / (3 * (3 - α)) * (δ / uniformStep a b N)) / uniformStep a b N
        else if k.natAbs = 2 then
          (-(2 - α) / (6 * (3 - α)) * (δ / uniformStep a b N)) / uniformStep a b N
        else 0) := by
  rw [nonlocalStiffnessℝ_uniformKnots hab hδ.le N
    (intervalIntegrable_sq_mul_smallHorizonFracKernel hδ hα)]
  congr 1; ext k; exact uniformGenVec_smallHorizonFracKernel hab hδ N hδh hα k.natAbs

/-- Entrywise small-horizon uniform Toeplitz stiffness values for `|j - k| = 0, 1, 2, ≥ 3`. -/
theorem nonlocalStiffnessℝ_uniformKnots_smallHorizonFracKernel_apply {a b δ α : ℝ} (hab : a < b)
    (hδ : 0 < δ) {N : ℕ} (hδh : δ ≤ uniformStep a b N) (hα : α < 2) (j k : Fin N) :
    nonlocalStiffnessℝ δ (smallHorizonFracKernel δ α) (FreeKnotSpline.uniformKnots a b N) j k =
      if j = k then
        (2 - (2 - α) / (3 - α) * (δ / uniformStep a b N)) / uniformStep a b N
      else if Int.natAbs ((j : ℤ) - (k : ℤ)) = 1 then
        (-1 + 2 * (2 - α) / (3 * (3 - α)) * (δ / uniformStep a b N)) / uniformStep a b N
      else if Int.natAbs ((j : ℤ) - (k : ℤ)) = 2 then
        (-(2 - α) / (6 * (3 - α)) * (δ / uniformStep a b N)) / uniformStep a b N
      else 0 := by
  rw [nonlocalStiffnessℝ_uniformKnots_smallHorizonFracKernel hab hδ N hδh hα,
    TauCeti.toeplitzMatrix_apply]
  have hjkeq : Int.natAbs ((j : ℤ) - (k : ℤ)) = 0 ↔ j = k := by
    rw [Int.natAbs_eq_zero, sub_eq_zero, Nat.cast_inj, Fin.val_inj]
  by_cases hjk : j = k
  · simp [hjk]
  · simp [hjk, hjkeq.not.mpr hjk]

/-- Concrete `N = 4` uniform Toeplitz witness on `[0, 1]` with `δ = 1 / 10` and `α = 1`, verifying
Toeplitz equality, positive definiteness, and exact entries `(0, 0), (0, 1), (0, 2), (0, 3)`. -/
theorem exists_uniformToeplitz_smallHorizon_witness :
    let y := FreeKnotSpline.uniformKnots 0 1 4
    let ρ := smallHorizonFracKernel (1 / 10) 1
    let S := nonlocalStiffnessℝ (1 / 10) ρ y
    S = TauCeti.toeplitzMatrix 4 (fun k : ℤ ↦ uniformGenVec 0 1 (1 / 10) 4 ρ k.natAbs) ∧
      S.PosDef ∧
      S 0 0 = 35 / 4 ∧ S 0 1 = -(25 / 6) ∧ S 0 2 = -(5 / 24) ∧ S 0 3 = 0 := by
  have hab : (0 : ℝ) < 1 := zero_lt_one
  have hδ : (0 : ℝ) < 1 / 10 := by norm_num
  have hα : (1 : ℝ) < 2 := one_lt_two
  have hh : uniformStep 0 1 4 = 1 / 5 := by norm_num [uniformStep_apply]
  have hδh : (1 / 10 : ℝ) ≤ uniformStep 0 1 4 := by rw [hh]; norm_num
  have hρ_int := intervalIntegrable_sq_mul_smallHorizonFracKernel hδ hα
  have hρ : ∀ s ∈ Set.Ioo (0 : ℝ) (1 / 10), 0 ≤ smallHorizonFracKernel (1 / 10) 1 s :=
    fun s hs ↦ (smallHorizonFracKernel_pos hδ hα hs.1).le
  have hρ_pos :
      0 < volume {s ∈ Set.Ioo (0 : ℝ) (1 / 10) | 0 < smallHorizonFracKernel (1 / 10) 1 s} := by
    rw [show {s ∈ Set.Ioo (0 : ℝ) (1 / 10) | 0 < smallHorizonFracKernel (1 / 10) 1 s} =
        Set.Ioo 0 (1 / 10) from Set.ext fun s ↦
      ⟨fun h ↦ h.1, fun h ↦ ⟨h, smallHorizonFracKernel_pos hδ hα h.1⟩⟩, Real.volume_Ioo]
    positivity
  have hPD := posDef_nonlocalStiffnessℝ hδ hρ hρ_int hρ_pos
    (FreeKnotSpline.strictMono_uniformKnots hab 4)
  have hE := nonlocalStiffnessℝ_uniformKnots_smallHorizonFracKernel_apply hab hδ hδh hα
  refine ⟨nonlocalStiffnessℝ_uniformKnots hab hδ.le 4 hρ_int, hPD, ?_, ?_, ?_, ?_⟩
  · rw [hE 0 0, ite_eq_left rfl, hh]; norm_num
  · rw [hE 0 1, ite_eq_right (by decide), ite_eq_left (by decide), hh]; norm_num
  · rw [hE 0 2, ite_eq_right (by decide), ite_eq_right (by decide), ite_eq_left (by decide), hh]
    norm_num
  · rw [hE 0 3, ite_eq_right (by decide), ite_eq_right (by decide), ite_eq_right (by decide)]

end SmallHorizonSpecialization

end Papers.arxiv_2407_08988
