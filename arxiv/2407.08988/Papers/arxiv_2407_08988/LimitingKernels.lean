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

public import PaperLib.Analysis.Fourier.BochnerPlancherel
public import PaperLib.NumericalAnalysis.FiniteElement.IntervalLagrange.GlobalSpace
public import Papers.arxiv_2407_08988.FourierStiffness
public import Papers.arxiv_2407_08988.MeshRatios
public import Papers.arxiv_2407_08988.NonlocalOperator

import Mathlib.Analysis.SpecialFunctions.Gamma.Basic
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.MeasureTheory.Integral.IntegralEqImproper
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.Topology.Instances.Matrix

/-!
# Limiting Regimes of the Nonuniform Nonlocal FEM Stiffness Matrix (`arXiv:2407.08988v1`)

Fractional-Laplacian (`δ → +∞`) and classical-Laplacian (`δ → 0⁺`) limiting behavior of the 1D
nonlocal `P¹₀` finite element stiffness matrix on nonuniform meshes under standard Lean axioms.

## Main declarations

* `infFracCoeff`, `infFracKernelEntry`, `infStiffnessMatrix`, `isSymm_infStiffnessMatrix`,
  `integral_one_sub_cos_div_abs_rpow`, `nonuniformIEntry_eq_const_of_ge`,
  `integrableOn_nonuniformIEntry_mul_fracKernel`, `integral_nonuniformIEntry_mul_fracKernel_eq`,
  `tendsto_fourierStiffnessMatrix_truncFracKernel_atTop`,
  `tendsto_nonlocalStiffnessℝ_truncFracKernel_atTop`, `fourier_fracStiffness_eq_infStiffnessMatrix`:
  infinite-horizon fractional Laplacian limit `δ → +∞`.
* `localStiffnessMatrix`, `localStiffnessMatrix_eq_tridiag`, `smallHorizonC`,
  `boundaryJumpCorrection`, `nonuniformIEntry_of_le_meshMinStep`,
  `nonuniformIEntry_fiveDiag_of_le_meshMinStep`, `nonlocalStiffnessℝ_smallHorizonFracKernel`,
  `nonlocalStiffnessΩ_smallHorizonFracKernel`,
  `tendsto_nonlocalStiffnessℝ_smallHorizon_nhdsWithin`,
  `tendsto_nonlocalStiffnessΩ_smallHorizon_nhdsWithin`: small-horizon closed forms and local limit
  `δ → 0⁺`.

## Source correspondence

`arxiv-version-CSW2024.tex` (`arXiv:2407.08988v1`):
- Section 2.1, `\label{AuvMnew}`
  (lines 420–459): `infStiffnessMatrix` and `δ → +∞` convergence.
- Section 2.2, `\label{Rmk:delta}` (lines 464–560): small-horizon expansion and `δ → 0⁺` limit.

## Formalization Notes

- `\label{HY2.3}` (line 432): `infFracCoeff` uses the limiting coefficient `1 / (2 * π)` at `α = 1`
  (since `2 * Γ(4 - 1) * cos(π / 2) = 0`).
- `\label{Ijks1}` (lines 498–506): `nonuniformIEntry_fiveDiag_of_le_meshMinStep` retains the factor
  `1 / 12` from `g(z; s)`.
- `\label{fracker0}`, `\label{Sjk2}` (lines 467, 486, 534): under
  `0 < δ ≤ meshMinStep y` (all `N + 1` element steps), `S_δ^ℝ = S₀ - c_α δ (S₀² + B)` and
  `S_δ^Ω = S₀ - c_α δ (S₀² + 2 B)` for `B = boundaryJumpCorrection y`.
-/

@[expose] public section
noncomputable section

open MeasureTheory Set Matrix Filter PaperLib
open scoped BigOperators Topology InnerProductSpace

namespace Papers.arxiv_2407_08988

private lemma integrable_and_integral_even_of_Ioi {g : ℝ → ℝ} (he : ∀ s, g (-s) = g s)
    (hi : IntegrableOn g (Ioi 0) volume) :
    Integrable g volume ∧ ∫ s : ℝ, g s = 2 * ∫ s in Ioi (0 : ℝ), g s := by
  have hemb := (MeasurableEquiv.neg ℝ).measurableEmbedding
  have hmp := Measure.measurePreserving_neg (volume : Measure ℝ)
  have hp : Neg.neg ⁻¹' Iio (0 : ℝ) = Ioi (0 : ℝ) := by ext s; simp
  have h : Integrable g volume := by
    rw [← integrableOn_univ, ← Iic_union_Ioi (a := (0 : ℝ)), integrableOn_union,
      ← show Iio (0 : ℝ) ∪ {0} = Iic 0 by ext s; simp [le_iff_lt_or_eq], integrableOn_union]
    exact ⟨⟨(hmp.integrableOn_comp_preimage hemb).mp (hp ▸ hi.congr_fun
      (fun s _ ↦ (he s).symm) measurableSet_Ioi), by simp [IntegrableOn]⟩, hi⟩
  exact ⟨h, by rw [(intervalIntegral.integral_Iic_add_Ioi h.integrableOn h.integrableOn).symm,
    integral_Iic_eq_integral_Iio, ← hmp.setIntegral_preimage_emb hemb g _, hp,
    setIntegral_congr_fun measurableSet_Ioi fun s _ ↦ he s, two_mul]⟩

/-! ### 1. Fractional-Limit Definitions, Cosine Integral, and Kernel Asymptotics -/
section FractionalLimitDefs

/-- Repaired fractional stiffness coefficient (`1 / (2 * π)` at `α = 1`). -/
def infFracCoeff (α : ℝ) : ℝ :=
  if α = 1 then 1 / (2 * Real.pi) else (2 * Real.Gamma (4 - α) * Real.cos (α * Real.pi / 2))⁻¹
theorem infFracCoeff_def (α : ℝ) : infFracCoeff α = if α = 1 then 1 / (2 * Real.pi)
    else (2 * Real.Gamma (4 - α) * Real.cos (α * Real.pi / 2))⁻¹ := rfl
@[simp, grind =] theorem infFracCoeff_one : infFracCoeff 1 = 1 / (2 * Real.pi) := ite_eq_left rfl
theorem infFracCoeff_of_ne_one {α : ℝ} (hα : α ≠ 1) :
    infFracCoeff α = (2 * Real.Gamma (4 - α) * Real.cos (α * Real.pi / 2))⁻¹ := ite_eq_right hα

/-- Distance kernel entry (`z^2 log z` at `α = 1`, `z^(3 - α)` for `α ≠ 1`) for `\label{HY2.3}`. -/
def infFracKernelEntry (α z : ℝ) : ℝ := if α = 1 then z ^ 2 * Real.log z else z ^ (3 - α)
theorem infFracKernelEntry_def (α z : ℝ) :
    infFracKernelEntry α z = if α = 1 then z ^ 2 * Real.log z else z ^ (3 - α) := rfl
@[simp, grind =] theorem infFracKernelEntry_one (z : ℝ) :
    infFracKernelEntry 1 z = z ^ 2 * Real.log z := ite_eq_left rfl
theorem infFracKernelEntry_of_ne_one {α : ℝ} (hα : α ≠ 1) (z : ℝ) :
    infFracKernelEntry α z = z ^ (3 - α) := ite_eq_right hα
@[simp] theorem infFracKernelEntry_zero {α : ℝ} (hα : α < 3) : infFracKernelEntry α 0 = 0 := by
  by_cases h1 : α = 1
  · subst h1; simp
  · rw [infFracKernelEntry_of_ne_one h1, Real.zero_rpow (by linarith)]

/-- Limiting fractional Laplacian FEM stiffness matrix `S_∞`. -/
def infStiffnessMatrix {N : ℕ} (y : Fin (N + 2) → ℝ) (α : ℝ) : Matrix (Fin N) (Fin N) ℝ :=
  Matrix.of fun j k ↦ infFracCoeff α * (secondDiffStencil y j ⬝ᵥ
    (Matrix.of (fun r p ↦ infFracKernelEntry α (nodeDistMatrix y j k r p)) *ᵥ
      secondDiffStencil y k))
@[simp, grind =] theorem infStiffnessMatrix_apply {N : ℕ} (y : Fin (N + 2) → ℝ) (α : ℝ)
    (j k : Fin N) : infStiffnessMatrix y α j k = infFracCoeff α * (secondDiffStencil y j ⬝ᵥ
      (Matrix.of (fun r p ↦ infFracKernelEntry α (nodeDistMatrix y j k r p)) *ᵥ
        secondDiffStencil y k)) := rfl

/-- Symmetry of `infStiffnessMatrix y α`. -/
theorem isSymm_infStiffnessMatrix {N : ℕ} (y : Fin (N + 2) → ℝ) (α : ℝ) :
    (infStiffnessMatrix y α).IsSymm := by
  ext j k; simp only [Matrix.transpose_apply, infStiffnessMatrix_apply, dotProduct, Matrix.mulVec,
    Matrix.of_apply, Finset.mul_sum]; rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun p _ ↦ Finset.sum_congr rfl fun r _ ↦ by
    rw [nodeDistMatrix_apply, nodeDistMatrix_apply, nodeDist_comm]; ring

private lemma one_sub_cos_div_abs_rpow_even {α : ℝ} (hα₀ : 0 < α) (hα₂ : α < 2) (ξ : ℝ) :
    Integrable (fun s : ℝ ↦ (1 - Real.cos (ξ * s)) / |s| ^ (1 + α)) volume ∧
      ∫ s : ℝ, (1 - Real.cos (ξ * s)) / |s| ^ (1 + α) =
        2 * ∫ s in Ioi (0 : ℝ), (1 - Real.cos (ξ * s)) / s ^ (1 + α) := by
  have h := integrable_and_integral_even_of_Ioi (g := fun s ↦ (1 - Real.cos (ξ * s)) /
    |s| ^ (1 + α)) (fun s ↦ by simp [mul_neg]) ((Real.integrableOn_one_sub_cos_mul_div_rpow_Ioi
      hα₀ hα₂ ξ).congr_fun (fun s (hs : 0 < s) ↦ by rw [abs_of_pos hs]) measurableSet_Ioi)
  exact ⟨h.1, h.2.trans (congrArg (2 * ·) (setIntegral_congr_fun measurableSet_Ioi
    fun s (hs : 0 < s) ↦ by rw [abs_of_pos hs]))⟩

/-- Full-line cosine-difference Mellin integral. -/
theorem integral_one_sub_cos_div_abs_rpow {α : ℝ} (hα₀ : 0 < α) (hα₂ : α < 2) (ξ : ℝ) :
    ∫ s : ℝ, (1 - Real.cos (ξ * s)) / |s| ^ (1 + α) = (fracKernelConst α)⁻¹ * |ξ| ^ α := by
  rw [(one_sub_cos_div_abs_rpow_even hα₀ hα₂ ξ).2, Real.integral_one_sub_cos_mul_div_rpow_Ioi hα₀
    hα₂ ξ, ← fracKernelConst_def]; field_simp [(fracKernelConst_pos hα₀ hα₂).ne']

/-- Vanishing of the second-moment distance sum `∑ r p, c_j r * c_k p * (d_{j,r}^{k,p})^2 = 0`. -/
theorem sum_secondDiffStencil_mul_dist_sq_eq_zero {N : ℕ} {y : Fin (N + 2) → ℝ} (hy : StrictMono y)
    (j k : Fin N) : ∑ r : Fin 3, ∑ p : Fin 3,
      secondDiffStencil y j r * secondDiffStencil y k p * nodeDistMatrix y j k r p ^ 2 = 0 := by
  simp_rw [fun r p ↦ show secondDiffStencil y j r * secondDiffStencil y k p *
      nodeDistMatrix y j k r p ^ 2 = (secondDiffStencil y j r * y (hatStencilNode j r) ^ 2) *
      secondDiffStencil y k p - 2 * (secondDiffStencil y j r * y (hatStencilNode j r)) *
      (secondDiffStencil y k p * y (hatStencilNode k p)) + secondDiffStencil y j r *
      (secondDiffStencil y k p * y (hatStencilNode k p) ^ 2) from by
        rw [nodeDistMatrix_apply, nodeDist_apply, sq_abs]; ring,
    Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum, ← Finset.sum_mul,
    sum_secondDiffStencil_eq_zero, sum_secondDiffStencil_mul_node_eq_zero hy]; ring

private lemma cubicStencilKernel_of_le {z s : ℝ} (hs : 0 ≤ s) (hsz : s ≤ z) :
    cubicStencilKernel z s = -(1 / 2 : ℝ) * z * s ^ 2 := by
  rw [cubicStencilKernel_apply, abs_of_nonneg (by linarith), abs_of_nonneg (by linarith),
    abs_of_nonneg (by linarith)]; ring

private lemma cubicStencilKernel_of_ge {z s : ℝ} (hz : 0 ≤ z) (hzs : z ≤ s) :
    cubicStencilKernel z s =
      -(1 / 6 : ℝ) * s ^ 3 - (1 / 2 : ℝ) * z ^ 2 * s + (1 / 6 : ℝ) * z ^ 3 := by
  rw [cubicStencilKernel_apply, abs_of_nonneg (by linarith), abs_of_nonneg hz,
    abs_of_nonpos (by linarith)]; ring

private lemma nodeDistMatrix_le_diam {N : ℕ} {y : Fin (N + 2) → ℝ} (hy : StrictMono y)
    (j k : Fin N) (r p : Fin 3) : nodeDistMatrix y j k r p ≤ y (Fin.last (N + 1)) - y 0 := by
  have hb (i : Fin (N + 2)) : y 0 ≤ y i ∧ y i ≤ y (Fin.last (N + 1)) :=
    ⟨hy.monotone (Fin.zero_le i), hy.monotone (Fin.le_last i)⟩
  rw [nodeDistMatrix_apply, nodeDist_apply, abs_sub_le_iff]
  constructor <;> linarith [hb (hatStencilNode j r), hb (hatStencilNode k p)]

/-- Eventual constancy of `nonuniformIEntry y j k s` for `s ≥ y (Fin.last (N + 1)) - y 0`. -/
theorem nonuniformIEntry_eq_const_of_ge {N : ℕ} {y : Fin (N + 2) → ℝ} (hy : StrictMono y)
    (j k : Fin N) {s : ℝ} (hs : y (Fin.last (N + 1)) - y 0 ≤ s) :
    nonuniformIEntry y j k s = (1 / 6 : ℝ) * ∑ r : Fin 3, ∑ p : Fin 3,
      secondDiffStencil y j r * secondDiffStencil y k p * nodeDistMatrix y j k r p ^ 3 := by
  rw [nonuniformIEntry_eq_sum]
  have ht (r p : Fin 3) : secondDiffStencil y j r * cubicStencilKernel (nodeDistMatrix y j k r p) s
      * secondDiffStencil y k p = -(1 / 6 : ℝ) * s ^ 3 * (secondDiffStencil y j r *
      secondDiffStencil y k p) - (1 / 2 : ℝ) * s * (secondDiffStencil y j r *
      secondDiffStencil y k p * nodeDistMatrix y j k r p ^ 2) + (1 / 6 : ℝ) *
      (secondDiffStencil y j r * secondDiffStencil y k p * nodeDistMatrix y j k r p ^ 3) := by
    rw [cubicStencilKernel_of_ge (z := nodeDistMatrix y j k r p) (abs_nonneg _)
      ((nodeDistMatrix_le_diam hy j k r p).trans hs)]; ring
  simp_rw [ht, Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum,
    sum_secondDiffStencil_eq_zero, mul_zero, Finset.sum_const_zero,
    sum_secondDiffStencil_mul_dist_sq_eq_zero hy j k, mul_zero, sub_self, zero_add]

end FractionalLimitDefs

/-! ### 2. Convergence `δ → +∞` and Fourier Representation (`Theorem 2.2`) -/
section FractionalLimitConvergence

/-- Integrability on `(0, ∞)` of `I_{jk}(s) ρ_∞(s)` for `0 < α < 2` and `StrictMono y`. -/
theorem integrableOn_nonuniformIEntry_mul_fracKernel {N : ℕ} {y : Fin (N + 2) → ℝ}
    (hy : StrictMono y) (j k : Fin N) {α : ℝ} (hα₀ : 0 < α) (hα₂ : α < 2) :
    IntegrableOn (fun s : ℝ ↦ nonuniformIEntry y j k s * fracKernel α s) (Ioi 0) volume := by
  let B := max (y (Fin.last (N + 1)) - y 0) 1
  have hB₀ : 0 < B := lt_of_lt_of_le zero_lt_one (le_max_right _ _)
  let K := ∑ r : Fin 3, ∑ p : Fin 3,
    |secondDiffStencil y j r * secondDiffStencil y k p| * (nodeDistMatrix y j k r p / 2 + B)
  have hk_le {z s : ℝ} (hz : 0 ≤ z) (hs₀ : 0 < s) (hsB : s ≤ B) :
      |cubicStencilKernel z s| ≤ (z / 2 + B) * s ^ 2 := by
    rcases le_or_gt s z with hsz | hzs
    · rw [cubicStencilKernel_of_le hs₀.le hsz, abs_mul, abs_mul, abs_of_neg (by norm_num),
        abs_of_nonneg hz, abs_of_nonneg (sq_nonneg s)]; nlinarith [sq_nonneg s]
    · rw [cubicStencilKernel_of_ge hz hzs.le, abs_le]
      have := mul_le_mul_of_nonneg_right (sq_le_sq' (by linarith) hzs.le) hs₀.le
      have := pow_le_pow_left₀ hz hzs.le 3
      constructor <;> nlinarith [sq_nonneg s, mul_nonneg hz (sq_nonneg s)]
  have hc : Continuous fun s ↦ nonuniformIEntry y j k s := by
    simp_rw [nonuniformIEntry_eq_sum, cubicStencilKernel_apply]; fun_prop
  have hmeas : AEStronglyMeasurable (fun s ↦ nonuniformIEntry y j k s * fracKernel α s)
      (volume.restrict (Ioi 0)) := hc.aestronglyMeasurable.restrict.mul ((continuousOn_const.div
    (continuousOn_id.rpow_const fun _ (hs : 0 < _) ↦ Or.inl hs.ne')
    fun _ (hs : 0 < _) ↦ (Real.rpow_pos_of_pos hs _).ne').aestronglyMeasurable measurableSet_Ioi)
  have h_loc : IntegrableOn (fun s ↦ nonuniformIEntry y j k s * fracKernel α s) (Ioc 0 B)
      volume := by
    refine Integrable.mono' ((intervalIntegrable_iff_integrableOn_Ioc_of_le hB₀.le).mp
      ((intervalIntegral.intervalIntegrable_rpow' (by linarith : (-1 : ℝ) < 1 - α)).const_mul
        (K * fracKernelConst α))) (hmeas.mono_measure (Measure.restrict_mono Ioc_subset_Ioi_self
          le_rfl)) ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioc] with s hs
    have hI : |nonuniformIEntry y j k s| ≤ K * s ^ 2 := by
      rw [nonuniformIEntry_eq_sum]; dsimp only [K]; simp_rw [Finset.sum_mul]
      exact (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun r _ ↦
        (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun p _ ↦ by
          rw [show secondDiffStencil y j r * cubicStencilKernel (nodeDistMatrix y j k r p) s *
              secondDiffStencil y k p = (secondDiffStencil y j r * secondDiffStencil y k p) *
                cubicStencilKernel (nodeDistMatrix y j k r p) s by ring, abs_mul, mul_assoc]
          exact mul_le_mul_of_nonneg_left (hk_le (abs_nonneg _) hs.1 hs.2) (abs_nonneg _)))
    rw [Real.norm_eq_abs, abs_mul, fracKernel_apply, abs_of_pos (div_pos (fracKernelConst_pos hα₀
      hα₂) (Real.rpow_pos_of_pos hs.1 _)), show K * fracKernelConst α * s ^ (1 - α) = (K * s ^ 2) *
      (fracKernelConst α / s ^ (1 + α)) by rw [show (1 - α : ℝ) = (2 : ℝ) - (1 + α) by ring,
        Real.rpow_sub hs.1, Real.rpow_two]; ring]
    exact mul_le_mul_of_nonneg_right hI
      (div_nonneg (fracKernelConst_pos hα₀ hα₂).le (Real.rpow_nonneg hs.1.le _))
  simpa only [Ioc_union_Ioi_eq_Ioi hB₀.le] using h_loc.union (IntegrableOn.congr_fun
    ((integrableOn_Ioi_rpow_of_lt (by linarith : -(1 + α) < -1) hB₀).const_mul (((1 / 6 : ℝ) *
      ∑ r : Fin 3, ∑ p : Fin 3, secondDiffStencil y j r * secondDiffStencil y k p *
      nodeDistMatrix y j k r p ^ 3) * fracKernelConst α)) (fun s hs ↦ by
    rw [nonuniformIEntry_eq_const_of_ge hy j k ((le_max_left _ 1).trans hs.le), fracKernel_apply,
      Real.rpow_neg (hB₀.trans hs).le]; ring) measurableSet_Ioi)

private def cInf (α : ℝ) : ℝ :=
  if α = 1 then 1 / 2 else (α * (1 - α) * (2 - α) * (3 - α))⁻¹
private def cB0 (α D : ℝ) : ℝ := if α = 1 then D ^ 2 / 12 else D ^ (3 - α) / (6 * (3 - α))
private def cB2 (α D : ℝ) : ℝ :=
  if α = 1 then 1 / 4 + Real.log D / 2 else D ^ (1 - α) / (2 * (1 - α))
private def cB3 (α D : ℝ) : ℝ := if α = 1 then (6 * D)⁻¹ else D ^ (-α) / (6 * α)
private def cErr (α d ε : ℝ) : ℝ := if d = 0 then
  (if α = 1 then ε ^ 2 / 12 else ε ^ (3 - α) / (6 * (3 - α)))
  else d * (if α = 1 then ε / 2 else ε ^ (2 - α) / (2 * (2 - α)))
private def cVal (α d D ε : ℝ) : ℝ :=
  cInf α * infFracKernelEntry α d - cB0 α D - d ^ 2 * cB2 α D - d ^ 3 * cB3 α D + cErr α d ε

private lemma integral_cubicStencilKernel_mul_rpow {α d D ε : ℝ} (hα₀ : 0 < α) (hα₂ : α < 2)
    (hd₀ : 0 ≤ d) (hdD : d ≤ D) (hε₀ : 0 < ε) (hεD : ε ≤ D) (hεd : d = 0 ∨ ε ≤ d) :
    ∫ s in ε..D, cubicStencilKernel d s * s ^ (-(1 + α)) = cVal α d D ε := by
  have h2α : 2 - α ≠ 0 := by linarith
  have h3α : 3 - α ≠ 0 := by linarith
  have hi {u v : ℝ} (hu : 0 < u) (huv : u ≤ v) (c p : ℝ) :
      IntervalIntegrable (fun s : ℝ ↦ c * s ^ (p - 1)) volume u v :=
    (continuousOn_const.mul (continuousOn_id.rpow_const fun _ hs ↦
      Or.inl (hu.trans_le (uIcc_of_le huv ▸ hs).1).ne')).intervalIntegrable
  have hrp {u v : ℝ} (hu : 0 < u) (huv : u ≤ v) {c p : ℝ} (hp : p ≠ 0) :
      ∫ s in u..v, c * s ^ (p - 1) = c * v ^ p / p - c * u ^ p / p := by
    rw [intervalIntegral.integral_const_mul, integral_rpow (Or.inr ⟨fun h ↦ by apply hp; linarith,
      fun h0 ↦ (hu.trans_le (uIcc_of_le huv ▸ h0).1).false⟩), sub_add_cancel]; ring
  have hpow {s : ℝ} (hs : 0 < s) (k : ℕ) (c : ℝ) (hk : (k : ℝ) = c) :
      s ^ k * s ^ (-(1 + α)) = s ^ (c - α - 1) := by
    rw [← Real.rpow_natCast s k, hk, ← Real.rpow_add hs]; congr 1; ring
  have hic {u v : ℝ} (hu : 0 < u) (huv : u ≤ v) :
      IntervalIntegrable (fun s : ℝ ↦ cubicStencilKernel d s * s ^ (-(1 + α))) volume u v :=
    ((by simp only [cubicStencilKernel_apply]; fun_prop :
        Continuous fun s ↦ cubicStencilKernel d s).continuousOn.mul
      (continuousOn_id.rpow_const fun _ hs ↦
        Or.inl (hu.trans_le (uIcc_of_le huv ▸ hs).1).ne')).intervalIntegrable
  rcases hεd with rfl | hεd
  · rw [intervalIntegral.integral_congr (g := fun s ↦ -(1 / 6 : ℝ) * s ^ ((3 : ℝ) - α - 1))
      fun s hs ↦ by
        dsimp only; have hs₀ := hε₀.trans_le (uIcc_of_le hεD ▸ hs).1
        rw [cubicStencilKernel_of_ge le_rfl hs₀.le, show (-(1 / 6 : ℝ) * s ^ 3 - (1 / 2 : ℝ) *
          0 ^ 2 * s + (1 / 6 : ℝ) * 0 ^ 3) * s ^ (-(1 + α)) = -(1 / 6 : ℝ) * (s ^ 3 *
          s ^ (-(1 + α))) by ring, hpow hs₀ 3 3 (by norm_num)], hrp hε₀ hεD h3α]
    dsimp only [cVal, cInf, cB0, cB2, cB3, cErr]; by_cases h1 : α = 1
    · subst h1; simp [show (3 - (1 : ℝ)) = 2 by norm_num]; ring
    · rw [infFracKernelEntry_zero (by linarith)]; simp only [ite_eq_right h1, ite_true, mul_zero]
      field_simp [h3α]; ring
  · have hd_pos : 0 < d := hε₀.trans_le hεd
    have hL : ∫ s in ε..d, cubicStencilKernel d s * s ^ (-(1 + α)) = (-(1 / 2 : ℝ) * d) *
        d ^ (2 - α) / (2 - α) - (-(1 / 2 : ℝ) * d) * ε ^ (2 - α) / (2 - α) :=
      (intervalIntegral.integral_congr (g := fun s ↦ (-(1 / 2 : ℝ) * d) * s ^ ((2 : ℝ) - α - 1))
        fun s hs ↦ by
          dsimp only; have hs₀ := hε₀.trans_le (uIcc_of_le hεd ▸ hs).1
          rw [cubicStencilKernel_of_le hs₀.le (uIcc_of_le hεd ▸ hs).2, show (-(1 / 2 : ℝ) * d *
            s ^ 2) * s ^ (-(1 + α)) = (-(1 / 2 : ℝ) * d) * (s ^ 2 * s ^ (-(1 + α))) by ring,
            hpow hs₀ 2 2 (by norm_num)]).trans (hrp hε₀ hεd h2α)
    have hsplit := intervalIntegral.integral_add_adjacent_intervals (hic hε₀ hεd) (hic hd_pos hdD)
    by_cases h1 : α = 1
    · subst h1
      have hlin : IntervalIntegrable (fun s : ℝ ↦ -(1 / 6 : ℝ) * s) volume d D :=
        (continuous_const.mul continuous_id).intervalIntegrable _ _
      have hinv : IntervalIntegrable (fun s : ℝ ↦ (1 / 2 : ℝ) * d ^ 2 * s⁻¹) volume d D :=
        ((continuousOn_id.inv₀ fun _ hs ↦ (hd_pos.trans_le
          (uIcc_of_le hdD ▸ hs).1).ne').const_mul _).intervalIntegrable
      have hR : ∫ s in d..D, cubicStencilKernel d s * s ^ (-(1 + (1 : ℝ))) = -(1 / 6 : ℝ) *
          ((D ^ 2 - d ^ 2) / 2) - (1 / 2 : ℝ) * d ^ 2 * Real.log (D / d) + ((1 / 6 : ℝ) * d ^ 3 *
          D⁻¹ / -1 - (1 / 6 : ℝ) * d ^ 3 * d⁻¹ / -1) :=
        (intervalIntegral.integral_congr (g := fun s ↦ -(1 / 6 : ℝ) * s - (1 / 2 : ℝ) * d ^ 2 * s⁻¹
            + (1 / 6 : ℝ) * d ^ 3 * s ^ ((-1 : ℝ) - 1)) fun s hs ↦ by
          dsimp only; have hs₀ := hd_pos.trans_le (uIcc_of_le hdD ▸ hs).1
          rw [cubicStencilKernel_of_ge hd₀ (uIcc_of_le hdD ▸ hs).1, show -(1 + (1 : ℝ)) =
            -((2 : ℕ) : ℝ) by norm_num, Real.rpow_neg hs₀.le, Real.rpow_natCast,
            show s ^ ((-1 : ℝ) - 1) = (s ^ 2)⁻¹ by rw [show (-1 : ℝ) - 1 = -((2 : ℕ) : ℝ) by
              norm_num, Real.rpow_neg hs₀.le, Real.rpow_natCast]]
          field_simp [hs₀.ne']).trans (by
            rw [intervalIntegral.integral_add (hlin.sub hinv) (hi hd_pos hdD _ _),
              intervalIntegral.integral_sub hlin hinv, intervalIntegral.integral_const_mul,
              integral_id, intervalIntegral.integral_const_mul,
              integral_inv_of_pos hd_pos (hd_pos.trans_le hdD), hrp hd_pos hdD (by norm_num),
              Real.rpow_neg_one, Real.rpow_neg_one])
      rw [← hsplit, hL, hR, Real.log_div (hd_pos.trans_le hdD).ne' hd_pos.ne']
      dsimp only [cVal, cInf, cB0, cB2, cB3, cErr]
      simp [hd_pos.ne', show (2 - (1 : ℝ)) = 1 by norm_num]
      field_simp [hd_pos.ne', (hd_pos.trans_le hdD).ne']; ring
    · have h1α : 1 - α ≠ 0 := sub_ne_zero.mpr (Ne.symm h1)
      have hR : ∫ s in d..D, cubicStencilKernel d s * s ^ (-(1 + α)) = (-(1 / 6 : ℝ) * D ^ (3 - α)
          / (3 - α) - -(1 / 6 : ℝ) * d ^ (3 - α) / (3 - α)) - ((1 / 2 : ℝ) * d ^ 2 * D ^ (1 - α) /
          (1 - α) - (1 / 2 : ℝ) * d ^ 2 * d ^ (1 - α) / (1 - α)) + ((1 / 6 : ℝ) * d ^ 3 * D ^ (-α) /
          (-α) - (1 / 6 : ℝ) * d ^ 3 * d ^ (-α) / (-α)) :=
        (intervalIntegral.integral_congr (g := fun s ↦ -(1 / 6 : ℝ) * s ^ ((3 : ℝ) - α - 1) -
            (1 / 2 : ℝ) * d ^ 2 * s ^ ((1 : ℝ) - α - 1) + (1 / 6 : ℝ) * d ^ 3 * s ^ (-α - 1))
            fun s hs ↦ by
          dsimp only; have hs₀ := hd_pos.trans_le (uIcc_of_le hdD ▸ hs).1
          rw [cubicStencilKernel_of_ge hd₀ (uIcc_of_le hdD ▸ hs).1, add_mul, sub_mul,
            mul_assoc (-(1 / 6 : ℝ)), hpow hs₀ 3 3 (by norm_num), show (1 / 2 : ℝ) * d ^ 2 * s *
              s ^ (-(1 + α)) = (1 / 2 : ℝ) * d ^ 2 * (s ^ 1 * s ^ (-(1 + α))) by ring,
            hpow hs₀ 1 1 (by norm_num), show -(1 + α) = -α - 1 by ring]).trans (by
          rw [intervalIntegral.integral_add ((hi hd_pos hdD _ _).sub (hi hd_pos hdD _ _))
              (hi hd_pos hdD _ _), intervalIntegral.integral_sub (hi hd_pos hdD _ _)
              (hi hd_pos hdD _ _), hrp hd_pos hdD h3α, hrp hd_pos hdD h1α,
            hrp hd_pos hdD (neg_ne_zero.mpr hα₀.ne')])
      have hp (m : ℕ) (r : ℝ) (hr : (3 : ℝ) - m - α = r) : d ^ r = d ^ (3 - α) * (d ^ m)⁻¹ := by
        rw [← hr, show (3 : ℝ) - m - α = (3 - α) + -(m : ℝ) by ring, Real.rpow_add hd_pos,
          Real.rpow_neg hd_pos.le, Real.rpow_natCast]
      rw [← hsplit, hL, hR, hp 1 (2 - α) (by ring), hp 2 (1 - α) (by ring), hp 3 (-α) (by ring)]
      dsimp only [cVal, cInf, cB0, cB2, cB3, cErr, infFracKernelEntry]
      simp only [ite_eq_right h1, ite_eq_right hd_pos.ne']
      field_simp [hd_pos.ne', hα₀.ne', h1α, h2α, h3α]; ring

/-- Exact evaluation of `∫_0^∞ I_{jk}(s) ρ_∞(s) ds = (S_∞)_{jk}` for `0 < α < 2` (including the
repaired `α = 1` logarithmic entry) and `StrictMono y`. -/
theorem integral_nonuniformIEntry_mul_fracKernel_eq {N : ℕ} {y : Fin (N + 2) → ℝ}
    (hy : StrictMono y) (j k : Fin N) {α : ℝ} (hα₀ : 0 < α) (hα₂ : α < 2) :
    ∫ s in Ioi (0 : ℝ), nonuniformIEntry y j k s * fracKernel α s =
      infStiffnessMatrix y α j k := by
  let f s := nonuniformIEntry y j k s * fracKernel α s
  let w r p := secondDiffStencil y j r * secondDiffStencil y k p
  let d r p := nodeDistMatrix y j k r p
  have hf_int := integrableOn_nonuniformIEntry_mul_fracKernel hy j k hα₀ hα₂
  let D : ℝ := max (y (Fin.last (N + 1)) - y 0) 1
  have hD₀ : 0 < D := lt_of_lt_of_le zero_lt_one (le_max_right _ _)
  have h_ev_d : ∀ᶠ ε in 𝓝[>] (0 : ℝ), ∀ r p : Fin 3, d r p = 0 ∨ ε ≤ d r p :=
    Filter.eventually_all.mpr fun r ↦ Filter.eventually_all.mpr fun p ↦
      (abs_nonneg _ : 0 ≤ d r p).eq_or_lt.elim (fun h0 ↦ .of_forall fun _ ↦ Or.inl h0.symm)
        (fun hp ↦ Eventually.mono (Ioo_mem_nhdsGT hp) fun _ hε ↦ Or.inr hε.2.le)
  let M3 : ℝ := ∑ r : Fin 3, ∑ p : Fin 3, w r p * d r p ^ 3
  have htail_eq :
      ∫ s in Ioi D, f s = (1 / 6 : ℝ) * fracKernelConst α * M3 * (D ^ (-α) / α) := by
    have hcongr : EqOn f (fun s ↦ ((1 / 6 : ℝ) * M3 * fracKernelConst α) * s ^ (-(1 + α)))
        (Ioi D) := fun s hs ↦ by
      dsimp only [f]; rw [nonuniformIEntry_eq_const_of_ge hy j k ((le_max_left _ 1).trans hs.le),
        fracKernel_apply, Real.rpow_neg (hD₀.trans hs).le, div_eq_mul_inv]; dsimp only [M3]; ring
    rw [setIntegral_congr_fun measurableSet_Ioi hcongr, integral_const_mul,
      integral_Ioi_rpow_of_lt (by linarith : -(1 + α) < -1) hD₀,
      show -(1 + α) + 1 = -α by ring]; ring
  let err (ε : ℝ) := fracKernelConst α * ∑ r : Fin 3, ∑ p : Fin 3, w r p * cErr α (d r p) ε
  have h_eq_ev : ∀ᶠ ε in 𝓝[>] 0, ∫ s in Ioi ε, f s = infStiffnessMatrix y α j k + err ε := by
    filter_upwards [Ioo_mem_nhdsGT hD₀, h_ev_d] with ε hε hεd
    have hε₀ : 0 < ε := hε.1; have hεD : ε ≤ D := hε.2.le
    have hsplit : ∫ s in Ioi ε, f s = (∫ s in ε..D, f s) + ∫ s in Ioi D, f s := by
      rw [← Ioc_union_Ioi_eq_Ioi hεD, setIntegral_union Ioc_disjoint_Ioi_same measurableSet_Ioi
        (hf_int.mono_set fun s hs ↦ hε₀.trans hs.1) (hf_int.mono_set fun s hs ↦ hD₀.trans hs),
        intervalIntegral.integral_of_le hεD]
    have hint_rp (r p : Fin 3) : IntervalIntegrable (fun s : ℝ ↦ (fracKernelConst α * w r p) *
        (cubicStencilKernel (d r p) s * s ^ (-(1 + α)))) volume ε D :=
      (continuousOn_const.mul ((by simp only [cubicStencilKernel_apply]; fun_prop :
        Continuous fun s ↦ cubicStencilKernel (d r p) s).continuousOn.mul
        (continuousOn_id.rpow_const fun _ hs ↦ Or.inl (hε₀.trans_le
          (uIcc_of_le hεD ▸ hs).1).ne'))).intervalIntegrable
    have hsum_eps : ∫ s in ε..D, f s =
        fracKernelConst α * ∑ r : Fin 3, ∑ p : Fin 3, w r p * cVal α (d r p) D ε := by
      rw [intervalIntegral.integral_congr (g := fun s ↦ ∑ r : Fin 3, ∑ p : Fin 3,
          (fracKernelConst α * w r p) * (cubicStencilKernel (d r p) s * s ^ (-(1 + α))))
        fun s hs ↦ by
          dsimp only [f]; rw [uIcc_of_le hεD] at hs
          rw [nonuniformIEntry_eq_sum, fracKernel_apply, Real.rpow_neg (hε₀.trans_le hs.1).le,
            div_eq_mul_inv, Finset.sum_mul]; refine Finset.sum_congr rfl fun r _ ↦ ?_
          rw [Finset.sum_mul]; exact Finset.sum_congr rfl fun p _ ↦ by dsimp only [w, d]; ring,
        intervalIntegral.integral_finsetSum (fun r _ ↦ intervalIntegrable_iff.mpr
          (integrable_finsetSum Finset.univ fun p _ ↦ (hint_rp r p).def')), Finset.mul_sum]
      refine Finset.sum_congr rfl fun r _ ↦ ?_
      rw [intervalIntegral.integral_finsetSum (fun p _ ↦ hint_rp r p), Finset.mul_sum]
      exact Finset.sum_congr rfl fun p _ ↦ by rw [intervalIntegral.integral_const_mul,
        integral_cubicStencilKernel_mul_rpow (d := d r p) hα₀ hα₂ (abs_nonneg _)
        ((nodeDistMatrix_le_diam hy j k r p).trans (le_max_left _ 1)) hε₀ hεD (hεd r p)]; ring
    have hcoeff : fracKernelConst α * cInf α = infFracCoeff α := by
      by_cases h1 : α = 1
      · subst h1; simp [cInf, fracKernelConst_one]
      · have hg (p : ℝ) (hp : p ≠ 0) := Real.Gamma_add_one hp
        rw [show cInf α = (α * (1 - α) * (2 - α) * (3 - α))⁻¹ from ite_eq_right h1,
          fracKernelConst_def, show Real.fracLaplacianConst α = α * Real.rieszFluxConst α by
            rw [Real.rieszFluxConst_def]; field_simp [hα₀.ne'],
          Real.rieszFluxConst_eq_inv_two_Gamma_cos hα₀ h1 hα₂, show Real.cos (Real.pi * α / 2) =
            Real.cos (α * Real.pi / 2) by ring_nf, infFracCoeff_of_ne_one h1,
          show (4 - α : ℝ) = (3 - α) + 1 by ring, hg (3 - α) (by linarith),
          show (3 - α : ℝ) = (2 - α) + 1 by ring, hg (2 - α) (by linarith),
          show (2 - α : ℝ) = (1 - α) + 1 by ring, hg (1 - α) (sub_ne_zero.mpr (Ne.symm h1))]
        field_simp [hα₀.ne', sub_ne_zero.mpr (Ne.symm h1), (by linarith : 2 - α ≠ 0),
          (by linarith : 3 - α ≠ 0)]
    have hM3 : cB3 α D = D ^ (-α) / (6 * α) := by
      by_cases h1 : α = 1
      · subst h1; simp [cB3, Real.rpow_neg_one]; ring
      · exact ite_eq_right h1
    have hM : fracKernelConst α * ∑ r : Fin 3, ∑ p : Fin 3, w r p * (cInf α *
        infFracKernelEntry α (d r p)) = infStiffnessMatrix y α j k := by
      rw [infStiffnessMatrix_apply]; simp only [dotProduct, Matrix.mulVec, Matrix.of_apply,
        Finset.mul_sum]; exact Finset.sum_congr rfl fun r _ ↦ Finset.sum_congr rfl fun p _ ↦ by
        rw [← hcoeff]; dsimp only [w, d]; ring
    have hsc : ∑ r : Fin 3, ∑ p : Fin 3, w r p * cB0 α D = 0 := by
      simp_rw [w, ← Finset.sum_mul, ← Finset.sum_mul_sum, sum_secondDiffStencil_eq_zero, zero_mul]
    have hsd : ∑ r : Fin 3, ∑ p : Fin 3, w r p * (d r p ^ 2 * cB2 α D) = 0 := by
      rw [show (∑ r : Fin 3, ∑ p : Fin 3, w r p * (d r p ^ 2 * cB2 α D)) = (∑ r : Fin 3,
        ∑ p : Fin 3, w r p * d r p ^ 2) * cB2 α D by simp_rw [Finset.sum_mul, mul_assoc],
        sum_secondDiffStencil_mul_dist_sq_eq_zero hy j k, zero_mul]
    have hcongr_val : ∑ r : Fin 3, ∑ p : Fin 3, w r p * cVal α (d r p) D ε = (∑ r : Fin 3,
        ∑ p : Fin 3, w r p * (cInf α * infFracKernelEntry α (d r p))) - M3 * cB3 α D +
        ∑ r : Fin 3, ∑ p : Fin 3, w r p * cErr α (d r p) ε := by
      simp_rw [fun r p ↦ show w r p * cVal α (d r p) D ε = w r p * (cInf α * infFracKernelEntry α
          (d r p)) - w r p * cB0 α D - w r p * (d r p ^ 2 * cB2 α D) - (w r p * d r p ^ 3) *
          cB3 α D + w r p * cErr α (d r p) ε from by dsimp only [cVal]; ring,
        Finset.sum_add_distrib, Finset.sum_sub_distrib, hsc, hsd, sub_zero, ← Finset.sum_mul]; rfl
    rw [hsplit, hsum_eps, hcongr_val, htail_eq, mul_add, mul_sub, hM, hM3]; dsimp only [err]; ring
  have h_err_tendsto : Tendsto err (𝓝[>] 0) (𝓝 0) := by
    have hce (z : ℝ) : Tendsto (fun ε ↦ cErr α z ε) (𝓝[>] 0) (𝓝 0) := by
      have hr {p : ℝ} (hp : 0 < p) : Tendsto (fun ε : ℝ ↦ ε ^ p) (𝓝[>] 0) (𝓝 0) := by
        simpa [Real.zero_rpow hp.ne'] using
          ((Real.continuous_rpow_const hp.le).continuousWithinAt (s := Ioi 0) (x := 0)).tendsto
      have hid : Tendsto (fun ε : ℝ ↦ ε) (𝓝[>] 0) (𝓝 0) := continuousWithinAt_id
      dsimp only [cErr]; split_ifs
      · simpa using (hid.pow 2).div_const 12
      · simpa using (hr (by linarith : 0 < 3 - α)).div_const _
      · simpa using (hid.div_const 2).const_mul _
      · simpa using ((hr (by linarith : 0 < 2 - α)).div_const _).const_mul _
    have h0 : Tendsto err (𝓝[>] 0) (𝓝 (fracKernelConst α * ∑ _r : Fin 3, ∑ _p : Fin 3, 0)) :=
      (tendsto_finsetSum Finset.univ fun r _ ↦ tendsto_finsetSum Finset.univ fun p _ ↦ by
        simpa using (hce (d r p)).const_mul (w r p)).const_mul _
    simpa using h0
  have h_dom : Tendsto (fun ε : ℝ ↦ ∫ s in Ioi ε, f s) (𝓝[>] 0)
      (𝓝 (∫ s in Ioi (0 : ℝ), f s)) :=
    (tendsto_integral_filter_of_dominated_convergence (fun s ↦ ‖f s‖)
      (.of_forall fun _ ↦ hf_int.aestronglyMeasurable.indicator measurableSet_Ioi)
      (.of_forall fun _ ↦ ae_of_all _ fun s ↦ norm_indicator_le_norm_self f s) hf_int.norm
      (by filter_upwards [ae_restrict_mem measurableSet_Ioi] with s (hs : 0 < s)
          exact tendsto_const_nhds.congr' (Eventually.mono (Ioo_mem_nhdsGT hs) fun _ hε ↦
            (indicator_of_mem hε.2 f).symm))).congr' (Eventually.mono self_mem_nhdsWithin
      fun ε (hε : 0 < ε) ↦ by rw [setIntegral_indicator measurableSet_Ioi,
        inter_eq_right.mpr (Ioi_subset_Ioi hε.le)])
  exact tendsto_nhds_unique h_dom (by simpa only [add_zero] using ((tendsto_const_nhds (x :=
    infStiffnessMatrix y α j k)).add h_err_tendsto).congr' (h_eq_ev.mono fun _ h ↦ h.symm))

/-- Entrywise convergence of `fourierStiffnessMatrix y δ (truncFracKernel δ α)` to
`infStiffnessMatrix y α` as `δ → +∞` for `0 < α < 2` and `StrictMono y`.
-/
theorem tendsto_fourierStiffnessMatrix_truncFracKernel_atTop {N : ℕ} {y : Fin (N + 2) → ℝ}
    (hy : StrictMono y) {α : ℝ} (hα₀ : 0 < α) (hα₂ : α < 2) :
    Tendsto (fun δ : ℝ ↦ fourierStiffnessMatrix y δ (truncFracKernel δ α)) atTop
      (𝓝 (infStiffnessMatrix y α)) := by
  refine tendsto_pi_nhds.2 fun j ↦ tendsto_pi_nhds.2 fun k ↦ ?_
  refine ((integral_nonuniformIEntry_mul_fracKernel_eq hy j k hα₀ hα₂ ▸
    intervalIntegral_tendsto_integral_Ioi 0 (integrableOn_nonuniformIEntry_mul_fracKernel hy j k
      hα₀ hα₂) tendsto_id)).congr' ((eventually_ge_atTop (0 : ℝ)).mono fun δ hδ ↦ ?_)
  dsimp only; rw [fourierStiffnessMatrix_apply]; refine intervalIntegral.integral_congr_ae ?_
  filter_upwards [(by rw [ae_iff]; simp : ∀ᵐ s ∂(volume : Measure ℝ), s ≠ δ)] with s hs_ne hs_mem
  simp only [id_eq, uIoc_of_le hδ] at hs_mem
  rw [truncFracKernel_apply, ite_eq_left ⟨hs_mem.1, lt_of_le_of_ne hs_mem.2 hs_ne⟩]

/-- Full-line nonlocal stiffness matrix with `truncFracKernel δ α` converges to
`infStiffnessMatrix y α` as `δ → +∞`. -/
theorem tendsto_nonlocalStiffnessℝ_truncFracKernel_atTop {N : ℕ} {y : Fin (N + 2) → ℝ}
    (hy : StrictMono y) {α : ℝ} (hα₀ : 0 < α) (hα₂ : α < 2) :
    Tendsto (fun δ : ℝ ↦ nonlocalStiffnessℝ δ (truncFracKernel δ α) y) atTop
      (𝓝 (infStiffnessMatrix y α)) :=
  (tendsto_fourierStiffnessMatrix_truncFracKernel_atTop hy hα₀ hα₂).congr'
    ((eventually_ge_atTop (0 : ℝ)).mono fun _ hδ ↦ (nonlocalStiffnessℝ_eq_fourierStiffnessMatrix hδ
      (intervalIntegrable_sq_mul_truncFracKernel hδ hα₂) hy).symm)

private lemma continuous_bochnerFourier_nonlocalInteriorHat {N : ℕ} {y : Fin (N + 2) → ℝ}
    (hy : StrictMono y) (i : Fin N) : Continuous (fun ξ : ℝ ↦
      bochnerFourier (fun x : ℝ ↦ (nonlocalInteriorHat y i x : ℂ)) ξ) := by
  have hL1 : Integrable (fun x : ℝ ↦ (nonlocalInteriorHat y i x : ℂ)) volume :=
    (Complex.continuous_ofReal.comp (continuous_nonlocalInteriorHat hy i)
      ).integrable_of_hasCompactSupport
      ((hasCompactSupport_nonlocalInteriorHat hy i).comp_left Complex.ofReal_zero)
  simp_rw [bochnerFourier_eq_smul_fourier]
  exact (hL1.continuous_fourier.comp (continuous_id.const_smul ((2 * Real.pi)⁻¹ : ℝ))).const_smul _

private lemma integrable_rpow_mul_norm_bochnerFourier {N : ℕ} {y : Fin (N + 2) → ℝ}
    (hy : StrictMono y) {α : ℝ} (hα₀ : 0 < α) (hα₂ : α < 2) (j k : Fin N) :
    Integrable (fun ξ : ℝ ↦ |ξ| ^ α *
        ‖bochnerFourier (fun x : ℝ ↦ (nonlocalInteriorHat y j x : ℂ)) ξ‖ *
        ‖bochnerFourier (fun x : ℝ ↦ (nonlocalInteriorHat y k x : ℂ)) ξ‖) volume := by
  let Φ (i : Fin N) (ξ : ℝ) : ℂ := bochnerFourier (fun x : ℝ ↦ (nonlocalInteriorHat y i x : ℂ)) ξ
  let C (i : Fin N) : ℝ := (Real.sqrt (2 * Real.pi))⁻¹ * ∑ r : Fin 3, |secondDiffStencil y i r|
  have hbd (i : Fin N) (ξ : ℝ) (hξ : ξ ≠ 0) : ‖Φ i ξ‖ ≤ C i / ξ ^ 2 := by
    rw [show Φ i ξ = _ from bochnerFourier_nonlocalInteriorHat hy i hξ, norm_mul, norm_neg,
      one_div, norm_inv, norm_mul, Complex.norm_real, Real.norm_of_nonneg (Real.sqrt_nonneg _),
      norm_pow, Complex.norm_real, Real.norm_eq_abs, sq_abs, mul_inv, div_eq_mul_inv,
      show C i * (ξ ^ 2)⁻¹ = ((Real.sqrt (2 * Real.pi))⁻¹ * (ξ ^ 2)⁻¹) * ∑ r : Fin 3,
        |secondDiffStencil y i r| by dsimp only [C]; ring]
    refine mul_le_mul_of_nonneg_left ((norm_sum_le _ _).trans_eq (Finset.sum_congr rfl fun r _ ↦ by
      rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, show -((y (hatStencilNode i r) * ξ : ℝ) :
        ℂ) * Complex.I = (((-(y (hatStencilNode i r) * ξ) : ℝ) : ℂ) * Complex.I) by push_cast; ring,
        Complex.norm_exp_ofReal_mul_I, mul_one])) (by positivity)
  let ψ : ℝ → ℝ := fun ξ ↦ |ξ| ^ α * ‖Φ j ξ‖ * ‖Φ k ξ‖
  have hcont : Continuous ψ := ((continuous_abs.rpow_const fun _ ↦ Or.inr hα₀.le).mul
    (continuous_bochnerFourier_nonlocalInteriorHat hy j).norm).mul
    (continuous_bochnerFourier_nonlocalInteriorHat hy k).norm
  let g : ℝ → ℝ := fun ξ ↦ if 1 < |ξ| then (C j * C k) * |ξ| ^ (α - 4) else 0
  have hg_Ioi : IntegrableOn g (Ioi 0) volume := Ioc_union_Ioi_eq_Ioi
      (zero_le_one : (0 : ℝ) ≤ 1) ▸ ((integrableOn_zero (s := Ioc 0 1)).congr_fun
    (fun ξ hs ↦ by simp [g, abs_of_pos hs.1, not_lt.mpr hs.2]) measurableSet_Ioc).union
    (IntegrableOn.congr_fun ((integrableOn_Ioi_rpow_of_lt (by linarith : α - 4 < -1)
      zero_lt_one).const_mul (C j * C k)) (fun ξ hs ↦ by
        simp [g, abs_of_pos (zero_lt_one.trans hs), show (1 : ℝ) < ξ from hs]) measurableSet_Ioi)
  refine Integrable.mono' (((hcont.continuousOn.integrableOn_Icc (a := -1) (b := 1)
    ).integrable_indicator measurableSet_Icc).add (integrable_and_integral_even_of_Ioi (g := g)
      (fun ξ ↦ by simp [g, abs_neg]) hg_Ioi).1) hcont.aestronglyMeasurable (.of_forall fun ξ ↦ ?_)
  rw [Real.norm_eq_abs, abs_of_nonneg (by positivity : 0 ≤ ψ ξ)]
  by_cases h1 : |ξ| ≤ 1
  · simp [indicator_of_mem (mem_Icc.mpr (abs_le.mp h1)),
      show g ξ = 0 from ite_eq_right (not_lt.mpr h1)]
  · have hgt : 1 < |ξ| := lt_of_not_ge h1; have hξ0 : 0 < |ξ| := zero_lt_one.trans hgt
    have hne : ξ ≠ 0 := abs_pos.mp hξ0
    rw [Pi.add_apply, indicator_of_notMem (fun h ↦ hgt.not_ge (abs_le.mpr (mem_Icc.mp h))),
      zero_add, show g ξ = (C j * C k) * |ξ| ^ (α - 4) from ite_eq_left hgt]
    calc ψ ξ ≤ |ξ| ^ α * (C j / ξ ^ 2) * (C k / ξ ^ 2) := mul_le_mul (mul_le_mul_of_nonneg_left
          (hbd j ξ hne) (Real.rpow_nonneg hξ0.le _)) (hbd k ξ hne) (norm_nonneg _) (by positivity)
      _ = (C j * C k) * |ξ| ^ (α - 4) := by
          rw [show α - 4 = α + -(4 : ℕ) by ring, Real.rpow_add hξ0, Real.rpow_neg hξ0.le,
            Real.rpow_natCast, ← sq_abs ξ]; field_simp [hne]

private lemma bochnerFourier_nonlocalInteriorHat_neg {N : ℕ} {y : Fin (N + 2) → ℝ}
    (hy : StrictMono y) (i : Fin N) {ξ : ℝ} (hξ : ξ ≠ 0) :
    bochnerFourier (fun x : ℝ ↦ (nonlocalInteriorHat y i x : ℂ)) (-ξ) =
      starRingEnd ℂ (bochnerFourier (fun x : ℝ ↦ (nonlocalInteriorHat y i x : ℂ)) ξ) := by
  rw [bochnerFourier_nonlocalInteriorHat hy i (neg_ne_zero.mpr hξ),
    bochnerFourier_nonlocalInteriorHat hy i hξ, map_mul, map_neg, map_div₀, map_one, map_mul,
    Complex.conj_ofReal, map_pow, Complex.conj_ofReal, Complex.ofReal_neg, neg_sq, map_sum]
  congr 1; refine Finset.sum_congr rfl fun r _ ↦ ?_
  rw [map_mul, Complex.conj_ofReal, ← Complex.exp_conj, map_mul, map_neg, Complex.conj_ofReal,
    Complex.conj_I]
  congr 2; push_cast; ring

private lemma re_fourier_fracStiffness_eq_infStiffnessMatrix {N : ℕ} {y : Fin (N + 2) → ℝ}
    (hy : StrictMono y) {α : ℝ} (hα₀ : 0 < α) (hα₂ : α < 2) (j k : Fin N) :
    Complex.re (∫ ξ : ℝ, ((|ξ| ^ α : ℝ) : ℂ) *
        ⟪bochnerFourier (fun x : ℝ ↦ (nonlocalInteriorHat y j x : ℂ)) ξ,
          bochnerFourier (fun x : ℝ ↦ (nonlocalInteriorHat y k x : ℂ)) ξ⟫_ℂ) =
      infStiffnessMatrix y α j k := by
  let Φ (i : Fin N) (ξ : ℝ) : ℂ := bochnerFourier (fun x : ℝ ↦ (nonlocalInteriorHat y i x : ℂ)) ξ
  let H : ℝ × ℝ → ℝ := fun p ↦ fracKernelConst α *
    ((1 - Real.cos (p.2 * p.1)) / |p.1| ^ (1 + α)) * Complex.re ⟪Φ j p.2, Φ k p.2⟫_ℂ
  have hΦ_cont : ∀ i, Continuous (Φ i) := continuous_bochnerFourier_nonlocalInteriorHat hy
  have hH_meas : AEStronglyMeasurable H (volume.prod volume) :=
    (((measurable_const.mul ((measurable_const.sub (Real.continuous_cos.measurable.comp
      (continuous_snd.mul continuous_fst).measurable)).div ((continuous_abs.comp
      continuous_fst).measurable.pow_const (1 + α)))).mul (Complex.continuous_re.measurable.comp
      (Continuous.inner ((hΦ_cont j).comp continuous_snd) ((hΦ_cont k).comp
      continuous_snd)).measurable))).aestronglyMeasurable
  have h_s_int (ξ : ℝ) : Integrable (fun s : ℝ ↦ H (s, ξ)) volume :=
    ((one_sub_cos_div_abs_rpow_even hα₀ hα₂ ξ).1.const_mul (fracKernelConst α *
      Complex.re ⟪Φ j ξ, Φ k ξ⟫_ℂ)).congr (.of_forall fun s ↦ by dsimp only [H]; ring)
  have h_norm_int : Integrable (fun ξ : ℝ ↦ ∫ s : ℝ, ‖H (s, ξ)‖) volume := by
    refine Integrable.mono' (integrable_rpow_mul_norm_bochnerFourier hy hα₀ hα₂ j k)
      hH_meas.prod_swap.norm.integral_prod_right' (.of_forall fun ξ ↦ ?_)
    have heq : ∫ s : ℝ, ‖H (s, ξ)‖ = fracKernelConst α * |Complex.re ⟪Φ j ξ, Φ k ξ⟫_ℂ| *
        ∫ s : ℝ, (1 - Real.cos (ξ * s)) / |s| ^ (1 + α) := by
      rw [← integral_const_mul]; refine integral_congr_ae (.of_forall fun s ↦ ?_); dsimp only [H]
      rw [Real.norm_eq_abs, abs_mul, abs_mul, abs_of_pos (fracKernelConst_pos hα₀ hα₂),
        abs_of_nonneg (div_nonneg (by linarith [Real.cos_le_one (ξ * s)])
          (Real.rpow_nonneg (abs_nonneg _) _))]; ring
    rw [heq, integral_one_sub_cos_div_abs_rpow hα₀ hα₂ ξ, show fracKernelConst α *
        |Complex.re ⟪Φ j ξ, Φ k ξ⟫_ℂ| * ((fracKernelConst α)⁻¹ * |ξ| ^ α) = |ξ| ^ α *
        |Complex.re ⟪Φ j ξ, Φ k ξ⟫_ℂ| by field_simp [(fracKernelConst_pos hα₀ hα₂).ne'],
      Real.norm_eq_abs, abs_of_nonneg (by positivity)]
    exact (mul_le_mul_of_nonneg_left ((Complex.abs_re_le_norm _).trans (norm_inner_le_norm _ _))
      (Real.rpow_nonneg (abs_nonneg _) _)).trans_eq (by ring)
  have hswap := integral_integral_swap (f := fun s ξ ↦ H (s, ξ))
    ((integrable_prod_iff' hH_meas).mpr ⟨.of_forall h_s_int, h_norm_int⟩)
  have h_lhs_s (s : ℝ) (_ : s ≠ 0) :
      ∫ ξ : ℝ, H (s, ξ) = (1 / 2 : ℝ) * (nonuniformIEntry y j k |s| * fracKernel α |s|) := by
    let Ψ (i : Fin N) (x : ℝ) : ℂ := nonlocalInteriorHat y i (x + s) - nonlocalInteriorHat y i x
    have hint_s := fun i : Fin N ↦ integrable_nonlocalInteriorHat_shift_diff hy i s
    have hL2_s := fun i : Fin N ↦ memLp_nonlocalInteriorHat_shift_diff hy i s
    have hL2_int : Integrable (fun ξ : ℝ ↦ ⟪bochnerFourier (Ψ j) ξ, bochnerFourier (Ψ k) ξ⟫_ℂ)
        volume := (L2.integrable_inner (((hint_s j).memLp_bochnerFourier_two (hL2_s j)).toLp _)
      (((hint_s k).memLp_bochnerFourier_two (hL2_s k)).toLp _)).congr (by
      filter_upwards [((hint_s j).memLp_bochnerFourier_two (hL2_s j)).coeFn_toLp,
        ((hint_s k).memLp_bochnerFourier_two (hL2_s k)).coeFn_toLp] with ξ h1 h2; rw [h1, h2])
    have h_inner_eq (ξ : ℝ) : Complex.re ⟪bochnerFourier (Ψ j) ξ, bochnerFourier (Ψ k) ξ⟫_ℂ =
        2 * (1 - Real.cos (s * ξ)) * Complex.re ⟪Φ j ξ, Φ k ξ⟫_ℂ := by
      let e := Complex.exp ((s * ξ : ℝ) * Complex.I) - 1
      have hmod : starRingEnd ℂ e * e = ((2 * (1 - Real.cos (s * ξ)) : ℝ) : ℂ) := by
        rw [show e = Complex.exp ((s * ξ : ℝ) * Complex.I) - 1 from rfl, Complex.exp_mul_I,
          ← Complex.ofReal_cos, ← Complex.ofReal_sin, map_sub, map_add, map_one, map_mul,
          Complex.conj_ofReal, Complex.conj_ofReal, Complex.conj_I]
        have h1 : (Real.cos (s * ξ) : ℂ) ^ 2 + (Real.sin (s * ξ) : ℂ) ^ 2 = 1 :=
          mod_cast Real.cos_sq_add_sin_sq (s * ξ)
        simp only [Complex.ofReal_mul, Complex.ofReal_sub, Complex.ofReal_one, Complex.ofReal_ofNat]
        linear_combination h1 - (Real.sin (s * ξ) : ℂ) ^ 2 * Complex.I_sq
      dsimp only [Ψ, Φ]; rw [bochnerFourier_nonlocalInteriorHat_shift_diff hy j s ξ,
        bochnerFourier_nonlocalInteriorHat_shift_diff hy k s ξ, RCLike.inner_apply, map_mul,
        RCLike.inner_apply, show e * Φ k ξ * (starRingEnd ℂ e * starRingEnd ℂ (Φ j ξ)) =
          (starRingEnd ℂ e * e) * (Φ k ξ * starRingEnd ℂ (Φ j ξ)) by ring, hmod,
        Complex.re_ofReal_mul]
    have hre_pars : ∫ ξ : ℝ, 2 * (1 - Real.cos (s * ξ)) * Complex.re ⟪Φ j ξ, Φ k ξ⟫_ℂ =
        nonuniformIEntry y j k s := by
      simp_rw [← h_inner_eq, ← Complex.reCLM_apply]
      rw [Complex.reCLM.integral_comp_comm hL2_int, Complex.reCLM_apply,
        (hint_s j).integral_inner_bochnerFourier_eq (hL2_s j) (hint_s k) (hL2_s k),
        ← Complex.reCLM_apply, ← Complex.reCLM.integral_comp_comm]
      · simpa [Ψ, RCLike.inner_apply, mul_comm] using integral_hat_shift_diff_mul hy j k s
      · refine (L2.integrable_inner ((hL2_s j).toLp _) ((hL2_s k).toLp _)).congr ?_
        filter_upwards [(hL2_s j).coeFn_toLp, (hL2_s k).coeFn_toLp] with x h1 h2; rw [h1, h2]
    rw [show (fun ξ : ℝ ↦ H (s, ξ)) = fun ξ ↦ ((1 / 2 : ℝ) * fracKernel α |s|) *
        (2 * (1 - Real.cos (s * ξ)) * Complex.re ⟪Φ j ξ, Φ k ξ⟫_ℂ) from funext fun ξ ↦ by
          dsimp only [H]; rw [fracKernel_apply, mul_comm ξ s]; ring,
      integral_const_mul, hre_pars]
    rcases abs_choice s with h | h <;> (simp [h, nonuniformIEntry_neg]; ring)
  have h_lhs_full : ∫ s : ℝ, ∫ ξ : ℝ, H (s, ξ) = infStiffnessMatrix y α j k := by
    let g : ℝ → ℝ := fun s ↦ (1 / 2 : ℝ) * (nonuniformIEntry y j k |s| * fracKernel α |s|)
    have h_eq : EqOn g (fun s ↦ (1 / 2 : ℝ) * (nonuniformIEntry y j k s * fracKernel α s))
        (Ioi 0) := fun s hs ↦ by simp only [g, abs_of_pos hs]
    rw [integral_congr_ae ((by rw [ae_iff]; simp : ∀ᵐ s ∂(volume : Measure ℝ), s ≠ 0).mono
        fun s hs ↦ h_lhs_s s hs), (integrable_and_integral_even_of_Ioi (g := g) (fun s ↦ by
        simp [g]) (IntegrableOn.congr_fun ((integrableOn_nonuniformIEntry_mul_fracKernel hy j k hα₀
        hα₂).const_mul (1 / 2 : ℝ)) (fun s hs ↦ (h_eq hs).symm) measurableSet_Ioi)).2,
      setIntegral_congr_fun measurableSet_Ioi h_eq, integral_const_mul, ← mul_assoc,
      mul_one_div_cancel two_ne_zero, one_mul,
      integral_nonuniformIEntry_mul_fracKernel_eq hy j k hα₀ hα₂]
  have h_rhs_full : ∫ ξ : ℝ, ∫ s : ℝ, H (s, ξ) =
      Complex.re (∫ ξ : ℝ, ((|ξ| ^ α : ℝ) : ℂ) * ⟪Φ j ξ, Φ k ξ⟫_ℂ) := by
    have h_s_eq (ξ : ℝ) : ∫ s : ℝ, H (s, ξ) = |ξ| ^ α * Complex.re ⟪Φ j ξ, Φ k ξ⟫_ℂ := by
      rw [show (fun s : ℝ ↦ H (s, ξ)) = fun s ↦ (fracKernelConst α * Complex.re ⟪Φ j ξ, Φ k ξ⟫_ℂ) *
            ((1 - Real.cos (ξ * s)) / |s| ^ (1 + α)) from funext fun s ↦ by dsimp only [H]; ring,
        integral_const_mul, integral_one_sub_cos_div_abs_rpow hα₀ hα₂ ξ]
      field_simp [(fracKernelConst_pos hα₀ hα₂).ne']
    have h_c_int : Integrable (fun ξ : ℝ ↦ ((|ξ| ^ α : ℝ) : ℂ) * ⟪Φ j ξ, Φ k ξ⟫_ℂ) volume :=
      Integrable.mono' (integrable_rpow_mul_norm_bochnerFourier hy hα₀ hα₂ j k)
        (((Complex.continuous_ofReal.comp (continuous_abs.rpow_const fun _ ↦
          Or.inr hα₀.le)).mul (Continuous.inner (hΦ_cont j) (hΦ_cont k))).aestronglyMeasurable)
        (.of_forall fun ξ ↦ by
          rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (Real.rpow_nonneg (abs_nonneg _) _)]
          exact (mul_le_mul_of_nonneg_left (norm_inner_le_norm _ _)
            (Real.rpow_nonneg (abs_nonneg _) _)).trans_eq (by ring))
    simp_rw [h_s_eq, ← Complex.re_ofReal_mul]
    rw [← Complex.reCLM_apply, ← Complex.reCLM.integral_comp_comm h_c_int]; rfl
  rw [← h_rhs_full, ← hswap, h_lhs_full]

/-- Exact complex Fourier frequency-weighted inner product representation
`∫_ℝ |ξ|^α ⟪𝓕[φ_j](ξ), 𝓕[φ_k](ξ)⟫ dξ = (S_∞)_{jk}` for `0 < α < 2` and `StrictMono y`. -/
theorem fourier_fracStiffness_eq_infStiffnessMatrix {N : ℕ} {y : Fin (N + 2) → ℝ}
    (hy : StrictMono y) {α : ℝ} (hα₀ : 0 < α) (hα₂ : α < 2) (j k : Fin N) :
    (∫ ξ : ℝ, ((|ξ| ^ α : ℝ) : ℂ) *
        ⟪bochnerFourier (fun x : ℝ ↦ (nonlocalInteriorHat y j x : ℂ)) ξ,
          bochnerFourier (fun x : ℝ ↦ (nonlocalInteriorHat y k x : ℂ)) ξ⟫_ℂ) =
      (infStiffnessMatrix y α j k : ℂ) := by
  let F (ξ : ℝ) : ℂ := ((|ξ| ^ α : ℝ) : ℂ) *
    ⟪bochnerFourier (fun x : ℝ ↦ (nonlocalInteriorHat y j x : ℂ)) ξ,
      bochnerFourier (fun x : ℝ ↦ (nonlocalInteriorHat y k x : ℂ)) ξ⟫_ℂ
  have hconj : starRingEnd ℂ (∫ ξ : ℝ, F ξ) = ∫ ξ : ℝ, F ξ := by
    rw [← integral_conj, ← MeasureTheory.integral_neg_eq_self F volume]
    refine integral_congr_ae ((by rw [ae_iff]; simp : ∀ᵐ ξ ∂(volume : Measure ℝ), ξ ≠ 0).mono
      fun ξ hξ ↦ ?_)
    dsimp only [F]
    rw [bochnerFourier_nonlocalInteriorHat_neg hy j hξ,
      bochnerFourier_nonlocalInteriorHat_neg hy k hξ, abs_neg, map_mul, Complex.conj_ofReal,
      RCLike.inner_apply, RCLike.inner_apply, map_mul, RingHomCompTriple.comp_apply,
      RingHom.id_apply, mul_comm (starRingEnd ℂ _)]
  rw [← Complex.conj_eq_iff_re.mp hconj,
    re_fourier_fracStiffness_eq_infStiffnessMatrix hy hα₀ hα₂ j k]

/-- Conjugate-product Fourier frequency representation
`∫_ℝ |ξ|^α 𝓕[φ_j](ξ) conj(𝓕[φ_k](ξ)) dξ = (S_∞)_{jk}` for `0 < α < 2` and `StrictMono y`. -/
theorem fourier_fracStiffness_mul_conj_eq_infStiffnessMatrix {N : ℕ} {y : Fin (N + 2) → ℝ}
    (hy : StrictMono y) {α : ℝ} (hα₀ : 0 < α) (hα₂ : α < 2) (j k : Fin N) :
    (∫ ξ : ℝ, ((|ξ| ^ α : ℝ) : ℂ) *
        (bochnerFourier (fun x : ℝ ↦ (nonlocalInteriorHat y j x : ℂ)) ξ *
          starRingEnd ℂ (bochnerFourier (fun x : ℝ ↦ (nonlocalInteriorHat y k x : ℂ)) ξ))) =
      (infStiffnessMatrix y α j k : ℂ) := by
  have heq : (fun ξ : ℝ ↦ ((|ξ| ^ α : ℝ) : ℂ) *
      (bochnerFourier (fun x : ℝ ↦ (nonlocalInteriorHat y j x : ℂ)) ξ *
        starRingEnd ℂ (bochnerFourier (fun x : ℝ ↦ (nonlocalInteriorHat y k x : ℂ)) ξ))) =
      fun ξ : ℝ ↦ ((|ξ| ^ α : ℝ) : ℂ) *
        ⟪bochnerFourier (fun x : ℝ ↦ (nonlocalInteriorHat y k x : ℂ)) ξ,
          bochnerFourier (fun x : ℝ ↦ (nonlocalInteriorHat y j x : ℂ)) ξ⟫_ℂ :=
    funext fun ξ ↦ by rw [RCLike.inner_apply]
  rw [heq, fourier_fracStiffness_eq_infStiffnessMatrix hy hα₀ hα₂ k j,
    (isSymm_infStiffnessMatrix y α).apply k j]

end FractionalLimitConvergence

/-! ### 3. Small-Horizon Expansion and Local Limit `δ → 0⁺` (`Corollary 2.1`, `Remark 2.1`) -/
section LocalLimit

/-- Classical `P¹₀` local Dirichlet stiffness matrix `S₀`. -/
def localStiffnessMatrix {N : ℕ} (y : Fin (N + 2) → ℝ) : Matrix (Fin N) (Fin N) ℝ :=
  Matrix.of fun j k ↦ FiniteElement.p1StiffnessMatrix y j.succ.castSucc k.succ.castSucc
@[simp, grind =] theorem localStiffnessMatrix_apply {N : ℕ} (y : Fin (N + 2) → ℝ) (j k : Fin N) :
    localStiffnessMatrix y j k =
      FiniteElement.p1StiffnessMatrix y j.succ.castSucc k.succ.castSucc := rfl

/-- Symmetry of `localStiffnessMatrix y`. -/
theorem isSymm_localStiffnessMatrix {N : ℕ} (y : Fin (N + 2) → ℝ) :
    (localStiffnessMatrix y).IsSymm := by ext j k; simp [mul_comm]

/-- Explicit tridiagonal representation of `localStiffnessMatrix y`. -/
theorem localStiffnessMatrix_eq_tridiag {N : ℕ} {y : Fin (N + 2) → ℝ} (hy : StrictMono y)
    (j k : Fin N) : localStiffnessMatrix y j k =
      if j = k then (meshStep y j.castSucc)⁻¹ + (meshStep y j.succ)⁻¹
      else if j.val + 1 = k.val then -(meshStep y j.succ)⁻¹
      else if k.val + 1 = j.val then -(meshStep y j.castSucc)⁻¹ else 0 := by
  rw [localStiffnessMatrix_apply, FiniteElement.p1StiffnessMatrix_eq_sum_elem hy]
  have hstep (e : Fin (N + 1)) : ∑ r : Fin 2, ∑ s : Fin 2,
      (if FiniteElement.p1LocalToGlobal e r = j.succ.castSucc ∧
          FiniteElement.p1LocalToGlobal e s = k.succ.castSucc then
        FiniteElement.elementP1StiffnessMatrix (y e.castSucc) (y e.succ) r s else 0) =
      (if e = j.succ ∧ e.castSucc = k.succ.castSucc then (meshStep y e)⁻¹ else 0) +
      (if e = j.succ ∧ e.succ = k.succ.castSucc then -(meshStep y e)⁻¹ else 0) +
      (if e = j.castSucc ∧ e.castSucc = k.succ.castSucc then -(meshStep y e)⁻¹ else 0) +
      (if e = j.castSucc ∧ e.succ = k.succ.castSucc then (meshStep y e)⁻¹ else 0) := by
    rw [Fin.sum_univ_two, Fin.sum_univ_two, Fin.sum_univ_two,
      FiniteElement.elementP1StiffnessMatrix_eq (hy e.castSucc_lt_succ).ne, meshStep_apply]
    simp only [FiniteElement.p1LocalToGlobal_zero, FiniteElement.p1LocalToGlobal_one,
      Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one, Fin.castSucc_inj,
      show e.succ = j.succ.castSucc ↔ e = j.castSucc by simp [Fin.ext_iff]]; ring
  have hc (e₀ : Fin (N + 1)) (P : Fin (N + 1) → Prop) [DecidablePred P] (v : Fin (N + 1) → ℝ) :
      (∑ e : Fin (N + 1), if e = e₀ ∧ P e then v e else 0) = if P e₀ then v e₀ else 0 := by
    rw [Finset.sum_eq_single e₀ (fun e _ he ↦ ite_eq_right fun h ↦ he h.1)
      (fun h ↦ absurd (Finset.mem_univ _) h)]; by_cases hP : P e₀ <;> simp [hP]
  simp_rw [hstep, Finset.sum_add_distrib]; rw [hc j.succ, hc j.succ, hc j.castSucc, hc j.castSucc]
  simp only [show j.succ.castSucc = k.succ.castSucc ↔ j = k by simp [Fin.ext_iff],
    show j.succ.succ = k.succ.castSucc ↔ j.val + 1 = k.val by simp [Fin.ext_iff],
    show j.castSucc.castSucc = k.succ.castSucc ↔ k.val + 1 = j.val by simp [Fin.ext_iff]; omega,
    show j.castSucc.succ = k.succ.castSucc ↔ j = k by simp [Fin.ext_iff]]
  by_cases hj : j = k
  · subst hj; simp; ring
  · have : j.val ≠ k.val := fun h ↦ hj (Fin.ext h)
    by_cases h1 : j.val + 1 = k.val
    · simp [hj, h1, show k.val + 1 ≠ j.val by omega]
    · by_cases h2 : k.val + 1 = j.val <;> simp [hj, h1, h2]

/-- Small-horizon correction factor `c_α = (2 - α) / (6 * (3 - α))`. -/
def smallHorizonC (α : ℝ) : ℝ := (2 - α) / (6 * (3 - α))
theorem smallHorizonC_def (α : ℝ) : smallHorizonC α = (2 - α) / (6 * (3 - α)) := rfl
@[simp, grind =] theorem smallHorizonC_apply (α : ℝ) :
    smallHorizonC α = (2 - α) / (6 * (3 - α)) := rfl

/-- Boundary jump correction matrix `h_1^{-2} e_1 e_1^⊤ + h_{N+1}^{-2} e_N e_N^⊤`. -/
def boundaryJumpCorrection {N : ℕ} (y : Fin (N + 2) → ℝ) : Matrix (Fin N) (Fin N) ℝ :=
  Matrix.of fun j k ↦ (if j.val = 0 ∧ k.val = 0 then (meshStep y 0)⁻¹ ^ 2 else 0) +
    (if j.val + 1 = N ∧ k.val + 1 = N then (meshStep y (Fin.last N))⁻¹ ^ 2 else 0)
@[simp, grind =] theorem boundaryJumpCorrection_apply {N : ℕ} (y : Fin (N + 2) → ℝ)
    (j k : Fin N) : boundaryJumpCorrection y j k =
      (if j.val = 0 ∧ k.val = 0 then (meshStep y 0)⁻¹ ^ 2 else 0) +
      (if j.val + 1 = N ∧ k.val + 1 = N then (meshStep y (Fin.last N))⁻¹ ^ 2 else 0) := rfl

/-- Symmetry of `boundaryJumpCorrection y`. -/
theorem isSymm_boundaryJumpCorrection {N : ℕ} (y : Fin (N + 2) → ℝ) :
    (boundaryJumpCorrection y).IsSymm := by
  ext j k; simp only [Matrix.transpose_apply, boundaryJumpCorrection_apply, and_comm]

private lemma sum_secondDiffStencil_mul_abs_sub_eq {N : ℕ} {y : Fin (N + 2) → ℝ} (hy : StrictMono y)
    (j k : Fin N) : -(1 / 2 : ℝ) * ∑ r : Fin 3, ∑ p : Fin 3, secondDiffStencil y j r *
      secondDiffStencil y k p * nodeDistMatrix y j k r p = localStiffnessMatrix y j k := by
  wlog hle_jk : j.val ≤ k.val
  · rw [show ∑ r : Fin 3, ∑ p : Fin 3, secondDiffStencil y j r * secondDiffStencil y k p *
        nodeDistMatrix y j k r p = ∑ r : Fin 3, ∑ p : Fin 3, secondDiffStencil y k r *
        secondDiffStencil y j p * nodeDistMatrix y k j r p from Finset.sum_comm.trans
      (Finset.sum_congr rfl fun p _ ↦ Finset.sum_congr rfl fun r _ ↦ by
        rw [nodeDistMatrix_apply, nodeDistMatrix_apply, nodeDist_comm]; ring),
      this hy k j (by omega)]
    exact congrFun (congrFun (isSymm_localStiffnessMatrix y).eq j) k
  have habs (u v : ℝ) : |u - v| = (v - u) + 2 * max (u - v) 0 := by
    rcases le_total u v with h | h <;> [rw [abs_of_nonpos (sub_nonpos.mpr h),
      max_eq_right (sub_nonpos.mpr h)]; rw [abs_of_nonneg (sub_nonneg.mpr h),
      max_eq_left (sub_nonneg.mpr h)]] <;> ring
  have hsub0 : ∑ r : Fin 3, ∑ p : Fin 3, secondDiffStencil y j r * secondDiffStencil y k p *
      (y (hatStencilNode k p) - y (hatStencilNode j r)) = 0 := by
    simp_rw [fun r p ↦ show secondDiffStencil y j r * secondDiffStencil y k p *
        (y (hatStencilNode k p) - y (hatStencilNode j r)) = secondDiffStencil y j r *
        (secondDiffStencil y k p * y (hatStencilNode k p)) - (secondDiffStencil y j r *
        y (hatStencilNode j r)) * secondDiffStencil y k p from by ring, Finset.sum_sub_distrib,
      ← Finset.mul_sum, ← Finset.sum_mul, sum_secondDiffStencil_eq_zero,
      sum_secondDiffStencil_mul_node_eq_zero hy]; ring
  rw [show -(1 / 2 : ℝ) * ∑ r : Fin 3, ∑ p : Fin 3, secondDiffStencil y j r *
      secondDiffStencil y k p * nodeDistMatrix y j k r p = -(∑ r : Fin 3, ∑ p : Fin 3,
      secondDiffStencil y j r * secondDiffStencil y k p *
        max (y (hatStencilNode j r) - y (hatStencilNode k p)) 0) from by
    simp_rw [nodeDistMatrix_apply, nodeDist_apply, habs, mul_add, Finset.sum_add_distrib, hsub0,
      zero_add, mul_left_comm _ (2 : ℝ), ← Finset.mul_sum]; ring,
    localStiffnessMatrix_eq_tridiag hy]
  have h01 : y j.castSucc.castSucc < y j.succ.castSucc :=
    hy (Fin.castSucc_lt_castSucc_iff.mpr Fin.castSucc_lt_succ)
  have h12 : y j.succ.castSucc < y j.succ.succ := hy j.succ.castSucc_lt_succ
  have hmr {u v : Fin (N + 2)} (h : y u ≤ y v) : max (y u - y v) 0 = 0 :=
    max_eq_right (sub_nonpos.mpr h)
  have hml {u v : Fin (N + 2)} (h : y v ≤ y u) : max (y u - y v) 0 = y u - y v :=
    max_eq_left (sub_nonneg.mpr h)
  by_cases hjk : j = k
  · subst hjk; simp only [ite_true, Fin.sum_univ_three, hatStencilNode_zero, hatStencilNode_one,
      hatStencilNode_two, sub_self, max_self, hmr h01.le, hmr h12.le, hmr (h01.trans h12).le,
      hml h01.le, hml h12.le, hml (h01.trans h12).le, secondDiffStencil_zero, secondDiffStencil_one,
      secondDiffStencil_two, meshStep_apply, Fin.succ_castSucc]
    field_simp [(sub_pos.mpr h01).ne', (sub_pos.mpr h12).ne']; ring
  · by_cases hjk1 : j.val + 1 = k.val
    · have hk0 : k.castSucc.castSucc = j.succ.castSucc := Fin.ext (by simp; omega)
      have hk1 : k.succ.castSucc = j.succ.succ := Fin.ext (by simp; omega)
      have h23 : y j.succ.succ < y k.succ.succ := hk1 ▸ hy k.succ.castSucc_lt_succ
      simp only [ite_eq_right hjk, ite_eq_left hjk1, Fin.sum_univ_three, hatStencilNode_zero,
        hatStencilNode_one, hatStencilNode_two, hk0, hk1, sub_self, max_self, hmr h01.le,
        hmr h12.le, hmr h23.le, hmr (h01.trans h12).le, hmr (h12.trans h23).le,
        hmr ((h01.trans h12).trans h23).le, hml h12.le, secondDiffStencil_two,
        secondDiffStencil_zero, meshStep_apply, Fin.succ_castSucc]
      field_simp [(sub_pos.mpr h12).ne']; ring
    · have : j.val ≠ k.val := fun h ↦ hjk (Fin.ext h)
      simp only [ite_eq_right hjk, ite_eq_right hjk1, ite_eq_right (by omega : k.val + 1 ≠ j.val)]
      rw [Finset.sum_eq_zero fun r _ ↦ Finset.sum_eq_zero fun p _ ↦ mul_eq_zero.mpr (Or.inr (hmr
        (hy.monotone (Fin.le_iff_val_le_val.mpr (by fin_cases r <;> fin_cases p <;> simp <;>
          omega))))), neg_zero]

private lemma sum_secondDiffStencil_overlap_eq {N : ℕ} {y : Fin (N + 2) → ℝ} (hy : StrictMono y)
    (j k : Fin N) : (∑ r : Fin 3, ∑ p : Fin 3, if hatStencilNode j r = hatStencilNode k p then
        secondDiffStencil y j r * secondDiffStencil y k p else 0) =
      (localStiffnessMatrix y ^ 2 + boundaryJumpCorrection y) j k := by
  let coeff (m : Fin N) (i : Fin (N + 2)) : ℝ :=
    ∑ r : Fin 3, if hatStencilNode m r = i then secondDiffStencil y m r else 0
  have h_re : (∑ r : Fin 3, ∑ p : Fin 3, if hatStencilNode j r = hatStencilNode k p then
        secondDiffStencil y j r * secondDiffStencil y k p else 0) =
      ∑ i : Fin (N + 2), coeff j i * coeff k i := by
    simp_rw [coeff, Finset.sum_mul, Finset.mul_sum]
    rw [Finset.sum_comm (s := (Finset.univ : Finset (Fin (N + 2))))]
    refine Finset.sum_congr rfl fun r _ ↦ ?_
    rw [Finset.sum_comm (s := (Finset.univ : Finset (Fin (N + 2)))), Finset.sum_congr rfl]
    intro p _; rw [Finset.sum_eq_single (hatStencilNode j r) (fun i _ hi ↦ by simp [hi.symm])
      (fun hm ↦ absurd (Finset.mem_univ _) hm)]
    by_cases h : hatStencilNode j r = hatStencilNode k p <;> simp [h, eq_comm]
  have hint (l m : Fin N) : coeff l m.succ.castSucc = -localStiffnessMatrix y l m := by
    dsimp only [coeff]; rw [Fin.sum_univ_three, localStiffnessMatrix_eq_tridiag hy l m]
    simp only [hatStencilNode_zero, hatStencilNode_one, hatStencilNode_two,
      show l.castSucc.castSucc = m.succ.castSucc ↔ m.val + 1 = l.val by simp [Fin.ext_iff]; omega,
      show l.succ.castSucc = m.succ.castSucc ↔ l = m by simp [Fin.ext_iff],
      show l.succ.succ = m.succ.castSucc ↔ l.val + 1 = m.val by simp [Fin.ext_iff],
      secondDiffStencil_zero, secondDiffStencil_one, secondDiffStencil_two]
    by_cases hlm : l = m
    · subst hlm; simp
    · by_cases ha : l.val + 1 = m.val
      · simp [hlm, ha, show m.val + 1 ≠ l.val by omega]
      · by_cases hb : m.val + 1 = l.val <;> simp [hlm, ha, hb]
  have hz (m : Fin N) : coeff m 0 = if m.val = 0 then (meshStep y 0)⁻¹ else 0 := by
    dsimp only [coeff]; rw [Fin.sum_univ_three]; simp only [hatStencilNode_zero,
      hatStencilNode_one, hatStencilNode_two, show m.castSucc.castSucc = 0 ↔ m.val = 0 by
        simp [Fin.ext_iff], show m.succ.castSucc ≠ 0 by simp [Fin.ext_iff],
      show m.succ.succ ≠ 0 by simp [Fin.ext_iff], ite_false, add_zero, secondDiffStencil_zero]
    split_ifs with hm <;> [rw [show m.castSucc = (0 : Fin (N + 1)) from Fin.ext hm]; rfl]
  have hl (m : Fin N) : coeff m (Fin.last (N + 1)) =
      if m.val + 1 = N then (meshStep y (Fin.last N))⁻¹ else 0 := by
    dsimp only [coeff]; rw [Fin.sum_univ_three]
    simp only [hatStencilNode_zero, hatStencilNode_one, hatStencilNode_two,
      show m.castSucc.castSucc ≠ Fin.last (N + 1) by simp [Fin.ext_iff]; omega,
      show m.succ.castSucc ≠ Fin.last (N + 1) by simp [Fin.ext_iff]; omega,
      show m.succ.succ = Fin.last (N + 1) ↔ m.val + 1 = N by simp [Fin.ext_iff],
      ite_false, zero_add, secondDiffStencil_two]
    split_ifs with hm <;> [rw [show m.succ = Fin.last N from Fin.ext (by simp [hm])]; rfl]
  rw [h_re, Fin.sum_univ_succ, Fin.sum_univ_castSucc]
  simp only [Fin.succ_castSucc, hint, hz, hl, Fin.succ_last]
  have hsq : ∑ m : Fin N, (-localStiffnessMatrix y j m) * (-localStiffnessMatrix y k m) =
      (localStiffnessMatrix y ^ 2) j k := by
    rw [pow_two, Matrix.mul_apply]; exact Finset.sum_congr rfl fun m _ ↦ by
      rw [neg_mul_neg, show localStiffnessMatrix y k m = localStiffnessMatrix y m k from
        congrFun (congrFun (isSymm_localStiffnessMatrix y).eq m) k]
  have hmul (P Q : Prop) [Decidable P] [Decidable Q] (a : ℝ) :
      (if P then a else 0) * (if Q then a else 0) = if P ∧ Q then a ^ 2 else 0 := by
    by_cases hP : P <;> by_cases hQ : Q <;> simp [hP, hQ, sq]
  rw [Matrix.add_apply, ← hsq, boundaryJumpCorrection_apply, ← hmul, ← hmul]; ring

/-- Small-horizon polynomial identity (`0 ≤ s ≤ meshMinStep y`, `StrictMono y`):
`I_{jk}(s) = (S₀)_{jk} s^2 - (1 / 6) (S₀^2 + B)_{jk} s^3` (repaired `\label{Ijks1}`). -/
theorem nonuniformIEntry_of_le_meshMinStep {N : ℕ} {y : Fin (N + 2) → ℝ} (hy : StrictMono y)
    (j k : Fin N) {s : ℝ} (hs₀ : 0 ≤ s) (hs : s ≤ meshMinStep y) :
    nonuniformIEntry y j k s = localStiffnessMatrix y j k * s ^ 2 -
      (1 / 6 : ℝ) * (localStiffnessMatrix y ^ 2 + boundaryJumpCorrection y) j k * s ^ 3 := by
  have hmin : ∀ {i₁ i₂ : Fin (N + 2)}, i₁ < i₂ → meshMinStep y ≤ y i₂ - y i₁ := fun {i₁ i₂} h ↦ by
    let e : Fin (N + 1) := ⟨i₁.val, by have := Fin.lt_def.mp h; omega⟩
    refine (meshMinStep_le y e).trans ?_; rw [meshStep_apply]
    exact sub_le_sub_right (hy.monotone (Fin.le_iff_val_le_val.mpr
      (by have := Fin.lt_def.mp h; simp [e]; omega))) _
  have ht (r p : Fin 3) : secondDiffStencil y j r * cubicStencilKernel (nodeDistMatrix y j k r p)
      s * secondDiffStencil y k p = -(1 / 2 : ℝ) * (secondDiffStencil y j r *
      secondDiffStencil y k p * nodeDistMatrix y j k r p) * s ^ 2 - (1 / 6 : ℝ) * (if
      hatStencilNode j r = hatStencilNode k p then secondDiffStencil y j r *
      secondDiffStencil y k p else 0) * s ^ 3 := by
    by_cases h : hatStencilNode j r = hatStencilNode k p
    · rw [ite_eq_left h, nodeDistMatrix_apply, nodeDist_apply, h, sub_self, abs_zero,
        cubicStencilKernel_of_ge le_rfl hs₀]; ring
    · have hle : meshMinStep y ≤ nodeDistMatrix y j k r p := by
        rw [nodeDistMatrix_apply, nodeDist_apply]
        rcases lt_or_gt_of_ne h with hlt | hgt
        · rw [abs_of_neg (sub_neg.mpr (hy hlt)), neg_sub]; exact hmin hlt
        · rw [abs_of_pos (sub_pos.mpr (hy hgt))]; exact hmin hgt
      rw [ite_eq_right h, cubicStencilKernel_of_le (z := nodeDistMatrix y j k r p) hs₀
        (hs.trans hle)]; ring
  rw [nonuniformIEntry_eq_sum]; simp_rw [ht, Finset.sum_sub_distrib, ← Finset.sum_mul,
    ← Finset.mul_sum, sum_secondDiffStencil_mul_abs_sub_eq hy j k,
    sum_secondDiffStencil_overlap_eq hy j k]

/-- Explicit 5-diagonal entry formula for `nonuniformIEntry y j k s` (`0 ≤ s ≤ meshMinStep y`,
`StrictMono y`, repaired `\label{Ijks1}` with factor `1 / 12`). -/
theorem nonuniformIEntry_fiveDiag_of_le_meshMinStep {N : ℕ} {y : Fin (N + 2) → ℝ}
    (hy : StrictMono y) (j k : Fin N) {s : ℝ} (hs₀ : 0 ≤ s) (hs : s ≤ meshMinStep y) :
    nonuniformIEntry y j k s =
      if j = k then ((meshStep y j.castSucc)⁻¹ + (meshStep y j.succ)⁻¹) * s ^ 2 - (1 / 6 : ℝ) *
        ((meshStep y j.castSucc)⁻¹ ^ 2 + ((meshStep y j.castSucc)⁻¹ + (meshStep y j.succ)⁻¹) ^ 2 +
          (meshStep y j.succ)⁻¹ ^ 2) * s ^ 3
      else if j.val + 1 = k.val then -(meshStep y j.succ)⁻¹ * s ^ 2 + (1 / 6 : ℝ) *
        (meshStep y j.succ)⁻¹ * ((meshStep y j.castSucc)⁻¹ + 2 * (meshStep y j.succ)⁻¹ +
          (meshStep y k.succ)⁻¹) * s ^ 3
      else if k.val + 1 = j.val then -(meshStep y j.castSucc)⁻¹ * s ^ 2 + (1 / 6 : ℝ) *
        (meshStep y j.castSucc)⁻¹ * ((meshStep y k.castSucc)⁻¹ + 2 * (meshStep y j.castSucc)⁻¹ +
          (meshStep y j.succ)⁻¹) * s ^ 3
      else if j.val + 2 = k.val then
        -(1 / 6 : ℝ) * (meshStep y j.succ)⁻¹ * (meshStep y k.castSucc)⁻¹ * s ^ 3
      else if k.val + 2 = j.val then
        -(1 / 6 : ℝ) * (meshStep y k.succ)⁻¹ * (meshStep y j.castSucc)⁻¹ * s ^ 3
      else 0 := by
  wlog hle : j.val ≤ k.val
  · rw [nonuniformIEntry_comm, this hy k j hs₀ hs (by omega)]
    have hkj : k ≠ j := fun h ↦ by subst h; omega
    by_cases hkj1 : k.val + 1 = j.val
    · simp only [ite_eq_right hkj, ite_eq_right hkj.symm, ite_eq_left hkj1, ite_eq_right
        (by omega : j.val + 1 ≠ k.val), show k.succ = j.castSucc from Fin.ext (by simp; omega)]
    · by_cases hkj2 : k.val + 2 = j.val <;> simp only [ite_eq_right hkj, ite_eq_right hkj.symm,
        ite_eq_right hkj1, ite_eq_right (by omega : j.val + 1 ≠ k.val), ite_eq_right
        (by omega : j.val + 2 ≠ k.val), ite_eq_left, ite_eq_right, hkj2, not_false_eq_true]
  have hiff (r p : Fin 3) : hatStencilNode j r = hatStencilNode k p ↔ j.val + r.val = k.val + p.val
      := by fin_cases r <;> fin_cases p <;> simp [Fin.ext_iff]
  rw [nonuniformIEntry_of_le_meshMinStep hy j k hs₀ hs, localStiffnessMatrix_eq_tridiag hy j k,
    ← sum_secondDiffStencil_overlap_eq hy j k]; simp_rw [hiff]
  by_cases h0 : j = k
  · subst h0; simp only [ite_true, Nat.add_left_cancel_iff, Fin.sum_univ_three, Fin.isValue,
      Fin.val_zero, Fin.val_one, Fin.val_two, zero_ne_one, OfNat.zero_ne_ofNat, one_ne_zero,
      Nat.reduceEqDiff, ite_false, add_zero, zero_add, secondDiffStencil_zero,
      secondDiffStencil_one, secondDiffStencil_two]; ring
  · have hjkv : j.val ≠ k.val := fun h ↦ h0 (Fin.ext h)
    by_cases h1 : j.val + 1 = k.val
    · have hk_cs : k.castSucc = j.succ := Fin.ext (by simp; omega)
      simp only [ite_eq_right h0, ite_eq_left h1, hk_cs]
      simp_rw [← h1, Fin.sum_univ_three, Fin.val_zero, Fin.val_one, Fin.val_two, add_assoc]
      simp only [Nat.reduceAdd, Nat.add_left_cancel_iff, Nat.reduceEqDiff, ite_true, ite_false,
        add_zero, zero_add, secondDiffStencil_zero, secondDiffStencil_one, secondDiffStencil_two,
        hk_cs, ite_eq_right (by omega : j.val ≠ j.val + 1), ite_eq_right (by omega : j.val ≠
        j.val + 2), ite_eq_right (by omega : j.val ≠ j.val + 3)]; ring
    · have h2 : k.val + 1 ≠ j.val := by omega
      by_cases h3 : j.val + 2 = k.val
      · simp only [ite_eq_right h0, ite_eq_right h1, ite_eq_right h2, ite_eq_left h3]
        simp_rw [← h3, Fin.sum_univ_three, Fin.val_zero, Fin.val_one, Fin.val_two, add_assoc]
        simp only [Nat.reduceAdd, Nat.add_left_cancel_iff, Nat.reduceEqDiff, ite_true, ite_false,
          add_zero, zero_add, secondDiffStencil_zero, secondDiffStencil_two, ite_eq_right
          (by omega : j.val ≠ j.val + 2), ite_eq_right (by omega : j.val ≠ j.val + 3),
          ite_eq_right (by omega : j.val ≠ j.val + 4)]; ring
      · have hne (r p : Fin 3) : j.val + r.val ≠ k.val + p.val := by have := r.isLt; omega
        simp only [ite_eq_right h0, ite_eq_right h1, ite_eq_right h2, ite_eq_right h3,
          ite_eq_right (by omega : k.val + 2 ≠ j.val), hne, ite_false, Finset.sum_const_zero,
          mul_zero, zero_mul, sub_zero]

/-- Off-pentadiagonal vanishing `nonuniformIEntry y j k s = 0` when `0 ≤ s ≤ meshMinStep y` and
`2 < Int.natAbs ((j : ℤ) - (k : ℤ))`. -/
theorem nonuniformIEntry_eq_zero_of_two_lt_dist {N : ℕ} {y : Fin (N + 2) → ℝ} (hy : StrictMono y)
    {j k : Fin N} (hdist : 2 < Int.natAbs ((j : ℤ) - (k : ℤ))) {s : ℝ} (hs₀ : 0 ≤ s)
    (hs : s ≤ meshMinStep y) : nonuniformIEntry y j k s = 0 := by
  rw [nonuniformIEntry_fiveDiag_of_le_meshMinStep hy j k hs₀ hs]
  have h0 : j ≠ k := fun h ↦ by subst h; simp at hdist
  simp only [ite_eq_right h0, ite_eq_right (by omega : j.val + 1 ≠ k.val), ite_eq_right
    (by omega : k.val + 1 ≠ j.val), ite_eq_right (by omega : j.val + 2 ≠ k.val),
    ite_eq_right (by omega : k.val + 2 ≠ j.val)]

private lemma cube_mul_smallHorizonFracKernel {δ α : ℝ} (hδ : 0 < δ) (hα : α < 2) :
    IntervalIntegrable (fun s : ℝ ↦ s ^ 3 * smallHorizonFracKernel δ α s) volume 0 δ ∧
      ∫ s in (0 : ℝ)..δ, s ^ 3 * smallHorizonFracKernel δ α s = ((2 - α) / (3 - α)) * δ := by
  have hc (s : ℝ) (hs : s ∈ uIoc 0 δ) : s ^ 3 * smallHorizonFracKernel δ α s =
      ((2 - α) / δ ^ (2 - α)) * s ^ (2 - α) := by
    rw [uIoc_of_le hδ.le] at hs; rw [smallHorizonFracKernel_apply, show (s ^ 3 : ℝ) = s ^ (3 : ℝ)
      from (Real.rpow_natCast s 3).symm, show (2 - α : ℝ) = (3 : ℝ) - (1 + α) by ring,
      Real.rpow_sub hs.1]; ring
  refine ⟨((intervalIntegral.intervalIntegrable_rpow' (by linarith : (-1 : ℝ) < 2 - α)).const_mul
    ((2 - α) / δ ^ (2 - α))).congr_ae (ae_restrict_of_forall_mem measurableSet_uIoc fun s hs ↦
      (hc s hs).symm), ?_⟩
  rw [intervalIntegral.integral_congr_ae (.of_forall hc), intervalIntegral.integral_const_mul,
    integral_rpow (Or.inl (by linarith : (-1 : ℝ) < 2 - α)), show 2 - α + 1 = 3 - α by ring,
    Real.zero_rpow (by linarith : 3 - α ≠ 0), sub_zero, show (3 - α : ℝ) = (2 - α) + 1 by ring,
    Real.rpow_add hδ, Real.rpow_one]
  field_simp [(Real.rpow_pos_of_pos hδ _).ne', show (2 - α) + 1 ≠ 0 by linarith]

/-- Full-line small-horizon closed form
`nonlocalStiffnessℝ δ (smallHorizonFracKernel δ α) y = S₀ - (c_α * δ) • (S₀^2 + B)` for
`StrictMono y`, `0 < δ ≤ meshMinStep y`, and `α < 2` (repaired `\label{limting0}`).
-/
theorem nonlocalStiffnessℝ_smallHorizonFracKernel {N : ℕ} {y : Fin (N + 2) → ℝ}
    (hy : StrictMono y) {δ α : ℝ} (hδ₀ : 0 < δ) (hδ : δ ≤ meshMinStep y) (hα : α < 2) :
    nonlocalStiffnessℝ δ (smallHorizonFracKernel δ α) y = localStiffnessMatrix y -
      (smallHorizonC α * δ) • (localStiffnessMatrix y ^ 2 + boundaryJumpCorrection y) := by
  have hρ_int := intervalIntegrable_sq_mul_smallHorizonFracKernel hδ₀ hα
  have ⟨hρ_int3, h3⟩ := cube_mul_smallHorizonFracKernel hδ₀ hα
  rw [nonlocalStiffnessℝ_eq_fourierStiffnessMatrix hδ₀.le hρ_int hy]; ext j k
  rw [fourierStiffnessMatrix_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul,
    intervalIntegral.integral_congr (g := fun s ↦ localStiffnessMatrix y j k *
      (s ^ 2 * smallHorizonFracKernel δ α s) - (1 / 6 : ℝ) * (localStiffnessMatrix y ^ 2 +
      boundaryJumpCorrection y) j k * (s ^ 3 * smallHorizonFracKernel δ α s)) fun s hs ↦ by
        rw [uIcc_of_le hδ₀.le] at hs
        rw [nonuniformIEntry_of_le_meshMinStep hy j k hs.1 (hs.2.trans hδ)]; ring,
    intervalIntegral.integral_sub (hρ_int.const_mul _) (hρ_int3.const_mul _),
    intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul,
    integral_sq_mul_smallHorizonFracKernel hδ₀ hα, h3, smallHorizonC_apply]
  field_simp [(by linarith : 3 - α ≠ 0)]

private lemma nonlocalStiffnessℝ_sub_nonlocalStiffnessΩ_of_le_meshMinStep {N : ℕ} {a b δ : ℝ}
    {y : Fin (N + 2) → ℝ} (hy : Order.IsStrictIntervalSubdivision y a b) (hδ₀ : 0 < δ)
    (hδ : δ ≤ meshMinStep y) {ρ : ℝ → ℝ}
    (hρ_int : IntervalIntegrable (fun s ↦ s ^ 2 * ρ s) volume 0 δ) :
    nonlocalStiffnessℝ δ ρ y - nonlocalStiffnessΩ a b δ ρ y =
      ((1 / 6 : ℝ) * ∫ s in (0 : ℝ)..δ, s ^ 3 * ρ s) • boundaryJumpCorrection y := by
  have hρ_int3 : IntervalIntegrable (fun s ↦ s ^ 3 * ρ s) volume 0 δ := by
    rw [intervalIntegrable_iff_integrableOn_Ioc_of_le hδ₀.le] at hρ_int ⊢
    refine Integrable.mono' (hρ_int.norm.const_mul δ) (((continuous_id.aestronglyMeasurable
      ).restrict.mul hρ_int.aestronglyMeasurable).congr (.of_forall fun s ↦ by dsimp; ring)) ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioc] with s hs
    rw [Real.norm_eq_abs, show s ^ 3 * ρ s = s * (s ^ 2 * ρ s) by ring, abs_mul, abs_of_pos hs.1]
    exact mul_le_mul_of_nonneg_right hs.2 (abs_nonneg _)
  ext j k; have hN : NeZero N := ⟨Nat.ne_zero_of_lt j.isLt⟩
  have hab : a < b := hy.lt_of_pos (Nat.succ_pos N)
  rw [Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul, nonlocalStiffnessℝ_apply,
    nonlocalStiffnessΩ_apply, nonlocalBilinℝ_apply, nonlocalBilinΩ_apply,
    boundaryJumpCorrection_apply]
  let F (x s : ℝ) := (nonlocalInteriorHat y j (x + s) - nonlocalInteriorHat y j x) *
    (nonlocalInteriorHat y k (x + s) - nonlocalInteriorHat y k x) * ρ |s|
  let G (x : ℝ) := ∫ s in (-δ)..δ, F x s
  have hzero := nonlocalInteriorHat_eq_zero_of_notMem_domain hy
  have hF_zero (x s : ℝ) (hx : x ∉ Ioo a b) (hxs : x + s ∉ Ioo a b) : F x s = 0 := by
    dsimp only [F]; rw [hzero j hx, hzero k hx, hzero j hxs, hzero k hxs]; ring
  have hG_int : Integrable G volume := by
    simpa only [G, intervalIntegral.integral_of_le (by linarith : -δ ≤ δ)] using
      (integrable_nonlocalBilin_shift_univ hδ₀.le (hasCompactSupport_nonlocalInteriorHat
        hy.strictMono j) (nonlocalInteriorHat_lipschitzWith hy.strictMono j)
        (hasCompactSupport_nonlocalInteriorHat hy.strictMono k)
        (nonlocalInteriorHat_lipschitzWith hy.strictMono k) hρ_int).integral_prod_left
  have hG_split : (∫ x : ℝ, G x) - ∫ x in a..b, G x =
      (∫ x in (a - δ)..a, G x) + ∫ x in b..(b + δ), G x := by
    have hout (x : ℝ) (hx : x ∉ Ioc (a - δ) (b + δ)) : G x = 0 :=
      (intervalIntegral.integral_congr fun s hs ↦ by
        rw [uIcc_of_le (by linarith : -δ ≤ δ)] at hs
        refine hF_zero x s (fun h ↦ hx ⟨by linarith [h.1], by linarith [h.2]⟩) fun h ↦ by
          simp only [mem_Ioc, not_and_or, not_lt, not_le] at hx
          rcases hx with hle | hgt <;> [linarith [h.1, hs.2]; linarith [h.2, hs.1]]).trans
        intervalIntegral.integral_zero
    rw [← setIntegral_eq_integral_of_forall_compl_eq_zero hout, ← intervalIntegral.integral_of_le
      (by linarith : a - δ ≤ b + δ), ← intervalIntegral.integral_add_adjacent_intervals
      (hG_int.intervalIntegrable (b := a)) (hG_int.intervalIntegrable (a := a)),
      ← intervalIntegral.integral_add_adjacent_intervals (hG_int.intervalIntegrable (a := a)
      (b := b)) (hG_int.intervalIntegrable (b := b + δ))]; ring
  have hswap (u v : ℝ) (huv : u ≤ v) : ∫ x in u..v, G x = ∫ s in (-δ)..δ, ∫ x in u..v, F x s := by
    simp_rw [G, intervalIntegral.integral_of_le (by linarith : -δ ≤ δ),
      intervalIntegral.integral_of_le huv]
    have hi := integrable_nonlocalBilin_shift_uIoc (a := u) (b := v) hδ₀.le
      (hasCompactSupport_nonlocalInteriorHat hy.strictMono j) (nonlocalInteriorHat_lipschitzWith
      hy.strictMono j) (hasCompactSupport_nonlocalInteriorHat hy.strictMono k)
      (nonlocalInteriorHat_lipschitzWith hy.strictMono k) hρ_int
    rw [uIoc_of_le huv] at hi; exact integral_integral_swap hi
  have hz_int (u v s : ℝ) (huv : u ≤ v) (h : ∀ x ∈ Icc u v, (x ≤ a ∨ b ≤ x) ∧
      (x + s ≤ a ∨ b ≤ x + s)) : ∫ x in u..v, F x s = 0 :=
    (intervalIntegral.integral_congr fun x hx ↦ let ⟨h1, h2⟩ := h x (uIcc_of_le huv ▸ hx)
      have hm (z : ℝ) (hz : z ≤ a ∨ b ≤ z) : z ∉ Ioo a b :=
        fun m ↦ hz.elim (not_lt_of_ge · m.1) (not_lt_of_ge · m.2)
      hF_zero x s (hm _ h1) (hm _ h2)).trans intervalIntegral.integral_zero
  have hnp (f : ℝ → ℝ) (hL : ∀ s ∈ Ioo (-δ) 0, f s = 0) {c : ℝ}
      (hR : ∀ s ∈ Ioo 0 δ, f s = c * (s ^ 3 * ρ s)) :
      ∫ s in (-δ)..δ, f s = c * ∫ s in (0 : ℝ)..δ, s ^ 3 * ρ s := by
    have hae (u v : ℝ) (huv : u ≤ v) : ∀ᵐ s ∂volume, s ∈ uIoc u v → s ∈ Ioo u v :=
      (by rw [ae_iff]; simp : ∀ᵐ s ∂volume, s ≠ v).mono fun s hs hm ↦
        ⟨(uIoc_of_le huv ▸ hm).1, lt_of_le_of_ne (uIoc_of_le huv ▸ hm).2 hs⟩
    have hiL := (intervalIntegrable_const (c := 0) (a := -δ) (b := 0)).congr_ae
      ((ae_restrict_iff' measurableSet_uIoc).mpr ((hae (-δ) 0 (by linarith)).mono fun s hs hm ↦
        (hL s (hs hm)).symm))
    have hiR := (hρ_int3.const_mul c).congr_ae ((ae_restrict_iff' measurableSet_uIoc).mpr
      ((hae 0 δ hδ₀.le).mono fun s hs hm ↦ (hR s (hs hm)).symm))
    rw [← intervalIntegral.integral_add_adjacent_intervals hiL hiR,
      (intervalIntegral.integral_congr_ae ((hae (-δ) 0 (by linarith)).mono fun s hs hm ↦
        hL s (hs hm))).trans intervalIntegral.integral_zero,
      (intervalIntegral.integral_congr_ae ((hae 0 δ hδ₀.le).mono fun s hs hm ↦
        hR s (hs hm))).trans (intervalIntegral.integral_const_mul c _), zero_add]
  have ha0 : y 0 = a := hy.isIntervalSubdivision.apply_zero
  have hbL : y (Fin.last (N + 1)) = b := hy.isIntervalSubdivision.apply_last
  have hc := continuous_nonlocalInteriorHat hy.strictMono
  have hF_cont (s : ℝ) : Continuous fun x ↦ F x s := ((((hc j).comp
    (continuous_id.add continuous_const)).sub (hc j)).mul (((hc k).comp
    (continuous_id.add continuous_const)).sub (hc k))).mul continuous_const
  have hzero_seg (u v t : ℝ) (P : Fin N → Prop) [DecidablePred P] (huv : u ≤ v)
      (hx : ∀ x ∈ Icc u v, x ∉ Ioo a b) (hzm : ∀ m, ¬ P m → ∀ x ∈ Icc u v,
        nonlocalInteriorHat y m (x + t) = 0) (hjk : ¬ (P j ∧ P k)) : ∫ x in u..v, F x t = 0 :=
    (intervalIntegral.integral_congr fun x hx' ↦ by
      have hx' := uIcc_of_le huv ▸ hx'
      rcases not_and_or.mp hjk with h | h <;>
        (dsimp only [F]; rw [hzero j (hx x hx'), hzero k (hx x hx'), hzm _ h x hx']; ring)).trans
      intervalIntegral.integral_zero
  let cL : ℝ := if j.val = 0 ∧ k.val = 0 then (1 / 3 : ℝ) * (meshStep y 0)⁻¹ ^ 2 else 0
  let cR : ℝ :=
    if j.val + 1 = N ∧ k.val + 1 = N then (1 / 3 : ℝ) * (meshStep y (Fin.last N))⁻¹ ^ 2 else 0
  have h_left : ∫ x in (a - δ)..a, G x = cL * ∫ s in (0 : ℝ)..δ, s ^ 3 * ρ s := by
    rw [hswap (a - δ) a (by linarith)]
    refine hnp _ (fun s hs ↦ hz_int _ _ _ (by linarith) fun x hx ↦
      ⟨Or.inl hx.2, Or.inl (by linarith [hx.2, hs.2])⟩) fun s hs ↦ ?_
    rw [← intervalIntegral.integral_add_adjacent_intervals ((hF_cont s).intervalIntegrable _ _)
      ((hF_cont s).intervalIntegrable (a - s) a), hz_int (a - δ) (a - s) s (by linarith [hs.2])
      fun x hx ↦ ⟨Or.inl (by linarith [hx.2, hs.1]), Or.inl (by linarith [hx.2])⟩, zero_add]
    have hstep : δ ≤ y 1 - a := by simpa [meshStep_apply, Fin.succ_zero_eq_one,
      Fin.castSucc_zero, ha0] using (meshMinStep_le y 0).trans' hδ
    by_cases hjk : j.val = 0 ∧ k.val = 0
    · obtain ⟨hj0, hk0⟩ := (⟨Fin.ext hjk.1, Fin.ext hjk.2⟩ : j = 0 ∧ k = 0); subst hj0 hk0
      have h1 : (0 : Fin N).succ.castSucc = (1 : Fin (N + 2)) := Fin.ext (by simp [hN.pos])
      rw [intervalIntegral.integral_congr (g := fun x ↦ ((x - (a - s)) ^ 2 / meshStep y 0 ^ 2) *
          ρ s) fun x hx ↦ by
            rw [uIcc_of_le (by linarith [hs.1] : a - s ≤ a)] at hx
            have h0xs : nonlocalInteriorHat y 0 (x + s) = (x + s - a) / meshStep y 0 := by
              rw [nonlocalInteriorHat_eq_left_of_mem_Icc hy.strictMono 0 (h1 ▸ ⟨by
                rw [show (0 : Fin N).castSucc.castSucc = 0 from rfl, ha0]; linarith [hx.1],
                by linarith [hx.2, hs.2, hstep]⟩)]
              simp only [h1, meshStep_apply, Fin.castSucc_zero, Fin.succ_zero_eq_one, ha0]
            dsimp only [F]; rw [h0xs, hzero 0 (x := x) (fun h ↦ by linarith [h.1, hx.2]), sub_zero,
              abs_of_pos hs.1]; ring, intervalIntegral.integral_mul_const,
        intervalIntegral.integral_div, intervalIntegral.integral_comp_sub_right (fun x ↦ x ^ 2),
        sub_self, sub_sub_cancel, integral_pow]
      simp only [cL, hjk, and_self, ite_true, show (2 + 1 : ℕ) = 3 by rfl, Nat.cast_ofNat,
        zero_pow (by decide : 3 ≠ 0), sub_zero]; ring
    · rw [show cL = 0 from ite_eq_right hjk, zero_mul]
      exact hzero_seg (a - s) a s (fun m ↦ m.val = 0) (by linarith [hs.1])
        (fun x hx h' ↦ by linarith [h'.1, hx.2]) (fun m hm x hx ↦
          nonlocalInteriorHat_eq_zero_of_notMem_Ioo hy.strictMono m fun hm' ↦ by
            linarith [hm'.1, hx.2, hs.2, hstep, hy.strictMono.monotone (show (1 : Fin (N + 2)) ≤
              m.castSucc.castSucc from Fin.le_iff_val_le_val.mpr (by simp; omega))]) hjk
  have h_right : ∫ x in b..(b + δ), G x = cR * ∫ s in (0 : ℝ)..δ, s ^ 3 * ρ s := by
    have hneg := (intervalIntegral.integral_comp_neg (a := -δ) (b := δ)
      (fun s ↦ ∫ x in b..(b + δ), F x s)).trans (by rw [neg_neg])
    rw [hswap b (b + δ) (by linarith), ← hneg]
    refine hnp _ (fun s hs ↦ hz_int _ _ _ (by linarith) fun x hx ↦
      ⟨Or.inr hx.1, Or.inr (by linarith [hx.1, hs.2])⟩) fun s hs ↦ ?_
    rw [← intervalIntegral.integral_add_adjacent_intervals ((hF_cont (-s)).intervalIntegrable _ _)
      ((hF_cont (-s)).intervalIntegrable (b + s) (b + δ)), hz_int (b + s) (b + δ) (-s)
      (by linarith [hs.2]) fun x hx ↦ ⟨Or.inr (by linarith [hx.1, hs.1]),
      Or.inr (by linarith [hx.1])⟩, add_zero]
    have hstep : δ ≤ b - y (Fin.last N).castSucc := by
      simpa [hbL, meshStep_apply, Fin.succ_last] using (meshMinStep_le y (Fin.last N)).trans' hδ
    by_cases hjk : j.val + 1 = N ∧ k.val + 1 = N
    · have hjk_eq : j = k := Fin.ext (by omega); subst hjk_eq
      have hcs : j.succ.castSucc = (Fin.last N).castSucc := Fin.ext (by simp; omega)
      have hss : j.succ.succ = Fin.last (N + 1) := Fin.ext (by simp; omega)
      rw [intervalIntegral.integral_congr (g := fun x ↦ (((b + s) - x) ^ 2 /
          meshStep y (Fin.last N) ^ 2) * ρ s) fun x hx ↦ by
        rw [uIcc_of_le (by linarith [hs.1] : b ≤ b + s)] at hx
        have hxs : nonlocalInteriorHat y j (x + -s) = (b - (x - s)) / meshStep y (Fin.last N) := by
          rw [nonlocalInteriorHat_eq_right_of_mem_Icc hy.strictMono j (hcs ▸ hss ▸
            ⟨by linarith [hx.1, hs.2, hstep], by rw [hbL]; linarith [hx.2]⟩)]
          simp only [hcs, hss, hbL, meshStep_apply, Fin.succ_last, Nat.succ_eq_add_one]; ring
        dsimp only [F]; rw [hxs, hzero j (x := x) (fun h ↦ by linarith [h.2, hx.1]), sub_zero,
          abs_neg, abs_of_pos hs.1]; ring, intervalIntegral.integral_mul_const,
        intervalIntegral.integral_div, intervalIntegral.integral_comp_sub_left (fun x ↦ x ^ 2),
        sub_self, add_sub_cancel_left, integral_pow]
      simp only [cR, hjk, and_self, ite_true, show (2 + 1 : ℕ) = 3 by rfl, Nat.cast_ofNat,
        zero_pow (by decide : 3 ≠ 0), sub_zero]; ring
    · rw [show cR = 0 from ite_eq_right hjk, zero_mul]
      exact hzero_seg b (b + s) (-s) (fun m ↦ m.val + 1 = N) (by linarith [hs.1])
        (fun x hx h' ↦ by linarith [h'.2, hx.1]) (fun m hm x hx ↦
          nonlocalInteriorHat_eq_zero_of_notMem_Ioo hy.strictMono m fun hm' ↦ by
            linarith [hm'.2, hx.1, hs.2, hstep, hy.strictMono.monotone (show m.succ.succ ≤
              (Fin.last N).castSucc from Fin.le_iff_val_le_val.mpr (by simp; omega))]) hjk
  change (1 / 2 : ℝ) * (∫ x : ℝ, G x) - (1 / 2 : ℝ) * ∫ x in a..b, G x = _
  rw [show (1 / 2 : ℝ) * (∫ x : ℝ, G x) - (1 / 2 : ℝ) * ∫ x in a..b, G x =
      (1 / 2 : ℝ) * ((∫ x : ℝ, G x) - ∫ x in a..b, G x) by ring, hG_split, h_left, h_right]
  dsimp only [cL, cR]; split_ifs <;> ring

/-- Bounded-domain small-horizon closed form `S_δ^Ω = S₀ - (c_α * δ) • (S₀^2 + 2 • B)` for
`Order.IsStrictIntervalSubdivision y a b`, `0 < δ ≤ meshMinStep y`, and `α < 2` (repaired
`\label{limting0}`). -/
theorem nonlocalStiffnessΩ_smallHorizonFracKernel {N : ℕ} {a b δ α : ℝ} {y : Fin (N + 2) → ℝ}
    (hy : Order.IsStrictIntervalSubdivision y a b) (hδ₀ : 0 < δ) (hδ : δ ≤ meshMinStep y)
    (hα : α < 2) :
    nonlocalStiffnessΩ a b δ (smallHorizonFracKernel δ α) y = localStiffnessMatrix y -
      (smallHorizonC α * δ) •
        (localStiffnessMatrix y ^ 2 + (2 : ℝ) • boundaryJumpCorrection y) := by
  have hsub := nonlocalStiffnessℝ_sub_nonlocalStiffnessΩ_of_le_meshMinStep hy hδ₀ hδ
    (intervalIntegrable_sq_mul_smallHorizonFracKernel hδ₀ hα)
  have hr := nonlocalStiffnessℝ_smallHorizonFracKernel hy.strictMono hδ₀ hδ hα
  rw [(cube_mul_smallHorizonFracKernel hδ₀ hα).2] at hsub; ext j k
  have hsub_jk := congrFun (congrFun hsub j) k; have hr_jk := congrFun (congrFun hr j) k
  simp only [Matrix.sub_apply, Matrix.add_apply, Matrix.smul_apply, smul_eq_mul,
    smallHorizonC_apply] at hsub_jk hr_jk ⊢
  field_simp [(by linarith : 3 - α ≠ 0)] at hsub_jk hr_jk ⊢; linarith

private lemma tendsto_sub_smul_nhdsGT {N : ℕ} (S₀ M : Matrix (Fin N) (Fin N) ℝ) (c : ℝ) :
    Tendsto (fun δ : ℝ ↦ S₀ - (c * δ) • M) (𝓝[>] 0) (𝓝 S₀) := by
  have h0 : Tendsto (fun δ : ℝ ↦ c * δ) (𝓝[>] 0) (𝓝 0) := by
    simpa using (continuousWithinAt_id : ContinuousWithinAt id (Ioi (0 : ℝ)) 0).tendsto.const_mul c
  simpa using (tendsto_const_nhds (x := S₀)).sub (h0.smul (tendsto_const_nhds (x := M)))

/-- Entrywise right-hand local limit
`nonlocalStiffnessℝ δ (smallHorizonFracKernel δ α) y → localStiffnessMatrix y` as `δ → 0⁺`. -/
theorem tendsto_nonlocalStiffnessℝ_smallHorizon_nhdsWithin {N : ℕ} {y : Fin (N + 2) → ℝ}
    (hy : StrictMono y) {α : ℝ} (hα : α < 2) :
    Tendsto (fun δ : ℝ ↦ nonlocalStiffnessℝ δ (smallHorizonFracKernel δ α) y) (𝓝[>] 0)
      (𝓝 (localStiffnessMatrix y)) :=
  (tendsto_sub_smul_nhdsGT (localStiffnessMatrix y)
    (localStiffnessMatrix y ^ 2 + boundaryJumpCorrection y) (smallHorizonC α)).congr'
    (Eventually.mono (Ioo_mem_nhdsGT (meshMinStep_pos hy)) fun _ hδ ↦
      (nonlocalStiffnessℝ_smallHorizonFracKernel hy hδ.1 hδ.2.le hα).symm)

/-- Entrywise right-hand local limit
`nonlocalStiffnessΩ a b δ (smallHorizonFracKernel δ α) y → localStiffnessMatrix y` as `δ → 0⁺`. -/
theorem tendsto_nonlocalStiffnessΩ_smallHorizon_nhdsWithin {N : ℕ} {a b α : ℝ}
    {y : Fin (N + 2) → ℝ} (hy : Order.IsStrictIntervalSubdivision y a b) (hα : α < 2) :
    Tendsto (fun δ : ℝ ↦ nonlocalStiffnessΩ a b δ (smallHorizonFracKernel δ α) y) (𝓝[>] 0)
      (𝓝 (localStiffnessMatrix y)) :=
  (tendsto_sub_smul_nhdsGT (localStiffnessMatrix y)
    (localStiffnessMatrix y ^ 2 + (2 : ℝ) • boundaryJumpCorrection y) (smallHorizonC α)).congr'
    (Eventually.mono (Ioo_mem_nhdsGT (meshMinStep_pos hy.strictMono)) fun _ hδ ↦
      (nonlocalStiffnessΩ_smallHorizonFracKernel hy hδ.1 hδ.2.le hα).symm)

end LocalLimit

end Papers.arxiv_2407_08988
