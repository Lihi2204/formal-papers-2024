module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jingyi Fu, Min Tang, "A fast offline/online
   forward solver for stationary transport equation with multiple inflow boundary conditions and
   varying coefficients", arXiv:2401.03147v1, https://arxiv.org/abs/2401.03147v1. Original paper
   copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2401_03147.Solver1DCaseIIMatrix

import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# 1D Offline/Online Complexity, Storage Bounds, Remark 3.4 Discrepancy, and Example 1

Formalizes the 1D offline/online flop and storage identities (`Remarks 3.3–3.4`), the Remark 3.4
storage typo witness, and the Section 5.1 Example 1 multiscale 1D benchmark
(`main.tex:685–711, 844–892, 1416–1428`) from `arXiv:2401.03147v1` under standard Lean axioms:

1. **1D Offline/Online Flops, Storage Bounds & Remark 3.4 Discrepancy**: exact flop counts
   `caseI_offline_flops_1d` (`(61/4) I M³`), `caseI_online_flops_1d` (`(5/2) I M²`),
   `caseII_offline_flops_1d` (`(61/4) (I - I_C) M³`), `caseII_online_flops_1d`
   (`(5/2) (I - I_C) M² + Υ`), exact entry counts `caseI_offline_storage_1d`
   (`(3/2) I M² - (1/2) M² < (2 I - 1) M²` for `2 ≤ I, 0 < M`) and `caseII_offline_storage_1d`
   (`(3/2)(I - I_C) M² + K M²`), plus compiling witnesses `errata_caseII_storage_inv_M_sq_false`
   showing the printed Remark 3.4 term `\frac KM^2` is strictly smaller than `K M²` and
   non-integral (`49/4`) for `(I, I_C, K, M) = (4, 2, 1, 2)`.
2. **Section 5.1 Example 1 Multiscale Witness** (`main.tex:1416–1428`): 4-cell partition
   `[0, 0.25, 0.30, 0.95, 1]` with `Ω_C = [0.25, 0.30] ∪ [0.95, 1]`, `Cell1D.ofAverages` exact
   cross-section integrals, `ε = 1` vs `ε = 1/100` scaling jump, anisotropic inflows `(1, ..., 1)`
   and `(μ_{M+1}, ..., μ_{2M})`, exterior invariance across `Ω_C` perturbations, and joint
   non-vacuity `example1_caseII_nonvacuous`.

## Main declarations

- `Papers.arxiv_2401_03147.caseI_offline_flops_1d`, `caseI_online_flops_1d`,
  `caseII_offline_flops_1d`, `caseII_online_flops_1d`, `caseI_offline_storage_1d`,
  `caseI_offline_storage_lt_global_nnz`, `caseII_offline_storage_1d`,
  `errata_caseII_storage_inv_M_sq_false`.
- `Papers.arxiv_2401_03147.cellAvg1D`, `cellAvg1D_const`, `cellAvg1D_id`,
  `cellAvg1D_sq_add_const`, `example1Nodes`, `example1Cells`, `example1Partition1D`,
  `example1CaseIIDecomp`, `example1InflowL`, `example1InflowR`, `example1_caseII_nonvacuous`.

## Source correspondence

- Remarks 3.3–3.4 (`main.tex:685–711, 844–892`): `caseI_offline_flops_1d`,
  `caseI_online_flops_1d`, `caseII_offline_flops_1d`, `caseII_online_flops_1d`,
  `caseI_offline_storage_1d`, `caseI_offline_storage_lt_global_nnz`, `caseII_offline_storage_1d`.
- Section 5.1 Example 1 (`main.tex:1416–1428`): `cellAvg1D`, `example1Cells`,
  `example1Partition1D`, `example1CaseIIDecomp`, `example1InflowL`, `example1InflowR`,
  `example1_caseII_nonvacuous`.

## Formalization Notes

- Section 3.2 Remark 3.4 (`main.tex:891`, `arXiv:2401.03147v1`): prints Case II storage space as
  `(3/2)(I - I_C)M² + \frac KM^2` (`K / M²`) in place of `O(K M²)` from the `2 K` stored
  `(M/2) × M` transfer matrices `W^l, W^r` (`main.tex:853`). Witnessed by
  `errata_caseII_storage_inv_M_sq_false`.
- Section 3.2 (`main.tex:857–881`, `arXiv:2401.03147v1`): minor index slips in the summary
  displays (`i_K` for `i_{2K}`, `k = I` / `k < I` for `k = K` / `k < K`, `i_{2k-2}` for
  `i_{2k}`/`i_{2k+1}`, omitted `l`/`r` superscripts on `\hat H`). Recorded in
  `Papers/arxiv_2401_03147/README.md` (`## Formalization Notes`).
-/

public section

namespace Papers.arxiv_2401_03147

open scoped BigOperators Matrix

/-! ### 1. 1D Offline/Online Complexity, Storage Bounds, and Remark 3.4 Discrepancy -/

section Storage1D

/-- Leading-order 1D Case I offline flop count (`Remark 3.3`, `main.tex:685, 689, 692, 709`):
`(43/3) I M³` (QR sweeps and local system assembly) + `(1/4) I M³` (`H_i^l, H_i^r`) +
`(2/3) I M³` (PLU factorizations) = `(61/4) I M³`. -/
theorem caseI_offline_flops_1d (I M : ℝ) :
    (43 / 3 : ℝ) * I * M ^ 3 + (1 / 4 : ℝ) * I * M ^ 3 + (2 / 3 : ℝ) * I * M ^ 3 =
      (61 / 4 : ℝ) * I * M ^ 3 := by ring

/-- Leading-order 1D Case I online flop count (`Remark 3.3`, `main.tex:700, 703, 709`):
`(1/2) I M²` (updating `b_i^l, b_i^r`) + `2 I M²` (forward/backward PLU triangular solves) =
`(5/2) I M²`. -/
theorem caseI_online_flops_1d (I M : ℝ) :
    (1 / 2 : ℝ) * I * M ^ 2 + 2 * I * M ^ 2 = (5 / 2 : ℝ) * I * M ^ 2 := by ring

/-- Leading-order 1D Case II offline flop count (`Remark 3.4`, `main.tex:844, 848, 891`):
`(43/3)(I - I_C)M³ + (1/4)(I - I_C)M³ + (2/3)(I - I_C)M³ = (61/4)(I - I_C)M³`. -/
theorem caseII_offline_flops_1d (I I_C M : ℝ) :
    (43 / 3 : ℝ) * (I - I_C) * M ^ 3 + (1 / 4 : ℝ) * (I - I_C) * M ^ 3 +
      (2 / 3 : ℝ) * (I - I_C) * M ^ 3 = (61 / 4 : ℝ) * (I - I_C) * M ^ 3 := by ring

/-- Leading-order 1D Case II online flop count (`Remark 3.4`, `main.tex:888, 891`):
`(1/2)(I - I_C)M² + 2(I - I_C)M² + Υ(I_C, M) = (5/2)(I - I_C)M² + Υ(I_C, M)`. -/
theorem caseII_online_flops_1d (I I_C M upsilon : ℝ) :
    (1 / 2 : ℝ) * (I - I_C) * M ^ 2 + 2 * (I - I_C) * M ^ 2 + upsilon =
      (5 / 2 : ℝ) * (I - I_C) * M ^ 2 + upsilon := by ring

/-- Exact Case I offline matrix entry count (`Remark 3.3`, `main.tex:709`): `I` in-place `M × M`
PLU matrices `(L_i, U_i)` plus `2 (I - 1)` half-size `(M / 2) × (M / 2)` transfer matrices
`(H_i^l, H_i^r)` yield `(3 / 2) I M² - (1 / 2) M²` floating-point entries. -/
theorem caseI_offline_storage_1d (I M : ℝ) :
    I * M ^ 2 + 2 * ((I - 1) * (M / 2) ^ 2) = (3 / 2 : ℝ) * I * M ^ 2 - (1 / 2 : ℝ) * M ^ 2 := by
  ring

/-- Strict Case I storage advantage (`Remark 3.3`, `main.tex:709–710`): for `2 ≤ I` and `0 < M`,
the stored offline entry count is strictly less than the `(2 I - 1) M²` nonzero entries of the
assembled global system `\label{defA}`. -/
theorem caseI_offline_storage_lt_global_nnz {I M : ℝ} (hI : 2 ≤ I) (hM : 0 < M) :
    I * M ^ 2 + 2 * ((I - 1) * (M / 2) ^ 2) < I * M ^ 2 + 2 * ((I - 1) * ((M / 2) * M)) := by
  have h1 : I * M ^ 2 + 2 * ((I - 1) * (M / 2) ^ 2) =
      (3 / 2 : ℝ) * I * M ^ 2 - (1 / 2 : ℝ) * M ^ 2 := caseI_offline_storage_1d I M
  have h2 : I * M ^ 2 + 2 * ((I - 1) * ((M / 2) * M)) = (2 * I - 1 : ℝ) * M ^ 2 := by ring
  rw [h1, h2]
  nlinarith [sq_pos_of_pos hM]

/-- Exact Case II offline entry count (`main.tex:853`): `(I - I_C)` fixed cells contribute
`(I - I_C) M² + 2 (I - I_C) (M / 2)² = (3 / 2) (I - I_C) M²` entries for `(L_i, U_i, \hat H^l,
\hat H^r)`, and `2 K` transfer matrices `(W^l, W^r)` of size `(M / 2) × M` contribute
`2 K (M / 2) M = K M²` entries. -/
theorem caseII_offline_storage_1d (I I_C K M : ℝ) :
    (I - I_C) * M ^ 2 + 2 * ((I - I_C) * (M / 2) ^ 2) + 2 * K * ((M / 2) * M) =
      (3 / 2 : ℝ) * (I - I_C) * M ^ 2 + K * M ^ 2 := by ring

/-- Concrete witness for the Remark 3.4 storage typo (`main.tex:891`, `arXiv:2401.03147v1`):
for `1 ≤ K` and `2 ≤ M` (recall `M` is an even discrete-ordinate count `2 M_Lean ≥ 2`), the
printed transfer term `K / M²` (`\frac KM^2`) is strictly smaller than the true `K M²` entry count
of the `2 K` `(M / 2) × M` matrices `(W^l, W^r)`, and at `(I, I_C, K, M) = (4, 2, 1, 2)` the
printed expression evaluates to `49 / 4`, which is non-integral and strictly smaller than `16`. -/
theorem errata_caseII_storage_inv_M_sq_false :
    (∀ K M : ℝ, 1 ≤ K → 2 ≤ M → K / M ^ 2 < K * M ^ 2) ∧
    ((3 / 2 : ℝ) * (4 - 2) * 2 ^ 2 + 1 / 2 ^ 2 = 49 / 4 ∧
      (∀ n : ℕ, (49 / 4 : ℝ) ≠ n) ∧
      (3 / 2 : ℝ) * (4 - 2) * 2 ^ 2 + 1 / 2 ^ 2 <
        (4 - 2) * 2 ^ 2 + 2 * ((4 - 2) * (2 / 2 : ℝ) ^ 2) + 2 * 1 * ((2 / 2 : ℝ) * 2)) := by
  refine ⟨fun K M hK hM ↦ ?_, by norm_num, fun n h ↦ ?_, by norm_num⟩
  · have hM2 : (4 : ℝ) ≤ M ^ 2 := by nlinarith
    have hK_pos : 0 < K := by linarith
    have hdiv : K / M ^ 2 ≤ K / 4 := div_le_div_of_nonneg_left hK_pos.le (by norm_num) hM2
    nlinarith
  · have h4 : (49 : ℤ) = 4 * (n : ℤ) := by exact_mod_cast (by linarith : (49 : ℝ) = 4 * (n : ℝ))
    omega

end Storage1D

/-! ### 2. Section 5.1 Example 1 Multiscale Witness (`main.tex:1416–1428`) -/

section Example1Witness

/-- Exact 1D spatial cell average `(∫ x in xL..xR, f x) / (xR - xL)` on `[xL, xR]`. -/
noncomputable def cellAvg1D (xL xR : ℝ) (f : ℝ → ℝ) : ℝ :=
  (∫ x in xL..xR, f x) / (xR - xL)

/-- Closed-form cell average of a constant function on `[xL, xR]` (`xL < xR`). -/
theorem cellAvg1D_const {xL xR : ℝ} (hx : xL < xR) (c : ℝ) :
    cellAvg1D xL xR (fun _ ↦ c) = c := by
  dsimp only [cellAvg1D]
  rw [intervalIntegral.integral_const, smul_eq_mul, mul_div_cancel_left₀ _ (sub_pos.mpr hx).ne']

/-- Closed-form cell average of `x ↦ x` on `[xL, xR]` (`xL < xR`). -/
theorem cellAvg1D_id {xL xR : ℝ} (hx : xL < xR) :
    cellAvg1D xL xR (fun x ↦ x) = (xL + xR) / 2 := by
  dsimp only [cellAvg1D]
  have h1 : (∫ x in xL..xR, x) = (xR ^ 2 - xL ^ 2) / 2 := by simp
  rw [h1]; field_simp [(sub_pos.mpr hx).ne']; ring

/-- Closed-form cell average of `x ↦ x² + c` on `[xL, xR]` (`xL < xR`). -/
theorem cellAvg1D_sq_add_const {xL xR : ℝ} (hx : xL < xR) (c : ℝ) :
    cellAvg1D xL xR (fun x ↦ x ^ 2 + c) = (xL ^ 2 + xL * xR + xR ^ 2) / 3 + c := by
  dsimp only [cellAvg1D]
  have hi : IntervalIntegrable (fun x : ℝ ↦ x ^ 2) MeasureTheory.volume xL xR :=
    intervalIntegral.intervalIntegrable_pow 2
  rw [intervalIntegral.integral_add hi intervalIntegrable_const,
    intervalIntegral.integral_const, integral_pow, smul_eq_mul]
  field_simp [(sub_pos.mpr hx).ne']; ring

/-- Four-cell interface mesh `[0, 0.25, 0.30, 0.95, 1]` on `[0, 1]` containing every
discontinuity node `{0.25, 0.30, 0.95}` of Section 5.1 Example 1 (`main.tex:1416–1428`). -/
noncomputable def example1Nodes : Fin 5 → ℝ := ![0, 1 / 4, 3 / 10, 19 / 20, 1]

/-- Strict monotonicity of `example1Nodes`. -/
theorem strictMono_example1Nodes : StrictMono example1Nodes := by
  intro i j hij
  fin_cases i <;> fin_cases j <;> simp [example1Nodes] at hij ⊢ <;> norm_num

private lemma example1Nodes_lt (i : Fin 4) :
    example1Nodes i.castSucc < example1Nodes i.succ :=
  strictMono_example1Nodes i.castSucc_lt_succ

/-- Continuous spatially varying cell-averaged `Cell1D` construction for Section 5.1 Example 1
(`main.tex:1420–1421`), using `Cell1D.ofAverages` with fixed exterior profiles `(σ_T = 1, σ_a = x,
ε = 1)` on `[0, 0.25]` and `[0.30, 0.95]` and variable `Ω_C` profiles `(σTc, σAc, εc)` on
`Ω_C = [0.25, 0.30] ∪ [0.95, 1]`. -/
noncomputable def example1Cells (σTc σAc εc : ℝ → ℝ)
    (hσTc : ContinuousOn σTc (Set.Icc 0 1)) (hσAc : ContinuousOn σAc (Set.Icc 0 1))
    (hεc : ContinuousOn εc (Set.Icc 0 1))
    (hσTp : ∀ x ∈ Set.Icc (0 : ℝ) 1, 0 < σTc x) (hσAn : ∀ x ∈ Set.Icc (0 : ℝ) 1, 0 ≤ σAc x)
    (hεp : ∀ x ∈ Set.Icc (0 : ℝ) 1, 0 < εc x) (i : Fin 4) : Cell1D :=
  let a := example1Nodes i.castSucc
  let b := example1Nodes i.succ
  have hab : a < b := example1Nodes_lt i
  have ha0 : 0 ≤ a := by fin_cases i <;> norm_num [a, example1Nodes]
  have hb1 : b ≤ 1 := by fin_cases i <;> norm_num [b, example1Nodes]
  have hsub : Set.Icc a b ⊆ Set.Icc (0 : ℝ) 1 := Set.Icc_subset_Icc ha0 hb1
  if hi : i.val = 1 ∨ i.val = 3 then
    Cell1D.ofAverages hab σTc σAc εc (hσTc.mono hsub) (hσAc.mono hsub) (hεc.mono hsub)
      (fun x hx ↦ hσTp x (hsub hx)) (fun x hx ↦ hσAn x (hsub hx)) (fun x hx ↦ hεp x (hsub hx))
  else
    Cell1D.ofAverages hab (fun _ ↦ 1) (fun x ↦ x) (fun _ ↦ 1) continuousOn_const
      continuousOn_id continuousOn_const (fun _ _ ↦ zero_lt_one)
      (fun x hx ↦ ha0.trans hx.1) (fun _ _ ↦ zero_lt_one)

private lemma example1Cells_fixed_eq {σTc₁ σAc₁ εc₁ σTc₂ σAc₂ εc₂ : ℝ → ℝ}
    {h1a : ContinuousOn σTc₁ (Set.Icc 0 1)} {h1b : ContinuousOn σAc₁ (Set.Icc 0 1)}
    {h1c : ContinuousOn εc₁ (Set.Icc 0 1)}
    {h1d : ∀ x ∈ Set.Icc (0 : ℝ) 1, 0 < σTc₁ x}
    {h1e : ∀ x ∈ Set.Icc (0 : ℝ) 1, 0 ≤ σAc₁ x}
    {h1f : ∀ x ∈ Set.Icc (0 : ℝ) 1, 0 < εc₁ x}
    {h2a : ContinuousOn σTc₂ (Set.Icc 0 1)} {h2b : ContinuousOn σAc₂ (Set.Icc 0 1)}
    {h2c : ContinuousOn εc₂ (Set.Icc 0 1)}
    {h2d : ∀ x ∈ Set.Icc (0 : ℝ) 1, 0 < σTc₂ x}
    {h2e : ∀ x ∈ Set.Icc (0 : ℝ) 1, 0 ≤ σAc₂ x}
    {h2f : ∀ x ∈ Set.Icc (0 : ℝ) 1, 0 < εc₂ x}
    (i : Fin 4) (hi : i.val ≠ 1 ∧ i.val ≠ 3) :
    example1Cells σTc₁ σAc₁ εc₁ h1a h1b h1c h1d h1e h1f i =
      example1Cells σTc₂ σAc₂ εc₂ h2a h2b h2c h2d h2e h2f i := by
  have hnot : ¬ (i.val = 1 ∨ i.val = 3) := fun h ↦ h.elim hi.1 hi.2
  simp only [example1Cells, hnot, ↓reduceDIte]

/-- Parameterized 4-cell `Partition1D` for Section 5.1 Example 1 (`main.tex:1416–1428`) on
`gaussLegendre1D hM` (`1 ≤ M`). -/
noncomputable def example1Partition1D {M : ℕ} (hM : 1 ≤ M) (σTc σAc εc : ℝ → ℝ)
    (hσTc : ContinuousOn σTc (Set.Icc 0 1)) (hσAc : ContinuousOn σAc (Set.Icc 0 1))
    (hεc : ContinuousOn εc (Set.Icc 0 1))
    (hσTp : ∀ x ∈ Set.Icc (0 : ℝ) 1, 0 < σTc x) (hσAn : ∀ x ∈ Set.Icc (0 : ℝ) 1, 0 ≤ σAc x)
    (hεp : ∀ x ∈ Set.Icc (0 : ℝ) 1, 0 < εc x)
    (hscat : ∀ i : Fin 4,
      (example1Cells σTc σAc εc hσTc hσAc hεc hσTp hσAn hεp i).eps ^ 2 *
        (example1Cells σTc σAc εc hσTc hσAc hεc hσTp hσAn hεp i).sigmaA ≤
        (example1Cells σTc σAc εc hσTc hσAc hεc hσTp hσAn hεp i).sigmaT) :
    Partition1D M 3 (gaussLegendre1D hM) where
  nodes := example1Nodes
  nodes_strictMono := strictMono_example1Nodes
  cells := example1Cells σTc σAc εc hσTc hσAc hεc hσTp hσAn hεp
  cell_xL i := by dsimp only [example1Cells]; split_ifs <;> rfl
  cell_xR i := by dsimp only [example1Cells]; split_ifs <;> rfl
  basis i := (exists_gaussLegendre1D_cellBasis hM _ (hscat i)).choose

/-- Exact `Ω_C = [0.25, 0.30] ∪ [0.95, 1]` Case II index decomposition (`K = 1`, `cStart = ![1, 3]`,
`cEnd = ![1, 3]`) for `example1Partition1D`. -/
noncomputable def example1CaseIIDecomp {M : ℕ} (hM : 1 ≤ M) (σTc σAc εc : ℝ → ℝ)
    (hσTc : ContinuousOn σTc (Set.Icc 0 1)) (hσAc : ContinuousOn σAc (Set.Icc 0 1))
    (hεc : ContinuousOn εc (Set.Icc 0 1))
    (hσTp : ∀ x ∈ Set.Icc (0 : ℝ) 1, 0 < σTc x) (hσAn : ∀ x ∈ Set.Icc (0 : ℝ) 1, 0 ≤ σAc x)
    (hεp : ∀ x ∈ Set.Icc (0 : ℝ) 1, 0 < εc x)
    (hscat : ∀ i : Fin 4,
      (example1Cells σTc σAc εc hσTc hσAc hεc hσTp hσAn hεp i).eps ^ 2 *
        (example1Cells σTc σAc εc hσTc hσAc hεc hσTp hσAn hεp i).sigmaA ≤
        (example1Cells σTc σAc εc hσTc hσAc hεc hσTp hσAn hεp i).sigmaT) :
    CaseIIDecomp1D (example1Partition1D hM σTc σAc εc hσTc hσAc hεc hσTp hσAn hεp hscat) 1 :=
  Classical.choice (exists_caseIIDecomp1D
    (example1Partition1D hM σTc σAc εc hσTc hσAc hεc hσTp hσAn hεp hscat) 1 ![1, 3] ![1, 3]
    (fun p ↦ by fin_cases p <;> decide) (fun p ↦ by fin_cases p; decide) (by decide))

/-- Left anisotropic inflow vector `ψ_l^b = (1, 1, ..., 1)^T` of Section 5.1 Example 1
(`main.tex:1419`). -/
def example1InflowL (M : ℕ) : Fin M → ℝ := fun _ ↦ 1

/-- Right anisotropic inflow vector `ψ_r^t = (μ_{M/2+1}, ..., μ_M)^T` of Section 5.1 Example 1
(`main.tex:1419`). -/
noncomputable def example1InflowR {M : ℕ} (hM : 1 ≤ M) : Fin M → ℝ :=
  fun r ↦ (gaussLegendre1D hM).mu (Quad1D.posIdx r)

private lemma example1_fixed_cell_scat {σTc σAc εc : ℝ → ℝ}
    {hσTc : ContinuousOn σTc (Set.Icc 0 1)} {hσAc : ContinuousOn σAc (Set.Icc 0 1)}
    {hεc : ContinuousOn εc (Set.Icc 0 1)} {hσTp : ∀ x ∈ Set.Icc (0 : ℝ) 1, 0 < σTc x}
    {hσAn : ∀ x ∈ Set.Icc (0 : ℝ) 1, 0 ≤ σAc x} {hεp : ∀ x ∈ Set.Icc (0 : ℝ) 1, 0 < εc x}
    {i : Fin 4} (hi : i.val ≠ 1 ∧ i.val ≠ 3) :
    let C := example1Cells σTc σAc εc hσTc hσAc hεc hσTp hσAn hεp i
    C.eps ^ 2 * C.sigmaA ≤ C.sigmaT := by
  have hnot : ¬ (i.val = 1 ∨ i.val = 3) := fun h ↦ h.elim hi.1 hi.2
  dsimp only; simp only [example1Cells, hnot, ↓reduceDIte, Cell1D.ofAverages_eps,
    Cell1D.ofAverages_sigmaA, Cell1D.ofAverages_sigmaT]
  change cellAvg1D _ _ _ ^ 2 * cellAvg1D _ _ _ ≤ cellAvg1D _ _ _
  rw [cellAvg1D_const (example1Nodes_lt i) 1, cellAvg1D_id (example1Nodes_lt i)]
  fin_cases i <;> norm_num [example1Nodes] at *

/-- Physical scattering condition `ε_i² σ_{a,i} ≤ σ_{T,i}` for the base parameters of Section 5.1
Example 1 (`main.tex:1420–1421`). -/
theorem example1_base_scat (i : Fin 4) :
    let C := example1Cells (fun x ↦ x ^ 2 + 1) (fun x ↦ x ^ 2 + 1 / 2) (fun _ ↦ 1 / 100)
      (by fun_prop) (by fun_prop) continuousOn_const (fun x _ ↦ by positivity)
      (fun x _ ↦ by positivity) (fun _ _ ↦ by norm_num) i
    C.eps ^ 2 * C.sigmaA ≤ C.sigmaT := by
  fin_cases i
  · exact example1_fixed_cell_scat (i := 0) (by decide)
  · dsimp only
    simp only [example1Cells, true_or, ↓reduceDIte, Cell1D.ofAverages_eps,
      Cell1D.ofAverages_sigmaA, Cell1D.ofAverages_sigmaT]
    change cellAvg1D _ _ _ ^ 2 * cellAvg1D _ _ _ ≤ cellAvg1D _ _ _
    rw [cellAvg1D_const (by norm_num [example1Nodes]) (1 / 100),
      cellAvg1D_sq_add_const (by norm_num [example1Nodes]) (1 / 2),
      cellAvg1D_sq_add_const (by norm_num [example1Nodes]) 1]
    norm_num [example1Nodes]
  · exact example1_fixed_cell_scat (i := 2) (by decide)
  · dsimp only
    simp only [example1Cells, or_true, ↓reduceDIte, Cell1D.ofAverages_eps,
      Cell1D.ofAverages_sigmaA, Cell1D.ofAverages_sigmaT]
    change cellAvg1D _ _ _ ^ 2 * cellAvg1D _ _ _ ≤ cellAvg1D _ _ _
    rw [cellAvg1D_const (by norm_num [example1Nodes]) (1 / 100),
      cellAvg1D_sq_add_const (by norm_num [example1Nodes]) (1 / 2),
      cellAvg1D_sq_add_const (by norm_num [example1Nodes]) 1]
    norm_num [example1Nodes]

/-- Physical scattering condition `ε_i² σ_{a,i} ≤ σ_{T,i}` for the perturbed `Ω_C` parameters
used in the Example 1 exterior-invariance comparison. -/
theorem example1_pert_scat (i : Fin 4) :
    let C := example1Cells (fun x ↦ x ^ 2 + 2) (fun x ↦ x ^ 2 + 1) (fun _ ↦ 1 / 10)
      (by fun_prop) (by fun_prop) continuousOn_const (fun x _ ↦ by positivity)
      (fun x _ ↦ by positivity) (fun _ _ ↦ by norm_num) i
    C.eps ^ 2 * C.sigmaA ≤ C.sigmaT := by
  fin_cases i
  · exact example1_fixed_cell_scat (i := 0) (by decide)
  · dsimp only
    simp only [example1Cells, true_or, ↓reduceDIte, Cell1D.ofAverages_eps,
      Cell1D.ofAverages_sigmaA, Cell1D.ofAverages_sigmaT]
    change cellAvg1D _ _ _ ^ 2 * cellAvg1D _ _ _ ≤ cellAvg1D _ _ _
    rw [cellAvg1D_const (by norm_num [example1Nodes]) (1 / 10),
      cellAvg1D_sq_add_const (by norm_num [example1Nodes]) 1,
      cellAvg1D_sq_add_const (by norm_num [example1Nodes]) 2]
    norm_num [example1Nodes]
  · exact example1_fixed_cell_scat (i := 2) (by decide)
  · dsimp only
    simp only [example1Cells, or_true, ↓reduceDIte, Cell1D.ofAverages_eps,
      Cell1D.ofAverages_sigmaA, Cell1D.ofAverages_sigmaT]
    change cellAvg1D _ _ _ ^ 2 * cellAvg1D _ _ _ ≤ cellAvg1D _ _ _
    rw [cellAvg1D_const (by norm_num [example1Nodes]) (1 / 10),
      cellAvg1D_sq_add_const (by norm_num [example1Nodes]) 1,
      cellAvg1D_sq_add_const (by norm_num [example1Nodes]) 2]
    norm_num [example1Nodes]

private lemma choose_cellBasis_heq {M : ℕ} (hM : 1 ≤ M) {C₁ C₂ : Cell1D} (hC : C₁ = C₂)
    (h1 : C₁.eps ^ 2 * C₁.sigmaA ≤ C₁.sigmaT) (h2 : C₂.eps ^ 2 * C₂.sigmaA ≤ C₂.sigmaT) :
    HEq (exists_gaussLegendre1D_cellBasis hM C₁ h1).choose
      (exists_gaussLegendre1D_cellBasis hM C₂ h2).choose := by
  subst hC; rfl

/-- **Joint Intended-Domain Non-Vacuity for Section 5.1 Example 1 (`main.tex:1416–1428`)**: for
every Gauss–Legendre half-order `1 ≤ M`, verifies exact cell-averaged multiscale parameters (`ε = 1`
in `[0, 0.25) ∪ (0.30, 0.95)` vs `ε = 1/100` in `Ω_C = [0.25, 0.30] ∪ [0.95, 1]`), strict offline
exterior sub-partition invariance across `Ω_C` parameter perturbations (`G₀` vs `G₁`), automatic
invertibility of both `globalMatrix1D` and the assembled `Ω_C` matrix `omegaCMatrix`, and unique
solvability of the matrix-form Case II online system for the anisotropic inflows
`(example1InflowL M, example1InflowR hM)`. -/
theorem example1_caseII_nonvacuous {M : ℕ} (hM : 1 ≤ M) :
    let G₀ := example1Partition1D hM (fun x ↦ x ^ 2 + 1) (fun x ↦ x ^ 2 + 1 / 2)
      (fun _ ↦ 1 / 100) (by fun_prop) (by fun_prop) continuousOn_const
      (fun x _ ↦ by positivity) (fun x _ ↦ by positivity) (fun _ _ ↦ by norm_num)
      example1_base_scat
    let G₁ := example1Partition1D hM (fun x ↦ x ^ 2 + 2) (fun x ↦ x ^ 2 + 1)
      (fun _ ↦ 1 / 10) (by fun_prop) (by fun_prop) continuousOn_const
      (fun x _ ↦ by positivity) (fun x _ ↦ by positivity) (fun _ _ ↦ by norm_num)
      example1_pert_scat
    let D₀ := example1CaseIIDecomp hM (fun x ↦ x ^ 2 + 1) (fun x ↦ x ^ 2 + 1 / 2)
      (fun _ ↦ 1 / 100) (by fun_prop) (by fun_prop) continuousOn_const
      (fun x _ ↦ by positivity) (fun x _ ↦ by positivity) (fun _ _ ↦ by norm_num)
      example1_base_scat
    let D₁ := example1CaseIIDecomp hM (fun x ↦ x ^ 2 + 2) (fun x ↦ x ^ 2 + 1)
      (fun _ ↦ 1 / 10) (by fun_prop) (by fun_prop) continuousOn_const
      (fun x _ ↦ by positivity) (fun x _ ↦ by positivity) (fun _ _ ↦ by norm_num)
      example1_pert_scat
    (G₀.cells 0).eps = 1 ∧ (G₀.cells 1).eps = 1 / 100 ∧ (G₀.cells 1).eps ≠ (G₁.cells 1).eps ∧
    G₀.subPartition 0 0 (by decide) = G₁.subPartition 0 0 (by decide) ∧
    G₀.subPartition 2 0 (by decide) = G₁.subPartition 2 0 (by decide) ∧
    IsUnit (globalMatrix1D G₀) ∧ IsUnit (omegaCMatrix D₀) ∧
    IsUnit (globalMatrix1D G₁) ∧ IsUnit (omegaCMatrix D₁) ∧
    (∃! α : Fin 4 → Fin (2 * M) → ℝ,
      omegaCMatrix D₀ *ᵥ D₀.packOmegaCVec α =
        omegaCRhs D₀ (example1InflowL M) (example1InflowR hM) ∧
        D₀.ExteriorPLUConditions (example1InflowL M) (example1InflowR hM) α) ∧
    (∃! α : Fin 4 → Fin (2 * M) → ℝ,
      omegaCMatrix D₁ *ᵥ D₁.packOmegaCVec α =
        omegaCRhs D₁ (example1InflowL M) (example1InflowR hM) ∧
        D₁.ExteriorPLUConditions (example1InflowL M) (example1InflowR hM) α) ∧
    (∀ α : Fin 4 → Fin (2 * M) → ℝ,
      (omegaCMatrix D₁ *ᵥ D₁.packOmegaCVec α =
        omegaCRhs D₁ (example1InflowL M) (example1InflowR hM) ∧
        D₁.ExteriorPLUConditions (example1InflowL M) (example1InflowR hM) α) ↔
        G₁.IsGlobalSolution (example1InflowL M) (example1InflowR hM) α) := by
  intro G₀ G₁ D₀ D₁
  have he0 : (G₀.cells 0).eps = 1 := by
    dsimp only [G₀, example1Partition1D, example1Cells]
    simp only [Fin.val_zero, OfNat.zero_ne_ofNat]
    exact cellAvg1D_const (example1Nodes_lt 0) 1
  have he1 : (G₀.cells 1).eps = 1 / 100 := by
    dsimp only [G₀, example1Partition1D, example1Cells]
    simp only [Fin.val_one, true_or, ↓reduceDIte, Cell1D.ofAverages_eps]
    exact cellAvg1D_const (example1Nodes_lt 1) (1 / 100)
  have he1_pert : (G₁.cells 1).eps = 1 / 10 := by
    dsimp only [G₁, example1Partition1D, example1Cells]
    simp only [Fin.val_one, true_or, ↓reduceDIte, Cell1D.ofAverages_eps]
    exact cellAvg1D_const (example1Nodes_lt 1) (1 / 10)
  have hc0 : G₀.cells 0 = G₁.cells 0 := by
    dsimp only [G₀, G₁, example1Partition1D]; exact example1Cells_fixed_eq 0 (by decide)
  have hc2 : G₀.cells 2 = G₁.cells 2 := by
    dsimp only [G₀, G₁, example1Partition1D]; exact example1Cells_fixed_eq 2 (by decide)
  have hsub0 : G₀.subPartition 0 0 (by decide) = G₁.subPartition 0 0 (by decide) :=
    subPartition_invariant 0 0 (by decide) rfl
      (fun i ↦ by fin_cases i; exact hc0)
      (fun i ↦ by
        fin_cases i
        change HEq (G₀.basis 0) (G₁.basis 0)
        dsimp only [G₀, G₁, example1Partition1D]
        exact choose_cellBasis_heq hM hc0 (example1_base_scat 0) (example1_pert_scat 0))
  have hsub2 : G₀.subPartition 2 0 (by decide) = G₁.subPartition 2 0 (by decide) :=
    subPartition_invariant 2 0 (by decide) rfl
      (fun i ↦ by fin_cases i; exact hc2)
      (fun i ↦ by
        fin_cases i
        change HEq (G₀.basis 2) (G₁.basis 2)
        dsimp only [G₀, G₁, example1Partition1D]
        exact choose_cellBasis_heq hM hc2 (example1_base_scat 2) (example1_pert_scat 2))
  have hind0 : ∀ i : Fin 4, (G₀.basis i).ModesLinearIndependent := fun i ↦
    (exists_gaussLegendre1D_cellBasis hM _ (example1_base_scat i)).choose_spec
  have hind1 : ∀ i : Fin 4, (G₁.basis i).ModesLinearIndependent := fun i ↦
    (exists_gaussLegendre1D_cellBasis hM _ (example1_pert_scat i)).choose_spec
  have hw := gaussLegendre1D_sum_weights hM
  refine ⟨he0, he1, by rw [he1, he1_pert]; norm_num, hsub0, hsub2,
    isUnit_globalMatrix1D_of_physical G₀ example1_base_scat hw hind0,
    D₀.isUnit_omegaCMatrix_of_physical example1_base_scat hw hind0,
    isUnit_globalMatrix1D_of_physical G₁ example1_pert_scat hw hind1,
    D₁.isUnit_omegaCMatrix_of_physical example1_pert_scat hw hind1,
    D₀.existsUnique_caseII_matrix_of_physical example1_base_scat hw hind0 _ _,
    D₁.existsUnique_caseII_matrix_of_physical example1_pert_scat hw hind1 _ _,
    D₁.caseII_matrix_online_iff_of_physical example1_pert_scat hw hind1 _ _⟩

end Example1Witness

end Papers.arxiv_2401_03147
