module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Yingbo Hua, "A Simple Method for Secret-Key
   Generation Between Mobile Users Across Networks", arXiv:2410.02964,
   https://arxiv.org/abs/2410.02964, DOI: https://doi.org/10.1016/j.sigpro.2024.109744. Original
   paper copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2410_02964.Defs
public import Mathlib.Analysis.Calculus.Deriv.Basic
import Papers.arxiv_2410_02964.MarkovCorrelation
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Convex.Deriv
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Stationary 3-Step Markov Equivocation and Critical Threshold `μ̂(α)`

Formalizes the stationary 3-step Markov-chain analysis in Section 3.4 (`main.tex:340–351`) of
Yingbo Hua, *A Simple Method for Secret-Key Generation Between Mobile Users Across Networks*
(`arXiv:2410.02964`):

* Stationary formula `ε_3 = μ³ + 2 μ μ' h(α) + μ² μ' h(p_c) + μ μ'² η(α)` (`main.tex:342–343`).
* Exact chain-rule identity `η(α) + h(p_c(α)) = 2 h(α)`.
* Strict gain `ε_3 > ε_2` unconditionally for `0 < μ < 1`, and for `0 < μ < μ̂(α)` against both
  the exact `ε_2` and the paper's upper expression `2 μ (1 - μ) h(α) + μ²` (`main.tex:345–349`).
* Boundary values, symmetry, and strict monotonicity of `μ̂(α)` (`main.tex:350`):
  `μ̂(0) = 0`, `μ̂(1/2) = 1`, `μ̂(1 - α) = μ̂(α)`, and `deriv μ̂ α > 0` for `0 < α < 1 / 2`.
-/

public section

namespace Papers.arxiv_2410_02964

open scoped unitInterval

/-! ### Stationary 3-step analytic definitions (`main.tex:340–350`) -/

/-- `p_c(α) = α² + (1 - α)²` (`main.tex:340`). -/
def markovPc (α : ℝ) : ℝ :=
  α ^ 2 + (1 - α) ^ 2

/-- `p_a(α) = α² / (α² + (1 - α)²)` (`main.tex:340`). -/
noncomputable def markovPa (α : ℝ) : ℝ :=
  α ^ 2 / markovPc α

/-- `η(α) = 2 α (1 - α) + (α² + (1 - α)²) h(p_a(α))` (`main.tex:345`). -/
noncomputable def markovEta (α : ℝ) : ℝ :=
  2 * α * (1 - α) + markovPc α * binEntropyBits (markovPa α)

/-- Critical erasure threshold `μ̂(α) = η(α) / (1 + η(α) - h(p_c(α)))` (`main.tex:347`). -/
noncomputable def muHat (α : ℝ) : ℝ :=
  markovEta α / (1 + markovEta α - binEntropyBits (markovPc α))

/-- **Section 3.4 (`main.tex:340`)**: `p_c(α) = α² + (1 - α)² ≥ 1 / 2`. -/
theorem markovPc_ge_half (α : ℝ) : 1 / 2 ≤ markovPc α := by
  rw [markovPc]
  nlinarith [sq_nonneg (2 * α - 1)]

theorem markovPc_half : markovPc (1 / 2) = 1 / 2 := by
  rw [markovPc]; norm_num

theorem markovPa_half : markovPa (1 / 2) = 1 / 2 := by
  rw [markovPa, markovPc_half]; norm_num

theorem markovEta_half : markovEta (1 / 2) = 1 := by
  rw [markovEta, markovPc_half, markovPa_half, binEntropyBits_half]; norm_num

/-- **Stationary 3-step Markov equivocation (`main.tex:342–343`)**:
for `μ_i = μ` and `α_i = α`,
`ε_3 = μ³ + 2 μ μ' h(α) + μ² μ' h(p_c) + μ μ'² [2 α α' + (α² + α'²) h(p_a)]`. -/
theorem markovEquivocation_three_stationary (μ α : I) :
    markovEquivocation (fun _ : Fin 3 ↦ μ) (fun _ : Fin 2 ↦ α) =
      (μ : ℝ) ^ 3 + 2 * (μ : ℝ) * (1 - μ) * binEntropyBits α +
        (μ : ℝ) ^ 2 * (1 - μ) * binEntropyBits (markovPc α) +
        (μ : ℝ) * (1 - μ) ^ 2 * markovEta α := by
  rw [markovEquivocation_three]
  have hpc : (α : ℝ) * (α : ℝ) + (1 - (α : ℝ)) * (1 - (α : ℝ)) = markovPc α := by
    rw [markovPc]; ring
  have hpa : (α : ℝ) * (α : ℝ) / markovPc α = markovPa α := by
    rw [markovPa, sq]
  have hqc : (α : ℝ) * (1 - (α : ℝ)) + (1 - (α : ℝ)) * (α : ℝ) = 2 * (α : ℝ) * (1 - α) := by ring
  have hqterm :
      (2 * (α : ℝ) * (1 - α)) *
        binEntropyBits ((α : ℝ) * (1 - α) / (2 * (α : ℝ) * (1 - α))) =
      2 * (α : ℝ) * (1 - α) := by
    by_cases h0 : (α : ℝ) * (1 - α) = 0
    · rw [show 2 * (α : ℝ) * (1 - α) = 2 * ((α : ℝ) * (1 - α)) by ring, h0, mul_zero, zero_mul]
    · have hhalf : (α : ℝ) * (1 - α) / (2 * (α : ℝ) * (1 - α)) = 1 / 2 := by
        rw [show 2 * (α : ℝ) * (1 - α) = ((α : ℝ) * (1 - α)) * 2 by ring, ← div_div, div_self h0]
      rw [hhalf, binEntropyBits_half, mul_one]
  rw [hpc, hpa, hqc, hqterm, markovEta]
  ring

/-! ### Chain-rule identity, `ε_3 > ε_2`, and properties of `μ̂(α)` (`main.tex:345–350`) -/

/-- Chain-rule identity `η(α) + h(p_c(α)) = 2 h(α)` for all `α ∈ [0, 1]`. -/
theorem markovEta_add_binEntropyBits_pc {α : ℝ} (hα₀ : 0 ≤ α) (hα₁ : α ≤ 1) :
    markovEta α + binEntropyBits (markovPc α) = 2 * binEntropyBits α := by
  obtain rfl | hα₀' := hα₀.eq_or_lt
  · simp [markovEta, markovPc, markovPa]
  obtain rfl | hα₁' := hα₁.eq_or_lt
  · simp [markovEta, markovPc, markovPa]
  have h1a : 0 < 1 - α := sub_pos.mpr hα₁'
  have hpc_pos : 0 < markovPc α := lt_of_lt_of_le (by norm_num) (markovPc_ge_half α)
  have h1pc : 1 - markovPc α = 2 * α * (1 - α) := by rw [markovPc]; ring
  have h1pa : 1 - markovPa α = (1 - α) ^ 2 / markovPc α := by
    rw [markovPa, markovPc]
    have hne : α ^ 2 + (1 - α) ^ 2 ≠ 0 := by rw [← markovPc]; exact hpc_pos.ne'
    field_simp [hne]
    ring
  have hlog2 : Real.log 2 ≠ 0 := (Real.log_pos (by norm_num)).ne'
  rw [markovEta, binEntropyBits_eq_div_log_two, binEntropyBits_eq_div_log_two,
    binEntropyBits_eq_div_log_two]
  rw [Real.binEntropy_eq_negMulLog_add_negMulLog_one_sub,
    Real.binEntropy_eq_negMulLog_add_negMulLog_one_sub,
    Real.binEntropy_eq_negMulLog_add_negMulLog_one_sub]
  rw [h1pa, h1pc, markovPa]
  simp only [Real.negMulLog]
  rw [Real.log_div (pow_ne_zero 2 hα₀'.ne') hpc_pos.ne',
    Real.log_div (pow_ne_zero 2 h1a.ne') hpc_pos.ne',
    Real.log_pow, Real.log_pow,
    Real.log_mul (mul_ne_zero (by norm_num) hα₀'.ne') h1a.ne',
    Real.log_mul (by norm_num) hα₀'.ne']
  push_cast
  have hpc_ne : markovPc α ≠ 0 := hpc_pos.ne'
  field_simp [hlog2, hpc_ne]
  rw [markovPc]
  ring

/-- `h(α) ≤ h(p_c(α))` for all `α ∈ [0, 1]`, since `p_c(α)` lies closer to `1 / 2` than `α`. -/
theorem binEntropyBits_le_binEntropyBits_pc {α : ℝ} (hα₀ : 0 ≤ α) (hα₁ : α ≤ 1) :
    binEntropyBits α ≤ binEntropyBits (markovPc α) := by
  wlog hhalf : α ≤ 1 / 2 generalizing α
  · have hsym : markovPc (1 - α) = markovPc α := by rw [markovPc, markovPc]; ring
    rw [← binEntropyBits_one_sub α, ← hsym]
    exact this (by linarith) (by linarith) (by linarith)
  have hpc_le : markovPc α ≤ 1 - α := by
    rw [markovPc]
    nlinarith
  have hpc_ge : (1 / 2 : ℝ) ≤ markovPc α := markovPc_ge_half α
  rw [binEntropyBits_eq_div_log_two, binEntropyBits_eq_div_log_two, ← Real.binEntropy_one_sub α]
  refine div_le_div_of_nonneg_right ?_ (Real.log_nonneg (by norm_num))
  have hanti := Real.binEntropy_strictAntiOn
  have hmem1 : markovPc α ∈ Set.Icc (2⁻¹ : ℝ) 1 := ⟨by linarith, by rw [markovPc]; nlinarith⟩
  have hmem2 : (1 - α) ∈ Set.Icc (2⁻¹ : ℝ) 1 := ⟨by linarith, by linarith⟩
  exact hanti.antitoneOn hmem1 hmem2 hpc_le

/-- `markovEta α ≥ 0` for all `α ∈ [0, 1]`. -/
theorem markovEta_nonneg {α : ℝ} (hα₀ : 0 ≤ α) (hα₁ : α ≤ 1) : 0 ≤ markovEta α := by
  rw [markovEta]
  have hpc_pos : 0 < markovPc α := lt_of_lt_of_le (by norm_num) (markovPc_ge_half α)
  have hpa₀ : 0 ≤ markovPa α := div_nonneg (sq_nonneg α) hpc_pos.le
  have hpa₁ : markovPa α ≤ 1 := by
    rw [markovPa, div_le_one hpc_pos, markovPc]
    nlinarith [sq_nonneg (1 - α)]
  have h1 : 0 ≤ 2 * α * (1 - α) := by nlinarith
  have h2 : 0 ≤ markovPc α * binEntropyBits (markovPa α) :=
    mul_nonneg hpc_pos.le (binEntropyBits_nonneg hpa₀ hpa₁)
  linarith

/-- **Unconditional strict gain `ε_3 > ε_2` for the exact Markov-chain equivocation**:
for all `μ ∈ (0, 1)` and all `α ∈ [0, 1]`, `ε_3 > ε_2`. -/
theorem markovEquivocation_three_gt_two (μ α : I) (hμ₀ : 0 < (μ : ℝ)) (hμ₁ : (μ : ℝ) < 1) :
    markovEquivocation (fun _ : Fin 2 ↦ μ) (fun _ : Fin 1 ↦ α) <
      markovEquivocation (fun _ : Fin 3 ↦ μ) (fun _ : Fin 2 ↦ α) := by
  rw [markovEquivocation_two, markovEquivocation_three_stationary]
  have hdiff :
      ((μ : ℝ) ^ 3 + 2 * (μ : ℝ) * (1 - μ) * binEntropyBits α +
        (μ : ℝ) ^ 2 * (1 - μ) * binEntropyBits (markovPc α) +
        (μ : ℝ) * (1 - μ) ^ 2 * markovEta α) -
      (1 - (1 - (μ : ℝ)) * (1 - (μ : ℝ))) * binEntropyBits α =
      (μ : ℝ) * ((1 - binEntropyBits (markovPc α)) * (μ : ℝ) ^ 2 +
        (μ : ℝ) * (binEntropyBits (markovPc α) - binEntropyBits α) +
        (1 - (μ : ℝ)) ^ 2 * markovEta α) := by ring
  have hpos : 0 < (1 - binEntropyBits (markovPc α)) * (μ : ℝ) ^ 2 +
      (μ : ℝ) * (binEntropyBits (markovPc α) - binEntropyBits α) +
      (1 - (μ : ℝ)) ^ 2 * markovEta α := by
    have ht1 : 0 ≤ (1 - binEntropyBits (markovPc α)) * (μ : ℝ) ^ 2 :=
      mul_nonneg (sub_nonneg.mpr (binEntropyBits_le_one _)) (sq_nonneg _)
    have ht2 : 0 ≤ (μ : ℝ) * (binEntropyBits (markovPc α) - binEntropyBits α) :=
      mul_nonneg hμ₀.le (sub_nonneg.mpr (binEntropyBits_le_binEntropyBits_pc α.2.1 α.2.2))
    have ht3 : 0 ≤ (1 - (μ : ℝ)) ^ 2 * markovEta α :=
      mul_nonneg (sq_nonneg _) (markovEta_nonneg α.2.1 α.2.2)
    by_cases hhalf : (α : ℝ) = 1 / 2
    · have heta1 : markovEta α = 1 := by rw [hhalf, markovEta_half]
      have h1m : 0 < (1 - (μ : ℝ)) ^ 2 := sq_pos_of_pos (sub_pos.mpr hμ₁)
      rw [heta1, mul_one] at ht3 ⊢
      linarith
    · have hpc_gt : (1 / 2 : ℝ) < markovPc α := by
        rw [markovPc]
        have hne : (2 * (α : ℝ) - 1) ≠ 0 := by intro h; apply hhalf; linarith
        nlinarith [sq_pos_of_ne_zero hne]
      have hlt1 : binEntropyBits (markovPc α) < 1 :=
        (binEntropyBits_lt_one_iff _).mpr hpc_gt.ne'
      have hstrict : 0 < (1 - binEntropyBits (markovPc α)) * (μ : ℝ) ^ 2 :=
        mul_pos (sub_pos.mpr hlt1) (sq_pos_of_pos hμ₀)
      linarith
  have hmul : 0 < (μ : ℝ) * ((1 - binEntropyBits (markovPc α)) * (μ : ℝ) ^ 2 +
      (μ : ℝ) * (binEntropyBits (markovPc α) - binEntropyBits α) +
      (1 - (μ : ℝ)) ^ 2 * markovEta α) := mul_pos hμ₀ hpos
  linarith

private theorem muHat_denom_pos {α : ℝ} (hα₀ : 0 ≤ α) (hα₁ : α ≤ 1) :
    0 < 1 + markovEta α - binEntropyBits (markovPc α) := by
  have heta0 : 0 ≤ markovEta α := markovEta_nonneg hα₀ hα₁
  by_cases hhalf : α = 1 / 2
  · rw [hhalf, markovEta_half, markovPc_half, binEntropyBits_half]; norm_num
  · have hpc_gt : (1 / 2 : ℝ) < markovPc α := by
      rw [markovPc]
      have hne : 2 * α - 1 ≠ 0 := by intro h; apply hhalf; linarith
      nlinarith [sq_pos_of_ne_zero hne]
    have hlt1 : binEntropyBits (markovPc α) < 1 := (binEntropyBits_lt_one_iff _).mpr hpc_gt.ne'
    linarith

/-- `μ̂(α) ≤ 1` for all `α ∈ [0, 1]`. -/
theorem muHat_le_one {α : ℝ} (hα₀ : 0 ≤ α) (hα₁ : α ≤ 1) : muHat α ≤ 1 := by
  rw [muHat, div_le_one (muHat_denom_pos hα₀ hα₁)]
  linarith [binEntropyBits_le_one (markovPc α)]

/-- **Section 3.4 (`main.tex:345–349`)**: if `0 < μ < μ̂(α)`, then `ε_3` strictly exceeds the
paper's upper expression `2 μ (1 - μ) h(α) + μ²`. -/
theorem markovEquivocation_three_gt_paper_two_of_lt_muHat (μ α : I)
    (hμ₀ : 0 < (μ : ℝ)) (hμ_lt : (μ : ℝ) < muHat α) :
    2 * (μ : ℝ) * (1 - μ) * binEntropyBits α + (μ : ℝ) ^ 2 <
      markovEquivocation (fun _ : Fin 3 ↦ μ) (fun _ : Fin 2 ↦ α) := by
  have hμ₁ : (μ : ℝ) < 1 := lt_of_lt_of_le hμ_lt (muHat_le_one α.2.1 α.2.2)
  have hdenom : 0 < 1 + markovEta α - binEntropyBits (markovPc α) :=
    muHat_denom_pos α.2.1 α.2.2
  rw [muHat, lt_div_iff₀ hdenom] at hμ_lt
  rw [markovEquivocation_three_stationary]
  have hdiff :
      ((μ : ℝ) ^ 3 + 2 * (μ : ℝ) * (1 - μ) * binEntropyBits α +
        (μ : ℝ) ^ 2 * (1 - μ) * binEntropyBits (markovPc α) +
        (μ : ℝ) * (1 - μ) ^ 2 * markovEta α) -
      (2 * (μ : ℝ) * (1 - μ) * binEntropyBits α + (μ : ℝ) ^ 2) =
      (μ : ℝ) * (1 - (μ : ℝ)) *
        (markovEta α - (μ : ℝ) * (1 + markovEta α - binEntropyBits (markovPc α))) := by ring
  have hpos : 0 < (μ : ℝ) * (1 - (μ : ℝ)) *
      (markovEta α - (μ : ℝ) * (1 + markovEta α - binEntropyBits (markovPc α))) :=
    mul_pos (mul_pos hμ₀ (sub_pos.mpr hμ₁)) (sub_pos.mpr hμ_lt)
  linarith

/-- **Section 3.4 (`main.tex:345–349`)**: if `0 < μ < μ̂(α)`, then `ε_3 > ε_2`. -/
theorem markovEquivocation_three_gt_two_of_lt_muHat (μ α : I)
    (hμ₀ : 0 < (μ : ℝ)) (hμ_lt : (μ : ℝ) < muHat α) :
    markovEquivocation (fun _ : Fin 2 ↦ μ) (fun _ : Fin 1 ↦ α) <
      markovEquivocation (fun _ : Fin 3 ↦ μ) (fun _ : Fin 2 ↦ α) :=
  markovEquivocation_three_gt_two μ α hμ₀ (lt_of_lt_of_le hμ_lt (muHat_le_one α.2.1 α.2.2))

/-- **Section 3.4 (`main.tex:350`)**: `μ̂(0) = 0`. -/
theorem muHat_zero : muHat 0 = 0 := by
  simp [muHat, markovEta, markovPc, markovPa]

/-- **Section 3.4 (`main.tex:350`)**: `μ̂(1 / 2) = 1`. -/
theorem muHat_half : muHat (1 / 2) = 1 := by
  rw [muHat, markovEta_half, markovPc_half, binEntropyBits_half]
  norm_num

/-- **Section 3.4 (`main.tex:350`)**: `μ̂(1 - α) = μ̂(α)`. -/
theorem muHat_one_sub (α : ℝ) : muHat (1 - α) = muHat α := by
  have hpc : markovPc (1 - α) = markovPc α := by rw [markovPc, markovPc]; ring
  have hpa : binEntropyBits (markovPa (1 - α)) = binEntropyBits (markovPa α) := by
    rw [← binEntropyBits_one_sub (markovPa α)]
    congr 1
    rw [markovPa, markovPa, hpc]
    have hpc_ne : markovPc α ≠ 0 := (lt_of_lt_of_le (by norm_num) (markovPc_ge_half α)).ne'
    field_simp [hpc_ne]
    rw [markovPc]; ring
  have heta : markovEta (1 - α) = markovEta α := by
    rw [markovEta, markovEta, hpc, hpa]; ring
  rw [muHat, muHat, heta, hpc]

/-! ### Derivative proof `deriv μ̂ α > 0` for `0 < α < 1 / 2` (`main.tex:350`) -/

/-- Auxiliary strictly concave function
`g(u) = (1 + u) log(1 + u) + negMulLog(1 - u) - u log(1 + u²)` governing `deriv markovEta`
via `u = 1 - 2 α`. -/
private noncomputable def etaDerivAux (u : ℝ) : ℝ :=
  (1 + u) * Real.log (1 + u) + Real.negMulLog (1 - u) - u * Real.log (1 + u ^ 2)

private theorem hasDerivAt_etaDerivAux {u : ℝ} (hu₀ : 0 < u) (hu₁ : u < 1) :
    HasDerivAt etaDerivAux
      (Real.log (1 - u ^ 2) - Real.log (1 + u ^ 2) + 2 / (1 + u ^ 2)) u := by
  have h1pu : 0 < 1 + u := by linarith
  have h1mu : 0 < 1 - u := by linarith
  have h1pu2 : 0 < 1 + u ^ 2 := by positivity
  have h1 : HasDerivAt (fun x ↦ (1 + x) * Real.log (1 + x))
      (1 * Real.log (1 + u) + (1 + u) * (1 / (1 + u))) u := by
    have ha : HasDerivAt (fun x ↦ 1 + x) 1 u := (hasDerivAt_id u).const_add 1
    have hb : HasDerivAt (fun x ↦ Real.log (1 + x)) (1 / (1 + u)) u := ha.log h1pu.ne'
    exact ha.mul hb
  have h2 : HasDerivAt (fun x ↦ Real.negMulLog (1 - x)) (Real.log (1 - u) + 1) u := by
    have ha : HasDerivAt (fun x ↦ 1 - x) (-1) u := (hasDerivAt_id u).const_sub 1
    have hb : HasDerivAt Real.negMulLog (-Real.log (1 - u) - 1) (1 - u) :=
      Real.hasDerivAt_negMulLog h1mu.ne'
    have hcomp := hb.comp u ha
    have heq : (Real.negMulLog ∘ fun x ↦ 1 - x) = fun x ↦ Real.negMulLog (1 - x) := rfl
    rw [heq] at hcomp
    convert hcomp using 1
    ring
  have h3 : HasDerivAt (fun x ↦ x * Real.log (1 + x ^ 2))
      (1 * Real.log (1 + u ^ 2) + u * ((2 * u) / (1 + u ^ 2))) u := by
    have hsq : HasDerivAt (fun x : ℝ ↦ 1 + x ^ 2) (2 * u) u := by
      simpa using ((hasDerivAt_pow 2 u).const_add (1 : ℝ))
    have hlog : HasDerivAt (fun x : ℝ ↦ Real.log (1 + x ^ 2)) ((2 * u) / (1 + u ^ 2)) u :=
      hsq.log h1pu2.ne'
    exact (hasDerivAt_id u).mul hlog
  have hcomb := (h1.add h2).sub h3
  have hval :
      (1 * Real.log (1 + u) + (1 + u) * (1 / (1 + u)) + (Real.log (1 - u) + 1) -
        (1 * Real.log (1 + u ^ 2) + u * (2 * u / (1 + u ^ 2)))) =
      Real.log (1 - u ^ 2) - Real.log (1 + u ^ 2) + 2 / (1 + u ^ 2) := by
    have hmul_log : Real.log (1 - u ^ 2) = Real.log (1 + u) + Real.log (1 - u) := by
      rw [show (1 - u ^ 2 : ℝ) = (1 + u) * (1 - u) by ring,
        Real.log_mul h1pu.ne' h1mu.ne']
    rw [hmul_log]
    field_simp [h1pu.ne', h1pu2.ne']
    ring
  rwa [hval] at hcomb

private theorem etaDerivAux_pos {u : ℝ} (hu₀ : 0 < u) (hu₁ : u < 1) :
    0 < etaDerivAux u := by
  have hcont : ContinuousOn etaDerivAux (Set.Icc 0 1) := by
    refine ContinuousOn.sub (ContinuousOn.add ?_ ?_) ?_
    · refine ContinuousOn.mul (continuous_const.add continuous_id).continuousOn ?_
      refine ContinuousOn.log (continuous_const.add continuous_id).continuousOn fun x hx ↦ ?_
      linarith [hx.1]
    · exact (Real.continuous_negMulLog.comp (continuous_const.sub continuous_id)).continuousOn
    · refine ContinuousOn.mul continuous_id.continuousOn ?_
      refine ContinuousOn.log
        (continuous_const.add (continuous_pow 2)).continuousOn fun x _ ↦ ?_
      positivity
  have hanti : StrictAntiOn (deriv etaDerivAux) (interior (Set.Icc (0 : ℝ) 1)) := by
    rw [interior_Icc]
    intro x hx y hy hxy
    rw [(hasDerivAt_etaDerivAux hx.1 hx.2).deriv, (hasDerivAt_etaDerivAux hy.1 hy.2).deriv]
    have hsq : x ^ 2 < y ^ 2 := by nlinarith [hx.1, hy.1]
    have h1 : Real.log (1 - y ^ 2) < Real.log (1 - x ^ 2) :=
      Real.log_lt_log (by nlinarith [hy.1, hy.2]) (by linarith)
    have h2 : Real.log (1 + x ^ 2) < Real.log (1 + y ^ 2) :=
      Real.log_lt_log (by positivity) (by linarith)
    have h3 : (2 : ℝ) / (1 + y ^ 2) < 2 / (1 + x ^ 2) :=
      div_lt_div_of_pos_left (by norm_num) (by positivity) (by linarith)
    linarith
  have hconc : StrictConcaveOn ℝ (Set.Icc (0 : ℝ) 1) etaDerivAux :=
    hanti.strictConcaveOn_of_deriv (convex_Icc 0 1) hcont
  have hstrict := hconc.2 (Set.left_mem_Icc.mpr zero_le_one) (Set.right_mem_Icc.mpr zero_le_one)
    zero_ne_one (sub_pos.mpr hu₁) hu₀ (sub_add_cancel 1 u)
  have h0 : etaDerivAux 0 = 0 := by simp [etaDerivAux]
  have h1 : etaDerivAux 1 = Real.log 2 := by
    simp only [etaDerivAux, one_pow, sub_self, Real.negMulLog_zero, add_zero, one_mul]
    norm_num
    ring
  have hlog2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  simp only [smul_eq_mul, h0, h1, mul_zero, zero_add, mul_one] at hstrict
  have hpos : 0 < u * Real.log 2 := mul_pos hu₀ hlog2
  linarith

private theorem hasDerivAt_binEntropyBits {p : ℝ} (hp₀ : 0 < p) (hp₁ : p < 1) :
    HasDerivAt binEntropyBits ((Real.log (1 - p) - Real.log p) / Real.log 2) p := by
  have hd : HasDerivAt Real.binEntropy (Real.log (1 - p) - Real.log p) p := by
    rw [← Real.deriv_binEntropy]
    exact (Real.differentiableAt_binEntropy hp₀.ne' hp₁.ne).hasDerivAt
  have heq : binEntropyBits = fun x ↦ Real.binEntropy x / Real.log 2 := by
    funext x; exact binEntropyBits_eq_div_log_two x
  rw [heq]
  exact hd.div_const (Real.log 2)

private theorem hasDerivAt_binEntropyBits_pc {α : ℝ} (hα₀ : 0 < α) (hα₁ : α < 1 / 2) :
    HasDerivAt (fun x ↦ binEntropyBits (markovPc x))
      (((Real.log (1 - markovPc α) - Real.log (markovPc α)) / Real.log 2) *
        (2 * (2 * α - 1))) α := by
  have hpc_pos : 0 < markovPc α := lt_of_lt_of_le (by norm_num) (markovPc_ge_half α)
  have hpc_lt1 : markovPc α < 1 := by
    rw [markovPc]; nlinarith
  have hpc_deriv : HasDerivAt markovPc (2 * (2 * α - 1)) α := by
    have heq : markovPc = fun x : ℝ ↦ x ^ 2 + (1 - x) ^ 2 := by funext x; rfl
    rw [heq]
    have h1 : HasDerivAt (fun x : ℝ ↦ x ^ 2) (2 * α) α := by simpa using hasDerivAt_pow 2 α
    have h2 : HasDerivAt (fun x : ℝ ↦ (1 - x) ^ 2) (2 * (1 - α) * (-1)) α := by
      have ha : HasDerivAt (fun x : ℝ ↦ 1 - x) (-1) α := (hasDerivAt_id α).const_sub 1
      have hc := (hasDerivAt_pow 2 (1 - α)).comp α ha
      have hfun : ((fun x : ℝ ↦ x ^ 2) ∘ fun x : ℝ ↦ 1 - x) = fun x : ℝ ↦ (1 - x) ^ 2 := rfl
      rw [hfun] at hc
      convert hc using 1
      ring
    convert h1.add h2 using 1
    ring
  exact (hasDerivAt_binEntropyBits hpc_pos hpc_lt1).comp α hpc_deriv

private theorem hasDerivAt_markovEta {α : ℝ} (hα₀ : 0 < α) (hα₁ : α < 1 / 2) :
    HasDerivAt markovEta (2 * etaDerivAux (1 - 2 * α) / Real.log 2) α := by
  have hα_lt1 : α < 1 := by linarith
  have hloc : markovEta =ᶠ[nhds α] fun x ↦ 2 * binEntropyBits x - binEntropyBits (markovPc x) := by
    refine Filter.eventually_of_mem (Ioo_mem_nhds hα₀ hα_lt1) fun x hx ↦ ?_
    linarith [markovEta_add_binEntropyBits_pc hx.1.le hx.2.le]
  have hd1 := (hasDerivAt_binEntropyBits hα₀ hα_lt1).const_mul (2 : ℝ)
  have hd2 := hasDerivAt_binEntropyBits_pc hα₀ hα₁
  have hd := (hd1.sub hd2).congr_of_eventuallyEq hloc
  have hval :
      2 * ((Real.log (1 - α) - Real.log α) / Real.log 2) -
        ((Real.log (1 - markovPc α) - Real.log (markovPc α)) / Real.log 2) * (2 * (2 * α - 1)) =
      2 * etaDerivAux (1 - 2 * α) / Real.log 2 := by
    set u : ℝ := 1 - 2 * α
    have h1pu : 1 + u = 2 * (1 - α) := by dsimp only [u]; ring
    have h1mu : 1 - u = 2 * α := by dsimp only [u]; ring
    have h1pu2 : 1 + u ^ 2 = 2 * markovPc α := by dsimp only [u]; rw [markovPc]; ring
    have h1mpc : 1 - markovPc α = 2 * α * (1 - α) := by rw [markovPc]; ring
    have h1a : 0 < 1 - α := by linarith
    have hpc_pos : 0 < markovPc α := lt_of_lt_of_le (by norm_num) (markovPc_ge_half α)
    have hlog2 : Real.log 2 ≠ 0 := (Real.log_pos (by norm_num)).ne'
    rw [etaDerivAux, Real.negMulLog, h1pu, h1mu, h1pu2, h1mpc,
      Real.log_mul (mul_ne_zero (by norm_num) hα₀.ne') h1a.ne',
      Real.log_mul (by norm_num) h1a.ne',
      Real.log_mul (by norm_num) hα₀.ne',
      Real.log_mul (by norm_num) hpc_pos.ne']
    have hu_eq : 2 * α - 1 = -u := by dsimp only [u]; ring
    rw [hu_eq]
    field_simp [hlog2]
    dsimp only [u]
    ring
  rwa [hval] at hd

/-- **Section 3.4 (`main.tex:350`)**: `∂/∂α μ̂(α) > 0` for all `0 < α < 1 / 2`. -/
theorem deriv_muHat_pos {α : ℝ} (hα₀ : 0 < α) (hα₁ : α < 1 / 2) :
    0 < deriv muHat α := by
  have hα_lt1 : α < 1 := by linarith
  set η' : ℝ := 2 * etaDerivAux (1 - 2 * α) / Real.log 2
  set hpc' : ℝ :=
    ((Real.log (1 - markovPc α) - Real.log (markovPc α)) / Real.log 2) * (2 * (2 * α - 1))
  have hd_eta : HasDerivAt markovEta η' α := hasDerivAt_markovEta hα₀ hα₁
  have hd_pc : HasDerivAt (fun x ↦ binEntropyBits (markovPc x)) hpc' α :=
    hasDerivAt_binEntropyBits_pc hα₀ hα₁
  have hd_den : HasDerivAt (fun x ↦ 1 + markovEta x - binEntropyBits (markovPc x))
      (η' - hpc') α :=
    (hd_eta.const_add (1 : ℝ)).sub hd_pc
  have hden_pos : 0 < 1 + markovEta α - binEntropyBits (markovPc α) :=
    muHat_denom_pos hα₀.le hα_lt1.le
  have hd_mu : HasDerivAt muHat
      ((η' * (1 + markovEta α - binEntropyBits (markovPc α)) -
        markovEta α * (η' - hpc')) /
        (1 + markovEta α - binEntropyBits (markovPc α)) ^ 2) α := by
    have heq : muHat = fun x ↦ markovEta x / (1 + markovEta x - binEntropyBits (markovPc x)) := by
      funext x; rfl
    rw [heq]
    exact hd_eta.div hd_den hden_pos.ne'
  rw [hd_mu.deriv]
  have hnum_eq :
      η' * (1 + markovEta α - binEntropyBits (markovPc α)) - markovEta α * (η' - hpc') =
      η' * (1 - binEntropyBits (markovPc α)) + markovEta α * hpc' := by ring
  rw [hnum_eq]
  refine div_pos ?_ (sq_pos_of_pos hden_pos)
  have hlog2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hη'_pos : 0 < η' := by
    dsimp only [η']
    exact div_pos (mul_pos (by norm_num) (etaDerivAux_pos (by linarith) (by linarith))) hlog2
  have hpc_gt : (1 / 2 : ℝ) < markovPc α := by
    rw [markovPc]; nlinarith
  have hpc_lt1 : markovPc α < 1 := by
    rw [markovPc]; nlinarith
  have h1_sub_hpc : 0 < 1 - binEntropyBits (markovPc α) :=
    sub_pos.mpr ((binEntropyBits_lt_one_iff _).mpr hpc_gt.ne')
  have hhpc'_pos : 0 < hpc' := by
    dsimp only [hpc']
    have hlog_neg : Real.log (1 - markovPc α) - Real.log (markovPc α) < 0 :=
      sub_neg.mpr (Real.log_lt_log (by linarith) (by linarith))
    have hdiv_neg : (Real.log (1 - markovPc α) - Real.log (markovPc α)) / Real.log 2 < 0 :=
      div_neg_of_neg_of_pos hlog_neg hlog2
    have hlin_neg : 2 * (2 * α - 1) < 0 := by linarith
    exact mul_pos_of_neg_of_neg hdiv_neg hlin_neg
  have hη_pos : 0 < markovEta α := by
    rw [markovEta]
    have hpc_pos : 0 < markovPc α := by linarith
    have hpa₀ : 0 ≤ markovPa α := div_nonneg (sq_nonneg α) hpc_pos.le
    have hpa₁ : markovPa α ≤ 1 := by
      rw [markovPa, div_le_one hpc_pos, markovPc]
      nlinarith [sq_nonneg (1 - α)]
    have h1 : 0 < 2 * α * (1 - α) := by nlinarith
    have h2 : 0 ≤ markovPc α * binEntropyBits (markovPa α) :=
      mul_nonneg hpc_pos.le (binEntropyBits_nonneg hpa₀ hpa₁)
    linarith
  exact add_pos (mul_pos hη'_pos h1_sub_hpc) (mul_pos hη_pos hhpc'_pos)

/-- **Section 3.4 (`main.tex:350`)**: `μ̂` is strictly increasing on `[0, 1 / 2]`. -/
theorem strictMonoOn_muHat : StrictMonoOn muHat (Set.Icc (0 : ℝ) (1 / 2)) := by
  have hcont : ContinuousOn muHat (Set.Icc (0 : ℝ) (1 / 2)) := by
    have heta_cont : ContinuousOn markovEta (Set.Icc (0 : ℝ) (1 / 2)) := by
      have hpc_cont : Continuous markovPc := by
        unfold markovPc; fun_prop
      have hpc_ne : ∀ x ∈ Set.Icc (0 : ℝ) (1 / 2), markovPc x ≠ 0 := fun x _ ↦
        (lt_of_lt_of_le (by norm_num) (markovPc_ge_half x)).ne'
      have hpa_cont : ContinuousOn markovPa (Set.Icc (0 : ℝ) (1 / 2)) := by
        unfold markovPa
        exact (continuous_pow 2).continuousOn.div hpc_cont.continuousOn hpc_ne
      have hbin_cont : Continuous binEntropyBits := by
        have heq : binEntropyBits = fun x ↦ Real.binEntropy x / Real.log 2 := by
          funext x; exact binEntropyBits_eq_div_log_two x
        rw [heq]
        exact Real.binEntropy_continuous.div_const _
      unfold markovEta
      exact ContinuousOn.add (by fun_prop)
        (hpc_cont.continuousOn.mul (hbin_cont.comp_continuousOn hpa_cont))
    have hpc_bin_cont :
        ContinuousOn (fun x ↦ binEntropyBits (markovPc x)) (Set.Icc (0 : ℝ) (1 / 2)) := by
      have hpc_cont : Continuous markovPc := by unfold markovPc; fun_prop
      have hbin_cont : Continuous binEntropyBits := by
        have heq : binEntropyBits = fun x ↦ Real.binEntropy x / Real.log 2 := by
          funext x; exact binEntropyBits_eq_div_log_two x
        rw [heq]
        exact Real.binEntropy_continuous.div_const _
      exact (hbin_cont.comp hpc_cont).continuousOn
    unfold muHat
    exact heta_cont.div (continuousOn_const.add heta_cont |>.sub hpc_bin_cont)
      fun x hx ↦ (muHat_denom_pos hx.1 (by linarith [hx.2])).ne'
  refine strictMonoOn_of_deriv_pos (convex_Icc 0 (1 / 2)) hcont ?_
  rw [interior_Icc]
  intro x hx
  exact deriv_muHat_pos hx.1 hx.2

end Papers.arxiv_2410_02964
