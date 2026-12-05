module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Gastón De Boni Rovella, Meryem Benammar,
   Tarik Benaddi, Hugo Meric, "Scalable Syndrome-based Neural Decoders for Bit-Interleaved Coded
   Modulations", arXiv:2403.02850 (v1), https://arxiv.org/abs/2403.02850. Original paper
   copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.Asymptotics.Defs
public import Mathlib.Order.Filter.AtTopBot.Defs

import Mathlib.Analysis.Asymptotics.Lemmas
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Neural Architecture Parameter Counts and Complexity Bounds (Section IV-C)

This module formalizes Section IV-C (`\label{sec:complexity}`, Eqs. (16)–(19) and Table I
`\label{tab:parameters}`) of De Boni Rovella et al. (`arXiv:2403.02850v1`) strictly inside
`namespace Papers.«arxiv-2403.02850»`:

1. **GRU-RNN parameter count (Eqs. (16)–(17))**: exact weight count `rnnDecoderWeights`,
   layer-by-layer derivation from `gruCellWeights` and `denseLayerWeights`
   (`rnnDecoderWeights_eq_sum_layers`), cast identity matching Eq. (16)
   (`rnnDecoderWeights_cast_eq`), quadratic asymptotic bound
   `Asymptotics.IsBigO` $\mathcal{O}(r^2)$ (`rnnDecoderWeights_isBigO`), and $< 0.5\%$ relative
   approximation bounds for the $(64, 32)$ and $(128, 64)$ polar codes.
2. **Transformer parameter count (Eqs. (18)–(19))**: exact weight count
   `transformerDecoderWeights`, residual decomposition (`transformerDecoderWeights_eq_approx_add`),
   and $< 2\%$ relative approximation bounds for the $(64, 32)$ and $(128, 64)$ polar codes.

## Main declarations

- `Papers.«arxiv-2403.02850».gruCellWeights`, `Papers.«arxiv-2403.02850».denseLayerWeights`,
  `Papers.«arxiv-2403.02850».sbndInputSize`
- `Papers.«arxiv-2403.02850».rnnDecoderWeights`,
  `Papers.«arxiv-2403.02850».rnnDecoderWeightsApprox`,
  `Papers.«arxiv-2403.02850».rnnDecoderWeights_eq_sum_layers`,
  `Papers.«arxiv-2403.02850».rnnDecoderWeights_isBigO`
- `Papers.«arxiv-2403.02850».transformerDecoderWeights`,
  `Papers.«arxiv-2403.02850».transformerDecoderWeightsApprox`
- `Papers.«arxiv-2403.02850».rnnDecoderWeights_relError_polar64_32`,
  `Papers.«arxiv-2403.02850».rnnDecoderWeights_relError_polar128_64`,
  `Papers.«arxiv-2403.02850».transformerDecoderWeights_relError_polar64_32`,
  `Papers.«arxiv-2403.02850».transformerDecoderWeights_relError_polar128_64`

## Source correspondence

From `ICMLCN_v2.tex` (`arXiv:2403.02850v1`):
- Section IV-C (`\label{sec:complexity}`), Eqs. (16)–(19), line 306, and Table I
  (`\label{tab:parameters}`).
-/

@[expose] public section

open Asymptotics Filter

namespace Papers.arxiv_2403_02850

section Complexity

/-- Number of trainable weights (including biases) in a GRU cell with `nI` inputs and `nO`
outputs: $3(n_o^2 + n_i n_o + n_o)$. -/
def gruCellWeights (nI nO : ℕ) : ℕ := 3 * (nO ^ 2 + nI * nO + nO)

@[simp, grind =]
theorem gruCellWeights_def (nI nO : ℕ) :
    gruCellWeights nI nO = 3 * (nO ^ 2 + nI * nO + nO) := rfl

/-- Number of trainable weights (including biases) in a dense layer with `nI` inputs and `nO`
outputs: $n_i n_o + n_o$. -/
def denseLayerWeights (nI nO : ℕ) : ℕ := nI * nO + nO

@[simp, grind =]
theorem denseLayerWeights_def (nI nO : ℕ) :
    denseLayerWeights nI nO = nI * nO + nO := rfl

/-- Size $r \triangleq 2n - k$ of the SBND input vector
$[|\boldsymbol{l}|, \mathrm{H}\boldsymbol{l}^b]$. -/
def sbndInputSize (n k : ℕ) : ℕ := 2 * n - k

@[simp, grind =]
theorem sbndInputSize_def (n k : ℕ) : sbndInputSize n k = 2 * n - k := rfl

theorem sbndInputSize_eq_add (n k : ℕ) (h : k ≤ n) : sbndInputSize n k = n + (n - k) := by
  rw [sbndInputSize_def]; omega

/-- Exact total number of weights $\mathds{W}_{\mathrm{RNN}}$ of the $d_l$-layer GRU-based SBND
with scaling factor $\alpha$, SBND input size $r = 2n - k$, and message length $k$. -/
def rnnDecoderWeights (dL α r k : ℕ) : ℕ :=
  3 * (2 * dL - 1) * α ^ 2 * r ^ 2 + 3 * (r + dL) * α * r + k * α * r + k

@[simp, grind =]
theorem rnnDecoderWeights_def (dL α r k : ℕ) :
    rnnDecoderWeights dL α r k =
      3 * (2 * dL - 1) * α ^ 2 * r ^ 2 + 3 * (r + dL) * α * r + k * α * r + k := rfl

/-- Leading-order quadratic approximation $\mathds{W}_{\mathrm{RNN,approx}} =
3((2d_l - 1)\alpha^2 + \alpha) r^2$. -/
def rnnDecoderWeightsApprox (dL α r : ℕ) : ℕ := 3 * ((2 * dL - 1) * α ^ 2 + α) * r ^ 2

@[simp, grind =]
theorem rnnDecoderWeightsApprox_def (dL α r : ℕ) :
    rnnDecoderWeightsApprox dL α r = 3 * ((2 * dL - 1) * α ^ 2 + α) * r ^ 2 := rfl

/-- Layer-sum derivation of `rnnDecoderWeights` for depth $d_l \ge 1$. -/
theorem rnnDecoderWeights_eq_sum_layers (dL α r k : ℕ) (hdL : 1 ≤ dL) :
    gruCellWeights r (α * r) + (dL - 1) * gruCellWeights (α * r) (α * r) +
      denseLayerWeights (α * r) k = rnnDecoderWeights dL α r k := by
  rcases Nat.exists_eq_add_of_le hdL with ⟨m, rfl⟩
  simp only [gruCellWeights_def, denseLayerWeights_def, rnnDecoderWeights_def,
    Nat.add_sub_cancel_left]
  have hsub : 2 * (1 + m) - 1 = 2 * m + 1 := by omega
  rw [hsub]; ring

/-- Cast identity
$\mathds{W}_{\mathrm{RNN}} = 3(2d_l - 1)\alpha^2 r^2 + 3(r + d_l + k/3)\alpha r + k$. -/
theorem rnnDecoderWeights_cast_eq (dL α r k : ℕ) (hdL : 1 ≤ dL) :
    (rnnDecoderWeights dL α r k : ℝ) =
      3 * (2 * (dL : ℝ) - 1) * (α : ℝ) ^ 2 * (r : ℝ) ^ 2 +
        3 * ((r : ℝ) + (dL : ℝ) + (k : ℝ) / 3) * (α : ℝ) * (r : ℝ) + (k : ℝ) := by
  have h2dL : (1 : ℕ) ≤ 2 * dL := by omega
  simp only [rnnDecoderWeights_def, Nat.cast_add, Nat.cast_mul, Nat.cast_pow,
    Nat.cast_sub h2dL, Nat.cast_ofNat, Nat.cast_one]
  ring

/-- Asymptotic complexity bound: for fixed network depth $d_l$, scaling factor $\alpha$, and
message length $k$, the RNN decoder weight count grows as $\mathcal{O}(r^2)$ as $r \to \infty$.
-/
theorem rnnDecoderWeights_isBigO (dL α k : ℕ) :
    (fun r : ℕ ↦ (rnnDecoderWeights dL α r k : ℝ)) =O[atTop] (fun r : ℕ ↦ (r : ℝ) ^ 2) := by
  let C : ℝ := 3 * (2 * (dL : ℝ)) * (α : ℝ) ^ 2 + 3 * (α : ℝ) +
    3 * (dL : ℝ) * (α : ℝ) + (k : ℝ) * (α : ℝ) + (k : ℝ)
  refine isBigO_iff.mpr ⟨C, Filter.eventually_atTop.mpr ⟨1, fun r hr ↦ ?_⟩⟩
  have hr1 : (1 : ℝ) ≤ (r : ℝ) := by exact_mod_cast hr
  have hr_sq : (1 : ℝ) ≤ (r : ℝ) ^ 2 := by nlinarith
  have hr_le : (r : ℝ) ≤ (r : ℝ) ^ 2 := by nlinarith
  have hw0 : (0 : ℝ) ≤ (rnnDecoderWeights dL α r k : ℝ) := Nat.cast_nonneg _
  rw [Real.norm_of_nonneg hw0, Real.norm_of_nonneg (by positivity)]
  have hsub : ((2 * dL - 1 : ℕ) : ℝ) ≤ 2 * (dL : ℝ) := by
    exact_mod_cast Nat.sub_le (2 * dL) 1
  simp only [rnnDecoderWeights_def, Nat.cast_add, Nat.cast_mul, Nat.cast_pow, Nat.cast_ofNat]
  have h1 : 3 * ((2 * dL - 1 : ℕ) : ℝ) * (α : ℝ) ^ 2 * (r : ℝ) ^ 2 ≤
      3 * (2 * (dL : ℝ)) * (α : ℝ) ^ 2 * (r : ℝ) ^ 2 := by
    gcongr
  have h2 : 3 * ((r : ℝ) + (dL : ℝ)) * (α : ℝ) * (r : ℝ) =
      3 * (α : ℝ) * (r : ℝ) ^ 2 + 3 * (dL : ℝ) * (α : ℝ) * (r : ℝ) := by ring
  have h3 : (3 * (dL : ℝ) * (α : ℝ)) * (r : ℝ) ≤ (3 * (dL : ℝ) * (α : ℝ)) * (r : ℝ) ^ 2 :=
    mul_le_mul_of_nonneg_left hr_le (by positivity)
  have h4 : ((k : ℝ) * (α : ℝ)) * (r : ℝ) ≤ ((k : ℝ) * (α : ℝ)) * (r : ℝ) ^ 2 :=
    mul_le_mul_of_nonneg_left hr_le (by positivity)
  have h5 : (k : ℝ) ≤ (k : ℝ) * (r : ℝ) ^ 2 := le_mul_of_one_le_right (Nat.cast_nonneg _) hr_sq
  have hC : C * (r : ℝ) ^ 2 =
      3 * (2 * (dL : ℝ)) * (α : ℝ) ^ 2 * (r : ℝ) ^ 2 + 3 * (α : ℝ) * (r : ℝ) ^ 2 +
        3 * (dL : ℝ) * (α : ℝ) * (r : ℝ) ^ 2 + (k : ℝ) * (α : ℝ) * (r : ℝ) ^ 2 +
        (k : ℝ) * (r : ℝ) ^ 2 := by
    simp only [C]; ring
  linarith

theorem rnnDecoderWeights_polar64_32 :
    rnnDecoderWeights 5 5 (sbndInputSize 64 32) 32 = 6381632 := by decide

theorem rnnDecoderWeightsApprox_polar64_32 :
    rnnDecoderWeightsApprox 5 5 (sbndInputSize 64 32) = 6359040 := by decide

/-- Relative error $< 0.5\%$ for $(64, 32)$ polar code RNN weight approximation. -/
theorem rnnDecoderWeights_relError_polar64_32 :
    |((rnnDecoderWeights 5 5 (sbndInputSize 64 32) 32 : ℕ) : ℝ) -
      ((rnnDecoderWeightsApprox 5 5 (sbndInputSize 64 32) : ℕ) : ℝ)| /
      ((rnnDecoderWeights 5 5 (sbndInputSize 64 32) 32 : ℕ) : ℝ) < 5 / 1000 := by
  rw [rnnDecoderWeights_polar64_32, rnnDecoderWeightsApprox_polar64_32]; norm_num

theorem rnnDecoderWeights_polar128_64 :
    rnnDecoderWeights 5 5 (sbndInputSize 128 64) 64 = 25512064 := by decide

theorem rnnDecoderWeightsApprox_polar128_64 :
    rnnDecoderWeightsApprox 5 5 (sbndInputSize 128 64) = 25436160 := by decide

/-- Relative error $< 0.5\%$ for $(128, 64)$ polar code RNN weight approximation. -/
theorem rnnDecoderWeights_relError_polar128_64 :
    |((rnnDecoderWeights 5 5 (sbndInputSize 128 64) 64 : ℕ) : ℝ) -
      ((rnnDecoderWeightsApprox 5 5 (sbndInputSize 128 64) : ℕ) : ℝ)| /
      ((rnnDecoderWeights 5 5 (sbndInputSize 128 64) 64 : ℕ) : ℝ) < 5 / 1000 := by
  rw [rnnDecoderWeights_polar128_64, rnnDecoderWeightsApprox_polar128_64]; norm_num

/-- Exact total number of weights $\mathds{W}_{\mathrm{T}}$ of the Transformer-based SBND. -/
def transformerDecoderWeights (nLayers dE r k : ℕ) : ℕ :=
  12 * nLayers * dE ^ 2 + (13 * nLayers + r + 3) * dE + (r + 1) * k + 1

@[simp, grind =]
theorem transformerDecoderWeights_def (nLayers dE r k : ℕ) :
    transformerDecoderWeights nLayers dE r k =
      12 * nLayers * dE ^ 2 + (13 * nLayers + r + 3) * dE + (r + 1) * k + 1 := rfl

/-- Code-size-independent approximation $\mathds{W}_{\mathrm{T,approx}} = 12 N d_e^2 + 13 N d_e$.
-/
def transformerDecoderWeightsApprox (nLayers dE : ℕ) : ℕ :=
  12 * nLayers * dE ^ 2 + 13 * nLayers * dE

@[simp, grind =]
theorem transformerDecoderWeightsApprox_def (nLayers dE : ℕ) :
    transformerDecoderWeightsApprox nLayers dE = 12 * nLayers * dE ^ 2 + 13 * nLayers * dE := rfl

theorem transformerDecoderWeights_eq_approx_add (nLayers dE r k : ℕ) :
    transformerDecoderWeights nLayers dE r k =
      transformerDecoderWeightsApprox nLayers dE + ((r + 3) * dE + (r + 1) * k + 1) := by
  simp only [transformerDecoderWeights_def, transformerDecoderWeightsApprox_def]; ring

theorem transformerDecoderWeights_polar64_32 :
    transformerDecoderWeights 10 128 (sbndInputSize 64 32) 32 = 1998497 := by decide

theorem transformerDecoderWeightsApprox_table1 :
    transformerDecoderWeightsApprox 10 128 = 1982720 := by decide

/-- Relative error $< 2\%$ for $(64, 32)$ polar code Transformer weight approximation. -/
theorem transformerDecoderWeights_relError_polar64_32 :
    |((transformerDecoderWeights 10 128 (sbndInputSize 64 32) 32 : ℕ) : ℝ) -
      ((transformerDecoderWeightsApprox 10 128 : ℕ) : ℝ)| /
      ((transformerDecoderWeights 10 128 (sbndInputSize 64 32) 32 : ℕ) : ℝ) < 2 / 100 := by
  rw [transformerDecoderWeights_polar64_32, transformerDecoderWeightsApprox_table1]; norm_num

theorem transformerDecoderWeights_polar128_64 :
    transformerDecoderWeights 10 128 (sbndInputSize 128 64) 64 = 2020033 := by decide

/-- Relative error $< 2\%$ for $(128, 64)$ polar code Transformer weight approximation. -/
theorem transformerDecoderWeights_relError_polar128_64 :
    |((transformerDecoderWeights 10 128 (sbndInputSize 128 64) 64 : ℕ) : ℝ) -
      ((transformerDecoderWeightsApprox 10 128 : ℕ) : ℝ)| /
      ((transformerDecoderWeights 10 128 (sbndInputSize 128 64) 64 : ℕ) : ℝ) < 2 / 100 := by
  rw [transformerDecoderWeights_polar128_64, transformerDecoderWeightsApprox_table1]; norm_num

end Complexity

end Papers.arxiv_2403_02850
