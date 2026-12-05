module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Leon Kempen, Johan Pouwelse, "Offline
   Digital Euro: a Minimum Viable CBDC using Groth-Sahai proofs", arXiv:2407.13776,
   https://arxiv.org/abs/2407.13776. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

import Mathlib.Tactic.Ring

/-!
# Digital Euro Size and Efficiency Analysis

Formalizes Section 6.6 (Equation 5, `sizeequation`) and Section 7.3 (Table 1,
`tab:groupElementSizes`) of Leon Kempen and Johan Pouwelse, "Offline Digital Euro: a Minimum
Viable CBDC using Groth-Sahai proofs" (`arXiv:2407.13776`).

Each Groth–Sahai proof stores 4 elements of `G₁` (`c₁, c₂, θ₁, θ₂`), 4 elements of `G₂`
(`d₁, d₂, π₁, π₂`), and optionally 1 target element of `G_T` (`T`).

## Main definitions

* `gsProofSize`: byte/element size of a single Groth–Sahai proof (`4 |G₁| + 4 |G₂| + |G_T|`, or
  `4 |G₁| + 4 |G₂|` when `T` is omitted).
* `digitalEuroSize`: serialized size of a digital euro `(SN, θ₁, σ, GS)` after `n` transactions.

## Main results

* `digitalEuroSize_symmetric_withTarget`: Equation 5 (`size = |SN| + |G| + |σ| + n · 9 |G|`).
* `digitalEuroSize_symmetric_withoutTarget`: omitted-target variant (`8 |G|` per transaction).
* `digitalEuroSize_succ`: exact constant linear growth per transaction (§7.3).
* `table1_typeA_size`, `table1_typeE_size`, `table1_typeF_size`, `table1_size_ordering`:
  exact Table 1 values (`1152`, `2304`, `720` bytes) and ordering `Type F < Type A < Type E`.
-/

public section

namespace Papers.arxiv_2407_13776

/-- Byte size of a single Groth–Sahai transaction proof (§6.6 & §7.3): 4 elements of `G₁`,
4 elements of `G₂`, plus `gTSize` when the target `T` is explicitly stored. -/
def gsProofSize (g1Size g2Size gTSize : ℕ) (includeTarget : Bool) : ℕ :=
  4 * g1Size + 4 * g2Size + if includeTarget then gTSize else 0

/-- Byte size of a digital euro `(SN, θ₁, σ, GS)` after `n` transactions (§6.6, Eq. 5). -/
def digitalEuroSize (snSize sigSize g1Size g2Size gTSize n : ℕ) (includeTarget : Bool) : ℕ :=
  snSize + g1Size + sigSize + n * gsProofSize g1Size g2Size gTSize includeTarget

/-- **Equation 5 (`sizeequation`, §6.6)**: for a symmetric pairing (`|G₁| = |G₂| = |G_T| = |G|`)
with explicit targets `T`, the digital euro size after `n` transactions is
`|SN| + |G| + |σ| + n · 9 |G|`. -/
theorem digitalEuroSize_symmetric_withTarget (snSize sigSize gSize n : ℕ) :
    digitalEuroSize snSize sigSize gSize gSize gSize n true =
      snSize + gSize + sigSize + n * (9 * gSize) := by
  unfold digitalEuroSize gsProofSize
  simp only [↓reduceIte]
  ring

/-- **Size optimization without explicit target (§6.6)**: omitting `T` (recomputable from the
previous proof) reduces symmetric-pairing growth to `8 |G|` per transaction. -/
theorem digitalEuroSize_symmetric_withoutTarget (snSize sigSize gSize n : ℕ) :
    digitalEuroSize snSize sigSize gSize gSize gSize n false =
      snSize + gSize + sigSize + n * (8 * gSize) := by
  unfold digitalEuroSize gsProofSize
  simp only [Bool.false_eq_true, ↓reduceIte]
  ring

/-- **Linear growth per transaction (§7.3)**: each additional transaction increases the digital euro
size by a constant `gsProofSize g1Size g2Size gTSize includeTarget`. -/
theorem digitalEuroSize_succ (snSize sigSize g1Size g2Size gTSize n : ℕ) (includeTarget : Bool) :
    digitalEuroSize snSize sigSize g1Size g2Size gTSize (n + 1) includeTarget =
      digitalEuroSize snSize sigSize g1Size g2Size gTSize n includeTarget +
        gsProofSize g1Size g2Size gTSize includeTarget := by
  unfold digitalEuroSize
  ring

/-- **Table 1 (`tab:groupElementSizes`, §7.3), Type A**: `|G₁| = |G₂| = |G_T| = 128` bytes gives
`|GS| = 1152` bytes. -/
theorem table1_typeA_size : gsProofSize 128 128 128 true = 1152 := by
  rfl

/-- **Table 1 (`tab:groupElementSizes`, §7.3), Type E**: `|G₁| = |G₂| = |G_T| = 256` bytes gives
`|GS| = 2304` bytes. -/
theorem table1_typeE_size : gsProofSize 256 256 256 true = 2304 := by
  rfl

/-- **Table 1 (`tab:groupElementSizes`, §7.3), Type F (BN-curve)**: `|G₁| = 40`, `|G₂| = 80`,
`|G_T| = 240` bytes gives `|GS| = 720` bytes. -/
theorem table1_typeF_size : gsProofSize 40 80 240 true = 720 := by
  rfl

/-- **Table 1 size comparison (§7.3)**: asymmetric Type F proofs are strictly smaller than symmetric
Type A proofs, which are strictly smaller than symmetric Type E proofs. -/
theorem table1_size_ordering :
    gsProofSize 40 80 240 true < gsProofSize 128 128 128 true ∧
      gsProofSize 128 128 128 true < gsProofSize 256 256 256 true := by
  decide

end Papers.arxiv_2407_13776

end
