module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Guangwu Xu, Yanze Yang, Yiran Jia, "A CRT
   Framework for Montgomery-Type Modular Reduction", arXiv:2402.00675,
   https://arxiv.org/abs/2402.00675. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2402_00675.FFT
public import Papers.arxiv_2402_00675.MontgomeryCRT
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Modified Plantard Reduction and NTT Butterfly Operations (`arXiv:2402.00675`, Sections 2.3 & 4)

This module formalizes the butterfly operations from Section 2.3 and Section 4 of
`arXiv:2402.00675`, together with Table 1 cryptographic parameter validity and non-degenerate
joint non-vacuity witnesses:

* **Modified Plantard Algorithm** (Algorithm 4.1 `\label{alg-ModifiedPlantard}`,
  `main.tex:791-804`; Proposition 4.1 `\label{ModifiedPlantard}`, `main.tex:807-845`):
  `modifiedPlantardRedc`, `modifiedPlantard_correct`, `modifiedPlantard_correct_prescaled`.
* **Improved Butterfly Operation for NTT** (Algorithm 4.2 `\label{alg-newntt}`,
  `main.tex:853-869`):
  `newNTTButterfly`, `newNTTButterfly_correct`, `newNTTButterfly_correct_prescaled`.
* **Improved Butterfly Operation for INTT** (Algorithm 4.3 `\label{alg-newintt}`,
  `main.tex:878-894`):
  `newINTTButterfly`, `newINTTButterfly_correct`, `newINTTButterfly_correct_prescaled`.
* **Literature Butterfly Operations** (Section 2.3):
  - NTL / Shoup butterfly (Algorithm 2.7 `\label{alg-NTL}`, `main.tex:448-473`):
    `ntlButterfly`, `ntlButterfly_correct`.
  - Harvey butterfly (Algorithm 2.8 `\label{alg-Harvey}`, `main.tex:484-505`):
    `harveyButterfly`, `harveyButterfly_correct`.
  - Scott butterfly (Algorithm 2.9 `\label{alg-Scott}`, `main.tex:514-534`):
    `scottButterfly`, `scottButterfly_correct`.
* **Table 1 Parameter Validity & Non-Vacuity Witnesses** (`main.tex:908-926`):
  `falcon_512_params_valid`, `falcon_1024_params_valid`, `kyber_256_params_valid`,
  and `headline_theorems_nonvacuous`.
-/

public section

namespace Papers.arxiv_2402_00675

private theorem coprime_pow_two_of_odd' {p : ℕ} (hp : Odd p) (k : ℕ) : p.Coprime (2 ^ k) :=
  (Nat.coprime_two_right.mpr hp).pow_right k

private theorem modifiedPlantard_bound {n l p W T : ℕ} (hp : 1 < p) (hln : l + 2 ≤ n)
    (hp_lt : p < 2 ^ (n - l - 2)) (hW : W < p) (hT : T < 2 ^ l * p) :
    0 < n ∧ W * T + 2 ^ n * p < 2 ^ (2 * n) := by
  have hn_pos : 0 < n := by omega
  have h4lp : 4 * 2 ^ l * p < 2 ^ n := by
    have hmul := Nat.mul_lt_mul_of_pos_left hp_lt (pow_pos two_pos (l + 2))
    have hpow : 2 ^ (l + 2) * 2 ^ (n - l - 2) = 2 ^ n := by
      rw [← pow_add]
      congr 1
      omega
    have h4 : 2 ^ (l + 2) = 4 * 2 ^ l := by
      rw [pow_add]
      ring
    rw [hpow, h4] at hmul
    exact hmul
  have h1le : 1 ≤ 2 ^ l := Nat.one_le_pow l 2 two_pos
  have h4p : 4 * p < 2 ^ n := by nlinarith
  have hWT : W * T < 2 ^ l * p * p := by
    calc
      W * T ≤ (p - 1) * (2 ^ l * p) := Nat.mul_le_mul (by omega) hT.le
      _ < p * (2 ^ l * p) := Nat.mul_lt_mul_of_pos_right (by omega) (by positivity)
      _ = 2 ^ l * p * p := by ring
  have hWT_lt : W * T < 2 ^ n * p := by nlinarith
  have h2n_sq : 2 ^ (2 * n) = 2 ^ n * 2 ^ n := by rw [two_mul, pow_add]
  have hsum : W * T + 2 ^ n * p < 2 ^ (2 * n) := by
    rw [h2n_sq]
    nlinarith
  exact ⟨hn_pos, hsum⟩

private theorem prescaled_plantard_modEq {n p W W₀ T : ℕ} (hp_odd : Odd p)
    (hW : (W : ℤ) ≡ -((W₀ : ℤ) * (2 ^ (2 * n) : ℤ)) [ZMOD (p : ℤ)]) :
    -(((W * T : ℕ) : ℤ) * (modInv (2 ^ (2 * n)) p : ℤ)) ≡ (W₀ : ℤ) * (T : ℤ) [ZMOD (p : ℤ)] := by
  have hcop : (2 ^ (2 * n)).Coprime p := (coprime_pow_two_of_odd' hp_odd (2 * n)).symm
  have hinv : (2 ^ (2 * n) : ℤ) * (modInv (2 ^ (2 * n)) p : ℤ) ≡ 1 [ZMOD (p : ℤ)] :=
    mul_modInv_modEq_int hcop
  have h1 : (W : ℤ) * (T : ℤ) * (modInv (2 ^ (2 * n)) p : ℤ) ≡
      (-((W₀ : ℤ) * (2 ^ (2 * n) : ℤ))) * (T : ℤ) * (modInv (2 ^ (2 * n)) p : ℤ)
      [ZMOD (p : ℤ)] :=
    (hW.mul_right (T : ℤ)).mul_right (modInv (2 ^ (2 * n)) p : ℤ)
  have h2 : -(((W * T : ℕ) : ℤ) * (modInv (2 ^ (2 * n)) p : ℤ)) ≡
      (W₀ : ℤ) * (T : ℤ) * ((2 ^ (2 * n) : ℤ) * (modInv (2 ^ (2 * n)) p : ℤ)) [ZMOD (p : ℤ)] := by
    push_cast
    simpa [mul_assoc, mul_left_comm, mul_comm] using h1.neg
  have h3 : (W₀ : ℤ) * (T : ℤ) * ((2 ^ (2 * n) : ℤ) * (modInv (2 ^ (2 * n)) p : ℤ)) ≡
      (W₀ : ℤ) * (T : ℤ) * 1 [ZMOD (p : ℤ)] := hinv.mul_left ((W₀ : ℤ) * (T : ℤ))
  simpa [mul_one] using h2.trans h3

/-! ### Modified Plantard Algorithm (Algorithm 4.1 & Proposition 4.1) -/

/-- **Algorithm 4.1** (`\label{alg-ModifiedPlantard}`, `main.tex:791-804`): Modified Plantard
modular multiplication algorithm (branch-free: returns `⌊((⌊(WTμ mod 2^(2n)) / 2^n⌋ + 1) p) / 2^n⌋`
directly in `[0, p)`). -/
@[expose] def modifiedPlantardRedc (n p W T : ℕ) : ℕ :=
  plantardRedcRaw n p W T

/-- **Proposition 4.1** (`\label{ModifiedPlantard}`, eq. `\label{MPeq}`, `main.tex:807-845`):
correctness of **Algorithm 4.1**.
For odd `p > 1`, `l + 2 ≤ n`, `p < 2 ^ (n - l - 2)`, `0 ≤ W < p`, and `0 ≤ T < 2 ^ l * p`,
`r = modifiedPlantardRedc n p W T` equals the exact CRT quotient `(h * p - W * T) / 2 ^ (2 * n)`
and satisfies `r ≡ -W * T * (2 ^ (2 * n))⁻¹ [ZMOD p]` and `0 ≤ r < p`. -/
theorem modifiedPlantard_correct {n l p W T : ℕ} (hp_odd : Odd p) (hp : 1 < p)
    (hln : l + 2 ≤ n) (hp_lt : p < 2 ^ (n - l - 2)) (hW : W < p) (hT : T < 2 ^ l * p) :
    let R := 2 ^ (2 * n)
    let h := W * T * modInv p R % R
    (modifiedPlantardRedc n p W T : ℤ) = ((h : ℤ) * (p : ℤ) - ((W * T : ℕ) : ℤ)) / (R : ℤ) ∧
      (modifiedPlantardRedc n p W T : ℤ) ≡
        -(((W * T : ℕ) : ℤ) * (modInv R p : ℤ)) [ZMOD (p : ℤ)] ∧
      modifiedPlantardRedc n p W T < p := by
  obtain ⟨hn_pos, hbound⟩ := modifiedPlantard_bound hp hln hp_lt hW hT
  obtain ⟨_, heq, hmod, hlt⟩ := plantard_crt_quotient_spec hp_odd hp hn_pos hbound
  exact ⟨heq, hmod, hlt⟩

/-- Pre-scaled twiddle-factor form of **Proposition 4.1**: when `W ≡ -W₀ * 2^(2n) [ZMOD p]`,
`modifiedPlantardRedc n p W T ≡ W₀ * T [ZMOD p]` and `modifiedPlantardRedc n p W T < p`. -/
theorem modifiedPlantard_correct_prescaled {n l p W W₀ T : ℕ} (hp_odd : Odd p) (hp : 1 < p)
    (hln : l + 2 ≤ n) (hp_lt : p < 2 ^ (n - l - 2)) (hW : W < p) (hT : T < 2 ^ l * p)
    (hW_scale : (W : ℤ) ≡ -((W₀ : ℤ) * (2 ^ (2 * n) : ℤ)) [ZMOD (p : ℤ)]) :
    (modifiedPlantardRedc n p W T : ℤ) ≡ (W₀ : ℤ) * (T : ℤ) [ZMOD (p : ℤ)] ∧
      modifiedPlantardRedc n p W T < p := by
  obtain ⟨_, hmod, hlt⟩ := modifiedPlantard_correct hp_odd hp hln hp_lt hW hT
  exact ⟨hmod.trans (prescaled_plantard_modEq hp_odd hW_scale), hlt⟩

/-! ### Improved Butterfly Operation for NTT (Algorithm 4.2) -/

/-- **Algorithm 4.2** (`\label{alg-newntt}`, `main.tex:853-869`): Improved forward butterfly
operation for NTT integrating **Algorithm 4.1** (`modifiedPlantardRedc`) with correction `p`
(`X' = X + r`, `Y' = X - r + p`). -/
@[expose] def newNTTButterfly (n p W X Y : ℕ) : ℕ × ℕ :=
  let r := modifiedPlantardRedc n p W Y
  (X + r, X + p - r)

/-- Correctness of **Algorithm 4.2** (`\label{alg-newntt}`, `main.tex:853-873`):
for odd `p > 1`, `1 ≤ l`, `l + 2 ≤ n`, `p < 2 ^ (n - l - 2)`, `W < p`, and
`X, Y < 2 ^ (l - 1) * p` (i.e., `< 2^l * p / 2`), the outputs `(X', Y')` satisfy:
1. `X' ≡ X + (-W * Y * (2^(2n))⁻¹) [ZMOD p]` and `0 ≤ X' < 2 ^ l * p`,
2. `Y' ≡ X - (-W * Y * (2^(2n))⁻¹) [ZMOD p]` and `0 ≤ Y' < 2 ^ l * p`. -/
theorem newNTTButterfly_correct {n l p W X Y : ℕ} (hp_odd : Odd p) (hp : 1 < p)
    (hl : 1 ≤ l) (hln : l + 2 ≤ n) (hp_lt : p < 2 ^ (n - l - 2)) (hW : W < p)
    (hX : X < 2 ^ (l - 1) * p) (hY : Y < 2 ^ (l - 1) * p) :
    let (X', Y') := newNTTButterfly n p W X Y
    (X' : ℤ) ≡ (X : ℤ) + -(((W * Y : ℕ) : ℤ) * (modInv (2 ^ (2 * n)) p : ℤ)) [ZMOD (p : ℤ)] ∧
      X' < 2 ^ l * p ∧
      (Y' : ℤ) ≡ (X : ℤ) - -(((W * Y : ℕ) : ℤ) * (modInv (2 ^ (2 * n)) p : ℤ)) [ZMOD (p : ℤ)] ∧
      Y' < 2 ^ l * p := by
  have hpow : 2 ^ l = 2 * 2 ^ (l - 1) := by
    conv_lhs => rw [show l = (l - 1) + 1 by omega, pow_succ']
  have h1le : 1 ≤ 2 ^ (l - 1) := Nat.one_le_pow (l - 1) 2 two_pos
  have hY_lt : Y < 2 ^ l * p := by rw [hpow]; nlinarith
  obtain ⟨_, hr_mod, hr_lt⟩ := modifiedPlantard_correct hp_odd hp hln hp_lt hW hY_lt
  set r : ℕ := modifiedPlantardRedc n p W Y
  dsimp only [newNTTButterfly]
  have hX'_mod : ((X + r : ℕ) : ℤ) ≡
      (X : ℤ) + -(((W * Y : ℕ) : ℤ) * (modInv (2 ^ (2 * n)) p : ℤ)) [ZMOD (p : ℤ)] := by
    push_cast
    exact hr_mod.add_left (X : ℤ)
  have hX'_lt : X + r < 2 ^ l * p := by
    rw [hpow]
    nlinarith
  have hY'_cast : ((X + p - r : ℕ) : ℤ) = (X : ℤ) - (r : ℤ) + (p : ℤ) := by
    have hle : r ≤ X + p := by omega
    have hsub := Nat.cast_sub (R := ℤ) hle
    push_cast at hsub ⊢
    linarith
  have hY'_mod : ((X + p - r : ℕ) : ℤ) ≡
      (X : ℤ) - -(((W * Y : ℕ) : ℤ) * (modInv (2 ^ (2 * n)) p : ℤ)) [ZMOD (p : ℤ)] := by
    rw [hY'_cast]
    have hp0 : (p : ℤ) ≡ 0 [ZMOD (p : ℤ)] := Int.modEq_zero_iff_dvd.mpr dvd_rfl
    have hsub := hr_mod.sub_left (X : ℤ)
    simpa [add_zero] using hsub.add hp0
  have hY'_lt : X + p - r < 2 ^ l * p := by
    rw [hpow]
    nlinarith
  exact ⟨hX'_mod, hX'_lt, hY'_mod, hY'_lt⟩

/-- Pre-scaled twiddle-factor form of **Algorithm 4.2**:
when `W` is the Plantard-encoded root of unity `(W : ℤ) ≡ -(W₀ * 2^(2n)) [ZMOD p]`,
the outputs satisfy `X' ≡ X + W₀ * Y [ZMOD p]`, `Y' ≡ X - W₀ * Y [ZMOD p]`,
and `X', Y' < 2 ^ l * p`. -/
theorem newNTTButterfly_correct_prescaled {n l p W W₀ X Y : ℕ} (hp_odd : Odd p) (hp : 1 < p)
    (hl : 1 ≤ l) (hln : l + 2 ≤ n) (hp_lt : p < 2 ^ (n - l - 2)) (hW : W < p)
    (hX : X < 2 ^ (l - 1) * p) (hY : Y < 2 ^ (l - 1) * p)
    (hW_scale : (W : ℤ) ≡ -((W₀ : ℤ) * (2 ^ (2 * n) : ℤ)) [ZMOD (p : ℤ)]) :
    let (X', Y') := newNTTButterfly n p W X Y
    (X' : ℤ) ≡ (X : ℤ) + (W₀ : ℤ) * (Y : ℤ) [ZMOD (p : ℤ)] ∧
      X' < 2 ^ l * p ∧
      (Y' : ℤ) ≡ (X : ℤ) - (W₀ : ℤ) * (Y : ℤ) [ZMOD (p : ℤ)] ∧
      Y' < 2 ^ l * p := by
  obtain ⟨hX_mod, hX_lt, hY_mod, hY_lt⟩ :=
    newNTTButterfly_correct hp_odd hp hl hln hp_lt hW hX hY
  have hsc := prescaled_plantard_modEq (T := Y) hp_odd hW_scale
  exact ⟨hX_mod.trans (hsc.add_left (X : ℤ)), hX_lt, hY_mod.trans (hsc.sub_left (X : ℤ)), hY_lt⟩

/-! ### Improved Butterfly Operation for INTT (Algorithm 4.3) -/

/-- **Algorithm 4.3** (`\label{alg-newintt}`, `main.tex:878-894`): Improved backward butterfly
operation for INTT at loop depth `layer ∈ {1, …, l}`, computing
`X' = X + Y` and `Y' = modifiedPlantardRedc n p W' (X - Y + 2^(layer - 1) * p)`. -/
@[expose] def newINTTButterfly (n layer p W' X Y : ℕ) : ℕ × ℕ :=
  let X' := X + Y
  let T := X + 2 ^ (layer - 1) * p - Y
  (X', modifiedPlantardRedc n p W' T)

/-- Correctness of **Algorithm 4.3** (`\label{alg-newintt}`, `main.tex:878-898`):
at loop depth `1 ≤ layer ≤ l` with `l + 2 ≤ n`, `p < 2 ^ (n - l - 2)`, `W' < p`, and loop-invariant
inputs `X, Y < 2 ^ (layer - 1) * p` (in particular at `layer = l`, `X, Y < 2^l * p / 2`),
the outputs `(X', Y')` satisfy:
1. `X' ≡ X + Y [ZMOD p]` and `X' < 2 ^ layer * p ≤ 2 ^ l * p`,
2. `Y' ≡ -W' * (X - Y) * (2^(2n))⁻¹ [ZMOD p]` and `Y' < p`. -/
theorem newINTTButterfly_correct {n l layer p W' X Y : ℕ} (hp_odd : Odd p) (hp : 1 < p)
    (hlayer_lo : 1 ≤ layer) (hlayer_hi : layer ≤ l) (hln : l + 2 ≤ n)
    (hp_lt : p < 2 ^ (n - l - 2)) (hW' : W' < p)
    (hX : X < 2 ^ (layer - 1) * p) (hY : Y < 2 ^ (layer - 1) * p) :
    let (X', Y') := newINTTButterfly n layer p W' X Y
    (X' : ℤ) ≡ (X : ℤ) + (Y : ℤ) [ZMOD (p : ℤ)] ∧
      X' < 2 ^ layer * p ∧ X' < 2 ^ l * p ∧
      (Y' : ℤ) ≡ -((W' : ℤ) * ((X : ℤ) - (Y : ℤ)) * (modInv (2 ^ (2 * n)) p : ℤ))
        [ZMOD (p : ℤ)] ∧
      Y' < p := by
  have hpow_layer : 2 ^ layer = 2 * 2 ^ (layer - 1) := by
    conv_lhs => rw [show layer = (layer - 1) + 1 by omega, pow_succ']
  have hpow_le : 2 ^ layer ≤ 2 ^ l := Nat.pow_le_pow_right two_pos hlayer_hi
  set T : ℕ := X + 2 ^ (layer - 1) * p - Y
  have hT_lt_layer : T < 2 ^ layer * p := by
    dsimp only [T]
    rw [hpow_layer, mul_assoc]
    omega
  have hT_lt : T < 2 ^ l * p := lt_of_lt_of_le hT_lt_layer (Nat.mul_le_mul_right p hpow_le)
  obtain ⟨_, hY'_mod, hY'_lt⟩ := modifiedPlantard_correct hp_odd hp hln hp_lt hW' hT_lt
  have hT_cast : (T : ℤ) = (X : ℤ) - (Y : ℤ) + (2 ^ (layer - 1) : ℤ) * (p : ℤ) := by
    have hle : Y ≤ X + 2 ^ (layer - 1) * p := by omega
    have hsub := Nat.cast_sub (R := ℤ) hle
    push_cast at hsub ⊢
    linarith
  have hT_mod : (T : ℤ) ≡ (X : ℤ) - (Y : ℤ) [ZMOD (p : ℤ)] := by
    rw [hT_cast, Int.modEq_iff_dvd]
    exact ⟨-(2 ^ (layer - 1) : ℤ), by ring⟩
  have hY'_congr : (modifiedPlantardRedc n p W' T : ℤ) ≡
      -((W' : ℤ) * ((X : ℤ) - (Y : ℤ)) * (modInv (2 ^ (2 * n)) p : ℤ)) [ZMOD (p : ℤ)] := by
    have h1 : -(((W' * T : ℕ) : ℤ) * (modInv (2 ^ (2 * n)) p : ℤ)) ≡
        -((W' : ℤ) * ((X : ℤ) - (Y : ℤ)) * (modInv (2 ^ (2 * n)) p : ℤ)) [ZMOD (p : ℤ)] := by
      push_cast
      exact ((hT_mod.mul_left (W' : ℤ)).mul_right (modInv (2 ^ (2 * n)) p : ℤ)).neg
    exact hY'_mod.trans h1
  dsimp only [newINTTButterfly]
  refine ⟨?_, ?_, ?_, hY'_congr, hY'_lt⟩
  · push_cast
    exact Int.ModEq.rfl
  · rw [hpow_layer, mul_assoc]
    omega
  · have hlt : X + Y < 2 ^ layer * p := by rw [hpow_layer, mul_assoc]; omega
    exact lt_of_lt_of_le hlt (Nat.mul_le_mul_right p hpow_le)

/-- Pre-scaled twiddle-factor form of **Algorithm 4.3**:
when `(W' : ℤ) ≡ -(W * 2^(2n)) [ZMOD p]`, the outputs satisfy
`X' ≡ X + Y [ZMOD p]`, `X' < 2 ^ l * p`, `Y' ≡ W * (X - Y) [ZMOD p]`, and `Y' < p`. -/
theorem newINTTButterfly_correct_prescaled {n l layer p W W' X Y : ℕ} (hp_odd : Odd p)
    (hp : 1 < p) (hlayer_lo : 1 ≤ layer) (hlayer_hi : layer ≤ l) (hln : l + 2 ≤ n)
    (hp_lt : p < 2 ^ (n - l - 2)) (hW' : W' < p)
    (hX : X < 2 ^ (layer - 1) * p) (hY : Y < 2 ^ (layer - 1) * p)
    (hW'_scale : (W' : ℤ) ≡ -((W : ℤ) * (2 ^ (2 * n) : ℤ)) [ZMOD (p : ℤ)]) :
    let (X', Y') := newINTTButterfly n layer p W' X Y
    (X' : ℤ) ≡ (X : ℤ) + (Y : ℤ) [ZMOD (p : ℤ)] ∧
      X' < 2 ^ l * p ∧
      (Y' : ℤ) ≡ (W : ℤ) * ((X : ℤ) - (Y : ℤ)) [ZMOD (p : ℤ)] ∧
      Y' < p := by
  obtain ⟨hX_mod, _, hX_lt, hY_mod, hY_lt⟩ :=
    newINTTButterfly_correct hp_odd hp hlayer_lo hlayer_hi hln hp_lt hW' hX hY
  have hcop : (2 ^ (2 * n)).Coprime p := (coprime_pow_two_of_odd' hp_odd (2 * n)).symm
  have hinv : (2 ^ (2 * n) : ℤ) * (modInv (2 ^ (2 * n)) p : ℤ) ≡ 1 [ZMOD (p : ℤ)] :=
    mul_modInv_modEq_int hcop
  have h1 : -((W' : ℤ) * ((X : ℤ) - (Y : ℤ)) * (modInv (2 ^ (2 * n)) p : ℤ)) ≡
      (W : ℤ) * ((X : ℤ) - (Y : ℤ)) * ((2 ^ (2 * n) : ℤ) * (modInv (2 ^ (2 * n)) p : ℤ))
      [ZMOD (p : ℤ)] := by
    have hmul := ((hW'_scale.mul_right ((X : ℤ) - (Y : ℤ))).mul_right
      (modInv (2 ^ (2 * n)) p : ℤ)).neg
    simpa [mul_assoc, mul_left_comm, mul_comm] using hmul
  have h2 : (W : ℤ) * ((X : ℤ) - (Y : ℤ)) * ((2 ^ (2 * n) : ℤ) * (modInv (2 ^ (2 * n)) p : ℤ)) ≡
      (W : ℤ) * ((X : ℤ) - (Y : ℤ)) * 1 [ZMOD (p : ℤ)] :=
    hinv.mul_left ((W : ℤ) * ((X : ℤ) - (Y : ℤ)))
  have h3 : ((newINTTButterfly n layer p W' X Y).2 : ℤ) ≡
      (W : ℤ) * ((X : ℤ) - (Y : ℤ)) [ZMOD (p : ℤ)] := by
    dsimp only [newINTTButterfly]
    simpa [mul_one] using hY_mod.trans (h1.trans h2)
  exact ⟨hX_mod, hX_lt, h3, hY_lt⟩

/-! ### Literature Butterfly Operations (Section 2.3: NTL, Harvey, Scott) -/

/-- **Algorithm 2.7** (`\label{alg-NTL}`, `main.tex:448-473`): Butterfly structure in NTL (Shoup)
using quotient pre-estimation `W' = ⌊W * β / p⌋`. -/
@[expose] def ntlButterfly (β p W X Y : ℕ) : ℕ × ℕ :=
  let W' := (W * β) / p
  let X0 := X + Y
  let X' := if X0 ≥ p then X0 - p else X0
  let T := if X ≥ Y then X - Y else X + p - Y
  let Q := (W' * T) / β
  let Y0 := (W * T - Q * p) % β
  let Y' := if Y0 ≥ p then Y0 - p else Y0
  (X', Y')

/-- Correctness of **Algorithm 2.7** (`\label{alg-NTL}`, `main.tex:448-473`):
for `0 < p`, `2 * p < β`, `0 ≤ W < p`, and `0 ≤ X, Y < p`, the pre-estimated quotient
`W' = ⌊W * β / p⌋` satisfies `W' < β`, and the NTL butterfly outputs `(X', Y')` satisfying
`X' ≡ X + Y [MOD p]`, `X' < p`, `Y' ≡ W * (X - Y) [ZMOD p]`, and `Y' < p`. -/
theorem ntlButterfly_correct {β p W X Y : ℕ} (hp : 0 < p) (hβ : 2 * p < β)
    (hW_lt : W < p) (hX : X < p) (hY : Y < p) :
    let (X', Y') := ntlButterfly β p W X Y
    (W * β) / p < β ∧ X' ≡ X + Y [MOD p] ∧ X' < p ∧
      (Y' : ℤ) ≡ (W : ℤ) * ((X : ℤ) - (Y : ℤ)) [ZMOD (p : ℤ)] ∧ Y' < p := by
  set W' : ℕ := (W * β) / p
  set T : ℕ := if X ≥ Y then X - Y else X + p - Y
  set Q : ℕ := (W' * T) / β
  have hβ_pos : 0 < β := by omega
  have hW'_lt : W' < β := (Nat.div_lt_iff_lt_mul hp).mpr (by nlinarith)
  have hT_lt : T < p := by
    dsimp only [T]
    split_ifs <;> omega
  have hT_mod : (T : ℤ) ≡ (X : ℤ) - (Y : ℤ) [ZMOD (p : ℤ)] := by
    dsimp only [T]
    split_ifs with hge
    · rw [Nat.cast_sub hge]
    · have hle : Y ≤ X + p := by omega
      have hsub := Nat.cast_sub (R := ℤ) hle
      push_cast at hsub
      rw [hsub, Int.modEq_iff_dvd]
      exact ⟨-1, by ring⟩
  -- Step 1: Bound `W * T - Q * p ∈ [0, 2 * p)` so `% β` is exact (`main.tex:464-468`).
  have hW'p_le : W' * p ≤ W * β := by
    have := Nat.div_mul_le_self (W * β) p
    exact this
  have hW'p_gt : W * β < W' * p + p := by
    have hdiv : W' * p + (W * β) % p = W * β := by
      simpa [W', mul_comm] using Nat.div_add_mod (W * β) p
    have hmod := Nat.mod_lt (W * β) hp
    omega
  have hQβ_le : Q * β ≤ W' * T := Nat.div_mul_le_self (W' * T) β
  have hQβ_gt : W' * T < Q * β + β := by
    have hdiv : Q * β + (W' * T) % β = W' * T := by
      simpa [Q, mul_comm] using Nat.div_add_mod (W' * T) β
    have hmod := Nat.mod_lt (W' * T) hβ_pos
    omega
  have hQp_le : Q * p ≤ W * T := by
    have h1 : Q * p * β ≤ W * T * β := by
      calc
        Q * p * β = Q * β * p := by ring
        _ ≤ W' * T * p := Nat.mul_le_mul_right p hQβ_le
        _ = W' * p * T := by ring
        _ ≤ W * β * T := Nat.mul_le_mul_right T hW'p_le
        _ = W * T * β := by ring
    exact Nat.le_of_mul_le_mul_right h1 hβ_pos
  have hWT_sub_lt : W * T - Q * p < 2 * p := by
    have h1 : W * T * β < (Q * p + 2 * p) * β := by
      rcases Nat.eq_zero_or_pos T with hT0 | hTpos
      · rw [hT0, mul_zero, zero_mul]
        exact Nat.mul_pos (by omega) hβ_pos
      · have hWT2 : (W * β) * T < (W' * p + p) * T := Nat.mul_lt_mul_of_pos_right hW'p_gt hTpos
        have hQp1 : W' * p * T < (Q * β + β) * p := by
          have := Nat.mul_lt_mul_of_pos_right hQβ_gt hp
          simpa [mul_assoc, mul_comm, mul_left_comm] using this
        have hpT : p * T < β * p := by nlinarith
        have hWT1 : W * T * β = (W * β) * T := by ring
        nlinarith [hWT1, hWT2, hQp1, hpT]
    have h2 : W * T < Q * p + 2 * p := Nat.lt_of_mul_lt_mul_right h1
    omega
  have hY0_eq : (W * T - Q * p) % β = W * T - Q * p := Nat.mod_eq_of_lt (by omega)
  have hY0_mod : ((W * T - Q * p : ℕ) : ℤ) ≡ (W : ℤ) * ((X : ℤ) - (Y : ℤ)) [ZMOD (p : ℤ)] := by
    rw [Nat.cast_sub hQp_le]
    push_cast
    have h1 : (W : ℤ) * (T : ℤ) - (Q : ℤ) * (p : ℤ) ≡ (W : ℤ) * (T : ℤ) [ZMOD (p : ℤ)] := by
      rw [Int.modEq_iff_dvd]
      exact ⟨(Q : ℤ), by ring⟩
    exact h1.trans (hT_mod.mul_left (W : ℤ))
  -- Step 2: Check final conditional subtractions for `X'` and `Y'`.
  dsimp only [ntlButterfly]
  refine ⟨hW'_lt, ?_, ?_, ?_, ?_⟩
  · split_ifs with hge
    · have hsub : X + Y - p + p = X + Y := by omega
      have h1 : X + Y - p ≡ X + Y - p + p [MOD p] := Nat.add_modEq_right.symm
      rwa [hsub] at h1
    · exact Nat.ModEq.rfl
  · split_ifs <;> omega
  · change ((if (W * T - Q * p) % β ≥ p then (W * T - Q * p) % β - p else (W * T - Q * p) % β :
      ℕ) : ℤ) ≡ (W : ℤ) * ((X : ℤ) - (Y : ℤ)) [ZMOD (p : ℤ)]
    rw [hY0_eq]
    split_ifs with hge
    · rw [Nat.cast_sub hge]
      have h1 : ((W * T - Q * p : ℕ) : ℤ) - (p : ℤ) ≡ ((W * T - Q * p : ℕ) : ℤ) [ZMOD (p : ℤ)] :=
        by rw [Int.modEq_iff_dvd]; exact ⟨1, by ring⟩
      exact h1.trans hY0_mod
    · exact hY0_mod
  · change (if (W * T - Q * p) % β ≥ p then (W * T - Q * p) % β - p else (W * T - Q * p) % β) < p
    rw [hY0_eq]
    split_ifs <;> omega

/-- **Algorithm 2.8** (`\label{alg-Harvey}`, `main.tex:484-505`): Harvey's lazy-reduction butterfly
algorithm with pre-scaled twiddle factor `W' = W * β mod p` and `μ = p⁻¹ mod β`. -/
@[expose] def harveyButterfly (β p W' X Y : ℕ) : ℕ × ℕ :=
  let μ := modInv p β
  let X0 := X + Y
  let X' := if X0 ≥ 2 * p then X0 - 2 * p else X0
  let T := X + 2 * p - Y
  let R₁ := (W' * T) / β
  let R₀ := (W' * T) % β
  let Q := (μ * R₀) % β
  let H := (Q * p) / β
  let Y' := R₁ + p - H
  (X', Y')

/-- Correctness of **Algorithm 2.8** (`\label{alg-Harvey}`, `main.tex:484-505`):
for odd `p > 1`, `β = 2 ^ n` with `4 * p < β`, `W' = (W * β) % p`, and `X, Y < 2 * p`,
the Harvey butterfly outputs `(X', Y')` satisfying `X' ≡ X + Y [MOD p]`, `X' < 2 * p`,
`Y' ≡ W * (X - Y) [ZMOD p]`, and `Y' < 2 * p`. -/
theorem harveyButterfly_correct {n p W X Y : ℕ} (hp_odd : Odd p) (hp : 1 < p)
    (hβ : 4 * p < 2 ^ n) (hX : X < 2 * p) (hY : Y < 2 * p) :
    let β := 2 ^ n
    let W' := (W * β) % p
    let (X', Y') := harveyButterfly β p W' X Y
    X' ≡ X + Y [MOD p] ∧ X' < 2 * p ∧
      (Y' : ℤ) ≡ (W : ℤ) * ((X : ℤ) - (Y : ℤ)) [ZMOD (p : ℤ)] ∧ Y' < 2 * p := by
  intro β W'
  have hβ_pos : 0 < β := pow_pos two_pos n
  have hcop : p.Coprime β := coprime_pow_two_of_odd' hp_odd n
  have hW'_lt : W' < p := Nat.mod_lt _ (by omega)
  set T : ℕ := X + 2 * p - Y
  have hT_lt : T < 4 * p := by dsimp only [T]; omega
  set R₁ : ℕ := (W' * T) / β
  set R₀ : ℕ := (W' * T) % β
  set Q : ℕ := (modInv p β * R₀) % β
  set H : ℕ := (Q * p) / β
  -- Step 1: Bounds `R₁ < p` and `H < p`.
  have hβ' : 4 * p < β := hβ
  have hR₁_lt : R₁ < p := by
    have hWT_lt : W' * T < p * β := by nlinarith [hβ', hW'_lt, hT_lt]
    exact (Nat.div_lt_iff_lt_mul hβ_pos).mpr (by simpa [mul_comm] using hWT_lt)
  have hH_lt : H < p := by
    have hQ_lt : Q < β := Nat.mod_lt _ hβ_pos
    have hQp_lt : Q * p < β * p := Nat.mul_lt_mul_of_pos_right hQ_lt (by omega)
    exact (Nat.div_lt_iff_lt_mul hβ_pos).mpr (by simpa [mul_comm] using hQp_lt)
  -- Step 2: Exact identity `(R₁ + p - H) * β = W' * T - Q * p + p * β`.
  have hQp_mod : Q * p ≡ R₀ [MOD β] := by
    have h1 : Q * p ≡ modInv p β * R₀ * p [MOD β] := (Nat.mod_modEq _ β).mul_right p
    have h2 : modInv p β * R₀ * p = R₀ * (modInv p β * p) := by ring
    rw [h2] at h1
    have h3 : R₀ * (modInv p β * p) ≡ R₀ * 1 [MOD β] := (modInv_mul_modEq hcop).mul_left R₀
    simpa [mul_one] using h1.trans h3
  have hQp_rem : (Q * p) % β = R₀ := hQp_mod.trans (Nat.mod_eq_of_lt (Nat.mod_lt _ hβ_pos))
  have hWT_split : W' * T = β * R₁ + R₀ := (Nat.div_add_mod (W' * T) β).symm
  have hQp_split : Q * p = β * H + R₀ := by
    have := (Nat.div_add_mod (Q * p) β).symm
    rwa [hQp_rem] at this
  have hY'_cast : ((R₁ + p - H : ℕ) : ℤ) = (R₁ : ℤ) + (p : ℤ) - (H : ℤ) := by
    have hle : H ≤ R₁ + p := le_trans hH_lt.le (Nat.le_add_left p R₁)
    have hsub := Nat.cast_sub (R := ℤ) hle
    push_cast at hsub ⊢
    linarith
  have hY'_mul : ((R₁ + p - H : ℕ) : ℤ) * (β : ℤ) =
      ((W' * T : ℕ) : ℤ) - ((Q * p : ℕ) : ℤ) + (p : ℤ) * (β : ℤ) := by
    rw [hY'_cast]
    have h1 : ((W' * T : ℕ) : ℤ) = (β : ℤ) * (R₁ : ℤ) + (R₀ : ℤ) := by exact_mod_cast hWT_split
    have h2 : ((Q * p : ℕ) : ℤ) = (β : ℤ) * (H : ℤ) + (R₀ : ℤ) := by exact_mod_cast hQp_split
    linarith
  have hT_mod : (T : ℤ) ≡ (X : ℤ) - (Y : ℤ) [ZMOD (p : ℤ)] := by
    have hle : Y ≤ X + 2 * p := by omega
    have hsub := Nat.cast_sub (R := ℤ) hle
    push_cast at hsub
    have hT_z : (T : ℤ) = (X : ℤ) + 2 * (p : ℤ) - (Y : ℤ) := by simpa [T] using hsub
    rw [hT_z, Int.modEq_iff_dvd]
    exact ⟨-2, by ring⟩
  have hW'_mod : (W' : ℤ) ≡ (W : ℤ) * (β : ℤ) [ZMOD (p : ℤ)] := by
    exact_mod_cast Nat.mod_modEq (W * β) p
  have hY'_β_mod : ((R₁ + p - H : ℕ) : ℤ) * (β : ℤ) ≡
      (W : ℤ) * ((X : ℤ) - (Y : ℤ)) * (β : ℤ) [ZMOD (p : ℤ)] := by
    have hstep1 : ((R₁ + p - H : ℕ) : ℤ) * (β : ℤ) ≡ ((W' * T : ℕ) : ℤ) [ZMOD (p : ℤ)] := by
      rw [hY'_mul, Int.modEq_iff_dvd]
      exact ⟨(Q : ℤ) - (β : ℤ), by push_cast; ring⟩
    have hstep2 : ((W' * T : ℕ) : ℤ) ≡ (W : ℤ) * ((X : ℤ) - (Y : ℤ)) * (β : ℤ) [ZMOD (p : ℤ)] := by
      push_cast
      have := hW'_mod.mul hT_mod
      simpa [mul_assoc, mul_left_comm, mul_comm] using this
    exact hstep1.trans hstep2
  have hY'_mod : ((R₁ + p - H : ℕ) : ℤ) ≡ (W : ℤ) * ((X : ℤ) - (Y : ℤ)) [ZMOD (p : ℤ)] := by
    have hmul := hY'_β_mod.mul_right (modInv β p : ℤ)
    have hinv : (β : ℤ) * (modInv β p : ℤ) ≡ 1 [ZMOD (p : ℤ)] := mul_modInv_modEq_int hcop.symm
    have hL : ((R₁ + p - H : ℕ) : ℤ) ≡
        ((R₁ + p - H : ℕ) : ℤ) * (β : ℤ) * (modInv β p : ℤ) [ZMOD (p : ℤ)] := by
      simpa [mul_assoc, mul_one] using (hinv.mul_left ((R₁ + p - H : ℕ) : ℤ)).symm
    have hR : (W : ℤ) * ((X : ℤ) - (Y : ℤ)) * (β : ℤ) * (modInv β p : ℤ) ≡
        (W : ℤ) * ((X : ℤ) - (Y : ℤ)) [ZMOD (p : ℤ)] := by
      simpa [mul_assoc, mul_one] using hinv.mul_left ((W : ℤ) * ((X : ℤ) - (Y : ℤ)))
    exact hL.trans (hmul.trans hR)
  have hY'_lt : R₁ + p - H < 2 * p := by
    have hle : R₁ + p - H ≤ R₁ + p := Nat.sub_le _ _
    have hsum : R₁ + p < 2 * p := by linarith [hR₁_lt]
    exact lt_of_le_of_lt hle hsum
  dsimp only [harveyButterfly]
  refine ⟨?_, ?_, hY'_mod, hY'_lt⟩
  · split_ifs with hge
    · have hsub : X + Y - 2 * p + 2 * p = X + Y := by omega
      have h1 : X + Y - 2 * p ≡ X + Y - 2 * p + 2 * p [MOD p] := by
        have : X + Y - 2 * p + 2 * p = X + Y - 2 * p + p + p := by omega
        rw [this]
        exact (Nat.add_modEq_right.trans Nat.add_modEq_right).symm
      rwa [hsub] at h1
    · exact Nat.ModEq.rfl
  · split_ifs <;> omega

/-- **Algorithm 2.9** (`\label{alg-Scott}`, `main.tex:514-534`): Scott's lazy-reduction butterfly
algorithm with redundancy factor `M = N / L` and optional outer-loop reduction flag `reduce`
(corresponding to the guard `m < L ∧ j < k + L / (2 * m)` at `main.tex:522`). -/
@[expose] def scottButterfly (β p M W X Y : ℕ) (reduce : Bool) : ℕ × ℕ :=
  let X₀ := if reduce then X % p else X
  let Y₀ := if reduce then Y % p else Y
  let μ := montgomeryParam p β
  let X' := X₀ + Y₀
  let T := X₀ + M * p - Y₀
  let Q := (μ * (W * T % β)) % β
  let Y' := (W * T + Q * p) / β
  (X', Y')

/-- Correctness of **Algorithm 2.9** (`\label{alg-Scott}`, `main.tex:514-534`):
for odd `p > 1`, `1 ≤ M`, `β = 2 ^ n` with `4 * M * p < β` (i.e., `p < β / (4 * M)`),
`W < p`, and `X, Y < M * p`, the Scott butterfly outputs `(X', Y')` satisfying:
1. `X' ≡ X + Y [MOD p]` and `X' < 2 * M * p` (and `X' < 2 * p` when `reduce = true`),
2. `Y' ≡ W * (X - Y) * β⁻¹ [ZMOD p]` and `Y' < 2 * p` (with `Y' ≡ W₀ * (X - Y) [ZMOD p]`
   when `W` is in Montgomery form `W ≡ W₀ * β [MOD p]`). -/
theorem scottButterfly_correct {n p M W X Y : ℕ} (hp_odd : Odd p) (hp : 1 < p) (hM : 1 ≤ M)
    (hβ : 4 * M * p < 2 ^ n) (hW : W < p) (hX : X < M * p) (hY : Y < M * p) (reduce : Bool) :
    let β := 2 ^ n
    let (X', Y') := scottButterfly β p M W X Y reduce
    X' ≡ X + Y [MOD p] ∧ X' < 2 * M * p ∧
      (Y' : ℤ) ≡ (W : ℤ) * ((X : ℤ) - (Y : ℤ)) * (modInv β p : ℤ) [ZMOD (p : ℤ)] ∧
      Y' < 2 * p := by
  intro β
  have hβ_pos : 0 < β := pow_pos two_pos n
  have hβ' : 4 * M * p < β := hβ
  have hβ_gt1 : 1 < β := by nlinarith [hβ', hM, hp]
  have hcop : p.Coprime β := coprime_pow_two_of_odd' hp_odd n
  set X₀ : ℕ := if reduce then X % p else X
  set Y₀ : ℕ := if reduce then Y % p else Y
  have hX₀_lt : X₀ < M * p := by
    dsimp only [X₀]
    cases reduce with
    | false => exact hX
    | true =>
      simp only [ite_true]
      have : X % p < p := Nat.mod_lt X (by omega)
      nlinarith
  have hY₀_lt : Y₀ < M * p := by
    dsimp only [Y₀]
    cases reduce with
    | false => exact hY
    | true =>
      simp only [ite_true]
      have : Y % p < p := Nat.mod_lt Y (by omega)
      nlinarith
  have hX₀_mod : X₀ ≡ X [MOD p] := by
    dsimp only [X₀]
    cases reduce with
    | false => exact Nat.ModEq.rfl
    | true => exact Nat.mod_modEq X p
  have hY₀_mod : Y₀ ≡ Y [MOD p] := by
    dsimp only [Y₀]
    cases reduce with
    | false => exact Nat.ModEq.rfl
    | true => exact Nat.mod_modEq Y p
  set T : ℕ := X₀ + M * p - Y₀
  have hT_lt : T < 2 * M * p := by
    dsimp only [T]
    rw [mul_assoc]
    omega
  have hWT_lt : W * T < β * p := by nlinarith [hβ', hW, hT_lt]
  -- Notice `scottButterfly` computes `montgomeryRawStep p β (W * T)`.
  have hY'_eq : (W * T + (montgomeryParam p β * (W * T % β) % β) * p) / β =
      montgomeryRawStep p β (W * T) :=
    montgomeryRawStep_eq_of_comm p β (W * T)
  have hraw_mod : montgomeryRawStep p β (W * T) ≡ W * T * modInv β p [MOD p] :=
    (montgomeryRawStep_crt hp hβ_gt1 hcop (W * T)).2
  have hraw_lt : montgomeryRawStep p β (W * T) < 2 * p := montgomeryRawStep_lt hβ_pos hWT_lt
  have hT_mod_z : (T : ℤ) ≡ (X : ℤ) - (Y : ℤ) [ZMOD (p : ℤ)] := by
    have hle : Y₀ ≤ X₀ + M * p := by omega
    have hsub := Nat.cast_sub (R := ℤ) hle
    push_cast at hsub
    have hTz : (T : ℤ) = (X₀ : ℤ) + (M : ℤ) * (p : ℤ) - (Y₀ : ℤ) := by simpa [T] using hsub
    have h1 : (T : ℤ) ≡ (X₀ : ℤ) - (Y₀ : ℤ) [ZMOD (p : ℤ)] := by
      rw [hTz, Int.modEq_iff_dvd]
      exact ⟨-(M : ℤ), by ring⟩
    have hX0z : (X₀ : ℤ) ≡ (X : ℤ) [ZMOD (p : ℤ)] := by exact_mod_cast hX₀_mod
    have hY0z : (Y₀ : ℤ) ≡ (Y : ℤ) [ZMOD (p : ℤ)] := by exact_mod_cast hY₀_mod
    exact h1.trans (hX0z.sub hY0z)
  have hX'_lt : X₀ + Y₀ < 2 * M * p := by
    rw [mul_assoc]
    omega
  dsimp only [scottButterfly]
  refine ⟨hX₀_mod.add hY₀_mod, hX'_lt, ?_, ?_⟩
  · rw [hY'_eq]
    have h1 : (montgomeryRawStep p β (W * T) : ℤ) ≡
        (W : ℤ) * (T : ℤ) * (modInv β p : ℤ) [ZMOD (p : ℤ)] := by
      exact_mod_cast hraw_mod
    have h2 : (W : ℤ) * (T : ℤ) * (modInv β p : ℤ) ≡
        (W : ℤ) * ((X : ℤ) - (Y : ℤ)) * (modInv β p : ℤ) [ZMOD (p : ℤ)] :=
      (hT_mod_z.mul_left (W : ℤ)).mul_right (modInv β p : ℤ)
    exact h1.trans h2
  · rwa [hY'_eq]

/-! ### Table 1 Cryptographic Parameter Validity & Joint Non-Vacuity Witnesses -/

/-- Table 1 (`\label{tab1}`, `main.tex:910-926`): Falcon / NewHope / R.EMBLEM parameters
`(N = 512, p = 12289)` satisfy all standing hypotheses of Algorithms 4.1–4.3 at word size `n = 32`.
-/
theorem falcon_512_params_valid :
    Odd 12289 ∧ 1 < 12289 ∧ 1 ≤ 9 ∧ 9 + 2 ≤ 32 ∧ 12289 < 2 ^ (32 - 9 - 2) :=
  ⟨⟨6144, rfl⟩, by decide, by decide, by decide, by decide⟩

/-- Table 1 (`\label{tab1}`, `main.tex:910-926`): Falcon / NewHope / Hila5 parameters
`(N = 1024, p = 12289)` satisfy all standing hypotheses of Algorithms 4.1–4.3 at word size `n = 32`.
-/
theorem falcon_1024_params_valid :
    Odd 12289 ∧ 1 < 12289 ∧ 1 ≤ 10 ∧ 10 + 2 ≤ 32 ∧ 12289 < 2 ^ (32 - 10 - 2) :=
  ⟨⟨6144, rfl⟩, by decide, by decide, by decide, by decide⟩

/-- Table 1 (`\label{tab1}`, `main.tex:910-926`): CRYSTALS-Kyber / KCL parameters
`(N = 256, p = 7681)` satisfy all standing hypotheses of Algorithms 4.1–4.3 at word size `n = 32`.
-/
theorem kyber_256_params_valid :
    Odd 7681 ∧ 1 < 7681 ∧ 1 ≤ 8 ∧ 8 + 2 ≤ 32 ∧ 7681 < 2 ^ (32 - 8 - 2) :=
  ⟨⟨3840, rfl⟩, by decide, by decide, by decide, by decide⟩

/-- Non-degenerate joint non-vacuity witness instantiating the paper's main propositions and
algorithms on genuine cryptographic parameters (Kyber `p = 7681, N = 256, n = 32` and `ZMod 17`
with primitive 8th root of unity `ω = 2`). -/
theorem headline_theorems_nonvacuous :
    (modInv 7681 (2 ^ 32) * 7681 + modInv (2 ^ 32) 7681 * 2 ^ 32 = 1 + 7681 * 2 ^ 32) ∧
      (montgomeryRedc 7681 (2 ^ 32) 123456 < 7681) ∧
      (-(7681 : ℤ) < signedMontgomeryRedc 7681 (2 ^ 32) (-123456) ∧
        signedMontgomeryRedc 7681 (2 ^ 32) (-123456) < 7681) ∧
      (modifiedPlantardRedc 32 7681 3840 100000 < 7681) ∧
      ((newNTTButterfly 32 7681 3840 50000 60000).1 < 2 ^ 8 * 7681 ∧
        (newNTTButterfly 32 7681 3840 50000 60000).2 < 2 ^ 8 * 7681) ∧
      ((newINTTButterfly 32 8 7681 3840 50000 60000).1 < 2 ^ 8 * 7681 ∧
        (newINTTButterfly 32 8 7681 3840 50000 60000).2 < 7681) ∧
      (∀ f : Polynomial (ZMod 17), f.natDegree < 2 ^ 3 →
        fft1 3 (2 : ZMod 17) f = fft2 3 (2 : ZMod 17) f) := by
  obtain ⟨hodd, hp1, hl1, hln, hplt⟩ := kyber_256_params_valid
  have hcop : Nat.Coprime 7681 (2 ^ 32) := coprime_pow_two_of_odd' hodd 32
  have hqin := qin_identity hp1 (by decide : 1 < 2 ^ 32) hcop
  have hmont := (montgomeryRedc_pow_two_correct hodd hp1 (by decide : 7681 < 2 ^ 32)
    (by decide : 123456 < 7681 ^ 2)).2
  have hseiler := (seiler_correct hodd hp1 (by decide : 2 * 7681 < 2 ^ 32)
    (A := -123456) (by decide) (by decide)).2
  have hmp := (modifiedPlantard_correct hodd hp1 hln hplt (W := 3840) (T := 100000)
    (by decide) (by decide)).2.2
  have hntt := newNTTButterfly_correct hodd hp1 hl1 hln hplt (W := 3840) (X := 50000) (Y := 60000)
    (by decide) (by decide) (by decide)
  have hintt := newINTTButterfly_correct hodd hp1 (layer := 8) (by decide) le_rfl hln hplt
    (W' := 3840) (X := 50000) (Y := 60000) (by decide) (by decide) (by decide)
  refine ⟨hqin, hmont, hseiler, hmp, ⟨hntt.2.1, hntt.2.2.2⟩, ⟨hintt.2.2.1, hintt.2.2.2.2⟩, ?_⟩
  intro f hf
  exact fft1_eq_fft2 (Or.inr (by decide : (2 : ZMod 17) ^ (2 ^ (3 - 1)) = -1)) hf

end Papers.arxiv_2402_00675

end
