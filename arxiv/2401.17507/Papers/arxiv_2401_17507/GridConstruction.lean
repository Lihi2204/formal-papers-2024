module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Cosmin Pohoata, Dmitrii Zakharov, "On skew corner-free sets", arXiv:2401.17507v1,
https://arxiv.org/abs/2401.17507v1. Original paper copyright (c) 2024 the author(s), licensed under
CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements and
proofs translated and formalized in Lean 4; no endorsement by the original authors is implied. See
Papers/arxiv_2401_17507/README.md. -/

public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Papers.arxiv_2401_17507.HermitianUnital
public import Papers.arxiv_2401_17507.SkewCorner

import Mathlib.NumberTheory.Bertrand

/-!
# Grid Construction of Large Skew Corner-Free Sets

This module completes the integer-grid construction of skew corner-free subsets of `[n]²` of size
`Ω(n^{5/4})`, following Cosmin Pohoata and Dmitrii Zakharov, *On skew corner-free sets*
(`arXiv:2401.17507v1`), and deduces the disproof of Kevin Pratt's `O(n^{1 + ε})` prediction.

Starting from the point-tangent incidence set `GaloisField.unitalFpFourSet p` in
`(Fin 4 → ZMod p) × (Fin 4 → ZMod p)` of cardinality `(p³ - p) p²`, we:
- bridge the additive-triple vanishing theorems of `HermitianUnital.lean` to the `IsSkewCornerFree`
  predicate of `SkewCorner.lean`;
- construct the standard digit box `B = [p / 10]⁴` in `Fin 4 → ℕ` (`natDigitBox`) and its reduction
  in `Fin 4 → ZMod p` (`modDigitBox`), together with the base-`p` evaluation map
  `ψ(b₀, b₁, b₂, b₃) = ∑_{i=0}^3 pⁱ bᵢ` (`baseFourEval`, `modBaseFourEval`), proving range
  inclusion in `[1, p⁴]`, base-`p` digit extraction and injectivity, and no-carry Freiman
  `2`-sum reflection on `B`;
- combine random-shift box averaging (`Finset.exists_sub_shift_inter_product_card_ge`) with
  Freiman `2`-transfer (`IsSkewCornerFree.image_of_injOn_add_eq`) at any prime `p ≥ 11` with
  `p⁴ ≤ n` to obtain a skew corner-free subset `S ⊆ [1, n]²` satisfying
  `((p³ - p) p²) (p / 10)⁸ ≤ p⁸ |S|` and `p⁵ ≤ 2 · 20⁸ |S|`;
- apply Bertrand's postulate (`Nat.exists_prime_lt_and_le_two_mul`) to select a prime at scale
  `n^{1/4}` for all `n ≥ 20⁴` (handling `n < 20⁴` directly), proving uniform `Ω(n^{5/4})` lower
  bounds on `[1, n]²` over `ℕ` and `ℤ`, an `Asymptotics.IsBigO` bound for the extremal function
  `maxSkewCornerFreeCard`, and the refutation of the `O(n^{1 + ε})` bound.

## Main declarations

* `GaloisField.isSkewCornerFree_unitalIncidenceSet`,
  `GaloisField.isSkewCornerFree_unitalFpFourSet`: `IsSkewCornerFree` instances for the Hermitian
  unital point-tangent incidence set and its `(Fin 4 → ZMod p)` transport.
* `natDigitBox`, `modDigitBox`, `card_natDigitBox`, `injOn_natCast_natDigitBox`,
  `card_modDigitBox`: the digit box `[1, p / 10]⁴` in `Fin 4 → ℕ` and its faithful image in
  `Fin 4 → ZMod p`.
* `baseFourEval`, `baseFourEval_eq_sum`, `injOn_baseFourEval`,
  `baseFourEval_mem_Icc_of_mem_natDigitBox`, `add_eq_of_baseFourEval_add_eq`,
  `natCast_add_eq_of_baseFourEval_add_eq`: the base-`p` map `∑_{i=0}^3 pⁱ bᵢ`, its digit
  extraction and injectivity on `[0, p - 1]⁴`, range in `[1, p⁴]`, and no-carry Freiman `2`-sum
  reflection on `natDigitBox p`.
* `modBaseFourEval`, `injOn_modBaseFourEval_modDigitBox`, `add_eq_of_modBaseFourEval_add_eq`:
  the base-`p` encoding `ψ : (Fin 4 → ZMod p) → ℕ` on `modDigitBox p`.
* `exists_skewCornerFree_Icc_nat_of_prime`: prime-scale construction of skew corner-free subsets
  of `[1, n]²` for primes `p ≥ 11` with `p⁴ ≤ n`.
* `exists_skewCornerFree_Icc_nat`, `exists_skewCornerFree_Icc_int`,
  `exists_no_skew_corners_Icc_int`: uniform `Ω(n^{5/4})` skew corner-free grid constructions in
  `ℕ × ℕ` and `ℤ × ℤ`.
* `maxSkewCornerFreeCard`, `rpow_five_div_four_isBigO_maxSkewCornerFreeCard`: extremal skew
  corner-free subset cardinality in `[1, n]² ⊂ ℤ²` and its asymptotic `n^{5/4} = O(f(n))` bound.
* `not_maxSkewCornerFreeCard_isBigO_rpow`, `not_forall_eps_skewCornerFree_bound`: disproof of
  Pratt's `O(n^{1 + ε})` conjecture.

## Source correspondence

* Section 1, `\label{constr}` and surrounding discussion of Pratt's conjecture (`main.tex`,
  lines 124, 138–142): `exists_skewCornerFree_Icc_nat`, `exists_skewCornerFree_Icc_int`,
  `exists_no_skew_corners_Icc_int`, `maxSkewCornerFreeCard`,
  `rpow_five_div_four_isBigO_maxSkewCornerFreeCard`, `not_maxSkewCornerFreeCard_isBigO_rpow`,
  `not_forall_eps_skewCornerFree_bound`.
* Section 2, incidence-set skew corner-freeness, box shift, and base-`p` Freiman encoding
  (`main.tex`, lines 173–184): `GaloisField.isSkewCornerFree_unitalIncidenceSet`,
  `GaloisField.isSkewCornerFree_unitalFpFourSet`, `natDigitBox`, `modDigitBox`, `baseFourEval`,
  `modBaseFourEval`, `exists_skewCornerFree_Icc_nat_of_prime`.
-/

@[expose] public section

namespace Papers.arxiv_2401_17507

open scoped Asymptotics

/-! ### Skew corner-freeness of the Hermitian unital incidence sets -/

namespace GaloisField

/-- For every prime `p`, the point-tangent incidence set `GaloisField.unitalIncidenceSet p` of the
affine Hermitian unital in `(GaloisField p 2 × GaloisField p 2)²` is skew corner-free. -/
theorem isSkewCornerFree_unitalIncidenceSet (p : ℕ) [Fact p.Prime] :
    IsSkewCornerFree
      (unitalIncidenceSet p :
        Set ((GaloisField p 2 × GaloisField p 2) × (GaloisField p 2 × GaloisField p 2))) := by
  rw [isSkewCornerFree_coe_iff_add]
  intro x y y' d h1 h2 h3
  exact eq_zero_of_skew_corner_unitalIncidenceSet h1 h2 h3

/-- For every prime `p`, the transported Hermitian unital incidence set
`GaloisField.unitalFpFourSet p` in `(Fin 4 → ZMod p) × (Fin 4 → ZMod p)` is skew corner-free. -/
theorem isSkewCornerFree_unitalFpFourSet (p : ℕ) [Fact p.Prime] :
    IsSkewCornerFree
      (unitalFpFourSet p : Set ((Fin 4 → ZMod p) × (Fin 4 → ZMod p))) := by
  rw [isSkewCornerFree_coe_iff_add]
  intro x y y' d h1 h2 h3
  exact eq_zero_of_skew_corner_unitalFpFourSet h1 h2 h3

end GaloisField

/-! ### Standard digit box and base-`p` Freiman encoding -/

section DigitBoxAndEncoding

/-- The four-dimensional natural-number digit box `[1, p / 10]⁴` indexed by `Fin 4`. -/
def natDigitBox (p : ℕ) : Finset (Fin 4 → ℕ) :=
  Fintype.piFinset fun _ : Fin 4 ↦ Finset.Icc 1 (p / 10)

/-- Unfolding identity for `natDigitBox`. -/
theorem natDigitBox_def (p : ℕ) :
    natDigitBox p = Fintype.piFinset fun _ : Fin 4 ↦ Finset.Icc 1 (p / 10) :=
  rfl

@[simp, grind =]
theorem mem_natDigitBox {p : ℕ} {b : Fin 4 → ℕ} :
    b ∈ natDigitBox p ↔ ∀ i : Fin 4, 1 ≤ b i ∧ b i ≤ p / 10 := by
  simp [natDigitBox_def]

/-- Exact cardinality `(p / 10) ^ 4` of `natDigitBox p` for every `p : ℕ`. -/
@[simp]
theorem card_natDigitBox (p : ℕ) : (natDigitBox p).card = (p / 10) ^ 4 := by
  simp [natDigitBox_def]

/-- Every coordinate of a tuple `b ∈ natDigitBox p` is strictly less than `p`. -/
theorem apply_lt_of_mem_natDigitBox {p : ℕ} {b : Fin 4 → ℕ} (hb : b ∈ natDigitBox p)
    (i : Fin 4) : b i < p := by
  have h0 := (mem_natDigitBox.mp hb) 0
  have hi := (mem_natDigitBox.mp hb) i
  omega

/-- The standard box `B = [1, p / 10]⁴` embedded coordinatewise into `Fin 4 → ZMod p`. -/
def modDigitBox (p : ℕ) : Finset (Fin 4 → ZMod p) :=
  (natDigitBox p).image fun b i ↦ (b i : ZMod p)

/-- Unfolding identity for `modDigitBox`. -/
theorem modDigitBox_def (p : ℕ) :
    modDigitBox p = (natDigitBox p).image fun b i ↦ (b i : ZMod p) :=
  rfl

@[simp, grind =]
theorem mem_modDigitBox {p : ℕ} {x : Fin 4 → ZMod p} :
    x ∈ modDigitBox p ↔ ∃ b ∈ natDigitBox p, (fun i ↦ (b i : ZMod p)) = x := by
  simp [modDigitBox_def]

/-- Coordinatewise reduction `b ↦ (fun i ↦ (b i : ZMod p))` is injective on `natDigitBox p`. -/
theorem injOn_natCast_natDigitBox (p : ℕ) :
    (natDigitBox p : Set (Fin 4 → ℕ)).InjOn (fun b i ↦ (b i : ZMod p)) := by
  intro b₁ hb₁ b₂ hb₂ h
  ext i
  have h₁ : b₁ i < p := apply_lt_of_mem_natDigitBox hb₁ i
  have h₂ : b₂ i < p := apply_lt_of_mem_natDigitBox hb₂ i
  have hi : (b₁ i : ZMod p) = (b₂ i : ZMod p) := congr_fun h i
  rw [← ZMod.val_natCast_of_lt h₁, ← ZMod.val_natCast_of_lt h₂, hi]

/-- Exact cardinality `(p / 10) ^ 4` of `modDigitBox p` for every `p : ℕ`. -/
@[simp]
theorem card_modDigitBox (p : ℕ) : (modDigitBox p).card = (p / 10) ^ 4 := by
  rw [modDigitBox_def, Finset.card_image_of_injOn (injOn_natCast_natDigitBox p), card_natDigitBox]

/-- Base-`p` evaluation of a four-digit natural-number tuple:
`baseFourEval p b = b 0 + p * b 1 + p ^ 2 * b 2 + p ^ 3 * b 3`. -/
def baseFourEval (p : ℕ) (b : Fin 4 → ℕ) : ℕ :=
  b 0 + p * b 1 + p ^ 2 * b 2 + p ^ 3 * b 3

/-- Unfolding identity for `baseFourEval`. -/
theorem baseFourEval_def (p : ℕ) (b : Fin 4 → ℕ) :
    baseFourEval p b = b 0 + p * b 1 + p ^ 2 * b 2 + p ^ 3 * b 3 :=
  rfl

/-- Summation identity `baseFourEval p b = ∑ i : Fin 4, p ^ (i : ℕ) * b i`. -/
theorem baseFourEval_eq_sum (p : ℕ) (b : Fin 4 → ℕ) :
    baseFourEval p b = ∑ i : Fin 4, p ^ (i : ℕ) * b i := by
  rw [Fin.sum_univ_four]
  simp only [pow_zero, one_mul, pow_one, Fin.coe_ofNat_eq_mod, Nat.reduceMod, baseFourEval_def]

@[simp]
theorem baseFourEval_zero (p : ℕ) : baseFourEval p 0 = 0 := by
  simp [baseFourEval_def]

@[simp]
theorem baseFourEval_add (p : ℕ) (b c : Fin 4 → ℕ) :
    baseFourEval p (b + c) = baseFourEval p b + baseFourEval p c := by
  simp only [baseFourEval_def, Pi.add_apply]
  ring

private lemma baseFourEval_div_one {p : ℕ} {b : Fin 4 → ℕ} (hb0 : b 0 < p) :
    baseFourEval p b / p = b 1 + p * (b 2 + p * b 3) := by
  have hp : 0 < p := Nat.zero_lt_of_lt hb0
  have heq : baseFourEval p b = b 0 + p * (b 1 + p * (b 2 + p * b 3)) := by
    rw [baseFourEval_def]
    ring
  rw [heq, Nat.add_mul_div_left _ _ hp, Nat.div_eq_of_lt hb0, zero_add]

private lemma baseFourEval_div_sq {p : ℕ} {b : Fin 4 → ℕ} (hb0 : b 0 < p) (hb1 : b 1 < p) :
    baseFourEval p b / p ^ 2 = b 2 + p * b 3 := by
  have hp : 0 < p := Nat.zero_lt_of_lt hb0
  rw [sq, ← Nat.div_div_eq_div_mul, baseFourEval_div_one hb0, Nat.add_mul_div_left _ _ hp,
    Nat.div_eq_of_lt hb1, zero_add]

/-- Extraction of the units base-`p` digit `b 0` from `baseFourEval p b` when `b 0 < p`. -/
theorem baseFourEval_mod {p : ℕ} {b : Fin 4 → ℕ} (hb0 : b 0 < p) :
    baseFourEval p b % p = b 0 := by
  have heq : baseFourEval p b = b 0 + p * (b 1 + p * (b 2 + p * b 3)) := by
    rw [baseFourEval_def]
    ring
  rw [heq, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hb0]

/-- Extraction of the `p¹` base-`p` digit `b 1` from `baseFourEval p b` when `b 0 < p` and
`b 1 < p`. -/
theorem baseFourEval_div_mod {p : ℕ} {b : Fin 4 → ℕ} (hb0 : b 0 < p) (hb1 : b 1 < p) :
    (baseFourEval p b / p) % p = b 1 := by
  rw [baseFourEval_div_one hb0, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hb1]

/-- Extraction of the `p²` base-`p` digit `b 2` from `baseFourEval p b` when `b 0, b 1, b 2 < p`. -/
theorem baseFourEval_div_sq_mod {p : ℕ} {b : Fin 4 → ℕ} (hb0 : b 0 < p) (hb1 : b 1 < p)
    (hb2 : b 2 < p) : (baseFourEval p b / p ^ 2) % p = b 2 := by
  rw [baseFourEval_div_sq hb0 hb1, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hb2]

/-- Extraction of the `p³` base-`p` digit `b 3` from `baseFourEval p b` when `b 0, b 1, b 2 < p`. -/
theorem baseFourEval_div_cube {p : ℕ} {b : Fin 4 → ℕ} (hb0 : b 0 < p) (hb1 : b 1 < p)
    (hb2 : b 2 < p) : baseFourEval p b / p ^ 3 = b 3 := by
  have hp : 0 < p := Nat.zero_lt_of_lt hb0
  have hp3 : p ^ 3 = p ^ 2 * p := by ring
  rw [hp3, ← Nat.div_div_eq_div_mul, baseFourEval_div_sq hb0 hb1, Nat.add_mul_div_left _ _ hp,
    Nat.div_eq_of_lt hb2, zero_add]

/-- Uniqueness of four-digit base-`p` expansions: `baseFourEval p` is injective on
`{b : Fin 4 → ℕ | ∀ i, b i < p}`. -/
theorem injOn_baseFourEval (p : ℕ) :
    {b : Fin 4 → ℕ | ∀ i, b i < p}.InjOn (baseFourEval p) := by
  intro b₁ hb₁ b₂ hb₂ h
  ext i
  fin_cases i
  · exact (baseFourEval_mod (hb₁ 0)).symm.trans (h ▸ baseFourEval_mod (hb₂ 0))
  · exact (baseFourEval_div_mod (hb₁ 0) (hb₁ 1)).symm.trans
      (h ▸ baseFourEval_div_mod (hb₂ 0) (hb₂ 1))
  · exact (baseFourEval_div_sq_mod (hb₁ 0) (hb₁ 1) (hb₁ 2)).symm.trans
      (h ▸ baseFourEval_div_sq_mod (hb₂ 0) (hb₂ 1) (hb₂ 2))
  · exact (baseFourEval_div_cube (hb₁ 0) (hb₁ 1) (hb₁ 2)).symm.trans
      (h ▸ baseFourEval_div_cube (hb₂ 0) (hb₂ 1) (hb₂ 2))

/-- For every `b ∈ natDigitBox p`, `1 ≤ baseFourEval p b`. -/
theorem one_le_baseFourEval_of_mem_natDigitBox {p : ℕ} {b : Fin 4 → ℕ} (hb : b ∈ natDigitBox p) :
    1 ≤ baseFourEval p b := by
  have h0 : 1 ≤ b 0 := ((mem_natDigitBox.mp hb) 0).1
  rw [baseFourEval_def]
  omega

/-- For every `b ∈ natDigitBox p`, `baseFourEval p b ≤ p ^ 4`. -/
theorem baseFourEval_le_pow_four_of_mem_natDigitBox {p : ℕ} {b : Fin 4 → ℕ}
    (hb : b ∈ natDigitBox p) : baseFourEval p b ≤ p ^ 4 := by
  have h0 : b 0 < p := apply_lt_of_mem_natDigitBox hb 0
  have h1 : b 1 < p := apply_lt_of_mem_natDigitBox hb 1
  have h2 : b 2 < p := apply_lt_of_mem_natDigitBox hb 2
  have h3 : b 3 < p := apply_lt_of_mem_natDigitBox hb 3
  suffices baseFourEval p b + 1 ≤ p ^ 4 by omega
  rw [baseFourEval_def]
  calc
    b 0 + p * b 1 + p ^ 2 * b 2 + p ^ 3 * b 3 + 1
        ≤ p + p * b 1 + p ^ 2 * b 2 + p ^ 3 * b 3 := by omega
    _ = p * (b 1 + 1) + p ^ 2 * b 2 + p ^ 3 * b 3 := by ring
    _ ≤ p * p + p ^ 2 * b 2 + p ^ 3 * b 3 := by gcongr; omega
    _ = p ^ 2 * (b 2 + 1) + p ^ 3 * b 3 := by ring
    _ ≤ p ^ 2 * p + p ^ 3 * b 3 := by gcongr; omega
    _ = p ^ 3 * (b 3 + 1) := by ring
    _ ≤ p ^ 3 * p := by gcongr; omega
    _ = p ^ 4 := by ring

/-- Whenever `p ^ 4 ≤ n`, `baseFourEval p` maps `natDigitBox p` into `Finset.Icc 1 n`. -/
theorem baseFourEval_mem_Icc_of_mem_natDigitBox {p n : ℕ} {b : Fin 4 → ℕ}
    (hb : b ∈ natDigitBox p) (hpn : p ^ 4 ≤ n) :
    baseFourEval p b ∈ Finset.Icc 1 n :=
  Finset.mem_Icc.mpr ⟨one_le_baseFourEval_of_mem_natDigitBox hb,
    (baseFourEval_le_pow_four_of_mem_natDigitBox hb).trans hpn⟩

/-- No-carry Freiman `2`-sum reflection for `baseFourEval p` on `natDigitBox p`: since any two
tuples in `natDigitBox p` have coordinate sums at most `2 * (p / 10) < p`, equality of their
`baseFourEval p` sums forces coordinatewise equality of their sums in `Fin 4 → ℕ`. -/
theorem add_eq_of_baseFourEval_add_eq {p : ℕ} {b₁ c₂ b₂ c₁ : Fin 4 → ℕ}
    (hb₁ : b₁ ∈ natDigitBox p) (hc₂ : c₂ ∈ natDigitBox p)
    (hb₂ : b₂ ∈ natDigitBox p) (hc₁ : c₁ ∈ natDigitBox p)
    (hsum : baseFourEval p b₁ + baseFourEval p c₂ = baseFourEval p b₂ + baseFourEval p c₁) :
    b₁ + c₂ = b₂ + c₁ := by
  have hlt : ∀ {u v : Fin 4 → ℕ}, u ∈ natDigitBox p → v ∈ natDigitBox p →
      ∀ i : Fin 4, (u + v) i < p := by
    intro u v hu hv i
    have hu0 := (mem_natDigitBox.mp hu) 0
    have hui := (mem_natDigitBox.mp hu) i
    have hvi := (mem_natDigitBox.mp hv) i
    simp only [Pi.add_apply]
    omega
  apply injOn_baseFourEval p (hlt hb₁ hc₂) (hlt hb₂ hc₁)
  rw [baseFourEval_add, baseFourEval_add, hsum]

/-- Modulo-`p` consequence of `add_eq_of_baseFourEval_add_eq`: equality of `baseFourEval p` sums on
`natDigitBox p` implies equality of sums after coordinatewise reduction to `Fin 4 → ZMod p`. -/
theorem natCast_add_eq_of_baseFourEval_add_eq {p : ℕ} {b₁ c₂ b₂ c₁ : Fin 4 → ℕ}
    (hb₁ : b₁ ∈ natDigitBox p) (hc₂ : c₂ ∈ natDigitBox p)
    (hb₂ : b₂ ∈ natDigitBox p) (hc₁ : c₁ ∈ natDigitBox p)
    (hsum : baseFourEval p b₁ + baseFourEval p c₂ = baseFourEval p b₂ + baseFourEval p c₁) :
    (fun i ↦ (b₁ i : ZMod p)) + (fun i ↦ (c₂ i : ZMod p)) =
      (fun i ↦ (b₂ i : ZMod p)) + (fun i ↦ (c₁ i : ZMod p)) := by
  have heq := add_eq_of_baseFourEval_add_eq hb₁ hc₂ hb₂ hc₁ hsum
  ext i
  have hi : b₁ i + c₂ i = b₂ i + c₁ i := congr_fun heq i
  simpa only [Pi.add_apply, ← Nat.cast_add] using congrArg (Nat.cast : ℕ → ZMod p) hi

/-- Base-`p` evaluation `ψ : (Fin 4 → ZMod p) → ℕ` reading representatives via `ZMod.val`. -/
def modBaseFourEval (p : ℕ) (x : Fin 4 → ZMod p) : ℕ :=
  baseFourEval p fun i ↦ (x i).val

/-- Unfolding identity for `modBaseFourEval`. -/
theorem modBaseFourEval_def (p : ℕ) (x : Fin 4 → ZMod p) :
    modBaseFourEval p x = baseFourEval p fun i ↦ (x i).val :=
  rfl

/-- On tuples from `natDigitBox p`, `modBaseFourEval p` after casting to `ZMod p` agrees with
`baseFourEval p`. -/
@[simp]
theorem modBaseFourEval_natCast_of_mem_natDigitBox {p : ℕ} {b : Fin 4 → ℕ}
    (hb : b ∈ natDigitBox p) :
    modBaseFourEval p (fun i ↦ (b i : ZMod p)) = baseFourEval p b := by
  rw [modBaseFourEval_def]
  congr 1
  ext i
  exact ZMod.val_natCast_of_lt (apply_lt_of_mem_natDigitBox hb i)

/-- Whenever `p ^ 4 ≤ n`, `modBaseFourEval p` maps `modDigitBox p` into `Finset.Icc 1 n`. -/
theorem modBaseFourEval_mem_Icc_of_mem_modDigitBox {p n : ℕ} {x : Fin 4 → ZMod p}
    (hx : x ∈ modDigitBox p) (hpn : p ^ 4 ≤ n) :
    modBaseFourEval p x ∈ Finset.Icc 1 n := by
  obtain ⟨b, hb, rfl⟩ := mem_modDigitBox.mp hx
  rw [modBaseFourEval_natCast_of_mem_natDigitBox hb]
  exact baseFourEval_mem_Icc_of_mem_natDigitBox hb hpn

/-- `modBaseFourEval p` is injective on `modDigitBox p`. -/
theorem injOn_modBaseFourEval_modDigitBox (p : ℕ) :
    (modDigitBox p : Set (Fin 4 → ZMod p)).InjOn (modBaseFourEval p) := by
  rintro x₁ hx₁ x₂ hx₂ h
  obtain ⟨b₁, hb₁, rfl⟩ := mem_modDigitBox.mp hx₁
  obtain ⟨b₂, hb₂, rfl⟩ := mem_modDigitBox.mp hx₂
  rw [modBaseFourEval_natCast_of_mem_natDigitBox hb₁,
    modBaseFourEval_natCast_of_mem_natDigitBox hb₂] at h
  have hb : b₁ = b₂ :=
    injOn_baseFourEval p
      (fun i ↦ apply_lt_of_mem_natDigitBox hb₁ i)
      (fun i ↦ apply_lt_of_mem_natDigitBox hb₂ i) h
  rw [hb]

/-- Freiman `2`-sum reflection for `modBaseFourEval p` on `modDigitBox p`: if
`x₁, y₂, x₂, y₁ ∈ modDigitBox p` satisfy
`modBaseFourEval p x₁ + modBaseFourEval p y₂ = modBaseFourEval p x₂ + modBaseFourEval p y₁`, then
`x₁ + y₂ = x₂ + y₁` in `Fin 4 → ZMod p`. -/
theorem add_eq_of_modBaseFourEval_add_eq {p : ℕ} {x₁ y₂ x₂ y₁ : Fin 4 → ZMod p}
    (hx₁ : x₁ ∈ modDigitBox p) (hy₂ : y₂ ∈ modDigitBox p)
    (hx₂ : x₂ ∈ modDigitBox p) (hy₁ : y₁ ∈ modDigitBox p)
    (hsum : modBaseFourEval p x₁ + modBaseFourEval p y₂ =
      modBaseFourEval p x₂ + modBaseFourEval p y₁) :
    x₁ + y₂ = x₂ + y₁ := by
  obtain ⟨b₁, hb₁, rfl⟩ := mem_modDigitBox.mp hx₁
  obtain ⟨c₂, hc₂, rfl⟩ := mem_modDigitBox.mp hy₂
  obtain ⟨b₂, hb₂, rfl⟩ := mem_modDigitBox.mp hx₂
  obtain ⟨c₁, hc₁, rfl⟩ := mem_modDigitBox.mp hy₁
  rw [modBaseFourEval_natCast_of_mem_natDigitBox hb₁,
    modBaseFourEval_natCast_of_mem_natDigitBox hc₂,
    modBaseFourEval_natCast_of_mem_natDigitBox hb₂,
    modBaseFourEval_natCast_of_mem_natDigitBox hc₁] at hsum
  exact natCast_add_eq_of_baseFourEval_add_eq hb₁ hc₂ hb₂ hc₁ hsum

end DigitBoxAndEncoding

/-! ### Prime-scale grid construction -/

section PrimeScale

private lemma pow_five_le_mul_of_unital_box_bound {p m : ℕ} (hp10 : 10 ≤ p)
    (hcard : ((p ^ 3 - p) * p ^ 2) * (p / 10) ^ 8 ≤ p ^ 8 * m) :
    p ^ 5 ≤ 2 * 20 ^ 8 * m := by
  have hp_div : p ≤ 20 * (p / 10) := by omega
  have hp8 : p ^ 8 ≤ 20 ^ 8 * (p / 10) ^ 8 := by
    calc
      p ^ 8 ≤ (20 * (p / 10)) ^ 8 := Nat.pow_le_pow_left hp_div 8
      _ = 20 ^ 8 * (p / 10) ^ 8 := mul_pow 20 (p / 10) 8
  have hp3 : p ^ 3 ≤ 2 * (p ^ 3 - p) := by
    have h2p : 2 * p ≤ p ^ 3 := by
      calc
        2 * p ≤ p ^ 2 * p := Nat.mul_le_mul_right p (by nlinarith)
        _ = p ^ 3 := by ring
    omega
  have hmul : p ^ 8 * p ^ 5 ≤ p ^ 8 * (2 * 20 ^ 8 * m) := by
    calc
      p ^ 8 * p ^ 5 = p ^ 3 * p ^ 2 * p ^ 8 := by ring
      _ ≤ (2 * (p ^ 3 - p)) * p ^ 2 * (20 ^ 8 * (p / 10) ^ 8) := by gcongr
      _ = 2 * 20 ^ 8 * (((p ^ 3 - p) * p ^ 2) * (p / 10) ^ 8) := by ring
      _ ≤ 2 * 20 ^ 8 * (p ^ 8 * m) := Nat.mul_le_mul_left _ hcard
      _ = p ^ 8 * (2 * 20 ^ 8 * m) := by ring
  exact Nat.le_of_mul_le_mul_left hmul (pow_pos (by omega) 8)

/-- For every prime `p ≥ 11` with `p ^ 4 ≤ n`, shifting `GaloisField.unitalFpFourSet p` into
`modDigitBox p ×ˢ modDigitBox p` and applying `modBaseFourEval p` yields a skew corner-free subset
`S ⊆ [1, n] × [1, n]` satisfying `((p ^ 3 - p) * p ^ 2) * (p / 10) ^ 8 ≤ p ^ 8 * S.card` and
`(p : ℝ) ^ 5 ≤ (2 * 20 ^ 8 : ℝ) * (S.card : ℝ)`. -/
theorem exists_skewCornerFree_Icc_nat_of_prime {p n : ℕ} (hp : p.Prime) (hp11 : 11 ≤ p)
    (hpn : p ^ 4 ≤ n) :
    ∃ S : Finset (ℕ × ℕ),
      S ⊆ Finset.Icc 1 n ×ˢ Finset.Icc 1 n ∧
      IsSkewCornerFree (S : Set (ℕ × ℕ)) ∧
      ((p ^ 3 - p) * p ^ 2) * (p / 10) ^ 8 ≤ p ^ 8 * S.card ∧
      (p : ℝ) ^ 5 ≤ (2 * 20 ^ 8 : ℝ) * (S.card : ℝ) := by
  have : Fact p.Prime := ⟨hp⟩
  let T := GaloisField.unitalFpFourSet p
  let B := modDigitBox p
  obtain ⟨s, hs⟩ := Finset.exists_sub_shift_inter_product_card_ge T B
  let T₀ := (T.image fun q ↦ q - s) ∩ (B ×ˢ B)
  let S : Finset (ℕ × ℕ) := T₀.image (Prod.map (modBaseFourEval p) (modBaseFourEval p))
  have hT₀_sub : (T₀ : Set ((Fin 4 → ZMod p) × (Fin 4 → ZMod p))) ⊆ (B : Set _) ×ˢ (B : Set _) := by
    rw [← Finset.coe_product, Finset.coe_subset]
    exact Finset.inter_subset_right
  have hT₀_free : IsSkewCornerFree (T₀ : Set ((Fin 4 → ZMod p) × (Fin 4 → ZMod p))) := by
    refine IsSkewCornerFree.mono (Finset.coe_subset.mpr Finset.inter_subset_left) ?_
    rw [Finset.coe_image, isSkewCornerFree_image_sub]
    exact GaloisField.isSkewCornerFree_unitalFpFourSet p
  have hS_free : IsSkewCornerFree (S : Set (ℕ × ℕ)) := by
    rw [Finset.coe_image]
    exact hT₀_free.image_of_injOn_add_eq hT₀_sub (injOn_modBaseFourEval_modDigitBox p)
      (fun _ hx₁ _ hy₂ _ hx₂ _ hy₁ hsum ↦ add_eq_of_modBaseFourEval_add_eq hx₁ hy₂ hx₂ hy₁ hsum)
  have hS_sub : S ⊆ Finset.Icc 1 n ×ˢ Finset.Icc 1 n := by
    intro uv huv
    obtain ⟨⟨x, y⟩, hxy, rfl⟩ := Finset.mem_image.mp huv
    have hxyB : (x, y) ∈ B ×ˢ B := Finset.mem_of_mem_inter_right hxy
    obtain ⟨hxB, hyB⟩ := Finset.mem_product.mp hxyB
    exact Finset.mem_product.mpr
      ⟨modBaseFourEval_mem_Icc_of_mem_modDigitBox hxB hpn,
        modBaseFourEval_mem_Icc_of_mem_modDigitBox hyB hpn⟩
  have hS_card : S.card = T₀.card := by
    refine Finset.card_image_of_injOn ?_
    exact ((injOn_modBaseFourEval_modDigitBox p).prodMap
      (injOn_modBaseFourEval_modDigitBox p)).mono hT₀_sub
  have hcard_nat : ((p ^ 3 - p) * p ^ 2) * (p / 10) ^ 8 ≤ p ^ 8 * S.card := by
    have hG : (Fintype.card (Fin 4 → ZMod p)) ^ 2 = p ^ 8 := by
      rw [Fintype.card_fun, ZMod.card, Fintype.card_fin]
      ring
    have hB : B.card ^ 2 = (p / 10) ^ 8 := by
      rw [card_modDigitBox]
      ring
    rw [GaloisField.card_unitalFpFourSet, hB, hG, ← hS_card] at hs
    exact hs
  have hcard_five : p ^ 5 ≤ 2 * 20 ^ 8 * S.card :=
    pow_five_le_mul_of_unital_box_bound (by omega) hcard_nat
  have hcard_real : (p : ℝ) ^ 5 ≤ (2 * 20 ^ 8 : ℝ) * (S.card : ℝ) := by
    exact_mod_cast hcard_five
  exact ⟨S, hS_sub, hS_free, hcard_nat, hcard_real⟩

end PrimeScale

/-! ### Uniform `Ω(n^{5/4})` grid construction and disproof of Pratt's conjecture -/

section MainTheorems

private lemma exists_prime_scale_four {n : ℕ} (hn : 20 ^ 4 ≤ n) :
    ∃ p : ℕ, p.Prime ∧ 11 ≤ p ∧ p ^ 4 ≤ n ∧ n ≤ 16 * p ^ 4 := by
  let k := Nat.findGreatest (fun m ↦ m ^ 4 ≤ n) n
  have hk20 : 20 ≤ k := Nat.le_findGreatest (by omega) hn
  have hk4 : k ^ 4 ≤ n :=
    Nat.findGreatest_spec (P := fun m ↦ m ^ 4 ≤ n) (Nat.zero_le n) (Nat.zero_le n)
  have hk1_le_n : k + 1 ≤ n := by
    have hk_lt : k + 1 ≤ k ^ 4 := by
      calc
        k + 1 ≤ 20 ^ 3 * k := by omega
        _ ≤ k ^ 3 * k := Nat.mul_le_mul_right k (Nat.pow_le_pow_left hk20 3)
        _ = k ^ 4 := by ring
    exact hk_lt.trans hk4
  have hnk1 : n < (k + 1) ^ 4 :=
    Nat.lt_of_not_ge
      (Nat.findGreatest_is_greatest (P := fun m ↦ m ^ 4 ≤ n) (lt_add_one k) hk1_le_n)
  obtain ⟨p, hp, hgt, hle⟩ := Nat.exists_prime_lt_and_le_two_mul (k / 2) (by omega)
  have hp11 : 11 ≤ p := by omega
  have hp_le_k : p ≤ k := by omega
  have hp4 : p ^ 4 ≤ n := (Nat.pow_le_pow_left hp_le_k 4).trans hk4
  have hk1_le_2p : k + 1 ≤ 2 * p := by omega
  have hn_le : n ≤ 16 * p ^ 4 := by
    calc
      n ≤ (k + 1) ^ 4 := hnk1.le
      _ ≤ (2 * p) ^ 4 := Nat.pow_le_pow_left hk1_le_2p 4
      _ = 16 * p ^ 4 := by ring
  exact ⟨p, hp, hp11, hp4, hn_le⟩

private lemma rpow_five_div_four_sixteen_mul_pow_four (p : ℕ) :
    ((16 : ℝ) * (p : ℝ) ^ 4) ^ ((5 : ℝ) / 4) = 32 * (p : ℝ) ^ 5 := by
  rw [Real.mul_rpow (by norm_num) (by positivity)]
  have h16 : (16 : ℝ) ^ ((5 : ℝ) / 4) = 32 := by
    have h2 : (16 : ℝ) = (2 : ℝ) ^ (4 : ℝ) := by norm_num
    rw [h2, ← Real.rpow_mul (by norm_num)]
    norm_num
  have hp4 : ((p : ℝ) ^ 4) ^ ((5 : ℝ) / 4) = (p : ℝ) ^ 5 := by
    rw [← Real.rpow_natCast (p : ℝ) 4, ← Real.rpow_mul (Nat.cast_nonneg p)]
    norm_num
  rw [h16, hp4]

/-- Uniform `Ω(n^{5/4})` lower bound on skew corner-free subsets of `[1, n] × [1, n]` in
`ℕ × ℕ`. -/
theorem exists_skewCornerFree_Icc_nat :
    ∃ c : ℝ, 0 < c ∧ ∀ n : ℕ,
      ∃ S : Finset (ℕ × ℕ),
        S ⊆ Finset.Icc 1 n ×ˢ Finset.Icc 1 n ∧
        IsSkewCornerFree (S : Set (ℕ × ℕ)) ∧
        c * (n : ℝ) ^ ((5 : ℝ) / 4) ≤ (S.card : ℝ) := by
  let c : ℝ := 1 / (64 * 20 ^ 8 : ℝ)
  have hc_pos : 0 < c := by positivity
  refine ⟨c, hc_pos, fun n ↦ ?_⟩
  rcases eq_or_ne n 0 with rfl | hn0
  · refine ⟨∅, Finset.empty_subset _, ?_, ?_⟩
    · rw [Finset.coe_empty]
      exact isSkewCornerFree_empty
    · rw [Nat.cast_zero, Real.zero_rpow (by norm_num), mul_zero, Finset.card_empty, Nat.cast_zero]
  · rcases lt_or_ge n (20 ^ 4) with hn_small | hn_large
    · refine ⟨{(1, 1)}, ?_, ?_, ?_⟩
      · refine Finset.singleton_subset_iff.mpr (Finset.mem_product.mpr ⟨?_, ?_⟩) <;>
          exact Finset.mem_Icc.mpr ⟨ le_rfl, Nat.pos_of_ne_zero hn0⟩
      · rw [Finset.coe_singleton]
        exact isSkewCornerFree_singleton (1, 1)
      · have hn_le : (n : ℝ) ≤ (20 : ℝ) ^ 4 := by exact_mod_cast hn_small.le
        have hrpow : (n : ℝ) ^ ((5 : ℝ) / 4) ≤ (20 : ℝ) ^ 5 := by
          calc
            (n : ℝ) ^ ((5 : ℝ) / 4) ≤ ((20 : ℝ) ^ 4) ^ ((5 : ℝ) / 4) :=
              Real.rpow_le_rpow (Nat.cast_nonneg n) hn_le (by norm_num)
            _ = (20 : ℝ) ^ 5 := by
              rw [← Real.rpow_natCast (20 : ℝ) 4, ← Real.rpow_mul (by norm_num)]
              norm_num
        rw [Finset.card_singleton, Nat.cast_one]
        have hc20 : c * (20 : ℝ) ^ 5 ≤ 1 := by
          dsimp only [c]
          norm_num
        exact (mul_le_mul_of_nonneg_left hrpow hc_pos.le).trans hc20
    · obtain ⟨p, hp, hp11, hp4, hn_le⟩ := exists_prime_scale_four hn_large
      obtain ⟨S, hS_sub, hS_free, -, hS_card⟩ :=
        exists_skewCornerFree_Icc_nat_of_prime hp hp11 hp4
      refine ⟨S, hS_sub, hS_free, ?_⟩
      have hn_real : (n : ℝ) ≤ 16 * (p : ℝ) ^ 4 := by exact_mod_cast hn_le
      have hrpow : (n : ℝ) ^ ((5 : ℝ) / 4) ≤ (64 * 20 ^ 8 : ℝ) * (S.card : ℝ) := by
        calc
          (n : ℝ) ^ ((5 : ℝ) / 4) ≤ ((16 : ℝ) * (p : ℝ) ^ 4) ^ ((5 : ℝ) / 4) :=
            Real.rpow_le_rpow (Nat.cast_nonneg n) hn_real (by norm_num)
          _ = 32 * (p : ℝ) ^ 5 := rpow_five_div_four_sixteen_mul_pow_four p
          _ ≤ 32 * ((2 * 20 ^ 8 : ℝ) * (S.card : ℝ)) :=
            mul_le_mul_of_nonneg_left hS_card (by norm_num)
          _ = (64 * 20 ^ 8 : ℝ) * (S.card : ℝ) := by ring
      calc
        c * (n : ℝ) ^ ((5 : ℝ) / 4) ≤ c * ((64 * 20 ^ 8 : ℝ) * (S.card : ℝ)) :=
          mul_le_mul_of_nonneg_left hrpow hc_pos.le
        _ = (S.card : ℝ) := by
          dsimp only [c]
          ring

/-- Uniform `Ω(n^{5/4})` lower bound on skew corner-free subsets of `[1, n] × [1, n]` in
`ℤ × ℤ`. -/
theorem exists_skewCornerFree_Icc_int :
    ∃ c : ℝ, 0 < c ∧ ∀ n : ℕ,
      ∃ S : Finset (ℤ × ℤ),
        S ⊆ Finset.Icc 1 (n : ℤ) ×ˢ Finset.Icc 1 (n : ℤ) ∧
        IsSkewCornerFree (S : Set (ℤ × ℤ)) ∧
        c * (n : ℝ) ^ ((5 : ℝ) / 4) ≤ (S.card : ℝ) := by
  obtain ⟨c, hc, hnat⟩ := exists_skewCornerFree_Icc_nat
  refine ⟨c, hc, fun n ↦ ?_⟩
  obtain ⟨S₀, hS₀_sub, hS₀_free, hS₀_card⟩ := hnat n
  let f : ℕ × ℕ → ℤ × ℤ := Prod.map (Nat.cast : ℕ → ℤ) (Nat.cast : ℕ → ℤ)
  let S : Finset (ℤ × ℤ) := S₀.image f
  have hf_inj : Function.Injective f := Nat.cast_injective.prodMap Nat.cast_injective
  refine ⟨S, ?_, isSkewCornerFree_coe_image_natCast.mpr hS₀_free, ?_⟩
  · intro pq hpq
    obtain ⟨⟨x, y⟩, hxy, rfl⟩ := Finset.mem_image.mp hpq
    obtain ⟨hx, hy⟩ := Finset.mem_product.mp (hS₀_sub hxy)
    obtain ⟨hx1, hxn⟩ := Finset.mem_Icc.mp hx
    obtain ⟨hy1, hyn⟩ := Finset.mem_Icc.mp hy
    refine Finset.mem_product.mpr ⟨Finset.mem_Icc.mpr ⟨?_, ?_⟩, Finset.mem_Icc.mpr ⟨?_, ?_⟩⟩
    · dsimp only [f, Prod.map_apply]
      exact_mod_cast hx1
    · dsimp only [f, Prod.map_apply]
      exact_mod_cast hxn
    · dsimp only [f, Prod.map_apply]
      exact_mod_cast hy1
    · dsimp only [f, Prod.map_apply]
      exact_mod_cast hyn
  · rwa [Finset.card_image_of_injective S₀ hf_inj]

/-- Uniform `Ω(n^{5/4})` lower bound on subsets of `[1, n] × [1, n] ⊂ ℤ × ℤ` containing no skew
corner triples `(x, y), (x, y + d), (x + d, y')` with `d ≠ 0`. -/
theorem exists_no_skew_corners_Icc_int :
    ∃ c : ℝ, 0 < c ∧ ∀ n : ℕ,
      ∃ S : Finset (ℤ × ℤ),
        S ⊆ Finset.Icc 1 (n : ℤ) ×ˢ Finset.Icc 1 (n : ℤ) ∧
        (∀ x y y' d : ℤ, d ≠ 0 → ¬ ((x, y) ∈ S ∧ (x, y + d) ∈ S ∧ (x + d, y') ∈ S)) ∧
        c * (n : ℝ) ^ ((5 : ℝ) / 4) ≤ (S.card : ℝ) := by
  obtain ⟨c, hc, hint⟩ := exists_skewCornerFree_Icc_int
  refine ⟨c, hc, fun n ↦ ?_⟩
  obtain ⟨S, hS_sub, hS_free, hS_card⟩ := hint n
  exact ⟨S, hS_sub, isSkewCornerFree_coe_iff_no_triple.mp hS_free, hS_card⟩

/-- Maximum cardinality of a skew corner-free subset of `[1, n] × [1, n]` in `ℤ × ℤ`. -/
noncomputable def maxSkewCornerFreeCard (n : ℕ) : ℕ :=
  sSup (Finset.card ''
    {S : Finset (ℤ × ℤ) |
      S ⊆ Finset.Icc 1 (n : ℤ) ×ˢ Finset.Icc 1 (n : ℤ) ∧
      IsSkewCornerFree (S : Set (ℤ × ℤ))})

/-- Unfolding identity for `maxSkewCornerFreeCard`. -/
theorem maxSkewCornerFreeCard_def (n : ℕ) :
    maxSkewCornerFreeCard n =
      sSup (Finset.card ''
        {S : Finset (ℤ × ℤ) |
          S ⊆ Finset.Icc 1 (n : ℤ) ×ˢ Finset.Icc 1 (n : ℤ) ∧
          IsSkewCornerFree (S : Set (ℤ × ℤ))}) :=
  rfl

private lemma card_Icc_int_prod (n : ℕ) :
    (Finset.Icc 1 (n : ℤ) ×ˢ Finset.Icc 1 (n : ℤ)).card = n ^ 2 := by
  rw [Finset.card_product, Int.card_Icc, add_sub_cancel_right, Int.toNat_natCast, sq]

private lemma nonempty_skewCornerFree_cards (n : ℕ) :
    (Finset.card ''
      {S : Finset (ℤ × ℤ) |
        S ⊆ Finset.Icc 1 (n : ℤ) ×ˢ Finset.Icc 1 (n : ℤ) ∧
        IsSkewCornerFree (S : Set (ℤ × ℤ))}).Nonempty :=
  ⟨0, ∅, ⟨Finset.empty_subset _, by rw [Finset.coe_empty]; exact isSkewCornerFree_empty⟩,
    Finset.card_empty⟩

private lemma bddAbove_skewCornerFree_cards (n : ℕ) :
    BddAbove (Finset.card ''
      {S : Finset (ℤ × ℤ) |
        S ⊆ Finset.Icc 1 (n : ℤ) ×ˢ Finset.Icc 1 (n : ℤ) ∧
        IsSkewCornerFree (S : Set (ℤ × ℤ))}) := by
  refine ⟨n ^ 2, ?_⟩
  rintro m ⟨S, ⟨hS_sub, -⟩, rfl⟩
  exact (Finset.card_le_card hS_sub).trans_eq (card_Icc_int_prod n)

/-- Every skew corner-free subset `S ⊆ [1, n] × [1, n]` in `ℤ × ℤ` has cardinality at most
`maxSkewCornerFreeCard n`. -/
theorem IsSkewCornerFree.card_le_maxSkewCornerFreeCard {n : ℕ} {S : Finset (ℤ × ℤ)}
    (hS : S ⊆ Finset.Icc 1 (n : ℤ) ×ˢ Finset.Icc 1 (n : ℤ))
    (hfree : IsSkewCornerFree (S : Set (ℤ × ℤ))) :
    S.card ≤ maxSkewCornerFreeCard n :=
  le_csSup (bddAbove_skewCornerFree_cards n) ⟨S, ⟨hS, hfree⟩, rfl⟩

/-- `maxSkewCornerFreeCard n` is attained by a skew corner-free subset of
`[1, n] × [1, n] ⊂ ℤ × ℤ`. -/
theorem maxSkewCornerFreeCard_spec (n : ℕ) :
    ∃ S : Finset (ℤ × ℤ),
      S ⊆ Finset.Icc 1 (n : ℤ) ×ˢ Finset.Icc 1 (n : ℤ) ∧
      IsSkewCornerFree (S : Set (ℤ × ℤ)) ∧
      S.card = maxSkewCornerFreeCard n := by
  obtain ⟨S, ⟨hS_sub, hS_free⟩, hcard⟩ :=
    Nat.sSup_mem (nonempty_skewCornerFree_cards n) (bddAbove_skewCornerFree_cards n)
  exact ⟨S, hS_sub, hS_free, hcard⟩

/-- Trivial ambient-grid upper bound `maxSkewCornerFreeCard n ≤ n ^ 2`. -/
theorem maxSkewCornerFreeCard_le_sq (n : ℕ) : maxSkewCornerFreeCard n ≤ n ^ 2 := by
  refine csSup_le (nonempty_skewCornerFree_cards n) ?_
  rintro m ⟨S, ⟨hS_sub, -⟩, rfl⟩
  exact (Finset.card_le_card hS_sub).trans_eq (card_Icc_int_prod n)

@[simp]
theorem maxSkewCornerFreeCard_zero : maxSkewCornerFreeCard 0 = 0 :=
  Nat.eq_zero_of_le_zero (maxSkewCornerFreeCard_le_sq 0)

@[simp]
theorem maxSkewCornerFreeCard_one : maxSkewCornerFreeCard 1 = 1 := by
  refine le_antisymm (maxSkewCornerFreeCard_le_sq 1) ?_
  have hsub : ({(1, 1)} : Finset (ℤ × ℤ)) ⊆ Finset.Icc 1 (1 : ℤ) ×ˢ Finset.Icc 1 (1 : ℤ) := by
    simp
  have hfree : IsSkewCornerFree (({(1, 1)} : Finset (ℤ × ℤ)) : Set (ℤ × ℤ)) := by
    rw [Finset.coe_singleton]
    exact isSkewCornerFree_singleton (1, 1)
  simpa using hfree.card_le_maxSkewCornerFreeCard hsub

/-- Asymptotic `Ω(n^{5/4})` lower bound on `maxSkewCornerFreeCard` in `Asymptotics.IsBigO` form:
`n^{5/4} = O(maxSkewCornerFreeCard n)` as `n → ∞`. -/
theorem rpow_five_div_four_isBigO_maxSkewCornerFreeCard :
    (fun n : ℕ ↦ (n : ℝ) ^ ((5 : ℝ) / 4)) =O[Filter.atTop]
      (fun n : ℕ ↦ (maxSkewCornerFreeCard n : ℝ)) := by
  obtain ⟨c, hc, hint⟩ := exists_skewCornerFree_Icc_int
  refine Asymptotics.IsBigO.of_bound c⁻¹ (Filter.Eventually.of_forall fun n ↦ ?_)
  obtain ⟨S, hS_sub, hS_free, hS_card⟩ := hint n
  have hle_max : (S.card : ℝ) ≤ (maxSkewCornerFreeCard n : ℝ) := by
    exact_mod_cast hS_free.card_le_maxSkewCornerFreeCard hS_sub
  have hnonneg : 0 ≤ (n : ℝ) ^ ((5 : ℝ) / 4) := by positivity
  rw [Real.norm_of_nonneg hnonneg, Real.norm_of_nonneg (Nat.cast_nonneg _)]
  calc
    (n : ℝ) ^ ((5 : ℝ) / 4) = c⁻¹ * (c * (n : ℝ) ^ ((5 : ℝ) / 4)) := by
      rw [← mul_assoc, inv_mul_cancel₀ hc.ne', one_mul]
    _ ≤ c⁻¹ * (maxSkewCornerFreeCard n : ℝ) :=
      mul_le_mul_of_nonneg_left (hS_card.trans hle_max) (inv_nonneg.mpr hc.le)

/-- For every exponent shift `ε < 1 / 4`, `maxSkewCornerFreeCard n` is not `O(n ^ (1 + ε))` as
`n → ∞`. -/
theorem not_maxSkewCornerFreeCard_isBigO_rpow {ε : ℝ} (hε : ε < 1 / 4) :
    ¬ ((fun n : ℕ ↦ (maxSkewCornerFreeCard n : ℝ)) =O[Filter.atTop]
        (fun n : ℕ ↦ (n : ℝ) ^ (1 + ε))) := by
  intro hbigO
  have htrans := rpow_five_div_four_isBigO_maxSkewCornerFreeCard.trans hbigO
  rw [Asymptotics.isBigO_iff'] at htrans
  obtain ⟨M, hM, h_ev⟩ := htrans
  rw [Filter.eventually_atTop] at h_ev
  obtain ⟨N, hN⟩ := h_ev
  let δ : ℝ := 1 / 4 - ε
  have hδ : 0 < δ := by
    dsimp only [δ]
    linarith
  let B : ℕ := ⌊M ^ (1 / δ)⌋₊ + 1
  let n : ℕ := max N (max 1 B)
  have hnN : N ≤ n := le_max_left _ _
  have hn1 : 1 ≤ n := (le_max_left 1 B).trans (le_max_right N _)
  have hnB : B ≤ n := (le_max_right 1 B).trans (le_max_right N _)
  have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast hn1
  have h_ineq := hN n hnN
  rw [Real.norm_of_nonneg (by positivity), Real.norm_of_nonneg (by positivity)] at h_ineq
  have hsub : (n : ℝ) ^ δ ≤ M := by
    have hmul : (n : ℝ) ^ δ * (n : ℝ) ^ (1 + ε) = (n : ℝ) ^ ((5 : ℝ) / 4) := by
      rw [← Real.rpow_add hn_pos]
      congr 1
      dsimp only [δ]
      ring
    rw [← hmul] at h_ineq
    exact le_of_mul_le_mul_right h_ineq (Real.rpow_pos_of_pos hn_pos (1 + ε))
  have hn_le_M : (n : ℝ) ≤ M ^ (1 / δ) := by
    calc
      (n : ℝ) = ((n : ℝ) ^ δ) ^ (1 / δ) := by
        rw [← Real.rpow_mul hn_pos.le, mul_one_div_cancel hδ.ne', Real.rpow_one]
      _ ≤ M ^ (1 / δ) := Real.rpow_le_rpow (by positivity) hsub (by positivity)
  have hM_lt_B : M ^ (1 / δ) < (B : ℝ) := by
    dsimp only [B]
    push_cast
    exact Nat.lt_floor_add_one (M ^ (1 / δ))
  have hB_le_n : (B : ℝ) ≤ (n : ℝ) := by exact_mod_cast hnB
  linarith

/-- Disproof of Pratt's `O(n^{1 + ε})` prediction: it is false that for every `ε > 0` there exists
`C > 0` bounding the cardinality of all skew corner-free subsets of `[1, n] × [1, n] ⊂ ℤ × ℤ` by
`C * n ^ (1 + ε)`. -/
theorem not_forall_eps_skewCornerFree_bound :
    ¬ ∀ ε : ℝ, 0 < ε → ∃ C : ℝ, 0 < C ∧ ∀ n : ℕ, 1 ≤ n →
      ∀ S : Finset (ℤ × ℤ),
        S ⊆ Finset.Icc 1 (n : ℤ) ×ˢ Finset.Icc 1 (n : ℤ) →
        IsSkewCornerFree (S : Set (ℤ × ℤ)) →
        (S.card : ℝ) ≤ C * (n : ℝ) ^ (1 + ε) := by
  intro hall
  obtain ⟨C, hC, hbound⟩ := hall (1 / 8) (by norm_num)
  refine not_maxSkewCornerFreeCard_isBigO_rpow (ε := 1 / 8) (by norm_num) ?_
  refine Asymptotics.IsBigO.of_bound C ?_
  rw [Filter.eventually_atTop]
  refine ⟨1, fun n hn ↦ ?_⟩
  obtain ⟨S, hS_sub, hS_free, hS_card⟩ := maxSkewCornerFreeCard_spec n
  rw [Real.norm_of_nonneg (Nat.cast_nonneg _), Real.norm_of_nonneg (by positivity), ← hS_card]
  exact hbound n hn S hS_sub hS_free

end MainTheorems

end Papers.arxiv_2401_17507
