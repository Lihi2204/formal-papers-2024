module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Luka Milićević, "Good bounds for sets
   lacking skew corners", arXiv:2404.07180, https://arxiv.org/abs/2404.07180v2. Original paper
   copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2404_07180.KelleyMeka1DSifting
public import Papers.arxiv_2404_07180.AlmostPeriodicity

import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Data.Int.Interval

/-!
# One-Dimensional Kelley–Meka Density Increment and Roth Bound

Completes the one-dimensional Kelley–Meka argument on regular chordal Bohr sets in `ZMod N`
(`Odd N`) under standard Lean axioms, providing the quantitative Roth bound consumed by
Corollary 2 in Luka Milićević's *Good bounds for sets lacking skew corners*
(`arXiv:2404.07180v2`):

1. **Steps 5–6 density increment (`km1d_density_increment`)**: combines
   `km1d_sifting_or_increment` (`KelleyMeka1DSifting`) with `almost_periodicity_sub`
   (`AlmostPeriodicity`) to obtain either a density increment on a regular sub-Bohr set `B'` of
   radius `≤ 2` and rank `≤ d + d'`, or a contradiction when the Bohr set is too small.
2. **Bohr-set iteration (`roth_kelley_meka_zmod`)**: iterates `km1d_density_increment` from
   `BohrSet.univBohr N` until the smallness condition fails, yielding
   `Real.log N ≤ C_km * (Real.log (2 * α⁻¹)) ^ (2 * km1dConstNat + 3)`.
3. **Integer interval Roth bounds (`roth_kelley_meka_bound`, `roth_kelley_meka_bound_all`)**:
   embeds 3-AP-free subsets `S ⊆ Finset.Icc 1 m` into `ZMod (2 * m + 1)` and deduces
   `(#S : ℝ) ≤ Real.exp (-c₀ * (Real.log m) ^ c₀) * m` for `3 ≤ m` (and with prefactor `2` for
   all `m : ℕ`).

## Main declarations

* `Papers.arxiv_2404_07180.km1dConstNat`, `Papers.arxiv_2404_07180.km1dConstNat_def`,
  `Papers.arxiv_2404_07180.km1dConst`, `Papers.arxiv_2404_07180.km1dConst_def`,
  `Papers.arxiv_2404_07180.one_le_km1dConst`, `Papers.arxiv_2404_07180.km1dConst_pos`
* `Papers.arxiv_2404_07180.km1d_density_increment`
* `Papers.arxiv_2404_07180.roth_kelley_meka_zmod`
* `Papers.arxiv_2404_07180.roth_kelley_meka_bound`,
  `Papers.arxiv_2404_07180.roth_kelley_meka_bound_all`

## Source correspondence

* Section 1, Corollary 2 (`main.tex` lines 266–274): 1D Kelley–Meka Roth bound
  (`roth_kelley_meka_bound`, `roth_kelley_meka_bound_all`) via `km1d_density_increment` and
  `roth_kelley_meka_zmod`.

## Formalization Notes

None in this file.
-/

public section

open Finset
open scoped BigOperators Pointwise

namespace Papers.arxiv_2404_07180

/-! ### 1. Constants and Elementary Helpers -/

section ConstantsAndHelpers

/-- Explicit natural exponent `2 ^ 220` governing the 1D Kelley–Meka density increment
(`km1d_density_increment`). -/
def km1dConstNat : ℕ := 2 ^ 220

/-- Definitional unfolding of `km1dConstNat`. -/
theorem km1dConstNat_def : km1dConstNat = 2 ^ 220 := by rfl

/-- Explicit real constant `(2 : ℝ) ^ 220` in `km1d_density_increment`. -/
def km1dConst : ℝ := (km1dConstNat : ℝ)

/-- Definitional unfolding of `km1dConst`. -/
theorem km1dConst_def : km1dConst = (2 : ℝ) ^ 220 := by
  rw [km1dConst, km1dConstNat, Nat.cast_pow, Nat.cast_ofNat]

/-- Lower bound `1 ≤ km1dConst`. -/
theorem one_le_km1dConst : 1 ≤ km1dConst := by
  rw [km1dConst_def]
  exact one_le_pow₀ one_le_two

/-- Strict positivity `0 < km1dConst`. -/
theorem km1dConst_pos : 0 < km1dConst :=
  zero_lt_one.trans_le one_le_km1dConst

private lemma two_pow_le_km1dConst {k : ℕ} (hk : k ≤ 220) : (2 : ℝ) ^ k ≤ km1dConst := by
  rw [km1dConst_def]
  exact pow_le_pow_right₀ one_le_two hk

private lemma nat_add_one_le_two_pow : ∀ n : ℕ, n + 1 ≤ 2 ^ n
  | 0 => le_rfl
  | n + 1 => by
    have ih := nat_add_one_le_two_pow n
    rw [pow_succ']
    omega

private lemma setInd_image_sub {G : Type*} [AddCommGroup G] [DecidableEq G] (A : Finset G)
    (x₀ w : G) : setInd (A.image (· - x₀)) w = setInd A (x₀ + w) := by
  have hiff : w ∈ A.image (· - x₀) ↔ x₀ + w ∈ A := Finset.mem_image.trans
    ⟨by rintro ⟨z, hz, rfl⟩; simpa [add_sub_cancel] using hz,
     fun h ↦ ⟨x₀ + w, h, by abel⟩⟩
  by_cases h : x₀ + w ∈ A <;> simp [hiff, h]

private lemma finAvg_mul_setInd_subset {α : Type*} [DecidableEq α] {B Z : Finset α}
    (hZ : Z ⊆ B) (hZne : Z.Nonempty) (f : α → ℝ) :
    finAvg B (fun z ↦ f z * setInd Z z) = ((#Z : ℝ) / (#B : ℝ)) * finAvg Z f := by
  rw [finAvg_def, finAvg_def, show ∑ z ∈ B, f z * setInd Z z = ∑ z ∈ Z, f z by
    rw [Finset.sum_congr rfl fun z _ ↦ show f z * setInd Z z = if z ∈ Z then f z else 0 by
      by_cases hz : z ∈ Z <;> simp [hz], ← Finset.sum_filter, Finset.filter_mem_eq_inter,
      Finset.inter_eq_right.mpr hZ]]
  have hZpos : (#Z : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hZne.card_pos.ne'
  field_simp [hZpos]

private lemma exists_mem_le_of_le_finAvg {α : Type*} {S : Finset α} (hS : S.Nonempty)
    {f : α → ℝ} {c : ℝ} (hc : c ≤ finAvg S f) : ∃ x ∈ S, c ≤ f x := by
  rw [finAvg_def, le_inv_mul_iff₀ (Nat.cast_pos.mpr hS.card_pos), ← nsmul_eq_mul,
    ← Finset.sum_const] at hc
  exact Finset.exists_le_of_sum_le hS hc

private lemma exists_mem_lt_of_finAvg_lt {α : Type*} {S : Finset α}
    {f g : α → ℝ} (hlt : finAvg S f < finAvg S g) : ∃ x ∈ S, f x < g x := by
  rw [finAvg_def, finAvg_def] at hlt
  exact Finset.exists_lt_of_sum_lt (lt_of_mul_lt_mul_left hlt
    (inv_nonneg.mpr (Nat.cast_nonneg _)))

private lemma carrier_eq_univ_of_two_le_radius {N : ℕ} [NeZero N] {B : BohrSet N}
    (hB : 2 ≤ B.radius) : B.carrier = Finset.univ := by
  ext x
  simp only [BohrSet.mem_carrier_iff, Finset.mem_univ, iff_true]
  intro r _
  have h1 : ‖(ZMod.stdAddChar (r * x) : ℂ)‖ = 1 := by simp [ZMod.stdAddChar_apply]
  exact (norm_sub_le _ _).trans (by rw [h1, norm_one]; linarith only [hB])

private lemma km1d_mu0_bounds {d : ℕ} (hd : 1 ≤ d) {α : ℝ} (hα0 : 0 < α) (hα1 : α ≤ 1) :
    let μ₀ : ℝ :=
      (α / (2 * (d : ℝ))) ^ (km1dConstNat * (⌈Real.log (2 * α⁻¹) / Real.log 2⌉₊ + 1))
    0 < μ₀ ∧ μ₀ ≤ 1 ∧ 72 * μ₀ * (d : ℝ) ≤ 1 / 100 := by
  intro μ₀
  have hd1 : (1 : ℝ) ≤ d := Nat.one_le_cast.mpr hd
  let b : ℝ := α / (2 * (d : ℝ))
  have hb0 : 0 < b := div_pos hα0 (by linarith)
  have hb_ub : b ≤ 1 / (2 * (d : ℝ)) := div_le_div_of_nonneg_right hα1 (by linarith)
  have hb1 : b ≤ 1 := hb_ub.trans (div_le_one_of_le₀ (by linarith) (by linarith))
  have hexp20 : 20 ≤ km1dConstNat * (⌈Real.log (2 * α⁻¹) / Real.log 2⌉₊ + 1) := by
    have h1 : 20 ≤ km1dConstNat := by
      rw [km1dConstNat]
      exact le_trans (by decide) (Nat.pow_le_pow_right (by decide) (by decide : 5 ≤ 220))
    exact h1.trans (Nat.le_mul_of_pos_right _ (Nat.succ_pos _))
  have hμ₀_le : μ₀ ≤ (1 / (2 * (d : ℝ))) ^ 20 :=
    (pow_le_pow_of_le_one hb0.le hb1 hexp20).trans (pow_le_pow_left₀ hb0.le hb_ub 20)
  have h12 : 72 * (d : ℝ) * (1 / (2 * (d : ℝ))) ^ 20 ≤ 36 * (1 / 2 : ℝ) ^ 19 := by
    rw [show 72 * (d : ℝ) * (1 / (2 * (d : ℝ))) ^ 20 =
      (36 / (d : ℝ) ^ 19) * (1 / 2 : ℝ) ^ 19 by field_simp; ring]
    exact mul_le_mul_of_nonneg_right (div_le_self (by norm_num) (one_le_pow₀ hd1)) (by norm_num)
  refine ⟨pow_pos hb0 _, pow_le_one₀ hb0.le hb1, ?_⟩
  have hmul := mul_le_mul_of_nonneg_left hμ₀_le (by positivity : 0 ≤ 72 * (d : ℝ))
  linarith [hmul.trans h12]

private lemma alpha_le_two_thirds_plus_of_smallness {N : ℕ} [NeZero N] {d : ℕ}
    (B : BohrSet N) (hB_reg : B.IsRegular) (hrank : B.rank ≤ d)
    {A : Finset (ZMod N)} (hA_sub : A ⊆ B.carrier) (hA_ne : A.Nonempty)
    (hA_free : ThreeAPFree (A : Set (ZMod N))) {μ₀ : ℝ} (hμ₀_nn : 0 ≤ μ₀)
    (hμ₀_small : 72 * μ₀ * (d : ℝ) ≤ 1 / 100)
    (hBμ₀_card : 9 * ((#A : ℝ) / (#B.carrier : ℝ))⁻¹ ^ 3 ≤ (#(B.dilate μ₀).carrier : ℝ)) :
    let α : ℝ := (#A : ℝ) / (#B.carrier : ℝ)
    α ≤ 67 / 100 ∧ 1 < Real.log (2 * α⁻¹) := by
  intro α
  have hB_pos : (0 : ℝ) < #B.carrier := Nat.cast_pos.mpr B.card_carrier_pos
  have hα0 : 0 < α := div_pos (Nat.cast_pos.mpr hA_ne.card_pos) hB_pos
  have hα1 : α ≤ 1 := (div_le_one hB_pos).mpr (Nat.cast_le.mpr (Finset.card_le_card hA_sub))
  have h9_le : 9 ≤ #(B.dilate μ₀).carrier := by
    have h1 : (1 : ℝ) ≤ α⁻¹ ^ 3 := one_le_pow₀ ((one_le_inv₀ hα0).mpr hα1)
    exact_mod_cast (by linarith [hBμ₀_card] : (9 : ℝ) ≤ (#(B.dilate μ₀).carrier : ℝ))
  obtain ⟨s, hs_mem, hs_ne⟩ : ∃ s ∈ (B.dilate μ₀).carrier, s ≠ 0 := by
    by_contra hnone
    push Not at hnone
    have hsub : (B.dilate μ₀).carrier ⊆ {0} := fun x hx ↦
      Finset.mem_singleton.mpr (hnone x hx)
    have hcard := (Finset.card_le_card hsub).trans_eq (Finset.card_singleton (0 : ZMod N))
    omega
  have h2s_mem : s + s ∈ (B.dilate (2 * μ₀)).carrier := by
    rw [show 2 * μ₀ = μ₀ + μ₀ by ring]
    exact B.mem_dilate_add hμ₀_nn hμ₀_nn hs_mem hs_mem
  have hpt : ∀ x : ZMod N, setInd A x + setInd A (x + s) + setInd A (x + (s + s)) ≤ 2 := by
    intro x
    by_cases h1 : x ∈ A
    · by_cases h2 : x + s ∈ A
      · by_cases h3 : x + (s + s) ∈ A
        · have heq : x + (x + (s + s)) = (x + s) + (x + s) := by abel
          have h0 : x = x + s := hA_free h1 h2 h3 heq
          exact absurd (add_left_cancel (a := x) (by simpa using h0.symm)) hs_ne
        · rw [setInd_of_notMem h3, add_zero]
          linarith [setInd_le_one A x, setInd_le_one A (x + s)]
      · rw [setInd_of_notMem h2, add_zero]
        linarith [setInd_le_one A x, setInd_le_one A (x + (s + s))]
    · rw [setInd_of_notMem h1, zero_add]
      linarith [setInd_le_one A (x + s), setInd_le_one A (x + (s + s))]
  have havg_sum : finAvg B.carrier (setInd A) +
      finAvg B.carrier (fun x ↦ setInd A (x + s)) +
      finAvg B.carrier (fun x ↦ setInd A (x + (s + s))) ≤ 2 := by
    rw [← finAvg_add, ← finAvg_add]
    exact (finAvg_le_finAvg fun x _ ↦ hpt x).trans_eq (finAvg_const B.carrier_nonempty 2)
  have hA_avg : finAvg B.carrier (setInd A) = α := finAvg_setInd_of_subset hA_sub
  have hsh1 := (abs_le.mp (BohrSet.abs_finAvg_shift_sub_le B hB_reg hμ₀_nn hs_mem
    (setInd A) (abs_setInd_le_one A))).1
  have hsh2 := (abs_le.mp (BohrSet.abs_finAvg_shift_sub_le B hB_reg (by linarith) h2s_mem
    (setInd A) (abs_setInd_le_one A))).1
  have hrk_μ : 24 * μ₀ * (B.rank : ℝ) ≤ 24 * μ₀ * (d : ℝ) :=
    mul_le_mul_of_nonneg_left (Nat.cast_le.mpr hrank) (by positivity)
  have hrk_2μ : 24 * (2 * μ₀) * (B.rank : ℝ) ≤ 48 * μ₀ * (d : ℝ) :=
    (mul_le_mul_of_nonneg_left (Nat.cast_le.mpr hrank) (by positivity)).trans_eq (by ring)
  rw [hA_avg] at havg_sum hsh1 hsh2
  have hα_ub : α ≤ 67 / 100 := by linarith
  have hexp_lt : Real.exp 1 < 2 * α⁻¹ := by
    have hinv : (100 / 67 : ℝ) ≤ α⁻¹ := by rw [inv_eq_one_div, le_div_iff₀ hα0]; linarith
    linarith [Real.exp_one_lt_d9]
  exact ⟨hα_ub, (Real.lt_log_iff_exp_lt (by positivity)).mpr hexp_lt⟩

end ConstantsAndHelpers

/-! ### 2. 1D Kelley–Meka Density Increment (Steps 5–6) -/

section DensityIncrement1D

private lemma km1d_scale_bounds {N : ℕ} [NeZero N] {d : ℕ} (hd : 1 ≤ d)
    (B : BohrSet N) {α : ℝ} (hα0 : 0 < α) (hα1 : α ≤ 1)
    (hL1 : 1 < Real.log (2 * α⁻¹)) :
    let K_ceil : ℕ := ⌈Real.log (2 * α⁻¹) / Real.log 2⌉₊
    let r : ℕ := 2 * K_ceil + 2 ^ 16
    let r' : ℕ := 64 * r
    let b : ℝ := α / (2 * (d : ℝ))
    let μ₀ : ℝ := b ^ (km1dConstNat * (K_ceil + 1))
    ∃ μ ν ξ : ℝ,
      (B.dilate μ).IsRegular ∧ (B.dilate ν).IsRegular ∧ (B.dilate ξ).IsRegular ∧
      0 < μ ∧ μ ≤ 1 ∧ 0 < ν ∧ ν ≤ μ ∧ 0 < ξ ∧ ξ ≤ ν ∧ ξ ≤ 1 ∧
      μ ≤ (2 : ℝ) ^ (-35 : ℤ) * α ^ 3 / (2000 * (d : ℝ)) ∧
      ν ≤ (1 / ((2 : ℝ) ^ 20 * (d : ℝ))) * (α ^ 2 / 32) ^ r' * μ ∧
      ξ ≤ (1 / (100 * ((r' : ℝ) + 1) * (d : ℝ))) * (α ^ 2 / 8) ^ r' * ν ∧
      b ^ 47 ≤ μ ∧ b ^ (5 * r' + 68) ≤ ν ∧ b ^ (9 * r' + 109) ≤ ξ ∧
      μ₀ ≤ μ ∧ (r' : ℝ) ≤ (2 : ℝ) ^ 23 * Real.log (2 * α⁻¹) := by
  intro K_ceil r r' b μ₀
  have hd1 : (1 : ℝ) ≤ d := Nat.one_le_cast.mpr hd
  have hd_pos : (0 : ℝ) < d := lt_of_lt_of_le zero_lt_one hd1
  have hb0 : 0 < b := div_pos hα0 (by positivity)
  have hb_ub : b ≤ 1 / (2 * (d : ℝ)) := div_le_div_of_nonneg_right hα1 (by positivity)
  have hb1 : b ≤ 1 := hb_ub.trans (div_le_one_of_le₀ (by linarith) (by positivity))
  let L := Real.log (2 * α⁻¹)
  have hlog2_gt : 0.6931471803 < Real.log 2 := Real.log_two_gt_d9
  have hK_ub : (K_ceil : ℝ) ≤ 3 * L := by
    have hdiv : L / Real.log 2 ≤ 2 * L :=
      (div_le_iff₀ (by linarith)).mpr (by nlinarith [hL1, hlog2_gt])
    exact (Nat.ceil_lt_add_one (div_nonneg (by linarith) (by linarith))).le.trans (by linarith)
  have hr'_ub : (r' : ℝ) ≤ (2 : ℝ) ^ 23 * L := by
    have hr_ub : (r : ℝ) ≤ (2 : ℝ) ^ 17 * L := by
      dsimp only [r]; push_cast; linarith
    dsimp only [r']; push_cast; linarith
  let μ_t : ℝ := (2 : ℝ) ^ (-35 : ℤ) * α ^ 3 / (2000 * (d : ℝ))
  have hμt_pos : 0 < μ_t := by positivity
  obtain ⟨δ_μ, hδ_μ_mem, hreg_μ_raw⟩ := BohrSet.exists_isRegular_dilate (B.dilate μ_t)
  let μ := δ_μ * μ_t
  have hreg_μ : (B.dilate μ).IsRegular := by
    rwa [← B.dilate_dilate hμt_pos.le (by linarith [hδ_μ_mem.1])]
  have hμ0 : 0 < μ := mul_pos (by linarith [hδ_μ_mem.1]) hμt_pos
  have hμ_ub : μ ≤ μ_t := mul_le_of_le_one_left hμt_pos.le hδ_μ_mem.2
  have hμ1 : μ ≤ 1 := hμ_ub.trans (div_le_one_of_le₀
    ((mul_le_mul (by norm_num : (2 : ℝ) ^ (-35 : ℤ) ≤ 2000) (pow_le_one₀ hα0.le hα1)
      (pow_nonneg hα0.le 3) (by norm_num)).trans (by linarith)) (by linarith))
  let ν_t : ℝ := (1 / ((2 : ℝ) ^ 20 * (d : ℝ))) * (α ^ 2 / 32) ^ r' * μ
  have hνt_pos : 0 < ν_t := by positivity
  obtain ⟨δ_ν, hδ_ν_mem, hreg_ν_raw⟩ := BohrSet.exists_isRegular_dilate (B.dilate ν_t)
  let ν := δ_ν * ν_t
  have hreg_ν : (B.dilate ν).IsRegular := by
    rwa [← B.dilate_dilate hνt_pos.le (by linarith [hδ_ν_mem.1])]
  have hν0 : 0 < ν := mul_pos (by linarith [hδ_ν_mem.1]) hνt_pos
  have hν_ub : ν ≤ ν_t := mul_le_of_le_one_left hνt_pos.le hδ_ν_mem.2
  have hα2_32_le1 : α ^ 2 / 32 ≤ 1 := by nlinarith [pow_le_one₀ hα0.le hα1 (n := 2)]
  have hν_le_μ : ν ≤ μ := hν_ub.trans (mul_le_of_le_one_left hμ0.le
    ((mul_le_of_le_one_right (by positivity) (pow_le_one₀ (by positivity) hα2_32_le1)).trans
      ((div_le_one (by positivity)).mpr (by linarith))))
  let ξ_t : ℝ := (1 / ((2 : ℝ) ^ 40 * ((r' : ℝ) + 1) * (d : ℝ))) * (α ^ 2 / 8) ^ r' * ν
  have hξt_pos : 0 < ξ_t := by positivity
  obtain ⟨δ_ξ, hδ_ξ_mem, hreg_ξ_raw⟩ := BohrSet.exists_isRegular_dilate (B.dilate ξ_t)
  let ξ := δ_ξ * ξ_t
  have hreg_ξ : (B.dilate ξ).IsRegular := by
    rwa [← B.dilate_dilate hξt_pos.le (by linarith [hδ_ξ_mem.1])]
  have hξ0 : 0 < ξ := mul_pos (by linarith [hδ_ξ_mem.1]) hξt_pos
  have hξ_ub0 : ξ ≤ ξ_t := mul_le_of_le_one_left hξt_pos.le hδ_ξ_mem.2
  have hα2_8_le1 : α ^ 2 / 8 ≤ 1 := by nlinarith [pow_le_one₀ hα0.le hα1 (n := 2)]
  have hξ_le_ν : ξ ≤ ν := hξ_ub0.trans (mul_le_of_le_one_left hν0.le
    ((mul_le_of_le_one_right (by positivity) (pow_le_one₀ (by positivity) hα2_8_le1)).trans
      ((div_le_one (by positivity)).mpr (by nlinarith [Nat.cast_nonneg (α := ℝ) r']))))
  have hξ_ub : ξ ≤ (1 / (100 * ((r' : ℝ) + 1) * (d : ℝ))) * (α ^ 2 / 8) ^ r' * ν := by
    refine hξ_ub0.trans (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
      (one_div_le_one_div_of_le (by positivity) ?_) (by positivity)) hν0.le)
    have hr'0 : (0 : ℝ) ≤ r' := Nat.cast_nonneg _
    have hc : (100 : ℝ) ≤ (2 : ℝ) ^ 40 := by norm_num
    nlinarith [mul_le_mul_of_nonneg_right hc (by positivity : 0 ≤ ((r' : ℝ) + 1) * (d : ℝ))]
  have hb47 : b ^ 47 ≤ μ := by
    have h1 : b ^ 47 ≤ α ^ 3 / ((2 : ℝ) ^ 47 * (d : ℝ)) := by
      have ha : α ^ 47 ≤ α ^ 3 := pow_le_pow_of_le_one hα0.le hα1 (by decide)
      have hd_pow : (2 : ℝ) ^ 47 * (d : ℝ) ≤ (2 * (d : ℝ)) ^ 47 := by
        rw [mul_pow]
        exact mul_le_mul_of_nonneg_left (le_self_pow₀ hd1 (by decide)) (by positivity)
      dsimp only [b]; rw [div_pow]
      exact div_le_div₀ (by positivity) ha (by positivity) hd_pow
    have h2 : α ^ 3 / ((2 : ℝ) ^ 47 * (d : ℝ)) ≤ (1 / 2) * μ_t := by
      dsimp only [μ_t]
      rw [show (1 / 2 : ℝ) * ((2 : ℝ) ^ (-35 : ℤ) * α ^ 3 / (2000 * (d : ℝ))) =
        α ^ 3 / (4000 * (2 : ℝ) ^ 35 * (d : ℝ)) by norm_num; ring]
      exact div_le_div_of_nonneg_left (by positivity) (by positivity)
        (mul_le_mul_of_nonneg_right (by norm_num : (4000 : ℝ) * 2 ^ 35 ≤ 2 ^ 47) hd_pos.le)
    exact h1.trans (h2.trans (mul_le_mul_of_nonneg_right hδ_μ_mem.1 hμt_pos.le))
  have hb5r : b ^ (5 * r' + 21) ≤
      (1 / 2) * ((1 / ((2 : ℝ) ^ 20 * (d : ℝ))) * (α ^ 2 / 32) ^ r') := by
    have h21 : b ^ 21 ≤ 1 / ((2 : ℝ) ^ 21 * (d : ℝ)) := by
      have hpow : (2 : ℝ) ^ 21 * (d : ℝ) ≤ (2 * (d : ℝ)) ^ 21 := by
        rw [mul_pow]
        exact mul_le_mul_of_nonneg_left (le_self_pow₀ hd1 (by decide)) (by positivity)
      dsimp only [b]; rw [div_pow]
      exact div_le_div₀ zero_le_one (pow_le_one₀ hα0.le hα1) (by positivity) hpow
    have h5r : b ^ (5 * r') ≤ (α ^ 2 / 32) ^ r' := by
      rw [pow_mul b 5 r']
      refine pow_le_pow_left₀ (pow_nonneg hb0.le 5) ?_ r'
      have ha5 : α ^ 5 ≤ α ^ 2 := pow_le_pow_of_le_one hα0.le hα1 (by decide)
      have hd5 : (32 : ℝ) ≤ (2 * (d : ℝ)) ^ 5 := by
        rw [mul_pow]; exact (by norm_num : (32 : ℝ) ≤ 2 ^ 5 * 1).trans
          (mul_le_mul_of_nonneg_left (one_le_pow₀ hd1) (by positivity))
      dsimp only [b]; rw [div_pow]
      exact div_le_div₀ (by positivity) ha5 (by positivity) hd5
    have halg5 : ∀ A : ℝ, A * (1 / ((2 : ℝ) ^ 21 * (d : ℝ))) =
        (1 / 2) * ((1 / ((2 : ℝ) ^ 20 * (d : ℝ))) * A) := fun A ↦ by ring
    rw [pow_add]
    exact (mul_le_mul h5r h21 (by positivity) (by positivity)).trans_eq (halg5 _)
  have hb_nu : b ^ (5 * r' + 68) ≤ ν := by
    rw [show 5 * r' + 68 = (5 * r' + 21) + 47 by omega, pow_add]
    have h1 := mul_le_mul hb5r hb47 (by positivity) (by positivity)
    have h2 : (1 / 2 : ℝ) * ν_t ≤ ν := by
      dsimp only [ν]; exact mul_le_mul_of_nonneg_right hδ_ν_mem.1 hνt_pos.le
    have halg_nu : ∀ A : ℝ, ((1 / 2) * ((1 / ((2 : ℝ) ^ 20 * (d : ℝ))) * A)) * μ =
        (1 / 2 : ℝ) * ((1 / ((2 : ℝ) ^ 20 * (d : ℝ))) * A * μ) := fun A ↦ by ring
    exact h1.trans ((halg_nu ((α ^ 2 / 32) ^ r')).trans_le h2)
  have hb4r : b ^ (4 * r' + 41) ≤
      (1 / 2) * ((1 / ((2 : ℝ) ^ 40 * ((r' : ℝ) + 1) * (d : ℝ))) * (α ^ 2 / 8) ^ r') := by
    have hr1_pow : (r' : ℝ) + 1 ≤ (2 : ℝ) ^ r' := by
      exact_mod_cast nat_add_one_le_two_pow r'
    have h41 : b ^ (r' + 41) ≤ 1 / ((2 : ℝ) ^ 41 * ((r' : ℝ) + 1) * (d : ℝ)) := by
      have hd_le : (d : ℝ) ≤ (d : ℝ) ^ (r' + 41) := le_self_pow₀ hd1 (by omega)
      have h2_le : (2 : ℝ) ^ 41 * ((r' : ℝ) + 1) ≤ (2 : ℝ) ^ (r' + 41) := by
        rw [pow_add, mul_comm ((2 : ℝ) ^ r')]
        exact mul_le_mul_of_nonneg_left hr1_pow (by positivity)
      have hpow : (2 : ℝ) ^ 41 * ((r' : ℝ) + 1) * (d : ℝ) ≤ (2 * (d : ℝ)) ^ (r' + 41) := by
        rw [mul_pow]
        exact mul_le_mul h2_le hd_le (by positivity) (by positivity)
      dsimp only [b]; rw [div_pow]
      exact div_le_div₀ zero_le_one (pow_le_one₀ hα0.le hα1) (by positivity) hpow
    have h3r : b ^ (3 * r') ≤ (α ^ 2 / 8) ^ r' := by
      rw [pow_mul b 3 r']
      refine pow_le_pow_left₀ (pow_nonneg hb0.le 3) ?_ r'
      have ha3 : α ^ 3 ≤ α ^ 2 := pow_le_pow_of_le_one hα0.le hα1 (by decide)
      have hd3 : (8 : ℝ) ≤ (2 * (d : ℝ)) ^ 3 := by
        rw [mul_pow]; exact (by norm_num : (8 : ℝ) ≤ 2 ^ 3 * 1).trans
          (mul_le_mul_of_nonneg_left (one_le_pow₀ hd1) (by positivity))
      dsimp only [b]; rw [div_pow]
      exact div_le_div₀ (by positivity) ha3 (by positivity) hd3
    have halg4 : ∀ A x y : ℝ, 0 < x → 0 < y →
        A * (1 / ((2 : ℝ) ^ 41 * x * y)) = (1 / 2) * ((1 / ((2 : ℝ) ^ 40 * x * y)) * A) := by
      intro A x y _ _; field_simp
    rw [show 4 * r' + 41 = 3 * r' + (r' + 41) by omega, pow_add]
    exact (mul_le_mul h3r h41 (by positivity) (by positivity)).trans_eq
      (halg4 _ ((r' : ℝ) + 1) (d : ℝ) (by positivity) hd_pos)
  have hb_xi : b ^ (9 * r' + 109) ≤ ξ := by
    rw [show 9 * r' + 109 = (4 * r' + 41) + (5 * r' + 68) by omega, pow_add]
    have h1 := mul_le_mul hb4r hb_nu (by positivity) (by positivity)
    have h2 : (1 / 2 : ℝ) * ξ_t ≤ ξ := by
      dsimp only [ξ]; exact mul_le_mul_of_nonneg_right hδ_ξ_mem.1 hξt_pos.le
    have halg_xi : ∀ A C x y : ℝ,
        ((1 / 2) * ((1 / ((2 : ℝ) ^ 40 * x * y)) * A)) * C =
        (1 / 2 : ℝ) * ((1 / ((2 : ℝ) ^ 40 * x * y)) * A * C) := fun A C x y ↦ by ring
    exact h1.trans ((halg_xi ((α ^ 2 / 8) ^ r') ν ((r' : ℝ) + 1) (d : ℝ)).trans_le h2)
  have hexp_le : 9 * r' + 109 ≤ km1dConstNat * (K_ceil + 1) := by
    have h1 : 9 * r' + 109 ≤ 2 ^ 26 * (K_ceil + 1) := by dsimp only [r', r]; omega
    have h2 : 2 ^ 26 ≤ km1dConstNat := by
      rw [km1dConstNat]; exact Nat.pow_le_pow_right (by decide) (by decide)
    exact h1.trans (Nat.mul_le_mul_right _ h2)
  have hμ₀_le_μ : μ₀ ≤ μ :=
    ((pow_le_pow_of_le_one hb0.le hb1 hexp_le).trans hb_xi).trans (hξ_le_ν.trans hν_le_μ)
  exact ⟨μ, ν, ξ, hreg_μ, hreg_ν, hreg_ξ, hμ0, hμ1, hν0, hν_le_μ, hξ0, hξ_le_ν,
    hξ_le_ν.trans (hν_le_μ.trans hμ1), hμ_ub, hν_ub, hξ_ub, hb47, hb_nu, hb_xi,
    hμ₀_le_μ, hr'_ub⟩

private lemma km1d_right_branch_radius_rank {N : ℕ} [NeZero N] {d r' d'_ap : ℕ}
    (hd : 1 ≤ d) (B B'_ap : BohrSet N) (hrad : B.radius ≤ 2)
    (hB'_reg : B'_ap.IsRegular) (hB'_sub : B'_ap.carrier ⊆ B.carrier)
    (hd'_ap1 : 1 ≤ d'_ap) (hB'_rank : B'_ap.rank ≤ d + d'_ap)
    {α ξ β γ : ℝ} (hα0 : 0 < α) (hα1 : α ≤ 1) (hL1 : 1 < Real.log (2 * α⁻¹))
    (hr'_ub : (r' : ℝ) ≤ (2 : ℝ) ^ 23 * Real.log (2 * α⁻¹))
    (hb_xi : (α / (2 * (d : ℝ))) ^ (9 * r' + 109) ≤ ξ)
    (hβ_lb : (1 / 2 : ℝ) * ((1 / 2 : ℝ) * α) ^ (2 * r') ≤ β) (hβ1 : β ≤ 1)
    (hγ_lb : (1 / 2 : ℝ) * ((1 / 2 : ℝ) * α) ^ (2 * r') ≤ γ) (hγ1 : γ ≤ 1)
    (hB'_rad : (ξ * B.radius) * (2 : ℝ) ^ (-12 : ℤ) * β /
      (24 * (d : ℝ) ^ 3 * (d'_ap : ℝ)) ≤ B'_ap.radius)
    (hd'_ap_ub : (d'_ap : ℝ) ≤ apConst * ((2 : ℝ) ^ (-12 : ℤ)) ^ (-4 : ℤ) *
      (Real.log (2 * β⁻¹)) ^ 3 * Real.log (2 * γ⁻¹)) :
    let B' := if B'_ap.radius ≤ 2 then B'_ap else BohrSet.univBohr N
    let K_R := 11 * r' + 127
    let d' := max K_R (⌈(K_R : ℝ) * Real.log (α⁻¹)⌉₊ + d'_ap)
    B'.IsRegular ∧ B'.carrier = B'_ap.carrier ∧ B'.carrier ⊆ B.carrier ∧ B'.radius ≤ 2 ∧
      1 ≤ d' ∧ (d' : ℝ) ≤ km1dConst * (Real.log (2 * α⁻¹)) ^ km1dConstNat ∧
      B'.rank ≤ d + d' ∧
      B.radius * Real.exp (-(d' : ℝ)) / (2 * (d : ℝ)) ^ d' ≤ B'.radius := by
  intro B' K_R d'
  let L := Real.log (2 * α⁻¹)
  have hd1 : (1 : ℝ) ≤ d := Nat.one_le_cast.mpr hd
  have hlog_inv : Real.log (α⁻¹) ≤ L :=
    Real.log_le_log (inv_pos.mpr hα0) (by linarith [inv_pos.mpr hα0])
  have hlog_inv_nn : 0 ≤ Real.log (α⁻¹) := Real.log_nonneg ((one_le_inv₀ hα0).mpr hα1)
  have hlog_ub : ∀ {θ : ℝ}, (1 / 2 : ℝ) * ((1 / 2 : ℝ) * α) ^ (2 * r') ≤ θ → θ ≤ 1 →
      0 ≤ Real.log (2 * θ⁻¹) ∧ Real.log (2 * θ⁻¹) ≤ (2 : ℝ) ^ 25 * L ^ 2 := by
    intro θ hθ_lb hθ1
    have hθ0 : 0 < θ := lt_of_lt_of_le (by positivity) hθ_lb
    refine ⟨Real.log_nonneg ((one_le_inv₀ hθ0).mpr hθ1 |>.trans (by linarith [inv_pos.mpr hθ0])),
      ?_⟩
    have hinv := inv_anti₀ (by positivity) hθ_lb
    rw [mul_inv, show ((1 / 2 : ℝ))⁻¹ = 2 by norm_num, ← inv_pow, mul_inv,
      show ((1 / 2 : ℝ))⁻¹ = 2 by norm_num] at hinv
    have hpow_le : (2 * α⁻¹) ^ (2 * r') ≤ (2 * α⁻¹) ^ (2 * r' + 2) :=
      pow_le_pow_right₀ (by linarith [(one_le_inv₀ hα0).mpr hα1]) (by omega)
    have hmul_le : 2 * θ⁻¹ ≤ (2 * α⁻¹) ^ (2 * r' + 2) := by
      have h4 : (4 : ℝ) * (2 * α⁻¹) ^ (2 * r') ≤ (2 * α⁻¹) ^ (2 * r' + 2) := by
        rw [pow_add, mul_comm ((2 * α⁻¹) ^ (2 * r'))]
        refine mul_le_mul_of_nonneg_right ?_ (by positivity)
        have h2a : 2 ≤ 2 * α⁻¹ := by linarith [(one_le_inv₀ hα0).mpr hα1]
        nlinarith
      linarith
    have hlog := (Real.log_le_log (by positivity) hmul_le).trans_eq (Real.log_pow _ _)
    have hr'0 : (0 : ℝ) ≤ r' := Nat.cast_nonneg _
    have hlin : ((2 * r' + 2 : ℕ) : ℝ) ≤ (2 : ℝ) ^ 25 * L := by
      push_cast; linarith
    exact hlog.trans ((mul_le_mul_of_nonneg_right hlin (by linarith)).trans_eq (by ring))
  obtain ⟨hlogβ_nn, hlogβ_ub⟩ := hlog_ub hβ_lb hβ1
  obtain ⟨hlogγ_nn, hlogγ_ub⟩ := hlog_ub hγ_lb hγ1
  have hd'_ap_poly : (d'_ap : ℝ) ≤ (2 : ℝ) ^ 192 * L ^ 8 := by
    have hc92 : apConst * ((2 : ℝ) ^ (-12 : ℤ)) ^ (-4 : ℤ) = (2 : ℝ) ^ 92 := by
      rw [apConst_def]; norm_num
    rw [hc92] at hd'_ap_ub
    exact (hd'_ap_ub.trans (mul_le_mul (mul_le_mul_of_nonneg_left
      (pow_le_pow_left₀ hlogβ_nn hlogβ_ub 3) (by positivity)) hlogγ_ub hlogγ_nn
      (by positivity))).trans_eq (by ring)
  have hKR_ub : (K_R : ℝ) ≤ (2 : ℝ) ^ 27 * L := by
    dsimp only [K_R]; push_cast; linarith
  have hd'_ub : (d' : ℝ) ≤ km1dConst * L ^ km1dConstNat := by
    have hL_pow : ∀ k ≤ 8, L ^ k ≤ L ^ 8 := fun k hk ↦ pow_le_pow_right₀ hL1.le hk
    have h8_km : L ^ 8 ≤ L ^ km1dConstNat := by
      refine pow_le_pow_right₀ hL1.le ?_
      rw [km1dConstNat]
      exact le_trans (by decide) (Nat.pow_le_pow_right (by decide) (by decide : 3 ≤ 220))
    have hceil : (⌈(K_R : ℝ) * Real.log (α⁻¹)⌉₊ : ℝ) ≤ (K_R : ℝ) * L + 1 :=
      (Nat.ceil_lt_add_one (mul_nonneg (Nat.cast_nonneg K_R) hlog_inv_nn)).le.trans
        (add_le_add (mul_le_mul_of_nonneg_left hlog_inv (Nat.cast_nonneg K_R)) le_rfl)
    have hL_pos : 0 < L := lt_trans zero_lt_one hL1
    have hL18 : L ≤ L ^ 8 := (pow_one L).symm.trans_le (hL_pow 1 (by decide))
    have h1 : (K_R : ℝ) ≤ (2 : ℝ) ^ 193 * L ^ 8 :=
      hKR_ub.trans (mul_le_mul (by norm_num) hL18 hL_pos.le (by norm_num))
    have h2 : (⌈(K_R : ℝ) * Real.log (α⁻¹)⌉₊ : ℝ) + (d'_ap : ℝ) ≤ (2 : ℝ) ^ 193 * L ^ 8 := by
      have hKL : (K_R : ℝ) * L ≤ (2 : ℝ) ^ 27 * L ^ 2 :=
        (mul_le_mul_of_nonneg_right hKR_ub hL_pos.le).trans_eq (by ring)
      have hL2 := hL_pow 2 (by decide)
      have hL0 : 1 ≤ L ^ 8 := one_le_pow₀ hL1.le
      nlinarith [hceil, hd'_ap_poly]
    have hmax : (d' : ℝ) ≤ (2 : ℝ) ^ 193 * L ^ 8 := by
      have h2' : ((⌈(K_R : ℝ) * Real.log (α⁻¹)⌉₊ + d'_ap : ℕ) : ℝ) ≤ (2 : ℝ) ^ 193 * L ^ 8 := by
        push_cast; exact h2
      dsimp only [d']; rw [Nat.cast_max]; exact max_le h1 h2'
    exact hmax.trans (mul_le_mul (two_pow_le_km1dConst (by decide)) h8_km (by positivity)
      km1dConst_pos.le)
  have hd'_ap_le : d'_ap ≤ d' :=
    (Nat.le_add_left d'_ap _).trans (le_max_right K_R _)
  have hd'1 : 1 ≤ d' := hd'_ap1.trans hd'_ap_le
  have hKR_le : K_R ≤ d' := le_max_left K_R _
  have hrad_gen : B.radius * Real.exp (-(d' : ℝ)) / (2 * (d : ℝ)) ^ d' ≤
      (ξ * B.radius) * (2 : ℝ) ^ (-12 : ℤ) * β / (24 * (d : ℝ) ^ 3 * (d'_ap : ℝ)) := by
    let b : ℝ := α / (2 * (d : ℝ))
    have hb0 : 0 < b := div_pos hα0 (by positivity)
    have hhexp : Real.exp (-(d' : ℝ)) ≤ α ^ K_R / (d'_ap : ℝ) := by
      have hle_sum : (K_R : ℝ) * Real.log (α⁻¹) + (d'_ap : ℝ) ≤ (d' : ℝ) := by
        have hc := Nat.le_ceil ((K_R : ℝ) * Real.log (α⁻¹))
        have hd_ge : ⌈(K_R : ℝ) * Real.log (α⁻¹)⌉₊ + d'_ap ≤ d' := le_max_right K_R _
        have hcast : (⌈(K_R : ℝ) * Real.log (α⁻¹)⌉₊ : ℝ) + (d'_ap : ℝ) ≤ (d' : ℝ) := by
          exact_mod_cast hd_ge
        linarith
      have h1 := Real.exp_le_exp.mpr (neg_le_neg hle_sum)
      rw [neg_add, Real.exp_add] at h1
      have hf1 : Real.exp (-((K_R : ℝ) * Real.log (α⁻¹))) = α ^ K_R := by
        rw [Real.log_inv, mul_neg, neg_neg, Real.exp_nat_mul, Real.exp_log hα0]
      have hd'_pos : (0 : ℝ) < d'_ap := Nat.cast_pos.mpr hd'_ap1
      have hf2 : Real.exp (-(d'_ap : ℝ)) ≤ 1 / (d'_ap : ℝ) := by
        have hlog :=
          (Real.log_le_sub_one_of_pos hd'_pos).trans (by linarith : (d'_ap : ℝ) - 1 ≤ d'_ap)
        exact (Real.exp_le_exp.mpr (by rw [Real.log_inv]; linarith :
          -(d'_ap : ℝ) ≤ Real.log ((d'_ap : ℝ)⁻¹))).trans_eq
          (by rw [Real.exp_log (inv_pos.mpr hd'_pos), one_div])
      exact (h1.trans (mul_le_mul_of_nonneg_left hf2 (Real.exp_nonneg _))).trans_eq
        (by rw [hf1, mul_one_div])
    have hpow_d' : (2 * (d : ℝ)) ^ K_R ≤ (2 * (d : ℝ)) ^ d' :=
      pow_le_pow_right₀ (by linarith) hKR_le
    have hdiv1 : Real.exp (-(d' : ℝ)) / (2 * (d : ℝ)) ^ d' ≤ b ^ K_R / (d'_ap : ℝ) := by
      refine (div_le_div₀ (by positivity) hhexp (by positivity) hpow_d').trans_eq ?_
      dsimp only [b]; rw [div_pow, div_div, mul_comm (d'_ap : ℝ), ← div_div]
    have hb_split : b ^ K_R = b ^ (9 * r' + 109) * b ^ (2 * r' + 1) * b ^ 17 := by
      rw [← pow_add, ← pow_add]; congr 1; dsimp only [K_R]; omega
    have hb_beta : b ^ (2 * r' + 1) ≤ β := by
      have h1 : b ^ (2 * r' + 1) ≤ (1 / 2 : ℝ) * ((1 / 2 : ℝ) * α) ^ (2 * r') := by
        dsimp only [b]
        rw [pow_succ, mul_comm _ (α / (2 * (d : ℝ))), mul_pow, div_pow, div_pow, one_pow]
        have h1d : (2 : ℝ) ^ (2 * r') ≤ (2 * (d : ℝ)) ^ (2 * r') := by
          rw [mul_pow]; exact le_mul_of_one_le_right (by positivity) (one_le_pow₀ hd1)
        have hdiv_r :
            α ^ (2 * r') / (2 * (d : ℝ)) ^ (2 * r') ≤ 1 / (2 : ℝ) ^ (2 * r') * α ^ (2 * r') := by
          rw [div_eq_mul_inv, one_div, mul_comm ((2 : ℝ) ^ (2 * r'))⁻¹ (α ^ (2 * r'))]
          exact mul_le_mul_of_nonneg_left (inv_anti₀ (by positivity) h1d) (pow_nonneg hα0.le _)
        have hhalf : α / (2 * (d : ℝ)) ≤ 1 / 2 :=
          (div_le_div_of_nonneg_right hα1 (by positivity)).trans
            (div_le_div_of_nonneg_left zero_le_one zero_lt_two (by linarith))
        exact mul_le_mul hhalf hdiv_r (by positivity) (by positivity)
      exact h1.trans hβ_lb
    have hb17 : b ^ 17 ≤ (2 : ℝ) ^ (-12 : ℤ) / (24 * (d : ℝ) ^ 3) := by
      have hden : 24 * (d : ℝ) ^ 3 ≤ (2 : ℝ) ^ (-12 : ℤ) * (2 * (d : ℝ)) ^ 17 := by
        rw [mul_pow]
        have hd17 : (d : ℝ) ^ 3 ≤ (d : ℝ) ^ 17 := pow_le_pow_right₀ hd1 (by decide)
        have hc : (24 : ℝ) ≤ (2 : ℝ) ^ (-12 : ℤ) * (2 : ℝ) ^ 17 := by norm_num
        rw [← mul_assoc]; exact mul_le_mul hc hd17 (by positivity) (by positivity)
      dsimp only [b]; rw [div_pow]
      refine (div_le_div₀ (by positivity) (pow_le_one₀ hα0.le hα1) (by positivity)
        (le_refl _)).trans ?_
      rw [div_le_div_iff₀ (by positivity) (by positivity), one_mul]
      exact hden
    have hcomb : b ^ K_R / (d'_ap : ℝ) ≤
        ξ * (2 : ℝ) ^ (-12 : ℤ) * β / (24 * (d : ℝ) ^ 3 * (d'_ap : ℝ)) := by
      rw [hb_split]
      have hnum : b ^ (9 * r' + 109) * b ^ (2 * r' + 1) * b ^ 17 ≤
          ξ * β * ((2 : ℝ) ^ (-12 : ℤ) / (24 * (d : ℝ) ^ 3)) :=
        mul_le_mul (mul_le_mul hb_xi hb_beta (pow_nonneg hb0.le _)
          ((pow_nonneg hb0.le _).trans hb_xi)) hb17 (pow_nonneg hb0.le _)
          (mul_nonneg ((pow_nonneg hb0.le _).trans hb_xi) ((pow_nonneg hb0.le _).trans hb_beta))
      exact (div_le_div_of_nonneg_right hnum (Nat.cast_nonneg _)).trans_eq (by ring)
    exact ((by ring : B.radius * Real.exp (-(d' : ℝ)) / (2 * (d : ℝ)) ^ d' =
      B.radius * (Real.exp (-(d' : ℝ)) / (2 * (d : ℝ)) ^ d')).trans_le
      (mul_le_mul_of_nonneg_left (hdiv1.trans hcomb) B.radius_nonneg)).trans_eq (by ring)
  by_cases hle2 : B'_ap.radius ≤ 2
  · have hB'_eq : B' = B'_ap := ite_eq_left_iff.mpr fun h ↦ absurd hle2 h
    rw [hB'_eq]
    exact ⟨hB'_reg, rfl, hB'_sub, hle2, hd'1, hd'_ub,
      hB'_rank.trans (Nat.add_le_add_left hd'_ap_le d), hrad_gen.trans hB'_rad⟩
  · have hB'_eq : B' = BohrSet.univBohr N := ite_eq_right_iff.mpr fun h ↦ absurd h hle2
    have hgt2 : 2 ≤ B'_ap.radius := (not_le.mp hle2).le
    have hcar_eq : B'.carrier = B'_ap.carrier := by
      rw [hB'_eq, BohrSet.carrier_univBohr, carrier_eq_univ_of_two_le_radius hgt2]
    have hrad1 : B.radius * Real.exp (-(d' : ℝ)) / (2 * (d : ℝ)) ^ d' ≤ B'.radius := by
      rw [hB'_eq, BohrSet.radius_univBohr]
      have hexp1 : Real.exp (-(d' : ℝ)) ≤ 1 :=
        Real.exp_le_one_iff.mpr (neg_nonpos.mpr (Nat.cast_nonneg d'))
      have hnum : B.radius * Real.exp (-(d' : ℝ)) ≤ 2 :=
        (mul_le_of_le_one_right B.radius_nonneg hexp1).trans hrad
      have hden : (2 : ℝ) ≤ (2 * (d : ℝ)) ^ d' :=
        ((by linarith : (2 : ℝ) ≤ 2 * (d : ℝ)).trans_eq (pow_one _).symm).trans
          (pow_le_pow_right₀ (by linarith) hd'1)
      exact (div_le_div₀ (by positivity) hnum (by norm_num) hden).trans (by norm_num)
    refine ⟨hB'_eq ▸ BohrSet.isRegular_univBohr N, hcar_eq, hcar_eq ▸ hB'_sub,
      by rw [hB'_eq, BohrSet.radius_univBohr]; norm_num, hd'1, hd'_ub, ?_, hrad1⟩
    rw [hB'_eq, BohrSet.rank_univBohr]
    omega

/-- **1D Kelley–Meka Steps 5–6 density increment**: combines `km1d_sifting_or_increment` with
`almost_periodicity_sub` to produce a regular sub-Bohr set `B' ⊆ B` of radius `≤ 2` and rank
`≤ d + d'`, and a `ThreeAPFree` subset `A' ⊆ B'.carrier` with relative density at least
`(1 + 2 ^ (-35 : ℤ)) * α`. -/
theorem km1d_density_increment {N : ℕ} [NeZero N] (hN : Odd N) {d : ℕ} (hd : 1 ≤ d)
    (B : BohrSet N) (hB_reg : B.IsRegular) (hrank : B.rank ≤ d) (hrad : B.radius ≤ 2)
    {A : Finset (ZMod N)} (hA_sub : A ⊆ B.carrier) (hA_ne : A.Nonempty)
    (hA_free : ThreeAPFree (A : Set (ZMod N)))
    (hsmall :
      let α : ℝ := (#A : ℝ) / (#B.carrier : ℝ)
      let μ₀ : ℝ :=
        (α / (2 * (d : ℝ))) ^ (km1dConstNat * (⌈Real.log (2 * α⁻¹) / Real.log 2⌉₊ + 1))
      9 * α⁻¹ ^ 3 ≤ (#(B.dilate μ₀).carrier : ℝ)) :
    let α : ℝ := (#A : ℝ) / (#B.carrier : ℝ)
    ∃ (B' : BohrSet N) (d' : ℕ) (A' : Finset (ZMod N)),
      B'.IsRegular ∧ B'.carrier ⊆ B.carrier ∧ B'.radius ≤ 2 ∧
      1 ≤ d' ∧ (d' : ℝ) ≤ km1dConst * (Real.log (2 * α⁻¹)) ^ km1dConstNat ∧
      B'.rank ≤ d + d' ∧
      B.radius * Real.exp (-(d' : ℝ)) / (2 * (d : ℝ)) ^ d' ≤ B'.radius ∧
      A' ⊆ B'.carrier ∧ ThreeAPFree (A' : Set (ZMod N)) ∧
      (1 + (2 : ℝ) ^ (-35 : ℤ)) * α * (#B'.carrier : ℝ) ≤ (#A' : ℝ) := by
  classical
  dsimp only at hsmall ⊢
  obtain ⟨α, hα_def⟩ : ∃ x : ℝ, x = (#A : ℝ) / (#B.carrier : ℝ) := ⟨_, rfl⟩
  rw [← hα_def] at hsmall ⊢
  have hB_pos : (0 : ℝ) < #B.carrier := Nat.cast_pos.mpr B.card_carrier_pos
  have hα0 : 0 < α := hα_def ▸ div_pos (Nat.cast_pos.mpr hA_ne.card_pos) hB_pos
  have hα1 : α ≤ 1 := hα_def ▸
    (div_le_one hB_pos).mpr (Nat.cast_le.mpr (Finset.card_le_card hA_sub))
  have hdens : (#A : ℝ) = α * (#B.carrier : ℝ) := hα_def ▸ (div_mul_cancel₀ _ hB_pos.ne').symm
  obtain ⟨hμ₀_pos, _, hμ₀_small⟩ := km1d_mu0_bounds hd hα0 hα1
  obtain ⟨_, hL1_raw⟩ := alpha_le_two_thirds_plus_of_smallness B hB_reg hrank hA_sub hA_ne hA_free
    hμ₀_pos.le hμ₀_small (by rwa [← hα_def])
  have hL1 : 1 < Real.log (2 * α⁻¹) := hα_def ▸ hL1_raw
  let K_ceil : ℕ := ⌈Real.log (2 * α⁻¹) / Real.log 2⌉₊
  let r : ℕ := 2 * K_ceil + 2 ^ 16
  let r' : ℕ := 64 * r
  let b : ℝ := α / (2 * (d : ℝ))
  obtain ⟨μ, ν, ξ, hreg_μ, hreg_ν, hreg_ξ, hμ0, hμ1, hν0, hν_le_μ, hξ0, hξ_le_ν, hξ1,
      hμ_ub, hν_ub, hξ_ub, _, hb_nu, hb_xi, hμ₀_le_μ, hr'_ub⟩ :=
    km1d_scale_bounds hd B hα0 hα1 hL1
  have hBμ_card : 9 * α⁻¹ ^ 3 ≤ (#(B.dilate μ).carrier : ℝ) :=
    hsmall.trans (Nat.cast_le.mpr (Finset.card_le_card (B.carrier_dilate_mono hμ₀_le_μ)))
  have hr_even : Even r := ⟨K_ceil + 2 ^ 15, by dsimp only [r]; ring⟩
  have hr_ge16 : 2 ^ 16 ≤ r := by dsimp only [r]; omega
  have hr_log : Real.log (2 * α⁻¹) / Real.log 2 ≤ (r : ℝ) :=
    (Nat.le_ceil _).trans (by dsimp only [r, K_ceil]; push_cast; linarith)
  rcases km1d_sifting_or_increment hN B hB_reg hd hrank hA_sub hA_free hα0 hdens hμ0 hν0 hξ0
      hreg_μ hreg_ν hBμ_card hr_even hr_ge16 hr_log hμ_ub hν_ub hξ_ub with
    ⟨B', hB', A', hA'_sub, hA'_free, hA'_inc⟩ |
    ⟨A', s'₀, D, Y, Z, hA'_free, hα₀_lb, hα₀_ub, hshift, hs'₀, hD_sub, hY_sub, hZ_sub, hYD,
      hD_corr, hDYZ, hβ_lb, hγ_lb, _⟩
  · let K_L : ℕ := 5 * r' + 68
    let d' : ℕ := max K_L ⌈(K_L : ℝ) * Real.log (α⁻¹)⌉₊
    have hB'_reg : B'.IsRegular := hB'.elim (fun h ↦ h ▸ hreg_μ) (fun h ↦ h ▸ hreg_ν)
    have hB'_sub : B'.carrier ⊆ B.carrier := by
      rcases hB' with rfl | rfl
      · exact (B.carrier_dilate_mono hμ1).trans_eq (congrArg BohrSet.carrier B.dilate_one)
      · exact (B.carrier_dilate_mono (hν_le_μ.trans hμ1)).trans_eq
          (congrArg BohrSet.carrier B.dilate_one)
    have hB'_rad2 : B'.radius ≤ 2 := by
      rcases hB' with rfl | rfl <;> [rw [B.radius_dilate_of_nonneg hμ0.le];
        rw [B.radius_dilate_of_nonneg hν0.le]]
      · exact (mul_le_of_le_one_left B.radius_nonneg hμ1).trans hrad
      · exact (mul_le_of_le_one_left B.radius_nonneg (hν_le_μ.trans hμ1)).trans hrad
    have hB'_rank : B'.rank ≤ d + d' := by
      rcases hB' with rfl | rfl <;> rw [B.rank_dilate] <;> exact hrank.trans (Nat.le_add_right d d')
    have hd'_ub : (d' : ℝ) ≤ km1dConst * (Real.log (2 * α⁻¹)) ^ km1dConstNat := by
      let L := Real.log (2 * α⁻¹)
      have hL_pos : 0 < L := lt_trans zero_lt_one hL1
      have hKL_ub : (K_L : ℝ) ≤ (2 : ℝ) ^ 26 * L := by
        have hr'u : (r' : ℝ) ≤ (2 : ℝ) ^ 23 * L := hr'_ub
        dsimp only [K_L]; push_cast; linarith
      have hlog_inv : Real.log (α⁻¹) ≤ L :=
        Real.log_le_log (inv_pos.mpr hα0) (by linarith [inv_pos.mpr hα0])
      have hlog_inv_nn : 0 ≤ Real.log (α⁻¹) := Real.log_nonneg ((one_le_inv₀ hα0).mpr hα1)
      have hL_sq : L ≤ L ^ 2 := by simpa [sq] using mul_le_mul_of_nonneg_left hL1.le hL_pos.le
      have hceil : (⌈(K_L : ℝ) * Real.log (α⁻¹)⌉₊ : ℝ) ≤ (2 : ℝ) ^ 27 * L ^ 2 := by
        have h1 := (Nat.ceil_lt_add_one (mul_nonneg (Nat.cast_nonneg K_L) hlog_inv_nn)).le
        have h2 := mul_le_mul hKL_ub hlog_inv hlog_inv_nn (mul_nonneg (by norm_num) hL_pos.le)
        rw [mul_assoc, ← sq] at h2
        linarith [h1, h2, (one_le_pow₀ hL1.le : 1 ≤ L ^ 2)]
      have h1 : (K_L : ℝ) ≤ (2 : ℝ) ^ 27 * L ^ 2 :=
        hKL_ub.trans (mul_le_mul (by norm_num) hL_sq hL_pos.le (by norm_num))
      have hmax : (d' : ℝ) ≤ (2 : ℝ) ^ 27 * L ^ 2 := by
        dsimp only [d']; rw [Nat.cast_max]; exact max_le h1 hceil
      have hL_km : L ^ 2 ≤ L ^ km1dConstNat := pow_le_pow_right₀ hL1.le (by
        rw [km1dConstNat]
        exact le_trans (by decide) (Nat.pow_le_pow_right (by decide) (by decide : 1 ≤ 220)))
      exact hmax.trans (mul_le_mul (two_pow_le_km1dConst (by decide)) hL_km
        (sq_nonneg L) km1dConst_pos.le)
    have hB'_rad_lb : B.radius * Real.exp (-(d' : ℝ)) / (2 * (d : ℝ)) ^ d' ≤ B'.radius := by
      have hexp : Real.exp (-(d' : ℝ)) ≤ α ^ K_L := by
        have hc : (K_L : ℝ) * Real.log (α⁻¹) ≤ (d' : ℝ) :=
          (Nat.le_ceil _).trans (by exact_mod_cast le_max_right K_L _)
        exact (Real.exp_le_exp.mpr (neg_le_neg hc)).trans_eq (by
          rw [Real.log_inv, mul_neg, neg_neg, Real.exp_nat_mul, Real.exp_log hα0])
      have hd1 : (1 : ℝ) ≤ d := Nat.one_le_cast.mpr hd
      have hpow : (2 * (d : ℝ)) ^ K_L ≤ (2 * (d : ℝ)) ^ d' :=
        pow_le_pow_right₀ (by linarith) (le_max_left K_L _)
      have hdiv : Real.exp (-(d' : ℝ)) / (2 * (d : ℝ)) ^ d' ≤ ν :=
        ((div_le_div₀ (by positivity) hexp (by positivity) hpow).trans_eq
          (div_pow _ _ _).symm).trans hb_nu
      have hν_B' : ν * B.radius ≤ B'.radius := by
        rcases hB' with rfl | rfl
        · rw [B.radius_dilate_of_nonneg hμ0.le]
          exact mul_le_mul_of_nonneg_right hν_le_μ B.radius_nonneg
        · rw [B.radius_dilate_of_nonneg hν0.le]
      exact ((by ring : B.radius * Real.exp (-(d' : ℝ)) / (2 * (d : ℝ)) ^ d' =
        (Real.exp (-(d' : ℝ)) / (2 * (d : ℝ)) ^ d') * B.radius).trans_le
        (mul_le_mul_of_nonneg_right hdiv B.radius_nonneg)).trans hν_B'
    exact ⟨B', d', A', hB'_reg, hB'_sub, hB'_rad2, by dsimp only [d', K_L]; omega, hd'_ub,
      hB'_rank, hB'_rad_lb, hA'_sub, hA'_free, hA'_inc⟩
  · let B_μ := B.dilate μ; let B_ν := B.dilate ν; let B_ξ := B.dilate ξ
    let α₀ := finAvg B_μ.carrier (setInd A')
    let β := (#Y : ℝ) / (#B_ν.carrier : ℝ); let γ := (#Z : ℝ) / (#B_ξ.carrier : ℝ)
    have hα₀_pos : 0 < α₀ := (by positivity : 0 < (1 - (2 : ℝ) ^ (-13 : ℤ)) * α).trans_le hα₀_lb
    have hlow_pos : 0 < (1 / 2 : ℝ) * α₀ ^ (2 * r') := by positivity
    have hY_ne : Y.Nonempty := Finset.card_pos.mp (Nat.cast_pos.mp
      ((div_pos_iff_of_pos_right (Nat.cast_pos.mpr B_ν.card_carrier_pos)).mp
        (hlow_pos.trans_le hβ_lb)))
    have hZ_ne : Z.Nonempty := Finset.card_pos.mp (Nat.cast_pos.mp
      ((div_pos_iff_of_pos_right (Nat.cast_pos.mpr B_ξ.card_carrier_pos)).mp
        (hlow_pos.trans_le hγ_lb)))
    have hBξ_rank : B_ξ.rank ≤ d := by dsimp only [B_ξ]; rw [B.rank_dilate]; exact hrank
    have hBξ_rad : B_ξ.radius ≤ 2 := by
      dsimp only [B_ξ]; rw [B.radius_dilate_of_nonneg hξ0.le]
      exact (mul_le_of_le_one_left B.radius_nonneg hξ1).trans hrad
    obtain ⟨B'_ap, d'_ap, hB'_reg, hB'_sub_ξ, hd'_ap1, hB'_rank, hB'_rad, hd'_ap_ub, herr⟩ :=
      almost_periodicity_sub (ε := (2 : ℝ) ^ (-12 : ℤ)) hd B_ν B_ξ hreg_ξ hBξ_rank hBξ_rad
        (by norm_num) (by norm_num) hY_sub hZ_sub hY_ne hZ_ne
        ((Finset.card_le_card hD_sub).trans (Nat.le_mul_of_pos_left _ zero_lt_two))
    have hα₀_half : (1 / 2 : ℝ) * α ≤ α₀ :=
      (mul_le_mul_of_nonneg_right (by norm_num) hα0.le).trans hα₀_lb
    have hβ_lb2 : (1 / 2 : ℝ) * ((1 / 2 : ℝ) * α) ^ (2 * r') ≤ β :=
      (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) hα₀_half _)
        (by norm_num)).trans hβ_lb
    have hγ_lb2 : (1 / 2 : ℝ) * ((1 / 2 : ℝ) * α) ^ (2 * r') ≤ γ :=
      (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) hα₀_half _)
        (by norm_num)).trans hγ_lb
    have hβ1 : β ≤ 1 := (div_le_one (Nat.cast_pos.mpr B_ν.card_carrier_pos)).mpr
      (Nat.cast_le.mpr (Finset.card_le_card hY_sub))
    have hγ1 : γ ≤ 1 := (div_le_one (Nat.cast_pos.mpr B_ξ.card_carrier_pos)).mpr
      (Nat.cast_le.mpr (Finset.card_le_card hZ_sub))
    have hBξ_sub_B : B_ξ.carrier ⊆ B.carrier :=
      (B.carrier_dilate_mono hξ1).trans_eq (congrArg BohrSet.carrier B.dilate_one)
    rw [B.radius_dilate_of_nonneg hξ0.le] at hB'_rad
    obtain ⟨hB'_reg', hB'_car_eq, hB'_sub_B, hB'_rad2, hd'1, hd'_ub, hB'_rank', hB'_rad_lb⟩ :=
      km1d_right_branch_radius_rank hd B B'_ap hrad hB'_reg (hB'_sub_ξ.trans hBξ_sub_B) hd'_ap1
        hB'_rank hα0 hα1 hL1 hr'_ub hb_xi hβ_lb2 hβ1 hγ_lb2 hγ1 hB'_rad hd'_ap_ub
    let B' := if B'_ap.radius ≤ 2 then B'_ap else BohrSet.univBohr N
    let d' := max (11 * r' + 127) (⌈((11 * r' + 127 : ℕ) : ℝ) * Real.log (α⁻¹)⌉₊ + d'_ap)
    simp_rw [← setInd_def] at herr
    have herr_low := (abs_le.mp herr).1
    change -((2 : ℝ) ^ (-12 : ℤ) * β * γ) ≤ _ at herr_low
    have hD_shift_lb : (1 - 2 * (2 : ℝ) ^ (-12 : ℤ)) * β * γ ≤
        finAvg B'.carrier (fun w ↦ finAvg B_ν.carrier (fun y ↦
          finAvg B_ξ.carrier (fun z ↦ setInd D (y - z + w) * setInd Y y * setInd Z z))) := by
      rw [hB'_car_eq]; dsimp only [β, γ, B_ν, B_ξ] at herr_low hDYZ ⊢; linarith
    have h5_lb : (1 + (2 : ℝ) ^ (-10 : ℤ)) * α₀ ^ 2 * β * γ ≤
        finAvg B'.carrier (fun w ↦ finAvg B_ν.carrier (fun y ↦ finAvg B_ξ.carrier (fun z ↦
          setInd Y y * setInd Z z * finAvg B_μ.carrier (fun a ↦
            setInd A' (a + (y - z + w)) * setInd A' (a + s'₀))))) := by
      have hnum : (1 + (2 : ℝ) ^ (-10 : ℤ)) ≤
          (1 + 1 / 512 : ℝ) * (1 - 2 * (2 : ℝ) ^ (-12 : ℤ)) := by norm_num
      have h1 := mul_le_mul_of_nonneg_left hD_shift_lb
        (by positivity : 0 ≤ (1 + 1 / 512 : ℝ) * α₀ ^ 2)
      have h2 : (1 + 1 / 512 : ℝ) * α₀ ^ 2 * ((1 - 2 * (2 : ℝ) ^ (-12 : ℤ)) * β * γ) ≤
          finAvg B'.carrier (fun w ↦ finAvg B_ν.carrier (fun y ↦ finAvg B_ξ.carrier (fun z ↦
            setInd Y y * setInd Z z * finAvg B_μ.carrier (fun a ↦
              setInd A' (a + (y - z + w)) * setInd A' (a + s'₀))))) := by
        refine h1.trans ?_
        rw [← finAvg_const_mul]; refine finAvg_le_finAvg fun w _ ↦ ?_
        rw [← finAvg_const_mul]; refine finAvg_le_finAvg fun y _ ↦ ?_
        rw [← finAvg_const_mul]; refine finAvg_le_finAvg fun z _ ↦ ?_
        have hg : (1 + 1 / 512 : ℝ) * α₀ ^ 2 * setInd D (y - z + w) ≤
            finAvg B_μ.carrier (fun a ↦ setInd A' (a + (y - z + w)) * setInd A' (a + s'₀)) := by
          by_cases hu : y - z + w ∈ D
          · rw [setInd_of_mem hu, mul_one]; exact hD_corr _ hu
          · rw [setInd_of_notMem hu, mul_zero]
            exact finAvg_nonneg fun _ _ ↦ mul_nonneg (setInd_nonneg _ _) (setInd_nonneg _ _)
        have hperm : ∀ a b c d : ℝ, a * (d * b * c) = b * c * (a * d) := fun _ _ _ _ ↦ by ring
        exact (hperm _ _ _ _).le.trans (mul_le_mul_of_nonneg_left hg
          (mul_nonneg (setInd_nonneg Y y) (setInd_nonneg Z z)))
      have h5_lhs : ∀ a c d e : ℝ, ((a * c) * d) * e = a * ((c * d) * e) :=
        fun _ _ _ _ ↦ by ring
      have h5_rhs : ∀ a b c d e : ℝ, (a * b) * ((c * d) * e) = (a * c) * ((b * d) * e) :=
        fun _ _ _ _ _ ↦ by ring
      have hβγ_nn : 0 ≤ α₀ ^ 2 * β * γ := mul_nonneg (mul_nonneg (sq_nonneg α₀)
        (div_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _)))
        (div_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _))
      exact ((h5_lhs _ _ _ _).trans_le (mul_le_mul_of_nonneg_right hnum hβγ_nn)).trans
        ((h5_rhs _ _ _ _ _).trans_le h2)
    have hYZ_avg : (1 + (2 : ℝ) ^ (-10 : ℤ)) * α₀ ^ 2 ≤
        finAvg (Y ×ˢ Z) (fun p ↦ finAvg B'.carrier (fun w ↦ finAvg B_μ.carrier (fun a ↦
          setInd A' (a + (p.1 - p.2 + w)) * setInd A' (a + s'₀)))) := by
      let g : ZMod N → ZMod N → ZMod N → ℝ := fun y z w ↦
        finAvg B_μ.carrier (fun a ↦ setInd A' (a + (y - z + w)) * setInd A' (a + s'₀))
      have heq : finAvg B'.carrier (fun w ↦ finAvg B_ν.carrier (fun y ↦ finAvg B_ξ.carrier
          (fun z ↦ setInd Y y * setInd Z z * g y z w))) =
          β * γ * finAvg (Y ×ˢ Z) (fun p ↦ finAvg B'.carrier (g p.1 p.2)) := by
        rw [finAvg_comm B'.carrier B_ν.carrier]
        have hswap_yz : ∀ y : ZMod N,
            finAvg B'.carrier (fun w ↦ finAvg B_ξ.carrier (fun z ↦
              setInd Y y * setInd Z z * g y z w)) =
            ((#Z : ℝ) / (#B_ξ.carrier : ℝ)) *
              (finAvg Z (fun z ↦ finAvg B'.carrier (g y z)) * setInd Y y) := fun y ↦ by
          rw [finAvg_comm B'.carrier B_ξ.carrier]
          have hin : ∀ z : ZMod N, finAvg B'.carrier (fun w ↦ setInd Y y * setInd Z z * g y z w) =
              (finAvg B'.carrier (g y z) * setInd Z z) * setInd Y y := fun z ↦ by
            rw [finAvg_const_mul, mul_comm (setInd Y y * setInd Z z),
              mul_comm (setInd Y y) (setInd Z z), ← mul_assoc]
          simp_rw [hin]
          rw [finAvg_mul_const, finAvg_mul_setInd_subset hZ_sub hZ_ne, mul_assoc]
        simp_rw [hswap_yz]
        rw [finAvg_const_mul, finAvg_mul_setInd_subset hY_sub hY_ne, finAvg_product Y Z]
        dsimp only [β, γ]; rw [← mul_assoc, mul_comm ((#Z : ℝ) / (#B_ξ.carrier : ℝ))]
      have hβγ_pos : 0 < β * γ := mul_pos
        (div_pos (Nat.cast_pos.mpr hY_ne.card_pos) (Nat.cast_pos.mpr B_ν.card_carrier_pos))
        (div_pos (Nat.cast_pos.mpr hZ_ne.card_pos) (Nat.cast_pos.mpr B_ξ.card_carrier_pos))
      have h5' : β * γ * ((1 + (2 : ℝ) ^ (-10 : ℤ)) * α₀ ^ 2) ≤
          β * γ * finAvg (Y ×ˢ Z) (fun p ↦ finAvg B'.carrier (g p.1 p.2)) :=
        ((by rw [mul_comm, ← mul_assoc] : β * γ * ((1 + (2 : ℝ) ^ (-10 : ℤ)) * α₀ ^ 2) =
          (1 + (2 : ℝ) ^ (-10 : ℤ)) * α₀ ^ 2 * β * γ).trans_le h5_lb).trans_eq heq
      exact le_of_mul_le_mul_left h5' hβγ_pos
    obtain ⟨⟨y₀, z₀⟩, _, hyz₀⟩ := exists_mem_le_of_le_finAvg (hY_ne.product hZ_ne) hYZ_avg
    have hswap : (1 + (2 : ℝ) ^ (-10 : ℤ)) * α₀ ^ 2 ≤ finAvg B_μ.carrier (fun a ↦
        setInd A' (a + s'₀) * finAvg B'.carrier (fun w ↦ setInd A' (a + (y₀ - z₀ + w)))) := by
      refine hyz₀.trans_eq ?_
      rw [finAvg_comm B'.carrier B_μ.carrier]
      refine finAvg_congr rfl fun a _ ↦ ?_
      rw [← finAvg_const_mul]
      exact finAvg_congr rfl fun w _ ↦ mul_comm _ _
    have hs'₀_ub : finAvg B_μ.carrier (fun a ↦ setInd A' (a + s'₀)) ≤
        (1 + (2 : ℝ) ^ (-12 : ℤ)) * α₀ := by
      have hd_pos : (0 : ℝ) < d := Nat.cast_pos.mpr hd
      have halg_d : (d : ℝ) * (1 / ((2 : ℝ) ^ 20 * (d : ℝ))) = 1 / (2 : ℝ) ^ 20 := by
        field_simp [hd_pos.ne']
      have h1 : (d : ℝ) * (ν / μ) ≤ (1 / (2 : ℝ) ^ 20) * (α ^ 2 / 32) ^ r' :=
        (mul_le_mul_of_nonneg_left ((div_le_iff₀ hμ0).mpr hν_ub) hd_pos.le).trans_eq
          (by rw [← mul_assoc, halg_d])
      have h2 : (α ^ 2 / 32) ^ r' ≤ α := by
        have hr'1 : 1 ≤ r' := by dsimp only [r', r]; omega
        have hα2_le : α ^ 2 ≤ α := by simpa [sq] using mul_le_mul_of_nonneg_left hα1 hα0.le
        have hα2_32 : α ^ 2 / 32 ≤ 1 :=
          (div_le_one (by norm_num)).mpr ((hα2_le.trans hα1).trans (by norm_num))
        exact ((pow_le_pow_of_le_one (by positivity) hα2_32 hr'1).trans_eq (pow_one _)).trans
          ((div_le_iff₀ (by norm_num : (0 : ℝ) < 32)).mpr (by linarith [hα0, hα2_le]))
      have h24 : 24 * (d : ℝ) * (ν / μ) ≤ (2 : ℝ) ^ (-13 : ℤ) * α := by
        have h3 := mul_le_mul_of_nonneg_left
          (h1.trans (mul_le_mul_of_nonneg_left h2 (by norm_num))) (by norm_num : (0 : ℝ) ≤ 24)
        rw [mul_assoc (24 : ℝ) (d : ℝ)]
        exact h3.trans ((by rw [← mul_assoc] :
          24 * ((1 / (2 : ℝ) ^ 20) * α) = 24 * (1 / (2 : ℝ) ^ 20) * α).le.trans
          (mul_le_mul_of_nonneg_right (by norm_num) hα0.le))
      have hα_α₀ : (2 : ℝ) ^ (-13 : ℤ) * α ≤ (2 : ℝ) ^ (-12 : ℤ) * α₀ :=
        (mul_le_mul_of_nonneg_right
          (by norm_num : (2 : ℝ) ^ (-13 : ℤ) ≤ (2 : ℝ) ^ (-12 : ℤ) * (1 - (2 : ℝ) ^ (-13 : ℤ)))
          hα0.le).trans ((by rw [mul_assoc] :
            (2 : ℝ) ^ (-12 : ℤ) * (1 - (2 : ℝ) ^ (-13 : ℤ)) * α =
            (2 : ℝ) ^ (-12 : ℤ) * ((1 - (2 : ℝ) ^ (-13 : ℤ)) * α)).le.trans
            (mul_le_mul_of_nonneg_left hα₀_lb (by norm_num)))
      calc finAvg B_μ.carrier (fun a ↦ setInd A' (a + s'₀))
          ≤ α₀ + 24 * (d : ℝ) * (ν / μ) := hshift s'₀ hs'₀
        _ ≤ α₀ + (2 : ℝ) ^ (-13 : ℤ) * α := add_le_add le_rfl h24
        _ ≤ α₀ + (2 : ℝ) ^ (-12 : ℤ) * α₀ := add_le_add le_rfl hα_α₀
        _ = (1 + (2 : ℝ) ^ (-12 : ℤ)) * α₀ := by symm; rw [add_mul, one_mul]
    have hlt_avg : finAvg B_μ.carrier (fun a ↦ setInd A' (a + s'₀) *
          ((1 + (2 : ℝ) ^ (-12 : ℤ)) * α₀)) <
        finAvg B_μ.carrier (fun a ↦ setInd A' (a + s'₀) *
          finAvg B'.carrier (fun w ↦ setInd A' (a + (y₀ - z₀ + w)))) := by
      have h1 : finAvg B_μ.carrier (fun a ↦ setInd A' (a + s'₀) *
            ((1 + (2 : ℝ) ^ (-12 : ℤ)) * α₀)) ≤ (1 + (2 : ℝ) ^ (-12 : ℤ)) ^ 2 * α₀ ^ 2 := by
        rw [finAvg_mul_const]
        exact (mul_le_mul_of_nonneg_right hs'₀_ub (by positivity)).trans_eq (by ring)
      have h2 : (1 + (2 : ℝ) ^ (-12 : ℤ)) ^ 2 * α₀ ^ 2 < (1 + (2 : ℝ) ^ (-10 : ℤ)) * α₀ ^ 2 :=
        mul_lt_mul_of_pos_right (by norm_num) (sq_pos_of_pos hα₀_pos)
      exact (h1.trans_lt h2).trans_le hswap
    obtain ⟨a₀, _, ha₀⟩ := exists_mem_lt_of_finAvg_lt hlt_avg
    have ha₀_mem : a₀ + s'₀ ∈ A' := by
      by_contra hnot
      rw [setInd_of_notMem hnot, zero_mul, zero_mul] at ha₀
      exact lt_irrefl _ ha₀
    rw [setInd_of_mem ha₀_mem, one_mul, one_mul] at ha₀
    let t₀ : ZMod N := a₀ + y₀ - z₀
    let A'' : Finset (ZMod N) := (A'.image (· - t₀)) ∩ B'.carrier
    have havg_eq : finAvg B'.carrier (fun w ↦ setInd A' (a₀ + (y₀ - z₀ + w))) =
        (#A'' : ℝ) / (#B'.carrier : ℝ) := by
      rw [show (fun w ↦ setInd A' (a₀ + (y₀ - z₀ + w))) = setInd (A'.image (· - t₀)) by
        ext w; rw [setInd_image_sub]; congr 1; dsimp only [t₀]; abel, finAvg_setInd_eq_div]
    have hc_inc : (1 + (2 : ℝ) ^ (-35 : ℤ)) * α ≤ (1 + (2 : ℝ) ^ (-12 : ℤ)) * α₀ :=
      (mul_le_mul_of_nonneg_right (by norm_num : (1 + (2 : ℝ) ^ (-35 : ℤ)) ≤
        (1 + (2 : ℝ) ^ (-12 : ℤ)) * (1 - (2 : ℝ) ^ (-13 : ℤ))) hα0.le).trans
        (by rw [mul_assoc]; exact mul_le_mul_of_nonneg_left hα₀_lb (by positivity))
    have hA''_inc : (1 + (2 : ℝ) ^ (-35 : ℤ)) * α * (#B'.carrier : ℝ) ≤ (#A'' : ℝ) :=
      (le_div_iff₀ (Nat.cast_pos.mpr B'.card_carrier_pos)).mp (hc_inc.trans (havg_eq ▸ ha₀.le))
    exact ⟨B', d', A'', hB'_reg', hB'_sub_B, hB'_rad2, hd'1, hd'_ub, hB'_rank', hB'_rad_lb,
      Finset.inter_subset_right,
      (threeAPFree_image_sub hA'_free t₀).mono (by exact_mod_cast Finset.inter_subset_left),
      hA''_inc⟩

end DensityIncrement1D

/-! ### 3. Bohr Iteration and the 1D Kelley–Meka Roth Bound -/

section RothBound

private lemma zmod_threeAPFree_density_le {N : ℕ} (hN3 : 3 ≤ N) (A : Finset (ZMod N))
    (hA_ne : A.Nonempty) (hA_free : ThreeAPFree (A : Set (ZMod N))) :
    let α : ℝ := (#A : ℝ) / (N : ℝ)
    α ≤ 2 / 3 ∧ 1 < Real.log (2 * α⁻¹) := by
  intro α
  have : NeZero N := ⟨by omega⟩
  have : Fact (1 < N) := ⟨by omega⟩
  have h1_ne0 : (1 : ZMod N) ≠ 0 := by
    intro h
    have hv := congrArg ZMod.val h
    rw [ZMod.val_one, ZMod.val_zero] at hv
    omega
  have hpt : ∀ x : ZMod N, setInd A x + setInd A (x + 1) + setInd A (x + 2) ≤ 2 := by
    intro x
    by_cases h1 : x ∈ A
    · by_cases h2 : x + 1 ∈ A
      · by_cases h3 : x + 2 ∈ A
        · have heq : x + (x + 2) = (x + 1) + (x + 1) := by ring
          have h0 : x = x + 1 := hA_free h1 h2 h3 heq
          exact absurd (add_left_cancel (a := x) (by simpa using h0.symm)) h1_ne0
        · rw [setInd_of_notMem h3, add_zero]
          linarith [setInd_le_one A x, setInd_le_one A (x + 1)]
      · rw [setInd_of_notMem h2, add_zero]
        linarith [setInd_le_one A x, setInd_le_one A (x + 2)]
    · rw [setInd_of_notMem h1, zero_add]
      linarith [setInd_le_one A (x + 1), setInd_le_one A (x + 2)]
  have hsum : ∑ x : ZMod N, (setInd A x + setInd A (x + 1) + setInd A (x + 2)) ≤ 2 * (N : ℝ) := by
    have hle := Finset.sum_le_sum fun x (_ : x ∈ Finset.univ) ↦ hpt x
    simpa [Finset.sum_const, ZMod.card, nsmul_eq_mul, mul_comm] using hle
  have hsh : ∀ k : ZMod N, ∑ x : ZMod N, setInd A (x + k) = (#A : ℝ) := fun k ↦ by
    rw [Fintype.sum_equiv (Equiv.addRight k) (fun x ↦ setInd A (x + k)) (setInd A) fun _ ↦ rfl]
    simpa using sum_setInd_eq_card_inter Finset.univ A
  rw [Finset.sum_add_distrib, Finset.sum_add_distrib, hsh 1, hsh 2,
    show ∑ x : ZMod N, setInd A x = (#A : ℝ) by simpa using hsh 0] at hsum
  have hN_pos : (0 : ℝ) < N := Nat.cast_pos.mpr (by omega)
  have hα_ub : α ≤ 2 / 3 := (div_le_iff₀ hN_pos).mpr (by linarith)
  refine ⟨hα_ub, ?_⟩
  have hα_pos : 0 < α := div_pos (Nat.cast_pos.mpr hA_ne.card_pos) hN_pos
  have h3 : 3 ≤ 2 * α⁻¹ := by
    rw [inv_eq_one_div, mul_one_div, le_div_iff₀ hα_pos]; linarith
  exact (Real.lt_log_iff_exp_lt (by positivity)).mpr
    (lt_of_lt_of_le Real.exp_one_lt_d9 (by linarith))

private lemma roth_zmod_final_log_bound {N : ℕ} [NeZero N] {α α_i rad_B μ₀_i : ℝ}
    {i M_max D_step D_max rank_B d_i K_i : ℕ}
    (hα0 : 0 < α) (hα_i_le1 : α_i ≤ 1) (hα_le_i : α ≤ α_i)
    (hL1 : 1 < Real.log (2 * α⁻¹))
    (hM_def : M_max = ⌈Real.log (α⁻¹) / Real.log (1 + (2 : ℝ) ^ (-35 : ℤ))⌉₊ + 1)
    (hD_step : D_step = ⌈km1dConst * (Real.log (2 * α⁻¹)) ^ km1dConstNat⌉₊ + 1)
    (hD_max : D_max = 1 + M_max * D_step)
    (hi_le : i ≤ M_max) (hd_i : d_i = 1 + i * D_step)
    (hrank_le : rank_B ≤ d_i) (hrad_le2 : rad_B ≤ 2)
    (hrad_lb : (Real.exp (-(D_step : ℝ)) / (2 * (D_max : ℝ)) ^ D_step) ^ i ≤ rad_B)
    (hK_i : K_i = ⌈Real.log (2 * α_i⁻¹) / Real.log 2⌉₊ + 1)
    (hμ₀_eq : μ₀_i = (α_i / (2 * (d_i : ℝ))) ^ (km1dConstNat * K_i))
    (hcard_lt : ((rad_B * μ₀_i / (2 * Real.pi)) ^ rank_B) * (N : ℝ) < 9 * α_i⁻¹ ^ 3) :
    let L := Real.log (2 * α⁻¹)
    let C_D : ℝ := (2 : ℝ) ^ 39 * (km1dConst + 2)
    let C_logD : ℝ := C_D + (km1dConstNat : ℝ) + 1
    let C_rad : ℝ := (2 : ℝ) ^ 37 * (km1dConst + 2) * (1 + C_logD)
    let C_mu : ℝ := 4 * km1dConst * (1 + C_logD)
    let C_km : ℝ := max 1 (12 + C_D * (8 + C_rad + C_mu))
    Real.log (N : ℝ) ≤ C_km * L ^ (2 * km1dConstNat + 3) := by
  intro L C_D C_logD C_rad C_mu C_km
  have hkm_pos : 0 < km1dConst := km1dConst_pos
  have hC_D_pos : 0 < C_D := by dsimp only [C_D]; exact mul_pos (by norm_num) (by linarith)
  have hC_logD_nn : 0 ≤ C_logD := by
    dsimp only [C_logD]
    linarith [hC_D_pos, (Nat.cast_nonneg km1dConstNat : (0 : ℝ) ≤ km1dConstNat)]
  have hC_rad_nn : 0 ≤ C_rad := by
    dsimp only [C_rad]; exact mul_nonneg (mul_nonneg (by norm_num) (by linarith)) (by linarith)
  have hC_mu_nn : 0 ≤ C_mu := by
    dsimp only [C_mu]; exact mul_nonneg (mul_nonneg (by norm_num) hkm_pos.le) (by linarith)
  have hlog2_pos : 0 < Real.log 2 := Real.log_pos one_lt_two
  have hlog2_gt : 0.6931471803 < Real.log 2 := Real.log_two_gt_d9
  have hα_i_pos : 0 < α_i := lt_of_lt_of_le hα0 hα_le_i
  have hα1 : α ≤ 1 := hα_le_i.trans hα_i_le1
  have hL_pos : 0 < L := lt_trans zero_lt_one hL1
  have hlog_c2 : (2 : ℝ) ^ (-36 : ℤ) ≤ Real.log (1 + (2 : ℝ) ^ (-35 : ℤ)) := by
    have h1 := Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < (1 + (2 : ℝ) ^ (-35 : ℤ))⁻¹)
    have hc : (2 : ℝ) ^ (-36 : ℤ) ≤ 1 - (1 + (2 : ℝ) ^ (-35 : ℤ))⁻¹ := by norm_num
    rw [Real.log_inv] at h1
    exact hc.trans (by linarith only [h1])
  have hlog_c2_pos : 0 < Real.log (1 + (2 : ℝ) ^ (-35 : ℤ)) :=
    lt_of_lt_of_le (by norm_num) hlog_c2
  have hlog_inv : Real.log (α⁻¹) ≤ L :=
    Real.log_le_log (inv_pos.mpr hα0) (by linarith [inv_pos.mpr hα0])
  have hlog_inv_nn : 0 ≤ Real.log (α⁻¹) := Real.log_nonneg ((one_le_inv₀ hα0).mpr hα1)
  have hM_ub : (M_max : ℝ) ≤ (2 : ℝ) ^ 37 * L := by
    have hdiv : Real.log (α⁻¹) / Real.log (1 + (2 : ℝ) ^ (-35 : ℤ)) ≤ (2 : ℝ) ^ 36 * L :=
      (div_le_iff₀ hlog_c2_pos).mpr (hlog_inv.trans
        ((by norm_num; ring : L = ((2 : ℝ) ^ 36 * L) * (2 : ℝ) ^ (-36 : ℤ)).trans_le
          (mul_le_mul_of_nonneg_left hlog_c2 (by positivity))))
    have hceil := (Nat.ceil_lt_add_one (div_nonneg hlog_inv_nn hlog_c2_pos.le)).le
    rw [hM_def]; push_cast; linarith
  have hDstep_ub : (D_step : ℝ) ≤ (km1dConst + 2) * L ^ km1dConstNat := by
    have hLkm : 1 ≤ L ^ km1dConstNat := one_le_pow₀ hL1.le
    have hceil :=
      (Nat.ceil_lt_add_one (mul_nonneg hkm_pos.le (pow_nonneg hL_pos.le km1dConstNat))).le
    have h2L : 2 ≤ 2 * L ^ km1dConstNat := by linarith
    rw [hD_step]; push_cast; linarith [hceil, h2L]
  have hDmax_pos : 1 ≤ D_max := by rw [hD_max]; omega
  have hDmax1 : (1 : ℝ) ≤ D_max := Nat.one_le_cast.mpr hDmax_pos
  have hDmax_ub : 2 * (D_max : ℝ) ≤ C_D * L ^ (km1dConstNat + 1) := by
    have hprod : (M_max : ℝ) * (D_step : ℝ) ≤
        (2 : ℝ) ^ 37 * (km1dConst + 2) * L ^ (km1dConstNat + 1) :=
      (mul_le_mul hM_ub hDstep_ub (Nat.cast_nonneg _) (by linarith [hkm_pos])).trans_eq
        (by rw [pow_succ']; ring)
    have hLpow : 1 ≤ L ^ (km1dConstNat + 1) := one_le_pow₀ hL1.le
    have h2prod : 2 * ((M_max : ℝ) * (D_step : ℝ)) ≤
        (2 : ℝ) ^ 38 * (km1dConst + 2) * L ^ (km1dConstNat + 1) := by linarith [hprod]
    have h2_le : (2 : ℝ) ≤ (2 : ℝ) ^ 38 * (km1dConst + 2) * L ^ (km1dConstNat + 1) := by
      have h38 : (2 : ℝ) ≤ (2 : ℝ) ^ 38 * (km1dConst + 2) := by linarith [hkm_pos]
      exact h38.trans (le_mul_of_one_le_right (by linarith [hkm_pos]) hLpow)
    rw [hD_max]; push_cast; dsimp only [C_D]; linarith [h2prod, h2_le]
  have hlogD_ub : Real.log (2 * (D_max : ℝ)) ≤ C_logD * L := by
    have h1 := Real.log_le_log (by positivity) hDmax_ub
    rw [Real.log_mul hC_D_pos.ne' (pow_ne_zero (km1dConstNat + 1) hL_pos.ne'), Real.log_pow] at h1
    have hlog_CD : Real.log C_D ≤ C_D :=
      (Real.log_le_sub_one_of_pos hC_D_pos).trans (by linarith)
    have hlog_L : Real.log L ≤ L := (Real.log_le_sub_one_of_pos hL_pos).trans (by linarith)
    have h1' : Real.log (2 * (D_max : ℝ)) ≤ C_D + ((km1dConstNat : ℝ) + 1) * L := by
      have hmul := mul_le_mul_of_nonneg_left hlog_L
        (by positivity : (0 : ℝ) ≤ (km1dConstNat : ℝ) + 1)
      push_cast at h1; linarith
    have hCD_L : C_D ≤ C_D * L := le_mul_of_one_le_right hC_D_pos.le hL1.le
    dsimp only [C_logD]
    linarith [h1', hCD_L]
  have hd_i1 : 1 ≤ d_i := by rw [hd_i]; omega
  have hd_i_le : d_i ≤ D_max := by
    rw [hd_i, hD_max]; exact Nat.add_le_add_left (Nat.mul_le_mul_right _ hi_le) 1
  have hrank_D : rank_B ≤ D_max := hrank_le.trans hd_i_le
  have hrad_pos : 0 < rad_B := lt_of_lt_of_le (by positivity) hrad_lb
  have hμ₀_pos : 0 < μ₀_i := by rw [hμ₀_eq]; positivity
  have hμ₀_le1 : μ₀_i ≤ 1 := by
    rw [hμ₀_eq]
    exact pow_le_one₀ (by positivity) ((div_le_one (by positivity)).mpr
      (by linarith [(Nat.one_le_cast.mpr hd_i1 : (1 : ℝ) ≤ d_i)]))
  have h8_le : rad_B * μ₀_i / 8 ≤ rad_B * μ₀_i / (2 * Real.pi) :=
    div_le_div_of_nonneg_left (by positivity) Real.two_pi_pos (by linarith [Real.pi_lt_d2])
  have h8_le1 : rad_B * μ₀_i / 8 ≤ 1 :=
    (div_le_one (by norm_num)).mpr
      (((mul_le_of_le_one_right hrad_pos.le hμ₀_le1).trans hrad_le2).trans (by norm_num))
  have hN_bound : (N : ℝ) ≤ 9 * α⁻¹ ^ 3 * (8 / (rad_B * μ₀_i)) ^ D_max := by
    have hpow_le : (rad_B * μ₀_i / 8) ^ D_max ≤ (rad_B * μ₀_i / (2 * Real.pi)) ^ rank_B :=
      (pow_le_pow_of_le_one (by positivity) h8_le1 hrank_D).trans
        (pow_le_pow_left₀ (by positivity) h8_le rank_B)
    have hN1 : (rad_B * μ₀_i / 8) ^ D_max * (N : ℝ) ≤ 9 * α⁻¹ ^ 3 := by
      have hα_inv : α_i⁻¹ ≤ α⁻¹ := inv_anti₀ hα0 hα_le_i
      have hmul := (mul_le_mul_of_nonneg_right hpow_le (Nat.cast_nonneg N)).trans hcard_lt.le
      exact hmul.trans (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) hα_inv 3)
        (by norm_num))
    have hinv_eq : (8 / (rad_B * μ₀_i)) ^ D_max = ((rad_B * μ₀_i / 8) ^ D_max)⁻¹ := by
      rw [← inv_pow, inv_div]
    rw [hinv_eq, ← div_eq_mul_inv, le_div_iff₀ (by positivity)]
    linarith [mul_comm (N : ℝ) ((rad_B * μ₀_i / 8) ^ D_max)]
  have hN_pos : (0 : ℝ) < N := Nat.cast_pos.mpr (NeZero.pos N)
  have hlogN := Real.log_le_log hN_pos hN_bound
  rw [Real.log_mul (by positivity) (by positivity), Real.log_mul (by norm_num) (by positivity),
    Real.log_pow, Real.log_pow, Real.log_div (by norm_num) (by positivity),
    Real.log_mul hrad_pos.ne' hμ₀_pos.ne'] at hlogN
  have hrad_log : -Real.log rad_B ≤ C_rad * L ^ (km1dConstNat + 2) := by
    have h1 := Real.log_le_log (by positivity) hrad_lb
    rw [Real.log_pow, Real.log_div (Real.exp_pos _).ne' (by positivity), Real.log_exp,
      Real.log_pow] at h1
    have hneg : -Real.log rad_B ≤
        (i : ℝ) * ((D_step : ℝ) + (D_step : ℝ) * Real.log (2 * (D_max : ℝ))) := by linarith
    have hi_real : (i : ℝ) ≤ (M_max : ℝ) := Nat.cast_le.mpr hi_le
    have hsub : (D_step : ℝ) + (D_step : ℝ) * Real.log (2 * (D_max : ℝ)) ≤
        (km1dConst + 2) * L ^ km1dConstNat * ((1 + C_logD) * L) := by
      have hkm2_nn : 0 ≤ (km1dConst + 2) * L ^ km1dConstNat :=
        mul_nonneg (by linarith [hkm_pos]) (pow_nonneg hL_pos.le km1dConstNat)
      have h1_le_L : 1 + C_logD * L ≤ (1 + C_logD) * L := by linarith [hL1]
      calc (D_step : ℝ) + (D_step : ℝ) * Real.log (2 * (D_max : ℝ))
          = (D_step : ℝ) * (1 + Real.log (2 * (D_max : ℝ))) := by ring
        _ ≤ ((km1dConst + 2) * L ^ km1dConstNat) * (1 + C_logD * L) :=
            mul_le_mul hDstep_ub (by linarith [hlogD_ub])
              (add_nonneg zero_le_one (Real.log_nonneg (by linarith [hDmax1]))) hkm2_nn
        _ ≤ ((km1dConst + 2) * L ^ km1dConstNat) * ((1 + C_logD) * L) :=
            mul_le_mul_of_nonneg_left h1_le_L hkm2_nn
    have hprod := mul_le_mul (hi_real.trans hM_ub) hsub
      (add_nonneg (Nat.cast_nonneg _)
        (mul_nonneg (Nat.cast_nonneg _) (Real.log_nonneg (by linarith [hDmax1]))))
      (mul_nonneg (by norm_num) hL_pos.le)
    exact hneg.trans (hprod.trans_eq (by dsimp only [C_rad]; rw [pow_add, pow_two]; ring))
  have hμ₀_log : -Real.log μ₀_i ≤ C_mu * L ^ 2 := by
    have hK_le : (K_i : ℝ) ≤ 4 * L := by
      have hL_i : Real.log (2 * α_i⁻¹) ≤ L := Real.log_le_log (by positivity)
        (mul_le_mul_of_nonneg_left (inv_anti₀ hα0 hα_le_i) zero_le_two)
      have hL_i_nn : 0 ≤ Real.log (2 * α_i⁻¹) := Real.log_nonneg
        ((one_le_inv₀ hα_i_pos).mpr hα_i_le1 |>.trans (by linarith [inv_pos.mpr hα_i_pos]))
      have hmul2 : L ≤ 2 * L * Real.log 2 :=
        ((one_mul L).symm.trans_le (mul_le_mul_of_nonneg_right
          (by linarith [hlog2_gt] : (1 : ℝ) ≤ 2 * Real.log 2) hL_pos.le)).trans_eq (by ring)
      have hdiv : Real.log (2 * α_i⁻¹) / Real.log 2 ≤ 2 * L :=
        (div_le_iff₀ hlog2_pos).mpr (hL_i.trans hmul2)
      have hceil := (Nat.ceil_lt_add_one (div_nonneg hL_i_nn hlog2_pos.le)).le
      rw [hK_i]; push_cast; linarith
    have hb_le : α / (2 * (D_max : ℝ)) ≤ α_i / (2 * (d_i : ℝ)) :=
      div_le_div₀ (by positivity) hα_le_i (by positivity)
        (mul_le_mul_of_nonneg_left (Nat.cast_le.mpr hd_i_le) zero_le_two)
    have h1 := Real.log_le_log (by positivity)
      ((pow_le_pow_left₀ (by positivity) hb_le _).trans_eq hμ₀_eq.symm)
    rw [Real.log_pow, Real.log_div hα0.ne' (by positivity)] at h1
    have hlog_sub : -(Real.log α - Real.log (2 * (D_max : ℝ))) =
        Real.log (α⁻¹) + Real.log (2 * (D_max : ℝ)) := by
      rw [Real.log_inv]; ring
    have hneg : -Real.log μ₀_i ≤
        ((km1dConstNat * K_i : ℕ) : ℝ) * (Real.log (α⁻¹) + Real.log (2 * (D_max : ℝ))) := by
      rw [← hlog_sub, mul_neg]
      exact neg_le_neg h1
    have hsum_L : Real.log (α⁻¹) + Real.log (2 * (D_max : ℝ)) ≤ (1 + C_logD) * L := by
      linarith [hlog_inv, hlogD_ub]
    have hmul_K : ((km1dConstNat * K_i : ℕ) : ℝ) ≤ 4 * km1dConst * L := by
      rw [Nat.cast_mul]; change km1dConst * (K_i : ℝ) ≤ 4 * km1dConst * L
      exact (mul_le_mul_of_nonneg_left hK_le hkm_pos.le).trans_eq (by ring)
    exact hneg.trans ((mul_le_mul hmul_K hsum_L
      (add_nonneg hlog_inv_nn (Real.log_nonneg (by linarith [hDmax1])))
      (mul_nonneg (mul_nonneg (by norm_num) hkm_pos.le) hL_pos.le)).trans_eq
      (by dsimp only [C_mu]; rw [sq]; ring))
  have hlog9 : Real.log 9 ≤ 9 := (Real.log_le_sub_one_of_pos (by norm_num)).trans (by norm_num)
  have hlog8 : Real.log 8 ≤ 8 := (Real.log_le_sub_one_of_pos (by norm_num)).trans (by norm_num)
  have hL_pow : ∀ k ≤ 2 * km1dConstNat + 3, L ^ k ≤ L ^ (2 * km1dConstNat + 3) :=
    fun k hk ↦ pow_le_pow_right₀ hL1.le hk
  have hterm1 : Real.log 9 + 3 * Real.log (α⁻¹) ≤ 12 * L ^ (2 * km1dConstNat + 3) := by
    have h1 : 1 ≤ L ^ (2 * km1dConstNat + 3) := one_le_pow₀ hL1.le
    have h2 : L ≤ L ^ (2 * km1dConstNat + 3) :=
      (pow_one L).symm.trans_le (hL_pow 1 (by omega))
    linarith [hlog9, h1, hlog_inv, h2]
  have hterm2 : (D_max : ℝ) * (Real.log 8 - (Real.log rad_B + Real.log μ₀_i)) ≤
      C_D * (8 + C_rad + C_mu) * L ^ (2 * km1dConstNat + 3) := by
    have hD_le : (D_max : ℝ) ≤ C_D * L ^ (km1dConstNat + 1) := by linarith [hDmax_ub, hDmax1]
    have hbr_nn : 0 ≤ Real.log 8 - (Real.log rad_B + Real.log μ₀_i) := by
      have hr8 : 0 ≤ Real.log 8 := Real.log_nonneg (by norm_num)
      have hrad_le_two : Real.log rad_B ≤ Real.log 2 := Real.log_le_log hrad_pos hrad_le2
      have hμ₀_le_zero : Real.log μ₀_i ≤ 0 := Real.log_nonpos hμ₀_pos.le hμ₀_le1
      have hr28 : Real.log 2 ≤ Real.log 8 := Real.log_le_log zero_lt_two (by norm_num)
      linarith
    have hbr : Real.log 8 - (Real.log rad_B + Real.log μ₀_i) ≤
        (8 + C_rad + C_mu) * L ^ (km1dConstNat + 2) := by
      have h1 : (1 : ℝ) ≤ L ^ (km1dConstNat + 2) := one_le_pow₀ hL1.le
      have h2 : L ^ 2 ≤ L ^ (km1dConstNat + 2) := pow_le_pow_right₀ hL1.le (by omega)
      have h8 : Real.log 8 ≤ 8 * L ^ (km1dConstNat + 2) := by linarith [hlog8, h1]
      have hmu2 : -Real.log μ₀_i ≤ C_mu * L ^ (km1dConstNat + 2) :=
        hμ₀_log.trans (mul_le_mul_of_nonneg_left h2 hC_mu_nn)
      linarith [h8, hrad_log, hmu2]
    have hmul := mul_le_mul hD_le hbr hbr_nn
      (mul_nonneg hC_D_pos.le (pow_nonneg hL_pos.le (km1dConstNat + 1)))
    exact hmul.trans_eq (by
      rw [mul_assoc, mul_left_comm (L ^ (km1dConstNat + 1)), ← pow_add,
        show (km1dConstNat + 1) + (km1dConstNat + 2) = 2 * km1dConstNat + 3 by omega]; ring)
  have hCkm_ge : 12 + C_D * (8 + C_rad + C_mu) ≤ C_km := le_max_right _ _
  calc Real.log (N : ℝ)
      ≤ Real.log 9 + 3 * Real.log (α⁻¹) +
          (D_max : ℝ) * (Real.log 8 - (Real.log rad_B + Real.log μ₀_i)) := by linarith [hlogN]
    _ ≤ (12 + C_D * (8 + C_rad + C_mu)) * L ^ (2 * km1dConstNat + 3) := by linarith [hterm1, hterm2]
    _ ≤ C_km * L ^ (2 * km1dConstNat + 3) :=
        mul_le_mul_of_nonneg_right hCkm_ge (pow_nonneg hL_pos.le (2 * km1dConstNat + 3))

/-- **1D Kelley–Meka Roth bound in `ZMod N` (`Odd N`)**: iterates `km1d_density_increment` from
`BohrSet.univBohr N` until the smallness hypothesis fails. -/
theorem roth_kelley_meka_zmod :
    ∃ C_km : ℝ, 1 ≤ C_km ∧
      ∀ (N : ℕ) [NeZero N], Odd N →
        ∀ (A : Finset (ZMod N)), A.Nonempty → ThreeAPFree (A : Set (ZMod N)) →
          let α : ℝ := (#A : ℝ) / (N : ℝ)
          Real.log (N : ℝ) ≤ C_km * (Real.log (2 * α⁻¹)) ^ (2 * km1dConstNat + 3) := by
  classical
  let C_D : ℝ := (2 : ℝ) ^ 39 * (km1dConst + 2)
  let C_logD : ℝ := C_D + (km1dConstNat : ℝ) + 1
  let C_rad : ℝ := (2 : ℝ) ^ 37 * (km1dConst + 2) * (1 + C_logD)
  let C_mu : ℝ := 4 * km1dConst * (1 + C_logD)
  let C_km : ℝ := max 1 (12 + C_D * (8 + C_rad + C_mu))
  refine ⟨C_km, le_max_left _ _, fun N _ hN A hA_ne hA_free ↦ ?_⟩
  dsimp only
  let α : ℝ := (#A : ℝ) / (N : ℝ)
  have hN_pos : (0 : ℝ) < N := Nat.cast_pos.mpr (NeZero.pos N)
  have hα0 : 0 < α := div_pos (Nat.cast_pos.mpr hA_ne.card_pos) hN_pos
  have hα1 : α ≤ 1 := (div_le_one hN_pos).mpr
    (Nat.cast_le.mpr ((Finset.card_le_univ A).trans_eq (ZMod.card N)))
  rcases eq_or_lt_of_le (Nat.succ_le_of_lt (NeZero.pos N)) with hN1 | hN_gt1
  · subst hN1
    rw [Nat.cast_one, Real.log_one]
    have hα_pos : 0 < (#A : ℝ) / 1 := div_pos (Nat.cast_pos.mpr hA_ne.card_pos) one_pos
    have hα_le1 : (#A : ℝ) / 1 ≤ 1 := by
      have hA1 : #A ≤ 1 := (Finset.card_le_univ A).trans_eq (ZMod.card 1)
      simpa using (by exact_mod_cast hA1 : (#A : ℝ) ≤ 1)
    have hlog_nn : 0 ≤ Real.log (2 * ((#A : ℝ) / 1)⁻¹) :=
      Real.log_nonneg ((one_le_inv₀ hα_pos).mpr hα_le1 |>.trans
        (by linarith [inv_pos.mpr hα_pos]))
    exact mul_nonneg (zero_le_one.trans (le_max_left _ _))
      (pow_nonneg hlog_nn (2 * km1dConstNat + 3))
  have hN3 : 3 ≤ N := by
    obtain ⟨k, rfl⟩ := hN
    omega
  obtain ⟨_, hL1⟩ := zmod_threeAPFree_density_le hN3 A hA_ne hA_free
  let c₂ : ℝ := (2 : ℝ) ^ (-35 : ℤ)
  let L : ℝ := Real.log (2 * α⁻¹)
  let M_max : ℕ := ⌈Real.log (α⁻¹) / Real.log (1 + c₂)⌉₊ + 1
  let D_step : ℕ := ⌈km1dConst * L ^ km1dConstNat⌉₊ + 1
  let D_max : ℕ := 1 + M_max * D_step
  let ρ_step : ℝ := Real.exp (-(D_step : ℝ)) / (2 * (D_max : ℝ)) ^ D_step
  let Good : ℕ → Prop := fun i ↦ ∃ (B_i : BohrSet N) (A_i : Finset (ZMod N)),
    B_i.IsRegular ∧ B_i.rank ≤ 1 + i * D_step ∧ B_i.radius ≤ 2 ∧
    ρ_step ^ i ≤ B_i.radius ∧ A_i ⊆ B_i.carrier ∧ A_i.Nonempty ∧
    ThreeAPFree (A_i : Set (ZMod N)) ∧ (1 + c₂) ^ i * α * (#B_i.carrier : ℝ) ≤ (#A_i : ℝ)
  have hc₂_pos : 0 < c₂ := by dsimp only [c₂]; norm_num
  have hlog_c2_pos : 0 < Real.log (1 + c₂) := Real.log_pos (by linarith)
  have hi_lt_M : ∀ i : ℕ, Good i → i < M_max := by
    rintro i ⟨B_i, A_i, _, _, _, _, hA_sub, _, _, hinc⟩
    have hB_pos : (0 : ℝ) < #B_i.carrier := Nat.cast_pos.mpr B_i.card_carrier_pos
    have hle1 : (1 + c₂) ^ i * α ≤ 1 := by
      have hcard : (#A_i : ℝ) ≤ (#B_i.carrier : ℝ) :=
        Nat.cast_le.mpr (Finset.card_le_card hA_sub)
      exact le_of_mul_le_mul_right (hinc.trans (hcard.trans_eq (one_mul _).symm)) hB_pos
    have hpow : (1 + c₂) ^ i ≤ α⁻¹ := by rw [inv_eq_one_div, le_div_iff₀ hα0]; linarith
    have hlog_le := Real.log_le_log (pow_pos (by linarith) i) hpow
    rw [Real.log_pow] at hlog_le
    have hi_ceil : i ≤ ⌈Real.log (α⁻¹) / Real.log (1 + c₂)⌉₊ :=
      Nat.cast_le.mp (((le_div_iff₀ hlog_c2_pos).mpr hlog_le).trans (Nat.le_ceil _))
    dsimp only [M_max]; omega
  have h0_good : Good 0 := by
    refine ⟨BohrSet.univBohr N, A, BohrSet.isRegular_univBohr N, by simp, by norm_num, by norm_num,
      by simp, hA_ne, hA_free, ?_⟩
    rw [pow_zero, one_mul, BohrSet.carrier_univBohr, Finset.card_univ, ZMod.card]
    dsimp only [α]; rw [div_mul_cancel₀ _ hN_pos.ne']
  let I : Finset ℕ := (Finset.range (M_max + 1)).filter Good
  have hI_ne : I.Nonempty := ⟨0, Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega), h0_good⟩⟩
  let i := I.max' hI_ne
  obtain ⟨hi_range, B_i, A_i, hB_reg, hB_rank, hB_rad, hB_rad_lb, hA_sub, hA_ne_i, hA_free_i,
      hinc_i⟩ := Finset.mem_filter.mp (Finset.max'_mem I hI_ne)
  have hi_lt : i < M_max := hi_lt_M i ⟨B_i, A_i, hB_reg, hB_rank, hB_rad, hB_rad_lb, hA_sub,
    hA_ne_i, hA_free_i, hinc_i⟩
  let d_i : ℕ := 1 + i * D_step
  let α_i : ℝ := (#A_i : ℝ) / (#B_i.carrier : ℝ)
  let K_i : ℕ := ⌈Real.log (2 * α_i⁻¹) / Real.log 2⌉₊ + 1
  let μ₀_i : ℝ := (α_i / (2 * (d_i : ℝ))) ^ (km1dConstNat * K_i)
  have hB_i_pos : (0 : ℝ) < #B_i.carrier := Nat.cast_pos.mpr B_i.card_carrier_pos
  have hα_le_i : α ≤ α_i := by
    have h1 : α ≤ (1 + c₂) ^ i * α := le_mul_of_one_le_left hα0.le (one_le_pow₀ (by linarith))
    exact h1.trans ((le_div_iff₀ hB_i_pos).mpr hinc_i)
  have hα_i_pos : 0 < α_i := lt_of_lt_of_le hα0 hα_le_i
  have hα_i_le1 : α_i ≤ 1 := (div_le_one hB_i_pos).mpr
    (Nat.cast_le.mpr (Finset.card_le_card hA_sub))
  have hnot_small : (#(B_i.dilate μ₀_i).carrier : ℝ) < 9 * α_i⁻¹ ^ 3 := by
    by_contra hsmall
    push Not at hsmall
    obtain ⟨B', d', A', hB'_reg, _, hB'_rad2, _, hd'_ub, hB'_rank, hB'_rad_lb, hA'_sub,
        hA'_free, hA'_inc⟩ :=
      km1d_density_increment hN (by omega : 1 ≤ d_i) B_i hB_reg hB_rank hB_rad hA_sub hA_ne_i
        hA_free_i hsmall
    have hL_i_le : Real.log (2 * α_i⁻¹) ≤ L := Real.log_le_log (by positivity)
      (mul_le_mul_of_nonneg_left (inv_anti₀ hα0 hα_le_i) zero_le_two)
    have hL_i_nn : 0 ≤ Real.log (2 * α_i⁻¹) := Real.log_nonneg
      ((one_le_inv₀ hα_i_pos).mpr hα_i_le1 |>.trans (by linarith [inv_pos.mpr hα_i_pos]))
    have hd'_le_step : d' ≤ D_step := by
      have h1 : (d' : ℝ) ≤ km1dConst * L ^ km1dConstNat := hd'_ub.trans
        (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hL_i_nn hL_i_le _) km1dConst_pos.le)
      have h2 : km1dConst * L ^ km1dConstNat < (D_step : ℝ) := by
        dsimp only [D_step]; push_cast
        linarith [Nat.le_ceil (km1dConst * L ^ km1dConstNat)]
      exact_mod_cast (h1.trans_lt h2).le
    have hd_i_le : d_i ≤ D_max := by
      dsimp only [d_i, D_max]; exact Nat.add_le_add_left (Nat.mul_le_mul_right _ hi_lt.le) 1
    have hρ_le : ρ_step ≤ Real.exp (-(d' : ℝ)) / (2 * (d_i : ℝ)) ^ d' := by
      have hexp : Real.exp (-(D_step : ℝ)) ≤ Real.exp (-(d' : ℝ)) :=
        Real.exp_le_exp.mpr (by exact_mod_cast Int.neg_le_neg (Int.ofNat_le.mpr hd'_le_step))
      have hbase : 2 * (d_i : ℝ) ≤ 2 * (D_max : ℝ) :=
        mul_le_mul_of_nonneg_left (Nat.cast_le.mpr hd_i_le) zero_le_two
      have hd_i1 : (1 : ℝ) ≤ 2 * (d_i : ℝ) := by
        have : 1 ≤ d_i := by dsimp only [d_i]; omega
        exact_mod_cast (by omega : 1 ≤ 2 * d_i)
      have hpow : (2 * (d_i : ℝ)) ^ d' ≤ (2 * (D_max : ℝ)) ^ D_step :=
        (pow_le_pow_left₀ (by positivity) hbase d').trans
          (pow_le_pow_right₀ (hd_i1.trans hbase) hd'_le_step)
      exact div_le_div₀ (by positivity) hexp (by positivity) hpow
    have hB'_rad_step : ρ_step ^ (i + 1) ≤ B'.radius := by
      rw [pow_succ]
      have h1 := mul_le_mul_of_nonneg_right hB_rad_lb
        (by dsimp only [ρ_step]; positivity : 0 ≤ ρ_step)
      exact (h1.trans (mul_le_mul_of_nonneg_left hρ_le B_i.radius_nonneg)).trans
        ((le_of_eq (by ring)).trans hB'_rad_lb)
    have hA'_ne : A'.Nonempty := Finset.card_pos.mp (Nat.cast_pos.mp (lt_of_lt_of_le
      (mul_pos (mul_pos (by positivity) hα_i_pos) (Nat.cast_pos.mpr B'.card_carrier_pos)) hA'_inc))
    have hinc_next : (1 + c₂) ^ (i + 1) * α * (#B'.carrier : ℝ) ≤ (#A' : ℝ) := by
      have h2 := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left
        ((le_div_iff₀ hB_i_pos).mpr hinc_i) (by dsimp only [c₂]; positivity : 0 ≤ 1 + c₂))
        (Nat.cast_nonneg #B'.carrier)
      exact ((by rw [pow_succ]; ring : (1 + c₂) ^ (i + 1) * α * (#B'.carrier : ℝ) =
        (1 + c₂) * ((1 + c₂) ^ i * α) * (#B'.carrier : ℝ)).trans_le h2).trans hA'_inc
    have hsucc_good : Good (i + 1) := ⟨B', A', hB'_reg,
      hB'_rank.trans (by dsimp only [d_i]; nlinarith [hd'_le_step]), hB'_rad2, hB'_rad_step,
      hA'_sub, hA'_ne, hA'_free, hinc_next⟩
    have hle_max := Finset.le_max' I (i + 1)
      (Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega), hsucc_good⟩)
    exact absurd hle_max (by change ¬ (i + 1 ≤ i); omega)
  have hμ₀_pos : 0 ≤ μ₀_i := by dsimp only [μ₀_i]; positivity
  have hμ₀_le1 : μ₀_i ≤ 1 := by
    dsimp only [μ₀_i]
    exact pow_le_one₀ (by positivity) ((div_le_one (by positivity)).mpr
      (by have : (1 : ℝ) ≤ d_i := Nat.one_le_cast.mpr (by dsimp only [d_i]; omega); linarith))
  have hdil_rad : (B_i.dilate μ₀_i).radius ≤ 2 * Real.pi := by
    rw [B_i.radius_dilate_of_nonneg hμ₀_pos]
    have h2 : μ₀_i * B_i.radius ≤ 2 :=
      (mul_le_of_le_one_left B_i.radius_nonneg hμ₀_le1).trans hB_rad
    linarith [Real.pi_gt_d2]
  have hcard_ge := (B_i.dilate μ₀_i).card_carrier_ge hdil_rad
  rw [B_i.radius_dilate_of_nonneg hμ₀_pos, B_i.rank_dilate] at hcard_ge
  exact roth_zmod_final_log_bound hα0 hα_i_le1 hα_le_i hL1 rfl rfl rfl hi_lt.le rfl
    hB_rank hB_rad hB_rad_lb rfl rfl (by
      dsimp only [μ₀_i, d_i, K_i, D_step, L, α] at hcard_ge hnot_small
      rw [mul_comm B_i.radius]
      exact hcard_ge.trans_lt hnot_small)

private lemma roth_kelley_meka_bound_le_half :
    ∃ c₀ : ℝ, 0 < c₀ ∧ c₀ ≤ 1 / 2 ∧
      ∀ ⦃m : ℕ⦄, 3 ≤ m → ∀ S : Finset ℤ, S ⊆ Finset.Icc (1 : ℤ) m →
        ThreeAPFree (S : Set ℤ) →
        (#S : ℝ) ≤ Real.exp (-c₀ * (Real.log (m : ℝ)) ^ c₀) * (m : ℝ) := by
  obtain ⟨C_km, hCkm_ge1, hzmod⟩ := roth_kelley_meka_zmod
  let K : ℕ := 2 * km1dConstNat + 3
  have hK1 : 1 ≤ K := by dsimp only [K]; omega
  have hK_pos : (0 : ℝ) < K := Nat.cast_pos.mpr hK1
  have hCkm_pos : 0 < C_km := zero_lt_one.trans_le hCkm_ge1
  let c₁ : ℝ := min (1 / (K : ℝ)) (C_km ^ (-(1 / (K : ℝ))))
  have hc₁_pos : 0 < c₁ := lt_min (by positivity) (Real.rpow_pos_of_pos hCkm_pos _)
  have hc₁_le_one : c₁ ≤ 1 := (min_le_left _ _).trans ((div_le_one hK_pos).mpr
    (Nat.one_le_cast.mpr hK1))
  let L₀ : ℝ := max 2 (((2 * Real.log 6) / c₁) ^ (1 / c₁))
  have hL₀2 : 2 ≤ L₀ := le_max_left _ _
  have h1_N₀_pos : 0 < 1 - 1 / Real.exp L₀ := by
    rw [sub_pos, div_lt_one (Real.exp_pos L₀)]
    have hexp2 : (4 : ℝ) ≤ Real.exp 2 := by
      have h1 : (2 : ℝ) ≤ Real.exp 1 := by linarith [Real.add_one_le_exp (1 : ℝ)]
      exact (by norm_num : (4 : ℝ) = 2 * 2).trans_le
        ((mul_le_mul h1 h1 zero_le_two (by positivity)).trans_eq (by rw [← Real.exp_add]; norm_num))
    linarith [hexp2.trans (Real.exp_le_exp.mpr hL₀2)]
  let δ₀ : ℝ := -Real.log (1 - 1 / Real.exp L₀)
  have hδ₀_pos : 0 < δ₀ := neg_pos.mpr (Real.log_neg h1_N₀_pos (sub_lt_self 1 (by positivity)))
  let c₀ : ℝ := min (1 / 2) (min (c₁ / 2) (δ₀ / L₀))
  have hc₀_pos : 0 < c₀ := lt_min (by norm_num) (lt_min (by positivity) (by positivity))
  have hc₀_half : c₀ ≤ 1 / 2 := min_le_left _ _
  have hc₀_c1 : c₀ ≤ c₁ / 2 := (min_le_right _ _).trans (min_le_left _ _)
  have hc₀_δ₀ : c₀ ≤ δ₀ / L₀ := (min_le_right _ _).trans (min_le_right _ _)
  refine ⟨c₀, hc₀_pos, hc₀_half, fun m hm S hS_sub hS_free ↦ ?_⟩
  have hm_pos : (0 : ℝ) < m := Nat.cast_pos.mpr (by omega)
  rcases S.eq_empty_or_nonempty with rfl | hS_ne
  · simp only [Finset.card_empty, CharP.cast_eq_zero]; positivity
  have hm_gt1 : 1 < Real.log (m : ℝ) := by
    have hm3 : (3 : ℝ) ≤ m := by exact_mod_cast hm
    exact (Real.lt_log_iff_exp_lt hm_pos).mpr (lt_of_lt_of_le Real.exp_one_lt_d9 (by linarith))
  rcases lt_or_ge (Real.log (m : ℝ)) L₀ with hLm_lt | hLm_ge
  · have hS_lt : #S < m := by
      refine (Finset.card_lt_card (Finset.ssubset_iff_subset_ne.mpr ⟨hS_sub, ?_⟩)).trans_eq
        (by rw [Int.card_Icc, add_sub_cancel_right, Int.toNat_natCast])
      rintro rfl
      have h1 : (1 : ℤ) ∈ Finset.Icc (1 : ℤ) m := Finset.mem_Icc.mpr ⟨le_rfl, by omega⟩
      have h2 : (2 : ℤ) ∈ Finset.Icc (1 : ℤ) m := Finset.mem_Icc.mpr ⟨by omega, by omega⟩
      have h3 : (3 : ℤ) ∈ Finset.Icc (1 : ℤ) m := Finset.mem_Icc.mpr ⟨by omega, by omega⟩
      have heq := hS_free h1 h2 h3 (by decide : (1 : ℤ) + 3 = 2 + 2)
      omega
    have hcS : (#S : ℝ) ≤ (1 - 1 / (m : ℝ)) * (m : ℝ) := by
      rw [sub_mul, one_mul, one_div_mul_cancel hm_pos.ne']
      linarith [show (#S : ℝ) + 1 ≤ (m : ℝ) by exact_mod_cast hS_lt]
    have h1_exp : 1 - 1 / (m : ℝ) ≤ Real.exp (-δ₀) := by
      rw [show Real.exp (-δ₀) = 1 - 1 / Real.exp L₀ by
        dsimp only [δ₀]; rw [neg_neg, Real.exp_log h1_N₀_pos]]
      linarith [one_div_le_one_div_of_le hm_pos
        ((Real.exp_log hm_pos).symm.trans_le (Real.exp_le_exp.mpr hLm_lt.le))]
    have hc₀_Lm : c₀ * (Real.log (m : ℝ)) ^ c₀ ≤ δ₀ := by
      have hpow1 : (Real.log (m : ℝ)) ^ c₀ ≤ Real.log (m : ℝ) :=
        (Real.rpow_le_rpow_of_exponent_le hm_gt1.le (hc₀_half.trans (by norm_num))).trans_eq
          (Real.rpow_one _)
      exact (mul_le_mul hc₀_δ₀ (hpow1.trans hLm_lt.le) (by positivity) (by positivity)).trans_eq
        (div_mul_cancel₀ _ (by linarith))
    exact hcS.trans (mul_le_mul_of_nonneg_right
      (h1_exp.trans (Real.exp_le_exp.mpr (by linarith))) hm_pos.le)
  · obtain ⟨hA_free, hA_card⟩ := threeAPFree_zmod_image_of_subset_Icc hS_sub hS_free
    let N := 2 * m + 1
    have : NeZero N := ⟨by omega⟩
    have hN_odd : Odd N := ⟨m, rfl⟩
    let A := S.image (Int.cast : ℤ → ZMod N)
    have hA_ne : A.Nonempty := hS_ne.image _
    have hlogN := hzmod N hN_odd A hA_ne hA_free
    dsimp only at hlogN
    have hN_pos : (0 : ℝ) < N := Nat.cast_pos.mpr (NeZero.pos N)
    have hS_pos : (0 : ℝ) < #S := Nat.cast_pos.mpr hS_ne.card_pos
    have hS_le_m : (#S : ℝ) ≤ (m : ℝ) := by
      exact_mod_cast (Finset.card_le_card hS_sub).trans_eq
        (by rw [Int.card_Icc, add_sub_cancel_right, Int.toNat_natCast])
    have hα_eq : 2 * ((#A : ℝ) / (N : ℝ))⁻¹ = 2 * (N : ℝ) / (#S : ℝ) := by
      rw [hA_card, inv_div]; ring
    rw [hα_eq] at hlogN
    have hlog_inv_pos : 0 ≤ Real.log (2 * (N : ℝ) / (#S : ℝ)) :=
      Real.log_nonneg ((one_le_div hS_pos).mpr (by dsimp only [N]; push_cast; linarith))
    have hlogm_le_N : Real.log (m : ℝ) ≤ Real.log (N : ℝ) :=
      Real.log_le_log hm_pos (by dsimp only [N]; push_cast; linarith)
    have hrpow_le : (Real.log (m : ℝ) / C_km) ^ (1 / (K : ℝ)) ≤
        Real.log (2 * (N : ℝ) / (#S : ℝ)) := by
      have h1 : Real.log (m : ℝ) / C_km ≤ Real.log (2 * (N : ℝ) / (#S : ℝ)) ^ K :=
        (div_le_iff₀' hCkm_pos).mpr (hlogm_le_N.trans hlogN)
      have h2 := Real.rpow_le_rpow (div_nonneg (zero_le_one.trans hm_gt1.le) hCkm_pos.le) h1
        (by positivity : 0 ≤ 1 / (K : ℝ))
      rwa [← Real.rpow_natCast _ K, ← Real.rpow_mul hlog_inv_pos,
        mul_one_div_cancel hK_pos.ne', Real.rpow_one] at h2
    have hc₁_rpow : c₁ * (Real.log (m : ℝ)) ^ c₁ ≤ Real.log (2 * (N : ℝ) / (#S : ℝ)) := by
      have hpow_c1 : (Real.log (m : ℝ)) ^ c₁ ≤ (Real.log (m : ℝ)) ^ (1 / (K : ℝ)) :=
        Real.rpow_le_rpow_of_exponent_le hm_gt1.le (min_le_left _ _)
      have hc_inv : c₁ ≤ (1 / C_km) ^ (1 / (K : ℝ)) := by
        rw [one_div C_km, Real.inv_rpow hCkm_pos.le, ← Real.rpow_neg hCkm_pos.le]
        exact min_le_right _ _
      calc c₁ * (Real.log (m : ℝ)) ^ c₁
          ≤ (1 / C_km) ^ (1 / (K : ℝ)) * (Real.log (m : ℝ)) ^ (1 / (K : ℝ)) :=
            mul_le_mul hc_inv hpow_c1 (by positivity) (by positivity)
        _ = (Real.log (m : ℝ) / C_km) ^ (1 / (K : ℝ)) := by
            rw [← Real.mul_rpow (by positivity) (zero_le_one.trans hm_gt1.le),
              one_div C_km, mul_comm C_km⁻¹, ← div_eq_mul_inv]
        _ ≤ Real.log (2 * (N : ℝ) / (#S : ℝ)) := hrpow_le
    have hS_6m : (#S : ℝ) ≤ 6 * (m : ℝ) * Real.exp (-c₁ * (Real.log (m : ℝ)) ^ c₁) := by
      have hexp := Real.exp_le_exp.mpr hc₁_rpow
      rw [Real.exp_log (div_pos (by positivity) hS_pos), le_div_iff₀ hS_pos] at hexp
      have h2N : 2 * (N : ℝ) ≤ 6 * (m : ℝ) := by
        have hmR : (3 : ℝ) ≤ m := by exact_mod_cast hm
        dsimp only [N]; push_cast; linarith
      have hmul := mul_le_mul_of_nonneg_right hexp (Real.exp_nonneg (-c₁ * (Real.log (m : ℝ)) ^ c₁))
      rw [mul_right_comm _ (#S : ℝ), ← Real.exp_add] at hmul
      rw [neg_mul, add_neg_cancel, Real.exp_zero, one_mul, ← neg_mul] at hmul
      exact hmul.trans (mul_le_mul_of_nonneg_right h2N (Real.exp_nonneg _))
    have h6_le : 6 ≤ Real.exp ((c₁ / 2) * (Real.log (m : ℝ)) ^ c₁) := by
      have h1 : ((2 * Real.log 6) / c₁) ^ (1 / c₁) ≤ Real.log (m : ℝ) :=
        (le_max_right 2 _).trans hLm_ge
      have h2 := Real.rpow_le_rpow (by positivity) h1 hc₁_pos.le
      rw [← Real.rpow_mul (div_nonneg (mul_nonneg zero_le_two (Real.log_nonneg (by norm_num)))
        hc₁_pos.le), one_div_mul_cancel hc₁_pos.ne', Real.rpow_one, div_le_iff₀ hc₁_pos] at h2
      have hlog6 : Real.log 6 ≤ (c₁ / 2) * (Real.log (m : ℝ)) ^ c₁ := by linarith
      exact (Real.exp_log (by norm_num : (0 : ℝ) < 6)).symm.trans_le (Real.exp_le_exp.mpr hlog6)
    have hexp_comb : 6 * Real.exp (-c₁ * (Real.log (m : ℝ)) ^ c₁) ≤
        Real.exp (-c₀ * (Real.log (m : ℝ)) ^ c₀) := by
      have h1 := (mul_le_mul_of_nonneg_right h6_le
        (Real.exp_nonneg (-c₁ * (Real.log (m : ℝ)) ^ c₁))).trans_eq (Real.exp_add _ _).symm
      have h2 : c₀ * (Real.log (m : ℝ)) ^ c₀ ≤ (c₁ / 2) * (Real.log (m : ℝ)) ^ c₁ :=
        mul_le_mul hc₀_c1 (Real.rpow_le_rpow_of_exponent_le hm_gt1.le
          (hc₀_c1.trans (by linarith [hc₁_le_one]))) (by positivity) (by positivity)
      exact h1.trans (Real.exp_le_exp.mpr (by linarith))
    calc (#S : ℝ)
        ≤ (6 * Real.exp (-c₁ * (Real.log (m : ℝ)) ^ c₁)) * (m : ℝ) := by linarith [hS_6m]
      _ ≤ Real.exp (-c₀ * (Real.log (m : ℝ)) ^ c₀) * (m : ℝ) :=
          mul_le_mul_of_nonneg_right hexp_comb hm_pos.le

/-- **1D Kelley–Meka Roth theorem on `[1, m]` (`3 ≤ m`)**: there exists `c₀ > 0` such that
every `ThreeAPFree` subset `S ⊆ Finset.Icc 1 m` satisfies
`(#S : ℝ) ≤ Real.exp (-c₀ * (Real.log m) ^ c₀) * m`. -/
theorem roth_kelley_meka_bound :
    ∃ c₀ > 0, ∀ ⦃m : ℕ⦄, 3 ≤ m → ∀ S : Finset ℤ, S ⊆ Finset.Icc (1 : ℤ) m →
      ThreeAPFree (S : Set ℤ) → (#S : ℝ) ≤ Real.exp (-c₀ * (Real.log (m : ℝ)) ^ c₀) * (m : ℝ) :=
  let ⟨c₀, hc₀, _, h⟩ := roth_kelley_meka_bound_le_half
  ⟨c₀, hc₀, h⟩

/-- **1D Kelley–Meka Roth theorem for all `m : ℕ` (with prefactor `2`)**: there exists `c₀ > 0`
such that for all `m : ℕ` and every `ThreeAPFree` subset `S ⊆ Finset.Icc 1 m`,
`(#S : ℝ) ≤ 2 * Real.exp (-c₀ * (Real.log m) ^ c₀) * m`. -/
theorem roth_kelley_meka_bound_all :
    ∃ c₀ > 0, ∀ (m : ℕ) (S : Finset ℤ), S ⊆ Finset.Icc (1 : ℤ) m →
      ThreeAPFree (S : Set ℤ) →
      (#S : ℝ) ≤ 2 * Real.exp (-c₀ * (Real.log (m : ℝ)) ^ c₀) * (m : ℝ) := by
  obtain ⟨c₀, hc₀_pos, hc₀_half, h3⟩ := roth_kelley_meka_bound_le_half
  refine ⟨c₀, hc₀_pos, fun m S hS_sub hS_free ↦ ?_⟩
  rcases eq_or_ne m 0 with rfl | hm0
  · have hS_emp : S = ∅ := Finset.subset_empty.mp (hS_sub.trans (by decide))
    simp [hS_emp]
  rcases eq_or_ne m 1 with rfl | hm1
  · have hS_le : #S ≤ 1 := (Finset.card_le_card hS_sub).trans (by decide)
    rw [Nat.cast_one, Real.log_one, Real.zero_rpow hc₀_pos.ne', mul_zero, Real.exp_zero, mul_one,
      mul_one]
    exact_mod_cast hS_le.trans (by decide : 1 ≤ 2)
  rcases eq_or_ne m 2 with rfl | hm2
  · have hS_le : #S ≤ 2 := (Finset.card_le_card hS_sub).trans (by decide)
    have hlog2_pos : 0 < Real.log 2 := Real.log_pos one_lt_two
    have hlog2_lt : Real.log 2 ≤ 1 := by linarith [Real.log_two_lt_d9]
    have hrpow_le : (Real.log 2) ^ c₀ ≤ 1 := Real.rpow_le_one hlog2_pos.le hlog2_lt hc₀_pos.le
    have hle_log2 : c₀ * (Real.log 2) ^ c₀ ≤ Real.log 2 := by
      have h1 : c₀ * (Real.log 2) ^ c₀ ≤ 1 / 2 := by nlinarith [hc₀_pos, hc₀_half, hrpow_le]
      linarith [Real.log_two_gt_d9]
    have hexp : (1 / 2 : ℝ) ≤ Real.exp (-c₀ * (Real.log ((2 : ℕ) : ℝ)) ^ c₀) := by
      have h := Real.exp_le_exp.mpr (by linarith : -Real.log 2 ≤ -c₀ * (Real.log 2) ^ c₀)
      rw [Real.exp_neg, Real.exp_log zero_lt_two, ← one_div] at h
      simpa using h
    have hmul := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hexp zero_le_two)
      (by norm_num : (0 : ℝ) ≤ ((2 : ℕ) : ℝ))
    have hS_leR : (#S : ℝ) ≤ ((2 : ℕ) : ℝ) := by exact_mod_cast hS_le
    rw [Nat.cast_ofNat] at hmul hS_leR ⊢
    exact hS_leR.trans (by linarith [hmul])
  have hm3 : 3 ≤ m := by omega
  exact (h3 hm3 S hS_sub hS_free).trans (by
    linarith [(by positivity : 0 ≤ Real.exp (-c₀ * (Real.log (m : ℝ)) ^ c₀) * (m : ℝ))])

end RothBound

end Papers.arxiv_2404_07180
