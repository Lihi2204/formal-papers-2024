module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Lukas Michel, Alex Scott, "Lower bounds for
   graph reconstruction with maximal independent set queries", arXiv:2404.03472,
   https://arxiv.org/abs/2404.03472v1, DOI: https://doi.org/10.1016/j.tcs.2025.115121. Original
   paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Combinatorics.SetFamily.CoverFreeBounds

import Mathlib.Analysis.Complex.ExponentialBounds

/-!
# Generalized Cover-Free Family Lower Bounds

This module formalizes Section 2 of Lukas Michel and Alex Scott, *Lower bounds for graph
reconstruction with maximal independent set queries* (`arXiv:2404.03472v1`,
`main.tex`), establishing quantitative lower bounds on the minimal
$(w, r)$-cover-free ground-set length $t(n, w, r)$ (`Finset.coverFreeLength n w r`) for all
$w \ge 1$ under standard Lean axioms:

1. **Probabilistic reduction to $w = 1$**:
   `mul_coverFreeLength_one_le_coverFreeLength_succ` proves that for $w, r, s \ge 1$ with
   $w + r \le n$,
   $$\left(\frac{w + r}{w}\right)^w t(n - w - r, 1, s) \le t(n, w + 1, r + s).$$
2. **Direct probabilistic lower bound in the large-$r$ regime**:
   `min_le_coverFreeLength_of_add` proves that for $w, r, s \ge 1$ with $w + r \le n$,
   $$\min\left\{\frac{1}{2}\left(\frac{n}{w}\right)^w,\,
     \frac{s}{2}\left(\frac{w + r}{w}\right)^w\right\} \le t(n, w, r + s).$$
3. **Asymptotic lower bound for fixed $w \ge 1$**:
   `exists_const_le_coverFreeLength` (unified over $1 \le r < n$ using $\log \max\{r, 2\}$) and
   `exists_const_le_coverFreeLength_of_two_le` (over $2 \le r < n$ using $\log r$) combine the
   two regimes with Füredi's $(1, s)$-cover-free bound (`Finset.coverFreeLength_one_ge`) to prove
   $$t(n, w, r) = \Omega\left(\min\left\{n^w, \frac{r^{w + 1} \log n}{\log r}\right\}\right).$$
4. **Concrete finite witness**: `coverFreeLower_witness_fin_five` jointly instantiates all three
   main bounds at $n = 5$, $w = 2$, $r = 2$.

## Main declarations

- `mul_coverFreeLength_one_le_coverFreeLength_succ`
- `min_le_coverFreeLength_of_add`
- `exists_const_le_coverFreeLength`
- `exists_const_le_coverFreeLength_of_two_le`
- `coverFreeLower_witness_fin_five`

## Source correspondence

From `main.tex` (`arXiv:2404.03472v1`):

- Section 2 (`\label{lem:reducetnwrtotn1r}`, L280–313):
  `mul_coverFreeLength_one_le_coverFreeLength_succ`.
- Section 2 (`\label{lem:tnwrlowerbound}`, L317–344):
  `min_le_coverFreeLength_of_add`.
- Section 1 & Section 2 (`\label{thm:tnwr}`, L258–263, L348–357):
  `exists_const_le_coverFreeLength`, `exists_const_le_coverFreeLength_of_two_le`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2404_03472

open Finset

/-! ### 1. Binomial, Slice-Counting, and Exponential Helpers -/

section Helpers

private lemma card_sigma_powersetCard {β : Type*} [DecidableEq β] {n w r : ℕ}
    {ℱ : Finset β} (hℱcard : ℱ.card = n) :
    ((ℱ.powersetCard w).sigma (fun 𝒜 ↦ (ℱ \ 𝒜).powersetCard r)).card =
      n.choose w * (n - w).choose r := by
  rw [Finset.card_sigma]
  have hsum : ∑ 𝒜 ∈ ℱ.powersetCard w, ((ℱ \ 𝒜).powersetCard r).card =
      ∑ _𝒜 ∈ ℱ.powersetCard w, (n - w).choose r := Finset.sum_congr rfl fun 𝒜 h𝒜 ↦ by
    rw [Finset.mem_powersetCard] at h𝒜
    rw [Finset.card_powersetCard, Finset.card_sdiff_of_subset h𝒜.1, hℱcard, h𝒜.2]
  rw [hsum, Finset.sum_const, Finset.card_powersetCard, hℱcard, smul_eq_mul]

private lemma log_le_three_log_of_lt_two_mul_sq {n r : ℕ} (hr : 2 ≤ r) (hn_pos : 1 ≤ n)
    (hlt : n < 2 * r ^ 2) : Real.log n ≤ 3 * Real.log r := by
  have h1 : 2 * r ^ 2 ≤ r * r ^ 2 := Nat.mul_le_mul_right _ hr
  have h2 : r * r ^ 2 = r ^ 3 := by ring
  exact (Real.log_le_log (Nat.cast_pos.mpr hn_pos)
    (by exact_mod_cast (by omega : n ≤ r ^ 3) : (n : ℝ) ≤ (r : ℝ) ^ 3)).trans_eq
    (by rw [Real.log_pow]; norm_num)

private lemma choose_mul_factorial_real (a c : ℕ) :
    (a.choose c : ℝ) * (c.factorial : ℝ) = ∏ j ∈ Finset.range c, ((a - j : ℕ) : ℝ) := by
  have h1 := Nat.descFactorial_eq_factorial_mul_choose a c
  rw [Nat.descFactorial_eq_prod_range, mul_comm] at h1; exact_mod_cast h1.symm

private lemma choose_div_choose_le_div_pow {a b c : ℕ} (hab : a ≤ b) (hcb : c ≤ b) :
    (a.choose c : ℝ) / (b.choose c : ℝ) ≤ ((a : ℝ) / (b : ℝ)) ^ c := by
  by_cases hac : a < c
  · rw [Nat.choose_eq_zero_of_lt hac, Nat.cast_zero, zero_div]; positivity
  · have hca : c ≤ a := Nat.le_of_not_lt hac
    rcases Nat.eq_zero_or_pos c with rfl | hc
    · simp
    have hb_pos : 0 < b := lt_of_lt_of_le hc hcb
    have hc_fact : (c.factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero c)
    rw [← mul_div_mul_right (a.choose c : ℝ) (b.choose c : ℝ) hc_fact,
      choose_mul_factorial_real, choose_mul_factorial_real, ← Finset.prod_div_distrib,
      (by rw [Finset.prod_const, Finset.card_range] :
        ((a : ℝ) / (b : ℝ)) ^ c = ∏ _j ∈ Finset.range c, (a : ℝ) / (b : ℝ))]
    refine Finset.prod_le_prod₀ (fun _ _ ↦ by positivity) fun j hj ↦ ?_
    have hjc : j < c := Finset.mem_range.mp hj
    rw [div_le_div_iff₀ (Nat.cast_pos.mpr (by omega)) (Nat.cast_pos.mpr hb_pos),
      Nat.cast_sub (hjc.le.trans hca), Nat.cast_sub (hjc.le.trans hcb)]
    have : (a : ℝ) ≤ b := by exact_mod_cast hab
    have : (0 : ℝ) ≤ j := Nat.cast_nonneg j; nlinarith

private lemma div_pow_le_choose_div {n w : ℕ} (hw : 1 ≤ w) (hwn : w ≤ n) :
    ((n : ℝ) / (w : ℝ)) ^ w ≤ (n.choose w : ℝ) := by
  have hw_pos : (0 : ℝ) < w := Nat.cast_pos.mpr hw
  have hw_fact : (w.factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero w)
  have hw_desc : (w.factorial : ℝ) = ∏ j ∈ Finset.range w, ((w - j : ℕ) : ℝ) := by
    have h1 := Nat.descFactorial_self w; rw [Nat.descFactorial_eq_prod_range] at h1
    exact_mod_cast h1.symm
  rw [← mul_div_cancel_right₀ (n.choose w : ℝ) hw_fact, choose_mul_factorial_real, hw_desc,
    ← Finset.prod_div_distrib, (by rw [Finset.prod_const, Finset.card_range] :
      ((n : ℝ) / (w : ℝ)) ^ w = ∏ _j ∈ Finset.range w, (n : ℝ) / (w : ℝ))]
  refine Finset.prod_le_prod₀ (fun _ _ ↦ by positivity) fun j hj ↦ ?_
  have hjw : j < w := Finset.mem_range.mp hj
  rw [div_le_div_iff₀ hw_pos (Nat.cast_pos.mpr (by omega)),
    Nat.cast_sub hjw.le, Nat.cast_sub (hjw.le.trans hwn)]
  have : (w : ℝ) ≤ n := by exact_mod_cast hwn
  have : (0 : ℝ) ≤ j := Nat.cast_nonneg j; nlinarith

private lemma alpha_pow_mul_one_sub_pow_le {w r : ℕ} (hw : 1 ≤ w) (hr : 1 ≤ r) {α : ℝ}
    (hα0 : 0 ≤ α) (hα1 : α ≤ 1) :
    α ^ w * (1 - α) ^ r ≤ ((w : ℝ) / (w + r : ℝ)) ^ w * ((r : ℝ) / (w + r : ℝ)) ^ r := by
  have hw_pos : (0 : ℝ) < w := Nat.cast_pos.mpr hw
  have hr_pos : (0 : ℝ) < r := Nat.cast_pos.mpr hr
  have hwr_pos : (0 : ℝ) < (w : ℝ) + (r : ℝ) := by positivity
  let p : ℝ := (w : ℝ) / ((w : ℝ) + (r : ℝ)); let q : ℝ := (r : ℝ) / ((w : ℝ) + (r : ℝ))
  have hp_pos : 0 < p := div_pos hw_pos hwr_pos; have hq_pos : 0 < q := div_pos hr_pos hwr_pos
  have h1 : (α / p) ^ w ≤ Real.exp ((w : ℝ) * (α / p - 1)) :=
    (pow_le_pow_left₀ (by positivity) (by linarith [Real.add_one_le_exp (α / p - 1)]) w).trans_eq
      (Real.exp_nat_mul _ w).symm
  have h2 : ((1 - α) / q) ^ r ≤ Real.exp ((r : ℝ) * ((1 - α) / q - 1)) :=
    (pow_le_pow_left₀ (div_nonneg (by linarith) hq_pos.le)
      (by linarith [Real.add_one_le_exp ((1 - α) / q - 1)]) r).trans_eq
      (Real.exp_nat_mul _ r).symm
  have hsum_zero : (w : ℝ) * (α / p - 1) + (r : ℝ) * ((1 - α) / q - 1) = 0 := by
    simp only [p, q]; field_simp; ring
  have hprod_le_one : (α / p) ^ w * ((1 - α) / q) ^ r ≤ 1 :=
    (mul_le_mul h1 h2 (by positivity) (by positivity)).trans_eq
      (by rw [← Real.exp_add, hsum_zero, Real.exp_zero])
  have hid : α ^ w * (1 - α) ^ r = ((α / p) ^ w * ((1 - α) / q) ^ r) * (p ^ w * q ^ r) := by
    calc α ^ w * (1 - α) ^ r = ((α / p) * p) ^ w * (((1 - α) / q) * q) ^ r := by
          rw [div_mul_cancel₀ _ hp_pos.ne', div_mul_cancel₀ _ hq_pos.ne']
      _ = ((α / p) ^ w * ((1 - α) / q) ^ r) * (p ^ w * q ^ r) := by rw [mul_pow, mul_pow]; ring
  exact hid ▸ mul_le_of_le_one_left (by positivity) hprod_le_one

private lemma slice_hit_card_le {t n w r : ℕ} (hw : 1 ≤ w) (hr : 1 ≤ r) (hwr : w + r ≤ n)
    {ℱ : Finset (Finset (Fin t))} (hℱcard : ℱ.card = n) (x : Fin t) :
    let Ω := (ℱ.powersetCard w).sigma (fun 𝒜 ↦ (ℱ \ 𝒜).powersetCard r)
    ({p ∈ Ω | (∀ A ∈ p.1, x ∈ A) ∧ (∀ B ∈ p.2, x ∉ B)}.card : ℝ) ≤
      ((w : ℝ) / ((w : ℝ) + (r : ℝ))) ^ w * (Ω.card : ℝ) := by
  intro Ω
  have hΩ_card : Ω.card = n.choose w * (n - w).choose r := card_sigma_powersetCard hℱcard
  set k : ℕ := (ℱ.memSlice x).card
  have hk_le : k ≤ n := hℱcard ▸ card_memSlice_le ℱ x
  have hfilter_eq : {p ∈ Ω | (∀ A ∈ p.1, x ∈ A) ∧ (∀ B ∈ p.2, x ∉ B)} =
      ((ℱ.memSlice x).powersetCard w).sigma (fun _𝒜 ↦ (ℱ \ ℱ.memSlice x).powersetCard r) := by
    ext ⟨𝒜, ℬ⟩
    simp only [Ω, Finset.mem_filter, Finset.mem_sigma, Finset.mem_powersetCard, Finset.subset_iff,
      Finset.mem_sdiff, mem_memSlice]
    constructor
    · rintro ⟨⟨⟨h𝒜s, h𝒜c⟩, ⟨hℬs, hℬc⟩⟩, hxA, hxB⟩
      exact ⟨⟨fun A hA ↦ ⟨h𝒜s hA, hxA A hA⟩, h𝒜c⟩,
        ⟨fun B hB ↦ ⟨(hℬs hB).1, fun hBx ↦ hxB B hB hBx.2⟩, hℬc⟩⟩
    · rintro ⟨⟨h𝒜s, h𝒜c⟩, ⟨hℬs, hℬc⟩⟩
      exact ⟨⟨⟨fun A hA ↦ (h𝒜s hA).1, h𝒜c⟩,
        ⟨fun B hB ↦ ⟨(hℬs hB).1, fun hBA ↦ (hℬs hB).2 (h𝒜s hBA)⟩, hℬc⟩⟩,
        fun A hA ↦ (h𝒜s hA).2, fun B hB hxB ↦ (hℬs hB).2 ⟨(hℬs hB).1, hxB⟩⟩
  have hfilter_card : {p ∈ Ω | (∀ A ∈ p.1, x ∈ A) ∧ (∀ B ∈ p.2, x ∉ B)}.card =
      k.choose w * (n - k).choose r := by
    rw [hfilter_eq, Finset.card_sigma, Finset.sum_const, Finset.card_powersetCard,
      Finset.card_powersetCard, Finset.card_sdiff_of_subset (memSlice_subset ℱ x), hℱcard,
      smul_eq_mul]
  rw [hfilter_card, hΩ_card]; push_cast
  by_cases hkw : k < w
  · rw [Nat.choose_eq_zero_of_lt hkw, Nat.cast_zero, zero_mul]; positivity
  · have hwk : w ≤ k := Nat.le_of_not_lt hkw
    have hΩ_pos : (0 : ℝ) < (n.choose w : ℝ) * ((n - w).choose r : ℝ) := mul_pos
      (Nat.cast_pos.mpr (Nat.choose_pos (by omega)))
      (Nat.cast_pos.mpr (Nat.choose_pos (by omega)))
    rw [← div_le_iff₀ hΩ_pos]
    set α : ℝ := (k : ℝ) / (n : ℝ)
    have hnk_eq : ((n - k : ℕ) : ℝ) / ((n - w : ℕ) : ℝ) =
        ((n : ℝ) / ((n - w : ℕ) : ℝ)) * (1 - α) := by
      have : (0 : ℝ) < n := Nat.cast_pos.mpr (by omega)
      rw [Nat.cast_sub hk_le]; simp only [α]; field_simp
    have h4 := alpha_pow_mul_one_sub_pow_le hw hr (by positivity : 0 ≤ α)
      ((div_le_one (Nat.cast_pos.mpr (by omega))).mpr (by exact_mod_cast hk_le))
    have h5 : ((n : ℝ) / ((n - w : ℕ) : ℝ)) * ((r : ℝ) / ((w : ℝ) + (r : ℝ))) ≤ 1 := by
      rw [div_mul_div_comm, div_le_one (mul_pos (Nat.cast_pos.mpr (by omega)) (by positivity)),
        Nat.cast_sub (by omega : w ≤ n)]
      have : (w : ℝ) + (r : ℝ) ≤ n := by exact_mod_cast hwr
      have : (0 : ℝ) ≤ w := Nat.cast_nonneg w; nlinarith
    have h5_pow :
        ((n : ℝ) / ((n - w : ℕ) : ℝ)) ^ r * ((r : ℝ) / ((w : ℝ) + (r : ℝ))) ^ r ≤ 1 := by
      rw [← mul_pow ((n : ℝ) / ((n - w : ℕ) : ℝ)) ((r : ℝ) / ((w : ℝ) + (r : ℝ))) r]
      exact pow_le_one₀ (by positivity) h5
    calc ((k.choose w : ℝ) * ((n - k).choose r : ℝ)) /
          ((n.choose w : ℝ) * ((n - w).choose r : ℝ))
        = ((k.choose w : ℝ) / (n.choose w : ℝ)) *
            (((n - k).choose r : ℝ) / ((n - w).choose r : ℝ)) := by rw [div_mul_div_comm]
      _ ≤ α ^ w * (((n - k : ℕ) : ℝ) / ((n - w : ℕ) : ℝ)) ^ r :=
            mul_le_mul (choose_div_choose_le_div_pow hk_le (by omega))
              (choose_div_choose_le_div_pow (by omega) (by omega)) (by positivity) (by positivity)
      _ = ((n : ℝ) / ((n - w : ℕ) : ℝ)) ^ r * (α ^ w * (1 - α) ^ r) := by
            rw [hnk_eq, mul_pow]; ring
      _ ≤ ((n : ℝ) / ((n - w : ℕ) : ℝ)) ^ r *
            (((w : ℝ) / ((w : ℝ) + (r : ℝ))) ^ w * ((r : ℝ) / ((w : ℝ) + (r : ℝ))) ^ r) :=
            mul_le_mul_of_nonneg_left h4 (by positivity)
      _ = ((w : ℝ) / ((w : ℝ) + (r : ℝ))) ^ w *
            (((n : ℝ) / ((n - w : ℕ) : ℝ)) ^ r * ((r : ℝ) / ((w : ℝ) + (r : ℝ))) ^ r) := by ring
      _ ≤ ((w : ℝ) / ((w : ℝ) + (r : ℝ))) ^ w := mul_le_of_le_one_right (by positivity) h5_pow

private lemma sum_card_slice_hit_le {t n w r : ℕ} (hw : 1 ≤ w) (hr : 1 ≤ r) (hwr : w + r ≤ n)
    {ℱ : Finset (Finset (Fin t))} (hℱcard : ℱ.card = n) :
    let Ω := (ℱ.powersetCard w).sigma (fun 𝒜 ↦ (ℱ \ 𝒜).powersetCard r)
    (∑ p ∈ Ω, ((Finset.univ.filter fun x : Fin t ↦
        (∀ A ∈ p.1, x ∈ A) ∧ (∀ B ∈ p.2, x ∉ B)).card : ℝ)) ≤
      ((w : ℝ) / ((w : ℝ) + (r : ℝ))) ^ w * (t : ℝ) * (Ω.card : ℝ) := by
  classical
  intro Ω
  have hswap : (∑ p ∈ Ω, ((Finset.univ.filter fun x : Fin t ↦
        (∀ A ∈ p.1, x ∈ A) ∧ (∀ B ∈ p.2, x ∉ B)).card : ℝ)) =
      ∑ x : Fin t, ({p ∈ Ω | (∀ A ∈ p.1, x ∈ A) ∧ (∀ B ∈ p.2, x ∉ B)}.card : ℝ) := by
    have h1 : ∀ p ∈ Ω, ((Finset.univ.filter fun x : Fin t ↦
          (∀ A ∈ p.1, x ∈ A) ∧ (∀ B ∈ p.2, x ∉ B)).card : ℝ) =
        ∑ x : Fin t, if (∀ A ∈ p.1, x ∈ A) ∧ (∀ B ∈ p.2, x ∉ B) then (1 : ℝ) else 0 :=
      fun p _ ↦ by
        rw [Finset.card_filter, Nat.cast_sum]
        simp only [Nat.cast_ite, Nat.cast_one, Nat.cast_zero]
    rw [Finset.sum_congr rfl h1, Finset.sum_comm]
    refine Finset.sum_congr rfl fun x _ ↦ ?_
    rw [Finset.sum_ite, Finset.sum_const_zero, add_zero, Finset.sum_const, nsmul_eq_mul, mul_one]
  rw [hswap]
  exact (Finset.sum_le_sum fun x _ ↦ slice_hit_card_le hw hr hwr hℱcard x).trans_eq
    (by rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]; ring)

private lemma mul_pow_div_lt {w r : ℕ} {t y : ℝ} (hw : 1 ≤ w) (hr : 1 ≤ r)
    (hlt : t < y * (((w : ℝ) + (r : ℝ)) / (w : ℝ)) ^ w) :
    ((w : ℝ) / ((w : ℝ) + (r : ℝ))) ^ w * t < y := by
  have hmul :=
    mul_lt_mul_of_pos_left hlt (by positivity : 0 < ((w : ℝ) / ((w : ℝ) + (r : ℝ))) ^ w)
  have hdiv : ((w : ℝ) / ((w : ℝ) + (r : ℝ))) * (((w : ℝ) + (r : ℝ)) / (w : ℝ)) = 1 := by
    have : (0 : ℝ) < w := Nat.cast_pos.mpr hw
    have : (0 : ℝ) < (w : ℝ) + (r : ℝ) := by positivity
    field_simp
  have hid : ((w : ℝ) / ((w : ℝ) + (r : ℝ))) ^ w *
      (y * (((w : ℝ) + (r : ℝ)) / (w : ℝ)) ^ w) = y := by
    rw [mul_left_comm, ← mul_pow, hdiv, one_pow, mul_one]
  linarith

end Helpers

/-! ### 2. Reduction to $w = 1$ and Direct Probabilistic Lower Bound -/

section ReductionAndLargeRegime

/-- Inductive reduction from $(w + 1, r + s)$-cover-free families to $(1, s)$-cover-free families:
for `1 ≤ w`, `1 ≤ r`, `1 ≤ s`, and `w + r ≤ n`,
`(((w + r : ℝ) / w) ^ w) * (coverFreeLength (n - w - r) 1 s : ℝ) ≤
  coverFreeLength n (w + 1) (r + s)`. -/
theorem mul_coverFreeLength_one_le_coverFreeLength_succ {n w r s : ℕ}
    (hw : 1 ≤ w) (hr : 1 ≤ r) (hs : 1 ≤ s) (hwr : w + r ≤ n) :
    (((w + r : ℝ) / w) ^ w) * (coverFreeLength (n - w - r) 1 s : ℝ) ≤
      coverFreeLength n (w + 1) (r + s) := by
  classical
  set t := coverFreeLength n (w + 1) (r + s)
  obtain ⟨ℱ, hℱcard, hℱcf⟩ := exists_isGenCoverFree_card_eq_coverFreeLength n (w + 1) (r + s)
  change ℱ.card = n at hℱcard
  by_contra! hlt
  have ht_lt : ((w : ℝ) / ((w : ℝ) + (r : ℝ))) ^ w * (t : ℝ) <
      (coverFreeLength (n - w - r) 1 s : ℝ) :=
    mul_pow_div_lt hw hr (by linarith)
  let Ω := (ℱ.powersetCard w).sigma (fun 𝒜 ↦ (ℱ \ 𝒜).powersetCard r)
  have hΩ_pos : (0 : ℝ) < Ω.card := Nat.cast_pos.mpr (by
    rw [card_sigma_powersetCard hℱcard]
    exact Nat.mul_pos (Nat.choose_pos (by omega)) (Nat.choose_pos (by omega)))
  let X (p : Σ _ : Finset (Finset (Fin t)), Finset (Finset (Fin t))) : Finset (Fin t) :=
    Finset.univ.filter fun x : Fin t ↦ (∀ A ∈ p.1, x ∈ A) ∧ (∀ B ∈ p.2, x ∉ B)
  have hsum_X := (sum_card_slice_hit_le hw hr hwr hℱcard).trans_lt
    (mul_lt_mul_of_pos_right ht_lt hΩ_pos)
  have hex_good : ∃ p ∈ Ω, (X p).card < coverFreeLength (n - w - r) 1 s := by
    by_contra! hall
    have hge :
        (coverFreeLength (n - w - r) 1 s : ℝ) * (Ω.card : ℝ) ≤ ∑ p ∈ Ω, ((X p).card : ℝ) :=
      (by rw [Finset.sum_const, nsmul_eq_mul, mul_comm] :
        (coverFreeLength (n - w - r) 1 s : ℝ) * (Ω.card : ℝ) =
          ∑ _p ∈ Ω, (coverFreeLength (n - w - r) 1 s : ℝ)).trans_le
        (Finset.sum_le_sum fun p hp ↦ by exact_mod_cast hall p hp)
    linarith
  obtain ⟨⟨𝒜, ℬ⟩, hpΩ, hX_lt⟩ := hex_good
  rw [Finset.mem_sigma, Finset.mem_powersetCard, Finset.mem_powersetCard] at hpΩ
  rcases hpΩ with ⟨⟨h𝒜sub, h𝒜card⟩, ⟨hℬsub, hℬcard⟩⟩; dsimp only at h𝒜card hℬcard
  have hℬsub' : ℬ ⊆ ℱ := hℬsub.trans Finset.sdiff_subset
  have hdisjAB : Disjoint 𝒜 ℬ := Finset.disjoint_left.mpr fun B hBA hBB ↦
    (Finset.mem_sdiff.mp (hℬsub hBB)).2 hBA
  let ℱrem := ℱ \ (𝒜 ∪ ℬ)
  have hℱrem_card : ℱrem.card = n - w - r := by
    rw [Finset.card_sdiff_of_subset (Finset.union_subset h𝒜sub hℬsub'),
      Finset.card_union_of_disjoint hdisjAB, hℱcard, h𝒜card, hℬcard]; omega
  have hex_cover : ∃ F₀ ∈ ℱrem, ∃ 𝒞 ⊆ ℱrem.erase F₀,
      𝒞.card ≤ s ∧ F₀ ∩ X ⟨𝒜, ℬ⟩ ⊆ 𝒞.biUnion id := by
    by_cases hinj :
        Set.InjOn (fun F : Finset (Fin t) ↦ F ∩ X ⟨𝒜, ℬ⟩) (ℱrem : Set (Finset (Fin t)))
    · have hnot_cf : ¬ (ℱrem.image (fun F ↦ F ∩ X ⟨𝒜, ℬ⟩)).IsGenCoverFree 1 s := fun hcf ↦ by
        have hle := coverFreeLength_le_card_ground (by omega : 0 < 1) hcf fun G hG ↦ by
          obtain ⟨F, _, rfl⟩ := Finset.mem_image.mp hG; exact Finset.inter_subset_right
        rw [Finset.card_image_of_injOn hinj, hℱrem_card] at hle; omega
      rw [isGenCoverFree_def] at hnot_cf; push Not at hnot_cf
      obtain ⟨𝒜₀, h𝒜₀mem, h𝒜₀card, 𝒞', h𝒞'mem, h𝒞'card, hcov⟩ := hnot_cf
      obtain ⟨G₀, rfl⟩ := Finset.card_eq_one.mp h𝒜₀card
      obtain ⟨F₀, hF₀mem, rfl⟩ := Finset.mem_image.mp (h𝒜₀mem G₀ (Finset.mem_singleton_self _))
      let 𝒞 : Finset (Finset (Fin t)) := ℱrem.filter (fun F ↦ F ∩ X ⟨𝒜, ℬ⟩ ∈ 𝒞')
      have h𝒞_img : 𝒞.image (fun F ↦ F ∩ X ⟨𝒜, ℬ⟩) = 𝒞' := by
        ext T; simp only [𝒞, Finset.mem_image, Finset.mem_filter]
        exact ⟨fun ⟨_, ⟨_, hTC⟩, hEq⟩ ↦ hEq ▸ hTC, fun hT ↦ by
          obtain ⟨F, hF, rfl⟩ := Finset.mem_image.mp (h𝒞'mem T hT).1; exact ⟨F, ⟨hF, hT⟩, rfl⟩⟩
      have h𝒞_card : 𝒞.card = 𝒞'.card := by
        rw [← h𝒞_img, Finset.card_image_of_injOn
          (hinj.mono (Finset.coe_subset.mpr (Finset.filter_subset _ _)))]
      refine ⟨F₀, hF₀mem, 𝒞, fun C hC ↦ Finset.mem_erase.mpr
        ⟨fun hEq ↦ (h𝒞'mem (F₀ ∩ X ⟨𝒜, ℬ⟩) (hEq ▸ (Finset.mem_filter.mp hC).2)).2
          (Finset.mem_singleton_self _), (Finset.mem_filter.mp hC).1⟩, h𝒞_card ▸ h𝒞'card,
        fun x hx ↦ by
          obtain ⟨T, hT, hxT⟩ := hcov x fun A hA ↦ (Finset.mem_singleton.mp hA) ▸ hx
          obtain ⟨C, hC, rfl⟩ := Finset.mem_image.mp (h𝒞'mem T hT).1
          exact Finset.mem_biUnion.mpr
            ⟨C, Finset.mem_filter.mpr ⟨hC, hT⟩, (Finset.mem_inter.mp hxT).1⟩⟩
    · dsimp only [Set.InjOn] at hinj; push Not at hinj
      obtain ⟨F₁, hF₁, F₂, hF₂, hEq, hne⟩ := hinj; rw [Finset.mem_coe] at hF₁ hF₂
      refine ⟨F₁, hF₁, {F₂},
        Finset.singleton_subset_iff.mpr (Finset.mem_erase.mpr ⟨hne.symm, hF₂⟩),
        by simp [hs], fun x hx ↦ by rw [hEq, Finset.mem_inter] at hx; simp [hx.1]⟩
  obtain ⟨F₀, hF₀mem, 𝒞, h𝒞sub, h𝒞card, hF₀cov⟩ := hex_cover
  have hF₀notA : F₀ ∉ 𝒜 := fun h ↦ (Finset.mem_sdiff.mp hF₀mem).2 (Finset.mem_union_left _ h)
  have hF₀notB : F₀ ∉ ℬ := fun h ↦ (Finset.mem_sdiff.mp hF₀mem).2 (Finset.mem_union_right _ h)
  obtain ⟨x, hxA, hxB⟩ := (isGenCoverFree_def (w + 1) (r + s) ℱ).mp hℱcf (insert F₀ 𝒜)
    (fun A hA ↦ (Finset.mem_insert.mp hA).elim (fun h ↦ h ▸ (Finset.mem_sdiff.mp hF₀mem).1)
      fun h ↦ h𝒜sub h)
    (by rw [Finset.card_insert_of_notMem hF₀notA, h𝒜card]) (ℬ ∪ 𝒞)
    (fun B hB ↦ (Finset.mem_union.mp hB).elim
      (fun hB' ↦ ⟨hℬsub' hB', fun hm ↦
        (Finset.mem_insert.mp hm).elim (fun h ↦ hF₀notB (h ▸ hB'))
          fun hBA ↦ Finset.disjoint_left.mp hdisjAB hBA hB'⟩)
      (fun hC' ↦ have hCer := Finset.mem_erase.mp (h𝒞sub hC')
        ⟨(Finset.mem_sdiff.mp hCer.2).1, fun hm ↦ (Finset.mem_insert.mp hm).elim hCer.1
          fun hCA ↦ (Finset.mem_sdiff.mp hCer.2).2 (Finset.mem_union_left _ hCA)⟩))
    ((Finset.card_union_le ℬ 𝒞).trans (by omega))
  by_cases hxX : x ∈ X ⟨𝒜, ℬ⟩
  · obtain ⟨C, hC, hxC⟩ := Finset.mem_biUnion.mp
      (hF₀cov (Finset.mem_inter.mpr ⟨hxA F₀ (Finset.mem_insert_self _ _), hxX⟩))
    exact hxB C (Finset.mem_union_right _ hC) hxC
  · simp only [X, Finset.mem_filter, Finset.mem_univ, true_and, not_and, not_forall,
      not_not] at hxX
    obtain ⟨B, hB, hxB'⟩ := hxX fun A hA ↦ hxA A (Finset.mem_insert_of_mem hA)
    exact hxB B (Finset.mem_union_left _ hB) hxB'

/-- Direct probabilistic lower bound on $(w, r + s)$-cover-free ground-set length: for `1 ≤ w`,
`1 ≤ r`, `1 ≤ s`, and `w + r ≤ n`,
`min ((1 / 2) * (n / w) ^ w) ((s / 2) * ((w + r) / w) ^ w) ≤ coverFreeLength n w (r + s)`. -/
theorem min_le_coverFreeLength_of_add {n w r s : ℕ}
    (hw : 1 ≤ w) (hr : 1 ≤ r) (hs : 1 ≤ s) (hwr : w + r ≤ n) :
    min ((1 / 2 : ℝ) * ((n : ℝ) / w) ^ w) (((s : ℝ) / 2) * (((w + r : ℝ) / w) ^ w)) ≤
      coverFreeLength n w (r + s) := by
  classical
  set t := coverFreeLength n w (r + s)
  obtain ⟨ℱ, hℱcard, hℱcf⟩ := exists_isGenCoverFree_card_eq_coverFreeLength n w (r + s)
  change ℱ.card = n at hℱcard; by_contra! hlt; rcases lt_min_iff.mp hlt with ⟨ht1, ht2⟩
  let Ω := (ℱ.powersetCard w).sigma (fun 𝒜 ↦ (ℱ \ 𝒜).powersetCard r)
  have hΩ_card : Ω.card = n.choose w * (n - w).choose r := card_sigma_powersetCard hℱcard
  have hΩ_pos : (0 : ℝ) < Ω.card := Nat.cast_pos.mpr (by
    rw [hΩ_card]; exact Nat.mul_pos (Nat.choose_pos (by omega)) (Nat.choose_pos (by omega)))
  let X (p : Σ _ : Finset (Finset (Fin t)), Finset (Finset (Fin t))) : Finset (Fin t) :=
    Finset.univ.filter fun x : Fin t ↦ (∀ A ∈ p.1, x ∈ A) ∧ (∀ B ∈ p.2, x ∉ B)
  let Bad₁ := Ω.filter fun p ↦ s < (X p).card
  have hBad₁_lt : (Bad₁.card : ℝ) < (1 / 2 : ℝ) * (Ω.card : ℝ) := by
    have hmarkov : ((s : ℝ) + 1) * (Bad₁.card : ℝ) ≤ ∑ p ∈ Ω, ((X p).card : ℝ) :=
      (by rw [Finset.sum_const, nsmul_eq_mul, mul_comm] :
        ((s : ℝ) + 1) * (Bad₁.card : ℝ) = ∑ _p ∈ Bad₁, ((s : ℝ) + 1)).trans_le
        ((Finset.sum_le_sum fun p hp ↦ by
          exact_mod_cast
            (by have := (Finset.mem_filter.mp hp).2; omega : s + 1 ≤ (X p).card)).trans
          (Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _) fun _ _ _ ↦
            Nat.cast_nonneg _))
    have h1 := hmarkov.trans_lt ((sum_card_slice_hit_le hw hr hwr hℱcard).trans_lt
      (mul_lt_mul_of_pos_right (mul_pow_div_lt (y := (s : ℝ) / 2) hw hr (by linarith)) hΩ_pos))
    have hs_pos : (0 : ℝ) < s := Nat.cast_pos.mpr hs
    have : (s : ℝ) * (Bad₁.card : ℝ) ≤ ((s : ℝ) + 1) * (Bad₁.card : ℝ) := by
      nlinarith [Nat.cast_nonneg (α := ℝ) Bad₁.card]
    nlinarith
  let Bad₂ := Ω.filter fun p ↦ ∃ x : Fin t, ℱ.memSlice x = p.1
  have hBad₂_lt : (Bad₂.card : ℝ) < (1 / 2 : ℝ) * (Ω.card : ℝ) := by
    have hsub :
        Bad₂ ⊆ Finset.univ.biUnion fun x : Fin t ↦ Ω.filter fun p ↦ ℱ.memSlice x = p.1 :=
      fun p hp ↦ by
        obtain ⟨hpΩ, ⟨x, hx⟩⟩ := Finset.mem_filter.mp hp
        exact Finset.mem_biUnion.mpr ⟨x, Finset.mem_univ _, Finset.mem_filter.mpr ⟨hpΩ, hx⟩⟩
    have hslice_le :
        ∀ x : Fin t, (Ω.filter fun p ↦ ℱ.memSlice x = p.1).card ≤ (n - w).choose r :=
      fun x ↦ by
        by_cases hxcard : (ℱ.memSlice x).card = w
        · have hle : (Ω.filter fun p ↦ ℱ.memSlice x = p.1) ⊆
              ((ℱ \ ℱ.memSlice x).powersetCard r).image (fun ℬ ↦ ⟨ℱ.memSlice x, ℬ⟩) := by
            intro ⟨𝒜, ℬ⟩ hp
            rw [Finset.mem_filter, Finset.mem_sigma, Finset.mem_powersetCard,
              Finset.mem_powersetCard] at hp
            dsimp only at hp; rcases hp with ⟨⟨_, hℬ⟩, hEq⟩; subst hEq
            exact Finset.mem_image.mpr ⟨ℬ, Finset.mem_powersetCard.mpr hℬ, rfl⟩
          exact (Finset.card_le_card hle).trans (Finset.card_image_le.trans (by
            rw [Finset.card_powersetCard, Finset.card_sdiff_of_subset (memSlice_subset ℱ x),
              hℱcard, hxcard]))
        · have hempty : Ω.filter (fun p ↦ ℱ.memSlice x = p.1) = ∅ :=
            Finset.filter_eq_empty_iff.mpr fun p hp hEq ↦ by
              rw [Finset.mem_sigma, Finset.mem_powersetCard] at hp; exact hxcard (hEq ▸ hp.1.2)
          simp [hempty]
    have hsum_le : (Bad₂.card : ℝ) ≤ (t : ℝ) * ((n - w).choose r : ℝ) :=
      ((by exact_mod_cast (Finset.card_le_card hsub).trans Finset.card_biUnion_le :
          (Bad₂.card : ℝ) ≤
            ∑ x : Fin t, ((Ω.filter fun p ↦ ℱ.memSlice x = p.1).card : ℝ))).trans
        ((Finset.sum_le_sum fun x _ ↦ (Nat.cast_le.mpr (hslice_le x) :
            ((Ω.filter fun p ↦ ℱ.memSlice x = p.1).card : ℝ) ≤
              ((n - w).choose r : ℝ))).trans_eq
          (by rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]))
    have ht1' : (t : ℝ) < (1 / 2 : ℝ) * (n.choose w : ℝ) := lt_of_lt_of_le ht1
      (mul_le_mul_of_nonneg_left (div_pow_le_choose_div hw (by omega)) (by norm_num))
    calc (Bad₂.card : ℝ) ≤ (t : ℝ) * ((n - w).choose r : ℝ) := hsum_le
      _ < ((1 / 2 : ℝ) * (n.choose w : ℝ)) * ((n - w).choose r : ℝ) :=
            mul_lt_mul_of_pos_right ht1' (Nat.cast_pos.mpr (Nat.choose_pos (by omega)))
      _ = (1 / 2 : ℝ) * (Ω.card : ℝ) := by rw [hΩ_card]; push_cast; ring
  have hunion_lt : (Bad₁ ∪ Bad₂).card < Ω.card := by
    have h1 : ((Bad₁ ∪ Bad₂).card : ℝ) ≤ (Bad₁.card : ℝ) + (Bad₂.card : ℝ) := by
      exact_mod_cast Finset.card_union_le Bad₁ Bad₂
    exact_mod_cast (by linarith : ((Bad₁ ∪ Bad₂).card : ℝ) < (Ω.card : ℝ))
  obtain ⟨⟨𝒜, ℬ⟩, hpΩ, hpNot⟩ := Finset.exists_mem_notMem_of_card_lt_card hunion_lt
  simp only [Finset.mem_union, not_or] at hpNot
  have hX_le : (X ⟨𝒜, ℬ⟩).card ≤ s := by_contra fun hgt ↦
    hpNot.1 (Finset.mem_filter.mpr ⟨hpΩ, Nat.lt_of_not_le hgt⟩)
  have hnot_slice : ∀ x ∈ X ⟨𝒜, ℬ⟩, ∃ C ∈ ℱ \ 𝒜, x ∈ C := fun x hx ↦ by
    have hne : ℱ.memSlice x ≠ 𝒜 := fun hEq ↦ hpNot.2 (Finset.mem_filter.mpr ⟨hpΩ, x, hEq⟩)
    have hsub : 𝒜 ⊆ ℱ.memSlice x := fun A hA ↦ mem_memSlice.mpr
      ⟨(Finset.mem_powersetCard.mp (Finset.mem_sigma.mp hpΩ).1).1 hA,
        (Finset.mem_filter.mp hx).2.1 A hA⟩
    obtain ⟨C, hCx, hCA⟩ := Finset.exists_of_ssubset
      (Finset.ssubset_iff_subset_ne.mpr ⟨hsub, hne.symm⟩)
    exact ⟨C, Finset.mem_sdiff.mpr ⟨(mem_memSlice.mp hCx).1, hCA⟩, (mem_memSlice.mp hCx).2⟩
  choose C hCmem hCin using hnot_slice
  let 𝒞 := (X ⟨𝒜, ℬ⟩).attach.image fun x ↦ C x.1 x.2
  rw [Finset.mem_sigma, Finset.mem_powersetCard, Finset.mem_powersetCard] at hpΩ
  have h𝒜c : 𝒜.card = w := hpΩ.1.2; have hℬc : ℬ.card = r := hpΩ.2.2
  have h𝒞c : 𝒞.card ≤ s := (Finset.card_image_le (s := (X ⟨𝒜, ℬ⟩).attach)
    (f := fun x ↦ C x.1 x.2)).trans (by simpa [Finset.card_attach] using hX_le)
  obtain ⟨x, hxA, hxB⟩ := (isGenCoverFree_def w (r + s) ℱ).mp hℱcf 𝒜
    (fun A hA ↦ hpΩ.1.1 hA) h𝒜c (ℬ ∪ 𝒞)
    (fun B hB ↦ (Finset.mem_union.mp hB).elim (fun hB' ↦ Finset.mem_sdiff.mp (hpΩ.2.1 hB'))
      fun hC' ↦ by obtain ⟨⟨y, hy⟩, _, rfl⟩ := Finset.mem_image.mp hC'
                   exact Finset.mem_sdiff.mp (hCmem y hy))
    ((Finset.card_union_le ℬ 𝒞).trans (by omega))
  by_cases hxX : x ∈ X ⟨𝒜, ℬ⟩
  · exact hxB (C x hxX) (Finset.mem_union_right _
      (Finset.mem_image.mpr ⟨⟨x, hxX⟩, Finset.mem_attach _ _, rfl⟩)) (hCin x hxX)
  · simp only [X, Finset.mem_filter, Finset.mem_univ, true_and, not_and, not_forall,
      not_not] at hxX
    obtain ⟨B, hB, hxB'⟩ := hxX hxA; exact hxB B (Finset.mem_union_left _ hB) hxB'

end ReductionAndLargeRegime

/-! ### 3. Unified Asymptotic Lower Bound for Fixed $w \ge 1$ -/

section AsymptoticLowerBounds

private lemma sq_mul_log_div_log_le_two_mul {r : ℕ} {x : ℝ} (hr : 2 ≤ r)
    (hx : 2 * (r : ℝ) ^ 2 ≤ x) :
    (r : ℝ) ^ 2 * Real.log x / Real.log r ≤ 2 * x := by
  have hr2_pos : (0 : ℝ) < (r : ℝ) ^ 2 := sq_pos_of_pos (Nat.cast_pos.mpr (by omega))
  set u : ℝ := x / (r : ℝ) ^ 2
  have hu2 : 2 ≤ u := (le_div_iff₀ hr2_pos).mpr hx
  have hu_pos : 0 < u := by linarith
  have hlog_eq : Real.log x = Real.log u + 2 * Real.log r := by
    rw [show x = u * (r : ℝ) ^ 2 by simp [u]; field_simp,
      Real.log_mul hu_pos.ne' hr2_pos.ne', Real.log_pow]; norm_num
  have hlogr_gt : 1 / 2 < Real.log r := (by linarith [Real.log_two_gt_d9] :
    (1 / 2 : ℝ) < Real.log 2).trans_le (Real.log_le_log (by norm_num) (by exact_mod_cast hr))
  have hdiv_le : Real.log u / Real.log r ≤ 2 * u - 2 :=
    (div_le_div_of_nonneg_left (Real.log_nonneg (by linarith)) (by norm_num) hlogr_gt.le).trans
      (by linarith [Real.log_le_sub_one_of_pos hu_pos])
  have hlog_div : Real.log x / Real.log r ≤ 2 * u := by
    rw [hlog_eq, add_div, mul_div_cancel_right₀ _ (by linarith : 0 < Real.log r).ne']; linarith
  exact (show (r : ℝ) ^ 2 * Real.log x / Real.log r = (r : ℝ) ^ 2 * (Real.log x / Real.log r) by
    ring).symm ▸ (mul_le_mul_of_nonneg_left hlog_div hr2_pos.le).trans_eq
    (by simp only [u]; field_simp)

private lemma coverFreeLength_small_sq_regime {w n r : ℕ} (hw : 2 ≤ w) (hr2 : 2 ≤ r)
    (hrn : r < n) (hn_ge : 8 * w ^ 2 ≤ n) (hreg : n < 2 * r ^ 2) :
    (1 / (486 * (8 * (w : ℝ) ^ 2) ^ w)) *
        min ((n : ℝ) ^ w) ((r : ℝ) ^ (w + 1) * Real.log n / Real.log r) ≤
      coverFreeLength n w r := by
  set c : ℝ := 1 / (486 * (8 * (w : ℝ) ^ 2) ^ w)
  have hw_pos : (0 : ℝ) < w := Nat.cast_pos.mpr (by omega)
  have hw2r : (2 : ℝ) ≤ w := by exact_mod_cast hw
  have h8w2_pos : 0 ≤ (8 * (w : ℝ) ^ 2) ^ w := by positivity
  have hr_pos : (0 : ℝ) < r := Nat.cast_pos.mpr (by omega)
  have hlogr : 0 < Real.log r := Real.log_pos (by exact_mod_cast hr2)
  have h2wr : 2 * w ≤ r := by
    by_contra! hlt
    have : r ^ 2 < 4 * w ^ 2 := by nlinarith
    omega
  let r₁ : ℕ := (r + 1) / 2; let s₁ : ℕ := r / 2
  have hmin := min_le_coverFreeLength_of_add (n := n) (w := w) (r := r₁) (s := s₁)
    (by omega) (by omega) (by omega) (by omega)
  rw [show r₁ + s₁ = r by omega] at hmin
  have hlog_le := log_le_three_log_of_lt_two_mul_sq hr2 (by omega) hreg
  have hc_le1 : c ≤ 1 / (2 * (w : ℝ) ^ w) := div_le_div_of_nonneg_left zero_le_one (by positivity)
    (by have : (w : ℝ) ^ w ≤ (8 * (w : ℝ) ^ 2) ^ w := pow_le_pow_left₀ hw_pos.le (by nlinarith) w
        linarith)
  have hc_le2 : c ≤ 1 / (18 * (2 * (w : ℝ)) ^ w) :=
    div_le_div_of_nonneg_left zero_le_one (by positivity)
      (by have : (2 * (w : ℝ)) ^ w ≤ (8 * (w : ℝ) ^ 2) ^ w :=
            pow_le_pow_left₀ (by positivity) (by nlinarith) w
          linarith)
  have hb1 : c * min ((n : ℝ) ^ w) ((r : ℝ) ^ (w + 1) * Real.log n / Real.log r) ≤
      (1 / 2 : ℝ) * ((n : ℝ) / w) ^ w :=
    (mul_le_mul hc_le1 (min_le_left _ _) (by positivity) (by positivity)).trans_eq
      (by rw [div_pow]; ring)
  have hs₁_ge : (r : ℝ) / 3 ≤ s₁ := by
    have : (r : ℝ) ≤ 3 * (s₁ : ℝ) := by exact_mod_cast (by omega : r ≤ 3 * s₁)
    linarith
  have hpow_ge : ((r : ℝ) / (2 * (w : ℝ))) ^ w ≤ (((w + r₁ : ℝ) / w) ^ w) := by
    refine pow_le_pow_left₀ (by positivity) ?_ w
    rw [div_le_div_iff₀ (by positivity) hw_pos]
    have : (r : ℝ) ≤ 2 * ((w : ℝ) + (r₁ : ℝ)) := by exact_mod_cast (by omega : r ≤ 2 * (w + r₁))
    nlinarith
  have hb2 : c * min ((n : ℝ) ^ w) ((r : ℝ) ^ (w + 1) * Real.log n / Real.log r) ≤
      ((s₁ : ℝ) / 2) * (((w + r₁ : ℝ) / w) ^ w) := calc
    c * min ((n : ℝ) ^ w) ((r : ℝ) ^ (w + 1) * Real.log n / Real.log r)
        ≤ (1 / (18 * (2 * (w : ℝ)) ^ w)) * ((r : ℝ) ^ (w + 1) * Real.log n / Real.log r) :=
          mul_le_mul hc_le2 (min_le_right _ _) (by positivity) (by positivity)
    _ ≤ (1 / (18 * (2 * (w : ℝ)) ^ w)) * (3 * (r : ℝ) ^ (w + 1)) := mul_le_mul_of_nonneg_left
          ((div_le_iff₀ hlogr).mpr ((mul_le_mul_of_nonneg_left hlog_le (by positivity)).trans_eq
            (by ring))) (by positivity)
    _ = ((r : ℝ) / 6) * ((r : ℝ) / (2 * (w : ℝ))) ^ w := by rw [div_pow, pow_succ']; ring
    _ ≤ ((s₁ : ℝ) / 2) * (((w + r₁ : ℝ) / w) ^ w) :=
          mul_le_mul (by linarith) hpow_ge (by positivity) (by positivity)
  exact (le_min hb1 hb2).trans hmin

private lemma coverFreeLength_large_sq_regime {w n r : ℕ} (hw : 2 ≤ w) (hr2 : 2 ≤ r)
    (hn_ge : 8 * w ^ 2 ≤ n) (hn_sq : 2 * r ^ 2 ≤ n) :
    (1 / (486 * (8 * (w : ℝ) ^ 2) ^ w)) *
        min ((n : ℝ) ^ w) ((r : ℝ) ^ (w + 1) * Real.log n / Real.log r) ≤
      coverFreeLength n w r := by
  set c : ℝ := 1 / (486 * (8 * (w : ℝ) ^ 2) ^ w)
  have hw_pos : (0 : ℝ) < w := Nat.cast_pos.mpr (by omega)
  have hw2r : (2 : ℝ) ≤ w := by exact_mod_cast hw
  have hr_pos : (0 : ℝ) < r := Nat.cast_pos.mpr (by omega)
  set w' : ℕ := w - 1; let r₁ : ℕ := (r + 1) / 2; let s₁ : ℕ := r / 2
  have hw'1 : 1 ≤ w' := by omega
  have hw'succ : w' + 1 = w := by omega
  have h2r_sq : 2 * r ≤ r ^ 2 := by nlinarith
  have h4r_le_n : 4 * r ≤ n := by omega
  have h8w_le_n : 8 * w ≤ n := by nlinarith
  have hw'r₁_le : w' + r₁ ≤ n / 2 := by omega
  have hred := mul_coverFreeLength_one_le_coverFreeLength_succ (n := n) (w := w')
    (r := r₁) (s := s₁) hw'1 (by omega) (by omega) (by omega)
  rw [hw'succ, show r₁ + s₁ = r by omega] at hred
  have hfuredi :=
    PaperLib.Finset.coverFreeLength_one_ge (n := n - w' - r₁) (r := s₁) (by omega) (by omega)
  have hn8 : 8 ≤ n := by nlinarith
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr (by omega)
  have hrem_ge_half : (n : ℝ) / 2 ≤ ((n - w' - r₁ : ℕ) : ℝ) := by
    have : (n : ℝ) ≤ 2 * ((n - w' - r₁ : ℕ) : ℝ) := by
      exact_mod_cast (by omega : n ≤ 2 * (n - w' - r₁))
    linarith
  have hbranch_a : (1 / 4 : ℝ) * ((r : ℝ) ^ 2 * Real.log n / Real.log r) ≤
      ((n - w' - r₁ : ℕ) : ℝ) := by
    linarith [sq_mul_log_div_log_le_two_mul hr2 (by exact_mod_cast hn_sq : 2 * (r : ℝ) ^ 2 ≤ n)]
  have hbranch_b : (1 / 18 : ℝ) * ((r : ℝ) ^ 2 * Real.log n / Real.log r) ≤
      (s₁ : ℝ) ^ 2 * Real.log ((n - w' - r₁ : ℕ) : ℝ) / Real.log (max (s₁ : ℝ) 2) := by
    have hs₁_sq : (r : ℝ) ^ 2 / 9 ≤ (s₁ : ℝ) ^ 2 := by
      have : (r : ℝ) ≤ 3 * (s₁ : ℝ) := by exact_mod_cast (by omega : r ≤ 3 * s₁)
      nlinarith
    have hlog_ge : (1 / 2 : ℝ) * Real.log n ≤ Real.log ((n - w' - r₁ : ℕ) : ℝ) := by
      have hpow : (n : ℝ) ≤ ((n : ℝ) / 2) ^ 2 := by
        have : (8 : ℝ) ≤ n := by exact_mod_cast hn8
        nlinarith
      have h1 : Real.log n ≤ 2 * Real.log ((n : ℝ) / 2) :=
        (Real.log_le_log hn_pos hpow).trans_eq (by rw [Real.log_pow]; norm_num)
      linarith [Real.log_le_log (by positivity) hrem_ge_half]
    have hmax_s₁ : Real.log (max (s₁ : ℝ) 2) ≤ Real.log r := Real.log_le_log (by positivity)
      (max_le (by exact_mod_cast (by omega : s₁ ≤ r)) (by exact_mod_cast hr2))
    have hlog_max_pos : 0 < Real.log (max (s₁ : ℝ) 2) :=
      Real.log_pos (lt_of_lt_of_le (by norm_num) (le_max_right _ _))
    have hnum : (1 / 18 : ℝ) * (r : ℝ) ^ 2 * Real.log n ≤
        (s₁ : ℝ) ^ 2 * Real.log ((n - w' - r₁ : ℕ) : ℝ) :=
      (by ring : (1 / 18 : ℝ) * (r : ℝ) ^ 2 * Real.log n =
        ((r : ℝ) ^ 2 / 9) * ((1 / 2 : ℝ) * Real.log n)).symm ▸
        mul_le_mul hs₁_sq hlog_ge (by positivity) (by positivity)
    calc (1 / 18 : ℝ) * ((r : ℝ) ^ 2 * Real.log n / Real.log r)
        = ((1 / 18 : ℝ) * (r : ℝ) ^ 2 * Real.log n) / Real.log r := by ring
      _ ≤ ((1 / 18 : ℝ) * (r : ℝ) ^ 2 * Real.log n) / Real.log (max (s₁ : ℝ) 2) :=
            div_le_div_of_nonneg_left (by positivity) hlog_max_pos hmax_s₁
      _ ≤ (s₁ : ℝ) ^ 2 * Real.log ((n - w' - r₁ : ℕ) : ℝ) / Real.log (max (s₁ : ℝ) 2) :=
            div_le_div_of_nonneg_right hnum hlog_max_pos.le
  have hmin_s₁ : (1 / 18 : ℝ) * ((r : ℝ) ^ 2 * Real.log n / Real.log r) ≤
      min ((n - w' - r₁ : ℕ) : ℝ)
        ((s₁ : ℝ) ^ 2 * Real.log ((n - w' - r₁ : ℕ) : ℝ) / Real.log (max (s₁ : ℝ) 2)) :=
    le_min (by linarith [show (0 : ℝ) ≤ (r : ℝ) ^ 2 * Real.log n / Real.log r by positivity])
      hbranch_b
  have hfac1 : (r : ℝ) ^ w' / (2 * (w : ℝ)) ^ w' ≤ (((w' : ℝ) + (r₁ : ℝ)) / w') ^ w' := by
    rw [← div_pow]; refine pow_le_pow_left₀ (by positivity) ?_ w'
    have hw'r : (w' : ℝ) ≤ w := by exact_mod_cast (Nat.sub_le w 1)
    have hr₁_ge : (r : ℝ) / 2 ≤ r₁ := by
      have : (r : ℝ) ≤ 2 * (r₁ : ℝ) := by exact_mod_cast (by omega : r ≤ 2 * r₁)
      linarith
    rw [div_le_div_iff₀ (by positivity) (Nat.cast_pos.mpr hw'1)]; nlinarith
  have hc_le3 : c ≤ 1 / (486 * (2 * (w : ℝ)) ^ w') := div_le_div_of_nonneg_left zero_le_one
    (by positivity) (by
      have h1 : (2 * (w : ℝ)) ^ w' ≤ (8 * (w : ℝ) ^ 2) ^ w' :=
        pow_le_pow_left₀ (by positivity) (by nlinarith) w'
      have h2 : (8 * (w : ℝ) ^ 2) ^ w' ≤ (8 * (w : ℝ) ^ 2) ^ w :=
        pow_le_pow_right₀ (by nlinarith) (Nat.sub_le w 1)
      have : 0 ≤ (8 * (w : ℝ) ^ 2) ^ w := by positivity
      linarith)
  calc c * min ((n : ℝ) ^ w) ((r : ℝ) ^ (w + 1) * Real.log n / Real.log r)
      ≤ (1 / (486 * (2 * (w : ℝ)) ^ w')) * ((r : ℝ) ^ (w + 1) * Real.log n / Real.log r) :=
          mul_le_mul hc_le3 (min_le_right _ _) (by positivity) (by positivity)
    _ = ((r : ℝ) ^ w' / (2 * (w : ℝ)) ^ w') *
          ((1 / 27 : ℝ) * ((1 / 18 : ℝ) * ((r : ℝ) ^ 2 * Real.log n / Real.log r))) := by
          rw [show (r : ℝ) ^ (w + 1) = (r : ℝ) ^ w' * (r : ℝ) ^ 2 by
            rw [← pow_add]; congr 1; omega]
          ring
    _ ≤ (((w' : ℝ) + (r₁ : ℝ)) / w') ^ w' * (coverFreeLength (n - w' - r₁) 1 s₁ : ℝ) :=
          mul_le_mul hfac1 ((mul_le_mul_of_nonneg_left hmin_s₁ (by norm_num)).trans hfuredi)
            (by positivity) (by positivity)
    _ ≤ coverFreeLength n w r := hred

/-- Unified generalized cover-free lower bound for all `1 ≤ r < n`: for every fixed `w ≥ 1`,
there exists a constant `c > 0` such that
`c * min (n ^ w) (r ^ (w + 1) * Real.log n / Real.log (max r 2)) ≤ coverFreeLength n w r`
for all `1 ≤ r < n`. -/
theorem exists_const_le_coverFreeLength {w : ℕ} (hw : 1 ≤ w) :
    ∃ c : ℝ, 0 < c ∧ ∀ n r : ℕ, 1 ≤ r → r < n →
      c * min ((n : ℝ) ^ w) ((r : ℝ) ^ (w + 1) * Real.log n / Real.log (max (r : ℝ) 2)) ≤
        coverFreeLength n w r := by
  rcases Nat.eq_or_lt_of_le hw with rfl | hw2
  · exact ⟨1 / 27, by norm_num, fun n r hr hrn ↦ by
      simpa only [pow_one, show 1 + 1 = 2 by rfl] using
        PaperLib.Finset.coverFreeLength_one_ge hr hrn⟩
  · refine ⟨1 / (486 * (8 * (w : ℝ) ^ 2) ^ w), by positivity, fun n r hr hrn ↦ ?_⟩
    set c : ℝ := 1 / (486 * (8 * (w : ℝ) ^ 2) ^ w)
    have hw2r : (2 : ℝ) ≤ w := by exact_mod_cast hw2
    have h8w2 : 1 ≤ (8 * (w : ℝ) ^ 2) ^ w := one_le_pow₀ (by nlinarith)
    by_cases hn_small : n < 8 * w ^ 2
    · have hnr : (n : ℝ) ≤ 8 * (w : ℝ) ^ 2 := by exact_mod_cast hn_small.le
      have hmin_le := (min_le_left ((n : ℝ) ^ w)
        ((r : ℝ) ^ (w + 1) * Real.log n / Real.log (max (r : ℝ) 2))).trans
        (pow_le_pow_left₀ (Nat.cast_nonneg n) hnr w)
      have hc_le : c * (8 * (w : ℝ) ^ 2) ^ w ≤ 1 := by
        simp only [c, one_div]; rw [inv_mul_le_one₀ (by positivity)]; linarith
      exact (mul_le_mul_of_nonneg_left hmin_le (by positivity)).trans
        (hc_le.trans (by exact_mod_cast one_le_coverFreeLength (by omega : 2 ≤ n) w r))
    · have hn_ge : 8 * w ^ 2 ≤ n := Nat.le_of_not_lt hn_small
      rcases Nat.eq_or_lt_of_le hr with rfl | hr2
      · rw [show max ((1 : ℕ) : ℝ) 2 = 2 by norm_num]
        have hc_le1 : c ≤ 1 := by simp only [c]; rw [div_le_one (by positivity)]; linarith
        have hlog_nn : 0 ≤ Real.log n / Real.log 2 :=
          div_nonneg (Real.log_nonneg (by exact_mod_cast (by omega : 1 ≤ n)))
            (Real.log_pos one_lt_two).le
        calc c * min ((n : ℝ) ^ w) (((1 : ℕ) : ℝ) ^ (w + 1) * Real.log n / Real.log 2)
            ≤ 1 * (Real.log n / Real.log 2) := by
              refine mul_le_mul hc_le1 ?_ (by positivity) zero_le_one; simp
          _ = Real.log n / Real.log 2 := one_mul _
          _ ≤ coverFreeLength n 1 1 := PaperLib.Finset.coverFreeLength_one_one_ge (by omega)
          _ ≤ coverFreeLength n w 1 := by
                exact_mod_cast coverFreeLength_mono_mid hw (by nlinarith)
      · rw [max_eq_left (by exact_mod_cast hr2)]
        by_cases hreg : n < 2 * r ^ 2
        · exact coverFreeLength_small_sq_regime hw2 hr2 hrn hn_ge hreg
        · exact coverFreeLength_large_sq_regime hw2 hr2 hn_ge (Nat.le_of_not_lt hreg)

/-- Generalized cover-free lower bound in the `2 ≤ r` regime with `Real.log r` in the
denominator: for every fixed `w ≥ 1`, there exists `c > 0` such that
`c * min (n ^ w) (r ^ (w + 1) * Real.log n / Real.log r) ≤ coverFreeLength n w r`
for all `2 ≤ r < n`. -/
theorem exists_const_le_coverFreeLength_of_two_le {w : ℕ} (hw : 1 ≤ w) :
    ∃ c : ℝ, 0 < c ∧ ∀ n r : ℕ, 2 ≤ r → r < n →
      c * min ((n : ℝ) ^ w) ((r : ℝ) ^ (w + 1) * Real.log n / Real.log r) ≤
        coverFreeLength n w r := by
  obtain ⟨c, hc, hmain⟩ := exists_const_le_coverFreeLength hw
  refine ⟨c, hc, fun n r hr hrn ↦ ?_⟩
  have hres := hmain n r (by omega) hrn
  rwa [max_eq_left (by exact_mod_cast hr : (2 : ℝ) ≤ (r : ℝ))] at hres

end AsymptoticLowerBounds

/-! ### 4. Concrete Finite Witness -/

section Witness

/-- Concrete witness at `n = 5` verifying the inductive reduction
`2 * coverFreeLength 3 1 1 ≤ coverFreeLength 5 2 2`, instantiating
`min_le_coverFreeLength_of_add` at `(n = 5, w = 2, r = 1, s = 1)`, and instantiating
`exists_const_le_coverFreeLength_of_two_le` at `(w = 2, n = 5, r = 2)`. -/
theorem coverFreeLower_witness_fin_five :
    ((2 : ℝ) * (coverFreeLength 3 1 1 : ℝ) ≤ (coverFreeLength 5 2 2 : ℝ)) ∧
      (min ((1 / 2 : ℝ) * ((5 : ℝ) / 2) ^ 2) (((1 : ℝ) / 2) * (((2 + 1 : ℝ) / 2) ^ 2)) ≤
        (coverFreeLength 5 2 2 : ℝ)) ∧
      (∃ c : ℝ, 0 < c ∧
        c * min ((5 : ℝ) ^ 2) ((2 : ℝ) ^ 3 * Real.log 5 / Real.log 2) ≤
          (coverFreeLength 5 2 2 : ℝ)) := by
  refine ⟨?_, ?_, ?_⟩
  · have h := mul_coverFreeLength_one_le_coverFreeLength_succ (n := 5) (w := 1) (r := 1) (s := 1)
      le_rfl le_rfl le_rfl (by decide)
    norm_num at h
    exact h
  · simpa using min_le_coverFreeLength_of_add (n := 5) (w := 2) (r := 1) (s := 1)
      (by decide) le_rfl le_rfl (by decide)
  · obtain ⟨c, hc, h⟩ := exists_const_le_coverFreeLength_of_two_le (w := 2) (by decide)
    exact ⟨c, hc, by simpa using h 5 2 le_rfl (by decide)⟩

end Witness

end Papers.arxiv_2404_03472
