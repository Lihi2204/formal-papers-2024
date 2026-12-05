module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Melanie Kircheis, Daniel Potts, Manfred
   Tasche, "Some remarks on regularized Shannon sampling formulas", arXiv:2407.16401,
   https://arxiv.org/abs/2407.16401, DOI: https://doi.org/10.1007/s10543-025-01081-w. Original
   paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2407_16401.Defs

import Mathlib.Analysis.SumIntegralComparisons

/-!
# Truncation Error Estimates and Parseval Sample Energy

Formalizes the Section 2 integer-sample Parseval identity, windowed sampling series summability,
and uniform truncation error estimate `E_2` (`eq:e20`, `eq:parseval`, `eq:E2`) in Kircheis,
Potts, and Tasche (*Some remarks on regularized Shannon sampling formulas*, `arXiv:2407.16401`),
together with dominated-window variants supporting sign-changing windows such as `modGaussWindow`:

* `hasSum_norm_sq_samples_int`: Parseval identity $\sum_{k \in \mathbb{Z}} |f(k)|^2 =
  \|f\|_{L^2(\mathbb{R})}^2$ for continuous $\delta$-bandlimited $f$ ($\delta \le \pi$).
* `summable_norm_shannon_window_series_of_dom`, `summable_norm_shannon_window_series`,
  `summable_shannon_window_series_of_dom`, `summable_shannon_window_series`.
* `truncError_norm_le_E2_of_dom`, `truncError_norm_le_E2`: uniform truncation error bound
  bounded by `errorConstE2`.

## Source correspondence

* `arxiv.tex`, Section 2 (`Theorem:approxerror`, steps (iii)–(iv),
  `eq:e20`, `eq:parseval`, `eq:E2`).

## Formalization Notes

None in this truncation-error module.
-/

public section

noncomputable section

namespace Papers.arxiv_2407_16401

open Filter MeasureTheory Set
open scoped Topology

/-! ### Parseval sample energy and dominated window summability -/

/-- Parseval identity for integer samples of a continuous `δ`-bandlimited function with
`δ ≤ π`: `∑_{k ∈ ℤ} ‖f k‖^2 = ‖f‖_{L²}^2`. -/
theorem hasSum_norm_sq_samples_int {δ : ℝ} (hδ : δ ≤ Real.pi) {f : ℝ → ℂ}
    (hf_cont : Continuous f) (hf_bl : IsBandLimited δ f) :
    HasSum (fun k : ℤ ↦ ‖f k‖ ^ 2) (‖hf_bl.memLp_two.toLp f‖ ^ 2) := by
  have hf_pi : IsBandLimited Real.pi f := hf_bl.mono hδ
  have hhs := hf_pi.lp_isBandLimited.hasSum_norm_sq_samples Real.pi_pos
  have heq : ‖hf_pi.memLp_two.toLp f‖ ^ 2 = ‖hf_bl.memLp_two.toLp f‖ ^ 2 := by congr 2
  rw [div_self Real.pi_ne_zero, one_mul, heq] at hhs
  refine hhs.congr_fun fun k ↦ ?_
  have harg : (k : ℝ) * Real.pi / Real.pi = (k : ℝ) := by field_simp [Real.pi_ne_zero]
  rw [harg, ← hf_pi.eq_bandLimitedContRep_of_continuous hf_cont k]

/-- Summability of nonnegative even antitone integrable functions at nonnegative integers. -/
theorem summable_antitone_even_nat {g : ℝ → ℝ} (hg0 : ∀ x, 0 ≤ g x)
    (hga : AntitoneOn g (Set.Ici (0 : ℝ))) (hgi : Integrable g volume) :
    Summable fun j : ℕ ↦ g (j : ℝ) :=
  hga.summable_of_integrableOn_Ioi_zero hgi.integrableOn fun t _ ↦ hg0 t

/-- Summability of `k ↦ g (t - k)` for nonnegative even antitone integrable `g`. -/
theorem summable_antitone_even_shift {g : ℝ → ℝ} (hg0 : ∀ x, 0 ≤ g x)
    (hge : Function.Even g) (hga : AntitoneOn g (Set.Ici (0 : ℝ)))
    (hgi : Integrable g volume) (t : ℝ) :
    Summable fun k : ℤ ↦ g (t - k) := by
  let n : ℤ := ⌊t⌋
  let u : ℝ := t - n
  have hu_eq : t = u + n := by dsimp [u]; ring
  have hu0 : 0 ≤ u := sub_nonneg.mpr (Int.floor_le t)
  have hu1 : u < 1 := sub_lt_iff_lt_add.mpr (by linarith [Int.lt_floor_add_one t])
  rw [← (Equiv.addRight n).summable_iff]
  refine summable_int_iff_summable_nat_and_neg.mpr ⟨?_, ?_⟩
  · refine (summable_nat_add_iff 1).mp ?_
    refine Summable.of_nonneg_of_le (fun _ ↦ hg0 _) (fun j ↦ ?_)
      (summable_antitone_even_nat hg0 hga hgi)
    have hsub : t - (((j + 1 : ℕ) : ℤ) + n : ℤ) = -((j : ℝ) + (1 - u)) := by
      rw [hu_eq]; push_cast; ring
    dsimp only [Function.comp_apply, Equiv.coe_addRight]
    rw [hsub, hge]
    exact hga (Set.mem_Ici.mpr (Nat.cast_nonneg j))
      (Set.mem_Ici.mpr (by linarith [Nat.cast_nonneg (α := ℝ) j, hu1])) (by linarith [hu1])
  · refine Summable.of_nonneg_of_le (fun _ ↦ hg0 _) (fun j ↦ ?_)
      (summable_antitone_even_nat hg0 hga hgi)
    have hsub : t - ((-(j : ℤ)) + n : ℤ) = (j : ℝ) + u := by rw [hu_eq]; push_cast; ring
    dsimp only [Function.comp_apply, Equiv.coe_addRight]
    rw [hsub]
    exact hga (Set.mem_Ici.mpr (Nat.cast_nonneg j))
      (Set.mem_Ici.mpr (by linarith [Nat.cast_nonneg (α := ℝ) j, hu0])) (by linarith [hu0])

private lemma antitoneOn_window_sq {ψ : ℝ → ℝ} (hψ : IsWindowFunction ψ) :
    AntitoneOn (fun x : ℝ ↦ ψ x ^ 2) (Set.Ici (0 : ℝ)) := fun _ hx _ hy hxy ↦
  pow_le_pow_left₀ (hψ.nonneg _) (hψ.antitoneOn_nonneg hx hy hxy) 2

private lemma summable_window_sq_shift {ψ : ℝ → ℝ} (hψ : IsWindowFunction ψ) (t : ℝ) :
    Summable fun k : ℤ ↦ ψ (t - k) ^ 2 :=
  summable_antitone_even_shift (fun _ ↦ sq_nonneg _) (fun x ↦ by dsimp only; rw [hψ.neg])
    (antitoneOn_window_sq hψ) hψ.integrable_sq t

private lemma tsum_window_sq_tail_le {ψ : ℝ → ℝ} (hψ : IsWindowFunction ψ) (m : ℕ) :
    ∑' j : ℕ, ψ ((m + j : ℕ) : ℝ) ^ 2 ≤ ψ m ^ 2 + ∫ x in Set.Ioi (m : ℝ), ψ x ^ 2 := by
  have hnat := summable_antitone_even_nat (fun _ ↦ sq_nonneg _) (antitoneOn_window_sq hψ)
    hψ.integrable_sq
  have hsum : Summable fun j : ℕ ↦ ψ ((j + m : ℕ) : ℝ) ^ 2 := (summable_nat_add_iff m).mpr hnat
  have hint := ((antitoneOn_window_sq hψ).mono
    (Set.Ici_subset_Ici.mpr (Nat.cast_nonneg m))).tsum_comp_add_le_integral m
      hψ.integrable_sq.integrableOn fun _ _ ↦ sq_nonneg _
  have heq : (fun j : ℕ ↦ ψ ((m + j : ℕ) : ℝ) ^ 2) = fun j : ℕ ↦ ψ ((j + m : ℕ) : ℝ) ^ 2 := by
    ext j; rw [Nat.add_comm]
  rw [heq, hsum.tsum_eq_zero_add]
  have hint' :
      ∑' j : ℕ, ψ ((j + 1 + m : ℕ) : ℝ) ^ 2 ≤ ∫ x in Set.Ioi (m : ℝ), ψ x ^ 2 := by
    convert hint using 3 with j
    rw [show j + 1 + m = j + m + 1 by omega]
  simpa [zero_add] using add_le_add_right hint' (ψ (m : ℝ) ^ 2)

/-- Absolute summability of the windowed Shannon sampling series whenever `|φ t| ≤ ψ t`
for some `IsWindowFunction ψ`. -/
theorem summable_norm_shannon_window_series_of_dom {φ ψ : ℝ → ℝ} (hψ : IsWindowFunction ψ)
    (hle : ∀ t : ℝ, |φ t| ≤ ψ t) {δ : ℝ} (hδ : δ ≤ Real.pi) {f : ℝ → ℂ} (hf_cont : Continuous f)
    (hf_bl : IsBandLimited δ f) (t : ℝ) :
    Summable fun k : ℤ ↦ ‖f k * (((Real.sincPi (t - k) * φ (t - k) : ℝ) : ℂ))‖ := by
  have hsum_f := (hasSum_norm_sq_samples_int hδ hf_cont hf_bl).summable
  refine Summable.of_nonneg_of_le (fun _ ↦ norm_nonneg _) (fun k ↦ ?_)
    ((hsum_f.add (summable_window_sq_shift hψ t)).div_const 2)
  rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_mul]
  have h1 : ‖f k‖ * (|Real.sincPi (t - k)| * |φ (t - k)|) ≤ ‖f k‖ * ψ (t - k) :=
    mul_le_mul_of_nonneg_left
      ((mul_le_of_le_one_left (abs_nonneg _) (Real.abs_sincPi_le_one _)).trans (hle _))
      (norm_nonneg _)
  linarith [two_mul_le_add_sq ‖f k‖ (ψ (t - k))]

/-- Absolute summability of the windowed Shannon sampling series for `IsWindowFunction φ`. -/
theorem summable_norm_shannon_window_series {φ : ℝ → ℝ} (hφ : IsWindowFunction φ)
    {δ : ℝ} (hδ : δ ≤ Real.pi) {f : ℝ → ℂ} (hf_cont : Continuous f)
    (hf_bl : IsBandLimited δ f) (t : ℝ) :
    Summable fun k : ℤ ↦ ‖f k * (((Real.sincPi (t - k) * φ (t - k) : ℝ) : ℂ))‖ :=
  summable_norm_shannon_window_series_of_dom hφ (fun t ↦ by rw [abs_of_nonneg (hφ.nonneg t)])
    hδ hf_cont hf_bl t

/-- Summability of the windowed Shannon sampling series for dominated `φ`. -/
theorem summable_shannon_window_series_of_dom {φ ψ : ℝ → ℝ} (hψ : IsWindowFunction ψ)
    (hle : ∀ t : ℝ, |φ t| ≤ ψ t) {δ : ℝ} (hδ : δ ≤ Real.pi) {f : ℝ → ℂ} (hf_cont : Continuous f)
    (hf_bl : IsBandLimited δ f) (t : ℝ) :
    Summable fun k : ℤ ↦ f k * (((Real.sincPi (t - k) * φ (t - k) : ℝ) : ℂ)) :=
  (summable_norm_shannon_window_series_of_dom hψ hle hδ hf_cont hf_bl t).of_norm

/-- Summability of the windowed Shannon sampling series for `IsWindowFunction φ`. -/
theorem summable_shannon_window_series {φ : ℝ → ℝ} (hφ : IsWindowFunction φ)
    {δ : ℝ} (hδ : δ ≤ Real.pi) {f : ℝ → ℂ} (hf_cont : Continuous f)
    (hf_bl : IsBandLimited δ f) (t : ℝ) :
    Summable fun k : ℤ ↦ f k * (((Real.sincPi (t - k) * φ (t - k) : ℝ) : ℂ)) :=
  (summable_norm_shannon_window_series hφ hδ hf_cont hf_bl t).of_norm

/-! ### Uniform truncation error bound `E_2` -/

private lemma regShannon_shift_intCast (φ : ℝ → ℝ) (m : ℕ) (f : ℝ → ℂ) (u : ℝ) (n : ℤ) :
    regShannon φ m f (u + n) = regShannon φ m (fun x : ℝ ↦ f (x + n)) u := by
  rw [regShannon_def, regShannon_def, ← (Equiv.addRight n).tsum_eq]
  refine tsum_congr fun ℓ ↦ ?_
  dsimp only [Equiv.coe_addRight]
  rw [Int.cast_add, show u + (n : ℝ) - ((ℓ : ℝ) + (n : ℝ)) = u - (ℓ : ℝ) by ring]

private lemma sum_compl_window_sq_le {ψ : ℝ → ℝ} (hψ : IsWindowFunction ψ) {m : ℕ}
    {u : ℝ} (hu : u ∈ Set.Ioo (0 : ℝ) 1)
    (F : Finset ↑(Finset.Icc (1 - (m : ℤ)) (m : ℤ) : Set ℤ)ᶜ) :
    ∑ ℓ ∈ F, ψ (u - ℓ.1) ^ 2 ≤ 2 * (ψ m ^ 2 + ∫ x in Set.Ioi (m : ℝ), ψ x ^ 2) := by
  classical
  have hnat := summable_antitone_even_nat (fun _ ↦ sq_nonneg _) (antitoneOn_window_sq hψ)
    hψ.integrable_sq
  have hside : ∀ (P : ↑(Finset.Icc (1 - (m : ℤ)) (m : ℤ) : Set ℤ)ᶜ → Prop) [DecidablePred P]
      (map : ↑(Finset.Icc (1 - (m : ℤ)) (m : ℤ) : Set ℤ)ᶜ → ℕ),
      (∀ ℓ ∈ F.filter P, ((m + map ℓ : ℕ) : ℝ) ≤ |u - ℓ.1|) →
      Set.InjOn map (F.filter P) →
      ∑ ℓ ∈ F.filter P, ψ (u - ℓ.1) ^ 2 ≤ ψ m ^ 2 + ∫ x in Set.Ioi (m : ℝ), ψ x ^ 2 := by
    intro P _ map hb hinj
    have h1 : ∑ ℓ ∈ F.filter P, ψ (u - ℓ.1) ^ 2 ≤
        ∑ ℓ ∈ F.filter P, ψ ((m + map ℓ : ℕ) : ℝ) ^ 2 :=
      Finset.sum_le_sum fun ℓ hℓ ↦ pow_le_pow_left₀ (hψ.nonneg _)
        (hψ.le_of_abs_le (by rw [abs_of_nonneg (Nat.cast_nonneg _)]; exact hb ℓ hℓ)) 2
    have h2 : ∑ ℓ ∈ F.filter P, ψ ((m + map ℓ : ℕ) : ℝ) ^ 2 =
        ∑ j ∈ (F.filter P).image map, ψ ((m + j : ℕ) : ℝ) ^ 2 :=
      (Finset.sum_image (f := fun j ↦ ψ ((m + j : ℕ) : ℝ) ^ 2)
        (fun x hx y hy hxy ↦ hinj hx hy hxy)).symm
    have h3 : ∑ j ∈ (F.filter P).image map, ψ ((m + j : ℕ) : ℝ) ^ 2 ≤
        ∑' j : ℕ, ψ ((m + j : ℕ) : ℝ) ^ 2 :=
      ((summable_nat_add_iff m).mpr hnat |>.congr fun j ↦ by simp [Nat.add_comm]).sum_le_tsum _
        (fun _ _ ↦ sq_nonneg _)
    exact h1.trans (h2 ▸ h3.trans (tsum_window_sq_tail_le hψ m))
  let P : ↑(Finset.Icc (1 - (m : ℤ)) (m : ℤ) : Set ℤ)ᶜ → Prop := fun ℓ ↦ ℓ.1 ≤ -(m : ℤ)
  rw [← Finset.sum_filter_add_sum_filter_not F P (fun ℓ ↦ ψ (u - ℓ.1) ^ 2)]
  have h1 := hside P (fun ℓ ↦ (-(m : ℤ) - ℓ.1).toNat)
    (fun ℓ hℓ ↦ by
      rw [Finset.mem_filter] at hℓ
      have hz : ((-(m : ℤ) - ℓ.1).toNat : ℝ) = -(m : ℝ) - ℓ.1 := by
        exact_mod_cast Int.toNat_of_nonneg (by dsimp [P] at hℓ; omega)
      rw [Nat.cast_add, hz]; exact le_trans (by linarith [hu.1]) (le_abs_self _))
    (fun x hx y hy hxy ↦ by
      rw [Finset.mem_coe, Finset.mem_filter] at hx hy
      have hc : ((-(m : ℤ) - x.1).toNat : ℤ) = (-(m : ℤ) - y.1).toNat := by exact_mod_cast hxy
      rw [Int.toNat_of_nonneg (by dsimp [P] at hx; omega),
        Int.toNat_of_nonneg (by dsimp [P] at hy; omega)] at hc
      exact Subtype.ext (by omega))
  have h2 := hside (fun ℓ ↦ ¬ P ℓ) (fun ℓ ↦ (ℓ.1 - ((m : ℤ) + 1)).toNat)
    (fun ℓ hℓ ↦ by
      rw [Finset.mem_filter] at hℓ
      have hmem := ℓ.2
      simp only [Set.mem_compl_iff, Finset.mem_coe, Finset.mem_Icc, not_and_or, not_le] at hmem
      have hz : ((ℓ.1 - ((m : ℤ) + 1)).toNat : ℝ) = ℓ.1 - ((m : ℝ) + 1) := by
        exact_mod_cast Int.toNat_of_nonneg (by dsimp [P] at hℓ; omega)
      rw [Nat.cast_add, hz]; exact le_trans (by linarith [hu.2]) (neg_le_abs _))
    (fun x hx y hy hxy ↦ by
      rw [Finset.mem_coe, Finset.mem_filter] at hx hy
      have hmx := x.2; have hmy := y.2
      simp only [Set.mem_compl_iff, Finset.mem_coe, Finset.mem_Icc, not_and_or, not_le] at hmx hmy
      have hc : ((x.1 - ((m : ℤ) + 1)).toNat : ℤ) = (y.1 - ((m : ℤ) + 1)).toNat := by
        exact_mod_cast hxy
      rw [Int.toNat_of_nonneg (by dsimp [P] at hx; omega),
        Int.toNat_of_nonneg (by dsimp [P] at hy; omega)] at hc
      exact Subtype.ext (by omega))
  linarith

/-- Dominated truncation error estimate: if `φ 0 = 1` and `|φ t| ≤ ψ t` for some
`IsWindowFunction ψ`, then `‖∑' k, f k sinc(t-k) φ(t-k) - R_{φ, m} f(t)‖ ≤ E₂(ψ, m) ‖f‖_{L²}`. -/
theorem truncError_norm_le_E2_of_dom {φ ψ : ℝ → ℝ} (hφ0 : φ 0 = 1) (hψ : IsWindowFunction ψ)
    (hle : ∀ t : ℝ, |φ t| ≤ ψ t) {m : ℕ} (hm : 1 ≤ m) {δ : ℝ} (hδ : δ ≤ Real.pi)
    {f : ℝ → ℂ} (hf_cont : Continuous f) (hf_bl : IsBandLimited δ f) (t : ℝ) :
    ‖(∑' k : ℤ, f k * (((Real.sincPi (t - k) * φ (t - k) : ℝ) : ℂ))) -
        regShannon φ m f t‖ ≤
      errorConstE2 ψ m * ‖hf_bl.memLp_two.toLp f‖ := by
  let n : ℤ := ⌊t⌋
  let u : ℝ := t - n
  have hu0 : 0 ≤ u := sub_nonneg.mpr (Int.floor_le t)
  have hu1 : u < 1 := sub_lt_iff_lt_add.mpr (by linarith [Int.lt_floor_add_one t])
  by_cases hu_eq : u = 0
  · have ht_eq : t = (n : ℝ) := by dsimp [u] at hu_eq; linarith
    rw [ht_eq, regShannon_intCast φ hφ0 m f n]
    have htsum : (∑' k : ℤ, f k * (((Real.sincPi ((n : ℝ) - k) * φ ((n : ℝ) - k) : ℝ) : ℂ))) =
        f n := by
      rw [tsum_eq_single n]
      · simp [Real.sincPi_zero, hφ0]
      · intro k hk
        have hs : Real.sincPi ((n : ℝ) - k) = 0 := by
          rw [show (n : ℝ) - k = (((n - k : ℤ) : ℝ)) by push_cast; ring]
          exact Real.sincPi_intCast_of_ne_zero (sub_ne_zero.mpr hk.symm)
        rw [hs, zero_mul, Complex.ofReal_zero, mul_zero]
    rw [htsum, sub_self, norm_zero]
    exact mul_nonneg (errorConstE2_nonneg ψ m) (norm_nonneg _)
  · have hu_mem : u ∈ Set.Ioo (0 : ℝ) 1 := ⟨lt_of_le_of_ne hu0 (Ne.symm hu_eq), hu1⟩
    have ht_eq : t = u + n := by dsimp [u]; ring
    let S : Finset ℤ := Finset.Icc (1 - (m : ℤ)) (m : ℤ)
    let g : ℤ → ℂ := fun ℓ ↦ f (ℓ + n) * (((Real.sincPi (u - ℓ) * φ (u - ℓ) : ℝ) : ℂ))
    have hreg : regShannon φ m f t = ∑ ℓ ∈ S, g ℓ := by
      rw [ht_eq, regShannon_shift_intCast, regShannon_eq_sum_Ioo φ m _ hu_mem]
    have hsum_norm : Summable fun ℓ : ℤ ↦ ‖g ℓ‖ :=
      ((Equiv.addRight n).summable_iff.mpr
        (summable_norm_shannon_window_series_of_dom hψ hle hδ hf_cont hf_bl t)).congr fun ℓ ↦ by
        simp [g, ht_eq]
    have htsum :
        (∑' k : ℤ, f k * (((Real.sincPi (t - k) * φ (t - k) : ℝ) : ℂ))) = ∑' ℓ : ℤ, g ℓ := by
      rw [← (Equiv.addRight n).tsum_eq]
      exact tsum_congr fun ℓ ↦ by simp [g, ht_eq]
    rw [htsum, hreg]
    have hsplit_sum := hsum_norm.of_norm.sum_add_tsum_compl (s := S)
    rw [← hsplit_sum, add_sub_cancel_left]
    have hsum_compl_norm : Summable fun ℓ : ↑(S : Set ℤ)ᶜ ↦ ‖g ℓ.1‖ :=
      hsum_norm.comp_injective Subtype.coe_injective
    have hm_pos : (0 : ℝ) < m := by positivity
    have hterm_le : ∀ ℓ : ↑(S : Set ℤ)ᶜ,
        ‖g ℓ.1‖ ≤ (Real.pi * (m : ℝ))⁻¹ * (‖f (ℓ.1 + n)‖ * ψ (u - ℓ.1)) := by
      rintro ⟨ℓ, hℓ⟩
      simp only [Set.mem_compl_iff, Finset.mem_coe, S, Finset.mem_Icc, not_and_or, not_le] at hℓ
      have hge_m : (m : ℝ) ≤ |u - ℓ| := by
        rcases hℓ with hlt | hgt
        · have : (ℓ : ℝ) ≤ -(m : ℝ) := by exact_mod_cast (by omega : ℓ ≤ -(m : ℤ))
          exact le_trans (by linarith [hu_mem.1]) (le_abs_self (u - ℓ))
        · have : (m : ℝ) + 1 ≤ (ℓ : ℝ) := by exact_mod_cast (by omega : (m : ℤ) + 1 ≤ ℓ)
          exact le_trans (by linarith [hu_mem.2]) (neg_le_abs (u - ℓ))
      have hne0 : u - ℓ ≠ 0 := fun hz ↦ by rw [hz, abs_zero] at hge_m; linarith
      have hsinc := (Real.abs_sincPi_le_inv_pi_mul_abs hne0).trans
        (inv_anti₀ (by positivity) (mul_le_mul_of_nonneg_left hge_m Real.pi_pos.le))
      dsimp only [g]
      rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_mul]
      calc ‖f (ℓ + n)‖ * (|Real.sincPi (u - ℓ)| * |φ (u - ℓ)|)
          ≤ ‖f (ℓ + n)‖ * ((Real.pi * (m : ℝ))⁻¹ * ψ (u - ℓ)) :=
            mul_le_mul_of_nonneg_left (mul_le_mul hsinc (hle _) (abs_nonneg _) (by positivity))
              (norm_nonneg _)
        _ = (Real.pi * (m : ℝ))⁻¹ * (‖f (ℓ + n)‖ * ψ (u - ℓ)) := by ring
    let A : ℝ := ψ m ^ 2 + ∫ x in Set.Ioi (m : ℝ), ψ x ^ 2
    have hA_nonneg : 0 ≤ A :=
      add_nonneg (sq_nonneg _) (setIntegral_nonneg measurableSet_Ioi fun _ _ ↦ sq_nonneg _)
    have hsum_tail_le :
        (∑' ℓ : ↑(S : Set ℤ)ᶜ, ‖f (ℓ.1 + n)‖ * ψ (u - ℓ.1)) ≤
          ‖hf_bl.memLp_two.toLp f‖ * Real.sqrt (2 * A) := by
      refine Real.tsum_le_of_sum_le
        (fun _ ↦ mul_nonneg (norm_nonneg _) (hψ.nonneg _)) fun F ↦ ?_
      have hcs := Finset.sum_mul_sq_le_sq_mul_sq F (fun ℓ ↦ ‖f (ℓ.1 + n)‖) (fun ℓ ↦ ψ (u - ℓ.1))
      have hF1 : ∑ ℓ ∈ F, ‖f (ℓ.1 + n)‖ ^ 2 ≤ ‖hf_bl.memLp_two.toLp f‖ ^ 2 := by
        have hinj : Set.InjOn (fun ℓ : ↑(S : Set ℤ)ᶜ ↦ ℓ.1 + n) F := fun _ _ _ _ hxy ↦
          Subtype.ext (add_right_cancel hxy)
        have hF_rw : ∑ ℓ ∈ F, ‖f (ℓ.1 + n)‖ ^ 2 =
            ∑ ℓ ∈ F, ‖f (((ℓ.1 + n : ℤ) : ℝ))‖ ^ 2 :=
          Finset.sum_congr rfl fun ℓ _ ↦ by rw [Int.cast_add]
        rw [hF_rw, ← Finset.sum_image (f := fun k : ℤ ↦ ‖f k‖ ^ 2)
          fun x hx y hy hxy ↦ hinj hx hy hxy]
        exact ((hasSum_norm_sq_samples_int hδ hf_cont hf_bl).summable.sum_le_tsum _
          (fun _ _ ↦ sq_nonneg _)).trans_eq (hasSum_norm_sq_samples_int hδ hf_cont hf_bl).tsum_eq
      have hF2 : ∑ ℓ ∈ F, ψ (u - ℓ.1) ^ 2 ≤ 2 * A := sum_compl_window_sq_le hψ hu_mem F
      have hsq_le :
          (∑ ℓ ∈ F, ‖f (ℓ.1 + n)‖ * ψ (u - ℓ.1)) ^ 2 ≤
            (‖hf_bl.memLp_two.toLp f‖ * Real.sqrt (2 * A)) ^ 2 := by
        calc (∑ ℓ ∈ F, ‖f (ℓ.1 + n)‖ * ψ (u - ℓ.1)) ^ 2
            ≤ (∑ ℓ ∈ F, ‖f (ℓ.1 + n)‖ ^ 2) * (∑ ℓ ∈ F, ψ (u - ℓ.1) ^ 2) := hcs
          _ ≤ ‖hf_bl.memLp_two.toLp f‖ ^ 2 * (2 * A) :=
              mul_le_mul hF1 hF2 (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _) (sq_nonneg _)
          _ = (‖hf_bl.memLp_two.toLp f‖ * Real.sqrt (2 * A)) ^ 2 := by
              rw [mul_pow, Real.sq_sqrt (by positivity)]
      rw [← Real.sqrt_sq (Finset.sum_nonneg fun _ _ ↦ mul_nonneg (norm_nonneg _) (hψ.nonneg _))]
      exact (Real.sqrt_le_sqrt hsq_le).trans_eq (Real.sqrt_sq (by positivity))
    have hsum_maj : Summable fun ℓ : ↑(S : Set ℤ)ᶜ ↦
        (Real.pi * (m : ℝ))⁻¹ * (‖f (ℓ.1 + n)‖ * ψ (u - ℓ.1)) := by
      refine Summable.mul_left _ ?_
      have h1 : Summable fun ℓ : ℤ ↦ ‖f (ℓ + n)‖ * ψ (u - ℓ) := by
        refine Summable.of_nonneg_of_le (fun _ ↦ mul_nonneg (norm_nonneg _) (hψ.nonneg _))
          (fun ℓ ↦ ?_) ((((hasSum_norm_sq_samples_int hδ hf_cont hf_bl).summable.comp_injective
            (add_right_injective n)).add
            ((summable_window_sq_shift hψ t).comp_injective (add_right_injective n))).div_const 2)
        have h2 := two_mul_le_add_sq ‖f (ℓ + n)‖ (ψ (u - ℓ))
        have heq_u : u - ℓ = t - ((ℓ + n : ℤ) : ℝ) := by dsimp [u]; push_cast; ring
        have heq_f : (ℓ : ℝ) + (n : ℝ) = ((ℓ + n : ℤ) : ℝ) := by push_cast; ring
        dsimp only [Function.comp_apply]
        rw [add_comm n ℓ]; rw [heq_u, heq_f] at h2 ⊢; linarith
      exact h1.comp_injective Subtype.coe_injective
    have hnorm_le := (norm_tsum_le_tsum_norm hsum_compl_norm).trans
      (hsum_compl_norm.tsum_le_tsum hterm_le hsum_maj)
    rw [tsum_mul_left] at hnorm_le
    refine hnorm_le.trans ((mul_le_mul_of_nonneg_left hsum_tail_le (by positivity)).trans_eq ?_)
    rw [errorConstE2_def, Real.sqrt_mul (by norm_num)]; dsimp [A]; ring

/-- Truncation error estimate (`E_2` bound): for `IsWindowFunction φ`, `1 ≤ m`, `δ ≤ π`, and
continuous `δ`-bandlimited `f`, the tail `∑_{k ∈ ℤ} f(k) sinc(t-k) φ(t-k) - (R_{φ,m} f)(t)` is
bounded uniformly on `ℝ` by `errorConstE2 φ m * ‖f‖_{L²}`. -/
theorem truncError_norm_le_E2 {φ : ℝ → ℝ} (hφ : IsWindowFunction φ) {m : ℕ} (hm : 1 ≤ m)
    {δ : ℝ} (hδ : δ ≤ Real.pi) {f : ℝ → ℂ} (hf_cont : Continuous f)
    (hf_bl : IsBandLimited δ f) (t : ℝ) :
    ‖(∑' k : ℤ, f k * (((Real.sincPi (t - k) * φ (t - k) : ℝ) : ℂ))) -
        regShannon φ m f t‖ ≤
      errorConstE2 φ m * ‖hf_bl.memLp_two.toLp f‖ :=
  truncError_norm_le_E2_of_dom hφ.map_zero hφ (fun t ↦ by rw [abs_of_nonneg (hφ.nonneg t)])
    hm hδ hf_cont hf_bl t

end Papers.arxiv_2407_16401
