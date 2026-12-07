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

public import Papers.arxiv_2404_07180.AlmostPeriodicitySampling

import Mathlib.Analysis.Convex.Jensen
import Mathlib.Analysis.Convex.SpecificFunctions.Basic
import Mathlib.Analysis.Fourier.FiniteAbelian.PontryaginDuality

/-!
# Fourier Smoothing and Smooth Relative Chang's Lemma on Chordal Bohr Sets

This module develops the discrete Fourier smoothing bounds and the smooth relative Chang's lemma
on regular chordal Bohr sets in `ZMod N` for Luka Milićević's paper *Good bounds for sets lacking
skew corners* (`arXiv:2404.07180v2`) under standard Lean axioms:

1. **Discrete Fourier transform, Parseval energy, and iterated-difference smoothing** (`setDFT`,
   `smoothConv`, `sum_sq_smoothConv_shift_le`, `sum_pow_smoothConv_sub_convDensity_le`): Fourier
   expansion of `convDensity`, `L^2` shift error of the `2m`-fold smoothed convolution controlled
   by the `(1 / 2)`-large spectrum of `T₀`, and `L^{2p}` approximation error from Croot–Sisask
   iterated-difference almost-periods.
2. **Smooth relative Chang's lemma and maximal dissociated spectrum**
   (`relative_chang_bound_smooth`, `exists_maximal_dissoc_spectrum`,
   `norm_freqCharEmb_sub_one_of_largeSpectrum_bohr`): iterated convolution cutoff against a narrow
   regular Bohr set `Bstar`, Rudin–Chang exponential lower bound via `∏ (1 + (θ / 4) * φ_i)` to
   bound the `{-1, 0, 1}`-dissociated dimension of the `θ`-large spectrum of `T₀` modulo the
   `(1 / 4)`-large spectrum of `Bstar`, maximal dissociated spanning, and chordal regularity
   transfer on `(1 / 4)`-large frequencies of a regular Bohr set.

## Main declarations

* `Papers.arxiv_2404_07180.setDFT`, `Papers.arxiv_2404_07180.setDFT_def`
* `Papers.arxiv_2404_07180.smoothConv`, `Papers.arxiv_2404_07180.smoothConv_def`
* `Papers.arxiv_2404_07180.sum_sq_smoothConv_shift_le`,
  `Papers.arxiv_2404_07180.sum_pow_smoothConv_sub_convDensity_le`
* `Papers.arxiv_2404_07180.relative_chang_bound_smooth`,
  `Papers.arxiv_2404_07180.exists_maximal_dissoc_spectrum`,
  `Papers.arxiv_2404_07180.norm_freqCharEmb_sub_one_of_largeSpectrum_bohr`

## Source correspondence

* Section 2.2 (`main.tex` lines 371–388): Fourier smoothing and relative Chang spectral bounds
  underlying the almost-periodicity theorem (`Theorem 7`, completed in
  `Papers/arxiv_2404_07180/AlmostPeriodicity.lean`).

## Formalization Notes

None in this file (see `README.md#formalization-notes` for Corollary 2, Lemma 3, Corollary 6,
Theorem 7, and Lemma 10).
-/

public section

open Finset
open scoped BigOperators Pointwise

namespace Papers.arxiv_2404_07180

/-! ### 1. Discrete Fourier Transform, Parseval, and Smoothed Convolution Bounds -/

section FourierAndParseval

/-- Unnormalized discrete Fourier transform `∑ x ∈ S, BohrSet.freqCharEmb r x` of the indicator
of a finite subset `S ⊆ ZMod N` at frequency `r : ZMod N`. -/
noncomputable def setDFT {N : ℕ} [NeZero N] (S : Finset (ZMod N)) (r : ZMod N) : ℂ :=
  (BohrSet.freqCharEmb r).charSum S

/-- Definitional unfolding of `setDFT`. -/
theorem setDFT_def {N : ℕ} [NeZero N] (S : Finset (ZMod N)) (r : ZMod N) :
    setDFT S r = (BohrSet.freqCharEmb r).charSum S := by
  rfl

private lemma setDFT_zero {N : ℕ} [NeZero N] (S : Finset (ZMod N)) :
    setDFT S 0 = (#S : ℂ) := by
  rw [setDFT_def, AddChar.charSum_def]
  simp

private lemma setDFT_neg_arg {N : ℕ} [NeZero N] (S : Finset (ZMod N)) (r : ZMod N) :
    setDFT S (-r) = star (setDFT S r) := by
  rw [setDFT_def, setDFT_def, AddChar.charSum_def, AddChar.charSum_def, star_sum]
  exact Finset.sum_congr rfl fun x _ ↦ freqCharEmb_neg_apply r x

private lemma norm_setDFT_le_card {N : ℕ} [NeZero N] (S : Finset (ZMod N)) (r : ZMod N) :
    ‖setDFT S r‖ ≤ (#S : ℝ) :=
  AddChar.norm_charSum_le_card _ S

private lemma freqCharEmb_sum_apply {N : ℕ} [NeZero N] {ι : Type*} (s : Finset ι)
    (f : ι → ZMod N) (y : ZMod N) :
    BohrSet.freqCharEmb (∑ i ∈ s, f i) y = ∏ i ∈ s, BohrSet.freqCharEmb (f i) y := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih => rw [Finset.sum_insert ha, Finset.prod_insert ha, freqCharEmb_add_apply, ih]

private lemma freqCharEmb_apply_sum {N : ℕ} [NeZero N] {ι : Type*} (r : ZMod N) (s : Finset ι)
    (f : ι → ZMod N) :
    BohrSet.freqCharEmb r (∑ i ∈ s, f i) = ∏ i ∈ s, BohrSet.freqCharEmb r (f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih =>
    rw [Finset.sum_insert ha, Finset.prod_insert ha, AddChar.map_add_eq_mul, ih]

private lemma setDFT_mul_conj_sum {N : ℕ} [NeZero N] (A B : Finset (ZMod N)) (w : ZMod N) :
    ∑ r : ZMod N, setDFT A r * setDFT B r * BohrSet.freqCharEmb r w =
      (N : ℂ) * ∑ a ∈ A, if (-a - w) ∈ B then (1 : ℂ) else 0 := by
  simp only [setDFT_def, AddChar.charSum_def]
  have h1 : ∀ r : ZMod N, (∑ x ∈ A, BohrSet.freqCharEmb r x) *
      (∑ y ∈ B, BohrSet.freqCharEmb r y) * BohrSet.freqCharEmb r w =
      ∑ x ∈ A, ∑ y ∈ B, BohrSet.freqCharEmb r (x + y + w) := fun r ↦ by
    rw [Finset.sum_mul, Finset.sum_mul]
    refine Finset.sum_congr rfl fun x _ ↦ ?_
    rw [Finset.mul_sum, Finset.sum_mul]
    exact Finset.sum_congr rfl fun y _ ↦ by rw [AddChar.map_add_eq_mul, AddChar.map_add_eq_mul]
  rw [Finset.sum_congr rfl fun r _ ↦ h1 r, Finset.sum_comm,
    Finset.sum_congr rfl fun _ _ ↦ Finset.sum_comm, Finset.mul_sum]
  refine Finset.sum_congr rfl fun x _ ↦ ?_
  rw [Finset.sum_congr rfl fun y _ ↦ sum_freqCharEmb_apply (x + y + w)]
  have hsumB : ∑ y ∈ B, (if x + y + w = 0 then (N : ℂ) else 0) =
      if -x - w ∈ B then (N : ℂ) else 0 := by
    by_cases hmem : -x - w ∈ B
    · simp only [hmem, ↓reduceIte]
      refine (Finset.sum_eq_single (-x - w) (fun y _ hne ↦ by
        simp [show x + y + w ≠ 0 from fun h0 ↦ hne (eq_of_sub_eq_zero (by linear_combination h0))])
        (fun hnm ↦ absurd hmem hnm)).trans ?_
      simp [show x + (-x - w) + w = 0 by ring]
    · simp only [hmem, ↓reduceIte]
      exact Finset.sum_eq_zero fun y _ ↦ by
        simp [show x + y + w ≠ 0 from fun h0 ↦ hmem (by
          rwa [show -x - w = y from eq_of_sub_eq_zero (by linear_combination -h0)])]
  rw [hsumB]
  split_ifs <;> ring

private lemma convDensity_eq_fourier {N : ℕ} [NeZero N] (A L : Finset (ZMod N)) (w : ZMod N) :
    (convDensity A L w : ℂ) = ((N : ℂ) * (#A : ℂ))⁻¹ *
      ∑ r : ZMod N, setDFT A r * setDFT L r * BohrSet.freqCharEmb r w := by
  have hN_ne : (N : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne N)
  rw [setDFT_mul_conj_sum]
  rcases A.eq_empty_or_nonempty with rfl | hA_ne
  · rw [convDensity_def]
    simp
  have hA_ne' : (#A : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hA_ne.card_pos.ne'
  rw [convDensity_def]
  push_cast
  have hsum : (∑ a ∈ A, (if -a - w ∈ L then (1 : ℂ) else 0)) =
      ∑ i ∈ A, ((if -i - w ∈ L then (1 : ℝ) else 0 : ℝ) : ℂ) :=
    Finset.sum_congr rfl fun i _ ↦ by split_ifs <;> simp
  rw [hsum]
  field_simp [hN_ne, hA_ne']

private lemma parseval_fourier_sum {N : ℕ} [NeZero N] (c : ZMod N → ℂ) :
    ∑ w : ZMod N, ‖∑ r : ZMod N, c r * BohrSet.freqCharEmb r w‖ ^ 2 =
      (N : ℝ) * ∑ r : ZMod N, ‖c r‖ ^ 2 := by
  have hC : ((∑ w : ZMod N, ‖∑ r : ZMod N, c r * BohrSet.freqCharEmb r w‖ ^ 2 : ℝ) : ℂ) =
      (N : ℂ) * ∑ r : ZMod N, c r * star (c r) := by
    have hlhs :
        ((∑ w : ZMod N, ‖∑ r : ZMod N, c r * BohrSet.freqCharEmb r w‖ ^ 2 : ℝ) : ℂ) =
        ∑ w : ZMod N, (∑ r : ZMod N, c r * BohrSet.freqCharEmb r w) *
          star (∑ s : ZMod N, c s * BohrSet.freqCharEmb s w) := by
      push_cast
      exact Finset.sum_congr rfl fun w _ ↦ by
        rw [Complex.star_def, Complex.mul_conj, Complex.normSq_eq_norm_sq]
        norm_cast
    rw [hlhs]
    conv_lhs =>
      arg 2; ext w; rw [star_sum, Finset.sum_mul]
      arg 2; ext r; rw [Finset.mul_sum]; arg 2; ext s; rw [star_mul]
    rw [Finset.sum_comm]
    have hreord :
        ∑ r : ZMod N, ∑ w : ZMod N, ∑ s : ZMod N,
          c r * BohrSet.freqCharEmb r w * (star (BohrSet.freqCharEmb s w) * star (c s)) =
        ∑ r : ZMod N, ∑ s : ZMod N, c r * star (c s) *
          ∑ w : ZMod N, BohrSet.freqCharEmb (r - s) w := by
      refine Finset.sum_congr rfl fun r _ ↦ ?_
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun s _ ↦ ?_
      rw [Finset.mul_sum]
      exact Finset.sum_congr rfl fun w _ ↦ by rw [freqCharEmb_sub_apply r s w]; ring
    rw [hreord]
    have hsum_s : ∀ r s : ZMod N, (∑ w : ZMod N, BohrSet.freqCharEmb (r - s) w) =
        if r = s then (N : ℂ) else 0 := fun r s ↦ by
      have hswap : ∀ w : ZMod N,
          BohrSet.freqCharEmb (r - s) w = BohrSet.freqCharEmb w (r - s) :=
        fun w ↦ by simp [BohrSet.freqCharEmb_apply, mul_comm]
      rw [Finset.sum_congr rfl fun w _ ↦ hswap w, sum_freqCharEmb_apply (r - s)]
      simp [sub_eq_zero]
    rw [Finset.sum_congr rfl fun r _ ↦ Finset.sum_congr rfl fun s _ ↦ by rw [hsum_s r s],
      Finset.mul_sum]
    refine Finset.sum_congr rfl fun r _ ↦ ?_
    classical
    have hterm : ∑ s : ZMod N, c r * star (c s) * (if r = s then (N : ℂ) else 0) =
        c r * star (c r) * (N : ℂ) :=
      (Finset.sum_eq_single r (fun s _ hne ↦ by simp [hne.symm])
        (fun hnr ↦ absurd (Finset.mem_univ r) hnr)).trans (by simp)
    rw [hterm, mul_comm]
  have hreal := congrArg Complex.re hC
  simp only [Complex.ofReal_re, Complex.mul_re, Complex.natCast_re, Complex.natCast_im,
    zero_mul, sub_zero] at hreal
  have hstar_sum : (∑ r : ZMod N, c r * star (c r)).re = ∑ r : ZMod N, ‖c r‖ ^ 2 := by
    rw [Complex.re_sum]
    exact Finset.sum_congr rfl fun r _ ↦ by
      rw [Complex.star_def, Complex.mul_conj, Complex.normSq_eq_norm_sq, Complex.ofReal_re]
  rwa [hstar_sum] at hreal

private lemma sum_sq_convDensity_le {N : ℕ} [NeZero N] {A L : Finset (ZMod N)}
    (hA_ne : A.Nonempty) :
    ((N : ℝ) * (#A : ℝ) ^ 2)⁻¹ * ∑ r : ZMod N, ‖setDFT A r‖ ^ 2 * ‖setDFT L r‖ ^ 2 ≤
      (#L : ℝ) := by
  have hN_pos : (0 : ℝ) < N := Nat.cast_pos.mpr (NeZero.pos N)
  have hA_pos : (0 : ℝ) < #A := Nat.cast_pos.mpr hA_ne.card_pos
  let c : ZMod N → ℂ := fun r ↦ ((N : ℂ) * (#A : ℂ))⁻¹ * setDFT A r * setDFT L r
  have hp := parseval_fourier_sum c
  have hlhs : ∑ w : ZMod N, ‖∑ r : ZMod N, c r * BohrSet.freqCharEmb r w‖ ^ 2 =
      ∑ w : ZMod N, (convDensity A L w) ^ 2 := by
    refine Finset.sum_congr rfl fun w _ ↦ ?_
    have heq : ∑ r : ZMod N, c r * BohrSet.freqCharEmb r w = (convDensity A L w : ℂ) := by
      rw [convDensity_eq_fourier A L w, Finset.mul_sum]
      exact Finset.sum_congr rfl fun r _ ↦ by dsimp only [c]; ring
    rw [heq, Complex.norm_real, Real.norm_eq_abs, sq_abs]
  have hrhs : (N : ℝ) * ∑ r : ZMod N, ‖c r‖ ^ 2 =
      ((N : ℝ) * (#A : ℝ) ^ 2)⁻¹ * ∑ r : ZMod N, ‖setDFT A r‖ ^ 2 * ‖setDFT L r‖ ^ 2 := by
    rw [Finset.mul_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun r _ ↦ ?_
    dsimp only [c]
    simp only [norm_mul, norm_inv, Complex.norm_natCast]
    field_simp [hN_pos.ne', hA_pos.ne']
  rw [hlhs, hrhs] at hp
  rw [← hp]
  calc
    ∑ w : ZMod N, (convDensity A L w) ^ 2 ≤ ∑ w : ZMod N, convDensity A L w :=
      Finset.sum_le_sum fun w _ ↦ by
        have hw := convDensity_mem_Icc (L := L) hA_ne w
        nlinarith [hw.1, hw.2]
    _ = (#L : ℝ) := sum_convDensity hA_ne

/-- The `2m`-fold iterated-difference smoothing of `convDensity A L` over tuples in
`(T₀ × T₀) ^ (2 * m)`, normalized by `(#T₀) ^ (-4 * m)`. -/
noncomputable def smoothConv {N : ℕ} (A L T₀ : Finset (ZMod N)) (m : ℕ)
    (w : ZMod N) : ℝ :=
  (#T₀ : ℝ) ^ (-(4 * (m : ℤ))) *
    ∑ u : Fin (2 * m) → T₀ × T₀,
      convDensity A L (w + ∑ i : Fin (2 * m), ((u i).1.1 - (u i).2.1))

/-- Definitional unfolding of `smoothConv`. -/
theorem smoothConv_def {N : ℕ} (A L T₀ : Finset (ZMod N)) (m : ℕ) (w : ZMod N) :
    smoothConv A L T₀ m w =
      (#T₀ : ℝ) ^ (-(4 * (m : ℤ))) *
        ∑ u : Fin (2 * m) → T₀ × T₀,
          convDensity A L (w + ∑ i : Fin (2 * m), ((u i).1.1 - (u i).2.1)) := by
  rfl

private lemma sum_freqCharEmb_iteratedSub_avg {N : ℕ} [NeZero N] (T₀ : Finset (ZMod N))
    (m : ℕ) (r : ZMod N) :
    ∑ u : Fin (2 * m) → T₀ × T₀,
        BohrSet.freqCharEmb r (∑ i : Fin (2 * m), ((u i).1.1 - (u i).2.1)) =
      ((‖setDFT T₀ r‖ ^ 2 : ℝ) : ℂ) ^ (2 * m) := by
  rw [Finset.sum_congr rfl fun u _ ↦ freqCharEmb_apply_sum r _ _]
  rw [← Fintype.prod_sum (fun (_ : Fin (2 * m)) (p : T₀ × T₀) ↦
    BohrSet.freqCharEmb r (p.1.1 - p.2.1)), Finset.prod_const, Finset.card_univ, Fintype.card_fin]
  congr 1
  rw [Fintype.sum_prod_type]
  have hsplit : ∀ a : T₀, ∑ b : T₀, BohrSet.freqCharEmb r (a.1 - b.1) =
      BohrSet.freqCharEmb r a.1 * star (setDFT T₀ r) := fun a ↦ by
    rw [setDFT_def, AddChar.charSum_def, star_sum, Finset.mul_sum,
      Finset.sum_coe_sort T₀ (fun b ↦ BohrSet.freqCharEmb r (a.1 - b))]
    exact Finset.sum_congr rfl fun b _ ↦ by
      rw [sub_eq_add_neg, AddChar.map_add_eq_mul, (BohrSet.freqCharEmb r).map_neg_eq_conj,
        ← Complex.star_def]
  rw [Finset.sum_congr rfl fun a _ ↦ hsplit a, ← Finset.sum_mul, setDFT_def, AddChar.charSum_def,
    Finset.sum_coe_sort T₀ (fun a ↦ BohrSet.freqCharEmb r a),
    Complex.star_def, Complex.mul_conj, Complex.normSq_eq_norm_sq]

/-- Parseval `L^2` shift bound for `smoothConv`: if `b` has chordal distance at most `δ_spec` on
every `(1 / 2)`-large frequency of `T₀`, then the `L^2` shift energy of `smoothConv A L T₀ m` by
`b` is at most `(δ_spec ^ 2 + 4 * (1 / 2) ^ (8 * m)) * #L`. -/
theorem sum_sq_smoothConv_shift_le {N : ℕ} [NeZero N]
    {A L T₀ : Finset (ZMod N)} (hA_ne : A.Nonempty) (hT₀_ne : T₀.Nonempty) (m : ℕ)
    {b : ZMod N} {δ_spec : ℝ}
    (hspec : ∀ r : ZMod N, (1 / 2 : ℝ) * (#T₀ : ℝ) ≤ ‖setDFT T₀ r‖ →
      ‖BohrSet.freqCharEmb r b - 1‖ ≤ δ_spec) :
    ∑ w : ZMod N, (smoothConv A L T₀ m (w + b) - smoothConv A L T₀ m w) ^ 2 ≤
      (δ_spec ^ 2 + 4 * (1 / 2 : ℝ) ^ (8 * m)) * (#L : ℝ) := by
  have hN_pos : (0 : ℝ) < N := Nat.cast_pos.mpr (NeZero.pos N)
  have hA_pos : (0 : ℝ) < #A := Nat.cast_pos.mpr hA_ne.card_pos
  have hT₀_pos : (0 : ℝ) < #T₀ := Nat.cast_pos.mpr hT₀_ne.card_pos
  let K_T : ZMod N → ℝ := fun r ↦ (‖setDFT T₀ r‖ / (#T₀ : ℝ)) ^ (4 * m)
  let c : ZMod N → ℂ := fun r ↦
    ((N : ℂ) * (#A : ℂ))⁻¹ * setDFT A r * setDFT L r * (K_T r : ℂ) *
      (BohrSet.freqCharEmb r b - 1)
  have hfour : ∀ w : ZMod N, (smoothConv A L T₀ m w : ℂ) =
      ((N : ℂ) * (#A : ℂ))⁻¹ *
        ∑ r : ZMod N, setDFT A r * setDFT L r * (K_T r : ℂ) * BohrSet.freqCharEmb r w := fun w ↦ by
    rw [smoothConv_def]
    push_cast
    rw [Finset.sum_congr rfl fun u _ ↦ convDensity_eq_fourier A L _,
      ← Finset.mul_sum, Finset.sum_comm, mul_left_comm, Finset.mul_sum]
    congr 1
    refine Finset.sum_congr rfl fun r _ ↦ ?_
    have hstep : ∀ u : Fin (2 * m) → T₀ × T₀,
        setDFT A r * setDFT L r *
          BohrSet.freqCharEmb r (w + ∑ i : Fin (2 * m), ((u i).1.1 - (u i).2.1)) =
        (setDFT A r * setDFT L r * BohrSet.freqCharEmb r w) *
          BohrSet.freqCharEmb r (∑ i : Fin (2 * m), ((u i).1.1 - (u i).2.1)) := fun u ↦ by
      rw [AddChar.map_add_eq_mul]
      ring
    rw [Finset.sum_congr rfl fun u _ ↦ hstep u, ← Finset.mul_sum, sum_freqCharEmb_iteratedSub_avg]
    have hK_eq : (#T₀ : ℂ) ^ (-(4 * (m : ℤ))) * ((‖setDFT T₀ r‖ ^ 2 : ℝ) : ℂ) ^ (2 * m) =
        (K_T r : ℂ) := by
      dsimp only [K_T]
      push_cast
      rw [div_pow, ← pow_mul, show 2 * (2 * m) = 4 * m by omega, zpow_neg,
        show (4 * (m : ℤ)) = ((4 * m : ℕ) : ℤ) by push_cast; ring, zpow_natCast,
        div_eq_mul_inv, mul_comm]
    linear_combination (setDFT A r * setDFT L r * BohrSet.freqCharEmb r w) * hK_eq
  have hdiff : ∀ w : ZMod N,
      ((smoothConv A L T₀ m (w + b) - smoothConv A L T₀ m w : ℝ) : ℂ) =
        ∑ r : ZMod N, c r * BohrSet.freqCharEmb r w := fun w ↦ by
    push_cast
    rw [hfour (w + b), hfour w, ← mul_sub, ← Finset.sum_sub_distrib, Finset.mul_sum]
    refine Finset.sum_congr rfl fun r _ ↦ ?_
    dsimp only [c]
    rw [AddChar.map_add_eq_mul]
    ring
  have hp := parseval_fourier_sum c
  have hlhs : ∑ w : ZMod N, ‖∑ r : ZMod N, c r * BohrSet.freqCharEmb r w‖ ^ 2 =
      ∑ w : ZMod N, (smoothConv A L T₀ m (w + b) - smoothConv A L T₀ m w) ^ 2 :=
    Finset.sum_congr rfl fun w _ ↦ by
      rw [← hdiff w, Complex.norm_real, Real.norm_eq_abs, sq_abs]
  have hrhs : (N : ℝ) * ∑ r : ZMod N, ‖c r‖ ^ 2 =
      ((N : ℝ) * (#A : ℝ) ^ 2)⁻¹ * ∑ r : ZMod N,
        ‖setDFT A r‖ ^ 2 * ‖setDFT L r‖ ^ 2 * (K_T r) ^ 2 *
          ‖BohrSet.freqCharEmb r b - 1‖ ^ 2 := by
    rw [Finset.mul_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun r _ ↦ ?_
    dsimp only [c]
    simp only [norm_mul, norm_inv, Complex.norm_natCast, Complex.norm_real, Real.norm_eq_abs]
    rw [abs_of_nonneg (by dsimp only [K_T]; positivity)]
    field_simp [hN_pos.ne', hA_pos.ne']
  rw [hlhs, hrhs] at hp
  rw [hp]
  have hpt : ∀ r : ZMod N,
      ‖setDFT A r‖ ^ 2 * ‖setDFT L r‖ ^ 2 * (K_T r) ^ 2 * ‖BohrSet.freqCharEmb r b - 1‖ ^ 2 ≤
        (δ_spec ^ 2 + 4 * (1 / 2 : ℝ) ^ (8 * m)) * (‖setDFT A r‖ ^ 2 * ‖setDFT L r‖ ^ 2) := by
    intro r
    have hK_le1 : (K_T r) ^ 2 ≤ 1 := by
      have hpow := pow_le_one₀ (div_nonneg (norm_nonneg _) hT₀_pos.le)
        ((div_le_one hT₀_pos).mpr (norm_setDFT_le_card T₀ r)) (n := 4 * m)
      dsimp only [K_T]
      nlinarith [pow_nonneg (div_nonneg (norm_nonneg (setDFT T₀ r)) hT₀_pos.le) (4 * m)]
    have hb_le4 : ‖BohrSet.freqCharEmb r b - 1‖ ^ 2 ≤ 4 := by
      have h1 : ‖BohrSet.freqCharEmb r b - 1‖ ≤ 2 :=
        (norm_sub_le _ _).trans_eq (by
          rw [(BohrSet.freqCharEmb r).norm_apply, norm_one]; norm_num)
      nlinarith [norm_nonneg (BohrSet.freqCharEmb r b - 1)]
    have hcomb : (K_T r) ^ 2 * ‖BohrSet.freqCharEmb r b - 1‖ ^ 2 ≤
        δ_spec ^ 2 + 4 * (1 / 2 : ℝ) ^ (8 * m) := by
      by_cases hr : (1 / 2 : ℝ) * (#T₀ : ℝ) ≤ ‖setDFT T₀ r‖
      · have hsq : ‖BohrSet.freqCharEmb r b - 1‖ ^ 2 ≤ δ_spec ^ 2 :=
          sq_le_sq' (by linarith [norm_nonneg (BohrSet.freqCharEmb r b - 1), hspec r hr])
            (hspec r hr)
        have h1 := mul_le_mul hK_le1 hsq (sq_nonneg _) zero_le_one
        linarith [show 0 ≤ 4 * (1 / 2 : ℝ) ^ (8 * m) by positivity]
      · push Not at hr
        have hK_sq : (K_T r) ^ 2 ≤ (1 / 2 : ℝ) ^ (8 * m) := by
          dsimp only [K_T]
          rw [← pow_mul, show 4 * m * 2 = 8 * m by omega]
          exact pow_le_pow_left₀ (div_nonneg (norm_nonneg _) hT₀_pos.le)
            ((div_le_iff₀ hT₀_pos).mpr (by linarith)) (8 * m)
        have h1 := mul_le_mul hK_sq hb_le4 (sq_nonneg _) (by positivity)
        linarith [sq_nonneg δ_spec]
    have hmul := mul_le_mul_of_nonneg_left hcomb
      (by positivity : 0 ≤ ‖setDFT A r‖ ^ 2 * ‖setDFT L r‖ ^ 2)
    linarith [mul_comm (‖setDFT A r‖ ^ 2 * ‖setDFT L r‖ ^ 2)
      (δ_spec ^ 2 + 4 * (1 / 2 : ℝ) ^ (8 * m))]
  calc
    ((N : ℝ) * (#A : ℝ) ^ 2)⁻¹ *
        ∑ r : ZMod N, ‖setDFT A r‖ ^ 2 * ‖setDFT L r‖ ^ 2 * (K_T r) ^ 2 *
          ‖BohrSet.freqCharEmb r b - 1‖ ^ 2
      ≤ ((N : ℝ) * (#A : ℝ) ^ 2)⁻¹ *
          ((δ_spec ^ 2 + 4 * (1 / 2 : ℝ) ^ (8 * m)) *
            ∑ r : ZMod N, ‖setDFT A r‖ ^ 2 * ‖setDFT L r‖ ^ 2) := by
        refine mul_le_mul_of_nonneg_left ?_ (by positivity)
        rw [Finset.mul_sum]
        exact Finset.sum_le_sum fun r _ ↦ hpt r
    _ ≤ (δ_spec ^ 2 + 4 * (1 / 2 : ℝ) ^ (8 * m)) * (#L : ℝ) := by
        rw [show ((N : ℝ) * (#A : ℝ) ^ 2)⁻¹ * ((δ_spec ^ 2 + 4 * (1 / 2 : ℝ) ^ (8 * m)) *
            ∑ r : ZMod N, ‖setDFT A r‖ ^ 2 * ‖setDFT L r‖ ^ 2) =
            (δ_spec ^ 2 + 4 * (1 / 2 : ℝ) ^ (8 * m)) * (((N : ℝ) * (#A : ℝ) ^ 2)⁻¹ *
              ∑ r : ZMod N, ‖setDFT A r‖ ^ 2 * ‖setDFT L r‖ ^ 2) by ring]
        exact mul_le_mul_of_nonneg_left (sum_sq_convDensity_le hA_ne) (by positivity)

/-- Convexity bound comparing `smoothConv A L T₀ m` to `convDensity A L` in `L^{2p}` whenever every
`t ∈ iteratedSub T₀ (2 * m)` is an `L^{2p}` almost-period of `convDensity A L`. -/
theorem sum_pow_smoothConv_sub_convDensity_le {N : ℕ} [NeZero N]
    {A L T₀ : Finset (ZMod N)} (hT₀_ne : T₀.Nonempty) {m p : ℕ} {ε₁ : ℝ}
    (hstep : ∀ t ∈ iteratedSub T₀ (2 * m),
      ∑ w : ZMod N, (convDensity A L (w + t) - convDensity A L w) ^ (2 * p) ≤
        2 * (ε₁ / 2) ^ (2 * p) * (#L : ℝ)) :
    ∑ w : ZMod N, (smoothConv A L T₀ m w - convDensity A L w) ^ (2 * p) ≤
      2 * (ε₁ / 2) ^ (2 * p) * (#L : ℝ) := by
  let U : Finset (Fin (2 * m) → T₀ × T₀) := Finset.univ
  have hT₀_pos : (0 : ℝ) < #T₀ := Nat.cast_pos.mpr hT₀_ne.card_pos
  have hcardU : (#U : ℝ) = (#T₀ : ℝ) ^ (4 * m) := by
    simp [U, Fintype.card_pi, mul_pow, ← pow_add, show 2 * m + 2 * m = 4 * m by omega]
  have hU_pos : (0 : ℝ) < #U := by rw [hcardU]; positivity
  have hwt : (#T₀ : ℝ) ^ (-(4 * (m : ℤ))) = (#U : ℝ)⁻¹ := by
    rw [hcardU, ← zpow_natCast, zpow_neg]
    simp [mul_comm]
  have hsum_w : ∀ w : ZMod N, (smoothConv A L T₀ m w - convDensity A L w) ^ (2 * p) ≤
      (#U : ℝ)⁻¹ * ∑ u ∈ U,
        (convDensity A L (w + ∑ i : Fin (2 * m), ((u i).1.1 - (u i).2.1)) -
          convDensity A L w) ^ (2 * p) := fun w ↦ by
    have hexpr : smoothConv A L T₀ m w - convDensity A L w =
        ∑ u ∈ U, (#U : ℝ)⁻¹ *
          (convDensity A L (w + ∑ i : Fin (2 * m), ((u i).1.1 - (u i).2.1)) -
            convDensity A L w) := by
      symm
      simp_rw [mul_sub]
      rw [Finset.sum_sub_distrib, ← Finset.mul_sum, Finset.sum_const, nsmul_eq_mul,
        ← mul_assoc, mul_inv_cancel₀ hU_pos.ne', one_mul, smoothConv_def, hwt]
    have hdiff_eq : |smoothConv A L T₀ m w - convDensity A L w| ≤
        (#U : ℝ)⁻¹ * ∑ u ∈ U,
          |convDensity A L (w + ∑ i : Fin (2 * m), ((u i).1.1 - (u i).2.1)) -
            convDensity A L w| := by
      rw [hexpr, Finset.mul_sum]
      refine (Finset.abs_sum_le_sum_abs _ _).trans_eq (Finset.sum_congr rfl fun u _ ↦ ?_)
      rw [abs_mul, abs_of_nonneg (inv_nonneg.mpr hU_pos.le)]
    have hjensen := (convexOn_pow (2 * p)).map_sum_le (t := U) (w := fun _ ↦ (#U : ℝ)⁻¹)
      (p := fun u ↦ |convDensity A L (w + ∑ i : Fin (2 * m), ((u i).1.1 - (u i).2.1)) -
        convDensity A L w|)
      (fun _ _ ↦ inv_nonneg.mpr hU_pos.le)
      (by rw [Finset.sum_const, nsmul_eq_mul, mul_inv_cancel₀ hU_pos.ne'])
      (fun _ _ ↦ abs_nonneg _)
    simp only [smul_eq_mul, ← Finset.mul_sum, Even.pow_abs (even_two_mul p)] at hjensen
    exact ((Even.pow_abs (even_two_mul p) _).symm.trans_le
      (pow_le_pow_left₀ (abs_nonneg _) hdiff_eq (2 * p))).trans hjensen
  calc
    ∑ w : ZMod N, (smoothConv A L T₀ m w - convDensity A L w) ^ (2 * p)
      ≤ ∑ w : ZMod N, (#U : ℝ)⁻¹ * ∑ u ∈ U,
          (convDensity A L (w + ∑ i : Fin (2 * m), ((u i).1.1 - (u i).2.1)) -
            convDensity A L w) ^ (2 * p) := Finset.sum_le_sum fun w _ ↦ hsum_w w
    _ = (#U : ℝ)⁻¹ * ∑ u ∈ U, ∑ w : ZMod N,
          (convDensity A L (w + ∑ i : Fin (2 * m), ((u i).1.1 - (u i).2.1)) -
            convDensity A L w) ^ (2 * p) := by rw [← Finset.mul_sum, Finset.sum_comm]
    _ ≤ (#U : ℝ)⁻¹ * ∑ _u ∈ U, 2 * (ε₁ / 2) ^ (2 * p) * (#L : ℝ) :=
        mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun u _ ↦
          hstep _ (sum_sub_mem_iteratedSub (2 * m) u)) (inv_nonneg.mpr hU_pos.le)
    _ = 2 * (ε₁ / 2) ^ (2 * p) * (#L : ℝ) := by simp [hU_pos.ne']

end FourierAndParseval

/-! ### 2. Smooth Relative Chang's Lemma and Maximal Dissociated Spectrum -/

section RelativeChang

private noncomputable def iterConv {N : ℕ} (S : Finset (ZMod N)) : ℕ → ZMod N → ℝ
  | 0, x => if x = 0 then 1 else 0
  | n + 1, x => (#S : ℝ)⁻¹ * ∑ s ∈ S, iterConv S n (x - s)

private lemma iterConv_nonneg {N : ℕ} (S : Finset (ZMod N)) :
    ∀ (n : ℕ) (x : ZMod N), 0 ≤ iterConv S n x
  | 0, x => by dsimp only [iterConv]; split_ifs <;> norm_num
  | n + 1, x =>
    mul_nonneg (inv_nonneg.mpr (Nat.cast_nonneg _))
      (Finset.sum_nonneg fun s _ ↦ iterConv_nonneg S n (x - s))

private lemma sum_iterConv {N : ℕ} [NeZero N] {S : Finset (ZMod N)} (hS : S.Nonempty) :
    ∀ n : ℕ, ∑ x : ZMod N, iterConv S n x = 1
  | 0 => by simp [iterConv]
  | n + 1 => by
    have hS_pos : (0 : ℝ) < #S := Nat.cast_pos.mpr hS.card_pos
    simp only [iterConv, ← Finset.mul_sum]
    rw [Finset.sum_comm]
    have hinner : ∀ s : ZMod N, ∑ x : ZMod N, iterConv S n (x - s) = 1 := fun s ↦
      (Fintype.sum_equiv (Equiv.subRight s) (fun x ↦ iterConv S n (x - s))
        (fun u ↦ iterConv S n u) (fun _ ↦ rfl)).trans (sum_iterConv hS n)
    simp [hinner, hS_pos.ne']

private lemma iterConv_support_dilate {N : ℕ} [NeZero N] (Bstar : BohrSet N) :
    ∀ (n : ℕ) {x : ZMod N}, iterConv Bstar.carrier n x ≠ 0 →
      x ∈ (Bstar.dilate (n : ℝ)).carrier
  | 0, x, hx => by
    dsimp only [iterConv] at hx
    have hx0 : x = 0 := by by_contra hne; simp [hne] at hx
    subst hx0
    simp
  | n + 1, x, hx => by
    dsimp only [iterConv] at hx
    obtain ⟨s, hs, hns⟩ := Finset.exists_ne_zero_of_sum_ne_zero (right_ne_zero_of_mul hx)
    have hadd := Bstar.mem_dilate_add (Nat.cast_nonneg n) zero_le_one
      (iterConv_support_dilate Bstar n hns) (by simpa [BohrSet.dilate_one] using hs)
    rwa [show x - s + s = x by ring, ← Nat.cast_add_one] at hadd

private lemma sum_iterConv_mul_freqCharEmb {N : ℕ} [NeZero N] (S : Finset (ZMod N))
    (r : ZMod N) :
    ∀ n : ℕ, ∑ x : ZMod N, (iterConv S n x : ℂ) * BohrSet.freqCharEmb r x =
      ((#S : ℂ)⁻¹ * setDFT S r) ^ n
  | 0 => by
    rw [Finset.sum_eq_single 0 (fun x _ hx ↦ by simp [iterConv, hx]) (by simp)]
    simp [iterConv]
  | n + 1 => by
    simp only [iterConv]
    push_cast
    simp_rw [Finset.mul_sum, Finset.sum_mul]
    rw [Finset.sum_comm]
    have hinner : ∀ s ∈ S,
        ∑ x : ZMod N, (#S : ℂ)⁻¹ * (iterConv S n (x - s) : ℂ) * BohrSet.freqCharEmb r x =
          ((#S : ℂ)⁻¹ * BohrSet.freqCharEmb r s) * ((#S : ℂ)⁻¹ * setDFT S r) ^ n := fun s _ ↦ by
      have hterm : ∀ x : ZMod N,
          (#S : ℂ)⁻¹ * (iterConv S n (x - s) : ℂ) * BohrSet.freqCharEmb r x =
            ((#S : ℂ)⁻¹ * BohrSet.freqCharEmb r s) *
              ((iterConv S n (x - s) : ℂ) * BohrSet.freqCharEmb r (x - s)) := fun x ↦ by
        have hadd : BohrSet.freqCharEmb r x =
            BohrSet.freqCharEmb r s * BohrSet.freqCharEmb r (x - s) := by
          rw [← AddChar.map_add_eq_mul, show s + (x - s) = x by ring]
        rw [hadd]
        ring
      rw [Finset.sum_congr rfl fun x _ ↦ hterm x, ← Finset.mul_sum]
      congr 1
      exact (Fintype.sum_equiv (Equiv.subRight s)
        (fun x ↦ (iterConv S n (x - s) : ℂ) * BohrSet.freqCharEmb r (x - s))
        (fun u ↦ (iterConv S n u : ℂ) * BohrSet.freqCharEmb r u)
        (fun _ ↦ rfl)).trans (sum_iterConv_mul_freqCharEmb S r n)
    rw [Finset.sum_congr rfl hinner, ← Finset.sum_mul, ← Finset.mul_sum,
      show ∑ s ∈ S, BohrSet.freqCharEmb r s = setDFT S r by rw [setDFT_def, AddChar.charSum_def],
      pow_succ']

private noncomputable def smoothWeight {N : ℕ} [NeZero N] (S' S : Finset (ZMod N)) (n : ℕ)
    (y : ZMod N) : ℝ :=
  ∑ x : ZMod N, iterConv S n x * (if y - x ∈ S' then 1 else 0)

private lemma smoothWeight_eq_one {N : ℕ} [NeZero N] {S' S : Finset (ZMod N)} (hS : S.Nonempty)
    {n : ℕ} {y : ZMod N} (hy : ∀ x : ZMod N, iterConv S n x ≠ 0 → y - x ∈ S') :
    smoothWeight S' S n y = 1 := by
  dsimp only [smoothWeight]
  have hterm : ∀ x : ZMod N,
      iterConv S n x * (if y - x ∈ S' then (1 : ℝ) else 0) = iterConv S n x := fun x ↦ by
    by_cases hx0 : iterConv S n x = 0 <;> simp [hx0, hy]
  rw [Finset.sum_congr rfl fun x _ ↦ hterm x]
  exact sum_iterConv hS n

private lemma sum_smoothWeight_mul_freqCharEmb {N : ℕ} [NeZero N]
    (S' S : Finset (ZMod N)) (n : ℕ) (r : ZMod N) :
    ∑ y : ZMod N, (smoothWeight S' S n y : ℂ) * BohrSet.freqCharEmb r y =
      ((#S : ℂ)⁻¹ * setDFT S r) ^ n * setDFT S' r := by
  dsimp only [smoothWeight]
  push_cast
  simp_rw [Finset.sum_mul]
  rw [Finset.sum_comm]
  have hinner : ∀ x : ZMod N,
      ∑ y : ZMod N, (iterConv S n x : ℂ) * ((if y - x ∈ S' then (1 : ℝ) else 0 : ℝ) : ℂ) *
          BohrSet.freqCharEmb r y =
        ((iterConv S n x : ℂ) * BohrSet.freqCharEmb r x) * setDFT S' r := fun x ↦ by
    have hterm : ∀ y : ZMod N,
        (iterConv S n x : ℂ) * ((if y - x ∈ S' then (1 : ℝ) else 0 : ℝ) : ℂ) *
            BohrSet.freqCharEmb r y =
          ((iterConv S n x : ℂ) * BohrSet.freqCharEmb r x) *
            ((if y - x ∈ S' then (1 : ℂ) else 0) * BohrSet.freqCharEmb r (y - x)) := fun y ↦ by
      have hite : ((if y - x ∈ S' then (1 : ℝ) else 0 : ℝ) : ℂ) =
          if y - x ∈ S' then (1 : ℂ) else 0 := by split_ifs <;> simp
      have hadd : BohrSet.freqCharEmb r y =
          BohrSet.freqCharEmb r x * BohrSet.freqCharEmb r (y - x) := by
        rw [← AddChar.map_add_eq_mul, show x + (y - x) = y by ring]
      rw [hite, hadd]
      ring
    rw [Finset.sum_congr rfl fun y _ ↦ hterm y, ← Finset.mul_sum]
    congr 1
    rw [Fintype.sum_equiv (Equiv.subRight x)
      (fun y ↦ (if y - x ∈ S' then (1 : ℂ) else 0) * BohrSet.freqCharEmb r (y - x))
      (fun u ↦ (if u ∈ S' then (1 : ℂ) else 0) * BohrSet.freqCharEmb r u) (fun _ ↦ rfl),
      setDFT_def, AddChar.charSum_def]
    simp only [ite_mul, one_mul, zero_mul, ← Finset.sum_filter]
    congr 1
    ext u
    simp
  rw [Finset.sum_congr rfl fun x _ ↦ hinner x, ← Finset.sum_mul, sum_iterConv_mul_freqCharEmb]

/-- **Smooth relative Chang's lemma**: if `T₀ - Bstar_{2 * k_c} ⊆ S'` and `v : Fin M → ZMod N`
with `M ≤ k_c` lies in the `θ`-large spectrum of `T₀` and is `{-1, 0, 1}`-dissociated modulo the
`(1 / 4)`-large spectrum of `Bstar`, then `M ≤ 8 * θ⁻¹ ^ 2 * Real.log (2 * #S' / #T₀)`. -/
theorem relative_chang_bound_smooth {N : ℕ} [NeZero N]
    {Bstar : BohrSet N} {T₀ S' : Finset (ZMod N)} (hT₀_ne : T₀.Nonempty)
    {k_c : ℕ}
    (hsupp : ∀ y ∈ T₀, ∀ x : ZMod N,
      x ∈ (Bstar.dilate ((2 * k_c : ℕ) : ℝ)).carrier → y - x ∈ S')
    {θ : ℝ} (hθ_pos : 0 < θ) (hθ_le : θ ≤ 1)
    {M : ℕ} (hMk : M ≤ k_c) (v : Fin M → ZMod N)
    (hv_spec : ∀ i : Fin M, θ * (#T₀ : ℝ) ≤ ‖setDFT T₀ (v i)‖)
    (hdissoc : ∀ ε : Fin M → ℤ, (∀ i, ε i ∈ ({-1, 0, 1} : Set ℤ)) →
      (1 / 4 : ℝ) * (#Bstar.carrier : ℝ) ≤
        ‖setDFT Bstar.carrier (∑ i : Fin M, (ε i : ZMod N) * v i)‖ →
      ∀ i : Fin M, ε i = 0) :
    (M : ℝ) ≤ 8 * θ⁻¹ ^ 2 * Real.log (2 * (#S' : ℝ) / (#T₀ : ℝ)) := by
  classical
  have hT₀_pos : (0 : ℝ) < #T₀ := Nat.cast_pos.mpr hT₀_ne.card_pos
  have hT₀_sub : T₀ ⊆ S' := fun y hy ↦ by
    simpa using hsupp y hy 0 (Bstar.dilate _).zero_mem_carrier
  have hT₀_le_S' : (#T₀ : ℝ) ≤ (#S' : ℝ) := Nat.cast_le.mpr (Finset.card_le_card hT₀_sub)
  rcases Nat.eq_zero_or_pos M with rfl | _
  · have h2 : (1 : ℝ) ≤ 2 * (#S' : ℝ) / (#T₀ : ℝ) := by rw [one_le_div hT₀_pos]; linarith
    simpa using mul_nonneg (by positivity : 0 ≤ 8 * θ⁻¹ ^ 2) (Real.log_nonneg h2)
  have hBstar_pos : (0 : ℝ) < #Bstar.carrier := Nat.cast_pos.mpr Bstar.card_carrier_pos
  let r₀ : ℝ := θ / 4
  have hr₀_pos : 0 < r₀ := by dsimp only [r₀]; positivity
  let u : Fin M → ℂ := fun i ↦ (‖setDFT T₀ (v i)‖ : ℂ) / setDFT T₀ (v i)
  have hu_norm : ∀ i : Fin M, ‖u i‖ = 1 := fun i ↦ by
    have hz_pos : 0 < ‖setDFT T₀ (v i)‖ := (mul_pos hθ_pos hT₀_pos).trans_le (hv_spec i)
    dsimp only [u]
    rw [norm_div, Complex.norm_real, norm_norm, div_self hz_pos.ne']
  have hu_dft : ∀ i : Fin M, (u i * setDFT T₀ (v i)).re = ‖setDFT T₀ (v i)‖ := fun i ↦ by
    have hz_pos : 0 < ‖setDFT T₀ (v i)‖ := (mul_pos hθ_pos hT₀_pos).trans_le (hv_spec i)
    dsimp only [u]
    rw [div_mul_cancel₀ _ (norm_ne_zero_iff.mp hz_pos.ne'), Complex.ofReal_re]
  let φ : Fin M → ZMod N → ℝ := fun i y ↦ (u i * BohrSet.freqCharEmb (v i) y).re
  have hφ_abs : ∀ i y, |φ i y| ≤ 1 := fun i y ↦
    (Complex.abs_re_le_norm _).trans_eq (by
      rw [norm_mul, hu_norm i, (BohrSet.freqCharEmb (v i)).norm_apply, mul_one])
  have hφ_sum_T₀ : ∀ i : Fin M, ∑ y ∈ T₀, φ i y = ‖setDFT T₀ (v i)‖ := fun i ↦ by
    dsimp only [φ]
    rw [← Complex.re_sum, ← Finset.mul_sum, ← AddChar.charSum_def, ← setDFT_def]
    exact hu_dft i
  let P : ZMod N → ℝ := fun y ↦ ∏ i : Fin M, (1 + r₀ * φ i y)
  have hP_pos : ∀ y, 0 < P y := fun y ↦ Finset.prod_pos fun i _ ↦ by
    have h1 := (abs_le.mp (hφ_abs i y)).1
    dsimp only [r₀]
    nlinarith
  have hP_lb_pt : ∀ y : ZMod N,
      Real.exp (r₀ * (∑ i : Fin M, φ i y) - 2 * (M : ℝ) * r₀ ^ 2) ≤ P y := fun y ↦ by
    have hexp_eq :
        Real.exp (r₀ * (∑ i : Fin M, φ i y) - 2 * (M : ℝ) * r₀ ^ 2) =
          ∏ i : Fin M, Real.exp (r₀ * φ i y - 2 * r₀ ^ 2) := by
      rw [← Real.exp_sum]
      congr 1
      rw [Finset.sum_sub_distrib, ← Finset.mul_sum, Finset.sum_const, Finset.card_univ,
        Fintype.card_fin, nsmul_eq_mul]
      ring
    rw [hexp_eq]
    dsimp only [P]
    gcongr with i _
    have hφ_sq : (φ i y) ^ 2 ≤ 1 := by
      have hb := abs_le.mp (hφ_abs i y)
      nlinarith [hb.1, hb.2]
    have hsq : (r₀ * φ i y) ^ 2 ≤ r₀ ^ 2 := by rw [mul_pow]; nlinarith [sq_nonneg r₀]
    have hhalf : -1 / 2 ≤ r₀ * φ i y := by
      have h1 := (abs_le.mp (hφ_abs i y)).1
      dsimp only [r₀]
      nlinarith
    exact (Real.exp_le_exp.mpr (by linarith)).trans (exp_sub_two_sq_le_one_add hhalf)
  have hjensen : (#T₀ : ℝ) * Real.exp ((M : ℝ) * θ ^ 2 / 8) ≤ ∑ y ∈ T₀, P y := by
    let p_fn : ZMod N → ℝ := fun y ↦ r₀ * (∑ i : Fin M, φ i y) - 2 * (M : ℝ) * r₀ ^ 2
    have hcv := convexOn_exp.map_sum_le (t := T₀) (w := fun _ ↦ (#T₀ : ℝ)⁻¹) (p := p_fn)
      (fun _ _ ↦ inv_nonneg.mpr hT₀_pos.le)
      (by rw [Finset.sum_const, nsmul_eq_mul, mul_inv_cancel₀ hT₀_pos.ne'])
      (fun _ _ ↦ Set.mem_univ _)
    simp only [smul_eq_mul, ← Finset.mul_sum] at hcv
    have hexp_avg : (M : ℝ) * θ ^ 2 / 8 ≤ (#T₀ : ℝ)⁻¹ * ∑ y ∈ T₀, p_fn y := by
      have heq : (#T₀ : ℝ)⁻¹ * ∑ y ∈ T₀, p_fn y =
          r₀ * ∑ i : Fin M, ((#T₀ : ℝ)⁻¹ * ∑ y ∈ T₀, φ i y) - 2 * (M : ℝ) * r₀ ^ 2 := by
        dsimp only [p_fn]
        rw [Finset.sum_sub_distrib, ← Finset.mul_sum, Finset.sum_comm, Finset.sum_const,
          nsmul_eq_mul, mul_sub]
        have h1 : (#T₀ : ℝ)⁻¹ * (r₀ * ∑ x : Fin M, ∑ y ∈ T₀, φ x y) =
            r₀ * ∑ i : Fin M, (#T₀ : ℝ)⁻¹ * ∑ y ∈ T₀, φ i y := by
          rw [Finset.mul_sum, Finset.mul_sum, Finset.mul_sum]
          exact Finset.sum_congr rfl fun i _ ↦ by ring
        have h2 : (#T₀ : ℝ)⁻¹ * ((#T₀ : ℝ) * (2 * (M : ℝ) * r₀ ^ 2)) =
            2 * (M : ℝ) * r₀ ^ 2 := by
          field_simp [hT₀_pos.ne']
        rw [h1, h2]
      rw [heq]
      have hterm : ∑ i : Fin M, θ ≤ ∑ i : Fin M, (#T₀ : ℝ)⁻¹ * ∑ y ∈ T₀, φ i y :=
        Finset.sum_le_sum fun i _ ↦ by
          rw [hφ_sum_T₀ i, inv_mul_eq_div, le_div_iff₀ hT₀_pos]
          exact hv_spec i
      have hsum_θ : (M : ℝ) * θ = ∑ _i : Fin M, θ := by simp
      have hm := mul_le_mul_of_nonneg_left (hsum_θ.trans_le hterm) hr₀_pos.le
      dsimp only [r₀] at hm ⊢
      linarith
    have hmul := mul_le_mul_of_nonneg_left (((Real.exp_le_exp.mpr hexp_avg).trans hcv).trans
      (mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun y _ ↦ hP_lb_pt y)
        (inv_nonneg.mpr hT₀_pos.le))) hT₀_pos.le
    rwa [← mul_assoc, mul_inv_cancel₀ hT₀_pos.ne', one_mul] at hmul
  let w : ZMod N → ℝ := smoothWeight S' Bstar.carrier (2 * k_c)
  have hT₀_le_tot : ∑ y ∈ T₀, P y ≤ ∑ y : ZMod N, w y * P y := by
    have hw_T₀ : ∀ y ∈ T₀, w y = 1 := fun y hy ↦
      smoothWeight_eq_one Bstar.carrier_nonempty fun x hx ↦
        hsupp y hy x (iterConv_support_dilate Bstar (2 * k_c) hx)
    calc
      ∑ y ∈ T₀, P y = ∑ y ∈ T₀, w y * P y :=
        Finset.sum_congr rfl fun y hy ↦ by rw [hw_T₀ y hy, one_mul]
      _ ≤ ∑ y : ZMod N, w y * P y :=
        Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ T₀) fun y _ _ ↦
          mul_nonneg (Finset.sum_nonneg fun x _ ↦
            mul_nonneg (iterConv_nonneg _ _ x) (by split_ifs <;> norm_num)) (hP_pos y).le
  let εVal : Fin 3 → ℤ := fun j ↦ if j = 0 then 0 else if j = 1 then 1 else -1
  let coeff3 : Fin M → Fin 3 → ℂ := fun i j ↦
    if j = 0 then 1
    else if j = 1 then ((r₀ / 2 : ℝ) : ℂ) * u i
    else ((r₀ / 2 : ℝ) : ℂ) * star (u i)
  have hP_exp : ∀ y : ZMod N, (P y : ℂ) =
      ∑ σ : Fin M → Fin 3, (∏ i : Fin M, coeff3 i (σ i)) *
        BohrSet.freqCharEmb (∑ i : Fin M, (εVal (σ i) : ZMod N) * v i) y := fun y ↦ by
    dsimp only [P]
    push_cast
    have hfac : ∀ i : Fin M, (1 + (r₀ : ℂ) * (φ i y : ℂ)) =
        ∑ j : Fin 3, coeff3 i j * BohrSet.freqCharEmb ((εVal j : ZMod N) * v i) y := fun i ↦ by
      rw [Fin.sum_univ_three]
      have hre : (2 : ℂ) * (φ i y : ℂ) =
          u i * BohrSet.freqCharEmb (v i) y + star (u i) * BohrSet.freqCharEmb (-v i) y := by
        dsimp only [φ]
        have hc := (Complex.add_conj (u i * BohrSet.freqCharEmb (v i) y)).symm
        rw [← Complex.star_def, star_mul, ← freqCharEmb_neg_apply,
          mul_comm (BohrSet.freqCharEmb (-v i) y)] at hc
        push_cast at hc
        exact hc
      have h1 : coeff3 i 0 * BohrSet.freqCharEmb ((εVal 0 : ZMod N) * v i) y = 1 := by
        simp [coeff3, εVal]
      have h2 : coeff3 i 1 * BohrSet.freqCharEmb ((εVal 1 : ZMod N) * v i) y =
          ((r₀ / 2 : ℝ) : ℂ) * (u i * BohrSet.freqCharEmb (v i) y) := by
        simp [coeff3, εVal, mul_assoc]
      have h3 : coeff3 i 2 * BohrSet.freqCharEmb ((εVal 2 : ZMod N) * v i) y =
          ((r₀ / 2 : ℝ) : ℂ) * (star (u i) * BohrSet.freqCharEmb (-v i) y) := by
        simp [coeff3, εVal, mul_assoc]
      rw [h1, h2, h3]
      push_cast
      linear_combination ((r₀ : ℂ) / 2) * hre
    rw [Finset.prod_congr rfl fun i _ ↦ hfac i,
      Fintype.prod_sum (fun i j ↦ coeff3 i j * BohrSet.freqCharEmb ((εVal j : ZMod N) * v i) y)]
    refine Finset.sum_congr rfl fun σ _ ↦ ?_
    rw [Finset.prod_mul_distrib, freqCharEmb_sum_apply]
  have hsum_wP_eq : ((∑ y : ZMod N, w y * P y : ℝ) : ℂ) =
      ∑ σ : Fin M → Fin 3, (∏ i : Fin M, coeff3 i (σ i)) *
        (((#Bstar.carrier : ℂ)⁻¹ *
            setDFT Bstar.carrier (∑ i : Fin M, (εVal (σ i) : ZMod N) * v i)) ^ (2 * k_c) *
          setDFT S' (∑ i : Fin M, (εVal (σ i) : ZMod N) * v i)) := by
    push_cast
    rw [Finset.sum_congr rfl fun y _ ↦ by rw [hP_exp y, Finset.mul_sum], Finset.sum_comm]
    refine Finset.sum_congr rfl fun σ _ ↦ ?_
    have hstep : ∀ y : ZMod N, (w y : ℂ) * ((∏ i : Fin M, coeff3 i (σ i)) *
        BohrSet.freqCharEmb (∑ i : Fin M, (εVal (σ i) : ZMod N) * v i) y) =
        (∏ i : Fin M, coeff3 i (σ i)) *
          ((w y : ℂ) * BohrSet.freqCharEmb (∑ i : Fin M, (εVal (σ i) : ZMod N) * v i) y) :=
      fun y ↦ by ring
    rw [Finset.sum_congr rfl fun y _ ↦ hstep y, ← Finset.mul_sum,
      sum_smoothWeight_mul_freqCharEmb]
  let σ₀ : Fin M → Fin 3 := fun _ ↦ 0
  have hterm_σ₀ :
      (∏ i : Fin M, coeff3 i (σ₀ i)) *
        (((#Bstar.carrier : ℂ)⁻¹ *
            setDFT Bstar.carrier (∑ i : Fin M, (εVal (σ₀ i) : ZMod N) * v i)) ^ (2 * k_c) *
          setDFT S' (∑ i : Fin M, (εVal (σ₀ i) : ZMod N) * v i)) = (#S' : ℂ) := by
    have hcoeff0 : ∏ i : Fin M, coeff3 i (σ₀ i) = 1 :=
      Finset.prod_eq_one fun i _ ↦ by simp [σ₀, coeff3]
    have hfreq0 : (∑ i : Fin M, (εVal (σ₀ i) : ZMod N) * v i) = 0 :=
      Finset.sum_eq_zero fun i _ ↦ by simp [σ₀, εVal]
    rw [hcoeff0, one_mul, hfreq0, setDFT_zero, setDFT_zero,
      inv_mul_cancel₀ (Nat.cast_ne_zero.mpr Bstar.card_carrier_pos.ne'), one_pow, one_mul]
  have hnorm_sum : ∑ y : ZMod N, w y * P y ≤ 2 * (#S' : ℝ) := by
    have hle_norm : ∑ y : ZMod N, w y * P y ≤ ‖((∑ y : ZMod N, w y * P y : ℝ) : ℂ)‖ := by
      rw [Complex.norm_real, Real.norm_eq_abs]
      exact le_abs_self _
    rw [hsum_wP_eq, ← Finset.add_sum_erase _ _ (Finset.mem_univ σ₀), hterm_σ₀] at hle_norm
    have hrest_le :
        ‖∑ σ ∈ Finset.univ.erase σ₀, (∏ i : Fin M, coeff3 i (σ i)) *
            (((#Bstar.carrier : ℂ)⁻¹ *
                setDFT Bstar.carrier (∑ i : Fin M, (εVal (σ i) : ZMod N) * v i)) ^ (2 * k_c) *
              setDFT S' (∑ i : Fin M, (εVal (σ i) : ZMod N) * v i))‖ ≤ (#S' : ℝ) := by
      have hterm_le : ∀ σ ∈ Finset.univ.erase σ₀,
          ‖(∏ i : Fin M, coeff3 i (σ i)) *
            (((#Bstar.carrier : ℂ)⁻¹ *
                setDFT Bstar.carrier (∑ i : Fin M, (εVal (σ i) : ZMod N) * v i)) ^ (2 * k_c) *
              setDFT S' (∑ i : Fin M, (εVal (σ i) : ZMod N) * v i))‖ ≤
            (∏ i : Fin M, ‖coeff3 i (σ i)‖) * ((16 : ℝ)⁻¹ ^ k_c * (#S' : ℝ)) := by
        intro σ hσ
        obtain ⟨i₀, hi₀⟩ := Function.ne_iff.mp (Finset.mem_erase.mp hσ).1
        have hε_ne0 : εVal (σ i₀) ≠ 0 := by
          dsimp only [εVal, σ₀] at hi₀ ⊢
          generalize σ i₀ = j at hi₀ ⊢
          fin_cases j <;> simp_all
        have hd_lt : ‖setDFT Bstar.carrier (∑ i : Fin M, (εVal (σ i) : ZMod N) * v i)‖ <
            (1 / 4 : ℝ) * (#Bstar.carrier : ℝ) := by
          by_contra hge
          push Not at hge
          exact hε_ne0 (hdissoc (fun i ↦ εVal (σ i))
            (fun i ↦ by dsimp only [εVal]; split_ifs <;> simp) hge i₀)
        have hB_le : ‖(#Bstar.carrier : ℂ)⁻¹ *
            setDFT Bstar.carrier (∑ i : Fin M, (εVal (σ i) : ZMod N) * v i)‖ ≤ 1 / 4 := by
          rw [norm_mul, norm_inv, Complex.norm_natCast]
          exact (inv_mul_le_iff₀ hBstar_pos).mpr (by linarith)
        have hpow_le : ‖((#Bstar.carrier : ℂ)⁻¹ *
            setDFT Bstar.carrier (∑ i : Fin M, (εVal (σ i) : ZMod N) * v i)) ^ (2 * k_c)‖ ≤
            (16 : ℝ)⁻¹ ^ k_c := by
          rw [norm_pow, show (16 : ℝ)⁻¹ ^ k_c = (1 / 4 : ℝ) ^ (2 * k_c) by rw [pow_mul]; norm_num]
          exact pow_le_pow_left₀ (norm_nonneg _) hB_le (2 * k_c)
        rw [norm_mul, norm_mul, norm_prod]
        exact mul_le_mul_of_nonneg_left (mul_le_mul hpow_le (norm_setDFT_le_card _ _)
          (norm_nonneg _) (by positivity)) (Finset.prod_nonneg fun _ _ ↦ norm_nonneg _)
      refine (norm_sum_le _ _).trans ((Finset.sum_le_sum hterm_le).trans ?_)
      refine (Finset.sum_le_univ_sum_of_nonneg fun _ ↦ by positivity).trans ?_
      rw [← Finset.sum_mul, ← Fintype.prod_sum (fun i (j : Fin 3) ↦ ‖coeff3 i j‖)]
      have hrow : ∀ i : Fin M, ∑ j : Fin 3, ‖coeff3 i j‖ = 1 + r₀ := fun i ↦ by
        rw [Fin.sum_univ_three]
        have hn0 : ‖coeff3 i 0‖ = 1 := by simp [coeff3]
        have hn1 : ‖coeff3 i 1‖ = r₀ / 2 := by
          simp [coeff3, Complex.norm_real, hu_norm i, abs_of_pos hr₀_pos]
        have hn2 : ‖coeff3 i 2‖ = r₀ / 2 := by
          simp [coeff3, Complex.norm_real, hu_norm i, abs_of_pos hr₀_pos]
        rw [hn0, hn1, hn2]
        ring
      simp_rw [hrow, Finset.prod_const, Finset.card_univ, Fintype.card_fin]
      have hprod1 : (1 + r₀) ^ M * (16 : ℝ)⁻¹ ^ k_c ≤ 1 := by
        calc
          (1 + r₀) ^ M * (16 : ℝ)⁻¹ ^ k_c ≤ (5 / 4 : ℝ) ^ M * (16 : ℝ)⁻¹ ^ M :=
            mul_le_mul (pow_le_pow_left₀ (by positivity) (by dsimp only [r₀]; linarith) M)
              (pow_le_pow_of_le_one (by norm_num) (by norm_num) hMk) (by positivity)
              (by positivity)
          _ = (5 / 64 : ℝ) ^ M := by rw [← mul_pow]; norm_num
          _ ≤ 1 := (pow_le_pow_left₀ (by norm_num) (by norm_num) M).trans_eq (one_pow M)
      nlinarith [Nat.cast_nonneg (α := ℝ) #S']
    calc
      ∑ y : ZMod N, w y * P y ≤ ‖(#S' : ℂ)‖ + ‖∑ σ ∈ Finset.univ.erase σ₀, _‖ :=
        hle_norm.trans (norm_add_le _ _)
      _ ≤ 2 * (#S' : ℝ) := by rw [Complex.norm_natCast]; linarith
  have hexp_le : Real.exp ((M : ℝ) * θ ^ 2 / 8) ≤ 2 * (#S' : ℝ) / (#T₀ : ℝ) := by
    rw [le_div_iff₀ hT₀_pos, mul_comm]
    exact hjensen.trans (hT₀_le_tot.trans hnorm_sum)
  have hlog := Real.log_le_log (Real.exp_pos _) hexp_le
  rw [Real.log_exp] at hlog
  have hmul := mul_le_mul_of_nonneg_left hlog (by positivity : 0 ≤ 8 * θ⁻¹ ^ 2)
  have hlhs_eq : 8 * θ⁻¹ ^ 2 * ((M : ℝ) * θ ^ 2 / 8) = (M : ℝ) := by
    field_simp [hθ_pos.ne']
  linarith

private def IsDissocMod {N : ℕ} [NeZero N] (Bstar : BohrSet N)
    (Λ : Finset (ZMod N)) : Prop :=
  ∀ c : ZMod N → ℤ, (∀ r ∈ Λ, c r ∈ ({-1, 0, 1} : Set ℤ)) →
    (1 / 4 : ℝ) * (#Bstar.carrier : ℝ) ≤
      ‖setDFT Bstar.carrier (∑ r ∈ Λ, (c r : ZMod N) * r)‖ →
    ∀ r ∈ Λ, c r = 0

/-- Maximal `{-1, 0, 1}`-dissociated subset `Λ` of the `(1 / 2)`-large spectrum of `T₀` modulo the
`(1 / 4)`-large spectrum of `Bstar`: `#Λ ≤ k_c - 1` and every `(1 / 2)`-large frequency of `T₀`
lies in the `{-1, 0, 1}`-span of `Λ` plus a `(1 / 4)`-large frequency of `Bstar`. -/
theorem exists_maximal_dissoc_spectrum {N : ℕ} [NeZero N]
    {Bstar : BohrSet N} {T₀ S' : Finset (ZMod N)} (hT₀_ne : T₀.Nonempty)
    {k_c : ℕ} (hk_c : 1 ≤ k_c)
    (hsupp : ∀ y ∈ T₀, ∀ x : ZMod N,
      x ∈ (Bstar.dilate ((2 * k_c : ℕ) : ℝ)).carrier → y - x ∈ S')
    (hMmax : 32 * Real.log (2 * (#S' : ℝ) / (#T₀ : ℝ)) ≤ ((k_c - 1 : ℕ) : ℝ)) :
    ∃ Λ : Finset (ZMod N), #Λ ≤ k_c - 1 ∧
      (∀ r : ZMod N, (1 / 2 : ℝ) * (#T₀ : ℝ) ≤ ‖setDFT T₀ r‖ →
        ∃ c : ZMod N → ℤ, (∀ s ∈ Λ, c s ∈ ({-1, 0, 1} : Set ℤ)) ∧
          (1 / 4 : ℝ) * (#Bstar.carrier : ℝ) ≤
            ‖setDFT Bstar.carrier (r - ∑ s ∈ Λ, (c s : ZMod N) * s)‖) := by
  classical
  let SpecT₀ : Finset (ZMod N) :=
    Finset.univ.filter fun r : ZMod N ↦ (1 / 2 : ℝ) * (#T₀ : ℝ) ≤ ‖setDFT T₀ r‖
  let F : Finset (Finset (ZMod N)) := SpecT₀.powerset.filter (IsDissocMod Bstar)
  have h0_mem : (∅ : Finset (ZMod N)) ∈ F :=
    Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr (Finset.empty_subset _),
      fun _ _ _ _ hmem ↦ by simp at hmem⟩
  obtain ⟨Λ, hΛ_mem, hΛ_max⟩ := Finset.exists_max_image F Finset.card ⟨∅, h0_mem⟩
  obtain ⟨hΛ_pow, hΛ_dis⟩ := Finset.mem_filter.mp hΛ_mem
  have hΛ_sub : Λ ⊆ SpecT₀ := Finset.mem_powerset.mp hΛ_pow
  have hcard_le : #Λ ≤ k_c - 1 := by
    by_contra hgt
    push Not at hgt
    obtain ⟨Λ₀, hΛ₀_sub, hΛ₀_card⟩ := Finset.exists_subset_card_eq (by omega : k_c ≤ #Λ)
    let e : Fin k_c ≃ ↥Λ₀ := (Λ₀.equivFin.trans (finCongr hΛ₀_card)).symm
    let v : Fin k_c → ZMod N := fun i ↦ (e i).1
    have hv_spec : ∀ i : Fin k_c, (1 / 2 : ℝ) * (#T₀ : ℝ) ≤ ‖setDFT T₀ (v i)‖ := fun i ↦
      (Finset.mem_filter.mp (hΛ_sub (hΛ₀_sub (e i).2))).2
    have hv_dis : ∀ ε : Fin k_c → ℤ, (∀ i, ε i ∈ ({-1, 0, 1} : Set ℤ)) →
        (1 / 4 : ℝ) * (#Bstar.carrier : ℝ) ≤
          ‖setDFT Bstar.carrier (∑ i : Fin k_c, (ε i : ZMod N) * v i)‖ →
        ∀ i : Fin k_c, ε i = 0 := by
      intro ε hε_mem hspec i₀
      let c : ZMod N → ℤ := fun r ↦ if hr : r ∈ Λ₀ then ε (e.symm ⟨r, hr⟩) else 0
      have hc_mem : ∀ r ∈ Λ, c r ∈ ({-1, 0, 1} : Set ℤ) := fun r _ ↦ by
        dsimp only [c]
        split_ifs with hr
        · exact hε_mem _
        · simp
      have hsum_eq : (∑ r ∈ Λ, (c r : ZMod N) * r) = ∑ i : Fin k_c, (ε i : ZMod N) * v i := by
        rw [← Finset.sum_subset hΛ₀_sub fun r _ hr ↦ by simp [c, hr],
          ← Finset.sum_coe_sort Λ₀ (fun x ↦ (c x : ZMod N) * x)]
        exact (Fintype.sum_equiv e (fun i ↦ (ε i : ZMod N) * v i)
          (fun x ↦ (c x.1 : ZMod N) * x.1) fun i ↦ by simp [c, v, (e i).2]).symm
      have h0 := hΛ_dis c hc_mem (hsum_eq ▸ hspec) (v i₀) (hΛ₀_sub (e i₀).2)
      simp only [c, v, (e i₀).2, ↓reduceDIte, Subtype.coe_eta, Equiv.symm_apply_apply] at h0
      exact h0
    have hchang := relative_chang_bound_smooth hT₀_ne hsupp (by norm_num : (0 : ℝ) < 1 / 2)
      (by norm_num) le_rfl v hv_spec hv_dis
    rw [show (8 : ℝ) * (1 / 2 : ℝ)⁻¹ ^ 2 = 32 by norm_num] at hchang
    have hkc_lt : ((k_c - 1 : ℕ) : ℝ) < (k_c : ℝ) := by exact_mod_cast (by omega : k_c - 1 < k_c)
    linarith
  refine ⟨Λ, hcard_le, fun r hr ↦ ?_⟩
  by_cases hrΛ : r ∈ Λ
  · refine ⟨fun s ↦ if s = r then 1 else 0, fun s _ ↦ by dsimp only; split_ifs <;> simp, ?_⟩
    have hsub0 : r - ∑ s ∈ Λ, ((if s = r then (1 : ℤ) else 0 : ℤ) : ZMod N) * s = 0 := by
      have hsum_r : ∑ s ∈ Λ, ((if s = r then (1 : ℤ) else 0 : ℤ) : ZMod N) * s = r := by
        rw [Finset.sum_eq_single_of_mem r hrΛ fun s _ hne ↦ by simp [hne]]
        simp
      rw [hsum_r, sub_self]
    rw [hsub0, setDFT_zero, Complex.norm_natCast]
    linarith [Nat.cast_nonneg (α := ℝ) #Bstar.carrier]
  · have hnot_dis : ¬ IsDissocMod Bstar (insert r Λ) := fun hdis ↦ by
      have hle := hΛ_max (insert r Λ) (Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr
        (Finset.insert_subset_iff.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ r, hr⟩, hΛ_sub⟩),
        hdis⟩)
      rw [Finset.card_insert_of_notMem hrΛ] at hle
      omega
    dsimp only [IsDissocMod] at hnot_dis
    push Not at hnot_dis
    obtain ⟨c', hc'_mem, hc'_spec, s₀, hs₀_mem, hs₀_ne⟩ := hnot_dis
    have hcr_ne : c' r ≠ 0 := fun h0 ↦ hs₀_ne <| by
      have hs₀_Λ : s₀ ∈ Λ := by
        rcases Finset.mem_insert.mp hs₀_mem with rfl | hs
        · exact absurd h0 hs₀_ne
        · exact hs
      have hsum_eq : ∑ s ∈ insert r Λ, (c' s : ZMod N) * s = ∑ s ∈ Λ, (c' s : ZMod N) * s := by
        rw [Finset.sum_insert hrΛ, h0]
        simp
      rw [hsum_eq] at hc'_spec
      exact hΛ_dis c' (fun s hs ↦ hc'_mem s (Finset.mem_insert_of_mem hs)) hc'_spec s₀ hs₀_Λ
    have hc'r_pm : c' r = 1 ∨ c' r = -1 := by
      have hm := hc'_mem r (Finset.mem_insert_self r Λ)
      simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hm
      omega
    rcases hc'r_pm with hpos | hneg
    · refine ⟨fun s ↦ -c' s, fun s hs ↦ ?_, ?_⟩
      · have hm := hc'_mem s (Finset.mem_insert_of_mem hs)
        simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hm ⊢
        omega
      · have heq : r - ∑ s ∈ Λ, ((-c' s : ℤ) : ZMod N) * s =
            ∑ s ∈ insert r Λ, (c' s : ZMod N) * s := by
          rw [Finset.sum_insert hrΛ, hpos, Int.cast_one, one_mul]
          simp [sub_eq_add_neg, Finset.sum_neg_distrib]
        rwa [heq]
    · refine ⟨c', fun s hs ↦ hc'_mem s (Finset.mem_insert_of_mem hs), ?_⟩
      have heq : r - ∑ s ∈ Λ, (c' s : ZMod N) * s =
          -(∑ s ∈ insert r Λ, (c' s : ZMod N) * s) := by
        rw [Finset.sum_insert hrΛ, hneg]
        push_cast
        ring
      rwa [heq, setDFT_neg_arg, norm_star]

/-- Chordal regularity transfer on `(1 / 4)`-large frequencies of a regular Bohr set `Bstar`:
for `x ∈ (Bstar.dilate δ_x).carrier` with `0 ≤ δ_x ≤ 1` and `12 * Bstar.rank * δ_x ≤ 1`, any `u`
with `(1 / 4) * #Bstar.carrier ≤ ‖setDFT Bstar.carrier u‖` satisfies
`‖BohrSet.freqCharEmb u x - 1‖ ≤ 96 * Bstar.rank * δ_x`. -/
theorem norm_freqCharEmb_sub_one_of_largeSpectrum_bohr {N : ℕ} [NeZero N]
    {Bstar : BohrSet N} (hreg : Bstar.IsRegular)
    {δ_x : ℝ} (hδ_nn : 0 ≤ δ_x) (hδ_le1 : δ_x ≤ 1)
    (hδ_12 : 12 * (Bstar.rank : ℝ) * δ_x ≤ 1)
    {x : ZMod N} (hx : x ∈ (Bstar.dilate δ_x).carrier)
    {u : ZMod N} (hu : (1 / 4 : ℝ) * (#Bstar.carrier : ℝ) ≤ ‖setDFT Bstar.carrier u‖) :
    ‖BohrSet.freqCharEmb u x - 1‖ ≤ 96 * (Bstar.rank : ℝ) * δ_x := by
  let B_in : Finset (ZMod N) := (Bstar.dilate (1 - δ_x)).carrier
  have hB_in_sub : B_in ⊆ Bstar.carrier :=
    (Bstar.carrier_dilate_mono (by linarith : 1 - δ_x ≤ 1)).trans_eq (by rw [BohrSet.dilate_one])
  have hB_in_shift_sub : B_in.image (· + x) ⊆ Bstar.carrier := fun z hz ↦ by
    obtain ⟨w, hw, rfl⟩ := Finset.mem_image.mp hz
    have hmem := Bstar.mem_dilate_add (by linarith : 0 ≤ 1 - δ_x) hδ_nn hw hx
    rwa [show 1 - δ_x + δ_x = 1 by ring, BohrSet.dilate_one] at hmem
  have hcard_in_le : #B_in ≤ #Bstar.carrier := Finset.card_le_card hB_in_sub
  have hdiff_card : (#Bstar.carrier : ℝ) - (#B_in : ℝ) ≤
      12 * (Bstar.rank : ℝ) * δ_x * (#Bstar.carrier : ℝ) := by
    have habs : |-δ_x| = δ_x := by rw [abs_neg, abs_of_nonneg hδ_nn]
    have hreg_low := (hreg (-δ_x) (by rwa [habs]) (by rwa [habs])).1
    rw [habs, show 1 + -δ_x = 1 - δ_x by ring] at hreg_low
    change (1 - 12 * (Bstar.rank : ℝ) * δ_x) * (#Bstar.carrier : ℝ) ≤ (#B_in : ℝ) at hreg_low
    linarith
  have hsdiff1 : ‖setDFT Bstar.carrier u - ∑ w ∈ B_in, BohrSet.freqCharEmb u w‖ ≤
      (#Bstar.carrier : ℝ) - (#B_in : ℝ) := by
    rw [setDFT_def, AddChar.charSum_def, ← Finset.sum_sdiff hB_in_sub, add_sub_cancel_right]
    refine (norm_sum_le _ _).trans_eq ?_
    rw [Finset.sum_congr rfl fun w _ ↦ (BohrSet.freqCharEmb u).norm_apply w, Finset.sum_const,
      nsmul_eq_mul, mul_one, Finset.card_sdiff_of_subset hB_in_sub, Nat.cast_sub hcard_in_le]
  have hsdiff2 : ‖setDFT Bstar.carrier u - ∑ w ∈ B_in, BohrSet.freqCharEmb u (w + x)‖ ≤
      (#Bstar.carrier : ℝ) - (#B_in : ℝ) := by
    rw [setDFT_def, AddChar.charSum_def,
      ← Finset.sum_image (f := fun z ↦ BohrSet.freqCharEmb u z)
        (fun _ _ _ _ h ↦ add_right_cancel h),
      ← Finset.sum_sdiff hB_in_shift_sub, add_sub_cancel_right]
    refine (norm_sum_le _ _).trans_eq ?_
    rw [Finset.sum_congr rfl fun z _ ↦ (BohrSet.freqCharEmb u).norm_apply z, Finset.sum_const,
      nsmul_eq_mul, mul_one, Finset.card_sdiff_of_subset hB_in_shift_sub,
      Finset.card_image_of_injective _ (add_left_injective x), Nat.cast_sub hcard_in_le]
  have hshift_eq : ∑ w ∈ B_in, BohrSet.freqCharEmb u (w + x) =
      BohrSet.freqCharEmb u x * ∑ w ∈ B_in, BohrSet.freqCharEmb u w := by
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun w _ ↦ by rw [AddChar.map_add_eq_mul, mul_comm]
  have hprod_bound :
      ‖BohrSet.freqCharEmb u x - 1‖ * ‖setDFT Bstar.carrier u‖ ≤
        2 * ((#Bstar.carrier : ℝ) - (#B_in : ℝ)) := by
    have hid : (BohrSet.freqCharEmb u x - 1) * setDFT Bstar.carrier u =
        BohrSet.freqCharEmb u x * (setDFT Bstar.carrier u - ∑ w ∈ B_in, BohrSet.freqCharEmb u w) -
          (setDFT Bstar.carrier u - ∑ w ∈ B_in, BohrSet.freqCharEmb u (w + x)) := by
      rw [hshift_eq]
      ring
    rw [← norm_mul, hid]
    refine (norm_sub_le _ _).trans ?_
    rw [norm_mul, (BohrSet.freqCharEmb u).norm_apply, one_mul]
    linarith
  have hmul : (1 / 4 : ℝ) * (#Bstar.carrier : ℝ) * ‖BohrSet.freqCharEmb u x - 1‖ ≤
      24 * (Bstar.rank : ℝ) * δ_x * (#Bstar.carrier : ℝ) :=
    calc
      (1 / 4 : ℝ) * (#Bstar.carrier : ℝ) * ‖BohrSet.freqCharEmb u x - 1‖
        ≤ ‖setDFT Bstar.carrier u‖ * ‖BohrSet.freqCharEmb u x - 1‖ :=
          mul_le_mul_of_nonneg_right hu (norm_nonneg _)
      _ ≤ 2 * ((#Bstar.carrier : ℝ) - (#B_in : ℝ)) := (mul_comm _ _).trans_le hprod_bound
      _ ≤ 24 * (Bstar.rank : ℝ) * δ_x * (#Bstar.carrier : ℝ) := by linarith
  have hBpos : (0 : ℝ) < #Bstar.carrier := Nat.cast_pos.mpr Bstar.card_carrier_pos
  nlinarith

end RelativeChang

end Papers.arxiv_2404_07180
