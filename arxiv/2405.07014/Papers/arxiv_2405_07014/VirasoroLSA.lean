module

public import Papers.arxiv_2405_07014.Algebra

import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring

/-!
# Classification of Graded Compatible Left-Symmetric Algebra Structures on the Virasoro Algebra

Provides a self-contained, unconditional proof of Kong, Chen, and Bai's classification
(Lemma 2.2 `\label{t5.2}` of `arXiv:2405.07014`) of compatible left-symmetric algebra structures
on the complex Virasoro algebra `\mathcal{V} = \langle d_n, \mathbf{c} \mid n \in \mathbb{Z}\rangle`
satisfying the natural grading condition `d_m d_n = f(m, n) d_{m + n} + \omega(m, n) \mathbf{c}`.

## Main declarations

- `Papers.arxiv_2405_07014.virasoro_graded_lsa_classification`: every graded compatible
  left-symmetric structure `(f, \omega)` on `\mathcal{V}` has the form
  `f(m, n) = -\frac{n(1 + \varepsilon n)}{1 + \varepsilon(m + n)}` and
  `\omega(m, n) = \frac{1}{24}(m^3 - m + (\varepsilon - \varepsilon^{-1})m^2)\delta_{m+n,0}` for
  some `\varepsilon \in \mathbb{C} \setminus \{0\}` with `\varepsilon^{-1} \notin \mathbb{Z}`.

## Source correspondence

`arXiv:2405.07014` (`main.tex`):

- Section 2, Lemma 2.2 (`\label{t5.2}`, lines 359–365):
  `virasoro_graded_lsa_classification`.

## Formalization Notes

None.
-/

@[expose] public section

noncomputable section

namespace Papers.arxiv_2405_07014

section VirasoroClassification

private lemma ne_zero_of_ring_eq {a b : ℂ} (hb : b ≠ 0) (hab : a = b) : a ≠ 0 :=
  hab ▸ hb

private lemma f_right_zero_eq_zero {f ω : ℤ → ℤ → ℂ}
    (hf_skew : ∀ m n : ℤ, f m n - f n m = ((m - n : ℤ) : ℂ))
    (hf_cocycle : ∀ m n k : ℤ,
      f m k * f n (m + k) - f n k * f m (n + k) = ((n - m : ℤ) : ℂ) * f (m + n) k)
    (hω_skew : ∀ m n : ℤ, ω m n - ω n m = MHV.virasoroCocycle m n)
    (hω_cocycle : ∀ m n k : ℤ,
      f n k * ω m (n + k) - f m k * ω n (m + k) = ((m - n : ℤ) : ℂ) * ω (m + n) k) :
    (∀ m : ℤ, f m 0 = 0) ∧ (∀ n : ℤ, f 0 n = -(n : ℂ)) := by
  have hB : ∀ m n : ℤ, (f m 0 - f n 0) * f m n = ((m - n : ℤ) : ℂ) * (f m 0 - f (m + n) 0) := by
    intro m n
    have hc := hf_cocycle m n 0
    have hs := hf_skew m n
    simp only [add_zero] at hc
    push_cast at hc hs ⊢
    linear_combination hc + f m 0 * hs
  have hC : ∀ m : ℤ, f m 0 = f 0 0 ∨ f m 0 = 0 := by
    intro m
    have h0 := hB m 0
    simp only [add_zero, sub_zero, sub_self, mul_zero] at h0
    rcases mul_eq_zero.mp h0 with h | h
    · left; linear_combination h
    · right; exact h
  have hconst : ∀ m : ℤ, f m 0 = f 0 0 := by
    intro m
    rcases hC m with h | hm
    · exact h
    · by_cases hm0 : m = 0
      · subst hm0; rfl
      · by_cases hc0 : f 0 0 = 0
        · exact hm.trans hc0.symm
        · exfalso
          have hpair : ∀ k : ℤ, k ≠ 0 → f k 0 = 0 →
              f (-k) 0 = f 0 0 ∧ f k (-k) = 2 * (k : ℂ) ∧ f (-k) k = 0 := by
            intro k hkne hk0
            have h1 := hB k (-k)
            have hsum : k + -k = 0 := by omega
            rw [hk0, hsum] at h1
            push_cast at h1
            have hne1 : f (-k) 0 ≠ 0 := by
              intro h0
              rw [h0] at h1
              have hprod : (2 : ℂ) * (k : ℂ) * f 0 0 = 0 := by linear_combination h1
              rcases mul_eq_zero.mp hprod with h2k | hf0
              · rcases mul_eq_zero.mp h2k with h2 | hk'
                · norm_num at h2
                · exact hkne (Int.cast_eq_zero.mp hk')
              · exact hc0 hf0
            have hneg : f (-k) 0 = f 0 0 := (hC (-k)).resolve_right hne1
            rw [hneg] at h1
            have hfk : f k (-k) = 2 * (k : ℂ) := by
              apply mul_left_cancel₀ (neg_ne_zero.mpr hc0)
              linear_combination h1
            have hs := hf_skew k (-k)
            rw [hfk] at hs
            push_cast at hs
            exact ⟨hneg, hfk, by linear_combination -hs⟩
          have hfive_eighths : ∀ k : ℤ, k ≠ 0 → f k 0 = 0 → f (2 * k) 0 = 0 →
              f 0 0 = (5 / 8 : ℂ) * (k : ℂ) := by
            intro k hkne hk0 h2k0
            have hkne_c : (k : ℂ) ≠ 0 := Int.cast_ne_zero.mpr hkne
            obtain ⟨hnegk, hfkk, hfkk'⟩ := hpair k hkne hk0
            obtain ⟨_, hf2k2k, hfm2k2k⟩ := hpair (2 * k) (by omega) h2k0
            have hs0n := hf_skew 0 (-k)
            rw [hnegk] at hs0n
            simp only [zero_sub] at hs0n
            push_cast at hs0n
            have hf0nk : f 0 (-k) = f 0 0 + (k : ℂ) := by linear_combination hs0n
            have hb1 := hB (2 * k) (-k)
            have hs1 : 2 * k + -k = k := by omega
            rw [h2k0, hnegk, hs1, hk0] at hb1
            simp only [zero_sub, sub_self, mul_zero] at hb1
            have hf2kk : f (2 * k) (-k) = 0 := by
              apply mul_left_cancel₀ (neg_ne_zero.mpr hc0)
              linear_combination hb1
            have hsk1 := hf_skew (2 * k) (-k)
            rw [hf2kk] at hsk1
            push_cast at hsk1
            have hfm2k : f (-k) (2 * k) = -3 * (k : ℂ) := by linear_combination -hsk1
            have hc2 := hf_cocycle (-k) (2 * k) (-k)
            have hs5 : -k + 2 * k = k := by omega
            have hs6 : 2 * k + -k = k := by omega
            have hs7 : -k + -k = -(2 * k) := by omega
            rw [hs5, hs6, hs7, hfkk', hf2kk, hfkk, hf2k2k] at hc2
            push_cast at hc2
            have hf_ndiag : f (-k) (-k) = (3 / 2 : ℂ) * (k : ℂ) := by
              apply mul_left_cancel₀ hkne_c
              linear_combination (1 / 4 : ℂ) * hc2
            have hc3 := hf_cocycle k (-(2 * k)) k
            have hs8 : k + -(2 * k) = -k := by omega
            have hs9 : -(2 * k) + k = -k := by omega
            have hs10 : k + k = 2 * k := by omega
            rw [hs8, hs9, hs10, hfm2k2k, hfkk, hfkk'] at hc3
            push_cast at hc3
            have hsk2 := hf_skew (-(2 * k)) k
            push_cast at hsk2
            have hfm2kk : f (-(2 * k)) k = f k (-(2 * k)) - 3 * (k : ℂ) := by
              linear_combination hsk2
            rw [hfm2kk] at hc3
            have hfk_2k : f k (-(2 * k)) = 3 * (k : ℂ) := by
              apply mul_left_cancel₀ hkne_c
              linear_combination -(1 / 2 : ℂ) * hc3
            have hc4 := hf_cocycle k (-k) (-k)
            have hs2 : k + -k = 0 := by omega
            rw [hs2, hs7, hnegk, hfkk, hf_ndiag, hfk_2k, hf0nk] at hc4
            push_cast at hc4
            apply mul_left_cancel₀ hkne_c
            linear_combination (1 / 4 : ℂ) * hc4
          obtain ⟨hnegm, _, _⟩ := hpair m hm0 hm
          rcases hC (2 * m) with h2m | h2m
          · have hb2 := hB (2 * m) (-m)
            have hs1 : 2 * m + -m = m := by omega
            rw [h2m, hnegm, hs1, hm, sub_self, zero_mul, sub_zero] at hb2
            push_cast at hb2
            have hprod : (3 : ℂ) * (m : ℂ) * f 0 0 = 0 := by linear_combination -hb2
            rcases mul_eq_zero.mp hprod with h3m | hf0
            · rcases mul_eq_zero.mp h3m with h3 | hm'
              · norm_num at h3
              · exact hm0 (Int.cast_eq_zero.mp hm')
            · exact hc0 hf0
          · have hb3 := hB m (2 * m)
            have hs3 : m + 2 * m = 3 * m := by omega
            rw [hm, h2m, hs3] at hb3
            simp only [sub_self, zero_mul, zero_sub] at hb3
            push_cast at hb3
            have h3m0 : f (3 * m) 0 = 0 := by
              apply mul_left_cancel₀ (Int.cast_ne_zero.mpr hm0)
              linear_combination -hb3
            have hb4 := hB m (3 * m)
            have hs4 : m + 3 * m = 4 * m := by omega
            rw [hm, h3m0, hs4] at hb4
            simp only [sub_self, zero_mul, zero_sub] at hb4
            push_cast at hb4
            have h4m0 : f (4 * m) 0 = 0 := by
              apply mul_left_cancel₀ (Int.cast_ne_zero.mpr (by omega : -2 * m ≠ 0))
              push_cast
              linear_combination hb4
            have heq1 := hfive_eighths m hm0 hm h2m
            have h22m : 2 * (2 * m) = 4 * m := by ring
            have heq2 := hfive_eighths (2 * m) (by omega) h2m (h22m ▸ h4m0)
            push_cast at heq2
            have hzero : (5 / 8 : ℂ) * (m : ℂ) = 0 := by linear_combination heq1 - heq2
            rcases mul_eq_zero.mp hzero with h58 | hm'
            · norm_num at h58
            · exact hm0 (Int.cast_eq_zero.mp hm')
  have hω00 : ω 0 0 = 0 := by
    have hc := hω_cocycle 1 (-1) 0
    have hs := hω_skew 1 (-1)
    have h1m1 : (1 : ℤ) + -1 = 0 := by omega
    rw [hconst 1, hconst (-1), h1m1] at hc
    rw [MHV.virasoroCocycle_def] at hs
    simp only [add_zero, Int.reduceNeg, Int.cast_sub, Int.cast_one, Int.cast_neg] at hc hs
    norm_num at hs
    linear_combination -(1 / 2 : ℂ) * (hc - f 0 0 * hs)
  have hc0 : f 0 0 = 0 := by
    have hc := hω_cocycle 2 (-2) 0
    have hs := hω_skew 2 (-2)
    have h2m2 : (2 : ℤ) + -2 = 0 := by omega
    rw [hconst 2, hconst (-2), h2m2, hω00] at hc
    rw [MHV.virasoroCocycle_def] at hs
    simp only [add_zero, mul_zero, Int.reduceNeg] at hc hs
    norm_num at hs
    linear_combination 2 * (hc - f 0 0 * hs)
  refine ⟨fun m ↦ (hconst m).trans hc0, fun n ↦ ?_⟩
  have hs := hf_skew 0 n
  rw [(hconst n).trans hc0] at hs
  simp only [zero_sub] at hs
  push_cast at hs
  linear_combination hs

private lemma f_one_one_mul_neg_one_two {f : ℤ → ℤ → ℂ}
    (hf_cocycle : ∀ m n k : ℤ,
      f m k * f n (m + k) - f n k * f m (n + k) = ((n - m : ℤ) : ℂ) * f (m + n) k)
    (hf0r : ∀ m : ℤ, f m 0 = 0) (hf0l : ∀ n : ℤ, f 0 n = -(n : ℂ)) :
    f 1 1 * f (-1) 2 = 2 := by
  have hc1 := hf_cocycle 1 (-1) 1
  have h1m1 : (1 : ℤ) + -1 = 0 := by omega
  have hm11 : (-1 : ℤ) + 1 = 0 := by omega
  rw [h1m1, hm11, hf0r 1, hf0l 1] at hc1
  push_cast at hc1
  linear_combination hc1

private lemma f_three_neg_two_eq {f : ℤ → ℤ → ℂ}
    (hf_cocycle : ∀ m n k : ℤ,
      f m k * f n (m + k) - f n k * f m (n + k) = ((n - m : ℤ) : ℂ) * f (m + n) k)
    (hf0r : ∀ m : ℤ, f m 0 = 0) :
    f 3 (-2) = f 1 (-2) * f 2 (-1) := by
  have hc4 := hf_cocycle 2 1 (-2)
  have h1m2 : (1 : ℤ) + -2 = -1 := by omega
  have h2m2 : (2 : ℤ) + -2 = 0 := by omega
  have h21 : (2 : ℤ) + 1 = 3 := by omega
  rw [h1m2, h2m2, hf0r 1, h21] at hc4
  push_cast at hc4
  linear_combination hc4

private lemma f_cocycle_two_neg_two_one {f : ℤ → ℤ → ℂ}
    (hf_skew : ∀ m n : ℤ, f m n - f n m = ((m - n : ℤ) : ℂ))
    (hf_cocycle : ∀ m n k : ℤ,
      f m k * f n (m + k) - f n k * f m (n + k) = ((n - m : ℤ) : ℂ) * f (m + n) k)
    (hf0l : ∀ n : ℤ, f 0 n = -(n : ℂ)) :
    f 2 1 * f (-2) 3 - f (-2) 1 * f 2 (-1) = 4 ∧ f (-2) 1 = f 1 (-2) - 3 := by
  have hsm21 := hf_skew (-2) 1
  push_cast at hsm21
  have hfm21 : f (-2) 1 = f 1 (-2) - 3 := by linear_combination hsm21
  have hc5 := hf_cocycle 2 (-2) 1
  have h21 : (2 : ℤ) + 1 = 3 := by omega
  have hm21 : (-2 : ℤ) + 1 = -1 := by omega
  have h2m2 : (2 : ℤ) + -2 = 0 := by omega
  rw [h21, hm21, h2m2, hf0l 1] at hc5
  push_cast at hc5
  exact ⟨by linear_combination hc5, hfm21⟩

private lemma f_small_stage1 {f : ℤ → ℤ → ℂ}
    (hf_skew : ∀ m n : ℤ, f m n - f n m = ((m - n : ℤ) : ℂ))
    (hf_cocycle : ∀ m n k : ℤ,
      f m k * f n (m + k) - f n k * f m (n + k) = ((n - m : ℤ) : ℂ) * f (m + n) k)
    (hf0r : ∀ m : ℤ, f m 0 = 0) (hf0l : ∀ n : ℤ, f 0 n = -(n : ℂ))
    (hu : f 1 1 ≠ 0) (hu2 : f 1 1 + 2 ≠ 0) :
    f (-1) 2 = 2 / f 1 1 ∧
    f 2 (-1) = (2 + 3 * f 1 1) / f 1 1 ∧
    f 1 2 = -2 / (f 1 1 + 2) ∧
    f 2 1 = f 1 1 / (f 1 1 + 2) ∧
    (3 * f 1 1 + 2) * f 1 (-2) = 2 * (4 * f 1 1 + 3) := by
  set u := f 1 1
  have hu_eq : f 1 1 = u := rfl
  have hc1 := f_one_one_mul_neg_one_two hf_cocycle hf0r hf0l
  have hfm12 : f (-1) 2 = 2 / u := by
    apply mul_left_cancel₀ hu
    field_simp
    linear_combination hc1
  have hs2m1 := hf_skew 2 (-1)
  rw [hfm12] at hs2m1
  push_cast at hs2m1
  have hf2m1 : f 2 (-1) = (2 + 3 * u) / u := by
    field_simp at hs2m1 ⊢
    linear_combination hs2m1
  have hc2 := hf_cocycle 1 (-1) 2
  have hc3 := hf_cocycle 2 (-1) 1
  have hs21 := hf_skew 2 1
  have h1m1 : (1 : ℤ) + -1 = 0 := by omega
  have hm11 : (-1 : ℤ) + 1 = 0 := by omega
  have h12 : (1 : ℤ) + 2 = 3 := by omega
  have hm12 : (-1 : ℤ) + 2 = 1 := by omega
  have h21 : (2 : ℤ) + 1 = 3 := by omega
  have h2m1 : (2 : ℤ) + -1 = 1 := by omega
  rw [h12, hm12, h1m1, hfm12, hf0l 2, hu_eq] at hc2
  rw [h21, hm11, h2m1, hf0r 2, hu_eq] at hc3
  push_cast at hc2 hc3 hs21
  have hfm13 : f (-1) 3 = -3 * (u + 2) := by
    field_simp [hu] at hc2
    linear_combination -hc2 + hc3 - f (-1) 3 * hs21
  have hf12 : f 1 2 = -2 / (u + 2) := by
    rw [eq_div_iff hu2]
    rw [hfm13] at hc2
    field_simp [hu] at hc2
    linear_combination -(1 / 3 : ℂ) * hc2
  have hf21 : f 2 1 = u / (u + 2) := by
    rw [hf12] at hs21
    rw [eq_div_iff hu2]
    field_simp at hs21
    linear_combination hs21
  have hf3m2 : f 3 (-2) = ((2 + 3 * u) / u) * f 1 (-2) := by
    rw [f_three_neg_two_eq hf_cocycle hf0r, hf2m1]; ring
  have hs3m2 := hf_skew 3 (-2)
  rw [hf3m2] at hs3m2
  push_cast at hs3m2
  have hfm23 : f (-2) 3 = ((2 + 3 * u) / u) * f 1 (-2) - 5 := by
    linear_combination -hs3m2
  obtain ⟨hc5, hfm21⟩ := f_cocycle_two_neg_two_one hf_skew hf_cocycle hf0l
  rw [hf21, hfm23, hfm21, hf2m1] at hc5
  have hrel : (3 * u + 2) * f 1 (-2) = 2 * (4 * u + 3) := by
    field_simp at hc5
    linear_combination -(1 / 2 : ℂ) * hc5
  exact ⟨hfm12, hf2m1, hf12, hf21, hrel⟩

private lemma f_small_stage2 {f : ℤ → ℤ → ℂ}
    (hf_skew : ∀ m n : ℤ, f m n - f n m = ((m - n : ℤ) : ℂ))
    (hf_cocycle : ∀ m n k : ℤ,
      f m k * f n (m + k) - f n k * f m (n + k) = ((n - m : ℤ) : ℂ) * f (m + n) k)
    (hf0r : ∀ m : ℤ, f m 0 = 0) (hf0l : ∀ n : ℤ, f 0 n = -(n : ℂ))
    (hu : f 1 1 ≠ 0) (hu2 : f 1 1 + 2 ≠ 0)
    (h3u2 : 3 * f 1 1 + 2 ≠ 0) (h4u3 : 4 * f 1 1 + 3 ≠ 0) :
    f 1 (-2) = 2 * (4 * f 1 1 + 3) / (3 * f 1 1 + 2) ∧
    f (-2) 1 = -f 1 1 / (3 * f 1 1 + 2) ∧
    f (-1) (-1) = (3 * f 1 1 + 2) / (4 * f 1 1 + 3) ∧
    (f 1 1 + 1) * ((2 * f 1 1 + 1) * f 1 (-1) - (3 * f 1 1 + 2)) = 0 := by
  set u := f 1 1
  have hu_eq : f 1 1 = u := rfl
  have h3u2' : u * 3 + 2 ≠ 0 := ne_zero_of_ring_eq h3u2 (by ring)
  have h3u2'' : 2 + u * 3 ≠ 0 := ne_zero_of_ring_eq h3u2 (by ring)
  obtain ⟨_, hf2m1, _, _, hrel⟩ := f_small_stage1 hf_skew hf_cocycle hf0r hf0l hu hu2
  rw [hu_eq] at hf2m1 hrel
  have hf1m2 : f 1 (-2) = 2 * (4 * u + 3) / (3 * u + 2) := by
    rw [eq_div_iff h3u2]; linear_combination hrel
  have hsm21 := hf_skew (-2) 1
  rw [hf1m2] at hsm21
  push_cast at hsm21
  have hfm21 : f (-2) 1 = -u / (3 * u + 2) := by
    rw [eq_div_iff h3u2]
    field_simp at hsm21
    linear_combination hsm21
  have hc6 := hf_cocycle 1 (-1) (-1)
  have h1m1 : (1 : ℤ) + -1 = 0 := by omega
  have hm1m1 : (-1 : ℤ) + -1 = -2 := by omega
  rw [h1m1, hm1m1, hf0r (-1), hf1m2, hf0l (-1)] at hc6
  push_cast at hc6
  have hfm1m1 : f (-1) (-1) = (3 * u + 2) / (4 * u + 3) := by
    rw [eq_div_iff h4u3]
    field_simp at hc6
    linear_combination -(1 / 2 : ℂ) * hc6
  have hsm11 := hf_skew (-1) 1
  push_cast at hsm11
  have hfm11 : f (-1) 1 = f 1 (-1) - 2 := by linear_combination hsm11
  have hc7 := hf_cocycle 1 (-2) 1
  have h11 : (1 : ℤ) + 1 = 2 := by omega
  have hm21 : (-2 : ℤ) + 1 = -1 := by omega
  have h1m2 : (1 : ℤ) + -2 = -1 := by omega
  rw [h11, hm21, h1m2, hfm21, hfm11, hu_eq] at hc7
  push_cast at hc7
  have hs2m2 := hf_skew 2 (-2)
  push_cast at hs2m2
  have hf2m2 : f 2 (-2) = f (-2) 2 + 4 := by linear_combination hs2m2
  have hc8 := hf_cocycle 2 (-1) (-1)
  have h2m1 : (2 : ℤ) + -1 = 1 := by omega
  rw [h2m1, hm1m1, hf2m1, hfm11, hfm1m1, hf2m2] at hc8
  push_cast at hc8
  have heq7 : u * (3 * u + 2) * f (-2) 2 + (10 * u + 6) * f 1 (-1) = 6 * (3 * u + 2) := by
    field_simp at hc7
    linear_combination hc7
  have heq8 : -u * (3 * u + 2) * f (-2) 2 + (6 * u + 2) * (4 * u + 3) * f 1 (-1) =
      6 * (3 * u + 2) * (2 * u + 1) := by
    have h4u3' : 3 + u * 4 ≠ 0 := ne_zero_of_ring_eq h4u3 (by ring)
    have h4u3'' : u * 4 + 3 ≠ 0 := ne_zero_of_ring_eq h4u3 (by ring)
    field_simp [hu, h4u3, h4u3', h4u3''] at hc8
    linear_combination hc8
  have hsum : (f 1 1 + 1) * ((2 * f 1 1 + 1) * f 1 (-1) - (3 * f 1 1 + 2)) = 0 := by
    have h12sum : 12 * ((u + 1) * ((2 * u + 1) * f 1 (-1) - (3 * u + 2))) = 0 := by
      linear_combination heq7 + heq8
    exact (mul_eq_zero.mp h12sum).resolve_left (by norm_num)
  exact ⟨hf1m2, hfm21, hfm1m1, hsum⟩

private lemma two_mul_f_one_one_add_one_ne_zero {f : ℤ → ℤ → ℂ}
    (hf_skew : ∀ m n : ℤ, f m n - f n m = ((m - n : ℤ) : ℂ))
    (hf_cocycle : ∀ m n k : ℤ,
      f m k * f n (m + k) - f n k * f m (n + k) = ((n - m : ℤ) : ℂ) * f (m + n) k)
    (hf0r : ∀ m : ℤ, f m 0 = 0) (hf0l : ∀ n : ℤ, f 0 n = -(n : ℂ)) :
    2 * f 1 1 + 1 ≠ 0 := by
  intro hbad
  have hu : f 1 1 ≠ 0 := by intro h0; rw [h0] at hbad; norm_num at hbad
  have hu2 : f 1 1 + 2 ≠ 0 :=
    ne_zero_of_ring_eq (by norm_num : (3 / 2 : ℂ) ≠ 0) (by linear_combination (1 / 2 : ℂ) * hbad)
  have h3u2 : 3 * f 1 1 + 2 ≠ 0 :=
    ne_zero_of_ring_eq (by norm_num : (1 / 2 : ℂ) ≠ 0) (by linear_combination (3 / 2 : ℂ) * hbad)
  have h4u3 : 4 * f 1 1 + 3 ≠ 0 :=
    ne_zero_of_ring_eq (by norm_num : (1 : ℂ) ≠ 0) (by linear_combination 2 * hbad)
  have hu1 : f 1 1 + 1 ≠ 0 :=
    ne_zero_of_ring_eq (by norm_num : (1 / 2 : ℂ) ≠ 0) (by linear_combination (1 / 2 : ℂ) * hbad)
  obtain ⟨_, _, _, hrel⟩ :=
    f_small_stage2 hf_skew hf_cocycle hf0r hf0l hu hu2 h3u2 h4u3
  rw [hbad] at hrel
  have hcontra : (1 / 2 : ℂ) = 0 := by
    linear_combination -(mul_eq_zero.mp hrel).resolve_left hu1 - (3 / 2 : ℂ) * hbad
  norm_num at hcontra

private lemma f_one_one_add_one_ne_zero {f ω : ℤ → ℤ → ℂ}
    (hf_skew : ∀ m n : ℤ, f m n - f n m = ((m - n : ℤ) : ℂ))
    (hf_cocycle : ∀ m n k : ℤ,
      f m k * f n (m + k) - f n k * f m (n + k) = ((n - m : ℤ) : ℂ) * f (m + n) k)
    (hω_skew : ∀ m n : ℤ, ω m n - ω n m = MHV.virasoroCocycle m n)
    (hω_cocycle : ∀ m n k : ℤ,
      f n k * ω m (n + k) - f m k * ω n (m + k) = ((m - n : ℤ) : ℂ) * ω (m + n) k)
    (hf0r : ∀ m : ℤ, f m 0 = 0) (hf0l : ∀ n : ℤ, f 0 n = -(n : ℂ)) :
    f 1 1 + 1 ≠ 0 := by
  intro hbad
  have hu1 : f 1 1 = -1 := by linear_combination hbad
  have hu : f 1 1 ≠ 0 := ne_zero_of_ring_eq (by norm_num : (-1 : ℂ) ≠ 0) hu1
  have hu2 : f 1 1 + 2 ≠ 0 :=
    ne_zero_of_ring_eq (by norm_num : (1 : ℂ) ≠ 0) (by linear_combination hu1)
  have h3u2 : 3 * f 1 1 + 2 ≠ 0 :=
    ne_zero_of_ring_eq (by norm_num : (-1 : ℂ) ≠ 0) (by linear_combination 3 * hu1)
  have h4u3 : 4 * f 1 1 + 3 ≠ 0 :=
    ne_zero_of_ring_eq (by norm_num : (-1 : ℂ) ≠ 0) (by linear_combination 4 * hu1)
  obtain ⟨_, hf2m1, _, _, _⟩ := f_small_stage1 hf_skew hf_cocycle hf0r hf0l hu hu2
  obtain ⟨_, hfm21, hfm1m1, _⟩ :=
    f_small_stage2 hf_skew hf_cocycle hf0r hf0l hu hu2 h3u2 h4u3
  rw [hu1] at hf2m1 hfm21 hfm1m1
  norm_num at hf2m1 hfm21 hfm1m1
  have hω1 := hω_cocycle 2 (-1) (-1)
  have hω2 := hω_cocycle 1 (-2) 1
  have hωs1 := hω_skew 1 (-1)
  have hωs2 := hω_skew 2 (-2)
  have h2m1 : (2 : ℤ) + -1 = 1 := by omega
  have hm1m1 : (-1 : ℤ) + -1 = -2 := by omega
  have hm21 : (-2 : ℤ) + 1 = -1 := by omega
  have h11 : (1 : ℤ) + 1 = 2 := by omega
  have h1m2 : (1 : ℤ) + -2 = -1 := by omega
  rw [h2m1, hm1m1, hfm1m1, hf2m1] at hω1
  rw [hm21, h11, h1m2, hfm21, hu1] at hω2
  rw [MHV.virasoroCocycle_def] at hωs1 hωs2
  norm_num at hωs1 hωs2
  push_cast at hω1 hω2
  have hcontra : (1 / 2 : ℂ) = 0 := by linear_combination -(hωs2 - hω1 + hω2 - 2 * hωs1)
  norm_num at hcontra

private lemma f_step_two_two {f : ℤ → ℤ → ℂ} (ε : ℂ)
    (hf_skew : ∀ m n : ℤ, f m n - f n m = ((m - n : ℤ) : ℂ))
    (hf_cocycle : ∀ m n k : ℤ,
      f m k * f n (m + k) - f n k * f m (n + k) = ((n - m : ℤ) : ℂ) * f (m + n) k)
    (hf0r : ∀ m : ℤ, f m 0 = 0) (hf0l : ∀ n : ℤ, f 0 n = -(n : ℂ))
    (hε : ε ≠ 0) (hu1 : f 1 1 = -(1 + ε) / (1 + 2 * ε))
    (h1p : 1 + ε ≠ 0) (h2p : 1 + 2 * ε ≠ 0) (h3p : 1 + 3 * ε ≠ 0)
    (h1m : 1 - ε ≠ 0) (h2m : 1 - 2 * ε ≠ 0) :
    f (-1) 2 = -2 * (1 + 2 * ε) / (1 + ε) ∧
    f 2 (-1) = (1 - ε) / (1 + ε) ∧
    f 1 2 = -2 * (1 + 2 * ε) / (1 + 3 * ε) ∧
    f 2 1 = -(1 + ε) / (1 + 3 * ε) ∧
    f 1 (-2) = 2 * (1 - 2 * ε) / (1 - ε) ∧
    f (-2) 1 = -(1 + ε) / (1 - ε) ∧
    f (-1) (-1) = (1 - ε) / (1 - 2 * ε) ∧
    f 1 (-1) = 1 - ε ∧
    f (-1) 1 = -(1 + ε) := by
  have h2p' : 1 + ε * 2 ≠ 0 := ne_zero_of_ring_eq h2p (by ring)
  have h3p' : 1 + ε * 3 ≠ 0 := ne_zero_of_ring_eq h3p (by ring)
  have h1m' : -1 + ε ≠ 0 := ne_zero_of_ring_eq (neg_ne_zero.mpr h1m) (by ring)
  have h2m' : 1 - ε * 2 ≠ 0 := ne_zero_of_ring_eq h2m (by ring)
  have hu : f 1 1 ≠ 0 := by rw [hu1]; exact div_ne_zero (neg_ne_zero.mpr h1p) h2p
  have hu2_eq : f 1 1 + 2 = (1 + 3 * ε) / (1 + 2 * ε) := by rw [hu1]; field_simp; ring
  have hu2 : f 1 1 + 2 ≠ 0 := by rw [hu2_eq]; exact div_ne_zero h3p h2p
  have h3u2_eq : 3 * f 1 1 + 2 = -(1 - ε) / (1 + 2 * ε) := by rw [hu1]; field_simp; ring
  have h3u2 : 3 * f 1 1 + 2 ≠ 0 := by rw [h3u2_eq]; exact div_ne_zero (neg_ne_zero.mpr h1m) h2p
  have h4u3_eq : 4 * f 1 1 + 3 = -(1 - 2 * ε) / (1 + 2 * ε) := by rw [hu1]; field_simp; ring
  have h4u3 : 4 * f 1 1 + 3 ≠ 0 := by rw [h4u3_eq]; exact div_ne_zero (neg_ne_zero.mpr h2m) h2p
  obtain ⟨hfm12, hf2m1, hf12, hf21, _⟩ :=
    f_small_stage1 hf_skew hf_cocycle hf0r hf0l hu hu2
  obtain ⟨hf1m2, hfm21, hfm1m1, hrel⟩ :=
    f_small_stage2 hf_skew hf_cocycle hf0r hf0l hu hu2 h3u2 h4u3
  have hf1m1 : f 1 (-1) = 1 - ε := by
    have hu1p : f 1 1 + 1 ≠ 0 := by
      have heq : f 1 1 + 1 = ε / (1 + 2 * ε) := by rw [hu1]; field_simp; ring
      rw [heq]; exact div_ne_zero hε h2p
    have hlin := (mul_eq_zero.mp hrel).resolve_left hu1p
    rw [hu1] at hlin
    field_simp at hlin
    linear_combination -hlin
  have hsm11 := hf_skew (-1) 1
  rw [hf1m1] at hsm11
  push_cast at hsm11
  have hfm11 : f (-1) 1 = -(1 + ε) := by linear_combination hsm11
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, hf1m1, hfm11⟩
  · rw [hfm12, hu1]; field_simp
  · rw [hf2m1, hu1]; field_simp; ring
  · rw [hf12, hu2_eq]; field_simp [h2p, h3p]
  · rw [hf21, hu2_eq, hu1]; field_simp [h2p, h3p]
  · rw [hf1m2, h3u2_eq, h4u3_eq]; field_simp [h1m, h2p]
  · rw [hfm21, h3u2_eq, hu1]; field_simp [h1m, h2p]
  · rw [hfm1m1, h3u2_eq, h4u3_eq]; field_simp [h1m, h2m, h2p]

private lemma f_one_and_neg_one_pos_step {f : ℤ → ℤ → ℂ} {ε : ℂ}
    (hf_skew : ∀ m n : ℤ, f m n - f n m = ((m - n : ℤ) : ℂ))
    (hf_cocycle : ∀ m n k : ℤ,
      f m k * f n (m + k) - f n k * f m (n + k) = ((n - m : ℤ) : ℂ) * f (m + n) k)
    (hf0r : ∀ m : ℤ, f m 0 = 0) (hf0l : ∀ n : ℤ, f 0 n = -(n : ℂ))
    {k : ℤ} (hk : (k : ℂ) ≠ 0) (hk2 : ((k + 2 : ℤ) : ℂ) ≠ 0)
    (hdk : 1 + ε * (k : ℂ) ≠ 0) (hdk1 : 1 + ε * ((k + 1 : ℤ) : ℂ) ≠ 0)
    (hdk2 : 1 + ε * ((k + 2 : ℤ) : ℂ) ≠ 0)
    (ih1 : f 1 k = -(k : ℂ) * (1 + ε * (k : ℂ)) / (1 + ε * ((k + 1 : ℤ) : ℂ)))
    (ih2 : f (-1) (k + 1) = -((k + 1 : ℤ) : ℂ) * (1 + ε * ((k + 1 : ℤ) : ℂ)) / (1 + ε * (k : ℂ))) :
    f 1 (k + 1) = -((k + 1 : ℤ) : ℂ) * (1 + ε * ((k + 1 : ℤ) : ℂ)) / (1 + ε * ((k + 2 : ℤ) : ℂ)) ∧
    f (-1) (k + 2) =
      -((k + 2 : ℤ) : ℂ) * (1 + ε * ((k + 2 : ℤ) : ℂ)) / (1 + ε * ((k + 1 : ℤ) : ℂ)) := by
  have hdk' : 1 + (k : ℂ) * ε ≠ 0 := ne_zero_of_ring_eq hdk (by ring)
  have hsk1 := hf_skew (k + 1) (-1)
  have hsum1 : k + 1 + -1 = k := by omega
  rw [ih2] at hsk1
  push_cast at hsk1 hdk1 hdk2
  have hdk1' : 1 + ((k : ℂ) + 1) * ε ≠ 0 := ne_zero_of_ring_eq hdk1 (by ring)
  have hfk1m1 : f (k + 1) (-1) = (1 - ε) / (1 + ε * (k : ℂ)) := by
    field_simp at hsk1 ⊢
    linear_combination hsk1
  have hc_k2 := hf_cocycle 1 (k + 1) (-1)
  have h1m1 : (1 : ℤ) + -1 = 0 := by omega
  have h1k1 : (1 : ℤ) + (k + 1) = k + 2 := by omega
  rw [h1m1, hsum1, h1k1, hf0r (k + 1), hfk1m1, ih1] at hc_k2
  push_cast at hc_k2
  have hfk2m1 : f (k + 2) (-1) = (1 - ε) / (1 + ε * ((k : ℂ) + 1)) := by
    field_simp at hc_k2 ⊢
    apply mul_left_cancel₀ hk
    linear_combination -hc_k2
  have hsk2 := hf_skew (k + 2) (-1)
  rw [hfk2m1] at hsk2
  push_cast at hsk2
  have hfm1k2 : f (-1) (k + 2) =
      -((k + 2 : ℤ) : ℂ) * (1 + ε * ((k + 2 : ℤ) : ℂ)) / (1 + ε * ((k + 1 : ℤ) : ℂ)) := by
    push_cast
    field_simp at hsk2 ⊢
    linear_combination -hsk2
  have hc_step := hf_cocycle 1 (-1) (k + 1)
  have hm1k1 : (-1 : ℤ) + (k + 1) = k := by omega
  rw [h1m1, h1k1, hm1k1, hf0l (k + 1), ih1, ih2, hfm1k2] at hc_step
  push_cast at hc_step hk2
  have hdk2' : 1 + ((k : ℂ) + 2) * ε ≠ 0 := ne_zero_of_ring_eq hdk2 (by ring)
  have hfk1 : f 1 (k + 1) =
      -((k + 1 : ℤ) : ℂ) * (1 + ε * ((k + 1 : ℤ) : ℂ)) / (1 + ε * ((k + 2 : ℤ) : ℂ)) := by
    push_cast; rw [eq_div_iff hdk2]
    field_simp [hdk1, hdk1', hdk2] at hc_step
    apply mul_left_cancel₀ hk2
    linear_combination -hc_step
  exact ⟨hfk1, hfm1k2⟩

private lemma f_one_and_neg_one_neg_step {f : ℤ → ℤ → ℂ} {ε : ℂ}
    (hf_skew : ∀ m n : ℤ, f m n - f n m = ((m - n : ℤ) : ℂ))
    (hf_cocycle : ∀ m n k : ℤ,
      f m k * f n (m + k) - f n k * f m (n + k) = ((n - m : ℤ) : ℂ) * f (m + n) k)
    (hf0r : ∀ m : ℤ, f m 0 = 0) (hf0l : ∀ n : ℤ, f 0 n = -(n : ℂ))
    {k : ℤ} (hk1 : ((k + 1 : ℤ) : ℂ) ≠ 0) (hkm1 : ((k - 1 : ℤ) : ℂ) ≠ 0)
    (hdk : 1 + ε * (k : ℂ) ≠ 0) (hdkm1 : 1 + ε * ((k - 1 : ℤ) : ℂ) ≠ 0)
    (hdkp1 : 1 + ε * ((k + 1 : ℤ) : ℂ) ≠ 0)
    (ih1 : f 1 k = -(k : ℂ) * (1 + ε * (k : ℂ)) / (1 + ε * ((k + 1 : ℤ) : ℂ)))
    (ih2 : f (-1) (k + 1) = -((k + 1 : ℤ) : ℂ) * (1 + ε * ((k + 1 : ℤ) : ℂ)) / (1 + ε * (k : ℂ))) :
    f 1 (k - 1) = -((k - 1 : ℤ) : ℂ) * (1 + ε * ((k - 1 : ℤ) : ℂ)) / (1 + ε * (k : ℂ)) ∧
    f (-1) k = -(k : ℂ) * (1 + ε * (k : ℂ)) / (1 + ε * ((k - 1 : ℤ) : ℂ)) := by
  have hdk' : 1 + (k : ℂ) * ε ≠ 0 := ne_zero_of_ring_eq hdk (by ring)
  have hsk1 := hf_skew k 1
  rw [ih1] at hsk1
  push_cast at hsk1 hdkp1 hdkm1 hk1 hkm1
  have hdkp1' : 1 + ((k : ℂ) + 1) * ε ≠ 0 := ne_zero_of_ring_eq hdkp1 (by ring)
  have hdkm1' : 1 + ((k : ℂ) - 1) * ε ≠ 0 := ne_zero_of_ring_eq hdkm1 (by ring)
  have hfk1 : f k 1 = -(1 + ε) / (1 + ε * ((k : ℂ) + 1)) := by
    field_simp at hsk1 ⊢
    linear_combination hsk1
  have hc1 := hf_cocycle (-1) k 1
  have hm1k : (-1 : ℤ) + k = k - 1 := by omega
  have hm11 : (-1 : ℤ) + 1 = 0 := by omega
  have hkm1_sub : k - (-1 : ℤ) = k + 1 := by omega
  rw [hm11, hm1k, hkm1_sub, hf0r k, hfk1, ih2] at hc1
  push_cast at hc1
  have hfkm11 : f (k - 1) 1 = -(1 + ε) / (1 + ε * (k : ℂ)) := by
    field_simp at hc1 ⊢
    apply mul_left_cancel₀ hk1
    linear_combination -hc1
  have hskm1 := hf_skew (k - 1) 1
  rw [hfkm11] at hskm1
  push_cast at hskm1
  have hf1km1 : f 1 (k - 1) =
      -((k - 1 : ℤ) : ℂ) * (1 + ε * ((k - 1 : ℤ) : ℂ)) / (1 + ε * (k : ℂ)) := by
    push_cast
    field_simp at hskm1 ⊢
    linear_combination -hskm1
  have hc2 := hf_cocycle 1 (-1) k
  have h1m1 : (1 : ℤ) + -1 = 0 := by omega
  have h1k : (1 : ℤ) + k = k + 1 := by omega
  rw [h1m1, h1k, hm1k, hf0l k, ih1, ih2, hf1km1] at hc2
  push_cast at hc2
  have hfm1k : f (-1) k = -(k : ℂ) * (1 + ε * (k : ℂ)) / (1 + ε * ((k - 1 : ℤ) : ℂ)) := by
    push_cast; rw [eq_div_iff hdkm1]
    field_simp [hdkp1, hdkm1, hdk'] at hc2
    apply mul_left_cancel₀ hkm1
    linear_combination hc2
  exact ⟨hf1km1, hfm1k⟩

private lemma one_add_eps_mul_ne_zero {f : ℤ → ℤ → ℂ} {ε : ℂ}
    (hf_skew : ∀ m n : ℤ, f m n - f n m = ((m - n : ℤ) : ℂ))
    (hf_cocycle : ∀ m n k : ℤ,
      f m k * f n (m + k) - f n k * f m (n + k) = ((n - m : ℤ) : ℂ) * f (m + n) k)
    (hf0r : ∀ m : ℤ, f m 0 = 0) (hf0l : ∀ n : ℤ, f 0 n = -(n : ℂ))
    (hε : ε ≠ 0) (hu1 : f 1 1 = -(1 + ε) / (1 + 2 * ε))
    (h1p : 1 + ε ≠ 0) (h2p : 1 + 2 * ε ≠ 0) :
    ∀ z : ℤ, 1 + ε * (z : ℂ) ≠ 0 := by
  intro z hz
  have hinj : ∀ j : ℤ, j ≠ z → 1 + ε * (j : ℂ) ≠ 0 := by
    intro j hj hjz
    have hdiff : ε * ((j : ℂ) - (z : ℂ)) = 0 := by linear_combination hjz - hz
    rcases mul_eq_zero.mp hdiff with rfl | hsub
    · exact hε rfl
    · exact hj (Int.cast_inj.mp (sub_eq_zero.mp hsub))
  have hz0 : z ≠ 0 := by
    intro h0; subst h0; exact one_ne_zero (by linear_combination hz)
  have hz1 : z ≠ 1 := by
    intro h1; subst h1; exact h1p (by simp only [Int.cast_one, mul_one] at hz; exact hz)
  have hz2 : z ≠ 2 := by
    intro h2; subst h2; apply h2p
    linear_combination (by simp only [Int.cast_ofNat] at hz; exact hz : 1 + ε * 2 = 0)
  by_cases hzpos : 0 < z
  · have hz3 : 3 ≤ z := by omega
    have hind : ∀ n : ℕ, 1 ≤ n → (n : ℤ) + 1 < z →
        f 1 (n : ℤ) = -(n : ℂ) * (1 + ε * (n : ℂ)) / (1 + ε * (((n : ℤ) + 1 : ℤ) : ℂ)) ∧
        f (-1) ((n : ℤ) + 1) =
          -(((n : ℤ) + 1 : ℤ) : ℂ) * (1 + ε * (((n : ℤ) + 1 : ℤ) : ℂ)) /
            (1 + ε * (n : ℂ)) := by
      intro n hn hnz
      induction n, hn using Nat.le_induction with
      | base =>
        simp only [Nat.cast_one]
        refine ⟨by rw [hu1]; push_cast; ring, ?_⟩
        have hc1 := f_one_one_mul_neg_one_two hf_cocycle hf0r hf0l
        rw [hu1] at hc1
        push_cast
        have hne : -(1 + ε) / (1 + 2 * ε) ≠ 0 := div_ne_zero (neg_ne_zero.mpr h1p) h2p
        apply mul_left_cancel₀ hne
        have h2p' : 1 + ε * 2 ≠ 0 := ne_zero_of_ring_eq h2p (by ring)
        field_simp at hc1 ⊢
        linear_combination hc1
      | succ m hm ih =>
        obtain ⟨ih1, ih2⟩ := ih (by omega)
        have hstep := f_one_and_neg_one_pos_step hf_skew hf_cocycle hf0r hf0l
          (Int.cast_ne_zero.mpr (by omega : (m : ℤ) ≠ 0))
          (Int.cast_ne_zero.mpr (by omega : (m : ℤ) + 2 ≠ 0))
          (hinj (m : ℤ) (by omega)) (hinj ((m : ℤ) + 1) (by omega))
          (hinj ((m : ℤ) + 2) (by omega)) ih1 ih2
        have hcast_m : ((m + 1 : ℕ) : ℤ) = (m : ℤ) + 1 := by push_cast; ring
        have h2 : (m : ℤ) + 1 + 1 = (m : ℤ) + 2 := by ring
        rw [hcast_m, h2]
        push_cast at hstep ⊢
        exact hstep
    have hzm2 : 1 ≤ (z - 2).toNat ∧ ((z - 2).toNat : ℤ) + 1 < z := by omega
    obtain ⟨ih1, ih2⟩ := hind (z - 2).toNat hzm2.1 hzm2.2
    have hcast : ((z - 2).toNat : ℤ) = z - 2 := by omega
    have hcast_c : (((z - 2).toNat : ℤ) : ℂ) = ((z - 2 : ℤ) : ℂ) := congrArg Int.cast hcast
    push_cast at hcast_c
    rw [hcast] at ih1 ih2
    have hcast' : z - 2 + 1 = z - 1 := by omega
    rw [hcast'] at ih1 ih2
    push_cast at ih1 ih2
    rw [hcast_c] at ih1 ih2
    have hdzm1 : 1 + ε * ((z - 1 : ℤ) : ℂ) ≠ 0 := hinj (z - 1) (by omega)
    have hdzm2 : 1 + ε * ((z - 2 : ℤ) : ℂ) ≠ 0 := hinj (z - 2) (by omega)
    have hsk1 := hf_skew (z - 1) (-1)
    have hsum1 : z - 1 + -1 = z - 2 := by omega
    rw [ih2] at hsk1
    push_cast at hsk1 hdzm1 hdzm2
    have hdzm1' : 1 + ((z : ℂ) - 1) * ε ≠ 0 := ne_zero_of_ring_eq hdzm1 (by ring)
    have hdzm2' : 1 + ((z : ℂ) - 2) * ε ≠ 0 := ne_zero_of_ring_eq hdzm2 (by ring)
    have hfzm1 : f (z - 1) (-1) = (1 - ε) / (1 + ε * ((z : ℂ) - 2)) := by
      field_simp at hsk1 ⊢
      linear_combination hsk1
    have hc_z := hf_cocycle 1 (z - 1) (-1)
    have h1m1 : (1 : ℤ) + -1 = 0 := by omega
    have h1z : (1 : ℤ) + (z - 1) = z := by omega
    rw [h1m1, hsum1, h1z, hf0r (z - 1), hfzm1, ih1] at hc_z
    push_cast at hc_z
    have hz2pos : (z : ℂ) - 2 ≠ 0 := by
      have h : ((z - 2 : ℤ) : ℂ) ≠ 0 := Int.cast_ne_zero.mpr (by omega)
      push_cast at h; exact h
    have hfz1m1 : f z (-1) = (1 - ε) / (1 + ε * ((z : ℂ) - 1)) := by
      field_simp at hc_z ⊢
      apply mul_left_cancel₀ hz2pos
      linear_combination -hc_z
    have hsk2 := hf_skew z (-1)
    rw [hfz1m1] at hsk2
    push_cast at hsk2
    have hfm1z : f (-1) z = -(z : ℂ) * (1 + ε * (z : ℂ)) / (1 + ε * ((z : ℂ) - 1)) := by
      field_simp at hsk2 ⊢
      linear_combination -hsk2
    have hfm1z0 : f (-1) z = 0 := by rw [hfm1z, hz]; simp
    have hc_fin := hf_cocycle 1 (-1) (z - 1)
    have hm1zm1 : (-1 : ℤ) + (z - 1) = z - 2 := by omega
    rw [h1m1, h1z, hm1zm1, hf0l (z - 1), ih1, ih2, hfm1z0] at hc_fin
    push_cast at hc_fin
    have hcontra : ((z : ℂ) - 1) * (z : ℂ) = 0 := by
      field_simp at hc_fin ⊢
      linear_combination -hc_fin
    have hz10 : (z : ℂ) - 1 ≠ 0 := by
      have h : ((z - 1 : ℤ) : ℂ) ≠ 0 := Int.cast_ne_zero.mpr (by omega)
      push_cast at h; exact h
    exact hz0 (Int.cast_eq_zero.mp ((mul_eq_zero.mp hcontra).resolve_left hz10))
  · by_cases hzm1 : z = -1
    · subst hzm1
      simp only [Int.reduceNeg, Int.cast_neg, Int.cast_one] at hz
      have hε1 : ε = 1 := by linear_combination -hz
      have hu : f 1 1 ≠ 0 := by rw [hu1, hε1]; norm_num
      have hu2 : f 1 1 + 2 ≠ 0 := by rw [hu1, hε1]; norm_num
      obtain ⟨_, _, _, _, hrel⟩ := f_small_stage1 hf_skew hf_cocycle hf0r hf0l hu hu2
      rw [hu1, hε1] at hrel
      norm_num at hrel
    · have hz2neg : z ≤ -2 := by omega
      have h3p : 1 + 3 * ε ≠ 0 := by
        have h := hinj 3 (by omega); push_cast at h; exact ne_zero_of_ring_eq h (by ring)
      have h1m : 1 - ε ≠ 0 := by
        have h := hinj (-1) (by omega); push_cast at h; exact ne_zero_of_ring_eq h (by ring)
      by_cases hzm2 : z = -2
      · subst hzm2
        simp only [Int.reduceNeg, Int.cast_neg, Int.cast_ofNat] at hz
        have hε2 : ε = 1 / 2 := by linear_combination -(1 / 2 : ℂ) * hz
        have hu : f 1 1 ≠ 0 := by rw [hu1, hε2]; norm_num
        have hu2 : f 1 1 + 2 ≠ 0 := by rw [hu1, hε2]; norm_num
        obtain ⟨_, _, _, _, hrel⟩ := f_small_stage1 hf_skew hf_cocycle hf0r hf0l hu hu2
        rw [hu1, hε2] at hrel
        norm_num at hrel
        have hc6 := hf_cocycle 1 (-1) (-1)
        have h1m1 : (1 : ℤ) + -1 = 0 := by omega
        have hm1m1 : (-1 : ℤ) + -1 = -2 := by omega
        rw [h1m1, hm1m1, hf0r (-1), hrel, hf0l (-1)] at hc6
        push_cast at hc6
        norm_num at hc6
      · have hz3neg : z ≤ -3 := by omega
        have h2m : 1 - 2 * ε ≠ 0 := by
          have h := hinj (-2) (by omega); push_cast at h; exact ne_zero_of_ring_eq h (by ring)
        obtain ⟨_, _, _, _, hf1m2, _, hfm1m1, _, _⟩ :=
          f_step_two_two ε hf_skew hf_cocycle hf0r hf0l hε hu1 h1p h2p h3p h1m h2m
        have hind_neg : ∀ n : ℕ, 2 ≤ n → z + 1 < -(n : ℤ) →
            f 1 (-(n : ℤ)) =
              -(-(n : ℤ) : ℂ) * (1 + ε * (-(n : ℤ) : ℂ)) /
                (1 + ε * ((-(n : ℤ) + 1 : ℤ) : ℂ)) ∧
            f (-1) (-(n : ℤ) + 1) =
              -((-(n : ℤ) + 1 : ℤ) : ℂ) * (1 + ε * ((-(n : ℤ) + 1 : ℤ) : ℂ)) /
                (1 + ε * (-(n : ℤ) : ℂ)) := by
          intro n hn hnz
          induction n, hn using Nat.le_induction with
          | base =>
            norm_num
            refine ⟨by rw [hf1m2]; ring, by rw [hfm1m1]; ring⟩
          | succ m hm ih =>
            obtain ⟨ih1, ih2⟩ := ih (by omega)
            push_cast at ih1 ih2
            have hstep := f_one_and_neg_one_neg_step hf_skew hf_cocycle hf0r hf0l
              (Int.cast_ne_zero.mpr (by omega : -(m : ℤ) + 1 ≠ 0))
              (Int.cast_ne_zero.mpr (by omega : -(m : ℤ) - 1 ≠ 0))
              (hinj (-(m : ℤ)) (by omega)) (hinj (-(m : ℤ) - 1) (by omega))
              (hinj (-(m : ℤ) + 1) (by omega))
              (by push_cast; exact ih1) (by push_cast; exact ih2)
            have hcast0 : ((m + 1 : ℕ) : ℤ) = (m : ℤ) + 1 := by push_cast; ring
            have hcast1 : -((m : ℤ) + 1) = -(m : ℤ) - 1 := by ring
            have hcast2 : -(m : ℤ) - 1 + 1 = -(m : ℤ) := by ring
            rw [hcast0, hcast1, hcast2]
            push_cast at hstep ⊢
            have he_m1 : -(m : ℂ) - 1 = -((m : ℂ) + 1) := by ring
            rw [he_m1] at hstep
            exact hstep
        have hbase_z :
            f 1 (z + 1) =
              -((z + 1 : ℤ) : ℂ) * (1 + ε * ((z + 1 : ℤ) : ℂ)) /
                (1 + ε * ((z + 2 : ℤ) : ℂ)) ∧
            f (-1) (z + 2) =
              -((z + 2 : ℤ) : ℂ) * (1 + ε * ((z + 2 : ℤ) : ℂ)) /
                (1 + ε * ((z + 1 : ℤ) : ℂ)) := by
          by_cases hz3 : z = -3
          · subst hz3
            norm_num
            refine ⟨by rw [hf1m2]; ring, by rw [hfm1m1]; ring⟩
          · have hzp2 : 2 ≤ (-z - 2).toNat ∧ z + 1 < -((-z - 2).toNat : ℤ) := by omega
            obtain ⟨ih1_2, ih2_2⟩ := hind_neg (-z - 2).toNat hzp2.1 hzp2.2
            have hcast4 : -((-z - 2).toNat : ℤ) = z + 2 := by omega
            have hcast4_c : -(((-z - 2).toNat : ℤ) : ℂ) = ((z + 2 : ℤ) : ℂ) := by
              rw [← Int.cast_neg, hcast4]
            push_cast at hcast4_c
            rw [hcast4] at ih1_2 ih2_2
            have hcast5 : z + 2 + 1 = z + 3 := by omega
            rw [hcast5] at ih1_2 ih2_2
            push_cast at ih1_2 ih2_2
            rw [hcast4_c] at ih1_2 ih2_2
            have hstep := f_one_and_neg_one_neg_step hf_skew hf_cocycle hf0r hf0l
              (Int.cast_ne_zero.mpr (by omega : z + 2 + 1 ≠ 0))
              (Int.cast_ne_zero.mpr (by omega : z + 2 - 1 ≠ 0))
              (hinj (z + 2) (by omega)) (hinj (z + 2 - 1) (by omega))
              (hinj (z + 2 + 1) (by omega))
              (by push_cast; rw [show (z : ℂ) + 2 + 1 = (z : ℂ) + 3 by ring]; exact ih1_2)
              (by rw [hcast5]; push_cast; exact ih2_2)
            have hcast6 : z + 2 - 1 = z + 1 := by omega
            rw [hcast6] at hstep
            push_cast at hstep ⊢
            exact hstep
        obtain ⟨ih1_z1, ih2⟩ := hbase_z
        push_cast at ih1_z1 ih2
        have hdz1 : 1 + ε * ((z + 1 : ℤ) : ℂ) ≠ 0 := hinj (z + 1) (by omega)
        have hdz2 : 1 + ε * ((z + 2 : ℤ) : ℂ) ≠ 0 := hinj (z + 2) (by omega)
        push_cast at hdz1 hdz2
        have hdz1' : 1 + ((z : ℂ) + 1) * ε ≠ 0 := ne_zero_of_ring_eq hdz1 (by ring)
        have hdz2' : 1 + ((z : ℂ) + 2) * ε ≠ 0 := ne_zero_of_ring_eq hdz2 (by ring)
        have hsk2 := hf_skew (z + 2) (-1)
        rw [ih2] at hsk2
        push_cast at hsk2
        have hfz2m1 : f (z + 2) (-1) = (1 - ε) / (1 + ε * ((z : ℂ) + 1)) := by
          field_simp at hsk2 ⊢
          linear_combination hsk2
        have hsk1 := hf_skew (z + 1) (-1)
        have hsumk1 : z + 1 + -1 = z := by omega
        push_cast at hsk1
        have hfz1m1 : f (z + 1) (-1) = f (-1) (z + 1) + ((z : ℂ) + 2) := by
          linear_combination hsk1
        have hc_z := hf_cocycle 1 (z + 1) (-1)
        have h1m1 : (1 : ℤ) + -1 = 0 := by omega
        have h1z1 : (1 : ℤ) + (z + 1) = z + 2 := by omega
        rw [h1m1, hsumk1, h1z1, hf0r (z + 1), hfz1m1, hfz2m1] at hc_z
        push_cast at hc_z
        have hc_e2 := hf_cocycle 1 (-1) (z + 1)
        have hm1z1 : (-1 : ℤ) + (z + 1) = z := by omega
        rw [h1m1, h1z1, hm1z1, hf0l (z + 1), ih1_z1, ih2] at hc_e2
        push_cast at hc_e2
        have hc_e2' :
            ((z : ℂ) + 1) * ((z : ℂ) + 2) - f (-1) (z + 1) * f 1 z = 2 * ((z : ℂ) + 1) := by
          field_simp [hdz1, hdz2] at hc_e2
          linear_combination hc_e2
        have hz2ne : (z : ℂ) + 2 ≠ 0 := by
          have h : ((z + 2 : ℤ) : ℂ) ≠ 0 := Int.cast_ne_zero.mpr (by omega)
          push_cast at h; exact h
        have hf1z0 : f 1 z = 0 := by
          have heps1 : 1 + ε * ((z : ℂ) + 1) = ε := by linear_combination hz
          have heps2 : 1 - ε = -((z : ℂ) + 1) * ε := by linear_combination hz
          rw [heps1, heps2] at hc_z
          have hrat : -((z : ℂ) + 1) * ε / ε = -((z : ℂ) + 1) := mul_div_cancel_right₀ _ hε
          rw [hrat] at hc_z
          have hprod : ((z : ℂ) + 2) * f 1 z = 0 := by linear_combination -hc_z + hc_e2'
          exact (mul_eq_zero.mp hprod).resolve_left hz2ne
        rw [hf1z0] at hc_e2'
        have hcontra : ((z : ℂ) + 1) * (z : ℂ) = 0 := by linear_combination hc_e2'
        have hz1ne : (z : ℂ) + 1 ≠ 0 := by
          have h : ((z + 1 : ℤ) : ℂ) ≠ 0 := Int.cast_ne_zero.mpr (by omega)
          push_cast at h; exact h
        exact hz0 (Int.cast_eq_zero.mp ((mul_eq_zero.mp hcontra).resolve_left hz1ne))

private lemma f_eq_formula {f : ℤ → ℤ → ℂ} {ε : ℂ}
    (hf_skew : ∀ m n : ℤ, f m n - f n m = ((m - n : ℤ) : ℂ))
    (hf_cocycle : ∀ m n k : ℤ,
      f m k * f n (m + k) - f n k * f m (n + k) = ((n - m : ℤ) : ℂ) * f (m + n) k)
    (hf0r : ∀ m : ℤ, f m 0 = 0) (hf0l : ∀ n : ℤ, f 0 n = -(n : ℂ))
    (hε : ε ≠ 0) (hu1 : f 1 1 = -(1 + ε) / (1 + 2 * ε))
    (hden : ∀ z : ℤ, 1 + ε * (z : ℂ) ≠ 0) :
    ∀ m n : ℤ, f m n = -(n : ℂ) * (1 + ε * (n : ℂ)) / (1 + ε * ((m + n : ℤ) : ℂ)) := by
  have h1p : 1 + ε ≠ 0 := by
    have h := hden 1; push_cast at h; exact ne_zero_of_ring_eq h (by ring)
  have h2p : 1 + 2 * ε ≠ 0 := by
    have h := hden 2; push_cast at h; exact ne_zero_of_ring_eq h (by ring)
  have h3p : 1 + 3 * ε ≠ 0 := by
    have h := hden 3; push_cast at h; exact ne_zero_of_ring_eq h (by ring)
  have h1m : 1 - ε ≠ 0 := by
    have h := hden (-1); push_cast at h; exact ne_zero_of_ring_eq h (by ring)
  have h2m : 1 - 2 * ε ≠ 0 := by
    have h := hden (-2); push_cast at h; exact ne_zero_of_ring_eq h (by ring)
  obtain ⟨hfm12, hf2m1, _, _, hf1m2, hfm21, hfm1m1, hf1m1, hfm11⟩ :=
    f_step_two_two ε hf_skew hf_cocycle hf0r hf0l hε hu1 h1p h2p h3p h1m h2m
  have hpos1 : ∀ n : ℕ, 1 ≤ n →
      f 1 (n : ℤ) = -(n : ℂ) * (1 + ε * (n : ℂ)) / (1 + ε * (((n : ℤ) + 1 : ℤ) : ℂ)) ∧
      f (-1) ((n : ℤ) + 1) =
        -(((n : ℤ) + 1 : ℤ) : ℂ) * (1 + ε * (((n : ℤ) + 1 : ℤ) : ℂ)) /
          (1 + ε * (n : ℂ)) := by
    intro n hn
    induction n, hn using Nat.le_induction with
    | base =>
      simp only [Nat.cast_one]
      have h11 : (1 : ℤ) + 1 = 2 := by omega
      rw [h11]
      exact ⟨by rw [hu1]; push_cast; ring, by rw [hfm12]; push_cast; ring⟩
    | succ m hm ih =>
      obtain ⟨ih1, ih2⟩ := ih
      have hstep := f_one_and_neg_one_pos_step hf_skew hf_cocycle hf0r hf0l
        (Int.cast_ne_zero.mpr (by omega : (m : ℤ) ≠ 0))
        (Int.cast_ne_zero.mpr (by omega : (m : ℤ) + 2 ≠ 0))
        (hden (m : ℤ)) (hden ((m : ℤ) + 1)) (hden ((m : ℤ) + 2)) ih1 ih2
      have hcast_m : ((m + 1 : ℕ) : ℤ) = (m : ℤ) + 1 := by push_cast; ring
      have h2 : (m : ℤ) + 1 + 1 = (m : ℤ) + 2 := by ring
      rw [hcast_m, h2]
      push_cast at hstep ⊢
      exact hstep
  have hneg1 : ∀ n : ℕ, 2 ≤ n →
      f 1 (-(n : ℤ)) =
        -(-(n : ℤ) : ℂ) * (1 + ε * (-(n : ℤ) : ℂ)) /
          (1 + ε * ((-(n : ℤ) + 1 : ℤ) : ℂ)) ∧
      f (-1) (-(n : ℤ) + 1) =
        -((-(n : ℤ) + 1 : ℤ) : ℂ) * (1 + ε * ((-(n : ℤ) + 1 : ℤ) : ℂ)) /
          (1 + ε * (-(n : ℤ) : ℂ)) := by
    intro n hn
    induction n, hn using Nat.le_induction with
    | base =>
      norm_num
      refine ⟨by rw [hf1m2]; ring, by rw [hfm1m1]; ring⟩
    | succ m hm ih =>
      obtain ⟨ih1, ih2⟩ := ih
      have hstep := f_one_and_neg_one_neg_step hf_skew hf_cocycle hf0r hf0l
        (Int.cast_ne_zero.mpr (by omega : -(m : ℤ) + 1 ≠ 0))
        (Int.cast_ne_zero.mpr (by omega : -(m : ℤ) - 1 ≠ 0))
        (hden (-(m : ℤ))) (hden (-(m : ℤ) - 1)) (hden (-(m : ℤ) + 1))
        (by push_cast at ih1 ⊢; exact ih1) (by push_cast at ih2 ⊢; exact ih2)
      have hcast0 : ((m + 1 : ℕ) : ℤ) = (m : ℤ) + 1 := by push_cast; ring
      have hcast1 : -((m : ℤ) + 1) = -(m : ℤ) - 1 := by ring
      have hcast2 : -(m : ℤ) - 1 + 1 = -(m : ℤ) := by ring
      rw [hcast0, hcast1, hcast2]
      push_cast at hstep ⊢
      have he_m1 : -(m : ℂ) - 1 = -((m : ℂ) + 1) := by ring
      rw [he_m1] at hstep
      exact hstep
  have hf1_all : ∀ n : ℤ,
      f 1 n = -(n : ℂ) * (1 + ε * (n : ℂ)) / (1 + ε * ((1 + n : ℤ) : ℂ)) := by
    intro n
    rcases lt_trichotomy n 0 with hn | rfl | hn
    · by_cases hnm1 : n = -1
      · subst hnm1; rw [hf1m1]; push_cast; ring
      · have h1 := (hneg1 (-n).toNat (by omega)).1
        have hcast : -((-n).toNat : ℤ) = n := by omega
        have hcast_c : -(((-n).toNat : ℤ) : ℂ) = (n : ℂ) := by
          rw [← Int.cast_neg, hcast]
        push_cast at hcast_c
        rw [hcast] at h1
        have hcast' : n + 1 = 1 + n := by omega
        rw [hcast'] at h1
        push_cast at h1 ⊢
        rw [hcast_c] at h1
        exact h1
    · rw [hf0r 1]; simp
    · have h1 := (hpos1 n.toNat (by omega)).1
      have hcast : (n.toNat : ℤ) = n := by omega
      have hcast_c : ((n.toNat : ℤ) : ℂ) = (n : ℂ) := congrArg Int.cast hcast
      push_cast at hcast_c
      rw [hcast] at h1
      have hcast' : n + 1 = 1 + n := by omega
      rw [hcast'] at h1
      push_cast at h1 ⊢
      rw [hcast_c] at h1
      exact h1
  have hfm1_all : ∀ n : ℤ,
      f (-1) n = -(n : ℂ) * (1 + ε * (n : ℂ)) / (1 + ε * ((-1 + n : ℤ) : ℂ)) := by
    intro n
    rcases lt_trichotomy n 0 with hn | rfl | hn
    · have h2 := (hneg1 (-n + 1).toNat (by omega)).2
      have hcast : -((-n + 1).toNat : ℤ) = -1 + n := by omega
      have hcast_c : -(((-n + 1).toNat : ℤ) : ℂ) = ((-1 + n : ℤ) : ℂ) := by
        rw [← Int.cast_neg, hcast]
      push_cast at hcast_c
      rw [hcast] at h2
      have hcast' : -1 + n + 1 = n := by omega
      rw [hcast'] at h2
      push_cast at h2 ⊢
      rw [hcast_c] at h2
      exact h2
    · rw [hf0r (-1)]; simp
    · by_cases hn1 : n = 1
      · subst hn1; rw [hfm11]; push_cast; ring
      · have h2 := (hpos1 (n - 1).toNat (by omega)).2
        have hcast' : ((n - 1).toNat : ℤ) = -1 + n := by omega
        have hcast_c : (((n - 1).toNat : ℤ) : ℂ) = ((-1 + n : ℤ) : ℂ) :=
          congrArg Int.cast hcast'
        push_cast at hcast_c
        rw [hcast'] at h2
        have hcast'' : -1 + n + 1 = n := by omega
        rw [hcast''] at h2
        push_cast at h2 ⊢
        rw [hcast_c] at h2
        exact h2
  have hfm22 : f (-2) 2 = -2 * (1 + 2 * ε) := by
    have hc := hf_cocycle 1 (-2) 1
    have h11 : (1 : ℤ) + 1 = 2 := by omega
    have hm21 : (-2 : ℤ) + 1 = -1 := by omega
    have h1m2 : (1 : ℤ) + -2 = -1 := by omega
    have hm2m1 : (-2 : ℤ) - 1 = -3 := by omega
    rw [h11, hm21, h1m2, hm2m1, hu1, hfm21, hf1m1, hfm11] at hc
    push_cast at hc
    have h2p' : 1 + ε * 2 ≠ 0 := ne_zero_of_ring_eq h2p (by ring)
    field_simp [h2p'] at hc
    linear_combination -hc
  have hf2m2 : f 2 (-2) = 2 - 4 * ε := by
    have hsk := hf_skew 2 (-2)
    rw [hfm22] at hsk
    push_cast at hsk
    linear_combination hsk
  have hfm2m1 : f (-2) (-1) = (1 - ε) / (1 - 3 * ε) := by
    have hsk := hf_skew (-2) (-1)
    have hfm1m2 := hfm1_all (-2)
    push_cast at hfm1m2
    rw [hfm1m2] at hsk
    push_cast at hsk
    have h3m : 1 - 3 * ε ≠ 0 := by
      have h := hden (-3); push_cast at h; exact ne_zero_of_ring_eq h (by ring)
    have h3m' : 1 + ε * -3 ≠ 0 := ne_zero_of_ring_eq h3m (by ring)
    have h3m'' : 1 + -(ε * 3) ≠ 0 := ne_zero_of_ring_eq h3m (by ring)
    rw [eq_div_iff h3m]
    field_simp [h3m, h3m', h3m''] at hsk
    linear_combination hsk
  have hf2_all : ∀ n : ℤ,
      f 2 n = -(n : ℂ) * (1 + ε * (n : ℂ)) / (1 + ε * ((2 + n : ℤ) : ℂ)) := by
    have hf2_pos : ∀ r : ℕ,
        f 2 (r : ℤ) = -(r : ℂ) * (1 + ε * (r : ℂ)) / (1 + ε * ((2 + (r : ℤ) : ℤ) : ℂ)) := by
      intro r
      induction r with
      | zero => simp only [Nat.cast_zero, hf0r 2]; ring
      | succ r ih =>
        have hc := hf_cocycle (-1) 2 ((r : ℤ) + 1)
        have h1 : (-1 : ℤ) + ((r : ℤ) + 1) = (r : ℤ) := by omega
        have h2 : (2 : ℤ) + ((r : ℤ) + 1) = (r : ℤ) + 3 := by omega
        have hm12_sum : (-1 : ℤ) + 2 = 1 := by omega
        rw [h1, h2, hm12_sum, hfm1_all ((r : ℤ) + 1), hfm1_all ((r : ℤ) + 3),
          hf1_all ((r : ℤ) + 1), ih] at hc
        have hd_r : 1 + ε * (r : ℂ) ≠ 0 := hden (r : ℤ)
        have hd_r1 : 1 + ε * ((r : ℂ) + 1) ≠ 0 := by
          have h := hden ((r : ℤ) + 1); push_cast at h; exact h
        have hd_r2 : 1 + ε * ((r : ℂ) + 2) ≠ 0 := by
          have h := hden ((r : ℤ) + 2); push_cast at h; exact h
        have hd_r3 : 1 + ε * ((r : ℂ) + 3) ≠ 0 := by
          have h := hden ((r : ℤ) + 3); push_cast at h; exact h
        have hd_r' : 1 + (r : ℂ) * ε ≠ 0 := ne_zero_of_ring_eq hd_r (by ring)
        have hd_r1' : 1 + ((r : ℂ) + 1) * ε ≠ 0 := ne_zero_of_ring_eq hd_r1 (by ring)
        have hr3_ne : (r : ℂ) + 3 ≠ 0 := by
          have h : (((r : ℤ) + 3 : ℤ) : ℂ) ≠ 0 := Int.cast_ne_zero.mpr (by omega)
          push_cast at h; exact h
        push_cast at hc ⊢
        have he1 : (-1 : ℂ) + ((r : ℂ) + 1) = (r : ℂ) := by ring
        have he2 : (-1 : ℂ) + ((r : ℂ) + 3) = (r : ℂ) + 2 := by ring
        have he3 : (1 : ℂ) + ((r : ℂ) + 1) = (r : ℂ) + 2 := by ring
        have he4 : (2 : ℂ) + (r : ℂ) = (r : ℂ) + 2 := by ring
        have he5 : (2 : ℂ) + ((r : ℂ) + 1) = (r : ℂ) + 3 := by ring
        rw [he1, he2, he3, he4] at hc
        rw [he5, eq_div_iff hd_r3]
        field_simp [hd_r, hd_r1, hd_r', hd_r1', hd_r2] at hc
        apply mul_left_cancel₀ hr3_ne
        linear_combination hc
    have hf2_neg : ∀ r : ℕ,
        f 2 (-(r : ℤ)) =
          -(-(r : ℤ) : ℂ) * (1 + ε * (-(r : ℤ) : ℂ)) /
            (1 + ε * ((2 + -(r : ℤ) : ℤ) : ℂ)) := by
      intro r
      induction r using Nat.strong_induction_on with
      | ind r ih =>
        rcases r with _ | _ | _ | r
        · simpa using hf2_pos 0
        · norm_num; rw [hf2m1]; ring
        · norm_num; rw [hf2m2]; ring
        · have hc := hf_cocycle (-1) 2 (-((r + 2 : ℕ) : ℤ))
          have h1 : (-1 : ℤ) + -((r + 2 : ℕ) : ℤ) = -((r + 3 : ℕ) : ℤ) := by omega
          have h2 : (2 : ℤ) + -((r + 2 : ℕ) : ℤ) = -(r : ℤ) := by omega
          have hm12_sum : (-1 : ℤ) + 2 = 1 := by omega
          rw [h1, h2, hm12_sum, hfm1_all (-((r + 2 : ℕ) : ℤ)), hfm1_all (-(r : ℤ)),
            hf1_all (-((r + 2 : ℕ) : ℤ)), ih (r + 2) (by omega)] at hc
          have hd_r : 1 + ε * -(r : ℂ) ≠ 0 := by
            have h := hden (-(r : ℤ)); push_cast at h; exact h
          have hd_r1 : 1 + ε * (-1 + -(r : ℂ)) ≠ 0 := by
            have h := hden (-1 + -(r : ℤ)); push_cast at h; exact h
          have hd_r2 : 1 + ε * -((r : ℂ) + 2) ≠ 0 := by
            have h := hden (-((r + 2 : ℕ) : ℤ)); push_cast at h; exact h
          have hd_r3 : 1 + ε * (-1 + -((r : ℂ) + 2)) ≠ 0 := by
            have h := hden (-1 + -((r + 2 : ℕ) : ℤ)); push_cast at h; exact h
          have hd_2r : 1 + ε * (2 + -(r : ℂ)) ≠ 0 := by
            have h := hden (2 + -(r : ℤ)); push_cast at h; exact h
          have hr2_ne : (r : ℂ) + 2 ≠ 0 := by
            have h : (((r + 2 : ℕ) : ℤ) : ℂ) ≠ 0 := Int.cast_ne_zero.mpr (by omega)
            push_cast at h; exact h
          have hm12 : ((r + 1 + 1 + 1 : ℕ) : ℤ) = ((r + 3 : ℕ) : ℤ) := rfl
          rw [hm12]
          push_cast at hc ⊢
          have he1 : (1 : ℂ) + -((r : ℂ) + 2) = -1 + -(r : ℂ) := by ring
          have he0 : (2 : ℂ) + -((r : ℂ) + 2) = -(r : ℂ) := by ring
          have he2 : (2 : ℂ) + -((r : ℂ) + 3) = -1 + -(r : ℂ) := by ring
          have hd_r' : 1 - (r : ℂ) * ε ≠ 0 := ne_zero_of_ring_eq hd_r (by ring)
          have hd_r'' : 1 + -((r : ℂ) * ε) ≠ 0 := ne_zero_of_ring_eq hd_r (by ring)
          have hd_r2' : 1 + -(((r : ℂ) + 2) * ε) ≠ 0 := ne_zero_of_ring_eq hd_r2 (by ring)
          rw [he1, he0] at hc
          rw [he2]
          field_simp at hc ⊢
          linear_combination hc
    intro n
    rcases le_or_gt 0 n with hn | hn
    · have h1 := hf2_pos n.toNat
      have hcast : (n.toNat : ℤ) = n := by omega
      have hcast_c : ((n.toNat : ℤ) : ℂ) = (n : ℂ) := congrArg Int.cast hcast
      push_cast at hcast_c
      rw [hcast] at h1
      push_cast at h1 ⊢
      rw [hcast_c] at h1
      exact h1
    · have h1 := hf2_neg (-n).toNat
      have hcast : (-((-n).toNat : ℤ) : ℤ) = n := by omega
      have hcast_c : ((-((-n).toNat : ℤ) : ℤ) : ℂ) = (n : ℂ) := congrArg Int.cast hcast
      push_cast at hcast_c
      rw [hcast] at h1
      push_cast at h1 ⊢
      rw [hcast_c] at h1
      exact h1
  have hfm2_all : ∀ n : ℤ,
      f (-2) n = -(n : ℂ) * (1 + ε * (n : ℂ)) / (1 + ε * ((-2 + n : ℤ) : ℂ)) := by
    have hfm2_pos : ∀ r : ℕ,
        f (-2) (r : ℤ) = -(r : ℂ) * (1 + ε * (r : ℂ)) / (1 + ε * ((-2 + (r : ℤ) : ℤ) : ℂ)) := by
      intro r
      induction r using Nat.strong_induction_on with
      | ind r ih =>
        rcases r with _ | _ | r
        · simp only [Nat.cast_zero, hf0r (-2)]; ring
        · norm_num; rw [hfm21]; ring
        · have hc := hf_cocycle 1 (-2) ((r + 1 : ℕ) : ℤ)
          have h1 : (1 : ℤ) + ((r + 1 : ℕ) : ℤ) = ((r + 2 : ℕ) : ℤ) := by omega
          have h2 : (-2 : ℤ) + ((r + 1 : ℕ) : ℤ) = (r : ℤ) - 1 := by omega
          have h1m2 : (1 : ℤ) + -2 = -1 := by omega
          rw [h1, h2, h1m2, hf1_all ((r + 1 : ℕ) : ℤ), hf1_all ((r : ℤ) - 1),
            hfm1_all ((r + 1 : ℕ) : ℤ), ih (r + 1) (by omega)] at hc
          have hd_r1 : 1 + ε * ((r : ℂ) + 1) ≠ 0 := by
            have h := hden ((r + 1 : ℕ) : ℤ); push_cast at h; exact h
          have hd_r2 : 1 + ε * (1 + ((r : ℂ) + 1)) ≠ 0 := by
            have h := hden (1 + ((r + 1 : ℕ) : ℤ)); push_cast at h; exact h
          have hd_rm1 : 1 + ε * (-1 + ((r : ℂ) + 1)) ≠ 0 := by
            have h := hden (-1 + ((r + 1 : ℕ) : ℤ)); push_cast at h; exact h
          have hd_rm2 : 1 + ε * (-2 + ((r : ℂ) + 1)) ≠ 0 := by
            have h := hden (-2 + ((r + 1 : ℕ) : ℤ)); push_cast at h; exact h
          have hd_r1' : 1 + ((r : ℂ) + 1) * ε ≠ 0 := ne_zero_of_ring_eq hd_r1 (by ring)
          have hd_rm2' : 1 + ε * ((r : ℂ) - 1) ≠ 0 := ne_zero_of_ring_eq hd_rm2 (by ring)
          have hm12 : ((r + 1 + 1 : ℕ) : ℤ) = ((r + 2 : ℕ) : ℤ) := rfl
          rw [hm12]
          push_cast at hc ⊢
          have he0 : (-2 : ℂ) + ((r : ℂ) + 1) = (r : ℂ) - 1 := by ring
          have he1 : (1 : ℂ) + ((r : ℂ) - 1) = -1 + ((r : ℂ) + 1) := by ring
          have he2 : (-2 : ℂ) + ((r : ℂ) + 2) = -1 + ((r : ℂ) + 1) := by ring
          rw [he0, he1] at hc
          rw [he2]
          field_simp at hc ⊢
          linear_combination -hc
    have hfm2_neg : ∀ r : ℕ,
        f (-2) (-(r : ℤ)) =
          -(-(r : ℤ) : ℂ) * (1 + ε * (-(r : ℤ) : ℂ)) /
            (1 + ε * ((-2 + -(r : ℤ) : ℤ) : ℂ)) := by
      intro r
      induction r using Nat.strong_induction_on with
      | ind r ih =>
        rcases r with _ | _ | r
        · simpa using hfm2_pos 0
        · norm_num; rw [hfm2m1]; ring
        · have hc := hf_cocycle 1 (-2) (-((r + 2 : ℕ) : ℤ))
          have h1 : (1 : ℤ) + -((r + 2 : ℕ) : ℤ) = -((r + 1 : ℕ) : ℤ) := by omega
          have h2 : (-2 : ℤ) + -((r + 2 : ℕ) : ℤ) = -((r + 4 : ℕ) : ℤ) := by omega
          have h1m2 : (1 : ℤ) + -2 = -1 := by omega
          rw [h1, h2, h1m2, hf1_all (-((r + 2 : ℕ) : ℤ)), hf1_all (-((r + 4 : ℕ) : ℤ)),
            hfm1_all (-((r + 2 : ℕ) : ℤ)), ih (r + 1) (by omega)] at hc
          have hd_r2 : 1 + ε * -((r : ℂ) + 2) ≠ 0 := by
            have h := hden (-((r + 2 : ℕ) : ℤ)); push_cast at h; exact h
          have hd_r2' : 1 + -(((r : ℂ) + 2) * ε) ≠ 0 := ne_zero_of_ring_eq hd_r2 (by ring)
          have hd_r3 : 1 + ε * (-1 + -((r : ℂ) + 2)) ≠ 0 := by
            have h := hden (-1 + -((r + 2 : ℕ) : ℤ)); push_cast at h; exact h
          have hd_r4 : 1 + ε * -((r : ℂ) + 4) ≠ 0 := by
            have h := hden (-((r + 4 : ℕ) : ℤ)); push_cast at h; exact h
          have hd_r5 : 1 + ε * (1 + -((r : ℂ) + 2)) ≠ 0 := by
            have h := hden (1 + -((r + 2 : ℕ) : ℤ)); push_cast at h; exact h
          have hr4_ne : (r : ℂ) + 4 ≠ 0 := by
            have h : (((r + 4 : ℕ) : ℤ) : ℂ) ≠ 0 := Int.cast_ne_zero.mpr (by omega)
            push_cast at h; exact h
          have hm12 : ((r + 1 + 1 : ℕ) : ℤ) = ((r + 2 : ℕ) : ℤ) := rfl
          rw [hm12]
          push_cast at hc ⊢
          have he1 : (-2 : ℂ) + -((r : ℂ) + 1) = -1 + -((r : ℂ) + 2) := by ring
          have he2 : (1 : ℂ) + -((r : ℂ) + 4) = -1 + -((r : ℂ) + 2) := by ring
          have he3 : (-2 : ℂ) + -((r : ℂ) + 2) = -((r : ℂ) + 4) := by ring
          have he4 : (1 : ℂ) + -(ε * ((r : ℂ) + 1)) = 1 + ε * (1 + -((r : ℂ) + 2)) := by ring
          rw [he1, he2] at hc
          rw [he3, eq_div_iff hd_r4]
          field_simp at hc
          rw [he4] at hc
          apply mul_left_cancel₀ (mul_ne_zero hr4_ne hd_r5)
          linear_combination -hc
    intro n
    rcases le_or_gt 0 n with hn | hn
    · have h1 := hfm2_pos n.toNat
      have hcast : (n.toNat : ℤ) = n := by omega
      have hcast_c : ((n.toNat : ℤ) : ℂ) = (n : ℂ) := congrArg Int.cast hcast
      push_cast at hcast_c
      rw [hcast] at h1
      push_cast at h1 ⊢
      rw [hcast_c] at h1
      exact h1
    · have h1 := hfm2_neg (-n).toNat
      have hcast : (-((-n).toNat : ℤ) : ℤ) = n := by omega
      have hcast_c : ((-((-n).toNat : ℤ) : ℤ) : ℂ) = (n : ℂ) := congrArg Int.cast hcast
      push_cast at hcast_c
      rw [hcast] at h1
      push_cast at h1 ⊢
      rw [hcast_c] at h1
      exact h1
  have hpos_m : ∀ (m : ℕ) (n : ℤ),
      f (m : ℤ) n = -(n : ℂ) * (1 + ε * (n : ℂ)) / (1 + ε * (((m : ℤ) + n : ℤ) : ℂ)) := by
    intro m; induction m using Nat.strong_induction_on with
    | ind m ih =>
      intro n; rcases m with _ | _ | _ | m
      · simp only [Nat.cast_zero, zero_add]; rw [hf0l n]
        have hd0 : 1 + (n : ℂ) * ε ≠ 0 := ne_zero_of_ring_eq (hden n) (by ring)
        field_simp
      · exact hf1_all n
      · exact hf2_all n
      · have hkc := hf_cocycle 1 ((m + 2 : ℕ) : ℤ) n
        rw [show (1 : ℤ) + ((m + 2 : ℕ) : ℤ) = ((m + 3 : ℕ) : ℤ) by push_cast; ring,
          hf1_all n, hf1_all (((m + 2 : ℕ) : ℤ) + n), ih (m + 2) (by omega) (1 + n),
          ih (m + 2) (by omega) n] at hkc
        have hd_n : 1 + ε * (n : ℂ) ≠ 0 := hden n
        have hd_n' : 1 + (n : ℂ) * ε ≠ 0 := ne_zero_of_ring_eq hd_n (by ring)
        have hd_1n : 1 + ε * (1 + (n : ℂ)) ≠ 0 := by simpa using hden (1 + n)
        have hd_kn : 1 + ε * ((m : ℂ) + 2 + (n : ℂ)) ≠ 0 :=
          ne_zero_of_ring_eq (by have h := hden (((m + 2 : ℕ) : ℤ) + n); push_cast at h; exact h)
            (by ring)
        have hd_m3n : 1 + ε * ((m : ℂ) + 3 + (n : ℂ)) ≠ 0 :=
          ne_zero_of_ring_eq (by have h := hden (((m + 3 : ℕ) : ℤ) + n); push_cast at h; exact h)
            (by ring)
        have hkne : ((((m + 2 : ℕ) : ℤ) - 1 : ℤ) : ℂ) ≠ 0 := by
          push_cast; rw [show (m : ℂ) + 2 - 1 = ((m + 1 : ℕ) : ℂ) by push_cast; ring]
          exact Nat.cast_ne_zero.mpr (by omega)
        rw [show ((m + 2 + 1 : ℕ) : ℤ) = ((m + 3 : ℕ) : ℤ) from rfl]
        push_cast at hkc hkne ⊢
        rw [show (1 : ℂ) + ((m : ℂ) + 2 + (n : ℂ)) = (m : ℂ) + 3 + (n : ℂ) by ring,
          show (m : ℂ) + 2 + (1 + (n : ℂ)) = (m : ℂ) + 3 + (n : ℂ) by ring] at hkc
        field_simp at hkc; rw [eq_div_iff hd_m3n]; apply mul_left_cancel₀ hkne
        linear_combination -hkc
  have hneg_m : ∀ (m : ℕ) (n : ℤ),
      f (-(m : ℤ)) n =
        -(n : ℂ) * (1 + ε * (n : ℂ)) / (1 + ε * ((-(m : ℤ) + n : ℤ) : ℂ)) := by
    intro m; induction m using Nat.strong_induction_on with
    | ind m ih =>
      intro n; rcases m with _ | _ | _ | m
      · simp only [Nat.cast_zero, neg_zero]; exact hpos_m 0 n
      · exact hfm1_all n
      · exact hfm2_all n
      · have hkc := hf_cocycle (-1) (-((m + 2 : ℕ) : ℤ)) n
        rw [show (-1 : ℤ) + -((m + 2 : ℕ) : ℤ) = -((m + 3 : ℕ) : ℤ) by push_cast; ring,
          hfm1_all n, hfm1_all (-((m + 2 : ℕ) : ℤ) + n),
          ih (m + 2) (by omega) (-1 + n), ih (m + 2) (by omega) n] at hkc
        have hd_n : 1 + ε * (n : ℂ) ≠ 0 := hden n
        have hd_n' : 1 + (n : ℂ) * ε ≠ 0 := ne_zero_of_ring_eq hd_n (by ring)
        have hd_m1n : 1 + ε * (-1 + (n : ℂ)) ≠ 0 := by simpa using hden (-1 + n)
        have hd_kn : 1 + ε * (-((m : ℂ) + 2) + (n : ℂ)) ≠ 0 :=
          ne_zero_of_ring_eq (by have h := hden (-((m + 2 : ℕ) : ℤ) + n); push_cast at h; exact h)
            (by ring)
        have hd_m3n : 1 + ε * (-((m : ℂ) + 3) + (n : ℂ)) ≠ 0 :=
          ne_zero_of_ring_eq (by have h := hden (-((m + 3 : ℕ) : ℤ) + n); push_cast at h; exact h)
            (by ring)
        have hkne : ((-((m + 2 : ℕ) : ℤ) - -1 : ℤ) : ℂ) ≠ 0 := by
          push_cast; rw [show -((m : ℂ) + 2) - -1 = -((m + 1 : ℕ) : ℂ) by push_cast; ring]
          exact neg_ne_zero.mpr (Nat.cast_ne_zero.mpr (by omega))
        rw [show ((m + 2 + 1 : ℕ) : ℤ) = ((m + 3 : ℕ) : ℤ) from rfl]
        push_cast at hkc hkne ⊢
        rw [show (-1 : ℂ) + (-((m : ℂ) + 2) + (n : ℂ)) = -((m : ℂ) + 3) + (n : ℂ) by ring,
          show -((m : ℂ) + 2) + (-1 + (n : ℂ)) = -((m : ℂ) + 3) + (n : ℂ) by ring] at hkc
        field_simp at hkc; rw [eq_div_iff hd_m3n]; apply mul_left_cancel₀ hkne
        linear_combination -hkc
  intro m n
  rcases le_or_gt 0 m with hm | hm
  · have h1 := hpos_m m.toNat n; rwa [show (m.toNat : ℤ) = m by omega] at h1
  · have h1 := hneg_m (-m).toNat n; rwa [show -((-m).toNat : ℤ) = m by omega] at h1

private lemma omega_eq_formula {f ω : ℤ → ℤ → ℂ} {ε : ℂ}
    (hf_eq : ∀ m n : ℤ, f m n = -(n : ℂ) * (1 + ε * (n : ℂ)) / (1 + ε * ((m + n : ℤ) : ℂ)))
    (hω_skew : ∀ m n : ℤ, ω m n - ω n m = MHV.virasoroCocycle m n)
    (hω_cocycle : ∀ m n k : ℤ,
      f n k * ω m (n + k) - f m k * ω n (m + k) = ((m - n : ℤ) : ℂ) * ω (m + n) k)
    (hε : ε ≠ 0) (hden : ∀ z : ℤ, 1 + ε * (z : ℂ) ≠ 0) :
    ∀ m n : ℤ, ω m n =
      if m + n = 0 then (((m ^ 3 - m : ℤ) : ℂ) + (ε - ε⁻¹) * ((m ^ 2 : ℤ) : ℂ)) / 24 else 0 := by
  have hfr0 : ∀ m : ℤ, f m 0 = 0 := fun m ↦ by rw [hf_eq m 0]; simp
  have hf0l : ∀ n : ℤ, f 0 n = -(n : ℂ) := fun n ↦ by
    rw [hf_eq 0 n, zero_add]
    have hdn : 1 + (n : ℂ) * ε ≠ 0 := ne_zero_of_ring_eq (hden n) (by ring)
    field_simp
  have hω00 : ω 0 0 = 0 := by
    have hc := hω_cocycle 1 (-1) 0
    have h1m1 : (1 : ℤ) + -1 = 0 := by omega
    simp only [add_zero] at hc
    rw [h1m1, hfr0 (-1), hfr0 1] at hc
    simp only [zero_mul, sub_self] at hc
    push_cast at hc
    linear_combination -(1 / 2 : ℂ) * hc
  have hω0l : ∀ k : ℤ, ω 0 k = 0 := by
    intro k
    by_cases hk : k = 0
    · subst hk; exact hω00
    · have hc := hω_cocycle k 0 0
      rw [hfr0 0, hfr0 k] at hc
      simp only [zero_mul, sub_self, add_zero] at hc
      have hkne : ((k - 0 : ℤ) : ℂ) ≠ 0 := Int.cast_ne_zero.mpr (by omega)
      have hωk0 : ω k 0 = 0 := (mul_eq_zero.mp hc.symm).resolve_left hkne
      have hs := hω_skew 0 k
      rw [hωk0, MHV.virasoroCocycle_def] at hs
      simp only [zero_add, hk, ↓reduceIte, sub_zero] at hs
      exact hs
  have hω_off : ∀ m n : ℤ, m + n ≠ 0 → ω m n = 0 := by
    intro m n hmn
    have hc := hω_cocycle m 0 n
    rw [hf0l n, hω0l (m + n), add_zero] at hc
    simp only [zero_add, mul_zero, sub_zero] at hc
    have hprod : ((m + n : ℤ) : ℂ) * ω m n = 0 := by
      push_cast at hc ⊢
      linear_combination -hc
    exact (mul_eq_zero.mp hprod).resolve_left (Int.cast_ne_zero.mpr hmn)
  let ψ : ℤ → ℂ := fun m ↦ ω m (-m)
  have hψ_skew : ∀ m : ℤ, ψ (-m) = ψ m - ((m ^ 3 - m : ℤ) : ℂ) / 12 := by
    intro m
    have hs := hω_skew m (-m)
    rw [MHV.virasoroCocycle_def] at hs
    have h0 : m + -m = 0 := by omega
    simp only [h0, ↓reduceIte] at hs
    have h1 : ψ m = ω m (-m) := rfl
    have h2 : ψ (-m) = ω (-m) m := by dsimp [ψ]; congr 1; omega
    rw [← h1, ← h2] at hs
    linear_combination -hs
  have hW : ∀ m n : ℤ,
      f n (-m - n) * ψ m - f m (-m - n) * ψ n = ((m - n : ℤ) : ℂ) * ψ (m + n) := by
    intro m n
    have hc := hω_cocycle m n (-m - n)
    have h1 : ω m (n + (-m - n)) = ψ m := by dsimp [ψ]; congr 1; omega
    have h2 : ω n (m + (-m - n)) = ψ n := by dsimp [ψ]; congr 1; omega
    have h3 : ω (m + n) (-m - n) = ψ (m + n) := by dsimp [ψ]; congr 1; omega
    rw [h1, h2, h3] at hc
    exact hc
  have hψm1 : ψ (-1) = ψ 1 := by
    have h := hψ_skew 1; norm_num at h; exact h
  have hψm2 : ψ (-2) = ψ 2 - 1 / 2 := by
    have h := hψ_skew 2; norm_num at h; exact h
  have hψ1 : ψ 1 = (ε - ε⁻¹) / 24 := by
    have hw1 := hW 1 (-2)
    have hw2 := hW 2 (-1)
    have hs1 : (1 : ℤ) + -2 = -1 := by omega
    have hs2 : (2 : ℤ) + -1 = 1 := by omega
    have hn1 : -(1 : ℤ) - -2 = 1 := by omega
    have hn2 : -(2 : ℤ) - -1 = -1 := by omega
    have ha1 : (-2 : ℤ) + 1 = -1 := by omega
    have ha2 : (1 : ℤ) + 1 = 2 := by omega
    have ha3 : (-1 : ℤ) + -1 = -2 := by omega
    have ha4 : (2 : ℤ) + -1 = 1 := by omega
    rw [hs1, hn1, hψm1, hψm2, hf_eq (-2) 1, hf_eq 1 1, ha1, ha2] at hw1
    rw [hs2, hn2, hψm1, hf_eq (-1) (-1), hf_eq 2 (-1), ha3, ha4] at hw2
    push_cast at hw1 hw2
    have h1m' : 1 + -ε ≠ 0 := by
      have h := hden (-1); push_cast at h; exact ne_zero_of_ring_eq h (by ring)
    have h2m' : 1 + -(2 * ε) ≠ 0 := by
      have h := hden (-2); push_cast at h; exact ne_zero_of_ring_eq h (by ring)
    have h2m'' : 1 + -(ε * 2) ≠ 0 := ne_zero_of_ring_eq h2m' (by ring)
    have h1p' : 1 + ε ≠ 0 := by
      have h := hden 1; push_cast at h; exact ne_zero_of_ring_eq h (by ring)
    have h2p' : 1 + ε * 2 ≠ 0 := by
      have h := hden 2; push_cast at h; exact ne_zero_of_ring_eq h (by ring)
    field_simp at hw1 hw2
    have hlin : (24 * ε) * ψ 1 = ε ^ 2 - 1 := by
      linear_combination -(hw1 - 2 * hw2)
    field_simp
    linear_combination hlin
  have hψ2 : ψ 2 = (6 + 4 * (ε - ε⁻¹)) / 24 := by
    have hw2 := hW 2 (-1)
    have hs2 : (2 : ℤ) + -1 = 1 := by omega
    have hn2 : -(2 : ℤ) - -1 = -1 := by omega
    have ha3 : (-1 : ℤ) + -1 = -2 := by omega
    have ha4 : (2 : ℤ) + -1 = 1 := by omega
    rw [hs2, hn2, hψm1, hf_eq (-1) (-1), hf_eq 2 (-1), ha3, ha4] at hw2
    push_cast at hw2
    have h1m' : 1 + -ε ≠ 0 := by
      have h := hden (-1); push_cast at h; exact ne_zero_of_ring_eq h (by ring)
    have h2m' : 1 + -(2 * ε) ≠ 0 := by
      have h := hden (-2); push_cast at h; exact ne_zero_of_ring_eq h (by ring)
    have h2m'' : 1 + -(ε * 2) ≠ 0 := ne_zero_of_ring_eq h2m' (by ring)
    have h1p' : 1 + ε ≠ 0 := by
      have h := hden 1; push_cast at h; exact ne_zero_of_ring_eq h (by ring)
    field_simp at hw2
    rw [hψ1] at hw2
    field_simp at hw2 ⊢
    apply mul_left_cancel₀ (mul_ne_zero h1m' h1p')
    linear_combination hw2
  have hψ_pos : ∀ m : ℕ,
      ψ (m : ℤ) =
        ((((m : ℤ) ^ 3 - (m : ℤ) : ℤ) : ℂ) + (ε - ε⁻¹) * (((m : ℤ) ^ 2 : ℤ) : ℂ)) / 24 := by
    intro m
    induction m using Nat.strong_induction_on with
    | ind m ih =>
      rcases m with _ | _ | _ | m
      · rw [show ψ ((0 : ℕ) : ℤ) = 0 from hω00]; simp
      · simp only [zero_add, Nat.cast_one, one_pow, sub_self, Int.cast_zero, Int.cast_one, mul_one]
        rw [hψ1]
      · simp only [Nat.reduceAdd, Nat.cast_ofNat, hψ2]; push_cast; ring
      · have hw := hW ((m + 2 : ℕ) : ℤ) 1
        have hk1 : ((m + 2 : ℕ) : ℤ) + 1 = ((m + 3 : ℕ) : ℤ) := by push_cast; ring
        have ha1 : (1 : ℤ) + (-((m + 2 : ℕ) : ℤ) - 1) = -((m + 2 : ℕ) : ℤ) := by push_cast; ring
        have ha2 : ((m + 2 : ℕ) : ℤ) + (-((m + 2 : ℕ) : ℤ) - 1) = -1 := by push_cast; ring
        rw [hk1, hf_eq 1 (-((m + 2 : ℕ) : ℤ) - 1), hf_eq ((m + 2 : ℕ) : ℤ) (-((m + 2 : ℕ) : ℤ) - 1),
          ha1, ha2, ih (m + 2) (by omega), hψ1] at hw
        have hd1 : 1 + ε * (-((m : ℂ) + 2) - 1) ≠ 0 := by
          have h := hden (-((m + 2 : ℕ) : ℤ) - 1); push_cast at h
          exact ne_zero_of_ring_eq h (by ring)
        have hd4 : 1 + ε * -((m : ℂ) + 2) ≠ 0 := by
          have h := hden (-((m + 2 : ℕ) : ℤ)); push_cast at h
          exact ne_zero_of_ring_eq h (by ring)
        have hd4' : 1 + -(((m : ℂ) + 2) * ε) ≠ 0 := ne_zero_of_ring_eq hd4 (by ring)
        have hd_m1 : 1 + ε * -1 ≠ 0 :=
          ne_zero_of_ring_eq (by have h := hden (-1); push_cast at h; exact h) (by ring)
        have hd_m1' : 1 + -ε ≠ 0 := ne_zero_of_ring_eq hd_m1 (by ring)
        have hkne : ((((m + 2 : ℕ) : ℤ) - 1 : ℤ) : ℂ) ≠ 0 := by
          push_cast
          rw [show (m : ℂ) + 2 - 1 = ((m + 1 : ℕ) : ℂ) by push_cast; ring]
          exact Nat.cast_ne_zero.mpr (by omega)
        rw [show ((m + 2 + 1 : ℕ) : ℤ) = ((m + 3 : ℕ) : ℤ) from rfl]
        push_cast at hw hkne ⊢
        field_simp at hw ⊢
        apply mul_left_cancel₀ (mul_ne_zero hkne (mul_ne_zero hd4' hd_m1'))
        linear_combination -hw
  have hψ_all : ∀ m : ℤ,
      ψ m = (((m ^ 3 - m : ℤ) : ℂ) + (ε - ε⁻¹) * ((m ^ 2 : ℤ) : ℂ)) / 24 := by
    intro m
    rcases le_or_gt 0 m with hm | hm
    · have h1 := hψ_pos m.toNat; rwa [show (m.toNat : ℤ) = m by omega] at h1
    · have h1 := hψ_pos (-m).toNat; rw [show ((-m).toNat : ℤ) = -m by omega] at h1
      have hs := hψ_skew (-m)
      rw [neg_neg, h1] at hs; push_cast at hs ⊢; linear_combination hs
  intro m n
  split_ifs with hmn
  · obtain rfl : n = -m := by omega
    exact hψ_all m
  · exact hω_off m n hmn

end VirasoroClassification

/-- Lemma 2.2 (`\label{t5.2}`, Kong–Chen–Bai): Every compatible left-symmetric algebra structure
on the complex Virasoro algebra satisfying the natural grading condition
`d_m d_n = f(m, n) d_{m + n} + \omega(m, n) \mathbf{c}` is uniquely determined by a nonzero
complex parameter `\varepsilon \in \mathbb{C} \setminus \{0\}`
with `\varepsilon^{-1} \notin \mathbb{Z}`. -/
theorem virasoro_graded_lsa_classification {f ω : ℤ → ℤ → ℂ}
    (hf_skew : ∀ m n : ℤ, f m n - f n m = ((m - n : ℤ) : ℂ))
    (hf_cocycle : ∀ m n k : ℤ,
      f m k * f n (m + k) - f n k * f m (n + k) = ((n - m : ℤ) : ℂ) * f (m + n) k)
    (hω_skew : ∀ m n : ℤ, ω m n - ω n m = MHV.virasoroCocycle m n)
    (hω_cocycle : ∀ m n k : ℤ,
      f n k * ω m (n + k) - f m k * ω n (m + k) = ((m - n : ℤ) : ℂ) * ω (m + n) k) :
    ∃ ε : ℂ, ε ≠ 0 ∧ (∀ z : ℤ, ε⁻¹ ≠ (z : ℂ)) ∧
      (∀ m n : ℤ, f m n = -(n : ℂ) * (1 + ε * (n : ℂ)) / (1 + ε * ((m + n : ℤ) : ℂ))) ∧
      (∀ m n : ℤ, ω m n =
        if m + n = 0 then (((m ^ 3 - m : ℤ) : ℂ) + (ε - ε⁻¹) * ((m ^ 2 : ℤ) : ℂ)) / 24 else 0) := by
  obtain ⟨hf0r, hf0l⟩ := f_right_zero_eq_zero hf_skew hf_cocycle hω_skew hω_cocycle
  have h2u : 2 * f 1 1 + 1 ≠ 0 :=
    two_mul_f_one_one_add_one_ne_zero hf_skew hf_cocycle hf0r hf0l
  have h1u : f 1 1 + 1 ≠ 0 :=
    f_one_one_add_one_ne_zero hf_skew hf_cocycle hω_skew hω_cocycle hf0r hf0l
  generalize hε_def : -(f 1 1 + 1) / (2 * f 1 1 + 1) = ε
  have hε : ε ≠ 0 := by rw [← hε_def]; exact div_ne_zero (neg_ne_zero.mpr h1u) h2u
  have hε_eq : -(f 1 1 + 1) = ε * (2 * f 1 1 + 1) := by rw [← hε_def, div_mul_cancel₀ _ h2u]
  have hu1_ne : f 1 1 ≠ 0 := by
    intro hu0
    have hc := hf_cocycle 1 (-1) 1
    rw [show (1 : ℤ) + -1 = 0 by omega, show (-1 : ℤ) + 1 = 0 by omega, hf0r 1, hu0, hf0l 1] at hc
    norm_num at hc
  have h1p : 1 + ε ≠ 0 := by
    have heq : 1 + ε = f 1 1 / (2 * f 1 1 + 1) := by rw [eq_div_iff h2u]; linear_combination -hε_eq
    rw [heq]; exact div_ne_zero hu1_ne h2u
  have h2p : 1 + 2 * ε ≠ 0 := by
    have heq : 1 + 2 * ε = -1 / (2 * f 1 1 + 1) := by
      rw [eq_div_iff h2u]; linear_combination -2 * hε_eq
    rw [heq]; exact div_ne_zero (by norm_num) h2u
  have hu1 : f 1 1 = -(1 + ε) / (1 + 2 * ε) := by rw [eq_div_iff h2p]; linear_combination -hε_eq
  have hden := one_add_eps_mul_ne_zero hf_skew hf_cocycle hf0r hf0l hε hu1 h1p h2p
  refine ⟨ε, hε, ?_, f_eq_formula hf_skew hf_cocycle hf0r hf0l hε hu1 hden, ?_⟩
  · intro z hinv
    have hz : 1 + ε * ((-z : ℤ) : ℂ) = 0 := by
      have hmul := congrArg (fun w : ℂ ↦ ε * w) hinv
      simp only [mul_inv_cancel₀ hε] at hmul; push_cast; linear_combination hmul
    exact hden (-z) hz
  · exact omega_eq_formula (f_eq_formula hf_skew hf_cocycle hf0r hf0l hε hu1 hden)
      hω_skew hω_cocycle hε hden

end Papers.arxiv_2405_07014
