module

public import Papers.arxiv_2405_07014.LeftSymmetricDefs
public import Papers.arxiv_2405_07014.VirasoroLSA

import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring

/-!
# Classification of Graded Compatible Left-Symmetric Algebra Structures on `MHV`

Establishes Theorem 2.3 and Theorem 2.6 of `arXiv:2405.07014`:
every compatible left-symmetric algebra structure on the complex mirror Heisenberg–Virasoro
algebra `\mathfrak{D}` satisfying the natural grading condition `(\diamond)` belongs to the
one-parameter family `gradedMHVLSAData ε` with `\varepsilon \in \mathbb{C} \setminus \{0\}` and
`\varepsilon^{-1} \notin \mathbb{Z}`.

## Main declarations

- `Papers.arxiv_2405_07014.mhv_graded_lsa_classification`,
  `Papers.arxiv_2405_07014.hasNaturalGradingMHV_classification`: complete determination of all
  naturally graded compatible left-symmetric algebra structures on `\mathfrak{D}`.

## Source correspondence

`arXiv:2405.07014` (`main.tex`):

- Section 2, Theorem 2.3 (`\label{T5.6}`, lines 386–394) and Section 2.1, Theorem 2.6
  (`\label{t5.4}`, lines 591–1020, containing Lemmas 2.7–2.8 at lines 717–950):
  `mhv_graded_lsa_classification`, `hasNaturalGradingMHV_classification`.

## Formalization Notes

- In Theorem 2.3 (`main.tex` line 391),
  `h_{m+1/2}h_{n+1/2} = \frac{1}{2}(n + \frac{1}{2})\delta_{n+m+1,0}\mathbf{l}` has a
  typographical swap of `m` and `n` in the prefactor; Theorem 2.6 (lines 599 and 1000) gives
  the consistent formula `\rho(m, n) = \frac{1}{2}(m + \frac{1}{2})\delta_{m+n+1,0}`.
-/

@[expose] public section

noncomputable section

namespace Papers.arxiv_2405_07014

section MHVClassification

private lemma g_zero_left_and_h_zero_right {D : MHVGradedLSAData} {ε : ℂ}
    (hStar : SatisfiesStar D)
    (hf : ∀ m n : ℤ, D.f m n = -(n : ℂ) * (1 + ε * (n : ℂ)) / (1 + ε * ((m + n : ℤ) : ℂ)))
    (hden : ∀ z : ℤ, 1 + ε * (z : ℂ) ≠ 0) :
    (∀ n : ℤ, D.h n 0 = 0) ∧ (∀ n : ℤ, D.g 0 n = -((n : ℂ) + 1 / 2)) := by
  let G : ℤ → ℤ → ℂ := fun m n ↦
    ((1 + ε * ((m : ℂ) + (n : ℂ))) / (1 + ε * (n : ℂ))) * D.g m n
  let H : ℤ → ℤ → ℂ := fun n m ↦
    ((1 + ε * ((m : ℂ) + (n : ℂ))) / (1 + ε * (m : ℂ))) * D.h n m
  have h6 : ∀ m n : ℤ,
      (1 + ε * (n : ℂ)) * G m n - (1 + ε * (m : ℂ)) * H n m =
        -((n : ℂ) + 1 / 2) * (1 + ε * ((m : ℂ) + (n : ℂ))) := by
    intro m n
    have hgh := hStar.2.1 m n
    have h1 : (1 + ε * (n : ℂ)) * G m n = (1 + ε * ((m : ℂ) + (n : ℂ))) * D.g m n := by
      dsimp [G]; rw [← mul_assoc, mul_div_cancel₀ _ (hden n)]
    have h2 : (1 + ε * (m : ℂ)) * H n m = (1 + ε * ((m : ℂ) + (n : ℂ))) * D.h n m := by
      dsimp [H]; rw [← mul_assoc, mul_div_cancel₀ _ (hden m)]
    rw [h1, h2]
    linear_combination (1 + ε * ((m : ℂ) + (n : ℂ))) * hgh
  have h7 : ∀ m n k : ℤ,
      G n k * G m (n + k) - G m k * G n (m + k) = ((m : ℂ) - (n : ℂ)) * G (m + n) k := by
    intro m n k
    have hgg := hStar.2.2.2.2.2.1 m n k
    have hdmk : 1 + ε * ((m : ℂ) + (k : ℂ)) ≠ 0 := by
      have h := hden (m + k); push_cast at h; exact h
    have hdnk : 1 + ε * ((n : ℂ) + (k : ℂ)) ≠ 0 := by
      have h := hden (n + k); push_cast at h; exact h
    dsimp [G]
    push_cast at hgg ⊢
    calc
      (1 + ε * (↑n + ↑k)) / (1 + ε * ↑k) * D.g n k *
          ((1 + ε * (↑m + (↑n + ↑k))) / (1 + ε * (↑n + ↑k)) * D.g m (n + k)) -
        (1 + ε * (↑m + ↑k)) / (1 + ε * ↑k) * D.g m k *
          ((1 + ε * (↑n + (↑m + ↑k))) / (1 + ε * (↑m + ↑k)) * D.g n (m + k))
        = (1 + ε * (↑m + ↑n + ↑k)) / (1 + ε * ↑k) *
            (D.g n k * D.g m (n + k) - D.g m k * D.g n (m + k)) := by
          have e1 : (1 + ε * (↑n + ↑k)) / (1 + ε * ↑k) * D.g n k *
              ((1 + ε * (↑m + (↑n + ↑k))) / (1 + ε * (↑n + ↑k)) * D.g m (n + k)) =
              (1 + ε * (↑m + ↑n + ↑k)) / (1 + ε * ↑k) * (D.g n k * D.g m (n + k)) := by
            field_simp [hden k, hdnk]; ring
          have e2 : (1 + ε * (↑m + ↑k)) / (1 + ε * ↑k) * D.g m k *
              ((1 + ε * (↑n + (↑m + ↑k))) / (1 + ε * (↑m + ↑k)) * D.g n (m + k)) =
              (1 + ε * (↑m + ↑n + ↑k)) / (1 + ε * ↑k) * (D.g m k * D.g n (m + k)) := by
            field_simp [hden k, hdmk]; ring
          rw [e1, e2, mul_sub]
      _ = (1 + ε * (↑m + ↑n + ↑k)) / (1 + ε * ↑k) * -((↑n - ↑m) * D.g (m + n) k) := by
          rw [← hgg]; ring
      _ = (↑m - ↑n) * ((1 + ε * (↑m + ↑n + ↑k)) / (1 + ε * ↑k) * D.g (m + n) k) := by ring
  have h8 : ∀ m n k : ℤ,
      H n k * G m (n + k) + (k : ℂ) * H n (m + k) = -((n : ℂ) + 1 / 2) * H (m + n) k := by
    intro m n k
    have hhg := hStar.2.2.2.2.2.2.1 n m k
    rw [hf m k] at hhg
    have hdk := hden k
    have hdmk : 1 + ε * ((m : ℂ) + (k : ℂ)) ≠ 0 := by
      have h := hden (m + k); push_cast at h; exact h
    have hdnk : 1 + ε * ((n : ℂ) + (k : ℂ)) ≠ 0 := by
      have h := hden (n + k); push_cast at h; exact h
    have hnm : n + m = m + n := by omega
    rw [hnm] at hhg
    dsimp [G, H]
    push_cast at hhg ⊢
    have e1 : (1 + ε * (↑k + ↑n)) / (1 + ε * ↑k) * D.h n k *
        ((1 + ε * (↑m + (↑n + ↑k))) / (1 + ε * (↑n + ↑k)) * D.g m (n + k)) =
        (1 + ε * (↑m + ↑n + ↑k)) / (1 + ε * ↑k) * (D.h n k * D.g m (n + k)) := by
      field_simp [hdk, hdnk]; ring
    have e2 : ↑k * ((1 + ε * (↑m + ↑k + ↑n)) / (1 + ε * (↑m + ↑k)) * D.h n (m + k)) =
        (1 + ε * (↑m + ↑n + ↑k)) / (1 + ε * ↑k) *
          (-(-↑k * (1 + ε * ↑k) / (1 + ε * (↑m + ↑k)) * D.h n (m + k))) := by
      have hk1 : (1 + ε * (↑m + ↑k + ↑n)) = 1 + ε * (↑m + ↑n + ↑k) := by ring
      rw [hk1]
      calc ↑k * ((1 + ε * (↑m + ↑n + ↑k)) / (1 + ε * (↑m + ↑k)) * D.h n (m + k))
        _ = (1 + ε * (↑m + ↑n + ↑k)) * (↑k * D.h n (m + k) / (1 + ε * (↑m + ↑k))) := by ring
        _ = (1 + ε * (↑m + ↑n + ↑k)) *
              (((1 + ε * ↑k) / (1 + ε * ↑k)) * (↑k * D.h n (m + k) / (1 + ε * (↑m + ↑k)))) := by
          rw [div_self hdk, one_mul]
        _ = (1 + ε * (↑m + ↑n + ↑k)) / (1 + ε * ↑k) *
              (-(-↑k * (1 + ε * ↑k) / (1 + ε * (↑m + ↑k)) * D.h n (m + k))) := by ring
    have e3 : -(↑n + 1 / 2) * ((1 + ε * (↑k + (↑m + ↑n))) / (1 + ε * ↑k) * D.h (m + n) k) =
        (1 + ε * (↑m + ↑n + ↑k)) / (1 + ε * ↑k) * (-(↑n + 1 / 2) * D.h (m + n) k) := by
      ring
    rw [e1, e2, e3, ← mul_add]
    have hhg' :
        D.h n k * D.g m (n + k) +
          -(-↑k * (1 + ε * ↑k) / (1 + ε * (↑m + ↑k)) * D.h n (m + k)) =
        -(↑n + 1 / 2) * D.h (m + n) k := by
      linear_combination hhg
    rw [hhg']
  have hG0 : ∀ n : ℤ,
      G 0 n = H n 0 / (1 + ε * (n : ℂ)) - ((n : ℂ) + 1 / 2) := by
    intro n
    have h60 := h6 0 n
    simp only [Int.cast_zero, zero_add, one_mul, mul_zero, add_zero] at h60
    have hdn := hden n
    rw [eq_sub_iff_add_eq]
    apply mul_left_cancel₀ hdn
    have hmul : (1 + ε * ↑n) * (G 0 n + (↑n + 1 / 2)) =
        (1 + ε * ↑n) * G 0 n + (↑n + 1 / 2) * (1 + ε * ↑n) := by
      ring
    have hrhs : (1 + ε * ↑n) * (H n 0 / (1 + ε * ↑n)) = H n 0 := mul_div_cancel₀ _ hdn
    rw [hmul, hrhs]
    linear_combination h60
  have hH_prod : ∀ n k : ℤ, H n k * H (n + k) 0 = 0 := by
    intro n k
    have h80 := h8 0 n k
    simp only [zero_add] at h80
    rw [hG0 (n + k)] at h80
    have hdnk : 1 + ε * ((n : ℂ) + (k : ℂ)) ≠ 0 := by
      have h := hden (n + k); push_cast at h; exact h
    push_cast at h80
    have h80' : H n k * H (n + k) 0 / (1 + ε * ((n : ℂ) + (k : ℂ))) = 0 := by
      linear_combination h80
    exact (div_eq_zero_iff.mp h80').resolve_right hdnk
  have hH0 : ∀ n : ℤ, H n 0 = 0 := by
    intro n
    have hsq := hH_prod n 0
    simp only [add_zero] at hsq
    exact mul_self_eq_zero.mp hsq
  have hG0' : ∀ n : ℤ, G 0 n = -((n : ℂ) + 1 / 2) := by
    intro n
    rw [hG0 n, hH0 n]; simp
  refine ⟨fun n ↦ ?_, fun n ↦ ?_⟩
  · have h := hH0 n
    dsimp [H] at h
    simp only [Int.cast_zero, mul_zero, add_zero, zero_add, div_one] at h
    exact (mul_eq_zero.mp h).resolve_left (hden n)
  · have h := hG0' n
    dsimp [G] at h
    simp only [Int.cast_zero, zero_add] at h
    rw [div_self (hden n), one_mul] at h
    exact h

private lemma g_diag_identity {D : MHVGradedLSAData} {ε : ℂ}
    (hStar : SatisfiesStar D)
    (hf : ∀ m n : ℤ, D.f m n = -(n : ℂ) * (1 + ε * (n : ℂ)) / (1 + ε * ((m + n : ℤ) : ℂ)))
    (hden : ∀ z : ℤ, 1 + ε * (z : ℂ) ≠ 0)
    (hh0 : ∀ n : ℤ, D.h n 0 = 0) (hg0 : ∀ n : ℤ, D.g 0 n = -((n : ℂ) + 1 / 2)) :
    let g' : ℤ → ℤ → ℂ := fun m n ↦
      if m = 0 then 0 else (D.g m n + ((n : ℂ) + 1 / 2)) / (m : ℂ)
    let φ : ℤ → ℂ := fun k ↦ g' k (-k) + 1
    (∀ m n : ℤ, D.g m n = (m : ℂ) * g' m n - ((n : ℂ) + 1 / 2)) ∧
    (∀ m n : ℤ, D.h n m = (m : ℂ) * g' m n) ∧
    (∀ k : ℤ, D.g k (-k) = (k : ℂ) * φ k - 1 / 2) ∧
    (∀ k : ℤ, D.h (-k) k = (k : ℂ) * (φ k - 1)) ∧
    (∀ k : ℤ, (k : ℂ) * g' (-k) 0 * (-2 * (k : ℂ) * φ k + 1) = (k : ℂ) * (φ (-k) - 1)) := by
  let G : ℤ → ℤ → ℂ := fun m n ↦
    ((1 + ε * ((m : ℂ) + (n : ℂ))) / (1 + ε * (n : ℂ))) * D.g m n
  let H : ℤ → ℤ → ℂ := fun n m ↦
    ((1 + ε * ((m : ℂ) + (n : ℂ))) / (1 + ε * (m : ℂ))) * D.h n m
  have h6 : ∀ m n : ℤ,
      (1 + ε * (n : ℂ)) * G m n - (1 + ε * (m : ℂ)) * H n m =
        -((n : ℂ) + 1 / 2) * (1 + ε * ((m : ℂ) + (n : ℂ))) := by
    intro m n
    have hgh := hStar.2.1 m n
    have h1 : (1 + ε * (n : ℂ)) * G m n = (1 + ε * ((m : ℂ) + (n : ℂ))) * D.g m n := by
      dsimp [G]; rw [← mul_assoc, mul_div_cancel₀ _ (hden n)]
    have h2 : (1 + ε * (m : ℂ)) * H n m = (1 + ε * ((m : ℂ) + (n : ℂ))) * D.h n m := by
      dsimp [H]; rw [← mul_assoc, mul_div_cancel₀ _ (hden m)]
    rw [h1, h2]
    linear_combination (1 + ε * ((m : ℂ) + (n : ℂ))) * hgh
  have h7 : ∀ m n k : ℤ,
      G n k * G m (n + k) - G m k * G n (m + k) = ((m : ℂ) - (n : ℂ)) * G (m + n) k := by
    intro m n k
    have hgg := hStar.2.2.2.2.2.1 m n k
    have hdmk : 1 + ε * ((m : ℂ) + (k : ℂ)) ≠ 0 := by
      have h := hden (m + k); push_cast at h; exact h
    have hdnk : 1 + ε * ((n : ℂ) + (k : ℂ)) ≠ 0 := by
      have h := hden (n + k); push_cast at h; exact h
    dsimp [G]
    push_cast at hgg ⊢
    have e1 : (1 + ε * (↑n + ↑k)) / (1 + ε * ↑k) * D.g n k *
        ((1 + ε * (↑m + (↑n + ↑k))) / (1 + ε * (↑n + ↑k)) * D.g m (n + k)) =
        (1 + ε * (↑m + ↑n + ↑k)) / (1 + ε * ↑k) * (D.g n k * D.g m (n + k)) := by
      calc (1 + ε * (↑n + ↑k)) / (1 + ε * ↑k) * D.g n k *
            ((1 + ε * (↑m + (↑n + ↑k))) / (1 + ε * (↑n + ↑k)) * D.g m (n + k))
        _ = ((1 + ε * (↑n + ↑k)) / (1 + ε * (↑n + ↑k))) *
              ((1 + ε * (↑m + ↑n + ↑k)) / (1 + ε * ↑k) * (D.g n k * D.g m (n + k))) := by ring
        _ = (1 + ε * (↑m + ↑n + ↑k)) / (1 + ε * ↑k) * (D.g n k * D.g m (n + k)) := by
          rw [div_self hdnk, one_mul]
    have e2 : (1 + ε * (↑m + ↑k)) / (1 + ε * ↑k) * D.g m k *
        ((1 + ε * (↑n + (↑m + ↑k))) / (1 + ε * (↑m + ↑k)) * D.g n (m + k)) =
        (1 + ε * (↑m + ↑n + ↑k)) / (1 + ε * ↑k) * (D.g m k * D.g n (m + k)) := by
      calc (1 + ε * (↑m + ↑k)) / (1 + ε * ↑k) * D.g m k *
            ((1 + ε * (↑n + (↑m + ↑k))) / (1 + ε * (↑m + ↑k)) * D.g n (m + k))
        _ = ((1 + ε * (↑m + ↑k)) / (1 + ε * (↑m + ↑k))) *
              ((1 + ε * (↑m + ↑n + ↑k)) / (1 + ε * ↑k) * (D.g m k * D.g n (m + k))) := by ring
        _ = (1 + ε * (↑m + ↑n + ↑k)) / (1 + ε * ↑k) * (D.g m k * D.g n (m + k)) := by
          rw [div_self hdmk, one_mul]
    rw [e1, e2, ← mul_sub, show D.g n k * D.g m (n + k) - D.g m k * D.g n (m + k) =
      -((↑n - ↑m) * D.g (m + n) k) by linear_combination -hgg]
    ring
  have h8 : ∀ m n k : ℤ,
      H n k * G m (n + k) + (k : ℂ) * H n (m + k) = -((n : ℂ) + 1 / 2) * H (m + n) k := by
    intro m n k
    have hhg := hStar.2.2.2.2.2.2.1 n m k
    rw [hf m k] at hhg
    have hdk := hden k
    have hdmk : 1 + ε * ((m : ℂ) + (k : ℂ)) ≠ 0 := by
      have h := hden (m + k); push_cast at h; exact h
    have hdnk : 1 + ε * ((n : ℂ) + (k : ℂ)) ≠ 0 := by
      have h := hden (n + k); push_cast at h; exact h
    have hnm : n + m = m + n := by omega
    rw [hnm] at hhg
    dsimp [G, H]
    push_cast at hhg ⊢
    have e1 : (1 + ε * (↑k + ↑n)) / (1 + ε * ↑k) * D.h n k *
        ((1 + ε * (↑m + (↑n + ↑k))) / (1 + ε * (↑n + ↑k)) * D.g m (n + k)) =
        (1 + ε * (↑m + ↑n + ↑k)) / (1 + ε * ↑k) * (D.h n k * D.g m (n + k)) := by
      have hkn : (1 + ε * (↑k + ↑n)) = 1 + ε * (↑n + ↑k) := by ring
      rw [hkn]
      calc (1 + ε * (↑n + ↑k)) / (1 + ε * ↑k) * D.h n k *
            ((1 + ε * (↑m + (↑n + ↑k))) / (1 + ε * (↑n + ↑k)) * D.g m (n + k))
        _ = ((1 + ε * (↑n + ↑k)) / (1 + ε * (↑n + ↑k))) *
              ((1 + ε * (↑m + ↑n + ↑k)) / (1 + ε * ↑k) * (D.h n k * D.g m (n + k))) := by ring
        _ = (1 + ε * (↑m + ↑n + ↑k)) / (1 + ε * ↑k) * (D.h n k * D.g m (n + k)) := by
          rw [div_self hdnk, one_mul]
    have e2 : ↑k * ((1 + ε * (↑m + ↑k + ↑n)) / (1 + ε * (↑m + ↑k)) * D.h n (m + k)) =
        (1 + ε * (↑m + ↑n + ↑k)) / (1 + ε * ↑k) *
          (-(-↑k * (1 + ε * ↑k) / (1 + ε * (↑m + ↑k)) * D.h n (m + k))) := by
      have hk1 : (1 + ε * (↑m + ↑k + ↑n)) = 1 + ε * (↑m + ↑n + ↑k) := by ring
      rw [hk1]
      calc ↑k * ((1 + ε * (↑m + ↑n + ↑k)) / (1 + ε * (↑m + ↑k)) * D.h n (m + k))
        _ = (1 + ε * (↑m + ↑n + ↑k)) * (↑k * D.h n (m + k) / (1 + ε * (↑m + ↑k))) := by ring
        _ = (1 + ε * (↑m + ↑n + ↑k)) *
              (((1 + ε * ↑k) / (1 + ε * ↑k)) * (↑k * D.h n (m + k) / (1 + ε * (↑m + ↑k)))) := by
          rw [div_self hdk, one_mul]
        _ = (1 + ε * (↑m + ↑n + ↑k)) / (1 + ε * ↑k) *
              (-(-↑k * (1 + ε * ↑k) / (1 + ε * (↑m + ↑k)) * D.h n (m + k))) := by ring
    have e3 : -(↑n + 1 / 2) * ((1 + ε * (↑k + (↑m + ↑n))) / (1 + ε * ↑k) * D.h (m + n) k) =
        (1 + ε * (↑m + ↑n + ↑k)) / (1 + ε * ↑k) * (-(↑n + 1 / 2) * D.h (m + n) k) := by
      ring
    rw [e1, e2, e3, ← mul_add]
    have hhg' :
        D.h n k * D.g m (n + k) +
          -(-↑k * (1 + ε * ↑k) / (1 + ε * (↑m + ↑k)) * D.h n (m + k)) =
        -(↑n + 1 / 2) * D.h (m + n) k := by
      linear_combination hhg
    rw [hhg']
  have h9 : ∀ n : ℤ, G n 0 * G (-n) n - G (-n) 0 * G n (-n) = (n : ℂ) := by
    intro n
    have h := h7 (-n) n 0
    have h0 : -n + n = 0 := by omega
    simp only [add_zero, h0] at h
    have hG00 : G 0 0 = -1 / 2 := by
      dsimp [G]; rw [hg0 0]; norm_num
    rw [hG00] at h
    push_cast at h
    linear_combination h
  have h11 : ∀ k : ℤ,
      (1 + 2 * D.g (-k) 0) * D.g k (-k) + D.g (-k) k = -((k : ℂ) + 1 / 2) := by
    intro k
    have h8a := h8 (-k) 0 k
    have hk0 : -k + k = 0 := by omega
    have h0k : (0 : ℤ) + k = k := by omega
    have h00 : H 0 0 = 0 := by dsimp [H]; rw [hh0 0]; simp
    rw [hk0, h0k, h00] at h8a
    simp only [Int.cast_zero, zero_add, mul_zero, add_zero] at h8a
    have h9k := h9 k
    have hdk := hden k
    have hdmk : 1 + ε * (-((k : ℂ))) ≠ 0 := by
      have h := hden (-k); push_cast at h; exact h
    have hG_kmk : G k (-k) = D.g k (-k) / (1 + ε * (-(k : ℂ))) := by
      dsimp [G]; push_cast; simp; ring
    have hG_mkk : G (-k) k = D.g (-k) k / (1 + ε * (k : ℂ)) := by
      dsimp [G]; push_cast; simp; ring
    have hG_k0 : G k 0 = (1 + ε * (k : ℂ)) * D.g k 0 := by
      dsimp [G]; simp
    have hG_mk0 : G (-k) 0 = (1 + ε * (-(k : ℂ))) * D.g (-k) 0 := by
      dsimp [G]; push_cast; simp
    have hH_mkk : H (-k) k = D.h (-k) k / (1 + ε * (k : ℂ)) := by
      dsimp [H]; push_cast; simp [add_neg_cancel]; ring
    have hH_0k : H 0 k = D.g k 0 + 1 / 2 := by
      have hH_0k' : H 0 k = D.h 0 k := by
        dsimp [H]; push_cast; simp only [add_zero]; rw [div_self hdk, one_mul]
      have hgh0 := hStar.2.1 k 0
      simp only [Int.cast_zero, zero_add] at hgh0
      rw [hH_0k']
      linear_combination -hgh0
    rw [hH_0k, hH_mkk, hG_mkk] at h8a
    rw [hG_kmk, hG_mkk, hG_k0, hG_mk0] at h9k
    have h9_cl : D.g k 0 * D.g (-k) k - D.g (-k) 0 * D.g k (-k) = (k : ℂ) := by
      have ht1 : (1 + ε * (k : ℂ)) * D.g k 0 * (D.g (-k) k / (1 + ε * (k : ℂ))) =
          D.g k 0 * D.g (-k) k := by
        calc (1 + ε * (k : ℂ)) * D.g k 0 * (D.g (-k) k / (1 + ε * (k : ℂ)))
          _ = D.g k 0 * ((1 + ε * (k : ℂ)) * (D.g (-k) k / (1 + ε * (k : ℂ)))) := by ring
          _ = D.g k 0 * D.g (-k) k := by rw [mul_div_cancel₀ _ hdk]
      have ht2 : (1 + ε * -(k : ℂ)) * D.g (-k) 0 * (D.g k (-k) / (1 + ε * -(k : ℂ))) =
          D.g (-k) 0 * D.g k (-k) := by
        calc (1 + ε * -(k : ℂ)) * D.g (-k) 0 * (D.g k (-k) / (1 + ε * -(k : ℂ)))
          _ = D.g (-k) 0 * ((1 + ε * -(k : ℂ)) * (D.g k (-k) / (1 + ε * -(k : ℂ)))) := by ring
          _ = D.g (-k) 0 * D.g k (-k) := by rw [mul_div_cancel₀ _ hdmk]
      rw [ht1, ht2] at h9k
      exact h9k
    have h6_kmk : D.h (-k) k = D.g k (-k) + (-(k : ℂ) + 1 / 2) := by
      have h := hStar.2.1 k (-k)
      push_cast at h
      linear_combination -h
    have h8a_cl : (D.g k 0 + 1 / 2) * D.g (-k) k = -(1 / 2 : ℂ) * D.h (-k) k := by
      have hmul := congrArg (fun x : ℂ ↦ (1 + ε * (k : ℂ)) * x) h8a
      have hl : (1 + ε * (k : ℂ)) * ((D.g k 0 + 1 / 2) * (D.g (-k) k / (1 + ε * (k : ℂ)))) =
          (D.g k 0 + 1 / 2) * D.g (-k) k := by
        calc (1 + ε * (k : ℂ)) * ((D.g k 0 + 1 / 2) * (D.g (-k) k / (1 + ε * (k : ℂ))))
          _ = (D.g k 0 + 1 / 2) * ((1 + ε * (k : ℂ)) * (D.g (-k) k / (1 + ε * (k : ℂ)))) := by ring
          _ = (D.g k 0 + 1 / 2) * D.g (-k) k := by rw [mul_div_cancel₀ _ hdk]
      have hr : (1 + ε * (k : ℂ)) * (-((1 / 2 : ℂ)) * (D.h (-k) k / (1 + ε * (k : ℂ)))) =
          -(1 / 2 : ℂ) * D.h (-k) k := by
        calc (1 + ε * (k : ℂ)) * (-((1 / 2 : ℂ)) * (D.h (-k) k / (1 + ε * (k : ℂ))))
          _ = -(1 / 2 : ℂ) * ((1 + ε * (k : ℂ)) * (D.h (-k) k / (1 + ε * (k : ℂ)))) := by ring
          _ = -(1 / 2 : ℂ) * D.h (-k) k := by rw [mul_div_cancel₀ _ hdk]
      rw [hl, hr] at hmul
      exact hmul
    rw [h6_kmk] at h8a_cl
    linear_combination 2 * h8a_cl - 2 * h9_cl
  intro g' φ
  have hg_eq : ∀ m n : ℤ, D.g m n = (m : ℂ) * g' m n - ((n : ℂ) + 1 / 2) := by
    intro m n
    dsimp [g']
    split_ifs with hm
    · subst hm; simp [hg0 n]
    · have hmne : (m : ℂ) ≠ 0 := Int.cast_ne_zero.mpr hm
      rw [mul_div_cancel₀ _ hmne]; ring
  have hh_eq : ∀ m n : ℤ, D.h n m = (m : ℂ) * g' m n := by
    intro m n
    have hgh := hStar.2.1 m n
    rw [hg_eq m n] at hgh
    linear_combination -hgh
  have hg_diag : ∀ k : ℤ, D.g k (-k) = (k : ℂ) * φ k - 1 / 2 := by
    intro k
    have h := hg_eq k (-k)
    dsimp [φ]
    push_cast at h ⊢
    linear_combination h
  have hh_diag : ∀ k : ℤ, D.h (-k) k = (k : ℂ) * (φ k - 1) := by
    intro k
    have h := hh_eq k (-k)
    dsimp [φ]
    linear_combination h
  refine ⟨hg_eq, hh_eq, hg_diag, hh_diag, fun k ↦ ?_⟩
  have h11k := h11 k
  have hgmk0 : D.g (-k) 0 = -(k : ℂ) * g' (-k) 0 - 1 / 2 := by
    have h := hg_eq (-k) 0; push_cast at h; linear_combination h
  have hgmkk : D.g (-k) k = -(k : ℂ) * φ (-k) - 1 / 2 := by
    have h := hg_diag (-k)
    rw [neg_neg] at h
    push_cast at h
    linear_combination h
  have hdiagk : D.g k (-k) = (k : ℂ) * φ k - 1 / 2 := hg_diag k
  rw [hgmk0, hdiagk, hgmkk] at h11k
  linear_combination h11k

private lemma rho_factor_theta {D : MHVGradedLSAData}
    (hAst : SatisfiesAst D) (hg0 : ∀ n : ℤ, D.g 0 n = -((n : ℂ) + 1 / 2)) :
    let θ : ℤ → ℂ := fun n ↦ D.ρ n (-1 - n)
    (∀ n k : ℤ, D.ρ n k = if n + k + 1 = 0 then θ n else 0) ∧
    (∀ m : ℤ, θ (-1 - m) - θ m = -((m : ℂ) + 1 / 2)) := by
  intro θ
  have hρ_off : ∀ n k : ℤ, n + k + 1 ≠ 0 → D.ρ n k = 0 := by
    intro n k hnk
    have ha4 := hAst.2.2.2.1 n 0 k
    rw [zero_add, add_zero, hg0 k] at ha4
    have hprod : ((n + k + 1 : ℤ) : ℂ) * D.ρ n k = 0 := by
      push_cast at ha4 ⊢
      linear_combination -ha4
    exact (mul_eq_zero.mp hprod).resolve_left (Int.cast_ne_zero.mpr hnk)
  have hρ_eq : ∀ n k : ℤ, D.ρ n k = if n + k + 1 = 0 then θ n else 0 := by
    intro n k
    split_ifs with hnk
    · have hk : k = -1 - n := by omega
      subst hk; rfl
    · exact hρ_off n k hnk
  refine ⟨hρ_eq, fun m ↦ ?_⟩
  have ha2 := hAst.2.1 m (-1 - m)
  rw [MHV.heisenbergCocycle_def] at ha2
  have h0 : m + (-1 - m) + 1 = 0 := by omega
  simp only [h0, ↓reduceIte] at ha2
  have h1 : θ m = D.ρ m (-1 - m) := rfl
  have h2 : θ (-1 - m) = D.ρ (-1 - m) m := by
    dsimp [θ]; congr 1; omega
  rw [← h1, ← h2] at ha2
  linear_combination -ha2

end MHVClassification

section MHVClassification

private lemma setA_empty_and_setB_univ {D : MHVGradedLSAData} {ε : ℂ}
    (hStar : SatisfiesStar D) (hAst : SatisfiesAst D)
    (hf : ∀ m n : ℤ, D.f m n = -(n : ℂ) * (1 + ε * (n : ℂ)) / (1 + ε * ((m + n : ℤ) : ℂ)))
    (hε : ε ≠ 0) (hden : ∀ z : ℤ, 1 + ε * (z : ℂ) ≠ 0)
    (g' : ℤ → ℤ → ℂ) (φ : ℤ → ℂ) (θ : ℤ → ℂ)
    (hg_eq : ∀ m n : ℤ, D.g m n = (m : ℂ) * g' m n - ((n : ℂ) + 1 / 2))
    (hh_eq : ∀ m n : ℤ, D.h n m = (m : ℂ) * g' m n)
    (hg_diag : ∀ k : ℤ, D.g k (-k) = (k : ℂ) * φ k - 1 / 2)
    (hh_diag : ∀ k : ℤ, D.h (-k) k = (k : ℂ) * (φ k - 1))
    (hrel : ∀ k : ℤ, (k : ℂ) * g' (-k) 0 * (-2 * (k : ℂ) * φ k + 1) = (k : ℂ) * (φ (-k) - 1))
    (hρ_eq : ∀ n k : ℤ, D.ρ n k = if n + k + 1 = 0 then θ n else 0)
    (hθ_skew : ∀ m : ℤ, θ (-1 - m) - θ m = -((m : ℂ) + 1 / 2)) :
    ∀ k : ℤ, k ≠ 0 → φ k = 1 := by
  let inA : ℤ → Prop := fun m ↦ φ m = 1 / (2 * (m : ℂ)) ∧ φ (-m) = 1
  have hA_ne_zero : ∀ m : ℤ, inA m → m ≠ 0 := by
    rintro m ⟨hm1, hm2⟩ rfl
    simp only [Int.cast_zero, mul_zero, div_zero, neg_zero] at hm1 hm2
    rw [hm1] at hm2
    exact zero_ne_one hm2
  have hA_disj : ∀ m : ℤ, inA m → ¬ inA (-m) := by
    rintro m hmA ⟨hnm1, hnm2⟩
    have hm0 := hA_ne_zero m hmA
    have hmne : (m : ℂ) ≠ 0 := Int.cast_ne_zero.mpr hm0
    have heq : (1 : ℂ) = 1 / (2 * ((-m : ℤ) : ℂ)) := hmA.2.symm.trans hnm1
    push_cast at heq
    have hm2ne : 2 * -(m : ℂ) ≠ 0 := mul_ne_zero two_ne_zero (neg_ne_zero.mpr hmne)
    rw [eq_div_iff hm2ne, one_mul] at heq
    have h2m : -2 * (m : ℂ) = 1 := by linear_combination heq
    have h2z : -2 * m = 1 := by
      have : ((-2 * m : ℤ) : ℂ) = ((1 : ℤ) : ℂ) := by push_cast; exact h2m
      exact Int.cast_inj.mp this
    omega
  have hden_iff : ∀ k : ℤ, k ≠ 0 → 2 * (k : ℂ) * φ (-k) + 1 = 0 → inA (-k) := by
    intro k hk0 h0
    have hkne : (k : ℂ) ≠ 0 := Int.cast_ne_zero.mpr hk0
    have hr := hrel (-k)
    rw [neg_neg] at hr
    have hmkne : ((-k : ℤ) : ℂ) ≠ 0 := Int.cast_ne_zero.mpr (by omega)
    have hprod : g' k 0 * (2 * (k : ℂ) * φ (-k) + 1) = φ k - 1 := by
      apply mul_left_cancel₀ hmkne
      push_cast at hr ⊢
      linear_combination hr
    rw [h0, mul_zero] at hprod
    have hφk : φ k = 1 := by linear_combination -hprod
    have hφmk : φ (-k) = 1 / (2 * ((-k : ℤ) : ℂ)) := by
      push_cast
      rw [eq_div_iff (mul_ne_zero two_ne_zero (neg_ne_zero.mpr hkne))]
      linear_combination -h0
    exact ⟨hφmk, by rw [neg_neg]; exact hφk⟩
  have hAst4 : ∀ m n : ℤ, D.g n (-1 - m - n) * θ m = ((m : ℂ) + 1 / 2) * θ (m + n) := by
    intro m n
    have ha := hAst.2.2.2.1 m n (-1 - m - n)
    rw [hρ_eq m (n + (-1 - m - n)), hρ_eq (m + n) (-1 - m - n)] at ha
    have h1 : m + (n + (-1 - m - n)) + 1 = 0 := by omega
    have h2 : m + n + (-1 - m - n) + 1 = 0 := by omega
    simp only [h1, h2, ↓reduceIte] at ha
    linear_combination ha
  have hAst6 : ∀ m n : ℤ, D.h n (-1 - m - n) * θ m = D.h m (-1 - m - n) * θ n := by
    intro m n
    have ha := hAst.2.2.2.2.2.1 m n (-1 - m - n)
    rw [hρ_eq m (n + (-1 - m - n)), hρ_eq n (m + (-1 - m - n))] at ha
    have h1 : m + (n + (-1 - m - n)) + 1 = 0 := by omega
    have h2 : n + (m + (-1 - m - n)) + 1 = 0 := by omega
    simp only [h1, h2, ↓reduceIte] at ha
    exact ha
  have hθ_ast4 : ∀ k : ℤ, θ (-1 - k) = -(2 * (k : ℂ) * φ (-k) + 1) * (1 / 2 - θ 0) := by
    intro k
    have ha := hAst4 (-1) (-k)
    have h1 : -1 - -1 - -k = k := by omega
    have h2 : (-1 : ℤ) + -k = -1 - k := by omega
    have hk_diag : D.g (-k) k = -(k : ℂ) * φ (-k) - 1 / 2 := by
      have h := hg_diag (-k); rw [neg_neg] at h; push_cast at h; linear_combination h
    rw [h1, h2, hk_diag] at ha
    have hskew := hθ_skew 0
    have h0 : (-1 : ℤ) - 0 = -1 := by omega
    rw [h0] at hskew
    simp only [Int.cast_zero, zero_add] at hskew
    have hθm1 : θ (-1) = -(1 / 2 - θ 0) := by linear_combination hskew
    rw [hθm1] at ha
    push_cast at ha ⊢
    linear_combination 2 * ha
  have hθ0_ne : 1 / 2 - θ 0 ≠ 0 := by
    intro h0
    have h1 := hθ_ast4 (-1)
    have h2 : (-1 : ℤ) - -1 = 0 := by omega
    rw [h2, h0, mul_zero] at h1
    have h0' : θ 0 = 1 / 2 := by linear_combination -h0
    have hθm1 : θ (-1) = 0 := by
      have hskew := hθ_skew 0
      rw [h0', show (-1 : ℤ) - 0 = -1 by omega] at hskew
      norm_num at hskew
      exact hskew
    have ha := hAst4 (-1) 1
    have hidx1 : -1 - -1 - 1 = -1 := by omega
    have hidx2 : (-1 : ℤ) + 1 = 0 := by omega
    rw [hidx1, hidx2, hθm1, h0'] at ha
    norm_num at ha
  have h_notA_symm : ∀ k : ℤ, k ≠ 0 → ¬ inA (-k) → φ k = φ (-k) := by
    intro k hk0 hnotA
    have hden_k : 2 * (k : ℂ) * φ (-k) + 1 ≠ 0 := by
      intro h0; exact hnotA (hden_iff k hk0 h0)
    have hkne : (k : ℂ) ≠ 0 := Int.cast_ne_zero.mpr hk0
    have hg'k0 : g' k 0 = (φ k - 1) / (2 * (k : ℂ) * φ (-k) + 1) := by
      have hr := hrel (-k)
      rw [neg_neg] at hr
      have hmkne : ((-k : ℤ) : ℂ) ≠ 0 := Int.cast_ne_zero.mpr (by omega)
      have hprod : g' k 0 * (-2 * ((-k : ℤ) : ℂ) * φ (-k) + 1) = φ k - 1 := by
        apply mul_left_cancel₀ hmkne
        linear_combination hr
      push_cast at hprod
      rw [eq_div_iff hden_k]
      linear_combination hprod
    have ha6 := hAst6 (-1 - k) 0
    have hidx : -1 - (-1 - k) - 0 = k := by omega
    rw [hidx, hh_eq k 0, hh_eq k (-1 - k)] at ha6
    have hg'rel : g' k 0 * θ (-1 - k) = g' k (-1 - k) * θ 0 :=
      mul_left_cancel₀ hkne (by linear_combination ha6)
    have ha4 := hAst4 0 k
    have hidx4 : -1 - 0 - k = -1 - k := by omega
    rw [hidx4, zero_add, hg_eq k (-1 - k)] at ha4
    have hskew := hθ_skew k
    have hθk : θ k = θ (-1 - k) + ((k : ℂ) + 1 / 2) := by linear_combination -hskew
    rw [hθk] at ha4
    have heq19 : ((k : ℂ) * g' k 0 - 1 / 2) * θ (-1 - k) = (1 / 2 - θ 0) * ((k : ℂ) + 1 / 2) := by
      push_cast at ha4 ⊢
      linear_combination ha4 + (k : ℂ) * hg'rel
    rw [hg'k0, hθ_ast4 k] at heq19
    have hcancel : (k : ℂ) * ((φ k - 1) / (2 * (k : ℂ) * φ (-k) + 1)) *
        (-(2 * (k : ℂ) * φ (-k) + 1) * (1 / 2 - θ 0)) =
        -(k : ℂ) * (φ k - 1) * (1 / 2 - θ 0) := by
      calc (k : ℂ) * ((φ k - 1) / (2 * (k : ℂ) * φ (-k) + 1)) *
            (-(2 * (k : ℂ) * φ (-k) + 1) * (1 / 2 - θ 0))
        _ = -(k : ℂ) * (1 / 2 - θ 0) *
              (((φ k - 1) / (2 * (k : ℂ) * φ (-k) + 1)) * (2 * (k : ℂ) * φ (-k) + 1)) := by ring
        _ = -(k : ℂ) * (1 / 2 - θ 0) * (φ k - 1) := by rw [div_mul_cancel₀ _ hden_k]
        _ = -(k : ℂ) * (φ k - 1) * (1 / 2 - θ 0) := by ring
    have heq19' : -(k : ℂ) * (φ k - 1) * (1 / 2 - θ 0) +
        (1 / 2) * (2 * (k : ℂ) * φ (-k) + 1) * (1 / 2 - θ 0) =
        (1 / 2 - θ 0) * ((k : ℂ) + 1 / 2) := by
      calc -(k : ℂ) * (φ k - 1) * (1 / 2 - θ 0) +
            (1 / 2) * (2 * (k : ℂ) * φ (-k) + 1) * (1 / 2 - θ 0)
        _ = ((k : ℂ) * ((φ k - 1) / (2 * (k : ℂ) * φ (-k) + 1)) - 1 / 2) *
              (-(2 * (k : ℂ) * φ (-k) + 1) * (1 / 2 - θ 0)) := by
            rw [sub_mul, hcancel]; ring
        _ = (1 / 2 - θ 0) * ((k : ℂ) + 1 / 2) := heq19
    have hfac : -(k : ℂ) * (φ k - φ (-k)) * (1 / 2 - θ 0) = 0 := by
      linear_combination heq19'
    have h1 := (mul_eq_zero.mp hfac).resolve_right hθ0_ne
    have h2 := (mul_eq_zero.mp h1).resolve_left (neg_ne_zero.mpr hkne)
    linear_combination h2
  have hA_empty : ∀ m : ℤ, ¬ inA m := by
    intro m hmA
    have hm0 := hA_ne_zero m hmA
    have hsymm := h_notA_symm m hm0 (hA_disj m hmA)
    rcases hmA with ⟨hm1, hm2⟩
    rw [hsymm, hm2] at hm1
    have hmne : (m : ℂ) ≠ 0 := Int.cast_ne_zero.mpr hm0
    have hm2ne : 2 * (m : ℂ) ≠ 0 := mul_ne_zero two_ne_zero hmne
    rw [eq_div_iff hm2ne, one_mul] at hm1
    have h2m : 2 * (m : ℂ) = 1 := hm1
    have h2z : 2 * m = 1 := by
      have : ((2 * m : ℤ) : ℂ) = ((1 : ℤ) : ℂ) := by push_cast; exact h2m
      exact Int.cast_inj.mp this
    omega
  have hφ_even : ∀ k : ℤ, k ≠ 0 → φ k = φ (-k) :=
    fun k hk0 ↦ h_notA_symm k hk0 (hA_empty (-k))
  have hden_all : ∀ k : ℤ, 2 * (k : ℂ) * φ k + 1 ≠ 0 := by
    intro k
    by_cases hk0 : k = 0
    · subst hk0; simp
    · intro h0
      rw [hφ_even k hk0] at h0
      exact hA_empty (-k) (hden_iff k hk0 h0)
  intro n hn0
  by_contra hφn1
  have hne : (n : ℂ) ≠ 0 := Int.cast_ne_zero.mpr hn0
  have h2ne : (2 * n : ℤ) ≠ 0 := by omega
  have hφmn : φ (-n) = φ n := (hφ_even n hn0).symm
  have hφm2n : φ (-2 * n) = φ (2 * n) := by
    have h := (hφ_even (2 * n) h2ne).symm
    have heq : -(2 * n) = -2 * n := by omega
    rwa [heq] at h
  have hden_n := hden_all n
  have hg'n0 : g' n 0 = (φ n - 1) / (2 * (n : ℂ) * φ n + 1) := by
    have hr := hrel (-n)
    rw [neg_neg, hφmn] at hr
    have hmnne : ((-n : ℤ) : ℂ) ≠ 0 := Int.cast_ne_zero.mpr (by omega)
    have hprod : g' n 0 * (-2 * ((-n : ℤ) : ℂ) * φ n + 1) = φ n - 1 := by
      apply mul_left_cancel₀ hmnne; linear_combination hr
    push_cast at hprod
    rw [eq_div_iff hden_n]
    linear_combination hprod
  have hgn0 : D.g n 0 = -((n : ℂ) + 1 / 2) / (2 * (n : ℂ) * φ n + 1) := by
    rw [hg_eq n 0, hg'n0]
    rw [eq_div_iff hden_n]
    calc ((n : ℂ) * ((φ n - 1) / (2 * (n : ℂ) * φ n + 1)) - ((0 : ℤ) + 1 / 2)) *
          (2 * (n : ℂ) * φ n + 1)
      _ = (n : ℂ) * (((φ n - 1) / (2 * (n : ℂ) * φ n + 1)) * (2 * (n : ℂ) * φ n + 1)) -
            (1 / 2) * (2 * (n : ℂ) * φ n + 1) := by simp only [Int.cast_zero, zero_add]; ring
      _ = (n : ℂ) * (φ n - 1) - (1 / 2) * (2 * (n : ℂ) * φ n + 1) := by
          rw [div_mul_cancel₀ _ hden_n]
      _ = -((n : ℂ) + 1 / 2) := by ring
  have hh_2n_mn : D.h (2 * n) (-n) = -(n : ℂ) * (φ n - 1) / (2 * (n : ℂ) * φ n + 1) := by
    have h7 := hStar.2.2.2.2.2.2.1 n n (-n)
    have hsum1 : n + -n = 0 := by omega
    have hsum2 : n + n = 2 * n := by omega
    have hhn0 : D.h n 0 = 0 := by rw [hh_eq 0 n]; simp
    have hh_n_mn : D.h n (-n) = -(n : ℂ) * (φ n - 1) := by
      have h := hh_diag (-n); rw [neg_neg, hφmn] at h; push_cast at h; linear_combination h
    rw [hsum1, hsum2, hhn0, hgn0, hh_n_mn] at h7
    simp only [mul_zero, sub_zero] at h7
    have hnhalf : -((n : ℂ) + 1 / 2) ≠ 0 := by
      intro h0
      have h2 : ((2 * n + 1 : ℤ) : ℂ) = 0 := by push_cast; linear_combination -2 * h0
      have h2z : 2 * n + 1 = 0 := Int.cast_eq_zero.mp h2
      omega
    have h7' : -((n : ℂ) + 1 / 2) * (-(n : ℂ) * (φ n - 1) / (2 * (n : ℂ) * φ n + 1)) =
        -((n : ℂ) + 1 / 2) * D.h (2 * n) (-n) := by
      calc -((n : ℂ) + 1 / 2) * (-(n : ℂ) * (φ n - 1) / (2 * (n : ℂ) * φ n + 1))
        _ = -(n : ℂ) * (φ n - 1) * (-((n : ℂ) + 1 / 2) / (2 * (n : ℂ) * φ n + 1)) := by ring
        _ = -((n : ℂ) + 1 / 2) * D.h (2 * n) (-n) := h7
    exact (mul_left_cancel₀ hnhalf h7').symm
  have hg_mn_2n : D.g (-n) (2 * n) =
      -(n : ℂ) * (φ n - 1) / (2 * (n : ℂ) * φ n + 1) - (2 * (n : ℂ) + 1 / 2) := by
    have hgh := hStar.2.1 (-n) (2 * n)
    rw [hh_2n_mn] at hgh
    push_cast at hgh ⊢
    linear_combination hgh
  have heq24 : ((1 - ε * (n : ℂ)) / (1 - 2 * ε * (n : ℂ))) * (φ (2 * n) - 1) = φ n - 1 := by
    have h7 := hStar.2.2.2.2.2.2.1 (2 * n) (-n) (-n)
    have hsum1 : 2 * n + -n = n := by omega
    have hsum2 : -n + -n = -2 * n := by omega
    have hg_mn_n : D.g (-n) n = -(n : ℂ) * φ n - 1 / 2 := by
      have h := hg_diag (-n); rw [neg_neg, hφmn] at h; push_cast at h; linear_combination h
    have hh_n_mn : D.h n (-n) = -(n : ℂ) * (φ n - 1) := by
      have h := hh_diag (-n); rw [neg_neg, hφmn] at h; push_cast at h; linear_combination h
    have hh_2n_m2n : D.h (2 * n) (-2 * n) = -2 * (n : ℂ) * (φ (2 * n) - 1) := by
      have h := hh_diag (-2 * n)
      have hneg : -(-2 * n) = 2 * n := by omega
      rw [hneg, hφm2n] at h; push_cast at h; linear_combination h
    rw [hsum1, hsum2, hh_2n_mn, hg_mn_n, hf (-n) (-n), hh_2n_m2n, hh_n_mn] at h7
    have hd1 : 1 - 2 * ε * (n : ℂ) ≠ 0 := by
      have h := hden (-n + -n); push_cast at h
      intro h0; apply h; linear_combination h0
    have hf_mn : -((-n : ℤ) : ℂ) * (1 + ε * ((-n : ℤ) : ℂ)) /
        (1 + ε * ((-n + -n : ℤ) : ℂ)) =
        (n : ℂ) * ((1 - ε * (n : ℂ)) / (1 - 2 * ε * (n : ℂ))) := by
      push_cast; ring
    have ht1 : (-(n : ℂ) * (φ n - 1) / (2 * (n : ℂ) * φ n + 1)) * (-(n : ℂ) * φ n - 1 / 2) =
        ((n : ℂ) / 2) * (φ n - 1) := by
      calc (-(n : ℂ) * (φ n - 1) / (2 * (n : ℂ) * φ n + 1)) * (-(n : ℂ) * φ n - 1 / 2)
        _ = ((n : ℂ) / 2) * (φ n - 1) *
              ((2 * (n : ℂ) * φ n + 1) / (2 * (n : ℂ) * φ n + 1)) := by ring
        _ = ((n : ℂ) / 2) * (φ n - 1) := by rw [div_self hden_n, mul_one]
    rw [hf_mn, ht1] at h7
    have h2n2 : 2 * (n : ℂ) ^ 2 ≠ 0 := mul_ne_zero two_ne_zero (pow_ne_zero 2 hne)
    apply mul_left_cancel₀ h2n2
    push_cast at h7 ⊢
    linear_combination h7
  have hφ_double : φ n = φ (2 * n) := by
    have ha4' := hAst4 (-1 - n) (-n)
    have hidx1' : -1 - (-1 - n) - -n = 2 * n := by omega
    have hidx2' : (-1 - n : ℤ) + -n = -1 - 2 * n := by omega
    rw [hidx1', hidx2', hg_mn_2n, hθ_ast4 n, hθ_ast4 (2 * n), hφmn] at ha4'
    have hφm2n' : φ (-(2 * n)) = φ (2 * n) := by
      have heq : -(2 * n) = -2 * n := by omega
      rw [heq]; exact hφm2n
    rw [hφm2n'] at ha4'
    have hnhalf : -((n : ℂ) + 1 / 2) ≠ 0 := by
      intro h0
      have h2 : ((2 * n + 1 : ℤ) : ℂ) = 0 := by push_cast; linear_combination -2 * h0
      have h2z : 2 * n + 1 = 0 := Int.cast_eq_zero.mp h2
      omega
    have hlhs : (-(n : ℂ) * (φ n - 1) / (2 * (n : ℂ) * φ n + 1) - (2 * (n : ℂ) + 1 / 2)) *
        (-(2 * (n : ℂ) * φ n + 1) * (1 / 2 - θ 0)) =
        -((n : ℂ) + 1 / 2) * -(4 * (n : ℂ) * φ n + 1) * (1 / 2 - θ 0) := by
      calc (-(n : ℂ) * (φ n - 1) / (2 * (n : ℂ) * φ n + 1) - (2 * (n : ℂ) + 1 / 2)) *
            (-(2 * (n : ℂ) * φ n + 1) * (1 / 2 - θ 0))
        _ = (1 / 2 - θ 0) * ((n : ℂ) * (φ n - 1) *
              ((2 * (n : ℂ) * φ n + 1) / (2 * (n : ℂ) * φ n + 1)) +
              (2 * (n : ℂ) + 1 / 2) * (2 * (n : ℂ) * φ n + 1)) := by ring
        _ = (1 / 2 - θ 0) * ((n : ℂ) * (φ n - 1) +
              (2 * (n : ℂ) + 1 / 2) * (2 * (n : ℂ) * φ n + 1)) := by rw [div_self hden_n, mul_one]
        _ = -((n : ℂ) + 1 / 2) * -(4 * (n : ℂ) * φ n + 1) * (1 / 2 - θ 0) := by ring
    rw [hlhs] at ha4'
    have hdiff : -((n : ℂ) + 1 / 2) * (1 / 2 - θ 0) * (4 * (n : ℂ)) * (φ n - φ (2 * n)) = 0 := by
      push_cast at ha4' ⊢
      linear_combination -ha4'
    have h4ne : 4 * (n : ℂ) ≠ 0 := mul_ne_zero (by norm_num) hne
    have h1 := (mul_eq_zero.mp hdiff).resolve_left
      (mul_ne_zero (mul_ne_zero hnhalf hθ0_ne) h4ne)
    linear_combination h1
  rw [← hφ_double] at heq24
  have hd1 : 1 - 2 * ε * (n : ℂ) ≠ 0 := by
    have h := hden (-n + -n); push_cast at h
    intro h0; apply h; linear_combination h0
  have hφsub : φ n - 1 ≠ 0 := sub_ne_zero.mpr hφn1
  have heq_ratio : (1 - ε * (n : ℂ)) / (1 - 2 * ε * (n : ℂ)) = 1 := by
    apply mul_right_cancel₀ hφsub
    rw [one_mul]; exact heq24
  rw [div_eq_one_iff_eq hd1] at heq_ratio
  have hprod : ε * (n : ℂ) = 0 := by linear_combination heq_ratio
  rcases mul_eq_zero.mp hprod with hε0 | hnC0
  · exact hε hε0
  · exact hne hnC0

private lemma g_h_rho_a_b_eq {D : MHVGradedLSAData} {ε : ℂ}
    (hStar : SatisfiesStar D) (hAst : SatisfiesAst D)
    (hf : ∀ m n : ℤ, D.f m n = -(n : ℂ) * (1 + ε * (n : ℂ)) / (1 + ε * ((m + n : ℤ) : ℂ)))
    (hden : ∀ z : ℤ, 1 + ε * (z : ℂ) ≠ 0)
    (hh0 : ∀ n : ℤ, D.h n 0 = 0) (hg0 : ∀ n : ℤ, D.g 0 n = -((n : ℂ) + 1 / 2))
    (φ : ℤ → ℂ) (θ : ℤ → ℂ)
    (hg_diag : ∀ k : ℤ, D.g k (-k) = (k : ℂ) * φ k - 1 / 2)
    (hh_diag : ∀ k : ℤ, D.h (-k) k = (k : ℂ) * (φ k - 1))
    (hρ_eq : ∀ n k : ℤ, D.ρ n k = if n + k + 1 = 0 then θ n else 0)
    (hθ_skew : ∀ m : ℤ, θ (-1 - m) - θ m = -((m : ℂ) + 1 / 2))
    (hφ1 : ∀ k : ℤ, k ≠ 0 → φ k = 1) :
    (∀ m n : ℤ, D.g m n = -((n : ℂ) + 1 / 2)) ∧
    (∀ m n : ℤ, D.h m n = 0) ∧
    (∀ m n : ℤ, D.a m n = 0) ∧
    (∀ m n : ℤ, D.b m n = 0) ∧
    (∀ m n : ℤ, D.ρ m n = if m + n + 1 = 0 then (1 / 2 : ℂ) * ((m : ℂ) + 1 / 2) else 0) := by
  have hh_anti : ∀ k : ℤ, D.h (-k) k = 0 := by
    intro k
    by_cases hk : k = 0
    · subst hk; exact hh0 0
    · rw [hh_diag k, hφ1 k hk]; ring
  have hg_anti : ∀ k : ℤ, D.g (-k) k = -((k : ℂ) + 1 / 2) := by
    intro k
    by_cases hk : k = 0
    · subst hk; simpa using hg0 0
    · have h := hg_diag (-k)
      rw [neg_neg, hφ1 (-k) (by omega)] at h
      push_cast at h ⊢
      linear_combination h
  have hh_all : ∀ m k : ℤ, D.h m k = 0 := by
    intro m k
    have h7 := hStar.2.2.2.2.2.2.1 m (-m - k) k
    have hsum1 : -m - k + (m + k) = 0 := by omega
    have hsum2 : m + (-m - k) = -k := by omega
    have hdiag1 : D.g (-m - k) (m + k) = -(((m + k : ℤ) : ℂ) + 1 / 2) := by
      have h := hg_anti (m + k)
      rwa [show -(m + k) = -m - k by omega] at h
    have hdiag2 : D.h m (-m) = 0 := by
      have h := hh_anti (-m); rwa [neg_neg] at h
    have hdiag3 : D.h m (-m - k + k) = 0 := by
      rwa [show -m - k + k = -m by omega]
    rw [hdiag1, hdiag3, hsum2, hh_anti k] at h7
    simp only [mul_zero, sub_zero] at h7
    have hne : -(((m + k : ℤ) : ℂ) + 1 / 2) ≠ 0 := by
      intro h0
      have h2 : ((2 * (m + k) + 1 : ℤ) : ℂ) = 0 := by
        push_cast at h0 ⊢; linear_combination -2 * h0
      have h2z : 2 * (m + k) + 1 = 0 := Int.cast_eq_zero.mp h2
      omega
    exact (mul_eq_zero.mp h7).resolve_right hne
  have hg_all : ∀ m n : ℤ, D.g m n = -((n : ℂ) + 1 / 2) := by
    intro m n
    have hgh := hStar.2.1 m n
    rw [hh_all n m] at hgh
    linear_combination hgh
  have hθ_all : ∀ n : ℤ, θ n = (1 / 2 : ℂ) * ((n : ℂ) + 1 / 2) := by
    have hrec : ∀ m n : ℤ, (((m + n : ℤ) : ℂ) + 1 / 2) * θ m = ((m : ℂ) + 1 / 2) * θ (m + n) := by
      intro m n
      have ha4 := hAst.2.2.2.1 m n (-1 - m - n)
      rw [hg_all n (-1 - m - n), hρ_eq m (n + (-1 - m - n)), hρ_eq (m + n) (-1 - m - n)] at ha4
      have h1 : m + (n + (-1 - m - n)) + 1 = 0 := by omega
      have h2 : m + n + (-1 - m - n) + 1 = 0 := by omega
      simp only [h1, h2, ↓reduceIte] at ha4
      push_cast at ha4 ⊢
      linear_combination ha4
    have hθ_lin : ∀ k : ℤ, θ k = ((2 / 3 : ℂ) * (k : ℂ) + 1 / 3) * θ 1 := by
      intro k
      have h := hrec 1 (k - 1)
      have hsum : (1 : ℤ) + (k - 1) = k := by omega
      rw [hsum] at h
      push_cast at h ⊢
      linear_combination -(2 / 3 : ℂ) * h
    have hθ1 : θ 1 = 3 / 4 := by
      have hs := hθ_skew 0
      have h0 : (-1 : ℤ) - 0 = -1 := by omega
      rw [h0, hθ_lin (-1), hθ_lin 0] at hs
      push_cast at hs
      linear_combination -(3 / 2 : ℂ) * hs
    intro n
    rw [hθ_lin n, hθ1]
    ring
  have ha_all : ∀ m k : ℤ, D.a m k = 0 := by
    intro m k
    have h8 := hStar.2.2.2.2.2.2.2.1 m 0 k
    rw [zero_add, add_zero, hg_all 0 k, hf 0 (m + k)] at h8
    have hd_mk : 1 + ε * ((m + k : ℤ) : ℂ) ≠ 0 := hden (m + k)
    have hf0_simp : -((m + k : ℤ) : ℂ) * (1 + ε * ((m + k : ℤ) : ℂ)) /
        (1 + ε * ((0 + (m + k) : ℤ) : ℂ)) = -((m + k : ℤ) : ℂ) := by
      rw [zero_add, mul_div_cancel_right₀ _ hd_mk]
    rw [hf0_simp] at h8
    push_cast at h8
    linear_combination h8
  have hb_all : ∀ m k : ℤ, D.b m k = 0 := by
    intro m k
    have h9 := hStar.2.2.2.2.2.2.2.2.1 m 0 k
    rw [zero_add, add_zero, hg_all 0 (m + k), hg_all 0 k] at h9
    push_cast at h9
    linear_combination 2 * h9
  refine ⟨hg_all, hh_all, ha_all, hb_all, fun m n ↦ ?_⟩
  rw [hρ_eq m n]
  split_ifs with hmn
  · exact hθ_all m
  · rfl

end MHVClassification

/-- Theorem 2.3 and Theorem 2.6: Every compatible
left-symmetric algebra structure on the complex mirror Heisenberg–Virasoro algebra `\mathfrak{D}`
satisfying the natural grading condition `(\diamond)` belongs to the one-parameter family
`gradedMHVLSAData ε` with `\varepsilon \in \mathbb{C} \setminus \{0\}` and
`\varepsilon^{-1} \notin \mathbb{Z}`. -/
theorem mhv_graded_lsa_classification {D : MHVGradedLSAData}
    (hD : IsCompatibleMHVLSA (mhvGradedLSAMul D)) :
    ∃ ε : ℂ, ε ≠ 0 ∧ (∀ z : ℤ, ε⁻¹ ≠ (z : ℂ)) ∧
      (∀ m n : ℤ, D.f m n = -(n : ℂ) * (1 + ε * (n : ℂ)) / (1 + ε * ((m + n : ℤ) : ℂ))) ∧
      (∀ m n : ℤ, D.ω m n =
        if m + n = 0 then (((m ^ 3 - m : ℤ) : ℂ) + (ε - ε⁻¹) * ((m ^ 2 : ℤ) : ℂ)) / 24 else 0) ∧
      (∀ m n : ℤ, D.g m n = -((n : ℂ) + 1 / 2)) ∧
      (∀ m n : ℤ, D.h m n = 0) ∧
      (∀ m n : ℤ, D.a m n = 0) ∧
      (∀ m n : ℤ, D.b m n = 0) ∧
      (∀ m n : ℤ, D.ρ m n = if m + n + 1 = 0 then (1 / 2 : ℂ) * ((m : ℂ) + 1 / 2) else 0) := by
  obtain ⟨hStar, hAst⟩ := (isCompatibleMHVLSA_iff_star_and_ast D).mp hD
  have hf_cocycle : ∀ m n k : ℤ,
      D.f m k * D.f n (m + k) - D.f n k * D.f m (n + k) = ((n - m : ℤ) : ℂ) * D.f (m + n) k := by
    intro m n k
    exact hStar.2.2.2.2.1 m n k
  have hω_cocycle : ∀ m n k : ℤ,
      D.f n k * D.ω m (n + k) - D.f m k * D.ω n (m + k) = ((m - n : ℤ) : ℂ) * D.ω (m + n) k :=
    hAst.2.2.1
  obtain ⟨ε, hε, hεZ, hf, hω⟩ :=
    virasoro_graded_lsa_classification hStar.1 hf_cocycle hAst.1 hω_cocycle
  have hden := one_add_mul_int_ne_zero hε hεZ
  obtain ⟨hh0, hg0⟩ := g_zero_left_and_h_zero_right hStar hf hden
  let g' : ℤ → ℤ → ℂ := fun m n ↦
    if m = 0 then 0 else (D.g m n + ((n : ℂ) + 1 / 2)) / (m : ℂ)
  let φ : ℤ → ℂ := fun k ↦ g' k (-k) + 1
  let θ : ℤ → ℂ := fun n ↦ D.ρ n (-1 - n)
  obtain ⟨hg_eq, hh_eq, hg_diag, hh_diag, hrel⟩ := g_diag_identity hStar hf hden hh0 hg0
  obtain ⟨hρ_eq, hθ_skew⟩ := rho_factor_theta hAst hg0
  have hφ1 := setA_empty_and_setB_univ hStar hAst hf hε hden g' φ θ
    hg_eq hh_eq hg_diag hh_diag hrel hρ_eq hθ_skew
  obtain ⟨hg, hh, ha, hb, hρ⟩ := g_h_rho_a_b_eq hStar hAst hf hden hh0 hg0 φ θ
    hg_diag hh_diag hρ_eq hθ_skew hφ1
  exact ⟨ε, hε, hεZ, hf, hω, hg, hh, ha, hb, hρ⟩

/-- Theorem 2.3: Every compatible left-symmetric algebra multiplication `mul`
on `\mathfrak{D}` satisfying `HasNaturalGradingMHV mul` equals `gradedMHVLSAMul hε hεZ` for some
`\varepsilon \in \mathbb{C} \setminus \{0\}` with `\varepsilon^{-1} \notin \mathbb{Z}`. -/
theorem hasNaturalGradingMHV_classification {mul : MHV →ₗ[ℂ] MHV →ₗ[ℂ] MHV}
    (hgrad : HasNaturalGradingMHV mul) (hcompat : IsCompatibleMHVLSA mul) :
    ∃ (ε : ℂ) (hε : ε ≠ 0) (hεZ : ∀ z : ℤ, ε⁻¹ ≠ (z : ℂ)), mul = gradedMHVLSAMul hε hεZ := by
  obtain ⟨D, rfl⟩ := hgrad
  obtain ⟨ε, hε, hεZ, hf, hω, hg, hh, ha, hb, hρ⟩ := mhv_graded_lsa_classification hcompat
  have hDeq : D = gradedMHVLSAData ε := by
    cases D
    congr 1 <;> funext m n
    · exact hf m n
    · exact hω m n
    · exact hg m n
    · exact hh m n
    · exact ha m n
    · exact hb m n
    · exact hρ m n
  refine ⟨ε, hε, hεZ, ?_⟩
  rw [hDeq, gradedMHVLSAMul_def]

end Papers.arxiv_2405_07014
